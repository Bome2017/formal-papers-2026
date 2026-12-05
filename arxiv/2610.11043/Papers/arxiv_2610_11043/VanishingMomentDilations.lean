module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deguang Han, Shankhadeep Mondal, Kai Liu,
   Omar Nour, "Vanishing Moment Dilations and Applications to Balanced and Graph Frames",
   arXiv:2610.11043, https://arxiv.org/abs/2610.11043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11043.DualFrames
public import Papers.arxiv_2610_11043.TotalNonsingularity
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Vanishing `A`-Moment Dilations and Erasure-Robust Dual Frames

Formalization of Section 3 of `main.tex` (`arXiv:2610.11043`):

* **Linear dependence preorder** (`DepLe`, `DepLe.refl`, `DepLe.trans`,
  `depLe_iff_exists_linearMap`).
* **Theorem 3.1** (`vanishingAMomentDilation_tfae`): five-way equivalence between the vanishing
  `A`-moment dilation property, existence of a dual frame with vanishing `A`-moment, trivial
  intersection `Row(A) ⊓ Ran(Θ_F) = ⊥`, linear independence of `{P^⊥ a_i}`, and `X ≼ Y`.
* **Proposition 3.3** (`exists_vanishingAMoment_matrix`,
  `isErasureRobust_iff_isFullSpark_of_hasVanishingAMoment`): existence of a full-row-rank
  `(N - dim E) × N` vanishing-moment matrix `A` for a frame `F`, and equivalence between
  `(N - dim E)`-erasure robustness of `F` and full spark of `A`.
* **Theorem 3.5** (`exists_dualFrame_isErasureRobust`): every finite frame of length
  `N = dim E + k` admits a `k`-erasure-robust dual frame.
* **Theorem 3.8** (`isErasureRobust_iff_exists_isTotallyNonsingular`): characterization of
  `m`-erasure robustness (`1 ≤ m ≤ N - dim E`) via a totally nonsingular relation matrix `A`.
* **Algorithm 3.4** (`exists_vandermonde_mul_isTotallyNonsingular`): deterministic Vandermonde
  left-multiplication turning a full-spark relation matrix into a totally nonsingular one.
* **Examples 3.2, 3.7, 3.9, and 3.10**: explicit Euclidean-space witnesses illustrating every
  main theorem and sharpness distinction.

## Source correspondence

Corresponds to `main.tex` lines 603–1363:
* Lines 607–616: `DepLe`, `depLe_iff_exists_linearMap`.
* Theorem 3.1 (`\label{equivalancethm3point1}`, lines 630–693): `vanishingAMomentDilation_tfae`.
* Example 3.2 (lines 697–748): `ex32Frame`, `ex32Matrix`, `ex32Dual`, and associated theorems.
* Proposition 3.3 (`\label{existanceprop3.3}`, lines 764–828): `exists_vanishingAMoment_matrix`,
  `isErasureRobust_iff_isFullSpark_of_hasVanishingAMoment`.
* Theorem 3.5 (`\label{robustthm3point5}`, lines 890–986): `exists_dualFrame_isErasureRobust`.
* Example 3.7 (lines 990–1026): `ex37Frame`, `ex37Dual`, and associated theorems.
* Theorem 3.8 (lines 1030–1108): `isErasureRobust_iff_exists_isTotallyNonsingular`.
* Algorithm 3.4 (lines 1122–1214): `exists_vandermonde_mul_isTotallyNonsingular`.
* Example 3.9 (lines 1218–1304): `ex39Frame`, `ex39BaseMatrix`, `ex39Nodes`, `ex39Matrix`.
* Example 3.10 (lines 1307–1362): `ex310Frame`, `ex310Matrix`, `ex310Dual`.

## Formalization Notes

In Proposition 3.3, the statement `N > n` implicitly assumes `n ≥ 1`
(`[Nontrivial E]`), as the paper works in a nontrivial `n`-dimensional Hilbert space `ℋ_n`. When
`n = 0` and `N = 1`, `r = N - n = 1` does not satisfy `r < N`, so `Matrix.IsFullSpark` cannot hold
on an `r × N` matrix.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_11043

open Module (finrank)
open FiniteFrame Matrix
open scoped InnerProductSpace InnerProduct Matrix

/-! ### 1. Linear Dependence Preorder -/

section DepLe

variable {𝕜 M₁ M₂ M₃ ι : Type*}

variable (𝕜) in
/-- Linear dependence preorder `X ≼ Y`: every linear dependence relation `∑ i, c i • Y i = 0`
among the vectors of `Y` is also a linear dependence relation `∑ i, c i • X i = 0` among `X`. -/
def DepLe [Semiring 𝕜] [AddCommMonoid M₁] [Module 𝕜 M₁] [AddCommMonoid M₂] [Module 𝕜 M₂]
    [Fintype ι] (X : ι → M₁) (Y : ι → M₂) : Prop :=
  ∀ c : ι → 𝕜, ∑ i : ι, c i • Y i = 0 → ∑ i : ι, c i • X i = 0

variable (𝕜) in
/-- Definitional equation for `DepLe`. -/
@[simp]
theorem depLe_def [Semiring 𝕜] [AddCommMonoid M₁] [Module 𝕜 M₁] [AddCommMonoid M₂] [Module 𝕜 M₂]
    [Fintype ι] (X : ι → M₁) (Y : ι → M₂) :
    DepLe 𝕜 X Y = (∀ c : ι → 𝕜, ∑ i : ι, c i • Y i = 0 → ∑ i : ι, c i • X i = 0) := by
  unfold DepLe; rfl

/-- Characterization of `DepLe`. -/
@[grind =]
theorem depLe_iff [Semiring 𝕜] [AddCommMonoid M₁] [Module 𝕜 M₁] [AddCommMonoid M₂] [Module 𝕜 M₂]
    [Fintype ι] {X : ι → M₁} {Y : ι → M₂} :
    DepLe 𝕜 X Y ↔ ∀ c : ι → 𝕜, ∑ i : ι, c i • Y i = 0 → ∑ i : ι, c i • X i = 0 := by
  unfold DepLe; exact Iff.rfl

variable (𝕜) in
/-- Reflexivity of the linear dependence preorder `DepLe`. -/
theorem DepLe.refl [Semiring 𝕜] [AddCommMonoid M₁] [Module 𝕜 M₁] [Fintype ι] (X : ι → M₁) :
    DepLe 𝕜 X X := fun _ h ↦ h

/-- Transitivity of the linear dependence preorder `DepLe`. -/
theorem DepLe.trans [Semiring 𝕜] [AddCommMonoid M₁] [Module 𝕜 M₁] [AddCommMonoid M₂] [Module 𝕜 M₂]
    [AddCommMonoid M₃] [Module 𝕜 M₃] [Fintype ι]
    {X : ι → M₁} {Y : ι → M₂} {Z : ι → M₃}
    (hXY : DepLe 𝕜 X Y) (hYZ : DepLe 𝕜 Y Z) : DepLe 𝕜 X Z :=
  fun c hc ↦ hXY c (hYZ c hc)

private def coordEvalMap (𝕜 : Type*) {M ι : Type*} [Semiring 𝕜]
    [AddCommMonoid M] [Module 𝕜 M] [Fintype ι] (X : ι → M) : (ι → 𝕜) →ₗ[𝕜] M where
  toFun c := ∑ i : ι, c i • X i
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

/-- Over a division ring `𝕜`, `DepLe 𝕜 X Y` holds if and only if some `𝕜`-linear map
`L : M₂ →ₗ[𝕜] M₁` sends `Y i` to `X i` for every `i`. -/
theorem depLe_iff_exists_linearMap [DivisionRing 𝕜] [AddCommGroup M₁] [Module 𝕜 M₁]
    [AddCommGroup M₂] [Module 𝕜 M₂] [Fintype ι]
    {X : ι → M₁} {Y : ι → M₂} :
    DepLe 𝕜 X Y ↔ ∃ L : M₂ →ₗ[𝕜] M₁, ∀ i : ι, L (Y i) = X i := by
  classical
  have hker : DepLe 𝕜 X Y ↔
      LinearMap.ker (coordEvalMap 𝕜 Y) ≤ LinearMap.ker (coordEvalMap 𝕜 X) := by
    unfold DepLe; exact Iff.rfl
  rw [hker, ← exists_comp_eq_iff_ker_le]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L, fun i ↦ ?_⟩, fun ⟨L, hL⟩ ↦ ⟨L, ?_⟩⟩
  · have hi := LinearMap.congr_fun hL (Pi.single i (1 : 𝕜))
    simpa [coordEvalMap] using hi
  · ext c
    simp [coordEvalMap, hL]

end DepLe

/-! ### 2. Theorem 3.1: Characterizations of Vanishing `A`-Moment Dilations -/

section Theorem3Point1

/-- The row space `Row(A) ≤ EuclideanSpace 𝕜 ι` spanned by the rows of `A : Matrix κ ι 𝕜`. -/
def rowSpace (𝕜 : Type*) {ι κ : Type*} [RCLike 𝕜] (A : Matrix κ ι 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 ι) :=
  Submodule.span 𝕜 (Set.range fun i : κ ↦ WithLp.toLp 2 (A i))

/-- Definitional equation for `rowSpace`. -/
@[simp]
theorem rowSpace_def (𝕜 : Type*) {ι κ : Type*} [RCLike 𝕜] (A : Matrix κ ι 𝕜) :
    rowSpace 𝕜 A = Submodule.span 𝕜 (Set.range fun i : κ ↦ WithLp.toLp 2 (A i)) := by
  unfold rowSpace; rfl

private lemma frameOp_linearEquiv_exists {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {F : ι → E} (hF : IsFrame 𝕜 F) :
    ∃ S_eq : E ≃ₗ[𝕜] E, ∀ x : E, S_eq x = ∑ i : ι, ⟪F i, x⟫_𝕜 • F i := by
  have hinj : Function.Injective (TauCeti.frameOperator 𝕜 F) := by
    intro x y hxy
    have h0 : TauCeti.frameOperator 𝕜 F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 : RCLike.re ⟪TauCeti.frameOperator 𝕜 F (x - y), x - y⟫_𝕜 = 0 := by
      rw [h0, inner_zero_left, map_zero]
    rw [TauCeti.re_inner_frameOperator_apply_self, ← TauCeti.norm_analysisMap_sq,
      sq_eq_zero_iff, norm_eq_zero] at h1
    exact sub_eq_zero.mp (IsFrame.injective_analysisMap hF (by rw [h1, map_zero]))
  have hbij : Function.Bijective (TauCeti.frameOperator 𝕜 F) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨LinearEquiv.ofBijective (TauCeti.frameOperator 𝕜 F) hbij, fun x ↦ ?_⟩
  exact TauCeti.frameOperator_apply F x

/-- **Theorem 3.1**: for a finite frame `F : Fin N → E` and a
full-row-rank matrix `A : Matrix (Fin k) (Fin N) 𝕜`, the vanishing `A`-moment dilation property,
existence of a dual frame with vanishing `A`-moment, trivial intersection of `Row(A)` with
`Ran(Θ_F)`, linear independence of `{P^⊥ a_i}`, and `X ≼ Y` are all equivalent. -/
theorem vanishingAMomentDilation_tfae {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N k : ℕ}
    {F : Fin N → E} (hF : IsFrame 𝕜 F)
    {A : Matrix (Fin k) (Fin N) 𝕜} (hA : LinearIndependent 𝕜 fun i ↦ A i) :
    let P_perp := (LinearMap.range (TauCeti.analysisMap 𝕜 F))ᗮ.starProjection
    let X : Fin k → E := fun i ↦ ∑ j : Fin N, A i j • F j
    let Y : Fin k → EuclideanSpace 𝕜 (Fin N) := fun i ↦ P_perp (WithLp.toLp 2 (A i))
    List.TFAE [
      HasVanishingAMomentDilation 𝕜 A F,
      ∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ HasVanishingAMoment 𝕜 A G,
      rowSpace 𝕜 A ⊓ LinearMap.range (TauCeti.analysisMap 𝕜 F) =
        (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N))),
      LinearIndependent 𝕜 Y,
      DepLe 𝕜 X Y
    ] := by
  intro P_perp X Y
  tfae_have 1 → 2 := by
    rintro ⟨H, hFH, hAFH⟩
    obtain ⟨S_eq, hS_eq⟩ := frameOp_linearEquiv_exists hF
    let G : Fin N → E := fun j ↦ S_eq.symm (F j + H j)
    refine ⟨G, isDualFrame_of_forall_sum_inner_smul hF fun x ↦ ?_,
      hasVanishingAMoment_map_linearMap hAFH S_eq.symm.toLinearMap⟩
    have hHF : TauCeti.synthesisMap 𝕜 H ∘ₗ TauCeti.analysisMap 𝕜 F = 0 :=
      synthesis_comp_analysis_eq_zero_comm.mp hFH
    have hHx : ∑ j : Fin N, ⟪F j, x⟫_𝕜 • H j = 0 := by
      simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using LinearMap.congr_fun hHF x
    calc ∑ j : Fin N, ⟪F j, x⟫_𝕜 • G j
        = S_eq.symm (∑ j : Fin N, ⟪F j, x⟫_𝕜 • F j + ∑ j : Fin N, ⟪F j, x⟫_𝕜 • H j) := by
          simp only [G, smul_add, Finset.sum_add_distrib, map_add, map_sum, map_smul]
      _ = S_eq.symm (S_eq x) := by rw [hS_eq x, hHx, add_zero]
      _ = x := S_eq.symm_apply_apply x
  tfae_have 2 → 3 := by
    rintro ⟨G, hFG, hAG⟩
    rw [Submodule.eq_bot_iff]
    rintro w ⟨hwA, f, rfl⟩
    have hle : rowSpace 𝕜 A ≤ LinearMap.ker (TauCeti.synthesisMap 𝕜 G) := by
      rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, TauCeti.synthesisMap_apply]
      exact hAG i
    have hGw : TauCeti.synthesisMap 𝕜 G (TauCeti.analysisMap 𝕜 F f) = 0 := hle hwA
    have hf0 : f = 0 := by
      simpa [hGw] using (LinearMap.congr_fun (IsDualFrame.synthesis_comp_analysis_eq_id hFG) f).symm
    rw [hf0, map_zero]
  tfae_have 3 → 4 := by
    intro hint
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set R := LinearMap.range (TauCeti.analysisMap 𝕜 F)
    set u : EuclideanSpace 𝕜 (Fin N) := ∑ i : Fin k, c i • WithLp.toLp 2 (A i)
    have hPu : P_perp u = 0 := by
      change Rᗮ.starProjection u = 0
      rw [map_sum]; simp_rw [map_smul]; exact hc
    have huR : u ∈ R := by
      have hsub : R.starProjection u - u = 0 := by
        have h1 : u - R.starProjection u = 0 := by
          simpa [P_perp, R, Submodule.starProjection_orthogonal_val] using hPu
        rw [← neg_sub, h1, neg_zero]
      exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hsub)
    have huA : u ∈ rowSpace 𝕜 A := by
      rw [rowSpace_def]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hu0 : u = 0 := by
      have hmem : u ∈ rowSpace 𝕜 A ⊓ R := ⟨huA, huR⟩
      rwa [hint, Submodule.mem_bot] at hmem
    have hsumA : ∑ i : Fin k, c i • A i = 0 := by simpa [u] using congrArg WithLp.ofLp hu0
    exact Fintype.linearIndependent_iff.mp hA c hsumA
  tfae_have 4 → 5 := by
    intro hY c hc
    simp [Fintype.linearIndependent_iff.mp hY c hc]
  tfae_have 5 → 1 := by
    intro hXY
    obtain ⟨L, hL⟩ := depLe_iff_exists_linearMap.mp hXY
    let γ : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] E := -(L ∘ₗ P_perp.toLinearMap)
    let H : Fin N → E := fun j ↦ γ (EuclideanSpace.single j (1 : 𝕜))
    have hsynH : ∀ v : EuclideanSpace 𝕜 (Fin N), TauCeti.synthesisMap 𝕜 H v = γ v := by
      intro v
      have hv : v = ∑ j : Fin N, v j • EuclideanSpace.single j (1 : 𝕜) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp [TauCeti.synthesisMap_apply, H, map_smul]
    refine ⟨H, ?_, fun i ↦ ?_⟩
    · rw [synthesis_comp_analysis_eq_zero_comm]; ext x
      rw [LinearMap.comp_apply, LinearMap.zero_apply, hsynH]
      have hP0 : P_perp (TauCeti.analysisMap 𝕜 F x) = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero ⟨x, rfl⟩
      simp [γ, hP0]
    · simp_rw [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      have hAH : ∑ j : Fin N, A i j • H j = TauCeti.synthesisMap 𝕜 H (WithLp.toLp 2 (A i)) := by
        simp [TauCeti.synthesisMap_apply]
      rw [hAH, hsynH]
      change X i + -(L (Y i)) = 0
      rw [hL i, add_neg_cancel]
  tfae_finish

end Theorem3Point1

/-! ### 3. Example 3.2 -/

section Example3Point2

/-- Frame `F = {(1,0), (0,1), (1,1), (1,-1)}` in `EuclideanSpace ℝ (Fin 2)` from Example 3.2. -/
def ex32Frame : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]]

/-- Definitional equation for `ex32Frame`. -/
@[simp]
theorem ex32Frame_def :
    ex32Frame = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
      WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]] := by
  unfold ex32Frame; rfl

/-- Matrix `A = [[1, 0, 0, 0], [0, 1, 0, 0]]` from Example 3.2. -/
def ex32Matrix : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0]

/-- Definitional equation for `ex32Matrix`. -/
@[simp]
theorem ex32Matrix_def : ex32Matrix = !![1, 0, 0, 0; 0, 1, 0, 0] := by
  unfold ex32Matrix; rfl

/-- Dual frame `G = {0, 0, (1/2, 1/2), (1/2, -1/2)}` from Example 3.2. -/
def ex32Dual : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, -1 / 2]]

/-- Definitional equation for `ex32Dual`. -/
@[simp]
theorem ex32Dual_def :
    ex32Dual = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 0],
      WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, -1 / 2]] := by
  unfold ex32Dual; rfl

private lemma isFrame_finTwo_of_pair_det {n : ℕ} {F : Fin n → EuclideanSpace ℝ (Fin 2)}
    (a b : Fin n) (hdet : F a 0 * F b 1 - F a 1 * F b 0 ≠ 0) :
    IsFrame ℝ F := by
  rw [isFrame_iff_injective_analysisMap, injective_iff_map_eq_zero]
  intro x hx
  have ha : ⟪F a, x⟫_ℝ = 0 := by
    simpa [TauCeti.analysisMap_apply] using congrArg (fun v ↦ v a) hx
  have hb : ⟪F b, x⟫_ℝ = 0 := by
    simpa [TauCeti.analysisMap_apply] using congrArg (fun v ↦ v b) hx
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at ha hb
  have hx0 : (F a 0 * F b 1 - F a 1 * F b 0) * x 0 = 0 := by
    linear_combination F b 1 * ha - F a 1 * hb
  have hx1 : (F a 0 * F b 1 - F a 1 * F b 0) * x 1 = 0 := by
    linear_combination -F b 0 * ha + F a 0 * hb
  ext c
  fin_cases c
  · exact (mul_eq_zero.mp hx0).resolve_left hdet
  · exact (mul_eq_zero.mp hx1).resolve_left hdet

/-- `ex32Frame` is a frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_ex32Frame : IsFrame ℝ ex32Frame :=
  isFrame_finTwo_of_pair_det 0 1 (by norm_num)

/-- `ex32Frame` does not have vanishing `ex32Matrix`-moment. -/
theorem not_hasVanishingAMoment_ex32Frame : ¬ HasVanishingAMoment ℝ ex32Matrix ex32Frame := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h 0)
  simp [Fin.sum_univ_four] at h0

/-- `ex32Dual` is a dual frame of `ex32Frame`. -/
theorem isDualFrame_ex32 : IsDualFrame ℝ ex32Frame ex32Dual := by
  refine isDualFrame_of_forall_sum_inner_smul isFrame_ex32Frame fun x ↦ ?_
  ext c
  fin_cases c <;>
    simp [Fin.sum_univ_four, PiLp.inner_apply, Fin.sum_univ_two] <;> ring

/-- `ex32Dual` has vanishing `ex32Matrix`-moment. -/
theorem hasVanishingAMoment_ex32Dual : HasVanishingAMoment ℝ ex32Matrix ex32Dual := by
  intro i
  ext c
  fin_cases i <;> fin_cases c <;> simp [Fin.sum_univ_four]

/-- `ex32Frame` admits a vanishing `ex32Matrix`-moment dilation (Example 3.2). -/
theorem hasVanishingAMomentDilation_ex32 :
    HasVanishingAMomentDilation ℝ ex32Matrix ex32Frame := by
  have hA_li : LinearIndependent ℝ fun i ↦ ex32Matrix i := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    fin_cases i
    · simpa [Fin.sum_univ_two] using h0
    · simpa [Fin.sum_univ_two] using h1
  have htfae := vanishingAMomentDilation_tfae isFrame_ex32Frame hA_li
  dsimp only at htfae
  have h01 : HasVanishingAMomentDilation ℝ ex32Matrix ex32Frame ↔
      ∃ G : Fin 4 → EuclideanSpace ℝ (Fin 2),
        IsDualFrame ℝ ex32Frame G ∧ HasVanishingAMoment ℝ ex32Matrix G := htfae.out 1 2
  exact h01.mpr ⟨ex32Dual, isDualFrame_ex32, hasVanishingAMoment_ex32Dual⟩

end Example3Point2

/-! ### 4. Proposition 3.3: Excess Relation Matrix and `r`-Erasure Robustness -/

section Proposition3Point3

private def analysisFunMap (𝕜 : Type*) {E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (F : ι → E) : E →ₗ[𝕜] (ι → 𝕜) where
  toFun x j := ⟪F j, x⟫_𝕜
  map_add' x y := funext fun j ↦ inner_add_right (F j) x y
  map_smul' a x := funext fun j ↦ by simp [inner_smul_right]

private lemma injective_analysisFunMap {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {F : ι → E} (hF : IsFrame 𝕜 F) :
    Function.Injective (analysisFunMap 𝕜 F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply IsFrame.injective_analysisMap hF
  ext j
  rw [map_zero, TauCeti.analysisMap_apply, PiLp.zero_apply]
  exact congrFun hx j

private lemma range_analysisFunMap_eq_ker_mulVecLin_star {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {N r : ℕ}
    {F : Fin N → E} (hF : IsFrame 𝕜 F) (hr : r = N - finrank 𝕜 E)
    {A : Matrix (Fin r) (Fin N) 𝕜} (hA_li : LinearIndependent 𝕜 fun i ↦ A i)
    (hAF : HasVanishingAMoment 𝕜 A F) :
    LinearMap.range (analysisFunMap 𝕜 F) = LinearMap.ker (Matrix.mulVecLin (A.map star)) := by
  have hle : LinearMap.range (analysisFunMap 𝕜 F) ≤
      LinearMap.ker (Matrix.mulVecLin (A.map star)) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      analysisFunMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    calc ∑ j : Fin N, star (A i j) * ⟪F j, x⟫_𝕜
        = ⟪∑ j : Fin N, A i j • F j, x⟫_𝕜 := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, RCLike.star_def]
      _ = 0 := by rw [hAF i, inner_zero_left]
  have hAstar_li : LinearIndependent 𝕜 fun i ↦ (A.map star) i := by
    rw [Fintype.linearIndependent_iff] at hA_li ⊢
    intro c hc i
    have hc' : ∑ k : Fin r, star (c k) • A k = 0 := by
      ext j
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.map_apply, smul_eq_mul,
        Pi.zero_apply] at hj ⊢
      simpa using congrArg star hj
    exact star_eq_zero.mp (hA_li (fun k ↦ star (c k)) hc' i)
  have hsurj : Function.Surjective (Matrix.mulVecLin (A.map star)) := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hrng_eq : LinearMap.range (Matrix.mulVecLin (A.map star)) =
        Submodule.span 𝕜 (Set.range (A.map star).col) := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
      refine exists_congr fun y ↦ ?_
      constructor <;> rintro rfl <;> ext i <;> simp [Matrix.mulVec, dotProduct, mul_comm]
    have hrow : (A.map star).rank = r := by
      have hcol_eq : (A.map star)ᵀ.col = fun i ↦ (A.map star) i := funext fun _ ↦ funext fun _ ↦ rfl
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, hcol_eq,
        finrank_span_eq_card hAstar_li, Fintype.card_fin]
    rw [hrng_eq, ← Matrix.rank_eq_finrank_span_cols, hrow,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hker_dim : finrank 𝕜 (LinearMap.ker (Matrix.mulVecLin (A.map star))) = finrank 𝕜 E := by
    have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (A.map star))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hnull
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    have hleN : finrank 𝕜 E ≤ N := by
      calc finrank 𝕜 E = finrank 𝕜 (LinearMap.range (TauCeti.analysisMap 𝕜 F)) :=
            (IsFrame.finrank_range_analysisMap hF).symm
        _ ≤ finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) := Submodule.finrank_le _
        _ = N := by rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((LinearMap.finrank_range_of_inj (injective_analysisFunMap hF)).trans hker_dim.symm)

/-- **Proposition 3.3 (Existence)**: for any frame `F : Fin N → E`
with `r = N - Module.finrank 𝕜 E`, there exists a full-row-rank matrix
`A : Matrix (Fin r) (Fin N) 𝕜` such that `F` has vanishing `A`-moment. -/
theorem exists_vanishingAMoment_matrix {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N r : ℕ}
    {F : Fin N → E} (hF : IsFrame 𝕜 F) (hr : r = N - finrank 𝕜 E) :
    ∃ A : Matrix (Fin r) (Fin N) 𝕜,
      (LinearIndependent 𝕜 fun i ↦ A i) ∧ HasVanishingAMoment 𝕜 A F := by
  let K := LinearMap.ker (TauCeti.synthesisMap 𝕜 F)
  have hK : finrank 𝕜 K = r := by rw [IsFrame.finrank_ker_synthesisMap hF, Fintype.card_fin, hr]
  let b : Module.Basis (Fin r) 𝕜 K := Module.finBasisOfFinrankEq 𝕜 K hK
  let A : Matrix (Fin r) (Fin N) 𝕜 := Matrix.of fun i j ↦ (b i).1 j
  refine ⟨A, ?_, ?_⟩
  · have hb_amb : LinearIndependent 𝕜 fun i : Fin r ↦ (b i).1 :=
      b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
    have hfun : (fun i ↦ A i) =
        (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).toLinearMap ∘ fun i : Fin r ↦ (b i).1 :=
      funext fun _ ↦ funext fun _ ↦ rfl
    rw [hfun]
    exact hb_amb.map' _ (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).ker
  · rw [hasVanishingAMoment_iff_synthesisMap]
    intro i
    have hrow : WithLp.toLp 2 (A i) = (b i).1 := PiLp.ext fun _ ↦ rfl
    rw [hrow]
    exact (b i).2

/-- **Proposition 3.3 (Characterization)**: for a frame `F : Fin N → E`
in a nontrivial finite-dimensional Hilbert space with `Module.finrank 𝕜 E < N` and
`r = N - Module.finrank 𝕜 E`, and any full-row-rank `A : Matrix (Fin r) (Fin N) 𝕜` with
`HasVanishingAMoment 𝕜 A F`, `F` is `r`-erasure robust if and only if `A` is full spark. -/
theorem isErasureRobust_iff_isFullSpark_of_hasVanishingAMoment {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E]
    {N r : ℕ} {F : Fin N → E} (hF : IsFrame 𝕜 F) (hN : finrank 𝕜 E < N)
    (hr : r = N - finrank 𝕜 E) {A : Matrix (Fin r) (Fin N) 𝕜}
    (hA_li : LinearIndependent 𝕜 fun i ↦ A i) (hAF : HasVanishingAMoment 𝕜 A F) :
    IsErasureRobust 𝕜 r F ↔ A.IsFullSpark := by
  have hpos : 0 < finrank 𝕜 E := Module.finrank_pos
  have hr_lt : r < N := by omega
  have hker := range_analysisFunMap_eq_ker_mulVecLin_star hF hr hA_li hAF
  have hminor_iff : ∀ (J : Finset (Fin N)) (hJ : J.card = r),
      let eJ : Fin r ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ])).symm
      let cols : Fin r ↪ Fin N := ⟨fun a ↦ (eJ a).1, Subtype.val_injective.comp eJ.injective⟩
      ((A.submatrix id cols).det ≠ 0 ↔
        Submodule.span 𝕜 (Set.range fun i : {j // j ∉ J} ↦ F i.1) = ⊤) := by
    intro J hJ eJ cols
    rw [ne_eq, not_iff_comm]
    refine ⟨fun hspan ↦ ?_, fun hdet ↦ ?_⟩
    · have horth_ne : (Submodule.span 𝕜 (Set.range fun i : {j // j ∉ J} ↦ F i.1))ᗮ ≠ ⊥ := by
        intro hbot; apply hspan
        calc Submodule.span 𝕜 (Set.range fun i : {j // j ∉ J} ↦ F i.1)
            = (Submodule.span 𝕜 (Set.range fun i : {j // j ∉ J} ↦ F i.1))ᗮᗮ :=
              (Submodule.span 𝕜 _).orthogonal_orthogonal.symm
          _ = (⊥ : Submodule 𝕜 E)ᗮ := by rw [hbot]
          _ = ⊤ := Submodule.bot_orthogonal_eq_top
      obtain ⟨x, hx_orth, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      have hcx_ker : analysisFunMap 𝕜 F x ∈ LinearMap.ker (Matrix.mulVecLin (A.map star)) := by
        rw [← hker]; exact ⟨x, rfl⟩
      let u : Fin r → 𝕜 := fun a ↦ star ⟪F (cols a), x⟫_𝕜
      have hu_ne : u ≠ 0 := by
        intro hu0; apply hx_ne
        apply injective_analysisFunMap hF; rw [map_zero]; ext j
        change ⟪F j, x⟫_𝕜 = 0
        by_cases hj : j ∈ J
        · have ha0 := congrFun hu0 (eJ.symm ⟨j, hj⟩)
          have hcol_eq : cols (eJ.symm ⟨j, hj⟩) = j :=
            congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)
          simpa [u, hcol_eq] using star_eq_zero.mp ha0
        · exact (Submodule.mem_orthogonal _ x).mp hx_orth (F j)
            (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      have hu_mul : (A.submatrix id cols) *ᵥ u = 0 := by
        ext i
        have hi : ∑ j : Fin N, star (A i j) * ⟪F j, x⟫_𝕜 = 0 := by
          simpa [Matrix.mulVec, dotProduct, analysisFunMap] using
            congrFun (LinearMap.mem_ker.mp hcx_ker) i
        rw [← Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_] at hi
        · rw [← J.sum_coe_sort (fun j ↦ star (A i j) * ⟪F j, x⟫_𝕜)] at hi
          have hconj : ∑ a : Fin r, A i (cols a) * u a =
              star (∑ j : J, star (A i j.1) * ⟪F j.1, x⟫_𝕜) := by
            rw [← Equiv.sum_comp eJ (fun j : J ↦ star (A i j.1) * ⟪F j.1, x⟫_𝕜), star_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by simp [u, cols]
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
          rw [hconj, hi, star_zero]
        · rw [(Submodule.mem_orthogonal _ x).mp hx_orth (F j)
            (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩), mul_zero]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hu_mul⟩
    · obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let c : Fin N → 𝕜 := fun j ↦ if hj : j ∈ J then star (u (eJ.symm ⟨j, hj⟩)) else 0
      have hc_ker : c ∈ LinearMap.ker (Matrix.mulVecLin (A.map star)) := by
        rw [LinearMap.mem_ker]; ext i
        have hi : ∑ a : Fin r, A i (cols a) * u a = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hu_mul i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Pi.zero_apply]
        rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj ↦ by simp [c, hj]),
          ← J.sum_coe_sort (fun j ↦ star (A i j) * c j)]
        have hconj : ∑ j : J, star (A i j.1) * c j.1 =
            star (∑ a : Fin r, A i (cols a) * u a) := by
          rw [← Equiv.sum_comp eJ (fun j : J ↦ star (A i j.1) * c j.1), star_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [c, cols, (eJ a).2]
        rw [hconj, hi, star_zero]
      rw [← hker] at hc_ker
      obtain ⟨x, hx⟩ := hc_ker
      have hx_ne : x ≠ 0 := by
        rintro rfl; rw [map_zero] at hx; apply hu_ne; ext a
        have ha : (if hj : (eJ a).1 ∈ J then star (u (eJ.symm ⟨(eJ a).1, hj⟩)) else 0) = 0 :=
          (congrFun hx (cols a)).symm
        simp only [(eJ a).2, ↓reduceDIte] at ha
        rw [Subtype.coe_eta, Equiv.symm_apply_apply] at ha
        exact star_eq_zero.mp ha
      intro htop; apply hx_ne
      have hx_mem : x ∈ Submodule.span 𝕜 (Set.range fun i : {j // j ∉ J} ↦ F i.1) := by
        rw [htop]; trivial
      have hxx : ⟪x, x⟫_𝕜 = 0 := by
        refine Submodule.span_induction (p := fun w _ ↦ ⟪w, x⟫_𝕜 = 0) ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun a b _ hb ↦ by rw [inner_smul_left, hb, mul_zero]) hx_mem
        rintro _ ⟨j, rfl⟩
        simpa [analysisFunMap, c, j.2] using congrFun hx j.1
      exact inner_self_eq_zero.mp hxx
  rw [isErasureRobust_iff_forall_span_compl_eq_top,
    Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero
      (by simpa [Fintype.card_fin] using hr_lt)]
  refine ⟨fun h cols ↦ ?_, fun h Λ hΛ ↦ ?_⟩
  · let J : Finset (Fin N) := Finset.univ.map cols
    have hJ : J.card = r := by rw [Finset.card_map, Finset.card_fin]
    have hdetJ := (hminor_iff J hJ).mpr (h J (le_of_eq hJ))
    let eJ : Fin r ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ])).symm
    let cols' : Fin r ↪ Fin N := ⟨fun a ↦ (eJ a).1, Subtype.val_injective.comp eJ.injective⟩
    let σ : Equiv.Perm (Fin r) :=
      (Equiv.ofBijective (fun a ↦ ⟨cols a, Finset.mem_map_of_mem cols (Finset.mem_univ a)⟩)
        ⟨fun _ _ hab ↦ cols.injective (Subtype.mk.inj hab), fun ⟨j, hj⟩ ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj; exact ⟨a, rfl⟩⟩).trans eJ.symm
    have hsub : A.submatrix id cols = (A.submatrix id cols').submatrix id σ := by
      ext a b
      have hσb : eJ (σ b) = ⟨cols b, Finset.mem_map_of_mem cols (Finset.mem_univ b)⟩ :=
        eJ.apply_symm_apply _
      have hcol_b : cols' (σ b) = cols b := congrArg Subtype.val hσb
      simp only [Matrix.submatrix_apply, id_eq, hcol_b]
    rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
    exact mul_ne_zero
      (Units.map (Int.castRingHom 𝕜).toMonoidHom (Equiv.Perm.sign σ)).ne_zero hdetJ
  · obtain ⟨J, hΛJ, hJ⟩ := Finset.exists_superset_card_eq
      hΛ (by simpa [Fintype.card_fin] using hr_lt.le)
    have hspJ : Submodule.span 𝕜 (Set.range fun i : {j // j ∉ J} ↦ F i.1) = ⊤ :=
      (hminor_iff J hJ).mp (h _)
    refine eq_top_iff.mpr (hspJ ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, fun hi ↦ i.2 (hΛJ hi)⟩, rfl⟩

end Proposition3Point3

/-! ### 5. Theorem 3.5: Existence of a `k`-Erasure-Robust Dual Frame -/

section Theorem3Point5

private lemma exists_dualFrame_linearIndependent_on {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N : ℕ}
    {F : Fin N → E} (hF : IsFrame 𝕜 F) (I : Finset (Fin N)) (hI : I.card = finrank 𝕜 E) :
    ∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ LinearIndependent 𝕜 (fun i : I ↦ G i.1) := by
  let J : Finset (Fin N) := Iᶜ
  let W_J : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun j : J ↦ F j.1)
  let U : Submodule 𝕜 E := W_Jᗮ
  let Θ_I : U →ₗ[𝕜] (I → 𝕜) :=
    { toFun := fun u i ↦ ⟪F i.1, (u : E)⟫_𝕜
      map_add' := fun u v ↦ funext fun i ↦ inner_add_right (F i.1) (u : E) (v : E)
      map_smul' := fun c u ↦ funext fun i ↦ by simp [inner_smul_right] }
  have hΘ_inj : Function.Injective Θ_I := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Subtype.ext
    apply IsFrame.injective_analysisMap hF
    rw [Submodule.coe_zero, map_zero]
    ext m
    rw [TauCeti.analysisMap_apply, PiLp.zero_apply]
    by_cases hm : m ∈ I
    · exact congrFun hu ⟨m, hm⟩
    · exact (Submodule.mem_orthogonal W_J (u : E)).mp u.2 (F m)
        (Submodule.subset_span ⟨⟨m, Finset.mem_compl.mpr hm⟩, rfl⟩)
  let R_I := LinearMap.range Θ_I
  let e₀ : U ≃ₗ[𝕜] R_I := LinearEquiv.ofInjective Θ_I hΘ_inj
  let L₀ : R_I →ₗ[𝕜] E := U.subtype ∘ₗ e₀.symm.toLinearMap
  have hL₀_inj : Function.Injective L₀ :=
    (Submodule.injective_subtype U).comp e₀.symm.injective
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R_I
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range L₀)
  have hCD_dim : finrank 𝕜 C = finrank 𝕜 D := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := Submodule.finrank_add_eq_of_isCompl hD
    have h3 : finrank 𝕜 (LinearMap.range L₀) = finrank 𝕜 R_I :=
      LinearMap.finrank_range_of_inj hL₀_inj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hI] at h1
    omega
  let eCD : C ≃ₗ[𝕜] D := LinearEquiv.ofFinrankEq C D hCD_dim
  let pRC : (R_I × C) ≃ₗ[𝕜] (I → 𝕜) := Submodule.prodEquivOfIsCompl R_I C hC
  let L_map : (I → 𝕜) →ₗ[𝕜] E :=
    (L₀.coprod (D.subtype ∘ₗ eCD.toLinearMap)) ∘ₗ pRC.symm.toLinearMap
  have hL_inj : Function.Injective L_map := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply pRC.symm.injective; rw [map_zero]
    rcases hrc_eq : pRC.symm v with ⟨r, c⟩
    have hrc : L₀ r + D.subtype (eCD c) = 0 := by
      have hv' : (L₀.coprod (D.subtype ∘ₗ eCD.toLinearMap)) (pRC.symm v) = 0 := hv
      rwa [hrc_eq] at hv'
    have hr0 : L₀ r = 0 := by
      have hmem : L₀ r ∈ LinearMap.range L₀ ⊓ D :=
        ⟨⟨r, rfl⟩, by rw [eq_neg_of_add_eq_zero_left hrc]; exact D.neg_mem (eCD c).2⟩
      rwa [hD.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hc0 : D.subtype (eCD c) = 0 := by simpa [hr0] using hrc
    exact Prod.ext (hL₀_inj (hr0.trans (map_zero L₀).symm))
      (eCD.injective (Subtype.ext (by simpa using hc0)))
  have hL_bij : Function.Bijective L_map := by
    have hdim : finrank 𝕜 (I → 𝕜) = finrank 𝕜 E := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hI]
    exact ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj⟩
  let L : (I → 𝕜) ≃ₗ[𝕜] E := LinearEquiv.ofBijective L_map hL_bij
  have hL_inv : ∀ u : U, L (Θ_I u) = (u : E) := by
    intro u
    have hpair : pRC (⟨Θ_I u, u, rfl⟩, 0) = Θ_I u := by
      change (⟨Θ_I u, u, rfl⟩ : R_I).1 + (0 : C).1 = Θ_I u; simp
    have hsymm : pRC.symm (Θ_I u) = (⟨Θ_I u, u, rfl⟩, 0) := pRC.symm_apply_eq.mpr hpair.symm
    change (L₀.coprod (D.subtype ∘ₗ eCD.toLinearMap)) (pRC.symm (Θ_I u)) = (u : E)
    rw [hsymm]
    simp only [LinearMap.coprod_apply, map_zero, add_zero, L₀, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact congrArg Subtype.val (e₀.symm_apply_apply u)
  let g_I : I → E := fun i ↦ L (Pi.single i (1 : 𝕜))
  have hg_I_li : LinearIndependent 𝕜 g_I := by
    have hfun : g_I = L.toLinearMap ∘ (Pi.basisFun 𝕜 I) :=
      funext fun i ↦ by simp [g_I, Pi.basisFun_apply]
    rw [hfun]; exact (Pi.basisFun 𝕜 I).linearIndependent.map' L.toLinearMap L.ker
  have hL_sum : ∀ v : I → 𝕜, L v = ∑ i : I, v i • g_I i := fun v ↦ by
    have hv : v = ∑ i : I, v i • Pi.single i (1 : 𝕜) := by ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [g_I, map_smul]
  let Θ_I_all : E →ₗ[𝕜] (I → 𝕜) := analysisFunMap 𝕜 (fun i : I ↦ F i.1)
  let T : E →ₗ[𝕜] E := LinearMap.id - L.toLinearMap ∘ₗ Θ_I_all
  let Θ_J : E →ₗ[𝕜] (J → 𝕜) := analysisFunMap 𝕜 (fun j : J ↦ F j.1)
  have hker_le : LinearMap.ker Θ_J ≤ LinearMap.ker T := by
    intro x hx
    have hxU : x ∈ U := by
      rw [Submodule.mem_orthogonal]; intro w hw
      refine Submodule.span_induction (p := fun z _ ↦ ⟪z, x⟫_𝕜 = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
      rintro _ ⟨j, rfl⟩
      exact congrFun (LinearMap.mem_ker.mp hx) j
    rw [LinearMap.mem_ker]
    have hΘ_eq : Θ_I_all x = Θ_I ⟨x, hxU⟩ := rfl
    simp [T, hΘ_eq, hL_inv ⟨x, hxU⟩]
  obtain ⟨M, hM⟩ := (exists_comp_eq_iff_ker_le Θ_J T).mpr hker_le
  let g_J : J → E := fun j ↦ M (Pi.single j (1 : 𝕜))
  have hM_sum : ∀ w : J → 𝕜, M w = ∑ j : J, w j • g_J j := fun w ↦ by
    have hw : w = ∑ j : J, w j • Pi.single j (1 : 𝕜) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp [g_J, map_smul]
  let G : Fin N → E := fun m ↦ if hm : m ∈ I then g_I ⟨m, hm⟩ else g_J ⟨m, Finset.mem_compl.mpr hm⟩
  refine ⟨G, isDualFrame_of_forall_sum_inner_smul hF fun x ↦ ?_, ?_⟩
  · rw [← Finset.sum_add_sum_compl I (fun m ↦ ⟪F m, x⟫_𝕜 • G m)]
    have hsumI : ∑ m ∈ I, ⟪F m, x⟫_𝕜 • G m = ∑ i : I, ⟪F i.1, x⟫_𝕜 • g_I i := by
      rw [← I.sum_coe_sort (fun m ↦ ⟪F m, x⟫_𝕜 • G m)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [G, i.2]
    have hsumJ : ∑ m ∈ Iᶜ, ⟪F m, x⟫_𝕜 • G m = ∑ j : J, ⟪F j.1, x⟫_𝕜 • g_J j := by
      rw [← J.sum_coe_sort (fun m ↦ ⟪F m, x⟫_𝕜 • G m)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [G, Finset.mem_compl.mp j.2]
    have hMx : M (fun j : J ↦ ⟪F j.1, x⟫_𝕜) = T x := LinearMap.congr_fun hM x
    rw [hsumI, hsumJ, ← hL_sum, ← hM_sum, hMx]
    simp [T, Θ_I_all, analysisFunMap]
  · have hGI : (fun i : I ↦ G i.1) = g_I := funext fun i ↦ by simp [G, i.2]
    rwa [hGI]

/-- **Theorem 3.5**: every finite frame `F : Fin N → E` in a
finite-dimensional Hilbert space with `N = Module.finrank 𝕜 E + k` admits a dual frame
`G : Fin N → E` that is `k`-erasure robust. -/
theorem exists_dualFrame_isErasureRobust {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N k : ℕ}
    {F : Fin N → E} (hF : IsFrame 𝕜 F) (hN : N = finrank 𝕜 E + k) :
    ∃ G : Fin N → E, IsDualFrame 𝕜 F G ∧ IsErasureRobust 𝕜 k G := by
  obtain ⟨G₀, hG₀⟩ := IsFrame.exists_isDualFrame hF
  let n := finrank 𝕜 E
  let V : Submodule 𝕜 (Fin N → E) :=
    { carrier := {U | TauCeti.synthesisMap 𝕜 U ∘ₗ TauCeti.analysisMap 𝕜 F = 0}
      zero_mem' := by ext x; simp [TauCeti.synthesisMap_apply]
      add_mem' := fun {U₁ U₂} h₁ h₂ ↦ by
        ext x
        have h1x := LinearMap.congr_fun h₁ x
        have h2x := LinearMap.congr_fun h₂ x
        simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
          Pi.add_apply, smul_add, Finset.sum_add_distrib, LinearMap.zero_apply] at h1x h2x ⊢
        rw [h1x, h2x, add_zero]
      smul_mem' := fun c {U} hU ↦ by
        ext x
        have hUx := LinearMap.congr_fun hU x
        simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
          Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, LinearMap.zero_apply] at hUx ⊢
        rw [hUx, smul_zero] }
  let d := finrank 𝕜 V
  let eV : Module.Basis (Fin d) 𝕜 V := Module.finBasis 𝕜 V
  let bE : Module.Basis (Fin n) 𝕜 E := Module.finBasis 𝕜 E
  let G_param : (Fin d → 𝕜) → Fin N → E := fun c ↦ G₀ + ∑ p : Fin d, c p • (eV p).1
  have hG_dual : ∀ c : Fin d → 𝕜, IsDualFrame 𝕜 F (G_param c) := fun c ↦ by
    refine isDualFrame_of_forall_sum_inner_smul hF fun x ↦ ?_
    have hU : (∑ p : Fin d, c p • (eV p).1) ∈ V :=
      Submodule.sum_mem V fun p _ ↦ V.smul_mem (c p) (eV p).2
    have hUx : ∑ i : Fin N, ⟪F i, x⟫_𝕜 • (∑ p : Fin d, c p • (eV p).1) i = 0 := by
      simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using LinearMap.congr_fun hU x
    simp_rw [G_param, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      IsDualFrame.sum_inner_smul_left hG₀ x, hUx, add_zero]
  have hG_surj : ∀ G : Fin N → E, IsDualFrame 𝕜 F G → ∃ c : Fin d → 𝕜, G_param c = G := by
    intro G hG
    have hU : G - G₀ ∈ V := by
      ext x
      simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
        Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, IsDualFrame.sum_inner_smul_left hG x,
        IsDualFrame.sum_inner_smul_left hG₀ x, sub_self, LinearMap.zero_apply]
    refine ⟨eV.repr ⟨G - G₀, hU⟩, ?_⟩
    have hsum : ∑ p : Fin d, eV.repr ⟨G - G₀, hU⟩ p • eV p = ⟨G - G₀, hU⟩ :=
      eV.sum_repr ⟨G - G₀, hU⟩
    have hsum1 : ∑ p : Fin d, eV.repr ⟨G - G₀, hU⟩ p • (eV p).1 = G - G₀ := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum
    simp [G_param, hsum1]
  let SubIdx := {I : Finset (Fin N) // I.card = n}
  let eI : ∀ I : SubIdx, Fin n ≃ I.1 := fun I ↦
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, I.2])).symm
  let matPoly : SubIdx → Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) 𝕜) := fun I ↦
    Matrix.of fun r s ↦
      MvPolynomial.C (bE.equivFun (G₀ (eI I s).1) r) +
        ∑ p : Fin d, MvPolynomial.C (bE.equivFun ((eV p).1 (eI I s).1) r) * MvPolynomial.X p
  have heval_mat : ∀ (I : SubIdx) (c : Fin d → 𝕜),
      MvPolynomial.eval c (matPoly I).det =
        (Matrix.of fun r s : Fin n ↦ bE.equivFun (G_param c (eI I s).1) r).det := by
    intro I c
    rw [RingHom.map_det]
    congr 1; ext r s
    change MvPolynomial.eval c
      (MvPolynomial.C (bE.equivFun (G₀ (eI I s).1) r) +
        ∑ p : Fin d, MvPolynomial.C (bE.equivFun ((eV p).1 (eI I s).1) r) * MvPolynomial.X p) =
      bE.equivFun (G_param c (eI I s).1) r
    rw [map_add, map_sum, MvPolynomial.eval_C]
    have hsum : ∑ p : Fin d,
        MvPolynomial.eval c (MvPolynomial.C (bE.equivFun ((eV p).1 (eI I s).1) r) *
          MvPolynomial.X p) =
        bE.equivFun ((∑ p : Fin d, c p • (eV p).1) (eI I s).1) r := by
      rw [Finset.sum_apply, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.smul_apply, map_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsum]; dsimp only [G_param]; rw [Pi.add_apply, map_add]; rfl
  have hpoly_ne : ∀ I : SubIdx, (matPoly I).det ≠ 0 := by
    intro I hzero
    obtain ⟨G_I, hG_I, hli_I⟩ := exists_dualFrame_linearIndependent_on hF I.1 I.2
    obtain ⟨c_I, hc_I⟩ := hG_surj G_I hG_I
    have heval0 : MvPolynomial.eval c_I (matPoly I).det = 0 := by rw [hzero, map_zero]
    rw [heval_mat, hc_I] at heval0
    have hcols_li : LinearIndependent 𝕜 (fun s : Fin n ↦ G_I (eI I s).1) :=
      hli_I.comp (eI I) (eI I).injective
    have hrepr_li : LinearIndependent 𝕜
        (Matrix.of fun r s : Fin n ↦ bE.equivFun (G_I (eI I s).1) r).col := by
      have hfun : (Matrix.of fun r s : Fin n ↦ bE.equivFun (G_I (eI I s).1) r).col =
          bE.equivFun.toLinearMap ∘ fun s : Fin n ↦ G_I (eI I s).1 :=
        funext fun _ ↦ funext fun _ ↦ rfl
      rw [hfun]; exact hcols_li.map' bE.equivFun.toLinearMap bE.equivFun.ker
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval0
    have hsum : ∑ s : Fin n, v s •
        (Matrix.of fun r s : Fin n ↦ bE.equivFun (G_I (eI I s).1) r).col s = 0 := by
      ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv_mul r
    exact hv_ne (funext fun s ↦ Fintype.linearIndependent_iff.mp hrepr_li v hsum s)
  obtain ⟨c, hc⟩ := exists_forall_eval_ne_zero (fun I : SubIdx ↦ (matPoly I).det) hpoly_ne
  refine ⟨G_param c, hG_dual c, ?_⟩
  rw [isErasureRobust_iff_isFullSparkFrame (by rw [Fintype.card_fin]; exact hN)]
  refine ⟨IsDualFrame.isFrame_right (hG_dual c), fun S hS ↦ ?_⟩
  let I : SubIdx := ⟨S, hS⟩
  have hdet_ne : (Matrix.of fun r s : Fin n ↦ bE.equivFun (G_param c (eI I s).1) r).det ≠ 0 := by
    rw [← heval_mat I c]; exact hc I
  have hcols_li : LinearIndependent 𝕜
      (Matrix.of fun r s : Fin n ↦ bE.equivFun (G_param c (eI I s).1) r).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne
  have hfun : (Matrix.of fun r s : Fin n ↦ bE.equivFun (G_param c (eI I s).1) r).col =
      bE.equivFun.toLinearMap ∘ fun s : Fin n ↦ G_param c (eI I s).1 :=
    funext fun _ ↦ funext fun _ ↦ rfl
  rw [hfun] at hcols_li
  have hli_eI : LinearIndependent 𝕜 (fun s : Fin n ↦ G_param c (eI I s).1) :=
    LinearIndependent.of_comp bE.equivFun.toLinearMap hcols_li
  have hcomp : (fun i : S ↦ G_param c i.1) =
      (fun s : Fin n ↦ G_param c (eI I s).1) ∘ (eI I).symm :=
    funext fun i ↦ by
      change G_param c i.1 = G_param c (eI I ((eI I).symm i)).1
      rw [(eI I).apply_symm_apply]
  rw [hcomp]; exact hli_eI.comp (eI I).symm (eI I).symm.injective

end Theorem3Point5

/-! ### 6. Example 3.7 -/

section Example3Point7

/-- Frame `F = {(1,0), (1,0), (0,1), (0,1)}` in `EuclideanSpace ℝ (Fin 2)` from Example 3.7. -/
def ex37Frame : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `ex37Frame`. -/
@[simp]
theorem ex37Frame_def :
    ex37Frame = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 1]] := by
  unfold ex37Frame; rfl

/-- `2`-erasure-robust dual frame `G = {(1,1), (0,-1), (1,3), (-1,-2)}` from Example 3.7. -/
def ex37Dual : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, -1],
    WithLp.toLp 2 ![1, 3], WithLp.toLp 2 ![-1, -2]]

/-- Definitional equation for `ex37Dual`. -/
@[simp]
theorem ex37Dual_def :
    ex37Dual = ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, -1],
      WithLp.toLp 2 ![1, 3], WithLp.toLp 2 ![-1, -2]] := by
  unfold ex37Dual; rfl

private lemma span_finTwo_pair_eq_top {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) : Submodule.span ℝ {u, v} = ⊤ := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hc
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
    have hc0 : (u 0 * v 1 - u 1 * v 0) * c 0 = 0 := by linear_combination v 1 * h0 - v 0 * h1
    have hc1 : (u 0 * v 1 - u 1 * v 0) * c 1 = 0 := by linear_combination -u 1 * h0 + u 0 * h1
    fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_left hdet
    · exact (mul_eq_zero.mp hc1).resolve_left hdet
  have hrng : Set.range (![u, v] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = {u, v} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hfr : finrank ℝ (Submodule.span ℝ {u, v}) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  exact Submodule.eq_top_of_finrank_eq hfr

private lemma isFullSparkFrame_finTwo_of_pair_det {n : ℕ} (hn : 2 ≤ n)
    {F : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hdet : ∀ a b : Fin n, a ≠ b → F a 0 * F b 1 - F a 1 * F b 0 ≠ 0) :
    IsFullSparkFrame ℝ F := by
  have hpair : ∀ S : Finset (Fin n), S.card = 2 →
      Submodule.span ℝ (Set.range fun i : S ↦ F i.1) = ⊤ := by
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    have hrng : Set.range (fun i : ({a, b} : Finset (Fin n)) ↦ F i.1) = {F a, F b} := by
      ext x; simp [Subtype.exists, eq_comm]
    rw [hrng]; exact span_finTwo_pair_eq_top (hdet a b hab)
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := 2) (by simpa using hn)
  have hsp : Submodule.span ℝ (Set.range F) = ⊤ :=
    eq_top_iff.mpr ((hpair S₀ hS₀) ▸ Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩))
  refine isFullSparkFrame_iff_forall_span_eq_top.mpr
    ⟨isFrame_iff_surjective_synthesisMap.mpr ?_, fun S hS ↦ ?_⟩
  · rw [← LinearMap.range_eq_top, TauCeti.range_synthesisMap, hsp]
  · rw [finrank_euclideanSpace_fin] at hS; exact hpair S hS

/-- `ex37Frame` is a frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_ex37Frame : IsFrame ℝ ex37Frame :=
  isFrame_finTwo_of_pair_det 0 2 (by norm_num)

/-- `ex37Frame` is not `2`-erasure robust (erasing `{2, 3}` collapses the span to `span {(1, 0)}`).
-/
theorem not_isErasureRobust_ex37Frame : ¬ IsErasureRobust ℝ 2 ex37Frame := by
  intro hrob
  have hsp := isErasureRobust_iff_forall_span_compl_eq_top.mp hrob {2, 3} (by simp)
  have hmem : WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) ∈
      Submodule.span ℝ (Set.range fun i : {j : Fin 4 // j ∉ ({2, 3} : Finset (Fin 4))} ↦
        ex37Frame i.1) := by rw [hsp]; trivial
  have hcoord : ∀ v ∈ Submodule.span ℝ (Set.range fun i :
      {j : Fin 4 // j ∉ ({2, 3} : Finset (Fin 4))} ↦ ex37Frame i.1), v 1 = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp only [PiLp.add_apply]; linarith)
      (fun c a _ ha ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; rw [ha, mul_zero]) hv
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    fin_cases i <;> simp at hi ⊢
  have h1 := hcoord _ hmem; norm_num at h1

/-- `ex37Dual` is a dual frame of `ex37Frame`. -/
theorem isDualFrame_ex37 : IsDualFrame ℝ ex37Frame ex37Dual := by
  refine isDualFrame_of_forall_sum_inner_smul isFrame_ex37Frame fun x ↦ ?_
  ext c; fin_cases c <;> simp [Fin.sum_univ_four, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- `ex37Dual` is `2`-erasure robust on `EuclideanSpace ℝ (Fin 2)` (Example 3.7). -/
theorem isErasureRobust_ex37Dual : IsErasureRobust ℝ 2 ex37Dual := by
  rw [isErasureRobust_iff_isFullSparkFrame (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
  exact isFullSparkFrame_finTwo_of_pair_det (by decide) fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num

end Example3Point7

/-! ### 7. Theorem 3.8: Total Nonsingularity Characterization of `m`-Erasure Robustness -/

section Theorem3Point8

/-- **Theorem 3.8**: for a finite frame `F : Fin N → E` in a finite-dimensional Hilbert space and
`1 ≤ m ≤ N - Module.finrank 𝕜 E`, `F` is `m`-erasure robust if and only if there exists a totally
nonsingular matrix `A : Matrix (Fin m) (Fin N) 𝕜` such that `F` has vanishing `A`-moment. -/
theorem isErasureRobust_iff_exists_isTotallyNonsingular {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {N m : ℕ}
    {F : Fin N → E} (hF : IsFrame 𝕜 F) (hm1 : 1 ≤ m) (hm2 : m ≤ N - finrank 𝕜 E) :
    IsErasureRobust 𝕜 m F ↔
      ∃ A : Matrix (Fin m) (Fin N) 𝕜, HasVanishingAMoment 𝕜 A F ∧ IsTotallyNonsingular A := by
  refine ⟨fun hrob ↦ ?_, fun ⟨A, hAF, hTN⟩ ↦ ?_⟩
  · by_cases hdim0 : finrank 𝕜 E = 0
    · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim0
      let V0 : Matrix (Fin m) (Fin N) ℝ := vandermondeRect m (fun j : Fin N ↦ (j.1 : ℝ) + 1)
      have hTN0 : IsTotallyNonsingular V0 := isTotallyNonsingular_vandermondeRect m
        (fun _ _ h ↦ Fin.ext (Nat.cast_injective (add_right_cancel h))) (fun _ ↦ by positivity)
      refine ⟨V0.map (algebraMap ℝ 𝕜), fun _ ↦ Subsingleton.elim _ _,
        hTN0.map (RingHom.injective (algebraMap ℝ 𝕜))⟩
    · have hpos : 0 < finrank 𝕜 E := Nat.pos_of_ne_zero hdim0
      let r := N - finrank 𝕜 E
      obtain ⟨A₀, hA₀_li, hA₀F⟩ := exists_vanishingAMoment_matrix hF (r := r) rfl
      have hker := range_analysisFunMap_eq_ker_mulVecLin_star hF (r := r) rfl hA₀_li hA₀F
      have hcols_li : ∀ S : Finset (Fin N), S.card ≤ m →
          LinearIndependent 𝕜 (fun j : S ↦ (A₀.map star).col j.1) := by
        intro S hS; rw [Fintype.linearIndependent_iff]; intro c hc
        let c' : Fin N → 𝕜 := fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0
        have hc'_ker : c' ∈ LinearMap.ker (Matrix.mulVecLin (A₀.map star)) := by
          rw [LinearMap.mem_ker]; ext i
          have hi := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
            Pi.zero_apply] at hi
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [c', hj]),
            ← S.sum_coe_sort (fun j ↦ (A₀.map star) i j * c' j)]
          simpa [c', mul_comm] using hi
        rw [← hker] at hc'_ker
        obtain ⟨x, hx⟩ := hc'_ker
        have hsp : Submodule.span 𝕜 (Set.range fun i : {j // j ∉ S} ↦ F i.1) = ⊤ :=
          isErasureRobust_iff_forall_span_compl_eq_top.mp hrob S hS
        have hx0 : x = 0 := by
          have hx_mem : x ∈ Submodule.span 𝕜 (Set.range fun i : {j // j ∉ S} ↦ F i.1) := by
            rw [hsp]; trivial
          have hxx : ⟪x, x⟫_𝕜 = 0 := by
            refine Submodule.span_induction (p := fun w _ ↦ ⟪w, x⟫_𝕜 = 0) ?_ (by simp)
              (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
              (fun a b _ hb ↦ by rw [inner_smul_left, hb, mul_zero]) hx_mem
            rintro _ ⟨j, rfl⟩
            simpa [analysisFunMap, c', j.2] using congrFun hx j.1
          exact inner_self_eq_zero.mp hxx
        subst hx0; rw [map_zero] at hx; intro j
        have hj := congrFun hx j.1
        simp only [c', j.2, ↓reduceDIte, Pi.zero_apply] at hj
        exact hj.symm
      let MinorIdx := {t : Σ s : Fin (m + 1), (Fin s.1 ↪ Fin m) × (Fin s.1 ↪ Fin N) //
        1 ≤ t.1.1}
      let B_poly : Matrix (Fin m) (Fin r) (MvPolynomial (Fin m × Fin r) 𝕜) :=
        Matrix.of fun i l ↦ MvPolynomial.X (i, l)
      let A_poly : Matrix (Fin m) (Fin N) (MvPolynomial (Fin m × Fin r) 𝕜) :=
        B_poly * (A₀.map star).map MvPolynomial.C
      let minorPoly : MinorIdx → MvPolynomial (Fin m × Fin r) 𝕜 := fun t ↦
        (A_poly.submatrix t.1.2.1 t.1.2.2).det
      have hminor_ne : ∀ t : MinorIdx, minorPoly t ≠ 0 := by
        intro t hzero
        rcases t with ⟨⟨⟨s, hs_lt⟩, rows, cols⟩, hs1⟩
        let S : Finset (Fin N) := Finset.univ.map cols
        have hS : S.card ≤ m := by rw [Finset.card_map, Finset.card_fin]; omega
        have hS_li : LinearIndependent 𝕜 (fun j : S ↦ (A₀.map star).col j.1) := hcols_li S hS
        let eS : Fin s ≃ S :=
          Equiv.ofBijective (fun b ↦ ⟨cols b, Finset.mem_map_of_mem cols (Finset.mem_univ b)⟩)
            ⟨fun _ _ hab ↦ cols.injective (Subtype.mk.inj hab), fun ⟨j, hj⟩ ↦ by
              obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hj; exact ⟨b, rfl⟩⟩
        have hcols_s_li : LinearIndependent 𝕜 (fun b : Fin s ↦ (A₀.map star).col (cols b)) :=
          hS_li.comp eS eS.injective
        let K_cols : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜) :=
          { toFun := fun w b ↦ ∑ l : Fin r, w l * (A₀.map star) l (cols b)
            map_add' := fun w₁ w₂ ↦ funext fun b ↦ by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun a w ↦ funext fun b ↦ by simp [mul_assoc, Finset.mul_sum] }
        have hK_surj : Function.Surjective K_cols := by
          rw [← LinearMap.range_eq_top]
          by_contra hne_top
          obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top
            (p := LinearMap.range K_cols) (lt_top_iff_ne_top.mpr hne_top)
          have hdep : ∑ b : Fin s, φ (Pi.single b (1 : 𝕜)) • (A₀.map star).col (cols b) = 0 := by
            ext l
            let e_l : Fin r → 𝕜 := Pi.single l (1 : 𝕜)
            have hl := hφ_ker (x := K_cols e_l) ⟨e_l, rfl⟩
            rw [LinearMap.mem_ker] at hl
            have hK_l : K_cols e_l =
                ∑ b : Fin s, (A₀.map star) l (cols b) • Pi.single b (1 : 𝕜) := by
              ext b; simp [K_cols, e_l, Pi.single_apply]
            rw [hK_l, map_sum] at hl
            simpa [smul_eq_mul, mul_comm] using hl
          apply hφ_ne
          refine LinearMap.ext fun w ↦ ?_
          have hw : w = ∑ b : Fin s, w b • Pi.single b (1 : 𝕜) := by ext b; simp [Pi.single_apply]
          rw [hw, map_sum]
          simp [Fintype.linearIndependent_iff.mp hcols_s_li _ hdep]
        have hex_row : ∀ a : Fin s, ∃ w : Fin r → 𝕜, K_cols w = Pi.single a (1 : 𝕜) := fun a ↦
          hK_surj (Pi.single a (1 : 𝕜))
        let B₀ : Matrix (Fin m) (Fin r) 𝕜 := Matrix.of fun i l ↦
          if h : ∃ a : Fin s, rows a = i then (hex_row (Classical.choose h)).choose l else 0
        let x₀ : Fin m × Fin r → 𝕜 := fun p ↦ B₀ p.1 p.2
        have heval_sub : (MvPolynomial.eval x₀).mapMatrix (A_poly.submatrix rows cols) = 1 := by
          ext a b
          change MvPolynomial.eval x₀
            (∑ l : Fin r, MvPolynomial.X (rows a, l) *
              MvPolynomial.C ((A₀.map star) l (cols b))) = (1 : Matrix (Fin s) (Fin s) 𝕜) a b
          simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, x₀, B₀,
            Matrix.of_apply]
          split_ifs with h
          · have ha_eq : Classical.choose h = a := rows.injective (Classical.choose_spec h)
            have hsum_eq : ∑ l : Fin r, (hex_row (Classical.choose h)).choose l *
                (A₀.map star) l (cols b) = K_cols (hex_row a).choose b := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [congrArg (fun a' ↦ (hex_row a').choose l) ha_eq]
            rw [hsum_eq, (hex_row a).choose_spec, Pi.single_apply, Matrix.one_apply]
            by_cases hba : b = a
            · subst hba; simp
            · have hab' : a ≠ b := Ne.symm hba
              simp [hba, hab']
          · exact absurd ⟨a, rfl⟩ h
        have hdet1 : MvPolynomial.eval x₀ (A_poly.submatrix rows cols).det = 1 := by
          rw [RingHom.map_det, heval_sub, Matrix.det_one]
        have h0 := congrArg (MvPolynomial.eval x₀) hzero
        simp only [minorPoly, map_zero] at h0; rw [h0] at hdet1; exact zero_ne_one hdet1
      obtain ⟨x, hx⟩ := exists_forall_eval_ne_zero minorPoly hminor_ne
      let B : Matrix (Fin m) (Fin r) 𝕜 := Matrix.of fun i l ↦ x (i, l)
      have hTN_star : IsTotallyNonsingular (B * (A₀.map star)) := by
        intro s rows cols hrows hcols
        by_cases hs0 : s = 0
        · subst hs0; simp [Matrix.det_isEmpty]
        · have hs_lt : s < m + 1 := by
            have hle := Fintype.card_le_of_injective rows hrows
            simp only [Fintype.card_fin] at hle; omega
          let q : MinorIdx := ⟨⟨⟨s, hs_lt⟩, ⟨rows, hrows⟩, ⟨cols, hcols⟩⟩, Nat.pos_of_ne_zero hs0⟩
          have heval_q : MvPolynomial.eval x (minorPoly q) =
              ((B * (A₀.map star)).submatrix rows cols).det := by
            simp only [minorPoly, RingHom.map_det]
            congr 1; ext a b
            change MvPolynomial.eval x
              (∑ l : Fin r, MvPolynomial.X (rows a, l) *
                MvPolynomial.C ((A₀.map star) l (cols b))) =
              ((B * (A₀.map star)).submatrix rows cols) a b
            simp [B, Matrix.mul_apply]
          rw [← heval_q]; exact hx q
      have hA_eq : (B * (A₀.map star)).map (starRingEnd 𝕜) = (B.map (starRingEnd 𝕜)) * A₀ := by
        ext i j; simp [Matrix.mul_apply]
      refine ⟨(B.map (starRingEnd 𝕜)) * A₀, hA₀F.mul_left, ?_⟩
      rw [← hA_eq]; exact hTN_star.map (RingHom.injective (starRingEnd 𝕜))
  · by_cases hdim0 : finrank 𝕜 E = 0
    · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim0
      refine isErasureRobust_iff_forall_span_compl_eq_top.mpr fun _ _ ↦ ?_
      exact Submodule.eq_top_iff'.mpr fun x ↦ by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · have hpos : 0 < finrank 𝕜 E := Nat.pos_of_ne_zero hdim0
      have hm_lt : m < N := by omega
      have hspark : A.IsFullSpark := hTN.isFullSpark (by simpa [Fintype.card_fin] using hm_lt)
      refine isErasureRobust_iff_forall_span_compl_eq_top.mpr fun Λ hΛ ↦ ?_
      by_contra hspan
      have horth_ne : (Submodule.span 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1))ᗮ ≠ ⊥ := by
        intro hbot; apply hspan
        calc Submodule.span 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1)
            = (Submodule.span 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1))ᗮᗮ :=
              (Submodule.span 𝕜 _).orthogonal_orthogonal.symm
          _ = (⊥ : Submodule 𝕜 E)ᗮ := by rw [hbot]
          _ = ⊤ := Submodule.bot_orthogonal_eq_top
      obtain ⟨x, hx_orth, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      have hsum_zero : ∑ j ∈ Λ, ⟪x, F j⟫_𝕜 • A.col j = 0 := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
        have hAFi : ⟪x, ∑ j : Fin N, A i j • F j⟫_𝕜 = 0 := by rw [hAF i, inner_zero_right]
        rw [inner_sum] at hAFi; simp_rw [inner_smul_right] at hAFi
        rw [← Finset.sum_subset (Finset.subset_univ Λ) fun j _ hj ↦ ?_] at hAFi
        · simpa [mul_comm] using hAFi
        · have hj_orth := (Submodule.mem_orthogonal _ x).mp hx_orth (F j)
            (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
          rw [show ⟪x, F j⟫_𝕜 = 0 by rw [← inner_conj_symm, hj_orth, map_zero], mul_zero]
      have hex_ne : ∃ j ∈ Λ, ⟪x, F j⟫_𝕜 ≠ 0 := by
        by_contra hall0; push Not at hall0; apply hx_ne
        apply injective_analysisFunMap hF; rw [map_zero]; ext j
        change ⟪F j, x⟫_𝕜 = 0
        by_cases hj : j ∈ Λ
        · rw [← inner_conj_symm, hall0 j hj, map_zero]
        · exact (Submodule.mem_orthogonal _ x).mp hx_orth (F j)
            (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      have hdep : A.IsLinearlyDependentSubfamily Λ := by
        rw [Matrix.isLinearlyDependentSubfamily_iff_exists_sum_eq_zero]
        refine ⟨fun j ↦ ⟪x, F j⟫_𝕜, hex_ne, ?_⟩
        ext i; simpa [Matrix.frameCol_apply] using congrFun hsum_zero i
      exact (Matrix.isFullSpark_iff_forall_card_le
        (by simpa [Fintype.card_fin] using hm_lt)).mp hspark Λ
        (by simpa [Fintype.card_fin] using hΛ) hdep

end Theorem3Point8

/-! ### 8. Algorithm 3.4 & Example 3.9 -/

section Algorithm3Point4

private lemma exists_inj_det_eval_ne_zero {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] :
    ∀ {s : ℕ} (f : Fin s → Polynomial 𝕜), LinearIndependent 𝕜 f →
      ∃ z : Fin s → 𝕜, Function.Injective z ∧
        (Matrix.of fun a b : Fin s ↦ (f b).eval (z a)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, fun a ↦ Fin.elim0 a, by simp [Matrix.det_isEmpty]⟩
  | s + 1, f, hf => by
    classical
    have hinit_li : LinearIndependent 𝕜 (Fin.init f) :=
      hf.comp Fin.castSucc (Fin.castSucc_injective s)
    obtain ⟨z', hz'_inj, hdet'⟩ := exists_inj_det_eval_ne_zero (Fin.init f) hinit_li
    let M_poly : Matrix (Fin (s + 1)) (Fin (s + 1)) (Polynomial 𝕜) :=
      Matrix.of fun a b : Fin (s + 1) ↦
        Fin.lastCases (f b) (fun a' ↦ Polynomial.C ((f b).eval (z' a'))) a
    have hM_ne : M_poly.det ≠ 0 := by
      rw [Matrix.det_succ_row M_poly (Fin.last s)]
      have hsub_last : M_poly.submatrix (Fin.last s).succAbove (Fin.last s).succAbove =
          Polynomial.C.mapMatrix (Matrix.of fun a b : Fin s ↦ (f b.castSucc).eval (z' a)) := by
        ext a b; simp [M_poly]
      have hlast_coeff : (-1 : Polynomial 𝕜) ^ ((Fin.last s).1 + (Fin.last s).1) *
          (M_poly.submatrix (Fin.last s).succAbove (Fin.last s).succAbove).det ≠ 0 := by
        rw [hsub_last, ← Polynomial.C.map_det]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          (Polynomial.C_ne_zero.mpr hdet')
      have hsum_eq : ∑ b : Fin (s + 1), (-1 : Polynomial 𝕜) ^ ((Fin.last s).1 + b.1) *
          M_poly (Fin.last s) b * (M_poly.submatrix (Fin.last s).succAbove b.succAbove).det =
          ∑ b : Fin (s + 1),
            ((-1 : 𝕜) ^ ((Fin.last s).1 + b.1) *
              ((Matrix.of fun a (j : Fin s) ↦
                (f (b.succAbove j)).eval (z' a)).det)) • f b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hsub_b : M_poly.submatrix (Fin.last s).succAbove b.succAbove =
            Polynomial.C.mapMatrix
              (Matrix.of fun a (j : Fin s) ↦ (f (b.succAbove j)).eval (z' a)) := by
          ext a j; simp [M_poly]
        have hlast_b : M_poly (Fin.last s) b = f b := by simp [M_poly]
        rw [hlast_b, hsub_b, ← Polynomial.C.map_det, Polynomial.smul_eq_C_mul]
        simp only [map_mul, map_pow, map_neg, map_one]; ring
      intro hdet0
      rw [hsum_eq] at hdet0
      have hc0 : (-1 : 𝕜) ^ ((Fin.last s).1 + (Fin.last s).1) *
          (Matrix.of fun a b : Fin s ↦ (f b.castSucc).eval (z' a)).det = 0 := by
        simpa [Fin.succAbove_last] using Fintype.linearIndependent_iff.mp hf _ hdet0 (Fin.last s)
      apply hlast_coeff
      rw [hsub_last, ← Polynomial.C.map_det, ← map_one Polynomial.C, ← map_neg, ← map_pow,
        ← map_mul, hc0, map_zero]
    let bad : Finset 𝕜 := (Finset.univ.image z') ∪ M_poly.det.roots.toFinset
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset bad
    have hw_not_mem : w ∉ Finset.univ.image z' := fun h ↦ hw (Finset.mem_union_left _ h)
    have hw_eval : M_poly.det.eval w ≠ 0 := by
      intro hev
      apply fun h ↦ hw (Finset.mem_union_right _ h)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hM_ne]
      exact hev
    let z : Fin (s + 1) → 𝕜 := Fin.snoc z' w
    have hnot_w : ∀ a' : Fin s, z a'.castSucc ≠ z (Fin.last s) := fun a' h ↦
      hw_not_mem (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, by simpa [z] using h⟩)
    refine ⟨z, ?_, ?_⟩
    · intro a b hab
      revert a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) <;> refine Fin.lastCases ?_ (fun b' ↦ ?_)
      · intro _; rfl
      · intro hab; exact absurd hab.symm (hnot_w b')
      · intro hab; exact absurd hab (hnot_w a')
      · intro hab
        dsimp only [z] at hab
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hz'_inj hab)
    · have heval_mat : (Polynomial.evalRingHom w).mapMatrix M_poly =
          Matrix.of fun a b : Fin (s + 1) ↦ (f b).eval (z a) := by
        ext a b; refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> simp [M_poly, z]
      rw [← heval_mat, ← (Polynomial.evalRingHom w).map_det]; exact hw_eval

/-- **Algorithm 3.4** (`exists_vandermonde_mul_isTotallyNonsingular`): given a full-spark matrix
`B : Matrix (Fin m) (Fin N) 𝕜` such that `F` has vanishing `B`-moment, there exist pairwise
distinct evaluation nodes `t : Fin m → 𝕜` such that `A = Matrix.vandermonde t * B` satisfies
`HasVanishingAMoment 𝕜 A F` and `IsTotallyNonsingular A`. -/
theorem exists_vandermonde_mul_isTotallyNonsingular {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {m N : ℕ}
    {B : Matrix (Fin m) (Fin N) 𝕜} {F : Fin N → E}
    (hB_spark : B.IsFullSpark) (hBF : HasVanishingAMoment 𝕜 B F) :
    ∃ t : Fin m → 𝕜, Function.Injective t ∧
      HasVanishingAMoment 𝕜 (Matrix.vandermonde t * B) F ∧
      IsTotallyNonsingular (Matrix.vandermonde t * B) := by
  classical
  let p : Fin N → Polynomial 𝕜 := fun j ↦ ∑ l : Fin m, Polynomial.C (B l j) * Polynomial.X ^ l.1
  have hp_eval : ∀ (x : 𝕜) (j : Fin N), (p j).eval x = ∑ l : Fin m, x ^ l.1 * B l j := by
    intro x j
    change (Polynomial.evalRingHom x) (p j) = _
    simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  let Query :=
    (Σ s : Fin (m + 1), (Fin s.1 ↪ Fin m) × (Fin s.1 ↪ Fin N)) ⊕ {q : Fin m × Fin m // q.1 ≠ q.2}
  let qPoly : Query → MvPolynomial (Fin m) 𝕜
    | Sum.inl ⟨s, rows, cols⟩ =>
        (Matrix.of fun a b : Fin s.1 ↦
          ∑ l : Fin m, MvPolynomial.C (B l (cols b)) * MvPolynomial.X (rows a) ^ l.1).det
    | Sum.inr ⟨(i, j), _⟩ => MvPolynomial.X i - MvPolynomial.X j
  have hq_ne : ∀ q : Query, qPoly q ≠ 0 := by
    rintro (⟨⟨s, hs_lt⟩, rows, cols⟩ | ⟨⟨i, j⟩, hij⟩)
    · by_cases hs0 : s = 0
      · subst hs0; simp [qPoly, Matrix.det_isEmpty]
      · let S : Finset (Fin N) := Finset.univ.map cols
        have hS : S.card ≤ Fintype.card (Fin m) := by
          rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]; omega
        have hS_indep : ¬ B.IsLinearlyDependentSubfamily S :=
          (Matrix.isFullSpark_iff_forall_card_le hB_spark.card_lt).mp hB_spark S hS
        rw [Matrix.isLinearlyDependentSubfamily_iff, not_not] at hS_indep
        let eS : Fin s ≃ S :=
          Equiv.ofBijective (fun b ↦ ⟨cols b, Finset.mem_map_of_mem cols (Finset.mem_univ b)⟩)
            ⟨fun _ _ hab ↦ cols.injective (Subtype.mk.inj hab), fun ⟨j, hj⟩ ↦ by
              obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hj; exact ⟨b, rfl⟩⟩
        have hcols_li : LinearIndependent 𝕜 (fun b : Fin s ↦ frameCol B (cols b)) :=
          hS_indep.comp eS eS.injective
        have hp_li : LinearIndependent 𝕜 (fun b : Fin s ↦ p (cols b)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hcol_sum : ∑ b : Fin s, c b • frameCol B (cols b) = 0 := by
            refine PiLp.ext fun l ↦ ?_
            have hl := congrArg (Polynomial.lcoeff 𝕜 l.1) hc
            simp only [map_sum, map_smul, map_zero, Polynomial.lcoeff_apply, smul_eq_mul,
              p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              mul_ite, mul_one, mul_zero, Fin.val_eq_val, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte] at hl
            simpa [frameCol_apply] using hl
          exact Fintype.linearIndependent_iff.mp hcols_li c hcol_sum
        obtain ⟨z, _, hz_det⟩ := exists_inj_det_eval_ne_zero (fun b : Fin s ↦ p (cols b)) hp_li
        let t₀ : Fin m → 𝕜 := fun r ↦
          if h : ∃ a : Fin s, rows a = r then z (Classical.choose h) else 0
        intro hzero
        have hev0 : MvPolynomial.eval t₀ (qPoly (Sum.inl ⟨⟨s, hs_lt⟩, rows, cols⟩)) = 0 := by
          rw [hzero, map_zero]
        have hev_eq : MvPolynomial.eval t₀ (qPoly (Sum.inl ⟨⟨s, hs_lt⟩, rows, cols⟩)) =
            (Matrix.of fun a b : Fin s ↦ (p (cols b)).eval (z a)).det := by
          simp only [qPoly, RingHom.map_det]
          congr 1; ext a b
          change MvPolynomial.eval t₀
            (∑ l : Fin m, MvPolynomial.C (B l (cols b)) * MvPolynomial.X (rows a) ^ l.1) =
            (p (cols b)).eval (z a)
          simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, t₀]
          split_ifs with h
          · have ha_eq : Classical.choose h = a := rows.injective (Classical.choose_spec h)
            generalize Classical.choose h = a' at ha_eq ⊢; subst ha_eq
            rw [hp_eval]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
          · exact absurd ⟨a, rfl⟩ h
        rw [hev_eq] at hev0; exact hz_det hev0
    · intro hzero
      let δ : Fin m → 𝕜 := fun r ↦ if r = i then 1 else 0
      have hev := congrArg (MvPolynomial.eval δ) hzero
      simp [qPoly, δ, hij.symm] at hev
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero qPoly hq_ne
  refine ⟨t, fun i j hij_eq ↦ ?_, hBF.mul_left, fun s rows cols hrows hcols ↦ ?_⟩
  · by_contra hij
    have hne := ht (Sum.inr ⟨(i, j), hij⟩)
    simp [qPoly, hij_eq] at hne
  · by_cases hs0 : s = 0
    · subst hs0; simp [Matrix.det_isEmpty]
    · have hs_lt : s < m + 1 := by
        have hle := Fintype.card_le_of_injective rows hrows
        simp only [Fintype.card_fin] at hle; omega
      let q : Query := Sum.inl ⟨⟨s, hs_lt⟩, ⟨rows, hrows⟩, ⟨cols, hcols⟩⟩
      have hev_q : MvPolynomial.eval t (qPoly q) =
          ((Matrix.vandermonde t * B).submatrix rows cols).det := by
        simp only [qPoly, q, RingHom.map_det]
        congr 1; ext a b
        change MvPolynomial.eval t
          (∑ l : Fin m, MvPolynomial.C (B l (cols b)) * MvPolynomial.X (rows a) ^ l.1) =
          ((Matrix.vandermonde t * B).submatrix rows cols) a b
        simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.submatrix_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
        exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [← hev_q]; exact ht q

/-- Frame `F = {(-1,-1), (-1,-2), (1,0), (0,1)}` in `EuclideanSpace ℝ (Fin 2)` from Example 3.9. -/
def ex39Frame : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![-1, -2],
    WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional equation for `ex39Frame`. -/
@[simp]
theorem ex39Frame_def :
    ex39Frame = ![WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![-1, -2],
      WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  unfold ex39Frame; rfl

/-- Initial full-spark relation matrix `B = [[1, 0, 1, 1], [0, 1, 1, 2]]` from Example 3.9. -/
def ex39BaseMatrix : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 1, 1; 0, 1, 1, 2]

/-- Definitional equation for `ex39BaseMatrix`. -/
@[simp]
theorem ex39BaseMatrix_def : ex39BaseMatrix = !![1, 0, 1, 1; 0, 1, 1, 2] := by
  unfold ex39BaseMatrix; rfl

/-- Vandermonde nodes `t = ![1, 3]` from Example 3.9. -/
def ex39Nodes : Fin 2 → ℝ := ![1, 3]

/-- Definitional equation for `ex39Nodes`. -/
@[simp]
theorem ex39Nodes_def : ex39Nodes = ![1, 3] := by unfold ex39Nodes; rfl

/-- Totally nonsingular relation matrix `A = [[1, 1, 2, 3], [1, 3, 4, 7]]` from Example 3.9. -/
def ex39Matrix : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 2, 3; 1, 3, 4, 7]

/-- Definitional equation for `ex39Matrix`. -/
@[simp]
theorem ex39Matrix_def : ex39Matrix = !![1, 1, 2, 3; 1, 3, 4, 7] := by
  unfold ex39Matrix; rfl

/-- `Matrix.vandermonde ex39Nodes * ex39BaseMatrix` equals `ex39Matrix`. -/
theorem vandermonde_mul_ex39BaseMatrix :
    Matrix.vandermonde ex39Nodes * ex39BaseMatrix = ex39Matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num

/-- `ex39Frame` is `2`-erasure robust on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isErasureRobust_ex39Frame : IsErasureRobust ℝ 2 ex39Frame := by
  rw [isErasureRobust_iff_isFullSparkFrame (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
  exact isFullSparkFrame_finTwo_of_pair_det (by decide) fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num

/-- `ex39Frame` has vanishing `ex39BaseMatrix`-moment. -/
theorem hasVanishingAMoment_ex39BaseMatrix : HasVanishingAMoment ℝ ex39BaseMatrix ex39Frame := by
  intro i; ext c; fin_cases i <;> fin_cases c <;> simp [Fin.sum_univ_four]

/-- `ex39BaseMatrix` is not totally nonsingular (its `(0, 1)` entry is `0`). -/
theorem not_isTotallyNonsingular_ex39BaseMatrix : ¬ IsTotallyNonsingular ex39BaseMatrix := by
  intro hTN
  have hdet := hTN (rows := fun _ : Fin 1 ↦ (0 : Fin 2)) (cols := fun _ : Fin 1 ↦ (1 : Fin 4))
    (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b)
  simp at hdet

/-- `ex39Frame` has vanishing `ex39Matrix`-moment. -/
theorem hasVanishingAMoment_ex39Matrix : HasVanishingAMoment ℝ ex39Matrix ex39Frame := by
  rw [← vandermonde_mul_ex39BaseMatrix]; exact hasVanishingAMoment_ex39BaseMatrix.mul_left

/-- `ex39Matrix` is totally nonsingular (Example 3.9). -/
theorem isTotallyNonsingular_ex39Matrix : IsTotallyNonsingular ex39Matrix := by
  intro s rows cols hrows hcols
  have hs_le : s ≤ 2 := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows
  interval_cases s
  · simp [Matrix.det_isEmpty]
  · simp only [Matrix.det_fin_one, Matrix.submatrix_apply]
    generalize rows 0 = r, cols 0 = c; fin_cases r <;> fin_cases c <;> norm_num
  · simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
    have hr : rows 0 ≠ rows 1 := fun h ↦ absurd (hrows h) (by decide)
    have hc : cols 0 ≠ cols 1 := fun h ↦ absurd (hcols h) (by decide)
    generalize rows 0 = r₀, rows 1 = r₁ at hr ⊢
    generalize cols 0 = c₀, cols 1 = c₁ at hc ⊢
    fin_cases r₀ <;> fin_cases r₁ <;> fin_cases c₀ <;> fin_cases c₁ <;>
      first | exact absurd rfl hr | exact absurd rfl hc | norm_num

end Algorithm3Point4

/-! ### 9. Example 3.10 -/

section Example3Point10

/-- Frame `F = {(1,0), (0,1), (1,1)}` in `EuclideanSpace ℝ (Fin 2)` from Example 3.10. -/
def ex310Frame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

/-- Definitional equation for `ex310Frame`. -/
@[simp]
theorem ex310Frame_def :
    ex310Frame = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] := by
  unfold ex310Frame; rfl

/-- All-ones row matrix `A = [[1, 1, 1]]` from Example 3.10. -/
def ex310Matrix : Matrix (Fin 1) (Fin 3) ℝ := !![1, 1, 1]

/-- Definitional equation for `ex310Matrix`. -/
@[simp]
theorem ex310Matrix_def : ex310Matrix = !![1, 1, 1] := by unfold ex310Matrix; rfl

/-- Balanced dual frame `G = {(0,-1), (-1,0), (1,1)}` from Example 3.10. -/
def ex310Dual : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 1]]

/-- Definitional equation for `ex310Dual`. -/
@[simp]
theorem ex310Dual_def :
    ex310Dual = ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 1]] := by
  unfold ex310Dual; rfl

/-- `ex310Frame` is a frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_ex310Frame : IsFrame ℝ ex310Frame :=
  isFrame_finTwo_of_pair_det 0 1 (by norm_num)

/-- `ex310Frame` does not have vanishing `ex310Matrix`-moment. -/
theorem not_hasVanishingAMoment_ex310Frame : ¬ HasVanishingAMoment ℝ ex310Matrix ex310Frame := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h 0)
  simp [Fin.sum_univ_three] at h0

/-- The canonical dual of `ex310Frame` does not have vanishing `ex310Matrix`-moment. -/
theorem not_hasVanishingAMoment_canonicalDual_ex310Frame :
    ¬ HasVanishingAMoment ℝ ex310Matrix (canonicalDual ℝ ex310Frame) := by
  intro h
  let Ftilde := canonicalDual ℝ ex310Frame
  have hf2 : ex310Frame 2 = ex310Frame 0 + ex310Frame 1 := by ext c; fin_cases c <;> simp
  have hft2 : Ftilde 2 = Ftilde 0 + Ftilde 1 := by
    simp only [Ftilde, canonicalDual_apply, hf2, map_add]
  have hsum0 : Ftilde 0 + Ftilde 1 + Ftilde 2 = 0 := by
    simpa [Ftilde, Fin.sum_univ_three] using h 0
  have hft2_0 : Ftilde 2 = 0 := by
    have h2 : (2 : ℝ) • Ftilde 2 = 0 := by
      calc (2 : ℝ) • Ftilde 2 = Ftilde 2 + Ftilde 2 := two_smul ℝ _
        _ = (Ftilde 0 + Ftilde 1) + Ftilde 2 := by rw [← hft2]
        _ = 0 := hsum0
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hrec := isFrame_ex310Frame.sum_inner_smul_canonicalDual (ex310Frame 0)
  simp only [Fin.sum_univ_three, ex310Frame_def, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at hrec
  change ((1 : ℝ) * 1 + 0 * 0) • Ftilde 0 + (1 * 0 + 0 * 1) • Ftilde 1 +
    (1 * 1 + 0 * 1) • Ftilde 2 = WithLp.toLp 2 ![1, 0] at hrec
  rw [hft2_0] at hrec; simp only [mul_one, mul_zero, add_zero, one_smul, zero_smul] at hrec
  have hrec1 := isFrame_ex310Frame.sum_inner_smul_canonicalDual (ex310Frame 1)
  simp only [Fin.sum_univ_three, ex310Frame_def, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at hrec1
  change ((0 : ℝ) * 1 + 1 * 0) • Ftilde 0 + (0 * 0 + 1 * 1) • Ftilde 1 +
    (0 * 1 + 1 * 1) • Ftilde 2 = WithLp.toLp 2 ![0, 1] at hrec1
  rw [hft2_0] at hrec1
  simp only [mul_one, mul_zero, add_zero, zero_add, one_smul, zero_smul] at hrec1
  have hcontr := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hft2
  rw [hft2_0, hrec, hrec1] at hcontr; simp at hcontr

/-- `ex310Dual` is a dual frame of `ex310Frame`. -/
theorem isDualFrame_ex310 : IsDualFrame ℝ ex310Frame ex310Dual := by
  refine isDualFrame_of_forall_sum_inner_smul isFrame_ex310Frame fun x ↦ ?_
  ext c; fin_cases c <;> simp [Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_two]

/-- `ex310Dual` has vanishing `ex310Matrix`-moment (Example 3.10). -/
theorem hasVanishingAMoment_ex310Dual : HasVanishingAMoment ℝ ex310Matrix ex310Dual := by
  intro i; ext c; fin_cases i; fin_cases c <;> simp [Fin.sum_univ_three]

end Example3Point10

end Papers.arxiv_2610_11043
