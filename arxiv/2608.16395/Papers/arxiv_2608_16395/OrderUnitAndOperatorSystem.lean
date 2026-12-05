module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.ConicDuality
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Archimedean Order Unit Spaces and Operator Systems in Duality

Formalization of Section 2.2 (lines 312–428) from Markus Dannemüller and Tim Netzer,
*Operator Systems in Duality* (`arXiv:2608.16395`):
- `ArchimedeanOrderUnitSpace`, the order-unit norm `orderUnitNorm`, the order topology
  `ArchimedeanOrderUnitSpace.orderTopology`, comparison between the order topology and weak
  topology, and salience of dual cones.
- Hermitian matrix spaces `HerSpace m V := selfAdjoint (Matrix (Fin m) (Fin m) ℂ) ⊗[ℝ] V`, scalar
  matrix conjugation `conjHerSpace`, trace-coupled dual pairings `matrixDualPairing`, and
  invariance of dual cones under scalar matrix conjugation.
- Abstract operator systems `OperatorSystem V`, symmetric operator system duality
  `OperatorSystemDuality` (Definition 2.4), and complete positivity equivalence under dual maps
  `isCompletelyPositive_iff_weakDualMap`.

## Main declarations

- `Papers.arxiv_2608_16395.ArchimedeanOrderUnitSpace`,
  `Papers.arxiv_2608_16395.orderUnitNorm`,
  `Papers.arxiv_2608_16395.ArchimedeanOrderUnitSpace.orderTopology`: Archimedean order unit
  spaces, order-unit norm, and order topology.
- `Papers.arxiv_2608_16395.orderUnitNorm_abs_pairing_le`,
  `Papers.arxiv_2608_16395.orderTopology_le_weakBilin`: Lemma 2.1.
- `Papers.arxiv_2608_16395.salient_of_isConicPairing_of_orderUnit`: Lemma 2.2.
- `Papers.arxiv_2608_16395.HerMat`, `Papers.arxiv_2608_16395.HerSpace`,
  `Papers.arxiv_2608_16395.conjHerSpace`, `Papers.arxiv_2608_16395.matrixDualPairing`,
  `Papers.arxiv_2608_16395.isDualPair_matrixDualPairing`: matrix spaces and induced dualities.
- `Papers.arxiv_2608_16395.OperatorSystem`, `Papers.arxiv_2608_16395.dual_cone_conj_closed`:
  operator systems and Lemma 2.3.
- `Papers.arxiv_2608_16395.OperatorSystemDuality`,
  `Papers.arxiv_2608_16395.isCompletelyPositive_iff_weakDualMap`: Definition 2.4 and adjoint
  complete positivity.

## Source correspondence

- `duality.tex`, Section 2.2 (lines 312–428).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology

namespace Papers.arxiv_2608_16395

section ArchimedeanOrderUnitSpace

/-- Predicate that a pointed convex cone `C : PointedCone ℝ V` is salient (`C ∩ (-C) = {0}`). -/
def IsSalientCone {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V) : Prop :=
  ∀ v : V, v ∈ C → -v ∈ C → v = 0

/-- Predicate that `e ∈ C` is an order unit for `C : PointedCone ℝ V`. -/
def IsOrderUnit {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V) (e : V) : Prop :=
  e ∈ C ∧ ∀ v : V, ∃ r : ℝ, 0 < r ∧ r • e + v ∈ C

/-- An *Archimedean order unit space* `(V, C, e)` (Section 2.2): a real vector space `V` equipped
with a salient convex cone `C` and an Archimedean order unit `e ∈ C`. -/
structure ArchimedeanOrderUnitSpace (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The positive cone. -/
  cone : PointedCone ℝ V
  /-- The distinguished order unit. -/
  unit : V
  /-- Membership of the order unit in the positive cone. -/
  unit_mem : unit ∈ cone
  /-- Salience of the positive cone. -/
  salient : IsSalientCone cone
  /-- Order-unit property: every element is dominated by a positive scalar multiple of `unit`. -/
  orderUnit : ∀ v : V, ∃ r : ℝ, 0 < r ∧ r • unit + v ∈ cone
  /-- Archimedean property: if `ε • unit + v ∈ cone` for all `ε > 0`, then `v ∈ cone`. -/
  archimedean : ∀ v : V, (∀ ε : ℝ, 0 < ε → ε • unit + v ∈ cone) → v ∈ cone

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

namespace ArchimedeanOrderUnitSpace

theorem isOrderUnit (A : ArchimedeanOrderUnitSpace V) : IsOrderUnit A.cone A.unit :=
  ⟨A.unit_mem, A.orderUnit⟩

/-- Simultaneous upper and lower order-unit bound `r • e ± v ∈ C` for some `r > 0`. -/
theorem exists_pos_smul_unit_add_sub_mem (A : ArchimedeanOrderUnitSpace V) (v : V) :
    ∃ r : ℝ, 0 < r ∧ r • A.unit + v ∈ A.cone ∧ r • A.unit - v ∈ A.cone := by
  obtain ⟨r₁, hr₁, h₁⟩ := A.orderUnit v
  obtain ⟨r₂, hr₂, h₂⟩ := A.orderUnit (-v)
  refine ⟨max r₁ r₂, lt_max_of_lt_left hr₁, ?_, ?_⟩
  · have hdiff : (max r₁ r₂ - r₁) • A.unit ∈ A.cone :=
      A.cone.smul_mem (sub_nonneg.mpr (le_max_left r₁ r₂)) A.unit_mem
    have heq : max r₁ r₂ • A.unit + v = (r₁ • A.unit + v) + (max r₁ r₂ - r₁) • A.unit := by
      rw [sub_smul]; abel
    rw [heq]; exact A.cone.add_mem h₁ hdiff
  · have hdiff : (max r₁ r₂ - r₂) • A.unit ∈ A.cone :=
      A.cone.smul_mem (sub_nonneg.mpr (le_max_right r₁ r₂)) A.unit_mem
    have heq : max r₁ r₂ • A.unit - v = (r₂ • A.unit + (-v)) + (max r₁ r₂ - r₂) • A.unit := by
      rw [sub_smul]; abel
    rw [heq]; exact A.cone.add_mem h₂ hdiff

/-- Every element of an order unit space is a difference of two elements of the positive cone. -/
theorem exists_sub_mem_cone (A : ArchimedeanOrderUnitSpace V) (v : V) :
    ∃ c₁ ∈ A.cone, ∃ c₂ ∈ A.cone, v = c₁ - c₂ := by
  obtain ⟨r, hr, hrv⟩ := A.orderUnit v
  refine ⟨r • A.unit + v, hrv, r • A.unit, A.cone.smul_mem hr.le A.unit_mem, ?_⟩
  abel

end ArchimedeanOrderUnitSpace

/-- Every element of a cone with an order unit decomposes as a difference of two cone elements. -/
theorem exists_sub_mem_of_isOrderUnit {C : PointedCone ℝ V} {e : V} (he : IsOrderUnit C e) (v : V) :
    ∃ c₁ ∈ C, ∃ c₂ ∈ C, v = c₁ - c₂ := by
  obtain ⟨r, hr, hrv⟩ := he.2 v
  refine ⟨r • e + v, hrv, r • e, C.smul_mem hr.le he.1, ?_⟩
  abel

/-- The order-unit norm `‖v‖_ou = inf {r > 0 | r • e ± v ∈ C}` on an Archimedean order unit
space (Section 2.2, line 319). -/
def orderUnitNorm (A : ArchimedeanOrderUnitSpace V) (v : V) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r • A.unit + v ∈ A.cone ∧ r • A.unit - v ∈ A.cone}

theorem orderUnitNorm_nonneg (A : ArchimedeanOrderUnitSpace V) (v : V) :
    0 ≤ orderUnitNorm A v :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

theorem orderUnitNorm_le (A : ArchimedeanOrderUnitSpace V) {v : V} {r : ℝ} (hr : 0 < r)
    (hadd : r • A.unit + v ∈ A.cone) (hsub : r • A.unit - v ∈ A.cone) :
    orderUnitNorm A v ≤ r :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr, hadd, hsub⟩

theorem orderUnitNorm_smul_unit_add_mem (A : ArchimedeanOrderUnitSpace V) (v : V) :
    orderUnitNorm A v • A.unit + v ∈ A.cone := by
  refine A.archimedean _ fun ε hε ↦ ?_
  have hne : {r : ℝ | 0 < r ∧ r • A.unit + v ∈ A.cone ∧ r • A.unit - v ∈ A.cone}.Nonempty := by
    obtain ⟨r, hr, h1, h2⟩ := A.exists_pos_smul_unit_add_sub_mem v
    exact ⟨r, hr, h1, h2⟩
  obtain ⟨r, ⟨_, hadd, _⟩, hrlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  have hdiff : ((orderUnitNorm A v + ε) - r) • A.unit ∈ A.cone :=
    A.cone.smul_mem (sub_nonneg.mpr hrlt.le) A.unit_mem
  have heq : ε • A.unit + (orderUnitNorm A v • A.unit + v) =
      (r • A.unit + v) + ((orderUnitNorm A v + ε) - r) • A.unit := by
    rw [sub_smul, add_smul]; abel
  rw [heq]
  exact A.cone.add_mem hadd hdiff

theorem orderUnitNorm_smul_unit_sub_mem (A : ArchimedeanOrderUnitSpace V) (v : V) :
    orderUnitNorm A v • A.unit - v ∈ A.cone := by
  refine A.archimedean _ fun ε hε ↦ ?_
  have hne : {r : ℝ | 0 < r ∧ r • A.unit + v ∈ A.cone ∧ r • A.unit - v ∈ A.cone}.Nonempty := by
    obtain ⟨r, hr, h1, h2⟩ := A.exists_pos_smul_unit_add_sub_mem v
    exact ⟨r, hr, h1, h2⟩
  obtain ⟨r, ⟨_, _, hsub⟩, hrlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  have hdiff : ((orderUnitNorm A v + ε) - r) • A.unit ∈ A.cone :=
    A.cone.smul_mem (sub_nonneg.mpr hrlt.le) A.unit_mem
  have heq : ε • A.unit + (orderUnitNorm A v • A.unit - v) =
      (r • A.unit - v) + ((orderUnitNorm A v + ε) - r) • A.unit := by
    rw [sub_smul, add_smul]; abel
  rw [heq]
  exact A.cone.add_mem hsub hdiff

theorem orderUnitNorm_eq_zero_iff (A : ArchimedeanOrderUnitSpace V) (v : V) :
    orderUnitNorm A v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ ?_⟩
  · have h1 := orderUnitNorm_smul_unit_add_mem A v
    have h2 := orderUnitNorm_smul_unit_sub_mem A v
    rw [h0, zero_smul, zero_add] at h1
    rw [h0, zero_smul, zero_sub] at h2
    exact A.salient v h1 h2
  · subst hv
    refine le_antisymm ?_ (orderUnitNorm_nonneg A 0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact orderUnitNorm_le A hε
      (by rw [add_zero]; exact A.cone.smul_mem hε.le A.unit_mem)
      (by rw [sub_zero]; exact A.cone.smul_mem hε.le A.unit_mem)

theorem orderUnitNorm_neg (A : ArchimedeanOrderUnitSpace V) (v : V) :
    orderUnitNorm A (-v) = orderUnitNorm A v := by
  unfold orderUnitNorm
  congr 1
  ext r
  simp only [mem_ofPred_eq, sub_neg_eq_add, ← sub_eq_add_neg]
  tauto

theorem orderUnitNorm_smul (A : ArchimedeanOrderUnitSpace V) (c : ℝ) (v : V) :
    orderUnitNorm A (c • v) = |c| * orderUnitNorm A v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [(orderUnitNorm_eq_zero_iff A 0).mpr rfl]
  have hcpos : 0 < |c| := abs_pos.mpr hc
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 : (orderUnitNorm A v + ε / |c|) • A.unit + v ∈ A.cone := by
      have heq : (orderUnitNorm A v + ε / |c|) • A.unit + v =
          (orderUnitNorm A v • A.unit + v) + (ε / |c|) • A.unit := by rw [add_smul]; abel
      rw [heq]
      exact A.cone.add_mem (orderUnitNorm_smul_unit_add_mem A v)
        (A.cone.smul_mem (div_pos hε hcpos).le A.unit_mem)
    have h2 : (orderUnitNorm A v + ε / |c|) • A.unit - v ∈ A.cone := by
      have heq : (orderUnitNorm A v + ε / |c|) • A.unit - v =
          (orderUnitNorm A v • A.unit - v) + (ε / |c|) • A.unit := by rw [add_smul]; abel
      rw [heq]
      exact A.cone.add_mem (orderUnitNorm_smul_unit_sub_mem A v)
        (A.cone.smul_mem (div_pos hε hcpos).le A.unit_mem)
    rcases le_or_gt 0 c with hcnonneg | hcneg
    · rw [abs_of_nonneg hcnonneg] at h1 h2 ⊢
      have hr : 0 < c * orderUnitNorm A v + ε :=
        add_pos_of_nonneg_of_pos (mul_nonneg hcnonneg (orderUnitNorm_nonneg A v)) hε
      have hcoeff : c * (orderUnitNorm A v + ε / c) = c * orderUnitNorm A v + ε := by
        rw [mul_add, mul_div_cancel₀ _ hc]
      refine orderUnitNorm_le A hr ?_ ?_
      · have hsmul := A.cone.smul_mem hcnonneg h1
        rw [smul_add, smul_smul, hcoeff] at hsmul
        exact hsmul
      · have hsmul := A.cone.smul_mem hcnonneg h2
        rw [smul_sub, smul_smul, hcoeff] at hsmul
        exact hsmul
    · rw [abs_of_neg hcneg] at h1 h2 ⊢
      have hnegc : 0 ≤ -c := neg_nonneg.mpr hcneg.le
      have hr : 0 < -c * orderUnitNorm A v + ε :=
        add_pos_of_nonneg_of_pos (mul_nonneg hnegc (orderUnitNorm_nonneg A v)) hε
      have hcoeff : -c * (orderUnitNorm A v + ε / -c) = -c * orderUnitNorm A v + ε := by
        rw [mul_add, mul_div_cancel₀ _ (neg_ne_zero.mpr hc)]
      refine orderUnitNorm_le A hr ?_ ?_
      · have hsmul := A.cone.smul_mem hnegc h2
        rw [smul_sub, smul_smul, hcoeff, neg_smul, sub_neg_eq_add] at hsmul
        exact hsmul
      · have hsmul := A.cone.smul_mem hnegc h1
        rw [smul_add, smul_smul, hcoeff, neg_smul, ← sub_eq_add_neg] at hsmul
        exact hsmul
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / |c| := div_pos hε hcpos
    have h1 : (orderUnitNorm A (c • v) + ε) • A.unit + c • v ∈ A.cone := by
      have heq : (orderUnitNorm A (c • v) + ε) • A.unit + c • v =
          (orderUnitNorm A (c • v) • A.unit + c • v) + ε • A.unit := by
        rw [add_smul]; abel
      rw [heq]
      exact A.cone.add_mem (orderUnitNorm_smul_unit_add_mem A (c • v))
        (A.cone.smul_mem hε.le A.unit_mem)
    have h2 : (orderUnitNorm A (c • v) + ε) • A.unit - c • v ∈ A.cone := by
      have heq : (orderUnitNorm A (c • v) + ε) • A.unit - c • v =
          (orderUnitNorm A (c • v) • A.unit - c • v) + ε • A.unit := by
        rw [add_smul]; abel
      rw [heq]
      exact A.cone.add_mem (orderUnitNorm_smul_unit_sub_mem A (c • v))
        (A.cone.smul_mem hε.le A.unit_mem)
    have hinv : 0 ≤ |c|⁻¹ := inv_nonneg.mpr hcpos.le
    have hr : 0 < |c|⁻¹ * (orderUnitNorm A (c • v) + ε) :=
      mul_pos (inv_pos.mpr hcpos)
        (add_pos_of_nonneg_of_pos (orderUnitNorm_nonneg A _) hε)
    have hbound : orderUnitNorm A v ≤ |c|⁻¹ * (orderUnitNorm A (c • v) + ε) := by
      rcases le_or_gt 0 c with hcnonneg | hcneg
      · have habs : |c| = c := abs_of_nonneg hcnonneg
        refine orderUnitNorm_le A hr ?_ ?_
        · have hsmul := A.cone.smul_mem hinv h1
          rw [smul_add, smul_smul, smul_smul, habs, inv_mul_cancel₀ hc, one_smul] at hsmul
          rw [habs]; exact hsmul
        · have hsmul := A.cone.smul_mem hinv h2
          rw [smul_sub, smul_smul, smul_smul, habs, inv_mul_cancel₀ hc, one_smul] at hsmul
          rw [habs]; exact hsmul
      · have habs : |c| = -c := abs_of_neg hcneg
        have hnegv : ((-c)⁻¹ * c) • v = -v := by
          rw [inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_one_smul]
        refine orderUnitNorm_le A hr ?_ ?_
        · have hsmul := A.cone.smul_mem hinv h2
          rw [smul_sub, smul_smul, smul_smul, habs, hnegv, sub_neg_eq_add] at hsmul
          rw [habs]; exact hsmul
        · have hsmul := A.cone.smul_mem hinv h1
          rw [smul_add, smul_smul, smul_smul, habs, hnegv, ← sub_eq_add_neg] at hsmul
          rw [habs]; exact hsmul
    have hmul := mul_le_mul_of_nonneg_left hbound hcpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul
    exact hmul

theorem orderUnitNorm_add_le (A : ArchimedeanOrderUnitSpace V) (u v : V) :
    orderUnitNorm A (u + v) ≤ orderUnitNorm A u + orderUnitNorm A v := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr : 0 < orderUnitNorm A u + orderUnitNorm A v + ε :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (orderUnitNorm_nonneg A u) (orderUnitNorm_nonneg A v)) hε
  refine orderUnitNorm_le A hr ?_ ?_
  · have heq : (orderUnitNorm A u + orderUnitNorm A v + ε) • A.unit + (u + v) =
        ((orderUnitNorm A u • A.unit + u) + (orderUnitNorm A v • A.unit + v)) + ε • A.unit := by
      rw [add_smul, add_smul]; abel
    rw [heq]
    exact A.cone.add_mem
      (A.cone.add_mem (orderUnitNorm_smul_unit_add_mem A u) (orderUnitNorm_smul_unit_add_mem A v))
      (A.cone.smul_mem hε.le A.unit_mem)
  · have heq : (orderUnitNorm A u + orderUnitNorm A v + ε) • A.unit - (u + v) =
        ((orderUnitNorm A u • A.unit - u) + (orderUnitNorm A v • A.unit - v)) + ε • A.unit := by
      rw [add_smul, add_smul]; abel
    rw [heq]
    exact A.cone.add_mem
      (A.cone.add_mem (orderUnitNorm_smul_unit_sub_mem A u) (orderUnitNorm_smul_unit_sub_mem A v))
      (A.cone.smul_mem hε.le A.unit_mem)

/-- The order-unit norm bundled as a `Seminorm ℝ V`. -/
def orderUnitSeminorm (A : ArchimedeanOrderUnitSpace V) : Seminorm ℝ V where
  toFun := orderUnitNorm A
  map_zero' := (orderUnitNorm_eq_zero_iff A 0).mpr rfl
  add_le' := orderUnitNorm_add_le A
  neg' := orderUnitNorm_neg A
  smul' := orderUnitNorm_smul A

/-- **Lemma 2.1**: if `(V, C, e_V)` and `(W, D, e_W)` are Archimedean
order unit spaces in conic duality (`IsConicPairing B C D`), then for every `w ∈ D`,
`|B v w| ≤ B e_V w * orderUnitNorm A_V v`, and for every `w : W`, `v ↦ B v w` is Lipschitz
(hence continuous) with respect to the order-unit norm on `V`. -/
theorem orderUnitNorm_abs_pairing_le {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {A_V : ArchimedeanOrderUnitSpace V} {A_W : ArchimedeanOrderUnitSpace W}
    (hCD : IsConicPairing B A_V.cone A_W.cone) {w : W} (hw : w ∈ A_W.cone) (v : V) :
    |B v w| ≤ B A_V.unit w * orderUnitNorm A_V v := by
  have hadd : 0 ≤ B (orderUnitNorm A_V v • A_V.unit + v) w := by
    rw [hCD.1] at hw
    exact hw (orderUnitNorm_smul_unit_add_mem A_V v)
  have hsub : 0 ≤ B (orderUnitNorm A_V v • A_V.unit - v) w := by
    rw [hCD.1] at hw
    exact hw (orderUnitNorm_smul_unit_sub_mem A_V v)
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hadd
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hsub
  rw [abs_le]
  constructor <;> linarith

/-- Lipschitz bound for `v ↦ B v w` for arbitrary `w : W` when `A_W` has an order unit. -/
theorem exists_lipschitz_pairing_orderUnitNorm {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {A_V : ArchimedeanOrderUnitSpace V} {A_W : ArchimedeanOrderUnitSpace W}
    (hCD : IsConicPairing B A_V.cone A_W.cone) (w : W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : V, |B v w| ≤ K * orderUnitNorm A_V v := by
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := A_W.exists_sub_mem_cone w
  have h1 : 0 ≤ B A_V.unit w₁ := by rw [hCD.1] at hw₁; exact hw₁ A_V.unit_mem
  have h2 : 0 ≤ B A_V.unit w₂ := by rw [hCD.1] at hw₂; exact hw₂ A_V.unit_mem
  refine ⟨B A_V.unit w₁ + B A_V.unit w₂, add_nonneg h1 h2, fun v ↦ ?_⟩
  rw [map_sub]
  calc |B v w₁ - B v w₂|
      ≤ |B v w₁| + |B v w₂| := abs_sub _ _
    _ ≤ B A_V.unit w₁ * orderUnitNorm A_V v + B A_V.unit w₂ * orderUnitNorm A_V v :=
        add_le_add (orderUnitNorm_abs_pairing_le hCD hw₁ v)
          (orderUnitNorm_abs_pairing_le hCD hw₂ v)
    _ = (B A_V.unit w₁ + B A_V.unit w₂) * orderUnitNorm A_V v := by ring

/-- Type synonym equipping `V` with the pseudo-metric of `orderUnitNorm A` (Section 2.2,
line 321). -/
def WithOrderTopology (_A : ArchimedeanOrderUnitSpace V) := V

/-- Equivalence from `WithOrderTopology A` to the underlying vector space `V`. -/
def WithOrderTopology.toVal (A : ArchimedeanOrderUnitSpace V) : WithOrderTopology A ≃ V :=
  Equiv.refl V

instance instPseudoMetricSpaceWithOrderTopology (A : ArchimedeanOrderUnitSpace V) :
    PseudoMetricSpace (WithOrderTopology A) where
  dist x y := orderUnitNorm A (WithOrderTopology.toVal A x - WithOrderTopology.toVal A y)
  dist_self x := by simp [(orderUnitNorm_eq_zero_iff A 0).mpr rfl]
  dist_comm x y := by rw [← neg_sub]; exact orderUnitNorm_neg A _
  dist_triangle x y z := by
    simpa [sub_add_sub_cancel] using orderUnitNorm_add_le A
      (WithOrderTopology.toVal A x - WithOrderTopology.toVal A y)
      (WithOrderTopology.toVal A y - WithOrderTopology.toVal A z)

/-- The *order topology* on `V` induced by `orderUnitNorm A` (Section 2.2, line 321). -/
@[instance_reducible]
def ArchimedeanOrderUnitSpace.orderTopology (A : ArchimedeanOrderUnitSpace V) :
    TopologicalSpace V :=
  inferInstanceAs (TopologicalSpace (WithOrderTopology A))

/-- Continuity of `toWeakBilin B` from `WithOrderTopology A_V` to `WeakBilin B` (Lemma 2.1). -/
theorem continuous_toWeakBilin_withOrderTopology {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {A_V : ArchimedeanOrderUnitSpace V} {A_W : ArchimedeanOrderUnitSpace W}
    (hCD : IsConicPairing B A_V.cone A_W.cone) :
    Continuous (fun v : WithOrderTopology A_V ↦ toWeakBilin B (WithOrderTopology.toVal A_V v)) := by
  refine WeakBilin.continuous_of_continuous_eval B fun w ↦ ?_
  refine Metric.continuous_iff.mpr fun v₀ ε hε ↦ ?_
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_pairing_orderUnitNorm hCD w
  have hKpos : 0 < K + 1 := by linarith
  refine ⟨ε / (K + 1), div_pos hε hKpos, fun v hv ↦ ?_⟩
  have hv' : orderUnitNorm A_V
      (WithOrderTopology.toVal A_V v - WithOrderTopology.toVal A_V v₀) < ε / (K + 1) := hv
  rw [Real.dist_eq]
  change |B (WithOrderTopology.toVal A_V v) w - B (WithOrderTopology.toVal A_V v₀) w| < ε
  rw [← LinearMap.sub_apply, ← map_sub]
  calc |B (WithOrderTopology.toVal A_V v - WithOrderTopology.toVal A_V v₀) w|
      ≤ K * orderUnitNorm A_V
          (WithOrderTopology.toVal A_V v - WithOrderTopology.toVal A_V v₀) := hK _
    _ ≤ (K + 1) * orderUnitNorm A_V
          (WithOrderTopology.toVal A_V v - WithOrderTopology.toVal A_V v₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (orderUnitNorm_nonneg A_V _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hv' hKpos
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

/-- **Lemma 2.1 (`\label{lem:ordertopweak}`, topological comparison, lines 325–330)**: if
`(V, C, e_V)` and `(W, D, e_W)` are Archimedean order unit spaces in conic duality, then the order
topology on `V` is finer than the weak topology induced by `W` (`A_V.orderTopology ≤ ...`). -/
theorem orderTopology_le_weakBilin {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {A_V : ArchimedeanOrderUnitSpace V} {A_W : ArchimedeanOrderUnitSpace W}
    (hCD : IsConicPairing B A_V.cone A_W.cone) :
    A_V.orderTopology ≤
      TopologicalSpace.induced (toWeakBilin B) (WeakBilin.instTopologicalSpace B) :=
  continuous_iff_le_induced.mp (continuous_toWeakBilin_withOrderTopology hCD)

/-- **Lemma 2.2**: if `C` and `D` are in conic duality in a dual pair
`(V, W, B)` and `C` admits an order unit, then `D` is salient. -/
theorem salient_of_isConicPairing_of_orderUnit {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    {C : PointedCone ℝ V} {D : PointedCone ℝ W} (hCD : IsConicPairing B C D)
    {e : V} (he : IsOrderUnit C e) :
    IsSalientCone D := by
  intro d hd hnegd
  have hC : ∀ c ∈ C, B c d = 0 := fun c hc ↦ by
    have h1 : 0 ≤ B c d := by rw [hCD.1] at hd; exact hd hc
    have h2 : 0 ≤ B c (-d) := by rw [hCD.1] at hnegd; exact hnegd hc
    rw [map_neg] at h2
    linarith
  refine hB.2 d fun v ↦ ?_
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_mem_of_isOrderUnit he v
  rw [map_sub, LinearMap.sub_apply, hC c₁ hc₁, hC c₂ hc₂, sub_zero]

end ArchimedeanOrderUnitSpace

section HermitianMatrixSpaces

/-- The real vector space `Her_m(ℂ)` of `m × m` complex Hermitian matrices. -/
abbrev HerMat (m : ℕ) := selfAdjoint (Matrix (Fin m) (Fin m) ℂ)

/-- The matrix space `Her_m(V) = Her_m(ℂ) ⊗_ℝ V` over a real vector space `V` (Section 2.2,
line 374). -/
abbrev HerSpace (m : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  HerMat m ⊗[ℝ] V

/-- The canonical matrix order unit `I_m ⊗ e` in `Her_m(V)`. -/
def herUnit (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] (e : V) : HerSpace m V :=
  (1 : HerMat m) ⊗ₜ[ℝ] e

theorem herUnit_def (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] (e : V) :
    herUnit m e = (1 : HerMat m) ⊗ₜ[ℝ] e := rfl

/-- Scalar matrix conjugation `A ↦ x^* A x` sending `Her_m(ℂ)` to `Her_n(ℂ)` for
`x : Matrix (Fin m) (Fin n) ℂ`. -/
def conjHerMat {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℂ) : HerMat m →ₗ[ℝ] HerMat n where
  toFun A :=
    ⟨xᴴ * (A : Matrix (Fin m) (Fin m) ℂ) * x, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose, A.2.star_eq,
        Matrix.mul_assoc]⟩
  map_add' A B := Subtype.ext <| by
    change xᴴ * ((A : Matrix (Fin m) (Fin m) ℂ) + (B : Matrix (Fin m) (Fin m) ℂ)) * x =
      xᴴ * (A : Matrix (Fin m) (Fin m) ℂ) * x + xᴴ * (B : Matrix (Fin m) (Fin m) ℂ) * x
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := Subtype.ext <| by
    change xᴴ * (c • (A : Matrix (Fin m) (Fin m) ℂ)) * x =
      c • (xᴴ * (A : Matrix (Fin m) (Fin m) ℂ) * x)
    simp only [Matrix.mul_smul, Matrix.smul_mul]

@[simp, grind =] theorem coe_conjHerMat {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℂ) (A : HerMat m) :
    ((conjHerMat x A : HerMat n) : Matrix (Fin n) (Fin n) ℂ) =
      xᴴ * (A : Matrix (Fin m) (Fin m) ℂ) * x := rfl

/-- Scalar matrix conjugation `a ↦ x^* a x` acting on the first tensor factor of `Her_m(V)`
(Section 2.2, lines 369–374). -/
def conjHerSpace {m n : ℕ} (V : Type*) [AddCommGroup V] [Module ℝ V]
    (x : Matrix (Fin m) (Fin n) ℂ) : HerSpace m V →ₗ[ℝ] HerSpace n V :=
  LinearMap.rTensor V (conjHerMat x)

@[simp, grind =] theorem conjHerSpace_tmul {m n : ℕ} (V : Type*) [AddCommGroup V] [Module ℝ V]
    (x : Matrix (Fin m) (Fin n) ℂ) (A : HerMat m) (v : V) :
    conjHerSpace V x (A ⊗ₜ[ℝ] v) = conjHerMat x A ⊗ₜ[ℝ] v := rfl

/-- The real trace inner product `(A, B) ↦ Re Tr(A B)` on `Her_m(ℂ)`. -/
def herTracePairing (m : ℕ) : HerMat m →ₗ[ℝ] HerMat m →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun := fun B ↦
        (Matrix.trace ((A : Matrix (Fin m) (Fin m) ℂ) * (B : Matrix (Fin m) (Fin m) ℂ))).re
      map_add' := fun B₁ B₂ ↦ by
        simp only [AddSubgroup.coe_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun c B ↦ by
        simp only [selfAdjoint.val_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          RingHom.id_apply, smul_eq_mul] }
  map_add' A₁ A₂ := LinearMap.ext fun B ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AddSubgroup.coe_add, Matrix.add_mul,
      Matrix.trace_add, Complex.add_re, LinearMap.add_apply]
  map_smul' c A := LinearMap.ext fun B ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, selfAdjoint.val_smul, Matrix.smul_mul,
      Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]

@[simp, grind =] theorem herTracePairing_apply (m : ℕ) (A B : HerMat m) :
    herTracePairing m A B =
      (Matrix.trace ((A : Matrix (Fin m) (Fin m) ℂ) * (B : Matrix (Fin m) (Fin m) ℂ))).re := rfl

theorem herTracePairing_symm (m : ℕ) (A B : HerMat m) :
    herTracePairing m A B = herTracePairing m B A := by
  rw [herTracePairing_apply, herTracePairing_apply, Matrix.trace_mul_comm]

theorem herTracePairing_conjHerMat {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℂ)
    (A : HerMat m) (B : HerMat n) :
    herTracePairing n (conjHerMat x A) B = herTracePairing m A (conjHerMat xᴴ B) := by
  simp only [herTracePairing_apply, coe_conjHerMat, conjTranspose_conjTranspose]
  congr 1
  calc Matrix.trace
        (xᴴ * (A : Matrix (Fin m) (Fin m) ℂ) * x * (B : Matrix (Fin n) (Fin n) ℂ))
      = Matrix.trace
          (xᴴ * ((A : Matrix (Fin m) (Fin m) ℂ) * x * (B : Matrix (Fin n) (Fin n) ℂ))) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace
          (((A : Matrix (Fin m) (Fin m) ℂ) * x * (B : Matrix (Fin n) (Fin n) ℂ)) * xᴴ) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          ((A : Matrix (Fin m) (Fin m) ℂ) * (x * (B : Matrix (Fin n) (Fin n) ℂ) * xᴴ)) := by
          simp only [Matrix.mul_assoc]

/-- The induced bilinear pairing between `Her_m(V)` and `Her_m(W)` defined on elementary tensors
by `⟨A ⊗ v, B ⊗ w⟩ = Re Tr(A B) · ⟨v, w⟩` (Section 2.2, lines 390–393). -/
def matrixDualPairing {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (m : ℕ) :
    HerSpace m V →ₗ[ℝ] HerSpace m W →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun v ↦
            TensorProduct.lift
              { toFun := fun C ↦
                  { toFun := fun w ↦ herTracePairing m A C * B v w
                    map_add' := fun w₁ w₂ ↦ by simp [map_add, mul_add]
                    map_smul' := fun r w ↦ by simp [map_smul]; ring }
                map_add' := fun C₁ C₂ ↦ LinearMap.ext fun w ↦ by simp [map_add, add_mul]
                map_smul' := fun r C ↦ LinearMap.ext fun w ↦ by simp [map_smul]; ring }
          map_add' := fun v₁ v₂ ↦ TensorProduct.ext' fun C w ↦ by simp [map_add, mul_add]
          map_smul' := fun r v ↦ TensorProduct.ext' fun C w ↦ by simp [map_smul]; ring }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun v ↦ TensorProduct.ext' fun C w ↦ by
        simp [map_add, add_mul]
      map_smul' := fun r A ↦ LinearMap.ext fun v ↦ TensorProduct.ext' fun C w ↦ by
        simp [map_smul]; ring }

@[simp, grind =] theorem matrixDualPairing_tmul {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (m : ℕ)
    (A : HerMat m) (v : V) (C : HerMat m) (w : W) :
    matrixDualPairing B m (A ⊗ₜ[ℝ] v) (C ⊗ₜ[ℝ] w) = herTracePairing m A C * B v w := rfl

theorem matrixDualPairing_flip {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (m : ℕ) :
    (matrixDualPairing B m).flip = matrixDualPairing B.flip m := by
  refine LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul A v =>
    induction y using TensorProduct.inductionOn with
    | tmul C w =>
      simp only [LinearMap.flip_apply, matrixDualPairing_tmul, herTracePairing_symm m A C,
        mul_comm]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Compatibility of `matrixDualPairing` with scalar matrix conjugation:
`⟨x^* a x, b⟩ = ⟨a, x b x^*⟩` (Section 2.2, line 395). -/
theorem matrixDualPairing_conjHerSpace {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) ℂ) (a : HerSpace m V) (b : HerSpace n W) :
    matrixDualPairing B n (conjHerSpace V x a) b =
      matrixDualPairing B m a (conjHerSpace W xᴴ b) := by
  induction a using TensorProduct.inductionOn with
  | tmul A v =>
    induction b using TensorProduct.inductionOn with
    | tmul C w =>
      simp only [conjHerSpace_tmul, matrixDualPairing_tmul, herTracePairing_conjHerMat]
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

/-- Scalar matrix conjugation `conjHerSpace V x` is weakly continuous (line 397). -/
theorem continuous_conjHerSpace {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) ℂ) :
    Continuous (toWeakBilin (matrixDualPairing B n) ∘ conjHerSpace V x ∘
      (toWeakBilin (matrixDualPairing B m)).symm) := by
  refine WeakBilin.continuous_of_continuous_eval (matrixDualPairing B n) fun b ↦ ?_
  have heq : (fun a : WeakBilin (matrixDualPairing B m) ↦
      matrixDualPairing B n ((toWeakBilin (matrixDualPairing B n) ∘ conjHerSpace V x ∘
        (toWeakBilin (matrixDualPairing B m)).symm) a) b) =
      fun a : WeakBilin (matrixDualPairing B m) ↦
        matrixDualPairing B m a (conjHerSpace W xᴴ b) := funext fun a ↦
    matrixDualPairing_conjHerSpace B x a b
  rw [heq]
  exact WeakBilin.eval_continuous (matrixDualPairing B m) (conjHerSpace W xᴴ b)

/-- `herTracePairing m` is positive definite and hence forms a self-dual pair on `HerMat m`. -/
theorem isDualPair_herTracePairing (m : ℕ) : IsDualPair (herTracePairing m) := by
  have hsep : (herTracePairing m).SeparatingLeft := by
    intro A hA
    have hdiag : herTracePairing m A A = 0 := hA A
    simp only [herTracePairing_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Complex.re_sum, Complex.mul_re] at hdiag
    have hAstar : (A : Matrix (Fin m) (Fin m) ℂ)ᴴ = (A : Matrix (Fin m) (Fin m) ℂ) := by
      rw [← Matrix.star_eq_conjTranspose]; exact A.2.star_eq
    have hterm : ∀ i j : Fin m,
        ((A : Matrix (Fin m) (Fin m) ℂ) i j).re * ((A : Matrix (Fin m) (Fin m) ℂ) j i).re -
          ((A : Matrix (Fin m) (Fin m) ℂ) i j).im * ((A : Matrix (Fin m) (Fin m) ℂ) j i).im =
        ((A : Matrix (Fin m) (Fin m) ℂ) i j).re ^ 2 +
          ((A : Matrix (Fin m) (Fin m) ℂ) i j).im ^ 2 := fun i j ↦ by
      have hij : (A : Matrix (Fin m) (Fin m) ℂ) j i =
          starRingEnd ℂ ((A : Matrix (Fin m) (Fin m) ℂ) i j) := by
        have h := congrFun (congrFun hAstar j) i
        exact (by simpa [conjTranspose_apply] using h :
          starRingEnd ℂ ((A : Matrix (Fin m) (Fin m) ℂ) i j) =
            (A : Matrix (Fin m) (Fin m) ℂ) j i).symm
      rw [hij, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm] at hdiag
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hdiag i
      (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hre : ((A : Matrix (Fin m) (Fin m) ℂ) i j).re = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((A : Matrix _ _ ℂ) i j).im])
        (sq_nonneg _))
    have him : ((A : Matrix (Fin m) (Fin m) ℂ) i j).im = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((A : Matrix _ _ ℂ) i j).re])
        (sq_nonneg _))
    exact Complex.ext hre him
  exact ⟨hsep, fun B hB ↦ hsep B fun A ↦ by rw [herTracePairing_symm]; exact hB A⟩

/-- Real-linear embedding of `HerMat m` into `Matrix (Fin m) (Fin m) ℂ`. -/
private def herMatSubtypeLinear (m : ℕ) : HerMat m →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of `HerMat m` over `ℝ`. -/
theorem finiteDimensional_herMat (m : ℕ) : FiniteDimensional ℝ (HerMat m) := by
  let e : Matrix (Fin m) (Fin m) ℂ ≃ₗ[ℝ] (Fin m → Fin m → ℝ × ℝ) :=
    LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrRight fun _ ↦ Complex.equivRealProdLm
  have : FiniteDimensional ℝ (Matrix (Fin m) (Fin m) ℂ) := e.symm.finiteDimensional
  exact FiniteDimensional.of_injective (herMatSubtypeLinear m) Subtype.val_injective

/-- If `P : U₁ →ₗ[ℝ] U₂ →ₗ[ℝ] ℝ` separates points on the left, then `matrixDualPairing P m`
separates points on the left. -/
theorem matrixDualPairing_separatingLeft {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup U₂] [Module ℝ U₂] {P : U₁ →ₗ[ℝ] U₂ →ₗ[ℝ] ℝ} (hP : P.SeparatingLeft) (m : ℕ) :
    (matrixDualPairing P m).SeparatingLeft := by
  have : FiniteDimensional ℝ (HerMat m) := finiteDimensional_herMat m
  intro a ha
  let eH : Module.Basis (Module.Basis.ofVectorSpaceIndex ℝ (HerMat m)) ℝ (HerMat m) :=
    Module.Basis.ofVectorSpace ℝ (HerMat m)
  let bDual : Module.Basis.ofVectorSpaceIndex ℝ (HerMat m) → HerMat m :=
    fun α ↦ (dualEquiv_of_isDualPair (isDualPair_herTracePairing m)).symm (eH.coord α)
  have hbDual : ∀ α β, herTracePairing m (eH α) (bDual β) = if α = β then 1 else 0 := fun α β ↦ by
    have h1 : dualEquiv_of_isDualPair (isDualPair_herTracePairing m) (bDual β) (eH α) =
        eH.coord β (eH α) := by
      simp [bDual]
    rw [dualEquiv_of_isDualPair_apply] at h1
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · simp [hαβ, Finsupp.single_eq_of_ne (Ne.symm hαβ)]
  let comp : Module.Basis.ofVectorSpaceIndex ℝ (HerMat m) → HerSpace m U₁ →ₗ[ℝ] U₁ :=
    fun α ↦ TensorProduct.lift
      { toFun := fun A ↦ eH.coord α A • LinearMap.id
        map_add' := fun A₁ A₂ ↦ LinearMap.ext fun u ↦ by simp [map_add, add_smul]
        map_smul' := fun r A ↦ LinearMap.ext fun u ↦ by simp [map_smul, smul_smul] }
  have hdecomp : ∀ z : HerSpace m U₁, z = ∑ α, eH α ⊗ₜ[ℝ] comp α z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul A u =>
      have hA : A = ∑ α, eH.repr A α • eH α := (eH.sum_repr A).symm
      conv_lhs => rw [hA, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [comp, TensorProduct.smul_tmul]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hz₁, ← hz₂]
  rw [hdecomp a]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hcomp0 : comp α a = 0 := hP (comp α a) fun w ↦ by
    have hpair : ∀ z : HerSpace m U₁,
        matrixDualPairing P m z (bDual α ⊗ₜ[ℝ] w) = P (comp α z) w := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul A u =>
        have hbA : herTracePairing m A (bDual α) = eH.repr A α := by
          have h1 : dualEquiv_of_isDualPair (isDualPair_herTracePairing m) (bDual α) A =
              eH.coord α A := by simp [bDual]
          exact h1
        simp [comp, matrixDualPairing_tmul, hbA]
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
    rw [← hpair a]
    exact ha (bDual α ⊗ₜ[ℝ] w)
  rw [hcomp0, TensorProduct.tmul_zero]

/-- If `(V, W, B)` is a dual pair, then `(Her_m(V), Her_m(W), matrixDualPairing B m)` is a dual
pair at every matrix level `m`. -/
theorem isDualPair_matrixDualPairing {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B) (m : ℕ) :
    IsDualPair (matrixDualPairing B m) := by
  refine ⟨matrixDualPairing_separatingLeft hB.1 m, fun b hb ↦
    matrixDualPairing_separatingLeft hB.symm.1 m b fun a ↦ ?_⟩
  have hflip := LinearMap.congr_fun (matrixDualPairing_flip B m) b
  have hflip' := LinearMap.congr_fun hflip a
  simpa using (hflip'.symm.trans (hb a))

end HermitianMatrixSpaces

section OperatorSystems

/-- An abstract *operator system* on a real vector space `V` (Section 2.2, lines 369–374):
a sequence of Archimedean order unit spaces `(Her_m(V), C_m, I_m ⊗ e)` compatible with scalar
matrix conjugation `conjHerSpace V x` for all `x : Matrix (Fin m) (Fin n) ℂ`. -/
structure OperatorSystem (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The matrix positive cone `C_m ⊆ Her_m(V)` at level `m`. -/
  cone : ∀ m : ℕ, PointedCone ℝ (HerSpace m V)
  /-- The distinguished order unit `e ∈ V`. -/
  unit : V
  /-- The Archimedean order unit space structure at level `m`. -/
  aous : ∀ m : ℕ, ArchimedeanOrderUnitSpace (HerSpace m V)
  /-- Identification of `(aous m).cone` with `cone m`. -/
  aous_cone : ∀ m : ℕ, (aous m).cone = cone m
  /-- Identification of `(aous m).unit` with `I_m ⊗ e`. -/
  aous_unit : ∀ m : ℕ, (aous m).unit = herUnit m unit
  /-- Compatibility with scalar matrix conjugation `x^* a x ∈ C_n` for `a ∈ C_m`. -/
  conj_mem : ∀ {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℂ) {a : HerSpace m V},
    a ∈ cone m → conjHerSpace V x a ∈ cone n

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Lemma 2.3**: if a family of convex cones `C_m ⊆ Her_m(V)` is
closed under scalar matrix conjugation, then for any pairing `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ`, the family
of levelwise dual cones `C_m^\vee ⊆ Her_m(W)` is also closed under scalar matrix conjugation. -/
theorem dual_cone_conj_closed (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (C : ∀ m : ℕ, PointedCone ℝ (HerSpace m V))
    (hconj : ∀ {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℂ) {a : HerSpace m V},
      a ∈ C m → conjHerSpace V x a ∈ C n)
    {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℂ) {b : HerSpace m W}
    (hb : b ∈ PointedCone.dual (matrixDualPairing B m) (C m : Set (HerSpace m V))) :
    conjHerSpace W x b ∈ PointedCone.dual (matrixDualPairing B n) (C n : Set (HerSpace n V)) := by
  intro a ha
  change 0 ≤ matrixDualPairing B n a (conjHerSpace W x b)
  have heq : conjHerSpace W x b = conjHerSpace W (xᴴ)ᴴ b := by
    rw [conjTranspose_conjTranspose]
  rw [heq, ← matrixDualPairing_conjHerSpace B xᴴ a b]
  exact hb (hconj xᴴ ha)

/-- **Definition 2.4 (`OperatorSystemDuality`)**: two operator systems `C` on `V` and `D` on `W`
are in *operator system duality* if there is a dual pair `(V, W, B)` whose induced matrix pairing
`matrixDualPairing B m` is a conic pairing between `C.cone m` and `D.cone m` at every level `m`. -/
structure OperatorSystemDuality (C : OperatorSystem V) (D : OperatorSystem W) where
  /-- The underlying bilinear pairing between `V` and `W`. -/
  pairing : V →ₗ[ℝ] W →ₗ[ℝ] ℝ
  /-- `pairing` separates points on both sides. -/
  isDualPair : IsDualPair pairing
  /-- Conic duality at every matrix level `m`. -/
  levelwise_conic : ∀ m : ℕ,
    IsConicPairing (matrixDualPairing pairing m) (C.cone m) (D.cone m)

/-- Symmetry of operator system duality (Section 2.2, line 421). -/
def OperatorSystemDuality.symm {C : OperatorSystem V} {D : OperatorSystem W}
    (h : OperatorSystemDuality C D) : OperatorSystemDuality D C where
  pairing := h.pairing.flip
  isDualPair := h.isDualPair.symm
  levelwise_conic m := by
    rw [← matrixDualPairing_flip]
    exact (h.levelwise_conic m).symm

@[simp, grind =] theorem OperatorSystemDuality.symm_pairing
    {C : OperatorSystem V} {D : OperatorSystem W} (h : OperatorSystemDuality C D) :
    h.symm.pairing = h.pairing.flip := rfl

/-- Matrix amplification `id_{Her_m(ℂ)} ⊗ ψ : Her_m(V₁) →ₗ[ℝ] Her_m(V₂)` of a linear map `ψ`. -/
def ampMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (m : ℕ) (ψ : V₁ →ₗ[ℝ] V₂) : HerSpace m V₁ →ₗ[ℝ] HerSpace m V₂ :=
  LinearMap.lTensor (HerMat m) ψ

@[simp, grind =] theorem ampMap_tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (m : ℕ) (ψ : V₁ →ₗ[ℝ] V₂) (A : HerMat m) (v : V₁) :
    ampMap m ψ (A ⊗ₜ[ℝ] v) = A ⊗ₜ[ℝ] ψ v := rfl

/-- Unitality of a linear map between operator systems (Section 2.2, line 383). -/
def OperatorSystem.IsUnital {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (C₁ : OperatorSystem V₁) (C₂ : OperatorSystem V₂) (ψ : V₁ →ₗ[ℝ] V₂) : Prop :=
  ψ C₁.unit = C₂.unit

/-- `m`-positivity of a linear map between operator systems (Section 2.2, line 384). -/
def OperatorSystem.IsMPositive {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (C₁ : OperatorSystem V₁) (C₂ : OperatorSystem V₂) (m : ℕ) (ψ : V₁ →ₗ[ℝ] V₂) : Prop :=
  (C₁.cone m).map (ampMap m ψ) ≤ C₂.cone m

/-- Complete positivity of a linear map between operator systems (Section 2.2, line 388). -/
def OperatorSystem.IsCompletelyPositive {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (C₁ : OperatorSystem V₁) (C₂ : OperatorSystem V₂) (ψ : V₁ →ₗ[ℝ] V₂) : Prop :=
  ∀ m : ℕ, C₁.IsMPositive C₂ m ψ

/-- Complete order embedding between operator systems. -/
def OperatorSystem.IsCompleteOrderEmbedding {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (C₁ : OperatorSystem V₁) (C₂ : OperatorSystem V₂) (ψ : V₁ →ₗ[ℝ] V₂) : Prop :=
  Function.Injective ψ ∧ ∀ m : ℕ, (C₂.cone m).comap (ampMap m ψ) = C₁.cone m

/-- Unital complete order isomorphism between operator systems. -/
def OperatorSystem.IsCompleteOrderIso {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (C₁ : OperatorSystem V₁) (C₂ : OperatorSystem V₂) (e : V₁ ≃ₗ[ℝ] V₂) : Prop :=
  C₁.IsUnital C₂ e.toLinearMap ∧
    C₁.IsCompletelyPositive C₂ e.toLinearMap ∧
    C₂.IsCompletelyPositive C₁ e.symm.toLinearMap

/-- Weak continuity of `ampMap m ψ` when `ψ` is weakly continuous. -/
theorem continuous_ampMap {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ} {B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ}
    (hB₁ : IsDualPair B₁) (ψ : V₁ →ₗ[ℝ] V₂)
    (hψ : Continuous (toWeakBilin B₂ ∘ ψ ∘ (toWeakBilin B₁).symm)) (m : ℕ) :
    Continuous (toWeakBilin (matrixDualPairing B₂ m) ∘ ampMap m ψ ∘
      (toWeakBilin (matrixDualPairing B₁ m)).symm) := by
  refine WeakBilin.continuous_of_continuous_eval (matrixDualPairing B₂ m) fun b ↦ ?_
  have heq : (fun a : WeakBilin (matrixDualPairing B₁ m) ↦
      matrixDualPairing B₂ m ((toWeakBilin (matrixDualPairing B₂ m) ∘ ampMap m ψ ∘
        (toWeakBilin (matrixDualPairing B₁ m)).symm) a) b) =
      fun a : WeakBilin (matrixDualPairing B₁ m) ↦
        matrixDualPairing B₁ m a (ampMap m (weakDualMap B₁ B₂ hB₁ ψ hψ) b) := by
    ext a
    change matrixDualPairing B₂ m (ampMap m ψ (a : HerSpace m V₁)) b =
      matrixDualPairing B₁ m (a : HerSpace m V₁)
        (ampMap m (weakDualMap B₁ B₂ hB₁ ψ hψ) b)
    induction (a : HerSpace m V₁) using TensorProduct.inductionOn with
    | tmul A v₁ =>
      induction b using TensorProduct.inductionOn with
      | tmul C w₂ =>
        simp only [ampMap_tmul, matrixDualPairing_tmul, weakDualMap_spec]
      | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
    | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]
  rw [heq]
  exact WeakBilin.eval_continuous (matrixDualPairing B₁ m)
    (ampMap m (weakDualMap B₁ B₂ hB₁ ψ hψ) b)

/-- Identification of the dual map of `ampMap m ψ` with `ampMap m (weakDualMap ... ψ)`. -/
theorem weakDualMap_ampMap {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ} {B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ}
    (hB₁ : IsDualPair B₁) (ψ : V₁ →ₗ[ℝ] V₂)
    (hψ : Continuous (toWeakBilin B₂ ∘ ψ ∘ (toWeakBilin B₁).symm)) (m : ℕ) :
    weakDualMap (matrixDualPairing B₁ m) (matrixDualPairing B₂ m)
      (isDualPair_matrixDualPairing hB₁ m) (ampMap m ψ) (continuous_ampMap hB₁ ψ hψ m) =
      ampMap m (weakDualMap B₁ B₂ hB₁ ψ hψ) := by
  refine (weakDualMap_unique (isDualPair_matrixDualPairing hB₁ m) ?_
    (continuous_ampMap hB₁ ψ hψ m)).symm
  intro a b
  induction a using TensorProduct.inductionOn with
  | tmul A v₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul C w₂ =>
      simp only [ampMap_tmul, matrixDualPairing_tmul, weakDualMap_spec]
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]

/-- **Complete positivity under dual maps** (Section 2.2, lines 425–427): given operator system
dualities `(C₁, D₁)` and `(C₂, D₂)`, a weakly continuous linear map `ψ : V₁ →ₗ[ℝ] V₂` is
completely positive if and only if its dual map `ψ^* : W₂ →ₗ[ℝ] W₁` is completely positive. -/
theorem isCompletelyPositive_iff_weakDualMap {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {C₁ : OperatorSystem V₁} {D₁ : OperatorSystem W₁} (hCD₁ : OperatorSystemDuality C₁ D₁)
    {C₂ : OperatorSystem V₂} {D₂ : OperatorSystem W₂} (hCD₂ : OperatorSystemDuality C₂ D₂)
    (ψ : V₁ →ₗ[ℝ] V₂)
    (hψ : Continuous (toWeakBilin hCD₂.pairing ∘ ψ ∘ (toWeakBilin hCD₁.pairing).symm)) :
    C₁.IsCompletelyPositive C₂ ψ ↔
      D₂.IsCompletelyPositive D₁ (weakDualMap hCD₁.pairing hCD₂.pairing hCD₁.isDualPair ψ hψ) := by
  constructor
  · intro hcp m
    rw [OperatorSystem.IsMPositive, ← weakDualMap_ampMap hCD₁.isDualPair ψ hψ m]
    exact (map_cone_le_iff_weakDualMap_le (isDualPair_matrixDualPairing hCD₁.isDualPair m)
      (hCD₁.levelwise_conic m) (hCD₂.levelwise_conic m) (ampMap m ψ)
      (continuous_ampMap hCD₁.isDualPair ψ hψ m)).mp (hcp m)
  · intro hcp m
    have hm := hcp m
    rw [OperatorSystem.IsMPositive, ← weakDualMap_ampMap hCD₁.isDualPair ψ hψ m] at hm
    exact (map_cone_le_iff_weakDualMap_le (isDualPair_matrixDualPairing hCD₁.isDualPair m)
      (hCD₁.levelwise_conic m) (hCD₂.levelwise_conic m) (ampMap m ψ)
      (continuous_ampMap hCD₁.isDualPair ψ hψ m)).mpr hm

/-- Injectivity of `ampMap m ι` when `ι : U →ₗ[ℝ] V` is injective (since `HerMat m` is a free
`ℝ`-module). -/
theorem ampMap_injective {U : Type*} [AddCommGroup U] [Module ℝ U]
    {ι : U →ₗ[ℝ] V} (hι : Function.Injective ι) (m : ℕ) :
    Function.Injective (ampMap m ι) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine matrixDualPairing_separatingLeft
    (P := (Module.Dual.eval ℝ V).comp ι)
    (fun u hu ↦ hι (by rw [map_zero]; exact (isDualPair_eval V).1 (ι u) hu)) m x fun y ↦ ?_
  suffices hpair : ∀ z : HerSpace m U,
      matrixDualPairing ((Module.Dual.eval ℝ V).comp ι) m z y =
        matrixDualPairing (Module.Dual.eval ℝ V) m (ampMap m ι z) y by
    rw [hpair x, hx, map_zero, LinearMap.zero_apply]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul A u =>
    induction y using TensorProduct.inductionOn with
    | tmul C f => simp [ampMap_tmul, matrixDualPairing_tmul]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, hz₁, hz₂]

/-- Surjectivity of `ampMap m π` when `π : W →ₗ[ℝ] X` is surjective (right-exactness of tensor
product). -/
theorem ampMap_surjective {X : Type*} [AddCommGroup X] [Module ℝ X]
    {π : W →ₗ[ℝ] X} (hπ : Function.Surjective π) (m : ℕ) :
    Function.Surjective (ampMap m π) :=
  LinearMap.lTensor_surjective (HerMat m) hπ

/-- Commutation of `ampMap` and `conjHerSpace`:
`(id ⊗ ψ)(x^* a x) = x^* ((id ⊗ ψ)(a)) x`. -/
theorem ampMap_conjHerSpace {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (ψ : V₁ →ₗ[ℝ] V₂) {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) ℂ) (a : HerSpace m V₁) :
    ampMap n ψ (conjHerSpace V₁ x a) = conjHerSpace V₂ x (ampMap m ψ a) := by
  induction a using TensorProduct.inductionOn with
  | tmul A v => simp [ampMap_tmul, conjHerSpace_tmul]
  | add a₁ a₂ ha₁ ha₂ => simp [map_add, ha₁, ha₂]

end OperatorSystems

end Papers.arxiv_2608_16395
