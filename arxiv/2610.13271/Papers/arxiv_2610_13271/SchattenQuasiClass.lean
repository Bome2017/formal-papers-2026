module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Analysis.OperatorIdeal.FiniteRank
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import TauCeti.Analysis.InnerProductSpace.Frame
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra


/-!
# Schatten Quasi-Class Carrier and Two-Sided Support Orthogonality

This module defines the Schatten $p$-quasi-class carrier `SchattenClass p H`, the Schatten
$p$-quasi-norm `schattenQuasiNorm`, left and right support subspaces and orthogonal projections
`leftSupport`, `rightSupport`, `leftSupportProj`, `rightSupportProj`, and two-sided support
orthogonality `SupportOrthogonal` in Lean with standard axioms.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_13271
/-! ### 1. Schatten Quasi-Class Carrier and Quasi-Norm -/

section Carrier

variable (p : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **Schatten $p$-class** $\mathcal{S}_p(H)$ of bounded linear operators on a complex Hilbert
space $H$, guarded so that nonpositive exponents yield the trivial zero space. -/
@[ext]
structure SchattenClass where
  /-- The underlying bounded linear operator on $H$. -/
  op : H →L[ℂ] H
  /-- Membership in the quasi-Schatten class for $p > 0$, or vanishing for $p \le 0$. -/
  mem_schatten : (0 < p ∧ op.MemSchatten p) ∨ (p ≤ 0 ∧ op = 0)

variable {p H}

/-- Coercion from `SchattenClass p H` to bounded linear endomorphisms `H →L[ℂ] H`. -/
instance instCoeOutSchattenClass : CoeOut (SchattenClass p H) (H →L[ℂ] H) where
  coe := SchattenClass.op

@[simp]
theorem SchattenClass.coe_mk (T : H →L[ℂ] H) (hT) :
    ((⟨T, hT⟩ : SchattenClass p H) : H →L[ℂ] H) = T := rfl

theorem SchattenClass.op_injective :
    Function.Injective (SchattenClass.op : SchattenClass p H → H →L[ℂ] H) :=
  fun _ _ ↦ SchattenClass.ext

@[simp, grind =]
theorem SchattenClass.op_inj {A B : SchattenClass p H} : A.op = B.op ↔ A = B :=
  SchattenClass.op_injective.eq_iff

theorem SchattenClass.memSchatten_of_pos (hp : 0 < p) (A : SchattenClass p H) :
    A.op.MemSchatten p := by
  rcases A.mem_schatten with ⟨-, hA⟩ | ⟨hp', -⟩
  · exact hA
  · exact absurd hp (not_lt.mpr hp')

theorem SchattenClass.op_eq_zero_of_nonpos (hp : p ≤ 0) (A : SchattenClass p H) :
    A.op = 0 := by
  rcases A.mem_schatten with ⟨hp', -⟩ | ⟨-, h0⟩
  · exact absurd hp' (not_lt.mpr hp)
  · exact h0

/-- Zero element of `SchattenClass p H`. -/
instance instZeroSchattenClass : Zero (SchattenClass p H) where
  zero := ⟨0, by
    rcases lt_or_ge 0 p with hp | hp
    · exact Or.inl ⟨hp, ContinuousLinearMap.memSchatten_zero hp⟩
    · exact Or.inr ⟨hp, rfl⟩⟩

@[simp, grind =]
theorem SchattenClass.op_zero : (0 : SchattenClass p H).op = 0 := rfl

theorem SchattenClass.eq_zero_of_nonpos (hp : p ≤ 0) (A : SchattenClass p H) :
    A = 0 :=
  SchattenClass.ext (A.op_eq_zero_of_nonpos hp)

theorem SchattenClass.subsingleton_of_nonpos (hp : p ≤ 0) :
    Subsingleton (SchattenClass p H) :=
  ⟨fun A B ↦ (A.eq_zero_of_nonpos hp).trans (B.eq_zero_of_nonpos hp).symm⟩

/-- Addition on `SchattenClass p H`. -/
instance instAddSchattenClass : Add (SchattenClass p H) where
  add A B := ⟨A.op + B.op, by
    rcases lt_or_ge 0 p with hp | hp
    · exact Or.inl ⟨hp, (A.memSchatten_of_pos hp).add (B.memSchatten_of_pos hp)⟩
    · exact Or.inr ⟨hp, by rw [A.op_eq_zero_of_nonpos hp, B.op_eq_zero_of_nonpos hp, add_zero]⟩⟩

/-- Negation on `SchattenClass p H`. -/
instance instNegSchattenClass : Neg (SchattenClass p H) where
  neg A := ⟨-A.op, by
    rcases lt_or_ge 0 p with hp | hp
    · exact Or.inl ⟨hp, (A.memSchatten_of_pos hp).neg⟩
    · exact Or.inr ⟨hp, by rw [A.op_eq_zero_of_nonpos hp, neg_zero]⟩⟩

/-- Subtraction on `SchattenClass p H`. -/
instance instSubSchattenClass : Sub (SchattenClass p H) where
  sub A B := ⟨A.op - B.op, by
    rcases lt_or_ge 0 p with hp | hp
    · exact Or.inl ⟨hp, (A.memSchatten_of_pos hp).sub (B.memSchatten_of_pos hp)⟩
    · exact Or.inr ⟨hp, by rw [A.op_eq_zero_of_nonpos hp, B.op_eq_zero_of_nonpos hp, sub_zero]⟩⟩

/-- Scalar multiplication by `ℂ` on `SchattenClass p H`. -/
instance instSMulComplexSchattenClass : SMul ℂ (SchattenClass p H) where
  smul c A := ⟨c • A.op, by
    rcases lt_or_ge 0 p with hp | hp
    · exact Or.inl ⟨hp, (A.memSchatten_of_pos hp).smul c⟩
    · exact Or.inr ⟨hp, by rw [A.op_eq_zero_of_nonpos hp, smul_zero]⟩⟩

/-- Scalar multiplication by `ℝ` on `SchattenClass p H`. -/
instance instSMulRealSchattenClass : SMul ℝ (SchattenClass p H) where
  smul r A := (r : ℂ) • A

instance instSMulNatSchattenClass : SMul ℕ (SchattenClass p H) where
  smul n A := (n : ℂ) • A

instance instSMulIntSchattenClass : SMul ℤ (SchattenClass p H) where
  smul z A := (z : ℂ) • A

@[simp, grind =]
theorem SchattenClass.op_add (A B : SchattenClass p H) : (A + B).op = A.op + B.op := rfl

@[simp, grind =]
theorem SchattenClass.op_neg (A : SchattenClass p H) : (-A).op = -A.op := rfl

@[simp, grind =]
theorem SchattenClass.op_sub (A B : SchattenClass p H) : (A - B).op = A.op - B.op := rfl

@[simp, grind =]
theorem SchattenClass.op_smul (c : ℂ) (A : SchattenClass p H) : (c • A).op = c • A.op := rfl

@[simp, grind =]
theorem SchattenClass.op_real_smul (r : ℝ) (A : SchattenClass p H) :
    (r • A).op = r • A.op := Complex.coe_smul r A.op

instance instAddCommGroupSchattenClass : AddCommGroup (SchattenClass p H) :=
  SchattenClass.op_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _) (fun _ _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

instance instModuleComplexSchattenClass : Module ℂ (SchattenClass p H) :=
  SchattenClass.op_injective.module ℂ
    { toFun := SchattenClass.op, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

instance instModuleRealSchattenClass : Module ℝ (SchattenClass p H) :=
  SchattenClass.op_injective.module ℝ
    { toFun := SchattenClass.op, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    SchattenClass.op_real_smul

instance instIsScalarTowerRealComplexSchattenClass :
    IsScalarTower ℝ ℂ (SchattenClass p H) where
  smul_assoc r c A := SchattenClass.ext <| by
    simp only [SchattenClass.op_smul, SchattenClass.op_real_smul, smul_assoc]

@[simp]
theorem SchattenClass.op_sum {ι : Type*} (s : Finset ι) (f : ι → SchattenClass p H) :
    (∑ i ∈ s, f i).op = ∑ i ∈ s, (f i).op :=
  map_sum ({ toFun := SchattenClass.op, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    SchattenClass p H →+ (H →L[ℂ] H)) f s

/-- Construct an element of `SchattenClass p H` from `T.MemSchatten p`. -/
def ofMemSchatten {T : H →L[ℂ] H} (hT : T.MemSchatten p) : SchattenClass p H where
  op := T
  mem_schatten := by exact Or.inl ⟨hT.pos, hT⟩

@[simp, grind =]
theorem op_ofMemSchatten {T : H →L[ℂ] H} (hT : T.MemSchatten p) :
    (ofMemSchatten hT).op = T := rfl

/-- Construct an element of `SchattenClass p H` (`p > 0`) from a finite-rank operator. -/
def ofHasFiniteRange (hp : 0 < p) {T : H →L[ℂ] H} (hT : (T : H →ₗ[ℂ] H).HasFiniteRange) :
    SchattenClass p H where
  op := T
  mem_schatten := by
    have : FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) := Module.Finite.iff_fg.mpr hT
    exact Or.inl ⟨hp, ContinuousLinearMap.memSchatten_of_rank_le hp
      (n := Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)))
      (Module.finrank_eq_rank ℂ _).symm.le⟩

@[simp, grind =]
theorem op_ofHasFiniteRange (hp : 0 < p) {T : H →L[ℂ] H}
    (hT : (T : H →ₗ[ℂ] H).HasFiniteRange) :
    (ofHasFiniteRange hp hT).op = T := rfl

/-- Construct a rank-one operator `InnerProductSpace.rankOne ℂ ξ η` in `SchattenClass p H`
for `p > 0`. -/
def mkRankOne (hp : 0 < p) (ξ η : H) : SchattenClass p H where
  op := rankOne ℂ ξ η
  mem_schatten := by
    exact (ofHasFiniteRange hp
      (ContinuousLinearMap.hasFiniteRange_smulRight (innerSL ℂ η) ξ)).mem_schatten

@[simp, grind =]
theorem op_mkRankOne (hp : 0 < p) (ξ η : H) :
    (mkRankOne hp ξ η).op = rankOne ℂ ξ η := rfl

/-- The **Schatten $p$-quasi-norm** $\|A\|_p = (\sum_{n \ge 0} s_n(A)^p)^{1/p}$ for $p > 0$,
and $0$ for $p \le 0$. -/
def schattenQuasiNorm (A : SchattenClass p H) : ℝ :=
  if 0 < p then (∑' n : ℕ, (A.op.singularValue n : ℝ) ^ p) ^ (1 / p) else 0

/-- Definitional unfolding of `schattenQuasiNorm`. -/
theorem schattenQuasiNorm_def (A : SchattenClass p H) :
    schattenQuasiNorm A =
      if 0 < p then (∑' n : ℕ, (A.op.singularValue n : ℝ) ^ p) ^ (1 / p) else 0 := rfl

theorem schattenQuasiNorm_of_pos (hp : 0 < p) (A : SchattenClass p H) :
    schattenQuasiNorm A = (∑' n : ℕ, (A.op.singularValue n : ℝ) ^ p) ^ (1 / p) := by
  rw [schattenQuasiNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

@[simp]
theorem schattenQuasiNorm_of_nonpos (hp : p ≤ 0) (A : SchattenClass p H) :
    schattenQuasiNorm A = 0 := by
  rw [schattenQuasiNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)]

theorem schattenQuasiNorm_nonneg (A : SchattenClass p H) : 0 ≤ schattenQuasiNorm A := by
  by_cases hp : 0 < p
  · rw [schattenQuasiNorm_of_pos hp]
    exact Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p) _
  · simp [not_lt.mp hp]

/-- Bridge between `ContinuousLinearMap.schattenQuasiGauge` and `schattenQuasiNorm` for $p > 0$. -/
theorem toReal_schattenQuasiGauge_eq (hp : 0 < p) (A : SchattenClass p H) :
    (A.op.schattenQuasiGauge p).toReal = schattenQuasiNorm A := by
  have hA := A.memSchatten_of_pos hp
  rw [ContinuousLinearMap.schattenQuasiGauge_of_pos hp, schattenQuasiNorm_of_pos hp,
    ← ENNReal.toReal_rpow]
  congr 1
  have hcoe : (fun n : ℕ ↦ (A.op.singularValue n : ℝ≥0∞) ^ p) =
      fun n : ℕ ↦ ENNReal.ofReal ((A.op.singularValue n : ℝ) ^ p) := funext fun n ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp.le, ENNReal.ofReal_coe_nnreal]
  rw [hcoe, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p) hA.summable,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p)]

theorem ofReal_schattenQuasiNorm_eq_schattenQuasiGauge (hp : 0 < p) (A : SchattenClass p H) :
    ENNReal.ofReal (schattenQuasiNorm A) = A.op.schattenQuasiGauge p := by
  rw [← toReal_schattenQuasiGauge_eq hp A, ENNReal.ofReal_toReal
    ((ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p A.op).mp
      (A.memSchatten_of_pos hp)).ne]

/-- For $p > 0$, raising `schattenQuasiNorm A` to the $p$-th power recovers the singular-value
series $\sum_{n \ge 0} s_n(A)^p$. -/
theorem schattenQuasiNorm_rpow (hp : 0 < p) (A : SchattenClass p H) :
    schattenQuasiNorm A ^ p = ∑' n : ℕ, (A.op.singularValue n : ℝ) ^ p := by
  rw [schattenQuasiNorm_of_pos hp,
    ← Real.rpow_mul (tsum_nonneg fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

theorem ofReal_schattenQuasiNorm_rpow (hp : 0 < p) (A : SchattenClass p H) :
    ENNReal.ofReal (schattenQuasiNorm A ^ p) = ∑' n : ℕ, (A.op.singularValue n : ℝ≥0∞) ^ p := by
  have hA := A.memSchatten_of_pos hp
  rw [schattenQuasiNorm_rpow hp A,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p) hA.summable]
  exact tsum_congr fun n ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp.le, ENNReal.ofReal_coe_nnreal]

@[simp]
theorem schattenQuasiNorm_zero : schattenQuasiNorm (0 : SchattenClass p H) = 0 := by
  by_cases hp : 0 < p
  · rw [← toReal_schattenQuasiGauge_eq hp 0, SchattenClass.op_zero,
      ContinuousLinearMap.schattenQuasiGauge_zero hp, ENNReal.toReal_zero]
  · exact schattenQuasiNorm_of_nonpos (not_lt.mp hp) 0

@[simp]
theorem schattenQuasiNorm_smul (c : ℂ) (A : SchattenClass p H) :
    schattenQuasiNorm (c • A) = ‖c‖ * schattenQuasiNorm A := by
  by_cases hp : 0 < p
  · rw [← toReal_schattenQuasiGauge_eq hp (c • A), ← toReal_schattenQuasiGauge_eq hp A,
      SchattenClass.op_smul, ContinuousLinearMap.schattenQuasiGauge_smul hp,
      ENNReal.toReal_mul, toReal_eNorm]
  · simp [schattenQuasiNorm_of_nonpos (not_lt.mp hp)]

@[simp]
theorem schattenQuasiNorm_real_smul (r : ℝ) (A : SchattenClass p H) :
    schattenQuasiNorm (r • A) = |r| * schattenQuasiNorm A := by
  change schattenQuasiNorm ((r : ℂ) • A) = |r| * schattenQuasiNorm A
  rw [schattenQuasiNorm_smul, Complex.norm_real, Real.norm_eq_abs]

@[simp]
theorem schattenQuasiNorm_neg (A : SchattenClass p H) :
    schattenQuasiNorm (-A) = schattenQuasiNorm A := by
  simpa using schattenQuasiNorm_smul (-1 : ℂ) A

theorem schattenQuasiNorm_sub_comm (A B : SchattenClass p H) :
    schattenQuasiNorm (A - B) = schattenQuasiNorm (B - A) := by
  rw [← neg_sub, schattenQuasiNorm_neg]

/-- The Schatten $p$-quasi-norm dominates the operator norm for every $p \in \mathbb{R}$. -/
theorem opNorm_le_schattenQuasiNorm (A : SchattenClass p H) :
    ‖A.op‖ ≤ schattenQuasiNorm A := by
  by_cases hp : 0 < p
  · have hlt := (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p A.op).mp
      (A.memSchatten_of_pos hp)
    rw [← toReal_schattenQuasiGauge_eq hp A, ← toReal_eNorm A.op]
    exact ENNReal.toReal_mono hlt.ne (ContinuousLinearMap.enorm_le_schattenQuasiGauge p A.op)
  · rw [A.op_eq_zero_of_nonpos (not_lt.mp hp), norm_zero]
    exact schattenQuasiNorm_nonneg A

@[simp]
theorem schattenQuasiNorm_eq_zero_iff (A : SchattenClass p H) :
    schattenQuasiNorm A = 0 ↔ A = 0 :=
  ⟨fun h ↦ SchattenClass.ext (norm_le_zero_iff.mp (h ▸ opNorm_le_schattenQuasiNorm A)),
    fun h ↦ h ▸ schattenQuasiNorm_zero⟩

theorem schattenQuasiNorm_pos_iff {A : SchattenClass p H} :
    0 < schattenQuasiNorm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (schattenQuasiNorm_nonneg A), ne_comm,
    ne_eq, schattenQuasiNorm_eq_zero_iff]

theorem schattenQuasiNorm_mkRankOne (hp : 0 < p) (ξ η : H) :
    schattenQuasiNorm (mkRankOne hp ξ η) = ‖ξ‖ * ‖η‖ := by
  have hrank : (rankOne ℂ ξ η).rank ≤ (1 : ℕ) := by
    have hle : LinearMap.range ((rankOne ℂ ξ η : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
        Submodule.span ℂ {ξ} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ ⟪η, x⟫_ℂ (Submodule.subset_span rfl)
    exact (Submodule.rank_mono hle).trans (by simpa using rank_span_le ({ξ} : Set H))
  rw [schattenQuasiNorm_of_pos hp, op_mkRankOne,
    tsum_eq_single 0 (fun n hn ↦ by
      rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le
        (hrank.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)),
        NNReal.coe_zero, Real.zero_rpow hp.ne']),
    ContinuousLinearMap.singularValue_zero, coe_nnNorm, norm_rankOne,
    ← Real.rpow_mul (mul_nonneg (norm_nonneg ξ) (norm_nonneg η)),
    mul_one_div_cancel hp.ne', Real.rpow_one]

section CompleteCarrier

variable [CompleteSpace H]

/-- Every operator in `SchattenClass p H` on a complete Hilbert space is compact. -/
theorem SchattenClass.isCompactOperator (A : SchattenClass p H) :
    IsCompactOperator A.op := by
  rcases A.mem_schatten with ⟨-, hA⟩ | ⟨-, h0⟩
  · exact hA.isCompactOperator
  · rw [h0]; exact isCompactOperator_zero

/-- Hilbert-space adjoint on `SchattenClass p H`. -/
def SchattenClass.adjoint (A : SchattenClass p H) : SchattenClass p H where
  op := A.op†
  mem_schatten := by
    rcases A.mem_schatten with ⟨hp, hA⟩ | ⟨hp, h0⟩
    · exact Or.inl ⟨hp, (ContinuousLinearMap.memSchatten_adjoint_iff p A.op).mpr hA⟩
    · exact Or.inr ⟨hp, by simp [h0]⟩

@[simp, grind =]
theorem SchattenClass.op_adjoint (A : SchattenClass p H) : A.adjoint.op = A.op† := rfl

@[simp]
theorem SchattenClass.adjoint_adjoint (A : SchattenClass p H) : A.adjoint.adjoint = A :=
  SchattenClass.ext <| by simp

@[simp]
theorem SchattenClass.adjoint_zero : (0 : SchattenClass p H).adjoint = 0 :=
  SchattenClass.ext <| by simp

@[simp]
theorem SchattenClass.adjoint_add (A B : SchattenClass p H) :
    (A + B).adjoint = A.adjoint + B.adjoint := SchattenClass.ext <| by simp

@[simp]
theorem SchattenClass.adjoint_neg (A : SchattenClass p H) : (-A).adjoint = -A.adjoint :=
  SchattenClass.ext <| by simp

@[simp]
theorem SchattenClass.adjoint_sub (A B : SchattenClass p H) :
    (A - B).adjoint = A.adjoint - B.adjoint := SchattenClass.ext <| by simp

@[simp]
theorem SchattenClass.adjoint_smul (c : ℂ) (A : SchattenClass p H) :
    (c • A).adjoint = star c • A.adjoint :=
  SchattenClass.ext <| by
    simpa only [SchattenClass.op_adjoint, SchattenClass.op_smul, RCLike.star_def] using
      ContinuousLinearMap.adjoint.map_smulₛₗ c A.op

@[simp]
theorem schattenQuasiNorm_adjoint (A : SchattenClass p H) :
    schattenQuasiNorm A.adjoint = schattenQuasiNorm A := by
  by_cases hp : 0 < p
  · rw [← toReal_schattenQuasiGauge_eq hp A.adjoint, ← toReal_schattenQuasiGauge_eq hp A,
      SchattenClass.op_adjoint, ContinuousLinearMap.schattenQuasiGauge_adjoint]
  · simp [schattenQuasiNorm_of_nonpos (not_lt.mp hp)]

/-- Triangle inequality for `schattenQuasiNorm` in the Banach regime $1 \le p$. -/
theorem schattenQuasiNorm_add_le (hp : 1 ≤ p) (A B : SchattenClass p H) :
    schattenQuasiNorm (A + B) ≤ schattenQuasiNorm A + schattenQuasiNorm B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hA := (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p A.op).mp
    (A.memSchatten_of_pos hp0)
  have hB := (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p B.op).mp
    (B.memSchatten_of_pos hp0)
  rw [← toReal_schattenQuasiGauge_eq hp0 (A + B), ← toReal_schattenQuasiGauge_eq hp0 A,
    ← toReal_schattenQuasiGauge_eq hp0 B, ← ENNReal.toReal_add hA.ne hB.ne]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA.ne, hB.ne⟩) ?_
  rw [SchattenClass.op_add, ContinuousLinearMap.schattenQuasiGauge_eq_gauge_schatten hp,
    ContinuousLinearMap.schattenQuasiGauge_eq_gauge_schatten hp,
    ContinuousLinearMap.schattenQuasiGauge_eq_gauge_schatten hp]
  exact (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge_add_le A.op B.op

end CompleteCarrier

end Carrier

/-! ### 2. Support Projections, Support Orthogonality, and Rotfel'd–McCarthy Subadditivity -/

section SupportDefs

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **left support subspace** $\overline{\mathrm{ran}(A)}$ of `A : SchattenClass p H`. -/
def leftSupport (A : SchattenClass p H) : Submodule ℂ H := A.op.range.topologicalClosure

theorem leftSupport_def (A : SchattenClass p H) :
    leftSupport A = A.op.range.topologicalClosure := rfl

@[simp]
theorem leftSupport_zero : leftSupport (0 : SchattenClass p H) = ⊥ := by
  rw [leftSupport, SchattenClass.op_zero, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.range_zero]
  exact isClosed_singleton.submodule_topologicalClosure_eq

@[simp]
theorem leftSupport_neg (A : SchattenClass p H) : leftSupport (-A) = leftSupport A := by
  simp [leftSupport, LinearMap.range_neg]

end SupportDefs

section SupportAndSubadditivity

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **right support subspace** $\overline{\mathrm{ran}(A^*)}$ of `A : SchattenClass p H`. -/
def rightSupport (A : SchattenClass p H) : Submodule ℂ H := (A.op†).range.topologicalClosure

theorem rightSupport_def (A : SchattenClass p H) :
    rightSupport A = (A.op†).range.topologicalClosure := rfl

instance instCompleteSpaceLeftSupport (A : SchattenClass p H) : CompleteSpace (leftSupport A) :=
  (A.op.range.isClosed_topologicalClosure).completeSpace_coe

instance instCompleteSpaceRightSupport (A : SchattenClass p H) : CompleteSpace (rightSupport A) :=
  ((A.op†).range.isClosed_topologicalClosure).completeSpace_coe

/-- The **left support projection** $\ell(A)$ onto $\overline{\mathrm{ran}(A)}$. -/
def leftSupportProj (A : SchattenClass p H) : H →L[ℂ] H := (leftSupport A).starProjection

/-- The **right support projection** $r(A)$ onto $\overline{\mathrm{ran}(A^*)}$. -/
def rightSupportProj (A : SchattenClass p H) : H →L[ℂ] H := (rightSupport A).starProjection

theorem leftSupportProj_def (A : SchattenClass p H) :
    leftSupportProj A = (leftSupport A).starProjection := rfl

theorem rightSupportProj_def (A : SchattenClass p H) :
    rightSupportProj A = (rightSupport A).starProjection := rfl

@[simp]
theorem leftSupport_adjoint (A : SchattenClass p H) :
    leftSupport A.adjoint = rightSupport A := rfl

@[simp]
theorem rightSupport_adjoint (A : SchattenClass p H) :
    rightSupport A.adjoint = leftSupport A := by simp [rightSupport, leftSupport]

@[simp]
theorem rightSupport_zero : rightSupport (0 : SchattenClass p H) = ⊥ := by
  rw [← leftSupport_adjoint, SchattenClass.adjoint_zero, leftSupport_zero]

@[simp]
theorem rightSupport_neg (A : SchattenClass p H) : rightSupport (-A) = rightSupport A := by
  rw [← leftSupport_adjoint, SchattenClass.adjoint_neg, leftSupport_neg, leftSupport_adjoint]

theorem orthogonal_leftSupport (A : SchattenClass p H) : (leftSupport A)ᗮ = (A.op†).ker := by
  apply le_antisymm
  · exact (Submodule.orthogonal_le (Submodule.le_topologicalClosure A.op.range)).trans_eq
      A.op.orthogonal_range
  · rw [← A.op.orthogonal_range]
    intro x hx y hy
    have hker : A.op.range ≤ LinearMap.ker (innerSL ℂ x : H →ₗ[ℂ] ℂ) := fun z hz ↦
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hx z hz)
    exact inner_eq_zero_symm.mp
      (((innerSL ℂ x).isClosed_ker.submodule_topologicalClosure_eq ▸
        Submodule.topologicalClosure_mono hker) hy)

theorem orthogonal_rightSupport (A : SchattenClass p H) : (rightSupport A)ᗮ = A.op.ker := by
  simpa [leftSupport_adjoint] using orthogonal_leftSupport A.adjoint

@[simp]
theorem leftSupport_eq_bot_iff (A : SchattenClass p H) : leftSupport A = ⊥ ↔ A = 0 := by
  rw [← Submodule.orthogonal_eq_top_iff, orthogonal_leftSupport, LinearMap.ker_eq_top]
  exact ⟨fun h ↦ SchattenClass.ext (ContinuousLinearMap.adjoint.map_eq_zero_iff.mp
    (ContinuousLinearMap.coe_inj.mp h)), fun h ↦ by simp [h]⟩

@[simp]
theorem rightSupport_eq_bot_iff (A : SchattenClass p H) : rightSupport A = ⊥ ↔ A = 0 := by
  rw [← leftSupport_adjoint, leftSupport_eq_bot_iff]
  exact ⟨fun h ↦ by simpa using congrArg SchattenClass.adjoint h, fun h ↦ by simp [h]⟩

/-- **Two-sided support orthogonality** $A \perp_s B$, defined by $A^* B = 0$ and $A B^* = 0$. -/
def SupportOrthogonal (A B : SchattenClass p H) : Prop :=
  A.op† ∘L B.op = 0 ∧ A.op ∘L B.op† = 0

/-- Definitional unfolding of `SupportOrthogonal`. -/
theorem supportOrthogonal_def (A B : SchattenClass p H) :
    SupportOrthogonal A B ↔ A.op† ∘L B.op = 0 ∧ A.op ∘L B.op† = 0 := Iff.rfl

@[grind =]
theorem supportOrthogonal_iff {A B : SchattenClass p H} :
    SupportOrthogonal A B ↔ A.op† ∘L B.op = 0 ∧ A.op ∘L B.op† = 0 := Iff.rfl

theorem SupportOrthogonal.symm {A B : SchattenClass p H} (h : SupportOrthogonal A B) :
    SupportOrthogonal B A :=
  ⟨by simpa using congrArg ContinuousLinearMap.adjoint h.1,
    by simpa using congrArg ContinuousLinearMap.adjoint h.2⟩

theorem supportOrthogonal_comm {A B : SchattenClass p H} :
    SupportOrthogonal A B ↔ SupportOrthogonal B A :=
  ⟨SupportOrthogonal.symm, SupportOrthogonal.symm⟩

@[simp]
theorem supportOrthogonal_zero_left (B : SchattenClass p H) : SupportOrthogonal 0 B := by
  simp [supportOrthogonal_iff]

@[simp]
theorem supportOrthogonal_zero_right (A : SchattenClass p H) : SupportOrthogonal A 0 := by
  simp [supportOrthogonal_iff]

@[simp]
theorem supportOrthogonal_neg_left {A B : SchattenClass p H} :
    SupportOrthogonal (-A) B ↔ SupportOrthogonal A B := by simp [supportOrthogonal_iff]

@[simp]
theorem supportOrthogonal_neg_right {A B : SchattenClass p H} :
    SupportOrthogonal A (-B) ↔ SupportOrthogonal A B := by simp [supportOrthogonal_iff]

theorem SupportOrthogonal.smul_left {A B : SchattenClass p H} (h : SupportOrthogonal A B)
    (c : ℂ) : SupportOrthogonal (c • A) B :=
  ⟨by rw [SchattenClass.op_smul, ContinuousLinearMap.adjoint.map_smulₛₗ,
        ContinuousLinearMap.smul_comp, h.1, smul_zero],
   by rw [SchattenClass.op_smul, ContinuousLinearMap.smul_comp, h.2, smul_zero]⟩

theorem SupportOrthogonal.smul_right {A B : SchattenClass p H} (h : SupportOrthogonal A B)
    (c : ℂ) : SupportOrthogonal A (c • B) := (h.symm.smul_left c).symm

theorem SupportOrthogonal.real_smul_left {A B : SchattenClass p H} (h : SupportOrthogonal A B)
    (r : ℝ) : SupportOrthogonal (r • A) B := h.smul_left (r : ℂ)

theorem SupportOrthogonal.real_smul_right {A B : SchattenClass p H} (h : SupportOrthogonal A B)
    (r : ℝ) : SupportOrthogonal A (r • B) := h.smul_right (r : ℂ)

@[simp]
theorem supportOrthogonal_self_iff (A : SchattenClass p H) : SupportOrthogonal A A ↔ A = 0 := by
  refine ⟨fun h ↦ SchattenClass.ext ?_, fun h ↦ h ▸ supportOrthogonal_zero_left 0⟩
  ext x
  have hx : (A.op†) (A.op x) = 0 := DFunLike.congr_fun h.1 x
  exact inner_self_eq_zero.mp
    (by rw [← ContinuousLinearMap.adjoint_inner_right, hx, inner_zero_right])

end SupportAndSubadditivity

section StarProjHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma starProjection_comp_starProjection_eq_zero_iff (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    U.starProjection ∘L V.starProjection = 0 ↔ U ≤ Vᗮ := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro v hv
    have hv0 : U.starProjection v = 0 := by
      simpa [Submodule.starProjection_eq_self_iff.mpr hv] using DFunLike.congr_fun h v
    rw [← Submodule.starProjection_eq_self_iff.mpr hu,
      ← Submodule.inner_starProjection_left_eq_right, hv0, inner_zero_left]
  · ext x
    have hmem : V.starProjection x ∈ Uᗮ :=
      fun u hu ↦ inner_eq_zero_symm.mp (h hu (V.starProjection x) (V.starProjection_apply_mem x))
    exact (Submodule.starProjection_apply_eq_zero_iff U).mpr hmem

end StarProjHelper

section SupportOrthogonalProps

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem supportOrthogonal_iff_support_le_orthogonal {A B : SchattenClass p H} :
    SupportOrthogonal A B ↔
      leftSupport B ≤ (leftSupport A)ᗮ ∧ rightSupport B ≤ (rightSupport A)ᗮ := by
  have h1 : A.op† ∘L B.op = 0 ↔ leftSupport B ≤ (leftSupport A)ᗮ := by
    rw [orthogonal_leftSupport, leftSupport]
    refine ⟨fun h ↦ (A.op†).isClosed_ker.submodule_topologicalClosure_eq ▸
        Submodule.topologicalClosure_mono ?_,
      fun h ↦ ContinuousLinearMap.ext fun x ↦ h (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)⟩
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  have h2 : A.op ∘L B.op† = 0 ↔ rightSupport B ≤ (rightSupport A)ᗮ := by
    rw [orthogonal_rightSupport, rightSupport]
    refine ⟨fun h ↦ A.op.isClosed_ker.submodule_topologicalClosure_eq ▸
        Submodule.topologicalClosure_mono ?_,
      fun h ↦ ContinuousLinearMap.ext fun x ↦ h (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)⟩
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  exact and_congr h1 h2

/-- Equivalence between `SupportOrthogonal A B` and orthogonality of the left and right support
projections $\ell(A)\ell(B) = 0$ and $r(A)r(B) = 0$. -/
theorem supportOrthogonal_iff_supportProj_mul_eq_zero {A B : SchattenClass p H} :
    SupportOrthogonal A B ↔
      leftSupportProj A ∘L leftSupportProj B = 0 ∧
        rightSupportProj A ∘L rightSupportProj B = 0 := by
  rw [leftSupportProj_def, leftSupportProj_def, rightSupportProj_def, rightSupportProj_def,
    starProjection_comp_starProjection_eq_zero_iff,
    starProjection_comp_starProjection_eq_zero_iff,
    supportOrthogonal_comm, supportOrthogonal_iff_support_le_orthogonal]


end SupportOrthogonalProps

end Papers.arxiv_2610_13271
