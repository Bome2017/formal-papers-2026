module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongpei Li, Yicheng Huang, Huikang Liu,
   Dongdong Ge, Yinyu Ye, "PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP",
   arXiv:2602.23967, https://arxiv.org/abs/2602.23967v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23967.TerminationCriteria
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Primal and Dual Infeasibility Certificates and Termination Criteria

Farkas dual ray certificates of primal infeasibility, the `PRIMAL_INFEASIBLE` residual criterion,
recession cones of extended boxes, primal unboundedness characterization via dual infeasibility
rays, and the `DUAL_INFEASIBLE` residual criterion from Section 5 of Hongpei Li, Yicheng Huang,
Huikang Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced Version of PDHCG for Large-Scale
Convex QP* (`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.IsPrimalInfeasibilityRay`,
  `Papers.arxiv_2602_23967.not_isTwoSidedQPFeasible_of_isPrimalInfeasibilityRay`,
  `Papers.arxiv_2602_23967.exists_isPrimalInfeasibilityRay_iff_isEmpty_twoSidedQPFeasibleSet`,
  `Papers.arxiv_2602_23967.primalInfeasRayCandidate`,
  `Papers.arxiv_2602_23967.SatisfiesPrimalInfeasTermination`,
  `Papers.arxiv_2602_23967.not_satisfiesPrimalInfeasTermination_zero`,
  `Papers.arxiv_2602_23967.satisfiesPrimalInfeasTermination_zero_iff_isPrimalInfeasibilityRay`.
- `Papers.arxiv_2602_23967.mem_recessionCone_extendedBox_iff`,
  `Papers.arxiv_2602_23967.extendedBoxRecessionProj`,
  `Papers.arxiv_2602_23967.IsDualInfeasibilityRay`,
  `Papers.arxiv_2602_23967.isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay`,
  `Papers.arxiv_2602_23967.exists_isDualInfeasibilityRay_of_isTwoSidedQPUnbounded`,
  `Papers.arxiv_2602_23967.exists_fin2_infeasible_dualRay_not_unbounded`,
  `Papers.arxiv_2602_23967.dualInfeasRayCandidate`,
  `Papers.arxiv_2602_23967.SatisfiesDualInfeasTermination`,
  `Papers.arxiv_2602_23967.exists_fin2_infeasibility_witnesses`.

## Source correspondence

Anchored to `text/infeasibility.tex` (`arXiv:2602.23967v1`, Section 5):

- Section 5.1 Primal Infeasibility, Eq. (16) (lines 5–29): `IsPrimalInfeasibilityRay`,
  `not_isTwoSidedQPFeasible_of_isPrimalInfeasibilityRay`,
  `exists_isPrimalInfeasibilityRay_iff_isEmpty_twoSidedQPFeasibleSet`, `primalInfeasRayCandidate`,
  `SatisfiesPrimalInfeasTermination`, `not_satisfiesPrimalInfeasTermination_zero`,
  `satisfiesPrimalInfeasTermination_zero_iff_isPrimalInfeasibilityRay`.
- Section 5.2 Dual Infeasibility, Eqs. (17a)–(17d), Theorem 5.1, and Eq. (18) (lines 32–94):
  `mem_recessionCone_extendedBox_iff`, `extendedBoxRecessionProj`,
  `IsDualInfeasibilityRay`, `isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay`,
  `exists_isDualInfeasibilityRay_of_isTwoSidedQPUnbounded`,
  `exists_fin2_infeasible_dualRay_not_unbounded`, `dualInfeasRayCandidate`,
  `SatisfiesDualInfeasTermination`, `exists_fin2_infeasibility_witnesses`.

## Formalization Notes

- In `text/infeasibility.tex:25-28` (Section 5.1, Eq. (16)), the `PRIMAL_INFEASIBLE` termination
  criterion requires in prose (line 25) that the dual ray yields a strictly positive improving
  objective direction `-p(-Aᵀ yTilde; lv, uv) - p(yTilde; lc, uc) > 0` in addition to the
  displayed residual bound (Eq. (16), line 27). `SatisfiesPrimalInfeasTermination` includes both
  conditions so `Δy = 0` is excluded (`not_satisfiesPrimalInfeasTermination_zero`) and
  `satisfiesPrimalInfeasTermination_zero_iff_isPrimalInfeasibilityRay` holds unconditionally.
- In `text/infeasibility.tex:45`, `Recc(Z)` prints $s \in \mathcal{S}$ as a typographical slip for
  $z_0 \in \mathcal{Z}$; the formalization reuses TauCeti's `Set.recessionCone ℝ`.
- In `text/infeasibility.tex:48-54` (Theorem 5.1), primal feasibility is omitted from the display
  statement (line 49) but invoked in the proof at line 53 (`Let x₀ be an arbitrary feasible point`)
  and is mathematically necessary for the `(←)` direction
  (`exists_fin2_infeasible_dualRay_not_unbounded`).
  `isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay` makes
  `(twoSidedQPFeasibleSet A lv uv lc uc).Nonempty` explicit, while
  `exists_isDualInfeasibilityRay_of_isTwoSidedQPUnbounded` establishes `(→)` without that
  hypothesis.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

private lemma isSymm_of_posSemidef_inf {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    Q.IsSymm := by
  rw [IsSymm]; simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian

private lemma inner_eq_dotProduct_ofLp_inf {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

private lemma sum_subtype_eq_sum_dite_inf {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : {a : α // P a} → ℝ) :
    (∑ x : {a : α // P a}, f x) = ∑ a : α, if h : P a then f ⟨a, h⟩ else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)]
  have h0 : (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ P a), if h : P a then f ⟨a, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by have hnp := (Finset.mem_filter.mp ha).2; simp [hnp]
  rw [h0, add_zero]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ by simp [x.2])

private abbrev InfRowIdx (m n : Type*) (lv uv : n → EReal) (lc uc : m → EReal) : Type _ :=
  {j : n // lv j ≠ ⊥} ⊕ {j : n // uv j ≠ ⊤} ⊕ {i : m // lc i ≠ ⊥} ⊕ {i : m // uc i ≠ ⊤}

private def infPolyMatrix {m n : Type*} [DecidableEq n] (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) :
    Matrix (InfRowIdx m n lv uv lc uc) n ℝ :=
  Matrix.of fun r k ↦ match r with
    | Sum.inl j => if k = j.1 then -1 else 0
    | Sum.inr (Sum.inl j) => if k = j.1 then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)) => -A i.1 k
    | Sum.inr (Sum.inr (Sum.inr i)) => A i.1 k

private noncomputable def infPolyRHS {m n : Type*} (lv uv : n → EReal) (lc uc : m → EReal) :
    InfRowIdx m n lv uv lc uc → ℝ
  | Sum.inl j => -(lv j.1).toReal
  | Sum.inr (Sum.inl j) => (uv j.1).toReal
  | Sum.inr (Sum.inr (Sum.inl i)) => -(lc i.1).toReal
  | Sum.inr (Sum.inr (Sum.inr i)) => (uc i.1).toReal

private lemma mulVec_infPolyMatrix_le_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc) (p : n → ℝ) :
    infPolyMatrix A lv uv lc uc *ᵥ p ≤ infPolyRHS lv uv lc uc ↔
      WithLp.toLp 2 p ∈ twoSidedQPFeasibleSet A lv uv lc uc := by
  rw [BoxProjection.isExtendedBox_iff] at hVar hCon
  rw [mem_twoSidedQPFeasibleSet_iff, isTwoSidedQPFeasible_iff,
    BoxProjection.mem_extendedBox_iff, BoxProjection.mem_extendedBox_iff]
  have hRowLv (j : {j : n // lv j ≠ ⊥}) :
      (infPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inl j) = -p j.1 := by
    simp [infPolyMatrix, mulVec, dotProduct]
  have hRowUv (j : {j : n // uv j ≠ ⊤}) :
      (infPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inl j)) = p j.1 := by
    simp [infPolyMatrix, mulVec, dotProduct]
  have hRowLc (i : {i : m // lc i ≠ ⊥}) :
      (infPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inr (Sum.inl i))) = -(A *ᵥ p) i.1 := by
    simp [infPolyMatrix, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hRowUc (i : {i : m // uc i ≠ ⊤}) :
      (infPolyMatrix A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inr (Sum.inr i))) = (A *ᵥ p) i.1 := by
    simp [infPolyMatrix, mulVec, dotProduct]
  constructor
  · intro hle; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [BoxProjection.mem_extendedScalarInterval_iff]; refine ⟨?_, ?_⟩
      · by_cases hbot : lv j = ⊥
        · simp [hbot]
        have h1 := hle (Sum.inl ⟨j, hbot⟩); rw [hRowLv, infPolyRHS, neg_le_neg_iff] at h1
        exact (EReal.coe_toReal (hVar j).2.1 hbot) ▸ EReal.coe_le_coe_iff.mpr h1
      · by_cases htop : uv j = ⊤
        · simp [htop]
        have h1 := hle (Sum.inr (Sum.inl ⟨j, htop⟩)); rw [hRowUv, infPolyRHS] at h1
        exact (EReal.coe_toReal htop (hVar j).2.2) ▸ EReal.coe_le_coe_iff.mpr h1
    · rw [BoxProjection.mem_extendedScalarInterval_iff, eucMulVec_apply]; refine ⟨?_, ?_⟩
      · by_cases hbot : lc i = ⊥
        · simp [hbot]
        have h1 := hle (Sum.inr (Sum.inr (Sum.inl ⟨i, hbot⟩)))
        rw [hRowLc, infPolyRHS, neg_le_neg_iff] at h1
        exact (EReal.coe_toReal (hCon i).2.1 hbot) ▸ EReal.coe_le_coe_iff.mpr h1
      · by_cases htop : uc i = ⊤
        · simp [htop]
        have h1 := hle (Sum.inr (Sum.inr (Sum.inr ⟨i, htop⟩))); rw [hRowUc, infPolyRHS] at h1
        exact (EReal.coe_toReal htop (hCon i).2.2) ▸ EReal.coe_le_coe_iff.mpr h1
  · rintro ⟨hvp, hcp⟩ (j | j | i | i)
    · rw [hRowLv, infPolyRHS, neg_le_neg_iff]
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (hVar j.1).2.1 j.2) ▸
        (BoxProjection.mem_extendedScalarInterval_iff.mp (hvp j.1)).1)
    · rw [hRowUv, infPolyRHS]
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal j.2 (hVar j.1).2.2) ▸
        (BoxProjection.mem_extendedScalarInterval_iff.mp (hvp j.1)).2)
    · rw [hRowLc, infPolyRHS, neg_le_neg_iff]
      have hi := (BoxProjection.mem_extendedScalarInterval_iff.mp (hcp i.1)).1
      rw [eucMulVec_apply] at hi
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (hCon i.1).2.1 i.2) ▸ hi)
    · rw [hRowUc, infPolyRHS]
      have hi := (BoxProjection.mem_extendedScalarInterval_iff.mp (hcp i.1)).2
      rw [eucMulVec_apply] at hi
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal i.2 (hCon i.1).2.2) ▸ hi)

private lemma scalarPenalty_le_sub_mul_inf {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    {wL wU : ℝ} (hwL : 0 ≤ wL) (hwU : 0 ≤ wU) (ha0 : a = ⊥ → wL = 0) (hb0 : b = ⊤ → wU = 0) :
    b.toReal * max (wU - wL) 0 - a.toReal * max (-(wU - wL)) 0 ≤
      b.toReal * wU - a.toReal * wL := by
  by_cases hbot : a = ⊥
  · rw [ha0 hbot, sub_zero, max_eq_left hwU, max_eq_right (neg_nonpos.mpr hwU), mul_zero]
  · by_cases htop : b = ⊤
    · rw [hb0 htop, zero_sub, neg_neg, max_eq_right (neg_nonpos.mpr hwL), max_eq_left hwL, mul_zero]
    · have habR : a.toReal ≤ b.toReal := EReal.coe_le_coe_iff.mp
        ((EReal.coe_toReal ha hbot).symm ▸ (EReal.coe_toReal htop hb).symm ▸ hab)
      rcases le_total wL wU with hle | hle
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr hle))]
        nlinarith
      · rw [max_eq_right (sub_nonpos.mpr hle),
          show -(wU - wL) = wL - wU by ring, max_eq_left (sub_nonneg.mpr hle)]; nlinarith

/-! ### 1. Primal Infeasibility Farkas Ray and Termination Criterion -/

section PrimalInfeasibility
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Farkas dual ray certificate of primal infeasibility (`arXiv:2602.23967v1`, Section 5.1):
`y ∈ 𝒴`, `Aᵀ y ∈ ℛ`, and `-p(-Aᵀ y; lv, uv) - p(y; lc, uc) > 0`. -/
def IsPrimalInfeasibilityRay (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (y : EuclideanSpace ℝ m) : Prop :=
  y ∈ dualBoundCone lc uc ∧ eucMulVec Aᵀ y ∈ reducedCostCone lv uv ∧
    0 < -boxPenalty (-eucMulVec Aᵀ y) lv uv - boxPenalty y lc uc
/-- Definitional unfolding of `IsPrimalInfeasibilityRay`. -/
theorem isPrimalInfeasibilityRay_def (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (y : EuclideanSpace ℝ m) :
    IsPrimalInfeasibilityRay A lv uv lc uc y =
      (y ∈ dualBoundCone lc uc ∧ eucMulVec Aᵀ y ∈ reducedCostCone lv uv ∧
        0 < -boxPenalty (-eucMulVec Aᵀ y) lv uv - boxPenalty y lc uc) := by rfl

/-- Soundness of a primal infeasibility ray: if `IsPrimalInfeasibilityRay A lv uv lc uc y` holds,
then no primal point can satisfy `IsTwoSidedQPFeasible A lv uv lc uc x`. -/
theorem not_isTwoSidedQPFeasible_of_isPrimalInfeasibilityRay {A : Matrix m n ℝ}
    {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc)
    {y : EuclideanSpace ℝ m} (hRay : IsPrimalInfeasibilityRay A lv uv lc uc y)
    (x : EuclideanSpace ℝ n) : ¬ IsTwoSidedQPFeasible A lv uv lc uc x := by
  intro hx
  have h1 := inner_le_boxPenalty hVar
    (mem_reducedCostCone_iff_neg_mem_dualBoundCone.mp hRay.2.1) hx.mem_varBox
  have h2 := inner_le_boxPenalty hCon hRay.1 hx.mulVec_mem_conBox
  have hadj : ⟪-eucMulVec Aᵀ y, x⟫_ℝ + ⟪y, eucMulVec A x⟫_ℝ = 0 := by
    rw [inner_neg_left, inner_eucMulVec_right]; ring
  linarith [hRay.2.2]

/-- **Farkas Theorem of Alternatives for Two-Sided QP Feasibility**: under `IsExtendedBox lv uv`
and `IsExtendedBox lc uc`, the primal feasible set is empty if and only if there exists a primal
infeasibility ray `y`. -/
theorem exists_isPrimalInfeasibilityRay_iff_isEmpty_twoSidedQPFeasibleSet
    (A : Matrix m n ℝ) {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc) :
    twoSidedQPFeasibleSet A lv uv lc uc = ∅ ↔
      ∃ y : EuclideanSpace ℝ m, IsPrimalInfeasibilityRay A lv uv lc uc y := by
  classical
  refine ⟨fun hempty ↦ ?_, fun ⟨y, hRay⟩ ↦ Set.eq_empty_of_forall_notMem fun x hx ↦
    not_isTwoSidedQPFeasible_of_isPrimalInfeasibilityRay hVar hCon hRay x
      (mem_twoSidedQPFeasibleSet_iff.mp hx)⟩
  set M := infPolyMatrix A lv uv lc uc; set rhs := infPolyRHS lv uv lc uc
  have hno : ¬ ∃ p : n → ℝ, M *ᵥ p ≤ rhs := fun ⟨p, hp⟩ ↦ by
    have hmem : WithLp.toLp 2 p ∈ twoSidedQPFeasibleSet A lv uv lc uc :=
      (mulVec_infPolyMatrix_le_iff A hVar hCon p).mp hp
    rw [hempty] at hmem; exact Set.notMem_empty _ hmem
  obtain ⟨w, hw, hMw, hwrhs⟩ := not_not.mp (mt (M.exists_mulVec_le_iff_not_exists_dual rhs).mpr hno)
  let wLv : n → ℝ := fun j ↦ if h : lv j ≠ ⊥ then w (Sum.inl ⟨j, h⟩) else 0
  let wUv : n → ℝ := fun j ↦ if h : uv j ≠ ⊤ then w (Sum.inr (Sum.inl ⟨j, h⟩)) else 0
  let wLc : m → ℝ := fun i ↦ if h : lc i ≠ ⊥ then w (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩))) else 0
  let wUc : m → ℝ := fun i ↦ if h : uc i ≠ ⊤ then w (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩))) else 0
  have hwLv_nn (j : n) : 0 ≤ wLv j := by
    dsimp [wLv]; split_ifs with h
    · exact le_rfl
    · exact hw (Sum.inl ⟨j, h⟩)
  have hwUv_nn (j : n) : 0 ≤ wUv j := by
    dsimp [wUv]; split_ifs with h
    · exact le_rfl
    · exact hw (Sum.inr (Sum.inl ⟨j, h⟩))
  have hwLc_nn (i : m) : 0 ≤ wLc i := by
    dsimp [wLc]; split_ifs with h
    · exact le_rfl
    · exact hw (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩)))
  have hwUc_nn (i : m) : 0 ≤ wUc i := by
    dsimp [wUc]; split_ifs with h
    · exact le_rfl
    · exact hw (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩)))
  let y : EuclideanSpace ℝ m := WithLp.toLp 2 (wUc - wLc)
  have hyCone : y ∈ dualBoundCone lc uc :=
    mem_dualBoundCone_iff.mpr fun i ↦ mem_scalarDualBoundCone_iff.mpr
      ⟨fun ht ↦ by have hu0 : wUc i = 0 := by simp [wUc, ht]
                   change wUc i - wLc i ≤ 0; linarith [hwLc_nn i, hu0],
       fun hb ↦ by have hl0 : wLc i = 0 := by simp [wLc, hb]
                   change 0 ≤ wUc i - wLc i; linarith [hwUc_nn i, hl0]⟩
  have hATy (j : n) : eucMulVec Aᵀ y j = wLv j - wUv j := by
    have hj := congrFun hMw j
    simp only [M, infPolyMatrix, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type,
      of_apply, Pi.zero_apply] at hj
    have hS1 : (∑ x : {j' : n // lv j' ≠ ⊥}, (if j = x.1 then (-1 : ℝ) else 0) * w (Sum.inl x)) =
        -wLv j := by
      rw [sum_subtype_eq_sum_dite_inf, Finset.sum_eq_single j]
      · dsimp only [wLv]; by_cases h : lv j ≠ ⊥ <;> simp [h]
      · intro j' _ hne; by_cases h : lv j' ≠ ⊥ <;> simp [h, hne.symm]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    have hS2 : (∑ x : {j' : n // uv j' ≠ ⊤},
        (if j = x.1 then (1 : ℝ) else 0) * w (Sum.inr (Sum.inl x))) = wUv j := by
      rw [sum_subtype_eq_sum_dite_inf, Finset.sum_eq_single j]
      · dsimp only [wUv]; by_cases h : uv j ≠ ⊤ <;> simp [h]
      · intro j' _ hne; by_cases h : uv j' ≠ ⊤ <;> simp [h, hne.symm]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    have hS3 : (∑ x : {i : m // lc i ≠ ⊥}, -A x.1 j * w (Sum.inr (Sum.inr (Sum.inl x)))) =
        -(Aᵀ *ᵥ wLc) j := by
      rw [sum_subtype_eq_sum_dite_inf, show (∑ i : m, if h : lc i ≠ ⊥ then
          -A i j * w (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩))) else 0) = ∑ i : m, -(A i j * wLc i) from
        Finset.sum_congr rfl fun i _ ↦ by dsimp [wLc]; split_ifs <;> ring, Finset.sum_neg_distrib]
      rfl
    have hS4 : (∑ x : {i : m // uc i ≠ ⊤}, A x.1 j * w (Sum.inr (Sum.inr (Sum.inr x)))) =
        (Aᵀ *ᵥ wUc) j := by
      rw [sum_subtype_eq_sum_dite_inf]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [wUc]; split_ifs <;> ring
    have hAT : (Aᵀ *ᵥ y.ofLp) j = (Aᵀ *ᵥ wUc) j - (Aᵀ *ᵥ wLc) j := by
      change (Aᵀ *ᵥ (wUc - wLc)) j = _; rw [mulVec_sub]; rfl
    rw [hS1, hS2, hS3, hS4] at hj; rw [eucMulVec_apply, hAT]; linarith
  have hrCone : eucMulVec Aᵀ y ∈ reducedCostCone lv uv :=
    mem_reducedCostCone_iff.mpr fun j ↦ by
      rw [mem_scalarReducedCostCone_iff, hATy j]
      refine ⟨fun ht ↦ ?_, fun hb ↦ ?_⟩
      · have hu0 : wUv j = 0 := by simp [wUv, ht]
        linarith [hwLv_nn j, hu0]
      · have hl0 : wLv j = 0 := by simp [wLv, hb]
        linarith [hwUv_nn j, hl0]
  have hRhsEq : w ⬝ᵥ rhs = (∑ j : n, ((uv j).toReal * wUv j - (lv j).toReal * wLv j)) +
      (∑ i : m, ((uc i).toReal * wUc i - (lc i).toReal * wLc i)) := by
    simp only [rhs, infPolyRHS, dotProduct, Fintype.sum_sum_type, sum_subtype_eq_sum_dite_inf]
    have hR1 : (∑ j : n, if h : lv j ≠ ⊥ then w (Sum.inl ⟨j, h⟩) * -(lv j).toReal else 0) =
        ∑ j : n, -(lv j).toReal * wLv j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [wLv]; split_ifs <;> ring
    have hR2 : (∑ j : n, if h : uv j ≠ ⊤ then w (Sum.inr (Sum.inl ⟨j, h⟩)) * (uv j).toReal else 0) =
        ∑ j : n, (uv j).toReal * wUv j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [wUv]; split_ifs <;> ring
    have hR3 : (∑ i : m, if h : lc i ≠ ⊥ then
        w (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩))) * -(lc i).toReal else 0) =
        ∑ i : m, -(lc i).toReal * wLc i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [wLc]; split_ifs <;> ring
    have hR4 : (∑ i : m, if h : uc i ≠ ⊤ then
        w (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩))) * (uc i).toReal else 0) =
        ∑ i : m, (uc i).toReal * wUc i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [wUc]; split_ifs <;> ring
    rw [hR1, hR2, hR3, hR4, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hPenR : boxPenalty (-eucMulVec Aᵀ y) lv uv ≤
      ∑ j : n, ((uv j).toReal * wUv j - (lv j).toReal * wLv j) := by
    rw [boxPenalty_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (-eucMulVec Aᵀ y) j = wUv j - wLv j by rw [PiLp.neg_apply, hATy j]; ring]
    have hVj := BoxProjection.isExtendedBox_iff.mp hVar j
    exact scalarPenalty_le_sub_mul_inf hVj.1 hVj.2.1 hVj.2.2 (hwLv_nn j) (hwUv_nn j)
      (fun hb ↦ by simp [wLv, hb]) (fun ht ↦ by simp [wUv, ht])
  have hPenY : boxPenalty y lc uc ≤
      ∑ i : m, ((uc i).toReal * wUc i - (lc i).toReal * wLc i) := by
    rw [boxPenalty_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hCi := BoxProjection.isExtendedBox_iff.mp hCon i
    exact scalarPenalty_le_sub_mul_inf hCi.1 hCi.2.1 hCi.2.2 (hwLc_nn i) (hwUc_nn i)
      (fun hb ↦ by simp [wLc, hb]) (fun ht ↦ by simp [wUc, ht])
  exact ⟨y, hyCone, hrCone, by linarith⟩

/-- Candidate dual ray `\tilde{y} = proj_𝒴(Δy)` (`arXiv:2602.23967v1`, Section 5.1). -/
noncomputable def primalInfeasRayCandidate (lc uc : m → EReal) (Δy : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  dualBoundConeProj lc uc Δy
omit [Fintype m] in
/-- Definitional unfolding of `primalInfeasRayCandidate`. -/
theorem primalInfeasRayCandidate_def (lc uc : m → EReal) (Δy : EuclideanSpace ℝ m) :
    primalInfeasRayCandidate lc uc Δy = dualBoundConeProj lc uc Δy := by rfl

/-- `PRIMAL_INFEASIBLE` termination criterion (`arXiv:2602.23967v1`, Section 5.1, lines 25–28,
Eq. (16)): strict positivity of the dual ray objective
`-p(-Aᵀ \tilde{y}; lv, uv) - p(\tilde{y}; lc, uc) > 0` together with
`‖Aᵀ \tilde{y} - proj_ℛ(Aᵀ \tilde{y})‖_∞ ≤
  epsInf * [p(-Aᵀ \tilde{y}; lv, uv) + p(\tilde{y}; lc, uc)]⁻`. -/
def SatisfiesPrimalInfeasTermination (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (epsInf : ℝ) (Δy : EuclideanSpace ℝ m) : Prop :=
  let yTilde := primalInfeasRayCandidate lc uc Δy
  0 < -boxPenalty (-eucMulVec Aᵀ yTilde) lv uv - boxPenalty yTilde lc uc ∧
    eucLinfNorm (eucMulVec Aᵀ yTilde - reducedCostConeProj lv uv (eucMulVec Aᵀ yTilde)) ≤
      epsInf * max (-(boxPenalty (-eucMulVec Aᵀ yTilde) lv uv + boxPenalty yTilde lc uc)) 0
theorem satisfiesPrimalInfeasTermination_def (A : Matrix m n ℝ) (lv uv : n → EReal)
    (lc uc : m → EReal) (epsInf : ℝ) (Δy : EuclideanSpace ℝ m) :
    SatisfiesPrimalInfeasTermination A lv uv lc uc epsInf Δy =
      (let yTilde := primalInfeasRayCandidate lc uc Δy
       0 < -boxPenalty (-eucMulVec Aᵀ yTilde) lv uv - boxPenalty yTilde lc uc ∧
         eucLinfNorm (eucMulVec Aᵀ yTilde - reducedCostConeProj lv uv (eucMulVec Aᵀ yTilde)) ≤
           epsInf * max (-(boxPenalty (-eucMulVec Aᵀ yTilde) lv uv + boxPenalty yTilde lc uc)) 0) :=
  by rfl

/-- Non-degeneracy of `SatisfiesPrimalInfeasTermination`: `Δy = 0` never satisfies the
`PRIMAL_INFEASIBLE` termination criterion. -/
theorem not_satisfiesPrimalInfeasTermination_zero (A : Matrix m n ℝ) (lv uv : n → EReal)
    (lc uc : m → EReal) (epsInf : ℝ) :
    ¬ SatisfiesPrimalInfeasTermination A lv uv lc uc epsInf 0 := by
  rw [satisfiesPrimalInfeasTermination_def, primalInfeasRayCandidate_def, dualBoundConeProj_zero]
  simp

/-- At `epsInf = 0`, `SatisfiesPrimalInfeasTermination` is equivalent to
`IsPrimalInfeasibilityRay` at `primalInfeasRayCandidate lc uc Δy`. -/
theorem satisfiesPrimalInfeasTermination_zero_iff_isPrimalInfeasibilityRay
    (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) (Δy : EuclideanSpace ℝ m) :
    SatisfiesPrimalInfeasTermination A lv uv lc uc 0 Δy ↔
      IsPrimalInfeasibilityRay A lv uv lc uc (primalInfeasRayCandidate lc uc Δy) := by
  set yTilde := primalInfeasRayCandidate lc uc Δy
  have h0 :
      eucLinfNorm (eucMulVec Aᵀ yTilde - reducedCostConeProj lv uv (eucMulVec Aᵀ yTilde)) ≤ 0 ↔
        eucMulVec Aᵀ yTilde ∈ reducedCostCone lv uv := by
    rw [le_iff_lt_or_eq, or_iff_right (not_lt.mpr (eucLinfNorm_nonneg _)),
      eucLinfNorm_eq_zero_iff, sub_eq_zero, eq_comm, reducedCostConeProj_eq_self_iff]
  rw [satisfiesPrimalInfeasTermination_def]; dsimp only
  rw [zero_mul, h0, isPrimalInfeasibilityRay_def]
  exact ⟨fun ⟨hObj, hr⟩ ↦ ⟨dualBoundConeProj_mem lc uc Δy, hr, hObj⟩,
    fun ⟨_, hr, hObj⟩ ↦ ⟨hObj, hr⟩⟩

end PrimalInfeasibility

/-! ### 2. Recession Cones and Dual Infeasibility (Primal Unboundedness) -/

section DualInfeasibility

/-- Recession cone `{d | ∀ x ∈ S, ∀ t > 0, x + t • d ∈ S}` of a subset `S` of a real vector space,
defined via TauCeti's `Set.recessionCone ℝ S`. -/
def recessionCone {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Set E :=
  (Set.recessionCone ℝ S : Set E)
@[simp, grind =] theorem mem_recessionCone_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {d : E} : d ∈ recessionCone S ↔ ∀ x ∈ S, ∀ t : ℝ, 0 < t → x + t • d ∈ S := by
  refine ⟨fun hd x hx t ht ↦ Set.mem_recessionCone.mp hd x hx t ht.le, fun hd ↦ ?_⟩
  rw [recessionCone, SetLike.mem_coe, Set.mem_recessionCone]
  intro x hx t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simpa using hx
  · exact hd x hx t hpos
theorem recessionCone_def {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    recessionCone S = {d : E | ∀ x ∈ S, ∀ t : ℝ, 0 < t → x + t • d ∈ S} := by
  ext d; exact mem_recessionCone_iff

/-- Explicit coordinatewise characterization of
`Set.recessionCone ℝ (BoxProjection.extendedBox l u)` under `IsExtendedBox l u`:
`u i ≠ ⊤ → d i ≤ 0` and `l i ≠ ⊥ → 0 ≤ d i`. -/
theorem mem_recessionCone_extendedBox_iff {ι : Type*} {l u : ι → EReal}
    (h : BoxProjection.IsExtendedBox l u) (d : EuclideanSpace ℝ ι) :
    d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox l u) ↔
      ∀ i, (u i ≠ ⊤ → d i ≤ 0) ∧ (l i ≠ ⊥ → 0 ≤ d i) := by
  obtain ⟨x₀, hx₀⟩ := BoxProjection.nonempty_extendedBox_iff.mpr h
  rw [BoxProjection.isExtendedBox_iff] at h
  refine ⟨fun hd i ↦ ⟨fun hutop ↦ ?_, fun hlbot ↦ ?_⟩, fun hd ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    set uR := (u i).toReal; set x₀i := x₀ i
    set t := max 1 ((uR - x₀i + 1) / d i)
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmem := BoxProjection.mem_extendedScalarInterval_iff.mp
      (BoxProjection.mem_extendedBox_iff.mp (Set.mem_recessionCone.mp hd x₀ hx₀ t ht.le) i)
    have hle := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal hutop (h i).2.2).symm ▸ hmem.2)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle
    have htd : uR - x₀i + 1 ≤ t * d i := (div_le_iff₀ hgt).mp (le_max_right _ _)
    linarith
  · by_contra hlt; push Not at hlt
    have hpos : 0 < -d i := neg_pos.mpr hlt
    set lR := (l i).toReal; set x₀i := x₀ i
    set t := max 1 ((x₀i - lR + 1) / (-d i))
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmem := BoxProjection.mem_extendedScalarInterval_iff.mp
      (BoxProjection.mem_extendedBox_iff.mp (Set.mem_recessionCone.mp hd x₀ hx₀ t ht.le) i)
    have hle := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (h i).2.1 hlbot).symm ▸ hmem.1)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle
    have htd : x₀i - lR + 1 ≤ t * (-d i) := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith
  · rw [Set.mem_recessionCone]
    intro x hx t ht
    rw [BoxProjection.mem_extendedBox_iff] at hx ⊢; intro i
    have hxi := BoxProjection.mem_extendedScalarInterval_iff.mp (hx i)
    rw [BoxProjection.mem_extendedScalarInterval_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · cases hli : l i with
      | bot => exact bot_le
      | top => exact ((h i).2.1 hli).elim
      | coe r =>
        rw [hli] at hxi; have h1 := EReal.coe_le_coe_iff.mp hxi.1
        have hdi := (hd i).2 (by simp [hli])
        exact EReal.coe_le_coe_iff.mpr (by nlinarith)
    · cases hui : u i with
      | top => exact le_top
      | bot => exact ((h i).2.2 hui).elim
      | coe r =>
        rw [hui] at hxi; have h2 := EReal.coe_le_coe_iff.mp hxi.2
        have hdi := (hd i).1 (by simp [hui])
        exact EReal.coe_le_coe_iff.mpr (by nlinarith)

/-- Euclidean metric projection onto `Set.recessionCone ℝ (BoxProjection.extendedBox l u)`. -/
noncomputable def extendedBoxRecessionProj {ι : Type*} (l u : ι → EReal)
    (d : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ if l i = ⊥ then ⊥ else (0 : EReal))
    (fun i ↦ if u i = ⊤ then ⊤ else (0 : EReal)) d
theorem extendedBoxRecessionProj_def {ι : Type*} (l u : ι → EReal) (d : EuclideanSpace ℝ ι) :
    extendedBoxRecessionProj l u d = BoxProjection.extendedEuclideanBoxProj
      (fun i ↦ if l i = ⊥ then ⊥ else (0 : EReal))
      (fun i ↦ if u i = ⊤ then ⊤ else (0 : EReal)) d := by rfl
/-- Membership of `extendedBoxRecessionProj l u d` in
`Set.recessionCone ℝ (BoxProjection.extendedBox l u)`. -/
theorem extendedBoxRecessionProj_mem {ι : Type*} {l u : ι → EReal}
    (h : BoxProjection.IsExtendedBox l u) (d : EuclideanSpace ℝ ι) :
    extendedBoxRecessionProj l u d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox l u) := by
  have hBox : BoxProjection.IsExtendedBox (fun i ↦ if l i = ⊥ then ⊥ else (0 : EReal))
      (fun i ↦ if u i = ⊤ then ⊤ else (0 : EReal)) := by
    rw [BoxProjection.isExtendedBox_iff]; intro i
    by_cases hl : l i = ⊥ <;> by_cases hu : u i = ⊤ <;>
      simp [hl, hu, EReal.zero_ne_top, EReal.zero_ne_bot]
  have hmem := BoxProjection.extendedEuclideanBoxProj_mem hBox d
  rw [mem_recessionCone_extendedBox_iff h]; intro i
  have hi := BoxProjection.mem_extendedScalarInterval_iff.mp
    (BoxProjection.mem_extendedBox_iff.mp hmem i)
  refine ⟨fun hutop ↦ ?_, fun hlbot ↦ ?_⟩
  · simp only [hutop, ↓reduceIte] at hi
    exact EReal.coe_le_coe_iff.mp hi.2
  · simp only [hlbot, ↓reduceIte] at hi
    exact EReal.coe_le_coe_iff.mp hi.1
/-- Fixed-point characterization
`extendedBoxRecessionProj l u d = d ↔ d ∈ Set.recessionCone ℝ (...)`. -/
theorem extendedBoxRecessionProj_eq_self_iff {ι : Type*} {l u : ι → EReal}
    (h : BoxProjection.IsExtendedBox l u) {d : EuclideanSpace ℝ ι} :
    extendedBoxRecessionProj l u d = d ↔
      d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox l u) := by
  refine ⟨fun heq ↦ heq ▸ extendedBoxRecessionProj_mem h d, fun hd ↦ ?_⟩
  rw [mem_recessionCone_extendedBox_iff h] at hd
  rw [extendedBoxRecessionProj_def]; refine BoxProjection.extendedEuclideanBoxProj_eq_self ?_
  rw [BoxProjection.mem_extendedBox_iff]; intro i
  rw [BoxProjection.mem_extendedScalarInterval_iff]
  refine ⟨?_, ?_⟩
  · by_cases hl : l i = ⊥ <;> simp [hl, EReal.coe_nonneg, (hd i).2]
  · by_cases hu : u i = ⊤ <;> simp [hu, EReal.coe_nonpos, (hd i).1]

section DualInfeasibilityThm
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Dual infeasibility (primal unboundedness) ray certificate (`arXiv:2602.23967v1`, Section 5.2,
Eqs. (17a)–(17d)): `d ∈ Recc(𝒳)`, `A d ∈ Recc(𝒮)`, `⟪c, d⟫_ℝ < 0`, and `Q d = 0`. -/
def IsDualInfeasibilityRay (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (d : EuclideanSpace ℝ n) : Prop :=
  d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lv uv) ∧
    eucMulVec A d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lc uc) ∧
    ⟪c, d⟫_ℝ < 0 ∧ eucMulVec Q d = 0
omit [Fintype m] in
/-- Definitional unfolding of `IsDualInfeasibilityRay`. -/
theorem isDualInfeasibilityRay_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (d : EuclideanSpace ℝ n) :
    IsDualInfeasibilityRay Q c A lv uv lc uc d =
      (d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lv uv) ∧
        eucMulVec A d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lc uc) ∧
        ⟪c, d⟫_ℝ < 0 ∧ eucMulVec Q d = 0) := by rfl

private abbrev DualRayRowIdx (m n : Type*) (lv uv : n → EReal) (lc uc : m → EReal) : Type _ :=
  InfRowIdx m n lv uv lc uc ⊕ n ⊕ n

private def dualRayMatrix {m n : Type*} [DecidableEq n] (Q : Matrix n n ℝ) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) :
    Matrix (DualRayRowIdx m n lv uv lc uc) n ℝ :=
  Matrix.of fun r k ↦ match r with
    | Sum.inl r₀ => infPolyMatrix A lv uv lc uc r₀ k
    | Sum.inr (Sum.inl j) => Q j k
    | Sum.inr (Sum.inr j) => -Q j k

omit [Fintype m] in
private lemma mulVec_dualRayMatrix_le_zero_iff [DecidableEq n] {Q : Matrix n n ℝ}
    (A : Matrix m n ℝ) {lv uv : n → EReal} (hVar : BoxProjection.IsExtendedBox lv uv)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc) (p : n → ℝ) :
    dualRayMatrix Q A lv uv lc uc *ᵥ p ≤ 0 ↔
      WithLp.toLp 2 p ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lv uv) ∧
        eucMulVec A (WithLp.toLp 2 p) ∈
          Set.recessionCone ℝ (BoxProjection.extendedBox lc uc) ∧
        eucMulVec Q (WithLp.toLp 2 p) = 0 := by
  rw [mem_recessionCone_extendedBox_iff hVar, mem_recessionCone_extendedBox_iff hCon,
    ← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
  simp only [eucMulVec_apply, PiLp.zero_apply]
  have hRowLv (j : {j : n // lv j ≠ ⊥}) :
      (dualRayMatrix Q A lv uv lc uc *ᵥ p) (Sum.inl (Sum.inl j)) = -p j.1 := by
    simp [dualRayMatrix, infPolyMatrix, mulVec, dotProduct]
  have hRowUv (j : {j : n // uv j ≠ ⊤}) :
      (dualRayMatrix Q A lv uv lc uc *ᵥ p) (Sum.inl (Sum.inr (Sum.inl j))) = p j.1 := by
    simp [dualRayMatrix, infPolyMatrix, mulVec, dotProduct]
  have hRowLc (i : {i : m // lc i ≠ ⊥}) :
      (dualRayMatrix Q A lv uv lc uc *ᵥ p) (Sum.inl (Sum.inr (Sum.inr (Sum.inl i)))) =
        -(A *ᵥ p) i.1 := by
    simp [dualRayMatrix, infPolyMatrix, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hRowUc (i : {i : m // uc i ≠ ⊤}) :
      (dualRayMatrix Q A lv uv lc uc *ᵥ p) (Sum.inl (Sum.inr (Sum.inr (Sum.inr i)))) =
        (A *ᵥ p) i.1 := by
    simp [dualRayMatrix, infPolyMatrix, mulVec, dotProduct]
  have hRowQ1 (j : n) :
      (dualRayMatrix Q A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inl j)) = (Q *ᵥ p) j := by
    simp [dualRayMatrix, mulVec, dotProduct]
  have hRowQ2 (j : n) :
      (dualRayMatrix Q A lv uv lc uc *ᵥ p) (Sum.inr (Sum.inr j)) = -(Q *ᵥ p) j := by
    simp [dualRayMatrix, mulVec, dotProduct, Finset.sum_neg_distrib]
  constructor
  · intro hle
    refine ⟨fun j ↦ ⟨fun hutop ↦ ?_, fun hlbot ↦ ?_⟩, fun i ↦ ⟨fun hutop ↦ ?_, fun hlbot ↦ ?_⟩,
      fun j ↦ le_antisymm ?_ ?_⟩
    · have h1 := hle (Sum.inl (Sum.inr (Sum.inl ⟨j, hutop⟩))); rw [hRowUv, Pi.zero_apply] at h1
      exact h1
    · have h1 := hle (Sum.inl (Sum.inl ⟨j, hlbot⟩))
      rw [hRowLv, Pi.zero_apply, neg_nonpos] at h1; exact h1
    · have h1 := hle (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨i, hutop⟩))))
      rw [hRowUc, Pi.zero_apply] at h1; exact h1
    · have h1 := hle (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i, hlbot⟩))))
      rw [hRowLc, Pi.zero_apply, neg_nonpos] at h1; exact h1
    · have h1 := hle (Sum.inr (Sum.inl j)); rw [hRowQ1, Pi.zero_apply] at h1; exact h1
    · have h1 := hle (Sum.inr (Sum.inr j)); rw [hRowQ2, Pi.zero_apply, neg_nonpos] at h1; exact h1
  · rintro ⟨hdX, hdS, hdQ⟩ ((j | j | i | i) | j | j)
    · rw [hRowLv, Pi.zero_apply, neg_nonpos]; exact (hdX j.1).2 j.2
    · rw [hRowUv, Pi.zero_apply]; exact (hdX j.1).1 j.2
    · rw [hRowLc, Pi.zero_apply, neg_nonpos]; exact (hdS i.1).2 i.2
    · rw [hRowUc, Pi.zero_apply]; exact (hdS i.1).1 i.2
    · rw [hRowQ1, Pi.zero_apply]; exact (hdQ j).le
    · rw [hRowQ2, Pi.zero_apply, neg_nonpos]; exact (hdQ j).ge

omit [Fintype m] in
/-- **Theorem 5.1 (`arXiv:2602.23967v1`, Section 5.2, lines 48–88)**: for a feasible two-sided
convex QP with positive semidefinite Hessian `Q`, the primal objective is unbounded below
(`IsTwoSidedQPUnbounded`) if and only if there exists a dual infeasibility ray
`IsDualInfeasibilityRay Q c A lv uv lc uc d`. -/
theorem isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay [Finite m] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    {lv uv : n → EReal} {lc uc : m → EReal}
    (hFeas : (twoSidedQPFeasibleSet A lv uv lc uc).Nonempty) :
    IsTwoSidedQPUnbounded Q c A lv uv lc uc ↔
      ∃ d : EuclideanSpace ℝ n, IsDualInfeasibilityRay Q c A lv uv lc uc d := by
  classical
  let _ := Fintype.ofFinite m
  have hSymm := isSymm_of_posSemidef_inf hQ
  obtain ⟨x₀, hx₀⟩ := hFeas
  have hx₀' := mem_twoSidedQPFeasibleSet_iff.mp hx₀
  have hVar := BoxProjection.nonempty_extendedBox_iff.mp ⟨x₀, hx₀'.mem_varBox⟩
  have hCon := BoxProjection.nonempty_extendedBox_iff.mp ⟨eucMulVec A x₀, hx₀'.mulVec_mem_conBox⟩
  refine ⟨fun hunb ↦ ?_, fun ⟨d, hdX, hdS, hcd, hQd⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    set D := dualRayMatrix Q A lv uv lc uc
    have hhom : ∀ p : n → ℝ, D *ᵥ p ≤ 0 → (-c.ofLp) ⬝ᵥ p ≤ 0 := fun p hp ↦ by
      obtain ⟨hdX, hdS, hdQ⟩ := (mulVec_dualRayMatrix_le_zero_iff A hVar hCon p).mp hp
      have hge : ¬ ⟪c, WithLp.toLp 2 p⟫_ℝ < 0 := fun hlt ↦
        hno (WithLp.toLp 2 p) ⟨hdX, hdS, hlt, hdQ⟩
      rw [not_lt] at hge
      rw [neg_dotProduct, neg_nonpos]
      have hinner := inner_eq_dotProduct_ofLp_inf c (WithLp.toLp 2 p)
      change ⟪c, WithLp.toLp 2 p⟫_ℝ = c.ofLp ⬝ᵥ p at hinner
      linarith
    obtain ⟨w, hw, hDw⟩ := (D.farkas_homogeneous (-c.ofLp)).mpr hhom
    let wLv : n → ℝ := fun j ↦ if h : lv j ≠ ⊥ then w (Sum.inl (Sum.inl ⟨j, h⟩)) else 0
    let wUv : n → ℝ := fun j ↦ if h : uv j ≠ ⊤ then w (Sum.inl (Sum.inr (Sum.inl ⟨j, h⟩))) else 0
    let wLc : m → ℝ := fun i ↦ if h : lc i ≠ ⊥ then
      w (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩)))) else 0
    let wUc : m → ℝ := fun i ↦ if h : uc i ≠ ⊤ then
      w (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩)))) else 0
    let uVec : n → ℝ := fun j ↦ w (Sum.inr (Sum.inl j)) - w (Sum.inr (Sum.inr j))
    have hwLv_nn (j : n) : 0 ≤ wLv j := by
      dsimp [wLv]; split_ifs with h
      · exact le_rfl
      · exact hw (Sum.inl (Sum.inl ⟨j, h⟩))
    have hwUv_nn (j : n) : 0 ≤ wUv j := by
      dsimp [wUv]; split_ifs with h
      · exact le_rfl
      · exact hw (Sum.inl (Sum.inr (Sum.inl ⟨j, h⟩)))
    have hwLc_nn (i : m) : 0 ≤ wLc i := by
      dsimp [wLc]; split_ifs with h
      · exact le_rfl
      · exact hw (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩))))
    have hwUc_nn (i : m) : 0 ≤ wUc i := by
      dsimp [wUc]; split_ifs with h
      · exact le_rfl
      · exact hw (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩))))
    let xDual : EuclideanSpace ℝ n := WithLp.toLp 2 uVec
    let yDual : EuclideanSpace ℝ m := WithLp.toLp 2 (wUc - wLc)
    have hyCone : yDual ∈ dualBoundCone lc uc :=
      mem_dualBoundCone_iff.mpr fun i ↦ mem_scalarDualBoundCone_iff.mpr
        ⟨fun ht ↦ by have hu0 : wUc i = 0 := by simp [wUc, ht]
                     change wUc i - wLc i ≤ 0; linarith [hwLc_nn i, hu0],
         fun hb ↦ by have hl0 : wLc i = 0 := by simp [wLc, hb]
                     change 0 ≤ wUc i - wLc i; linarith [hwUc_nn i, hl0]⟩
    have hrEq (j : n) : qpReducedCost Q c A xDual yDual j = wLv j - wUv j := by
      have hj := congrFun hDw j
      simp only [D, dualRayMatrix, infPolyMatrix, mulVec, dotProduct, transpose_apply,
        Fintype.sum_sum_type, of_apply, Pi.neg_apply] at hj
      have hS1 : (∑ x : {j' : n // lv j' ≠ ⊥},
          (if j = x.1 then (-1 : ℝ) else 0) * w (Sum.inl (Sum.inl x))) = -wLv j := by
        rw [sum_subtype_eq_sum_dite_inf, Finset.sum_eq_single j]
        · dsimp only [wLv]; by_cases h : lv j ≠ ⊥ <;> simp [h]
        · intro j' _ hne; by_cases h : lv j' ≠ ⊥ <;> simp [h, hne.symm]
        · intro habs; exact (habs (Finset.mem_univ j)).elim
      have hS2 : (∑ x : {j' : n // uv j' ≠ ⊤},
          (if j = x.1 then (1 : ℝ) else 0) * w (Sum.inl (Sum.inr (Sum.inl x)))) = wUv j := by
        rw [sum_subtype_eq_sum_dite_inf, Finset.sum_eq_single j]
        · dsimp only [wUv]; by_cases h : uv j ≠ ⊤ <;> simp [h]
        · intro j' _ hne; by_cases h : uv j' ≠ ⊤ <;> simp [h, hne.symm]
        · intro habs; exact (habs (Finset.mem_univ j)).elim
      have hS3 : (∑ x : {i : m // lc i ≠ ⊥},
          -A x.1 j * w (Sum.inl (Sum.inr (Sum.inr (Sum.inl x))))) = -(Aᵀ *ᵥ wLc) j := by
        rw [sum_subtype_eq_sum_dite_inf, show (∑ i : m, if h : lc i ≠ ⊥ then
            -A i j * w (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i, h⟩)))) else 0) =
            ∑ i : m, -(A i j * wLc i) from
          Finset.sum_congr rfl fun i _ ↦ by dsimp [wLc]; split_ifs <;> ring,
          Finset.sum_neg_distrib]
        rfl
      have hS4 : (∑ x : {i : m // uc i ≠ ⊤},
          A x.1 j * w (Sum.inl (Sum.inr (Sum.inr (Sum.inr x))))) = (Aᵀ *ᵥ wUc) j := by
        rw [sum_subtype_eq_sum_dite_inf]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [wUc]; split_ifs <;> ring
      have hSQ : (∑ i : n, Q i j * w (Sum.inr (Sum.inl i))) +
          ∑ i : n, -Q i j * w (Sum.inr (Sum.inr i)) = (Q *ᵥ uVec) j := by
        simp only [uVec, mulVec, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hQij : Q i j = Q j i := congrFun (congrFun hSymm.eq j) i
        rw [hQij]; ring
      have hAT : (Aᵀ *ᵥ yDual.ofLp) j = (Aᵀ *ᵥ wUc) j - (Aᵀ *ᵥ wLc) j := by
        change (Aᵀ *ᵥ (wUc - wLc)) j = _; rw [mulVec_sub]; rfl
      rw [hS1, hS2, hS3, hS4, add_assoc, hSQ] at hj
      rw [qpReducedCost_apply, hAT]; change (Q *ᵥ uVec) j + c j + _ = _; linarith
    have hrCone : qpReducedCost Q c A xDual yDual ∈ reducedCostCone lv uv :=
      mem_reducedCostCone_iff.mpr fun j ↦ by
        rw [mem_scalarReducedCostCone_iff, hrEq j]
        refine ⟨fun ht ↦ ?_, fun hb ↦ ?_⟩
        · have hu0 : wUv j = 0 := by simp [wUv, ht]
          linarith [hwLv_nn j, hu0]
        · have hl0 : wLv j = 0 := by simp [wLv, hb]
          linarith [hwUv_nn j, hl0]
    have hDualFeas : IsWolfeDualFeasible Q c A lv uv lc uc xDual yDual
        (qpReducedCost Q c A xDual yDual) := isWolfeDualFeasible_iff.mpr ⟨rfl, hyCone, hrCone⟩
    have hBdd : BddBelow (twoSidedQPObj Q c '' twoSidedQPFeasibleSet A lv uv lc uc) :=
      ⟨wolfeDualObj Q lv uv lc uc xDual yDual (qpReducedCost Q c A xDual yDual), by
        rintro _ ⟨x, hx, rfl⟩
        exact wolfeDualObj_le_twoSidedQPObj hQ c A hVar hCon
          (mem_twoSidedQPFeasibleSet_iff.mp hx) hDualFeas⟩
    exact ((isTwoSidedQPUnbounded_iff_nonempty_and_not_bddBelow Q c A lv uv lc uc).mp hunb).2 hBdd
  · refine isTwoSidedQPUnbounded_iff.mpr ⟨fun k ↦ x₀ + (k : ℝ) • d,
      fun k ↦ isTwoSidedQPFeasible_iff.mpr ?_, ?_⟩
    · refine ⟨Set.mem_recessionCone.mp hdX x₀ hx₀'.mem_varBox _ (Nat.cast_nonneg k), ?_⟩
      rw [eucMulVec_add, eucMulVec_smul]
      exact Set.mem_recessionCone.mp hdS (eucMulVec A x₀) hx₀'.mulVec_mem_conBox _
        (Nat.cast_nonneg k)
    · have hobj (k : ℕ) : twoSidedQPObj Q c (x₀ + (k : ℝ) • d) =
          twoSidedQPObj Q c x₀ + (k : ℝ) * ⟪c, d⟫_ℝ := by
        rw [twoSidedQPObj_add_of_isSymm hSymm, eucMulVec_smul, hQd, smul_zero, inner_zero_right,
          mul_zero, add_zero, inner_add_left, inner_smul_right, inner_smul_right,
          ← inner_eucMulVec_symm hSymm x₀ d, hQd, inner_zero_right, mul_zero, zero_add]
      simp_rw [hobj]
      exact Filter.tendsto_atBot_add_const_left atTop (twoSidedQPObj Q c x₀)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg hcd)

omit [Fintype m] in
/-- Unguarded `(→)` direction of Theorem 5.1 (`text/infeasibility.tex:48-50`): primal unboundedness
automatically implies primal feasibility and hence yields a dual infeasibility ray without an
explicit `hFeas` hypothesis. -/
theorem exists_isDualInfeasibilityRay_of_isTwoSidedQPUnbounded [Finite m] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    {lv uv : n → EReal} {lc uc : m → EReal}
    (hunb : IsTwoSidedQPUnbounded Q c A lv uv lc uc) :
    ∃ d : EuclideanSpace ℝ n, IsDualInfeasibilityRay Q c A lv uv lc uc d :=
  (isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay hQ c A
    ((isTwoSidedQPUnbounded_iff_nonempty_and_not_bddBelow Q c A lv uv lc uc).mp hunb).1).mp hunb

/-- Counterexample showing that the `hFeas` hypothesis in Theorem 5.1
(`text/infeasibility.tex:48-54`) is mathematically necessary for the `(←)` direction: on a
non-degenerate `Fin 2` primal-infeasible QP (`twoSidedQPFeasibleSet = ∅`) with `Q ≠ 0`,
`Q.PosSemidef`, `A ≠ 0`, and strict extended boxes, there exists a nonzero `IsDualInfeasibilityRay`
even though `IsTwoSidedQPUnbounded` fails. -/
theorem exists_fin2_infeasible_dualRay_not_unbounded :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
      (lv uv lc uc : Fin 2 → EReal) (d : EuclideanSpace ℝ (Fin 2)),
      Q ≠ 0 ∧ Q.PosSemidef ∧ A ≠ 0 ∧
        BoxProjection.IsStrictExtendedBox lv uv ∧ BoxProjection.IsStrictExtendedBox lc uc ∧
        twoSidedQPFeasibleSet A lv uv lc uc = ∅ ∧
        d ≠ 0 ∧ IsDualInfeasibilityRay Q c A lv uv lc uc d ∧
        ¬ IsTwoSidedQPUnbounded Q c A lv uv lc uc := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  let lv : Fin 2 → EReal := ![((0 : ℝ) : EReal), ((0 : ℝ) : EReal)]
  let uv : Fin 2 → EReal := ![((1 : ℝ) : EReal), ⊤]
  let lc : Fin 2 → EReal := ![((1 : ℝ) : EReal), ⊥]
  let uc : Fin 2 → EReal := ![⊤, ((0 : ℝ) : EReal)]
  let d : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hQ : Q.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun x ↦ ?_
    simp only [Fin.sum_univ_two, dotProduct, mulVec, Q, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; nlinarith [sq_nonneg (x 0)]
  have hStrictVar : BoxProjection.IsStrictExtendedBox lv uv := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · exact EReal.coe_lt_coe_iff.mpr zero_lt_one
    · exact EReal.coe_lt_top 0
  have hStrictCon : BoxProjection.IsStrictExtendedBox lc uc := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · exact EReal.coe_lt_top 1
    · exact EReal.bot_lt_coe 0
  have hEmpty : twoSidedQPFeasibleSet A lv uv lc uc = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro x hx
    have hAx := BoxProjection.mem_extendedBox_iff.mp
      (mem_twoSidedQPFeasibleSet_iff.mp hx).mulVec_mem_conBox
    have h0 := (BoxProjection.mem_extendedScalarInterval_iff.mp (hAx 0)).1
    have h1 := (BoxProjection.mem_extendedScalarInterval_iff.mp (hAx 1)).2
    simp only [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, lc, uc] at h0 h1
    have h0' : (1 : ℝ) ≤ x.ofLp 0 := by
      have h0e := EReal.coe_le_coe_iff.mp h0
      linarith
    have h1' : x.ofLp 0 ≤ 0 := by
      have h1e := EReal.coe_le_coe_iff.mp h1
      linarith
    linarith
  have hdX : d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lv uv) := by
    rw [mem_recessionCone_extendedBox_iff hStrictVar.isExtendedBox]
    intro i; fin_cases i <;> simp [lv, uv, d]
  have hAd : eucMulVec A d = 0 := by
    ext i; fin_cases i <;> simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, d]
  have hdS : eucMulVec A d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lc uc) := by
    rw [mem_recessionCone_extendedBox_iff hStrictCon.isExtendedBox, hAd]
    intro i; fin_cases i <;> simp [lc, uc]
  have hQd : eucMulVec Q d = 0 := by
    ext i; fin_cases i <;> simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, Q, d]
  have hcd : ⟪c, d⟫_ℝ < 0 := by simp [PiLp.inner_apply, Fin.sum_univ_two, c, d]
  have hNotUnb : ¬ IsTwoSidedQPUnbounded Q c A lv uv lc uc := by
    intro hunb
    obtain ⟨x₀, hx₀⟩ :=
      ((isTwoSidedQPUnbounded_iff_nonempty_and_not_bddBelow Q c A lv uv lc uc).mp hunb).1
    rw [hEmpty] at hx₀; exact Set.notMem_empty _ hx₀
  refine ⟨Q, A, c, lv, uv, lc, uc, d, ?_, hQ, ?_, hStrictVar, hStrictCon, hEmpty, ?_,
    ⟨hdX, hdS, hcd, hQd⟩, hNotUnb⟩
  · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [Q] at h00
  · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [A] at h00
  · intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [d] at h00

/-- Normalized candidate primal ray `\tilde{d} = Δx / ‖Δx‖_∞` (`arXiv:2602.23967v1`,
Section 5.2). -/
noncomputable def dualInfeasRayCandidate (dx : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (eucLinfNorm dx)⁻¹ • dx
theorem dualInfeasRayCandidate_def (dx : EuclideanSpace ℝ n) :
    dualInfeasRayCandidate dx = (eucLinfNorm dx)⁻¹ • dx := by rfl

/-- `DUAL_INFEASIBLE` termination criterion (`arXiv:2602.23967v1`, Section 5.2, Eq. (18)):
`⟪c, \tilde{d}⟫_ℝ < -epsTol` and
`max {‖\tilde{d} - proj_{Recc(𝒳)}(\tilde{d})‖_∞,
  ‖A \tilde{d} - proj_{Recc(𝒮)}(A \tilde{d})‖_∞, ‖Q \tilde{d}‖_∞ / γ} ≤ epsInf`. -/
def SatisfiesDualInfeasTermination (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (epsTol epsInf γ : ℝ)
    (dx : EuclideanSpace ℝ n) : Prop :=
  let dTilde := dualInfeasRayCandidate dx
  ⟪c, dTilde⟫_ℝ < -epsTol ∧
    max (eucLinfNorm (dTilde - extendedBoxRecessionProj lv uv dTilde))
      (max (eucLinfNorm (eucMulVec A dTilde - extendedBoxRecessionProj lc uc (eucMulVec A dTilde)))
        (eucLinfNorm (eucMulVec Q dTilde) / γ)) ≤ epsInf
theorem satisfiesDualInfeasTermination_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) (epsTol epsInf γ : ℝ)
    (dx : EuclideanSpace ℝ n) :
    SatisfiesDualInfeasTermination Q c A lv uv lc uc epsTol epsInf γ dx =
      (let dTilde := dualInfeasRayCandidate dx
       ⟪c, dTilde⟫_ℝ < -epsTol ∧
         max (eucLinfNorm (dTilde - extendedBoxRecessionProj lv uv dTilde))
           (max (eucLinfNorm
              (eucMulVec A dTilde - extendedBoxRecessionProj lc uc (eucMulVec A dTilde)))
             (eucLinfNorm (eucMulVec Q dTilde) / γ)) ≤ epsInf) := by rfl

end DualInfeasibilityThm
end DualInfeasibility

/-! ### 3. Concrete `Fin 2` Primal-Infeasible and Dual-Infeasible Witnesses -/

section WitnessFin2

/-- Non-degenerate `Fin 2` witnesses certifying both a primal-infeasible system with Farkas ray
`y = (1, -1)` (and zero-tolerance `PRIMAL_INFEASIBLE` termination) and a feasible, PSD,
primal-unbounded QP with dual-infeasibility ray `d = (0, 1)` (and zero-tolerance
`DUAL_INFEASIBLE` termination). -/
theorem exists_fin2_infeasibility_witnesses :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lv uv lc uc : Fin 2 → EReal)
        (y : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ BoxProjection.IsStrictExtendedBox lv uv ∧ BoxProjection.IsStrictExtendedBox lc uc ∧
        y ≠ 0 ∧ IsPrimalInfeasibilityRay A lv uv lc uc y ∧
        SatisfiesPrimalInfeasTermination A lv uv lc uc 0 y ∧
        twoSidedQPFeasibleSet A lv uv lc uc = ∅) ∧
    (∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
        (lv uv lc uc : Fin 2 → EReal) (d : EuclideanSpace ℝ (Fin 2)),
      Q ≠ 0 ∧ Q.PosSemidef ∧ A ≠ 0 ∧
        BoxProjection.IsStrictExtendedBox lv uv ∧ BoxProjection.IsStrictExtendedBox lc uc ∧
        (twoSidedQPFeasibleSet A lv uv lc uc).Nonempty ∧
        d ≠ 0 ∧ IsDualInfeasibilityRay Q c A lv uv lc uc d ∧
        SatisfiesDualInfeasTermination Q c A lv uv lc uc 0 0 1 d ∧
        IsTwoSidedQPUnbounded Q c A lv uv lc uc) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let lv : Fin 2 → EReal := ![⊥, ⊥]; let uv : Fin 2 → EReal := ![⊤, ⊤]
    let lc : Fin 2 → EReal := ![⊥, ((1 : ℝ) : EReal)]
    let uc : Fin 2 → EReal := ![((0 : ℝ) : EReal), ⊤]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    have hStrictVar : BoxProjection.IsStrictExtendedBox lv uv := by
      rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i <;>
        exact (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
    have hStrictCon : BoxProjection.IsStrictExtendedBox lc uc := by
      rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
      · exact EReal.bot_lt_coe 0
      · exact EReal.coe_lt_top 1
    have hyCone : y ∈ dualBoundCone lc uc := by
      rw [mem_dualBoundCone_iff]; intro i; fin_cases i
      · change (1 : ℝ) ∈ scalarDualBoundCone ⊥ ((0 : ℝ) : EReal)
        rw [scalarDualBoundCone_bot_coe]; exact mem_Ici.mpr zero_le_one
      · change (-1 : ℝ) ∈ scalarDualBoundCone ((1 : ℝ) : EReal) ⊤
        rw [scalarDualBoundCone_coe_top]; exact mem_Iic.mpr (by norm_num)
    have hATy : eucMulVec Aᵀ y = 0 := by
      ext j; fin_cases j <;>
        simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, y]
    have hRayObj : 0 < -boxPenalty (-eucMulVec Aᵀ y) lv uv - boxPenalty y lc uc := by
      rw [hATy, neg_zero, boxPenalty_zero, boxPenalty_def, Fin.sum_univ_two]
      change 0 < -0 - ((uc 0).toReal * max (1 : ℝ) 0 - (lc 0).toReal * max (-(1 : ℝ)) 0 +
        ((uc 1).toReal * max (-1 : ℝ) 0 - (lc 1).toReal * max (-(-1 : ℝ)) 0))
      rw [show (uc 0).toReal = 0 from EReal.toReal_coe 0,
        show (lc 1).toReal = 1 from EReal.toReal_coe 1]; norm_num
    have hRay : IsPrimalInfeasibilityRay A lv uv lc uc y :=
      ⟨hyCone, hATy ▸ zero_mem_reducedCostCone lv uv, hRayObj⟩
    have hCand : primalInfeasRayCandidate lc uc y = y := dualBoundConeProj_eq_self hyCone
    have hTerm : SatisfiesPrimalInfeasTermination A lv uv lc uc 0 y :=
      (satisfiesPrimalInfeasTermination_zero_iff_isPrimalInfeasibilityRay A lv uv lc uc y).mpr
        (by rw [hCand]; exact hRay)
    refine ⟨A, lv, uv, lc, uc, y, ?_, hStrictVar, hStrictCon, ?_, hRay, hTerm,
      (exists_isPrimalInfeasibilityRay_iff_isEmpty_twoSidedQPFeasibleSet A
        hStrictVar.isExtendedBox hStrictCon.isExtendedBox).mpr ⟨y, hRay⟩⟩
    · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [A] at h00
    · intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [y] at h00
  · let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    let c : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let lv : Fin 2 → EReal := ![((0 : ℝ) : EReal), ((0 : ℝ) : EReal)]
    let uv : Fin 2 → EReal := ![((1 : ℝ) : EReal), ⊤]
    let lc : Fin 2 → EReal := ![((0 : ℝ) : EReal), ⊥]
    let uc : Fin 2 → EReal := ![((1 : ℝ) : EReal), ((0 : ℝ) : EReal)]
    let d : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hQ : Q.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun x ↦ ?_
      simp only [Fin.sum_univ_two, dotProduct, mulVec, Q, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; nlinarith [sq_nonneg (x 0)]
    have hStrictVar : BoxProjection.IsStrictExtendedBox lv uv := by
      rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
      · exact EReal.coe_lt_coe_iff.mpr zero_lt_one
      · exact EReal.coe_lt_top 0
    have hStrictCon : BoxProjection.IsStrictExtendedBox lc uc := by
      rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
      · exact EReal.coe_lt_coe_iff.mpr zero_lt_one
      · exact EReal.bot_lt_coe 0
    have hVar := hStrictVar.isExtendedBox; have hCon := hStrictCon.isExtendedBox
    have hFeas0 : IsTwoSidedQPFeasible A lv uv lc uc 0 := by
      rw [isTwoSidedQPFeasible_iff, eucMulVec_zero, BoxProjection.mem_extendedBox_iff,
        BoxProjection.mem_extendedBox_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> rw [BoxProjection.mem_extendedScalarInterval_iff]
        · exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr zero_le_one⟩
        · exact ⟨le_rfl, le_top⟩
      · fin_cases i <;> rw [BoxProjection.mem_extendedScalarInterval_iff]
        · exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr zero_le_one⟩
        · exact ⟨bot_le, le_rfl⟩
    have hdX : d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lv uv) := by
      rw [mem_recessionCone_extendedBox_iff hVar]; intro i; fin_cases i <;> simp [lv, uv, d]
    have hAd : eucMulVec A d = !₂[0, -1] := by
      ext i; fin_cases i <;> simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, A, d]
    have hdS : eucMulVec A d ∈ Set.recessionCone ℝ (BoxProjection.extendedBox lc uc) := by
      rw [mem_recessionCone_extendedBox_iff hCon, hAd]; intro i; fin_cases i <;> simp [lc, uc]
    have hQd : eucMulVec Q d = 0 := by
      ext i; fin_cases i <;> simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, Q, d]
    have hcd : ⟪c, d⟫_ℝ < 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, c, d]
    have hRay : IsDualInfeasibilityRay Q c A lv uv lc uc d := ⟨hdX, hdS, hcd, hQd⟩
    have hNorm : eucLinfNorm d = 1 := by
      refine le_antisymm ((eucLinfNorm_le_iff zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [d]
      · simpa [d] using abs_apply_le_eucLinfNorm d 1
    have hCand : dualInfeasRayCandidate d = d := by
      rw [dualInfeasRayCandidate_def, hNorm, inv_one, one_smul]
    have hTerm : SatisfiesDualInfeasTermination Q c A lv uv lc uc 0 0 1 d := by
      rw [satisfiesDualInfeasTermination_def, hCand, neg_zero]
      refine ⟨hcd, ?_⟩
      rw [(extendedBoxRecessionProj_eq_self_iff hVar).mpr hdX,
        (extendedBoxRecessionProj_eq_self_iff hCon).mpr hdS, hQd,
        sub_self, sub_self, eucLinfNorm_zero, zero_div, max_self, max_self]
    refine ⟨Q, A, c, lv, uv, lc, uc, d, ?_, hQ, ?_, hStrictVar, hStrictCon,
      ⟨0, mem_twoSidedQPFeasibleSet_iff.mpr hFeas0⟩, ?_, hRay, hTerm,
      (isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay hQ c A
        ⟨0, mem_twoSidedQPFeasibleSet_iff.mpr hFeas0⟩).mpr ⟨d, hRay⟩⟩
    · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [Q] at h00
    · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [A] at h00
    · intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [d] at h00

end WitnessFin2

end Papers.arxiv_2602_23967
