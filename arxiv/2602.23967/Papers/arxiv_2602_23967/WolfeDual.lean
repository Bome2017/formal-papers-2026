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

public import Papers.arxiv_2602_23967.PrimalQP

/-!
# Restricted Wolfe Dual, Minimax Saddle Point, and Structured Quadratic Objective

Extended-real and real box support/penalty functionals, the restricted Wolfe dual formulation,
weak duality, minimax saddle-point equivalence, and the sparse-plus-low-rank structured Hessian
decomposition $Q = P + R^\top R$ from Section 2 of Hongpei Li, Yicheng Huang, Huikang Liu,
Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP*
(`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.boxPenaltyEReal`, `Papers.arxiv_2602_23967.boxPenalty`,
  `Papers.arxiv_2602_23967.boxPenaltyEReal_ne_top_iff`,
  `Papers.arxiv_2602_23967.boxPenaltyEReal_eq_coe_of_mem`,
  `Papers.arxiv_2602_23967.inner_le_boxPenalty`,
  `Papers.arxiv_2602_23967.convexOn_boxPenalty`,
  `Papers.arxiv_2602_23967.iSup_inner_eq_boxPenaltyEReal`,
  `Papers.arxiv_2602_23967.iSup_inner_sub_boxPenalty_eq`.
- `Papers.arxiv_2602_23967.qpReducedCost`, `Papers.arxiv_2602_23967.IsWolfeDualFeasible`,
  `Papers.arxiv_2602_23967.wolfeDualObj`, `Papers.arxiv_2602_23967.IsWolfeDualOpt`,
  `Papers.arxiv_2602_23967.twoSidedQPObj_sub_wolfeDualObj_eq`,
  `Papers.arxiv_2602_23967.wolfeDualObj_le_twoSidedQPObj`,
  `Papers.arxiv_2602_23967.twoSidedQPObj_sub_wolfeDualObj_diag`,
  `Papers.arxiv_2602_23967.qpSaddleLagrangian`, `Papers.arxiv_2602_23967.IsQPSaddlePoint`,
  `Papers.arxiv_2602_23967.iSup_qpSaddleLagrangian_eq`,
  `Papers.arxiv_2602_23967.iInf_iSup_qpSaddleLagrangian_eq`,
  `Papers.arxiv_2602_23967.isTwoSidedQPPrimalOpt_of_isQPSaddlePoint`,
  `Papers.arxiv_2602_23967.isQPSaddlePoint_of_wolfeDualObj_eq`.
- `Papers.arxiv_2602_23967.structuredHessian`,
  `Papers.arxiv_2602_23967.eucMulVec_structuredHessian`,
  `Papers.arxiv_2602_23967.inner_structuredHessian_self`,
  `Papers.arxiv_2602_23967.isSymm_structuredHessian`,
  `Papers.arxiv_2602_23967.posSemidef_structuredHessian`,
  `Papers.arxiv_2602_23967.exists_fin2_mixed_structured_qp`.

## Source correspondence

Anchored to `text/algo.tex` (`arXiv:2602.23967v1`, Section 2):

- Eq. (2) (lines 13–24): `boxPenaltyEReal`, `boxPenalty`,
  `iSup_inner_eq_boxPenaltyEReal`, `iSup_inner_sub_boxPenalty_eq`, `qpReducedCost`,
  `IsWolfeDualFeasible`, `wolfeDualObj`, `IsWolfeDualOpt`,
  `twoSidedQPObj_sub_wolfeDualObj_eq`, `wolfeDualObj_le_twoSidedQPObj`,
  `twoSidedQPObj_sub_wolfeDualObj_diag`.
- Eq. (3) (lines 43–49): `qpSaddleLagrangian`, `IsQPSaddlePoint`,
  `iSup_qpSaddleLagrangian_eq`, `iInf_iSup_qpSaddleLagrangian_eq`,
  `isTwoSidedQPPrimalOpt_of_isQPSaddlePoint`, `isQPSaddlePoint_of_wolfeDualObj_eq`.
- Section 2.2, Eq. (5) structured Hessian $Q = P + R^\top R$ (lines 108–116):
  `structuredHessian`, `eucMulVec_structuredHessian`, `inner_structuredHessian_self`,
  `isSymm_structuredHessian`, `posSemidef_structuredHessian`, `exists_fin2_mixed_structured_qp`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

private lemma isSymm_of_posSemidef_wd {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    Q.IsSymm := by
  rw [IsSymm]; simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian

/-! ### 1. Extended-Real and Real Box Penalty / Support Functionals -/

section BoxPenalty
variable {ι : Type*} [Fintype ι]

/-- Extended-real box support functional `∑ i, (u i * max (z i) 0 - l i * max (-z i) 0)`. -/
noncomputable def boxPenaltyEReal (z : EuclideanSpace ℝ ι) (l u : ι → EReal) : EReal :=
  ∑ i, (u i * ((max (z i) 0 : ℝ) : EReal) - l i * ((max (-z i) 0 : ℝ) : EReal))
theorem boxPenaltyEReal_def (z : EuclideanSpace ℝ ι) (l u : ι → EReal) : boxPenaltyEReal z l u =
    ∑ i, (u i * ((max (z i) 0 : ℝ) : EReal) - l i * ((max (-z i) 0 : ℝ) : EReal)) := by rfl
/-- Real restricted box penalty functional agreeing with `boxPenaltyEReal` on `dualBoundCone`. -/
noncomputable def boxPenalty (z : EuclideanSpace ℝ ι) (l u : ι → EReal) : ℝ :=
  ∑ i, ((u i).toReal * max (z i) 0 - (l i).toReal * max (-z i) 0)
theorem boxPenalty_def (z : EuclideanSpace ℝ ι) (l u : ι → EReal) : boxPenalty z l u =
    ∑ i, ((u i).toReal * max (z i) 0 - (l i).toReal * max (-z i) 0) := by rfl
@[simp] theorem boxPenalty_zero (l u : ι → EReal) :
    boxPenalty (0 : EuclideanSpace ℝ ι) l u = 0 := by simp [boxPenalty_def]
@[simp] theorem boxPenaltyEReal_zero (l u : ι → EReal) :
    boxPenaltyEReal (0 : EuclideanSpace ℝ ι) l u = 0 := by simp [boxPenaltyEReal_def]
/-- Specialization of `boxPenalty` when all lower and upper bounds are finite real numbers. -/
theorem boxPenalty_coe_coe (z : EuclideanSpace ℝ ι) (lFin uFin : ι → ℝ) :
    boxPenalty z (fun i ↦ (lFin i : EReal)) (fun i ↦ (uFin i : EReal)) =
      ∑ i, (uFin i * max (z i) 0 - lFin i * max (-z i) 0) := by simp [boxPenalty_def]
/-- Positive homogeneity of `boxPenalty` for `0 ≤ α`. -/
theorem boxPenalty_smul_of_nonneg (z : EuclideanSpace ℝ ι) (l u : ι → EReal) {α : ℝ} (hα : 0 ≤ α) :
    boxPenalty (α • z) l u = α * boxPenalty z l u := by
  rw [boxPenalty_def, boxPenalty_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : max (α * z i) 0 = α * max (z i) 0 := by simpa using (mul_max_of_nonneg (z i) 0 hα).symm
  have h2 : max (-(α * z i)) 0 = α * max (-z i) 0 := by
    rw [show -(α * z i) = α * (-z i) by ring]; simpa using (mul_max_of_nonneg (-z i) 0 hα).symm
  simp only [PiLp.smul_apply, smul_eq_mul, h1, h2]; ring
/-- Global continuity of `z ↦ boxPenalty z l u` on `EuclideanSpace ℝ ι`. -/
theorem continuous_boxPenalty (l u : ι → EReal) :
    Continuous (fun z : EuclideanSpace ℝ ι ↦ boxPenalty z l u) := by
  classical
  simp only [boxPenalty_def]
  suffices ∀ s : Finset ι, Continuous (fun z : EuclideanSpace ℝ ι ↦
      ∑ i ∈ s, ((u i).toReal * max (z i) 0 - (l i).toReal * max (-z i) 0)) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
    simp only [Finset.sum_insert his]; have hzi := PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i
    exact Continuous.add ((continuous_const.mul (hzi.max continuous_const)).sub
      (continuous_const.mul (hzi.neg.max continuous_const))) ih

private lemma scalarPenaltyEReal_ne_bot {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊥) (t : ℝ) :
    b * ((max t 0 : ℝ) : EReal) - a * ((max (-t) 0 : ℝ) : EReal) ≠ ⊥ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    rw [max_eq_right ht.le, max_eq_left hpos.le, EReal.coe_zero, mul_zero, zero_sub]
    cases a with
    | top => exact (ha rfl).elim
    | bot => rw [EReal.bot_mul_coe_of_pos hpos, EReal.neg_bot]; exact top_ne_bot
    | coe _ => rw [← EReal.coe_mul, ← EReal.coe_neg]; exact EReal.coe_ne_bot _
  · simp
  · rw [max_eq_left ht.le, max_eq_right (neg_nonpos.mpr ht.le), EReal.coe_zero, mul_zero, sub_zero]
    cases b with
    | bot => exact (hb rfl).elim
    | top => rw [EReal.top_mul_coe_of_pos ht]; exact top_ne_bot
    | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma scalarPenaltyEReal_eq_coe_of_mem {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    {t : ℝ} (ht : t ∈ scalarDualBoundCone a b) :
    b * ((max t 0 : ℝ) : EReal) - a * ((max (-t) 0 : ℝ) : EReal) =
      ((b.toReal * max t 0 - a.toReal * max (-t) 0 : ℝ) : EReal) := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [max_eq_right hlt.le, max_eq_left (neg_pos.mpr hlt).le, EReal.coe_zero, mul_zero, mul_zero,
      zero_sub, zero_sub,
      ← EReal.coe_toReal ha (fun hab ↦ not_le.mpr hlt ((mem_scalarDualBoundCone_iff.mp ht).2 hab))]
    norm_cast
  · simp
  · rw [max_eq_left hgt.le, max_eq_right (neg_nonpos.mpr hgt.le), EReal.coe_zero, mul_zero,
      mul_zero, sub_zero, sub_zero,
      ← EReal.coe_toReal (fun hbt ↦ not_le.mpr hgt ((mem_scalarDualBoundCone_iff.mp ht).1 hbt)) hb]
    norm_cast

private lemma scalarPenaltyEReal_eq_top_of_notMem {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    {t : ℝ} (ht : t ∉ scalarDualBoundCone a b) :
    b * ((max t 0 : ℝ) : EReal) - a * ((max (-t) 0 : ℝ) : EReal) = ⊤ := by
  rw [mem_scalarDualBoundCone_iff, not_and_or] at ht; push Not at ht
  rcases ht with ⟨rfl, hgt⟩ | ⟨rfl, hlt⟩
  · rw [max_eq_left hgt.le, max_eq_right (neg_nonpos.mpr hgt.le), EReal.coe_zero, mul_zero,
      sub_zero, EReal.top_mul_coe_of_pos hgt]
  · have hpos : 0 < -t := neg_pos.mpr hlt
    rw [max_eq_right hlt.le, max_eq_left hpos.le, EReal.coe_zero, mul_zero,
      EReal.bot_mul_coe_of_pos hpos, zero_sub, EReal.neg_bot]

private lemma finset_sum_ereal_ne_bot {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EReal.zero_ne_bot]
  | insert a s has ih =>
    rw [Finset.sum_insert has]; exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- Under `IsExtendedBox l u`, `boxPenaltyEReal z l u` never takes the value `⊥`. -/
theorem boxPenaltyEReal_ne_bot {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    (z : EuclideanSpace ℝ ι) : boxPenaltyEReal z l u ≠ ⊥ := by
  rw [BoxProjection.isExtendedBox_iff] at h
  exact finset_sum_ereal_ne_bot Finset.univ fun i _ ↦
    scalarPenaltyEReal_ne_bot (h i).2.1 (h i).2.2 (z i)
/-- Under `IsExtendedBox l u` and `z ∈ dualBoundCone l u`, `boxPenaltyEReal` equals `boxPenalty`. -/
theorem boxPenaltyEReal_eq_coe_of_mem {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ dualBoundCone l u) :
    boxPenaltyEReal z l u = (boxPenalty z l u : EReal) := by
  rw [BoxProjection.isExtendedBox_iff] at h
  rw [boxPenaltyEReal_def, boxPenalty_def,
    show ((∑ i : ι, ((u i).toReal * max (z i) 0 - (l i).toReal * max (-z i) 0) : ℝ) : EReal) =
      ∑ i : ι, (((u i).toReal * max (z i) 0 - (l i).toReal * max (-z i) 0 : ℝ) : EReal)
      from map_sum Real.toERealAddHom _ _]
  exact Finset.sum_congr rfl fun i _ ↦
    scalarPenaltyEReal_eq_coe_of_mem (h i).2.1 (h i).2.2 (mem_dualBoundCone_iff.mp hz i)
/-- Under `IsExtendedBox l u` and `z ∉ dualBoundCone l u`, `boxPenaltyEReal z l u = ⊤`. -/
theorem boxPenaltyEReal_eq_top_of_notMem {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    {z : EuclideanSpace ℝ ι} (hz : z ∉ dualBoundCone l u) : boxPenaltyEReal z l u = ⊤ := by
  classical
  rw [mem_dualBoundCone_iff] at hz; push Not at hz; obtain ⟨i₀, hi₀⟩ := hz
  rw [BoxProjection.isExtendedBox_iff] at h
  rw [boxPenaltyEReal_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    scalarPenaltyEReal_eq_top_of_notMem (h i₀).2.1 (h i₀).2.2 hi₀]
  exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ fun i _ ↦
    scalarPenaltyEReal_ne_bot (h i).2.1 (h i).2.2 (z i))
/-- Domain characterization `boxPenaltyEReal z l u ≠ ⊤ ↔ z ∈ dualBoundCone l u`. -/
theorem boxPenaltyEReal_ne_top_iff {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    {z : EuclideanSpace ℝ ι} : boxPenaltyEReal z l u ≠ ⊤ ↔ z ∈ dualBoundCone l u :=
  ⟨fun hne ↦ by by_contra hnot; exact hne (boxPenaltyEReal_eq_top_of_notMem h hnot),
    fun hz ↦ boxPenaltyEReal_eq_coe_of_mem h hz ▸ EReal.coe_ne_top _⟩

/-- Support-function Fenchel–Young bound `⟪z, s⟫_ℝ ≤ boxPenalty z l u`. -/
theorem inner_le_boxPenalty {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    {z s : EuclideanSpace ℝ ι} (hz : z ∈ dualBoundCone l u)
    (hs : s ∈ BoxProjection.extendedBox l u) : ⟪z, s⟫_ℝ ≤ boxPenalty z l u := by
  rw [BoxProjection.isExtendedBox_iff] at h; rw [BoxProjection.mem_extendedBox_iff] at hs
  rw [PiLp.inner_apply, boxPenalty_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have hsi := BoxProjection.mem_extendedScalarInterval_iff.mp (hs i)
  rcases lt_trichotomy (z i) 0 with hlt | hzero | hgt
  · have hlbot : l i ≠ ⊥ := fun hb ↦
      not_le.mpr hlt ((mem_scalarDualBoundCone_iff.mp (mem_dualBoundCone_iff.mp hz i)).2 hb)
    have hli := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (h i).2.1 hlbot) ▸ hsi.1)
    rw [max_eq_right hlt.le, max_eq_left (neg_pos.mpr hlt).le, mul_zero, zero_sub]; nlinarith
  · simp [hzero]
  · have hutop : u i ≠ ⊤ := fun ht ↦
      not_le.mpr hgt ((mem_scalarDualBoundCone_iff.mp (mem_dualBoundCone_iff.mp hz i)).1 ht)
    have hui := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal hutop (h i).2.2) ▸ hsi.2)
    rw [max_eq_left hgt.le, max_eq_right (neg_nonpos.mpr hgt.le), mul_zero, sub_zero]; nlinarith

/-- Attainment of `boxPenalty z l u` on `extendedBox l u` for `z ∈ dualBoundCone l u`. -/
theorem exists_mem_extendedBox_inner_eq_boxPenalty {l u : ι → EReal}
    (h : BoxProjection.IsExtendedBox l u) {z : EuclideanSpace ℝ ι} (hz : z ∈ dualBoundCone l u) :
    ∃ s₀ ∈ BoxProjection.extendedBox l u, ⟪z, s₀⟫_ℝ = boxPenalty z l u := by
  obtain ⟨sBase, hsBase⟩ := BoxProjection.nonempty_extendedBox_iff.mpr h
  rw [BoxProjection.isExtendedBox_iff] at h
  let s₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
    if 0 < z i then (u i).toReal else if z i < 0 then (l i).toReal else sBase i
  refine ⟨s₀, ?_, ?_⟩
  · rw [BoxProjection.mem_extendedBox_iff]; intro i
    rw [BoxProjection.mem_extendedScalarInterval_iff]; dsimp only [s₀]
    split_ifs with hgt hlt
    · rw [EReal.coe_toReal
        (fun ht ↦ not_le.mpr hgt
          ((mem_scalarDualBoundCone_iff.mp (mem_dualBoundCone_iff.mp hz i)).1 ht))
        (h i).2.2]
      exact ⟨(h i).1, le_rfl⟩
    · rw [EReal.coe_toReal (h i).2.1
        (fun hb ↦ not_le.mpr hlt
          ((mem_scalarDualBoundCone_iff.mp (mem_dualBoundCone_iff.mp hz i)).2 hb))]
      exact ⟨le_rfl, (h i).1⟩
    · exact BoxProjection.mem_extendedScalarInterval_iff.mp
        (BoxProjection.mem_extendedBox_iff.mp hsBase i)
  · rw [PiLp.inner_apply, boxPenalty_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [s₀]; split_ifs with hgt hlt
    · rw [max_eq_left hgt.le, max_eq_right (neg_nonpos.mpr hgt.le)]; ring
    · rw [max_eq_right hlt.le, max_eq_left (neg_pos.mpr hlt).le]; ring
    · simp [le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)]

/-- Subadditivity of `boxPenalty` on `dualBoundCone l u` under `IsExtendedBox l u`. -/
theorem boxPenalty_add_le {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    {z₁ z₂ : EuclideanSpace ℝ ι} (hz₁ : z₁ ∈ dualBoundCone l u) (hz₂ : z₂ ∈ dualBoundCone l u) :
    boxPenalty (z₁ + z₂) l u ≤ boxPenalty z₁ l u + boxPenalty z₂ l u := by
  obtain ⟨s₀, hs₀, heq⟩ :=
    exists_mem_extendedBox_inner_eq_boxPenalty h (add_mem_dualBoundCone hz₁ hz₂)
  rw [← heq, inner_add_left]
  exact add_le_add (inner_le_boxPenalty h hz₁ hs₀) (inner_le_boxPenalty h hz₂ hs₀)
/-- Convexity of `z ↦ boxPenalty z l u` on `dualBoundCone l u` under `IsExtendedBox l u`. -/
theorem convexOn_boxPenalty {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u) :
    ConvexOn ℝ (dualBoundCone l u) (fun z ↦ boxPenalty z l u) := by
  refine ⟨convex_dualBoundCone l u, fun z₁ hz₁ z₂ hz₂ a b ha hb _ ↦ ?_⟩
  calc boxPenalty (a • z₁ + b • z₂) l u
      ≤ boxPenalty (a • z₁) l u + boxPenalty (b • z₂) l u :=
        boxPenalty_add_le h (smul_mem_dualBoundCone ha hz₁) (smul_mem_dualBoundCone hb hz₂)
    _ = a • boxPenalty z₁ l u + b • boxPenalty z₂ l u := by
        rw [boxPenalty_smul_of_nonneg z₁ l u ha, boxPenalty_smul_of_nonneg z₂ l u hb,
          smul_eq_mul, smul_eq_mul]

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ x) : x = ⊤ := by
  cases x with
  | top => rfl
  | bot => exact (EReal.coe_ne_bot 0 (le_bot_iff.mp (h 0))).elim
  | coe r => linarith [EReal.coe_le_coe_iff.mp (h (r + 1))]
private lemma inner_single_one_right [DecidableEq ι] (z : EuclideanSpace ℝ ι) (i₀ : ι) :
    ⟪z, EuclideanSpace.single i₀ (1 : ℝ)⟫_ℝ = z i₀ := by simp [PiLp.inner_apply]

/-- Support-function identity `⨆ s ∈ extendedBox l u, (⟪z, s⟫_ℝ : EReal) = boxPenaltyEReal z l u`.
-/
theorem iSup_inner_eq_boxPenaltyEReal {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    (z : EuclideanSpace ℝ ι) :
    (⨆ s ∈ BoxProjection.extendedBox l u, (⟪z, s⟫_ℝ : EReal)) = boxPenaltyEReal z l u := by
  classical
  by_cases hz : z ∈ dualBoundCone l u
  · rw [boxPenaltyEReal_eq_coe_of_mem h hz]
    refine le_antisymm (iSup₂_le fun s hs ↦ EReal.coe_le_coe_iff.mpr (inner_le_boxPenalty h hz hs))
      ?_
    obtain ⟨s₀, hs₀, heq⟩ := exists_mem_extendedBox_inner_eq_boxPenalty h hz
    exact heq ▸ le_biSup (fun s ↦ (⟪z, s⟫_ℝ : EReal)) hs₀
  · rw [boxPenaltyEReal_eq_top_of_notMem h hz]; refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
    obtain ⟨sBase, hsBase⟩ := BoxProjection.nonempty_extendedBox_iff.mpr h
    rw [mem_dualBoundCone_iff] at hz; push Not at hz; obtain ⟨i₀, hi₀⟩ := hz
    rw [mem_scalarDualBoundCone_iff, not_and_or] at hi₀; push Not at hi₀
    have hstep : ∀ σ : ℝ, σ * z i₀ > 0 →
        (∀ δ : ℝ, 0 ≤ δ → sBase i₀ + δ * σ ∈ BoxProjection.extendedScalarInterval (l i₀) (u i₀)) →
        (M : EReal) ≤ ⨆ s ∈ BoxProjection.extendedBox l u, (⟪z, s⟫_ℝ : EReal) := by
      intro σ hσpos hcoord; set δ := max 0 ((M - ⟪z, sBase⟫_ℝ) / (σ * z i₀))
      let s' : EuclideanSpace ℝ ι := sBase + (δ * σ) • EuclideanSpace.single i₀ (1 : ℝ)
      have hs' : s' ∈ BoxProjection.extendedBox l u := by
        rw [BoxProjection.mem_extendedBox_iff]; intro j; by_cases hji : j = i₀
        · subst hji; simpa [s'] using hcoord δ (le_max_left _ _)
        · simpa [s', hji] using BoxProjection.mem_extendedBox_iff.mp hsBase j
      have hM : M ≤ ⟪z, s'⟫_ℝ := by
        have hval : ⟪z, s'⟫_ℝ = ⟪z, sBase⟫_ℝ + δ * (σ * z i₀) := by
          simp only [s', inner_add_right, inner_smul_right, inner_single_one_right]; ring
        linarith [(div_le_iff₀ hσpos).mp (le_max_right 0 ((M - ⟪z, sBase⟫_ℝ) / (σ * z i₀)))]
      exact (EReal.coe_le_coe_iff.mpr hM).trans (le_biSup (fun s ↦ (⟪z, s⟫_ℝ : EReal)) hs')
    have hj0 := BoxProjection.mem_extendedScalarInterval_iff.mp
      (BoxProjection.mem_extendedBox_iff.mp hsBase i₀)
    rcases hi₀ with ⟨hutop, hgt⟩ | ⟨hlbot, hlt⟩
    · refine hstep 1 (by linarith) fun δ hδ ↦ ?_
      rw [BoxProjection.mem_extendedScalarInterval_iff, hutop]
      exact ⟨hj0.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)), le_top⟩
    · refine hstep (-1) (by linarith) fun δ hδ ↦ ?_
      rw [BoxProjection.mem_extendedScalarInterval_iff, hlbot]
      exact ⟨bot_le, (EReal.coe_le_coe_iff.mpr (by linarith)).trans hj0.2⟩

/-- Indicator-conjugacy identity on `dualBoundCone l u`: `0` on `extendedBox l u` and `⊤` outside.
-/
theorem iSup_inner_sub_boxPenalty_eq {l u : ι → EReal} (h : BoxProjection.IsExtendedBox l u)
    (s : EuclideanSpace ℝ ι) :
    (⨆ y ∈ dualBoundCone l u, ((⟪y, s⟫_ℝ - boxPenalty y l u : ℝ) : EReal)) =
      by classical exact if s ∈ BoxProjection.extendedBox l u then 0 else ⊤ := by
  classical
  split_ifs with hs
  · refine le_antisymm
      (iSup₂_le fun y hy ↦ EReal.coe_nonpos.mpr (sub_nonpos.mpr (inner_le_boxPenalty h hy hs))) ?_
    have h0 : ((⟪(0 : EuclideanSpace ℝ ι), s⟫_ℝ -
        boxPenalty (0 : EuclideanSpace ℝ ι) l u : ℝ) : EReal) = 0 := by simp
    exact h0 ▸ le_biSup (fun y ↦ ((⟪y, s⟫_ℝ - boxPenalty y l u : ℝ) : EReal))
      (zero_mem_dualBoundCone l u)
  · refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
    rw [BoxProjection.isExtendedBox_iff] at h
    rw [BoxProjection.mem_extendedBox_iff] at hs; push Not at hs; obtain ⟨i₀, hi₀⟩ := hs
    rw [BoxProjection.mem_extendedScalarInterval_iff, not_and_or, not_le, not_le] at hi₀
    have hray : ∀ (σ gap : ℝ), 0 < gap → σ ∈ scalarDualBoundCone (l i₀) (u i₀) →
        σ * s i₀ - ((u i₀).toReal * max σ 0 - (l i₀).toReal * max (-σ) 0) = gap →
        (M : EReal) ≤ ⨆ y ∈ dualBoundCone l u, ((⟪y, s⟫_ℝ - boxPenalty y l u : ℝ) : EReal) := by
      intro σ gap hgap hσ hunit
      set t := max 1 (M / gap); have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let y1 : EuclideanSpace ℝ ι := σ • EuclideanSpace.single i₀ (1 : ℝ)
      have hy : t • y1 ∈ dualBoundCone l u :=
        smul_mem_dualBoundCone ht.le <| mem_dualBoundCone_iff.mpr fun j ↦ by
          by_cases hji : j = i₀
          · subst hji; simpa [y1] using hσ
          · simp [y1, hji]
      have hpen1 : boxPenalty y1 l u = (u i₀).toReal * max σ 0 - (l i₀).toReal * max (-σ) 0 := by
        rw [boxPenalty_def, Finset.sum_eq_single i₀]
        · simp [y1]
        · intro j _ hji; simp [y1, hji]
        · intro habs; exact (habs (Finset.mem_univ i₀)).elim
      have hin1 : ⟪y1, s⟫_ℝ = σ * s i₀ := by
        rw [show y1 = σ • EuclideanSpace.single i₀ (1 : ℝ) from rfl, inner_smul_left,
          real_inner_comm s (EuclideanSpace.single i₀ (1 : ℝ)), inner_single_one_right,
          conj_trivial]
      have hM : M ≤ ⟪t • y1, s⟫_ℝ - boxPenalty (t • y1) l u := by
        rw [inner_smul_left, boxPenalty_smul_of_nonneg y1 l u ht.le, conj_trivial, hpen1, hin1,
          ← mul_sub, hunit]
        linarith [(div_le_iff₀ hgap).mp (le_max_right 1 (M / gap))]
      exact (EReal.coe_le_coe_iff.mpr hM).trans
        (le_biSup (fun y ↦ ((⟪y, s⟫_ℝ - boxPenalty y l u : ℝ) : EReal)) hy)
    rcases hi₀ with hlow | hupp
    · have hlbot : l i₀ ≠ ⊥ := fun hb ↦ not_lt_bot (hb ▸ hlow)
      have hgap : 0 < (l i₀).toReal - s i₀ := sub_pos.mpr
        (EReal.coe_lt_coe_iff.mp ((EReal.coe_toReal (h i₀).2.1 hlbot).symm ▸ hlow))
      exact hray (-1) ((l i₀).toReal - s i₀) hgap
        (mem_scalarDualBoundCone_iff.mpr ⟨fun _ ↦ by norm_num, fun hb ↦ (hlbot hb).elim⟩)
        (by norm_num; ring)
    · have hutop : u i₀ ≠ ⊤ := fun ht ↦ not_top_lt (ht ▸ hupp)
      have hgap : 0 < s i₀ - (u i₀).toReal := sub_pos.mpr
        (EReal.coe_lt_coe_iff.mp ((EReal.coe_toReal hutop (h i₀).2.2).symm ▸ hupp))
      exact hray 1 (s i₀ - (u i₀).toReal) hgap
        (mem_scalarDualBoundCone_iff.mpr ⟨fun ht ↦ (hutop ht).elim, fun _ ↦ by norm_num⟩)
        (by norm_num)
end BoxPenalty

/-! ### 2. Restricted Wolfe Dual and Minimax Saddle-Point Formulation -/

section WolfeDualAndSaddle
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Reduced-cost vector `r = Q x + c + Aᵀ y` of the restricted Wolfe dual. -/
noncomputable def qpReducedCost (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  eucMulVec Q x + c + eucMulVec Aᵀ y
theorem qpReducedCost_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpReducedCost Q c A x y = eucMulVec Q x + c + eucMulVec Aᵀ y := by rfl
@[simp, grind =] theorem qpReducedCost_apply (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (j : n) :
    qpReducedCost Q c A x y j = (Q *ᵥ x.ofLp) j + c j + (Aᵀ *ᵥ y.ofLp) j := by
  simp [qpReducedCost_def]
@[simp] theorem qpReducedCost_zero_right (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : qpReducedCost Q c A x 0 = eucMulVec Q x + c := by
  simp [qpReducedCost_def]

/-- Feasibility for the restricted Wolfe dual: `r = Q x + c + Aᵀ y`, `y ∈ 𝒴`, and `r ∈ ℛ`. -/
def IsWolfeDualFeasible (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    (r : EuclideanSpace ℝ n) : Prop :=
  r = qpReducedCost Q c A x y ∧ y ∈ dualBoundCone lc uc ∧ r ∈ reducedCostCone lv uv
theorem isWolfeDualFeasible_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    (r : EuclideanSpace ℝ n) : IsWolfeDualFeasible Q c A lv uv lc uc x y r =
      (r = qpReducedCost Q c A x y ∧ y ∈ dualBoundCone lc uc ∧ r ∈ reducedCostCone lv uv) := by rfl
/-- Restricted Wolfe dual objective `-p(-r; lv, uv) - (1/2) ⟪x, Q x⟫ - p(y; lc, uc)`. -/
noncomputable def wolfeDualObj (Q : Matrix n n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) : ℝ :=
  -boxPenalty (-r) lv uv - (1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ - boxPenalty y lc uc
theorem wolfeDualObj_def (Q : Matrix n n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) :
    wolfeDualObj Q lv uv lc uc x y r =
      -boxPenalty (-r) lv uv - (1 / 2 : ℝ) * ⟪x, eucMulVec Q x⟫_ℝ - boxPenalty y lc uc := by rfl
@[simp] theorem wolfeDualObj_zero (Q : Matrix n n ℝ) (lv uv : n → EReal) (lc uc : m → EReal) :
    wolfeDualObj Q lv uv lc uc 0 0 0 = 0 := by simp [wolfeDualObj_def]
/-- Global optimality of `(x, y, r)` for the restricted Wolfe dual maximization problem. -/
def IsWolfeDualOpt (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    (r : EuclideanSpace ℝ n) : Prop :=
  IsWolfeDualFeasible Q c A lv uv lc uc x y r ∧
    ∀ x' y' r', IsWolfeDualFeasible Q c A lv uv lc uc x' y' r' →
      wolfeDualObj Q lv uv lc uc x' y' r' ≤ wolfeDualObj Q lv uv lc uc x y r
theorem isWolfeDualOpt_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    (r : EuclideanSpace ℝ n) : IsWolfeDualOpt Q c A lv uv lc uc x y r =
      (IsWolfeDualFeasible Q c A lv uv lc uc x y r ∧
        ∀ x' y' r', IsWolfeDualFeasible Q c A lv uv lc uc x' y' r' →
          wolfeDualObj Q lv uv lc uc x' y' r' ≤ wolfeDualObj Q lv uv lc uc x y r) := by rfl

section WolfeProjections
variable {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
  {lv uv : n → EReal} {lc uc : m → EReal}
  {x x' : EuclideanSpace ℝ n} {y y' : EuclideanSpace ℝ m} {r r' : EuclideanSpace ℝ n}

@[simp, grind =] theorem isWolfeDualFeasible_iff : IsWolfeDualFeasible Q c A lv uv lc uc x y r ↔
    r = qpReducedCost Q c A x y ∧ y ∈ dualBoundCone lc uc ∧ r ∈ reducedCostCone lv uv := Iff.rfl
/-- Reduced-cost equation extracted from `IsWolfeDualFeasible`. -/
theorem IsWolfeDualFeasible.reducedCost_eq (h : IsWolfeDualFeasible Q c A lv uv lc uc x y r) :
    r = qpReducedCost Q c A x y := h.1
/-- Dual-cone membership `y ∈ dualBoundCone lc uc` extracted from `IsWolfeDualFeasible`. -/
theorem IsWolfeDualFeasible.dual_mem_cone (h : IsWolfeDualFeasible Q c A lv uv lc uc x y r) :
    y ∈ dualBoundCone lc uc := h.2.1
/-- Reduced-cost cone membership `r ∈ reducedCostCone lv uv` from `IsWolfeDualFeasible`. -/
theorem IsWolfeDualFeasible.reducedCost_mem_cone (h : IsWolfeDualFeasible Q c A lv uv lc uc x y r) :
    r ∈ reducedCostCone lv uv := h.2.2
@[simp, grind =] theorem isWolfeDualOpt_iff : IsWolfeDualOpt Q c A lv uv lc uc x y r ↔
    IsWolfeDualFeasible Q c A lv uv lc uc x y r ∧
      ∀ x' y' r', IsWolfeDualFeasible Q c A lv uv lc uc x' y' r' →
        wolfeDualObj Q lv uv lc uc x' y' r' ≤ wolfeDualObj Q lv uv lc uc x y r := Iff.rfl
/-- Dual feasibility of a Wolfe dual optimal triple. -/
theorem IsWolfeDualOpt.feasible (h : IsWolfeDualOpt Q c A lv uv lc uc x y r) :
    IsWolfeDualFeasible Q c A lv uv lc uc x y r := h.1
/-- Objective maximality of a Wolfe dual optimal triple over all dual feasible triples. -/
theorem IsWolfeDualOpt.ge_of_feasible (h : IsWolfeDualOpt Q c A lv uv lc uc x y r)
    (h' : IsWolfeDualFeasible Q c A lv uv lc uc x' y' r') :
    wolfeDualObj Q lv uv lc uc x' y' r' ≤ wolfeDualObj Q lv uv lc uc x y r := h.2 x' y' r' h'
end WolfeProjections

/-- Exact primal–dual duality-gap decomposition for symmetric `Q` and `r = qpReducedCost`. -/
theorem twoSidedQPObj_sub_wolfeDualObj_eq {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) (lv uv : n → EReal) (lc uc : m → EReal)
    (xPri xDual : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) {r : EuclideanSpace ℝ n}
    (hr : r = qpReducedCost Q c A xDual y) :
    twoSidedQPObj Q c xPri - wolfeDualObj Q lv uv lc uc xDual y r =
      (1 / 2 : ℝ) * ⟪xPri - xDual, eucMulVec Q (xPri - xDual)⟫_ℝ +
        (boxPenalty (-r) lv uv - ⟪-r, xPri⟫_ℝ) +
        (boxPenalty y lc uc - ⟪y, eucMulVec A xPri⟫_ℝ) := by
  rw [twoSidedQPObj_def, wolfeDualObj_def, eucMulVec_sub, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_neg_left, inner_eucMulVec_right A y xPri]
  have hr_inner : ⟪r, xPri⟫_ℝ =
      ⟪xPri, eucMulVec Q xDual⟫_ℝ + ⟪c, xPri⟫_ℝ + ⟪eucMulVec Aᵀ y, xPri⟫_ℝ := by
    rw [hr, qpReducedCost_def, inner_add_left, inner_add_left,
      real_inner_comm (eucMulVec Q xDual) xPri]
  rw [hr_inner, inner_eucMulVec_symm hQ xDual xPri, real_inner_comm (eucMulVec Q xDual) xPri]; ring

/-- Weak duality between the restricted Wolfe dual and the primal two-sided convex QP. -/
theorem wolfeDualObj_le_twoSidedQPObj {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {xPri xDual : EuclideanSpace ℝ n}
    {y : EuclideanSpace ℝ m} {r : EuclideanSpace ℝ n}
    (hPri : IsTwoSidedQPFeasible A lv uv lc uc xPri)
    (hDual : IsWolfeDualFeasible Q c A lv uv lc uc xDual y r) :
    wolfeDualObj Q lv uv lc uc xDual y r ≤ twoSidedQPObj Q c xPri := by
  have hgap := twoSidedQPObj_sub_wolfeDualObj_eq (isSymm_of_posSemidef_wd hQ) c A lv uv lc uc
    xPri xDual y hDual.reducedCost_eq
  have h1 : 0 ≤ (1 / 2 : ℝ) * ⟪xPri - xDual, eucMulVec Q (xPri - xDual)⟫_ℝ :=
    mul_nonneg (by positivity) (inner_eucMulVec_self_nonneg hQ (xPri - xDual))
  linarith [inner_le_boxPenalty hVar
      (mem_reducedCostCone_iff_neg_mem_dualBoundCone.mp hDual.reducedCost_mem_cone) hPri.mem_varBox,
    inner_le_boxPenalty hCon hDual.dual_mem_cone hPri.mulVec_mem_conBox]

/-- Diagonal primal–dual gap formula when `xPri = xDual = x`. -/
theorem twoSidedQPObj_sub_wolfeDualObj_diag (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (lv uv : n → EReal) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m)
    (r : EuclideanSpace ℝ n) : twoSidedQPObj Q c x - wolfeDualObj Q lv uv lc uc x y r =
      ⟪x, eucMulVec Q x⟫_ℝ + ⟪c, x⟫_ℝ + boxPenalty (-r) lv uv + boxPenalty y lc uc := by
  rw [twoSidedQPObj_def, wolfeDualObj_def]; ring

/-- Zero duality gap implies simultaneous primal and Wolfe dual optimality. -/
theorem isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_eq {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {xPri xDual : EuclideanSpace ℝ n}
    {y : EuclideanSpace ℝ m} {r : EuclideanSpace ℝ n}
    (hPri : IsTwoSidedQPFeasible A lv uv lc uc xPri)
    (hDual : IsWolfeDualFeasible Q c A lv uv lc uc xDual y r)
    (hEq : twoSidedQPObj Q c xPri = wolfeDualObj Q lv uv lc uc xDual y r) :
    IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xPri ∧ IsWolfeDualOpt Q c A lv uv lc uc xDual y r :=
  ⟨isTwoSidedQPPrimalOpt_iff.mpr
      ⟨hPri, fun _ hx' ↦ hEq ▸ wolfeDualObj_le_twoSidedQPObj hQ c A hVar hCon hx' hDual⟩,
    ⟨hDual, fun _ _ _ h' ↦ hEq ▸ wolfeDualObj_le_twoSidedQPObj hQ c A hVar hCon hPri h'⟩⟩

/-- Saddle-point Lagrangian `twoSidedQPObj Q c x + ⟪y, eucMulVec A x⟫_ℝ - boxPenalty y lc uc`. -/
noncomputable def qpSaddleLagrangian (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) : ℝ :=
  twoSidedQPObj Q c x + ⟪y, eucMulVec A x⟫_ℝ - boxPenalty y lc uc
theorem qpSaddleLagrangian_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpSaddleLagrangian Q c A lc uc x y =
      twoSidedQPObj Q c x + ⟪y, eucMulVec A x⟫_ℝ - boxPenalty y lc uc := by rfl
@[simp] theorem qpSaddleLagrangian_zero_right (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) :
    qpSaddleLagrangian Q c A lc uc x 0 = twoSidedQPObj Q c x := by simp [qpSaddleLagrangian_def]

/-- Primal difference identity for `qpSaddleLagrangian` in `x` at fixed `y` when `Q` is symmetric.
-/
theorem qpSaddleLagrangian_sub_left_of_isSymm {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) (lc uc : m → EReal)
    (x x' : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    qpSaddleLagrangian Q c A lc uc x' y - qpSaddleLagrangian Q c A lc uc x y =
      ⟪qpReducedCost Q c A x y, x' - x⟫_ℝ + (1 / 2 : ℝ) * ⟪x' - x, eucMulVec Q (x' - x)⟫_ℝ := by
  have hobj := twoSidedQPObj_sub_eq_of_isSymm hQ c x x'
  have hAy : ⟪eucMulVec Aᵀ y, x' - x⟫_ℝ = ⟪eucMulVec Aᵀ y, x'⟫_ℝ - ⟪eucMulVec Aᵀ y, x⟫_ℝ :=
    inner_sub_right _ _ _
  rw [qpSaddleLagrangian_def, qpSaddleLagrangian_def, qpReducedCost_def, inner_add_left,
    inner_eucMulVec_right A y x', inner_eucMulVec_right A y x, hAy]; linarith
/-- Dual difference identity for `qpSaddleLagrangian` in `y` at fixed `x`. -/
theorem qpSaddleLagrangian_sub_right (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lc uc : m → EReal) (x : EuclideanSpace ℝ n) (y y' : EuclideanSpace ℝ m) :
    qpSaddleLagrangian Q c A lc uc x y' - qpSaddleLagrangian Q c A lc uc x y =
      (⟪y', eucMulVec A x⟫_ℝ - boxPenalty y' lc uc) -
        (⟪y, eucMulVec A x⟫_ℝ - boxPenalty y lc uc) := by
  rw [qpSaddleLagrangian_def, qpSaddleLagrangian_def]; ring

/-- Minimax saddle-point optimality of `(xStar, yStar) ∈ extendedBox lv uv × dualBoundCone lc uc`.
-/
def IsQPSaddlePoint (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (xStar : EuclideanSpace ℝ n)
    (yStar : EuclideanSpace ℝ m) : Prop :=
  xStar ∈ BoxProjection.extendedBox lv uv ∧ yStar ∈ dualBoundCone lc uc ∧
    (∀ y ∈ dualBoundCone lc uc,
      qpSaddleLagrangian Q c A lc uc xStar y ≤ qpSaddleLagrangian Q c A lc uc xStar yStar) ∧
    (∀ x ∈ BoxProjection.extendedBox lv uv,
      qpSaddleLagrangian Q c A lc uc xStar yStar ≤ qpSaddleLagrangian Q c A lc uc x yStar)
theorem isQPSaddlePoint_def (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    (lv uv : n → EReal) (lc uc : m → EReal) (xStar : EuclideanSpace ℝ n)
    (yStar : EuclideanSpace ℝ m) : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar =
      (xStar ∈ BoxProjection.extendedBox lv uv ∧ yStar ∈ dualBoundCone lc uc ∧
        (∀ y ∈ dualBoundCone lc uc,
          qpSaddleLagrangian Q c A lc uc xStar y ≤ qpSaddleLagrangian Q c A lc uc xStar yStar) ∧
        (∀ x ∈ BoxProjection.extendedBox lv uv,
          qpSaddleLagrangian Q c A lc uc xStar yStar ≤ qpSaddleLagrangian Q c A lc uc x yStar)) :=
  by rfl

section SaddleProjections
variable {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n} {A : Matrix m n ℝ}
  {lv uv : n → EReal} {lc uc : m → EReal}
  {xStar x : EuclideanSpace ℝ n} {yStar y : EuclideanSpace ℝ m}

@[simp, grind =] theorem isQPSaddlePoint_iff : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar ↔
    xStar ∈ BoxProjection.extendedBox lv uv ∧ yStar ∈ dualBoundCone lc uc ∧
      (∀ y ∈ dualBoundCone lc uc,
        qpSaddleLagrangian Q c A lc uc xStar y ≤ qpSaddleLagrangian Q c A lc uc xStar yStar) ∧
      (∀ x ∈ BoxProjection.extendedBox lv uv,
        qpSaddleLagrangian Q c A lc uc xStar yStar ≤ qpSaddleLagrangian Q c A lc uc x yStar) :=
  Iff.rfl
/-- Variable-box membership of the primal component of a QP saddle point. -/
theorem IsQPSaddlePoint.primal_mem (h : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar) :
    xStar ∈ BoxProjection.extendedBox lv uv := h.1
/-- Dual-cone membership of the dual component of a QP saddle point. -/
theorem IsQPSaddlePoint.dual_mem (h : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar) :
    yStar ∈ dualBoundCone lc uc := h.2.1
/-- Dual maximization inequality of a QP saddle point. -/
theorem IsQPSaddlePoint.le_dual_max (h : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar)
    (hy : y ∈ dualBoundCone lc uc) :
    qpSaddleLagrangian Q c A lc uc xStar y ≤ qpSaddleLagrangian Q c A lc uc xStar yStar :=
  h.2.2.1 y hy
/-- Primal minimization inequality of a QP saddle point. -/
theorem IsQPSaddlePoint.primal_min_le (h : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar)
    (hx : x ∈ BoxProjection.extendedBox lv uv) :
    qpSaddleLagrangian Q c A lc uc xStar yStar ≤ qpSaddleLagrangian Q c A lc uc x yStar :=
  h.2.2.2 x hx
end SaddleProjections

/-- Inner supremum of `qpSaddleLagrangian` over `y ∈ dualBoundCone lc uc`. -/
theorem iSup_qpSaddleLagrangian_eq (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ)
    {lc uc : m → EReal} (hCon : BoxProjection.IsExtendedBox lc uc) (x : EuclideanSpace ℝ n) :
    (⨆ y ∈ dualBoundCone lc uc, (qpSaddleLagrangian Q c A lc uc x y : EReal)) =
      by classical exact
        if eucMulVec A x ∈ BoxProjection.extendedBox lc uc then (twoSidedQPObj Q c x : EReal)
        else ⊤ := by
  classical
  split_ifs with hAx
  · refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · rw [qpSaddleLagrangian_def]; linarith [inner_le_boxPenalty hCon hy hAx]
    · rw [← qpSaddleLagrangian_zero_right Q c A lc uc x]
      exact le_biSup (fun y ↦ (qpSaddleLagrangian Q c A lc uc x y : EReal))
        (zero_mem_dualBoundCone lc uc)
  · refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
    have hsup := iSup_inner_sub_boxPenalty_eq hCon (eucMulVec A x)
    simp only [hAx, ↓reduceIte] at hsup
    have hlt : ((M - twoSidedQPObj Q c x : ℝ) : EReal) <
        ⨆ y ∈ dualBoundCone lc uc, ((⟪y, eucMulVec A x⟫_ℝ - boxPenalty y lc uc : ℝ) : EReal) := by
      rw [hsup]; exact EReal.coe_lt_top _
    obtain ⟨y, hy, hlt_y⟩ := lt_biSup_iff.mp hlt
    have hy_le : M ≤ qpSaddleLagrangian Q c A lc uc x y := by
      rw [qpSaddleLagrangian_def]; linarith [EReal.coe_lt_coe_iff.mp hlt_y]
    exact (EReal.coe_le_coe_iff.mpr hy_le).trans
      (le_biSup (fun y ↦ (qpSaddleLagrangian Q c A lc uc x y : EReal)) hy)

/-- Exact minimax optimal-value equivalence between the saddle-point problem and primal QP. -/
theorem iInf_iSup_qpSaddleLagrangian_eq (Q : Matrix n n ℝ) (c : EuclideanSpace ℝ n)
    (A : Matrix m n ℝ) (lv uv : n → EReal) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) :
    (⨅ x ∈ BoxProjection.extendedBox lv uv,
        ⨆ y ∈ dualBoundCone lc uc, (qpSaddleLagrangian Q c A lc uc x y : EReal)) =
      ⨅ x ∈ twoSidedQPFeasibleSet A lv uv lc uc, (twoSidedQPObj Q c x : EReal) := by
  classical
  refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · calc (⨅ x' ∈ BoxProjection.extendedBox lv uv,
            ⨆ y ∈ dualBoundCone lc uc, (qpSaddleLagrangian Q c A lc uc x' y : EReal))
        ≤ ⨆ y ∈ dualBoundCone lc uc, (qpSaddleLagrangian Q c A lc uc x y : EReal) :=
          biInf_le (fun x' ↦ ⨆ y ∈ dualBoundCone lc uc,
            (qpSaddleLagrangian Q c A lc uc x' y : EReal))
            (mem_twoSidedQPFeasibleSet_iff.mp hx).mem_varBox
      _ = (twoSidedQPObj Q c x : EReal) := by
          rw [iSup_qpSaddleLagrangian_eq Q c A hCon x]
          simp only [(mem_twoSidedQPFeasibleSet_iff.mp hx).mulVec_mem_conBox, ↓reduceIte]
  · rw [iSup_qpSaddleLagrangian_eq Q c A hCon x]; split_ifs with hAx
    · exact biInf_le (fun x' ↦ (twoSidedQPObj Q c x' : EReal))
        (mem_twoSidedQPFeasibleSet_iff.mpr (isTwoSidedQPFeasible_iff.mpr ⟨hx, hAx⟩))
    · exact le_top

/-- Any saddle point `(xStar, yStar)` yields a primal optimal `xStar` with equal objective value. -/
theorem isTwoSidedQPPrimalOpt_of_isQPSaddlePoint {Q : Matrix n n ℝ} {c : EuclideanSpace ℝ n}
    {A : Matrix m n ℝ} {lv uv : n → EReal} {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {xStar : EuclideanSpace ℝ n}
    {yStar : EuclideanSpace ℝ m} (hSP : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar) :
    IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xStar ∧
      qpSaddleLagrangian Q c A lc uc xStar yStar = twoSidedQPObj Q c xStar := by
  classical
  have hsup_le : (⨆ y ∈ dualBoundCone lc uc, (qpSaddleLagrangian Q c A lc uc xStar y : EReal)) ≤
      (qpSaddleLagrangian Q c A lc uc xStar yStar : EReal) :=
    iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (hSP.le_dual_max hy)
  have hAx : eucMulVec A xStar ∈ BoxProjection.extendedBox lc uc := by
    by_contra hnot; rw [iSup_qpSaddleLagrangian_eq Q c A hCon xStar] at hsup_le
    simp only [hnot, ↓reduceIte] at hsup_le; exact EReal.coe_ne_top _ (top_le_iff.mp hsup_le)
  have hval : qpSaddleLagrangian Q c A lc uc xStar yStar = twoSidedQPObj Q c xStar :=
    le_antisymm
      (by rw [qpSaddleLagrangian_def]; linarith [inner_le_boxPenalty hCon hSP.dual_mem hAx])
      (by simpa using hSP.le_dual_max (zero_mem_dualBoundCone lc uc))
  refine ⟨isTwoSidedQPPrimalOpt_iff.mpr ⟨isTwoSidedQPFeasible_iff.mpr ⟨hSP.primal_mem, hAx⟩,
    fun x' hx' ↦ ?_⟩, hval⟩
  have hmin := hSP.primal_min_le hx'.mem_varBox; rw [hval, qpSaddleLagrangian_def] at hmin
  linarith [inner_le_boxPenalty hCon hSP.dual_mem hx'.mulVec_mem_conBox]

/-- Zero duality gap at `(xStar, yStar, rStar)` certifies a minimax saddle point. -/
theorem isQPSaddlePoint_of_wolfeDualObj_eq {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal}
    (hVar : BoxProjection.IsExtendedBox lv uv) {lc uc : m → EReal}
    (hCon : BoxProjection.IsExtendedBox lc uc) {xStar : EuclideanSpace ℝ n}
    {yStar : EuclideanSpace ℝ m} {rStar : EuclideanSpace ℝ n}
    (hPri : IsTwoSidedQPFeasible A lv uv lc uc xStar)
    (hDual : IsWolfeDualFeasible Q c A lv uv lc uc xStar yStar rStar)
    (hEq : twoSidedQPObj Q c xStar = wolfeDualObj Q lv uv lc uc xStar yStar rStar) :
    IsQPSaddlePoint Q c A lv uv lc uc xStar yStar := by
  have hSymm := isSymm_of_posSemidef_wd hQ
  have hgap := twoSidedQPObj_sub_wolfeDualObj_eq hSymm c A lv uv lc uc xStar xStar yStar
    hDual.reducedCost_eq
  rw [sub_self, eucMulVec_zero, real_inner_self_eq_norm_sq, norm_zero, sq, mul_zero, mul_zero,
    zero_add, hEq, sub_self] at hgap
  have hnr := mem_reducedCostCone_iff_neg_mem_dualBoundCone.mp hDual.reducedCost_mem_cone
  have hr_comp : boxPenalty (-rStar) lv uv = ⟪-rStar, xStar⟫_ℝ := by
    linarith [inner_le_boxPenalty hVar hnr hPri.mem_varBox,
      inner_le_boxPenalty hCon hDual.dual_mem_cone hPri.mulVec_mem_conBox]
  have hy_comp : boxPenalty yStar lc uc = ⟪yStar, eucMulVec A xStar⟫_ℝ := by linarith
  refine ⟨hPri.mem_varBox, hDual.dual_mem_cone, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · linarith [qpSaddleLagrangian_sub_right Q c A lc uc xStar yStar y,
      inner_le_boxPenalty hCon hy hPri.mulVec_mem_conBox]
  · have hdiff := qpSaddleLagrangian_sub_left_of_isSymm hSymm c A lc uc xStar x yStar
    rw [← hDual.reducedCost_eq] at hdiff
    have hx_pen : ⟪-rStar, x⟫_ℝ ≤ ⟪-rStar, xStar⟫_ℝ := hr_comp ▸ inner_le_boxPenalty hVar hnr hx
    rw [inner_neg_left, inner_neg_left] at hx_pen
    linarith [inner_sub_right (𝕜 := ℝ) rStar x xStar,
      inner_eucMulVec_self_nonneg hQ (x - xStar)]
end WolfeDualAndSaddle

/-! ### 3. Structured Quadratic Objective -/

section StructuredHessian
/-- Structured quadratic Hessian `Q = P + Rᵀ * R` combining `P` and low-rank factor `R`. -/
def structuredHessian {k n : Type*} [Fintype k] (P : Matrix n n ℝ) (R : Matrix k n ℝ) :
    Matrix n n ℝ := P + Rᵀ * R
theorem structuredHessian_def {k n : Type*} [Fintype k] (P : Matrix n n ℝ) (R : Matrix k n ℝ) :
    structuredHessian P R = P + Rᵀ * R := by rfl
/-- Matrix-free action `eucMulVec (structuredHessian P R) x = eucMulVec P x + eucMulVec Rᵀ (R x)`.
-/
theorem eucMulVec_structuredHessian {k n : Type*} [Fintype k] [Fintype n] (P : Matrix n n ℝ)
    (R : Matrix k n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec (structuredHessian P R) x = eucMulVec P x + eucMulVec Rᵀ (eucMulVec R x) := by
  rw [structuredHessian_def, eucMulVec_add_left, eucMulVec_comp]
/-- Factored quadratic form `⟪x, (P + Rᵀ R) x⟫_ℝ = ⟪x, P x⟫_ℝ + ‖eucMulVec R x‖ ^ 2`. -/
theorem inner_structuredHessian_self {k n : Type*} [Fintype k] [Fintype n] (P : Matrix n n ℝ)
    (R : Matrix k n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, eucMulVec (structuredHessian P R) x⟫_ℝ = ⟪x, eucMulVec P x⟫_ℝ + ‖eucMulVec R x‖ ^ 2 := by
  rw [eucMulVec_structuredHessian, inner_add_right, inner_eucMulVec_right Rᵀ x (eucMulVec R x),
    transpose_transpose, real_inner_self_eq_norm_sq]
/-- Symmetry of `structuredHessian P R` whenever `P` is symmetric. -/
theorem isSymm_structuredHessian {k n : Type*} [Fintype k] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (R : Matrix k n ℝ) : (structuredHessian P R).IsSymm := by
  rw [IsSymm, structuredHessian_def, transpose_add, transpose_mul, transpose_transpose, hP.eq]
/-- Positive semidefiniteness of `structuredHessian P R` whenever `P` is positive semidefinite. -/
theorem posSemidef_structuredHessian {k n : Type*} [Fintype k] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (R : Matrix k n ℝ) : (structuredHessian P R).PosSemidef := by
  rw [structuredHessian_def]
  refine hP.add ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose], fun x ↦ ?_⟩
  have hsq : ∑ l : k, (x.sum fun i xi ↦ xi * R l i) ^ 2 =
      x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Rᵀ * R) i j * xj := by
    simp only [Finsupp.sum, star_trivial, Matrix.mul_apply, Matrix.transpose_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      ring
  exact hsq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
end StructuredHessian

/-! ### 4. Concrete `Fin 2` Mixed-Bound Structured QP Benchmark -/

section BenchmarkFin2
private def fin2BenchP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
private def fin2BenchR : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
private def fin2BenchA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
private lemma posSemidef_fin2BenchP : fin2BenchP.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    fun x ↦ ?_
  simp only [Fin.sum_univ_two, dotProduct, mulVec, fin2BenchP, of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; nlinarith [sq_nonneg (x 0)]

/-- Non-degenerate `Fin 2` convex QP benchmark with mixed finite/ray bounds, nonzero coupled PSD
structured Hessian `P + Rᵀ * R`, primal and Wolfe dual optima, saddle point, and zero duality gap.
-/
theorem exists_fin2_mixed_structured_qp :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 2) ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
      (lv uv lc uc : Fin 2 → EReal) (xStar yStar rStar : EuclideanSpace ℝ (Fin 2)),
      let Q := structuredHessian P R
      P ≠ 0 ∧ R ≠ 0 ∧ Q.PosSemidef ∧
        BoxProjection.IsStrictExtendedBox lv uv ∧ BoxProjection.IsStrictExtendedBox lc uc ∧
        lv 0 = (0 : EReal) ∧ uv 0 = (2 : EReal) ∧ lv 1 = (0 : EReal) ∧ uv 1 = ⊤ ∧
        lc 0 = (2 : EReal) ∧ uc 0 = ⊤ ∧ lc 1 = (-1 : EReal) ∧ uc 1 = (1 : EReal) ∧
        xStar ≠ 0 ∧ yStar ≠ 0 ∧
        IsTwoSidedQPPrimalOpt Q c A lv uv lc uc xStar ∧
        IsWolfeDualOpt Q c A lv uv lc uc xStar yStar rStar ∧
        IsQPSaddlePoint Q c A lv uv lc uc xStar yStar ∧
        twoSidedQPObj Q c xStar = 1 ∧ wolfeDualObj Q lv uv lc uc xStar yStar rStar = 1 := by
  let lv : Fin 2 → EReal := ![(0 : EReal), (0 : EReal)]
  let uv : Fin 2 → EReal := ![(2 : EReal), ⊤]
  let lc : Fin 2 → EReal := ![(2 : EReal), (-1 : EReal)]
  let uc : Fin 2 → EReal := ![⊤, (1 : EReal)]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let rStar : EuclideanSpace ℝ (Fin 2) := 0
  refine ⟨fin2BenchP, fin2BenchR, fin2BenchA, c, lv, uv, lc, uc, xStar, yStar, rStar, ?_⟩
  dsimp only; set Q := structuredHessian fin2BenchP fin2BenchR
  have hQ : Q.PosSemidef := posSemidef_structuredHessian posSemidef_fin2BenchP fin2BenchR
  have hStrictVar : BoxProjection.IsStrictExtendedBox lv uv := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · change ((0 : ℝ) : EReal) < ((2 : ℝ) : EReal); rw [EReal.coe_lt_coe_iff]; norm_num
    · exact EReal.coe_lt_top 0
  have hStrictCon : BoxProjection.IsStrictExtendedBox lc uc := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · exact EReal.coe_lt_top 2
    · change ((-1 : ℝ) : EReal) < ((1 : ℝ) : EReal); rw [EReal.coe_lt_coe_iff]; norm_num
  have hAxVec : eucMulVec fin2BenchA xStar = !₂[2, 0] := by
    ext i; fin_cases i
    · simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, fin2BenchA, xStar]; norm_num
    · simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, fin2BenchA, xStar]
  have hPri : IsTwoSidedQPFeasible fin2BenchA lv uv lc uc xStar := by
    rw [isTwoSidedQPFeasible_iff, hAxVec, BoxProjection.mem_extendedBox_iff,
      BoxProjection.mem_extendedBox_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> rw [BoxProjection.mem_extendedScalarInterval_iff]
      · change ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ∧ ((1 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
      · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num : (0 : ℝ) ≤ 1), le_top⟩
    · fin_cases i <;> rw [BoxProjection.mem_extendedScalarInterval_iff]
      · exact ⟨le_rfl, le_top⟩
      · change ((-1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
  have hQxVec : eucMulVec Q xStar = !₂[4, 2] := by
    rw [eucMulVec_structuredHessian]; ext j; fin_cases j <;>
      (simp [eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, fin2BenchP, fin2BenchR, xStar]
       norm_num)
  have hr_eq : rStar = qpReducedCost Q c fin2BenchA xStar yStar := by
    rw [qpReducedCost_def, hQxVec]; ext j; fin_cases j
    · simp [rStar, eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, fin2BenchA, c, yStar]
      norm_num
    · simp [rStar, eucMulVec_apply, Fin.sum_univ_two, mulVec, dotProduct, fin2BenchA, c, yStar]
  have hy_cone : yStar ∈ dualBoundCone lc uc := by
    rw [mem_dualBoundCone_iff]; intro i; fin_cases i
    · change (-2 : ℝ) ∈ scalarDualBoundCone ((2 : ℝ) : EReal) ⊤
      rw [scalarDualBoundCone_coe_top]; norm_num
    · change (0 : ℝ) ∈ scalarDualBoundCone ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      rw [scalarDualBoundCone_coe_coe]; trivial
  have hDual : IsWolfeDualFeasible Q c fin2BenchA lv uv lc uc xStar yStar rStar :=
    ⟨hr_eq, hy_cone, zero_mem_reducedCostCone lv uv⟩
  have hQx : ⟪xStar, eucMulVec Q xStar⟫_ℝ = 6 := by
    rw [hQxVec]; simp [PiLp.inner_apply, Fin.sum_univ_two, xStar]; norm_num
  have hPriVal : twoSidedQPObj Q c xStar = 1 := by
    have hcx : ⟪c, xStar⟫_ℝ = -2 := by simp [PiLp.inner_apply, Fin.sum_univ_two, c, xStar]
    rw [twoSidedQPObj_def, hQx, hcx]; norm_num
  have hPenY : boxPenalty yStar lc uc = -4 := by
    rw [boxPenalty_def, Fin.sum_univ_two]
    change (uc 0).toReal * max (-2 : ℝ) 0 - (lc 0).toReal * max (-(-2 : ℝ)) 0 +
      ((uc 1).toReal * max (0 : ℝ) 0 - (lc 1).toReal * max (-(0 : ℝ)) 0) = -4
    rw [show (lc 0).toReal = 2 from EReal.toReal_coe 2,
      show (uc 0).toReal = 0 from EReal.toReal_top]; norm_num
  have hDualVal : wolfeDualObj Q lv uv lc uc xStar yStar rStar = 1 := by
    rw [wolfeDualObj_def, show -rStar = 0 by simp [rStar], boxPenalty_zero, hQx, hPenY]; norm_num
  have hGapEq := hPriVal.trans hDualVal.symm
  have hOpt := isTwoSidedQPPrimalOpt_and_isWolfeDualOpt_of_eq hQ c fin2BenchA
    hStrictVar.isExtendedBox hStrictCon.isExtendedBox hPri hDual hGapEq
  have hSP := isQPSaddlePoint_of_wolfeDualObj_eq hQ c fin2BenchA
    hStrictVar.isExtendedBox hStrictCon.isExtendedBox hPri hDual hGapEq
  refine ⟨fun h0 ↦ by have : fin2BenchP 0 0 = 0 := by rw [h0]; rfl
                      norm_num [fin2BenchP] at this,
    fun h0 ↦ by have : fin2BenchR 0 0 = 0 := by rw [h0]; rfl
                norm_num [fin2BenchR] at this,
    hQ, hStrictVar, hStrictCon, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun h0 ↦ by have : xStar 0 = 0 := by rw [h0]; rfl
                norm_num [xStar] at this,
    fun h0 ↦ by have : yStar 0 = 0 := by rw [h0]; rfl
                norm_num [yStar] at this,
    hOpt.1, hOpt.2, hSP, hPriVal, hDualVal⟩
end BenchmarkFin2

end Papers.arxiv_2602_23967
