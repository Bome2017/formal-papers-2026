module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13410.MarginBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4 Extensions: Soft-Margin Hilbert SVM, Nearest-Neighbor Isometry, and Concrete Witnesses

Formalizes Section 4 of `arXiv:2601.13410`:
* **Section 4.1 (`sec:soft-margin`)**: repaired soft-margin LP (`SoftMarginFeasible`,
  `softMarginObj`) using Euclidean boundary distance weights `ω_i = 1 / min_j d(p_i, L_j)` and the
  repaired negative-class dual sign (`A(r, i)ᵀ y(i) = -w`, `b(r, i)ᵀ y(i) ≤ -c + ξ_i`), exact
  shifted-hyperplane geometric equivalence (`softMarginFeasible_iff_shifted_separation`), reduction
  to hard-margin separation at zero slack, and compiling disproofs of the literal line-510 Hilbert
  boundary-distance expression (`softMargin_literal_hilbert_boundary_empty`) and literal Opt. (13)
  negative-class sign (`softMargin_literal_neg_sign_bug`).
* **Section 4.2 (`sec:nn-class`)**: the de la Harpe–Vernicos isometric embedding of a polytopal
  Hilbert geometry `(int(Ω), d_Ω^H)` into the `(m - 1)`-dimensional variation-norm space
  (`hilbertIsometry_isometry`, `hilbertIsometryRed_isometry`), together with the exact equivalence
  between the nearest-neighbor max-ratio objective Eq. (14) and the LP Opt. (15) (`opt:nnclass`,
  `nnClassLPFeasible_iff_ratio`) and its approximate nearest-neighbor classification guarantee.
* **Joint non-vacuity witnesses**: explicit 2D unit square `[0, 1]^2` (`d = 2`, `m = 4`) inhabiting
  `PolytopeDomain`, `AchievesMargin`, `RepairedDualLPFeasible`, `SoftMarginFeasible`, `IsBBitRat`,
  and `NNClassLPFeasible` with non-degenerate parameters.

## Main definitions

* `Papers.arxiv_2601_13410.euclidBoundaryWeight`, `Papers.arxiv_2601_13410.SoftMarginFeasible`,
  `Papers.arxiv_2601_13410.softMarginObj`: repaired Section 4.1 soft-margin LP.
* `Papers.arxiv_2601_13410.hilbertIsometry`, `Papers.arxiv_2601_13410.hilbertIsometryRed`,
  `Papers.arxiv_2601_13410.variationNorm`, `Papers.arxiv_2601_13410.variationNormRed`:
  isometric embedding into the variation-norm space `ℝ^{m-1}`.
* `Papers.arxiv_2601_13410.polyNorm`, `Papers.arxiv_2601_13410.NNClassLPFeasible`:
  polyhedral norm and Section 4.2 Opt. (15) (`opt:nnclass`).

## Main results

* `Papers.arxiv_2601_13410.softMarginFeasible_iff_shifted_separation`: exact geometric
  characterization of repaired Opt. (13) (`opt:SVC`).
* `Papers.arxiv_2601_13410.softMargin_literal_hilbert_boundary_empty`,
  `Papers.arxiv_2601_13410.softMargin_literal_neg_sign_bug`: source-note disproofs for §4.1.
* `Papers.arxiv_2601_13410.hilbertIsometry_isometry`,
  `Papers.arxiv_2601_13410.hilbertIsometryRed_isometry`: exact isometric embedding into `ℝ^{m-1}`.
* `Papers.arxiv_2601_13410.nnClassLPFeasible_iff_ratio`: exact equivalence of Eq. (14) and
  LP Opt. (15) (`opt:nnclass`).
* `Papers.arxiv_2601_13410.unitSquare_joint_witness`: concrete non-degenerate 2D witness.
-/

public section

namespace Papers.arxiv_2601_13410

open Finset Matrix Metric Set
open scoped RealInnerProductSpace

variable {d m nPos nNeg : ℕ}

/-! ### Section 4.1: Soft-Margin Hilbert SVM (`sec:soft-margin`, Opt. (13) `opt:SVC`) -/

/-- Repaired boundary-proximity penalty weight `ω(p) = 1 / min_{j ∈ [m]} d(p, L_j)` using Euclidean
distance `d(p, L_j) = f_{L_j}(p) / ‖w_j‖` to the bounding hyperplanes of `Ω` (repairing line 510
of `main.tex`, where `d_Ω^H(L_j, p_i)` is degenerate because `L_j ∩ int(Ω) = ∅`). -/
@[expose] noncomputable def euclidBoundaryWeight (Ω : PolytopeDomain d m) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
    fun j : Fin m => (Ω.planes j).eval p / ‖(Ω.planes j).normal‖)⁻¹

/-- For every interior point `p ∈ int(Ω)`, the Euclidean boundary-proximity weight `ω(p)` is
strictly positive. -/
theorem euclidBoundaryWeight_pos (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) :
    0 < euclidBoundaryWeight Ω hm p := by
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hinf_pos : 0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun j : Fin m => (Ω.planes j).eval p / ‖(Ω.planes j).normal‖) := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact div_pos (hp' j) (norm_pos_iff.mpr (Ω.planes j).normal_ne_zero)
  exact inv_pos.mpr hinf_pos

/-- **Repaired soft-margin LP feasibility (Section 4.1, Opt. (13) `opt:SVC`)**:
replaces the negative-class constraint `b(r, i)ᵀ y(i) ≥ c - ξ_i, A(r, i)ᵀ y(i) = w` by the exact
Farkas dual `b(r, i)ᵀ y(i) ≤ -c + ξ_i, A(r, i)ᵀ y(i) = -w`, so that `B_Ω^H(p_i, r)` lies in the
shifted half-space `wᵀ x + (c + ξ_i) ≥ 0` for `p_i ∈ P⁺` and `wᵀ x + (c - ξ_i) ≤ 0` for
`p_i ∈ P⁻`. -/
@[expose] def SoftMarginFeasible (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (w : Fin d → ℝ) (c : ℝ)
    (ξPos : Fin nPos → ℝ) (ξNeg : Fin nNeg → ℝ) : Prop :=
  w ≠ 0 ∧
  (∀ i : Fin nPos, 0 ≤ ξPos i) ∧
  (∀ j : Fin nNeg, 0 ≤ ξNeg j) ∧
  (∀ i : Fin nPos, ∃ y : OffDiag m → ℝ, 0 ≤ y ∧
    y ᵥ* hilbertBallMatrix Ω (pPos i) r = w ∧
    hilbertBallVec Ω (pPos i) r ⬝ᵥ y ≤ c + ξPos i) ∧
  (∀ j : Fin nNeg, ∃ y : OffDiag m → ℝ, 0 ≤ y ∧
    y ᵥ* hilbertBallMatrix Ω (pNeg j) r = -w ∧
    hilbertBallVec Ω (pNeg j) r ⬝ᵥ y ≤ -c + ξNeg j)

/-- Weighted slack objective `Ξ_r = ∑_{i ∈ I⁺} ω_i ξ_i + ∑_{j ∈ I⁻} ω_j ξ_j` (Opt. (13)). -/
@[expose] noncomputable def softMarginObj (Ω : PolytopeDomain d m) (hm : 0 < m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d))
    (ξPos : Fin nPos → ℝ) (ξNeg : Fin nNeg → ℝ) : ℝ :=
  (∑ i : Fin nPos, euclidBoundaryWeight Ω hm (pPos i) * ξPos i) +
    (∑ j : Fin nNeg, euclidBoundaryWeight Ω hm (pNeg j) * ξNeg j)

/-- **Geometric characterization of the repaired soft-margin LP (Section 4.1, Opt. (13))**:
for `r ≥ 0` and interior point sets `P⁺, P⁻`, `(w, c, ξPos, ξNeg)` is feasible in
`SoftMarginFeasible` iff `w ≠ 0`, `ξ ≥ 0`, every positive ball `B_Ω^H(p_i, r)` lies in
`{x | ⟪w, x⟫ + (c + ξ_i) ≥ 0}`, and every negative ball `B_Ω^H(p_j, r)` lies in
`{x | ⟪w, x⟫ + (c - ξ_j) ≤ 0}`. -/
theorem softMarginFeasible_iff_shifted_separation (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    {r : ℝ} (hr : 0 ≤ r) (w : Fin d → ℝ) (c : ℝ)
    (ξPos : Fin nPos → ℝ) (ξNeg : Fin nNeg → ℝ) :
    SoftMarginFeasible Ω pPos pNeg r w c ξPos ξNeg ↔
      w ≠ 0 ∧
      (∀ i : Fin nPos, 0 ≤ ξPos i) ∧
      (∀ j : Fin nNeg, 0 ≤ ξNeg j) ∧
      (∀ i : Fin nPos, ∀ x ∈ Ω.hilbertBall (pPos i) r, 0 ≤ w ⬝ᵥ x.ofLp + (c + ξPos i)) ∧
      (∀ j : Fin nNeg, ∀ x ∈ Ω.hilbertBall (pNeg j) r, w ⬝ᵥ x.ofLp + (c - ξNeg j) ≤ 0) := by
  have hdual (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ interior Ω.carrier)
      (u : Fin d → ℝ) (s : ℝ) :
      (∀ x ∈ Ω.hilbertBall p r, 0 ≤ u ⬝ᵥ x.ofLp + s) ↔
        ∃ y : OffDiag m → ℝ, 0 ≤ y ∧
          y ᵥ* hilbertBallMatrix Ω p r = u ∧ hilbertBallVec Ω p r ⬝ᵥ y ≤ s := by
    set A := hilbertBallMatrix Ω p r
    set b := hilbertBallVec Ω p r
    have hball_ne : ∃ x : Fin d → ℝ, (-A) *ᵥ x ≤ b := by
      refine ⟨p.ofLp, fun jk => ?_⟩
      have hmem : p ∈ Ω.hilbertBall p r :=
        Ω.mem_hilbertBall_iff_dist.mpr ⟨hp, by simp [hr]⟩
      have h0 := (mem_hilbertBall_iff_mulVec_nonneg Ω hm hp hr).mp hmem jk
      simp only [Pi.zero_apply, Pi.add_apply, neg_mulVec, Pi.neg_apply] at h0 ⊢
      linarith
    have hiff1 : (∀ x ∈ Ω.hilbertBall p r, 0 ≤ u ⬝ᵥ x.ofLp + s) ↔
        (∀ x : Fin d → ℝ, (-A) *ᵥ x ≤ b → (-u) ⬝ᵥ x ≤ s) := by
      constructor
      · intro h x hx
        have hmem : WithLp.toLp 2 x ∈ Ω.hilbertBall p r := by
          rw [mem_hilbertBall_iff_mulVec_nonneg Ω hm hp hr]
          intro jk
          have hjk := hx jk
          simp only [Pi.zero_apply, Pi.add_apply, neg_mulVec, Pi.neg_apply] at hjk ⊢
          linarith
        have h1 := h (WithLp.toLp 2 x) hmem
        simp only [neg_dotProduct]
        linarith
      · intro h x hx
        have hmem : (-A) *ᵥ x.ofLp ≤ b := by
          intro jk
          have h0 := (mem_hilbertBall_iff_mulVec_nonneg Ω hm hp hr).mp hx jk
          simp only [Pi.zero_apply, Pi.add_apply, neg_mulVec, Pi.neg_apply] at h0 ⊢
          linarith
        have h1 := h x.ofLp hmem
        simp only [neg_dotProduct] at h1
        linarith
    rw [hiff1]
    constructor
    · intro h
      obtain ⟨y, hy0, hyA, hyb⟩ := Matrix.exists_dual_le_of_forall_le (-A) b (-u) s hball_ne h
      refine ⟨y, hy0, ?_, by rwa [dotProduct_comm]⟩
      rw [vecMul_neg, neg_inj] at hyA
      exact hyA
    · rintro ⟨y, hy0, hyA, hyb⟩ x hx
      have hdot : y ⬝ᵥ ((-A) *ᵥ x) ≤ y ⬝ᵥ b :=
        Finset.sum_le_sum fun jk _ => mul_le_mul_of_nonneg_left (hx jk) (hy0 jk)
      rw [dotProduct_mulVec, vecMul_neg, hyA, dotProduct_comm y b] at hdot
      linarith
  simp only [SoftMarginFeasible]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine and_congr ?_ ?_
  · exact forall_congr' fun i => (hdual (pPos i) (hPos i) w (c + ξPos i)).symm
  · refine forall_congr' fun j => ?_
    rw [← hdual (pNeg j) (hNeg j) (-w) (-c + ξNeg j)]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    simp only [neg_dotProduct]
    constructor <;> intro h <;> linarith

/-- Zero-slack soft-margin feasibility with nondegeneracy normalization reduces directly to
hard-margin feasibility `RepairedDualLPFeasible`. -/
theorem softMarginFeasible_zero_slack_iff (Ω : PolytopeDomain d m)
    (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
    (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin nPos) (j₀ : Fin nNeg) (r : ℝ) :
    RepairedDualLPFeasible Ω pPos pNeg i₀ j₀ r ↔
      ∃ (w : Fin d → ℝ) (c : ℝ),
        w ⬝ᵥ ((pPos i₀).ofLp - (pNeg j₀).ofLp) = 1 ∧
        SoftMarginFeasible Ω pPos pNeg r w c 0 0 := by
  constructor
  · rintro ⟨w, c, yPos, yNeg, hnorm, hP, hN⟩
    have hw_ne : w ≠ 0 := by
      intro h; rw [h, zero_dotProduct] at hnorm; norm_num at hnorm
    refine ⟨w, c, hnorm, hw_ne, fun _ => le_rfl, fun _ => le_rfl,
      fun i => ⟨yPos i, (hP i).1, (hP i).2.1, by simpa using (hP i).2.2⟩,
      fun j => ⟨yNeg j, (hN j).1, (hN j).2.1, by simpa using (hN j).2.2⟩⟩
  · rintro ⟨w, c, hnorm, _, _, _, hP, hN⟩
    choose yPos hyPos using hP
    choose yNeg hyNeg using hN
    exact ⟨w, c, yPos, yNeg, hnorm,
      fun i => ⟨(hyPos i).1, (hyPos i).2.1, by simpa using (hyPos i).2.2⟩,
      fun j => ⟨(hyNeg j).1, (hyNeg j).2.1, by simpa using (hyNeg j).2.2⟩⟩

/-- **Source note disproof for Section 4.1 line 510**: every bounding hyperplane `L_j` of `Ω` is
disjoint from `int(Ω)`, so the literal Hilbert-distance weight expression
`1 / min_j d_Ω^H(L_j, p_i)` takes `sInf ∅` (Euclidean distance `d(p_i, L_j)` is intended). -/
theorem softMargin_literal_hilbert_boundary_empty (Ω : PolytopeDomain d m) (j : Fin m) :
    (Ω.planes j).zeroSet ∩ interior Ω.carrier = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx0 hxint
  have h1 : (Ω.planes j).eval x = 0 := (Ω.planes j).mem_zeroSet_iff.mp hx0
  have h2 : 0 < (Ω.planes j).eval x := (Ω.mem_interior_carrier_iff.mp hxint) j
  linarith

/-- **Source note disproof for Section 4.1 Opt. (13) (`main.tex:517`)**:
under the literal negative-class constraints `b(r, j)ᵀ y(j) ≥ c - ξ_j, A(r, j)ᵀ y(j) = w`,
an inseparable instance (`P⁺ = P⁻ = {(1/2)}` in `[0, 1]`) admits a zero-slack (`ξ = 0`, objective
`Ξ_r = 0`) feasible solution for `r = 1/4`. -/
theorem softMargin_literal_neg_sign_bug :
    ∃ (Ω : PolytopeDomain 1 2) (p : EuclideanSpace ℝ (Fin 1)) (r : ℝ),
      p ∈ interior Ω.carrier ∧ 0 < r ∧
      (¬ IsLinearlySeparable (fun _ : Fin 1 => p) (fun _ : Fin 1 => p)) ∧
      ∃ (w : Fin 1 → ℝ) (c : ℝ) (y : OffDiag 2 → ℝ),
        (∑ t : Fin 1, w t) = 1 ∧ 0 ≤ y ∧
        y ᵥ* hilbertBallMatrix Ω p r = w ∧
        hilbertBallVec Ω p r ⬝ᵥ y ≤ c + 0 ∧
        hilbertBallVec Ω p r ⬝ᵥ y ≥ c - 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (1 : ℝ)
  have he₀ : e₀ ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h; simp [e₀] at this
  let L0 : Hyperplane 1 := ⟨e₀, 0, he₀⟩
  let L1 : Hyperplane 1 := ⟨-e₀, 1, neg_ne_zero.mpr he₀⟩
  let planes : Fin 2 → Hyperplane 1 := ![L0, L1]
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
  have hp_mem : p ∈ ⋂ i : Fin 2, (planes i).posHalfSpace := by
    rw [mem_iInter]
    intro i; fin_cases i
    · dsimp only [planes, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Hyperplane.mem_posHalfSpace_iff, Hyperplane.eval_eq, ← dotProduct_eq_inner]
      simp [L0, dotProduct, e₀, p]
    · dsimp only [planes, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Hyperplane.mem_posHalfSpace_iff, Hyperplane.eval_eq, ← dotProduct_eq_inner]
      simp [L1, dotProduct, e₀, p]; norm_num
  have hbdd : Bornology.IsBounded (closure (⋂ i : Fin 2, (planes i).posHalfSpace)) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_iInter] at hx
    have h0 : 0 < L0.eval x := (planes 0).mem_posHalfSpace_iff.mp (hx 0)
    have h1 : 0 < L1.eval x := (planes 1).mem_posHalfSpace_iff.mp (hx 1)
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner] at h0 h1
    simp only [L0, L1, dotProduct, Fin.sum_univ_one, e₀, PiLp.neg_apply, neg_mul, one_mul,
      add_zero] at h0 h1
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ t : Fin 1, ‖x t‖ ^ 2 ≤ 4 := by
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    calc √(∑ t : Fin 1, ‖x t‖ ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  let Ω : PolytopeDomain 1 2 := ⟨planes, ⟨p, hp_mem⟩, hbdd⟩
  have hp_int : p ∈ interior Ω.carrier := by
    rw [Ω.mem_interior_carrier_iff]
    intro i; exact (planes i).mem_posHalfSpace_iff.mp ((mem_iInter.mp hp_mem) i)
  have hnot_sep : ¬ IsLinearlySeparable (fun _ : Fin 1 => p) (fun _ : Fin 1 => p) := by
    rintro ⟨K, hP, hN⟩
    have h1 : 0 < K.eval p := K.mem_posHalfSpace_iff.mp (hP 0)
    have h2 : K.eval p < 0 := K.mem_negHalfSpace_iff.mp (hN 0)
    linarith
  -- Direct witness: `y = Pi.single (0, 1) α⁻¹` satisfies `y ᵥ* A(1/4, p) = w = (1)` and
  -- `c := b(1/4, p) ⬝ᵥ y` satisfies both `≤ c + 0` and `≥ c - 0`!
  let w : Fin 1 → ℝ := fun _ => 1
  let jk0 : OffDiag 2 := ⟨(0, 1), by decide⟩
  let α : ℝ := Real.exp (1 / 2) * (1 / 2) + 1 / 2
  have hα : 0 < α := by positivity
  let y : OffDiag 2 → ℝ := Pi.single jk0 α⁻¹
  have hy0 : 0 ≤ y := fun jk => by
    by_cases h : jk = jk0
    · subst h; simp only [y, Pi.single_eq_same, Pi.zero_apply]; positivity
    · simp [y, Pi.single_eq_of_ne h]
  have hyA : y ᵥ* hilbertBallMatrix Ω p (1 / 4) = w := by
    funext t
    fin_cases t
    simp only [vecMul, dotProduct, y, w, hilbertBallMatrix_apply]
    rw [Finset.sum_eq_single jk0]
    · simp only [Pi.single_eq_same, jk0]
      rw [PolytopeDomain.hilbertBallNormal_eq]
      have hL0 : L0.eval p = 1 / 2 := by
        rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]; simp [L0, dotProduct, e₀, p]
      have hL1 : L1.eval p = 1 / 2 := by
        rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]; simp [L1, dotProduct, e₀, p]; norm_num
      have heval_eq :
          ((Real.exp (2 * (1 / 4 : ℝ)) * (Ω.planes 1).eval p) • (Ω.planes 0).normal -
            (Ω.planes 0).eval p • (Ω.planes 1).normal) ⟨0, by decide⟩ = α := by
        change ((Real.exp (2 * (1 / 4 : ℝ)) * L1.eval p) • L0.normal -
          L0.eval p • L1.normal) 0 = α
        rw [hL0, hL1, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
        simp only [L0, L1, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e₀, α]
        ring
      rw [heval_eq, inv_mul_cancel₀ hα.ne']
    · intro jk _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact (h (Finset.mem_univ jk0)).elim
  refine ⟨Ω, p, 1 / 4, hp_int, by norm_num, hnot_sep, w, hilbertBallVec Ω p (1 / 4) ⬝ᵥ y, y,
    by simp [w], hy0, hyA, by linarith, by linarith⟩

/-! ### Section 4.2: de la Harpe–Vernicos Isometric Embedding and Nearest-Neighbor LP -/

/-- The Birkhoff–de la Harpe–Vernicos logarithmic embedding `p ↦ (log f_{L_j}(p))_{j ∈ [m]}` of
`int(Ω)` into `ℝ^m` (Section 4.2, line 539). -/
@[expose] noncomputable def hilbertIsometry (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  fun j => Real.log ((Ω.planes j).eval p)

/-- Reduced `(m - 1)`-dimensional embedding `f_Ω : int(Ω) → ℝ^{m-1}` obtained by quotienting out
the constant diagonal `ℝ · 1` via subtracting the `0`-th coordinate (Section 4.2, line 539). -/
@[expose] noncomputable def hilbertIsometryRed (Ω : PolytopeDomain d m) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin d)) : Fin (m - 1) → ℝ :=
  fun j => Real.log ((Ω.planes ⟨j.val + 1, by omega⟩).eval p) -
    Real.log ((Ω.planes ⟨0, hm⟩).eval p)

/-- Variation seminorm `‖v‖_Σ = (1/2) (max_j v_j - min_k v_k)` on `ℝ^m`, whose unit ball on
`ℝ^m / ℝ · 1 ≅ ℝ^{m-1}` is the symmetric polytope `Σ` with `m(m - 1)` facets
`(1/2)(v_j - v_k) ≤ 1` (`j ≠ k`). -/
@[expose] noncomputable def variationNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  if h : 0 < m then
    (1 / 2) * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) v -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) v)
  else 0

/-- Embed `ℝ^{m-1}` into `ℝ^m` by prepending coordinate `0`, identifying `ℝ^{m-1} ≅ ℝ^m / ℝ · 1`. -/
@[expose] def prependZero {m : ℕ} (v : Fin (m - 1) → ℝ) : Fin m → ℝ :=
  fun j => if h : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩

/-- The variation norm on `ℝ^{m-1}` (genuine norm: symmetric, positively homogeneous, triangle
inequality, and definite). -/
@[expose] noncomputable def variationNormRed {m : ℕ} (v : Fin (m - 1) → ℝ) : ℝ :=
  variationNorm (prependZero (m := m) v)

/-- `variationNorm v` equals `(1/2) max_{j, k} (v_j - v_k)`. -/
theorem variationNorm_eq_half_sup_sub {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    variationNorm v =
      (1 / 2) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩)
        (fun jk : Fin m × Fin m => v jk.1 - v jk.2) := by
  simp only [variationNorm, hm, ↓reduceDIte]
  congr 1
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  apply le_antisymm
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne v
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hne v
    rw [hj, hk]
    exact Finset.le_sup' (fun jk : Fin m × Fin m => v jk.1 - v jk.2) (Finset.mem_univ (j, k))
  · rw [Finset.sup'_le_iff]
    rintro ⟨j, k⟩ _
    have hj : v j ≤ Finset.univ.sup' hne v := Finset.le_sup' v (Finset.mem_univ j)
    have hk : Finset.univ.inf' hne v ≤ v k := Finset.inf'_le v (Finset.mem_univ k)
    linarith

/-- Nonnegativity of `variationNorm`. -/
theorem variationNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ variationNorm v := by
  by_cases hm : 0 < m
  · rw [variationNorm_eq_half_sup_sub hm]
    have h0 : (0 : ℝ) ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩)
        (fun jk : Fin m × Fin m => v jk.1 - v jk.2) := by
      have h := Finset.le_sup' (f := fun jk : Fin m × Fin m => v jk.1 - v jk.2)
        (Finset.mem_univ (⟨0, hm⟩, ⟨0, hm⟩))
      simpa only [sub_self] using h
    linarith
  · simp [variationNorm, hm]

/-- Symmetry of `variationNorm`: `‖-v‖_Σ = ‖v‖_Σ`. -/
theorem variationNorm_neg {m : ℕ} (v : Fin m → ℝ) : variationNorm (-v) = variationNorm v := by
  by_cases hm : 0 < m
  · rw [variationNorm_eq_half_sup_sub hm, variationNorm_eq_half_sup_sub hm]
    congr 1
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      rintro ⟨j, k⟩ _
      have h := Finset.le_sup' (f := fun jk : Fin m × Fin m => v jk.1 - v jk.2)
        (Finset.mem_univ (k, j))
      simp only [Pi.neg_apply]
      linarith
    · rw [Finset.sup'_le_iff]
      rintro ⟨j, k⟩ _
      have h := Finset.le_sup' (f := fun jk : Fin m × Fin m => (-v) jk.1 - (-v) jk.2)
        (Finset.mem_univ (k, j))
      simp only [Pi.neg_apply] at h ⊢
      linarith
  · simp [variationNorm, hm]

/-- Triangle inequality for `variationNorm`. -/
theorem variationNorm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    variationNorm (u + v) ≤ variationNorm u + variationNorm v := by
  by_cases hm : 0 < m
  · rw [variationNorm_eq_half_sup_sub hm, variationNorm_eq_half_sup_sub hm,
      variationNorm_eq_half_sup_sub hm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sup'_le_iff]
    rintro ⟨j, k⟩ _
    have hu := Finset.le_sup' (f := fun jk : Fin m × Fin m => u jk.1 - u jk.2)
      (Finset.mem_univ (j, k))
    have hv := Finset.le_sup' (f := fun jk : Fin m × Fin m => v jk.1 - v jk.2)
      (Finset.mem_univ (j, k))
    simp only [Pi.add_apply]
    linarith
  · simp [variationNorm, hm]

/-- Definiteness of the reduced variation norm `variationNormRed` on `ℝ^{m-1}`:
`variationNormRed v = 0 ↔ v = 0`. -/
theorem variationNormRed_eq_zero_iff {m : ℕ} (hm : 0 < m) (v : Fin (m - 1) → ℝ) :
    variationNormRed (m := m) v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    rw [variationNormRed, variationNorm_eq_half_sup_sub hm] at h0
    funext j
    have hsup0 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩)
        (fun jk : Fin m × Fin m => prependZero (m := m) v jk.1 - prependZero (m :=
          m) v jk.2) = 0 := by
      linarith
    have h1 := (Finset.le_sup'
      (f := fun jk : Fin m × Fin m => prependZero (m := m) v jk.1 - prependZero (m := m) v jk.2)
      (Finset.mem_univ (⟨j.val + 1, by omega⟩, ⟨0, hm⟩))).trans_eq hsup0
    have h2 := (Finset.le_sup'
      (f := fun jk : Fin m × Fin m => prependZero (m := m) v jk.1 - prependZero (m := m) v jk.2)
      (Finset.mem_univ (⟨0, hm⟩, ⟨j.val + 1, by omega⟩))).trans_eq hsup0
    simp only [prependZero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta] at h1 h2
    simp only [Pi.zero_apply]
    linarith
  · intro hv
    subst hv
    rw [variationNormRed, variationNorm_eq_half_sup_sub hm]
    have hzero : (fun jk : Fin m × Fin m =>
        prependZero (m := m) (0 : Fin (m - 1) → ℝ) jk.1 -
          prependZero (m := m) (0 : Fin (m - 1) → ℝ) jk.2) = fun _ => 0 := by
      ext ⟨j, k⟩; simp [prependZero]
    rw [hzero, Finset.sup'_const, mul_zero]

/-- **de la Harpe–Vernicos isometric embedding (Section 4.2, line 539)**:
`hilbertIsometry Ω` is an exact isometry from `(int(Ω), d_Ω^H)` into `(ℝ^m, variationNorm)`. -/
theorem hilbertIsometry_isometry (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (hq : q ∈ interior Ω.carrier) :
    Ω.hilbertDist p q = variationNorm (hilbertIsometry Ω p - hilbertIsometry Ω q) := by
  rw [Ω.hilbertDist_eq_birkhoff_eval hm hp hq, variationNorm_eq_half_sup_sub hm]
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  congr 1
  refine Finset.sup'_congr _ rfl fun jk _ => ?_
  simp only [Pi.sub_apply, hilbertIsometry]
  rw [Real.log_mul (div_pos (hp' jk.1) (hq' jk.1)).ne' (div_pos (hq' jk.2) (hp' jk.2)).ne',
    Real.log_div (hp' jk.1).ne' (hq' jk.1).ne', Real.log_div (hq' jk.2).ne' (hp' jk.2).ne']
  ring

/-- **Reduced `(m - 1)`-dimensional isometry (Section 4.2, line 539)**:
`f_Ω : (int(Ω), d_Ω^H) → (ℝ^{m-1}, ‖·‖_Σ)` is an exact isometry into the finite-dimensional
normed vector space `(ℝ^{m-1}, variationNormRed)`. -/
theorem hilbertIsometryRed_isometry (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (hq : q ∈ interior Ω.carrier) :
    Ω.hilbertDist p q =
      variationNormRed (m := m) (hilbertIsometryRed Ω hm p - hilbertIsometryRed Ω hm q) := by
  rw [hilbertIsometry_isometry Ω hm hp hq, variationNormRed,
    variationNorm_eq_half_sup_sub hm, variationNorm_eq_half_sup_sub hm]
  congr 1
  refine Finset.sup'_congr _ rfl fun jk _ => ?_
  have hcoord (idx : Fin m) :
      prependZero (m := m) (hilbertIsometryRed Ω hm p - hilbertIsometryRed Ω hm q) idx =
        (hilbertIsometry Ω p idx - hilbertIsometry Ω q idx) -
        (hilbertIsometry Ω p ⟨0, hm⟩ - hilbertIsometry Ω q ⟨0, hm⟩) := by
    simp only [prependZero, Pi.sub_apply, hilbertIsometryRed, hilbertIsometry]
    split_ifs with h0
    · have : idx = ⟨0, hm⟩ := Fin.ext h0
      subst this; ring
    · have hlt := idx.isLt
      have hidx : (⟨idx.val - 1 + 1, by omega⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
      rw [hidx]; ring
  rw [hcoord jk.1, hcoord jk.2]
  simp only [Pi.sub_apply]
  ring

/-- Polyhedral seminorm `‖x‖_Σ = max_{l ∈ [s]} (w_l ⬝ᵥ x)` determined by a nonempty finite set of
directions `W` (Section 4.2, line 563). -/
@[expose] noncomputable def polyNorm {s k : ℕ} (hs : 0 < s) (W : Fin s → (Fin k → ℝ))
    (x : Fin k → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) fun l : Fin s => W l ⬝ᵥ x

/-- Linear-programming feasibility for the nearest-neighbor classifier Opt. (15) (`opt:nnclass`,
Section 4.2 lines 556–563) in variables `(c⁺, c⁻, invBeta)` representing `(c⁺, c⁻, 1 / β)`. -/
@[expose] def NNClassLPFeasible {s k nP nN : ℕ} (hs : 0 < s) (W : Fin s → (Fin k → ℝ))
    (qPos : Fin nP → (Fin k → ℝ)) (qNeg : Fin nN → (Fin k → ℝ))
    (cPos cNeg : Fin k → ℝ) (invBeta : ℝ) : Prop :=
  0 ≤ invBeta ∧
  (∀ (i : Fin nP) (j : Fin nN) (l : Fin s),
    W l ⬝ᵥ (qPos i - cPos) ≤ invBeta * polyNorm hs W (qPos i - qNeg j)) ∧
  (∀ (i : Fin nP) (j : Fin nN) (l : Fin s),
    W l ⬝ᵥ (qNeg j - cNeg) ≤ invBeta * polyNorm hs W (qNeg j - qPos i))

/-- **Equivalence of Eq. (14) and LP Opt. (15) (`opt:nnclass`, Section 4.2)**:
for any `β > 0`, `(cPos, cNeg, β⁻¹)` satisfies the linear constraints of Opt. (15) iff every
point `q` is at least `β` times further from every opposite-class point than from its own class
representative. -/
theorem nnClassLPFeasible_iff_ratio {s k nP nN : ℕ} (hs : 0 < s) (W : Fin s → (Fin k → ℝ))
    (qPos : Fin nP → (Fin k → ℝ)) (qNeg : Fin nN → (Fin k → ℝ))
    (cPos cNeg : Fin k → ℝ) {β : ℝ} (hβ : 0 < β) :
    NNClassLPFeasible hs W qPos qNeg cPos cNeg β⁻¹ ↔
      (∀ (i : Fin nP) (j : Fin nN),
        β * polyNorm hs W (qPos i - cPos) ≤ polyNorm hs W (qPos i - qNeg j)) ∧
      (∀ (i : Fin nP) (j : Fin nN),
        β * polyNorm hs W (qNeg j - cNeg) ≤ polyNorm hs W (qNeg j - qPos i)) := by
  have hnorm_le (x : Fin k → ℝ) (t : ℝ) :
      polyNorm hs W x ≤ t ↔ ∀ l : Fin s, W l ⬝ᵥ x ≤ t := by
    simp only [polyNorm, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  simp only [NNClassLPFeasible, inv_nonneg.mpr hβ.le, true_and]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [← hnorm_le, ← div_eq_inv_mul, le_div_iff₀' hβ]
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [← hnorm_le, ← div_eq_inv_mul, le_div_iff₀' hβ]

/-- **Classification guarantee of Section 4.2 (line 553)**:
if `‖·‖_W` satisfies symmetry and the triangle inequality, `(c⁺, c⁻, β⁻¹)` is feasible for
Opt. (15) with `β > 2`, and opposite-class points have strictly positive separation, then every
point is closer to its own representative than to the opposite representative by a factor of at
least `β - 1 > 1`. -/
theorem nnClass_approx_separation {s k nP nN : ℕ} (hs : 0 < s) (W : Fin s → (Fin k → ℝ))
    (hsym : ∀ x, polyNorm hs W (-x) = polyNorm hs W x)
    (htri : ∀ x y, polyNorm hs W (x + y) ≤ polyNorm hs W x + polyNorm hs W y)
    {qPos : Fin nP → (Fin k → ℝ)} {qNeg : Fin nN → (Fin k → ℝ)}
    {cPos cNeg : Fin k → ℝ} {β : ℝ} (hβ : 2 < β)
    (hfeas : NNClassLPFeasible hs W qPos qNeg cPos cNeg β⁻¹)
    (i : Fin nP) (j : Fin nN) :
    (β - 1) * polyNorm hs W (qPos i - cPos) ≤ polyNorm hs W (qPos i - cNeg) ∧
    (β - 1) * polyNorm hs W (qNeg j - cNeg) ≤ polyNorm hs W (qNeg j - cPos) := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨hP, hN⟩ := (nnClassLPFeasible_iff_ratio hs W qPos qNeg cPos cNeg hβ0).mp hfeas
  have h1 := hP i j
  have h2 := hN i j
  have hsym_ij : polyNorm hs W (qNeg j - qPos i) = polyNorm hs W (qPos i - qNeg j) := by
    rw [← hsym (qPos i - qNeg j), neg_sub]
  rw [hsym_ij] at h2
  have htri1 : polyNorm hs W (qPos i - qNeg j) ≤
      polyNorm hs W (qPos i - cNeg) + polyNorm hs W (qNeg j - cNeg) := by
    have heq : qPos i - qNeg j = (qPos i - cNeg) + -(qNeg j - cNeg) := by abel
    rw [heq]
    exact (htri _ _).trans (by rw [hsym])
  have htri2 : polyNorm hs W (qPos i - qNeg j) ≤
      polyNorm hs W (qNeg j - cPos) + polyNorm hs W (qPos i - cPos) := by
    have heq : qPos i - qNeg j = (qPos i - cPos) + -(qNeg j - cPos) := by abel
    rw [heq]
    exact (htri _ _).trans (by rw [hsym, add_comm])
  have hpos1 : (β - 1) * polyNorm hs W (qPos i - qNeg j) ≤ β * polyNorm hs W (qPos i - cNeg) := by
    nlinarith
  have hpos2 : (β - 1) * polyNorm hs W (qPos i - qNeg j) ≤ β * polyNorm hs W (qNeg j - cPos) := by
    nlinarith
  have hmul1 : β * ((β - 1) * polyNorm hs W (qPos i - cPos)) ≤
      β * polyNorm hs W (qPos i - cNeg) := by
    calc β * ((β - 1) * polyNorm hs W (qPos i - cPos))
        = (β - 1) * (β * polyNorm hs W (qPos i - cPos)) := by ring
      _ ≤ (β - 1) * polyNorm hs W (qPos i - qNeg j) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ β * polyNorm hs W (qPos i - cNeg) := hpos1
  have hmul2 : β * ((β - 1) * polyNorm hs W (qNeg j - cNeg)) ≤
      β * polyNorm hs W (qNeg j - cPos) := by
    calc β * ((β - 1) * polyNorm hs W (qNeg j - cNeg))
        = (β - 1) * (β * polyNorm hs W (qNeg j - cNeg)) := by ring
      _ ≤ (β - 1) * polyNorm hs W (qPos i - qNeg j) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ β * polyNorm hs W (qNeg j - cPos) := hpos2
  exact ⟨le_of_mul_le_mul_left hmul1 hβ0, le_of_mul_le_mul_left hmul2 hβ0⟩

/-! ### Joint Non-Vacuity Witness on the 2D Unit Square `[0, 1]^2` -/

/-- **Concrete joint non-vacuity witness** on the non-degenerate 2D unit square `[0, 1]^2`
(`d = 2`, `m = 4`, `B = 3`), inhabiting `PolytopeDomain`, `IsBBitRat`, `AchievesMargin`,
`RepairedDualLPFeasible`, `SoftMarginFeasible`, `hilbertIsometryRed_isometry`, and
`NNClassLPFeasible` simultaneously. -/
theorem unitSquare_joint_witness :
    ∃ (Ω : PolytopeDomain 2 4)
      (pPos pNeg : Fin 1 → EuclideanSpace ℝ (Fin 2)) (K : Hyperplane 2) (r : ℝ),
      0 < r ∧
      (∀ i, pPos i ∈ interior Ω.carrier) ∧
      (∀ j, pNeg j ∈ interior Ω.carrier) ∧
      (∀ l : Fin 4, ∀ t : Fin 2, IsBBitRat 3 ((Ω.planes l).normal t)) ∧
      (∀ l : Fin 4, IsBBitRat 3 (Ω.planes l).offset) ∧
      (∀ i : Fin 1, ∀ t : Fin 2, IsBBitRat 3 (pPos i t)) ∧
      (∀ j : Fin 1, ∀ t : Fin 2, IsBBitRat 3 (pNeg j t)) ∧
      AchievesMargin Ω pPos pNeg K r ∧
      RepairedDualLPFeasible Ω pPos pNeg 0 0 r ∧
      (∃ w c, SoftMarginFeasible Ω pPos pNeg r w c 0 0) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he0 : e0 ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h; simp [e0] at this
  have he1 : e1 ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h; simp [e1] at this
  let planes : Fin 4 → Hyperplane 2 :=
    ![⟨e0, 0, he0⟩, ⟨-e0, 1, neg_ne_zero.mpr he0⟩,
      ⟨e1, 0, he1⟩, ⟨-e1, 1, neg_ne_zero.mpr he1⟩]
  have heval0 (x : EuclideanSpace ℝ (Fin 2)) : (planes 0).eval x = x 0 := by
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]
    simp [planes, e0, dotProduct, Fin.sum_univ_two]
  have heval1 (x : EuclideanSpace ℝ (Fin 2)) : (planes 1).eval x = 1 - x 0 := by
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]
    simp [planes, e0, dotProduct, Fin.sum_univ_two]; ring
  have heval2 (x : EuclideanSpace ℝ (Fin 2)) : (planes 2).eval x = x 1 := by
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]
    simp [planes, e1, dotProduct, Fin.sum_univ_two]
  have heval3 (x : EuclideanSpace ℝ (Fin 2)) : (planes 3).eval x = 1 - x 1 := by
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]
    simp [planes, e1, dotProduct, Fin.sum_univ_two]; ring
  let pP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 2]
  let pN : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 2]
  have hmem_open (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ ⋂ l : Fin 4, (planes l).posHalfSpace ↔
        0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by
    rw [mem_iInter]
    constructor
    · intro h
      have h0 := (planes 0).mem_posHalfSpace_iff.mp (h 0); rw [heval0] at h0
      have h1 := (planes 1).mem_posHalfSpace_iff.mp (h 1); rw [heval1] at h1
      have h2 := (planes 2).mem_posHalfSpace_iff.mp (h 2); rw [heval2] at h2
      have h3 := (planes 3).mem_posHalfSpace_iff.mp (h 3); rw [heval3] at h3
      exact ⟨h0, by linarith, h2, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩ l
      rw [(planes l).mem_posHalfSpace_iff]
      fin_cases l
      · change 0 < (planes 0).eval x; rw [heval0]; exact h0
      · change 0 < (planes 1).eval x; rw [heval1]; linarith
      · change 0 < (planes 2).eval x; rw [heval2]; exact h2
      · change 0 < (planes 3).eval x; rw [heval3]; linarith
  have hpP_open : pP ∈ ⋂ l : Fin 4, (planes l).posHalfSpace := by
    rw [hmem_open]; norm_num [pP]
  have hpN_open : pN ∈ ⋂ l : Fin 4, (planes l).posHalfSpace := by
    rw [hmem_open]; norm_num [pN]
  have hbdd : Bornology.IsBounded (closure (⋂ l : Fin 4, (planes l).posHalfSpace)) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    obtain ⟨h0, h1, h2, h3⟩ := (hmem_open x).mp hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ t : Fin 2, ‖x t‖ ^ 2 ≤ 4 := by
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith
    calc √(∑ t : Fin 2, ‖x t‖ ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  let Ω : PolytopeDomain 2 4 := ⟨planes, ⟨pP, hpP_open⟩, hbdd⟩
  have hpP_int : pP ∈ interior Ω.carrier := by
    rw [Ω.mem_interior_carrier_iff]
    intro l; exact (planes l).mem_posHalfSpace_iff.mp ((mem_iInter.mp hpP_open) l)
  have hpN_int : pN ∈ interior Ω.carrier := by
    rw [Ω.mem_interior_carrier_iff]
    intro l; exact (planes l).mem_posHalfSpace_iff.mp ((mem_iInter.mp hpN_open) l)
  -- Separating hyperplane `K : x_0 - 1/2 = 0` achieves margin `r = (1/2) * log 3 > 0`.
  let K : Hyperplane 2 := ⟨e0, -(1 / 2), he0⟩
  have hK_eval (x : EuclideanSpace ℝ (Fin 2)) : K.eval x = x 0 - 1 / 2 := by
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]
    simp [K, e0, dotProduct, Fin.sum_univ_two]; ring
  set r : ℝ := (1 / 2) * Real.log 3
  have hr_pos : 0 < r := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hKsep : IsStrictlySeparating (fun _ : Fin 1 => pP) (fun _ : Fin 1 => pN) K := by
    refine ⟨fun _ => K.mem_posHalfSpace_iff.mpr ?_, fun _ => K.mem_negHalfSpace_iff.mpr ?_⟩
    · rw [hK_eval]; norm_num [pP]
    · rw [hK_eval]; norm_num [pN]
  have hmargin : AchievesMargin Ω (fun _ : Fin 1 => pP) (fun _ : Fin 1 => pN) K r := by
    refine ⟨hKsep, fun _ => ?_, fun _ => ?_⟩
    · obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
        exists_crossing_on_segment Ω hpP_int hpN_int (hKsep.1 0) (hKsep.2 0)
      refine Ω.le_hilbertDistToHyperplane ⟨_, hzK, hz⟩ fun x ⟨hxK, hx⟩ => ?_
      rw [Ω.hilbertDist_comm, Ω.hilbertDist_eq_birkhoff_eval (by norm_num) hpP_int hx]
      have hx0 : x 0 = 1 / 2 := by
        have := K.mem_zeroSet_iff.mp hxK; rw [hK_eval] at this; linarith
      have hle := Finset.le_sup' (f := fun jk : Fin 4 × Fin 4 =>
        Real.log (((Ω.planes jk.1).eval pP / (Ω.planes jk.1).eval x) *
          ((Ω.planes jk.2).eval x / (Ω.planes jk.2).eval pP)))
        (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
      have hval : ((Ω.planes 0).eval pP / (Ω.planes 0).eval x) *
          ((Ω.planes 1).eval x / (Ω.planes 1).eval pP) = 3 := by
        change ((planes 0).eval pP / (planes 0).eval x) *
          ((planes 1).eval x / (planes 1).eval pP) = 3
        rw [heval0, heval0, heval1, heval1, hx0]
        norm_num [pP]
      rw [hval] at hle
      simp only [r]; linarith
    · obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
        exists_crossing_on_segment Ω hpP_int hpN_int (hKsep.1 0) (hKsep.2 0)
      refine Ω.le_hilbertDistToHyperplane ⟨_, hzK, hz⟩ fun x ⟨hxK, hx⟩ => ?_
      rw [Ω.hilbertDist_comm, Ω.hilbertDist_eq_birkhoff_eval (by norm_num) hpN_int hx]
      have hx0 : x 0 = 1 / 2 := by
        have := K.mem_zeroSet_iff.mp hxK; rw [hK_eval] at this; linarith
      have hle := Finset.le_sup' (f := fun jk : Fin 4 × Fin 4 =>
        Real.log (((Ω.planes jk.1).eval pN / (Ω.planes jk.1).eval x) *
          ((Ω.planes jk.2).eval x / (Ω.planes jk.2).eval pN)))
        (Finset.mem_univ ((1 : Fin 4), (0 : Fin 4)))
      have hval : ((Ω.planes 1).eval pN / (Ω.planes 1).eval x) *
          ((Ω.planes 0).eval x / (Ω.planes 0).eval pN) = 3 := by
        change ((planes 1).eval pN / (planes 1).eval x) *
          ((planes 0).eval x / (planes 0).eval pN) = 3
        rw [heval0, heval0, heval1, heval1, hx0]
        norm_num [pN]
      rw [hval] at hle
      simp only [r]; linarith
  have hdual : RepairedDualLPFeasible Ω (fun _ : Fin 1 => pP) (fun _ : Fin 1 => pN) 0 0 r :=
    (repairedDualLPFeasible_iff_exists_achievesMargin Ω (by norm_num)
      (fun _ => hpP_int) (fun _ => hpN_int) 0 0 hr_pos).mpr ⟨K, hmargin⟩
  have hsoft : ∃ w c,
    SoftMarginFeasible Ω (fun _ : Fin 1 => pP) (fun _ : Fin 1 => pN) r w c 0 0 := by
    obtain ⟨w, c, _, hS⟩ := (softMarginFeasible_zero_slack_iff Ω _ _ 0 0 r).mp hdual
    exact ⟨w, c, hS⟩
  have hb3 (num : ℤ) (den : ℤ) (hn : |num| ≤ 8) (hd1 : 1 ≤ den) (hd2 : den ≤ 8) :
      IsBBitRat 3 ((num : ℝ) / (den : ℝ)) :=
    ⟨num, den, by norm_num; exact hn, by rw [abs_of_nonneg (by omega)]; exact hd1,
      by rw [abs_of_nonneg (by omega)]; norm_num; exact hd2, rfl⟩
  refine ⟨Ω, fun _ => pP, fun _ => pN, K, r, hr_pos, fun _ => hpP_int, fun _ => hpN_int,
    ?_, ?_, ?_, ?_, hmargin, hdual, hsoft⟩
  · intro l t
    fin_cases l <;> fin_cases t <;>
      first
      | (simpa [Ω, planes, e0, e1] using hb3 1 1 (by norm_num) (by norm_num) (by norm_num))
      | (simpa [Ω, planes, e0, e1] using hb3 (-1) 1 (by norm_num) (by norm_num) (by norm_num))
      | (simpa [Ω, planes, e0, e1] using hb3 0 1 (by norm_num) (by norm_num) (by norm_num))
  · intro l
    fin_cases l <;>
      first
      | (simpa [Ω, planes] using hb3 0 1 (by norm_num) (by norm_num) (by norm_num))
      | (simpa [Ω, planes] using hb3 1 1 (by norm_num) (by norm_num) (by norm_num))
  · intro _ t
    fin_cases t
    · simpa [pP] using hb3 3 4 (by norm_num) (by norm_num) (by norm_num)
    · simpa [pP] using hb3 1 2 (by norm_num) (by norm_num) (by norm_num)
  · intro _ t
    fin_cases t
    · simpa [pN] using hb3 1 4 (by norm_num) (by norm_num) (by norm_num)
    · simpa [pN] using hb3 1 2 (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2601_13410
