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

public import Papers.arxiv_2601_13410.MainTheorem
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Funk Metric SVM Counterpart (Remark 3.3 `LP-funk`)

Establishes the Funk metric counterpart of Theorem 1.1 (Remark 3.3 `LP-funk` of `arXiv:2601.13410`):
a sharp `O(d B)` margin upper bound (`max_funk_margin_bound`), exact integer-LP equivalence for
`buildFunkLP` (`buildFunkLP_feasible_iff`, `buildFunkLP_sol_achievesFunkMargin`), correctness of
`funkSVMAlg` (`funkSVMAlg_correct`), and the full `O(poly(n, m, d, B, log(1/ε)))` multi-tape Turing
machine theorem (`thm_funk_main_result`), all unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2601_13410.max_funk_margin_bound`: `O(d B)` Funk margin upper bound.
* `Papers.arxiv_2601_13410.buildFunkLP_feasible_iff`,
  `Papers.arxiv_2601_13410.buildFunkLP_sol_achievesFunkMargin`: exact LP equivalence.
* `Papers.arxiv_2601_13410.funkSVMAlg_correct`,
  `Papers.arxiv_2601_13410.thm_funk_main_result`: Remark 3.3 (`LP-funk`) main theorem.
-/

public section

namespace Papers.arxiv_2601_13410

open Cslib Cslib.Complexity Cslib.LinearAlgebra Finset Matrix Set Turing.MultiTapeTM
open scoped RealInnerProductSpace

variable {d m nPos nNeg : ℕ}

/-! ### Part 5: Funk Metric Counterpart (Remark 3.3 `LP-funk`) -/

/-- Repaired upper bound on Funk margin for `B`-bit rational inputs:
`γ ≤ log (d + 1) + (2 d + 3) B log 2`. -/
theorem max_funk_margin_bound (Ω : PolytopeDomain d m) (hm : 0 < m)
    {B : ℕ} {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)}
    {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    (hPlanes_w : ∀ l : Fin m, ∀ t : Fin d, IsBBitRat B ((Ω.planes l).normal t))
    (hPlanes_c : ∀ l : Fin m, IsBBitRat B (Ω.planes l).offset)
    (hPos_rat : ∀ i : Fin nPos, ∀ t : Fin d, IsBBitRat B (pPos i t))
    (hNeg_rat : ∀ j : Fin nNeg, ∀ t : Fin d, IsBBitRat B (pNeg j t))
    {K : Hyperplane d} {γ : ℝ} (hγ : AchievesFunkMargin Ω pPos pNeg K γ) :
    γ ≤ Real.log (d + 1 : ℝ) + (2 * d + 3 : ℝ) * (B : ℝ) * Real.log 2 := by
  let i₀ : Fin nPos := ⟨0, hnPos⟩
  let j₀ : Fin nNeg := ⟨0, hnNeg⟩
  obtain ⟨t, ht0, ht1, hzK, hz⟩ :=
    exists_crossing_on_segment Ω (hPos i₀) (hNeg j₀) (hγ.1.1 i₀) (hγ.1.2 j₀)
  set z := (1 - t) • pPos i₀ + t • pNeg j₀
  have hle_z : γ ≤ Ω.funkDist (pPos i₀) z :=
    (hγ.2.1 i₀).trans (Ω.funkDistToHyperplane_le hm (hPos i₀) hzK hz)
  rw [Ω.funkDist_eq_birkhoff_eval hm (hPos i₀) hz] at hle_z
  refine hle_z.trans (Finset.sup'_le _ _ fun k _ => ?_)
  have hp : 0 < (Ω.planes k).eval (pPos i₀) := (Ω.mem_interior_carrier_iff.mp (hPos i₀)) k
  have hq : 0 < (Ω.planes k).eval (pNeg j₀) := (Ω.mem_interior_carrier_iff.mp (hNeg j₀)) k
  have hz_pos : 0 < (Ω.planes k).eval z := (Ω.mem_interior_carrier_iff.mp hz) k
  have hconv : (Ω.planes k).eval z =
      (1 - t) * (Ω.planes k).eval (pPos i₀) + t * (Ω.planes k).eval (pNeg j₀) :=
    (Ω.planes k).eval_convexCombo (pPos i₀) (pNeg j₀) (1 - t) t (by ring)
  have hmin_le : min ((Ω.planes k).eval (pPos i₀)) ((Ω.planes k).eval (pNeg j₀)) ≤
      (Ω.planes k).eval z := by
    rw [hconv]
    have h1 := min_le_left ((Ω.planes k).eval (pPos i₀)) ((Ω.planes k).eval (pNeg j₀))
    have h2 := min_le_right ((Ω.planes k).eval (pPos i₀)) ((Ω.planes k).eval (pNeg j₀))
    nlinarith
  have hbp := (bBitRat_eval_bounds (hPlanes_w k) (hPlanes_c k) (hPos_rat i₀) hp).2
  have hbq := (bBitRat_eval_bounds (hPlanes_w k) (hPlanes_c k) (hNeg_rat j₀) hq).1
  have hratio : (Ω.planes k).eval (pPos i₀) / (Ω.planes k).eval z ≤
      (d + 1 : ℝ) * (2 : ℝ) ^ ((2 * d + 3) * B) := by
    by_cases hcmp : (Ω.planes k).eval (pPos i₀) ≤ (Ω.planes k).eval (pNeg j₀)
    · have h1 : (Ω.planes k).eval (pPos i₀) ≤ (Ω.planes k).eval z := by
        rwa [min_eq_left hcmp] at hmin_le
      have h2 : (Ω.planes k).eval (pPos i₀) / (Ω.planes k).eval z ≤ 1 := (div_le_one hz_pos).mpr h1
      have h3 : (1 : ℝ) ≤ (d + 1 : ℝ) * (2 : ℝ) ^ ((2 * d + 3) * B) := by
        have : (1 : ℝ) ≤ d + 1 := by linarith [show (0 : ℝ) ≤ d by positivity]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * d + 3) * B) := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    · push Not at hcmp
      have h1 : (Ω.planes k).eval (pNeg j₀) ≤ (Ω.planes k).eval z := by
        rwa [min_eq_right hcmp.le] at hmin_le
      have hdiv : (Ω.planes k).eval (pPos i₀) / (Ω.planes k).eval z ≤
          (Ω.planes k).eval (pPos i₀) / (Ω.planes k).eval (pNeg j₀) :=
        div_le_div_of_nonneg_left hp.le hq h1
      refine hdiv.trans ?_
      rw [div_le_iff₀ hq]
      have hinv : 1 ≤ (2 : ℝ) ^ ((2 * d + 1) * B) * (Ω.planes k).eval (pNeg j₀) := by
        linarith [(inv_le_iff_one_le_mul₀ (by positivity)).mp hbq]
      calc (Ω.planes k).eval (pPos i₀) ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) := hbp
        _ = (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * 1 := (mul_one _).symm
        _ ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) *
              ((2 : ℝ) ^ ((2 * d + 1) * B) * (Ω.planes k).eval (pNeg j₀)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (d + 1 : ℝ) * ((2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B)) *
              (Ω.planes k).eval (pNeg j₀) := by ring
        _ = (d + 1 : ℝ) * (2 : ℝ) ^ ((2 * d + 3) * B) * (Ω.planes k).eval (pNeg j₀) := by
            rw [← pow_add, show 2 * B + (2 * d + 1) * B = (2 * d + 3) * B by ring]
  calc Real.log ((Ω.planes k).eval (pPos i₀) / (Ω.planes k).eval z)
      ≤ Real.log ((d + 1 : ℝ) * (2 : ℝ) ^ ((2 * d + 3) * B)) :=
        Real.log_le_log (div_pos hp hz_pos) hratio
    _ = Real.log (d + 1 : ℝ) + (2 * d + 3 : ℝ) * (B : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring

/-- Helper: real-solution characterization of `buildFunkLP I ρ` at `e^r = ρ`. -/
private theorem buildFunkLP_sat_iff {I : HilbertSVMInput} {Ω : PolytopeDomain d m}
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) {ρ : ℚ} {r : ℝ} (hρ : Real.exp r = (ρ : ℝ))
    (x : ℕ → ℝ) :
    (∀ c ∈ buildFunkLP I ρ,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
    (let w : Fin d → ℝ := fun t => x t.val
     let cVal : ℝ := x d
     w ⬝ᵥ ((pPos ⟨0, hnPos⟩).ofLp - (pNeg ⟨0, hnNeg⟩).ofLp) = 1 ∧
     (∀ (i : Fin nPos) (j : Fin m), 0 ≤ x (d + 1 + i.val * m + j.val)) ∧
     (∀ (i : Fin nNeg) (j : Fin m), 0 ≤ x (d + 1 + (nPos + i.val) * m + j.val)) ∧
     (∀ i : Fin nPos,
       let y : Fin m → ℝ := fun j => (ρ : ℝ) * x (d + 1 + i.val * m + j.val)
       y ᵥ* funkBallMatrix Ω = w ∧ funkBallVec Ω (pPos i) r ⬝ᵥ y ≤ cVal) ∧
     (∀ i : Fin nNeg,
       let y : Fin m → ℝ := fun j => (ρ : ℝ) * x (d + 1 + (nPos + i.val) * m + j.val)
       y ᵥ* funkBallMatrix Ω = -w ∧ funkBallVec Ω (pNeg i) r ⬝ᵥ y ≤ -cVal)) := by
  have hrep' := hrep
  obtain ⟨hd_eq, hm_eq, hnP_eq, hnN_eq, hw_eq, hc_eq, hP_eq, hN_eq⟩ := hrep
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := hρ ▸ Real.exp_pos r
  have hexp_neg_mul : Real.exp (-r) * (ρ : ℝ) = 1 := by
    rw [← hρ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [buildFunkLP_eq_append]
  simp only [hd_eq, hm_eq, hnP_eq, hnN_eq, List.mem_append]
  have hnorm_iff :
      (∀ c ∈ clearRatEq ((List.range d).map fun t =>
        (I.posPoints.getD 0 []).getD t 0 - (I.negPoints.getD 0 []).getD t 0) 1,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
      (fun t : Fin d => x t.val) ⬝ᵥ ((pPos ⟨0, hnPos⟩).ofLp - (pNeg ⟨0, hnNeg⟩).ofLp) = 1 := by
    rw [clearRatEq_iff]
    simp only [List.length_map, List.length_range, Rat.cast_one]
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [dotProduct, Pi.sub_apply]
    have hsum : ∑ t : Fin d,
        ((((List.range d).map fun t =>
          (I.posPoints.getD 0 []).getD t 0 - (I.negPoints.getD 0 []).getD t 0).getD t.val 0) : ℝ) *
          x t.val =
        ∑ t : Fin d, x t.val * (pPos ⟨0, hnPos⟩ t - pNeg ⟨0, hnNeg⟩ t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_map, List.getElem_range,
        Rat.cast_sub, hP_eq ⟨0, hnPos⟩ t, hN_eq ⟨0, hnNeg⟩ t, mul_comm]
    rw [hsum]
  have hnonneg_iff :
      (∀ idx < (nPos + nNeg) * m,
        ∑ j ∈ Finset.range (unitIntVec (d + 1 + (nPos + nNeg) * m) (d + 1 + idx) (-1)).length,
          ((unitIntVec (d + 1 + (nPos + nNeg) * m) (d + 1 + idx) (-1)).getD j 0 : ℝ) * x j ≤ 0) ↔
      (∀ (i : Fin nPos) (j : Fin m), 0 ≤ x (d + 1 + i.val * m + j.val)) ∧
      (∀ (i : Fin nNeg) (j : Fin m), 0 ≤ x (d + 1 + (nPos + i.val) * m + j.val)) := by
    have hunit (idx : ℕ) (hidx : idx < (nPos + nNeg) * m) :
        ∑ j ∈ Finset.range (unitIntVec (d + 1 + (nPos + nNeg) * m) (d + 1 + idx) (-1)).length,
          ((unitIntVec (d + 1 + (nPos + nNeg) * m) (d + 1 + idx) (-1)).getD j 0 : ℝ) * x j =
          -x (d + 1 + idx) := by
      rw [unitIntVec_length, Finset.sum_eq_single (d + 1 + idx)]
      · rw [unitIntVec_getD]; simp [(by omega : d + 1 + idx < d + 1 + (nPos + nNeg) * m)]
      · intro b hb hne
        rw [unitIntVec_getD]; simp [Finset.mem_range.mp hb, hne]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    constructor
    · intro h
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · have hidx : i.val * m + j.val < (nPos + nNeg) * m := by
          have : i.val * m + j.val < (i.val + 1) * m := by nlinarith [j.isLt]
          exact this.trans_le (Nat.mul_le_mul_right _ (by omega))
        have h1 := h (i.val * m + j.val) hidx
        rw [hunit _ hidx, ← add_assoc] at h1; linarith
      · have hidx : (nPos + i.val) * m + j.val < (nPos + nNeg) * m := by
          have : (nPos + i.val) * m + j.val < (nPos + i.val + 1) * m := by nlinarith [j.isLt]
          exact this.trans_le (Nat.mul_le_mul_right _ (by omega))
        have h1 := h ((nPos + i.val) * m + j.val) hidx
        rw [hunit _ hidx, ← add_assoc] at h1; linarith
    · rintro ⟨hP, hN⟩ idx hidx
      rw [hunit idx hidx]
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hidx; simp at hidx
      set q := idx / m
      set jVal := idx % m
      have hj_lt : jVal < m := Nat.mod_lt idx hm_pos
      have hq_lt : q < nPos + nNeg := Nat.div_lt_of_lt_mul (by linarith)
      have hdecomp : idx = q * m + jVal := by
        have h1 : m * q + jVal = idx := Nat.div_add_mod idx m
        rw [mul_comm] at h1; exact h1.symm
      rw [hdecomp, ← add_assoc]
      by_cases hqP : q < nPos
      · linarith [hP ⟨q, hqP⟩ ⟨jVal, hj_lt⟩]
      · have hqN : q - nPos < nNeg := by omega
        have hsub : nPos + (q - nPos) = q := by omega
        have h1 := hN ⟨q - nPos, hqN⟩ ⟨jVal, hj_lt⟩
        rw [hsub] at h1; linarith
  have hblock_eval (wCoeff : Option (Fin d × ℚ)) (cCoeff : ℚ) (padLen : ℕ) (f : ℕ → ℚ) :
      let wPart : List ℚ := match wCoeff with
        | none => (List.range d).map (fun _ => (0 : ℚ))
        | some (t, sgn) => (List.range d).map fun col => if col == t.val then sgn else 0
      let padLeft : List ℚ := (List.range padLen).map (fun _ => (0 : ℚ))
      let yBlock : List ℚ := (List.range m).map f
      let row := wPart ++ cCoeff :: (padLeft ++ yBlock)
      ∑ idx ∈ Finset.range row.length, (row.getD idx 0 : ℝ) * x idx =
        (match wCoeff with | none => 0 | some (t, sgn) => (sgn : ℝ) * x t.val) +
        (cCoeff : ℝ) * x d +
        ∑ j : Fin m, (f j.val : ℝ) * x (d + 1 + padLen + j.val) := by
    intro wPart padLeft yBlock row
    have hw_len : wPart.length = d := by cases wCoeff <;> simp [wPart]
    have hpad_len : padLeft.length = padLen := by simp [padLeft]
    rw [show row = wPart ++ cCoeff :: (padLeft ++ yBlock) from rfl,
      sum_range_append, hw_len, sum_range_cons, sum_range_append, hpad_len]
    have hpad_zero : ∑ j ∈ Finset.range padLen, (padLeft.getD j 0 : ℝ) * x (d + (j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [padLeft]
      rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hj]), List.getElem_map]
      simp
    have hy_eq : ∑ j ∈ Finset.range yBlock.length,
        (yBlock.getD j 0 : ℝ) * x (d + (padLen + j + 1)) =
        ∑ j : Fin m, (f j.val : ℝ) * x (d + 1 + padLen + j.val) := by
      simp only [yBlock, List.length_map, List.length_range]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
      congr 2; omega
    have hw_eval : ∑ j ∈ Finset.range d, (wPart.getD j 0 : ℝ) * x j =
        match wCoeff with | none => 0 | some (t, sgn) => (sgn : ℝ) * x t.val := by
      cases wCoeff with
      | none =>
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [wPart]
        rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hj]), List.getElem_map]
        simp
      | some ts =>
        rcases ts with ⟨t, sgn⟩
        rw [Finset.sum_eq_single t.val]
        · simp only [wPart]
          rw [List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_map, List.getElem_range]
          simp
        · intro b hb hne
          simp only [wPart]
          rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hb]), List.getElem_map,
            List.getElem_range]
          simp [hne]
        · intro h; exact (h (Finset.mem_range.mpr t.isLt)).elim
    rw [hw_eval, hpad_zero, zero_add, add_zero, hy_eq]; ring
  have hpoint_block (p : EuclideanSpace ℝ (Fin d)) (pt : List ℚ)
      (hpt : ∀ t : Fin d, (pt.getD t.val 0 : ℝ) = p t) (padLen : ℕ) (sgn : ℚ) :
      let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) pt
      let padLeft := (List.range padLen).map (fun _ => (0 : ℚ))
      let normalEqs := ((List.range d).map fun t =>
        let wPart := (List.range d).map fun col => if col == t then sgn else 0
        let yBlock := (List.range m).map fun j => ρ * (I.hyperplanes.getD j ([], 0)).1.getD t 0
        clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
      let offsetIneq :=
        let wPart := (List.range d).map (fun _ => (0 : ℚ))
        let yBlock := (List.range m).map fun j =>
          ρ * (I.hyperplanes.getD j ([], 0)).2 - evals.getD j 0
        clearRatIneq (wPart ++ sgn :: (padLeft ++ yBlock)) 0
      (∀ c ∈ offsetIneq :: normalEqs,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
      (fun j : Fin m => (ρ : ℝ) * x (d + 1 + padLen + j.val)) ᵥ* funkBallMatrix Ω =
        (-(sgn : ℝ)) • (fun t : Fin d => x t.val) ∧
      funkBallVec Ω p r ⬝ᵥ (fun j : Fin m => (ρ : ℝ) * x (d + 1 + padLen + j.val)) ≤
        (-(sgn : ℝ)) * x d := by
    intro evals padLeft normalEqs offsetIneq
    have hev (j : Fin m) : (evals.getD j.val 0 : ℝ) = (Ω.planes j).eval p := by
      simp only [evals]
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
      have hrat := ratEval_eq_eval hrep' j hpt
      rwa [hd_eq] at hrat
    have hoff_iff :
        (∑ j ∈ Finset.range offsetIneq.coeffs.length,
          (offsetIneq.coeffs.getD j 0 : ℝ) * x j ≤ (offsetIneq.bound : ℝ)) ↔
        funkBallVec Ω p r ⬝ᵥ (fun j : Fin m => (ρ : ℝ) * x (d + 1 + padLen + j.val)) ≤
          (-(sgn : ℝ)) * x d := by
      rw [clearRatIneq_le_iff, hblock_eval none sgn padLen]
      simp only [zero_add, Rat.cast_zero]
      have hsum_eq : ∑ j : Fin m,
          ((ρ * (I.hyperplanes.getD j.val ([], 0)).2 - evals.getD j.val 0 : ℚ) : ℝ) *
            x (d + 1 + padLen + j.val) =
          funkBallVec Ω p r ⬝ᵥ (fun j : Fin m => (ρ : ℝ) * x (d + 1 + padLen + j.val)) := by
        simp only [dotProduct, funkBallVec_apply, PolytopeDomain.funkBallOffset_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Rat.cast_sub, Rat.cast_mul, hc_eq j, hev j]
        calc ((ρ : ℝ) * (Ω.planes j).offset - (Ω.planes j).eval p) * x (d + 1 + padLen + j.val)
            = ((Ω.planes j).offset * (ρ : ℝ) -
                (Real.exp (-r) * (ρ : ℝ)) * (Ω.planes j).eval p) * x (d + 1 + padLen + j.val) := by
              rw [hexp_neg_mul, one_mul, mul_comm (ρ : ℝ)]
          _ = ((Ω.planes j).offset - Real.exp (-r) * (Ω.planes j).eval p) *
                ((ρ : ℝ) * x (d + 1 + padLen + j.val)) := by ring
      rw [hsum_eq]
      constructor <;> intro h <;> linarith
    have hnorm_eqs_iff :
        (∀ c ∈ normalEqs,
          ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
        (fun j : Fin m => (ρ : ℝ) * x (d + 1 + padLen + j.val)) ᵥ* funkBallMatrix Ω =
          (-(sgn : ℝ)) • (fun t : Fin d => x t.val) := by
      simp only [normalEqs, List.mem_flatten, List.mem_map, List.mem_range]
      have hsum_t (t : Fin d) :
          ∑ j : Fin m,
            ((ρ * (I.hyperplanes.getD j.val ([], 0)).1.getD t.val 0 : ℚ) : ℝ) *
              x (d + 1 + padLen + j.val) =
          ((fun j : Fin m => (ρ : ℝ) * x (d + 1 + padLen + j.val)) ᵥ* funkBallMatrix Ω) t := by
        simp only [vecMul, dotProduct, funkBallMatrix_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Rat.cast_mul, hw_eq j t]; ring
      constructor
      · intro h
        funext t
        have ht : ∀ c ∈ clearRatEq _ 0,
            ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) :=
          fun c hc => h c ⟨_, ⟨t.val, t.isLt, rfl⟩, hc⟩
        rw [clearRatEq_iff, hblock_eval (some (t, sgn)) 0 padLen] at ht
        simp only [Rat.cast_zero, zero_mul, add_zero] at ht
        rw [hsum_t t] at ht
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      · intro h c ⟨_, ⟨tVal, htVal, rfl⟩, hc⟩
        have hteq := congrFun h ⟨tVal, htVal⟩
        simp only [Pi.smul_apply, smul_eq_mul] at hteq
        refine (clearRatEq_iff _ 0 x).mpr ?_ c hc
        rw [hblock_eval (some (⟨tVal, htVal⟩, sgn)) 0 padLen]
        simp only [Rat.cast_zero, zero_mul, add_zero]
        rw [hsum_t ⟨tVal, htVal⟩, hteq]; linarith
    rw [List.forall_mem_cons, hoff_iff, hnorm_eqs_iff, and_comm]
  have hnonneg2 : (∀ c ∈ (List.range ((nPos + nNeg) * m)).map
      (fun idx => LinearInequality.mk
        (unitIntVec (d + 1 + (nPos + nNeg) * m) (d + 1 + idx) (-1)) 0),
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)) ↔
      (∀ (i : Fin nPos) (j : Fin m), 0 ≤ x (d + 1 + i.val * m + j.val)) ∧
      (∀ (i : Fin nNeg) (j : Fin m), 0 ≤ x (d + 1 + (nPos + i.val) * m + j.val)) := by
    rw [← hnonneg_iff]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Int.cast_zero]
  conv_lhs => simp only [or_imp, forall_and, hnorm_iff, hnonneg2]
  constructor
  · rintro ⟨⟨⟨h1, h2a, h2b⟩, h3⟩, h4⟩
    refine ⟨h1, h2a, h2b, fun i => ?_, fun i => ?_⟩
    · have hi := (hpoint_block (pPos i) (I.posPoints.getD i.val []) (hP_eq i) (i.val * m) (-1)).mp
        fun c hc => h3 c (List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩, hc⟩)
      simpa only [Rat.cast_neg, Rat.cast_one, neg_neg, one_smul, one_mul] using hi
    · have hi := (hpoint_block (pNeg i) (I.negPoints.getD i.val []) (hN_eq i)
        ((nPos + i.val) * m) 1).mp fun c hc => h4 c (List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩, hc⟩)
      simpa only [Rat.cast_one, neg_one_smul, neg_one_mul] using hi
  · rintro ⟨h1, h2a, h2b, h3, h4⟩
    refine ⟨⟨⟨h1, h2a, h2b⟩, fun c hc => ?_⟩, fun c hc => ?_⟩
    · obtain ⟨_, hmem, hc⟩ := List.mem_flatten.mp hc
      obtain ⟨iVal, hiVal, rfl⟩ := List.mem_map.mp hmem
      have hiLt : iVal < nPos := List.mem_range.mp hiVal
      have hi := (hpoint_block (pPos ⟨iVal, hiLt⟩) (I.posPoints.getD iVal [])
        (hP_eq ⟨iVal, hiLt⟩) (iVal * m) (-1)).mpr
        (by simpa only [Rat.cast_neg, Rat.cast_one, neg_neg, one_smul, one_mul] using
          h3 ⟨iVal, hiLt⟩)
      exact hi c hc
    · obtain ⟨_, hmem, hc⟩ := List.mem_flatten.mp hc
      obtain ⟨iVal, hiVal, rfl⟩ := List.mem_map.mp hmem
      have hiLt : iVal < nNeg := List.mem_range.mp hiVal
      have hi := (hpoint_block (pNeg ⟨iVal, hiLt⟩) (I.negPoints.getD iVal [])
        (hN_eq ⟨iVal, hiLt⟩) ((nPos + iVal) * m) 1).mpr
        (by simpa only [Rat.cast_one, neg_one_smul, neg_one_mul] using h4 ⟨iVal, hiLt⟩)
      exact hi c hc

/-- Helper: coefficient length bound for `buildFunkLP I ρ`. -/
private theorem buildFunkLP_coeffs_length_le (I : HilbertSVMInput) (ρ : ℚ) :
    let numVars := I.dim + 1 + (I.posPoints.length + I.negPoints.length) * I.hyperplanes.length
    ∀ c ∈ buildFunkLP I ρ, c.coeffs.length ≤ numVars := by
  intro numVars c hc
  rw [buildFunkLP_eq_append] at hc
  simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_range] at hc
  rcases hc with ((hc | ⟨idx, _, rfl⟩) | ⟨_, ⟨i, hi, rfl⟩, hc⟩) | ⟨_, ⟨i, hi, rfl⟩, hc⟩
  · rw [clearRatEq_coeffs_length hc]; simp [numVars]; omega
  · rw [unitIntVec_length]
  · simp only [List.mem_cons, List.mem_flatten, List.mem_map, List.mem_range] at hc
    rcases hc with rfl | ⟨_, ⟨t, _, rfl⟩, hc⟩
    · rw [clearRatIneq_coeffs_length]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range, numVars]
      have hle : (i + 1) * I.hyperplanes.length ≤
          (I.posPoints.length + I.negPoints.length) * I.hyperplanes.length :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    · rw [clearRatEq_coeffs_length hc]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range, numVars]
      have hle : (i + 1) * I.hyperplanes.length ≤
          (I.posPoints.length + I.negPoints.length) * I.hyperplanes.length :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
  · simp only [List.mem_cons, List.mem_flatten, List.mem_map, List.mem_range] at hc
    rcases hc with rfl | ⟨_, ⟨t, _, rfl⟩, hc⟩
    · rw [clearRatIneq_coeffs_length]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range, numVars]
      have hle : (I.posPoints.length + i + 1) * I.hyperplanes.length ≤
          (I.posPoints.length + I.negPoints.length) * I.hyperplanes.length :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    · rw [clearRatEq_coeffs_length hc]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_range, numVars]
      have hle : (I.posPoints.length + i + 1) * I.hyperplanes.length ≤
          (I.posPoints.length + I.negPoints.length) * I.hyperplanes.length :=
        Nat.mul_le_mul_right _ (by omega)
      linarith

/-- **Exact LP equivalence for `buildFunkLP` (Remark 3.3 `LP-funk`)**:
for `ρ > 1` and `r = log ρ > 0`, `buildFunkLP I ρ ∈ LPFeasibility ↔ ∃ K, AchievesFunkMargin Ω pPos
pNeg K r`. -/
theorem buildFunkLP_feasible_iff {I : HilbertSVMInput} {Ω : PolytopeDomain d m} (hm : 0 < m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    {ρ : ℚ} (hρ1 : 1 < ρ) :
    buildFunkLP I ρ ∈ LPFeasibility ↔
      ∃ K : Hyperplane d, AchievesFunkMargin Ω pPos pNeg K (Real.log (ρ : ℝ)) := by
  set r : ℝ := Real.log (ρ : ℝ)
  have hρR : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hr_pos : 0 < r := Real.log_pos hρR
  have hexp : Real.exp r = (ρ : ℝ) := Real.exp_log hρ_pos
  rw [← repairedFunkDualLPFeasible_iff_exists_funkMargin Ω hm hPos hNeg ⟨0, hnPos⟩ ⟨0,
    hnNeg⟩ hr_pos]
  set N := d + 1 + (nPos + nNeg) * m
  have hlen : ∀ c ∈ buildFunkLP I ρ, c.coeffs.length ≤ N := by
    have h := buildFunkLP_coeffs_length_le I ρ
    simpa only [hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1] using h
  rw [mem_LPFeasibility_iff_exists_real hlen]
  constructor
  · rintro ⟨xFin, hx⟩
    let x : ℕ → ℝ := fun idx => if h : idx < N then xFin ⟨idx, h⟩ else 0
    have hx' : ∀ c ∈ buildFunkLP I ρ,
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
      intro c hc
      have hci := hx c hc
      have hcl := hlen c hc
      have hrew : ∑ j : Fin N, (c.coeffs.getD j.val 0 : ℝ) * xFin j =
          ∑ j : Fin N, (c.coeffs.getD j.val 0 : ℝ) * x j.val :=
        Finset.sum_congr rfl fun j _ => by simp only [x, j.isLt, ↓reduceDIte, Fin.eta]
      rw [hrew, Fin.sum_univ_eq_sum_range (fun j => (c.coeffs.getD j 0 : ℝ) * x j)] at hci
      have hsub : Finset.range c.coeffs.length ⊆ Finset.range N := Finset.range_mono hcl
      have heq : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j =
          ∑ j ∈ Finset.range N, (c.coeffs.getD j 0 : ℝ) * x j :=
        Finset.sum_subset hsub fun j _ hnot => by
          have hge : c.coeffs.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
          rw [List.getD_eq_default _ _ hge, Int.cast_zero, zero_mul]
      rw [heq]; exact hci
    obtain ⟨hnorm, hP0, hN0, hP, hN⟩ := (buildFunkLP_sat_iff hrep hnPos hnNeg hexp x).mp hx'
    exact ⟨fun t => x t.val, x d,
      fun i j => (ρ : ℝ) * x (d + 1 + i.val * m + j.val),
      fun i j => (ρ : ℝ) * x (d + 1 + (nPos + i.val) * m + j.val),
      hnorm,
      fun i => ⟨fun j => mul_nonneg hρ_pos.le (hP0 i j), (hP i).1, (hP i).2⟩,
      fun j => ⟨fun k => mul_nonneg hρ_pos.le (hN0 j k), (hN j).1, (hN j).2⟩⟩
  · rintro ⟨w, c, yPos, yNeg, hnorm, hP, hN⟩
    let x : ℕ → ℝ := fun idx =>
      if h1 : idx < d then w ⟨idx, h1⟩
      else if idx = d then c
      else
        let rel := idx - (d + 1)
        let q := rel / m
        let j := rel % m
        if hj : j < m then
          if hqP : q < nPos then (ρ : ℝ)⁻¹ * yPos ⟨q, hqP⟩ ⟨j, hj⟩
          else if hqN : q - nPos < nNeg then (ρ : ℝ)⁻¹ * yNeg ⟨q - nPos, hqN⟩ ⟨j, hj⟩
          else 0
        else 0
    have hx_w (t : Fin d) : x t.val = w t := by simp [x, t.isLt]
    have hx_c : x d = c := by simp [x]
    have hx_yP (i : Fin nPos) (j : Fin m) :
        (ρ : ℝ) * x (d + 1 + i.val * m + j.val) = yPos i j := by
      have hne1 : ¬ d + 1 + i.val * m + j.val < d := by omega
      have hne2 : d + 1 + i.val * m + j.val ≠ d := by omega
      have hrel : d + 1 + i.val * m + j.val - (d + 1) = i.val * m + j.val := by omega
      have hdiv : (i.val * m + j.val) / m = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm,
          Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (i.val * m + j.val) % m = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      simp only [x, hne1, ↓reduceDIte, hne2, ↓reduceIte, hrel, hdiv, hmod, j.isLt, i.isLt, Fin.eta]
      rw [mul_inv_cancel_left₀ hρ_pos.ne']
    have hx_yN (i : Fin nNeg) (j : Fin m) :
        (ρ : ℝ) * x (d + 1 + (nPos + i.val) * m + j.val) = yNeg i j := by
      have hne1 : ¬ d + 1 + (nPos + i.val) * m + j.val < d := by omega
      have hne2 : d + 1 + (nPos + i.val) * m + j.val ≠ d := by omega
      have hrel : d + 1 + (nPos + i.val) * m + j.val - (d + 1) = (nPos + i.val) * m + j.val := by
        omega
      have hdiv : ((nPos + i.val) * m + j.val) / m = nPos + i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm,
          Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : ((nPos + i.val) * m + j.val) % m = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hnotP : ¬ nPos + i.val < nPos := by omega
      have hsub : nPos + i.val - nPos = i.val := Nat.add_sub_cancel_left nPos i.val
      simp only [x, hne1, ↓reduceDIte, hne2, ↓reduceIte, hrel, hdiv, hmod, j.isLt, hnotP, hsub,
        i.isLt, Fin.eta]
      rw [mul_inv_cancel_left₀ hρ_pos.ne']
    have hsat : ∀ row ∈ buildFunkLP I ρ,
        ∑ j ∈ Finset.range row.coeffs.length, (row.coeffs.getD j 0 : ℝ) * x j ≤
          (row.bound : ℝ) := by
      rw [buildFunkLP_sat_iff hrep hnPos hnNeg hexp x]
      have hw_fun : (fun t : Fin d => x t.val) = w := funext hx_w
      refine ⟨by rwa [hw_fun], fun i j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
      · have h1 : 0 ≤ (ρ : ℝ) * x (d + 1 + i.val * m + j.val) := by
          rw [hx_yP]; exact (hP i).1 j
        exact nonneg_of_mul_nonneg_right h1 hρ_pos
      · have h1 : 0 ≤ (ρ : ℝ) * x (d + 1 + (nPos + i.val) * m + j.val) := by
          rw [hx_yN]; exact (hN i).1 j
        exact nonneg_of_mul_nonneg_right h1 hρ_pos
      · have hy : (fun j : Fin m => (ρ : ℝ) * x (d + 1 + i.val * m + j.val)) = yPos i :=
          funext (hx_yP i)
        rw [hy, hw_fun, hx_c]; exact ⟨(hP i).2.1, (hP i).2.2⟩
      · have hy : (fun j : Fin m => (ρ : ℝ) * x (d + 1 + (nPos + i.val) * m + j.val)) = yNeg i :=
          funext (hx_yN i)
        rw [hy, hw_fun, hx_c]; exact ⟨(hN i).2.1, (hN i).2.2⟩
    refine ⟨fun idx : Fin N => x idx.val, fun row hrow => ?_⟩
    have hcl := hlen row hrow
    have hsub : Finset.range row.coeffs.length ⊆ Finset.range N := Finset.range_mono hcl
    have heq : ∑ j : Fin N, (row.coeffs.getD j.val 0 : ℝ) * x j.val =
        ∑ j ∈ Finset.range row.coeffs.length, (row.coeffs.getD j 0 : ℝ) * x j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (row.coeffs.getD j 0 : ℝ) * x j)]
      exact (Finset.sum_subset hsub fun j _ hnot => by
        have hge : row.coeffs.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
        rw [List.getD_eq_default _ _ hge, Int.cast_zero, zero_mul]).symm
    rw [heq]; exact hsat row hrow

/-- Extracting a hyperplane `K` from any rational solution to `buildFunkLP I ρ` yields a separator
achieving Funk margin `log ρ`. -/
theorem buildFunkLP_sol_achievesFunkMargin {I : HilbertSVMInput} {Ω : PolytopeDomain d m}
    (hm : 0 < m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    {ρ : ℚ} (hρ1 : 1 < ρ) {sol : List ℚ}
    (hsol : ∀ c ∈ buildFunkLP I ρ,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * sol.getD j 0 ≤ c.bound) :
    ∃ K : Hyperplane d,
      (∀ t : Fin d, ((extractHyperplane I.dim sol).1.getD t.val 0 : ℝ) = K.normal t) ∧
      ((extractHyperplane I.dim sol).2 : ℝ) = K.offset ∧
      AchievesFunkMargin Ω pPos pNeg K (Real.log (ρ : ℝ)) := by
  set r : ℝ := Real.log (ρ : ℝ)
  have hρR : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hr_pos : 0 < r := Real.log_pos hρR
  have hexp : Real.exp r = (ρ : ℝ) := Real.exp_log hρ_pos
  let x : ℕ → ℝ := fun j => (sol.getD j 0 : ℝ)
  have hxR : ∀ c ∈ buildFunkLP I ρ,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ) := by
    intro c hc
    have h1 : ((∑ j ∈ Finset.range c.coeffs.length,
        (c.coeffs.getD j 0 : ℚ) * sol.getD j 0 : ℚ) : ℝ) ≤ ((c.bound : ℚ) : ℝ) := by
      exact_mod_cast hsol c hc
    simpa only [x, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using h1
  obtain ⟨hnorm, hP0, hN0, hP, hN⟩ := (buildFunkLP_sat_iff hrep hnPos hnNeg hexp x).mp hxR
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun t : Fin d => x t.val
  have hw_ne : w ≠ 0 := by
    intro h0
    have hw0 : (fun t : Fin d => x t.val) = 0 := by
      funext t; simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v t) h0
    rw [hw0, zero_dotProduct] at hnorm; linarith
  let K : Hyperplane d := ⟨w, x d, hw_ne⟩
  have hball_eval (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ interior Ω.carrier)
      (u : Fin d → ℝ) (c0 : ℝ) (y : Fin m → ℝ) (hy0 : 0 ≤ y)
      (hyA : y ᵥ* funkBallMatrix Ω = u) (hyb : funkBallVec Ω p r ⬝ᵥ y ≤ c0)
      {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ Ω.funkBall p r) :
      0 ≤ u ⬝ᵥ q.ofLp + c0 := by
    have hge : ∀ j : Fin m, 0 ≤ (funkBallMatrix Ω *ᵥ q.ofLp + funkBallVec Ω p r) j := by
      intro j
      have h1 := (Ω.mem_funkBall_iff hm hp).mp hq j
      simp only [Pi.add_apply, mulVec, dotProduct, funkBallMatrix_apply, funkBallVec_apply,
        PolytopeDomain.funkBallPlane_normal, PolytopeDomain.funkBallPlane_offset,
        Hyperplane.eval_eq] at h1 ⊢
      change 0 ≤ (Ω.planes j).normal.ofLp ⬝ᵥ q.ofLp + Ω.funkBallOffset p r j
      rwa [dotProduct_eq_inner]
    have hnn : 0 ≤ y ⬝ᵥ (funkBallMatrix Ω *ᵥ q.ofLp + funkBallVec Ω p r) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hy0 j) (hge j)
    rw [dotProduct_add, dotProduct_mulVec, hyA, dotProduct_comm y] at hnn
    linarith
  have hsepPos : ∀ i : Fin nPos, ∀ q ∈ Ω.funkBall (pPos i) r, 0 ≤ K.eval q := by
    intro i q hq
    have h1 := hball_eval (pPos i) (hPos i) (fun t => x t.val) (x d)
      (fun j => (ρ : ℝ) * x (d + 1 + i.val * m + j.val))
      (fun j => mul_nonneg hρ_pos.le (hP0 i j)) (hP i).1 (hP i).2 hq
    simpa only [K, Hyperplane.eval_eq, ← dotProduct_eq_inner, w] using h1
  have hsepNeg : ∀ j : Fin nNeg, ∀ q ∈ Ω.funkBall (pNeg j) r, K.eval q ≤ 0 := by
    intro j q hq
    have h1 := hball_eval (pNeg j) (hNeg j) (-(fun t => x t.val)) (-x d)
      (fun k => (ρ : ℝ) * x (d + 1 + (nPos + j.val) * m + k.val))
      (fun k => mul_nonneg hρ_pos.le (hN0 j k)) (hN j).1 (hN j).2 hq
    simp only [neg_dotProduct] at h1
    have h2 : K.eval q = (fun t => x t.val) ⬝ᵥ q.ofLp + x d := by
      simp only [K, Hyperplane.eval_eq, ← dotProduct_eq_inner, w]
    linarith
  have exists_open_nhd (p q : EuclideanSpace ℝ (Fin d)) (hp : p ∈ interior Ω.carrier)
      (hq : q ∈ interior Ω.carrier) (hdist : Ω.funkDist p q < r) :
      ∃ δ > 0, ∀ z, dist z q < δ → z ∈ Ω.funkBall p r := by
    have hcont := (Ω.continuousOn_funkDist hm hp).continuousAt (isOpen_interior.mem_nhds hq)
    have hpre : {z | Ω.funkDist p z < r} ∈ nhds q := hcont.preimage_mem_nhds (Iio_mem_nhds hdist)
    have hint : interior Ω.carrier ∈ nhds q := isOpen_interior.mem_nhds hq
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hint hpre)
    exact ⟨δ, hδ, fun z hz => Ω.mem_funkBall_iff_dist.mpr ⟨(hsub hz).1, (hsub hz).2.le⟩⟩
  have hKpos : ∀ i : Fin nPos, pPos i ∈ K.posHalfSpace := by
    intro i
    obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pPos i) (pPos i) (hPos i) (hPos i) (by simp [hr_pos])
    have hw_pos : 0 < ‖K.normal‖ := K.norm_normal_pos
    set y := pPos i + (-(δ / (2 * ‖K.normal‖))) • K.normal
    have hy : y ∈ Ω.funkBall (pPos i) r := by
      refine hball y ?_
      rw [dist_eq_norm, show y - pPos i = (-(δ / (2 * ‖K.normal‖))) • K.normal by simp [y],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ (by positivity))]
      have : δ / (2 * ‖K.normal‖) * ‖K.normal‖ = δ / 2 := by field_simp [hw_pos.ne']
      linarith
    have hy_ge := hsepPos i y hy
    rw [K.eval_add_smul, show ⟪K.normal, K.normal⟫ = ‖K.normal‖ ^ 2 from
      real_inner_self_eq_norm_sq K.normal] at hy_ge
    have hpos : 0 < δ / (2 * ‖K.normal‖) * ‖K.normal‖ ^ 2 := by positivity
    rw [K.mem_posHalfSpace_iff]; linarith
  have hKneg : ∀ j : Fin nNeg, pNeg j ∈ K.negHalfSpace := by
    intro j
    obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pNeg j) (pNeg j) (hNeg j) (hNeg j) (by simp [hr_pos])
    have hw_pos : 0 < ‖K.normal‖ := K.norm_normal_pos
    set y := pNeg j + (δ / (2 * ‖K.normal‖)) • K.normal
    have hy : y ∈ Ω.funkBall (pNeg j) r := by
      refine hball y ?_
      rw [dist_eq_norm, show y - pNeg j = (δ / (2 * ‖K.normal‖)) • K.normal by simp [y],
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ (by positivity))]
      have : δ / (2 * ‖K.normal‖) * ‖K.normal‖ = δ / 2 := by field_simp [hw_pos.ne']
      linarith
    have hy_le := hsepNeg j y hy
    rw [K.eval_add_smul, show ⟪K.normal, K.normal⟫ = ‖K.normal‖ ^ 2 from
      real_inner_self_eq_norm_sq K.normal] at hy_le
    have hpos : 0 < δ / (2 * ‖K.normal‖) * ‖K.normal‖ ^ 2 := by positivity
    rw [K.mem_negHalfSpace_iff]; linarith
  obtain ⟨_, _, _, hz₀⟩ := exists_crossing_on_segment Ω
    (hPos ⟨0, hnPos⟩) (hNeg ⟨0, hnNeg⟩) (hKpos ⟨0, hnPos⟩) (hKneg ⟨0, hnNeg⟩)
  have hne : (K.zeroSet ∩ interior Ω.carrier).Nonempty := ⟨_, hz₀⟩
  refine ⟨K, fun t => ?_, by rw [extractHyperplane_snd, hrep.1],
    ⟨hKpos, hKneg⟩, fun i => Ω.le_funkDistToHyperplane hne ?_,
    fun j => Ω.le_funkDistToHyperplane hne ?_⟩
  · rw [extractHyperplane_fst_getD _ _ (hrep.1.symm ▸ t.isLt)]
  · rintro q ⟨hqK, hq⟩
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pPos i) q (hPos i) hq hlt
    have hw_pos : 0 < ‖K.normal‖ := K.norm_normal_pos
    set y := q + (-(δ / (2 * ‖K.normal‖))) • K.normal
    have hy : y ∈ Ω.funkBall (pPos i) r := by
      refine hball y ?_
      rw [dist_eq_norm, show y - q = (-(δ / (2 * ‖K.normal‖))) • K.normal by simp [y],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ (by positivity))]
      have : δ / (2 * ‖K.normal‖) * ‖K.normal‖ = δ / 2 := by field_simp [hw_pos.ne']
      linarith
    have hy_ge := hsepPos i y hy
    rw [K.eval_add_smul, K.mem_zeroSet_iff.mp hqK, zero_add,
      show ⟪K.normal, K.normal⟫ = ‖K.normal‖ ^ 2 from real_inner_self_eq_norm_sq K.normal] at hy_ge
    have hpos : 0 < δ / (2 * ‖K.normal‖) * ‖K.normal‖ ^ 2 := by positivity
    linarith
  · rintro q ⟨hqK, hq⟩
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := exists_open_nhd (pNeg j) q (hNeg j) hq hlt
    have hw_pos : 0 < ‖K.normal‖ := K.norm_normal_pos
    set y := q + (δ / (2 * ‖K.normal‖)) • K.normal
    have hy : y ∈ Ω.funkBall (pNeg j) r := by
      refine hball y ?_
      rw [dist_eq_norm, show y - q = (δ / (2 * ‖K.normal‖)) • K.normal by simp [y],
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ (by positivity))]
      have : δ / (2 * ‖K.normal‖) * ‖K.normal‖ = δ / 2 := by field_simp [hw_pos.ne']
      linarith
    have hy_le := hsepNeg j y hy
    rw [K.eval_add_smul, K.mem_zeroSet_iff.mp hqK, zero_add,
      show ⟪K.normal, K.normal⟫ = ‖K.normal‖ ^ 2 from real_inner_self_eq_norm_sq K.normal] at hy_le
    have hpos : 0 < δ / (2 * ‖K.normal‖) * ‖K.normal‖ ^ 2 := by positivity
    linarith

/-- **Correctness of `funkSVMAlg` (Remark 3.3 `LP-funk`)**:
on any valid linearly separable `HilbertSVMInput` with `0 < I.eps`, `funkSVMAlg I` outputs a
rational hyperplane `K` achieving Funk margin at least `optFunkMargin Ω pPos pNeg - I.eps`. -/
theorem funkSVMAlg_correct {I : HilbertSVMInput} {Ω : PolytopeDomain d m} (hm : 0 < m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) (heps : 0 < I.eps)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    (hsep : IsLinearlySeparable pPos pNeg) :
    ∃ (wQ : List ℚ) (cQ : ℚ) (K : Hyperplane d),
      funkSVMAlg I = some (wQ, cQ) ∧
      wQ.length = d ∧
      (∀ t : Fin d, (wQ.getD t.val 0 : ℝ) = K.normal t) ∧
      (cQ : ℝ) = K.offset ∧
      AchievesFunkMargin Ω pPos pNeg K (optFunkMargin Ω pPos pNeg - (I.eps : ℝ)) := by
  set B := inputMaxBits I
  set Kgrid := gridK I
  set t := gridPrec I
  set hi0 := Kgrid * 2 ^ t
  set steps := gridSteps I
  have hK1 : 1 ≤ Kgrid := by rw [show Kgrid = gridK I from rfl, gridK_eq_formula]; omega
  have hhi0_pos : 1 ≤ hi0 := Nat.mul_pos hK1 (Nat.two_pow_pos t)
  have hsteps_gt : hi0 < 2 ^ steps := by
    have h1 : Kgrid < 2 ^ Kgrid.size := Nat.lt_size_self Kgrid
    have h2 : Kgrid * 2 ^ t < 2 ^ Kgrid.size * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos t)
    have h3 : 2 ^ Kgrid.size * 2 ^ t ≤ 2 ^ steps := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (by dsimp only [steps, Kgrid, t]; rw [gridSteps_eq_add]; omega)
    exact h2.trans_le h3
  have hzero_rat : IsBBitRat B (0 : ℝ) :=
    ⟨0, 1, by simp, by norm_num, by exact_mod_cast Nat.one_le_two_pow, by simp⟩
  obtain ⟨hBH, hBP, hBN⟩ := inputMaxBits_bounds I
  have hrat_getD {l : List ℚ} (hl : ∀ q ∈ l, ratBits q ≤ B) (k : ℕ) :
      IsBBitRat B (l.getD k 0 : ℝ) := by
    by_cases hk : k < l.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact isBBitRat_of_ratBits_le (hl _ (List.getElem_mem hk))
    · rw [List.getD_eq_default _ _ (not_lt.mp hk), Rat.cast_zero]; exact hzero_rat
  have hPlanes_w : ∀ l : Fin m, ∀ k : Fin d, IsBBitRat B ((Ω.planes l).normal k) := by
    intro l k; rw [← hrep.2.2.2.2.1 l k]
    have hl : l.val < I.hyperplanes.length := hrep.2.1.symm ▸ l.isLt
    rw [List.getD_eq_getElem _ _ hl]
    exact hrat_getD (hBH _ (List.getElem_mem hl)).1 k.val
  have hPlanes_c : ∀ l : Fin m, IsBBitRat B (Ω.planes l).offset := by
    intro l; rw [← hrep.2.2.2.2.2.1 l]
    have hl : l.val < I.hyperplanes.length := hrep.2.1.symm ▸ l.isLt
    rw [List.getD_eq_getElem _ _ hl]
    exact isBBitRat_of_ratBits_le (hBH _ (List.getElem_mem hl)).2
  have hPos_rat : ∀ i : Fin nPos, ∀ k : Fin d, IsBBitRat B (pPos i k) := by
    intro i k; rw [← hrep.2.2.2.2.2.2.1 i k]
    have hi : i.val < I.posPoints.length := hrep.2.2.1.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hrat_getD (hBP _ (List.getElem_mem hi)) k.val
  have hNeg_rat : ∀ j : Fin nNeg, ∀ k : Fin d, IsBBitRat B (pNeg j k) := by
    intro j k; rw [← hrep.2.2.2.2.2.2.2 j k]
    have hj : j.val < I.negPoints.length := hrep.2.2.2.1.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact hrat_getD (hBN _ (List.getElem_mem hj)) k.val
  have htop_false : lpFeasible (buildFunkLP I (gridRho Kgrid t hi0)) = false := by
    refine Bool.eq_false_iff.mpr fun htrue => ?_
    have hmem : buildFunkLP I (gridRho Kgrid t hi0) ∈ LPFeasibility :=
      (lpFeasible_eq_true_iff _).mp htrue
    have hρ_top : gridRho Kgrid t hi0 = ((2 ^ Kgrid : ℕ) : ℚ) := gridRho_top Kgrid t
    have hρ_gt1 : (1 : ℚ) < gridRho Kgrid t hi0 := by
      rw [hρ_top]
      exact_mod_cast (show 1 < 2 ^ Kgrid from Nat.one_lt_two_pow (by omega))
    obtain ⟨K, hK⟩ := (buildFunkLP_feasible_iff hm hrep hnPos hnNeg hPos hNeg hρ_gt1).mp hmem
    have hbd := max_funk_margin_bound Ω hm hnPos hnNeg hPos hNeg
      hPlanes_w hPlanes_c hPos_rat hNeg_rat hK
    have hlog_top : Real.log (gridRho Kgrid t hi0 : ℝ) = (Kgrid : ℝ) * Real.log 2 := by
      rw [hρ_top, Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog_d1 : Real.log (d + 1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hd1_le : d + 1 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self.le
      calc Real.log (d + 1 : ℝ) ≤ Real.log ((2 ^ (d + 1) : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hd1_le)
        _ = ((d + 1 : ℕ) : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK_gt : ((d + 1 : ℕ) : ℝ) + (2 * d + 3 : ℝ) * (B : ℝ) < (Kgrid : ℝ) := by
      have : d + 1 + (2 * d + 3) * B < Kgrid := by
        dsimp only [Kgrid, B]; rw [gridK_eq_formula, hrep.1]; omega
      exact_mod_cast this
    rw [hlog_top] at hbd
    nlinarith
  have hdist_nonneg {K0 : Hyperplane d} (hK0 : IsStrictlySeparating pPos pNeg K0)
      {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) :
      0 ≤ Ω.funkDistToHyperplane K0 p := by
    obtain ⟨t0, _, _, hz0⟩ := exists_crossing_on_segment Ω (hPos ⟨0, hnPos⟩) (hNeg ⟨0, hnNeg⟩)
      (hK0.1 ⟨0, hnPos⟩) (hK0.2 ⟨0, hnNeg⟩)
    exact Ω.le_funkDistToHyperplane ⟨_, hz0⟩ fun x hx => Ω.funkDist_nonneg hm hp hx.2
  let oracle : ℕ → Bool := fun idx => lpFeasible (buildFunkLP I (gridRho Kgrid t idx))
  obtain ⟨hhi_eq, hlo_lt, hlo_ok, hhi_false⟩ :=
    bsearch_converges oracle hhi0_pos htop_false hsteps_gt
  set finalInt := (funkBSearchStep I Kgrid t)^[steps] (0, hi0)
  change finalInt.2 = finalInt.1 + 1 at hhi_eq
  change finalInt.1 < hi0 at hlo_lt
  change finalInt.1 = 0 ∨ oracle finalInt.1 = true at hlo_ok
  change oracle finalInt.2 = false at hhi_false
  have hhi_infeas : ¬ ∃ K : Hyperplane d,
      AchievesFunkMargin Ω pPos pNeg K (Real.log (gridRho Kgrid t finalInt.2 : ℝ)) := by
    intro hex
    have hρ_hi_gt1 : (1 : ℚ) < gridRho Kgrid t finalInt.2 :=
      gridRho_gt_one (by omega) (by omega)
    have hmem := (buildFunkLP_feasible_iff hm hrep hnPos hnNeg hPos hNeg hρ_hi_gt1).mpr hex
    have htrue : oracle finalInt.2 = true := (lpFeasible_eq_true_iff _).mpr hmem
    rw [hhi_false] at htrue; exact Bool.false_ne_true htrue
  have hopt_le_hi : optFunkMargin Ω pPos pNeg ≤ Real.log (gridRho Kgrid t finalInt.2 : ℝ) := by
    refine optFunkMargin_le Ω ?_ ?_
    · obtain ⟨K, hK⟩ := hsep
      exact ⟨0, K, hK, fun i => hdist_nonneg hK (hPos i), fun j => hdist_nonneg hK (hNeg j)⟩
    · rintro γ ⟨K, hK⟩
      by_contra hlt; push Not at hlt
      exact hhi_infeas ⟨K, hK.1, fun i => hlt.le.trans (hK.2.1 i), fun j => hlt.le.trans (hK.2.2 j)⟩
  have h2t_lt_eps : ((2 : ℝ) ^ t)⁻¹ < (I.eps : ℝ) := by
    have h1 : I.eps.den < 2 ^ I.eps.den.size := Nat.lt_size_self I.eps.den
    have h2 : (I.eps.den : ℝ) < (2 : ℝ) ^ t := by
      have : I.eps.den < 2 ^ t :=
        h1.trans_le (Nat.pow_le_pow_right (by norm_num)
          (by rw [show t = gridPrec I from rfl, gridPrec_eq_add]; omega))
      exact_mod_cast this
    have hnum1 : (1 : ℤ) ≤ I.eps.num := by
      have hpos : (0 : ℤ) < I.eps.num := Rat.num_pos.mpr heps
      omega
    have hnum1R : (1 : ℝ) ≤ (I.eps.num : ℝ) := by exact_mod_cast hnum1
    have hden_pos : (0 : ℝ) < (I.eps.den : ℝ) := Nat.cast_pos.mpr I.eps.den_pos
    have heps_eq : (I.eps : ℝ) = (I.eps.num : ℝ) / (I.eps.den : ℝ) := Rat.cast_def I.eps
    calc ((2 : ℝ) ^ t)⁻¹ < ((I.eps.den : ℝ))⁻¹ := inv_strictAnti₀ hden_pos h2
      _ = 1 / (I.eps.den : ℝ) := (one_div _).symm
      _ ≤ (I.eps.num : ℝ) / (I.eps.den : ℝ) := div_le_div_of_nonneg_right hnum1R hden_pos.le
      _ = (I.eps : ℝ) := heps_eq.symm
  have hstep_gap :
      Real.log (gridRho Kgrid t finalInt.2 : ℝ) -
        Real.log (gridRho Kgrid t finalInt.1 : ℝ) ≤ (I.eps : ℝ) := by
    rw [hhi_eq]
    have hρ0_pos : (0 : ℝ) < (gridRho Kgrid t finalInt.1 : ℝ) := by
      by_cases h0 : finalInt.1 = 0
      · rw [h0, gridRho_zero]; norm_num
      · exact (zero_lt_one).trans
          (by exact_mod_cast gridRho_gt_one (Nat.pos_of_ne_zero h0) hlo_lt.le)
    have hρ1_pos : (0 : ℝ) < (gridRho Kgrid t (finalInt.1 + 1) : ℝ) :=
      (zero_lt_one).trans (by exact_mod_cast gridRho_gt_one (Nat.succ_pos _) hlo_lt)
    rw [← Real.log_div hρ1_pos.ne' hρ0_pos.ne']
    have hrat := gridRho_step_ratio hlo_lt
    have hlog_le : Real.log ((gridRho Kgrid t (finalInt.1 + 1) : ℝ) /
        (gridRho Kgrid t finalInt.1 : ℝ)) ≤ ((2 : ℝ) ^ t)⁻¹ := by
      calc Real.log ((gridRho Kgrid t (finalInt.1 + 1) : ℝ) / (gridRho Kgrid t finalInt.1 : ℝ))
          ≤ Real.log (1 + ((2 : ℝ) ^ t)⁻¹) := Real.log_le_log (div_pos hρ1_pos hρ0_pos) hrat
        _ ≤ ((2 : ℝ) ^ t)⁻¹ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    linarith
  by_cases hlo0 : finalInt.1 = 0
  · have hopt_le_eps : optFunkMargin Ω pPos pNeg ≤ (I.eps : ℝ) := by
      have hlog0 : Real.log (gridRho Kgrid t finalInt.1 : ℝ) = 0 := by
        rw [hlo0, gridRho_zero, Rat.cast_one, Real.log_one]
      linarith
    have hstr_mem : buildStrictSepLP I ∈ LPFeasibility :=
      (buildStrictSepLP_spec hrep hnPos hnNeg).1.mpr hsep
    obtain ⟨sol, hsol_eq, _, hsol_sat⟩ := lpSolve_eq_some_of_mem hstr_mem
    obtain ⟨K, hKw, hKc, hKsep⟩ := (buildStrictSepLP_spec hrep hnPos hnNeg).2 sol hsol_sat
    have hK_alg : funkSVMAlg I = some (extractHyperplane I.dim sol) := by
      rw [funkSVMAlg_eq_map]
      change (lpSolve (if decide (finalInt.1 = 0) then buildStrictSepLP I
        else buildFunkLP I (gridRho Kgrid t finalInt.1))).map (extractHyperplane I.dim) = _
      rw [ite_eq_left_iff.mpr fun h => (h (decide_eq_true hlo0)).elim, hsol_eq, Option.map_some]
    refine ⟨(extractHyperplane I.dim sol).1, (extractHyperplane I.dim sol).2, K, hK_alg,
      by rw [extractHyperplane_fst_length, hrep.1], hKw, hKc, hKsep,
      fun i => (by linarith : optFunkMargin Ω pPos pNeg - (I.eps : ℝ) ≤ 0).trans
        (hdist_nonneg hKsep (hPos i)),
      fun j => (by linarith : optFunkMargin Ω pPos pNeg - (I.eps : ℝ) ≤ 0).trans
        (hdist_nonneg hKsep (hNeg j))⟩
  · have hlo_pos : 0 < finalInt.1 := Nat.pos_of_ne_zero hlo0
    have hlo_true : oracle finalInt.1 = true := hlo_ok.resolve_left hlo0
    have hlo_mem : buildFunkLP I (gridRho Kgrid t finalInt.1) ∈ LPFeasibility :=
      (lpFeasible_eq_true_iff _).mp hlo_true
    obtain ⟨sol, hsol_eq, _, hsol_sat⟩ := lpSolve_eq_some_of_mem hlo_mem
    have hρ_lo_gt1 : (1 : ℚ) < gridRho Kgrid t finalInt.1 :=
      gridRho_gt_one hlo_pos hlo_lt.le
    obtain ⟨K, hKw, hKc, hKmargin⟩ :=
      buildFunkLP_sol_achievesFunkMargin hm hrep hnPos hnNeg hPos hNeg hρ_lo_gt1 hsol_sat
    have hK_alg : funkSVMAlg I = some (extractHyperplane I.dim sol) := by
      rw [funkSVMAlg_eq_map]
      change (lpSolve (if decide (finalInt.1 = 0) then buildStrictSepLP I
        else buildFunkLP I (gridRho Kgrid t finalInt.1))).map (extractHyperplane I.dim) = _
      rw [ite_eq_right_iff.mpr fun h => (hlo0 (of_decide_eq_true h)).elim, hsol_eq,
        Option.map_some]
    refine ⟨(extractHyperplane I.dim sol).1, (extractHyperplane I.dim sol).2, K, hK_alg,
      by rw [extractHyperplane_fst_length, hrep.1], hKw, hKc, hKmargin.1,
      fun i => (by linarith : optFunkMargin Ω pPos pNeg - (I.eps : ℝ) ≤
        Real.log (gridRho Kgrid t finalInt.1 : ℝ)).trans (hKmargin.2.1 i),
      fun j => (by linarith : optFunkMargin Ω pPos pNeg - (I.eps : ℝ) ≤
        Real.log (gridRho Kgrid t finalInt.1 : ℝ)).trans (hKmargin.2.2 j)⟩

/-- **Remark 3.3 (`LP-funk` of `arXiv:2601.13410`)**:
there exists a deterministic multi-tape Turing machine running in time and space
`O(poly(n, m, d, B, log(1 / ε)))` that, given any valid linearly separable `B`-bit rational
polytope SVM instance `(Ω, P⁺, P⁻)` with `m ≥ 1` facets and any accuracy `ε > 0`, outputs a
rational separating hyperplane `K` achieving Funk margin at least
`optFunkMargin Ω pPos pNeg - ε`. -/
theorem thm_funk_main_result :
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (tm : Turing.MultiTapeTM k Bool State) (C deg : ℕ),
    ∀ {d m nPos nNeg B : ℕ} (Ω : PolytopeDomain d m)
      (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
      (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d))
      (ε : ℝ),
      0 < m → 0 < nPos → 0 < nNeg → 0 < ε →
      (∀ i, pPos i ∈ interior Ω.carrier) →
      (∀ j, pNeg j ∈ interior Ω.carrier) →
      IsLinearlySeparable pPos pNeg →
      (∀ l : Fin m, ∀ t : Fin d, IsBBitRat B ((Ω.planes l).normal t)) →
      (∀ l : Fin m, IsBBitRat B (Ω.planes l).offset) →
      (∀ i : Fin nPos, ∀ t : Fin d, IsBBitRat B (pPos i t)) →
      (∀ j : Fin nNeg, ∀ t : Fin d, IsBBitRat B (pNeg j t)) →
      ∃ (I : HilbertSVMInput) (wQ : List ℚ) (cQ : ℚ) (K : Hyperplane d),
        RepresentsSVMInstance I Ω pPos pNeg ∧
        0 < I.eps ∧ (I.eps : ℝ) ≤ ε ∧
        funkSVMAlg I = some (wQ, cQ) ∧
        tm.ComputesInTimeAndSpace (encSVMInput I) (encOption encHyperplane (some (wQ, cQ)))
          (C * (nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1) ^ deg)
          (C * (nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1) ^ deg) ∧
        wQ.length = d ∧
        (∀ t : Fin d, (wQ.getD t.val 0 : ℝ) = K.normal t) ∧
        (cQ : ℝ) = K.offset ∧
        AchievesFunkMargin Ω pPos pNeg K (optFunkMargin Ω pPos pNeg - ε) := by
  obtain ⟨tFun, sFun, htPoly, hsPoly, k, State, hFin, tm, htm⟩ := computableInPolyTime_funkSVMAlg
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp htPoly
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hsPoly
  set deg := 3 * max dt ds
  set C := (max ct cs) * 2001 ^ (max dt ds)
  refine ⟨k, State, hFin, tm, C, deg, ?_⟩
  intro d m nPos nNeg B Ω pPos pNeg ε hm hnPos hnNeg hε hPos hNeg hsep hPw hPc hPr hNr
  obtain ⟨I, hrep, hepsQ_pos, hepsQ_le, hlenI⟩ :=
    exists_encoded_svmInput hε hPw hPc hPr hNr
  obtain ⟨wQ, cQ, K, halg, hwlen, hKw, hKc, hmargin⟩ :=
    funkSVMAlg_correct hm hrep hnPos hnNeg hepsQ_pos hPos hNeg hsep
  set S : ℕ := nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1
  have hS1 : 1 ≤ S := by omega
  have hlen1 : (encSVMInput I).length + 1 ≤ 2001 * S ^ 3 := by
    have h1 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
    omega
  have hpow_bd (a : ℕ) (ha : a ≤ max dt ds) :
      ((encSVMInput I).length + 1) ^ a ≤ 2001 ^ (max dt ds) * S ^ deg := by
    calc ((encSVMInput I).length + 1) ^ a
        ≤ (2001 * S ^ 3) ^ a := Nat.pow_le_pow_left hlen1 a
      _ ≤ (2001 * S ^ 3) ^ (max dt ds) :=
          Nat.pow_le_pow_right (by nlinarith [Nat.one_le_pow 3 S hS1]) ha
      _ = 2001 ^ (max dt ds) * (S ^ 3) ^ (max dt ds) := Nat.mul_pow _ _ _
      _ = 2001 ^ (max dt ds) * S ^ deg := by rw [← pow_mul]
  have ht_le : tFun (encSVMInput I).length ≤ C * S ^ deg := by
    calc tFun (encSVMInput I).length ≤ ct * ((encSVMInput I).length + 1) ^ dt := hct _
      _ ≤ max ct cs * (2001 ^ (max dt ds) * S ^ deg) :=
          Nat.mul_le_mul (le_max_left _ _) (hpow_bd dt (le_max_left _ _))
      _ = C * S ^ deg := by simp only [C, mul_assoc]
  have hs_le : sFun (encSVMInput I).length ≤ C * S ^ deg := by
    calc sFun (encSVMInput I).length ≤ cs * ((encSVMInput I).length + 1) ^ ds := hcs _
      _ ≤ max ct cs * (2001 ^ (max dt ds) * S ^ deg) :=
          Nat.mul_le_mul (le_max_right _ _) (hpow_bd ds (le_max_right _ _))
      _ = C * S ^ deg := by simp only [C, mul_assoc]
  have hcomp := htm I
  rw [halg] at hcomp
  refine ⟨I, wQ, cQ, K, hrep, hepsQ_pos, hepsQ_le, halg,
    ⟨hcomp.1, hcomp.2.1.mono ht_le, hcomp.2.2.mono hs_le⟩,
    hwlen, hKw, hKc, hmargin.1,
    fun i => (by linarith : optFunkMargin Ω pPos pNeg - ε ≤
      optFunkMargin Ω pPos pNeg - (I.eps : ℝ)).trans (hmargin.2.1 i),
    fun j => (by linarith : optFunkMargin Ω pPos pNeg - ε ≤
      optFunkMargin Ω pPos pNeg - (I.eps : ℝ)).trans (hmargin.2.2 j)⟩

end Papers.arxiv_2601_13410
