module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, "Geometric bulk conductances
   in even dimensions", arXiv:2610.16208 (v1), https://arxiv.org/abs/2610.16208. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16208.Defs
public import Papers.arxiv_2610_16208.LatticeTrace

import Mathlib.Analysis.Convex.Segment
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cochain representation of the geometric Kubo formula

This module defines the product cochain `cochainA`, proves its controlled decay for transverse
families, establishes the determinant expansion `cochainPhi_eq_sum_cochainA` and alternating
and controlled properties of `cochainPhi`, proves trace-class membership and the trace expansion
for products of `[P, 1_{V_j}]`, and derives `geometricKubo P U = τ_P(φ_U)` (`lem:cochain`) for
Alexis Drouot, *Geometric bulk conductances in even dimensions* (`arXiv:2610.16208v1`).

## Main declarations

* `Papers.«arxiv-2610.16208».cochainA`, `Papers.«arxiv-2610.16208».cochainA_apply`
* `Papers.«arxiv-2610.16208».isTransverse_comp_perm`
* `Papers.«arxiv-2610.16208».isControlled_cochainA`
* `Papers.«arxiv-2610.16208».cochainPhi_eq_sum_cochainA`
* `Papers.«arxiv-2610.16208».isAlternating_cochainPhi`
* `Papers.«arxiv-2610.16208».isControlled_cochainPhi`
* `Papers.«arxiv-2610.16208».opProd_mem_traceClass_of_transverse`
* `Papers.«arxiv-2610.16208».operatorTrace_opProd_eq_tauP_cochainA`
* `Papers.«arxiv-2610.16208».geometricKubo_mem_traceClass`
* `Papers.«arxiv-2610.16208».geometricKubo_eq_tauP_cochainPhi`

## Source correspondence

* `cochain_note.tex:475-528` (`\label{lem:cochain}`, `\label{eq:trace-expansion}`,
  `\label{eq:AU}`, `\label{eq:AU-bound}`, `\label{eq:phiU}`): all declarations in this module.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2610_16208

/-! ### The product cochain `A_U` and its controlled decay -/

/-- The product `d`-cochain
`A_U(x_0, ..., x_d) = ∏_{k=0}^{d-1} (1_{U_k}(x_{k+1}) - 1_{U_k}(x_k))`. -/
def cochainA {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) : Cochain d d := by
  classical
  exact fun x ↦ ∏ k : Fin d, ((if zToEuc d (x k.succ) ∈ U k then (1 : ℂ) else 0) -
    (if zToEuc d (x k.castSucc) ∈ U k then (1 : ℂ) else 0))

/-- Definitional characterization of `cochainA`. -/
theorem cochainA_def {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) :
    cochainA U = by
      classical
      exact fun x ↦ ∏ k : Fin d, ((if zToEuc d (x k.succ) ∈ U k then (1 : ℂ) else 0) -
        (if zToEuc d (x k.castSucc) ∈ U k then (1 : ℂ) else 0)) :=
  (rfl)

/-- Pointwise evaluation of `cochainA`. -/
@[simp]
theorem cochainA_apply {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin (d + 1) → (Fin d → ℤ)) :
    cochainA U x = by
      classical
      exact ∏ k : Fin d, ((if zToEuc d (x k.succ) ∈ U k then (1 : ℂ) else 0) -
        (if zToEuc d (x k.castSucc) ∈ U k then (1 : ℂ) else 0)) :=
  (rfl)

/-- Permuting the sets in a transverse family preserves transversality. -/
theorem isTransverse_comp_perm {d : ℕ} {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsTransverse U) (σ : Equiv.Perm (Fin d)) : IsTransverse (U ∘ σ) := by
  rcases (isTransverse_iff U).mp hU with ⟨hopen, c, hc0, hc1, htrans⟩
  refine (isTransverse_iff (U ∘ σ)).mpr ⟨fun j ↦ hopen (σ j), c, hc0, hc1, fun x hx ↦ ?_⟩
  have hpsi : psiU (U ∘ σ) x = psiU U x := by
    simp only [psiU_def, Function.comp_apply]
    congr 1
    exact Equiv.sum_comp σ (fun j ↦ Metric.infEDist x (frontier (U j)))
  simpa only [hpsi] using htrans x hx

private lemma exists_mem_segment_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {a b : E} (hne : ¬ (a ∈ S ↔ b ∈ S)) :
    ∃ z ∈ segment ℝ a b, z ∈ frontier S := by
  by_contra hnot
  push Not at hnot
  have hsub : segment ℝ a b ⊆ S ∪ (closure S)ᶜ := by
    intro z hz
    by_cases hzS : z ∈ S
    · exact Or.inl hzS
    · refine Or.inr fun hzcl ↦ hnot z hz ?_
      rw [frontier, hS.interior_eq]
      exact ⟨hzcl, hzS⟩
  have hdisj : Disjoint S (closure S)ᶜ := Set.disjoint_compl_right_iff_subset.mpr subset_closure
  rcases (convex_segment a b).isPreconnected.subset_or_subset hS isClosed_closure.isOpen_compl
      hdisj hsub with h1 | h2
  · exact hne ⟨fun _ ↦ h1 (right_mem_segment ℝ a b), fun _ ↦ h1 (left_mem_segment ℝ a b)⟩
  · exact hne ⟨fun ha ↦ absurd (subset_closure ha) (h2 (left_mem_segment ℝ a b)),
      fun hb ↦ absurd (subset_closure hb) (h2 (right_mem_segment ℝ a b))⟩

/-- If `U` is transverse, then `cochainA U` is a controlled `d`-cochain. -/
theorem isControlled_cochainA {d : ℕ} {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsTransverse U) : IsControlled (cochainA U) := by
  classical
  rcases (isTransverse_iff U).mp hU with ⟨hopen, c, hc0, hc1, htrans⟩
  let M : ℝ := ((d : ℝ) + 1) / c
  have hM : 1 ≤ M := (one_le_div hc0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  let C : ℝ := max 1 (max ((2 ^ c * ((d : ℝ) + 1)) ^ M) ((1 + c⁻¹) ^ ((d : ℝ) + 1)))
  have hC : 1 ≤ C := le_max_left 1 _
  refine (isControlled_iff (cochainA U)).mpr ⟨C, M, hC, hM, fun x ↦ ?_⟩
  by_cases hx0 : cochainA U x = 0
  · rw [hx0, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (jBracketReal_pos _).le _))
      (Real.rpow_nonneg (jBracket_pos _).le _)
  · have hnorm_le : ‖cochainA U x‖ ≤ 1 := by
      rw [cochainA_apply, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_).trans_eq
        Finset.prod_const_one
      by_cases h1 : zToEuc d (x k.succ) ∈ U k <;> by_cases h2 : zToEuc d (x k.castSucc) ∈ U k <;>
        simp [h1, h2]
    have hjb_inv :
        1 = (jBracket (zToEuc d (x 0))) ^ ((d : ℝ) + 1) *
          (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_add (jBracket_pos _), add_neg_cancel, Real.rpow_zero]
    have hpow_bound :
        (jBracket (zToEuc d (x 0))) ^ ((d : ℝ) + 1) ≤ C * (jBracketReal (cochainDiam x)) ^ M := by
      have hjb_le_one_add : jBracket (zToEuc d (x 0)) ≤ 1 + ‖zToEuc d (x 0)‖ := by
        rw [jBracket_def]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (zToEuc d (x 0))]⟩
      by_cases hlarge : c⁻¹ ≤ ‖zToEuc d (x 0)‖
      · have hprod_ne (k : Fin d) :
            ((if zToEuc d (x k.succ) ∈ U k then (1 : ℂ) else 0) -
              (if zToEuc d (x k.castSucc) ∈ U k then (1 : ℂ) else 0)) ≠ 0 := fun hk ↦
          hx0 (by rw [cochainA_apply]; exact Finset.prod_eq_zero (Finset.mem_univ k) hk)
        have hinf (k : Fin d) :
            Metric.infEDist (zToEuc d (x 0)) (frontier (U k)) ≤
              ENNReal.ofReal (cochainDiam x) := by
          have hne : ¬ (zToEuc d (x k.castSucc) ∈ U k ↔ zToEuc d (x k.succ) ∈ U k) := by
            intro hiff
            apply hprod_ne k
            by_cases ha : zToEuc d (x k.castSucc) ∈ U k
            · simp [ha, hiff.mp ha]
            · simp [ha, mt hiff.mpr ha]
          obtain ⟨z, hz_seg, hz_fr⟩ := exists_mem_segment_frontier (hopen k) hne
          have hball (i : Fin (d + 1)) :
              zToEuc d (x i) ∈ Metric.closedBall (zToEuc d (x 0)) (cochainDiam x) := by
            rw [Metric.mem_closedBall, dist_eq_norm, ← zToEuc_sub]
            exact norm_sub_le_cochainDiam x i 0
          have hz_ball : z ∈ Metric.closedBall (zToEuc d (x 0)) (cochainDiam x) :=
            (convex_closedBall _ _).segment_subset (hball k.castSucc) (hball k.succ) hz_seg
          rw [Metric.mem_closedBall, dist_comm] at hz_ball
          refine (Metric.infEDist_le_edist_of_mem hz_fr).trans ?_
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal hz_ball
        have hpsi : psiU U (zToEuc d (x 0)) ≤
            ENNReal.ofReal (1 + (d : ℝ) * cochainDiam x) := by
          rw [psiU_def]
          have hsum : ∑ k : Fin d, Metric.infEDist (zToEuc d (x 0)) (frontier (U k)) ≤
              (d : ℝ≥0∞) * ENNReal.ofReal (cochainDiam x) := by
            calc ∑ k : Fin d, Metric.infEDist (zToEuc d (x 0)) (frontier (U k))
                ≤ ∑ _ : Fin d, ENNReal.ofReal (cochainDiam x) := Finset.sum_le_sum fun k _ ↦ hinf k
              _ = (d : ℝ≥0∞) * ENNReal.ofReal (cochainDiam x) := by simp
          calc 1 + ∑ k : Fin d, Metric.infEDist (zToEuc d (x 0)) (frontier (U k))
              ≤ 1 + (d : ℝ≥0∞) * ENNReal.ofReal (cochainDiam x) := add_le_add_right hsum 1
            _ = ENNReal.ofReal (1 + (d : ℝ) * cochainDiam x) := by
                rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (Nat.cast_nonneg d)
                  (cochainDiam_nonneg x)), ENNReal.ofReal_one,
                  ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        have hnorm_c : ‖zToEuc d (x 0)‖ ^ c ≤ 1 + (d : ℝ) * cochainDiam x := by
          have hle := (htrans (zToEuc d (x 0)) hlarge).trans hpsi
          exact (ENNReal.ofReal_le_ofReal_iff
            (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg d) (cochainDiam_nonneg x)))).mp hle
        have h1_le_norm : 1 ≤ ‖zToEuc d (x 0)‖ := (one_le_inv₀ hc0 |>.mpr hc1.le).trans hlarge
        have hjb_c : (jBracket (zToEuc d (x 0))) ^ c ≤
            (2 ^ c * ((d : ℝ) + 1)) * jBracketReal (cochainDiam x) := by
          have hjb2 : jBracket (zToEuc d (x 0)) ≤ 2 * ‖zToEuc d (x 0)‖ := by linarith
          have hpow1 : (jBracket (zToEuc d (x 0))) ^ c ≤ (2 * ‖zToEuc d (x 0)‖) ^ c :=
            Real.rpow_le_rpow (jBracket_pos _).le hjb2 hc0.le
          rw [Real.mul_rpow zero_le_two (norm_nonneg _)] at hpow1
          have hdiam_le : 1 + (d : ℝ) * cochainDiam x ≤
              ((d : ℝ) + 1) * jBracketReal (cochainDiam x) := by
            have h1 := one_le_jBracketReal (cochainDiam x)
            have h2 := (abs_of_nonneg (cochainDiam_nonneg x)) ▸ abs_le_jBracketReal (cochainDiam x)
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
          calc (jBracket (zToEuc d (x 0))) ^ c
              ≤ 2 ^ c * ‖zToEuc d (x 0)‖ ^ c := hpow1
            _ ≤ 2 ^ c * (1 + (d : ℝ) * cochainDiam x) :=
                mul_le_mul_of_nonneg_left hnorm_c (Real.rpow_nonneg zero_le_two _)
            _ ≤ 2 ^ c * (((d : ℝ) + 1) * jBracketReal (cochainDiam x)) :=
                mul_le_mul_of_nonneg_left hdiam_le (Real.rpow_nonneg zero_le_two _)
            _ = (2 ^ c * ((d : ℝ) + 1)) * jBracketReal (cochainDiam x) := by ring
        have hpowM := Real.rpow_le_rpow (Real.rpow_nonneg (jBracket_pos _).le _) hjb_c
          (by linarith : 0 ≤ M)
        rw [← Real.rpow_mul (jBracket_pos _).le,
          show c * M = (d : ℝ) + 1 from mul_div_cancel₀ _ hc0.ne',
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity))
            (jBracketReal_pos _).le] at hpowM
        exact hpowM.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right 1 _))
          (Real.rpow_nonneg (jBracketReal_pos _).le _))
      · have hlt : ‖zToEuc d (x 0)‖ < c⁻¹ := lt_of_not_ge hlarge
        have hjb_c : jBracket (zToEuc d (x 0)) ≤ 1 + c⁻¹ := by linarith
        have hpow1 : (jBracket (zToEuc d (x 0))) ^ ((d : ℝ) + 1) ≤ (1 + c⁻¹) ^ ((d : ℝ) + 1) :=
          Real.rpow_le_rpow (jBracket_pos _).le hjb_c (by positivity)
        have hC_ge : (1 + c⁻¹) ^ ((d : ℝ) + 1) ≤ C :=
          (le_max_right _ _).trans (le_max_right 1 _)
        have hdiam_ge : 1 ≤ (jBracketReal (cochainDiam x)) ^ M :=
          Real.one_le_rpow (one_le_jBracketReal _) (by linarith)
        calc (jBracket (zToEuc d (x 0))) ^ ((d : ℝ) + 1)
            ≤ C := hpow1.trans hC_ge
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * (jBracketReal (cochainDiam x)) ^ M :=
              mul_le_mul_of_nonneg_left hdiam_ge (by linarith)
    calc ‖cochainA U x‖
        ≤ 1 := hnorm_le
      _ = (jBracket (zToEuc d (x 0))) ^ ((d : ℝ) + 1) *
            (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := hjb_inv
      _ ≤ (C * (jBracketReal (cochainDiam x)) ^ M) *
            (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hpow_bound (Real.rpow_nonneg (jBracket_pos _).le _)

/-! ### Algebraic properties of `φ_U` -/

private lemma fin_telescope_le {G : Type*} [AddCommGroup G] {d : ℕ} (y : Fin (d + 1) → G)
    (j : Fin d) :
    ∑ k : Fin d, (if k ≤ j then y k.succ - y k.castSucc else 0) = y j.succ - y 0 := by
  have h : ∀ r : Fin (d + 1),
      ∑ k : Fin d, (if (k : ℕ) < (r : ℕ) then y k.succ - y k.castSucc else 0) = y r - y 0 := by
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ r ih =>
      have hsplit : (fun k : Fin d ↦ if (k : ℕ) < (r.succ : ℕ) then y k.succ - y k.castSucc
            else 0) =
          fun k : Fin d ↦ (if k = r then y r.succ - y r.castSucc else 0) +
            (if (k : ℕ) < (r.castSucc : ℕ) then y k.succ - y k.castSucc else 0) := by
        ext k
        by_cases hk : k = r
        · subst hk; simp
        · have hne : (k : ℕ) ≠ (r : ℕ) := fun h' ↦ hk (Fin.ext h')
          have hiff : ((k : ℕ) < (r.succ : ℕ)) ↔ ((k : ℕ) < (r.castSucc : ℕ)) := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          by_cases hlt : (k : ℕ) < (r.castSucc : ℕ)
          · simp only [hk, ↓reduceIte, zero_add, hlt, hiff.mpr hlt]
          · simp only [hk, ↓reduceIte, zero_add, hlt, mt hiff.mp hlt]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ r,
        ite_eq_left_iff.mpr (fun h' ↦ absurd (Finset.mem_univ r) h'), ih]
      abel
  simpa only [Fin.val_succ, Nat.lt_succ_iff, Fin.le_def] using h j.succ

/-- Expansion of `φ_U` as the alternating sum over permutations of `A_{U ∘ σ}`. -/
theorem cochainPhi_eq_sum_cochainA {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) :
    cochainPhi U = ((Nat.factorial d : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • cochainA (U ∘ σ) := by
  classical
  ext x
  rw [cochainPhi_apply, Pi.smul_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, cochainA_apply, Function.comp_apply]
  let V : Matrix (Fin d) (Fin d) ℝ :=
    fun i k ↦ (vecG U (x k.succ) - vecG U (x k.castSucc)) i
  let Umat : Matrix (Fin d) (Fin d) ℝ := fun k j ↦ if k ≤ j then 1 else 0
  let W : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (vecG U (x j.succ) - vecG U (x 0)) i
  have hmul : V * Umat = W := by
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [V, Umat, W]
    simp_rw [mul_ite, mul_one, mul_zero, PiLp.sub_apply]
    exact fin_telescope_le (fun r ↦ vecG U (x r) i) j
  have htri : Matrix.det Umat = 1 := by
    have hupper : Umat.BlockTriangular id := by
      intro i j hij
      dsimp only [Umat, id_eq]
      exact ite_eq_right_iff.mpr fun hle ↦ absurd (hle.trans_lt hij) (lt_irrefl i)
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [Umat]
  have hdet_eq : Matrix.det W = Matrix.det V := by
    rw [← hmul, Matrix.det_mul, htri, mul_one]
  rw [hdet_eq, Matrix.det_apply']
  push_cast
  refine congrArg ((Nat.factorial d : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun σ _ ↦ ?_)
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [V]
  rw [PiLp.sub_apply, vecG_apply, vecG_apply, Complex.ofReal_sub]
  split_ifs <;> simp

private lemma det_col_swap_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin d) :
    Matrix.det (fun i k : Fin d ↦ if k = j₀ then -M i j₀ else M i k - M i j₀) = -Matrix.det M := by
  cases d with
  | zero => exact Fin.elim0 j₀
  | succ n =>
    let E₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun a b ↦
      if b = 0 then (if a = 0 then -1 else 0)
      else (if a = b then 1 else if a = 0 then -1 else 0)
    have hE₀_tri : E₀.BlockTriangular id := by
      intro a b hab
      dsimp only [E₀, id_eq]
      by_cases hb : b = 0
      · have ha : a ≠ 0 := fun ha0 ↦ absurd (ha0 ▸ hb ▸ hab) (lt_irrefl 0)
        simp [hb, ha]
      · have hab' : a ≠ b := ne_of_gt hab
        have ha : a ≠ 0 := fun ha0 ↦ absurd (ha0 ▸ hab) (not_lt_of_ge (Fin.zero_le b))
        simp [hb, hab', ha]
    have hE₀_det : Matrix.det E₀ = -1 := by
      rw [Matrix.det_of_isUpperTriangular hE₀_tri, Finset.prod_eq_single 0]
      · simp [E₀]
      · intro i _ hi0; simp [E₀, hi0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := E₀.submatrix σ σ
    have hE_det : Matrix.det E = -1 := by
      dsimp only [E]
      rw [Matrix.det_submatrix_equiv_self, hE₀_det]
    have hE_eq (a b : Fin (n + 1)) :
        E a b = if b = j₀ then (if a = j₀ then -1 else 0)
          else (if a = b then 1 else if a = j₀ then -1 else 0) := by
      have hσ0 (c : Fin (n + 1)) : σ c = 0 ↔ c = j₀ := by
        rw [← Equiv.swap_apply_right (0 : Fin (n + 1)) j₀]
        exact (Equiv.injective σ).eq_iff
      have hσ_eq (c d' : Fin (n + 1)) : σ c = σ d' ↔ c = d' := (Equiv.injective σ).eq_iff
      dsimp only [E]
      rw [Matrix.submatrix_apply]
      dsimp only [E₀]
      simp only [hσ0, hσ_eq]
    have hmul :
        M * E = fun i k : Fin (n + 1) ↦ if k = j₀ then -M i j₀ else M i k - M i j₀ := by
      ext i k
      rw [Matrix.mul_apply]
      by_cases hk : k = j₀
      · subst hk
        simp [hE_eq]
      · simp only [hE_eq, hk, ↓reduceIte]
        have hrew (a : Fin (n + 1)) :
            M i a * (if a = k then (1 : ℝ) else if a = j₀ then -1 else 0) =
              (if a = k then M i k else 0) + (if a = j₀ then -M i j₀ else 0) := by
          by_cases hak : a = k
          · subst hak; simp [hk]
          · by_cases haj : a = j₀
            · subst haj; simp [hak]
            · simp [hak, haj]
        simp only [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    rw [← hmul, Matrix.det_mul, hE_det, mul_neg_one]

/-- The cochain `φ_U` is alternating. -/
theorem isAlternating_cochainPhi {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) :
    IsAlternating (cochainPhi U) := by
  rw [isAlternating_iff]
  intro x π
  induction π using Equiv.Perm.swap_induction_on generalizing x with
  | one => simp
  | swap_mul σ a b hab ih =>
    have hcomp : x ∘ (Equiv.swap a b * σ) = (x ∘ Equiv.swap a b) ∘ σ := rfl
    rw [hcomp, ih (x ∘ Equiv.swap a b), Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    suffices hswap : cochainPhi U (x ∘ Equiv.swap a b) = -cochainPhi U x by
      rw [hswap]; push_cast; ring
    suffices hdet_swap : ∀ {p q : Fin (d + 1)}, p ≠ q →
        (∀ y : Fin (d + 1) → (Fin d → ℤ),
          Matrix.det (fun i j : Fin d ↦
              (vecG U ((y ∘ Equiv.swap p q) j.succ) - vecG U ((y ∘ Equiv.swap p q) 0)) i) =
            -Matrix.det (fun i j : Fin d ↦ (vecG U (y j.succ) - vecG U (y 0)) i)) by
      rw [cochainPhi_apply, cochainPhi_apply, hdet_swap hab x]
      push_cast; ring
    intro p q hpq y
    have h0swap (j₀ : Fin d) :
        Matrix.det (fun i j : Fin d ↦
            (vecG U ((y ∘ Equiv.swap 0 j₀.succ) j.succ) -
              vecG U ((y ∘ Equiv.swap 0 j₀.succ) 0)) i) =
          -Matrix.det (fun i j : Fin d ↦ (vecG U (y j.succ) - vecG U (y 0)) i) := by
      have hcol : (fun i j : Fin d ↦
            (vecG U ((y ∘ Equiv.swap 0 j₀.succ) j.succ) -
              vecG U ((y ∘ Equiv.swap 0 j₀.succ) 0)) i) =
          fun i j : Fin d ↦
            if j = j₀ then -(vecG U (y j₀.succ) - vecG U (y 0)) i
            else (vecG U (y j.succ) - vecG U (y 0)) i -
              (vecG U (y j₀.succ) - vecG U (y 0)) i := by
        ext i j
        by_cases hj : j = j₀
        · subst hj
          simp only [Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
            PiLp.sub_apply, ↓reduceIte, neg_sub]
        · have hne : j.succ ≠ j₀.succ := fun h ↦ hj (Fin.succ_injective _ h)
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hne,
            Equiv.swap_apply_left, PiLp.sub_apply, hj, ↓reduceIte]
          ring
      rw [hcol]
      exact det_col_swap_zero (fun i j ↦ (vecG U (y j.succ) - vecG U (y 0)) i) j₀
    cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => exact absurd rfl hpq
      | succ j₀ => exact h0swap j₀
    | succ a' =>
      cases q using Fin.cases with
      | zero =>
        rw [Equiv.swap_comm]
        exact h0swap a'
      | succ b' =>
        have hab' : a' ≠ b' := fun h ↦ hpq (congrArg Fin.succ h)
        let M : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ (vecG U (y j.succ) - vecG U (y 0)) i
        have hmat : (fun i j : Fin d ↦
              (vecG U ((y ∘ Equiv.swap a'.succ b'.succ) j.succ) -
                vecG U ((y ∘ Equiv.swap a'.succ b'.succ) 0)) i) =
            (M.submatrix id (Equiv.swap a' b')) := by
          ext i j
          have h0 : Equiv.swap a'.succ b'.succ 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a').symm (Fin.succ_ne_zero b').symm
          have hjs : Equiv.swap a'.succ b'.succ j.succ = (Equiv.swap a' b' j).succ := by
            by_cases hja : j = a'
            · subst hja; simp
            · by_cases hjb : j = b'
              · subst hjb; simp
              · simp [Equiv.swap_apply_of_ne_of_ne, hja, hjb,
                  (Fin.succ_injective d).ne hja, (Fin.succ_injective d).ne hjb]
          rw [Matrix.submatrix_apply, id_eq]
          dsimp only [M]
          simp only [Function.comp_apply, h0, hjs]
        rw [hmat, ← Matrix.det_transpose, Matrix.transpose_submatrix,
          Matrix.det_permute, Equiv.Perm.sign_swap hab', Matrix.det_transpose]
        simp [M]

/-- If `U` is transverse, then `cochainPhi U` is a controlled `d`-cochain. -/
theorem isControlled_cochainPhi {d : ℕ} {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsTransverse U) : IsControlled (cochainPhi U) := by
  rw [cochainPhi_eq_sum_cochainA U]
  exact isControlled_smul _ (isControlled_finset_sum Finset.univ fun σ _ ↦
    isControlled_smul _ (isControlled_cochainA (isTransverse_comp_perm hU σ)))

/-! ### Trace-class property and trace expansion for operator products -/

private lemma summable_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)).2
    ⟨fun a ↦ hg.mul_left (f a),
      (hf.mul_right (∑' b, g b)).congr fun _ ↦ tsum_mul_left.symm⟩

private lemma summable_fin_prod_of_nonneg {d k : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    Summable (fun y : Fin k → (Fin d → ℤ) ↦ ∏ i : Fin k, f (y i)) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let e := Fin.insertNthEquiv (fun _ : Fin (k + 1) ↦ (Fin d → ℤ)) 0
    rw [← e.summable_iff]
    let g : (Fin k → (Fin d → ℤ)) → ℝ := fun q ↦ ∏ i : Fin k, f (q i)
    have hrew : ((fun y : Fin (k + 1) → (Fin d → ℤ) ↦ ∏ i : Fin (k + 1), f (y i)) ∘ ⇑e) =
        fun p : (Fin d → ℤ) × (Fin k → (Fin d → ℤ)) ↦ f p.1 * g p.2 := by
      ext p; simp [e, g, Fin.prod_univ_succ]
    rw [hrew]
    exact summable_prod_mul (f := f) (g := g) hf0
      (fun q ↦ Finset.prod_nonneg fun i _ ↦ hf0 (q i)) hf ih

private lemma norm_list_prod_le_of_nonempty {A : Type*} [NormedRing A] :
    ∀ (L : List A), L ≠ [] → ‖L.prod‖ ≤ (L.map norm).prod
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: t, _ => by
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_list_prod_le_of_nonempty (b :: t) (List.cons_ne_nil _ _)) (norm_nonneg _))

private lemma norm_list_prod_ofFn_le {m k : ℕ}
    (f : Fin k → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    ‖(List.ofFn f).prod‖ ≤ ∏ i : Fin k, ‖f i‖ := by
  cases k with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ n =>
    exact (norm_list_prod_le_of_nonempty (List.ofFn f) (by simp [List.ofFn_succ])).trans_eq
      (by rw [List.map_ofFn, List.prod_ofFn]; rfl)

private lemma list_prod_ofFn_smul {m k : ℕ} (c : Fin k → ℂ)
    (f : Fin k → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    (List.ofFn (fun i ↦ c i • f i)).prod = (∏ i : Fin k, c i) • (List.ofFn f).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih,
      smul_mul_smul_comm]

private noncomputable def traceCLM (m : ℕ) :
    (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) →L[ℂ] ℂ :=
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  ∑ a : Fin m, (innerSL ℂ (b a)).comp (ContinuousLinearMap.apply ℂ _ (b a))

private lemma traceCLM_apply {m : ℕ}
    (T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    traceCLM m T = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m)) T.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap (EuclideanSpace.basisFun (Fin m) ℂ)]
  simp [traceCLM]

private def finCons {α : Type*} {k : ℕ} (a : α) (f : Fin k → α) : Fin (k + 1) → α :=
  Fin.cases a f

private lemma finCons_zero {α : Type*} {k : ℕ} (a : α) (f : Fin k → α) :
    finCons a f 0 = a := rfl

private lemma finCons_succ {α : Type*} {k : ℕ} (a : α) (f : Fin k → α) (i : Fin k) :
    finCons a f i.succ = f i := rfl

private def finSnoc {α : Type*} {k : ℕ} (f : Fin k → α) (a : α) : Fin (k + 1) → α :=
  Fin.lastCases a f

private lemma finSnoc_last {α : Type*} {k : ℕ} (f : Fin k → α) (a : α) :
    finSnoc f a (Fin.last k) = a :=
  Fin.lastCases_last

private lemma finSnoc_castSucc {α : Type*} {k : ℕ} (f : Fin k → α) (a : α) (i : Fin k) :
    finSnoc f a i.castSucc = f i :=
  Fin.lastCases_castSucc i

private lemma finSnoc_finCons {α : Type*} {k : ℕ} (w₀ : α) (w' : Fin k → α) (z : α) :
    finSnoc (finCons w₀ w') z = finCons w₀ (finSnoc w' z) := by
  ext r
  cases r using Fin.lastCases with
  | last =>
    rw [finSnoc_last, ← Fin.succ_last, finCons_succ, finSnoc_last]
  | cast j =>
    rw [finSnoc_castSucc]
    cases j using Fin.cases with
    | zero => rfl
    | succ s => rw [finCons_succ, ← Fin.succ_castSucc, finCons_succ, finSnoc_castSucc]

private lemma finCons_finSnoc_castSucc {α : Type*} {k : ℕ} (y z : α) (w : Fin k → α) :
    (finCons y (finSnoc w z)) ∘ Fin.castSucc = finCons y w := by
  ext j
  cases j using Fin.cases with
  | zero => rfl
  | succ r =>
    rw [Function.comp_apply, Fin.castSucc_succ, finCons_succ, finSnoc_castSucc, finCons_succ]

private def diffFromEquiv {d : ℕ} (y : Fin d → ℤ) (k : ℕ) :
    (Fin k → (Fin d → ℤ)) ≃ (Fin k → (Fin d → ℤ)) where
  toFun w i := (finCons y w) i.succ - (finCons y w) i.castSucc
  invFun u i := y + ∑ j : Fin k, if j ≤ i then u j else 0
  left_inv w := by
    ext i a
    have h := congrArg (fun v : Fin d → ℤ ↦ v a) (fin_telescope_le (finCons y w) i)
    simp only [finCons_succ, finCons_zero, Pi.sub_apply] at h
    dsimp only
    simp only [Pi.add_apply, finCons_succ]
    rw [h]
    omega
  right_inv u := by
    let g : Fin (k + 1) → (Fin d → ℤ) :=
      fun r ↦ y + ∑ j : Fin k, if (j : ℕ) < (r : ℕ) then u j else 0
    have hcons : finCons y (fun i ↦ y + ∑ j : Fin k, if j ≤ i then u j else 0) = g := by
      ext r a
      cases r using Fin.cases with
      | zero => simp [finCons_zero, g]
      | succ i =>
        simp only [finCons_succ, g, Fin.val_succ, Nat.lt_succ_iff, Fin.le_def]
    dsimp only
    rw [hcons]
    ext i a
    have hdiff : (∑ j : Fin k, if (j : ℕ) < (i.succ : ℕ) then u j else 0) -
        (∑ j : Fin k, if (j : ℕ) < (i.castSucc : ℕ) then u j else 0) = u i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (j : ℕ) ≠ (i : ℕ) := fun h' ↦ hji (Fin.ext h')
        have hiff : ((j : ℕ) < (i.succ : ℕ)) ↔ ((j : ℕ) < (i.castSucc : ℕ)) := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        by_cases hlt : (j : ℕ) < (i.castSucc : ℕ)
        · simp only [hlt, hiff.mpr hlt, ↓reduceIte, sub_self]
        · simp only [hlt, mt hiff.mp hlt, ↓reduceIte, sub_self]
      · simp
    have h := congrArg (fun v : Fin d → ℤ ↦ v a) hdiff
    simp only [Pi.sub_apply] at h
    dsimp only [g]
    rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply]
    omega

private lemma jBracket_sub_symm {d : ℕ} (u v : Fin d → ℤ) :
    jBracket (zToEuc d (u - v)) = jBracket (zToEuc d (v - u)) := by
  rw [jBracket_def, jBracket_def,
    show zToEuc d (u - v) = -zToEuc d (v - u) by rw [← zToEuc_neg]; congr 1; abel, norm_neg]

private def HasKernelDecay {d m : ℕ} (A : LatticeHilbert d m →L[ℂ] LatticeHilbert d m) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x y : Fin d → ℤ,
    ‖opKernel A x y‖ ≤ C * (jBracket (zToEuc d (x - y))) ^ (-(N : ℝ))

private lemma hasKernelDecay_of_isShortRangeProjector {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P) :
    HasKernelDecay P :=
  (isShortRangeProjector_iff P).mp hP |>.2

private lemma hasKernelDecay_opComm_indicatorOp {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    HasKernelDecay (opComm P (indicatorOp d m S)) := by
  intro N
  obtain ⟨C, hC, hdec⟩ := (isShortRangeProjector_iff P).mp hP |>.2 N
  refine ⟨2 * C, by linarith, fun x y ↦ ?_⟩
  rw [opKernel_opComm_indicatorOp, norm_smul]
  have hsc : ‖((by classical exact (if zToEuc d y ∈ S then (1 : ℂ) else 0) -
      (if zToEuc d x ∈ S then (1 : ℂ) else 0)) : ℂ)‖ ≤ 2 := by
    classical
    by_cases hy : zToEuc d y ∈ S <;> by_cases hx : zToEuc d x ∈ S <;> norm_num [hy, hx]
  calc _ ≤ 2 * ‖opKernel P x y‖ := mul_le_mul_of_nonneg_right hsc (norm_nonneg _)
    _ ≤ 2 * (C * (jBracket (zToEuc d (x - y))) ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hdec x y) zero_le_two
    _ = (2 * C) * (jBracket (zToEuc d (x - y))) ^ (-(N : ℝ)) := by ring

private def kernelProdTerm {d m k : ℕ}
    (A : Fin (k + 1) → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m))
    (y z : Fin d → ℤ) (w : Fin k → (Fin d → ℤ)) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  let p := finCons y (finSnoc w z)
  (List.ofFn (fun i : Fin (k + 1) ↦ opKernel (A i) (p i.castSucc) (p i.succ))).prod

private lemma summable_norm_kernelProdTerm {d m k : ℕ}
    (A : Fin (k + 1) → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m))
    (hA : ∀ i, HasKernelDecay (A i)) (y z : Fin d → ℤ) :
    Summable (fun w : Fin k → (Fin d → ℤ) ↦ ‖kernelProdTerm A y z w‖) := by
  choose C hC hdec using fun i ↦ hA i (d + 1)
  obtain ⟨Clast, hClast, hlast⟩ := hA (Fin.last k) 0
  let Cprod : ℝ := Clast * ∏ i : Fin k, C i.castSucc
  have hsum_u : Summable (fun u : Fin k → (Fin d → ℤ) ↦
      Cprod * ∏ i : Fin k, (jBracket (zToEuc d (u i))) ^ (-((d : ℝ) + 1))) :=
    (summable_fin_prod_of_nonneg (k := k)
      (fun u ↦ Real.rpow_nonneg (jBracket_pos _).le _)
      (summable_jBracket_inv_d_add_one d)).mul_left Cprod
  have hsum_w := (diffFromEquiv y k).summable_iff.mpr hsum_u
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ ?_) hsum_w
  dsimp only [kernelProdTerm]
  have hnorm_prod : ‖(List.ofFn (fun i : Fin (k + 1) ↦
        opKernel (A i) ((finCons y (finSnoc w z)) i.castSucc)
          ((finCons y (finSnoc w z)) i.succ))).prod‖ ≤
      (∏ i : Fin k, ‖opKernel (A i.castSucc) ((finCons y w) i.castSucc)
        ((finCons y w) i.succ)‖) *
        ‖opKernel (A (Fin.last k)) ((finCons y (finSnoc w z)) (Fin.last k).castSucc)
          ((finCons y (finSnoc w z)) (Fin.last k).succ)‖ := by
    refine (norm_list_prod_ofFn_le _).trans_eq ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 := congrFun (finCons_finSnoc_castSucc y z w) i.castSucc
    have h2 := congrFun (finCons_finSnoc_castSucc y z w) i.succ
    rw [Function.comp_apply] at h1 h2
    rw [h1, Fin.succ_castSucc, h2]
  have hlast_le :
      ‖opKernel (A (Fin.last k)) ((finCons y (finSnoc w z)) (Fin.last k).castSucc)
        ((finCons y (finSnoc w z)) (Fin.last k).succ)‖ ≤ Clast := by
    simpa using hlast _ _
  have hstep_le :
      (∏ i : Fin k, ‖opKernel (A i.castSucc) ((finCons y w) i.castSucc)
        ((finCons y w) i.succ)‖) ≤
      (∏ i : Fin k, C i.castSucc) *
        ∏ i : Fin k, (jBracket (zToEuc d (diffFromEquiv y k w i))) ^ (-((d : ℝ) + 1)) := by
    calc ∏ i : Fin k, ‖opKernel (A i.castSucc) ((finCons y w) i.castSucc)
          ((finCons y w) i.succ)‖
        ≤ ∏ i : Fin k, C i.castSucc *
            (jBracket (zToEuc d (diffFromEquiv y k w i))) ^ (-((d : ℝ) + 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          have hd := hdec i.castSucc (finCons y w i.castSucc) (finCons y w i.succ)
          rw [jBracket_sub_symm] at hd
          push_cast at hd
          exact hd
      _ = _ := Finset.prod_mul_distrib
  have hnn : 0 ≤ (∏ i : Fin k, C i.castSucc) *
      ∏ i : Fin k, (jBracket (zToEuc d (diffFromEquiv y k w i))) ^ (-((d : ℝ) + 1)) :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hC i.castSucc).le)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (jBracket_pos _).le _)
  calc ‖(List.ofFn (fun i : Fin (k + 1) ↦
          opKernel (A i) ((finCons y (finSnoc w z)) i.castSucc)
            ((finCons y (finSnoc w z)) i.succ))).prod‖
      ≤ (∏ i : Fin k, ‖opKernel (A i.castSucc) ((finCons y w) i.castSucc)
          ((finCons y w) i.succ)‖) *
          ‖opKernel (A (Fin.last k)) ((finCons y (finSnoc w z)) (Fin.last k).castSucc)
            ((finCons y (finSnoc w z)) (Fin.last k).succ)‖ := hnorm_prod
    _ ≤ ((∏ i : Fin k, C i.castSucc) *
          ∏ i : Fin k, (jBracket (zToEuc d (diffFromEquiv y k w i))) ^ (-((d : ℝ) + 1))) *
          Clast := mul_le_mul hstep_le hlast_le (norm_nonneg _) hnn
    _ = Cprod * ∏ i : Fin k, (jBracket (zToEuc d (diffFromEquiv y k w i))) ^ (-((d : ℝ) + 1)) := by
        dsimp only [Cprod]; ring

private lemma hasSum_kernelProdTerm {d m k : ℕ}
    (A : Fin (k + 1) → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m))
    (hA : ∀ i, HasKernelDecay (A i)) (y z : Fin d → ℤ) :
    HasSum (fun w : Fin k → (Fin d → ℤ) ↦ kernelProdTerm A y z w)
      (opKernel ((List.ofFn A).prod) y z) := by
  induction k generalizing y with
  | zero =>
    have hprod : (List.ofFn A).prod = A 0 := by simp [List.ofFn_succ]
    rw [hprod]
    convert hasSum_unique (fun w : Fin 0 → (Fin d → ℤ) ↦ kernelProdTerm A y z w)
    dsimp only [kernelProdTerm]
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      show (0 : Fin 1).castSucc = 0 from rfl, finCons_zero,
      show (0 : Fin 1).succ = Fin.succ 0 from rfl, finCons_succ,
      show (0 : Fin 1) = Fin.last 0 from rfl, finSnoc_last]
  | succ k ih =>
    let B : Fin (k + 1) → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m) := fun j ↦ A j.succ
    let R : LatticeHilbert d m →L[ℂ] LatticeHilbert d m := (List.ofFn B).prod
    have hprod : (List.ofFn A).prod = A 0 ∘L R := by
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    have hsum_all : Summable (fun w : Fin (k + 1) → (Fin d → ℤ) ↦ kernelProdTerm A y z w) :=
      (summable_norm_kernelProdTerm A hA y z).of_norm
    suffices h_eq :
        (∑' w : Fin (k + 1) → (Fin d → ℤ), kernelProdTerm A y z w) =
          opKernel ((List.ofFn A).prod) y z from h_eq ▸ hsum_all.hasSum
    let e := Fin.insertNthEquiv (fun _ : Fin (k + 1) ↦ (Fin d → ℤ)) 0
    have hsum_e : Summable (fun p : (Fin d → ℤ) × (Fin k → (Fin d → ℤ)) ↦
        kernelProdTerm A y z (e p)) := e.summable_iff.mpr hsum_all
    rw [← e.tsum_eq (fun w ↦ kernelProdTerm A y z w),
      hsum_e.tsum_prod' (fun w₀ ↦ hsum_e.prod_factor w₀)]
    have hstep (w₀ : Fin d → ℤ) (w' : Fin k → (Fin d → ℤ)) :
        kernelProdTerm A y z (e (w₀, w')) =
          opKernel (A 0) y w₀ ∘L kernelProdTerm B w₀ z w' := by
      have he : e (w₀, w') = finCons w₀ w' := by
        ext i a
        cases i using Fin.cases with
        | zero => simp [e, finCons_zero]
        | succ j => simp [e, finCons_succ]
      rw [he]
      dsimp only [kernelProdTerm]
      rw [List.ofFn_succ, List.prod_cons, finSnoc_finCons]
      have h0 : (finCons y (finCons w₀ (finSnoc w' z))) ((0 : Fin (k + 2)).castSucc) = y := rfl
      have h1 : (finCons y (finCons w₀ (finSnoc w' z))) ((0 : Fin (k + 2)).succ) = w₀ := rfl
      rw [h0, h1]
      congr 1
    have hinner (w₀ : Fin d → ℤ) :
        (∑' w' : Fin k → (Fin d → ℤ), kernelProdTerm A y z (e (w₀, w'))) =
          opKernel (A 0) y w₀ ∘L opKernel R w₀ z := by
      simp_rw [hstep w₀]
      let L := (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin m))
        (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin m))) (opKernel (A 0) y w₀)
      exact ((ih B (fun j ↦ hA j.succ) w₀).mapL L).tsum_eq
    simp_rw [hinner]
    rw [hprod]
    exact (hasSum_opKernel_comp (A 0) R y z).tsum_eq

private lemma cochainDiam_le_two_mul_sum {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) :
    cochainDiam x ≤ 2 * ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖ := by
  rw [cochainDiam_le_iff]; intro p q
  have hbd (r : Fin (k + 1)) :
      ‖zToEuc d (x r - x 0)‖ ≤ ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖ := by
    cases r using Fin.cases with
    | zero =>
      simp only [sub_self, zToEuc_zero, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    | succ j =>
      rw [zToEuc_sub, ← fin_telescope_le (fun s ↦ zToEuc d (x s)) j]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      split_ifs <;> simp [zToEuc_sub, norm_nonneg]
  have hdiff : zToEuc d (x p - x q) = zToEuc d (x p - x 0) - zToEuc d (x q - x 0) := by
    rw [← zToEuc_sub]; congr 1; abel
  rw [hdiff]
  linarith [norm_sub_le (zToEuc d (x p - x 0)) (zToEuc d (x q - x 0)), hbd p, hbd q]

private lemma jBracketReal_cochainDiam_le_prod {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) :
    jBracketReal (cochainDiam x) ≤
      (2 * (k : ℝ) + 1) * ∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc)) := by
  set Pprod := ∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc))
  have hP1 : 1 ≤ Pprod := Finset.one_le_prod₀ fun i _ ↦ one_le_jBracket _
  have hsum_le : ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖ ≤ (k : ℝ) * Pprod := by
    calc ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖
        ≤ ∑ _ : Fin k, Pprod := Finset.sum_le_sum fun i _ ↦ (norm_le_jBracket _).trans <| by
          dsimp only [Pprod]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          exact le_mul_of_one_le_right (le_trans zero_le_one (one_le_jBracket _))
            (Finset.one_le_prod₀ fun j _ ↦ one_le_jBracket (zToEuc d (x j.succ - x j.castSucc)))
      _ = (k : ℝ) * Pprod := by simp
  have h1add : jBracketReal (cochainDiam x) ≤ 1 + cochainDiam x := by
    rw [jBracketReal_def]
    exact Real.sqrt_le_iff.mpr ⟨by linarith [cochainDiam_nonneg x],
      by nlinarith [cochainDiam_nonneg x]⟩
  calc jBracketReal (cochainDiam x)
      ≤ 1 + cochainDiam x := h1add
    _ ≤ Pprod + 2 * (k : ℝ) * Pprod := by linarith [cochainDiam_le_two_mul_sum x, hsum_le]
    _ = (2 * (k : ℝ) + 1) * Pprod := by ring

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (M : ℝ) :
    (∏ i ∈ s, f i) ^ M = ∏ i ∈ s, (f i) ^ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def jointDiffEquiv (d : ℕ) :
    (Fin d → ℤ) × (Fin (d + 1) → (Fin d → ℤ)) ≃
      (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → (Fin d → ℤ)) where
  toFun p := (p.1 - p.2 0, p.2 0, fun i : Fin d ↦ p.2 i.succ - p.2 i.castSucc)
  invFun q := (q.1 + q.2.1, fun i : Fin (d + 1) ↦
    q.2.1 + ∑ j : Fin d, if (j : ℕ) < (i : ℕ) then q.2.2 j else 0)
  left_inv p := by
    ext1
    · ext a; simp [Pi.sub_apply, Pi.add_apply]
    · ext i a
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
        have h := congrArg (fun v : Fin d → ℤ ↦ v a) (fin_telescope_le p.2 j)
        simp only [Fin.val_succ, Nat.lt_succ_iff, Fin.le_def, Pi.sub_apply] at h ⊢
        rw [Pi.add_apply]
        omega
  right_inv q := by
    ext1
    · ext a; simp [Pi.sub_apply, Pi.add_apply]
    · ext1
      · simp
      · ext i a
        have hdiff :
            (∑ j : Fin d, if (j : ℕ) < (i.succ : ℕ) then q.2.2 j else 0) -
              (∑ j : Fin d, if (j : ℕ) < (i.castSucc : ℕ) then q.2.2 j else 0) = q.2.2 i := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hne : (j : ℕ) ≠ (i : ℕ) := fun h' ↦ hji (Fin.ext h')
            have hiff : ((j : ℕ) < (i.succ : ℕ)) ↔ ((j : ℕ) < (i.castSucc : ℕ)) := by
              simp only [Fin.val_succ, Fin.val_castSucc]; omega
            by_cases hlt : (j : ℕ) < (i.castSucc : ℕ)
            · simp only [hlt, hiff.mpr hlt, ↓reduceIte, sub_self]
            · simp only [hlt, mt hiff.mp hlt, ↓reduceIte, sub_self]
          · simp
        have h := congrArg (fun v : Fin d → ℤ ↦ v a) hdiff
        simp only [Pi.sub_apply] at h
        dsimp only
        rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply]
        omega

private def opProdIntegrand {d m : ℕ}
    (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (V : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin d → ℤ) (x : Fin (d + 1) → (Fin d → ℤ)) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  cochainA V x • (opKernel P y (x 0) ∘L
    (List.ofFn (fun k : Fin d ↦ opKernel P (x k.castSucc) (x k.succ))).prod)

private lemma kernelProdTerm_opComm_eq {d m : ℕ}
    (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (V : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (y z : Fin d → ℤ) (w : Fin d → (Fin d → ℤ)) :
    kernelProdTerm (finCons P (fun k : Fin d ↦ opComm P (indicatorOp d m (V k)))) y z w =
      opProdIntegrand P V y (finSnoc w z) := by
  classical
  dsimp only [kernelProdTerm, opProdIntegrand]
  rw [List.ofFn_succ, List.prod_cons]
  have h0 : (finCons y (finSnoc w z)) ((0 : Fin (d + 1)).castSucc) = y := rfl
  have h1 : (finCons y (finSnoc w z)) ((0 : Fin (d + 1)).succ) = (finSnoc w z) 0 := rfl
  rw [finCons_zero, h0, h1]
  have htail (k : Fin d) :
      opKernel (finCons P (fun k : Fin d ↦ opComm P (indicatorOp d m (V k))) k.succ)
        ((finCons y (finSnoc w z)) k.succ.castSucc)
        ((finCons y (finSnoc w z)) k.succ.succ) =
      ((if zToEuc d ((finSnoc w z) k.succ) ∈ V k then (1 : ℂ) else 0) -
        (if zToEuc d ((finSnoc w z) k.castSucc) ∈ V k then (1 : ℂ) else 0)) •
        opKernel P ((finSnoc w z) k.castSucc) ((finSnoc w z) k.succ) := by
    rw [finCons_succ, Fin.castSucc_succ, finCons_succ, finCons_succ,
      opKernel_opComm_indicatorOp]
  simp_rw [htail]
  rw [list_prod_ofFn_smul, mul_smul_comm]
  rfl

private lemma opProdIntegrand_norm_le {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {V : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hV : IsTransverse V) :
    ∃ Ctot : ℝ, 0 ≤ Ctot ∧ ∀ (y : Fin d → ℤ) (x : Fin (d + 1) → (Fin d → ℤ)),
      ‖opProdIntegrand P V y x‖ ≤
        Ctot * ((jBracket (zToEuc d (y - x 0))) ^ (-((d : ℝ) + 1)) *
          ((jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) *
            ∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-((d : ℝ) + 1)))) := by
  obtain ⟨C, M, hC, hM, hA⟩ := (isControlled_iff (cochainA V)).mp (isControlled_cochainA hV)
  let N : ℕ := Nat.ceil M + d + 1
  have hMN_exp : M - (N : ℝ) ≤ -((d : ℝ) + 1) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (N : ℝ) = (Nat.ceil M : ℝ) + (d : ℝ) + 1 := by simp [N]
    linarith
  obtain ⟨C₀, hC₀, hP₀⟩ := (isShortRangeProjector_iff P).mp hP |>.2 (d + 1)
  obtain ⟨CN, hCN, hPN⟩ := (isShortRangeProjector_iff P).mp hP |>.2 N
  refine ⟨C * C₀ * CN ^ d * (2 * (d : ℝ) + 1) ^ M, by positivity, fun y x ↦ ?_⟩
  have hdiam_M : (jBracketReal (cochainDiam x)) ^ M ≤
      (2 * (d : ℝ) + 1) ^ M *
        ∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ M := by
    have hpow := Real.rpow_le_rpow (jBracketReal_pos _).le
      (jBracketReal_cochainDiam_le_prod x) (by linarith : 0 ≤ M)
    rw [Real.mul_rpow (by positivity)
      (Finset.prod_nonneg fun _ _ ↦ (jBracket_pos _).le),
      prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ (jBracket_pos _).le) M] at hpow
    exact hpow
  have hprod_P :
      ‖(List.ofFn (fun k : Fin d ↦ opKernel P (x k.castSucc) (x k.succ))).prod‖ ≤
        CN ^ d * ∏ k : Fin d,
          (jBracket (zToEuc d (x k.succ - x k.castSucc))) ^ (-(N : ℝ)) := by
    calc ‖(List.ofFn (fun k : Fin d ↦ opKernel P (x k.castSucc) (x k.succ))).prod‖
        ≤ ∏ k : Fin d, ‖opKernel P (x k.castSucc) (x k.succ)‖ := norm_list_prod_ofFn_le _
      _ ≤ ∏ k : Fin d, CN * (jBracket (zToEuc d (x k.succ - x k.castSucc))) ^ (-(N : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
          rw [← jBracket_sub_symm (x k.castSucc) (x k.succ)]
          exact hPN (x k.castSucc) (x k.succ)
      _ = CN ^ d * ∏ k : Fin d,
            (jBracket (zToEuc d (x k.succ - x k.castSucc))) ^ (-(N : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcancel :
      (∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ M) *
        (∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ))) ≤
      ∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-((d : ℝ) + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (jBracket_pos _).le _)
        (Real.rpow_nonneg (jBracket_pos _).le _))
      fun i _ ↦ ?_
    rw [← Real.rpow_add (jBracket_pos _)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_jBracket _) (by linarith)
  have hA_bd : ‖cochainA V x‖ ≤
      C * (2 * (d : ℝ) + 1) ^ M *
        (∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ M) *
        (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := by
    calc ‖cochainA V x‖
        ≤ C * (jBracketReal (cochainDiam x)) ^ M *
            (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := hA x
      _ ≤ C * ((2 * (d : ℝ) + 1) ^ M *
            ∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ M) *
            (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam_M (by linarith))
            (Real.rpow_nonneg (jBracket_pos _).le _)
      _ = _ := by ring
  have hP_bd : ‖opKernel P y (x 0)‖ ≤ C₀ * (jBracket (zToEuc d (y - x 0))) ^ (-((d : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hP₀ y (x 0)
  have hop_bd : ‖opKernel P y (x 0) ∘L
        (List.ofFn (fun k : Fin d ↦ opKernel P (x k.castSucc) (x k.succ))).prod‖ ≤
      (C₀ * (jBracket (zToEuc d (y - x 0))) ^ (-((d : ℝ) + 1))) *
        (CN ^ d * ∏ k : Fin d,
          (jBracket (zToEuc d (x k.succ - x k.castSucc))) ^ (-(N : ℝ))) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hP_bd hprod_P (norm_nonneg _)
      (mul_nonneg hC₀.le (Real.rpow_nonneg (jBracket_pos _).le _)))
  have hA_nn : 0 ≤ C * (2 * (d : ℝ) + 1) ^ M *
      (∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ M) *
      (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (jBracket_pos _).le _))
      (Real.rpow_nonneg (jBracket_pos _).le _)
  dsimp only [opProdIntegrand]
  rw [norm_smul]
  calc ‖cochainA V x‖ * ‖opKernel P y (x 0) ∘L
          (List.ofFn (fun k : Fin d ↦ opKernel P (x k.castSucc) (x k.succ))).prod‖
      ≤ (C * (2 * (d : ℝ) + 1) ^ M *
            (∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ M) *
            (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1))) *
          ((C₀ * (jBracket (zToEuc d (y - x 0))) ^ (-((d : ℝ) + 1))) *
            (CN ^ d * ∏ k : Fin d,
              (jBracket (zToEuc d (x k.succ - x k.castSucc))) ^ (-(N : ℝ)))) :=
        mul_le_mul hA_bd hop_bd (norm_nonneg _) hA_nn
    _ = (C * C₀ * CN ^ d * (2 * (d : ℝ) + 1) ^ M) *
          ((jBracket (zToEuc d (y - x 0))) ^ (-((d : ℝ) + 1)) *
            ((jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) *
              ((∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ M) *
                (∏ i : Fin d, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)))))) := by
        ring
    _ ≤ (C * C₀ * CN ^ d * (2 * (d : ℝ) + 1) ^ M) *
          ((jBracket (zToEuc d (y - x 0))) ^ (-((d : ℝ) + 1)) *
            ((jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) *
              ∏ i : Fin d,
                (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-((d : ℝ) + 1)))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcancel (Real.rpow_nonneg (jBracket_pos _).le _))
            (Real.rpow_nonneg (jBracket_pos _).le _))
          (by positivity)

private lemma summable_norm_opProdIntegrand {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {V : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hV : IsTransverse V) :
    Summable (fun p : (Fin d → ℤ) × (Fin (d + 1) → (Fin d → ℤ)) ↦
      ‖opProdIntegrand P V p.1 p.2‖) := by
  obtain ⟨Ctot, hCtot, hle⟩ := opProdIntegrand_norm_le hP hV
  let w : (Fin d → ℤ) → ℝ := fun u ↦ (jBracket (zToEuc d u)) ^ (-((d : ℝ) + 1))
  have hw0 (u : Fin d → ℤ) : 0 ≤ w u := Real.rpow_nonneg (jBracket_pos _).le _
  have h1 := summable_fin_prod_of_nonneg (k := d) hw0 (summable_jBracket_inv_d_add_one d)
  have h2 := summable_prod_mul hw0 (fun q ↦ Finset.prod_nonneg fun i _ ↦ hw0 (q i))
    (summable_jBracket_inv_d_add_one d) h1
  have h3 := (summable_prod_mul hw0
    (fun r : (Fin d → ℤ) × (Fin d → (Fin d → ℤ)) ↦
      mul_nonneg (hw0 r.1) (Finset.prod_nonneg fun i _ ↦ hw0 (r.2 i)))
    (summable_jBracket_inv_d_add_one d) h2).mul_left Ctot
  have hcomp := (jointDiffEquiv d).summable_iff.mpr h3
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hle p.1 p.2) hcomp

private def finSnocEquiv (d : ℕ) :
    (Fin d → ℤ) × (Fin d → (Fin d → ℤ)) ≃ (Fin (d + 1) → (Fin d → ℤ)) where
  toFun p := finSnoc p.2 p.1
  invFun x := (x (Fin.last d), fun i : Fin d ↦ x i.castSucc)
  left_inv p := by
    ext1
    · exact finSnoc_last p.2 p.1
    · ext i a
      exact congrArg (fun v : Fin d → ℤ ↦ v a) (finSnoc_castSucc p.2 p.1 i)
  right_inv x := by
    ext r a
    cases r using Fin.lastCases with
    | last => exact congrArg (fun v : Fin d → ℤ ↦ v a) (finSnoc_last _ _)
    | cast i => exact congrArg (fun v : Fin d → ℤ ↦ v a) (finSnoc_castSucc _ _ i)

private def snocSplitEquiv (d : ℕ) :
    ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → (Fin d → ℤ)) ≃
      (Fin d → ℤ) × (Fin (d + 1) → (Fin d → ℤ)) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongrRight fun _ ↦ finSnocEquiv d)

private lemma snocSplitEquiv_apply (d : ℕ)
    (p : ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → (Fin d → ℤ))) :
    snocSplitEquiv d p = (p.1.1, finSnoc p.2 p.1.2) := rfl

private lemma summable_opKernel_opProd {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {V : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hV : IsTransverse V) :
    Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖opKernel (P ∘L (List.ofFn (fun i : Fin d ↦ opComm P (indicatorOp d m (V i)))).prod)
        p.1 p.2‖) := by
  let T : Fin d → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m) :=
    fun i ↦ opComm P (indicatorOp d m (V i))
  have hjoint : Summable (fun q : ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → (Fin d → ℤ)) ↦
      ‖opProdIntegrand P V q.1.1 (finSnoc q.2 q.1.2)‖) := by
    have h := (snocSplitEquiv d).summable_iff.mpr (summable_norm_opProdIntegrand hP hV)
    simpa only [Function.comp_def, snocSplitEquiv_apply] using h
  have hsum_w := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hjoint).2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsum_w
  let A : Fin (d + 1) → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m) := finCons P T
  have hA : ∀ i, HasKernelDecay (A i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hasKernelDecay_of_isShortRangeProjector hP
    | succ j => exact hasKernelDecay_opComm_indicatorOp hP (V j)
  have hhas := hasSum_kernelProdTerm A hA p.1 p.2
  have hprod_eq : (List.ofFn A).prod = P ∘L (List.ofFn T).prod := by
    rw [List.ofFn_succ, List.prod_cons]; rfl
  rw [hprod_eq] at hhas
  rw [← hhas.tsum_eq]
  have hnorm_sum : Summable (fun w : Fin d → (Fin d → ℤ) ↦
      ‖opProdIntegrand P V p.1 (finSnoc w p.2)‖) :=
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hjoint).1 p
  have htsum_eq : (∑' w, kernelProdTerm A p.1 p.2 w) =
      ∑' w, opProdIntegrand P V p.1 (finSnoc w p.2) :=
    tsum_congr fun w ↦ kernelProdTerm_opComm_eq P V p.1 p.2 w
  rw [htsum_eq]
  exact norm_tsum_le_tsum_norm hnorm_sum

/-- For a short-range projector `P` and a transverse family `V`, the product
`P ∘L ∏_i [P, 1_{V_i}]` belongs to the trace-class ideal. -/
theorem opProd_mem_traceClass_of_transverse {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {V : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hV : IsTransverse V) :
    (P ∘L (List.ofFn (fun i : Fin d ↦ opComm P (indicatorOp d m (V i)))).prod) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeHilbert d m) (LatticeHilbert d m)).finiteSubmodule :=
  mem_traceClass_of_summable_opKernel _ (summable_opKernel_opProd hP hV)

/-- Trace expansion for the product of commutators `P ∘L ∏_i [P, 1_{V_i}]`. -/
theorem operatorTrace_opProd_eq_tauP_cochainA {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {V : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hV : IsTransverse V) :
    (P ∘L (List.ofFn (fun i : Fin d ↦ opComm P (indicatorOp d m (V i)))).prod).operatorTrace =
      tauP P (cochainA V) := by
  let T : Fin d → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m) :=
    fun i ↦ opComm P (indicatorOp d m (V i))
  let A : Fin (d + 1) → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m) := finCons P T
  have hA : ∀ i, HasKernelDecay (A i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hasKernelDecay_of_isShortRangeProjector hP
    | succ j => exact hasKernelDecay_opComm_indicatorOp hP (V j)
  rw [operatorTrace_eq_tsum_opKernel _ (summable_opKernel_opProd hP hV)]
  have hrow (y : Fin d → ℤ) :
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
          (opKernel (P ∘L (List.ofFn T).prod) y y).toLinearMap =
        ∑' w : Fin d → (Fin d → ℤ),
          cochainA V (finSnoc w y) * piKernel P (finSnoc w y) := by
    have hhas := hasSum_kernelProdTerm A hA y y
    have hprod_eq : (List.ofFn A).prod = P ∘L (List.ofFn T).prod := by
      rw [List.ofFn_succ, List.prod_cons]; rfl
    rw [hprod_eq] at hhas
    have htr := (hhas.mapL (traceCLM m)).tsum_eq
    rw [traceCLM_apply] at htr
    rw [← htr]
    refine tsum_congr fun w ↦ ?_
    rw [traceCLM_apply, kernelProdTerm_opComm_eq, opProdIntegrand]
    let x : Fin (d + 1) → (Fin d → ℤ) := finSnoc w y
    have hx_last : x (Fin.last d) = y := finSnoc_last w y
    let R : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
      (List.ofFn (fun k : Fin d ↦ opKernel P (x k.castSucc) (x k.succ))).prod
    have hlast_prod :
        (List.ofFn (fun i : Fin (d + 1) ↦ opKernel P (x i) (x (i + 1)))).prod =
          R * opKernel P (x (Fin.last d)) (x 0) := by
      rw [List.ofFn_succ', List.prod_concat]
      have hlast : Fin.last d + 1 = (0 : Fin (d + 1)) := by ext; simp
      have hcast (i : Fin d) : i.castSucc + 1 = i.succ := by
        have hd1 : 1 < d + 1 := Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Fin.val_castSucc, Fin.val_succ,
          Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < d + 1 from i.succ.isLt)]
      simp [R, hlast, hcast]
    have hmul_tr :
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
            (opKernel P y (x 0) ∘L R).toLinearMap =
          LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
            (R * opKernel P (x (Fin.last d)) (x 0)).toLinearMap := by
      rw [← hx_last]
      change LinearMap.trace ℂ _ (opKernel P (x (Fin.last d)) (x 0) * R).toLinearMap =
        LinearMap.trace ℂ _ (R * opKernel P (x (Fin.last d)) (x 0)).toLinearMap
      rw [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul]
      exact LinearMap.trace_mul_comm ℂ _ _
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, piKernel_def, hlast_prod]
    exact congrArg (cochainA V x * ·) hmul_tr
  change (∑' y : Fin d → ℤ,
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
        (opKernel (P ∘L (List.ofFn T).prod) y y).toLinearMap) = _
  simp_rw [hrow]
  have hs : Summable (fun p : (Fin d → ℤ) × (Fin d → (Fin d → ℤ)) ↦
      cochainA V (finSnocEquiv d p) * piKernel P (finSnocEquiv d p)) :=
    (finSnocEquiv d).summable_iff.mpr (summable_mul_piKernel hP (isControlled_cochainA hV))
  change (∑' (y : Fin d → ℤ) (w : Fin d → (Fin d → ℤ)),
      cochainA V (finSnocEquiv d (y, w)) * piKernel P (finSnocEquiv d (y, w))) =
    tauP P (cochainA V)
  rw [← hs.tsum_prod' (fun y ↦ hs.prod_factor y),
    (finSnocEquiv d).tsum_eq (fun x ↦ cochainA V x * piKernel P x), tauP_def]

/-! ### Trace-class property and cochain representation of `geometricKubo` -/

private lemma comp_smul_sum {d m : ℕ}
    (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m) (c : ℂ)
    (g : Equiv.Perm (Fin d) → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m)) :
    P ∘L (c • ∑ σ : Equiv.Perm (Fin d), g σ) =
      c • ∑ σ : Equiv.Perm (Fin d), P ∘L g σ := by
  change P * (c • ∑ σ, g σ) = c • ∑ σ, P * g σ
  rw [mul_smul_comm, Finset.mul_sum]

private lemma operatorTrace_finset_sum_of_mem_traceClass {ι : Type*} {d m : ℕ}
    (s : Finset ι) {f : ι → (LatticeHilbert d m →L[ℂ] LatticeHilbert d m)}
    (hf : ∀ i ∈ s, f i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeHilbert d m) (LatticeHilbert d m)).finiteSubmodule) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has,
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For a short-range projector `P` and a transverse family `U`, the operator entering the
geometric Kubo formula belongs to the trace-class ideal. -/
theorem geometricKubo_mem_traceClass {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    (P ∘L opWedge (fun j ↦ opComm P (indicatorOp d m (U j)))) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeHilbert d m) (LatticeHilbert d m)).finiteSubmodule := by
  rw [opWedge_def, comp_smul_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  rw [ContinuousLinearMap.comp_smul]
  exact Submodule.smul_mem _ _
    (opProd_mem_traceClass_of_transverse hP (isTransverse_comp_perm hU σ))

/-- Cochain representation of the geometric Kubo formula: `c_U(P) = τ_P(φ_U)`. -/
theorem geometricKubo_eq_tauP_cochainPhi {d m : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    geometricKubo P U = tauP P (cochainPhi U) := by
  rw [geometricKubo_def, opWedge_def, comp_smul_sum]
  simp_rw [ContinuousLinearMap.comp_smul]
  rw [ContinuousLinearMap.operatorTrace_smul, operatorTrace_finset_sum_of_mem_traceClass]
  · simp_rw [ContinuousLinearMap.operatorTrace_smul]
    have hterm (σ : Equiv.Perm (Fin d)) :
        (P ∘L (List.ofFn (fun i : Fin d ↦
          opComm P (indicatorOp d m (U (σ i))))).prod).operatorTrace =
          tauP P (cochainA (U ∘ σ)) :=
      operatorTrace_opProd_eq_tauP_cochainA hP (isTransverse_comp_perm hU σ)
    simp_rw [hterm]
    rw [cochainPhi_eq_sum_cochainA U, tauP_smul, tauP_finset_sum hP]
    · simp only [tauP_smul]
    · exact fun σ _ ↦ isControlled_smul _ (isControlled_cochainA (isTransverse_comp_perm hU σ))
  · exact fun σ _ ↦ Submodule.smul_mem _ _
      (opProd_mem_traceClass_of_transverse hP (isTransverse_comp_perm hU σ))

end Papers.arxiv_2610_16208

end
