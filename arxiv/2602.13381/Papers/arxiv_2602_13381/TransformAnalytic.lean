/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_13381.HolomorphicMV
public import Papers.arxiv_2602_13381.ProblemDefs

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Holomorphic
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Analyticity of $Z$-Transforms and $C$-Resolvents (`arXiv:2602.13381`)

This module formalizes weak and local polydisc holomorphicity and termwise partial differentiation
of the multidimensional vector-valued $Z$-transform (Section 2, `L307–L312`), together with the
$C$-resolvent holomorphicity criterion (`Remark pokazna`, `L687–L690`) inside
`namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section HolomorphicAndDerivatives

private lemma prod_add_eq_sum_bool {n : ℕ} (a b : Fin n → ℝ) :
    ∏ i : Fin n, (a i + b i) = ∑ s : Fin n → Bool, ∏ i : Fin n, if s i then a i else b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun j ↦ a j.succ) (fun j ↦ b j.succ)]
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← e.sum_comp]
    have hsplit : (∑ p : Bool × (Fin n → Bool),
        ∏ i : Fin (n + 1), if (e p) i then a i else b i) =
        ∑ b₀ : Bool, ∑ s' : Fin n → Bool,
          (if b₀ then a 0 else b 0) * ∏ j : Fin n, if s' j then a j.succ else b j.succ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Fin.prod_univ_succ]; simp [e]
    rw [hsplit, Fintype.sum_bool, ← Finset.mul_sum, ← Finset.mul_sum, ← add_mul]; simp

private lemma exists_closedPolydisc_sub_and_lt_norm {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ R : ℝ, 0 < R ∧ closedPolydisc z₀ (fun _ ↦ R) ⊆ Ω ∧
      ∀ i : Fin n, z₀ i ≠ 0 → R < ‖z₀ i‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ z₀ i ≠ 0
  let R : ℝ := if h : S.Nonempty then min (δ / 2) ((S.inf' h fun i ↦ ‖z₀ i‖) / 2) else δ / 2
  have hR_pos : 0 < R := by
    dsimp [R]; split_ifs with h
    · exact lt_min (half_pos hδ) (half_pos ((Finset.lt_inf'_iff _).2 fun i hi ↦
        norm_pos_iff.2 (Finset.mem_filter.1 hi).2))
    · exact half_pos hδ
  have hR_le : R ≤ δ / 2 := by dsimp [R]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  refine ⟨R, hR_pos, fun w hw ↦ hball (Metric.mem_ball.2 ((dist_pi_le_iff hR_pos.le).2 (fun i ↦ by
      simpa [dist_eq_norm] using (mem_closedPolydisc.1 hw) i) |>.trans_lt
    (hR_le.trans_lt (half_lt_self hδ)))), fun i hi ↦ ?_⟩
  have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  have hS : S.Nonempty := ⟨i, hiS⟩
  have hR_lt : R ≤ (S.inf' hS fun j ↦ ‖z₀ j‖) / 2 := by
    dsimp [R]; rw [dite_eq_left hS]; exact min_le_right _ _
  have hle_i : S.inf' hS (fun j ↦ ‖z₀ j‖) ≤ ‖z₀ i‖ := Finset.inf'_le _ hiS
  linarith [norm_pos_iff.2 hi]

private lemma mvNormZPow_le_corners_of_mem_closedPolydisc {n : ℕ} {z₀ : Fin n → ℂ} {R : ℝ}
    (hR : 0 < R) (hR_lt : ∀ i : Fin n, z₀ i ≠ 0 → R < ‖z₀ i‖) :
    ∃ corner : (Fin n → Bool) → (Fin n → ℂ),
      (∀ s, corner s ∈ closedPolydisc z₀ (fun _ ↦ R)) ∧
      ∀ {k : Fin n → ℤ}, ZPowDefined z₀ (-k) →
        ∀ ζ ∈ closedPolydisc z₀ (fun _ ↦ R),
          mvNormZPow ζ (-k) ≤ ∑ s : Fin n → Bool, mvNormZPow (corner s) (-k) := by
  let u : Fin n → ℂ := fun i ↦ if z₀ i = 0 then (R : ℂ) else (1 + R / ‖z₀ i‖ : ℂ) * z₀ i
  let w : Fin n → ℂ := fun i ↦ if z₀ i = 0 then (R : ℂ) else (1 - R / ‖z₀ i‖ : ℂ) * z₀ i
  let corner : (Fin n → Bool) → (Fin n → ℂ) := fun s i ↦ if s i then u i else w i
  have h_mem (i : Fin n) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ‖(if z₀ i = 0 then (R : ℂ) else (1 + σ * R / ‖z₀ i‖ : ℂ) * z₀ i) - z₀ i‖ = R := by
    by_cases hzi : z₀ i = 0
    · simp [hzi, abs_of_pos hR]
    · have hni : ‖z₀ i‖ ≠ 0 := norm_ne_zero_iff.2 hzi
      simp only [hzi, ↓reduceIte]
      rw [show (1 + (σ : ℂ) * (R : ℂ) / (‖z₀ i‖ : ℂ)) * z₀ i - z₀ i =
          ((σ * R / ‖z₀ i‖ : ℝ) : ℂ) * z₀ i by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hR, abs_of_pos (norm_pos_iff.2 hzi),
        show |σ| = 1 from by rcases hσ with rfl | rfl <;> norm_num, one_mul, div_mul_cancel₀ _ hni]
  have hu_norm (i) : ‖u i‖ = ‖z₀ i‖ + R := by
    by_cases hzi : z₀ i = 0
    · simp [u, hzi, abs_of_pos hR]
    · have hni : ‖z₀ i‖ ≠ 0 := norm_ne_zero_iff.2 hzi
      simp only [u, hzi, ↓reduceIte, norm_mul]
      rw [show (1 + (R : ℂ) / (‖z₀ i‖ : ℂ)) = ((1 + R / ‖z₀ i‖ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [hni]
  have hw_norm (i) : ‖w i‖ = if z₀ i = 0 then R else ‖z₀ i‖ - R := by
    by_cases hzi : z₀ i = 0
    · simp [w, hzi, abs_of_pos hR]
    · have hni : ‖z₀ i‖ ≠ 0 := norm_ne_zero_iff.2 hzi
      have hnn : 0 ≤ 1 - R / ‖z₀ i‖ :=
        sub_nonneg.2 ((div_le_one (norm_pos_iff.2 hzi)).2 (hR_lt i hzi).le)
      simp only [w, hzi, ↓reduceIte, norm_mul]
      rw [show (1 - (R : ℂ) / (‖z₀ i‖ : ℂ)) = ((1 - R / ‖z₀ i‖ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hnn]
      field_simp [hni]
  refine ⟨corner, fun s ↦ mem_closedPolydisc.2 fun i ↦ ?_, fun {k} hzk ζ hζ ↦ ?_⟩
  · cases hsi : s i <;> simp only [corner, hsi, ↓reduceIte]
    · have hw1 := (h_mem i (-1) (Or.inr rfl)).le
      dsimp only [w]
      simpa [neg_one_mul, neg_div, ← sub_eq_add_neg] using hw1
    · simpa [u, one_mul] using (h_mem i 1 (Or.inl rfl)).le
  · rw [mvNormZPow_def]
    have hcoord (i : Fin n) : ‖ζ i‖ ^ (-k i) ≤ ‖u i‖ ^ (-k i) + ‖w i‖ ^ (-k i) := by
      have hζi : ‖ζ i - z₀ i‖ ≤ R := (mem_closedPolydisc.1 hζ) i
      by_cases hzi : z₀ i = 0
      · have hle : ‖ζ i‖ ≤ ‖u i‖ := by simpa [hzi, hu_norm] using hζi
        exact (zpow_le_zpow_left₀ ((zPowDefined_iff _ _).1 hzk i hzi) (norm_nonneg _) hle).trans
          (le_add_of_nonneg_right (zpow_nonneg (norm_nonneg _) _))
      · have hRi := hR_lt i hzi
        have htri : ‖z₀ i‖ ≤ ‖ζ i‖ + ‖ζ i - z₀ i‖ := by
          have := norm_add_le (ζ i) (z₀ i - ζ i); rwa [add_sub_cancel, norm_sub_rev] at this
        have hlo : ‖w i‖ ≤ ‖ζ i‖ := by
          rw [hw_norm, ite_eq_right_iff.2 fun h ↦ absurd h hzi]; linarith
        have hhi : ‖ζ i‖ ≤ ‖u i‖ := by
          rw [hu_norm]
          have := norm_add_le (ζ i - z₀ i) (z₀ i)
          rw [sub_add_cancel] at this; linarith
        have hw_pos : 0 < ‖w i‖ := by
          rw [hw_norm, ite_eq_right_iff.2 fun h ↦ absurd h hzi]; linarith
        rcases le_or_gt 0 (-k i) with hki | hki
        · exact (zpow_le_zpow_left₀ hki (norm_nonneg _) hhi).trans
            (le_add_of_nonneg_right (zpow_nonneg (norm_nonneg _) _))
        · have hk_pos : 0 ≤ k i := by omega
          have h2 : ‖ζ i‖ ^ (-k i) ≤ ‖w i‖ ^ (-k i) := by
            rw [zpow_neg, zpow_neg]
            lift k i to ℕ using hk_pos with m
            rw [zpow_natCast, zpow_natCast]
            exact inv_anti₀ (pow_pos hw_pos m) (pow_le_pow_left₀ hw_pos.le hlo m)
          exact h2.trans (le_add_of_nonneg_left (zpow_nonneg (norm_nonneg _) _))
    calc ∏ i : Fin n, ‖ζ i‖ ^ (-k i)
        ≤ ∏ i : Fin n, (‖u i‖ ^ (-k i) + ‖w i‖ ^ (-k i)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zpow_nonneg (norm_nonneg _) _) fun i _ ↦ hcoord i
      _ = ∑ s : Fin n → Bool, ∏ i : Fin n,
            if s i then ‖u i‖ ^ (-k i) else ‖w i‖ ^ (-k i) := prod_add_eq_sum_bool _ _
      _ = ∑ s : Fin n → Bool, mvNormZPow (corner s) (-k) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [mvNormZPow_def]
            exact Finset.prod_congr rfl fun i _ ↦ by cases hsi : s i <;> simp [corner, hsi]

private lemma differentiableOn_mvZPow_closedPolydisc {n : ℕ} {z₀ : Fin n → ℂ} {R : ℝ}
    (hR_lt : ∀ i : Fin n, z₀ i ≠ 0 → R < ‖z₀ i‖)
    {a : Fin n → ℤ} (hza : ZPowDefined z₀ a) :
    DifferentiableOn ℂ (fun ζ ↦ mvZPow ζ a) (polydisc z₀ R) ∧
      ContinuousOn (fun ζ ↦ mvZPow ζ a) (closedPolydisc z₀ (fun _ ↦ R)) := by
  have hdiff_coord (i : Fin n) (ζ : Fin n → ℂ) (hζ : ζ ∈ closedPolydisc z₀ (fun _ ↦ R)) :
      DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ w i ^ a i) ζ := by
    by_cases hzi : z₀ i = 0
    · have hai : 0 ≤ a i := (zPowDefined_iff _ _).1 hza i hzi
      lift a i to ℕ using hai with m
      simpa only [zpow_natCast] using (differentiableAt_apply i ζ).fun_pow m
    · have htri := norm_add_le (ζ i) (z₀ i - ζ i)
      rw [add_sub_cancel, norm_sub_rev] at htri
      have hne : ζ i ≠ 0 := norm_pos_iff.1 (by linarith [(mem_closedPolydisc.1 hζ) i, hR_lt i hzi])
      exact (differentiableAt_apply i ζ).zpow (Or.inl hne)
  have hda (ζ : Fin n → ℂ) (hζ : ζ ∈ closedPolydisc z₀ (fun _ ↦ R)) :
      DifferentiableAt ℂ (fun w ↦ mvZPow w a) ζ := by
    simp only [mvZPow_def]
    exact (HasFDerivAt.finsetProd fun i _ ↦ (hdiff_coord i ζ hζ).hasFDerivAt).differentiableAt
  exact ⟨fun ζ hζ ↦
      (hda ζ (mem_closedPolydisc.2 fun j ↦ ((mem_polydisc.1 hζ) j).le)).differentiableWithinAt,
    fun ζ hζ ↦ (hda ζ hζ).continuousAt.continuousWithinAt⟩

private lemma seminorm_tsum_sub_sum_le_loc {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSub X] {f : ι → X} (hf : Summable f) (p : Seminorm ℂ X)
    (hp : Continuous p) {M : ι → ℝ} (hbd : ∀ i, p (f i) ≤ M i) (s : Finset ι)
    {η : ℝ} (hs : ∀ t : Finset ι, Disjoint t s → ∑ i ∈ t, M i ≤ η) :
    p (∑' i, f i - ∑ i ∈ s, f i) ≤ η := by
  classical
  refine le_of_tendsto ((hp.continuousAt.comp
    (continuousAt_id.sub continuousAt_const)).tendsto.comp hf.hasSum)
    (Filter.eventually_atTop.2 ⟨s, fun t hst ↦ ?_⟩)
  change p (∑ i ∈ t, f i - ∑ i ∈ s, f i) ≤ η
  rw [← Finset.sum_sdiff hst, add_sub_cancel_right]
  exact (Finset.le_sum_of_subadditive p (map_zero _).le (map_add_le_add _) _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hbd i).trans (hs _ Finset.sdiff_disjoint))

private lemma descFactorial_cast_complex (a k : ℕ) :
    ((a.descFactorial k : ℕ) : ℂ) = ∏ j ∈ Finset.range k, ((a : ℂ) - (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases hka : k ≤ a
    · rw [Nat.cast_sub hka]
    · have ha := Nat.lt_of_not_ge hka
      rw [Nat.sub_eq_zero_of_le ha.le, Nat.cast_zero, mul_zero,
        Finset.prod_eq_zero (Finset.mem_range.2 ha) (sub_self (a : ℂ)), zero_mul]

private lemma iteratedDeriv_zpow_eq (e : ℤ) (m : ℕ) {c : ℂ} (hc : c ≠ 0 ∨ 0 ≤ e) :
    iteratedDeriv m (fun w : ℂ ↦ w ^ e) c =
      (∏ j ∈ Finset.range m, ((e : ℂ) - (j : ℂ))) * c ^ (e - (m : ℤ)) := by
  rcases hc with hne | hnn
  · induction m generalizing c with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hne)
        (fun w hw ↦ ih hw)).deriv_eq,
        ((hasDerivAt_zpow (e - (m : ℤ)) c (Or.inl hne)).const_mul _).deriv,
        Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
        show e - ((m : ℤ) + 1) = e - (m : ℤ) - 1 by ring]
      push_cast; ring
  · lift e to ℕ using hnn with a
    simp only [zpow_natCast, Int.cast_natCast, iteratedDeriv_pow, descFactorial_cast_complex]
    by_cases hma : m ≤ a
    · rw [← zpow_natCast, Int.ofNat_sub hma]
    · have ha := Nat.lt_of_not_ge hma
      rw [Finset.prod_eq_zero (Finset.mem_range.2 ha) (sub_self (a : ℂ)), zero_mul, zero_mul]

private lemma iteratedComplexDeriv_smul_const {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball c R)) (y : X) (m : ℕ) :
    ∀ w ∈ Metric.ball c R,
      LocallyConvex.iteratedComplexDeriv m (fun u ↦ g u • y) w = iteratedDeriv m g w • y := by
  induction m with
  | zero => intro w _; rfl
  | succ m ih =>
    intro w hw
    rw [LocallyConvex.iteratedComplexDeriv_succ, complexDeriv_eq_deriv_tvs, iteratedDeriv_succ,
      LocallyConvex.deriv_congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) ih)]
    have hgm := differentiableOn_iteratedComplexDeriv_of_seqComplete Metric.isOpen_ball hg m
    have heq : EqOn (LocallyConvex.iteratedComplexDeriv m g) (iteratedDeriv m g)
        (Metric.ball c R) := fun u _ ↦ by
      rw [iteratedComplexDeriv_eq_iterate_deriv, iteratedDeriv_eq_iterate]
    have hgm' : DifferentiableAt ℂ (iteratedDeriv m g) w :=
      (hgm.congr heq.symm).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    have hdrv := LocallyConvex.hasDerivAt_smul_tvs hgm'.hasDerivAt
      (LocallyConvex.hasDerivAt_const_tvs y w)
    rw [smul_zero, add_zero] at hdrv
    exact LocallyConvex.hasDerivAt_deriv_eq hdrv

private lemma partialDeriv_prod_smul {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} (v : Fin n → ℕ) (φ : Fin n → ℂ → ℂ) (z : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hφ : ∀ i : Fin n, DifferentiableOn ℂ (φ i) (Metric.ball (z i) R)) (x : X) :
    partialDeriv v (fun ζ ↦ (∏ i : Fin n, φ i (ζ i)) • x) z =
      (∏ i : Fin n, iteratedDeriv (v i) (φ i) (z i)) • x := by
  induction n generalizing X with
  | zero => simp [partialDeriv_zero]
  | succ n ih =>
    rw [partialDeriv_succ, Fin.prod_univ_succ]
    have hev : (fun ζ₀ ↦ partialDeriv (Fin.tail v)
          (fun ζ' ↦ (∏ i : Fin (n + 1), φ i (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ' i)) • x)
          (Fin.tail z)) =ᶠ[𝓝 (z 0)]
        fun ζ₀ ↦ φ 0 ζ₀ • ((∏ j : Fin n, iteratedDeriv (v j.succ) (φ j.succ) (z j.succ)) • x) := by
      refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
        fun ζ₀ _ ↦ ?_
      have hrew : (fun ζ' : Fin n → ℂ ↦
            (∏ i : Fin (n + 1), φ i (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ' i)) • x) =
          fun ζ' ↦ (∏ j : Fin n, φ j.succ (ζ' j)) • (φ 0 ζ₀ • x) := funext fun ζ' ↦ by
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul]
        exact smul_comm _ _ _
      rw [hrew, ih (Fin.tail v) (fun j ↦ φ j.succ) (Fin.tail z) (fun j ↦ hφ j.succ) (φ 0 ζ₀ • x)]
      exact smul_comm _ _ _
    rw [LocallyConvex.iteratedComplexDeriv_congr_of_eventuallyEq (v 0) hev,
      iteratedComplexDeriv_smul_const (hφ 0) _ (v 0) (z 0) (Metric.mem_ball_self hR), smul_smul]

/-- Weak holomorphicity of the multidimensional $Z$-transform `zTransform D f` on an open
convergence domain `Ω ⊆ ℂⁿ`. -/
theorem isWeaklyHolomorphicOnMV_zTransform {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (hΩ : IsOpen Ω) (hf : HasZTransformOn D Ω f) :
    IsWeaklyHolomorphicOnMV (zTransform D f) Ω := by
  have hf_def := (hasZTransformOn_def D Ω f).1 hf
  rw [isWeaklyHolomorphicOnMV_def]; refine ⟨hΩ, fun ℓ z₀ hz₀ ↦ ?_⟩
  obtain ⟨R, hR, hcb, hR_lt⟩ := exists_closedPolydisc_sub_and_lt_norm hΩ hz₀
  obtain ⟨corner, hcorner_mem, hcorner_bd⟩ := mvNormZPow_le_corners_of_mem_closedPolydisc hR hR_lt
  have hzk0 (k : D) : ZPowDefined z₀ (-k.1) :=
    ((hasZTransformAt_def D f z₀).1 (hf_def.2.2 z₀ hz₀)).1 k.1 k.2
  let M : D → ℝ := fun k ↦ ∑ s : Fin n → Bool, ‖ℓ (f k.1)‖ * mvNormZPow (corner s) (-k.1)
  have hM : Summable M := summable_sum fun s _ ↦ by
    have hcs := ((hasZTransformAt_def D f (corner s)).1
      (hf_def.2.2 (corner s) (hcb (hcorner_mem s)))).2
      ((normSeminorm ℂ ℂ).comp ℓ.toLinearMap) (continuous_norm.comp ℓ.continuous)
    exact hcs.congr fun k ↦ by simp [Seminorm.comp_apply]
  let g : D → (Fin n → ℂ) → ℂ := fun k ζ ↦ mvZPow ζ (-k.1) * ℓ (f k.1)
  have hbd (ζ : Fin n → ℂ) (hζ : ζ ∈ polydisc z₀ R) (k : D) : ‖g k ζ‖ ≤ M k := by
    dsimp only [g, M]
    rw [norm_mul, norm_mvZPow, mul_comm (mvNormZPow ζ (-k.1)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcorner_bd (hzk0 k) ζ
      (mem_closedPolydisc.2 fun i ↦ ((mem_polydisc.1 hζ) i).le)) (norm_nonneg _)
  have hunif : TendstoUniformlyOn (fun s : Finset D ↦ fun ζ ↦ ∑ k ∈ s, g k ζ)
      (fun ζ ↦ ℓ (zTransform D f ζ)) atTop (polydisc z₀ R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hM (δ / 2) (half_pos hδ)
    refine eventually_atTop.2 ⟨s₀, fun s hs ζ hζ ↦ ?_⟩
    have hζΩ : ζ ∈ Ω := hcb (mem_closedPolydisc.2 fun i ↦ ((mem_polydisc.1 hζ) i).le)
    have hsum_ℓ := (hf_def.2.2 ζ hζΩ).summable.hasSum.map ℓ ℓ.continuous
    have hts_ℓ : Summable fun k : D ↦ g k ζ := by
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using hsum_ℓ.summable
    have htail := seminorm_tsum_sub_sum_le_loc hts_ℓ (normSeminorm ℂ ℂ) continuous_norm
      (hbd ζ hζ) s fun t hdisj ↦
        (Real.le_norm_self _).trans (hs₀ t (Disjoint.mono_right hs hdisj)).le
    have heq : ℓ (zTransform D f ζ) = ∑' k : D, g k ζ := by
      rw [zTransform_apply]
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using hsum_ℓ.tsum_eq.symm
    rw [dist_eq_norm, heq]
    exact htail.trans_lt (half_lt_self hδ)
  have hdiff := hunif.differentiableOn (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun k _ ↦ (differentiableOn_mvZPow_closedPolydisc hR_lt (hzk0 k)).1.mul_const (ℓ (f k.1)))
    (isOpen_polydisc z₀ R)
  exact (hdiff.differentiableAt ((isOpen_polydisc z₀ R).mem_nhds
    (mem_polydisc.2 fun _ ↦ by simpa using hR))).differentiableWithinAt

/-- Local polydisc power-series holomorphicity of the multidimensional $Z$-transform
`zTransform D f` on an open convergence domain `Ω ⊆ ℂⁿ`. -/
theorem isHolomorphicOnMV_zTransform {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (hΩ : IsOpen Ω) (hf : HasZTransformOn D Ω f) :
    IsHolomorphicOnMV (zTransform D f) Ω :=
  (isHolomorphicOnMV_iff_isWeaklyHolomorphicOnMV (zTransform D f) Ω).2
    (isWeaklyHolomorphicOnMV_zTransform hΩ hf)

/-- Termwise higher-order complex partial differentiation of `zTransform D f` on an open
convergence domain `Ω ⊆ ℂⁿ`, together with unconditional summability of the differentiated series.
-/
theorem partialDeriv_zTransform {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (hΩ : IsOpen Ω) (hf : HasZTransformOn D Ω f) (v : Fin n → ℕ)
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    Summable (fun k : D ↦
      (∏ i : Fin n, (∏ j ∈ Finset.range (v i), (-(k.1 i : ℂ) - (j : ℂ))) *
        (z i) ^ (-k.1 i - (v i : ℤ))) • f k.1) ∧
    partialDeriv v (zTransform D f) z = ∑' k : D,
      (∏ i : Fin n, (∏ j ∈ Finset.range (v i), (-(k.1 i : ℂ) - (j : ℂ))) *
        (z i) ^ (-k.1 i - (v i : ℤ))) • f k.1 := by
  have hf_def := (hasZTransformOn_def D Ω f).1 hf
  obtain ⟨R, hR, hcb, hR_lt⟩ := exists_closedPolydisc_sub_and_lt_norm hΩ hz
  obtain ⟨corner, hcorner_mem, hcorner_bd⟩ := mvNormZPow_le_corners_of_mem_closedPolydisc hR hR_lt
  have hzk (k : D) : ZPowDefined z (-k.1) :=
    ((hasZTransformAt_def D f z).1 (hf_def.2.2 z hz)).1 k.1 k.2
  let r : Fin n → ℝ := fun _ ↦ R / 2
  have hr (i) : 0 < r i := half_pos hR
  let S := Set.pi Set.univ fun i ↦ Metric.sphere (z i) |r i|
  have hS_cl : S ⊆ closedPolydisc z (fun _ ↦ R) := fun ζ hζ ↦ mem_closedPolydisc.2 fun i ↦ by
    have hsp := hζ i (Set.mem_univ i)
    simp only [r, Metric.mem_sphere, dist_eq_norm, abs_of_pos (half_pos hR)] at hsp; linarith
  have hcb_r : closedPolydisc z r ⊆ polydisc z R := fun ζ hζ ↦ mem_polydisc.2 fun i ↦
    ((mem_closedPolydisc.1 hζ) i).trans_lt (half_lt_self hR)
  have hcb_Ω : closedPolydisc z r ⊆ Ω :=
    hcb_r.trans fun _ h ↦ hcb (mem_closedPolydisc.2 fun i ↦ ((mem_polydisc.1 h) i).le)
  let kern : (Fin n → ℂ) → ℂ := fun ζ ↦ ∏ i : Fin n, ((ζ i - z i) ^ (v i + 1))⁻¹
  let g : D → (Fin n → ℂ) → X := fun k ζ ↦ kern ζ • (mvZPow ζ (-k.1) • f k.1)
  have hkern_cont : ContinuousOn kern S :=
    continuousOn_finsetProd Finset.univ fun i _ ↦
      (((continuous_apply i).continuousOn.fun_sub continuousOn_const).fun_pow _).fun_inv₀
        fun ζ hζ ↦ pow_ne_zero _ (norm_pos_iff.1 (by
          have hsp := hζ i (Set.mem_univ i)
          simp only [r, Metric.mem_sphere, dist_eq_norm, abs_of_pos (half_pos hR)] at hsp
          rw [hsp]; exact half_pos hR))
  have hg_cont (k : D) : ContinuousOn (g k) S := hkern_cont.fun_smul
    (((differentiableOn_mvZPow_closedPolydisc hR_lt (hzk k)).2.mono hS_cl).smul continuousOn_const)
  have hkern_norm (ζ : Fin n → ℂ) (hζ : ζ ∈ S) : ‖kern ζ‖ = (R / 2)⁻¹ ^ (n + ∑ i, v i) := by
    dsimp [kern]; rw [norm_prod]
    calc ∏ i : Fin n, ‖((ζ i - z i) ^ (v i + 1))⁻¹‖
        = ∏ i : Fin n, (R / 2)⁻¹ ^ (v i + 1) := Finset.prod_congr rfl fun i _ ↦ by
          have hsp := hζ i (Set.mem_univ i)
          simp only [r, Metric.mem_sphere, dist_eq_norm, abs_of_pos (half_pos hR)] at hsp
          rw [norm_inv, norm_pow, hsp, inv_pow]
      _ = (R / 2)⁻¹ ^ (n + ∑ i, v i) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
  have hbd : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : D → ℝ, Summable M ∧
      ∀ k : D, ∀ ζ ∈ S, p (g k ζ) ≤ M k := fun p hp ↦ by
    let M : D → ℝ := fun k ↦
      (R / 2)⁻¹ ^ (n + ∑ i, v i) * ∑ s : Fin n → Bool, p (f k.1) * mvNormZPow (corner s) (-k.1)
    refine ⟨M, (summable_sum fun s _ ↦ ((hasZTransformAt_def D f (corner s)).1
      (hf_def.2.2 (corner s) (hcb (hcorner_mem s)))).2 p hp).mul_left _, fun k ζ hζ ↦ ?_⟩
    dsimp only [M]
    rw [map_smul_eq_mul, map_smul_eq_mul, norm_mvZPow, hkern_norm ζ hζ,
      mul_comm (mvNormZPow ζ (-k.1)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hcorner_bd (hzk k) ζ (hS_cl hζ)) (apply_nonneg p _))
      (by positivity)
  have htsum_eq (ζ : Fin n → ℂ) (hζ : ζ ∈ S) : (∑' k : D, g k ζ) = kern ζ • zTransform D f ζ := by
    rw [zTransform_apply,
      ← ((hf_def.2.2 ζ (hcb (hS_cl hζ))).summable.hasSum.const_smul (kern ζ)).tsum_eq]
  have hz_in (i : Fin n) : ‖z i - z i‖ < r i := by simpa [r] using half_pos hR
  let C : ℂ := (∏ i : Fin n, ((v i).factorial : ℂ)) * ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹
  have hterm (k : D) : C • iteratedCircleIntegralAt z r (g k) =
      (∏ i : Fin n, (∏ j ∈ Finset.range (v i), (-(k.1 i : ℂ) - (j : ℂ))) *
        (z i) ^ (-k.1 i - (v i : ℤ))) • f k.1 := by
    have hFk_wh : IsWeaklyHolomorphicOnMV (fun ζ ↦ mvZPow ζ (-k.1) • f k.1) (polydisc z R) := by
      rw [isWeaklyHolomorphicOnMV_def]; refine ⟨isOpen_polydisc z R, fun ℓ ↦ ?_⟩
      simp only [map_smul, smul_eq_mul]
      exact (differentiableOn_mvZPow_closedPolydisc hR_lt (hzk k)).1.mul_const (ℓ (f k.1))
    have hcauchy := partialDeriv_eq_cauchy_mv v hFk_wh hcb_r hr hz_in
    rw [smul_smul] at hcauchy
    have hφ_diff (i : Fin n) : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (-k.1 i))
        (Metric.ball (z i) R) := fun w hw ↦ by
      by_cases hzi : z i = 0
      · have hki : 0 ≤ -k.1 i := (zPowDefined_iff _ _).1 (hzk k) i hzi
        lift -k.1 i to ℕ using hki with m
        exact ((differentiableAt_id.fun_pow m).differentiableWithinAt).congr
          (fun _ _ ↦ by simp [zpow_natCast]) (by simp [zpow_natCast])
      · have htri := norm_add_le w (z i - w); rw [add_sub_cancel, norm_sub_rev] at htri
        rw [Metric.mem_ball, dist_eq_norm] at hw
        exact (differentiableAt_id.zpow (Or.inl (norm_pos_iff.1 (by linarith [hR_lt i hzi])))
          ).differentiableWithinAt
    have hpd := partialDeriv_prod_smul v (fun i w ↦ w ^ (-k.1 i)) z hR hφ_diff (f k.1)
    rw [show (fun ζ ↦ (∏ i : Fin n, ζ i ^ (-k.1 i)) • f k.1) =
        fun ζ ↦ mvZPow ζ (-k.1) • f k.1 from funext fun ζ ↦ by simp [mvZPow_def]] at hpd
    rw [← hcauchy, hpd]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hzc : z i ≠ 0 ∨ 0 ≤ -k.1 i :=
      em' (z i = 0) |>.imp_right fun hzi ↦ (zPowDefined_iff _ _).1 (hzk k) i hzi
    rw [iteratedDeriv_zpow_eq (-k.1 i) (v i) hzc]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  have hsumm_ci : Summable fun k : D ↦ iteratedCircleIntegralAt z r (g k) :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      let ⟨M, hM, hMbd⟩ := hbd p hp
      Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg p _)
        (fun k ↦ seminorm_iteratedCircleIntegralAt_le z r (hg_cont k) p hp (hMbd k))
        (hM.mul_left (∏ i : Fin n, 2 * Real.pi * |r i|))
  refine ⟨(hsumm_ci.const_smul C).congr hterm, ?_⟩
  have hz_wh := isWeaklyHolomorphicOnMV_zTransform hΩ hf
  have hF_cauchy := partialDeriv_eq_cauchy_mv v hz_wh hcb_Ω hr hz_in
  have htsum_cont : ContinuousOn (fun ζ ↦ ∑' k : D, g k ζ) S :=
    continuousOn_tsum_of_seminorm_bound hg_cont hbd
  rw [hF_cauchy, smul_smul, ← iteratedCircleIntegralAt_congr z r htsum_cont htsum_eq,
    iteratedCircleIntegralAt_tsum_of_norm_bound z r hg_cont hbd,
    ← (hsumm_ci.hasSum.const_smul C).tsum_eq]
  exact tsum_congr hterm

end HolomorphicAndDerivatives

section PokaznaRemark

private lemma pencilOp_comm_clm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)} {C : X →L[ℂ] X}
    (hC_comm : ∀ j ∈ D, ∀ x ∈ (A j).domain,
      C x ∈ (A j).domain ∧ applyLinearPMap (A j) (C x) = C (applyLinearPMap (A j) x))
    (z : Fin n → ℂ) {x : X} (hx : x ∈ (pencilOp D A z).domain) :
    C x ∈ (pencilOp D A z).domain ∧
      ∀ hCx : C x ∈ (pencilOp D A z).domain,
        pencilOp D A z ⟨C x, hCx⟩ = C (pencilOp D A z ⟨x, hx⟩) := by
  have hx' := mem_pencilOp_domain_iff.1 hx
  refine ⟨mem_pencilOp_domain_iff.2 fun j hj ↦ (hC_comm j hj x (hx' j hj)).1, fun hCx' ↦ ?_⟩
  rw [pencilOp_apply hCx', pencilOp_apply hx, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]; congr 1
  have hxj := hx' j.1 j.2
  have hCxj := mem_pencilOp_domain_iff.1 hCx' j.1 j.2
  rw [← applyLinearPMap_of_mem hCxj, ← applyLinearPMap_of_mem hxj]
  exact (hC_comm j.1 j.2 x hxj).2

private lemma isCResolvent_comm_clm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)} {C R : X →L[ℂ] X}
    (hC_comm : ∀ j ∈ D, ∀ x ∈ (A j).domain,
      C x ∈ (A j).domain ∧ applyLinearPMap (A j) (C x) = C (applyLinearPMap (A j) x))
    (z : Fin n → ℂ) (hres : IsCResolvent (pencilOp D A z) C R) (x : X) :
    R (C x) = C (R x) := by
  obtain ⟨hker, hright⟩ := (isCResolvent_def _ _ _).1 hres
  obtain ⟨hxR, hPx⟩ := hright x
  obtain ⟨hRCx, hPRCx⟩ := hright (C x)
  have ⟨hCRx, hcomm⟩ := pencilOp_comm_clm hC_comm z hxR
  have hker_mem : R (C x) - C (R x) ∈ (pencilOp D A z).ker := by
    rw [LinearPMap.mem_ker_iff]
    refine ⟨⟨R (C x) - C (R x), (pencilOp D A z).domain.sub_mem hRCx hCRx⟩, rfl, ?_⟩
    rw [show (⟨R (C x) - C (R x), (pencilOp D A z).domain.sub_mem hRCx hCRx⟩ :
        (pencilOp D A z).domain) = ⟨R (C x), hRCx⟩ - ⟨C (R x), hCRx⟩ from rfl,
      (pencilOp D A z).map_sub, hPRCx, hcomm hCRx, hPx, sub_self]
  rw [hker] at hker_mem
  exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hker_mem)

private lemma resolvent_eq_hilbert {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)} {C : X →L[ℂ] X}
    {R : (Fin n → ℂ) → (X →L[ℂ] X)} {Ω : Set (Fin n → ℂ)}
    (hres : ∀ z ∈ Ω, IsCResolvent (pencilOp D A z) C (R z))
    (hC_comm : ∀ j ∈ D, ∀ x ∈ (A j).domain,
      C x ∈ (A j).domain ∧ applyLinearPMap (A j) (C x) = C (applyLinearPMap (A j) x))
    {z₀ w : Fin n → ℂ} (hz₀ : z₀ ∈ Ω) (hw : w ∈ Ω) (x : X) :
    C (R w x) = C (R z₀ x) + ∑ j ∈ D.attach,
      (mvZPow z₀ j.1 - mvZPow w j.1) • (R z₀) (applyLinearPMap (A j.1) (R w x)) := by
  obtain ⟨hker_z₀, hright_z₀⟩ := (isCResolvent_def _ _ _).1 (hres z₀ hz₀)
  obtain ⟨_, hright_w⟩ := (isCResolvent_def _ _ _).1 (hres w hw)
  obtain ⟨hwR, hPw⟩ := hright_w x
  have hz₀R : R w x ∈ (pencilOp D A z₀).domain := mem_pencilOp_domain_iff.2
    (mem_pencilOp_domain_iff.1 hwR)
  have h1 : R z₀ (pencilOp D A z₀ ⟨R w x, hz₀R⟩) = C (R w x) := by
    obtain ⟨hRP, hPRP⟩ := hright_z₀ (pencilOp D A z₀ ⟨R w x, hz₀R⟩)
    obtain ⟨hCy, hcomm⟩ := pencilOp_comm_clm hC_comm z₀ hz₀R
    have hker_mem : R z₀ (pencilOp D A z₀ ⟨R w x, hz₀R⟩) - C (R w x) ∈ (pencilOp D A z₀).ker := by
      rw [LinearPMap.mem_ker_iff]
      refine ⟨⟨R z₀ (pencilOp D A z₀ ⟨R w x, hz₀R⟩) - C (R w x),
          (pencilOp D A z₀).domain.sub_mem hRP hCy⟩, rfl, ?_⟩
      rw [show (⟨R z₀ (pencilOp D A z₀ ⟨R w x, hz₀R⟩) - C (R w x),
          (pencilOp D A z₀).domain.sub_mem hRP hCy⟩ : (pencilOp D A z₀).domain) =
          ⟨R z₀ (pencilOp D A z₀ ⟨R w x, hz₀R⟩), hRP⟩ - ⟨C (R w x), hCy⟩ from rfl,
        (pencilOp D A z₀).map_sub, hPRP, hcomm hCy, sub_self]
    rw [hker_z₀] at hker_mem
    exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hker_mem)
  have h2 : R z₀ (pencilOp D A w ⟨R w x, hwR⟩) = C (R z₀ x) := by
    rw [hPw, isCResolvent_comm_clm hC_comm z₀ (hres z₀ hz₀) x]
  have hdiff : pencilOp D A z₀ ⟨R w x, hz₀R⟩ - pencilOp D A w ⟨R w x, hwR⟩ =
      ∑ j ∈ D.attach, (mvZPow z₀ j.1 - mvZPow w j.1) • applyLinearPMap (A j.1) (R w x) := by
    rw [pencilOp_apply hz₀R, pencilOp_apply hwR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← applyLinearPMap_of_mem (mem_pencilOp_domain_iff.1 hwR j.1 j.2), ← sub_smul]
  have hsub := congrArg (R z₀) hdiff
  rw [map_sub, h1, h2, map_sum] at hsub
  simp only [map_smul] at hsub
  rw [← hsub]; abel

/-- Holomorphicity criterion (`Remark pokazna`, `L687–L690`): if the `C`-resolvent `z ↦ R z x`
is continuous on open `Ω` and `z ↦ A_j (R z x)` is weakly holomorphic on `Ω` for all `j ∈ D`,
where `C` is injective and commutes with each `A_j`, then `z ↦ R z x` is weakly holomorphic on `Ω`.
-/
theorem isWeaklyHolomorphicOnMV_resolvent_of_pokazna {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    {C : X →L[ℂ] X} {R : (Fin n → ℂ) → (X →L[ℂ] X)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω)
    (hR_res : ∀ z ∈ Ω, IsCResolvent (pencilOp D A z) C (R z))
    (hC_inj : Function.Injective C)
    (hC_comm : ∀ j ∈ D, ∀ x ∈ (A j).domain,
      C x ∈ (A j).domain ∧ applyLinearPMap (A j) (C x) = C (applyLinearPMap (A j) x))
    (hzpow : ∀ z ∈ Ω, ∀ j ∈ D, ZPowDefined z j)
    (hR_cont : ∀ x, ContinuousOn (fun z ↦ R z x) Ω)
    (hAR_wh : ∀ x, ∀ j ∈ D, IsWeaklyHolomorphicOnMV (fun z ↦ applyLinearPMap (A j) (R z x)) Ω) :
    ∀ x : X, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω := by
  have hmv_diff (j : Fin n → ℤ) (hj : j ∈ D) : DifferentiableOn ℂ (fun w ↦ mvZPow w j) Ω :=
    fun w hw ↦ by
      have hcoord (i : Fin n) : DifferentiableAt ℂ (fun ζ : Fin n → ℂ ↦ ζ i ^ j i) w := by
        by_cases hji : 0 ≤ j i
        · lift j i to ℕ using hji with m
          simpa only [zpow_natCast] using (differentiableAt_apply i w).fun_pow m
        · have hwi : w i ≠ 0 := fun h0 ↦ hji ((zPowDefined_iff w j).1 (hzpow w hw j hj) i h0)
          exact (differentiableAt_apply i w).zpow (Or.inl hwi)
      have hda : DifferentiableAt ℂ (fun ζ ↦ mvZPow ζ j) w := by
        simp only [mvZPow_def]
        exact (HasFDerivAt.finsetProd fun i _ ↦ (hcoord i).hasFDerivAt).differentiableAt
      exact hda.differentiableWithinAt
  have hCR_wh (x : X) : IsWeaklyHolomorphicOnMV (fun w ↦ C (R w x)) Ω := by
    rw [isWeaklyHolomorphicOnMV_def]; refine ⟨hΩ, fun ℓ z₀ hz₀ ↦ ?_⟩
    have heq : EqOn (fun w ↦ ℓ (C (R w x))) (fun w ↦ ℓ (C (R z₀ x)) +
        ∑ j ∈ D.attach, (mvZPow z₀ j.1 - mvZPow w j.1) *
          (ℓ.comp (R z₀)) (applyLinearPMap (A j.1) (R w x))) Ω := fun w hw ↦ by
      dsimp only
      rw [resolvent_eq_hilbert hR_res hC_comm hz₀ hw x, map_add, map_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
    have hdiff_rhs : DifferentiableOn ℂ (fun w ↦ ℓ (C (R z₀ x)) +
        ∑ j ∈ D.attach, (mvZPow z₀ j.1 - mvZPow w j.1) *
          (ℓ.comp (R z₀)) (applyLinearPMap (A j.1) (R w x))) Ω :=
      (differentiableOn_const _).add (DifferentiableOn.fun_sum fun j _ ↦
        ((differentiableOn_const _).sub (hmv_diff j.1 j.2)).mul
          (((isWeaklyHolomorphicOnMV_def _ Ω).1 (hAR_wh x j.1 j.2)).2 (ℓ.comp (R z₀))))
    exact (hdiff_rhs.congr heq).differentiableAt (hΩ.mem_nhds hz₀) |>.differentiableWithinAt
  intro x
  refine osgood_lemma_of_continuousOn ?_ (hR_cont x)
  rw [isSeparatelyWeaklyHolomorphicOnMV_def]; refine ⟨hΩ, fun ℓ i z₀ hz₀ ↦ ?_⟩
  let U : Set ℂ := {ζ : ℂ | Function.update z₀ i ζ ∈ Ω}
  have hU_open : IsOpen U :=
    hΩ.preimage (continuous_update i |>.comp (continuous_const.prodMk continuous_id))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open (z₀ i) (by simpa [U] using hz₀)
  let r₀ : ℝ := δ / 2
  have hr₀ : 0 < r₀ := half_pos hδ
  have hcb : Metric.closedBall (z₀ i) r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hupd_diff : Differentiable ℂ (fun ζ : ℂ ↦ Function.update z₀ i ζ) :=
    differentiable_pi.2 fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki]
  have hR_slice_cont : ContinuousOn (fun ζ : ℂ ↦ R (Function.update z₀ i ζ) x)
      (Metric.sphere (z₀ i) |r₀|) := (hR_cont x).comp hupd_diff.continuous.continuousOn
    fun _ hζ ↦ hcb (by simpa [abs_of_pos hr₀] using Metric.sphere_subset_closedBall hζ)
  have hCR_slice_wh (φ : StrongDual ℂ X) :
      DifferentiableOn ℂ (fun ζ ↦ φ (C (R (Function.update z₀ i ζ) x))) U :=
    (((isWeaklyHolomorphicOnMV_def _ Ω).1 (hCR_wh x)).2 φ).comp
      hupd_diff.differentiableOn fun _ h ↦ h
  let g : ℂ → X := fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    LocallyConvex.lcsContourIntegral (fun ζ ↦ (ζ - w)⁻¹ • R (Function.update z₀ i ζ) x)
      (circleMap (z₀ i) r₀) 0 (2 * Real.pi)
  have hg_diff : DifferentiableAt ℂ g (z₀ i) := by
    have h0 := hasDerivAt_lcsContourIntegral_sub_pow_inv_smul_of_seqComplete 0 hR_slice_cont
      (by rw [Metric.mem_sphere, dist_self, abs_of_pos hr₀]; exact hr₀.ne)
    simp only [zero_add, pow_one] at h0
    exact (LocallyConvex.hasDerivAt_const_smul_tvs (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      h0).hasFDerivAt.differentiableAt
  have heq_g : EqOn (fun w ↦ R (Function.update z₀ i w) x) g (Metric.ball (z₀ i) r₀) :=
    fun w hw ↦ by
      apply hC_inj
      have hcif := cauchyIntegralFormula_1d_of_seqComplete hCR_slice_wh hr₀ hcb hw
      have hcont_int : ContinuousOn (fun ζ ↦ (ζ - w)⁻¹ • R (Function.update z₀ i ζ) x)
          (circleMap (z₀ i) r₀ '' uIcc 0 (2 * Real.pi)) := by
        have himg : circleMap (z₀ i) r₀ '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere (z₀ i) |r₀| := by
          rintro _ ⟨θ, _, rfl⟩; exact circleMap_mem_sphere' (z₀ i) r₀ θ
        refine ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
          fun ζ hζ ↦ ?_) (hR_slice_cont.mono himg)
        have hsp := himg hζ
        rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos hr₀] at hsp
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have htri := norm_add_le (ζ - w) (w - z₀ i)
        rw [sub_add_sub_cancel] at htri
        exact norm_pos_iff.1 (by linarith)
      rw [hcif, show g w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        LocallyConvex.lcsContourIntegral (fun ζ ↦ (ζ - w)⁻¹ • R (Function.update z₀ i ζ) x)
          (circleMap (z₀ i) r₀) 0 (2 * Real.pi) from rfl,
        map_smul, LocallyConvex.map_lcsContourIntegral_clm_of_seqComplete C
          (LocallyConvex.isPiecewiseC1On_circleMap _ _) hcont_int]
      congr 2; ext ζ; exact (map_smul C _ _).symm
  have hR_diff_slice : DifferentiableAt ℂ (fun ζ ↦ R (Function.update z₀ i ζ) x) (z₀ i) :=
    hg_diff.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (z₀ i) hr₀) heq_g)
  exact LocallyConvex.differentiableAt_clm_comp ℓ hR_diff_slice

end PokaznaRemark

end Papers.arxiv_2602_13381
