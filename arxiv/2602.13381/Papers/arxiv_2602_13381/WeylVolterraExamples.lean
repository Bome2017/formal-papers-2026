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

public import Papers.arxiv_2602_13381.OperatorKernels
public import Papers.arxiv_2602_13381.WeylVolterraUniq

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Weyl-Volterra Two-Term Examples (`arXiv:2602.13381`)

This module formalizes the two-term fractional difference equation examples (`parkw` (i)–(ii))
from Section 4.3 (`ljeb`) of Kostic's paper under standard Lean axioms inside
`namespace Papers.arxiv_2602_13381`:

* Example `parkw` (i): expanded two-term pencil (`example_parkw_i_pencil_expand`),
  Gaussian-exponential double-sum summability (`example_parkw_i_double_sum_summable`), and
  condition-(iii) convergence (`example_parkw_i_cond_iii`).
* Example `parkw` (ii): Cesàro kernel $Z$-transform and asymptotics
  (`example_parkw_ii_cesaro_zTransform`) and fractional uniqueness (`example_parkw_ii_uniqueness`).

See `WeylVolterraWitness.lean` for the non-vacuity witness `movesvoltw_repaired_nonvacuous`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section Helpers

private lemma sSup_image_sphere_ge {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {r : ℝ} {g : ℂ → X} (hg : ContinuousOn g (Metric.sphere (0 : ℂ) r))
    (p : Seminorm ℂ X) (hp : Continuous p) :
    ∀ z ∈ Metric.sphere (0 : ℂ) r,
      p (g z) ≤ sSup ((fun lam ↦ p (g lam)) '' Metric.sphere (0 : ℂ) r) := fun z hz ↦
  le_csSup ((isCompact_sphere (0 : ℂ) r).bddAbove_image (hp.comp_continuousOn hg)) ⟨z, hz, rfl⟩

private lemma sSup_image_sphere_nonneg {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {r : ℝ} (hr : 0 < r) {g : ℂ → X}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) r)) (p : Seminorm ℂ X) (hp : Continuous p) :
    0 ≤ sSup ((fun lam ↦ p (g lam)) '' Metric.sphere (0 : ℂ) r) :=
  (apply_nonneg p (g (r : ℂ))).trans (sSup_image_sphere_ge hg p hp (r : ℂ) (by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]))

end Helpers

section ExampleParkw

/-- Expanded two-term operator pencil for `s = 2`, `m = ![1, 2]` matching Example `parkw` (i). -/
theorem example_parkw_i_pencil_expand {X : Type*} [AddCommGroup X] [Module ℂ X]
    (A0 : X →ₗ.[ℂ] X) (A : Fin 2 → (X →ₗ.[ℂ] X)) (a : Fin 2 → ℕ → ℂ) (k0 : ℤ)
    (kshift : Fin 2 → ℤ) (z : ℂ) {x : X}
    (hx : x ∈ (weylVolterraPencilOp A0 A a ![1, 2] k0 kshift z).domain) :
    weylVolterraPencilOp A0 A a ![1, 2] k0 kshift z ⟨x, hx⟩ =
      ((z ^ kshift 1 - 2 * z ^ (kshift 1 + 1) + z ^ (kshift 1 + 2)) *
          scalarZTransform1D (Set.Ici 0) (fun k ↦ a 1 k.toNat) z) •
          A 1 ⟨x, (mem_weylVolterraPencilOp_domain_iff.1 hx).2 1⟩ +
        ((z ^ (kshift 0 + 1) - z ^ kshift 0) *
          scalarZTransform1D (Set.Ici 0) (fun k ↦ a 0 k.toNat) z) •
          A 0 ⟨x, (mem_weylVolterraPencilOp_domain_iff.1 hx).2 0⟩ +
        z ^ k0 • A0 ⟨x, (mem_weylVolterraPencilOp_domain_iff.1 hx).1⟩ := by
  rw [weylVolterraPencilOp_apply hx, Fin.sum_univ_two]
  have hc0 : (∑ j ∈ Finset.range ((![1, 2] : Fin 2 → ℕ) 0 + 1),
      ((-1 : ℂ) ^ ((![1, 2] : Fin 2 → ℕ) 0 - j) *
        (((![1, 2] : Fin 2 → ℕ) 0).choose j : ℂ)) * z ^ (kshift 0 + (j : ℤ))) =
      z ^ (kshift 0 + 1) - z ^ kshift 0 := by
    simp only [Matrix.cons_val_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num; ring
  have hc1 : (∑ j ∈ Finset.range ((![1, 2] : Fin 2 → ℕ) 1 + 1),
      ((-1 : ℂ) ^ ((![1, 2] : Fin 2 → ℕ) 1 - j) *
        (((![1, 2] : Fin 2 → ℕ) 1).choose j : ℂ)) * z ^ (kshift 1 + (j : ℤ))) =
      z ^ kshift 1 - 2 * z ^ (kshift 1 + 1) + z ^ (kshift 1 + 2) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    norm_num; ring
  rw [hc0, hc1]; abel

private lemma summable_exp_linear_sub_sq (C : ℝ) :
    Summable fun n : ℕ ↦ Real.exp (C * (n : ℝ) - (n : ℝ) ^ 2) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-1)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    (hgeom.mul_left (Real.exp ((max C 0 + 1) ^ 2)))
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : 0 ≤ ((n : ℝ) - (max C 0 + 1)) ^ 2 := sq_nonneg _
  have h2 : C * (n : ℝ) ≤ max C 0 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n)
  have h3 : (n : ℝ) ≤ (max C 0 + 1) * (n : ℝ) := by
    nlinarith [le_max_right C 0, Nat.cast_nonneg (α := ℝ) n]
  nlinarith

/-- Gaussian-exponential double-sum convergence bound for Example `parkw` (i):
`∑_{q, v ≥ 0} M exp(ω q) r^v exp(-(v + q - k)^2) < ∞` for `M ≥ 0`, `r > 0`, and any `ω : ℝ`,
`k : ℤ`. -/
theorem example_parkw_i_double_sum_summable {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (ω : ℝ) (k : ℤ) :
    Summable fun p : ℕ × ℕ ↦
      M * Real.exp (ω * (p.1 : ℝ)) * r ^ p.2 *
        Real.exp (-(((p.2 : ℝ) + (p.1 : ℝ) - (k : ℝ)) ^ 2)) := by
  have hprod := ((summable_exp_linear_sub_sq (ω + 2 * (k : ℝ))).mul_of_nonneg
    (summable_exp_linear_sub_sq (Real.log r + 2 * (k : ℝ)))
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod
  have hrpow : r ^ p.2 = Real.exp (Real.log r * (p.2 : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  rw [hrpow, mul_assoc M, mul_assoc M, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
  have hqv : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  nlinarith

private def iciSubFiberEquiv (k : ℤ) (q : ℕ) :
    ℕ ≃ {l : ℤ // k - (q : ℤ) - l ∈ Set.Ici (0 : ℤ)} where
  toFun v := ⟨k - (q : ℤ) - (v : ℤ), Set.mem_Ici.2 (by omega)⟩
  invFun l := (k - (q : ℤ) - l.1).toNat
  left_inv v := by simp
  right_inv l := Subtype.ext (by
    have := Int.toNat_of_nonneg (Set.mem_Ici.1 l.2); dsimp; omega)

/-- Condition-(iii) double-series convergence in a complex Banach space for Example `parkw` (i):
when `‖a q‖ ≤ M * exp(ω * q)` and `f l = exp(-l^2) • x`, the iterated convolution series over
`D' = Set.Ici 0` converges for every sphere-continuous operator family `WR`. -/
theorem example_parkw_i_cond_iii {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a : ℕ → ℂ} {M ω r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (ha : ∀ q : ℕ, ‖a q‖ ≤ M * Real.exp (ω * (q : ℝ))) (x : X)
    {WR : ℂ → (X →L[ℂ] X)} (hWR : ContinuousOn (fun lam ↦ WR lam x) (Metric.sphere (0 : ℂ) r))
    (k : ℤ) (p : Seminorm ℂ X) (hp : Continuous p) :
    let f : ℤ → X := fun l ↦ Complex.exp (-((l : ℂ) ^ 2)) • x
    (∀ q : ℕ, Summable fun l : {l : ℤ // k - (q : ℤ) - l ∈ Set.Ici (0 : ℤ)} ↦
        r ^ (k - l.1 - (q : ℤ)) *
          sSup ((fun lam ↦ p (WR lam (f l.1))) '' Metric.sphere (0 : ℂ) r)) ∧
      Summable fun q : ℕ ↦ ‖a q‖ *
        ∑' l : {l : ℤ // k - (q : ℤ) - l ∈ Set.Ici (0 : ℤ)},
          r ^ (k - l.1 - (q : ℤ)) *
            sSup ((fun lam ↦ p (WR lam (f l.1))) '' Metric.sphere (0 : ℂ) r) := by
  intro f
  let B : ℝ := sSup ((fun lam ↦ p (WR lam x)) '' Metric.sphere (0 : ℂ) r)
  have hB_nn : 0 ≤ B := sSup_image_sphere_nonneg hr hWR p hp
  have hsup_le : ∀ l : ℤ,
      sSup ((fun lam ↦ p (WR lam (f l))) '' Metric.sphere (0 : ℂ) r) ≤
        B * Real.exp (-((l : ℝ) ^ 2)) := fun l ↦ by
    refine csSup_le ⟨p (WR (r : ℂ) (f l)), (r : ℂ), by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr.le], rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hexp : ‖Complex.exp (-((l : ℂ) ^ 2))‖ = Real.exp (-((l : ℝ) ^ 2)) := by
      rw [Complex.norm_exp]; congr 1
      simp only [Complex.neg_re, sq, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        mul_zero, sub_zero]
    simp only [f, map_smul, map_smul_eq_mul, hexp]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sSup_image_sphere_ge hWR p hp lam hlam) (Real.exp_pos _).le
  have hsup_nn : ∀ l : ℤ,
      0 ≤ sSup ((fun lam ↦ p (WR lam (f l))) '' Metric.sphere (0 : ℂ) r) := fun l ↦
    sSup_image_sphere_nonneg hr (by
      rw [show (fun lam ↦ WR lam (f l)) = fun lam ↦ Complex.exp (-((l : ℂ) ^ 2)) • WR lam x from
        funext fun lam ↦ by simp [f, map_smul]]
      exact continuousOn_const.smul hWR) p hp
  have hprod := (summable_prod_of_nonneg (fun _ : ℕ × ℕ ↦ by positivity)).1
    (example_parkw_i_double_sum_summable (mul_nonneg hB_nn hM) hr ω k)
  have hinner_major : ∀ q : ℕ, Summable fun v : ℕ ↦
      B * r ^ v * Real.exp (-(((v : ℝ) + (q : ℝ) - (k : ℝ)) ^ 2)) := fun q ↦
    (((summable_prod_of_nonneg (fun _ : ℕ × ℕ ↦ by positivity)).1
      (example_parkw_i_double_sum_summable hB_nn hr 0 k)).1 q).congr fun v ↦ by simp
  have hpt_le : ∀ (q v : ℕ),
      r ^ (k - (iciSubFiberEquiv k q v).1 - (q : ℤ)) *
        sSup ((fun lam ↦ p (WR lam (f (iciSubFiberEquiv k q v).1))) '' Metric.sphere 0 r) ≤
        B * r ^ v * Real.exp (-(((v : ℝ) + (q : ℝ) - (k : ℝ)) ^ 2)) := fun q v ↦ by
    dsimp only [iciSubFiberEquiv, Equiv.coe_fn_mk]
    have hsq : ((k - (q : ℤ) - (v : ℤ) : ℤ) : ℝ) ^ 2 = ((v : ℝ) + (q : ℝ) - (k : ℝ)) ^ 2 := by
      push_cast; ring
    rw [show k - (k - (q : ℤ) - (v : ℤ)) - (q : ℤ) = (v : ℤ) by omega, zpow_natCast]
    calc r ^ v * sSup ((fun lam ↦ p (WR lam (f (k - (q : ℤ) - (v : ℤ))))) '' Metric.sphere 0 r)
        ≤ r ^ v * (B * Real.exp (-(((k - (q : ℤ) - (v : ℤ) : ℤ) : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hsup_le _) (pow_nonneg hr.le _)
      _ = B * r ^ v * Real.exp (-(((v : ℝ) + (q : ℝ) - (k : ℝ)) ^ 2)) := by rw [hsq]; ring
  have hinner : ∀ q : ℕ, Summable fun l : {l : ℤ // k - (q : ℤ) - l ∈ Set.Ici (0 : ℤ)} ↦
      r ^ (k - l.1 - (q : ℤ)) *
        sSup ((fun lam ↦ p (WR lam (f l.1))) '' Metric.sphere (0 : ℂ) r) := fun q ↦ by
    rw [← (iciSubFiberEquiv k q).summable_iff]
    exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (zpow_nonneg hr.le _) (hsup_nn _))
      (hpt_le q) (hinner_major q)
  refine ⟨hinner, Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (norm_nonneg _)
      (tsum_nonneg fun _ ↦ mul_nonneg (zpow_nonneg hr.le _) (hsup_nn _))) (fun q ↦ ?_) hprod.2⟩
  rw [← (iciSubFiberEquiv k q).tsum_eq]
  have hle_in := ((iciSubFiberEquiv k q).summable_iff.2 (hinner q)).tsum_le_tsum (hpt_le q)
    (hinner_major q)
  calc ‖a q‖ * ∑' v : ℕ, r ^ (k - (iciSubFiberEquiv k q v).1 - (q : ℤ)) *
          sSup ((fun lam ↦ p (WR lam (f (iciSubFiberEquiv k q v).1))) '' Metric.sphere 0 r)
      ≤ (M * Real.exp (ω * (q : ℝ))) *
          ∑' v : ℕ, B * r ^ v * Real.exp (-(((v : ℝ) + (q : ℝ) - (k : ℝ)) ^ 2)) :=
        mul_le_mul (ha q) hle_in
          (tsum_nonneg fun _ ↦ mul_nonneg (zpow_nonneg hr.le _) (hsup_nn _)) (by positivity)
    _ = ∑' v : ℕ, B * M * Real.exp (ω * (q : ℝ)) * r ^ v *
          Real.exp (-(((v : ℝ) + (q : ℝ) - (k : ℝ)) ^ 2)) := by
        rw [← tsum_mul_left]; exact tsum_congr fun v ↦ by ring

private lemma cesaroKernel_le_mul_pow {β ρ : ℝ} (hβ : 0 < β) (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, DiscreteFractional.cesaroKernel β j ≤ C * ρ ^ j := by
  let N : ℕ := Nat.ceil (β / (ρ - 1))
  let C : ℝ := max 1 (∑ i ∈ Finset.range (N + 1), DiscreteFractional.cesaroKernel β i)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j ↦ ?_⟩
  have hC_ge : ∀ i ≤ N, DiscreteFractional.cesaroKernel β i ≤ C := fun i hi ↦
    (Finset.single_le_sum (fun m _ ↦ DiscreteFractional.cesaroKernel_nonneg hβ.le m)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (le_max_right _ _)
  induction j with
  | zero => simpa using hC_ge 0 (Nat.zero_le N)
  | succ j ih =>
    by_cases hj : j + 1 ≤ N
    · exact (hC_ge (j + 1) hj).trans
        (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) (one_le_pow₀ hρ.le))
    · have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show N ≤ j by omega)
      have hβ_le : β ≤ (ρ - 1) * (j : ℝ) := by
        have h2 := (div_le_iff₀ (sub_pos.2 hρ)).1 ((Nat.le_ceil _).trans hNj); linarith
      have hratio : (β + (j : ℝ)) / ((j : ℝ) + 1) ≤ ρ := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [DiscreteFractional.cesaroKernel_succ_right, pow_succ']
      calc (β + (j : ℝ)) / ((j : ℝ) + 1) * DiscreteFractional.cesaroKernel β j
          ≤ ρ * (C * ρ ^ j) := mul_le_mul hratio ih
            (DiscreteFractional.cesaroKernel_nonneg hβ.le j) (by linarith)
        _ = C * (ρ * ρ ^ j) := by ring

private def iciZeroEquivNat : ℕ ≃ Set.Ici (0 : ℤ) where
  toFun j := ⟨(j : ℤ), Set.mem_Ici.2 (Int.natCast_nonneg j)⟩
  invFun k := k.1.toNat
  left_inv j := Int.toNat_natCast j
  right_inv k := Subtype.ext (Int.toNat_of_nonneg (Set.mem_Ici.1 k.2))

/-- 1D scalar $Z$-transform of the Cesàro kernel `cesaroSeq β` for `β > 0` (Example `parkw` (ii)):
it converges absolutely on `{z | 1 < ‖z‖}`, equals the Gamma-factorial series
`∑' j : ℕ, (Γ(j + β) / (Γ(β) * j!)) * z ^ (-j)`, and tends to `1` as `‖z‖ → ∞`. -/
theorem example_parkw_ii_cesaro_zTransform {β : ℝ} (hβ : 0 < β) :
    HasScalarZTransform1DOn (Set.Ici 0) {z : ℂ | 1 < ‖z‖} (fun k ↦ cesaroSeq β k.toNat) ∧
      (∀ z : ℂ, scalarZTransform1D (Set.Ici 0) (fun k ↦ cesaroSeq β k.toNat) z =
        ∑' j : ℕ,
          ((Real.Gamma ((j : ℝ) + β) / (Real.Gamma β * (j.factorial : ℝ)) : ℝ) : ℂ) *
            z ^ (-(j : ℤ))) ∧
      Filter.Tendsto
        (fun z : ℂ ↦ scalarZTransform1D (Set.Ici 0) (fun k ↦ cesaroSeq β k.toNat) z)
        (Filter.comap norm Filter.atTop) (nhds 1) := by
  have hhas : HasScalarZTransform1DOn (Set.Ici 0) {z : ℂ | 1 < ‖z‖}
      (fun k ↦ cesaroSeq β k.toNat) := by
    refine (hasScalarZTransform1DOn_def _ _ _).2
      ⟨⟨0, Set.mem_Ici.2 le_rfl⟩, ⟨(2 : ℂ), by norm_num⟩, fun z hz _ _ h0 ↦ by
        have h1 : 1 < ‖z‖ := hz; rw [h0, norm_zero] at h1; linarith, fun z hz ↦ ?_⟩
    have hz1 : 1 < ‖z‖ := hz
    let ρ : ℝ := (1 + ‖z‖) / 2
    obtain ⟨C, _, hC⟩ := cesaroKernel_le_mul_pow hβ (show 1 < ρ by dsimp [ρ]; linarith)
    rw [← iciZeroEquivNat.summable_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
        (zpow_nonneg (norm_nonneg _) _)) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg (by dsimp [ρ]; linarith) (by linarith))
        ((div_lt_one (by linarith)).2 (show ρ < ‖z‖ by dsimp [ρ]; linarith))).mul_left C)
    dsimp only [Function.comp_apply, iciZeroEquivNat, Equiv.coe_fn_mk]
    rw [Int.toNat_natCast, cesaroSeq_apply, Complex.norm_real,
      Real.norm_of_nonneg (DiscreteFractional.cesaroKernel_nonneg hβ.le j),
      zpow_neg, zpow_natCast, div_pow, ← mul_div_assoc]
    calc DiscreteFractional.cesaroKernel β j * (‖z‖ ^ j)⁻¹
        ≤ (C * ρ ^ j) * (‖z‖ ^ j)⁻¹ := mul_le_mul_of_nonneg_right (hC j) (by positivity)
      _ = C * ρ ^ j / ‖z‖ ^ j := by rw [div_eq_mul_inv]
  have hseries : ∀ z : ℂ, scalarZTransform1D (Set.Ici 0) (fun k ↦ cesaroSeq β k.toNat) z =
      ∑' j : ℕ,
        ((Real.Gamma ((j : ℝ) + β) / (Real.Gamma β * (j.factorial : ℝ)) : ℝ) : ℂ) *
          z ^ (-(j : ℤ)) := fun z ↦ by
    rw [scalarZTransform1D_apply, ← iciZeroEquivNat.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    dsimp only [iciZeroEquivNat, Equiv.coe_fn_mk]
    rw [Int.toNat_natCast, cesaroSeq_apply,
      DiscreteFractional.cesaroKernel_eq_gamma_div_of_pos hβ j, add_comm β (j : ℝ),
      Real.Gamma_nat_eq_factorial]
  refine ⟨hhas, hseries, ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := cesaroKernel_le_mul_pow hβ (show (1 : ℝ) < 2 by norm_num)
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero_norm' (a := fun z ↦ 4 * C / ‖z‖) ?_
      ((tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_comap))
  filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (4 : ℝ))] with z hz
  have hz4 : (4 : ℝ) ≤ ‖z‖ := hz
  have hz_pos : 0 < ‖z‖ := by linarith
  have hsum_nat : Summable fun j : ℕ ↦ cesaroSeq β j * z ^ (-(j : ℤ)) := by
    have hnorm := ((hasScalarZTransform1DOn_def _ _ _).1 hhas).2.2.2 z (by change 1 < ‖z‖; linarith)
    rw [← iciZeroEquivNat.summable_iff] at hnorm
    exact Summable.of_norm (hnorm.congr fun j ↦ by simp [iciZeroEquivNat])
  have heval : scalarZTransform1D (Set.Ici 0) (fun k ↦ cesaroSeq β k.toNat) z =
      ∑' j : ℕ, cesaroSeq β j * z ^ (-(j : ℤ)) := by
    rw [scalarZTransform1D_apply, ← iciZeroEquivNat.tsum_eq]
    exact tsum_congr fun j ↦ by simp [iciZeroEquivNat]
  rw [Real.norm_of_nonneg (norm_nonneg _), heval, hsum_nat.tsum_eq_zero_add]
  have h0 : cesaroSeq β 0 * z ^ (-((0 : ℕ) : ℤ)) = 1 := by simp [cesaroSeq_apply]
  rw [h0, add_sub_cancel_left]
  have hshift_norm : Summable fun j : ℕ ↦ ‖cesaroSeq β (j + 1) * z ^ (-((j + 1 : ℕ) : ℤ))‖ :=
    (hsum_nat.norm).comp_injective Nat.succ_injective
  have hlt1 : (2 : ℝ) / ‖z‖ < 1 := (div_lt_one hz_pos).2 (by linarith)
  have hgeom : Summable fun j : ℕ ↦ C * (2 / ‖z‖) * (2 / ‖z‖) ^ j :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left (C * (2 / ‖z‖))
  have hle1 : ‖∑' j : ℕ, cesaroSeq β (j + 1) * z ^ (-((j + 1 : ℕ) : ℤ))‖ ≤
      ∑' j : ℕ, C * (2 / ‖z‖) * (2 / ‖z‖) ^ j := by
    refine (norm_tsum_le_tsum_norm hshift_norm).trans
      (hshift_norm.tsum_le_tsum (fun j ↦ ?_) hgeom)
    rw [norm_mul, cesaroSeq_apply, Complex.norm_real,
      Real.norm_of_nonneg (DiscreteFractional.cesaroKernel_nonneg hβ.le (j + 1)),
      norm_zpow, zpow_neg, zpow_natCast, div_pow, pow_succ']
    calc DiscreteFractional.cesaroKernel β (j + 1) * (‖z‖ * ‖z‖ ^ j)⁻¹
        ≤ (C * (2 * 2 ^ j)) * (‖z‖ * ‖z‖ ^ j)⁻¹ :=
          mul_le_mul_of_nonneg_right (by simpa [pow_succ'] using hC (j + 1)) (by positivity)
      _ = C * (2 / ‖z‖) * (2 ^ j / ‖z‖ ^ j) := by
          rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hinv_le : (1 - (2 : ℝ) / ‖z‖)⁻¹ ≤ 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 / ‖z‖ := by
      have : 2 / ‖z‖ ≤ 1 / 2 := by rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith
      linarith
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    norm_num at h; exact h
  calc ‖∑' j : ℕ, cesaroSeq β (j + 1) * z ^ (-((j + 1 : ℕ) : ℤ))‖
      ≤ ∑' j : ℕ, C * (2 / ‖z‖) * (2 / ‖z‖) ^ j := hle1
    _ = C * (2 / ‖z‖) * (1 - 2 / ‖z‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
    _ ≤ C * (2 / ‖z‖) * 2 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 4 * C / ‖z‖ := by ring

/-- Uniqueness for the two-term Cesàro Weyl fractional difference equation of Example `parkw` (ii)
with `0 < α₁ < 1` and `1 < α₂ < 2`: whenever the fractional operator pencil is injective on an open
nonempty subset `Ω ⊆ {z | 1 < ‖z‖}`, there is at most one strong solution in
`uniqWeylVolterraOn A0 A Ω`. -/
theorem example_parkw_ii_uniqueness {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {A0 : X →ₗ.[ℂ] X}
    {A : Fin 2 → (X →ₗ.[ℂ] X)} (hA0 : IsClosed (A0.graph : Set (X × X)))
    (hA : ∀ w, IsClosed ((A w).graph : Set (X × X))) {C : X →L[ℂ] X} {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (1 : ℝ) 2) {k0 : ℤ}
    {kshift : Fin 2 → ℤ} {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_sub : Ω ⊆ {z : ℂ | 1 < ‖z‖})
    (hinj : ∀ z ∈ Ω,
      (weylVolterraPencilOp A0 A ![cesaroSeq (1 - α₁), cesaroSeq (2 - α₂)] ![1, 2] k0 kshift z).ker
        = ⊥)
    {f u₁ u₂ : ℤ → X} (hu₁_mem : u₁ ∈ uniqWeylVolterraOn A0 A Ω)
    (hu₂_mem : u₂ ∈ uniqWeylVolterraOn A0 A Ω)
    (hu₁_sol : IsWeylVolterraSol A0 A C ![cesaroSeq (1 - α₁), cesaroSeq (2 - α₂)] ![1, 2] k0 kshift
      f u₁)
    (hu₂_sol : IsWeylVolterraSol A0 A C ![cesaroSeq (1 - α₁), cesaroSeq (2 - α₂)] ![1, 2] k0 kshift
      f u₂) : u₁ = u₂ := by
  have ha_zt : ∀ w : Fin 2, HasScalarZTransform1DOn (Set.Ici 0) Ω
      (fun k ↦ (![cesaroSeq (1 - α₁), cesaroSeq (2 - α₂)] : Fin 2 → ℕ → ℂ) w k.toNat) := by
    intro w
    have hmono : ∀ {β : ℝ}, 0 < β →
        HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ cesaroSeq β k.toNat) := fun {β} hβ ↦ by
      have h1 := (hasScalarZTransform1DOn_def _ _ _).1
        (example_parkw_ii_cesaro_zTransform hβ).1
      exact (hasScalarZTransform1DOn_def _ _ _).2
        ⟨h1.1, hΩ_ne, fun z hz ↦ h1.2.2.1 z (hΩ_sub hz), fun z hz ↦ h1.2.2.2 z (hΩ_sub hz)⟩
    fin_cases w
    · exact hmono (sub_pos.2 hα₁.2)
    · exact hmono (sub_pos.2 hα₂.2)
  exact iniqvoltw_repaired hA0 hA hΩ_open hΩ_ne ha_zt hinj hu₁_mem hu₂_mem hu₁_sol hu₂_sol

end ExampleParkw

end Papers.arxiv_2602_13381
