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


public import Papers.arxiv_2602_13381.Defs

/-!
# Basic Properties of the Multidimensional Vector-Valued $Z$-Transform (`arXiv:2602.13381`)

This module formalizes core structural properties of the multidimensional vector-valued
$Z$-transform from Section 2 (`L304–L392`): summability criteria, negative-orthant counterexample,
unimodular phase invariance, modulus monotonicity and counterexample, `Example wasp` and its
sign-corrected coefficient witness, linearity, inclusion-exclusion, modulation, and shifting
inside `namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section BasicZTransformProperties

private def negNatOrthantEquiv : ℕ ≃ negNatOrthant 1 where
  toFun m := ⟨fun _ ↦ -(m : ℤ), mem_negNatOrthant.2 fun _ ↦ by simp⟩
  invFun k := (-(k.1 0)).toNat
  left_inv m := by simp
  right_inv k := Subtype.ext (funext fun i ↦ by
    rw [Subsingleton.elim i 0]
    have hto := Int.toNat_of_nonneg (Int.neg_nonneg.2 (mem_negNatOrthant.1 k.2 0))
    dsimp; linarith)

private lemma hasZTransformAt_mono_set {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {S D : Set (Fin n → ℤ)} (hSD : S ⊆ D)
    {f : (Fin n → ℤ) → X} {z : Fin n → ℂ} (hz : HasZTransformAt D f z) :
    HasZTransformAt S f z :=
  let hz' := (hasZTransformAt_def D f z).1 hz
  (hasZTransformAt_def S f z).2 ⟨fun k hk ↦ hz'.1 k (hSD hk), fun p hp ↦
    ((hz'.2 p hp).comp_injective (Set.inclusion_injective hSD)).congr fun _ ↦ rfl⟩

/-- Counterexample showing that summability of `p (f k)` over `D` does not imply existence of
`zTransform D f z` on `{z | ∀ i, 1 ≤ ‖z i‖}` when `D` is not contained in `natOrthant n`. -/
theorem hasZTransformOn_of_summable_counterexample :
    let D : Set (Fin 1 → ℤ) := negNatOrthant 1
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ (2 : ℂ) ^ (k 0)
    (∀ p : Seminorm ℂ ℂ, Continuous p → Summable fun k : D ↦ p (f k.1)) ∧
      ¬ HasZTransformAt D f (fun _ ↦ (2 : ℂ)) := by
  intro D f
  refine ⟨fun p _ ↦ ?_, fun hzt ↦ ?_⟩
  · have hp_eq (w : ℂ) : p w = ‖w‖ * p 1 := by
      conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul_eq_mul]
    rw [← negNatOrthantEquiv.summable_iff]
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_right
      (p 1)).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]; rw [hp_eq (f _)]
    simp [f, negNatOrthantEquiv]
  · have hns := ((hasZTransformAt_def D f _).1 hzt).2 (normSeminorm ℂ ℂ) continuous_norm
    rw [← negNatOrthantEquiv.summable_iff] at hns
    have h1 : ((fun k : D ↦ (normSeminorm ℂ ℂ) (f k.1) * mvNormZPow (fun _ ↦ (2 : ℂ)) (-k.1)) ∘
        negNatOrthantEquiv) = fun _ ↦ (1 : ℝ) := funext fun m ↦ by
      simp only [Function.comp_apply, f, negNatOrthantEquiv, Equiv.coe_fn_mk, coe_normSeminorm,
        zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_ofNat, mvNormZPow_def,
        Fin.prod_univ_one, Pi.neg_apply]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    have hlim := (h1 ▸ hns).tendsto_atTop_zero
    simp at hlim

/-- If `D ⊆ natOrthant n` is nonempty and `∑_{k ∈ D} p (f k)` converges for every continuous
seminorm `p`, then the multidimensional $Z$-transform of `f` exists on `{z | ∀ i, 1 ≤ ‖z i‖}`. -/
theorem hasZTransformOn_ge_one_of_summable {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} (hD : D.Nonempty)
    (hDsub : D ⊆ natOrthant n) {f : (Fin n → ℤ) → X}
    (hf : ∀ p : Seminorm ℂ X, Continuous p → Summable fun k : D ↦ p (f k.1)) :
    HasZTransformOn D {z | ∀ i, 1 ≤ ‖z i‖} f := by
  refine (hasZTransformOn_def D _ f).2 ⟨hD, ⟨fun _ ↦ (1 : ℂ), fun _ ↦ by simp⟩, fun z hz ↦ ?_⟩
  have hzne : ∀ i, z i ≠ 0 := fun i hzi ↦ by have h1 := hz i; rw [hzi, norm_zero] at h1; linarith
  refine (hasZTransformAt_def D f z).2
    ⟨fun k _ ↦ (zPowDefined_iff _ _).2 fun i hzi ↦ absurd hzi (hzne i), fun p hp ↦ ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))
    (fun k ↦ ?_) (hf p hp)
  have hle1 : mvNormZPow z (-k.1) ≤ 1 := by
    rw [mvNormZPow_def]
    refine Finset.prod_le_one₀ (fun i _ ↦ zpow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
    simpa only [Pi.neg_apply, zpow_zero] using
      zpow_le_zpow_right₀ (hz i) (Int.neg_nonpos_of_nonneg (mem_natOrthant.1 (hDsub k.2) i))
  exact (mul_le_mul_of_nonneg_left hle1 (apply_nonneg p _)).trans_eq (mul_one _)

/-- For an arbitrary nonempty index set `D ⊆ ℤⁿ`, if `∑_{k ∈ D} p (f k)` converges for every
continuous seminorm `p`, then the multidimensional $Z$-transform of `f` exists on the unit torus
`torus (fun _ ↦ 1)`. -/
theorem hasZTransformOn_torus_one_of_summable {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} (hD : D.Nonempty)
    {f : (Fin n → ℤ) → X}
    (hf : ∀ p : Seminorm ℂ X, Continuous p → Summable fun k : D ↦ p (f k.1)) :
    HasZTransformOn D (torus fun _ ↦ 1) f := by
  refine (hasZTransformOn_def D _ f).2 ⟨hD, ⟨fun _ ↦ (1 : ℂ), mem_torus.2 fun _ ↦ by simp⟩,
    fun z hz ↦ ?_⟩
  have hz1 : ∀ i, ‖z i‖ = 1 := mem_torus.1 hz
  have hzne : ∀ i, z i ≠ 0 := fun i hzi ↦ by
    have h1 := hz1 i; rw [hzi, norm_zero] at h1; norm_num at h1
  refine (hasZTransformAt_def D f z).2
    ⟨fun k _ ↦ (zPowDefined_iff _ _).2 fun i hzi ↦ absurd hzi (hzne i), fun p hp ↦ ?_⟩
  refine (hf p hp).congr fun k ↦ ?_
  have hmv1 : mvNormZPow z (-k.1) = 1 := by
    rw [mvNormZPow_def]; exact Finset.prod_eq_one fun i _ ↦ by rw [hz1 i, one_zpow]
  rw [hmv1, mul_one]

/-- Unimodular phase invariance of absolute $Z$-transform convergence at `z`. -/
theorem hasZTransformAt_mul_cexp_iff {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → X}
    (z : Fin n → ℂ) (φ : Fin n → ℝ) :
    HasZTransformAt D f (fun i ↦ z i * Complex.exp (Complex.I * (φ i : ℂ))) ↔
      HasZTransformAt D f z := by
  have hnorm_eq (i) : ‖z i * Complex.exp (Complex.I * (φ i : ℂ))‖ = ‖z i‖ := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [hasZTransformAt_def, zPowDefined_iff, mul_eq_zero, Complex.exp_ne_zero, or_false,
    mvNormZPow_def, hnorm_eq]

/-- Monotonicity counterexample: on `negNatOrthant 1`, `HasZTransformAt` holds at `1 / 2` but
fails at `2`, even though `‖1 / 2‖ ≤ ‖2‖`. -/
theorem hasZTransformAt_mono_counterexample :
    let D : Set (Fin 1 → ℤ) := negNatOrthant 1
    let f : (Fin 1 → ℤ) → ℂ := fun _ ↦ (1 : ℂ)
    HasZTransformAt D f (fun _ ↦ (1 / 2 : ℂ)) ∧ ¬ HasZTransformAt D f (fun _ ↦ (2 : ℂ)) := by
  intro D f
  refine ⟨(hasZTransformAt_def D f _).2 ⟨fun k hk ↦ (zPowDefined_iff _ _).2 fun i _ ↦ by
      rw [Subsingleton.elim i 0, Pi.neg_apply, Int.neg_nonneg]; exact mem_negNatOrthant.1 hk 0,
    fun p _ ↦ ?_⟩, fun hzt ↦ ?_⟩
  · rw [← negNatOrthantEquiv.summable_iff]
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (p 1)).congr fun m ↦ ?_
    simp [f, negNatOrthantEquiv, mvNormZPow_def, zpow_natCast]
  · have hns := ((hasZTransformAt_def D f _).1 hzt).2 (normSeminorm ℂ ℂ) continuous_norm
    rw [← negNatOrthantEquiv.summable_iff] at hns
    have hge : ∀ m : ℕ, (1 : ℝ) ≤
        ((fun k : D ↦ (normSeminorm ℂ ℂ) (f k.1) * mvNormZPow (fun _ ↦ (2 : ℂ)) (-k.1)) ∘
          negNatOrthantEquiv) m := fun m ↦ by
      simp only [Function.comp_apply, f, negNatOrthantEquiv, Equiv.coe_fn_mk, coe_normSeminorm,
        norm_one, one_mul, mvNormZPow_def, Fin.prod_univ_one, Pi.neg_apply, neg_neg, zpow_natCast,
        Complex.norm_ofNat]
      exact one_le_pow₀ (by norm_num)
    have hlim := (Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) hge hns).tendsto_atTop_zero
    simp at hlim

/-- Coordinatewise modulus monotonicity of `HasZTransformAt` when `D ⊆ natOrthant n`. -/
theorem hasZTransformAt_mono_of_subset_natOrthant {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} (hD : D ⊆ natOrthant n)
    {f : (Fin n → ℤ) → X} {z₀ z : Fin n → ℂ} (hz₀ : HasZTransformAt D f z₀)
    (hnorm : ∀ i : Fin n, ‖z₀ i‖ ≤ ‖z i‖) : HasZTransformAt D f z := by
  have hz₀' := (hasZTransformAt_def D f z₀).1 hz₀
  refine (hasZTransformAt_def D f z).2
    ⟨fun k hk ↦ (zPowDefined_iff _ _).2 fun i hzi ↦ ?_, fun p hp ↦ ?_⟩
  · have hz₀i : z₀ i = 0 := norm_le_zero_iff.1 (by have := hnorm i; rwa [hzi, norm_zero] at this)
    exact (zPowDefined_iff _ _).1 (hz₀'.1 k hk) i hz₀i
  · refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))
      (fun k ↦ mul_le_mul_of_nonneg_left ?_ (apply_nonneg p _)) (hz₀'.2 p hp)
    rw [mvNormZPow_def, mvNormZPow_def]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ zpow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
    have hk0 : 0 ≤ k.1 i := mem_natOrthant.1 (hD k.2) i
    by_cases hz₀i : z₀ i = 0
    · have hkneg : 0 ≤ -k.1 i := (zPowDefined_iff _ _).1 (hz₀'.1 k.1 k.2) i hz₀i
      have hki0 : k.1 i = 0 := by omega
      simp [hki0]
    · have hz₀_pos : 0 < ‖z₀ i‖ := norm_pos_iff.2 hz₀i
      rw [Pi.neg_apply, zpow_neg, zpow_neg,
        show k.1 i = ((k.1 i).toNat : ℤ) from (Int.toNat_of_nonneg hk0).symm,
        zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hz₀_pos _) (pow_le_pow_left₀ hz₀_pos.le (hnorm i) _)

end BasicZTransformProperties

section ExampleWasp

private def waspDiagEmbed : ℕ → natOrthant 2 :=
  fun m ↦ ⟨![(m : ℤ), (m : ℤ)], mem_natOrthant.2 fun i ↦ by fin_cases i <;> simp⟩

private lemma waspDiagEmbed_injective : Function.Injective waspDiagEmbed := fun _ _ h ↦ by
  simpa [waspDiagEmbed] using congr_fun (congrArg Subtype.val h) 0

private def waspIIEquiv : ℕ × ℕ ≃ ({k : Fin 2 → ℤ | 0 ≤ k 0 ∧ -k 0 ≤ k 1} : Set (Fin 2 → ℤ)) where
  toFun q := ⟨![(q.1 : ℤ), (q.2 : ℤ) - (q.1 : ℤ)], by simp, by simp⟩
  invFun k := ((k.1 0).toNat, (k.1 1 + k.1 0).toNat)
  left_inv q := by ext <;> simp
  right_inv k := Subtype.ext (funext fun i ↦ by
    have hk0 := k.2.1; have hk1 : 0 ≤ k.1 1 + k.1 0 := by linarith [k.2.2]
    fin_cases i
    · simpa using Int.toNat_of_nonneg hk0
    · dsimp; rw [Int.toNat_of_nonneg hk0, Int.toNat_of_nonneg hk1]; ring)

/-- Example `wasp` part (i) (corrected coefficient `a` rather than `a⁻¹`):
for `a > 0` and diagonal geometric sequence `f(k₁, k₂) = a^{k₁} δ_{k₁, k₂}`,
`zTransform (natOrthant 2) f z = (1 - a * z₀⁻¹ * z₁⁻¹)⁻¹` on `{z | a < ‖z 0 * z 1‖}`. -/
theorem example_wasp_i (a : ℝ) (ha : 0 < a) :
    let f : (Fin 2 → ℤ) → ℂ :=
      fun k ↦ if k 0 = k 1 ∧ 0 ≤ k 0 then (a : ℂ) ^ (k 0).toNat else 0
    HasZTransformOn (natOrthant 2) {z | a < ‖z 0 * z 1‖} f ∧
      ∀ z ∈ {z : Fin 2 → ℂ | a < ‖z 0 * z 1‖},
        zTransform (natOrthant 2) f z = (1 - (a : ℂ) * (z 0)⁻¹ * (z 1)⁻¹)⁻¹ := by
  intro f
  let Ω : Set (Fin 2 → ℂ) := {z | a < ‖z 0 * z 1‖}
  have hΩ_ne : Ω.Nonempty := ⟨![((a + 1 : ℝ) : ℂ), (1 : ℂ)], by
    simp only [Ω, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ a + 1)]
    linarith⟩
  have hzne (z : Fin 2 → ℂ) (hz : z ∈ Ω) : z 0 ≠ 0 ∧ z 1 ≠ 0 := by
    have hpos : 0 < ‖z 0 * z 1‖ := ha.trans hz
    exact ⟨fun h ↦ by simp [h] at hpos, fun h ↦ by simp [h] at hpos⟩
  have hlt1 (z : Fin 2 → ℂ) (hz : z ∈ Ω) : ‖(a : ℂ) * (z 0)⁻¹ * (z 1)⁻¹‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      mul_assoc, ← mul_inv, ← norm_mul, ← div_eq_mul_inv, div_lt_one (ha.trans hz)]
    exact hz
  have hnot_diag (k : natOrthant 2) (hk : k ∉ Set.range waspDiagEmbed) :
      ¬ (k.1 0 = k.1 1 ∧ 0 ≤ k.1 0) := fun ⟨heq, hnn⟩ ↦ hk ⟨(k.1 0).toNat,
    Subtype.ext (funext fun i ↦ by
      fin_cases i
      · exact Int.toNat_of_nonneg hnn
      · dsimp [waspDiagEmbed]; rw [Int.toNat_of_nonneg hnn, heq])⟩
  refine ⟨(hasZTransformOn_def _ _ _).2 ⟨⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩, hΩ_ne,
    fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · have ⟨hz0, hz1⟩ := hzne z hz
    refine (hasZTransformAt_def _ _ _).2 ⟨fun k _ ↦ (zPowDefined_iff _ _).2 fun i hzi ↦ by
        fin_cases i <;> exact absurd hzi (by first | exact hz0 | exact hz1), fun p _ ↦ ?_⟩
    have hp_eq (w : ℂ) : p w = ‖w‖ * p 1 := by
      conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul_eq_mul]
    have h0 : ∀ k : natOrthant 2, k ∉ Set.range waspDiagEmbed →
        p (f k.1) * mvNormZPow z (-k.1) = 0 := fun k hk ↦ by
      simp [f, ite_eq_right_iff.2 fun h ↦ absurd h (hnot_diag k hk)]
    rw [← waspDiagEmbed_injective.summable_iff h0]
    refine ((summable_geometric_of_lt_one (norm_nonneg _) (hlt1 z hz)).mul_right (p 1)).congr
      fun m ↦ ?_
    have hf_m : f (waspDiagEmbed m).1 = (a : ℂ) ^ m := by simp [f, waspDiagEmbed]
    have hmv_m : mvNormZPow z (-(waspDiagEmbed m).1) = ‖(z 0)⁻¹ * (z 1)⁻¹‖ ^ m := by
      simp [mvNormZPow_def, waspDiagEmbed, Fin.prod_univ_two, zpow_neg, zpow_natCast, mul_pow]
    dsimp only [Function.comp_apply]
    rw [hp_eq (f _), hf_m, hmv_m, mul_assoc (a : ℂ), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, mul_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    ring
  · have h0 : ∀ k : natOrthant 2, k ∉ Set.range waspDiagEmbed →
        mvZPow z (-k.1) • f k.1 = 0 := fun k hk ↦ by
      simp [f, ite_eq_right_iff.2 fun h ↦ absurd h (hnot_diag k hk)]
    have hgeom := hasSum_geometric_of_norm_lt_one (hlt1 z hz)
    have heq_fn : ((fun k : natOrthant 2 ↦ mvZPow z (-k.1) • f k.1) ∘ waspDiagEmbed) =
        fun m : ℕ ↦ ((a : ℂ) * (z 0)⁻¹ * (z 1)⁻¹) ^ m := funext fun m ↦ by
      simp only [Function.comp_apply, smul_eq_mul, mvZPow_def, waspDiagEmbed, Fin.prod_univ_two,
        Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zpow_neg, zpow_natCast, f, Int.natCast_nonneg, and_true, ↓reduceIte, Int.toNat_natCast]
      ring
    rw [zTransform_apply]
    exact ((waspDiagEmbed_injective.hasSum_iff h0).1 (heq_fn ▸ hgeom)).tsum_eq

/-- Explicit counterexample witnessing the `a⁻¹` vs `a` coefficient typo in `Example wasp(i)`
at `a = 2`, `z = (2, 2)`. -/
theorem example_wasp_i_counterexample :
    let f : (Fin 2 → ℤ) → ℂ :=
      fun k ↦ if k 0 = k 1 ∧ 0 ≤ k 0 then ((2 : ℝ) : ℂ) ^ (k 0).toNat else 0
    let z : Fin 2 → ℂ := fun _ ↦ (2 : ℂ)
    zTransform (natOrthant 2) f z ≠ (1 - ((2 : ℝ) : ℂ)⁻¹ * (z 0)⁻¹ * (z 1)⁻¹)⁻¹ := by
  intro f z
  rw [(example_wasp_i 2 (by norm_num)).2 z (by simp [z])]
  simp only [z]; norm_num

/-- Example `wasp` part (ii): bilateral-in-second-coordinate geometric series over
`D = {(k₀, k₁) | 0 ≤ k₀ ∧ -k₀ ≤ k₁}`. -/
theorem example_wasp_ii :
    let D : Set (Fin 2 → ℤ) := {k : Fin 2 → ℤ | 0 ≤ k 0 ∧ -k 0 ≤ k 1}
    let Ω : Set (Fin 2 → ℂ) := {z : Fin 2 → ℂ | 1 < ‖z 0‖ ∧ 1 < ‖z 1‖ ∧ ‖z 1‖ < ‖z 0‖}
    HasZTransformOn D Ω (fun _ ↦ (1 : ℂ)) ∧
      ∀ z ∈ Ω, zTransform D (fun _ ↦ (1 : ℂ)) z =
        (z 1)⁻¹ / ((1 - (z 1)⁻¹) * ((z 1)⁻¹ - (z 0)⁻¹)) := by
  intro D Ω
  have hzne (z : Fin 2 → ℂ) (hz : z ∈ Ω) : z 0 ≠ 0 ∧ z 1 ≠ 0 :=
    ⟨norm_pos_iff.1 (by linarith [hz.1]), norm_pos_iff.1 (by linarith [hz.2.1])⟩
  have hq1 (z : Fin 2 → ℂ) (hz : z ∈ Ω) : ‖z 1 / z 0‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith [hz.1])]; exact hz.2.2
  have hq2 (z : Fin 2 → ℂ) (hz : z ∈ Ω) : ‖(z 1)⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz.2.1
  have hterm (z : Fin 2 → ℂ) (hz : z ∈ Ω) (q : ℕ × ℕ) :
      mvZPow z (-(waspIIEquiv q).1) = (z 1 / z 0) ^ q.1 * (z 1)⁻¹ ^ q.2 := by
    have ⟨hz0, hz1⟩ := hzne z hz
    simp only [mvZPow_def, waspIIEquiv, Equiv.coe_fn_mk, Fin.prod_univ_two, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sub]
    rw [zpow_neg, zpow_natCast, zpow_sub₀ hz1, zpow_natCast, zpow_natCast,
      div_eq_mul_inv (z 1) (z 0), div_eq_mul_inv, mul_pow, inv_pow, inv_pow]
    ring
  refine ⟨(hasZTransformOn_def D Ω _).2 ⟨⟨0, by simp [D]⟩,
    ⟨![(2 : ℂ), (3 / 2 : ℂ)], by simp [Ω]; norm_num⟩, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · have ⟨hz0, hz1⟩ := hzne z hz
    refine (hasZTransformAt_def D _ z).2 ⟨fun k _ ↦ (zPowDefined_iff _ _).2 fun i hzi ↦ by
        fin_cases i <;> exact absurd hzi (by first | exact hz0 | exact hz1), fun p _ ↦ ?_⟩
    rw [← waspIIEquiv.summable_iff]
    have hprod : Summable fun q : ℕ × ℕ ↦ ‖z 1 / z 0‖ ^ q.1 * ‖(z 1)⁻¹‖ ^ q.2 :=
      (summable_geometric_of_lt_one (norm_nonneg _) (hq1 z hz)).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg _) (hq2 z hz))
        (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
    refine (hprod.mul_left (p 1)).congr fun q ↦ ?_
    dsimp only [Function.comp_apply]; rw [← norm_mvZPow, hterm z hz q, norm_mul, norm_pow, norm_pow]
  · have ⟨hz0, hz1⟩ := hzne z hz
    rw [zTransform_apply, ← waspIIEquiv.tsum_eq (fun k : D ↦ mvZPow z (-k.1) • (1 : ℂ))]
    have hrew : (fun q : ℕ × ℕ ↦ mvZPow z (-(waspIIEquiv q).1) • (1 : ℂ)) =
        fun q : ℕ × ℕ ↦ (z 1 / z 0) ^ q.1 * (z 1)⁻¹ ^ q.2 := funext fun q ↦ by
      rw [smul_eq_mul, mul_one, hterm z hz q]
    rw [hrew, ← tsum_mul_tsum_of_summable_norm
        (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hq1 z hz))
        (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hq2 z hz)),
      tsum_geometric_of_norm_lt_one (hq1 z hz), tsum_geometric_of_norm_lt_one (hq2 z hz)]
    have hne1 : 1 - (z 1)⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ by
      have hn1 := hq2 z hz; rw [← h, norm_one] at hn1; exact lt_irrefl _ hn1
    have hne2 : (z 1)⁻¹ - (z 0)⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ by
      have : ‖(z 1)⁻¹‖ = ‖(z 0)⁻¹‖ := congrArg norm h
      rw [norm_inv, norm_inv, inv_inj] at this; linarith [hz.2.2]
    have hne3 : 1 - z 1 / z 0 ≠ 0 := sub_ne_zero.2 fun h ↦ by
      have hn2 := hq1 z hz; rw [← h, norm_one] at hn2; exact lt_irrefl _ hn2
    field_simp [hz0, hz1, hne1, hne2, hne3]

end ExampleWasp

section LinearityAndInclusionExclusion

/-- Linearity of `HasZTransformOn` (`Prop. linear`). -/
theorem hasZTransformOn_linear {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f g : (Fin n → ℤ) → X}
    (α β : ℂ) (hf : HasZTransformOn D Ω f) (hg : HasZTransformOn D Ω g) :
    HasZTransformOn D Ω (α • f + β • g) := by
  have hf' := (hasZTransformOn_def D Ω f).1 hf
  have hg' := (hasZTransformOn_def D Ω g).1 hg
  refine (hasZTransformOn_def D Ω _).2 ⟨hf'.1, hf'.2.1, fun z hz ↦ ?_⟩
  have hfz := (hasZTransformAt_def D f z).1 (hf'.2.2 z hz)
  have hgz := (hasZTransformAt_def D g z).1 (hg'.2.2 z hz)
  refine (hasZTransformAt_def D _ z).2 ⟨hfz.1, fun p hp ↦ Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _)) (fun k ↦ ?_)
    (((hfz.2 p hp).mul_left ‖α‖).add ((hgz.2 p hp).mul_left ‖β‖))⟩
  have htri : p (α • f k.1 + β • g k.1) ≤ ‖α‖ * p (f k.1) + ‖β‖ * p (g k.1) := by
    refine (map_add_le_add p _ _).trans ?_; rw [map_smul_eq_mul, map_smul_eq_mul]
  calc p ((α • f + β • g) k.1) * mvNormZPow z (-k.1)
      ≤ (‖α‖ * p (f k.1) + ‖β‖ * p (g k.1)) * mvNormZPow z (-k.1) :=
        mul_le_mul_of_nonneg_right htri (mvNormZPow_nonneg _ _)
    _ = ‖α‖ * (p (f k.1) * mvNormZPow z (-k.1)) + ‖β‖ * (p (g k.1) * mvNormZPow z (-k.1)) := by
        ring

/-- Linearity of `zTransform` (`Prop. linear`). -/
theorem zTransform_linear {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f g : (Fin n → ℤ) → X}
    (α β : ℂ) (hf : HasZTransformOn D Ω f) (hg : HasZTransformOn D Ω g)
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform D (α • f + β • g) z = α • zTransform D f z + β • zTransform D g z := by
  have hf_sum := (((hasZTransformOn_def D Ω f).1 hf).2.2 z hz).summable
  have hg_sum := (((hasZTransformOn_def D Ω g).1 hg).2.2 z hz).summable
  rw [zTransform_apply, zTransform_apply, zTransform_apply,
    ← hf_sum.tsum_const_smul α, ← hg_sum.tsum_const_smul β,
    ← (hf_sum.const_smul α).tsum_add (hg_sum.const_smul β)]
  exact tsum_congr fun k ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm (mvZPow z (-k.1)) α, smul_comm (mvZPow z (-k.1)) β]

/-- Two-set finite additivity of `zTransform`:
`zTransform (D₁ ∪ D₂) f z + zTransform (D₁ ∩ D₂) f z = zTransform D₁ f z + zTransform D₂ f z`. -/
theorem zTransform_union_add_inter {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D₁ D₂ : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → X} {z : Fin n → ℂ}
    (hz : HasZTransformAt (D₁ ∪ D₂) f z) :
    zTransform (D₁ ∪ D₂) f z + zTransform (D₁ ∩ D₂) f z =
      zTransform D₁ f z + zTransform D₂ f z := by
  classical
  let g : (Fin n → ℤ) → X := fun k ↦ mvZPow z (-k) • f k
  have hsum_U : Summable ((D₁ ∪ D₂).indicator g) := (summable_subtype_iff_indicator).1 hz.summable
  have hsum_1 : Summable (D₁.indicator g) :=
    (summable_subtype_iff_indicator).1 (hasZTransformAt_mono_set Set.subset_union_left hz).summable
  have hsum_2 : Summable (D₂.indicator g) :=
    (summable_subtype_iff_indicator).1 (hasZTransformAt_mono_set Set.subset_union_right hz).summable
  have hsum_I : Summable ((D₁ ∩ D₂).indicator g) := (summable_subtype_iff_indicator).1
    (hasZTransformAt_mono_set (Set.inter_subset_left.trans Set.subset_union_left) hz).summable
  rw [zTransform_apply, zTransform_apply, zTransform_apply, zTransform_apply,
    tsum_subtype (D₁ ∪ D₂) g, tsum_subtype (D₁ ∩ D₂) g, tsum_subtype D₁ g, tsum_subtype D₂ g,
    ← hsum_U.tsum_add hsum_I, ← hsum_1.tsum_add hsum_2]
  exact tsum_congr fun k ↦ by by_cases hk1 : k ∈ D₁ <;> by_cases hk2 : k ∈ D₂ <;>
    simp [Set.indicator, hk1, hk2]

/-- Principle of inclusion-exclusion for `zTransform` over a finite family of index sets. -/
theorem zTransform_biUnion_finset {X ι : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} (S : Finset ι) (D : ι → Set (Fin n → ℤ))
    {f : (Fin n → ℤ) → X} {z : Fin n → ℂ} (hz : HasZTransformAt (⋃ i ∈ S, D i) f z) :
    zTransform (⋃ i ∈ S, D i) f z =
      ∑ T ∈ S.powerset with T.Nonempty,
        ((-1 : ℂ) ^ (T.card - 1)) • zTransform (⋂ i ∈ T, D i) f z := by
  classical
  let g : (Fin n → ℤ) → X := fun k ↦ mvZPow z (-k) • f k
  have hsum_sub {T : Finset ι} (hTS : T ⊆ S) (hTne : T.Nonempty) :
      Summable ((⋂ i ∈ T, D i).indicator g) := by
    obtain ⟨i₀, hi₀⟩ := hTne
    exact (summable_subtype_iff_indicator).1 (hasZTransformAt_mono_set
      ((Set.biInter_subset_of_mem hi₀).trans (Set.subset_biUnion_of_mem (hTS hi₀))) hz).summable
  have hsum_T : ∀ T ∈ S.powerset.filter Finset.Nonempty,
      Summable (fun k ↦ ((-1 : ℂ) ^ (T.card - 1)) • (⋂ i ∈ T, D i).indicator g k) :=
    fun T hT ↦ let ⟨hTS, hTne⟩ := Finset.mem_filter.1 hT
      (hsum_sub (Finset.mem_powerset.1 hTS) hTne).const_smul _
  have hrew : (∑ T ∈ S.powerset with T.Nonempty,
        ((-1 : ℂ) ^ (T.card - 1)) • zTransform (⋂ i ∈ T, D i) f z) =
      ∑ T ∈ S.powerset.filter Finset.Nonempty,
        ∑' k : Fin n → ℤ, ((-1 : ℂ) ^ (T.card - 1)) • (⋂ i ∈ T, D i).indicator g k :=
    Finset.sum_congr rfl fun T hT ↦ by
      obtain ⟨hTS, hTne⟩ := Finset.mem_filter.1 hT
      rw [zTransform_apply, tsum_subtype (⋂ i ∈ T, D i) g,
        ← (hsum_sub (Finset.mem_powerset.1 hTS) hTne).tsum_const_smul _]
  rw [zTransform_apply, tsum_subtype (⋃ i ∈ S, D i) g, hrew, ← Summable.tsum_finsetSum hsum_T]
  refine tsum_congr fun k ↦ ?_
  let A : Finset ι := S.filter fun i ↦ k ∈ D i
  have hmem_T (T : Finset ι) (hT : T ∈ S.powerset) : (k ∈ ⋂ i ∈ T, D i) ↔ T ∈ A.powerset := by
    simp only [Set.mem_iInter, Finset.mem_powerset, Finset.subset_iff, A, Finset.mem_filter]
    exact ⟨fun h i hi ↦ ⟨Finset.mem_powerset.1 hT hi, h i hi⟩, fun h i hi ↦ (h hi).2⟩
  have hsum_k : (∑ T ∈ S.powerset.filter Finset.Nonempty,
      ((-1 : ℂ) ^ (T.card - 1)) • (⋂ i ∈ T, D i).indicator g k) =
      (∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℂ) ^ (T.card - 1)) • g k := by
    rw [Finset.sum_smul]
    have hsub_ps : A.powerset.filter Finset.Nonempty ⊆ S.powerset.filter Finset.Nonempty :=
      fun T hT ↦ by
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact ⟨hT.1.trans (Finset.filter_subset _ _), hT.2⟩
    rw [← Finset.sum_subset hsub_ps]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.mem_filter] at hT
      have hk_in := (hmem_T T
        (Finset.filter_subset _ _ (hsub_ps (Finset.mem_filter.2 hT)))).2 hT.1
      simp [Set.indicator, hk_in]
    · intro T hT hTA
      rw [Finset.mem_filter] at hT hTA
      have hk_not : k ∉ ⋂ i ∈ T, D i := fun hk ↦ hTA ⟨(hmem_T T hT.1).1 hk, hT.2⟩
      simp [Set.indicator, hk_not]
  rw [hsum_k]
  by_cases hkU : k ∈ ⋃ i ∈ S, D i
  · obtain ⟨i, hiS, hki⟩ := Set.mem_iUnion₂.1 hkU
    have hA_ne : A.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hiS, hki⟩⟩
    have hcast : (∑ T ∈ A.powerset, (-1 : ℂ) ^ T.card) = 0 := by
      exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hA_ne
    have hsplit : (∑ T ∈ A.powerset, (-1 : ℂ) ^ T.card) =
        1 + ∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℂ) ^ T.card := by
      have heq : A.powerset = insert ∅ (A.powerset.filter Finset.Nonempty) := by
        ext T; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter,
          Finset.nonempty_iff_ne_empty]
        by_cases hne : T = ∅ <;> simp [hne]
      conv_lhs => rw [heq, Finset.sum_insert (by simp)]
      simp
    have hcoef : (∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℂ) ^ (T.card - 1)) = 1 := by
      have hneg (T : Finset ι) (hT : T ∈ A.powerset.filter Finset.Nonempty) :
          (-1 : ℂ) ^ (T.card - 1) = -((-1 : ℂ) ^ T.card) := by
        have hpos : 1 ≤ T.card := (Finset.mem_filter.1 hT).2.card_pos
        calc (-1 : ℂ) ^ (T.card - 1) = (-1 : ℂ) ^ (T.card - 1) * ((-1 : ℂ) * (-1 : ℂ)) := by ring
          _ = -((-1 : ℂ) ^ ((T.card - 1) + 1)) := by rw [pow_succ]; ring
          _ = -((-1 : ℂ) ^ T.card) := by rw [Nat.sub_add_cancel hpos]
      rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
      linear_combination -hsplit.symm.trans hcast
    simp [Set.indicator, hkU, hcoef]
  · have hA_empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi ↦
      let ⟨hiS, hki⟩ := Finset.mem_filter.1 hi; hkU (Set.mem_iUnion₂.2 ⟨i, hiS, hki⟩)
    have hfilt : A.powerset.filter Finset.Nonempty = ∅ := by ext T; simp [hA_empty]
    simp [Set.indicator, hkU, hfilt]

end LinearityAndInclusionExclusion

section ModulationAndShift

private lemma complex_zpow_neg_mul_zpow {z a : ℂ} (ha : a ≠ 0) {k : ℤ}
    (hza : z = 0 → 0 ≤ -k) :
    z ^ (-k) * a ^ k = (z / a) ^ (-k) := by
  by_cases hz0 : z = 0
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hza hz0)
    have hk : k = -(m : ℤ) := by omega
    cases m with
    | zero => simp [hk]
    | succ m =>
      rw [hk, neg_neg, hz0, zero_div]
      norm_cast
      simp [zero_pow (Nat.succ_ne_zero m)]
  · have hne : a ^ (-k) ≠ 0 := zpow_ne_zero _ ha
    rw [eq_comm]
    calc (z / a) ^ (-k)
        = (z / a) ^ (-k) * a ^ (-k) / a ^ (-k) := (mul_div_cancel_right₀ _ hne).symm
      _ = ((z / a) * a) ^ (-k) / a ^ (-k) := by rw [← mul_zpow]
      _ = z ^ (-k) / a ^ (-k) := by rw [div_mul_cancel₀ z ha]
      _ = z ^ (-k) * a ^ k := by rw [div_eq_mul_inv, zpow_neg a k, inv_inv]

/-- Modulation property (`Prop. manulakis0`): exponential rescaling in index space corresponds to
coordinatewise division in `ℂⁿ`. -/
theorem hasZTransformOn_modulation {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f w : (Fin n → ℤ) → X}
    {a : Fin n → ℂ} (ha : ∀ i : Fin n, a i ≠ 0)
    (hf_eq : ∀ k ∈ D, f k = (∏ i : Fin n, a i ^ k i) • w k)
    (hw : HasZTransformOn D ((fun z i ↦ z i / a i) '' Ω) w) :
    HasZTransformOn D Ω f := by
  have hw' := (hasZTransformOn_def D _ w).1 hw
  obtain ⟨_, z₀, hz₀, _⟩ := hw'.2.1
  refine (hasZTransformOn_def D Ω f).2 ⟨hw'.1, ⟨z₀, hz₀⟩, fun z hz ↦ ?_⟩
  have hwa := (hasZTransformAt_def D w _).1 (hw'.2.2 (fun i ↦ z i / a i) ⟨z, hz, rfl⟩)
  refine (hasZTransformAt_def D f z).2 ⟨fun k hk ↦ (zPowDefined_iff _ _).2 fun i hzi ↦
      (zPowDefined_iff _ _).1 (hwa.1 k hk) i (by simp [hzi]), fun p hp ↦ ?_⟩
  refine (hwa.2 p hp).congr fun k ↦ ?_
  rw [hf_eq k.1 k.2, map_smul_eq_mul, norm_prod, mul_comm (∏ _, _), mul_assoc]; congr 1
  rw [mvNormZPow_def, mvNormZPow_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : z i ^ (-(k.1 i)) * a i ^ k.1 i = (z i / a i) ^ (-(k.1 i)) :=
    complex_zpow_neg_mul_zpow (ha i) fun hzi ↦
      (zPowDefined_iff _ _).1 (hwa.1 k.1 k.2) i (by simp [hzi])
  calc ‖z i / a i‖ ^ (-k.1) i
      = ‖(z i / a i) ^ (-(k.1 i))‖ := by rw [← norm_zpow]; rfl
    _ = ‖z i ^ (-(k.1 i)) * a i ^ k.1 i‖ := by rw [← hsub]
    _ = ‖a i ^ k.1 i‖ * ‖z i‖ ^ (-k.1) i := by
        rw [mul_comm, norm_mul, norm_zpow, norm_zpow]; rfl

/-- Modulation identity (`Prop. manulakis0`):
`zTransform D f z = zTransform D w (fun i ↦ z i / a i)`. -/
theorem zTransform_modulation {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f w : (Fin n → ℤ) → X}
    {a : Fin n → ℂ} (ha : ∀ i : Fin n, a i ≠ 0)
    (hf_eq : ∀ k ∈ D, f k = (∏ i : Fin n, a i ^ k i) • w k)
    (hw : HasZTransformOn D ((fun z i ↦ z i / a i) '' Ω) w)
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform D f z = zTransform D w (fun i ↦ z i / a i) := by
  have hwa := (hasZTransformAt_def D w _).1
    (((hasZTransformOn_def D _ w).1 hw).2.2 (fun i ↦ z i / a i) ⟨z, hz, rfl⟩)
  rw [zTransform_apply, zTransform_apply]
  refine tsum_congr fun k ↦ ?_
  rw [hf_eq k.1 k.2, smul_smul, mvZPow_def, mvZPow_def, ← Finset.prod_mul_distrib]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ complex_zpow_neg_mul_zpow (ha i) fun hzi ↦
    (zPowDefined_iff _ _).1 (hwa.1 k.1 k.2) i (by simp [hzi])

private lemma z_eq_zero_imp_shift_eq_zero {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → X}
    {z : Fin n → ℂ} {a : Fin n → ℤ} (hD : D.Nonempty) (haD : ∀ k ∈ D, a + k ∈ D)
    (hzf : HasZTransformAt D f z) (hza : ZPowDefined z a) :
    ∀ i : Fin n, z i = 0 → a i = 0 := by
  intro i hzi
  have hai_nn : 0 ≤ a i := (zPowDefined_iff z a).1 hza i hzi
  by_contra hne
  have hai_pos : 1 ≤ a i := by omega
  obtain ⟨k₀, hk₀⟩ := hD
  have hiter (m : ℕ) : m • a + k₀ ∈ D := by
    induction m with
    | zero => simpa using hk₀
    | succ m ih => rw [add_smul, one_smul, add_comm (m • a) a, add_assoc]; exact haD _ ih
  let m : ℕ := (k₀ i).natAbs + 1
  have hm_zpow := (zPowDefined_iff z (-(m • a + k₀))).1
    (((hasZTransformAt_def D f z).1 hzf).1 _ (hiter m)) i hzi
  have hcoord : (m • a + k₀) i = (m : ℤ) * a i + k₀ i := by simp [nsmul_eq_mul]
  have hle : -((k₀ i).natAbs : ℤ) ≤ k₀ i := by
    cases Int.natAbs_eq (k₀ i) with
    | inl h => omega
    | inr h => omega
  have hmul : (m : ℤ) * 1 ≤ (m : ℤ) * a i := Int.mul_le_mul_of_nonneg_left hai_pos (by positivity)
  rw [Pi.neg_apply, hcoord] at hm_zpow; omega

/-- Shifting convergence (`Prop. manulakis`): if `a + D ⊆ D`, `HasZTransformOn D Ω f`, and
`∀ z ∈ Ω, ZPowDefined z a`, then `HasZTransformOn D Ω (fun k ↦ f (a + k))`. -/
theorem hasZTransformOn_shift {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (a : Fin n → ℤ) (haD : ∀ k ∈ D, a + k ∈ D) (hf : HasZTransformOn D Ω f)
    (hza : ∀ z ∈ Ω, ZPowDefined z a) :
    HasZTransformOn D Ω (fun k ↦ f (a + k)) := by
  have hf' := (hasZTransformOn_def D Ω f).1 hf
  refine (hasZTransformOn_def D Ω _).2 ⟨hf'.1, hf'.2.1, fun z hz ↦ ?_⟩
  have hzf := hf'.2.2 z hz
  have hzf' := (hasZTransformAt_def D f z).1 hzf
  refine (hasZTransformAt_def D _ z).2 ⟨hzf'.1, fun p hp ↦ ?_⟩
  have hginj : Function.Injective (fun k : D ↦ (⟨a + k.1, haD k.1 k.2⟩ : D)) :=
    fun _ _ h ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  have hsub_sum : Summable fun k : D ↦ p (f (a + k.1)) * mvNormZPow z (-(a + k.1)) :=
    ((hzf'.2 p hp).comp_injective hginj).congr fun _ ↦ rfl
  refine (hsub_sum.mul_left (mvNormZPow z a)).congr fun k ↦ ?_
  have hz_ak : ZPowDefined z (-(a + k.1)) := hzf'.1 (a + k.1) (haD k.1 k.2)
  rw [mul_left_comm, ← mvNormZPow_add (hza z hz) hz_ak,
    show a + -(a + k.1) = -k.1 from funext fun i ↦ by simp]

/-- Absolute convergence of the boundary sum `D \ (a + D)` in the shifting theorem. -/
theorem hasZTransformAt_shift_boundary {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → X}
    (a : Fin n → ℤ) {z : Fin n → ℂ} (hzf : HasZTransformAt D f z) :
    HasZTransformAt (D \ ((fun k ↦ a + k) '' D)) f z :=
  hasZTransformAt_mono_set Set.sdiff_subset hzf

/-- Unconditional summability of the boundary sum `∑' k : ↑(D \ (a + D)), mvZPow z (-k) • f k`. -/
theorem summable_zTransform_shift_boundary {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ} {D : Set (Fin n → ℤ)}
    {f : (Fin n → ℤ) → X} (a : Fin n → ℤ) {z : Fin n → ℂ} (hzf : HasZTransformAt D f z) :
    Summable fun k : ↑(D \ ((fun k ↦ a + k) '' D)) ↦ mvZPow z (-k.1) • f k.1 :=
  (hasZTransformAt_shift_boundary a hzf).summable

/-- Shifting formula (`Prop. manulakis`):
`zTransform D (fun k ↦ f (a + k)) z = mvZPow z a • (zTransform D f z - ∑' k, ...)` over the
boundary `D \ (a + D)`. -/
theorem zTransform_shift {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (a : Fin n → ℤ) (haD : ∀ k ∈ D, a + k ∈ D) (hf : HasZTransformOn D Ω f)
    (hza : ∀ z ∈ Ω, ZPowDefined z a) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform D (fun k ↦ f (a + k)) z =
      mvZPow z a • (zTransform D f z -
        ∑' k : ↑(D \ ((fun k ↦ a + k) '' D)), mvZPow z (-k.1) • f k.1) := by
  classical
  have hzf := ((hasZTransformOn_def D Ω f).1 hf).2.2 z hz
  have hzf' := (hasZTransformAt_def D f z).1 hzf
  let S₁ : Set (Fin n → ℤ) := (fun k ↦ a + k) '' D
  let S₂ : Set (Fin n → ℤ) := D \ S₁
  let term : (Fin n → ℤ) → X := fun k ↦ mvZPow z (-k) • f k
  have hS₁_sub : S₁ ⊆ D := by rintro _ ⟨k, hk, rfl⟩; exact haD k hk
  have hsum_S₁ : Summable (S₁.indicator term) :=
    (summable_subtype_iff_indicator).1 (hasZTransformAt_mono_set hS₁_sub hzf).summable
  have hsum_S₂ : Summable (S₂.indicator term) :=
    (summable_subtype_iff_indicator).1 (hasZTransformAt_mono_set Set.sdiff_subset hzf).summable
  have hsplit : D.indicator term = fun k ↦ S₁.indicator term k + S₂.indicator term k := funext
    fun k ↦ by
      by_cases hk1 : k ∈ S₁
      · have hk : k ∈ D := hS₁_sub hk1
        simp [Set.indicator, hk, hk1, S₂]
      · by_cases hk : k ∈ D <;> simp [Set.indicator, hk, hk1, S₂]
  have hdiff_eq : zTransform D f z - ∑' k : S₂, mvZPow z (-k.1) • f k.1 = ∑' k : S₁, term k.1 := by
    rw [zTransform_apply, tsum_subtype D term, tsum_subtype S₂ term, tsum_subtype S₁ term,
      hsplit, hsum_S₁.tsum_add hsum_S₂, add_sub_cancel_right]
  let e : D ≃ S₁ :=
    { toFun := fun k ↦ ⟨a + k.1, k.1, k.2, rfl⟩
      invFun := fun w ↦ ⟨w.1 - a, by obtain ⟨k, hk, hwk⟩ := w.2; rwa [← hwk, add_sub_cancel_left]⟩
      left_inv := fun k ↦ Subtype.ext (add_sub_cancel_left a k.1)
      right_inv := fun w ↦ Subtype.ext (add_sub_cancel a w.1) }
  have hsum_D_shift : Summable fun k : D ↦ term (e k).1 :=
    (e.summable_iff.2 ((summable_subtype_iff_indicator).2 hsum_S₁)).congr fun _ ↦ rfl
  rw [hdiff_eq, ← e.tsum_eq (fun k : S₁ ↦ term k.1), ← hsum_D_shift.tsum_const_smul,
    zTransform_apply]
  refine tsum_congr fun k ↦ ?_
  have hz_ak : ZPowDefined z (-(a + k.1)) := hzf'.1 (a + k.1) (haD k.1 k.2)
  dsimp only [e, Equiv.coe_fn_mk, term]
  rw [smul_smul, ← mvZPow_add (hza z hz) hz_ak,
    show a + -(a + k.1) = -k.1 from funext fun i ↦ by simp]

end ModulationAndShift

end Papers.arxiv_2602_13381
