module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2601_17030.CorrespondencePrinciple
public import Papers.arxiv_2601_17030.HydraDefs
public import Papers.arxiv_2601_17030.PAdicRing
public import Papers.arxiv_2601_17030.PadicFourier
public import Papers.arxiv_2601_17030.PrelimDynamics

import all Papers.arxiv_2601_17030.CorrespondencePrinciple
import all Papers.arxiv_2601_17030.HydraDefs
import all Papers.arxiv_2601_17030.PrelimDynamics
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Scalar Counterexample to Theorem `thm:CP` (`arXiv:2601.17030v4`)

Constructs a proper, centered, integral, non-scalar `ℚ`-linear `(1 + i)`-Hydra map
`nonScalarCPHydra` on `ℤ[i]` with fraction field `ℚ(i)` satisfying every standing hypothesis of
Theorem `thm:CP` (`Hydra_Map_Formalism.tex:1494-1508`, `arXiv:2601.17030v4`), yet violating
`thm:CP` at `z₀ = 2 + i`.
-/

public section

namespace Papers.arxiv_2601_17030

/-! ### Rational Coordinates on `ℚ(i)` and Cosets of `(1 + i)` -/

section GaussCoords

private abbrev GaussQ := QuadraticAlgebra ℚ (-1) 0

private lemma not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨q, hq⟩; nlinarith [sq_nonneg q]

private lemma gaussQ_norm_apply (z : GaussQ) : QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [QuadraticAlgebra.norm_def]; ring

private lemma gaussQ_norm_eq_zero_iff (z : GaussQ) : QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  rw [gaussQ_norm_apply]
  exact ⟨fun h ↦ by ext <;> dsimp <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im],
    fun h ↦ by simp [h]⟩

private def gaussIntToQ : GaussianInt →+* GaussQ where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    ext
    · change ((x.re * y.re + (-1 : ℤ) * x.im * y.im : ℤ) : ℚ) = _; push_cast; simp
    · change ((x.re * y.im + x.im * y.re : ℤ) : ℚ) = _; push_cast; simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

private lemma gaussIntToQ_injective : Function.Injective gaussIntToQ := fun _ _ h ↦
  Zsqrtd.ext (Int.cast_injective (congr_arg QuadraticAlgebra.re h))
    (Int.cast_injective (congr_arg QuadraticAlgebra.im h))

private noncomputable def gaussKToQ : GaussK →+* GaussQ := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one_rat⟩
  exact IsFractionRing.lift gaussIntToQ_injective

private lemma gaussKToQ_algebraMap (z : GaussianInt) :
    gaussKToQ (algebraMap GaussianInt GaussK z) = ⟨z.re, z.im⟩ := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one_rat⟩
  exact IsFractionRing.lift_algebraMap gaussIntToQ_injective z

private lemma gaussKToQ_rat (q : ℚ) :
    gaussKToQ (algebraMap ℚ GaussK q) = QuadraticAlgebra.C q := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one_rat⟩
  rw [show algebraMap ℚ GaussK q = (q : GaussK) from rfl, map_ratCast]; rfl

private noncomputable def gaussI : GaussK := algebraMap GaussianInt GaussK ⟨0, 1⟩

private noncomputable def qToGaussK : GaussQ →+* GaussK where
  toFun z := algebraMap ℚ GaussK z.re + algebraMap ℚ GaussK z.im * gaussI
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    have hI : gaussI * gaussI = -1 := by
      rw [gaussI, ← map_mul, show (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 by decide, map_neg, map_one]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero, neg_mul,
      one_mul, map_add, map_mul, map_neg]
    linear_combination (algebraMap ℚ GaussK x.im * algebraMap ℚ GaussK y.im) * hI.symm
  map_zero' := by simp
  map_add' _ _ := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring

private lemma gaussKToQ_qToGaussK (z : GaussQ) : gaussKToQ (qToGaussK z) = z := by
  change gaussKToQ (algebraMap ℚ GaussK z.re + algebraMap ℚ GaussK z.im * gaussI) = z
  rw [map_add, map_mul, gaussI, gaussKToQ_algebraMap, gaussKToQ_rat, gaussKToQ_rat]; ext <;> simp

private lemma qToGaussK_gaussKToQ (x : GaussK) : qToGaussK (gaussKToQ x) = x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := GaussianInt) x
  have h1 : ∀ z : GaussianInt, qToGaussK (gaussKToQ (algebraMap GaussianInt GaussK z)) =
      algebraMap GaussianInt GaussK z := fun z ↦ by
    rw [gaussKToQ_algebraMap]
    change algebraMap ℚ GaussK (z.re : ℚ) + algebraMap ℚ GaussK (z.im : ℚ) * gaussI = _
    have hc : ∀ n : ℤ,
        algebraMap ℚ GaussK (n : ℚ) = algebraMap GaussianInt GaussK (n : GaussianInt) :=
      fun n ↦ by simp [map_intCast]
    rw [hc, hc, gaussI, ← map_mul, ← map_add]; congr 1; ext <;> simp
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one_rat⟩
  rw [map_div₀, map_div₀, h1 a, h1 b]

private noncomputable def gaussKToQEquiv : GaussK ≃ₗ[ℚ] GaussQ where
  toFun := gaussKToQ; invFun := qToGaussK
  left_inv := qToGaussK_gaussKToQ; right_inv := gaussKToQ_qToGaussK
  map_add' := map_add gaussKToQ
  map_smul' q x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, gaussKToQ_rat]; rfl

private lemma gaussKToQ_injective : Function.Injective gaussKToQ := gaussKToQEquiv.injective

private lemma mem_gaussLambda_iff_even (z : GaussianInt) :
    z ∈ gaussLambda ↔ Even (z.re + z.im) := by
  change z ∈ Ideal.span {(⟨1, 1⟩ : GaussianInt)} ↔ Even (z.re + z.im)
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.re, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨⟨t, t - z.re⟩, ?_⟩⟩
  · have hre := congr_arg Zsqrtd.re hc; have him := congr_arg Zsqrtd.im hc; simp at hre him; omega
  · apply Zsqrtd.ext
    · simp
    · simp; omega

private lemma gaussQuot_one_ne_zero : (1 : GaussianInt ⧸ gaussLambda) ≠ 0 := fun h ↦ by
  rcases (mem_gaussLambda_iff_even 1).mp ((Ideal.Quotient.eq_zero_iff_mem).mp h) with ⟨k, hk⟩
  change (1 : ℤ) + 0 = k + k at hk; omega

private lemma gaussQuot_eq_zero_or_one (j : GaussianInt ⧸ gaussLambda) : j = 0 ∨ j = 1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective j
  rcases Int.even_or_odd (z.re + z.im) with hev | ⟨k, hk⟩
  · exact Or.inl ((Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_gaussLambda_iff_even z).mpr hev))
  · have hsub : z - 1 ∈ gaussLambda := (mem_gaussLambda_iff_even (z - 1)).mpr
      ⟨k, by change (z.re - 1) + (z.im - 0) = k + k; omega⟩
    exact Or.inr (by simpa [sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem).mpr hsub)

private lemma gaussCosetEnum_symm_zero : gaussCosetEnum.equiv.symm 0 = 0 :=
  (Equiv.symm_apply_eq _).mpr gaussCosetEnum.map_zero.symm

private lemma gaussCosetEnum_symm_one : gaussCosetEnum.equiv.symm 1 = 1 := by
  rcases gaussQuot_eq_zero_or_one (gaussCosetEnum.equiv.symm 1) with h0 | h1
  · exact absurd (gaussCosetEnum.equiv.symm.injective (h0.trans gaussCosetEnum_symm_zero.symm))
      (by decide)
  · exact h1

end GaussCoords

/-! ### Construction and Structural Properties of `nonScalarCPHydra` -/

section HydraConstruction

private def r0Q : GaussQ ≃ₗ[ℚ] GaussQ where
  toFun z := ⟨3 * (z.re + z.im) / 2, 3 * (z.re - z.im) / 2⟩
  invFun z := ⟨(z.re + z.im) / 3, (z.re - z.im) / 3⟩
  left_inv _ := by ext <;> dsimp <;> ring
  right_inv _ := by ext <;> dsimp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

private def r1Q : GaussQ ≃ₗ[ℚ] GaussQ where
  toFun z := ⟨3 * z.re / 2 + 9 * z.im / 2, 6 * z.im⟩
  invFun z := ⟨2 * z.re / 3 - z.im / 2, z.im / 6⟩
  left_inv _ := by ext <;> dsimp <;> ring
  right_inv _ := by ext <;> dsimp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

private noncomputable def r0K : GaussK ≃ₗ[ℚ] GaussK :=
  (gaussKToQEquiv.trans r0Q).trans gaussKToQEquiv.symm
private noncomputable def r1K : GaussK ≃ₗ[ℚ] GaussK :=
  (gaussKToQEquiv.trans r1Q).trans gaussKToQEquiv.symm
private noncomputable def c1K : GaussK := qToGaussK ⟨-23 / 2, -8⟩

private lemma gaussKToQ_r0K (x : GaussK) : gaussKToQ (r0K x) = r0Q (gaussKToQ x) :=
  gaussKToQ_qToGaussK _
private lemma gaussKToQ_r1K (x : GaussK) : gaussKToQ (r1K x) = r1Q (gaussKToQ x) :=
  gaussKToQ_qToGaussK _
private lemma gaussKToQ_c1K : gaussKToQ c1K = ⟨-23 / 2, -8⟩ := gaussKToQ_qToGaussK _

/-- Non-scalar proper, centered, integral `ℚ`-linear `(1 + i)`-Hydra map on `ℤ[i]` serving as a
counterexample to Theorem `thm:CP` without `K`-linearity. -/
noncomputable def nonScalarCPHydra : HydraMap ℚ GaussianInt GaussK gaussLambda where
  ideal_ne_bot := fun h ↦ by
    have hmem : (⟨1, 1⟩ : GaussianInt) ∈ gaussLambda := Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at hmem; exact absurd (congr_arg Zsqrtd.re hmem) (by norm_num)
  ideal_ne_top := fun h ↦ by
    rcases Ideal.mem_span_singleton.mp (h.symm ▸ Submodule.mem_top : (1 : GaussianInt) ∈ _)
      with ⟨c, hc⟩
    have hn := congr_arg Zsqrtd.norm hc
    rw [Zsqrtd.norm_one, Zsqrtd.norm_mul,
      show Zsqrtd.norm (⟨1, 1⟩ : GaussianInt) = 2 by decide] at hn; omega
  branch j := by classical exact if j = 0 then ⟨r0K, 0⟩ else ⟨r1K, c1K⟩
  maps_coset j z hz := by
    classical rcases gaussQuot_eq_zero_or_one j with rfl | rfl
    · rcases (mem_gaussLambda_iff_even z).mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz) with ⟨t, ht⟩
      refine ⟨⟨3 * t, 3 * (t - z.im)⟩, gaussKToQ_injective ?_⟩
      simp only [↓reduceIte, AffMap.coe_mk, add_zero, gaussKToQ_algebraMap, gaussKToQ_r0K]
      have hqt : (z.re : ℚ) + (z.im : ℚ) = 2 * (t : ℚ) := by
        exact_mod_cast (by omega : z.re + z.im = 2 * t)
      ext <;> simp only [r0Q, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] <;>
        push_cast <;> linarith
    · rcases (mem_gaussLambda_iff_even (z - 1)).mp (by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hz, map_one, sub_self]) with ⟨t, ht⟩
      refine ⟨⟨3 * t + 3 * z.im - 10, 6 * z.im - 8⟩, gaussKToQ_injective ?_⟩
      simp only [gaussQuot_one_ne_zero, ↓reduceIte, AffMap.coe_mk, map_add, gaussKToQ_algebraMap,
        gaussKToQ_r1K, gaussKToQ_c1K]
      have hqt : (z.re : ℚ) + (z.im : ℚ) = 2 * (t : ℚ) + 1 := by
        exact_mod_cast (show z.re + z.im = 2 * t + 1 by
          change (z.re - 1) + (z.im - 0) = t + t at ht; omega)
      ext <;> simp only [r1Q, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;> push_cast <;> linarith

private lemma nonScalarCPHydra_branch_zero : nonScalarCPHydra.branch 0 = ⟨r0K, 0⟩ := by
  classical simp [nonScalarCPHydra]
private lemma nonScalarCPHydra_branch_one : nonScalarCPHydra.branch 1 = ⟨r1K, c1K⟩ := by
  classical simp [nonScalarCPHydra, gaussQuot_one_ne_zero]

/-- `nonScalarCPHydra` is proper (`det (1 - r₀) = -7/2 ≠ 0`). -/
theorem nonScalarCPHydra_isProper : nonScalarCPHydra.IsProper := by
  rw [HydraMap.isProper_def]
  let invQ : GaussQ → GaussQ := fun w ↦ ⟨-(5 * w.re + 3 * w.im) / 7, (-3 * w.re + w.im) / 7⟩
  have h1 : ∀ x : GaussK,
      gaussKToQ (nonScalarCPHydra.oneSubZeroLinear x) = gaussKToQ x - r0Q (gaussKToQ x) :=
    fun x ↦ by
      rw [HydraMap.oneSubZeroLinear_apply, nonScalarCPHydra_branch_zero, map_sub, gaussKToQ_r0K]
  refine ⟨fun x y hxy ↦ gaussKToQ_injective ?_, fun y ↦ ⟨qToGaussK (invQ (gaussKToQ y)), ?_⟩⟩
  · have hq := congr_arg gaussKToQ hxy; rw [h1, h1] at hq
    have hre := congr_arg QuadraticAlgebra.re hq; have him := congr_arg QuadraticAlgebra.im hq
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, r0Q, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk] at hre him
    ext <;> linarith
  · apply gaussKToQ_injective; rw [h1, gaussKToQ_qToGaussK]
    ext <;> simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, invQ, r0Q,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] <;> ring

/-- `nonScalarCPHydra` is centered (`c₀ = 0`). -/
theorem nonScalarCPHydra_isCentered : nonScalarCPHydra.IsCentered := by
  rw [HydraMap.isCentered_iff_shift_eq_zero, nonScalarCPHydra_branch_zero]

/-- `nonScalarCPHydra` is integral. -/
theorem nonScalarCPHydra_isIntegral : nonScalarCPHydra.IsIntegral := by
  rw [HydraMap.isIntegral_def]; intro z j
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, nonScalarCPHydra.maps_coset j z⟩
  have hq := congr_arg gaussKToQ hw; rw [gaussKToQ_algebraMap] at hq
  rcases gaussQuot_eq_zero_or_one j with rfl | rfl
  · rw [nonScalarCPHydra_branch_zero, AffMap.coe_mk, add_zero, gaussKToQ_r0K,
      gaussKToQ_algebraMap] at hq
    have hre := congr_arg QuadraticAlgebra.re hq
    simp only [r0Q, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hre
    have h2 : (2 : ℤ) * w.re = 3 * (z.re + z.im) := by
      exact_mod_cast (show ((2 * w.re : ℤ) : ℚ) = ((3 * (z.re + z.im) : ℤ) : ℚ) by
        push_cast; linarith)
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      ((mem_gaussLambda_iff_even z).mpr ⟨w.re - (z.re + z.im), by omega⟩)
  · rw [nonScalarCPHydra_branch_one, AffMap.coe_mk, map_add, gaussKToQ_r1K,
      gaussKToQ_algebraMap, gaussKToQ_c1K] at hq
    have hre := congr_arg QuadraticAlgebra.re hq
    simp only [QuadraticAlgebra.re_add, r1Q, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk] at hre
    have h2 : (2 : ℤ) * w.re = 3 * z.re + 9 * z.im - 23 := by
      exact_mod_cast (show ((2 * w.re : ℤ) : ℚ) = ((3 * z.re + 9 * z.im - 23 : ℤ) : ℚ) by
        push_cast; linarith)
    simpa [sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem).mpr
      ((mem_gaussLambda_iff_even (z - 1)).mpr
        ⟨w.re - z.re - 4 * z.im + 11, by change (z.re - 1) + (z.im - 0) = _; omega⟩)

/-- `nonScalarCPHydra` is not `ℚ(i)`-linear (`IsScalarHydra` fails on branch `0`). -/
theorem nonScalarCPHydra_not_isScalar : ¬ nonScalarCPHydra.IsScalarHydra := by
  intro hSc; obtain ⟨a, ha⟩ := hSc 0
  have h1 := congr_arg gaussKToQ (ha 1); have hi := congr_arg gaussKToQ (ha gaussI)
  rw [nonScalarCPHydra_branch_zero] at h1 hi
  simp only [gaussKToQ_r0K, map_mul, map_one, mul_one, gaussI, gaussKToQ_algebraMap] at h1 hi
  rw [← h1] at hi
  have hre := congr_arg QuadraticAlgebra.re hi
  simp only [QuadraticAlgebra.re_mul, r0Q, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hre
  norm_num at hre

end HydraConstruction

/-! ### Inert `3`-Adic Absolute Value and Hypothesis (i) -/

section InertThreeAbv

private lemma padicNorm_eq_one_not_dvd {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : padicNorm p q = 1) :
    ¬ p ∣ q.den ∧ ¬ (p : ℤ) ∣ q.num := by
  have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden : ¬ p ∣ q.den := fun hdvd ↦ by
    have hnum : ¬ (p : ℤ) ∣ q.num := fun hndvd ↦
      hp.out.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hndvd) hdvd)
    have hpos : 0 < padicNorm p (q.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _)
      (Ne.symm (padicNorm.ne_zero (Nat.cast_ne_zero.mpr q.den_pos.ne')))
    rw [hqeq, padicNorm.div, (padicNorm.int_eq_one_iff q.num).mpr hnum, one_div] at hq
    linarith [(one_lt_inv₀ hpos).mpr ((padicNorm.nat_lt_one_iff (p := p) q.den).mpr hdvd)]
  refine ⟨hden, ?_⟩
  rw [hqeq, padicNorm.div, (padicNorm.nat_eq_one_iff q.den).mpr hden, div_one] at hq
  exact (padicNorm.int_eq_one_iff q.num).mp hq

private lemma padicNorm_gaussNorm_cases {p : ℕ} [Fact p.Prime] {c : ℚ}
    (hc : ∀ q : ℚ, padicNorm p q = 1 → padicNorm p (q ^ 2 + 1) = c) (z : GaussQ) :
    padicNorm p (QuadraticAlgebra.norm z) =
        c * (max (padicNorm p z.re) (padicNorm p z.im)) ^ 2 ∨
      padicNorm p (QuadraticAlgebra.norm z) =
        (max (padicNorm p z.re) (padicNorm p z.im)) ^ 2 := by
  have ht1 : padicNorm p (z.re ^ 2) = (padicNorm p z.re) ^ 2 := by rw [sq, sq, padicNorm.mul]
  have ht2 : padicNorm p (z.im ^ 2) = (padicNorm p z.im) ^ 2 := by rw [sq, sq, padicNorm.mul]
  rw [gaussQ_norm_apply]
  by_cases heq : padicNorm p z.re = padicNorm p z.im
  · left; by_cases him : z.im = 0
    · simp [padicNorm.zero_of_padicNorm_eq_zero (by simpa [him] using heq), him]
    · have hq : padicNorm p (z.re / z.im) = 1 := by
        rw [padicNorm.div, heq, div_self (padicNorm.ne_zero him)]
      have hfac : z.re ^ 2 + z.im ^ 2 = z.im ^ 2 * ((z.re / z.im) ^ 2 + 1) := by field_simp
      rw [hfac, padicNorm.mul, ht2, hc _ hq, heq, max_self, mul_comm]
  · right
    have hne : padicNorm p (z.re ^ 2) ≠ padicNorm p (z.im ^ 2) := by
      rw [ht1, ht2]
      exact fun h ↦ heq ((sq_eq_sq₀ (padicNorm.nonneg _) (padicNorm.nonneg _)).mp h)
    rw [padicNorm.add_eq_max_of_ne hne, ht1, ht2]
    rcases le_total (padicNorm p z.re) (padicNorm p z.im) with hle | hle
    · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (padicNorm.nonneg _) hle 2)]
    · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (padicNorm.nonneg _) hle 2)]

private lemma padicNorm_three_gaussNorm (z : GaussQ) :
    padicNorm 3 (QuadraticAlgebra.norm z) = (max (padicNorm 3 z.re) (padicNorm 3 z.im)) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc : ∀ q : ℚ, padicNorm 3 q = 1 → padicNorm 3 (q ^ 2 + 1) = 1 := fun q hq ↦ by
    obtain ⟨hden, hnum⟩ := padicNorm_eq_one_not_dvd hq
    have hnot_dvd : ¬ (3 : ℤ) ∣ q.num ^ 2 + (q.den : ℤ) ^ 2 := fun hd ↦ by
      have hu : q.num % 3 = 1 ∨ q.num % 3 = 2 := by
        have : q.num % 3 ≠ 0 := fun h0 ↦ hnum (Int.dvd_of_emod_eq_zero h0); omega
      have hv : (q.den : ℤ) % 3 = 1 ∨ (q.den : ℤ) % 3 = 2 := by
        have h3 : ¬ (3 : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hden
        have : (q.den : ℤ) % 3 ≠ 0 := fun h0 ↦ h3 (Int.dvd_of_emod_eq_zero h0); omega
      have hmod : ((q.num % 3) ^ 2 + ((q.den : ℤ) % 3) ^ 2) % 3 = 0 := by
        simpa [Int.add_emod, Int.mul_emod, pow_two] using Int.emod_eq_zero_of_dvd hd
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at hmod <;> omega
    have hfrac : q ^ 2 + 1 = ((q.num ^ 2 + (q.den : ℤ) ^ 2 : ℤ) : ℚ) / ((q.den : ℚ) ^ 2) := by
      have : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      nth_rw 1 [(Rat.num_div_den q).symm]; field_simp; push_cast; ring
    rw [hfrac, padicNorm.div, (padicNorm.int_eq_one_iff _).mpr hnot_dvd,
      sq (q.den : ℚ), padicNorm.mul, (padicNorm.nat_eq_one_iff q.den).mpr hden]; norm_num
  rcases padicNorm_gaussNorm_cases hc z with h | h <;> simpa using h

/-- The unique `3`-adic non-archimedean absolute value on `ℚ(i)` extending `padicNorm 3` on `ℚ`
(corresponding to the inert prime ideal `(3) ⊂ ℤ[i]`). -/
noncomputable def gaussThreeAbv : AbsoluteValue GaussK ℝ where
  toFun x := max (padicNorm 3 (gaussKToQ x).re : ℝ) (padicNorm 3 (gaussKToQ x).im : ℝ)
  map_mul' x y := by
    have hsq : ∀ z : GaussQ, (max (padicNorm 3 z.re : ℝ) (padicNorm 3 z.im : ℝ)) ^ 2 =
        (padicNorm 3 (QuadraticAlgebra.norm z) : ℝ) := fun z ↦ by
      simpa using (congr_arg (Rat.cast (K := ℝ)) (padicNorm_three_gaussNorm z)).symm
    have hnn : ∀ z : GaussQ, 0 ≤ max (padicNorm 3 z.re : ℝ) (padicNorm 3 z.im : ℝ) :=
      fun z ↦ le_max_of_le_left (by exact_mod_cast padicNorm.nonneg z.re)
    refine (sq_eq_sq₀ (hnn _) (mul_nonneg (hnn _) (hnn _))).mp ?_
    rw [mul_pow, hsq _, hsq _, hsq _, map_mul, map_mul, padicNorm.mul, Rat.cast_mul]
  nonneg' x := le_max_of_le_left (by exact_mod_cast padicNorm.nonneg (gaussKToQ x).re)
  eq_zero' x := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    refine ⟨fun h ↦ gaussKToQ_injective ?_, fun h ↦ by simp [h, padicNorm.zero]⟩
    have h1 : (gaussKToQ x).re = 0 := padicNorm.zero_of_padicNorm_eq_zero (by
      exact_mod_cast le_antisymm (le_trans (le_max_left _ _) h.le)
        (by exact_mod_cast padicNorm.nonneg (gaussKToQ x).re))
    have h2 : (gaussKToQ x).im = 0 := padicNorm.zero_of_padicNorm_eq_zero (by
      exact_mod_cast le_antisymm (le_trans (le_max_right _ _) h.le)
        (by exact_mod_cast padicNorm.nonneg (gaussKToQ x).im))
    rw [map_zero]; ext <;> simp [h1, h2]
  add_le' x y := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hre : (padicNorm 3 ((gaussKToQ x).re + (gaussKToQ y).re) : ℝ) ≤
        max (padicNorm 3 (gaussKToQ x).re : ℝ) (padicNorm 3 (gaussKToQ y).re : ℝ) := by
      exact_mod_cast padicNorm.nonarchimedean (p := 3) (q := (gaussKToQ x).re)
        (r := (gaussKToQ y).re)
    have him : (padicNorm 3 ((gaussKToQ x).im + (gaussKToQ y).im) : ℝ) ≤
        max (padicNorm 3 (gaussKToQ x).im : ℝ) (padicNorm 3 (gaussKToQ y).im : ℝ) := by
      exact_mod_cast padicNorm.nonarchimedean (p := 3) (q := (gaussKToQ x).im)
        (r := (gaussKToQ y).im)
    have hna : max (padicNorm 3 (gaussKToQ (x + y)).re : ℝ)
          (padicNorm 3 (gaussKToQ (x + y)).im : ℝ) ≤
        max (max (padicNorm 3 (gaussKToQ x).re : ℝ) (padicNorm 3 (gaussKToQ x).im : ℝ))
          (max (padicNorm 3 (gaussKToQ y).re : ℝ) (padicNorm 3 (gaussKToQ y).im : ℝ)) := by
      simp only [map_add, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
      exact max_le (hre.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
        (him.trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
    exact hna.trans (max_le
      (le_add_of_nonneg_right (le_max_of_le_left
        (by exact_mod_cast padicNorm.nonneg (gaussKToQ y).re)))
      (le_add_of_nonneg_left (le_max_of_le_left
        (by exact_mod_cast padicNorm.nonneg (gaussKToQ x).re))))

private lemma gaussThreeAbv_def (x : GaussK) :
    gaussThreeAbv x = max (padicNorm 3 (gaussKToQ x).re : ℝ) (padicNorm 3 (gaussKToQ x).im : ℝ) :=
  rfl

/-- Both branches of `nonScalarCPHydra` contract `gaussThreeAbv` by at least a factor `1/3`. -/
theorem nonScalarCPHydra_branch_threeAbv_le (j : GaussianInt ⧸ gaussLambda) (z : GaussK) :
    gaussThreeAbv ((nonScalarCPHydra.branch j).linear z) ≤ (1 / 3 : ℝ) * gaussThreeAbv z := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : padicNorm 3 (2 : ℚ) = 1 := by
    simpa using (padicNorm.nat_eq_one_iff (p := 3) 2).mpr (by decide)
  have h3 : padicNorm 3 (3 : ℚ) = 1 / 3 := by
    simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 3)
  have h6 : padicNorm 3 (6 : ℚ) = 1 / 3 := by
    rw [show (6 : ℚ) = 2 * 3 by norm_num, padicNorm.mul, h2, h3, one_mul]
  have h9 : padicNorm 3 (9 : ℚ) = 1 / 9 := by
    rw [show (9 : ℚ) = 3 * 3 by norm_num, padicNorm.mul, h3]; norm_num
  set a := (gaussKToQ z).re; set b := (gaussKToQ z).im
  have ha : (padicNorm 3 a : ℝ) ≤ gaussThreeAbv z := le_max_left _ _
  have hb : (padicNorm 3 b : ℝ) ≤ gaussThreeAbv z := le_max_right _ _
  have hnn : (0 : ℝ) ≤ gaussThreeAbv z := gaussThreeAbv.nonneg z
  rcases gaussQuot_eq_zero_or_one j with rfl | rfl
  · rw [nonScalarCPHydra_branch_zero, gaussThreeAbv_def, gaussKToQ_r0K]
    change max (padicNorm 3 (3 * (a + b) / 2) : ℝ) (padicNorm 3 (3 * (a - b) / 2) : ℝ) ≤ _
    have hadd : (padicNorm 3 (a + b) : ℝ) ≤ gaussThreeAbv z := by
      rw [gaussThreeAbv_def]; exact_mod_cast padicNorm.nonarchimedean (p := 3) (q := a) (r := b)
    have hsub : (padicNorm 3 (a - b) : ℝ) ≤ gaussThreeAbv z := by
      have h := padicNorm.nonarchimedean (p := 3) (q := a) (r := -b)
      rw [padicNorm.neg] at h; rw [gaussThreeAbv_def]
      exact_mod_cast (by simpa [sub_eq_add_neg] using h :
        padicNorm 3 (a - b) ≤ max (padicNorm 3 a) (padicNorm 3 b))
    refine max_le ?_ ?_ <;>
      (rw [padicNorm.div, padicNorm.mul, h3, h2, div_one]; push_cast; linarith)
  · rw [nonScalarCPHydra_branch_one, gaussThreeAbv_def, gaussKToQ_r1K]
    change max (padicNorm 3 (3 * a / 2 + 9 * b / 2) : ℝ) (padicNorm 3 (6 * b) : ℝ) ≤ _
    refine max_le ?_ (by rw [padicNorm.mul, h6]; push_cast; linarith)
    have hna : (padicNorm 3 (3 * a / 2 + 9 * b / 2) : ℝ) ≤
        max (padicNorm 3 (3 * a / 2) : ℝ) (padicNorm 3 (9 * b / 2) : ℝ) := by
      exact_mod_cast padicNorm.nonarchimedean (p := 3) (q := 3 * a / 2) (r := 9 * b / 2)
    refine hna.trans (max_le ?_ ?_)
    · rw [padicNorm.div, padicNorm.mul, h3, h2, div_one]; push_cast; linarith
    · rw [padicNorm.div, padicNorm.mul, h9, h2, div_one]; push_cast; linarith

/-- Hypothesis (i) of Theorem `thm:CP`: every string multiplier `M_H(w)` contracts
`gaussThreeAbv` by `(1 / 3) ^ w.length`. -/
theorem nonScalarCPHydra_multSeq_threeAbv_le (w : List (GaussianInt ⧸ gaussLambda)) (z : GaussK) :
    gaussThreeAbv (nonScalarCPHydra.multSeq w z) ≤ (1 / 3 : ℝ) ^ w.length * gaussThreeAbv z := by
  induction w generalizing z with
  | nil => simp
  | cons j js ih =>
    change gaussThreeAbv ((nonScalarCPHydra.branch j).linear (nonScalarCPHydra.multSeq js z)) ≤ _
    calc gaussThreeAbv ((nonScalarCPHydra.branch j).linear (nonScalarCPHydra.multSeq js z))
        ≤ (1 / 3 : ℝ) * gaussThreeAbv (nonScalarCPHydra.multSeq js z) :=
          nonScalarCPHydra_branch_threeAbv_le j _
      _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ js.length * gaussThreeAbv z) :=
          mul_le_mul_of_nonneg_left (ih z) (by norm_num)
      _ = (1 / 3 : ℝ) ^ (j :: js).length * gaussThreeAbv z := by
          rw [List.length_cons, pow_succ']; ring

/-- For every nonempty string `w`, the `3`-adic operator norm of `M_H(w)` is `< 1`. -/
theorem nonScalarCPHydra_opNorm_threeAbv_lt_one (w : List (GaussianInt ⧸ gaussLambda))
    (hw : w ≠ []) :
    opNorm gaussThreeAbv (nonScalarCPHydra.multSeq w).toLinearMap < 1 := by
  have hle : opNorm gaussThreeAbv (nonScalarCPHydra.multSeq w).toLinearMap ≤
      (1 / 3 : ℝ) ^ w.length := csSup_le ⟨_, 1, one_ne_zero, by simp, rfl⟩ fun _ ⟨z, hz, _, h⟩ ↦
    h ▸ (div_le_iff₀ (gaussThreeAbv.pos hz)).mpr (nonScalarCPHydra_multSeq_threeAbv_le w z)
  exact lt_of_le_of_lt hle (pow_lt_one₀ (by norm_num) (by norm_num)
    (Nat.ne_of_gt (List.length_pos_of_ne_nil hw)))

end InertThreeAbv

/-! ### The `(1 + i)`-Adic Absolute Value and Hypothesis (ii) -/

section OneAddIAbv

private lemma padicNorm_two_gaussNorm_bounds (z : GaussQ) :
    (1 / 2 : ℚ) * (max (padicNorm 2 z.re) (padicNorm 2 z.im)) ^ 2 ≤
        padicNorm 2 (QuadraticAlgebra.norm z) ∧
      padicNorm 2 (QuadraticAlgebra.norm z) ≤
        (max (padicNorm 2 z.re) (padicNorm 2 z.im)) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hc : ∀ q : ℚ, padicNorm 2 q = 1 → padicNorm 2 (q ^ 2 + 1) = 1 / 2 := fun q hq ↦ by
    obtain ⟨hden, hnum⟩ := padicNorm_eq_one_not_dvd hq
    have hu : q.num % 2 = 1 := by
      have : q.num % 2 ≠ 0 := fun h0 ↦ hnum (Int.dvd_of_emod_eq_zero h0); omega
    have hv : (q.den : ℤ) % 2 = 1 := by
      have h2 : ¬ (2 : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hden
      have : (q.den : ℤ) % 2 ≠ 0 := fun h0 ↦ h2 (Int.dvd_of_emod_eq_zero h0); omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.num = 2 * k + 1 := ⟨q.num / 2, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (q.den : ℤ) = 2 * m + 1 := ⟨(q.den : ℤ) / 2, by omega⟩
    let s : ℤ := 2 * k ^ 2 + 2 * k + 2 * m ^ 2 + 2 * m + 1
    have hs_odd : ¬ (2 : ℤ) ∣ s := fun ⟨t, ht⟩ ↦ by dsimp [s] at ht; omega
    have hsum : (q.num : ℚ) ^ 2 + (q.den : ℚ) ^ 2 = 2 * (s : ℚ) := by
      exact_mod_cast (show q.num ^ 2 + (q.den : ℤ) ^ 2 = 2 * s by rw [hk, hm]; dsimp [s]; ring)
    have hfrac : q ^ 2 + 1 = (2 : ℚ) * (s : ℚ) / ((q.den : ℚ) ^ 2) := by
      have : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      nth_rw 1 [(Rat.num_div_den q).symm]; field_simp; linarith
    have h2 : padicNorm 2 (2 : ℚ) = 1 / 2 := by
      simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 2)
    rw [hfrac, padicNorm.div, padicNorm.mul, h2, (padicNorm.int_eq_one_iff s).mpr hs_odd,
      sq (q.den : ℚ), padicNorm.mul, (padicNorm.nat_eq_one_iff q.den).mpr hden]; norm_num
  have hnn : 0 ≤ (max (padicNorm 2 z.re) (padicNorm 2 z.im)) ^ 2 := sq_nonneg _
  rcases padicNorm_gaussNorm_cases hc z with h | h <;> rw [h] <;> constructor <;> linarith

private lemma padicNorm_two_gaussNorm_add_le (x y : GaussQ) :
    padicNorm 2 (QuadraticAlgebra.norm (x + y)) ≤
      max (padicNorm 2 (QuadraticAlgebra.norm x)) (padicNorm 2 (QuadraticAlgebra.norm y)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one_rat⟩
  wlog hle : padicNorm 2 (QuadraticAlgebra.norm y) ≤ padicNorm 2 (QuadraticAlgebra.norm x)
    generalizing x y
  · rw [add_comm, max_comm]; exact this y x (le_of_not_ge hle)
  rw [max_eq_left hle]
  by_cases hx : x = 0
  · subst hx; simpa using hle
  · have hnx : QuadraticAlgebra.norm x ≠ 0 := fun h0 ↦ hx ((gaussQ_norm_eq_zero_iff x).mp h0)
    have hnx_pos : 0 < padicNorm 2 (QuadraticAlgebra.norm x) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hnx))
    let t : GaussQ := y * x⁻¹
    have hxy : x + y = x * (1 + t) := by
      dsimp only [t]
      rw [mul_add, mul_one, mul_comm y x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    have ht_le : padicNorm 2 (QuadraticAlgebra.norm t) ≤ 1 := by
      have hmul : QuadraticAlgebra.norm t * QuadraticAlgebra.norm x = QuadraticAlgebra.norm y := by
        rw [← map_mul]; dsimp only [t]; rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
      have hp := congr_arg (padicNorm 2) hmul; rw [padicNorm.mul] at hp
      exact le_of_mul_le_mul_right (by linarith) hnx_pos
    have hre_le : padicNorm 2 t.re ≤ 2 := by
      have hb := (padicNorm_two_gaussNorm_bounds t).1
      have hsq : (padicNorm 2 t.re) ^ 2 ≤ (max (padicNorm 2 t.re) (padicNorm 2 t.im)) ^ 2 :=
        pow_le_pow_left₀ (padicNorm.nonneg _) (le_max_left _ _) 2
      nlinarith [padicNorm.nonneg (p := 2) t.re]
    have h2 : padicNorm 2 (2 : ℚ) = 1 / 2 := by
      simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 2)
    have h1t : QuadraticAlgebra.norm (1 + t) = (1 + 2 * t.re) + QuadraticAlgebra.norm t := by
      rw [gaussQ_norm_apply, gaussQ_norm_apply]
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, zero_add]; ring
    have hnorm1t : padicNorm 2 (QuadraticAlgebra.norm (1 + t)) ≤ 1 := by
      rw [h1t]
      refine (padicNorm.nonarchimedean (p := 2) (q := 1 + 2 * t.re)
        (r := QuadraticAlgebra.norm t)).trans (max_le ?_ ht_le)
      refine (padicNorm.nonarchimedean (p := 2) (q := 1) (r := 2 * t.re)).trans
        (max_le (by simp) ?_)
      rw [padicNorm.mul, h2]; linarith
    rw [hxy, map_mul, padicNorm.mul]; exact mul_le_of_le_one_right hnx_pos.le hnorm1t

/-- The `(1 + i)`-adic non-archimedean absolute value on `ℚ(i)`, given by
`|z|_{(1 + i)} = √(|N(z)|₂)`. -/
noncomputable def gaussOneAddIAbv : AbsoluteValue GaussK ℝ where
  toFun x := Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ x)) : ℝ)
  map_mul' x y := by
    simp only [map_mul, padicNorm.mul, Rat.cast_mul]
    exact Real.sqrt_mul (by exact_mod_cast padicNorm.nonneg _) _
  nonneg' _ := Real.sqrt_nonneg _
  eq_zero' x := by
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    rw [Real.sqrt_eq_zero (by exact_mod_cast padicNorm.nonneg _), Rat.cast_eq_zero]
    refine ⟨fun h ↦ gaussKToQ_injective ?_, fun h ↦ by simp [h, padicNorm.zero]⟩
    rw [map_zero]; exact (gaussQ_norm_eq_zero_iff _).mp (padicNorm.zero_of_padicNorm_eq_zero h)
  add_le' x y := by
    have hna : Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ (x + y))) : ℝ) ≤
        max (Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ x)) : ℝ))
          (Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ y)) : ℝ)) := by
      rw [map_add]
      rcases le_max_iff.mp (padicNorm_two_gaussNorm_add_le (gaussKToQ x) (gaussKToQ y)) with h | h
      · exact le_max_of_le_left (Real.sqrt_le_sqrt (by exact_mod_cast h))
      · exact le_max_of_le_right (Real.sqrt_le_sqrt (by exact_mod_cast h))
    exact hna.trans (max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)))

/-- `gaussOneAddIAbv` is ultrametric (non-archimedean). -/
theorem gaussOneAddIAbv_ultrametric (x y : GaussK) :
    gaussOneAddIAbv (x + y) ≤ max (gaussOneAddIAbv x) (gaussOneAddIAbv y) := by
  change Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ (x + y))) : ℝ) ≤
    max (Real.sqrt _) (Real.sqrt _)
  rw [map_add]
  rcases le_max_iff.mp (padicNorm_two_gaussNorm_add_le (gaussKToQ x) (gaussKToQ y)) with h | h
  · exact le_max_of_le_left (Real.sqrt_le_sqrt (by exact_mod_cast h))
  · exact le_max_of_le_right (Real.sqrt_le_sqrt (by exact_mod_cast h))

/-- The ideal generator `1 + i` satisfies `|1 + i|_{(1 + i)} = √(1/2) < 1` (`v(Λ) ≥ 1`). -/
theorem gaussOneAddIAbv_one_add_i_lt_one :
    gaussOneAddIAbv (algebraMap GaussianInt GaussK ⟨1, 1⟩) < 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : padicNorm 2 (2 : ℚ) = 1 / 2 := by
    simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 2)
  change Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ _)) : ℝ) < 1
  rw [gaussKToQ_algebraMap, gaussQ_norm_apply,
    show ((1 : ℤ) : ℚ) ^ 2 + ((1 : ℤ) : ℚ) ^ 2 = 2 by norm_num, h2, Real.sqrt_lt' zero_lt_one]
  norm_num

/-- Every element of `Λ = (1 + i)` has `gaussOneAddIAbv` strictly less than `1`. -/
theorem gaussOneAddIAbv_mem_lambda_lt_one {z : GaussianInt} (hz : z ∈ gaussLambda) :
    gaussOneAddIAbv (algebraMap GaussianInt GaussK z) < 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rcases Ideal.mem_span_singleton.mp hz with ⟨c, rfl⟩
  rw [map_mul, map_mul]
  have hc : gaussOneAddIAbv (algebraMap GaussianInt GaussK c) ≤ 1 := by
    change Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ _)) : ℝ) ≤ 1
    rw [gaussKToQ_algebraMap, gaussQ_norm_apply]
    dsimp only
    have hint : padicNorm 2 (((c.re ^ 2 + c.im ^ 2 : ℤ) : ℚ)) ≤ 1 := padicNorm.of_int _
    have hq : (padicNorm 2 ((c.re : ℚ) ^ 2 + (c.im : ℚ) ^ 2) : ℝ) ≤ 1 := by
      exact_mod_cast (by simpa only [Int.cast_add, Int.cast_pow] using hint :
        padicNorm 2 ((c.re : ℚ) ^ 2 + (c.im : ℚ) ^ 2) ≤ 1)
    exact (Real.sqrt_le_sqrt hq).trans (by simp)
  exact lt_of_le_of_lt (mul_le_of_le_one_right (gaussOneAddIAbv.nonneg _) hc)
    gaussOneAddIAbv_one_add_i_lt_one

/-- Both branch linear maps of `nonScalarCPHydra` are bounded for `gaussOneAddIAbv`. -/
theorem nonScalarCPHydra_branch_oneAddIAbv_bounded (j : GaussianInt ⧸ gaussLambda) :
    IsBoundedLinear gaussOneAddIAbv (nonScalarCPHydra.branch j).linear.toLinearMap := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : padicNorm 2 (2 : ℚ) = 1 / 2 := by
    simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 2)
  have h3 : padicNorm 2 (3 : ℚ) = 1 := by
    simpa using (padicNorm.nat_eq_one_iff (p := 2) 3).mpr (by decide)
  have h6 : padicNorm 2 (6 : ℚ) = 1 / 2 := by
    rw [show (6 : ℚ) = 2 * 3 by norm_num, padicNorm.mul, h2, h3, mul_one]
  have h9 : padicNorm 2 (9 : ℚ) = 1 := by
    rw [show (9 : ℚ) = 3 * 3 by norm_num, padicNorm.mul, h3, mul_one]
  rcases gaussQuot_eq_zero_or_one j with rfl | rfl
  · refine ⟨Real.sqrt 2, Real.sqrt_nonneg _, fun z ↦ ?_⟩
    rw [nonScalarCPHydra_branch_zero]
    change Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ (r0K z))) : ℝ) ≤
      Real.sqrt 2 * Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ z)) : ℝ)
    rw [gaussKToQ_r0K, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have hnorm : QuadraticAlgebra.norm (r0Q (gaussKToQ z)) =
        (9 / 2 : ℚ) * QuadraticAlgebra.norm (gaussKToQ z) := by
      rw [gaussQ_norm_apply, gaussQ_norm_apply]
      simp only [r0Q, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [hnorm, padicNorm.mul, padicNorm.div, h9, h2]; norm_num
  · refine ⟨Real.sqrt 8, Real.sqrt_nonneg _, fun z ↦ ?_⟩
    rw [nonScalarCPHydra_branch_one]
    change Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ (r1K z))) : ℝ) ≤
      Real.sqrt 8 * Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ z)) : ℝ)
    rw [gaussKToQ_r1K, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    set qz := gaussKToQ z; set M := max (padicNorm 2 qz.re) (padicNorm 2 qz.im)
    have h1 : padicNorm 2 (r1Q qz).re ≤ 2 * M := by
      change padicNorm 2 (3 * qz.re / 2 + 9 * qz.im / 2) ≤ 2 * M
      refine (padicNorm.nonarchimedean (p := 2) (q := 3 * qz.re / 2)
        (r := 9 * qz.im / 2)).trans (max_le ?_ ?_)
      · rw [padicNorm.div, padicNorm.mul, h3, h2]
        linarith [le_max_left (padicNorm 2 qz.re) (padicNorm 2 qz.im)]
      · rw [padicNorm.div, padicNorm.mul, h9, h2]
        linarith [le_max_right (padicNorm 2 qz.re) (padicNorm 2 qz.im)]
    have h2' : padicNorm 2 (r1Q qz).im ≤ 2 * M := by
      change padicNorm 2 (6 * qz.im) ≤ 2 * M
      rw [padicNorm.mul, h6]
      linarith [le_max_right (padicNorm 2 qz.re) (padicNorm 2 qz.im),
        padicNorm.nonneg (p := 2) qz.im]
    have hub := (padicNorm_two_gaussNorm_bounds (r1Q qz)).2
    have hlb := (padicNorm_two_gaussNorm_bounds qz).1
    have hsq : (max (padicNorm 2 (r1Q qz).re) (padicNorm 2 (r1Q qz).im)) ^ 2 ≤ (2 * M) ^ 2 :=
      pow_le_pow_left₀ (le_max_of_le_left (padicNorm.nonneg _)) (max_le h1 h2') 2
    exact_mod_cast (show padicNorm 2 (QuadraticAlgebra.norm (r1Q qz)) ≤
        8 * padicNorm 2 (QuadraticAlgebra.norm qz) by linarith)

/-- Both branch linear maps expand `1` under `gaussOneAddIAbv` (`|r₀(1)| = √2`, `|r₁(1)| = 2`). -/
theorem nonScalarCPHydra_branch_oneAddIAbv_one_gt (j : GaussianInt ⧸ gaussLambda) :
    1 < gaussOneAddIAbv ((nonScalarCPHydra.branch j).linear 1) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : padicNorm 2 (2 : ℚ) = 1 / 2 := by
    simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 2)
  have h4 : padicNorm 2 (4 : ℚ) = 1 / 4 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, padicNorm.mul, h2]; norm_num
  have h9 : padicNorm 2 (9 : ℚ) = 1 := by
    have h3 : padicNorm 2 (3 : ℚ) = 1 := by
      simpa using (padicNorm.nat_eq_one_iff (p := 2) 3).mpr (by decide)
    rw [show (9 : ℚ) = 3 * 3 by norm_num, padicNorm.mul, h3, mul_one]
  rcases gaussQuot_eq_zero_or_one j with rfl | rfl
  · rw [nonScalarCPHydra_branch_zero]
    change 1 < Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ (r0K 1))) : ℝ)
    rw [gaussKToQ_r0K, map_one, show QuadraticAlgebra.norm (r0Q 1) = 9 / 2 by
      rw [gaussQ_norm_apply]
      simp [r0Q, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num,
      padicNorm.div, h9, h2, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [nonScalarCPHydra_branch_one]
    change 1 < Real.sqrt (padicNorm 2 (QuadraticAlgebra.norm (gaussKToQ (r1K 1))) : ℝ)
    rw [gaussKToQ_r1K, map_one, show QuadraticAlgebra.norm (r1Q 1) = 9 / 4 by
      rw [gaussQ_norm_apply]
      simp [r1Q, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num,
      padicNorm.div, h9, h4, Real.lt_sqrt (by norm_num)]; norm_num

/-- Hypothesis (ii) of Theorem `thm:CP`: every branch of `nonScalarCPHydra` has
`(1 + i)`-adic operator norm strictly greater than `1`. -/
theorem nonScalarCPHydra_opNorm_oneAddIAbv_gt_one (j : GaussianInt ⧸ gaussLambda) :
    1 < opNorm gaussOneAddIAbv (nonScalarCPHydra.branch j).linear.toLinearMap := by
  have hle := le_csSup (bddAbove_opNorm_set (nonScalarCPHydra_branch_oneAddIAbv_bounded j))
    ⟨1, one_ne_zero, by simp, rfl⟩
  simp only [LinearEquiv.coe_toLinearMap, map_one, div_one] at hle
  exact lt_of_lt_of_le (nonScalarCPHydra_branch_oneAddIAbv_one_gt j) hle

end OneAddIAbv

/-! ### Main Counterexample to Theorem `thm:CP` -/

section Counterexample

private lemma nonScalarCPHydra_compSeq_fixed :
    nonScalarCPHydra.compSeq [1, 0] (algebraMap GaussianInt GaussK ⟨2, 1⟩) =
      algebraMap GaussianInt GaussK ⟨2, 1⟩ := by
  apply gaussKToQ_injective
  simp only [HydraMap.compSeq_cons, HydraMap.compSeq_nil, mul_one, AffMap.mul_apply,
    nonScalarCPHydra_branch_zero, nonScalarCPHydra_branch_one, AffMap.coe_mk, add_zero,
    map_add, gaussKToQ_r1K, gaussKToQ_r0K, gaussKToQ_algebraMap, gaussKToQ_c1K]
  ext <;> simp [r0Q, r1Q] <;> norm_num

private lemma nonScalarCPHydra_eval_step (z : GaussianInt) :
    (z ∈ gaussLambda ∧ 2 * (nonScalarCPHydra.eval z).im = 3 * (z.re - z.im) ∧
        (nonScalarCPHydra.eval z).re - (nonScalarCPHydra.eval z).im = 3 * z.im) ∨
      (z ∉ gaussLambda ∧ (nonScalarCPHydra.eval z).im = 6 * z.im - 8 ∧
        2 * ((nonScalarCPHydra.eval z).re - (nonScalarCPHydra.eval z).im) =
          3 * (z.re - z.im) - 7) := by
  have hev := congr_arg gaussKToQ (nonScalarCPHydra.algebraMap_eval z)
  rw [gaussKToQ_algebraMap] at hev
  rcases gaussQuot_eq_zero_or_one (Ideal.Quotient.mk gaussLambda z) with h0 | h1
  · left; rw [h0, nonScalarCPHydra_branch_zero, AffMap.coe_mk, add_zero, gaussKToQ_r0K,
      gaussKToQ_algebraMap] at hev
    have hre := congr_arg QuadraticAlgebra.re hev; have him := congr_arg QuadraticAlgebra.im hev
    simp only [r0Q, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hre him
    refine ⟨(Ideal.Quotient.eq_zero_iff_mem).mp h0, ?_, ?_⟩
    · exact_mod_cast (show ((2 * (nonScalarCPHydra.eval z).im : ℤ) : ℚ) =
        ((3 * (z.re - z.im) : ℤ) : ℚ) by push_cast; linarith)
    · exact_mod_cast (show (((nonScalarCPHydra.eval z).re - (nonScalarCPHydra.eval z).im : ℤ) : ℚ) =
        ((3 * z.im : ℤ) : ℚ) by push_cast; linarith)
  · right; rw [h1, nonScalarCPHydra_branch_one, AffMap.coe_mk, map_add, gaussKToQ_r1K,
      gaussKToQ_algebraMap, gaussKToQ_c1K] at hev
    have hre := congr_arg QuadraticAlgebra.re hev; have him := congr_arg QuadraticAlgebra.im hev
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, r1Q, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk] at hre him
    refine ⟨fun hm ↦
        gaussQuot_one_ne_zero (h1.symm.trans ((Ideal.Quotient.eq_zero_iff_mem).mpr hm)), ?_, ?_⟩
    · exact_mod_cast (show (((nonScalarCPHydra.eval z).im : ℤ) : ℚ) =
        ((6 * z.im - 8 : ℤ) : ℚ) by push_cast; linarith)
    · exact_mod_cast (show ((2 * ((nonScalarCPHydra.eval z).re -
          (nonScalarCPHydra.eval z).im) : ℤ) : ℚ) =
        ((3 * (z.re - z.im) - 7 : ℤ) : ℚ) by push_cast; linarith)

private lemma nonScalarCPHydra_iterate_z0_le (k : ℕ) (hk : 1 ≤ k) :
    ((nonScalarCPHydra.eval)^[k] ⟨2, 1⟩).im ≤ -2 ∧
      ((nonScalarCPHydra.eval)^[k] ⟨2, 1⟩).re - ((nonScalarCPHydra.eval)^[k] ⟨2, 1⟩).im ≤ -2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [Function.iterate_one]
      rcases nonScalarCPHydra_eval_step ⟨2, 1⟩ with ⟨hmem, _, _⟩ | ⟨_, him, hdiff⟩
      · rcases (mem_gaussLambda_iff_even ⟨2, 1⟩).mp hmem with ⟨t, ht⟩
        change (2 : ℤ) + 1 = t + t at ht; omega
      · change (nonScalarCPHydra.eval ⟨2, 1⟩).im = 6 * 1 - 8 at him
        change 2 * ((nonScalarCPHydra.eval ⟨2, 1⟩).re - (nonScalarCPHydra.eval ⟨2, 1⟩).im) =
          3 * (2 - 1) - 7 at hdiff
        omega
    · obtain ⟨hu, hw⟩ := ih hkpos
      rw [Function.iterate_succ_apply']
      rcases nonScalarCPHydra_eval_step ((nonScalarCPHydra.eval)^[k] ⟨2, 1⟩) with
        ⟨_, him, hdiff⟩ | ⟨_, him, hdiff⟩ <;> omega

private lemma digitList_eq_ofFn {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    digitList hp n z = List.ofFn fun i : Fin n ↦ PAdicBase.digit hp i.val z := rfl

private lemma digitList_periodic_two_mul_add (w : List (Fin 2)) (hw : w ≠ []) (hlen : w.length = 2)
    (k r : ℕ) (hr : r < 2) :
    digitList (by norm_num : 2 ≤ 2) (2 * k + r) (periodicPAdic w hw) =
      (List.replicate k w).flatten ++ w.take r := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, List.replicate_zero, List.flatten_nil, List.nil_append]
    apply List.ext_getElem
    · simp [hlen, Nat.min_eq_left (le_of_lt hr)]
    · intro i hi₁ _
      simp only [digitList_eq_ofFn, List.getElem_ofFn, periodicPAdic_digit, List.get_eq_getElem,
        List.getElem_take]
      congr 1; rw [hlen]
      exact Nat.mod_eq_of_lt (lt_trans (by simpa [digitList_length] using hi₁) hr)
  | succ k ih =>
    rw [show 2 * (k + 1) + r = 2 + (2 * k + r) by ring,
      digitList_add (by norm_num : 2 ≤ 2) 2 (2 * k + r),
      show digitList (by norm_num : 2 ≤ 2) 2 (periodicPAdic w hw) = w by
        simpa [hlen] using periodicPAdic_digitList_length (by norm_num : 2 ≤ 2) w hw,
      show (PAdicBase.shift (by norm_num : 2 ≤ 2))^[2] (periodicPAdic w hw) =
          periodicPAdic w hw by
        simpa [hlen] using periodicPAdic_shift_iterate (by norm_num : 2 ≤ 2) w hw,
      ih, List.replicate_succ, List.flatten_cons, List.append_assoc]

private lemma compSeq_pow_sub_fixed_threeAbv (k : ℕ) (t : GaussK) :
    gaussThreeAbv (((nonScalarCPHydra.compSeq [1, 0]) ^ k) t -
        algebraMap GaussianInt GaussK ⟨2, 1⟩) ≤
      (1 / 9 : ℝ) ^ k * gaussThreeAbv (t - algebraMap GaussianInt GaussK ⟨2, 1⟩) := by
  set z₀ : GaussK := algebraMap GaussianInt GaussK ⟨2, 1⟩
  set f : AffMap ℚ GaussK := nonScalarCPHydra.compSeq [1, 0]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AffMap.mul_apply]
    have hsub : f ((f ^ k) t) - z₀ = f.linear ((f ^ k) t - z₀) := by
      have hfix : f z₀ = z₀ := nonScalarCPHydra_compSeq_fixed
      conv_lhs => rw [← hfix]
      change (f.linear ((f ^ k) t) + f.shift) - (f.linear z₀ + f.shift) = _; rw [map_sub]; ring
    rw [hsub]
    calc gaussThreeAbv (f.linear ((f ^ k) t - z₀))
        ≤ (1 / 3 : ℝ) ^ ([1, 0] : List (GaussianInt ⧸ gaussLambda)).length *
            gaussThreeAbv ((f ^ k) t - z₀) :=
          nonScalarCPHydra_multSeq_threeAbv_le [1, 0] ((f ^ k) t - z₀)
      _ = (1 / 9 : ℝ) * gaussThreeAbv ((f ^ k) t - z₀) := by norm_num
      _ ≤ (1 / 9 : ℝ) * ((1 / 9 : ℝ) ^ k * gaussThreeAbv (t - z₀)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 9 : ℝ) ^ (k + 1) * gaussThreeAbv (t - z₀) := by rw [pow_succ']; ring

/-- Counterexample showing Theorem `thm:CP` (`Hydra_Map_Formalism.tex:1494-1508`,
`arXiv:2601.17030v4`) fails at `z₀ = 2 + i ≠ 0` without `K`-linearity (`IsScalarHydra`), even when
all standing hypotheses (proper, centered, integral, contraction Hypothesis (i) at inert prime `3`,
and expansion Hypothesis (ii) at `v = (1 + i)`) hold. -/
theorem correspondence_part1_nonscalar_counterexample :
    let z₀ : GaussianInt := ⟨2, 1⟩
    let w₀ : List (Fin 2) := [⟨1, by omega⟩, ⟨0, by omega⟩]
    let 𝔷 : PAdicBase 2 := periodicPAdic w₀ (by simp [w₀])
    nonScalarCPHydra.IsProper ∧ nonScalarCPHydra.IsCentered ∧ nonScalarCPHydra.IsIntegral ∧
      ¬ nonScalarCPHydra.IsScalarHydra ∧
      (∀ w : List (GaussianInt ⧸ gaussLambda), w ≠ [] →
        opNorm gaussThreeAbv (nonScalarCPHydra.multSeq w).toLinearMap < 1) ∧
      gaussOneAddIAbv (algebraMap GaussianInt GaussK ⟨1, 1⟩) < 1 ∧
      (∀ j : GaussianInt ⧸ gaussLambda,
        1 < opNorm gaussOneAddIAbv (nonScalarCPHydra.branch j).linear.toLinearMap) ∧
      z₀ ≠ 0 ∧ IsRationalPAdic 2 𝔷 ∧ ¬ IsNatPAdic 𝔷 ∧
      Filter.Tendsto
        (fun n ↦ gaussThreeAbv
          (nonScalarCPHydra.properNumenNat gaussCosetEnum nonScalarCPHydra_isProper
            (PAdicBase.apprPow n 𝔷) - algebraMap GaussianInt GaussK z₀))
        Filter.atTop (nhds 0) ∧
      ¬ ∃ T ≥ 1, (nonScalarCPHydra.eval)^[T] z₀ = z₀ := by
  intro z₀ w₀ 𝔷
  have hw₀_ne : w₀ ≠ [] := by simp [w₀]
  have hlift_w₀ : gaussCosetEnum.liftList w₀ = [1, 0] := by
    simp only [w₀, CosetEnum.liftList_cons, CosetEnum.liftList_nil]
    rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
      gaussCosetEnum_symm_one, gaussCosetEnum_symm_zero]
  have hlift_rep : ∀ k : ℕ, gaussCosetEnum.liftList (List.replicate k w₀).flatten =
      (List.replicate k ([1, 0] : List (GaussianInt ⧸ gaussLambda))).flatten := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      simp [List.replicate_succ, CosetEnum.liftList_append, hlift_w₀, ih]
  have hcomp_rep : ∀ k : ℕ, nonScalarCPHydra.compSeq
        (List.replicate k ([1, 0] : List (GaussianInt ⧸ gaussLambda))).flatten =
      (nonScalarCPHydra.compSeq [1, 0]) ^ k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, HydraMap.compSeq_append, ih, pow_succ']
  have hnumFin : ∀ js : List (Fin 2),
      nonScalarCPHydra.numenFinList gaussCosetEnum js =
        nonScalarCPHydra.numenList (gaussCosetEnum.liftList js) := fun _ ↦ rfl
  let C : ℝ := max (gaussThreeAbv (0 - algebraMap GaussianInt GaussK z₀))
    (gaussThreeAbv (c1K - algebraMap GaussianInt GaussK z₀))
  have hbound : ∀ n : ℕ,
      gaussThreeAbv (nonScalarCPHydra.properNumenNat gaussCosetEnum nonScalarCPHydra_isProper
          (PAdicBase.apprPow n 𝔷) - algebraMap GaussianInt GaussK z₀) ≤
        (1 / 9 : ℝ) ^ (n / 2) * C := fun n ↦ by
    rw [properNumenNat_apprPow_eq_numenFinList gaussCosetEnum nonScalarCPHydra_isProper
      nonScalarCPHydra_isCentered]
    have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
    have hdig : digitList gaussCosetEnum.two_le n 𝔷 =
        (List.replicate (n / 2) w₀).flatten ++ w₀.take (n % 2) := by
      conv_lhs => rw [← hdiv]
      exact digitList_periodic_two_mul_add w₀ hw₀_ne rfl (n / 2) (n % 2)
        (Nat.mod_lt n (by norm_num))
    rw [hdig, hnumFin, CosetEnum.liftList_append, HydraMap.numenList_append, hlift_rep, hcomp_rep]
    refine (compSeq_pow_sub_fixed_threeAbv (n / 2) _).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _))
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hr0 | hr1
    · rw [hr0, List.take_zero, CosetEnum.liftList_nil, HydraMap.numenList_nil]
      exact le_max_left _ _
    · rw [hr1, show nonScalarCPHydra.numenList (gaussCosetEnum.liftList (w₀.take 1)) = c1K by
        change nonScalarCPHydra.numenList (gaussCosetEnum.liftList [1]) = c1K
        simp [CosetEnum.liftList_cons, CosetEnum.liftList_nil, gaussCosetEnum_symm_one,
          nonScalarCPHydra_branch_one]]
      exact le_max_right _ _
  have hdiv_tend : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * 2, fun _ hn ↦ (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr hn⟩
  have htend : Filter.Tendsto
      (fun n ↦ gaussThreeAbv (nonScalarCPHydra.properNumenNat gaussCosetEnum
        nonScalarCPHydra_isProper (PAdicBase.apprPow n 𝔷) - algebraMap GaussianInt GaussK z₀))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ gaussThreeAbv.nonneg _) hbound (by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9)
        (by norm_num : (1 / 9 : ℝ) < 1)).comp hdiv_tend).mul_const C)
  have hnot_per : ¬ ∃ T ≥ 1, (nonScalarCPHydra.eval)^[T] z₀ = z₀ := by
    rintro ⟨T, hT, hper⟩
    have him := (nonScalarCPHydra_iterate_z0_le T hT).1
    rw [hper] at him; change (1 : ℤ) ≤ -2 at him; omega
  refine ⟨nonScalarCPHydra_isProper, nonScalarCPHydra_isCentered, nonScalarCPHydra_isIntegral,
    nonScalarCPHydra_not_isScalar, nonScalarCPHydra_opNorm_threeAbv_lt_one,
    gaussOneAddIAbv_one_add_i_lt_one, nonScalarCPHydra_opNorm_oneAddIAbv_gt_one,
    by decide, periodicPAdic_isRationalPAdic (by norm_num : 2 ≤ 2) w₀ hw₀_ne,
    periodicPAdic_not_isNatPAdic_of_exists_ne_zero (by norm_num : 2 ≤ 2) w₀ hw₀_ne
      ⟨⟨1, by omega⟩, by simp [w₀], by simp⟩,
    htend, hnot_per⟩

end Counterexample

end Papers.arxiv_2601_17030
