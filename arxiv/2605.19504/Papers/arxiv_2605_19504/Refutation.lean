module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Deutsch, Samuele Riccò, "A regularity
   result for $BV^{\mathcal{A}}(Ω)$", arXiv:2605.19504, https://arxiv.org/abs/2605.19504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19504.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Refutations for Polarization and Directional Spectrum Projections

This module proves, under standard Lean axioms only, that two key structural lemmas for elliptic
first-order differential operators satisfying the rank-one property are false as stated:

1. **Counterexample operator `counterexamplePDO`** on `ℝ³` from `ℝ²` to `ℝ⁴`,
   `𝔸(ξ₀, ξ₁, ξ₂)(v₀, v₁) = (ξ₀ v₁, ξ₀ v₀ - ξ₁ v₁, ξ₁ v₀ - ξ₂ v₁, ξ₂ v₀)`,
   which satisfies `ℝ`-ellipticity, `ℂ`-ellipticity, the rank-one property, the algebraic mixing
   condition, and `imageSubspace = ⊤`.
2. **Disproof of polarization** (`refute_lemma_polarization` and
   `refute_lemma_polarization_literal`), together with a non-vacuity witness
   (`counterexamplePDO_standing_hypotheses_nonvacuous`).
3. **Disproof of projection surjectivity on the nondegenerate directional spectrum** on both the
   domain side (`refute_lemma_surjectivity_proj_domain` via `counterexamplePDO`) and the dual
   codomain side (`refute_lemma_surjectivity_proj_dual` via the transposed operator
   `transposeCounterexamplePDO` on `ℝ²` from `ℝ³` to `ℝ⁴`), contrasted with the trivial surjectivity
   of the literal directional spectrum allowing zero vectors
   (`literal_directionalSpectrum_proj_surjective_trivial`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_19504

/-! ### Private Euclidean and Linear-Algebra Helpers -/

private def dualVec {m : ℕ} (c : Fin m → ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
  ∑ i : Fin m, c i • EuclideanSpace.proj i

private lemma dualVec_apply {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    dualVec c x = ∑ i : Fin m, c i * x i := by
  simp [dualVec]

private def euclidVec {m : ℕ} (c : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin m, c i • EuclideanSpace.single i 1

private lemma euclidVec_apply {m : ℕ} (c : Fin m → ℝ) (j : Fin m) :
    euclidVec c j = c j := by
  simp [euclidVec, Pi.single_apply]

private lemma inner_euclidVec {m : ℕ} (c : Fin m → ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    ⟪euclidVec c, η⟫ = ∑ i : Fin m, c i * η i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, euclidVec_apply, mul_comm]

private lemma inner_single_left {m : ℕ} (i : Fin m) (η : EuclideanSpace ℝ (Fin m)) :
    ⟪EuclideanSpace.single i (1 : ℝ), η⟫ = η i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma euclid_decomp {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    x = ∑ i : Fin m, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma single_ne_zero {m : ℕ} (i : Fin m) :
    EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
  intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x i) h; simp at this

private lemma proj_ne_zero {m : ℕ} (i : Fin m) :
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) ≠ 0 := by
  intro h
  have := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) =>
    f (EuclideanSpace.single i 1)) h
  simp at this

private lemma norm_single_one {m : ℕ} (i : Fin m) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isRealElliptic_of_isComplexElliptic
    {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : FirstOrderPDO E V W} (hC : A.IsComplexElliptic) : A.IsRealElliptic := by
  rw [FirstOrderPDO.isRealElliptic_iff]
  intro ξ hξ v hv
  have hC' := (FirstOrderPDO.isComplexElliptic_iff A).mp hC ⟨ξ, 0⟩
    (fun h => hξ (congrArg TauCeti.Complexification.re h)) ⟨v, 0⟩
  have hzero : A.complexSymbol ⟨ξ, 0⟩ ⟨v, 0⟩ = 0 := by
    apply TauCeti.Complexification.ext <;> simp [hv]
  exact congrArg TauCeti.Complexification.re (hC' hzero)

private lemma dual_eq_zero_of_mem_mixing_of_rankOne
    {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : FirstOrderPDO E V W)
    {w : W}
    (hw : w ∈ ⨅ (π : Submodule ℝ E) (_ : Module.finrank ℝ π = Module.finrank ℝ E - 1),
      Submodule.span ℝ {z : W | ∃ η ∈ π, ∃ v : V, A.symbol η v = z})
    {w' : StrongDual ℝ W} {ξ : E} {v' : StrongDual ℝ V}
    (hξ : ξ ≠ 0)
    (hrk : ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v) :
    w' w = 0 := by
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ ξ).toLinearMap
  have hrange : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / ⟪ξ, ξ⟫) • ξ, ?_⟩
    simp only [f, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_smul_right]
    exact div_mul_cancel₀ r (inner_self_ne_zero.mpr hξ)
  have hfin_ker : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ E - 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self] at hrank
    omega
  have hw_π : w ∈ Submodule.span ℝ {z : W | ∃ η ∈ LinearMap.ker f, ∃ v : V, A.symbol η v = z} := by
    rw [Submodule.mem_iInf] at hw
    have hw' := hw (LinearMap.ker f)
    rw [Submodule.mem_iInf] at hw'
    exact hw' hfin_ker
  have hle : Submodule.span ℝ {z : W | ∃ η ∈ LinearMap.ker f, ∃ v : V, A.symbol η v = z} ≤
      LinearMap.ker w'.toLinearMap := by
    rw [Submodule.span_le]
    rintro z ⟨η, hη, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hrk η v]
    have hη0 : ⟪ξ, η⟫ = 0 := by simpa [f] using hη
    rw [hη0, zero_mul]
  exact hle hw_π

private def w1Dual : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := dualVec ![1, 0, 0, 0]
private def w2Dual : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := dualVec ![0, 0, 0, 1]
private def w3Dual : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := dualVec ![1, 1, -1, 1]
private def w4Dual : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := dualVec ![-1, 1, 1, 1]

private lemma w1Dual_apply (w : EuclideanSpace ℝ (Fin 4)) : w1Dual w = w 0 := by
  simp [w1Dual, dualVec_apply, Fin.sum_univ_four]

private lemma w2Dual_apply (w : EuclideanSpace ℝ (Fin 4)) : w2Dual w = w 3 := by
  simp [w2Dual, dualVec_apply, Fin.sum_univ_four]

private lemma w3Dual_apply (w : EuclideanSpace ℝ (Fin 4)) :
    w3Dual w = w 0 + w 1 - w 2 + w 3 := by
  simp [w3Dual, dualVec_apply, Fin.sum_univ_four]; ring

private lemma w4Dual_apply (w : EuclideanSpace ℝ (Fin 4)) :
    w4Dual w = -w 0 + w 1 + w 2 + w 3 := by
  simp [w4Dual, dualVec_apply, Fin.sum_univ_four]

private lemma proj_mem_span_w1234
    {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : FirstOrderPDO E V (EuclideanSpace ℝ (Fin 4)))
    (h1 : w1Dual ∈ A.rankOneVectors) (h2 : w2Dual ∈ A.rankOneVectors)
    (h3 : w3Dual ∈ A.rankOneVectors) (h4 : w4Dual ∈ A.rankOneVectors)
    (htop : A.imageSubspace = ⊤) :
    A.IsRankOne := by
  rw [FirstOrderPDO.isRankOne_def, Submodule.eq_top_iff']
  set S := Submodule.span ℝ (A.restrictToImageDual '' A.rankOneVectors)
  have hr1 : A.restrictToImageDual w1Dual ∈ S := Submodule.subset_span ⟨w1Dual, h1, rfl⟩
  have hr2 : A.restrictToImageDual w2Dual ∈ S := Submodule.subset_span ⟨w2Dual, h2, rfl⟩
  have hr3 : A.restrictToImageDual w3Dual ∈ S := Submodule.subset_span ⟨w3Dual, h3, rfl⟩
  have hr4 : A.restrictToImageDual w4Dual ∈ S := Submodule.subset_span ⟨w4Dual, h4, rfl⟩
  have hp0 : A.restrictToImageDual (EuclideanSpace.proj 0) = A.restrictToImageDual w1Dual := by
    ext x; simp [w1Dual_apply]
  have hp3 : A.restrictToImageDual (EuclideanSpace.proj 3) = A.restrictToImageDual w2Dual := by
    ext x; simp [w2Dual_apply]
  have hp1 : A.restrictToImageDual (EuclideanSpace.proj 1) =
      (1 / 2 : ℝ) • (A.restrictToImageDual w3Dual + A.restrictToImageDual w4Dual) -
        A.restrictToImageDual w2Dual := by
    ext x; simp [w2Dual_apply, w3Dual_apply, w4Dual_apply]; ring
  have hp2 : A.restrictToImageDual (EuclideanSpace.proj 2) =
      (1 / 2 : ℝ) • (A.restrictToImageDual w4Dual - A.restrictToImageDual w3Dual) +
        A.restrictToImageDual w1Dual := by
    ext x; simp [w1Dual_apply, w3Dual_apply, w4Dual_apply]; ring
  have hproj : ∀ j : Fin 4, A.restrictToImageDual (EuclideanSpace.proj j) ∈ S := by
    intro j
    match j with
    | 0 => rw [hp0]; exact hr1
    | 1 => rw [hp1]; exact S.sub_mem (S.smul_mem _ (S.add_mem hr3 hr4)) hr2
    | 2 => rw [hp2]; exact S.add_mem (S.smul_mem _ (S.sub_mem hr4 hr3)) hr1
    | 3 => rw [hp3]; exact hr2
  intro φ
  have hbasis_mem : ∀ j : Fin 4, EuclideanSpace.single j (1 : ℝ) ∈ A.imageSubspace := by
    intro j; rw [htop]; trivial
  have hφ : φ = ∑ j : Fin 4,
      φ ⟨EuclideanSpace.single j (1 : ℝ), hbasis_mem j⟩ •
        A.restrictToImageDual (EuclideanSpace.proj j) := by
    ext x
    have hx : x = ∑ j : Fin 4,
        x.1 j • (⟨EuclideanSpace.single j (1 : ℝ), hbasis_mem j⟩ : A.imageSubspace) := by
      apply Subtype.ext; simpa using euclid_decomp x.1
    conv_lhs => rw [hx]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    simp [mul_comm]
  rw [hφ]
  exact S.sum_mem fun j _ => S.smul_mem _ (hproj j)

private lemma eq_zero_of_w1234_eq_zero {w : EuclideanSpace ℝ (Fin 4)}
    (h1 : w1Dual w = 0) (h2 : w2Dual w = 0)
    (h3 : w3Dual w = 0) (h4 : w4Dual w = 0) : w = 0 := by
  rw [w1Dual_apply] at h1; rw [w2Dual_apply] at h2
  rw [w3Dual_apply] at h3; rw [w4Dual_apply] at h4
  ext j; fin_cases j <;> simp <;> linarith

/-! ### Counterexample Operator 1 (`ℝ³ × ℝ² → ℝ⁴`) -/

private def counterexampleCoeffs :
    Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4))
  | 0 =>
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1) +
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1)
  | 1 =>
      (-EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 2 1)
  | 2 =>
      (-EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1) +
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 3 1)

/-- First-order homogeneous constant-coefficient operator on `ℝ³` from `ℝ²` to `ℝ⁴` with principal
symbol `𝔸(ξ₀, ξ₁, ξ₂)(v₀, v₁) = (ξ₀ v₁, ξ₀ v₀ - ξ₁ v₁, ξ₁ v₀ - ξ₂ v₁, ξ₂ v₀)`. -/
def counterexamplePDO :
    FirstOrderPDO (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 4)) :=
  FirstOrderPDO.ofCoeffs counterexampleCoeffs

/-- Explicit coordinatewise evaluation formula for `counterexamplePDO.symbol`. -/
theorem counterexamplePDO_symbol_apply (ξ : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 2)) :
    counterexamplePDO.symbol ξ v 0 = ξ 0 * v 1 ∧
    counterexamplePDO.symbol ξ v 1 = ξ 0 * v 0 - ξ 1 * v 1 ∧
    counterexamplePDO.symbol ξ v 2 = ξ 1 * v 0 - ξ 2 * v 1 ∧
    counterexamplePDO.symbol ξ v 3 = ξ 2 * v 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [counterexamplePDO, Fin.sum_univ_three, counterexampleCoeffs] <;> ring

private lemma ce_sym_e0_e1 : counterexamplePDO.symbol (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
  have hs := counterexamplePDO_symbol_apply (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  ext k; fin_cases k <;> simp [hs]

private lemma ce_sym_e0_e0 : counterexamplePDO.symbol (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  have hs := counterexamplePDO_symbol_apply (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  ext k; fin_cases k <;> simp [hs]

private lemma ce_sym_e1_e0 : counterexamplePDO.symbol (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 0 1) = EuclideanSpace.single 2 1 := by
  have hs := counterexamplePDO_symbol_apply (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  ext k; fin_cases k <;> simp [hs]

private lemma ce_sym_e2_e0 : counterexamplePDO.symbol (EuclideanSpace.single 2 1)
    (EuclideanSpace.single 0 1) = EuclideanSpace.single 3 1 := by
  have hs := counterexamplePDO_symbol_apply (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1)
  ext k; fin_cases k <;> simp [hs]

private lemma ce_sym_e1_e1 : counterexamplePDO.symbol (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 1 1) = -EuclideanSpace.single 1 1 := by
  have hs := counterexamplePDO_symbol_apply (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  ext k; fin_cases k <;> simp [hs]

private lemma ce_sym_e2_e1 : counterexamplePDO.symbol (EuclideanSpace.single 2 1)
    (EuclideanSpace.single 1 1) = -EuclideanSpace.single 2 1 := by
  have hs := counterexamplePDO_symbol_apply (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)
  ext k; fin_cases k <;> simp [hs]

/-- `counterexamplePDO` is `ℂ`-elliptic. -/
theorem counterexamplePDO_isComplexElliptic : counterexamplePDO.IsComplexElliptic := by
  rw [FirstOrderPDO.isComplexElliptic_iff]
  intro ξ hξ v hv
  let z : Fin 3 → ℂ := fun i => ⟨ξ.re i, ξ.im i⟩
  let u : Fin 2 → ℂ := fun j => ⟨v.re j, v.im j⟩
  have hre : ∀ k : Fin 4,
      counterexamplePDO.symbol ξ.re v.re k - counterexamplePDO.symbol ξ.im v.im k = 0 := fun k =>
    by simpa [FirstOrderPDO.complexSymbol_apply_re] using
      congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ (Fin 4)) => w.re k) hv
  have him : ∀ k : Fin 4,
      counterexamplePDO.symbol ξ.re v.im k + counterexamplePDO.symbol ξ.im v.re k = 0 := fun k =>
    by simpa [FirstOrderPDO.complexSymbol_apply_im] using
      congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ (Fin 4)) => w.im k) hv
  have hrr := counterexamplePDO_symbol_apply ξ.re v.re
  have hii := counterexamplePDO_symbol_apply ξ.im v.im
  have hri := counterexamplePDO_symbol_apply ξ.re v.im
  have hir := counterexamplePDO_symbol_apply ξ.im v.re
  have heq0 : z 0 * u 1 = 0 := Complex.ext
    (by have h := hre 0; rw [hrr.1, hii.1] at h; simpa [z, u] using h)
    (by have h := him 0; rw [hri.1, hir.1] at h; simpa [z, u] using h)
  have heq1 : z 0 * u 0 - z 1 * u 1 = 0 := Complex.ext
    (by have h := hre 1; rw [hrr.2.1, hii.2.1] at h; simp [z, u]; linarith)
    (by have h := him 1; rw [hri.2.1, hir.2.1] at h; simp [z, u]; linarith)
  have heq2 : z 1 * u 0 - z 2 * u 1 = 0 := Complex.ext
    (by have h := hre 2; rw [hrr.2.2.1, hii.2.2.1] at h; simp [z, u]; linarith)
    (by have h := him 2; rw [hri.2.2.1, hir.2.2.1] at h; simp [z, u]; linarith)
  have heq3 : z 2 * u 0 = 0 := Complex.ext
    (by have h := hre 3; rw [hrr.2.2.2, hii.2.2.2] at h; simpa [z, u] using h)
    (by have h := him 3; rw [hri.2.2.2, hir.2.2.2] at h; simpa [z, u] using h)
  have hz_ne : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 := by
    by_contra h; push Not at h; apply hξ
    apply TauCeti.Complexification.ext
    · ext i; match i with
      | 0 => exact congrArg Complex.re h.1
      | 1 => exact congrArg Complex.re h.2.1
      | 2 => exact congrArg Complex.re h.2.2
    · ext i; match i with
      | 0 => exact congrArg Complex.im h.1
      | 1 => exact congrArg Complex.im h.2.1
      | 2 => exact congrArg Complex.im h.2.2
  have hu1 : u 1 = 0 := by
    by_contra hu1_ne
    have hz0 : z 0 = 0 := (mul_eq_zero.mp heq0).resolve_right hu1_ne
    rw [hz0, zero_mul, zero_sub, neg_eq_zero] at heq1
    have hz1 : z 1 = 0 := (mul_eq_zero.mp heq1).resolve_right hu1_ne
    rw [hz1, zero_mul, zero_sub, neg_eq_zero] at heq2
    have hz2 : z 2 = 0 := (mul_eq_zero.mp heq2).resolve_right hu1_ne
    rcases hz_ne with h | h | h <;> exact h (by assumption)
  have hu0 : u 0 = 0 := by
    by_contra hu0_ne
    rw [hu1, mul_zero, sub_zero] at heq1 heq2
    have hz0 : z 0 = 0 := (mul_eq_zero.mp heq1).resolve_right hu0_ne
    have hz1 : z 1 = 0 := (mul_eq_zero.mp heq2).resolve_right hu0_ne
    have hz2 : z 2 = 0 := (mul_eq_zero.mp heq3).resolve_right hu0_ne
    rcases hz_ne with h | h | h <;> exact h (by assumption)
  apply TauCeti.Complexification.ext
  · ext j; match j with
    | 0 => exact congrArg Complex.re hu0
    | 1 => exact congrArg Complex.re hu1
  · ext j; match j with
    | 0 => exact congrArg Complex.im hu0
    | 1 => exact congrArg Complex.im hu1

/-- `counterexamplePDO` is `ℝ`-elliptic. -/
theorem counterexamplePDO_isRealElliptic : counterexamplePDO.IsRealElliptic :=
  isRealElliptic_of_isComplexElliptic counterexamplePDO_isComplexElliptic

/-- The active target subspace `imageSubspace` of `counterexamplePDO` is all of `ℝ⁴`. -/
theorem counterexamplePDO_imageSubspace_eq_top : counterexamplePDO.imageSubspace = ⊤ := by
  rw [Submodule.eq_top_iff']
  have he : ∀ j : Fin 4, EuclideanSpace.single j (1 : ℝ) ∈ counterexamplePDO.imageSubspace := by
    intro j; match j with
    | 0 => rw [← ce_sym_e0_e1]; exact counterexamplePDO.symbol_mem_imageSubspace _ _
    | 1 => rw [← ce_sym_e0_e0]; exact counterexamplePDO.symbol_mem_imageSubspace _ _
    | 2 => rw [← ce_sym_e1_e0]; exact counterexamplePDO.symbol_mem_imageSubspace _ _
    | 3 => rw [← ce_sym_e2_e0]; exact counterexamplePDO.symbol_mem_imageSubspace _ _
  intro w; rw [euclid_decomp w]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

private lemma counterexamplePDO_w1_rankOne (η : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 2)) :
    w1Dual (counterexamplePDO.symbol η v) =
      ⟪EuclideanSpace.single 0 (1 : ℝ), η⟫ * EuclideanSpace.proj 1 v := by
  rw [w1Dual_apply, (counterexamplePDO_symbol_apply η v).1, inner_single_left]; rfl

private lemma counterexamplePDO_w2_rankOne (η : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 2)) :
    w2Dual (counterexamplePDO.symbol η v) =
      ⟪EuclideanSpace.single 2 (1 : ℝ), η⟫ * EuclideanSpace.proj 0 v := by
  rw [w2Dual_apply, (counterexamplePDO_symbol_apply η v).2.2.2, inner_single_left]; rfl

private lemma counterexamplePDO_w3_rankOne (η : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 2)) :
    w3Dual (counterexamplePDO.symbol η v) =
      ⟪euclidVec ![1, -1, 1], η⟫ * dualVec ![1, 1] v := by
  have hs := counterexamplePDO_symbol_apply η v
  rw [w3Dual_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, inner_euclidVec, dualVec_apply]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]; ring

private lemma counterexamplePDO_w4_rankOne (η : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 2)) :
    w4Dual (counterexamplePDO.symbol η v) =
      ⟪euclidVec ![1, 1, 1], η⟫ * dualVec ![1, -1] v := by
  have hs := counterexamplePDO_symbol_apply η v
  rw [w4Dual_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, inner_euclidVec, dualVec_apply]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]; ring

/-- `counterexamplePDO` satisfies the rank-one property. -/
theorem counterexamplePDO_isRankOne : counterexamplePDO.IsRankOne :=
  proj_mem_span_w1234 counterexamplePDO
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, counterexamplePDO_w1_rankOne⟩)
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, counterexamplePDO_w2_rankOne⟩)
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, counterexamplePDO_w3_rankOne⟩)
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, counterexamplePDO_w4_rankOne⟩)
    counterexamplePDO_imageSubspace_eq_top

/-- `counterexamplePDO` satisfies the algebraic mixing condition. -/
theorem counterexamplePDO_satisfiesMixing : counterexamplePDO.SatisfiesMixing := by
  rw [FirstOrderPDO.satisfiesMixing_def, Submodule.eq_bot_iff]
  intro w hw
  have hξ3 : euclidVec ![1, -1, 1] ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp [euclidVec_apply] at this
  have hξ4 : euclidVec ![1, 1, 1] ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp [euclidVec_apply] at this
  exact eq_zero_of_w1234_eq_zero
    (dual_eq_zero_of_mem_mixing_of_rankOne counterexamplePDO hw (single_ne_zero 0)
      counterexamplePDO_w1_rankOne)
    (dual_eq_zero_of_mem_mixing_of_rankOne counterexamplePDO hw (single_ne_zero 2)
      counterexamplePDO_w2_rankOne)
    (dual_eq_zero_of_mem_mixing_of_rankOne counterexamplePDO hw hξ3 counterexamplePDO_w3_rankOne)
    (dual_eq_zero_of_mem_mixing_of_rankOne counterexamplePDO hw hξ4 counterexamplePDO_w4_rankOne)

/-- Non-vacuity witness: `counterexamplePDO` jointly satisfies all standing hypotheses
(`IsRealElliptic`, `IsComplexElliptic`, `IsRankOne`, `SatisfiesMixing`, and `imageSubspace = ⊤`),
and carries two unit-norm nondegenerate directional-spectrum pairs whose direction components and
dual components are each linearly independent. -/
theorem counterexamplePDO_standing_hypotheses_nonvacuous :
    let p₁ : EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.single 0 1, EuclideanSpace.proj 1)
    let p₂ : EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.single 2 1, EuclideanSpace.proj 0)
    counterexamplePDO.IsRealElliptic ∧
      counterexamplePDO.IsComplexElliptic ∧
      counterexamplePDO.IsRankOne ∧
      counterexamplePDO.SatisfiesMixing ∧
      counterexamplePDO.imageSubspace = ⊤ ∧
      ‖p₁.1‖ = 1 ∧ ‖p₂.1‖ = 1 ∧
      p₁ ∈ counterexamplePDO.nondegenerateDirectionalSpectrum ∧
      p₂ ∈ counterexamplePDO.nondegenerateDirectionalSpectrum ∧
      LinearIndependent ℝ ![p₁.1, p₂.1] ∧
      LinearIndependent ℝ ![p₁.2, p₂.2] := by
  dsimp only
  have hli1 : LinearIndependent ℝ
      ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hc
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hc
    simp [Fin.sum_univ_two] at h0 h2; fin_cases i <;> assumption
  have hli2 : LinearIndependent ℝ
      ![(EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
        (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h1 := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) =>
      f (EuclideanSpace.single 1 1)) hc
    have h0 := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) =>
      f (EuclideanSpace.single 0 1)) hc
    simp [Fin.sum_univ_two] at h0 h1; fin_cases i <;> assumption
  refine ⟨counterexamplePDO_isRealElliptic, counterexamplePDO_isComplexElliptic,
    counterexamplePDO_isRankOne, counterexamplePDO_satisfiesMixing,
    counterexamplePDO_imageSubspace_eq_top, norm_single_one 0, norm_single_one 2,
    (FirstOrderPDO.mem_nondegenerateDirectionalSpectrum_iff _ _ _).mpr
      ⟨(FirstOrderPDO.mem_directionalSpectrum_iff _ _ _).mpr ⟨w1Dual, counterexamplePDO_w1_rankOne⟩,
        single_ne_zero 0, proj_ne_zero 1⟩,
    (FirstOrderPDO.mem_nondegenerateDirectionalSpectrum_iff _ _ _).mpr
      ⟨(FirstOrderPDO.mem_directionalSpectrum_iff _ _ _).mpr ⟨w2Dual, counterexamplePDO_w2_rankOne⟩,
        single_ne_zero 2, proj_ne_zero 0⟩,
    hli1, hli2⟩

/-! ### Disproof of Polarization -/

/-- For `counterexamplePDO`, no scalar `γ : ℝ` places `(e₀ + e₂, e₁* + γ e₀*)` in the directional
spectrum. -/
theorem counterexamplePDO_polarization_fails (γ : ℝ) :
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
      EuclideanSpace.proj (1 : Fin 2) +
        (γ * 1) • EuclideanSpace.proj (0 : Fin 2)) ∉
      counterexamplePDO.directionalSpectrum := by
  rw [FirstOrderPDO.mem_directionalSpectrum_iff]
  rintro ⟨w', hw'⟩
  have hw1 : w' (EuclideanSpace.single 2 1) = 0 := by
    have h := hw' (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    rw [ce_sym_e1_e0, inner_add_left, one_smul, inner_single_left, inner_single_left] at h
    simpa using h
  have hw2 := hw' (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)
  rw [ce_sym_e2_e1, map_neg, hw1, neg_zero, inner_add_left, one_smul, inner_single_left,
    inner_single_left] at hw2
  simp at hw2

/-- Disproof of the polarization lemma for elliptic first-order differential operators satisfying
the rank-one property (even when strengthened with `ℂ`-ellipticity, algebraic mixing, and
nondegenerate directional-spectrum hypotheses). -/
theorem refute_lemma_polarization :
    ¬ (∀ (n N M : ℕ)
        (A : FirstOrderPDO (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))),
        A.IsRealElliptic → A.IsComplexElliptic → A.IsRankOne → A.SatisfiesMixing →
        ∀ (ξ η : EuclideanSpace ℝ (Fin n))
          (e f : StrongDual ℝ (EuclideanSpace ℝ (Fin N))),
          (ξ, e) ∈ A.nondegenerateDirectionalSpectrum →
          (η, f) ∈ A.nondegenerateDirectionalSpectrum →
          ∃ γ : ℝ, γ ≠ 0 ∧ ∀ lam : ℝ,
            (ξ + lam • η, e + (γ * lam) • f) ∈ A.directionalSpectrum) := by
  intro hpol
  have hnv := counterexamplePDO_standing_hypotheses_nonvacuous
  obtain ⟨γ, _, hγ⟩ := hpol 3 2 4 counterexamplePDO
    hnv.1 hnv.2.1 hnv.2.2.1 hnv.2.2.2.1
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
    (EuclideanSpace.proj 1) (EuclideanSpace.proj 0)
    hnv.2.2.2.2.2.2.2.1 hnv.2.2.2.2.2.2.2.2.1
  exact counterexamplePDO_polarization_fails γ (hγ 1)

/-- Disproof of the literal polarization statement where `(ξ, e)` and `(η, f)` range over
`A.directionalSpectrum`. -/
theorem refute_lemma_polarization_literal :
    ¬ (∀ (n N M : ℕ)
        (A : FirstOrderPDO (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))),
        A.IsRealElliptic → A.IsComplexElliptic → A.IsRankOne → A.SatisfiesMixing →
        ∀ (ξ η : EuclideanSpace ℝ (Fin n))
          (e f : StrongDual ℝ (EuclideanSpace ℝ (Fin N))),
          (ξ, e) ∈ A.directionalSpectrum →
          (η, f) ∈ A.directionalSpectrum →
          ∃ γ : ℝ, γ ≠ 0 ∧ ∀ lam : ℝ,
            (ξ + lam • η, e + (γ * lam) • f) ∈ A.directionalSpectrum) := by
  intro hpol
  exact refute_lemma_polarization fun n N M A hR hC hRk hM ξ η e f h1 h2 =>
    hpol n N M A hR hC hRk hM ξ η e f
      ((FirstOrderPDO.mem_nondegenerateDirectionalSpectrum_iff _ _ _).mp h1).1
      ((FirstOrderPDO.mem_nondegenerateDirectionalSpectrum_iff _ _ _).mp h2).1

/-! ### Disproof of Nondegenerate Projection Surjectivity (Domain Side) -/

/-- No nonzero dual vector `v'` pairs with `e₁` in the directional spectrum of `counterexamplePDO`.
-/
theorem counterexamplePDO_fst_nondegenerate_misses_e1
    (v' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (hmem : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ), v') ∈
      counterexamplePDO.directionalSpectrum) :
    v' = 0 := by
  rw [FirstOrderPDO.mem_directionalSpectrum_iff] at hmem
  obtain ⟨w', hw'⟩ := hmem
  have hw1 : w' (EuclideanSpace.single 1 1) = 0 := by
    have h := hw' (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [ce_sym_e0_e0, inner_single_left] at h; simpa using h
  have hv1 : v' (EuclideanSpace.single 1 1) = 0 := by
    have h := hw' (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    rw [ce_sym_e1_e1, map_neg, hw1, neg_zero, inner_single_left] at h; simpa using h.symm
  have hw2 : w' (EuclideanSpace.single 2 1) = 0 := by
    have h := hw' (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)
    rw [ce_sym_e2_e1, map_neg, inner_single_left] at h
    have : -w' (EuclideanSpace.single 2 1) = 0 := by simpa using h
    linarith
  have hv0 : v' (EuclideanSpace.single 0 1) = 0 := by
    have h := hw' (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    rw [ce_sym_e1_e0, hw2, inner_single_left] at h; simpa using h.symm
  ext v; rw [euclid_decomp v]; simp [Fin.sum_univ_two, map_add, map_smul, hv0, hv1]

/-- Disproof of domain-side projection surjectivity for the nondegenerate directional spectrum of
elliptic rank-one operators. -/
theorem refute_lemma_surjectivity_proj_domain :
    ¬ (∀ (n N M : ℕ)
        (A : FirstOrderPDO (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))),
        A.IsRealElliptic → A.IsComplexElliptic → A.IsRankOne → A.SatisfiesMixing →
        Prod.fst '' A.nondegenerateDirectionalSpectrum = {ξ | ξ ≠ 0}) := by
  intro hsurj
  have heq := hsurj 3 2 4 counterexamplePDO
    counterexamplePDO_isRealElliptic counterexamplePDO_isComplexElliptic
    counterexamplePDO_isRankOne counterexamplePDO_satisfiesMixing
  have hmem : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
      Prod.fst '' counterexamplePDO.nondegenerateDirectionalSpectrum := by
    rw [heq]; exact single_ne_zero 1
  rcases hmem with ⟨⟨ξ, v'⟩, hnd, rfl⟩
  rw [FirstOrderPDO.mem_nondegenerateDirectionalSpectrum_iff] at hnd
  exact hnd.2.2 (counterexamplePDO_fst_nondegenerate_misses_e1 v' hnd.1)

/-! ### Counterexample Operator 2 (`ℝ² × ℝ³ → ℝ⁴`) and Dual-Side Disproof -/

private def transposeCounterexampleCoeffs :
    Fin 2 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4))
  | 0 =>
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1) +
      (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 3 1)
  | 1 =>
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
      (-EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1) +
      (-EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 2 1)

/-- Transposed first-order homogeneous constant-coefficient operator on `ℝ²` from `ℝ³` to `ℝ⁴` with
principal symbol `𝔸(ξ₀, ξ₁)(v₀, v₁, v₂) = (ξ₁ v₀, ξ₀ v₀ - ξ₁ v₁, ξ₀ v₁ - ξ₁ v₂, ξ₀ v₂)`. -/
def transposeCounterexamplePDO :
    FirstOrderPDO (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 4)) :=
  FirstOrderPDO.ofCoeffs transposeCounterexampleCoeffs

/-- Explicit coordinatewise evaluation formula for `transposeCounterexamplePDO.symbol`. -/
theorem transposeCounterexamplePDO_symbol_apply (ξ : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 3)) :
    transposeCounterexamplePDO.symbol ξ v 0 = ξ 1 * v 0 ∧
    transposeCounterexamplePDO.symbol ξ v 1 = ξ 0 * v 0 - ξ 1 * v 1 ∧
    transposeCounterexamplePDO.symbol ξ v 2 = ξ 0 * v 1 - ξ 1 * v 2 ∧
    transposeCounterexamplePDO.symbol ξ v 3 = ξ 0 * v 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [transposeCounterexamplePDO, Fin.sum_univ_two, transposeCounterexampleCoeffs] <;> ring

private lemma tce_sym_e1_e0 : transposeCounterexamplePDO.symbol (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  have hs := transposeCounterexamplePDO_symbol_apply (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 0 1)
  ext k; fin_cases k <;> simp [hs]

private lemma tce_sym_e0_e0 : transposeCounterexamplePDO.symbol (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  have hs := transposeCounterexamplePDO_symbol_apply (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)
  ext k; fin_cases k <;> simp [hs]

private lemma tce_sym_e0_e1 : transposeCounterexamplePDO.symbol (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) = EuclideanSpace.single 2 1 := by
  have hs := transposeCounterexamplePDO_symbol_apply (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  ext k; fin_cases k <;> simp [hs]

private lemma tce_sym_e0_e2 : transposeCounterexamplePDO.symbol (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 2 1) = EuclideanSpace.single 3 1 := by
  have hs := transposeCounterexamplePDO_symbol_apply (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 2 1)
  ext k; fin_cases k <;> simp [hs]

private lemma tce_sym_e1_e1 : transposeCounterexamplePDO.symbol (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 1 1) = -EuclideanSpace.single 1 1 := by
  have hs := transposeCounterexamplePDO_symbol_apply (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 1 1)
  ext k; fin_cases k <;> simp [hs]

private lemma tce_sym_e1_e2 : transposeCounterexamplePDO.symbol (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 2 1) = -EuclideanSpace.single 2 1 := by
  have hs := transposeCounterexamplePDO_symbol_apply (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 2 1)
  ext k; fin_cases k <;> simp [hs]

/-- `transposeCounterexamplePDO` is `ℂ`-elliptic. -/
theorem transposeCounterexamplePDO_isComplexElliptic :
    transposeCounterexamplePDO.IsComplexElliptic := by
  rw [FirstOrderPDO.isComplexElliptic_iff]
  intro ξ hξ v hv
  let z : Fin 2 → ℂ := fun i => ⟨ξ.re i, ξ.im i⟩
  let u : Fin 3 → ℂ := fun j => ⟨v.re j, v.im j⟩
  have hre : ∀ k : Fin 4,
      transposeCounterexamplePDO.symbol ξ.re v.re k -
        transposeCounterexamplePDO.symbol ξ.im v.im k = 0 := fun k =>
    by simpa [FirstOrderPDO.complexSymbol_apply_re] using
      congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ (Fin 4)) => w.re k) hv
  have him : ∀ k : Fin 4,
      transposeCounterexamplePDO.symbol ξ.re v.im k +
        transposeCounterexamplePDO.symbol ξ.im v.re k = 0 := fun k =>
    by simpa [FirstOrderPDO.complexSymbol_apply_im] using
      congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ (Fin 4)) => w.im k) hv
  have hrr := transposeCounterexamplePDO_symbol_apply ξ.re v.re
  have hii := transposeCounterexamplePDO_symbol_apply ξ.im v.im
  have hri := transposeCounterexamplePDO_symbol_apply ξ.re v.im
  have hir := transposeCounterexamplePDO_symbol_apply ξ.im v.re
  have heq0 : z 1 * u 0 = 0 := Complex.ext
    (by have h := hre 0; rw [hrr.1, hii.1] at h; simpa [z, u] using h)
    (by have h := him 0; rw [hri.1, hir.1] at h; simpa [z, u] using h)
  have heq1 : z 0 * u 0 - z 1 * u 1 = 0 := Complex.ext
    (by have h := hre 1; rw [hrr.2.1, hii.2.1] at h; simp [z, u]; linarith)
    (by have h := him 1; rw [hri.2.1, hir.2.1] at h; simp [z, u]; linarith)
  have heq2 : z 0 * u 1 - z 1 * u 2 = 0 := Complex.ext
    (by have h := hre 2; rw [hrr.2.2.1, hii.2.2.1] at h; simp [z, u]; linarith)
    (by have h := him 2; rw [hri.2.2.1, hir.2.2.1] at h; simp [z, u]; linarith)
  have heq3 : z 0 * u 2 = 0 := Complex.ext
    (by have h := hre 3; rw [hrr.2.2.2, hii.2.2.2] at h; simpa [z, u] using h)
    (by have h := him 3; rw [hri.2.2.2, hir.2.2.2] at h; simpa [z, u] using h)
  have hz_ne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h; push Not at h; apply hξ
    apply TauCeti.Complexification.ext
    · ext i; match i with
      | 0 => exact congrArg Complex.re h.1
      | 1 => exact congrArg Complex.re h.2
    · ext i; match i with
      | 0 => exact congrArg Complex.im h.1
      | 1 => exact congrArg Complex.im h.2
  have hu : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
    rcases hz_ne with hz0 | hz1
    · have hu2 : u 2 = 0 := (mul_eq_zero.mp heq3).resolve_left hz0
      rw [hu2, mul_zero, sub_zero] at heq2
      have hu1 : u 1 = 0 := (mul_eq_zero.mp heq2).resolve_left hz0
      rw [hu1, mul_zero, sub_zero] at heq1
      exact ⟨(mul_eq_zero.mp heq1).resolve_left hz0, hu1, hu2⟩
    · have hu0 : u 0 = 0 := (mul_eq_zero.mp heq0).resolve_left hz1
      rw [hu0, mul_zero, zero_sub, neg_eq_zero] at heq1
      have hu1 : u 1 = 0 := (mul_eq_zero.mp heq1).resolve_left hz1
      rw [hu1, mul_zero, zero_sub, neg_eq_zero] at heq2
      exact ⟨hu0, hu1, (mul_eq_zero.mp heq2).resolve_left hz1⟩
  apply TauCeti.Complexification.ext
  · ext j; match j with
    | 0 => exact congrArg Complex.re hu.1
    | 1 => exact congrArg Complex.re hu.2.1
    | 2 => exact congrArg Complex.re hu.2.2
  · ext j; match j with
    | 0 => exact congrArg Complex.im hu.1
    | 1 => exact congrArg Complex.im hu.2.1
    | 2 => exact congrArg Complex.im hu.2.2

/-- `transposeCounterexamplePDO` is `ℝ`-elliptic. -/
theorem transposeCounterexamplePDO_isRealElliptic :
    transposeCounterexamplePDO.IsRealElliptic :=
  isRealElliptic_of_isComplexElliptic transposeCounterexamplePDO_isComplexElliptic

/-- The active target subspace `imageSubspace` of `transposeCounterexamplePDO` is all of `ℝ⁴`. -/
theorem transposeCounterexamplePDO_imageSubspace_eq_top :
    transposeCounterexamplePDO.imageSubspace = ⊤ := by
  rw [Submodule.eq_top_iff']
  have he : ∀ j : Fin 4,
      EuclideanSpace.single j (1 : ℝ) ∈ transposeCounterexamplePDO.imageSubspace := by
    intro j; match j with
    | 0 => rw [← tce_sym_e1_e0]; exact transposeCounterexamplePDO.symbol_mem_imageSubspace _ _
    | 1 => rw [← tce_sym_e0_e0]; exact transposeCounterexamplePDO.symbol_mem_imageSubspace _ _
    | 2 => rw [← tce_sym_e0_e1]; exact transposeCounterexamplePDO.symbol_mem_imageSubspace _ _
    | 3 => rw [← tce_sym_e0_e2]; exact transposeCounterexamplePDO.symbol_mem_imageSubspace _ _
  intro w; rw [euclid_decomp w]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

private lemma transposeCounterexamplePDO_w1_rankOne (η : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 3)) :
    w1Dual (transposeCounterexamplePDO.symbol η v) =
      ⟪EuclideanSpace.single 1 (1 : ℝ), η⟫ * EuclideanSpace.proj 0 v := by
  rw [w1Dual_apply, (transposeCounterexamplePDO_symbol_apply η v).1, inner_single_left]; rfl

private lemma transposeCounterexamplePDO_w2_rankOne (η : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 3)) :
    w2Dual (transposeCounterexamplePDO.symbol η v) =
      ⟪EuclideanSpace.single 0 (1 : ℝ), η⟫ * EuclideanSpace.proj 2 v := by
  rw [w2Dual_apply, (transposeCounterexamplePDO_symbol_apply η v).2.2.2, inner_single_left]; rfl

private lemma transposeCounterexamplePDO_w3_rankOne (η : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 3)) :
    w3Dual (transposeCounterexamplePDO.symbol η v) =
      ⟪euclidVec ![1, 1], η⟫ * dualVec ![1, -1, 1] v := by
  have hs := transposeCounterexamplePDO_symbol_apply η v
  rw [w3Dual_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, inner_euclidVec, dualVec_apply]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]; ring

private lemma transposeCounterexamplePDO_w4_rankOne (η : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 3)) :
    w4Dual (transposeCounterexamplePDO.symbol η v) =
      ⟪euclidVec ![1, -1], η⟫ * dualVec ![1, 1, 1] v := by
  have hs := transposeCounterexamplePDO_symbol_apply η v
  rw [w4Dual_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, inner_euclidVec, dualVec_apply]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]; ring

/-- `transposeCounterexamplePDO` satisfies the rank-one property. -/
theorem transposeCounterexamplePDO_isRankOne : transposeCounterexamplePDO.IsRankOne :=
  proj_mem_span_w1234 transposeCounterexamplePDO
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, transposeCounterexamplePDO_w1_rankOne⟩)
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, transposeCounterexamplePDO_w2_rankOne⟩)
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, transposeCounterexamplePDO_w3_rankOne⟩)
    ((FirstOrderPDO.mem_rankOneVectors_iff _ _).mpr ⟨_, _, transposeCounterexamplePDO_w4_rankOne⟩)
    transposeCounterexamplePDO_imageSubspace_eq_top

/-- `transposeCounterexamplePDO` satisfies the algebraic mixing condition. -/
theorem transposeCounterexamplePDO_satisfiesMixing :
    transposeCounterexamplePDO.SatisfiesMixing := by
  rw [FirstOrderPDO.satisfiesMixing_def, Submodule.eq_bot_iff]
  intro w hw
  have hξ3 : euclidVec ![1, 1] ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [euclidVec_apply] at this
  have hξ4 : euclidVec ![1, -1] ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [euclidVec_apply] at this
  exact eq_zero_of_w1234_eq_zero
    (dual_eq_zero_of_mem_mixing_of_rankOne transposeCounterexamplePDO hw (single_ne_zero 1)
      transposeCounterexamplePDO_w1_rankOne)
    (dual_eq_zero_of_mem_mixing_of_rankOne transposeCounterexamplePDO hw (single_ne_zero 0)
      transposeCounterexamplePDO_w2_rankOne)
    (dual_eq_zero_of_mem_mixing_of_rankOne transposeCounterexamplePDO hw hξ3
      transposeCounterexamplePDO_w3_rankOne)
    (dual_eq_zero_of_mem_mixing_of_rankOne transposeCounterexamplePDO hw hξ4
      transposeCounterexamplePDO_w4_rankOne)

/-- No nonzero direction `ξ` pairs with `e₁*` in the directional spectrum of
`transposeCounterexamplePDO`. -/
theorem transposeCounterexamplePDO_snd_nondegenerate_misses_e1
    (ξ : EuclideanSpace ℝ (Fin 2))
    (hmem : (ξ, EuclideanSpace.proj (1 : Fin 3)) ∈
      transposeCounterexamplePDO.directionalSpectrum) :
    ξ = 0 := by
  rw [FirstOrderPDO.mem_directionalSpectrum_iff] at hmem
  obtain ⟨w', hw'⟩ := hmem
  have hw1 : w' (EuclideanSpace.single 1 1) = 0 := by
    have h := hw' (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [tce_sym_e0_e0] at h; simpa using h
  have hξ1 : ξ 1 = 0 := by
    have h := hw' (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    rw [tce_sym_e1_e1, map_neg, hw1, neg_zero, real_inner_comm, inner_single_left] at h
    simpa using h.symm
  have hw2 : w' (EuclideanSpace.single 2 1) = 0 := by
    have h := hw' (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
    rw [tce_sym_e1_e2, map_neg] at h
    have : -w' (EuclideanSpace.single 2 1) = 0 := by simpa using h
    linarith
  have hξ0 : ξ 0 = 0 := by
    have h := hw' (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    rw [tce_sym_e0_e1, hw2, real_inner_comm, inner_single_left] at h
    simpa using h.symm
  ext i; fin_cases i <;> simp [hξ0, hξ1]

/-- Disproof of dual-side projection surjectivity for the nondegenerate directional spectrum of
elliptic rank-one operators. -/
theorem refute_lemma_surjectivity_proj_dual :
    ¬ (∀ (n N M : ℕ)
        (A : FirstOrderPDO (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))),
        A.IsRealElliptic → A.IsComplexElliptic → A.IsRankOne → A.SatisfiesMixing →
        Prod.snd '' A.nondegenerateDirectionalSpectrum = {v' | v' ≠ 0}) := by
  intro hsurj
  have heq := hsurj 2 3 4 transposeCounterexamplePDO
    transposeCounterexamplePDO_isRealElliptic transposeCounterexamplePDO_isComplexElliptic
    transposeCounterexamplePDO_isRankOne transposeCounterexamplePDO_satisfiesMixing
  have hmem : EuclideanSpace.proj (1 : Fin 3) ∈
      Prod.snd '' transposeCounterexamplePDO.nondegenerateDirectionalSpectrum := by
    rw [heq]; exact proj_ne_zero 1
  rcases hmem with ⟨⟨ξ, v'⟩, hnd, rfl⟩
  rw [FirstOrderPDO.mem_nondegenerateDirectionalSpectrum_iff] at hnd
  exact hnd.2.1 (transposeCounterexamplePDO_snd_nondegenerate_misses_e1 ξ hnd.1)

/-! ### Trivial Surjectivity Under the Literal Definition Allowing Zero Vectors -/

/-- Under the literal definition of `directionalSpectrum` allowing zero vectors, both coordinate
projections are trivially surjective onto `Set.univ` for every first-order operator `A`, via the
zero functional `w' = 0`. -/
theorem literal_directionalSpectrum_proj_surjective_trivial
    {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : FirstOrderPDO E V W) :
    Prod.fst '' A.directionalSpectrum = Set.univ ∧
      Prod.snd '' A.directionalSpectrum = Set.univ := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun ξ => ?_, Set.eq_univ_iff_forall.mpr fun v' => ?_⟩
  · refine ⟨(ξ, 0), ?_, rfl⟩
    rw [FirstOrderPDO.mem_directionalSpectrum_iff]
    exact ⟨0, fun _ _ => by simp⟩
  · refine ⟨(0, v'), ?_, rfl⟩
    rw [FirstOrderPDO.mem_directionalSpectrum_iff]
    exact ⟨0, fun _ _ => by simp⟩

end Papers.arxiv_2605_19504
