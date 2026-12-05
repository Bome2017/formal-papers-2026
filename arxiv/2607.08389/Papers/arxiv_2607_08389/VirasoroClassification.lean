module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import PaperLib.Algebra.Virasoro.Basic
public import Papers.arxiv_2607_08389.Constructions
public import Papers.arxiv_2607_08389.WittClassification

import Mathlib.Tactic.LinearCombination

/-!
# Graded $q$-Pre-Lie Algebra Structures on the Virasoro Algebra (Section 3.2)

This module formalizes Section 3.2 ("Compatible $q$-pre-Lie algebra structures on the Virasoro
algebra") of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras" (`arXiv:2607.08389v3`),
using the canonical Virasoro Lie algebra `LieAlgebra.Virasoro ℂ` from
`PaperLib.Algebra.Virasoro.Basic`.

## Main declarations

* `virasoroGradedMul`, `IsGradedVirasoroQPreLie`, `virasoro_eq_V2_of_isCompatibleQPreLie`,
  `exists_virasoroGradedMul_of_isGradedVirasoroQPreLie`:
  graded bilinear products on `LieAlgebra.Virasoro K` satisfying Eq. (\ref{V1}) and the
  proposition showing Eq. (\ref{V2}) holds automatically for any compatible $q$-pre-Lie
  structure (`q ≠ 1`) on `LieAlgebra.Virasoro ℂ`.
* `virasoroGraded_mode_isCompatibleQPreLie`, `exists_lambda_of_isGradedVirasoroQPreLie`:
  Lemma `\ref{lem-Vir}` showing that for `q ≠ 1`, any graded compatible $q$-pre-Lie structure on
  `LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}) has `q ≠ 0` and Witt mode part
  `φ'(n, m) = q⁻¹ * (λ + m + (1 - q) * n)`.
* `not_exists_isGradedVirasoroQPreLie_of_ne_one_ne_two`,
  `eq_halfBracketMul_of_isGradedVirasoroQPreLie_two`, `isGradedVirasoroQPreLie_two_halfBracketMul`:
  main Theorem (lines 1437–1502): for `q ≠ 1, 2` no compatible $q$-pre-Lie structure on
  `LieAlgebra.Virasoro ℂ` satisfies Eq. (\ref{V1}), whereas for `q = 2` any such structure is the
  trivial `2`-pre-Lie algebra `halfBracketMul` (`a ∘ b = (1/2)[a, b]`).
* `eq_halfBracketMul_of_isGradedVirasoroQPreLie_of_ne_one`,
  `isGradedVirasoroQPreLie_iff_of_ne_one`, `exists_isGradedVirasoroQPreLie_iff_of_ne_one`:
  bundled classification equivalences for `q ≠ 1`.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex`: Section 3.2
  (`arXiv:2607.08389v3`, lines 1367–1506), labels `\label{vir-bracket}`, Proposition (lines
  1383–1404), Lemma `\label{lem-Vir}` (lines 1406–1429), and
  Theorem (lines 1437–1502, Eqs. `\ref{rewrite}`, `\ref{thm-vir-class}`, `\ref{V01}`,
  `\ref{V02}`, `\ref{b-case1-1}`, `\ref{b-case1-2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08389

open LieAlgebra LinearMap

section VirasoroGradedSetup

private def virasoroModeAction {K : Type*} [CommRing K] (φ' : ℤ → ℤ → K)
    (f g : ℤ →₀ K) : ℤ →₀ K :=
  f.sum fun m a ↦ g.sum fun n b ↦ Finsupp.single (m + n) (φ' m n * (a * b))

private lemma virasoroModeAction_single {K : Type*} [CommRing K] (φ' : ℤ → ℤ → K)
    (m n : ℤ) (a b : K) :
    virasoroModeAction φ' (Finsupp.single m a) (Finsupp.single n b) =
      Finsupp.single (m + n) (φ' m n * (a * b)) := by
  simp only [virasoroModeAction]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma virasoroModeAction_add_left {K : Type*} [CommRing K] (φ' : ℤ → ℤ → K)
    (f₁ f₂ g : ℤ →₀ K) :
    virasoroModeAction φ' (f₁ + f₂) g =
      virasoroModeAction φ' f₁ g + virasoroModeAction φ' f₂ g := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun m a₁ a₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun n b ↦ by rw [add_mul, mul_add, Finsupp.single_add]

private lemma virasoroModeAction_add_right {K : Type*} [CommRing K] (φ' : ℤ → ℤ → K)
    (f g₁ g₂ : ℤ →₀ K) :
    virasoroModeAction φ' f (g₁ + g₂) =
      virasoroModeAction φ' f g₁ + virasoroModeAction φ' f g₂ := by
  simp only [virasoroModeAction]; rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m a ↦ ?_
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun n b₁ b₂ ↦ ?_
  rw [mul_add, mul_add, Finsupp.single_add]

private lemma virasoroModeAction_smul_left {K : Type*} [CommRing K] (φ' : ℤ → ℤ → K)
    (r : K) (f g : ℤ →₀ K) :
    virasoroModeAction φ' (r • f) g = r • virasoroModeAction φ' f g := by
  simp only [virasoroModeAction]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m a ↦ ?_; rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun n b ↦ by
    rw [smul_eq_mul, Finsupp.smul_single, smul_eq_mul]; congr 1; ring

private lemma virasoroModeAction_smul_right {K : Type*} [CommRing K] (φ' : ℤ → ℤ → K)
    (r : K) (f g : ℤ →₀ K) :
    virasoroModeAction φ' f (r • g) = r • virasoroModeAction φ' f g := by
  simp only [virasoroModeAction]; rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m a ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun n b ↦ by
    rw [smul_eq_mul, Finsupp.smul_single, smul_eq_mul]; congr 1; ring

private def virasoroCentralAction {K : Type*} [CommRing K] (φ : ℤ → ℤ → K)
    (f g : ℤ →₀ K) : K :=
  f.sum fun m a ↦ g.sum fun n b ↦ φ m n * (a * b)

private lemma virasoroCentralAction_single {K : Type*} [CommRing K] (φ : ℤ → ℤ → K)
    (n m : ℤ) :
    virasoroCentralAction φ (Finsupp.single n (1 : K)) (Finsupp.single m (1 : K)) = φ n m := by
  rw [virasoroCentralAction, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), one_mul, mul_one]

private lemma virasoroCentralAction_add_left {K : Type*} [CommRing K] (φ : ℤ → ℤ → K)
    (f₁ f₂ g : ℤ →₀ K) :
    virasoroCentralAction φ (f₁ + f₂) g =
      virasoroCentralAction φ f₁ g + virasoroCentralAction φ f₂ g := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun m a₁ a₂ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun n b ↦ by ring

private lemma virasoroCentralAction_add_right {K : Type*} [CommRing K] (φ : ℤ → ℤ → K)
    (f g₁ g₂ : ℤ →₀ K) :
    virasoroCentralAction φ f (g₁ + g₂) =
      virasoroCentralAction φ f g₁ + virasoroCentralAction φ f g₂ := by
  simp only [virasoroCentralAction, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m a ↦ ?_
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun n b₁ b₂ ↦ by ring

private lemma virasoroCentralAction_smul_left {K : Type*} [CommRing K] (φ : ℤ → ℤ → K)
    (r : K) (f g : ℤ →₀ K) :
    virasoroCentralAction φ (r • f) g = r * virasoroCentralAction φ f g := by
  simp only [virasoroCentralAction]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun m a ↦ ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun n b ↦ by rw [smul_eq_mul]; ring

private lemma virasoroCentralAction_smul_right {K : Type*} [CommRing K] (φ : ℤ → ℤ → K)
    (r : K) (f g : ℤ →₀ K) :
    virasoroCentralAction φ f (r • g) = r * virasoroCentralAction φ f g := by
  simp only [virasoroCentralAction]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun m a ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun n b ↦ by rw [smul_eq_mul]; ring

/-- Graded bilinear multiplication on `LieAlgebra.Virasoro K` induced by `φ', φ : ℤ → ℤ → K`,
satisfying `d_n ∘ d_m = φ'(n, m) d_{m+n} + φ(n, m) c` and
`d_n ∘ c = c ∘ d_n = c ∘ c = 0`. -/
def virasoroGradedMul {K : Type*} [CommRing K] (φ' φ : ℤ → ℤ → K) :
    LieAlgebra.Virasoro K →ₗ[K] LieAlgebra.Virasoro K →ₗ[K] LieAlgebra.Virasoro K where
  toFun x :=
    { toFun := fun y ↦
        { mode := virasoroModeAction φ' x.mode y.mode
          central := virasoroCentralAction φ x.mode y.mode }
      map_add' := fun y₁ y₂ ↦ LieAlgebra.Virasoro.ext
        (virasoroModeAction_add_right φ' x.mode y₁.mode y₂.mode)
        (virasoroCentralAction_add_right φ x.mode y₁.mode y₂.mode)
      map_smul' := fun r y ↦ LieAlgebra.Virasoro.ext
        (virasoroModeAction_smul_right φ' r x.mode y.mode)
        (virasoroCentralAction_smul_right φ r x.mode y.mode) }
  map_add' x₁ x₂ := by
    ext y : 2
    · simp only [LinearMap.add_apply, LieAlgebra.Virasoro.add_mode]
      exact virasoroModeAction_add_left φ' x₁.mode x₂.mode y.mode
    · simp only [LinearMap.add_apply, LieAlgebra.Virasoro.add_central]
      exact virasoroCentralAction_add_left φ x₁.mode x₂.mode y.mode
  map_smul' r x := by
    ext y : 2
    · simp only [RingHom.id_apply, LinearMap.smul_apply, LieAlgebra.Virasoro.smul_mode]
      exact virasoroModeAction_smul_left φ' r x.mode y.mode
    · simp only [RingHom.id_apply, LinearMap.smul_apply, LieAlgebra.Virasoro.smul_central]
      exact virasoroCentralAction_smul_left φ r x.mode y.mode

private theorem virasoroGradedMul_def {K : Type*} [CommRing K] (φ' φ : ℤ → ℤ → K)
    (x y : LieAlgebra.Virasoro K) :
    virasoroGradedMul φ' φ x y =
      ⟨virasoroModeAction φ' x.mode y.mode, virasoroCentralAction φ x.mode y.mode⟩ := by
  unfold virasoroGradedMul
  rfl

/-- Evaluation of `virasoroGradedMul φ' φ` on Witt modes `d K n` and `d K m`. -/
@[simp] theorem virasoroGradedMul_d_d {K : Type*} [CommRing K] (φ' φ : ℤ → ℤ → K) (n m : ℤ) :
    virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d K n) (LieAlgebra.Virasoro.d K m) =
      φ' n m • LieAlgebra.Virasoro.d K (m + n) + φ n m • LieAlgebra.Virasoro.c K := by
  apply LieAlgebra.Virasoro.ext
  · rw [virasoroGradedMul_def, LieAlgebra.Virasoro.d_mode, LieAlgebra.Virasoro.d_mode,
      virasoroModeAction_single, mul_one, mul_one, LieAlgebra.Virasoro.add_mode,
      LieAlgebra.Virasoro.smul_mode, LieAlgebra.Virasoro.d_mode, LieAlgebra.Virasoro.smul_mode,
      LieAlgebra.Virasoro.c_mode, smul_zero, add_zero, Finsupp.smul_single, smul_eq_mul,
      mul_one, add_comm n m]
  · rw [virasoroGradedMul_def, LieAlgebra.Virasoro.d_mode, LieAlgebra.Virasoro.d_mode,
      virasoroCentralAction_single, LieAlgebra.Virasoro.add_central,
      LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.d_central, smul_zero, zero_add,
      LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.c_central, smul_eq_mul, mul_one]

/-- Evaluation of `virasoroGradedMul φ' φ` on `d K n` and `c K`. -/
@[simp] theorem virasoroGradedMul_d_c {K : Type*} [CommRing K] (φ' φ : ℤ → ℤ → K) (n : ℤ) :
    virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d K n) (LieAlgebra.Virasoro.c K) = 0 := by
  apply LieAlgebra.Virasoro.ext
  · simp [virasoroGradedMul_def, virasoroModeAction]
  · simp [virasoroGradedMul_def, virasoroCentralAction]

/-- Evaluation of `virasoroGradedMul φ' φ` on `c K` and `d K n`. -/
@[simp] theorem virasoroGradedMul_c_d {K : Type*} [CommRing K] (φ' φ : ℤ → ℤ → K) (n : ℤ) :
    virasoroGradedMul φ' φ (LieAlgebra.Virasoro.c K) (LieAlgebra.Virasoro.d K n) = 0 := by
  apply LieAlgebra.Virasoro.ext
  · simp [virasoroGradedMul_def, virasoroModeAction]
  · simp [virasoroGradedMul_def, virasoroCentralAction]

/-- Evaluation of `virasoroGradedMul φ' φ` on `c K` and `c K`. -/
@[simp] theorem virasoroGradedMul_c_c {K : Type*} [CommRing K] (φ' φ : ℤ → ℤ → K) :
    virasoroGradedMul φ' φ (LieAlgebra.Virasoro.c K) (LieAlgebra.Virasoro.c K) = 0 := by
  apply LieAlgebra.Virasoro.ext
  · simp [virasoroGradedMul_def, virasoroModeAction]
  · simp [virasoroGradedMul_def, virasoroCentralAction]

/-- Predicate expressing that `mul` is a graded compatible $q$-pre-Lie algebra structure on
`LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}). -/
def IsGradedVirasoroQPreLie (q : ℂ)
    (mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ]
      LieAlgebra.Virasoro ℂ) : Prop :=
  IsCompatibleQPreLie q mul ∧
    ∃ φ' φ : ℤ → ℤ → ℂ, ∀ n m : ℤ,
      mul (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.d ℂ m) =
        φ' n m • LieAlgebra.Virasoro.d ℂ (m + n) + φ n m • LieAlgebra.Virasoro.c ℂ

/-- Definitional unfolding of `IsGradedVirasoroQPreLie`. -/
theorem isGradedVirasoroQPreLie_def (q : ℂ)
    (mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ]
      LieAlgebra.Virasoro ℂ) :
    IsGradedVirasoroQPreLie q mul ↔
      IsCompatibleQPreLie q mul ∧
        ∃ φ' φ : ℤ → ℤ → ℂ, ∀ n m : ℤ,
          mul (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.d ℂ m) =
            φ' n m • LieAlgebra.Virasoro.d ℂ (m + n) + φ n m • LieAlgebra.Virasoro.c ℂ :=
  Iff.rfl

/-- Evaluation form of `IsGradedVirasoroQPreLie`. -/
@[simp] theorem isGradedVirasoroQPreLie_iff (q : ℂ)
    (mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ]
      LieAlgebra.Virasoro ℂ) :
    IsGradedVirasoroQPreLie q mul ↔
      IsCompatibleQPreLie q mul ∧
        ∃ φ' φ : ℤ → ℤ → ℂ, ∀ n m : ℤ,
          mul (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.d ℂ m) =
            φ' n m • LieAlgebra.Virasoro.d ℂ (m + n) + φ n m • LieAlgebra.Virasoro.c ℂ :=
  Iff.rfl

/-- Proposition (lines 1383–1404): for `q ≠ 1`, any compatible $q$-pre-Lie algebra structure on
`LieAlgebra.Virasoro ℂ` automatically satisfies Eq. (\ref{V2}). -/
theorem virasoro_eq_V2_of_isCompatibleQPreLie {q : ℂ} (hq1 : q ≠ 1)
    {mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ}
    (hmul : IsCompatibleQPreLie q mul) :
    (∀ n : ℤ, mul (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.c ℂ) = 0) ∧
      (∀ n : ℤ, mul (LieAlgebra.Virasoro.c ℂ) (LieAlgebra.Virasoro.d ℂ n) = 0) ∧
      mul (LieAlgebra.Virasoro.c ℂ) (LieAlgebra.Virasoro.c ℂ) = 0 := by
  obtain ⟨hqpre, hcomm⟩ := (isCompatibleQPreLie_def q mul).mp hmul
  have hq1_ne : (q - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hq1
  have hswap : ∀ n : ℤ,
      mul (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.c ℂ) =
        mul (LieAlgebra.Virasoro.c ℂ) (LieAlgebra.Virasoro.d ℂ n) := fun n ↦ by
    have h := hcomm (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.c ℂ)
    rw [commBracket_apply, LieAlgebra.Virasoro.lie_c_right] at h
    exact sub_eq_zero.mp h
  have hbracket_c : ∀ m n : ℤ,
      mul ⁅LieAlgebra.Virasoro.d ℂ m, LieAlgebra.Virasoro.d ℂ n⁆
        (LieAlgebra.Virasoro.c ℂ) = 0 := fun m n ↦ by
    have h2 := hqpre.eq_two (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n)
      (LieAlgebra.Virasoro.c ℂ)
    simp only [hcomm (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n),
      hcomm (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.c ℂ),
      hcomm (LieAlgebra.Virasoro.c ℂ) (LieAlgebra.Virasoro.d ℂ m),
      LieAlgebra.Virasoro.lie_c_right, LieAlgebra.Virasoro.lie_c_left,
      map_zero, LinearMap.zero_apply, add_zero] at h2
    exact (smul_eq_zero.mp h2).resolve_left hq1_ne
  have hdc_ne : ∀ n : ℤ, n ≠ 0 →
      mul (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.c ℂ) = 0 := fun n hn ↦ by
    have h := hbracket_c 0 n
    rw [LieAlgebra.Virasoro.lie_d_zero_d ℂ n, ← Int.cast_smul_eq_zsmul ℂ n, map_smul,
      LinearMap.smul_apply] at h
    exact (smul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hn)
  have hdc0 : mul (LieAlgebra.Virasoro.d ℂ 0) (LieAlgebra.Virasoro.c ℂ) = 0 := by
    have h := hbracket_c 1 (-1)
    rw [LieAlgebra.Virasoro.lie_d_neg ℂ 1, LieAlgebra.Virasoro.centralCoeff_one, map_zero,
      zero_smul, add_zero, ← Int.cast_smul_eq_zsmul ℂ (-2 * 1), map_smul,
      LinearMap.smul_apply] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hdc : ∀ n : ℤ, mul (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.c ℂ) = 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; exact hdc0
    · exact hdc_ne n hn
  have hcd : ∀ n : ℤ, mul (LieAlgebra.Virasoro.c ℂ) (LieAlgebra.Virasoro.d ℂ n) = 0 := fun n ↦
    (hswap n).symm.trans (hdc n)
  have hcc : mul (LieAlgebra.Virasoro.c ℂ) (LieAlgebra.Virasoro.c ℂ) = 0 := by
    have h := hbracket_c 2 (-2)
    rw [LieAlgebra.Virasoro.lie_d_neg ℂ 2, LieAlgebra.Virasoro.centralCoeff_two, map_add,
      LinearMap.add_apply, ← Int.cast_smul_eq_zsmul ℂ (-2 * 2), map_smul,
      LinearMap.smul_apply, hdc 0, smul_zero, zero_add, map_smul, LinearMap.smul_apply,
      map_div₀, map_one, map_ofNat] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact ⟨hdc, hcd, hcc⟩

private lemma virasoro_bilinear_ext {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {F G : LieAlgebra.Virasoro K →ₗ[K] LieAlgebra.Virasoro K →ₗ[K] M}
    (hdd : ∀ n m : ℤ, F (LieAlgebra.Virasoro.d K n) (LieAlgebra.Virasoro.d K m) =
      G (LieAlgebra.Virasoro.d K n) (LieAlgebra.Virasoro.d K m))
    (hdc : ∀ n : ℤ, F (LieAlgebra.Virasoro.d K n) (LieAlgebra.Virasoro.c K) =
      G (LieAlgebra.Virasoro.d K n) (LieAlgebra.Virasoro.c K))
    (hcd : ∀ n : ℤ, F (LieAlgebra.Virasoro.c K) (LieAlgebra.Virasoro.d K n) =
      G (LieAlgebra.Virasoro.c K) (LieAlgebra.Virasoro.d K n))
    (hcc : F (LieAlgebra.Virasoro.c K) (LieAlgebra.Virasoro.c K) =
      G (LieAlgebra.Virasoro.c K) (LieAlgebra.Virasoro.c K)) :
    F = G := by
  refine LieAlgebra.Virasoro.linearMap_ext_d_c (fun n ↦ ?_) ?_
  · exact LieAlgebra.Virasoro.linearMap_ext_d_c (fun m ↦ hdd n m) (hdc n)
  · exact LieAlgebra.Virasoro.linearMap_ext_d_c (fun m ↦ hcd m) hcc

/-- For `q ≠ 1`, every graded compatible $q$-pre-Lie structure on `LieAlgebra.Virasoro ℂ`
satisfying Eq. (\ref{V1}) is of the form `virasoroGradedMul φ' φ`. -/
theorem exists_virasoroGradedMul_of_isGradedVirasoroQPreLie {q : ℂ} (hq1 : q ≠ 1)
    {mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ}
    (h : IsGradedVirasoroQPreLie q mul) :
    ∃ φ' φ : ℤ → ℤ → ℂ, mul = virasoroGradedMul φ' φ := by
  obtain ⟨hdc, hcd, hcc⟩ := virasoro_eq_V2_of_isCompatibleQPreLie hq1 h.1
  rcases h with ⟨_, φ', φ, hdd⟩
  refine ⟨φ', φ, virasoro_bilinear_ext (fun n m ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) ?_⟩
  · rw [hdd n m, virasoroGradedMul_d_d]
  · rw [hdc n, virasoroGradedMul_d_c]
  · rw [hcd n, virasoroGradedMul_c_d]
  · rw [hcc, virasoroGradedMul_c_c]

end VirasoroGradedSetup

section VirasoroClassification

private lemma virasoroGradedMul_ite_c_d {K : Type*} [CommRing K] (φ' φ : ℤ → ℤ → K)
    (P : Prop) [Decidable P] (r : K) (m : ℤ) :
    virasoroGradedMul φ' φ (if P then r • LieAlgebra.Virasoro.c K else 0)
      (LieAlgebra.Virasoro.d K m) = 0 := by
  split_ifs <;> simp

/-- Lemma `\ref{lem-Vir}` (lines 1406–1429): if `virasoroGradedMul φ' φ` is a compatible
$q$-pre-Lie algebra structure on `LieAlgebra.Virasoro ℂ`, then `wittGradedMul φ'` is a compatible
$q$-pre-Lie algebra structure on `WittAlgebra ℂ` (so `φ'` satisfies Eqs. (\ref{phi1}) and
(\ref{phi2})). -/
theorem virasoroGraded_mode_isCompatibleQPreLie {q : ℂ} {φ' φ : ℤ → ℤ → ℂ}
    (hcompat : IsCompatibleQPreLie q (virasoroGradedMul φ' φ)) :
    IsCompatibleQPreLie q (wittGradedMul φ') := by
  rw [isCompatibleQPreLie_wittGradedMul_iff hcompat.ne_zero]
  obtain ⟨hqpre, hcomm⟩ := (isCompatibleQPreLie_def q (virasoroGradedMul φ' φ)).mp hcompat
  refine ⟨fun m n ↦ ?_, fun m n l ↦ ?_⟩
  · have hc := hcomm (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n)
    rw [commBracket_apply, virasoroGradedMul_d_d, virasoroGradedMul_d_d,
      LieAlgebra.Virasoro.lie_d, ← Int.cast_smul_eq_zsmul ℂ (n - m)] at hc
    have hm := congrArg (fun x : LieAlgebra.Virasoro ℂ ↦ x.mode (m + n)) hc
    split_ifs at hm <;>
      simp only [LieAlgebra.Virasoro.sub_mode, LieAlgebra.Virasoro.add_mode,
        LieAlgebra.Virasoro.smul_mode, LieAlgebra.Virasoro.d_mode, LieAlgebra.Virasoro.c_mode,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, smul_zero, add_zero, add_comm n m,
        Finsupp.single_eq_same, Int.cast_sub] at hm ⊢ <;>
      linear_combination hm
  · have h1 := hqpre.eq_one (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n)
      (LieAlgebra.Virasoro.d ℂ l)
    rw [hcomm (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n),
      LieAlgebra.Virasoro.lie_d] at h1
    have hL1 : virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ m)
        (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.d ℂ l)) =
        (φ' n l * φ' m (n + l)) • LieAlgebra.Virasoro.d ℂ (m + n + l) +
          (φ' n l * φ m (n + l)) • LieAlgebra.Virasoro.c ℂ := by
      rw [virasoroGradedMul_d_d, map_add, map_smul, map_smul, virasoroGradedMul_d_c, smul_zero,
        add_zero, virasoroGradedMul_d_d, smul_add, smul_smul, smul_smul,
        show l + n = n + l by omega, show n + l + m = m + n + l by omega]
    have hL2 : virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ n)
        (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ l)) =
        (φ' m l * φ' n (m + l)) • LieAlgebra.Virasoro.d ℂ (m + n + l) +
          (φ' m l * φ n (m + l)) • LieAlgebra.Virasoro.c ℂ := by
      rw [virasoroGradedMul_d_d, map_add, map_smul, map_smul, virasoroGradedMul_d_c, smul_zero,
        add_zero, virasoroGradedMul_d_d, smul_add, smul_smul, smul_smul,
        show l + m = m + l by omega, show m + l + n = m + n + l by omega]
    have hR : virasoroGradedMul φ' φ
        ((n - m) • LieAlgebra.Virasoro.d ℂ (m + n) +
          if m + n = 0 then algebraMap ℚ ℂ (LieAlgebra.Virasoro.centralCoeff m) •
            LieAlgebra.Virasoro.c ℂ else 0)
        (LieAlgebra.Virasoro.d ℂ l) =
        (((n - m : ℤ) : ℂ) * φ' (m + n) l) • LieAlgebra.Virasoro.d ℂ (m + n + l) +
          (((n - m : ℤ) : ℂ) * φ (m + n) l) • LieAlgebra.Virasoro.c ℂ := by
      rw [← Int.cast_smul_eq_zsmul ℂ (n - m), map_add, LinearMap.add_apply,
        virasoroGradedMul_ite_c_d, add_zero, map_smul, LinearMap.smul_apply,
        virasoroGradedMul_d_d, smul_add, smul_smul, smul_smul,
        show l + (m + n) = m + n + l by omega]
    rw [hL1, hL2, hR] at h1
    have hm := congrArg (fun x : LieAlgebra.Virasoro ℂ ↦ x.mode (m + n + l)) h1
    simp only [LieAlgebra.Virasoro.smul_mode, LieAlgebra.Virasoro.sub_mode,
      LieAlgebra.Virasoro.add_mode, LieAlgebra.Virasoro.d_mode, LieAlgebra.Virasoro.c_mode,
      Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, smul_zero, add_zero, Int.cast_sub,
      Finsupp.single_eq_same, mul_one] at hm ⊢
    exact hm.symm

/-- Lemma `\ref{lem-Vir}` (lines 1406–1429): for `q ≠ 1`, if `mul` is a graded compatible
$q$-pre-Lie algebra structure on `LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}), then `q ≠ 0`
and there exist `lam : ℂ` and `φ : ℤ → ℤ → ℂ` such that `mul = virasoroGradedMul φ' φ` with
`φ'(n, m) = q⁻¹ * (lam + m + (1 - q) * n)`. -/
theorem exists_lambda_of_isGradedVirasoroQPreLie {q : ℂ} (hq1 : q ≠ 1)
    {mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ}
    (hmul : IsGradedVirasoroQPreLie q mul) :
    q ≠ 0 ∧ ∃ (lam : ℂ) (φ : ℤ → ℤ → ℂ),
      mul = virasoroGradedMul (fun n m ↦ q⁻¹ * (lam + (m : ℂ) + (1 - q) * (n : ℂ))) φ := by
  obtain ⟨φ', φ, rfl⟩ := exists_virasoroGradedMul_of_isGradedVirasoroQPreLie hq1 hmul
  have hwitt : IsGradedWittQPreLie q (wittGradedMul φ') :=
    (isGradedWittQPreLie_wittGradedMul_iff q φ').mpr
      (virasoroGraded_mode_isCompatibleQPreLie hmul.1)
  obtain ⟨hq0, lam, hlam⟩ := (isGradedWittQPreLie_iff_exists_wittParamMul hq1 (wittGradedMul φ')).mp
    hwitt
  have hφ' : ∀ n m : ℤ, φ' n m = q⁻¹ * (lam + (m : ℂ) + (1 - q) * (n : ℂ)) := fun n m ↦ by
    have hW := LinearMap.congr_fun (LinearMap.congr_fun hlam (W n)) (W m)
    rw [wittGradedMul_W, wittParamMul_W, add_comm n m] at hW
    have hc := congrArg (fun z : WittAlgebra ℂ ↦ (wittBasis ℂ).repr z (m + n)) hW
    simpa only [map_smul, wittBasis_repr_W, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] using hc
  refine ⟨hq0, lam, φ, virasoro_bilinear_ext (fun n m ↦ ?_) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (by simp)⟩
  rw [virasoroGradedMul_d_d, virasoroGradedMul_d_d, hφ' n m]

/-- The trivial compatible `2`-pre-Lie algebra structure `halfBracketMul` (`a ∘ b = (1/2) [a, b]`)
on `LieAlgebra.Virasoro ℂ` satisfies Eq. (\ref{V1}) with `λ = 0` and
`φ(n, m) = δ_{m+n,0} (n^3 - n) / 24`. -/
theorem isGradedVirasoroQPreLie_two_halfBracketMul :
    IsGradedVirasoroQPreLie (2 : ℂ)
      (halfBracketMul (k := ℂ) (L := LieAlgebra.Virasoro ℂ)) := by
  refine ⟨isCompatibleQPreLie_two_halfBracketMul (by norm_num),
    ⟨fun n m ↦ ((m - n : ℤ) : ℂ) / 2,
      fun n m ↦ if m + n = 0 then (((n : ℂ) ^ 3 - (n : ℂ)) / 24) else 0,
      fun n m ↦ ?_⟩⟩
  rw [halfBracketMul_apply, LieAlgebra.Virasoro.lie_d, smul_add,
    ← Int.cast_smul_eq_zsmul ℂ (m - n), smul_smul, add_comm n m]
  refine congrArg₂ (· + ·)
    (congrArg (· • LieAlgebra.Virasoro.d ℂ (m + n)) (by ring)) ?_
  dsimp only
  split_ifs with hnm
  · rw [smul_smul]
    refine congrArg (· • LieAlgebra.Virasoro.c ℂ) ?_
    rw [LieAlgebra.Virasoro.centralCoeff_def, map_div₀, map_sub, map_pow, map_intCast, map_ofNat]
    ring
  · rw [smul_zero, zero_smul]

/-- Sharp classification and uniqueness for Section 3.2: if `q ≠ 1` and `mul` is a graded
compatible $q$-pre-Lie algebra structure on `LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}),
then necessarily `q = 2` and `mul = halfBracketMul`. -/
theorem eq_halfBracketMul_of_isGradedVirasoroQPreLie_of_ne_one {q : ℂ} (hq1 : q ≠ 1)
    {mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ}
    (hmul : IsGradedVirasoroQPreLie q mul) :
    q = 2 ∧ mul = halfBracketMul := by
  obtain ⟨hq0, lam, φ, rfl⟩ := exists_lambda_of_isGradedVirasoroQPreLie hq1 hmul
  let φ' : ℤ → ℤ → ℂ := fun n m ↦ q⁻¹ * (lam + (m : ℂ) + (1 - q) * (n : ℂ))
  let g : ℤ → ℂ := fun n ↦ φ n (-n)
  obtain ⟨hqpre, hcomm⟩ := (isCompatibleQPreLie_def q (virasoroGradedMul φ' φ)).mp hmul.1
  have hg_skew : ∀ n : ℤ, g n - g (-n) = (((n : ℂ) ^ 3 - (n : ℂ)) / 12) := fun n ↦ by
    have hc := hcomm (LieAlgebra.Virasoro.d ℂ n) (LieAlgebra.Virasoro.d ℂ (-n))
    rw [commBracket_apply, virasoroGradedMul_d_d, virasoroGradedMul_d_d,
      LieAlgebra.Virasoro.lie_d, ← Int.cast_smul_eq_zsmul ℂ (-n - n)] at hc
    have hcen := congrArg (fun x : LieAlgebra.Virasoro ℂ ↦ x.central) hc
    have hn2 : n + (-n : ℤ) = 0 := by omega
    simp only [LieAlgebra.Virasoro.sub_central, LieAlgebra.Virasoro.add_central,
      LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.d_central,
      LieAlgebra.Virasoro.c_central, smul_eq_mul, mul_zero, zero_add, mul_one, hn2, ↓reduceIte,
      LieAlgebra.Virasoro.centralCoeff_def, map_div₀, map_sub, map_pow, map_intCast,
      map_ofNat] at hcen
    simpa [g] using hcen
  have hg_eq : ∀ m n : ℤ,
      ((n - m : ℤ) : ℂ) * g (m + n) =
        (lam - (m : ℂ) - q * (n : ℂ)) * g m - (lam - (n : ℂ) - q * (m : ℂ)) * g n := by
    intro m n
    let l : ℤ := -(m + n)
    have h1 := hqpre.eq_one (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n)
      (LieAlgebra.Virasoro.d ℂ l)
    rw [hcomm (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n),
      LieAlgebra.Virasoro.lie_d] at h1
    have hcen := congrArg (fun x : LieAlgebra.Virasoro ℂ ↦ x.central) h1
    have hL1 : (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ m)
        (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ n)
          (LieAlgebra.Virasoro.d ℂ l))).central = φ' n l * g m := by
      have hnl : l + n = -m := by omega
      rw [virasoroGradedMul_d_d, map_add, map_smul, map_smul, virasoroGradedMul_d_c, smul_zero,
        add_zero, hnl, virasoroGradedMul_d_d]
      simp only [LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.add_central,
        LieAlgebra.Virasoro.d_central, LieAlgebra.Virasoro.c_central, smul_eq_mul, mul_zero,
        zero_add, mul_one]
      rfl
    have hL2 : (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ n)
        (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ m)
          (LieAlgebra.Virasoro.d ℂ l))).central = φ' m l * g n := by
      have hml : l + m = -n := by omega
      rw [virasoroGradedMul_d_d, map_add, map_smul, map_smul, virasoroGradedMul_d_c, smul_zero,
        add_zero, hml, virasoroGradedMul_d_d]
      simp only [LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.add_central,
        LieAlgebra.Virasoro.d_central, LieAlgebra.Virasoro.c_central, smul_eq_mul, mul_zero,
        zero_add, mul_one]
      rfl
    have hR : (virasoroGradedMul φ' φ
        ((n - m) • LieAlgebra.Virasoro.d ℂ (m + n) +
          if m + n = 0 then algebraMap ℚ ℂ (LieAlgebra.Virasoro.centralCoeff m) •
            LieAlgebra.Virasoro.c ℂ else 0)
        (LieAlgebra.Virasoro.d ℂ l)).central =
        ((n - m : ℤ) : ℂ) * g (m + n) := by
      have hl_eq : l = -(m + n) := rfl
      rw [← Int.cast_smul_eq_zsmul ℂ (n - m), map_add, LinearMap.add_apply,
        virasoroGradedMul_ite_c_d, add_zero, map_smul, LinearMap.smul_apply,
        virasoroGradedMul_d_d, hl_eq]
      simp only [LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.add_central,
        LieAlgebra.Virasoro.d_central, LieAlgebra.Virasoro.c_central, smul_eq_mul, mul_zero,
        zero_add, mul_one]
      rfl
    rw [LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.sub_central, hL1, hL2, hR] at hcen
    have hφ1 : q * φ' n l = lam - (m : ℂ) - q * (n : ℂ) := by
      dsimp only [φ', l]
      field_simp [hq0]
      push_cast
      ring
    have hφ2 : q * φ' m l = lam - (n : ℂ) - q * (m : ℂ) := by
      dsimp only [φ', l]
      field_simp [hq0]
      push_cast
      ring
    calc
      ((n - m : ℤ) : ℂ) * g (m + n) = q * (φ' n l * g m - φ' m l * g n) := hcen.symm
      _ = (q * φ' n l) * g m - (q * φ' m l) * g n := by ring
      _ = (lam - (m : ℂ) - q * (n : ℂ)) * g m - (lam - (n : ℂ) - q * (m : ℂ)) * g n := by
          rw [hφ1, hφ2]
  have hg1_skew : g 1 = g (-1) := by
    have hs := hg_skew 1
    norm_num at hs
    exact sub_eq_zero.mp hs
  have hg2_skew : g (-2) = g 2 - 1 / 2 := by
    have hs := hg_skew 2
    norm_num at hs
    linear_combination -hs
  have hlam0 : lam = 0 := by
    by_contra hlam
    have h01 := hg_eq 0 1
    have h0m1 := hg_eq 0 (-1)
    simp only [sub_zero, zero_add, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
      Int.cast_neg, neg_mul, sub_neg_eq_add] at h01 h0m1
    have hlam1 : lam * g 1 = (lam - q) * g 0 := by linear_combination h01
    have hlamm1 : lam * g (-1) = (lam + q) * g 0 := by linear_combination h0m1
    have hg0 : g 0 = 0 := by
      have hdiff : (2 * q) * g 0 = 0 := by
        rw [hg1_skew] at hlam1
        linear_combination hlam1 - hlamm1
      exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) hq0)
    have h02 := hg_eq 0 2
    have h0m2 := hg_eq 0 (-2)
    simp only [sub_zero, zero_add, Int.cast_ofNat, Int.cast_zero, mul_zero,
      Int.cast_neg, neg_mul, sub_neg_eq_add, hg0] at h02 h0m2
    have hg2 : g 2 = 0 := by
      have hmul : lam * g 2 = 0 := by linear_combination h02
      exact (mul_eq_zero.mp hmul).resolve_left hlam
    have hgm2 : g (-2) = 0 := by
      have hmul : lam * g (-2) = 0 := by linear_combination h0m2
      exact (mul_eq_zero.mp hmul).resolve_left hlam
    rw [hg2, hgm2] at hg2_skew
    norm_num at hg2_skew
  subst hlam0
  have hq2 : q = 2 := by
    have hm1_2 := hg_eq (-1) 2
    have hm2_1 := hg_eq (-2) 1
    simp only [show (2 - (-1 : ℤ)) = 3 by decide, show (-1 + 2 : ℤ) = 1 by decide,
      show (1 - (-2 : ℤ)) = 3 by decide, show (-2 + 1 : ℤ) = -1 by decide,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg, zero_sub] at hm1_2 hm2_1
    rw [hg1_skew] at hm1_2 hm2_1
    rw [hg2_skew] at hm2_1
    have hdiff : (2 - q) = 0 := by
      linear_combination -2 * (hm1_2 - hm2_1)
    exact (sub_eq_zero.mp hdiff).symm
  subst hq2
  refine ⟨rfl, ?_⟩
  have hg_master : ∀ m n : ℤ,
      ((n - m : ℤ) : ℂ) * g (m + n) =
        ((n : ℂ) + 2 * (m : ℂ)) * g n - ((m : ℂ) + 2 * (n : ℂ)) * g m := fun m n ↦ by
    have h := hg_eq m n
    linear_combination h
  have hg1 : g 1 = 0 := by
    have h := hg_master (-1) 2
    simp only [show (2 - (-1 : ℤ)) = 3 by decide, show (-1 + 2 : ℤ) = 1 by decide,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg] at h
    rw [hg1_skew] at h
    have h6 : (6 : ℂ) * g (-1) = 0 := by linear_combination h
    exact hg1_skew.trans ((mul_eq_zero.mp h6).resolve_left (by norm_num))
  have hgm1 : g (-1) = 0 := hg1_skew.symm.trans hg1
  have hg0 : g 0 = 0 := by
    have h := hg_master (-1) 1
    simp only [show (1 - (-1 : ℤ)) = 2 by decide, neg_add_cancel, Int.cast_ofNat, Int.cast_one,
      Int.cast_neg, hg1, hgm1, mul_zero, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hg2 : g 2 = 1 / 4 := by
    have h12 := hg_master 1 2
    simp only [show (2 - 1 : ℤ) = 1 by decide, show (1 + 2 : ℤ) = 3 by decide,
      Int.cast_ofNat, Int.cast_one, one_mul, hg1, mul_zero, sub_zero] at h12
    have hm23 := hg_master (-2) 3
    simp only [show (3 - (-2 : ℤ)) = 5 by decide, show (-2 + 3 : ℤ) = 1 by decide,
      Int.cast_ofNat, Int.cast_neg, hg1, mul_zero] at hm23
    rw [h12, hg2_skew] at hm23
    linear_combination hm23 / 8
  have hg_step : ∀ n : ℤ, ((n - 1 : ℤ) : ℂ) * g (n + 1) = ((n + 2 : ℤ) : ℂ) * g n := fun n ↦ by
    have h := hg_master 1 n
    rw [add_comm 1 n, hg1, mul_zero, sub_zero] at h
    push_cast at h ⊢
    linear_combination h
  have hg_nat : ∀ k : ℕ, 2 ≤ k → g (k : ℤ) = (((k : ℂ) ^ 3 - (k : ℂ)) / 24) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk2 | hk2
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [show ((1 + 1 : ℕ) : ℤ) = 2 by decide, hg2]
        norm_num
      · have ihk := ih (by omega)
        have hs := hg_step (k : ℤ)
        rw [ihk] at hs
        have hkne : (((k : ℤ) - 1 : ℤ) : ℂ) ≠ 0 := by
          exact_mod_cast (by omega : (k : ℤ) - 1 ≠ 0)
        have htarget : (((k : ℤ) - 1 : ℤ) : ℂ) * g ((k : ℤ) + 1) =
            (((k : ℤ) - 1 : ℤ) : ℂ) * ((((k + 1 : ℕ) : ℂ) ^ 3 - ((k + 1 : ℕ) : ℂ)) / 24) := by
          rw [hs]
          push_cast
          ring
        have hres := mul_left_cancel₀ hkne htarget
        simpa [Nat.cast_add, Nat.cast_one] using hres
  have hg_all : ∀ n : ℤ, g n = ((n : ℂ) ^ 3 - (n : ℂ)) / 24 := by
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hpos : (0 : ℤ) < -n := by omega
      rcases eq_or_lt_of_le (show (1 : ℤ) ≤ -n by omega) with hn1 | hn2
      · have hnm1 : n = -1 := by omega
        subst hnm1
        norm_num [hgm1]
      · have hnat : g ((-n).toNat : ℤ) =
            ((((-n).toNat : ℂ) ^ 3 - ((-n).toNat : ℂ)) / 24) :=
          hg_nat (-n).toNat (by omega)
        have hcoeZ : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have hcoeC : (((-n).toNat : ℕ) : ℂ) = (-n : ℂ) := by exact_mod_cast hcoeZ
        rw [hcoeZ, hcoeC] at hnat
        have hsk := hg_skew (-n)
        rw [neg_neg, hnat] at hsk
        push_cast at hsk
        linear_combination -hsk
    · norm_num [hg0]
    · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with hn1 | hn2
      · rw [← hn1]
        norm_num [hg1]
      · have hnat := hg_nat n.toNat (by omega)
        have hcoeZ : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
        have hcoeC : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hcoeZ
        rw [hcoeZ, hcoeC] at hnat
        exact hnat
  have hphi_comm : ∀ m n : ℤ, m + n ≠ 0 → φ m n = φ n m := fun m n hmn ↦ by
    have hc := hcomm (LieAlgebra.Virasoro.d ℂ m) (LieAlgebra.Virasoro.d ℂ n)
    rw [commBracket_apply, virasoroGradedMul_d_d, virasoroGradedMul_d_d,
      LieAlgebra.Virasoro.lie_d_of_add_ne_zero ℂ hmn,
      ← Int.cast_smul_eq_zsmul ℂ (n - m)] at hc
    have hcen := congrArg (fun x : LieAlgebra.Virasoro ℂ ↦ x.central) hc
    simp only [LieAlgebra.Virasoro.sub_central, LieAlgebra.Virasoro.add_central,
      LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.d_central,
      LieAlgebra.Virasoro.c_central, smul_eq_mul, mul_zero, zero_add, mul_one] at hcen
    exact sub_eq_zero.mp hcen
  have hphi_zero_eq : ∀ m n : ℤ,
      ((n - m : ℤ) : ℂ) * φ 0 (m + n) = ((m + n : ℤ) : ℂ) * φ m n := fun m n ↦ by
    have h1 := hqpre.eq_one (LieAlgebra.Virasoro.d ℂ 0) (LieAlgebra.Virasoro.d ℂ m)
      (LieAlgebra.Virasoro.d ℂ n)
    rw [hcomm (LieAlgebra.Virasoro.d ℂ 0) (LieAlgebra.Virasoro.d ℂ m),
      LieAlgebra.Virasoro.lie_d_zero_d ℂ m, ← Int.cast_smul_eq_zsmul ℂ m] at h1
    have hcen := congrArg (fun x : LieAlgebra.Virasoro ℂ ↦ x.central) h1
    have hL1 : (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ 0)
        (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ m)
          (LieAlgebra.Virasoro.d ℂ n))).central =
        φ' m n * φ 0 (m + n) := by
      rw [virasoroGradedMul_d_d, map_add, map_smul, map_smul, virasoroGradedMul_d_c, smul_zero,
        add_zero, show n + m = m + n by omega, virasoroGradedMul_d_d,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.add_central,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.d_central,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.c_central]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    have hL2 : (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ m)
        (virasoroGradedMul φ' φ (LieAlgebra.Virasoro.d ℂ 0)
          (LieAlgebra.Virasoro.d ℂ n))).central =
        φ' 0 n * φ m n := by
      rw [virasoroGradedMul_d_d, map_add, map_smul, map_smul, virasoroGradedMul_d_c, smul_zero,
        add_zero, add_zero, virasoroGradedMul_d_d,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.add_central,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.d_central,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.c_central]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    have hR : (virasoroGradedMul φ' φ ((m : ℂ) • LieAlgebra.Virasoro.d ℂ m)
        (LieAlgebra.Virasoro.d ℂ n)).central = (m : ℂ) * φ m n := by
      rw [map_smul, LinearMap.smul_apply, virasoroGradedMul_d_d,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.add_central,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.d_central,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.c_central]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.sub_central, hL1, hL2, hR] at hcen
    have hφ1 : (2 : ℂ) * φ' m n = ((n - m : ℤ) : ℂ) := by
      dsimp only [φ']
      push_cast
      field_simp
      ring
    have hφ2 : (2 : ℂ) * φ' 0 n = (n : ℂ) := by
      dsimp only [φ']
      push_cast
      field_simp
      ring
    have hmul2 : ((n - m : ℤ) : ℂ) * φ 0 (m + n) - (n : ℂ) * φ m n = (m : ℂ) * φ m n := by
      rw [← hφ1, ← hφ2]
      linear_combination hcen
    push_cast at hmul2 ⊢
    linear_combination hmul2
  have hphi_zero_right : ∀ m : ℤ, m ≠ 0 → φ 0 m = 0 := fun m hm ↦ by
    have heq := hphi_zero_eq m 0
    rw [add_zero, zero_sub, hphi_comm m 0 (by omega)] at heq
    have h2m : (2 * (m : ℂ)) * φ 0 m = 0 := by
      push_cast at heq
      linear_combination -heq
    exact (mul_eq_zero.mp h2m).resolve_left
      (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm))
  have hphi_off : ∀ m n : ℤ, m + n ≠ 0 → φ m n = 0 := fun m n hmn ↦ by
    have heq := hphi_zero_eq m n
    rw [hphi_zero_right (m + n) hmn, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (Int.cast_ne_zero.mpr hmn)
  refine virasoro_bilinear_ext (fun n m ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · rw [virasoroGradedMul_d_d, halfBracketMul_apply, LieAlgebra.Virasoro.lie_d, smul_add,
      ← Int.cast_smul_eq_zsmul ℂ (m - n), smul_smul, add_comm n m]
    refine congrArg₂ (· + ·)
      (congrArg (· • LieAlgebra.Virasoro.d ℂ (m + n)) (by push_cast; ring)) ?_
    split_ifs with hmn
    · have hm : m = -n := by omega
      subst hm
      have hgn : φ n (-n) = g n := rfl
      rw [hgn, hg_all n, smul_smul]
      refine congrArg (· • LieAlgebra.Virasoro.c ℂ) ?_
      rw [LieAlgebra.Virasoro.centralCoeff_def, map_div₀, map_sub, map_pow, map_intCast, map_ofNat]
      ring
    · rw [hphi_off n m (by omega), zero_smul, smul_zero]
  · simp [halfBracketMul_apply]
  · simp [halfBracketMul_apply]
  · simp [halfBracketMul_apply]

/-- Theorem (part (a), lines 1437–1475): for `q ≠ 1` and `q ≠ 2`, there does not exist a
compatible $q$-pre-Lie algebra structure on `LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}). -/
theorem not_exists_isGradedVirasoroQPreLie_of_ne_one_ne_two {q : ℂ} (hq1 : q ≠ 1) (hq2 : q ≠ 2) :
    ¬ ∃ mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ,
      IsGradedVirasoroQPreLie q mul := by
  rintro ⟨mul, hmul⟩
  exact hq2 (eq_halfBracketMul_of_isGradedVirasoroQPreLie_of_ne_one hq1 hmul).1

/-- Theorem (part (b), lines 1437–1502): any compatible `2`-pre-Lie algebra structure on
`LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}) is the trivial `2`-pre-Lie algebra
`halfBracketMul` (`a ∘ b = (1/2) [a, b]`). -/
theorem eq_halfBracketMul_of_isGradedVirasoroQPreLie_two
    {mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ}
    (hmul : IsGradedVirasoroQPreLie (2 : ℂ) mul) :
    mul = halfBracketMul :=
  (eq_halfBracketMul_of_isGradedVirasoroQPreLie_of_ne_one (by norm_num) hmul).2

/-- Complete classification for `q ≠ 1`: `mul` is a graded compatible $q$-pre-Lie algebra
structure on `LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}) if and only if
`q = 2` and `mul = halfBracketMul`. -/
theorem isGradedVirasoroQPreLie_iff_of_ne_one {q : ℂ} (hq1 : q ≠ 1)
    (mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ) :
    IsGradedVirasoroQPreLie q mul ↔ q = 2 ∧ mul = halfBracketMul := by
  constructor
  · exact eq_halfBracketMul_of_isGradedVirasoroQPreLie_of_ne_one hq1
  · rintro ⟨rfl, rfl⟩
    exact isGradedVirasoroQPreLie_two_halfBracketMul

/-- Existence characterization for `q ≠ 1`: there exists a graded compatible $q$-pre-Lie algebra
structure on `LieAlgebra.Virasoro ℂ` satisfying Eq. (\ref{V1}) if and only if `q = 2`. -/
theorem exists_isGradedVirasoroQPreLie_iff_of_ne_one {q : ℂ} (hq1 : q ≠ 1) :
    (∃ mul : LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ →ₗ[ℂ] LieAlgebra.Virasoro ℂ,
      IsGradedVirasoroQPreLie q mul) ↔ q = 2 := by
  constructor
  · rintro ⟨mul, hmul⟩
    exact (eq_halfBracketMul_of_isGradedVirasoroQPreLie_of_ne_one hq1 hmul).1
  · rintro rfl
    exact ⟨halfBracketMul, isGradedVirasoroQPreLie_two_halfBracketMul⟩

end VirasoroClassification

end Papers.arxiv_2607_08389

end
