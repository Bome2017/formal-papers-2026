module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Hazel Diken, "A generalisation
   of g-rectifying and g-normal curves in Lorentzian n-space", arXiv:2603.28779,
   https://arxiv.org/abs/2603.28779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28779.SpacelikeHyperboloid
public import Papers.arxiv_2603_28779.NullRectifying
public import Papers.arxiv_2603_28779.SpacelikeNormal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit Non-Vacuity Witnesses and Counterexamples

This module constructs three explicit non-degenerate curves with nowhere-vanishing curvatures and
nowhere-vanishing scalar weight $g$ in $L^4$ and $L^3$, proving under standard Lean axioms:

1. **Joint non-vacuity** of all hypotheses of Theorems 1, 2, 3, and 4
   (`spacelikeGRectifying_and_hyperboloid_nonvacuous`, `nullGRectifying_nonvacuous`,
   `spacelikeGNormal_nonvacuous`).
2. **Counterexamples** refuting the literal printed formulas in Theorems 1, 2, 3, and 4 under all
   standing and local hypotheses (`counterexample_theorem1_sqNorm_sign`,
   `counterexample_theorem2_speed_and_cosine`, `counterexample_theorem3_literal_claims`,
   `counterexample_theorem4_literal_claims`).

## Main declarations

* `Papers.arxiv_2603_28779.spacelikeGRectifying_and_hyperboloid_nonvacuous`
* `Papers.arxiv_2603_28779.counterexample_theorem1_sqNorm_sign`
* `Papers.arxiv_2603_28779.counterexample_theorem2_speed_and_cosine`
* `Papers.arxiv_2603_28779.nullGRectifying_nonvacuous`
* `Papers.arxiv_2603_28779.counterexample_theorem3_literal_claims`
* `Papers.arxiv_2603_28779.spacelikeGNormal_nonvacuous`
* `Papers.arxiv_2603_28779.counterexample_theorem4_literal_claims`
-/

public section

open Set

namespace Papers.arxiv_2603_28779

/-! ### Coordinate Constructors for $L^3$ and $L^4$ -/

section CoordHelpers

private noncomputable def mkVec2 (t x y : ℝ) : LorentzSpace 2 :=
  (t, WithLp.toLp 2 ![x, y])

private noncomputable def mkVec3 (t x y z : ℝ) : LorentzSpace 3 :=
  (t, WithLp.toLp 2 ![x, y, z])

private lemma lorentzForm_mkVec2 (t₁ x₁ y₁ t₂ x₂ y₂ : ℝ) :
    TauCeti.lorentzForm (mkVec2 t₁ x₁ y₁) (mkVec2 t₂ x₂ y₂) =
      -t₁ * t₂ + x₁ * x₂ + y₁ * y₂ := by
  simp [mkVec2, TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma lorentzForm_mkVec3 (t₁ x₁ y₁ z₁ t₂ x₂ y₂ z₂ : ℝ) :
    TauCeti.lorentzForm (mkVec3 t₁ x₁ y₁ z₁) (mkVec3 t₂ x₂ y₂ z₂) =
      -t₁ * t₂ + x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [mkVec3, TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private lemma smul_mkVec2 (a t x y : ℝ) :
    a • mkVec2 t x y = mkVec2 (a * t) (a * x) (a * y) := by
  ext i
  · rfl
  · fin_cases i <;> simp [mkVec2]

private lemma add_mkVec2 (t₁ x₁ y₁ t₂ x₂ y₂ : ℝ) :
    mkVec2 t₁ x₁ y₁ + mkVec2 t₂ x₂ y₂ = mkVec2 (t₁ + t₂) (x₁ + x₂) (y₁ + y₂) := by
  ext i
  · rfl
  · fin_cases i <;> simp [mkVec2]

private lemma sub_mkVec2 (t₁ x₁ y₁ t₂ x₂ y₂ : ℝ) :
    mkVec2 t₁ x₁ y₁ - mkVec2 t₂ x₂ y₂ = mkVec2 (t₁ - t₂) (x₁ - x₂) (y₁ - y₂) := by
  ext i
  · rfl
  · fin_cases i <;> simp [mkVec2]

private lemma smul_mkVec3 (a t x y z : ℝ) :
    a • mkVec3 t x y z = mkVec3 (a * t) (a * x) (a * y) (a * z) := by
  ext i
  · rfl
  · fin_cases i <;> simp [mkVec3]

private lemma add_mkVec3 (t₁ x₁ y₁ z₁ t₂ x₂ y₂ z₂ : ℝ) :
    mkVec3 t₁ x₁ y₁ z₁ + mkVec3 t₂ x₂ y₂ z₂ =
      mkVec3 (t₁ + t₂) (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  · rfl
  · fin_cases i <;> simp [mkVec3]

private lemma sub_mkVec3 (t₁ x₁ y₁ z₁ t₂ x₂ y₂ z₂ : ℝ) :
    mkVec3 t₁ x₁ y₁ z₁ - mkVec3 t₂ x₂ y₂ z₂ =
      mkVec3 (t₁ - t₂) (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  · rfl
  · fin_cases i <;> simp [mkVec3]

private lemma mkVec2_eq_linComb (t x y : ℝ) :
    mkVec2 t x y = t • mkVec2 1 0 0 + x • mkVec2 0 1 0 + y • mkVec2 0 0 1 := by
  simp only [smul_mkVec2, add_mkVec2]
  congr 1 <;> ring

private lemma mkVec3_eq_linComb (t x y z : ℝ) :
    mkVec3 t x y z =
      t • mkVec3 1 0 0 0 + x • mkVec3 0 1 0 0 +
        y • mkVec3 0 0 1 0 + z • mkVec3 0 0 0 1 := by
  simp only [smul_mkVec3, add_mkVec3]
  congr 1 <;> ring

private lemma hasDerivAt_mkVec2 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' s : ℝ}
    (h₀ : HasDerivAt f₀ f₀' s) (h₁ : HasDerivAt f₁ f₁' s) (h₂ : HasDerivAt f₂ f₂' s) :
    HasDerivAt (fun u ↦ mkVec2 (f₀ u) (f₁ u) (f₂ u)) (mkVec2 f₀' f₁' f₂') s := by
  have heq : (fun u ↦ mkVec2 (f₀ u) (f₁ u) (f₂ u)) =
      fun u ↦ f₀ u • mkVec2 1 0 0 + f₁ u • mkVec2 0 1 0 + f₂ u • mkVec2 0 0 1 :=
    funext fun u ↦ mkVec2_eq_linComb (f₀ u) (f₁ u) (f₂ u)
  rw [heq, mkVec2_eq_linComb f₀' f₁' f₂']
  exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)

private lemma hasDerivAt_mkVec3 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {f₀' f₁' f₂' f₃' s : ℝ}
    (h₀ : HasDerivAt f₀ f₀' s) (h₁ : HasDerivAt f₁ f₁' s)
    (h₂ : HasDerivAt f₂ f₂' s) (h₃ : HasDerivAt f₃ f₃' s) :
    HasDerivAt (fun u ↦ mkVec3 (f₀ u) (f₁ u) (f₂ u) (f₃ u))
      (mkVec3 f₀' f₁' f₂' f₃') s := by
  have heq : (fun u ↦ mkVec3 (f₀ u) (f₁ u) (f₂ u) (f₃ u)) =
      fun u ↦ f₀ u • mkVec3 1 0 0 0 + f₁ u • mkVec3 0 1 0 0 +
        f₂ u • mkVec3 0 0 1 0 + f₃ u • mkVec3 0 0 0 1 :=
    funext fun u ↦ mkVec3_eq_linComb (f₀ u) (f₁ u) (f₂ u) (f₃ u)
  rw [heq, mkVec3_eq_linComb f₀' f₁' f₂' f₃']
  exact (((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add (h₃.smul_const _)

private lemma hasDerivAt_sinh_mul (a s : ℝ) :
    HasDerivAt (fun u ↦ Real.sinh (a * u)) (a * Real.cosh (a * s)) s := by
  have h := (Real.hasDerivAt_sinh (a * s)).comp s ((hasDerivAt_id s).const_mul a)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_cosh_mul (a s : ℝ) :
    HasDerivAt (fun u ↦ Real.cosh (a * u)) (a * Real.sinh (a * s)) s := by
  have h := (Real.hasDerivAt_cosh (a * s)).comp s ((hasDerivAt_id s).const_mul a)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a s : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (a * u)) (a * Real.cos (a * s)) s := by
  have h := (Real.hasDerivAt_sin (a * s)).comp s ((hasDerivAt_id s).const_mul a)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (a s : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (a * u)) (-(a * Real.sin (a * s))) s := by
  have h := (Real.hasDerivAt_cos (a * s)).comp s ((hasDerivAt_id s).const_mul a)
  exact h.congr_deriv (by ring)

end CoordHelpers

/-! ### Curve A: Spacelike $g$-Rectifying Curve in $L^4$ (Theorems 1 & 2) -/

section CurveA

private noncomputable def I_A : Set ℝ := Ioo (0 : ℝ) (1 / 20)

private noncomputable def bA : ℝ := Real.sqrt 2

private noncomputable def cA : ℝ := Real.sqrt 3

private lemma bA_sq : bA ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma cA_sq : cA ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma bA_pos : 0 < bA := Real.sqrt_pos.mpr (by norm_num)

private lemma cA_pos : 0 < cA := Real.sqrt_pos.mpr (by norm_num)

private lemma cA_gt_one : 1 < cA := by
  have h : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private noncomputable def ξA (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (Real.sinh s) (Real.cosh s) (bA * Real.cos s) (bA * Real.sin s)

private noncomputable def TA (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (Real.cosh s) (Real.sinh s) (-bA * Real.sin s) (bA * Real.cos s)

private noncomputable def NA (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (Real.sinh s / cA) (Real.cosh s / cA)
    (-(bA / cA) * Real.cos s) (-(bA / cA) * Real.sin s)

private noncomputable def B0A (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (bA * Real.cosh s) (bA * Real.sinh s) (-Real.sin s) (Real.cos s)

private noncomputable def B1A (s : ℝ) : LorentzSpace 3 :=
  mkVec3 ((bA / cA) * Real.sinh s) ((bA / cA) * Real.cosh s)
    (Real.cos s / cA) (Real.sin s / cA)

private noncomputable def BA : Fin 2 → ℝ → LorentzSpace 3
  | ⟨0, _⟩ => B0A
  | ⟨1, _⟩ => B1A

private def sigBA : Fin 2 → ℝ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1

private lemma hasDerivAt_ξA (s : ℝ) : HasDerivAt ξA (TA s) s := by
  refine (hasDerivAt_mkVec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s)
    ((Real.hasDerivAt_cos s).const_mul bA)
    ((Real.hasDerivAt_sin s).const_mul bA)).congr_deriv ?_
  unfold TA
  congr 1; ring

private lemma hasDerivAt_TA (s : ℝ) : HasDerivAt TA (cA • NA s) s := by
  refine (hasDerivAt_mkVec3 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s)
    ((Real.hasDerivAt_sin s).const_mul (-bA))
    ((Real.hasDerivAt_cos s).const_mul bA)).congr_deriv ?_
  have hc : cA ≠ 0 := cA_pos.ne'
  unfold NA
  rw [smul_mkVec3]
  congr 1 <;> field_simp [hc]

private lemma hasDerivAt_NA (s : ℝ) :
    HasDerivAt NA ((-1 * cA) • TA s + (2 * bA / cA) • B0A s) s := by
  refine (hasDerivAt_mkVec3 ((Real.hasDerivAt_sinh s).div_const cA)
    ((Real.hasDerivAt_cosh s).div_const cA)
    ((Real.hasDerivAt_cos s).const_mul (-(bA / cA)))
    ((Real.hasDerivAt_sin s).const_mul (-(bA / cA)))).congr_deriv ?_
  have hc : cA ≠ 0 := cA_pos.ne'
  have hb2 := bA_sq
  have hc2 := cA_sq
  unfold TA B0A
  simp only [smul_mkVec3, add_mkVec3]
  congr 1 <;> (field_simp [hc]; ring_nf; simp only [hb2, hc2]; ring)

private lemma hasDerivAt_B0A (s : ℝ) :
    HasDerivAt B0A ((-1 * -1 * (2 * bA / cA)) • NA s + (1 / cA) • B1A s) s := by
  refine (hasDerivAt_mkVec3 ((Real.hasDerivAt_cosh s).const_mul bA)
    ((Real.hasDerivAt_sinh s).const_mul bA)
    (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)).congr_deriv ?_
  have hc : cA ≠ 0 := cA_pos.ne'
  have hb2 := bA_sq
  have hc2 := cA_sq
  unfold NA B1A
  simp only [smul_mkVec3, add_mkVec3]
  congr 1
  all_goals (field_simp [hc]; ring_nf; simp only [hb2, hc2])
  all_goals ring

private lemma hasDerivAt_B1A (s : ℝ) :
    HasDerivAt B1A ((- -1 * 1 * (1 / cA)) • B0A s + 0) s := by
  refine (hasDerivAt_mkVec3 ((Real.hasDerivAt_sinh s).const_mul (bA / cA))
    ((Real.hasDerivAt_cosh s).const_mul (bA / cA))
    ((Real.hasDerivAt_cos s).div_const cA)
    ((Real.hasDerivAt_sin s).div_const cA)).congr_deriv ?_
  have hc : cA ≠ 0 := cA_pos.ne'
  unfold B0A
  rw [add_zero, smul_mkVec3]
  congr 1 <;> field_simp [hc]

private noncomputable def frameA : SpacelikeFrenetFrame 2 I_A ξA where
  hr := by omega
  T := TA
  N := NA
  B := BA
  sigN := 1
  sigB := sigBA
  kappa1 := fun _ ↦ cA
  kappa2 := fun _ ↦ 2 * bA / cA
  kappaB := fun _ _ ↦ 1 / cA
  unit_speed s _ := by
    refine ⟨hasDerivAt_ξA s, ?_⟩
    rw [TA, lorentzForm_mkVec3]
    nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.sin_sq_add_cos_sq s, bA_sq]
  sigN_sq := by norm_num
  sigB_sq i := by fin_cases i <;> norm_num [sigBA]
  kappa1_ne _ _ := cA_pos.ne'
  kappa2_ne _ _ := div_ne_zero (mul_ne_zero (by norm_num) bA_pos.ne') cA_pos.ne'
  kappaB_ne _ _ _ := one_div_ne_zero cA_pos.ne'
  norm_N s _ := by
    have hc : cA ≠ 0 := cA_pos.ne'
    rw [NA, lorentzForm_mkVec3]
    field_simp [hc]
    nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.sin_sq_add_cos_sq s, bA_sq, cA_sq]
  norm_B i s _ := by
    have hc : cA ≠ 0 := cA_pos.ne'
    fin_cases i
    · rw [BA, B0A, sigBA, lorentzForm_mkVec3]
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.sin_sq_add_cos_sq s, bA_sq]
    · rw [BA, B1A, sigBA, lorentzForm_mkVec3]
      field_simp [hc]
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.sin_sq_add_cos_sq s, bA_sq, cA_sq]
  ortho_TN s _ := by
    rw [TA, NA, lorentzForm_mkVec3]
    ring
  ortho_TB i s _ := by
    fin_cases i
    · rw [TA, BA, B0A, lorentzForm_mkVec3]
      linear_combination -bA * Real.cosh_sq_sub_sinh_sq s + bA * Real.sin_sq_add_cos_sq s
    · rw [TA, BA, B1A, lorentzForm_mkVec3]
      ring
  ortho_NB i s _ := by
    fin_cases i
    · rw [NA, BA, B0A, lorentzForm_mkVec3]
      ring
    · have hc : cA ≠ 0 := cA_pos.ne'
      rw [NA, BA, B1A, lorentzForm_mkVec3]
      field_simp [hc]
      linear_combination bA * Real.cosh_sq_sub_sinh_sq s - bA * Real.sin_sq_add_cos_sq s
  ortho_BB {i j} hij s _ := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp only [BA, B0A, B1A]; rw [lorentzForm_mkVec3]; ring
    · dsimp only [BA, B0A, B1A]; rw [lorentzForm_mkVec3]; ring
    · exact absurd rfl hij
  deriv_T s _ := hasDerivAt_TA s
  deriv_N s _ := hasDerivAt_NA s
  deriv_B i s _ := by
    fin_cases i
    · simpa [BA, sigBA] using hasDerivAt_B0A s
    · simpa [BA, sigBA] using hasDerivAt_B1A s

private noncomputable def gA (s : ℝ) : ℝ :=
  -(2 * bA / (3 * cA)) * Real.sinh (s / cA)

private noncomputable def GA (s : ℝ) : ℝ :=
  -(2 * bA / 3) * Real.cosh (s / cA)

private noncomputable def ξgA (s : ℝ) : LorentzSpace 3 :=
  GA s • TA s + Real.cosh (s / cA) • B0A s - Real.sinh (s / cA) • B1A s

private lemma hasDerivAt_GA (s : ℝ) : HasDerivAt GA (gA s) s := by
  have hc : cA ≠ 0 := cA_pos.ne'
  have h1 : HasDerivAt (fun u ↦ u / cA) (1 / cA) s := (hasDerivAt_id s).div_const cA
  have h2 := ((Real.hasDerivAt_cosh (s / cA)).comp s h1).const_mul (-(2 * bA / 3))
  refine h2.congr_deriv ?_
  unfold gA
  field_simp [hc]

private lemma gA_ne_zero {s : ℝ} (hs : s ∈ I_A) : gA s ≠ 0 := by
  have hsh : 0 < Real.sinh (s / cA) := Real.sinh_pos_iff.mpr (div_pos hs.1 cA_pos)
  have hcoeff : 0 < 2 * bA / (3 * cA) := by positivity [bA_pos, cA_pos]
  unfold gA
  nlinarith

private lemma isGPos_A : IsGPositionField I_A ξA gA ξgA := by
  rw [isGPositionField_iff]
  intro s _
  have hc : cA ≠ 0 := cA_pos.ne'
  have hdiv : HasDerivAt (fun u ↦ u / cA) (1 / cA) s := (hasDerivAt_id' s).div_const cA
  have hch : HasDerivAt (fun u ↦ Real.cosh (u / cA)) (Real.sinh (s / cA) * (1 / cA)) s :=
    hdiv.cosh
  have hsh : HasDerivAt (fun u ↦ Real.sinh (u / cA)) (Real.cosh (s / cA) * (1 / cA)) s :=
    hdiv.sinh
  have hd1 := (hasDerivAt_GA s).smul (hasDerivAt_TA s)
  have hd2 := hch.smul (hasDerivAt_B0A s)
  have hd3 := hsh.smul (hasDerivAt_B1A s)
  have hsum := (hd1.add hd2).sub hd3
  rw [(hasDerivAt_ξA s).deriv]
  refine hsum.congr_deriv ?_
  have hcancel : GA s * cA + Real.cosh (s / cA) * (2 * bA / cA) = 0 := by
    unfold GA
    have hc2 := cA_sq
    field_simp [hc]
    ring_nf
    rw [hc2]
    ring
  simp only [add_zero, neg_mul, one_mul, neg_neg, smul_add, smul_smul]
  calc (GA s * cA) • NA s + gA s • TA s +
        ((Real.cosh (s / cA) * (2 * bA / cA)) • NA s +
          (Real.cosh (s / cA) * (1 / cA)) • B1A s +
          (Real.sinh (s / cA) * (1 / cA)) • B0A s) -
        ((Real.sinh (s / cA) * (1 / cA)) • B0A s +
          (Real.cosh (s / cA) * (1 / cA)) • B1A s)
      = gA s • TA s + (GA s * cA + Real.cosh (s / cA) * (2 * bA / cA)) • NA s := by
          rw [add_smul]
          abel
    _ = gA s • TA s := by rw [hcancel, zero_smul, add_zero]

private lemma isRect_A : IsSpacelikeGRectifying frameA ξgA := by
  rw [isSpacelikeGRectifying_iff]
  intro s hs
  have hTN := frameA.ortho_TN s hs
  have hNB0 := frameA.ortho_NB ⟨0, frameA.hr⟩ s hs
  have hNB1 := frameA.ortho_NB ⟨1, by omega⟩ s hs
  dsimp only [frameA, BA] at hTN hNB0 hNB1
  unfold ξgA
  simp only [frameA, map_sub, sub_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hTN, TauCeti.lorentzForm_comm (B0A s) (NA s), TauCeti.lorentzForm_comm (B1A s) (NA s),
    hNB0, hNB1, mul_zero, add_zero, sub_zero]

private lemma tang_A {s : ℝ} (hs : s ∈ I_A) :
    TauCeti.lorentzForm (ξgA s) (frameA.T s) = GA s := by
  have hTT := (frameA.unit_speed s hs).2
  have hTB0 := frameA.ortho_TB ⟨0, frameA.hr⟩ s hs
  have hTB1 := frameA.ortho_TB ⟨1, by omega⟩ s hs
  dsimp only [frameA, BA] at hTT hTB0 hTB1
  unfold ξgA
  simp only [frameA, map_sub, sub_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hTT, TauCeti.lorentzForm_comm (B0A s) (TA s), TauCeti.lorentzForm_comm (B1A s) (TA s),
    hTB0, hTB1, mul_one, mul_zero, add_zero, sub_zero]

private lemma normalPart_sqNorm_A {s : ℝ} (hs : s ∈ I_A) :
    TauCeti.lorentzForm (spacelikeNormalPart frameA ξgA s)
      (spacelikeNormalPart frameA ξgA s) = -(1 ^ 2) := by
  rw [spacelikeNormalPart_sqNorm frameA ξgA hs, Fin.sum_univ_two]
  have hTB0 := frameA.ortho_TB ⟨0, frameA.hr⟩ s hs
  have hTB1 := frameA.ortho_TB ⟨1, by omega⟩ s hs
  have hB00 := frameA.norm_B ⟨0, frameA.hr⟩ s hs
  have hB11 := frameA.norm_B ⟨1, by omega⟩ s hs
  have hB01 := frameA.ortho_BB (show (⟨0, frameA.hr⟩ : Fin 2) ≠ ⟨1, by omega⟩ by decide) s hs
  dsimp only [frameA, BA, sigBA] at hTB0 hTB1 hB00 hB11 hB01
  have hc0 : spacelikeBinormalCoord frameA ξgA 0 s = Real.cosh (s / cA) := by
    rw [spacelikeBinormalCoord_apply]
    dsimp only [frameA, BA, sigBA]
    unfold ξgA
    simp only [map_sub, sub_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      hTB0, hB00, TauCeti.lorentzForm_comm (B1A s) (B0A s), hB01]
    ring
  have hc1 : spacelikeBinormalCoord frameA ξgA 1 s = -Real.sinh (s / cA) := by
    rw [spacelikeBinormalCoord_apply]
    dsimp only [frameA, BA, sigBA]
    unfold ξgA
    simp only [map_sub, sub_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      hTB1, hB11, hB01]
    ring
  rw [hc0, hc1]
  dsimp only [frameA, sigBA]
  nlinarith [Real.cosh_sq_sub_sinh_sq (s / cA)]

private lemma exp_le_inv_one_sub {x : ℝ} (hx1 : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := by linarith
  have hle : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - x)⁻¹ := inv_anti₀ hpos hle

private lemma cosh_lt_twenty_nineteen {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 20) :
    Real.cosh x < 20 / 19 := by
  have hexp_le : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  have hcosh_le : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    linarith
  have hinv_lt : (1 - x)⁻¹ < (20 : ℝ) / 19 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  exact lt_of_le_of_lt (hcosh_le.trans (exp_le_inv_one_sub (by linarith))) hinv_lt

private lemma sinh_lt_tenth {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 20) :
    Real.sinh x < 1 / 10 := by
  have hexp_hi : Real.exp x < 20 / 19 :=
    lt_of_le_of_lt (exp_le_inv_one_sub (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith)
  have hexp_lo : 19 / 20 < Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.sinh_eq]
  linarith

private lemma abs_GA_lt_one {s : ℝ} (hs : s ∈ I_A) : |GA s| < 1 := by
  have hsc0 : 0 < s / cA := div_pos hs.1 cA_pos
  have hsc1 : s / cA < 1 / 20 := by
    have hlt : s / cA < s := div_lt_self hs.1 cA_gt_one
    linarith [hs.2]
  have hch_lt := cosh_lt_twenty_nineteen hsc0 hsc1
  have hch_pos : 0 < Real.cosh (s / cA) := Real.cosh_pos _
  have hneg : GA s < 0 := by
    unfold GA
    have : 0 < 2 * bA / 3 := by positivity [bA_pos]
    nlinarith
  rw [abs_of_neg hneg]
  have h40 : 40 * bA < 57 := by
    nlinarith [bA_sq, bA_pos]
  unfold GA
  nlinarith [bA_pos]

private lemma time_pos_A {s : ℝ} (hs : s ∈ I_A) : 0 < (ξgA s).1 := by
  have hsc0 : 0 < s / cA := div_pos hs.1 cA_pos
  have hsc1 : s / cA < 1 / 20 := by
    have hlt : s / cA < s := div_lt_self hs.1 cA_gt_one
    linarith [hs.2]
  have hsh_s_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs.1
  have hsh_sc_pos : 0 < Real.sinh (s / cA) := Real.sinh_pos_iff.mpr hsc0
  have hsh_s_lt : Real.sinh s < 1 / 10 := sinh_lt_tenth hs.1 hs.2
  have hsh_sc_lt : Real.sinh (s / cA) < 1 / 10 := sinh_lt_tenth hsc0 hsc1
  have hch_s : 1 ≤ Real.cosh s := Real.one_le_cosh s
  have hch_sc : 1 ≤ Real.cosh (s / cA) := Real.one_le_cosh (s / cA)
  have hprod_ch : 1 ≤ Real.cosh (s / cA) * Real.cosh s := by nlinarith
  have hprod_sh : Real.sinh (s / cA) * Real.sinh s < 1 / 100 := by nlinarith
  have hbc_lt : bA / cA < bA := div_lt_self bA_pos cA_gt_one
  have hfst : (ξgA s).1 =
      (bA / 3) * (Real.cosh (s / cA) * Real.cosh s) -
        (bA / cA) * (Real.sinh (s / cA) * Real.sinh s) := by
    simp only [ξgA, GA, TA, B0A, B1A, mkVec3, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul]
    ring
  rw [hfst]
  have h1 : bA / 3 ≤ bA / 3 * (Real.cosh (s / cA) * Real.cosh s) := by
    have : 0 ≤ bA / 3 := by positivity [bA_pos]
    nlinarith
  have h2 : bA / cA * (Real.sinh (s / cA) * Real.sinh s) < bA / 100 := by
    have hbc_pos : 0 < bA / cA := div_pos bA_pos cA_pos
    have hsh_pos : 0 < Real.sinh (s / cA) * Real.sinh s := mul_pos hsh_sc_pos hsh_s_pos
    calc bA / cA * (Real.sinh (s / cA) * Real.sinh s)
        < bA * (1 / 100) := mul_lt_mul'' hbc_lt hprod_sh hbc_pos.le hsh_pos.le
      _ = bA / 100 := by ring
  linarith [bA_pos]

/-- Joint non-vacuity witness for Theorems 1 and 2: there exists a unit-speed spacelike
$g$-rectifying curve in $L^4$ with nowhere-vanishing curvatures and nowhere-vanishing $g$ on an
open convex interval satisfying every hypothesis of both `theorem1_spacelike_gRectifying` and
`theorem2_spacelike_gRectifying_hyperboloid`. -/
theorem spacelikeGRectifying_and_hyperboloid_nonvacuous :
    ∃ (I : Set ℝ) (ξ : ℝ → LorentzSpace 3) (F : SpacelikeFrenetFrame 2 I ξ)
      (g G : ℝ → ℝ) (ξg : ℝ → LorentzSpace 3) (c s₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ (∀ s ∈ I, g s ≠ 0) ∧
      IsGPositionField I ξ g ξg ∧ IsSpacelikeGRectifying F ξg ∧
      (∀ s ∈ I, HasDerivAt G (g s) s) ∧ s₀ ∈ I ∧
      G s₀ = TauCeti.lorentzForm (ξg s₀) (F.T s₀) ∧
      0 < c ∧
      TauCeti.lorentzForm (spacelikeNormalPart F ξg s₀)
        (spacelikeNormalPart F ξg s₀) = -(c ^ 2) ∧
      (∀ s ∈ I, |G s| < c) ∧ (∀ s ∈ I, 0 < (ξg s).1) := by
  have hs₀ : (1 / 40 : ℝ) ∈ I_A := by constructor <;> norm_num
  exact ⟨I_A, ξA, frameA, gA, GA, ξgA, 1, 1 / 40,
    isOpen_Ioo, convex_Ioo _ _, fun _ hs ↦ gA_ne_zero hs,
    isGPos_A, isRect_A, fun s _ ↦ hasDerivAt_GA s, hs₀,
    (tang_A hs₀).symm, one_pos, normalPart_sqNorm_A hs₀,
    fun _ hs ↦ abs_GA_lt_one hs, fun _ hs ↦ time_pos_A hs⟩

/-- Counterexample refuting the literal sign in the square-norm formula of Theorem 1: under all
hypotheses of `theorem1_spacelike_gRectifying` with nowhere-vanishing $g$, there is no constant
$c \in \mathbb{R}$ such that $\langle \xi_g(s), \xi_g(s) \rangle = -G(s)^2 + c^2$ on $I$. -/
theorem counterexample_theorem1_sqNorm_sign :
    ∃ (I : Set ℝ) (ξ : ℝ → LorentzSpace 3) (F : SpacelikeFrenetFrame 2 I ξ)
      (g G : ℝ → ℝ) (ξg : ℝ → LorentzSpace 3) (s₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ (∀ s ∈ I, g s ≠ 0) ∧
      IsGPositionField I ξ g ξg ∧ IsSpacelikeGRectifying F ξg ∧
      (∀ s ∈ I, HasDerivAt G (g s) s) ∧ s₀ ∈ I ∧
      G s₀ = TauCeti.lorentzForm (ξg s₀) (F.T s₀) ∧
      ¬ ∃ c : ℝ, ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (ξg s) = -(G s ^ 2) + c ^ 2 := by
  have hs₀ : (1 / 40 : ℝ) ∈ I_A := by constructor <;> norm_num
  refine ⟨I_A, ξA, frameA, gA, GA, ξgA, 1 / 40,
    isOpen_Ioo, convex_Ioo _ _, fun _ hs ↦ gA_ne_zero hs,
    isGPos_A, isRect_A, fun s _ ↦ hasDerivAt_GA s, hs₀, (tang_A hs₀).symm, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨C, hC⟩ := theorem1_spacelike_gRectifying frameA isOpen_Ioo (convex_Ioo _ _)
    isGPos_A isRect_A (fun s _ ↦ hasDerivAt_GA s) hs₀ (tang_A hs₀).symm
  have hs₁ : (1 / 50 : ℝ) ∈ I_A := by constructor <;> norm_num
  have h1 := (hC (1 / 50) hs₁).1
  have h2 := (hC (1 / 40) hs₀).1
  have h1' := hc (1 / 50) hs₁
  have h2' := hc (1 / 40) hs₀
  have hGsq_eq : GA (1 / 50) ^ 2 = GA (1 / 40) ^ 2 := by linarith
  have hlt : (1 / 50 : ℝ) / cA < (1 / 40 : ℝ) / cA :=
    div_lt_div_of_pos_right (by norm_num) cA_pos
  have hch_lt : Real.cosh ((1 / 50 : ℝ) / cA) < Real.cosh ((1 / 40 : ℝ) / cA) := by
    have hpos1 : 0 ≤ (1 / 50 : ℝ) / cA := div_nonneg (by norm_num) cA_pos.le
    rw [Real.cosh_lt_cosh, abs_of_nonneg hpos1, abs_of_nonneg (hpos1.trans hlt.le)]
    exact hlt
  have hch_pos : 0 < Real.cosh ((1 / 50 : ℝ) / cA) := Real.cosh_pos _
  have hGA_lt : GA (1 / 50) ^ 2 < GA (1 / 40) ^ 2 := by
    unfold GA
    have hsq : (-(2 * bA / 3)) ^ 2 = 8 / 9 := by nlinarith [bA_sq]
    have hpow : ∀ x : ℝ, (-(2 * bA / 3) * x) ^ 2 = (8 / 9) * x ^ 2 := fun x ↦ by
      calc (-(2 * bA / 3) * x) ^ 2 = (-(2 * bA / 3)) ^ 2 * x ^ 2 := mul_pow _ _ 2
        _ = (8 / 9) * x ^ 2 := by rw [hsq]
    rw [hpow, hpow]
    nlinarith
  linarith

/-- Counterexample refuting both the literal speed law and the literal cosine hyperboloid
parametrization of Theorem 2: under all hypotheses of `theorem2_spacelike_gRectifying_hyperboloid`
with nowhere-vanishing $g$, the normalized hyperboloid curve fails the Euclidean-type speed formula
and its arcsin reparametrization is not unit-speed, and no unit-speed curve in hyperbolic space
realizes the literal cosine representation. -/
theorem counterexample_theorem2_speed_and_cosine :
    ∃ (I : Set ℝ) (ξ : ℝ → LorentzSpace 3) (F : SpacelikeFrenetFrame 2 I ξ)
      (g G : ℝ → ℝ) (ξg : ℝ → LorentzSpace 3) (c s₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ (∀ s ∈ I, g s ≠ 0) ∧
      IsGPositionField I ξ g ξg ∧ IsSpacelikeGRectifying F ξg ∧
      (∀ s ∈ I, HasDerivAt G (g s) s) ∧ s₀ ∈ I ∧
      G s₀ = TauCeti.lorentzForm (ξg s₀) (F.T s₀) ∧
      0 < c ∧
      TauCeti.lorentzForm (spacelikeNormalPart F ξg s₀)
        (spacelikeNormalPart F ξg s₀) = -(c ^ 2) ∧
      (∀ s ∈ I, |G s| < c) ∧ (∀ s ∈ I, 0 < (ξg s).1) ∧
      (∃ s ∈ I, ∀ ζ' : LorentzSpace 3,
        HasDerivAt (fun u ↦ (1 / Real.sqrt (c ^ 2 - G u ^ 2)) • ξg u) ζ' s →
        TauCeti.lorentzForm ζ' ζ' ≠ (g s / Real.sqrt (c ^ 2 - G s ^ 2)) ^ 2) ∧
      (∃ s ∈ I, ∀ ζ' : LorentzSpace 3,
        HasDerivAt (fun u ↦ (1 / Real.sqrt (c ^ 2 - G u ^ 2)) • ξg u) ζ' s →
        TauCeti.lorentzForm ζ' ζ' ≠
          deriv (fun u ↦ Real.arcsin (G u / c) - Real.arcsin (G s₀ / c)) s ^ 2) ∧
      (¬ ∃ (ζ : ℝ → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))) (t : ℝ → ℝ) (α : ℝ),
        (∀ s ∈ I, ∃ t' : ℝ, HasDerivAt t t' s) ∧
        (∀ s ∈ I, ∃ ζ' : LorentzSpace 3,
          HasDerivAt (fun v ↦ (ζ v : LorentzSpace 3)) ζ' (t s) ∧
          TauCeti.lorentzForm ζ' ζ' = 1) ∧
        ∀ s ∈ I, ξg s = (c * Real.cos (t s + α)) • (ζ (t s) : LorentzSpace 3)) := by
  have hs₀ : (1 / 40 : ℝ) ∈ I_A := by constructor <;> norm_num
  have hthm := theorem2_spacelike_gRectifying_hyperboloid frameA isOpen_Ioo (convex_Ioo _ _)
    isGPos_A isRect_A (fun s _ ↦ hasDerivAt_GA s) hs₀ (tang_A hs₀).symm
    one_pos (normalPart_sqNorm_A hs₀) (fun _ hs ↦ abs_GA_lt_one hs)
    (fun _ hs ↦ time_pos_A hs) (1 / 40) hs₀
  obtain ⟨_, _, ⟨ζ₀', hζ₀_deriv, _, hζ₀_sq⟩, _⟩ := hthm
  have hab : |GA (1 / 40)| < 1 := abs_GA_lt_one hs₀
  have hpos : 0 < 1 ^ 2 - GA (1 / 40) ^ 2 := by
    have hlt := abs_lt.mp hab
    nlinarith [hlt.1, hlt.2]
  have hGsq_ge : 8 / 9 ≤ GA (1 / 40) ^ 2 := by
    unfold GA
    have hch : 1 ≤ Real.cosh ((1 / 40 : ℝ) / cA) := Real.one_le_cosh _
    have hsq : (-(2 * bA / 3)) ^ 2 = 8 / 9 := by nlinarith [bA_sq]
    have hmul : (-(2 * bA / 3) * Real.cosh ((1 / 40 : ℝ) / cA)) ^ 2 =
        (8 / 9) * Real.cosh ((1 / 40 : ℝ) / cA) ^ 2 := by
      rw [mul_pow, hsq]
    rw [hmul]
    nlinarith
  have hspeed_ne :
      TauCeti.lorentzForm ζ₀' ζ₀' ≠ (gA (1 / 40) / Real.sqrt (1 ^ 2 - GA (1 / 40) ^ 2)) ^ 2 := by
    rw [hζ₀_sq]
    intro heq
    rw [div_pow, div_pow, Real.sq_sqrt hpos.le, one_mul] at heq
    have hg_sq : 0 < gA (1 / 40) ^ 2 := sq_pos_of_ne_zero (gA_ne_zero hs₀)
    have hden_ne : 1 - GA (1 / 40) ^ 2 ≠ 0 := by linarith
    simp only [one_pow] at heq
    have hmul : gA (1 / 40) ^ 2 = gA (1 / 40) ^ 2 * (1 - GA (1 / 40) ^ 2) := by
      have h := congrArg (fun x ↦ x * (1 - GA (1 / 40) ^ 2) ^ 2) heq
      field_simp [hden_ne] at h
      linarith
    nlinarith
  have harcsin_deriv :
      deriv (fun u ↦ Real.arcsin (GA u / 1) - Real.arcsin (GA (1 / 40) / 1)) (1 / 40) =
        gA (1 / 40) / Real.sqrt (1 ^ 2 - GA (1 / 40) ^ 2) := by
    have hG_div : HasDerivAt (fun u ↦ GA u / 1) (gA (1 / 40)) (1 / 40) := by
      simpa only [div_one] using hasDerivAt_GA (1 / 40)
    have hlt := abs_lt.mp hab
    have h1 : GA (1 / 40) / 1 ≠ -1 := by linarith [hlt.1]
    have h2 : GA (1 / 40) / 1 ≠ 1 := by linarith [hlt.2]
    have hd : HasDerivAt (fun u ↦ Real.arcsin (GA u / 1) - Real.arcsin (GA (1 / 40) / 1))
        (1 / Real.sqrt (1 - (GA (1 / 40) / 1) ^ 2) * gA (1 / 40)) (1 / 40) :=
      ((Real.hasDerivAt_arcsin h1 h2).comp (1 / 40) hG_div).sub_const _
    rw [hd.deriv]
    simp only [div_one, one_pow]
    ring
  refine ⟨I_A, ξA, frameA, gA, GA, ξgA, 1, 1 / 40,
    isOpen_Ioo, convex_Ioo _ _, fun _ hs ↦ gA_ne_zero hs,
    isGPos_A, isRect_A, fun s _ ↦ hasDerivAt_GA s, hs₀, (tang_A hs₀).symm,
    one_pos, normalPart_sqNorm_A hs₀,
    fun _ hs ↦ abs_GA_lt_one hs, fun _ hs ↦ time_pos_A hs, ?_, ?_, ?_⟩
  · refine ⟨1 / 40, hs₀, fun ζ' hζ' ↦ ?_⟩
    rw [hζ'.unique hζ₀_deriv]
    exact hspeed_ne
  · refine ⟨1 / 40, hs₀, fun ζ' hζ' ↦ ?_⟩
    rw [hζ'.unique hζ₀_deriv, harcsin_deriv]
    exact hspeed_ne
  · rintro ⟨ζ, t, α, ht, hζ, hrepr⟩
    obtain ⟨t', ht'⟩ := ht (1 / 40) hs₀
    obtain ⟨ζ', hζ', hζ'_sq⟩ := hζ (1 / 40) hs₀
    have hcos_deriv : HasDerivAt (fun u ↦ 1 * Real.cos (t u + α))
        (-(Real.sin (t (1 / 40) + α) * t')) (1 / 40) := by
      have h1 := ((Real.hasDerivAt_cos (t (1 / 40) + α)).comp (1 / 40)
        (ht'.add_const α)).const_mul (1 : ℝ)
      exact h1.congr_deriv (by ring)
    have hcomp : HasDerivAt (fun u ↦ (ζ (t u) : LorentzSpace 3)) (t' • ζ') (1 / 40) :=
      hζ'.scomp (1 / 40) ht'
    have hprod := hcos_deriv.smul hcomp
    have hderiv_repr : HasDerivAt ξgA
        ((1 * Real.cos (t (1 / 40) + α)) • (t' • ζ') +
          (-(Real.sin (t (1 / 40) + α) * t')) • (ζ (t (1 / 40)) : LorentzSpace 3)) (1 / 40) :=
      hprod.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs₀) fun u hu ↦ hrepr u hu)
    have hvel := (gPositionField_hasDerivAt_T frameA isGPos_A hs₀).unique hderiv_repr
    have hsq_vel : TauCeti.lorentzForm (gA (1 / 40) • frameA.T (1 / 40))
        (gA (1 / 40) • frameA.T (1 / 40)) =
        TauCeti.lorentzForm
          ((1 * Real.cos (t (1 / 40) + α)) • (t' • ζ') +
            (-(Real.sin (t (1 / 40) + α) * t')) • (ζ (t (1 / 40)) : LorentzSpace 3))
          ((1 * Real.cos (t (1 / 40) + α)) • (t' • ζ') +
            (-(Real.sin (t (1 / 40) + α) * t')) • (ζ (t (1 / 40)) : LorentzSpace 3)) := by
      rw [hvel]
    have hortho := hyperboloid_hasDerivAt_ortho hζ'
    have hlor := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (ζ (t (1 / 40)))
    simp only [smul_smul, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      (frameA.unit_speed (1 / 40) hs₀).2, hortho, hlor, hζ'_sq,
      TauCeti.lorentzForm_comm (ζ (t (1 / 40)) : LorentzSpace 3) ζ'] at hsq_vel
    have hsq_pos : TauCeti.lorentzForm (ξgA (1 / 40)) (ξgA (1 / 40)) = GA (1 / 40) ^ 2 - 1 := by
      obtain ⟨C, hC⟩ := theorem1_spacelike_gRectifying frameA isOpen_Ioo (convex_Ioo _ _)
        isGPos_A isRect_A (fun s _ ↦ hasDerivAt_GA s) hs₀ (tang_A hs₀).symm
      have hC_eq : C = -1 := by linarith [(hC (1 / 40) hs₀).2.2.1, normalPart_sqNorm_A hs₀]
      linarith [(hC (1 / 40) hs₀).1]
    have hcos_sq : Real.cos (t (1 / 40) + α) ^ 2 = 1 - GA (1 / 40) ^ 2 := by
      have h := congrArg (fun v ↦ TauCeti.lorentzForm v v) (hrepr (1 / 40) hs₀)
      simp only [map_smul, smul_apply, smul_eq_mul, hlor] at h
      nlinarith [hsq_pos]
    have hsin_sq : Real.sin (t (1 / 40) + α) ^ 2 = GA (1 / 40) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (t (1 / 40) + α), hcos_sq]
    have hg_pos : 0 < gA (1 / 40) ^ 2 := sq_pos_of_ne_zero (gA_ne_zero hs₀)
    have hsign : Real.cos (t (1 / 40) + α) ^ 2 - Real.sin (t (1 / 40) + α) ^ 2 < 0 := by
      linarith [hcos_sq, hsin_sq, hGsq_ge]
    nlinarith [sq_nonneg t']

end CurveA

/-! ### Curve B: Null $g$-Rectifying Rational Helix in $L^4$ (Theorem 3) -/

section CurveB

private def I_B : Set ℝ := Ioi (0 : ℝ)

private noncomputable def ξB (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (Real.sinh (3 * s) / 15) (Real.cosh (3 * s) / 15)
    (Real.cos (4 * s) / 20) (Real.sin (4 * s) / 20)

private noncomputable def TB (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (Real.cosh (3 * s) / 5) (Real.sinh (3 * s) / 5)
    (-Real.sin (4 * s) / 5) (Real.cos (4 * s) / 5)

private noncomputable def NB (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (3 * Real.sinh (3 * s) / 5) (3 * Real.cosh (3 * s) / 5)
    (-4 * Real.cos (4 * s) / 5) (-4 * Real.sin (4 * s) / 5)

private noncomputable def B0B (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (-5 * Real.cosh (3 * s) / 2) (-5 * Real.sinh (3 * s) / 2)
    (-5 * Real.sin (4 * s) / 2) (5 * Real.cos (4 * s) / 2)

private noncomputable def B1B (s : ℝ) : LorentzSpace 3 :=
  mkVec3 (-4 * Real.sinh (3 * s) / 5) (-4 * Real.cosh (3 * s) / 5)
    (-3 * Real.cos (4 * s) / 5) (-3 * Real.sin (4 * s) / 5)

private noncomputable def BB : Fin 2 → ℝ → LorentzSpace 3
  | ⟨0, _⟩ => B0B
  | ⟨1, _⟩ => B1B

private lemma hasDerivAt_ξB (s : ℝ) : HasDerivAt ξB (TB s) s := by
  refine (hasDerivAt_mkVec3 ((hasDerivAt_sinh_mul 3 s).div_const 15)
    ((hasDerivAt_cosh_mul 3 s).div_const 15)
    ((hasDerivAt_cos_mul 4 s).div_const 20)
    ((hasDerivAt_sin_mul 4 s).div_const 20)).congr_deriv ?_
  unfold TB
  congr 1 <;> ring

private lemma hasDerivAt_TB (s : ℝ) : HasDerivAt TB (NB s) s := by
  refine (hasDerivAt_mkVec3 ((hasDerivAt_cosh_mul 3 s).div_const 5)
    ((hasDerivAt_sinh_mul 3 s).div_const 5)
    ((hasDerivAt_sin_mul 4 s).neg.div_const 5)
    ((hasDerivAt_cos_mul 4 s).div_const 5)).congr_deriv ?_
  unfold NB
  congr 1 <;> ring

private lemma hasDerivAt_NB (s : ℝ) :
    HasDerivAt NB ((-7 / 2 : ℝ) • TB s - B0B s) s := by
  refine (hasDerivAt_mkVec3 (((hasDerivAt_sinh_mul 3 s).const_mul 3).div_const 5)
    (((hasDerivAt_cosh_mul 3 s).const_mul 3).div_const 5)
    (((hasDerivAt_cos_mul 4 s).const_mul (-4)).div_const 5)
    (((hasDerivAt_sin_mul 4 s).const_mul (-4)).div_const 5)).congr_deriv ?_
  unfold TB B0B
  rw [smul_mkVec3, sub_mkVec3]
  congr 1 <;> ring

private lemma hasDerivAt_B0B (s : ℝ) :
    HasDerivAt B0B ((-(-7 / 2 : ℝ)) • NB s + (12 : ℝ) • B1B s) s := by
  refine (hasDerivAt_mkVec3 (((hasDerivAt_cosh_mul 3 s).const_mul (-5)).div_const 2)
    (((hasDerivAt_sinh_mul 3 s).const_mul (-5)).div_const 2)
    (((hasDerivAt_sin_mul 4 s).const_mul (-5)).div_const 2)
    (((hasDerivAt_cos_mul 4 s).const_mul 5).div_const 2)).congr_deriv ?_
  unfold NB B1B
  simp only [smul_mkVec3, add_mkVec3]
  congr 1 <;> ring

private lemma hasDerivAt_B1B (s : ℝ) :
    HasDerivAt B1B ((-12 : ℝ) • TB s + 0) s := by
  refine (hasDerivAt_mkVec3 (((hasDerivAt_sinh_mul 3 s).const_mul (-4)).div_const 5)
    (((hasDerivAt_cosh_mul 3 s).const_mul (-4)).div_const 5)
    (((hasDerivAt_cos_mul 4 s).const_mul (-3)).div_const 5)
    (((hasDerivAt_sin_mul 4 s).const_mul (-3)).div_const 5)).congr_deriv ?_
  unfold TB
  rw [add_zero, smul_mkVec3]
  congr 1 <;> ring

private noncomputable def frameB : NullFrenetFrame 2 I_B ξB where
  hr := by omega
  T := TB
  N := NB
  B := BB
  kappa1 := fun _ ↦ -7 / 2
  kappa2 := fun _ ↦ 12
  kappaB := Fin.elim0
  null_speed s _ := by
    refine ⟨hasDerivAt_ξB s, ?_, ?_⟩
    · rw [TB, lorentzForm_mkVec3]
      nlinarith [Real.cosh_sq_sub_sinh_sq (3 * s), Real.sin_sq_add_cos_sq (4 * s)]
    · intro h0
      have hfst : (TB s).1 = 0 := congrArg Prod.fst h0
      simp only [TB, mkVec3] at hfst
      linarith [Real.cosh_pos (3 * s)]
  kappa1_ne _ _ := by norm_num
  kappa2_ne _ _ := by norm_num
  kappaB_ne j := j.elim0
  norm_B0 s _ := by
    rw [BB, B0B, lorentzForm_mkVec3]
    nlinarith [Real.cosh_sq_sub_sinh_sq (3 * s), Real.sin_sq_add_cos_sq (4 * s)]
  inner_TB0 s _ := by
    rw [TB, BB, B0B, lorentzForm_mkVec3]
    nlinarith [Real.cosh_sq_sub_sinh_sq (3 * s), Real.sin_sq_add_cos_sq (4 * s)]
  norm_N s _ := by
    rw [NB, lorentzForm_mkVec3]
    nlinarith [Real.cosh_sq_sub_sinh_sq (3 * s), Real.sin_sq_add_cos_sq (4 * s)]
  norm_B_succ i hi s _ := by
    fin_cases i
    · exact absurd rfl hi
    · rw [BB, B1B, lorentzForm_mkVec3]
      nlinarith [Real.cosh_sq_sub_sinh_sq (3 * s), Real.sin_sq_add_cos_sq (4 * s)]
  ortho_TN s _ := by
    rw [TB, NB, lorentzForm_mkVec3]
    ring
  ortho_TB_succ i hi s _ := by
    fin_cases i
    · exact absurd rfl hi
    · rw [TB, BB, B1B, lorentzForm_mkVec3]
      ring
  ortho_NB i s _ := by
    fin_cases i
    · rw [NB, BB, B0B, lorentzForm_mkVec3]; ring
    · rw [NB, BB, B1B, lorentzForm_mkVec3]
      nlinarith [Real.cosh_sq_sub_sinh_sq (3 * s), Real.sin_sq_add_cos_sq (4 * s)]
  ortho_BB {i j} hij s _ := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp only [BB, B0B, B1B]; rw [lorentzForm_mkVec3]; ring
    · dsimp only [BB, B0B, B1B]; rw [lorentzForm_mkVec3]; ring
    · exact absurd rfl hij
  deriv_T s _ := hasDerivAt_TB s
  deriv_N s _ := hasDerivAt_NB s
  deriv_B i s _ := by
    fin_cases i
    · simpa [BB] using hasDerivAt_B0B s
    · simpa [BB] using hasDerivAt_B1B s

private def gB (s : ℝ) : ℝ := 144 * s

private def GB (s : ℝ) : ℝ := 72 * s ^ 2

private noncomputable def ξgB (s : ℝ) : LorentzSpace 3 :=
  (-7 / 2 : ℝ) • TB s + B0B s + (-12 * s) • B1B s

private lemma hasDerivAt_GB (s : ℝ) : HasDerivAt GB (gB s) s := by
  have h := ((hasDerivAt_id s).pow 2).const_mul (72 : ℝ)
  refine h.congr_deriv ?_
  dsimp only [gB, id]
  ring

private lemma isGPos_B : IsGPositionField I_B ξB gB ξgB := by
  rw [isGPositionField_iff]
  intro s _
  have hd1 : HasDerivAt (fun u ↦ (-7 / 2 : ℝ) • TB u) ((-7 / 2 : ℝ) • NB s) s :=
    (hasDerivAt_TB s).const_smul (-7 / 2 : ℝ)
  have hd2 := hasDerivAt_B0B s
  have hd3 : HasDerivAt (fun u ↦ (-12 * u) • B1B u)
      ((-12 * s) • ((-12 : ℝ) • TB s + 0) + (-12 : ℝ) • B1B s) s := by
    have hl : HasDerivAt (fun u ↦ -12 * u) (-12 : ℝ) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-12 : ℝ)
    exact hl.smul (hasDerivAt_B1B s)
  rw [(hasDerivAt_ξB s).deriv]
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  simp only [add_zero, smul_smul]
  unfold gB
  have hcoeff : (-12 * s) * (-12 : ℝ) = 144 * s := by ring
  rw [hcoeff]
  have hN : (-7 / 2 : ℝ) • NB s + (-(-7 / 2 : ℝ)) • NB s = 0 := by
    rw [← add_smul]; norm_num
  have hB1 : (12 : ℝ) • B1B s + (-12 : ℝ) • B1B s = 0 := by
    rw [← add_smul]; norm_num
  calc (-7 / 2 : ℝ) • NB s + ((-(-7 / 2 : ℝ)) • NB s + (12 : ℝ) • B1B s) +
        ((144 * s) • TB s + (-12 : ℝ) • B1B s)
      = ((-7 / 2 : ℝ) • NB s + (-(-7 / 2 : ℝ)) • NB s) +
        ((12 : ℝ) • B1B s + (-12 : ℝ) • B1B s) + (144 * s) • TB s := by abel
    _ = (144 * s) • TB s := by rw [hN, hB1, zero_add, zero_add]

private lemma isRect_B : IsNullGRectifying frameB ξgB := by
  rw [isNullGRectifying_iff]
  intro s hs
  have hTN := frameB.ortho_TN s hs
  have hNB0 := frameB.ortho_NB ⟨0, frameB.hr⟩ s hs
  have hNB1 := frameB.ortho_NB ⟨1, by omega⟩ s hs
  dsimp only [frameB, BB] at hTN hNB0 hNB1
  unfold ξgB
  simp only [frameB, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hTN, TauCeti.lorentzForm_comm (B0B s) (NB s), TauCeti.lorentzForm_comm (B1B s) (NB s),
    hNB0, hNB1, mul_zero, add_zero]

private lemma inner_ξgB_T {s : ℝ} (hs : s ∈ I_B) :
    TauCeti.lorentzForm (ξgB s) (frameB.T s) = 1 := by
  have hTT := (frameB.null_speed s hs).2.1
  have hTB0 := frameB.inner_TB0 s hs
  have hTB1 := frameB.ortho_TB_succ ⟨1, by omega⟩ (by decide) s hs
  dsimp only [frameB, BB] at hTT hTB0 hTB1
  unfold ξgB
  simp only [frameB, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hTT, TauCeti.lorentzForm_comm (B0B s) (TB s), TauCeti.lorentzForm_comm (B1B s) (TB s),
    hTB0, hTB1]
  ring

private lemma inner_ξgB_B0 {s : ℝ} (hs : s ∈ I_B) :
    TauCeti.lorentzForm (ξgB s) (frameB.B ⟨0, frameB.hr⟩ s) = -7 / 2 := by
  have hTB0 := frameB.inner_TB0 s hs
  have hB00 := frameB.norm_B0 s hs
  have hB01 := frameB.ortho_BB (show (⟨0, frameB.hr⟩ : Fin 2) ≠ ⟨1, by omega⟩ by decide) s hs
  dsimp only [frameB, BB] at hTB0 hB00 hB01
  unfold ξgB
  simp only [frameB, BB, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hTB0, hB00, TauCeti.lorentzForm_comm (B1B s) (B0B s), hB01]
  ring

private lemma inner_ξgB_B1 {s : ℝ} (hs : s ∈ I_B) :
    TauCeti.lorentzForm (ξgB s) (frameB.B ⟨1, by omega⟩ s) = -12 * s := by
  have hTB1 := frameB.ortho_TB_succ ⟨1, by omega⟩ (by decide) s hs
  have hB11 := frameB.norm_B_succ ⟨1, by omega⟩ (by decide) s hs
  have hB01 := frameB.ortho_BB (show (⟨0, frameB.hr⟩ : Fin 2) ≠ ⟨1, by omega⟩ by decide) s hs
  dsimp only [frameB, BB] at hTB1 hB11 hB01
  unfold ξgB
  simp only [frameB, BB, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hTB1, hB11, hB01]
  ring

private lemma normalPart_sqNorm_B {s : ℝ} (hs : s ∈ I_B) :
    TauCeti.lorentzForm (nullNormalPart frameB ξgB s) (nullNormalPart frameB ξgB s) =
      144 * s ^ 2 := by
  rw [nullNormalPart_sqNorm frameB ξgB hs]
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ i.1 ≠ 0) = {⟨1, by omega⟩} := by
    ext i
    fin_cases i <;> simp
  rw [hfilt, Finset.sum_singleton,
    nullBinormalCoord_of_ne_zero frameB ξgB (by decide : (⟨1, by omega⟩ : Fin 2).1 ≠ 0) s,
    inner_ξgB_B1 hs]
  ring

private lemma sqNorm_B {s : ℝ} (hs : s ∈ I_B) :
    TauCeti.lorentzForm (ξgB s) (ξgB s) = -7 + 144 * s ^ 2 := by
  rw [nullGRectifying_sqNorm_eq_add_normalPart frameB isRect_B hs,
    nullTangentialCoord_apply, nullFirstBinormalCoord_apply,
    inner_ξgB_B0 hs, inner_ξgB_T hs, normalPart_sqNorm_B hs]
  ring

/-- Joint non-vacuity witness for Theorem 3: there exists a pseudo-arc-length null $g$-rectifying
curve in $L^4$ with nowhere-vanishing curvatures and nowhere-vanishing $g$ on an open convex
interval satisfying all hypotheses of `theorem3_null_gRectifying`. -/
theorem nullGRectifying_nonvacuous :
    ∃ (I : Set ℝ) (ξ : ℝ → LorentzSpace 3) (F : NullFrenetFrame 2 I ξ)
      (g G : ℝ → ℝ) (ξg : ℝ → LorentzSpace 3) (s₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ (∀ s ∈ I, g s ≠ 0) ∧
      IsGPositionField I ξ g ξg ∧ IsNullGRectifying F ξg ∧
      (∀ s ∈ I, HasDerivAt G (g s) s) ∧ s₀ ∈ I :=
  ⟨I_B, ξB, frameB, gB, GB, ξgB, 1,
    isOpen_Ioi, convex_Ioi 0, fun s hs ↦ by unfold gB; linarith [show (0 : ℝ) < s from hs],
    isGPos_B, isRect_B, fun s _ ↦ hasDerivAt_GB s, by norm_num [I_B]⟩

/-- Counterexample refuting all four literal claims of Theorem 3: under all hypotheses of
`theorem3_null_gRectifying` with nowhere-vanishing $g$, the literal square-norm, first binormal
inner-product, constant normal-part norm, and affine tangential inner-product formulas all fail. -/
theorem counterexample_theorem3_literal_claims :
    ∃ (I : Set ℝ) (ξ : ℝ → LorentzSpace 3) (F : NullFrenetFrame 2 I ξ)
      (g G : ℝ → ℝ) (ξg : ℝ → LorentzSpace 3) (s₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ (∀ s ∈ I, g s ≠ 0) ∧
      IsGPositionField I ξ g ξg ∧ IsNullGRectifying F ξg ∧
      (∀ s ∈ I, HasDerivAt G (g s) s) ∧ s₀ ∈ I ∧
      (¬ ∃ c : ℝ, ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (ξg s) =
        2 * nullTangentialCoord F ξg s * nullFirstBinormalCoord F ξg s +
          c ^ 2 - nullFirstBinormalCoord F ξg s ^ 2) ∧
      (¬ ∃ c : ℝ, ∀ s ∈ I,
        TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) = F.kappa1 s * (s + c)) ∧
      (¬ ∃ C : ℝ, ∀ s ∈ I,
        TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) = C) ∧
      (¬ ∃ c : ℝ, ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = s + c) := by
  have hs1 : (1 : ℝ) ∈ I_B := by norm_num [I_B]
  have hs2 : (2 : ℝ) ∈ I_B := by norm_num [I_B]
  refine ⟨I_B, ξB, frameB, gB, GB, ξgB, 1,
    isOpen_Ioi, convex_Ioi 0, fun s hs ↦ by unfold gB; linarith [show (0 : ℝ) < s from hs],
    isGPos_B, isRect_B, fun s _ ↦ hasDerivAt_GB s, hs1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h1 := hc 1 hs1
    have h2 := hc 2 hs2
    rw [sqNorm_B hs1, nullTangentialCoord_apply, nullFirstBinormalCoord_apply,
      inner_ξgB_B0 hs1, inner_ξgB_T hs1] at h1
    rw [sqNorm_B hs2, nullTangentialCoord_apply, nullFirstBinormalCoord_apply,
      inner_ξgB_B0 hs2, inner_ξgB_T hs2] at h2
    linarith
  · rintro ⟨c, hc⟩
    have h1 := hc 1 hs1
    have h2 := hc 2 hs2
    rw [inner_ξgB_B0 hs1] at h1
    rw [inner_ξgB_B0 hs2] at h2
    dsimp only [frameB] at h1 h2
    linarith
  · rintro ⟨C, hC⟩
    have h1 := hC 1 hs1
    have h2 := hC 2 hs2
    rw [normalPart_sqNorm_B hs1] at h1
    rw [normalPart_sqNorm_B hs2] at h2
    linarith
  · rintro ⟨c, hc⟩
    have h1 := hc 1 hs1
    have h2 := hc 2 hs2
    rw [inner_ξgB_T hs1] at h1
    rw [inner_ξgB_T hs2] at h2
    linarith

end CurveB

/-! ### Curve C: Spacelike $g$-Normal Rational Helix in $L^3$ (Theorem 4) -/

section CurveC

private noncomputable def ξC (s : ℝ) : LorentzSpace 2 :=
  mkVec2 (3 * Real.cosh s / 5) (3 * Real.sinh s / 5) (4 * s / 5)

private noncomputable def TC (s : ℝ) : LorentzSpace 2 :=
  mkVec2 (3 * Real.sinh s / 5) (3 * Real.cosh s / 5) (4 / 5)

private noncomputable def NC (s : ℝ) : LorentzSpace 2 :=
  mkVec2 (Real.cosh s) (Real.sinh s) 0

private noncomputable def B0C (s : ℝ) : LorentzSpace 2 :=
  mkVec2 (4 * Real.sinh s / 5) (4 * Real.cosh s / 5) (-3 / 5)

private lemma hasDerivAt_ξC (s : ℝ) : HasDerivAt ξC (TC s) s := by
  refine (hasDerivAt_mkVec2 (((Real.hasDerivAt_cosh s).const_mul 3).div_const 5)
    (((Real.hasDerivAt_sinh s).const_mul 3).div_const 5)
    (((hasDerivAt_id s).const_mul 4).div_const 5)).congr_deriv ?_
  unfold TC
  congr 1; ring

private lemma hasDerivAt_TC (s : ℝ) : HasDerivAt TC ((3 / 5 : ℝ) • NC s) s := by
  refine (hasDerivAt_mkVec2 (((Real.hasDerivAt_sinh s).const_mul 3).div_const 5)
    (((Real.hasDerivAt_cosh s).const_mul 3).div_const 5)
    (hasDerivAt_const s (4 / 5 : ℝ))).congr_deriv ?_
  unfold NC
  rw [smul_mkVec2]
  congr 1 <;> ring

private lemma hasDerivAt_NC (s : ℝ) :
    HasDerivAt NC ((-(-1 : ℝ) * (3 / 5)) • TC s + (4 / 5 : ℝ) • B0C s) s := by
  refine (hasDerivAt_mkVec2 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s)
    (hasDerivAt_const s (0 : ℝ))).congr_deriv ?_
  unfold TC B0C
  simp only [smul_mkVec2, add_mkVec2]
  congr 1 <;> ring

private lemma hasDerivAt_B0C (s : ℝ) :
    HasDerivAt B0C ((-(-1 : ℝ) * 1 * (4 / 5)) • NC s + 0) s := by
  refine (hasDerivAt_mkVec2 (((Real.hasDerivAt_sinh s).const_mul 4).div_const 5)
    (((Real.hasDerivAt_cosh s).const_mul 4).div_const 5)
    (hasDerivAt_const s (-3 / 5 : ℝ))).congr_deriv ?_
  unfold NC
  rw [add_zero, smul_mkVec2]
  congr 1 <;> ring

private noncomputable def frameC : SpacelikeFrenetFrame 1 univ ξC where
  hr := le_rfl
  T := TC
  N := NC
  B := fun _ ↦ B0C
  sigN := -1
  sigB := fun _ ↦ 1
  kappa1 := fun _ ↦ 3 / 5
  kappa2 := fun _ ↦ 4 / 5
  kappaB := Fin.elim0
  unit_speed s _ := by
    refine ⟨hasDerivAt_ξC s, ?_⟩
    rw [TC, lorentzForm_mkVec2]
    nlinarith [Real.cosh_sq_sub_sinh_sq s]
  sigN_sq := by norm_num
  sigB_sq _ := by norm_num
  kappa1_ne _ _ := by norm_num
  kappa2_ne _ _ := by norm_num
  kappaB_ne j := j.elim0
  norm_N s _ := by
    rw [NC, lorentzForm_mkVec2]
    nlinarith [Real.cosh_sq_sub_sinh_sq s]
  norm_B _ s _ := by
    rw [B0C, lorentzForm_mkVec2]
    nlinarith [Real.cosh_sq_sub_sinh_sq s]
  ortho_TN s _ := by
    rw [TC, NC, lorentzForm_mkVec2]
    ring
  ortho_TB _ s _ := by
    rw [TC, B0C, lorentzForm_mkVec2]
    nlinarith [Real.cosh_sq_sub_sinh_sq s]
  ortho_NB _ s _ := by
    rw [NC, B0C, lorentzForm_mkVec2]
    ring
  ortho_BB {i j} hij _ _ := absurd (Subsingleton.elim i j) hij
  deriv_T s _ := hasDerivAt_TC s
  deriv_N s _ := hasDerivAt_NC s
  deriv_B i s _ := by
    fin_cases i
    simpa only [Fin.val_zero, ↓reduceDIte, Nat.lt_irrefl] using hasDerivAt_B0C s

private noncomputable def gC (s : ℝ) : ℝ :=
  3 / 5 * Real.cosh (4 / 5 * s)

private noncomputable def ξgC (s : ℝ) : LorentzSpace 2 :=
  Real.cosh (4 / 5 * s) • NC s - Real.sinh (4 / 5 * s) • B0C s

private lemma isGPos_C : IsGPositionField univ ξC gC ξgC := by
  rw [isGPositionField_iff]
  intro s _
  have hd1 := (hasDerivAt_cosh_mul (4 / 5) s).smul (hasDerivAt_NC s)
  have hd2 := (hasDerivAt_sinh_mul (4 / 5) s).smul (hasDerivAt_B0C s)
  rw [(hasDerivAt_ξC s).deriv]
  refine (hd1.sub hd2).congr_deriv ?_
  simp only [add_zero, neg_neg, one_mul, mul_one, smul_add, smul_smul]
  unfold gC
  have h1 : Real.cosh (4 / 5 * s) * (3 / 5 : ℝ) = 3 / 5 * Real.cosh (4 / 5 * s) := by ring
  have h2 : Real.cosh (4 / 5 * s) * (4 / 5 : ℝ) = 4 / 5 * Real.cosh (4 / 5 * s) := by ring
  have h3 : Real.sinh (4 / 5 * s) * (4 / 5 : ℝ) = 4 / 5 * Real.sinh (4 / 5 * s) := by ring
  rw [h1, h2, h3]
  abel

private lemma isNormal_C : IsSpacelikeGNormal frameC ξgC := by
  rw [isSpacelikeGNormal_iff]
  intro s hs
  have hTN := frameC.ortho_TN s hs
  have hTB := frameC.ortho_TB ⟨0, frameC.hr⟩ s hs
  dsimp only [frameC] at hTN hTB
  unfold ξgC
  simp only [frameC, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    TauCeti.lorentzForm_comm (NC s) (TC s), TauCeti.lorentzForm_comm (B0C s) (TC s),
    hTN, hTB, mul_zero, sub_zero]

private lemma inner_ξgC_N (s : ℝ) :
    TauCeti.lorentzForm (ξgC s) (frameC.N s) = -Real.cosh (4 / 5 * s) := by
  have hNN := frameC.norm_N s (mem_univ s)
  have hNB := frameC.ortho_NB ⟨0, frameC.hr⟩ s (mem_univ s)
  dsimp only [frameC] at hNN hNB
  unfold ξgC
  simp only [frameC, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    hNN, TauCeti.lorentzForm_comm (B0C s) (NC s), hNB]
  ring

private lemma inner_ξgC_B0 (s : ℝ) :
    TauCeti.lorentzForm (ξgC s) (frameC.B ⟨0, frameC.hr⟩ s) = -Real.sinh (4 / 5 * s) := by
  have hBB := frameC.norm_B ⟨0, frameC.hr⟩ s (mem_univ s)
  have hNB := frameC.ortho_NB ⟨0, frameC.hr⟩ s (mem_univ s)
  dsimp only [frameC] at hBB hNB
  unfold ξgC
  simp only [frameC, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    hBB, hNB]
  ring

private lemma binormalPart_sqNorm_C (s : ℝ) :
    TauCeti.lorentzForm (spacelikeBinormalPart frameC ξgC s)
      (spacelikeBinormalPart frameC ξgC s) = Real.sinh (4 / 5 * s) ^ 2 := by
  rw [spacelikeBinormalPart_sqNorm frameC ξgC (mem_univ s), Fin.sum_univ_one,
    normalBinormalCoord_apply]
  have hB0 := inner_ξgC_B0 s
  dsimp only [frameC] at hB0 ⊢
  rw [hB0]
  ring

private lemma sqNorm_C (s : ℝ) :
    TauCeti.lorentzForm (ξgC s) (ξgC s) = -1 := by
  rw [spacelikeGNormal_sqNorm frameC isNormal_C (mem_univ s), Fin.sum_univ_one,
    normalPrincipalCoord_apply, normalBinormalCoord_apply]
  have hN := inner_ξgC_N s
  have hB0 := inner_ξgC_B0 s
  dsimp only [frameC] at hN hB0 ⊢
  rw [hN, hB0]
  nlinarith [Real.cosh_sq_sub_sinh_sq (4 / 5 * s)]

/-- Joint non-vacuity witness for Theorem 4: there exists a unit-speed spacelike $g$-normal curve
in $L^3$ with nowhere-vanishing curvatures and nowhere-vanishing $g$ on $\mathbb{R}$ satisfying all
hypotheses of `theorem4_spacelike_gNormal`. -/
theorem spacelikeGNormal_nonvacuous :
    ∃ (I : Set ℝ) (ξ : ℝ → LorentzSpace 2) (F : SpacelikeFrenetFrame 1 I ξ)
      (g : ℝ → ℝ) (ξg : ℝ → LorentzSpace 2) (s₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ (∀ s ∈ I, g s ≠ 0) ∧
      IsGPositionField I ξ g ξg ∧ IsSpacelikeGNormal F ξg ∧ s₀ ∈ I :=
  ⟨univ, ξC, frameC, gC, ξgC, 0,
    isOpen_univ, convex_univ,
    fun s _ ↦ by unfold gC; positivity [Real.cosh_pos (4 / 5 * s)],
    isGPos_C, isNormal_C, mem_univ 0⟩

/-- Counterexample refuting all four literal claims of Theorem 4: under all hypotheses of
`theorem4_spacelike_gNormal` with nowhere-vanishing $g$, the literal square-norm, normal
inner-product, constant binormal-part norm, and first binormal inner-product formulas all fail. -/
theorem counterexample_theorem4_literal_claims :
    ∃ (I : Set ℝ) (ξ : ℝ → LorentzSpace 2) (F : SpacelikeFrenetFrame 1 I ξ)
      (g : ℝ → ℝ) (ξg : ℝ → LorentzSpace 2) (s₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ (∀ s ∈ I, g s ≠ 0) ∧
      IsGPositionField I ξ g ξg ∧ IsSpacelikeGNormal F ξg ∧ s₀ ∈ I ∧
      (¬ ∃ c : ℝ, ∀ s ∈ I,
        TauCeti.lorentzForm (ξg s) (ξg s) = -(g s / F.kappa1 s) ^ 2 + c ^ 2) ∧
      (¬ ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.N s) = g s / F.kappa1 s) ∧
      (¬ ∃ C : ℝ, ∀ s ∈ I,
        TauCeti.lorentzForm (spacelikeBinormalPart F ξg s)
          (spacelikeBinormalPart F ξg s) = C) ∧
      (¬ ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) =
        (-1 / (F.sigN * F.kappa2 s)) * deriv (fun u ↦ g u / F.kappa1 u) s) := by
  have hsh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hratio : ∀ u : ℝ, gC u / frameC.kappa1 u = Real.cosh (4 / 5 * u) := fun u ↦ by
    dsimp only [frameC, gC]
    ring
  refine ⟨univ, ξC, frameC, gC, ξgC, 0,
    isOpen_univ, convex_univ,
    fun s _ ↦ by unfold gC; positivity [Real.cosh_pos (4 / 5 * s)],
    isGPos_C, isNormal_C, mem_univ 0, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0 (mem_univ 0)
    have h1 := hc (5 / 4) (mem_univ (5 / 4))
    rw [sqNorm_C 0, hratio 0] at h0
    rw [sqNorm_C (5 / 4), hratio (5 / 4)] at h1
    norm_num at h0 h1
    nlinarith [Real.cosh_sq_sub_sinh_sq 1, hsh1_pos]
  · intro h
    have h0 := h 0 (mem_univ 0)
    rw [inner_ξgC_N 0, hratio 0] at h0
    norm_num at h0
  · rintro ⟨C, hC⟩
    have h0 := hC 0 (mem_univ 0)
    have h1 := hC (5 / 4) (mem_univ (5 / 4))
    rw [binormalPart_sqNorm_C 0] at h0
    rw [binormalPart_sqNorm_C (5 / 4)] at h1
    norm_num at h0 h1
    nlinarith [hsh1_pos]
  · intro h
    have h1 := h (5 / 4) (mem_univ (5 / 4))
    have hfun : (fun u ↦ gC u / frameC.kappa1 u) = fun u ↦ Real.cosh (4 / 5 * u) :=
      funext hratio
    rw [inner_ξgC_B0 (5 / 4), hfun, (hasDerivAt_cosh_mul (4 / 5) (5 / 4)).deriv] at h1
    dsimp only [frameC] at h1
    norm_num at h1
    linarith

end CurveC

end Papers.arxiv_2603_28779
