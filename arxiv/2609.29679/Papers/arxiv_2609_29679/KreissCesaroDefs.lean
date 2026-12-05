module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Uniform Kreiss boundedness
   does not imply strong Cesàro boundedness", arXiv:2609.29679v1,
   https://arxiv.org/abs/2609.29679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Uniform Kreiss Boundedness and Strong Cesàro Boundedness

This file formalizes the operator-theoretic definitions and characterizations from the introduction
of Loris Arnold, *Uniform Kreiss boundedness does not imply strong Cesàro boundedness*
(`arXiv:2609.29679`), proved in Lean with standard Lean axioms.

For a bounded linear operator `T : X →L[ℂ] X` on a complex normed space `X`, we define:
* uniform Kreiss boundedness via truncated resolvent partial sums on `{z : ℂ | 1 < ‖z‖}`, together
  with rotated Cesàro means `m⁻¹ ∑_{k=1}^m (ζ • T)^k` for `ζ : Circle` and their equivalence via
  elementary Abel summation by parts (Montes-Rodríguez, Sánchez-Álvarez, and Zemánek);
* strong Cesàro boundedness via dual orbit averages `N⁻¹ ∑_{k=0}^{N-1} ‖xStar (T^k x)‖`, together
  with unimodular Cesàro means `N⁻¹ ∑_{k=0}^{N-1} γ_k • T^k` for `γ : Fin N → Circle` and their
  equivalence via the Hahn–Banach theorem (Cohen, Cuny, Eisner, and Lin);
* the implication from strong Cesàro boundedness to uniform Kreiss boundedness, eigenvector and
  intertwining formulas for both Cesàro mean families, and positive and negative operator
  benchmarks (`‖T‖ ≤ 1` contractions and `(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ`).

## Main declarations

* `Papers.«arxiv-2609.29679».IsUniformlyKreissBounded`: uniform Kreiss boundedness of
  `T : X →L[ℂ] X`.
* `Papers.«arxiv-2609.29679».rotatedCesaroMean`: rotated Cesàro mean `m⁻¹ ∑_{k=1}^m (ζ • T)^k`.
* `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_iff_exists_norm_rotatedCesaroMean_le` and
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_iff_iSup_rotatedCesaroMean_lt_top`:
  uniform Kreiss boundedness is equivalent to uniform boundedness of rotated Cesàro means.
* `Papers.«arxiv-2609.29679».IsStronglyCesaroBounded`: strong Cesàro boundedness of
  `T : X →L[ℂ] X`.
* `Papers.«arxiv-2609.29679».unimodularCesaroMean`: unimodular Cesàro mean
  `N⁻¹ ∑_{k=0}^{N-1} γ_k • T^k`.
* `Papers.«arxiv-2609.29679».isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le`,
  `Papers.«arxiv-2609.29679».isStronglyCesaroBounded_iff_iSup_unimodularCesaroMean_lt_top`, and
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_of_unbounded_unimodularCesaroMean`:
  strong Cesàro boundedness is equivalent to uniform boundedness of unimodular Cesàro means.
* `Papers.«arxiv-2609.29679».rotatedCesaroMean_apply_eigenvector`,
  `Papers.«arxiv-2609.29679».unimodularCesaroMean_apply_eigenvector`,
  `Papers.«arxiv-2609.29679».rotatedCesaroMean_comp_intertwine`, and
  `Papers.«arxiv-2609.29679».unimodularCesaroMean_comp_intertwine`: eigenvector and intertwining
  identities for rotated and unimodular Cesàro means.
* `Papers.«arxiv-2609.29679».IsStronglyCesaroBounded.isUniformlyKreissBounded`: every strongly
  Cesàro bounded operator is uniformly Kreiss bounded.
* `Papers.«arxiv-2609.29679».isStronglyCesaroBounded_of_norm_le_one`,
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_of_norm_le_one`,
  `Papers.«arxiv-2609.29679».not_isUniformlyKreissBounded_two_smul_id`, and
  `Papers.«arxiv-2609.29679».not_isStronglyCesaroBounded_two_smul_id`: contraction and dilation
  benchmarks.

## Source correspondence

* `\label{eq:UKB-characterization}`:
  `Papers.«arxiv-2609.29679».IsUniformlyKreissBounded`,
  `Papers.«arxiv-2609.29679».rotatedCesaroMean`,
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_iff_exists_norm_rotatedCesaroMean_le`,
  `Papers.«arxiv-2609.29679».isUniformlyKreissBounded_iff_iSup_rotatedCesaroMean_lt_top`.
* `\label{eq:SCB-characterization}`:
  `Papers.«arxiv-2609.29679».IsStronglyCesaroBounded`,
  `Papers.«arxiv-2609.29679».unimodularCesaroMean`,
  `Papers.«arxiv-2609.29679».isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le`,
  `Papers.«arxiv-2609.29679».isStronglyCesaroBounded_iff_iSup_unimodularCesaroMean_lt_top`,
  `Papers.«arxiv-2609.29679».IsStronglyCesaroBounded.isUniformlyKreissBounded`.
-/

public section

namespace Papers.arxiv_2609_29679

/-! ### Private algebraic, norm, and phase helpers -/

private lemma norm_div_self_mem_unitSphere {z : ℂ} (hz : z ≠ 0) :
    (‖z‖ : ℂ) / z ∈ Submonoid.unitSphere ℂ := by
  change (‖z‖ : ℂ) / z ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

/-- Unit-circle phase factor aligning `z : ℂ` with `‖z‖`: equal to `1` at `0` and `‖z‖ / z` for
`z ≠ 0`. -/
private noncomputable def phaseCircle (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else ⟨(‖z‖ : ℂ) / z, norm_div_self_mem_unitSphere hz⟩

private lemma phaseCircle_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    (phaseCircle z : ℂ) = (‖z‖ : ℂ) / z := by
  have hmk : (⟨(‖z‖ : ℂ) / z, norm_div_self_mem_unitSphere hz⟩ : Circle) = phaseCircle z := by
    simp [phaseCircle, hz]
  simp only [← hmk]

private lemma phaseCircle_mul_self (z : ℂ) :
    (phaseCircle z : ℂ) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [phaseCircle, hz]
  · rw [phaseCircle_coe_of_ne_zero hz, div_mul_cancel₀ _ hz]

private lemma inv_eq_norm_inv_mul_phaseCircle {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ = ((‖z‖⁻¹ : ℝ) : ℂ) * (phaseCircle z : ℂ) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [phaseCircle_coe_of_ne_zero hz, Complex.ofReal_inv]
  field_simp [hz, hnorm]

private lemma norm_one_clm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ‖(1 : X →L[ℂ] X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma norm_pow_clm_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} (hT : ‖T‖ ≤ 1) (k : ℕ) : ‖T ^ k‖ ≤ 1 := by
  induction k with
  | zero => simpa using norm_one_clm_le
  | succ k ih =>
    rw [pow_succ]
    refine (ContinuousLinearMap.opNorm_comp_le (T ^ k) T).trans ?_
    nlinarith [norm_nonneg T, norm_nonneg (T ^ k)]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih]

/-- Elementary Abel summation by parts on `Finset.range n` for a scalar sequence `c : ℕ → 𝕜` and
a vector sequence `S : ℕ → E`. -/
private lemma abel_sum_range {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (c : ℕ → 𝕜) (S : ℕ → E) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j • (S (j + 1) - S j) =
      c n • S n - c 0 • S 0 + ∑ j ∈ Finset.range n, (c j - c (j + 1)) • S (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [smul_sub, sub_smul]
    abel

private lemma one_sub_mul_geom_sum (x : ℝ) (n : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range n, x ^ j) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma exists_nnnorm_le_iff_iSup_lt_top {α : ℕ → Type*} (g : (n : ℕ) → α n → NNReal) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : α n, (g n a : ℝ) ≤ M) ↔
      (⨆ (n : ℕ) (_ : 1 ≤ n) (a : α n), (g n a : ENNReal)) < ⊤ := by
  constructor
  · rintro ⟨M, hM0, hM⟩
    let Mval : NNReal := ⟨M, hM0⟩
    have hsup : (⨆ (n : ℕ) (_ : 1 ≤ n) (a : α n), (g n a : ENNReal)) ≤ (Mval : ENNReal) :=
      iSup_le fun n ↦ iSup_le fun hn ↦ iSup_le fun a ↦
        ENNReal.coe_le_coe.mpr (show (g n a : ℝ) ≤ (Mval : ℝ) from hM n hn a)
    exact hsup.trans_lt ENNReal.coe_lt_top
  · intro h
    refine ⟨(⨆ (n : ℕ) (_ : 1 ≤ n) (a : α n), (g n a : ENNReal)).toReal,
      ENNReal.toReal_nonneg, fun n hn a ↦ ?_⟩
    have hle : (g n a : ENNReal) ≤ ⨆ (n : ℕ) (_ : 1 ≤ n) (a : α n), (g n a : ENNReal) :=
      (le_iSup (fun b : α n ↦ (g n b : ENNReal)) a).trans <|
        (le_iSup (fun _ : 1 ≤ n ↦ ⨆ b : α n, (g n b : ENNReal)) hn).trans <|
          le_iSup (fun m : ℕ ↦ ⨆ (_ : 1 ≤ m) (b : α m), (g m b : ENNReal)) n
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono h.ne hle

/-! ### Uniform Kreiss boundedness and rotated Cesàro means -/

/-- A bounded linear operator `T : X →L[ℂ] X` on a complex normed space is *uniformly Kreiss
bounded* if there exists `C > 0` such that
`‖∑ k ∈ Finset.range (n + 1), z ^ (-((k : ℤ) + 1)) • T ^ k‖ ≤ C / (‖z‖ - 1)` for all `n : ℕ` and
all `z : ℂ` with `1 < ‖z‖`. -/
def IsUniformlyKreissBounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), 1 < ‖z‖ →
    ‖∑ k ∈ Finset.range (n + 1), z ^ (-((k : ℤ) + 1)) • T ^ k‖ ≤ C / (‖z‖ - 1)

theorem isUniformlyKreissBounded_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsUniformlyKreissBounded T ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), 1 < ‖z‖ →
        ‖∑ k ∈ Finset.range (n + 1), z ^ (-((k : ℤ) + 1)) • T ^ k‖ ≤ C / (‖z‖ - 1) := by
  rfl

@[simp, grind =]
theorem isUniformlyKreissBounded_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsUniformlyKreissBounded T ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), 1 < ‖z‖ →
        ‖∑ k ∈ Finset.range (n + 1), z ^ (-((k : ℤ) + 1)) • T ^ k‖ ≤ C / (‖z‖ - 1) := by
  rfl

/-- The *rotated Cesàro mean* `(m : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k` of a bounded
linear operator `T : X →L[ℂ] X` at order `m : ℕ` and rotation `ζ : Circle`. -/
noncomputable def rotatedCesaroMean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (m : ℕ) (ζ : Circle) : X →L[ℂ] X :=
  (m : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k

theorem rotatedCesaroMean_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (m : ℕ) (ζ : Circle) :
    rotatedCesaroMean T m ζ = (m : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k := by
  rfl

@[simp, grind =]
theorem rotatedCesaroMean_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (m : ℕ) (ζ : Circle) (x : X) :
    rotatedCesaroMean T m ζ x =
      (m : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 m, (((ζ : ℂ) • T) ^ k) x := by
  simp [rotatedCesaroMean]

private lemma zpow_neg_succ_smul_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {z : ℂ} {r : ℝ} {ζ : Circle}
    (hzinv : z⁻¹ = ((r⁻¹ : ℝ) : ℂ) * (ζ : ℂ)) (k : ℕ) :
    z ^ (-((k : ℤ) + 1)) • T ^ k = z⁻¹ • (((r⁻¹ : ℝ) : ℂ) ^ k • ((ζ : ℂ) • T) ^ k) := by
  have hneg : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
  rw [hneg, zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
  conv_lhs => rw [mul_smul]
  congr 1
  rw [hzinv, mul_pow, mul_smul, ← smul_pow]

private lemma norm_rotatedCesaroMean_le_of_kreiss {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {C : ℝ} (hC : 0 < C)
    (hKreiss : ∀ (n : ℕ) (z : ℂ), 1 < ‖z‖ →
      ‖∑ k ∈ Finset.range (n + 1), z ^ (-((k : ℤ) + 1)) • T ^ k‖ ≤ C / (‖z‖ - 1))
    {m : ℕ} (hm : 1 ≤ m) (ζ : Circle) :
    ‖rotatedCesaroMean T m ζ‖ ≤ 8 * Real.exp 1 * C := by
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm))
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let r : ℝ := 1 + (m : ℝ)⁻¹
  have hr_gt_one : 1 < r := by dsimp [r]; linarith [inv_pos.mpr hm_pos]
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hr_sub : r - 1 = (m : ℝ)⁻¹ := by dsimp [r]; ring
  have hr_le_two : r ≤ 2 := by
    have hinv_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge_one
    dsimp [r]; linarith
  let z : ℂ := (r : ℂ) * ((ζ⁻¹ : Circle) : ℂ)
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hz_gt_one : 1 < ‖z‖ := hz_norm ▸ hr_gt_one
  have hz_ne : z ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hz_gt_one; linarith
  have hzinv : z⁻¹ = ((r⁻¹ : ℝ) : ℂ) * (ζ : ℂ) := by
    change ((r : ℂ) * ((ζ⁻¹ : Circle) : ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) * (ζ : ℂ)
    rw [mul_inv_rev, Circle.coe_inv, inv_inv, Complex.ofReal_inv, mul_comm]
  let B : ℕ → X →L[ℂ] X := fun j ↦
    ∑ k ∈ Finset.range (j + 1), ((r⁻¹ : ℝ) : ℂ) ^ k • ((ζ : ℂ) • T) ^ k
  have hB_eq : ∀ j : ℕ, B j = z • ∑ k ∈ Finset.range (j + 1), z ^ (-((k : ℤ) + 1)) • T ^ k := by
    intro j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_neg_succ_smul_pow T hzinv k, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
  let K : ℝ := C * ((m : ℝ) + 1)
  have hK_nonneg : 0 ≤ K := by positivity
  have hB_norm : ∀ j : ℕ, ‖B j‖ ≤ K := by
    intro j
    rw [hB_eq j, norm_smul, hz_norm]
    have hK_j := hKreiss j z hz_gt_one
    rw [hz_norm, hr_sub, div_inv_eq_mul] at hK_j
    calc
      r * ‖∑ k ∈ Finset.range (j + 1), z ^ (-((k : ℤ) + 1)) • T ^ k‖
          ≤ r * (C * (m : ℝ)) := by gcongr
      _ = K := by dsimp [r, K]; field_simp [hm_pos.ne']
  have hstep : ∀ j : ℕ, ((ζ : ℂ) • T) ^ (j + 1) = ((r : ℂ) ^ (j + 1)) • (B (j + 1) - B j) := by
    intro j
    have hdiff : B (j + 1) - B j = ((r⁻¹ : ℝ) : ℂ) ^ (j + 1) • ((ζ : ℂ) • T) ^ (j + 1) := by
      dsimp [B]; rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hr_c_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [hdiff, smul_smul, Complex.ofReal_inv, ← mul_pow, mul_inv_cancel₀ hr_c_ne, one_pow,
      one_smul]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k =
      (r : ℂ) ^ (m + 1) • B m - (r : ℂ) ^ 1 • B 0 +
        ∑ j ∈ Finset.range m, ((r : ℂ) ^ (j + 1) - (r : ℂ) ^ (j + 2)) • B (j + 1) := by
    rw [sum_Icc_one_eq_sum_range]
    exact (Finset.sum_congr rfl fun j _ ↦ hstep j).trans
      (abel_sum_range (fun j ↦ (r : ℂ) ^ (j + 1)) B m)
  have hsum_norm : ‖∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k‖ ≤ 2 * r ^ (m + 1) * K := by
    rw [hsum_eq]
    have h1 : ‖(r : ℂ) ^ (m + 1) • B m‖ ≤ r ^ (m + 1) * K := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      gcongr; exact hB_norm m
    have h2 : ‖(r : ℂ) ^ 1 • B 0‖ ≤ r ^ 1 * K := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      gcongr; exact hB_norm 0
    have h3 : ‖∑ j ∈ Finset.range m, ((r : ℂ) ^ (j + 1) - (r : ℂ) ^ (j + 2)) • B (j + 1)‖ ≤
        ∑ j ∈ Finset.range m, (r ^ (j + 2) - r ^ (j + 1)) * K := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul]
      have hpow_le : r ^ (j + 1) ≤ r ^ (j + 2) :=
        pow_le_pow_right₀ hr_gt_one.le (Nat.le_succ (j + 1))
      have hnorm_sub : ‖(r : ℂ) ^ (j + 1) - (r : ℂ) ^ (j + 2)‖ = r ^ (j + 2) - r ^ (j + 1) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow_le)]
      rw [hnorm_sub]; gcongr; exact hB_norm (j + 1)
    have htel : r ^ 1 + ∑ j ∈ Finset.range m, (r ^ (j + 2) - r ^ (j + 1)) = r ^ (m + 1) := by
      have hsub : ∑ j ∈ Finset.range m, (r ^ (j + 2) - r ^ (j + 1)) = r ^ (m + 1) - r ^ 1 :=
        Finset.sum_range_sub (fun j ↦ r ^ (j + 1)) m
      linarith
    calc
      ‖(r : ℂ) ^ (m + 1) • B m - (r : ℂ) ^ 1 • B 0 +
          ∑ j ∈ Finset.range m, ((r : ℂ) ^ (j + 1) - (r : ℂ) ^ (j + 2)) • B (j + 1)‖
          ≤ ‖(r : ℂ) ^ (m + 1) • B m - (r : ℂ) ^ 1 • B 0‖ +
              ‖∑ j ∈ Finset.range m,
                ((r : ℂ) ^ (j + 1) - (r : ℂ) ^ (j + 2)) • B (j + 1)‖ := norm_add_le _ _
      _ ≤ (‖(r : ℂ) ^ (m + 1) • B m‖ + ‖(r : ℂ) ^ 1 • B 0‖) +
            ∑ j ∈ Finset.range m, (r ^ (j + 2) - r ^ (j + 1)) * K :=
          add_le_add (norm_sub_le _ _) h3
      _ ≤ (r ^ (m + 1) * K + r ^ 1 * K) +
            (∑ j ∈ Finset.range m, (r ^ (j + 2) - r ^ (j + 1))) * K := by
          rw [Finset.sum_mul]; gcongr
      _ = (r ^ (m + 1) + (r ^ 1 + ∑ j ∈ Finset.range m, (r ^ (j + 2) - r ^ (j + 1)))) * K := by
          ring
      _ = 2 * r ^ (m + 1) * K := by rw [htel]; ring
  have hr_pow_exp : r ^ m ≤ Real.exp 1 := by
    have hle_exp : r ≤ Real.exp ((m : ℝ)⁻¹) := by
      dsimp [r]; linarith [Real.add_one_le_exp ((m : ℝ)⁻¹)]
    calc
      r ^ m ≤ (Real.exp ((m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ hr_pos.le hle_exp m
      _ = Real.exp ((m : ℝ) * (m : ℝ)⁻¹) := (Real.exp_nat_mul ((m : ℝ)⁻¹) m).symm
      _ = Real.exp 1 := by rw [mul_inv_cancel₀ hm_pos.ne']
  have hr_succ_le : r ^ (m + 1) ≤ 2 * Real.exp 1 := by
    rw [pow_succ]
    exact (mul_le_mul hr_pow_exp hr_le_two hr_pos.le (Real.exp_pos 1).le).trans_eq (mul_comm _ _)
  have hK_le : K ≤ 2 * C * (m : ℝ) := by dsimp [K]; nlinarith
  rw [rotatedCesaroMean_def, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    (m : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k‖
        ≤ (m : ℝ)⁻¹ * (2 * r ^ (m + 1) * K) := by gcongr
    _ ≤ (m : ℝ)⁻¹ * (2 * (2 * Real.exp 1) * (2 * C * (m : ℝ))) := by gcongr
    _ = 8 * Real.exp 1 * C * ((m : ℝ)⁻¹ * (m : ℝ)) := by ring
    _ = 8 * Real.exp 1 * C := by rw [inv_mul_cancel₀ hm_pos.ne', mul_one]

private lemma kreiss_bound_of_norm_rotatedCesaroMean_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ m : ℕ, 1 ≤ m → ∀ ζ : Circle, ‖rotatedCesaroMean T m ζ‖ ≤ M)
    (n : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖∑ k ∈ Finset.range (n + 1), z ^ (-((k : ℤ) + 1)) • T ^ k‖ ≤ (M + 1) / (‖z‖ - 1) := by
  let r : ℝ := ‖z‖
  have hr_gt_one : 1 < r := hz
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr_gt_one
  have hz_ne : z ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hz; linarith
  let ζ : Circle := phaseCircle z
  have hzinv : z⁻¹ = ((r⁻¹ : ℝ) : ℂ) * (ζ : ℂ) := inv_eq_norm_inv_mul_phaseCircle hz_ne
  let S : ℕ → X →L[ℂ] X := fun m ↦ ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k
  have hS0 : S 0 = 0 := by simp [S]
  have hS_step : ∀ j : ℕ, S (j + 1) - S j = ((ζ : ℂ) • T) ^ (j + 1) := by
    intro j; dsimp [S]; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 j), add_sub_cancel_left]
  have hS_norm : ∀ m : ℕ, ‖S m‖ ≤ (m : ℝ) * M := by
    intro m
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · simp [hS0]
    · have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hS_eq : S m = (m : ℂ) • rotatedCesaroMean T m ζ := by
        rw [rotatedCesaroMean_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
      rw [hS_eq, norm_smul, Complex.norm_natCast]; gcongr; exact hM m hm_pos ζ
  have hrewrite :
      ∑ k ∈ Finset.range (n + 1), z ^ (-((k : ℤ) + 1)) • T ^ k =
        z⁻¹ • (1 : X →L[ℂ] X) +
          z⁻¹ • (((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n +
            ∑ j ∈ Finset.range n,
              (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1)) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp
    · rw [Finset.smul_sum]
      have hinner :
          ∑ j ∈ Finset.range n, z ^ (-(((j + 1 : ℕ) : ℤ) + 1)) • T ^ (j + 1) =
            z⁻¹ • ∑ j ∈ Finset.range n,
              ((r⁻¹ : ℝ) : ℂ) ^ (j + 1) • (S (j + 1) - S j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zpow_neg_succ_smul_pow T hzinv (j + 1), hS_step j]
      rw [hinner, abel_sum_range (fun j ↦ ((r⁻¹ : ℝ) : ℂ) ^ (j + 1)) S n, hS0, smul_zero,
        sub_zero, Finset.smul_sum]
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hrinv_le_one : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_gt_one.le
  have htail_norm :
      ‖((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n +
          ∑ j ∈ Finset.range n,
            (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1)‖ ≤
        M * ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) := by
    have h1 : ‖((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n‖ ≤ (r⁻¹) ^ (n + 1) * ((n : ℝ) * M) := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrinv_pos.le]
      gcongr; exact hS_norm n
    have h2 :
        ‖∑ j ∈ Finset.range n,
            (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1)‖ ≤
          ∑ j ∈ Finset.range n,
            ((r⁻¹) ^ (j + 1) - (r⁻¹) ^ (j + 2)) * (((j : ℝ) + 1) * M) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul]
      have hpow_le : (r⁻¹) ^ (j + 2) ≤ (r⁻¹) ^ (j + 1) :=
        pow_le_pow_of_le_one hrinv_pos.le hrinv_le_one (Nat.le_succ (j + 1))
      have hnorm_sub :
          ‖((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)‖ =
            (r⁻¹) ^ (j + 1) - (r⁻¹) ^ (j + 2) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpow_le)]
      rw [hnorm_sub]
      have hSj : ‖S (j + 1)‖ ≤ ((j : ℝ) + 1) * M := by
        simpa [Nat.cast_add, Nat.cast_one] using hS_norm (j + 1)
      gcongr
    have hscalar_abel :
        (r⁻¹) ^ (n + 1) * (n : ℝ) +
            ∑ j ∈ Finset.range n, ((r⁻¹) ^ (j + 1) - (r⁻¹) ^ (j + 2)) * ((j : ℝ) + 1) =
          ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) := by
      have h := abel_sum_range (fun j ↦ (r⁻¹) ^ (j + 1)) (fun j : ℕ ↦ (j : ℝ)) n
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, smul_eq_mul, mul_one,
        Nat.cast_zero, mul_zero, sub_zero] at h
      exact h.symm
    have hfactor :
        ∑ j ∈ Finset.range n,
            ((r⁻¹) ^ (j + 1) - (r⁻¹) ^ (j + 2)) * (((j : ℝ) + 1) * M) =
          (∑ j ∈ Finset.range n,
            ((r⁻¹) ^ (j + 1) - (r⁻¹) ^ (j + 2)) * ((j : ℝ) + 1)) * M := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      ‖((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n +
          ∑ j ∈ Finset.range n,
            (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1)‖
          ≤ ‖((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n‖ +
              ‖∑ j ∈ Finset.range n,
                (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1)‖ :=
            norm_add_le _ _
      _ ≤ (r⁻¹) ^ (n + 1) * ((n : ℝ) * M) +
            ∑ j ∈ Finset.range n,
              ((r⁻¹) ^ (j + 1) - (r⁻¹) ^ (j + 2)) * (((j : ℝ) + 1) * M) :=
          add_le_add h1 h2
      _ = M * ((r⁻¹) ^ (n + 1) * (n : ℝ) +
            ∑ j ∈ Finset.range n,
              ((r⁻¹) ^ (j + 1) - (r⁻¹) ^ (j + 2)) * ((j : ℝ) + 1)) := by
          rw [hfactor]; ring
      _ = M * ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) := by rw [hscalar_abel]
  have hgeom_le : r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) ≤ 1 / (r - 1) := by
    have hpow_step : ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) ≤ ∑ j ∈ Finset.range n, (r⁻¹) ^ j :=
      Finset.sum_le_sum fun j _ ↦
        pow_le_pow_of_le_one hrinv_pos.le hrinv_le_one (Nat.le_succ j)
    have hprod : (r - 1) * (r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ j) ≤ 1 := by
      have h1 : (r - 1) * r⁻¹ = 1 - r⁻¹ := by field_simp [hr_pos.ne']
      have h2 : (r - 1) * (r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ j) = 1 - (r⁻¹) ^ n := by
        calc
          (r - 1) * (r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ j)
              = ((r - 1) * r⁻¹) * ∑ j ∈ Finset.range n, (r⁻¹) ^ j := by ring
          _ = (1 - r⁻¹) * ∑ j ∈ Finset.range n, (r⁻¹) ^ j := by rw [h1]
          _ = 1 - (r⁻¹) ^ n := one_sub_mul_geom_sum r⁻¹ n
      linarith [pow_nonneg hrinv_pos.le n]
    have hle1 : r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1) ≤
        r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ j := by gcongr
    exact hle1.trans ((le_div_iff₀' hr_sub_pos).mpr hprod)
  have hrinv_le_div : r⁻¹ ≤ 1 / (r - 1) := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hr_sub_pos (by linarith)
  rw [hrewrite]
  calc
    ‖z⁻¹ • (1 : X →L[ℂ] X) +
        z⁻¹ • (((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n +
          ∑ j ∈ Finset.range n,
            (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1))‖
        ≤ ‖z⁻¹ • (1 : X →L[ℂ] X)‖ +
            ‖z⁻¹ • (((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n +
              ∑ j ∈ Finset.range n,
                (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1))‖ :=
          norm_add_le _ _
    _ = r⁻¹ * ‖(1 : X →L[ℂ] X)‖ +
          r⁻¹ * ‖((r⁻¹ : ℝ) : ℂ) ^ (n + 1) • S n +
            ∑ j ∈ Finset.range n,
              (((r⁻¹ : ℝ) : ℂ) ^ (j + 1) - ((r⁻¹ : ℝ) : ℂ) ^ (j + 2)) • S (j + 1)‖ := by
        rw [norm_smul, norm_smul, norm_inv]
    _ ≤ r⁻¹ * 1 + r⁻¹ * (M * ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1)) := by
        gcongr; exact norm_one_clm_le
    _ = r⁻¹ + M * (r⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ (j + 1)) := by ring
    _ ≤ 1 / (r - 1) + M * (1 / (r - 1)) := by gcongr
    _ = (M + 1) / (‖z‖ - 1) := by dsimp [r]; ring

/-- **Montes-Rodríguez–Sánchez-Álvarez–Zemánek characterization**: a bounded linear operator `T`
on a complex normed space is uniformly Kreiss bounded if and only if its rotated Cesàro means
`rotatedCesaroMean T m ζ` are uniformly bounded in operator norm over all `m ≥ 1` and
`ζ : Circle`. -/
theorem isUniformlyKreissBounded_iff_exists_norm_rotatedCesaroMean_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X} :
    IsUniformlyKreissBounded T ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → ∀ ζ : Circle, ‖rotatedCesaroMean T m ζ‖ ≤ M := by
  constructor
  · rintro ⟨C, hC, hKreiss⟩
    exact ⟨8 * Real.exp 1 * C, by positivity, fun m hm ζ ↦
      norm_rotatedCesaroMean_le_of_kreiss hC hKreiss hm ζ⟩
  · rintro ⟨M, hM0, hM⟩
    exact ⟨M + 1, by linarith, fun n z hz ↦
      kreiss_bound_of_norm_rotatedCesaroMean_le hM0 hM n hz⟩

/-- **Montes-Rodríguez–Sánchez-Álvarez–Zemánek supremum characterization**: `T` is uniformly
Kreiss bounded if and only if the `ENNReal` supremum of `‖rotatedCesaroMean T m ζ‖₊` over `m ≥ 1`
and `ζ : Circle` is finite. -/
theorem isUniformlyKreissBounded_iff_iSup_rotatedCesaroMean_lt_top
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X} :
    IsUniformlyKreissBounded T ↔
      (⨆ (m : ℕ) (_ : 1 ≤ m) (ζ : Circle), (‖rotatedCesaroMean T m ζ‖₊ : ENNReal)) < ⊤ :=
  isUniformlyKreissBounded_iff_exists_norm_rotatedCesaroMean_le.trans <|
    exists_nnnorm_le_iff_iSup_lt_top fun m ζ ↦ ‖rotatedCesaroMean T m ζ‖₊

/-! ### Strong Cesàro boundedness and unimodular Cesàro means -/

/-- A bounded linear operator `T : X →L[ℂ] X` on a complex normed space is *strongly Cesàro
bounded* if there exists `C > 0` such that
`(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖ ≤ C * ‖x‖ * ‖xStar‖` for all `x : X`,
`xStar : StrongDual ℂ X`, and `N ≥ 1`. -/
def IsStronglyCesaroBounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (xStar : StrongDual ℂ X) (N : ℕ), 1 ≤ N →
    (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖) ≤ C * ‖x‖ * ‖xStar‖

theorem isStronglyCesaroBounded_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsStronglyCesaroBounded T ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (xStar : StrongDual ℂ X) (N : ℕ), 1 ≤ N →
        (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖) ≤ C * ‖x‖ * ‖xStar‖ := by
  rfl

@[simp, grind =]
theorem isStronglyCesaroBounded_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsStronglyCesaroBounded T ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (xStar : StrongDual ℂ X) (N : ℕ), 1 ≤ N →
        (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖) ≤ C * ‖x‖ * ‖xStar‖ := by
  rfl

/-- The *unimodular Cesàro mean* `(N : ℂ)⁻¹ • ∑ k : Fin N, (γ k : ℂ) • T ^ (k : ℕ)` of a bounded
linear operator `T : X →L[ℂ] X` with unimodular weights `γ : Fin N → Circle`. -/
noncomputable def unimodularCesaroMean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (N : ℕ) (γ : Fin N → Circle) : X →L[ℂ] X :=
  (N : ℂ)⁻¹ • ∑ k : Fin N, (γ k : ℂ) • T ^ (k : ℕ)

theorem unimodularCesaroMean_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (N : ℕ) (γ : Fin N → Circle) :
    unimodularCesaroMean T N γ = (N : ℂ)⁻¹ • ∑ k : Fin N, (γ k : ℂ) • T ^ (k : ℕ) := by
  rfl

@[simp, grind =]
theorem unimodularCesaroMean_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (N : ℕ) (γ : Fin N → Circle) (x : X) :
    unimodularCesaroMean T N γ x =
      (N : ℂ)⁻¹ • ∑ k : Fin N, (γ k : ℂ) • (T ^ (k : ℕ)) x := by
  simp [unimodularCesaroMean]

/-- **Cohen–Cuny–Eisner–Lin characterization**: a bounded linear operator `T` on a complex normed
space is strongly Cesàro bounded if and only if its unimodular Cesàro means
`unimodularCesaroMean T N γ` are uniformly bounded in operator norm over all `N ≥ 1` and
`γ : Fin N → Circle`. -/
theorem isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X} :
    IsStronglyCesaroBounded T ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ∀ γ : Fin N → Circle, ‖unimodularCesaroMean T N γ‖ ≤ M := by
  constructor
  · rintro ⟨C, hC, hSCB⟩
    refine ⟨C, hC.le, fun N hN γ ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun x ↦ ?_
    let y : X := unimodularCesaroMean T N γ x
    obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector'' ℂ y
    have hy_norm : ‖y‖ = ‖g y‖ := by
      have h1 : ‖g y‖ = ‖(‖y‖ : ℂ)‖ := congrArg norm hg_eval
      simpa using h1.symm
    have hgy_eq : g y = (N : ℂ)⁻¹ * ∑ k : Fin N, (γ k : ℂ) * g ((T ^ (k : ℕ)) x) := by
      simp [y, map_sum, smul_eq_mul]
    have hfin_sum : ∑ k : Fin N, ‖g ((T ^ (k : ℕ)) x)‖ =
        ∑ k ∈ Finset.range N, ‖g ((T ^ k) x)‖ :=
      Fin.sum_univ_eq_sum_range (fun k ↦ ‖g ((T ^ k) x)‖) N
    calc
      ‖unimodularCesaroMean T N γ x‖ = ‖g y‖ := hy_norm
      _ = (N : ℝ)⁻¹ * ‖∑ k : Fin N, (γ k : ℂ) * g ((T ^ (k : ℕ)) x)‖ := by
          rw [hgy_eq, norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖(γ k : ℂ) * g ((T ^ (k : ℕ)) x)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ = (N : ℝ)⁻¹ * ∑ k : Fin N, ‖g ((T ^ (k : ℕ)) x)‖ := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, Circle.norm_coe, one_mul]
      _ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖g ((T ^ k) x)‖ := by
          rw [hfin_sum]
      _ ≤ C * ‖x‖ * ‖g‖ := hSCB x g N hN
      _ ≤ C * ‖x‖ * 1 := by
          have hCx : 0 ≤ C * ‖x‖ := mul_nonneg hC.le (norm_nonneg x)
          exact mul_le_mul_of_nonneg_left hg_norm hCx
      _ = C * ‖x‖ := mul_one _
  · rintro ⟨M, hM0, hM⟩
    refine ⟨M + 1, by linarith, fun x xStar N hN ↦ ?_⟩
    let γ : Fin N → Circle := fun k ↦ phaseCircle (xStar ((T ^ (k : ℕ)) x))
    have hfin_sum : ∑ k : Fin N, ‖xStar ((T ^ (k : ℕ)) x)‖ =
        ∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖ :=
      Fin.sum_univ_eq_sum_range (fun k ↦ ‖xStar ((T ^ k) x)‖) N
    have heval : xStar (unimodularCesaroMean T N γ x) =
        (((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖ : ℝ) : ℂ) := by
      rw [unimodularCesaroMean_apply, map_smul, map_sum]
      simp only [map_smul, smul_eq_mul, γ, phaseCircle_mul_self]
      rw [← Complex.ofReal_sum, hfin_sum, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
    have hlhs : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖ =
        ‖xStar (unimodularCesaroMean T N γ x)‖ := by
      rw [heval, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    calc
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖xStar ((T ^ k) x)‖
          = ‖xStar (unimodularCesaroMean T N γ x)‖ := hlhs
      _ ≤ ‖xStar‖ * ‖unimodularCesaroMean T N γ x‖ := xStar.le_opNorm _
      _ ≤ ‖xStar‖ * (‖unimodularCesaroMean T N γ‖ * ‖x‖) := by
          gcongr
          exact (unimodularCesaroMean T N γ).le_opNorm x
      _ ≤ ‖xStar‖ * (M * ‖x‖) := by
          gcongr
          exact hM N hN γ
      _ = M * ‖x‖ * ‖xStar‖ := by ring
      _ ≤ (M + 1) * ‖x‖ * ‖xStar‖ := by
          have hprod : 0 ≤ ‖x‖ * ‖xStar‖ := mul_nonneg (norm_nonneg x) (norm_nonneg xStar)
          nlinarith

/-- **Cohen–Cuny–Eisner–Lin supremum characterization**: `T` is strongly Cesàro bounded if and
only if the `ENNReal` supremum of `‖unimodularCesaroMean T N γ‖₊` over `N ≥ 1` and
`γ : Fin N → Circle` is finite. -/
theorem isStronglyCesaroBounded_iff_iSup_unimodularCesaroMean_lt_top
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X} :
    IsStronglyCesaroBounded T ↔
      (⨆ (N : ℕ) (_ : 1 ≤ N) (γ : Fin N → Circle),
        (‖unimodularCesaroMean T N γ‖₊ : ENNReal)) < ⊤ :=
  isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le.trans <|
    exists_nnnorm_le_iff_iSup_lt_top fun N γ ↦ ‖unimodularCesaroMean T N γ‖₊

/-- Sufficient condition for failure of strong Cesàro boundedness: if `unimodularCesaroMean T N γ`
attains arbitrarily large operator norms as `N ≥ 1` and `γ` vary, then `T` is not strongly Cesàro
bounded. -/
theorem not_isStronglyCesaroBounded_of_unbounded_unimodularCesaroMean
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (h : ∀ M : ℝ, 0 ≤ M →
      ∃ N : ℕ, 1 ≤ N ∧ ∃ γ : Fin N → Circle, M < ‖unimodularCesaroMean T N γ‖) :
    ¬ IsStronglyCesaroBounded T := by
  rw [isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le]
  rintro ⟨M, hM0, hM⟩
  obtain ⟨N, hN, γ, hlt⟩ := h M hM0
  exact (hM N hN γ).not_gt hlt

/-! ### Eigenvector and intertwining API for Cesàro means -/

private lemma pow_apply_eigenvector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {v : X} {c : ℂ} (hv : T v = c • v) (k : ℕ) :
    (T ^ k) v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : ((T ^ (k + 1)) v) = T ((T ^ k) v) := by
      rw [pow_succ']
      rfl
    rw [hmul, ih, map_smul, hv, smul_smul, pow_succ]

/-- Action of `rotatedCesaroMean T m ζ` on an eigenvector `v` satisfying `T v = c • v`. -/
theorem rotatedCesaroMean_apply_eigenvector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {v : X} {c : ℂ} (hv : T v = c • v) (m : ℕ) (ζ : Circle) :
    rotatedCesaroMean T m ζ v = ((m : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) * c) ^ k) • v := by
  have hzeta : ((ζ : ℂ) • T) v = ((ζ : ℂ) * c) • v := by
    rw [smul_apply, hv, smul_smul]
  rw [rotatedCesaroMean_apply]
  have hsum : ∑ k ∈ Finset.Icc 1 m, (((ζ : ℂ) • T) ^ k) v =
      (∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) * c) ^ k) • v := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ pow_apply_eigenvector hzeta k
  rw [hsum, smul_smul]

/-- Action of `unimodularCesaroMean T N γ` on an eigenvector `v` satisfying `T v = c • v`. -/
theorem unimodularCesaroMean_apply_eigenvector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {v : X} {c : ℂ} (hv : T v = c • v) (N : ℕ) (γ : Fin N → Circle) :
    unimodularCesaroMean T N γ v =
      ((N : ℂ)⁻¹ * ∑ k : Fin N, (γ k : ℂ) * c ^ (k : ℕ)) • v := by
  rw [unimodularCesaroMean_apply]
  have hsum : ∑ k : Fin N, (γ k : ℂ) • (T ^ (k : ℕ)) v =
      (∑ k : Fin N, (γ k : ℂ) * c ^ (k : ℕ)) • v := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_apply_eigenvector hv (k : ℕ), smul_smul]
  rw [hsum, smul_smul]

private lemma comp_pow_intertwine {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} {J : Y →L[ℂ] X}
    (hJ : T.comp J = J.comp S) (k : ℕ) : (T ^ k).comp J = J.comp (S ^ k) := by
  induction k with
  | zero => ext y; simp
  | succ k ih =>
    ext y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pow_succ', pow_succ']
    change T ((T ^ k) (J y)) = J (S ((S ^ k) y))
    have h1 := DFunLike.congr_fun hJ ((S ^ k) y)
    have h2 := DFunLike.congr_fun ih y
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h2, h1]

/-- Intertwining relation for `rotatedCesaroMean`: if `T.comp J = J.comp S`, then
`(rotatedCesaroMean T m ζ).comp J = J.comp (rotatedCesaroMean S m ζ)`. -/
theorem rotatedCesaroMean_comp_intertwine {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} {J : Y →L[ℂ] X}
    (hJ : T.comp J = J.comp S) (m : ℕ) (ζ : Circle) :
    (rotatedCesaroMean T m ζ).comp J = J.comp (rotatedCesaroMean S m ζ) := by
  have hJζ : ((ζ : ℂ) • T).comp J = J.comp ((ζ : ℂ) • S) := by
    ext y
    simpa using congrArg ((ζ : ℂ) • ·) (DFunLike.congr_fun hJ y)
  ext y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rotatedCesaroMean_apply,
    rotatedCesaroMean_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ DFunLike.congr_fun (comp_pow_intertwine hJζ k) y

/-- Intertwining relation for `unimodularCesaroMean`: if `T.comp J = J.comp S`, then
`(unimodularCesaroMean T N γ).comp J = J.comp (unimodularCesaroMean S N γ)`. -/
theorem unimodularCesaroMean_comp_intertwine {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} {J : Y →L[ℂ] X}
    (hJ : T.comp J = J.comp S) (N : ℕ) (γ : Fin N → Circle) :
    (unimodularCesaroMean T N γ).comp J = J.comp (unimodularCesaroMean S N γ) := by
  ext y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, unimodularCesaroMean_apply,
    unimodularCesaroMean_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]
  congr 1
  exact DFunLike.congr_fun (comp_pow_intertwine hJ (k : ℕ)) y

/-! ### Implication and contraction/dilation benchmarks -/

/-- Every strongly Cesàro bounded operator on a complex normed space is uniformly Kreiss bounded. -/
theorem IsStronglyCesaroBounded.isUniformlyKreissBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : IsStronglyCesaroBounded T) : IsUniformlyKreissBounded T := by
  obtain ⟨M, hM0, hM⟩ := isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le.mp hT
  refine isUniformlyKreissBounded_iff_exists_norm_rotatedCesaroMean_le.mpr
    ⟨2 * M + 1, by positivity, fun m hm ζ ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm))
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let γ : Fin (m + 1) → Circle := fun k ↦ ζ ^ (k : ℕ)
  have hN_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k =
        ((m + 1 : ℕ) : ℂ) • unimodularCesaroMean T (m + 1) γ - (1 : X →L[ℂ] X) := by
    have hunim :
        ((m + 1 : ℕ) : ℂ) • unimodularCesaroMean T (m + 1) γ =
          (1 : X →L[ℂ] X) + ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k := by
      rw [unimodularCesaroMean_def, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
      calc
        ∑ k : Fin (m + 1), (γ k : ℂ) • T ^ (k : ℕ)
            = ∑ k : Fin (m + 1), ((ζ : ℂ) • T) ^ (k : ℕ) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [γ, smul_pow]
        _ = ∑ k ∈ Finset.range (m + 1), ((ζ : ℂ) • T) ^ k := Fin.sum_univ_eq_sum_range _ (m + 1)
        _ = (1 : X →L[ℂ] X) + ∑ j ∈ Finset.range m, ((ζ : ℂ) • T) ^ (j + 1) := by
            rw [Finset.sum_range_succ', add_comm, pow_zero]
        _ = (1 : X →L[ℂ] X) + ∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k := by
            rw [sum_Icc_one_eq_sum_range]
    rw [hunim, add_sub_cancel_left]
  have hnorm_sum :
      ‖∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k‖ ≤ (2 * M + 1) * (m : ℝ) := by
    rw [hsum_eq]
    calc
      ‖((m + 1 : ℕ) : ℂ) • unimodularCesaroMean T (m + 1) γ - (1 : X →L[ℂ] X)‖
          ≤ ‖((m + 1 : ℕ) : ℂ) • unimodularCesaroMean T (m + 1) γ‖ + ‖(1 : X →L[ℂ] X)‖ :=
            norm_sub_le _ _
      _ = ((m : ℝ) + 1) * ‖unimodularCesaroMean T (m + 1) γ‖ + ‖(1 : X →L[ℂ] X)‖ := by
          rw [norm_smul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      _ ≤ ((m : ℝ) + 1) * M + 1 := by
          gcongr
          · exact hM (m + 1) (Nat.le_add_left 1 m) γ
          · exact norm_one_clm_le
      _ ≤ (2 * M + 1) * (m : ℝ) := by nlinarith
  rw [rotatedCesaroMean_def, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    (m : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 m, ((ζ : ℂ) • T) ^ k‖
        ≤ (m : ℝ)⁻¹ * ((2 * M + 1) * (m : ℝ)) := by gcongr
    _ = 2 * M + 1 := by field_simp [hm_pos.ne']

/-- Every contraction (`‖T‖ ≤ 1`) on a complex normed space is strongly Cesàro bounded. -/
theorem isStronglyCesaroBounded_of_norm_le_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : ‖T‖ ≤ 1) : IsStronglyCesaroBounded T := by
  refine isStronglyCesaroBounded_iff_exists_norm_unimodularCesaroMean_le.mpr
    ⟨1, zero_le_one, fun N hN γ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN))
  rw [unimodularCesaroMean_def, norm_smul, norm_inv, Complex.norm_natCast]
  have hsum_le : ‖∑ k : Fin N, (γ k : ℂ) • T ^ (k : ℕ)‖ ≤ (N : ℝ) := by
    calc
      ‖∑ k : Fin N, (γ k : ℂ) • T ^ (k : ℕ)‖
          ≤ ∑ k : Fin N, ‖(γ k : ℂ) • T ^ (k : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Circle.norm_coe, one_mul]
          exact norm_pow_clm_le_one hT (k : ℕ)
      _ = (N : ℝ) := by simp
  calc
    (N : ℝ)⁻¹ * ‖∑ k : Fin N, (γ k : ℂ) • T ^ (k : ℕ)‖
        ≤ (N : ℝ)⁻¹ * (N : ℝ) := by gcongr
    _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- Every contraction (`‖T‖ ≤ 1`) on a complex normed space is uniformly Kreiss bounded. -/
theorem isUniformlyKreissBounded_of_norm_le_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : ‖T‖ ≤ 1) : IsUniformlyKreissBounded T :=
  (isStronglyCesaroBounded_of_norm_le_one hT).isUniformlyKreissBounded

/-- The dilation operator `(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ` on `ℂ` is not uniformly Kreiss
bounded. -/
theorem not_isUniformlyKreissBounded_two_smul_id :
    ¬ IsUniformlyKreissBounded ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  rintro ⟨C, hC, hKreiss⟩
  let T : ℂ →L[ℂ] ℂ := (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hT_one : T (1 : ℂ) = (2 : ℂ) • (1 : ℂ) := by simp [T]
  let n : ℕ := Nat.ceil (2 * C)
  have hz : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  have hbound := hKreiss n (2 : ℂ) hz
  have heval :
      ((∑ k ∈ Finset.range (n + 1), (2 : ℂ) ^ (-((k : ℤ) + 1)) • T ^ k) (1 : ℂ)) =
        (((n : ℂ) + 1) / 2) := by
    rw [sum_apply]
    have hterm : ∀ k : ℕ, ((2 : ℂ) ^ (-((k : ℤ) + 1)) • T ^ k) (1 : ℂ) = (2 : ℂ)⁻¹ := by
      intro k
      rw [smul_apply, pow_apply_eigenvector hT_one k, smul_smul, smul_eq_mul, mul_one]
      have hneg : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [hneg, zpow_neg, zpow_natCast, pow_succ', mul_inv, inv_mul_cancel_right₀ (by norm_num)]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  have hlhs : ((n : ℝ) + 1) / 2 ≤
      ‖∑ k ∈ Finset.range (n + 1), (2 : ℂ) ^ (-((k : ℤ) + 1)) • T ^ k‖ := by
    have h1 := (∑ k ∈ Finset.range (n + 1), (2 : ℂ) ^ (-((k : ℤ) + 1)) • T ^ k).le_opNorm (1 : ℂ)
    rw [heval, norm_one, mul_one] at h1
    have hnorm : ‖((n : ℂ) + 1) / 2‖ = ((n : ℝ) + 1) / 2 := by
      have hcast : ((n : ℂ) + 1) / 2 = ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rwa [hnorm] at h1
  have hrhs : C / (‖(2 : ℂ)‖ - 1) = C := by norm_num
  have hle : ((n : ℝ) + 1) / 2 ≤ C := hlhs.trans (hrhs ▸ hbound)
  have hceil : 2 * C ≤ (n : ℝ) := Nat.le_ceil (2 * C)
  linarith

/-- The dilation operator `(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ` on `ℂ` is not strongly Cesàro
bounded. -/
theorem not_isStronglyCesaroBounded_two_smul_id :
    ¬ IsStronglyCesaroBounded ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) :=
  fun h ↦ not_isUniformlyKreissBounded_two_smul_id h.isUniformlyKreissBounded

end Papers.arxiv_2609_29679
