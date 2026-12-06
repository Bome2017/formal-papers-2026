module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Manaswi
   Paraashar, and Nitin Saurabh, "Hardness Condensation for Decision Tree Measures by Restrictions",
   arXiv:2602.00754v1, https://arxiv.org/abs/2602.00754v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Sensitivity Bounds (`fact:lambda-s`, `lem:sens-thm`, `lem:sens-lambda`)

This module formalizes the spectral sensitivity inequalities from Section 2 (`sec:prelims`) of
arXiv:2602.00754v1 ("Hardness Condensation for Decision Tree Measures by Restrictions"):

* `Papers.arxiv_2602_00754.spectralSensitivity_le_sensitivity_recall`: `λ(f) ≤ s(f)`
  (`fact:lambda-s`).
* `Papers.arxiv_2602_00754.degree_le_spectralSensitivity_sq_recall`: `deg(f) ≤ λ(f)²`
  (`lem:sens-thm`).
* `Papers.arxiv_2602_00754.sensitivity_le_spectralSensitivity_sq`: `s(f) ≤ λ(f)²`
  (`lem:sens-lambda`), proved via the star-graph eigenvector on an input attaining `s(f)`.
* `Papers.arxiv_2602_00754.one_sub_two_mul_mul_spectralSensitivity_le_approxDegree` and
  `Papers.arxiv_2602_00754.spectralSensitivity_le_five_mul_approxDegree`:
  `(1 - 2ε) λ(f) ≤ (1 + 2ε) adeg_ε(f)` and in particular `λ(f) ≤ 5 adeg(f)` (`lem:lambda-adeg`),
  proved unconditionally under standard Lean axioms via the hypercube unitary rotation
  `(cos(φ/2) I + i sin(φ/2) X)^{⊗ n}` and Schur's polynomial inequality.
* `Papers.arxiv_2602_00754.degree_le_twenty_five_mul_approxDegree_sq`:
  `deg(f) ≤ 25 adeg(f)²`.
-/

public section

open scoped NNReal
open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

variable {n : ℕ}

/-- **Fact `fact:lambda-s`** (Huang 2019): `λ(f) ≤ s(f)`. -/
theorem spectralSensitivity_le_sensitivity_recall (f : BooleanFunction n) :
    spectralSensitivity f ≤ sensitivity f :=
  BitString.spectralSensitivity_le_sensitivity f

/-- **Lemma `lem:sens-thm`** (Huang 2019): `deg(f) ≤ λ(f)²`. -/
theorem degree_le_spectralSensitivity_sq_recall (f : BooleanFunction n) :
    (degree f : ℝ) ≤ spectralSensitivity f ^ 2 :=
  QueryComplexity.degree_le_spectralSensitivity_sq f

/-! ### `s(f) ≤ λ(f)²` (`lem:sens-lambda`) -/

/-- **Lemma `lem:sens-lambda`** (Aaronson–Ben-David–Kothari–Rao–Tal 2021): `s(f) ≤ λ(f)²`.
Witnessed by the star subgraph centered at an input attaining `s(f)`. -/
theorem sensitivity_le_spectralSensitivity_sq (f : BooleanFunction n) :
    (sensitivity f : ℝ) ≤ spectralSensitivity f ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos (sensitivity f) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    positivity
  obtain ⟨x₀, -, hx₀⟩ := exists_mem_eq_sup univ univ_nonempty (sensitivityAt f)
  set s := sensitivityAt f x₀
  have hs_eq : s = sensitivity f := hx₀.symm
  have hs_pos : 0 < s := hs_eq ▸ hpos
  have hsqrt_pos : 0 < √(s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs_pos)
  let N := (sensitiveCoords f x₀).image fun i ↦ Function.update x₀ i (!x₀ i)
  let v : BitString n → ℝ := fun y ↦
    if y = x₀ then √(s : ℝ) else if y ∈ N then 1 else 0
  have hv_nonneg : 0 ≤ v := fun y ↦ by
    simp only [v]
    split_ifs <;> positivity
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrFun h x₀
    simp only [v, ↓reduceIte, Pi.zero_apply] at this
    exact hsqrt_pos.ne' this
  have hx₀_notMem : x₀ ∉ N := by
    intro h
    obtain ⟨i, -, hi⟩ := mem_image.mp h
    have := congrFun hi i
    simp only [Function.update_self] at this
    cases hx : x₀ i <;> simp [hx] at this
  have hle : √(s : ℝ) ≤ spectralSensitivity f := by
    refine le_spectralSensitivity_of_le_sum hv_nonneg hv_ne fun y ↦ ?_
    by_cases hy0 : y = x₀
    · subst hy0
      simp only [v, ↓reduceIte]
      rw [Real.mul_self_sqrt (Nat.cast_nonneg s)]
      have hterm : ∀ i ∈ sensitiveCoords f y, v (Function.update y i (!y i)) = 1 := fun i hi ↦ by
        have hmem : Function.update y i (!y i) ∈ N := mem_image.mpr ⟨i, hi, rfl⟩
        have hne : Function.update y i (!y i) ≠ y := fun h ↦ hx₀_notMem (h ▸ hmem)
        simp [v, hne, hmem]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
      rfl
    · by_cases hyN : y ∈ N
      · simp only [v, hy0, ↓reduceIte, hyN, mul_one]
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hyN
        have hi' : i ∈ sensitiveCoords f (Function.update x₀ i (!x₀ i)) :=
          mem_sensitiveCoords.mpr
            (isSensitiveCoord_update_not_iff.mpr (mem_sensitiveCoords.mp hi))
        have hback : Function.update (Function.update x₀ i (!x₀ i)) i
            (!(Function.update x₀ i (!x₀ i) i)) = x₀ := by
          simp
        calc
          √(s : ℝ) = v x₀ := by simp [v]
          _ = v (Function.update (Function.update x₀ i (!x₀ i)) i
                (!(Function.update x₀ i (!x₀ i) i))) := by rw [hback]
          _ ≤ ∑ j ∈ sensitiveCoords f (Function.update x₀ i (!x₀ i)),
                v (Function.update (Function.update x₀ i (!x₀ i)) j
                  (!(Function.update x₀ i (!x₀ i) j))) :=
              single_le_sum (f := fun j ↦ v (Function.update (Function.update x₀ i (!x₀ i)) j
                (!(Function.update x₀ i (!x₀ i) j)))) (fun j _ ↦ hv_nonneg _) hi'
      · simp only [v, hy0, ↓reduceIte, hyN, mul_zero]
        exact sum_nonneg fun _ _ ↦ hv_nonneg _
  rw [← hs_eq]
  calc
    (s : ℝ) = √(s : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg s)).symm
    _ ≤ spectralSensitivity f ^ 2 := by gcongr

/-! ### `λ(f) = O(adeg(f))` (`lem:lambda-adeg`) -/

section SpectralApproxDegree

/-- Single-bit unitary rotation entry `(cos θ I + i sin θ X)_{a, b}`. -/
private noncomputable def bitRot (θ : ℝ) (a b : Bool) : ℂ :=
  if a = b then (Real.cos θ : ℂ) else Complex.I * (Real.sin θ : ℂ)

/-- Tensor-product kernel `K(θ, z, x) = ∏_i bitRot θ (z i) (x i)` of
`(cos θ I + i sin θ X)^{⊗ n}`. -/
private noncomputable def cubeRot (θ : ℝ) (z x : BitString n) : ℂ :=
  ∏ i : Fin n, bitRot θ (z i) (x i)

/-- Single-bit orthogonality of `bitRot θ`. -/
private theorem sum_conj_bitRot_mul_bitRot (θ : ℝ) (a b : Bool) :
    ∑ c : Bool, starRingEnd ℂ (bitRot θ c a) * bitRot θ c b = if a = b then 1 else 0 := by
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool, bitRot, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul]
  · linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * hI
  · ring
  · ring
  · linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * hI

/-- Single-bit conjugation of the Pauli `Z` operator `signVal` by `bitRot θ`. -/
private theorem sum_conj_bitRot_mul_signVal_mul_bitRot (θ : ℝ) (a b : Bool) :
    ∑ c : Bool, starRingEnd ℂ (bitRot θ c a) * (signVal c : ℂ) * bitRot θ c b =
      (signVal a : ℂ) *
        if a = b then (Real.cos (2 * θ) : ℂ) else Complex.I * (Real.sin (2 * θ) : ℂ) := by
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool, bitRot, signVal, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_one,
      Complex.ofReal_neg, hcos, hsin]
  · linear_combination (Real.sin θ : ℂ) ^ 2 * hI
  · ring
  · ring
  · linear_combination -(Real.sin θ : ℂ) ^ 2 * hI

/-- The hypercube rotation preserves `ℓ²` norms. -/
private theorem sum_norm_sq_cubeRot (θ : ℝ) (v : BitString n → ℝ) :
    ∑ z : BitString n, ‖∑ x : BitString n, cubeRot θ z x * (v x : ℂ)‖ ^ 2 =
      ∑ x : BitString n, v x ^ 2 := by
  -- Expand `‖w‖² = re (conj w * w)` and sum over `z` using orthogonality of `cubeRot`.
  have hcomplex :
      (∑ z : BitString n,
          starRingEnd ℂ (∑ x : BitString n, cubeRot θ z x * (v x : ℂ)) *
            (∑ y : BitString n, cubeRot θ z y * (v y : ℂ))) =
        ∑ x : BitString n, (v x : ℂ) ^ 2 := by
    calc
      ∑ z : BitString n,
          starRingEnd ℂ (∑ x : BitString n, cubeRot θ z x * (v x : ℂ)) *
            (∑ y : BitString n, cubeRot θ z y * (v y : ℂ))
        = ∑ z : BitString n, ∑ x : BitString n, ∑ y : BitString n,
            starRingEnd ℂ (cubeRot θ z x) * cubeRot θ z y * ((v x : ℂ) * (v y : ℂ)) := by
          refine sum_congr rfl fun z _ ↦ ?_
          rw [map_sum, sum_mul]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          simp only [map_mul, Complex.conj_ofReal]
          ring
      _ = ∑ x : BitString n, ∑ y : BitString n,
            (∑ z : BitString n, starRingEnd ℂ (cubeRot θ z x) * cubeRot θ z y) *
              ((v x : ℂ) * (v y : ℂ)) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ ↦ (sum_mul _ _ _).symm
      _ = ∑ x : BitString n, ∑ y : BitString n,
            (if x = y then (1 : ℂ) else 0) * ((v x : ℂ) * (v y : ℂ)) := by
          refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
          congr 1
          calc
            ∑ z : BitString n, starRingEnd ℂ (cubeRot θ z x) * cubeRot θ z y
              = ∑ z : BitString n,
                  ∏ i : Fin n, starRingEnd ℂ (bitRot θ (z i) (x i)) * bitRot θ (z i) (y i) :=
                sum_congr rfl fun z _ ↦ by
                  simp only [cubeRot, map_prod, prod_mul_distrib]
            _ = ∏ i : Fin n,
                  ∑ c : Bool, starRingEnd ℂ (bitRot θ c (x i)) * bitRot θ c (y i) :=
                (Fintype.prod_sum fun i c ↦
                  starRingEnd ℂ (bitRot θ c (x i)) * bitRot θ c (y i)).symm
            _ = ∏ i : Fin n, if x i = y i then (1 : ℂ) else 0 :=
                prod_congr rfl fun i _ ↦ sum_conj_bitRot_mul_bitRot θ (x i) (y i)
            _ = if x = y then 1 else 0 := by
                rw [prod_boole]
                simp [funext_iff]
      _ = ∑ x : BitString n, (v x : ℂ) ^ 2 := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_eq_single x]
          · simp [sq]
          · intro y _ hyx; simp [hyx.symm]
          · simp
  have hre := congrArg Complex.re hcomplex
  have hlhs :
      (∑ z : BitString n,
          starRingEnd ℂ (∑ x : BitString n, cubeRot θ z x * (v x : ℂ)) *
            (∑ y : BitString n, cubeRot θ z y * (v y : ℂ))).re =
        ∑ z : BitString n, ‖∑ x : BitString n, cubeRot θ z x * (v x : ℂ)‖ ^ 2 := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs : (∑ x : BitString n, (v x : ℂ) ^ 2).re = ∑ x : BitString n, v x ^ 2 := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    norm_cast
  linarith

/-- The coordinates where `x` and `y` differ. -/
private def diffCoords (x y : BitString n) : Finset (Fin n) :=
  univ.filter fun i ↦ x i ≠ y i

/-- Conjugating the diagonal operator `chi ℝ S` by `cubeRot (φ / 2)` yields the explicit
trigonometric matrix entry. -/
private theorem sum_conj_cubeRot_mul_chi_mul_cubeRot (φ : ℝ) (S : Finset (Fin n))
    (x y : BitString n) :
    ∑ z : BitString n,
        starRingEnd ℂ (cubeRot (φ / 2) z x) * (chi ℝ S z : ℂ) * cubeRot (φ / 2) z y =
      if diffCoords x y ⊆ S then
        (chi ℝ S x : ℂ) * (Real.cos φ : ℂ) ^ (#S - #(diffCoords x y)) *
          (Complex.I * (Real.sin φ : ℂ)) ^ #(diffCoords x y)
      else 0 := by
  have h2 : 2 * (φ / 2) = φ := by ring
  have hprod_chi (z : BitString n) :
      (chi ℝ S z : ℂ) = ∏ i : Fin n, if i ∈ S then (signVal (z i) : ℂ) else 1 := by
    rw [chi_eq_prod_signVal, Complex.ofReal_prod, prod_ite, prod_const_one, mul_one]
    refine prod_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  have hstep :
      ∑ z : BitString n,
          starRingEnd ℂ (cubeRot (φ / 2) z x) * (chi ℝ S z : ℂ) * cubeRot (φ / 2) z y =
        ∏ i : Fin n,
          if i ∈ S then
            (signVal (x i) : ℂ) *
              if x i = y i then (Real.cos φ : ℂ) else Complex.I * (Real.sin φ : ℂ)
          else if x i = y i then 1 else 0 := by
    calc
      ∑ z : BitString n,
          starRingEnd ℂ (cubeRot (φ / 2) z x) * (chi ℝ S z : ℂ) * cubeRot (φ / 2) z y
        = ∑ z : BitString n,
            ∏ i : Fin n,
              starRingEnd ℂ (bitRot (φ / 2) (z i) (x i)) *
                (if i ∈ S then (signVal (z i) : ℂ) else 1) * bitRot (φ / 2) (z i) (y i) := by
          refine sum_congr rfl fun z _ ↦ ?_
          rw [cubeRot, cubeRot, hprod_chi, map_prod, ← prod_mul_distrib, ← prod_mul_distrib]
      _ = ∏ i : Fin n, ∑ c : Bool,
            starRingEnd ℂ (bitRot (φ / 2) c (x i)) *
              (if i ∈ S then (signVal c : ℂ) else 1) * bitRot (φ / 2) c (y i) :=
          (Fintype.prod_sum fun i c ↦
            starRingEnd ℂ (bitRot (φ / 2) c (x i)) *
              (if i ∈ S then (signVal c : ℂ) else 1) * bitRot (φ / 2) c (y i)).symm
      _ = _ := by
          refine prod_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]
            simpa only [h2] using sum_conj_bitRot_mul_signVal_mul_bitRot (φ / 2) (x i) (y i)
          · simp only [hi, ↓reduceIte, mul_one]
            exact sum_conj_bitRot_mul_bitRot (φ / 2) (x i) (y i)
  rw [hstep]
  by_cases hsub : diffCoords x y ⊆ S
  · simp only [hsub, ↓reduceIte]
    have hsplit :
        (∏ i : Fin n,
          if i ∈ S then
            (signVal (x i) : ℂ) *
              if x i = y i then (Real.cos φ : ℂ) else Complex.I * (Real.sin φ : ℂ)
          else if x i = y i then 1 else 0) =
        ∏ i ∈ S, (signVal (x i) : ℂ) *
          if x i = y i then (Real.cos φ : ℂ) else Complex.I * (Real.sin φ : ℂ) := by
      rw [← prod_subset (subset_univ S)]
      · refine prod_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hiS
        have hxy : x i = y i := by
          by_contra hne
          exact hiS (hsub (mem_filter.mpr ⟨mem_univ i, hne⟩))
        simp [hiS, hxy]
    rw [hsplit, prod_mul_distrib, ← Complex.ofReal_prod, ← chi_eq_prod_signVal, mul_assoc]
    congr 1
    rw [prod_ite, prod_const, prod_const]
    have h1 : S.filter (fun i ↦ x i = y i) = S \ diffCoords x y := by
      ext i; simp [diffCoords]
    have h2' : S.filter (fun i ↦ ¬ x i = y i) = diffCoords x y := by
      ext i
      simp only [mem_filter, diffCoords, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub (mem_filter.mpr ⟨mem_univ i, h⟩), h⟩⟩
    rw [h1, h2', card_sdiff_of_subset hsub]
  · simp only [hsub, ↓reduceIte]
    rw [subset_iff] at hsub
    push Not at hsub
    obtain ⟨i₀, hi₀D, hi₀S⟩ := hsub
    have hne : x i₀ ≠ y i₀ := (mem_filter.mp hi₀D).2
    exact prod_eq_zero (mem_univ i₀) (by simp [hi₀S, hne])

/-- Imaginary part of `(I * s)^k` vanishes for even `k` and equals `(-1)^m s^{2m+1}` for
`k = 2m + 1`. -/
private theorem im_ofReal_mul_I_mul_pow (c s : ℝ) (k : ℕ) :
    ((c : ℂ) * (Complex.I * (s : ℂ)) ^ k).im =
      if Odd k then (-1 : ℝ) ^ (k / 2) * c * s ^ k else 0 := by
  rw [mul_pow, ← mul_assoc]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    simp only [hnot, ↓reduceIte]
    rw [← two_mul, pow_mul, Complex.I_sq]
    norm_cast
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [hodd, ↓reduceIte, hdiv]
    rw [pow_succ, pow_mul, Complex.I_sq]
    have h1 : (c : ℂ) * ((-1 : ℂ) ^ m * Complex.I) * (s : ℂ) ^ (2 * m + 1) =
        (((c * (-1 : ℝ) ^ m * s ^ (2 * m + 1) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.mul_I_im, Complex.ofReal_re]
    ring

/-- The bipartite bilinear-form bound: for nonnegative `u` supported on `f⁻¹(0)` and nonnegative
`v` supported on `f⁻¹(1)`, a degree-`D` `ε`-approximation (`2ε < 1`) yields
`(1 - 2ε) ⟨u, A_f v⟩ ≤ (1 + 2ε) D ‖u‖ ‖v‖`. -/
private theorem one_sub_two_mul_mul_sum_sensitive_le_of_bipartite {f : BooleanFunction n}
    {p : BitString n → ℝ} {D : ℕ} (hp : p ∈ lowDegree ℝ (Fin n) D) {ε : ℝ}
    (hpf : ∀ x, |p x - bitVal ℝ (f x)| ≤ ε) (hε : 2 * ε < 1)
    {u v : BitString n → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu0 : ∀ x, f x = true → u x = 0) (hv1 : ∀ x, f x = false → v x = 0) :
    (1 - 2 * ε) * ∑ x : BitString n, ∑ i ∈ sensitiveCoords f x,
        u x * v (Function.update x i (!x i)) ≤
      (1 + 2 * ε) * (D : ℝ) * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
  classical
  have hε_nonneg : 0 ≤ ε := (abs_nonneg _).trans (hpf fun _ ↦ false)
  -- Center `r(x) = p(x) - 1/2`: `|r(x)| ≤ 1/2 + ε` and `r(y) - r(x) ≥ 1 - 2ε` across 0→1 edges.
  let r : BitString n → ℝ := fun x ↦ p x - 1 / 2
  have hr_deg : r ∈ lowDegree ℝ (Fin n) D :=
    Submodule.sub_mem _ hp (const_mem_lowDegree D (1 / 2))
  have hr_abs (x : BitString n) : |r x| ≤ 1 / 2 + ε := by
    have h1 := abs_le.mp (hpf x)
    simp only [r]
    cases hfx : f x <;> simp only [hfx, bitVal_false, bitVal_true] at h1 <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr_gap {x y : BitString n} (hx : f x = false) (hy : f y = true) :
      1 - 2 * ε ≤ r y - r x := by
    have h1 := abs_le.mp (hpf x)
    have h2 := abs_le.mp (hpf y)
    simp only [hx, hy, bitVal_false, bitVal_true] at h1 h2
    simp only [r]
    linarith
  -- Case `D = 0`: `r` is constant, so `f` is constant and the LHS is 0.
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · have hzero : ∑ x : BitString n, ∑ i ∈ sensitiveCoords f x,
        u x * v (Function.update x i (!x i)) = 0 := by
      refine sum_eq_zero fun x _ ↦ sum_eq_zero fun i hi ↦ ?_
      have hsens : f (Function.update x i (!x i)) ≠ f x := mem_sensitiveCoords.mp hi
      cases hfx : f x with
      | true => simp [hu0 x hfx]
      | false =>
        have hfy : f (Function.update x i (!x i)) = true := by
          rw [hfx] at hsens; exact Bool.eq_true_of_not_eq_false hsens
        have hgap := hr_gap hfx hfy
        -- `r` has degree `0`, hence is constant.
        have hr_const : r (Function.update x i (!x i)) = r x := by
          have h1 := sum_fourierCoeff_mul_chi r (Function.update x i (!x i))
          have h2 := sum_fourierCoeff_mul_chi r x
          have hvanish : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff r S = 0 := fun S hS ↦
            fourierCoeff_eq_zero_of_mem_lowDegree hr_deg
              (card_pos.mpr (nonempty_iff_ne_empty.mpr hS))
          rw [sum_eq_single ∅ (fun S _ hS ↦ by simp [hvanish S hS]) (by simp)] at h1 h2
          simp only [chi_empty, mul_one] at h1 h2
          linarith
        linarith
    rw [hzero, mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  -- For `D > 0`, build the explicit polynomial `q` of `natDegree < D` with
  -- `sin φ * q.eval (cos φ) = Im ⟨W(φ/2) u, D_r (W(φ/2) v)⟩`.
  let q : Polynomial ℝ :=
    ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
      ∑ x : BitString n, ∑ y : BitString n,
        if diffCoords x y ⊆ S ∧ Odd #(diffCoords x y) then
          Polynomial.C (u x * v y * fourierCoeff r S * chi ℝ S x *
              (-1 : ℝ) ^ (#(diffCoords x y) / 2)) *
            Polynomial.X ^ (#S - #(diffCoords x y)) *
            (1 - Polynomial.X ^ 2) ^ (#(diffCoords x y) / 2)
        else 0
  have hq_deg : q.natDegree < D := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_).trans_lt
      (Nat.sub_lt hDpos one_pos)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ ↦
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ ↦ ?_
    split_ifs with hcond
    · obtain ⟨hsub, hodd⟩ := hcond
      have hSD : #S ≤ D := (mem_filter.mp hS).2
      have hDle : #(diffCoords x y) ≤ #S := card_le_card hsub
      have hDpos' : 1 ≤ #(diffCoords x y) := by
        obtain ⟨m, hm⟩ := hodd; omega
      have h1 : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
        Polynomial.natDegree_sub_le_of_le (Polynomial.natDegree_one.le.trans (Nat.zero_le 2))
          (Polynomial.natDegree_X_pow_le 2)
      set c : ℝ := u x * v y * fourierCoeff r S * chi ℝ S x * (-1 : ℝ) ^ (#(diffCoords x y) / 2)
      have hdeg_le :
          (Polynomial.C c * Polynomial.X ^ (#S - #(diffCoords x y)) *
            (1 - Polynomial.X ^ 2) ^ (#(diffCoords x y) / 2)).natDegree ≤
          (#S - #(diffCoords x y)) + 2 * (#(diffCoords x y) / 2) := by
        have h1' : (Polynomial.C c * Polynomial.X ^ (#S - #(diffCoords x y)) *
            (1 - Polynomial.X ^ 2) ^ (#(diffCoords x y) / 2)).natDegree ≤
            (Polynomial.C c * Polynomial.X ^ (#S - #(diffCoords x y))).natDegree +
              ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (#(diffCoords x y) / 2)).natDegree :=
          Polynomial.natDegree_mul_le
        have h2' : (Polynomial.C c * Polynomial.X ^ (#S - #(diffCoords x y))).natDegree ≤
            (Polynomial.X ^ (#S - #(diffCoords x y)) : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_C_mul_le c _
        have h3' : (Polynomial.X ^ (#S - #(diffCoords x y)) : Polynomial ℝ).natDegree ≤
            #S - #(diffCoords x y) := Polynomial.natDegree_X_pow_le _
        have h4' : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (#(diffCoords x y) / 2)).natDegree ≤
            #(diffCoords x y) / 2 * (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_pow_le
        have h5' := Nat.mul_le_mul_left (#(diffCoords x y) / 2) h1
        omega
      have hodd_eq : 2 * (#(diffCoords x y) / 2) + 1 = #(diffCoords x y) := by
        obtain ⟨m, hm⟩ := hodd; omega
      exact hdeg_le.trans (by omega)
    · simp
  -- Trigonometric identity: `sin φ * q.eval (cos φ) = Im ⟨W(φ/2) u, D_r (W(φ/2) v)⟩`.
  have htrig (φ : ℝ) :
      Real.sin φ * q.eval (Real.cos φ) =
        (∑ z : BitString n,
          starRingEnd ℂ (∑ x : BitString n, cubeRot (φ / 2) z x * (u x : ℂ)) *
            (r z : ℂ) * (∑ y : BitString n, cubeRot (φ / 2) z y * (v y : ℂ))).im := by
    -- Expand `r z = ∑_{#S ≤ D} fourierCoeff r S * chi ℝ S z`.
    have hr_exp (z : BitString n) :
        (r z : ℂ) = ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
          (fourierCoeff r S : ℂ) * (chi ℝ S z : ℂ) := by
      have hfull := (sum_fourierCoeff_mul_chi r z).symm
      rw [← sum_subset (filter_subset (fun S : Finset (Fin n) ↦ #S ≤ D) univ)] at hfull
      · exact_mod_cast hfull
      · intro S _ hnot
        have hlt : D < #S := by
          rw [mem_filter] at hnot; push Not at hnot; exact hnot (mem_univ S)
        simp [fourierCoeff_eq_zero_of_mem_lowDegree hr_deg hlt]
    have hexpand :
        (∑ z : BitString n,
          starRingEnd ℂ (∑ x : BitString n, cubeRot (φ / 2) z x * (u x : ℂ)) *
            (r z : ℂ) * (∑ y : BitString n, cubeRot (φ / 2) z y * (v y : ℂ))) =
        ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
          ∑ x : BitString n, ∑ y : BitString n,
            ((u x * v y * fourierCoeff r S : ℝ) : ℂ) *
              (∑ z : BitString n,
                starRingEnd ℂ (cubeRot (φ / 2) z x) * (chi ℝ S z : ℂ) * cubeRot (φ / 2) z y) := by
      calc
        _ = ∑ z : BitString n,
              ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
                ∑ x : BitString n, ∑ y : BitString n,
                  ((u x * v y * fourierCoeff r S : ℝ) : ℂ) *
                    (starRingEnd ℂ (cubeRot (φ / 2) z x) * (chi ℝ S z : ℂ) *
                      cubeRot (φ / 2) z y) := by
            refine sum_congr rfl fun z _ ↦ ?_
            rw [hr_exp z, map_sum, sum_mul, sum_mul]
            refine (sum_congr rfl fun x _ ↦ ?_).trans sum_comm
            conv_lhs => arg 1; rw [mul_sum]
            rw [sum_mul]
            refine sum_congr rfl fun S _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun y _ ↦ ?_
            simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
            ring
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun S _ ↦ ?_
            rw [sum_comm]
            refine sum_congr rfl fun x _ ↦ ?_
            rw [sum_comm]
            refine sum_congr rfl fun y _ ↦ (mul_sum _ _ _).symm
    rw [hexpand, Complex.im_sum]
    simp only [q, Polynomial.eval_finsetSum]
    conv_lhs => rw [mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [Complex.im_sum]
    conv_lhs => rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Complex.im_sum]
    conv_lhs => rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_conj_cubeRot_mul_chi_mul_cubeRot]
    by_cases hsub : diffCoords x y ⊆ S
    · simp only [hsub, ↓reduceIte]
      have hreassoc :
          ((u x * v y * fourierCoeff r S : ℝ) : ℂ) *
            ((chi ℝ S x : ℂ) * (Real.cos φ : ℂ) ^ (#S - #(diffCoords x y)) *
              (Complex.I * (Real.sin φ : ℂ)) ^ #(diffCoords x y)) =
          ((u x * v y * fourierCoeff r S * chi ℝ S x *
              Real.cos φ ^ (#S - #(diffCoords x y)) : ℝ) : ℂ) *
            (Complex.I * (Real.sin φ : ℂ)) ^ #(diffCoords x y) := by
        push_cast; ring
      rw [hreassoc, im_ofReal_mul_I_mul_pow]
      by_cases hodd : Odd #(diffCoords x y)
      · simp only [hodd, and_self, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
        have h1cos : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq φ]
        rw [h1cos, ← pow_mul]
        have hexp : #(diffCoords x y) = 2 * (#(diffCoords x y) / 2) + 1 := by
          obtain ⟨m, hm⟩ := hodd; omega
        have hsin_pow : Real.sin φ * Real.sin φ ^ (2 * (#(diffCoords x y) / 2)) =
            Real.sin φ ^ #(diffCoords x y) := by
          conv_rhs => rw [hexp, pow_succ]
          ring
        linear_combination
          (u x * v y * fourierCoeff r S * chi ℝ S x * Real.cos φ ^ (#S - #(diffCoords x y)) *
            (-1 : ℝ) ^ (#(diffCoords x y) / 2)) * hsin_pow
      · simp only [hodd, and_false, ↓reduceIte, Polynomial.eval_zero, mul_zero]
    · simp only [hsub, false_and, ↓reduceIte, mul_zero, Complex.zero_im,
        Polynomial.eval_zero, mul_zero]
  -- Uniform bound `√(1 - t²) |q(t)| ≤ (1/2 + ε) ‖u‖ ‖v‖` on `[-1, 1]`.
  have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * |q.eval t| ≤ (1 / 2 + ε) * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
    intro t ht
    set φ := Real.arccos t
    have hcos : Real.cos φ = t := Real.cos_arccos ht.1 ht.2
    have hsin : Real.sin φ = √(1 - t ^ 2) := Real.sin_arccos t
    have hsin_nonneg : 0 ≤ Real.sin φ := hsin ▸ Real.sqrt_nonneg _
    rw [← hsin, ← hcos, ← abs_of_nonneg hsin_nonneg, ← abs_mul, htrig φ]
    let Wu : BitString n → ℂ := fun z ↦ ∑ x, cubeRot (φ / 2) z x * (u x : ℂ)
    let Wv : BitString n → ℂ := fun z ↦ ∑ y, cubeRot (φ / 2) z y * (v y : ℂ)
    calc
      |(∑ z : BitString n, starRingEnd ℂ (Wu z) * (r z : ℂ) * Wv z).im|
        ≤ ‖∑ z : BitString n, starRingEnd ℂ (Wu z) * (r z : ℂ) * Wv z‖ :=
          Complex.abs_im_le_norm _
      _ ≤ ∑ z : BitString n, ‖starRingEnd ℂ (Wu z) * (r z : ℂ) * Wv z‖ := norm_sum_le _ _
      _ ≤ ∑ z : BitString n, (1 / 2 + ε) * (‖Wu z‖ * ‖Wv z‖) := by
          refine sum_le_sum fun z _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
          have hrz := hr_abs z
          have h0 : 0 ≤ ‖Wu z‖ * ‖Wv z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          nlinarith
      _ = (1 / 2 + ε) * ∑ z : BitString n, ‖Wu z‖ * ‖Wv z‖ := (mul_sum _ _ _).symm
      _ ≤ (1 / 2 + ε) * (√(∑ z : BitString n, ‖Wu z‖ ^ 2) * √(∑ z : BitString n, ‖Wv z‖ ^ 2)) := by
          gcongr
          exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun z ↦ ‖Wu z‖) (fun z ↦ ‖Wv z‖)
      _ = (1 / 2 + ε) * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
          rw [sum_norm_sq_cubeRot (φ / 2) u, sum_norm_sq_cubeRot (φ / 2) v, mul_assoc]
  -- Apply Schur's inequality at `t = 1`.
  have hschur := Polynomial.abs_eval_le_mul_of_sqrt_mul_abs_eval_le hDpos hq_deg hbound
    (x := 1) ⟨by norm_num, le_rfl⟩
  -- Evaluate `q.eval 1` directly: only Hamming-distance-1 pairs survive.
  have hq1 :
      q.eval 1 =
        (1 / 2 : ℝ) * ∑ x : BitString n, ∑ i : Fin n,
          u x * v (Function.update x i (!x i)) * (r x - r (Function.update x i (!x i))) := by
    have hterm_one (S : Finset (Fin n)) (x y : BitString n) :
        (if diffCoords x y ⊆ S ∧ Odd #(diffCoords x y) then
          Polynomial.C (u x * v y * fourierCoeff r S * chi ℝ S x *
              (-1 : ℝ) ^ (#(diffCoords x y) / 2)) *
            Polynomial.X ^ (#S - #(diffCoords x y)) *
            (1 - Polynomial.X ^ 2) ^ (#(diffCoords x y) / 2)
        else 0).eval 1 =
        if diffCoords x y ⊆ S ∧ #(diffCoords x y) = 1 then
          u x * v y * fourierCoeff r S * chi ℝ S x
        else 0 := by
      by_cases hsub : diffCoords x y ⊆ S
      · by_cases h1 : #(diffCoords x y) = 1
        · simp [hsub, h1]
        · by_cases hodd : Odd #(diffCoords x y)
          · have hdiv_ne : #(diffCoords x y) / 2 ≠ 0 := by
              obtain ⟨m, hm⟩ := hodd; omega
            simp [hsub, h1, hodd, zero_pow hdiv_ne]
          · simp [hsub, h1, hodd]
      · simp [hsub]
    simp only [q, Polynomial.eval_finsetSum, hterm_one]
    -- Rewrite the sum over `y` with `#(diffCoords x y) = 1` as a sum over `i : Fin n`.
    have hdiff_eq_singleton (x y : BitString n) (i : Fin n) :
        diffCoords x y = {i} ↔ y = Function.update x i (!x i) := by
      constructor
      · intro h
        funext j
        by_cases hj : j = i
        · subst hj
          have hmem : j ∈ diffCoords x y := by rw [h]; exact mem_singleton_self j
          have hne : x j ≠ y j := (mem_filter.mp hmem).2
          simp only [Function.update_self]
          cases hx : x j <;> cases hy : y j <;> simp_all
        · rw [Function.update_of_ne hj]
          by_contra hne
          have hmem : j ∈ diffCoords x y := mem_filter.mpr ⟨mem_univ j, Ne.symm hne⟩
          rw [h, mem_singleton] at hmem
          exact hj hmem
      · intro h
        subst h
        ext j
        simp only [diffCoords, mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hj : j = i
        · subst hj; cases x j <;> simp
        · simp [hj]
    calc
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
          ∑ x : BitString n, ∑ y : BitString n,
            (if diffCoords x y ⊆ S ∧ #(diffCoords x y) = 1 then
              u x * v y * fourierCoeff r S * chi ℝ S x else 0)
        = ∑ x : BitString n, ∑ y : BitString n,
            if #(diffCoords x y) = 1 then
              ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
                if diffCoords x y ⊆ S then u x * v y * fourierCoeff r S * chi ℝ S x else 0
            else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ ↦ ?_
          by_cases hc : #(diffCoords x y) = 1
          · simp [hc]
          · simp [hc]
      _ = ∑ x : BitString n, ∑ i : Fin n,
            ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
              if i ∈ S then u x * v (Function.update x i (!x i)) * fourierCoeff r S * chi ℝ S x
              else 0 := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [← sum_filter]
          symm
          refine sum_bij (fun i _ ↦ Function.update x i (!x i)) ?_ ?_ ?_ ?_
          · intro i _
            exact mem_filter.mpr ⟨mem_univ _,
              by rw [(hdiff_eq_singleton x _ i).mpr rfl, card_singleton]⟩
          · intro i₁ _ i₂ _ heq
            have h1 : diffCoords x (Function.update x i₁ (!x i₁)) = {i₁} :=
              (hdiff_eq_singleton x _ i₁).mpr rfl
            have h2 : diffCoords x (Function.update x i₂ (!x i₂)) = {i₂} :=
              (hdiff_eq_singleton x _ i₂).mpr rfl
            rw [heq] at h1
            exact Finset.singleton_injective (h1.symm.trans h2)
          · intro y hy
            obtain ⟨i, hi⟩ := card_eq_one.mp (mem_filter.mp hy).2
            exact ⟨i, mem_univ i, ((hdiff_eq_singleton x y i).mp hi).symm⟩
          · intro i _
            have hi : diffCoords x (Function.update x i (!x i)) = {i} :=
              (hdiff_eq_singleton x _ i).mpr rfl
            refine sum_congr rfl fun S _ ↦ ?_
            simp only [hi, singleton_subset_iff]
      _ = (1 / 2 : ℝ) * ∑ x : BitString n, ∑ i : Fin n,
            u x * v (Function.update x i (!x i)) * (r x - r (Function.update x i (!x i))) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          have hdiff_r :
              (1 / 2 : ℝ) * (r x - r (Function.update x i (!x i))) =
                ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S ↦ #S ≤ D),
                  if i ∈ S then fourierCoeff r S * chi ℝ S x else 0 := by
            have hrx := (sum_fourierCoeff_mul_chi r x).symm
            have hru := (sum_fourierCoeff_mul_chi r (Function.update x i (!x i))).symm
            have hsub_full :
                (1 / 2 : ℝ) * (r x - r (Function.update x i (!x i))) =
                  ∑ S : Finset (Fin n),
                    if i ∈ S then fourierCoeff r S * chi ℝ S x else 0 := by
              rw [hrx, hru, ← sum_sub_distrib, mul_sum]
              refine sum_congr rfl fun S _ ↦ ?_
              by_cases hiS : i ∈ S
              · have hflip : chi ℝ S (Function.update x i (!x i)) = -chi ℝ S x := by
                  rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn,
                    parityOn_update_not hiS, signVal_not]
                simp only [hiS, ↓reduceIte, hflip]
                ring
              · have hsame : chi ℝ S (Function.update x i (!x i)) = chi ℝ S x := by
                  rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
                  exact prod_congr rfl fun j hj ↦ by
                    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hiS)]
                simp only [hiS, ↓reduceIte, hsame]
                ring
            rw [hsub_full]
            symm
            refine sum_subset (filter_subset _ _) fun S _ hnot ↦ ?_
            have hlt : D < #S := by
              rw [mem_filter] at hnot; push Not at hnot; exact hnot (mem_univ S)
            simp [fourierCoeff_eq_zero_of_mem_lowDegree hr_deg hlt]
          have hrhs_eq :
              (1 / 2 : ℝ) * (u x * v (Function.update x i (!x i)) *
                (r x - r (Function.update x i (!x i)))) =
              u x * v (Function.update x i (!x i)) *
                ((1 / 2 : ℝ) * (r x - r (Function.update x i (!x i)))) := by ring
          rw [hrhs_eq, hdiff_r, mul_sum]
          refine sum_congr rfl fun S _ ↦ by split_ifs <;> ring
  -- Lower bound `-q.eval 1` using the gap `r(x^i) - r(x) ≥ 1 - 2ε` on `0 → 1` sensitive edges.
  have hneg_q1 :
      (1 - 2 * ε) / 2 * ∑ x : BitString n, ∑ i ∈ sensitiveCoords f x,
          u x * v (Function.update x i (!x i)) ≤ -q.eval 1 := by
    rw [hq1, ← neg_mul, mul_sum, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [mul_sum, mul_sum]
    have hsplit_sens :
        ∑ i : Fin n, -(1 / 2 : ℝ) * (u x * v (Function.update x i (!x i)) *
            (r x - r (Function.update x i (!x i)))) =
          ∑ i ∈ sensitiveCoords f x, -(1 / 2 : ℝ) * (u x * v (Function.update x i (!x i)) *
            (r x - r (Function.update x i (!x i)))) := by
      symm
      refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
      have heq : f (Function.update x i (!x i)) = f x := by
        by_contra hne; exact hi (mem_sensitiveCoords.mpr hne)
      cases hfx : f x with
      | true => simp [hu0 x hfx]
      | false =>
        have hfy : f (Function.update x i (!x i)) = false := heq.trans hfx
        simp [hv1 _ hfy]
    rw [hsplit_sens]
    refine sum_le_sum fun i hi ↦ ?_
    cases hfx : f x with
    | true => simp [hu0 x hfx]
    | false =>
      have hfy : f (Function.update x i (!x i)) = true := by
        have hne : f (Function.update x i (!x i)) ≠ false := hfx ▸ mem_sensitiveCoords.mp hi
        exact Bool.eq_true_of_not_eq_false hne
      have hgap := hr_gap hfx hfy
      have huv : 0 ≤ u x * v (Function.update x i (!x i)) := mul_nonneg (hu x) (hv _)
      nlinarith
  have habs_le : -q.eval 1 ≤ |q.eval 1| := neg_le_abs (q.eval 1)
  linarith [hneg_q1.trans (habs_le.trans hschur)]

/-- **Aaronson–Ben-David–Kothari–Rao–Tal spectral sensitivity vs. approximate degree**:
for any `ε ≥ 0` with `2ε < 1`, `(1 - 2ε) λ(f) ≤ (1 + 2ε) adeg_ε(f)`. -/
theorem one_sub_two_mul_mul_spectralSensitivity_le_approxDegree {ε : ℝ≥0}
    (hε : 2 * (ε : ℝ) < 1) (f : BooleanFunction n) :
    (1 - 2 * (ε : ℝ)) * spectralSensitivity f ≤ (1 + 2 * (ε : ℝ)) * approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  have hpos : 0 < 1 - 2 * (ε : ℝ) := by linarith
  rw [mul_comm, ← le_div_iff₀ hpos]
  refine spectralSensitivity_le_of_forall_sum_le (by positivity) fun u w hu hw hu1 hw1 ↦ ?_
  -- Split `u` and `w` across the bipartition `f⁻¹(0)` and `f⁻¹(1)`.
  let u0 : BitString n → ℝ := fun x ↦ if f x = false then u x else 0
  let u1 : BitString n → ℝ := fun x ↦ if f x = true then u x else 0
  let w0 : BitString n → ℝ := fun x ↦ if f x = false then w x else 0
  let w1 : BitString n → ℝ := fun x ↦ if f x = true then w x else 0
  have hu0_nn : 0 ≤ u0 := fun x ↦ by simp only [u0]; split_ifs <;> [exact hu x; exact le_rfl]
  have hu1_nn : 0 ≤ u1 := fun x ↦ by simp only [u1]; split_ifs <;> [exact hu x; exact le_rfl]
  have hw0_nn : 0 ≤ w0 := fun x ↦ by simp only [w0]; split_ifs <;> [exact hw x; exact le_rfl]
  have hw1_nn : 0 ≤ w1 := fun x ↦ by simp only [w1]; split_ifs <;> [exact hw x; exact le_rfl]
  have hsplit :
      ∑ x : BitString n, ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) =
        (∑ x : BitString n, ∑ i ∈ sensitiveCoords f x, u0 x * w1 (Function.update x i (!x i))) +
        (∑ x : BitString n, ∑ i ∈ sensitiveCoords f x, w0 x * u1 (Function.update x i (!x i))) := by
    have hrev :
        ∑ x : BitString n, ∑ i ∈ sensitiveCoords f x, w0 x * u1 (Function.update x i (!x i)) =
          ∑ x : BitString n, ∑ i ∈ sensitiveCoords f x, u1 x * w0 (Function.update x i (!x i)) := by
      have h := sum_sum_sensitiveCoords_update f
        (fun i y ↦ w0 (Function.update y i (!y i)) * u1 y)
      simpa only [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self,
        mul_comm] using h
    rw [hrev, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hsens : f (Function.update x i (!x i)) ≠ f x := mem_sensitiveCoords.mp hi
    cases hfx : f x <;> cases hfy : f (Function.update x i (!x i)) <;>
      simp_all [u0, u1, w0, w1]
  have hb1 := one_sub_two_mul_mul_sum_sensitive_le_of_bipartite hp hpf hε hu0_nn hw1_nn
    (fun x hx ↦ by simp [u0, hx]) (fun x hx ↦ by simp [w1, hx])
  have hb2 := one_sub_two_mul_mul_sum_sensitive_le_of_bipartite hp hpf hε hw0_nn hu1_nn
    (fun x hx ↦ by simp [w0, hx]) (fun x hx ↦ by simp [u1, hx])
  have hu_sq : (∑ x, u0 x ^ 2) + (∑ x, u1 x ^ 2) = 1 := by
    rw [← sum_add_distrib, ← hu1]
    refine sum_congr rfl fun x _ ↦ ?_
    cases hfx : f x <;> simp [u0, u1, hfx]
  have hw_sq : (∑ x, w0 x ^ 2) + (∑ x, w1 x ^ 2) = 1 := by
    rw [← sum_add_distrib, ← hw1]
    refine sum_congr rfl fun x _ ↦ ?_
    cases hfx : f x <;> simp [w0, w1, hfx]
  -- Cauchy–Schwarz on `√a √d + √b √c ≤ √(a + b) √(c + d) = 1`.
  have hcs :
      √(∑ x, u0 x ^ 2) * √(∑ x, w1 x ^ 2) + √(∑ x, w0 x ^ 2) * √(∑ x, u1 x ^ 2) ≤ 1 := by
    have h1 : 0 ≤ ∑ x, u0 x ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ x, u1 x ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∑ x, w0 x ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have h4 : 0 ≤ ∑ x, w1 x ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq :
        (√(∑ x, u0 x ^ 2) * √(∑ x, w1 x ^ 2) + √(∑ x, w0 x ^ 2) * √(∑ x, u1 x ^ 2)) ^ 2 ≤ 1 := by
      have hid :
          (√(∑ x, u0 x ^ 2) * √(∑ x, w1 x ^ 2) + √(∑ x, w0 x ^ 2) * √(∑ x, u1 x ^ 2)) ^ 2 +
          (√(∑ x, u0 x ^ 2) * √(∑ x, w0 x ^ 2) - √(∑ x, u1 x ^ 2) * √(∑ x, w1 x ^ 2)) ^ 2 =
          (√(∑ x, u0 x ^ 2) ^ 2 + √(∑ x, u1 x ^ 2) ^ 2) *
            (√(∑ x, w0 x ^ 2) ^ 2 + √(∑ x, w1 x ^ 2) ^ 2) := by ring
      rw [Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, Real.sq_sqrt h4, hu_sq, hw_sq,
        mul_one] at hid
      nlinarith [sq_nonneg
        (√(∑ x, u0 x ^ 2) * √(∑ x, w0 x ^ 2) - √(∑ x, u1 x ^ 2) * √(∑ x, w1 x ^ 2))]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ x, u0 x ^ 2)) (Real.sqrt_nonneg (∑ x, w1 x ^ 2)),
      mul_nonneg (Real.sqrt_nonneg (∑ x, w0 x ^ 2)) (Real.sqrt_nonneg (∑ x, u1 x ^ 2))]
  rw [le_div_iff₀ hpos, mul_comm, hsplit, mul_add]
  have hcoeff : 0 ≤ (1 + 2 * (ε : ℝ)) * (approxDegree ε f : ℝ) := by positivity
  nlinarith

/-- **Lemma `lem:lambda-adeg`** (Aaronson–Ben-David–Kothari–Rao–Tal 2021):
`λ(f) ≤ 5 adeg(f)` for `adeg = adeg_{1/3}`. -/
theorem spectralSensitivity_le_five_mul_approxDegree (f : BooleanFunction n) :
    spectralSensitivity f ≤ 5 * approxDegree (1 / 3) f := by
  have h := one_sub_two_mul_mul_spectralSensitivity_le_approxDegree (ε := 1 / 3) (by norm_num) f
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  linarith

/-- Corollary of `lem:sens-thm` and `lem:lambda-adeg`: `deg(f) ≤ 25 adeg(f)²`. -/
theorem degree_le_twenty_five_mul_approxDegree_sq (f : BooleanFunction n) :
    degree f ≤ 25 * approxDegree (1 / 3) f ^ 2 := by
  have h1 := QueryComplexity.degree_le_spectralSensitivity_sq f
  have h2 := spectralSensitivity_le_five_mul_approxDegree f
  have h3 : spectralSensitivity f ^ 2 ≤ (5 * (approxDegree (1 / 3) f : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (spectralSensitivity_nonneg f) h2 2
  have hR : (degree f : ℝ) ≤ 25 * (approxDegree (1 / 3) f : ℝ) ^ 2 := by linarith
  exact_mod_cast hR

end SpectralApproxDegree

end Papers.arxiv_2602_00754
