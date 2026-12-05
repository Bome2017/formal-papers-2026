module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.FreshSGDMartingale

/-!
# Rare-Curvature and Calibration Blocks for Fresh-Sample SGD (`Lemma 20`)

This module formalizes shared 1D quadratic convexity/smoothness lemmas, Lemma 20 (the
rare-curvature block lower bound `\label{lem:fresh_replacement_rare_block_lb}` with
`c_rare = 1 / 96`), and the orthogonal `H`-smooth calibration block (`calibBlock`) from
`arXiv:2607.14731v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.convexOn_coord_quad`,
  `Papers.arxiv_2607_14731.hasLipschitzGrad_coord_quad`: convexity and smoothness for 1D
  shifted quadratic objectives on `EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2607_14731.rareMu`, `Papers.arxiv_2607_14731.rareOpt`,
  `Papers.arxiv_2607_14731.rareObj`, `Papers.arxiv_2607_14731.rareGrad`,
  `Papers.arxiv_2607_14731.rareBlock`,
  `Papers.arxiv_2607_14731.inHeteroSmoothClassAt_rareBlock`,
  `Papers.arxiv_2607_14731.rareBlock_lower_bound`: Lemma 20 rare-curvature block and its
  `(1 / 96) * lam * B_R ^ 2 / T` fresh-sample SGD lower bound for all `η > 0`.
* `Papers.arxiv_2607_14731.calibObj`, `Papers.arxiv_2607_14731.calibGrad`,
  `Papers.arxiv_2607_14731.calibBlock`,
  `Papers.arxiv_2607_14731.inHeteroSmoothClassAt_calibBlock`,
  `Papers.arxiv_2607_14731.calibBlock_subopt_eq_zero`: orthogonal `H`-smooth calibration block
  with zero expected trajectory suboptimality.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Appendix I (`\label{lem:fresh_replacement_rare_block_lb}`, lines 4283–4412): `rareBlock`,
  `inHeteroSmoothClassAt_rareBlock`, `rareBlock_lower_bound`, `calibBlock`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Shared Quadratic Helpers & Rare-Curvature Block -/

section SharedQuadHelpers

private lemma hasFDerivAt_euclid_coord_sub {d : ℕ} (k : Fin d)
    (c x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y k - c k)
      (innerSL ℝ (WithLp.toLp 2 (fun i : Fin d ↦ if i = k then (1 : ℝ) else 0))) x := by
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ if i = k then 1 else 0)
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y k - c k) = fun y ↦ innerSL ℝ ek y - c k := by
    ext y
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ek,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heq]; exact (innerSL ℝ ek).hasFDerivAt.sub_const _

/-- Convexity of the 1D shifted quadratic `x ↦ a * (x 0 + b) ^ 2 + c * (x 0 + b)` when
`0 ≤ a`. -/
theorem convexOn_coord_quad {a b c : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (x 0 + b) ^ 2 + c * (x 0 + b)) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hv' : v = 1 - u := by linarith
  rw [hv']
  have hq : 0 ≤ a * (u * (1 - u)) * (x 0 - y 0) ^ 2 :=
    mul_nonneg (mul_nonneg ha (mul_nonneg hu (by linarith))) (sq_nonneg _)
  linarith [hq, show u * (a * (x 0 + b) ^ 2 + c * (x 0 + b)) +
      (1 - u) * (a * (y 0 + b) ^ 2 + c * (y 0 + b)) -
      (a * (u * x 0 + (1 - u) * y 0 + b) ^ 2 + c * (u * x 0 + (1 - u) * y 0 + b)) =
    a * (u * (1 - u)) * (x 0 - y 0) ^ 2 by ring]

/-- `L`-smoothness of the 1D shifted quadratic `x ↦ (a / 2) * (x 0 + b) ^ 2 + c * (x 0 + b)`
when `0 ≤ a ≤ L`. -/
theorem hasLipschitzGrad_coord_quad {a b c L : ℝ} (ha : 0 ≤ a) (hL : a ≤ L) :
    TauCeti.HasLipschitzGrad L
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * (x 0 + b) ^ 2 + c * (x 0 + b))
      (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ a * (x 0 + b) + c)) := by
  refine ⟨ha.trans hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin := hasFDerivAt_euclid_coord_sub 0 (WithLp.toLp 2 (fun _ : Fin 1 ↦ -b)) x
    have hlin' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 + b)
        (innerSL ℝ (WithLp.toLp 2 (fun i : Fin 1 ↦ if i = 0 then (1 : ℝ) else 0))) x := by
      simpa only [sub_neg_eq_add] using hlin
    have hd := ((hlin'.pow 2).const_mul (a / 2)).fun_add (hlin'.const_mul c)
    refine hd.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
      mul_one]
    ring
  · refine le_of_sq_le_sq ?_ (mul_nonneg (ha.trans hL) (norm_nonneg _))
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.sum_singleton]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have ha2 : a ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ ha hL 2
    nlinarith [sq_nonneg (x 0 - y 0)]

end SharedQuadHelpers

section RareBlock

/-- Small eigenvalue `\mu = \lambda / (12 T)` of the 2D rare-curvature block. -/
def rareMu (T : ℕ) (lam : ℝ) : ℝ := lam / (12 * (T : ℝ))

/-- Definitional formula for `rareMu`. -/
theorem rareMu_def (T : ℕ) (lam : ℝ) : rareMu T lam = lam / (12 * (T : ℝ)) := by rfl

/-- Minimizer `(-B_R / \sqrt{2}, -B_R / \sqrt{2})` of norm `B_R` in `EuclideanSpace ℝ (Fin 2)`. -/
def rareOpt (B_R : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ -B_R / Real.sqrt 2)

/-- Definitional formula for `rareOpt`. -/
theorem rareOpt_def (B_R : ℝ) :
    rareOpt B_R = WithLp.toLp 2 (fun _ : Fin 2 ↦ -B_R / Real.sqrt 2) := by rfl

private lemma rareOpt_apply (B_R : ℝ) (i : Fin 2) : rareOpt B_R i = -B_R / Real.sqrt 2 := rfl

private lemma norm_rareOpt {B_R : ℝ} (hB : 0 ≤ B_R) : ‖rareOpt B_R‖ = B_R := by
  have hsq : ‖rareOpt B_R‖ ^ 2 = B_R ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [rareOpt_apply, RCLike.inner_apply, conj_trivial]
    rw [show (-B_R / Real.sqrt 2) * (-B_R / Real.sqrt 2) +
        (-B_R / Real.sqrt 2) * (-B_R / Real.sqrt 2) =
      2 * (B_R ^ 2 / (Real.sqrt 2) ^ 2) by ring, Real.sq_sqrt zero_le_two]
    ring
  nlinarith [norm_nonneg (rareOpt B_R)]

private def diagQuad2 (a b : ℝ) (c y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (a * (y 0 - c 0) ^ 2 + b * (y 1 - c 1) ^ 2)

private def diagGrad2 (a b : ℝ) (c y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a * (y 0 - c 0) else b * (y 1 - c 1))

private lemma convexOn_diagQuad2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : EuclideanSpace ℝ (Fin 2)) : ConvexOn ℝ univ (diagQuad2 a b c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, diagQuad2, PiLp.add_apply, PiLp.smul_apply]
  have hv' : v = 1 - u := by linarith
  rw [hv']
  have hq0 : 0 ≤ a * (u * (1 - u)) * (x 0 - y 0) ^ 2 :=
    mul_nonneg (mul_nonneg ha (mul_nonneg hu (by linarith))) (sq_nonneg _)
  have hq1 : 0 ≤ b * (u * (1 - u)) * (x 1 - y 1) ^ 2 :=
    mul_nonneg (mul_nonneg hb (mul_nonneg hu (by linarith))) (sq_nonneg _)
  linarith [hq0, hq1, show u * ((1 / 2 : ℝ) * (a * (x 0 - c 0) ^ 2 + b * (x 1 - c 1) ^ 2)) +
      (1 - u) * ((1 / 2 : ℝ) * (a * (y 0 - c 0) ^ 2 + b * (y 1 - c 1) ^ 2)) -
      (1 / 2 : ℝ) * (a * (u * x 0 + (1 - u) * y 0 - c 0) ^ 2 +
        b * (u * x 1 + (1 - u) * y 1 - c 1) ^ 2) =
    (1 / 2 : ℝ) * (a * (u * (1 - u)) * (x 0 - y 0) ^ 2 +
      b * (u * (1 - u)) * (x 1 - y 1) ^ 2) by ring]

private lemma hasLipschitzGrad_diagQuad2 {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (haL : a ≤ L) (hbL : b ≤ L) (c : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad L (diagQuad2 a b c) (diagGrad2 a b c) := by
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h0 := hasFDerivAt_euclid_coord_sub 0 c x
    have h1 := hasFDerivAt_euclid_coord_sub 1 c x
    have hd := (((h0.pow 2).const_mul a).fun_add ((h1.pow 2).const_mul b)).const_mul (1 / 2 : ℝ)
    refine hd.congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, diagGrad2, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  · refine le_of_sq_le_sq ?_ (mul_nonneg hL (norm_nonneg _))
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, diagGrad2, RCLike.inner_apply, conj_trivial, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    have ha2 : a ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ ha haL 2
    have hb2 : b ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hb hbL 2
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Client objective of the rare-curvature block (`0` for clients `m ≠ 0`). -/
def rareObj (M T : ℕ) (lam B_R : ℝ) (m : Fin M) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if m.1 = 0 then diagQuad2 ((M : ℝ) * lam) ((M : ℝ) * rareMu T lam) (rareOpt B_R) y else 0

/-- Client gradient of the rare-curvature block (`0` for clients `m ≠ 0`). -/
def rareGrad (M T : ℕ) (lam B_R : ℝ) (m : Fin M) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if m.1 = 0 then diagGrad2 ((M : ℝ) * lam) ((M : ℝ) * rareMu T lam) (rareOpt B_R) y else 0

/-- Rare-curvature deterministic `M`-client problem instance on `EuclideanSpace ℝ (Fin 2)`. -/
def rareBlock (M T : ℕ) (lam B_R : ℝ) : ProblemInstance M 2 (Fin M) :=
  ProblemInstance.ofDeterministic (rareObj M T lam B_R) (rareGrad M T lam B_R)

/-- Definitional formula for `rareBlock`. -/
theorem rareBlock_def (M T : ℕ) (lam B_R : ℝ) :
    rareBlock M T lam B_R =
      ProblemInstance.ofDeterministic (rareObj M T lam B_R) (rareGrad M T lam B_R) := by rfl

private lemma rareBlock_globalObj {M T : ℕ} (hM : 1 ≤ M) (lam B_R : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (rareBlock M T lam B_R).globalObj y = diagQuad2 lam (rareMu T lam) (rareOpt B_R) y := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let m0 : Fin M := ⟨0, hM⟩
  rw [ProblemInstance.globalObj_def, finAvg_def, Fintype.card_fin]
  simp only [rareBlock_def, ProblemInstance.ofDeterministic_F]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0),
    Finset.sum_eq_zero (fun m hm ↦ by
      have hne : m.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hm) (Fin.ext h)
      simp [rareObj, hne]),
    add_zero]
  simp only [rareObj, m0, ↓reduceIte, diagQuad2]
  field_simp [hM0]

private lemma rareBlock_globalGrad {M T : ℕ} (hM : 1 ≤ M) (lam B_R : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (rareBlock M T lam B_R).globalGrad y = diagGrad2 lam (rareMu T lam) (rareOpt B_R) y := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let m0 : Fin M := ⟨0, hM⟩
  rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin]
  simp only [rareBlock_def, ProblemInstance.ofDeterministic_gradF]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0),
    Finset.sum_eq_zero (fun m hm ↦ by
      have hne : m.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hm) (Fin.ext h)
      simp [rareGrad, hne]),
    add_zero]
  simp only [rareGrad, m0, ↓reduceIte]
  ext i; simp only [PiLp.smul_apply, smul_eq_mul, diagGrad2]; split_ifs <;> field_simp [hM0]

/-- Heterogeneous smoothness class membership of `rareBlock M T lam B_R` with `H = lam`,
`Hhat = M * lam`, `B = B_R`, `σ = 0`, `ζStar = 0`, `τ = √(M - 1) * lam`. -/
theorem inHeteroSmoothClassAt_rareBlock {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    {lam B_R : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B_R) :
    InHeteroSmoothClassAt (rareBlock M T lam B_R) lam ((M : ℝ) * lam) B_R 0 0
      (Real.sqrt ((M : ℝ) - 1) * lam) (rareOpt B_R) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmu0 : 0 ≤ rareMu T lam := div_nonneg hlam (by positivity)
  have hmu_le : rareMu T lam ≤ lam := by
    rw [rareMu_def, div_le_iff₀ (by positivity : (0 : ℝ) < 12 * (T : ℝ))]
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM1_r : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hconv : ∀ m : Fin M, ConvexOn ℝ univ (rareObj M T lam B_R m) := fun m ↦ by
    by_cases hm : m.1 = 0
    · rw [show rareObj M T lam B_R m = diagQuad2 ((M : ℝ) * lam) ((M : ℝ) * rareMu T lam)
        (rareOpt B_R) from funext fun y ↦ by simp [rareObj, hm]]
      exact convexOn_diagQuad2 (mul_nonneg hM0 hlam) (mul_nonneg hM0 hmu0) (rareOpt B_R)
    · rw [show rareObj M T lam B_R m = fun _ ↦ 0 from funext fun y ↦ by simp [rareObj, hm]]
      exact convexOn_const 0 convex_univ
  have hsmooth : ∀ m : Fin M,
      TauCeti.HasLipschitzGrad ((M : ℝ) * lam) (rareObj M T lam B_R m) (rareGrad M T lam B_R m) :=
    fun m ↦ by
      by_cases hm : m.1 = 0
      · rw [show rareObj M T lam B_R m = diagQuad2 ((M : ℝ) * lam) ((M : ℝ) * rareMu T lam)
            (rareOpt B_R) from funext fun y ↦ by simp [rareObj, hm],
          show rareGrad M T lam B_R m = diagGrad2 ((M : ℝ) * lam) ((M : ℝ) * rareMu T lam)
            (rareOpt B_R) from funext fun y ↦ by simp [rareGrad, hm]]
        exact hasLipschitzGrad_diagQuad2 (mul_nonneg hM0 hlam) (mul_nonneg hM0 hmu0)
          (mul_nonneg hM0 hlam) le_rfl (mul_le_mul_of_nonneg_left hmu_le hM0) (rareOpt B_R)
      · rw [show rareObj M T lam B_R m = fun _ ↦ 0 from funext fun y ↦ by simp [rareObj, hm],
          show rareGrad M T lam B_R m = fun _ ↦ 0 from funext fun y ↦ by simp [rareGrad, hm]]
        exact ⟨mul_nonneg hM0 hlam, fun x ↦ by simpa using hasFDerivAt_const (0 : ℝ) x,
          fun x y ↦ by simp [mul_nonneg (mul_nonneg hM0 hlam) (norm_nonneg _)]⟩
  have hmin : IsMinOn (rareBlock M T lam B_R).globalObj univ (rareOpt B_R) := fun y _ ↦ by
    change (rareBlock M T lam B_R).globalObj (rareOpt B_R) ≤ (rareBlock M T lam B_R).globalObj y
    rw [rareBlock_globalObj hM, rareBlock_globalObj hM]
    simp only [diagQuad2, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hlam (sq_nonneg _)) (mul_nonneg hmu0 (sq_nonneg _)))
  have hbase :=
    inProblemClassAt_ofDeterministic hM hB le_rfl hconv hsmooth hmin (norm_rareOpt hB).le
  have hglob : TauCeti.HasLipschitzGrad lam (rareBlock M T lam B_R).globalObj
      (rareBlock M T lam B_R).globalGrad := by
    rw [show (rareBlock M T lam B_R).globalObj = diagQuad2 lam (rareMu T lam) (rareOpt B_R) from
        funext (rareBlock_globalObj hM lam B_R),
      show (rareBlock M T lam B_R).globalGrad = diagGrad2 lam (rareMu T lam) (rareOpt B_R) from
        funext (rareBlock_globalGrad hM lam B_R)]
    exact hasLipschitzGrad_diagQuad2 hlam hmu0 hlam le_rfl hmu_le (rareOpt B_R)
  refine inHeteroSmoothClassAt_iff_inZetaStarTauClassAt.mpr ⟨inZetaStarTauClassAt_iff.mpr
    ⟨hbase, hasOptHeterogeneity_iff.mpr ⟨le_rfl, ?_⟩,
      hasSecondOrderHeterogeneity_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hlam, ?_⟩⟩, hglob⟩
  · have hz : ∀ m : Fin M, (rareBlock M T lam B_R).gradF m (rareOpt B_R) = 0 := fun m ↦ by
      rw [rareBlock_def, ProblemInstance.ofDeterministic_gradF]
      by_cases hm : m.1 = 0
      · ext i; simp [rareGrad, hm, diagGrad2]
      · simp [rareGrad, hm]
    simp [hz]
  · intro x y
    let g := (rareBlock M T lam B_R).globalGrad x - (rareBlock M T lam B_R).globalGrad y
    let m0 : Fin M := ⟨0, hM⟩
    have hdiff : ∀ m : Fin M,
        ((rareBlock M T lam B_R).gradF m x - (rareBlock M T lam B_R).gradF m y) - g =
          if m.1 = 0 then ((M : ℝ) - 1) • g else -g := fun m ↦ by
      by_cases hm : m.1 = 0
      · have hgm : (rareBlock M T lam B_R).gradF m x - (rareBlock M T lam B_R).gradF m y =
            (M : ℝ) • g := by
          dsimp only [g]; rw [rareBlock_globalGrad hM, rareBlock_globalGrad hM]
          simp only [rareBlock_def, ProblemInstance.ofDeterministic_gradF, rareGrad, hm, ↓reduceIte]
          ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagGrad2]
          split_ifs <;> ring
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hgm, sub_smul, one_smul]
      · simp only [rareBlock_def, ProblemInstance.ofDeterministic_gradF, rareGrad, hm, ↓reduceIte,
          sub_self, zero_sub]
    have hsum : finAvg (fun m : Fin M ↦
        ‖((rareBlock M T lam B_R).gradF m x - (rareBlock M T lam B_R).gradF m y) - g‖ ^ 2) =
        ((M : ℝ) - 1) * ‖g‖ ^ 2 := by
      simp_rw [hdiff]
      rw [finAvg_def, Fintype.card_fin, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0)]
      have hrest_eq : ∑ m ∈ Finset.univ.erase m0,
          ‖if m.1 = 0 then ((M : ℝ) - 1) • g else -g‖ ^ 2 =
          ∑ _m ∈ Finset.univ.erase m0, ‖g‖ ^ 2 :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hne : m.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hm) (Fin.ext h)
          simp [hne]
      have hrest : ∑ m ∈ Finset.univ.erase m0,
          ‖if m.1 = 0 then ((M : ℝ) - 1) • g else -g‖ ^ 2 = ((M - 1 : ℕ) : ℝ) * ‖g‖ ^ 2 := by
        rw [hrest_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm0_val : m0.1 = 0 := rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm0_val h), norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hM1_r), mul_pow, hrest,
        show ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 by rw [Nat.cast_sub hM, Nat.cast_one]]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hM_ne]; ring
    rw [hsum]
    have hgsq : ‖g‖ ^ 2 ≤ lam ^ 2 * ‖x - y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hglob.lipschitz x y) 2).trans_eq (mul_pow lam ‖x - y‖ 2)
    calc
      ((M : ℝ) - 1) * ‖g‖ ^ 2 ≤ ((M : ℝ) - 1) * (lam ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgsq (sub_nonneg.mpr hM1_r)
      _ = (Real.sqrt ((M : ℝ) - 1) * lam) ^ 2 * ‖x - y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hM1_r)]; ring

private lemma freshSGD_rareBlock_coord {M T N : ℕ} (hM : 1 ≤ M) (lam B_R η : ℝ)
    (k : Fin 2) (ω : FreshHist M (Fin M) N) :
    ∀ (t : ℕ) (ht : t ≤ N),
      freshSGD (rareBlock M T lam B_R) η t (freshHistPrefix ht ω) k - rareOpt B_R k =
        (B_R / Real.sqrt 2) *
          (1 - η * (M : ℝ) * (if k = 0 then lam else rareMu T lam)) ^
            (bernoulliCount (fun s ω' ↦ decide ((ω' s).2 = (⟨0, hM⟩ : Fin M))) t ω)
  | 0, _ => by simp [freshSGD_zero, rareOpt_apply, bernoulliCount_zero]; ring
  | t + 1, ht => by
    have ht' : t ≤ N := Nat.le_of_succ_le ht
    have ht_lt : t < N := ht
    have hinit : Fin.init (freshHistPrefix ht ω) = freshHistPrefix ht' ω :=
      funext fun j ↦ by simp only [Fin.init, freshHistPrefix_apply]; rfl
    have hlast : (freshHistPrefix ht ω) (Fin.last t) = ω ⟨t, ht_lt⟩ := by
      rw [freshHistPrefix_apply]; rfl
    have ih := freshSGD_rareBlock_coord (T := T) hM lam B_R η k ω t ht'
    rw [rareBlock_def] at ih
    rw [freshSGD_succ, hinit, hlast, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      bernoulliCount_succ _ ht_lt, rareBlock_def, ProblemInstance.ofDeterministic_gradLoss]
    dsimp only [rareGrad]
    by_cases hz : ((ω ⟨t, ht_lt⟩).2).1 = 0
    · have hdec : decide ((ω ⟨t, ht_lt⟩).2 = (⟨0, hM⟩ : Fin M)) = true :=
        decide_eq_true (Fin.ext hz)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), hdec]
      simp only [↓reduceIte, pow_add, pow_one]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, diagGrad2] at ih ⊢
        rw [show ∀ a b c : ℝ, (a - η * (b * (a - c))) - c = (a - c) * (1 - η * b) from
          fun _ _ _ ↦ by ring, ih]
        ring
      · have hk1 : k = 1 := Fin.ext (by omega)
        subst hk1; simp only [Fin.reduceEq, ↓reduceIte, diagGrad2] at ih ⊢
        rw [show ∀ a b c : ℝ, (a - η * (b * (a - c))) - c = (a - c) * (1 - η * b) from
          fun _ _ _ ↦ by ring, ih]
        ring
    · have hdec : decide ((ω ⟨t, ht_lt⟩).2 = (⟨0, hM⟩ : Fin M)) = false :=
        decide_eq_false (fun h ↦ hz (congrArg Fin.val h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), hdec]
      simpa only [Bool.false_eq_true, ↓reduceIte, add_zero, PiLp.zero_apply, mul_zero,
        sub_zero] using ih

private lemma integral_subopt_eq_of_eq {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P : ProblemInstance M d 𝒵) (η : ℝ) (xStar : EuclideanSpace ℝ (Fin d)) {a b : ℕ}
    (h : a = b) :
    ∫ ω, (P.globalObj (freshSGDOutput P a η ω) - P.globalObj xStar) ∂(P.freshHistLaw a) =
      ∫ ω, (P.globalObj (freshSGDOutput P b η ω) - P.globalObj xStar) ∂(P.freshHistLaw b) := by
  subst h; rfl

/-- **Lemma 20**: for `2 ≤ M`, `1 ≤ T`, `0 ≤ lam`,
`0 ≤ B_R`, and **every** constant stepsize `η > 0`, fresh-sample SGD on `rareBlock M T lam B_R`
satisfies `\mathbb{E}[R(\bar{y}_{TM}) - R(y^\star)] ≥ (1 / 96) * lam * B_R ^ 2 / T`. -/
theorem rareBlock_lower_bound {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T) {lam B_R η : ℝ}
    (hlam : 0 ≤ lam) (hB : 0 ≤ B_R) (hη : 0 < η) :
    (1 / 96 : ℝ) * lam * B_R ^ 2 / (T : ℝ) ≤
      ∫ ω, ((rareBlock M T lam B_R).globalObj
          (freshSGDOutput (rareBlock M T lam B_R) (T * M) η ω) -
          (rareBlock M T lam B_R).globalObj (rareOpt B_R))
        ∂((rareBlock M T lam B_R).freshHistLaw (T * M)) := by
  have hM1 : 1 ≤ M := by omega
  have hP := (inHeteroSmoothClassAt_rareBlock (T := T) hM1 hT hlam hB).inProblemClassAt
  rw [integral_subopt_eq_of_eq _ η _ (Nat.mul_comm T M)]
  let N := M * T
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.mul_pos hM1 hT)
  let B_rare : Fin N → FreshHist M (Fin M) N → Bool :=
    fun s ω ↦ decide ((ω s).2 = (⟨0, hM1⟩ : Fin M))
  let q0 : ℝ := 1 - η * (M : ℝ) * lam
  let q1 : ℝ := 1 - η * (M : ℝ) * rareMu T lam
  have hcoord : ∀ k : Fin 2, ∀ ω : FreshHist M (Fin M) N,
      freshSGDOutput (rareBlock M T lam B_R) N η ω k - rareOpt B_R k =
        (B_R / Real.sqrt 2) * avgMultiplier B_rare (if k = 0 then q0 else q1) ω := fun k ω ↦ by
    let evalK : EuclideanSpace ℝ (Fin 2) →+ ℝ :=
      { toFun := fun v ↦ v k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hev : ∀ v : EuclideanSpace ℝ (Fin 2), v k = evalK v := fun _ ↦ rfl
    rw [freshSGDOutput_def, finAvgVec_def, Fintype.card_fin, PiLp.smul_apply, smul_eq_mul,
      hev (∑ s : Fin N, freshSGD (rareBlock M T lam B_R) η s.1 (freshHistPrefix s.2.le ω)),
      map_sum evalK, avgMultiplier_def]
    have hcard : (N : ℝ)⁻¹ * ∑ _s : Fin N, rareOpt B_R k = rareOpt B_R k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    have hsum_k : ∑ s : Fin N,
          (freshSGD (rareBlock M T lam B_R) η s.1 (freshHistPrefix s.2.le ω) k - rareOpt B_R k) =
        ∑ s : Fin N, (B_R / Real.sqrt 2) *
          (if k = 0 then q0 else q1) ^ (bernoulliCount B_rare s.1 ω) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsc := freshSGD_rareBlock_coord (T := T) hM1 lam B_R η k ω s.1 s.2.le
      by_cases hk : k = 0
      · subst hk; exact hsc
      · have hk1 : k = 1 := Fin.ext (by omega); subst hk1; exact hsc
    rw [← hcard, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← hev]
    rw [hsum_k, ← Finset.mul_sum]; ring
  have hexact : ∀ ω : FreshHist M (Fin M) N,
      (rareBlock M T lam B_R).globalObj (freshSGDOutput (rareBlock M T lam B_R) N η ω) -
        (rareBlock M T lam B_R).globalObj (rareOpt B_R) =
        (1 / 2 : ℝ) * (lam * (B_R ^ 2 / 2) * (avgMultiplier B_rare q0 ω) ^ 2 +
          rareMu T lam * (B_R ^ 2 / 2) * (avgMultiplier B_rare q1 ω) ^ 2) := fun ω ↦ by
    rw [rareBlock_globalObj hM1, rareBlock_globalObj hM1]
    have hc0 := hcoord 0 ω
    have hc1 := hcoord 1 ω
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hc0 hc1
    simp only [diagQuad2, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, sub_zero, hc0, hc1]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [show (1 / 2 : ℝ) * (lam * ((B_R / Real.sqrt 2) * avgMultiplier B_rare q0 ω) ^ 2 +
        rareMu T lam * ((B_R / Real.sqrt 2) * avgMultiplier B_rare q1 ω) ^ 2) =
      (1 / 2 : ℝ) * (lam * (B_R ^ 2 / (Real.sqrt 2) ^ 2) * (avgMultiplier B_rare q0 ω) ^ 2 +
        rareMu T lam * (B_R ^ 2 / (Real.sqrt 2) ^ 2) * (avgMultiplier B_rare q1 ω) ^ 2) by ring, h2]
  have hprob := hP.isProbabilityMeasure_freshHistLaw N
  have hmap := map_freshHistLaw_ofDeterministic_snd_eq_bernoulliBoolMeasure hP ⟨0, hM1⟩ N
  have hm_B : Measurable (fun (ω : FreshHist M (Fin M) N) (s : Fin N) ↦ B_rare s ω) :=
    measurable_pi_iff.mpr fun s ↦
      (measurable_from_top (f := fun m : Fin M ↦ decide (m = ⟨0, hM1⟩))).comp
        (measurable_snd.comp (measurable_pi_apply s))
  have hint_q : ∀ q : ℝ,
      ∫ ω, (avgMultiplier B_rare q ω) ^ 2 ∂((rareBlock M T lam B_R).freshHistLaw N) =
        ∫ b, (avgMultiplier (canonicalBernoulli N) q b) ^ 2 ∂(bernoulliBoolMeasure M N) :=
    fun q ↦ by
      have hm_can : ∀ s : Fin N, Measurable (canonicalBernoulli N s) := fun s ↦ by
        rw [show canonicalBernoulli N s = fun b ↦ b s from funext (canonicalBernoulli_apply N s)]
        exact measurable_pi_apply s
      have hg_meas : Measurable (fun b : Fin N → Bool ↦
          (avgMultiplier (canonicalBernoulli N) q b) ^ 2) :=
        (measurable_avgMultiplier hm_can q).pow_const 2
      have hcomp : (fun ω ↦ (avgMultiplier B_rare q ω) ^ 2) =
          fun ω ↦ (avgMultiplier (canonicalBernoulli N) q (fun s ↦ B_rare s ω)) ^ 2 :=
        funext fun ω ↦ by
          simp only [avgMultiplier_def, bernoulliCount_def, canonicalBernoulli_apply]
      have hmap' : ((rareBlock M T lam B_R).freshHistLaw N).map (fun ω s ↦ B_rare s ω) =
          bernoulliBoolMeasure M N := hmap
      rw [hcomp, ← hmap', integral_map hm_B.aemeasurable hg_meas.aestronglyMeasurable]
  have hmu0 : 0 ≤ rareMu T lam := div_nonneg hlam (by positivity)
  have heval_int :
      ∫ ω, ((rareBlock M T lam B_R).globalObj (freshSGDOutput (rareBlock M T lam B_R) N η ω) -
          (rareBlock M T lam B_R).globalObj (rareOpt B_R))
        ∂((rareBlock M T lam B_R).freshHistLaw N) =
        (1 / 2 : ℝ) * (lam * (B_R ^ 2 / 2) *
            ∫ ω, (avgMultiplier B_rare q0 ω) ^ 2 ∂((rareBlock M T lam B_R).freshHistLaw N) +
          rareMu T lam * (B_R ^ 2 / 2) *
            ∫ ω, (avgMultiplier B_rare q1 ω) ^ 2 ∂((rareBlock M T lam B_R).freshHistLaw N)) := by
    simp_rw [hexact]
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul]
  rw [heval_int]
  have h0_nn : 0 ≤ lam * (B_R ^ 2 / 2) *
      ∫ ω, (avgMultiplier B_rare q0 ω) ^ 2 ∂((rareBlock M T lam B_R).freshHistLaw N) :=
    mul_nonneg (mul_nonneg hlam (by positivity)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h1_nn : 0 ≤ rareMu T lam * (B_R ^ 2 / 2) *
      ∫ ω, (avgMultiplier B_rare q1 ω) ^ 2 ∂((rareBlock M T lam B_R).freshHistLaw N) :=
    mul_nonneg (mul_nonneg hmu0 (by positivity)) (integral_nonneg fun _ ↦ sq_nonneg _)
  by_cases hreg : η * (M : ℝ) * lam < 3
  · have hq1_lo : 1 - 1 / (4 * (T : ℝ)) ≤ q1 := by
      have hdiv : η * (M : ℝ) * rareMu T lam ≤ 1 / (4 * (T : ℝ)) := by
        rw [rareMu_def]
        exact (div_le_div_of_nonneg_right hreg.le (by positivity : (0 : ℝ) ≤ 12 * T)).trans_eq'
          (by ring) |>.trans_eq (by ring)
      dsimp only [q1]; linarith
    have hq1_hi : q1 ≤ 1 := by
      have : 0 ≤ η * (M : ℝ) * rareMu T lam := by positivity
      dsimp only [q1]; linarith
    have hlb := (hint_q q1).symm ▸ avgMultiplier_sq_integral_ge_of_near_one hM hT hq1_lo hq1_hi
    have hmul := mul_le_mul_of_nonneg_left hlb (mul_nonneg hmu0 (by positivity : 0 ≤ B_R ^ 2 / 2))
    have hrew : (1 / 2 : ℝ) * (rareMu T lam * (B_R ^ 2 / 2) * (9 / 16 : ℝ)) =
        (3 / 256 : ℝ) * (lam * B_R ^ 2 / (T : ℝ)) := by rw [rareMu_def]; ring
    have hcoef : (1 / 96 : ℝ) * lam * B_R ^ 2 / (T : ℝ) ≤
        (3 / 256 : ℝ) * (lam * B_R ^ 2 / (T : ℝ)) :=
      (mul_le_mul_of_nonneg_right (by norm_num : (1 / 96 : ℝ) ≤ 3 / 256)
        (by positivity : 0 ≤ lam * B_R ^ 2 / (T : ℝ))).trans_eq' (by ring)
    linarith
  · push Not at hreg
    have hq0_le : q0 ≤ -2 := by dsimp only [q0]; linarith
    have hlb := (hint_q q0).symm ▸ avgMultiplier_sq_integral_ge_of_le_neg_two hM hT hq0_le
    have hmul := mul_le_mul_of_nonneg_left hlb (mul_nonneg hlam (by positivity : 0 ≤ B_R ^ 2 / 2))
    have hrew : (1 / 2 : ℝ) * (lam * (B_R ^ 2 / 2) * (1 / (24 * (T : ℝ)))) =
        (1 / 96 : ℝ) * lam * B_R ^ 2 / (T : ℝ) := by ring
    linarith

end RareBlock

/-! ### 2. Orthogonal `H`-Smooth Calibration Block -/

section CalibBlock

/-- Client objective `(H / 2) * (x 0) ^ 2` of the 1D calibration block. -/
def calibObj {M : ℕ} (H : ℝ) (_m : Fin M) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (H / 2) * (x 0) ^ 2

/-- Client gradient `(H * x 0, ...)` of the 1D calibration block. -/
def calibGrad {M : ℕ} (H : ℝ) (_m : Fin M) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ H * x 0)

/-- Homogeneous 1D `H`-smooth calibration problem initialized at its minimizer `0`. -/
def calibBlock (M : ℕ) (H : ℝ) : ProblemInstance M 1 (Fin M) :=
  ProblemInstance.ofDeterministic (calibObj H) (calibGrad H)

/-- Definitional formula for `calibBlock`. -/
theorem calibBlock_def (M : ℕ) (H : ℝ) :
    calibBlock M H = ProblemInstance.ofDeterministic (calibObj H) (calibGrad H) := by rfl

private lemma calibBlock_globalObj {M : ℕ} (hM : 1 ≤ M) (H : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (calibBlock M H).globalObj x = (H / 2) * (x 0) ^ 2 := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  simp [calibBlock_def, ProblemInstance.globalObj_def, calibObj]

/-- Heterogeneous smoothness class membership of `calibBlock M H` (`H`, `H`, `0`, `0`, `0`, `0`)
at `xStar = 0`. -/
theorem inHeteroSmoothClassAt_calibBlock {M : ℕ} (hM : 1 ≤ M) {H : ℝ} (hH : 0 ≤ H) :
    InHeteroSmoothClassAt (calibBlock M H) H H 0 0 0 0 (0 : EuclideanSpace ℝ (Fin 1)) := by
  have hconv : ∀ m : Fin M, ConvexOn ℝ univ (calibObj H m) := fun _ ↦ by
    rw [show calibObj H _ = fun x : EuclideanSpace ℝ (Fin 1) ↦
      (H / 2) * (x 0 + 0) ^ 2 + 0 * (x 0 + 0) from funext fun x ↦ by simp [calibObj]]
    exact convexOn_coord_quad (div_nonneg hH zero_le_two)
  have hsmooth : ∀ m : Fin M, TauCeti.HasLipschitzGrad H (calibObj H m) (calibGrad H m) :=
    fun _ ↦ by
      rw [show calibObj H _ = fun x : EuclideanSpace ℝ (Fin 1) ↦
          (H / 2) * (x 0 + 0) ^ 2 + 0 * (x 0 + 0) from funext fun x ↦ by simp [calibObj],
        show calibGrad H _ = fun x : EuclideanSpace ℝ (Fin 1) ↦
          WithLp.toLp 2 (fun _ : Fin 1 ↦ H * (x 0 + 0) + 0) from
          funext fun x ↦ by ext i; simp [calibGrad]]
      exact hasLipschitzGrad_coord_quad hH le_rfl
  have hmin : IsMinOn (calibBlock M H).globalObj univ (0 : EuclideanSpace ℝ (Fin 1)) :=
    fun x _ ↦ by
      change (calibBlock M H).globalObj 0 ≤ (calibBlock M H).globalObj x
      rw [calibBlock_globalObj hM, calibBlock_globalObj hM]
      simpa using mul_nonneg (div_nonneg hH zero_le_two) (sq_nonneg (x 0))
  have hbase := inProblemClassAt_ofDeterministic hM le_rfl le_rfl hconv hsmooth hmin (by simp)
  refine inHeteroSmoothClassAt_iff_inZetaStarTauClassAt.mpr ⟨inZetaStarTauClassAt_iff.mpr
    ⟨hbase, hasOptHeterogeneity_iff.mpr ⟨le_rfl, ?_⟩,
      hasSecondOrderHeterogeneity_iff.mpr ⟨le_rfl, ?_⟩⟩, hbase.hasLipschitzGrad_globalObj⟩
  · have hz : ∀ m : Fin M, (calibBlock M H).gradF m 0 = 0 := fun _ ↦ by
      ext i; simp [calibBlock_def, calibGrad]
    simp [hz]
  · intro x y
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : ∀ m : Fin M, (calibBlock M H).gradF m x - (calibBlock M H).gradF m y =
        (calibBlock M H).globalGrad x - (calibBlock M H).globalGrad y := fun m ↦ by
      simp only [calibBlock_def, ProblemInstance.ofDeterministic_gradF,
        ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin]
      ext i; simp [calibGrad, Finset.sum_const, nsmul_eq_mul]; field_simp [hM_ne]
    simp [heq]

private lemma freshSGD_calibBlock_zero {M : ℕ} (H η : ℝ) :
    ∀ (t : ℕ) (ω : FreshHist M (Fin M) t), freshSGD (calibBlock M H) η t ω = 0
  | 0, _ => freshSGD_zero _ _ _
  | t + 1, ω' => by
    rw [freshSGD_succ, freshSGD_calibBlock_zero H η t (Fin.init ω'), calibBlock_def,
      ProblemInstance.ofDeterministic_gradLoss]
    ext i; simp [calibGrad]

/-- `calibBlock` incurs zero expected suboptimality for every horizon `N` and stepsize `η`. -/
theorem calibBlock_subopt_eq_zero {M : ℕ} (hM : 1 ≤ M) {H : ℝ} (hH : 0 ≤ H) (N : ℕ) (η : ℝ) :
    ∫ ω, ((calibBlock M H).globalObj (freshSGDOutput (calibBlock M H) N η ω) -
        (calibBlock M H).globalObj 0) ∂((calibBlock M H).freshHistLaw N) = 0 := by
  have hP := (inHeteroSmoothClassAt_calibBlock hM hH).inProblemClassAt
  have := hP.isProbabilityMeasure_freshHistLaw N
  simp [show ∀ ω : FreshHist M (Fin M) N, freshSGDOutput (calibBlock M H) N η ω = 0 from
    fun ω ↦ by simp only [freshSGDOutput_def, freshSGD_calibBlock_zero, finAvgVec_zero]]

end CalibBlock

end Papers.arxiv_2607_14731

end
