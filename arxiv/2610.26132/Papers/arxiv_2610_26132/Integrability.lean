module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_26132.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Integrability and Compactified Trajectory Measures

Establishes the uniform weighted integrability bound (`lem:uniform_integrability`), compactified
homogenized dynamics (`eq:compactified_dynamics_homogeneous`), continuous blow-up extension, and
feasibility of stopped trajectory measures (`def:compactified_measures`).

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Sections 2–3,
`\label{lem:uniform_integrability}` through `\label{eq:uniform_weighted_mass_bound}`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2610_26132

/-! ### Compactification Geometry and Compactness -/

private lemma one_add_even_pow_pos {q : ℕ} (hq : Even q) (x : ℝ) : 0 < 1 + x ^ q := by
  linarith [hq.pow_nonneg x]

private lemma rpow_one_div_pow_eq {y : ℝ} (hy : 0 ≤ y) {q : ℕ} (hq0 : 0 < q) :
    (y ^ ((1 : ℝ) / q)) ^ q = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hq0.ne'), Real.rpow_one]

private lemma continuous_eval_poly (f : ℝ[X]) : Continuous (fun y : ℝ ↦ f.eval y) := by
  rw [show (fun y : ℝ ↦ f.eval y) =
    fun y ↦ ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * y ^ i from
    funext fun y ↦ f.eval_eq_sum_range y]; fun_prop

/-- The second coordinate `w = (1 + x ^ q) ^ (-(1 / q))` of `compactifyPoint` is positive. -/
theorem compactifyPoint_snd_pos {q : ℕ} (hq : Even q) (x : ℝ) :
    0 < (compactifyPoint q x).2 := by
  rw [compactifyPoint_def]
  exact div_pos zero_lt_one (Real.rpow_pos_of_pos (one_add_even_pow_pos hq x) _)

/-- The inverse map `(z, w) ↦ z / w` recovers `x` from `compactifyPoint q x`. -/
theorem compactifyPoint_div {q : ℕ} (hq : Even q) (x : ℝ) :
    (compactifyPoint q x).1 / (compactifyPoint q x).2 = x := by
  rw [compactifyPoint_def, div_div_div_cancel_right₀
    (Real.rpow_pos_of_pos (one_add_even_pow_pos hq x) _).ne', div_one]

/-- Along `compactifyPoint q x`, `z ^ q` equals `boundedCost q x`. -/
theorem compactifyPoint_fst_pow {q : ℕ} (hq : Even q) (hq0 : 0 < q) (x : ℝ) :
    (compactifyPoint q x).1 ^ q = boundedCost q x := by
  rw [compactifyPoint_def, boundedCost_def, div_pow,
    rpow_one_div_pow_eq (one_add_even_pow_pos hq x).le hq0]

/-- Along `compactifyPoint q x`, `w ^ q = (1 + x ^ q)⁻¹`. -/
theorem compactifyPoint_snd_pow {q : ℕ} (hq : Even q) (hq0 : 0 < q) (x : ℝ) :
    (compactifyPoint q x).2 ^ q = 1 / (1 + x ^ q) := by
  rw [compactifyPoint_def, div_pow, one_pow, rpow_one_div_pow_eq (one_add_even_pow_pos hq x).le hq0]

/-- Every point `compactifyPoint q x` lies in `compactStateSpace q`. -/
theorem compactifyPoint_mem_compactStateSpace {q : ℕ} (hq : Even q) (hq0 : 0 < q) (x : ℝ) :
    compactifyPoint q x ∈ compactStateSpace q := by
  rw [mem_compactStateSpace_iff, compactifyPoint_fst_pow hq hq0, compactifyPoint_snd_pow hq hq0,
    boundedCost_def]
  refine ⟨?_, (compactifyPoint_snd_pos hq x).le⟩; field_simp [(one_add_even_pow_pos hq x).ne']; ring

/-- The image of `[xMin, xMax]` under `compactifyPoint q` equals `compactInitialSet q xMin xMax`.
-/
theorem compactifyPoint_image_Icc_eq_compactInitialSet {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    (xMin xMax : ℝ) : compactifyPoint q '' Set.Icc xMin xMax = compactInitialSet q xMin xMax := by
  ext p; simp only [mem_image, mem_Icc, mem_compactInitialSet_iff, mem_compactStateSpace_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxmin, hxmax⟩, rfl⟩
    have hz := (div_eq_iff (compactifyPoint_snd_pos hq x).ne').mp (compactifyPoint_div hq x)
    refine ⟨(mem_compactStateSpace_iff).mp (compactifyPoint_mem_compactStateSpace hq hq0 x),
      ?_, ?_⟩ <;> rw [hz] <;> nlinarith [compactifyPoint_snd_pos hq x]
  · rintro ⟨⟨hpq, hw0⟩, hzmin, hzmax⟩
    have hw_ne : p.2 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, sub_zero] at hzmin
      rw [h0, mul_zero, zero_sub, Right.nonneg_neg_iff] at hzmax
      rw [le_antisymm hzmax hzmin, h0, zero_pow hq0.ne', add_zero] at hpq; exact zero_ne_one hpq
    have hw_pos : 0 < p.2 := lt_of_le_of_ne hw0 (Ne.symm hw_ne)
    have hrpow : (1 + (p.1 / p.2) ^ q) ^ ((1 : ℝ) / q) = p.2⁻¹ := by
      have h1 : 1 + (p.1 / p.2) ^ q = (p.2⁻¹) ^ q := by
        rw [div_pow, inv_pow]; field_simp [hw_ne]; linarith
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hw0),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hq0.ne'), Real.rpow_one]
    refine ⟨p.1 / p.2,
      ⟨(le_div_iff₀ hw_pos).mpr (by linarith), (div_le_iff₀ hw_pos).mpr (by linarith)⟩,
      Prod.ext (by rw [compactifyPoint_def, hrpow, div_inv_eq_mul, div_mul_cancel₀ _ hw_ne])
        (by rw [compactifyPoint_def, hrpow, one_div, inv_inv])⟩

/-- The compactified state space `ℬ_q` is compact for positive even `q`. -/
theorem compactStateSpace_isCompact {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    IsCompact (compactStateSpace q) := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    (by rw [compactStateSpace_def]; exact (isClosed_eq ((continuous_fst.pow q).add
      (continuous_snd.pow q)) continuous_const).inter (isClosed_le continuous_const continuous_snd))
    fun p hp ↦ ?_
  rw [mem_compactStateSpace_iff] at hp
  exact ⟨abs_le.mp (le_of_pow_le_pow_left₀ hq0.ne' zero_le_one (by
    rw [hq.pow_abs, one_pow]; linarith [hq.pow_nonneg p.2])), abs_le.mp (le_of_pow_le_pow_left₀
    hq0.ne' zero_le_one (by rw [hq.pow_abs, one_pow]; linarith [hq.pow_nonneg p.1]))⟩

/-- The compactified initial set `𝒴_0` is compact for positive even `q`. -/
theorem compactInitialSet_isCompact {q : ℕ} (hq : Even q) (hq0 : 0 < q) (xMin xMax : ℝ) :
    IsCompact (compactInitialSet q xMin xMax) := by
  rw [compactInitialSet_def]; exact (compactStateSpace_isCompact hq hq0).inter_right
    ((isClosed_le continuous_const (continuous_fst.sub (continuous_const.mul continuous_snd))).inter
      (isClosed_le continuous_const ((continuous_const.mul continuous_snd).sub continuous_fst)))

/-! ### Homogenized Compactified Dynamics -/

private lemma eval_homogenizedPoly_eq_mul_pow (f : ℝ[X]) {z w : ℝ} (hw : w ≠ 0) :
    MvPolynomial.eval ![z, w] (homogenizedPoly f f.natDegree) =
      f.eval (z / w) * w ^ f.natDegree := by
  rw [eval_homogenizedPoly, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow]
  rw [show w ^ f.natDegree = w ^ i * w ^ (f.natDegree - i) by rw [← pow_add, Nat.add_sub_of_le hi] ]
  field_simp [hw]

/-- Along any differentiable scalar trajectory `x'(t) = f(x(t))`, the compactified trajectory
`γ(t) = compactifyPoint q (x(t))` satisfies the homogenized dynamics
`z' = w^{q + 1 - d} f̃(z, w)` and `w' = -z^{q - 1} w^{2 - d} f̃(z, w)`. -/
theorem compactified_ode_deriv {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x : ℝ → ℝ} {t : ℝ} (hx : HasDerivAt x (f.eval (x t)) t) :
    HasDerivAt (fun s ↦ (compactifyPoint q (x s)).1)
      ((compactifyPoint q (x t)).2 ^ ((q + 1 : ℤ) - f.natDegree) *
        MvPolynomial.eval ![(compactifyPoint q (x t)).1, (compactifyPoint q (x t)).2]
          (homogenizedPoly f f.natDegree)) t ∧
    HasDerivAt (fun s ↦ (compactifyPoint q (x s)).2) (-((compactifyPoint q (x t)).1 ^ (q - 1)) *
        (compactifyPoint q (x t)).2 ^ ((2 : ℤ) - f.natDegree) *
        MvPolynomial.eval ![(compactifyPoint q (x t)).1, (compactifyPoint q (x t)).2]
          (homogenizedPoly f f.natDegree)) t := by
  set α : ℝ := -((1 : ℝ) / q); set u : ℝ → ℝ := fun s ↦ 1 + x s ^ q
  set z := (compactifyPoint q (x t)).1; set w := (compactifyPoint q (x t)).2
  have hu_pos := one_add_even_pow_pos hq (x t)
  have hw_pos : 0 < w := compactifyPoint_snd_pos hq (x t)
  have hw_fun : (fun s ↦ (compactifyPoint q (x s)).2) = fun s ↦ u s ^ α := funext fun s ↦ by
    simp [u, α, compactifyPoint_def, Real.rpow_neg (one_add_even_pow_pos hq (x s)).le]
  have hz_fun : (fun s ↦ (compactifyPoint q (x s)).1) = fun s ↦ x s * u s ^ α := funext fun s ↦ by
    simp [u, α, compactifyPoint_def, div_eq_mul_inv,
      Real.rpow_neg (one_add_even_pow_pos hq (x s)).le]
  have hw0 := (@Real.hasDerivAt_rpow_const (u t) α (Or.inl hu_pos.ne')).comp t
    (by simpa [u] using (hx.pow q).const_add 1)
  have hmem := (mem_compactStateSpace_iff).mp (compactifyPoint_mem_compactStateSpace hq hq0 (x t))
  have hwu : u t ^ (α - 1) = w ^ (q + 1) := by
    rw [Real.rpow_sub hu_pos, Real.rpow_one, (congrFun hw_fun t).symm, div_eq_mul_inv,
      ← (by rw [compactifyPoint_snd_pow hq hq0, one_div] : w ^ q = (u t)⁻¹), pow_succ']
  have hαq : α * (q : ℝ) = -1 := by simp only [α]; field_simp [Nat.cast_ne_zero.mpr hq0.ne']
  have hhom := eval_homogenizedPoly_eq_mul_pow f (z := z) (w := w) hw_pos.ne'
  have hne1 : w ^ (q - 1) ≠ 0 := pow_ne_zero _ hw_pos.ne'
  have hne2 : w ^ f.natDegree ≠ 0 := pow_ne_zero _ hw_pos.ne'
  have hw_rhs : α * u t ^ (α - 1) * (q * x t ^ (q - 1) * f.eval (x t)) =
      -(z ^ (q - 1)) * w ^ ((2 : ℤ) - f.natDegree) *
        MvPolynomial.eval ![z, w] (homogenizedPoly f f.natDegree) := by
    rw [hwu, (compactifyPoint_div hq (x t)).symm, hhom, div_pow,
      zpow_sub₀ hw_pos.ne' (2 : ℤ) f.natDegree, zpow_ofNat, zpow_natCast,
      show w ^ (q + 1) = w ^ 2 * w ^ (q - 1) by rw [← pow_add]; congr 1; omega]
    have h1 : α * (w ^ 2 * w ^ (q - 1)) * ((q : ℝ) * (z ^ (q - 1) / w ^ (q - 1)) * f.eval (z / w)) =
        (α * (q : ℝ)) * (z ^ (q - 1) * w ^ 2 * f.eval (z / w)) := by field_simp [hne1]
    rw [h1, hαq]; field_simp [hne2]
  have hz_rhs : f.eval (x t) * u t ^ α +
      x t * (α * u t ^ (α - 1) * (q * x t ^ (q - 1) * f.eval (x t))) =
      w ^ ((q + 1 : ℤ) - f.natDegree) *
        MvPolynomial.eval ![z, w] (homogenizedPoly f f.natDegree) := by
    have hxt : x t = z / w := (compactifyPoint_div hq (x t)).symm
    have hut : u t ^ α = w := (congrFun hw_fun t).symm
    rw [hw_rhs, hut, hxt, hhom,
      ← Nat.cast_add_one, zpow_sub₀ (a := w) hw_pos.ne' ((q + 1 : ℕ) : ℤ) f.natDegree,
      zpow_sub₀ (a := w) hw_pos.ne' (2 : ℤ) f.natDegree, zpow_natCast, zpow_ofNat, zpow_natCast]
    have hzq : z * z ^ (q - 1) = z ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq0]
    have hwq' : w ^ q = 1 - z ^ q := by linarith [hmem.1]
    rw [pow_succ' w q, hwq']
    clear_value z w
    field_simp [hw_pos.ne', hne2]
    rw [hzq]; ring
  rw [hz_fun, hw_fun]; exact ⟨(hx.mul hw0).congr_deriv hz_rhs, hw0.congr_deriv hw_rhs⟩

/-! ### Continuous Extension to Finite Blow-Up Time -/

private lemma tendsto_compactifyPoint_atTop {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    Tendsto (compactifyPoint q) atTop (𝓝 (1, 0)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hw : Tendsto (fun x : ℝ ↦ (compactifyPoint q x).2) atTop (𝓝 0) := by
    simpa only [compactifyPoint_def, Function.comp_def] using tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (one_div_pos.mpr hq_pos)).comp
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop hq0.ne')))
  have hzw : Tendsto (fun x : ℝ ↦ (compactifyPoint q x).1 ^ q) atTop (𝓝 1) := by
    rw [show (fun x : ℝ ↦ (compactifyPoint q x).1 ^ q) =
      fun x ↦ 1 - (compactifyPoint q x).2 ^ q from funext fun x ↦ by
        linarith [((mem_compactStateSpace_iff).mp
          (compactifyPoint_mem_compactStateSpace hq hq0 x)).1] ]
    simpa only [zero_pow hq0.ne', sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hw.pow q)
  have hlim := (@Real.continuousAt_rpow_const 1 ((1 : ℝ) / q) (Or.inl one_ne_zero)).tendsto.comp hzw
  rw [Real.one_rpow] at hlim; refine (hlim.congr' ?_).prodMk_nhds hw
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hz0 : 0 ≤ (compactifyPoint q x).1 := by
    rw [compactifyPoint_def]
    exact div_nonneg hx.le (Real.rpow_nonneg (one_add_even_pow_pos hq x).le _)
  change ((compactifyPoint q x).1 ^ q) ^ ((1 : ℝ) / q) = (compactifyPoint q x).1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz0, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

private lemma tendsto_compactifyPoint_atBot {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    Tendsto (compactifyPoint q) atBot (𝓝 (-1, 0)) := by
  rw [show compactifyPoint q = fun x : ℝ ↦ (-(compactifyPoint q (-x)).1, (compactifyPoint q (-x)).2)
    by ext x <;> simp [compactifyPoint_def, hq.neg_pow, neg_div] ]
  exact (continuous_fst.neg.prodMk continuous_snd).continuousAt.tendsto.comp
    ((tendsto_compactifyPoint_atTop hq hq0).comp tendsto_neg_atBot_atTop)

private lemma continuousOn_ne_zero_const_sign {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, g t ≠ 0) :
    (∀ t ∈ Set.Icc a b, 0 < g t) ∨ (∀ t ∈ Set.Icc a b, g t < 0) := by
  rcases le_or_gt a b with hab | hgt
  · rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with hneg | hpos
    · right; intro t ht; by_contra! hge
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 (hg.mono (Icc_subset_Icc_right ht.2))
        (⟨hneg.le, hge⟩ : (0 : ℝ) ∈ Set.Icc (g a) (g t))
      exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
    · left; intro t ht; by_contra! hle
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 (hg.mono (Icc_subset_Icc_right ht.2))
        (⟨hle, hpos.le⟩ : (0 : ℝ) ∈ Set.Icc (g t) (g a))
      exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  · exact Or.inl fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hgt)

private lemma continuousOn_maximalSol_Icc (f : ℝ[X]) (x₀ b : ℝ)
    (hb : ENNReal.ofReal b < (maximalScalarSolution f x₀).1) :
    ContinuousOn (maximalScalarSolution f x₀).2 (Set.Icc 0 b) := by
  have hs := (isMaximalScalarSolution_def f x₀ _ _).mp (maximalScalarSolution_spec f x₀)
  exact fun t ht ↦ (hs.2.2.1 t ht.1
    (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hb)).continuousAt.continuousWithinAt

/-- Every maximal scalar solution admits a continuous extension `γ : ℝ → ℝ × ℝ` on `[0, τ]` in
`ℬ_q` for any `0 ≤ τ` with `ENNReal.ofReal τ ≤ tmax(x₀)`, reaching `(±1, 0)` when
`ENNReal.ofReal τ = tmax(x₀)` and vanishing outside `[0, τ]`. -/
theorem exists_continuous_compactified_extension {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x₀ τ : ℝ} (hτ0 : 0 ≤ τ) (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 τ) ∧
      (∀ t ∈ Set.Ico 0 τ, γ t = compactifyPoint q ((maximalScalarSolution f x₀).2 t)) ∧
      (∀ t ∈ Set.Icc 0 τ, γ t ∈ compactStateSpace q) ∧
      (ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 →
        γ τ = compactifyPoint q ((maximalScalarSolution f x₀).2 τ)) ∧
      (ENNReal.ofReal τ = (maximalScalarSolution f x₀).1 → (γ τ).2 = 0 ∧ (γ τ).1 ^ q = 1) ∧
      (∀ t ∉ Set.Icc 0 τ, γ t = (0, 0)) := by
  set tmax := (maximalScalarSolution f x₀).1; set sol := (maximalScalarSolution f x₀).2
  have hspec := (isMaximalScalarSolution_def f x₀ tmax sol).mp (maximalScalarSolution_spec f x₀)
  have hcont_pt : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tmax →
      ContinuousAt (fun s ↦ compactifyPoint q (sol s)) t := fun t ht0 htt ↦ by
    have hsol_c := (hspec.2.2.1 t ht0 htt).continuousAt
    have hden_pos := one_add_even_pow_pos hq (sol t)
    have hbase_c : ContinuousAt (fun s ↦ 1 + sol s ^ q) t := by fun_prop
    have hden_c : ContinuousAt (fun s ↦ (1 + sol s ^ q) ^ ((1 : ℝ) / q)) t :=
      hbase_c.rpow_const (Or.inl hden_pos.ne')
    have hden_ne : (1 + sol t ^ q) ^ ((1 : ℝ) / q) ≠ 0 := (Real.rpow_pos_of_pos hden_pos _).ne'
    rw [show (fun s ↦ compactifyPoint q (sol s)) = fun s ↦
      (sol s / (1 + sol s ^ q) ^ ((1 : ℝ) / q), 1 / (1 + sol s ^ q) ^ ((1 : ℝ) / q))
      from funext fun s ↦ compactifyPoint_def q (sol s)]
    exact (hsol_c.div hden_c hden_ne).prodMk (continuousAt_const.div hden_c hden_ne)
  have hwrap : ∀ g : ℝ → ℝ × ℝ, ContinuousOn g (Set.Icc 0 τ) →
      (∀ t ∈ Set.Ico 0 τ, g t = compactifyPoint q (sol t)) →
      (∀ t ∈ Set.Icc 0 τ, g t ∈ compactStateSpace q) →
      (ENNReal.ofReal τ < tmax → g τ = compactifyPoint q (sol τ)) →
      (ENNReal.ofReal τ = tmax → (g τ).2 = 0 ∧ (g τ).1 ^ q = 1) →
      ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 τ) ∧
        (∀ t ∈ Set.Ico 0 τ, γ t = compactifyPoint q (sol t)) ∧
        (∀ t ∈ Set.Icc 0 τ, γ t ∈ compactStateSpace q) ∧
        (ENNReal.ofReal τ < tmax → γ τ = compactifyPoint q (sol τ)) ∧
        (ENNReal.ofReal τ = tmax → (γ τ).2 = 0 ∧ (γ τ).1 ^ q = 1) ∧
        (∀ t ∉ Set.Icc 0 τ, γ t = (0, 0)) := fun g h1 h2 h3 h4 h5 ↦
    ⟨Set.piecewise (Set.Icc 0 τ) g (fun _ ↦ (0, 0)),
      h1.congr fun _ ht ↦ Set.piecewise_eq_of_mem (Set.Icc 0 τ) g (fun _ ↦ (0, 0)) ht,
      fun _ ht ↦
        (Set.piecewise_eq_of_mem (Set.Icc 0 τ) g (fun _ ↦ (0, 0)) ⟨ht.1, ht.2.le⟩).trans (h2 _ ht),
      fun _ ht ↦ Set.piecewise_eq_of_mem (Set.Icc 0 τ) g (fun _ ↦ (0, 0)) ht ▸ h3 _ ht,
      fun hlt ↦
        (Set.piecewise_eq_of_mem (Set.Icc 0 τ) g (fun _ ↦ (0, 0)) ⟨hτ0, le_rfl⟩).trans (h4 hlt),
      fun heq ↦ by
        rw [Set.piecewise_eq_of_mem (Set.Icc 0 τ) g (fun _ ↦ (0, 0)) ⟨hτ0, le_rfl⟩]; exact h5 heq,
      fun _ ht ↦ Set.piecewise_eq_of_notMem (Set.Icc 0 τ) g (fun _ ↦ (0, 0)) ht⟩
  rcases lt_or_eq_of_le hτmax with hlt | heq
  · exact hwrap (fun t ↦ compactifyPoint q (sol t)) (fun t ht ↦ (hcont_pt t ht.1
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hlt)).continuousWithinAt)
      (fun _ _ ↦ rfl) (fun t _ ↦ compactifyPoint_mem_compactStateSpace hq hq0 (sol t))
      (fun _ ↦ rfl) (fun h ↦ absurd h hlt.ne)
  · have hτ_pos : 0 < τ := (ENNReal.ofReal_pos).mp (heq.symm ▸ hspec.1)
    have hblow : Tendsto (fun t ↦ |sol t|) (𝓝[<] τ) atTop := by
      simpa [← heq, ENNReal.toReal_ofReal hτ0] using hspec.2.2.2 (heq ▸ ENNReal.ofReal_lt_top)
    obtain ⟨a, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (tendsto_atTop.mp hblow 1)
    let a₀ := max a 0; have ha₀_lt : a₀ < τ := max_lt ha_lt hτ_pos
    have hge1 : ∀ t ∈ Set.Ioo a₀ τ, 1 ≤ |sol t| :=
      fun t ht ↦ ha_sub ⟨lt_of_le_of_lt (le_max_left a 0) ht.1, ht.2⟩
    have htMid : (a₀ + τ) / 2 ∈ Set.Ioo a₀ τ := ⟨by linarith, by linarith⟩
    have hcont_ioo : ContinuousOn sol (Set.Ioo a₀ τ) := fun t ht ↦
      (hspec.2.2.1 t ((le_max_right a 0).trans ht.1.le)
        (heq ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ((le_max_right a 0).trans
          ht.1.le)).mpr ht.2)).continuousAt.continuousWithinAt
    have hret : ∀ ep : ℝ × ℝ, ep ∈ compactStateSpace q → ep.2 = 0 → ep.1 ^ q = 1 →
        Tendsto (compactifyPoint q ∘ sol) (𝓝[<] τ) (𝓝 ep) →
        ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 τ) ∧
          (∀ t ∈ Set.Ico 0 τ, γ t = compactifyPoint q (sol t)) ∧
          (∀ t ∈ Set.Icc 0 τ, γ t ∈ compactStateSpace q) ∧
          (ENNReal.ofReal τ < tmax → γ τ = compactifyPoint q (sol τ)) ∧
          (ENNReal.ofReal τ = tmax → (γ τ).2 = 0 ∧ (γ τ).1 ^ q = 1) ∧
          (∀ t ∉ Set.Icc 0 τ, γ t = (0, 0)) := fun ep hep he2 he1 hlim ↦
      hwrap (fun t ↦ if t = τ then ep else compactifyPoint q (sol t)) (fun t ht ↦ by
        rcases lt_or_eq_of_le ht.2 with htlt | rfl
        · refine ((hcont_pt t ht.1 (heq ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr
            htlt)).congr_of_eventuallyEq ?_).continuousWithinAt
          filter_upwards [eventually_ne_nhds htlt.ne] with s hs using ite_eq_right hs
        · rw [ContinuousWithinAt, ite_eq_left rfl, nhdsWithin_Icc_eq_nhdsLE hτ_pos,
            ← Iio_union_right, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
          refine ⟨hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with s (hs : s < t) using
            (ite_eq_right hs.ne).symm), ?_⟩
          simpa only [ite_true] using
            tendsto_pure_nhds (fun s ↦ if s = t then ep else compactifyPoint q (sol s)) t)
        (fun _ ht ↦ ite_eq_right ht.2.ne) (fun t _ ↦ by
          split_ifs; exacts [hep, compactifyPoint_mem_compactStateSpace hq hq0 (sol t)])
        (fun hlt ↦ absurd heq hlt.ne) (fun _ ↦ by simp only [ite_true]; exact ⟨he2, he1⟩)
    rcases lt_or_gt_of_ne (show sol ((a₀ + τ) / 2) ≠ 0 from fun h0 ↦ by
        have := hge1 ((a₀ + τ) / 2) htMid; rw [h0, abs_zero] at this; linarith) with hneg | hpos
    · have hn : ∀ t ∈ Set.Ioo a₀ τ, sol t < 0 := fun t ht ↦ by
        by_contra! hle
        rcases (isConnected_Ioo ha₀_lt).isPreconnected.intermediate_value htMid ht hcont_ioo
          ⟨hneg.le, hle⟩ with ⟨s, hs, hs0⟩
        have := hge1 s hs; rw [hs0, abs_zero] at this; linarith
      exact hret (-1, 0) (by simp [mem_compactStateSpace_iff, hq.neg_one_pow, hq0.ne']) rfl
        hq.neg_one_pow ((tendsto_compactifyPoint_atBot hq hq0).comp (tendsto_neg_atTop_iff.mp
          (hblow.congr' (by
            filter_upwards [Ioo_mem_nhdsLT ha₀_lt] with s hs
            exact abs_of_neg (hn s hs)))))
    · have hp : ∀ t ∈ Set.Ioo a₀ τ, 0 < sol t := fun t ht ↦ by
        by_contra! hge
        rcases (isConnected_Ioo ha₀_lt).isPreconnected.intermediate_value ht htMid hcont_ioo
          ⟨hge, hpos.le⟩ with ⟨s, hs, hs0⟩
        have := hge1 s hs; rw [hs0, abs_zero] at this; linarith
      exact hret (1, 0) (by simp [mem_compactStateSpace_iff, hq0.ne']) rfl (one_pow q)
        ((tendsto_compactifyPoint_atTop hq hq0).comp (hblow.congr' (by
          filter_upwards [Ioo_mem_nhdsLT ha₀_lt] with s hs
          exact abs_of_pos (hp s hs))))

/-- Canonical continuous compactified trajectory on `[0, τ]` (extended by `0` outside `[0, τ]`). -/
noncomputable def compactifiedTrajectory (f : ℝ[X]) (q : ℕ) (x₀ τ : ℝ) : ℝ → ℝ × ℝ :=
  if h : Even q ∧ 0 < q ∧ 0 ≤ τ ∧ ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1 then
    (exists_continuous_compactified_extension h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else fun _ ↦ (0, 0)

private lemma compactifiedTrajectory_spec {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x₀ τ : ℝ} (hτ0 : 0 ≤ τ) (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1) :
    ContinuousOn (compactifiedTrajectory f q x₀ τ) (Set.Icc 0 τ) ∧
      (∀ t ∈ Set.Ico 0 τ,
        compactifiedTrajectory f q x₀ τ t = compactifyPoint q ((maximalScalarSolution f x₀).2 t)) ∧
      (∀ t ∈ Set.Icc 0 τ, compactifiedTrajectory f q x₀ τ t ∈ compactStateSpace q) ∧
      (ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 →
        compactifiedTrajectory f q x₀ τ τ =
          compactifyPoint q ((maximalScalarSolution f x₀).2 τ)) ∧
      (ENNReal.ofReal τ = (maximalScalarSolution f x₀).1 →
        (compactifiedTrajectory f q x₀ τ τ).2 = 0 ∧
        (compactifiedTrajectory f q x₀ τ τ).1 ^ q = 1) ∧
      (∀ t ∉ Set.Icc 0 τ, compactifiedTrajectory f q x₀ τ t = (0, 0)) := by
  unfold compactifiedTrajectory
  rw [dite_eq_left_of_eq_true (eq_true ⟨hq, hq0, hτ0, hτmax⟩)]
  exact (exists_continuous_compactified_extension hq hq0 hτ0 hτmax).choose_spec

private lemma compactifiedTrajectory_zero {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x₀ τ : ℝ} (hτ0 : 0 ≤ τ) (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1) :
    compactifiedTrajectory f q x₀ τ 0 = compactifyPoint q x₀ := by
  have hsp := compactifiedTrajectory_spec hq hq0 hτ0 hτmax
  have hs := (isMaximalScalarSolution_def _ _ _ _).mp (maximalScalarSolution_spec f x₀)
  rcases eq_or_lt_of_le hτ0 with rfl | hpos
  · rw [hsp.2.2.2.1 (by simpa using hs.1), hs.2.1]
  · rw [hsp.2.1 0 ⟨le_rfl, hpos⟩, hs.2.1]

private lemma compactifiedTrajectory_measurable {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x₀ τ : ℝ} (hτ0 : 0 ≤ τ) (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1) :
    Measurable (compactifiedTrajectory f q x₀ τ) := by
  have hsp := compactifiedTrajectory_spec hq hq0 hτ0 hτmax
  intro s hs
  have hpre : compactifiedTrajectory f q x₀ τ ⁻¹' s =
      (Subtype.val '' (((Set.Icc 0 τ).domRestrict (compactifiedTrajectory f q x₀ τ)) ⁻¹' s)) ∪
        ((Set.Icc 0 τ)ᶜ ∩ ((fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) ⁻¹' s)) := by
    ext t; simp only [mem_preimage, mem_union, mem_image, Subtype.exists,
      exists_and_right, exists_eq_right, mem_inter_iff, mem_compl_iff]
    by_cases ht : t ∈ Set.Icc 0 τ
    · simp [ht, Set.domRestrict_apply]
    · simp [ht, hsp.2.2.2.2.2 t ht]
  rw [hpre]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
    (hsp.1.domRestrict.measurable hs)).union (measurableSet_Icc.compl.inter (measurable_const hs))

/-! ### Uniform Integrability along Scalar Trajectories (`lem:uniform_integrability`) -/

private lemma sSup_sublevel_abs_eq {g : ℝ → ℝ} {u v R : ℝ} (hg : ContinuousOn g (Set.Icc u v))
    (hu : |g u| ≤ R) (huv : u ≤ v) :
    let t₀ := sSup {t ∈ Set.Icc u v | |g t| ≤ R}
    t₀ ∈ {t ∈ Set.Icc u v | |g t| ≤ R} ∧
      (t₀ < v → (∀ t ∈ Set.Ioc t₀ v, R < |g t|) ∧ |g t₀| = R) := by
  have hS : IsCompact {t ∈ Set.Icc u v | |g t| ≤ R} := by
    rw [show {t ∈ Set.Icc u v | |g t| ≤ R} = Subtype.val '' {x : Set.Icc u v | |g x.1| ≤ R} by
      ext t; simp [and_comm] ]
    exact (((isCompact_iff_isCompact_univ.mp (isCompact_Icc (a := u) (b := v))).of_isClosed_subset
      (isClosed_le
        (continuousOn_iff_continuous_domRestrict.mp (continuous_abs.comp_continuousOn hg))
        continuous_const) (subset_univ _))).image continuous_subtype_val
  have hmem := hS.sSup_mem ⟨u, ⟨le_rfl, huv⟩, hu⟩; set t₀ := sSup {t ∈ Set.Icc u v | |g t| ≤ R}
  refine ⟨hmem, fun hlt ↦ ?_⟩
  have hgt : ∀ t ∈ Set.Ioc t₀ v, R < |g t| := fun t ht ↦ by
    by_contra! hle
    exact not_lt.mpr (le_csSup hS.bddAbove ⟨⟨hmem.1.1.trans ht.1.le, ht.2⟩, hle⟩) ht.1
  exact ⟨hgt, le_antisymm hmem.2 (ge_of_tendsto ((continuous_abs.continuousWithinAt.comp
    (hg t₀ hmem.1) (mapsTo_univ _ _)).mono_left (nhdsWithin_le_of_mem (mem_of_superset
      (Ioo_mem_nhdsGT hlt) fun t ht ↦ ⟨hmem.1.1.trans ht.1.le, ht.2.le⟩)))
    (by filter_upwards [Ioo_mem_nhdsGT hlt] with t ht using (hgt t ⟨ht.1, ht.2.le⟩).le))⟩

private lemma abs_sol_deriv_of_ge_R {f : ℝ[X]} {xMin xMax R c τ : ℝ}
    (hgrowth : IsPolynomialGrowthBound f xMin xMax R c) {x₀ : ℝ}
    (hτmax : ENNReal.ofReal τ < (maximalScalarSolution f x₀).1)
    {a b : ℝ} (hab : Set.Icc a b ⊆ Set.Icc 0 τ)
    (hgeR : ∀ t ∈ Set.Icc a b, R ≤ |(maximalScalarSolution f x₀).2 t|) :
    ∃ σ : ℝ, (∀ t ∈ Set.Icc a b,
        |(maximalScalarSolution f x₀).2 t| = σ * (maximalScalarSolution f x₀).2 t) ∧
      (∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ σ * (maximalScalarSolution f x₀).2 s)
        (σ * f.eval ((maximalScalarSolution f x₀).2 t)) t) ∧
      ((∀ t ∈ Set.Icc a b, c * |(maximalScalarSolution f x₀).2 t| ^ f.natDegree ≤
          σ * f.eval ((maximalScalarSolution f x₀).2 t)) ∨
       (∀ t ∈ Set.Icc a b, σ * f.eval ((maximalScalarSolution f x₀).2 t) ≤
          -(c * |(maximalScalarSolution f x₀).2 t| ^ f.natDegree))) := by
  set sol := (maximalScalarSolution f x₀).2; set σ : ℝ := if 0 ≤ sol a then 1 else -1
  have hg := (isPolynomialGrowthBound_def f xMin xMax R c).mp hgrowth
  have hs := (isMaximalScalarSolution_def f x₀ _ sol).mp (maximalScalarSolution_spec f x₀)
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt sol (f.eval (sol t)) t := fun t ht ↦
    hs.2.2.1 t (hab ht).1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hab ht).2) hτmax)
  have hcont : ContinuousOn sol (Set.Icc a b) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hσ_b : ∀ t ∈ Set.Icc a b, c * |sol t| ^ f.natDegree ≤ |σ * f.eval (sol t)| := fun t ht ↦ by
    rw [abs_mul, (by simp only [σ]; split_ifs <;> norm_num : |σ| = 1), one_mul]
    exact hg.2.2.2 (sol t) (hgeR t ht)
  refine ⟨σ, ?_, fun t ht ↦ (hderiv t ht).const_mul σ, ?_⟩
  · rcases continuousOn_ne_zero_const_sign hcont (fun t ht h0 ↦ by
        have := hgeR t ht; rw [h0, abs_zero] at this; linarith [hg.1]) with hp | hn
    · exact fun t ht ↦ by
        simp [σ, ite_eq_left (hp a ⟨le_rfl, ht.1.trans ht.2⟩).le, abs_of_pos (hp t ht)]
    · exact fun t ht ↦ by
        simp [σ, ite_eq_right (not_le.mpr (hn a ⟨le_rfl, ht.1.trans ht.2⟩)), abs_of_neg (hn t ht)]
  · rcases continuousOn_ne_zero_const_sign (continuous_const.continuousOn.mul
      ((continuous_eval_poly f).continuousOn.comp hcont (mapsTo_univ _ _))) (fun t ht h0 ↦ by
        have hb := hσ_b t ht
        have h0' : σ * f.eval (sol t) = 0 := h0
        rw [h0', abs_zero] at hb
        have hpos : 0 < c * |sol t| ^ f.natDegree :=
          mul_pos hg.2.1 (pow_pos (by linarith [hg.1, hgeR t ht]) f.natDegree)
        linarith)
      with hp | hn
    · exact Or.inl fun t ht ↦ by
        have hb := hσ_b t ht
        have hp' : 0 < σ * f.eval (sol t) := hp t ht
        rwa [abs_of_pos hp'] at hb
    · exact Or.inr fun t ht ↦ by
        have hb := hσ_b t ht
        have hn' : σ * f.eval (sol t) < 0 := hn t ht
        rw [abs_of_neg hn'] at hb
        linarith

private lemma not_strictAntiOn_of_abs_le_and_ge {f : ℝ[X]} {sol : ℝ → ℝ} {σ c R u v : ℝ}
    (hc : 0 < c) (hR : 0 < R) (huv : u < v) (hu : σ * sol u = R) (hv : R ≤ σ * sol v)
    (hgeR : ∀ t ∈ Set.Icc u v, R ≤ |sol t|)
    (hderiv : ∀ t ∈ Set.Icc u v, HasDerivAt (fun s ↦ σ * sol s) (σ * f.eval (sol t)) t)
    (hneg : ∀ t ∈ Set.Icc u v, σ * f.eval (sol t) ≤ -(c * |sol t| ^ f.natDegree)) : False := by
  have hlt := strictAntiOn_of_deriv_neg (convex_Icc u v)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) (fun t ht ↦ by
      have hm := interior_subset ht; rw [(hderiv t hm).deriv]
      have := mul_pos hc (pow_pos (lt_of_lt_of_le hR (hgeR t hm)) f.natDegree)
      linarith [hneg t hm]) ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
  linarith

private lemma abs_sol_le_of_endpoints_le {f : ℝ[X]} {xMin xMax R c τ : ℝ}
    (hgrowth : IsPolynomialGrowthBound f xMin xMax R c) {x₀ : ℝ}
    (hτmax : ENNReal.ofReal τ < (maximalScalarSolution f x₀).1)
    {a b : ℝ} (hab : Set.Icc a b ⊆ Set.Icc 0 τ)
    (ha : |(maximalScalarSolution f x₀).2 a| ≤ R) (hb : |(maximalScalarSolution f x₀).2 b| ≤ R) :
    ∀ t ∈ Set.Icc a b, |(maximalScalarSolution f x₀).2 t| ≤ R := by
  set sol := (maximalScalarSolution f x₀).2
  have hg := (isPolynomialGrowthBound_def f xMin xMax R c).mp hgrowth
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hg.1
  have hsol_c := continuousOn_maximalSol_Icc f x₀ τ hτmax
  intro t₁ ht₁; by_contra! hgt₁
  have h0_sub := sSup_sublevel_abs_eq (hsol_c.mono fun _ ht ↦ hab ⟨ht.1, ht.2.trans ht₁.2⟩) ha ht₁.1
  set t₀ := sSup {t ∈ Set.Icc a t₁ | |sol t| ≤ R}
  have ht₀_lt : t₀ < t₁ :=
    lt_of_le_of_ne h0_sub.1.1.2 (fun h ↦ by rw [h] at h0_sub; linarith [h0_sub.1.2])
  obtain ⟨hgt_left, ht₀_eq⟩ := h0_sub.2 ht₀_lt
  have h2_sub := sSup_sublevel_abs_eq (g := fun s ↦ sol (-s)) (u := -b) (v := -t₁) (R := R)
    (hsol_c.comp continuous_neg.continuousOn fun _ hs ↦
      hab ⟨ht₁.1.trans (by linarith [hs.2]), by linarith [hs.1]⟩)
    (by simpa using hb) (neg_le_neg ht₁.2)
  set s₀ := sSup {s ∈ Set.Icc (-b) (-t₁) | |sol (-s)| ≤ R}; set t₂ := -s₀
  have hs₀_lt : s₀ < -t₁ :=
    lt_of_le_of_ne h2_sub.1.1.2 (fun h ↦ by rw [h] at h2_sub; simp at h2_sub; linarith)
  obtain ⟨hgt_rev, ht₂_eq⟩ := h2_sub.2 hs₀_lt; have ht₀₂ : t₀ < t₂ := by dsimp [t₂]; linarith
  have hgeR_sub : ∀ t ∈ Set.Icc t₀ t₂, R ≤ |sol t| := fun t ht ↦ by
    rcases le_or_gt t t₁ with hle1 | hgt1
    · exact (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ ht₀_eq.ge) (fun h ↦ (hgt_left t ⟨h, hle1⟩).le)
    · exact (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ ht₂_eq.ge) (fun h ↦ by
        simpa using (hgt_rev (-t) ⟨by dsimp [t₂] at ht; linarith [ht.2], by linarith⟩).le)
  obtain ⟨σ, habs_eq, hσ_deriv, hsign_d⟩ := abs_sol_deriv_of_ge_R hgrowth hτmax (fun _ ht ↦
    hab ⟨h0_sub.1.1.1.trans ht.1, ht.2.trans (by dsimp [t₂]; linarith [h2_sub.1.1.1])⟩) hgeR_sub
  have hR_eq : σ * sol t₀ = R ∧ σ * sol t₂ = R :=
    ⟨(habs_eq t₀ ⟨le_rfl, ht₀₂.le⟩).symm.trans ht₀_eq,
     (habs_eq t₂ ⟨ht₀₂.le, le_rfl⟩).symm.trans ht₂_eq⟩
  rcases hsign_d with hpos_d | hneg_d
  · have hlt := strictMonoOn_of_deriv_pos (convex_Icc t₀ t₂)
      (fun t ht ↦ (hσ_deriv t ht).continuousAt.continuousWithinAt) (fun t ht ↦ by
        have hm := interior_subset ht; rw [(hσ_deriv t hm).deriv]
        exact lt_of_lt_of_le (mul_pos hg.2.1 (pow_pos (lt_of_lt_of_le hR_pos (hgeR_sub t hm)) _))
          (hpos_d t hm)) ⟨le_rfl, ht₀₂.le⟩ ⟨ht₀₂.le, le_rfl⟩ ht₀₂
    linarith [hR_eq.1, hR_eq.2]
  · exact not_strictAntiOn_of_abs_le_and_ge hg.2.1 hR_pos ht₀₂ hR_eq.1 hR_eq.2.ge hgeR_sub
      hσ_deriv hneg_d

private lemma continuousOn_weight_Icc {f : ℝ[X]} {q : ℕ} {x₀ b : ℝ}
    (hb : ENNReal.ofReal b < (maximalScalarSolution f x₀).1) :
    ContinuousOn (fun t ↦ (1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
      ((integrabilityExponent f.natDegree : ℝ) / q)) (Set.Icc 0 b) := by
  have hbase : ContinuousOn (fun t ↦ 1 + |(maximalScalarSolution f x₀).2 t| ^ q) (Set.Icc 0 b) :=
    continuousOn_const.add
      ((continuous_abs.comp_continuousOn (continuousOn_maximalSol_Icc f x₀ b hb)).pow q)
  exact hbase.rpow_const fun t _ ↦ Or.inl (by positivity)

/-- **Lemma 1 (`lem:uniform_integrability`)**: along any scalar trajectory on `[0, τ]` with
`τ < tmax(x₀)` and `x₀ ∈ [xMin, xMax]`, the weighted integral
`∫ t in 0..τ, (1 + |x(t; x₀)|^q)^{ρ/q}` is uniformly bounded by `weightedMassBound q d T R c`. -/
theorem integral_one_add_abs_pow_le {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax R c τ : ℝ} (hT : 0 < T)
    (hgrowth : 3 ≤ f.natDegree → IsPolynomialGrowthBound f xMin xMax R c)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc xMin xMax) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hτmax : ENNReal.ofReal τ < (maximalScalarSolution f x₀).1) :
    ∫ t in (0 : ℝ)..τ, (1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
      ((integrabilityExponent f.natDegree : ℝ) / q) ≤ weightedMassBound q f.natDegree T R c := by
  have _ := hq; have _ := hT; set d := f.natDegree; set sol := (maximalScalarSolution f x₀).2
  have hs := (isMaximalScalarSolution_def f x₀ _ sol).mp (maximalScalarSolution_spec f x₀)
  by_cases hd2 : d ≤ 2
  · rw [weightedMassBound_def, ite_eq_left hd2]
    simpa [integrabilityExponent_def, Nat.sub_eq_zero_of_le hd2] using hτT
  · have hgrowth' : IsPolynomialGrowthBound f xMin xMax R c := hgrowth (by omega)
    have hg := (isPolynomialGrowthBound_def f xMin xMax R c).mp hgrowth'
    set ρ : ℝ := ((d - 2 : ℕ) : ℝ) / q; have hρ_nonneg : 0 ≤ ρ := by positivity
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hg.1
    rw [show (integrabilityExponent d : ℝ) / q = ρ by simp [integrabilityExponent_def, ρ],
      weightedMassBound_def, ite_eq_right hd2]
    set g : ℝ → ℝ := fun t ↦ (1 + |sol t| ^ q) ^ ρ
    have hg_cont : ContinuousOn g (Set.Icc 0 τ) := by
      simpa only [g, ρ, integrabilityExponent_def] using continuousOn_weight_Icc (q := q) hτmax
    have hx₀_le : |sol 0| ≤ R := by rw [hs.2.1]; exact abs_le.mpr (hg.2.2.1 hx₀)
    have htS_sub := sSup_sublevel_abs_eq (continuousOn_maximalSol_Icc f x₀ τ hτmax) hx₀_le hτ0
    set tStar := sSup {t ∈ Set.Icc 0 τ | |sol t| ≤ R}
    have hg_i1 : IntervalIntegrable g volume 0 tStar :=
      (hg_cont.mono (Icc_subset_Icc_right htS_sub.1.1.2)).intervalIntegrable_of_Icc
        htS_sub.1.1.1
    have hg_i2 : IntervalIntegrable g volume tStar τ :=
      (hg_cont.mono (Icc_subset_Icc_left htS_sub.1.1.1)).intervalIntegrable_of_Icc
        htS_sub.1.1.2
    have hint1 : ∫ t in (0 : ℝ)..tStar, g t ≤ T * (1 + R ^ q) ^ ρ := by
      have hle := abs_sol_le_of_endpoints_le hgrowth' hτmax (Icc_subset_Icc_right htS_sub.1.1.2)
        hx₀_le htS_sub.1.2
      have hmono := intervalIntegral.integral_mono_on (μ := volume) htS_sub.1.1.1 hg_i1
        continuousOn_const.intervalIntegrable fun t ht ↦ Real.rpow_le_rpow (by positivity)
          (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) (hle t ht) q) 1) hρ_nonneg
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_right (htS_sub.1.1.2.trans hτT) (by positivity))
    have hint2 : ∫ t in tStar..τ, g t ≤ (2 : ℝ) ^ ρ / (c * R) := by
      rcases eq_or_lt_of_le htS_sub.1.1.2 with hEq | htStar_lt
      · rw [hEq, intervalIntegral.integral_same]
        exact div_nonneg (Real.rpow_nonneg zero_le_two _) (mul_nonneg hg.2.1.le hR_pos.le)
      · obtain ⟨hgt_right, htStar_eq⟩ := htS_sub.2 htStar_lt
        have hgeR_right : ∀ t ∈ Set.Icc tStar τ, R ≤ |sol t| := fun t ht ↦
          (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ htStar_eq.ge) (fun h ↦ (hgt_right t ⟨h, ht.2⟩).le)
        obtain ⟨σ, habs_eq, hσ_deriv, hsign_d⟩ :=
          abs_sol_deriv_of_ge_R hgrowth' hτmax (Icc_subset_Icc_left htS_sub.1.1.1) hgeR_right
        set r : ℝ → ℝ := fun t ↦ σ * sol t; set r' : ℝ → ℝ := fun t ↦ σ * f.eval (sol t)
        have hrt_ge : ∀ t ∈ Set.Icc tStar τ, R ≤ r t :=
          fun t ht ↦ by dsimp [r]; rw [← habs_eq t ht]; exact hgeR_right t ht
        have hrtS : r tStar = R :=
          by dsimp [r]; rw [← habs_eq tStar ⟨le_rfl, htStar_lt.le⟩, htStar_eq]
        have hderiv_pos := hsign_d.resolve_right fun hn ↦ not_strictAntiOn_of_abs_le_and_ge hg.2.1
          hR_pos htStar_lt hrtS (hrt_ge τ ⟨htStar_lt.le, le_rfl⟩) hgeR_right hσ_deriv hn
        have hquot_int : IntervalIntegrable (fun t ↦ r' t / r t ^ 2) volume tStar τ :=
          ((continuous_const.continuousOn.mul ((continuous_eval_poly f).continuousOn.comp
            ((continuousOn_maximalSol_Icc f x₀ τ hτmax).mono (Icc_subset_Icc_left htS_sub.1.1.1))
            (mapsTo_univ _ _))).div
            (ContinuousOn.pow (fun t ht ↦ (hσ_deriv t ht).continuousAt.continuousWithinAt) 2)
            fun t ht ↦ pow_ne_zero 2
              (lt_of_lt_of_le hR_pos (hrt_ge t ht)).ne').intervalIntegrable_of_Icc htStar_lt.le
        have hftc : ∫ t in tStar..τ, r' t / r t ^ 2 = -(r τ)⁻¹ - -(r tStar)⁻¹ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -(r t)⁻¹) (fun t ht ↦ by
            rw [uIcc_of_le htStar_lt.le] at ht; exact (((hσ_deriv t ht).inv
              (lt_of_lt_of_le hR_pos (hrt_ge t ht)).ne').neg).congr_deriv (by dsimp [r']; ring))
            hquot_int
        have hmono2 := intervalIntegral.integral_mono_on (μ := volume) htStar_lt.le hg_i2
          (hquot_int.const_mul ((2 : ℝ) ^ ρ / c)) fun t ht ↦ by
            have hrt_eq : r t = |sol t| := (habs_eq t ht).symm
            have hrt_pos : 0 < r t := lt_of_lt_of_le hR_pos (hrt_ge t ht)
            have h1_le : 1 ≤ r t ^ q := one_le_pow₀ (hg.1.trans (hrt_ge t ht))
            have h2r := Real.rpow_le_rpow (by positivity)
              (by linarith : 1 + r t ^ q ≤ 2 * r t ^ q) hρ_nonneg
            have hpow_eq : (r t ^ q) ^ ρ = r t ^ (d - 2) := by
              rw [← Real.rpow_natCast (r t) q, ← Real.rpow_mul hrt_pos.le,
                mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq0.ne'), Real.rpow_natCast]
            rw [Real.mul_rpow zero_le_two (by positivity), hpow_eq] at h2r
            have hr_div : r t ^ (d - 2) ≤ (1 / c) * (r' t / r t ^ 2) := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hg.2.1, le_div_iff₀ (pow_pos hrt_pos 2)]
              have hd_split : r t ^ d = r t ^ (d - 2) * r t ^ 2 := by rw [← pow_add]; congr 1; omega
              have hcr_le : c * r t ^ d ≤ r' t := hrt_eq ▸ hderiv_pos t ht
              linarith [show r t ^ (d - 2) * c * r t ^ 2 = c * r t ^ d by rw [hd_split]; ring]
            have := mul_le_mul_of_nonneg_left hr_div (Real.rpow_nonneg zero_le_two ρ)
            have hg_le : g t ≤ (2 : ℝ) ^ ρ * r t ^ (d - 2) := by
              dsimp only [g]; rw [← hrt_eq]; exact h2r
            linarith [show (2 : ℝ) ^ ρ * ((1 / c) * (r' t / r t ^ 2)) =
              ((2 : ℝ) ^ ρ / c) * (r' t / r t ^ 2) by ring]
        rw [intervalIntegral.integral_const_mul, hftc, hrtS, neg_sub_neg] at hmono2
        have hsub_le : R⁻¹ - (r τ)⁻¹ ≤ R⁻¹ := by
          linarith [inv_nonneg.mpr (lt_of_lt_of_le hR_pos (hrt_ge τ ⟨htStar_lt.le, le_rfl⟩)).le]
        exact hmono2.trans ((mul_le_mul_of_nonneg_left hsub_le
          (div_nonneg (by positivity) hg.2.1.le)).trans_eq
          (by rw [← one_div, div_mul_div_comm, mul_one]))
    linarith [intervalIntegral.integral_add_adjacent_intervals hg_i1 hg_i2]

/-- **Lemma 1 (`lem:uniform_integrability`, degree `≤ 2`)**: when `f.natDegree ≤ 2` (including
`f = 0`), `ρ = 0` and the weighted integral over `[0, τ]` is bounded by `T` with no tail growth
hypothesis. -/
theorem integral_one_add_abs_pow_le_of_deg_le_two {f : ℝ[X]} (hd2 : f.natDegree ≤ 2) {q : ℕ}
    (hq : Even q) (hq0 : 0 < q) {T xMin xMax x₀ τ : ℝ} (hT : 0 < T)
    (hx₀ : x₀ ∈ Set.Icc xMin xMax) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hτmax : ENNReal.ofReal τ < (maximalScalarSolution f x₀).1) :
    ∫ t in (0 : ℝ)..τ, (1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
      ((integrabilityExponent f.natDegree : ℝ) / q) ≤ T := by
  simpa [weightedMassBound_eq_of_le_two hd2] using
    integral_one_add_abs_pow_le (R := 1) (c := 1) hq hq0 hT (fun h ↦ by omega)
      hx₀ hτ0 hτT hτmax

private lemma integrableOn_weight_Ioc {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax R c x₀ τ : ℝ} (hT : 0 < T)
    (hgrowth : 3 ≤ f.natDegree → IsPolynomialGrowthBound f xMin xMax R c)
    (hx₀ : x₀ ∈ Set.Icc xMin xMax) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1) :
    IntegrableOn (fun t ↦ (1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
      ((integrabilityExponent f.natDegree : ℝ) / q)) (Set.Ioc 0 τ) volume ∧
    ∫ t in (0 : ℝ)..τ, (1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
      ((integrabilityExponent f.natDegree : ℝ) / q) ≤ weightedMassBound q f.natDegree T R c := by
  set g : ℝ → ℝ := fun t ↦ (1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
    ((integrabilityExponent f.natDegree : ℝ) / q)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun _ ↦ by positivity
  rcases lt_or_eq_of_le hτmax with hlt | heq
  · exact ⟨(continuousOn_weight_Icc hlt).integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      integral_one_add_abs_pow_le hq hq0 hT hgrowth hx₀ hτ0 hτT hlt⟩
  · have hτ_pos : 0 < τ := (ENNReal.ofReal_pos).mp (heq.symm ▸
      ((isMaximalScalarSolution_def f x₀ _ _).mp (maximalScalarSolution_spec f x₀)).1)
    let b : ℕ → ℝ := fun n ↦ τ - τ / ((n : ℝ) + 2)
    have hb_mem : ∀ n : ℕ, b n ∈ Set.Ioo 0 τ := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_lt : τ / ((n : ℝ) + 2) < τ := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      exact ⟨by simp only [b]; linarith,
        by simp only [b]; linarith [div_pos hτ_pos (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hb_tendsto : Tendsto b atTop (𝓝 τ) := by
      simpa [b] using (tendsto_const_nhds (x := τ)).sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
    have hb_lt : ∀ n : ℕ, ENNReal.ofReal (b n) < (maximalScalarSolution f x₀).1 := fun n ↦ by
      rw [← heq]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hb_mem n).1.le).mpr (hb_mem n).2
    have hbn_le : ∀ n : ℕ, ∫ t in (0 : ℝ)..(b n), g t ≤ weightedMassBound q f.natDegree T R c :=
      fun n ↦ integral_one_add_abs_pow_le hq hq0 hT hgrowth hx₀ (hb_mem n).1.le
        ((hb_mem n).2.le.trans hτT) (hb_lt n)
    have hint := integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
      (fun n ↦ (continuousOn_weight_Icc (hb_lt n)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hb_tendsto (Eventually.of_forall fun n ↦ by
        rw [show (∫ t in Set.Ioc 0 (b n), ‖g t‖) = ∫ t in (0 : ℝ)..(b n), g t by
          rw [intervalIntegral.integral_of_le (hb_mem n).1.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ Real.norm_of_nonneg (hg_nonneg t)]
        exact hbn_le n)
    have h1 : Tendsto (fun n ↦ ∫ t in Set.Ioc 0 τ, (Set.Ioc 0 (b n)).indicator g t)
        atTop (𝓝 (∫ t in Set.Ioc 0 τ, g t)) := tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun n ↦ (hint.indicator measurableSet_Ioc).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun t ↦ (by
        by_cases ht : t ∈ Set.Ioc 0 (b n)
        · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (hg_nonneg t)]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact hg_nonneg t))
      hint (by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all volume fun t ht ↦ (tendsto_const_nhds (f := atTop)).congr'
          (f₂ := fun n ↦ (Set.Ioc 0 (b n)).indicator g t) ?_
        filter_upwards [hb_tendsto.eventually (lt_mem_nhds ht.2)] with n hn
        exact (Set.indicator_of_mem (s := Set.Ioc 0 (b n)) ⟨ht.1, hn.le⟩ g).symm)
    refine ⟨hint, le_of_tendsto' (x := atTop) ?_ hbn_le⟩
    rw [intervalIntegral.integral_of_le hτ0]; refine h1.congr fun n ↦ ?_
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Ioc_subset_Ioc_right (hb_mem n).2.le),
      intervalIntegral.integral_of_le (hb_mem n).1.le]

/-! ### Trajectory Measures and Feasibility (`def:compactified_measures`) -/

/-- Initial Dirac measure `η₀ = δ_{(0, z(0), w(0))}` (`def:compactified_measures`). -/
noncomputable def trajectoryInitialMeasure (q : ℕ) (x₀ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  Measure.dirac (0, compactifyPoint q x₀)

/-- Definitional formula for `trajectoryInitialMeasure`. -/
theorem trajectoryInitialMeasure_def (q : ℕ) (x₀ : ℝ) :
    trajectoryInitialMeasure q x₀ = Measure.dirac (0, compactifyPoint q x₀) := rfl

/-- Weighted occupation measure `ν` along `[0, τ]` (`def:compactified_measures`). -/
noncomputable def trajectoryOccupationMeasure (f : ℝ[X]) (q : ℕ) (x₀ τ : ℝ) :
    Measure (ℝ × ℝ × ℝ) := ((volume.restrict (Set.Ioc 0 τ)).withDensity (fun t ↦ ENNReal.ofReal
  ((1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
    ((integrabilityExponent f.natDegree : ℝ) / q)))).map
  (fun t ↦ (t, compactifiedTrajectory f q x₀ τ t))

/-- Definitional formula for `trajectoryOccupationMeasure`. -/
theorem trajectoryOccupationMeasure_def (f : ℝ[X]) (q : ℕ) (x₀ τ : ℝ) :
    trajectoryOccupationMeasure f q x₀ τ = ((volume.restrict (Set.Ioc 0 τ)).withDensity (fun t ↦
      ENNReal.ofReal ((1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
        ((integrabilityExponent f.natDegree : ℝ) / q)))).map
      (fun t ↦ (t, compactifiedTrajectory f q x₀ τ t)) := rfl

/-- Terminal peak Dirac measure `η_T = δ_{(τ, z(τ), w(τ))}` (`def:compactified_measures`). -/
noncomputable def trajectoryTerminalMeasure (f : ℝ[X]) (q : ℕ) (x₀ τ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  Measure.dirac (τ, compactifiedTrajectory f q x₀ τ τ)

/-- Definitional formula for `trajectoryTerminalMeasure`. -/
theorem trajectoryTerminalMeasure_def (f : ℝ[X]) (q : ℕ) (x₀ τ : ℝ) :
    trajectoryTerminalMeasure f q x₀ τ = Measure.dirac (τ, compactifiedTrajectory f q x₀ τ τ) := rfl

private lemma hasDerivAt_comp_trajectory {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x₀ τ : ℝ} (hτ0 : 0 ≤ τ) (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : t ∈ Set.Ioo 0 τ) :
    HasDerivAt (fun s ↦ φ (s, compactifiedTrajectory f q x₀ τ s))
      ((1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^
        ((integrabilityExponent f.natDegree : ℝ) / q) *
        liouvilleDifferential f q φ (t, compactifiedTrajectory f q x₀ τ t)) t := by
  set sol := (maximalScalarSolution f x₀).2; set γ := compactifiedTrajectory f q x₀ τ
  have hs := (isMaximalScalarSolution_def f x₀ _ sol).mp (maximalScalarSolution_spec f x₀)
  have hsp := compactifiedTrajectory_spec hq hq0 hτ0 hτmax
  have hode := compactified_ode_deriv hq hq0 (hs.2.2.1 t ht.1.le
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr ht.2) hτmax))
  have hev : γ =ᶠ[𝓝 t] fun s ↦ compactifyPoint q (sol s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs_ioo using hsp.2.1 s ⟨hs_ioo.1.le, hs_ioo.2⟩
  have hγt : γ t = compactifyPoint q (sol t) := hsp.2.1 t ⟨ht.1.le, ht.2⟩
  set z := (γ t).1; set w := (γ t).2
  set H := MvPolynomial.eval ![z, w] (homogenizedPoly f f.natDegree)
  set Fz := w ^ ((q + 1 : ℤ) - f.natDegree) * H
  set Fw := -(z ^ (q - 1)) * w ^ ((2 : ℤ) - f.natDegree) * H
  have hdz := hode.1.congr_of_eventuallyEq (hev.mono fun _ h ↦ congrArg Prod.fst h)
  have hdw := hode.2.congr_of_eventuallyEq (hev.mono fun _ h ↦ congrArg Prod.snd h)
  rw [← hγt] at hdz hdw
  have hw_pos : 0 < w := by dsimp [w]; rw [hγt]; exact compactifyPoint_snd_pos hq (sol t)
  have hg_w : (1 + |sol t| ^ q) ^ ((integrabilityExponent f.natDegree : ℝ) / q) =
      w ^ (-(integrabilityExponent f.natDegree : ℤ)) := by
    have hw_rpow : w = (1 + sol t ^ q) ^ (-((1 : ℝ) / q)) := by
      dsimp [w]; simp only [hγt, compactifyPoint_def, one_div,
        Real.rpow_neg (one_add_even_pow_pos hq (sol t)).le]
    rw [hq.pow_abs, hw_rpow, zpow_neg, zpow_natCast,
      ← Real.rpow_natCast ((1 + sol t ^ q) ^ (-((1 : ℝ) / q))),
      ← Real.rpow_mul (one_add_even_pow_pos hq (sol t)).le,
      ← Real.rpow_neg (one_add_even_pow_pos hq (sol t)).le]; congr 1; ring
  have hw_mul : ∀ k : ℤ, w ^ (-(integrabilityExponent f.natDegree : ℤ)) *
      w ^ (k + integrabilityExponent f.natDegree - f.natDegree) = w ^ (k - f.natDegree) :=
    fun k ↦ by
      rw [← zpow_add₀ hw_pos.ne']; congr 1; simp [integrabilityExponent_def]; omega
  rw [show (1 + |sol t| ^ q) ^ ((integrabilityExponent f.natDegree : ℝ) / q) *
      liouvilleDifferential f q φ (t, γ t) = fderiv ℝ φ (t, γ t) (1, (Fz, Fw)) by
    rw [hg_w, show ((1 : ℝ), (Fz, Fw)) = (1, 0, 0) + Fz • (0, 1, 0) + Fw • (0, 0, 1) from
      Prod.ext (by simp) (Prod.ext (by simp) (by simp)),
      map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm Fz, mul_comm Fw]
    change _ * (fderiv ℝ φ (t, γ t) (1, 0, 0) * w ^ integrabilityExponent f.natDegree +
      fderiv ℝ φ (t, γ t) (0, 1, 0) * MvPolynomial.eval ![z, w]
        (MvPolynomial.X 1 ^ (q + 1 + integrabilityExponent f.natDegree - f.natDegree) *
          homogenizedPoly f f.natDegree) +
      fderiv ℝ φ (t, γ t) (0, 0, 1) * MvPolynomial.eval ![z, w] (0 - MvPolynomial.X 0 ^ (q - 1) *
          MvPolynomial.X 1 ^ (2 + integrabilityExponent f.natDegree - f.natDegree) *
          homogenizedPoly f f.natDegree)) = _
    simp only [map_sub, map_zero, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPolynomial.eval_pow, Fz, Fw, H]
    have h1 : w ^ (-(integrabilityExponent f.natDegree : ℤ)) *
        w ^ (integrabilityExponent f.natDegree : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hw_pos.ne', neg_add_cancel, zpow_zero]
    have h2 : w ^ (-(integrabilityExponent f.natDegree : ℤ)) *
        w ^ (q + 1 + integrabilityExponent f.natDegree - f.natDegree) =
        w ^ ((q + 1 : ℤ) - f.natDegree) := by
      have hm := hw_mul ((q + 1 : ℕ) : ℤ)
      have hcast : (((q + 1 + integrabilityExponent f.natDegree - f.natDegree : ℕ) : ℤ)) =
          ((q + 1 : ℕ) : ℤ) + integrabilityExponent f.natDegree - f.natDegree := by
        simp only [integrabilityExponent_def]; omega
      rw [← zpow_natCast, hcast, hm]; norm_cast
    have h3 : w ^ (-(integrabilityExponent f.natDegree : ℤ)) *
        w ^ (2 + integrabilityExponent f.natDegree - f.natDegree) =
        w ^ ((2 : ℤ) - f.natDegree) := by
      have hm := hw_mul 2
      have hcast : (((2 + integrabilityExponent f.natDegree - f.natDegree : ℕ) : ℤ)) =
          2 + integrabilityExponent f.natDegree - f.natDegree := by
        simp only [integrabilityExponent_def]; omega
      rw [← zpow_natCast, hcast, hm]
    linear_combination fderiv ℝ φ (t, γ t) (1, 0, 0) * h1 +
      fderiv ℝ φ (t, γ t) (0, 1, 0) * H * h2 -
      fderiv ℝ φ (t, γ t) (0, 0, 1) * z ^ (q - 1) * H * h3]
  exact (hφ.differentiable one_ne_zero (t, γ t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id t) (by
      simpa only [Prod.mk.eta, Fz, Fw, H, z, w] using HasDerivAt.prodMk hdz hdw))

/-- Every admissible trajectory with `x₀ ∈ [xMin, xMax]`, `0 ≤ τ ≤ T`, and `τ ≤ tmax(x₀)` yields
a feasible triple `(η₀, ν, η_T)` for the weighted continuity equation (`def:compactified_measures`),
with terminal objective `∫ Y, Y.2.1 ^ q ∂η_T = (γ τ).1 ^ q`. -/
theorem trajectoryMeasures_feasible {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax R c x₀ τ : ℝ} (hT : 0 < T)
    (hgrowth : 3 ≤ f.natDegree → IsPolynomialGrowthBound f xMin xMax R c)
    (hx₀ : x₀ ∈ Set.Icc xMin xMax) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1) :
    IsWeightedContinuitySolution f q T xMin xMax (weightedMassBound q f.natDegree T R c)
      (trajectoryInitialMeasure q x₀)
      (trajectoryOccupationMeasure f q x₀ τ)
      (trajectoryTerminalMeasure f q x₀ τ) ∧ ∫ Y, Y.2.1 ^ q ∂(trajectoryTerminalMeasure f q x₀ τ) =
      (compactifiedTrajectory f q x₀ τ τ).1 ^ q := by
  set γ := compactifiedTrajectory f q x₀ τ; set Φ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t, γ t)
  set g : ℝ → ℝ := fun t ↦
    (1 + |(maximalScalarSolution f x₀).2 t| ^ q) ^ ((integrabilityExponent f.natDegree : ℝ) / q)
  have hsp := compactifiedTrajectory_spec hq hq0 hτ0 hτmax
  obtain ⟨hint_g, hbound_g⟩ := integrableOn_weight_Ioc hq hq0 hT hgrowth hx₀ hτ0 hτT hτmax
  have hΦ_meas : Measurable Φ :=
    measurable_id.prodMk (compactifiedTrajectory_measurable hq hq0 hτ0 hτmax)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun _ ↦ by positivity
  have hdens_aem : AEMeasurable (fun t ↦ ENNReal.ofReal (g t)) (volume.restrict (Set.Ioc 0 τ)) :=
    hint_g.aemeasurable.ennreal_ofReal
  have hν_univ : trajectoryOccupationMeasure f q x₀ τ univ =
      ENNReal.ofReal (∫ t in (0 : ℝ)..τ, g t) := by
    rw [trajectoryOccupationMeasure_def, Measure.map_apply hΦ_meas MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg_nonneg),
      intervalIntegral.integral_of_le hτ0]
  have hst_compl_meas : MeasurableSet (compactSpaceTime q T)ᶜ := by
    rw [show compactSpaceTime q T = Set.Icc 0 T ×ˢ compactStateSpace q from
      Set.ext fun Y ↦ by simp [mem_compactSpaceTime_iff] ]
    exact ((isClosed_Icc (a := (0 : ℝ)) (b := T)).prod
      (compactStateSpace_isCompact hq hq0).isClosed).isOpen_compl.measurableSet
  refine ⟨?_, by rw [trajectoryTerminalMeasure_def, integral_dirac]⟩
  rw [isWeightedContinuitySolution_def]
  refine ⟨Measure.dirac.isProbabilityMeasure, ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩,
    (inferInstance : IsFiniteMeasure (Measure.dirac _)), ?_, ?_, ?_, ?_, fun φ hφ ↦ ?_⟩
  · rw [trajectoryInitialMeasure_def, Measure.dirac_apply, Set.indicator_of_notMem]
    rw [notMem_compl_iff, mem_compactInitialSpaceTime_iff,
      ← compactifyPoint_image_Icc_eq_compactInitialSet hq hq0]
    exact ⟨rfl, mem_image_of_mem _ hx₀⟩
  · rw [trajectoryOccupationMeasure_def, Measure.map_apply hΦ_meas hst_compl_meas,
      withDensity_apply _ (hΦ_meas hst_compl_meas),
      setLIntegral_eq_zero_iff' (hΦ_meas hst_compl_meas) hdens_aem.restrict,
      ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun t ht hnot ↦ False.elim (hnot ?_)
    rw [mem_compactSpaceTime_iff]; exact ⟨⟨ht.1.le, ht.2.trans hτT⟩, hsp.2.2.1 t ⟨ht.1.le, ht.2⟩⟩
  · rw [trajectoryTerminalMeasure_def, Measure.dirac_apply, Set.indicator_of_notMem]
    rw [notMem_compl_iff, mem_compactSpaceTime_iff]
    exact ⟨⟨hτ0, hτT⟩, hsp.2.2.1 τ ⟨hτ0, le_rfl⟩⟩
  · rw [Measure.real, hν_univ,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hτ0 fun t _ ↦ hg_nonneg t)]
    exact hbound_g
  · set ψ : ℝ × ℝ × ℝ → ℝ := liouvilleDifferential f q φ
    have hψ_cont : Continuous ψ := by
      have hfderiv := hφ.continuous_fderiv one_ne_zero
      have hp : Continuous (fun Y : ℝ × ℝ × ℝ ↦ (![Y.2.1, Y.2.2] : Fin 2 → ℝ)) :=
        continuous_pi fun i ↦ Fin.cases continuous_snd.fst
          (fun j ↦ Fin.cases continuous_snd.snd (fun k ↦ Fin.elim0 k) j) i
      have hmvp : ∀ P : MvPolynomial (Fin 2) ℝ, Continuous (fun p ↦ MvPolynomial.eval p P) :=
        fun P ↦ by simp_rw [MvPolynomial.eval_eq]; fun_prop
      exact (((hfderiv.clm_apply continuous_const).mul (continuous_snd.snd.pow _)).add
        ((hfderiv.clm_apply continuous_const).mul ((hmvp _).comp hp))).add
        ((hfderiv.clm_apply continuous_const).mul ((hmvp _).comp hp))
    have hψ_comp_cont : ContinuousOn (fun t ↦ ψ (Φ t)) (Set.Icc 0 τ) :=
      hψ_cont.continuousOn.comp (continuousOn_id.prodMk hsp.1) (mapsTo_univ _ _)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_comp_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ0
      (hφ.continuous.continuousOn.comp (continuousOn_id.prodMk hsp.1) (mapsTo_univ _ _))
      (fun t ht ↦ hasDerivAt_comp_trajectory hq hq0 hτ0 hτmax hφ ht)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0).mpr ((hint_g.bdd_mul
        ((hψ_comp_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
          hM t ⟨ht.1.le, ht.2⟩))).congr (ae_of_all _ fun t ↦ mul_comm _ _)))
    change ∫ t in (0 : ℝ)..τ, g t * ψ (Φ t) = φ (τ, γ τ) - φ (0, γ 0) at hftc
    rw [trajectoryOccupationMeasure_def,
      integral_map hΦ_meas.aemeasurable hψ_cont.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hdens_aem
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by
        rw [ENNReal.toReal_ofReal (hg_nonneg t), smul_eq_mul]),
      ← intervalIntegral.integral_of_le hτ0, hftc,
      trajectoryTerminalMeasure_def, trajectoryInitialMeasure_def,
      integral_dirac, integral_dirac, ← compactifiedTrajectory_zero hq hq0 hτ0 hτmax]

/-- Degree `≤ 2` trajectory measure feasibility with weighted mass bound `C = T` and no tail
growth hypothesis. -/
theorem trajectoryMeasures_feasible_of_deg_le_two {f : ℝ[X]} (hd2 : f.natDegree ≤ 2) {q : ℕ}
    (hq : Even q) (hq0 : 0 < q) {T xMin xMax x₀ τ : ℝ} (hT : 0 < T)
    (hx₀ : x₀ ∈ Set.Icc xMin xMax) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hτmax : ENNReal.ofReal τ ≤ (maximalScalarSolution f x₀).1) :
    IsWeightedContinuitySolution f q T xMin xMax T
      (trajectoryInitialMeasure q x₀)
      (trajectoryOccupationMeasure f q x₀ τ)
      (trajectoryTerminalMeasure f q x₀ τ) ∧ ∫ Y, Y.2.1 ^ q ∂(trajectoryTerminalMeasure f q x₀ τ) =
      (compactifiedTrajectory f q x₀ τ τ).1 ^ q := by
  simpa [weightedMassBound_eq_of_le_two hd2] using
    trajectoryMeasures_feasible (R := 1) (c := 1) hq hq0 hT (fun h ↦ by omega)
      hx₀ hτ0 hτT hτmax

/-- When `ENNReal.ofReal τ < tmax(x₀)`, the terminal measure integrates `z ^ q` to
`boundedCost q (x(τ; x₀))`. -/
theorem integral_terminal_pow_eq_boundedCost_of_lt {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x₀ τ : ℝ} (hτ0 : 0 ≤ τ) (hτmax : ENNReal.ofReal τ < (maximalScalarSolution f x₀).1) :
    ∫ Y, Y.2.1 ^ q ∂(trajectoryTerminalMeasure f q x₀ τ) =
      boundedCost q ((maximalScalarSolution f x₀).2 τ) := by
  rw [trajectoryTerminalMeasure_def, integral_dirac,
    (compactifiedTrajectory_spec hq hq0 hτ0 hτmax.le).2.2.2.1 hτmax,
    compactifyPoint_fst_pow hq hq0]

/-- When `ENNReal.ofReal τ = tmax(x₀)`, the terminal measure integrates `z ^ q` to `1`. -/
theorem integral_terminal_pow_eq_one_of_eq {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {x₀ τ : ℝ} (hτ0 : 0 ≤ τ) (hτmax : ENNReal.ofReal τ = (maximalScalarSolution f x₀).1) :
    ∫ Y, Y.2.1 ^ q ∂(trajectoryTerminalMeasure f q x₀ τ) = 1 := by
  rw [trajectoryTerminalMeasure_def, integral_dirac]
  exact ((compactifiedTrajectory_spec hq hq0 hτ0 hτmax.le).2.2.2.2.1 hτmax).2

end Papers.arxiv_2610_26132
