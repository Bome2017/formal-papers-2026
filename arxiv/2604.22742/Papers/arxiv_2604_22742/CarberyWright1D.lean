module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.LogConcave
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Carbery–Wright Inequality and 2D Grünbaum Lemma

This module supplies the three elementary analytic ingredients used in our localization proof of
the Gaussian Carbery–Wright anti-concentration inequality
(`Papers.arxiv_2604_22742.CarberyWright`):

1. **Lagrange–Remez polynomial inequality** (`lagrange_bound_of_spaced`, `remez_1d`): if a real
   polynomial of degree `≤ k` satisfies `|p(x)| ≤ M` on a measurable subset `A ⊆ [a, b]` of
   Lebesgue measure `μ > 0`, then `|p(x)| ≤ (k + 1) * ((2k + 1)(b - a) / μ)^k * M` on `[a, b]`.
2. **One-dimensional log-concave Carbery–Wright inequality** (`carbery_wright_1d_logConcave`):
   for every bounded measurable log-concave probability density `f : ℝ → ℝ≥0∞` (`∫⁻ f = 1`),
   polynomial `p : Polynomial ℝ` of degree `≤ k` (`1 ≤ k`), and `α > 0`,
   `(∫⁻ x in {x | |p.eval x| ≤ α}, f x).toReal ^ k * (∫⁻ x, ENNReal.ofReal |p.eval x| * f x).toReal`
   is bounded by `cw1dConst k * α` with zero `log(1 / μ)` loss.
3. **Elementary 2D Grünbaum slice inequality** (`concave_half_integral_ge`): if `ℓ : ℝ → ℝ` is
   nonnegative, integrable, and concave on `[a, b]` (`a < 0 < b`) with `ℓ 0 > 0` and zero first
   moment `∫ x in a..b, x * ℓ x = 0`, then both half-integrals `∫ x in a..0, ℓ x` and
   `∫ x in 0..b, ℓ x` are at least `(1 / 13) * ∫ x in a..b, ℓ x`.
-/

public section

open scoped BigOperators ENNReal Topology
open Finset MeasureTheory Polynomial Set Filter

namespace Papers.arxiv_2604_22742

/-! ### Stage 1: Lagrange interpolation bound and 1D Remez inequality -/

/-- Lagrange interpolation estimate for spaced nodes: if `p` has `natDegree ≤ k`, the `k + 1`
nodes `x : Fin (k + 1) → ℝ` are `h`-separated, `|p(x_j)| ≤ M`, and `|t - x_j| ≤ R`, then
`|p(t)| ≤ (k + 1) * (R / h)^k * M`. -/
theorem lagrange_bound_of_spaced {k : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ k)
    {x : Fin (k + 1) → ℝ} {h R M t : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hsep : ∀ i j : Fin (k + 1), i ≠ j → h ≤ |x i - x j|)
    (hval : ∀ j : Fin (k + 1), |p.eval (x j)| ≤ M)
    (hdist : ∀ j : Fin (k + 1), |t - x j| ≤ R) :
    |p.eval t| ≤ ((k + 1 : ℕ) : ℝ) * (R / h) ^ k * M := by
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin (k + 1))) := by
    intro i _ j _ heq
    by_contra hne
    have h1 := hsep i j hne
    rw [heq, sub_self, abs_zero] at h1
    linarith
  have hdeg : p.degree < #(Finset.univ : Finset (Fin (k + 1))) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hp))
  have hinterp := Lagrange.eq_interpolate hinj hdeg
  conv_lhs => rw [hinterp]
  rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  calc |∑ i : Fin (k + 1), (C (p.eval (x i)) * Lagrange.basis Finset.univ x i).eval t|
      ≤ ∑ i : Fin (k + 1), |(C (p.eval (x i)) * Lagrange.basis Finset.univ x i).eval t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (k + 1), (R / h) ^ k * M := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, Lagrange.eval_basis,
          Finset.abs_prod]
        have hbasis : ∏ j ∈ Finset.univ.erase i, |(t - x j) / (x i - x j)| ≤ (R / h) ^ k := by
          have hcard : (Finset.univ.erase i).card = k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          calc ∏ j ∈ Finset.univ.erase i, |(t - x j) / (x i - x j)|
              ≤ ∏ _j ∈ Finset.univ.erase i, (R / h) := by
                gcongr with j hj
                rw [abs_div]
                have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
                exact div_le_div₀ hR (hdist j) hh (hsep i j hne)
            _ = (R / h) ^ k := by rw [Finset.prod_const, hcard]
        calc |p.eval (x i)| * ∏ j ∈ Finset.univ.erase i, |(t - x j) / (x i - x j)|
            ≤ M * (R / h) ^ k :=
              mul_le_mul (hval i) hbasis (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
          _ = (R / h) ^ k * M := mul_comm _ _
    _ = ((k + 1 : ℕ) : ℝ) * (R / h) ^ k * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **1D Remez inequality on `[a, b]`**: if `p` has `natDegree ≤ k`, `A ⊆ [a, b]` is measurable
with `μ = volume.real A > 0`, and `|p| ≤ M` on `A`, then
`|p(t)| ≤ (k + 1) * ((2k + 1) * (b - a) / μ)^k * M` for all `t ∈ [a, b]`. -/
theorem remez_1d {k : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ k)
    {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {A : Set ℝ} (hAm : MeasurableSet A) (hAsub : A ⊆ Icc a b)
    (hμ : 0 < volume.real A) (hpA : ∀ x ∈ A, |p.eval x| ≤ M) :
    ∀ t ∈ Icc a b,
      |p.eval t| ≤
        ((k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * (b - a) / volume.real A) ^ k * M := by
  let F : ℝ → ℝ := fun t => volume.real (A ∩ Icc a t)
  have hfin (s : Set ℝ) (hs : s ⊆ Icc a b) : volume s ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hs)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hF_sub (t₁ t₂ : ℝ) (ha1 : a ≤ t₁) (h12 : t₁ ≤ t₂) :
      F t₂ - F t₁ = volume.real (A ∩ Ioc t₁ t₂) := by
    have hunion : A ∩ Icc a t₂ = (A ∩ Icc a t₁) ∪ (A ∩ Ioc t₁ t₂) := by
      ext x; simp only [mem_inter_iff, mem_union, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨hxA, hax, hxt2⟩
        by_cases hxt1 : x ≤ t₁
        · exact Or.inl ⟨hxA, hax, hxt1⟩
        · exact Or.inr ⟨hxA, lt_of_not_ge hxt1, hxt2⟩
      · rintro (⟨hxA, hax, hxt1⟩ | ⟨hxA, ht1x, hxt2⟩)
        · exact ⟨hxA, hax, hxt1.trans h12⟩
        · exact ⟨hxA, ha1.trans ht1x.le, hxt2⟩
    have hdisj : Disjoint (A ∩ Icc a t₁) (A ∩ Ioc t₁ t₂) :=
      Set.disjoint_left.2 fun x hx1 hx2 => not_lt_of_ge hx1.2.2 hx2.2.1
    have hadd : volume.real (A ∩ Icc a t₂) =
        volume.real (A ∩ Icc a t₁) + volume.real (A ∩ Ioc t₁ t₂) := by
      rw [hunion, measureReal_union hdisj (hAm.inter measurableSet_Ioc)
        (hfin _ (inter_subset_left.trans hAsub)) (hfin _ (inter_subset_left.trans hAsub))]
    dsimp only [F]; linarith
  have hF_lip (t₁ t₂ : ℝ) (ha1 : a ≤ t₁) (h12 : t₁ ≤ t₂) :
      0 ≤ F t₂ - F t₁ ∧ F t₂ - F t₁ ≤ t₂ - t₁ := by
    rw [hF_sub t₁ t₂ ha1 h12]
    refine ⟨measureReal_nonneg, ?_⟩
    calc volume.real (A ∩ Ioc t₁ t₂)
        ≤ volume.real (Ioc t₁ t₂) :=
          measureReal_mono inter_subset_right
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      _ = t₂ - t₁ := by
          rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 h12)]
  have hF_cont : ContinuousOn F (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · have h := hF_lip x y hx.1 hle
      rw [abs_of_nonneg h.1]; linarith [abs_of_nonneg (sub_nonneg.2 hle)]
    · have h := hF_lip y x hy.1 hle
      rw [abs_sub_comm, abs_of_nonneg h.1]
      have : |y - x| = x - y := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      linarith
  have hFa : F a = 0 := by
    dsimp only [F]
    have hsub : A ∩ Icc a a ⊆ {a} := fun x hx => by
      simp only [mem_inter_iff, Set.mem_Icc, mem_singleton_iff] at hx ⊢; linarith
    have h0 : volume (A ∩ Icc a a) = 0 := measure_mono_null hsub (by simp)
    rw [Measure.real, h0, ENNReal.toReal_zero]
  have hFb : F b = volume.real A := by
    dsimp only [F]; rw [inter_eq_left.2 hAsub]
  let h : ℝ := volume.real A / ((2 * k + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos hμ (by positivity)
  have hexists (j : Fin (k + 1)) :
      ∃ xj ∈ A, ((2 * j.1 : ℕ) : ℝ) * h ≤ F xj ∧ F xj ≤ ((2 * j.1 + 1 : ℕ) : ℝ) * h := by
    have h0 : (0 : ℝ) ≤ ((2 * j.1 : ℕ) : ℝ) * h := by positivity
    have h1 : ((2 * j.1 + 1 : ℕ) : ℝ) * h ≤ volume.real A := by
      have hj : 2 * j.1 + 1 ≤ 2 * k + 1 := by omega
      have hjR : ((2 * j.1 + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      calc ((2 * j.1 + 1 : ℕ) : ℝ) * h
          ≤ ((2 * k + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hjR hh.le
        _ = volume.real A := mul_div_cancel₀ _ (by positivity)
    have hlt : ((2 * j.1 : ℕ) : ℝ) * h < ((2 * j.1 + 1 : ℕ) : ℝ) * h := by
      have : ((2 * j.1 : ℕ) : ℝ) < ((2 * j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      exact mul_lt_mul_of_pos_right this hh
    have hmem_u : ((2 * j.1 : ℕ) : ℝ) * h ∈ Icc (F a) (F b) := by
      rw [hFa, hFb]; exact ⟨h0, hlt.le.trans h1⟩
    have hmem_v : ((2 * j.1 + 1 : ℕ) : ℝ) * h ∈ Icc (F a) (F b) := by
      rw [hFa, hFb]; exact ⟨h0.trans hlt.le, h1⟩
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc hab hF_cont hmem_u
    obtain ⟨v, hv, hFv⟩ := intermediate_value_Icc hab hF_cont hmem_v
    have huv : u < v := by
      by_contra hge
      have hvu : v ≤ u := le_of_not_gt hge
      have hmono := (hF_lip v u hv.1 hvu).1
      linarith
    have hmeas_pos : 0 < volume.real (A ∩ Ioc u v) := by
      rw [← hF_sub u v hu.1 huv.le, hFu, hFv]
      have : ((2 * j.1 + 1 : ℕ) : ℝ) - ((2 * j.1 : ℕ) : ℝ) = 1 := by push_cast; ring
      nlinarith
    have hne : (A ∩ Ioc u v).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hmeas_pos
    obtain ⟨xj, hxjA, hxj_u, hxj_v⟩ := hne
    refine ⟨xj, hxjA, ?_, ?_⟩
    · have := (hF_lip u xj hu.1 hxj_u.le).1; linarith
    · have := (hF_lip xj v (hu.1.trans hxj_u.le) hxj_v).1; linarith
  choose x hxA hxlo hxhi using hexists
  have hsep (i j : Fin (k + 1)) (hij : i ≠ j) : h ≤ |x i - x j| := by
    have hlt_case : ∀ r s : Fin (k + 1), r.1 < s.1 → h ≤ x s - x r := by
      intro r s hrs
      have hgap : ((2 * r.1 + 1 : ℕ) : ℝ) + 1 ≤ ((2 * s.1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * r.1 + 2 ≤ 2 * s.1 by omega)
      have hFdiff : h ≤ F (x s) - F (x r) := by
        have h1 := hxhi r
        have h2 := hxlo s
        nlinarith
      have hxrs : x r < x s := by
        by_contra hge
        have hsr : x s ≤ x r := le_of_not_gt hge
        have := (hF_lip (x s) (x r) (hAsub (hxA s)).1 hsr).1
        linarith
      exact hFdiff.trans (hF_lip (x r) (x s) (hAsub (hxA r)).1 hxrs.le).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hlt_case i j hlt])]
      exact hlt_case i j hlt
    · rw [abs_of_nonneg (by linarith [hlt_case j i hgt])]
      exact hlt_case j i hgt
  intro t ht
  have hdist (j : Fin (k + 1)) : |t - x j| ≤ b - a := by
    have hxj := hAsub (hxA j)
    rw [abs_le]
    exact ⟨by linarith [ht.1, hxj.2], by linarith [ht.2, hxj.1]⟩
  have hbound := lagrange_bound_of_spaced hp hh (sub_nonneg.2 hab) hM hsep
    (fun j => hpA (x j) (hxA j)) hdist
  have hratio : (b - a) / h = ((2 * k + 1 : ℕ) : ℝ) * (b - a) / volume.real A := by
    dsimp only [h]; field_simp [hμ.ne']
  rwa [hratio] at hbound

/-! ### Stage 2: 1D Log-Concave Carbery–Wright Inequality -/

/-- Elementary geometric domination: `2 m + 1 ≤ 3 * (3 / 2)^m` for all `m : ℕ`. -/
private theorem two_mul_add_one_le_three_mul_three_halves_pow (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · have hpow : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (m + 1) := by
        calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (3 / 2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ]
      push_cast at ih ⊢
      nlinarith

/-- Elementary ENNReal tail sum bound:
`∑' m : ℕ, ENNReal.ofReal ((m + 2)^k * (1 / 3)^(m + 1)) ≤ ENNReal.ofReal (6 * 2^k * k!)`. -/
private theorem tsum_ennreal_pow_mul_one_third_le (k : ℕ) :
    ∑' m : ℕ, ENNReal.ofReal (((m + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (m + 1)) ≤
      ENNReal.ofReal (6 * (2 : ℝ) ^ k * (k.factorial : ℝ)) := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hterm (m : ℕ) :
      ((m + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (m + 1) ≤
        2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * (2 / 3 : ℝ) ^ m := by
    let u : ℕ := m + 2
    have hu0 : (0 : ℝ) ≤ (u : ℝ) / 2 := by positivity
    have hpow := Real.pow_div_factorial_le_exp _ hu0 k
    have hexp_u : Real.exp ((u : ℝ) / 2) ≤ (2 : ℝ) ^ u := by
      have h1 : Real.exp ((u : ℝ) / 2) = Real.exp (1 / 2) ^ u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h1]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half u
    have huk : (u : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (2 : ℝ) ^ u := by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).1
        (hpow.trans hexp_u)
      rw [div_pow] at hmul
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).1 hmul
      nlinarith
    have h2u : (2 : ℝ) ^ u * (1 / 3 : ℝ) ^ (m + 1) ≤ 2 * (2 / 3 : ℝ) ^ m := by
      have h1 : (2 : ℝ) ^ u * (1 / 3 : ℝ) ^ (m + 1) = (4 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := by
        dsimp only [u]
        rw [pow_succ, pow_succ, pow_succ, div_pow, div_pow]
        ring
      rw [h1]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) m]
    calc (u : ℝ) ^ k * (1 / 3 : ℝ) ^ (m + 1)
        ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 : ℝ) ^ u) * (1 / 3 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right huk (by positivity)
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 : ℝ) ^ u * (1 / 3 : ℝ) ^ (m + 1)) := by ring
      _ ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * (2 / 3 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left h2u (by positivity)
      _ = 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * (2 / 3 : ℝ) ^ m := by ring
  calc ∑' m : ℕ, ENNReal.ofReal (((m + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (m + 1))
      ≤ ∑' m : ℕ, ENNReal.ofReal (2 * (2 : ℝ) ^ k * (k.factorial : ℝ) * (2 / 3 : ℝ) ^ m) :=
        tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hterm m)
    _ = ∑' m : ℕ, ENNReal.ofReal (2 * (2 : ℝ) ^ k * (k.factorial : ℝ)) *
          ENNReal.ofReal (2 / 3 : ℝ) ^ m := by
        refine tsum_congr fun m => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ k * (k.factorial : ℝ)) *
          ∑' m : ℕ, ENNReal.ofReal (2 / 3 : ℝ) ^ m := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ k * (k.factorial : ℝ)) *
          (1 - ENNReal.ofReal (2 / 3 : ℝ))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (6 * (2 : ℝ) ^ k * (k.factorial : ℝ)) := by
        have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (2 / 3 : ℝ) = ENNReal.ofReal (1 / 3 : ℝ) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
        rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Explicit constant for the 1D log-concave Carbery–Wright inequality (`k ≥ 1`). -/
noncomputable def cw1dConst (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * (48 * ((2 * k + 1 : ℕ) : ℝ)) ^ k *
    (1 + 48 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * (2 : ℝ) ^ k * (k.factorial : ℝ))

theorem cw1dConst_pos (k : ℕ) : 0 < cw1dConst k := by
  unfold cw1dConst
  positivity

/-- Log-concave tail decay outside the level set `I₀ = {x | M / 4 ≤ f x}`:
if `f : ℝ → ℝ≥0∞` is log-concave with `f x₀ ≥ 3 M / 4`, `x₀ ∈ [a, b]`, `L = b - a > 0`, and
`f y < M / 4` for all `y > b`, then `(f x).toReal ≤ (M / 4) * (1 / 3)^((x - b) / L)` for `x > b`. -/
private theorem logConcave_tail_right {f : ℝ → ℝ≥0∞} (hlc : TauCeti.LogConcave f)
    {M a b x₀ : ℝ} (hM : 0 < M) (hx0_lo : a ≤ x₀) (hx0_hi : x₀ ≤ b) (hL : 0 < b - a)
    (hfx0 : ENNReal.ofReal (3 * M / 4) ≤ f x₀)
    (hgt : ∀ y, b < y → f y < ENNReal.ofReal (M / 4))
    {x : ℝ} (hx : b < x) :
    (f x).toReal ≤ (M / 4) * (1 / 3 : ℝ) ^ ((x - b) / (b - a)) := by
  set L : ℝ := b - a
  by_cases hfx0' : (f x).toReal = 0
  · rw [hfx0']; positivity
  have hfx_pos : 0 < (f x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hfx0')
  have hfx_ne_top : f x ≠ ⊤ := ne_of_lt (lt_trans (hgt x hx) ENNReal.ofReal_lt_top)
  have hbound_eps (ε : ℝ) (hε0 : 0 < ε) (hεx : ε < x - b) :
      (f x).toReal ≤ (M / 4) * (1 / 3 : ℝ) ^ ((x - b - ε) / (L + ε)) := by
    let θ : ℝ := (b + ε - x₀) / (x - x₀)
    have hnum : 0 < b + ε - x₀ := by linarith
    have hden : 0 < x - x₀ := by linarith
    have hθ0 : 0 < θ := div_pos hnum hden
    have hθ1 : θ < 1 := (div_lt_one hden).2 (by linarith)
    have hcomb : (1 - θ) • x₀ + θ • x = b + ε := by
      simp only [smul_eq_mul, θ]
      field_simp [hden.ne']
      ring
    have hpl := hlc.rpow_mul_rpow_le (x := x₀) (y := x) (sub_nonneg.2 hθ1.le) hθ0.le (by ring)
    rw [hcomb] at hpl
    have hstep1 : ENNReal.ofReal (3 * M / 4) ^ (1 - θ) * f x ^ θ ≤ ENNReal.ofReal (M / 4) := by
      have h1 : ENNReal.ofReal (3 * M / 4) ^ (1 - θ) * f x ^ θ ≤ f x₀ ^ (1 - θ) * f x ^ θ := by
        gcongr
      exact h1.trans (hpl.trans (hgt (b + ε) (by linarith)).le)
    have hstep2 : (3 * M / 4) ^ (1 - θ) * (f x).toReal ^ θ ≤ M / 4 := by
      have hlhs : (ENNReal.ofReal (3 * M / 4) ^ (1 - θ) * f x ^ θ).toReal =
          (3 * M / 4) ^ (1 - θ) * (f x).toReal ^ θ := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal (by positivity)]
      rw [← hlhs, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ M / 4)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep1
    have hratio : ((f x).toReal / (3 * M / 4)) ^ θ ≤ 1 / 3 := by
      rw [Real.div_rpow hfx_pos.le (by positivity)]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) θ)]
      have h1 : (3 * M / 4) ^ (1 - θ) * (3 * M / 4) ^ θ = 3 * M / 4 := by
        rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
      have h2 : (3 * M / 4) ^ (1 - θ) * ((f x).toReal ^ θ) ≤ (M / 4) := hstep2
      have h3 : (3 * M / 4) ^ (1 - θ) > 0 := Real.rpow_pos_of_pos (by positivity) _
      nlinarith
    have hpow_inv : (f x).toReal / (3 * M / 4) ≤ (1 / 3 : ℝ) ^ θ⁻¹ := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) θ) hratio (inv_nonneg.2 hθ0.le)
      rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hθ0.ne', Real.rpow_one] at h1
    have hinv_ge : 1 + (x - b - ε) / (L + ε) ≤ θ⁻¹ := by
      have hθinv : θ⁻¹ = (x - x₀) / (b + ε - x₀) := by simp [θ, inv_div]
      rw [hθinv]
      have hsplit : (x - x₀) / (b + ε - x₀) = 1 + (x - b - ε) / (b + ε - x₀) := by
        field_simp [hnum.ne']; ring
      rw [hsplit]
      have hle_den : b + ε - x₀ ≤ L + ε := by dsimp only [L]; linarith
      have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ x - b - ε) hnum hle_den
      linarith
    have hmono : (1 / 3 : ℝ) ^ θ⁻¹ ≤ (1 / 3 : ℝ) ^ (1 + (x - b - ε) / (L + ε)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hinv_ge
    have hsplit3 : (1 / 3 : ℝ) ^ (1 + (x - b - ε) / (L + ε)) =
        (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ ((x - b - ε) / (L + ε)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have hfin := hpow_inv.trans (hmono.trans hsplit3.le)
    have hmul := (div_le_iff₀ (by positivity : 0 < 3 * M / 4)).1 hfin
    linarith
  have htend : Tendsto (fun ε : ℝ => (M / 4) * (1 / 3 : ℝ) ^ ((x - b - ε) / (L + ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((M / 4) * (1 / 3 : ℝ) ^ ((x - b) / L))) := by
    have h1 : Tendsto (fun ε : ℝ => (x - b - ε) / (L + ε)) (𝓝[>] (0 : ℝ))
        (𝓝 ((x - b - 0) / (L + 0))) := by
      refine Tendsto.div ?_ ?_ (by simp [hL.ne'])
      · exact tendsto_const_nhds.sub (continuousWithinAt_id)
      · exact tendsto_const_nhds.add (continuousWithinAt_id)
    simp only [sub_zero, add_zero] at h1
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_const_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)).tendsto.comp h1)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (f x).toReal ≤ (M / 4) * (1 / 3 : ℝ) ^ ((x - b - ε) / (L + ε)) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hx)] with ε hε
    exact hbound_eps ε hε.1 hε.2
  exact ge_of_tendsto htend hev

/-- **One-dimensional log-concave Carbery–Wright inequality**: for any bounded measurable
log-concave probability density `f : ℝ → ℝ≥0∞` (`∫⁻ f = 1`), polynomial `p` of degree `≤ k`
(`1 ≤ k`), and `α > 0`,
`Pr_f[|p| ≤ α]^k * E_f[|p|] ≤ cw1dConst k * α`. -/
theorem carbery_wright_1d_logConcave {k : ℕ} (hk : 1 ≤ k) {p : Polynomial ℝ} (hp : p.natDegree ≤ k)
    {f : ℝ → ℝ≥0∞} (hfm : Measurable f) (hlc : TauCeti.LogConcave f)
    (hint : ∫⁻ x, f x = 1) (hM_lt : (⨆ x, f x) < ⊤) {α : ℝ} (hα : 0 < α) :
    (∫⁻ x in {x : ℝ | |p.eval x| ≤ α}, f x).toReal ^ k *
      (∫⁻ x, ENNReal.ofReal |p.eval x| * f x).toReal ≤ cw1dConst k * α := by
  let A : Set ℝ := {x : ℝ | |p.eval x| ≤ α}
  have hAm : MeasurableSet A :=
    measurableSet_le ((Polynomial.continuous p).abs.measurable) measurable_const
  let μ : ℝ := (∫⁻ x in A, f x).toReal
  have hμ_le_one : μ ≤ 1 := by
    have h1 : ∫⁻ x in A, f x ≤ 1 := (setLIntegral_le_lintegral A f).trans hint.le
    simpa [μ] using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hμ_nonneg : 0 ≤ μ := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
  · rw [show (∫⁻ x in A, f x).toReal = 0 from hμ0.symm, zero_pow (by omega), zero_mul]
    exact mul_nonneg (cw1dConst_pos k).le hα.le
  -- Step 1: Extract the peak `M = (⨆ x, f x).toReal ∈ (0, ∞)` and level set `I₀ = {M / 4 ≤ f}`.
  let M_enn : ℝ≥0∞ := ⨆ x, f x
  have hM_pos_enn : 0 < M_enn := by
    by_contra h0
    have heq : M_enn = 0 := nonpos_iff_eq_zero.1 (le_of_not_gt h0)
    have hf0 : f = 0 := funext fun x => nonpos_iff_eq_zero.1 ((le_iSup f x).trans heq.le)
    rw [hf0] at hint; simp at hint
  have hM_ne_top : M_enn ≠ ⊤ := hM_lt.ne
  let M : ℝ := M_enn.toReal
  have hM : 0 < M := ENNReal.toReal_pos hM_pos_enn.ne' hM_ne_top
  have hM_ofReal : ENNReal.ofReal M = M_enn := ENNReal.ofReal_toReal hM_ne_top
  have hle_M (x : ℝ) : f x ≤ ENNReal.ofReal M := by rw [hM_ofReal]; exact le_iSup f x
  have h34_lt : ENNReal.ofReal (3 * M / 4) < M_enn := by
    rw [← hM_ofReal]
    exact ENNReal.ofReal_lt_ofReal_iff hM |>.2 (by linarith)
  obtain ⟨x₀, hx0_gt⟩ := lt_iSup_iff.1 h34_lt
  let I₀ : Set ℝ := {x : ℝ | ENNReal.ofReal (M / 4) ≤ f x}
  have hI0_conv : Convex ℝ I₀ := hlc.convex_ge _
  have hI0_meas : MeasurableSet I₀ := measurableSet_le measurable_const hfm
  have hx0_mem : x₀ ∈ I₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hx0_gt.le
  have hvol_I0 : volume I₀ ≤ ENNReal.ofReal (4 / M) := by
    have h1 : ENNReal.ofReal (M / 4) * volume I₀ ≤ 1 := by
      calc ENNReal.ofReal (M / 4) * volume I₀
          = ∫⁻ _x in I₀, ENNReal.ofReal (M / 4) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in I₀, f x := setLIntegral_mono' hI0_meas fun x hx => hx
        _ ≤ ∫⁻ x, f x := setLIntegral_le_lintegral I₀ f
        _ = 1 := hint
    have hpos : ENNReal.ofReal (M / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hnt : ENNReal.ofReal (M / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2 : volume I₀ ≤ (ENNReal.ofReal (M / 4))⁻¹ := by
      rwa [ENNReal.le_inv_iff_mul_le, mul_comm]
    have h3 : (ENNReal.ofReal (M / 4))⁻¹ = ENNReal.ofReal (4 / M) := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; field_simp
    rwa [h3] at h2
  have hI0_bddAbove : BddAbove I₀ := by
    refine ⟨x₀ + 4 / M + 1, fun y hy => ?_⟩
    by_contra hgt
    push Not at hgt
    have hsub : Icc x₀ (x₀ + 4 / M + 1) ⊆ I₀ := by
      intro z hz
      exact hI0_conv.ordConnected.out hx0_mem hy ⟨hz.1, hz.2.trans hgt.le⟩
    have hv := (measure_mono hsub).trans hvol_I0
    rw [Real.volume_Icc] at hv
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hv
    linarith
  have hI0_bddBelow : BddBelow I₀ := by
    refine ⟨x₀ - 4 / M - 1, fun y hy => ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : Icc (x₀ - 4 / M - 1) x₀ ⊆ I₀ := by
      intro z hz
      exact hI0_conv.ordConnected.out hy hx0_mem ⟨hlt.le.trans hz.1, hz.2⟩
    have hv := (measure_mono hsub).trans hvol_I0
    rw [Real.volume_Icc] at hv
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hv
    linarith
  let a : ℝ := sInf I₀
  let b : ℝ := sSup I₀
  let L : ℝ := b - a
  have ha_le_x0 : a ≤ x₀ := csInf_le hI0_bddBelow hx0_mem
  have hx0_le_b : x₀ ≤ b := le_csSup hI0_bddAbove hx0_mem
  have hIoo_sub : Ioo a b ⊆ I₀ := by
    intro z hz
    obtain ⟨u, huI, huz⟩ := exists_lt_of_csInf_lt ⟨x₀, hx0_mem⟩ hz.1
    obtain ⟨v, hvI, hzv⟩ := exists_lt_of_lt_csSup ⟨x₀, hx0_mem⟩ hz.2
    exact hI0_conv.ordConnected.out huI hvI ⟨huz.le, hzv.le⟩
  have hL_le : L ≤ 4 / M := by
    have hv := (measure_mono hIoo_sub).trans hvol_I0
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hv
  have hL_pos : 0 < L := by
    by_contra hle
    have hab : a = b := le_antisymm (ha_le_x0.trans hx0_le_b) (by dsimp only [L] at hle; linarith)
    have hf0_ae : ∀ y, y ≠ x₀ → f y = 0 := by
      intro y hyne
      by_contra hfy0
      have hfy_pos : 0 < (f y).toReal :=
        ENNReal.toReal_pos hfy0 (lt_of_le_of_lt (le_iSup f y) hM_lt).ne
      have htend : Tendsto (fun θ : ℝ => (3 * M / 4) ^ (1 - θ) * (f y).toReal ^ θ)
          (𝓝[>] (0 : ℝ)) (𝓝 ((3 * M / 4) ^ (1 - (0 : ℝ)) * (f y).toReal ^ (0 : ℝ))) := by
        refine Tendsto.mul ?_ ?_
        · exact ((Real.continuousAt_const_rpow (by positivity : 3 * M / 4 ≠ 0)).tendsto.comp
            (tendsto_const_nhds.sub continuousWithinAt_id))
        · exact ((Real.continuousAt_const_rpow hfy_pos.ne').tendsto.comp continuousWithinAt_id)
      simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at htend
      have hev := htend.eventually (Ioi_mem_nhds (by linarith : M / 4 < 3 * M / 4))
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hval⟩ :=
        (Filter.eventually_and.2 ⟨Ioo_mem_nhdsGT zero_lt_one, hev⟩).exists
      let z : ℝ := (1 - θ) • x₀ + θ • y
      have hzne : z ≠ x₀ := by
        intro heq; simp only [z, smul_eq_mul] at heq
        have : θ * (y - x₀) = 0 := by linarith
        rcases mul_eq_zero.1 this with h1 | h2
        · linarith
        · exact hyne (sub_eq_zero.1 h2)
      have hfz : ENNReal.ofReal (M / 4) ≤ f z := by
        have hpl := hlc.rpow_mul_rpow_le (x := x₀) (y := y) (sub_nonneg.2 hθ1.le) hθ0.le (by ring)
        calc ENNReal.ofReal (M / 4)
            ≤ ENNReal.ofReal ((3 * M / 4) ^ (1 - θ) * (f y).toReal ^ θ) :=
              ENNReal.ofReal_le_ofReal hval.le
          _ = ENNReal.ofReal (3 * M / 4) ^ (1 - θ) * (f y) ^ θ := by
              rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos (by positivity),
                ← ENNReal.ofReal_rpow_of_pos hfy_pos,
                ENNReal.ofReal_toReal (lt_of_le_of_lt (le_iSup f y) hM_lt).ne]
          _ ≤ f x₀ ^ (1 - θ) * f y ^ θ := by gcongr
          _ ≤ f z := hpl
      have hz_a : a ≤ z := csInf_le hI0_bddBelow hfz
      have hz_b : z ≤ b := le_csSup hI0_bddAbove hfz
      exact hzne (by linarith)
    have hzero : ∫⁻ x, f x = 0 := by
      have hae : f =ᵐ[volume] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {x | ¬ f x = 0} ⊆ {x₀} := fun y hy => by
          by_contra hne; exact hy (hf0_ae y hne)
        exact measure_mono_null hsub (by simp)
      rw [lintegral_congr_ae hae]; simp
    rw [hzero] at hint; exact zero_ne_one hint
  -- Step 2: Exponential tail bounds on both sides of `[a, b]`.
  have hgt_b (y : ℝ) (hy : b < y) : f y < ENNReal.ofReal (M / 4) := by
    by_contra hge; exact not_le_of_gt hy (le_csSup hI0_bddAbove (not_lt.1 hge))
  have hlt_a (y : ℝ) (hy : y < a) : f y < ENNReal.ofReal (M / 4) := by
    by_contra hge; exact not_le_of_gt hy (csInf_le hI0_bddBelow (not_lt.1 hge))
  have htail_r (x : ℝ) (hx : b < x) :
      f x ≤ ENNReal.ofReal ((M / 4) * (1 / 3 : ℝ) ^ ((x - b) / L)) := by
    rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt (le_iSup f x) hM_lt).ne]
    exact ENNReal.ofReal_le_ofReal
      (logConcave_tail_right hlc hM ha_le_x0 hx0_le_b hL_pos hx0_gt.le hgt_b hx)
  have htail_l (x : ℝ) (hx : x < a) :
      f x ≤ ENNReal.ofReal ((M / 4) * (1 / 3 : ℝ) ^ ((a - x) / L)) := by
    let g : ℝ → ℝ≥0∞ := fun y => f (-y)
    have hglc : TauCeti.LogConcave g := hlc.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    have hgt' : ∀ y, -a < y → g y < ENNReal.ofReal (M / 4) := fun y hy =>
      hlt_a (-y) (by linarith)
    have hg0 : ENNReal.ofReal (3 * M / 4) ≤ g (-x₀) := by simp [g, hx0_gt.le]
    have h1 := logConcave_tail_right hglc hM (neg_le_neg hx0_le_b) (neg_le_neg ha_le_x0)
      (by dsimp only [L] at hL_pos ⊢; linarith) hg0 hgt' (neg_lt_neg hx)
    have heq : (-x - -a) / (-a - -b) = (a - x) / L := by dsimp only [L]; ring
    rw [heq] at h1
    rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt (le_iSup f x) hM_lt).ne]
    exact ENNReal.ofReal_le_ofReal (by simpa [g] using h1)
  -- Step 3: Define the width-`L` shell partition and prove density bounds on every shell.
  let B0 : Set ℝ := Icc a b
  let Bp (m : ℕ) : Set ℝ := Ioc (b + (m : ℝ) * L) (b + ((m + 1 : ℕ) : ℝ) * L)
  let Bm (m : ℕ) : Set ℝ := Ico (a - ((m + 1 : ℕ) : ℝ) * L) (a - (m : ℝ) * L)
  have hBp_bound (m : ℕ) {x : ℝ} (hx : x ∈ Bp m) :
      f x ≤ ENNReal.ofReal (M * (1 / 3 : ℝ) ^ (m + 1)) := by
    have hxb : b < x := lt_of_le_of_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) hx.1
    have hdiv : (m : ℝ) ≤ (x - b) / L := (le_div_iff₀ hL_pos).2 (by linarith [hx.1])
    have hpow : (1 / 3 : ℝ) ^ ((x - b) / L) ≤ (1 / 3 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv
    refine (htail_r x hxb).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_natCast] at hpow
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) m]
  have hBm_bound (m : ℕ) {x : ℝ} (hx : x ∈ Bm m) :
      f x ≤ ENNReal.ofReal (M * (1 / 3 : ℝ) ^ (m + 1)) := by
    have hxa : x < a := lt_of_lt_of_le hx.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have hdiv : (m : ℝ) ≤ (a - x) / L := (le_div_iff₀ hL_pos).2 (by linarith [hx.2])
    have hpow : (1 / 3 : ℝ) ^ ((a - x) / L) ≤ (1 / 3 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv
    refine (htail_l x hxa).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_natCast] at hpow
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) m]
  have hcover : (Set.univ : Set ℝ) ⊆ B0 ∪ (⋃ m : ℕ, Bp m) ∪ (⋃ m : ℕ, Bm m) := by
    intro x _
    by_cases h1 : a ≤ x ∧ x ≤ b
    · exact Or.inl (Or.inl h1)
    · rw [not_and_or] at h1
      rcases h1 with hlt | hgt
      · push Not at hlt
        right
        let m : ℕ := Nat.floor ((a - x) / L)
        have hm_pos : 0 < (a - x) / L := div_pos (sub_pos.2 hlt) hL_pos
        by_cases heq : (m : ℝ) = (a - x) / L
        · -- `a - x = m * L` with `m ≥ 1`, so `x ∈ Bm (m - 1)`.
          have hm1 : 1 ≤ m := by
            by_contra hm0; have : m = 0 := by omega
            rw [this, Nat.cast_zero] at heq; linarith
          refine mem_iUnion.2 ⟨m - 1, ?_, ?_⟩
          · have hsub : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
            rw [hsub]; have : a - x = (m : ℝ) * L := by rw [heq, div_mul_cancel₀ _ hL_pos.ne']
            linarith
          · have hsub : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show m - 1 < m by omega)
            have : a - x = (m : ℝ) * L := by rw [heq, div_mul_cancel₀ _ hL_pos.ne']
            nlinarith
        · refine mem_iUnion.2 ⟨m, ?_, ?_⟩
          · have hlt1 : (a - x) / L < ((m + 1 : ℕ) : ℝ) := by
              simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((a - x) / L)
            have := (div_lt_iff₀ hL_pos).1 hlt1
            linarith
          · have hle1 : (m : ℝ) < (a - x) / L :=
              lt_of_le_of_ne (Nat.floor_le hm_pos.le) heq
            have := (lt_div_iff₀ hL_pos).1 hle1
            linarith
      · push Not at hgt
        left; right
        let m : ℕ := Nat.floor ((x - b) / L)
        have hm_pos : 0 < (x - b) / L := div_pos (sub_pos.2 hgt) hL_pos
        by_cases heq : (m : ℝ) = (x - b) / L
        · have hm1 : 1 ≤ m := by
            by_contra hm0; have : m = 0 := by omega
            rw [this, Nat.cast_zero] at heq; linarith
          refine mem_iUnion.2 ⟨m - 1, ?_, ?_⟩
          · have hsub : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show m - 1 < m by omega)
            have : x - b = (m : ℝ) * L := by rw [heq, div_mul_cancel₀ _ hL_pos.ne']
            nlinarith
          · have hsub : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
            rw [hsub]; have : x - b = (m : ℝ) * L := by rw [heq, div_mul_cancel₀ _ hL_pos.ne']
            linarith
        · refine mem_iUnion.2 ⟨m, ?_, ?_⟩
          · have hle1 : (m : ℝ) < (x - b) / L :=
              lt_of_le_of_ne (Nat.floor_le hm_pos.le) heq
            have := (lt_div_iff₀ hL_pos).1 hle1
            linarith
          · have hlt1 : (x - b) / L < ((m + 1 : ℕ) : ℝ) := by
              simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((x - b) / L)
            have := (div_lt_iff₀ hL_pos).1 hlt1
            linarith
  -- Step 4: Pigeonhole a single shell carrying mass `≥ (μ / 4) * 2^{-m}` of `A`.
  have hpigeon :
      ∃ (m : ℕ) (B : Set ℝ), MeasurableSet B ∧ B ⊆ Icc (a - (m : ℝ) * L) (b + (m : ℝ) * L) ∧
        (∀ x ∈ B, f x ≤ ENNReal.ofReal (M * (1 / 3 : ℝ) ^ m)) ∧
        ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ m) ≤ ∫⁻ x in A ∩ B, f x := by
    by_contra hall
    push Not at hall
    have h0 : ∫⁻ x in A ∩ B0, f x < ENNReal.ofReal (μ / 4) := by
      have := hall 0 B0 measurableSet_Icc (by simp [B0]) (fun x _ => by simpa using hle_M x)
      simpa using this
    have hp (m : ℕ) : ∫⁻ x in A ∩ Bp m, f x < ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ (m + 1)) := by
      refine hall (m + 1) (Bp m) measurableSet_Ioc ?_ (fun x hx => hBp_bound m hx)
      intro x hx
      refine ⟨by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) m], hx.2⟩
    have hm (m : ℕ) : ∫⁻ x in A ∩ Bm m, f x < ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ (m + 1)) := by
      refine hall (m + 1) (Bm m) measurableSet_Ico ?_ (fun x hx => hBm_bound m hx)
      intro x hx
      refine ⟨hx.1, by nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) m]⟩
    have hsum_half :
        ∑' m : ℕ, ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ (m + 1)) = ENNReal.ofReal (μ / 4) := by
      have hrw (m : ℕ) : ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ (m + 1)) =
          ENNReal.ofReal (μ / 8) * ENNReal.ofReal (1 / 2 : ℝ) ^ m := by
        rw [pow_succ', ← mul_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num)]
        congr 2; ring
      simp_rw [hrw]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hA_sub : A ⊆ (A ∩ B0) ∪ (⋃ m, A ∩ Bp m) ∪ (⋃ m, A ∩ Bm m) := by
      intro x hxA
      rcases hcover (mem_univ x) with (hB0 | hBp) | hBm
      · exact Or.inl (Or.inl ⟨hxA, hB0⟩)
      · obtain ⟨m, hm'⟩ := mem_iUnion.1 hBp
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨m, hxA, hm'⟩))
      · obtain ⟨m, hm'⟩ := mem_iUnion.1 hBm
        exact Or.inr (mem_iUnion.2 ⟨m, hxA, hm'⟩)
    have hA_lt : ∫⁻ x in A, f x ≤ ENNReal.ofReal (3 * μ / 4) := by
      calc ∫⁻ x in A, f x
          ≤ ∫⁻ x in (A ∩ B0) ∪ (⋃ m, A ∩ Bp m) ∪ (⋃ m, A ∩ Bm m), f x :=
            lintegral_mono_set hA_sub
        _ ≤ (∫⁻ x in A ∩ B0, f x) + (∫⁻ x in ⋃ m, A ∩ Bp m, f x) +
              (∫⁻ x in ⋃ m, A ∩ Bm m, f x) := by
            calc _ ≤ (∫⁻ x in (A ∩ B0) ∪ (⋃ m, A ∩ Bp m), f x) +
                    (∫⁻ x in ⋃ m, A ∩ Bm m, f x) := lintegral_union_le _ _ _
              _ ≤ _ := by gcongr; exact lintegral_union_le _ _ _
        _ ≤ (∫⁻ x in A ∩ B0, f x) + (∑' m, ∫⁻ x in A ∩ Bp m, f x) +
              (∑' m, ∫⁻ x in A ∩ Bm m, f x) := by
            gcongr
            · exact lintegral_iUnion_le _ _
            · exact lintegral_iUnion_le _ _
        _ ≤ ENNReal.ofReal (μ / 4) +
              (∑' m, ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ (m + 1))) +
              (∑' m, ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ (m + 1))) := by
            refine add_le_add (add_le_add h0.le (tsum_le_tsum fun m => (hp m).le))
              (tsum_le_tsum fun m => (hm m).le)
        _ = ENNReal.ofReal (3 * μ / 4) := by
            rw [hsum_half, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hA_eq : ENNReal.ofReal μ = ∫⁻ x in A, f x :=
      ENNReal.ofReal_toReal (lt_of_le_of_lt ((setLIntegral_le_lintegral A f).trans hint.le)
        ENNReal.one_lt_top).ne
    rw [← hA_eq] at hA_lt
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hA_lt
    linarith
  obtain ⟨m, B, hBm, hBsub, hBf, hBmass⟩ := hpigeon
  -- Step 5: Bound `|p|` on `[a, b]` using `remez_1d` on `[a - mL, b + mL]` with `A ∩ B`.
  have hvol_AB : (μ * L / 16) * (3 / 2 : ℝ) ^ m ≤ volume.real (A ∩ B) := by
    have h1 : ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ m) ≤
        ENNReal.ofReal (M * (1 / 3 : ℝ) ^ m) * volume (A ∩ B) := by
      calc ENNReal.ofReal ((μ / 4) * (1 / 2 : ℝ) ^ m)
          ≤ ∫⁻ x in A ∩ B, f x := hBmass
        _ ≤ ∫⁻ _x in A ∩ B, ENNReal.ofReal (M * (1 / 3 : ℝ) ^ m) :=
            setLIntegral_mono' (hAm.inter hBm) fun x hx => hBf x hx.2
        _ = ENNReal.ofReal (M * (1 / 3 : ℝ) ^ m) * volume (A ∩ B) := setLIntegral_const _ _
    have hAB_ne_top : volume (A ∩ B) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_right.trans hBsub)) ?_)
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have h2 : (μ / 4) * (1 / 2 : ℝ) ^ m ≤ (M * (1 / 3 : ℝ) ^ m) * volume.real (A ∩ B) := by
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAB_ne_top) h1
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at hto
      exact hto
    have h3 : (μ / (4 * M)) * (3 / 2 : ℝ) ^ m ≤ volume.real (A ∩ B) := by
      have hpos : 0 < M * (1 / 3 : ℝ) ^ m := by positivity
      have hdiv := (div_le_iff₀' hpos).2 h2
      have heq : (μ / 4) * (1 / 2 : ℝ) ^ m / (M * (1 / 3 : ℝ) ^ m) =
          (μ / (4 * M)) * (3 / 2 : ℝ) ^ m := by
        rw [div_pow, div_pow, div_pow]; field_simp [hM.ne']
      rw [heq] at hdiv; exact hdiv
    have hLM : L / 16 ≤ 1 / (4 * M) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ 4 * M)
      have h4 : 4 * M * (4 / M) = 16 := by field_simp [hM.ne']; norm_num
      linarith
    calc (μ * L / 16) * (3 / 2 : ℝ) ^ m
        = μ * (L / 16) * (3 / 2 : ℝ) ^ m := by ring
      _ ≤ μ * (1 / (4 * M)) * (3 / 2 : ℝ) ^ m := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLM hμ_pos.le) (by positivity)
      _ = (μ / (4 * M)) * (3 / 2 : ℝ) ^ m := by ring
      _ ≤ volume.real (A ∩ B) := h3
  have hvol_AB_pos : 0 < volume.real (A ∩ B) := lt_of_lt_of_le (by positivity) hvol_AB
  let P₀ : ℝ := ((k + 1 : ℕ) : ℝ) * (48 * ((2 * k + 1 : ℕ) : ℝ) / μ) ^ k * α
  have hP0_nonneg : 0 ≤ P₀ := by positivity
  have hp_on_Icc : ∀ t ∈ Icc a b, |p.eval t| ≤ P₀ := by
    intro t ht
    have hrem := remez_1d hp (a := a - (m : ℝ) * L) (b := b + (m : ℝ) * L)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) hα.le (hAm.inter hBm)
      (inter_subset_right.trans hBsub) hvol_AB_pos (fun x hx => hx.1)
      t ⟨by nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) m],
        by nlinarith [ht.2, Nat.cast_nonneg (α := ℝ) m]⟩
    have hlen : (b + (m : ℝ) * L) - (a - (m : ℝ) * L) = ((2 * m + 1 : ℕ) : ℝ) * L := by
      dsimp only [L]; push_cast; ring
    rw [hlen] at hrem
    have hrat : ((2 * k + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * L) / volume.real (A ∩ B) ≤
        48 * ((2 * k + 1 : ℕ) : ℝ) / μ := by
      calc ((2 * k + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * L) / volume.real (A ∩ B)
          ≤ ((2 * k + 1 : ℕ) : ℝ) * ((3 * (3 / 2 : ℝ) ^ m) * L) /
              ((μ * L / 16) * (3 / 2 : ℝ) ^ m) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hvol_AB
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (two_mul_add_one_le_three_mul_three_halves_pow m) hL_pos.le)
              (by positivity)
        _ = 48 * ((2 * k + 1 : ℕ) : ℝ) / μ := by
            have h32 : (3 / 2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hL_pos.ne', hμ_pos.ne', h32]; ring
    refine hrem.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hα.le
    exact pow_le_pow_left₀ (by positivity) hrat k
  -- Step 6: Extrapolate `|p|` to every shell via equally spaced nodes in `[a, b]` and integrate.
  let nodes : Fin (k + 1) → ℝ := fun j => a + (j.1 : ℝ) / (k : ℝ) * L
  have hnodes_mem (j : Fin (k + 1)) : nodes j ∈ Icc a b := by
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hj_le : (j.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j.1 ≤ k)
    refine ⟨by dsimp only [nodes]; nlinarith [div_nonneg (Nat.cast_nonneg j.1) hk_posR.le], ?_⟩
    have hdiv_le : (j.1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_posR).2 hj_le
    dsimp only [nodes, L]; nlinarith
  have hnodes_sep (i j : Fin (k + 1)) (hij : i ≠ j) : L / (k : ℝ) ≤ |nodes i - nodes j| := by
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hdiff : nodes i - nodes j = ((i.1 : ℝ) - (j.1 : ℝ)) * (L / (k : ℝ)) := by
      dsimp only [nodes]; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hL_pos hk_posR)]
    have hge1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
        rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith [div_pos hL_pos hk_posR]
  have hp_shell (r : ℕ) {t : ℝ} (ht_lo : a - ((r + 1 : ℕ) : ℝ) * L ≤ t)
      (ht_hi : t ≤ b + ((r + 1 : ℕ) : ℝ) * L) :
      |p.eval t| ≤ ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((r + 2 : ℕ) : ℝ)) ^ k * P₀ := by
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hdist (j : Fin (k + 1)) : |t - nodes j| ≤ ((r + 2 : ℕ) : ℝ) * L := by
      have hj := hnodes_mem j
      rw [abs_le]
      push_cast at ht_lo ht_hi ⊢
      dsimp only [L] at ht_lo ht_hi ⊢
      exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
    have hlg := lagrange_bound_of_spaced hp (div_pos hL_pos hk_posR) (by positivity) hP0_nonneg
      hnodes_sep (fun j => hp_on_Icc (nodes j) (hnodes_mem j)) hdist
    have hrat : ((r + 2 : ℕ) : ℝ) * L / (L / (k : ℝ)) = (k : ℝ) * ((r + 2 : ℕ) : ℝ) := by
      field_simp [hL_pos.ne', hk_posR.ne']
    rwa [hrat] at hlg
  have hshell_int_p (r : ℕ) :
      ∫⁻ x in Bp r, ENNReal.ofReal |p.eval x| * f x ≤
        ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
          ENNReal.ofReal (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1)) := by
    have hvol_Bp : volume (Bp r) = ENNReal.ofReal L := by
      rw [Real.volume_Ioc]; congr 1; push_cast; ring
    have hML : M * L ≤ 4 := by
      have := mul_le_mul_of_nonneg_left hL_le hM.le
      rwa [mul_div_cancel₀ _ hM.ne'] at this
    calc ∫⁻ x in Bp r, ENNReal.ofReal |p.eval x| * f x
        ≤ ∫⁻ _x in Bp r,
            ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((r + 2 : ℕ) : ℝ)) ^ k * P₀) *
            ENNReal.ofReal (M * (1 / 3 : ℝ) ^ (r + 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hp_shell r ?_ hx.2)) (hBp_bound r hx)
          nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) r]
      _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((r + 2 : ℕ) : ℝ)) ^ k * P₀) *
            ENNReal.ofReal (M * (1 / 3 : ℝ) ^ (r + 1)) * ENNReal.ofReal L := by
          rw [setLIntegral_const, hvol_Bp]
      _ ≤ ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
            ENNReal.ofReal (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow]
          have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀ *
              (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1)) := by positivity
          calc ((k + 1 : ℕ) : ℝ) * ((k : ℝ) ^ k * ((r + 2 : ℕ) : ℝ) ^ k) * P₀ *
                  (M * (1 / 3 : ℝ) ^ (r + 1)) * L
              = (M * L) * (((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀ *
                  (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1))) := by ring
            _ ≤ 4 * (((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀ *
                  (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1))) :=
                mul_le_mul_of_nonneg_right hML hnonneg
            _ = _ := by ring
  have hshell_int_m (r : ℕ) :
      ∫⁻ x in Bm r, ENNReal.ofReal |p.eval x| * f x ≤
        ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
          ENNReal.ofReal (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1)) := by
    have hvol_Bm : volume (Bm r) = ENNReal.ofReal L := by
      rw [Real.volume_Ico]; congr 1; push_cast; ring
    have hML : M * L ≤ 4 := by
      have := mul_le_mul_of_nonneg_left hL_le hM.le
      rwa [mul_div_cancel₀ _ hM.ne'] at this
    calc ∫⁻ x in Bm r, ENNReal.ofReal |p.eval x| * f x
        ≤ ∫⁻ _x in Bm r,
            ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((r + 2 : ℕ) : ℝ)) ^ k * P₀) *
            ENNReal.ofReal (M * (1 / 3 : ℝ) ^ (r + 1)) := by
          refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hp_shell r hx.1 ?_)) (hBm_bound r hx)
          nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) r]
      _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((r + 2 : ℕ) : ℝ)) ^ k * P₀) *
            ENNReal.ofReal (M * (1 / 3 : ℝ) ^ (r + 1)) * ENNReal.ofReal L := by
          rw [setLIntegral_const, hvol_Bm]
      _ ≤ ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
            ENNReal.ofReal (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow]
          have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀ *
              (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1)) := by positivity
          calc ((k + 1 : ℕ) : ℝ) * ((k : ℝ) ^ k * ((r + 2 : ℕ) : ℝ) ^ k) * P₀ *
                  (M * (1 / 3 : ℝ) ^ (r + 1)) * L
              = (M * L) * (((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀ *
                  (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1))) := by ring
            _ ≤ 4 * (((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀ *
                  (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1))) :=
                mul_le_mul_of_nonneg_right hML hnonneg
            _ = _ := by ring
  have hB0_int : ∫⁻ x in B0, ENNReal.ofReal |p.eval x| * f x ≤ ENNReal.ofReal P₀ := by
    calc ∫⁻ x in B0, ENNReal.ofReal |p.eval x| * f x
        ≤ ∫⁻ x in B0, ENNReal.ofReal P₀ * f x :=
          setLIntegral_mono' measurableSet_Icc fun x hx => by
            gcongr; exact hp_on_Icc x hx
      _ = ENNReal.ofReal P₀ * ∫⁻ x in B0, f x := lintegral_const_mul _ hfm
      _ ≤ ENNReal.ofReal P₀ * 1 := by
          gcongr; exact (setLIntegral_le_lintegral B0 f).trans hint.le
      _ = ENNReal.ofReal P₀ := mul_one _
  have htotal_enn : ∫⁻ x, ENNReal.ofReal |p.eval x| * f x ≤
      ENNReal.ofReal (P₀ * (1 + 48 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k *
        (2 : ℝ) ^ k * (k.factorial : ℝ))) := by
    have h1 : ∫⁻ x, ENNReal.ofReal |p.eval x| * f x =
        ∫⁻ x in (Set.univ : Set ℝ), ENNReal.ofReal |p.eval x| * f x := by simp
    rw [h1]
    calc ∫⁻ x in (Set.univ : Set ℝ), ENNReal.ofReal |p.eval x| * f x
        ≤ ∫⁻ x in B0 ∪ (⋃ r, Bp r) ∪ (⋃ r, Bm r), ENNReal.ofReal |p.eval x| * f x :=
          lintegral_mono_set hcover
      _ ≤ (∫⁻ x in B0, ENNReal.ofReal |p.eval x| * f x) +
            (∫⁻ x in ⋃ r, Bp r, ENNReal.ofReal |p.eval x| * f x) +
            (∫⁻ x in ⋃ r, Bm r, ENNReal.ofReal |p.eval x| * f x) := by
          calc _ ≤ (∫⁻ x in B0 ∪ (⋃ r, Bp r), ENNReal.ofReal |p.eval x| * f x) +
                  (∫⁻ x in ⋃ r, Bm r, ENNReal.ofReal |p.eval x| * f x) := lintegral_union_le _ _ _
            _ ≤ _ := by gcongr; exact lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal P₀ +
            (∑' r, ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
              ENNReal.ofReal (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1))) +
            (∑' r, ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
              ENNReal.ofReal (((r + 2 : ℕ) : ℝ) ^ k * (1 / 3 : ℝ) ^ (r + 1))) := by
          refine add_le_add (add_le_add hB0_int ?_) ?_
          · exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell_int_p)
          · exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell_int_m)
      _ ≤ ENNReal.ofReal P₀ +
            ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
              ENNReal.ofReal (6 * (2 : ℝ) ^ k * (k.factorial : ℝ)) +
            ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * P₀) *
              ENNReal.ofReal (6 * (2 : ℝ) ^ k * (k.factorial : ℝ)) := by
          rw [ENNReal.tsum_mul_left]
          have ht := tsum_ennreal_pow_mul_one_third_le k
          gcongr
      _ = ENNReal.ofReal (P₀ * (1 + 48 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k *
            (2 : ℝ) ^ k * (k.factorial : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have htotal_real : (∫⁻ x, ENNReal.ofReal |p.eval x| * f x).toReal ≤
      P₀ * (1 + 48 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * (2 : ℝ) ^ k * (k.factorial : ℝ)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hmul := mul_le_mul_of_nonneg_left htotal_real (pow_nonneg hμ_pos.le k)
  refine hmul.trans_eq ?_
  dsimp only [P₀, cw1dConst]
  rw [div_pow]
  field_simp [hμ_pos.ne']

/-! ### Stage 3: Elementary 2D Grünbaum Slice Inequality -/

/-- Supergradient at `0` for a concave function on `[a, b]` with `a < 0 < b`. -/
private theorem exists_supergradient_zero {a b : ℝ} (ha : a < 0) (hb : 0 < b) {ℓ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc a b) ℓ) :
    ∃ s : ℝ, ∀ x ∈ Icc a b, ℓ x ≤ ℓ 0 + s * x := by
  have hsec (x y : ℝ) (hx : x ∈ Ico a 0) (hy : y ∈ Ioc 0 b) :
      (ℓ y - ℓ 0) / y ≤ (ℓ 0 - ℓ x) / (-x) := by
    have hx_neg : x < 0 := hx.2
    have hy_pos : 0 < y := hy.1
    have hden : 0 < y - x := by linarith
    let θ₁ : ℝ := y / (y - x)
    let θ₂ : ℝ := (-x) / (y - x)
    have hθ1 : 0 ≤ θ₁ := div_nonneg hy_pos.le hden.le
    have hθ2 : 0 ≤ θ₂ := div_nonneg (by linarith) hden.le
    have hsum : θ₁ + θ₂ = 1 := by dsimp only [θ₁, θ₂]; field_simp [hden.ne']; ring
    have h0 : θ₁ • x + θ₂ • y = 0 := by simp only [smul_eq_mul, θ₁, θ₂]; field_simp [hden.ne']; ring
    have hcv := hconc.2 ⟨hx.1, hx.2.le.trans hb.le⟩ ⟨ha.le.trans hy.1.le, hy.2⟩ hθ1 hθ2 hsum
    rw [h0] at hcv
    simp only [smul_eq_mul, θ₁, θ₂] at hcv
    rw [div_le_div_iff₀ hy_pos (by linarith : 0 < -x)]
    have hmul := mul_le_mul_of_nonneg_left hcv hden.le
    have h1 : (y - x) * (y / (y - x) * ℓ x + -x / (y - x) * ℓ y) = y * ℓ x + (-x) * ℓ y := by
      field_simp [hden.ne']
    rw [h1] at hmul
    nlinarith
  let S : Set ℝ := (fun y => (ℓ y - ℓ 0) / y) '' Ioc 0 b
  have hSne : S.Nonempty := ⟨(ℓ b - ℓ 0) / b, b, ⟨hb, le_rfl⟩, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨(ℓ 0 - ℓ a) / (-a), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hsec a y ⟨le_rfl, ha⟩ hy
  let s : ℝ := sSup S
  refine ⟨s, fun x hx => ?_⟩
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hs_le : s ≤ (ℓ 0 - ℓ x) / (-x) := csSup_le hSne fun r hr => by
      rcases hr with ⟨y, hy, rfl⟩; exact hsec x y ⟨hx.1, hneg⟩ hy
    have hmul := (le_div_iff₀ (by linarith : 0 < -x)).1 hs_le
    linarith
  · simp
  · have hle_s : (ℓ x - ℓ 0) / x ≤ s := le_csSup hSbdd ⟨x, ⟨hpos, hx.2⟩, rfl⟩
    have hmul := (div_le_iff₀ hpos).1 hle_s
    linarith

/-- One-sided (`s ≥ 0`) proof of the 1D concave-moment Grünbaum inequality. -/
private theorem concave_half_integral_ge_of_supergrad_nonneg {a b s : ℝ} (ha : a < 0) (hb : 0 < b)
    {ℓ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Icc a b) ℓ) (hnn : ∀ x ∈ Icc a b, 0 ≤ ℓ x)
    (hh : 0 < ℓ 0) (hs0 : 0 ≤ s) (hsup : ∀ x ∈ Icc a b, ℓ x ≤ ℓ 0 + s * x)
    (hintL : IntervalIntegrable ℓ volume a 0) (hintR : IntervalIntegrable ℓ volume 0 b)
    (hmomL : IntervalIntegrable (fun x => x * ℓ x) volume a 0)
    (hmomR : IntervalIntegrable (fun x => x * ℓ x) volume 0 b)
    (hmom0 : (∫ x in a..0, x * ℓ x) + (∫ x in (0 : ℝ)..b, x * ℓ x) = 0) :
    (1 / 13 : ℝ) * ((∫ x in a..0, ℓ x) + (∫ x in (0 : ℝ)..b, ℓ x)) ≤ ∫ x in a..0, ℓ x ∧
    (1 / 13 : ℝ) * ((∫ x in a..0, ℓ x) + (∫ x in (0 : ℝ)..b, ℓ x)) ≤ ∫ x in (0 : ℝ)..b, ℓ x := by
  let h : ℝ := ℓ 0
  let u : ℝ := -a
  have hu : 0 < u := by dsimp only [u]; linarith
  have hsu : s * u ≤ h := by
    have h1 := hsup a ⟨le_rfl, ha.le.trans hb.le⟩
    have h2 := hnn a ⟨le_rfl, ha.le.trans hb.le⟩
    dsimp only [h, u]; linarith
  let Am : ℝ := ∫ x in a..0, ℓ x
  let Ap : ℝ := ∫ x in (0 : ℝ)..b, ℓ x
  let Mm : ℝ := ∫ x in a..0, (-x) * ℓ x
  let Mp : ℝ := ∫ x in (0 : ℝ)..b, x * ℓ x
  have hMm_eq : Mm = Mp := by
    have hneg : Mm = -(∫ x in a..0, x * ℓ x) := by
      dsimp only [Mm]
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ => by ring
    linarith
  -- Upper bounds on `[a, 0]`: `ℓ x ≤ h`.
  have hle_h (x : ℝ) (hx : x ∈ Icc a 0) : ℓ x ≤ h := by
    have h1 := hsup x ⟨hx.1, hx.2.trans hb.le⟩
    nlinarith [hx.2]
  have hAm_le : Am ≤ h * u := by
    calc Am ≤ ∫ _x in a..0, h :=
          intervalIntegral.integral_mono_on ha.le hintL intervalIntegrable_const hle_h
      _ = h * u := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [u]; ring
  have hMm_le : Mm ≤ h * u ^ 2 / 2 := by
    have h1 : IntervalIntegrable (fun x => (-x) * ℓ x) volume a 0 := by
      convert hmomL.neg using 1; ext x; simp [neg_mul]
    have h2 : IntervalIntegrable (fun x => (-x) * h) volume a 0 :=
      (continuous_neg.mul continuous_const).intervalIntegrable a 0
    have hint_poly : ∫ x in a..0, (-x) * h = h * u ^ 2 / 2 := by
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -(t ^ 2) * h / 2) ((-x) * h) x := by
        have := ((hasDerivAt_pow 2 x).neg.mul_const h).div_const 2
        convert this using 1; norm_num; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h2]
      dsimp only [u]; ring
    calc Mm ≤ ∫ x in a..0, (-x) * h :=
          intervalIntegral.integral_mono_on ha.le h1 h2 fun x hx =>
            mul_le_mul_of_nonneg_left (hle_h x hx) (by linarith [hx.2])
      _ = h * u ^ 2 / 2 := hint_poly
  -- Lower triangle bounds on `[a, 0]` and `[0, b]`.
  have htri_L (x : ℝ) (hx : x ∈ Icc a 0) : h * (1 + x / u) ≤ ℓ x := by
    let t : ℝ := -x / u
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.2]) hu.le
    have ht1 : t ≤ 1 := (div_le_one hu).2 (by dsimp only [u]; linarith [hx.1])
    have hx_eq : t • a + (1 - t) • (0 : ℝ) = x := by
      simp only [smul_eq_mul, mul_zero, add_zero, t, u]; field_simp [hu.ne', ha.ne]
    have hcv := hconc.2 ⟨le_rfl, ha.le.trans hb.le⟩ ⟨ha.le, hb.le⟩ ht0 (sub_nonneg.2 ht1) (by ring)
    rw [hx_eq] at hcv
    have ha_nn := hnn a ⟨le_rfl, ha.le.trans hb.le⟩
    have h1 : 1 - t = 1 + x / u := by dsimp only [t]; ring
    simp only [smul_eq_mul] at hcv
    rw [h1] at hcv
    nlinarith [mul_nonneg ht0 ha_nn]
  have htri_R (x : ℝ) (hx : x ∈ Icc 0 b) : h * (1 - x / b) ≤ ℓ x := by
    let t : ℝ := x / b
    have ht0 : 0 ≤ t := div_nonneg hx.1 hb.le
    have ht1 : t ≤ 1 := (div_le_one hb).2 hx.2
    have hx_eq : (1 - t) • (0 : ℝ) + t • b = x := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [hb.ne']
    have hcv := hconc.2 ⟨ha.le, hb.le⟩ ⟨ha.le.trans hb.le, le_rfl⟩ (sub_nonneg.2 ht1) ht0 (by ring)
    rw [hx_eq] at hcv
    have hb_nn := hnn b ⟨ha.le.trans hb.le, le_rfl⟩
    simp only [smul_eq_mul] at hcv
    nlinarith [mul_nonneg ht0 hb_nn]
  have hAm_ge : h * u / 2 ≤ Am := by
    have hc : IntervalIntegrable (fun x => h * (1 + x / u)) volume a 0 :=
      (continuous_const.mul
        (continuous_const.add (continuous_id.div_const u))).intervalIntegrable a 0
    have hint_p : ∫ x in a..0, h * (1 + x / u) = h * u / 2 := by
      have hd (x : ℝ) :
          HasDerivAt (fun t : ℝ => h * (t + t ^ 2 / (2 * u))) (h * (1 + x / u)) x := by
        have h1 := (hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const (2 * u))
        refine (h1.const_mul h).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hu.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hc]
      dsimp only [u]; field_simp [hu.ne']; ring
    rw [← hint_p]
    exact intervalIntegral.integral_mono_on ha.le hc hintL htri_L
  have hAp_ge : h * b / 2 ≤ Ap := by
    have hc : IntervalIntegrable (fun x => h * (1 - x / b)) volume 0 b :=
      (continuous_const.mul
        (continuous_const.sub (continuous_id.div_const b))).intervalIntegrable 0 b
    have hint_p : ∫ x in (0 : ℝ)..b, h * (1 - x / b) = h * b / 2 := by
      have hd (x : ℝ) :
          HasDerivAt (fun t : ℝ => h * (t - t ^ 2 / (2 * b))) (h * (1 - x / b)) x := by
        have h1 := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const (2 * b))
        refine (h1.const_mul h).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hb.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hc]
      field_simp [hb.ne']; ring
    rw [← hint_p]
    exact intervalIntegral.integral_mono_on hb.le hc hintR htri_R
  have hMp_ge : h * b ^ 2 / 6 ≤ Mp := by
    have hc : IntervalIntegrable (fun x => x * (h * (1 - x / b))) volume 0 b :=
      (continuous_id.mul (continuous_const.mul
        (continuous_const.sub (continuous_id.div_const b)))).intervalIntegrable 0 b
    have hint_p : ∫ x in (0 : ℝ)..b, x * (h * (1 - x / b)) = h * b ^ 2 / 6 := by
      have hd (x : ℝ) :
          HasDerivAt (fun t : ℝ => h * (t ^ 2 / 2 - t ^ 3 / (3 * b)))
            (x * (h * (1 - x / b))) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const (3 * b))
        convert h1.const_mul h using 1; norm_num; field_simp [hb.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hc]
      field_simp [hb.ne']; ring
    rw [← hint_p]
    exact intervalIntegral.integral_mono_on hb.le hc hmomR fun x hx =>
      mul_le_mul_of_nonneg_left (htri_R x hx) hx.1
  have hMm_ge : h * u ^ 2 / 6 ≤ Mm := by
    have h1 : IntervalIntegrable (fun x => (-x) * ℓ x) volume a 0 := by
      convert hmomL.neg using 1; ext x; simp [neg_mul]
    have hc : IntervalIntegrable (fun x => (-x) * (h * (1 + x / u))) volume a 0 :=
      (continuous_neg.mul (continuous_const.mul
        (continuous_const.add (continuous_id.div_const u)))).intervalIntegrable a 0
    have hint_p : ∫ x in a..0, (-x) * (h * (1 + x / u)) = h * u ^ 2 / 6 := by
      have hd (x : ℝ) :
          HasDerivAt (fun t : ℝ => h * (-(t ^ 2 / 2) - t ^ 3 / (3 * u)))
            ((-x) * (h * (1 + x / u))) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 2).neg.sub
          ((hasDerivAt_pow 3 x).div_const (3 * u))
        convert h1.const_mul h using 1; norm_num; field_simp [hu.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hc]
      dsimp only [u]; field_simp [hu.ne']; ring
    rw [← hint_p]
    exact intervalIntegral.integral_mono_on ha.le hc h1 fun x hx =>
      mul_le_mul_of_nonneg_left (htri_L x hx) (by linarith [hx.2])
  -- Deduce `b ≤ 2 u`, hence `Ap ≤ 12 Am` (`Am ≥ A / 13`) and `4 Ap ≥ Am` (`Ap ≥ A / 13`).
  have hb_le : b ≤ 2 * u := by
    have hsq : b ^ 2 ≤ 3 * u ^ 2 := by nlinarith
    nlinarith
  have hAp_le : Ap ≤ 6 * h * u := by
    have hle3h (x : ℝ) (hx : x ∈ Icc 0 b) : ℓ x ≤ 3 * h := by
      have h1 := hsup x ⟨ha.le.trans hx.1, hx.2⟩
      have h2 : s * x ≤ s * (2 * u) := mul_le_mul_of_nonneg_left (hx.2.trans hb_le) hs0
      nlinarith
    calc Ap ≤ ∫ _x in (0 : ℝ)..b, 3 * h :=
          intervalIntegral.integral_mono_on hb.le hintR intervalIntegrable_const hle3h
      _ = 3 * h * b := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 3 * h * (2 * u) := mul_le_mul_of_nonneg_left hb_le (by positivity)
      _ = 6 * h * u := by ring
  have hMp_le_bAp : Mp ≤ b * Ap := by
    have hc : IntervalIntegrable (fun x => b * ℓ x) volume 0 b := hintR.const_mul b
    calc Mp ≤ ∫ x in (0 : ℝ)..b, b * ℓ x :=
          intervalIntegral.integral_mono_on hb.le hmomR hc fun x hx =>
            mul_le_mul_of_nonneg_right hx.2 (hnn x ⟨ha.le.trans hx.1, hx.2⟩)
      _ = b * Ap := intervalIntegral.integral_const_mul b ℓ
  have hAp_nonneg : 0 ≤ Ap := by linarith [mul_pos hh hb]
  have hAm_nonneg : 0 ≤ Am := by linarith [mul_pos hh hu]
  have hAp_sq : Am ^ 2 ≤ 12 * Ap ^ 2 := by
    have h1 : h ^ 2 * u ^ 2 / 6 ≤ h * b * Ap := by
      have : h * (h * u ^ 2 / 6) ≤ h * (b * Ap) :=
        mul_le_mul_of_nonneg_left (hMm_ge.trans (hMm_eq.le.trans hMp_le_bAp)) hh.le
      linarith
    have h2 : h * b * Ap ≤ 2 * Ap ^ 2 := by nlinarith
    have h3 : (h * u) ^ 2 ≤ 12 * Ap ^ 2 := by nlinarith
    nlinarith
  have hAm_le_4Ap : Am ≤ 4 * Ap := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Elementary 2D Grünbaum slice inequality**: for any nonnegative concave function `ℓ` on
`[a, b]` (`a < 0 < b`) with `ℓ 0 > 0` and zero first moment, each half-integral is at least
`1 / 13` of the total integral. -/
theorem concave_half_integral_ge {a b : ℝ} (ha : a < 0) (hb : 0 < b) {ℓ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc a b) ℓ) (hnn : ∀ x ∈ Icc a b, 0 ≤ ℓ x) (hh : 0 < ℓ 0)
    (hintL : IntervalIntegrable ℓ volume a 0) (hintR : IntervalIntegrable ℓ volume 0 b)
    (hmomL : IntervalIntegrable (fun x => x * ℓ x) volume a 0)
    (hmomR : IntervalIntegrable (fun x => x * ℓ x) volume 0 b)
    (hmom0 : (∫ x in a..0, x * ℓ x) + (∫ x in (0 : ℝ)..b, x * ℓ x) = 0) :
    (1 / 13 : ℝ) * ((∫ x in a..0, ℓ x) + (∫ x in (0 : ℝ)..b, ℓ x)) ≤ ∫ x in a..0, ℓ x ∧
    (1 / 13 : ℝ) * ((∫ x in a..0, ℓ x) + (∫ x in (0 : ℝ)..b, ℓ x)) ≤ ∫ x in (0 : ℝ)..b, ℓ x := by
  obtain ⟨s, hsup⟩ := exists_supergradient_zero ha hb hconc
  by_cases hs : 0 ≤ s
  · exact concave_half_integral_ge_of_supergrad_nonneg ha hb hconc hnn hh hs hsup
      hintL hintR hmomL hmomR hmom0
  · -- Reflect `x ↦ -x`, which negates the supergradient `s`.
    let ℓ' : ℝ → ℝ := fun x => ℓ (-x)
    have hconc' : ConcaveOn ℝ (Icc (-b) (-a)) ℓ' := by
      refine ⟨convex_Icc _ _, fun x hx y hy u v hu hv huv => ?_⟩
      have hx' : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hy' : -y ∈ Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h1 := hconc.2 hx' hy' hu hv huv
      simpa only [ℓ', smul_eq_mul, neg_add, mul_neg] using h1
    have hnn' : ∀ x ∈ Icc (-b) (-a), 0 ≤ ℓ' x := fun x hx =>
      hnn (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsup' : ∀ x ∈ Icc (-b) (-a), ℓ' x ≤ ℓ' 0 + (-s) * x := fun x hx => by
      have h1 := hsup (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [ℓ', neg_zero]; linarith
    have hintL' : IntervalIntegrable ℓ' volume (-b) 0 := by
      simpa [ℓ'] using
        ((IntervalIntegrable.iff_comp_neg (f := ℓ) (a := 0) (b := b)).1 hintR).symm
    have hintR' : IntervalIntegrable ℓ' volume 0 (-a) := by
      simpa [ℓ'] using
        ((IntervalIntegrable.iff_comp_neg (f := ℓ) (a := a) (b := 0)).1 hintL).symm
    have hmomL' : IntervalIntegrable (fun x => x * ℓ' x) volume (-b) 0 := by
      have h1 := ((IntervalIntegrable.iff_comp_neg (f := fun x => x * ℓ x)
        (a := 0) (b := b)).1 hmomR).symm
      simp only [neg_zero] at h1
      convert h1.neg using 1; ext x; simp [ℓ']
    have hmomR' : IntervalIntegrable (fun x => x * ℓ' x) volume 0 (-a) := by
      have h1 := ((IntervalIntegrable.iff_comp_neg (f := fun x => x * ℓ x)
        (a := a) (b := 0)).1 hmomL).symm
      simp only [neg_zero] at h1
      convert h1.neg using 1; ext x; simp [ℓ']
    have heqL : ∫ x in (-b)..(0 : ℝ), ℓ' x = ∫ x in (0 : ℝ)..b, ℓ x := by
      simp [ℓ']
    have heqR : ∫ x in (0 : ℝ)..(-a), ℓ' x = ∫ x in a..(0 : ℝ), ℓ x := by
      simp [ℓ']
    have hmeqL : ∫ x in (-b)..(0 : ℝ), x * ℓ' x = -(∫ x in (0 : ℝ)..b, x * ℓ x) := by
      have h1 := intervalIntegral.integral_comp_neg (f := fun x => x * ℓ x) (a := -b) (b := 0)
      simp only [neg_zero, neg_neg, neg_mul] at h1
      rw [intervalIntegral.integral_neg] at h1
      linarith
    have hmeqR : ∫ x in (0 : ℝ)..(-a), x * ℓ' x = -(∫ x in a..(0 : ℝ), x * ℓ x) := by
      have h1 := intervalIntegral.integral_comp_neg (f := fun x => x * ℓ x) (a := 0) (b := -a)
      simp only [neg_zero, neg_neg, neg_mul] at h1
      rw [intervalIntegral.integral_neg] at h1
      linarith
    have hres := concave_half_integral_ge_of_supergrad_nonneg (neg_lt_zero.2 hb)
      (neg_pos.2 ha) hconc' hnn' (by simpa [ℓ'] using hh) (by linarith) hsup'
      hintL' hintR' hmomL' hmomR' (by linarith)
    rw [heqL, heqR] at hres
    exact ⟨by linarith [hres.2], by linarith [hres.1]⟩

end Papers.arxiv_2604_22742
