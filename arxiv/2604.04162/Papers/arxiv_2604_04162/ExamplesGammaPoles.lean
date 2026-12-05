module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.Defs
public import Papers.arxiv_2604_04162.ExamplesGammaDefs
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Complex

/-!
# Gamma Quotient Example (`ex:gamma`, Parts 3–4): Stirling Bounds, PL & Residues

Meromorphy, vertical-strip Stirling decay, `SatisfiesPLCondition`, and simple pole/residue
classifications at $s = -n$ and $s = a + n$ for `gammaQuotient a b` (`ex:gamma`, L836–846) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04162

open Filter Set
open scoped Topology

private lemma add_nat_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z + n ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma re_pos_Gamma_ne_zero {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ add_nat_ne_zero_of_re_pos hz k (by linear_combination hk)

/-! ### 3. Meromorphy, Vertical Growth, and Phragmén–Lindelöf Condition (L836–837) -/

/-- `gammaQuotient a b` is meromorphic on every subset of `ℂ`. -/
theorem meromorphicOn_gammaQuotient (a b : ℂ) (U : Set ℂ) :
    MeromorphicOn (gammaQuotient a b) U := by
  rw [gammaQuotient_def]; intro z _
  exact ((MeromorphicOn.Gamma (s := univ) _ (mem_univ z)).mul
    ((MeromorphicOn.Gamma (s := univ) _ (mem_univ (a - z))).comp_analyticAt (by fun_prop))).div
    ((MeromorphicOn.Gamma (s := univ) _ (mem_univ (b - z))).comp_analyticAt (by fun_prop))

/-- `gammaQuotient a b` is analytic at `s` whenever `s` avoids `-(n : ℂ)` and `a + n`. -/
theorem analyticAt_gammaQuotient_of_ne {a b s : ℂ} (hs0 : ∀ n : ℕ, s ≠ -(n : ℂ))
    (hsa : ∀ n : ℕ, s ≠ a + n) : AnalyticAt ℂ (gammaQuotient a b) s := by
  rw [gammaQuotient_def]
  have h1 : AnalyticAt ℂ Complex.Gamma s := Complex.analyticAt_Gamma hs0
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (a - z)) s :=
    (Complex.analyticAt_Gamma fun n hn ↦ hsa n (by linear_combination -hn)).comp
      (analyticAt_const.sub analyticAt_id)
  have h3 : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma (b - z))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.analyticAt (b - s)).comp
      (analyticAt_const.sub analyticAt_id)
  simpa only [div_eq_mul_inv] using (h1.fun_mul h2).fun_mul h3

private lemma rpow_le_two_pow_of_abs_le {r α M : ℝ} (hr1 : 2⁻¹ ≤ r) (hr2 : r ≤ 2)
    (hα : |α| ≤ M) : r ^ α ≤ (2 : ℝ) ^ M := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1; have hα' := abs_le.1 hα
  rcases le_total 0 α with h0 | h0
  · exact (Real.rpow_le_rpow hrpos.le hr2 h0).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'.2)
  · calc r ^ α ≤ (2⁻¹ : ℝ) ^ α := Real.rpow_le_rpow_of_nonpos (by norm_num) hr1 h0
      _ = (2 : ℝ) ^ (-α) := by rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      _ ≤ (2 : ℝ) ^ M := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma rpow_shift_le (c y α M : ℝ) (hc : 2 * |c| ≤ |y|) (hy : 2 ≤ |y|) (hα : |α| ≤ M) :
    1 ≤ |c - y| ∧ |c - y| ^ α ≤ (2 : ℝ) ^ M * |y| ^ α := by
  have hy0 : 0 < |y| := by linarith
  have h1 : |y| - |c| ≤ |c - y| := (abs_sub_abs_le_abs_sub y c).trans_eq (abs_sub_comm y c)
  have h2 : |c - y| ≤ |c| + |y| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le c (-y)
  have hcy_nn : 0 ≤ |c - y| := abs_nonneg _
  refine ⟨by linarith, ?_⟩
  rw [show |c - y| = |c - y| / |y| * |y| from (div_mul_cancel₀ _ hy0.ne').symm,
    Real.mul_rpow (div_nonneg hcy_nn hy0.le) hy0.le]
  exact mul_le_mul_of_nonneg_right (rpow_le_two_pow_of_abs_le
    ((le_div_iff₀ hy0).2 (by linarith)) ((div_le_iff₀ hy0).2 (by linarith)) hα) (by positivity)

/-- Vertical-strip Stirling decay for `gammaQuotient a b` on `x ∈ [x₀, x₁]` (TeX L836). -/
theorem exists_vertical_strip_gammaQuotient_decay (a b : ℂ) (x₀ x₁ : ℝ) :
    ∃ C > 0, ∃ Y > 0, ∀ x ∈ Icc x₀ x₁, ∀ y : ℝ, Y ≤ |y| →
      ‖gammaQuotient a b ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * |y| ^ (x - 1 / 2 + a.re - b.re) * Real.exp (-Real.pi * |y| / 2) := by
  rcases lt_or_ge x₁ x₀ with hlt | _
  · exact ⟨1, one_pos, 1, one_pos, fun _ hx ↦ absurd (hx.1.trans hx.2) (not_le.mpr hlt)⟩
  obtain ⟨_, u₀, _, _, hG₀⟩ := Complex.exists_vertical_strip_Gamma_bounds x₀ x₁
  obtain ⟨_, u₁, _, _, hG₁⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (a.re - x₁) (a.re - x₀)
  obtain ⟨l₂, _, hl₂, _, hG₂⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (b.re - x₁) (b.re - x₀)
  set Y : ℝ := max 2 (2 * |a.im| + 2 * |b.im| + 2); set Mx : ℝ := max |x₀| |x₁|
  set M : ℝ := |a.re| + |b.re| + Mx + 1
  set C : ℝ := (u₀ * u₁ / l₂) * (2 : ℝ) ^ (2 * M) * Real.exp (Real.pi / 2 * |b.im - a.im|)
  refine ⟨C, by positivity, Y, by positivity, fun x hx y hy ↦ ?_⟩
  have hy2 : 2 ≤ |y| := (le_max_left 2 _).trans hy
  have hY' : 2 * |a.im| + 2 * |b.im| + 2 ≤ |y| := (le_max_right 2 _).trans hy
  have hx_abs : |x| ≤ Mx := abs_le.2 ⟨by linarith [neg_abs_le x₀, le_max_left |x₀| |x₁|, hx.1],
    by linarith [le_abs_self x₁, le_max_right |x₀| |x₁|, hx.2]⟩
  have hα₁ : |a.re - x - 1 / 2| ≤ M := (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    (by dsimp only [M]; norm_num; linarith [hx_abs, abs_nonneg b.re]))
  have hα₂ : |-(b.re - x - 1 / 2)| ≤ M := by
    rw [abs_neg]; exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
      (by dsimp only [M]; norm_num; linarith [hx_abs, abs_nonneg a.re]))
  set y₁ : ℝ := a.im - y; set y₂ : ℝ := b.im - y
  obtain ⟨hy₁1, hp₁⟩ := rpow_shift_le a.im y (a.re - x - 1 / 2) M
    (by linarith [abs_nonneg b.im]) hy2 hα₁
  obtain ⟨hy₂1, hp₂'⟩ := rpow_shift_le b.im y (-(b.re - x - 1 / 2)) M
    (by linarith [abs_nonneg a.im]) hy2 hα₂
  have hy₀_pos : 0 < |y| := by linarith
  have hy₂_pos : 0 < |y₂| := by linarith
  have hp₂ : (|y₂| ^ (b.re - x - 1 / 2))⁻¹ ≤ (2 : ℝ) ^ M * |y| ^ (-(b.re - x - 1 / 2)) := by
    rwa [← Real.rpow_neg hy₂_pos.le]
  have hb₀ := (hG₀ x hx y (by linarith)).2
  have hb₁ := (hG₁ (a.re - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y₁ hy₁1).2
  have hb₂ := (hG₂ (b.re - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y₂ hy₂1).1
  have has : a - ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((a.re - x : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I := by apply Complex.ext <;> simp [y₁]
  have hbs : b - ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((b.re - x : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I := by apply Complex.ext <;> simp [y₂]
  have hexp_ratio : Real.exp (-Real.pi * |y₁| / 2) / Real.exp (-Real.pi * |y₂| / 2) ≤
      Real.exp (Real.pi / 2 * |b.im - a.im|) := by
    rw [← Real.exp_sub, show -Real.pi * |y₁| / 2 - -Real.pi * |y₂| / 2 =
      Real.pi / 2 * (|y₂| - |y₁|) by ring]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa [y₁, y₂, show y₂ - y₁ = b.im - a.im by ring] using abs_sub_abs_le_abs_sub y₂ y₁
  have hpow_comb : |y| ^ (x - 1 / 2) * |y| ^ (a.re - x - 1 / 2) * |y| ^ (-(b.re - x - 1 / 2)) =
      |y| ^ (x - 1 / 2 + a.re - b.re) := by
    rw [← Real.rpow_add hy₀_pos, ← Real.rpow_add hy₀_pos]; congr 1; ring
  have h2pow : (2 : ℝ) ^ M * (2 : ℝ) ^ M = (2 : ℝ) ^ (2 * M) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_mul]
  rw [gammaQuotient_apply, norm_div, norm_mul, has, hbs]
  calc ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
        ‖Complex.Gamma (((a.re - x : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)‖ /
        ‖Complex.Gamma (((b.re - x : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I)‖
      ≤ (u₀ * |y| ^ (x - 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
          (u₁ * |y₁| ^ (a.re - x - 1 / 2) * Real.exp (-Real.pi * |y₁| / 2)) /
          (l₂ * |y₂| ^ (b.re - x - 1 / 2) * Real.exp (-Real.pi * |y₂| / 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul hb₀ hb₁ (norm_nonneg _) (by positivity))
          (mul_pos (mul_pos hl₂ (Real.rpow_pos_of_pos hy₂_pos _)) (Real.exp_pos _)) hb₂
    _ = (u₀ * u₁ / l₂) *
          (|y| ^ (x - 1 / 2) * |y₁| ^ (a.re - x - 1 / 2) * (|y₂| ^ (b.re - x - 1 / 2))⁻¹) *
          (Real.exp (-Real.pi * |y₁| / 2) / Real.exp (-Real.pi * |y₂| / 2)) *
          Real.exp (-Real.pi * |y| / 2) := by ring
    _ ≤ (u₀ * u₁ / l₂) * (|y| ^ (x - 1 / 2) * ((2 : ℝ) ^ M * |y| ^ (a.re - x - 1 / 2)) *
          ((2 : ℝ) ^ M * |y| ^ (-(b.re - x - 1 / 2)))) *
          Real.exp (Real.pi / 2 * |b.im - a.im|) * Real.exp (-Real.pi * |y| / 2) := by gcongr
    _ = C * |y| ^ (x - 1 / 2 + a.re - b.re) * Real.exp (-Real.pi * |y| / 2) := by
        dsimp only [C]; rw [← h2pow, ← hpow_comb]; ring

private lemma rpow_mul_exp_neg_mul_le (α : ℝ) {c : ℝ} (hc : 0 < c) {X : ℝ} (hX : 1 ≤ X) :
    X ^ α * Real.exp (-c * X) ≤ c⁻¹ ^ (Nat.ceil α) * ((Nat.ceil α).factorial : ℝ) := by
  set N : ℕ := Nat.ceil α
  have h1 : X ^ α ≤ X ^ N :=
    (Real.rpow_natCast X N).symm ▸ Real.rpow_le_rpow_of_exponent_le hX (Nat.le_ceil α)
  have h2 := Real.pow_div_factorial_le_exp (c * X) (mul_nonneg hc.le (by linarith)) N
  have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
  have h3 : X ^ N * Real.exp (-c * X) ≤ c⁻¹ ^ N * (N.factorial : ℝ) := by
    rw [show -c * X = -(c * X) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    calc X ^ N = c⁻¹ ^ N * (N.factorial : ℝ) * ((c * X) ^ N / (N.factorial : ℝ)) := by
          rw [mul_pow, inv_pow]; field_simp [hc.ne', hfac.ne']
      _ ≤ c⁻¹ ^ N * (N.factorial : ℝ) * Real.exp (c * X) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3

/-- `gammaQuotient a b` satisfies `SatisfiesPLCondition` on every vertical strip
$\Omega_{x_0, x_1}$ whose boundary lines avoid $-(n : \mathbb{R})$ and $\mathrm{Re}\,a + n$. -/
theorem satisfiesPLCondition_gammaQuotient {a b : ℂ} {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (hneg : ∀ n : ℕ, x₀ ≠ -(n : ℝ) ∧ x₁ ≠ -(n : ℝ))
    (hpos : ∀ n : ℕ, x₀ ≠ a.re + n ∧ x₁ ≠ a.re + n) :
    SatisfiesPLCondition (gammaQuotient a b) x₀ x₁ where
  hab := hx; meromorphicOn := meromorphicOn_gammaQuotient a b _
  continuousOn_boundary s hs := (analyticAt_gammaQuotient_of_ne
    (fun n h ↦ by
      have hre := congrArg Complex.re h; simp only [Complex.neg_re, Complex.natCast_re] at hre
      rcases hs with rfl | rfl <;> [exact (hneg n).1 hre; exact (hneg n).2 hre])
    (fun n h ↦ by
      have hre := congrArg Complex.re h; simp only [Complex.add_re, Complex.natCast_re] at hre
      rcases hs with rfl | rfl <;>
        [exact (hpos n).1 hre; exact (hpos n).2 hre])).continuousAt.continuousWithinAt
  exists_bound := by
    obtain ⟨C, hC, Y₀, _, hbd⟩ := exists_vertical_strip_gammaQuotient_decay a b x₀ x₁
    set Y : ℝ := max Y₀ 1; set α : ℝ := max (x₁ - 1 / 2 + a.re - b.re) 0
    set M : ℝ := (Real.pi / 2)⁻¹ ^ (Nat.ceil α) * ((Nat.ceil α).factorial : ℝ)
    set A : ℝ := C * M + 1; set K : ℝ := Real.pi / (2 * |x₁ - x₀|)
    have hd : 0 < |x₁ - x₀| := abs_pos.mpr (sub_ne_zero.mpr hx.ne')
    refine ⟨A, by positivity, 1, one_pos, Y, by positivity, K, by positivity,
      div_lt_div_of_pos_left Real.pi_pos hd (by linarith), fun x hx' y hy ↦ ?_⟩
    have hy1 : 1 ≤ |y| := (le_max_right Y₀ 1).trans hy
    have htail : |y| ^ α * Real.exp (-Real.pi * |y| / 2) ≤ M := by
      simpa only [show -(Real.pi / 2) * |y| = -Real.pi * |y| / 2 by ring] using
        rpow_mul_exp_neg_mul_le α (by positivity : 0 < Real.pi / 2) hy1
    have hrpow : |y| ^ (x - 1 / 2 + a.re - b.re) ≤ |y| ^ α := Real.rpow_le_rpow_of_exponent_le
      hy1 ((by linarith [hx'.2] : x - 1 / 2 + a.re - b.re ≤ x₁ - 1 / 2 + a.re - b.re).trans
        (le_max_left _ _))
    calc ‖gammaQuotient a b ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * (|y| ^ (x - 1 / 2 + a.re - b.re) * Real.exp (-Real.pi * |y| / 2)) := by
          simpa only [mul_assoc] using hbd x ⟨hx'.1.le, hx'.2.le⟩ y ((le_max_left Y₀ 1).trans hy)
      _ ≤ C * (|y| ^ α * Real.exp (-Real.pi * |y| / 2)) := by gcongr
      _ ≤ C * M := mul_le_mul_of_nonneg_left htail hC.le
      _ ≤ A * Real.exp (1 * Real.exp (K * |y|)) :=
          (le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (mul_nonneg zero_le_one (Real.exp_pos _).le))).trans'
            (by dsimp [A]; linarith)

/-! ### 4. Simple Poles and Residues (`ex:gamma`, L839–846) -/

private lemma exists_analyticAt_Gamma_neg_nat (n : ℕ) :
    ∃ g₀ : ℂ → ℂ, AnalyticAt ℂ g₀ (-(n : ℂ)) ∧
      g₀ (-(n : ℂ)) = (-1 : ℂ) ^ n / (n.factorial : ℂ) ∧
      Complex.Gamma =ᶠ[𝓝[≠] (-(n : ℂ))] fun w ↦ (w - -(n : ℂ))⁻¹ * g₀ w := by
  let q : ℂ → ℂ := fun w ↦ (Complex.Gamma w)⁻¹; let h : ℂ → ℂ := dslope q (-(n : ℂ))
  have hh_val : h (-(n : ℂ)) = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
    dsimp only [h, q]; rw [dslope_same, (Complex.hasDerivAt_inv_Gamma_neg_nat n).deriv]
  have hh_ne : h (-(n : ℂ)) ≠ 0 := by
    rw [hh_val]; exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr n.factorial_pos.ne')
  refine ⟨fun w ↦ (h w)⁻¹, ((Complex.differentiable_one_div_Gamma.analyticAt _).dslope _).inv hh_ne,
    by dsimp only; rw [hh_val, mul_inv, ← div_eq_mul_inv, ← inv_pow, inv_neg, inv_one],
    Eventually.of_forall fun w ↦ ?_⟩
  have hsub : (w - -(n : ℂ)) * h w = q w := by
    simpa [smul_eq_mul] using sub_smul_dslope_of_zero
      (by simp [q, Complex.Gamma_neg_nat_eq_zero] : q (-(n : ℂ)) = 0) w
  dsimp only; rw [← inv_inv (Complex.Gamma w), show (Complex.Gamma w)⁻¹ = q w from rfl, ← hsub,
    mul_inv, mul_comm]

/-- Local simple-pole factorization of `gammaQuotient a b` near `-n`. -/
theorem gammaQuotient_near_neg_nat {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-(n : ℂ)) ∧ g (-(n : ℂ)) = gammaLeftCoeff a b n ∧
      g (-(n : ℂ)) ≠ 0 ∧
      gammaQuotient a b =ᶠ[𝓝[≠] (-(n : ℂ))] fun s ↦ (s - -(n : ℂ))⁻¹ * g s := by
  obtain ⟨g₀, hg₀_an, hg₀_val, hg₀_eq⟩ := exists_analyticAt_Gamma_neg_nat n
  let g : ℂ → ℂ := fun s ↦ g₀ s * (Complex.Gamma (a - s) * (Complex.Gamma (b - s))⁻¹)
  have ha_an : AnalyticAt ℂ (fun s ↦ Complex.Gamma (a - s)) (-(n : ℂ)) :=
    (Complex.analyticAt_Gamma fun k hk ↦ add_nat_ne_zero_of_re_pos (z := a + n)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]) k
      (by rw [sub_neg_eq_add] at hk; linear_combination hk)).comp
        (analyticAt_const.sub analyticAt_id)
  have hb_an : AnalyticAt ℂ (fun s ↦ (Complex.Gamma (b - s))⁻¹) (-(n : ℂ)) :=
    (Complex.differentiable_one_div_Gamma.analyticAt _).comp (analyticAt_const.sub analyticAt_id)
  have hg_val : g (-(n : ℂ)) = gammaLeftCoeff a b n := by
    simp [g, hg₀_val, gammaLeftCoeff_apply, sub_neg_eq_add, div_eq_mul_inv]
  refine ⟨g, hg₀_an.fun_mul (ha_an.fun_mul hb_an), hg_val, ?_, ?_⟩
  · rw [hg_val, gammaLeftCoeff_apply]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr n.factorial_pos.ne'))
      (div_ne_zero (re_pos_Gamma_ne_zero (by simp; linarith))
        (re_pos_Gamma_ne_zero (by simp; linarith)))
  · filter_upwards [hg₀_eq] with s hs; rw [gammaQuotient_apply, hs, div_eq_mul_inv]; simp [g]; ring

/-- Local simple-pole factorization of `gammaQuotient a b` near `a + n`. -/
theorem gammaQuotient_near_add_nat {a b : ℂ} (ha : 0 < a.re) (n : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (a + n) ∧ g (a + n) = gammaRightCoeff a b n ∧
      gammaQuotient a b =ᶠ[𝓝[≠] (a + n)] fun s ↦ (s - (a + n))⁻¹ * g s := by
  obtain ⟨g₀, hg₀_an, hg₀_val, hg₀_eq⟩ := exists_analyticAt_Gamma_neg_nat n
  let g : ℂ → ℂ := fun s ↦ -g₀ (a - s) * (Complex.Gamma s * (Complex.Gamma (b - s))⁻¹)
  have hcont : Tendsto (fun s : ℂ ↦ a - s) (𝓝 (a + n)) (𝓝 (-(n : ℂ))) := by
    have hc : ContinuousAt (fun s : ℂ ↦ a - s) (a + n) := (continuous_sub_left a).continuousAt
    simpa [show a - (a + (n : ℂ)) = -(n : ℂ) by ring] using hc.tendsto
  have hmap : Tendsto (fun s : ℂ ↦ a - s) (𝓝[≠] (a + n)) (𝓝[≠] (-(n : ℂ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs h ↦
        hs (Set.mem_singleton_iff.mpr (by rw [Set.mem_singleton_iff] at h; linear_combination -h)))⟩
  have h1 : AnalyticAt ℂ (fun s ↦ -g₀ (a - s)) (a + n) :=
    ((by rwa [show a - (a + n) = -(n : ℂ) by ring] : AnalyticAt ℂ g₀ (a - (a + n))).comp
      (analyticAt_const.sub analyticAt_id)).neg
  have h2 : AnalyticAt ℂ Complex.Gamma (a + n) := Complex.analyticAt_Gamma fun k hk ↦
    add_nat_ne_zero_of_re_pos ha (n + k) (by push_cast; linear_combination hk)
  have h3 : AnalyticAt ℂ (fun s ↦ (Complex.Gamma (b - s))⁻¹) (a + n) :=
    (Complex.differentiable_one_div_Gamma.analyticAt _).comp (analyticAt_const.sub analyticAt_id)
  refine ⟨g, h1.fun_mul (h2.fun_mul h3), ?_, ?_⟩
  · simp only [g, show a - (a + n) = -(n : ℂ) by ring, hg₀_val, gammaRightCoeff_apply,
      pow_succ, div_eq_mul_inv, sub_add_eq_sub_sub]; ring
  · filter_upwards [hmap.eventually hg₀_eq] with s hs
    have hsub : (a - s) - -(n : ℂ) = -(s - (a + n)) := by ring
    rw [gammaQuotient_apply, hs, hsub, inv_neg, div_eq_mul_inv]; simp only [g]; ring

private lemma isPole_one_of_nhdsNE {f g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hg_ne : g z₀ ≠ 0) (hfg : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀)⁻¹ * g z) :
    Complex.IsPoleOfOrderAt f z₀ 1 ∧ TauCeti.Contour.residue f z₀ = g z₀ := by
  have hfg' : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ (-1 : ℤ) • g z := by
    simpa only [zpow_neg_one, smul_eq_mul] using hfg
  have hmer := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, g, hg, hfg'⟩
  refine ⟨⟨one_pos, hmer, (meromorphicOrderAt_eq_int_iff hmer).mpr ⟨g, hg, hg_ne, hfg'⟩⟩, ?_⟩
  simpa using TauCeti.Contour.residue_eq_of_order_lt_zero (by norm_num : (-1 : ℤ) < 0) hg hg_ne hfg'

/-- Principal-part Laurent decomposition near a simple pole `(s - z₀)⁻¹ * g s`. -/
theorem laurent_of_nhdsNE_inv_mul {f g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hfg : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀)⁻¹ * g z) :
    AnalyticAt ℂ (dslope g z₀) z₀ ∧
      f =ᶠ[𝓝[≠] z₀] fun s ↦ dslope g z₀ s + ∑ k ∈ Finset.Icc 1 1, g z₀ / (s - z₀) ^ k := by
  refine ⟨hg.dslope z₀, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with s hs hsne
  have hsub : s - z₀ ≠ 0 := sub_ne_zero.mpr hsne
  have hd : (s - z₀) * dslope g z₀ s = g s - g z₀ := by
    simpa [smul_eq_mul] using sub_smul_dslope g z₀ s
  rw [Finset.Icc_self, Finset.sum_singleton, pow_one, hs]
  calc (s - z₀)⁻¹ * g s = (s - z₀)⁻¹ * ((s - z₀) * dslope g z₀ s + g z₀) := by
        rw [hd, sub_add_cancel]
    _ = dslope g z₀ s + g z₀ / (s - z₀) := by field_simp [hsub]

/-- Simple pole classification of `gammaQuotient a b` at $s = -n$ ($n \in \mathbb{N}$). -/
theorem isPoleOfOrderAt_gammaQuotient_neg_nat {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) :
    Complex.IsPoleOfOrderAt (gammaQuotient a b) (-(n : ℂ)) 1 := by
  obtain ⟨_, hg_an, _, hg_ne, hfg⟩ := gammaQuotient_near_neg_nat ha hb n
  exact (isPole_one_of_nhdsNE hg_an hg_ne hfg).1

/-- Residue of `gammaQuotient a b` at the simple pole $s = -n$: equals `gammaLeftCoeff a b n`. -/
theorem residue_gammaQuotient_neg_nat {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) :
    TauCeti.Contour.residue (gammaQuotient a b) (-(n : ℂ)) = gammaLeftCoeff a b n := by
  obtain ⟨_, hg_an, hg_val, hg_ne, hfg⟩ := gammaQuotient_near_neg_nat ha hb n
  exact (isPole_one_of_nhdsNE hg_an hg_ne hfg).2.trans hg_val

private lemma gammaRightCoeff_ne_zero {a b : ℂ} (ha : 0 < a.re)
    (hab : ∀ k : ℤ, a - b ≠ k) (n : ℕ) : gammaRightCoeff a b n ≠ 0 := by
  have hGb : Complex.Gamma (b - a - n) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦
    hab ((m : ℤ) - n) (by push_cast; linear_combination -hm)
  rw [gammaRightCoeff_apply]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr n.factorial_pos.ne'))
    (div_ne_zero (re_pos_Gamma_ne_zero (by simp; linarith)) hGb)

/-- Simple pole classification of `gammaQuotient a b` at $s = a + n$ ($n \in \mathbb{N}$) when
$a - b \notin \mathbb{Z}$. -/
theorem isPoleOfOrderAt_gammaQuotient_add_nat {a b : ℂ} (ha : 0 < a.re)
    (hab : ∀ k : ℤ, a - b ≠ k) (n : ℕ) :
    Complex.IsPoleOfOrderAt (gammaQuotient a b) (a + n) 1 := by
  obtain ⟨_, hg_an, hg_val, hfg⟩ := gammaQuotient_near_add_nat ha n
  exact (isPole_one_of_nhdsNE hg_an (hg_val ▸ gammaRightCoeff_ne_zero ha hab n) hfg).1

/-- Residue of `gammaQuotient a b` at the simple pole $s = a + n$ when $a - b \notin \mathbb{Z}$:
equals `gammaRightCoeff a b n`. -/
theorem residue_gammaQuotient_add_nat {a b : ℂ} (ha : 0 < a.re)
    (hab : ∀ k : ℤ, a - b ≠ k) (n : ℕ) :
    TauCeti.Contour.residue (gammaQuotient a b) (a + n) = gammaRightCoeff a b n := by
  obtain ⟨_, hg_an, hg_val, hfg⟩ := gammaQuotient_near_add_nat ha n
  exact (isPole_one_of_nhdsNE hg_an (hg_val ▸ gammaRightCoeff_ne_zero ha hab n) hfg).2.trans hg_val


end Papers.arxiv_2604_04162
