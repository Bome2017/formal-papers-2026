module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "Critical phase
   transitions in minimum-energy configurations for the exponential kernel family $e^{-|x-y|^q}$
   on the unit interval", arXiv:2603.28179, https://arxiv.org/abs/2603.28179. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2603_28179.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Gap-Simplex Convexity Dichotomy, KKT Conditions, Collision-Free Regime, and Point Gradient

Sharp convexity characterization, Karush–Kuhn–Tucker optimality conditions, collision exclusion
below the threshold $q = 1$, exact threshold clustering, and closed-form coordinate gradients for
the discrete exponential pair energy $E_{k,q}(x) = \sum_{i < j} e^{-|x_j - x_i|^q}$ on $[0, 1]$,
proved under standard Lean axioms:

- Strict convexity of $d \mapsto e^{-d^q}$ on $[0, \infty)$ and convexity of `gapEnergy k q` on the
  nonnegative orthant and standard gap simplex for $0 < q \le 1$, refutation of convexity of
  `expKernel q` on $[0, \infty)$ for every $q > 1$ and of `gapEnergy k q` on $\Delta_{k-1}$ for
  every $k \ge 3$ and $q > 1$ (including an explicit midpoint counterexample at $k = 3, q = 2$),
  giving the exact equivalence `convexOn_gapEnergy_iff`, together with existence of midpoint- and
  reversal-symmetric global minimizers whenever $0 < q \le 1$.
- Gap-variable force `gapForce` and Karush–Kuhn–Tucker necessary multiplier conditions on the gap
  simplex and on ordered unit configurations for $q \ge 1$, KKT sufficiency at the threshold
  $q = 1$, uniqueness of the midpoint configuration $(0, 1/2, 1)$ at $k = 3$ for $0 < q \le 1$, and
  exact global optimality of the endpoint-clustered configuration $(0, 0, 1/2, 1, 1)$ at
  $k = 5, q = 1$ with vanishing boundary gaps.
- Collision-free strict monotonicity ($0 = x_0 < x_1 < \cdots < x_{k-1} = 1$, equivalently all
  adjacent gaps strictly positive) for every global minimizer when $k \ge 2$ and $0 < q < 1$,
  including the $q = 1/2$ specialization.
- Closed-form coordinate partial derivative `pointPartialDeriv` of `pointEnergy k q` along single-
  coordinate updates (for arbitrary $q \in \mathbb{R}$ on strictly monotone configurations, and for
  $q > 1$ on arbitrary monotone configurations including collisions) and its interior identity as
  the difference of neighboring gap forces, implying vanishing interior point gradient across active
  gap blocks.

## Main declarations

- `Papers.arxiv_2603_28179.convexOn_expKernel`,
  `Papers.arxiv_2603_28179.strictConvexOn_expKernel`,
  `Papers.arxiv_2603_28179.not_convexOn_expKernel_of_one_lt`,
  `Papers.arxiv_2603_28179.convexOn_gapEnergy_nonneg`,
  `Papers.arxiv_2603_28179.convexOn_gapEnergy`,
  `Papers.arxiv_2603_28179.not_convexOn_gapEnergy_three_two`,
  `Papers.arxiv_2603_28179.not_convexOn_gapEnergy_of_one_lt`,
  `Papers.arxiv_2603_28179.convexOn_gapEnergy_iff`.
- `Papers.arxiv_2603_28179.exists_symmetric_isMinOn_gapEnergy`,
  `Papers.arxiv_2603_28179.exists_symmetric_isMinOn_pointEnergy`.
- `Papers.arxiv_2603_28179.gapForce`,
  `Papers.arxiv_2603_28179.exists_kkt_multiplier_of_isMinOn_gapEnergy`,
  `Papers.arxiv_2603_28179.exists_kkt_multiplier_of_isMinOn_pointEnergy`,
  `Papers.arxiv_2603_28179.isMinOn_gapEnergy_one_of_kkt`,
  `Papers.arxiv_2603_28179.unique_minimizer_three_of_le_one`,
  `Papers.arxiv_2603_28179.isMinOn_five_one_clustered`.
- `Papers.arxiv_2603_28179.gaps_pos_of_isMinOn_gapEnergy_of_lt_one`,
  `Papers.arxiv_2603_28179.strictMono_of_isMinOn_pointEnergy_of_lt_one`,
  `Papers.arxiv_2603_28179.strictMono_of_isMinOn_pointEnergy_half`.
- `Papers.arxiv_2603_28179.pointPartialDeriv`,
  `Papers.arxiv_2603_28179.hasDerivAt_pointEnergy_update_of_strictMono`,
  `Papers.arxiv_2603_28179.hasDerivAt_pointEnergy_update_of_one_lt`,
  `Papers.arxiv_2603_28179.pointPartialDeriv_eq_sub_gapForce`,
  `Papers.arxiv_2603_28179.pointPartialDeriv_eq_zero_of_active_gaps`.

## Source correspondence

Read against `main_emmerich_critical_transitions_arxiv.tex`
(`arXiv:2603.28179v2`):
- Section 2, Lemma 2.2, Remark 2.3, and midpoint-reflection averaging (Eq. (2),
  lines 130–153): `convexOn_expKernel`, `strictConvexOn_expKernel`,
  `not_convexOn_expKernel_of_one_lt`, `convexOn_gapEnergy_nonneg`, `convexOn_gapEnergy`,
  `not_convexOn_gapEnergy_three_two`, `not_convexOn_gapEnergy_of_one_lt`, `convexOn_gapEnergy_iff`,
  `exists_symmetric_isMinOn_gapEnergy`, `exists_symmetric_isMinOn_pointEnergy`.
- Section 2, Lemma 2.4 (KKT condition, lines 155–173): `gapForce`,
  `exists_kkt_multiplier_of_isMinOn_gapEnergy`, `exists_kkt_multiplier_of_isMinOn_pointEnergy`,
  `isMinOn_gapEnergy_one_of_kkt`.
- Section 3, Proposition 3.1 and Remark 3.2 (Eq. (1), lines 175–212), and
  Section 7.1 (line 520): `gaps_pos_of_isMinOn_gapEnergy_of_lt_one`,
  `strictMono_of_isMinOn_pointEnergy_of_lt_one`, `strictMono_of_isMinOn_pointEnergy_half`.
- Section 4 and Section 7.1–7.2 exact small-$k$ minimizers and $q = 1$ boundary clustering
  (lines 230–244, 532, 558–560): `unique_minimizer_three_of_le_one`,
  `isMinOn_five_one_clustered`.
- Section 8, closed-form coordinate gradient and active-gap KKT balance (lines 606–663):
  `pointPartialDeriv`, `hasDerivAt_pointEnergy_update_of_strictMono`,
  `hasDerivAt_pointEnergy_update_of_one_lt`, `pointPartialDeriv_eq_sub_gapForce`,
  `pointPartialDeriv_eq_zero_of_active_gaps`.

## Formalization notes

- **Section 2, Lemma 2.2 and Remark 2.3 (`arXiv:2603.28179v2`, lines 130–143)**: Lemma 2.2 states
  that $\mathcal{E}_{k,q}$ is convex on $\Delta_{k-1}$ for $q \ge 1$ by composing the convex
  increasing map $t \mapsto t^q$ with the convex decreasing map $u \mapsto e^{-u}$, and Remark 2.3
  states that $t \mapsto e^{-t^q}$ is not convex on $[0, \infty)$ for $0 < q < 1$. Because a convex
  *decreasing* outer map preserves convexity when composed with a *concave* inner map rather than a
  convex one, the regime is reversed around $q = 1$: $t \mapsto e^{-t^q}$ is strictly convex on
  $[0, \infty)$ and $\mathcal{E}_{k,q}$ is convex on $\Delta_{k-1}$ for $0 < q \le 1$
  (`strictConvexOn_expKernel`, `convexOn_gapEnergy`), whereas for every $q > 1$ the kernel
  $t \mapsto e^{-t^q}$ fails to be convex near $0$ (`not_convexOn_expKernel_of_one_lt`) and for
  every $k \ge 3$ and $q > 1$ the gap energy fails to be convex on $\Delta_{k-1}$
  (`not_convexOn_gapEnergy_of_one_lt`, `not_convexOn_gapEnergy_three_two`). At the threshold
  $q = 1$, convexity holds as stated.
-/

public section

namespace Papers.arxiv_2603_28179

open Set Finset Filter Convexity

/-! ### 1. Convexity dichotomy on the half-line and gap simplex, and symmetry averaging -/

private lemma hasDerivAt_expKernel_comp_of_one_le {q : ℝ} (hq : 1 ≤ q) {u : ℝ → ℝ} {u' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ expKernel q (u t))
      (-(q * (u t₀) ^ (q - 1) * expKernel q (u t₀)) * u') t₀ := by
  have hrpow : HasDerivAt (fun t ↦ (u t) ^ q) (q * (u t₀) ^ (q - 1) * u') t₀ :=
    (Real.hasDerivAt_rpow_const (Or.inr hq)).comp t₀ hu
  have hexp :
      HasDerivAt (fun t ↦ Real.exp (-((u t) ^ q)))
        (Real.exp (-((u t₀) ^ q)) * -(q * (u t₀) ^ (q - 1) * u')) t₀ :=
    (Real.hasDerivAt_exp _).comp t₀ hrpow.fun_neg
  have hfun : (fun t ↦ Real.exp (-((u t) ^ q))) = fun t ↦ expKernel q (u t) :=
    funext fun t ↦ (expKernel_apply q (u t)).symm
  have hval :
      Real.exp (-((u t₀) ^ q)) * -(q * (u t₀) ^ (q - 1) * u') =
        -(q * (u t₀) ^ (q - 1) * expKernel q (u t₀)) * u' := by
    rw [expKernel_apply]
    ring
  rwa [hfun, hval] at hexp

private def shiftGap {n : ℕ} (g : Fin n → ℝ) (r s : Fin n) (ε : ℝ) : Fin n → ℝ :=
  fun u ↦ g u + (if u = r then ε else 0) - (if u = s then ε else 0)

private lemma shiftGap_zero {n : ℕ} (g : Fin n → ℝ) (r s : Fin n) :
    shiftGap g r s 0 = g := by
  ext u
  simp [shiftGap]

private lemma shiftGap_mem_stdSimplex {n : ℕ} {g : Fin n → ℝ}
    (hg : g ∈ Set.range fun t : StdSimplex ℝ (Fin n) ↦ ⇑t.weights) {r s : Fin n} (hrs : r ≠ s)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεs : ε ≤ g s) :
    shiftGap g r s ε ∈ Set.range fun t : StdSimplex ℝ (Fin n) ↦ ⇑t.weights := by
  obtain ⟨hg0, hsum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hg
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [shiftGap]
    by_cases hur : u = r
    · subst hur
      simp only [↓reduceIte, hrs, sub_zero]
      linarith [hg0 u]
    · by_cases hus : u = s
      · subst hus
        simp only [hur, ↓reduceIte, add_zero]
        linarith
      · simp only [hur, hus, ↓reduceIte, add_zero, sub_zero]
        exact hg0 u
  · simp only [shiftGap, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hsum]
    ring

private lemma sum_shiftGap {n : ℕ} (F : Finset (Fin n)) (g : Fin n → ℝ) (r s : Fin n) (ε : ℝ) :
    ∑ u ∈ F, shiftGap g r s ε u =
      (∑ u ∈ F, g u) + (if r ∈ F then ε else 0) - (if s ∈ F then ε else 0) := by
  simp only [shiftGap, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- For $0 < q \le 1$, the exponential kernel $d \mapsto \exp(-d^q)$ is strictly convex on
$[0, \infty)$. -/
theorem strictConvexOn_expKernel {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    StrictConvexOn ℝ (Set.Ici 0) (expKernel q) := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ q) :=
    Real.concaveOn_rpow hq0.le hq1
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, expKernel_apply]
  have hrpow_le : a * x ^ q + b * y ^ q ≤ (a * x + b * y) ^ q :=
    hconc.2 hx hy ha.le hb.le hab
  have hstep1 :
      Real.exp (-((a * x + b * y) ^ q)) ≤ Real.exp (a * -(x ^ q) + b * -(y ^ q)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hne : -(x ^ q) ≠ -(y ^ q) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ne_of_gt (neg_lt_neg (Real.rpow_lt_rpow hx hlt hq0))
    · exact ne_of_lt (neg_lt_neg (Real.rpow_lt_rpow hy hgt hq0))
  exact lt_of_le_of_lt hstep1 (strictConvexOn_exp.2 trivial trivial hne ha hb hab)

/-- For $0 < q \le 1$, the exponential kernel $d \mapsto \exp(-d^q)$ is convex on $[0, \infty)$. -/
theorem convexOn_expKernel {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ConvexOn ℝ (Set.Ici 0) (expKernel q) :=
  (strictConvexOn_expKernel hq0 hq1).convexOn

/-- For $q > 1$, the exponential kernel $d \mapsto \exp(-d^q)$ is not convex on $[0, \infty)$. -/
theorem not_convexOn_expKernel_of_one_lt {q : ℝ} (hq : 1 < q) :
    ¬ ConvexOn ℝ (Set.Ici 0) (expKernel q) := by
  intro hconv
  have hq0 : 0 < q := by linarith
  let φ : ℝ → ℝ := fun t ↦ expKernel q t - ((1 - t) + t * Real.exp (-1))
  have hmax : IsLocalMaxOn φ (Set.Ici 0) 0 := by
    have hmem : Set.Ico (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩
    filter_upwards [hmem] with t ht
    have hseg := hconv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, expKernel_zero hq0, expKernel_one] at hseg
    change φ t ≤ φ 0
    simp only [φ, expKernel_zero hq0, sub_zero]
    linarith
  have hd_ker : HasDerivAt (expKernel q) 0 0 := by
    have h := hasDerivAt_expKernel_comp_of_one_le hq.le (hasDerivAt_id (0 : ℝ))
    have h0 : (0 : ℝ) ^ (q - 1) = 0 := Real.zero_rpow (by linarith)
    simpa only [id_eq, h0, mul_zero, zero_mul, neg_zero] using h
  have hd_lin : HasDerivAt (fun t : ℝ ↦ (1 - t) + t * Real.exp (-1)) (-1 + Real.exp (-1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
      HasDerivAt.const_sub 1 (hasDerivAt_id (0 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-1)) (Real.exp (-1)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (-1))
    exact h1.fun_add h2
  have hdφ : HasDerivWithinAt φ (1 - Real.exp (-1)) (Set.Ici 0) 0 := by
    have h := (hd_ker.fun_sub hd_lin).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    have hval : (0 : ℝ) - (-1 + Real.exp (-1)) = 1 - Real.exp (-1) := by ring
    rwa [hval] at h
  have hle : 1 - Real.exp (-1) ≤ 0 := hmax.hasDerivWithinAt_Ici_nonpos hdφ
  have hlt : Real.exp (-1) < 1 := by simp
  linarith

/-- For every $k$ and $0 < q \le 1$, `gapEnergy k q` is convex on the nonnegative orthant
$\{g : \mathrm{Fin}\,(k - 1) \to \mathbb{R} \mid \forall r,\, 0 \le g_r\}$. -/
theorem convexOn_gapEnergy_nonneg (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ConvexOn ℝ {g : Fin (k - 1) → ℝ | ∀ r, 0 ≤ g r} (gapEnergy k q) := by
  refine ⟨?_, fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦ ?_⟩
  · intro g₁ hg₁ g₂ hg₂ a b ha hb _ r
    exact add_nonneg (mul_nonneg ha (hg₁ r)) (mul_nonneg hb (hg₂ r))
  · simp only [smul_eq_mul, gapEnergy_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsum :
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
            (a • g₁ + b • g₂) r) =
          a * (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g₁ r) +
            b * (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g₂ r) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    simpa only [smul_eq_mul] using (convexOn_expKernel hq0 hq1).2
      (Finset.sum_nonneg fun r _ ↦ hg₁ r)
      (Finset.sum_nonneg fun r _ ↦ hg₂ r) ha hb hab

/-- For every $k$ and $0 < q \le 1$, `gapEnergy k q` is convex on the standard gap simplex. -/
theorem convexOn_gapEnergy (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ConvexOn ℝ (Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights)
      (gapEnergy k q) :=
  (convexOn_gapEnergy_nonneg k hq0 hq1).subset
    (fun _ hg ↦ (StdSimplex.mem_range_toFun_comp_weights_iff.mp hg).1)
    (StdSimplex.convex_range_toFun_comp_weights ℝ (Fin (k - 1)))

/-- Concrete three-point Gaussian ($k = 3, q = 2$) midpoint counterexample: `gapEnergy 3 2` is not
convex on the standard gap simplex $\Delta_2$, failing along the midpoint
$\frac{1}{2}(0, 1) + \frac{1}{2}(1, 0) = (\frac{1}{2}, \frac{1}{2})$. -/
theorem not_convexOn_gapEnergy_three_two :
    ¬ ConvexOn ℝ (Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights)
      (gapEnergy 3 2) := by
  intro hconv
  let g₀ : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let g₁ : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let gm : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  have hg₀ : g₀ ∈ Set.range fun s : StdSimplex ℝ (Fin 2) ↦ ⇑s.weights := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun r ↦ ?_, by simp [g₀, Fin.sum_univ_two]⟩
    fin_cases r <;> simp [g₀]
  have hg₁ : g₁ ∈ Set.range fun s : StdSimplex ℝ (Fin 2) ↦ ⇑s.weights := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun r ↦ ?_, by simp [g₁, Fin.sum_univ_two]⟩
    fin_cases r <;> simp [g₁]
  have hmid : (1 / 2 : ℝ) • g₀ + (1 / 2 : ℝ) • g₁ = gm := by
    ext r
    fin_cases r <;> simp [g₀, g₁, gm]
  have hineq := hconv.2 hg₀ hg₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hineq
  simp only [smul_eq_mul] at hineq
  have eval_gap : ∀ a b : ℝ,
      gapEnergy 3 2 ![a, b] =
        expKernel 2 a + expKernel 2 (a + b) + expKernel 2 b := by
    intro a b
    rw [gapEnergy_apply, Fin.sum_univ_three]
    have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext j; fin_cases j <;> simp
    have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by ext j; fin_cases j <;> simp
    have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext j; fin_cases j <;> simp
    have hF01 : Finset.univ.filter (fun r : Fin 2 ↦ (0 : ℕ) ≤ r.1 ∧ r.1 < 1) = {0} := by
      ext r; fin_cases r <;> simp
    have hF02 : Finset.univ.filter (fun r : Fin 2 ↦ (0 : ℕ) ≤ r.1 ∧ r.1 < 2) = Finset.univ := by
      ext r; fin_cases r <;> simp
    have hF12 : Finset.univ.filter (fun r : Fin 2 ↦ (1 : ℕ) ≤ r.1 ∧ r.1 < 2) = {1} := by
      ext r; fin_cases r <;> simp
    rw [hI0, hI1, hI2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
      Finset.sum_empty]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hF01, hF02, hF12, Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hval₀ : gapEnergy 3 2 g₀ = 1 + 2 * Real.exp (-1) := by
    rw [eval_gap, expKernel_zero two_pos, zero_add, expKernel_one]; ring
  have hval₁ : gapEnergy 3 2 g₁ = 1 + 2 * Real.exp (-1) := by
    rw [eval_gap, expKernel_zero two_pos, add_zero, expKernel_one]; ring
  have hvalm : gapEnergy 3 2 gm = 2 * Real.exp (-(1 / 4)) + Real.exp (-1) := by
    rw [eval_gap, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, expKernel_one, expKernel_apply]
    norm_num
    ring
  rw [hvalm, hval₀, hval₁] at hineq
  have hquarter : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hexp1 : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

/-- For every $k \ge 3$ and $q > 1$, `gapEnergy k q` is not convex on the standard gap simplex
$\Delta_{k-1}$. -/
theorem not_convexOn_gapEnergy_of_one_lt {k : ℕ} (hk : 3 ≤ k) {q : ℝ} (hq : 1 < q) :
    ¬ ConvexOn ℝ (Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights)
      (gapEnergy k q) := by
  intro hconv
  let r₁ : Fin (k - 1) := ⟨0, by omega⟩
  let g₁ : Fin (k - 1) → ℝ := Pi.single r₁ 1
  let g₀ : Fin (k - 1) → ℝ := reverseGaps g₁
  have hg₁ : g₁ ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun r ↦ ?_, by simp [g₁]⟩
    by_cases hr : r = r₁ <;> simp [g₁, hr]
  have hg₀ : g₀ ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights :=
    reverseGaps_mem_stdSimplex hg₁
  have hg₀_eq : ∀ r : Fin (k - 1), g₀ r = if r.1 = k - 2 then 1 else 0 := by
    intro r
    dsimp only [g₀]
    rw [reverseGaps_apply]
    by_cases hr : Fin.rev r = r₁
    · have hval : r.1 = k - 2 := by
        have h := congrArg Fin.val hr
        simp only [Fin.val_rev, r₁] at h
        omega
      simp [g₁, hr, hval]
    · have hval : r.1 ≠ k - 2 := fun h ↦ hr (by ext; simp only [Fin.val_rev, r₁]; omega)
      simp [g₁, hr, hval]
  let φ : ℝ → ℝ := fun t ↦ gapEnergy k q ((1 - t) • g₀ + t • g₁)
  have hmax : IsLocalMaxOn φ (Set.Ici 0) 0 := by
    have hmem : Set.Ico (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩
    filter_upwards [hmem] with t ht
    have hseg := hconv.2 hg₀ hg₁ (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hseg
    change φ t ≤ φ 0
    have h0 : φ 0 = gapEnergy k q g₀ := by simp [φ]
    rw [h0]
    calc
      φ t ≤ (1 - t) * gapEnergy k q g₀ + t * gapEnergy k q g₁ := hseg
      _ = (1 - t) * gapEnergy k q g₀ + t * gapEnergy k q g₀ := by
        rw [gapEnergy_reverseGaps q g₁]
      _ = gapEnergy k q g₀ := by ring
  let derivTerm : Fin k → Fin k → ℝ := fun i j ↦
    -(q *
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g₀ r) ^ (q - 1) *
        expKernel q
          (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g₀ r)) *
      (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), (g₁ r - g₀ r))
  have hdφ : HasDerivAt φ (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, derivTerm i j) 0 := by
    have hfun : φ = fun t ↦ ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        expKernel q
          (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
            ((1 - t) * g₀ r + t * g₁ r)) := by
      ext t; simp [φ, gapEnergy_apply]
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt
        (fun t : ℝ ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
          ((1 - t) * g₀ r + t * g₁ r))
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
          (g₁ r - g₀ r)) 0 := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * g₀ r) (-1 * g₀ r) 0 :=
        (HasDerivAt.const_sub 1 (hasDerivAt_id (0 : ℝ))).mul_const (g₀ r)
      have h2 : HasDerivAt (fun t : ℝ ↦ t * g₁ r) (1 * g₁ r) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (g₁ r)
      have hadd := h1.fun_add h2
      have hval : -1 * g₀ r + 1 * g₁ r = g₁ r - g₀ r := by ring
      rwa [hval] at hadd
    simpa only [derivTerm, sub_zero, one_mul, zero_mul, add_zero] using
      hasDerivAt_expKernel_comp_of_one_le hq.le hlin
  have hsum_g₀ : ∀ (i j : Fin k),
      (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g₀ r) =
        if i.1 ≤ k - 2 ∧ k - 2 < j.1 then 1 else 0 := by
    intro i j
    let rlast : Fin (k - 1) := ⟨k - 2, by omega⟩
    by_cases hcond : i.1 ≤ k - 2 ∧ k - 2 < j.1
    · simp only [hcond, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single rlast]
      · simp [hg₀_eq, rlast]
      · intro r _ hne
        have hval : r.1 ≠ k - 2 := fun hv ↦ hne (Fin.ext hv)
        simp [hg₀_eq, hval]
      · intro hnotmem
        exact absurd (by simp [rlast, hcond]) hnotmem
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hval : r.1 ≠ k - 2 := by omega
      simp [hg₀_eq, hval]
  have hsum_g₁ : ∀ (i j : Fin k),
      (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g₁ r) =
        if i.1 = 0 ∧ 0 < j.1 then 1 else 0 := by
    intro i j
    by_cases hcond : i.1 = 0 ∧ 0 < j.1
    · simp only [hcond, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single r₁]
      · simp [g₁]
      · intro r _ hne
        simp [g₁, hne]
      · intro hnotmem
        exact absurd (by simp [r₁, hcond.2]) hnotmem
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hne : r ≠ r₁ := fun heq ↦ by
        have hv : r.1 = 0 := by simpa [r₁] using congrArg Fin.val heq
        omega
      simp [g₁, hne]
  have hterm_eval : ∀ (i j : Fin k),
      derivTerm i j =
        if 0 < i.1 ∧ i.1 ≤ k - 2 ∧ k - 2 < j.1 then q * Real.exp (-1) else 0 := by
    intro i j
    dsimp only [derivTerm]
    rw [hsum_g₀, Finset.sum_sub_distrib, hsum_g₁, hsum_g₀]
    have h0 : (0 : ℝ) ^ (q - 1) = 0 := Real.zero_rpow (by linarith)
    split_ifs <;> simp only [Real.one_rpow, expKernel_one, h0] <;> try omega
    all_goals ring
  have hpos : 0 < ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, derivTerm i j := by
    let i₁ : Fin k := ⟨1, by omega⟩
    let j₁ : Fin k := ⟨k - 1, by omega⟩
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) ⟨i₁, Finset.mem_univ _, ?_⟩
    · rw [hterm_eval]
      split_ifs
      · exact mul_nonneg (by linarith) (Real.exp_pos _).le
      · exact le_rfl
    · refine Finset.sum_pos' (fun j _ ↦ ?_)
        ⟨j₁, Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by omega)), ?_⟩
      · rw [hterm_eval]
        split_ifs
        · exact mul_nonneg (by linarith) (Real.exp_pos _).le
        · exact le_rfl
      · have hc : 0 < i₁.1 ∧ i₁.1 ≤ k - 2 ∧ k - 2 < j₁.1 := by simp only [i₁, j₁]; omega
        rw [hterm_eval]
        simp only [hc, and_self, ↓reduceIte]
        exact mul_pos (by linarith) (Real.exp_pos _)
  linarith [hmax.hasDerivWithinAt_Ici_nonpos hdφ.hasDerivWithinAt]

/-- Sharp convexity threshold on the standard gap simplex: for $k \ge 3$ and $q > 0$,
`gapEnergy k q` is convex on $\Delta_{k-1}$ if and only if $q \le 1$. -/
theorem convexOn_gapEnergy_iff {k : ℕ} (hk : 3 ≤ k) {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ (Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights)
      (gapEnergy k q) ↔ q ≤ 1 :=
  ⟨fun h ↦ le_of_not_gt fun hq1 ↦ not_convexOn_gapEnergy_of_one_lt hk hq1 h,
    convexOn_gapEnergy k hq⟩

/-- For $k \ge 2$ and $0 < q \le 1$, convexity and reversal invariance guarantee the existence of
a reversal-symmetric global minimizer of `gapEnergy k q` on the standard gap simplex. -/
theorem exists_symmetric_isMinOn_gapEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ g ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights),
      reverseGaps g = g ∧
      IsMinOn (gapEnergy k q)
        (Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) g := by
  obtain ⟨g₀, hg₀, hmin⟩ := exists_isMinOn_gapEnergy hk hq0
  let g : Fin (k - 1) → ℝ := (1 / 2 : ℝ) • g₀ + (1 / 2 : ℝ) • reverseGaps g₀
  have hrev_mem : reverseGaps g₀ ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights :=
    reverseGaps_mem_stdSimplex hg₀
  have hg_mem : g ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights :=
    (StdSimplex.convex_range_toFun_comp_weights ℝ (Fin (k - 1))) hg₀ hrev_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hsym : reverseGaps g = g := by
    ext r
    simp only [g, reverseGaps_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.rev_rev]
    ring
  have hg_le : gapEnergy k q g ≤ gapEnergy k q g₀ := by
    calc
      gapEnergy k q g ≤
          (1 / 2 : ℝ) * gapEnergy k q g₀ + (1 / 2 : ℝ) * gapEnergy k q (reverseGaps g₀) := by
        simpa only [smul_eq_mul] using
          (convexOn_gapEnergy k hq0 hq1).2 hg₀ hrev_mem (by norm_num) (by norm_num) (by norm_num)
      _ = gapEnergy k q g₀ := by
        rw [gapEnergy_reverseGaps]
        ring
  exact ⟨g, hg_mem, hsym, fun _ hh ↦ le_trans hg_le (hmin hh)⟩

/-- For $k \ge 2$ and $0 < q \le 1$, there exists a midpoint-reflection-symmetric global minimizer
of `pointEnergy k q` on `orderedUnitConfigs k`. -/
theorem exists_symmetric_isMinOn_pointEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ x ∈ orderedUnitConfigs k,
      reversePointConfig x = x ∧ IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x := by
  obtain ⟨g, hg, hsym, hmin⟩ := exists_symmetric_isMinOn_gapEnergy hk hq0 hq1
  have hsum : ∑ r, g r = 1 := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hg).2
  refine ⟨pointsOfGaps g, pointsOfGaps_mem_orderedUnitConfigs hg, ?_,
    (isMinOn_pointEnergy_pointsOfGaps_iff_isMinOn_gapEnergy hk hq0 hg).mpr hmin⟩
  rw [← pointsOfGaps_reverseGaps hsum, hsym]

/-! ### 2. Karush–Kuhn–Tucker conditions and exact threshold minimizers -/

/-- Negative gap partial derivative (total pairwise repulsive force across the $r$-th gap):
$\sum_{i \le r < j} q (x_j - x_i)^{q - 1} \exp(-(x_j - x_i)^q)$. -/
noncomputable def gapForce (k : ℕ) (q : ℝ) (x : Fin k → ℝ) (r : Fin (k - 1)) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
    if i.1 ≤ r.1 ∧ r.1 < j.1 then q * (x j - x i) ^ (q - 1) * expKernel q (x j - x i) else 0

/-- Unapplied definitional equality for `gapForce`. -/
theorem gapForce_def (k : ℕ) (q : ℝ) (x : Fin k → ℝ) :
    gapForce k q x = fun r ↦
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        if i.1 ≤ r.1 ∧ r.1 < j.1 then
          q * (x j - x i) ^ (q - 1) * expKernel q (x j - x i)
        else 0 :=
  (rfl)

@[simp]
theorem gapForce_apply (k : ℕ) (q : ℝ) (x : Fin k → ℝ) (r : Fin (k - 1)) :
    gapForce k q x r =
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        if i.1 ≤ r.1 ∧ r.1 < j.1 then
          q * (x j - x i) ^ (q - 1) * expKernel q (x j - x i)
        else 0 :=
  (rfl)

/-- Karush–Kuhn–Tucker necessary optimality condition on the standard gap simplex: for $q \ge 1$
and any global minimizer $g$ of `gapEnergy k q` on $\Delta_{k-1}$, there exists $\lambda \in
\mathbb{R}$ such that `gapForce k q (pointsOfGaps g) r` equals $\lambda$ on every active gap
($g_r > 0$) and is at most $\lambda$ on every collapsed gap ($g_r = 0$). -/
theorem exists_kkt_multiplier_of_isMinOn_gapEnergy {k : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {g : Fin (k - 1) → ℝ}
    (hg : g ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights)
    (hmin : IsMinOn (gapEnergy k q)
      (Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) g) :
    ∃ lam : ℝ, ∀ r : Fin (k - 1),
      (0 < g r → gapForce k q (pointsOfGaps g) r = lam) ∧
      (g r = 0 → gapForce k q (pointsOfGaps g) r ≤ lam) := by
  by_cases hk : k ≤ 1
  · refine ⟨0, fun r ↦ ?_⟩
    have hr := r.isLt
    omega
  · obtain ⟨_, hsum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hg
    have hex_pos : ∃ s₀ : Fin (k - 1), 0 < g s₀ := by
      by_contra! hle
      have h0 : ∑ r, g r ≤ 0 := Finset.sum_nonpos fun r _ ↦ hle r
      linarith
    obtain ⟨s₀, hs₀⟩ := hex_pos
    have hpair : ∀ r s : Fin (k - 1), 0 < g s →
        gapForce k q (pointsOfGaps g) r ≤ gapForce k q (pointsOfGaps g) s := by
      intro r s hgs
      by_cases hrs : r = s
      · subst hrs
        exact le_rfl
      · have hloc : IsLocalMinOn (fun ε ↦ gapEnergy k q (shiftGap g r s ε)) (Set.Ici 0) 0 := by
          have hmem : Set.Ico (0 : ℝ) (g s) ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
            mem_nhdsWithin.mpr ⟨Set.Iio (g s), isOpen_Iio, hgs, fun _ hε ↦ ⟨hε.2, hε.1⟩⟩
          filter_upwards [hmem] with ε hε
          change gapEnergy k q (shiftGap g r s 0) ≤ gapEnergy k q (shiftGap g r s ε)
          rw [shiftGap_zero]
          exact hmin (shiftGap_mem_stdSimplex hg hrs hε.1 hε.2.le)
        let x := pointsOfGaps (k := k) g
        have hd : HasDerivAt (fun ε ↦ gapEnergy k q (shiftGap g r s ε))
            (-gapForce k q x r + gapForce k q x s) 0 := by
          have hfun : (fun ε ↦ gapEnergy k q (shiftGap g r s ε)) = fun ε ↦
              ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
                expKernel q
                  (∑ u ∈ Finset.univ.filter (fun u : Fin (k - 1) ↦ i.1 ≤ u.1 ∧ u.1 < j.1),
                    shiftGap g r s ε u) := by
            ext ε
            rw [gapEnergy_apply]
          rw [hfun, gapForce_apply, gapForce_apply, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          refine HasDerivAt.fun_sum fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine HasDerivAt.fun_sum fun j hj ↦ ?_
          have hij : i < j := Finset.mem_Ioi.mp hj
          let F := Finset.univ.filter (fun u : Fin (k - 1) ↦ i.1 ≤ u.1 ∧ u.1 < j.1)
          have hlin : HasDerivAt (fun ε : ℝ ↦ ∑ u ∈ F, shiftGap g r s ε u)
              ((if r ∈ F then (1 : ℝ) else 0) - (if s ∈ F then (1 : ℝ) else 0)) 0 := by
            have hrew : (fun ε : ℝ ↦ ∑ u ∈ F, shiftGap g r s ε u) = fun ε ↦
                (∑ u ∈ F, g u) + (if r ∈ F then ε else 0) - (if s ∈ F then ε else 0) :=
              funext fun ε ↦ sum_shiftGap F g r s ε
            rw [hrew]
            have h1 : HasDerivAt (fun ε : ℝ ↦ (∑ u ∈ F, g u) + if r ∈ F then ε else 0)
                (if r ∈ F then (1 : ℝ) else 0) 0 := by
              by_cases hrF : r ∈ F
              · simp only [hrF, ↓reduceIte]
                exact (hasDerivAt_id (0 : ℝ)).const_add _
              · simp [hrF, hasDerivAt_const]
            have h2 : HasDerivAt (fun ε : ℝ ↦ if s ∈ F then ε else 0)
                (if s ∈ F then (1 : ℝ) else 0) 0 := by
              by_cases hsF : s ∈ F
              · simp only [hsF, ↓reduceIte]
                exact hasDerivAt_id (0 : ℝ)
              · simp [hsF, hasDerivAt_const]
            exact h1.fun_sub h2
          have hcomp := hasDerivAt_expKernel_comp_of_one_le hq hlin
          have h0 : ∑ u ∈ F, shiftGap g r s 0 u = x j - x i := by
            rw [shiftGap_zero]
            exact (pointsOfGaps_sub_pointsOfGaps g hij.le).symm
          rw [h0] at hcomp
          have hval :
              -(q * (x j - x i) ^ (q - 1) * expKernel q (x j - x i)) *
                  ((if r ∈ F then (1 : ℝ) else 0) - (if s ∈ F then (1 : ℝ) else 0)) =
                -(if i.1 ≤ r.1 ∧ r.1 < j.1 then
                    q * (x j - x i) ^ (q - 1) * expKernel q (x j - x i) else 0) +
                  (if i.1 ≤ s.1 ∧ s.1 < j.1 then
                    q * (x j - x i) ^ (q - 1) * expKernel q (x j - x i) else 0) := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> ring
          rwa [hval] at hcomp
        linarith [hloc.hasDerivWithinAt_Ici_nonneg hd.hasDerivWithinAt]
    refine ⟨gapForce k q (pointsOfGaps g) s₀, fun r ↦ ⟨fun hgr ↦ ?_, fun _ ↦ hpair r s₀ hs₀⟩⟩
    exact le_antisymm (hpair r s₀ hs₀) (hpair s₀ r hgr)

/-- Karush–Kuhn–Tucker necessary optimality condition for ordered unit-interval point
configurations: for $k \ge 2$, $q \ge 1$, and any global minimizer $x$ of `pointEnergy k q` on
`orderedUnitConfigs k`, there exists $\lambda \in \mathbb{R}$ such that `gapForce k q x r = \lambda`
whenever `gapsOf x r > 0` and `gapForce k q x r \le \lambda` whenever `gapsOf x r = 0`. -/
theorem exists_kkt_multiplier_of_isMinOn_pointEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 1 ≤ q)
    {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) :
    ∃ lam : ℝ, ∀ r : Fin (k - 1),
      (0 < gapsOf x r → gapForce k q x r = lam) ∧
      (gapsOf x r = 0 → gapForce k q x r ≤ lam) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hx0, _⟩ := full_span_of_isMinOn_pointEnergy hk hq0 hx hmin
  have hg_mem := gapsOf_mem_stdSimplex_of_isMinOn_pointEnergy hk hq0 hx hmin
  have hg_min := isMinOn_gapEnergy_gapsOf_of_isMinOn_pointEnergy hx hmin
  obtain ⟨lam, hlam⟩ := exists_kkt_multiplier_of_isMinOn_gapEnergy hq hg_mem hg_min
  rw [pointsOfGaps_gapsOf (by omega) hx0] at hlam
  exact ⟨lam, hlam⟩

/-- Karush–Kuhn–Tucker sufficiency at the threshold $q = 1$: if $g \in \Delta_{k-1}$ admits a
multiplier $\lambda$ equal to `gapForce k 1 (pointsOfGaps g) r` on active gaps and dominating it on
collapsed gaps, then $g$ globally minimizes `gapEnergy k 1` on $\Delta_{k-1}$. -/
theorem isMinOn_gapEnergy_one_of_kkt {k : ℕ} {g : Fin (k - 1) → ℝ}
    (hg : g ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights)
    (hkkt : ∃ lam : ℝ, ∀ r : Fin (k - 1),
      (0 < g r → gapForce k 1 (pointsOfGaps g) r = lam) ∧
      (g r = 0 → gapForce k 1 (pointsOfGaps g) r ≤ lam)) :
    IsMinOn (gapEnergy k 1)
      (Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) g := by
  obtain ⟨lam, hlam⟩ := hkkt
  obtain ⟨hg0, hg_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hg
  intro h hh
  change gapEnergy k 1 g ≤ gapEnergy k 1 h
  obtain ⟨hh0, hh_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hh
  have htang : ∀ u v : ℝ, -expKernel 1 u * (v - u) ≤ expKernel 1 v - expKernel 1 u := by
    intro u v
    simp only [expKernel_apply, Real.rpow_one]
    have hexp := Real.add_one_le_exp (-(v - u))
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-u)).le
    have hadd : Real.exp (-u) * Real.exp (-(v - u)) = Real.exp (-v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hpair_bound :
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        (-expKernel 1 (pointsOfGaps g j - pointsOfGaps g i) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
            (h r - g r)) ≤
        gapEnergy k 1 h - gapEnergy k 1 g := by
    have hrhs :
        gapEnergy k 1 h - gapEnergy k 1 g =
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
            (expKernel 1
                (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), h r) -
              expKernel 1
                (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g r)) := by
      rw [gapEnergy_apply, gapEnergy_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
    rw [hrhs]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    rw [pointsOfGaps_sub_pointsOfGaps g hij.le, Finset.sum_sub_distrib]
    exact htang _ _
  have hswap :
      -∑ r : Fin (k - 1), gapForce k 1 (pointsOfGaps g) r * (h r - g r) =
        ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
          (-expKernel 1 (pointsOfGaps g j - pointsOfGaps g i) *
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
              (h r - g r)) := by
    simp only [gapForce_apply, sub_self, Real.rpow_zero, one_mul, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib]
    have hstep1 :
        ∑ r : Fin (k - 1), -(∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
            (if i.1 ≤ r.1 ∧ r.1 < j.1 then
                expKernel 1 (pointsOfGaps g j - pointsOfGaps g i) else 0) * (h r - g r)) =
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, ∑ r : Fin (k - 1),
            (if i.1 ≤ r.1 ∧ r.1 < j.1 then
                -(expKernel 1 (pointsOfGaps g j - pointsOfGaps g i) * (h r - g r)) else 0) := by
      simp_rw [← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    rw [hstep1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  have hkkt_sum :
      ∑ r : Fin (k - 1), gapForce k 1 (pointsOfGaps g) r * (h r - g r) ≤ 0 := by
    calc
      ∑ r : Fin (k - 1), gapForce k 1 (pointsOfGaps g) r * (h r - g r) ≤
          ∑ r : Fin (k - 1), lam * (h r - g r) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rcases eq_or_lt_of_le (hg0 r) with hr0 | hrpos
        · rw [← hr0, sub_zero]
          exact mul_le_mul_of_nonneg_right ((hlam r).2 hr0.symm) (hh0 r)
        · rw [(hlam r).1 hrpos]
      _ = lam * (∑ r, h r - ∑ r, g r) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by rw [hh_sum, hg_sum, sub_self, mul_zero]
  linarith

/-- For $k = 3$ and every $0 < q \le 1$, the symmetric midpoint configuration $(0, 1/2, 1)$ is the
unique global minimizer of `pointEnergy 3 q` on `orderedUnitConfigs 3`. -/
theorem unique_minimizer_three_of_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ![(0 : ℝ), 1 / 2, 1] ∈ orderedUnitConfigs 3 ∧
      IsMinOn (pointEnergy 3 q) (orderedUnitConfigs 3) ![(0 : ℝ), 1 / 2, 1] ∧
      ∀ x ∈ orderedUnitConfigs 3,
        IsMinOn (pointEnergy 3 q) (orderedUnitConfigs 3) x → x = ![(0 : ℝ), 1 / 2, 1] := by
  let xm : Fin 3 → ℝ := ![(0 : ℝ), 1 / 2, 1]
  have hxm_mono : Monotone xm := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [xm] at hij ⊢; norm_num
  have hmem : xm ∈ orderedUnitConfigs 3 := by
    rw [mem_orderedUnitConfigs_iff]
    refine ⟨hxm_mono, fun i ↦ ?_⟩
    fin_cases i <;> simp [xm]; norm_num
  have eval_pt : ∀ x : Fin 3 → ℝ, Monotone x →
      pointEnergy 3 q x =
        expKernel q (x 1 - x 0) + expKernel q (x 2 - x 0) + expKernel q (x 2 - x 1) := by
    intro x hx
    rw [pointEnergy_of_monotone hx, Fin.sum_univ_three]
    have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext j; fin_cases j <;> simp
    have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by ext j; fin_cases j <;> simp
    have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext j; fin_cases j <;> simp
    rw [hI0, hI1, hI2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
      Finset.sum_empty]
    ring
  have hstrict : ∀ x ∈ orderedUnitConfigs 3, x ≠ xm →
      pointEnergy 3 q xm < pointEnergy 3 q x := by
    intro x hx hne
    obtain ⟨hx_mono, hx_box⟩ := mem_orderedUnitConfigs_iff.mp hx
    have hd0 : 0 ≤ x 1 - x 0 := sub_nonneg.mpr (hx_mono (by decide))
    have hd1 : 0 ≤ x 2 - x 1 := sub_nonneg.mpr (hx_mono (by decide))
    have hd2 : 0 ≤ x 2 - x 0 := sub_nonneg.mpr (hx_mono (by decide))
    have hx0_ge : 0 ≤ x 0 := (hx_box 0).1
    have hx2_le : x 2 ≤ 1 := (hx_box 2).2
    have hd2_le : x 2 - x 0 ≤ 1 := by linarith
    have hmid_le : (1 / 2 : ℝ) * (x 1 - x 0) + (1 / 2 : ℝ) * (x 2 - x 1) ≤ 1 / 2 := by linarith
    have hmid_nonneg : 0 ≤ (1 / 2 : ℝ) * (x 1 - x 0) + (1 / 2 : ℝ) * (x 2 - x 1) := by linarith
    have hker_mid :
        expKernel q (1 / 2) ≤
          expKernel q ((1 / 2 : ℝ) * (x 1 - x 0) + (1 / 2 : ℝ) * (x 2 - x 1)) :=
      antitoneOn_expKernel hq0 hmid_nonneg (by norm_num) hmid_le
    have hconv_pair :
        expKernel q ((1 / 2 : ℝ) * (x 1 - x 0) + (1 / 2 : ℝ) * (x 2 - x 1)) ≤
          (1 / 2 : ℝ) * expKernel q (x 1 - x 0) + (1 / 2 : ℝ) * expKernel q (x 2 - x 1) := by
      simpa only [smul_eq_mul] using
        (convexOn_expKernel hq0 hq1).2 hd0 hd1 (by norm_num) (by norm_num) (by norm_num)
    have hker_end : expKernel q 1 ≤ expKernel q (x 2 - x 0) :=
      antitoneOn_expKernel hq0 hd2 (by norm_num) hd2_le
    have hxm_val : pointEnergy 3 q xm = 2 * expKernel q (1 / 2) + expKernel q 1 := by
      rw [eval_pt xm hxm_mono]
      simp only [xm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
      ring
    rw [hxm_val, eval_pt x hx_mono]
    rcases lt_or_eq_of_le hd2_le with hd2_lt | hd2_eq
    · linarith [strictAntiOn_expKernel hq0 hd2 (by norm_num) hd2_lt]
    · have hx0 : x 0 = 0 := by linarith
      have hx2 : x 2 = 1 := by linarith
      have hx1_ne : x 1 ≠ 1 / 2 :=
        fun hx1 ↦ hne (by ext i; fin_cases i <;> simp [xm, hx0, hx1, hx2])
      have hgap_ne : x 1 - x 0 ≠ x 2 - x 1 := by rw [hx0, hx2]; intro h; apply hx1_ne; linarith
      have hstrict_pair :
          expKernel q ((1 / 2 : ℝ) * (x 1 - x 0) + (1 / 2 : ℝ) * (x 2 - x 1)) <
            (1 / 2 : ℝ) * expKernel q (x 1 - x 0) + (1 / 2 : ℝ) * expKernel q (x 2 - x 1) := by
        simpa only [smul_eq_mul] using (strictConvexOn_expKernel hq0 hq1).2 hd0 hd1 hgap_ne
          (by norm_num) (by norm_num) (by norm_num)
      linarith
  have hmin : IsMinOn (pointEnergy 3 q) (orderedUnitConfigs 3) xm := by
    intro x hx
    change pointEnergy 3 q xm ≤ pointEnergy 3 q x
    by_cases hxe : x = xm
    · subst hxe
      exact le_rfl
    · exact (hstrict x hx hxe).le
  refine ⟨hmem, hmin, fun x hx hxmin ↦ ?_⟩
  by_contra hne
  exact (not_lt_of_ge (hxmin hmem)) (hstrict x hx hne)

/-- Exact boundary-clustered global minimizer at the threshold $q = 1$ for $k = 5$: the
configuration $(0, 0, 1/2, 1, 1)$ belongs to `orderedUnitConfigs 5`, globally minimizes
`pointEnergy 5 1` on `orderedUnitConfigs 5`, and has vanishing boundary gaps $g_0 = 0$ and
$g_3 = 0$. -/
theorem isMinOn_five_one_clustered :
    ![(0 : ℝ), 0, 1 / 2, 1, 1] ∈ orderedUnitConfigs 5 ∧
      IsMinOn (pointEnergy 5 1) (orderedUnitConfigs 5) ![(0 : ℝ), 0, 1 / 2, 1, 1] ∧
      gapsOf ![(0 : ℝ), 0, 1 / 2, 1, 1] 0 = 0 ∧
      gapsOf ![(0 : ℝ), 0, 1 / 2, 1, 1] 3 = 0 := by
  let xc : Fin 5 → ℝ := ![(0 : ℝ), 0, 1 / 2, 1, 1]
  let gc : Fin 4 → ℝ := ![(0 : ℝ), 1 / 2, 1 / 2, 0]
  have hgc_mem : gc ∈ Set.range fun s : StdSimplex ℝ (Fin 4) ↦ ⇑s.weights := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun r ↦ ?_, by simp only [gc, Fin.sum_univ_four]; norm_num⟩
    fin_cases r <;> norm_num [gc]
  have hpts : pointsOfGaps (k := 5) gc = xc := by
    ext i
    rw [pointsOfGaps_apply, Finset.sum_filter, Fin.sum_univ_four]
    fin_cases i <;> norm_num [gc, xc]
  have hfactor : ∀ r : Fin 4,
      gapForce 5 1 xc r =
        (∑ i : Fin 5, if i.1 ≤ r.1 then Real.exp (xc i) else 0) *
          (∑ j : Fin 5, if r.1 < j.1 then Real.exp (-xc j) else 0) := by
    intro r
    rw [gapForce_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hlhs :
        (∑ j ∈ Finset.Ioi i,
            if i.1 ≤ r.1 ∧ r.1 < j.1 then
              1 * (xc j - xc i) ^ ((1 : ℝ) - 1) * expKernel 1 (xc j - xc i)
            else 0) =
          ∑ j : Fin 5,
            (if i < j then
              if i.1 ≤ r.1 ∧ r.1 < j.1 then
                1 * (xc j - xc i) ^ ((1 : ℝ) - 1) * expKernel 1 (xc j - xc i)
              else 0
            else 0) := by
      have hext : Finset.Ioi i = Finset.univ.filter (fun j : Fin 5 ↦ i < j) := by
        ext j; simp
      rw [hext, Finset.sum_filter]
    rw [hlhs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcond : i.1 ≤ r.1 ∧ r.1 < j.1
    · have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
      simp only [hij, hcond, and_self, ↓reduceIte, sub_self, Real.rpow_zero, one_mul,
        expKernel_apply, Real.rpow_one]
      rw [show -(xc j - xc i) = xc i + -xc j by ring, Real.exp_add]
    · by_cases hi : i.1 ≤ r.1
      · have hj : ¬ r.1 < j.1 := fun hj ↦ hcond ⟨hi, hj⟩
        simp [hj]
      · simp [hi]
  let t := Real.exp (-(1 / 2 : ℝ))
  have ht_def : Real.exp (-(1 / 2 : ℝ)) = t := rfl
  have ht_sq : Real.exp (-1 : ℝ) = t ^ 2 := by
    dsimp only [t]
    rw [sq, ← Real.exp_add]
    congr 1
    norm_num
  have ht_inv : Real.exp (1 / 2 : ℝ) * t = 1 := by
    dsimp only [t]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ht2_inv : Real.exp (1 : ℝ) * t ^ 2 = 1 := by
    rw [← ht_sq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hf0 : gapForce 5 1 xc 0 = 1 + t + 2 * t ^ 2 := by
    rw [hfactor, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, xc,
      show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
    norm_num [Real.exp_zero]
    rw [ht_def, ht_sq]
    ring
  have hf1 : gapForce 5 1 xc 1 = 2 * t + 4 * t ^ 2 := by
    rw [hfactor, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, xc,
      show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
    norm_num [Real.exp_zero]
    rw [ht_def, ht_sq]
    ring
  have hf2 : gapForce 5 1 xc 2 = 2 * t + 4 * t ^ 2 := by
    rw [hfactor, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, xc,
      show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
    norm_num [Real.exp_zero]
    rw [ht_sq]
    calc
      (2 + Real.exp (1 / 2)) * (t ^ 2 + t ^ 2) =
          4 * t ^ 2 + 2 * (Real.exp (1 / 2) * t) * t := by ring
      _ = 2 * t + 4 * t ^ 2 := by rw [ht_inv]; ring
  have hf3 : gapForce 5 1 xc 3 = 1 + t + 2 * t ^ 2 := by
    rw [hfactor, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, xc,
      show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
    norm_num [Real.exp_zero]
    rw [ht_sq]
    calc
      (2 + Real.exp (1 / 2) + Real.exp 1) * t ^ 2 =
          2 * t ^ 2 + (Real.exp (1 / 2) * t) * t + Real.exp 1 * t ^ 2 := by ring
      _ = 1 + t + 2 * t ^ 2 := by rw [ht_inv, ht2_inv]; ring
  have ht_ge : (1 / 2 : ℝ) ≤ t := by
    dsimp only [t]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hle_lam : 1 + t + 2 * t ^ 2 ≤ 2 * t + 4 * t ^ 2 := by
    nlinarith
  have hkkt : ∃ lam : ℝ, ∀ r : Fin 4,
      (0 < gc r → gapForce 5 1 (pointsOfGaps (k := 5) gc) r = lam) ∧
      (gc r = 0 → gapForce 5 1 (pointsOfGaps (k := 5) gc) r ≤ lam) := by
    refine ⟨2 * t + 4 * t ^ 2, fun r ↦ ?_⟩
    rw [hpts]
    fin_cases r
    · change (0 < gc 0 → gapForce 5 1 xc 0 = _) ∧ (gc 0 = 0 → gapForce 5 1 xc 0 ≤ _)
      rw [hf0]; exact ⟨fun h ↦ absurd h (by simp [gc]), fun _ ↦ hle_lam⟩
    · change (0 < gc 1 → gapForce 5 1 xc 1 = _) ∧ (gc 1 = 0 → gapForce 5 1 xc 1 ≤ _)
      rw [hf1]; exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (by simp [gc])⟩
    · change (0 < gc 2 → gapForce 5 1 xc 2 = _) ∧ (gc 2 = 0 → gapForce 5 1 xc 2 ≤ _)
      rw [hf2]; exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (by simp [gc])⟩
    · change (0 < gc 3 → gapForce 5 1 xc 3 = _) ∧ (gc 3 = 0 → gapForce 5 1 xc 3 ≤ _)
      rw [hf3]; exact ⟨fun h ↦ absurd h (by simp [gc]), fun _ ↦ hle_lam⟩
  have hmin_gap := isMinOn_gapEnergy_one_of_kkt (k := 5) hgc_mem hkkt
  have hmin_pt : IsMinOn (pointEnergy 5 1) (orderedUnitConfigs 5) xc := by
    rw [← hpts]
    exact (isMinOn_pointEnergy_pointsOfGaps_iff_isMinOn_gapEnergy (by decide) zero_lt_one
      hgc_mem).mpr hmin_gap
  have hxc_mem : xc ∈ orderedUnitConfigs 5 := by
    rw [← hpts]
    exact pointsOfGaps_mem_orderedUnitConfigs hgc_mem
  exact ⟨hxc_mem, hmin_pt, by simp [gapsOf_apply], by simp [gapsOf_apply]⟩

/-! ### 3. Collision-free strict monotonicity for $0 < q < 1$ -/

private lemma expKernel_sub_le_of_pos_lt_one {q δ d ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hd : δ ≤ d - ε) :
    expKernel q (d - ε) - expKernel q d ≤ δ ^ (q - 1) * ε := by
  have hde_pos : 0 < d - ε := lt_of_lt_of_le hδ hd
  have hd_pos : 0 < d := by linarith
  have ha_nonneg : 0 ≤ (d - ε) ^ q := Real.rpow_nonneg hde_pos.le q
  have hab : (d - ε) ^ q ≤ d ^ q := Real.rpow_le_rpow hde_pos.le (by linarith) hq0.le
  have hexp_diff : expKernel q (d - ε) - expKernel q d ≤ d ^ q - (d - ε) ^ q := by
    rw [expKernel_apply, expKernel_apply]
    have h1 := Real.add_one_le_exp ((d - ε) ^ q - d ^ q)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-((d - ε) ^ q))).le
    have h3 : Real.exp (-((d - ε) ^ q)) * Real.exp ((d - ε) ^ q - d ^ q) =
        Real.exp (-(d ^ q)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : Real.exp (-((d - ε) ^ q)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have h5 : (d ^ q - (d - ε) ^ q) * Real.exp (-((d - ε) ^ q)) ≤ d ^ q - (d - ε) ^ q :=
      mul_le_of_le_one_right (by linarith) h4
    linarith
  have hrpow_anti : ∀ {u v : ℝ}, 0 < u → u ≤ v → v ^ (q - 1) ≤ u ^ (q - 1) := by
    intro u v hu huv
    have hq_neg : q - 1 = -(1 - q) := by ring
    rw [hq_neg, Real.rpow_neg (by linarith), Real.rpow_neg hu.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hu (1 - q))
      (Real.rpow_le_rpow hu.le huv (by linarith))
  have hd_split : d ^ q = d * d ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hd_pos, Real.rpow_one]
  have hde_split : (d - ε) ^ q = (d - ε) * (d - ε) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hde_pos, Real.rpow_one]
  have hstep1 : d * d ^ (q - 1) ≤ d * (d - ε) ^ (q - 1) :=
    mul_le_mul_of_nonneg_left (hrpow_anti hde_pos (by linarith)) hd_pos.le
  have hstep2 : (d - ε) ^ (q - 1) * ε ≤ δ ^ (q - 1) * ε :=
    mul_le_mul_of_nonneg_right (hrpow_anti hδ hd) hε
  linarith

/-- For $k \ge 2$ and $0 < q < 1$, every global minimizer $g$ of `gapEnergy k q` on the standard
gap simplex $\Delta_{k-1}$ has strictly positive coordinates ($g_r > 0$ for all $r$). -/
theorem gaps_pos_of_isMinOn_gapEnergy_of_lt_one {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {g : Fin (k - 1) → ℝ}
    (hg : g ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights)
    (hmin : IsMinOn (gapEnergy k q)
      (Set.range fun s : Convexity.StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) g) :
    ∀ r : Fin (k - 1), 0 < g r := by
  obtain ⟨hg0, hsum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hg
  have huniv_ne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    ⟨⟨0, Nat.sub_pos_of_lt hk⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs_max⟩ := Finset.exists_max_image Finset.univ g huniv_ne
  have hs_pos : 0 < g s := by
    by_contra hle
    have hall : ∀ u : Fin (k - 1), g u ≤ 0 :=
      fun u ↦ le_trans (hs_max u (Finset.mem_univ u)) (not_lt.mp hle)
    have hsum_le : ∑ u, g u ≤ 0 := Finset.sum_nonpos fun u _ ↦ hall u
    linarith
  intro r
  by_contra hr_not_pos
  have hr0 : g r = 0 := le_antisymm (not_lt.mp hr_not_pos) (hg0 r)
  have hrs : r ≠ s := fun heq ↦ by rw [heq] at hr0; linarith
  let δ : ℝ := g s / 2
  have hδ_pos : 0 < δ := half_pos hs_pos
  let C : ℝ := ((k : ℝ) ^ 2 + 1) * δ ^ (q - 1)
  have hC_pos : 0 < C := mul_pos (by positivity) (Real.rpow_pos_of_pos hδ_pos (q - 1))
  let ε : ℝ := min (min (g s / 2) 1) (min ((1 / 2 : ℝ) ^ (1 / q)) ((1 / (4 * C)) ^ (1 / (1 - q))))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min hδ_pos zero_lt_one) (lt_min ?_ ?_)
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · exact Real.rpow_pos_of_pos (div_pos zero_lt_one (by positivity)) _
  have hε_le_half_gs : ε ≤ g s / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεq_le : ε ^ q ≤ 1 / 2 := by
    have hle : ε ≤ (1 / 2 : ℝ) ^ (1 / q) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc
      ε ^ q ≤ ((1 / 2 : ℝ) ^ (1 / q)) ^ q := Real.rpow_le_rpow hε_pos.le hle hq0.le
      _ = (1 / 2 : ℝ) ^ ((1 / q) * q) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = 1 / 2 := by rw [one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hCε_lt : ((k : ℝ) ^ 2 * δ ^ (q - 1)) * ε < (1 / 2) * ε ^ q := by
    have hle : ε ≤ (1 / (4 * C)) ^ (1 / (1 - q)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1mq : 0 < 1 - q := sub_pos.mpr hq1
    have hε1mq : ε ^ (1 - q) ≤ 1 / (4 * C) := by
      calc
        ε ^ (1 - q) ≤ ((1 / (4 * C)) ^ (1 / (1 - q))) ^ (1 - q) :=
          Real.rpow_le_rpow hε_pos.le hle h1mq.le
        _ = (1 / (4 * C)) ^ ((1 / (1 - q)) * (1 - q)) :=
          (Real.rpow_mul (div_nonneg zero_le_one (by positivity)) _ _).symm
        _ = 1 / (4 * C) := by rw [one_div_mul_cancel h1mq.ne', Real.rpow_one]
    have hε_split : ε = ε ^ q * ε ^ (1 - q) := by
      rw [← Real.rpow_add hε_pos, show q + (1 - q) = 1 by ring, Real.rpow_one]
    have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε_pos q
    have hC_ge : (k : ℝ) ^ 2 * δ ^ (q - 1) ≤ C := by
      dsimp only [C]
      nlinarith [Real.rpow_nonneg hδ_pos.le (q - 1)]
    calc
      ((k : ℝ) ^ 2 * δ ^ (q - 1)) * ε ≤ C * ε :=
        mul_le_mul_of_nonneg_right hC_ge hε_pos.le
      _ = ε ^ q * (C * ε ^ (1 - q)) := by
        conv_lhs => rw [hε_split]
        ring
      _ ≤ ε ^ q * (C * (1 / (4 * C))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε1mq hC_pos.le) hεq_pos.le
      _ = (1 / 4) * ε ^ q := by
        have hne : C ≠ 0 := hC_pos.ne'
        field_simp
      _ < (1 / 2) * ε ^ q := by linarith
  let g' : Fin (k - 1) → ℝ := shiftGap g r s ε
  have hg'_mem : g' ∈ Set.range fun t : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑t.weights :=
    shiftGap_mem_stdSimplex hg hrs hε_pos.le (by linarith)
  let i₀ : Fin k := ⟨r.1, by omega⟩
  let j₀ : Fin k := ⟨r.1 + 1, by omega⟩
  have hij₀ : i₀ < j₀ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1)
  let termDiff : Fin k → Fin k → ℝ := fun i j ↦
    expKernel q (∑ u ∈ Finset.univ.filter (fun u : Fin (k - 1) ↦ i.1 ≤ u.1 ∧ u.1 < j.1), g' u) -
      expKernel q (∑ u ∈ Finset.univ.filter (fun u : Fin (k - 1) ↦ i.1 ≤ u.1 ∧ u.1 < j.1), g u)
  have hterm_i₀j₀ : termDiff i₀ j₀ ≤ -(1 / 2) * ε ^ q := by
    have hfilt : Finset.univ.filter (fun u : Fin (k - 1) ↦ i₀.1 ≤ u.1 ∧ u.1 < j₀.1) = {r} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, i₀, j₀]; omega
    dsimp only [termDiff]
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
    have hg'r : g' r = ε := by simp [g', shiftGap, hr0, hrs]
    rw [hg'r, hr0, expKernel_zero hq0]
    have hrem_upper : expKernel q ε - (1 - ε ^ q) ≤ ε ^ (2 * q) :=
      (abs_le.mp (abs_expKernel_sub_one_add_rpow_le hq0 hε_pos.le hε_le_one)).2
    have h2q : ε ^ (2 * q) ≤ (1 / 2) * ε ^ q := by
      rw [show 2 * q = q + q by ring, Real.rpow_add hε_pos]
      exact mul_le_mul_of_nonneg_right hεq_le (Real.rpow_nonneg hε_pos.le q)
    linarith
  have hterm_other : ∀ (i j : Fin k), i < j → ¬ (i = i₀ ∧ j = j₀) →
      termDiff i j ≤ δ ^ (q - 1) * ε := by
    intro i j _ _
    let F := Finset.univ.filter (fun u : Fin (k - 1) ↦ i.1 ≤ u.1 ∧ u.1 < j.1)
    let d := ∑ u ∈ F, g u
    have hd_nonneg : 0 ≤ d := Finset.sum_nonneg fun u _ ↦ hg0 u
    have hbound_nonneg : 0 ≤ δ ^ (q - 1) * ε :=
      mul_nonneg (Real.rpow_nonneg hδ_pos.le (q - 1)) hε_pos.le
    change expKernel q (∑ u ∈ F, shiftGap g r s ε u) - expKernel q d ≤ δ ^ (q - 1) * ε
    rw [sum_shiftGap F g r s ε]
    change expKernel q (d + (if r ∈ F then ε else 0) - (if s ∈ F then ε else 0)) -
      expKernel q d ≤ δ ^ (q - 1) * ε
    by_cases hsF : s ∈ F
    · by_cases hrF : r ∈ F
      · simp only [hrF, hsF, ↓reduceIte, add_sub_cancel_right, sub_self]; exact hbound_nonneg
      · simp only [hrF, hsF, ↓reduceIte, add_zero]
        have hd_ge_gs : g s ≤ d := Finset.single_le_sum (fun u _ ↦ hg0 u) hsF
        have hd_sub_ge : δ ≤ d - ε := by dsimp only [δ]; linarith [hε_le_half_gs]
        exact expKernel_sub_le_of_pos_lt_one hq0 hq1 hδ_pos hε_pos.le hd_sub_ge
    · simp only [hsF, ↓reduceIte, sub_zero]
      have hinc : d ≤ d + if r ∈ F then ε else 0 := by split_ifs <;> linarith [hε_pos]
      linarith [antitoneOn_expKernel hq0 hd_nonneg (le_trans hd_nonneg hinc) hinc]
  have htotal_diff :
      gapEnergy k q g' - gapEnergy k q g ≤
        -(1 / 2) * ε ^ q + ((k : ℝ) ^ 2 * δ ^ (q - 1)) * ε := by
    have hrew : gapEnergy k q g' - gapEnergy k q g =
        ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, termDiff i j := by
      rw [gapEnergy_apply, gapEnergy_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
    rw [hrew]
    let B : ℝ := δ ^ (q - 1) * ε
    have hB_nonneg : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hδ_pos.le (q - 1)) hε_pos.le
    have hsplit_i₀ :
        ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, termDiff i j =
          termDiff i₀ j₀ +
            ((∑ j ∈ (Finset.Ioi i₀).erase j₀, termDiff i₀ j) +
              ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.Ioi i, termDiff i j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hij₀), add_assoc]
    have hrest_le :
        (∑ j ∈ (Finset.Ioi i₀).erase j₀, termDiff i₀ j) +
          (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.Ioi i, termDiff i j) ≤
          (k : ℝ) ^ 2 * B := by
      have h1 : ∑ j ∈ (Finset.Ioi i₀).erase j₀, termDiff i₀ j ≤ ∑ _j : Fin k, B := by
        calc
          ∑ j ∈ (Finset.Ioi i₀).erase j₀, termDiff i₀ j ≤
              ∑ _j ∈ (Finset.Ioi i₀).erase j₀, B :=
            Finset.sum_le_sum fun j hj ↦
              hterm_other i₀ j (Finset.mem_Ioi.mp (Finset.mem_erase.mp hj).2)
                fun h ↦ (Finset.mem_erase.mp hj).1 h.2
          _ ≤ ∑ _j : Fin k, B := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hB_nonneg
      have h2 :
          ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.Ioi i, termDiff i j ≤
            ∑ _i ∈ Finset.univ.erase i₀, ∑ _j : Fin k, B := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        calc
          ∑ j ∈ Finset.Ioi i, termDiff i j ≤ ∑ _j ∈ Finset.Ioi i, B :=
            Finset.sum_le_sum fun j hj ↦
              hterm_other i j (Finset.mem_Ioi.mp hj) fun h ↦ (Finset.mem_erase.mp hi).1 h.1
          _ ≤ ∑ _j : Fin k, B := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hB_nonneg
      have h3 := Finset.add_sum_erase Finset.univ (fun _ : Fin k ↦ ∑ _j : Fin k, B)
        (Finset.mem_univ i₀)
      have h4 : (∑ _i : Fin k, ∑ _j : Fin k, B) = (k : ℝ) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    rw [hsplit_i₀]
    have hB_eq : (k : ℝ) ^ 2 * B = ((k : ℝ) ^ 2 * δ ^ (q - 1)) * ε := by dsimp only [B]; ring
    linarith
  have hmin_le : gapEnergy k q g ≤ gapEnergy k q g' := hmin hg'_mem
  linarith

/-- Collision-free theorem for $0 < q < 1$: for every $k \ge 2$ and $0 < q < 1$, every global
minimizer $x$ of `pointEnergy k q` on `orderedUnitConfigs k` satisfies $0 = x_0 < x_1 < \cdots <
x_{k-1} = 1$. -/
theorem strictMono_of_isMinOn_pointEnergy_of_lt_one {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) :
    x ⟨0, by omega⟩ = 0 ∧ x ⟨k - 1, by omega⟩ = 1 ∧ StrictMono x := by
  obtain ⟨hx0, hxk⟩ := full_span_of_isMinOn_pointEnergy hk hq0 hx hmin
  have hg_mem := gapsOf_mem_stdSimplex_of_isMinOn_pointEnergy hk hq0 hx hmin
  have hg_min := isMinOn_gapEnergy_gapsOf_of_isMinOn_pointEnergy hx hmin
  exact ⟨hx0, hxk,
    strictMono_iff_forall_gapsOf_pos.mpr
      (gaps_pos_of_isMinOn_gapEnergy_of_lt_one hk hq0 hq1 hg_mem hg_min)⟩

/-- For the square-root exponential kernel $e^{-\sqrt{d}}$ ($q = 1/2$) and every $k \ge 2$, every
global minimizer of `pointEnergy k (1 / 2)` on `orderedUnitConfigs k` spans $[0, 1]$ and is
strictly monotone (collision-free). -/
theorem strictMono_of_isMinOn_pointEnergy_half {k : ℕ} (hk : 2 ≤ k) {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k (1 / 2)) (orderedUnitConfigs k) x) :
    x ⟨0, by omega⟩ = 0 ∧ x ⟨k - 1, by omega⟩ = 1 ∧ StrictMono x :=
  strictMono_of_isMinOn_pointEnergy_of_lt_one hk (by norm_num) (by norm_num) hx hmin

/-! ### 4. Closed-form point gradient and active-gap force balance -/

/-- Closed-form coordinate partial derivative of `pointEnergy k q` at index $r$ for an ordered
configuration $x$:
$q \sum_{j > r} (x_j - x_r)^{q-1} e^{-(x_j - x_r)^q} -
  q \sum_{i < r} (x_r - x_i)^{q-1} e^{-(x_r - x_i)^q}$. -/
noncomputable def pointPartialDeriv (k : ℕ) (q : ℝ) (x : Fin k → ℝ) (r : Fin k) : ℝ :=
  q * (∑ j ∈ Finset.Ioi r, (x j - x r) ^ (q - 1) * expKernel q (x j - x r)) -
    q * (∑ i ∈ Finset.Iio r, (x r - x i) ^ (q - 1) * expKernel q (x r - x i))

/-- Unapplied definitional equality for `pointPartialDeriv`. -/
theorem pointPartialDeriv_def (k : ℕ) (q : ℝ) (x : Fin k → ℝ) :
    pointPartialDeriv k q x = fun r ↦
      q * (∑ j ∈ Finset.Ioi r, (x j - x r) ^ (q - 1) * expKernel q (x j - x r)) -
        q * (∑ i ∈ Finset.Iio r, (x r - x i) ^ (q - 1) * expKernel q (x r - x i)) :=
  (rfl)

@[simp]
theorem pointPartialDeriv_apply (k : ℕ) (q : ℝ) (x : Fin k → ℝ) (r : Fin k) :
    pointPartialDeriv k q x r =
      q * (∑ j ∈ Finset.Ioi r, (x j - x r) ^ (q - 1) * expKernel q (x j - x r)) -
        q * (∑ i ∈ Finset.Iio r, (x r - x i) ^ (q - 1) * expKernel q (x r - x i)) :=
  (rfl)

private lemma pointEnergy_update_decomp {k : ℕ} (q : ℝ) (x : Fin k → ℝ) (r : Fin k) (t : ℝ) :
    pointEnergy k q (Function.update x r t) =
      (∑ j ∈ Finset.Ioi r, expKernel q |x j - t|) +
      (∑ i ∈ Finset.Iio r, expKernel q |t - x i|) +
      ∑ i ∈ Finset.univ.erase r, ∑ j ∈ (Finset.Ioi i).erase r, expKernel q |x j - x i| := by
  rw [pointEnergy_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hfirst :
      (∑ j ∈ Finset.Ioi r, expKernel q |Function.update x r t j - Function.update x r t r|) =
        ∑ j ∈ Finset.Ioi r, expKernel q |x j - t| := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≠ r := (Finset.mem_Ioi.mp hj).ne'
    rw [Function.update_of_ne hjr, Function.update_self]
  rw [hfirst]
  have hrest :
      (∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.Ioi i,
          expKernel q |Function.update x r t j - Function.update x r t i|) =
        (∑ i ∈ Finset.Iio r, expKernel q |t - x i|) +
          ∑ i ∈ Finset.univ.erase r, ∑ j ∈ (Finset.Ioi i).erase r, expKernel q |x j - x i| := by
    have hinner : ∀ i ∈ Finset.univ.erase r,
        (∑ j ∈ Finset.Ioi i, expKernel q |Function.update x r t j - Function.update x r t i|) =
          (if i < r then expKernel q |t - x i| else 0) +
            ∑ j ∈ (Finset.Ioi i).erase r, expKernel q |x j - x i| := by
      intro i hi
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      by_cases hlt : i < r
      · simp only [hlt, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hlt),
          Function.update_self, Function.update_of_ne hir]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
        rw [Function.update_of_ne hjr]
      · have hr_not : r ∉ Finset.Ioi i := by simp [hlt]
        simp only [hlt, ↓reduceIte, zero_add]
        rw [Finset.erase_eq_of_notMem hr_not]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≠ r := fun h ↦ hr_not (h ▸ hj)
        rw [Function.update_of_ne hjr, Function.update_of_ne hir]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  rw [hrest, add_assoc]

private lemma hasDerivAt_expKernel_abs_sub_right_of_lt {q a b : ℝ} (hab : a < b) :
    HasDerivAt (fun t ↦ expKernel q |b - t|)
      (q * (b - a) ^ (q - 1) * expKernel q (b - a)) a := by
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hlin : HasDerivAt (fun t : ℝ ↦ b - t) (-1) a :=
    HasDerivAt.const_sub b (hasDerivAt_id a)
  have hrpow : HasDerivAt (fun t ↦ (b - t) ^ q) (q * (b - a) ^ (q - 1) * (-1)) a :=
    (Real.hasDerivAt_rpow_const (Or.inl hsub_pos.ne')).comp a hlin
  have hexp :
      HasDerivAt (fun t ↦ Real.exp (-((b - t) ^ q)))
        (Real.exp (-((b - a) ^ q)) * -(q * (b - a) ^ (q - 1) * (-1))) a :=
    (Real.hasDerivAt_exp _).comp a hrpow.fun_neg
  have hev : (fun t : ℝ ↦ Real.exp (-((b - t) ^ q))) =ᶠ[nhds a] fun t ↦ expKernel q |b - t| := by
    filter_upwards [Iio_mem_nhds hab] with t ht
    rw [expKernel_apply, abs_of_nonneg (sub_pos.mpr ht).le]
  have hval :
      Real.exp (-((b - a) ^ q)) * -(q * (b - a) ^ (q - 1) * (-1)) =
        q * (b - a) ^ (q - 1) * expKernel q (b - a) := by
    rw [expKernel_apply]
    ring
  exact (hval ▸ hexp).congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_expKernel_abs_sub_left_of_lt {q a b : ℝ} (hab : a < b) :
    HasDerivAt (fun t ↦ expKernel q |t - a|)
      (-(q * (b - a) ^ (q - 1) * expKernel q (b - a))) b := by
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hlin : HasDerivAt (fun t : ℝ ↦ t - a) 1 b := (hasDerivAt_id b).sub_const a
  have hrpow : HasDerivAt (fun t : ℝ ↦ (t - a) ^ q) (q * (b - a) ^ (q - 1) * 1) b :=
    HasDerivAt.comp b (Real.hasDerivAt_rpow_const (Or.inl hsub_pos.ne')) hlin
  have hexp :
      HasDerivAt (fun t ↦ Real.exp (-((t - a) ^ q)))
        (Real.exp (-((b - a) ^ q)) * -(q * (b - a) ^ (q - 1) * 1)) b :=
    (Real.hasDerivAt_exp _).comp b hrpow.fun_neg
  have hev : (fun t : ℝ ↦ Real.exp (-((t - a) ^ q))) =ᶠ[nhds b] fun t ↦ expKernel q |t - a| := by
    filter_upwards [Ioi_mem_nhds hab] with t ht
    rw [expKernel_apply, abs_of_nonneg (sub_pos.mpr ht).le]
  have hval :
      Real.exp (-((b - a) ^ q)) * -(q * (b - a) ^ (q - 1) * 1) =
        -(q * (b - a) ^ (q - 1) * expKernel q (b - a)) := by
    rw [expKernel_apply]
    ring
  exact (hval ▸ hexp).congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_expKernel_abs_sub_self_of_one_lt {q : ℝ} (hq : 1 < q) (a : ℝ) :
    HasDerivAt (fun t ↦ expKernel q |t - a|) 0 a := by
  have h0 : (0 : ℝ) ^ (q - 1) = 0 := Real.zero_rpow (by linarith)
  have hright : HasDerivWithinAt (fun t ↦ expKernel q |t - a|) 0 (Set.Ici a) a := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - a) 1 a := (hasDerivAt_id a).sub_const a
    have hcomp := (hasDerivAt_expKernel_comp_of_one_le hq.le hlin).hasDerivWithinAt (s := Set.Ici a)
    simp only [sub_self, h0, mul_zero, zero_mul, neg_zero] at hcomp
    refine hcomp.congr (fun t ht ↦ ?_) (by simp)
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  have hleft : HasDerivWithinAt (fun t ↦ expKernel q |t - a|) 0 (Set.Iic a) a := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a - t) (-1) a := HasDerivAt.const_sub a (hasDerivAt_id a)
    have hcomp := (hasDerivAt_expKernel_comp_of_one_le hq.le hlin).hasDerivWithinAt (s := Set.Iic a)
    simp only [sub_self, h0, mul_zero, zero_mul, neg_zero] at hcomp
    refine hcomp.congr (fun t ht ↦ ?_) (by simp)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht)]
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- For any exponent $q \in \mathbb{R}$ and any strictly monotone configuration
$x : \mathrm{Fin}\,k \to \mathbb{R}$, `pointEnergy k q` is differentiable along single-coordinate
updates at $x_r$ with derivative `pointPartialDeriv k q x r`. -/
theorem hasDerivAt_pointEnergy_update_of_strictMono {k : ℕ} (q : ℝ)
    {x : Fin k → ℝ} (hx : StrictMono x) (r : Fin k) :
    HasDerivAt (fun t ↦ pointEnergy k q (Function.update x r t))
      (pointPartialDeriv k q x r) (x r) := by
  have hfun : (fun t ↦ pointEnergy k q (Function.update x r t)) =
      fun t ↦
        (∑ j ∈ Finset.Ioi r, expKernel q |x j - t|) +
        (∑ i ∈ Finset.Iio r, expKernel q |t - x i|) +
        ∑ i ∈ Finset.univ.erase r, ∑ j ∈ (Finset.Ioi i).erase r, expKernel q |x j - x i| :=
    funext (pointEnergy_update_decomp q x r)
  rw [hfun]
  have hd1 :
      HasDerivAt (fun t ↦ ∑ j ∈ Finset.Ioi r, expKernel q |x j - t|)
        (∑ j ∈ Finset.Ioi r, q * (x j - x r) ^ (q - 1) * expKernel q (x j - x r)) (x r) :=
    HasDerivAt.fun_sum fun j hj ↦
      hasDerivAt_expKernel_abs_sub_right_of_lt (hx (Finset.mem_Ioi.mp hj))
  have hd2 :
      HasDerivAt (fun t ↦ ∑ i ∈ Finset.Iio r, expKernel q |t - x i|)
        (∑ i ∈ Finset.Iio r, -(q * (x r - x i) ^ (q - 1) * expKernel q (x r - x i))) (x r) :=
    HasDerivAt.fun_sum fun i hi ↦
      hasDerivAt_expKernel_abs_sub_left_of_lt (hx (Finset.mem_Iio.mp hi))
  have hd3 :
      HasDerivAt
        (fun _ : ℝ ↦
          ∑ i ∈ Finset.univ.erase r, ∑ j ∈ (Finset.Ioi i).erase r, expKernel q |x j - x i|)
        0 (x r) :=
    hasDerivAt_const (x r) _
  have htot := (hd1.fun_add hd2).fun_add hd3
  have hval :
      (∑ j ∈ Finset.Ioi r, q * (x j - x r) ^ (q - 1) * expKernel q (x j - x r)) +
          (∑ i ∈ Finset.Iio r, -(q * (x r - x i) ^ (q - 1) * expKernel q (x r - x i))) + 0 =
        pointPartialDeriv k q x r := by
    rw [pointPartialDeriv_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    simp only [mul_assoc, add_zero, sub_eq_add_neg]
  rwa [hval] at htot

/-- For $q > 1$ and any monotone configuration $x : \mathrm{Fin}\,k \to \mathbb{R}$ (allowing
coincident points), `pointEnergy k q` is differentiable along single-coordinate updates at $x_r$
with derivative `pointPartialDeriv k q x r`. -/
theorem hasDerivAt_pointEnergy_update_of_one_lt {k : ℕ} {q : ℝ} (hq : 1 < q)
    {x : Fin k → ℝ} (hx : Monotone x) (r : Fin k) :
    HasDerivAt (fun t ↦ pointEnergy k q (Function.update x r t))
      (pointPartialDeriv k q x r) (x r) := by
  have hfun : (fun t ↦ pointEnergy k q (Function.update x r t)) =
      fun t ↦
        (∑ j ∈ Finset.Ioi r, expKernel q |x j - t|) +
        (∑ i ∈ Finset.Iio r, expKernel q |t - x i|) +
        ∑ i ∈ Finset.univ.erase r, ∑ j ∈ (Finset.Ioi i).erase r, expKernel q |x j - x i| :=
    funext (pointEnergy_update_decomp q x r)
  rw [hfun]
  have h0 : (0 : ℝ) ^ (q - 1) = 0 := Real.zero_rpow (by linarith)
  have hd1 :
      HasDerivAt (fun t ↦ ∑ j ∈ Finset.Ioi r, expKernel q |x j - t|)
        (∑ j ∈ Finset.Ioi r, q * (x j - x r) ^ (q - 1) * expKernel q (x j - x r)) (x r) := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    rcases eq_or_lt_of_le (hx (Finset.mem_Ioi.mp hj).le) with heq | hlt
    · rw [← heq, sub_self, h0, mul_zero, zero_mul]
      have hcomm : (fun t : ℝ ↦ expKernel q |x r - t|) = fun t ↦ expKernel q |t - x r| :=
        funext fun t ↦ by rw [abs_sub_comm]
      rw [hcomm]
      exact hasDerivAt_expKernel_abs_sub_self_of_one_lt hq (x r)
    · exact hasDerivAt_expKernel_abs_sub_right_of_lt hlt
  have hd2 :
      HasDerivAt (fun t ↦ ∑ i ∈ Finset.Iio r, expKernel q |t - x i|)
        (∑ i ∈ Finset.Iio r, -(q * (x r - x i) ^ (q - 1) * expKernel q (x r - x i))) (x r) := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    rcases eq_or_lt_of_le (hx (Finset.mem_Iio.mp hi).le) with heq | hlt
    · rw [heq, sub_self, h0, mul_zero, zero_mul, neg_zero]
      exact hasDerivAt_expKernel_abs_sub_self_of_one_lt hq (x r)
    · exact hasDerivAt_expKernel_abs_sub_left_of_lt hlt
  have hd3 :
      HasDerivAt
        (fun _ : ℝ ↦
          ∑ i ∈ Finset.univ.erase r, ∑ j ∈ (Finset.Ioi i).erase r, expKernel q |x j - x i|)
        0 (x r) :=
    hasDerivAt_const (x r) _
  have htot := (hd1.fun_add hd2).fun_add hd3
  have hval :
      (∑ j ∈ Finset.Ioi r, q * (x j - x r) ^ (q - 1) * expKernel q (x j - x r)) +
          (∑ i ∈ Finset.Iio r, -(q * (x r - x i) ^ (q - 1) * expKernel q (x r - x i))) + 0 =
        pointPartialDeriv k q x r := by
    rw [pointPartialDeriv_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    simp only [mul_assoc, add_zero, sub_eq_add_neg]
  rwa [hval] at htot

/-- At any interior index $r$ ($0 < r < k - 1$), the coordinate gradient `pointPartialDeriv k q x r`
equals the difference `gapForce k q x r - gapForce k q x (r - 1)` of the neighboring gap forces. -/
theorem pointPartialDeriv_eq_sub_gapForce {k : ℕ} (q : ℝ) (x : Fin k → ℝ) {r : Fin k}
    (hr0 : 0 < r.1) (hrk : r.1 + 1 < k) :
    pointPartialDeriv k q x r =
      gapForce k q x ⟨r.1, by omega⟩ - gapForce k q x ⟨r.1 - 1, by omega⟩ := by
  let F : Fin k → Fin k → ℝ := fun i j ↦ q * (x j - x i) ^ (q - 1) * expKernel q (x j - x i)
  have hdiff_term : ∀ (i j : Fin k), i < j →
      (if i.1 ≤ r.1 ∧ r.1 < j.1 then F i j else 0) -
          (if i.1 ≤ r.1 - 1 ∧ r.1 - 1 < j.1 then F i j else 0) =
        (if i = r then F r j else 0) - (if j = r then F i r else 0) := by
    intro i j hij
    have hij_val : i.1 < j.1 := hij
    by_cases hir : i = r
    · subst hir
      have hjr : j ≠ i := hij.ne'
      have hB : ¬ (i.1 ≤ i.1 - 1 ∧ i.1 - 1 < j.1) := by omega
      simp [hij_val, hjr, hB]
    · by_cases hjr : j = r
      · subst hjr
        have hB : i.1 ≤ j.1 - 1 ∧ j.1 - 1 < j.1 := by omega
        simp [hir, hB]
      · have hir_val : i.1 ≠ r.1 := fun h ↦ hir (Fin.ext h)
        have hjr_val : j.1 ≠ r.1 := fun h ↦ hjr (Fin.ext h)
        have heq_cond : (i.1 ≤ r.1 ∧ r.1 < j.1) ↔ (i.1 ≤ r.1 - 1 ∧ r.1 - 1 < j.1) := by omega
        by_cases hA : i.1 ≤ r.1 ∧ r.1 < j.1
        · have hB := heq_cond.mp hA
          simp [hA, hB, hir, hjr]
        · have hB := mt heq_cond.mpr hA
          simp only [hA, hB, ↓reduceIte, hir, hjr, sub_self]
  have h1 :
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, if i = r then F r j else 0) =
        ∑ j ∈ Finset.Ioi r, F r j := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      simp [hir]
    · intro hnotmem
      exact absurd (Finset.mem_univ r) hnotmem
  have h2 :
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, if j = r then F i r else 0) =
        ∑ i ∈ Finset.Iio r, F i r := by
    have hinner : ∀ i : Fin k,
        (∑ j ∈ Finset.Ioi i, if j = r then F i r else 0) =
          if i < r then F i r else 0 := by
      intro i
      by_cases hlt : i < r
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr
          simp [hjr]
        · intro hnotmem
          exact absurd (Finset.mem_Ioi.mpr hlt) hnotmem
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjr : j ≠ r := fun h ↦ hlt (h ▸ Finset.mem_Ioi.mp hj)
        simp [hjr]
    simp_rw [hinner, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  rw [gapForce_apply, gapForce_apply, ← Finset.sum_sub_distrib]
  have hrew :
      (∑ i : Fin k,
          ((∑ j ∈ Finset.Ioi i, if i.1 ≤ r.1 ∧ r.1 < j.1 then F i j else 0) -
            ∑ j ∈ Finset.Ioi i, if i.1 ≤ r.1 - 1 ∧ r.1 - 1 < j.1 then F i j else 0)) =
        (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, if i = r then F r j else 0) -
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, if j = r then F i r else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ hdiff_term i j (Finset.mem_Ioi.mp hj)
  change pointPartialDeriv k q x r =
    ∑ i : Fin k,
      ((∑ j ∈ Finset.Ioi i, if i.1 ≤ r.1 ∧ r.1 < j.1 then F i j else 0) -
        ∑ j ∈ Finset.Ioi i, if i.1 ≤ r.1 - 1 ∧ r.1 - 1 < j.1 then F i j else 0)
  rw [hrew, h1, h2, pointPartialDeriv_apply, Finset.mul_sum, Finset.mul_sum]
  simp only [F, mul_assoc]

/-- At any global minimizer $x$ of `pointEnergy k q` on `orderedUnitConfigs k` ($q \ge 1$), the
coordinate gradient `pointPartialDeriv k q x r` vanishes at every interior point $x_r$ whose two
neighboring gaps $g_{r-1}$ and $g_r$ are both strictly positive. -/
theorem pointPartialDeriv_eq_zero_of_active_gaps {k : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) {r : Fin k}
    (hr0 : 0 < r.1) (hrk : r.1 + 1 < k)
    (hleft : 0 < gapsOf x ⟨r.1 - 1, by omega⟩) (hright : 0 < gapsOf x ⟨r.1, by omega⟩) :
    pointPartialDeriv k q x r = 0 := by
  obtain ⟨lam, hlam⟩ := exists_kkt_multiplier_of_isMinOn_pointEnergy (by omega) hq hx hmin
  rw [pointPartialDeriv_eq_sub_gapForce q x hr0 hrk,
    (hlam ⟨r.1, by omega⟩).1 hright, (hlam ⟨r.1 - 1, by omega⟩).1 hleft, sub_self]

end Papers.arxiv_2603_28179

end
