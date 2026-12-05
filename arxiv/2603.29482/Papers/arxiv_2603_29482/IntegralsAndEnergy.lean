module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Papers.arxiv_2603_29482.MajoranaCase1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrals Involving the Neutral Thomas--Fermi Function (Case (i))

Formalization of the Case (i) extremum of $x F(x)$, the parametric integral conversion formula
relating $\int_0^\infty x^k F(x)^l\,dx$ to $\int_0^1 t^{2k+1} e^{-2(3l-k-1)U(t)}\,dt$, and the
benchmark integral identities (`\label{eq:OA1}`--`\label{eq:OA6}`).

## Main declarations

- `Papers.arxiv_2603_29482.reconstruct_xF_hasDerivAt`,
  `Papers.arxiv_2603_29482.extremum_xF_iff`,
  `Papers.arxiv_2603_29482.extremum_xF_solution_iff`,
  `Papers.arxiv_2603_29482.extremum_xF_exists_t0`,
  `Papers.arxiv_2603_29482.reconstruct_xF_at_extremum`: locus, existence, and value identities
  for the maximum of $x F(x)$.
- `Papers.arxiv_2603_29482.oa2b_hasDerivAt`,
  `Papers.arxiv_2603_29482.oa2a_rhs_intervalIntegrable`,
  `Papers.arxiv_2603_29482.oa2a_tendsto`,
  `Papers.arxiv_2603_29482.oa2a_integral_Ioi`: Case (i) differential identity and parametric
  integral conversion.
- `Papers.arxiv_2603_29482.oa3_benchmark`,
  `Papers.arxiv_2603_29482.oa3a_benchmark`,
  `Papers.arxiv_2603_29482.oa3b_benchmark`,
  `Papers.arxiv_2603_29482.oa6_integral_neg_deriv_cube`: benchmark integral identities for
  neutral atoms (`\label{eq:OA3}`--`\label{eq:OA3b}`).

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 8.1 (`\label{sec:integrals}`, `\label{eq:OA1}`--`\label{eq:OA6}`).

## Formalization Notes

- None in Section 8.1 (for `\label{eq:OA4}` see `SeriesCase1.lean` and
  `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2603_29482

open Filter Topology intervalIntegral MeasureTheory

/-! ### Private Helpers -/

private lemma nhdsWithin_Ioo_zero {b : ℝ} (hb : 0 < b) :
    nhdsWithin (0 : ℝ) (Set.Ioo 0 b) = nhdsWithin 0 (Set.Ioi 0) := by
  apply le_antisymm (nhdsWithin_mono 0 Set.Ioo_subset_Ioi_self)
  rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
  filter_upwards [eventually_lt_nhds hb] with s hlt hpos; exact ⟨hpos, hlt⟩

private lemma nhdsWithin_Ioo_one {a : ℝ} (ha : a < 1) :
    nhdsWithin (1 : ℝ) (Set.Ioo a 1) = nhdsWithin 1 (Set.Iio 1) := by
  apply le_antisymm (nhdsWithin_mono 1 Set.Ioo_subset_Iio_self)
  rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
  filter_upwards [eventually_gt_nhds ha] with s hgt hlt; exact ⟨hgt, hlt⟩

private lemma rpow_neg_mul_rpow_self {x a : ℝ} (hx : 0 < x) : x ^ (-a) * x ^ a = 1 := by
  rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]

private lemma rpow_self_mul_rpow_neg {x a : ℝ} (hx : 0 < x) : x ^ a * x ^ (-a) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

private lemma tendsto_id_nhdsGT_zero :
    Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => x ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  rwa [Real.zero_rpow hp.ne'] at ht

private lemma sixteen_thirds_mul_twelve_rpow_one_third :
    (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * (12 : ℝ) ^ ((1 / 3 : ℝ)) = 4 := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num),
    show (16 / 3 : ℝ) * 12 = (4 : ℝ) ^ (3 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private lemma sixteen_thirds_mul_twelve_rpow_two_thirds :
    (16 / 3 : ℝ) ^ ((2 / 3 : ℝ)) * (12 : ℝ) ^ ((2 / 3 : ℝ)) = 16 := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num),
    show (16 / 3 : ℝ) * 12 = (4 : ℝ) ^ (3 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private lemma sixteen_thirds_rpow_neg_two_thirds_mul_sixteen :
    (16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * 16 = (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
  calc
    (16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * 16
      = (16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) *
          ((16 / 3 : ℝ) ^ ((2 / 3 : ℝ)) * (12 : ℝ) ^ ((2 / 3 : ℝ))) := by
          rw [sixteen_thirds_mul_twelve_rpow_two_thirds]
    _ = ((16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (16 / 3 : ℝ) ^ ((2 / 3 : ℝ))) *
          (12 : ℝ) ^ ((2 / 3 : ℝ)) := by ring
    _ = (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
          rw [rpow_neg_mul_rpow_self (by norm_num : (0 : ℝ) < 16 / 3), one_mul]

/-! ### Section 8.1: Extremum of $x F(x)$ in Case (i) -/

/-- Exact identity $x(t)^3 F_{\mathrm{rec}}(t) = 144 t^6$ along the Case (i) parametric curve. -/
theorem reconstructX1_cube_mul_reconstructF1 (u : ℝ → ℝ) (t : ℝ) :
    reconstructX1 u t ^ 3 * reconstructF1 u t = 144 * t ^ 6 := by
  rw [reconstructX1_apply, reconstructF1_eq_exp,
    show (majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)) ^ 3 *
        Real.exp (-6 * majoranaU u t) =
      majoranaScale ^ 3 * t ^ 6 *
        ((Real.exp (2 * majoranaU u t)) ^ 3 * Real.exp (-6 * majoranaU u t)) by ring,
    majoranaScale_pow_three, ← Real.exp_nat_mul, ← Real.exp_add,
    show (3 : ℕ) * (2 * majoranaU u t) + -6 * majoranaU u t = 0 by push_cast; ring,
    Real.exp_zero]
  ring

/-- Exact identity $x(t) F_{\mathrm{rec}}(t) = \lambda t^2 e^{-4 U(t)}$ along the Case (i)
parametric curve. -/
theorem reconstructX1_mul_reconstructF1 (u : ℝ → ℝ) (t : ℝ) :
    reconstructX1 u t * reconstructF1 u t =
      majoranaScale * t ^ 2 * Real.exp (-4 * majoranaU u t) := by
  rw [reconstructX1_apply, reconstructF1_eq_exp, mul_assoc, mul_assoc, ← Real.exp_add,
    show 2 * majoranaU u t + -6 * majoranaU u t = -4 * majoranaU u t by ring]
  ring

/-- Identity $\lambda = 144^{1/3} = 12^{2/3}$. -/
theorem majoranaScale_eq_twelve_rpow :
    majoranaScale = (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
  rw [majoranaScale_def, show (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
  norm_num

/-- Identity $x(t) F_{\mathrm{rec}}(t) = 12^{2/3} t^2 e^{-4 U(t)}$. -/
theorem reconstructX1_mul_reconstructF1_eq_twelve_rpow (u : ℝ → ℝ) (t : ℝ) :
    reconstructX1 u t * reconstructF1 u t =
      (12 : ℝ) ^ ((2 / 3 : ℝ)) * t ^ 2 * Real.exp (-4 * majoranaU u t) := by
  rw [reconstructX1_mul_reconstructF1, majoranaScale_eq_twelve_rpow]

/-- Derivative of $x(t) F_{\mathrm{rec}}(t)$ with respect to $t \in (0, 1)$. -/
theorem reconstruct_xF_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun s => reconstructX1 u s * reconstructF1 u s)
      (2 * reconstructX1 u t * reconstructF1 u t * (1 - 3 * t ^ 2 * u t) /
        (t * (1 - t ^ 2 * u t))) t := by
  have hdU := majoranaU_hasDerivAt hcont hden ht
  have hdt2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hprod := (hdt2.mul (hdU.const_mul (-4 : ℝ)).exp).const_mul majoranaScale
  dsimp only [Pi.mul_apply] at hprod
  rw [show (fun s => majoranaScale * (s ^ 2 * Real.exp (-4 * majoranaU u s))) =
    fun s => reconstructX1 u s * reconstructF1 u s by
      ext s; rw [reconstructX1_mul_reconstructF1]; ring] at hprod
  refine hprod.congr_deriv ?_
  rw [show 2 * reconstructX1 u t * reconstructF1 u t =
    2 * (reconstructX1 u t * reconstructF1 u t) by ring, reconstructX1_mul_reconstructF1]
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hden_ne : 1 - t ^ 2 * u t ≠ 0 := (hden t ⟨ht.1.le, ht.2⟩).ne'
  field_simp [ht_ne, hden_ne]; ring

/-- Critical point characterization for $x(t) F_{\mathrm{rec}}(t)$ on $(0, 1)$:
$\frac{d}{dt}(x(t) F_{\mathrm{rec}}(t)) = 0 \iff 3 t^2 u(t) = 1$. -/
theorem extremum_xF_iff {u : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht : t ∈ Set.Ioo 0 1) :
    deriv (fun s => reconstructX1 u s * reconstructF1 u s) t = 0 ↔ 3 * t ^ 2 * u t = 1 := by
  rw [(reconstruct_xF_hasDerivAt hcont hden ht).deriv, div_eq_zero_iff]
  have hnum_pos : 0 < 2 * reconstructX1 u t * reconstructF1 u t :=
    mul_pos (mul_pos (by norm_num) (reconstructX1_pos u ht.1)) (reconstructF1_pos u t)
  have hden_pos : 0 < t * (1 - t ^ 2 * u t) := mul_pos ht.1 (hden t ⟨ht.1.le, ht.2⟩)
  constructor
  · rintro (h0 | h0)
    · have hfac : 1 - 3 * t ^ 2 * u t = 0 := (mul_eq_zero.mp h0).resolve_left hnum_pos.ne'
      linarith
    · exact absurd h0 hden_pos.ne'
  · intro h1; left; rw [show 1 - 3 * t ^ 2 * u t = 0 by linarith, mul_zero]

/-- Critical point characterization for $x \mapsto x F(x)$ at $x = x(t)$. -/
theorem extremum_xF_solution_iff {u F : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s)
    (ht : t ∈ Set.Ioo 0 1) :
    deriv (fun x => x * F x) (reconstructX1 u t) = 0 ↔ 3 * t ^ 2 * u t = 1 := by
  have hdX := reconstructX1_hasDerivAt hcont hden ht
  have hdX_ne : deriv (reconstructX1 u) t ≠ 0 := (reconstructX1_deriv_pos hcont hden ht).ne'
  have hF_diff : DifferentiableAt ℝ F (reconstructX1 u t) :=
    (reconstructX1_sol_hasDerivAt hcont hden hF_eq ht).differentiableAt
  have hprod_diff : HasDerivAt (fun x => x * F x)
      (deriv (fun x => x * F x) (reconstructX1 u t)) (reconstructX1 u t) :=
    ((hasDerivAt_id (reconstructX1 u t)).mul hF_diff.hasDerivAt).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun s => reconstructX1 u s * F (reconstructX1 u s))
      (deriv (fun x => x * F x) (reconstructX1 u t) * deriv (reconstructX1 u) t) t := by
    rw [hdX.deriv]; exact hprod_diff.comp t hdX
  have hev : (fun s => reconstructX1 u s * F (reconstructX1 u s)) =ᶠ[nhds t]
      fun s => reconstructX1 u s * reconstructF1 u s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; rw [hF_eq s hs]
  have hd_eq :
      deriv (fun x => x * F x) (reconstructX1 u t) * deriv (reconstructX1 u) t =
        deriv (fun s => reconstructX1 u s * reconstructF1 u s) t :=
    (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm
  rw [← extremum_xF_iff hcont hden ht, ← hd_eq, mul_eq_zero]
  exact ⟨Or.inl, fun h : _ ∨ _ => h.resolve_right hdX_ne⟩

/-- Existence of the extremum parameter $t_0 \in (0, 1)$ solving $3 t_0^2 u(t_0) = 1$ for any
Case (i) Majorana solution $u$. -/
theorem extremum_xF_exists_t0 {u : ℝ → ℝ} {B : ℝ}
    (hu : IsMajoranaCase1Solution u B) :
    ∃ t0 ∈ Set.Ioo (0 : ℝ) 1,
      3 * t0 ^ 2 * u t0 = 1 ∧
      deriv (fun s => reconstructX1 u s * reconstructF1 u s) t0 = 0 := by
  let g : ℝ → ℝ := fun t => 3 * t ^ 2 * u t
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul hu.continuousOn
  have hg0 : g 0 = 0 := by dsimp [g]; ring
  have hg1 : g 1 = 3 := by dsimp [g]; rw [hu.at_one]; ring
  have hmem : (1 : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; norm_num
  obtain ⟨t0, ht0_mem, ht0_eq⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
  have ht0_ne0 : t0 ≠ 0 := by
    intro h; subst h; rw [hg0] at ht0_eq; norm_num at ht0_eq
  have ht0_ne1 : t0 ≠ 1 := by
    intro h; subst h; rw [hg1] at ht0_eq; norm_num at ht0_eq
  have ht0_Ioo : t0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht0_mem.1 ht0_ne0.symm, lt_of_le_of_ne ht0_mem.2 ht0_ne1⟩
  exact ⟨t0, ht0_Ioo, ht0_eq,
    (extremum_xF_iff hu.continuousOn (fun _ hs => hu.denom_pos hs) ht0_Ioo).mpr ht0_eq⟩

/-- Value identities at the locus $t_0 \in (0, 1)$ solving $3 t_0^2 u(t_0) = 1$. -/
theorem reconstruct_xF_at_extremum {u : ℝ → ℝ} {t0 : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht0_mem : t0 ∈ Set.Ioo 0 1)
    (ht0 : 3 * t0 ^ 2 * u t0 = 1) :
    deriv (fun s => reconstructX1 u s * reconstructF1 u s) t0 = 0 ∧
    reconstructX1 u t0 ^ 3 * reconstructF1 u t0 = 144 * t0 ^ 6 ∧
    reconstructX1 u t0 * reconstructF1 u t0 =
      majoranaScale * t0 ^ 2 * Real.exp (-4 * majoranaU u t0) ∧
    reconstructX1 u t0 * reconstructF1 u t0 =
      (12 : ℝ) ^ ((2 / 3 : ℝ)) * t0 ^ 2 * Real.exp (-4 * majoranaU u t0) :=
  ⟨(extremum_xF_iff hcont hden ht0_mem).mpr ht0,
   reconstructX1_cube_mul_reconstructF1 u t0,
   reconstructX1_mul_reconstructF1 u t0,
   reconstructX1_mul_reconstructF1_eq_twelve_rpow u t0⟩

/-! ### Section 8.1: Differential Identity `\label{eq:OA2b}` & Integral Conversion `\label{eq:OA2a}`
-/

private lemma oa2b_boundary_term_eq (u : ℝ → ℝ) {t k l : ℝ} (ht : 0 < t) :
    (reconstructX1 u t) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
        ((reconstructX1 u t) ^ 3 * reconstructF1 u t) ^ l =
      -((12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
        t ^ (2 * k + 2) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) := by
  have hcoeff :
      majoranaScale ^ (-(3 * l - k - 1)) * (144 : ℝ) ^ l = (12 : ℝ) ^ (2 * (k + 1) / 3) := by
    rw [majoranaScale_eq_twelve_rpow, show (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 12)]
    congr 1; ring
  have ht_comb : t ^ (2 * -(3 * l - k - 1)) * t ^ (6 * l) = t ^ (2 * k + 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [reconstructX1_cube_mul_reconstructF1, reconstructX1_apply,
    Real.mul_rpow (mul_nonneg majoranaScale_pos.le (sq_nonneg t)) (Real.exp_nonneg _),
    Real.mul_rpow majoranaScale_pos.le (sq_nonneg t),
    ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.exp_mul,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 144) (pow_nonneg ht.le 6),
    ← Real.rpow_natCast t 6, ← Real.rpow_mul ht.le]
  push_cast
  have hexp_eq : Real.exp (2 * majoranaU u t * (k - 3 * l + 1)) =
      Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) := by congr 1; ring
  rw [hexp_eq, show k - 3 * l + 1 = -(3 * l - k - 1) by ring, div_neg,
    show -(majoranaScale ^ (-(3 * l - k - 1)) * t ^ (2 * -(3 * l - k - 1)) *
          Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) / (3 * l - k - 1)) *
        ((144 : ℝ) ^ l * t ^ (6 * l)) =
      -((majoranaScale ^ (-(3 * l - k - 1)) * (144 : ℝ) ^ l) / (3 * l - k - 1)) *
        (t ^ (2 * -(3 * l - k - 1)) * t ^ (6 * l)) *
        Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) by ring, hcoeff, ht_comb]

/-- Exact differential identity `\label{eq:OA2b}` along the Case (i) parameterization
$(x(t), F_{\mathrm{rec}}(t))$ for $t \in (0, 1)$ when $k - 3l + 1 \neq 0$. -/
theorem oa2b_hasDerivAt {u : ℝ → ℝ} {t k l : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (ht : t ∈ Set.Ioo 0 1)
    (hkl : k - 3 * l + 1 ≠ 0) :
    HasDerivAt
      (fun s => (reconstructX1 u s) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
        ((reconstructX1 u s) ^ 3 * reconstructF1 u s) ^ l)
      ((reconstructX1 u t) ^ k * (reconstructF1 u t) ^ l * deriv (reconstructX1 u) t -
        (6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
          t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t)) t := by
  have hx_pos : 0 < reconstructX1 u t := reconstructX1_pos u ht.1
  have h144_pos : 0 < 144 * t ^ 6 := mul_pos (by norm_num) (pow_pos ht.1 6)
  have hdX := reconstructX1_hasDerivAt hcont hden ht
  have hd1 : HasDerivAt (fun s => (reconstructX1 u s) ^ (k - 3 * l + 1) / (k - 3 * l + 1))
      (((k - 3 * l + 1) * (reconstructX1 u t) ^ (k - 3 * l + 1 - 1) *
        deriv (reconstructX1 u) t) / (k - 3 * l + 1)) t :=
    (((hdX.congr_deriv hdX.deriv.symm).rpow_const (p := k - 3 * l + 1)
      (Or.inl hx_pos.ne')).div_const (k - 3 * l + 1)).congr_deriv (by ring)
  have hd2_in : HasDerivAt (fun s : ℝ => 144 * s ^ 6) (144 * (6 * t ^ 5)) t :=
    ((hasDerivAt_pow 6 t).const_mul (144 : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ => (144 * s ^ 6) ^ l)
      (l * (144 * t ^ 6) ^ (l - 1) * (144 * (6 * t ^ 5))) t :=
    (hd2_in.rpow_const (p := l) (Or.inl h144_pos.ne')).congr_deriv (by ring)
  have hmul := hd1.mul hd2
  rw [show ((fun s => (reconstructX1 u s) ^ (k - 3 * l + 1) / (k - 3 * l + 1)) *
      fun s => (144 * s ^ 6) ^ l) =
    fun s => (reconstructX1 u s) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
      ((reconstructX1 u s) ^ 3 * reconstructF1 u s) ^ l by
    ext s; dsimp only [Pi.mul_apply]; rw [reconstructX1_cube_mul_reconstructF1]] at hmul
  refine hmul.congr_deriv ?_
  have hterm1 : ((k - 3 * l + 1) * (reconstructX1 u t) ^ (k - 3 * l + 1 - 1) *
      deriv (reconstructX1 u) t) / (k - 3 * l + 1) * (144 * t ^ 6) ^ l =
      (reconstructX1 u t) ^ k * (reconstructF1 u t) ^ l * deriv (reconstructX1 u) t := by
    rw [mul_assoc (k - 3 * l + 1), mul_div_cancel_left₀ _ hkl,
      ← reconstructX1_cube_mul_reconstructF1,
      Real.mul_rpow (pow_nonneg hx_pos.le 3) (reconstructF1_pos u t).le,
      ← Real.rpow_natCast (reconstructX1 u t) 3, ← Real.rpow_mul hx_pos.le,
      show (reconstructX1 u t) ^ (k - 3 * l + 1 - 1) * deriv (reconstructX1 u) t *
          ((reconstructX1 u t) ^ ((3 : ℕ) * l) * (reconstructF1 u t) ^ l) =
        ((reconstructX1 u t) ^ (k - 3 * l + 1 - 1) * (reconstructX1 u t) ^ ((3 : ℕ) * l)) *
          (reconstructF1 u t) ^ l * deriv (reconstructX1 u) t by ring,
      ← Real.rpow_add hx_pos, show k - 3 * l + 1 - 1 + (3 : ℕ) * l = k by norm_num]
  have hterm2 : (reconstructX1 u t) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
      (l * (144 * t ^ 6) ^ (l - 1) * (144 * (6 * t ^ 5))) =
      -((6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
        t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t)) := by
    have ht_ne : t ≠ 0 := ht.1.ne'
    have hpow_l : l * (144 * t ^ 6) ^ (l - 1) * (144 * (6 * t ^ 5)) =
        (6 * l * t⁻¹) * ((reconstructX1 u t) ^ 3 * reconstructF1 u t) ^ l := by
      rw [reconstructX1_cube_mul_reconstructF1,
        show (144 * t ^ 6) ^ l = (144 * t ^ 6) ^ ((l - 1) + 1) by ring_nf,
        Real.rpow_add h144_pos, Real.rpow_one]
      field_simp [ht_ne]
    have ht_pow : t⁻¹ * t ^ (2 * k + 2) = t ^ (2 * k + 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht.1]; congr 1; ring
    rw [hpow_l,
      show (reconstructX1 u t) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
          ((6 * l * t⁻¹) * ((reconstructX1 u t) ^ 3 * reconstructF1 u t) ^ l) =
        ((reconstructX1 u t) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
          ((reconstructX1 u t) ^ 3 * reconstructF1 u t) ^ l) * (6 * l * t⁻¹) by ring,
      oa2b_boundary_term_eq u ht.1,
      show -((12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) * t ^ (2 * k + 2) *
          Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) * (6 * l * t⁻¹) =
        -((12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) * (t⁻¹ * t ^ (2 * k + 2)) *
          Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) * (6 * l) by ring, ht_pow]
    ring
  rw [hterm1, hterm2]; ring

private lemma reconstructX1_deriv_continuousOn {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s) :
    ContinuousOn (deriv (reconstructX1 u)) (Set.Ioo 0 1) := by
  have hX_cont : ContinuousOn (reconstructX1 u) (Set.Ioo 0 1) := fun _s hs =>
    (reconstructX1_hasDerivAt hcont hden hs).continuousAt.continuousWithinAt
  refine (((continuousOn_const (c := (2 : ℝ))).mul hX_cont).div
    (continuousOn_id.mul (continuousOn_const.sub ((continuousOn_id.pow 2).mul
      (hcont.mono Set.Ioo_subset_Icc_self))))
    (fun s hs => mul_ne_zero hs.1.ne' (hden s ⟨hs.1.le, hs.2⟩).ne')).congr ?_
  intro s hs; exact (reconstructX1_hasDerivAt hcont hden hs).deriv

private lemma majoranaU_continuousOn_Ioo {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s) :
    ContinuousOn (majoranaU u) (Set.Ioo 0 1) := fun _s hs =>
  (majoranaU_hasDerivAt hcont hden hs).continuousAt.continuousWithinAt

/-- Finite-interval substitution identity for `\label{eq:OA2a}` on $[a, b] \subset (0, 1)$. -/
theorem oa2a_interval_eq {u F : ℝ → ℝ} {a b k l : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hkl : k - 3 * l + 1 ≠ 0) :
    (∫ x in reconstructX1 u a..reconstructX1 u b, x ^ k * F x ^ l) =
      (reconstructX1 u b) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
          ((reconstructX1 u b) ^ 3 * reconstructF1 u b) ^ l -
        (reconstructX1 u a) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
          ((reconstructX1 u a) ^ 3 * reconstructF1 u a) ^ l +
        (6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
          ∫ t in a..b, t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) := by
  have hsub_uIcc : Set.uIcc a b ⊆ Set.Ioo 0 1 := by
    rw [Set.uIcc_of_le hab]; exact fun s hs => ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
  have hX_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (reconstructX1 u) (deriv (reconstructX1 u) s) s := fun s hs => by
    have hd := reconstructX1_hasDerivAt hcont hden (hsub_uIcc hs)
    exact hd.congr_deriv hd.deriv.symm
  have hdX_cont : ContinuousOn (deriv (reconstructX1 u)) (Set.uIcc a b) :=
    (reconstructX1_deriv_continuousOn hcont hden).mono hsub_uIcc
  have hg_cont : ContinuousOn (fun x => x ^ k * F x ^ l) (reconstructX1 u '' Set.uIcc a b) := by
    refine (ContinuousOn.rpow_const continuousOn_id (fun x hx => by
      rcases hx with ⟨s, hs, rfl⟩; exact Or.inl (reconstructX1_pos u (hsub_uIcc hs).1).ne')).mul ?_
    refine ContinuousOn.rpow_const (hF_cont.mono (fun x hx => by
      rcases hx with ⟨s, hs, rfl⟩; exact reconstructX1_pos u (hsub_uIcc hs).1)) (fun x hx => ?_)
    rcases hx with ⟨s, hs, rfl⟩; rw [hF_eq s (hsub_uIcc hs)]
    exact Or.inl (reconstructF1_pos u s).ne'
  have hsubst := intervalIntegral.integral_comp_mul_deriv' hX_deriv hdX_cont hg_cont
  dsimp only [Function.comp] at hsubst
  let C : ℝ := 6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)
  let h1 : ℝ → ℝ :=
    fun s => (reconstructX1 u s) ^ k * (reconstructF1 u s) ^ l * deriv (reconstructX1 u) s
  let h2 : ℝ → ℝ :=
    fun s => C * s ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u s)
  have hh1_cont : ContinuousOn h1 (Set.uIcc a b) := by
    have hX_cont : ContinuousOn (reconstructX1 u) (Set.uIcc a b) := fun _s hs =>
      (hX_deriv _s hs).continuousAt.continuousWithinAt
    have hF1_cont : ContinuousOn (reconstructF1 u) (Set.uIcc a b) := fun _s hs =>
      (reconstructF1_hasDerivAt hcont hden (hsub_uIcc hs)).continuousAt.continuousWithinAt
    exact ((hX_cont.rpow_const (fun s hs =>
        Or.inl (reconstructX1_pos u (hsub_uIcc hs).1).ne')).mul
      (hF1_cont.rpow_const (fun s _ => Or.inl (reconstructF1_pos u s).ne'))).mul hdX_cont
  have hh2_cont : ContinuousOn h2 (Set.uIcc a b) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const (fun s hs =>
      Or.inl (hsub_uIcc hs).1.ne'))).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((majoranaU_continuousOn_Ioo hcont hden).mono hsub_uIcc))))
  have hint1 : IntervalIntegrable h1 volume a b := hh1_cont.intervalIntegrable
  have hint2 : IntervalIntegrable h2 volume a b := hh2_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => oa2b_hasDerivAt hcont hden (hsub_uIcc hs) hkl) (hint1.sub hint2)
  have hsub_int : (∫ s in a..b, (h1 s - h2 s)) = (∫ s in a..b, h1 s) -
      C * ∫ s in a..b, s ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u s) := by
    rw [intervalIntegral.integral_sub hint1 hint2,
      show h2 = fun s => C * (s ^ (2 * k + 1) *
        Real.exp (-2 * (3 * l - k - 1) * majoranaU u s)) by ext s; dsimp [h2]; ring,
      intervalIntegral.integral_const_mul]
  rw [← hsubst, intervalIntegral.integral_congr (fun s hs => by rw [hF_eq s (hsub_uIcc hs)])]
  change (∫ s in a..b, h1 s) = _; linarith [hftc, hsub_int]

private lemma majoranaU_tendsto_zero {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s) :
    Tendsto (majoranaU u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hcont_int : ContinuousOn (fun s => s * u s / (1 - s ^ 2 * u s)) (Set.Icc 0 (1 / 2)) :=
    ((continuousOn_id.mul (hcont.mono hsub)).div
      (continuousOn_const.sub ((continuousOn_id.pow 2).mul (hcont.mono hsub)))
      (fun s hs => (hden s ⟨hs.1, by linarith [hs.2]⟩).ne'))
  have hprim : ContinuousOn (majoranaU u) (Set.uIcc 0 (1 / 2)) := by
    simpa [majoranaU_def] using intervalIntegral.continuousOn_primitive_interval'
      (hcont_int.intervalIntegrable_of_Icc (by norm_num)) Set.left_mem_uIcc
  rw [Set.uIcc_of_le (by norm_num)] at hprim
  have hc : Tendsto (majoranaU u) (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := by
    simpa [majoranaU_zero] using (hprim 0 ⟨le_rfl, by norm_num⟩).tendsto
  rw [← nhdsWithin_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 2)]
  exact hc.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)

/-- Limit $x(t) \to 0^+$ as $t \to 0^+$. -/
theorem reconstructX1_tendsto_zero {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s) :
    Tendsto (reconstructX1 u) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hm := (majoranaU_tendsto_zero hcont hden).const_mul 2
    rw [mul_zero] at hm
    have hexp : Tendsto (fun t => Real.exp (2 * majoranaU u t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hm
    rw [Real.exp_zero] at hexp
    have hprod := ((tendsto_const_nhds (x := majoranaScale)).mul
      (tendsto_id_nhdsGT_zero.pow 2)).mul hexp
    rw [show (fun t => majoranaScale * t ^ 2 * Real.exp (2 * majoranaU u t)) =
      reconstructX1 u by ext t; exact (reconstructX1_apply u t).symm] at hprod
    simpa using hprod
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact reconstructX1_pos u ht

private lemma exp_neg_two_mul_majoranaU_eq {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (c : ℝ) :
    Real.exp (-2 * c * majoranaU u t) =
      (1 - t) ^ (c / gamma) *
        Real.exp (2 * c * ∫ t' in (0 : ℝ)..t,
          (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t'))) := by
  have hpart := majoranaUBar_partial_integral hcont hden ht
  have hU : majoranaU u t = -(1 / (2 * gamma)) * Real.log (1 - t) -
      ∫ t' in (0 : ℝ)..t, (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t')) := by
    linarith
  have hg_ne : gamma ≠ 0 := gamma_pos.ne'
  rw [hU, show -2 * c * (-(1 / (2 * gamma)) * Real.log (1 - t) -
        ∫ t' in (0 : ℝ)..t, (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t'))) =
      Real.log (1 - t) * (c / gamma) +
        (2 * c * ∫ t' in (0 : ℝ)..t,
          (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t'))) by
      field_simp [hg_ne]; ring,
    Real.exp_add, Real.rpow_def_of_pos (sub_pos.mpr ht.2)]

private lemma regularized_integral_tendsto {u : ℝ → ℝ}
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1) :
    Tendsto
      (fun t => ∫ t' in (0 : ℝ)..t,
        (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t')))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (majoranaUBar u)) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hprim
  have hc : Tendsto
      (fun t => ∫ t' in (0 : ℝ)..t,
        (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t')))
      (nhdsWithin 1 (Set.Icc 0 1)) (nhds (majoranaUBar u)) := by
    rw [majoranaUBar_def]; exact (hprim 1 ⟨zero_le_one, le_rfl⟩).tendsto
  rw [← nhdsWithin_Ioo_one (zero_lt_one : (0 : ℝ) < 1)]
  exact hc.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)

/-- Limit $x(t) \to +\infty$ as $t \to 1^-$. -/
theorem reconstructX1_tendsto_atTop {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1) :
    Tendsto (reconstructX1 u) (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1t : Tendsto (fun t : ℝ => 1 - t)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht
  have hrpow_top : Tendsto (fun t : ℝ => (1 - t) ^ (-(1 / gamma)))
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
    refine ((tendsto_rpow_atTop (div_pos one_pos gamma_pos)).comp
      (tendsto_inv_nhdsGT_zero.comp h1t)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    dsimp only [Function.comp]
    rw [Real.inv_rpow (sub_nonneg.mpr ht.le), ← Real.rpow_neg (sub_nonneg.mpr ht.le)]
  have hexp : Tendsto
      (fun t => Real.exp (-2 * ∫ t' in (0 : ℝ)..t,
        (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t'))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.exp (-2 * majoranaUBar u))) :=
    (Real.continuous_exp.tendsto _).comp ((regularized_integral_tendsto hint).const_mul (-2))
  have hpref_pos : 0 < majoranaScale * 1 ^ 2 * Real.exp (-2 * majoranaUBar u) :=
    mul_pos (mul_pos majoranaScale_pos (by norm_num)) (Real.exp_pos _)
  refine (Filter.Tendsto.pos_mul_atTop hpref_pos
    (((tendsto_const_nhds (x := majoranaScale)).mul (hid.pow 2)).mul hexp) hrpow_top).congr' ?_
  rw [← nhdsWithin_Ioo_one (zero_lt_one : (0 : ℝ) < 1)]
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [reconstructX1_apply, show (2 : ℝ) * majoranaU u t = -2 * (-1) * majoranaU u t by ring,
    exp_neg_two_mul_majoranaU_eq hcont hden ht (-1),
    show (2 : ℝ) * -1 = -2 by norm_num, show (-1 : ℝ) / gamma = -(1 / gamma) by ring]
  ring

/-- Automatic interval integrability of the right-hand side of `\label{eq:OA2a}` whenever
$k + 1 > 0$ and $3l > k + 1$. -/
theorem oa2a_rhs_intervalIntegrable {u : ℝ → ℝ} {k l : ℝ}
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hk : 0 < k + 1) (hkl : k + 1 < 3 * l) :
    IntervalIntegrable
      (fun t => t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t))
      volume 0 1 := by
  let g_tail : ℝ → ℝ := fun t => (1 - t) ^ ((3 * l - k - 1) / gamma) *
    Real.exp (2 * (3 * l - k - 1) * ∫ t' in (0 : ℝ)..t,
      (1 / (2 * gamma * (1 - t')) - t' * u t' / (1 - t' ^ 2 * u t')))
  have hexp_pos : 0 < (3 * l - k - 1) / gamma := div_pos (by linarith) gamma_pos
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hprim
  have htail_cont : ContinuousOn g_tail (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ((continuousOn_const.sub continuousOn_id).rpow_const
      (fun _ _ => Or.inr hexp_pos.le)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim))
  have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (2 * k + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * k + 1)
  refine (hrpow.mul_continuousOn htail_cont).congr_ae ?_
  have hne1 : ∀ᵐ t ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), t ≠ (1 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))
  filter_upwards [ae_restrict_mem measurableSet_uIoc, hne1] with t ht ht_ne1
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [exp_neg_two_mul_majoranaU_eq hcont hden ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne1⟩ (3 * l - k - 1)]

/-- Limit form of the Case (i) integral conversion as $(a, b) \to (0^+, 1^-)$
for $3l > k + 1 > 0$. -/
theorem oa2a_tendsto {u F : ℝ → ℝ} {k l : ℝ}
    (hk : 0 < k + 1) (hkl : k + 1 < 3 * l)
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s) :
    Tendsto
      (fun ab : ℝ × ℝ => ∫ x in reconstructX1 u ab.1..reconstructX1 u ab.2, x ^ k * F x ^ l)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 1 (Set.Iio 1))
      (nhds ((6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
        ∫ t in (0 : ℝ)..1, t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t))) := by
  have hint_rhs := oa2a_rhs_intervalIntegrable hcont hden hint hk hkl
  have hkl_ne : k - 3 * l + 1 ≠ 0 := by linarith
  let Bnd : ℝ → ℝ := fun t => (reconstructX1 u t) ^ (k - 3 * l + 1) / (k - 3 * l + 1) *
    ((reconstructX1 u t) ^ 3 * reconstructF1 u t) ^ l
  let C : ℝ := 6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)
  let h_rhs : ℝ → ℝ := fun t => t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t)
  have hBnd_zero : Tendsto Bnd (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hm := (majoranaU_tendsto_zero hcont hden).const_mul (-2 * (3 * l - k - 1))
    rw [mul_zero] at hm
    have hexp : Tendsto (fun t => Real.exp (-2 * (3 * l - k - 1) * majoranaU u t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hm
    rw [Real.exp_zero] at hexp
    have hlim := ((tendsto_const_nhds
      (x := -((12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)))).mul
      (tendsto_rpow_pos_nhdsGT_zero (p := 2 * k + 2) (by linarith))).mul hexp
    simp only [mul_zero, zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (oa2b_boundary_term_eq u ht).symm
  have hBnd_one : Tendsto Bnd (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hexp_pos : 0 < (3 * l - k - 1) / gamma := div_pos (by linarith) gamma_pos
    have ht_pow := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ))
      (Real.continuousAt_rpow_const 1 (2 * k + 2) (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at ht_pow
    have h1t_pow : Tendsto (fun t : ℝ => (1 - t) ^ ((3 * l - k - 1) / gamma))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => (1 - t) ^ ((3 * l - k - 1) / gamma)) :=
        (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hexp_pos.le)
      simpa [Real.zero_rpow hexp_pos.ne'] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ)) (hc.tendsto 1)
    have hexp := (Real.continuous_exp.tendsto (2 * (3 * l - k - 1) * majoranaUBar u)).comp
      ((regularized_integral_tendsto hint).const_mul (2 * (3 * l - k - 1)))
    have hlim := (((tendsto_const_nhds
      (x := -((12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)))).mul ht_pow).mul h1t_pow).mul hexp
    simp only [mul_zero, zero_mul] at hlim
    refine hlim.congr' ?_
    rw [← nhdsWithin_Ioo_one (zero_lt_one : (0 : ℝ) < 1)]
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp, Bnd]
    rw [oa2b_boundary_term_eq u ht.1,
      exp_neg_two_mul_majoranaU_eq hcont hden ht (3 * l - k - 1)]; ring
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint_rhs Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hprim
  have hint_a : Tendsto (fun a => ∫ s in (0 : ℝ)..a, h_rhs s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := (hprim 0 ⟨le_rfl, zero_le_one⟩).tendsto
    rw [intervalIntegral.integral_same] at ht
    rw [← nhdsWithin_Ioo_zero (zero_lt_one : (0 : ℝ) < 1)]
    exact ht.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hint_b : Tendsto (fun b => ∫ s in (0 : ℝ)..b, h_rhs s)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∫ s in (0 : ℝ)..1, h_rhs s)) := by
    rw [← nhdsWithin_Ioo_one (zero_lt_one : (0 : ℝ) < 1)]
    exact (hprim 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hcomb := (((hBnd_one.comp tendsto_snd).sub (hBnd_zero.comp tendsto_fst)).add
    (((hint_b.comp tendsto_snd).sub (hint_a.comp tendsto_fst)).const_mul C))
  rw [show 0 - 0 + C * ((∫ s in (0 : ℝ)..1, h_rhs s) - 0) =
    C * ∫ s in (0 : ℝ)..1, h_rhs s by ring] at hcomb
  refine hcomb.congr' ?_
  have hev_a : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), a ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with a h1 h2
    exact ⟨h1, h2⟩
  have hev_b : ∀ᶠ b in nhdsWithin (1 : ℝ) (Set.Iio 1), b ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with b h1 h2
    exact ⟨h2, h1⟩
  filter_upwards [hev_a.prod_mk hev_b] with ab hab
  obtain ⟨ha, hb⟩ := hab
  have hab_le : ab.1 ≤ ab.2 := by linarith [ha.2, hb.1]
  have hint_0a : IntervalIntegrable h_rhs volume 0 ab.1 :=
    hint_rhs.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha.1.le (by linarith [ha.2])))
  have hint_ab : IntervalIntegrable h_rhs volume ab.1 ab.2 := hint_rhs.mono_set (by
    rw [Set.uIcc_of_le hab_le, Set.uIcc_of_le zero_le_one]
    exact fun s hs => ⟨le_trans ha.1.le hs.1, le_trans hs.2 hb.2.le⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  rw [oa2a_interval_eq hcont hden hF_cont hF_eq ha.1 hab_le hb.2 hkl_ne]
  change Bnd ab.2 - Bnd ab.1 +
      C * ((∫ s in (0 : ℝ)..ab.2, h_rhs s) - (∫ s in (0 : ℝ)..ab.1, h_rhs s)) =
    Bnd ab.2 - Bnd ab.1 + C * (∫ s in ab.1..ab.2, h_rhs s)
  congr 1; congr 1; linarith [hsplit]

private lemma aecover_Ioc_Ioi_zero {a b : ℕ → ℝ}
    (ha_lim : Tendsto a atTop (nhds 0)) (hb_lim : Tendsto b atTop atTop) :
    AECover (volume.restrict (Set.Ioi 0)) atTop (fun n => Set.Ioc (a n) (b n)) where
  ae_eventually_mem := (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
    (ha_lim.eventually (eventually_lt_nhds hx)).and (hb_lim.eventually (eventually_ge_atTop x))
  measurableSet _ := measurableSet_Ioc

private lemma tendsto_one_div_nat_add_two_nhds :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
    (fun n => by dsimp only [Function.comp]; push_cast; ring)

private lemma tendsto_one_div_nat_add_two :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_nat_add_two_nhds,
    Eventually.of_forall fun n => Set.mem_Ioi.mpr (div_pos zero_lt_one (by positivity))⟩

private lemma tendsto_one_sub_one_div_nat_add_two :
    Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (nhdsWithin 1 (Set.Iio 1)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_nat_add_two_nhds,
    Eventually.of_forall fun n => ?_⟩
  have hpos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by positivity)
  exact Set.mem_Iio.mpr (by linarith)

/-- Improper integral form of the Case (i) conversion formula on $(0, \infty)$
for $3l > k + 1 > 0$. -/
theorem oa2a_integral_Ioi {u F : ℝ → ℝ} {k l : ℝ}
    (hk : 0 < k + 1) (hkl : k + 1 < 3 * l)
    (hcont : ContinuousOn u (Set.Icc 0 1))
    (hden : ∀ s ∈ Set.Ico 0 1, 0 < 1 - s ^ 2 * u s)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_pos : ∀ x ∈ Set.Ioi 0, 0 < F x)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s) :
    IntegrableOn (fun x => x ^ k * F x ^ l) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, x ^ k * F x ^ l) =
      (6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
        ∫ t in (0 : ℝ)..1, t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) := by
  let a : ℕ → ℝ := fun n => reconstructX1 u (1 / ((n : ℝ) + 2))
  let b : ℕ → ℝ := fun n => reconstructX1 u (1 - 1 / ((n : ℝ) + 2))
  have ha_mem : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hb_mem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := fun n =>
    ⟨by linarith [(ha_mem n).2], by linarith [(ha_mem n).1]⟩
  have hab : ∀ n : ℕ, a n ≤ b n := fun n => by
    have hmono : StrictMonoOn (reconstructX1 u) (Set.Ioo 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
        (fun s hs => (reconstructX1_hasDerivAt hcont hden hs).continuousAt.continuousWithinAt)
        (fun s hs => by rw [interior_Ioo] at hs; exact reconstructX1_deriv_pos hcont hden hs)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hhalf : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hmono.monotoneOn (ha_mem n) (hb_mem n) (by linarith)
  have hφ := aecover_Ioc_Ioi_zero
    (tendsto_nhdsWithin_iff.mp
      ((reconstructX1_tendsto_zero hcont hden).comp tendsto_one_div_nat_add_two)).1
    ((reconstructX1_tendsto_atTop hcont hden hint).comp tendsto_one_sub_one_div_nat_add_two)
  have hnng : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] (fun x => x ^ k * F x ^ l) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hF_pos x hx).le _)
  have hfi : ∀ n : ℕ, IntegrableOn (fun x => x ^ k * F x ^ l) (Set.Ioc (a n) (b n))
      (volume.restrict (Set.Ioi 0)) := fun n => by
    have ha_pos : 0 < a n := reconstructX1_pos u (ha_mem n).1
    have hsub : Set.Ioc (a n) (b n) ⊆ Set.Ioi 0 := fun x hx => lt_trans ha_pos hx.1
    have hsub_cc : Set.Icc (a n) (b n) ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le ha_pos hx.1
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    exact (((ContinuousOn.rpow_const continuousOn_id
      (fun x hx => Or.inl (hsub_cc hx).ne')).mul
      (ContinuousOn.rpow_const (hF_cont.mono hsub_cc)
        (fun x hx => Or.inl (hF_pos x (hsub_cc hx)).ne'))).intervalIntegrable_of_Icc (hab n)).1
  have htendsto : Tendsto
      (fun n : ℕ => ∫ x in Set.Ioc (a n) (b n), x ^ k * F x ^ l ∂(volume.restrict (Set.Ioi 0)))
      atTop
      (nhds ((6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
        ∫ t in (0 : ℝ)..1, t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t))) := by
    refine ((oa2a_tendsto hk hkl hcont hden hint hF_cont hF_eq).comp
      (tendsto_one_div_nat_add_two.prodMk tendsto_one_sub_one_div_nat_add_two)).congr (fun n => ?_)
    have hsub : Set.Ioc (a n) (b n) ⊆ Set.Ioi 0 :=
      fun x hx => lt_trans (reconstructX1_pos u (ha_mem n).1) hx.1
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      ← intervalIntegral.integral_of_le (hab n)]; rfl
  exact ⟨hφ.integrable_of_integral_tendsto_of_nonneg_ae _ hfi hnng htendsto,
    hφ.integral_eq_of_tendsto_of_nonneg_ae _ hnng hfi htendsto⟩

/-! ### Section 8.1: Benchmark Integrals (`\label{eq:OA3}`--`\label{eq:OA3b}`) -/

private lemma integral_Ioi_of_hasDerivAt_of_nonneg {h g : ℝ → ℝ} {l0 m : ℝ}
    (hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt h (g x) x)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x)
    (hlim0 : Tendsto h (nhdsWithin 0 (Set.Ioi 0)) (nhds l0))
    (hlimTop : Tendsto h atTop (nhds m)) :
    IntegrableOn g (Set.Ioi 0) ∧ (∫ x in Set.Ioi 0, g x) = m - l0 := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n => (n : ℝ) + 2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => by dsimp [a]; positivity
  have hab : ∀ n : ℕ, a n ≤ b n := fun n => by
    dsimp [a, b]; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ha_le : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hb_lim : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hφ := aecover_Ioc_Ioi_zero tendsto_one_div_nat_add_two_nhds hb_lim
  have hnng : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
    (ae_restrict_mem measurableSet_Ioi).mono hg_nonneg
  have hfi : ∀ n : ℕ,
      IntegrableOn g (Set.Ioc (a n) (b n)) (volume.restrict (Set.Ioi 0)) := fun n => by
    have hsub : Set.Ioc (a n) (b n) ⊆ Set.Ioi 0 := fun x hx => lt_trans (ha_pos n) hx.1
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    exact ((hg_cont.mono fun x (hx : x ∈ Set.Icc (a n) (b n)) =>
      lt_of_lt_of_le (ha_pos n) hx.1).intervalIntegrable_of_Icc (hab n)).1
  have htendsto : Tendsto
      (fun n : ℕ => ∫ x in Set.Ioc (a n) (b n), g x ∂(volume.restrict (Set.Ioi 0)))
      atTop (nhds (m - l0)) := by
    refine ((hlimTop.comp hb_lim).sub (hlim0.comp tendsto_one_div_nat_add_two)).congr (fun n => ?_)
    have hsub : Set.Ioc (a n) (b n) ⊆ Set.Ioi 0 := fun x hx => lt_trans (ha_pos n) hx.1
    have hsub_uIcc : Set.uIcc (a n) (b n) ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le (hab n)]; exact fun x hx => lt_of_lt_of_le (ha_pos n) hx.1
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      ← intervalIntegral.integral_of_le (hab n)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hderiv x (hsub_uIcc hx)) ((hg_cont.mono hsub_uIcc).intervalIntegrable)).symm
  exact ⟨hφ.integrable_of_integral_tendsto_of_nonneg_ae (m - l0) hfi hnng htendsto,
    hφ.integral_eq_of_tendsto_of_nonneg_ae (m - l0) hnng hfi htendsto⟩

private lemma neutral_tf_x_cube_mul_tendsto_atTop {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (fun x : ℝ => x ^ 3 * F x) atTop (nhds 144) := by
  have h1 : Tendsto (fun x : ℝ => 1 - x ^ 3 * F x / 144) atTop (nhds 0) := by
    have hprod := hF.asymptotic_beta.mul (tendsto_rpow_neg_atTop gamma_pos)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [mul_assoc, rpow_self_mul_rpow_neg hx, mul_one]
  have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (144 : ℝ)
  rw [sub_zero, mul_one] at hmul; exact hmul.congr (fun x => by ring)

private lemma neutral_tf_tendsto_zero_atTop {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto F atTop (nhds 0) := by
  have hFlim := (neutral_tf_x_cube_mul_tendsto_atTop hF).mul
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3))
  rw [mul_zero] at hFlim
  refine hFlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_natCast x 3, Nat.cast_ofNat, mul_comm (x ^ (3 : ℝ)), mul_assoc,
    rpow_self_mul_rpow_neg hx, mul_one]

private lemma neutral_tf_x_mul_deriv_tendsto_atTop {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (fun x : ℝ => x * deriv F x) atTop (nhds 0) := by
  have hF0 := neutral_tf_tendsto_zero_atTop hF
  have hderiv_mono : MonotoneOn (deriv F) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hF.isTFOn.hasDerivAt_deriv_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        exact (hF.isTFOn.hasDerivAt_deriv_deriv hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hF.isTFOn.second_deriv_of_pos hx (hF.pos hx.le)).deriv]
        exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hF.pos hx.le).le _))
  have hF_half : Tendsto (fun x : ℝ => -2 * F (x / 2)) atTop (nhds 0) := by
    simpa using (hF0.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul
      (-2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hF_half tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx2_pos : 0 < x / 2 := half_pos hx
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) (half_lt_self hx)
      (fun y hy =>
        (hF.isTFOn.hasDerivAt_first (lt_of_lt_of_le hx2_pos hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hF.isTFOn.hasDerivAt_first (lt_trans hx2_pos hy.1))
    rw [show x - x / 2 = x / 2 by ring] at hslope
    have hF_pos : 0 < F x := hF.pos hx.le
    have h2 := (div_le_iff₀ hx2_pos).mp
      (by rw [hslope]; exact div_le_div_of_nonneg_right (by linarith) hx2_pos.le :
        -F (x / 2) / (x / 2) ≤ deriv F c)
    have hcx := mul_le_mul_of_nonneg_left (hderiv_mono (lt_trans hx2_pos hc.1) hx hc.2.le) hx.le
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos hx.le (hF.deriv_neg hx).le

private lemma neutral_tf_deriv_tendsto_atTop {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (deriv F) atTop (nhds 0) := by
  have hprod := (neutral_tf_x_mul_deriv_tendsto_atTop hF).mul tendsto_inv_atTop_zero
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxne : x ≠ 0 := hx.ne'
  field_simp [hxne]

private lemma neutral_tf_x_half_F_five_halves_tendsto_atTop {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (fun x : ℝ => x ^ ((1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) atTop (nhds 0) := by
  have hpow52 := (Real.continuousAt_rpow_const 144 (5 / 2) (Or.inl (by norm_num))).tendsto.comp
    (neutral_tf_x_cube_mul_tendsto_atTop hF)
  have hprod := hpow52.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7))
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp]
  rw [Real.mul_rpow (pow_nonneg hx.le 3) (hF.pos hx.le).le,
    ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
  have hx_comb : x ^ ((3 : ℕ) * (5 / 2 : ℝ)) * x ^ (-(7 : ℝ)) = x ^ ((1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hx]; congr 1; norm_num
  rw [mul_comm (x ^ ((3 : ℕ) * (5 / 2 : ℝ))), mul_assoc, mul_comm (F x ^ _), hx_comb]

private lemma neutral_tf_tendsto_one_zero {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hc := (hF.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).tendsto
  rw [hF.at_zero] at hc; exact hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

private lemma neutral_tf_rpow_tendsto_zero {F : ℝ → ℝ} {B beta p : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (fun x : ℝ => F x ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have ht := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp
    (neutral_tf_tendsto_one_zero hF)
  rwa [Real.one_rpow] at ht

private lemma neutral_tf_continuousOn_Ioi {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) : ContinuousOn F (Set.Ioi 0) :=
  hF.continuousOn.mono Set.Ioi_subset_Ici_self

private lemma neutral_tf_x_rpow_F_rpow_continuousOn {F : ℝ → ℝ} {B beta p q : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    ContinuousOn (fun x => x ^ p * F x ^ q) (Set.Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id (fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) => Or.inl hx.ne')).mul
    (ContinuousOn.rpow_const (neutral_tf_continuousOn_Ioi hF)
      (fun _ hx => Or.inl (hF.pos hx.le).ne'))

private lemma neutral_tf_x_rpow_F_rpow_nonneg {F : ℝ → ℝ} {B beta p q : ℝ}
    (hF : IsNeutralTFSolution F B beta) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    0 ≤ x ^ p * F x ^ q :=
  mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hF.pos hx.le).le _)

private lemma mul_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x * x ^ (-(1 / 2 : ℝ)) = x ^ ((1 / 2 : ℝ)) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; norm_num

private lemma mul_rpow_three_halves {y : ℝ} (hy : 0 < y) :
    y * y ^ ((3 / 2 : ℝ)) = y ^ ((5 / 2 : ℝ)) := by
  conv_lhs => arg 1; rw [← Real.rpow_one y]
  rw [← Real.rpow_add hy]; congr 1; norm_num

private lemma oa2a_convert_benchmark {F u : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) (hu : IsMajoranaCase1Solution u B)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s)
    (k l : ℝ) (hk : 0 < k + 1) (hkl : k + 1 < 3 * l) :
    (∫ x in Set.Ioi 0, x ^ k * F x ^ l) =
      (6 * l * (12 : ℝ) ^ (2 * (k + 1) / 3) / (3 * l - k - 1)) *
        ∫ t in (0 : ℝ)..1, t ^ (2 * k + 1) * Real.exp (-2 * (3 * l - k - 1) * majoranaU u t) :=
  (oa2a_integral_Ioi (k := k) (l := l) hk hkl hu.continuousOn (fun _ hs => hu.denom_pos hs) hint
    (neutral_tf_continuousOn_Ioi hF) (fun _ hx => hF.pos hx.le) hF_eq).2

/-- Benchmark identity `\label{eq:OA3}`:
$u(0) = \left(\frac{16}{3}\right)^{1/3} B = \frac{7}{5}\left(\frac{16}{3}\right)^{1/3}
\int_0^\infty x^{-1/2} F(x)^{5/2}\,dx = 12 \int_0^1 e^{-14 U(t)}\,dt$. -/
theorem oa3_benchmark {F u : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta)
    (hu : IsMajoranaCase1Solution u B)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s) :
    u 0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B ∧
    (7 / 5 : ℝ) * (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
      (∫ x in Set.Ioi 0, x ^ (-(1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) =
      (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B ∧
    12 * (∫ t in (0 : ℝ)..1, Real.exp (-14 * majoranaU u t)) =
      (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B := by
  let Φ1 : ℝ → ℝ := fun x =>
    5 * F x * deriv F x - 5 * x * deriv F x ^ 2 + 4 * x * F x * deriv (deriv F) x
  have hΦ1_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      Φ1 x = 5 * F x * deriv F x - 5 * x * deriv F x ^ 2 +
        4 * x ^ ((1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ)) := by
    intro x hx; have hF_pos : 0 < F x := hF.pos hx.le; dsimp [Φ1]
    rw [(hF.isTFOn.second_deriv_of_pos hx hF_pos).deriv,
      show 4 * x * F x * (x ^ (-(1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) =
        4 * (x * x ^ (-(1 / 2 : ℝ))) * (F x * F x ^ ((3 / 2 : ℝ))) by ring,
      mul_rpow_neg_half hx, mul_rpow_three_halves hF_pos]
  have hlim0 : Tendsto Φ1 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-5 * B)) := by
    have hF0 := neutral_tf_tendsto_one_zero hF; have hdF0 := hF.deriv_at_zero
    have hcomb :=
      (((tendsto_const_nhds (x := (5 : ℝ))).mul hF0).mul hdF0).sub
        (((tendsto_const_nhds (x := (5 : ℝ))).mul tendsto_id_nhdsGT_zero).mul (hdF0.pow 2)) |>.add
        (((tendsto_const_nhds (x := (4 : ℝ))).mul
          (tendsto_rpow_pos_nhdsGT_zero (p := (1 / 2 : ℝ)) (by norm_num))).mul
          (neutral_tf_rpow_tendsto_zero (p := (5 / 2 : ℝ)) hF))
    rw [show (5 : ℝ) * 1 * (-B) - 5 * 0 * (-B) ^ 2 + 4 * 0 * 1 = -5 * B by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx; exact (hΦ1_eq x hx).symm
  have hlimTop : Tendsto Φ1 atTop (nhds 0) := by
    have hcomb :=
      (((tendsto_const_nhds (x := (5 : ℝ))).mul (neutral_tf_tendsto_zero_atTop hF)).mul
        (neutral_tf_deriv_tendsto_atTop hF)).sub
        (((tendsto_const_nhds (x := (5 : ℝ))).mul (neutral_tf_x_mul_deriv_tendsto_atTop hF)).mul
          (neutral_tf_deriv_tendsto_atTop hF)) |>.add
        ((neutral_tf_x_half_F_five_halves_tendsto_atTop hF).const_mul (4 : ℝ))
    simp only [mul_zero, sub_self, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [hΦ1_eq x hx]; ring
  obtain ⟨_, hint_val⟩ := integral_Ioi_of_hasDerivAt_of_nonneg
    (fun x hx => tf_differential_identity_one hx (hF.pos hx.le) hF.isTFOn)
    (((continuousOn_const (c := (7 : ℝ))).mul
      (neutral_tf_x_rpow_F_rpow_continuousOn (p := -(1 / 2 : ℝ)) (q := (5 / 2 : ℝ)) hF)).congr
      (fun _ _ => by dsimp only [Pi.mul_apply]; ring))
    (fun x hx => by
      rw [mul_assoc]; exact mul_nonneg (by norm_num)
        (neutral_tf_x_rpow_F_rpow_nonneg (p := -(1 / 2 : ℝ)) (q := (5 / 2 : ℝ)) hF hx))
    hlim0 hlimTop
  have hmul7 : (∫ x in Set.Ioi 0, 7 * x ^ (-(1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) =
      7 * ∫ x in Set.Ioi 0, x ^ (-(1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ)) := by
    rw [show (fun x => 7 * x ^ (-(1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) =
        fun x => (7 : ℝ) • (x ^ (-(1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) by
      ext x; simp [smul_eq_mul, mul_assoc], MeasureTheory.integral_smul]; rfl
  have hid1 : (7 / 5 : ℝ) * (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
      (∫ x in Set.Ioi 0, x ^ (-(1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) =
      (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B := by
    rw [show (∫ x in Set.Ioi 0, x ^ (-(1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) = (5 / 7 : ℝ) * B by
      linarith [hint_val, hmul7]]; ring
  have hoa2a := oa2a_convert_benchmark hF hu hint hF_eq (-(1 / 2 : ℝ)) (5 / 2 : ℝ)
    (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_congr (fun t _ => by
    rw [show (2 * (-(1 / 2 : ℝ)) + 1) = 0 by norm_num,
      show -2 * (3 * (5 / 2 : ℝ) - -(1 / 2 : ℝ) - 1) = -14 by norm_num,
      Real.rpow_zero, one_mul])] at hoa2a
  have hcoeff12 : (7 / 5 : ℝ) * (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
      (6 * (5 / 2 : ℝ) * (12 : ℝ) ^ (2 * (-(1 / 2 : ℝ) + 1) / 3) /
        (3 * (5 / 2 : ℝ) - -(1 / 2 : ℝ) - 1)) = 12 := by
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ) + 1) / 3 = (1 / 3 : ℝ) by norm_num]
    calc (7 / 5 : ℝ) * (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
          (6 * (5 / 2 : ℝ) * (12 : ℝ) ^ ((1 / 3 : ℝ)) / (3 * (5 / 2 : ℝ) - -(1 / 2 : ℝ) - 1))
        = 3 * ((16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * (12 : ℝ) ^ ((1 / 3 : ℝ))) := by ring
      _ = 12 := by rw [sixteen_thirds_mul_twelve_rpow_one_third]; ring
  exact ⟨hu.at_zero, hid1, by rw [← hid1, hoa2a, ← mul_assoc, hcoeff12]⟩

/-- Benchmark identity `\label{eq:OA3a}`:
$\int_0^\infty x^{1/2} F(x)^{3/2}\,dx = 1 = 36 \int_0^1 t^2 e^{-6 U(t)}\,dt$. -/
theorem oa3a_benchmark {F u : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta)
    (hu : IsMajoranaCase1Solution u B)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s) :
    (∫ x in Set.Ioi 0, x ^ ((1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) = 1 ∧
    36 * (∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-6 * majoranaU u t)) = 1 := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y => y * deriv F y - F y)
        (x ^ ((1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) x := fun x hx => by
    refine (((hasDerivAt_id x).mul (hF.isTFOn.second_deriv_of_pos hx (hF.pos hx.le))).sub
      (hF.isTFOn.hasDerivAt_first hx)).congr_deriv ?_
    dsimp only [id_eq]
    rw [show 1 * deriv F x + x * (x ^ (-(1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) - deriv F x =
      (x * x ^ (-(1 / 2 : ℝ))) * F x ^ ((3 / 2 : ℝ)) by ring, mul_rpow_neg_half hx]
  have hlim0 : Tendsto (fun x => x * deriv F x - F x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hcomb := (tendsto_id_nhdsGT_zero.mul hF.deriv_at_zero).sub (neutral_tf_tendsto_one_zero hF)
    rwa [show (0 : ℝ) * (-B) - 1 = -1 by ring] at hcomb
  have hlimTop : Tendsto (fun x => x * deriv F x - F x) atTop (nhds 0) := by
    have hcomb := (neutral_tf_x_mul_deriv_tendsto_atTop hF).sub (neutral_tf_tendsto_zero_atTop hF)
    rwa [sub_zero] at hcomb
  obtain ⟨_, hint_val⟩ := integral_Ioi_of_hasDerivAt_of_nonneg hderiv
    (neutral_tf_x_rpow_F_rpow_continuousOn hF) (fun _ hx => neutral_tf_x_rpow_F_rpow_nonneg hF hx)
    hlim0 hlimTop
  have hid1 : (∫ x in Set.Ioi 0, x ^ ((1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) = 1 := by linarith
  have hoa2a := oa2a_convert_benchmark hF hu hint hF_eq (1 / 2 : ℝ) (3 / 2 : ℝ)
    (by norm_num) (by norm_num)
  have hcoeff36 : 6 * (3 / 2 : ℝ) * (12 : ℝ) ^ (2 * ((1 / 2 : ℝ) + 1) / 3) /
      (3 * (3 / 2 : ℝ) - (1 / 2 : ℝ) - 1) = 36 := by
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) + 1) / 3 = (1 : ℝ) by norm_num, Real.rpow_one]; norm_num
  rw [hid1, hcoeff36, intervalIntegral.integral_congr (fun t _ => by
    rw [show (2 * (1 / 2 : ℝ) + 1) = (2 : ℕ) by norm_num,
      show -2 * (3 * (3 / 2 : ℝ) - 1 / 2 - 1) = -6 by norm_num, Real.rpow_natCast])] at hoa2a
  exact ⟨hid1, hoa2a.symm⟩

/-- Benchmark identity `\label{eq:OA3b}`:
$u(0) = \left(\frac{16}{3}\right)^{1/3} B = \left(\frac{16}{3}\right)^{1/3}
\int_0^\infty x^{-1/2} F(x)^{3/2}\,dx = 9 \int_0^1 e^{-8 U(t)}\,dt$. -/
theorem oa3b_benchmark {F u : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta)
    (hu : IsMajoranaCase1Solution u B)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s) :
    u 0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B ∧
    (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
      (∫ x in Set.Ioi 0, x ^ (-(1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) =
      (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B ∧
    9 * (∫ t in (0 : ℝ)..1, Real.exp (-8 * majoranaU u t)) =
      (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B := by
  obtain ⟨_, hint_val⟩ := integral_Ioi_of_hasDerivAt_of_nonneg
    (fun x hx => hF.isTFOn.second_deriv_of_pos hx (hF.pos hx.le))
    (neutral_tf_x_rpow_F_rpow_continuousOn hF) (fun _ hx => neutral_tf_x_rpow_F_rpow_nonneg hF hx)
    hF.deriv_at_zero (neutral_tf_deriv_tendsto_atTop hF)
  have hid1 : (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
      (∫ x in Set.Ioi 0, x ^ (-(1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) =
      (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B := by
    rw [show (∫ x in Set.Ioi 0, x ^ (-(1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) = B by linarith]
  have hoa2a := oa2a_convert_benchmark hF hu hint hF_eq (-(1 / 2 : ℝ)) (3 / 2 : ℝ)
    (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_congr (fun t _ => by
    rw [show (2 * (-(1 / 2 : ℝ)) + 1) = 0 by norm_num,
      show -2 * (3 * (3 / 2 : ℝ) - -(1 / 2 : ℝ) - 1) = -8 by norm_num,
      Real.rpow_zero, one_mul])] at hoa2a
  have hcoeff9 : (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
      (6 * (3 / 2 : ℝ) * (12 : ℝ) ^ (2 * (-(1 / 2 : ℝ) + 1) / 3) /
        (3 * (3 / 2 : ℝ) - -(1 / 2 : ℝ) - 1)) = 9 := by
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ) + 1) / 3 = (1 / 3 : ℝ) by norm_num]
    calc (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) *
          (6 * (3 / 2 : ℝ) * (12 : ℝ) ^ ((1 / 3 : ℝ)) / (3 * (3 / 2 : ℝ) - -(1 / 2 : ℝ) - 1))
        = (9 / 4 : ℝ) * ((16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * (12 : ℝ) ^ ((1 / 3 : ℝ))) := by ring
      _ = 9 := by rw [sixteen_thirds_mul_twelve_rpow_one_third]; ring
  exact ⟨hu.at_zero, hid1, by rw [← hid1, hoa2a, ← mul_assoc, hcoeff9]⟩

/-- Identity `\label{eq:OA6}` relating $\int_0^\infty (-F'(x))^3\,dx$ to $B^2$ and
$\int_0^\infty F(x)^4\,dx$ via the third differential identity in `\label{eq:TF-id}`. -/
theorem oa6_integral_neg_deriv_cube {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    (∫ x in Set.Ioi 0, (-deriv F x) ^ 3) =
      (3 / 13 : ℝ) * B ^ 2 - (12 / 13 : ℝ) * ∫ x in Set.Ioi 0, F x ^ 4 := by
  let Φ3 : ℝ → ℝ := fun x =>
    12 * x * F x * deriv F x * deriv (deriv F) x -
      3 * F x * deriv F x ^ 2 - 10 * x * deriv F x ^ 3
  have hΦ3_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      Φ3 x = 12 * (x ^ ((1 / 2 : ℝ)) * F x ^ ((5 / 2 : ℝ))) * deriv F x -
        3 * F x * deriv F x ^ 2 - 10 * (x * deriv F x) * deriv F x ^ 2 := by
    intro x hx; have hF_pos : 0 < F x := hF.pos hx.le; dsimp [Φ3]
    rw [(hF.isTFOn.second_deriv_of_pos hx hF_pos).deriv,
      show 12 * x * F x * deriv F x * (x ^ (-(1 / 2 : ℝ)) * F x ^ ((3 / 2 : ℝ))) -
          3 * F x * deriv F x ^ 2 - 10 * x * deriv F x ^ 3 =
        12 * ((x * x ^ (-(1 / 2 : ℝ))) * (F x * F x ^ ((3 / 2 : ℝ)))) * deriv F x -
          3 * F x * deriv F x ^ 2 - 10 * (x * deriv F x) * deriv F x ^ 2 by ring,
      mul_rpow_neg_half hx, mul_rpow_three_halves hF_pos]
  have hlim0 : Tendsto Φ3 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-3 * B ^ 2)) := by
    have hF0 := neutral_tf_tendsto_one_zero hF; have hdF0 := hF.deriv_at_zero
    have hcomb :=
      ((((tendsto_const_nhds (x := (12 : ℝ))).mul
        ((tendsto_rpow_pos_nhdsGT_zero (p := (1 / 2 : ℝ)) (by norm_num)).mul
          (neutral_tf_rpow_tendsto_zero (p := (5 / 2 : ℝ)) hF))).mul hdF0).sub
        (((tendsto_const_nhds (x := (3 : ℝ))).mul hF0).mul (hdF0.pow 2))).sub
        (((tendsto_const_nhds (x := (10 : ℝ))).mul (tendsto_id_nhdsGT_zero.mul hdF0)).mul
          (hdF0.pow 2))
    rw [show (12 : ℝ) * (0 * 1) * (-B) - 3 * 1 * (-B) ^ 2 - 10 * (0 * (-B)) * (-B) ^ 2 =
      -3 * B ^ 2 by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx; exact (hΦ3_eq x hx).symm
  have hlimTop : Tendsto Φ3 atTop (nhds 0) := by
    have hdF0 := neutral_tf_deriv_tendsto_atTop hF
    have hcomb :=
      ((((tendsto_const_nhds (x := (12 : ℝ))).mul
        (neutral_tf_x_half_F_five_halves_tendsto_atTop hF)).mul hdF0).sub
        (((tendsto_const_nhds (x := (3 : ℝ))).mul (neutral_tf_tendsto_zero_atTop hF)).mul
          (hdF0.pow 2))).sub
        (((tendsto_const_nhds (x := (10 : ℝ))).mul (neutral_tf_x_mul_deriv_tendsto_atTop hF)).mul
          (hdF0.pow 2))
    simp only [mul_zero, zero_mul, sub_self] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (hΦ3_eq x hx).symm
  have hdF_cont : ContinuousOn (deriv F) (Set.Ioi 0) := fun _x hx =>
    (hF.isTFOn.hasDerivAt_deriv_deriv hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun x => 12 * F x ^ 4 - 13 * deriv F x ^ 3) (Set.Ioi 0) :=
    (continuousOn_const.mul ((neutral_tf_continuousOn_Ioi hF).pow 4)).sub
      (continuousOn_const.mul (hdF_cont.pow 3))
  have hg_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 12 * F x ^ 4 - 13 * deriv F x ^ 3 := by
    intro x hx
    have h1 : 0 ≤ F x ^ 4 := pow_nonneg (hF.pos hx.le).le 4
    have h3 : deriv F x ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (hF.deriv_neg hx).le
    linarith
  obtain ⟨hint_comb, hint_val⟩ := integral_Ioi_of_hasDerivAt_of_nonneg
    (fun x hx => tf_differential_identity_three hx (hF.pos hx.le) hF.isTFOn)
    hg_cont hg_nonneg hlim0 hlimTop
  have hint_F4 : IntegrableOn (fun x => F x ^ 4) (Set.Ioi 0) := by
    have h12 : IntegrableOn (fun x => 12 * F x ^ 4) (Set.Ioi 0) := by
      refine hint_comb.mono'
        ((continuousOn_const.mul ((neutral_tf_continuousOn_Ioi hF).pow 4)).aestronglyMeasurable
          measurableSet_Ioi) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      have h1 : 0 ≤ 12 * F x ^ 4 := mul_nonneg (by norm_num) (pow_nonneg (hF.pos hx.le).le 4)
      have h2 : deriv F x ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (hF.deriv_neg hx).le
      rw [Real.norm_of_nonneg h1]; linarith
    simpa [IntegrableOn, mul_assoc] using h12.const_mul (1 / 12 : ℝ)
  have hint_d3 : IntegrableOn (fun x => (-deriv F x) ^ 3) (Set.Ioi 0) := by
    rw [show (fun x => (-deriv F x) ^ 3) =
      fun x => (1 / 13 : ℝ) * ((12 * F x ^ 4 - 13 * deriv F x ^ 3) - 12 * F x ^ 4) by ext x; ring]
    exact (hint_comb.sub (hint_F4.const_mul 12)).const_mul (1 / 13 : ℝ)
  have hlin : (∫ x in Set.Ioi 0, (12 * F x ^ 4 - 13 * deriv F x ^ 3)) =
      12 * (∫ x in Set.Ioi 0, F x ^ 4) + 13 * (∫ x in Set.Ioi 0, (-deriv F x) ^ 3) := by
    rw [show (fun x => 12 * F x ^ 4 - 13 * deriv F x ^ 3) =
        fun x => 12 * F x ^ 4 + 13 * (-deriv F x) ^ 3 by ext x; ring,
      MeasureTheory.integral_add (hint_F4.const_mul 12) (hint_d3.const_mul 13),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  linarith [hint_val, hlin]

end Papers.arxiv_2603_29482
