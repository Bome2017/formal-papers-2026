module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.AnalyticFkr
public import Papers.arxiv_2601_20039.Defs

import Papers.arxiv_2601_20039.StrongLowerBounds
import Papers.arxiv_2601_20039.TypicalCase

/-!
# Dual Worst-Case Confinement Lower Bounds (`CR:all_lower_bounds_dual`, §4)

Formalization of Corollary `\label{CR:all_lower_bounds_dual}` (`main.tex`, lines 4177–4449) from
Vedat Levi Alev and Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*
(`arXiv:2601.20039`), obtained by applying primal worst-case confinement lower bounds to the
transpose dual hypergraph `H.dual` via confiner duality (`IsConfiner.dual`):

1. **Item `(i*)`** (`isConfiner_dual_lower_bound_i`): under `1 ≤ r * k` and
   `4 * k / (p * (1 - p)) ≤ |V|`, any `(ε, p)`-confiner (`ε, p ∈ (0, 1)`) satisfies
   `ε ≥ 1 - (1 - p) ^ (1 / (r * k)) - 2 * k / (e * p * (1 - p) * |V|)`.
2. **Explicit polynomial constants** (`dualStrongerC`, `dualStrongerN`, `dualStrongestC`,
   `dualStrongestN`) instantiating the `poly(r, k, 1 / p, 1 / (1 - p))` factors with `-39 / 500`.
3. **Item `(ii*)`** (`isConfiner_dual_lower_bound_ii`): for hypergraphs with no empty hyperedges
   and `dualStrongerN r k p ≤ |V|`,
   `ε ≥ 1 - f_kr_inv (r * k) (3 / r) (1 - p) - dualStrongerC r k p * |V| ^ (-(39 / 500))`.
4. **Item `(iii*)`** (`isConfiner_dual_lower_bound_iii`): for minimum uniformity `≥ 3` and
   `dualStrongestN r k p ≤ |V|`,
   `ε ≥ 1 - f_kr_inv (r * k) (1 / r) (1 - p) - dualStrongestC r k p * |V| ^ (-(39 / 500))`.

## Main declarations

- `dualStrongerC`, `dualStrongerN`, `dualStrongestC`, `dualStrongestN` (with `_def` and `_pos`)
- `isConfiner_dual_lower_bound_i`, `isConfiner_dual_lower_bound_ii`,
  `isConfiner_dual_lower_bound_iii`

## Source correspondence

`main.tex` (`arXiv:2601.20039`, §4, lines 4177–4449):
`\label{CR:all_lower_bounds_dual}`, items `(i*)`, `(ii*)`, and `(iii*)` (shared `ε, p ∈ (0, 1)` and
`1 ≤ r * k` hypotheses come from `\label{CR:all_lower_bounds}`).
-/

public section

namespace Papers.arxiv_2601_20039

open scoped Finset

noncomputable section

/-! ### Section 1: Explicit polynomial constants for items `(ii*)` and `(iii*)` -/

section DualConstants

/-- Explicit polynomial error coefficient `C_{(ii*)}(r, k, p)` in
`\label{CR:all_lower_bounds_dual}` item `(ii*)`. -/
def dualStrongerC (r k p : ℝ) : ℝ :=
  189600 * r ^ 7 * k ^ 9 * (1 - p)⁻¹ ^ 3

lemma dualStrongerC_def (r k p : ℝ) :
    dualStrongerC r k p = 189600 * r ^ 7 * k ^ 9 * (1 - p)⁻¹ ^ 3 := by rfl

/-- Explicit polynomial vertex-count threshold `N_{(ii*)}(r, k, p)` in
`\label{CR:all_lower_bounds_dual}` item `(ii*)`. -/
def dualStrongerN (r k p : ℝ) : ℝ :=
  (192 * 10 ^ 6 * (3 ^ 9) ^ 5 * 3 : ℝ) * (r ^ 4) ^ 6 * (k ^ 9) ^ 7 * k ^ 8 *
      p⁻¹ ^ 6 * (1 - p)⁻¹ ^ 6 +
    (1 + 126400 * r ^ 7 * k ^ 8 * p⁻¹ * (1 - p)⁻¹ ^ 3) ^ 13

lemma dualStrongerN_def (r k p : ℝ) :
    dualStrongerN r k p =
      (192 * 10 ^ 6 * 3 ^ 46 : ℝ) * r ^ 24 * k ^ 71 * p⁻¹ ^ 6 * (1 - p)⁻¹ ^ 6 +
        (1 + 126400 * r ^ 7 * k ^ 8 * p⁻¹ * (1 - p)⁻¹ ^ 3) ^ 13 := by
  unfold dualStrongerN; ring

/-- Explicit polynomial error coefficient `C_{(iii*)}(r, k, p)` in
`\label{CR:all_lower_bounds_dual}` item `(iii*)`. -/
def dualStrongestC (r k p : ℝ) : ℝ :=
  63200 * r ^ 7 * k ^ 9 * (1 - p)⁻¹ ^ 3

lemma dualStrongestC_def (r k p : ℝ) :
    dualStrongestC r k p = 63200 * r ^ 7 * k ^ 9 * (1 - p)⁻¹ ^ 3 := by rfl

/-- Explicit polynomial vertex-count threshold `N_{(iii*)}(r, k, p)` in
`\label{CR:all_lower_bounds_dual}` item `(iii*)`. -/
def dualStrongestN (r k p : ℝ) : ℝ :=
  972800000 * r ^ 20 * k ^ 34 * p⁻¹ ^ 7 * (1 - p)⁻¹ ^ 13 +
    (1 + 126400 * r ^ 7 * k ^ 8 * p⁻¹ * (1 - p)⁻¹ ^ 3) ^ 13

lemma dualStrongestN_def (r k p : ℝ) :
    dualStrongestN r k p =
      972800000 * r ^ 20 * k ^ 34 * p⁻¹ ^ 7 * (1 - p)⁻¹ ^ 13 +
        (1 + 126400 * r ^ 7 * k ^ 8 * p⁻¹ * (1 - p)⁻¹ ^ 3) ^ 13 := by rfl

/-- Positivity of `dualStrongerC r k p` for `0 < r`, `1 ≤ k`, and `p ∈ (0, 1)`. -/
lemma dualStrongerC_pos {r k p : ℝ} (hr : 0 < r) (hk : 1 ≤ k) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < dualStrongerC r k p := by
  have := zero_lt_one.trans_le hk; have := sub_pos.mpr hp.2; rw [dualStrongerC_def]; positivity

/-- Positivity of `dualStrongerN r k p` for `0 < r`, `1 ≤ k`, and `p ∈ (0, 1)`. -/
lemma dualStrongerN_pos {r k p : ℝ} (hr : 0 < r) (hk : 1 ≤ k) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < dualStrongerN r k p := by
  have := zero_lt_one.trans_le hk; have := hp.1; have := sub_pos.mpr hp.2
  rw [dualStrongerN_def]; positivity

/-- Positivity of `dualStrongestC r k p` for `0 < r`, `1 ≤ k`, and `p ∈ (0, 1)`. -/
lemma dualStrongestC_pos {r k p : ℝ} (hr : 0 < r) (hk : 1 ≤ k) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < dualStrongestC r k p := by
  have := zero_lt_one.trans_le hk; have := sub_pos.mpr hp.2; rw [dualStrongestC_def]; positivity

/-- Positivity of `dualStrongestN r k p` for `0 < r`, `1 ≤ k`, and `p ∈ (0, 1)`. -/
lemma dualStrongestN_pos {r k p : ℝ} (hr : 0 < r) (hk : 1 ≤ k) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < dualStrongestN r k p := by
  have := zero_lt_one.trans_le hk; have := hp.1; have := sub_pos.mpr hp.2
  rw [dualStrongestN_def]; positivity

end DualConstants

/-! ### Section 2: Duality helpers and item `(i*)` (`isConfiner_dual_lower_bound_i`) -/

section ItemOne

variable {V E : Type*}

private lemma dual_params (H : MultiHypergraph V E)
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    (#H.dual.verts : ℝ) = sparsity H * (#H.verts : ℝ) ∧
      avgUniformity H.dual = sparsity H * avgUniformity H ∧
      sparsity H.dual = 1 / sparsity H :=
  ⟨by rw [MultiHypergraph.dual_verts, sparsity_def,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr hV)).ne'],
    by rw [avgUniformity_dual, avgDegree_eq_sparsity_mul_avgUniformity hV hE],
    by rw [sparsity_def, MultiHypergraph.dual_edges, MultiHypergraph.dual_verts, sparsity_def,
      one_div_div]⟩

private lemma le_avgUniformity_of_forall_card_inc {H : MultiHypergraph V E}
    (hE : H.edges.Nonempty) {m : ℕ} (hm : ∀ e ∈ H.edges, m ≤ #(H.inc e)) :
    (m : ℝ) ≤ avgUniformity H := by
  rw [avgUniformity_def, le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hE))]
  calc (m : ℝ) * (#H.edges : ℝ)
      = ∑ _e ∈ H.edges, (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ H.edges, (#(H.inc e) : ℝ) :=
        Finset.sum_le_sum fun e he ↦ Nat.cast_le.mpr (hm e he)

private lemma le_mul_of_inv_mul_le {r X n : ℝ} (hr : 0 < r) (h : r⁻¹ * X ≤ n) :
    X ≤ r * n := by
  have := mul_le_mul_of_nonneg_left h hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this

/-- **Dual Worst-Case Confinement Lower Bound, Item `(i*)`**:
if `H` is an `(ε, p)`-confiner (`ε, p ∈ (0, 1)`) on nonempty `V, E` with `1 ≤ r * k` and
`4 * k / (p * (1 - p)) ≤ |V|`, then
`1 - (1 - p) ^ (1 / (r * k)) - 2 * k / (e * p * (1 - p) * |V|) ≤ ε`. -/
theorem isConfiner_dual_lower_bound_i [DecidableEq V] {H : MultiHypergraph V E}
    {ε p : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hrk : 1 ≤ sparsity H * avgUniformity H)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hconf : IsConfiner H ε p)
    (hn : 4 * avgUniformity H / (p * (1 - p)) ≤ (#H.verts : ℝ)) :
    1 - (1 - p) ^ (1 / (sparsity H * avgUniformity H)) -
      2 * avgUniformity H / (Real.exp 1 * p * (1 - p) * (#H.verts : ℝ)) ≤ ε := by
  classical
  set r : ℝ := sparsity H; set k : ℝ := avgUniformity H; set n : ℝ := (#H.verts : ℝ)
  set a : ℝ := 1 / (r * k)
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hrk_pos : 0 < r * k := zero_lt_one.trans_le hrk
  have hk_pos : 0 < k := pos_of_mul_pos_right hrk_pos hr_pos.le
  have hp0 : 0 < p := hp.1; have hp1 : p < 1 := hp.2; have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 h1p_pos
  have ha_pos : 0 < a := div_pos one_pos hrk_pos
  have ha_le1 : a ≤ 1 := (div_le_one hrk_pos).mpr hrk
  have h2kn_pos : 0 < 2 * k / n := div_pos (mul_pos two_pos hk_pos) hn_pos
  have h2kn_lt : 2 * k / n < p / 2 := by
    have h4kp : 4 * k / p < n :=
      (div_lt_div_of_pos_left (by positivity) hpq_pos
        (mul_lt_of_lt_one_right hp0 (by linarith))).trans_le hn
    rw [div_lt_div_iff₀ hn_pos two_pos]; linarith [(div_lt_iff₀ hp0).mp h4kp]
  set c₀ : ℝ := 1 - (1 - p / 2) ^ a; set c₁ : ℝ := 1 - (1 - p) ^ a
  set ε₀ : ℝ := 1 - (1 - p + 2 * k / n) ^ a
  have hc₀_lt_ε₀ : c₀ < ε₀ := by
    have := Real.rpow_lt_rpow (by linarith : 0 ≤ 1 - p + 2 * k / n)
      (by linarith : 1 - p + 2 * k / n < 1 - p / 2) ha_pos
    dsimp only [c₀, ε₀]; linarith
  have hε₀_lt_c₁ : ε₀ < c₁ := by
    have := Real.rpow_lt_rpow h1p_pos.le (by linarith : 1 - p < 1 - p + 2 * k / n) ha_pos
    dsimp only [ε₀, c₁]; linarith
  have hc₁_lt1 : c₁ < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos h1p_pos a)
  have hc₀_ge : (p / 2) * a ≤ c₀ := by
    rcases eq_or_lt_of_le hrk with hrk_eq | hrk_gt
    · dsimp only [c₀, a]; rw [← hrk_eq, div_one, Real.rpow_one]; ring_nf; exact le_rfl
    · exact (mul_lt_one_sub_rpow ha_pos ((div_lt_one hrk_pos).mpr hrk_gt)
        (half_pos hp0) (by linarith)).le
  have h1c₁_ge : 1 - p ≤ 1 - c₁ := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge h1p_pos (by linarith : 1 - p ≤ 1) ha_le1
    rw [Real.rpow_one] at hpow; dsimp only [c₁]; linarith
  obtain ⟨hV_dual, hk_dual, _⟩ := dual_params H hV hE
  have hε₀_le_ε : ε₀ ≤ ε := by
    by_contra hlt; push Not at hlt
    set ε' : ℝ := (max ε c₀ + ε₀) / 2
    have hmax_lt : max ε c₀ < ε₀ := max_lt hlt hc₀_lt_ε₀
    have hε_lt_ε' : ε < ε' := by dsimp only [ε']; linarith [le_max_left ε c₀]
    have hc₀_le_ε' : c₀ ≤ ε' := by dsimp only [ε']; linarith [le_max_right ε c₀]
    have hε'_lt_ε₀ : ε' < ε₀ := by dsimp only [ε']; linarith
    have hε'_lt1 : ε' < 1 := hε'_lt_ε₀.trans (hε₀_lt_c₁.trans hc₁_lt1)
    have hε'_pos : 0 < ε' := hε.1.trans hε_lt_ε'
    have h1ε'_pos : 0 < 1 - ε' := sub_pos.mpr hε'_lt1
    have hconf_dual : IsConfiner H.dual (1 - p) (1 - ε') :=
      hconf.dual hV hE hp1.le hε_lt_ε' hε'_lt1.le
    have hprod_ge : ((p / 2) * a) * (1 - p) ≤ (1 - ε') * (1 - (1 - ε')) := by
      rw [sub_sub_cancel, mul_comm (1 - ε') ε']
      exact mul_le_mul (hc₀_ge.trans hc₀_le_ε')
        (h1c₁_ge.trans (by linarith [hε'_lt_ε₀, hε₀_lt_c₁])) h1p_pos.le (by positivity)
    have hdual_n : 1 / ((1 - ε') * (1 - (1 - ε'))) ≤ (#H.dual.verts : ℝ) := by
      rw [hV_dual]
      refine (one_div_le_one_div_of_le (by positivity) hprod_ge).trans
        (le_mul_of_inv_mul_le hr_pos ?_)
      rw [show r⁻¹ * (1 / (((p / 2) * a) * (1 - p))) = 2 * k / (p * (1 - p)) by
        dsimp only [a]; field_simp [hr_pos.ne', hk_pos.ne', hp0.ne', h1p_pos.ne']]
      exact (div_le_div_of_nonneg_right (by linarith) hpq_pos.le).trans hn
    have hlb := isConfiner_lower_bound_general hV h1ε'_pos (sub_lt_self 1 hε'_pos) hdual_n
      hconf_dual
    rw [hV_dual, hk_dual, show 2 * (r * k) / (r * n) = 2 * k / n by field_simp [hr_pos.ne']] at hlb
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg h1ε'_pos.le _)
      (by linarith : (1 - ε') ^ (r * k) ≤ 1 - p + 2 * k / n) ha_pos.le
    rw [← Real.rpow_mul h1ε'_pos.le, show r * k * a = 1 by dsimp only [a]; field_simp [hrk_pos.ne'],
      Real.rpow_one] at hrpow
    dsimp only [ε₀] at hε'_lt_ε₀; linarith
  have hexp := rpow_sub_rpow_le_div_exp h1p_pos (by linarith : 1 - p ≤ 1 - p + 2 * k / n)
    (by linarith : 1 - p < 1) ha_pos ha_le1
  rw [show (1 - p + 2 * k / n - (1 - p)) / (Real.exp 1 * (1 - p) * (1 - (1 - p))) =
      2 * k / (Real.exp 1 * p * (1 - p) * n) by
    rw [add_sub_cancel_left, sub_sub_cancel]
    field_simp [(Real.exp_pos 1).ne', hp0.ne', h1p_pos.ne', hn_pos.ne']] at hexp
  dsimp only [ε₀] at hε₀_le_ε; linarith

end ItemOne

/-! ### Section 3: Inverse-profile duality inversion and items `(ii*)`, `(iii*)` -/

section ItemsTwoAndThree

variable {V E : Type*}

private lemma rpow_neg_le_of_inv_le {x M t : ℝ} (hx : 0 < x) (hM : 1 ≤ M) (ht0 : 0 ≤ t)
    {m : ℕ} (htm : t ≤ m) (hinv : x⁻¹ ≤ M) :
    x ^ (-t) ≤ M ^ m := by
  rw [Real.rpow_neg hx.le, ← Real.inv_rpow hx.le]
  exact (Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hinv ht0).trans
    ((Real.rpow_le_rpow_of_exponent_le hM htm).trans_eq (Real.rpow_natCast M m))

private lemma f_kr_inv_endpoints_bounds {r k r_eff p : ℝ} (hr : 0 < r) (hrk : 1 ≤ r * k)
    (hreff : 1 / (r * k) ≤ r_eff) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let c₀ := 1 - f_kr_inv (r * k) r_eff (1 - p / 2)
    let c₁ := 1 - f_kr_inv (r * k) r_eff (1 - p)
    0 < c₀ ∧ c₀ < c₁ ∧ c₁ < 1 ∧
      ∀ ε' ∈ Set.Icc c₀ c₁,
        0 < ε' ∧ 0 < 1 - ε' ∧ ε'⁻¹ ≤ 2 * r * k / p ∧ (1 - ε')⁻¹ ≤ r * k / (1 - p) := by
  intro c₀ c₁
  have hrk_pos : 0 < r * k := zero_lt_one.trans_le hrk
  have hk_pos : 0 < k := pos_of_mul_pos_right hrk_pos hr.le
  have hp0 : 0 < p := hp.1; have hp1 : p < 1 := hp.2; have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_cc : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨h1p_pos.le, by linarith⟩
  have h1p2_cc : 1 - p / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc₀_pos : 0 < c₀ := by
    have := (f_kr_inv_mem_Ioo hrk hreff (⟨by linarith, by linarith⟩ : 1 - p / 2 ∈ Set.Ioo 0 1)).2
    dsimp only [c₀]; linarith
  have hc₀_lt_c₁ : c₀ < c₁ := by
    have := strictMonoOn_f_kr_inv hrk hreff h1p_cc h1p2_cc (by linarith : 1 - p < 1 - p / 2)
    dsimp only [c₀, c₁]; linarith
  have hc₁_lt1 : c₁ < 1 := by
    have := (f_kr_inv_mem_Ioo hrk hreff (⟨h1p_pos, by linarith⟩ : 1 - p ∈ Set.Ioo 0 1)).1
    dsimp only [c₁]; linarith
  have hc₀_inv : c₀⁻¹ ≤ 2 * r * k / p := by
    have hsub := (f_kr_inv_sub_bounds hrk hreff h1p2_cc (Set.right_mem_Icc.mpr zero_le_one)
      h1p2_cc.2).1
    rw [f_kr_inv_one hrk hreff] at hsub
    have hlow : p / (2 * r * k) ≤ c₀ := by
      dsimp only [c₀]
      linarith [show 1 / (r * k) * (1 - (1 - p / 2)) = p / (2 * r * k) by
        field_simp [hr.ne', hk_pos.ne']; ring]
    exact (inv_anti₀ (by positivity) hlow).trans_eq (by rw [inv_div])
  have h1c₁_inv : (1 - c₁)⁻¹ ≤ r * k / (1 - p) := by
    have hsub := (f_kr_inv_sub_bounds hrk hreff (Set.left_mem_Icc.mpr zero_le_one) h1p_cc
      h1p_cc.1).1
    rw [f_kr_inv_zero hrk hreff] at hsub
    have hlow : (1 - p) / (r * k) ≤ 1 - c₁ := by
      dsimp only [c₁]; rw [sub_sub_cancel]
      linarith [show 1 / (r * k) * (1 - p - 0) = (1 - p) / (r * k) by ring]
    exact (inv_anti₀ (div_pos h1p_pos hrk_pos) hlow).trans_eq (inv_div _ _)
  refine ⟨hc₀_pos, hc₀_lt_c₁, hc₁_lt1, fun ε' hε' ↦ ⟨hc₀_pos.trans_le hε'.1,
    sub_pos.mpr (hε'.2.trans_lt hc₁_lt1), (inv_anti₀ hc₀_pos hε'.1).trans hc₀_inv,
    (inv_anti₀ (by linarith) (by linarith [hε'.2])).trans h1c₁_inv⟩⟩

private lemma dual_confiner_inv_bound [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {ε p r_eff D : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hrk : 1 ≤ sparsity H * avgUniformity H)
    (hreff : 1 / (sparsity H * avgUniformity H) ≤ r_eff)
    (hD_pos : 0 < D) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hconf : IsConfiner H ε p)
    (hn_small : (1 + 2 * D * p⁻¹) ^ 13 ≤ (#H.verts : ℝ))
    (hdual_step : ∀ ε' : ℝ,
      ε' ∈ Set.Icc (1 - f_kr_inv (sparsity H * avgUniformity H) r_eff (1 - p / 2))
        (1 - f_kr_inv (sparsity H * avgUniformity H) r_eff (1 - p)) →
      IsConfiner H.dual (1 - p) (1 - ε') →
      f_kr (sparsity H * avgUniformity H) r_eff (1 - ε') -
        D * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) ≤ 1 - p) :
    1 - f_kr_inv (sparsity H * avgUniformity H) r_eff (1 - p) -
      (r_eff * (sparsity H * avgUniformity H)) * D * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) ≤ ε := by
  set r : ℝ := sparsity H; set k : ℝ := avgUniformity H; set n : ℝ := (#H.verts : ℝ)
  set σ : ℝ := (39 / 500 : ℝ)
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hp0 : 0 < p := hp.1; have hp1 : p < 1 := hp.2; have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hDn_pos : 0 < D * n ^ (-σ) := mul_pos hD_pos (Real.rpow_pos_of_pos hn_pos (-σ))
  have hDn_lt : D * n ^ (-σ) < p / 2 := by
    set B : ℝ := 1 + 2 * D * p⁻¹
    have h2Dp_pos : 0 < 2 * D * p⁻¹ := by positivity
    have hσ_pos : 0 < σ := by dsimp only [σ]; norm_num
    have hpow : (2 * D * p⁻¹) ^ (σ⁻¹) < B ^ 13 :=
      (Real.rpow_lt_rpow h2Dp_pos.le (by dsimp only [B]; linarith) (inv_pos.mpr hσ_pos)).trans_le
        ((Real.rpow_le_rpow_of_exponent_le (by dsimp only [B]; linarith)
          (by dsimp only [σ]; norm_num : σ⁻¹ ≤ ((13 : ℕ) : ℝ))).trans_eq
          (Real.rpow_natCast B 13))
    have hlt_nσ : 2 * D * p⁻¹ < n ^ σ := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg h2Dp_pos.le _)
        (hpow.trans_le hn_small) hσ_pos
      rwa [← Real.rpow_mul h2Dp_pos.le, inv_mul_cancel₀ hσ_pos.ne', Real.rpow_one] at h1
    have hmul := mul_lt_mul_of_pos_right hlt_nσ (mul_pos hp0 (Real.rpow_pos_of_pos hn_pos (-σ)))
    rw [show 2 * D * p⁻¹ * (p * n ^ (-σ)) = 2 * D * n ^ (-σ) by field_simp [hp0.ne'],
      show n ^ σ * (p * n ^ (-σ)) = p by
        rw [Real.rpow_neg hn_pos.le]; field_simp [(Real.rpow_pos_of_pos hn_pos σ).ne']] at hmul
    linarith
  obtain ⟨_, _, hc₁_lt1, _⟩ := f_kr_inv_endpoints_bounds hr_pos hrk hreff hp
  set c₀ : ℝ := 1 - f_kr_inv (r * k) r_eff (1 - p / 2)
  set c₁ : ℝ := 1 - f_kr_inv (r * k) r_eff (1 - p)
  set y₀ : ℝ := 1 - p + D * n ^ (-σ)
  set ε₀ : ℝ := 1 - f_kr_inv (r * k) r_eff y₀
  have h1p_cc : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨h1p_pos.le, by linarith⟩
  have h1p2_cc : 1 - p / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy₀_cc : y₀ ∈ Set.Icc (0 : ℝ) 1 := by dsimp only [y₀]; exact ⟨by linarith, by linarith⟩
  have hc₀_lt_ε₀ : c₀ < ε₀ := by
    have := strictMonoOn_f_kr_inv hrk hreff hy₀_cc h1p2_cc (by dsimp only [y₀]; linarith)
    dsimp only [c₀, ε₀]; linarith
  have hε₀_lt_c₁ : ε₀ < c₁ := by
    have := strictMonoOn_f_kr_inv hrk hreff h1p_cc hy₀_cc (by dsimp only [y₀]; linarith)
    dsimp only [ε₀, c₁]; linarith
  have hε₀_le_ε : ε₀ ≤ ε := by
    by_contra hlt; push Not at hlt
    set ε' : ℝ := (max ε c₀ + ε₀) / 2
    have hε_lt_ε' : ε < ε' := by
      dsimp only [ε']; linarith [le_max_left ε c₀, max_lt hlt hc₀_lt_ε₀]
    have hc₀_le_ε' : c₀ ≤ ε' := by
      dsimp only [ε']; linarith [le_max_right ε c₀, max_lt hlt hc₀_lt_ε₀]
    have hε'_lt_ε₀ : ε' < ε₀ := by dsimp only [ε']; linarith [max_lt hlt hc₀_lt_ε₀]
    have hε'_lt1 : ε' < 1 := hε'_lt_ε₀.trans (hε₀_lt_c₁.trans hc₁_lt1)
    have hstep := hdual_step ε' ⟨hc₀_le_ε', hε'_lt_ε₀.le.trans hε₀_lt_c₁.le⟩
      (hconf.dual hV hE hp1.le hε_lt_ε' hε'_lt1.le)
    have h1ε'_cc : 1 - ε' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hε'_lt1.le, sub_le_self 1 (hε.1.trans hε_lt_ε').le⟩
    have hinv_ge := (le_f_kr_inv_iff hrk hreff h1ε'_cc hy₀_cc).mpr (by dsimp only [y₀]; linarith)
    dsimp only [ε₀] at hε'_lt_ε₀; linarith
  have hlip := (f_kr_inv_sub_bounds hrk hreff h1p_cc hy₀_cc (by dsimp only [y₀]; linarith)).2
  rw [show y₀ - (1 - p) = D * n ^ (-σ) by dsimp only [y₀]; ring] at hlip
  dsimp only [ε₀] at hε₀_le_ε; linarith

private lemma dual_error_term_le {r k n p σ ε' : ℝ} (hr : 0 < r) (hk1 : 1 ≤ k)
    (hrk : 1 ≤ r * k) (hn1 : 1 ≤ n) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hσ_lo : (39 / 500 : ℝ) ≤ σ) (hσ_hi : σ ≤ 1)
    (hε'_lo : 0 < 1 - ε') (hε'_inv : (1 - ε')⁻¹ ≤ r * k / (1 - p)) :
    63200 * (r * k) ^ 4 * (1 - ε') ^ (-3 : ℤ) * (r * n) ^ (-σ) ≤
      (63200 * r ^ 7 * k ^ 8 * (1 - p)⁻¹ ^ 3) * n ^ (-(39 / 500 : ℝ)) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk1; have hn_pos : 0 < n := zero_lt_one.trans_le hn1
  have hrinv_le_k : r⁻¹ ≤ k := by rw [← one_div, div_le_iff₀' hr]; exact hrk
  have h1ε_pow : (1 - ε') ^ (-3 : ℤ) ≤ r ^ 3 * k ^ 3 * (1 - p)⁻¹ ^ 3 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hε'_lo.le) hε'_inv 3).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  have hrn_pow : (r * n) ^ (-σ) ≤ k * n ^ (-(39 / 500 : ℝ)) := by
    rw [Real.mul_rpow hr.le hn_pos.le, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
    exact mul_le_mul ((Real.rpow_le_rpow (inv_nonneg.mpr hr.le) hrinv_le_k
        ((by norm_num : (0 : ℝ) ≤ 39 / 500).trans hσ_lo)).trans
      ((Real.rpow_le_rpow_of_exponent_le hk1 hσ_hi).trans_eq (Real.rpow_one k)))
      (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hσ_lo))
      (Real.rpow_nonneg hn_pos.le _) hk_pos.le
  have := sub_pos.mpr hp.2
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h1ε_pow (by positivity)) hrn_pow
    (Real.rpow_nonneg (mul_nonneg hr.le hn_pos.le) _) (by positivity)).trans_eq (by ring)

/-- **Dual Worst-Case Confinement Lower Bound, Item `(ii*)`**:
if `H` has no empty hyperedges (`∀ e ∈ H.edges, (H.inc e).Nonempty`), `1 ≤ r * k`,
`ε, p ∈ (0, 1)`, `IsConfiner H ε p`, and `dualStrongerN r k p ≤ |V|`, then
`1 - f_kr_inv (r * k) (3 / r) (1 - p) - dualStrongerC r k p * |V| ^ (-(39 / 500)) ≤ ε`. -/
theorem isConfiner_dual_lower_bound_ii [DecidableEq V] {H : MultiHypergraph V E}
    {ε p : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hrk : 1 ≤ sparsity H * avgUniformity H)
    (hnonempty : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hconf : IsConfiner H ε p)
    (hn : dualStrongerN (sparsity H) (avgUniformity H) p ≤ (#H.verts : ℝ)) :
    1 - f_kr_inv (sparsity H * avgUniformity H) (3 / sparsity H) (1 - p) -
      dualStrongerC (sparsity H) (avgUniformity H) p * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) ≤ ε := by
  classical
  set r : ℝ := sparsity H; set k : ℝ := avgUniformity H; set n : ℝ := (#H.verts : ℝ)
  set D : ℝ := 63200 * r ^ 7 * k ^ 8 * (1 - p)⁻¹ ^ 3
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hk1 : 1 ≤ k := by
    simpa [k] using le_avgUniformity_of_forall_card_inc hE (m := 1)
      fun e he ↦ Finset.card_pos.mpr (hnonempty e he)
  have hp0 : 0 < p := hp.1; have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hreff : 1 / (r * k) ≤ 3 / r := div_le_div₀ zero_le_three (by norm_num) hr_pos (by nlinarith)
  have hrinv_le_k : r⁻¹ ≤ k := by rw [← one_div, div_le_iff₀' hr_pos]; exact hrk
  have hn_small : (1 + 2 * D * p⁻¹) ^ 13 ≤ n := by
    rw [show 1 + 2 * D * p⁻¹ = 1 + 126400 * r ^ 7 * k ^ 8 * p⁻¹ * (1 - p)⁻¹ ^ 3 by
      dsimp only [D]; ring]
    exact (le_add_of_nonneg_left (by positivity)).trans (dualStrongerN_def r k p ▸ hn)
  rw [← show (3 / r) * (r * k) * D = dualStrongerC r k p by
    rw [dualStrongerC_def]; dsimp only [D]; field_simp [hr_pos.ne']; ring]
  refine dual_confiner_inv_bound hV hE hrk hreff (by dsimp only [D]; positivity) hε hp hconf
    hn_small ?_
  intro ε' hε'_Icc hconf_dual
  obtain ⟨_, _, _, hbounds⟩ := f_kr_inv_endpoints_bounds hr_pos hrk hreff hp
  obtain ⟨hε'_pos, h1ε'_pos, hε'_inv_le, h1ε'_inv_le⟩ := hbounds ε' hε'_Icc
  set σ : ℝ := (39 / 500 : ℝ); set b : ℝ := 24 / (1 - 6 * σ)
  have hb_nn : 0 ≤ b := by dsimp only [b, σ]; norm_num
  have hb_le46 : b ≤ ((46 : ℕ) : ℝ) := by dsimp only [b, σ]; norm_num
  have hdeg1 : ∀ e ∈ H.dual.verts, 1 ≤ H.dual.degree e := fun e he ↦ by
    rw [MultiHypergraph.degree_dual]
    exact Finset.card_pos.mpr (hnonempty e (MultiHypergraph.dual_verts H ▸ he))
  obtain ⟨hV_dual, hk_dual, hr_dual⟩ := dual_params H hV hE
  have hn_dual : ((3 : ℝ) ^ b * (3 * 10 ^ 6)) * avgUniformity H.dual ^ (12 : ℝ) *
      sparsity H.dual ^ b * (1 - ε') ^ (-6 : ℝ) * (1 - (1 - ε')) ^ (-6 : ℝ) ≤
      (#H.dual.verts : ℝ) := by
    rw [hV_dual, hk_dual, hr_dual, one_div, sub_sub_cancel,
      show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    have h3b : (3 : ℝ) ^ b ≤ (3 : ℝ) ^ 46 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_le46).trans_eq (Real.rpow_natCast _ _)
    have hrb : (r⁻¹) ^ b ≤ k ^ 46 :=
      (Real.rpow_le_rpow (inv_nonneg.mpr hr_pos.le) hrinv_le_k hb_nn).trans
        ((Real.rpow_le_rpow_of_exponent_le hk1 hb_le46).trans_eq (Real.rpow_natCast _ _))
    have h1ε6 : (1 - ε') ^ (-6 : ℝ) ≤ (r * k / (1 - p)) ^ 6 :=
      rpow_neg_le_of_inv_le h1ε'_pos ((one_le_div h1p_pos).mpr (by linarith [hp.1]))
        (by norm_num) (by norm_num : (6 : ℝ) ≤ (6 : ℕ)) h1ε'_inv_le
    have hε6 : ε' ^ (-6 : ℝ) ≤ (2 * r * k / p) ^ 6 :=
      rpow_neg_le_of_inv_le hε'_pos ((one_le_div hp0).mpr (by linarith [hp.2]))
        (by norm_num) (by norm_num : (6 : ℝ) ≤ (6 : ℕ)) hε'_inv_le
    refine le_mul_of_inv_mul_le hr_pos ?_
    calc r⁻¹ * (((3 : ℝ) ^ b * (3 * 10 ^ 6)) * (r ^ 12 * k ^ 12) *
          (r⁻¹) ^ b * (1 - ε') ^ (-6 : ℝ) * ε' ^ (-6 : ℝ))
        ≤ k * (((3 : ℝ) ^ 46 * (3 * 10 ^ 6)) * (r ^ 12 * k ^ 12) *
          k ^ 46 * (r * k / (1 - p)) ^ 6 * (2 * r * k / p) ^ 6) := by gcongr
      _ = (192 * 10 ^ 6 * 3 ^ 46 : ℝ) * r ^ 24 * k ^ 71 * p⁻¹ ^ 6 * (1 - p)⁻¹ ^ 6 := by
          field_simp [hp0.ne', h1p_pos.ne']; ring
      _ ≤ n := (le_add_of_nonneg_right (by positivity)).trans (dualStrongerN_def r k p ▸ hn)
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ := exists_subset_card_confinementProb_ge_strong_i_general
    hE hV (hk_dual ▸ hrk) hdeg1 ⟨h1ε'_pos, by linarith⟩
    ⟨by dsimp only [σ]; norm_num, by dsimp only [σ]; norm_num⟩ hn_dual
  rw [hV_dual, hk_dual, hr_dual, show 3 * (1 / r) = 3 / r by ring] at hA_conf
  have herr := dual_error_term_le hr_pos hk1 hrk hn1 hp le_rfl (by norm_num) h1ε'_pos h1ε'_inv_le
  dsimp only [D]; linarith [hconf_dual A hA_sub hA_card]

/-- **Dual Worst-Case Confinement Lower Bound, Item `(iii*)`**:
if `H` has minimum uniformity at least `3` (`∀ e ∈ H.edges, 3 ≤ #(H.inc e)`), `1 ≤ r * k`,
`ε, p ∈ (0, 1)`, `IsConfiner H ε p`, and `dualStrongestN r k p ≤ |V|`, then
`1 - f_kr_inv (r * k) (1 / r) (1 - p) - dualStrongestC r k p * |V| ^ (-(39 / 500)) ≤ ε`. -/
theorem isConfiner_dual_lower_bound_iii [DecidableEq V] {H : MultiHypergraph V E}
    {ε p : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hrk : 1 ≤ sparsity H * avgUniformity H)
    (hmin3 : ∀ e ∈ H.edges, 3 ≤ #(H.inc e))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hconf : IsConfiner H ε p)
    (hn : dualStrongestN (sparsity H) (avgUniformity H) p ≤ (#H.verts : ℝ)) :
    1 - f_kr_inv (sparsity H * avgUniformity H) (1 / sparsity H) (1 - p) -
      dualStrongestC (sparsity H) (avgUniformity H) p * (#H.verts : ℝ) ^ (-(39 / 500 : ℝ)) ≤ ε := by
  classical
  set r : ℝ := sparsity H; set k : ℝ := avgUniformity H; set n : ℝ := (#H.verts : ℝ)
  set D : ℝ := 63200 * r ^ 7 * k ^ 8 * (1 - p)⁻¹ ^ 3
  have hr_pos : 0 < r := sparsity_pos hV hE
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Finset.card_pos.mpr hV)
  have hk1 : 1 ≤ k := by
    have h3 : (3 : ℝ) ≤ k := by simpa [k] using le_avgUniformity_of_forall_card_inc hE hmin3
    linarith
  have hrk_pos : 0 < r * k := zero_lt_one.trans_le hrk
  have hp0 : 0 < p := hp.1; have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hreff : 1 / (r * k) ≤ 1 / r := div_le_div₀ zero_le_one le_rfl hr_pos (by nlinarith)
  have hrinv_le_k : r⁻¹ ≤ k := by rw [← one_div, div_le_iff₀' hr_pos]; exact hrk
  have hn_small : (1 + 2 * D * p⁻¹) ^ 13 ≤ n := by
    rw [show 1 + 2 * D * p⁻¹ = 1 + 126400 * r ^ 7 * k ^ 8 * p⁻¹ * (1 - p)⁻¹ ^ 3 by
      dsimp only [D]; ring]
    exact (le_add_of_nonneg_left (by positivity)).trans (dualStrongestN_def r k p ▸ hn)
  rw [← show (1 / r) * (r * k) * D = dualStrongestC r k p by
    rw [dualStrongestC_def]; dsimp only [D]; field_simp [hr_pos.ne']]
  refine dual_confiner_inv_bound hV hE hrk hreff (by dsimp only [D]; positivity) hε hp hconf
    hn_small ?_
  intro ε' hε'_Icc hconf_dual
  obtain ⟨_, _, _, hbounds⟩ := f_kr_inv_endpoints_bounds hr_pos hrk hreff hp
  obtain ⟨hε'_pos, h1ε'_pos, hε'_inv_le, h1ε'_inv_le⟩ := hbounds ε' hε'_Icc
  set σ : ℝ := strongSigmaSpecial; set t : ℝ := σ⁻¹
  have hσ_lo : (39 / 500 : ℝ) < σ := strongSigmaSpecial_gt
  have hσ_hi : σ < 1 / 6 := strongSigmaSpecial_lt
  have ht_pos : 0 < t := inv_pos.mpr ((by norm_num : (0 : ℝ) < 39 / 500).trans hσ_lo)
  have ht_le13 : t ≤ ((13 : ℕ) : ℝ) := by
    dsimp only [t, σ]; rw [strongSigmaSpecial_inv]; norm_num; linarith [strongSigmaSpecial_inv_le]
  have hdeg3 : ∀ e ∈ H.dual.verts, 3 ≤ H.dual.degree e := fun e he ↦ by
    rw [MultiHypergraph.degree_dual]; exact hmin3 e (MultiHypergraph.dual_verts H ▸ he)
  obtain ⟨hV_dual, hk_dual, hr_dual⟩ := dual_params H hV hE
  have hn_dual : (7.6 * 10 ^ 6 : ℝ) * avgUniformity H.dual ^ t *
      sparsity H.dual ^ t * (1 - ε') ^ (-t) * (1 - (1 - ε')) ^ (-(t / 2)) ≤
      (#H.dual.verts : ℝ) := by
    rw [hV_dual, hk_dual, hr_dual, one_div, sub_sub_cancel]
    have hkt : (r * k) ^ t * (r⁻¹) ^ t ≤ k ^ 13 := by
      rw [← Real.mul_rpow hrk_pos.le (inv_nonneg.mpr hr_pos.le),
        show r * k * r⁻¹ = k by field_simp [hr_pos.ne']]
      exact (Real.rpow_le_rpow_of_exponent_le hk1 ht_le13).trans_eq (Real.rpow_natCast _ _)
    have h1εt : (1 - ε') ^ (-t) ≤ (r * k / (1 - p)) ^ 13 :=
      rpow_neg_le_of_inv_le h1ε'_pos ((one_le_div h1p_pos).mpr (by linarith [hp.1]))
        ht_pos.le ht_le13 h1ε'_inv_le
    have hεt2 : ε' ^ (-(t / 2)) ≤ (2 * r * k / p) ^ 7 :=
      rpow_neg_le_of_inv_le hε'_pos ((one_le_div hp0).mpr (by linarith [hp.2]))
        (by positivity) (by norm_num at ht_le13 ⊢; linarith : t / 2 ≤ ((7 : ℕ) : ℝ)) hε'_inv_le
    refine le_mul_of_inv_mul_le hr_pos ?_
    calc r⁻¹ * ((7.6 * 10 ^ 6 : ℝ) * (r * k) ^ t * (r⁻¹) ^ t *
          (1 - ε') ^ (-t) * ε' ^ (-(t / 2)))
        = r⁻¹ * (7.6 * 10 ^ 6 : ℝ) * ((r * k) ^ t * (r⁻¹) ^ t) *
          (1 - ε') ^ (-t) * ε' ^ (-(t / 2)) := by ring
      _ ≤ k * (7.6 * 10 ^ 6 : ℝ) * k ^ 13 *
          (r * k / (1 - p)) ^ 13 * (2 * r * k / p) ^ 7 := by gcongr
      _ = 972800000 * r ^ 20 * k ^ 34 * p⁻¹ ^ 7 * (1 - p)⁻¹ ^ 13 := by
          field_simp [hp0.ne', h1p_pos.ne']; ring
      _ ≤ n := (le_add_of_nonneg_right (by positivity)).trans (dualStrongestN_def r k p ▸ hn)
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ := exists_subset_card_confinementProb_ge_strong_ii_special
    hE hV (hk_dual ▸ hrk) ⟨h1ε'_pos, by linarith⟩ (Or.inl hdeg3) hn_dual
  rw [hV_dual, hk_dual, hr_dual] at hA_conf
  have herr := dual_error_term_le hr_pos hk1 hrk hn1 hp hσ_lo.le
    (hσ_hi.le.trans (by norm_num)) h1ε'_pos h1ε'_inv_le
  dsimp only [D]; linarith [hconf_dual A hA_sub hA_card]

end ItemsTwoAndThree

end

end Papers.arxiv_2601_20039
