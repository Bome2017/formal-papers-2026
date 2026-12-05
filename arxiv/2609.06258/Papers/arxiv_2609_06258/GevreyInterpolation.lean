module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Dimitrić, Đorđe Vučković,
   Milica Žigić, "An interpolation problem for extended Gevrey regularity", arXiv:2609.06258,
   https://arxiv.org/abs/2609.06258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06258.Spaces
public import PaperLib.Analysis.Calculus.CartanGorny

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lacunary Derivative Interpolation in Extended Gevrey Spaces

Formalization of the main interpolation theorems for extended Gevrey regularity on compact
intervals $[a, b]$ from Section 3 of Dimitrić, Vučković, and Žigić (`arXiv:2609.06258`),
quantifying the exact parameter transition $(\tau_0, C_0) \mapsto (\tau, C)$ when recovering
extended Gevrey bounds at all derivative orders $k \in \mathbb{N}_0$ from bounds along a
lacunary sequence $(d_n)_{n \in \mathbb{N}_0}$ satisfying $d_{n+1} / d_n \le L$.

## Main declarations

- **Lacunary sequence predicate**: `Papers.arxiv_2609_06258.ExtGevrey.HasLacunaryGrowthPos`,
  `hasLacunaryGrowthPos_def`, `exists_lacunary_bracket`, `hasLacunaryGrowthPos_two_pow`.
- **Quantitative interpolation constants**: `interpTau`, `interpTau_def`, `interpTau_pos`,
  `interpBase`, `interpBase_def`, `interpBase_pos`, `interpConst`, `interpConst_def`,
  `interpConst_pos`, `interpConst_translation_invariant`, `initInterpConst`,
  `initInterpConst_def`, `initInterpConst_pos`, `initInterpConst_translation_invariant`.
- **Roumieu extended Gevrey interpolation**: `extGevrey_roumieu_interpolation_of_le`,
  `extGevrey_roumieu_interpolation_quantitative`, `extGevrey_roumieu_interpolation_exact_of_init`,
  `extGevrey_roumieu_interpolation`, `extGevrey_roumieu_interpolation_global_quantitative`,
  `extGevrey_roumieu_interpolation_global`.
- **Beurling extended Gevrey interpolation**: `extGevrey_beurling_interpolation`,
  `extGevrey_beurling_interpolation_global`.
- **Non-vacuity witness**: `exp_unit_roumieu_beurling_witness`.

## Source correspondence

Reference: `novo.tex` (`arXiv:2609.06258`, Section 3).

- `\eqref{gap}` (`lines 494–496`): `HasLacunaryGrowthPos`, `exists_lacunary_bracket`.
- `\label{thm: main}` (`lines 492–505`, proof `lines 507–634`): `interpTau`, `interpBase`,
  `interpConst`, `extGevrey_roumieu_interpolation_of_le`,
  `extGevrey_roumieu_interpolation_quantitative`, `extGevrey_roumieu_interpolation`,
  `extGevrey_roumieu_interpolation_global`.
- `\label{gap*,condition*}` (`lines 638–646`): `extGevrey_beurling_interpolation`,
  `extGevrey_beurling_interpolation_global`.
-/

public section

open Filter Set
open scoped ContDiff

namespace Papers.arxiv_2609_06258.ExtGevrey

/-! ### Lacunary sequence predicate and bracketing -/

/-- A strictly increasing divergent sequence `d : ℕ → ℕ` of positive integers with bounded
consecutive ratio `d (n + 1) / d n ≤ L` for some `L > 1`. -/
@[expose] def HasLacunaryGrowthPos (d : ℕ → ℕ) (L : ℝ) : Prop :=
  StrictMono d ∧ Tendsto d atTop atTop ∧ 1 ≤ d 0 ∧ 1 < L ∧
    ∀ n : ℕ, (d (n + 1) : ℝ) / (d n : ℝ) ≤ L

/-- Definitional characterization of `HasLacunaryGrowthPos`. -/
theorem hasLacunaryGrowthPos_def (d : ℕ → ℕ) (L : ℝ) :
    HasLacunaryGrowthPos d L ↔
      StrictMono d ∧ Tendsto d atTop atTop ∧ 1 ≤ d 0 ∧ 1 < L ∧
        ∀ n : ℕ, (d (n + 1) : ℝ) / (d n : ℝ) ≤ L :=
  Iff.rfl

theorem HasLacunaryGrowthPos.strictMono {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L) :
    StrictMono d :=
  hd.1

theorem HasLacunaryGrowthPos.tendsto_atTop {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L) :
    Tendsto d atTop atTop :=
  hd.2.1

theorem HasLacunaryGrowthPos.one_le_zero {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L) :
    1 ≤ d 0 :=
  hd.2.2.1

theorem HasLacunaryGrowthPos.one_lt_ratio {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L) :
    1 < L :=
  hd.2.2.2.1

theorem HasLacunaryGrowthPos.ratio_le {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L) (n : ℕ) :
    (d (n + 1) : ℝ) / (d n : ℝ) ≤ L :=
  hd.2.2.2.2 n

theorem HasLacunaryGrowthPos.one_le {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L) (n : ℕ) :
    1 ≤ d n :=
  hd.one_le_zero.trans (hd.strictMono.monotone (Nat.zero_le n))

theorem HasLacunaryGrowthPos.succ_le_mul {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L)
    (n : ℕ) : (d (n + 1) : ℝ) ≤ L * (d n : ℝ) := by
  have hdn_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hd.one_le n)
  exact (div_le_iff₀ hdn_pos).mp (hd.ratio_le n)

/-- Every natural number `k ≥ d 0` lies in a unique half-open lacunary interval
`[d n, d (n + 1))`. -/
theorem exists_lacunary_bracket {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthPos d L)
    {k : ℕ} (hk : d 0 ≤ k) :
    ∃ n : ℕ, d n ≤ k ∧ k < d (n + 1) := by
  classical
  obtain ⟨N, hN⟩ := (hd.tendsto_atTop.eventually_ge_atTop (k + 1)).exists
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun n ↦ d n ≤ k)
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), hk⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  let n : ℕ := S.max' hS_ne
  have hn_mem : n ∈ S := Finset.max'_mem S hS_ne
  have hdn_le : d n ≤ k := (Finset.mem_filter.mp hn_mem).2
  refine ⟨n, hdn_le, ?_⟩
  by_contra hnot
  push Not at hnot
  have hlt_dN : d (n + 1) < d N := lt_of_le_of_lt hnot (Nat.lt_of_succ_le hN)
  have hlt_N : n + 1 < N := hd.strictMono.lt_iff_lt.mp hlt_dN
  have hn1_mem : n + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt_N), hnot⟩
  have hle_max : n + 1 ≤ n := Finset.le_max' S (n + 1) hn1_mem
  omega

/-- The geometric sequence `d n = 2 ^ n` satisfies `HasLacunaryGrowthPos (fun n ↦ 2 ^ n) 2`. -/
theorem hasLacunaryGrowthPos_two_pow : HasLacunaryGrowthPos (fun n ↦ 2 ^ n) 2 := by
  refine ⟨strictMono_nat_of_lt_succ fun n ↦ Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self n),
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two, by norm_num, one_lt_two, fun n ↦ ?_⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  push_cast
  rw [pow_succ, mul_div_cancel_left₀ _ hpow_pos.ne']

/-! ### Explicit quantitative constants of Theorem 3.4 -/

/-- Output extended Gevrey exponent parameter `τ = 2 * τ₀ * L ^ σ`. -/
@[expose] noncomputable def interpTau (σ τ₀ L : ℝ) : ℝ :=
  2 * τ₀ * L ^ σ

/-- Definitional unfolding of `interpTau`. -/
theorem interpTau_def (σ τ₀ L : ℝ) : interpTau σ τ₀ L = 2 * τ₀ * L ^ σ :=
  rfl

/-- Positivity of `interpTau σ τ₀ L` when `0 < τ₀` and `0 < L`. -/
theorem interpTau_pos {σ τ₀ L : ℝ} (hτ₀ : 0 < τ₀) (hL : 0 < L) : 0 < interpTau σ τ₀ L := by
  rw [interpTau_def]; positivity

/-- Combined supergeometric base `h' = max (h₁ * h₂) (h₁ * h₃)` arising from the two Cartan–Gorny
cases on an interval of length `len > 0`. -/
@[expose] noncomputable def interpBase (σ τ₀ L len : ℝ) : ℝ :=
  let h₁ : ℝ := Real.exp (Real.exp 1 * (L - 1))
  let S : ℝ := max (2 * L / len) 1
  let R : ℝ := 1 / (Real.exp 1 * (σ - 1))
  let h₂ : ℝ := Real.exp (L * Real.log S + L * R)
  let h₃ : ℝ := L ^ (τ₀ * L ^ σ)
  max (h₁ * h₂) (h₁ * h₃)

/-- Definitional unfolding of `interpBase`. -/
theorem interpBase_def (σ τ₀ L len : ℝ) :
    interpBase σ τ₀ L len =
      let h₁ : ℝ := Real.exp (Real.exp 1 * (L - 1))
      let S : ℝ := max (2 * L / len) 1
      let R : ℝ := 1 / (Real.exp 1 * (σ - 1))
      let h₂ : ℝ := Real.exp (L * Real.log S + L * R)
      let h₃ : ℝ := L ^ (τ₀ * L ^ σ)
      max (h₁ * h₂) (h₁ * h₃) :=
  rfl

/-- Strict positivity of `interpBase σ τ₀ L len`. -/
theorem interpBase_pos (σ τ₀ L len : ℝ) : 0 < interpBase σ τ₀ L len := by
  rw [interpBase_def]
  dsimp only
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (le_max_left _ _)

/-- Explicit multiplicative constant `C = 2 * C₀ * A` in Theorem 3.4, where
`A = extGevreyAbsorbConst (interpBase σ τ₀ L len) (interpTau σ τ₀ L) σ`. -/
@[expose] noncomputable def interpConst (σ τ₀ C₀ L len : ℝ) : ℝ :=
  2 * C₀ * extGevreyAbsorbConst (interpBase σ τ₀ L len) (interpTau σ τ₀ L) σ

/-- Definitional unfolding of `interpConst`. -/
theorem interpConst_def (σ τ₀ C₀ L len : ℝ) :
    interpConst σ τ₀ C₀ L len =
      2 * C₀ * extGevreyAbsorbConst (interpBase σ τ₀ L len) (interpTau σ τ₀ L) σ :=
  rfl

/-- Strict positivity of `interpConst σ τ₀ C₀ L len` when `0 < C₀`. -/
theorem interpConst_pos {σ τ₀ C₀ L len : ℝ} (hC₀ : 0 < C₀) : 0 < interpConst σ τ₀ C₀ L len := by
  rw [interpConst_def]
  exact mul_pos (mul_pos zero_lt_two hC₀) (extGevreyAbsorbConst_pos _ _ _)

/-- Translation invariance of `interpConst` and `interpTau`: shifting `[a, b]` to
`[a + t, b + t]` preserves the interval length `(b + t) - (a + t) = b - a` and therefore leaves
`interpConst` and `interpTau` invariant. -/
theorem interpConst_translation_invariant (σ τ₀ C₀ L a b t : ℝ) :
    interpConst σ τ₀ C₀ L ((b + t) - (a + t)) = interpConst σ τ₀ C₀ L (b - a) ∧
      interpTau σ τ₀ L = interpTau σ τ₀ L :=
  ⟨by ring_nf, rfl⟩

/-- Explicit constant controlling finitely many initial derivative orders `0 ≤ k < d₀` via
Cartan–Gorny interpolation between `0` and `d₀` when `1 ≤ d₀`. -/
@[expose] noncomputable def initInterpConst (σ τ₀ C₀ len : ℝ) (d₀ : ℕ) (F₀ : ℝ) : ℝ :=
  if d₀ ≤ 1 then max F₀ 1
  else
    2 * (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ d₀ * max F₀ 1 *
      max 1 (max ((Nat.factorial d₀ : ℝ) * max F₀ 1 * (2 / len) ^ d₀)
        (C₀ * extGevreyWeight τ₀ σ d₀))

/-- Definitional unfolding of `initInterpConst`. -/
theorem initInterpConst_def (σ τ₀ C₀ len : ℝ) (d₀ : ℕ) (F₀ : ℝ) :
    initInterpConst σ τ₀ C₀ len d₀ F₀ =
      if d₀ ≤ 1 then max F₀ 1
      else
        2 * (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ d₀ * max F₀ 1 *
          max 1 (max ((Nat.factorial d₀ : ℝ) * max F₀ 1 * (2 / len) ^ d₀)
            (C₀ * extGevreyWeight τ₀ σ d₀)) :=
  rfl

/-- Strict positivity of `initInterpConst σ τ₀ C₀ len d₀ F₀`. -/
theorem initInterpConst_pos (σ τ₀ C₀ len : ℝ) (d₀ : ℕ) (F₀ : ℝ) :
    0 < initInterpConst σ τ₀ C₀ len d₀ F₀ := by
  rw [initInterpConst_def]
  split_ifs with hd₀
  · exact lt_of_lt_of_le zero_lt_one (le_max_right F₀ 1)
  · have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hF₀ : 0 < max F₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right F₀ 1)
    have hQ : 0 < max 1 (max ((Nat.factorial d₀ : ℝ) * max F₀ 1 * (2 / len) ^ d₀)
        (C₀ * extGevreyWeight τ₀ σ d₀)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity

/-- Translation invariance of `initInterpConst`. -/
theorem initInterpConst_translation_invariant (σ τ₀ C₀ a b t : ℝ) (d₀ : ℕ) (F₀ : ℝ) :
    initInterpConst σ τ₀ C₀ ((b + t) - (a + t)) d₀ F₀ = initInterpConst σ τ₀ C₀ (b - a) d₀ F₀ := by
  ring_nf

/-! ### Private auxiliary bounds for the proof of Theorem 3.4 -/

private lemma natCast_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by
  simp

private lemma iteratedDerivWithin_add (l m : ℕ) (f : ℝ → ℝ) (s : Set ℝ) :
    iteratedDerivWithin l (iteratedDerivWithin m f s) s = iteratedDerivWithin (l + m) f s := by
  induction l with
  | zero => simp
  | succ l ih => rw [iteratedDerivWithin_succ, ih, Nat.succ_add, iteratedDerivWithin_succ]

private lemma contDiffOn_iteratedDerivWithin_of_infty {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f s) (n m : ℕ) :
    ContDiffOn ℝ m (iteratedDerivWithin n f s) s := by
  induction m generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hf.continuousOn_iteratedDerivWithin (natCast_le_infty n) hs
  | succ m ih =>
    have h1 : ContDiffOn ℝ 1 (iteratedDerivWithin (m + n) f s) s :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hs).mp
        (hf.of_le (natCast_le_infty (m + n + 1)))).2
    rw [← iteratedDerivWithin_add] at h1
    exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hs).mpr ⟨ih n, h1⟩

private lemma sSup_abs_iteratedDerivWithin_nonneg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) (k : ℕ) :
    0 ≤ sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) := by
  have hcont : ContinuousOn (fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) (Set.Icc a b) :=
    (hf.continuousOn_iteratedDerivWithin (natCast_le_infty k) (uniqueDiffOn_Icc hab)).norm
  have hbdd : BddAbove ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  exact (abs_nonneg _).trans (le_csSup hbdd ⟨a, ha_mem, rfl⟩)

private lemma lacunary_coeff_bound {σ L : ℝ} (hσ : 1 < σ) {d : ℕ → ℕ}
    (hd : HasLacunaryGrowthPos d L) {n k : ℕ} (hnk : d n < k) (hk_lt : k < d (n + 1)) :
    (Real.exp 1 ^ 2 * ((d (n + 1) - d n : ℕ) : ℝ) / ((k - d n : ℕ) : ℝ)) ^ (k - d n) ≤
      (Real.exp (Real.exp 1 * (L - 1))) ^ ((k : ℝ) ^ σ) := by
  have hL : 1 < L := hd.one_lt_ratio
  have hdn_pos : 1 ≤ d n := hd.one_le n
  have hk1 : 1 ≤ k := (lt_of_le_of_lt hdn_pos hnk).le
  have hm2 : 2 ≤ d (n + 1) - d n := by omega
  have hl1 : 1 ≤ k - d n := by omega
  let m : ℝ := ((d (n + 1) - d n : ℕ) : ℝ)
  let l : ℝ := ((k - d n : ℕ) : ℝ)
  let D : ℝ := Real.exp 1 ^ 2 * m
  have hm_ge2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
  have hl_ge1 : (1 : ℝ) ≤ l := by dsimp [l]; exact_mod_cast hl1
  have hl_pos : 0 < l := zero_lt_one.trans_le hl_ge1
  have hexp_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hD_gt : Real.exp 1 < D := by
    dsimp [D]
    nlinarith [Real.exp_pos 1]
  have hmax := isMaxOn_div_rpow_self hD_gt (show l ∈ Set.Ici (1 : ℝ) from hl_ge1)
  have hD_div_e : D / Real.exp 1 = Real.exp 1 * m := by
    dsimp [D]
    rw [sq, mul_assoc, mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
  have hopt_eq : (D / (D / Real.exp 1)) ^ (D / Real.exp 1) = Real.exp (Real.exp 1 * m) := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (lt_trans (Real.exp_pos 1) hD_gt).ne',
      hD_div_e, Real.exp_one_rpow]
  have hm_le : m ≤ (d n : ℝ) * (L - 1) := by
    have hcast : m = (d (n + 1) : ℝ) - (d n : ℝ) := Nat.cast_sub (by omega)
    rw [hcast]
    linarith [hd.succ_le_mul n]
  have hdn_le_kσ : (d n : ℝ) ≤ (k : ℝ) ^ σ := by
    have h1 : (d n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk.le
    have h2 : (k : ℝ) ≤ (k : ℝ) ^ σ :=
      Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hk1) hσ.le
    exact h1.trans h2
  have hexp_le : Real.exp 1 * m ≤ Real.exp 1 * (L - 1) * (k : ℝ) ^ σ := by
    have hL1 : 0 ≤ L - 1 := sub_nonneg.mpr hL.le
    calc Real.exp 1 * m
        ≤ Real.exp 1 * ((d n : ℝ) * (L - 1)) :=
          mul_le_mul_of_nonneg_left hm_le (Real.exp_pos 1).le
      _ = Real.exp 1 * (L - 1) * (d n : ℝ) := by ring
      _ ≤ Real.exp 1 * (L - 1) * (k : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_left hdn_le_kσ (by positivity)
  calc (Real.exp 1 ^ 2 * m / l) ^ (k - d n)
      = (D / l) ^ l := by
        rw [← Real.rpow_natCast]
    _ ≤ (D / (D / Real.exp 1)) ^ (D / Real.exp 1) := hmax
    _ = Real.exp (Real.exp 1 * m) := hopt_eq
    _ ≤ Real.exp (Real.exp 1 * (L - 1) * (k : ℝ) ^ σ) := Real.exp_le_exp.mpr hexp_le
    _ = (Real.exp (Real.exp 1 * (L - 1))) ^ ((k : ℝ) ^ σ) := Real.exp_mul _ _

private lemma lacunary_case1_factor_bound {σ L len : ℝ} (hσ : 1 < σ) (hlen : 0 < len)
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L) {n k : ℕ} (hnk : d n < k)
    (hk_lt : k < d (n + 1)) :
    ((Nat.factorial (d (n + 1) - d n) : ℝ) * (2 / len) ^ (d (n + 1) - d n)) ^
        (((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) ≤
      (Real.exp (L * Real.log (max (2 * L / len) 1) +
        L * (1 / (Real.exp 1 * (σ - 1))))) ^ ((k : ℝ) ^ σ) := by
  have hL : 1 < L := hd.one_lt_ratio
  have hdn_pos : 1 ≤ d n := hd.one_le n
  have hk1 : 1 ≤ k := (lt_of_le_of_lt hdn_pos hnk).le
  have hm2 : 2 ≤ d (n + 1) - d n := by omega
  let m : ℕ := d (n + 1) - d n
  let l : ℕ := k - d n
  let θ' : ℝ := (l : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ'_nn : 0 ≤ θ' := by positivity
  have hθ'_le1 : θ' ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (by omega))
  have hfact_le : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  let S : ℝ := max (2 * L / len) 1
  have hS_ge1 : 1 ≤ S := le_max_right _ _
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hSk_ge1 : 1 ≤ S * (k : ℝ) := one_le_mul_of_one_le_of_one_le hS_ge1 hk_ge1
  have hm_le_Lk : (m : ℝ) ≤ L * (k : ℝ) := by
    have hm_le_dn1 : (m : ℝ) ≤ (d (n + 1) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hdn_le_k : (d n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk.le
    calc (m : ℝ)
        ≤ (d (n + 1) : ℝ) := hm_le_dn1
      _ ≤ L * (d n : ℝ) := hd.succ_le_mul n
      _ ≤ L * (k : ℝ) := mul_le_mul_of_nonneg_left hdn_le_k (zero_le_one.trans hL.le)
  have hbase_le : (m : ℝ) * (2 / len) ≤ S * (k : ℝ) := by
    have h2len : 0 ≤ 2 / len := by positivity
    calc (m : ℝ) * (2 / len)
        ≤ (L * (k : ℝ)) * (2 / len) := mul_le_mul_of_nonneg_right hm_le_Lk h2len
      _ = (2 * L / len) * (k : ℝ) := by ring
      _ ≤ S * (k : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k)
  have hpow_le : (Nat.factorial m : ℝ) * (2 / len) ^ m ≤ (S * (k : ℝ)) ^ m := by
    calc (Nat.factorial m : ℝ) * (2 / len) ^ m
        ≤ (m : ℝ) ^ m * (2 / len) ^ m :=
          mul_le_mul_of_nonneg_right hfact_le (pow_nonneg (by positivity) m)
      _ = ((m : ℝ) * (2 / len)) ^ m := (mul_pow _ _ m).symm
      _ ≤ (S * (k : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hbase_le m
  have hrpow1 : ((Nat.factorial m : ℝ) * (2 / len) ^ m) ^ θ' ≤ ((S * (k : ℝ)) ^ m) ^ θ' :=
    Real.rpow_le_rpow (by positivity) hpow_le hθ'_nn
  have hmθ'_le : (m : ℝ) * θ' ≤ L * (k : ℝ) := by
    calc (m : ℝ) * θ'
        ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hθ'_le1 hm_pos.le
      _ = (m : ℝ) := mul_one _
      _ ≤ L * (k : ℝ) := hm_le_Lk
  have hrpow2 : ((S * (k : ℝ)) ^ m) ^ θ' ≤ (S * (k : ℝ)) ^ (L * (k : ℝ)) := by
    rw [← Real.rpow_natCast (S * (k : ℝ)) m, ← Real.rpow_mul (zero_le_one.trans hSk_ge1)]
    exact Real.rpow_le_rpow_of_exponent_le hSk_ge1 hmθ'_le
  let R : ℝ := 1 / (Real.exp 1 * (σ - 1))
  have hk_le_kσ : (k : ℝ) ≤ (k : ℝ) ^ σ := Real.self_le_rpow_of_one_le hk_ge1 hσ.le
  have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg hS_ge1
  have hlog_bound : L * (k : ℝ) * Real.log (S * (k : ℝ)) ≤
      (L * Real.log S + L * R) * (k : ℝ) ^ σ := by
    rw [Real.log_mul hS_pos.ne' (Nat.cast_pos.mpr hk1).ne']
    have h1 : L * (k : ℝ) * Real.log S ≤ L * Real.log S * (k : ℝ) ^ σ := by
      calc L * (k : ℝ) * Real.log S
          = (L * Real.log S) * (k : ℝ) := by ring
        _ ≤ (L * Real.log S) * (k : ℝ) ^ σ :=
            mul_le_mul_of_nonneg_left hk_le_kσ (by positivity)
    have h2 : L * (k : ℝ) * Real.log (k : ℝ) ≤ L * R * (k : ℝ) ^ σ := by
      calc L * (k : ℝ) * Real.log (k : ℝ)
          = L * ((k : ℝ) * Real.log (k : ℝ)) := by ring
        _ ≤ L * (R * (k : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_left (mul_log_le_div_exp_mul_rpow hσ hk_ge1)
              (zero_le_one.trans hL.le)
        _ = L * R * (k : ℝ) ^ σ := by ring
    linarith
  have hSk_eq : (S * (k : ℝ)) ^ (L * (k : ℝ)) =
      Real.exp (L * (k : ℝ) * Real.log (S * (k : ℝ))) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hSk_ge1)]
    ring_nf
  calc ((Nat.factorial m : ℝ) * (2 / len) ^ m) ^ θ'
      ≤ ((S * (k : ℝ)) ^ m) ^ θ' := hrpow1
    _ ≤ (S * (k : ℝ)) ^ (L * (k : ℝ)) := hrpow2
    _ = Real.exp (L * (k : ℝ) * Real.log (S * (k : ℝ))) := hSk_eq
    _ ≤ Real.exp ((L * Real.log S + L * R) * (k : ℝ) ^ σ) := Real.exp_le_exp.mpr hlog_bound
    _ = (Real.exp (L * Real.log S + L * R)) ^ ((k : ℝ) ^ σ) := Real.exp_mul _ _

private lemma lacunary_case2_weight_bound {σ τ₀ L : ℝ} (hσ : 1 < σ) (hτ₀ : 0 < τ₀)
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L) {n k : ℕ} (hnk : d n < k)
    (hk_lt : k < d (n + 1)) :
    (extGevreyWeight τ₀ σ (d n)) ^ (1 - ((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) *
        (extGevreyWeight τ₀ σ (d (n + 1))) ^
          (((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) ≤
      (L ^ (τ₀ * L ^ σ)) ^ ((k : ℝ) ^ σ) * extGevreyWeight (τ₀ * L ^ σ) σ k := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hdn_pos : 1 ≤ d n := hd.one_le n
  have hdn1_pos : 1 ≤ d (n + 1) := hd.one_le (n + 1)
  have hk1 : 1 ≤ k := (lt_of_le_of_lt hdn_pos hnk).le
  let m : ℝ := ((d (n + 1) - d n : ℕ) : ℝ)
  let l : ℝ := ((k - d n : ℕ) : ℝ)
  let θ' : ℝ := l / m
  let θ : ℝ := 1 - θ'
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hθ'_nn : 0 ≤ θ' := by positivity
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hm_pos).mpr (Nat.cast_le.mpr (by omega)))
  have hdn_le_dn1 : (d n : ℝ) ≤ (d (n + 1) : ℝ) := Nat.cast_le.mpr (by omega)
  have hdn_rpos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr hdn_pos
  have hdn1_rpos : (0 : ℝ) < (d (n + 1) : ℝ) := Nat.cast_pos.mpr hdn1_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hdn1_le_Lk : (d (n + 1) : ℝ) ≤ L * (k : ℝ) := by
    calc (d (n + 1) : ℝ)
        ≤ L * (d n : ℝ) := hd.succ_le_mul n
      _ ≤ L * (k : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnk.le) hL_pos.le
  have hconv_exp : θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ ≤ (L * (k : ℝ)) ^ σ := by
    have hpow1 : (d n : ℝ) ^ σ ≤ (d (n + 1) : ℝ) ^ σ :=
      Real.rpow_le_rpow hdn_rpos.le hdn_le_dn1 hσ_pos.le
    have hpow2 : (d (n + 1) : ℝ) ^ σ ≤ (L * (k : ℝ)) ^ σ :=
      Real.rpow_le_rpow hdn1_rpos.le hdn1_le_Lk hσ_pos.le
    calc θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ
        ≤ θ * (d (n + 1) : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ := by gcongr
      _ = (d (n + 1) : ℝ) ^ σ := by dsimp [θ]; ring
      _ ≤ (L * (k : ℝ)) ^ σ := hpow2
  have hlog_dn_le : Real.log (d n : ℝ) ≤ Real.log (d (n + 1) : ℝ) :=
    Real.log_le_log hdn_rpos hdn_le_dn1
  have hlog_dn1_le : Real.log (d (n + 1) : ℝ) ≤ Real.log (L * (k : ℝ)) :=
    Real.log_le_log hdn1_rpos hdn1_le_Lk
  have hlog_dn1_nn : 0 ≤ Real.log (d (n + 1) : ℝ) := Real.log_natCast_nonneg (d (n + 1))
  have hexp_bound :
      θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ)) +
        θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) ≤
      τ₀ * L ^ σ * Real.log L * (k : ℝ) ^ σ + τ₀ * L ^ σ * (k : ℝ) ^ σ * Real.log (k : ℝ) := by
    calc θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ)) +
          θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ))
        ≤ θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) +
            θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) := by gcongr
      _ = τ₀ * (θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ) *
            Real.log (d (n + 1) : ℝ) := by ring
      _ ≤ τ₀ * (L * (k : ℝ)) ^ σ * Real.log (L * (k : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hconv_exp hτ₀.le) hlog_dn1_le
            hlog_dn1_nn (by positivity)
      _ = τ₀ * (L ^ σ * (k : ℝ) ^ σ) * (Real.log L + Real.log (k : ℝ)) := by
          rw [Real.mul_rpow hL_pos.le hk_rpos.le, Real.log_mul hL_pos.ne' hk_rpos.ne']
      _ = τ₀ * L ^ σ * Real.log L * (k : ℝ) ^ σ +
            τ₀ * L ^ σ * (k : ℝ) ^ σ * Real.log (k : ℝ) := by ring
  rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, extGevreyWeight_eq_exp,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.rpow_def_of_pos hL_pos, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  calc τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ) *
          (1 - ((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) +
        τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ) *
          (((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ))
      = θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ)) +
          θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) := by
        dsimp only [θ, θ', l, m]; ring
    _ ≤ τ₀ * L ^ σ * Real.log L * (k : ℝ) ^ σ +
          τ₀ * L ^ σ * (k : ℝ) ^ σ * Real.log (k : ℝ) := hexp_bound
    _ = Real.log L * (τ₀ * L ^ σ) * (k : ℝ) ^ σ +
          τ₀ * L ^ σ * (k : ℝ) ^ σ * Real.log (k : ℝ) := by ring

private lemma lacunary_interior_step {σ τ₀ C₀ L a b : ℝ} (hσ : 1 < σ) (hab : a < b)
    (hτ₀ : 0 < τ₀) (hC₀ : 0 < C₀) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc a b))
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hbound : ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n))
    {n k : ℕ} (hnk : d n < k) (hk_lt : k < d (n + 1)) :
    sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
      2 * C₀ * (interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) *
        extGevreyWeight (τ₀ * L ^ σ) σ k := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hdiff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  let m : ℕ := d (n + 1) - d n
  let l : ℕ := k - d n
  let g : ℝ → ℝ := iteratedDerivWithin (d n) f (Set.Icc a b)
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hl1 : 1 ≤ l := by dsimp [l]; omega
  have hlm : l < m := by dsimp [l, m]; omega
  have hg : ContDiffOn ℝ m g (Set.Icc a b) :=
    contDiffOn_iteratedDerivWithin_of_infty hdiff hf (d n) m
  have hiter_l : iteratedDerivWithin l g (Set.Icc a b) =
      iteratedDerivWithin k f (Set.Icc a b) := by
    dsimp [g, l]
    rw [iteratedDerivWithin_add, Nat.sub_add_cancel hnk.le]
  have hiter_m : iteratedDerivWithin m g (Set.Icc a b) =
      iteratedDerivWithin (d (n + 1)) f (Set.Icc a b) := by
    dsimp [g, m]
    rw [iteratedDerivWithin_add, Nat.sub_add_cancel (by omega : d n ≤ d (n + 1))]
  let G₀ : ℝ := sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b)
  let Gₘ : ℝ := sSup ((fun x ↦ |iteratedDerivWithin (d (n + 1)) f (Set.Icc a b) x|) '' Set.Icc a b)
  have hG₀_nn : 0 ≤ G₀ := sSup_abs_iteratedDerivWithin_nonneg hab hf (d n)
  have hGₘ_nn : 0 ≤ Gₘ := sSup_abs_iteratedDerivWithin_nonneg hab hf (d (n + 1))
  have hcg := hg.sSup_abs_iteratedDerivWithin_le_cartanGorny hab hm2 hl1 hlm
  rw [hiter_l, hiter_m] at hcg
  change sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
    2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l * G₀ ^ (1 - (l : ℝ) / (m : ℝ)) *
      (max ((Nat.factorial m : ℝ) * G₀ * (2 / (b - a)) ^ m) Gₘ) ^ ((l : ℝ) / (m : ℝ)) at hcg
  let B : ℝ := (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l
  have hB_nn : 0 ≤ B := by positivity
  have hB_le : B ≤ (Real.exp (Real.exp 1 * (L - 1))) ^ ((k : ℝ) ^ σ) :=
    lacunary_coeff_bound hσ hd hnk hk_lt
  let θ' : ℝ := (l : ℝ) / (m : ℝ)
  let θ : ℝ := 1 - θ'
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
  have hθ'_pos : 0 < θ' := div_pos hl_pos hm_pos
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hlm))
  have hθ'_nn : 0 ≤ θ' := hθ'_pos.le
  have hθ_nn : 0 ≤ θ := hθ_pos.le
  have hθ_sum : θ + θ' = 1 := sub_add_cancel 1 θ'
  let h₁ : ℝ := Real.exp (Real.exp 1 * (L - 1))
  let h₂ : ℝ := Real.exp (L * Real.log (max (2 * L / (b - a)) 1) +
    L * (1 / (Real.exp 1 * (σ - 1))))
  let h₃ : ℝ := L ^ (τ₀ * L ^ σ)
  have h₁_pos : 0 < h₁ := Real.exp_pos _
  have h₂_pos : 0 < h₂ := Real.exp_pos _
  have h₃_pos : 0 < h₃ := Real.rpow_pos_of_pos hL_pos _
  have h₁₂_le : h₁ * h₂ ≤ interpBase σ τ₀ L (b - a) := le_max_left _ _
  have h₁₃_le : h₁ * h₃ ≤ interpBase σ τ₀ L (b - a) := le_max_right _ _
  have hG₀_le : G₀ ≤ C₀ * extGevreyWeight τ₀ σ (d n) := hbound n
  have hGₘ_le : Gₘ ≤ C₀ * extGevreyWeight τ₀ σ (d (n + 1)) := hbound (n + 1)
  have hw_k_nn : 0 ≤ extGevreyWeight (τ₀ * L ^ σ) σ k := (extGevreyWeight_pos _ _ _).le
  rcases le_total Gₘ ((Nat.factorial m : ℝ) * G₀ * (2 / (b - a)) ^ m) with hcase1 | hcase2
  · rw [max_eq_left hcase1] at hcg
    have hsplit : G₀ ^ θ * ((Nat.factorial m : ℝ) * G₀ * (2 / (b - a)) ^ m) ^ θ' =
        ((Nat.factorial m : ℝ) * (2 / (b - a)) ^ m) ^ θ' * G₀ := by
      have hrearr : (Nat.factorial m : ℝ) * G₀ * (2 / (b - a)) ^ m =
          ((Nat.factorial m : ℝ) * (2 / (b - a)) ^ m) * G₀ := by ring
      rw [hrearr, Real.mul_rpow (by positivity) hG₀_nn, ← mul_assoc, mul_comm (G₀ ^ θ) _,
        mul_assoc, ← Real.rpow_add' hG₀_nn (by linarith : θ + θ' ≠ 0), hθ_sum, Real.rpow_one]
    have hfac1 : ((Nat.factorial m : ℝ) * (2 / (b - a)) ^ m) ^ θ' ≤ h₂ ^ ((k : ℝ) ^ σ) :=
      lacunary_case1_factor_bound hσ hba_pos hd hnk hk_lt
    have hw_mono : extGevreyWeight τ₀ σ (d n) ≤ extGevreyWeight (τ₀ * L ^ σ) σ k := by
      have h1 : extGevreyWeight τ₀ σ (d n) ≤ extGevreyWeight τ₀ σ k :=
        extGevreyWeight_monotone hτ₀.le hσ_pos.le hnk.le
      have h2 : extGevreyWeight τ₀ σ k ≤ extGevreyWeight (τ₀ * L ^ σ) σ k :=
        extGevreyWeight_mono_tau
          (le_mul_of_one_le_right hτ₀.le (Real.one_le_rpow hL.le hσ_pos.le)) k
      exact h1.trans h2
    calc sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b)
        ≤ 2 * B * G₀ ^ θ * ((Nat.factorial m : ℝ) * G₀ * (2 / (b - a)) ^ m) ^ θ' := hcg
      _ = 2 * B * (((Nat.factorial m : ℝ) * (2 / (b - a)) ^ m) ^ θ' * G₀) := by
          rw [mul_assoc (2 * B), hsplit]
      _ ≤ 2 * (h₁ ^ ((k : ℝ) ^ σ)) * (h₂ ^ ((k : ℝ) ^ σ) * (C₀ * extGevreyWeight τ₀ σ (d n))) := by
          gcongr
      _ ≤ 2 * (h₁ ^ ((k : ℝ) ^ σ)) *
            (h₂ ^ ((k : ℝ) ^ σ) * (C₀ * extGevreyWeight (τ₀ * L ^ σ) σ k)) := by
          gcongr
      _ = 2 * C₀ * (h₁ * h₂) ^ ((k : ℝ) ^ σ) * extGevreyWeight (τ₀ * L ^ σ) σ k := by
          rw [Real.mul_rpow h₁_pos.le h₂_pos.le]; ring
      _ ≤ 2 * C₀ * (interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) *
            extGevreyWeight (τ₀ * L ^ σ) σ k := by
          have hbase_pow :
              (h₁ * h₂) ^ ((k : ℝ) ^ σ) ≤ (interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) :=
            Real.rpow_le_rpow (mul_nonneg h₁_pos.le h₂_pos.le) h₁₂_le
              (Real.rpow_nonneg (Nat.cast_nonneg k) σ)
          gcongr
  · rw [max_eq_right hcase2] at hcg
    have hG₀_rpow : G₀ ^ θ ≤ (C₀ * extGevreyWeight τ₀ σ (d n)) ^ θ :=
      Real.rpow_le_rpow hG₀_nn hG₀_le hθ_nn
    have hGₘ_rpow : Gₘ ^ θ' ≤ (C₀ * extGevreyWeight τ₀ σ (d (n + 1))) ^ θ' :=
      Real.rpow_le_rpow hGₘ_nn hGₘ_le hθ'_nn
    have hC₀_dn_nn : 0 ≤ (C₀ * extGevreyWeight τ₀ σ (d n)) ^ θ :=
      Real.rpow_nonneg (mul_nonneg hC₀.le (extGevreyWeight_pos _ _ _).le) _
    have hprod_C₀ : (C₀ * extGevreyWeight τ₀ σ (d n)) ^ θ *
        (C₀ * extGevreyWeight τ₀ σ (d (n + 1))) ^ θ' =
        C₀ * ((extGevreyWeight τ₀ σ (d n)) ^ θ * (extGevreyWeight τ₀ σ (d (n + 1))) ^ θ') := by
      rw [Real.mul_rpow hC₀.le (extGevreyWeight_pos _ _ _).le,
        Real.mul_rpow hC₀.le (extGevreyWeight_pos _ _ _).le]
      have hC₀_pow : C₀ ^ θ * C₀ ^ θ' = C₀ := by
        rw [← Real.rpow_add hC₀, hθ_sum, Real.rpow_one]
      calc C₀ ^ θ * (extGevreyWeight τ₀ σ (d n)) ^ θ *
            (C₀ ^ θ' * (extGevreyWeight τ₀ σ (d (n + 1))) ^ θ')
          = (C₀ ^ θ * C₀ ^ θ') *
              ((extGevreyWeight τ₀ σ (d n)) ^ θ *
                (extGevreyWeight τ₀ σ (d (n + 1))) ^ θ') := by ring
        _ = C₀ * ((extGevreyWeight τ₀ σ (d n)) ^ θ *
              (extGevreyWeight τ₀ σ (d (n + 1))) ^ θ') := by rw [hC₀_pow]
    have hw_case2 := lacunary_case2_weight_bound hσ hτ₀ hd hnk hk_lt
    calc sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b)
        ≤ 2 * B * G₀ ^ θ * Gₘ ^ θ' := hcg
      _ ≤ 2 * (h₁ ^ ((k : ℝ) ^ σ)) *
            (C₀ * extGevreyWeight τ₀ σ (d n)) ^ θ *
            (C₀ * extGevreyWeight τ₀ σ (d (n + 1))) ^ θ' := by gcongr
      _ = 2 * (h₁ ^ ((k : ℝ) ^ σ)) *
            (C₀ * ((extGevreyWeight τ₀ σ (d n)) ^ θ *
              (extGevreyWeight τ₀ σ (d (n + 1))) ^ θ')) := by
          rw [mul_assoc (2 * h₁ ^ ((k : ℝ) ^ σ)), hprod_C₀]
      _ ≤ 2 * (h₁ ^ ((k : ℝ) ^ σ)) *
            (C₀ * (h₃ ^ ((k : ℝ) ^ σ) * extGevreyWeight (τ₀ * L ^ σ) σ k)) := by
          gcongr
      _ = 2 * C₀ * (h₁ * h₃) ^ ((k : ℝ) ^ σ) * extGevreyWeight (τ₀ * L ^ σ) σ k := by
          rw [Real.mul_rpow h₁_pos.le h₃_pos.le]; ring
      _ ≤ 2 * C₀ * (interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) *
            extGevreyWeight (τ₀ * L ^ σ) σ k := by
          have hbase_pow :
              (h₁ * h₃) ^ ((k : ℝ) ^ σ) ≤ (interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) :=
            Real.rpow_le_rpow (mul_nonneg h₁_pos.le h₃_pos.le) h₁₃_le
              (Real.rpow_nonneg (Nat.cast_nonneg k) σ)
          gcongr

private lemma initial_order_bound {σ τ₀ C₀ a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc a b))
    {d₀ k : ℕ} (hd₀ : 1 ≤ d₀) (hk : k < d₀)
    (hd₀_bound : sSup ((fun x ↦ |iteratedDerivWithin d₀ f (Set.Icc a b) x|) '' Set.Icc a b) ≤
      C₀ * extGevreyWeight τ₀ σ d₀) :
    sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
      initInterpConst σ τ₀ C₀ (b - a) d₀
        (sSup ((fun x ↦ |f x|) '' Set.Icc a b)) := by
  let F₀ : ℝ := sSup ((fun x ↦ |f x|) '' Set.Icc a b)
  have hF₀_nn : 0 ≤ F₀ := by
    simpa only [iteratedDerivWithin_zero] using sSup_abs_iteratedDerivWithin_nonneg hab hf 0
  rcases eq_or_ne k 0 with rfl | hk_ne
  · rw [iteratedDerivWithin_zero]
    change F₀ ≤ initInterpConst σ τ₀ C₀ (b - a) d₀ F₀
    rw [initInterpConst_def]
    split_ifs with hd₀1
    · exact le_max_left F₀ 1
    · have hd₀_ge2 : 2 ≤ d₀ := by omega
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
      have h1 : (1 : ℝ) ≤ 2 * (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ d₀ := by
        have hbase : (1 : ℝ) ≤ Real.exp 1 ^ 2 * (d₀ : ℝ) := by
          have he : (1 : ℝ) ≤ Real.exp 1 ^ 2 :=
            one_le_pow₀ (Real.one_le_exp zero_le_one)
          have hd : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr hd₀
          nlinarith
        have hpow : (1 : ℝ) ≤ (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ d₀ := one_le_pow₀ hbase
        linarith
      have hQ : (1 : ℝ) ≤ max 1 (max ((Nat.factorial d₀ : ℝ) * max F₀ 1 * (2 / (b - a)) ^ d₀)
          (C₀ * extGevreyWeight τ₀ σ d₀)) := le_max_left _ _
      calc F₀
          ≤ max F₀ 1 := le_max_left F₀ 1
        _ = 1 * max F₀ 1 * 1 := by ring
        _ ≤ 2 * (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ d₀ * max F₀ 1 *
              max 1 (max ((Nat.factorial d₀ : ℝ) * max F₀ 1 * (2 / (b - a)) ^ d₀)
                (C₀ * extGevreyWeight τ₀ σ d₀)) := by
            have hF₀1_nn : 0 ≤ max F₀ 1 := le_trans zero_le_one (le_max_right F₀ 1)
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hF₀1_nn) hQ zero_le_one (by positivity)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
    have hd₀_ge2 : 2 ≤ d₀ := by omega
    have hnot_le1 : ¬ d₀ ≤ 1 := by omega
    rw [initInterpConst_def, ite_eq_right hnot_le1]
    have hcg := (hf.of_le (natCast_le_infty d₀)).sSup_abs_iteratedDerivWithin_le_cartanGorny
      hab hd₀_ge2 hk1 hk
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hθ'_nn : 0 ≤ (k : ℝ) / (d₀ : ℝ) := by positivity
    have hθ'_le1 : (k : ℝ) / (d₀ : ℝ) ≤ 1 :=
      (div_le_one hd₀_pos).mpr (Nat.cast_le.mpr hk.le)
    have hθ_nn : 0 ≤ 1 - (k : ℝ) / (d₀ : ℝ) := sub_nonneg.mpr hθ'_le1
    have hθ_le1 : 1 - (k : ℝ) / (d₀ : ℝ) ≤ 1 := by linarith
    have hcoeff_le : (Real.exp 1 ^ 2 * (d₀ : ℝ) / (k : ℝ)) ^ k ≤
        (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ d₀ := by
      have hdiv_le : Real.exp 1 ^ 2 * (d₀ : ℝ) / (k : ℝ) ≤ Real.exp 1 ^ 2 * (d₀ : ℝ) :=
        div_le_self (by positivity) (Nat.one_le_cast.mpr hk1)
      have hbase_ge1 : (1 : ℝ) ≤ Real.exp 1 ^ 2 * (d₀ : ℝ) := by
        have he : (1 : ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
        have hd : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr hd₀
        nlinarith
      calc (Real.exp 1 ^ 2 * (d₀ : ℝ) / (k : ℝ)) ^ k
          ≤ (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ k :=
            pow_le_pow_left₀ (by positivity) hdiv_le k
        _ ≤ (Real.exp 1 ^ 2 * (d₀ : ℝ)) ^ d₀ :=
            pow_le_pow_right₀ hbase_ge1 hk.le
    let M₀ : ℝ := max F₀ 1
    have hM₀_ge1 : 1 ≤ M₀ := le_max_right F₀ 1
    have hF₀_pow : F₀ ^ (1 - (k : ℝ) / (d₀ : ℝ)) ≤ M₀ := by
      calc F₀ ^ (1 - (k : ℝ) / (d₀ : ℝ))
          ≤ M₀ ^ (1 - (k : ℝ) / (d₀ : ℝ)) :=
            Real.rpow_le_rpow hF₀_nn (le_max_left F₀ 1) hθ_nn
        _ ≤ M₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM₀_ge1 hθ_le1
        _ = M₀ := Real.rpow_one M₀
    let Q : ℝ := max 1 (max ((Nat.factorial d₀ : ℝ) * M₀ * (2 / (b - a)) ^ d₀)
      (C₀ * extGevreyWeight τ₀ σ d₀))
    have hQ_ge1 : 1 ≤ Q := le_max_left _ _
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hmax_le_Q : max ((Nat.factorial d₀ : ℝ) * F₀ * (2 / (b - a)) ^ d₀)
        (sSup ((fun x ↦ |iteratedDerivWithin d₀ f (Set.Icc a b) x|) '' Set.Icc a b)) ≤ Q := by
      refine max_le ?_ ?_
      · have h1 : (Nat.factorial d₀ : ℝ) * F₀ * (2 / (b - a)) ^ d₀ ≤
            (Nat.factorial d₀ : ℝ) * M₀ * (2 / (b - a)) ^ d₀ := by
          have hF : F₀ ≤ M₀ := le_max_left F₀ 1
          gcongr
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact hd₀_bound.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hmax_nn : 0 ≤ max ((Nat.factorial d₀ : ℝ) * F₀ * (2 / (b - a)) ^ d₀)
        (sSup ((fun x ↦ |iteratedDerivWithin d₀ f (Set.Icc a b) x|) '' Set.Icc a b)) :=
      le_max_of_le_left (by positivity)
    have hQ_pow : (max ((Nat.factorial d₀ : ℝ) * F₀ * (2 / (b - a)) ^ d₀)
        (sSup ((fun x ↦ |iteratedDerivWithin d₀ f (Set.Icc a b) x|) '' Set.Icc a b))) ^
          ((k : ℝ) / (d₀ : ℝ)) ≤ Q := by
      calc (max ((Nat.factorial d₀ : ℝ) * F₀ * (2 / (b - a)) ^ d₀)
            (sSup ((fun x ↦ |iteratedDerivWithin d₀ f (Set.Icc a b) x|) '' Set.Icc a b))) ^
              ((k : ℝ) / (d₀ : ℝ))
          ≤ Q ^ ((k : ℝ) / (d₀ : ℝ)) := Real.rpow_le_rpow hmax_nn hmax_le_Q hθ'_nn
        _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ_ge1 hθ'_le1
        _ = Q := Real.rpow_one Q
    exact hcg.trans (by gcongr)

/-! ### Main interpolation theorems (Theorems 3.4 and 3.5) -/

/-- **Theorem 3.4 (Exact constant for all orders `k ≥ d 0`)**: under lacunary extended Gevrey
bounds at orders `d n`, every derivative order `k ≥ d 0` satisfies the explicit extended Gevrey
estimate with exponent parameter `interpTau σ τ₀ L = 2 * τ₀ * L ^ σ` and multiplicative constant
`interpConst σ τ₀ C₀ L (b - a)`. -/
theorem extGevrey_roumieu_interpolation_of_le {σ τ₀ C₀ L a b : ℝ} (hσ : 1 < σ) (hab : a < b)
    (hτ₀ : 0 < τ₀) (hC₀ : 0 < C₀) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc a b))
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hbound : ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n))
    {k : ℕ} (hk : d 0 ≤ k) :
    sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
      interpConst σ τ₀ C₀ L (b - a) * extGevreyWeight (interpTau σ τ₀ L) σ k := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hτ_pos : 0 < interpTau σ τ₀ L := interpTau_pos hτ₀ hL_pos
  have hbase_pos : 0 < interpBase σ τ₀ L (b - a) := interpBase_pos σ τ₀ L (b - a)
  have habsorb := rpow_mul_extGevreyWeight_half_le hbase_pos hτ_pos hσ k
  have hhalf_tau : interpTau σ τ₀ L / 2 = τ₀ * L ^ σ := by
    rw [interpTau_def]; ring
  rw [hhalf_tau] at habsorb
  obtain ⟨n, hdn_le, hk_lt⟩ := exists_lacunary_bracket hd hk
  rcases eq_or_lt_of_le hdn_le with rfl | hdn_lt
  · have hmono : extGevreyWeight τ₀ σ (d n) ≤ extGevreyWeight (interpTau σ τ₀ L) σ (d n) := by
      rw [interpTau_def]
      refine extGevreyWeight_mono_tau ?_ (d n)
      calc τ₀
          = τ₀ * 1 := (mul_one τ₀).symm
        _ ≤ τ₀ * (2 * L ^ σ) :=
            mul_le_mul_of_nonneg_left
              (one_le_mul_of_one_le_of_one_le one_le_two (Real.one_le_rpow hL.le hσ_pos.le))
              hτ₀.le
        _ = 2 * τ₀ * L ^ σ := by ring
    have hA_ge1 : 1 ≤ extGevreyAbsorbConst (interpBase σ τ₀ L (b - a)) (interpTau σ τ₀ L) σ :=
      one_le_extGevreyAbsorbConst hbase_pos.le hτ_pos.le hσ_pos.le
    calc sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b)
        ≤ C₀ * extGevreyWeight τ₀ σ (d n) := hbound n
      _ ≤ C₀ * extGevreyWeight (interpTau σ τ₀ L) σ (d n) :=
          mul_le_mul_of_nonneg_left hmono hC₀.le
      _ ≤ (2 * C₀ * extGevreyAbsorbConst (interpBase σ τ₀ L (b - a)) (interpTau σ τ₀ L) σ) *
            extGevreyWeight (interpTau σ τ₀ L) σ (d n) := by
          have hw_nn : 0 ≤ extGevreyWeight (interpTau σ τ₀ L) σ (d n) :=
            (extGevreyWeight_pos _ _ _).le
          have hC_le : C₀ ≤ 2 * C₀ *
              extGevreyAbsorbConst (interpBase σ τ₀ L (b - a)) (interpTau σ τ₀ L) σ := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hC_le hw_nn
  · have hstep := lacunary_interior_step hσ hab hτ₀ hC₀ hf hd hbound hdn_lt hk_lt
    calc sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b)
        ≤ 2 * C₀ * ((interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) *
            extGevreyWeight (τ₀ * L ^ σ) σ k) := by
          linarith [hstep, show 2 * C₀ * (interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) *
            extGevreyWeight (τ₀ * L ^ σ) σ k =
            2 * C₀ * ((interpBase σ τ₀ L (b - a)) ^ ((k : ℝ) ^ σ) *
              extGevreyWeight (τ₀ * L ^ σ) σ k) from by ring]
      _ ≤ 2 * C₀ * (extGevreyAbsorbConst (interpBase σ τ₀ L (b - a)) (interpTau σ τ₀ L) σ *
            extGevreyWeight (interpTau σ τ₀ L) σ k) :=
          mul_le_mul_of_nonneg_left habsorb (by positivity)
      _ = interpConst σ τ₀ C₀ L (b - a) * extGevreyWeight (interpTau σ τ₀ L) σ k := by
          rw [interpConst_def]; ring

/-- **Theorem 3.4 (Quantitative Roumieu interpolation across all derivative orders `k : ℕ`)**:
under lacunary extended Gevrey bounds along `d`, every derivative order `k : ℕ` satisfies the
extended Gevrey bound with exponent parameter `interpTau σ τ₀ L = 2 * τ₀ * L ^ σ` and explicit
constant `max (interpConst σ τ₀ C₀ L (b - a)) (initInterpConst σ τ₀ C₀ (b - a) (d 0) F₀)`. -/
theorem extGevrey_roumieu_interpolation_quantitative {σ τ₀ C₀ L a b : ℝ} (hσ : 1 < σ)
    (hab : a < b) (hτ₀ : 0 < τ₀) (hC₀ : 0 < C₀) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hbound : ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n))
    (k : ℕ) :
    sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
      max (interpConst σ τ₀ C₀ L (b - a))
        (initInterpConst σ τ₀ C₀ (b - a) (d 0)
          (sSup ((fun x ↦ |f x|) '' Set.Icc a b))) *
        extGevreyWeight (interpTau σ τ₀ L) σ k := by
  have hτ_pos : 0 < interpTau σ τ₀ L := interpTau_pos hτ₀ (zero_lt_one.trans hd.one_lt_ratio)
  have hw_nn : 0 ≤ extGevreyWeight (interpTau σ τ₀ L) σ k := (extGevreyWeight_pos _ _ _).le
  by_cases hk : d 0 ≤ k
  · exact (extGevrey_roumieu_interpolation_of_le hσ hab hτ₀ hC₀ hf hd hbound hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_nn)
  · push Not at hk
    have hinit := initial_order_bound hab hf hd.one_le_zero hk (hbound 0)
    have hw_ge1 : 1 ≤ extGevreyWeight (interpTau σ τ₀ L) σ k :=
      one_le_extGevreyWeight hτ_pos.le σ k
    have hinit_pos := initInterpConst_pos σ τ₀ C₀ (b - a) (d 0)
      (sSup ((fun x ↦ |f x|) '' Set.Icc a b))
    calc sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b)
        ≤ initInterpConst σ τ₀ C₀ (b - a) (d 0)
            (sSup ((fun x ↦ |f x|) '' Set.Icc a b)) * 1 := by
          linarith
      _ ≤ initInterpConst σ τ₀ C₀ (b - a) (d 0)
            (sSup ((fun x ↦ |f x|) '' Set.Icc a b)) *
            extGevreyWeight (interpTau σ τ₀ L) σ k :=
          mul_le_mul_of_nonneg_left hw_ge1 hinit_pos.le
      _ ≤ max (interpConst σ τ₀ C₀ L (b - a))
            (initInterpConst σ τ₀ C₀ (b - a) (d 0)
              (sSup ((fun x ↦ |f x|) '' Set.Icc a b))) *
            extGevreyWeight (interpTau σ τ₀ L) σ k :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hw_nn

/-- **Theorem 3.4 (Exact constant `interpConst` across all `k : ℕ` when initial orders `< d 0`
are bounded)**: when `sSup (|f^(k)| '' [a, b]) ≤ C₀ * M_k^{τ₀, σ}` also holds for `k < d 0`
(for example, when `d 0 = 1` and `sSup (|f| '' [a, b]) ≤ C₀`), the bound holds for every `k : ℕ`
with the exact constant `interpConst σ τ₀ C₀ L (b - a)`. -/
theorem extGevrey_roumieu_interpolation_exact_of_init {σ τ₀ C₀ L a b : ℝ} (hσ : 1 < σ)
    (hab : a < b) (hτ₀ : 0 < τ₀) (hC₀ : 0 < C₀) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hbound : ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n))
    (hinit : ∀ k < d 0,
      sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ k)
    (k : ℕ) :
    sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
      interpConst σ τ₀ C₀ L (b - a) * extGevreyWeight (interpTau σ τ₀ L) σ k := by
  by_cases hk : d 0 ≤ k
  · exact extGevrey_roumieu_interpolation_of_le hσ hab hτ₀ hC₀ hf hd hbound hk
  · push Not at hk
    have hL : 1 < L := hd.one_lt_ratio
    have hL_pos : 0 < L := zero_lt_one.trans hL
    have hσ_pos : 0 < σ := zero_lt_one.trans hσ
    have hτ_pos : 0 < interpTau σ τ₀ L := interpTau_pos hτ₀ hL_pos
    have hbase_pos : 0 < interpBase σ τ₀ L (b - a) := interpBase_pos σ τ₀ L (b - a)
    have hmono : extGevreyWeight τ₀ σ k ≤ extGevreyWeight (interpTau σ τ₀ L) σ k := by
      rw [interpTau_def]
      refine extGevreyWeight_mono_tau ?_ k
      calc τ₀
          = τ₀ * 1 := (mul_one τ₀).symm
        _ ≤ τ₀ * (2 * L ^ σ) :=
            mul_le_mul_of_nonneg_left
              (one_le_mul_of_one_le_of_one_le one_le_two (Real.one_le_rpow hL.le hσ_pos.le))
              hτ₀.le
        _ = 2 * τ₀ * L ^ σ := by ring
    have hA_ge1 : 1 ≤ extGevreyAbsorbConst (interpBase σ τ₀ L (b - a)) (interpTau σ τ₀ L) σ :=
      one_le_extGevreyAbsorbConst hbase_pos.le hτ_pos.le hσ_pos.le
    calc sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b)
        ≤ C₀ * extGevreyWeight τ₀ σ k := hinit k hk
      _ ≤ C₀ * extGevreyWeight (interpTau σ τ₀ L) σ k :=
          mul_le_mul_of_nonneg_left hmono hC₀.le
      _ ≤ interpConst σ τ₀ C₀ L (b - a) * extGevreyWeight (interpTau σ τ₀ L) σ k := by
          rw [interpConst_def]
          have hw_nn : 0 ≤ extGevreyWeight (interpTau σ τ₀ L) σ k :=
            (extGevreyWeight_pos _ _ _).le
          have hC_le : C₀ ≤ 2 * C₀ *
              extGevreyAbsorbConst (interpBase σ τ₀ L (b - a)) (interpTau σ τ₀ L) σ := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hC_le hw_nn

/-- **Theorem 3.4 (Existential Roumieu extended Gevrey interpolation on `[a, b]`)**: if
`f ∈ C^∞([a, b])` satisfies Roumieu-type extended Gevrey derivative bounds along a lacunary
sequence `d`, then `f` satisfies Roumieu-type extended Gevrey bounds across all derivative
orders `k : ℕ`. -/
theorem extGevrey_roumieu_interpolation {σ L a b : ℝ} (hσ : 1 < σ) (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hex : ∃ τ₀ > 0, ∃ C₀ > 0, ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n)) :
    ∃ τ > 0, ∃ C > 0, ∀ k : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C * extGevreyWeight τ σ k := by
  obtain ⟨τ₀, hτ₀, C₀, hC₀, hbound⟩ := hex
  refine ⟨interpTau σ τ₀ L, interpTau_pos hτ₀ (zero_lt_one.trans hd.one_lt_ratio),
    max (interpConst σ τ₀ C₀ L (b - a))
      (initInterpConst σ τ₀ C₀ (b - a) (d 0) (sSup ((fun x ↦ |f x|) '' Set.Icc a b))),
    lt_of_lt_of_le (interpConst_pos hC₀) (le_max_left _ _),
    extGevrey_roumieu_interpolation_quantitative hσ hab hτ₀ hC₀ hf hd hbound⟩

/-- **Global `ContDiff ℝ ∞` quantitative Roumieu interpolation on `[a, b]`**: specialization of
`extGevrey_roumieu_interpolation_quantitative` using ordinary `iteratedDeriv k f` on compact
intervals `[a, b]` (`a < b`). -/
theorem extGevrey_roumieu_interpolation_global_quantitative {σ τ₀ C₀ L a b : ℝ} (hσ : 1 < σ)
    (hab : a < b) (hτ₀ : 0 < τ₀) (hC₀ : 0 < C₀) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hbound : ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDeriv (d n) f x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n))
    (k : ℕ) :
    sSup ((fun x ↦ |iteratedDeriv k f x|) '' Set.Icc a b) ≤
      max (interpConst σ τ₀ C₀ L (b - a))
        (initInterpConst σ τ₀ C₀ (b - a) (d 0)
          (sSup ((fun x ↦ |f x|) '' Set.Icc a b))) *
        extGevreyWeight (interpTau σ τ₀ L) σ k := by
  have hdiff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have heq_img : ∀ m : ℕ,
      (fun x ↦ |iteratedDerivWithin m f (Set.Icc a b) x|) '' Set.Icc a b =
        (fun x ↦ |iteratedDeriv m f x|) '' Set.Icc a b := by
    intro m
    refine Set.image_congr fun x hx ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (natCast_le_infty m)) hx]
  have hbound' : ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n) := fun n ↦ by
    rw [heq_img (d n)]
    exact hbound n
  rw [← heq_img k]
  exact extGevrey_roumieu_interpolation_quantitative hσ hab hτ₀ hC₀ hf.contDiffOn hd hbound' k

/-- **Global `ContDiff ℝ ∞` existential Roumieu interpolation on `[a, b]`**. -/
theorem extGevrey_roumieu_interpolation_global {σ L a b : ℝ} (hσ : 1 < σ) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hex : ∃ τ₀ > 0, ∃ C₀ > 0, ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDeriv (d n) f x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n)) :
    ∃ τ > 0, ∃ C > 0, ∀ k : ℕ,
      sSup ((fun x ↦ |iteratedDeriv k f x|) '' Set.Icc a b) ≤
        C * extGevreyWeight τ σ k := by
  obtain ⟨τ₀, hτ₀, C₀, hC₀, hbound⟩ := hex
  refine ⟨interpTau σ τ₀ L, interpTau_pos hτ₀ (zero_lt_one.trans hd.one_lt_ratio),
    max (interpConst σ τ₀ C₀ L (b - a))
      (initInterpConst σ τ₀ C₀ (b - a) (d 0) (sSup ((fun x ↦ |f x|) '' Set.Icc a b))),
    lt_of_lt_of_le (interpConst_pos hC₀) (le_max_left _ _),
    extGevrey_roumieu_interpolation_global_quantitative hσ hab hτ₀ hC₀ hf hd hbound⟩

/-- **Theorem 3.5 (Beurling extended Gevrey interpolation on `[a, b]`)**: if `f ∈ C^∞([a, b])`
satisfies extended Gevrey bounds along a lacunary sequence `d` for every `τ₀ > 0`, then `f`
satisfies extended Gevrey bounds across all derivative orders `k : ℕ` for every `τ > 0`. -/
theorem extGevrey_beurling_interpolation {σ L a b : ℝ} (hσ : 1 < σ) (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hall : ∀ τ₀ > 0, ∃ C₀ > 0, ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n)) :
    ∀ τ > 0, ∃ C > 0, ∀ k : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin k f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C * extGevreyWeight τ σ k := by
  intro τ hτ
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  let τ₀ : ℝ := τ / (2 * L ^ σ)
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  obtain ⟨C₀, hC₀, hbound⟩ := hall τ₀ hτ₀
  have htau_eq : interpTau σ τ₀ L = τ := by
    dsimp [interpTau, τ₀]
    field_simp [(Real.rpow_pos_of_pos hL_pos σ).ne']
  refine ⟨max (interpConst σ τ₀ C₀ L (b - a))
      (initInterpConst σ τ₀ C₀ (b - a) (d 0) (sSup ((fun x ↦ |f x|) '' Set.Icc a b))),
    lt_of_lt_of_le (interpConst_pos hC₀) (le_max_left _ _), fun k ↦ ?_⟩
  have hq := extGevrey_roumieu_interpolation_quantitative hσ hab hτ₀ hC₀ hf hd hbound k
  rwa [htau_eq] at hq

/-- **Global `ContDiff ℝ ∞` Beurling extended Gevrey interpolation on `[a, b]`**. -/
theorem extGevrey_beurling_interpolation_global {σ L a b : ℝ} (hσ : 1 < σ) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hall : ∀ τ₀ > 0, ∃ C₀ > 0, ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDeriv (d n) f x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n)) :
    ∀ τ > 0, ∃ C > 0, ∀ k : ℕ,
      sSup ((fun x ↦ |iteratedDeriv k f x|) '' Set.Icc a b) ≤
        C * extGevreyWeight τ σ k := by
  have hdiff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have heq_img : ∀ m : ℕ,
      (fun x ↦ |iteratedDerivWithin m f (Set.Icc a b) x|) '' Set.Icc a b =
        (fun x ↦ |iteratedDeriv m f x|) '' Set.Icc a b := by
    intro m
    refine Set.image_congr fun x hx ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (natCast_le_infty m)) hx]
  have hall' : ∀ τ₀ > 0, ∃ C₀ > 0, ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (d n) f (Set.Icc a b) x|) '' Set.Icc a b) ≤
        C₀ * extGevreyWeight τ₀ σ (d n) := by
    intro τ₀ hτ₀
    obtain ⟨C₀, hC₀, hb⟩ := hall τ₀ hτ₀
    refine ⟨C₀, hC₀, fun n ↦ ?_⟩
    rw [heq_img (d n)]
    exact hb n
  intro τ hτ
  obtain ⟨C, hC, hk⟩ := extGevrey_beurling_interpolation hσ hab hf.contDiffOn hd hall' τ hτ
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [← heq_img k]
  exact hk k

/-! ### Concrete non-vacuity witness -/

/-- Non-vacuity witness for Theorems 3.4 and 3.5: on `[0, 1]` with the lacunary sequence
`d n = 2 ^ n` (`L = 2`) and any `σ > 1`, `Real.exp` satisfies both the Roumieu and Beurling
lacunary extended Gevrey hypotheses (with `C₀ = Real.exp 1` for every `τ₀ > 0`) as well as the
interpolated conclusions across all derivative orders `k : ℕ`. -/
theorem exp_unit_roumieu_beurling_witness {σ : ℝ} (hσ : 1 < σ) :
    HasLacunaryGrowthPos (fun n ↦ 2 ^ n) 2 ∧
      ContDiffOn ℝ ∞ Real.exp (Set.Icc (0 : ℝ) 1) ∧
      (∀ τ₀ > 0, ∀ n : ℕ,
        sSup ((fun x ↦ |iteratedDerivWithin (2 ^ n) Real.exp (Set.Icc (0 : ℝ) 1) x|) ''
          Set.Icc (0 : ℝ) 1) ≤ Real.exp 1 * extGevreyWeight τ₀ σ (2 ^ n)) ∧
      (∀ τ > 0, ∃ C > 0, ∀ k : ℕ,
        sSup ((fun x ↦ |iteratedDerivWithin k Real.exp (Set.Icc (0 : ℝ) 1) x|) ''
          Set.Icc (0 : ℝ) 1) ≤ C * extGevreyWeight τ σ k) := by
  have hd : HasLacunaryGrowthPos (fun n ↦ 2 ^ n) 2 := hasLacunaryGrowthPos_two_pow
  have hcd : ContDiffOn ℝ ∞ Real.exp (Set.Icc (0 : ℝ) 1) := Real.contDiff_exp.contDiffOn
  have hdiff : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hall_bound : ∀ τ₀ > 0, ∀ n : ℕ,
      sSup ((fun x ↦ |iteratedDerivWithin (2 ^ n) Real.exp (Set.Icc (0 : ℝ) 1) x|) ''
        Set.Icc (0 : ℝ) 1) ≤ Real.exp 1 * extGevreyWeight τ₀ σ (2 ^ n) := by
    intro τ₀ hτ₀ n
    have hsup_le : sSup ((fun x ↦ |iteratedDerivWithin (2 ^ n) Real.exp (Set.Icc (0 : ℝ) 1) x|) ''
        Set.Icc (0 : ℝ) 1) ≤ Real.exp 1 := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hexp_deriv : iteratedDeriv (2 ^ n) Real.exp x = Real.exp x := by
        simpa using congrFun (iteratedDeriv_exp_const_mul (2 ^ n) 1) x
      rw [iteratedDerivWithin_eq_iteratedDeriv hdiff
        (Real.contDiff_exp.contDiffAt.of_le (natCast_le_infty (2 ^ n))) hx,
        hexp_deriv, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr hx.2
    exact hsup_le.trans (le_mul_of_one_le_right (Real.exp_pos 1).le
      (one_le_extGevreyWeight hτ₀.le σ (2 ^ n)))
  refine ⟨hd, hcd, hall_bound, ?_⟩
  exact extGevrey_beurling_interpolation hσ zero_lt_one hcd hd
    fun τ₀ hτ₀ ↦ ⟨Real.exp 1, Real.exp_pos 1, hall_bound τ₀ hτ₀⟩

/-- Direct membership corollary of Theorem 3.4 in `MemExtGevreyRoumieu σ a b`. -/
theorem memExtGevreyRoumieu_of_lacunary {σ L a b : ℝ} (hσ : 1 < σ) (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hex : ∃ τ₀ > 0, ∃ C₀ > 0, ∀ n : ℕ,
      iteratedDerivSupNorm a b f (d n) ≤ C₀ * extGevreyWeight τ₀ σ (d n)) :
    MemExtGevreyRoumieu σ a b f :=
  ⟨hf, extGevrey_roumieu_interpolation hσ hab hf hd hex⟩

/-- Direct membership corollary of Theorem 3.5 in `MemExtGevreyBeurling σ a b`. -/
theorem memExtGevreyBeurling_of_lacunary {σ L a b : ℝ} (hσ : 1 < σ) (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L)
    (hall : ∀ τ₀ > 0, ∃ C₀ > 0, ∀ n : ℕ,
      iteratedDerivSupNorm a b f (d n) ≤ C₀ * extGevreyWeight τ₀ σ (d n)) :
    MemExtGevreyBeurling σ a b f :=
  ⟨hf, extGevrey_beurling_interpolation hσ hab hf hd hall⟩

end Papers.arxiv_2609_06258.ExtGevrey
