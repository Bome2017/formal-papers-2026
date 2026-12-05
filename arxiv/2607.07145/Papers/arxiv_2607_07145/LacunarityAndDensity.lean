module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric H. Liu, Ernest X. W. Xia, "A proof of
   Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series",
   arXiv:2607.07145v2, https://arxiv.org/abs/2607.07145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2607_07145.PartitionsAndCompanions

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2607_07145.ParityAndCongruences
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Lacunary Bilateral Series, Quadratic Theta Products, and Natural Density Modulo 8

Formalization of lacunary bilateral integral power series, Landau's lacunarity theorem for products
of bilateral quadratic theta series, the resulting asymptotic natural density bounds for the
auxiliary counting functions `uCount`, `chi`, and `mu`, and the natural-density-one theorem for
$s_1(m) \equiv 0 \pmod 8$ from Sections 1 and 3 of Liu and Xia, *A proof of Andrews-El Bachraoui's
conjecture on the parity of coefficients of a $q$-series* (`arXiv:2607.07145v2`, under standard
Lean axioms).

## Main declarations

* Lacunary bilateral integral series (`IsLacunarySeries`, `isLacunarySeries_iff`,
  `isLacunarySeries_iff_tendsto_nat_of_bddBelow`, `isLacunarySeries_zero`,
  `not_isLacunarySeries_nonneg_indicator`, `not_isLacunarySeries_const_one`).
* Positive-leading integer-valued quadratic polynomials and Landau's lacunarity theorem
  (`IsPosQuadIntPoly`, `isPosQuadIntPoly_of_int_coeffs`, `finite_pairs_eq_of_isPosQuadIntPoly`,
  `finite_represented_le_of_isPosQuadIntPoly`, `bilateralQuadProdCoeff`,
  `coeff_tsum_pow_mul_tsum_pow_eq_bilateralQuadProdCoeff`,
  `isLacunarySeries_bilateralQuadProdCoeff`).
* Asymptotic density zero for `uCount`, `chi`, and `mu`, and natural density modulo $8$ for $s_1$
  (`tendsto_card_uCount_ne_zero_div`, `hasAsymptoticDensity_uCount_ne_zero`,
  `tendsto_card_chi_ne_zero_div`, `hasAsymptoticDensity_chi_ne_zero`,
  `tendsto_card_mu_ne_zero_div`, `hasAsymptoticDensity_mu_ne_zero`,
  `tendsto_card_s1_not_modEq_eight_div`, `hasAsymptoticDensity_s1_not_modEq_eight`,
  `hasAsymptoticDensity_s1_modEq_eight`, `hasAsymptoticDensity_eight_dvd_s1`).

## Source correspondence

* Section 1: Theorem 1.5 (Eq. `(1.5)`): `tendsto_card_s1_not_modEq_eight_div`,
  `hasAsymptoticDensity_s1_not_modEq_eight`, `hasAsymptoticDensity_s1_modEq_eight`, and
  `hasAsymptoticDensity_eight_dvd_s1`.
* Section 3: lacunary bilateral integral power series definition (`IsLacunarySeries`,
  `isLacunarySeries_iff`, `isLacunarySeries_iff_tendsto_nat_of_bddBelow`), Landau's theorem on
  products of bilateral quadratic theta series (`IsPosQuadIntPoly`, `bilateralQuadProdCoeff`,
  `coeff_tsum_pow_mul_tsum_pow_eq_bilateralQuadProdCoeff`,
  `isLacunarySeries_bilateralQuadProdCoeff`), Eq. `(3.9)` (`tendsto_card_uCount_ne_zero_div`,
  `hasAsymptoticDensity_uCount_ne_zero`), and Eq. `(3.10)` (`tendsto_card_chi_ne_zero_div`,
  `hasAsymptoticDensity_chi_ne_zero`, `tendsto_card_mu_ne_zero_div`,
  `hasAsymptoticDensity_mu_ne_zero`).
-/

public section

namespace Papers.arxiv_2607_07145

open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology

/-! ### Section 1: Lacunary Bilateral Integral Series -/

/-- A bilateral integral series $\sum_{n \in \mathbb{Z}} c(n) q^n$ is lacunary if for every real
bound $X$, the set $\{n \in \mathbb{Z} \mid c(n) \ne 0 \text{ and } n \le X\}$ is finite and its
cardinality divided by $X$ tends to $0$ as $X \to +\infty$. -/
def IsLacunarySeries (c : ℤ → ℤ) : Prop :=
  (∀ X : ℝ, {n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.Finite) ∧
    Tendsto (fun X : ℝ ↦ ({n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) / X) atTop (𝓝 0)

/-- Defining formula for `IsLacunarySeries`. -/
theorem isLacunarySeries_def (c : ℤ → ℤ) :
    IsLacunarySeries c =
      ((∀ X : ℝ, {n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.Finite) ∧
        Tendsto (fun X : ℝ ↦ ({n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) / X) atTop (𝓝 0)) := by
  rfl

/-- Logical characterization of `IsLacunarySeries`. -/
@[simp, grind =]
theorem isLacunarySeries_iff (c : ℤ → ℤ) :
    IsLacunarySeries c ↔
      (∀ X : ℝ, {n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.Finite) ∧
        Tendsto (fun X : ℝ ↦ ({n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) / X) atTop (𝓝 0) := by
  rfl

/-- Initial support finiteness below any real threshold $X$ for a lacunary bilateral series. -/
theorem IsLacunarySeries.finite_le {c : ℤ → ℤ} (hc : IsLacunarySeries c) (X : ℝ) :
    {n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.Finite :=
  hc.1 X

/-- Vanishing asymptotic density ratio of nonzero exponents below $X$ for a lacunary series. -/
theorem IsLacunarySeries.tendsto_ncard_div {c : ℤ → ℤ} (hc : IsLacunarySeries c) :
    Tendsto (fun X : ℝ ↦ ({n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) / X) atTop (𝓝 0) :=
  hc.2

/-- Support inclusion preserves lacunarity of bilateral integral series. -/
theorem IsLacunarySeries.mono {c₁ c₂ : ℤ → ℤ} (h₂ : IsLacunarySeries c₂)
    (hsub : ∀ n : ℤ, c₁ n ≠ 0 → c₂ n ≠ 0) : IsLacunarySeries c₁ := by
  have hfin : ∀ X : ℝ, {n : ℤ | c₁ n ≠ 0 ∧ (n : ℝ) ≤ X}.Finite := fun X ↦
    (h₂.1 X).subset fun n hn ↦ ⟨hsub n hn.1, hn.2⟩
  refine ⟨hfin, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂.2 ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hX.le
    exact Set.ncard_le_ncard (fun n hn ↦ ⟨hsub n hn.1, hn.2⟩) (h₂.1 X)

/-- Pointwise sums of lacunary bilateral integral series are lacunary. -/
theorem IsLacunarySeries.add {c₁ c₂ : ℤ → ℤ} (h₁ : IsLacunarySeries c₁)
    (h₂ : IsLacunarySeries c₂) : IsLacunarySeries (c₁ + c₂) := by
  have hsub : ∀ X : ℝ, {n : ℤ | (c₁ + c₂) n ≠ 0 ∧ (n : ℝ) ≤ X} ⊆
      {n : ℤ | c₁ n ≠ 0 ∧ (n : ℝ) ≤ X} ∪ {n : ℤ | c₂ n ≠ 0 ∧ (n : ℝ) ≤ X} := by
    intro X n ⟨hne, hle⟩
    change c₁ n + c₂ n ≠ 0 at hne
    by_cases h1 : c₁ n = 0
    · exact Or.inr ⟨by omega, hle⟩
    · exact Or.inl ⟨h1, hle⟩
  have hfin : ∀ X : ℝ, {n : ℤ | (c₁ + c₂) n ≠ 0 ∧ (n : ℝ) ≤ X}.Finite := fun X ↦
    ((h₁.1 X).union (h₂.1 X)).subset (hsub X)
  have hsum : Tendsto (fun X : ℝ ↦
      ({n : ℤ | c₁ n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) / X +
        ({n : ℤ | c₂ n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) / X) atTop (𝓝 0) := by
    simpa using h₁.2.add h₂.2
  refine ⟨hfin, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hX.le
    exact_mod_cast (Set.ncard_le_ncard (hsub X) ((h₁.1 X).union (h₂.1 X))).trans
      (Set.ncard_union_le _ _)

private lemma finite_support_le_of_bddBelow {c : ℤ → ℤ}
    (hbdd : ∃ B : ℤ, ∀ n : ℤ, c n ≠ 0 → B ≤ n) (X : ℝ) :
    {n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.Finite := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨M, hM⟩ := exists_nat_ge X
  refine (Set.finite_Icc B (M : ℤ)).subset fun n ⟨hne, hle⟩ ↦ ⟨hB n hne, ?_⟩
  exact Int.cast_le.mp (hle.trans (by exact_mod_cast hM))

/-- Natural-number limit characterization of `IsLacunarySeries` when the support of $c$ is bounded
below. -/
theorem isLacunarySeries_iff_tendsto_nat_of_bddBelow {c : ℤ → ℤ}
    (hbdd : ∃ B : ℤ, ∀ n : ℤ, c n ≠ 0 → B ≤ n) :
    IsLacunarySeries c ↔
      Tendsto (fun N : ℕ ↦ ({n : ℤ | c n ≠ 0 ∧ n ≤ (N : ℤ)}.ncard : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
  have hset_nat : ∀ N : ℕ,
      {n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ (N : ℝ)} = {n : ℤ | c n ≠ 0 ∧ n ≤ (N : ℤ)} := by
    intro N; ext n
    exact and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl
  constructor
  · intro hc
    have h := hc.2.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, hset_nat] using h
  · intro hnat
    have hfin := finite_support_le_of_bddBelow hbdd
    refine ⟨hfin, ?_⟩
    let u : ℕ → ℝ := fun N ↦
      (({n : ℤ | c n ≠ 0 ∧ n ≤ ((N + 1 : ℕ) : ℤ)}.ncard : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (((N + 1 : ℕ) : ℝ) / (N : ℝ))
    have hu1 : Tendsto
        (fun N : ℕ ↦ ({n : ℤ | c n ≠ 0 ∧ n ≤ ((N + 1 : ℕ) : ℤ)}.ncard : ℝ) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := hnat.comp (tendsto_add_atTop_nat 1)
    have hu2 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      refine h1.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      push_cast; field_simp
    have hu : Tendsto (fun X : ℝ ↦ u ⌊X⌋₊) atTop (𝓝 0) := by
      have hmul : Tendsto u atTop (𝓝 (0 * 1)) := hu1.mul hu2
      rw [ zero_mul] at hmul
      have hfl : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
        tendsto_atTop_atTop.mpr fun m ↦ ⟨(m : ℝ), fun _ hX ↦ Nat.le_floor hX⟩
      exact hmul.comp hfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      exact div_nonneg (Nat.cast_nonneg _) hX.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      set N := ⌊X⌋₊
      have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hX)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      have hX_lt : X < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one X
      have hsub : {n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X} ⊆
          {n : ℤ | c n ≠ 0 ∧ n ≤ ((N + 1 : ℕ) : ℤ)} := by
        intro n ⟨hne, hle⟩
        exact ⟨hne, Int.cast_le.mp (hle.trans (by exact_mod_cast hX_lt.le))⟩
      have hfin_N1 : {n : ℤ | c n ≠ 0 ∧ n ≤ ((N + 1 : ℕ) : ℤ)}.Finite := by
        rw [← hset_nat (N + 1)]; exact hfin ((N + 1 : ℕ) : ℝ)
      have hncard : ({n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) ≤
          ({n : ℤ | c n ≠ 0 ∧ n ≤ ((N + 1 : ℕ) : ℤ)}.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin_N1)
      have hstep1 : ({n : ℤ | c n ≠ 0 ∧ (n : ℝ) ≤ X}.ncard : ℝ) / X ≤
          ({n : ℤ | c n ≠ 0 ∧ n ≤ ((N + 1 : ℕ) : ℤ)}.ncard : ℝ) / (N : ℝ) :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN_pos hN_le).trans
          (div_le_div_of_nonneg_right hncard hN_pos.le)
      have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq_u : ({n : ℤ | c n ≠ 0 ∧ n ≤ ((N + 1 : ℕ) : ℤ)}.ncard : ℝ) / (N : ℝ) = u N := by
        dsimp only [u]; field_simp
      exact hstep1.trans_eq heq_u

/-- The zero bilateral series is lacunary. -/
theorem isLacunarySeries_zero : IsLacunarySeries 0 := by
  rw [isLacunarySeries_iff]
  have hemp : ∀ X : ℝ, {n : ℤ | (0 : ℤ → ℤ) n ≠ 0 ∧ (n : ℝ) ≤ X} = ∅ := fun X ↦ by ext; simp
  refine ⟨fun X ↦ by rw [hemp]; exact Set.finite_empty, ?_⟩
  simp_rw [hemp]
  simp

/-- The unilateral indicator series $\sum_{n \ge 0} q^n$ is not lacunary. -/
theorem not_isLacunarySeries_nonneg_indicator :
    ¬ IsLacunarySeries (fun n : ℤ ↦ if 0 ≤ n then 1 else 0) := by
  intro h
  have hnat := (isLacunarySeries_iff_tendsto_nat_of_bddBelow
    ⟨0, fun n hn ↦ by by_contra hlt; exact hn (ite_eq_right hlt)⟩).mp h
  have hge1 : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤
        ({n : ℤ | (if 0 ≤ n then (1 : ℤ) else 0) ≠ 0 ∧ n ≤ (N : ℤ)}.ncard : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_le_div hN_pos]
    have hset : {n : ℤ | (if 0 ≤ n then (1 : ℤ) else 0) ≠ 0 ∧ n ≤ (N : ℤ)} =
        Set.Icc (0 : ℤ) (N : ℤ) := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      split_ifs with h0 <;> omega
    rw [hset]
    have himg : ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ) : Set ℤ) ⊆
        Set.Icc (0 : ℤ) (N : ℤ) := by
      intro z hz
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      exact ⟨by omega, by omega⟩
    have hcard : N + 1 ≤ (Set.Icc (0 : ℤ) (N : ℤ)).ncard := by
      have hc := Set.ncard_le_ncard himg (Set.finite_Icc 0 (N : ℤ))
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective,
        Finset.card_range] at hc
      exact hc
    exact_mod_cast (by omega : N ≤ (Set.Icc (0 : ℤ) (N : ℤ)).ncard)
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnat hge1
  linarith

/-- The bilateral constant-one series $\sum_{n \in \mathbb{Z}} q^n$ fails lacunarity due to
infinite negative-exponent support. -/
theorem not_isLacunarySeries_const_one : ¬ IsLacunarySeries (fun _ : ℤ ↦ 1) := by
  intro h
  have hfin := h.1 0
  have hinj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) :=
    fun _ _ (hab : -(_ : ℤ) = -(_ : ℤ)) ↦ by omega
  have hinf : (Set.range fun k : ℕ ↦ -(k : ℤ)).Infinite := Set.infinite_range_of_injective hinj
  refine hinf (hfin.subset ?_)
  rintro z ⟨k, rfl⟩
  exact ⟨one_ne_zero, by simp⟩

/-! ### Section 2: Quadratic Exponents and Bilateral Theta Products -/

/-- An integer-valued function $r : \mathbb{Z} \to \mathbb{Z}$ is a quadratic polynomial with
positive leading coefficient if $2 r(n) = a n^2 + b n + c$ for some integers $a, b, c$ with
$a > 0$. -/
def IsPosQuadIntPoly (r : ℤ → ℤ) : Prop :=
  ∃ a b c : ℤ, 0 < a ∧ ∀ n : ℤ, 2 * r n = a * n ^ 2 + b * n + c

/-- Defining formula for `IsPosQuadIntPoly`. -/
theorem isPosQuadIntPoly_def (r : ℤ → ℤ) :
    IsPosQuadIntPoly r = (∃ a b c : ℤ, 0 < a ∧ ∀ n : ℤ, 2 * r n = a * n ^ 2 + b * n + c) := by
  rfl

/-- Logical characterization of `IsPosQuadIntPoly`. -/
@[simp, grind =]
theorem isPosQuadIntPoly_iff (r : ℤ → ℤ) :
    IsPosQuadIntPoly r ↔ ∃ a b c : ℤ, 0 < a ∧ ∀ n : ℤ, 2 * r n = a * n ^ 2 + b * n + c := by
  rfl

/-- Every polynomial $r(n) = a n^2 + b n + c$ with integer coefficients and $a > 0$ satisfies
`IsPosQuadIntPoly`. -/
theorem isPosQuadIntPoly_of_int_coeffs {r : ℤ → ℤ} (a b c : ℤ) (ha : 0 < a)
    (hr : ∀ n : ℤ, r n = a * n ^ 2 + b * n + c) : IsPosQuadIntPoly r :=
  ⟨2 * a, 2 * b, 2 * c, by omega, fun n ↦ by rw [hr n]; ring⟩

private lemma exists_bddBelow_of_isPosQuadIntPoly {r : ℤ → ℤ} (hr : IsPosQuadIntPoly r) :
    ∃ B : ℤ, ∀ x : ℤ, B ≤ r x := by
  obtain ⟨a, b, c, ha, hpoly⟩ := hr
  refine ⟨-|4 * a * c - b ^ 2|, fun x ↦ ?_⟩
  have hid : 8 * a * r x = (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) := by
    have h := hpoly x; linear_combination 4 * a * h
  have hsq : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
  have habs : -|4 * a * c - b ^ 2| ≤ 4 * a * c - b ^ 2 := neg_abs_le _
  have h0 : 0 ≤ |4 * a * c - b ^ 2| := abs_nonneg _
  nlinarith

private lemma finite_le_int_of_isPosQuadIntPoly {r : ℤ → ℤ} (hr : IsPosQuadIntPoly r) (M : ℤ) :
    {x : ℤ | r x ≤ M}.Finite := by
  obtain ⟨a, b, c, ha, hpoly⟩ := hr
  set L : ℤ := |8 * a * M - (4 * a * c - b ^ 2)|
  set K : ℤ := L + |b|
  refine (Set.finite_Icc (-K) K).subset fun x hx ↦ ?_
  change r x ≤ M at hx
  have hid : (2 * a * x + b) ^ 2 = 8 * a * r x - (4 * a * c - b ^ 2) := by
    have h := hpoly x; linear_combination -4 * a * h
  have hsqL : (2 * a * x + b) ^ 2 ≤ L := by
    have hle : 8 * a * r x - (4 * a * c - b ^ 2) ≤ 8 * a * M - (4 * a * c - b ^ 2) := by nlinarith
    exact hid.le.trans (hle.trans (le_abs_self _))
  have hL0 : 0 ≤ L := abs_nonneg _
  have hu_le : -L ≤ 2 * a * x + b ∧ 2 * a * x + b ≤ L := by
    constructor <;> by_contra hlt <;> nlinarith [sq_nonneg (2 * a * x + b)]
  have hb1 : -|b| ≤ b := neg_abs_le b
  have hb2 : b ≤ |b| := le_abs_self b
  have hb0 : 0 ≤ |b| := abs_nonneg b
  refine ⟨?_, ?_⟩
  · by_contra hlt; nlinarith
  · by_contra hgt; nlinarith

/-- For quadratic polynomials $r, s$ with positive leading coefficients and any integer $n$, the
set of pairs $(x, y) \in \mathbb{Z}^2$ with $r(x) + s(y) = n$ is finite. -/
theorem finite_pairs_eq_of_isPosQuadIntPoly {r s : ℤ → ℤ} (hr : IsPosQuadIntPoly r)
    (hs : IsPosQuadIntPoly s) (n : ℤ) : {xy : ℤ × ℤ | r xy.1 + s xy.2 = n}.Finite := by
  obtain ⟨Br, hBr⟩ := exists_bddBelow_of_isPosQuadIntPoly hr
  obtain ⟨Bs, hBs⟩ := exists_bddBelow_of_isPosQuadIntPoly hs
  refine ((finite_le_int_of_isPosQuadIntPoly hr (n - Bs)).prod
    (finite_le_int_of_isPosQuadIntPoly hs (n - Br))).subset ?_
  rintro ⟨x, y⟩ (hxy : r x + s y = n)
  change r x ≤ n - Bs ∧ s y ≤ n - Br
  exact ⟨by have := hBs y; omega, by have := hBr x; omega⟩

/-- For quadratic polynomials $r, s$ with positive leading coefficients and any real threshold $X$,
the set of integers $n \le X$ represented as $r(x) + s(y)$ is finite. -/
theorem finite_represented_le_of_isPosQuadIntPoly {r s : ℤ → ℤ} (hr : IsPosQuadIntPoly r)
    (hs : IsPosQuadIntPoly s) (X : ℝ) :
    {n : ℤ | (∃ x y : ℤ, r x + s y = n) ∧ (n : ℝ) ≤ X}.Finite := by
  obtain ⟨Br, hBr⟩ := exists_bddBelow_of_isPosQuadIntPoly hr
  obtain ⟨Bs, hBs⟩ := exists_bddBelow_of_isPosQuadIntPoly hs
  obtain ⟨M, hM⟩ := exists_nat_ge X
  refine (Set.finite_Icc (Br + Bs) (M : ℤ)).subset ?_
  rintro n ⟨⟨x, y, rfl⟩, hle⟩
  refine ⟨by have := hBr x; have := hBs y; omega, ?_⟩
  exact Int.cast_le.mp (hle.trans (by exact_mod_cast hM))

/-- Coefficient function of the formal product $(\sum_{x \in \mathbb{Z}} q^{r(x)})
(\sum_{y \in \mathbb{Z}} q^{s(y)})$, counting pairs $(x, y) \in \mathbb{Z}^2$ with
$r(x) + s(y) = n$. -/
noncomputable def bilateralQuadProdCoeff (r s : ℤ → ℤ) (n : ℤ) : ℤ :=
  ({xy : ℤ × ℤ | r xy.1 + s xy.2 = n}.ncard : ℤ)

/-- Defining formula for `bilateralQuadProdCoeff`. -/
theorem bilateralQuadProdCoeff_def (r s : ℤ → ℤ) (n : ℤ) :
    bilateralQuadProdCoeff r s n = ({xy : ℤ × ℤ | r xy.1 + s xy.2 = n}.ncard : ℤ) := by
  rfl

/-- Evaluation formula for `bilateralQuadProdCoeff`. -/
@[simp, grind =]
theorem bilateralQuadProdCoeff_apply (r s : ℤ → ℤ) (n : ℤ) :
    bilateralQuadProdCoeff r s n = ({xy : ℤ × ℤ | r xy.1 + s xy.2 = n}.ncard : ℤ) := by
  rfl

/-- Non-vanishing characterization of `bilateralQuadProdCoeff` for positive-leading quadratic
exponents. -/
theorem bilateralQuadProdCoeff_ne_zero_iff {r s : ℤ → ℤ} (hr : IsPosQuadIntPoly r)
    (hs : IsPosQuadIntPoly s) (n : ℤ) :
    bilateralQuadProdCoeff r s n ≠ 0 ↔ ∃ x y : ℤ, r x + s y = n := by
  rw [bilateralQuadProdCoeff_def, Int.natCast_ne_zero, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (finite_pairs_eq_of_isPosQuadIntPoly hr hs n)]
  exact ⟨fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, y, h⟩, fun ⟨x, y, h⟩ ↦ ⟨(x, y), h⟩⟩

private lemma summable_X_pow_toNat_of_isPosQuadIntPoly {r : ℤ → ℤ} (hr : IsPosQuadIntPoly r)
    (hr0 : ∀ x : ℤ, 0 ≤ r x) :
    Summable fun x : ℤ ↦ (X : ℤ⟦X⟧) ^ (r x).toNat := by
  refine (WithPiTopology.summable_iff_summable_coeff ℤ).mpr fun d ↦ summable_of_hasFiniteSupport ?_
  refine (finite_le_int_of_isPosQuadIntPoly hr (d : ℤ)).subset fun x hx ↦ ?_
  rw [Function.mem_support, PowerSeries.coeff_X_pow] at hx
  have hrx : (r x).toNat = d := by by_contra! hne; exact hx (ite_eq_right hne.symm)
  have h0 := hr0 x
  change r x ≤ (d : ℤ)
  omega

private lemma coeff_tsum_X_pow_toNat_of_isPosQuadIntPoly {r : ℤ → ℤ} (hr : IsPosQuadIntPoly r)
    (hr0 : ∀ x : ℤ, 0 ≤ r x) (d : ℕ) :
    PowerSeries.coeff d (∑' x : ℤ, (X : ℤ⟦X⟧) ^ (r x).toNat) =
      ({x : ℤ | r x = (d : ℤ)}.ncard : ℤ) := by
  have hsum := summable_X_pow_toNat_of_isPosQuadIntPoly hr hr0
  rw [← (hsum.hasSum.map _ (WithPiTopology.continuous_coeff ℤ d)).tsum_eq]
  have hfin : {x : ℤ | r x = (d : ℤ)}.Finite :=
    (finite_le_int_of_isPosQuadIntPoly hr (d : ℤ)).subset fun x (hx : r x = (d : ℤ)) ↦ hx.le
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · have hterm : ∀ x ∈ hfin.toFinset,
        (⇑(PowerSeries.coeff d) ∘ fun x : ℤ ↦ (X : ℤ⟦X⟧) ^ (r x).toNat) x = 1 := by
      intro x hx
      have hrx : r x = (d : ℤ) := hfin.mem_toFinset.mp hx
      simp [Function.comp_apply, hrx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_one,
      Set.ncard_eq_toFinset_card _ hfin]
  · intro x hx
    have hrx : r x ≠ (d : ℤ) := fun h ↦ hx (hfin.mem_toFinset.mpr h)
    have hne : d ≠ (r x).toNat := by have := hr0 x; omega
    simp [Function.comp_apply, PowerSeries.coeff_X_pow, hne]

/-- When two positive-leading quadratic polynomials $r, s$ are non-negative on $\mathbb{Z}$, the
$N$-th Taylor coefficient of the product $(\sum_{x \in \mathbb{Z}} X^{r(x)})
(\sum_{y \in \mathbb{Z}} X^{s(y)})$ in `ℤ⟦X⟧` equals `bilateralQuadProdCoeff r s N`. -/
theorem coeff_tsum_pow_mul_tsum_pow_eq_bilateralQuadProdCoeff {r s : ℤ → ℤ}
    (hr : IsPosQuadIntPoly r) (hs : IsPosQuadIntPoly s) (hr0 : ∀ x : ℤ, 0 ≤ r x)
    (hs0 : ∀ y : ℤ, 0 ≤ s y) (N : ℕ) :
    PowerSeries.coeff N
        ((∑' x : ℤ, (X : ℤ⟦X⟧) ^ (r x).toNat) * (∑' y : ℤ, (X : ℤ⟦X⟧) ^ (s y).toNat)) =
      bilateralQuadProdCoeff r s (N : ℤ) := by
  rw [PowerSeries.coeff_mul, bilateralQuadProdCoeff_def]
  have hterm : ∀ ab ∈ Finset.antidiagonal N,
      PowerSeries.coeff ab.1 (∑' x : ℤ, (X : ℤ⟦X⟧) ^ (r x).toNat) *
        PowerSeries.coeff ab.2 (∑' y : ℤ, (X : ℤ⟦X⟧) ^ (s y).toNat) =
      (({x : ℤ | r x = (ab.1 : ℤ)}.ncard * {y : ℤ | s y = (ab.2 : ℤ)}.ncard : ℕ) : ℤ) := by
    intro ab _
    rw [coeff_tsum_X_pow_toNat_of_isPosQuadIntPoly hr hr0 ab.1,
      coeff_tsum_X_pow_toNat_of_isPosQuadIntPoly hs hs0 ab.2, Nat.cast_mul]
  rw [Finset.sum_congr rfl hterm]
  norm_cast
  have hfr : ∀ a : ℕ, {x : ℤ | r x = (a : ℤ)}.Finite := fun a ↦
    (finite_le_int_of_isPosQuadIntPoly hr (a : ℤ)).subset fun _ (h : _ = _) ↦ h.le
  have hfs : ∀ b : ℕ, {y : ℤ | s y = (b : ℤ)}.Finite := fun b ↦
    (finite_le_int_of_isPosQuadIntPoly hs (b : ℤ)).subset fun _ (h : _ = _) ↦ h.le
  let P : ℕ × ℕ → Finset (ℤ × ℤ) := fun ab ↦ (hfr ab.1).toFinset ×ˢ (hfs ab.2).toFinset
  have hprod : (∑ ab ∈ Finset.antidiagonal N,
      {x : ℤ | r x = (ab.1 : ℤ)}.ncard * {y : ℤ | s y = (ab.2 : ℤ)}.ncard) =
      (Finset.biUnion (Finset.antidiagonal N) P).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Finset.card_product, Set.ncard_eq_toFinset_card _ (hfr ab.1),
        Set.ncard_eq_toFinset_card _ (hfs ab.2)]
    · intro ab _ cd _ hne
      dsimp only [Function.onFun, P]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at h1 h2
      apply hne; ext <;> [exact Nat.cast_injective (h1.1.symm.trans h2.1);
        exact Nat.cast_injective (h1.2.symm.trans h2.2)]
  rw [hprod, Set.ncard_eq_toFinset_card _ (finite_pairs_eq_of_isPosQuadIntPoly hr hs (N : ℤ))]
  congr 1; ext ⟨x, y⟩
  simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hx, hy⟩; omega
  · intro hxy
    have hx0 := hr0 x; have hy0 := hs0 y
    exact ⟨((r x).toNat, (s y).toNat), by omega, by omega, by omega⟩

/-! ### Section 3: Landau's Lacunarity Theorem for Quadratic Theta Products -/

private lemma neg_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  have h1 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have h2 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h3 : 1 ≤ (1 - t) * Real.exp (2 * t) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have h4 : Real.exp (-2 * t) ≤ 1 - t := by
    have he : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-2 * t)).le
    nlinarith
  have h5 := Real.log_le_log (Real.exp_pos (-2 * t)) h4
  rw [Real.log_exp] at h5
  linarith

private lemma neg_log_one_sub_add_log_one_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    -Real.log (1 - t) + Real.log (1 + t) ≤ 3 * t := by
  have h1 := neg_log_one_sub_le_two_mul ht0 ht2
  have h2 : Real.log (1 + t) ≤ t := by
    have he : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hl := Real.log_le_log (by linarith) he
    rwa [Real.log_exp] at hl
  linarith

private lemma re_neg_log_one_sub_int_mul_prime_cpow (k : ℤ)
    (hk : k = 0 ∨ k = 1 ∨ k = -1) (p : Nat.Primes) {x : ℝ} (hx : 1 < x) :
    (-Complex.log (1 - (k : ℂ) * (p : ℂ) ^ (-(x : ℂ)))).re =
      -Real.log (1 - (k : ℝ) * (p : ℝ) ^ (-x)) := by
  set t : ℝ := (p : ℝ) ^ (-x)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_two : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr p.prop.two_le
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hp_pos (-x)
  have ht_le : t ≤ 1 / 2 := by
    have h1 : t ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact h1.trans (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp_two)
  have hu_pos : 0 < 1 - (k : ℝ) * t := by
    rcases hk with rfl | rfl | rfl <;> norm_num <;> linarith
  have hcpow : (p : ℂ) ^ (-(x : ℂ)) = (t : ℂ) := by
    dsimp only [t]
    rw [Complex.ofReal_cpow hp_pos.le (-x), Complex.ofReal_natCast, Complex.ofReal_neg]
  have harg : (1 - (k : ℂ) * (p : ℂ) ^ (-(x : ℂ))) = ((1 - (k : ℝ) * t : ℝ) : ℂ) := by
    rw [hcpow]; push_cast; ring
  rw [harg, Complex.neg_re, Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]

private lemma log_zeta_sub_log_kronecker_LFunction_le {d : ℕ} (hd : 0 < d)
    (hD4 : (-4 * (d : ℤ)) ≡ 0 [ZMOD 4] ∨ (-4 * (d : ℤ)) ≡ 1 [ZMOD 4])
    (hD0 : (-4 * (d : ℤ)) ≠ 0) [NeZero (-4 * (d : ℤ)).natAbs]
    (hf_primes : Summable (fun p : Nat.Primes ↦
      if (p : ℕ).Prime ∧ ¬ (p : ℕ) ∣ 4 * d ∧ TauCeti.kroneckerSym (-4 * (d : ℤ)) p = -1 then
        (1 : ℝ) / (p : ℝ)
      else 0))
    (hdiv_sum : Summable (fun p : Nat.Primes ↦ if (p : ℕ) ∣ 4 * d then (1 : ℝ) else 0))
    {x : ℝ} (hx : 1 < x) :
    Real.log ‖riemannZeta (x : ℂ)‖ -
      Real.log ‖DirichletCharacter.LFunction (TauCeti.kroneckerChar ℂ (-4 * (d : ℤ)) hD4 hD0)
        (x : ℂ)‖ ≤
      (∑' p : Nat.Primes, if (p : ℕ) ∣ 4 * d then (1 : ℝ) else 0) +
        3 * ∑' p : Nat.Primes,
          if (p : ℕ).Prime ∧ ¬ (p : ℕ) ∣ 4 * d ∧ TauCeti.kroneckerSym (-4 * (d : ℤ)) p = -1 then
            (1 : ℝ) / (p : ℝ)
          else 0 := by
  set D : ℤ := -4 * (d : ℤ)
  have habs : D.natAbs = 4 * d := by dsimp [D]; omega
  set χ := TauCeti.kroneckerChar ℂ D hD4 hD0
  let f : ℕ → ℝ := fun p ↦
    if p.Prime ∧ ¬ p ∣ 4 * d ∧ TauCeti.kroneckerSym D p = -1 then (1 : ℝ) / (p : ℝ) else 0
  have hs : 1 < (x : ℂ).re := by simpa using hx
  have hsum_χ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ hs
  have hsum_ζ : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-(x : ℂ)))) :=
    (DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow
      (1 : DirichletCharacter ℂ 1) hs).congr fun _ ↦ by
        rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  have hlog_ζ : Real.log ‖riemannZeta (x : ℂ)‖ =
      ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-x)) := by
    have hexp := congrArg (fun z : ℂ ↦ Real.log ‖z‖) (riemannZeta_eulerProduct_exp_log hs)
    rw [Complex.norm_exp, Real.log_exp, Complex.re_tsum hsum_ζ] at hexp
    exact hexp.symm.trans (tsum_congr fun p ↦ by
      simpa using re_neg_log_one_sub_int_mul_prime_cpow 1 (.inr (.inl rfl)) p hx)
  have hlog_χ : Real.log ‖DirichletCharacter.LFunction χ (x : ℂ)‖ =
      ∑' p : Nat.Primes, -Real.log (1 - (TauCeti.kroneckerSym D p : ℝ) * (p : ℝ) ^ (-x)) := by
    have hexp := congrArg (fun z : ℂ ↦ Real.log ‖z‖)
      ((DirichletCharacter.LSeries_eulerProduct_exp_log χ hs).trans
        (DirichletCharacter.LFunction_eq_LSeries χ hs).symm)
    rw [Complex.norm_exp, Real.log_exp, Complex.re_tsum hsum_χ] at hexp
    refine hexp.symm.trans (tsum_congr fun p ↦ ?_)
    rw [show χ p = (TauCeti.kroneckerSym D p : ℂ) from TauCeti.kroneckerChar_natCast hD4 hD0 p]
    exact re_neg_log_one_sub_int_mul_prime_cpow _ (TauCeti.kroneckerSym_trichotomy D p) p hx
  have hre_ζ : Summable (fun p : Nat.Primes ↦ -Real.log (1 - (p : ℝ) ^ (-x))) :=
    (Complex.reCLM.summable hsum_ζ).congr fun p ↦ by
      simpa using re_neg_log_one_sub_int_mul_prime_cpow 1 (.inr (.inl rfl)) p hx
  have hre_χ : Summable (fun p : Nat.Primes ↦
      -Real.log (1 - (TauCeti.kroneckerSym D p : ℝ) * (p : ℝ) ^ (-x))) :=
    (Complex.reCLM.summable hsum_χ).congr fun p ↦ by
      change (-Complex.log (1 - χ p * (p : ℂ) ^ (-(x : ℂ)))).re = _
      rw [show χ p = (TauCeti.kroneckerSym D p : ℂ) from TauCeti.kroneckerChar_natCast hD4 hD0 p]
      exact re_neg_log_one_sub_int_mul_prime_cpow _ (TauCeti.kroneckerSym_trichotomy D p) p hx
  rw [hlog_ζ, hlog_χ, ← hre_ζ.tsum_sub hre_χ, ← tsum_mul_left,
    ← hdiv_sum.tsum_add (hf_primes.mul_left 3)]
  refine (hre_ζ.sub hre_χ).tsum_le_tsum (fun p ↦ ?_) (hdiv_sum.add (hf_primes.mul_left 3))
  set t : ℝ := (p : ℝ) ^ (-x)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_two : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr p.prop.two_le
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hp_pos (-x)
  have ht_inv : t ≤ (1 : ℝ) / (p : ℝ) := by
    have h1 : t ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rwa [Real.rpow_neg_one, inv_eq_one_div] at h1
  have ht_half : t ≤ 1 / 2 := ht_inv.trans (one_div_le_one_div_of_le (by norm_num) hp_two)
  set fp : ℝ := f p
  have hf_nonneg : 0 ≤ fp := by dsimp only [fp, f]; split_ifs <;> positivity
  have hd_nonneg : 0 ≤ (if (p : ℕ) ∣ 4 * d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  change -Real.log (1 - t) - -Real.log (1 - (TauCeti.kroneckerSym D p : ℝ) * t) ≤
    (if (p : ℕ) ∣ 4 * d then (1 : ℝ) else 0) + 3 * fp
  rcases TauCeti.kroneckerSym_trichotomy D p with hk0 | hk1 | hkm1
  · have hdvd : (p : ℕ) ∣ 4 * d := by
      have hgcd := TauCeti.kroneckerSym_eq_zero_iff.mp hk0
      rwa [Int.gcd_eq_natAbs_gcd_natAbs, habs, Int.natAbs_natCast, Ne,
        ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, p.prop.coprime_iff_not_dvd, not_not] at hgcd
    rw [hk0, Int.cast_zero, zero_mul, sub_zero, Real.log_one, neg_zero, sub_zero, ite_eq_left hdvd]
    linarith [neg_log_one_sub_le_two_mul ht_pos.le ht_half]
  · rw [hk1, Int.cast_one, one_mul, sub_self]; linarith
  · have hndvd : ¬ (p : ℕ) ∣ 4 * d := fun hdvd ↦ by
      have hgcd : D.gcd p ≠ 1 := by
        rw [Int.gcd_eq_natAbs_gcd_natAbs, habs, Int.natAbs_natCast, Ne,
          ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, p.prop.coprime_iff_not_dvd]
        exact not_not.mpr hdvd
      have := TauCeti.kroneckerSym_eq_zero_iff.mpr hgcd; omega
    have hfp : fp = (1 : ℝ) / (p : ℝ) := ite_eq_left ⟨p.prop, hndvd, hkm1⟩
    rw [hkm1, Int.cast_neg, Int.cast_one, sub_neg_eq_add,
      show (1 : ℝ) - -1 * t = 1 + t by ring, hfp]
    linarith [neg_log_one_sub_add_log_one_add_le ht_pos.le ht_half]

private lemma not_summable_inv_inert_primes {d : ℕ} (hd : 0 < d) :
    ¬ Summable (fun p : ℕ ↦
      if p.Prime ∧ ¬ p ∣ 4 * d ∧ TauCeti.kroneckerSym (-4 * (d : ℤ)) p = -1 then
        (1 : ℝ) / (p : ℝ)
      else 0) := by
  intro hf
  set D : ℤ := -4 * (d : ℤ)
  have hD4 : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] :=
    .inl (Int.modEq_zero_iff_dvd.mpr ⟨-(d : ℤ), by dsimp [D]; ring⟩)
  have hD0 : D ≠ 0 := by dsimp [D]; omega
  have hDneg : D < 0 := by dsimp [D]; omega
  have : NeZero D.natAbs := ⟨by dsimp [D]; omega⟩
  set χ : DirichletCharacter ℂ D.natAbs := TauCeti.kroneckerChar ℂ D hD4 hD0
  have hχ_ne : χ ≠ 1 := fun h1 ↦
    TauCeti.conductor_kroneckerChar_ne_one_of_neg hD4 hD0 hDneg
      (h1 ▸ DirichletCharacter.conductor_one)
  let f : ℕ → ℝ := fun p ↦
    if p.Prime ∧ ¬ p ∣ 4 * d ∧ TauCeti.kroneckerSym D p = -1 then (1 : ℝ) / (p : ℝ) else 0
  have hf_primes : Summable (fun p : Nat.Primes ↦ f p) :=
    hf.comp_injective Subtype.coe_injective
  have hdiv_sum : Summable (fun p : Nat.Primes ↦ if (p : ℕ) ∣ 4 * d then (1 : ℝ) else 0) := by
    refine summable_of_hasFiniteSupport
      (((Set.finite_Iic (4 * d)).preimage Subtype.coe_injective.injOn).subset fun p hp ↦ ?_)
    change (if (p : ℕ) ∣ 4 * d then (1 : ℝ) else 0) ≠ 0 at hp
    exact Nat.le_of_dvd (by omega) (by by_contra hnd; exact hp (ite_eq_right hnd))
  set C₀ : ℝ := (∑' p : Nat.Primes, if (p : ℕ) ∣ 4 * d then (1 : ℝ) else 0) +
    3 * ∑' p : Nat.Primes, f p
  have hcont_L : Continuous (fun x : ℝ ↦ ‖DirichletCharacter.LFunction χ (x : ℂ)‖) :=
    ((DirichletCharacter.differentiable_LFunction hχ_ne).continuous.comp
      Complex.continuous_ofReal).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont_L.continuousOn
  set B₁ : ℝ := max B 1
  set M : ℝ := Real.exp (C₀ + Real.log B₁)
  have hζ_bound : ∀ x ∈ Set.Ioc (1 : ℝ) 2, ‖riemannZeta (x : ℂ)‖ ≤ M := fun x hx ↦ by
    have hs : 1 < (x : ℂ).re := by simpa using hx.1
    have hL_pos : 0 < ‖DirichletCharacter.LFunction χ (x : ℂ)‖ := by
      rw [← (DirichletCharacter.LSeries_eulerProduct_exp_log χ hs).trans
        (DirichletCharacter.LFunction_eq_LSeries χ hs).symm, Complex.norm_exp]
      exact Real.exp_pos _
    have hlogL : Real.log ‖DirichletCharacter.LFunction χ (x : ℂ)‖ ≤ Real.log B₁ :=
      Real.log_le_log hL_pos ((hB ⟨x, Set.mem_Icc_of_Ioc hx, rfl⟩).trans (le_max_left B 1))
    have hζ_ne : riemannZeta (x : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simpa using hx.1.le)
    have hdiff := log_zeta_sub_log_kronecker_LFunction_le hd hD4 hD0 hf_primes hdiv_sum hx.1
    rw [← Real.exp_log (norm_pos_iff.mpr hζ_ne)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hres_c : Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * riemannZeta (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    refine riemannZeta_residue_one.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using Complex.continuous_ofReal.tendsto (1 : ℝ) |> tendsto_nhdsWithin_of_tendsto_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      rw [Set.mem_compl_singleton_iff]; exact_mod_cast hx.ne'
  have hres : Tendsto (fun x : ℝ ↦ |x - 1| * ‖riemannZeta (x : ℂ)‖) (𝓝[>] 1) (𝓝 1) := by
    have hn := (continuous_norm.tendsto (1 : ℂ)).comp hres_c
    rw [norm_one] at hn
    exact hn.congr fun x ↦ by
      rw [Function.comp_apply, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
  have hzero : Tendsto (fun x : ℝ ↦ (x - 1) * M) (𝓝[>] 1) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ (x - 1) * M) :=
      (continuous_id.sub continuous_const).mul continuous_const
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 1)
  have hle_ev : (fun x : ℝ ↦ |x - 1| * ‖riemannZeta (x : ℂ)‖) ≤ᶠ[𝓝[>] 1]
      (fun x : ℝ ↦ (x - 1) * M) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
    rw [abs_of_pos (sub_pos.mpr hx.1)]
    exact mul_le_mul_of_nonneg_left (hζ_bound x hx) (sub_pos.mpr hx.1).le
  linarith [le_of_tendsto_of_tendsto hres hzero hle_ev]

private lemma sq_dvd_of_inert_prime_dvd_diag_quad {A B p M : ℕ}
    (hp : p.Prime) (hndvd : ¬ p ∣ 4 * (A * B))
    (hkron : TauCeti.kroneckerSym (-4 * ((A * B : ℕ) : ℤ)) p = -1)
    {X Y : ℤ} (hrep : (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (M : ℤ)) (hpM : p ∣ M) :
    p ^ 2 ∣ M := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hndvd ⟨2 * (A * B), by ring⟩
  set D : ℤ := -4 * ((A * B : ℕ) : ℤ)
  have hleg : legendreSym p D = -1 := by rwa [← TauCeti.kroneckerSym_eq_legendreSym D p hp2]
  have hnsq : ¬ IsSquare (D : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
  have hid : (2 * (A : ℤ) * X) ^ 2 - D * Y ^ 2 = 4 * (A : ℤ) * (M : ℤ) := by
    dsimp only [D]; push_cast; linear_combination 4 * (A : ℤ) * hrep
  have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpM
  have hzmod : ((2 * (A : ℤ) * X : ℤ) : ZMod p) ^ 2 = (D : ZMod p) * (Y : ZMod p) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hid
    push_cast at h ⊢; rw [hM0] at h; linear_combination h
  have hY0 : (Y : ZMod p) = 0 := by
    by_contra hYne
    refine hnsq ⟨((2 * (A : ℤ) * X : ℤ) : ZMod p) * (Y : ZMod p)⁻¹, ?_⟩
    have hinv : (Y : ZMod p) * (Y : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hYne
    calc (D : ZMod p) = (D : ZMod p) * ((Y : ZMod p) * (Y : ZMod p)⁻¹) ^ 2 := by rw [hinv]; ring
      _ = ((D : ZMod p) * (Y : ZMod p) ^ 2) * ((Y : ZMod p)⁻¹) ^ 2 := by ring
      _ = ((2 * (A : ℤ) * X : ℤ) : ZMod p) ^ 2 * ((Y : ZMod p)⁻¹) ^ 2 := by rw [hzmod]
      _ = _ := by ring
  have hpY : (p : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y p).mp hY0
  have hpA : ¬ p ∣ A := fun hd ↦ hndvd (dvd_trans hd ⟨4 * B, by ring⟩)
  have hAne : (A : ZMod p) ≠ 0 := fun h0 ↦ hpA ((ZMod.natCast_eq_zero_iff A p).mp h0)
  have hAX0 : (A : ZMod p) * (X : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hrep
    push_cast at h; rw [hY0, hM0] at h; simpa using h
  have hX0 : (X : ZMod p) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hAX0).resolve_left hAne)
  obtain ⟨x₁, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).mp hX0
  obtain ⟨y₁, rfl⟩ := hpY
  refine Int.natCast_dvd_natCast.mp ⟨(A : ℤ) * x₁ ^ 2 + (B : ℤ) * y₁ ^ 2, ?_⟩
  push_cast; linear_combination -hrep

private def goodLocal (p : ℕ) (x : ZMod (p ^ 2)) : Prop := x = 0 ∨ ¬ p ∣ x.val

private instance instDecidablePredGoodLocal (p : ℕ) : DecidablePred (goodLocal p) :=
  fun _ ↦ instDecidableOr

private def goodGlobal (F : Finset ℕ) (z : ZMod (∏ p ∈ F, p ^ 2)) : Prop :=
  ∀ p ∈ F, goodLocal p (z.val : ZMod (p ^ 2))

private instance instDecidablePredGoodGlobal (F : Finset ℕ) : DecidablePred (goodGlobal F) :=
  fun _ ↦ Finset.decidableDforallFinset

private lemma natCast_mod_eq_zmod {m M K : ℕ} (hdvd : K ∣ M) :
    ((m % M : ℕ) : ZMod K) = (m : ZMod K) := by
  obtain ⟨t, rfl⟩ := hdvd
  have hc := congrArg (Nat.cast : ℕ → ZMod K) (Nat.div_add_mod m (K * t)).symm
  push_cast at hc
  rw [CharP.cast_eq_zero (ZMod K) K] at hc
  simpa using hc.symm

private lemma card_goodLocal {p : ℕ} (hp : p.Prime) [NeZero (p ^ 2)] :
    (Finset.univ.filter (goodLocal p)).card = p ^ 2 - (p - 1) := by
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (goodLocal p)
  rw [Finset.card_univ, ZMod.card] at htot
  have hbad : (Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ ¬ goodLocal p x)).card = p - 1 := by
    rw [← Nat.card_Ico 1 p]
    refine Finset.card_nbij' (fun x : ZMod (p ^ 2) ↦ x.val / p)
      (fun k : ℕ ↦ ((p * k : ℕ) : ZMod (p ^ 2))) ?_ ?_ ?_ ?_
    · intro x hx; dsimp only
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hnx : x ≠ 0 ∧ p ∣ x.val := by dsimp only [goodLocal] at hx; push Not at hx; exact hx.2
      obtain ⟨k, hxk⟩ := hnx.2
      have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hnx.1 ((ZMod.val_eq_zero x).mp h0)
      have hlt : x.val < p * p := by simpa [sq] using ZMod.val_lt x
      have hk1 : 1 ≤ k := by
        by_contra hk0; have hk0' : k = 0 := by omega
        rw [hk0', mul_zero] at hxk; omega
      rw [Finset.mem_coe, Finset.mem_Ico, hxk, Nat.mul_div_right k hp.pos]
      exact ⟨hk1, by nlinarith⟩
    · intro k hk; dsimp only
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      have hpk_lt : p * k < p ^ 2 := by rw [sq]; nlinarith
      have hval : ((p * k : ℕ) : ZMod (p ^ 2)).val = p * k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hpk_lt]
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [goodLocal]; push Not
      refine ⟨fun h0 ↦ ?_, by rw [hval]; exact dvd_mul_right p k⟩
      rw [h0, ZMod.val_zero] at hval
      have : 0 < p * k := Nat.mul_pos hp.pos (by omega)
      omega
    · intro x hx; dsimp only
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hnx : x ≠ 0 ∧ p ∣ x.val := by dsimp only [goodLocal] at hx; push Not at hx; exact hx.2
      rw [Nat.mul_div_cancel' hnx.2, ZMod.natCast_zmod_val]
    · intro k hk; dsimp only
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      have hpk_lt : p * k < p ^ 2 := by rw [sq]; nlinarith
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hpk_lt, Nat.mul_div_right k hp.pos]
  omega

private lemma card_goodGlobal (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
    ∀ [NeZero (∏ p ∈ F, p ^ 2)],
      (Finset.univ.filter (goodGlobal F)).card = ∏ p ∈ F, (p ^ 2 - (p - 1)) := by
  induction F using Finset.cons_induction with
  | empty =>
    intro _
    have hg : ∀ z : ZMod (∏ p ∈ (∅ : Finset ℕ), p ^ 2), goodGlobal ∅ z := by
      intro _ _ hp; simp at hp
    rw [Finset.filter_true_of_mem fun z _ ↦ hg z, Finset.card_univ, ZMod.card,
      Finset.prod_empty, Finset.prod_empty]
  | cons p F' hpF' ih =>
    intro _
    have hp : p.Prime := hF p (Finset.mem_cons_self p F')
    have hF' : ∀ q ∈ F', q.Prime := fun q hq ↦ hF q (Finset.mem_cons_of_mem hq)
    set Q' : ℕ := ∏ q ∈ F', q ^ 2
    have hQ'_pos : 0 < Q' := Finset.prod_pos fun q hq ↦ pow_pos (hF' q hq).pos 2
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have : NeZero Q' := ⟨hQ'_pos.ne'⟩
    have hcop : (p ^ 2).Coprime Q' :=
      Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow 2 2
        (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hpF' (((Nat.prime_dvd_prime_iff_eq hp (hF' q hq)).mp hdvd) ▸ hq))
    let e : ZMod (∏ q ∈ Finset.cons p F' hpF', q ^ 2) ≃+* ZMod (p ^ 2) × ZMod Q' :=
      (ZMod.ringEquivCongr (Finset.prod_cons hpF')).trans (ZMod.chineseRemainder hcop)
    have he_apply : ∀ z : ZMod (∏ q ∈ Finset.cons p F' hpF', q ^ 2),
        e z = ((z.val : ZMod (p ^ 2)), (z.val : ZMod Q')) := fun z ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast e z.val
    have hiff : ∀ z : ZMod (∏ q ∈ Finset.cons p F' hpF', q ^ 2),
        goodGlobal (Finset.cons p F' hpF') z ↔ goodLocal p (e z).1 ∧ goodGlobal F' (e z).2 := by
      intro z; rw [he_apply z]; dsimp only [goodGlobal]; rw [Finset.forall_mem_cons]
      refine and_congr_right fun _ ↦ forall₂_congr fun q hq ↦ ?_
      rw [ZMod.val_natCast, natCast_mod_eq_zmod (Finset.dvd_prod_of_mem (fun r ↦ r ^ 2) hq)]
    have hbij : (Finset.univ.filter (goodGlobal (Finset.cons p F' hpF'))).card =
        ((Finset.univ.filter (goodLocal p)) ×ˢ (Finset.univ.filter (goodGlobal F'))).card := by
      refine Finset.card_nbij' (fun z ↦ e z) (fun xy ↦ e.symm xy) ?_ ?_
        (fun z _ ↦ e.symm_apply_apply z) (fun xy _ ↦ e.apply_symm_apply xy)
      · intro z hz; dsimp only
        have h12 := (hiff z).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
        simp [h12.1, h12.2]
      · intro xy hxy; dsimp only
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hxy
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff (e.symm xy)).mpr
            (by rw [e.apply_symm_apply]; exact ⟨hxy.1.2, hxy.2.2⟩)⟩)
    rw [hbij, Finset.card_product, card_goodLocal hp, ih hF', Finset.prod_cons hpF']

private lemma card_filter_range_mul_goodGlobal (F : Finset ℕ)
    [NeZero (∏ p ∈ F, p ^ 2)] (k : ℕ) :
    ((Finset.range (k * ∏ p ∈ F, p ^ 2)).filter
      (fun m : ℕ ↦ goodGlobal F (m : ZMod (∏ p ∈ F, p ^ 2)))).card =
      k * (Finset.univ.filter (goodGlobal F)).card := by
  set Q : ℕ := ∏ p ∈ F, p ^ 2
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * Q) =
        Finset.range (k * Q) ∪ Finset.Ico (k * Q) (k * Q + Q) := by
      rw [Nat.succ_mul]; ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k * Q)) (Finset.Ico (k * Q) (k * Q + Q)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, Nat.succ_mul, add_left_cancel_iff]
    refine Finset.card_nbij' (fun m : ℕ ↦ (m : ZMod Q)) (fun z : ZMod Q ↦ k * Q + z.val) ?_ ?_ ?_ ?_
    · intro m hm; dsimp only
      rw [Finset.mem_coe, Finset.mem_filter] at hm
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩)
    · intro z hz; dsimp only
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      have hcast : ((k * Q + z.val : ℕ) : ZMod Q) = z := by
        push_cast
        rw [CharP.cast_eq_zero (ZMod Q) Q, mul_zero, zero_add, ZMod.natCast_zmod_val]
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, Nat.add_lt_add_left (ZMod.val_lt z) _⟩, by rw [hcast]; exact hz.2⟩
    · intro m hm; dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm
      have hmod : m % Q = m - k * Q := by
        calc m % Q = (m - k * Q + k * Q) % Q := by congr 1; omega
          _ = (m - k * Q) % Q := Nat.add_mul_mod_self_right _ _ _
          _ = m - k * Q := Nat.mod_eq_of_lt (by omega)
      rw [ZMod.val_natCast, hmod]; omega
    · intro z _; dsimp only; push_cast
      rw [CharP.cast_eq_zero (ZMod Q) Q, mul_zero, zero_add, ZMod.natCast_zmod_val]

private lemma tendsto_diag_quad_ncard_div {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto
      (fun N : ℕ ↦
        ({m : ℕ | m ≤ N ∧ ∃ X Y : ℤ, (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (m : ℤ)}.ncard : ℝ) /
          (N : ℝ))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun p ↦
    if p.Prime ∧ ¬ p ∣ 4 * (A * B) ∧ TauCeti.kroneckerSym (-4 * ((A * B : ℕ) : ℤ)) p = -1 then
      (1 : ℝ) / (p : ℝ)
    else 0
  have hnot_sum : ¬ Summable g := not_summable_inv_inert_primes (Nat.mul_pos hA hB)
  have hg_nonneg : ∀ p : ℕ, 0 ≤ g p := fun p ↦ by dsimp only [g]; split_ifs <;> positivity
  have htend_sum : Tendsto (fun M : ℕ ↦ ∑ p ∈ Finset.range M, g p) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hg_nonneg).mp hnot_sum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp htend_sum (2 * |Real.log (ε / 2)| + 2)).exists
  let F : Finset ℕ := (Finset.range M).filter fun p : ℕ ↦
    p.Prime ∧ ¬ p ∣ 4 * (A * B) ∧ TauCeti.kroneckerSym (-4 * ((A * B : ℕ) : ℤ)) p = -1
  have hF_prime : ∀ p ∈ F, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hsum_F : 2 * |Real.log (ε / 2)| + 2 ≤ ∑ p ∈ F, (1 : ℝ) / (p : ℝ) := by
    have heq : (∑ p ∈ Finset.range M, g p) = ∑ p ∈ F, (1 : ℝ) / (p : ℝ) := by
      dsimp only [g, F]; rw [Finset.sum_filter]
    linarith
  set Q : ℕ := ∏ p ∈ F, p ^ 2
  set R : ℕ := ∏ p ∈ F, (p ^ 2 - (p - 1))
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp ↦ pow_pos (hF_prime p hp).pos 2
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have hRQ_lt : (R : ℝ) / (Q : ℝ) < ε / 2 := by
    have hRQ_eq : (R : ℝ) / (Q : ℝ) =
        ∏ p ∈ F, ((p ^ 2 - (p - 1) : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
      dsimp only [R, Q]; rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    rw [hRQ_eq]
    have hprod_le : (∏ p ∈ F, ((p ^ 2 - (p - 1) : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ≤
        ∏ p ∈ F, Real.exp (-(1 / (2 * (p : ℝ)))) := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
      have hpp := hF_prime p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hp2r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpp.two_le
      have hsub_le : p - 1 ≤ p ^ 2 := (Nat.sub_le p 1).trans (Nat.le_self_pow two_ne_zero p)
      have h1 : ((p ^ 2 - (p - 1) : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤ 1 - 1 / (2 * (p : ℝ)) := by
        rw [Nat.cast_sub hsub_le, Nat.cast_pow, Nat.cast_sub (by have := hpp.two_le; omega),
          Nat.cast_one, div_le_iff₀ (by positivity)]
        have hmul : (1 - 1 / (2 * (p : ℝ))) * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 - (p : ℝ) / 2 := by
          field_simp
        rw [hmul]; linarith
      exact h1.trans (by linarith [Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))])
    rw [← Real.exp_sum] at hprod_le
    have hsum_neg : (∑ p ∈ F, -(1 / (2 * (p : ℝ)))) =
        -(1 / 2) * ∑ p ∈ F, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    refine hprod_le.trans_lt ?_
    rw [hsum_neg, ← Real.exp_log (half_pos hε)]
    exact Real.exp_lt_exp.mpr (by linarith [neg_abs_le (Real.log (ε / 2))])
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (2 * (R : ℝ) / ε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_gt1 : (1 : ℝ) < (N : ℝ) :=
    (le_max_left 1 _).trans_lt (hN₀.trans_le (by exact_mod_cast hN))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hRN_lt : (R : ℝ) / (N : ℝ) < ε / 2 := by
    have hgt : 2 * (R : ℝ) / ε < (N : ℝ) :=
      (le_max_right 1 _).trans_lt (hN₀.trans_le (by exact_mod_cast hN))
    rw [div_lt_iff₀ hN_pos]
    have hm := (div_lt_iff₀ hε).mp hgt
    linarith
  have hcount_le :
      {m : ℕ | m ≤ N ∧ ∃ X Y : ℤ, (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (m : ℤ)}.ncard ≤
        (N / Q + 1) * R := by
    set S_good := (Finset.range ((N / Q + 1) * Q)).filter (fun m : ℕ ↦ goodGlobal F (m : ZMod Q))
    have hcard_S : S_good.card = (N / Q + 1) * R := by
      rw [card_filter_range_mul_goodGlobal F (N / Q + 1), card_goodGlobal F hF_prime]
    rw [← hcard_S, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun m hm ↦ ?_) S_good.finite_toSet
    rcases hm with ⟨hmN, X, Y, hrep⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hlt_Q : m < (N / Q + 1) * Q := by
      have hdm := Nat.div_add_mod N Q
      have hrem := Nat.mod_lt N hQ_pos
      nlinarith
    refine ⟨hlt_Q, fun p hp ↦ ?_⟩
    have hpP := (Finset.mem_filter.mp hp).2
    have hdvd : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun q ↦ q ^ 2) hp
    rw [ZMod.val_natCast, natCast_mod_eq_zmod hdvd]
    dsimp only [goodLocal]
    by_cases hp2m : p ^ 2 ∣ m
    · exact Or.inl ((ZMod.natCast_eq_zero_iff m (p ^ 2)).mpr hp2m)
    · refine Or.inr fun hpm_val ↦ hp2m ?_
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hpP.1.ne_zero⟩
      rw [ZMod.val_natCast] at hpm_val
      have hpm : p ∣ m := by
        have hdm := (Nat.div_add_mod m (p ^ 2)).symm
        rw [hdm]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) _) hpm_val
      exact sq_dvd_of_inert_prime_dvd_diag_quad hpP.1 hpP.2.1 hpP.2.2 hrep hpm
  have hdiv_le :
      ({m : ℕ | m ≤ N ∧ ∃ X Y : ℤ, (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (m : ℤ)}.ncard : ℝ) /
        (N : ℝ) ≤ (R : ℝ) / (Q : ℝ) + (R : ℝ) / (N : ℝ) := by
    have hc : ({m : ℕ | m ≤ N ∧ ∃ X Y : ℤ, (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (m : ℤ)}.ncard : ℝ) /
        (N : ℝ) ≤ (((N / Q : ℕ) : ℝ) * (R : ℝ) + (R : ℝ)) / (N : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      have hnat : (N / Q + 1) * R = (N / Q) * R + R := by ring
      exact_mod_cast (hcount_le.trans_eq hnat)
    refine hc.trans ?_
    rw [add_div]
    refine add_le_add ?_ le_rfl
    have hQ_pos' : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    rw [div_le_div_iff₀ hN_pos hQ_pos']
    have hdivQ : ((N / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N Q
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  have hnonneg : 0 ≤
      ({m : ℕ | m ≤ N ∧ ∃ X Y : ℤ, (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (m : ℤ)}.ncard : ℝ) /
        (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- For any two quadratic polynomials $r, s : \mathbb{Z} \to \mathbb{Z}$ with positive leading
coefficients, the bilateral product series with coefficients `bilateralQuadProdCoeff r s` is
lacunary. -/
theorem isLacunarySeries_bilateralQuadProdCoeff {r s : ℤ → ℤ} (hr : IsPosQuadIntPoly r)
    (hs : IsPosQuadIntPoly s) : IsLacunarySeries (bilateralQuadProdCoeff r s) := by
  obtain ⟨Br, hBr⟩ := exists_bddBelow_of_isPosQuadIntPoly hr
  obtain ⟨Bs, hBs⟩ := exists_bddBelow_of_isPosQuadIntPoly hs
  have hbdd : ∃ B : ℤ, ∀ n : ℤ, bilateralQuadProdCoeff r s n ≠ 0 → B ≤ n := by
    refine ⟨Br + Bs, fun n hn ↦ ?_⟩
    obtain ⟨x, y, rfl⟩ := (bilateralQuadProdCoeff_ne_zero_iff hr hs n).mp hn
    have := hBr x; have := hBs y; omega
  rw [isLacunarySeries_iff_tendsto_nat_of_bddBelow hbdd]
  obtain ⟨a₁, b₁, c₁, ha₁, hpoly₁⟩ := id hr
  obtain ⟨a₂, b₂, c₂, ha₂, hpoly₂⟩ := id hs
  set A : ℕ := a₂.toNat
  set B : ℕ := a₁.toNat
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hA_cast : (A : ℤ) = a₂ := Int.toNat_of_nonneg ha₂.le
  have hB_cast : (B : ℤ) = a₁ := Int.toNat_of_nonneg ha₁.le
  set C₀ : ℤ := a₂ * (b₁ ^ 2 - 4 * a₁ * c₁) + a₁ * (b₂ ^ 2 - 4 * a₂ * c₂)
  have hid : ∀ x y : ℤ,
      8 * a₁ * a₂ * (r x + s y) + C₀ =
        (A : ℤ) * (2 * a₁ * x + b₁) ^ 2 + (B : ℤ) * (2 * a₂ * y + b₂) ^ 2 := by
    intro x y
    have h1 := hpoly₁ x; have h2 := hpoly₂ y
    rw [hA_cast, hB_cast]
    dsimp only [C₀]
    linear_combination 4 * a₁ * a₂ * h1 + 4 * a₁ * a₂ * h2
  set K : ℕ := 8 * A * B
  set C₁ : ℕ := C₀.natAbs
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let diagCnt : ℕ → ℕ := fun M ↦
    {m : ℕ | m ≤ M ∧ ∃ X Y : ℤ, (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (m : ℤ)}.ncard
  have hdiag := tendsto_diag_quad_ncard_div hA_pos hB_pos
  have hcomp1 : Tendsto (fun N : ℕ ↦ (diagCnt (K * N + C₁) : ℝ) / ((K * N + C₁ : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine hdiag.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ ?_⟩)
    have : 1 ≤ K := hK_pos
    nlinarith
  have hcomp2 : Tendsto (fun N : ℕ ↦ ((K * N + C₁ : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (K : ℝ)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (K : ℝ) + (C₁ : ℝ) / (N : ℝ)) atTop (𝓝 ((K : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (C₁ : ℝ))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    push_cast; field_simp
  have hupper : Tendsto
      (fun N : ℕ ↦ ((diagCnt (K * N + C₁) : ℝ) / ((K * N + C₁ : ℕ) : ℝ)) *
        (((K * N + C₁ : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 0) := by
    have hm := hcomp1.mul hcomp2
    rwa [zero_mul] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hKN_pos : (0 : ℝ) < ((K * N + C₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hrw : ((diagCnt (K * N + C₁) : ℝ) / ((K * N + C₁ : ℕ) : ℝ)) *
        (((K * N + C₁ : ℕ) : ℝ) / (N : ℝ)) = (diagCnt (K * N + C₁) : ℝ) / (N : ℝ) := by
      field_simp
    rw [hrw]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hN_pos.le
    let φ : ℤ → ℕ := fun n ↦ (8 * a₁ * a₂ * n + C₀).toNat
    set S_N := {n : ℤ | bilateralQuadProdCoeff r s n ≠ 0 ∧ n ≤ (N : ℤ)}
    have hinj : Set.InjOn φ S_N := by
      intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨x₁, y₁, rfl⟩ := (bilateralQuadProdCoeff_ne_zero_iff hr hs n₁).mp hn₁.1
      obtain ⟨x₂, y₂, rfl⟩ := (bilateralQuadProdCoeff_ne_zero_iff hr hs n₂).mp hn₂.1
      have hnonneg₁ : 0 ≤ 8 * a₁ * a₂ * (r x₁ + s y₁) + C₀ := by
        rw [hid]; positivity
      have hnonneg₂ : 0 ≤ 8 * a₁ * a₂ * (r x₂ + s y₂) + C₀ := by
        rw [hid]; positivity
      have hce : ((φ (r x₁ + s y₁) : ℕ) : ℤ) = ((φ (r x₂ + s y₂) : ℕ) : ℤ) :=
        congrArg Nat.cast heq
      dsimp only [φ] at hce
      rw [Int.toNat_of_nonneg hnonneg₁, Int.toNat_of_nonneg hnonneg₂] at hce
      have h8pos : 0 < 8 * a₁ * a₂ := by positivity
      nlinarith
    have hfin_diag : {m : ℕ | m ≤ K * N + C₁ ∧
        ∃ X Y : ℤ, (A : ℤ) * X ^ 2 + (B : ℤ) * Y ^ 2 = (m : ℤ)}.Finite :=
      (Set.finite_Iic (K * N + C₁)).subset fun m hm ↦ hm.1
    refine Set.ncard_le_ncard_of_injOn φ (fun n hn ↦ ?_) hinj hfin_diag
    obtain ⟨x, y, hxy⟩ := (bilateralQuadProdCoeff_ne_zero_iff hr hs n).mp hn.1
    have hnonneg : 0 ≤ 8 * a₁ * a₂ * n + C₀ := by
      rw [← hxy, hid]; positivity
    have hle_K : φ n ≤ K * N + C₁ := by
      have hK_eq : (K : ℤ) = 8 * a₁ * a₂ := by
        dsimp only [K]; push_cast; rw [hA_cast, hB_cast]; ring
      have hC_le : C₀ ≤ (C₁ : ℤ) := by
        dsimp only [C₁]; rw [Int.natCast_natAbs]; exact le_abs_self C₀
      have hn_le : 8 * a₁ * a₂ * n + C₀ ≤ ((K * N + C₁ : ℕ) : ℤ) := by
        push_cast; rw [hK_eq]
        have : 0 < 8 * a₁ * a₂ := by positivity
        have := hn.2
        nlinarith
      dsimp only [φ]
      omega
    refine ⟨hle_K, 2 * a₁ * x + b₁, 2 * a₂ * y + b₂, ?_⟩
    dsimp only [φ]
    rw [Int.toNat_of_nonneg hnonneg, ← hxy, hid]

/-! ### Section 4: Asymptotic Density Zero of `uCount`, `chi`, and `mu`, and Mod-8 Reductions -/

private lemma hasAsymptoticDensity_zero_of_tendsto_card_Icc {B : Set ℕ} [DecidablePred (· ∈ B)]
    (h : Tendsto (fun n : ℕ ↦ (((Finset.Icc 0 n).filter (· ∈ B)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0)) :
    ProbabilityTheory.HasAsymptoticDensity B 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (ProbabilityTheory.natInitialDensity_nonneg B)) ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n)
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm.1.le⟩, hm.2⟩

/-- The proportion of integers $0 \le m \le n$ with `uCount m ≠ 0` tends to $0$ as $n \to \infty$.
-/
theorem tendsto_card_uCount_ne_zero_div :
    Tendsto
      (fun n : ℕ ↦ (((Finset.Icc 0 n).filter (fun m ↦ uCount m ≠ 0)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  let r₀ : ℤ → ℤ := fun k ↦ 3 * k ^ 2 + k
  let s₁ : ℤ → ℤ := fun m ↦ 6 * m ^ 2 + m
  let s₂ : ℤ → ℤ := fun m ↦ 6 * m ^ 2 + 5 * m + 1
  have hr₀ : IsPosQuadIntPoly r₀ := isPosQuadIntPoly_of_int_coeffs 3 1 0 (by omega) fun _ ↦ by ring
  have hs₁ : IsPosQuadIntPoly s₁ := isPosQuadIntPoly_of_int_coeffs 6 1 0 (by omega) fun _ ↦ by ring
  have hs₂ : IsPosQuadIntPoly s₂ := isPosQuadIntPoly_of_int_coeffs 6 5 1 (by omega) fun _ ↦ by ring
  let c : ℤ → ℤ := bilateralQuadProdCoeff r₀ s₁ + bilateralQuadProdCoeff r₀ s₂
  have hlac : IsLacunarySeries c :=
    (isLacunarySeries_bilateralQuadProdCoeff hr₀ hs₁).add
      (isLacunarySeries_bilateralQuadProdCoeff hr₀ hs₂)
  obtain ⟨Br, hBr⟩ := exists_bddBelow_of_isPosQuadIntPoly hr₀
  obtain ⟨Bs₁, hBs₁⟩ := exists_bddBelow_of_isPosQuadIntPoly hs₁
  obtain ⟨Bs₂, hBs₂⟩ := exists_bddBelow_of_isPosQuadIntPoly hs₂
  have hbdd : ∃ B : ℤ, ∀ z : ℤ, c z ≠ 0 → B ≤ z := by
    refine ⟨Br + min Bs₁ Bs₂, fun z hz ↦ ?_⟩
    change bilateralQuadProdCoeff r₀ s₁ z + bilateralQuadProdCoeff r₀ s₂ z ≠ 0 at hz
    by_cases h1 : bilateralQuadProdCoeff r₀ s₁ z ≠ 0
    · obtain ⟨x, y, rfl⟩ := (bilateralQuadProdCoeff_ne_zero_iff hr₀ hs₁ z).mp h1
      have := hBr x; have := hBs₁ y; have := min_le_left Bs₁ Bs₂; omega
    · push Not at h1
      have h2 : bilateralQuadProdCoeff r₀ s₂ z ≠ 0 := by omega
      obtain ⟨x, y, rfl⟩ := (bilateralQuadProdCoeff_ne_zero_iff hr₀ hs₂ z).mp h2
      have := hBr x; have := hBs₂ y; have := min_le_right Bs₁ Bs₂; omega
  have hnat := (isLacunarySeries_iff_tendsto_nat_of_bddBelow hbdd).mp hlac
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnat ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n _
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [← Set.ncard_coe_finset]
    have hfin : {z : ℤ | c z ≠ 0 ∧ z ≤ (n : ℤ)}.Finite := by
      have hset : {z : ℤ | c z ≠ 0 ∧ z ≤ (n : ℤ)} = {z : ℤ | c z ≠ 0 ∧ (z : ℝ) ≤ (n : ℝ)} := by
        ext z; exact and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl
      rw [hset]; exact hlac.1 (n : ℝ)
    refine Set.ncard_le_ncard_of_injOn (Nat.cast : ℕ → ℤ) (fun m hm ↦ ?_)
      Nat.cast_injective.injOn hfin
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨?_, by exact_mod_cast hm.1.2⟩
    have hc1_nonneg : 0 ≤ bilateralQuadProdCoeff r₀ s₁ (m : ℤ) := Nat.cast_nonneg _
    have hc2_nonneg : 0 ≤ bilateralQuadProdCoeff r₀ s₂ (m : ℤ) := Nat.cast_nonneg _
    rcases (uCount_ne_zero_iff m).mp hm.2 with ⟨k, j, hkj⟩ | ⟨k, j, hkj⟩
    · have h1 : bilateralQuadProdCoeff r₀ s₁ (m : ℤ) ≠ 0 :=
        (bilateralQuadProdCoeff_ne_zero_iff hr₀ hs₁ (m : ℤ)).mpr
          ⟨k, (j : ℤ), by dsimp only [r₀, s₁]; linear_combination hkj⟩
      change bilateralQuadProdCoeff r₀ s₁ (m : ℤ) + bilateralQuadProdCoeff r₀ s₂ (m : ℤ) ≠ 0
      omega
    · have h2 : bilateralQuadProdCoeff r₀ s₂ (m : ℤ) ≠ 0 :=
        (bilateralQuadProdCoeff_ne_zero_iff hr₀ hs₂ (m : ℤ)).mpr
          ⟨k, (j : ℤ), by dsimp only [r₀, s₂]; linear_combination hkj⟩
      change bilateralQuadProdCoeff r₀ s₁ (m : ℤ) + bilateralQuadProdCoeff r₀ s₂ (m : ℤ) ≠ 0
      omega

/-- The set $\{m \in \mathbb{N} \mid \mathrm{uCount}(m) \ne 0\}$ has asymptotic natural density
$0$. -/
theorem hasAsymptoticDensity_uCount_ne_zero :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | uCount m ≠ 0} 0 :=
  hasAsymptoticDensity_zero_of_tendsto_card_Icc tendsto_card_uCount_ne_zero_div

private lemma tendsto_nat_sqrt_add_one_div (c : ℕ) :
    Tendsto (fun n : ℕ ↦ ((Nat.sqrt (c * n) + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((c : ℝ) / ε))
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := (le_max_left 1 _).trans_lt hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hcK : (c : ℝ) / (2 * (K : ℝ)) < ε / 2 := by
    have hgt : (c : ℝ) / ε < (K : ℝ) := (le_max_right 1 _).trans_lt hK
    rw [div_lt_iff₀ (by positivity)]
    have hm := (div_lt_iff₀ hε).mp hgt
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (((K : ℝ) ^ 2 + 2 * (K : ℝ)) / ((K : ℝ) * ε)))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_gt1 : (1 : ℝ) < (n : ℝ) :=
    (le_max_left 1 _).trans_lt (hN₀.trans_le (by exact_mod_cast hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have htail : ((K : ℝ) ^ 2 + 2 * (K : ℝ)) / (2 * (K : ℝ) * (n : ℝ)) < ε / 2 := by
    have hgt : ((K : ℝ) ^ 2 + 2 * (K : ℝ)) / ((K : ℝ) * ε) < (n : ℝ) :=
      (le_max_right 1 _).trans_lt (hN₀.trans_le (by exact_mod_cast hn))
    rw [div_lt_iff₀ (by positivity)]
    have hm := (div_lt_iff₀ (by positivity)).mp hgt
    nlinarith
  set s := Nat.sqrt (c * n)
  have hs_sq : (s : ℝ) ^ 2 ≤ (c : ℝ) * (n : ℝ) := by
    have hle := Nat.sqrt_le (c * n)
    have hcast : ((s * s : ℕ) : ℝ) ≤ ((c * n : ℕ) : ℝ) := Nat.cast_le.mpr hle
    simpa [sq] using hcast
  have h2Ks : 2 * (K : ℝ) * ((s : ℝ) + 1) ≤
      (c : ℝ) * (n : ℝ) + ((K : ℝ) ^ 2 + 2 * (K : ℝ)) := by
    nlinarith [sq_nonneg ((K : ℝ) - (s : ℝ))]
  have hdiv : ((s + 1 : ℕ) : ℝ) / (n : ℝ) ≤
      (c : ℝ) / (2 * (K : ℝ)) + ((K : ℝ) ^ 2 + 2 * (K : ℝ)) / (2 * (K : ℝ) * (n : ℝ)) := by
    have hrhs :
        (c : ℝ) / (2 * (K : ℝ)) + ((K : ℝ) ^ 2 + 2 * (K : ℝ)) / (2 * (K : ℝ) * (n : ℝ)) =
          ((c : ℝ) * (n : ℝ) + ((K : ℝ) ^ 2 + 2 * (K : ℝ))) / (2 * (K : ℝ) * (n : ℝ)) := by
      field_simp
    rw [hrhs, div_le_div_iff₀ hn_pos (by positivity)]
    push_cast
    nlinarith
  have hnonneg : 0 ≤ ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- The proportion of integers $0 \le m \le n$ with `chi m ≠ 0` tends to $0$ as $n \to \infty$. -/
theorem tendsto_card_chi_ne_zero_div :
    Tendsto
      (fun n : ℕ ↦ (((Finset.Icc 0 n).filter (fun m : ℕ ↦ chi (m : ℤ) ≠ 0)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_sqrt_add_one_div 1) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n _
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    have hsub : (Finset.Icc 0 n).filter (fun m : ℕ ↦ chi (m : ℤ) ≠ 0) ⊆
        (Finset.range (Nat.sqrt (1 * n) + 1)).image (fun k : ℕ ↦ 2 * k ^ 2 + k - 1) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hex : ∃ k : ℕ, (m : ℤ) + 1 = 2 * (k : ℤ) ^ 2 + k := by
        by_contra hno
        exact hm.2 ((chi_eq_zero_iff (m : ℤ)).mpr hno)
      obtain ⟨k, hk⟩ := hex
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0'] at hk
        omega
      have hm_eq : 2 * k ^ 2 + k - 1 = m := by
        refine Nat.cast_injective (R := ℤ) ?_
        have hge1 : 1 ≤ 2 * k ^ 2 + k := by nlinarith
        rw [Nat.cast_sub hge1]
        push_cast
        linarith
      have hk_sq : k * k ≤ 1 * n := by
        have hle_m : k * k ≤ 2 * k ^ 2 + k - 1 := by nlinarith
        omega
      have hk_le : k ≤ Nat.sqrt (1 * n) := Nat.le_sqrt.mpr hk_sq
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hm_eq⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- The set $\{m \in \mathbb{N} \mid \chi(m) \ne 0\}$ has asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_chi_ne_zero :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | chi (m : ℤ) ≠ 0} 0 :=
  hasAsymptoticDensity_zero_of_tendsto_card_Icc tendsto_card_chi_ne_zero_div

/-- The proportion of integers $0 \le m \le n$ with `mu m ≠ 0` tends to $0$ as $n \to \infty$. -/
theorem tendsto_card_mu_ne_zero_div :
    Tendsto
      (fun n : ℕ ↦ (((Finset.Icc 0 n).filter (fun m ↦ mu m ≠ 0)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_sqrt_add_one_div 2) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n _
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    have hsub : (Finset.Icc 0 n).filter (fun m ↦ mu m ≠ 0) ⊆
        (Finset.range (Nat.sqrt (2 * n) + 1)).image (fun k : ℕ ↦ k * (k + 1) / 2) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hex : ∃ k : ℕ, m = k * (k + 1) / 2 := by
        by_contra! hno
        exact hm.2 (mu_eq_zero hno)
      obtain ⟨k, rfl⟩ := hex
      have h2tri : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have hk_sq : k * k ≤ 2 * (k * (k + 1) / 2) := by nlinarith
      have hk_le : k ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (hk_sq.trans (by omega))
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- The set $\{m \in \mathbb{N} \mid \mu(m) \ne 0\}$ has asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_mu_ne_zero :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | mu m ≠ 0} 0 :=
  hasAsymptoticDensity_zero_of_tendsto_card_Icc tendsto_card_mu_ne_zero_div

private lemma tendsto_card_chi_sub_one_ne_zero_div :
    Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 0 n).filter (fun m : ℕ ↦ chi ((m : ℤ) - 1) ≠ 0)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hup : Tendsto
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) +
        (((Finset.Icc 0 n).filter (fun k : ℕ ↦ chi (k : ℤ) ≠ 0)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add tendsto_card_chi_ne_zero_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n _
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : (Finset.Icc 0 n).filter (fun m : ℕ ↦ chi ((m : ℤ) - 1) ≠ 0) ⊆
        {0} ∪ ((Finset.Icc 0 n).filter (fun k : ℕ ↦ chi (k : ℤ) ≠ 0)).image (· + 1) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨m - 1, ?_, by omega⟩))
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
        have hcast : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
        rw [hcast]
        exact hm.2
    have hcard : ((Finset.Icc 0 n).filter (fun m : ℕ ↦ chi ((m : ℤ) - 1) ≠ 0)).card ≤
        1 + ((Finset.Icc 0 n).filter (fun k : ℕ ↦ chi (k : ℤ) ≠ 0)).card := by
      calc _ ≤ ({0} ∪ ((Finset.Icc 0 n).filter (fun k : ℕ ↦ chi (k : ℤ) ≠ 0)).image (· + 1)).card :=
            Finset.card_le_card hsub
        _ ≤ ({0} : Finset ℕ).card +
            (((Finset.Icc 0 n).filter (fun k : ℕ ↦ chi (k : ℤ) ≠ 0)).image (· + 1)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + ((Finset.Icc 0 n).filter (fun k : ℕ ↦ chi (k : ℤ) ≠ 0)).card :=
            Nat.add_le_add_left Finset.card_image_le 1
    exact_mod_cast hcard

/-- If an integer-valued sequence $f$ satisfies
$f(m) \equiv 4\,\mathrm{uCount}(m) + 4\,\chi(m - 1) + \mu(m) \pmod{8}$ for all $m \in \mathbb{N}$,
then the proportion of $0 \le m \le n$ with $f(m) \not\equiv 0 \pmod{8}$ tends to $0$ as
$n \to \infty$. -/
theorem tendsto_card_not_modEq_eight_div_of_modEq {f : ℕ → ℕ}
    (hf : ∀ m : ℕ, (f m : ℤ) ≡ 4 * (uCount m : ℤ) + 4 * chi ((m : ℤ) - 1) + mu m [ZMOD 8]) :
    Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 0 n).filter (fun m ↦ ¬ (f m : ℤ) ≡ 0 [ZMOD 8])).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hup : Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 0 n).filter (fun m ↦ uCount m ≠ 0)).card : ℝ) / (n : ℝ) +
          (((Finset.Icc 0 n).filter (fun m : ℕ ↦ chi ((m : ℤ) - 1) ≠ 0)).card : ℝ) / (n : ℝ) +
          (((Finset.Icc 0 n).filter (fun m ↦ mu m ≠ 0)).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_card_uCount_ne_zero_div.add tendsto_card_chi_sub_one_ne_zero_div).add
      tendsto_card_mu_ne_zero_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n _
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    set A₁ := (Finset.Icc 0 n).filter (fun m ↦ uCount m ≠ 0)
    set A₂ := (Finset.Icc 0 n).filter (fun m : ℕ ↦ chi ((m : ℤ) - 1) ≠ 0)
    set A₃ := (Finset.Icc 0 n).filter (fun m ↦ mu m ≠ 0)
    have hsub : (Finset.Icc 0 n).filter (fun m ↦ ¬ (f m : ℤ) ≡ 0 [ZMOD 8]) ⊆ A₁ ∪ A₂ ∪ A₃ := by
      intro m hm
      rw [Finset.mem_filter] at hm
      by_cases hu : uCount m ≠ 0
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hm.1, hu⟩))))
      · by_cases hc : chi ((m : ℤ) - 1) ≠ 0
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hm.1, hc⟩))))
        · by_cases hmu : mu m ≠ 0
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hm.1, hmu⟩))
          · push Not at hu hc hmu
            exfalso
            refine hm.2 ?_
            have h0 := hf m
            rw [hu, hc, hmu] at h0
            simpa using h0
    have hcard : ((Finset.Icc 0 n).filter (fun m ↦ ¬ (f m : ℤ) ≡ 0 [ZMOD 8])).card ≤
        A₁.card + A₂.card + A₃.card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hcard

/-- If an integer-valued sequence $f$ satisfies
$f(m) \equiv 4\,\mathrm{uCount}(m) + 4\,\chi(m - 1) + \mu(m) \pmod{8}$ for all $m \in \mathbb{N}$,
then $\{m \in \mathbb{N} \mid f(m) \equiv 0 \pmod{8}\}$ has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_modEq_eight_of_modEq {f : ℕ → ℕ}
    (hf : ∀ m : ℕ, (f m : ℤ) ≡ 4 * (uCount m : ℤ) + 4 * chi ((m : ℤ) - 1) + mu m [ZMOD 8]) :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | (f m : ℤ) ≡ 0 [ZMOD 8]} 1 := by
  have h0 : ProbabilityTheory.HasAsymptoticDensity {m : ℕ | ¬ (f m : ℤ) ≡ 0 [ZMOD 8]} 0 :=
    hasAsymptoticDensity_zero_of_tendsto_card_Icc (tendsto_card_not_modEq_eight_div_of_modEq hf)
  have hc := h0.compl
  have hset : ({m : ℕ | ¬ (f m : ℤ) ≡ 0 [ZMOD 8]} : Set ℕ)ᶜ = {m : ℕ | (f m : ℤ) ≡ 0 [ZMOD 8]} := by
    ext m; simp
  rwa [hset, sub_zero] at hc

/-- The proportion of integers $0 \le m \le n$ for which $s_1(m) \not\equiv 0 \pmod{8}$ tends to
$0$ as $n \to \infty$:
$\lim_{n \to \infty} \frac{\#\{m \mid s_1(m) \not\equiv 0 \pmod{8},\; 0 \le m \le n\}}{n} = 0$. -/
theorem tendsto_card_s1_not_modEq_eight_div :
    Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 0 n).filter (fun m ↦ ¬ (s1 m : ℤ) ≡ 0 [ZMOD 8])).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) :=
  tendsto_card_not_modEq_eight_div_of_modEq s1_modEq_eight

/-- The set of nonnegative integers $m$ satisfying $s_1(m) \not\equiv 0 \pmod{8}$ has asymptotic
natural density $0$. -/
theorem hasAsymptoticDensity_s1_not_modEq_eight :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | ¬ (s1 m : ℤ) ≡ 0 [ZMOD 8]} 0 :=
  hasAsymptoticDensity_zero_of_tendsto_card_Icc tendsto_card_s1_not_modEq_eight_div

/-- The set of nonnegative integers $m$ satisfying $s_1(m) \equiv 0 \pmod{8}$ has asymptotic
natural density $1$. -/
theorem hasAsymptoticDensity_s1_modEq_eight :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | (s1 m : ℤ) ≡ 0 [ZMOD 8]} 1 :=
  hasAsymptoticDensity_modEq_eight_of_modEq s1_modEq_eight

/-- Equivalently, $s_1(m) / 8$ is an integer ($8 \mid s_1(m)$) for a set of nonnegative integers
$m$ of asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_eight_dvd_s1 :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | 8 ∣ s1 m} 1 := by
  have hset : {m : ℕ | 8 ∣ s1 m} = {m : ℕ | (s1 m : ℤ) ≡ 0 [ZMOD 8]} := by
    ext m
    simp only [Set.mem_ofPred_eq, Int.modEq_zero_iff_dvd]
    exact_mod_cast Iff.rfl
  rw [hset]
  exact hasAsymptoticDensity_s1_modEq_eight

end Papers.arxiv_2607_07145
