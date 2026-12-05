module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2605_26051.Peeling
public import Papers.arxiv_2605_26051.GoodSets

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_26051.Estimates

/-!
# Good Tuple Instantiation and Layer Upper Bounds on $\mathcal{G}_j$ and $\mathcal{T}_k'$

Formalizes Section 5.1 instantiated on `peelW` and Section 5.2 (`\label{lem:bound_G_j}`, its
erratum counterexample for the literal equality in part (b), and `\label{cor:bound_T_k}`) of
`permutations_paper_57.tex` (`arXiv:2605.26051v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_26051.peelLayer`, `Papers.arxiv_2605_26051.peelLayer_def`,
  `Papers.arxiv_2605_26051.mem_peelLayer_iff`,
  `Papers.arxiv_2605_26051.peelLayer_subset_peelT`,
  `Papers.arxiv_2605_26051.peelLayer_eq_peelW`,
  `Papers.arxiv_2605_26051.card_mem_peelLayer`,
  `Papers.arxiv_2605_26051.isTIntersecting_peelLayer`,
  `Papers.arxiv_2605_26051.peelT_subset_biUnion_peelLayer`,
  `Papers.arxiv_2605_26051.card_linkAt_peelLayer_le`,
  `Papers.arxiv_2605_26051.card_starAt_peelLayer_le`: uniform slice `𝒢_j` of `peelT t m 𝒮 k`
  and its repaired base-`(k + 1)` link/star bounds.
- `Papers.arxiv_2605_26051.exists_good_tuple_peelW`: instantiation of `\label{lem:good_A}` on
  the layer `peelW t m 𝒮 k`.
- `Papers.arxiv_2605_26051.exists_bound_peelLayer`: quantitative upper bounds of
  `\label{lem:bound_G_j}` valid uniformly for all `0 ≤ k ≤ t ^ (2 / 7 - ε / 2)`.
- `Papers.arxiv_2605_26051.lem_bound_G_j_eq_counterexample`: explicit counterexample showing
  that the literal equality `|\mathcal{W}_k| = (1 + o(1)) \binom{t}{k}` in
  `\label{lem:bound_G_j}` (b) fails for every fixed `k ≥ 1`.
- `Papers.arxiv_2605_26051.card_starUnion_peelT_sdiff_le`: quantitative upper bound of
  `\label{cor:bound_T_k}` on `|\mathcal{F}[\mathcal{T}_k']|`.

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):
- Section 5.1 (`\label{lem:good_A}` on `peelW`): `exists_good_tuple_peelW`.
- Section 5.2 (`L2037–2100`): `peelLayer`, `card_linkAt_peelLayer_le`, `card_starAt_peelLayer_le`.
- `\label{lem:bound_G_j}` (`L2045–2194`): `exists_bound_peelLayer`,
  `lem_bound_G_j_eq_counterexample`.
- `\label{cor:bound_T_k}` (`L2210–2244`): `card_starUnion_peelT_sdiff_le`.

## Formalization Notes

- **`\label{lem:bound_G_j}` (b) (`arXiv:2605.26051v1`, line 2054)**: The source lemma states
  `|\mathcal{W}_k| = (1 + o(1)) \binom{t}{k}` as an equality. The upper bound proof only gives
  `|\mathcal{W}_k| \le (1 + o(1)) \binom{t}{k}`, and under all standing hypotheses of
  `\label{lem:bound_G_j}` and `\label{eq:cond_k}` (`|\mathcal{W}_k| > t^{-1/7} \binom{t}{k}`
  and existence of a good `r`-tuple), `|\mathcal{W}_k|` can be as small as
  `O(t^{-1/8} \binom{t}{k}) \le \frac{1}{2} \binom{t}{k}` (`lem_bound_G_j_eq_counterexample`).
  `exists_bound_peelLayer` formalizes the valid one-sided bound
  `|\mathcal{W}_k| \le (1 + t^{-1/7}) \binom{t}{k}` and drops the unnecessary
  `k > k_0(\varepsilon)` restriction so that `\label{cor:bound_T_k}` and downstream results apply
  uniformly for all `0 ≤ k ≤ t ^ (2 / 7 - ε / 2)`.
-/

public section

namespace Papers.arxiv_2605_26051

open Finset Filter

/-! ### 1. Uniform Slices `peelLayer` and Their Link/Star Bounds -/

section PeelLayer

/-- The `j`-th uniform slice `𝒢_j = {G ∈ 𝒯_k | #G = t + j}` of the peeled family `peelT t m 𝒮 k`.
-/
noncomputable def peelLayer {α : Type*} [DecidableEq α] (t m k j : ℕ)
    (𝒮 : Finset (Finset α)) : Finset (Finset α) :=
  (peelT t m 𝒮 k).filter fun G ↦ #G = t + j

/-- Definitional unfolding of `peelLayer`. -/
theorem peelLayer_def {α : Type*} [DecidableEq α] (t m k j : ℕ) (𝒮 : Finset (Finset α)) :
    peelLayer t m k j 𝒮 = (peelT t m 𝒮 k).filter fun G ↦ #G = t + j := by rfl

@[simp, grind =]
theorem mem_peelLayer_iff {α : Type*} [DecidableEq α] {t m k j : ℕ}
    {𝒮 : Finset (Finset α)} {G : Finset α} :
    G ∈ peelLayer t m k j 𝒮 ↔ G ∈ peelT t m 𝒮 k ∧ #G = t + j := by
  rw [peelLayer_def, mem_filter]

/-- Every member of `peelLayer t m k j 𝒮` belongs to `peelT t m 𝒮 k`. -/
theorem peelLayer_subset_peelT {α : Type*} [DecidableEq α] (t m k j : ℕ)
    (𝒮 : Finset (Finset α)) : peelLayer t m k j 𝒮 ⊆ peelT t m 𝒮 k := by
  rw [peelLayer_def]; exact filter_subset _ _

/-- The top layer `peelLayer t m k k 𝒮` coincides with `peelW t m 𝒮 k`. -/
theorem peelLayer_eq_peelW {α : Type*} [DecidableEq α] (t m k : ℕ)
    (𝒮 : Finset (Finset α)) : peelLayer t m k k 𝒮 = peelW t m 𝒮 k := by
  ext G; simp only [mem_peelLayer_iff, mem_peelW_iff]

/-- Every set in `peelLayer t m k j 𝒮` has cardinality `t + j`. -/
theorem card_mem_peelLayer {α : Type*} [DecidableEq α] {t m k j : ℕ}
    {𝒮 : Finset (Finset α)} {G : Finset α} (hG : G ∈ peelLayer t m k j 𝒮) :
    #G = t + j :=
  (mem_peelLayer_iff.mp hG).2

/-- Every slice `peelLayer t m k j 𝒮` remains `t`-intersecting. -/
theorem isTIntersecting_peelLayer {α : Type*} [DecidableEq α] {t m k j : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) :
    ((peelLayer t m k j 𝒮 : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t :=
  (isTIntersecting_peelT h𝒮 k).mono_right
    (Finset.coe_subset.mpr (peelLayer_subset_peelT t m k j 𝒮))

/-- Every member of `peelT t m 𝒮 k` lies in `peelLayer t m k j 𝒮` for some `j ≤ k`. -/
theorem peelT_subset_biUnion_peelLayer {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) :
    peelT t m 𝒮 k ⊆ (Finset.range (k + 1)).biUnion fun j ↦ peelLayer t m k j 𝒮 := by
  intro G hG
  have h1 := le_card_of_mem_peelT h𝒮 hG
  have h2 := card_le_of_mem_peelT hm hk G hG
  exact mem_biUnion.mpr ⟨#G - t, mem_range.mpr (by omega),
    mem_peelLayer_iff.mpr ⟨hG, by omega⟩⟩

private lemma linkAt_mono_layer {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h : 𝒜 ⊆ ℬ) (X : Finset α) : 𝒜.linkAt X ⊆ ℬ.linkAt X :=
  fun _ hP ↦ let ⟨hdisj, hPX⟩ := mem_linkAt.mp hP; mem_linkAt.mpr ⟨hdisj, h hPX⟩

/-- Link upper bound on `peelLayer t m k j 𝒮` (repaired base `k + 1`):
`#((peelLayer t m k j 𝒮).linkAt X) ≤ (k + 1) ^ (t + j - #X)`. -/
theorem card_linkAt_peelLayer_le {α : Type*} [DecidableEq α] {t m k j : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) (X : Finset α) :
    #((peelLayer t m k j 𝒮).linkAt X) ≤ (k + 1) ^ (t + j - #X) := by
  by_contra hlt; push Not at hlt; rw [card_linkAt] at hlt
  have hXne : ((peelLayer t m k j 𝒮).starAt X).Nonempty :=
    card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  by_cases hXge : t + j ≤ #X
  · have hsub : (peelLayer t m k j 𝒮).starAt X ⊆ {X} := fun S hS ↦ by
      obtain ⟨hSL, hXS⟩ := mem_starAt.mp hS
      exact mem_singleton.mpr
        (eq_of_subset_of_card_le hXS ((card_mem_peelLayer hSL).le.trans hXge)).symm
    have h1 := (card_le_card hsub).trans_eq (card_singleton X)
    rw [show t + j - #X = 0 by omega, pow_zero] at hlt; omega
  · set d : ℕ := t + j - #X; set N : ℕ := #((peelLayer t m k j 𝒮).starAt X)
    have hN_gt : ((k + 1 : ℝ) ^ d) < (N : ℝ) := by exact_mod_cast hlt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hlt
    have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    let β : ℝ := (N : ℝ) ^ (1 / (d : ℝ))
    have hβ_pow : β ^ d = (N : ℝ) := by
      dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        one_div_mul_cancel hd_pos_real.ne', Real.rpow_one]
    have hkp1_lt_β : (k + 1 : ℝ) < β := by
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ β) hle d; linarith
    let r : ℝ := ((k + 1 : ℝ) + β) / 2
    have hr_gt : (k + 1 : ℝ) < r := by dsimp [r]; linarith
    have hr_lt : r < β := by dsimp [r]; linarith
    have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
    have hr_pow : r ^ d < (N : ℝ) :=
      (pow_lt_pow_left₀ hr_lt hr_pos.le (by omega : d ≠ 0)).trans_eq hβ_pow
    obtain ⟨Y, hXY, _, hYsp, hYheavy, hYne⟩ := exists_superset_linkAt_isRSpread hr_pos hXne
    obtain ⟨S, hSY⟩ := hYne; obtain ⟨hSL, hYS⟩ := mem_starAt.mp hSY
    have hY_le : #Y ≤ t + j := (card_le_card hYS).trans_eq (card_mem_peelLayer hSL)
    have hYX_le : #Y - #X ≤ d := by have := card_le_card hXY; omega
    have hYcard_gt : (1 : ℝ) < (#((peelLayer t m k j 𝒮).linkAt Y) : ℝ) := by
      rw [card_linkAt]
      have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1_le : (1 : ℝ) ≤ r ^ (d - (#Y - #X)) := one_le_pow₀ (le_trans hk1_ge hr_gt.le)
      have hpow_eq : r⁻¹ ^ (#Y - #X) * r ^ d = r ^ (d - (#Y - #X)) := by
        rw [inv_pow, show r ^ d = r ^ (#Y - #X) * r ^ (d - (#Y - #X)) by
          rw [← pow_add, Nat.add_sub_cancel' hYX_le]]
        have hpow_ne : r ^ (#Y - #X) ≠ 0 := (pow_pos hr_pos _).ne'; field_simp
      calc (1 : ℝ) ≤ r ^ (d - (#Y - #X)) := h1_le
        _ = r⁻¹ ^ (#Y - #X) * r ^ d := hpow_eq.symm
        _ < r⁻¹ ^ (#Y - #X) * (N : ℝ) :=
            mul_lt_mul_of_pos_left hr_pow (pow_pos (inv_pos.mpr hr_pos) _)
        _ ≤ (#((peelLayer t m k j 𝒮).starAt Y) : ℝ) := hYheavy
    linarith [not_isRSpread_linkAt_peelT h𝒮 hm hk
      (linkAt_mono_layer (peelLayer_subset_peelT t m k j 𝒮) Y)
      (by exact_mod_cast hYcard_gt) hYsp]

/-- Star upper bound on `peelLayer t m k j 𝒮` (repaired base `k + 1`):
`#((peelLayer t m k j 𝒮).starAt X) ≤ (k + 1) ^ (t + j - #X)`. -/
theorem card_starAt_peelLayer_le {α : Type*} [DecidableEq α] {t m k j : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) (X : Finset α) :
    #((peelLayer t m k j 𝒮).starAt X) ≤ (k + 1) ^ (t + j - #X) := by
  rw [← card_linkAt]; exact card_linkAt_peelLayer_le h𝒮 hm hk X

end PeelLayer

/-! ### 2. Instantiation of `\label{lem:good_A}` on `peelW` -/

section GoodTuplePeelW

/-- Instantiation of `\label{lem:good_A}` on `peelW t m 𝒮 k`: when `t ≥ T₀(ε, r)`,
`k ≤ m`, `k ≤ t ^ (2 / 7 - ε / 2)`, `𝒮` is `t`-intersecting with `#S ≤ t + m`, and
`#(peelW t m 𝒮 k) > t ^ (-1 / 7) * t.choose k`, there exists an `r`-tuple `A` in
`peelW t m 𝒮 k` whose common intersection has cardinality `t - (r - 2) * k`. -/
theorem exists_good_tuple_peelW {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {r : ℕ}
    (hr100 : 100 ≤ r)
    (hr_lt : ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * (2 / 7 - ε / 2) < 6 / 7 - ε) :
    ∃ T₀ : ℕ, ∀ {α : Type*} [DecidableEq α] {t m k : ℕ} {𝒮 : Finset (Finset α)},
      T₀ ≤ t → k ≤ m → (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) →
      (𝒮 : Set (Finset α)).IsTIntersecting t → (∀ S ∈ 𝒮, #S ≤ t + m) →
      (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) < (#(peelW t m 𝒮 k) : ℝ) →
      ∃ A : Fin r → Finset α, (∀ i, A i ∈ peelW t m 𝒮 k) ∧
        #(Finset.univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k := by
  obtain ⟨T₀, hT₀⟩ := exists_good_tuple hε0 hε1 hr100 hr_lt
  exact ⟨T₀, fun {α} _ {t m k 𝒮} ht hk_m hk_le h𝒮 hm hW_lb ↦
    hT₀ ht hk_le (isTIntersecting_peelW h𝒮 k) (fun _ hS ↦ card_mem_peelW hS)
      (fun X ↦ card_linkAt_peelW_le h𝒮 hm hk_m X) hW_lb⟩

end GoodTuplePeelW

/-! ### 3. Quantitative Layer Upper Bounds -/

section BoundGj

private lemma eventually_rpow_neg_le_lb {η c₀ : ℝ} (hη : 0 < η) (hc : 0 < c₀) :
    ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → (t : ℝ) ^ (-η) ≤ c₀ := by
  let M : ℕ := Nat.ceil c₀⁻¹ + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_inv : (M : ℝ)⁻¹ ≤ c₀ := by
    simpa using inv_anti₀ (by positivity)
      ((Nat.le_ceil c₀⁻¹).trans (by exact_mod_cast Nat.le_succ _))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN1 : 1 ≤ N := by
    by_contra hN0; have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN; linarith [show (0 : ℝ) < 1 / η by positivity]
  refine ⟨M ^ N, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := by
    exact_mod_cast (hM1.trans (Nat.le_self_pow (by omega : N ≠ 0) M)).trans ht
  have h_pow_le : (M : ℝ) ≤ (t : ℝ) ^ η :=
    calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (M : ℝ) ^ ((N : ℝ) * η) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (((div_lt_iff₀ hη).mp hN).le)
      _ = ((M : ℝ) ^ (N : ℝ)) ^ η := Real.rpow_mul (by positivity) _ _
      _ ≤ (t : ℝ) ^ η := Real.rpow_le_rpow (by positivity)
          (by rw [Real.rpow_natCast]; exact_mod_cast ht) hη.le
  exact (Real.rpow_neg ht_pos.le η).symm ▸ (inv_anti₀ (by positivity) h_pow_le).trans hM_inv

private lemma le_mul_iff_ceilDiv_le {a b d : ℕ} (hd : 1 ≤ d) :
    a ≤ d * b ↔ (a + (d - 1)) / d ≤ b := by
  refine ⟨fun h ↦ Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul ?_), fun h ↦ ?_⟩
  · calc a + (d - 1) ≤ d * b + (d - 1) := Nat.add_le_add_right h (d - 1)
      _ < d * b + d := by omega
      _ = d * (b + 1) := by ring
  · have hmod := Nat.div_add_mod (a + (d - 1)) d
    have hrem : (a + (d - 1)) % d < d := Nat.mod_lt _ hd
    have hle : d * ((a + (d - 1)) / d) ≤ d * b := Nat.mul_le_mul_left d h
    omega

private def layerCeil (r x : ℕ) : ℕ :=
  (x + (r - 2)) / (r - 1)

private noncomputable def layerTerm (t r k j x : ℕ) : ℝ :=
  ((t - (r - 2) * k).choose (t - x) : ℝ) *
    ((r * k).choose (x + layerCeil r x) : ℝ) *
    ((k + 1 : ℝ) ^ (j - layerCeil r x))

private lemma layerCeil_add_pred {r x : ℕ} (hr : 2 ≤ r) :
    x + layerCeil r x = (r * x + (r - 2)) / (r - 1) := by
  have hmul : r * x + (r - 2) = (x + (r - 2)) + (r - 1) * x := by
    calc r * x + (r - 2) = ((r - 1) + 1) * x + (r - 2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (x + (r - 2)) + (r - 1) * x := by ring
  rw [layerCeil, hmul, Nat.add_mul_div_left _ _ (by omega : 0 < r - 1), add_comm]

private lemma r_mul_le_iff_add_layerCeil {r x y : ℕ} (hr : 2 ≤ r) :
    r * x ≤ (r - 1) * y ↔ x + layerCeil r x ≤ y := by
  rw [layerCeil_add_pred hr, le_mul_iff_ceilDiv_le (by omega : 1 ≤ r - 1),
    show (r - 1) - 1 = r - 2 by omega]

private lemma layerCeil_le_iff {r x j : ℕ} (hr : 2 ≤ r) :
    layerCeil r x ≤ j ↔ x ≤ (r - 1) * j := by
  rw [layerCeil, show r - 2 = (r - 1) - 1 by omega]
  exact (le_mul_iff_ceilDiv_le (by omega : 1 ≤ r - 1)).symm

private lemma layerCeil_add_sub_one {r x : ℕ} (hr : 2 ≤ r) :
    layerCeil r (x + (r - 1)) = layerCeil r x + 1 := by
  rw [layerCeil, layerCeil, show x + (r - 1) + (r - 2) = x + (r - 2) + (r - 1) by ring]
  exact Nat.add_div_right (x + (r - 2)) (by omega : 0 < r - 1)

private lemma layerCeil_succ_of_not_dvd {r x : ℕ} (hr : 2 ≤ r) (hdvd : ¬ (r - 1) ∣ x) :
    layerCeil r (x + 1) = layerCeil r x := by
  set d := r - 1
  have hd_pos : 0 < d := by omega
  have hrem_pos : 0 < x % d := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hrem_lt : x % d < d := Nat.mod_lt x hd_pos
  have := (Nat.div_add_mod x d).symm
  have h1 : x + (r - 2) = (x % d - 1) + d * (x / d + 1) := by rw [Nat.mul_add_one]; omega
  have h2 : x + 1 + (r - 2) = x % d + d * (x / d + 1) := by rw [Nat.mul_add_one]; omega
  rw [layerCeil, layerCeil, show r - 1 = d by rfl, h1, h2, Nat.add_mul_div_left _ _ hd_pos,
    Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega : x % d - 1 < d),
    Nat.div_eq_of_lt hrem_lt]

private lemma layerCeil_mul_pred {r j : ℕ} (hr : 2 ≤ r) :
    layerCeil r ((r - 1) * j) = j := by
  rw [layerCeil, Nat.mul_add_div (by omega : 0 < r - 1),
    Nat.div_eq_of_lt (by omega : r - 2 < r - 1), add_zero]

private lemma sum_filter_tuple_inter {α : Type*} [DecidableEq α] {r : ℕ}
    {A : Fin r → Finset α} (hr : 2 ≤ r)
    (hV_deg : ∀ z ∈ univ.sup A \ univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A,
      (univ.filter fun i : Fin r ↦ z ∈ A i).card = r - 1)
    (G : Finset α) :
    let U := univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A
    let V := univ.sup A \ U
    ∑ i : Fin r, #(G ∩ A i) = r * #(G ∩ U) + (r - 1) * #(G ∩ V) := by
  intro U V
  have hne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hdouble : ∑ i : Fin r, #(G ∩ A i) =
      ∑ z ∈ G, (univ.filter fun i : Fin r ↦ z ∈ A i).card := by
    have hpt : ∀ i : Fin r, #(G ∩ A i) = ∑ z ∈ G, if z ∈ A i then 1 else 0 := fun i ↦ by
      rw [show G ∩ A i = G.filter (· ∈ A i) by ext z; simp, card_filter]
    rw [sum_congr rfl fun i _ ↦ hpt i, sum_comm]
    exact sum_congr rfl fun z _ ↦ (card_filter _ _).symm
  have hdrop : ∑ z ∈ G, (univ.filter fun i : Fin r ↦ z ∈ A i).card =
      ∑ z ∈ G ∩ univ.sup A, (univ.filter fun i : Fin r ↦ z ∈ A i).card := by
    have hsplit := sum_filter_add_sum_filter_not G (· ∈ univ.sup A)
      (fun z ↦ (univ.filter fun i : Fin r ↦ z ∈ A i).card)
    have hzero : ∑ z ∈ G.filter (· ∉ univ.sup A),
        (univ.filter fun i : Fin r ↦ z ∈ A i).card = 0 := sum_eq_zero fun z hz ↦ by
      have hnot : ∀ i : Fin r, z ∉ A i := by simpa [mem_sup] using (mem_filter.mp hz).2
      simp [filter_eq_empty_iff.mpr fun i _ ↦ hnot i]
    rw [show G.filter (· ∈ univ.sup A) = G ∩ univ.sup A by ext z; simp, hzero, add_zero] at hsplit
    exact hsplit.symm
  have hU_sub : U ⊆ univ.sup A :=
    (inf'_le A (mem_univ ⟨0, by omega⟩)).trans (le_sup (f := A) (mem_univ _))
  have hpart : G ∩ univ.sup A = (G ∩ U) ∪ (G ∩ V) := by
    rw [show univ.sup A = U ∪ V from (union_sdiff_of_subset hU_sub).symm,
      inter_union_distrib_left]
  have hdisj : Disjoint (G ∩ U) (G ∩ V) :=
    disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
  have hU_sum : ∑ z ∈ G ∩ U, (univ.filter fun i : Fin r ↦ z ∈ A i).card = r * #(G ∩ U) := by
    have hpt : ∀ z ∈ G ∩ U, (univ.filter fun i : Fin r ↦ z ∈ A i).card = r := fun z hz ↦ by
      rw [show univ.filter (fun i : Fin r ↦ z ∈ A i) = univ by
        ext i; simpa using (mem_inf' hne).mp (mem_inter.mp hz).2 i (mem_univ i), card_fin]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  have hV_sum : ∑ z ∈ G ∩ V, (univ.filter fun i : Fin r ↦ z ∈ A i).card =
      (r - 1) * #(G ∩ V) := by
    rw [sum_congr rfl fun z hz ↦ hV_deg z (mem_inter.mp hz).2, sum_const, smul_eq_mul, mul_comm]
  rw [hdouble, hdrop, hpart, sum_union hdisj, hU_sum, hV_sum]

private lemma peelLayer_x_bounds {α : Type*} [DecidableEq α] {r t m k j : ℕ}
    {𝒮 : Finset (Finset α)} {A : Fin r → Finset α} (hr : 2 ≤ r) (hrk_le : (r - 1) * k ≤ t)
    (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) (hA_mem : ∀ i, A i ∈ peelW t m 𝒮 k)
    (hU_card : #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k)
    (hV_deg : ∀ z ∈ univ.sup A \ univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A,
      (univ.filter fun i : Fin r ↦ z ∈ A i).card = r - 1)
    (hV_card : #(univ.sup A \ univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = r * k)
    (hj : j ≤ k) {G : Finset α} (hG : G ∈ peelLayer t m k j 𝒮) :
    let U := univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A
    let V := univ.sup A \ U
    let x := t - #(G ∩ U)
    (r - 2) * k ≤ x ∧ x ≤ (r - 1) * j ∧ #(G ∩ U) = t - x ∧ x + layerCeil r x ≤ #(G ∩ V) ∧
      layerCeil r x ≤ j ∧
      (j = k → x = (r - 1) * k → G ∈ (univ.sup A).powersetCard (t + k)) := by
  intro U V x
  have hr2k_le : (r - 2) * k ≤ t :=
    (Nat.mul_le_mul_right k (by omega : r - 2 ≤ r - 1)).trans hrk_le
  have hGU_le : #(G ∩ U) ≤ t - (r - 2) * k :=
    (card_le_card inter_subset_right).trans_eq hU_card
  have hx_ge : (r - 2) * k ≤ x := by omega
  have hx_le_t : x ≤ t := Nat.sub_le t _
  have hGU_eq : #(G ∩ U) = t - x := by omega
  have hsum_ge : r * t ≤ ∑ i : Fin r, #(G ∩ A i) := by
    calc r * t = ∑ _i : Fin r, t := by rw [sum_const, card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin r, #(G ∩ A i) := sum_le_sum fun i _ ↦
          isTIntersecting_peelT h𝒮 k (peelLayer_subset_peelT t m k j 𝒮 hG)
            (peelW_subset_peelT t m 𝒮 k (hA_mem i))
  have hsum_eq := sum_filter_tuple_inter hr hV_deg G
  have hrx_le : r * x ≤ (r - 1) * #(G ∩ V) := by
    rw [hsum_eq, hGU_eq] at hsum_ge
    have hrt : r * t = r * (t - x) + r * x := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hx_le_t]
    rw [hrt] at hsum_ge
    exact Nat.le_of_add_le_add_left hsum_ge
  have hGV_ge : x + layerCeil r x ≤ #(G ∩ V) := (r_mul_le_iff_add_layerCeil hr).mp hrx_le
  have hdisj : Disjoint (G ∩ U) (G ∩ V) :=
    disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
  have hunion_le : #(G ∩ U) + #(G ∩ V) ≤ t + j := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq
      (card_mem_peelLayer hG)
  have hceil_le : layerCeil r x ≤ j := by omega
  have hx_le : x ≤ (r - 1) * j := (layerCeil_le_iff hr).mp hceil_le
  refine ⟨hx_ge, hx_le, hGU_eq, hGV_ge, hceil_le, fun hjk hx_eq ↦ ?_⟩
  subst j; rw [hx_eq] at hGV_ge hGU_eq
  have hceil_k : layerCeil r ((r - 1) * k) = k := layerCeil_mul_pred hr
  have hGV_le : #(G ∩ V) ≤ r * k := (card_le_card inter_subset_right).trans_eq hV_card
  have hmul : (r - 1) * k + k = r * k := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have hGV_eq : #(G ∩ V) = r * k := by rw [hceil_k] at hGV_ge; omega
  have hU_sub : U ⊆ univ.sup A :=
    (inf'_le A (mem_univ ⟨0, by omega⟩)).trans (le_sup (f := A) (mem_univ _))
  have hpart : G ∩ univ.sup A = (G ∩ U) ∪ (G ∩ V) := by
    rw [show univ.sup A = U ∪ V from (union_sdiff_of_subset hU_sub).symm,
      inter_union_distrib_left]
  have hGsup_eq : #(G ∩ univ.sup A) = #G := by
    rw [hpart, card_union_of_disjoint hdisj, hGU_eq, hGV_eq, card_mem_peelLayer hG]; omega
  have hG_sub : G ⊆ univ.sup A :=
    (eq_of_subset_of_card_le inter_subset_left hGsup_eq.ge).symm ▸ inter_subset_right
  exact mem_powersetCard.mpr ⟨hG_sub, card_mem_peelLayer hG⟩

private lemma card_subfamily_peelLayer_le_sum {α : Type*} [DecidableEq α] {r t m k j : ℕ}
    {𝒮 : Finset (Finset α)} {A : Fin r → Finset α} (hr : 2 ≤ r) (hrk_le : (r - 1) * k ≤ t)
    (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m)
    (hA_mem : ∀ i, A i ∈ peelW t m 𝒮 k)
    (hU_card : #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k)
    (hV_deg : ∀ z ∈ univ.sup A \ univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A,
      (univ.filter fun i : Fin r ↦ z ∈ A i).card = r - 1)
    (hV_card : #(univ.sup A \ univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = r * k)
    (hj : j ≤ k) {𝒢 : Finset (Finset α)} (h𝒢_sub : 𝒢 ⊆ peelLayer t m k j 𝒮)
    {I : Finset ℕ}
    (hI : ∀ G ∈ 𝒢, t - #(G ∩ univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) ∈ I) :
    (#𝒢 : ℝ) ≤ ∑ x ∈ I, layerTerm t r k j x := by
  let U := univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A
  let V := univ.sup A \ U
  let piece : ℕ → Finset (Finset α) := fun x ↦
    (U.powersetCard (t - x) ×ˢ V.powersetCard (x + layerCeil r x)).biUnion fun W ↦
      (peelLayer t m k j 𝒮).starAt (W.1 ∪ W.2)
  let I' : Finset ℕ := I.filter fun x ↦ x ≤ (r - 1) * j
  have hcover : 𝒢 ⊆ I'.biUnion piece := fun G hG ↦ by
    have hGL := h𝒢_sub hG
    obtain ⟨_, hx_le, hGU_eq, hGV_ge, _, _⟩ :=
      peelLayer_x_bounds hr hrk_le h𝒮 hA_mem hU_card hV_deg hV_card hj hGL
    obtain ⟨W₂, hW₂_sub, hW₂_card⟩ := exists_subset_card_eq hGV_ge
    refine mem_biUnion.mpr ⟨t - #(G ∩ U), mem_filter.mpr ⟨hI G hG, hx_le⟩,
      mem_biUnion.mpr ⟨(G ∩ U, W₂), ?_, ?_⟩⟩
    · exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hGU_eq⟩,
        mem_powersetCard.mpr ⟨hW₂_sub.trans inter_subset_right, hW₂_card⟩⟩
    · exact mem_starAt.mpr ⟨hGL, union_subset inter_subset_left (hW₂_sub.trans inter_subset_left)⟩
  have hpiece_le : ∀ x : ℕ, x ≤ (r - 1) * j → (#(piece x) : ℝ) ≤ layerTerm t r k j x :=
    fun x hx_le ↦ by
      have hceil_le : layerCeil r x ≤ j := (layerCeil_le_iff hr).mpr hx_le
      have hx_le_t : x ≤ t := hx_le.trans ((Nat.mul_le_mul_left (r - 1) hj).trans hrk_le)
      have hterm_le : ∀ W ∈ U.powersetCard (t - x) ×ˢ V.powersetCard (x + layerCeil r x),
          #((peelLayer t m k j 𝒮).starAt (W.1 ∪ W.2)) ≤ (k + 1) ^ (j - layerCeil r x) := by
        intro W hW
        obtain ⟨hW₁, hW₂⟩ := mem_product.mp hW
        obtain ⟨hW₁U, hW₁c⟩ := mem_powersetCard.mp hW₁
        obtain ⟨hW₂V, hW₂c⟩ := mem_powersetCard.mp hW₂
        have hdisj : Disjoint W.1 W.2 := disjoint_sdiff_self_right.mono hW₁U hW₂V
        have hW_card : #(W.1 ∪ W.2) = t + layerCeil r x := by
          rw [card_union_of_disjoint hdisj, hW₁c, hW₂c]; omega
        calc #((peelLayer t m k j 𝒮).starAt (W.1 ∪ W.2))
            ≤ (k + 1) ^ (t + j - #(W.1 ∪ W.2)) := card_starAt_peelLayer_le h𝒮 hm hk (W.1 ∪ W.2)
          _ = (k + 1) ^ (j - layerCeil r x) := by rw [hW_card]; congr 1; omega
      have hnat : #(piece x) ≤ (t - (r - 2) * k).choose (t - x) *
          (r * k).choose (x + layerCeil r x) * (k + 1) ^ (j - layerCeil r x) := by
        calc #(piece x)
            ≤ ∑ W ∈ U.powersetCard (t - x) ×ˢ V.powersetCard (x + layerCeil r x),
                #((peelLayer t m k j 𝒮).starAt (W.1 ∪ W.2)) := card_biUnion_le
          _ ≤ #(U.powersetCard (t - x) ×ˢ V.powersetCard (x + layerCeil r x)) *
                (k + 1) ^ (j - layerCeil r x) :=
              (sum_le_sum hterm_le).trans_eq (by rw [sum_const, smul_eq_mul])
          _ = _ := by rw [card_product, card_powersetCard, card_powersetCard, hU_card, hV_card]
      rw [layerTerm]; exact_mod_cast hnat
  calc (#𝒢 : ℝ) ≤ ∑ x ∈ I', (#(piece x) : ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ x ∈ I', layerTerm t r k j x := sum_le_sum fun x hx ↦ hpiece_le x (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ I, layerTerm t r k j x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ ↦ by dsimp [layerTerm]; positivity

private lemma choose_le_pow_mul_choose_add (u d N : ℕ) (hud : u + d ≤ N) :
    N.choose u ≤ N ^ d * N.choose (u + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hid := Nat.choose_succ_right_eq N (u + d)
    have hstep : N.choose (u + d) ≤ N * N.choose (u + d + 1) :=
      calc N.choose (u + d) ≤ (N - (u + d)) * N.choose (u + d) :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ = (u + d + 1) * N.choose (u + d + 1) := by rw [mul_comm, ← hid, mul_comm]
        _ ≤ N * N.choose (u + d + 1) := Nat.mul_le_mul_right _ (by omega)
    calc N.choose u ≤ N ^ d * N.choose (u + d) := ih (by omega)
      _ ≤ N ^ (d + 1) * N.choose (u + (d + 1)) := by
          rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ hstep

private lemma choose_le_div_pow_mul_choose_add {T C : ℕ} (hCT : C < T) (a d : ℕ)
    (had : a + d ≤ C) :
    (T.choose a : ℝ) ≤ ((C : ℝ) / ((T : ℝ) - C)) ^ d * (T.choose (a + d) : ℝ) := by
  have hden_pos : 0 < (T : ℝ) - C := sub_pos.mpr (Nat.cast_lt.mpr hCT)
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (T.choose (a + d) : ℝ) ≤
        ((C : ℝ) / ((T : ℝ) - C)) * (T.choose (a + d + 1) : ℝ) := by
      have hid : (T.choose (a + d + 1) : ℝ) * ((a + d : ℝ) + 1) =
          (T.choose (a + d) : ℝ) * ((T : ℝ) - (a + d : ℕ)) := by
        rw [← Nat.cast_sub (by omega : a + d ≤ T)]
        exact_mod_cast Nat.choose_succ_right_eq T (a + d)
      have hnum : (a + d : ℝ) + 1 ≤ C := by exact_mod_cast (by omega : a + d + 1 ≤ C)
      have hden : (T : ℝ) - C ≤ (T : ℝ) - (a + d : ℕ) := by
        have : ((a + d : ℕ) : ℝ) ≤ C := Nat.cast_le.mpr (by omega); linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      calc (T.choose (a + d) : ℝ) * ((T : ℝ) - C)
          ≤ (T.choose (a + d) : ℝ) * ((T : ℝ) - (a + d : ℕ)) :=
            mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)
        _ = (T.choose (a + d + 1) : ℝ) * ((a + d : ℝ) + 1) := hid.symm
        _ ≤ C * (T.choose (a + d + 1) : ℝ) := by
            rw [mul_comm (C : ℝ)]; exact mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
    calc (T.choose a : ℝ)
        ≤ ((C : ℝ) / ((T : ℝ) - C)) ^ d * (T.choose (a + d) : ℝ) := ih (by omega)
      _ ≤ ((C : ℝ) / ((T : ℝ) - C)) ^ (d + 1) * (T.choose (a + (d + 1)) : ℝ) := by
          rw [pow_succ, mul_assoc, ← Nat.add_assoc]
          exact mul_le_mul_of_nonneg_left hstep (by positivity)

private lemma layerTerm_U_step {t r k x d : ℕ} (hr : 2 ≤ r) (htrk : 8 * r * (k + 1) ≤ t)
    (hx_ge : (r - 2) * k ≤ x) (hxd : x + d ≤ (r - 1) * k) :
    ((t - (r - 2) * k).choose (t - x) : ℝ) ≤
      (2 * (k : ℝ) / (t : ℝ)) ^ d * ((t - (r - 2) * k).choose (t - (x + d)) : ℝ) := by
  have hr1k_le : (r - 1) * k ≤ t :=
    (Nat.mul_le_mul_right k (by omega : r - 1 ≤ 8 * r)).trans (by nlinarith)
  have hr2k_le : (r - 2) * k ≤ t :=
    (Nat.mul_le_mul_right k (by omega : r - 2 ≤ r - 1)).trans hr1k_le
  have hT_gt : k < t - (r - 2) * k := by
    have h1 : (r - 1) * k + k = r * k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h2 : r * k < t := by nlinarith
    omega
  have ha_le : (x - (r - 2) * k) + d ≤ k := by
    have : (r - 1) * k = (r - 2) * k + k := by
      rw [show r - 1 = (r - 2) + 1 by omega, add_mul, one_mul]
    omega
  have hT_sub_eq : t - x = (t - (r - 2) * k) - (x - (r - 2) * k) := by omega
  have hT_sub_eq1 : t - (x + d) = (t - (r - 2) * k) - ((x - (r - 2) * k) + d) := by omega
  have hden_ge : (t : ℝ) / 2 ≤ (t : ℝ) - ((r : ℝ) - 1) * k := by
    have h2rk : 2 * ((r - 1) * k) ≤ t := by
      have : (r - 1) * k ≤ r * k := Nat.mul_le_mul_right k (by omega); nlinarith
    have h2rk_r : ((2 * ((r - 1) * k) : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2rk
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at h2rk_r
    push_cast at h2rk_r; linarith
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hratio : (k : ℝ) / ((t : ℝ) - ((r : ℝ) - 1) * k) ≤ 2 * (k : ℝ) / (t : ℝ) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_ge).trans_eq (by ring)
  have hcast : ((t - (r - 2) * k : ℕ) : ℝ) - (k : ℝ) = (t : ℝ) - ((r : ℝ) - 1) * (k : ℝ) := by
    rw [Nat.cast_sub hr2k_le, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r)]; push_cast; ring
  rw [hT_sub_eq, Nat.choose_symm (by omega), hT_sub_eq1, Nat.choose_symm (by omega)]
  have h1 := choose_le_div_pow_mul_choose_add hT_gt (x - (r - 2) * k) d ha_le
  rw [hcast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by linarith)) hratio d)
    (Nat.cast_nonneg _))

private lemma layerTerm_step_non_dvd {t r k j x : ℕ} (hr : 2 ≤ r) (hk1 : 1 ≤ k)
    (htrk : 8 * r * (k + 1) ≤ t) (hj : j ≤ k) (hx_ge : (r - 2) * k ≤ x)
    (hx_lt : x < (r - 1) * j) (hdvd : ¬ (r - 1) ∣ x) :
    layerTerm t r k j x ≤ (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j (x + 1) := by
  have hx1_le : x + 1 ≤ (r - 1) * j := by omega
  have hch_U := (layerTerm_U_step hr htrk hx_ge
    (hx1_le.trans (Nat.mul_le_mul_left (r - 1) hj))).trans_eq (by rw [pow_one])
  have hceil_eq : layerCeil r (x + 1) = layerCeil r x := layerCeil_succ_of_not_dvd hr hdvd
  have hceil1_le : layerCeil r (x + 1) ≤ j := (layerCeil_le_iff hr).mpr hx1_le
  have hy_le : (x + layerCeil r x) + 1 ≤ r * k := by
    have hrj : (r - 1) * j + j = r * j := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    calc (x + layerCeil r x) + 1 = (x + 1) + layerCeil r (x + 1) := by rw [hceil_eq]; ring
      _ ≤ (r - 1) * j + j := Nat.add_le_add hx1_le hceil1_le
      _ = r * j := hrj
      _ ≤ r * k := Nat.mul_le_mul_left r hj
  have hch_V : ((r * k).choose (x + layerCeil r x) : ℝ) ≤
      (r : ℝ) * (k : ℝ) * ((r * k).choose (x + 1 + layerCeil r x) : ℝ) := by
    rw [show x + 1 + layerCeil r x = (x + layerCeil r x) + 1 by ring]
    have hcast : ((r * k).choose (x + layerCeil r x) : ℝ) ≤
        ((r * k : ℕ) : ℝ) * ((r * k).choose (x + layerCeil r x + 1) : ℝ) := by
      exact_mod_cast (choose_le_pow_mul_choose_add (x + layerCeil r x) 1 (r * k) hy_le).trans_eq
        (by rw [pow_one])
    push_cast at hcast; exact hcast
  rw [layerTerm, layerTerm, hceil_eq]
  calc ((t - (r - 2) * k).choose (t - x) : ℝ) * ((r * k).choose (x + layerCeil r x) : ℝ) *
        (k + 1 : ℝ) ^ (j - layerCeil r x)
      ≤ ((2 * (k : ℝ) / (t : ℝ)) * ((t - (r - 2) * k).choose (t - (x + 1)) : ℝ)) *
          ((r : ℝ) * (k : ℝ) * ((r * k).choose (x + 1 + layerCeil r x) : ℝ)) *
          (k + 1 : ℝ) ^ (j - layerCeil r x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hch_U hch_V (Nat.cast_nonneg _) (by positivity))
          (by positivity)
    _ = (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) *
          (((t - (r - 2) * k).choose (t - (x + 1)) : ℝ) *
            ((r * k).choose (x + 1 + layerCeil r x) : ℝ) *
            (k + 1 : ℝ) ^ (j - layerCeil r x)) := by ring

private lemma layerTerm_step_dvd {t r k j x : ℕ} (hr : 100 ≤ r) (hk1 : 1 ≤ k)
    (htrk : 8 * r * (k + 1) ≤ t)
    (hjump : (2 * (r : ℝ)) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2) ≤ 1)
    (hj : j ≤ k) (hx_ge : (r - 2) * k ≤ x) (hx_lt : x < (r - 1) * j) (hdvd : (r - 1) ∣ x) :
    layerTerm t r k j x ≤
      (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j (x + (r - 1)) := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm_lt : m < j := by
    by_contra hge
    have := Nat.mul_le_mul_left (r - 1) (not_lt.mp hge); omega
  have hx1_le : (r - 1) * m + (r - 1) ≤ (r - 1) * j := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left (r - 1) hm_lt
  have hch_U := layerTerm_U_step (by omega) htrk hx_ge
    (hx1_le.trans (Nat.mul_le_mul_left (r - 1) hj))
  have hceil_m : layerCeil r ((r - 1) * m) = m := layerCeil_mul_pred (by omega)
  have hceil_m1 : layerCeil r ((r - 1) * m + (r - 1)) = m + 1 := by
    rw [layerCeil_add_sub_one (by omega), hceil_m]
  have hrm : (r - 1) * m + m = r * m := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have hrm1 : (r - 1) * m + (r - 1) + (m + 1) = r * m + r := by
    rw [show (r - 1) * m + (r - 1) + (m + 1) = ((r - 1) * m + m) + r by omega, hrm]
  have hrmk : r * m + r ≤ r * k := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left r (by omega)
  have hch_V : ((r * k).choose (r * m) : ℝ) ≤
      ((r : ℝ) * (k : ℝ)) ^ r * ((r * k).choose (r * m + r) : ℝ) := by
    have hcast : ((r * k).choose (r * m) : ℝ) ≤
        ((r * k : ℕ) : ℝ) ^ r * ((r * k).choose (r * m + r) : ℝ) := by
      exact_mod_cast choose_le_pow_mul_choose_add (r * m) r (r * k) hrmk
    push_cast at hcast; exact hcast
  have hpow_split : (k + 1 : ℝ) ^ (j - m) = (k + 1 : ℝ) * (k + 1 : ℝ) ^ (j - (m + 1)) := by
    rw [show j - m = (j - (m + 1)) + 1 by omega, pow_succ']
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by nlinarith : 0 < t)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hfac_le : (2 * (k : ℝ) / (t : ℝ)) ^ (r - 1) * ((r : ℝ) * k) ^ r * (k + 1 : ℝ) ≤
      2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ) := by
    have hkp1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have h1 : (2 * (k : ℝ) / (t : ℝ)) ^ (r - 1) * ((r : ℝ) * k) ^ r * (k + 1 : ℝ) ≤
        (2 * (k : ℝ) / (t : ℝ)) ^ (r - 1) * ((r : ℝ) * k) ^ r * (2 * (k : ℝ)) := by gcongr
    have ht_pow : (t : ℝ) ^ (r - 1) = (t : ℝ) ^ (r - 2) * (t : ℝ) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
    have hk_pow : (k : ℝ) ^ (r - 1) * (k : ℝ) ^ r * (k : ℝ) = (k : ℝ) ^ (2 * r) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have h2_pow : (2 : ℝ) ^ (r - 1) * (2 : ℝ) = (2 : ℝ) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hpow_eq : (2 * (k : ℝ) / (t : ℝ)) ^ (r - 1) * ((r : ℝ) * k) ^ r * (2 * (k : ℝ)) =
        ((2 * (r : ℝ)) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2)) / (t : ℝ) := by
      rw [div_pow, mul_pow, mul_pow, ht_pow, mul_pow]
      calc (2 : ℝ) ^ (r - 1) * (k : ℝ) ^ (r - 1) / ((t : ℝ) ^ (r - 2) * t) *
            ((r : ℝ) ^ r * (k : ℝ) ^ r) * (2 * k)
          = ((2 : ℝ) ^ (r - 1) * 2) * (r : ℝ) ^ r *
              ((k : ℝ) ^ (r - 1) * (k : ℝ) ^ r * k) / ((t : ℝ) ^ (r - 2) * t) := by ring
        _ = (2 : ℝ) ^ r * (r : ℝ) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2) / t := by
            rw [h2_pow, hk_pow]; ring
    have h2 : ((2 * (r : ℝ)) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2)) / (t : ℝ) ≤
        1 / (t : ℝ) := div_le_div_of_nonneg_right hjump ht_pos.le
    have h3 : (1 : ℝ) / (t : ℝ) ≤ 2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((k : ℝ) - 1)]) ht_pos.le
    exact h1.trans (hpow_eq ▸ h2.trans h3)
  rw [layerTerm, layerTerm, hceil_m, hceil_m1, hrm, hrm1, hpow_split]
  calc ((t - (r - 2) * k).choose (t - (r - 1) * m) : ℝ) * ((r * k).choose (r * m) : ℝ) *
        ((k + 1 : ℝ) * (k + 1 : ℝ) ^ (j - (m + 1)))
      ≤ ((2 * (k : ℝ) / (t : ℝ)) ^ (r - 1) *
          ((t - (r - 2) * k).choose (t - ((r - 1) * m + (r - 1))) : ℝ)) *
          (((r : ℝ) * k) ^ r * ((r * k).choose (r * m + r) : ℝ)) *
          ((k + 1 : ℝ) * (k + 1 : ℝ) ^ (j - (m + 1))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hch_U hch_V (Nat.cast_nonneg _)
          (by positivity)) (by positivity)
    _ = ((2 * (k : ℝ) / (t : ℝ)) ^ (r - 1) * ((r : ℝ) * k) ^ r * (k + 1 : ℝ)) *
          (((t - (r - 2) * k).choose (t - ((r - 1) * m + (r - 1))) : ℝ) *
            ((r * k).choose (r * m + r) : ℝ) * (k + 1 : ℝ) ^ (j - (m + 1))) := by ring
    _ ≤ (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) *
          (((t - (r - 2) * k).choose (t - ((r - 1) * m + (r - 1))) : ℝ) *
            ((r * k).choose (r * m + r) : ℝ) * (k + 1 : ℝ) ^ (j - (m + 1))) :=
        mul_le_mul_of_nonneg_right hfac_le (by positivity)

private lemma layerTerm_lt_le_mul_top {t r k j x : ℕ} (hr : 100 ≤ r) (hk1 : 1 ≤ k)
    (htrk : 8 * r * (k + 1) ≤ t)
    (hjump : (2 * (r : ℝ)) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2) ≤ 1)
    (hq1 : 2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ) ≤ 1)
    (hj : j ≤ k) (hx_ge : (r - 2) * k ≤ x) (hx_lt : x < (r - 1) * j) :
    layerTerm t r k j x ≤
      (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j ((r - 1) * j) := by
  have hmain : ∀ d x, (r - 1) * j - x = d → (r - 2) * k ≤ x → x < (r - 1) * j →
      layerTerm t r k j x ≤
        (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j ((r - 1) * j) := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
      intro x hd hx_ge' hx_lt'
      have hchain : ∀ {y}, x < y → y ≤ (r - 1) * j →
          layerTerm t r k j x ≤ (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j y →
          layerTerm t r k j x ≤
            (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j ((r - 1) * j) := by
        intro y hy_gt hy_le hstep
        rcases eq_or_lt_of_le hy_le with rfl | hlt
        · exact hstep
        · have hlt_le := (ih ((r - 1) * j - y) (by omega) y rfl (by omega) hlt).trans
            (mul_le_of_le_one_left (by dsimp [layerTerm]; positivity) hq1)
          exact hstep.trans (mul_le_mul_of_nonneg_left hlt_le (by positivity))
      by_cases hdvd : (r - 1) ∣ x
      · have hx1_le : x + (r - 1) ≤ (r - 1) * j := by
          obtain ⟨m, rfl⟩ := hdvd
          have hm_lt : m < j := by
            by_contra hge
            have := Nat.mul_le_mul_left (r - 1) (not_lt.mp hge); omega
          rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left (r - 1) hm_lt
        exact hchain (by omega) hx1_le
          (layerTerm_step_dvd hr hk1 htrk hjump hj hx_ge' hx_lt' hdvd)
      · exact hchain (by omega) (by omega)
          (layerTerm_step_non_dvd (by omega) hk1 htrk hj hx_ge' hx_lt' hdvd)
  exact hmain ((r - 1) * j - x) x rfl hx_ge hx_lt

private lemma layerTerm_top_eq {t r k j : ℕ} (hr : 2 ≤ r) (hj : j ≤ k)
    (hr2k_le : (r - 2) * k ≤ (r - 1) * j) (ht_ge : (r - 1) * j ≤ t) :
    layerTerm t r k j ((r - 1) * j) =
      ((t - (r - 2) * k).choose (j - (r - 2) * (k - j)) : ℝ) *
        ((r * k).choose (r * (k - j)) : ℝ) := by
  have hsub1 : (t - (r - 2) * k) - (t - (r - 1) * j) = j - (r - 2) * (k - j) := by
    have hmul1 : (r - 1) * j = j + (r - 2) * j := by rw [show r - 1 = (r - 2) + 1 by omega]; ring
    have hmul2 : (r - 2) * k = (r - 2) * j + (r - 2) * (k - j) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hj]
    omega
  have hmul3 : (r - 1) * j + j = r * j := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  rw [layerTerm, layerCeil_mul_pred hr, hmul3, Nat.sub_self, pow_zero, mul_one,
    ← Nat.choose_symm (by omega : t - (r - 1) * j ≤ t - (r - 2) * k), hsub1,
    ← Nat.choose_symm (Nat.mul_le_mul_left r hj), ← Nat.mul_sub_left_distrib]

private lemma layerTerm_jump_bound {r t k : ℕ} (hr : 100 ≤ r) (ht_pos : (0 : ℝ) < t)
    (ht1 : (1 : ℝ) ≤ t) (hk_le_27 : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 : ℝ))
    (ht2 : (t : ℝ) ^ (-40 : ℝ) ≤ 1 / (4 * (2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r)) :
    (2 * (r : ℝ)) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2) ≤ 1 := by
  have hr100_real : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hk_pow : (k : ℝ) ^ (2 * r) ≤ (t : ℝ) ^ ((4 * (r : ℝ)) / 7) := by
    calc (k : ℝ) ^ (2 * r) ≤ ((t : ℝ) ^ (2 / 7 : ℝ)) ^ (2 * r) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_27 (2 * r)
      _ = (t : ℝ) ^ (((2 * r : ℕ) : ℝ) * (2 / 7 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
      _ = (t : ℝ) ^ ((4 * (r : ℝ)) / 7) := by push_cast; congr 1; ring
  have hexp_le : (4 * (r : ℝ)) / 7 - ((r - 2 : ℕ) : ℝ) ≤ -40 := by
    rw [Nat.cast_sub (by omega : 2 ≤ r)]; push_cast; linarith
  have hdiv_le : (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2) ≤ (t : ℝ) ^ (-40 : ℝ) := by
    calc (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2)
        ≤ (t : ℝ) ^ ((4 * (r : ℝ)) / 7) / (t : ℝ) ^ ((r - 2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact div_le_div_of_nonneg_right hk_pow (by positivity)
      _ = (t : ℝ) ^ ((4 * (r : ℝ)) / 7 - ((r - 2 : ℕ) : ℝ)) := (Real.rpow_sub ht_pos _ _).symm
      _ ≤ (t : ℝ) ^ (-40 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hexp_le
  have hexp1 : (1 : ℝ) ≤ (Real.exp 1) ^ r := one_le_pow₀ (Real.one_le_exp (by norm_num))
  have hconst_le : (2 * (r : ℝ)) ^ r ≤ 4 * (2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r := by
    nlinarith [show (0 : ℝ) < (2 * (r : ℝ)) ^ r by positivity]
  calc (2 * (r : ℝ)) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2)
      = (2 * (r : ℝ)) ^ r * ((k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2)) := by ring
    _ ≤ (4 * (2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r) *
          (1 / (4 * (2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r)) :=
        mul_le_mul hconst_le (hdiv_le.trans ht2) (by positivity) (by positivity)
    _ = 1 := by field_simp

private lemma layerTerm_kq_bound {ε : ℝ} {r t k : ℕ} (hr_pos : (0 : ℝ) < r)
    (ht_pos : (0 : ℝ) < t) (hk_le : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2))
    (ht3 : (t : ℝ) ^ (-(3 * ε / 2)) ≤ 1 / (2 * (r : ℝ))) :
    (k : ℝ) * (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) := by
  have hk3 : (k : ℝ) ^ 3 ≤ (t : ℝ) ^ (6 / 7 - 3 * ε / 2) := by
    calc (k : ℝ) ^ 3 ≤ ((t : ℝ) ^ (2 / 7 - ε / 2)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 3
      _ = (t : ℝ) ^ (6 / 7 - 3 * ε / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  have hdiv : (k : ℝ) ^ 3 / (t : ℝ) ≤ (t : ℝ) ^ (-(3 * ε / 2)) * (t : ℝ) ^ (-(1 / 7 : ℝ)) := by
    calc (k : ℝ) ^ 3 / (t : ℝ) ≤ (t : ℝ) ^ (6 / 7 - 3 * ε / 2) / (t : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hk3 ht_pos.le
      _ = (t : ℝ) ^ (-(3 * ε / 2) + -(1 / 7 : ℝ)) := by
          rw [← Real.rpow_sub ht_pos]; congr 1; ring
      _ = (t : ℝ) ^ (-(3 * ε / 2)) * (t : ℝ) ^ (-(1 / 7 : ℝ)) := Real.rpow_add ht_pos _ _
  calc (k : ℝ) * (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ))
      = (2 * (r : ℝ) * ((k : ℝ) ^ 3 / (t : ℝ))) := by ring
    _ ≤ (2 * (r : ℝ) * (1 / (2 * (r : ℝ)))) * (t : ℝ) ^ (-(1 / 7 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (hdiv.trans (mul_le_mul_of_nonneg_right ht3
          (by positivity))) (by positivity : (0 : ℝ) ≤ 2 * r)
        linarith
    _ = (t : ℝ) ^ (-(1 / 7 : ℝ)) := by field_simp

private lemma sum_layerTerm_Ico_le {r t k j : ℕ} (hr : 100 ≤ r) (hk1 : 1 ≤ k)
    (ht1 : (1 : ℝ) ≤ t) (htrk : 8 * r * (k + 1) ≤ t)
    (hjump : (2 * (r : ℝ)) ^ r * (k : ℝ) ^ (2 * r) / (t : ℝ) ^ (r - 2) ≤ 1)
    (hkq : (k : ℝ) * (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)))
    (hj : j ≤ k) :
    ∑ x ∈ Ico ((r - 2) * k) ((r - 1) * j), layerTerm t r k j x ≤
      (t : ℝ) ^ (-(1 / 7 : ℝ)) * layerTerm t r k j ((r - 1) * j) := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h17_le1 : (t : ℝ) ^ (-(1 / 7 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  have hq1 : 2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ) ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) hk_ge1).trans (hkq.trans h17_le1)
  have hcard_le : ((Ico ((r - 2) * k) ((r - 1) * j)).card : ℝ) ≤ k := by
    rw [Nat.card_Ico]
    have h1 : (r - 1) * j ≤ (r - 1) * k := Nat.mul_le_mul_left (r - 1) hj
    have h2 : (r - 1) * k = (r - 2) * k + k := by
      rw [show r - 1 = (r - 2) + 1 by omega, add_mul, one_mul]
    exact_mod_cast (by omega : (r - 1) * j - (r - 2) * k ≤ k)
  calc ∑ x ∈ Ico ((r - 2) * k) ((r - 1) * j), layerTerm t r k j x
      ≤ ∑ _x ∈ Ico ((r - 2) * k) ((r - 1) * j),
          (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j ((r - 1) * j) :=
        sum_le_sum fun x hx ↦ layerTerm_lt_le_mul_top hr hk1 htrk hjump hq1 hj
          (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
    _ = ((Ico ((r - 2) * k) ((r - 1) * j)).card : ℝ) *
          (2 * (r : ℝ) * (k : ℝ) ^ 2 / (t : ℝ)) * layerTerm t r k j ((r - 1) * j) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * layerTerm t r k j ((r - 1) * j) := by
        have hnn : 0 ≤ layerTerm t r k j ((r - 1) * j) := by dsimp [layerTerm]; positivity
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans hkq) hnn

private lemma layerTerm_top_lt_bound {r t k j : ℕ} (hr : 100 ≤ r) (ht_pos : (0 : ℝ) < t)
    (ht1 : (1 : ℝ) ≤ t) (htrk : 8 * r * (k + 1) ≤ t) (hk_le_27 : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 : ℝ))
    (ht2 : (t : ℝ) ^ (-40 : ℝ) ≤ 1 / (4 * (2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r))
    (hj_lt : j < k) (hne_int : (r - 2) * k ≤ (r - 1) * j) :
    2 * layerTerm t r k j ((r - 1) * j) ≤
      (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) * (t.choose j : ℝ) := by
  have hj1 : 1 ≤ j := by
    by_contra hj0; have hj0' : j = 0 := by omega
    subst hj0'; rw [mul_zero] at hne_int
    nlinarith [show 1 ≤ r - 2 by omega, show 1 ≤ k by omega]
  have hrk_le : (r - 1) * k ≤ t :=
    (Nat.mul_le_mul_right k (by omega : r - 1 ≤ 8 * r)).trans (by nlinarith)
  have htop_eq := layerTerm_top_eq (by omega : 2 ≤ r) hj_lt.le hne_int
    ((Nat.mul_le_mul_left (r - 1) hj_lt.le).trans hrk_le)
  set d : ℕ := (r - 2) * (k - j)
  have hd_le_j : d ≤ j := by
    have h1 : (r - 2) * k = (r - 2) * j + d := by
      dsimp [d]; rw [← Nat.mul_add, Nat.add_sub_cancel' hj_lt.le]
    have h2 : (r - 1) * j = j + (r - 2) * j := by
      rw [show r - 1 = (r - 2) + 1 by omega]; ring
    omega
  have hjt : j < t := by
    have : k ≤ (r - 1) * k := Nat.le_mul_of_pos_left k (by omega); omega
  have hch_U_top : ((t - (r - 2) * k).choose (j - d) : ℝ) ≤
      (2 * (k : ℝ) / (t : ℝ)) ^ d * (t.choose j : ℝ) := by
    have h1 : ((t - (r - 2) * k).choose (j - d) : ℝ) ≤ (t.choose (j - d) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (j - d) (Nat.sub_le t _)
    have h2 := choose_le_inv_div_sub_one_pow_mul_choose (a := j) (b := j - d) (x := t)
      (Nat.sub_le j d) hjt
    rw [Nat.sub_sub_self hd_le_j] at h2
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hjt_half : (j : ℝ) ≤ (t : ℝ) / 2 := by
      have : 2 * k ≤ t := by nlinarith
      have : (2 * j : ℝ) ≤ t := by exact_mod_cast (by omega : 2 * j ≤ t)
      linarith
    have hsub_ge : (t : ℝ) / (2 * (j : ℝ)) ≤ (t : ℝ) / (j : ℝ) - 1 := by
      rw [show (t : ℝ) / (j : ℝ) - 1 = ((t : ℝ) - j) / j by field_simp,
        show (t : ℝ) / (2 * (j : ℝ)) = ((t : ℝ) / 2) / j by ring]
      exact div_le_div_of_nonneg_right (by linarith) hj_pos.le
    have hsub_pos : 0 < (t : ℝ) / (j : ℝ) - 1 := lt_of_lt_of_le (by positivity) hsub_ge
    have hbase : ((t : ℝ) / (j : ℝ) - 1)⁻¹ ≤ 2 * (k : ℝ) / (t : ℝ) := by
      have hinv := inv_anti₀ (by positivity) hsub_ge
      rw [inv_div] at hinv
      exact hinv.trans (by gcongr)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hsub_pos.le) hbase d) (Nat.cast_nonneg _)))
  have hch_V_top : ((r * k).choose (r * (k - j)) : ℝ) ≤
      (Real.exp 1 * (k : ℝ)) ^ (r * (k - j)) := by
    have hkj_pos : 1 ≤ r * (k - j) := Nat.mul_pos (by omega) (by omega)
    have h1 := choose_le_exp_mul_div_pow (n := r * k) hkj_pos
    have h2 :
        Real.exp 1 * ((r * k : ℕ) : ℝ) / ((r * (k - j) : ℕ) : ℝ) ≤ Real.exp 1 * (k : ℝ) := by
      push_cast
      have hkj1 : (1 : ℝ) ≤ (k : ℝ) - j := by
        rw [← Nat.cast_sub hj_lt.le]; exact_mod_cast (by omega : 1 ≤ k - j)
      rw [Nat.cast_sub hj_lt.le]
      calc Real.exp 1 * ((r : ℝ) * (k : ℝ)) / ((r : ℝ) * ((k : ℝ) - j))
          = Real.exp 1 * (k : ℝ) / ((k : ℝ) - j) := by field_simp
        _ ≤ Real.exp 1 * (k : ℝ) := div_le_self (by positivity) hkj1
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 (r * (k - j)))
  set B : ℝ := (2 * (k : ℝ) / (t : ℝ)) ^ (r - 2) * (Real.exp 1 * (k : ℝ)) ^ r
  have htop_le_B : layerTerm t r k j ((r - 1) * j) ≤ B ^ (k - j) * (t.choose j : ℝ) := by
    rw [htop_eq]
    calc ((t - (r - 2) * k).choose (j - d) : ℝ) * ((r * k).choose (r * (k - j)) : ℝ)
        ≤ ((2 * (k : ℝ) / (t : ℝ)) ^ d * (t.choose j : ℝ)) *
            (Real.exp 1 * (k : ℝ)) ^ (r * (k - j)) :=
          mul_le_mul hch_U_top hch_V_top (Nat.cast_nonneg _) (by positivity)
      _ = (((2 * (k : ℝ) / (t : ℝ)) ^ (r - 2)) ^ (k - j) *
            ((Real.exp 1 * (k : ℝ)) ^ r) ^ (k - j)) * (t.choose j : ℝ) := by
          dsimp [d]; rw [pow_mul, pow_mul]; ring
      _ = B ^ (k - j) * (t.choose j : ℝ) := by dsimp [B]; rw [← mul_pow]
  have hB_le : B ≤ (1 / 4 : ℝ) * (t : ℝ) ^ (-(1 / 10 : ℝ)) := by
    have hk_pow : (k : ℝ) ^ (r - 2) * (k : ℝ) ^ r = (k : ℝ) ^ (2 * r - 2) := by
      rw [← pow_add]; congr 1; omega
    have hk_pow2 : (k : ℝ) ^ (2 * r - 2) ≤ (t : ℝ) ^ ((4 * (r : ℝ) - 4) / 7) := by
      calc (k : ℝ) ^ (2 * r - 2) ≤ ((t : ℝ) ^ (2 / 7 : ℝ)) ^ (2 * r - 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_27 _
        _ = (t : ℝ) ^ (((2 * r - 2 : ℕ) : ℝ) * (2 / 7 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
        _ = (t : ℝ) ^ ((4 * (r : ℝ) - 4) / 7) := by
            rw [Nat.cast_sub (by omega : 2 ≤ 2 * r)]; push_cast; congr 1; ring
    have hexp_le : (4 * (r : ℝ) - 4) / 7 - ((r - 2 : ℕ) : ℝ) + 1 / 10 ≤ -40 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r)]; push_cast
      linarith [show (100 : ℝ) ≤ r by exact_mod_cast hr]
    have hdiv_le : (k : ℝ) ^ (2 * r - 2) / (t : ℝ) ^ (r - 2) ≤
        (t : ℝ) ^ (-40 : ℝ) * (t : ℝ) ^ (-(1 / 10 : ℝ)) := by
      calc (k : ℝ) ^ (2 * r - 2) / (t : ℝ) ^ (r - 2)
          ≤ (t : ℝ) ^ ((4 * (r : ℝ) - 4) / 7) / (t : ℝ) ^ ((r - 2 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; exact div_le_div_of_nonneg_right hk_pow2 (by positivity)
        _ = (t : ℝ) ^ ((4 * (r : ℝ) - 4) / 7 - ((r - 2 : ℕ) : ℝ) + 1 / 10) *
              (t : ℝ) ^ (-(1 / 10 : ℝ)) := by
            rw [← Real.rpow_sub ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
        _ ≤ (t : ℝ) ^ (-40 : ℝ) * (t : ℝ) ^ (-(1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 hexp_le)
              (by positivity)
    have h2le : (2 : ℝ) ^ (r - 2) ≤ (2 * (r : ℝ)) ^ r := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) r)
    have hB_eq : B = (2 : ℝ) ^ (r - 2) * (Real.exp 1) ^ r *
        ((k : ℝ) ^ (2 * r - 2) / (t : ℝ) ^ (r - 2)) := by
      dsimp [B]; rw [div_pow, mul_pow, mul_pow]
      calc (2 : ℝ) ^ (r - 2) * (k : ℝ) ^ (r - 2) / (t : ℝ) ^ (r - 2) *
            ((Real.exp 1) ^ r * (k : ℝ) ^ r)
          = (2 : ℝ) ^ (r - 2) * (Real.exp 1) ^ r *
              (((k : ℝ) ^ (r - 2) * (k : ℝ) ^ r) / (t : ℝ) ^ (r - 2)) := by ring
        _ = _ := by rw [hk_pow]
    calc B = (2 : ℝ) ^ (r - 2) * (Real.exp 1) ^ r *
            ((k : ℝ) ^ (2 * r - 2) / (t : ℝ) ^ (r - 2)) := hB_eq
      _ ≤ ((2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r) *
            ((t : ℝ) ^ (-40 : ℝ) * (t : ℝ) ^ (-(1 / 10 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2le (by positivity)) hdiv_le
            (by positivity) (by positivity)
      _ = ((2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r * (t : ℝ) ^ (-40 : ℝ)) *
            (t : ℝ) ^ (-(1 / 10 : ℝ)) := by ring
      _ ≤ ((2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r *
            (1 / (4 * (2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r))) *
            (t : ℝ) ^ (-(1 / 10 : ℝ)) := by gcongr
      _ = (1 / 4 : ℝ) * (t : ℝ) ^ (-(1 / 10 : ℝ)) := by field_simp
  have hB_pow : 2 * B ^ (k - j) ≤ (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) := by
    have hkj1 : 1 ≤ k - j := by omega
    have hpow_t : ((t : ℝ) ^ (-(1 / 10 : ℝ))) ^ (k - j) ≤ (t : ℝ) ^ (-(1 / 10 : ℝ)) :=
      (pow_le_pow_of_le_one (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)) hkj1).trans_eq (pow_one _)
    have hpow_4 : (1 / 4 : ℝ) ^ (k - j) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - j) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj1).trans_eq (pow_one _))
        (by positivity)
    calc 2 * B ^ (k - j)
        ≤ 2 * ((1 / 4 : ℝ) * (t : ℝ) ^ (-(1 / 10 : ℝ))) ^ (k - j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [B]; positivity) hB_le _)
            (by norm_num)
      _ = 2 * ((1 / 4 : ℝ) ^ (k - j) * ((t : ℝ) ^ (-(1 / 10 : ℝ))) ^ (k - j)) := by rw [mul_pow]
      _ ≤ 2 * (((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - j)) * (t : ℝ) ^ (-(1 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow_4 hpow_t (by positivity) (by positivity))
            (by norm_num)
      _ = (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) := by ring
  calc 2 * layerTerm t r k j ((r - 1) * j) ≤ 2 * (B ^ (k - j) * (t.choose j : ℝ)) :=
        mul_le_mul_of_nonneg_left htop_le_B (by norm_num)
    _ ≤ (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) * (t.choose j : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB_pow (Nat.cast_nonneg _)

/-- Quantitative layer upper bounds, valid uniformly for all
`0 ≤ k ≤ t ^ (2 / 7 - ε / 2)`. In part (b), formalizes the valid one-sided bound
`#(peelW t m 𝒮 k) ≤ (1 + t ^ (-1 / 7)) * t.choose k` (the literal equality in
`arXiv:2605.26051v1` fails; see `lem_bound_G_j_eq_counterexample`). -/
theorem exists_bound_peelLayer {ε : ℝ} (hε0 : 0 < ε) {r : ℕ} (hr100 : 100 ≤ r) :
    ∃ T₀ : ℕ, ∀ {α : Type*} [DecidableEq α] {t m k : ℕ} {𝒮 : Finset (Finset α)}
      {A : Fin r → Finset α},
      T₀ ≤ t → k ≤ m → (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) →
      (𝒮 : Set (Finset α)).IsTIntersecting t → (∀ S ∈ 𝒮, #S ≤ t + m) →
      (∀ i, A i ∈ peelW t m 𝒮 k) →
      #(Finset.univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k →
      (r - 2) * k ≤ t ∧
      (∀ j < k, (#(peelLayer t m k j 𝒮) : ℝ) ≤
        (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) * (t.choose j : ℝ)) ∧
      (#(peelW t m 𝒮 k \ (Finset.univ.sup A).powersetCard (t + k)) : ℝ) ≤
        (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) ∧
      (#(peelW t m 𝒮 k) : ℝ) ≤
        (1 + (t : ℝ) ^ (-(1 / 7 : ℝ))) * (t.choose k : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨T₁, hT₁⟩ := eventually_rpow_neg_le_lb (η := (5 / 7 : ℝ))
    (c₀ := 1 / (16 * (r : ℝ))) (by norm_num) (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_rpow_neg_le_lb (η := (40 : ℝ))
    (c₀ := 1 / (4 * (2 * (r : ℝ)) ^ r * (Real.exp 1) ^ r)) (by norm_num) (by positivity)
  obtain ⟨T₃, hT₃⟩ := eventually_rpow_neg_le_lb (η := 3 * ε / 2)
    (c₀ := 1 / (2 * (r : ℝ))) (by positivity) (by positivity)
  refine ⟨max (16 * r + 100) (max T₁ (max T₂ T₃)),
    fun {α} _ {t m k 𝒮 A} ht hk_m hk_le h𝒮 hm hA_mem hA_inf ↦ ?_⟩
  have ht100 : 16 * r + 100 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hk_le_27 : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 : ℝ) :=
    hk_le.trans (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  have hrk16_le : 16 * r * k ≤ t := by
    have h1 := hT₁ t (by omega)
    have h2 : (t : ℝ) ^ (2 / 7 : ℝ) = (t : ℝ) ^ (-(5 / 7 : ℝ)) * (t : ℝ) := by
      nth_rw 1 [show (2 / 7 : ℝ) = -(5 / 7 : ℝ) + 1 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_one]
    have h3 : 16 * (r : ℝ) * (k : ℝ) ≤ (t : ℝ) :=
      calc 16 * (r : ℝ) * (k : ℝ) ≤ 16 * (r : ℝ) * (t : ℝ) ^ (2 / 7 : ℝ) := by gcongr
        _ = (16 * (r : ℝ) * (t : ℝ) ^ (-(5 / 7 : ℝ))) * (t : ℝ) := by rw [h2]; ring
        _ ≤ (16 * (r : ℝ) * (1 / (16 * (r : ℝ)))) * (t : ℝ) := by gcongr
        _ = (t : ℝ) := by field_simp
    exact_mod_cast h3
  have htrk8 : 8 * r * (k + 1) ≤ t := by nlinarith
  have hrk_le : (r - 1) * k ≤ t :=
    (Nat.mul_le_mul_right k (by omega : r - 1 ≤ 8 * r)).trans (by nlinarith)
  have hr2k_le : (r - 2) * k ≤ t :=
    (Nat.mul_le_mul_right k (by omega : r - 2 ≤ r - 1)).trans hrk_le
  have ht2 := hT₂ t (by omega)
  have ht3 := hT₃ t (by omega)
  have hjump_real := layerTerm_jump_bound hr100 ht_pos ht1 hk_le_27 ht2
  have hkq := layerTerm_kq_bound hr_pos ht_pos hk_le ht3
  have h17_le1 : (t : ℝ) ^ (-(1 / 7 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  obtain ⟨_, _, hV_deg, hU_card, hV_card, _⟩ := good_tuple_structure (by omega : 2 ≤ r)
    hr2k_le (fun i ↦ card_mem_peelW (hA_mem i))
    (fun i j ↦ isTIntersecting_peelW h𝒮 k (hA_mem i) (hA_mem j)) hA_inf
  have htop_k_le : layerTerm t r k k ((r - 1) * k) ≤ (t.choose k : ℝ) := by
    rw [layerTerm_top_eq (by omega : 2 ≤ r) le_rfl (Nat.mul_le_mul_right k (by omega)) hrk_le]
    simp only [Nat.sub_self, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le t _)
  refine ⟨hr2k_le, ?_, ?_, ?_⟩
  · intro j hj_lt
    by_cases hne_int : (r - 2) * k ≤ (r - 1) * j
    · have hk1 : 1 ≤ k := by omega
      have hlayer_le := card_subfamily_peelLayer_le_sum (by omega : 2 ≤ r) hrk_le h𝒮 hm hk_m
        hA_mem hU_card hV_deg hV_card hj_lt.le (Subset.rfl : peelLayer t m k j 𝒮 ⊆ _)
        (I := Icc ((r - 2) * k) ((r - 1) * j)) fun G hG ↦ by
          obtain ⟨hx_ge, hx_le, _⟩ := peelLayer_x_bounds (by omega : 2 ≤ r) hrk_le h𝒮 hA_mem
            hU_card hV_deg hV_card hj_lt.le hG
          exact mem_Icc.mpr ⟨hx_ge, hx_le⟩
      rw [← insert_right_Ico hne_int, sum_insert (by simp)] at hlayer_le
      have htop_nn : 0 ≤ layerTerm t r k j ((r - 1) * j) := by dsimp [layerTerm]; positivity
      have hIco := (sum_layerTerm_Ico_le hr100 hk1 ht1 htrk8 hjump_real hkq hj_lt.le).trans
        (mul_le_of_le_one_left htop_nn h17_le1)
      have h2top := layerTerm_top_lt_bound hr100 ht_pos ht1 htrk8 hk_le_27 ht2 hj_lt hne_int
      linarith
    · have hemp : peelLayer t m k j 𝒮 = ∅ := eq_empty_iff_forall_notMem.mpr fun G hG ↦ by
        obtain ⟨hx_ge, hx_le, _⟩ := peelLayer_x_bounds (by omega : 2 ≤ r) hrk_le h𝒮 hA_mem
          hU_card hV_deg hV_card hj_lt.le hG
        omega
      rw [hemp, card_empty, Nat.cast_zero]; positivity
  · by_cases hk0 : k = 0
    · subst hk0
      have hemp : peelW t m 𝒮 0 \ (univ.sup A).powersetCard (t + 0) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun G hG ↦ by
          obtain ⟨hGW, hGnot⟩ := mem_sdiff.mp hG
          rw [← peelLayer_eq_peelW] at hGW
          obtain ⟨hx_ge, hx_le, _, _, _, hpow⟩ := peelLayer_x_bounds (by omega : 2 ≤ r) hrk_le h𝒮
            hA_mem hU_card hV_deg hV_card le_rfl hGW
          rw [mul_zero] at hx_ge hx_le; exact hGnot (hpow rfl (by omega))
      rw [hemp, card_empty, Nat.cast_zero]; positivity
    · have hsub : peelW t m 𝒮 k \ (univ.sup A).powersetCard (t + k) ⊆ peelLayer t m k k 𝒮 := by
        rw [peelLayer_eq_peelW]; exact sdiff_subset
      have hlayer_le := card_subfamily_peelLayer_le_sum (by omega : 2 ≤ r) hrk_le h𝒮 hm hk_m
        hA_mem hU_card hV_deg hV_card le_rfl hsub (I := Ico ((r - 2) * k) ((r - 1) * k))
        fun G hG ↦ by
          obtain ⟨hGW, hGnot⟩ := mem_sdiff.mp hG
          rw [← peelLayer_eq_peelW] at hGW
          obtain ⟨hx_ge, hx_le, _, _, _, hpow⟩ := peelLayer_x_bounds (by omega : 2 ≤ r) hrk_le h𝒮
            hA_mem hU_card hV_deg hV_card le_rfl hGW
          exact mem_Ico.mpr ⟨hx_ge, lt_of_le_of_ne hx_le fun heq ↦ hGnot (hpow rfl heq)⟩
      exact hlayer_le.trans ((sum_layerTerm_Ico_le hr100 (by omega) ht1 htrk8 hjump_real hkq
        le_rfl).trans (mul_le_mul_of_nonneg_left htop_k_le (by positivity)))
  · by_cases hk0 : k = 0
    · subst hk0
      have hlayer_le := card_subfamily_peelLayer_le_sum (by omega : 2 ≤ r) hrk_le h𝒮 hm hk_m
        hA_mem hU_card hV_deg hV_card le_rfl (by rw [peelLayer_eq_peelW]) (I := Icc 0 0)
        fun G hG ↦ by
          rw [← peelLayer_eq_peelW] at hG
          obtain ⟨hx_ge, hx_le, _⟩ := peelLayer_x_bounds (by omega : 2 ≤ r) hrk_le h𝒮
            hA_mem hU_card hV_deg hV_card le_rfl hG
          rw [mul_zero] at hx_ge hx_le; exact mem_Icc.mpr ⟨hx_ge, hx_le⟩
      have h0_eq : layerTerm t r 0 0 0 = 1 := by
        simp [layerTerm, layerCeil, Nat.div_eq_of_lt (by omega : r - 2 < r - 1)]
      calc (#(peelW t m 𝒮 0) : ℝ) ≤ ∑ x ∈ Icc 0 0, layerTerm t r 0 0 x := hlayer_le
        _ = 1 := by simp [h0_eq]
        _ ≤ (1 + (t : ℝ) ^ (-(1 / 7 : ℝ))) * (t.choose 0 : ℝ) := by
          rw [Nat.choose_zero_right, Nat.cast_one, mul_one]
          exact le_add_of_nonneg_right (by positivity)
    · have hlayer_le := card_subfamily_peelLayer_le_sum (by omega : 2 ≤ r) hrk_le h𝒮 hm hk_m
        hA_mem hU_card hV_deg hV_card le_rfl (by rw [peelLayer_eq_peelW])
        (I := Icc ((r - 2) * k) ((r - 1) * k)) fun G hG ↦ by
          rw [← peelLayer_eq_peelW] at hG
          obtain ⟨hx_ge, hx_le, _⟩ := peelLayer_x_bounds (by omega : 2 ≤ r) hrk_le h𝒮
            hA_mem hU_card hV_deg hV_card le_rfl hG
          exact mem_Icc.mpr ⟨hx_ge, hx_le⟩
      rw [← insert_right_Ico (Nat.mul_le_mul_right k (by omega)),
        sum_insert (by simp)] at hlayer_le
      have hIco := (sum_layerTerm_Ico_le hr100 (by omega) ht1 htrk8 hjump_real hkq le_rfl).trans
        (mul_le_mul_of_nonneg_left htop_k_le (by positivity))
      linarith

end BoundGj

/-! ### 4. Erratum Counterexample for `\label{lem:bound_G_j}` (b) -/

section Counterexample

private def diagSubset {n : ℕ} (m : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).image fun i ↦ (i, i)

private lemma card_diagSubset {n m : ℕ} (hm : m ≤ n) : (diagSubset (n := n) m).card = m := by
  rw [diagSubset, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
  have hImg :
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).image Fin.val = Finset.range m := by
    ext a; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
  have hinj : Set.InjOn Fin.val
      ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m : Finset (Fin n)) : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  rw [← card_image_of_injOn hinj, hImg, card_range]

private lemma isPartialPerm_diagSubset (n m : ℕ) : (diagSubset (n := n) m).IsPartialPerm n := by
  refine isPartialPerm_iff.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [diagSubset, mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx
  exact BooleanFunction.mem_permGraph_iff.mpr rfl

private lemma pow_div_factorial_le_choose {a b : ℕ} (hb : b ≤ a) :
    ((a - b : ℕ) : ℝ) ^ b / (b.factorial : ℝ) ≤ (a.choose b : ℝ) := by
  have h1 : ∀ c ≤ b, (a - b) ^ c ≤ ∏ i ∈ Finset.range c, (a - i) := fun c hc ↦ by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  have h2 : ∏ i ∈ Finset.range b, (a - i) = a.choose b * b.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hnat : ((a - b : ℕ) : ℝ) ^ b ≤ (a.choose b : ℝ) * (b.factorial : ℝ) := by
    exact_mod_cast (h1 b le_rfl).trans_eq h2
  exact (div_le_iff₀ (Nat.cast_pos.mpr b.factorial_pos)).mpr hnat

/-- Erratum witness for `\label{lem:bound_G_j}` (b) (`arXiv:2605.26051v1`, line 2054):
for any `ε ∈ (0, 1 / 2)`, `r ≥ 100`, and any fixed `k ≥ 1`, for all sufficiently large `t` and all
`n ≥ t + 2k`, there exists a `t`-intersecting partial-permutation family `𝒮` satisfying
`k ≤ t ^ (2 / 7 - ε / 2)`, `#(peelW t k 𝒮 k) > t ^ (-1 / 7) * t.choose k`, and admitting a good
`r`-tuple `A : Fin r → Finset (Fin n × Fin n)` in `peelW t k 𝒮 k` with
`#(⋂ i, A i) = t - (r - 2) * k`, yet `#(peelW t k 𝒮 k) ≤ (1 / 2) * t.choose k`. -/
theorem lem_bound_G_j_eq_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {r k : ℕ} (hr100 : 100 ≤ r) (hk1 : 1 ≤ k) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ n : ℕ, t + 2 * k ≤ n →
      ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
        (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t ∧
        (∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ t + k) ∧
        (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) ∧
        (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) < (#(peelW t k 𝒮 k) : ℝ) ∧
        (∃ A : Fin r → Finset (Fin n × Fin n), (∀ i, A i ∈ peelW t k 𝒮 k) ∧
          #(Finset.univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k) ∧
        (#(peelW t k 𝒮 k) : ℝ) ≤ (1 / 2 : ℝ) * (t.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hε_exp : 0 < 2 / 7 - ε / 2 := by linarith
  obtain ⟨T₁, hT₁⟩ := eventually_rpow_neg_le_lb hε_exp (c₀ := 1 / (k : ℝ)) (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_rpow_neg_le_lb (η := 1 / (8 * (k : ℝ)))
    (c₀ := 1 / ((2 : ℝ) * (r * k + 3 * k + 2 : ℝ))) (by positivity) (by positivity)
  obtain ⟨T₃, hT₃⟩ := eventually_rpow_neg_le_lb (η := (1 / 8 : ℝ))
    (c₀ := (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) (by norm_num) (by positivity)
  obtain ⟨T₄, hT₄⟩ := eventually_rpow_neg_le_lb (η := (1 / 56 : ℝ))
    (c₀ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) (by norm_num) (by positivity)
  rw [eventually_atTop]
  refine ⟨max (4 * k + 10) (max T₁ (max T₂ (max T₃ T₄))), fun t ht n htn ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have h4k_le : 4 * k ≤ t := by omega
  have hk_rpow : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) := by
    have h1 := hT₁ t (by omega)
    rw [Real.rpow_neg ht_pos.le, one_div] at h1
    exact (inv_le_inv₀ (by positivity) hk_pos).mp h1
  set α₀ : ℝ := 1 - 1 / (8 * (k : ℝ))
  set m : ℕ := Nat.floor ((t : ℝ) ^ α₀)
  have hm_ge_half : (1 / 2 : ℝ) * (t : ℝ) ^ α₀ ≥ (r * k + 3 * k + 2 : ℝ) := by
    have h1 := hT₂ t (by omega)
    rw [Real.rpow_neg ht_pos.le] at h1
    have hinv : 2 * (r * k + 3 * k + 2 : ℝ) ≤ (t : ℝ) ^ (1 / (8 * (k : ℝ))) :=
      (inv_le_inv₀ (by positivity) (by positivity)).mp (h1.trans_eq (one_div _))
    have hα_ge : 1 / (8 * (k : ℝ)) ≤ α₀ := by
      have : 1 / (8 * (k : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp [α₀]; linarith
    linarith [Real.rpow_le_rpow_of_exponent_le ht1 hα_ge]
  have hm_ge_nat : max (3 * k) (r * k) + 1 ≤ m := by
    have hmax_r : ((max (3 * k) (r * k) : ℕ) : ℝ) ≤ (r : ℝ) * (k : ℝ) := by
      exact_mod_cast max_le (Nat.mul_le_mul_right k (by omega)) le_rfl
    have h1 : ((max (3 * k) (r * k) + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ α₀ - 1 := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    exact_mod_cast (h1.trans_lt (Nat.sub_one_lt_floor ((t : ℝ) ^ α₀))).le
  have hm_le_t : m ≤ t := by
    have h2 : (t : ℝ) ^ α₀ ≤ (t : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le ht1
        (by dsimp [α₀]; linarith [show (0 : ℝ) < 1 / (8 * (k : ℝ)) by positivity])).trans_eq
        (Real.rpow_one _)
    exact_mod_cast (Nat.floor_le (by positivity)).trans h2
  let D : Finset (Fin n × Fin n) := diagSubset (t + 2 * k)
  have hD_card : #D = t + 2 * k := card_diagSubset htn
  have hD_pp : D.IsPartialPerm n := isPartialPerm_diagSubset n (t + 2 * k)
  obtain ⟨Y, hYD, hYcard⟩ := exists_subset_card_eq
    ((hm_le_t.trans (Nat.le_add_right t (2 * k))).trans_eq hD_card.symm)
  let 𝒮 : Finset (Finset (Fin n × Fin n)) := (Y.powersetCard k).image (fun B ↦ D \ B)
  have hinj_sdiff :
      Set.InjOn (fun B ↦ D \ B)
        ((Y.powersetCard k : Finset (Finset (Fin n × Fin n))) : Set _) := by
    intro B₁ hB₁ B₂ hB₂ hEq; dsimp only at hEq
    have hB₁D : B₁ ⊆ D := (mem_powersetCard.mp (Finset.mem_coe.mp hB₁)).1.trans hYD
    have hB₂D : B₂ ⊆ D := (mem_powersetCard.mp (Finset.mem_coe.mp hB₂)).1.trans hYD
    rw [← Finset.sdiff_sdiff_eq_self hB₁D, ← Finset.sdiff_sdiff_eq_self hB₂D, hEq]
  have h𝒮_card : #𝒮 = m.choose k := by
    rw [card_image_of_injOn hinj_sdiff, card_powersetCard, hYcard]
  have h𝒮_eq_card : ∀ S ∈ 𝒮, #S = t + k := fun S hS ↦ by
    obtain ⟨B, hBY, rfl⟩ := mem_image.mp hS
    obtain ⟨hBY_sub, hBc⟩ := mem_powersetCard.mp hBY
    rw [card_sdiff_of_subset (hBY_sub.trans hYD), hD_card, hBc]; omega
  have h𝒮_perm : ∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ t + k := fun S hS ↦ by
    obtain ⟨B, _, rfl⟩ := mem_image.mp hS
    exact ⟨isPartialPerm_of_subset sdiff_subset hD_pp, (h𝒮_eq_card _ hS).le⟩
  have h𝒮_int : (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t := by
    intro S₁ hS₁ S₂ hS₂
    obtain ⟨B₁, hB₁Y, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨B₂, hB₂Y, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hS₂)
    have hsub : D \ (B₁ ∪ B₂) ⊆ (D \ B₁) ∩ (D \ B₂) := fun z hz ↦ by
      rw [Finset.mem_sdiff, mem_union, not_or] at hz
      exact mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz.1, hz.2.1⟩,
        Finset.mem_sdiff.mpr ⟨hz.1, hz.2.2⟩⟩
    have hle_u : #(B₁ ∪ B₂) ≤ 2 * k := (card_union_le B₁ B₂).trans
      (by rw [(mem_powersetCard.mp hB₁Y).2, (mem_powersetCard.mp hB₂Y).2]; omega)
    have hcard_diff : t ≤ #(D \ (B₁ ∪ B₂)) := by
      have h1 := card_le_card (inter_subset_left (s₁ := B₁ ∪ B₂) (s₂ := D))
      rw [card_sdiff, hD_card]; omega
    exact hcard_diff.trans (card_le_card hsub)
  have h𝒮_simp : simplifyFamily t 𝒮 = 𝒮 := by
    refine simplifyFamily_eq_self (fun A hA B hB hne hsub ↦ hne (eq_of_subset_of_card_le hsub
      (by rw [h𝒮_eq_card A hA, h𝒮_eq_card B hB]))) ?_
    intro S hS X hXS hint
    obtain ⟨B, hBY, rfl⟩ := mem_image.mp hS
    obtain ⟨hBY_sub, hBc⟩ := mem_powersetCard.mp hBY
    have hX_ge : t ≤ #X := by
      have := hint (mem_insert_self X _) (mem_insert_self X _); rwa [inter_self] at this
    have hX_lt : #X < t + k := (card_lt_card hXS).trans_eq (by
      rw [card_sdiff_of_subset (hBY_sub.trans hYD), hD_card, hBc]; omega)
    have hXD : X ⊆ D := hXS.subset.trans sdiff_subset
    have hXY_ge : k ≤ #(X ∩ Y) := by
      have hu : #(X ∪ Y) ≤ t + 2 * k := (card_le_card (union_subset hXD hYD)).trans_eq hD_card
      have hid := card_inter_add_card_union X Y; omega
    obtain ⟨B', hB'sub, hB'c⟩ := exists_subset_card_eq hXY_ge
    let T := D \ B'
    have hB'Y : B' ∈ Y.powersetCard k :=
      mem_powersetCard.mpr ⟨hB'sub.trans inter_subset_right, hB'c⟩
    have hTne : T ≠ D \ B := fun hEq ↦ by
      have hBeq := hinj_sdiff (mem_coe.mpr hB'Y) (mem_coe.mpr hBY) hEq
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #B')
      have hzS : z ∈ D \ B := hXS.subset (hB'sub hz |> mem_inter.mp).1
      rw [hBeq] at hz; exact (Finset.mem_sdiff.mp hzS).2 hz
    have hXT_eq : X ∩ T = X \ B' := by
      ext z; simp only [T, mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨hzX, _, hzB'⟩ ↦ ⟨hzX, hzB'⟩, fun ⟨hzX, hzB'⟩ ↦ ⟨hzX, hXD hzX, hzB'⟩⟩
    have hXT_card : #(X ∩ T) < t := by
      rw [hXT_eq, card_sdiff_of_subset (hB'sub.trans inter_subset_left), hB'c]; omega
    have hXT_ge := hint (mem_insert_self X _)
      (mem_insert_of_mem (mem_erase.mpr ⟨hTne, mem_image.mpr ⟨B', hB'Y, rfl⟩⟩))
    omega
  have hW_eq : peelW t k 𝒮 k = 𝒮 := by
    rw [peelW_def, peelT_of_ge t k 𝒮 le_rfl, h𝒮_simp]
    ext S; simp only [mem_filter, and_iff_left_iff_imp]; exact h𝒮_eq_card S
  have hαk : ((t : ℝ) ^ α₀) ^ k = (t : ℝ) ^ ((k : ℝ) - 1 / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; dsimp [α₀]; field_simp
  have hm_lb : (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) < (m.choose k : ℝ) := by
    have hmk_ge : ((m - k : ℕ) : ℝ) ≥ (1 / 2 : ℝ) * (t : ℝ) ^ α₀ := by
      have h1 : (t : ℝ) ^ α₀ - 1 < (m : ℝ) := Nat.sub_one_lt_floor ((t : ℝ) ^ α₀)
      have h2 : (k + 1 : ℝ) ≤ (1 / 2 : ℝ) * (t : ℝ) ^ α₀ := by
        linarith [show (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) by positivity]
      rw [Nat.cast_sub (by omega : k ≤ m)]; linarith
    have hchoose_lb : (1 / 2 : ℝ) ^ k * (t : ℝ) ^ ((k : ℝ) - 1 / 8) / (k.factorial : ℝ) ≤
        (m.choose k : ℝ) := by
      calc (1 / 2 : ℝ) ^ k * (t : ℝ) ^ ((k : ℝ) - 1 / 8) / (k.factorial : ℝ)
          = ((1 / 2 : ℝ) * (t : ℝ) ^ α₀) ^ k / (k.factorial : ℝ) := by rw [mul_pow, hαk]
        _ ≤ ((m - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmk_ge k) (by positivity)
        _ ≤ (m.choose k : ℝ) := pow_div_factorial_le_choose (by omega)
    have hsplit : (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t : ℝ) ^ k =
        (t : ℝ) ^ (-(1 / 56 : ℝ)) * (t : ℝ) ^ ((k : ℝ) - 1 / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht_pos, sub_eq_add_neg, ← Real.rpow_add ht_pos]
      congr 1; ring
    have hchoose_ub : (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) ≤
        (t : ℝ) ^ (-(1 / 56 : ℝ)) * (t : ℝ) ^ ((k : ℝ) - 1 / 8) / (k.factorial : ℝ) := by
      calc (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ)
          ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * ((t : ℝ) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div k t) (by positivity)
        _ = (t : ℝ) ^ (-(1 / 56 : ℝ)) * (t : ℝ) ^ ((k : ℝ) - 1 / 8) / (k.factorial : ℝ) := by
            rw [← mul_div_assoc, hsplit]
    have hlt_56 : (t : ℝ) ^ (-(1 / 56 : ℝ)) < (1 / 2 : ℝ) ^ k :=
      (hT₄ t (by omega)).trans_lt (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity])
    exact hchoose_ub.trans_lt ((div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right hlt_56 (Real.rpow_pos_of_pos ht_pos _))
      (Nat.cast_pos.mpr k.factorial_pos)).trans_le hchoose_lb)
  have hm_ub : (m.choose k : ℝ) ≤ (1 / 2 : ℝ) * (t.choose k : ℝ) := by
    have hm_pow : (m : ℝ) ^ k ≤ (t : ℝ) ^ ((k : ℝ) - 1 / 8) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) k).trans_eq hαk
    have htk_ge : (3 / 4 : ℝ) * (t : ℝ) ≤ ((t - k : ℕ) : ℝ) := by
      have h4k' : 4 * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast h4k_le
      rw [Nat.cast_sub (by omega : k ≤ t)]; linarith
    have h2 : (3 / 4 : ℝ) ^ k * (t : ℝ) ^ k / (k.factorial : ℝ) ≤ (t.choose k : ℝ) := by
      rw [← mul_pow]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) htk_ge k)
        (by positivity)).trans (pow_div_factorial_le_choose (by omega))
    have ht3 := hT₃ t (by omega)
    have hsplit : (t : ℝ) ^ ((k : ℝ) - 1 / 8) = (t : ℝ) ^ (-(1 / 8 : ℝ)) * (t : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht_pos]; congr 1; ring
    calc (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k m
      _ ≤ (t : ℝ) ^ ((k : ℝ) - 1 / 8) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right hm_pow (by positivity)
      _ = ((t : ℝ) ^ (-(1 / 8 : ℝ)) * (t : ℝ) ^ k) / (k.factorial : ℝ) := by rw [hsplit]
      _ ≤ ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k * (t : ℝ) ^ k) / (k.factorial : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ k * (t : ℝ) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * (t.choose k : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  let e : Fin m ≃ Y := (Y.equivFinOfCardEq hYcard).symm
  let idx : Fin r → Fin k → Fin m := fun i j ↦ ⟨(i : ℕ) * k + (j : ℕ), by
    have : (i : ℕ) * k + k ≤ r * k := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right k i.isLt
    have : r * k ≤ m := (le_max_right (3 * k) (r * k)).trans (by omega)
    have := j.isLt; omega⟩
  let B_tup : Fin r → Finset (Fin n × Fin n) := fun i ↦
    (Finset.univ : Finset (Fin k)).image fun j : Fin k ↦ (e (idx i j)).1
  have hB_in : ∀ i, B_tup i ∈ Y.powersetCard k := fun i ↦ by
    have hinj : Function.Injective fun j : Fin k ↦ (e (idx i j)).1 := fun j₁ j₂ hEq ↦ by
      have h1 := Fin.mk.inj (e.injective (Subtype.ext hEq)); exact Fin.ext (by omega)
    exact mem_powersetCard.mpr ⟨fun x hx ↦ let ⟨_, _, h⟩ := mem_image.mp hx; h ▸ (e _).2,
      by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
  have hB_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (B_tup i₁) (B_tup i₂) := fun i₁ i₂ hne ↦ by
    rw [disjoint_left]; intro x hx₁ hx₂
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp hx₁; obtain ⟨j₂, _, hEq⟩ := mem_image.mp hx₂
    have h1 := Fin.mk.inj (e.injective (Subtype.ext hEq))
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    have hmul : ∀ a b : ℕ, a < b → a * k + k ≤ b * k := fun a b h ↦ by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right k h
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
    · have := hmul i₁ i₂ hlt; omega
    · have := hmul i₂ i₁ hlt; omega
  let A_tup : Fin r → Finset (Fin n × Fin n) := fun i ↦ D \ B_tup i
  have hA_mem : ∀ i, A_tup i ∈ peelW t k 𝒮 k := fun i ↦ by
    rw [hW_eq]; exact mem_image.mpr ⟨B_tup i, hB_in i, rfl⟩
  have hinf_eq : univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A_tup =
      D \ (univ.biUnion B_tup) := by
    ext z; simp only [A_tup, mem_inf', mem_univ, forall_true_left, Finset.mem_sdiff, mem_biUnion,
      true_and, not_exists]
    exact ⟨fun hz ↦ ⟨(hz ⟨0, by omega⟩).1, fun i hzi ↦ (hz i).2 hzi⟩,
      fun ⟨hzD, hnot⟩ i ↦ ⟨hzD, fun hzi ↦ hnot i hzi⟩⟩
  have hU_card : #(univ.biUnion B_tup) = r * k := by
    rw [card_biUnion (fun i₁ _ i₂ _ h ↦ hB_disj i₁ i₂ h)]
    simp [fun i ↦ (mem_powersetCard.mp (hB_in i)).2]
  have hinf_card :
      #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A_tup) = t - (r - 2) * k := by
    rw [hinf_eq, card_sdiff_of_subset
      (biUnion_subset.mpr fun i _ ↦ (mem_powersetCard.mp (hB_in i)).1.trans hYD),
      hD_card, hU_card]
    have : (r - 2) * k + 2 * k = r * k := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  refine ⟨𝒮, h𝒮_int, h𝒮_perm, hk_rpow, ?_, ⟨A_tup, hA_mem, hinf_card⟩, ?_⟩
  · simpa [hW_eq, h𝒮_card] using hm_lb
  · simpa [hW_eq, h𝒮_card] using hm_ub

end Counterexample

/-! ### 5. Upper Bound on `|\mathcal{F}[\mathcal{T}_k']|` -/

section BoundTk

private lemma sum_range_half_pow (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - j) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (k + 1 - (j + 1)) =
        ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - j) :=
      sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
    rw [hshift, ih, Nat.sub_zero, pow_succ]; ring

private lemma card_starUnion_le_mul_factorial {n s : ℕ} {ℱ 𝒰 : Finset (Finset (Fin n × Fin n))}
    (hℱ : ℱ ⊆ BooleanFunction.perfectMatchingGraphs n) (hs : ∀ G ∈ 𝒰, #G = s) :
    #(ℱ.starUnion 𝒰) ≤ #𝒰 * (n - s).factorial := by
  calc #(ℱ.starUnion 𝒰) ≤ ∑ G ∈ 𝒰, #(ℱ.starAt G) := card_starUnion_le_sum ℱ 𝒰
    _ ≤ ∑ _G ∈ 𝒰, (n - s).factorial := sum_le_sum fun G hG ↦ by
        rw [← hs G hG]; exact card_starAt_le_factorial_sub hℱ G
    _ = #𝒰 * (n - s).factorial := by rw [sum_const, smul_eq_mul]

private lemma ak_term_le_two_mul_maxAkCard {n t j : ℕ} (htjn : t + 2 * j ≤ n) (hj_lt : t + j < n)
    (h4j : 4 * j ≤ n - t) :
    (t.choose j : ℝ) * ((n - t - j).factorial : ℝ) ≤ 2 * (Equiv.Perm.maxAkCard n t : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ 1 - (j : ℝ) / ((n - t - j : ℕ) : ℝ) := by
    by_cases hj0 : j = 0
    · subst hj0; rw [Nat.cast_zero, zero_div, sub_zero]; norm_num
    · have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hden_ge : 2 * (j : ℝ) ≤ ((n - t - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * j ≤ n - t - j)
      have hdiv_le : (j : ℝ) / ((n - t - j : ℕ) : ℝ) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_left hj_pos.le (by positivity) hden_ge).trans_eq (by field_simp)
      linarith
  have h2 := card_akPermFamily_ge htjn hj_lt
  have h3 : ((Equiv.Perm.akPermFamily n t j).card : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) := by
    exact_mod_cast Equiv.Perm.card_akPermFamily_le_maxAkCard (by omega : j ≤ (n - t) / 2)
  have hch_le : (t.choose j : ℝ) ≤ ((t + 2 * j).choose j : ℝ) := by
    exact_mod_cast Nat.choose_le_choose j (Nat.le_add_right t (2 * j))
  calc (t.choose j : ℝ) * ((n - t - j).factorial : ℝ)
      = 2 * ((1 / 2 : ℝ) * ((t.choose j : ℝ) * ((n - t - j).factorial : ℝ))) := by ring
    _ ≤ 2 * ((1 - (j : ℝ) / ((n - t - j : ℕ) : ℝ)) *
          (((t + 2 * j).choose j * (n - t - j).factorial : ℕ) : ℝ)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1
          (mul_le_mul_of_nonneg_right hch_le (Nat.cast_nonneg _)) (by positivity) (by linarith))
          (by norm_num)
    _ ≤ 2 * (Equiv.Perm.maxAkCard n t : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)

/-- `\label{cor:bound_T_k}`: when `t ≥ T₀(ε, r)`, `t + k < n`, `4 * k ≤ n - t`,
`k ≤ t ^ (2 / 7 - ε / 2)`, and `A` is a good `r`-tuple in `peelW t m 𝒮 k`, for any
`ℱ ⊆ BooleanFunction.perfectMatchingGraphs n`, the number of matchings in `ℱ` containing some
member of `𝒯_k' = peelT t m 𝒮 k \ (univ.sup A).powersetCard (t + k)` satisfies
`#(ℱ.starUnion 𝒯_k') ≤ 4 * t ^ (-1 / 10) * Equiv.Perm.maxAkCard n t`. -/
theorem card_starUnion_peelT_sdiff_le {ε : ℝ} (hε0 : 0 < ε) {r : ℕ} (hr100 : 100 ≤ r) :
    ∃ T₀ : ℕ, ∀ {n t m k : ℕ} {ℱ 𝒮 : Finset (Finset (Fin n × Fin n))}
      {A : Fin r → Finset (Fin n × Fin n)},
      T₀ ≤ t → t + k < n → 4 * k ≤ n - t → (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) → k ≤ m →
      ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
      (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t → (∀ S ∈ 𝒮, #S ≤ t + m) →
      (∀ i, A i ∈ peelW t m 𝒮 k) →
      #(Finset.univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k →
      (#(ℱ.starUnion (peelT t m 𝒮 k \ (Finset.univ.sup A).powersetCard (t + k))) : ℝ) ≤
        4 * (t : ℝ) ^ (-(1 / 10 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := exists_bound_peelLayer hε0 hr100
  refine ⟨max 1 T₀, fun {n t m k ℱ 𝒮 A} ht htkn h4k hk_le hk_m hℱ h𝒮 hm hA_mem hA_inf ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (le_max_left 1 T₀).trans ht
  obtain ⟨_, hlt, hsdiff, _⟩ := hT₀ ((le_max_right 1 T₀).trans ht) hk_m hk_le h𝒮 hm hA_mem hA_inf
  set T := Finset.univ.sup A
  set 𝒯' := peelT t m 𝒮 k \ T.powersetCard (t + k)
  set 𝒲' := peelW t m 𝒮 k \ T.powersetCard (t + k)
  have hcov : ℱ.starUnion 𝒯' ⊆
      ℱ.starUnion 𝒲' ∪ (Finset.range k).biUnion fun j ↦ ℱ.starUnion (peelLayer t m k j 𝒮) := by
    intro P hP
    obtain ⟨hPℱ, G, hG, hGP⟩ := mem_starUnion.mp hP
    obtain ⟨hGT, hGnot⟩ := mem_sdiff.mp hG
    obtain ⟨j, hj_rng, hGL⟩ := mem_biUnion.mp (peelT_subset_biUnion_peelLayer h𝒮 hm hk_m hGT)
    rw [mem_range] at hj_rng
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj_rng) with hj_lt | rfl
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt,
        mem_starUnion.mpr ⟨hPℱ, G, hGL, hGP⟩⟩)
    · rw [peelLayer_eq_peelW] at hGL
      exact mem_union_left _ (mem_starUnion.mpr ⟨hPℱ, G, mem_sdiff.mpr ⟨hGL, hGnot⟩, hGP⟩)
  have hW'_nat : #(ℱ.starUnion 𝒲') ≤ #𝒲' * (n - t - k).factorial := by
    rw [← Nat.sub_add_eq]
    exact card_starUnion_le_mul_factorial hℱ fun G hG ↦ card_mem_peelW (mem_sdiff.mp hG).1
  have hL_nat : ∀ j ∈ Finset.range k,
      #(ℱ.starUnion (peelLayer t m k j 𝒮)) ≤ #(peelLayer t m k j 𝒮) * (n - t - j).factorial :=
    fun j _ ↦ by
      rw [← Nat.sub_add_eq]
      exact card_starUnion_le_mul_factorial hℱ fun G hG ↦ card_mem_peelLayer hG
  have hW'_real : (#(ℱ.starUnion 𝒲') : ℝ) ≤
      2 * (t : ℝ) ^ (-(1 / 10 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) := by
    calc (#(ℱ.starUnion 𝒲') : ℝ) ≤ (#𝒲' : ℝ) * ((n - t - k).factorial : ℝ) := by
          exact_mod_cast hW'_nat
      _ ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * ((t.choose k : ℝ) * ((n - t - k).factorial : ℝ)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsdiff (Nat.cast_nonneg _)
      _ ≤ (t : ℝ) ^ (-(1 / 10 : ℝ)) * (2 * (Equiv.Perm.maxAkCard n t : ℝ)) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
            (ak_term_le_two_mul_maxAkCard (n := n) (t := t) (j := k) (by omega) htkn h4k)
            (by positivity) (by positivity)
      _ = 2 * (t : ℝ) ^ (-(1 / 10 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) := by ring
  have hL_sum : ∑ j ∈ Finset.range k, (#(ℱ.starUnion (peelLayer t m k j 𝒮)) : ℝ) ≤
      2 * (t : ℝ) ^ (-(1 / 10 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) := by
    have hgeom_le : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - j) ≤ 1 := by
      rw [sum_range_half_pow]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
    calc ∑ j ∈ Finset.range k, (#(ℱ.starUnion (peelLayer t m k j 𝒮)) : ℝ)
        ≤ ∑ j ∈ Finset.range k, (#(peelLayer t m k j 𝒮) : ℝ) * ((n - t - j).factorial : ℝ) :=
          sum_le_sum fun j hj ↦ by exact_mod_cast hL_nat j hj
      _ ≤ ∑ j ∈ Finset.range k, (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) *
            (2 * (Equiv.Perm.maxAkCard n t : ℝ)) := sum_le_sum fun j hj ↦ by
          have hj_lt := mem_range.mp hj
          have h3 := ak_term_le_two_mul_maxAkCard (n := n) (t := t) (j := j)
            (by omega) (by omega) (by omega)
          calc (#(peelLayer t m k j 𝒮) : ℝ) * ((n - t - j).factorial : ℝ)
              ≤ (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) *
                  ((t.choose j : ℝ) * ((n - t - j).factorial : ℝ)) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hlt j hj_lt) (Nat.cast_nonneg _)
            _ ≤ (t : ℝ) ^ (-(1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (k - j) *
                  (2 * (Equiv.Perm.maxAkCard n t : ℝ)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * (t : ℝ) ^ (-(1 / 10 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ)) *
            ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - j) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ ≤ 2 * (t : ℝ) ^ (-(1 / 10 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) :=
          (mul_le_mul_of_nonneg_left hgeom_le (by positivity)).trans_eq (mul_one _)
  have hcard_real : (#(ℱ.starUnion 𝒯') : ℝ) ≤ (#(ℱ.starUnion 𝒲') : ℝ) +
      ∑ j ∈ Finset.range k, (#(ℱ.starUnion (peelLayer t m k j 𝒮)) : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  linarith

end BoundTk

end Papers.arxiv_2605_26051

end
