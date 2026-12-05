module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao,
   "On additive complements in natural numbers", arXiv:2609.13900 (v1, 2026-09-12),
   https://arxiv.org/abs/2609.13900. Original paper copyright (c) 2026 Quan-Hui Yang and
   Lilu Zhao, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_13900.Preparations

/-!
# Convolution Discrepancy and First-Moment Asymptotic Formula

This module formalizes Section 3 (*An asymptotic formula*) of Quan-Hui Yang and Lilu Zhao,
*On additive complements in natural numbers* (`arXiv:2609.13900v1`):

1. **Truncated and reflected indicators and convolution discrepancy (`Set.truncIndicator`,
   `Set.reflTruncIndicator`, `Set.convDiscrepancy`)**: for a subset `A ⊆ ℕ` and threshold `x : ℕ`,
   the integer indicator `f = 1_{A ∩ [0, x]}`, its reflection `f̃(n) = f(x - n)` on `[0, x]`, and
   the discrepancy sequence `D(n) = 1 - (f̃ * 1_B)(n)`, together with the pointwise difference-count
   bound `(f̃ * 1_B)(n) ≤ d(n - x)` and the `L¹` negative-part bound `∑_{n = 0}^∞ D_-(n) ≤ K`.
2. **Fundamental convolution identity and `L¹` control of `D`**: when `A ∩ (x, 2x] = ∅`, the
   identity `(f * D)(n) = ((f - f̃) * 1)(n) - (f̃ * δ)(n)` holds for `0 ≤ n ≤ 2x` and vanishes on
   `[x + n₀, 2x]`; using `x ∈ A` (`f(x) = 1`), this yields `∑_{t = n₀}^x D_+(t) ≤ A(x) K` and
   `∑_{n = 0}^x |D(n)| ≤ A(x) K + n₀ + K`.
3. **First-moment asymptotic estimate**: combining the identity
   `∑_{n = 0}^x ((f - f̃) * 1)(n) = A(x) x - 2 ∑_{a ∈ A ∩ [0, x]} a` with the `L¹` bounds on
   `f * D` and `f̃ * δ` establishes
   `|(1 / A(x)) ∑_{a ∈ A, a ≤ x} a - x / 2| ≤ (A(x) K + n₀ + K + E) / 2` whenever `x ∈ A`,
   `n₀ < x`, and `A ∩ (x, 2x] = ∅`.

## Main declarations

- `Set.truncIndicator`, `Set.truncIndicator_def`, `Set.truncIndicator_of_mem`,
  `Set.truncIndicator_of_notMem`, `Set.reflTruncIndicator`, `Set.reflTruncIndicator_def`,
  `Set.reflTruncIndicator_of_gt`, `Set.convDiscrepancy`, `Set.convDiscrepancy_def`: truncated
  indicator `f`, reflected indicator `f̃`, and convolution discrepancy `D`.
- `Set.cauchyConv_reflTruncIndicator_le_signedDiffRepCount`,
  `Set.summable_max_neg_convDiscrepancy`, `Set.tsum_max_neg_convDiscrepancy_le`,
  `Set.sum_max_neg_convDiscrepancy_le`: pointwise difference bound on `f̃ * 1_B` and negative-part
  summability and `≤ K` bounds for `D_-`.
- `Set.cauchyConv_truncIndicator_convDiscrepancy_eq`,
  `Set.cauchyConv_truncIndicator_convDiscrepancy_eq_zero`,
  `Set.sum_Icc_max_convDiscrepancy_le`, `Set.sum_abs_convDiscrepancy_le`,
  `Set.sum_cauchyConv_truncIndicator_sub_refl_eq`: convolution identity on `[0, 2x]`, vanishing on
  `[x + n₀, 2x]`, positive-part and `L¹` bounds on `D`, and the first-moment sum identity.
- `Set.abs_natCount_mul_sub_two_mul_finsum_le`,
  `Set.abs_finsum_div_natCount_sub_half_le`,
  `Set.abs_finsum_div_natCount_sub_half_le_of_disjoint`: integer and real forms of the Section 3
  first-moment asymptotic formula around `x / 2`.

## Source correspondence

Corresponds to Section 3 (*An asymptotic formula*, lines 188–299) of `arXiv:2609.13900v1`:

- `\label{lemmaasymp}` (lines 191–197, 291–299):
  `Set.abs_natCount_mul_sub_two_mul_finsum_le`, `Set.abs_finsum_div_natCount_sub_half_le`,
  `Set.abs_finsum_div_natCount_sub_half_le_of_disjoint`
- Definitions of `f = 1_{A ∩ [0, x]}`, `f̃(n) = f(x - n)`, and `D = h - f̃ * g` (lines 202–213):
  `Set.truncIndicator`, `Set.reflTruncIndicator`, `Set.convDiscrepancy`
- Estimate `(f̃ * g)(n) ≤ d(n - x)` (lines 215–219):
  `Set.cauchyConv_reflTruncIndicator_le_signedDiffRepCount`
- `\label{eq:D-negative}` (lines 223–228): `Set.summable_max_neg_convDiscrepancy`,
  `Set.tsum_max_neg_convDiscrepancy_le`, `Set.sum_max_neg_convDiscrepancy_le`
- `\label{eq:convolution}` (lines 230–239):
  `Set.cauchyConv_truncIndicator_convDiscrepancy_eq`
- Vanishing `(f * D)(n) = 0` for `x + n₀ ≤ n ≤ 2x` (lines 240–243):
  `Set.cauchyConv_truncIndicator_convDiscrepancy_eq_zero`
- `\label{boundD+}` and `L¹` bound `∑_{n = 0}^x |D(n)| ≤ A(x) K + n₀ + K` (lines 244–278; note
  minor clerical slips in intermediate proof prose on line 244 writing `D_+(n - x_0)` for
  `D_+(n - x)` and on line 260 writing `D(n)` without absolute-value bars in
  `A(x) ∑_{n = 0}^x |D(n)|`): `Set.sum_Icc_max_convDiscrepancy_le`,
  `Set.sum_abs_convDiscrepancy_le`
- First-moment identity `∑_{n = 0}^x ((f - f̃) * h)(n) = A(x) x - 2 ∑_{u ∈ A'} u` (lines 280–285):
  `Set.sum_cauchyConv_truncIndicator_sub_refl_eq`

-/

@[expose] public section

namespace Papers.arxiv_2609_13900

open Set

/-! ### 1. Truncated indicator, reflected indicator, and convolution discrepancy -/

section ConvolutionCarriers

/-- Integer-valued indicator of `A ∩ [0, x]`, sending `n` to `1` if `n ∈ A ∧ n ≤ x` and `0`
otherwise. -/
noncomputable def truncIndicator (A : Set ℕ) (x n : ℕ) : ℤ :=
  Set.indicator (A ∩ Set.Iic x) (fun _ ↦ (1 : ℤ)) n

/-- Definitional unfolding of `truncIndicator`. -/
theorem truncIndicator_def (A : Set ℕ) (x n : ℕ) :
    truncIndicator A x n = Set.indicator (A ∩ Set.Iic x) (fun _ ↦ (1 : ℤ)) n := rfl

/-- `truncIndicator A x n` evaluates to `1` when `n ∈ A` and `n ≤ x`. -/
@[simp, grind =]
theorem truncIndicator_of_mem {A : Set ℕ} {x n : ℕ} (ha : n ∈ A) (hle : n ≤ x) :
    truncIndicator A x n = 1 := by
  simp [truncIndicator_def, ha, hle]

/-- `truncIndicator A x n` evaluates to `0` when `n ∉ A ∩ Set.Iic x`. -/
@[simp, grind =]
theorem truncIndicator_of_notMem {A : Set ℕ} {x n : ℕ} (hn : n ∉ A ∩ Set.Iic x) :
    truncIndicator A x n = 0 := by
  rw [truncIndicator_def, Set.indicator_of_notMem hn]

private lemma truncIndicator_of_gt (A : Set ℕ) {x n : ℕ} (hgt : x < n) :
    truncIndicator A x n = 0 :=
  truncIndicator_of_notMem fun ⟨_, hle⟩ ↦ (Nat.not_le_of_gt hgt) hle

private lemma truncIndicator_nonneg (A : Set ℕ) (x n : ℕ) : 0 ≤ truncIndicator A x n := by
  classical
  rw [truncIndicator_def, Set.indicator_apply]
  split_ifs <;> omega

private lemma sum_range_truncIndicator_eq_natCount (A : Set ℕ) (x : ℕ) :
    (∑ u ∈ Finset.range (x + 1), truncIndicator A x u) = (A.natCount x : ℤ) := by
  classical
  rw [natCount_eq_sum_indicator, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  rw [truncIndicator_def, Set.indicator_apply]
  by_cases huA : u ∈ A
  · have hmem : u ∈ A ∩ Set.Iic x := ⟨huA, Nat.lt_succ_iff.mp hu⟩
    simp [huA, hmem]
  · have hnot : u ∉ A ∩ Set.Iic x := fun h ↦ huA h.1
    simp [huA, hnot]

/-- Reflected truncated indicator `f̃(n) = f(x - n)` for `n ≤ x`, extended by `0` for `n > x`. -/
noncomputable def reflTruncIndicator (A : Set ℕ) (x n : ℕ) : ℤ :=
  if n ≤ x then truncIndicator A x (x - n) else 0

/-- Definitional unfolding of `reflTruncIndicator`. -/
theorem reflTruncIndicator_def (A : Set ℕ) (x n : ℕ) :
    reflTruncIndicator A x n = if n ≤ x then truncIndicator A x (x - n) else 0 := rfl

/-- `reflTruncIndicator A x n` vanishes for `n > x`. -/
@[simp, grind =]
theorem reflTruncIndicator_of_gt (A : Set ℕ) {x n : ℕ} (h : x < n) :
    reflTruncIndicator A x n = 0 := by
  simp [reflTruncIndicator_def, Nat.not_le_of_gt h]

private lemma reflTruncIndicator_nonneg (A : Set ℕ) (x n : ℕ) : 0 ≤ reflTruncIndicator A x n := by
  rw [reflTruncIndicator_def]
  split_ifs
  · exact truncIndicator_nonneg A x (x - n)
  · exact le_rfl

private lemma sum_range_reflTruncIndicator_eq_natCount (A : Set ℕ) (x : ℕ) :
    (∑ u ∈ Finset.range (x + 1), reflTruncIndicator A x u) = (A.natCount x : ℤ) := by
  have h1 : (∑ u ∈ Finset.range (x + 1), reflTruncIndicator A x u) =
      ∑ u ∈ Finset.range (x + 1), truncIndicator A x (x + 1 - 1 - u) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    simp [reflTruncIndicator_def, Nat.lt_succ_iff.mp hu]
  rw [h1, Finset.sum_range_reflect, sum_range_truncIndicator_eq_natCount]

/-- Convolution discrepancy sequence `D(n) = 1 - (f̃ * 1_B)(n)` associated to `A ∩ [0, x]` and
`B`. -/
noncomputable def convDiscrepancy (A B : Set ℕ) (x n : ℕ) : ℤ :=
  1 - TauCeti.cauchyConv (reflTruncIndicator A x) (Set.indicator B (fun _ ↦ (1 : ℤ))) n

/-- Definitional unfolding of `convDiscrepancy`. -/
theorem convDiscrepancy_def (A B : Set ℕ) (x n : ℕ) :
    convDiscrepancy A B x n =
      1 - TauCeti.cauchyConv (reflTruncIndicator A x) (Set.indicator B (fun _ ↦ (1 : ℤ))) n := rfl

/-! ### 2. Difference-count bound and negative-part summability -/

/-- Under eventual sum-representation uniqueness `A.sumRepCount B m = 1` for `m ≥ n₀`, the Cauchy
convolution `(f̃ * 1_B)(n)` is at most the signed difference count
`signedDiffRepCount A B ((n : ℤ) - (x : ℤ))`. -/
theorem cauchyConv_reflTruncIndicator_le_signedDiffRepCount {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (x n : ℕ) :
    TauCeti.cauchyConv (reflTruncIndicator A x) (Set.indicator B (fun _ ↦ (1 : ℤ))) n ≤
      (signedDiffRepCount A B ((n : ℤ) - (x : ℤ)) : ℤ) := by
  classical
  let F : Finset ℕ := (Finset.range (n + 1)).filter fun u ↦ u ≤ x ∧ x - u ∈ A ∧ n - u ∈ B
  have hconv : TauCeti.cauchyConv (reflTruncIndicator A x)
      (Set.indicator B (fun _ ↦ (1 : ℤ))) n = (F.card : ℤ) := by
    rw [TauCeti.cauchyConv_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [reflTruncIndicator_def]
    by_cases hux : u ≤ x
    · by_cases ha : x - u ∈ A <;> by_cases hb : n - u ∈ B <;> simp [hux, ha, hb, Nat.sub_le x u]
    · simp [hux]
  rw [hconv, signedDiffRepCount_def]
  have hfin := finite_signedDiffRepSet_of_eventually_sumRepCount_eq_one huniq ((n : ℤ) - (x : ℤ))
  let φ : ℕ → ℕ × ℕ := fun u ↦ (x - u, n - u)
  have hinj : Set.InjOn φ (F : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ hφ
    simp only [F, Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    have h1 := congrArg Prod.fst hφ
    dsimp only [φ] at h1
    omega
  have hsub : ((F.image φ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ (p.2 : ℤ) - (p.1 : ℤ) = (n : ℤ) - (x : ℤ)} := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    simp only [F, Finset.mem_filter, Finset.mem_range] at hu
    dsimp only [φ]
    exact ⟨hu.2.2.1, hu.2.2.2, by omega⟩
  have hcard : F.card ≤
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ (p.2 : ℤ) - (p.1 : ℤ) = (n : ℤ) - (x : ℤ)}.ncard := by
    calc F.card
        = (F.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ = ((F.image φ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard hsub hfin
  exact_mod_cast hcard

private lemma max_neg_convDiscrepancy_le_sub_one {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (x n : ℕ) :
    max (- convDiscrepancy A B x n) 0 ≤
      ((signedDiffRepCount A B ((n : ℤ) - (x : ℤ)) - 1 : ℕ) : ℤ) := by
  have hle := cauchyConv_reflTruncIndicator_le_signedDiffRepCount huniq x n
  rw [convDiscrepancy_def]
  omega

private lemma max_neg_convDiscrepancy_eq_zero_of_ge {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) {x n : ℕ} (hn : x + n₀ ≤ n) :
    max (- convDiscrepancy A B x n) 0 = 0 := by
  have h1 := max_neg_convDiscrepancy_le_sub_one huniq x n
  have habs : (n₀ : ℤ) ≤ |(n : ℤ) - (x : ℤ)| := by
    rw [abs_of_nonneg (by omega)]; omega
  have h2 := signedDiffRepCount_le_one_of_le_abs huniq habs
  have h0 : 0 ≤ max (- convDiscrepancy A B x n) 0 := le_max_right _ _
  omega

/-- Under eventual sum-representation uniqueness `A.sumRepCount B m = 1` for `m ≥ n₀`, the negative
part `n ↦ max (- convDiscrepancy A B x n) 0` has finite support and is summable. -/
theorem summable_max_neg_convDiscrepancy {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (x : ℕ) :
    Summable (fun n : ℕ ↦ max (- convDiscrepancy A B x n) 0) :=
  summable_of_ne_finset_zero (s := Finset.range (x + n₀)) fun _ hn ↦
    max_neg_convDiscrepancy_eq_zero_of_ge huniq (by rw [Finset.mem_range] at hn; omega)

/-- Under eventual sum-representation uniqueness `A.sumRepCount B m = 1` for `m ≥ n₀`, every finite
partial sum of `max (- convDiscrepancy A B x n) 0` is at most `(signedDiffExcessSum A B : ℤ)`. -/
theorem sum_max_neg_convDiscrepancy_le {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (x N : ℕ) :
    (∑ n ∈ Finset.range N, max (- convDiscrepancy A B x n) 0) ≤
      (signedDiffExcessSum A B : ℤ) := by
  let emb : ℕ ↪ ℤ := ⟨fun n ↦ (n : ℤ) - (x : ℤ), fun a b h ↦ by dsimp only at h; omega⟩
  calc (∑ n ∈ Finset.range N, max (- convDiscrepancy A B x n) 0)
      ≤ ∑ n ∈ Finset.range N, ((signedDiffRepCount A B ((n : ℤ) - (x : ℤ)) - 1 : ℕ) : ℤ) :=
        Finset.sum_le_sum fun n _ ↦ max_neg_convDiscrepancy_le_sub_one huniq x n
    _ = ((∑ n ∈ Finset.range N, (signedDiffRepCount A B (emb n) - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; rfl
    _ = ((∑ t ∈ (Finset.range N).map emb, (signedDiffRepCount A B t - 1) : ℕ) : ℤ) := by
        rw [Finset.sum_map]
    _ ≤ (signedDiffExcessSum A B : ℤ) := by
        exact_mod_cast sum_signedDiffRepCount_sub_one_le huniq ((Finset.range N).map emb)

/-- Under eventual sum-representation uniqueness `A.sumRepCount B m = 1` for `m ≥ n₀`, the series
`∑' n : ℕ, max (- convDiscrepancy A B x n) 0` is at most `(signedDiffExcessSum A B : ℤ)`. -/
theorem tsum_max_neg_convDiscrepancy_le {A B : Set ℕ} {n₀ : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (x : ℕ) :
    (∑' n : ℕ, max (- convDiscrepancy A B x n) 0) ≤ (signedDiffExcessSum A B : ℤ) := by
  rw [tsum_eq_sum (s := Finset.range (x + n₀)) fun _ hn ↦
      max_neg_convDiscrepancy_eq_zero_of_ge huniq (by rw [Finset.mem_range] at hn; omega)]
  exact sum_max_neg_convDiscrepancy_le huniq x (x + n₀)

/-! ### 3. Convolution identity, vanishing on `[x + n₀, 2x]`, and `L¹` bounds on `D` -/

private lemma cauchyConv_truncIndicator_eq_one_add_repDefect {A B : Set ℕ} {x m : ℕ}
    (hdisj : A ∩ Set.Ioc x (2 * x) = ∅) (hm : m ≤ 2 * x) :
    TauCeti.cauchyConv (truncIndicator A x) (Set.indicator B (fun _ ↦ (1 : ℤ))) m =
      1 + A.repDefect B m := by
  classical
  have hleft : TauCeti.cauchyConv (truncIndicator A x) (Set.indicator B (fun _ ↦ (1 : ℤ))) m =
      TauCeti.cauchyConv (fun k ↦ if k ∈ A then (1 : ℤ) else 0)
        (fun k ↦ if k ∈ B then (1 : ℤ) else 0) m := by
    refine (TauCeti.cauchyConv_congr_left ?_).trans (TauCeti.cauchyConv_congr_right ?_)
    · intro j hj
      by_cases hjx : j ≤ x
      · by_cases hjA : j ∈ A <;> simp [hjA, hjx]
      · have hjnotA : j ∉ A := fun hjA ↦ by
          have hmem : j ∈ A ∩ Set.Ioc x (2 * x) := ⟨hjA, Nat.lt_of_not_ge hjx, hj.trans hm⟩
          rw [hdisj] at hmem
          exact hmem
        simp [hjnotA]
    · intro k _
      exact Set.indicator_apply B (fun _ ↦ (1 : ℤ)) k
  rw [hleft, ← sumRepCount_cast_eq_cauchyConv_int, repDefect_def]
  ring

/-- When `A ∩ (x, 2x] = ∅`, for every `n ≤ 2 * x` the Cauchy convolution `(f * D)(n)` decomposes as
`((f - f̃) * 1)(n) - (f̃ * δ)(n)`. -/
theorem cauchyConv_truncIndicator_convDiscrepancy_eq {A B : Set ℕ} {x n : ℕ}
    (hdisj : A ∩ Set.Ioc x (2 * x) = ∅) (hn : n ≤ 2 * x) :
    TauCeti.cauchyConv (truncIndicator A x) (convDiscrepancy A B x) n =
      TauCeti.cauchyConv (truncIndicator A x - reflTruncIndicator A x) (fun _ ↦ (1 : ℤ)) n -
        TauCeti.cauchyConv (reflTruncIndicator A x) (A.repDefect B) n := by
  let f : ℕ → ℤ := truncIndicator A x
  let ft : ℕ → ℤ := reflTruncIndicator A x
  let g : ℕ → ℤ := Set.indicator B (fun _ ↦ (1 : ℤ))
  let h : ℕ → ℤ := fun _ ↦ (1 : ℤ)
  have hD : convDiscrepancy A B x = h - TauCeti.cauchyConv ft g :=
    funext fun k ↦ convDiscrepancy_def A B x k
  have hsubR : TauCeti.cauchyConv f (h - TauCeti.cauchyConv ft g) n =
      TauCeti.cauchyConv f h n - TauCeti.cauchyConv f (TauCeti.cauchyConv ft g) n :=
    congrFun (TauCeti.cauchyConv_sub_right f h (TauCeti.cauchyConv ft g)) n
  have hswap : TauCeti.cauchyConv f (TauCeti.cauchyConv ft g) n =
      TauCeti.cauchyConv ft (TauCeti.cauchyConv f g) n := by
    rw [← TauCeti.cauchyConv_assoc, TauCeti.cauchyConv_comm f ft, TauCeti.cauchyConv_assoc]
  have hfg : TauCeti.cauchyConv ft (TauCeti.cauchyConv f g) n =
      TauCeti.cauchyConv ft (h + A.repDefect B) n :=
    TauCeti.cauchyConv_congr_right fun m hm ↦
      cauchyConv_truncIndicator_eq_one_add_repDefect hdisj (hm.trans hn)
  have haddR : TauCeti.cauchyConv ft (h + A.repDefect B) n =
      TauCeti.cauchyConv ft h n + TauCeti.cauchyConv ft (A.repDefect B) n :=
    congrFun (TauCeti.cauchyConv_add_right ft h (A.repDefect B)) n
  have hsubL : TauCeti.cauchyConv (f - ft) h n =
      TauCeti.cauchyConv f h n - TauCeti.cauchyConv ft h n :=
    congrFun (TauCeti.cauchyConv_sub_left f ft h) n
  dsimp only [f, ft, h] at hsubL haddR hfg hswap hsubR hD
  rw [hD, hsubR, hswap, hfg, haddR, hsubL]
  ring

/-- Under eventual sum-representation uniqueness `A.sumRepCount B m = 1` for `m ≥ n₀` and gap
condition `A ∩ (x, 2x] = ∅`, the convolution `(f * D)(n)` vanishes on the interval
`x + n₀ ≤ n ≤ 2 * x`. -/
theorem cauchyConv_truncIndicator_convDiscrepancy_eq_zero {A B : Set ℕ} {n₀ x n : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (hdisj : A ∩ Set.Ioc x (2 * x) = ∅)
    (hlo : x + n₀ ≤ n) (hhi : n ≤ 2 * x) :
    TauCeti.cauchyConv (truncIndicator A x) (convDiscrepancy A B x) n = 0 := by
  rw [cauchyConv_truncIndicator_convDiscrepancy_eq hdisj hhi]
  have hfh : TauCeti.cauchyConv (truncIndicator A x) (fun _ ↦ (1 : ℤ)) n = (A.natCount x : ℤ) := by
    rw [TauCeti.cauchyConv_const_one_right, ← sum_range_truncIndicator_eq_natCount]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu ↦ ?_).symm
    exact truncIndicator_of_gt A (by rw [Finset.mem_range] at hu; omega)
  have hfth :
      TauCeti.cauchyConv (reflTruncIndicator A x) (fun _ ↦ (1 : ℤ)) n = (A.natCount x : ℤ) := by
    rw [TauCeti.cauchyConv_const_one_right, ← sum_range_reflTruncIndicator_eq_natCount]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu ↦ ?_).symm
    exact reflTruncIndicator_of_gt A (by rw [Finset.mem_range] at hu; omega)
  have h1 :
      TauCeti.cauchyConv (truncIndicator A x - reflTruncIndicator A x) (fun _ ↦ (1 : ℤ)) n = 0 := by
    rw [congrFun (TauCeti.cauchyConv_sub_left _ _ _) n, Pi.sub_apply, hfh, hfth, sub_self]
  have h2 : TauCeti.cauchyConv (reflTruncIndicator A x) (A.repDefect B) n = 0 :=
    TauCeti.cauchyConv_eq_zero_of_support_le (M := x) (N := n₀)
      (fun _ hj ↦ reflTruncIndicator_of_gt A hj)
      (fun k hk ↦ by rw [repDefect_def, huniq k hk]; ring)
      hlo
  rw [h1, h2, sub_zero]

private lemma sum_cauchyConv_nonneg_le_mul {w v : ℕ → ℤ} {x : ℕ} (M : ℕ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_supp : ∀ a > x, w a = 0) (hv_nonneg : ∀ u, 0 ≤ v u) :
    (∑ n ∈ Finset.range (M + 1), TauCeti.cauchyConv w v n) ≤
      (∑ a ∈ Finset.range (x + 1), w a) * (∑ u ∈ Finset.range (M + 1), v u) := by
  have hexpand : (∑ n ∈ Finset.range (M + 1), TauCeti.cauchyConv w v n) =
      ∑ n ∈ Finset.range (M + 1), ∑ u ∈ Finset.range (M + 1),
        if u ≤ n then v u * w (n - u) else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [TauCeti.cauchyConv_comm w v, TauCeti.cauchyConv_def]
    refine (Finset.sum_congr rfl (g := fun u ↦ if u ≤ n then v u * w (n - u) else 0)
      fun u hu ↦ ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu ↦ ?_)
    · rw [Finset.mem_range] at hu
      simp [Nat.lt_succ_iff.mp hu]
    · rw [Finset.mem_range] at hu
      have hnot : ¬ u ≤ n := by omega
      simp [hnot]
  rw [hexpand, Finset.sum_comm]
  have hinner : ∀ u ∈ Finset.range (M + 1),
      (∑ n ∈ Finset.range (M + 1), if u ≤ n then v u * w (n - u) else 0) ≤
        v u * (∑ a ∈ Finset.range (x + 1), w a) := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hfactor : (∑ n ∈ Finset.range (M + 1), if u ≤ n then v u * w (n - u) else 0) =
        v u * (∑ n ∈ Finset.range (M + 1), if u ≤ n then w (n - u) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    have hshift : (∑ n ∈ Finset.range (M + 1), if u ≤ n then w (n - u) else 0) =
        ∑ a ∈ Finset.range (M - u + 1), w a := by
      have hsplit := Finset.sum_range_add (fun n ↦ if u ≤ n then w (n - u) else 0) u (M + 1 - u)
      rw [show u + (M + 1 - u) = M + 1 by omega] at hsplit
      have hhead : (∑ n ∈ Finset.range u, if u ≤ n then w (n - u) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          simp [Nat.not_le_of_gt (Finset.mem_range.mp hn)]
      rw [hsplit, hhead, zero_add, show M + 1 - u = M - u + 1 by omega]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Nat.le_add_right u a]
    have hcap : (∑ a ∈ Finset.range (M - u + 1), w a) ≤ ∑ a ∈ Finset.range (x + 1), w a := by
      by_cases hle : M - u ≤ x
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun a _ _ ↦ hw_nonneg a
      · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha ↦ ?_).symm.le
        rw [Finset.mem_range] at ha
        exact hw_supp a (by omega)
    rw [hfactor, hshift]
    exact mul_le_mul_of_nonneg_left hcap (hv_nonneg u)
  calc (∑ u ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1),
          if u ≤ n then v u * w (n - u) else 0)
      ≤ ∑ u ∈ Finset.range (M + 1), v u * (∑ a ∈ Finset.range (x + 1), w a) :=
        Finset.sum_le_sum hinner
    _ = (∑ u ∈ Finset.range (M + 1), v u) * (∑ a ∈ Finset.range (x + 1), w a) := by
        rw [← Finset.sum_mul]
    _ = (∑ a ∈ Finset.range (x + 1), w a) * (∑ u ∈ Finset.range (M + 1), v u) := mul_comm _ _

private lemma sum_abs_cauchyConv_le_mul {w z : ℕ → ℤ} {x : ℕ} (M : ℕ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_supp : ∀ a > x, w a = 0) :
    (∑ n ∈ Finset.range (M + 1), |TauCeti.cauchyConv w z n|) ≤
      (∑ a ∈ Finset.range (x + 1), w a) * (∑ u ∈ Finset.range (M + 1), |z u|) := by
  have hpt : ∀ n, |TauCeti.cauchyConv w z n| ≤ TauCeti.cauchyConv w (fun u ↦ |z u|) n := fun n ↦ by
    rw [TauCeti.cauchyConv_def, TauCeti.cauchyConv_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hw_nonneg j)]
  exact (Finset.sum_le_sum fun n _ ↦ hpt n).trans
    (sum_cauchyConv_nonneg_le_mul M hw_nonneg hw_supp fun u ↦ abs_nonneg (z u))

/-- Under eventual sum-representation uniqueness `A.sumRepCount B m = 1` for `m ≥ n₀`, membership
`x ∈ A`, and gap condition `A ∩ (x, 2x] = ∅`, the positive part of `D` satisfies
`∑_{n = n₀}^x max(D(n), 0) ≤ A(x) K`. -/
theorem sum_Icc_max_convDiscrepancy_le {A B : Set ℕ} {n₀ x : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (hxA : x ∈ A)
    (hdisj : A ∩ Set.Ioc x (2 * x) = ∅) :
    (∑ n ∈ Finset.Icc n₀ x, max (convDiscrepancy A B x n) 0) ≤
      (A.natCount x * signedDiffExcessSum A B : ℤ) := by
  let Dpos : ℕ → ℤ := fun k ↦ max (convDiscrepancy A B x k) 0
  let Dneg : ℕ → ℤ := fun k ↦ max (- convDiscrepancy A B x k) 0
  have hD_decomp : convDiscrepancy A B x = Dpos - Dneg := funext fun k ↦ by
    dsimp only [Dpos, Dneg, Pi.sub_apply]; omega
  have hpt : ∀ t ∈ Finset.Icc n₀ x,
      Dpos t ≤ TauCeti.cauchyConv (truncIndicator A x) Dneg (x + t) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hzero := cauchyConv_truncIndicator_convDiscrepancy_eq_zero huniq hdisj
      (n := x + t) (by omega) (by omega)
    rw [hD_decomp, congrFun (TauCeti.cauchyConv_sub_right _ _ _) (x + t)] at hzero
    have heq : TauCeti.cauchyConv (truncIndicator A x) Dpos (x + t) =
        TauCeti.cauchyConv (truncIndicator A x) Dneg (x + t) := sub_eq_zero.mp hzero
    rw [← heq, TauCeti.cauchyConv_def]
    have hmem : x ∈ Finset.range (x + t + 1) := Finset.mem_range.mpr (by omega)
    have hterm : truncIndicator A x x * Dpos (x + t - x) = Dpos t := by
      rw [truncIndicator_of_mem hxA le_rfl, one_mul, Nat.add_sub_cancel_left]
    rw [← hterm]
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (truncIndicator_nonneg A x j) (le_max_right _ _)) hmem
  let emb : ℕ ↪ ℕ := ⟨fun t ↦ x + t, fun _ _ h ↦ by dsimp only at h; omega⟩
  have hconv_nonneg : ∀ m, 0 ≤ TauCeti.cauchyConv (truncIndicator A x) Dneg m := fun m ↦ by
    rw [TauCeti.cauchyConv_def]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (truncIndicator_nonneg A x j) (le_max_right _ _)
  calc (∑ t ∈ Finset.Icc n₀ x, Dpos t)
      ≤ ∑ t ∈ Finset.Icc n₀ x, TauCeti.cauchyConv (truncIndicator A x) Dneg (emb t) :=
        Finset.sum_le_sum hpt
    _ = ∑ m ∈ (Finset.Icc n₀ x).map emb, TauCeti.cauchyConv (truncIndicator A x) Dneg m :=
        (Finset.sum_map _ _ _).symm
    _ ≤ ∑ m ∈ Finset.range (2 * x + 1), TauCeti.cauchyConv (truncIndicator A x) Dneg m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦ hconv_nonneg m
        intro m hm
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hm
        rw [Finset.mem_Icc] at ht
        rw [Finset.mem_range]
        change x + t < 2 * x + 1
        omega
    _ ≤ (∑ a ∈ Finset.range (x + 1), truncIndicator A x a) *
          (∑ u ∈ Finset.range (2 * x + 1), Dneg u) :=
        sum_cauchyConv_nonneg_le_mul (2 * x) (truncIndicator_nonneg A x)
          (fun _ ha ↦ truncIndicator_of_gt A ha) (fun _ ↦ le_max_right _ _)
    _ = (A.natCount x : ℤ) * (∑ u ∈ Finset.range (2 * x + 1), Dneg u) := by
        rw [sum_range_truncIndicator_eq_natCount]
    _ ≤ (A.natCount x : ℤ) * (signedDiffExcessSum A B : ℤ) :=
        mul_le_mul_of_nonneg_left (sum_max_neg_convDiscrepancy_le huniq x (2 * x + 1))
          (Nat.cast_nonneg _)
    _ = (A.natCount x * signedDiffExcessSum A B : ℤ) := rfl

/-- Under eventual sum-representation uniqueness `A.sumRepCount B m = 1` for `m ≥ n₀`, `x ∈ A`,
`n₀ < x`, and `A ∩ (x, 2x] = ∅`, the `L¹` norm of `D` on `[0, x]` satisfies
`∑_{n = 0}^x |D(n)| ≤ A(x) K + n₀ + K`. -/
theorem sum_abs_convDiscrepancy_le {A B : Set ℕ} {n₀ x : ℕ}
    (huniq : ∀ m ≥ n₀, A.sumRepCount B m = 1) (hxA : x ∈ A) (hxn₀ : n₀ < x)
    (hdisj : A ∩ Set.Ioc x (2 * x) = ∅) :
    (∑ n ∈ Finset.range (x + 1), |convDiscrepancy A B x n|) ≤
      ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B : ℕ) : ℤ) := by
  let Dpos : ℕ → ℤ := fun k ↦ max (convDiscrepancy A B x k) 0
  let Dneg : ℕ → ℤ := fun k ↦ max (- convDiscrepancy A B x k) 0
  have habs : ∀ n, |convDiscrepancy A B x n| = Dpos n + Dneg n := fun n ↦ by
    dsimp only [Dpos, Dneg]
    rcases le_total 0 (convDiscrepancy A B x n) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  simp_rw [habs]
  rw [Finset.sum_add_distrib]
  have hpart : Finset.range (x + 1) = Finset.range n₀ ∪ Finset.Icc n₀ x := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_part : Disjoint (Finset.range n₀) (Finset.Icc n₀ x) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Icc] at hk2
    omega
  have hpos_split : (∑ n ∈ Finset.range (x + 1), Dpos n) =
      (∑ n ∈ Finset.range n₀, Dpos n) + (∑ n ∈ Finset.Icc n₀ x, Dpos n) := by
    rw [hpart, Finset.sum_union hdisj_part]
  have hpos_le_one : ∀ n, Dpos n ≤ 1 := fun n ↦ by
    dsimp only [Dpos]
    rw [convDiscrepancy_def]
    have hnn : 0 ≤
        TauCeti.cauchyConv (reflTruncIndicator A x) (Set.indicator B (fun _ ↦ (1 : ℤ))) n := by
      rw [TauCeti.cauchyConv_def]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (reflTruncIndicator_nonneg A x j) ?_
      classical
      rw [Set.indicator_apply]
      split_ifs <;> omega
    omega
  have hhead : (∑ n ∈ Finset.range n₀, Dpos n) ≤ (n₀ : ℤ) := by
    calc (∑ n ∈ Finset.range n₀, Dpos n)
        ≤ ∑ _n ∈ Finset.range n₀, (1 : ℤ) := Finset.sum_le_sum fun n _ ↦ hpos_le_one n
      _ = (n₀ : ℤ) := by simp
  have htail := sum_Icc_max_convDiscrepancy_le huniq hxA hdisj
  have hneg := sum_max_neg_convDiscrepancy_le huniq x (x + 1)
  rw [hpos_split]
  push_cast
  linarith

/-! ### 4. First-moment identity and Lemma 3.1 (`\label{lemmaasymp}`) -/

/-- First-moment convolution identity:
`∑_{n = 0}^x ((f - f̃) * 1)(n) = A(x) x - 2 ∑_{u ∈ A ∩ [0, x]} u`. -/
theorem sum_cauchyConv_truncIndicator_sub_refl_eq (A : Set ℕ) (x : ℕ) :
    (∑ n ∈ Finset.range (x + 1),
        TauCeti.cauchyConv (truncIndicator A x - reflTruncIndicator A x) (fun _ ↦ (1 : ℤ)) n) =
      ((A.natCount x * x : ℕ) : ℤ) - 2 * (∑ᶠ u ∈ A ∩ Set.Iic x, (u : ℤ)) := by
  classical
  let FA : Finset ℕ := (Finset.Iic x).filter (· ∈ A)
  have hFA_coe : (FA : Set ℕ) = A ∩ Set.Iic x := by ext u; simp [FA, and_comm]
  have hcard : (FA.card : ℤ) = (A.natCount x : ℤ) := by
    rw [natCount_eq_card_filter]
  have hfinsum : (∑ᶠ u ∈ A ∩ Set.Iic x, (u : ℤ)) = ∑ u ∈ FA, (u : ℤ) := by
    rw [← hFA_coe, finsum_mem_coe_finset]
  have hweight : ∀ w : ℕ → ℤ,
      (∑ n ∈ Finset.range (x + 1), ∑ u ∈ Finset.range (n + 1), w u) =
        ∑ u ∈ Finset.range (x + 1), w u * ((x : ℤ) - (u : ℤ) + 1) := fun w ↦ by
    have hexp : (∑ n ∈ Finset.range (x + 1), ∑ u ∈ Finset.range (n + 1), w u) =
        ∑ n ∈ Finset.range (x + 1), ∑ u ∈ Finset.range (x + 1), if u ≤ n then w u else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      refine (Finset.sum_congr rfl (g := fun u ↦ if u ≤ n then w u else 0)
        fun u hu ↦ ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu ↦ ?_)
      · rw [Finset.mem_range] at hu; simp [Nat.lt_succ_iff.mp hu]
      · rw [Finset.mem_range] at hu
        have hnot : ¬ u ≤ n := by omega
        simp [hnot]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hcnt : (∑ n ∈ Finset.range (x + 1), if u ≤ n then w u else 0) =
        w u * (((Finset.range (x + 1)).filter (u ≤ ·)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp
    have hfilt : (Finset.range (x + 1)).filter (u ≤ ·) = Finset.Ico u (x + 1) := by
      ext n; simp [and_comm]
    rw [hcnt, hfilt, Nat.card_Ico]
    have hsub : ((x + 1 - u : ℕ) : ℤ) = (x : ℤ) - (u : ℤ) + 1 := by omega
    rw [hsub]
  have hsum_split :
      (∑ n ∈ Finset.range (x + 1),
          TauCeti.cauchyConv (truncIndicator A x - reflTruncIndicator A x) (fun _ ↦ (1 : ℤ)) n) =
        (∑ n ∈ Finset.range (x + 1), ∑ u ∈ Finset.range (n + 1), truncIndicator A x u) -
          (∑ n ∈ Finset.range (x + 1), ∑ u ∈ Finset.range (n + 1), reflTruncIndicator A x u) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [congrFun (TauCeti.cauchyConv_sub_left _ _ _) n, Pi.sub_apply,
      TauCeti.cauchyConv_const_one_right, TauCeti.cauchyConv_const_one_right]
  have h1 : (∑ u ∈ Finset.range (x + 1), truncIndicator A x u * ((x : ℤ) - (u : ℤ) + 1)) =
      ∑ u ∈ FA, ((x : ℤ) - (u : ℤ) + 1) := by
    have hFA_eq : FA = (Finset.range (x + 1)).filter (· ∈ A) := by
      ext u; simp [FA]
    rw [hFA_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    by_cases huA : u ∈ A <;> simp [huA, Nat.lt_succ_iff.mp hu]
  have h2 : (∑ v ∈ Finset.range (x + 1), reflTruncIndicator A x v * ((x : ℤ) - (v : ℤ) + 1)) =
      ∑ u ∈ FA, ((u : ℤ) + 1) := by
    have hrefl : (∑ v ∈ Finset.range (x + 1), reflTruncIndicator A x v * ((x : ℤ) - (v : ℤ) + 1)) =
        ∑ v ∈ Finset.range (x + 1),
          truncIndicator A x (x + 1 - 1 - v) * (((x + 1 - 1 - v : ℕ) : ℤ) + 1) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_range] at hv
      have hcast : (x : ℤ) - (v : ℤ) + 1 = ((x - v : ℕ) : ℤ) + 1 := by omega
      simp [reflTruncIndicator_def, Nat.lt_succ_iff.mp hv, hcast]
    rw [hrefl]
    have hr := Finset.sum_range_reflect
      (fun u ↦ truncIndicator A x u * ((u : ℤ) + 1)) (x + 1)
    rw [hr]
    have hFA_eq : FA = (Finset.range (x + 1)).filter (· ∈ A) := by
      ext u; simp [FA]
    rw [hFA_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    by_cases huA : u ∈ A <;> simp [huA, Nat.lt_succ_iff.mp hu]
  rw [hsum_split, hweight, hweight, h1, h2, ← Finset.sum_sub_distrib]
  have hdiff : (∑ u ∈ FA, (((x : ℤ) - (u : ℤ) + 1) - ((u : ℤ) + 1))) =
      (FA.card : ℤ) * (x : ℤ) - 2 * (∑ u ∈ FA, (u : ℤ)) := by
    have hlin : (∑ u ∈ FA, (((x : ℤ) - (u : ℤ) + 1) - ((u : ℤ) + 1))) =
        (∑ _u ∈ FA, (x : ℤ)) - ∑ u ∈ FA, 2 * (u : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hdiff, hcard, hfinsum]
  push_cast
  ring

/-- Integer form of the first-moment asymptotic estimate: under eventual sum-representation
uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, `x ∈ A`, `n₀ < x`, and `A ∩ (x, 2x] = ∅`,
`|A(x) x - 2 ∑_{a ∈ A ∩ [0, x]} a| ≤ A(x) (A(x) K + n₀ + K + E)`. -/
theorem abs_natCount_mul_sub_two_mul_finsum_le {A B : Set ℕ} {n₀ x : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (hxA : x ∈ A) (hxn₀ : n₀ < x)
    (hdisj : A ∩ Set.Ioc x (2 * x) = ∅) :
    |((A.natCount x * x : ℕ) : ℤ) - 2 * (∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℤ))| ≤
      (A.natCount x : ℤ) *
        ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
            A.repDefectError B n₀ : ℕ) : ℤ) := by
  have hmom : ((A.natCount x * x : ℕ) : ℤ) - 2 * (∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℤ)) =
      (∑ n ∈ Finset.range (x + 1),
          TauCeti.cauchyConv (truncIndicator A x) (convDiscrepancy A B x) n) +
        (∑ n ∈ Finset.range (x + 1),
          TauCeti.cauchyConv (reflTruncIndicator A x) (A.repDefect B) n) := by
    rw [← sum_cauchyConv_truncIndicator_sub_refl_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have hc := cauchyConv_truncIndicator_convDiscrepancy_eq (B := B) hdisj (n := n) (by omega)
    linarith
  have htri : |((A.natCount x * x : ℕ) : ℤ) - 2 * (∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℤ))| ≤
      (∑ n ∈ Finset.range (x + 1),
          |TauCeti.cauchyConv (truncIndicator A x) (convDiscrepancy A B x) n|) +
        (∑ n ∈ Finset.range (x + 1),
          |TauCeti.cauchyConv (reflTruncIndicator A x) (A.repDefect B) n|) := by
    rw [hmom]
    exact (abs_add_le _ _).trans
      (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  have hb1 : (∑ n ∈ Finset.range (x + 1),
        |TauCeti.cauchyConv (truncIndicator A x) (convDiscrepancy A B x) n|) ≤
      (A.natCount x : ℤ) *
        ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B : ℕ) : ℤ) := by
    calc (∑ n ∈ Finset.range (x + 1),
            |TauCeti.cauchyConv (truncIndicator A x) (convDiscrepancy A B x) n|)
        ≤ (∑ a ∈ Finset.range (x + 1), truncIndicator A x a) *
            (∑ u ∈ Finset.range (x + 1), |convDiscrepancy A B x u|) :=
          sum_abs_cauchyConv_le_mul x (truncIndicator_nonneg A x)
            (fun _ ha ↦ truncIndicator_of_gt A ha)
      _ = (A.natCount x : ℤ) * (∑ u ∈ Finset.range (x + 1), |convDiscrepancy A B x u|) := by
          rw [sum_range_truncIndicator_eq_natCount]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_convDiscrepancy_le huniq hxA hxn₀ hdisj)
          (Nat.cast_nonneg _)
  have hE : (∑ u ∈ Finset.range (x + 1), |A.repDefect B u|) = (A.repDefectError B n₀ : ℤ) := by
    have hsub : (∑ u ∈ Finset.range (x + 1), |A.repDefect B u|) =
        ∑ u ∈ Finset.range n₀, |A.repDefect B u| := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hu
      rw [repDefect_def, huniq u hu]
      simp
    rw [hsub, repDefectError_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (Int.natCast_natAbs _).symm
  have hb2 : (∑ n ∈ Finset.range (x + 1),
        |TauCeti.cauchyConv (reflTruncIndicator A x) (A.repDefect B) n|) ≤
      (A.natCount x : ℤ) * (A.repDefectError B n₀ : ℤ) := by
    calc (∑ n ∈ Finset.range (x + 1),
            |TauCeti.cauchyConv (reflTruncIndicator A x) (A.repDefect B) n|)
        ≤ (∑ a ∈ Finset.range (x + 1), reflTruncIndicator A x a) *
            (∑ u ∈ Finset.range (x + 1), |A.repDefect B u|) :=
          sum_abs_cauchyConv_le_mul x (reflTruncIndicator_nonneg A x)
            (fun _ ha ↦ reflTruncIndicator_of_gt A ha)
      _ = (A.natCount x : ℤ) * (A.repDefectError B n₀ : ℤ) := by
          rw [sum_range_reflTruncIndicator_eq_natCount, hE]
  calc |((A.natCount x * x : ℕ) : ℤ) - 2 * (∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℤ))|
      ≤ (A.natCount x : ℤ) *
          ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B : ℕ) : ℤ) +
          (A.natCount x : ℤ) * (A.repDefectError B n₀ : ℤ) :=
        htri.trans (add_le_add hb1 hb2)
    _ = _ := by push_cast; ring

/-- Real-valued first-moment asymptotic formula around `x / 2`: under eventual sum-representation
uniqueness `A.sumRepCount B n = 1` for `n ≥ n₀`, `x ∈ A`, `n₀ < x`, and `A ∩ (x, 2x] = ∅`,
`|(1 / A(x)) ∑_{a ∈ A ∩ [0, x]} a - x / 2| ≤ (A(x) K + n₀ + K + E) / 2`. -/
theorem abs_finsum_div_natCount_sub_half_le {A B : Set ℕ} {n₀ x : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (hxA : x ∈ A) (hxn₀ : n₀ < x)
    (hdisj : A ∩ Set.Ioc x (2 * x) = ∅) :
    |(1 / (A.natCount x : ℝ)) * (∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℝ)) - (x : ℝ) / 2| ≤
      ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
          A.repDefectError B n₀ : ℕ) : ℝ) / 2 := by
  classical
  have hpos : (0 : ℝ) < (A.natCount x : ℝ) :=
    Nat.cast_pos.mpr (natCount_pos_of_mem_le hxA le_rfl)
  let FA : Finset ℕ := (Finset.Iic x).filter (· ∈ A)
  have hFA_coe : (FA : Set ℕ) = A ∩ Set.Iic x := by ext a; simp [FA, and_comm]
  let S : ℤ := ∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℤ)
  have hfinsumR : (∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℝ)) = (S : ℝ) := by
    dsimp only [S]
    rw [← hFA_coe, finsum_mem_coe_finset, finsum_mem_coe_finset]
    push_cast
    rfl
  have hint : |((A.natCount x * x : ℕ) : ℤ) - 2 * S| ≤
      (A.natCount x : ℤ) *
        ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
            A.repDefectError B n₀ : ℕ) : ℤ) :=
    abs_natCount_mul_sub_two_mul_finsum_le huniq hxA hxn₀ hdisj
  have hreal0 := (Int.cast_le (R := ℝ)).mpr hint
  have hreal : |(A.natCount x : ℝ) * (x : ℝ) - 2 * (S : ℝ)| ≤
      (A.natCount x : ℝ) *
        ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
            A.repDefectError B n₀ : ℕ) : ℝ) := by
    push_cast at hreal0 ⊢
    exact hreal0
  rw [hfinsumR]
  have hrewrite :
      (1 / (A.natCount x : ℝ)) * (S : ℝ) - (x : ℝ) / 2 =
        (2 * (S : ℝ) - (A.natCount x : ℝ) * (x : ℝ)) / (2 * (A.natCount x : ℝ)) := by
    have hne : (A.natCount x : ℝ) ≠ 0 := hpos.ne'
    field_simp
  rw [hrewrite, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (A.natCount x : ℝ)),
    abs_sub_comm]
  calc |(A.natCount x : ℝ) * (x : ℝ) - 2 * (S : ℝ)| / (2 * (A.natCount x : ℝ))
      ≤ ((A.natCount x : ℝ) *
          ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
              A.repDefectError B n₀ : ℕ) : ℝ)) / (2 * (A.natCount x : ℝ)) :=
        div_le_div_of_nonneg_right hreal (by positivity)
    _ = ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
            A.repDefectError B n₀ : ℕ) : ℝ) / 2 := by
        have hne : (A.natCount x : ℝ) ≠ 0 := hpos.ne'
        field_simp

/-- Disjointness-hypothesis variant of `abs_finsum_div_natCount_sub_half_le` taking
`Disjoint A (Set.Ioc x (2 * x))`. -/
theorem abs_finsum_div_natCount_sub_half_le_of_disjoint {A B : Set ℕ} {n₀ x : ℕ}
    (huniq : ∀ n ≥ n₀, A.sumRepCount B n = 1) (hxA : x ∈ A) (hxn₀ : n₀ < x)
    (hdisj : Disjoint A (Set.Ioc x (2 * x))) :
    |(1 / (A.natCount x : ℝ)) * (∑ᶠ a ∈ A ∩ Set.Iic x, (a : ℝ)) - (x : ℝ) / 2| ≤
      ((A.natCount x * signedDiffExcessSum A B + n₀ + signedDiffExcessSum A B +
          A.repDefectError B n₀ : ℕ) : ℝ) / 2 :=
  abs_finsum_div_natCount_sub_half_le huniq hxA hxn₀ (Set.disjoint_iff_inter_eq_empty.mp hdisj)

end ConvolutionCarriers

end Papers.arxiv_2609_13900
