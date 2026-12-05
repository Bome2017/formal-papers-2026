module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11410.LowerBounds
public import Papers.arxiv_2606_11410.CommonLemmaCenter
public import Papers.arxiv_2606_11410.CommonLemmaNoncenter
public import Papers.arxiv_2606_11410.UpperBoundMain
public import Papers.arxiv_2606_11410.UpperBoundBoundedDeg

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Main Theorems and Errata Counterexamples for Unbalanced Tree Ramsey Numbers

Top-level assembly of Lemma `\ref{commonlem}`, Propositions `\ref{mainlem}` and `\ref{mainlem3}`,
Theorems `\ref{maintheorem}` and `\ref{maintheorem1}`, joint non-vacuity checks, and genuine-carrier
counterexamples for the four compiled source discrepancies in Shagnik Das, Bruce Reed, and Jozef
Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- **Structural lemma**: `commonlem`.
- **Main upper bounds**: `prop_mainlem`, `prop_mainlem_edgeLabeling`,
  `edgeRamseyNumber₂_le_of_five_hundred_mul`, `prop_mainlem3`,
  `prop_mainlem3_edgeLabeling`, `edgeRamseyNumber₂_eq_of_maxDegree_le`.
- **Paper main theorems**: `maintheorem_upper`, `maintheorem_explicit`, `maintheorem`,
  `maintheorem1_part1`, `maintheorem1_part2`, `maintheorem1`.
- **Non-vacuity & errata witnesses**: `doubleStarPathTree_bounded_deg_ramsey_witness`,
  `errata_doubleStarPathTree_maxDegree_counterexample`,
  `errata_doubleStarPathTree_part_order_counterexample`,
  `errata_unbalanced_star_ramsey_le`, `errata_maintheorem1_part2_t1_one_counterexample`,
  `errata_mainlem_threshold_counterexample`, `balancedFiveBridgeCaterpillar`,
  `errata_noncenter_leaf_pair_equality_counterexample`.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Theorem `\label{maintheorem}` (`lines 87–90`): `maintheorem`, `maintheorem_upper`.
  - Theorem `\label{maintheorem1}` (`lines 98–102`): `maintheorem1`, `maintheorem1_part1`,
    `maintheorem1_part2`.
  - Proposition `\label{mainlem}` (`lines 239–241`): `prop_mainlem`,
    `edgeRamseyNumber₂_le_of_five_hundred_mul`.
  - Proposition `\label{mainlem3}` (`lines 245–247`): `prop_mainlem3`,
    `edgeRamseyNumber₂_eq_of_maxDegree_le`.
  - Lemma `\label{commonlem}` (`lines 316–319`): `commonlem`.

## Formalization Notes

In `RamseyUnbalancedTrees.tex`:
- `line 101` (`\label{maintheorem1}`, part (ii)): omits the lower bound
  `40 * t₂ ^ (2 / 3) * (log t₂) ^ (1 / 3) ≤ t₁` (`t₁ = 1` gives `R(T) ≤ 2 * t₂` for all `t₂ ≥ 2`).
- `line 140` (Section 2.1): `Δ(T(ℓ, m, k, s)) = max(ℓ + 1, s + 1, k + 1, 2)` fails when
  `m = 0 ∨ k = 0` (`T(1, 0, 3, 0)` has `maxDegree = 2 ≠ 4`); also requires `m * k + 2 ≤ ℓ + s + 1`.
- `line 249` (Section 3): `n ≤ 2.01 * t₂` fails for `1 ≤ t₁ ≤ 15` (`(t₁, t₂) = (1, 500)` gives
  `n = 1020 > 1005`); repaired by restricting to `min n ⌊2.01 * t₂⌋₊` when `1 ≤ t₁ ≤ 15`.
- `line 310` (Section 3.1): `∑_{j ∈ S} ℓ_j > (|L₂| - ℓ₁) / 2` can hold with equality
  (`balancedFiveBridgeCaterpillar`, `(5, 2504)`); non-strict `≥` and `> t₂ / 3` hold.
-/

public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Structural Dichotomy (`Lemma \ref{commonlem}`) -/

section CommonLem

private lemma exists_copy_of_zero_one {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : IsUnbalancedTree T 0 1) {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    T ⊑ G := by
  have := Fintype.ofFinite W
  have : Nonempty W := hT.isTree.connected.nonempty
  have hcard1 : Fintype.card W = 1 := by rw [hT.fintypeCard_eq]
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
  refine ⟨⟨⟨fun _ ↦ ⟨0, hn⟩, fun {x y} hxy ↦ ?_⟩, fun x y _ ↦ Subsingleton.elim x y⟩⟩
  exact False.elim (T.ne_of_adj hxy (Subsingleton.elim x y))

/-- **Structural lemma (`Lemma \ref{commonlem}`, lines 316–319)**: for any finite
`(t₁, t₂)`-tree `T` with `500 * t₁ ≤ t₂`, `2 * t₂ - 1 ≤ n ≤ 2.01 * t₂`, and `Δ(T) < t₂`
whenever `n = 2 * t₂ - 1`, any `2`-edge-colouring `(G, Gᶜ)` of `K_n` with neither `T ⊑ G` nor
`T ⊑ Gᶜ` admits, up to swapping colours, an approximate extremal partition `(C, D)` at parameter
`t₁` with `C.card ≤ D.card`, and additionally `Gᶜ.maxDegree < t₂` whenever `T` has a center. -/
theorem commonlem {W : Type*} [Fintype W] {T : SimpleGraph W} {t₁ t₂ n : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (G : SimpleGraph (Fin n)) (hnoB : ¬ (T ⊑ G)) (hnoR : ¬ (T ⊑ Gᶜ)) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition G t₁ C D ∧ C.card ≤ D.card ∧
      ((∃ c : W, IsTreeCenter T I₂ t₂ c) → ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)) ∨
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition Gᶜ t₁ C D ∧ C.card ≤ D.card ∧
      ((∃ c : W, IsTreeCenter T I₂ t₂ c) → ∀ [DecidableRel G.Adj], G.maxDegree < t₂)) := by
  rcases hT.eq_zero_one_or_one_le with ⟨rfl, rfl⟩ | ⟨ht₁, _⟩
  · exact False.elim (hnoB (exists_copy_of_zero_one hT (by omega) G))
  · by_cases hcenter : ∃ c : W, IsTreeCenter T I₂ t₂ c
    · obtain ⟨c, hc_c⟩ := hcenter
      rcases exists_isApproxExtremalPartition_of_center hT ht₁ h500 hBip hcov hc₁ hc₂ hc_c
          hn_lo hn_hi hn_deg G hnoB hnoR with
          ⟨C, D, hpart, hle, hmax⟩ | ⟨C, D, hpart, hle, hmax⟩
      · exact Or.inl ⟨C, D, hpart, hle, fun _ ↦ hmax⟩
      · exact Or.inr ⟨C, D, hpart, hle, fun _ ↦ hmax⟩
    · have hno_c : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c := fun c hc ↦ hcenter ⟨c, hc⟩
      rcases exists_isApproxExtremalPartition_of_no_center hT ht₁ h500 hBip hcov hc₁ hc₂ hno_c
          hn_lo hn_hi G hnoB hnoR with ⟨C, D, hpart, hle⟩ | ⟨C, D, hpart, hle⟩
      · exact Or.inl ⟨C, D, hpart, hle, fun hex ↦ False.elim (hcenter hex)⟩
      · exact Or.inr ⟨C, D, hpart, hle, fun hex ↦ False.elim (hcenter hex)⟩

end CommonLem

/-! ### 2. Main Upper Bounds (`Proposition \ref{mainlem}` and `Proposition \ref{mainlem3}`) -/

section MainUpperProps

private lemma isContained_comap_castLE {n' n : ℕ} (h : n' ≤ n) (G : SimpleGraph (Fin n)) :
    G.comap (Fin.castLEEmb h) ⊑ G :=
  ⟨⟨Fin.castLEEmb h, fun hadj ↦ hadj⟩, (Fin.castLEEmb h).injective⟩

private lemma compl_isContained_comap_castLE {n' n : ℕ} (h : n' ≤ n)
    (G : SimpleGraph (Fin n)) :
    (G.comap (Fin.castLEEmb h))ᶜ ⊑ Gᶜ :=
  ⟨⟨Fin.castLEEmb h, fun hadj ↦ ⟨(Fin.castLEEmb h).injective.ne hadj.1, hadj.2⟩⟩,
    (Fin.castLEEmb h).injective⟩

private lemma five_mul_le_twenty_mul_sqrt {t₁ : ℕ} (ht₁_le : t₁ ≤ 15) :
    5 * (t₁ : ℝ) ≤ 20 * Real.sqrt (t₁ : ℝ) := by
  have ht₁r : (t₁ : ℝ) ≤ 15 := by exact_mod_cast ht₁_le
  have ht₁nn : (0 : ℝ) ≤ (t₁ : ℝ) := Nat.cast_nonneg t₁
  have hsqrt_sq : Real.sqrt (t₁ : ℝ) ^ 2 = (t₁ : ℝ) := Real.sq_sqrt ht₁nn
  have hsq : (5 * (t₁ : ℝ)) ^ 2 ≤ (20 * Real.sqrt (t₁ : ℝ)) ^ 2 := by nlinarith
  nlinarith [Real.sqrt_nonneg (t₁ : ℝ)]

private lemma mainlem_ceil_le_two_point_zero_one_mul {t₁ t₂ : ℕ} (ht₁ : 16 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) :
    ((Nat.ceil (2 * (t₂ : ℝ) + max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ)))
        (20 * Real.sqrt (t₁ : ℝ))) : ℕ) : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) := by
  have ht₂r : (t₂ : ℝ) ≥ 500 * (t₁ : ℝ) := by exact_mod_cast h500
  have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast (by omega : 0 < t₁)
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
  by_cases h16 : t₁ = 16
  · subst h16
    have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hterm1 : 5 * ((16 : ℕ) : ℝ) ^ 2 / (2 * (t₂ : ℝ)) ≤ 20 * Real.sqrt ((16 : ℕ) : ℝ) := by
      rw [Nat.cast_ofNat, hsqrt16, div_le_iff₀ (by positivity)]
      have h8000 : (8000 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
      linarith
    have hmax : max (5 * ((16 : ℕ) : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt ((16 : ℕ) : ℝ)) =
        80 := by rw [max_eq_right hterm1]; norm_num [hsqrt16]
    rw [hmax, show (2 * (t₂ : ℝ) + 80 : ℝ) = ((2 * t₂ + 80 : ℕ) : ℝ) by push_cast; ring,
      Nat.ceil_natCast]
    push_cast
    have h8000 : (8000 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    linarith
  · have ht₁_ge17 : 17 ≤ t₁ := by omega
    have ht₁r : (17 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁_ge17
    have hsqrt_nn : 0 ≤ Real.sqrt (t₁ : ℝ) := Real.sqrt_nonneg _
    have hsqrt_sq : Real.sqrt (t₁ : ℝ) ^ 2 = (t₁ : ℝ) := Real.sq_sqrt ht₁_pos.le
    have hsq_bound : (20 * Real.sqrt (t₁ : ℝ)) ^ 2 ≤ (5 * (t₁ : ℝ) - 1) ^ 2 := by
      have h1 : (20 * Real.sqrt (t₁ : ℝ)) ^ 2 = 400 * (t₁ : ℝ) := by
        rw [mul_pow, hsqrt_sq]; ring
      have h2 : (5 * (t₁ : ℝ) - 1) ^ 2 - 400 * (t₁ : ℝ) =
          (t₁ : ℝ) * (25 * (t₁ : ℝ) - 410) + 1 := by ring
      nlinarith
    have hterm2 : 20 * Real.sqrt (t₁ : ℝ) + 1 ≤ 5 * (t₁ : ℝ) := by nlinarith
    have hterm1 : 5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ)) + 1 ≤ 5 * (t₁ : ℝ) := by
      have hdiv : 5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ)) ≤ (t₁ : ℝ) / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hthr_nn : 0 ≤ 2 * (t₂ : ℝ) +
        max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) := by positivity
    have hceil_lt := Nat.ceil_lt_add_one hthr_nn
    have hmax_le : max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) + 1 ≤
        5 * (t₁ : ℝ) := by
      rcases le_total (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) with h | h
      · rw [max_eq_right h]; exact hterm2
      · rw [max_eq_left h]; exact hterm1
    linarith

/-- **Main upper bound (`Proposition \ref{mainlem}`, lines 239–241)**: if `500 * t₁ ≤ t₂` and
`2 * t₂ + max (5 * t₁ ^ 2 / (2 * t₂)) (20 * √t₁) ≤ n`, then any `2`-edge-colouring `(G, Gᶜ)` of
`K_n` contains a monochromatic copy of every finite `(t₁, t₂)`-tree `T`. -/
theorem prop_mainlem {W : Type*} [Finite W] {T : SimpleGraph W} {t₁ t₂ n : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) :
    T ⊑ G ∨ T ⊑ Gᶜ := by
  have := Fintype.ofFinite W
  rcases hT.eq_zero_one_or_one_le with ⟨rfl, rfl⟩ | ⟨ht₁, _⟩
  · have hn_ge1 : 1 ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := by
        have hnn : (0 : ℝ) ≤ max (5 * ((0 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℕ) : ℝ)))
            (20 * Real.sqrt ((0 : ℕ) : ℝ)) := le_max_of_le_right (by positivity)
        linarith
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
    exact Or.inl (exists_copy_of_zero_one hT hn_ge1 G)
  · obtain ⟨_, I₁, I₂, hBip, hcov, _, hc₁, hc₂, _⟩ := id hT
    by_cases ht₁_small : t₁ ≤ 15
    · have h5_le_thr : 2 * (t₂ : ℝ) + 5 * (t₁ : ℝ) ≤ (n : ℝ) := by
        have h5 := five_mul_le_twenty_mul_sqrt ht₁_small
        have hle := le_max_right (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ))
        linarith
      have hn_5 : 2 * t₂ + 5 * t₁ ≤ n := by exact_mod_cast h5_le_thr
      obtain ⟨hfl_lo, hfl_hi⟩ := five_mul_le_floor_two_point_zero_one_mul h500
      let n' : ℕ := min n (Nat.floor ((201 / 100 : ℝ) * (t₂ : ℝ)))
      have hn'_le_n : n' ≤ n := Nat.min_le_left _ _
      have hn'_ge : 2 * t₂ + 5 * t₁ ≤ n' := le_min hn_5 hfl_lo
      have hn'_hi : (n' : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) :=
        (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans hfl_hi
      have hn'_deg : ∀ [DecidableRel T.Adj], n' = 2 * t₂ - 1 → T.maxDegree < t₂ :=
        fun h ↦ False.elim (by omega)
      let G' : SimpleGraph (Fin n') := G.comap (Fin.castLEEmb hn'_le_n)
      have hlift : T ⊑ G' ∨ T ⊑ G'ᶜ → T ⊑ G ∨ T ⊑ Gᶜ := fun h ↦ h.elim
        (fun h1 ↦ Or.inl (h1.trans (isContained_comap_castLE hn'_le_n G)))
        (fun h2 ↦ Or.inr (h2.trans (compl_isContained_comap_castLE hn'_le_n G)))
      by_contra hno
      obtain ⟨hnoG, hnoGc⟩ := not_or.mp hno
      have hnoG' : ¬ (T ⊑ G') := fun h ↦ hnoG (h.trans (isContained_comap_castLE hn'_le_n G))
      have hnoGc' : ¬ (T ⊑ G'ᶜ) :=
        fun h ↦ hnoGc (h.trans (compl_isContained_comap_castLE hn'_le_n G))
      rcases commonlem hT h500 hBip hcov hc₁ hc₂ (by omega) hn'_hi hn'_deg G' hnoG' hnoGc' with
          ⟨C, D, hpart, hle, hmax⟩ | ⟨C, D, hpart, hle, hmax⟩
      · exact hno (hlift (exists_copy_of_approxExtremalPartition_large_D hT ht₁ h500 hBip hcov
          hc₁ hc₂ hn'_ge G' hmax hpart hle))
      · have hmax' : (∃ c : W, IsTreeCenter T I₂ t₂ c) →
            ∀ [DecidableRel (G'ᶜ)ᶜ.Adj], (G'ᶜ)ᶜ.maxDegree < t₂ := fun hex {_} ↦ by
          classical
          have h1 := hmax hex
          convert h1 using 2
          exact compl_compl G'
        have res := exists_copy_of_approxExtremalPartition_large_D hT ht₁ h500 hBip hcov
          hc₁ hc₂ hn'_ge G'ᶜ hmax' hpart hle
        rw [compl_compl] at res
        exact hno (hlift res.symm)
    · push Not at ht₁_small
      have ht₁_16 : 16 ≤ t₁ := ht₁_small
      let thr : ℝ := 2 * (t₂ : ℝ) +
        max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ))
      let n' : ℕ := Nat.ceil thr
      have hn'_le_n : n' ≤ n := Nat.ceil_le.mpr hn_lo
      have hn'_ge : thr ≤ (n' : ℝ) := Nat.le_ceil thr
      have hn'_hi : (n' : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) :=
        mainlem_ceil_le_two_point_zero_one_mul ht₁_16 h500
      have hthr_gt : 2 * (t₂ : ℝ) + 80 ≤ thr := by
        have ht₁r : (16 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁_16
        have hsqrt : (4 : ℝ) ≤ Real.sqrt (t₁ : ℝ) :=
          (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
        have hmax := le_max_right (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ))
        dsimp only [thr]
        linarith
      have hn'_lo_nat : 2 * t₂ + 80 ≤ n' := by
        exact_mod_cast (hthr_gt.trans hn'_ge)
      have hn'_deg : ∀ [DecidableRel T.Adj], n' = 2 * t₂ - 1 → T.maxDegree < t₂ :=
        fun h ↦ False.elim (by omega)
      let G' : SimpleGraph (Fin n') := G.comap (Fin.castLEEmb hn'_le_n)
      have hlift : T ⊑ G' ∨ T ⊑ G'ᶜ → T ⊑ G ∨ T ⊑ Gᶜ := fun h ↦ h.elim
        (fun h1 ↦ Or.inl (h1.trans (isContained_comap_castLE hn'_le_n G)))
        (fun h2 ↦ Or.inr (h2.trans (compl_isContained_comap_castLE hn'_le_n G)))
      by_contra hno
      obtain ⟨hnoG, hnoGc⟩ := not_or.mp hno
      have hnoG' : ¬ (T ⊑ G') := fun h ↦ hnoG (h.trans (isContained_comap_castLE hn'_le_n G))
      have hnoGc' : ¬ (T ⊑ G'ᶜ) :=
        fun h ↦ hnoGc (h.trans (compl_isContained_comap_castLE hn'_le_n G))
      rcases commonlem hT h500 hBip hcov hc₁ hc₂ (by omega) hn'_hi hn'_deg G' hnoG' hnoGc' with
          ⟨C, D, hpart, hle, hmax⟩ | ⟨C, D, hpart, hle, hmax⟩
      · exact hno (hlift (exists_monochromatic_copy_of_approxExtremalPartition hT ht₁ h500 hBip hcov
          hc₁ hc₂ hn'_ge G' hmax hpart hle))
      · have hmax' : (∃ c : W, IsTreeCenter T I₂ t₂ c) →
            ∀ [DecidableRel (G'ᶜ)ᶜ.Adj], (G'ᶜ)ᶜ.maxDegree < t₂ := fun hex {_} ↦ by
          classical
          have h1 := hmax hex
          convert h1 using 2
          exact compl_compl G'
        have res := exists_monochromatic_copy_of_approxExtremalPartition hT ht₁ h500 hBip hcov
          hc₁ hc₂ hn'_ge G'ᶜ hmax' hpart hle
        rw [compl_compl] at res
        exact hno (hlift res.symm)

/-- Two-edge-labeling form of `prop_mainlem` (`Proposition \ref{mainlem}`). -/
theorem prop_mainlem_edgeLabeling {W : Type*} [Finite W] {T : SimpleGraph W} {t₁ t₂ n : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ)) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey₂ T T := by
  rw [isEdgeRamsey₂_iff]
  intro C
  have hcopy := prop_mainlem hT h500 hn_lo (C.labelGraph 0)
  rwa [TopEdgeLabeling.labelGraph_one_eq_compl]

/-- Explicit Ramsey upper bound from `Proposition \ref{mainlem}` when `500 * t₁ ≤ t₂`. -/
theorem edgeRamseyNumber₂_le_of_five_hundred_mul {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂) :
    edgeRamseyNumber₂ T T ≤
      Nat.ceil (2 * (t₂ : ℝ) +
        max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ))) := by
  rw [edgeRamseyNumber₂_le_iff]
  exact prop_mainlem_edgeLabeling hT h500 (Nat.le_ceil _)

/-- **Bounded-degree upper bound (`Proposition \ref{mainlem3}`, lines 245–247)**: if
`500 * t₁ ≤ t₂`, `n = 2 * t₂ - 1`, and `T` is a finite `(t₁, t₂)`-tree with `T.maxDegree ≤ t₂ - t₁`,
then every `2`-edge-colouring `(G, Gᶜ)` of `K_n` contains a monochromatic copy of `T`. -/
theorem prop_mainlem3 {W : Type*} [Fintype W] {T : SimpleGraph W} {t₁ t₂ n : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂) (hn : n = 2 * t₂ - 1)
    (hmaxT : ∀ [DecidableRel T.Adj], T.maxDegree ≤ t₂ - t₁) (G : SimpleGraph (Fin n)) :
    T ⊑ G ∨ T ⊑ Gᶜ := by
  rcases hT.eq_zero_one_or_one_le with ⟨rfl, rfl⟩ | ⟨ht₁, _⟩
  · exact Or.inl (exists_copy_of_zero_one hT (by omega) G)
  · obtain ⟨_, I₁, I₂, hBip, hcov, _, hc₁, hc₂, _⟩ := id hT
    have hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ) := by
      have h1 : (n : ℝ) ≤ 2 * (t₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * t₂)
      have h2 : (0 : ℝ) ≤ (t₂ : ℝ) := Nat.cast_nonneg t₂
      linarith
    have hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂ :=
      fun {hDec} _ ↦ lt_of_le_of_lt (@hmaxT hDec) (by omega)
    by_contra hno
    obtain ⟨hnoG, hnoGc⟩ := not_or.mp hno
    rcases commonlem hT h500 hBip hcov hc₁ hc₂ (by omega) hn_hi hn_deg G hnoG hnoGc with
        ⟨C, D, hpart, _, hmax⟩ | ⟨C, D, hpart, _, hmax⟩
    · exact hno (exists_monochromatic_copy_of_bounded_deg_of_approxExtremalPartition
        hT ht₁ h500 hBip hcov hc₁ hc₂ hn hmaxT G hmax hpart)
    · have hmax' : (∃ c : W, IsTreeCenter T I₂ t₂ c) →
          ∀ [DecidableRel (Gᶜ)ᶜ.Adj], (Gᶜ)ᶜ.maxDegree < t₂ := fun hex {_} ↦ by
        classical
        have h1 := hmax hex
        convert h1 using 2
        exact compl_compl G
      have res := exists_monochromatic_copy_of_bounded_deg_of_approxExtremalPartition
        hT ht₁ h500 hBip hcov hc₁ hc₂ hn hmaxT Gᶜ hmax' hpart
      rw [compl_compl] at res
      exact hno res.symm

/-- Two-edge-labeling form of `prop_mainlem3` (`Proposition \ref{mainlem3}`). -/
theorem prop_mainlem3_edgeLabeling {W : Type*} [Fintype W] {T : SimpleGraph W} {t₁ t₂ n : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂) (hn : n = 2 * t₂ - 1)
    (hmaxT : ∀ [DecidableRel T.Adj], T.maxDegree ≤ t₂ - t₁) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey₂ T T := by
  rw [isEdgeRamsey₂_iff]
  intro C
  have hcopy := prop_mainlem3 hT h500 hn hmaxT (C.labelGraph 0)
  rwa [TopEdgeLabeling.labelGraph_one_eq_compl]

/-- Exact Ramsey number `2 * t₂ - 1` when `500 * t₁ ≤ t₂` and `T.maxDegree ≤ t₂ - t₁`. -/
theorem edgeRamseyNumber₂_eq_of_maxDegree_le {W : Type*} [Fintype W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂)
    (hmaxT : ∀ [DecidableRel T.Adj], T.maxDegree ≤ t₂ - t₁) :
    edgeRamseyNumber₂ T T = 2 * t₂ - 1 := by
  have hlo : 2 * t₂ - 1 ≤ edgeRamseyNumber₂ T T :=
    (le_max_left _ _).trans (burr_lower_bound hT)
  have hhi : edgeRamseyNumber₂ T T ≤ 2 * t₂ - 1 :=
    edgeRamseyNumber₂_le_iff.mpr (prop_mainlem3_edgeLabeling hT h500 rfl hmaxT)
  omega

end MainUpperProps

/-! ### 3. Paper Main Theorems (`Theorem \ref{maintheorem}` and `Theorem \ref{maintheorem1}`) -/

section MainPaperTheorems

private lemma edgeRamseyNumber₂_le_upper_const {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (h2 : 2 * t₁ ≤ t₂) :
    (edgeRamseyNumber₂ T T : ℝ) ≤
      2 * (t₂ : ℝ) + 502000 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by
  rcases hT.eq_zero_one_or_one_le with ⟨rfl, rfl⟩ | ⟨ht₁, _⟩
  · have hzero : edgeRamseyNumber₂ T T ≤ 1 := by
      rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
      intro C
      have := Fintype.ofFinite W
      exact Or.inl (exists_copy_of_zero_one hT le_rfl (C.labelGraph 0))
    have hreal : (edgeRamseyNumber₂ T T : ℝ) ≤ 1 := by exact_mod_cast hzero
    have hnn : (0 : ℝ) ≤ max ((0 : ℝ) ^ 2 / (1 : ℝ)) (Real.sqrt (0 : ℝ)) :=
      le_max_of_le_left (by positivity)
    push_cast
    linarith
  · by_cases h500 : 500 * t₁ ≤ t₂
    · have hceil := edgeRamseyNumber₂_le_of_five_hundred_mul hT h500
      have hceil_r : (edgeRamseyNumber₂ T T : ℝ) ≤
          ((Nat.ceil (2 * (t₂ : ℝ) +
            max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ))) : ℕ) : ℝ) := by
        exact_mod_cast hceil
      have hthr_nn : 0 ≤ 2 * (t₂ : ℝ) +
          max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) := by positivity
      have hlt_add := Nat.ceil_lt_add_one hthr_nn
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (t₁ : ℝ) := by
        have h1t : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
        exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      have hmax_le : max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) + 1 ≤
          502000 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by
        have hA : 5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ)) ≤
            3 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by
          have h1 : 5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ)) =
              (5 / 2 : ℝ) * ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) := by ring
          rw [h1]
          have hM := le_max_left ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ))
          have hnn : 0 ≤ (t₁ : ℝ) ^ 2 / (t₂ : ℝ) := by positivity
          linarith
        have hB : 20 * Real.sqrt (t₁ : ℝ) ≤
            20 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by
          have hM := le_max_right ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ))
          linarith
        have hC : (1 : ℝ) ≤ max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) :=
          h1_le_sqrt.trans (le_max_right _ _)
        have hM_nn : 0 ≤ max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by linarith
        rcases le_total (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      linarith
    · push Not at h500
      have hO := unbalancedTree_upper_O hT
      have hO_r : (edgeRamseyNumber₂ T T : ℝ) ≤ 4 * ((t₁ : ℝ) + (t₂ : ℝ)) := by
        exact_mod_cast hO
      have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast (by omega : 0 < t₁)
      have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (by omega : 0 < t₂)
      have h500r : (t₂ : ℝ) < 500 * (t₁ : ℝ) := by exact_mod_cast h500
      have h4_le : 4 * (t₁ : ℝ) + 2 * (t₂ : ℝ) ≤ 1004 * (t₁ : ℝ) := by linarith
      have ht₁_le_sq : (t₁ : ℝ) ≤ 500 * ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ ht₂_pos]
        nlinarith
      have hM : (t₁ : ℝ) ^ 2 / (t₂ : ℝ) ≤ max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) :=
        le_max_left _ _
      linarith

/-- Unconditional upper bound in `Theorem \ref{maintheorem}`: for every `t₂ ≥ 2 * t₁`,
`unbalancedTreeRamseySup t₁ t₂ ≤ 2 * t₂ + 502000 * max (t₁ ^ 2 / t₂) (√t₁)`. -/
theorem maintheorem_upper {t₁ t₂ : ℕ} (h2 : 2 * t₁ ≤ t₂) :
    (unbalancedTreeRamseySup t₁ t₂ : ℝ) ≤
      2 * (t₂ : ℝ) + 502000 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by
  have hle_nat : unbalancedTreeRamseySup t₁ t₂ ≤
      Nat.floor (2 * (t₂ : ℝ) +
        502000 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ))) := by
    rw [unbalancedTreeRamseySup_def]
    refine csSup_le' fun n hn ↦ ?_
    obtain ⟨T, hT, rfl⟩ := hn
    exact Nat.le_floor (edgeRamseyNumber₂_le_upper_const hT h2)
  have hreal := (Nat.cast_le (α := ℝ)).mpr hle_nat
  have hnn : 0 ≤ 2 * (t₂ : ℝ) + 502000 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by
    have : 0 ≤ max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) :=
      le_max_of_le_right (Real.sqrt_nonneg _)
    positivity
  exact hreal.trans (Nat.floor_le hnn)

/-- Explicit two-sided form of `Theorem \ref{maintheorem}` (`lines 87–90`) for `t₁ ≥ 2000` and
`t₂ ≥ 2 * t₁`, with constants `1 / 50` and `502000`. -/
theorem maintheorem_explicit {t₁ t₂ : ℕ} (ht₁ : 2000 ≤ t₁) (h2 : 2 * t₁ ≤ t₂) :
    2 * (t₂ : ℝ) + (1 / 50 : ℝ) * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) ≤
        (unbalancedTreeRamseySup t₁ t₂ : ℝ) ∧
      (unbalancedTreeRamseySup t₁ t₂ : ℝ) ≤
        2 * (t₂ : ℝ) + 502000 * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) := by
  refine ⟨?_, maintheorem_upper h2⟩
  obtain ⟨T, hT, hR⟩ := prop_main_lower_bound ht₁ h2
  have hsup : (edgeRamseyNumber₂ T T : ℝ) ≤ (unbalancedTreeRamseySup t₁ t₂ : ℝ) := by
    exact_mod_cast edgeRamseyNumber₂_le_unbalancedTreeRamseySup hT
  have ht₁r : (2000 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have hsqrt40 : (40 : ℝ) ≤ Real.sqrt (t₁ : ℝ) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h1 : (1 / 50 : ℝ) * Real.sqrt (t₁ : ℝ) ≤ Real.sqrt (t₁ : ℝ) - 5 := by linarith
  have h2_nn : 0 ≤ (t₁ : ℝ) ^ 2 / (t₂ : ℝ) := by positivity
  have h2' : (1 / 50 : ℝ) * ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) ≤ 2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ)) := by
    have : 2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ)) = (2 / 25 : ℝ) * ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) := by
      ring
    linarith
  have hmax : (1 / 50 : ℝ) * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) ≤
      max (2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ))) (Real.sqrt (t₁ : ℝ) - 5) := by
    rcases le_total ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) with h | h
    · rw [max_eq_right h]; exact h1.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact h2'.trans (le_max_left _ _)
  linarith

/-- **Main theorem (`Theorem \ref{maintheorem}`, lines 87–90)**: for sufficiently large `t₁`
(`2000 ≤ t₁`) and all `t₂ ≥ 2 * t₁`,
`f(t₁, t₂) = 2 * t₂ + Θ(max (t₁ ^ 2 / t₂) (√t₁))`. -/
theorem maintheorem :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {t₁ t₂ : ℕ}, 2000 ≤ t₁ → 2 * t₁ ≤ t₂ →
      2 * (t₂ : ℝ) + c₁ * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) ≤
          (unbalancedTreeRamseySup t₁ t₂ : ℝ) ∧
        (unbalancedTreeRamseySup t₁ t₂ : ℝ) ≤
          2 * (t₂ : ℝ) + c₂ * max ((t₁ : ℝ) ^ 2 / (t₂ : ℝ)) (Real.sqrt (t₁ : ℝ)) :=
  ⟨1 / 50, 502000, by norm_num, by norm_num, fun ht₁ h2 ↦ maintheorem_explicit ht₁ h2⟩

/-- **Bounded-degree tightness (`Theorem \ref{maintheorem1}`, part (i), lines 98–100)**:
when `500 * t₁ ≤ t₂`, every finite `(t₁, t₂)`-tree `T` with `T.maxDegree ≤ t₂ - t₁` has
`edgeRamseyNumber₂ T T = 2 * t₂ - 1`. -/
theorem maintheorem1_part1 {t₁ t₂ : ℕ} (h500 : 500 * t₁ ≤ t₂) {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : IsUnbalancedTree T t₁ t₂)
    (hmaxT : ∀ [DecidableRel T.Adj], T.maxDegree ≤ t₂ - t₁) :
    edgeRamseyNumber₂ T T = 2 * t₂ - 1 :=
  edgeRamseyNumber₂_eq_of_maxDegree_le hT h500 hmaxT

/-- **Bounded-degree barrier (`Theorem \ref{maintheorem1}`, part (ii), lines 101–102)**:
under the required regime `10 ^ 6 ≤ t₂`, `2 * t₁ ≤ t₂`, and
`40 * t₂ ^ (2 / 3) * (log t₂) ^ (1 / 3) ≤ t₁`, there is a `(t₁, t₂)`-tree `T` with
`Δ(T) ≤ t₂ - t₁ + 40 * t₂ ^ (2 / 3) * (log t₂) ^ (1 / 3)` and
`edgeRamseyNumber₂ T T ≥ 2 * t₂ + 199 * log t₂`. -/
theorem maintheorem1_part2 {t₁ t₂ : ℕ} (ht₂_ge : 10 ^ 6 ≤ t₂) (ht₁₂ : 2 * t₁ ≤ t₂)
    (ht₁_lo : 40 * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3) ≤ (t₁ : ℝ)) :
    ∃ T : SimpleGraph (Fin (t₁ + t₂)), IsUnbalancedTree T t₁ t₂ ∧
      (∀ [DecidableRel T.Adj],
        (T.maxDegree : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) +
          40 * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3)) ∧
      2 * (t₂ : ℝ) + 199 * Real.log (t₂ : ℝ) ≤ (edgeRamseyNumber₂ T T : ℝ) := by
  let x : ℝ := 40 * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3)
  obtain ⟨T, hT, hdeg, hR⟩ := prop_bounded_degree_lower_bound ht₂_ge ht₁₂ (le_refl x) ht₁_lo
  refine ⟨T, hT, hdeg, ?_⟩
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (by omega : 0 < t₂)
  have hlog_gt : 10 < Real.log (t₂ : ℝ) := by
    rw [Real.lt_log_iff_exp_lt ht₂_pos]
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp10 : Real.exp 10 = (Real.exp 1) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ (10 : ℕ) < (3 : ℝ) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    have ht₂_real : (10 ^ 6 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_ge
    linarith [show (3 : ℝ) ^ (10 : ℕ) < (10 ^ 6 : ℝ) by norm_num]
  have hlog_pos : 0 < Real.log (t₂ : ℝ) := by linarith
  have hrpow_t₂ : ((t₂ : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (t₂ : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht₂_pos.le]; norm_num
  have hrpow_log : ((Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = Real.log (t₂ : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlog_pos.le]; norm_num
  have hx3 : x ^ 3 = 64000 * (t₂ : ℝ) ^ 2 * Real.log (t₂ : ℝ) := by
    dsimp only [x]; rw [mul_pow, mul_pow, hrpow_t₂, hrpow_log]; ring
  have hdiv : x ^ 3 / (320 * (t₂ : ℝ) ^ 2) = 200 * Real.log (t₂ : ℝ) := by
    rw [hx3]; field_simp; ring
  rw [hdiv] at hR
  linarith

/-- **Bounded-degree dichotomy (`Theorem \ref{maintheorem1}`, lines 98–102)**: combines the
exact tightness theorem for `Δ(T) ≤ t₂ - t₁` (`500 * t₁ ≤ t₂`) with the lower-bound barrier
for `Δ(T) ≤ t₂ - t₁ + Õ(t₂ ^ (2 / 3))` (`40 * t₂ ^ (2 / 3) * (log t₂) ^ (1 / 3) ≤ t₁`). -/
theorem maintheorem1 :
    (∀ {t₁ t₂ : ℕ}, 500 * t₁ ≤ t₂ → ∀ {W : Type*} [Fintype W] {T : SimpleGraph W},
      IsUnbalancedTree T t₁ t₂ → (∀ [DecidableRel T.Adj], T.maxDegree ≤ t₂ - t₁) →
        edgeRamseyNumber₂ T T = 2 * t₂ - 1) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {t₁ t₂ : ℕ},
      10 ^ 6 ≤ t₂ → 2 * t₁ ≤ t₂ →
        C₁ * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3) ≤ (t₁ : ℝ) →
        ∃ T : SimpleGraph (Fin (t₁ + t₂)), IsUnbalancedTree T t₁ t₂ ∧
          (∀ [DecidableRel T.Adj],
            (T.maxDegree : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) +
              C₁ * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3)) ∧
          2 * (t₂ : ℝ) + C₂ * Real.log (t₂ : ℝ) ≤ (edgeRamseyNumber₂ T T : ℝ)) :=
  ⟨@maintheorem1_part1,
    ⟨40, 199, by norm_num, by norm_num, fun ht₂ ht₁₂ ht₁_lo ↦
      maintheorem1_part2 ht₂ ht₁₂ ht₁_lo⟩⟩

end MainPaperTheorems

/-! ### 4. Joint Non-Vacuity Check and Errata Counterexamples -/

section NonVacuityAndErrata

/-- Concrete non-star witness demonstrating joint non-vacuity of `maintheorem1_part1`:
`doubleStarPathTree 1495 1 1 4` is a `(3, 1500)`-tree (`500 * 3 ≤ 1500`) with maximum degree
`1496 ≤ 1500 - 3` and `edgeRamseyNumber₂ = 2999`. -/
theorem doubleStarPathTree_bounded_deg_ramsey_witness :
    IsUnbalancedTree (doubleStarPathTree 1495 1 1 4) 3 1500 ∧
      500 * 3 ≤ 1500 ∧
      (∀ [DecidableRel (doubleStarPathTree 1495 1 1 4).Adj],
        (doubleStarPathTree 1495 1 1 4).maxDegree ≤ 1500 - 3) ∧
      edgeRamseyNumber₂ (doubleStarPathTree 1495 1 1 4) (doubleStarPathTree 1495 1 1 4) = 2999 := by
  have hT₀ := isUnbalancedTree_doubleStarPathTree (ℓ := 1495) (m := 1) (k := 1) (s := 4)
    (by omega) (by omega)
  have hT : IsUnbalancedTree (doubleStarPathTree 1495 1 1 4) 3 1500 := by
    rwa [show 1 * 1 + 2 = 3 by norm_num, show 1495 + 4 + 1 = 1500 by norm_num] at hT₀
  have hmax : ∀ [DecidableRel (doubleStarPathTree 1495 1 1 4).Adj],
      (doubleStarPathTree 1495 1 1 4).maxDegree ≤ 1500 - 3 := fun {_} ↦ by
    have h1 : (doubleStarPathTree 1495 1 1 4).maxDegree =
        max (max (1495 + 1) (4 + 1)) (max (1 + 1) 2) := by
      convert maxDegree_doubleStarPathTree (ℓ := 1495) (m := 1) (k := 1) (s := 4)
        (by omega) (by omega)
    omega
  exact ⟨hT, by omega, hmax, @maintheorem1_part1 3 1500 (by omega) _ inferInstance _ hT hmax⟩

/-- **Erratum (`line 140`)**: `doubleStarPathTree 1 0 3 0` satisfies `1 ≥ 0 ≥ 0`, `3 ≥ 0`,
`0 ≥ 0`, and `0 * 3 + 2 ≤ 1 + 0 + 1` (it is a `(2, 2)`-tree), yet its maximum degree is
`2 ≠ 4 = max (1 + 1) (0 + 1) (3 + 1) 2`. -/
theorem errata_doubleStarPathTree_maxDegree_counterexample :
    IsUnbalancedTree (doubleStarPathTree 1 0 3 0) 2 2 ∧
      (doubleStarPathTree 1 0 3 0).maxDegree = 2 ∧
      (doubleStarPathTree 1 0 3 0).maxDegree ≠
        max (max (1 + 1) (0 + 1)) (max (3 + 1) 2) := by
  have hT : IsUnbalancedTree (doubleStarPathTree 1 0 3 0) 2 2 :=
    isUnbalancedTree_doubleStarPathTree (ℓ := 1) (m := 0) (k := 3) (s := 0) (by omega) (by omega)
  have hdeg : (doubleStarPathTree 1 0 3 0).maxDegree = 2 := by
    rw [maxDegree_doubleStarPathTree_of_zero (Or.inl rfl)]
    norm_num
  exact ⟨hT, hdeg, by omega⟩

/-- **Erratum (`line 140`, part-size convention)**: for `(ℓ, m, k, s) = (1, 1, 3, 0)`,
`1 ≥ 1 ≥ 0`, `3 ≥ 0`, `0 ≥ 0`, yet `m * k + 2 = 5 > 2 = ℓ + s + 1`, violating `|I₁| ≤ |I₂|`. -/
theorem errata_doubleStarPathTree_part_order_counterexample :
    ¬ (1 * 3 + 2 ≤ 1 + 0 + 1) := by decide

/-- **Erratum helper (`line 101`)**: every `(1, t₂)`-tree `T` satisfies
`edgeRamseyNumber₂ T T ≤ 2 * t₂` (`K_{1, t₂}` embeds greedily into any `2`-edge-colouring of
`K_{2 * t₂}` at any vertex). -/
theorem errata_unbalanced_star_ramsey_le {W : Type*} [Finite W] {T : SimpleGraph W} {t₂ : ℕ}
    (hT : IsUnbalancedTree T 1 t₂) : edgeRamseyNumber₂ T T ≤ 2 * t₂ := by
  classical
  have := Fintype.ofFinite W
  have ht₂ : 1 ≤ t₂ := hT.pos_right
  let v₀ : Fin (2 * t₂) := ⟨0, by omega⟩
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
  intro C
  let G := C.labelGraph 0
  have hG1 : C.labelGraph 1 = Gᶜ := TopEdgeLabeling.labelGraph_one_eq_compl C
  have hsum : G.degree v₀ + Gᶜ.degree v₀ = 2 * t₂ - 1 := by
    have hdisj : Disjoint (G.neighborFinset v₀) (Gᶜ.neighborFinset v₀) :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦
        ((Gᶜ.mem_neighborFinset v₀ u).mp h2).2 ((G.mem_neighborFinset v₀ u).mp h1)
    have hunion : G.neighborFinset v₀ ∪ Gᶜ.neighborFinset v₀ = Finset.univ.erase v₀ := by
      ext u
      simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim (fun hG ↦ hG.ne.symm) (fun hGc ↦ hGc.1.symm),
        fun hne ↦ (em (G.Adj v₀ u)).elim Or.inl fun hnot ↦ Or.inr ⟨hne.symm, hnot⟩⟩
    rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨_, I₁, I₂, hBip, hcov, hdisj, hc₁, hc₂, _⟩ := hT
  have hside : ∀ H : SimpleGraph (Fin (2 * t₂)), [DecidableRel H.Adj] → t₂ ≤ H.degree v₀ →
      T ⊑ H := fun H {_} hdeg ↦ by
    rw [← H.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdeg
    have hv₀_not_S : v₀ ∉ S := fun h ↦ H.notMem_neighborFinset_self v₀ (hS_sub h)
    let e : I₂ ≃ S :=
      (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hc₂])).trans
        (Finset.equivFinOfCardEq hS_card).symm
    let f : W → Fin (2 * t₂) := fun w ↦ if hw : w ∈ I₂ then (e ⟨w, hw⟩).1 else v₀
    have hinj : Function.Injective f := fun x y heq ↦ by
      by_cases hx : x ∈ I₂ <;> by_cases hy : y ∈ I₂
      · simp only [f, hx, hy, ↓reduceDIte] at heq
        exact congrArg Subtype.val (e.injective (Subtype.ext heq))
      · simp only [f, hx, hy, ↓reduceDIte] at heq
        exact False.elim (hv₀_not_S (heq ▸ (e ⟨x, hx⟩).2))
      · simp only [f, hx, hy, ↓reduceDIte] at heq
        exact False.elim (hv₀_not_S (heq.symm ▸ (e ⟨y, hy⟩).2))
      · have hx₁ : x ∈ I₁ := (Set.eq_univ_iff_forall.mp hcov x).resolve_right hx
        have hy₁ : y ∈ I₁ := (Set.eq_univ_iff_forall.mp hcov y).resolve_right hy
        obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp hc₁
        have hxr : x = r := Set.mem_singleton_iff.mp (hr ▸ hx₁)
        have hyr : y = r := Set.mem_singleton_iff.mp (hr ▸ hy₁)
        exact hxr.trans hyr.symm
    have hadj : ∀ {x y : W}, T.Adj x y → H.Adj (f x) (f y) := fun {x y} hxy ↦ by
      rcases hBip.mem_of_adj hxy with ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₁⟩
      · have hx₂ : x ∉ I₂ := Set.disjoint_left.mp hdisj hx₁
        simp only [f, hx₂, hy₂, ↓reduceDIte]
        exact (H.mem_neighborFinset v₀ _).mp (hS_sub (e ⟨y, hy₂⟩).2)
      · have hy₂ : y ∉ I₂ := Set.disjoint_left.mp hdisj hy₁
        simp only [f, hx₂, hy₂, ↓reduceDIte]
        exact ((H.mem_neighborFinset v₀ _).mp (hS_sub (e ⟨x, hx₂⟩).2)).symm
    exact ⟨⟨⟨f, hadj⟩, hinj⟩⟩
  by_cases h0 : t₂ ≤ G.degree v₀
  · exact Or.inl (hside G h0)
  · rw [hG1]; exact Or.inr (hside Gᶜ (by omega))

/-- **Erratum (`line 101`, `Theorem \ref{maintheorem1}` part (ii))**: when `t₁ = 1` and `t₂ ≥ 2`
(including arbitrarily large `t₂ ≥ 10 ^ 6`), `t₂ ≥ 2 * t₁` holds, yet every `(1, t₂)`-tree `T`
has `edgeRamseyNumber₂ T T ≤ 2 * t₂` and cannot satisfy `2 * t₂ + c * log t₂ ≤ R(T)` for `c > 0`.
Thus `Theorem \ref{maintheorem1}` part (ii) requires `t₁ ≥ 40 * t₂ ^ (2/3) * (log t₂) ^ (1/3)`. -/
theorem errata_maintheorem1_part2_t1_one_counterexample {t₂ : ℕ} (ht₂ : 2 ≤ t₂)
    {c : ℝ} (hc : 0 < c) {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : IsUnbalancedTree T 1 t₂) :
    ¬ (2 * (t₂ : ℝ) + c * Real.log (t₂ : ℝ) ≤ (edgeRamseyNumber₂ T T : ℝ)) := by
  have hle : (edgeRamseyNumber₂ T T : ℝ) ≤ 2 * (t₂ : ℝ) := by
    exact_mod_cast errata_unbalanced_star_ramsey_le hT
  have ht₂r : (1 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (by omega : 1 < t₂)
  have hlog : 0 < Real.log (t₂ : ℝ) := Real.log_pos ht₂r
  linarith [mul_pos hc hlog]

/-- **Erratum (`line 249`)**: at `(t₁, t₂) = (1, 500)`, `500 * t₁ ≤ t₂` holds, yet the
Proposition `\ref{mainlem}` vertex count `2 * t₂ + max (5 * t₁ ^ 2 / (2 * t₂)) (20 * √t₁)` equals
`1020 > 1005 = (201 / 100) * t₂`. -/
theorem errata_mainlem_threshold_counterexample :
    500 * 1 ≤ 500 ∧
      (201 / 100 : ℝ) * ((500 : ℕ) : ℝ) <
        2 * ((500 : ℕ) : ℝ) +
          max (5 * ((1 : ℕ) : ℝ) ^ 2 / (2 * ((500 : ℕ) : ℝ)))
            (20 * Real.sqrt ((1 : ℕ) : ℝ)) := by
  refine ⟨by omega, ?_⟩
  push_cast
  rw [Real.sqrt_one, mul_one]
  have hmax : max (5 * (1 : ℝ) ^ 2 / (2 * (500 : ℝ))) 20 = (20 : ℝ) :=
    max_eq_right (by norm_num)
  rw [hmax]
  norm_num

private def caterpillarAdj :
    Fin 5 ⊕ (Fin 4 ⊕ (Fin 5 × Fin 500)) →
    Fin 5 ⊕ (Fin 4 ⊕ (Fin 5 × Fin 500)) → Prop
  | .inl i, .inr (.inl j) => i.1 = j.1 ∨ i.1 = j.1 + 1
  | .inr (.inl j), .inl i => i.1 = j.1 ∨ i.1 = j.1 + 1
  | .inl i, .inr (.inr p) => i = p.1
  | .inr (.inr p), .inl i => p.1 = i
  | .inl _, .inl _ | .inr (.inl _), .inr (.inl _)
  | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _)
  | .inr (.inr _), .inr (.inr _) => False

/-- Concrete `(5, 2504)`-caterpillar (`5` roots in `I₁`, `4` internal bridge vertices and `2500`
leaves in `I₂`, `500` leaf children per vertex of `I₁`) exhibiting exact equality in the
non-center leaf-pair lower bound (`line 310`). -/
def balancedFiveBridgeCaterpillar :
    SimpleGraph (Fin 5 ⊕ (Fin 4 ⊕ (Fin 5 × Fin 500))) where
  Adj := caterpillarAdj
  symm.symm x y h := by
    rcases x with i | (j | p) <;> rcases y with i' | (j' | p') <;> simp_all [caterpillarAdj]
  loopless.irrefl x h := by
    rcases x with i | (j | p) <;> simp [caterpillarAdj] at h

@[simp] lemma balancedFiveBridgeCaterpillar_adj_inl_inr_inl (i : Fin 5) (j : Fin 4) :
    balancedFiveBridgeCaterpillar.Adj (.inl i) (.inr (.inl j)) ↔ i.1 = j.1 ∨ i.1 = j.1 + 1 :=
  Iff.rfl

@[simp] lemma balancedFiveBridgeCaterpillar_adj_inr_inl_inl (j : Fin 4) (i : Fin 5) :
    balancedFiveBridgeCaterpillar.Adj (.inr (.inl j)) (.inl i) ↔ i.1 = j.1 ∨ i.1 = j.1 + 1 :=
  Iff.rfl

@[simp] lemma balancedFiveBridgeCaterpillar_adj_inl_inr_inr (i : Fin 5) (p : Fin 5 × Fin 500) :
    balancedFiveBridgeCaterpillar.Adj (.inl i) (.inr (.inr p)) ↔ i = p.1 := Iff.rfl

@[simp] lemma balancedFiveBridgeCaterpillar_adj_inr_inr_inl (p : Fin 5 × Fin 500) (i : Fin 5) :
    balancedFiveBridgeCaterpillar.Adj (.inr (.inr p)) (.inl i) ↔ p.1 = i := Iff.rfl

@[simp] lemma balancedFiveBridgeCaterpillar_adj_inl_inl (i₁ i₂ : Fin 5) :
    balancedFiveBridgeCaterpillar.Adj (.inl i₁) (.inl i₂) ↔ False := Iff.rfl

@[simp] lemma balancedFiveBridgeCaterpillar_adj_inr_inr_gen
    (x y : Fin 4 ⊕ (Fin 5 × Fin 500)) :
    balancedFiveBridgeCaterpillar.Adj (.inr x) (.inr y) ↔ False := by
  rcases x with j₁ | p₁ <;> rcases y with j₂ | p₂ <;> rfl

private lemma balancedFiveBridgeCaterpillar_isTree : balancedFiveBridgeCaterpillar.IsTree := by
  have hreach_inl : ∀ k : ℕ, ∀ hk : k < 5,
      balancedFiveBridgeCaterpillar.Reachable (.inl ⟨k, hk⟩) (.inl ⟨0, by omega⟩) := by
    intro k; induction k with
    | zero => exact fun _ ↦ .refl _
    | succ k ih =>
      intro hk
      have hk' : k < 5 := by omega
      have h1 : balancedFiveBridgeCaterpillar.Adj (.inl ⟨k + 1, hk⟩) (.inr (.inl ⟨k, by omega⟩)) :=
        by simp
      have h2 : balancedFiveBridgeCaterpillar.Adj (.inr (.inl ⟨k, by omega⟩)) (.inl ⟨k, hk'⟩) :=
        by simp
      exact (Adj.reachable h1).trans ((Adj.reachable h2).trans (ih hk'))
  have hreach : ∀ v, balancedFiveBridgeCaterpillar.Reachable v (.inl ⟨0, by omega⟩)
    | .inl i => hreach_inl i.1 i.2
    | .inr (.inl j) =>
      (Adj.reachable (by simp : balancedFiveBridgeCaterpillar.Adj (.inr (.inl j))
          (.inl ⟨j.1, by omega⟩))).trans (hreach_inl j.1 (by omega))
    | .inr (.inr p) =>
      (Adj.reachable (by simp : balancedFiveBridgeCaterpillar.Adj (.inr (.inr p))
          (.inl p.1))).trans (hreach_inl p.1.1 p.1.2)
  refine ⟨⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩,
    isAcyclic_of_forall_adj_le_eq (fun v ↦ match v with
      | .inl i => 2 * i.1
      | .inr (.inl j) => 2 * j.1 + 1
      | .inr (.inr p) => 2 * p.1.1 + 10) ?_⟩
  intro v u w hvu hvw hfu hfw
  rcases v with i | (j | p)
  · rcases u with iu | (ju | pu) <;> rcases w with iw | (jw | pw) <;>
      simp only [balancedFiveBridgeCaterpillar_adj_inl_inl,
        balancedFiveBridgeCaterpillar_adj_inl_inr_inl,
        balancedFiveBridgeCaterpillar_adj_inl_inr_inr] at hvu hvw
    · dsimp at hfu hfw
      have h1 : ju.1 = jw.1 := by omega
      rw [Fin.ext h1]
    · subst hvw; dsimp at hfw; omega
    · subst hvu; dsimp at hfu; omega
    · subst hvu; dsimp at hfu; omega
  · rcases u with iu | (ju | pu) <;> rcases w with iw | (jw | pw) <;>
      simp only [balancedFiveBridgeCaterpillar_adj_inr_inl_inl,
        balancedFiveBridgeCaterpillar_adj_inr_inr_gen] at hvu hvw
    · dsimp at hfu hfw
      have h1 : iu.1 = iw.1 := by omega
      rw [Fin.ext h1]
  · rcases u with iu | (ju | pu) <;> rcases w with iw | (jw | pw) <;>
      simp only [balancedFiveBridgeCaterpillar_adj_inr_inr_inl,
        balancedFiveBridgeCaterpillar_adj_inr_inr_gen] at hvu hvw
    · rw [← hvu, ← hvw]

/-- **Erratum (`line 310`)**: `balancedFiveBridgeCaterpillar` is a genuine `(5, 2504)`-tree
with `500 * 5 ≤ 2504` and no center, yet picking `S = {1, 3}` gives exact equality
`∑ j ∈ S, ℓ j = (|L₂| - ℓ 0) / 2 = 1000` (so strict `>` fails). -/
theorem errata_noncenter_leaf_pair_equality_counterexample :
    let T := balancedFiveBridgeCaterpillar
    let I₁ : Set (Fin 5 ⊕ (Fin 4 ⊕ (Fin 5 × Fin 500))) := {v | v.isLeft}
    let I₂ : Set (Fin 5 ⊕ (Fin 4 ⊕ (Fin 5 × Fin 500))) := {v | v.isRight}
    IsUnbalancedTree T 5 2504 ∧ 500 * 5 ≤ 2504 ∧
      T.IsBipartiteWith I₁ I₂ ∧ I₁ ∪ I₂ = Set.univ ∧ I₁.ncard = 5 ∧ I₂.ncard = 2504 ∧
      (∀ c, ¬ IsTreeCenter T I₂ 2504 c) ∧
      ∃ s : Fin 5 ≃ I₁,
        Antitone (fun i : Fin 5 ↦
          (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard) ∧
        ∃ S : Finset (Fin 5),
          (∀ i : ℕ, ∀ hi : 2 * i + 1 < 5,
            (⟨2 * i, by omega⟩ : Fin 5) ∈ S ∨ (⟨2 * i + 1, hi⟩ : Fin 5) ∈ S) ∧
          let ℓ : Fin 5 → ℕ :=
            fun i ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard
          ¬ (((treeLeavesInPart₂ T I₂).ncard : ℝ) / 2 - (ℓ ⟨0, by omega⟩ : ℝ) / 2 <
            ∑ j ∈ S, (ℓ j : ℝ)) ∧
          ∑ j ∈ S, (ℓ j : ℝ) =
            ((treeLeavesInPart₂ T I₂).ncard : ℝ) / 2 - (ℓ ⟨0, by omega⟩ : ℝ) / 2 := by
  intro T I₁ I₂
  have hdisj : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun v h1 h2 ↦ by
    cases v <;> simp_all [I₁, I₂]
  have hcov : I₁ ∪ I₂ = Set.univ := by ext v; cases v <;> simp [I₁, I₂]
  have hBip : T.IsBipartiteWith I₁ I₂ := ⟨hdisj, fun {u v} huv ↦ by
    rcases u with i | (j | p) <;> rcases v with i' | (j' | p') <;> simp_all [T, I₁, I₂]⟩
  have hI₁_eq : I₁ = Sum.inl '' Set.univ := by ext v; cases v <;> simp [I₁]
  have hI₂_eq : I₂ = Sum.inr '' Set.univ := by ext v; cases v <;> simp [I₂]
  have hc₁ : I₁.ncard = 5 := by
    rw [hI₁_eq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc₂ : I₂.ncard = 2504 := by
    rw [hI₂_eq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hT : IsUnbalancedTree T 5 2504 :=
    ⟨balancedFiveBridgeCaterpillar_isTree, I₁, I₂, hBip, hcov, hdisj, hc₁, hc₂, by omega⟩
  have hL₂_eq : treeLeavesInPart₂ T I₂ =
      (fun p : Fin 5 × Fin 500 ↦ Sum.inr (.inr p)) '' Set.univ := by
    ext v; rcases v with i | (j | p)
    · simp [mem_treeLeavesInPart₂_iff, I₂]
    · simp only [mem_treeLeavesInPart₂_iff, I₂, Set.mem_ofPred_eq, Sum.isRight_inr, and_true,
        Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun hleaf ↦ ?_, fun ⟨_, h⟩ ↦ by cases h⟩
      have h1 : T.Adj (.inr (.inl j)) (.inl ⟨j.1, by omega⟩) := by simp [T]
      have h2 : T.Adj (.inr (.inl j)) (.inl ⟨j.1 + 1, by omega⟩) := by simp [T]
      have heq := hleaf.eq_of_adj h1 h2
      have hval := congrArg Fin.val (Sum.inl.inj heq)
      dsimp at hval; omega
    · simp only [mem_treeLeavesInPart₂_iff, I₂, Set.mem_ofPred_eq, Sum.isRight_inr, and_true,
        Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun _ ↦ ⟨p, rfl⟩, fun _ ↦ ⟨.inl p.1, by simp [T], fun w hw ↦ ?_⟩⟩
      rcases w with iw | (jw | pw) <;> simp_all [T]
  have hL₂_card : (treeLeavesInPart₂ T I₂).ncard = 2500 := by
    rw [hL₂_eq, Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hnbr_leaf : ∀ i : Fin 5,
      T.neighborSet (.inl i) ∩ treeLeavesInPart₂ T I₂ =
        (fun k : Fin 500 ↦ Sum.inr (.inr (i, k))) '' Set.univ := fun i ↦ by
    ext v; rw [hL₂_eq]
    rcases v with iv | (jv | ⟨iv, k⟩)
    · simp [T]
    · simp [T]
    · simp only [Set.mem_inter_iff, mem_neighborSet, T,
        balancedFiveBridgeCaterpillar_adj_inl_inr_inr,
        Set.mem_image, Set.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨hi, ⟨iv', k'⟩, h⟩ ↦ ⟨k', hi, (Prod.mk.inj h).2⟩,
        fun ⟨k', hi, hk⟩ ↦ ⟨hi, (i, k'), by rw [hi, hk]⟩⟩
  have hnbr_card : ∀ i : Fin 5,
      (T.neighborSet (.inl i) ∩ treeLeavesInPart₂ T I₂).ncard = 500 := fun i ↦ by
    rw [hnbr_leaf i, Set.ncard_image_of_injective _ (fun _ _ h ↦
      (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hno_center : ∀ c, ¬ IsTreeCenter T I₂ 2504 c := fun c hc ↦ by
    rw [isTreeCenter_iff] at hc
    rcases c with i | c₂
    · rw [hnbr_card i] at hc; norm_num at hc
    · have hemp : T.neighborSet (.inr c₂) ∩ treeLeavesInPart₂ T I₂ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hv, hvL⟩ ↦ by
          rw [hL₂_eq] at hvL
          obtain ⟨p, _, rfl⟩ := hvL
          exact absurd hv (by simp [T])
      rw [hemp, Set.ncard_empty] at hc; norm_num at hc
  let s : Fin 5 ≃ I₁ :=
    { toFun := fun i ↦ ⟨.inl i, by simp [I₁]⟩
      invFun := fun v ↦ match v with
        | ⟨.inl i, _⟩ => i
        | ⟨.inr _, hv⟩ => False.elim (by simp [I₁] at hv)
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by rcases v with ⟨i | _, hv⟩ <;> [rfl; simp [I₁] at hv] }
  have hanti : Antitone (fun i : Fin 5 ↦
      (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard) := fun i j _ ↦ by
    change (T.neighborSet (.inl j) ∩ treeLeavesInPart₂ T I₂).ncard ≤
      (T.neighborSet (.inl i) ∩ treeLeavesInPart₂ T I₂).ncard
    rw [hnbr_card i, hnbr_card j]
  let S : Finset (Fin 5) := {⟨1, by omega⟩, ⟨3, by omega⟩}
  have hS : ∀ i : ℕ, ∀ hi : 2 * i + 1 < 5,
      (⟨2 * i, by omega⟩ : Fin 5) ∈ S ∨ (⟨2 * i + 1, hi⟩ : Fin 5) ∈ S := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · right; simp [S]
    · right; simp [S]
  have hsum_eq : ∑ j ∈ S, ((T.neighborSet (s j).1 ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) =
      ((treeLeavesInPart₂ T I₂).ncard : ℝ) / 2 -
        ((T.neighborSet (s ⟨0, by omega⟩).1 ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) / 2 := by
    have h13 : (⟨1, by omega⟩ : Fin 5) ≠ ⟨3, by omega⟩ := by decide
    have hconst : ∀ j : Fin 5,
        ((T.neighborSet (s j).1 ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) = 500 := fun j ↦ by
      change ((T.neighborSet (.inl j) ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) = 500
      rw [hnbr_card j]; norm_num
    rw [Finset.sum_pair h13, hconst, hconst, hconst, hL₂_card]
    norm_num
  refine ⟨hT, by omega, hBip, hcov, hc₁, hc₂, hno_center, s, hanti, S, hS, ?_, hsum_eq⟩
  rw [hsum_eq]; exact lt_irrefl _

end NonVacuityAndErrata

end Papers.arxiv_2606_11410
