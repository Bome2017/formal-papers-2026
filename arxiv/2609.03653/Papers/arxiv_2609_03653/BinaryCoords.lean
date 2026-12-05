module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Constructions
public import Papers.arxiv_2609_03653.HarmonicLimits

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Binary Index Coordinates, Order Isomorphism, and Transported Topology

This module formalizes the binary coordinate map $\beta(\mathbf{k}) = \sum_{j=1}^{\infty}
2^{-s_j(\mathbf{k})}$ on infinite positive multi-indices $\mathbb{N} \to \mathbb{N}^+$ from
Sections 1, 4, and 5 of Jiangtao Li's paper *The derived set of multiple star polylogarithms*
(`arXiv:2609.03653`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Identification of the degree-$1$ coefficient $A_{\mathbf{p}}(1)$ and limiting coefficient
  $A_{\mathbf{k}}(1)$ with the finite and infinite binary coordinates (`coeffA_one_eq_sum_two_pow`,
  `infCoeffA_one_eq_binaryCoord`).
* Order-preserving bijection $\beta : (\mathbb{N} \to \mathbb{N}^+) \to (0, 1]$ with respect to
  the reverse-lexicographic order `revLexInf`, together with an explicit nonterminating binary
  expansion inverse `invBinaryCoord` and half-interval threshold characterizations for `admInfSet`
  and `twoOnesInf`.
* Wrapper type `BinaryIndex` carrying the topology transported from `Set.Ioc (0 : ℝ) 1` via
  `binaryCoord`, together with the homeomorphism `BinaryIndex.homeomorphIoc` and the cylinder
  interval characterization for finite prefixes.

## Source correspondence

Corresponds to Lemma `betamoment` (`\eqref{finitebeta}`, `\eqref{infinitebeta}`) in Section 4,
Proposition `binarycoordinate` and `\eqref{cylinderinterval}` in Section 5, and the transported
topology on $\widehat{\mathcal{T}}$ in Theorem `one` of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_03653

/-! ### Binary Coordinate Formula and Order Preservation (`Lemma betamoment`) -/

section BetaMoment

private lemma card_filter_fin_lt {r a : ℕ} (ha : a ≤ r) :
    (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < a).card = a := by
  have h : Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < a) =
      Finset.univ.map (Fin.castLEEmb ha) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [h, Finset.card_map, Finset.card_fin]

private def boundedAntitoneOneEquiv (r : ℕ) :
    MultipleZeta.BoundedAntitone r 1 ≃ Fin (r + 1) where
  toFun m := ⟨(Finset.univ.filter fun i : Fin r ↦ m.1 i = 1).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin r))⟩
  invFun l := ⟨fun i ↦ if (i : ℕ) < (l : ℕ) then 1 else 0, fun i j hij ↦ by
    dsimp only
    split_ifs with hj hi
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
    · exact Fin.zero_le _
    · exact le_rfl⟩
  left_inv m := by
    refine Subtype.ext (funext fun i ↦ ?_)
    set S := Finset.univ.filter fun j : Fin r ↦ m.1 j = 1
    have hcases : m.1 i = 0 ∨ m.1 i = 1 := by
      by_cases h0 : m.1 i = 0
      · exact Or.inl h0
      · have hlt2 : (m.1 i).val < 2 := (m.1 i).isLt
        have hne0 : (m.1 i).val ≠ 0 := Fin.val_ne_of_ne h0
        exact Or.inr (Fin.ext (show (m.1 i).val = (1 : Fin 2).val by simp; omega))
    change (if (i : ℕ) < S.card then (1 : Fin 2) else 0) = m.1 i
    rcases hcases with hi0 | hi1
    · have hsub : S ⊆ Finset.univ.filter fun j : Fin r ↦ (j : ℕ) < (i : ℕ) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        have hij : i ≤ j := Fin.le_def.mpr (not_lt.mp hle)
        have hm := m.2 hij
        rw [hi0, hj.2] at hm
        exact absurd hm (by decide)
      have hcard : S.card ≤ (i : ℕ) :=
        (Finset.card_le_card hsub).trans_eq (card_filter_fin_lt i.isLt.le)
      have hnot : ¬ (i : ℕ) < S.card := not_lt.mpr hcard
      simp [hnot, hi0]
    · have hsub : (Finset.univ.filter fun j : Fin r ↦ (j : ℕ) < (i : ℕ) + 1) ⊆ S := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hj.2)
        have hm := m.2 hji
        rw [hi1] at hm
        have hlt2 : (m.1 j).val < 2 := (m.1 j).isLt
        have hle1 : (1 : ℕ) ≤ (m.1 j).val := by simpa using Fin.le_def.mp hm
        exact Fin.ext (show (m.1 j).val = (1 : Fin 2).val by simp; omega)
      have hcard : (i : ℕ) + 1 ≤ S.card :=
        (card_filter_fin_lt i.isLt).symm.trans_le (Finset.card_le_card hsub)
      have hltS : (i : ℕ) < S.card := Nat.lt_of_succ_le hcard
      simp [hltS, hi1]
  right_inv l := by
    ext
    dsimp only
    have heq : (Finset.univ.filter fun i : Fin r ↦
        (if (i : ℕ) < (l : ℕ) then (1 : Fin 2) else 0) = 1) =
        Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < (l : ℕ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h]
    rw [heq, card_filter_fin_lt (Nat.lt_succ_iff.mp l.isLt)]

private lemma finPartialSum_eq_sum_fin (p : List ℕ+) {l : ℕ} (hl : l ≤ p.length) :
    finPartialSum p l =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p.length ↦ (i : ℕ) < l), (p[i] : ℕ) := by
  have hlist : (p.take l).map PNat.val =
      List.ofFn (fun j : Fin l ↦ (p[j.1]'(Nat.lt_of_lt_of_le j.isLt hl) : ℕ)) := by
    refine List.ext_getElem (by simp [Nat.min_eq_left hl]) fun i h1 h2 ↦ ?_
    simp
  have hmap : Finset.univ.filter (fun i : Fin p.length ↦ (i : ℕ) < l) =
      Finset.univ.map (Fin.castLEEmb hl) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [finPartialSum_def, hlist, List.sum_ofFn, hmap, Finset.sum_map]
  rfl

/-- For any finite positive index `p`, the degree-`1` Taylor coefficient `coeffA p 1` equals the
finite dyadic sum $\sum_{j=1}^{r} 2^{-s_j(\mathbf{p})}$. -/
theorem coeffA_one_eq_sum_two_pow (p : List ℕ+) :
    coeffA p 1 = ∑ j ∈ Finset.range p.length, ((2 : ℝ)⁻¹) ^ finPartialSum p (j + 1) := by
  cases p with
  | nil => simp
  | cons k₁ ks =>
    rw [coeffA_cons, ← (boundedAntitoneOneEquiv ks.length).symm.sum_comp]
    have hhead : 1 / (((1 : ℕ) + 1 : ℝ) ^ (k₁ : ℕ)) = ((2 : ℝ)⁻¹) ^ (k₁ : ℕ) := by
      rw [show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num, one_div, inv_pow]
    rw [hhead, Finset.mul_sum]
    have hterm : ∀ l : Fin (ks.length + 1),
        ((2 : ℝ)⁻¹) ^ (k₁ : ℕ) *
            ∏ i : Fin ks.length,
              1 / ((((boundedAntitoneOneEquiv ks.length).symm l).1 i : ℕ) + 1 : ℝ) ^
                (ks[i] : ℕ) =
          ((2 : ℝ)⁻¹) ^ finPartialSum (k₁ :: ks) ((l : ℕ) + 1) := by
      intro l
      have hprod : (∏ i : Fin ks.length,
          1 / ((((boundedAntitoneOneEquiv ks.length).symm l).1 i : ℕ) + 1 : ℝ) ^
            (ks[i] : ℕ)) =
          ((2 : ℝ)⁻¹) ^ finPartialSum ks l.1 := by
        have hstep : ∀ i : Fin ks.length,
            1 / ((((boundedAntitoneOneEquiv ks.length).symm l).1 i : ℕ) + 1 : ℝ) ^
              (ks[i] : ℕ) =
              if (i : ℕ) < (l : ℕ) then ((2 : ℝ)⁻¹) ^ (ks[i] : ℕ) else 1 := by
          intro i
          dsimp only [boundedAntitoneOneEquiv, Equiv.coe_fn_symm_mk]
          split_ifs with hi
          · simp only [Fin.val_one, Nat.cast_one]
            rw [show (1 + 1 : ℝ) = 2 by norm_num, one_div, inv_pow]
          · simp
        rw [Finset.prod_congr rfl fun i _ ↦ hstep i, Finset.prod_ite, Finset.prod_const_one,
          mul_one, Finset.prod_pow_eq_pow_sum,
          finPartialSum_eq_sum_fin ks (Nat.lt_succ_iff.mp l.isLt)]
      rw [hprod, ← pow_add, finPartialSum_cons_succ]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
    simpa [List.length_cons] using Fin.sum_univ_eq_sum_range
      (fun j ↦ ((2 : ℝ)⁻¹) ^ finPartialSum (k₁ :: ks) (j + 1)) (ks.length + 1)

private lemma summable_inv_two_pow_succ :
    Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1) := by
  have h : Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ'] using h.mul_left ((2 : ℝ)⁻¹)

private lemma tsum_inv_two_pow_succ :
    (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + 1)) = 1 := by
  have h : (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have h' : (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + 1)) =
      (2 : ℝ)⁻¹ * ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j := by
    simpa [pow_succ'] using
      tsum_mul_left (a := (2 : ℝ)⁻¹) (f := fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j)
  rw [h', h]
  norm_num

/-- The binary coordinate series $\sum_{j=0}^{\infty} 2^{-s_{j+1}(\mathbf{k})}$ is summable for
every infinite positive index `k`. -/
theorem summable_binaryCoord (k : ℕ → ℕ+) :
    Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum k (j + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun j ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) (le_infPartialSum k (j + 1)))
    summable_inv_two_pow_succ

/-- The limiting degree-`1` coefficient `infCoeffA k 1` equals `binaryCoord k`. -/
theorem infCoeffA_one_eq_binaryCoord (k : ℕ → ℕ+) : infCoeffA k 1 = binaryCoord k := by
  have h1 := tendsto_coeffA_infPrefix k 1
  have h2 := (summable_binaryCoord k).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hcongr : (fun r ↦ coeffA (infPrefix k (r + 1)) 1) =
      fun r ↦ ∑ j ∈ Finset.range (r + 1), ((2 : ℝ)⁻¹) ^ infPartialSum k (j + 1) := by
    funext r
    rw [coeffA_one_eq_sum_two_pow, infPrefix_length]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [finPartialSum_infPrefix k (r + 1) (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
  rw [hcongr] at h1
  rw [binaryCoord_def]
  exact tendsto_nhds_unique h1 h2

/-- The binary coordinate `binaryCoord k` is strictly positive for every `k : ℕ → ℕ+`. -/
theorem binaryCoord_pos (k : ℕ → ℕ+) : 0 < binaryCoord k := by
  rw [binaryCoord_def]
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ infPartialSum k (0 + 1))
    ((summable_binaryCoord k).le_tsum 0 fun _ _ ↦ by positivity)

/-- The binary coordinate `binaryCoord k` is bounded above by `1` for every `k : ℕ → ℕ+`. -/
theorem binaryCoord_le_one (k : ℕ → ℕ+) : binaryCoord k ≤ 1 := by
  rw [binaryCoord_def, ← tsum_inv_two_pow_succ]
  exact (summable_binaryCoord k).tsum_le_tsum
    (fun j ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) (le_infPartialSum k (j + 1)))
    summable_inv_two_pow_succ

private lemma infPartialSum_eq_of_eq_lt {k l : ℕ → ℕ+} {n : ℕ} (h : ∀ j < n, k j = l j)
    {m : ℕ} (hm : m ≤ n) : infPartialSum k m = infPartialSum l m := by
  rw [infPartialSum_def, infPartialSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [h j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)]

private lemma infPartialSum_add (k : ℕ → ℕ+) (r m : ℕ) :
    infPartialSum k (r + m) = infPartialSum k r + infPartialSum (fun t ↦ k (r + t)) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, infPartialSum_succ, ih, infPartialSum_succ, Nat.add_assoc]

private lemma le_infPartialSum_add (k : ℕ → ℕ+) (i m : ℕ) :
    infPartialSum k i + m ≤ infPartialSum k (i + m) := by
  rw [infPartialSum_add]
  exact Nat.add_le_add_left (le_infPartialSum (fun t ↦ k (i + t)) m) _

/-- Splitting `binaryCoord k` at prefix length `r` gives the prefix contribution `coeffA (infPrefix
k r) 1` plus `2^{-s_r(k)}` times the binary coordinate of the shifted tail. -/
theorem binaryCoord_split_prefix (k : ℕ → ℕ+) (r : ℕ) :
    binaryCoord k =
      coeffA (infPrefix k r) 1 +
        ((2 : ℝ)⁻¹) ^ infPartialSum k r * binaryCoord (fun m ↦ k (r + m)) := by
  rw [binaryCoord_def, ← (summable_binaryCoord k).sum_add_tsum_nat_add r]
  have hpre : (∑ j ∈ Finset.range r, ((2 : ℝ)⁻¹) ^ infPartialSum k (j + 1)) =
      coeffA (infPrefix k r) 1 := by
    rw [coeffA_one_eq_sum_two_pow, infPrefix_length]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [finPartialSum_infPrefix k r (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
  have htail : (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ infPartialSum k (m + r + 1)) =
      ((2 : ℝ)⁻¹) ^ infPartialSum k r * binaryCoord (fun m ↦ k (r + m)) := by
    rw [binaryCoord_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← pow_add, ← infPartialSum_add, show m + r + 1 = r + (m + 1) by omega]
  rw [hpre, htail]

/-- One-step recurrence for `binaryCoord` splitting off the first component `k 0`. -/
theorem binaryCoord_eq_pow_mul_one_add (k : ℕ → ℕ+) :
    binaryCoord k = ((2 : ℝ)⁻¹) ^ (k 0 : ℕ) * (1 + binaryCoord (fun j ↦ k (j + 1))) := by
  have h := binaryCoord_split_prefix k 1
  have h1 : coeffA (infPrefix k 1) 1 = ((2 : ℝ)⁻¹) ^ (k 0 : ℕ) := by
    rw [coeffA_one_eq_sum_two_pow, infPrefix_length, Finset.sum_range_one,
      finPartialSum_infPrefix k 1 (0 + 1) le_rfl, infPartialSum_succ, infPartialSum_zero,
      Nat.zero_add]
  have hs : infPartialSum k 1 = (k 0 : ℕ) := by simp
  have hk : (fun m ↦ k (1 + m)) = fun j ↦ k (j + 1) := by funext j; rw [Nat.add_comm]
  rw [h1, hs, hk] at h
  linarith

/-- The binary coordinate of the constant-one sequence `fun _ ↦ 1` is `1`. -/
theorem binaryCoord_const_one : binaryCoord (fun _ : ℕ ↦ (1 : ℕ+)) = 1 := by
  rw [binaryCoord_def]
  have h : (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum (fun _ : ℕ ↦ (1 : ℕ+)) (j + 1)) =
      fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1) := by
    funext j
    have hs : ∀ n, infPartialSum (fun _ : ℕ ↦ (1 : ℕ+)) n = n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [infPartialSum_succ, ih]; rfl
    rw [hs]
  rw [h, tsum_inv_two_pow_succ]

/-- The binary coordinate of `twoOnesInf` equals `1 / 2`. -/
theorem binaryCoord_twoOnesInf : binaryCoord twoOnesInf = 1 / 2 := by
  rw [binaryCoord_eq_pow_mul_one_add, twoOnesInf_zero]
  have htail : (fun j ↦ twoOnesInf (j + 1)) = fun _ ↦ 1 := funext twoOnesInf_succ
  rw [htail, binaryCoord_const_one]
  norm_num

private lemma tsum_inv_two_pow_ge_add_le {k : ℕ → ℕ+} {i S : ℕ}
    (hS : S + 1 ≤ infPartialSum k (i + 1)) :
    (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ infPartialSum k (i + m + 1)) ≤ ((2 : ℝ)⁻¹) ^ S := by
  have hsum : Summable fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum k (i + m + 1) :=
    (summable_binaryCoord k).comp_injective (add_right_injective i)
  have hgsum : Summable fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ (S + 1 + m) := by
    have h0 : Summable fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_add] using h0.mul_left (((2 : ℝ)⁻¹) ^ (S + 1))
  have hle : ∀ m : ℕ, ((2 : ℝ)⁻¹) ^ infPartialSum k (i + m + 1) ≤ ((2 : ℝ)⁻¹) ^ (S + 1 + m) :=
    fun m ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) <| by
      have hm := le_infPartialSum_add k (i + 1) m
      rw [show i + 1 + m = i + m + 1 by omega] at hm
      omega
  refine (hsum.tsum_le_tsum hle hgsum).trans_eq ?_
  simp_rw [pow_add]
  have ht : (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [tsum_mul_left, ht]
  ring

/-- Strict reverse-lexicographic order `revLexInf k l` reverses strictly under `binaryCoord`. -/
theorem binaryCoord_lt_of_revLexInf {k l : ℕ → ℕ+} (h : revLexInf k l) :
    binaryCoord l < binaryCoord k := by
  obtain ⟨i, hi_eq, hi_lt⟩ := revLexInf_iff.mp h
  have hkl : infPartialSum k i = infPartialSum l i := infPartialSum_eq_of_eq_lt hi_eq le_rfl
  have hS : infPartialSum k (i + 1) + 1 ≤ infPartialSum l (i + 1) := by
    rw [infPartialSum_succ, infPartialSum_succ, hkl]
    have hki : (k i : ℕ) + 1 ≤ (l i : ℕ) := hi_lt
    omega
  have hsplitK := (summable_binaryCoord k).sum_add_tsum_nat_add (i + 1)
  have hsplitL := (summable_binaryCoord l).sum_add_tsum_nat_add i
  rw [binaryCoord_def k, binaryCoord_def l, ← hsplitL, ← hsplitK, Finset.sum_range_succ]
  have hpre : (∑ j ∈ Finset.range i, ((2 : ℝ)⁻¹) ^ infPartialSum l (j + 1)) =
      ∑ j ∈ Finset.range i, ((2 : ℝ)⁻¹) ^ infPartialSum k (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [infPartialSum_eq_of_eq_lt (fun m hm ↦ (hi_eq m hm).symm)
        (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
  have htailL : (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ infPartialSum l (m + i + 1)) ≤
      ((2 : ℝ)⁻¹) ^ infPartialSum k (i + 1) := by
    have heq : (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum l (m + i + 1)) =
        fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum l (i + m + 1) :=
      funext fun m ↦ by rw [Nat.add_comm m i]
    rw [heq]
    exact tsum_inv_two_pow_ge_add_le hS
  have htailK_pos : 0 < ∑' m : ℕ, ((2 : ℝ)⁻¹) ^ infPartialSum k (m + (i + 1) + 1) := by
    have hsum : Summable fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum k (m + (i + 1) + 1) :=
      (summable_binaryCoord k).comp_injective (add_left_injective (i + 1))
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ infPartialSum k (0 + (i + 1) + 1))
      (hsum.le_tsum 0 fun _ _ ↦ by positivity)
  rw [hpre]
  linarith

end BetaMoment

/-! ### Order-Preserving Bijection and Explicit Inverse (`Proposition binarycoordinate`) -/

section BinaryCoordinate

/-- The map `binaryCoord` reverses `revLexInf` into `<` on `ℝ` bi-implicationally. -/
theorem revLexInf_iff_binaryCoord_lt {k l : ℕ → ℕ+} :
    revLexInf k l ↔ binaryCoord l < binaryCoord k := by
  refine ⟨binaryCoord_lt_of_revLexInf, fun hlt ↦ ?_⟩
  rcases revLexInf_trichotomous k l with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (binaryCoord_lt_of_revLexInf h) (lt_asymm hlt)

/-- The binary coordinate map `binaryCoord : (ℕ → ℕ+) → ℝ` is injective. -/
theorem binaryCoord_injective : Function.Injective binaryCoord := by
  intro k l h
  rcases revLexInf_trichotomous k l with hkl | heq | hlk
  · exact absurd h (binaryCoord_lt_of_revLexInf hkl).ne'
  · exact heq
  · exact absurd h (binaryCoord_lt_of_revLexInf hlk).ne

private lemma exists_half_pow_succ_lt {x : ℝ} (hx : 0 < x) :
    ∃ m : ℕ, ((2 : ℝ)⁻¹) ^ (m + 1) < x := by
  have ht : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hx)).exists_forall_of_atTop
  exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩

private noncomputable def firstGap (x : ℝ) : ℕ+ :=
  ⟨if hx : 0 < x then Nat.find (exists_half_pow_succ_lt hx) + 1 else 1, by
    by_cases hx : 0 < x
    · rw [dite_eq_left_of_eq_true (eq_true hx)]
      exact Nat.succ_pos _
    · rw [dite_eq_right_of_eq_false (eq_false hx)]
      exact Nat.one_pos⟩

private lemma inv_two_pow_firstGap_lt {x : ℝ} (hx : 0 < x) :
    ((2 : ℝ)⁻¹) ^ (firstGap x : ℕ) < x := by
  have hfg : (firstGap x : ℕ) = Nat.find (exists_half_pow_succ_lt hx) + 1 := by
    simp only [firstGap, PNat.mk_coe, dite_eq_left_of_eq_true (eq_true hx)]
  rw [hfg]
  exact Nat.find_spec (exists_half_pow_succ_lt hx)

private lemma le_inv_two_pow_firstGap_sub_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ≤ ((2 : ℝ)⁻¹) ^ ((firstGap x : ℕ) - 1) := by
  have hfg : (firstGap x : ℕ) = Nat.find (exists_half_pow_succ_lt hx0) + 1 := by
    simp only [firstGap, PNat.mk_coe, dite_eq_left_of_eq_true (eq_true hx0)]
  rw [hfg, Nat.add_sub_cancel]
  cases hm : Nat.find (exists_half_pow_succ_lt hx0) with
  | zero => simpa using hx1
  | succ m' =>
    have hmin := Nat.find_min (exists_half_pow_succ_lt hx0)
      (show m' < Nat.find (exists_half_pow_succ_lt hx0) by omega)
    exact not_lt.mp hmin

private noncomputable def binaryRem (b : ℝ) : ℕ → ℝ
  | 0 => b
  | j + 1 => (2 : ℝ) ^ (firstGap (binaryRem b j) : ℕ) * binaryRem b j - 1

private lemma binaryRem_mem_Ioc {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) (j : ℕ) :
    binaryRem b j ∈ Set.Ioc (0 : ℝ) 1 := by
  induction j with
  | zero => exact hb
  | succ j ih =>
    rcases ih with ⟨hx0, hx1⟩
    set e := (firstGap (binaryRem b j) : ℕ)
    have he1 : 1 ≤ e := (firstGap (binaryRem b j)).2
    have hlt := inv_two_pow_firstGap_lt hx0
    have hle := le_inv_two_pow_firstGap_sub_one hx0 hx1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hmul_lt : 1 < (2 : ℝ) ^ e * binaryRem b j := by
      have h1 : (2 : ℝ) ^ e * ((2 : ℝ)⁻¹) ^ e = 1 := by rw [← mul_pow]; norm_num
      nlinarith [mul_lt_mul_of_pos_left hlt hpow_pos]
    have hmul_le : (2 : ℝ) ^ e * binaryRem b j ≤ 2 := by
      have hpow_eq : (2 : ℝ) ^ e * ((2 : ℝ)⁻¹) ^ (e - 1) = 2 := by
        calc (2 : ℝ) ^ e * ((2 : ℝ)⁻¹) ^ (e - 1)
            = (2 : ℝ) ^ ((e - 1) + 1) * ((2 : ℝ)⁻¹) ^ (e - 1) := by rw [Nat.sub_add_cancel he1]
          _ = 2 * ((2 : ℝ) ^ (e - 1) * ((2 : ℝ)⁻¹) ^ (e - 1)) := by rw [pow_succ']; ring
          _ = 2 := by rw [← mul_pow]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hle hpow_pos.le]
    rw [binaryRem]
    exact ⟨by linarith, by linarith⟩

/-- Explicit nonterminating binary expansion inverse of `binaryCoord` on `(0, 1]`. -/
noncomputable def invBinaryCoord (b : ℝ) (j : ℕ) : ℕ+ :=
  firstGap (binaryRem b j)

private lemma binaryRem_eq_inv_two_pow_mul (b : ℝ) (j : ℕ) :
    binaryRem b j = ((2 : ℝ)⁻¹) ^ (invBinaryCoord b j : ℕ) * (1 + binaryRem b (j + 1)) := by
  rw [binaryRem, invBinaryCoord]
  have h1 : ((2 : ℝ)⁻¹) ^ (firstGap (binaryRem b j) : ℕ) *
      (2 : ℝ) ^ (firstGap (binaryRem b j) : ℕ) = 1 := by
    rw [← mul_pow]; norm_num
  calc binaryRem b j
      = 1 * binaryRem b j := (one_mul _).symm
    _ = ((2 : ℝ)⁻¹) ^ (firstGap (binaryRem b j) : ℕ) *
          ((2 : ℝ) ^ (firstGap (binaryRem b j) : ℕ) * binaryRem b j) := by
        rw [← mul_assoc, h1, one_mul]
    _ = ((2 : ℝ)⁻¹) ^ (firstGap (binaryRem b j) : ℕ) *
          (1 + ((2 : ℝ) ^ (firstGap (binaryRem b j) : ℕ) * binaryRem b j - 1)) := by ring

private lemma eq_sum_invBinaryCoord_add_rem (b : ℝ) (n : ℕ) :
    b = (∑ j ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) (j + 1)) +
          ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) n * binaryRem b n := by
  induction n with
  | zero => simp [binaryRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, infPartialSum_succ, add_assoc]
    refine ih.trans ?_
    congr 1
    rw [binaryRem_eq_inv_two_pow_mul b n, ← mul_assoc, ← pow_add, mul_add, mul_one]

/-- On `(0, 1]`, `invBinaryCoord` is a right inverse to `binaryCoord`. -/
theorem binaryCoord_invBinaryCoord {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    binaryCoord (invBinaryCoord b) = b := by
  have hsum : Tendsto (fun n ↦
      ∑ j ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) (j + 1))
      atTop (𝓝 (binaryCoord (invBinaryCoord b))) := by
    rw [binaryCoord_def]
    exact (summable_binaryCoord (invBinaryCoord b)).hasSum.tendsto_sum_nat
  have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hrem : Tendsto (fun n ↦
      ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) n * binaryRem b n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hpow
    · exact mul_nonneg (by positivity) (binaryRem_mem_Ioc hb n).1.le
    · calc ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) n * binaryRem b n
          ≤ ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) n * 1 :=
            mul_le_mul_of_nonneg_left (binaryRem_mem_Ioc hb n).2 (by positivity)
        _ = ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) n := mul_one _
        _ ≤ ((2 : ℝ)⁻¹) ^ n :=
            pow_le_pow_of_le_one (by positivity) (by norm_num)
              (le_infPartialSum (invBinaryCoord b) n)
  have htot := hsum.add hrem
  have hconst : (fun n ↦
      (∑ j ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) (j + 1)) +
        ((2 : ℝ)⁻¹) ^ infPartialSum (invBinaryCoord b) n * binaryRem b n) = fun _ ↦ b :=
    funext fun n ↦ (eq_sum_invBinaryCoord_add_rem b n).symm
  rw [hconst, add_zero] at htot
  exact tendsto_nhds_unique htot tendsto_const_nhds

/-- `invBinaryCoord` is a left inverse to `binaryCoord` on all of `ℕ → ℕ+`. -/
theorem invBinaryCoord_binaryCoord (k : ℕ → ℕ+) :
    invBinaryCoord (binaryCoord k) = k :=
  binaryCoord_injective (binaryCoord_invBinaryCoord ⟨binaryCoord_pos k, binaryCoord_le_one k⟩)

/-- At `b = 1`, `invBinaryCoord 1` returns the constant-one sequence `fun _ ↦ 1`. -/
theorem invBinaryCoord_one : invBinaryCoord 1 = fun _ : ℕ ↦ (1 : ℕ+) := by
  rw [← binaryCoord_const_one, invBinaryCoord_binaryCoord]

/-- At `b = 1 / 2`, `invBinaryCoord (1 / 2)` returns `twoOnesInf = (2, 1, 1, ...)`. -/
theorem invBinaryCoord_one_half : invBinaryCoord (1 / 2) = twoOnesInf := by
  rw [← binaryCoord_twoOnesInf, invBinaryCoord_binaryCoord]

/-- `binaryCoord` restricts to a bijection from `Set.univ` onto `Set.Ioc (0 : ℝ) 1`. -/
theorem binaryCoord_bijOn : Set.BijOn binaryCoord Set.univ (Set.Ioc (0 : ℝ) 1) :=
  ⟨fun k _ ↦ ⟨binaryCoord_pos k, binaryCoord_le_one k⟩,
   fun _ _ _ _ h ↦ binaryCoord_injective h,
   fun b hb ↦ ⟨invBinaryCoord b, Set.mem_univ _, binaryCoord_invBinaryCoord hb⟩⟩

/-- `1 / 2 < binaryCoord k` holds if and only if `k 0 = 1`. -/
theorem one_half_lt_binaryCoord_iff (k : ℕ → ℕ+) :
    1 / 2 < binaryCoord k ↔ k 0 = 1 := by
  rw [binaryCoord_eq_pow_mul_one_add]
  have htail_pos : 0 < binaryCoord (fun j ↦ k (j + 1)) := binaryCoord_pos _
  have htail_le : binaryCoord (fun j ↦ k (j + 1)) ≤ 1 := binaryCoord_le_one _
  constructor
  · intro hlt
    by_contra hne
    have hk0 : 2 ≤ (k 0 : ℕ) := by
      have : (k 0 : ℕ) ≠ 1 := fun h ↦ hne (Subtype.ext h)
      have : 1 ≤ (k 0 : ℕ) := (k 0).2
      omega
    have hpow : ((2 : ℝ)⁻¹) ^ (k 0 : ℕ) ≤ 1 / 4 := by
      calc ((2 : ℝ)⁻¹) ^ (k 0 : ℕ) ≤ ((2 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hk0
        _ = 1 / 4 := by norm_num
    linarith [mul_le_mul hpow (by linarith : 1 + binaryCoord (fun j ↦ k (j + 1)) ≤ 2)
      (by linarith) (by positivity)]
  · intro hk0
    rw [hk0]
    simp only [PNat.val_ofNat, pow_one]
    linarith

/-- `binaryCoord k = 1 / 2` holds if and only if `k = twoOnesInf`. -/
theorem binaryCoord_eq_one_half_iff (k : ℕ → ℕ+) :
    binaryCoord k = 1 / 2 ↔ k = twoOnesInf :=
  ⟨fun h ↦ binaryCoord_injective (h.trans binaryCoord_twoOnesInf.symm),
   fun h ↦ h ▸ binaryCoord_twoOnesInf⟩

/-- `binaryCoord k < 1 / 2` holds if and only if `k ∈ admInfSet`. -/
theorem binaryCoord_lt_one_half_iff (k : ℕ → ℕ+) :
    binaryCoord k < 1 / 2 ↔ k ∈ admInfSet := by
  rw [mem_admInfSet_iff, ne_eq, ← binaryCoord_eq_one_half_iff]
  have hk0 : 2 ≤ (k 0 : ℕ) ↔ ¬ 1 / 2 < binaryCoord k := by
    rw [one_half_lt_binaryCoord_iff]
    have hpos : 1 ≤ (k 0 : ℕ) := (k 0).2
    constructor
    · intro h2 h1
      have hval : (k 0 : ℕ) = 1 := congrArg PNat.val h1
      omega
    · intro hne
      have hne1 : (k 0 : ℕ) ≠ 1 := fun h ↦ hne (Subtype.ext h)
      omega
  rw [hk0]
  constructor
  · intro h
    exact ⟨not_lt.mpr h.le, h.ne⟩
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne (not_lt.mp h1) h2

end BinaryCoordinate

/-! ### Transported Topology on `BinaryIndex` and Prefix Cylinders -/

section TransportedTopology

/-- Wrapper type for infinite positive multi-indices `ℕ → ℕ+`, used to equip infinite indices with
the topology transported from `Set.Ioc (0 : ℝ) 1` via `binaryCoord` without adding an orphan
`TopologicalSpace` instance on `ℕ → ℕ+`. -/
@[ext]
structure BinaryIndex where
  /-- The underlying infinite positive integer sequence. -/
  val : ℕ → ℕ+

/-- The canonical embedding `BinaryIndex → Set.Ioc (0 : ℝ) 1` induced by `binaryCoord`. -/
def BinaryIndex.toIoc (x : BinaryIndex) : Set.Ioc (0 : ℝ) 1 :=
  ⟨binaryCoord x.val, binaryCoord_pos x.val, binaryCoord_le_one x.val⟩

/-- Unapplied definitional characterization of `BinaryIndex.toIoc`. -/
theorem BinaryIndex.toIoc_def (x : BinaryIndex) :
    x.toIoc = ⟨binaryCoord x.val, binaryCoord_pos x.val, binaryCoord_le_one x.val⟩ := by
  rw [BinaryIndex.toIoc]

/-- Real coercion of `BinaryIndex.toIoc x` is `binaryCoord x.val`. -/
@[simp]
theorem BinaryIndex.coe_toIoc (x : BinaryIndex) : (x.toIoc : ℝ) = binaryCoord x.val := by
  rw [BinaryIndex.toIoc_def]

/-- Topology on `BinaryIndex` induced from `Set.Ioc (0 : ℝ) 1` along `BinaryIndex.toIoc`. -/
instance BinaryIndex.instTopologicalSpace : TopologicalSpace BinaryIndex :=
  TopologicalSpace.induced BinaryIndex.toIoc inferInstance

/-- `BinaryIndex` is nonempty, witnessed by the constant-one sequence `fun _ ↦ 1`. -/
instance BinaryIndex.instNonempty : Nonempty BinaryIndex :=
  ⟨⟨fun _ ↦ 1⟩⟩

/-- `BinaryIndex.toIoc` is a topological inducing map. -/
theorem BinaryIndex.isInducing_toIoc : Topology.IsInducing BinaryIndex.toIoc :=
  ⟨rfl⟩

/-- `BinaryIndex` is homeomorphic to `Set.Ioc (0 : ℝ) 1` via `binaryCoord` and
`invBinaryCoord`. -/
def BinaryIndex.homeomorphIoc : BinaryIndex ≃ₜ Set.Ioc (0 : ℝ) 1 where
  toFun := BinaryIndex.toIoc
  invFun b := ⟨invBinaryCoord (b : ℝ)⟩
  left_inv x := BinaryIndex.ext (invBinaryCoord_binaryCoord x.val)
  right_inv b := Subtype.ext (binaryCoord_invBinaryCoord b.2)
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    have hid : BinaryIndex.toIoc ∘
        (fun b : Set.Ioc (0 : ℝ) 1 ↦ (⟨invBinaryCoord (b : ℝ)⟩ : BinaryIndex)) = id :=
      funext fun b ↦ Subtype.ext (binaryCoord_invBinaryCoord b.2)
    rw [hid]
    exact continuous_id

/-- Applying `BinaryIndex.homeomorphIoc` returns `BinaryIndex.toIoc`. -/
@[simp]
theorem BinaryIndex.homeomorphIoc_apply (x : BinaryIndex) :
    BinaryIndex.homeomorphIoc x = x.toIoc := by
  simp [BinaryIndex.homeomorphIoc]

/-- Applying the inverse `BinaryIndex.homeomorphIoc.symm` wraps `invBinaryCoord (b : ℝ)`. -/
@[simp]
theorem BinaryIndex.homeomorphIoc_symm_apply (b : Set.Ioc (0 : ℝ) 1) :
    BinaryIndex.homeomorphIoc.symm b = ⟨invBinaryCoord (b : ℝ)⟩ := by
  simp [BinaryIndex.homeomorphIoc]

/-- `BinaryIndex` is Hausdorff (`T2Space`), via `BinaryIndex.homeomorphIoc`. -/
instance BinaryIndex.instT2Space : T2Space BinaryIndex :=
  BinaryIndex.homeomorphIoc.isEmbedding.t2Space

private def upperExt (p : List ℕ+) : ℕ → ℕ+ :=
  fun j ↦ if hj : j < p.length then p[j] else 1

private lemma infPrefix_upperExt (p : List ℕ+) :
    infPrefix (upperExt p) p.length = p :=
  List.ext_getElem (infPrefix_length _ _) fun i _ hi ↦ by
    rw [infPrefix_getElem]
    simp [upperExt, hi]

private lemma binaryCoord_upperExt (p : List ℕ+) :
    binaryCoord (upperExt p) =
      coeffA p 1 + ((2 : ℝ)⁻¹) ^ finPartialSum p p.length := by
  have h := binaryCoord_split_prefix (upperExt p) p.length
  have htail : (fun m ↦ upperExt p (p.length + m)) = fun _ ↦ 1 := by
    funext m
    simp [upperExt]
  rw [infPrefix_upperExt, htail, binaryCoord_const_one, mul_one,
    ← finPartialSum_infPrefix (upperExt p) p.length p.length le_rfl, infPrefix_upperExt] at h
  exact h

/-- Cylinder interval characterization: `binaryCoord k` lies in the half-open interval
$\left(b_{\mathbf{p}}, b_{\mathbf{p}} + 2^{-s_r(\mathbf{p})}\right]$ if and only if
`infPrefix k p.length = p`. -/
theorem binaryCoord_mem_Ioc_cylinder (p : List ℕ+) (k : ℕ → ℕ+) :
    binaryCoord k ∈
        Set.Ioc (coeffA p 1) (coeffA p 1 + ((2 : ℝ)⁻¹) ^ finPartialSum p p.length) ↔
      infPrefix k p.length = p := by
  constructor
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    have hex : ∃ j : ℕ, j < p.length ∧ k j ≠ p[j]? := by
      by_contra hno
      push Not at hno
      apply hne
      refine List.ext_getElem (infPrefix_length _ _) fun j _ hj ↦ ?_
      rw [infPrefix_getElem]
      have h := hno j hj
      rw [List.getElem?_eq_getElem hj] at h
      exact Option.some.inj h
    have hex' : ∃ j : ℕ, ∃ hj : j < p.length, k j ≠ p[j] := by
      obtain ⟨j, hj, hkj⟩ := hex
      rw [List.getElem?_eq_getElem hj] at hkj
      exact ⟨j, hj, fun heq ↦ hkj (congrArg some heq)⟩
    classical
    set i := Nat.find hex'
    obtain ⟨hi_lt_raw, hi_ne_raw⟩ := Nat.find_spec hex'
    have hi_lt : i < p.length := hi_lt_raw
    have hi_ne : k i ≠ p[i] := hi_ne_raw
    have hi_eq : ∀ j < i, k j = upperExt p j := fun j hj ↦ by
      have hj_lt : j < p.length := hj.trans hi_lt
      have hmin : ¬ ∃ h' : j < p.length, k j ≠ p[j] := Nat.find_min hex' hj
      push Not at hmin
      simp [upperExt, hj_lt, hmin hj_lt]
    have hupper : upperExt p i = p[i] := by
      rw [upperExt, dite_eq_left_of_eq_true (eq_true hi_lt)]
    rcases lt_or_gt_of_ne (hupper.symm ▸ hi_ne) with hlt | hgt
    · have hrev : revLexInf k (upperExt p) := revLexInf_iff.mpr ⟨i, hi_eq, hlt⟩
      have hbc := binaryCoord_lt_of_revLexInf hrev
      rw [binaryCoord_upperExt] at hbc
      exact absurd hbc (not_lt.mpr hhi)
    · have hS : infPartialSum (upperExt p) (i + 1) + 1 ≤ infPartialSum k (i + 1) := by
        rw [infPartialSum_succ, infPartialSum_succ,
          infPartialSum_eq_of_eq_lt hi_eq le_rfl]
        have hlt' : (upperExt p i : ℕ) < (k i : ℕ) := hgt
        omega
      have hsplitK := (summable_binaryCoord k).sum_add_tsum_nat_add i
      have hpre : (∑ j ∈ Finset.range i, ((2 : ℝ)⁻¹) ^ infPartialSum k (j + 1)) =
          ∑ j ∈ Finset.range i, ((2 : ℝ)⁻¹) ^ infPartialSum (upperExt p) (j + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [infPartialSum_eq_of_eq_lt hi_eq (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
      have htailK : (∑' m : ℕ, ((2 : ℝ)⁻¹) ^ infPartialSum k (m + i + 1)) ≤
          ((2 : ℝ)⁻¹) ^ infPartialSum (upperExt p) (i + 1) := by
        have heq : (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum k (m + i + 1)) =
            fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ infPartialSum k (i + m + 1) :=
          funext fun m ↦ by rw [Nat.add_comm m i]
        rw [heq]
        exact tsum_inv_two_pow_ge_add_le hS
      have hcoeff :
          (∑ j ∈ Finset.range i, ((2 : ℝ)⁻¹) ^ infPartialSum (upperExt p) (j + 1)) +
              ((2 : ℝ)⁻¹) ^ infPartialSum (upperExt p) (i + 1) ≤
            coeffA p 1 := by
        rw [← Finset.sum_range_succ, coeffA_one_eq_sum_two_pow]
        have hcongr : (∑ j ∈ Finset.range p.length, ((2 : ℝ)⁻¹) ^ finPartialSum p (j + 1)) =
            ∑ j ∈ Finset.range p.length, ((2 : ℝ)⁻¹) ^ infPartialSum (upperExt p) (j + 1) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hfin : finPartialSum p (j + 1) = infPartialSum (upperExt p) (j + 1) := by
              conv_lhs => rw [← infPrefix_upperExt p]
              exact finPartialSum_infPrefix (upperExt p) p.length (j + 1)
                (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
            rw [hfin]
        rw [hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt hi_lt)) fun _ _ _ ↦ by positivity
      have hle_b : binaryCoord k ≤ coeffA p 1 := by
        rw [binaryCoord_def, ← hsplitK, hpre]
        linarith
      exact absurd hlo (not_lt.mpr hle_b)
  · intro hpre
    have hsplit := binaryCoord_split_prefix k p.length
    rw [hpre, ← finPartialSum_infPrefix k p.length p.length le_rfl, hpre] at hsplit
    have hpos : 0 < binaryCoord (fun m ↦ k (p.length + m)) := binaryCoord_pos _
    have hle : binaryCoord (fun m ↦ k (p.length + m)) ≤ 1 := binaryCoord_le_one _
    have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ finPartialSum p p.length := by positivity
    rw [hsplit]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Specialization of `binaryCoord_mem_Ioc_cylinder` to the length-`r` prefix `infPrefix k₀ r`. -/
theorem binaryCoord_mem_Ioc_infPrefix (k₀ k : ℕ → ℕ+) (r : ℕ) :
    binaryCoord k ∈
        Set.Ioc (coeffA (infPrefix k₀ r) 1)
          (coeffA (infPrefix k₀ r) 1 + ((2 : ℝ)⁻¹) ^ infPartialSum k₀ r) ↔
      infPrefix k r = infPrefix k₀ r := by
  have h := binaryCoord_mem_Ioc_cylinder (infPrefix k₀ r) k
  rwa [infPrefix_length, finPartialSum_infPrefix k₀ r r le_rfl] at h

end TransportedTopology

end Papers.arxiv_2609_03653

end
