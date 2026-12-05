module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2610_10973.OrbitHypergraph
public import Papers.arxiv_2610_10973.SemiregularBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Main `G`-Invariant Erdős--Hanani Theorems, Semiregular Dichotomy, and `2`-Group Obstructions

Establishes the main packing theorems for `arXiv:2610.10973`: the general `G`-invariant
Erdős--Hanani theorem (`le_freeInvariantPackingNum_of_packingBeta_le`), Rödl's theorem via the
trivial-group specialization (`packingNum_ge_of_card_ge`, `tendsto_packingNum_div_choose`), the
semiregular Erdős--Hanani theorem (`le_freeInvariantPackingNum_of_isCancelSMul`), the semiregular
asymptotic dichotomy (`tendsto_freeInvariantPackingNum_div_choose_iff`,
`tendsto_freeInvariantPackingNum_two_div_choose_iff`,
`tendsto_freeInvariantPackingNum_div_choose_of_three_le`), asymptotic optimality for semiregular
groups with at most three involutions (`freeInvariantPackingNum_bounds_of_involutionCount_le_three`,
`tendsto_freeInvariantPackingNum_of_involutionCount_le_three`), the elementary abelian `2`-group
obstruction on `Fin a → ZMod 2` (`nonFreeSubsetCount_fin_zmod_two_two`,
`freeInvariantPackingNum_fin_zmod_two_eq_zero`,
`eq_empty_of_isTPacking_isInvariant_fin_zmod_two`, `tendsto_packingNum_fin_zmod_two_div_choose`),
and concrete realizations on `ZMod v` and `Fin 2 → ZMod 2`.

The general `G`-invariant Erdős--Hanani theorem and its asymptotic corollaries depend on Kahn's
chromatic index pillar (`MultiHypergraph.kahn_chromaticIndex`); all finite-combinatorial identities
(`rdiv_pow_le_choose`, `freeInvariantPackingNum_of_subsingleton`,
`nonFreeSubsetCount_fin_zmod_two_two`, `freeInvariantPackingNum_fin_zmod_two_eq_zero`, and
`eq_empty_of_isTPacking_isInvariant_fin_zmod_two`) hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_10973.rdiv_pow_le_choose`,
  `Papers.arxiv_2610_10973.le_freeInvariantPackingNum_of_packingBeta_le`
- `Papers.arxiv_2610_10973.freeInvariantPackingNum_of_subsingleton`,
  `Papers.arxiv_2610_10973.packingNum_ge_of_card_ge`,
  `Papers.arxiv_2610_10973.tendsto_packingNum_div_choose`
- `Papers.arxiv_2610_10973.le_freeInvariantPackingNum_of_isCancelSMul`,
  `Papers.arxiv_2610_10973.tendsto_freeInvariantPackingNum_div_choose_iff`,
  `Papers.arxiv_2610_10973.tendsto_freeInvariantPackingNum_two_div_choose_iff`,
  `Papers.arxiv_2610_10973.tendsto_freeInvariantPackingNum_div_choose_of_three_le`
- `Papers.arxiv_2610_10973.freeInvariantPackingNum_bounds_of_involutionCount_le_three`,
  `Papers.arxiv_2610_10973.tendsto_freeInvariantPackingNum_of_involutionCount_le_three`
- `Papers.arxiv_2610_10973.nonFreeSubsetCount_fin_zmod_two_two`,
  `Papers.arxiv_2610_10973.freeInvariantPackingNum_fin_zmod_two_eq_zero`,
  `Papers.arxiv_2610_10973.eq_empty_of_isTPacking_isInvariant_fin_zmod_two`,
  `Papers.arxiv_2610_10973.tendsto_packingNum_fin_zmod_two_div_choose`
- `Papers.arxiv_2610_10973.exists_zmod_le_freeInvariantPackingNum_of_packingBeta_le`,
  `Papers.arxiv_2610_10973.exists_zmod_le_freeInvariantPackingNum_of_isCancelSMul`,
  `Papers.arxiv_2610_10973.exists_zmod_freeInvariantPackingNum_of_involutionCount_le_three`,
  `Papers.arxiv_2610_10973.elementary_two_group_two_witness`

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Sections 2, 4, 5:
  `thm:general`, lines 369–370 (Rödl's theorem), `thm:geh`, lines 385–390 (semiregular asymptotic
  equivalence), `ex:elementary`, and `cor:few`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction
open scoped Finset Pointwise Multiplicative Nat

private lemma prod_range_sub_eq_factorial (t : ℕ) : ∏ i ∈ range t, (t - i) = t ! := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm (t + 1)]
    simp only [Nat.succ_sub_succ_eq_sub, ih]

/-- Real binomial lower bound: for `0 < t ≤ v`, `((v : ℝ) / t) ^ t ≤ (v.choose t : ℝ)`. -/
theorem rdiv_pow_le_choose {v t : ℕ} (htv : t ≤ v) (ht : 0 < t) :
    ((v : ℝ) / (t : ℝ)) ^ t ≤ (v.choose t : ℝ) := by
  have hnat : v ^ t ≤ t ^ t * v.choose t := by
    have hprod : ∏ i ∈ range t, (v * (t - i)) ≤ ∏ i ∈ range t, (t * (v - i)) :=
      prod_le_prod fun i hi ↦ by
        have hit : i ≤ t := (mem_range.mp hi).le
        zify [hit, hit.trans htv]
        nlinarith [show (0 : ℤ) ≤ i from Int.natCast_nonneg i,
          show (t : ℤ) ≤ v from Int.ofNat_le.mpr htv]
    have hlhs : ∏ i ∈ range t, (v * (t - i)) = v ^ t * t ! := by
      rw [prod_mul_distrib, prod_const, card_range, prod_range_sub_eq_factorial]
    have hrhs : ∏ i ∈ range t, (t * (v - i)) = (t ^ t * v.choose t) * t ! := by
      rw [prod_mul_distrib, prod_const, card_range, ← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_factorial_mul_choose]; ring
    rw [hlhs, hrhs] at hprod
    exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos t)
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr ht) t)]
  exact_mod_cast (by simpa [mul_comm] using hnat : v ^ t ≤ v.choose t * t ^ t)

private lemma tendsto_one_of_bounds (num den : ℕ → ℝ)
    (hden : ∀ ε > 0, ∃ N, ∀ n ≥ N, 0 < den n ∧ (1 - ε) * den n ≤ num n ∧ num n ≤ den n) :
    Filter.Tendsto (fun n ↦ num n / den n) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := hden (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hd, hlow, hup⟩ := hN n hn
  have h1 := (le_div_iff₀ hd).mpr hlow
  have h2 := (div_le_one hd).mpr hup
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_half_mul_zero_iff (f : ℕ → ℝ) :
    Filter.Tendsto (fun n ↦ (1 / 2 : ℝ) * f n) Filter.atTop (nhds 0) ↔
      Filter.Tendsto f Filter.atTop (nhds 0) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
    exact ⟨N, fun n hn ↦ by
      have := hN n hn; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith⟩
  · obtain ⟨N, hN⟩ := h (2 * ε) (by linarith)
    exact ⟨N, fun n hn ↦ by
      have := hN n hn; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith⟩

section GeneralAndRodl

/-- General `G`-invariant Erdős--Hanani theorem: for `k > t ≥ 2` and `ε > 0`, there exists `δ > 0`
such that any finite group action on `V` (`#V ≥ k`) with `packingBeta G V k t ≤ δ` satisfies
`(1 - ε - packingAlpha G V k t) * (#V).choose t / k.choose t ≤ freeInvariantPackingNum G V k t`. -/
theorem le_freeInvariantPackingNum_of_packingBeta_le.{u, v} (k t : ℕ) (ht : 2 ≤ t) (htk : t < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} {V : Type v} [Group G] [Fintype G] [Fintype V] [DecidableEq V]
        [MulAction G V], k ≤ Fintype.card V → packingBeta G V k t ≤ δ →
        (1 - ε - packingAlpha G V k t) * ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) ≤
          (freeInvariantPackingNum G V k t : ℝ) := by
  obtain ⟨δ, hδ, hrest⟩ := le_freeInvariantPackingNumOn_of_restricted.{u, v} k t ht htk ε hε
  refine ⟨δ, hδ, fun {G} {V} _ _ _ _ _ hkv hbeta ↦ ?_⟩
  classical
  let F := tSeparatedFamily G V k t
  let D : ℝ := ((Fintype.card V - t).choose (k - t) : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkv t))
  have hF_sep : ∀ B ∈ F, #B = k ∧ IsTSeparated G t B := fun B hB ↦ mem_tSeparatedFamily_iff.mp hB
  have hdeg : ∀ T ∈ (univ : Finset V).powersetCard t, (#(F.filter (T ⊆ ·)) : ℝ) ≤ D := fun T hT ↦ by
    have hTt : #T = t := (mem_powersetCard.mp hT).2
    have hsub : F.filter (T ⊆ ·) ⊆ ((univ : Finset V).powersetCard k).filter (T ⊆ ·) := fun B hB ↦
      by rw [mem_filter] at hB ⊢; exact ⟨mem_powersetCard.mpr ⟨subset_univ B, (hF_sep B hB.1).1⟩,
        hB.2⟩
    have hcard : #(((univ : Finset V).powersetCard k).filter (T ⊆ ·)) =
        (Fintype.card V - t).choose (k - t) := by
      rw [card_filter_powersetCard_subset T univ k (subset_univ T) (hTt ▸ htk.le), card_univ, hTt]
    dsimp only [D]; exact_mod_cast (card_le_card hsub).trans_eq hcard
  have hcodeg : ∀ T ∈ (univ : Finset V).powersetCard t,
      ∀ S ∈ (univ : Finset V).powersetCard t, (∀ g : G, g • S ≠ T) →
      (#(F.filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)) : ℝ) ≤ δ * D := fun T hT S hS horb ↦ by
    have hsub : F.filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B) ⊆
        ((univ : Finset V).powersetCard k).filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B) := fun B hB ↦
      by rw [mem_filter] at hB ⊢; exact ⟨mem_powersetCard.mpr ⟨subset_univ B, (hF_sep B hB.1).1⟩,
        hB.2⟩
    exact ((Nat.cast_le (α := ℝ)).mpr (card_le_card hsub) |>.trans
      (card_filter_subset_and_exists_smul_subset_le G V (mem_powersetCard.mp hT).2
        (mem_powersetCard.mp hS).2 hkv horb)).trans (mul_le_mul_of_nonneg_right hbeta hD.le)
  have hF_eq : F = ((univ : Finset V).powersetCard k).filter (fun B ↦ IsTSeparated G t B) := by
    ext B; rw [mem_tSeparatedFamily_iff, mem_filter, mem_powersetCard]
    exact ⟨fun ⟨hc, hs⟩ ↦ ⟨⟨subset_univ _, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hc, hs⟩⟩
  have hF_card : (1 - packingAlpha G V k t) * ((Fintype.card V).choose k : ℝ) ≤ (#F : ℝ) :=
    hF_eq ▸ one_sub_packingAlpha_mul_choose_le_card_filter_isTSeparated G V t hkv
  have hkt_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk.le)
  have hdiv_choose : ((Fintype.card V).choose k : ℝ) / D =
      ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) := by
    rw [div_eq_div_iff hD.ne' hkt_pos.ne']; dsimp only [D]; exact_mod_cast Nat.choose_mul htk.le
  have hstep1 : (1 - packingAlpha G V k t) / (1 + ε) *
        (((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ)) ≤ (#F : ℝ) / ((1 + ε) * D) := by
    rw [← hdiv_choose]
    exact (by field_simp : (1 - packingAlpha G V k t) / (1 + ε) * (((Fintype.card V).choose k : ℝ) /
      D) = ((1 - packingAlpha G V k t) * ((Fintype.card V).choose k : ℝ)) / ((1 + ε) * D)).trans_le
      (div_le_div_of_nonneg_right hF_card (by positivity))
  have halpha_nonneg := packingAlpha_nonneg G V k t
  have hstep2 : 1 - ε - packingAlpha G V k t ≤ (1 - packingAlpha G V k t) / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  calc (1 - ε - packingAlpha G V k t) * ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ)
      ≤ (1 - packingAlpha G V k t) / (1 + ε) *
          (((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ)) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hstep2 (by positivity)
    _ ≤ (freeInvariantPackingNumOn G k t F : ℝ) :=
        hstep1.trans (hrest F (isInvariant_tSeparatedFamily G V k t) hF_sep hD hdeg hcodeg)
    _ ≤ (freeInvariantPackingNum G V k t : ℝ) :=
        Nat.cast_le.mpr (freeInvariantPackingNumOn_le_freeInvariantPackingNum G k t F)

/-- For a subsingleton group `G`, `freeInvariantPackingNum G V k t = packingNum V k t`. -/
@[simp]
theorem freeInvariantPackingNum_of_subsingleton (G V : Type*) [Group G] [Subsingleton G]
    [Fintype V] [DecidableEq V] [MulAction G V] (k t : ℕ) :
    freeInvariantPackingNum G V k t = packingNum V k t := by
  refine le_antisymm (freeInvariantPackingNum_le_packingNum G V k t) ?_
  obtain ⟨B, hB, hcard⟩ := exists_isTPacking_card_eq_packingNum V k t
  have hfree : B.IsFreeInvariantTPacking G t (Fintype.card V) k :=
    isFreeInvariantTPacking_iff.mpr ⟨hB, fun g β hβ ↦ by simpa [Subsingleton.elim g 1] using hβ,
      fun _ _ ↦ Subgroup.eq_bot_of_subsingleton _⟩
  exact hcard ▸ hfree.card_le_freeInvariantPackingNum

/-- Rödl's theorem in threshold form: for fixed `k > t ≥ 2` and `ε > 0`, there exists `v₀` such
that every finite set `V` of size `v ≥ v₀` admits a `t`-`(v, k, 1)`-packing with at least
`(1 - ε) * (v.choose t : ℝ) / (k.choose t : ℝ)` blocks. -/
theorem packingNum_ge_of_card_ge.{v} (k t : ℕ) (ht : 2 ≤ t) (htk : t < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ v₀ : ℕ, ∀ {V : Type v} [Fintype V], v₀ ≤ Fintype.card V →
      (1 - ε) * ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) ≤ (packingNum V k t : ℝ) := by
  obtain ⟨δ, hδ, hgen⟩ := le_freeInvariantPackingNum_of_packingBeta_le.{v, v} k t ht htk ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / δ)
  refine ⟨max k n, fun {V} _ hv₀ ↦ ?_⟩
  classical
  let G := (⊥ : Subgroup (Equiv.Perm V))
  have hkv : k ≤ Fintype.card V := (le_max_left k n).trans hv₀
  have hnv : n ≤ Fintype.card V := (le_max_right k n).trans hv₀
  have hv_pos : 0 < Fintype.card V := by omega
  have hbeta_le : packingBeta G V k t ≤ δ := by
    have hkn : (k : ℝ) / δ < (Fintype.card V : ℝ) := hn.trans_le (Nat.cast_le.mpr hnv)
    rw [div_lt_iff₀ hδ] at hkn
    exact (packingBeta_of_subsingleton G V k t hv_pos).trans
      ((div_le_iff₀ (Nat.cast_pos.mpr hv_pos)).mpr (by linarith))
  simpa [packingAlpha_of_subsingleton, freeInvariantPackingNum_of_subsingleton] using
    hgen (G := G) (V := V) hkv hbeta_le

/-- Rödl's theorem in asymptotic limit form: for fixed `k > t ≥ 2` and any sequence of finite sets
`V n` with `Fintype.card (V n) → ∞`,
`packingNum (V n) k t / ((Fintype.card (V n)).choose t / k.choose t) → 1`. -/
theorem tendsto_packingNum_div_choose.{v} (k t : ℕ) (ht : 2 ≤ t) (htk : t < k)
    {V : ℕ → Type v} [∀ n, Fintype (V n)]
    (hV : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (packingNum (V n) k t : ℝ) /
        (((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ))) Filter.atTop (nhds 1) := by
  refine tendsto_one_of_bounds _ _ fun ε hε ↦ ?_
  obtain ⟨v₀, hv₀⟩ := packingNum_ge_of_card_ge.{v} k t ht htk ε hε
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hV (max v₀ k)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcard := hN n hn
  have hden_pos : (0 : ℝ) < ((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans ((le_max_right v₀ k).trans hcard))))
      (Nat.cast_pos.mpr (Nat.choose_pos htk.le))
  refine ⟨hden_pos, ?_, packingNum_le_choose_div (V n) htk.le⟩
  rw [mul_div_assoc']; exact hv₀ ((le_max_left v₀ k).trans hcard)

end GeneralAndRodl

section SemiregularMain

/-- Semiregular Erdős--Hanani theorem: for `k > t ≥ 2`, there exists `c = c(k, t) > 0` such that
for every `ε > 0` there exists `v₀ = v₀(k, t, ε)` where every semiregular (`IsCancelSMul`) group
action on `V` (`#V ≥ v₀`) satisfies
`((1 - ε) * (#V).choose t - c * nonFreeSubsetCount G V t) / k.choose t ≤
freeInvariantPackingNum G V k t`. -/
theorem le_freeInvariantPackingNum_of_isCancelSMul.{u, v} (k t : ℕ) (ht : 2 ≤ t) (htk : t < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ v₀ : ℕ,
      ∀ {G : Type u} {V : Type v} [Group G] [Fintype V] [DecidableEq V] [MulAction G V]
        [IsCancelSMul G V], v₀ ≤ Fintype.card V →
        ((1 - ε) * ((Fintype.card V).choose t : ℝ) -
            c * (nonFreeSubsetCount G V t : ℝ)) / (k.choose t : ℝ) ≤
          (freeInvariantPackingNum G V k t : ℝ) := by
  obtain ⟨c₁, hc₁, hbound⟩ := exists_semiregular_alpha_beta_bound.{u, v} k t ht htk
  refine ⟨c₁, by linarith, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hgen⟩ :=
    le_freeInvariantPackingNum_of_packingBeta_le.{u, v} k t ht htk (ε / 2) (by linarith)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (c₁ / δ)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * c₁ / ε)
  refine ⟨max k (max n₁ n₂), fun {G} {V} _ _ _ _ _ hv₀ ↦ ?_⟩
  have hkv : k ≤ Fintype.card V := (le_max_left k _).trans hv₀
  have hn₁v : n₁ ≤ Fintype.card V := ((le_max_left n₁ n₂).trans (le_max_right k _)).trans hv₀
  have hn₂v : n₂ ≤ Fintype.card V := ((le_max_right n₁ n₂).trans (le_max_right k _)).trans hv₀
  have hv_pos : 0 < Fintype.card V := by omega
  have hv_real_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hv_pos
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hv_pos
  have hfinG : Finite G :=
    Finite.of_injective (fun g : G ↦ g • x₀) (fun _ _ h ↦ IsCancelSMul.right_cancel _ _ x₀ h)
  cases nonempty_fintype G
  obtain ⟨halpha, hbeta⟩ := hbound (G := G) (V := V)
  have hbeta_le : packingBeta G V k t ≤ δ := by
    have hkn : c₁ / δ < (Fintype.card V : ℝ) := hn₁.trans_le (Nat.cast_le.mpr hn₁v)
    rw [div_lt_iff₀ hδ] at hkn
    exact hbeta.trans ((div_le_iff₀ hv_real_pos).mpr (by linarith))
  have hc₁_eps : c₁ / (Fintype.card V : ℝ) ≤ ε / 2 := by
    have hkn : 2 * c₁ / ε < (Fintype.card V : ℝ) := hn₂.trans_le (Nat.cast_le.mpr hn₂v)
    rw [div_lt_iff₀ hε] at hkn; rw [div_le_iff₀ hv_real_pos]; linarith
  have hvt_pos : (0 : ℝ) < ((Fintype.card V).choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans hkv))
  have hkt_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk.le)
  have halpha_sub :
      1 - ε - c₁ * (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ) ≤
        1 - ε / 2 - packingAlpha G V k t := by
    have h1 : packingAlpha G V k t ≤ c₁ / (Fintype.card V : ℝ) +
        c₁ * (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ) :=
      halpha.trans_eq (by ring)
    linarith
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right halpha_sub hvt_pos.le) hkt_pos.le
  have heq : (1 - ε - c₁ * (nonFreeSubsetCount G V t : ℝ) / ((Fintype.card V).choose t : ℝ)) *
      ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) =
      ((1 - ε) * ((Fintype.card V).choose t : ℝ) - c₁ * (nonFreeSubsetCount G V t : ℝ)) /
        (k.choose t : ℝ) := by field_simp
  exact (heq ▸ h).trans (hgen hkv hbeta_le)

/-- Asymptotic semiregular characterization: along any sequence of semiregular actions
`MulAction (G n) (V n)` with `Fintype.card (V n) → ∞`,
`freeInvariantPackingNum (G n) (V n) k t / ((#V n).choose t / k.choose t) → 1` if and only if
`nonFreeSubsetCount (G n) (V n) t / (#V n) ^ t → 0`. -/
theorem tendsto_freeInvariantPackingNum_div_choose_iff.{u, v} (k t : ℕ) (ht : 2 ≤ t)
    (htk : t < k) {G : ℕ → Type u} {V : ℕ → Type v} [∀ n, Group (G n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, MulAction (G n) (V n)] [∀ n, IsCancelSMul (G n) (V n)]
    (hV : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
        (fun n ↦ (freeInvariantPackingNum (G n) (V n) k t : ℝ) /
          (((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ))) Filter.atTop (nhds 1) ↔
      Filter.Tendsto
        (fun n ↦ (nonFreeSubsetCount (G n) (V n) t : ℝ) / ((Fintype.card (V n) : ℝ) ^ t))
        Filter.atTop (nhds 0) := by
  have ht_pos : 0 < t := by omega
  constructor
  · intro hpack
    rw [Metric.tendsto_atTop] at hpack ⊢; intro ε hε
    obtain ⟨N₁, hN₁⟩ := hpack ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp hV k
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hcard_k := hN₂ n ((le_max_right N₁ N₂).trans hn)
    have hch_pos : (0 : ℝ) < ((Fintype.card (V n)).choose t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans hcard_k))
    have hden_pos : (0 : ℝ) < ((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ) :=
      div_pos hch_pos (Nat.cast_pos.mpr (Nat.choose_pos htk.le))
    have hprop2 : (freeInvariantPackingNum (G n) (V n) k t : ℝ) /
          (((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ)) ≤
        1 - (nonFreeSubsetCount (G n) (V n) t : ℝ) / ((Fintype.card (V n)).choose t : ℝ) := by
      rw [div_le_iff₀ hden_pos]
      exact (freeInvariantPackingNum_le_sub_nonFree_div (G n) (V n) htk.le).trans_eq (by field_simp)
    have hratio_le :
        (nonFreeSubsetCount (G n) (V n) t : ℝ) / ((Fintype.card (V n) : ℝ) ^ t) ≤
          (nonFreeSubsetCount (G n) (V n) t : ℝ) / ((Fintype.card (V n)).choose t : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hch_pos
        (by exact_mod_cast Nat.choose_le_pow (Fintype.card (V n)) t)
    have hdist := hN₁ n ((le_max_left N₁ N₂).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hnn : 0 ≤ (nonFreeSubsetCount (G n) (V n) t : ℝ) / ((Fintype.card (V n) : ℝ) ^ t) := by
      positivity
    exact ⟨by linarith, by linarith⟩
  · intro hnu
    rw [Metric.tendsto_atTop] at hnu
    obtain ⟨c, hc, hv₀⟩ := le_freeInvariantPackingNum_of_isCancelSMul.{u, v} k t ht htk
    refine tendsto_one_of_bounds _ _ fun ε hε ↦ ?_
    obtain ⟨v₀, hgeh⟩ := hv₀ (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hV (max v₀ k)
    obtain ⟨N₂, hN₂⟩ := hnu (ε / (2 * c * (t : ℝ) ^ t)) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hcard := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hcard_t : t ≤ Fintype.card (V n) := htk.le.trans ((le_max_right v₀ k).trans hcard)
    have hv_pos : 0 < Fintype.card (V n) := by omega
    have hch_pos : (0 : ℝ) < ((Fintype.card (V n)).choose t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hcard_t)
    have hden_pos : (0 : ℝ) < ((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ) :=
      div_pos hch_pos (Nat.cast_pos.mpr (Nat.choose_pos htk.le))
    have hch_ge : (Fintype.card (V n) : ℝ) ^ t / (t : ℝ) ^ t ≤
        ((Fintype.card (V n)).choose t : ℝ) :=
      (div_pow (Fintype.card (V n) : ℝ) (t : ℝ) t) ▸ rdiv_pow_le_choose hcard_t ht_pos
    have hnu_dist := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [Real.dist_eq, sub_zero, abs_lt] at hnu_dist
    have hct_lt : c * (nonFreeSubsetCount (G n) (V n) t : ℝ) <
        (ε / 2) * ((Fintype.card (V n)).choose t : ℝ) := by
      have hinv : (Fintype.card (V n) : ℝ) ^ t ≤
          (t : ℝ) ^ t * ((Fintype.card (V n)).choose t : ℝ) := by
        rw [div_le_iff₀ (by positivity)] at hch_ge; linarith
      have hnum_lt : c * (t : ℝ) ^ t * ((nonFreeSubsetCount (G n) (V n) t : ℝ) /
          ((Fintype.card (V n) : ℝ) ^ t)) < ε / 2 := by
        have hmul := mul_lt_mul_of_pos_left hnu_dist.2 (by positivity : 0 < c * (t : ℝ) ^ t)
        have heq : c * (t : ℝ) ^ t * (ε / (2 * c * (t : ℝ) ^ t)) = ε / 2 := by field_simp
        linarith
      calc c * (nonFreeSubsetCount (G n) (V n) t : ℝ)
          = c * ((nonFreeSubsetCount (G n) (V n) t : ℝ) /
              ((Fintype.card (V n) : ℝ) ^ t)) * (Fintype.card (V n) : ℝ) ^ t := by field_simp
        _ ≤ c * ((nonFreeSubsetCount (G n) (V n) t : ℝ) / ((Fintype.card (V n) : ℝ) ^ t)) *
            ((t : ℝ) ^ t * ((Fintype.card (V n)).choose t : ℝ)) := by gcongr
        _ = (c * (t : ℝ) ^ t * ((nonFreeSubsetCount (G n) (V n) t : ℝ) /
              ((Fintype.card (V n) : ℝ) ^ t))) * ((Fintype.card (V n)).choose t : ℝ) := by ring
        _ < (ε / 2) * ((Fintype.card (V n)).choose t : ℝ) :=
            mul_lt_mul_of_pos_right hnum_lt hch_pos
    have hkt_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk.le)
    refine ⟨hden_pos, ?_, (Nat.cast_le.mpr (freeInvariantPackingNum_le_packingNum (G n) (V n) k t)
      ).trans (packingNum_le_choose_div (V n) htk.le)⟩
    rw [mul_div_assoc']
    exact (div_le_div_of_nonneg_right (by linarith) hkt_pos.le).trans
      (hgeh (G := G n) (V := V n) ((le_max_left v₀ k).trans hcard))

/-- Asymptotic semiregular characterization for `t = 2`: along any sequence of semiregular actions
with `Fintype.card (V n) → ∞`,
`freeInvariantPackingNum (G n) (V n) k 2 / ((#V n).choose 2 / k.choose 2) → 1` if and only if
`Group.involutionCount (G n) / (#V n) → 0`. -/
theorem tendsto_freeInvariantPackingNum_two_div_choose_iff.{u, v} (k : ℕ) (hk : 2 < k)
    {G : ℕ → Type u} {V : ℕ → Type v} [∀ n, Group (G n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, MulAction (G n) (V n)] [∀ n, IsCancelSMul (G n) (V n)]
    (hV : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
        (fun n ↦ (freeInvariantPackingNum (G n) (V n) k 2 : ℝ) /
          (((Fintype.card (V n)).choose 2 : ℝ) / (k.choose 2 : ℝ))) Filter.atTop (nhds 1) ↔
      Filter.Tendsto
        (fun n ↦ (Group.involutionCount (G n) : ℝ) / (Fintype.card (V n) : ℝ))
        Filter.atTop (nhds 0) := by
  rw [tendsto_freeInvariantPackingNum_div_choose_iff k 2 (le_refl 2) hk hV]
  have hev : ∀ᶠ n in Filter.atTop,
      (nonFreeSubsetCount (G n) (V n) 2 : ℝ) / ((Fintype.card (V n) : ℝ) ^ 2) =
        (1 / 2 : ℝ) * ((Group.involutionCount (G n) : ℝ) / (Fintype.card (V n) : ℝ)) := by
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hV 1
    refine ⟨N, fun n hn ↦ ?_⟩
    have hv : (Fintype.card (V n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN n hn; omega)
    rw [nonFreeSubsetCount_two_cast_eq (G n) (V n)]; field_simp
  rw [Filter.tendsto_congr' hev]; exact tendsto_half_mul_zero_iff _

/-- Unconditional asymptotic optimality for `t ≥ 3`: along any sequence of semiregular actions
with `Fintype.card (V n) → ∞` and fixed `k > t ≥ 3`,
`freeInvariantPackingNum (G n) (V n) k t / ((#V n).choose t / k.choose t) → 1`. -/
theorem tendsto_freeInvariantPackingNum_div_choose_of_three_le.{u, v} (k t : ℕ) (ht : 3 ≤ t)
    (htk : t < k) {G : ℕ → Type u} {V : ℕ → Type v} [∀ n, Group (G n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, MulAction (G n) (V n)] [∀ n, IsCancelSMul (G n) (V n)]
    (hV : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (freeInvariantPackingNum (G n) (V n) k t : ℝ) /
        (((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ))) Filter.atTop (nhds 1) := by
  rw [tendsto_freeInvariantPackingNum_div_choose_iff k t (by omega) htk hV, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hV (max m 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcard := hN n hn
  have hm_le : m ≤ Fintype.card (V n) := (le_max_left m 1).trans hcard
  have h1_le : 1 ≤ Fintype.card (V n) := (le_max_right m 1).trans hcard
  have hv_pos : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr (by omega)
  have hpow : (nonFreeSubsetCount (G n) (V n) t : ℝ) ≤ (Fintype.card (V n) : ℝ) ^ (t - 1) := by
    exact_mod_cast nonFreeSubsetCount_le_pow (G n) (V n) ht
  have hpow_eq : (Fintype.card (V n) : ℝ) ^ t =
      (Fintype.card (V n) : ℝ) ^ (t - 1) * (Fintype.card (V n) : ℝ) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
  have hdiv_le : (nonFreeSubsetCount (G n) (V n) t : ℝ) / ((Fintype.card (V n) : ℝ) ^ t) ≤
      1 / (Fintype.card (V n) : ℝ) :=
    (div_le_div_of_nonneg_right hpow (by positivity)).trans_eq (by rw [hpow_eq]; field_simp)
  have hinv_lt : 1 / (Fintype.card (V n) : ℝ) < ε := by
    have h1 : 1 / ε < (Fintype.card (V n) : ℝ) := hm.trans_le (Nat.cast_le.mpr hm_le)
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_iff₀ hv_pos]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hdiv_le.trans_lt hinv_lt

end SemiregularMain

section FewInvolutions

/-- Sandwich bounds for semiregular groups with at most three involutions: for `k > t ≥ 2` and
`ε > 0`, there exists `v₁` such that for every semiregular action on `V` (`#V ≥ v₁`) with
`Group.involutionCount G ≤ 3`,
`(1 - ε) * (#V).choose t / k.choose t ≤ freeInvariantPackingNum G V k t` and
`freeInvariantPackingNum G V k t ≤ (#V).choose t / k.choose t`. -/
theorem freeInvariantPackingNum_bounds_of_involutionCount_le_three.{u, v} (k t : ℕ) (ht : 2 ≤ t)
    (htk : t < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ v₁ : ℕ, ∀ {G : Type u} {V : Type v} [Group G] [Fintype V] [DecidableEq V] [MulAction G V]
      [IsCancelSMul G V], Group.involutionCount G ≤ 3 → v₁ ≤ Fintype.card V →
      (1 - ε) * ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) ≤
          (freeInvariantPackingNum G V k t : ℝ) ∧
        (freeInvariantPackingNum G V k t : ℝ) ≤
          ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) := by
  obtain ⟨c, hc, hv₀⟩ := le_freeInvariantPackingNum_of_isCancelSMul.{u, v} k t ht htk
  obtain ⟨v₀, hgeh⟩ := hv₀ (ε / 2) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * c * (t : ℝ) ^ t / ε)
  refine ⟨max v₀ (max t n), fun {G} {V} _ _ _ _ _ hinv hv₁ ↦ ?_⟩
  have hv₀_le : v₀ ≤ Fintype.card V := (le_max_left v₀ _).trans hv₁
  have htv : t ≤ Fintype.card V := ((le_max_left t n).trans (le_max_right v₀ _)).trans hv₁
  have hnv : n ≤ Fintype.card V := ((le_max_right t n).trans (le_max_right v₀ _)).trans hv₁
  have ht_pos : 0 < t := by omega
  have hv_real_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hupper : (freeInvariantPackingNum G V k t : ℝ) ≤
      ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) :=
    (Nat.cast_le.mpr (freeInvariantPackingNum_le_packingNum G V k t)).trans
      (packingNum_le_choose_div V htk.le)
  have hnu_le : (nonFreeSubsetCount G V t : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (t - 1) := by
    rcases eq_or_lt_of_le ht with rfl | ht3
    · rw [nonFreeSubsetCount_two_cast_eq G V, show (2 - 1 : ℕ) = 1 by decide, pow_one]
      have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hinv :
        (Group.involutionCount G : ℝ) ≤ 3) hv_real_pos.le
      linarith
    · have hleR : (nonFreeSubsetCount G V t : ℝ) ≤ (Fintype.card V : ℝ) ^ (t - 1) := by
        exact_mod_cast nonFreeSubsetCount_le_pow G V ht3
      linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (t - 1) from by positivity]
  have htail : c * (nonFreeSubsetCount G V t : ℝ) ≤
      (ε / 2) * ((Fintype.card V).choose t : ℝ) := by
    have h4 : 4 * c * (t : ℝ) ^ t / ε < (Fintype.card V : ℝ) := hn.trans_le (Nat.cast_le.mpr hnv)
    rw [div_lt_iff₀ hε] at h4
    have hle' : 2 * c * (t : ℝ) ^ t ≤ ε / 2 * (Fintype.card V : ℝ) := by linarith
    have hpow_eq : (Fintype.card V : ℝ) ^ t =
        (Fintype.card V : ℝ) ^ (t - 1) * (Fintype.card V : ℝ) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    have hstep : 2 * c * (Fintype.card V : ℝ) ^ (t - 1) ≤
        (ε / 2) * ((Fintype.card V : ℝ) / (t : ℝ)) ^ t := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ t)]
      calc 2 * c * (Fintype.card V : ℝ) ^ (t - 1) * (t : ℝ) ^ t
          = (2 * c * (t : ℝ) ^ t) * (Fintype.card V : ℝ) ^ (t - 1) := by ring
        _ ≤ (ε / 2 * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ (t - 1) :=
            mul_le_mul_of_nonneg_right hle' (by positivity)
        _ = (ε / 2) * (Fintype.card V : ℝ) ^ t := by rw [hpow_eq]; ring
    calc c * (nonFreeSubsetCount G V t : ℝ)
        ≤ 2 * c * (Fintype.card V : ℝ) ^ (t - 1) := by nlinarith
      _ ≤ (ε / 2) * ((Fintype.card V : ℝ) / (t : ℝ)) ^ t := hstep
      _ ≤ (ε / 2) * ((Fintype.card V).choose t : ℝ) :=
          mul_le_mul_of_nonneg_left (rdiv_pow_le_choose htv ht_pos) (by linarith)
  have hkt_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk.le)
  exact ⟨(div_le_div_of_nonneg_right (by linarith) hkt_pos.le).trans
    (hgeh (G := G) (V := V) hv₀_le), hupper⟩

/-- Asymptotic optimality for semiregular groups with at most three involutions: along any sequence
of semiregular actions `MulAction (G n) (V n)` with `Group.involutionCount (G n) ≤ 3` and
`Fintype.card (V n) → ∞`,
`freeInvariantPackingNum (G n) (V n) k t / ((#V n).choose t / k.choose t) → 1`. -/
theorem tendsto_freeInvariantPackingNum_of_involutionCount_le_three.{u, v} (k t : ℕ) (ht : 2 ≤ t)
    (htk : t < k) {G : ℕ → Type u} {V : ℕ → Type v} [∀ n, Group (G n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, MulAction (G n) (V n)] [∀ n, IsCancelSMul (G n) (V n)]
    (hinv : ∀ n, Group.involutionCount (G n) ≤ 3)
    (hV : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (freeInvariantPackingNum (G n) (V n) k t : ℝ) /
        (((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ))) Filter.atTop (nhds 1) := by
  refine tendsto_one_of_bounds _ _ fun ε hε ↦ ?_
  obtain ⟨v₁, hv₁⟩ :=
    freeInvariantPackingNum_bounds_of_involutionCount_le_three.{u, v} k t ht htk ε hε
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hV (max v₁ k)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcard := hN n hn
  obtain ⟨hlow, hup⟩ := hv₁ (G := G n) (V := V n) (hinv n) ((le_max_left v₁ k).trans hcard)
  have hden_pos : (0 : ℝ) < ((Fintype.card (V n)).choose t : ℝ) / (k.choose t : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans ((le_max_right v₁ k).trans hcard))))
      (Nat.cast_pos.mpr (Nat.choose_pos htk.le))
  exact ⟨hden_pos, by rwa [mul_div_assoc'], hup⟩

end FewInvolutions

section ElementaryTwoGroupExample

/-- Under the regular translation action of `Multiplicative (Fin a → ZMod 2)` on `Fin a → ZMod 2`,
every `2`-subset `{x, y}` is stabilized by translation by `x + y ≠ 0`, so
`nonFreeSubsetCount = (2 ^ a).choose 2`. -/
theorem nonFreeSubsetCount_fin_zmod_two_two (a : ℕ) :
    nonFreeSubsetCount (Multiplicative (Fin a → ZMod 2)) (Fin a → ZMod 2) 2 =
      (2 ^ a).choose 2 := by
  classical
  let G := Multiplicative (Fin a → ZMod 2)
  let V := Fin a → ZMod 2
  have hcardV : Fintype.card V = 2 ^ a := by simp [V, Fintype.card_fin, ZMod.card]
  have hall : ∀ T ∈ (univ : Finset V).powersetCard 2, stabilizer G T ≠ ⊥ := fun T hT ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
    let g : G := Multiplicative.ofAdd (x + y)
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have hadd2 : ∀ u v : ZMod 2, u + v + u = v := by decide
    have hadd3 : ∀ u v : ZMod 2, u + v + v = u := by decide
    have hg1 : g ≠ 1 := fun h1 ↦ hxy (by
      have hadd : x + y = 0 := Multiplicative.ofAdd.injective h1
      ext i
      rw [eq_neg_of_add_eq_zero_left (congrFun hadd i),
        (eq_neg_of_add_eq_zero_left (h2 (y i))).symm])
    have hgT : g • ({x, y} : Finset V) = {x, y} := by
      have hgx : g • x = y := funext fun i ↦ hadd2 (x i) (y i)
      have hgy : g • y = x := funext fun i ↦ hadd3 (x i) (y i)
      rw [smul_finset_insert, smul_finset_singleton, hgx, hgy, pair_comm]
    exact fun hbot ↦ hg1 (Subgroup.mem_bot.mp (hbot ▸ (mem_stabilizer_iff.mpr hgT)))
  rw [nonFreeSubsetCount_def, filter_true_of_mem hall, card_powersetCard, card_univ, hcardV]

/-- For all `a : ℕ` and `2 ≤ k`,
`freeInvariantPackingNum (Multiplicative (Fin a → ZMod 2)) (Fin a → ZMod 2) k 2 = 0`. -/
theorem freeInvariantPackingNum_fin_zmod_two_eq_zero {a k : ℕ} (hk : 2 ≤ k) :
    freeInvariantPackingNum (Multiplicative (Fin a → ZMod 2)) (Fin a → ZMod 2) k 2 = 0 := by
  have h := freeInvariantPackingNum_mul_choose_le_sub_nonFree
    (Multiplicative (Fin a → ZMod 2)) (Fin a → ZMod 2) k 2
  have hcard : Fintype.card (Fin a → ZMod 2) = 2 ^ a := by simp [Fintype.card_fin, ZMod.card]
  rw [hcard, nonFreeSubsetCount_fin_zmod_two_two a, Nat.sub_self, Nat.le_zero, mul_eq_zero] at h
  exact h.resolve_right (Nat.choose_pos hk).ne'

/-- For odd `k ≥ 3`, every `Multiplicative (Fin a → ZMod 2)`-invariant `2`-`(2 ^ a, k, 1)`-packing
on `Fin a → ZMod 2` is automatically free (every block stabilizer is a `2`-group whose order
divides `#β = k`) and hence empty. -/
theorem eq_empty_of_isTPacking_isInvariant_fin_zmod_two {a k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {B : Finset (Finset (Fin a → ZMod 2))} (hB : B.IsTPacking 2 (2 ^ a) k)
    (hinv : B.IsInvariant (Multiplicative (Fin a → ZMod 2))) :
    B.IsFreeInvariantTPacking (Multiplicative (Fin a → ZMod 2)) 2 (2 ^ a) k ∧ B = ∅ := by
  let G := Multiplicative (Fin a → ZMod 2)
  let V := Fin a → ZMod 2
  have hcardV : Fintype.card V = 2 ^ a := by simp [V, Fintype.card_fin, ZMod.card]
  have hcardG : Nat.card G = 2 ^ a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, hcardV]
  have hstab : ∀ β ∈ B, stabilizer G β = ⊥ := fun β hβ ↦ by
    let H := stabilizer G β
    let S : SubMulAction H V :=
      { carrier := (β : Set V)
        smul_mem' := fun h x hx ↦ by
          rw [SetLike.mem_coe, ← mem_stabilizer_iff.mp h.2]; exact smul_mem_smul_finset hx }
    have hcancel : IsCancelSMul H S :=
      { left_cancel' := fun h x y heq ↦
          Subtype.ext (IsCancelSMul.left_cancel (h : G) x.1 y.1 (congrArg Subtype.val heq))
        right_cancel' := fun h₁ h₂ x heq ↦
          Subtype.ext (IsCancelSMul.right_cancel (h₁ : G) (h₂ : G) x.1 (congrArg Subtype.val heq)) }
    have hcardS : Nat.card S = k := by
      rw [← hB.card_block hβ, ← Set.ncard_coe_finset β, Set.ncard_def]; rfl
    have hdvd_k : Nat.card H ∣ k :=
      hcardS ▸ MulAction.natCard_dvd_natCard_of_isCancelSMul (G := H) (X := S)
    have hdvd_pow : Nat.card H ∣ 2 ^ a := hcardG ▸ Subgroup.card_subgroup_dvd_card H
    have hcard_one : Nat.card H = 1 :=
      Nat.dvd_one.mp ((hk_odd.coprime_two_left.pow_left a) ▸ Nat.dvd_gcd hdvd_pow hdvd_k)
    obtain ⟨hsub⟩ := Nat.card_eq_one_iff_unique.mp hcard_one
    exact (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦
      congrArg Subtype.val (@Subsingleton.elim H hsub ⟨g, hg⟩ 1)
  have hfree : B.IsFreeInvariantTPacking G 2 (2 ^ a) k :=
    isFreeInvariantTPacking_iff.mpr ⟨hB, hinv, hstab⟩
  have hle := (hfree.of_card_ground_eq hcardV.symm).card_le_freeInvariantPackingNum
  rw [freeInvariantPackingNum_fin_zmod_two_eq_zero (by omega)] at hle
  exact ⟨hfree, card_eq_zero.mp (by omega)⟩

/-- While every `Multiplicative (Fin a → ZMod 2)`-invariant `2`-`(2 ^ a, k, 1)`-packing for odd
`k ≥ 3` is empty, general `2`-`(2 ^ a, k, 1)`-packings attain
`(1 - o(1)) * (2 ^ a).choose 2 / k.choose 2` blocks as `a → ∞` for every fixed `k > 2`. -/
theorem tendsto_packingNum_fin_zmod_two_div_choose (k : ℕ) (hk : 2 < k) :
    Filter.Tendsto
      (fun a : ℕ ↦ (packingNum (Fin a → ZMod 2) k 2 : ℝ) /
        (((Fintype.card (Fin a → ZMod 2)).choose 2 : ℝ) / (k.choose 2 : ℝ)))
      Filter.atTop (nhds 1) := by
  refine tendsto_packingNum_div_choose k 2 (le_refl 2) hk ?_
  rw [Filter.tendsto_atTop_atTop]
  exact fun b ↦ ⟨b, fun a ha ↦ by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact le_trans ha (Nat.lt_pow_self (by decide : 1 < 2)).le⟩

end ElementaryTwoGroupExample

section ConcreteWitnesses

private lemma nontrivial_multiplicative_zmod (v : ℕ) (hv : 1 < v) :
    Nontrivial (Multiplicative (ZMod v)) := by
  have _ : Fact (1 < v) := ⟨hv⟩
  exact ⟨⟨1, Multiplicative.ofAdd 1, fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)⟩⟩

/-- Concrete `[Nontrivial]` realization of `le_freeInvariantPackingNum_of_packingBeta_le` on
`Multiplicative (ZMod v)` acting on `ZMod v` with `k = 3`, `t = 2`, `ε = 1 / 2`. -/
theorem exists_zmod_le_freeInvariantPackingNum_of_packingBeta_le :
    ∃ (δ : ℝ) (v : ℕ) (_ : NeZero v), Nontrivial (Multiplicative (ZMod v)) ∧ Nontrivial (ZMod v) ∧
      0 < δ ∧ 3 ≤ Fintype.card (ZMod v) ∧
      packingBeta (Multiplicative (ZMod v)) (ZMod v) 3 2 ≤ δ ∧
      (1 - (1 / 2 : ℝ) - packingAlpha (Multiplicative (ZMod v)) (ZMod v) 3 2) *
          ((Fintype.card (ZMod v)).choose 2 : ℝ) / ((3 : ℕ).choose 2 : ℝ) ≤
        (freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) 3 2 : ℝ) := by
  obtain ⟨δ, hδ, hgen⟩ := le_freeInvariantPackingNum_of_packingBeta_le.{0, 0} 3 2 (le_refl 2)
    (by decide) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (((2 : ℝ) ^ 2 * 3 + 3 ^ 2) / δ)
  let v : ℕ := max 3 n
  have hne : NeZero v := ⟨by omega⟩; have _ : Fact (1 < v) := ⟨by omega⟩
  have hcardV : 3 ≤ Fintype.card (ZMod v) := by rw [ZMod.card]; exact le_max_left 3 n
  have hbeta : packingBeta (Multiplicative (ZMod v)) (ZMod v) 3 2 ≤ δ := by
    have h1 := packingBeta_le_of_isCancelSMul (Multiplicative (ZMod v)) (ZMod v)
      (k := 3) (t := 2) (le_refl 2) (by decide)
    rw [ZMod.card] at h1
    have hlt : (((2 : ℝ) ^ 2 * 3 + 3 ^ 2) / δ) < (v : ℝ) :=
      hn.trans_le (by exact_mod_cast le_max_right 3 n)
    rw [div_lt_iff₀ hδ] at hlt
    have h2 : ((2 : ℝ) ^ 2 * 3 + 3 ^ 2) / (v : ℝ) ≤ δ :=
      (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < v))).mpr (by linarith)
    exact h1.trans (by norm_num at h2 ⊢; exact h2)
  exact ⟨δ, v, hne, nontrivial_multiplicative_zmod v (by omega), inferInstance, hδ, hcardV, hbeta,
    hgen hcardV hbeta⟩

/-- Concrete `[Nontrivial]` realization of `le_freeInvariantPackingNum_of_isCancelSMul` on
`Multiplicative (ZMod v)` acting on `ZMod v` with `k = 3`, `t = 2`, `ε = 1 / 2`. -/
theorem exists_zmod_le_freeInvariantPackingNum_of_isCancelSMul :
    ∃ (c : ℝ) (v₀ v : ℕ) (_ : NeZero v),
      Nontrivial (Multiplicative (ZMod v)) ∧ Nontrivial (ZMod v) ∧
        IsCancelSMul (Multiplicative (ZMod v)) (ZMod v) ∧ 0 < c ∧ v₀ ≤ Fintype.card (ZMod v) ∧
        ((1 - (1 / 2 : ℝ)) * ((Fintype.card (ZMod v)).choose 2 : ℝ) -
            c * (nonFreeSubsetCount (Multiplicative (ZMod v)) (ZMod v) 2 : ℝ)) /
            ((3 : ℕ).choose 2 : ℝ) ≤
          (freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) 3 2 : ℝ) := by
  obtain ⟨c, hc, hv₀⟩ :=
    le_freeInvariantPackingNum_of_isCancelSMul.{0, 0} 3 2 (le_refl 2) (by decide)
  obtain ⟨v₀, hgeh⟩ := hv₀ (1 / 2 : ℝ) (by norm_num)
  let v : ℕ := max 3 v₀
  have hne : NeZero v := ⟨by omega⟩; have _ : Fact (1 < v) := ⟨by omega⟩
  have hcardV : v₀ ≤ Fintype.card (ZMod v) := by rw [ZMod.card]; exact le_max_right 3 v₀
  exact ⟨c, v₀, v, hne, nontrivial_multiplicative_zmod v (by omega), inferInstance, inferInstance,
    hc, hcardV, hgeh (G := Multiplicative (ZMod v)) (V := ZMod v) hcardV⟩

/-- Concrete `[Nontrivial]` realization of
`freeInvariantPackingNum_bounds_of_involutionCount_le_three` on `Multiplicative (ZMod v)` acting on
`ZMod v` with `k = 3`, `t = 2`, `ε = 1 / 2`. -/
theorem exists_zmod_freeInvariantPackingNum_of_involutionCount_le_three :
    ∃ (v₁ v : ℕ) (_ : NeZero v),
      Nontrivial (Multiplicative (ZMod v)) ∧ Nontrivial (ZMod v) ∧
        IsCancelSMul (Multiplicative (ZMod v)) (ZMod v) ∧
        Group.involutionCount (Multiplicative (ZMod v)) ≤ 3 ∧ v₁ ≤ Fintype.card (ZMod v) ∧
        (1 - (1 / 2 : ℝ)) * ((Fintype.card (ZMod v)).choose 2 : ℝ) / ((3 : ℕ).choose 2 : ℝ) ≤
            (freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) 3 2 : ℝ) ∧
          (freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) 3 2 : ℝ) ≤
            ((Fintype.card (ZMod v)).choose 2 : ℝ) / ((3 : ℕ).choose 2 : ℝ) := by
  obtain ⟨v₁, hv₁⟩ :=
    freeInvariantPackingNum_bounds_of_involutionCount_le_three.{0, 0} 3 2 (le_refl 2) (by decide)
      (1 / 2 : ℝ) (by norm_num)
  let v : ℕ := max 3 v₁
  have hne : NeZero v := ⟨by omega⟩; have _ : Fact (1 < v) := ⟨by omega⟩
  have hinv : Group.involutionCount (Multiplicative (ZMod v)) ≤ 3 :=
    (Group.involutionCount_zmod_le_one v).trans (by decide)
  have hcardV : v₁ ≤ Fintype.card (ZMod v) := by rw [ZMod.card]; exact le_max_right 3 v₁
  exact ⟨v₁, v, hne, nontrivial_multiplicative_zmod v (by omega), inferInstance, inferInstance,
    hinv, hcardV, hv₁ (G := Multiplicative (ZMod v)) (V := ZMod v) hinv hcardV⟩

/-- Concrete `[Nontrivial]` realization on `Fin 2 → ZMod 2` for `k = 3`:
`nonFreeSubsetCount = 6`, `freeInvariantPackingNum = 0`, every invariant `2`-`(4, 3, 1)`-packing is
empty, yet `1 ≤ packingNum (Fin 2 → ZMod 2) 3 2`. -/
theorem elementary_two_group_two_witness :
    let V := Fin 2 → ZMod 2; let G := Multiplicative V
    Nontrivial V ∧ Nontrivial G ∧ nonFreeSubsetCount G V 2 = 6 ∧
      freeInvariantPackingNum G V 3 2 = 0 ∧
      (∀ B : Finset (Finset V), B.IsTPacking 2 4 3 → B.IsInvariant G → B = ∅) ∧
      1 ≤ packingNum V 3 2 := by
  intro V G
  have hnu : nonFreeSubsetCount G V 2 = 6 := by rw [nonFreeSubsetCount_fin_zmod_two_two 2]; decide
  have hzero : freeInvariantPackingNum G V 3 2 = 0 :=
    freeInvariantPackingNum_fin_zmod_two_eq_zero (a := 2) (by decide)
  have hemp : ∀ B : Finset (Finset V), B.IsTPacking 2 4 3 → B.IsInvariant G → B = ∅ :=
    fun B hB hinv ↦ (eq_empty_of_isTPacking_isInvariant_fin_zmod_two (a := 2) (k := 3)
      ⟨1, rfl⟩ (le_refl 3) hB hinv).2
  let x₀ : V := 0; let x₁ : V := fun _ ↦ 1; let x₂ : V := fun i ↦ if i = 0 then 1 else 0
  have h01' : (0 : ZMod 2) ≠ 1 := by decide
  have h01 : x₀ ≠ x₁ := fun h ↦ h01' (congrFun h 0)
  have h02 : x₀ ≠ x₂ := fun h ↦ h01' (congrFun h 0)
  have h12 : x₁ ≠ x₂ := fun h ↦ h01'.symm (congrFun h 1)
  let β : Finset V := {x₀, x₁, x₂}
  have hβ_card : #β = 3 := by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  have hpack : ({β} : Finset (Finset V)).IsTPacking 2 (Fintype.card V) 3 :=
    isTPacking_iff_pairwise_inter_card_lt.mpr
      ⟨rfl, fun γ hγ ↦ (mem_singleton.mp hγ) ▸ hβ_card, by simp⟩
  exact ⟨inferInstance, inferInstance, hnu, hzero, hemp,
    by simpa only [card_singleton] using hpack.card_le_packingNum⟩

end ConcreteWitnesses

end Papers.arxiv_2610_10973
