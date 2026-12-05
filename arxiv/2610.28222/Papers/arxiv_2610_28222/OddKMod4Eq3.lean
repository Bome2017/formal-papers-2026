module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SecureDomination
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2610_28222.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_28222.AlphabetThreeCase
import Papers.arxiv_2610_28222.MenonBaseline
import Papers.arxiv_2610_28222.OddKMod4Eq1
import Papers.arxiv_2610_28222.OddKMod4Eq3Lower
import Papers.arxiv_2610_28222.OrderThreeCase

/-!
# Upper Bound for $k \equiv 3 \pmod 4$ and Main Assembly

This module binds the recursive block decomposition (`lem:blocks`) of $S_k^{p+3}$ into $k^p$
induced copies of $S_k^3$ whose inter-block edges join only extreme vertices directly to canonical
`PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete` declarations
(`SimpleGraph.sierpinskiPrefix`, `SimpleGraph.sierpinskiSuffix`, `SimpleGraph.sierpinskiJoin`,
`SimpleGraph.sierpinskiBlockIso`, and
`SimpleGraph.sierpinskiSuffix_mem_sierpinskiExtremeSet_of_adj_of_ne`), establishes the upper bound
$\gamma_s(S_k^n) \le (k^n + k^{n-3}) / 2$ for $k \equiv 3 \pmod 4$ with $k \ge 7$ and $n \ge 3$
(`thm:k3mod4-upper`), combines it with the lower bound to obtain
$\gamma_s(S_k^n) = (k^n + k^{n-3}) / 2$ (`thm:k3mod4`), assembles the full solution for odd
$k \ge 3$ (`thm:main` and `cor:complete`), and verifies the strict-gap remark and concrete
witnesses.

## Main declarations

- **Block decomposition (`lem:blocks`)**: `prefixPart`, `suffixPart`, `appendPrefixSuffix`,
  `lem_blocks_iso`, `lem_blocks_bridge_extreme`, `lem_blocks`.
- **Upper bound and exact formula for $k \equiv 3 \pmod 4$**: `thm_k3mod4_upper`, `thm_k3mod4`.
- **Main assembly**: `thm_main`, `thm_main_eq_three`, `thm_main_mod_four_eq_one`,
  `thm_main_mod_four_eq_three`, `cor_complete`.
- **Remark and non-vacuity checks**: `remark_k3mod4_strict_gap`, `witness_k7_n4_remark`,
  `witness_thm_main_k3_n3`, `witness_thm_main_k5_n3`, `witness_thm_main_k7_n3`,
  `witness_thm_main_k7_n4`.

## Source correspondence

`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`):
- `\label{lem:blocks}`: `prefixPart`, `suffixPart`, `appendPrefixSuffix`, `lem_blocks_iso`,
  `lem_blocks_bridge_extreme`, `lem_blocks`.
- `\label{thm:k3mod4-upper}`: `thm_k3mod4_upper`.
- `\label{thm:k3mod4}`: `thm_k3mod4`.
- `\label{thm:main}`: `thm_main`, `thm_main_eq_three`, `thm_main_mod_four_eq_one`,
  `thm_main_mod_four_eq_three`.
- `\label{cor:complete}`: `cor_complete`.
- Final remark: `remark_k3mod4_strict_gap`, `witness_k7_n4_remark`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Prefix–Suffix Splitting and Block Decomposition (`lem:blocks`) -/

/-- The first `p` coordinates of a vertex in $S_k^{p+3}$, bound to
`SimpleGraph.sierpinskiPrefix`. -/
public abbrev prefixPart {k : ℕ} (p : ℕ) (x : Fin (p + 3) → Fin k) : Fin p → Fin k :=
  SimpleGraph.sierpinskiPrefix (by omega : 3 ≤ p + 3) x

theorem prefixPart_def {k : ℕ} (p : ℕ) (x : Fin (p + 3) → Fin k) :
    prefixPart p x = fun i ↦ x ⟨i.1, by omega⟩ :=
  SimpleGraph.sierpinskiPrefix_def (by omega : 3 ≤ p + 3) x

theorem prefixPart_apply {k : ℕ} (p : ℕ) (x : Fin (p + 3) → Fin k) (i : Fin p) :
    prefixPart p x i = x ⟨i.1, by omega⟩ :=
  SimpleGraph.sierpinskiPrefix_apply (by omega : 3 ≤ p + 3) x i

/-- The last `3` coordinates of a vertex in $S_k^{p+3}$, bound to `SimpleGraph.sierpinskiSuffix`. -/
public abbrev suffixPart {k : ℕ} (p : ℕ) (x : Fin (p + 3) → Fin k) : Fin 3 → Fin k :=
  SimpleGraph.sierpinskiSuffix (by omega : 3 ≤ p + 3) x

theorem suffixPart_def {k : ℕ} (p : ℕ) (x : Fin (p + 3) → Fin k) :
    suffixPart p x = fun i ↦ x ⟨p + i.1, by omega⟩ := by
  ext i
  rw [suffixPart, SimpleGraph.sierpinskiSuffix_apply]
  simp

theorem suffixPart_apply {k : ℕ} (p : ℕ) (x : Fin (p + 3) → Fin k) (i : Fin 3) :
    suffixPart p x i = x ⟨p + i.1, by omega⟩ :=
  congr_fun (suffixPart_def p x) i

/-- Concatenating a `p`-coordinate prefix `z` with a `3`-coordinate suffix `y`, bound to
`SimpleGraph.sierpinskiJoin`. -/
public abbrev appendPrefixSuffix {k p : ℕ} (z : Fin p → Fin k) (y : Fin 3 → Fin k) :
    Fin (p + 3) → Fin k :=
  SimpleGraph.sierpinskiJoin (by omega : 3 ≤ p + 3) z y

@[simp]
theorem appendPrefixSuffix_apply_castAdd {k p : ℕ} (z : Fin p → Fin k) (y : Fin 3 → Fin k)
    (i : Fin p) :
    appendPrefixSuffix z y (Fin.castAdd 3 i) = z i :=
  SimpleGraph.sierpinskiJoin_apply_lt (by omega : 3 ≤ p + 3) z y (by simp)

@[simp]
theorem appendPrefixSuffix_apply_natAdd {k p : ℕ} (z : Fin p → Fin k) (y : Fin 3 → Fin k)
    (i : Fin 3) :
    appendPrefixSuffix z y (Fin.natAdd p i) = y i := by
  rw [appendPrefixSuffix, SimpleGraph.sierpinskiJoin_apply_ge (by omega : 3 ≤ p + 3) z y (by simp)]
  congr 1; ext; simp

theorem appendPrefixSuffix_def {k p : ℕ} (z : Fin p → Fin k) (y : Fin 3 → Fin k) :
    appendPrefixSuffix z y = Fin.append z y := by
  ext j
  by_cases hj : j.1 < p
  · obtain ⟨i, rfl⟩ : ∃ i : Fin p, Fin.castAdd 3 i = j := ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
    rw [Fin.append_left z y i, appendPrefixSuffix_apply_castAdd]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, Fin.natAdd p i = j :=
      ⟨⟨j.1 - p, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [Fin.append_right z y i, appendPrefixSuffix_apply_natAdd]

theorem prefixPart_appendPrefixSuffix {k p : ℕ} (z : Fin p → Fin k) (y : Fin 3 → Fin k) :
    prefixPart p (appendPrefixSuffix z y) = z :=
  SimpleGraph.sierpinskiPrefix_sierpinskiJoin (by omega : 3 ≤ p + 3) z y

theorem suffixPart_appendPrefixSuffix {k p : ℕ} (z : Fin p → Fin k) (y : Fin 3 → Fin k) :
    suffixPart p (appendPrefixSuffix z y) = y :=
  SimpleGraph.sierpinskiSuffix_sierpinskiJoin (by omega : 3 ≤ p + 3) z y

theorem appendPrefixSuffix_prefixPart_suffixPart {k : ℕ} (p : ℕ) (x : Fin (p + 3) → Fin k) :
    appendPrefixSuffix (prefixPart p x) (suffixPart p x) = x :=
  SimpleGraph.sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix (by omega : 3 ≤ p + 3) x

/-- Fixing the first `p` coordinates `z` of $S_k^{p+3}$ gives an induced subgraph isomorphic to
$S_k^3$, recalled from `SimpleGraph.sierpinskiBlockIso`. -/
public abbrev lem_blocks_iso (k p : ℕ) (z : Fin p → Fin k) :
    sierpinskiGraph k 3 ≃g
      ((sierpinskiGraph k (p + 3)).induce
        (SimpleGraph.sierpinskiBlock k (by omega : 3 ≤ p + 3) z)) :=
  (SimpleGraph.sierpinskiBlockIso k (by omega : 3 ≤ p + 3) z).symm

theorem lem_blocks_iso_apply (k p : ℕ) (z : Fin p → Fin k) (y : Fin 3 → Fin k) :
    (lem_blocks_iso k p z y).1 = appendPrefixSuffix z y :=
  SimpleGraph.sierpinskiBlockIso_symm_coe k (by omega : 3 ≤ p + 3) z y

theorem lem_blocks_iso_symm_apply (k p : ℕ) (z : Fin p → Fin k)
    (x : SimpleGraph.sierpinskiBlock k (by omega : 3 ≤ p + 3) z) :
    (lem_blocks_iso k p z).symm x = suffixPart p x.1 :=
  SimpleGraph.sierpinskiBlockIso_apply k (by omega : 3 ≤ p + 3) z x

/-- Every edge of $S_k^{p+3}$ joining two distinct `p`-prefix blocks has both endpoints extreme
in their respective $S_k^3$ copies. -/
theorem lem_blocks_bridge_extreme {k p : ℕ} {u v : Fin (p + 3) → Fin k}
    (hadj : (sierpinskiGraph k (p + 3)).Adj u v) (hne : prefixPart p u ≠ prefixPart p v) :
    IsExtremeVertex k 3 (suffixPart p u) ∧ IsExtremeVertex k 3 (suffixPart p v) :=
  SimpleGraph.sierpinskiSuffix_mem_sierpinskiExtremeSet_of_adj_of_ne hne
    (SimpleGraph.mem_sierpinskiBlock.mpr rfl) (SimpleGraph.mem_sierpinskiBlock.mpr rfl) hadj

/-- Lemma `lem:blocks`: fixing the first `p` coordinates gives an induced copy of $S_k^3$, and
every inter-block edge has both endpoints extreme in their respective copies of $S_k^3$. -/
theorem lem_blocks (k p : ℕ) :
    (∀ z : Fin p → Fin k,
      Nonempty (sierpinskiGraph k 3 ≃g
        ((sierpinskiGraph k (p + 3)).induce
          (SimpleGraph.sierpinskiBlock k (by omega : 3 ≤ p + 3) z)))) ∧
    (∀ {u v : Fin (p + 3) → Fin k},
      (sierpinskiGraph k (p + 3)).Adj u v → prefixPart p u ≠ prefixPart p v →
        IsExtremeVertex k 3 (suffixPart p u) ∧ IsExtremeVertex k 3 (suffixPart p v)) :=
  ⟨fun z ↦ ⟨lem_blocks_iso k p z⟩, fun hadj hne ↦ lem_blocks_bridge_extreme hadj hne⟩

/-! ### 2. Upper Bound and Exact Formula for $k \equiv 3 \pmod 4$ -/

/-- Theorem `thm:k3mod4-upper`: for $k \equiv 3 \pmod 4$, $k \ge 7$, and $n \ge 3$,
$\gamma_s(S_k^n) \le (k^n + k^{n-3}) / 2$. -/
theorem thm_k3mod4_upper {k n : ℕ} (hk4 : k % 4 = 3) (hk : 7 ≤ k) (hn : 3 ≤ n) :
    (sierpinskiGraph k n).secureDominationNumber ≤ (k ^ n + k ^ (n - 3)) / 2 := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 3 := ⟨n - 3, by omega⟩
  have hk_odd : Odd k := ⟨(k - 1) / 2, by omega⟩
  obtain ⟨D₀, hD₀_sec, hD₀_card, hD₀_noext⟩ := cor_n3_noextreme hk4
  obtain ⟨hD₀_sec_set, hD₀_dom⟩ :=
    ((sierpinskiGraph k 3).isSecureDominatingSet_iff _).mp hD₀_sec
  have hD₀_card_eq : D₀.card = (k ^ 3 + 1) / 2 := hD₀_card.trans (thm_n3 hk_odd (by omega))
  let D : Finset (Fin (p + 3) → Fin k) := Finset.univ.filter fun x ↦ suffixPart p x ∈ D₀
  have hmem_D : ∀ x, x ∈ D ↔ suffixPart p x ∈ D₀ := fun x ↦ by simp [D]
  have hD_dom :
      (sierpinskiGraph k (p + 3)).IsDominatingSet (D : Set (Fin (p + 3) → Fin k)) := by
    intro u hu
    rw [Finset.mem_coe, hmem_D] at hu
    obtain ⟨y, hyD₀, huy⟩ := hD₀_dom (suffixPart p u) (by simpa using hu)
    let v := appendPrefixSuffix (prefixPart p u) y
    refine ⟨v, Finset.mem_coe.mpr ((hmem_D v).mpr (by simpa [v] using hyD₀)), ?_⟩
    let e := lem_blocks_iso k p (prefixPart p u)
    have hadj := e.map_adj_iff.mpr huy
    change (sierpinskiGraph k (p + 3)).Adj (e (suffixPart p u)).1 (e y).1 at hadj
    have h1 : (e (suffixPart p u)).1 = u := by
      rw [lem_blocks_iso_apply]
      exact appendPrefixSuffix_prefixPart_suffixPart p u
    have h2 : (e y).1 = v := by simp [e, v]
    rwa [h1, h2] at hadj
  have hD_sec :
      (sierpinskiGraph k (p + 3)).IsSecureSet (D : Set (Fin (p + 3) → Fin k)) := by
    rw [(sierpinskiGraph k (p + 3)).isSecureSet_coe_iff_finsetClosedNeighborFinset]
    refine ⟨?_, fun X _ hXD ↦ ?_⟩
    · obtain ⟨y₀, hy₀⟩ := hD₀_sec_set.nonempty
      let z₀ : Fin p → Fin k := fun _ ↦ ⟨0, by omega⟩
      exact ⟨appendPrefixSuffix z₀ y₀, (hmem_D _).mpr (by simpa using hy₀)⟩
    · let Xz : (Fin p → Fin k) → Finset (Fin 3 → Fin k) := fun z ↦
        (X.filter fun x ↦ prefixPart p x = z).image (suffixPart p)
      have hXz_sub : ∀ z, Xz z ⊆ D₀ := by
        intro z y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (hmem_D x).mp (hXD (Finset.mem_filter.mp hx).1)
      have hN_iff : ∀ w : Fin (p + 3) → Fin k,
          w ∈ (sierpinskiGraph k (p + 3)).finsetClosedNeighborFinset X ↔
            suffixPart p w ∈
              (sierpinskiGraph k 3).finsetClosedNeighborFinset (Xz (prefixPart p w)) := by
        intro w
        rw [(sierpinskiGraph k (p + 3)).mem_finsetClosedNeighborFinset,
          (sierpinskiGraph k 3).mem_finsetClosedNeighborFinset]
        constructor
        · rintro (hwX | ⟨x, hxX, hxw⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwX, rfl⟩, rfl⟩)
          · have hx_noext : ¬ IsExtremeVertex k 3 (suffixPart p x) :=
              hD₀_noext _ ((hmem_D x).mp (hXD hxX))
            have hpref : prefixPart p x = prefixPart p w := by
              by_contra hne
              exact hx_noext (lem_blocks_bridge_extreme hxw hne).1
            refine Or.inr
              ⟨suffixPart p x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hpref⟩, rfl⟩,
                ?_⟩
            let e := lem_blocks_iso k p (prefixPart p w)
            rw [← e.map_adj_iff]
            have h1 : (e (suffixPart p x)).1 = x := by
              rw [lem_blocks_iso_apply, ← hpref]
              exact appendPrefixSuffix_prefixPart_suffixPart p x
            have h2 : (e (suffixPart p w)).1 = w := by
              rw [lem_blocks_iso_apply]
              exact appendPrefixSuffix_prefixPart_suffixPart p w
            change (sierpinskiGraph k (p + 3)).Adj (e (suffixPart p x)).1 (e (suffixPart p w)).1
            rwa [h1, h2]
        · rintro (hwXz | ⟨y', hy', hy'w⟩)
          · obtain ⟨x, hx, heqy⟩ := Finset.mem_image.mp hwXz
            rw [Finset.mem_filter] at hx
            have hxw : x = w := by
              rw [← appendPrefixSuffix_prefixPart_suffixPart p x,
                ← appendPrefixSuffix_prefixPart_suffixPart p w, hx.2, heqy]
            exact Or.inl (hxw ▸ hx.1)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
            rw [Finset.mem_filter] at hx
            refine Or.inr ⟨x, hx.1, ?_⟩
            let e := lem_blocks_iso k p (prefixPart p w)
            have hadj := e.map_adj_iff.mpr hy'w
            have h1 : (e (suffixPart p x)).1 = x := by
              rw [lem_blocks_iso_apply, ← hx.2]
              exact appendPrefixSuffix_prefixPart_suffixPart p x
            have h2 : (e (suffixPart p w)).1 = w := by
              rw [lem_blocks_iso_apply]
              exact appendPrefixSuffix_prefixPart_suffixPart p w
            change (sierpinskiGraph k (p + 3)).Adj
              (e (suffixPart p x)).1 (e (suffixPart p w)).1 at hadj
            rwa [h1, h2] at hadj
      set NX := (sierpinskiGraph k (p + 3)).finsetClosedNeighborFinset X
      have hcard_sdiff : (NX \ D).card = ∑ z : Fin p → Fin k,
          ((sierpinskiGraph k 3).finsetClosedNeighborFinset (Xz z) \ D₀).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := prefixPart p) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        refine Finset.card_bij (fun w _ ↦ suffixPart p w) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter, Finset.mem_sdiff] at hw
          rw [Finset.mem_sdiff, ← hw.2, ← hN_iff w, ← hmem_D w]
          exact hw.1
        · intro w₁ hw₁ w₂ hw₂ heq
          rw [Finset.mem_filter] at hw₁ hw₂
          rw [← appendPrefixSuffix_prefixPart_suffixPart p w₁,
            ← appendPrefixSuffix_prefixPart_suffixPart p w₂, hw₁.2, hw₂.2, heq]
        · intro y hy
          rw [Finset.mem_sdiff] at hy
          refine ⟨appendPrefixSuffix z y,
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ?_, by simp⟩, by simp⟩
          rw [hN_iff, hmem_D]
          simpa using hy
      have hcard_inter : (NX ∩ D).card = ∑ z : Fin p → Fin k,
          ((sierpinskiGraph k 3).finsetClosedNeighborFinset (Xz z) ∩ D₀).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := prefixPart p) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        refine Finset.card_bij (fun w _ ↦ suffixPart p w) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter, Finset.mem_inter] at hw
          rw [Finset.mem_inter, ← hw.2, ← hN_iff w, ← hmem_D w]
          exact hw.1
        · intro w₁ hw₁ w₂ hw₂ heq
          rw [Finset.mem_filter] at hw₁ hw₂
          rw [← appendPrefixSuffix_prefixPart_suffixPart p w₁,
            ← appendPrefixSuffix_prefixPart_suffixPart p w₂, hw₁.2, hw₂.2, heq]
        · intro y hy
          rw [Finset.mem_inter] at hy
          refine ⟨appendPrefixSuffix z y,
            Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ?_, by simp⟩, by simp⟩
          rw [hN_iff, hmem_D]
          simpa using hy
      have hper : ∀ z : Fin p → Fin k,
          ((sierpinskiGraph k 3).finsetClosedNeighborFinset (Xz z) \ D₀).card ≤
            ((sierpinskiGraph k 3).finsetClosedNeighborFinset (Xz z) ∩ D₀).card := by
        intro z
        by_cases hz : (Xz z).Nonempty
        · exact ((sierpinskiGraph k 3).isSecureSet_coe_iff_finsetClosedNeighborFinset D₀).mp
            hD₀_sec_set |>.2 (Xz z) hz (hXz_sub z)
        · rw [Finset.not_nonempty_iff_eq_empty] at hz
          simp [hz]
      rw [hcard_sdiff, hcard_inter]
      exact Finset.sum_le_sum fun z _ ↦ hper z
  have hD_card : D.card = k ^ p * D₀.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := prefixPart p) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ z : Fin p → Fin k, (D.filter fun x ↦ prefixPart p x = z).card = D₀.card := by
      intro z
      refine Finset.card_bij (fun x _ ↦ suffixPart p x) ?_ ?_ ?_
      · intro x hx
        exact (hmem_D x).mp (Finset.mem_filter.mp hx).1
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        rw [← appendPrefixSuffix_prefixPart_suffixPart p x₁,
          ← appendPrefixSuffix_prefixPart_suffixPart p x₂, hx₁.2, hx₂.2, heq]
      · intro y hy
        exact ⟨appendPrefixSuffix z y,
          Finset.mem_filter.mpr ⟨(hmem_D _).mpr (by simpa using hy), by simp⟩, by simp⟩
    rw [Finset.sum_congr rfl (fun z _ ↦ hfib z), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨q, hq⟩ := hk_odd.pow (n := 3)
  have h2D₀ : 2 * D₀.card = k ^ 3 + 1 := by
    rw [hD₀_card_eq, hq]
    omega
  have h2D : 2 * D.card = k ^ (p + 3) + k ^ (p + 3 - 3) := by
    calc 2 * D.card
        = k ^ p * (2 * D₀.card) := by rw [hD_card]; ring
      _ = k ^ p * (k ^ 3 + 1) := by rw [h2D₀]
      _ = k ^ (p + 3) + k ^ (p + 3 - 3) := by
          rw [mul_add, mul_one, ← pow_add, show p + 3 - 3 = p by omega]
  have hD_exact : D.card = (k ^ (p + 3) + k ^ (p + 3 - 3)) / 2 := by omega
  have hD_sec_dom :
      (sierpinskiGraph k (p + 3)).IsSecureDominatingSet (D : Set (Fin (p + 3) → Fin k)) :=
    ((sierpinskiGraph k (p + 3)).isSecureDominatingSet_iff _).mpr ⟨hD_sec, hD_dom⟩
  exact ((sierpinskiGraph k (p + 3)).secureDominationNumber_le_of_isSecureDominatingSet
    hD_sec_dom).trans_eq hD_exact

/-- Theorem `thm:k3mod4`: for $k \equiv 3 \pmod 4$, $k \ge 7$, and $n \ge 3$,
$\gamma_s(S_k^n) = (k^n + k^{n-3}) / 2$. -/
theorem thm_k3mod4 {k n : ℕ} (hk4 : k % 4 = 3) (hk : 7 ≤ k) (hn : 3 ≤ n) :
    (sierpinskiGraph k n).secureDominationNumber = (k ^ n + k ^ (n - 3)) / 2 :=
  le_antisymm (thm_k3mod4_upper hk4 hk hn) (thm_k3mod4_lower_secureDominationNumber hk4 hk hn)

/-! ### 3. Main Assembly (`thm:main` and `cor:complete`) -/

/-- Theorem `thm:main`: complete determination of $\gamma_s(S_k^n)$ for odd $k \ge 3$ and
$n \ge 3$. -/
theorem thm_main {k n : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) (hn : 3 ≤ n) :
    (sierpinskiGraph k n).secureDominationNumber =
      if k = 3 ∨ k % 4 = 1 then (k ^ n + 1) / 2 else (k ^ n + k ^ (n - 3)) / 2 := by
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hkodd
  split_ifs with hcond
  · rcases hcond with rfl | h1
    · exact thm_k3 (by omega)
    · exact thm_k1 h1 (by omega) hn
  · have h3 : k % 4 = 3 := by omega
    exact thm_k3mod4 h3 (by omega) hn

/-- Branch projection of `thm:main` for $k = 3$ and $n \ge 3$. -/
theorem thm_main_eq_three {n : ℕ} (hn : 3 ≤ n) :
    (sierpinskiGraph 3 n).secureDominationNumber = (3 ^ n + 1) / 2 :=
  thm_k3 (by omega)

/-- Branch projection of `thm:main` for $k \equiv 1 \pmod 4$, $k \ge 3$, and $n \ge 3$. -/
theorem thm_main_mod_four_eq_one {k n : ℕ} (hk4 : k % 4 = 1) (hk3 : 3 ≤ k) (hn : 3 ≤ n) :
    (sierpinskiGraph k n).secureDominationNumber = (k ^ n + 1) / 2 :=
  thm_k1 hk4 (by omega) hn

/-- Branch projection of `thm:main` for $k \equiv 3 \pmod 4$, $k \ge 7$, and $n \ge 3$. -/
theorem thm_main_mod_four_eq_three {k n : ℕ} (hk4 : k % 4 = 3) (hk7 : 7 ≤ k) (hn : 3 ≤ n) :
    (sierpinskiGraph k n).secureDominationNumber = (k ^ n + k ^ (n - 3)) / 2 :=
  thm_k3mod4 hk4 hk7 hn

/-- Corollary `cor:complete`: complete formula for $\gamma_s(S_k^n)$ for all odd $k \ge 3$ and
all $n \ge 1$. -/
theorem cor_complete {k n : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) (hn : 1 ≤ n) :
    (sierpinskiGraph k n).secureDominationNumber =
      if n = 1 then (k + 1) / 2
      else if n = 2 then k * (k + 1) / 2 - 1
      else if k = 3 ∨ k % 4 = 1 then (k ^ n + 1) / 2
      else (k ^ n + k ^ (n - 3)) / 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte]
    exact (thm_known_menon_one (by omega)).1.trans (thm_known_menon_one (by omega)).2
  · simp only [hn1, ↓reduceIte]
    by_cases hn2 : n = 2
    · subst hn2
      simp only [↓reduceIte, thm_known_menon_two_odd (by omega : 1 < k) hkodd]
      obtain ⟨r, rfl⟩ := hkodd
      have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have h2 : (2 * r + 1) * (2 * r + 1 + 1) = (2 * r + 1) * (r + 1) * 2 := by ring
      rw [h1, h2, Nat.mul_div_cancel _ (by decide)]
    · simp only [hn2, ↓reduceIte]
      exact thm_main hkodd hk3 (by omega)

/-! ### 4. Final Remark and Non-Vacuity Witnesses -/

/-- Final remark: for $k \equiv 3 \pmod 4$, $k \ge 7$, and $n \ge 4$, the half-order bound
$(k^n + 1)/2$ is strictly smaller than $\gamma_s(S_k^n)$. -/
theorem remark_k3mod4_strict_gap {k n : ℕ} (hk4 : k % 4 = 3) (hk : 7 ≤ k) (hn : 4 ≤ n) :
    (k ^ n + 1) / 2 < (sierpinskiGraph k n).secureDominationNumber := by
  rw [thm_k3mod4 hk4 hk (by omega)]
  have hpow : 7 ≤ k ^ (n - 3) := by
    calc 7 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ (n - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Concrete witness for the strict gap at `k = 7`, `n = 4`: `1201 < 1204 = γ_s(S_7^4)`. -/
theorem witness_k7_n4_remark :
    (sierpinskiGraph 7 4).secureDominationNumber = 1204 ∧
      (7 ^ 4 + 1) / 2 = 1201 ∧
      (7 ^ 4 + 1) / 2 < (sierpinskiGraph 7 4).secureDominationNumber := by
  have hval : (sierpinskiGraph 7 4).secureDominationNumber = 1204 := by
    rw [thm_k3mod4 (by decide) (by decide) (by decide)]
    norm_num
  refine ⟨hval, by norm_num, ?_⟩
  omega

/-- Concrete witness for `thm:main` at `(k = 3, n = 3)`: `γ_s(S_3^3) = 14`. -/
theorem witness_thm_main_k3_n3 :
    (sierpinskiGraph 3 3).secureDominationNumber = 14 := by
  rw [thm_main (by decide) (by decide) (by decide)]
  norm_num

/-- Concrete witness for `thm:main` at `(k = 5, n = 3)`: `γ_s(S_5^3) = 63`. -/
theorem witness_thm_main_k5_n3 :
    (sierpinskiGraph 5 3).secureDominationNumber = 63 := by
  rw [thm_main (by decide) (by decide) (by decide)]
  norm_num

/-- Concrete witness for `thm:main` at `(k = 7, n = 3)`: `γ_s(S_7^3) = 172`. -/
theorem witness_thm_main_k7_n3 :
    (sierpinskiGraph 7 3).secureDominationNumber = 172 := by
  rw [thm_main (by decide) (by decide) (by decide)]
  norm_num

/-- Concrete witness for `thm:main` at `(k = 7, n = 4)`: `γ_s(S_7^4) = 1204`. -/
theorem witness_thm_main_k7_n4 :
    (sierpinskiGraph 7 4).secureDominationNumber = 1204 := by
  rw [thm_main (by decide) (by decide) (by decide)]
  norm_num

end Papers.arxiv_2610_28222
