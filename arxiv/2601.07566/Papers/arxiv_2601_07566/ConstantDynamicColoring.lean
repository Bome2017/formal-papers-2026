module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, "Dynamic $(Δ+ 1)$
   Vertex Coloring", arXiv:2601.07566, https://arxiv.org/abs/2601.07566. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_07566/README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2601_07566.LevelDataStructure
public import Papers.arxiv_2601_07566.Preliminaries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constant-Time Dynamic $(\Delta + 1)$-Coloring ($\mathcal{A}_{\mathrm{constant}}$, BGKLS 2022)

This module formalizes Section 3.2 (`subsec:constant_dyn_d+1_bh`) of Noam Benson-Tilsen,
*Dynamic $(\Delta + 1)$ Vertex Coloring* (`arXiv:2601.07566`), covering:

- The integer level structure $\ell : V \to \{-1, \ldots, L\}$ and lower-neighbor counter
  $\phi(v, \ell^*) = |\{u \in N(v) \mid \ell(u) < \ell^*\}|$.
- Invariant 3.4 (`inv:palette_size`): repaired lower bound $|\mathcal{D}_{N(v)}| \ge
  (3^{\ell(v)} + 1) / 2$ after `Random recolor`, deterministic palette size $1$ at
  $\ell(v) = -1$, and a counterexample refuting the literal printed "at most" bound.
- Algorithms 4–7 (`alg:insert_const`, `alg:recolor_const`, `alg:det_recolor`,
  `alg:rand_recolor`): lexicographic termination proof and proper-coloring preservation.
- Section 3.2.2 (`subsubsec:analysis_const`): level classification trichotomy (Figure 2),
  original-heavy $\ge 3/8$ fraction, `psdur ≤ dur`, oblivious short-epoch probability bound
  (BGKLS22 Lemma 3.11 core), adaptive adversary contrast (Figure 4), and the
  $O(1 + n(\log n + \Delta)/t)$ amortization bound.

## Main definitions

- `Papers.arxiv_2601_07566.ConstLevelRange`, `phiCount`, `constThreshold`: level structure.
- `Papers.arxiv_2601_07566.detRecolor`, `raiseLevel`, `recolorConst`, `edgeInsertConst`:
  Algorithms 6, 7, 5, and 4.
- `Papers.arxiv_2601_07566.EpochType`, `LevelKind`, `classifyLevel`: epoch classification.
- `Papers.arxiv_2601_07566.epochPrefix`, `epochDuration`, `epochPseudoDuration`:
  duration and pseudo-duration.

## Main results

- `Papers.arxiv_2601_07566.invPaletteSize_of_raiseLevel` and
  `counterexample_invPaletteSize_literal_atMost`: repaired Invariant 3.4 and counterexample to
  the literal "at most" wording.
- `Papers.arxiv_2601_07566.detRecolor_valid`, `recolorConst_valid`, and
  `edgeInsertConst_valid`: termination and correctness of Algorithms 4–7.
- `Papers.arxiv_2601_07566.originalHeavy_original_fraction_gt`: strictly more than $3/8$ of
  epochs in an original-heavy level are original.
- `Papers.arxiv_2601_07566.epochPseudoDuration_le_duration`,
  `oblivious_short_pseudoDuration_prob_le`, and `adaptive_adversary_pseudoDuration_eq_one`:
  pseudo-duration bounds for oblivious vs. adaptive adversaries.
-/

public section

namespace Papers.arxiv_2601_07566

open SimpleGraph

section ConstLevels

variable {V : Type*}

/-- Valid integer level range `ℓ(v) ∈ {-1, ..., L}` for `A_constant`
(`arXiv:2601.07566`, Section 3.2). -/
def ConstLevelRange (L : ℕ) (ℓ : V → ℤ) : Prop :=
  ∀ v : V, -1 ≤ ℓ v ∧ ℓ v ≤ (L : ℤ)

/-- Constant `-1` level assignment satisfies `ConstLevelRange L`. -/
theorem constLevelRange_neg_one (L : ℕ) : ConstLevelRange L (fun _ : V ↦ (-1 : ℤ)) :=
  fun _ ↦ ⟨le_refl _, by dsimp only; omega⟩

/-- Constant `0` level assignment satisfies `ConstLevelRange L`. -/
theorem constLevelRange_zero (L : ℕ) : ConstLevelRange L (fun _ : V ↦ (0 : ℤ)) :=
  fun _ ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Number `φ(v, l) = |{u ∈ N(v) | ℓ(u) < l}|` of neighbors of `v` strictly below level `l`
(`arXiv:2601.07566`, Section 3.2.1). -/
def phiCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : V → ℤ) (v : V) (l : ℤ) : ℕ :=
  ((G.neighborFinset v).filter fun u ↦ ℓ u < l).card

/-- `phiCount G ℓ v (ℓ v)` equals `|L(v)|`. -/
theorem phiCount_self_eq_card_downNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : V → ℤ) (v : V) :
    phiCount G ℓ v (ℓ v) = (downNeighbors G ℓ v).card := by
  unfold phiCount
  congr 1
  ext u
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, mem_downNeighbors_iff]

/-- `phiCount` is monotone in the threshold `l`. -/
theorem phiCount_mono [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : V → ℤ) (v : V) {l₁ l₂ : ℤ} (h : l₁ ≤ l₂) :
    phiCount G ℓ v l₁ ≤ phiCount G ℓ v l₂ := by
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 h⟩

/-- `phiCount` is bounded above by `G.degree v`. -/
theorem phiCount_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : V → ℤ) (v : V) (l : ℤ) :
    phiCount G ℓ v l ≤ G.degree v :=
  (Finset.card_filter_le _ _).trans (G.card_neighborFinset_eq_degree v).le

/-- Updating `ℓ` at `v` does not change `phiCount` at `v` (since `G` is loopless). -/
theorem phiCount_update_self [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : V → ℤ) (v : V) (k l : ℤ) :
    phiCount G (Function.update ℓ v k) v l = phiCount G ℓ v l := by
  unfold phiCount
  congr 1
  refine Finset.filter_congr fun u hu ↦ ?_
  have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
  rw [Function.update_of_ne huv]

/-- Threshold `3^{l + 2}` used by Algorithms 5 and 7 (`arXiv:2601.07566`, Section 3.2.1). -/
def constThreshold (l : ℤ) : ℕ :=
  3 ^ (l + 2).toNat

/-- Under `ConstLevelRange L ℓ`, every vertex at level `-1` satisfies `φ(v, -1) = 0 < 3^1`,
so Algorithm 5 always chooses `Deterministic recolor` at level `-1`. -/
theorem phiCount_neg_one_lt_threshold [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℕ} {ℓ : V → ℤ} (hrng : ConstLevelRange L ℓ) (v : V) :
    phiCount G ℓ v (-1) < constThreshold (-1) := by
  have hemp : ((G.neighborFinset v).filter fun u ↦ ℓ u < (-1 : ℤ)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hlt : ℓ u < -1 := (Finset.mem_filter.mp hu).2
    have hge := (hrng u).1
    omega
  rw [phiCount, hemp, Finset.card_empty]
  decide

end ConstLevels

section Algorithms4To7

variable {V : Type*}

/-- Algorithm 6 (`alg:det_recolor`, `Deterministic recolor`, `arXiv:2601.07566`, Section 3.2.1):
selects a blank color `c ∈ D_{N(v)}` with no conflicting down-neighbor, assigns `χ(v) ← c`,
and moves `v` to level `-1`. -/
noncomputable def detRecolor [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (ℓ : V → ℤ) (χ : V → Fin (Δ + 1)) (v : V) : (V → ℤ) × (V → Fin (Δ + 1)) :=
  let hne : (blankColors G χ v).Nonempty :=
    blankColors_nonempty χ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le (hdeg v))
  let c := hne.choose
  (Function.update ℓ v (-1), Function.update χ v c)

/-- Correctness of Algorithm 6 (`alg:det_recolor`, `arXiv:2601.07566`, Section 3.2.1):
preserves `ConstLevelRange L`, sets `ℓ'(v) = -1`, picks a color in `D_{N(v)} ∩ B_{N(v)}`, and
restores a proper `(Δ + 1)`-coloring whenever all pre-existing conflicts are incident to `v`. -/
theorem detRecolor_valid [Fintype V] [DecidableEq V] {Δ L : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {ℓ : V → ℤ} (hrng : ConstLevelRange L ℓ) (χ : V → Fin (Δ + 1)) (v : V)
    (hother : ∀ ⦃x y : V⦄, G.Adj x y → x ≠ v → y ≠ v → χ x ≠ χ y) :
    let res := detRecolor G hdeg ℓ χ v
    ConstLevelRange L res.1 ∧
    res.1 v = -1 ∧
    res.2 v ∈ subpalette G χ ℓ v ∧
    IsProperColoring G res.2 := by
  dsimp only [detRecolor]
  have hne : (blankColors G χ v).Nonempty :=
    blankColors_nonempty χ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le (hdeg v))
  have hc_blank : hne.choose ∈ blankColors G χ v := hne.choose_spec
  refine ⟨?_, Function.update_self v (-1) ℓ, ?_, ?_⟩
  · intro u
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self]
      exact ⟨le_refl _, by omega⟩
    · rw [Function.update_of_ne huv]
      exact hrng u
  · rw [Function.update_self, subpalette_eq_blank_union_unique]
    exact Finset.mem_union_left _ hc_blank
  · exact IsProperColoring.of_forall fun x y hxy ↦
      isProper_update_of_mem_blankColors (hother := fun hab ha hb ↦ hother hab ha hb) hc_blank hxy

/-- The level-raising `while` loop of Algorithm 7 (`alg:rand_recolor`, `arXiv:2601.07566`,
Section 3.2.1): starting from `cur`, increments `cur` while `cur < L` and
`φ(v, cur + 1) ≥ 3^{cur + 2}`. -/
def raiseLevel [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (ℓ : V → ℤ) (v : V) (cur : ℤ) : ℤ :=
  if h : cur < (L : ℤ) ∧ constThreshold cur ≤ phiCount G ℓ v (cur + 1) then
    raiseLevel G L ℓ v (cur + 1)
  else cur
termination_by (L - cur).toNat
decreasing_by omega

/-- Postconditions of `raiseLevel` (`arXiv:2601.07566`, Algorithm 7 `alg:rand_recolor`):
given `0 ≤ cur ≤ L`, `φ(v, cur) ≥ 3^{cur + 1}`, and `G.degree v < 3^{L + 2}`, `raiseLevel`
terminates at `cur'` with `cur ≤ cur' ≤ L`, `φ(v, cur') ≥ 3^{cur' + 1}`, and
`φ(v, cur' + 1) < 3^{cur' + 2}`. -/
theorem raiseLevel_spec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℕ} (ℓ : V → ℤ) (v : V) (hdegL : G.degree v < 3 ^ (L + 2))
    {cur : ℤ} (hcur0 : 0 ≤ cur) (hcurL : cur ≤ (L : ℤ))
    (hphi : 3 ^ (cur + 1).toNat ≤ phiCount G ℓ v cur) :
    let cur' := raiseLevel G L ℓ v cur
    cur ≤ cur' ∧ cur' ≤ (L : ℤ) ∧
    3 ^ (cur' + 1).toNat ≤ phiCount G ℓ v cur' ∧
    phiCount G ℓ v (cur' + 1) < constThreshold cur' := by
  rw [raiseLevel]
  split_ifs with h
  · have hnext : 3 ^ (cur + 1 + 1).toNat ≤ phiCount G ℓ v (cur + 1) := by
      have heq : (cur + 1 + 1).toNat = (cur + 2).toNat := by congr 1; omega
      simpa [constThreshold, heq] using h.2
    have hrec := raiseLevel_spec G ℓ v hdegL (cur := cur + 1) (by omega) (by omega) hnext
    exact ⟨le_trans (by omega) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
  · refine ⟨le_refl _, hcurL, hphi, ?_⟩
    by_cases hlt : cur < (L : ℤ)
    · by_contra hge
      push Not at hge
      exact h ⟨hlt, hge⟩
    · have heq : cur = (L : ℤ) := by omega
      subst heq
      have hthr : constThreshold (L : ℤ) = 3 ^ (L + 2) := by
        have hto : ((L : ℤ) + 2).toNat = L + 2 := by omega
        simp [constThreshold, hto]
      rw [hthr]
      exact lt_of_le_of_lt (phiCount_le_degree G ℓ v _) hdegL
termination_by (L - cur).toNat
decreasing_by omega

/-- Repaired Invariant 3.4 (`inv:palette_size`, `arXiv:2601.07566`, Section 3.2):
when `Random recolor` moves `v` from level `ℓ(v) ≥ 0` (with `φ(v, ℓ(v)) ≥ 3^{ℓ(v) + 2}`)
to `cur' = raiseLevel G L ℓ v (ℓ v)`, the sampling subpalette `D_{N(v)}` at level `cur'` has
size strictly greater than `(3^{cur'} + 1) / 2` (in fact `≥ 3^{cur' + 1} / 2 + 1`). -/
theorem invPaletteSize_of_raiseLevel [Fintype V] [DecidableEq V] {Δ L : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → ℤ) (χ : V → Fin (Δ + 1)) (v : V)
    (hdeg : G.degree v ≤ Δ) (hdegL : G.degree v < 3 ^ (L + 2))
    (hl0 : 0 ≤ ℓ v) (hlL : ℓ v ≤ (L : ℤ))
    (htrig : constThreshold (ℓ v) ≤ phiCount G ℓ v (ℓ v)) :
    let cur' := raiseLevel G L ℓ v (ℓ v)
    let ℓ' := Function.update ℓ v cur'
    ((3 ^ cur'.toNat : ℕ) + 1 : ℝ) / 2 < ((subpalette G χ ℓ' v).card : ℝ) := by
  intro cur' ℓ'
  have hphi0 : 3 ^ (ℓ v + 1).toNat ≤ phiCount G ℓ v (ℓ v) := by
    have hpow : 3 ^ (ℓ v + 1).toNat ≤ 3 ^ (ℓ v + 2).toNat :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact hpow.trans htrig
  have hspec := raiseLevel_spec G ℓ v hdegL hl0 hlL hphi0
  have hsub := card_subpalette_ge_half_down_add_one (G := G) χ ℓ' (v := v)
    (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le hdeg)
  have hdn : (downNeighbors G ℓ' v).card = phiCount G ℓ v cur' := by
    rw [← phiCount_self_eq_card_downNeighbors, show ℓ' v = cur' from Function.update_self _ _ _]
    exact phiCount_update_self G ℓ v cur' cur'
  have hpow3 : 3 ^ cur'.toNat ≤ 3 ^ (cur' + 1).toNat :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hle_dn : 3 ^ cur'.toNat ≤ (downNeighbors G ℓ' v).card := by
    rw [hdn]
    exact hpow3.trans hspec.2.2.1
  have hle_dn_r : ((3 ^ cur'.toNat : ℕ) : ℝ) ≤ ((downNeighbors G ℓ' v).card : ℝ) := by
    exact_mod_cast hle_dn
  linarith

/-- Counterexample refuting the literal "at most `(3^{ℓ(v)} + 1) / 2`" wording in Invariant 3.4
(`arXiv:2601.07566`, `inv:palette_size`): on the `10`-vertex star graph (`Δ = 9`, `L = 2`),
entering `Random recolor` at `ℓ(0) = 0` with `9` down-neighbors at level `-1` yields
`cur' = 1` (since `φ(0, 1) = 9 ≥ 3^2`) and `(3^1 + 1) / 2 = 2 < 10 = |D_{N(0)}|`. -/
theorem counterexample_invPaletteSize_literal_atMost :
    let G : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun a b ↦ a = 0 ∨ b = 0
    let ℓ : Fin 10 → ℤ := fun u ↦ if u = 0 then 0 else -1
    let χ : Fin 10 → Fin 10 := fun u ↦ u
    let cur' := raiseLevel G 2 ℓ 0 (ℓ 0)
    let ℓ' := Function.update ℓ 0 cur'
    constThreshold (ℓ 0) ≤ phiCount G ℓ 0 (ℓ 0) ∧
    ((3 ^ cur'.toNat : ℕ) + 1 : ℝ) / 2 < ((subpalette G χ ℓ' 0).card : ℝ) := by
  intro G ℓ χ cur' ℓ'
  have hdeg : G.degree 0 ≤ 9 := by decide
  have hdegL : G.degree 0 < 3 ^ (2 + 2) := by decide
  have hphi : phiCount G ℓ 0 (ℓ 0) = 9 := by
    have heq : ((G.neighborFinset 0).filter fun u ↦ ℓ u < ℓ 0) = Finset.univ.erase 0 := by
      ext u
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, G, ℓ]
      fin_cases u <;> decide
    rw [phiCount, heq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      Fintype.card_fin]
  have htrig : constThreshold (ℓ 0) ≤ phiCount G ℓ 0 (ℓ 0) := by
    rw [hphi]
    decide
  exact ⟨htrig,
    invPaletteSize_of_raiseLevel G ℓ χ 0 hdeg hdegL (by simp [ℓ]) (by simp [ℓ]) htrig⟩

/-- Lexicographic termination measure for Algorithm 5 (`alg:recolor_const`):
`(n * (L + 1) - ∑_u (ℓ u + 1), ℓ v + 1)`. Every level raise in Algorithm 7 strictly decreases
the first coordinate; every recursive call without a level raise keeps the first coordinate
unchanged and strictly decreases the second coordinate (`ℓ w < ℓ v`). -/
def constMeasure [Fintype V] (L : ℕ) (ℓ : V → ℤ) (v : V) : ℕ × ℕ :=
  (Fintype.card V * (L + 1) - ∑ u : V, (ℓ u + 1).toNat, (ℓ v + 1).toNat)

private theorem sum_level_le_card_mul [Fintype V] {L : ℕ} {ℓ : V → ℤ}
    (hrng : ConstLevelRange L ℓ) :
    ∑ u : V, (ℓ u + 1).toNat ≤ Fintype.card V * (L + 1) := by
  calc
    ∑ u : V, (ℓ u + 1).toNat
        ≤ ∑ _u : V, (L + 1) := Finset.sum_le_sum fun u _ ↦ by
          have h := hrng u
          omega
    _ = Fintype.card V * (L + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem sum_level_update_gt [Fintype V] [DecidableEq V] {L : ℕ} {ℓ : V → ℤ}
    (hrng : ConstLevelRange L ℓ) {v : V} {cur' : ℤ} (hlt : ℓ v < cur') :
    ∑ u : V, (ℓ u + 1).toNat < ∑ u : V, (Function.update ℓ v cur' u + 1).toNat := by
  rw [← Finset.add_sum_erase Finset.univ (fun u ↦ (ℓ u + 1).toNat) (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun u ↦ (Function.update ℓ v cur' u + 1).toNat)
      (Finset.mem_univ v)]
  have hrest :
      ∑ u ∈ Finset.univ.erase v, (Function.update ℓ v cur' u + 1).toNat =
        ∑ u ∈ Finset.univ.erase v, (ℓ u + 1).toNat :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  rw [hrest, Function.update_self]
  have hv := (hrng v).1
  omega

/-- Algorithms 5, 6, and 7 (`alg:recolor_const`, `alg:det_recolor`, `alg:rand_recolor`,
`arXiv:2601.07566`, Section 3.2.1) parameterized by any subpalette selection oracle `pick`:
if `φ(v, ℓ(v)) < 3^{ℓ(v) + 2}`, executes `detRecolor`; otherwise raises `ℓ(v)` via
`raiseLevel`, draws `c ∈ D_{N(v)}`, updates `χ(v) ← c`, and if a (unique) down-neighbor
`w ∈ L(v)` has color `c`, recurses on `w`. Termination is proved lexicographically via
`constMeasure`. -/
noncomputable def recolorConst [Fintype V] [DecidableEq V] {Δ L : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hdegL : ∀ v : V, G.degree v < 3 ^ (L + 2))
    (pick : ∀ (ℓ : V → ℤ) (χ : V → Fin (Δ + 1)) (v : V),
      (subpalette G χ ℓ v).Nonempty → Fin (Δ + 1))
    (ℓ : V → ℤ) (hrng : ConstLevelRange L ℓ)
    (χ : V → Fin (Δ + 1)) (v : V) : (V → ℤ) × (V → Fin (Δ + 1)) := by
  classical
  exact if hdet : phiCount G ℓ v (ℓ v) < constThreshold (ℓ v) then
    detRecolor G hdeg ℓ χ v
  else
    have hge_thr : constThreshold (ℓ v) ≤ phiCount G ℓ v (ℓ v) := not_lt.mp hdet
    have hl0 : 0 ≤ ℓ v := by
      by_contra hneg
      have heq : ℓ v = -1 := by
        have hlo := (hrng v).1
        omega
      have hlt := phiCount_neg_one_lt_threshold G hrng v
      rw [heq] at hge_thr
      omega
    have hphi0 : 3 ^ (ℓ v + 1).toNat ≤ phiCount G ℓ v (ℓ v) :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hge_thr
    let cur' := raiseLevel G L ℓ v (ℓ v)
    have hspec := raiseLevel_spec G ℓ v (hdegL v) hl0 (hrng v).2 hphi0
    let ℓ₁ := Function.update ℓ v cur'
    have hrng₁ : ConstLevelRange L ℓ₁ := fun u ↦ by
      dsimp only [ℓ₁]
      by_cases huv : u = v
      · subst huv
        rw [Function.update_self]
        exact ⟨by omega, hspec.2.1⟩
      · rw [Function.update_of_ne huv]
        exact hrng u
    have hne : (subpalette G χ ℓ₁ v).Nonempty :=
      subpalette_nonempty χ ℓ₁ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le (hdeg v))
    let c := pick ℓ₁ χ v hne
    let χ₁ := Function.update χ v c
    let conflicts := downColorPreimage G χ ℓ₁ v c
    if hconf : conflicts.Nonempty then
      let w := hconf.choose
      recolorConst G hdeg hdegL pick ℓ₁ hrng₁ χ₁ w
    else (ℓ₁, χ₁)
termination_by constMeasure L ℓ v
decreasing_by
  have hw_mem : w ∈ conflicts := hconf.choose_spec
  have hw_lt : ℓ₁ w < ℓ₁ v := (mem_downColorPreimage_iff.mp hw_mem).2.1
  by_cases hinc : ℓ v < cur'
  · refine Prod.Lex.left _ _ ?_
    have hsum_gt := sum_level_update_gt hrng hinc
    have hsum_le := sum_level_le_card_mul hrng₁
    dsimp only [constMeasure, ℓ₁, cur'] at hsum_gt hsum_le ⊢
    omega
  · have heq : cur' = ℓ v := le_antisymm (not_lt.mp hinc) hspec.1
    have hℓ_eq : ∀ u, ℓ₁ u = ℓ u := fun u ↦ by
      dsimp only [ℓ₁]
      by_cases huv : u = v
      · subst huv; simpa [cur'] using heq
      · exact Function.update_of_ne huv _ ℓ
    have hsum_eq : ∑ u : V, (ℓ₁ u + 1).toNat = ∑ u : V, (ℓ u + 1).toNat :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hℓ_eq u]
    have hwl : ℓ₁ w = ℓ w := hℓ_eq w
    have hvl : ℓ₁ v = ℓ v := hℓ_eq v
    have hw_ge := (hrng w).1
    have hsnd : (ℓ₁ w + 1).toNat < (ℓ v + 1).toNat := by omega
    change Prod.Lex (· < ·) (· < ·)
      (Fintype.card V * (L + 1) - ∑ u : V, (ℓ₁ u + 1).toNat, (ℓ₁ w + 1).toNat)
      (Fintype.card V * (L + 1) - ∑ u : V, (ℓ u + 1).toNat, (ℓ v + 1).toNat)
    rw [hsum_eq]
    exact Prod.Lex.right _ hsnd

/-- Correctness of Algorithms 5–7 (`alg:recolor_const`, `alg:det_recolor`, `alg:rand_recolor`,
`arXiv:2601.07566`, Section 3.2.1): whenever all pre-existing monochromatic edges are incident
to `v`, `recolorConst` terminates, preserves `ConstLevelRange L`, and restores a proper
`(Δ + 1)`-coloring. -/
theorem recolorConst_valid [Fintype V] [DecidableEq V] {Δ L : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hdegL : ∀ v : V, G.degree v < 3 ^ (L + 2))
    (pick : ∀ (ℓ : V → ℤ) (χ : V → Fin (Δ + 1)) (v : V),
      (subpalette G χ ℓ v).Nonempty → Fin (Δ + 1))
    (hpick : ∀ ℓ χ v hne, pick ℓ χ v hne ∈ subpalette G χ ℓ v)
    (ℓ : V → ℤ) (hrng : ConstLevelRange L ℓ)
    (χ : V → Fin (Δ + 1)) (v : V)
    (hother : ∀ ⦃x y : V⦄, G.Adj x y → x ≠ v → y ≠ v → χ x ≠ χ y) :
    let res := recolorConst G hdeg hdegL pick ℓ hrng χ v
    ConstLevelRange L res.1 ∧ IsProperColoring G res.2 := by
  classical
  rw [recolorConst]
  dsimp only
  split_ifs with hdet hconf
  · have hd := detRecolor_valid G hdeg hrng χ v hother
    exact ⟨hd.1, hd.2.2.2⟩
  · have hge_thr : constThreshold (ℓ v) ≤ phiCount G ℓ v (ℓ v) := not_lt.mp hdet
    have hl0 : 0 ≤ ℓ v := by
      by_contra hneg
      have heq : ℓ v = -1 := by
        have hlo := (hrng v).1
        omega
      have hlt := phiCount_neg_one_lt_threshold G hrng v
      rw [heq] at hge_thr
      omega
    have hphi0 : 3 ^ (ℓ v + 1).toNat ≤ phiCount G ℓ v (ℓ v) :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hge_thr
    let cur' := raiseLevel G L ℓ v (ℓ v)
    have hspec := raiseLevel_spec G ℓ v (hdegL v) hl0 (hrng v).2 hphi0
    let ℓ₁ := Function.update ℓ v cur'
    have hrng₁ : ConstLevelRange L ℓ₁ := fun u ↦ by
      dsimp only [ℓ₁]
      by_cases huv : u = v
      · subst huv
        rw [Function.update_self]
        exact ⟨by omega, hspec.2.1⟩
      · rw [Function.update_of_ne huv]
        exact hrng u
    have hne : (subpalette G χ ℓ₁ v).Nonempty :=
      subpalette_nonempty χ ℓ₁ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le (hdeg v))
    let c := pick ℓ₁ χ v hne
    let χ₁ := Function.update χ v c
    let conflicts := downColorPreimage G χ ℓ₁ v c
    have hc_sub : c ∈ subpalette G χ ℓ₁ v := hpick ℓ₁ χ v hne
    have hfan := fanout_le_one_of_mem_subpalette hc_sub
    let w := hconf.choose
    have hw_mem : w ∈ conflicts := hconf.choose_spec
    have hw_lt : ℓ₁ w < ℓ₁ v := (mem_downColorPreimage_iff.mp hw_mem).2.1
    refine recolorConst_valid G hdeg hdegL pick hpick ℓ₁ hrng₁ χ₁ w ?_
    intro x y hxy hxw hyw
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      simp only [χ₁, Function.update_self, Function.update_of_ne hyv]
      intro heq
      rcases lt_or_ge (ℓ₁ y) (ℓ₁ x) with hylt | hyge
      · have hy_mem : y ∈ conflicts := mem_downColorPreimage_iff.mpr ⟨hxy, hylt, heq.symm⟩
        exact hyw (Finset.card_le_one.mp hfan.2 y hy_mem w hw_mem)
      · exact hfan.1 y (mem_upNeighbors_iff.mpr ⟨hxy, hyge⟩) heq.symm
    · by_cases hyv : y = v
      · subst hyv
        simp only [χ₁, Function.update_self, Function.update_of_ne hxv]
        intro heq
        rcases lt_or_ge (ℓ₁ x) (ℓ₁ y) with hxlt | hxge
        · have hx_mem : x ∈ conflicts :=
            mem_downColorPreimage_iff.mpr ⟨hxy.symm, hxlt, heq⟩
          exact hxw (Finset.card_le_one.mp hfan.2 x hx_mem w hw_mem)
        · exact hfan.1 x (mem_upNeighbors_iff.mpr ⟨hxy.symm, hxge⟩) heq
      · simp only [χ₁, Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hother hxy hxv hyv
  · have hge_thr : constThreshold (ℓ v) ≤ phiCount G ℓ v (ℓ v) := not_lt.mp hdet
    have hl0 : 0 ≤ ℓ v := by
      by_contra hneg
      have heq : ℓ v = -1 := by
        have hlo := (hrng v).1
        omega
      have hlt := phiCount_neg_one_lt_threshold G hrng v
      rw [heq] at hge_thr
      omega
    have hphi0 : 3 ^ (ℓ v + 1).toNat ≤ phiCount G ℓ v (ℓ v) :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hge_thr
    let cur' := raiseLevel G L ℓ v (ℓ v)
    have hspec := raiseLevel_spec G ℓ v (hdegL v) hl0 (hrng v).2 hphi0
    let ℓ₁ := Function.update ℓ v cur'
    have hrng₁ : ConstLevelRange L ℓ₁ := fun u ↦ by
      dsimp only [ℓ₁]
      by_cases huv : u = v
      · subst huv
        rw [Function.update_self]
        exact ⟨by omega, hspec.2.1⟩
      · rw [Function.update_of_ne huv]
        exact hrng u
    have hne : (subpalette G χ ℓ₁ v).Nonempty :=
      subpalette_nonempty χ ℓ₁ (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le (hdeg v))
    let c := pick ℓ₁ χ v hne
    have hc_sub : c ∈ subpalette G χ ℓ₁ v := hpick ℓ₁ χ v hne
    have hfan := fanout_le_one_of_mem_subpalette hc_sub
    refine ⟨hrng₁, IsProperColoring.of_forall fun x y hxy ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      simp only [Function.update_self, Function.update_of_ne hyv]
      intro heq
      rcases lt_or_ge (ℓ₁ y) (ℓ₁ x) with hylt | hyge
      · exact hconf ⟨y, mem_downColorPreimage_iff.mpr ⟨hxy, hylt, heq.symm⟩⟩
      · exact hfan.1 y (mem_upNeighbors_iff.mpr ⟨hxy, hyge⟩) heq.symm
    · by_cases hyv : y = v
      · subst hyv
        simp only [Function.update_self, Function.update_of_ne hxv]
        intro heq
        rcases lt_or_ge (ℓ₁ x) (ℓ₁ y) with hxlt | hxge
        · exact hconf ⟨x, mem_downColorPreimage_iff.mpr ⟨hxy.symm, hxlt, heq⟩⟩
        · exact hfan.1 x (mem_upNeighbors_iff.mpr ⟨hxy.symm, hxge⟩) heq
      · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hother hxy hxv hyv
termination_by constMeasure L ℓ v
decreasing_by
  by_cases hinc : ℓ v < cur'
  · refine Prod.Lex.left _ _ ?_
    have hsum_gt := sum_level_update_gt hrng hinc
    have hsum_le := sum_level_le_card_mul hrng₁
    dsimp only [constMeasure, ℓ₁, cur'] at hsum_gt hsum_le ⊢
    omega
  · have heq : cur' = ℓ v := le_antisymm (not_lt.mp hinc) hspec.1
    have hℓ_eq : ∀ u, ℓ₁ u = ℓ u := fun u ↦ by
      dsimp only [ℓ₁]
      by_cases huv : u = v
      · subst huv; simpa [cur'] using heq
      · exact Function.update_of_ne huv _ ℓ
    have hsum_eq : ∑ u : V, (ℓ₁ u + 1).toNat = ∑ u : V, (ℓ u + 1).toNat :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hℓ_eq u]
    have hwl : ℓ₁ w = ℓ w := hℓ_eq w
    have hvl : ℓ₁ v = ℓ v := hℓ_eq v
    have hw_ge := (hrng w).1
    have hsnd : (ℓ₁ w + 1).toNat < (ℓ v + 1).toNat := by omega
    change Prod.Lex (· < ·) (· < ·)
      (Fintype.card V * (L + 1) - ∑ u : V, (ℓ₁ u + 1).toNat, (ℓ₁ w + 1).toNat)
      (Fintype.card V * (L + 1) - ∑ u : V, (ℓ u + 1).toNat, (ℓ v + 1).toNat)
    rw [hsum_eq]
    exact Prod.Lex.right _ hsnd

/-- Algorithm 4 (`alg:insert_const`, `Edge insertion_constant`, `arXiv:2601.07566`,
Section 3.2.1): on inserting `{u, v}`, if `u ≠ v ∧ χ u = χ v`, invokes `recolorConst` on the
more-recently recolored endpoint (`argmax_{w ∈ {u, v}} τ_w`). -/
noncomputable def edgeInsertConst [Fintype V] [DecidableEq V] {Δ L : ℕ}
    (G : SimpleGraph V) (u v : V) [DecidableRel (insertEdge G u v).Adj]
    (hdeg : ∀ w : V, (insertEdge G u v).degree w ≤ Δ)
    (hdegL : ∀ w : V, (insertEdge G u v).degree w < 3 ^ (L + 2))
    (ℓ : V → ℤ) (hrng : ConstLevelRange L ℓ)
    (τ : V → ℕ)
    (pick : ∀ (ℓ' : V → ℤ) (χ : V → Fin (Δ + 1)) (x : V),
      (subpalette (insertEdge G u v) χ ℓ' x).Nonempty → Fin (Δ + 1))
    (χ : V → Fin (Δ + 1)) : (V → ℤ) × (V → Fin (Δ + 1)) :=
  let G' := insertEdge G u v
  let x := if τ v ≤ τ u then u else v
  if u ≠ v ∧ χ u = χ v then recolorConst G' hdeg hdegL pick ℓ hrng χ x else (ℓ, χ)

/-- Correctness of Algorithm 4 (`alg:insert_const`, `arXiv:2601.07566`, Section 3.2.1):
preserves `ConstLevelRange L` and produces a proper `(Δ + 1)`-coloring of `insertEdge G u v`. -/
theorem edgeInsertConst_valid [Fintype V] [DecidableEq V] {Δ L : ℕ}
    (G : SimpleGraph V) (u v : V) [DecidableRel (insertEdge G u v).Adj]
    (hdeg : ∀ w : V, (insertEdge G u v).degree w ≤ Δ)
    (hdegL : ∀ w : V, (insertEdge G u v).degree w < 3 ^ (L + 2))
    (ℓ : V → ℤ) (hrng : ConstLevelRange L ℓ)
    (τ : V → ℕ)
    (pick : ∀ (ℓ' : V → ℤ) (χ : V → Fin (Δ + 1)) (x : V),
      (subpalette (insertEdge G u v) χ ℓ' x).Nonempty → Fin (Δ + 1))
    (hpick : ∀ ℓ' χ x hne,
      pick ℓ' χ x hne ∈ subpalette (insertEdge G u v) χ ℓ' x)
    (χ : V → Fin (Δ + 1)) (hχ : IsProperColoring G χ) :
    let res := edgeInsertConst G u v hdeg hdegL ℓ hrng τ pick χ
    ConstLevelRange L res.1 ∧ IsProperColoring (insertEdge G u v) res.2 := by
  let G' := insertEdge G u v
  dsimp only [edgeInsertConst]
  split_ifs with hconf hτ
  · refine recolorConst_valid G' hdeg hdegL pick hpick ℓ hrng χ u ?_
    intro a b hab ha hb
    rcases insertEdge_adj.mp hab with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hχ.ne_of_adj hG
    · exact absurd rfl ha
    · exact absurd rfl hb
  · refine recolorConst_valid G' hdeg hdegL pick hpick ℓ hrng χ v ?_
    intro a b hab ha hb
    rcases insertEdge_adj.mp hab with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hχ.ne_of_adj hG
    · exact absurd rfl hb
    · exact absurd rfl ha
  · refine ⟨hrng, IsProperColoring.of_forall fun a b hab ↦ ?_⟩
    rcases insertEdge_adj.mp hab with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
    · exact hχ.ne_of_adj hG
    · intro heq; exact hconf ⟨hne, heq⟩
    · intro heq; exact hconf ⟨hne.symm, heq.symm⟩

end Algorithms4To7

section EpochAnalysis

variable {ι C : Type*}

/-- Termination classification of an epoch in `A_constant` (`arXiv:2601.07566`, Figure 2 and
Section 3.2.2). -/
inductive EpochType where
  /-- Terminated by an original root call to `recolor_constant`. -/
  | original
  /-- Terminated by an induced descendant call to `recolor_constant`. -/
  | induced
  /-- Final epoch (vertex has finished changing color). -/
  | final
deriving DecidableEq

/-- Level classification based on epoch-type proportions (`arXiv:2601.07566`, Figure 2 and
Section 3.2.2). -/
inductive LevelKind where
  /-- At least `1 / 2` of epochs at the level are induced. -/
  | inducedHeavy
  /-- Fewer than `1 / 2` induced and at least `1 / 8` final. -/
  | finalHeavy
  /-- Fewer than `1 / 2` induced and fewer than `1 / 8` final. -/
  | originalHeavy
deriving DecidableEq

/-- Classifies a finite set `E` of epochs at a level into `inducedHeavy`, `finalHeavy`, or
`originalHeavy` (`arXiv:2601.07566`, Figure 2 and Section 3.2.2). -/
def classifyLevel (E : Finset ι) (kind : ι → EpochType) : LevelKind :=
  if E.card ≤ 2 * (E.filter fun e ↦ kind e = .induced).card then
    .inducedHeavy
  else if E.card ≤ 8 * (E.filter fun e ↦ kind e = .final).card then
    .finalHeavy
  else
    .originalHeavy

/-- In every original-heavy level, strictly more than `3 / 8` of the epochs are original
(`arXiv:2601.07566`, Figure 2 and Section 3.2.2). -/
theorem originalHeavy_original_fraction_gt {E : Finset ι} {kind : ι → EpochType}
    (horig : classifyLevel E kind = .originalHeavy) :
    3 * E.card < 8 * (E.filter fun e ↦ kind e = .original).card := by
  classical
  have hnot_ind : 2 * (E.filter fun e ↦ kind e = .induced).card < E.card := by
    by_contra hle
    push Not at hle
    have : classifyLevel E kind = .inducedHeavy := by
      unfold classifyLevel
      simp [hle]
    rw [horig] at this
    cases this
  have hnot_fin : 8 * (E.filter fun e ↦ kind e = .final).card < E.card := by
    by_contra hle
    push Not at hle
    have hnot_ind' : ¬ E.card ≤ 2 * (E.filter fun e ↦ kind e = .induced).card :=
      not_le.mpr hnot_ind
    have : classifyLevel E kind = .finalHeavy := by
      unfold classifyLevel
      simp [hnot_ind', hle]
    rw [horig] at this
    cases this
  have hpart :
      (E.filter fun e ↦ kind e = .original).card +
      (E.filter fun e ↦ kind e = .induced).card +
      (E.filter fun e ↦ kind e = .final).card = E.card := by
    have hd1 : Disjoint (E.filter fun e ↦ kind e = .original)
        (E.filter fun e ↦ kind e = .induced) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; cases e2
    have hd2 : Disjoint
        ((E.filter fun e ↦ kind e = .original) ∪ (E.filter fun e ↦ kind e = .induced))
        (E.filter fun e ↦ kind e = .final) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have e2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ho | hi
      · have e1 := (Finset.mem_filter.mp ho).2; rw [e1] at e2; cases e2
      · have e1 := (Finset.mem_filter.mp hi).2; rw [e1] at e2; cases e2
    have hunion :
        ((E.filter fun e ↦ kind e = .original) ∪ (E.filter fun e ↦ kind e = .induced)) ∪
          (E.filter fun e ↦ kind e = .final) = E := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        cases hke : kind e
        · exact Or.inl (Or.inl ⟨h, rfl⟩)
        · exact Or.inl (Or.inr ⟨h, rfl⟩)
        · exact Or.inr ⟨h, rfl⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]
  omega

/-- Prefix of an epoch's neighbor-color exposure list up to and including the first occurrence
of color `c` (or the whole list if `c` does not occur) (`arXiv:2601.07566`, Figure 4 and
Section 3.2.2). -/
def epochPrefix [DecidableEq C] : List C → C → List C
  | [], _ => []
  | a :: xs, c => if a = c then [a] else a :: epochPrefix xs c

/-- Duration `dur(E)` of an epoch with neighbor-color exposure stream `exposures` and chosen
color `c`: number of exposures until `c` is matched (`arXiv:2601.07566`, Section 3.2.2). -/
def epochDuration [DecidableEq C] (exposures : List C) (c : C) : ℕ :=
  (epochPrefix exposures c).length

/-- Pseudo-duration `psdur(E)` of an epoch: number of distinct neighbor colors seen until `c`
is matched (`arXiv:2601.07566`, Section 3.2.2). -/
def epochPseudoDuration [DecidableEq C] (exposures : List C) (c : C) : ℕ :=
  (epochPrefix exposures c).toFinset.card

/-- Fundamental inequality `psdur(E) ≤ dur(E)` (`arXiv:2601.07566`, Section 3.2.2). -/
theorem epochPseudoDuration_le_duration [DecidableEq C] (exposures : List C) (c : C) :
    epochPseudoDuration exposures c ≤ epochDuration exposures c :=
  List.toFinset_card_le (epochPrefix exposures c)

/-- Collects up to the first `q` distinct colors appearing in a list `xs`. -/
def firstDistinctColors [DecidableEq C] : ℕ → List C → Finset C → Finset C
  | _, [], acc => acc
  | q, a :: xs, acc =>
    if acc.card < q then firstDistinctColors q xs (insert a acc) else acc

private theorem card_firstDistinctColors_le [DecidableEq C] (q : ℕ) (xs : List C)
    (acc : Finset C) (hacc : acc.card ≤ q) :
    (firstDistinctColors q xs acc).card ≤ q := by
  induction xs generalizing acc with
  | nil => simpa [firstDistinctColors] using hacc
  | cons a tl ih =>
    unfold firstDistinctColors
    split_ifs with hlt
    · refine ih (insert a acc) ?_
      have hle := Finset.card_insert_le a acc
      omega
    · exact hacc

private theorem firstDistinctColors_eq_of_card_ge [DecidableEq C] {q : ℕ} (xs : List C)
    {acc : Finset C} (hge : q ≤ acc.card) :
    firstDistinctColors q xs acc = acc := by
  cases xs with
  | nil => rfl
  | cons a tl =>
    unfold firstDistinctColors
    have hnot : ¬ acc.card < q := not_lt.mpr hge
    simp [hnot]

private theorem card_epochPrefix_union_gt_of_notMem [DecidableEq C] (q : ℕ) (xs : List C)
    (acc : Finset C) (c : C)
    (hacc_le : acc.card ≤ q)
    (hacc_all : q < (acc ∪ xs.toFinset).card)
    (hnot : c ∉ firstDistinctColors q xs acc) :
    q < (acc ∪ (epochPrefix xs c).toFinset).card := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.toFinset_nil, Finset.union_empty] at hacc_all
    omega
  | cons a tl ih =>
    by_cases hlt : acc.card < q
    · have hfd : firstDistinctColors q (a :: tl) acc =
          firstDistinctColors q tl (insert a acc) := by
        simp [firstDistinctColors, hlt]
      rw [hfd] at hnot
      have ha_ne_c : a ≠ c := by
        intro heq
        subst heq
        have hsub : ∀ (ys : List C) (s : Finset C), s ⊆ firstDistinctColors q ys s := by
          intro ys
          induction ys with
          | nil => intro s; exact Finset.Subset.rfl
          | cons y ys' ih' =>
            intro s
            unfold firstDistinctColors
            split_ifs
            · exact Finset.Subset.trans (Finset.subset_insert y s) (ih' (insert y s))
            · exact Finset.Subset.rfl
        exact hnot (hsub tl (insert a acc) (Finset.mem_insert_self a acc))
      have hpref : epochPrefix (a :: tl) c = a :: epochPrefix tl c := by
        simp [epochPrefix, ha_ne_c]
      rw [hpref]
      have hunion_eq : acc ∪ (a :: epochPrefix tl c).toFinset =
          insert a acc ∪ (epochPrefix tl c).toFinset := by
        ext x
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        tauto
      rw [hunion_eq]
      have hcard_ins : (insert a acc).card ≤ q := by
        have hle := Finset.card_insert_le a acc
        omega
      have hall_ins : q < (insert a acc ∪ tl.toFinset).card := by
        have heq : insert a acc ∪ tl.toFinset = acc ∪ (a :: tl).toFinset := by
          ext x
          simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
          tauto
        rw [heq]
        exact hacc_all
      exact ih (insert a acc) hcard_ins hall_ins hnot
    · have heq_q : acc.card = q := by omega
      by_cases hac : a = c
      · subst hac
        have hpref : epochPrefix (a :: tl) a = [a] := by simp [epochPrefix]
        rw [hpref]
        have hfd : firstDistinctColors q (a :: tl) acc = acc :=
          firstDistinctColors_eq_of_card_ge _ (by omega)
        rw [hfd] at hnot
        have hcard : (acc ∪ ([a] : List C).toFinset).card = acc.card + 1 := by
          have : acc ∪ ([a] : List C).toFinset = insert a acc := by
            ext x; simp [Finset.mem_insert]
          rw [this, Finset.card_insert_of_notMem hnot]
        omega
      · have hpref : epochPrefix (a :: tl) c = a :: epochPrefix tl c := by
          simp [epochPrefix, hac]
        rw [hpref]
        by_cases ha_mem : a ∈ acc
        · have hunion_eq : acc ∪ (a :: epochPrefix tl c).toFinset =
              acc ∪ (epochPrefix tl c).toFinset := by
            ext x
            simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
            constructor
            · rintro (h | (rfl | h))
              · exact Or.inl h
              · exact Or.inl ha_mem
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          rw [hunion_eq]
          have hall_tl : q < (acc ∪ tl.toFinset).card := by
            have heq : acc ∪ tl.toFinset = acc ∪ (a :: tl).toFinset := by
              ext x
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
              · rintro (h | (rfl | h))
                · exact Or.inl h
                · exact Or.inl ha_mem
                · exact Or.inr h
            rw [heq]
            exact hacc_all
          have hnot_tl : c ∉ firstDistinctColors q tl acc := by
            rw [firstDistinctColors_eq_of_card_ge tl (by omega)]
            rwa [firstDistinctColors_eq_of_card_ge (a :: tl) (by omega)] at hnot
          exact ih acc hacc_le hall_tl hnot_tl
        · have hsub : insert a acc ⊆ acc ∪ (a :: epochPrefix tl c).toFinset := by
            intro x hx
            simp only [Finset.mem_insert] at hx
            simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
            rcases hx with rfl | h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h
          have hcard_ins : (insert a acc).card = acc.card + 1 :=
            Finset.card_insert_of_notMem ha_mem
          have hle := Finset.card_le_card hsub
          omega

/-- Oblivious-adversary short-epoch probability bound (core of BGKLS22 Lemma 3.11,
`arXiv:2601.07566`, Section 3.2.2): when `exposures` is fixed obliviously with strictly more
than `q` distinct colors and `v`'s color is sampled uniformly from palette `P`, the probability
that `psdur(exposures, c) ≤ q` is at most `q / |P|`. -/
theorem oblivious_short_pseudoDuration_prob_le [DecidableEq C]
    (P : Finset C) (hP : P.Nonempty) (exposures : List C) (q : ℕ)
    (hdist : q < exposures.toFinset.card) :
    let μ := Cslib.Probability.PMF.uniformOfFinset P hP
    (μ.toOuterMeasure {c | epochPseudoDuration exposures c ≤ q}).toReal ≤
      (q : ℝ) / (P.card : ℝ) := by
  classical
  intro μ
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hsub :
      P.filter (· ∈ {c | epochPseudoDuration exposures c ≤ q}) ⊆
        firstDistinctColors q exposures ∅ := by
    intro c hc
    have hle : epochPseudoDuration exposures c ≤ q := (Finset.mem_filter.mp hc).2
    by_contra hnot
    have hgt := card_epochPrefix_union_gt_of_notMem q exposures ∅ c (Nat.zero_le q)
      (by simpa using hdist) hnot
    simp only [Finset.empty_union] at hgt
    exact not_lt_of_ge hle hgt
  have hcard_le :
      (P.filter (· ∈ {c | epochPseudoDuration exposures c ≤ q})).card ≤ q :=
    (Finset.card_le_card hsub).trans (card_firstDistinctColors_le q exposures ∅ (Nat.zero_le q))
  have hnum :
      ((P.filter (· ∈ {c | epochPseudoDuration exposures c ≤ q})).card : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hcard_le
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

/-- Adaptive adversary contrast (`arXiv:2601.07566`, Figure 4 and Section 3.2.2): knowing `v`'s
chosen color `c`, an adaptive adversary presenting `[c]` forces `psdur = 1` with certainty. -/
theorem adaptive_adversary_pseudoDuration_eq_one [DecidableEq C] (c : C) :
    epochPseudoDuration [c] c = 1 := by
  simp [epochPseudoDuration, epochPrefix]

/-- Amortized per-update work ratio `(t + n * (log n + Δ)) / t` for `A_constant`
(`arXiv:2601.07566`, Section 3.2). -/
noncomputable def constAmortizedWork (n Δ t : ℕ) : ℝ :=
  ((t : ℝ) + (n : ℝ) * (Real.log n + (Δ : ℝ))) / (t : ℝ)

/-- Constant-time amortization bound (`arXiv:2601.07566`, Section 3.2):
for an `n`-vertex graph of maximum degree `Δ` and `t` updates with `t ≥ c * n * (log n + Δ)`
(`c > 0`), the amortized per-update work `(t + n * (log n + Δ)) / t` is at most `1 + c⁻¹ = O(1)`. -/
theorem constTime_amortized_bound (n Δ t : ℕ) {c : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hbound : c * ((n : ℝ) * (Real.log n + (Δ : ℝ))) ≤ (t : ℝ)) :
    constAmortizedWork n Δ t ≤ 1 + c⁻¹ := by
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  unfold constAmortizedWork
  rw [add_div, div_self htR.ne']
  have hdiv : (n : ℝ) * (Real.log n + (Δ : ℝ)) / (t : ℝ) ≤ c⁻¹ := by
    rw [div_le_iff₀ htR]
    have hmul : c * ((n : ℝ) * (Real.log n + (Δ : ℝ))) * c⁻¹ ≤ (t : ℝ) * c⁻¹ :=
      mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hc.le)
    have hsimp : c * ((n : ℝ) * (Real.log n + (Δ : ℝ))) * c⁻¹ =
        (n : ℝ) * (Real.log n + (Δ : ℝ)) := by
      field_simp
    linarith
  linarith

end EpochAnalysis

section Witness

/-- Non-vacuity witness instantiating `recolorConst_valid` on `K₄` (`Δ = 3`, `L = 1`) where
vertex `0` initially conflicts with vertex `1`. -/
theorem witness_constantDynamicColoring :
    let G : SimpleGraph (Fin 4) := ⊤
    let ℓ : Fin 4 → ℤ := fun _ ↦ 0
    let χ : Fin 4 → Fin 4 := fun u ↦ if u = 0 then 1 else u
    have hdeg : ∀ v : Fin 4, G.degree v ≤ 3 := fun v ↦ by fin_cases v <;> decide
    have hdegL : ∀ v : Fin 4, G.degree v < 3 ^ (1 + 2) := fun v ↦ by fin_cases v <;> decide
    let res := recolorConst G hdeg hdegL (fun _ _ _ hne ↦ hne.choose) ℓ
      (constLevelRange_zero 1) χ 0
    ConstLevelRange 1 res.1 ∧ IsProperColoring G res.2 := by
  refine recolorConst_valid (⊤ : SimpleGraph (Fin 4)) (Δ := 3) (L := 1)
    (fun v ↦ by fin_cases v <;> decide) (fun v ↦ by fin_cases v <;> decide)
    (fun _ _ _ hne ↦ hne.choose) (fun _ _ _ hne ↦ hne.choose_spec)
    (fun _ ↦ 0) (constLevelRange_zero 1) (fun u ↦ if u = 0 then 1 else u) 0 ?_
  intro x y hxy hx hy
  simp only [hx, hy, ↓reduceIte]
  exact hxy

end Witness

end Papers.arxiv_2601_07566

end
