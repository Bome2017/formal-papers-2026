module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Togni, "On Multi-label radio
   Labelings of Graphs", arXiv:2610.25863v2, https://arxiv.org/abs/2610.25863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.RadioLabeling
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic
import Papers.arxiv_2610_25863.Cycles
import Papers.arxiv_2610_25863.KOne
import Papers.arxiv_2610_25863.Paths

/-!
# Concluding Remarks, Modular Path Constructions, and Conjecture Special Cases (Section 5)

Formalization of Section 5 of Olivier Togni, *On Multi-label radio Labelings of Graphs*
(`arXiv:2610.25863v2`), connecting the general modular path-labeling scheme and the proved results
of Sections 3 and 4 to the canonical open conjectures `SimpleGraph.MultiLabelPathRadioConjecture`,
`SimpleGraph.PathRadioConjecture`, and `SimpleGraph.MultiLabelCycleRadioConjecture` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2610_25863.ceil_add_one_sq_div_two`: exact identity
  `⌈(k + 1)^2 / 2⌉ = ((k + 1)^2 + 1) / 2` bridging the real-ceiling expressions of Section 5 with
  the natural-number formulations in `SimpleGraph.MultiLabelPathRadioConjecture` and
  `SimpleGraph.MultiLabelCycleRadioConjecture`.
* `Papers.arxiv_2610_25863.pathModularLabeling` and
  `Papers.arxiv_2610_25863.isMultiRadioLabeling_pathModularLabeling`: the general modular
  residue partition `v_i ↦ L_{d i mod s}` on `pathGraph n` and its sufficient residue-separation
  criterion.
* `Papers.arxiv_2610_25863.isMultiRadioLabeling_pathModular_four_five`,
  `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_four_le`,
  `Papers.arxiv_2610_25863.isMultiRadioLabeling_pathModular_five_five`,
  `Papers.arxiv_2610_25863.isMultiRadioLabeling_pathModular_five_seven`, and
  `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_five_le`: verification of the `k = 4`
  (`d = 5`, `s = 13`) and `k = 5` (`d = 5` and `d = 7`, `s = 18`) modular path labelings remarked
  in Section 5.
* `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_one_eq`,
  `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_eventually_eq_of_le_two`, and
  `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_le_of_le_five`: unconditional verification
  of the asymptotic path formula for `k ∈ {1, 2}` and its upper bound for `1 ≤ k ≤ 5`.
* `Papers.arxiv_2610_25863.cycleGraph_multiRadioNumber_one_eventually_le` and
  `Papers.arxiv_2610_25863.cycleGraph_multiRadioNumber_two_eventually_le`: unconditional
  verification of the asymptotic cycle upper bound for `k = 1` (all `m ≥ 1`, `n ≥ 2 * m + 1`) and
  for `k = 2` (`2 ≤ m ≤ 4`, `n ≥ 28`).
* `Papers.arxiv_2610_25863.multiLabelPathRadioConjecture_iff_ceil`,
  `Papers.arxiv_2610_25863.multiLabelCycleRadioConjecture_iff_ceil`, and
  `Papers.arxiv_2610_25863.pathRadioConjecture_of_multiLabel`: equivalence with the real-ceiling
  conjecture statements and `m = 1` specialization to Kchikech–Khennoufa–Togni (2007).

## Source correspondence

* `mlcol2.tex` (`arXiv:2610.25863v2`), Section 5, lines 566–588:
  - General modular path construction `L_{d i mod s}` with `s = ⌈(k + 1)^2 / 2⌉` and remarks for
    `k = 4` (`d = 5`) and `k = 5` (`d = 5` or `7`) at lines 569–570.
  - Conjecture 1 (`\lambda_k^m(P_n) = \lceil (k+1)^2 / 2 \rceil m - 1` for `n \ge n_0`) at lines
    575–578, proved cases `k \in \{1, 2\}` and upper bound `k = 3` at line 580, and `m = 1`
    specialization to `\cite{KKT07}` at line 581.
  - Conjecture 2 (`\lambda_k^m(C_n) \le \lceil (k+1)^2 / 2 \rceil m` for `n \ge n_0`) at lines
    584–587.
-/

public section

namespace Papers.arxiv_2610_25863

open SimpleGraph

/-! ### 1. Ceiling Identity and Canonical Conjecture Equivalences -/

/-- Exact arithmetic identity `⌈(k + 1)^2 / 2⌉ = ((k + 1)^2 + 1) / 2` for all `k : ℕ`. -/
theorem ceil_add_one_sq_div_two (k : ℕ) :
    Nat.ceil (((k + 1 : ℝ) ^ 2) / 2) = ((k + 1) ^ 2 + 1) / 2 := by
  set N : ℕ := (k + 1) ^ 2
  have hN_pos : 1 ≤ N := by dsimp [N]; exact Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
  have hcast : ((k + 1 : ℝ) ^ 2) / 2 = (N : ℝ) / 2 := by
    dsimp [N]; push_cast; rfl
  rw [hcast]
  apply le_antisymm
  · refine Nat.ceil_le.mpr ?_
    have hle : N ≤ 2 * ((N + 1) / 2) := by omega
    have hleR : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  · have hlt : 2 * ((N + 1) / 2 - 1) < N := by omega
    have hltR : 2 * (((N + 1) / 2 - 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt
    have hceil_gt : (N + 1) / 2 - 1 < Nat.ceil ((N : ℝ) / 2) :=
      Nat.lt_ceil.mpr (by linarith)
    omega

/-- Equivalence between `SimpleGraph.MultiLabelPathRadioConjecture` and the real-ceiling
formulation `λ_k^m(P_n) = ⌈(k + 1)^2 / 2⌉ * m - 1` for sufficiently large `n`. -/
theorem multiLabelPathRadioConjecture_iff_ceil :
    MultiLabelPathRadioConjecture ↔
      ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (pathGraph n).multiRadioNumber m k =
          Nat.ceil (((k + 1 : ℝ) ^ 2) / 2) * m - 1 := by
  rw [multiLabelPathRadioConjecture_iff]
  simp_rw [ceil_add_one_sq_div_two]

/-- Equivalence between `SimpleGraph.MultiLabelCycleRadioConjecture` and the real-ceiling
formulation `λ_k^m(C_n) ≤ ⌈(k + 1)^2 / 2⌉ * m` for sufficiently large `n`. -/
theorem multiLabelCycleRadioConjecture_iff_ceil :
    MultiLabelCycleRadioConjecture ↔
      ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (cycleGraph n).multiRadioNumber m k ≤
          Nat.ceil (((k + 1 : ℝ) ^ 2) / 2) * m := by
  rw [multiLabelCycleRadioConjecture_iff]
  simp_rw [ceil_add_one_sq_div_two]

/-- Specializing the multi-label path conjecture at `m = 1` recovers the Kchikech–Khennoufa–Togni
single-label path radio conjecture in real-ceiling form. -/
theorem pathRadioConjecture_of_multiLabel (h : MultiLabelPathRadioConjecture) :
    PathRadioConjecture ∧
      ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (pathGraph n).radioNumber k = Nat.ceil (((k + 1 : ℝ) ^ 2) / 2) - 1 := by
  have hp := multiLabelPathRadioConjecture_implies_pathRadioConjecture h
  refine ⟨hp, fun k hk ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := pathRadioConjecture_iff.mp hp k hk
  exact ⟨n₀, fun n hn ↦ by rw [hn₀ n hn, ceil_add_one_sq_div_two]⟩

/-! ### 2. General Modular Path Labeling Scheme and `k = 4, 5` Constructions -/

/-- General modular path labeling assigning `{s * i + (d * v) mod s | 0 ≤ i < m}` to vertex `v`
of `pathGraph n`. -/
def pathModularLabeling (s d m : ℕ) {n : ℕ} (v : Fin n) : Finset ℕ :=
  (Finset.range m).image (fun i ↦ s * i + (d * v.val) % s)

/-- Definitional expansion of `pathModularLabeling`. -/
theorem pathModularLabeling_def (s d m : ℕ) {n : ℕ} (v : Fin n) :
    pathModularLabeling s d m v =
      (Finset.range m).image (fun i ↦ s * i + (d * v.val) % s) := by rfl

/-- Pointwise evaluation of `pathModularLabeling`. -/
@[simp]
theorem pathModularLabeling_apply (s d m : ℕ) {n : ℕ} (v : Fin n) :
    pathModularLabeling s d m v =
      (Finset.range m).image (fun i ↦ s * i + (d * v.val) % s) := by rfl

private lemma natAbs_residue_step_ge {s rx u i j sep : ℕ}
    (hrx : rx < s) (hu_lo : sep ≤ u) (hu_hi : sep ≤ s - u) (hsep_pos : 1 ≤ sep) :
    sep ≤ Int.natAbs (((s * j + (rx + u) % s : ℕ) : ℤ) - (s * i + rx : ℕ)) := by
  have hu_lt : u < s := by omega
  by_cases hsum : rx + u < s
  · have hmod : (rx + u) % s = rx + u := Nat.mod_eq_of_lt hsum
    rw [hmod]
    rcases le_or_gt i j with hij | hij
    · have hge : s * i + rx + u ≤ s * j + (rx + u) := by
        have := Nat.mul_le_mul_left s hij; omega
      omega
    · have hji : j + 1 ≤ i := hij
      have hge : s * j + (rx + u) + (s - u) ≤ s * i + rx := by
        have hmul : s * (j + 1) ≤ s * i := Nat.mul_le_mul_left s hji
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      omega
  · have hmod : (rx + u) % s = rx + u - s := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    rcases le_or_gt (i + 1) j with hij | hij
    · have hmul : s * (i + 1) ≤ s * j := Nat.mul_le_mul_left s hij
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hji : j ≤ i := by omega
      have hmul : s * j ≤ s * i := Nat.mul_le_mul_left s hji
      omega

/-- General sufficient criterion for `pathModularLabeling s d m` to form an `(m, k)`-radio
labeling of `pathGraph n` with all labels at most `s * m - 1`. -/
theorem isMultiRadioLabeling_pathModularLabeling {s d m k n : ℕ}
    (hks : k + 1 ≤ s)
    (hstep : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      k + 1 - t ≤ (d * t) % s ∧ k + 1 - t ≤ s - (d * t) % s) :
    (pathGraph n).IsMultiRadioLabeling m k (pathModularLabeling s d m) ∧
      ∀ v : Fin n, ∀ c ∈ pathModularLabeling s d m v, c ≤ s * m - 1 := by
  have hs_pos : 1 ≤ s := by omega
  refine ⟨isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩,
    fun v c hc ↦ ?_⟩
  · rw [pathModularLabeling_apply, Finset.card_image_of_injective _ (fun a b h ↦
      Nat.eq_of_mul_eq_mul_left hs_pos (Nat.add_right_cancel h)), Finset.card_range]
  · rw [pathModularLabeling_apply] at hx hy
    obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxy : x = y
    · subst hxy
      have hne_i : ix ≠ iy := fun h ↦ hne (Prod.ext rfl (by rw [h]))
      have hdiff : s ≤ Int.natAbs
          (((s * ix + (d * x.val) % s : ℕ) : ℤ) - (s * iy + (d * x.val) % s : ℕ)) := by
        rcases lt_trichotomy ix iy with hlt | heq | hgt
        · have hmul : s * (ix + 1) ≤ s * iy := Nat.mul_le_mul_left s hlt
          rw [Nat.mul_add, Nat.mul_one] at hmul; omega
        · exact absurd heq hne_i
        · have hmul : s * (iy + 1) ≤ s * ix := Nat.mul_le_mul_left s hgt
          rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      exact le_add_of_le_right (Nat.cast_le.mpr (hks.trans hdiff))
    · rw [pathGraph_edist_eq_natAbs]
      set t := Int.natAbs ((x.val : ℤ) - y.val)
      have ht_pos : 1 ≤ t := by
        have : x.val ≠ y.val := Fin.val_ne_of_ne hxy
        dsimp [t]; omega
      by_cases htk : t ≤ k
      · obtain ⟨hu_lo, hu_hi⟩ := hstep t ht_pos htk
        have hsep_pos : 1 ≤ k + 1 - t := by omega
        have habs : k + 1 - t ≤ Int.natAbs
            (((s * ix + (d * x.val) % s : ℕ) : ℤ) - (s * iy + (d * y.val) % s : ℕ)) := by
          rcases le_total x.val y.val with hle | hge
          · have hy_eq : y.val = x.val + t := by dsimp [t]; omega
            have hmod : (d * y.val) % s = ((d * x.val) % s + (d * t) % s) % s := by
              rw [hy_eq, Nat.mul_add, Nat.add_mod]
            rw [hmod, ← Int.natAbs_neg, neg_sub]
            exact natAbs_residue_step_ge (Nat.mod_lt _ hs_pos) hu_lo hu_hi hsep_pos
          · have hx_eq : x.val = y.val + t := by dsimp [t]; omega
            have hmod : (d * x.val) % s = ((d * y.val) % s + (d * t) % s) % s := by
              rw [hx_eq, Nat.mul_add, Nat.add_mod]
            rw [hmod]
            exact natAbs_residue_step_ge (Nat.mod_lt _ hs_pos) hu_lo hu_hi hsep_pos
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (by omega)
      · exact (Nat.cast_le.mpr (by omega : k + 1 ≤ t)).trans le_self_add
  · rw [pathModularLabeling_apply] at hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hi
    have hmod : (d * v.val) % s < s := Nat.mod_lt _ hs_pos
    have hmul : s * (i + 1) ≤ s * m := Nat.mul_le_mul_left s hi
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- For `k = 4`, the modular construction with `s = 13` and step `d = 5` yields a valid
`(m, 4)`-radio labeling of `pathGraph n` using labels in `{0, ..., 13 * m - 1}`. -/
theorem isMultiRadioLabeling_pathModular_four_five (m n : ℕ) :
    (pathGraph n).IsMultiRadioLabeling m 4 (pathModularLabeling 13 5 m) ∧
      ∀ v : Fin n, ∀ c ∈ pathModularLabeling 13 5 m v, c ≤ 13 * m - 1 :=
  isMultiRadioLabeling_pathModularLabeling (by decide)
    (by intro t ht1 ht4; interval_cases t <;> decide)

/-- Upper bound for the `(m, 4)`-radio number of paths:
`(pathGraph n).multiRadioNumber m 4 ≤ 13 * m - 1` for all `m, n : ℕ`. -/
theorem pathGraph_multiRadioNumber_four_le (n m : ℕ) :
    (pathGraph n).multiRadioNumber m 4 ≤ 13 * m - 1 := by
  obtain ⟨hℓ, hle⟩ := isMultiRadioLabeling_pathModular_four_five m n
  exact multiRadioNumber_le_iff.mpr ⟨pathModularLabeling 13 5 m, hℓ, hle⟩

/-- For `k = 5`, the modular construction with `s = 18` and step `d = 5` yields a valid
`(m, 5)`-radio labeling of `pathGraph n` using labels in `{0, ..., 18 * m - 1}`. -/
theorem isMultiRadioLabeling_pathModular_five_five (m n : ℕ) :
    (pathGraph n).IsMultiRadioLabeling m 5 (pathModularLabeling 18 5 m) ∧
      ∀ v : Fin n, ∀ c ∈ pathModularLabeling 18 5 m v, c ≤ 18 * m - 1 :=
  isMultiRadioLabeling_pathModularLabeling (by decide)
    (by intro t ht1 ht5; interval_cases t <;> decide)

/-- For `k = 5`, the modular construction with `s = 18` and step `d = 7` also yields a valid
`(m, 5)`-radio labeling of `pathGraph n` using labels in `{0, ..., 18 * m - 1}`. -/
theorem isMultiRadioLabeling_pathModular_five_seven (m n : ℕ) :
    (pathGraph n).IsMultiRadioLabeling m 5 (pathModularLabeling 18 7 m) ∧
      ∀ v : Fin n, ∀ c ∈ pathModularLabeling 18 7 m v, c ≤ 18 * m - 1 :=
  isMultiRadioLabeling_pathModularLabeling (by decide)
    (by intro t ht1 ht5; interval_cases t <;> decide)

/-- Upper bound for the `(m, 5)`-radio number of paths:
`(pathGraph n).multiRadioNumber m 5 ≤ 18 * m - 1` for all `m, n : ℕ`. -/
theorem pathGraph_multiRadioNumber_five_le (n m : ℕ) :
    (pathGraph n).multiRadioNumber m 5 ≤ 18 * m - 1 := by
  obtain ⟨hℓ, hle⟩ := isMultiRadioLabeling_pathModular_five_five m n
  exact multiRadioNumber_le_iff.mpr ⟨pathModularLabeling 18 5 m, hℓ, hle⟩

/-! ### 3. Unconditionally Proved Special Cases of the Path and Cycle Conjectures -/

private lemma pathGraph_isBipartite (n : ℕ) : (pathGraph n).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v hadj heq
  have hval := congrArg Fin.val heq
  dsimp only at hval
  rcases pathGraph_adj.mp hadj with huv | hvu <;> omega

private lemma pathGraph_ne_bot {n : ℕ} (hn : 2 ≤ n) : pathGraph n ≠ ⊥ := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ne_bot_iff_exists_adj.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl rfl)⟩

/-- Exact `(m, 1)`-radio number of paths of order `n ≥ 2`:
`(pathGraph n).multiRadioNumber m 1 = 2 * m - 1`. -/
theorem pathGraph_multiRadioNumber_one_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (pathGraph n).multiRadioNumber m 1 = 2 * m - 1 :=
  bipartite_multiRadioNumber_one (pathGraph_isBipartite n) (pathGraph_ne_bot hn) hm

/-- Unconditional verification of the asymptotic multi-label path formula for `k ∈ {1, 2}` and all
`m ≥ 1`: there exists `n₀` such that
`(pathGraph n).multiRadioNumber m k = ((k + 1)^2 + 1) / 2 * m - 1` for all `n ≥ n₀`. -/
theorem pathGraph_multiRadioNumber_eventually_eq_of_le_two {k m : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hm : 1 ≤ m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (pathGraph n).multiRadioNumber m k = ((k + 1) ^ 2 + 1) / 2 * m - 1 := by
  interval_cases k
  · exact ⟨2, fun n hn ↦ pathGraph_multiRadioNumber_one_eq hn hm⟩
  · exact ⟨7 * (m + 6), fun n hn ↦ pathGraph_multiRadioNumber_two_eq hm hn⟩

/-- Unconditional upper bound matching the conjectured path value for all `1 ≤ k ≤ 5`, `m ≥ 1`,
and `n ≥ 1`: `(pathGraph n).multiRadioNumber m k ≤ ((k + 1)^2 + 1) / 2 * m - 1`. -/
theorem pathGraph_multiRadioNumber_le_of_le_five {k m n : ℕ}
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (pathGraph n).multiRadioNumber m k ≤ ((k + 1) ^ 2 + 1) / 2 * m - 1 := by
  interval_cases k
  · obtain ⟨hℓ, hle⟩ :=
      isMultiRadioLabeling_pathModularLabeling (s := 2) (d := 1) (m := m) (k := 1) (n := n)
        (by decide) (by intro t ht1 ht1'; interval_cases t; decide)
    exact multiRadioNumber_le_iff.mpr ⟨pathModularLabeling 2 1 m, hℓ, hle⟩
  · exact pathGraph_multiRadioNumber_two_le hn hm
  · exact pathGraph_multiRadioNumber_three_le hn hm
  · exact pathGraph_multiRadioNumber_four_le n m
  · exact pathGraph_multiRadioNumber_five_le n m

/-- Unconditional verification of the asymptotic multi-label cycle upper bound at `k = 1` for every
`m ≥ 1`: for all `n ≥ 2 * m + 1`, `(cycleGraph n).multiRadioNumber m 1 ≤ 2 * m`. -/
theorem cycleGraph_multiRadioNumber_one_eventually_le {m : ℕ} (hm : 1 ≤ m) :
    ∀ n : ℕ, 2 * m + 1 ≤ n →
      (cycleGraph n).multiRadioNumber m 1 ≤ ((1 + 1) ^ 2 + 1) / 2 * m := by
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have heval := (cycleGraph_multiRadioNumber_one hn2 hm).2
  change (cycleGraph n).multiRadioNumber m 1 ≤ 2 * m
  rw [heval]
  split_ifs with heven
  · omega
  · obtain ⟨p, rfl⟩ := Nat.not_even_iff_odd.mp heven
    have hmp : m ≤ p := by omega
    have hp : 1 ≤ p := by omega
    have hsub1 : 2 * p + 1 - 2 = 2 * p - 1 := by omega
    have hsub2 : 2 * p + 1 - 1 = 2 * p := by omega
    rw [hsub1, hsub2]
    have hnum : 2 * (2 * p + 1) * m + (2 * p - 1) = (2 * m + 2 * p - 1) + 2 * p * (2 * m) := by
      have hmul : 2 * (2 * p + 1) * m = 2 * p * (2 * m) + 2 * m := by ring
      omega
    rw [hnum, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * p)]
    have hrem : (2 * m + 2 * p - 1) / (2 * p) = 1 := by
      have hsplit : 2 * m + 2 * p - 1 = (2 * m - 1) + 2 * p * 1 := by omega
      rw [hsplit, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * p),
        Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * p), zero_add]
    omega

/-- Unconditional verification of the asymptotic multi-label cycle upper bound at `k = 2` for
`2 ≤ m ≤ 4`: for all `n ≥ 28`, `(cycleGraph n).multiRadioNumber m 2 ≤ 5 * m`. -/
theorem cycleGraph_multiRadioNumber_two_eventually_le {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :
    ∀ n : ℕ, 28 ≤ n →
      (cycleGraph n).multiRadioNumber m 2 ≤ ((2 + 1) ^ 2 + 1) / 2 * m := fun _ hn ↦
  cycleGraph_multiRadioNumber_two_le_five_mul hm2 hm4 hn

end Papers.arxiv_2610_25863
