module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Li, Yangjing Long, "An Explicit
   $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters",
   arXiv:2606.06905, https://arxiv.org/abs/2606.06905. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06905.Domination
public import Papers.arxiv_2606_06905.TransitionCertificate

/-!
# Explicit $O(r\log r)$ Upper Bound on the Semple--Steel Threshold (`thm:upper`)

This module formalizes Theorem `\label{thm:upper}` (Section 5, lines 342–369) of Peng Li and
Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with
$r$-State Characters* (`arXiv:2606.06905`, 2026-06-05 manuscript), under standard Lean axioms:

1. **Threshold definition (`upperThreshold`)**:
   $U(r) = \lceil 64 (r - 1) \log_2(r + 1) \rceil_+ + 3$.
2. **Tree-level and extremal attainment (`minDefiningCharacters_eq_of_upperThreshold_le`,
   `extremalDefiningCharacters_eq_of_upperThreshold_le`)**:
   for $r \ge 4$ and $n \ge U(r)$, every finite binary phylogenetic $X$-tree with $|X| = n$ is
   defined by $\lceil (n - 3) / (r - 1) \rceil$ convex $r$-state characters, and hence
   $d_r(n) = \lceil (n - 3) / (r - 1) \rceil$.
3. **Threshold nonemptiness and upper bound (`sempleSteelThreshold_set_nonempty`, `thm_upper`)**:
   for $r \ge 4$, the defining threshold set of `sempleSteelThreshold r` is nonempty and
   $n_r \le \lceil 64 (r - 1) \log_2(r + 1) \rceil_+ + 3$ (evaluating explicitly to $n_4 \le 449$
   and $n_5 \le 665$).

## Main declarations

* `Papers.arxiv_2606_06905.upperThreshold`, `Papers.arxiv_2606_06905.upperThreshold_def`
* `Papers.arxiv_2606_06905.definesByRStateCharacters_of_upperThreshold_le`
* `Papers.arxiv_2606_06905.minDefiningCharacters_eq_of_upperThreshold_le`
* `Papers.arxiv_2606_06905.extremalDefiningCharacters_eq_of_upperThreshold_le`
* `Papers.arxiv_2606_06905.sempleSteelThreshold_set_nonempty`
* `Papers.arxiv_2606_06905.thm_upper`
* `Papers.arxiv_2606_06905.upperThreshold_four_eq`,
  `Papers.arxiv_2606_06905.upperThreshold_five_eq`

## Source correspondence

* `2026-06-05_v39_SIAMDM_orlogr_article.tex`:
  * Section 5 (`\label{thm:upper}`, lines 342–369):
    `upperThreshold`, `definesByRStateCharacters_of_upperThreshold_le`,
    `minDefiningCharacters_eq_of_upperThreshold_le`,
    `extremalDefiningCharacters_eq_of_upperThreshold_le`,
    `sempleSteelThreshold_set_nonempty`, `thm_upper`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06905

open SimpleGraph

/-- Explicit upper threshold bound `Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3`
for attaining the Semple--Steel lower bound with `r`-state characters. -/
noncomputable def upperThreshold (r : ℕ) : ℕ :=
  Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3

/-- Definitional characterization of `upperThreshold`. -/
theorem upperThreshold_def (r : ℕ) :
    upperThreshold r = Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 := by
  rfl

/-- Every `r` satisfies `3 ≤ upperThreshold r`. -/
theorem three_le_upperThreshold (r : ℕ) : 3 ≤ upperThreshold r := by
  rw [upperThreshold_def]
  omega

/-- Exact evaluation `upperThreshold 4 = 449`. -/
theorem upperThreshold_four_eq : upperThreshold 4 = 449 := by
  rw [upperThreshold_def]
  have h3 := threshold_three_eq
  norm_num at h3 ⊢
  omega

/-- Exact evaluation `upperThreshold 5 = 665`. -/
theorem upperThreshold_five_eq : upperThreshold 5 = 665 := by
  rw [upperThreshold_def]
  have h4 := threshold_four_eq
  norm_num at h4 ⊢
  omega

private lemma domination_of_upperThreshold_le {r n : ℕ} (hr : 4 ≤ r)
    (hn : upperThreshold r ≤ n) :
    16 * Nat.clog 2 (n - 1) + 5 ≤ (n - 3 + (r - 1) - 1) / (r - 1) := by
  rw [upperThreshold_def] at hn
  have hq : 3 ≤ r - 1 := by omega
  have hcast_q : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast_q2 : ((r - 1 : ℕ) : ℝ) + 2 = (r : ℝ) + 1 := by
    rw [hcast_q]
    ring
  have hm_ge : Nat.ceil (64 * ((r - 1 : ℕ) : ℝ) * Real.logb 2 (((r - 1 : ℕ) : ℝ) + 2)) ≤
      n - 3 := by
    rw [← hcast_q, ← hcast_q2] at hn
    omega
  have hdom := domination_clog_div_ge hq hm_ge
  have hadd : n - 3 + 2 = n - 1 := by omega
  rwa [hadd] at hdom

/-- For `r ≥ 4` and `upperThreshold r ≤ |X|`, every finite binary phylogenetic `X`-tree is defined
by `( |X| - 3 + (r - 1) - 1 ) / (r - 1)` convex `r`-state characters. -/
theorem definesByRStateCharacters_of_upperThreshold_le {V X : Type*} [Finite V] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {r : ℕ} (hr : 4 ≤ r) (hX : upperThreshold r ≤ Fintype.card X) :
    ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧
        C.card = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) := by
  have hX3 : 3 ≤ Fintype.card X := (three_le_upperThreshold r).trans hX
  obtain ⟨q_cert, hcert, hrw⟩ := exists_linkedCertificate_routingWidth_le hT hX3
  have hdom := domination_of_upperThreshold_le hr hX
  exact definesByRStateCharacters_of_routingWidth_le hT hX3 (by omega) hcert (by omega)

/-- For `r ≥ 4` and `upperThreshold r ≤ |X|`, every finite binary phylogenetic `X`-tree attains
the Semple--Steel lower bound: `minDefiningCharacters T leaf r = ⌈(|X| - 3) / (r - 1)⌉`. -/
theorem minDefiningCharacters_eq_of_upperThreshold_le {V X : Type*} [Finite V] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {r : ℕ} (hr : 4 ≤ r) (hX : upperThreshold r ≤ Fintype.card X) :
    minDefiningCharacters T leaf r = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) := by
  have hX3 : 3 ≤ Fintype.card X := (three_le_upperThreshold r).trans hX
  obtain ⟨q_cert, hcert, hrw⟩ := exists_linkedCertificate_routingWidth_le hT hX3
  have hdom := domination_of_upperThreshold_le hr hX
  exact minDefiningCharacters_eq_of_routingWidth_le hT hX3 (by omega) hcert (by omega)

/-- For `r ≥ 4` and `upperThreshold r ≤ n`, the extremal defining character number attains the
Semple--Steel lower bound: `extremalDefiningCharacters r n = ⌈(n - 3) / (r - 1)⌉`. -/
theorem extremalDefiningCharacters_eq_of_upperThreshold_le {r n : ℕ} (hr : 4 ≤ r)
    (hn : upperThreshold r ≤ n) :
    extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1) := by
  have hn3 : 3 ≤ n := (three_le_upperThreshold r).trans hn
  refine le_antisymm ?_ (semple_steel_lower_bound_extremalDefiningCharacters (by omega) hn3)
  rw [extremalDefiningCharacters_def]
  refine csSup_le' ?_
  rintro k ⟨T, leaf, hT, rfl⟩
  have hX : upperThreshold r ≤ Fintype.card (Fin n) := by simpa using hn
  have hmin := minDefiningCharacters_eq_of_upperThreshold_le hT hr hX
  simpa using hmin.le

/-- `upperThreshold r` belongs to the defining threshold set of `sempleSteelThreshold r` whenever
`4 ≤ r`. -/
theorem upperThreshold_mem_sempleSteelThreshold_set {r : ℕ} (hr : 4 ≤ r) :
    upperThreshold r ∈ {N : ℕ | 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)} :=
  ⟨three_le_upperThreshold r, fun _ hn ↦ extremalDefiningCharacters_eq_of_upperThreshold_le hr hn⟩

/-- For every `r ≥ 4`, the defining set of `sempleSteelThreshold r` is nonempty. -/
theorem sempleSteelThreshold_set_nonempty {r : ℕ} (hr : 4 ≤ r) :
    {N : ℕ | 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)}.Nonempty :=
  ⟨upperThreshold r, upperThreshold_mem_sempleSteelThreshold_set hr⟩

/-- **Explicit upper bound**: for every integer `r ≥ 4`,
`sempleSteelThreshold r ≤ Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3`. -/
theorem thm_upper {r : ℕ} (hr : 4 ≤ r) :
    sempleSteelThreshold r ≤
      Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 := by
  rw [sempleSteelThreshold_def, ← upperThreshold_def]
  exact Nat.sInf_le (upperThreshold_mem_sempleSteelThreshold_set hr)

/-- For every `r ≥ 4`, `3 ≤ sempleSteelThreshold r`. -/
theorem three_le_sempleSteelThreshold {r : ℕ} (hr : 4 ≤ r) :
    3 ≤ sempleSteelThreshold r := by
  rw [sempleSteelThreshold_def]
  exact (Nat.sInf_mem (sempleSteelThreshold_set_nonempty hr)).1

/-- Threshold attainment property: for every `r ≥ 4` and `n ≥ sempleSteelThreshold r`,
`extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)`. -/
theorem extremalDefiningCharacters_eq_of_sempleSteelThreshold_le {r n : ℕ} (hr : 4 ≤ r)
    (hn : sempleSteelThreshold r ≤ n) :
    extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1) := by
  rw [sempleSteelThreshold_def] at hn
  exact (Nat.sInf_mem (sempleSteelThreshold_set_nonempty hr)).2 n hn

end Papers.arxiv_2606_06905
