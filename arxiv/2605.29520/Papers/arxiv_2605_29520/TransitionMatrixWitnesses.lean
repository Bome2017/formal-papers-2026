module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Vito Dal Zovo, "On certain
   combinatorial expressions of TASEP transition probabilities", arXiv:2605.29520 (v1),
   https://arxiv.org/abs/2605.29520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29520.TransitionProbabilityMatrix

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Combinatorial Witnesses and Source Discrepancy Counterexamples

Concrete 4-site word-diagram realization, closed-form singleton EGF $\mathcal{F}^{\{p\}}(s) =
e^s - 1$, and formal counterexamples establishing every repaired condition in `arXiv:2605.29520v1`.

## Main declarations

- `fig3Word`, `fig3ReducedWord`, `fig3Diagram`, `fig3_word_reduction_and_poset`: algebraic
  reduction of the 4-site length-9 generator word to its length-6 reduced word together with
  realizing `SYT`, `MultisetTableau`, and canonical `skewDiagrams` membership.
- `diagramEGF_singleton`: closed form `diagramEGF {p} s = Real.exp s - 1`.
- `errata_thm2_empty_diagram_tzero_counterexample`,
  `errata_thm2_unrestricted_minimal_counterexample`: necessity of the active-site condition
  `z ∈ forwardNeighborhoodOn y (activeSiteSet N D)` in Theorem 2.
- `bulkForwardNeighborhood`, `errata_thm2_bulk_only_counterexample`: necessity of boundary jumps in
  `forwardNeighborhood` and `revMoveCount`.
- `errata_rawSkewDiagrams_infinite`: non-finiteness and divergence of the raw `rawSkewDiagrams`
  series (`D^{N+1}_{\xi,\eta}`) versus canonical translation-irredundant `skewDiagrams`.
- `errata_shiftedStrip_delta_counterexample`, `siteGen_pow_zero_ne`,
  `homSiteGenOffDiag_zero_ne_single_01`: counterexamples for $\Delta = (1, -1)$ in shifted
  strips, $m = 0$ in `siteGen_pow`, and the boundary Kronecker split $h_1^{(2)}$.

## Source correspondence

- `main.tex` (`arXiv:2605.29520v1`,
  `\ref{fig: words-diagram-bijection}` ll. 678--735, `\label{algebraic rel}` l. 116, `S_{N,n}`
  l. 180, l. 772, Theorem 2 `\label{prob matrix theorem}` ll. 929--984).
-/

public section

namespace Papers.arxiv_2605_29520

open Finset

/-! ### 1. Four-site word reduction, labeled poset, and singleton EGF -/

/-- Length-9 generator word on 4 sites (`h_3 h_3 h_5 h_4 h_2 h_1 h_4 h_3 h_1` in 1-based labels). -/
def fig3Word : GenWord 4 9 := ![2, 2, 4, 3, 1, 0, 3, 2, 0]

/-- Reduced length-6 generator word on 4 sites (`h_3 h_5 h_4 h_2 h_3 h_1` in 1-based labels). -/
def fig3ReducedWord : GenWord 4 6 := ![2, 4, 3, 1, 2, 0]

/-- Six-cell skew diagram `{(1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4)}` realizing `fig3Word`
and `fig3ReducedWord`. -/
def fig3Diagram : Diagram := {(1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4)}

private def fig3Pos (p : ℤ × ℤ) : Fin 6 :=
  if p = (2, 2) then 0 else if p = (1, 3) then 1 else if p = (2, 3) then 2
  else if p = (1, 4) then 3 else if p = (1, 5) then 4 else 5

private def fig3SYTEquiv : ↥fig3Diagram ≃ Fin 6 where
  toFun p := fig3Pos p.1
  invFun := ![⟨(2, 2), by simp [fig3Diagram]⟩, ⟨(1, 3), by simp [fig3Diagram]⟩,
    ⟨(2, 3), by simp [fig3Diagram]⟩, ⟨(1, 4), by simp [fig3Diagram]⟩,
    ⟨(1, 5), by simp [fig3Diagram]⟩, ⟨(2, 4), by simp [fig3Diagram]⟩]
  left_inv p := by
    rcases p with ⟨x, hx⟩
    have hx' : x = (1, 3) ∨ x = (1, 4) ∨ x = (1, 5) ∨ x = (2, 2) ∨ x = (2, 3) ∨ x = (2, 4) := by
      simpa [fig3Diagram] using hx
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Exact 4-site word-diagram realization: algebraic reduction
`evalGenWord fig3Word = (-1)^(9 - 6) • evalGenWord fig3ReducedWord`, realizing SYT and multiset
tableau, and membership in `skewDiagrams 4 (g⁻¹ ![0, 1, 0, 0]) (g⁻¹ ![0, 0, 1, 0])`. -/
theorem fig3_word_reduction_and_poset :
    evalGenWord fig3Word = (-1 : ℝ) ^ (9 - 6) • evalGenWord fig3ReducedWord ∧
    (∃ T : SYT fig3Diagram, List.ofFn (wordOfSYT 4 T) = List.ofFn fig3ReducedWord) ∧
    (∃ ℓ : MultisetTableau fig3Diagram 9, wordOfMultisetTableau 4 ℓ = fig3Word) ∧
    fig3Diagram ∈ skewDiagrams 4 ((outlineToConfig 4).symm ![0, 1, 0, 0])
      ((outlineToConfig 4).symm ![0, 0, 1, 0]) := by
  let h : Fin 5 → Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℝ := homSiteGen 4
  have hsq (k : Fin 5) : h k * h k = -h k := homSiteGen_sq k
  have hcomm {i j : Fin 5} (hij : 1 < |(i : ℤ) - (j : ℤ)|) : h i * h j = h j * h i := by
    simpa [h, homSiteGen_def] using (commute_siteGen_of_dist_gt_one (fun _ ↦ 1) hij).eq
  have c03 : h 0 * h 3 = h 3 * h 0 := hcomm (by decide)
  have c13 : h 1 * h 3 = h 3 * h 1 := hcomm (by decide)
  have c02 : h 0 * h 2 = h 2 * h 0 := hcomm (by decide)
  have htail : h 0 * (h 3 * (h 2 * h 0)) = -(h 3 * (h 2 * h 0)) := by
    calc
      h 0 * (h 3 * (h 2 * h 0)) = (h 0 * h 3) * (h 2 * h 0) := by simp [mul_assoc]
      _ = h 3 * ((h 0 * h 2) * h 0) := by rw [c03]; simp [mul_assoc]
      _ = h 3 * (h 2 * (h 0 * h 0)) := by rw [c02]; simp [mul_assoc]
      _ = -(h 3 * (h 2 * h 0)) := by rw [hsq 0]; simp
  have hmid : h 3 * (h 1 * (h 0 * (h 3 * (h 2 * h 0)))) = h 3 * (h 1 * (h 2 * h 0)) := by
    calc
      h 3 * (h 1 * (h 0 * (h 3 * (h 2 * h 0))))
        = -(h 3 * (h 1 * (h 3 * (h 2 * h 0)))) := by rw [htail]; simp
      _ = -((h 3 * ((h 1 * h 3) * (h 2 * h 0)))) := by simp [mul_assoc]
      _ = -((h 3 * h 3) * (h 1 * (h 2 * h 0))) := by rw [c13]; simp [mul_assoc]
      _ = h 3 * (h 1 * (h 2 * h 0)) := by rw [hsq 3]; simp
  have heval : evalGenWord fig3Word = (-1 : ℝ) ^ (9 - 6) • evalGenWord fig3ReducedWord := by
    have hw : evalGenWord fig3Word =
        h 2 * (h 2 * (h 4 * (h 3 * (h 1 * (h 0 * (h 3 * (h 2 * h 0))))))) := by
      simp [evalGenWord_def, fig3Word, List.ofFn_succ, h]
    have hr : evalGenWord fig3ReducedWord =
        h 2 * (h 4 * (h 3 * (h 1 * (h 2 * h 0)))) := by
      simp [evalGenWord_def, fig3ReducedWord, List.ofFn_succ, h]
    rw [hw, hr, hmid, ← mul_assoc (h 2) (h 2), hsq 2]
    norm_num
  have hcard : fig3Diagram.card = 6 := by decide
  let T : SYT fig3Diagram :=
    ⟨fig3SYTEquiv.trans (finCongr hcard.symm), fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
      replace hab : a ≤ b := hab
      have ha' : a = (1, 3) ∨ a = (1, 4) ∨ a = (1, 5) ∨ a = (2, 2) ∨ a = (2, 3) ∨ a = (2, 4) := by
        simpa [fig3Diagram] using ha
      have hb' : b = (1, 3) ∨ b = (1, 4) ∨ b = (1, 5) ∨ b = (2, 2) ∨ b = (2, 3) ∨ b = (2, 4) := by
        simpa [fig3Diagram] using hb
      change (fig3Pos a).val ≤ (fig3Pos b).val
      clear ha hb
      rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hab (by decide) | decide⟩
  have hT_word : List.ofFn (wordOfSYT 4 T) = List.ofFn fig3ReducedWord := by
    have hw (i : Fin 6) : wordOfSYT 4 T (finCongr hcard.symm i) = fig3ReducedWord i := by
      change wordOfMultisetTableau 4 (sytToMultisetTableau T) (finCongr hcard.symm i) =
        fig3ReducedWord i
      rw [wordOfMultisetTableau_apply, sytToMultisetTableau_apply]
      have hrev : (finCongr hcard.symm i).rev = finCongr hcard.symm i.rev :=
        Fin.ext (by simp [Fin.rev, hcard])
      rw [hrev]
      have hsymm : T.1.symm (finCongr hcard.symm i.rev) = fig3SYTEquiv.symm i.rev := by
        simp [T]
      rw [hsymm, cellGenLabel_def]
      fin_cases i <;> decide
    refine List.ext_get (by simp [hcard]) fun k hk1 hk2 ↦ ?_
    simp only [List.length_ofFn] at hk1 hk2
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact hw ⟨k, hk2⟩
  let ℓFun : Fin 9 → ↥fig3Diagram :=
    ![⟨(2, 2), by simp [fig3Diagram]⟩, ⟨(1, 3), by simp [fig3Diagram]⟩,
      ⟨(1, 4), by simp [fig3Diagram]⟩, ⟨(2, 2), by simp [fig3Diagram]⟩,
      ⟨(2, 3), by simp [fig3Diagram]⟩, ⟨(1, 4), by simp [fig3Diagram]⟩,
      ⟨(1, 5), by simp [fig3Diagram]⟩, ⟨(2, 4), by simp [fig3Diagram]⟩,
      ⟨(2, 4), by simp [fig3Diagram]⟩]
  have hℓ_ok : IsOrderCompatibleLabeling ℓFun := isOrderCompatibleLabeling_iff_not_gt.mpr
    ⟨fun ⟨c, hc⟩ ↦ by
      have hc' : c = (1, 3) ∨ c = (1, 4) ∨ c = (1, 5) ∨ c = (2, 2) ∨ c = (2, 3) ∨ c = (2, 4) := by
        simpa [fig3Diagram] using hc
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨7, rfl⟩,
    fun i j hij hlt ↦ by
      obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hlt
      replace hle : (ℓFun j).1 ≤ (ℓFun i).1 := hle
      replace hne : (ℓFun j).1 ≠ (ℓFun i).1 := fun e ↦ hne (Subtype.ext e)
      fin_cases i <;> fin_cases j <;> revert hij hle hne <;> dsimp [ℓFun] <;> decide⟩
  have hℓ_word : wordOfMultisetTableau 4 ⟨ℓFun, hℓ_ok⟩ = fig3Word := by
    ext i
    rw [wordOfMultisetTableau_apply, cellGenLabel_def]
    fin_cases i <;> dsimp [ℓFun, fig3Word]
  let A : Diagram := diagramOfHeights ![3, 3, 3, 2, 2]
  have hA : IsStripDiagram 5 A := isStripDiagram_iff_exists_heightProfile.mpr
    ⟨![3, 3, 3, 2, 2], isValidHeightProfile_iff.mpr ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩,
      rfl⟩
  let B := minStripDiagram ((outlineToConfig 4).symm ![0, 1, 0, 0])
  have hB_eq : B = diagramOfHeights ![2, 2, 1, 1, 1] := by
    dsimp only [B]
    rw [eq_diagramOfHeights_diagHeight (isStripDiagram_minStripDiagram _)]
    congr 1; ext k
    fin_cases k <;> (simp only [diagHeight_minStripDiagram, Equiv.apply_symm_apply,
      Fin.sum_univ_four]; decide)
  have hsub : B ⊆ A := (subset_iff_diagHeight_le hA (isStripDiagram_minStripDiagram _)).mpr
    fun k ↦ by change diagHeight 5 B k ≤ _; rw [hB_eq]; fin_cases k <;> simp [A]
  have hout : diagramOutline hA = (outlineToConfig 4).symm ![0, 0, 1, 0] := by
    apply (outlineToConfig 4).injective; ext i : 1; apply Fin.ext
    rw [outlineToConfig_diagramOutline_val, Equiv.apply_symm_apply]
    fin_cases i <;> simp [A]
  have hsdiff : fig3Diagram = A \ B := by
    have hAmem (r c : ℤ) : (r, c) ∈ A ↔ (c - r = 0 ∧ 0 ≤ r ∧ r < 3) ∨
        (c - r = 1 ∧ 0 ≤ r ∧ r < 3) ∨ (c - r = 2 ∧ 0 ≤ r ∧ r < 3) ∨
        (c - r = 3 ∧ 0 ≤ r ∧ r < 2) ∨ (c - r = 4 ∧ 0 ≤ r ∧ r < 2) := by
      simp only [A, mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> norm_num at hd hlt <;> omega
      · rintro (h | h | h | h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
        · exact ⟨2, h.1, h.2.1, by simp; omega⟩
        · exact ⟨3, h.1, h.2.1, by simp; omega⟩
        · exact ⟨4, h.1, h.2.1, by simp; omega⟩
    have hBmem (r c : ℤ) : (r, c) ∈ diagramOfHeights ![2, 2, 1, 1, 1] ↔
        (c - r = 0 ∧ 0 ≤ r ∧ r < 2) ∨ (c - r = 1 ∧ 0 ≤ r ∧ r < 2) ∨
        (c - r = 2 ∧ 0 ≤ r ∧ r < 1) ∨ (c - r = 3 ∧ 0 ≤ r ∧ r < 1) ∨
        (c - r = 4 ∧ 0 ≤ r ∧ r < 1) := by
      simp only [mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> norm_num at hd hlt <;> omega
      · rintro (h | h | h | h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
        · exact ⟨2, h.1, h.2.1, by simp; omega⟩
        · exact ⟨3, h.1, h.2.1, by simp; omega⟩
        · exact ⟨4, h.1, h.2.1, by simp; omega⟩
    change fig3Diagram = A \ B
    rw [hB_eq]; ext ⟨r, c⟩
    rw [mem_sdiff, hAmem, hBmem]
    simp only [fig3Diagram, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  exact ⟨heval, ⟨T, hT_word⟩, ⟨⟨ℓFun, hℓ_ok⟩, hℓ_word⟩,
    mem_skewDiagrams.mpr ⟨A, hA, hsub, hout, hsdiff⟩⟩

private lemma multisetTableauCount_singleton (p : ℤ × ℤ) (n : ℕ) :
    multisetTableauCount {p} n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp [multisetTableauCount_zero]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, multisetTableauCount_def]
    have : Unique ↥({p} : Diagram) := ⟨⟨⟨p, mem_singleton_self p⟩⟩, fun ⟨_, hx⟩ ↦
      Subtype.ext (mem_singleton.mp hx)⟩
    let ℓ₀ : MultisetTableau ({p} : Diagram) (m + 1) :=
      ⟨fun _ ↦ default, isOrderCompatibleLabeling_iff_not_gt.mpr
        ⟨fun x ↦ ⟨0, Subsingleton.elim default x⟩, fun i j _ hlt ↦
          lt_irrefl (default : ↥({p} : Diagram)) (by
            rwa [Subsingleton.elim default (default : ↥({p} : Diagram))] at hlt)⟩⟩
    have : Unique (MultisetTableau ({p} : Diagram) (m + 1)) :=
      ⟨⟨ℓ₀⟩, fun _ ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
    exact Fintype.card_unique

/-- Closed-form exponential generating function of any singleton diagram:
$\mathcal{F}^{\{p\}}(s) = e^s - 1$. -/
theorem diagramEGF_singleton (p : ℤ × ℤ) (s : ℝ) : diagramEGF {p} s = Real.exp s - 1 := by
  have h1 : HasSum (fun n : ℕ ↦ s ^ n / (n.factorial : ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial s).hasSum
  have h2 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have hsub := h1.sub h2
  have hcongr : (fun n : ℕ ↦ s ^ n / (n.factorial : ℝ) - if n = 0 then (1 : ℝ) else 0) =
      fun n : ℕ ↦ (multisetTableauCount {p} n : ℝ) * s ^ n / (n.factorial : ℝ) := by
    ext n; cases n <;> simp [multisetTableauCount_singleton]
  rw [hcongr] at hsub
  rw [diagramEGF_eq_tsum, hsub.tsum_eq]

/-! ### 2. Case-1 statement-discrepancy counterexamples for Theorem 2 and preliminaries -/

/-- Counterexample at `N = 1, t = 0`: `x = ![0], y = ![1], z = ![0]` satisfies
`z ∈ forwardNeighborhood y` and `∅ ∈ skewDiagrams 1 (g⁻¹ x) (g⁻¹ z)`, yet
`z ∉ forwardNeighborhoodOn y (activeSiteSet 1 ∅)`. The literal unrestricted Theorem 2 RHS
evaluates to `-1 ≠ 0 = transitionProbMatrix 1 0 (idxEquiv 1 y) (idxEquiv 1 x)`. -/
theorem errata_thm2_empty_diagram_tzero_counterexample :
    let x : Config 1 := ![0]
    let y : Config 1 := ![1]
    let z : Config 1 := ![0]
    z ∈ forwardNeighborhood y ∧
    (∅ : Diagram) ∈ skewDiagrams 1 ((outlineToConfig 1).symm x) ((outlineToConfig 1).symm z) ∧
    z ∉ forwardNeighborhoodOn y (activeSiteSet 1 ∅) ∧
    (-1 : ℝ) ^ ((∅ : Diagram).card + revMoveCount y z) * diagramEGF ∅ (-0) = -1 ∧
    (let _ : DecidablePred (· ∈ forwardNeighborhood y) := fun _ ↦ Classical.propDecidable _
      ∑ w ∈ univ.filter (· ∈ forwardNeighborhood y),
        ∑' D : ↥(skewDiagrams 1 ((outlineToConfig 1).symm x) ((outlineToConfig 1).symm w)),
          (-1 : ℝ) ^ (D.1.card + revMoveCount y w) * diagramEGF D.1 (-0)) = -1 ∧
    transitionProbMatrix 1 0 (idxEquiv 1 y) (idxEquiv 1 x) = 0 := by
  classical
  let x : Config 1 := ![0]
  let y : Config 1 := ![1]
  let z : Config 1 := ![0]
  have hz : z ∈ forwardNeighborhood y := by
    rw [forwardNeighborhood_def]
    refine ⟨{Fin.last 1}, fun k hk ↦ ?_, ?_⟩
    · rw [mem_singleton.mp hk, isRevMoveEnabled_last_iff zero_lt_one]; rfl
    · ext r; fin_cases r; simp [y, z, applyReverseMoves_def]
  have hD : (∅ : Diagram) ∈ skewDiagrams 1 ((outlineToConfig 1).symm x)
      ((outlineToConfig 1).symm z) := by
    let B := minStripDiagram ((outlineToConfig 1).symm x)
    exact mem_skewDiagrams.mpr ⟨B, isStripDiagram_minStripDiagram _, Subset.rfl,
      diagramOutline_minStripDiagram _, (by simp : (∅ : Diagram) = B \ B)⟩
  have hnot : z ∉ forwardNeighborhoodOn y (activeSiteSet 1 ∅) := by
    rw [forwardNeighborhoodOn_def]
    rintro ⟨S, hS, hy⟩
    have hSe : S = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have hsub := (hS k hk).2
      have h0 : (0 : Fin 1) ∈ moveSites 1 k := by
        fin_cases k <;> simp [mem_moveSites]
      have ha : (0 : Fin 1) ∈ activeSiteSet 1 ∅ := hsub h0
      simp [mem_activeSiteSet] at ha
    rw [hSe, applyReverseMoves_empty] at hy
    have h0 := congrArg (fun f : Config 1 ↦ f 0) hy
    simp [y, z] at h0
  have hcnt : revMoveCount y z = 1 := by
    have hf : (univ.filter fun i : Fin 1 ↦ y i = 1 ∧ z i = 0) = univ :=
      filter_eq_self.mpr fun i _ ↦ by fin_cases i; simp [y, z]
    rw [revMoveCount_def, hf, card_univ, Fintype.card_fin]
    simp [y, z]
  have hterm : (-1 : ℝ) ^ ((∅ : Diagram).card + revMoveCount y z) * diagramEGF ∅ (-0) = -1 := by
    rw [card_empty, zero_add, hcnt, neg_zero, diagramEGF_empty]; norm_num
  have hP0 : transitionProbMatrix 1 0 (idxEquiv 1 y) (idxEquiv 1 x) = 0 := by
    rw [transitionProbMatrix_zero, Matrix.one_apply, ite_eq_right_iff]
    intro h
    have heq := (idxEquiv 1).injective h
    exact absurd (congrArg (fun f : Config 1 ↦ f 0) heq) (by decide)
  have heqv (w : Config 1) (D : ↥(skewDiagrams 1 ((outlineToConfig 1).symm x)
      ((outlineToConfig 1).symm w))) :
      (-1 : ℝ) ^ (D.1.card + revMoveCount y w) * diagramEGF D.1 (-0) =
        if w = x ∧ D.1 = ∅ then -1 else 0 := by
    rw [neg_zero, diagramEGF_zero]
    split_ifs with h1 h2 h2
    · rcases h2 with ⟨hw, hD1⟩
      subst hw
      rw [hD1, card_empty, zero_add, show x = z from rfl, hcnt]
      norm_num
    · obtain ⟨A, hA, hsub, hout, hDeq⟩ := mem_skewDiagrams.mp D.2
      have hAB : A = minStripDiagram ((outlineToConfig 1).symm x) :=
        Subset.antisymm (sdiff_eq_empty_iff_subset.mp (hDeq ▸ h1)) hsub
      have hw : w = x := (outlineToConfig 1).symm.injective (by
        rw [← hout]; exact (by subst hAB; exact diagramOutline_minStripDiagram _))
      exact absurd ⟨hw, h1⟩ h2
    · exact absurd h2.2 h1
    · simp
  have hsum : (∑ w ∈ univ.filter (· ∈ forwardNeighborhood y),
      ∑' D : ↥(skewDiagrams 1 ((outlineToConfig 1).symm x) ((outlineToConfig 1).symm w)),
        (-1 : ℝ) ^ (D.1.card + revMoveCount y w) * diagramEGF D.1 (-0)) = -1 := by
    simp_rw [heqv]
    have hx_mem : x ∈ univ.filter (· ∈ forwardNeighborhood y) := mem_filter.mpr ⟨mem_univ _, hz⟩
    rw [← add_sum_erase _ _ hx_mem]
    have hrest : ∑ w ∈ (univ.filter (· ∈ forwardNeighborhood y)).erase x,
        ∑' D : ↥(skewDiagrams 1 ((outlineToConfig 1).symm x) ((outlineToConfig 1).symm w)),
          (if w = x ∧ D.1 = ∅ then (-1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun w hw ↦ by
        simp [ne_of_mem_erase hw]
    rw [hrest, add_zero]
    let d₀ : ↥(skewDiagrams 1 ((outlineToConfig 1).symm x) ((outlineToConfig 1).symm x)) :=
      ⟨∅, hD⟩
    rw [tsum_eq_single d₀]
    · simp [d₀]
    · intro D hDne
      have hne : D.1 ≠ ∅ := fun h ↦ hDne (Subtype.ext h)
      simp [hne]
  exact ⟨hz, hD, hnot, hterm, hsum, hP0⟩

/-- Counterexample for all `t : ℝ` on `N = 2` (`x = ![0, 0]`, `y = ![0, 1]`): both the empty
diagram at `z = ![0, 0]` (`-1`) and the nonempty singleton minimal skew diagram `{(1, 1)}` at
`z = ![1, 0]` (`1 - exp (-t)`) fail `z ∈ forwardNeighborhoodOn y (activeSiteSet 2 D)`, so the
unrestricted Theorem 2 series equals `transitionProbMatrix 2 t ... - Real.exp (-t)` and never
equals `transitionProbMatrix 2 t (idxEquiv 2 y) (idxEquiv 2 x)`. -/
theorem errata_thm2_unrestricted_minimal_counterexample (t : ℝ) :
    let x : Config 2 := ![0, 0]
    let y : Config 2 := ![0, 1]
    ((![0, 0] : Config 2) ∈ forwardNeighborhood y ∧
      (∅ : Diagram) ∈ skewDiagrams 2 ((outlineToConfig 2).symm x)
        ((outlineToConfig 2).symm ![0, 0]) ∧
      (![0, 0] : Config 2) ∉ forwardNeighborhoodOn y (activeSiteSet 2 ∅)) ∧
    ((![1, 0] : Config 2) ∈ forwardNeighborhood y ∧
      ({(1, 1)} : Diagram) ∈ skewDiagrams 2 ((outlineToConfig 2).symm x)
        ((outlineToConfig 2).symm ![1, 0]) ∧
      (![1, 0] : Config 2) ∉ forwardNeighborhoodOn y (activeSiteSet 2 {(1, 1)})) ∧
    (let _ : DecidablePred (· ∈ forwardNeighborhood y) := fun _ ↦ Classical.propDecidable _
      ∑ z ∈ univ.filter (· ∈ forwardNeighborhood y),
        ∑' D : ↥(skewDiagrams 2 ((outlineToConfig 2).symm x) ((outlineToConfig 2).symm z)),
          (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t)) =
      transitionProbMatrix 2 t (idxEquiv 2 y) (idxEquiv 2 x) - Real.exp (-t) ∧
    (let _ : DecidablePred (· ∈ forwardNeighborhood y) := fun _ ↦ Classical.propDecidable _
      ∑ z ∈ univ.filter (· ∈ forwardNeighborhood y),
        ∑' D : ↥(skewDiagrams 2 ((outlineToConfig 2).symm x) ((outlineToConfig 2).symm z)),
          (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t)) ≠
      transitionProbMatrix 2 t (idxEquiv 2 y) (idxEquiv 2 x) := by
  classical
  let x : Config 2 := ![0, 0]
  let y : Config 2 := ![0, 1]
  let ξ := (outlineToConfig 2).symm x
  have hB_eq : minStripDiagram ξ = diagramOfHeights ![1, 1, 1] := by
    rw [eq_diagramOfHeights_diagHeight (isStripDiagram_minStripDiagram ξ)]
    congr 1; ext k; fin_cases k <;> simp [ξ, x, diagHeight_minStripDiagram]
  have hfwd (z : Config 2) : z ∈ forwardNeighborhood y := by
    rw [forwardNeighborhood_def]
    let S : Finset (Fin 3) := (if z 0 = 1 then {0} else ∅) ∪ (if z 1 = 0 then {2} else ∅)
    refine ⟨S, fun k hk ↦ ?_, ?_⟩
    · have h0z : z 0 = 0 ∨ z 0 = 1 := by omega
      have h1z : z 1 = 0 ∨ z 1 = 1 := by omega
      rcases h0z with hz0 | hz0 <;> rcases h1z with hz1 | hz1
      · have hS : S = {Fin.last 2} := by ext m; fin_cases m <;> simp [S, hz0, hz1]
        rw [hS, mem_singleton] at hk
        rw [hk, isRevMoveEnabled_last_iff (by decide : 0 < 2)]; simp [hz1]
      · have hS : S = ∅ := by ext m; fin_cases m <;> simp [S, hz0, hz1]
        rw [hS] at hk; exact absurd hk (notMem_empty _)
      · have hS : S = {0, Fin.last 2} := by ext m; fin_cases m <;> simp [S, hz0, hz1]
        rw [hS, mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · rw [isRevMoveEnabled_zero_iff (by decide : 0 < 2)]; simp [hz0]
        · rw [isRevMoveEnabled_last_iff (by decide : 0 < 2)]; simp [hz1]
      · have hS : S = {0} := by ext m; fin_cases m <;> simp [S, hz0, hz1]
        rw [hS, mem_singleton] at hk
        rw [hk, isRevMoveEnabled_zero_iff (by decide : 0 < 2)]; simp [hz0]
    · ext r; fin_cases r
      · have h0z : z 0 = 0 ∨ z 0 = 1 := by omega
        have h1z : z 1 = 0 ∨ z 1 = 1 := by omega
        rcases h0z with hz0 | hz0 <;> rcases h1z with hz1 | hz1 <;>
          simp [S, y, applyReverseMoves_def, hz0, hz1]
      · have h0z : z 0 = 0 ∨ z 0 = 1 := by omega
        have h1z : z 1 = 0 ∨ z 1 = 1 := by omega
        rcases h0z with hz0 | hz0 <;> rcases h1z with hz1 | hz1 <;>
          simp [S, y, applyReverseMoves_def, hz0, hz1]
  have hD_empty : (∅ : Diagram) ∈ skewDiagrams 2 ξ ((outlineToConfig 2).symm ![0, 0]) :=
    mem_skewDiagrams.mpr ⟨minStripDiagram ξ, isStripDiagram_minStripDiagram ξ, Subset.rfl,
      diagramOutline_minStripDiagram ξ, (by simp : (∅ : Diagram) = _ \ _)⟩
  have hnot_empty : (![0, 0] : Config 2) ∉ forwardNeighborhoodOn y (activeSiteSet 2 ∅) := by
    rw [forwardNeighborhoodOn_def]
    rintro ⟨S, hS, hy⟩
    have hSe : S = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have ha : activeSiteSet 2 ∅ = ∅ := by ext i; simp [mem_activeSiteSet]
      have hsub := (hS k hk).2; rw [ha] at hsub
      have hne : (moveSites 2 k).Nonempty := by
        fin_cases k
        · exact ⟨0, by simp [mem_moveSites]⟩
        · exact ⟨0, by simp [mem_moveSites]⟩
        · exact ⟨1, by simp [mem_moveSites]⟩
      obtain ⟨r, hr⟩ := hne; exact notMem_empty r (hsub hr)
    rw [hSe, applyReverseMoves_empty] at hy
    exact absurd (congrArg (fun f : Config 2 ↦ f 1) hy) (by decide)
  let A1 : Diagram := diagramOfHeights ![2, 1, 1]
  have hA1 : IsStripDiagram 3 A1 := isStripDiagram_iff_exists_heightProfile.mpr
    ⟨![2, 1, 1], isValidHeightProfile_iff.mpr ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩, rfl⟩
  have hA1_sub : minStripDiagram ξ ⊆ A1 := (subset_iff_diagHeight_le hA1
    (isStripDiagram_minStripDiagram ξ)).mpr fun k ↦ by
      rw [hB_eq]; fin_cases k <;> simp [A1, diagHeight_diagramOfHeights]
  have hA1_out : diagramOutline hA1 = (outlineToConfig 2).symm ![1, 0] := by
    apply (outlineToConfig 2).injective; ext i : 1; apply Fin.ext
    rw [outlineToConfig_diagramOutline_val]; fin_cases i <;> simp [A1, diagHeight_diagramOfHeights]
  have hA1_sdiff : ({(1, 1)} : Diagram) = A1 \ minStripDiagram ξ := by
    have hA1mem (r c : ℤ) : (r, c) ∈ A1 ↔ (c - r = 0 ∧ 0 ≤ r ∧ r < 2) ∨
        (c - r = 1 ∧ 0 ≤ r ∧ r < 1) ∨ (c - r = 2 ∧ 0 ≤ r ∧ r < 1) := by
      simp only [A1, mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> norm_num at hd hlt <;> omega
      · rintro (h | h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
        · exact ⟨2, h.1, h.2.1, by simp; omega⟩
    have hBmem (r c : ℤ) : (r, c) ∈ diagramOfHeights ![1, 1, 1] ↔
        (c - r = 0 ∧ 0 ≤ r ∧ r < 1) ∨ (c - r = 1 ∧ 0 ≤ r ∧ r < 1) ∨
        (c - r = 2 ∧ 0 ≤ r ∧ r < 1) := by
      simp only [mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> omega
      · rintro (h | h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
        · exact ⟨2, h.1, h.2.1, by simp; omega⟩
    rw [hB_eq]; ext ⟨r, c⟩
    rw [mem_sdiff, hA1mem, hBmem, mem_singleton, Prod.mk.injEq]
    omega
  have hD_11 : ({(1, 1)} : Diagram) ∈ skewDiagrams 2 ξ ((outlineToConfig 2).symm ![1, 0]) :=
    mem_skewDiagrams.mpr ⟨A1, hA1, hA1_sub, hA1_out, hA1_sdiff⟩
  have hnot_11 : (![1, 0] : Config 2) ∉ forwardNeighborhoodOn y (activeSiteSet 2 {(1, 1)}) := by
    rw [forwardNeighborhoodOn_def]
    rintro ⟨S, hS, hy⟩
    have ha : activeSiteSet 2 {(1, 1)} = {0} := by
      ext i; fin_cases i
      · simp [mem_activeSiteSet, cellGenLabel_def]
      · simp [mem_activeSiteSet, cellGenLabel_def]
    have hy1 := congrArg (fun f : Config 2 ↦ f 1) hy
    have hn1 : ¬ ∃ k ∈ S, (1 : Fin 2).val = k.val := fun ⟨k, hk, ek⟩ ↦ by
      have hm := (hS k hk).2 (mem_moveSites.mpr (Or.inl ek))
      rw [ha, mem_singleton] at hm; exact absurd hm (by decide)
    have hn2 : ¬ ∃ k ∈ S, (1 : Fin 2).val + 1 = k.val := fun ⟨k, hk, ek⟩ ↦ by
      have hm := (hS k hk).2 (mem_moveSites.mpr (Or.inr ek))
      rw [ha, mem_singleton] at hm; exact absurd hm (by decide)
    rw [applyReverseMoves_def] at hy1
    dsimp only at hy1
    rw [ite_eq_right hn1, ite_eq_right hn2] at hy1
    simp [y] at hy1
  have hcnt00 : revMoveCount y ![0, 0] = 1 := by
    have hf : (univ.filter fun i : Fin 2 ↦ y i = 1 ∧ (![0, 0] : Config 2) i = 0) = {1} := by
      ext i; fin_cases i <;> simp [y]
    rw [revMoveCount_def, hf, card_singleton]; simp [y]
  have hcnt10 : revMoveCount y ![1, 0] = 2 := by
    have hf : (univ.filter fun i : Fin 2 ↦ y i = 1 ∧ (![1, 0] : Config 2) i = 0) = {1} := by
      ext i; fin_cases i <;> simp [y]
    rw [revMoveCount_def, hf, card_singleton]; simp [y]
  have hstep {A : Diagram} (hA : IsStripDiagram 3 A) {v : Config 2}
      (hout : diagramOutline hA = (outlineToConfig 2).symm v) (i : Fin 2) :
      diagHeight 3 A i.castSucc - diagHeight 3 A i.succ = (v i).val := by
    rw [← outlineToConfig_diagramOutline_val hA i, hout, Equiv.apply_symm_apply]
  let term (z : Config 2) (D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm z))) : ℝ :=
    (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t)
  let rterm (z : Config 2) (D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm z))) : ℝ :=
    if z ∈ forwardNeighborhoodOn y (activeSiteSet 2 D.1) then term z D else 0
  have h01 (D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![0, 1]))) :
      term ![0, 1] D = rterm ![0, 1] D := by
    have hmem : (![0, 1] : Config 2) ∈ forwardNeighborhoodOn y (activeSiteSet 2 D.1) := by
      rw [forwardNeighborhoodOn_def]
      exact ⟨∅, fun _ hk ↦ absurd hk (notMem_empty _), (applyReverseMoves_empty 2 y).symm⟩
    simp only [rterm, hmem, ↓reduceIte]
  have h11 (D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![1, 1]))) :
      term ![1, 1] D = rterm ![1, 1] D := by
    obtain ⟨A, hA, _, hout, hDeq⟩ := mem_skewDiagrams.mp D.2
    have hv := hstep hA hout 0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Fin.val_one] at hv
    have h1_pos : 1 ≤ diagHeight 3 A 1 := (isValidHeightProfile_diagHeight hA).one_le 1
    have hc11 : (1, 1) ∈ D.1 := by
      rw [hDeq, mem_sdiff, hB_eq, eq_diagramOfHeights_diagHeight hA,
        mem_diagramOfHeights, mem_diagramOfHeights]
      refine ⟨⟨⟨0, by decide⟩, rfl, by decide, ?_⟩, fun ⟨k, hd, h0, hlt⟩ ↦ ?_⟩
      · change (1 : ℤ) < (diagHeight 3 A 0 : ℤ); omega
      · fin_cases k <;> dsimp at hd h0 hlt <;> (try norm_num at hd hlt) <;> omega
    have h0I : (0 : Fin 2) ∈ activeSiteSet 2 D.1 :=
      (mem_activeSiteSet (N := 2)).mpr ⟨(1, 1), hc11, Or.inl (by
        rw [cellGenLabel_def]; decide)⟩
    have hmem : (![1, 1] : Config 2) ∈ forwardNeighborhoodOn y (activeSiteSet 2 D.1) := by
      rw [forwardNeighborhoodOn_def]
      refine ⟨{0}, fun k hk ↦ ⟨(by
        rw [mem_singleton.mp hk, isRevMoveEnabled_zero_iff (by decide)]; rfl),
        fun r hr ↦ by
          rw [mem_singleton.mp hk] at hr
          fin_cases r <;> simp [mem_moveSites] at hr
          exact h0I⟩,
        by ext r; fin_cases r <;> simp [y, applyReverseMoves_def]⟩
    simp only [rterm, hmem, ↓reduceIte]
  let d00 : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![0, 0])) := ⟨∅, hD_empty⟩
  let d10 : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![1, 0])) := ⟨{(1, 1)}, hD_11⟩
  have h00 (D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![0, 0]))) :
      term ![0, 0] D = rterm ![0, 0] D + (if D = d00 then -1 else 0) := by
    by_cases heq : D = d00
    · subst heq
      have hnot' : (![0, 0] : Config 2) ∉ forwardNeighborhoodOn y (activeSiteSet 2 d00.1) :=
        hnot_empty
      simp only [rterm, hnot', ↓reduceIte, zero_add, term, d00, card_empty, zero_add, hcnt00,
        diagramEGF_empty]
      norm_num
    · obtain ⟨A, hA, _, hout, hDeq⟩ := mem_skewDiagrams.mp D.2
      have hne_emp : D.1 ≠ ∅ := fun h ↦ heq (Subtype.ext h)
      have h0_eq_1 : diagHeight 3 A 0 = diagHeight 3 A 1 := by
        have hv := hstep hA hout 0
        have hle := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hA)).2 0
        change diagHeight 3 A 1 ≤ diagHeight 3 A 0 ∧
          diagHeight 3 A 0 ≤ diagHeight 3 A 1 + 1 at hle
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
          Fin.val_zero] at hv
        omega
      have h1_eq_2 : diagHeight 3 A 1 = diagHeight 3 A 2 := by
        have hv := hstep hA hout 1
        have hle := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hA)).2 1
        change diagHeight 3 A 2 ≤ diagHeight 3 A 1 ∧
          diagHeight 3 A 1 ≤ diagHeight 3 A 2 + 1 at hle
        simp only [Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_one,
          Matrix.cons_val_zero, Fin.val_zero] at hv
        omega
      have h2_ge : 2 ≤ diagHeight 3 A 2 := by
        by_contra! hlt
        have h2_le : 1 ≤ diagHeight 3 A 2 := (isValidHeightProfile_diagHeight hA).one_le 2
        have h2_eq : diagHeight 3 A 2 = 1 := by omega
        have hAeq : A = minStripDiagram ξ := by
          rw [eq_diagramOfHeights_diagHeight hA, hB_eq]
          congr 1; ext k; fin_cases k <;> simp <;> omega
        exact hne_emp (by rw [hDeq, hAeq, Finset.sdiff_self])
      have hc13 : (1, 3) ∈ D.1 := by
        rw [hDeq, mem_sdiff, hB_eq, eq_diagramOfHeights_diagHeight hA,
          mem_diagramOfHeights, mem_diagramOfHeights]
        refine ⟨⟨⟨2, by decide⟩, by decide, by decide, ?_⟩, fun ⟨k, hd, h0, hlt⟩ ↦ ?_⟩
        · change (1 : ℤ) < (diagHeight 3 A 2 : ℤ); omega
        · fin_cases k <;> dsimp at hd h0 hlt <;> (try norm_num at hd hlt) <;> omega
      have h1I : (1 : Fin 2) ∈ activeSiteSet 2 D.1 := (mem_activeSiteSet (N := 2)).mpr
        ⟨(1, 3), hc13, Or.inr (by
          rw [cellGenLabel_def]; decide)⟩
      have hmem : (![0, 0] : Config 2) ∈ forwardNeighborhoodOn y (activeSiteSet 2 D.1) := by
        rw [forwardNeighborhoodOn_def]
        refine ⟨{Fin.last 2}, fun k hk ↦ ⟨(by
          rw [mem_singleton.mp hk, isRevMoveEnabled_last_iff (by decide)]; rfl),
          fun r hr ↦ by
            rw [mem_singleton.mp hk] at hr
            fin_cases r <;> simp [mem_moveSites] at hr
            exact h1I⟩,
          by ext r; fin_cases r <;> simp [y, applyReverseMoves_def]⟩
      simp only [rterm, hmem, ↓reduceIte, heq, add_zero]
  have h10 (D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![1, 0]))) :
      term ![1, 0] D = rterm ![1, 0] D + (if D = d10 then -(Real.exp (-t) - 1) else 0) := by
    by_cases heq : D = d10
    · subst heq
      have hnot' : (![1, 0] : Config 2) ∉ forwardNeighborhoodOn y (activeSiteSet 2 d10.1) :=
        hnot_11
      simp only [rterm, hnot', ↓reduceIte, zero_add, term, d10, card_singleton, hcnt10,
        diagramEGF_singleton]
      norm_num
    · obtain ⟨A, hA, _, hout, hDeq⟩ := mem_skewDiagrams.mp D.2
      have h0_eq : diagHeight 3 A 0 = diagHeight 3 A 1 + 1 := by
        have hv := hstep hA hout 0
        have hle := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hA)).2 0
        change diagHeight 3 A 1 ≤ diagHeight 3 A 0 ∧
          diagHeight 3 A 0 ≤ diagHeight 3 A 1 + 1 at hle
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
          Fin.val_one] at hv
        omega
      have h1_eq : diagHeight 3 A 1 = diagHeight 3 A 2 := by
        have hv := hstep hA hout 1
        have hle := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hA)).2 1
        change diagHeight 3 A 2 ≤ diagHeight 3 A 1 ∧
          diagHeight 3 A 1 ≤ diagHeight 3 A 2 + 1 at hle
        simp only [Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_one,
          Matrix.cons_val_zero, Fin.val_zero] at hv
        omega
      have h2_ge : 2 ≤ diagHeight 3 A 2 := by
        by_contra! hlt
        have h2_le : 1 ≤ diagHeight 3 A 2 := (isValidHeightProfile_diagHeight hA).one_le 2
        have h2_eq : diagHeight 3 A 2 = 1 := by omega
        have hAeq : A = A1 := by
          rw [eq_diagramOfHeights_diagHeight hA]
          congr 1; ext k; fin_cases k <;> simp <;> omega
        exact heq (Subtype.ext (by rw [hDeq, hAeq, ← hA1_sdiff]))
      have hc11 : (1, 1) ∈ D.1 := by
        rw [hDeq, mem_sdiff, hB_eq, eq_diagramOfHeights_diagHeight hA,
          mem_diagramOfHeights, mem_diagramOfHeights]
        refine ⟨⟨⟨0, by decide⟩, rfl, by decide, ?_⟩, fun ⟨k, hd, h0, hlt⟩ ↦ ?_⟩
        · change (1 : ℤ) < (diagHeight 3 A 0 : ℤ); omega
        · fin_cases k <;> dsimp at hd h0 hlt <;> (try norm_num at hd hlt) <;> omega
      have hc13 : (1, 3) ∈ D.1 := by
        rw [hDeq, mem_sdiff, hB_eq, eq_diagramOfHeights_diagHeight hA,
          mem_diagramOfHeights, mem_diagramOfHeights]
        refine ⟨⟨⟨2, by decide⟩, by decide, by decide, ?_⟩, fun ⟨k, hd, h0, hlt⟩ ↦ ?_⟩
        · change (1 : ℤ) < (diagHeight 3 A 2 : ℤ); omega
        · fin_cases k <;> dsimp at hd h0 hlt <;> (try norm_num at hd hlt) <;> omega
      have hI : activeSiteSet 2 D.1 = univ := by
        ext i; simp only [mem_univ, iff_true]; fin_cases i
        · exact (mem_activeSiteSet (N := 2)).mpr ⟨(1, 1), hc11, Or.inl (by
            change (cellGenLabel 2 (1, 1)).val = (0 : Fin 2).val
            rw [cellGenLabel_def]; decide)⟩
        · exact (mem_activeSiteSet (N := 2)).mpr ⟨(1, 3), hc13, Or.inr (by
            change (cellGenLabel 2 (1, 3)).val = (1 : Fin 2).val + 1
            rw [cellGenLabel_def]; decide)⟩
      have hmem : (![1, 0] : Config 2) ∈ forwardNeighborhoodOn y (activeSiteSet 2 D.1) := by
        rw [hI, forwardNeighborhoodOn_univ]; exact hfwd ![1, 0]
      simp only [rterm, hmem, ↓reduceIte, heq, add_zero]
  have hs00 : Summable (rterm ![0, 0]) :=
    summable_skewDiagrams_egf (by decide : 1 ≤ 2) x y ![0, 0] t
  have hs10 : Summable (rterm ![1, 0]) :=
    summable_skewDiagrams_egf (by decide : 1 ≤ 2) x y ![1, 0] t
  have hts00 : ∑' D, term ![0, 0] D = (∑' D, rterm ![0, 0] D) - 1 := by
    have hsp : Summable fun D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![0, 0])) ↦
        if D = d00 then (-1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {d00}) fun D hD ↦ by
        simp only [mem_singleton.not.mp hD, ↓reduceIte]
    have hsingle : (∑' D, if D = d00 then (-1 : ℝ) else 0) = -1 := by simp
    rw [tsum_congr h00, hs00.tsum_add hsp, hsingle]
    ring
  have hts10 : ∑' D, term ![1, 0] D = (∑' D, rterm ![1, 0] D) - (Real.exp (-t) - 1) := by
    have hsp : Summable fun D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm ![1, 0])) ↦
        if D = d10 then -(Real.exp (-t) - 1) else 0 :=
      summable_of_ne_finset_zero (s := {d10}) fun D hD ↦ by
        simp only [mem_singleton.not.mp hD, ↓reduceIte]
    have hsingle : (∑' D, if D = d10 then -(Real.exp (-t) - 1) else 0) = -(Real.exp (-t) - 1) := by
      simp
    rw [tsum_congr h10, hs10.tsum_add hsp, hsingle]
    ring
  have hts01 : ∑' D, term ![0, 1] D = ∑' D, rterm ![0, 1] D := tsum_congr h01
  have hts11 : ∑' D, term ![1, 1] D = ∑' D, rterm ![1, 1] D := tsum_congr h11
  have huniv_fwd : univ.filter (· ∈ forwardNeighborhood y) = univ :=
    filter_eq_self.mpr fun z _ ↦ hfwd z
  have hdiff : (∑ z ∈ univ.filter (· ∈ forwardNeighborhood y),
      ∑' D : ↥(skewDiagrams 2 ξ ((outlineToConfig 2).symm z)), term z D) =
      transitionProbMatrix 2 t (idxEquiv 2 y) (idxEquiv 2 x) - Real.exp (-t) := by
    rw [transitionProbMatrix_eq_tsum_skewDiagrams (by decide : 1 ≤ 2) x y t]
    simp_rw [huniv_fwd]
    change ∑ z : Config 2, ∑' D, term z D = (∑ z : Config 2, ∑' D, rterm z D) - Real.exp (-t)
    have hall (f : Config 2 → ℝ) :
        (∑ z : Config 2, f z) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
      let s : Finset (Config 2) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
      have hsu : (univ : Finset (Config 2)) = s := by
        ext z; simp only [s, mem_univ, mem_insert, mem_singleton, true_iff]
        have h0z : z 0 = 0 ∨ z 0 = 1 := by omega
        have h1z : z 1 = 0 ∨ z 1 = 1 := by omega
        rcases h0z with hz0 | hz0 <;> rcases h1z with hz1 | hz1
        · exact Or.inl (by ext i; fin_cases i <;> simp [hz0, hz1])
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hz0, hz1]))
        · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hz0, hz1])))
        · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [hz0, hz1])))
      rw [hsu, sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_singleton]
      ring
    rw [hall (fun z ↦ ∑' D, term z D), hall (fun z ↦ ∑' D, rterm z D),
      hts00, hts01, hts10, hts11]
    ring
  refine ⟨⟨hfwd ![0, 0], hD_empty, hnot_empty⟩, ⟨hfwd ![1, 0], hD_11, hnot_11⟩, hdiff, ?_⟩
  rw [hdiff]; intro h
  exact absurd (sub_eq_self.mp h) (Real.exp_ne_zero _)

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (w : β → ℕ) :
    ∑ b ∈ S.image f, w b ≤ ∑ a ∈ S, w (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hfa : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hfa]; omega
    · rw [Finset.sum_insert hfa]; omega

/-- Bulk-only forward neighborhood from the prose description (`0 < k < N`): excludes boundary
injection (`k = 0`) and ejection (`k = N`). -/
def bulkForwardNeighborhood {N : ℕ} (y : Config N) : Set (Config N) :=
  {z | ∃ S : Finset (Fin (N + 1)),
    (∀ k ∈ S, 0 < k.val ∧ k.val < N ∧ IsRevMoveEnabled k z) ∧ y = applyReverseMoves N S z}

/-- Boundary-exclusion counterexample (`N = 1, x = ![0], y = ![0], t = 1 / 4`): omitting
boundary jumps (`z = ![1]`) leaves `bulkForwardNeighborhood ![0] = {![0]}` and drops a strictly
negative nonzero contribution from `z = ![1]` bounded away from `0` by `-1 / 8`. -/
theorem errata_thm2_bulk_only_counterexample :
    let x : Config 1 := ![0]
    let y : Config 1 := ![0]
    let t : ℝ := 1 / 4
    (let _ : DecidablePred (· ∈ bulkForwardNeighborhood y) := fun _ ↦ Classical.propDecidable _
      ∑ z ∈ univ.filter (· ∈ bulkForwardNeighborhood y),
        ∑' D : ↥(skewDiagrams 1 ((outlineToConfig 1).symm x) ((outlineToConfig 1).symm z)),
          let _ : Decidable (z ∈ forwardNeighborhoodOn y (activeSiteSet 1 D.1)) :=
            Classical.propDecidable _
          if z ∈ forwardNeighborhoodOn y (activeSiteSet 1 D.1) then
            (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t)
          else 0) ≠ transitionProbMatrix 1 t (idxEquiv 1 y) (idxEquiv 1 x) := by
  classical
  let x : Config 1 := ![0]
  let y : Config 1 := ![0]
  let t : ℝ := 1 / 4
  let ξ := (outlineToConfig 1).symm x
  let η := (outlineToConfig 1).symm ![1]
  have hbulk : univ.filter (· ∈ bulkForwardNeighborhood y) = {y} := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [bulkForwardNeighborhood]
    refine ⟨fun ⟨S, hS, hy⟩ ↦ ?_, fun h ↦ by
      rw [h]
      exact ⟨∅, fun _ hk ↦ absurd hk (notMem_empty _), (applyReverseMoves_empty 1 y).symm⟩⟩
    have hSe : S = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have hk' := hS k hk; omega
    rw [hSe, applyReverseMoves_empty] at hy; exact hy.symm
  have hfwd_all : univ.filter (· ∈ forwardNeighborhood y) = {![0], ![1]} := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun _ ↦ ?_, ?_⟩
    · have h0 : (z 0).val = 0 ∨ (z 0).val = 1 := by omega
      rcases h0 with h | h <;> [left; right] <;>
        (funext i; fin_cases i; exact Fin.ext h)
    · rw [forwardNeighborhood_def]
      rintro (rfl | rfl)
      · exact ⟨∅, fun _ hk ↦ absurd hk (notMem_empty _), (applyReverseMoves_empty 1 _).symm⟩
      · refine ⟨{0}, fun k hk ↦ ?_, ?_⟩
        · rw [mem_singleton.mp hk, isRevMoveEnabled_zero_iff zero_lt_one]; rfl
        · ext i; fin_cases i; simp [y, applyReverseMoves_def]
  have hP := transitionProbMatrix_eq_tsum_skewDiagrams (by decide : 1 ≤ 1) x y t
  dsimp only at hP ⊢
  rw [show univ.filter (· ∈ forwardNeighborhood y) = {![0], ![1]} from by convert hfwd_all,
    sum_insert (by decide), sum_singleton] at hP
  rw [show univ.filter (· ∈ bulkForwardNeighborhood y) = {y} from by convert hbulk,
    sum_singleton]
  let gterm (D : ↥(skewDiagrams 1 ξ η)) : ℝ :=
    if (![1] : Config 1) ∈ forwardNeighborhoodOn y (activeSiteSet 1 D.1) then
      (-1 : ℝ) ^ (D.1.card + revMoveCount y ![1]) * diagramEGF D.1 (-t)
    else 0
  have hsplit : transitionProbMatrix 1 t (idxEquiv 1 y) (idxEquiv 1 x) =
      (∑' D : ↥(skewDiagrams 1 ξ ((outlineToConfig 1).symm y)),
        if y ∈ forwardNeighborhoodOn y (activeSiteSet 1 D.1) then
          (-1 : ℝ) ^ (D.1.card + revMoveCount y y) * diagramEGF D.1 (-t)
        else 0) + ∑' D, gterm D := by
    convert hP
  intro heq
  have hzero : ∑' D, gterm D = 0 := by linarith
  have hB_eq : minStripDiagram ξ = diagramOfHeights ![1, 1] := by
    rw [eq_diagramOfHeights_diagHeight (isStripDiagram_minStripDiagram ξ)]
    congr 1; ext k; fin_cases k <;> simp [ξ, x, diagHeight_minStripDiagram]
  let A0 : Diagram := diagramOfHeights ![2, 1]
  have hA0 : IsStripDiagram 2 A0 := isStripDiagram_iff_exists_heightProfile.mpr
    ⟨![2, 1], isValidHeightProfile_iff.mpr ⟨by decide, fun i ↦ by fin_cases i; decide⟩, rfl⟩
  have hA0_sub : minStripDiagram ξ ⊆ A0 := (subset_iff_diagHeight_le hA0
    (isStripDiagram_minStripDiagram ξ)).mpr fun k ↦ by
      rw [hB_eq]; fin_cases k <;> simp [A0, diagHeight_diagramOfHeights]
  have hA0_out : diagramOutline hA0 = η := by
    apply (outlineToConfig 1).injective; ext i : 1; apply Fin.ext
    rw [outlineToConfig_diagramOutline_val]; fin_cases i; simp [η, A0, diagHeight_diagramOfHeights]
  have hA0_sdiff : ({(1, 1)} : Diagram) = A0 \ minStripDiagram ξ := by
    have hA0_mem (r c : ℤ) :
        (r, c) ∈ A0 ↔ (c - r = 0 ∧ 0 ≤ r ∧ r < 2) ∨ (c - r = 1 ∧ 0 ≤ r ∧ r < 1) := by
      simp only [A0, mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> norm_num at hd hlt <;> omega
      · rintro (h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
    have hB_mem (r c : ℤ) : (r, c) ∈ diagramOfHeights ![1, 1] ↔
        (c - r = 0 ∧ 0 ≤ r ∧ r < 1) ∨ (c - r = 1 ∧ 0 ≤ r ∧ r < 1) := by
      simp only [mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> omega
      · rintro (h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
    rw [hB_eq]; ext ⟨r, c⟩
    rw [mem_sdiff, hA0_mem, hB_mem, mem_singleton, Prod.mk.injEq]
    omega
  have hD0_mem : ({(1, 1)} : Diagram) ∈ skewDiagrams 1 ξ η :=
    mem_skewDiagrams.mpr ⟨A0, hA0, hA0_sub, hA0_out, hA0_sdiff⟩
  let d0 : ↥(skewDiagrams 1 ξ η) := ⟨{(1, 1)}, hD0_mem⟩
  have hI0 : activeSiteSet 1 d0.1 = {0} := by
    ext i; fin_cases i; dsimp only [d0]
    refine ⟨fun _ ↦ mem_singleton_self _, fun _ ↦ (mem_activeSiteSet (N := 1)).mpr ?_⟩
    exact ⟨(1, 1), mem_singleton_self _, Or.inl (by rw [cellGenLabel_def]; decide)⟩
  have hf0 : (![1] : Config 1) ∈ forwardNeighborhoodOn y (activeSiteSet 1 d0.1) := by
    rw [hI0, forwardNeighborhoodOn_def]
    refine ⟨{0}, fun k hk ↦ ⟨by
      rw [mem_singleton.mp hk, isRevMoveEnabled_zero_iff zero_lt_one]; rfl,
      fun r hr ↦ by fin_cases r; simp⟩, by ext i; fin_cases i; simp [y, applyReverseMoves_def]⟩
  have hcnt01 : revMoveCount y ![1] = 1 := by
    have hf : (univ.filter fun i : Fin 1 ↦ y i = 1 ∧ (![1] : Config 1) i = 0) = ∅ :=
      filter_eq_empty_iff.mpr fun i _ h ↦ by fin_cases i; simp [y] at h
    rw [revMoveCount_def, hf, card_empty, zero_add]; simp [y]
  have hg0 : gterm d0 = Real.exp (-t) - 1 := by
    dsimp only [gterm]; rw [ite_eq_left hf0]; simp [d0, hcnt01, diagramEGF_singleton]
  have hsum_g : Summable gterm := summable_skewDiagrams_egf (by decide : 1 ≤ 1) x y ![1] t
  have hsplit_d0 := hsum_g.tsum_eq_add_tsum_ite d0
  rw [hzero, hg0] at hsplit_d0
  have hcard_ge_3 (D : ↥(skewDiagrams 1 ξ η)) (hne : D ≠ d0) : 3 ≤ D.1.card := by
    obtain ⟨A, hA, hsub, hout, hDeq⟩ := mem_skewDiagrams.mp D.2
    have h01 : diagHeight 2 A 0 = diagHeight 2 A 1 + 1 := by
      have hv := outlineToConfig_diagramOutline_val hA 0
      rw [hout] at hv
      have hle := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hA)).2 0
      simp [η] at hv; omega
    have h1_ge2 : 2 ≤ diagHeight 2 A 1 := by
      by_contra! hlt
      have h1_le : 1 ≤ diagHeight 2 A 1 := (isValidHeightProfile_diagHeight hA).one_le 1
      have h1_eq : diagHeight 2 A 1 = 1 := by omega
      have hAeq : A = A0 := by
        rw [eq_diagramOfHeights_diagHeight hA]; congr 1; ext k; fin_cases k <;> simp <;> omega
      exact hne (Subtype.ext (by rw [hDeq, hAeq, ← hA0_sdiff]))
    have hBcard : (minStripDiagram ξ).card = 2 := by
      rw [card_eq_sum_diagHeight (isStripDiagram_minStripDiagram ξ), hB_eq, Fin.sum_univ_two]
      simp [diagHeight_diagramOfHeights]
    have hAcard : A.card = diagHeight 2 A 0 + diagHeight 2 A 1 := by
      rw [card_eq_sum_diagHeight hA, Fin.sum_univ_two]
    have hs := card_sdiff_add_card_eq_card hsub
    rw [← hDeq, hBcard, hAcard] at hs; omega
  let B := minStripDiagram ξ
  let u (n : ℕ) (D : ↥(skewDiagrams 1 ξ η)) : ℝ :=
    if D = d0 then 0
    else (multisetTableauCount D.1 n : ℝ) * (1 / 4 : ℝ) ^ n / (n.factorial : ℝ)
  have hu_nonneg (n : ℕ) (D : ↥(skewDiagrams 1 ξ η)) : 0 ≤ u n D := by
    dsimp only [u]; split_ifs <;> positivity
  let F (n : ℕ) : Finset ↥(skewDiagrams 1 ξ η) :=
    ((boxDiagrams 1 x n).image (· \ B)).subtype (· ∈ skewDiagrams 1 ξ η)
  have hu_zero (n : ℕ) (D : ↥(skewDiagrams 1 ξ η)) (hD : D ∉ F n) : u n D = 0 := by
    by_cases hne : D = d0
    · simp [u, hne]
    · by_contra hnz
      have hcnt : multisetTableauCount D.1 n ≠ 0 := by
        intro hc0; apply hnz; simp [u, hne, hc0]
      have hle : D.1.card ≤ n := by
        by_contra! hlt
        exact hcnt (multisetTableauCount_eq_zero_of_lt hlt)
      obtain ⟨A, hA, hsub, _, hDeq⟩ := mem_skewDiagrams.mp D.2
      have hAbox : A ∈ boxDiagrams 1 x n := mem_boxDiagrams.mpr ⟨hA, hsub, hDeq ▸ hle⟩
      exact hD (mem_subtype.mpr (mem_image.mpr ⟨A, hAbox, hDeq.symm⟩))
  have hsu_n (n : ℕ) : Summable (u n) :=
    summable_of_ne_finset_zero (s := F n) (hu_zero n)
  let bound (n : ℕ) : ℝ := if n < 3 then 0 else ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ))
  have hbound_sum : Summable bound :=
    (Real.summable_pow_div_factorial (1 / 2 : ℝ)).of_nonneg_of_le
      (fun n ↦ by dsimp only [bound]; split_ifs <;> positivity)
      (fun n ↦ by dsimp only [bound]; split_ifs <;> [positivity; exact le_rfl])
  have hrow (n : ℕ) : (∑' D : ↥(skewDiagrams 1 ξ η), u n D) ≤ bound n := by
    by_cases hn : n < 3
    · simp only [bound, hn, ↓reduceIte]
      have hu0 : u n = fun _ ↦ 0 := funext fun D ↦ by
        by_cases hne : D = d0
        · simp [u, hne]
        · have hc3 := hcard_ge_3 D hne
          simp [u, hne, multisetTableauCount_eq_zero_of_lt (by omega : n < D.1.card)]
      rw [hu0, tsum_zero]
    · simp only [bound, hn, ↓reduceIte]
      rw [tsum_eq_sum (s := F n) (hu_zero n)]
      calc
        ∑ D ∈ F n, u n D
          ≤ ∑ D ∈ F n, (multisetTableauCount D.1 n : ℝ) * (1 / 4 : ℝ) ^ n / (n.factorial : ℝ) :=
            sum_le_sum fun D _ ↦ by dsimp only [u]; split_ifs <;> [positivity; exact le_rfl]
        _ = ((∑ D ∈ F n, multisetTableauCount D.1 n : ℕ) : ℝ) *
              (1 / 4 : ℝ) ^ n / (n.factorial : ℝ) := by
            simp_rw [mul_div_assoc, ← sum_mul, Nat.cast_sum]
        _ ≤ (((1 + 1 : ℕ) ^ n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n / (n.factorial : ℝ) := by
            gcongr
            calc
              ∑ D ∈ F n, multisetTableauCount D.1 n
                = ∑ S ∈ (F n).map ⟨Subtype.val, Subtype.val_injective⟩,
                    multisetTableauCount S n :=
                    (Finset.sum_map (F n) ⟨Subtype.val, Subtype.val_injective⟩
                      (fun S ↦ multisetTableauCount S n)).symm
              _ ≤ ∑ S ∈ (boxDiagrams 1 x n).image (· \ B), multisetTableauCount S n :=
                  sum_le_sum_of_subset fun S hS ↦ by
                    obtain ⟨D, hD, rfl⟩ := mem_map.mp hS
                    exact mem_subtype.mp hD
              _ ≤ ∑ A ∈ boxDiagrams 1 x n, multisetTableauCount (A \ B) n :=
                  sum_image_le_sum _ _ _
              _ ≤ (1 + 1) ^ n := sum_boxDiagrams_multisetTableauCount_le_pow (by decide : 1 ≤ 1) x n
        _ = (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
            push_cast; rw [← mul_pow]; norm_num
  have hsu_prod : Summable (Function.uncurry u) := by
    change Summable fun q : ℕ × _ ↦ u q.1 q.2
    rw [summable_prod_of_nonneg fun q ↦ hu_nonneg q.1 q.2]
    exact ⟨hsu_n, Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg (hu_nonneg n)) hrow hbound_sum⟩
  have hsu_D (D : ↥(skewDiagrams 1 ξ η)) : Summable fun n : ℕ ↦ u n D :=
    (hsu_prod.prod_symm).prod_factor D
  have hsu_sumD : Summable fun D : ↥(skewDiagrams 1 ξ η) ↦ ∑' n : ℕ, u n D :=
    (hsu_prod.prod_symm).prod
  have hcomm_u : (∑' n : ℕ, ∑' D : ↥(skewDiagrams 1 ξ η), u n D) =
      ∑' D : ↥(skewDiagrams 1 ξ η), ∑' n : ℕ, u n D :=
    (Summable.tsum_comm' (f := u) hsu_prod hsu_n hsu_D).symm
  have hnorm_le (D : ↥(skewDiagrams 1 ξ η)) :
      ‖if D = d0 then 0 else gterm D‖ ≤ ∑' n : ℕ, u n D := by
    by_cases hne : D = d0
    · simp only [hne, ↓reduceIte, norm_zero]
      exact tsum_nonneg fun n ↦ hu_nonneg n d0
    · simp only [hne, ↓reduceIte]
      dsimp only [gterm]
      split_ifs with hmem
      · rw [diagramEGF_eq_tsum, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hcongr (n : ℕ) :
            ‖(multisetTableauCount D.1 n : ℝ) * (-t) ^ n / (n.factorial : ℝ)‖ = u n D := by
          simp only [u, hne, ↓reduceIte, norm_div, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs,
            show |t| = (1 / 4 : ℝ) by norm_num [t]]
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        refine (norm_tsum_le_tsum_norm ((hsu_D D).congr fun n ↦ (hcongr n).symm)).trans ?_
        exact le_of_eq (tsum_congr hcongr)
      · rw [norm_zero]; exact tsum_nonneg fun n ↦ hu_nonneg n D
  have hsn_tail : Summable fun D : ↥(skewDiagrams 1 ξ η) ↦ ‖if D = d0 then 0 else gterm D‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsu_sumD
  have htail_le : |∑' D : ↥(skewDiagrams 1 ξ η), if D = d0 then 0 else gterm D| ≤
      ∑' n : ℕ, bound n := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsn_tail).trans ?_
    refine (hsn_tail.tsum_le_tsum hnorm_le hsu_sumD).trans ?_
    rw [← hcomm_u]
    exact (hsu_prod.prod).tsum_le_tsum hrow hbound_sum
  have hexp_half_sum :
      (∑' n : ℕ, bound n) = Real.exp (1 / 2 : ℝ) - 13 / 8 := by
    have h1 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / (n.factorial : ℝ))
        (Real.exp (1 / 2 : ℝ)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (1 / 2 : ℝ)).hasSum
    have h2 : HasSum (fun n : ℕ ↦ if n < 3 then (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) else 0)
        (13 / 8 : ℝ) := by
      have hsum : HasSum (fun n : ℕ ↦ ∑ k ∈ range 3,
          if n = k then (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) else 0)
          (∑ k ∈ range 3, (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) :=
        hasSum_sum fun k _ ↦ hasSum_ite_eq k ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ))
      have hfin : (∑ n ∈ range 3, (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) = 13 / 8 := by
        simp [Finset.sum_range_succ]; norm_num
      have hfun : (fun n : ℕ ↦ ∑ k ∈ range 3,
          if n = k then (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) else 0) =
          fun n : ℕ ↦ if n < 3 then (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) else 0 := by
        ext n
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rcases Nat.lt_or_ge n 3 with hn | hn
        · interval_cases n <;> simp
        · rw [ite_eq_right_iff.mpr (by intro h; omega),
            ite_eq_right_iff.mpr (by intro h; omega),
            ite_eq_right_iff.mpr (by intro h; omega),
            ite_eq_right_iff.mpr (by intro h; omega)]
          norm_num
      rwa [hfun, hfin] at hsum
    have hsub := h1.sub h2
    have hcongr : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) -
        if n < 3 then (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) else 0) =
        fun n : ℕ ↦ bound n := by
      ext n; dsimp only [bound]; split_ifs <;> ring
    rw [hcongr] at hsub
    exact hsub.tsum_eq
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
    have hexp1 : Real.exp (1 : ℝ) < (17 / 10 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hexp_neg_lt : Real.exp (-t) - 1 < -1 / 5 := by
    have h14 : (5 / 4 : ℝ) < Real.exp t := by
      have h := Real.add_one_lt_exp (show t ≠ 0 by simp [t])
      calc (5 / 4 : ℝ) = t + 1 := by norm_num [t]
        _ < Real.exp t := h
    have hinv : Real.exp (-t) < 4 / 5 := by
      rw [Real.exp_neg]
      have : (Real.exp t)⁻¹ < (5 / 4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h14
      linarith
    linarith
  have htail_lt : |∑' D : ↥(skewDiagrams 1 ξ η), if D = d0 then 0 else gterm D| < 3 / 40 := by
    rw [hexp_half_sum] at htail_le
    linarith
  have habs := abs_lt.mp htail_lt
  linarith

/-- Non-finiteness and divergence counterexample (`N = 1, x = ![0], y = ![1]`): `rawSkewDiagrams`
contains infinitely many diagonal translates `translateDiagram (m, m) {(1, 1)}` (`m : ℕ`) with
identical cardinality and EGF, making the literal raw-diagram series non-summable for `t ≠ 0`. -/
theorem errata_rawSkewDiagrams_infinite (t : ℝ) (ht : t ≠ 0) :
    let ξ := (outlineToConfig 1).symm ![0]
    let η := (outlineToConfig 1).symm ![1]
    {D ∈ rawSkewDiagrams 1 ξ η | D.Nonempty}.Infinite ∧
    ¬ Summable fun D : ↥(rawSkewDiagrams 1 ξ η) ↦
      (-1 : ℝ) ^ (D.1.card + revMoveCount (![1] : Config 1) ![1]) * diagramEGF D.1 (-t) := by
  let ξ := (outlineToConfig 1).symm ![0]
  let η := (outlineToConfig 1).symm ![1]
  have hB_eq : minStripDiagram ξ = diagramOfHeights ![1, 1] := by
    rw [eq_diagramOfHeights_diagHeight (isStripDiagram_minStripDiagram ξ)]
    congr 1; ext k; fin_cases k <;> simp [ξ, diagHeight_minStripDiagram]
  let A0 : Diagram := diagramOfHeights ![2, 1]
  have hA0 : IsStripDiagram 2 A0 := isStripDiagram_iff_exists_heightProfile.mpr
    ⟨![2, 1], isValidHeightProfile_iff.mpr ⟨by decide, fun i ↦ by fin_cases i; decide⟩, rfl⟩
  have hA0_sub : minStripDiagram ξ ⊆ A0 := (subset_iff_diagHeight_le hA0
    (isStripDiagram_minStripDiagram ξ)).mpr fun k ↦ by
      rw [hB_eq]; fin_cases k <;> simp [A0, diagHeight_diagramOfHeights]
  have hA0_out : diagramOutline hA0 = η := by
    apply (outlineToConfig 1).injective; ext i : 1; apply Fin.ext
    rw [outlineToConfig_diagramOutline_val]; fin_cases i; simp [η, A0, diagHeight_diagramOfHeights]
  have hA0_sdiff : ({(1, 1)} : Diagram) = A0 \ minStripDiagram ξ := by
    have hA0_mem (r c : ℤ) :
        (r, c) ∈ A0 ↔ (c - r = 0 ∧ 0 ≤ r ∧ r < 2) ∨ (c - r = 1 ∧ 0 ≤ r ∧ r < 1) := by
      simp only [A0, mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> omega
      · rintro (h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
    have hB_mem (r c : ℤ) : (r, c) ∈ diagramOfHeights ![1, 1] ↔
        (c - r = 0 ∧ 0 ≤ r ∧ r < 1) ∨ (c - r = 1 ∧ 0 ≤ r ∧ r < 1) := by
      simp only [mem_diagramOfHeights]
      constructor
      · rintro ⟨k, hd, h0, hlt⟩
        fin_cases k <;> dsimp at hd hlt <;> omega
      · rintro (h | h)
        · exact ⟨0, h.1, h.2.1, by simp; omega⟩
        · exact ⟨1, h.1, h.2.1, by simp; omega⟩
    rw [hB_eq]; ext ⟨r, c⟩
    rw [mem_sdiff, hA0_mem, hB_mem, mem_singleton, Prod.mk.injEq]
    omega
  have hD0_skew : ({(1, 1)} : Diagram) ∈ skewDiagrams 1 ξ η :=
    mem_skewDiagrams.mpr ⟨A0, hA0, hA0_sub, hA0_out, hA0_sdiff⟩
  let seq (m : ℕ) : Diagram := translateDiagram ((m : ℤ), (m : ℤ)) {(1, 1)}
  have hseq_raw (m : ℕ) : seq m ∈ rawSkewDiagrams 1 ξ η :=
    mem_rawSkewDiagrams_iff_exists_skewDiagrams.mpr ⟨{(1, 1)}, hD0_skew, m, rfl⟩
  have hseq_ne (m : ℕ) : (seq m).Nonempty := ⟨(1 + (m : ℤ), 1 + (m : ℤ)),
    mem_translateDiagram.mpr (by simp)⟩
  have hseq_inj : Function.Injective seq := fun m₁ m₂ heq ↦ by
    have hm : (1 + (m₁ : ℤ), 1 + (m₁ : ℤ)) ∈ seq m₁ := mem_translateDiagram.mpr (by simp)
    rw [heq, mem_translateDiagram, mem_singleton, Prod.mk.injEq] at hm
    simp only [Prod.fst_sub] at hm
    exact Nat.cast_injective (R := ℤ) (by linarith : (m₁ : ℤ) = (m₂ : ℤ))
  refine ⟨Set.infinite_of_injective_forall_mem hseq_inj fun m ↦ ⟨hseq_raw m, hseq_ne m⟩, ?_⟩
  intro hsum
  let g : ℕ → ↥(rawSkewDiagrams 1 ξ η) := fun m ↦ ⟨seq m, hseq_raw m⟩
  have hg_inj : Function.Injective g := fun m₁ m₂ h ↦ hseq_inj (congrArg Subtype.val h)
  have hconst : Summable fun m : ℕ ↦ -(Real.exp (-t) - 1) := by
    refine (hsum.comp_injective hg_inj).congr fun m ↦ ?_
    have hEGF : diagramEGF (seq m) (-t) = Real.exp (-t) - 1 := by
      have hcnt (n : ℕ) : multisetTableauCount (seq m) n = multisetTableauCount {(1, 1)} n :=
        multisetTableauCount_eq_of_orderIso ⟨⟨fun p ↦ ⟨p.1 - ((m : ℤ), (m : ℤ)),
          mem_translateDiagram.mp p.2⟩, fun p ↦ ⟨p.1 + ((m : ℤ), (m : ℤ)),
          mem_translateDiagram.mpr (by simp [p.2])⟩, fun _ ↦ Subtype.ext (by simp),
          fun _ ↦ Subtype.ext (by simp)⟩, fun {p q} ↦ by
            change p.1 - ((m : ℤ), (m : ℤ)) ≤ q.1 - ((m : ℤ), (m : ℤ)) ↔ p.1 ≤ q.1
            simp only [Prod.le_def, Prod.fst_sub, Prod.snd_sub]; omega⟩ n
      rw [diagramEGF_eq_tsum]
      simp_rw [hcnt, ← diagramEGF_eq_tsum, diagramEGF_singleton]
    have hcard : (seq m).card = 1 := by simp [seq, card_translateDiagram]
    simp only [Function.comp_def, g, hcard, revMoveCount_self, add_zero, pow_one, hEGF]
    ring
  have hlim := hconst.tendsto_atTop_zero
  have hzero : -(Real.exp (-t) - 1) = 0 := tendsto_const_nhds_iff.mp hlim
  have hexp : Real.exp (-t) = 1 := by linarith
  exact ht (by linarith [Real.exp_injective (hexp.trans Real.exp_zero.symm)])

private def shiftedDeltaDiagram : Diagram :=
  ({1, 2} : Finset ℤ).biUnion fun j ↦ translateDiagram (j, -j) (baseRow 2)

private lemma mem_shiftedDeltaDiagram (p : ℤ × ℤ) :
    p ∈ shiftedDeltaDiagram ↔ p = (1, -1) ∨ p = (1, 0) ∨ p = (2, -2) ∨ p = (2, -1) := by
  simp only [shiftedDeltaDiagram, mem_biUnion, mem_insert, mem_singleton, mem_translateDiagram,
    mem_baseRow, Prod.fst_sub, Prod.snd_sub]
  constructor
  · rcases p with ⟨r, c⟩; simp only [Prod.mk.injEq]; rintro ⟨j, rfl | rfl, h⟩ <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨2, Or.inr rfl, by simp⟩
    · exact ⟨2, Or.inr rfl, by simp⟩

private lemma card_shiftedDeltaDiagram : shiftedDeltaDiagram.card = 4 := by
  have heq : shiftedDeltaDiagram = {(1, -1), (1, 0), (2, -2), (2, -1)} := by
    ext p; simp [mem_shiftedDeltaDiagram]
  rw [heq]; decide

private def shiftedDeltaPos (k : Fin 5) (p : ℤ × ℤ) : Fin 4 :=
  let v : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    (![(0, 1, 2, 3), (0, 1, 3, 2), (1, 0, 2, 3), (1, 0, 3, 2), (2, 0, 1, 3)] :
      Fin 5 → Fin 4 × Fin 4 × Fin 4 × Fin 4) k
  if p = (2, -2) then v.1 else if p = (1, -1) then v.2.1
  else if p = (1, 0) then v.2.2.1 else v.2.2.2

private def shiftedDeltaSYTEquiv : Fin 5 ≃ SYT shiftedDeltaDiagram where
  toFun k :=
    let vals : Fin 5 → Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
      ![(0, 1, 2, 3), (0, 1, 3, 2), (1, 0, 2, 3), (1, 0, 3, 2), (2, 0, 1, 3)]
    let v := vals k
    have hc : shiftedDeltaDiagram.card = 4 := card_shiftedDeltaDiagram
    let invF : Fin 4 → ↥shiftedDeltaDiagram := fun r ↦
      if r = v.1 then ⟨(2, -2), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
      else if r = v.2.1 then ⟨(1, -1), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
      else if r = v.2.2.1 then ⟨(1, 0), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
      else ⟨(2, -1), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
    ⟨⟨fun p ↦ finCongr hc.symm (shiftedDeltaPos k p.1), fun i ↦ invF (finCongr hc i),
      fun ⟨p, hp⟩ ↦ by
        rcases (mem_shiftedDeltaDiagram p).mp hp with rfl | rfl | rfl | rfl <;>
          (fin_cases k <;> rfl),
      fun ⟨i, hi⟩ ↦ by
        apply Fin.ext
        have hi4 : i < 4 := hc ▸ hi
        interval_cases i <;> fin_cases k <;> rfl⟩,
      fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
        replace hab : a ≤ b := hab
        have ha' : a = (1, -1) ∨ a = (1, 0) ∨ a = (2, -2) ∨ a = (2, -1) :=
          (mem_shiftedDeltaDiagram a).mp ha
        have hb' : b = (1, -1) ∨ b = (1, 0) ∨ b = (2, -2) ∨ b = (2, -1) :=
          (mem_shiftedDeltaDiagram b).mp hb
        change (shiftedDeltaPos k a).val ≤ (shiftedDeltaPos k b).val
        clear ha hb
        rcases ha' with rfl | rfl | rfl | rfl <;>
          rcases hb' with rfl | rfl | rfl | rfl <;>
          (fin_cases k <;> first | exact absurd hab (by decide) | decide)⟩
  invFun T :=
    have hc : shiftedDeltaDiagram.card = 4 := card_shiftedDeltaDiagram
    let a : Fin 4 := finCongr hc (T.1 ⟨(2, -2), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩)
    let c : Fin 4 := finCongr hc (T.1 ⟨(1, 0), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩)
    if a = 0 then if c = 2 then 0 else 1
    else if a = 1 then if c = 2 then 2 else 3 else 4
  left_inv k := by fin_cases k <;> rfl
  right_inv T := by
    apply Subtype.ext; apply Equiv.ext; intro ⟨p, hp⟩
    have hc : shiftedDeltaDiagram.card = 4 := card_shiftedDeltaDiagram
    let pA : ↥shiftedDeltaDiagram := ⟨(2, -2), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
    let pB : ↥shiftedDeltaDiagram := ⟨(1, -1), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
    let pC : ↥shiftedDeltaDiagram := ⟨(1, 0), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
    let pD : ↥shiftedDeltaDiagram := ⟨(2, -1), (mem_shiftedDeltaDiagram _).mpr (by decide)⟩
    let a : Fin 4 := finCongr hc (T.1 pA)
    let b : Fin 4 := finCongr hc (T.1 pB)
    let c : Fin 4 := finCongr hc (T.1 pC)
    let d : Fin 4 := finCongr hc (T.1 pD)
    have hbc : b.val < c.val := lt_of_le_of_ne
      (T.2 (Subtype.mk_le_mk.mpr (by decide : ((1 : ℤ), (-1 : ℤ)) ≤ (1, 0))))
      (Fin.val_ne_of_ne ((finCongr hc).injective.ne (T.1.injective.ne (by decide))))
    have hbd : b.val < d.val := lt_of_le_of_ne
      (T.2 (Subtype.mk_le_mk.mpr (by decide : ((1 : ℤ), (-1 : ℤ)) ≤ (2, -1))))
      (Fin.val_ne_of_ne ((finCongr hc).injective.ne (T.1.injective.ne (by decide))))
    have had : a.val < d.val := lt_of_le_of_ne
      (T.2 (Subtype.mk_le_mk.mpr (by decide : ((2 : ℤ), (-2 : ℤ)) ≤ (2, -1))))
      (Fin.val_ne_of_ne ((finCongr hc).injective.ne (T.1.injective.ne (by decide))))
    have hne_fn {u v : ↥shiftedDeltaDiagram} (huv : u ≠ v) :
        (finCongr hc (T.1 u)).val ≠ (finCongr hc (T.1 v)).val := fun h ↦
      huv (T.1.injective ((finCongr hc).injective (Fin.ext h)))
    have hab : a.val ≠ b.val := hne_fn (by decide)
    have hac : a.val ≠ c.val := hne_fn (by decide)
    have hcd : c.val ≠ d.val := hne_fn (by decide)
    have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
    have hcases : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
        (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2) ∨
        (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 3) ∨
        (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2) ∨
        (a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 3) := by
      have ha_cases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      rcases ha_cases with ha0 | ha1 | ha2
      · have hb1 : b.val = 1 := by omega
        rcases (by omega : (c.val = 2 ∧ d.val = 3) ∨ (c.val = 3 ∧ d.val = 2)) with
          ⟨hc2, hd3⟩ | ⟨hc3, hd2⟩
        · exact Or.inl ⟨Fin.ext ha0, Fin.ext hb1, Fin.ext hc2, Fin.ext hd3⟩
        · exact Or.inr (Or.inl ⟨Fin.ext ha0, Fin.ext hb1, Fin.ext hc3, Fin.ext hd2⟩)
      · have hb0 : b.val = 0 := by omega
        rcases (by omega : (c.val = 2 ∧ d.val = 3) ∨ (c.val = 3 ∧ d.val = 2)) with
          ⟨hc2, hd3⟩ | ⟨hc3, hd2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext ha1, Fin.ext hb0, Fin.ext hc2, Fin.ext hd3⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Fin.ext ha1, Fin.ext hb0, Fin.ext hc3, Fin.ext hd2⟩)))
      · have hrest : b.val = 0 ∧ c.val = 1 ∧ d.val = 3 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨Fin.ext ha2, Fin.ext hrest.1, Fin.ext hrest.2.1, Fin.ext hrest.2.2⟩)))
    have hT_eq {u : ↥shiftedDeltaDiagram} {x : Fin 4} (hx : finCongr hc (T.1 u) = x) :
        T.1 u = finCongr hc.symm x := by
      rw [← hx]; simp
    rcases hcases with ⟨ha, hb, hcv, hd⟩ | ⟨ha, hb, hcv, hd⟩ | ⟨ha, hb, hcv, hd⟩ |
        ⟨ha, hb, hcv, hd⟩ | ⟨ha, hb, hcv, hd⟩
    · have hk0 : (if a = 0 then if c = 2 then (0 : Fin 5) else 1
          else if a = 1 then if c = 2 then 2 else 3 else 4) = 0 := by simp [ha, hcv]
      change finCongr hc.symm (shiftedDeltaPos (if a = 0 then if c = 2 then 0 else 1
        else if a = 1 then if c = 2 then 2 else 3 else 4) p) = T.1 ⟨p, hp⟩
      rw [hk0]
      rcases (mem_shiftedDeltaDiagram p).mp hp with rfl | rfl | rfl | rfl <;>
        [exact (hT_eq hb).symm; exact (hT_eq hcv).symm; exact (hT_eq ha).symm;
         exact (hT_eq hd).symm]
    · have hk1 : (if a = 0 then if c = 2 then (0 : Fin 5) else 1
          else if a = 1 then if c = 2 then 2 else 3 else 4) = 1 := by simp [ha, hcv]
      change finCongr hc.symm (shiftedDeltaPos (if a = 0 then if c = 2 then 0 else 1
        else if a = 1 then if c = 2 then 2 else 3 else 4) p) = T.1 ⟨p, hp⟩
      rw [hk1]
      rcases (mem_shiftedDeltaDiagram p).mp hp with rfl | rfl | rfl | rfl <;>
        [exact (hT_eq hb).symm; exact (hT_eq hcv).symm; exact (hT_eq ha).symm;
         exact (hT_eq hd).symm]
    · have hk2 : (if a = 0 then if c = 2 then (0 : Fin 5) else 1
          else if a = 1 then if c = 2 then 2 else 3 else 4) = 2 := by simp [ha, hcv]
      change finCongr hc.symm (shiftedDeltaPos (if a = 0 then if c = 2 then 0 else 1
        else if a = 1 then if c = 2 then 2 else 3 else 4) p) = T.1 ⟨p, hp⟩
      rw [hk2]
      rcases (mem_shiftedDeltaDiagram p).mp hp with rfl | rfl | rfl | rfl <;>
        [exact (hT_eq hb).symm; exact (hT_eq hcv).symm; exact (hT_eq ha).symm;
         exact (hT_eq hd).symm]
    · have hk3 : (if a = 0 then if c = 2 then (0 : Fin 5) else 1
          else if a = 1 then if c = 2 then 2 else 3 else 4) = 3 := by simp [ha, hcv]
      change finCongr hc.symm (shiftedDeltaPos (if a = 0 then if c = 2 then 0 else 1
        else if a = 1 then if c = 2 then 2 else 3 else 4) p) = T.1 ⟨p, hp⟩
      rw [hk3]
      rcases (mem_shiftedDeltaDiagram p).mp hp with rfl | rfl | rfl | rfl <;>
        [exact (hT_eq hb).symm; exact (hT_eq hcv).symm; exact (hT_eq ha).symm;
         exact (hT_eq hd).symm]
    · have hk4 : (if a = 0 then if c = 2 then (0 : Fin 5) else 1
          else if a = 1 then if c = 2 then 2 else 3 else 4) = 4 := by simp [ha]
      change finCongr hc.symm (shiftedDeltaPos (if a = 0 then if c = 2 then 0 else 1
        else if a = 1 then if c = 2 then 2 else 3 else 4) p) = T.1 ⟨p, hp⟩
      rw [hk4]
      rcases (mem_shiftedDeltaDiagram p).mp hp with rfl | rfl | rfl | rfl <;>
        [exact (hT_eq hb).symm; exact (hT_eq hcv).symm; exact (hT_eq ha).symm;
         exact (hT_eq hd).symm]

/-- Counterexample for $\Delta = (1, -1)$ in the shifted-strip formula:
`S = \bigcup_{j \in \{1, 2\}} (j \cdot (1, -1) + \mathrm{baseRow}\,2)` leaves `infiniteStrip 2`
and has `sytCount S = 5 ≠ 1 = sytCount (shiftedStrip 2 2)`. -/
theorem errata_shiftedStrip_delta_counterexample :
    let S : Diagram := ({1, 2} : Finset ℤ).biUnion fun j ↦ translateDiagram (j, -j) (baseRow 2)
    ¬ (↑S ⊆ infiniteStrip 2) ∧ sytCount S = 5 ∧ sytCount (shiftedStrip 2 2) = 1 ∧
      sytCount S ≠ sytCount (shiftedStrip 2 2) := by
  change ¬ (↑shiftedDeltaDiagram ⊆ infiniteStrip 2) ∧ sytCount shiftedDeltaDiagram = 5 ∧
    sytCount (shiftedStrip 2 2) = 1 ∧ sytCount shiftedDeltaDiagram ≠ sytCount (shiftedStrip 2 2)
  have hnot : ¬ (↑shiftedDeltaDiagram ⊆ infiniteStrip 2) := fun h ↦ by
    have hm : ((1 : ℤ), (-1 : ℤ)) ∈ (↑shiftedDeltaDiagram : Set (ℤ × ℤ)) :=
      (mem_shiftedDeltaDiagram _).mpr (Or.inl rfl)
    have hs := mem_infiniteStrip.mp (h hm)
    omega
  have hs5 : sytCount shiftedDeltaDiagram = 5 := by
    rw [sytCount_def, ← Nat.card_congr shiftedDeltaSYTEquiv]; simp
  have hs1 : sytCount (shiftedStrip 2 2) = 1 := by
    have hc : (shiftedStrip 2 2).card = 4 := by simp
    have hm00 : (0, 0) ∈ shiftedStrip 2 2 := mem_shiftedStrip.mpr (by omega)
    have hm01 : (0, 1) ∈ shiftedStrip 2 2 := mem_shiftedStrip.mpr (by omega)
    have hm11 : (1, 1) ∈ shiftedStrip 2 2 := mem_shiftedStrip.mpr (by omega)
    have hm12 : (1, 2) ∈ shiftedStrip 2 2 := mem_shiftedStrip.mpr (by omega)
    let e0Pos : ℤ × ℤ → Fin 4 := fun p ↦
      if p = (0, 0) then 0 else if p = (0, 1) then 1 else if p = (1, 1) then 2 else 3
    let e0 : ↥(shiftedStrip 2 2) ≃ Fin 4 :=
      { toFun := fun p ↦ e0Pos p.1
        invFun := ![⟨(0, 0), hm00⟩, ⟨(0, 1), hm01⟩, ⟨(1, 1), hm11⟩, ⟨(1, 2), hm12⟩]
        left_inv := fun ⟨p, hp⟩ ↦ by
          simp only [mem_shiftedStrip] at hp
          have : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (1, 2) := by
            rcases p with ⟨r, c⟩; simp only [Prod.mk.injEq]; dsimp at hp; omega
          rcases this with rfl | rfl | rfl | rfl <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let T0 : SYT (shiftedStrip 2 2) := ⟨e0.trans (finCongr hc.symm), fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
      replace hab : a ≤ b := hab
      simp only [mem_shiftedStrip] at ha hb
      have ha' : a = (0, 0) ∨ a = (0, 1) ∨ a = (1, 1) ∨ a = (1, 2) := by
        rcases a with ⟨r, c⟩; simp only [Prod.mk.injEq]; dsimp at ha; omega
      have hb' : b = (0, 0) ∨ b = (0, 1) ∨ b = (1, 1) ∨ b = (1, 2) := by
        rcases b with ⟨r, c⟩; simp only [Prod.mk.injEq]; dsimp at hb; omega
      change (e0Pos a).val ≤ (e0Pos b).val
      clear ha hb
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
        first | exact absurd hab (by decide) | decide⟩
    have uniq : Unique (SYT (shiftedStrip 2 2)) := ⟨⟨T0⟩, fun T ↦ by
      apply Subtype.ext; apply Equiv.ext; intro ⟨p, hp⟩
      have h00 : (T.1 ⟨(0, 0), hm00⟩).val < (T.1 ⟨(0, 1), hm01⟩).val :=
        lt_of_le_of_ne (T.2 (Subtype.mk_le_mk.mpr (by decide : ((0 : ℤ), (0 : ℤ)) ≤ (0, 1))))
          (Fin.val_ne_of_ne (T.1.injective.ne (fun h ↦ by simp at h)))
      have h01 : (T.1 ⟨(0, 1), hm01⟩).val < (T.1 ⟨(1, 1), hm11⟩).val :=
        lt_of_le_of_ne (T.2 (Subtype.mk_le_mk.mpr (by decide : ((0 : ℤ), (1 : ℤ)) ≤ (1, 1))))
          (Fin.val_ne_of_ne (T.1.injective.ne (fun h ↦ by simp at h)))
      have h11 : (T.1 ⟨(1, 1), hm11⟩).val < (T.1 ⟨(1, 2), hm12⟩).val :=
        lt_of_le_of_ne (T.2 (Subtype.mk_le_mk.mpr (by decide : ((1 : ℤ), (1 : ℤ)) ≤ (1, 2))))
          (Fin.val_ne_of_ne (T.1.injective.ne (fun h ↦ by simp at h)))
      have hlt3 := (T.1 ⟨(1, 2), hm12⟩).isLt
      simp only [mem_shiftedStrip] at hp
      have hp' : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (1, 2) := by
        rcases p with ⟨r, c⟩; simp only [Prod.mk.injEq]; dsimp at hp; omega
      rcases hp' with rfl | rfl | rfl | rfl <;>
        (apply Fin.ext; change (T.1 _).val = (T0.1 _).val
         simp only [T0, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.coe_fn_mk, e0, e0Pos,
           Prod.mk.injEq, and_self, ↓reduceIte]
         norm_num
         omega)⟩
    rw [sytCount_def]; simp
  exact ⟨hnot, hs5, hs1, by rw [hs5, hs1]; norm_num⟩

/-- Boundary exponent witness (`m = 0`): `siteGen 1 (fun _ ↦ 1) 0 ^ 0 = 1` is not a scalar
multiple of `siteGen 1 (fun _ ↦ 1) 0`, confirming `1 ≤ m` is required in `siteGen_pow`. -/
theorem siteGen_pow_zero_ne :
    ∀ c : ℝ, siteGen 1 (fun _ ↦ 1) 0 ^ 0 ≠ c • siteGen 1 (fun _ ↦ 1) 0 := fun c h ↦ by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
    M (idxEquiv 1 ![1]) (idxEquiv 1 ![1])) h
  have hnot_step : ¬ IsTASEPStep (0 : Fin 2) ![1] ![1] := fun hs ↦ hs.ne rfl
  have hnot_en : ¬ IsTASEPEnabled (0 : Fin 2) ![1] := by
    rw [isTASEPEnabled_zero_iff zero_lt_one]; decide
  rw [pow_zero, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, siteGen_eq_smul_homSiteGen,
    Matrix.smul_apply, smul_eq_mul, homSiteGen_eq_offDiag_sub_diag, Matrix.sub_apply,
    homSiteGenOffDiag_idxEquiv, homSiteGenDiag_idxEquiv,
    ite_eq_right (fun h ↦ absurd h hnot_step),
    ite_eq_right (fun ⟨_, h⟩ ↦ absurd h hnot_en)] at h11
  simp at h11

/-- Boundary Kronecker-split witness: `homSiteGenOffDiag 1 0` acts on `(![1], ![0])` as `1`
(matching `E_{21}`, `Matrix.single 1 0 1`), not `E_{12}` (`Matrix.single 0 1 1`). -/
theorem homSiteGenOffDiag_zero_ne_single_01 :
    homSiteGenOffDiag 1 0 ≠ Matrix.single (0 : Fin 2) 1 1 := fun h ↦ by
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
    M (idxEquiv 1 ![1]) (idxEquiv 1 ![0])) h
  have h01_eq : Matrix.single (0 : Fin 2) 1 (1 : ℝ) (idxEquiv 1 ![1]) (idxEquiv 1 ![0]) = 0 := by
    have h1 : idxEquiv 1 ![1] = 1 := Fin.ext (by
      rw [idxEquiv_apply_val, idxVal_def, Fin.sum_univ_one]; rfl)
    simp [h1, Matrix.single]
  have hstep : IsTASEPStep (0 : Fin 2) ![0] ![1] :=
    (isTASEPStep_zero_iff zero_lt_one ![0] ![1]).mpr
      ⟨rfl, rfl, fun r hr ↦ by fin_cases r; simp at hr⟩
  rw [homSiteGenOffDiag_idxEquiv, ite_eq_left hstep, h01_eq] at h10
  norm_num at h10

end Papers.arxiv_2605_29520
