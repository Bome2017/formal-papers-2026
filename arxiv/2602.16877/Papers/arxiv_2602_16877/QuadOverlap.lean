module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16877.QuadDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Overlapping Quadratic Configurations and Non-Overlapping Reduction

This module formalizes the fitting-into-a-square dichotomy for numerically MC-minimal quadratic
configurations, the construction of the associated rank-$(r - \mu)$ non-overlapping configuration
preserving both box dimension and linear correction, the resulting rank-bound transfer from
non-overlapping configurations, and the rank-20 / rank-17 worked examples.

## Main declarations

* `Papers.arxiv_2602_16877.IsNonOverlappingFitting`,
  `Papers.arxiv_2602_16877.IsOverlappingFitting`, and
  `Papers.arxiv_2602_16877.QuadFittingSquare`: the non-overlapping and overlapping
  fitting-into-a-square predicates for a triple of quadratic columns of rank $r$.
* `Papers.arxiv_2602_16877.prop_quadfitsquare`: every numerically MC-minimal triple of
  quadratic columns satisfies `QuadFittingSquare`.
* `Papers.arxiv_2602_16877.exists_nonOverlapping_of_isNumericallyMCMinimal`: every numerically
  MC-minimal triple of rank $r$ yields a non-overlapping `QuadConfig r'` with $r' \le r$,
  $2 r \le 3 r'$ (in fact $3 r \le 4 r'$), and identical box dimension, linear correction, and
  total dimension.
* `Papers.arxiv_2602_16877.overlapping_rank_bound_of_nonOverlapping`: any upper bound
  $R_{\mathrm{non}}$ on ranks of non-overlapping configurations of dimension $2 d$ yields
  $2 r \le 3 R_{\mathrm{non}}$ for every numerically MC-minimal triple of the same dimension.
* `Papers.arxiv_2602_16877.ex_overlapping`, `Papers.arxiv_2602_16877.ex_overlapping_non`,
  and `Papers.arxiv_2602_16877.ex_overlapping_mcMinimal`: worked rank-20 overlapping and
  rank-17 non-overlapping examples.

## Source correspondence

* `sec/2_minchar.tex` (`prop_quadfitsquare`, `ex_overlapping`, `pic_overlappingexample_non`, and
  the reduction from overlapping to non-overlapping configurations of rank $r - \mu \ge 2r/3$)
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

In `ex_overlapping` (`sec/2_minchar.tex`), the rank-20 columns $(7^m, 7^m, 4^e, 2^e)$,
$(10^e, 6^e, 4^e)$, $(6^e, 3^m, 3^m, 3^f, 3^f, 2^e)$ and their rank-17 reduction
$(7^e, 4^e, 4^e, 2^e)$, $(7^e, 6^e, 4^e)$, $(3^e, 3^m, 3^m, 3^f, 3^f, 2^e)$ both have box
dimension $54$ (not $52$, which omitted the $2$ empty boxes beside $2^e$ in column 3) and linear
correction $6$ (not $2$, as $10 - 6 + 4 = 8$ in column 2 gives $20 - 2 - 8 - 4 = 6$). Moreover,
the second column width matching the figure braces and the rank-17 reduction is
$q_2 = e_2^0 - \mu = 7$ rather than $6$, and the rank-20 triple satisfies `IsOverlappingFitting`
but violates the last two inequalities of `IsNumericallyMCMinimal`
($2 \cdot 7 + 2 \cdot 10 + 6 + 3 = 43 > 40$ and $2 \cdot 7 + 2 \cdot 6 + 10 + 6 = 42 > 40$).
These facts and a nearby strictly overlapping numerically MC-minimal witness
`ex_overlapping_mcMinimal` are proved below.
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Private order-statistic and permutation helpers -/

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem multisetAltSum_cons_of_le {s : Multiset ℕ} {a : ℕ} (ha : ∀ x ∈ s, x ≤ a) :
    multisetAltSum (a ::ₘ s) = (a : ℤ) - multisetAltSum s := by
  rw [multisetAltSum_def, multisetAltSum_def, Multiset.sort_cons a s (· ≥ ·) ha, listAltSum_cons]

private theorem le_multisetSecondPart_of_mem_erase {s : Multiset ℕ} {x : ℕ}
    (hx : x ∈ s.erase (multisetMaxPart s)) : x ≤ multisetSecondPart s := by
  by_cases hs : s = 0
  · simp [hs] at hx
  · set a := multisetMaxPart s
    have ha : a ∈ s := multisetMaxPart_mem hs
    have hsort : s.sort (· ≥ ·) = a :: (s.erase a).sort (· ≥ ·) := by
      conv_lhs => rw [← Multiset.cons_erase ha]
      exact Multiset.sort_cons a (s.erase a) (· ≥ ·)
        (fun b hb => le_multisetMaxPart (Multiset.mem_of_mem_erase hb))
    have hsec : multisetSecondPart s = multisetMaxPart (s.erase a) := by
      rw [multisetSecondPart_def, multisetMaxPart_def, hsort]
      cases (s.erase a).sort (· ≥ ·) <;> rfl
    rw [hsec]
    exact le_multisetMaxPart hx

private theorem multisetMaxPart_mem_of_pos {s : Multiset ℕ} (hs : 0 < multisetMaxPart s) :
    multisetMaxPart s ∈ s := by
  apply multisetMaxPart_mem
  rintro rfl
  simp at hs

private theorem eq_zero_of_multisetMaxPart_eq_zero {s : Multiset ℕ}
    (hpos : ∀ x ∈ s, 0 < x) (h0 : multisetMaxPart s = 0) : s = 0 := by
  by_contra hne
  have := hpos _ (multisetMaxPart_mem hne)
  omega

private theorem part_le_max_e0_m0 {r : ℕ} {col : QuadColumn r} (hnorm : col.IsNormalized)
    {x : ℕ} (hx : x ∈ col.toPartition.parts) : x ≤ max col.e0 col.m0 := by
  rw [QuadColumn.isNormalized_iff] at hnorm
  simp only [QuadColumn.toPartition_parts, Multiset.mem_add] at hx
  rcases hx with ((he | hf) | hm) | hm
  · rw [QuadColumn.e0_def]; exact (le_multisetMaxPart he).trans (le_max_left _ _)
  · rw [QuadColumn.f0_def] at hnorm
    exact ((le_multisetMaxPart hf).trans hnorm).trans (le_max_left _ _)
  · rw [QuadColumn.m0_def]; exact (le_multisetMaxPart hm).trans (le_max_right _ _)
  · rw [QuadColumn.m0_def]; exact (le_multisetMaxPart hm).trans (le_max_right _ _)

private theorem max_e0_m0_pos {r : ℕ} (hr : 0 < r) {col : QuadColumn r}
    (hnorm : col.IsNormalized) : 0 < max col.e0 col.m0 := by
  rw [QuadColumn.isNormalized_iff] at hnorm
  by_contra hle
  have he0 : multisetMaxPart col.eParts = 0 := by rw [← QuadColumn.e0_def]; omega
  have hm0 : multisetMaxPart col.mParts = 0 := by rw [← QuadColumn.m0_def]; omega
  have hf0 : multisetMaxPart col.fParts = 0 := by
    rw [← QuadColumn.f0_def]; rw [← QuadColumn.e0_def] at he0; omega
  have hsum := col.sum_eq
  rw [eq_zero_of_multisetMaxPart_eq_zero col.e_pos he0,
    eq_zero_of_multisetMaxPart_eq_zero col.f_pos hf0,
    eq_zero_of_multisetMaxPart_eq_zero col.m_pos hm0] at hsum
  simp at hsum; omega

private theorem quadTotalBoxDim_comp_perm {r : ℕ} (cols : Fin 3 → QuadColumn r)
    (σ : Equiv.Perm (Fin 3)) : quadTotalBoxDim (cols ∘ σ) = quadTotalBoxDim cols := by
  have hsum := Equiv.sum_comp σ fun i => (sumSqParts (cols i).toPartition : ℤ)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  simp only [quadTotalBoxDim_def, Function.comp_apply]
  linarith

private theorem quadTotalLinCorr_comp_perm {r : ℕ} (cols : Fin 3 → QuadColumn r)
    (σ : Equiv.Perm (Fin 3)) : quadTotalLinCorr (cols ∘ σ) = quadTotalLinCorr cols := by
  have he := Equiv.sum_comp σ fun i => multisetAltSum (cols i).eParts
  have hf := Equiv.sum_comp σ fun i => multisetAltSum (cols i).fParts
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at he hf
  simp only [quadTotalLinCorr_def, Function.comp_apply]
  linarith

/-! ### Fitting-into-a-square predicates and proposition -/

/-- Non-overlapping fitting-into-a-square condition: each column fits into a rectangle of size
`q i × r` with positive widths summing to `r`. -/
def IsNonOverlappingFitting (r : ℕ) (cols : Fin 3 → QuadColumn r) : Prop :=
  ∃ q : Fin 3 → ℕ,
    (∀ i, 0 < q i) ∧
    q 0 + q 1 + q 2 = r ∧
    ∀ i, ∀ x ∈ (cols i).toPartition.parts, x ≤ q i

/-- Overlapping fitting-into-a-square condition: after permuting the three punctures by `σ`,
column `σ 0` fits into a `q 0 × r` rectangle with `q 0 = (cols (σ 0)).m0`, columns `σ 1` and
`σ 2` have overlapping largest type-$e$ squares of horizontal overlap `μ ≥ 1` and vertical gap
`ν = r - e_2^0 - e_3^0`, their remaining parts fit into `q i × (r - e_i^0)` rectangles with
`q i = e_i^0 - μ` and `μ ≤ q i`, and `r + μ = q 0 + e_2^0 + e_3^0`. -/
def IsOverlappingFitting (r : ℕ) (cols : Fin 3 → QuadColumn r) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (q : Fin 3 → ℕ) (μ ν : ℕ),
    1 ≤ μ ∧
    (∀ i, μ ≤ q i) ∧
    q 0 = (cols (σ 0)).m0 ∧
    q 1 + μ = (cols (σ 1)).e0 ∧
    q 2 + μ = (cols (σ 2)).e0 ∧
    (cols (σ 0)).e0 ≤ ν ∧
    ν + (cols (σ 1)).e0 + (cols (σ 2)).e0 = r ∧
    r + μ = q 0 + (cols (σ 1)).e0 + (cols (σ 2)).e0 ∧
    (∀ x ∈ (cols (σ 0)).toPartition.parts, x ≤ q 0) ∧
    (∀ x ∈ (cols (σ 1)).eParts.erase (cols (σ 1)).e0, x ≤ q 1) ∧
    (∀ x ∈ (cols (σ 1)).fParts, x ≤ q 1) ∧
    (∀ x ∈ (cols (σ 1)).mParts, x ≤ q 1) ∧
    (∀ x ∈ (cols (σ 2)).eParts.erase (cols (σ 2)).e0, x ≤ q 2) ∧
    (∀ x ∈ (cols (σ 2)).fParts, x ≤ q 2) ∧
    (∀ x ∈ (cols (σ 2)).mParts, x ≤ q 2)

/-- Fitting-into-a-square property for a triple of quadratic columns of rank `r`:
either the columns fit non-overlappingly into an `r × r` square, or two largest type-$e$ squares
overlap horizontally by `μ ≥ 1` inside the `r × r` square. -/
def QuadFittingSquare (r : ℕ) (cols : Fin 3 → QuadColumn r) : Prop :=
  IsNonOverlappingFitting r cols ∨ IsOverlappingFitting r cols

/-- Unfolding lemma for `QuadFittingSquare`. -/
theorem quadFittingSquare_iff {r : ℕ} {cols : Fin 3 → QuadColumn r} :
    QuadFittingSquare r cols ↔
      IsNonOverlappingFitting r cols ∨ IsOverlappingFitting r cols := Iff.rfl

private theorem exists_overlap_perm {r : ℕ} {cols : Fin 3 → QuadColumn r}
    (h : IsNumericallyMCMinimal r cols)
    (hp : r < max (cols 0).e0 (cols 0).m0 + max (cols 1).e0 (cols 1).m0 +
      max (cols 2).e0 (cols 2).m0) :
    ∃ σ : Equiv.Perm (Fin 3),
      (cols (σ 0)).e0 < (cols (σ 0)).m0 ∧ (cols (σ 1)).m0 < (cols (σ 1)).e0 ∧
      (cols (σ 2)).m0 < (cols (σ 2)).e0 ∧
      r < (cols (σ 0)).m0 + (cols (σ 1)).e0 + (cols (σ 2)).e0 := by
  obtain ⟨_, _, hineq⟩ := isNumericallyMCMinimal_iff.mp h
  have h1 := hineq 1
  have h12 := hineq (Equiv.swap (1 : Fin 3) 2)
  have h02 := hineq (Equiv.swap (0 : Fin 3) 2)
  simp only [Equiv.Perm.coe_one, id_eq] at h1
  have hmmm : (cols 0).m0 + (cols 1).m0 + (cols 2).m0 ≤ r := h1.1
  have heee : (cols 0).e0 + (cols 1).e0 + (cols 2).e0 ≤ r := h1.2.1
  have hmme2 : (cols 0).m0 + (cols 1).m0 + (cols 2).e0 ≤ r := h1.2.2.1
  have hmme1 : (cols 0).m0 + (cols 2).m0 + (cols 1).e0 ≤ r := by
    simpa [Equiv.swap_apply_def] using h12.2.2.1
  have hmme0 : (cols 2).m0 + (cols 1).m0 + (cols 0).e0 ≤ r := by
    simpa [Equiv.swap_apply_def] using h02.2.2.1
  by_cases hc0 : (cols 0).e0 < (cols 0).m0
  · exact ⟨1, by simp; omega⟩
  · by_cases hc1 : (cols 1).e0 < (cols 1).m0
    · exact ⟨Equiv.swap 0 1, by simp [Equiv.swap_apply_def]; omega⟩
    · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def]; omega⟩

/-- Every numerically MC-minimal triple of quadratic columns satisfies the fitting-into-a-square
property (either non-overlapping or overlapping). -/
theorem prop_quadfitsquare {r : ℕ} {cols : Fin 3 → QuadColumn r}
    (h : IsNumericallyMCMinimal r cols) : QuadFittingSquare r cols := by
  obtain ⟨hr2, hnorm, hineq⟩ := isNumericallyMCMinimal_iff.mp h
  let p : Fin 3 → ℕ := fun i => max (cols i).e0 (cols i).m0
  have hr : 0 < r := by omega
  rcases le_or_gt (p 0 + p 1 + p 2) r with hp | hp
  · refine Or.inl ⟨fun i => match i with | 0 => p 0 + (r - (p 0 + p 1 + p 2)) | 1 => p 1 | 2 => p 2,
      ?_, by dsimp only; omega, ?_⟩
    · intro i; have := max_e0_m0_pos hr (hnorm i)
      rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [p] at * <;> omega
    · intro i x hx; have := part_le_max_e0_m0 (hnorm i) hx
      rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [p] at * <;> omega
  · obtain ⟨σ, h0, h1, h2, hsum⟩ := exists_overlap_perm h hp
    set μ := (cols (σ 0)).m0 + (cols (σ 1)).e0 + (cols (σ 2)).e0 - r
    set ν := r - (cols (σ 1)).e0 - (cols (σ 2)).e0
    let q : Fin 3 → ℕ := fun i =>
      match i with | 0 => (cols (σ 0)).m0 | 1 => (cols (σ 1)).e0 - μ | 2 => (cols (σ 2)).e0 - μ
    have hσ := hineq σ
    have hσ' := hineq (σ * Equiv.swap (1 : Fin 3) 2)
    have hsw0 : (σ * Equiv.swap (1 : Fin 3) 2) 0 = σ 0 := by simp [Equiv.swap_apply_def]
    have hsw1 : (σ * Equiv.swap (1 : Fin 3) 2) 1 = σ 2 := by simp
    have hsw2 : (σ * Equiv.swap (1 : Fin 3) 2) 2 = σ 1 := by simp
    rw [hsw0, hsw1, hsw2] at hσ'
    have he3 := hσ.2.1; have hm1 := hσ.2.2.1; have hf2 := hσ.2.2.2.1; have he21 := hσ.2.2.2.2
    have hm2 := hσ'.2.2.1; have hf1 := hσ'.2.2.2.1; have he11 := hσ'.2.2.2.2
    refine Or.inr ⟨σ, q, μ, ν, by omega, ?_, rfl, by dsimp only [q]; omega,
      by dsimp only [q]; omega, by omega, by omega, by dsimp only [q]; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [q] <;> omega
    · intro x hx; have := part_le_max_e0_m0 (hnorm (σ 0)) hx; dsimp only [q]; omega
    · intro x hx; rw [QuadColumn.e0_def] at hx
      have := le_multisetSecondPart_of_mem_erase hx
      rw [← QuadColumn.e1_def] at this; dsimp only [q]; omega
    · intro x hx; have := le_multisetMaxPart hx; rw [← QuadColumn.f0_def] at this
      dsimp only [q]; omega
    · intro x hx; have := le_multisetMaxPart hx; rw [← QuadColumn.m0_def] at this
      dsimp only [q]; omega
    · intro x hx; rw [QuadColumn.e0_def] at hx
      have := le_multisetSecondPart_of_mem_erase hx
      rw [← QuadColumn.e1_def] at this; dsimp only [q]; omega
    · intro x hx; have := le_multisetMaxPart hx; rw [← QuadColumn.f0_def] at this
      dsimp only [q]; omega
    · intro x hx; have := le_multisetMaxPart hx; rw [← QuadColumn.m0_def] at this
      dsimp only [q]; omega

/-! ### Associated non-overlapping configuration and rank bound -/

private def overlapCol0 {r μ ν : ℕ} (col : QuadColumn r) (hμ : 1 ≤ μ) (hμr : μ ≤ r)
    (hmn : μ + ν = col.m0) : QuadColumn (r - μ) where
  eParts := if 0 < ν then col.m0 ::ₘ ν ::ₘ col.eParts else col.m0 ::ₘ col.eParts
  fParts := col.fParts
  mParts := col.mParts.erase col.m0
  e_pos := by
    intro x hx
    split_ifs at hx with hν
    · simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | he <;> [omega; exact hν; exact col.e_pos x he]
    · simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | he <;> [omega; exact col.e_pos x he]
  f_pos := col.f_pos
  m_pos := fun x hx => col.m_pos x (Multiset.mem_of_mem_erase hx)
  sum_eq := by
    have hm0 : col.m0 ∈ col.mParts := by
      rw [QuadColumn.m0_def]; exact multisetMaxPart_mem_of_pos (by rw [← QuadColumn.m0_def]; omega)
    have hmsum : col.mParts.sum = col.m0 + (col.mParts.erase col.m0).sum := by
      conv_lhs => rw [← Multiset.cons_erase hm0]; simp
    have hsum := col.sum_eq
    split_ifs <;> simp only [Multiset.sum_cons] <;> omega

private theorem overlapCol0_part_le {r μ ν : ℕ} (col : QuadColumn r) (hμ : 1 ≤ μ) (hμr : μ ≤ r)
    (hmn : μ + ν = col.m0) (hle : ∀ x ∈ col.toPartition.parts, x ≤ col.m0) :
    ∀ x ∈ (overlapCol0 col hμ hμr hmn).toPartition.parts, x ≤ col.m0 := by
  intro x hx
  simp only [QuadColumn.toPartition_parts, overlapCol0, Multiset.mem_add] at hx
  rcases hx with ((he | hf) | hm) | hm
  · split_ifs at he with hν
    · simp only [Multiset.mem_cons] at he
      rcases he with rfl | rfl | he <;> [exact le_rfl; omega; exact hle x (by simp [he])]
    · simp only [Multiset.mem_cons] at he
      rcases he with rfl | he <;> [exact le_rfl; exact hle x (by simp [he])]
  · exact hle x (by simp [hf])
  · exact hle x (by simp [Multiset.mem_of_mem_erase hm])
  · exact hle x (by simp [Multiset.mem_of_mem_erase hm])

private theorem overlapCol0_sumSq {r μ ν : ℕ} (col : QuadColumn r) (hμ : 1 ≤ μ) (hμr : μ ≤ r)
    (hmn : μ + ν = col.m0) :
    (sumSqParts (overlapCol0 col hμ hμr hmn).toPartition : ℤ) =
      (sumSqParts col.toPartition : ℤ) + (ν : ℤ) ^ 2 - (col.m0 : ℤ) ^ 2 := by
  have hm0 : col.m0 ∈ col.mParts := by
    rw [QuadColumn.m0_def]; exact multisetMaxPart_mem_of_pos (by rw [← QuadColumn.m0_def]; omega)
  have hmsq : (col.mParts.map (· ^ 2)).sum =
      col.m0 ^ 2 + ((col.mParts.erase col.m0).map (· ^ 2)).sum := by
    conv_lhs => rw [← Multiset.cons_erase hm0]; simp
  have hnat : sumSqParts (overlapCol0 col hμ hμr hmn).toPartition + col.m0 ^ 2 =
      sumSqParts col.toPartition + ν ^ 2 := by
    rw [QuadColumn.sumSqParts_toPartition, QuadColumn.sumSqParts_toPartition]
    dsimp only [overlapCol0]
    split_ifs with hν
    · simp only [Multiset.map_cons, Multiset.sum_cons]; omega
    · have hν0 : ν = 0 := by omega
      simp only [Multiset.map_cons, Multiset.sum_cons, hν0, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      omega
  have hint : (sumSqParts (overlapCol0 col hμ hμr hmn).toPartition : ℤ) + (col.m0 : ℤ) ^ 2 =
      (sumSqParts col.toPartition : ℤ) + (ν : ℤ) ^ 2 := by exact_mod_cast hnat
  linarith

private theorem overlapCol0_altSum_e {r μ ν : ℕ} (col : QuadColumn r) (hμ : 1 ≤ μ) (hμr : μ ≤ r)
    (hmn : μ + ν = col.m0) (heν : col.e0 ≤ ν) :
    multisetAltSum (overlapCol0 col hμ hμr hmn).eParts = multisetAltSum col.eParts + (μ : ℤ) := by
  rw [QuadColumn.e0_def] at heν
  dsimp only [overlapCol0]
  split_ifs with hν
  · have h1 : ∀ x ∈ col.eParts, x ≤ ν := fun x hx => (le_multisetMaxPart hx).trans heν
    have h2 : ∀ x ∈ ν ::ₘ col.eParts, x ≤ col.m0 := by
      intro x hx; simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | hx <;> [omega; exact (h1 x hx).trans (by omega)]
    rw [multisetAltSum_cons_of_le h2, multisetAltSum_cons_of_le h1]
    have hmnz : (μ : ℤ) + (ν : ℤ) = (col.m0 : ℤ) := by exact_mod_cast hmn
    linarith
  · have he0 : multisetMaxPart col.eParts = 0 := by omega
    have hemp := eq_zero_of_multisetMaxPart_eq_zero col.e_pos he0
    rw [hemp]
    have hμm : (μ : ℤ) = (col.m0 : ℤ) := by exact_mod_cast (by omega : μ = col.m0)
    simp [hμm]

private def overlapColE {r μ q : ℕ} (col : QuadColumn r) (hμr : μ ≤ r) (hq : q + μ = col.e0)
    (hqpos : 0 < q) : QuadColumn (r - μ) where
  eParts := q ::ₘ col.eParts.erase col.e0
  fParts := col.fParts
  mParts := col.mParts
  e_pos := by
    intro x hx; simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | hx <;> [exact hqpos; exact col.e_pos x (Multiset.mem_of_mem_erase hx)]
  f_pos := col.f_pos
  m_pos := col.m_pos
  sum_eq := by
    have he0 : col.e0 ∈ col.eParts := by
      rw [QuadColumn.e0_def]; exact multisetMaxPart_mem_of_pos (by rw [← QuadColumn.e0_def]; omega)
    have hesum : col.eParts.sum = col.e0 + (col.eParts.erase col.e0).sum := by
      conv_lhs => rw [← Multiset.cons_erase he0]; simp
    have hsum := col.sum_eq
    simp only [Multiset.sum_cons]; omega

private theorem overlapColE_part_le {r μ q : ℕ} (col : QuadColumn r) (hμr : μ ≤ r)
    (hq : q + μ = col.e0) (hqpos : 0 < q) (he : ∀ x ∈ col.eParts.erase col.e0, x ≤ q)
    (hf : ∀ x ∈ col.fParts, x ≤ q) (hm : ∀ x ∈ col.mParts, x ≤ q) :
    ∀ x ∈ (overlapColE col hμr hq hqpos).toPartition.parts, x ≤ q := by
  intro x hx
  simp only [QuadColumn.toPartition_parts, overlapColE, Multiset.mem_add] at hx
  rcases hx with ((hxe | hxf) | hxm) | hxm
  · simp only [Multiset.mem_cons] at hxe
    rcases hxe with rfl | hxe <;> [exact le_rfl; exact he x hxe]
  · exact hf x hxf
  · exact hm x hxm
  · exact hm x hxm

private theorem overlapColE_sumSq {r μ q : ℕ} (col : QuadColumn r) (hμr : μ ≤ r)
    (hq : q + μ = col.e0) (hqpos : 0 < q) :
    (sumSqParts (overlapColE col hμr hq hqpos).toPartition : ℤ) =
      (sumSqParts col.toPartition : ℤ) + (q : ℤ) ^ 2 - (col.e0 : ℤ) ^ 2 := by
  have he0 : col.e0 ∈ col.eParts := by
    rw [QuadColumn.e0_def]; exact multisetMaxPart_mem_of_pos (by rw [← QuadColumn.e0_def]; omega)
  have hesq : (col.eParts.map (· ^ 2)).sum =
      col.e0 ^ 2 + ((col.eParts.erase col.e0).map (· ^ 2)).sum := by
    conv_lhs => rw [← Multiset.cons_erase he0]; simp
  have hnat : sumSqParts (overlapColE col hμr hq hqpos).toPartition + col.e0 ^ 2 =
      sumSqParts col.toPartition + q ^ 2 := by
    rw [QuadColumn.sumSqParts_toPartition, QuadColumn.sumSqParts_toPartition]
    dsimp only [overlapColE]; simp only [Multiset.map_cons, Multiset.sum_cons]; omega
  have hint : (sumSqParts (overlapColE col hμr hq hqpos).toPartition : ℤ) + (col.e0 : ℤ) ^ 2 =
      (sumSqParts col.toPartition : ℤ) + (q : ℤ) ^ 2 := by exact_mod_cast hnat
  linarith

private theorem overlapColE_altSum_e {r μ q : ℕ} (col : QuadColumn r) (hμr : μ ≤ r)
    (hq : q + μ = col.e0) (hqpos : 0 < q) (he : ∀ x ∈ col.eParts.erase col.e0, x ≤ q) :
    multisetAltSum (overlapColE col hμr hq hqpos).eParts =
      multisetAltSum col.eParts - (μ : ℤ) := by
  have he0 : col.e0 ∈ col.eParts := by
    rw [QuadColumn.e0_def]; exact multisetMaxPart_mem_of_pos (by rw [← QuadColumn.e0_def]; omega)
  have hold : multisetAltSum col.eParts =
      (col.e0 : ℤ) - multisetAltSum (col.eParts.erase col.e0) := by
    conv_lhs => rw [← Multiset.cons_erase he0]
    exact multisetAltSum_cons_of_le (fun x hx => (he x hx).trans (by omega))
  dsimp only [overlapColE]
  rw [multisetAltSum_cons_of_le he, hold]
  have hqz : (q : ℤ) + (μ : ℤ) = (col.e0 : ℤ) := by exact_mod_cast hq
  linarith

/-- Reduction from any fitting-into-a-square triple (non-overlapping or overlapping) to a
non-overlapping `QuadConfig r'` with `r' ≤ r`, `2 * r ≤ 3 * r'`, `3 * r ≤ 4 * r'`, and the
same box dimension, linear correction, and total dimension. -/
theorem exists_nonOverlapping_of_quadFittingSquare {r : ℕ} (ε : ℤˣ)
    {cols : Fin 3 → QuadColumn r} (h : QuadFittingSquare r cols) :
    ∃ (r' : ℕ) (c : QuadConfig r'),
      r' ≤ r ∧ 2 * r ≤ 3 * r' ∧ 3 * r ≤ 4 * r' ∧ c.eps = ε ∧
      c.boxDim = quadTotalBoxDim cols ∧ c.linCorr = quadTotalLinCorr cols ∧
      c.dim = quadTotalDim ε cols := by
  rcases h with ⟨q, hqpos, hqsum, hle⟩ |
    ⟨σ, q, μ, ν, hμ, hμq, hq0, hq1, hq2, he0ν, hνr, hrμ, hle0, h1e, h1f, h1m, h2e, h2f, h2m⟩
  · let c : QuadConfig r :=
      { eps := ε, q := q, q_pos := hqpos, q_sum := hqsum, col := cols, part_le := hle }
    exact ⟨r, c, le_rfl, by omega, by omega, rfl,
      by rw [c.boxDim_eq_sq_sub, quadTotalBoxDim_def],
      by rw [c.linCorr_eq_sub_altSums, quadTotalLinCorr_def], c.dim_eq_quadTotalDim⟩
  · have hμ0 := hμq 0; have hμ1 := hμq 1; have hμ2 := hμq 2
    have hqsum : q 0 + q 1 + q 2 = r - μ := by omega
    have hμr : μ ≤ r := by omega
    have hmn : μ + ν = (cols (σ 0)).m0 := by omega
    have hq1pos : 0 < q 1 := by omega
    have hq2pos : 0 < q 2 := by omega
    let col0' := overlapCol0 (cols (σ 0)) hμ hμr hmn
    let col1' := overlapColE (cols (σ 1)) hμr hq1 hq1pos
    let col2' := overlapColE (cols (σ 2)) hμr hq2 hq2pos
    let c : QuadConfig (r - μ) :=
      { eps := ε
        q := q
        q_pos := fun i => lt_of_lt_of_le (by omega) (hμq i)
        q_sum := hqsum
        col := fun i => match i with | 0 => col0' | 1 => col1' | 2 => col2'
        part_le := by
          intro i
          rcases fin3_cases i with rfl | rfl | rfl
          · dsimp only [col0']; rw [hq0]
            exact overlapCol0_part_le _ hμ hμr hmn (hq0 ▸ hle0)
          · exact overlapColE_part_le _ hμr hq1 hq1pos h1e h1f h1m
          · exact overlapColE_part_le _ hμr hq2 hq2pos h2e h2f h2m }
    have hrz : ((r - μ : ℕ) : ℤ) = (r : ℤ) - (μ : ℤ) := by omega
    have hbox : c.boxDim = quadTotalBoxDim cols := by
      rw [← quadTotalBoxDim_comp_perm cols σ, c.boxDim_eq_sq_sub, quadTotalBoxDim_def]
      change ((r - μ : ℕ) : ℤ) ^ 2 -
        ((sumSqParts col0'.toPartition : ℤ) + (sumSqParts col1'.toPartition : ℤ) +
          (sumSqParts col2'.toPartition : ℤ)) =
        (r : ℤ) ^ 2 -
          ((sumSqParts (cols (σ 0)).toPartition : ℤ) +
            (sumSqParts (cols (σ 1)).toPartition : ℤ) +
            (sumSqParts (cols (σ 2)).toPartition : ℤ))
      rw [overlapCol0_sumSq, overlapColE_sumSq, overlapColE_sumSq]
      have hνz : (ν : ℤ) = ((cols (σ 0)).m0 : ℤ) - (μ : ℤ) := by omega
      have hq1z : (q 1 : ℤ) = ((cols (σ 1)).e0 : ℤ) - (μ : ℤ) := by omega
      have hq2z : (q 2 : ℤ) = ((cols (σ 2)).e0 : ℤ) - (μ : ℤ) := by omega
      have hsumz : (r : ℤ) + (μ : ℤ) =
          ((cols (σ 0)).m0 : ℤ) + ((cols (σ 1)).e0 : ℤ) + ((cols (σ 2)).e0 : ℤ) := by omega
      rw [hrz, hνz, hq1z, hq2z]
      linear_combination -2 * (μ : ℤ) * hsumz
    have hlin : c.linCorr = quadTotalLinCorr cols := by
      rw [← quadTotalLinCorr_comp_perm cols σ, c.linCorr_eq_sub_altSums, quadTotalLinCorr_def]
      change ((r - μ : ℕ) : ℤ) -
        (multisetAltSum col0'.eParts + multisetAltSum col1'.eParts + multisetAltSum col2'.eParts) -
        (multisetAltSum col0'.fParts + multisetAltSum col1'.fParts + multisetAltSum col2'.fParts) =
        (r : ℤ) -
          (multisetAltSum (cols (σ 0)).eParts + multisetAltSum (cols (σ 1)).eParts +
            multisetAltSum (cols (σ 2)).eParts) -
          (multisetAltSum (cols (σ 0)).fParts + multisetAltSum (cols (σ 1)).fParts +
            multisetAltSum (cols (σ 2)).fParts)
      rw [overlapCol0_altSum_e _ hμ hμr hmn he0ν,
        overlapColE_altSum_e _ hμr hq1 hq1pos h1e,
        overlapColE_altSum_e _ hμr hq2 hq2pos h2e]
      have hf0 : col0'.fParts = (cols (σ 0)).fParts := (rfl)
      have hf1 : col1'.fParts = (cols (σ 1)).fParts := (rfl)
      have hf2 : col2'.fParts = (cols (σ 2)).fParts := (rfl)
      rw [hf0, hf1, hf2]
      linarith
    have hdim : c.dim = quadTotalDim ε cols := by
      rw [c.dim_def, quadTotalDim_def, hbox, hlin]
    exact ⟨r - μ, c, by omega, by omega, by omega, rfl, hbox, hlin, hdim⟩

/-- For any numerically MC-minimal triple of quadratic columns of rank `r` and sign `ε`, there
exists a non-overlapping `QuadConfig r'` with `r' ≤ r`, `2 * r ≤ 3 * r'` (in fact
`3 * r ≤ 4 * r'`), `c.eps = ε`, and identical box dimension, linear correction, and total
dimension. -/
theorem exists_nonOverlapping_of_isNumericallyMCMinimal {r : ℕ} (ε : ℤˣ)
    {cols : Fin 3 → QuadColumn r} (h : IsNumericallyMCMinimal r cols) :
    ∃ (r' : ℕ) (c : QuadConfig r'),
      r' ≤ r ∧ 2 * r ≤ 3 * r' ∧ 3 * r ≤ 4 * r' ∧ c.eps = ε ∧
      c.boxDim = quadTotalBoxDim cols ∧ c.linCorr = quadTotalLinCorr cols ∧
      c.dim = quadTotalDim ε cols :=
  exists_nonOverlapping_of_quadFittingSquare ε (prop_quadfitsquare h)

/-- Rank-bound transfer from non-overlapping quadratic configurations to arbitrary numerically
MC-minimal triples: if every non-overlapping `QuadConfig r'` of dimension `2 * d` satisfies
`r' ≤ R_non`, then every numerically MC-minimal triple of rank `r` and dimension `2 * d`
satisfies `2 * r ≤ 3 * R_non`. -/
theorem overlapping_rank_bound_of_nonOverlapping {d R_non : ℕ}
    (hbound : ∀ (r' : ℕ) (c : QuadConfig r'), c.dim = (2 * d : ℤ) → r' ≤ R_non)
    {r : ℕ} (ε : ℤˣ) {cols : Fin 3 → QuadColumn r}
    (h : IsNumericallyMCMinimal r cols) (hdim : quadTotalDim ε cols = (2 * d : ℤ)) :
    2 * r ≤ 3 * R_non := by
  obtain ⟨r', c, _, h23, _, _, _, _, hcdim⟩ := exists_nonOverlapping_of_isNumericallyMCMinimal ε h
  have hr' : r' ≤ R_non := hbound r' c (hcdim.trans hdim)
  omega

/-! ### Worked examples: rank 20 overlapping and rank 17 non-overlapping -/

private theorem sort_coe_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  induction l with
  | nil => exact Multiset.sort_zero _
  | cons a t ih =>
    rcases List.pairwise_cons.mp hl with ⟨ha, ht⟩
    change (a ::ₘ (t : Multiset ℕ)).sort (· ≥ ·) = a :: t
    rw [Multiset.sort_cons a (t : Multiset ℕ) (· ≥ ·)
      (fun b hb => ha b (Multiset.mem_coe.mp hb)), ih ht]

private def mkQuadColumn (r : ℕ) (e f m : List ℕ)
    (he : ∀ x ∈ e, 0 < x) (hf : ∀ x ∈ f, 0 < x) (hm : ∀ x ∈ m, 0 < x)
    (hsum : e.sum + f.sum + 2 * m.sum = r) : QuadColumn r where
  eParts := (e : Multiset ℕ)
  fParts := (f : Multiset ℕ)
  mParts := (m : Multiset ℕ)
  e_pos := fun x hx => he x (Multiset.mem_coe.mp hx)
  f_pos := fun x hx => hf x (Multiset.mem_coe.mp hx)
  m_pos := fun x hx => hm x (Multiset.mem_coe.mp hx)
  sum_eq := by simpa only [Multiset.sum_coe] using hsum

private theorem mkQuadColumn_e0 {r : ℕ} {e f m : List ℕ} {he hf hm hsum}
    (hpw : e.Pairwise (· ≥ ·)) : (mkQuadColumn r e f m he hf hm hsum).e0 = e.headD 0 := by
  rw [QuadColumn.e0_def, multisetMaxPart_def]; exact congrArg (·.headD 0) (sort_coe_of_pairwise hpw)

private theorem mkQuadColumn_e1 {r : ℕ} {e f m : List ℕ} {he hf hm hsum}
    (hpw : e.Pairwise (· ≥ ·)) : (mkQuadColumn r e f m he hf hm hsum).e1 = e.getD 1 0 := by
  rw [QuadColumn.e1_def, multisetSecondPart_def]
  exact congrArg (·.getD 1 0) (sort_coe_of_pairwise hpw)

private theorem mkQuadColumn_f0 {r : ℕ} {e f m : List ℕ} {he hf hm hsum}
    (hpw : f.Pairwise (· ≥ ·)) : (mkQuadColumn r e f m he hf hm hsum).f0 = f.headD 0 := by
  rw [QuadColumn.f0_def, multisetMaxPart_def]; exact congrArg (·.headD 0) (sort_coe_of_pairwise hpw)

private theorem mkQuadColumn_m0 {r : ℕ} {e f m : List ℕ} {he hf hm hsum}
    (hpw : m.Pairwise (· ≥ ·)) : (mkQuadColumn r e f m he hf hm hsum).m0 = m.headD 0 := by
  rw [QuadColumn.m0_def, multisetMaxPart_def]; exact congrArg (·.headD 0) (sort_coe_of_pairwise hpw)

private theorem mkQuadColumn_sumSq {r : ℕ} {e f m : List ℕ} {he hf hm hsum} :
    sumSqParts (mkQuadColumn r e f m he hf hm hsum).toPartition =
      (e.map (· ^ 2)).sum + (f.map (· ^ 2)).sum + 2 * (m.map (· ^ 2)).sum := by
  rw [QuadColumn.sumSqParts_toPartition]
  simp only [mkQuadColumn, Multiset.map_coe, Multiset.sum_coe]

private theorem mkQuadColumn_altSum_e {r : ℕ} {e f m : List ℕ} {he hf hm hsum}
    (hpw : e.Pairwise (· ≥ ·)) :
    multisetAltSum (mkQuadColumn r e f m he hf hm hsum).eParts = listAltSum e := by
  rw [multisetAltSum_def]; exact congrArg listAltSum (sort_coe_of_pairwise hpw)

private theorem mkQuadColumn_altSum_f {r : ℕ} {e f m : List ℕ} {he hf hm hsum}
    (hpw : f.Pairwise (· ≥ ·)) :
    multisetAltSum (mkQuadColumn r e f m he hf hm hsum).fParts = listAltSum f := by
  rw [multisetAltSum_def]; exact congrArg listAltSum (sort_coe_of_pairwise hpw)

/-- Rank-20 overlapping triple from `sec/2_minchar.tex` (`ex_overlapping`): columns
$(7^m, 7^m, 4^e, 2^e)$, $(10^e, 6^e, 4^e)$, and $(6^e, 3^m, 3^m, 3^f, 3^f, 2^e)$. -/
def ex_overlapping : Fin 3 → QuadColumn 20
  | 0 => mkQuadColumn 20 [4, 2] [] [7] (by decide) (by decide) (by decide) (by decide)
  | 1 => mkQuadColumn 20 [10, 6, 4] [] [] (by decide) (by decide) (by decide) (by decide)
  | 2 => mkQuadColumn 20 [6, 2] [3, 3] [3] (by decide) (by decide) (by decide) (by decide)

/-- The rank-20 configuration `ex_overlapping` has total box dimension `54`. -/
theorem ex_overlapping_boxDim : quadTotalBoxDim ex_overlapping = 54 := by
  rw [quadTotalBoxDim_def]
  simp only [ex_overlapping, mkQuadColumn_sumSq]
  decide

/-- The rank-20 configuration `ex_overlapping` has total linear correction `6`. -/
theorem ex_overlapping_linCorr : quadTotalLinCorr ex_overlapping = 6 := by
  rw [quadTotalLinCorr_def]
  dsimp only [ex_overlapping]
  rw [mkQuadColumn_altSum_e (by decide), mkQuadColumn_altSum_e (by decide),
    mkQuadColumn_altSum_e (by decide), mkQuadColumn_altSum_f (by decide),
    mkQuadColumn_altSum_f (by decide), mkQuadColumn_altSum_f (by decide)]
  simp only [listAltSum_cons, listAltSum_nil]
  omega

/-- The rank-20 configuration `ex_overlapping` satisfies the overlapping fitting geometry with
widths `(7, 7, 3)`, horizontal overlap `μ = 3`, and vertical gap `ν = 4`. -/
theorem ex_overlapping_isOverlappingFitting : IsOverlappingFitting 20 ex_overlapping := by
  have hm0 : (ex_overlapping 0).m0 = 7 := by rw [ex_overlapping, mkQuadColumn_m0 (by decide)]; rfl
  have he0 : (ex_overlapping 0).e0 = 4 := by rw [ex_overlapping, mkQuadColumn_e0 (by decide)]; rfl
  have he1 : (ex_overlapping 1).e0 = 10 := by rw [ex_overlapping, mkQuadColumn_e0 (by decide)]; rfl
  have he2 : (ex_overlapping 2).e0 = 6 := by rw [ex_overlapping, mkQuadColumn_e0 (by decide)]; rfl
  refine ⟨1, fun i => match i with | 0 => 7 | 1 => 7 | 2 => 3, 3, 4,
    by omega, ?_, by simp [hm0], by simp [he1], by simp [he2], by simp [he0],
    by simp [he1, he2], by simp [he1, he2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases fin3_cases i with rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [Equiv.Perm.coe_one, id_eq, ex_overlapping, mkQuadColumn,
      QuadColumn.toPartition_parts, Multiset.mem_add, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    dsimp only; omega
  · intro x hx
    rw [Equiv.Perm.coe_one, id_eq, he1] at hx
    have hmem : x ∈ (([6, 4] : List ℕ) : Multiset ℕ) := by
      simpa [ex_overlapping, mkQuadColumn] using hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    dsimp only; omega
  · intro x hx; simp [ex_overlapping, mkQuadColumn] at hx
  · intro x hx; simp [ex_overlapping, mkQuadColumn] at hx
  · intro x hx
    rw [Equiv.Perm.coe_one, id_eq, he2] at hx
    have hmem : x ∈ (([2] : List ℕ) : Multiset ℕ) := by
      simpa [ex_overlapping, mkQuadColumn] using hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    dsimp only; omega
  · intro x hx
    simp only [Equiv.Perm.coe_one, id_eq, ex_overlapping, mkQuadColumn, Multiset.mem_coe,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only; omega
  · intro x hx
    simp only [Equiv.Perm.coe_one, id_eq, ex_overlapping, mkQuadColumn, Multiset.mem_coe,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only; omega

/-- The rank-20 configuration `ex_overlapping` satisfies `QuadFittingSquare`. -/
theorem ex_overlapping_quadFittingSquare : QuadFittingSquare 20 ex_overlapping :=
  Or.inr ex_overlapping_isOverlappingFitting

/-- Discrepancy witness for `ex_overlapping`: the rank-20 triple violates the fourth inequality
of `IsNumericallyMCMinimal` since `2 * 7 + 2 * 10 + 6 + 3 = 43 > 40`. -/
theorem ex_overlapping_not_isNumericallyMCMinimal : ¬ IsNumericallyMCMinimal 20 ex_overlapping := by
  intro h
  have h4 := ((isNumericallyMCMinimal_iff.mp h).2.2 1).2.2.2.1
  have hm0 : (ex_overlapping 0).m0 = 7 := by rw [ex_overlapping, mkQuadColumn_m0 (by decide)]; rfl
  have he1 : (ex_overlapping 1).e0 = 10 := by rw [ex_overlapping, mkQuadColumn_e0 (by decide)]; rfl
  have he2 : (ex_overlapping 2).e0 = 6 := by rw [ex_overlapping, mkQuadColumn_e0 (by decide)]; rfl
  have hf2 : (ex_overlapping 2).f0 = 3 := by rw [ex_overlapping, mkQuadColumn_f0 (by decide)]; rfl
  simp only [Equiv.Perm.coe_one, id_eq, hm0, he1, he2, hf2] at h4
  omega

/-- Rank-17 non-overlapping configuration associated to `ex_overlapping` from `sec/2_minchar.tex`
(`pic_overlappingexample_non`): columns $(7^e, 4^e, 4^e, 2^e)$, $(7^e, 6^e, 4^e)$, and
$(3^e, 3^m, 3^m, 3^f, 3^f, 2^e)$ with column widths `(7, 7, 3)`. -/
def ex_overlapping_non (ε : ℤˣ) : QuadConfig 17 where
  eps := ε
  q := fun i => match i with | 0 => 7 | 1 => 7 | 2 => 3
  q_pos := by intro i; rcases fin3_cases i with rfl | rfl | rfl <;> decide
  q_sum := by decide
  col := fun i =>
    match i with
    | 0 => mkQuadColumn 17 [7, 4, 4, 2] [] [] (by decide) (by decide) (by decide) (by decide)
    | 1 => mkQuadColumn 17 [7, 6, 4] [] [] (by decide) (by decide) (by decide) (by decide)
    | 2 => mkQuadColumn 17 [3, 2] [3, 3] [3] (by decide) (by decide) (by decide) (by decide)
  part_le := by
    intro i x hx
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [mkQuadColumn, QuadColumn.toPartition_parts, Multiset.mem_add, Multiset.mem_coe,
        List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      dsimp only <;> omega

/-- The rank-17 associated non-overlapping configuration `ex_overlapping_non` has box dimension
`54`, matching `ex_overlapping`. -/
theorem ex_overlapping_non_boxDim (ε : ℤˣ) : (ex_overlapping_non ε).boxDim = 54 := by
  rw [QuadConfig.boxDim_eq_sq_sub]
  simp only [ex_overlapping_non, mkQuadColumn_sumSq]
  decide

/-- The rank-17 associated non-overlapping configuration `ex_overlapping_non` has linear correction
`6`, matching `ex_overlapping`. -/
theorem ex_overlapping_non_linCorr (ε : ℤˣ) : (ex_overlapping_non ε).linCorr = 6 := by
  rw [QuadConfig.linCorr_eq_sub_altSums]
  dsimp only [ex_overlapping_non]
  rw [mkQuadColumn_altSum_e (by decide), mkQuadColumn_altSum_e (by decide),
    mkQuadColumn_altSum_e (by decide), mkQuadColumn_altSum_f (by decide),
    mkQuadColumn_altSum_f (by decide), mkQuadColumn_altSum_f (by decide)]
  simp only [listAltSum_cons, listAltSum_nil]
  omega

/-- The rank-17 associated non-overlapping configuration `ex_overlapping_non` preserves total
dimension relative to `ex_overlapping` for every sign `ε`. -/
theorem ex_overlapping_non_dim_eq (ε : ℤˣ) :
    (ex_overlapping_non ε).dim = quadTotalDim ε ex_overlapping := by
  have heps : (ex_overlapping_non ε).eps = ε := (rfl)
  rw [QuadConfig.dim_def, quadTotalDim_def, heps, ex_overlapping_non_boxDim,
    ex_overlapping_non_linCorr, ex_overlapping_boxDim, ex_overlapping_linCorr]

/-- A genuine rank-20 strictly overlapping numerically MC-minimal witness with the same
parameters `(q_1, e_2^0, e_3^0, μ, ν) = (7, 10, 6, 3, 4)`: columns
$(7^m, 7^m, 4^e, 2^e)$, $(10^e, 4^e, 4^e, 2^e)$, and $(6^e, 3^m, 3^m, 2^m, 2^m, 2^m, 2^m)$. -/
def ex_overlapping_mcMinimal : Fin 3 → QuadColumn 20
  | 0 => mkQuadColumn 20 [4, 2] [] [7] (by decide) (by decide) (by decide) (by decide)
  | 1 => mkQuadColumn 20 [10, 4, 4, 2] [] [] (by decide) (by decide) (by decide) (by decide)
  | 2 => mkQuadColumn 20 [6] [] [3, 2, 2] (by decide) (by decide) (by decide) (by decide)

/-- `ex_overlapping_mcMinimal` satisfies all inequalities of `IsNumericallyMCMinimal`. -/
theorem ex_overlapping_mcMinimal_isNumericallyMCMinimal :
    IsNumericallyMCMinimal 20 ex_overlapping_mcMinimal := by
  have hm0 : (ex_overlapping_mcMinimal 0).m0 = 7 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_m0 (by decide)]; rfl
  have hm1 : (ex_overlapping_mcMinimal 1).m0 = 0 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_m0 (by decide)]; rfl
  have hm2 : (ex_overlapping_mcMinimal 2).m0 = 3 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_m0 (by decide)]; rfl
  have he0 : (ex_overlapping_mcMinimal 0).e0 = 4 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_e0 (by decide)]; rfl
  have he1 : (ex_overlapping_mcMinimal 1).e0 = 10 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_e0 (by decide)]; rfl
  have he2 : (ex_overlapping_mcMinimal 2).e0 = 6 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_e0 (by decide)]; rfl
  have hf0 : (ex_overlapping_mcMinimal 0).f0 = 0 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_f0 (by decide)]; rfl
  have hf1 : (ex_overlapping_mcMinimal 1).f0 = 0 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_f0 (by decide)]; rfl
  have hf2 : (ex_overlapping_mcMinimal 2).f0 = 0 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_f0 (by decide)]; rfl
  have he10 : (ex_overlapping_mcMinimal 0).e1 = 2 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_e1 (by decide)]; rfl
  have he11 : (ex_overlapping_mcMinimal 1).e1 = 4 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_e1 (by decide)]; rfl
  have he12 : (ex_overlapping_mcMinimal 2).e1 = 0 := by
    rw [ex_overlapping_mcMinimal, mkQuadColumn_e1 (by decide)]; rfl
  refine isNumericallyMCMinimal_iff.mpr ⟨by omega, ?_, ?_⟩
  · intro i; rw [QuadColumn.isNormalized_iff]
    rcases fin3_cases i with rfl | rfl | rfl <;> omega
  · intro σ
    have hne01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
    have hne02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
    have hne12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
    simp only [h0, h1, h2, ne_eq, not_true_eq_false] at hne01 hne02 hne12 ⊢ <;>
    simp only [hm0, hm1, hm2, he0, he1, he2, hf0, hf1, hf2, he10, he11, he12] <;>
    omega

/-- `ex_overlapping_mcMinimal` does not admit any non-overlapping fitting into a `20 × 20` square
(its largest parts `7`, `10`, `6` sum to `23 > 20`). -/
theorem ex_overlapping_mcMinimal_not_nonOverlapping :
    ¬ IsNonOverlappingFitting 20 ex_overlapping_mcMinimal := by
  rintro ⟨q, _, hsum, hle⟩
  have h0 : 7 ≤ q 0 := hle 0 7 (by simp [ex_overlapping_mcMinimal, mkQuadColumn])
  have h1 : 10 ≤ q 1 := hle 1 10 (by simp [ex_overlapping_mcMinimal, mkQuadColumn])
  have h2 : 6 ≤ q 2 := hle 2 6 (by simp [ex_overlapping_mcMinimal, mkQuadColumn])
  omega

/-- `ex_overlapping_mcMinimal` witnesses the overlapping branch of `prop_quadfitsquare`. -/
theorem ex_overlapping_mcMinimal_isOverlappingFitting :
    IsOverlappingFitting 20 ex_overlapping_mcMinimal :=
  (prop_quadfitsquare ex_overlapping_mcMinimal_isNumericallyMCMinimal).resolve_left
    ex_overlapping_mcMinimal_not_nonOverlapping

end Papers.arxiv_2602_16877
