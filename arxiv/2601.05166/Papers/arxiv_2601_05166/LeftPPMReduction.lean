module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05166.PermDiagrams
public import Papers.arxiv_2601_05166.PSI
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Reduction from `PSI` to `Left PPM`

Implements the point-set construction `psiToLPPM` from Section 3 (`thm:appm-hard`) of Michal
Opler, "Inapproximability of Counting Permutation Patterns" (`arXiv:2601.05166`,
`main.tex` lines 312–442).

Given a `PSI` instance `x = (G, H, c)` with `k = |V_G|` and `n = |V_H|`, we construct integer
point sets `psiPatternPoints x` (of size `2 + 5 * k + 2 * |E_G|`) and `psiTextPoints x`
(of size `≤ (n + 2)^2`) representing the adjacency matrices of `G` and `H` framed by anchors and
increasing/co-layered vertex-selection strips, and take their clockwise-rotated reductions
`cwReduction`.

## Main definitions

* `edgeAdjBool`: computable Boolean decision procedure for `edgeAdj`.
* `psiPatternPoints`, `psiTextVerts`, `psiTextPoints`: explicit duplicate-free integer point sets
  representing `P` and `T`.
* `psiToLPPM`: the complete reduction `PSIInstance → PermPair`.

## Main results

* `psiToLPPM_patternLen_eq`: for `1 ≤ x.k`,
  `(psiToLPPM x).patternLen = 2 + 5 * x.k + 2 * x.numEdgesG`.
* `psiToLPPM_textLen_le`: `(psiToLPPM x).textLen ≤ (x.n + 2) ^ 2`.
* `psiToLPPM_mem_LPPM_iff`: `psiToLPPM x ∈ LPPM ↔ x ∈ PSI`.
-/

public section

namespace Papers.arxiv_2601_05166

/-! ### Boolean adjacency helper and point-set constructions -/

/-- Computable Boolean decision for `edgeAdj`. -/
@[expose] def edgeAdjBool (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  !decide (u = v) && edges.any fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

/-- `edgeAdjBool edges u v = true ↔ edgeAdj edges u v`. -/
@[simp] theorem edgeAdjBool_eq_true (edges : List (ℕ × ℕ)) (u v : ℕ) :
    edgeAdjBool edges u v = true ↔ edgeAdj edges u v := by
  simp only [edgeAdjBool, edgeAdj_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, ⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl hmem⟩
    · exact ⟨hne, Or.inr hmem⟩
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨hne, (u, v), h1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), h2, Or.inr ⟨rfl, rfl⟩⟩

/-- Pattern point set `P` encoding the pattern graph `G` (`main.tex` lines 330–349, with
increasing `B_i = {(3i + 2k, 2i), (3i + 2k + 2, 2i + 1)}` so `B_1, ..., B_k` is increasing). -/
@[expose] def psiPatternPoints (x : PSIInstance) : List (ℕ × ℕ) :=
  let k := x.k
  let anchors : List (ℕ × ℕ) := [(1, 2 * k + 2), (2 * k + 2, 1)]
  let aPts : List (ℕ × ℕ) := (List.range k).flatMap fun u =>
    [(2 * (u + 1), 3 * (u + 1) + 2 * k), (2 * (u + 1) + 1, 3 * (u + 1) + 2 * k + 2)]
  let bPts : List (ℕ × ℕ) := (List.range k).flatMap fun u =>
    [(3 * (u + 1) + 2 * k, 2 * (u + 1)), (3 * (u + 1) + 2 * k + 2, 2 * (u + 1) + 1)]
  let cellPts : List (ℕ × ℕ) := (List.range k).flatMap fun u =>
    ((List.range k).filter fun v => decide (u = v) || edgeAdjBool x.edgesG u v).map fun v =>
      (3 * (v + 1) + 2 * k + 1, 3 * (u + 1) + 2 * k + 1)
  anchors ++ aPts ++ bPts ++ cellPts

/-- Validly colored vertices of `H` paired with their color, 1-based rank `α`, and 1-based reverse
rank `β` (`((w, u), (α, β))`). -/
@[expose] def psiTextVerts (x : PSIInstance) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range x.k).flatMap fun u =>
    let vu := (List.range x.n).filter fun w => decide (x.color.getD w x.k = u)
    let pref := ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u)).length
    (List.range vu.length).map fun r =>
      ((vu.getD r 0, u), (pref + r + 1, pref + (vu.length - r)))

/-- Host point set `T` encoding the colored host graph `(H, χ)` (`main.tex` lines 381–406, with
1-based ranks `α, β ∈ {1, ..., n}`, offset `2n`, and increasing pairs `D^i_j`). -/
@[expose] def psiTextPoints (x : PSIInstance) : List (ℕ × ℕ) :=
  let n := x.n
  let tv := psiTextVerts x
  let anchors : List (ℕ × ℕ) := [(1, 2 * n + 2), (2 * n + 2, 1)]
  let cPts : List (ℕ × ℕ) := tv.flatMap fun e =>
    [(2 * e.2.2, 3 * e.2.1 + 2 * n), (2 * e.2.2 + 1, 3 * e.2.1 + 2 * n + 2)]
  let dPts : List (ℕ × ℕ) := tv.flatMap fun e =>
    [(3 * e.2.1 + 2 * n, 2 * e.2.2), (3 * e.2.1 + 2 * n + 2, 2 * e.2.2 + 1)]
  let cellPts : List (ℕ × ℕ) := tv.flatMap fun e₁ =>
    (tv.filter fun e₂ =>
      (decide (e₁.1.2 = e₂.1.2) && decide (e₁.2.1 = e₂.2.1)) ||
      (!decide (e₁.1.2 = e₂.1.2) && edgeAdjBool x.edgesH e₁.1.1 e₂.1.1)).map fun e₂ =>
      (3 * e₂.2.1 + 2 * n + 1, 3 * e₁.2.1 + 2 * n + 1)
  anchors ++ cPts ++ dPts ++ cellPts

/-! ### Structural properties of `psiTextVerts`, `psiPatternPoints`, and `psiTextPoints` -/

private theorem filter_lt_add_eq_length (x : PSIInstance) (u : ℕ) :
    ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u)).length +
    ((List.range x.n).filter fun w => decide (x.color.getD w x.k = u)).length =
    ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u + 1)).length := by
  have haux : ∀ l : List ℕ,
      (l.filter fun w => decide (x.color.getD w x.k < u)).length +
      (l.filter fun w => decide (x.color.getD w x.k = u)).length =
      (l.filter fun w => decide (x.color.getD w x.k < u + 1)).length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons]
      by_cases h1 : x.color.getD a x.k < u
      · have h2 : ¬x.color.getD a x.k = u := by omega
        have h3 : x.color.getD a x.k < u + 1 := by omega
        rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · by_cases h2 : x.color.getD a x.k = u
        · have h3 : x.color.getD a x.k < u + 1 := by omega
          rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have h3 : ¬x.color.getD a x.k < u + 1 := by omega
          rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
  exact haux (List.range x.n)

private theorem filter_lt_mono (x : PSIInstance) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u₁)).length ≤
    ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u₂)).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [← filter_lt_add_eq_length]
    omega

private theorem filter_lt_le_n (x : PSIInstance) (u : ℕ) :
    ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u)).length ≤ x.n := by
  calc ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u)).length
      ≤ (List.range x.n).length := List.length_filter_le _ _
    _ = x.n := List.length_range

private theorem psiTextVerts_length_le (x : PSIInstance) : (psiTextVerts x).length ≤ x.n := by
  have hsum : ∀ m : ℕ,
      ((List.range m).flatMap fun u =>
        let vu := (List.range x.n).filter fun w => decide (x.color.getD w x.k = u)
        let pref := ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u)).length
        (List.range vu.length).map fun r =>
          ((vu.getD r 0, u), (pref + r + 1, pref + (vu.length - r)))).length =
      ((List.range x.n).filter fun w => decide (x.color.getD w x.k < m)).length := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      exact filter_lt_add_eq_length x m
  rw [psiTextVerts, hsum x.k]
  exact filter_lt_le_n x x.k

private theorem psiTextVerts_mem_spec {x : PSIInstance} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ psiTextVerts x) :
    let vu := (List.range x.n).filter fun w => decide (x.color.getD w x.k = e.1.2)
    let pref := ((List.range x.n).filter fun w => decide (x.color.getD w x.k < e.1.2)).length
    e.1.1 < x.n ∧ e.1.2 < x.k ∧ x.color.getD e.1.1 x.k = e.1.2 ∧
    pref < e.2.1 ∧ e.2.1 ≤ pref + vu.length ∧
    pref < e.2.2 ∧ e.2.2 ≤ pref + vu.length ∧
    e.2.1 + e.2.2 = 2 * pref + vu.length + 1 ∧
    1 ≤ e.2.1 ∧ e.2.1 ≤ x.n ∧ 1 ≤ e.2.2 ∧ e.2.2 ≤ x.n ∧
    ∃ r < vu.length, e.1.1 = vu.getD r 0 ∧ e.2.1 = pref + r + 1 ∧
      e.2.2 = pref + (vu.length - r) := by
  simp only [psiTextVerts, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨u, hu, r, hr, hEq⟩ := he
  rcases e with ⟨⟨w, u'⟩, ⟨α, β⟩⟩
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  set vu := (List.range x.n).filter fun w => decide (x.color.getD w x.k = u)
  set pref := ((List.range x.n).filter fun w => decide (x.color.getD w x.k < u)).length
  have hw_mem : vu.getD r 0 ∈ vu := by
    rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
  simp only [vu, List.mem_filter, List.mem_range, decide_eq_true_eq] at hw_mem
  have hle_n : pref + vu.length ≤ x.n := by
    rw [filter_lt_add_eq_length]; exact filter_lt_le_n x (u + 1)
  dsimp only
  refine ⟨hw_mem.1, hu, hw_mem.2, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, r, hr, rfl, rfl, rfl⟩

private theorem psiTextVerts_exists_of_color {x : PSIInstance} {w u : ℕ}
    (hw : w < x.n) (hu : u < x.k) (hc : x.color.getD w x.k = u) :
    ∃ α β : ℕ, ((w, u), (α, β)) ∈ psiTextVerts x := by
  set vu := (List.range x.n).filter fun v => decide (x.color.getD v x.k = u)
  have hmem : w ∈ vu := by
    simp only [vu, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hw, hc⟩
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨((List.range x.n).filter fun v => decide (x.color.getD v x.k < u)).length + r + 1,
    ((List.range x.n).filter fun v => decide (x.color.getD v x.k < u)).length + (vu.length - r), ?_⟩
  simp only [psiTextVerts, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨u, hu, r, hr, ?_⟩
  rw [List.getD_eq_getElem _ _ hr, hget]

private theorem psiTextVerts_order_of_lt_color {x : PSIInstance} {e₁ e₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (h₁ : e₁ ∈ psiTextVerts x) (h₂ : e₂ ∈ psiTextVerts x) (hlt : e₁.1.2 < e₂.1.2) :
    e₁.2.1 < e₂.2.1 ∧ e₁.2.2 < e₂.2.2 := by
  have s₁ := psiTextVerts_mem_spec h₁
  have s₂ := psiTextVerts_mem_spec h₂
  have hpref :
      ((List.range x.n).filter fun w => decide (x.color.getD w x.k < e₁.1.2)).length +
      ((List.range x.n).filter fun w => decide (x.color.getD w x.k = e₁.1.2)).length ≤
      ((List.range x.n).filter fun w => decide (x.color.getD w x.k < e₂.1.2)).length := by
    rw [filter_lt_add_eq_length]
    exact filter_lt_mono x hlt
  omega

private theorem psiTextVerts_same_color_antitone {x : PSIInstance} {e₁ e₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (h₁ : e₁ ∈ psiTextVerts x) (h₂ : e₂ ∈ psiTextVerts x) (hc : e₁.1.2 = e₂.1.2) :
    (e₁.2.1 < e₂.2.1 ↔ e₂.2.2 < e₁.2.2) ∧ (e₁.2.1 = e₂.2.1 → e₁ = e₂) ∧
    (e₁.2.2 = e₂.2.2 → e₁ = e₂) := by
  have s₁ := psiTextVerts_mem_spec h₁
  have s₂ := psiTextVerts_mem_spec h₂
  obtain ⟨_, _, _, _, _, _, _, hsum₁, _, _, _, _, r₁, _, hw₁, hα₁, hβ₁⟩ := s₁
  obtain ⟨_, _, _, _, _, _, _, hsum₂, _, _, _, _, r₂, _, hw₂, hα₂, hβ₂⟩ := s₂
  rw [← hc] at hsum₂ hw₂ hα₂ hβ₂
  refine ⟨by omega, ?_, ?_⟩
  · intro hα
    have hr : r₁ = r₂ := by omega
    subst hr
    rcases e₁ with ⟨⟨w₁, u₁⟩, ⟨a₁, b₁⟩⟩
    rcases e₂ with ⟨⟨w₂, u₂⟩, ⟨a₂, b₂⟩⟩
    dsimp only at hc hw₁ hw₂ hα₁ hα₂ hβ₁ hβ₂
    subst hc; rw [hw₁, hw₂, hα₁, hα₂, hβ₁, hβ₂]
  · intro hβ
    have hr : r₁ = r₂ := by omega
    subst hr
    rcases e₁ with ⟨⟨w₁, u₁⟩, ⟨a₁, b₁⟩⟩
    rcases e₂ with ⟨⟨w₂, u₂⟩, ⟨a₂, b₂⟩⟩
    dsimp only at hc hw₁ hw₂ hα₁ hα₂ hβ₁ hβ₂
    subst hc; rw [hw₁, hw₂, hα₁, hα₂, hβ₁, hβ₂]

private theorem psiTextVerts_alpha_inj {x : PSIInstance} {e₁ e₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (h₁ : e₁ ∈ psiTextVerts x) (h₂ : e₂ ∈ psiTextVerts x) (h : e₁.2.1 = e₂.2.1) : e₁ = e₂ := by
  rcases lt_trichotomy e₁.1.2 e₂.1.2 with hlt | heq | hgt
  · have := (psiTextVerts_order_of_lt_color h₁ h₂ hlt).1; omega
  · exact (psiTextVerts_same_color_antitone h₁ h₂ heq).2.1 h
  · have := (psiTextVerts_order_of_lt_color h₂ h₁ hgt).1; omega

private theorem psiTextVerts_beta_inj {x : PSIInstance} {e₁ e₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (h₁ : e₁ ∈ psiTextVerts x) (h₂ : e₂ ∈ psiTextVerts x) (h : e₁.2.2 = e₂.2.2) : e₁ = e₂ := by
  rcases lt_trichotomy e₁.1.2 e₂.1.2 with hlt | heq | hgt
  · have := (psiTextVerts_order_of_lt_color h₁ h₂ hlt).2; omega
  · exact (psiTextVerts_same_color_antitone h₁ h₂ heq).2.2 h
  · have := (psiTextVerts_order_of_lt_color h₂ h₁ hgt).2; omega

private theorem psiTextVerts_nodup (x : PSIInstance) : (psiTextVerts x).Nodup := by
  unfold psiTextVerts
  rw [List.nodup_flatMap]
  refine ⟨fun u hu => ?_, ?_⟩
  · refine List.Nodup.map ?_ List.nodup_range
    intro r₁ r₂ h
    simp only [Prod.mk.injEq] at h
    omega
  · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro u₁ u₂ _ _ hlt e he₁ he₂
    simp only [List.mem_map, List.mem_range] at he₁ he₂
    obtain ⟨_, _, rfl⟩ := he₁
    obtain ⟨_, _, heq⟩ := he₂
    simp only [Prod.mk.injEq] at heq
    omega

/-- `psiPatternPoints x` is duplicate-free. -/
theorem psiPatternPoints_nodup (x : PSIInstance) : (psiPatternPoints x).Nodup := by
  set k := x.k
  set anchors : List (ℕ × ℕ) := [(1, 2 * k + 2), (2 * k + 2, 1)]
  set aPts : List (ℕ × ℕ) := (List.range k).flatMap fun u =>
    [(2 * (u + 1), 3 * (u + 1) + 2 * k), (2 * (u + 1) + 1, 3 * (u + 1) + 2 * k + 2)]
  set bPts : List (ℕ × ℕ) := (List.range k).flatMap fun u =>
    [(3 * (u + 1) + 2 * k, 2 * (u + 1)), (3 * (u + 1) + 2 * k + 2, 2 * (u + 1) + 1)]
  set cellPts : List (ℕ × ℕ) := (List.range k).flatMap fun u =>
    ((List.range k).filter fun v => decide (u = v) || edgeAdjBool x.edgesG u v).map fun v =>
      (3 * (v + 1) + 2 * k + 1, 3 * (u + 1) + 2 * k + 1)
  have hnd_anc : anchors.Nodup := by simp [anchors]
  have hnd_a : aPts.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => by simp, List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range⟩
    intro u₁ u₂ _ _ hlt p hp₁ hp₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega
  have hnd_b : bPts.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => by simp, List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range⟩
    intro u₁ u₂ _ _ hlt p hp₁ hp₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega
  have hnd_c : cellPts.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => List.Nodup.map (fun v₁ v₂ h => by simp at h; omega)
      (List.nodup_range.filter _), List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range⟩
    intro u₁ u₂ _ _ hlt p hp₁ hp₂
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨v₁, _, rfl⟩ := hp₁
    obtain ⟨v₂, _, h⟩ := hp₂
    simp only [Prod.mk.injEq] at h
    omega
  have ha_range : ∀ p ∈ aPts, 2 ≤ p.1 ∧ p.1 ≤ 2 * k + 1 ∧ 2 * k + 3 ≤ p.2 := by
    intro p hp
    simp only [aPts, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    obtain ⟨u, hu, rfl | rfl⟩ := hp <;> dsimp <;> omega
  have hb_range : ∀ p ∈ bPts, 2 * k + 3 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 * k + 1 := by
    intro p hp
    simp only [bPts, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    obtain ⟨u, hu, rfl | rfl⟩ := hp <;> dsimp <;> omega
  have hc_range : ∀ p ∈ cellPts, 2 * k + 4 ≤ p.1 ∧ 2 * k + 4 ≤ p.2 := by
    intro p hp
    simp only [cellPts, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hp
    obtain ⟨u, _, v, _, rfl⟩ := hp; dsimp; omega
  have hanc_range : ∀ p ∈ anchors, p.1 = 1 ∨ p.2 = 1 := by
    intro p hp; simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  change (anchors ++ aPts ++ bPts ++ cellPts).Nodup
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hnd_anc, hnd_a, fun p hp q hq h => by
    subst h; have := hanc_range p hp; have := ha_range p hq; omega⟩, hnd_b, fun p hp q hq h => by
    subst h; simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · have := hanc_range p hp; have := hb_range p hq; omega
    · have := ha_range p hp; have := hb_range p hq; omega⟩, hnd_c, fun p hp q hq h => by
    subst h; simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · have := hanc_range p hp; have := hc_range p hq; omega
    · have := ha_range p hp; have := hc_range p hq; omega
    · have := hb_range p hp; have := hc_range p hq; omega⟩

/-- `psiTextPoints x` is duplicate-free. -/
theorem psiTextPoints_nodup (x : PSIInstance) : (psiTextPoints x).Nodup := by
  set n := x.n
  set tv := psiTextVerts x
  set anchors : List (ℕ × ℕ) := [(1, 2 * n + 2), (2 * n + 2, 1)]
  set cPts : List (ℕ × ℕ) := tv.flatMap fun e =>
    [(2 * e.2.2, 3 * e.2.1 + 2 * n), (2 * e.2.2 + 1, 3 * e.2.1 + 2 * n + 2)]
  set dPts : List (ℕ × ℕ) := tv.flatMap fun e =>
    [(3 * e.2.1 + 2 * n, 2 * e.2.2), (3 * e.2.1 + 2 * n + 2, 2 * e.2.2 + 1)]
  set cellPts : List (ℕ × ℕ) := tv.flatMap fun e₁ =>
    (tv.filter fun e₂ =>
      (decide (e₁.1.2 = e₂.1.2) && decide (e₁.2.1 = e₂.2.1)) ||
      (!decide (e₁.1.2 = e₂.1.2) && edgeAdjBool x.edgesH e₁.1.1 e₂.1.1)).map fun e₂ =>
      (3 * e₂.2.1 + 2 * n + 1, 3 * e₁.2.1 + 2 * n + 1)
  have hnd_tv := psiTextVerts_nodup x
  have hnd_anc : anchors.Nodup := by simp [anchors]
  have hnd_c : cPts.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => by simp, List.Pairwise.imp_of_mem ?_ hnd_tv⟩
    intro e₁ e₂ h₁ h₂ hne p hp₁ hp₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
      simp only [Prod.mk.injEq] at h
    · exact hne (psiTextVerts_beta_inj h₁ h₂ (by omega))
    · omega
    · omega
    · exact hne (psiTextVerts_beta_inj h₁ h₂ (by omega))
  have hnd_d : dPts.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => by simp, List.Pairwise.imp_of_mem ?_ hnd_tv⟩
    intro e₁ e₂ h₁ h₂ hne p hp₁ hp₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
      simp only [Prod.mk.injEq] at h
    · exact hne (psiTextVerts_beta_inj h₁ h₂ (by omega))
    · omega
    · omega
    · exact hne (psiTextVerts_beta_inj h₁ h₂ (by omega))
  have hnd_cell : cellPts.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e₁ _ => ?_, List.Pairwise.imp_of_mem ?_ hnd_tv⟩
    · refine List.Nodup.map_on (fun a ha b hb heq => ?_) (hnd_tv.filter _)
      simp only [List.mem_filter] at ha hb
      simp only [Prod.mk.injEq] at heq
      exact psiTextVerts_alpha_inj ha.1 hb.1 (by omega)
    · intro e₁ e₂ h₁ h₂ hne p hp₁ hp₂
      simp only [List.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h⟩ := hp₂
      simp only [Prod.mk.injEq] at h
      exact hne (psiTextVerts_alpha_inj h₁ h₂ (by omega))
  have hc_range : ∀ p ∈ cPts, 2 ≤ p.1 ∧ p.1 ≤ 2 * n + 1 ∧ 2 * n + 3 ≤ p.2 := by
    intro p hp
    simp only [cPts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨e, he, rfl | rfl⟩ := hp
    · have s := psiTextVerts_mem_spec he; dsimp; omega
    · have s := psiTextVerts_mem_spec he; dsimp; omega
  have hd_range : ∀ p ∈ dPts, 2 * n + 3 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 * n + 1 := by
    intro p hp
    simp only [dPts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨e, he, rfl | rfl⟩ := hp
    · have s := psiTextVerts_mem_spec he; dsimp; omega
    · have s := psiTextVerts_mem_spec he; dsimp; omega
  have hcell_range : ∀ p ∈ cellPts, 2 * n + 4 ≤ p.1 ∧ 2 * n + 4 ≤ p.2 := by
    intro p hp
    simp only [cellPts, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
    obtain ⟨e₁, he₁, e₂, ⟨he₂, _⟩, rfl⟩ := hp
    have s₁ := psiTextVerts_mem_spec he₁
    have s₂ := psiTextVerts_mem_spec he₂
    dsimp; omega
  have hanc_range : ∀ p ∈ anchors, p.1 = 1 ∨ p.2 = 1 := by
    intro p hp; simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  change (anchors ++ cPts ++ dPts ++ cellPts).Nodup
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hnd_anc, hnd_c, fun p hp q hq h => by
    subst h; have := hanc_range p hp; have := hc_range p hq; omega⟩, hnd_d, fun p hp q hq h => by
    subst h; simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · have := hanc_range p hp; have := hd_range p hq; omega
    · have := hc_range p hp; have := hd_range p hq; omega⟩, hnd_cell, fun p hp q hq h => by
    subst h; simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · have := hanc_range p hp; have := hcell_range p hq; omega
    · have := hc_range p hp; have := hcell_range p hq; omega
    · have := hd_range p hp; have := hcell_range p hq; omega⟩

/-- Exact cardinality of `psiPatternPoints x`: `2 + 5 * x.k + 2 * x.numEdgesG`. -/
theorem psiPatternPoints_length (x : PSIInstance) :
    (psiPatternPoints x).length = 2 + 5 * x.k + 2 * x.numEdgesG := by
  classical
  set k := x.k
  have ha_len : ((List.range k).flatMap fun u =>
      [(2 * (u + 1), 3 * (u + 1) + 2 * k),
       (2 * (u + 1) + 1, 3 * (u + 1) + 2 * k + 2)]).length = 2 * k := by
    rw [List.length_flatMap]
    simp [List.sum_replicate]
    ring
  have hb_len : ((List.range k).flatMap fun u =>
      [(3 * (u + 1) + 2 * k, 2 * (u + 1)),
       (3 * (u + 1) + 2 * k + 2, 2 * (u + 1) + 1)]).length = 2 * k := by
    rw [List.length_flatMap]
    simp [List.sum_replicate]
    ring
  have hcell_len : ((List.range k).flatMap fun u =>
      ((List.range k).filter fun v => decide (u = v) || edgeAdjBool x.edgesG u v).map fun v =>
        (3 * (v + 1) + 2 * k + 1, 3 * (u + 1) + 2 * k + 1)).length = k + 2 * x.numEdgesG := by
    let P : Fin k × Fin k → Prop := fun p => p.1 = p.2 ∨ edgeAdj x.edgesG p.1.val p.2.val
    let S := (Finset.univ : Finset (Fin k × Fin k)).filter P
    have hcard_S : S.card = k + 2 * x.numEdgesG := by
      let S_eq := (Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 = p.2
      let S_lt := (Finset.univ : Finset (Fin k × Fin k)).filter
        fun p => p.1.val < p.2.val ∧ edgeAdj x.edgesG p.1.val p.2.val
      let S_gt := (Finset.univ : Finset (Fin k × Fin k)).filter
        fun p => p.2.val < p.1.val ∧ edgeAdj x.edgesG p.1.val p.2.val
      have hU : S = S_eq ∪ (S_lt ∪ S_gt) := by
        ext ⟨u, v⟩
        simp only [S, S_eq, S_lt, S_gt, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | hadj)
          · exact Or.inl rfl
          · right
            rcases lt_or_gt_of_ne hadj.1 with h | h
            · exact Or.inl ⟨h, hadj⟩
            · exact Or.inr ⟨h, hadj⟩
        · rintro (rfl | ⟨_, hadj⟩ | ⟨_, hadj⟩)
          · exact Or.inl rfl
          · exact Or.inr hadj
          · exact Or.inr hadj
      have hd1 : Disjoint S_eq (S_lt ∪ S_gt) := by
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        subst h1; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hd2 : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hc_eq : S_eq.card = k := by
        have : S_eq = Finset.univ.image (fun u : Fin k => (u, u)) := by
          ext ⟨u, v⟩; simp [S_eq, eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
        simp
      have hc_gt : S_gt.card = S_lt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, edgeAdj_symm hp.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro ⟨u, v⟩ hp
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨(v, u), ?_, rfl⟩
          simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hp.1, edgeAdj_symm hp.2⟩
      rw [hU, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hc_eq, hc_gt]
      change k + (x.numEdgesG + x.numEdgesG) = k + 2 * x.numEdgesG
      omega
    rw [← hcard_S, List.length_flatMap]
    have hsum_range : ∀ (m : ℕ) (f : ℕ → ℕ),
        ((List.range m).map f).sum = ∑ u ∈ Finset.range m, f u := by
      intro m f; induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
          Finset.sum_range_succ]; simp
    rw [hsum_range]
    have hcard_split : S.card = ∑ u : Fin k,
        ((Finset.univ : Finset (Fin k)).filter fun v => P (u, v)).card := by
      have : S = Finset.univ.biUnion fun u : Fin k =>
          ((Finset.univ : Finset (Fin k)).filter fun v => P (u, v)).image (fun v => (u, v)) := by
        ext ⟨u, v⟩; simp [S]
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, h⟩ := h2
        exact hne (Prod.mk.inj h).1.symm
    rw [hcard_split, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [List.length_map]
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun (v : ℕ) hv => ⟨v, (List.mem_range.mp (List.mem_filter.mp
      (List.mem_toFinset.mp hv)).1)⟩) ?_ ?_ ?_
    · intro v hv
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq, edgeAdjBool_eq_true] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      rcases hv.2 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr h
    · intro v₁ _ v₂ _ h; exact congrArg Fin.val h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hv
      refine ⟨v.val, ?_, Fin.ext rfl⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq, edgeAdjBool_eq_true]
      refine ⟨v.isLt, ?_⟩
      rcases hv with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr h
  unfold psiPatternPoints
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [ha_len, hb_len, hcell_len]
  omega

/-- Upper bound on the length of `psiTextPoints x`: at most `(x.n + 2) ^ 2`. -/
theorem psiTextPoints_length_le (x : PSIInstance) : (psiTextPoints x).length ≤ (x.n + 2) ^ 2 := by
  set tv := psiTextVerts x
  have htv : tv.length ≤ x.n := psiTextVerts_length_le x
  have hc_len : (tv.flatMap fun e =>
      [(2 * e.2.2, 3 * e.2.1 + 2 * x.n), (2 * e.2.2 + 1, 3 * e.2.1 + 2 * x.n + 2)]).length =
      2 * tv.length := by
    rw [List.length_flatMap]; simp [List.sum_replicate]; ring
  have hd_len : (tv.flatMap fun e =>
      [(3 * e.2.1 + 2 * x.n, 2 * e.2.2), (3 * e.2.1 + 2 * x.n + 2, 2 * e.2.2 + 1)]).length =
      2 * tv.length := by
    rw [List.length_flatMap]; simp [List.sum_replicate]; ring
  have hcell_len : (tv.flatMap fun e₁ =>
      (tv.filter fun e₂ =>
        (decide (e₁.1.2 = e₂.1.2) && decide (e₁.2.1 = e₂.2.1)) ||
        (!decide (e₁.1.2 = e₂.1.2) && edgeAdjBool x.edgesH e₁.1.1 e₂.1.1)).map fun e₂ =>
        (3 * e₂.2.1 + 2 * x.n + 1, 3 * e₁.2.1 + 2 * x.n + 1)).length ≤ tv.length * tv.length := by
    rw [List.length_flatMap]
    have hle : ∀ l : List ((ℕ × ℕ) × (ℕ × ℕ)),
        (l.map fun e₁ =>
          ((tv.filter fun e₂ =>
            (decide (e₁.1.2 = e₂.1.2) && decide (e₁.2.1 = e₂.2.1)) ||
            (!decide (e₁.1.2 = e₂.1.2) && edgeAdjBool x.edgesH e₁.1.1 e₂.1.1)).map fun e₂ =>
            (3 * e₂.2.1 + 2 * x.n + 1, 3 * e₁.2.1 + 2 * x.n + 1)).length).sum ≤
        l.length * tv.length := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have hf : ((tv.filter fun e₂ =>
            (decide (a.1.2 = e₂.1.2) && decide (a.2.1 = e₂.2.1)) ||
            (!decide (a.1.2 = e₂.1.2) && edgeAdjBool x.edgesH a.1.1 e₂.1.1)).map fun e₂ =>
            (3 * e₂.2.1 + 2 * x.n + 1, 3 * a.2.1 + 2 * x.n + 1)).length ≤ tv.length := by
          rw [List.length_map]
          exact List.length_filter_le _ tv
        exact (Nat.add_le_add hf ih).trans (by rw [Nat.add_comm, ← Nat.succ_mul])
    exact hle tv
  unfold psiTextPoints
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hc_len, hd_len]
  nlinarith

/-! ### The `PSI → Left PPM` reduction `psiToLPPM` and its correctness -/

/-- The reduction from `PSI` to `Left PPM` (`main.tex` lines 319–410): for `k = 0`, emit the
trivial yes-instance `(1, 1)`; otherwise emit the clockwise-rotated reductions of
`psiPatternPoints x` and `psiTextPoints x`. -/
noncomputable def psiToLPPM (x : PSIInstance) : PermPair :=
  if x.k = 0 then
    ⟨increasingPerm 1, increasingPerm 1⟩
  else
    ⟨cwReduction (psiPatternPoints x) (psiPatternPoints_nodup x),
     cwReduction (psiTextPoints x) (psiTextPoints_nodup x)⟩

/-- Exact pattern length of `psiToLPPM x` when `1 ≤ x.k`. -/
theorem psiToLPPM_patternLen_eq {x : PSIInstance} (hk : 1 ≤ x.k) :
    (psiToLPPM x).patternLen = 2 + 5 * x.k + 2 * x.numEdgesG := by
  have hne : x.k ≠ 0 := by omega
  rw [PermPair.patternLen_eq_len]
  unfold psiToLPPM
  simp only [hne, ↓reduceIte, cwReduction_len]
  exact psiPatternPoints_length x

/-- Pattern length of `psiToLPPM x` when `x.k = 0` is `1`. -/
theorem psiToLPPM_patternLen_zero {x : PSIInstance} (hk : x.k = 0) :
    (psiToLPPM x).patternLen = 1 := by
  simp [psiToLPPM, hk]

/-- Text length of `psiToLPPM x` when `x.k = 0` is `1`. -/
theorem psiToLPPM_textLen_zero {x : PSIInstance} (hk : x.k = 0) :
    (psiToLPPM x).textLen = 1 := by
  simp [psiToLPPM, hk]

/-- List representations of the pattern and text produced by `psiToLPPM`. -/
theorem psiToLPPM_toList (x : PSIInstance) :
    ((psiToLPPM x).pattern.toList, (psiToLPPM x).text.toList) =
      if decide (x.k = 0) then ([0], [0])
      else (cwReductionList (psiPatternPoints x), cwReductionList (psiTextPoints x)) := by
  by_cases hk : x.k = 0
  · simp [psiToLPPM, hk, increasingPerm_toList]
  · simp [psiToLPPM, hk, cwReduction_toList]

/-- Pattern length bound of `psiToLPPM x` in terms of `x.k` alone: `≤ 2 + 5 * x.k + x.k * x.k`. -/
theorem psiToLPPM_patternLen_le_sq (x : PSIInstance) :
    (psiToLPPM x).patternLen ≤ 2 + 5 * x.k + x.k * x.k := by
  by_cases hk : x.k = 0
  · simp [psiToLPPM, hk]
  · rw [psiToLPPM_patternLen_eq (by omega)]
    have hedge : 2 * x.numEdgesG ≤ x.k * x.k := by
      classical
      let S_lt := (Finset.univ : Finset (Fin x.k × Fin x.k)).filter
        fun p => p.1.val < p.2.val ∧ edgeAdj x.edgesG p.1.val p.2.val
      let S_gt := (Finset.univ : Finset (Fin x.k × Fin x.k)).filter
        fun p => p.2.val < p.1.val ∧ edgeAdj x.edgesG p.1.val p.2.val
      have hdisj : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hcg : S_gt.card = S_lt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => by
            simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, edgeAdj_symm hp.2⟩)
          (fun a _ b _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun p hp => by
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp.1, edgeAdj_symm hp.2⟩)
      have hle : (S_lt ∪ S_gt).card ≤ (Finset.univ : Finset (Fin x.k × Fin x.k)).card :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, hcg, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] at hle
      change 2 * S_lt.card ≤ x.k * x.k
      omega
    omega

/-- Text length bound of `psiToLPPM x`: at most `(x.n + 2) ^ 2`. -/
theorem psiToLPPM_textLen_le (x : PSIInstance) :
    (psiToLPPM x).textLen ≤ (x.n + 2) ^ 2 := by
  by_cases hk : x.k = 0
  · simp only [psiToLPPM, hk, ↓reduceIte, PermPair.textLen_mk, increasingPerm_len]
    exact Nat.one_le_pow 2 (x.n + 2) (by omega)
  · simp only [psiToLPPM, hk, ↓reduceIte, PermPair.textLen_mk, cwReduction_len]
    exact psiTextPoints_length_le x

/-! #### Abstract pigeonhole lemma for monotone sequences in `k` color buckets -/

private theorem monotone_bucket_coloring {k : ℕ} {α : Type*} (col : α → ℕ) (lt : α → α → Prop)
    (hcol_lt : ∀ a, col a < k)
    (hcol_mono : ∀ a b, lt a b → col a ≤ col b)
    (hbucket : ∀ c < k, ∀ a b d, col a = c → col b = c → col d = c →
      lt a b → lt b d → False)
    (seq : Fin (2 * k) → α)
    (hseq : ∀ i j : Fin (2 * k), i < j → lt (seq i) (seq j)) :
    ∀ u (hu : u < k),
      col (seq ⟨2 * u, by omega⟩) = u ∧ col (seq ⟨2 * u + 1, by omega⟩) = u := by
  have hstep : ∀ i (hi : i + 2 < 2 * k),
      col (seq ⟨i, by omega⟩) < col (seq ⟨i + 2, hi⟩) := by
    intro i hi
    have h1 : col (seq ⟨i, by omega⟩) ≤ col (seq ⟨i + 1, by omega⟩) :=
      hcol_mono _ _ (hseq ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Fin.lt_def]))
    have h2 : col (seq ⟨i + 1, by omega⟩) ≤ col (seq ⟨i + 2, hi⟩) :=
      hcol_mono _ _ (hseq ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ (by simp [Fin.lt_def]))
    by_contra hge
    have heq1 : col (seq ⟨i, by omega⟩) = col (seq ⟨i + 1, by omega⟩) := by omega
    have heq2 : col (seq ⟨i + 2, hi⟩) = col (seq ⟨i + 1, by omega⟩) := by omega
    exact hbucket (col (seq ⟨i + 1, by omega⟩)) (hcol_lt _)
      (seq ⟨i, by omega⟩) (seq ⟨i + 1, by omega⟩) (seq ⟨i + 2, hi⟩)
      heq1 rfl heq2
      (hseq ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Fin.lt_def]))
      (hseq ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ (by simp [Fin.lt_def]))
  have hlo : ∀ u (hu : u < k), u ≤ col (seq ⟨2 * u, by omega⟩) := by
    intro u
    induction u with
    | zero => intro _; omega
    | succ u ih =>
      intro hu
      have h1 := ih (by omega)
      have h2 := hstep (2 * u) (by omega)
      have hidx : (⟨2 * u + 2, by omega⟩ : Fin (2 * k)) = ⟨2 * (u + 1), by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [hidx] at h2
      omega
  have hhi : ∀ d (hd : d < k), col (seq ⟨2 * (k - 1 - d) + 1, by omega⟩) ≤ k - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro _
      have := hcol_lt (seq ⟨2 * (k - 1 - 0) + 1, by omega⟩)
      omega
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep (2 * (k - 1 - (d + 1)) + 1) (by omega)
      have heq_idx : (⟨2 * (k - 1 - (d + 1)) + 1 + 2, by omega⟩ : Fin (2 * k)) =
          ⟨2 * (k - 1 - d) + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [heq_idx] at h2
      omega
  intro u hu
  have h1 := hlo u hu
  have h2 := hhi (k - 1 - u) (by omega)
  have heq_idx : (⟨2 * (k - 1 - (k - 1 - u)) + 1, by omega⟩ : Fin (2 * k)) =
      ⟨2 * u + 1, by omega⟩ := Fin.ext (by simp only; omega)
  rw [heq_idx] at h2
  have h3 : col (seq ⟨2 * u, by omega⟩) ≤ col (seq ⟨2 * u + 1, by omega⟩) :=
    hcol_mono _ _ (hseq ⟨2 * u, by omega⟩ ⟨2 * u + 1, by omega⟩ (by simp [Fin.lt_def]))
  omega

private theorem psiToLPPM_complete {x : PSIInstance} (hk : 1 ≤ x.k) (hPSI : x ∈ PSI) :
    psiToLPPM x ∈ LPPM := by
  have hkne : x.k ≠ 0 := by omega
  set P := psiPatternPoints x
  set T := psiTextPoints x
  have hndP := psiPatternPoints_nodup x
  have hndT := psiTextPoints_nodup x
  obtain ⟨φ, hcol, hedge⟩ := hPSI
  have hex_vert (u : ℕ) (hu : u < x.k) :
      ∃ α β, (((φ ⟨u, hu⟩).val, u), (α, β)) ∈ psiTextVerts x :=
    psiTextVerts_exists_of_color (φ ⟨u, hu⟩).isLt hu (hcol ⟨u, hu⟩)
  choose αFn βFn hVert using hex_vert
  have hVert_spec (u : ℕ) (hu : u < x.k) := psiTextVerts_mem_spec (hVert u hu)
  have hα_mono : ∀ u₁ u₂ (h₁ : u₁ < x.k) (h₂ : u₂ < x.k), u₁ < u₂ → αFn u₁ h₁ < αFn u₂ h₂ :=
    fun u₁ u₂ h₁ h₂ hlt => (psiTextVerts_order_of_lt_color (hVert u₁ h₁) (hVert u₂ h₂) hlt).1
  have hβ_mono : ∀ u₁ u₂ (h₁ : u₁ < x.k) (h₂ : u₂ < x.k), u₁ < u₂ → βFn u₁ h₁ < βFn u₂ h₂ :=
    fun u₁ u₂ h₁ h₂ hlt => (psiTextVerts_order_of_lt_color (hVert u₁ h₁) (hVert u₂ h₂) hlt).2
  let coordMap (c : ℕ) : ℕ :=
    if c = 1 then 1
    else if h1 : 2 ≤ c ∧ c ≤ 2 * x.k + 1 then
      2 * βFn (c / 2 - 1) (by omega) + c % 2
    else if c = 2 * x.k + 2 then 2 * x.n + 2
    else if h2 : 2 * x.k + 3 ≤ c ∧ c ≤ 5 * x.k + 2 then
      3 * αFn ((c - 2 * x.k) / 3 - 1) (by omega) + 2 * x.n + (c - 2 * x.k) % 3
    else 0
  have hcm_1 : coordMap 1 = 1 := by simp [coordMap]
  have hcm_2k2 : coordMap (2 * x.k + 2) = 2 * x.n + 2 := by
    have h1 : 2 * x.k + 2 ≠ 1 := by omega
    have h2 : ¬(2 ≤ 2 * x.k + 2 ∧ 2 * x.k + 2 ≤ 2 * x.k + 1) := by omega
    simp only [coordMap, h1, h2, ↓reduceIte, ↓reduceDIte]
  have hcm_A (u : ℕ) (hu : u < x.k) (r : ℕ) (hr : r ≤ 1) :
      coordMap (2 * (u + 1) + r) = 2 * βFn u hu + r := by
    have h1 : 2 * (u + 1) + r ≠ 1 := by omega
    have h2a : 2 ≤ 2 * (u + 1) + r := by omega
    have h2b : 2 * (u + 1) + r ≤ 2 * x.k + 1 := by omega
    have hd : (2 * (u + 1) + r) / 2 - 1 = u := by omega
    have hm : (2 * (u + 1) + r) % 2 = r := by omega
    dsimp only [coordMap]
    simp only [h1, h2a, h2b, and_self, ↓reduceIte, ↓reduceDIte]
    have hβ : βFn ((2 * (u + 1) + r) / 2 - 1) (by omega) = βFn u hu := by
      congr 1
    rw [hβ, hm]
  have hcm_B (u : ℕ) (hu : u < x.k) (r : ℕ) (hr : r ≤ 2) :
      coordMap (3 * (u + 1) + 2 * x.k + r) = 3 * αFn u hu + 2 * x.n + r := by
    have h1 : 3 * (u + 1) + 2 * x.k + r ≠ 1 := by omega
    have h2 : ¬(2 ≤ 3 * (u + 1) + 2 * x.k + r ∧ 3 * (u + 1) + 2 * x.k + r ≤ 2 * x.k + 1) := by
      omega
    have h3 : 3 * (u + 1) + 2 * x.k + r ≠ 2 * x.k + 2 := by omega
    have h4a : 2 * x.k + 3 ≤ 3 * (u + 1) + 2 * x.k + r := by omega
    have h4b : 3 * (u + 1) + 2 * x.k + r ≤ 5 * x.k + 2 := by omega
    have hd : (3 * (u + 1) + 2 * x.k + r - 2 * x.k) / 3 - 1 = u := by omega
    have hm : (3 * (u + 1) + 2 * x.k + r - 2 * x.k) % 3 = r := by omega
    dsimp only [coordMap]
    simp only [h1, h2, h3, h4a, h4b, and_self, ↓reduceIte, ↓reduceDIte]
    have hα : αFn ((3 * (u + 1) + 2 * x.k + r - 2 * x.k) / 3 - 1) (by omega) = αFn u hu := by
      congr 1
    rw [hα, hm]
  have hcm_strictMono : ∀ a b, 1 ≤ a → b ≤ 5 * x.k + 2 → a < b → coordMap a < coordMap b := by
    intro a b ha hb hab
    have hβ_bd (u : ℕ) (hu : u < x.k) : 1 ≤ βFn u hu ∧ βFn u hu ≤ x.n := by
      rcases hVert_spec u hu with ⟨_, _, _, _, _, _, _, _, _, _, hβ1, hβn, _⟩
      exact ⟨hβ1, hβn⟩
    have hα_bd (u : ℕ) (hu : u < x.k) : 1 ≤ αFn u hu ∧ αFn u hu ≤ x.n := by
      rcases hVert_spec u hu with ⟨_, _, _, _, _, _, _, _, hα1, hαn, _, _, _⟩
      exact ⟨hα1, hαn⟩
    dsimp only [coordMap]
    split_ifs with ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 ha5 hb5 ha6 hb6 ha7 hb7 ha8
    all_goals try omega
    · have := hβ_bd (b / 2 - 1) (by omega); omega
    · have := hα_bd ((b - 2 * x.k) / 3 - 1) (by omega); omega
    · by_cases hu : a / 2 - 1 = b / 2 - 1
      · have hβeq : βFn (a / 2 - 1) (by omega) = βFn (b / 2 - 1) (by omega) := by congr 1
        rw [hβeq]; omega
      · have hlt : a / 2 - 1 < b / 2 - 1 := by omega
        have := hβ_mono (a / 2 - 1) (b / 2 - 1) (by omega) (by omega) hlt
        omega
    · have := hβ_bd (a / 2 - 1) (by omega); omega
    · have := hβ_bd (a / 2 - 1) (by omega)
      have := hα_bd ((b - 2 * x.k) / 3 - 1) (by omega); omega
    · have := hα_bd ((b - 2 * x.k) / 3 - 1) (by omega); omega
    · by_cases hu : (a - 2 * x.k) / 3 - 1 = (b - 2 * x.k) / 3 - 1
      · have hαeq : αFn ((a - 2 * x.k) / 3 - 1) (by omega) =
            αFn ((b - 2 * x.k) / 3 - 1) (by omega) := by congr 1
        rw [hαeq]; omega
      · have hlt : (a - 2 * x.k) / 3 - 1 < (b - 2 * x.k) / 3 - 1 := by omega
        have := hα_mono ((a - 2 * x.k) / 3 - 1) ((b - 2 * x.k) / 3 - 1) (by omega) (by omega) hlt
        omega
  have hP_bd : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ 5 * x.k + 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 5 * x.k + 2 := by
    intro p hp
    simp only [P, psiPatternPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hp
    rcases hp with (((rfl | rfl) | ⟨u, hu, rfl | rfl⟩) | ⟨u, hu, rfl | rfl⟩) |
      ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ <;> dsimp <;> omega
  have hmap_mem : ∀ p ∈ P, (coordMap p.1, coordMap p.2) ∈ T := by
    intro p hp
    simp only [P, psiPatternPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq, edgeAdjBool_eq_true] at hp
    simp only [T, psiTextPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_filter]
    rcases hp with (((rfl | rfl) | ⟨u, hu, rfl | rfl⟩) | ⟨u, hu, rfl | rfl⟩) |
      ⟨u, hu, v, ⟨hv, hcond⟩, rfl⟩
    · left; left; left; left; rw [hcm_1, hcm_2k2]
    · left; left; left; right; rw [hcm_1, hcm_2k2]
    · left; left; right
      refine ⟨(((φ ⟨u, hu⟩).val, u), (αFn u hu, βFn u hu)), hVert u hu, Or.inl ?_⟩
      have hA0 := hcm_A u hu 0 (by omega); simp only [Nat.add_zero] at hA0
      have hB0 := hcm_B u hu 0 (by omega); simp only [Nat.add_zero] at hB0
      dsimp only; rw [hA0, hB0]
    · left; left; right
      refine ⟨(((φ ⟨u, hu⟩).val, u), (αFn u hu, βFn u hu)), hVert u hu, Or.inr ?_⟩
      dsimp only; rw [hcm_A u hu 1 (by omega), hcm_B u hu 2 (by omega)]
    · left; right
      refine ⟨(((φ ⟨u, hu⟩).val, u), (αFn u hu, βFn u hu)), hVert u hu, Or.inl ?_⟩
      have hA0 := hcm_A u hu 0 (by omega); simp only [Nat.add_zero] at hA0
      have hB0 := hcm_B u hu 0 (by omega); simp only [Nat.add_zero] at hB0
      dsimp only; rw [hB0, hA0]
    · left; right
      refine ⟨(((φ ⟨u, hu⟩).val, u), (αFn u hu, βFn u hu)), hVert u hu, Or.inr ?_⟩
      dsimp only; rw [hcm_B u hu 2 (by omega), hcm_A u hu 1 (by omega)]
    · right
      refine ⟨(((φ ⟨u, hu⟩).val, u), (αFn u hu, βFn u hu)), hVert u hu,
        (((φ ⟨v, hv⟩).val, v), (αFn v hv, βFn v hv)), ⟨hVert v hv, ?_⟩, ?_⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, edgeAdjBool_eq_true]
        rcases hcond with rfl | hadj
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hadj.1, hedge ⟨u, hu⟩ ⟨v, hv⟩ hadj⟩
      · dsimp only; rw [hcm_B v hv 1 (by omega), hcm_B u hu 1 (by omega)]
  have hpres_ltX {p q : ℕ × ℕ} (hp : p ∈ P) (hq : q ∈ P) :
      ltX (coordMap p.1, coordMap p.2) (coordMap q.1, coordMap q.2) ↔ ltX p q := by
    have bp := hP_bd p hp; have bq := hP_bd q hq
    simp only [ltX_iff]
    constructor
    · rintro (hx | ⟨hx, hy⟩)
      · left; by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
        · have := hcm_strictMono q.1 p.1 bq.1 bp.2.1 hlt; omega
        · rw [heq] at hx; exact lt_irrefl _ hx
      · right
        have hx' : p.1 = q.1 := by
          rcases lt_trichotomy p.1 q.1 with h | h | h
          · have := hcm_strictMono p.1 q.1 bp.1 bq.2.1 h; omega
          · exact h
          · have := hcm_strictMono q.1 p.1 bq.1 bp.2.1 h; omega
        refine ⟨hx', ?_⟩
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
        · have := hcm_strictMono q.2 p.2 bq.2.2.1 bp.2.2.2 hlt; omega
        · rw [heq] at hy; exact lt_irrefl _ hy
    · rintro (hx | ⟨hx, hy⟩)
      · exact Or.inl (hcm_strictMono p.1 q.1 bp.1 bq.2.1 hx)
      · exact Or.inr ⟨congrArg coordMap hx, hcm_strictMono p.2 q.2 bp.2.2.1 bq.2.2.2 hy⟩
  have hpres_ltY {p q : ℕ × ℕ} (hp : p ∈ P) (hq : q ∈ P) :
      ltY (coordMap p.1, coordMap p.2) (coordMap q.1, coordMap q.2) ↔ ltY p q := by
    have bp := hP_bd p hp; have bq := hP_bd q hq
    simp only [ltY_iff]
    constructor
    · rintro (hy | ⟨hy, hx⟩)
      · left; by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
        · have := hcm_strictMono q.2 p.2 bq.2.2.1 bp.2.2.2 hlt; omega
        · rw [heq] at hy; exact lt_irrefl _ hy
      · right
        have hy' : p.2 = q.2 := by
          rcases lt_trichotomy p.2 q.2 with h | h | h
          · have := hcm_strictMono p.2 q.2 bp.2.2.1 bq.2.2.2 h; omega
          · exact h
          · have := hcm_strictMono q.2 p.2 bq.2.2.1 bp.2.2.2 h; omega
        refine ⟨hy', ?_⟩
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
        · have := hcm_strictMono p.1 q.1 bp.1 bq.2.1 hlt; omega
        · rw [heq] at hx; exact lt_irrefl _ hx
    · rintro (hy | ⟨hy, hx⟩)
      · exact Or.inl (hcm_strictMono p.2 q.2 bp.2.2.1 bq.2.2.2 hy)
      · exact Or.inr ⟨congrArg coordMap hy, hcm_strictMono q.1 p.1 bq.1 bp.2.1 hx⟩
  have hred : psiToLPPM x = ⟨cwReduction P hndP, cwReduction T hndT⟩ := by
    simp only [psiToLPPM, hkne, ↓reduceIte, P, T]
  rw [hred, mem_LPPM_iff_exists]
  let eP := cwPointEquiv P hndP
  let eT := cwPointEquiv T hndT
  let F : {p // p ∈ P} → {q // q ∈ T} := fun p =>
    ⟨(coordMap p.1.1, coordMap p.1.2), hmap_mem p.1 p.2⟩
  let emb : PatternEmbedding (cwReduction P hndP).perm (cwReduction T hndT).perm :=
    { toFun := fun i => eT (F (eP.symm i))
      strictMono := fun i j hij => by
        rw [(cwPointEquiv_lt_iff T hndT _ _).1, hpres_ltX (eP.symm i).2 (eP.symm j).2,
          ← (cwPointEquiv_lt_iff P hndP _ _).1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hij
      preservesOrder := fun i j => by
        rw [(cwPointEquiv_lt_iff T hndT _ _).2, hpres_ltY (eP.symm i).2 (eP.symm j).2,
          ← (cwPointEquiv_lt_iff P hndP _ _).2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have haP_mem : (1, 2 * x.k + 2) ∈ P := by simp [P, psiPatternPoints]
  have haT_mem : (1, 2 * x.n + 2) ∈ T := by simp [T, psiTextPoints]
  have hPpos : 0 < (cwReduction P hndP).len := by
    rw [cwReduction_len, psiPatternPoints_length]; omega
  have hTpos : 0 < (cwReduction T hndT).len := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (eT ⟨(1, 2 * x.n + 2), haT_mem⟩).isLt
  have hP_min : ∀ p ∈ P, p ≠ (1, 2 * x.k + 2) → ltX (1, 2 * x.k + 2) p := by
    intro p hp hne
    simp only [P, psiPatternPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hp
    rcases hp with (((rfl | rfl) | ⟨u, _, rfl | rfl⟩) | ⟨u, _, rfl | rfl⟩) |
      ⟨u, _, v, _, rfl⟩
    · exact (hne rfl).elim
    all_goals exact Or.inl (by dsimp; omega)
  have hT_min : ∀ q ∈ T, q ≠ (1, 2 * x.n + 2) → ltX (1, 2 * x.n + 2) q := by
    intro q hq hne
    simp only [T, psiTextPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_filter] at hq
    rcases hq with (((rfl | rfl) | ⟨e, he, rfl | rfl⟩) | ⟨e, he, rfl | rfl⟩) |
      ⟨e₁, he₁, e₂, ⟨he₂, _⟩, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inl (by omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he₂; exact Or.inl (by dsimp; omega)
  have heP0 : eP ⟨(1, 2 * x.k + 2), haP_mem⟩ = ⟨0, hPpos⟩ := by
    apply Fin.ext
    by_contra hne
    have hlt : (⟨0, hPpos⟩ : Fin (cwReduction P hndP).len) < eP ⟨(1, 2 * x.k + 2), haP_mem⟩ :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
    have hltX := (cwPointEquiv_lt_iff P hndP (eP.symm ⟨0, hPpos⟩) ⟨(1, 2 * x.k + 2), haP_mem⟩).1.mp
      (by simpa [eP] using hlt)
    have hneP : (eP.symm ⟨0, hPpos⟩).1 ≠ (1, 2 * x.k + 2) := fun h => ltX_irrefl _ (h ▸ hltX)
    exact ltX_irrefl _ (ltX_trans hltX (hP_min _ (eP.symm ⟨0, hPpos⟩).2 hneP))
  have heT0 : eT ⟨(1, 2 * x.n + 2), haT_mem⟩ = ⟨0, hTpos⟩ := by
    apply Fin.ext
    by_contra hne
    have hlt : (⟨0, hTpos⟩ : Fin (cwReduction T hndT).len) < eT ⟨(1, 2 * x.n + 2), haT_mem⟩ :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
    have hltX := (cwPointEquiv_lt_iff T hndT (eT.symm ⟨0, hTpos⟩) ⟨(1, 2 * x.n + 2), haT_mem⟩).1.mp
      (by simpa [eT] using hlt)
    have hneT : (eT.symm ⟨0, hTpos⟩).1 ≠ (1, 2 * x.n + 2) := fun h => ltX_irrefl _ (h ▸ hltX)
    exact ltX_irrefl _ (ltX_trans hltX (hT_min _ (eT.symm ⟨0, hTpos⟩).2 hneT))
  refine ⟨emb, hPpos, hTpos, ?_⟩
  have hsym0 : eP.symm ⟨0, hPpos⟩ = ⟨(1, 2 * x.k + 2), haP_mem⟩ := by
    rw [← heP0, Equiv.symm_apply_apply]
  change eT (F (eP.symm ⟨0, hPpos⟩)) = ⟨0, hTpos⟩
  rw [hsym0]
  have hF0 : F ⟨(1, 2 * x.k + 2), haP_mem⟩ = ⟨(1, 2 * x.n + 2), haT_mem⟩ :=
    Subtype.ext (by dsimp [F]; rw [hcm_1, hcm_2k2])
  rw [hF0, heT0]

private theorem psiToLPPM_sound {x : PSIInstance} (hk : 1 ≤ x.k) (hL : psiToLPPM x ∈ LPPM) :
    x ∈ PSI := by
  have hkne : x.k ≠ 0 := by omega
  set P := psiPatternPoints x
  set T := psiTextPoints x
  set tv := psiTextVerts x
  have hndP := psiPatternPoints_nodup x
  have hndT := psiTextPoints_nodup x
  have hred : psiToLPPM x = ⟨cwReduction P hndP, cwReduction T hndT⟩ := by
    simp only [psiToLPPM, hkne, ↓reduceIte, P, T]
  rw [hred, mem_LPPM_iff_exists] at hL
  obtain ⟨emb, hPpos, hTpos, halign⟩ := hL
  let eP := cwPointEquiv P hndP
  let eT := cwPointEquiv T hndT
  let F : {p // p ∈ P} → {q // q ∈ T} := fun p => eT.symm (emb.toFun (eP p))
  have hF_ltX (p q : {p // p ∈ P}) : ltX (F p).1 (F q).1 ↔ ltX p.1 q.1 := by
    rw [← (cwPointEquiv_lt_iff T hndT _ _).1, ← (cwPointEquiv_lt_iff P hndP _ _).1]
    simp only [F, eT, eP, Equiv.apply_symm_apply]
    exact emb.strictMono.lt_iff_lt
  have hF_ltY (p q : {p // p ∈ P}) : ltY (F p).1 (F q).1 ↔ ltY p.1 q.1 := by
    rw [← (cwPointEquiv_lt_iff T hndT _ _).2, ← (cwPointEquiv_lt_iff P hndP _ _).2]
    simp only [F, eT, eP, Equiv.apply_symm_apply]
    exact (emb.preservesOrder _ _).symm
  have haP1_mem : (1, 2 * x.k + 2) ∈ P := by simp [P, psiPatternPoints]
  have haP2_mem : (2 * x.k + 2, 1) ∈ P := by simp [P, psiPatternPoints]
  have haT1_mem : (1, 2 * x.n + 2) ∈ T := by simp [T, psiTextPoints]
  have hP_min : ∀ p ∈ P, p ≠ (1, 2 * x.k + 2) → ltX (1, 2 * x.k + 2) p := by
    intro p hp hne
    simp only [P, psiPatternPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hp
    rcases hp with (((rfl | rfl) | ⟨u, _, rfl | rfl⟩) | ⟨u, _, rfl | rfl⟩) | ⟨u, _, v, _, rfl⟩
    · exact (hne rfl).elim
    all_goals exact Or.inl (by dsimp; omega)
  have hT_min : ∀ q ∈ T, q ≠ (1, 2 * x.n + 2) → ltX (1, 2 * x.n + 2) q := by
    intro q hq hne
    simp only [T, psiTextPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_filter] at hq
    rcases hq with (((rfl | rfl) | ⟨e, he, rfl | rfl⟩) | ⟨e, he, rfl | rfl⟩) |
      ⟨e₁, he₁, e₂, ⟨he₂, _⟩, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inl (by omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he; exact Or.inl (by dsimp; omega)
    · have s := psiTextVerts_mem_spec he₂; exact Or.inl (by dsimp; omega)
  have hF_a1 : (F ⟨(1, 2 * x.k + 2), haP1_mem⟩).1 = (1, 2 * x.n + 2) := by
    have heP0 : eP ⟨(1, 2 * x.k + 2), haP1_mem⟩ = ⟨0, hPpos⟩ := by
      apply Fin.ext; by_contra hne
      have hlt : (⟨0, hPpos⟩ : Fin (cwReduction P hndP).len) < eP ⟨(1, 2 * x.k + 2), haP1_mem⟩ :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
      have hltX := (cwPointEquiv_lt_iff P hndP (eP.symm ⟨0, hPpos⟩)
        ⟨(1, 2 * x.k + 2), haP1_mem⟩).1.mp (by simpa [eP] using hlt)
      have hneP : (eP.symm ⟨0, hPpos⟩).1 ≠ (1, 2 * x.k + 2) := fun h => ltX_irrefl _ (h ▸ hltX)
      exact ltX_irrefl _ (ltX_trans hltX (hP_min _ (eP.symm ⟨0, hPpos⟩).2 hneP))
    have heT0 : eT ⟨(1, 2 * x.n + 2), haT1_mem⟩ = ⟨0, hTpos⟩ := by
      apply Fin.ext; by_contra hne
      have hlt : (⟨0, hTpos⟩ : Fin (cwReduction T hndT).len) < eT ⟨(1, 2 * x.n + 2), haT1_mem⟩ :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
      have hltX := (cwPointEquiv_lt_iff T hndT (eT.symm ⟨0, hTpos⟩)
        ⟨(1, 2 * x.n + 2), haT1_mem⟩).1.mp (by simpa [eT] using hlt)
      have hneT : (eT.symm ⟨0, hTpos⟩).1 ≠ (1, 2 * x.n + 2) := fun h => ltX_irrefl _ (h ▸ hltX)
      exact ltX_irrefl _ (ltX_trans hltX (hT_min _ (eT.symm ⟨0, hTpos⟩).2 hneT))
    dsimp only [F]
    rw [heP0, halign, ← heT0, Equiv.symm_apply_apply]
  have hT_below_a1 (q : ℕ × ℕ) (hq : q ∈ T) (hly : ltY q (1, 2 * x.n + 2)) :
      q = (2 * x.n + 2, 1) ∨
      ∃ e ∈ tv, q = (3 * e.2.1 + 2 * x.n, 2 * e.2.2) ∨
        q = (3 * e.2.1 + 2 * x.n + 2, 2 * e.2.2 + 1) := by
    simp only [T, psiTextPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_filter] at hq
    rcases hq with (((rfl | rfl) | ⟨e, he, rfl | rfl⟩) | ⟨e, he, rfl | rfl⟩) |
      ⟨e₁, he₁, e₂, ⟨he₂, _⟩, rfl⟩
    · exact (ltY_irrefl _ hly).elim
    · exact Or.inl rfl
    · have s := psiTextVerts_mem_spec he; simp only [ltY_iff] at hly; omega
    · have s := psiTextVerts_mem_spec he; simp only [ltY_iff] at hly; omega
    · exact Or.inr ⟨e, he, Or.inl rfl⟩
    · exact Or.inr ⟨e, he, Or.inr rfl⟩
    · have s := psiTextVerts_mem_spec he₁; simp only [ltY_iff] at hly; omega
  let DPoint := {q : ℕ × ℕ // ∃ e ∈ tv,
    q = (3 * e.2.1 + 2 * x.n, 2 * e.2.2) ∨ q = (3 * e.2.1 + 2 * x.n + 2, 2 * e.2.2 + 1)}
  let dEntry (p : DPoint) : (ℕ × ℕ) × (ℕ × ℕ) := Classical.choose p.2
  have hdEntry_mem (p : DPoint) : dEntry p ∈ tv := (Classical.choose_spec p.2).1
  have hdEntry_eq (p : DPoint) :
      p.1 = (3 * (dEntry p).2.1 + 2 * x.n, 2 * (dEntry p).2.2) ∨
      p.1 = (3 * (dEntry p).2.1 + 2 * x.n + 2, 2 * (dEntry p).2.2 + 1) :=
    (Classical.choose_spec p.2).2
  have hD_lt_mono (p q : DPoint) (hx : ltX p.1 q.1) (hy : ltY p.1 q.1) :
      (dEntry p).1.2 ≤ (dEntry q).1.2 ∧
      ((dEntry p).1.2 = (dEntry q).1.2 → dEntry p = dEntry q ∧
        p.1 = (3 * (dEntry p).2.1 + 2 * x.n, 2 * (dEntry p).2.2) ∧
        q.1 = (3 * (dEntry p).2.1 + 2 * x.n + 2, 2 * (dEntry p).2.2 + 1)) := by
    set e₁ := dEntry p; set e₂ := dEntry q
    have h₁ : e₁ ∈ tv := hdEntry_mem p; have h₂ : e₂ ∈ tv := hdEntry_mem q
    have hp : p.1 = (3 * e₁.2.1 + 2 * x.n, 2 * e₁.2.2) ∨
        p.1 = (3 * e₁.2.1 + 2 * x.n + 2, 2 * e₁.2.2 + 1) := hdEntry_eq p
    have hq : q.1 = (3 * e₂.2.1 + 2 * x.n, 2 * e₂.2.2) ∨
        q.1 = (3 * e₂.2.1 + 2 * x.n + 2, 2 * e₂.2.2 + 1) := hdEntry_eq q
    constructor
    · by_contra hgt
      have hlt : e₂.1.2 < e₁.1.2 := Nat.lt_of_not_le hgt
      have hord := (psiTextVerts_order_of_lt_color h₂ h₁ hlt).1
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
        rw [hp, hq] at hx <;> simp only [ltX_iff] at hx <;> omega
    · intro hc
      have heq : e₁ = e₂ := by
        rcases lt_trichotomy e₁.2.1 e₂.2.1 with hlt | heq | hgt
        · have hβ := (psiTextVerts_same_color_antitone h₁ h₂ hc).1.mp hlt
          rcases hp with hp | hp <;> rcases hq with hq | hq <;>
            rw [hp, hq] at hy <;> simp only [ltY_iff] at hy <;> omega
        · exact (psiTextVerts_same_color_antitone h₁ h₂ hc).2.1 heq
        · rcases hp with hp | hp <;> rcases hq with hq | hq <;>
            rw [hp, hq] at hx <;> simp only [ltX_iff] at hx <;> omega
      rw [← heq] at hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · rw [hp, hq] at hx; exact (ltX_irrefl _ hx).elim
      · exact ⟨heq, hp, hq⟩
      · rw [hp, hq] at hx; simp only [ltX_iff] at hx; omega
      · rw [hp, hq] at hx; exact (ltX_irrefl _ hx).elim
  have hbP_mem (u : ℕ) (hu : u < x.k) :
      (3 * (u + 1) + 2 * x.k, 2 * (u + 1)) ∈ P ∧
      (3 * (u + 1) + 2 * x.k + 2, 2 * (u + 1) + 1) ∈ P := by
    constructor
    · simp only [P, psiPatternPoints, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; right; exact ⟨u, hu, Or.inl rfl⟩
    · simp only [P, psiPatternPoints, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; right; exact ⟨u, hu, Or.inr rfl⟩
  let bSeq (i : Fin (2 * x.k + 1)) : {p // p ∈ P} :=
    if h0 : i.val = 0 then ⟨(2 * x.k + 2, 1), haP2_mem⟩
    else
      let u := (i.val - 1) / 2
      have hu : u < x.k := by omega
      if (i.val - 1) % 2 = 0 then ⟨(3 * (u + 1) + 2 * x.k, 2 * (u + 1)), (hbP_mem u hu).1⟩
      else ⟨(3 * (u + 1) + 2 * x.k + 2, 2 * (u + 1) + 1), (hbP_mem u hu).2⟩
  have hbSeq_lt : ∀ i j : Fin (2 * x.k + 1), i < j →
      ltX (bSeq i).1 (bSeq j).1 ∧ ltY (bSeq i).1 (bSeq j).1 := by
    intro i j hij
    have hlt : i.val < j.val := hij
    dsimp only [bSeq]
    split_ifs <;> simp only [ltX_iff, ltY_iff] <;> constructor <;> left <;> omega
  have hbSeq_below : ∀ i : Fin (2 * x.k + 1), ltY (bSeq i).1 (1, 2 * x.k + 2) := by
    intro i; dsimp only [bSeq]; split_ifs <;> exact Or.inl (by dsimp; omega)
  have hFbSeq_below (i : Fin (2 * x.k + 1)) :
      (F (bSeq i)).1 = (2 * x.n + 2, 1) ∨
      ∃ e ∈ tv, (F (bSeq i)).1 = (3 * e.2.1 + 2 * x.n, 2 * e.2.2) ∨
        (F (bSeq i)).1 = (3 * e.2.1 + 2 * x.n + 2, 2 * e.2.2 + 1) := by
    refine hT_below_a1 (F (bSeq i)).1 (F (bSeq i)).2 ?_
    rw [← hF_a1, hF_ltY]
    exact hbSeq_below i
  have hF_a2 : (F ⟨(2 * x.k + 2, 1), haP2_mem⟩).1 = (2 * x.n + 2, 1) := by
    have h0eq : bSeq ⟨0, by omega⟩ = ⟨(2 * x.k + 2, 1), haP2_mem⟩ := by simp [bSeq]
    rw [← h0eq]
    by_contra hne
    have hallD (i : Fin (2 * x.k + 1)) :
        ∃ e ∈ tv, (F (bSeq i)).1 = (3 * e.2.1 + 2 * x.n, 2 * e.2.2) ∨
          (F (bSeq i)).1 = (3 * e.2.1 + 2 * x.n + 2, 2 * e.2.2 + 1) := by
      rcases hFbSeq_below i with ha2 | hD
      · exfalso
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this] at ha2; exact hne ha2
        · have hlt : (⟨0, by omega⟩ : Fin (2 * x.k + 1)) < i :=
            Fin.lt_def.mpr (by simp only; omega)
          have hly := (hF_ltY _ _).mpr (hbSeq_lt _ _ hlt).2
          rw [ha2] at hly
          rcases hFbSeq_below ⟨0, by omega⟩ with h0 | ⟨e, he, h0 | h0⟩
          · exact hne h0
          · have s := psiTextVerts_mem_spec he; rw [h0] at hly; simp only [ltY_iff] at hly; omega
          · have s := psiTextVerts_mem_spec he; rw [h0] at hly; simp only [ltY_iff] at hly; omega
      · exact hD
    let seq2k : Fin (2 * x.k) → DPoint := fun j =>
      ⟨(F (bSeq ⟨j.val, by omega⟩)).1, hallD ⟨j.val, by omega⟩⟩
    have hcol2k := monotone_bucket_coloring (fun p : DPoint => (dEntry p).1.2)
      (fun p q : DPoint => ltX p.1 q.1 ∧ ltY p.1 q.1)
      (fun p => (psiTextVerts_mem_spec (hdEntry_mem p)).2.1)
      (fun p q h => (hD_lt_mono p q h.1 h.2).1)
      (fun c _ p q r hp hq hr h1 h2 => by
        have hpq := (hD_lt_mono p q h1.1 h1.2).2 (hp.trans hq.symm)
        have hqr := (hD_lt_mono q r h2.1 h2.2).2 (hq.trans hr.symm)
        have h1' : q.1 = (3 * (dEntry q).2.1 + 2 * x.n + 2, 2 * (dEntry q).2.2 + 1) := by
          rw [← hpq.1]; exact hpq.2.2
        rw [h1'] at hqr
        simp only [Prod.mk.injEq] at hqr
        omega)
      seq2k (fun i j hij =>
        ⟨(hF_ltX _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr hij)).1,
         (hF_ltY _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr hij)).2⟩)
    let pA := seq2k ⟨2 * (x.k - 1), by omega⟩
    let pB := seq2k ⟨2 * (x.k - 1) + 1, by omega⟩
    let pC : DPoint := ⟨(F (bSeq ⟨2 * x.k, by omega⟩)).1, hallD ⟨2 * x.k, by omega⟩⟩
    have hAB_lt : ltX pA.1 pB.1 ∧ ltY pA.1 pB.1 :=
      ⟨(hF_ltX _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).1,
       (hF_ltY _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).2⟩
    have hBC_lt : ltX pB.1 pC.1 ∧ ltY pB.1 pC.1 :=
      ⟨(hF_ltX _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).1,
       (hF_ltY _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).2⟩
    have hcA : (dEntry pA).1.2 = x.k - 1 := (hcol2k (x.k - 1) (by omega)).1
    have hcB : (dEntry pB).1.2 = x.k - 1 := (hcol2k (x.k - 1) (by omega)).2
    have hcC_ge : x.k - 1 ≤ (dEntry pC).1.2 := hcB ▸ (hD_lt_mono pB pC hBC_lt.1 hBC_lt.2).1
    have hcC_lt : (dEntry pC).1.2 < x.k := (psiTextVerts_mem_spec (hdEntry_mem pC)).2.1
    have hcC : (dEntry pC).1.2 = x.k - 1 := by omega
    have h1 := (hD_lt_mono pA pB hAB_lt.1 hAB_lt.2).2 (hcA.trans hcB.symm)
    have h2 := (hD_lt_mono pB pC hBC_lt.1 hBC_lt.2).2 (hcB.trans hcC.symm)
    have h1' : pB.1 = (3 * (dEntry pB).2.1 + 2 * x.n + 2, 2 * (dEntry pB).2.2 + 1) := by
      rw [← h1.1]; exact h1.2.2
    rw [h1'] at h2; simp only [Prod.mk.injEq] at h2; omega
  have hB_in_D (j : Fin (2 * x.k)) :
      ∃ e ∈ tv, (F (bSeq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).1 =
          (3 * e.2.1 + 2 * x.n, 2 * e.2.2) ∨
        (F (bSeq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).1 =
          (3 * e.2.1 + 2 * x.n + 2, 2 * e.2.2 + 1) := by
    rcases hFbSeq_below ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ with ha2 | hD
    · exfalso
      have h0eq : bSeq ⟨0, Nat.zero_lt_succ (2 * x.k)⟩ = ⟨(2 * x.k + 2, 1), haP2_mem⟩ := by
        simp [bSeq]
      have hlt := (hF_ltX _ _).mpr
        (hbSeq_lt ⟨0, Nat.zero_lt_succ (2 * x.k)⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          (Fin.lt_def.mpr (Nat.succ_pos j.val))).1
      rw [h0eq, hF_a2, ha2] at hlt
      exact ltX_irrefl _ hlt
    · exact hD
  let dSeq : Fin (2 * x.k) → DPoint := fun j =>
    ⟨(F (bSeq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).1, hB_in_D j⟩
  have hdCol := monotone_bucket_coloring (fun p : DPoint => (dEntry p).1.2)
    (fun p q : DPoint => ltX p.1 q.1 ∧ ltY p.1 q.1)
    (fun p => (psiTextVerts_mem_spec (hdEntry_mem p)).2.1)
    (fun p q h => (hD_lt_mono p q h.1 h.2).1)
    (fun c _ p q r hp hq hr h1 h2 => by
      have hpq := (hD_lt_mono p q h1.1 h1.2).2 (hp.trans hq.symm)
      have hqr := (hD_lt_mono q r h2.1 h2.2).2 (hq.trans hr.symm)
      have h1' : q.1 = (3 * (dEntry q).2.1 + 2 * x.n + 2, 2 * (dEntry q).2.2 + 1) := by
        rw [← hpq.1]; exact hpq.2.2
      rw [h1'] at hqr; simp only [Prod.mk.injEq] at hqr; omega)
    dSeq (fun i j hij =>
      ⟨(hF_ltX _ _).mpr
          (hbSeq_lt _ _ (Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij)))).1,
       (hF_ltY _ _).mpr
          (hbSeq_lt _ _ (Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij)))).2⟩)
  let e' (u : ℕ) (hu : u < x.k) : (ℕ × ℕ) × (ℕ × ℕ) := dEntry (dSeq ⟨2 * u, by omega⟩)
  have he'_mem (u : ℕ) (hu : u < x.k) : e' u hu ∈ tv := hdEntry_mem _
  have he'_col (u : ℕ) (hu : u < x.k) : (e' u hu).1.2 = u := (hdCol u hu).1
  have hFB_eq (u : ℕ) (hu : u < x.k) :
      (F ⟨(3 * (u + 1) + 2 * x.k, 2 * (u + 1)), (hbP_mem u hu).1⟩).1 =
        (3 * (e' u hu).2.1 + 2 * x.n, 2 * (e' u hu).2.2) ∧
      (F ⟨(3 * (u + 1) + 2 * x.k + 2, 2 * (u + 1) + 1), (hbP_mem u hu).2⟩).1 =
        (3 * (e' u hu).2.1 + 2 * x.n + 2, 2 * (e' u hu).2.2 + 1) := by
    have hlt : ltX (dSeq ⟨2 * u, by omega⟩).1 (dSeq ⟨2 * u + 1, by omega⟩).1 ∧
        ltY (dSeq ⟨2 * u, by omega⟩).1 (dSeq ⟨2 * u + 1, by omega⟩).1 :=
      ⟨(hF_ltX _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).1,
       (hF_ltY _ _).mpr (hbSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).2⟩
    have hpair := (hD_lt_mono _ _ hlt.1 hlt.2).2 ((hdCol u hu).1.trans (hdCol u hu).2.symm)
    have hbm : bSeq ⟨2 * u + 1, by omega⟩ =
        ⟨(3 * (u + 1) + 2 * x.k, 2 * (u + 1)), (hbP_mem u hu).1⟩ := by
      apply Subtype.ext; dsimp only [bSeq]
      have h1 : 2 * u + 1 ≠ 0 := by omega
      have h2 : (2 * u + 1 - 1) % 2 = 0 := by omega
      have h3 : (2 * u + 1 - 1) / 2 = u := by omega
      simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    have hbp : bSeq ⟨2 * u + 1 + 1, by omega⟩ =
        ⟨(3 * (u + 1) + 2 * x.k + 2, 2 * (u + 1) + 1), (hbP_mem u hu).2⟩ := by
      apply Subtype.ext; dsimp only [bSeq]
      have h1 : 2 * u + 1 + 1 ≠ 0 := by omega
      have h2 : ¬((2 * u + 1 + 1 - 1) % 2 = 0) := by omega
      have h3 : (2 * u + 1 + 1 - 1) / 2 = u := by omega
      simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    have h1 : (F (bSeq ⟨2 * u + 1, by omega⟩)).1 =
        (3 * (e' u hu).2.1 + 2 * x.n, 2 * (e' u hu).2.2) := hpair.2.1
    have h2 : (F (bSeq ⟨2 * u + 1 + 1, by omega⟩)).1 =
        (3 * (e' u hu).2.1 + 2 * x.n + 2, 2 * (e' u hu).2.2 + 1) := hpair.2.2
    rw [hbm] at h1; rw [hbp] at h2
    exact ⟨h1, h2⟩
  let CPoint := {q : ℕ × ℕ // ∃ e ∈ tv,
    q = (2 * e.2.2, 3 * e.2.1 + 2 * x.n) ∨ q = (2 * e.2.2 + 1, 3 * e.2.1 + 2 * x.n + 2)}
  let cEntry (p : CPoint) : (ℕ × ℕ) × (ℕ × ℕ) := Classical.choose p.2
  have hcEntry_mem (p : CPoint) : cEntry p ∈ tv := (Classical.choose_spec p.2).1
  have hcEntry_eq (p : CPoint) :
      p.1 = (2 * (cEntry p).2.2, 3 * (cEntry p).2.1 + 2 * x.n) ∨
      p.1 = (2 * (cEntry p).2.2 + 1, 3 * (cEntry p).2.1 + 2 * x.n + 2) :=
    (Classical.choose_spec p.2).2
  have hC_lt_mono (p q : CPoint) (hx : ltX p.1 q.1) (hy : ltY p.1 q.1) :
      (cEntry p).1.2 ≤ (cEntry q).1.2 ∧
      ((cEntry p).1.2 = (cEntry q).1.2 → cEntry p = cEntry q ∧
        p.1 = (2 * (cEntry p).2.2, 3 * (cEntry p).2.1 + 2 * x.n) ∧
        q.1 = (2 * (cEntry p).2.2 + 1, 3 * (cEntry p).2.1 + 2 * x.n + 2)) := by
    set e₁ := cEntry p; set e₂ := cEntry q
    have h₁ : e₁ ∈ tv := hcEntry_mem p; have h₂ : e₂ ∈ tv := hcEntry_mem q
    have hp : p.1 = (2 * e₁.2.2, 3 * e₁.2.1 + 2 * x.n) ∨
        p.1 = (2 * e₁.2.2 + 1, 3 * e₁.2.1 + 2 * x.n + 2) := hcEntry_eq p
    have hq : q.1 = (2 * e₂.2.2, 3 * e₂.2.1 + 2 * x.n) ∨
        q.1 = (2 * e₂.2.2 + 1, 3 * e₂.2.1 + 2 * x.n + 2) := hcEntry_eq q
    constructor
    · by_contra hgt
      have hlt : e₂.1.2 < e₁.1.2 := Nat.lt_of_not_le hgt
      have hord := (psiTextVerts_order_of_lt_color h₂ h₁ hlt).2
      rcases hp with hp | hp <;> rcases hq with hq | hq <;>
        rw [hp, hq] at hx <;> simp only [ltX_iff] at hx <;> omega
    · intro hc
      have heq : e₁ = e₂ := by
        rcases lt_trichotomy e₁.2.1 e₂.2.1 with hlt | heq | hgt
        · have hβ := (psiTextVerts_same_color_antitone h₁ h₂ hc).1.mp hlt
          rcases hp with hp | hp <;> rcases hq with hq | hq <;>
            rw [hp, hq] at hx <;> simp only [ltX_iff] at hx <;> omega
        · exact (psiTextVerts_same_color_antitone h₁ h₂ hc).2.1 heq
        · rcases hp with hp | hp <;> rcases hq with hq | hq <;>
            rw [hp, hq] at hy <;> simp only [ltY_iff] at hy <;> omega
      rw [← heq] at hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · rw [hp, hq] at hx; exact (ltX_irrefl _ hx).elim
      · exact ⟨heq, hp, hq⟩
      · rw [hp, hq] at hx; simp only [ltX_iff] at hx; omega
      · rw [hp, hq] at hx; exact (ltX_irrefl _ hx).elim
  have haP_mem (u : ℕ) (hu : u < x.k) :
      (2 * (u + 1), 3 * (u + 1) + 2 * x.k) ∈ P ∧
      (2 * (u + 1) + 1, 3 * (u + 1) + 2 * x.k + 2) ∈ P := by
    constructor
    · simp only [P, psiPatternPoints, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; exact ⟨u, hu, Or.inl rfl⟩
    · simp only [P, psiPatternPoints, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; exact ⟨u, hu, Or.inr rfl⟩
  let aSeq (j : Fin (2 * x.k)) : {p // p ∈ P} :=
    let u := j.val / 2
    have hu : u < x.k := by omega
    if j.val % 2 = 0 then ⟨(2 * (u + 1), 3 * (u + 1) + 2 * x.k), (haP_mem u hu).1⟩
    else ⟨(2 * (u + 1) + 1, 3 * (u + 1) + 2 * x.k + 2), (haP_mem u hu).2⟩
  have haSeq_lt : ∀ i j : Fin (2 * x.k), i < j →
      ltX (aSeq i).1 (aSeq j).1 ∧ ltY (aSeq i).1 (aSeq j).1 := by
    intro i j hij; have hlt : i.val < j.val := hij
    dsimp only [aSeq]; split_ifs <;> simp only [ltX_iff, ltY_iff] <;> constructor <;> left <;> omega
  have hA_in_C (j : Fin (2 * x.k)) :
      ∃ e ∈ tv, (F (aSeq j)).1 = (2 * e.2.2, 3 * e.2.1 + 2 * x.n) ∨
        (F (aSeq j)).1 = (2 * e.2.2 + 1, 3 * e.2.1 + 2 * x.n + 2) := by
    have hgt : ltX (1, 2 * x.n + 2) (F (aSeq j)).1 := by
      rw [← hF_a1, hF_ltX]; dsimp only [aSeq]; split_ifs <;> exact Or.inl (by dsimp only; omega)
    have hlt : ltX (F (aSeq j)).1 (2 * x.n + 2, 1) := by
      rw [← hF_a2, hF_ltX]; dsimp only [aSeq]; split_ifs <;> exact Or.inl (by dsimp only; omega)
    have hq := (F (aSeq j)).2
    simp only [T, psiTextPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_filter] at hq
    rcases hq with (((h | h) | ⟨e, he, h | h⟩) | ⟨e, he, h | h⟩) |
      ⟨e₁, he₁, e₂, ⟨he₂, _⟩, h⟩
    · rw [h] at hgt; exact (ltX_irrefl _ hgt).elim
    · rw [h] at hlt; exact (ltX_irrefl _ hlt).elim
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr h⟩
    · have s := psiTextVerts_mem_spec he; rw [h] at hlt; simp only [ltX_iff] at hlt; omega
    · have s := psiTextVerts_mem_spec he; rw [h] at hlt; simp only [ltX_iff] at hlt; omega
    · have s := psiTextVerts_mem_spec he₂; rw [← h] at hlt; simp only [ltX_iff] at hlt; omega
  let cSeq : Fin (2 * x.k) → CPoint := fun j => ⟨(F (aSeq j)).1, hA_in_C j⟩
  have hcCol := monotone_bucket_coloring (fun p : CPoint => (cEntry p).1.2)
    (fun p q : CPoint => ltX p.1 q.1 ∧ ltY p.1 q.1)
    (fun p => (psiTextVerts_mem_spec (hcEntry_mem p)).2.1)
    (fun p q h => (hC_lt_mono p q h.1 h.2).1)
    (fun c _ p q r hp hq hr h1 h2 => by
      have hpq := (hC_lt_mono p q h1.1 h1.2).2 (hp.trans hq.symm)
      have hqr := (hC_lt_mono q r h2.1 h2.2).2 (hq.trans hr.symm)
      have h1' : q.1 = (2 * (cEntry q).2.2 + 1, 3 * (cEntry q).2.1 + 2 * x.n + 2) := by
        rw [← hpq.1]; exact hpq.2.2
      rw [h1'] at hqr; simp only [Prod.mk.injEq] at hqr; omega)
    cSeq (fun i j hij =>
      ⟨(hF_ltX _ _).mpr (haSeq_lt i j hij).1, (hF_ltY _ _).mpr (haSeq_lt i j hij).2⟩)
  let eFn (u : ℕ) (hu : u < x.k) : (ℕ × ℕ) × (ℕ × ℕ) := cEntry (cSeq ⟨2 * u, by omega⟩)
  have he_mem (u : ℕ) (hu : u < x.k) : eFn u hu ∈ tv := hcEntry_mem _
  have he_col (u : ℕ) (hu : u < x.k) : (eFn u hu).1.2 = u := (hcCol u hu).1
  have hFA_eq (u : ℕ) (hu : u < x.k) :
      (F ⟨(2 * (u + 1), 3 * (u + 1) + 2 * x.k), (haP_mem u hu).1⟩).1 =
        (2 * (eFn u hu).2.2, 3 * (eFn u hu).2.1 + 2 * x.n) ∧
      (F ⟨(2 * (u + 1) + 1, 3 * (u + 1) + 2 * x.k + 2), (haP_mem u hu).2⟩).1 =
        (2 * (eFn u hu).2.2 + 1, 3 * (eFn u hu).2.1 + 2 * x.n + 2) := by
    have hlt : ltX (cSeq ⟨2 * u, by omega⟩).1 (cSeq ⟨2 * u + 1, by omega⟩).1 ∧
        ltY (cSeq ⟨2 * u, by omega⟩).1 (cSeq ⟨2 * u + 1, by omega⟩).1 :=
      ⟨(hF_ltX _ _).mpr (haSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).1,
       (hF_ltY _ _).mpr (haSeq_lt _ _ (Fin.lt_def.mpr (by simp only; omega))).2⟩
    have hpair := (hC_lt_mono _ _ hlt.1 hlt.2).2 ((hcCol u hu).1.trans (hcCol u hu).2.symm)
    have ham : aSeq ⟨2 * u, by omega⟩ =
        ⟨(2 * (u + 1), 3 * (u + 1) + 2 * x.k), (haP_mem u hu).1⟩ := by
      apply Subtype.ext; dsimp only [aSeq]
      have h2 : (2 * u) % 2 = 0 := by omega
      have h3 : (2 * u) / 2 = u := by omega
      simp only [h2, h3, ↓reduceIte]
    have hap : aSeq ⟨2 * u + 1, by omega⟩ =
        ⟨(2 * (u + 1) + 1, 3 * (u + 1) + 2 * x.k + 2), (haP_mem u hu).2⟩ := by
      apply Subtype.ext; dsimp only [aSeq]
      have h2 : ¬((2 * u + 1) % 2 = 0) := by omega
      have h3 : (2 * u + 1) / 2 = u := by omega
      simp only [h2, h3, ↓reduceIte]
    have h1 : (F (aSeq ⟨2 * u, by omega⟩)).1 =
        (2 * (eFn u hu).2.2, 3 * (eFn u hu).2.1 + 2 * x.n) := hpair.2.1
    have h2 : (F (aSeq ⟨2 * u + 1, by omega⟩)).1 =
        (2 * (eFn u hu).2.2 + 1, 3 * (eFn u hu).2.1 + 2 * x.n + 2) := hpair.2.2
    rw [ham] at h1; rw [hap] at h2
    exact ⟨h1, h2⟩
  have hcell_force (u v : ℕ) (hu : u < x.k) (hv : v < x.k)
      (hPcell : (3 * (v + 1) + 2 * x.k + 1, 3 * (u + 1) + 2 * x.k + 1) ∈ P) :
      ((eFn u hu).1.2 = (e' v hv).1.2 ∧ (eFn u hu).2.1 = (e' v hv).2.1) ∨
      ((eFn u hu).1.2 ≠ (e' v hv).1.2 ∧ edgeAdj x.edgesH (eFn u hu).1.1 (e' v hv).1.1) := by
    let p : {p // p ∈ P} := ⟨(3 * (v + 1) + 2 * x.k + 1, 3 * (u + 1) + 2 * x.k + 1), hPcell⟩
    have hx1 : ltX (3 * (e' v hv).2.1 + 2 * x.n, 2 * (e' v hv).2.2) (F p).1 := by
      rw [← (hFB_eq v hv).1, hF_ltX]; exact Or.inl (by dsimp only [p]; omega)
    have hx2 : ltX (F p).1 (3 * (e' v hv).2.1 + 2 * x.n + 2, 2 * (e' v hv).2.2 + 1) := by
      rw [← (hFB_eq v hv).2, hF_ltX]; exact Or.inl (by dsimp only [p]; omega)
    have hy1 : ltY (2 * (eFn u hu).2.2, 3 * (eFn u hu).2.1 + 2 * x.n) (F p).1 := by
      rw [← (hFA_eq u hu).1, hF_ltY]; exact Or.inl (by dsimp only [p]; omega)
    have hy2 : ltY (F p).1 (2 * (eFn u hu).2.2 + 1, 3 * (eFn u hu).2.1 + 2 * x.n + 2) := by
      rw [← (hFA_eq u hu).2, hF_ltY]; exact Or.inl (by dsimp only [p]; omega)
    have hq := (F p).2
    simp only [T, psiTextPoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, edgeAdjBool_eq_true] at hq
    have s_e := psiTextVerts_mem_spec (he_mem u hu)
    have s_e' := psiTextVerts_mem_spec (he'_mem v hv)
    rcases hq with (((h | h) | ⟨e, he, h | h⟩) | ⟨e, he, h | h⟩) |
      ⟨e₁, he₁, e₂, ⟨he₂, hcond⟩, h⟩
    · rw [h] at hx1; simp only [ltX_iff] at hx1; omega
    · rw [h] at hy1; simp only [ltY_iff] at hy1; omega
    · have s := psiTextVerts_mem_spec he; rw [h] at hx1; simp only [ltX_iff] at hx1; omega
    · have s := psiTextVerts_mem_spec he; rw [h] at hx1; simp only [ltX_iff] at hx1; omega
    · have s := psiTextVerts_mem_spec he; rw [h] at hy1; simp only [ltY_iff] at hy1; omega
    · have s := psiTextVerts_mem_spec he; rw [h] at hy1; simp only [ltY_iff] at hy1; omega
    · rw [← h] at hx1 hx2 hy1 hy2
      simp only [ltX_iff, ltY_iff] at hx1 hx2 hy1 hy2
      have hα2 : e₂.2.1 = (e' v hv).2.1 := by omega
      have hα1 : e₁.2.1 = (eFn u hu).2.1 := by omega
      have he₂_eq : e₂ = e' v hv := psiTextVerts_alpha_inj he₂ (he'_mem v hv) hα2
      have he₁_eq : e₁ = eFn u hu := psiTextVerts_alpha_inj he₁ (he_mem u hu) hα1
      subst he₁_eq he₂_eq
      exact hcond
  have he'_eq (u : ℕ) (hu : u < x.k) : e' u hu = eFn u hu := by
    have hdiag : (3 * (u + 1) + 2 * x.k + 1, 3 * (u + 1) + 2 * x.k + 1) ∈ P := by
      simp only [P, psiPatternPoints, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
      right; exact ⟨u, hu, u, ⟨hu, Or.inl rfl⟩, rfl⟩
    rcases hcell_force u u hu hu hdiag with ⟨_, hα⟩ | ⟨hne, _⟩
    · exact (psiTextVerts_alpha_inj (he_mem u hu) (he'_mem u hu) hα).symm
    · exact (hne ((he_col u hu).trans (he'_col u hu).symm)).elim
  refine ⟨fun u => ⟨(eFn u.val u.isLt).1.1, (psiTextVerts_mem_spec (he_mem u.val u.isLt)).1⟩,
    ?_, ?_⟩
  · intro u
    have s := psiTextVerts_mem_spec (he_mem u.val u.isLt)
    dsimp only
    rw [s.2.2.1, he_col u.val u.isLt]
  · intro u v hadj
    have hedgeP : (3 * (v.val + 1) + 2 * x.k + 1, 3 * (u.val + 1) + 2 * x.k + 1) ∈ P := by
      simp only [P, psiPatternPoints, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, edgeAdjBool_eq_true]
      right
      exact ⟨u.val, u.isLt, v.val, ⟨v.isLt, Or.inr hadj⟩, rfl⟩
    rcases hcell_force u.val v.val u.isLt v.isLt hedgeP with ⟨hc, _⟩ | ⟨_, hH⟩
    · rw [he_col u.val u.isLt, he'_col v.val v.isLt] at hc
      exact (hadj.1 hc).elim
    · rw [he'_eq v.val v.isLt] at hH
      exact hH

/-- **Correctness of `psiToLPPM`** (`main.tex` lines 412–442):
`psiToLPPM x ∈ LPPM ↔ x ∈ PSI`. -/
theorem psiToLPPM_mem_LPPM_iff (x : PSIInstance) :
    psiToLPPM x ∈ LPPM ↔ x ∈ PSI := by
  by_cases hk : x.k = 0
  · simp only [psiToLPPM, hk, ↓reduceIte]
    constructor
    · intro _
      refine ⟨fun u => Fin.elim0 (hk ▸ u), fun u => Fin.elim0 (hk ▸ u),
        fun u => Fin.elim0 (hk ▸ u)⟩
    · intro _
      refine ⟨⟨id, fun _ _ h => h, fun _ _ => Iff.rfl⟩,
        by simp, by simp, rfl⟩
  · exact ⟨psiToLPPM_sound (by omega), psiToLPPM_complete (by omega)⟩

end Papers.arxiv_2601_05166
