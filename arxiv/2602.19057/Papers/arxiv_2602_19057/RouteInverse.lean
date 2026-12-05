module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2602_19057.Basic

/-!
# Route Realizability, Inverse Reconstruction, and Finite-Torus Admissibility

Formalizes Sections V and VI and Appendices E–F of Rowshan (`arXiv:2602.19057v1`) under standard
Lean axioms:

1. **Two-step difference identity and alphabets (Section V.A)**: consecutive offset difference
   `routeOffset_succ_sub_routeOffset`, the nine-element full two-step difference alphabet
   `twoStepAlphabet`, the eight-element nonzero alphabet `nonBacktrackingTwoStepAlphabet`, and the
   backtracking counterexample `[.N, .S]` (`routeOffsets_backtracking_NS`,
   `sub_routeOffsets_backtracking_NS_notMem`).
2. **Route reconstruction and non-realizability (Section V.B)**: step decoder `dirOfStep`,
   recursive reconstruction `reconstructWord` and `reconstructStepVec`, exact realizability and
   uniqueness criterion `existsUnique_routeOffsets_eq_iff`, and the odd-parity three-point
   non-realizable pattern `nonrealizablePattern`
   (`not_exists_supportPattern_eq_nonrealizablePattern`).
3. **Rectangle admissibility and pattern encoding (Section VI)**: signed offset-difference set
   `signedDiffSet`, wrap-around collision filter `admissibilityTestSet`, rectangle admissibility
   bounds `eq_zero_of_mem_admissibilityTestSet_of_torus_eq_zero`,
   `torus_ne_zero_of_mem_admissibilityTestSet`, `nodup_map_routeOffsets_of_signedDiffSet_bound`,
   and `injOn_torusCast_signedDiffSet`, together with the group-algebra pattern polynomial
   `patternGroupAlgebraElem` and monomial shift equivariance.

## Main declarations

* `Papers.arxiv_2602_19057.routeOffset_succ_sub_routeOffset`,
  `Papers.arxiv_2602_19057.twoStepAlphabet`,
  `Papers.arxiv_2602_19057.nonBacktrackingTwoStepAlphabet`,
  `Papers.arxiv_2602_19057.sub_routeOffsets_backtracking_NS_notMem`,
  `Papers.arxiv_2602_19057.routeOffset_succ_sub_mem_nonBacktrackingTwoStepAlphabet_iff`.
* `Papers.arxiv_2602_19057.dirOfStep`, `Papers.arxiv_2602_19057.reconstructWord`,
  `Papers.arxiv_2602_19057.reconstructStepVec`,
  `Papers.arxiv_2602_19057.reconstructWord_routeOffsets`,
  `Papers.arxiv_2602_19057.routeOffsets_injective`,
  `Papers.arxiv_2602_19057.existsUnique_routeOffsets_eq_iff`,
  `Papers.arxiv_2602_19057.nonrealizablePattern`,
  `Papers.arxiv_2602_19057.not_exists_supportPattern_eq_nonrealizablePattern`.
* `Papers.arxiv_2602_19057.signedDiffSet`, `Papers.arxiv_2602_19057.admissibilityTestSet`,
  `Papers.arxiv_2602_19057.eq_zero_of_mem_admissibilityTestSet_of_torus_eq_zero`,
  `Papers.arxiv_2602_19057.torus_ne_zero_of_mem_admissibilityTestSet`,
  `Papers.arxiv_2602_19057.nodup_map_routeOffsets_of_signedDiffSet_bound`,
  `Papers.arxiv_2602_19057.injOn_torusCast_signedDiffSet`,
  `Papers.arxiv_2602_19057.patternGroupAlgebraElem`,
  `Papers.arxiv_2602_19057.single_mul_patternGroupAlgebraElem`,
  `Papers.arxiv_2602_19057.patternGroupAlgebraElem_mul_single`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

See `README.md#formalization-notes` for `(0, 0) ∈ twoStepAlphabet` on backtracking steps.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset

/-! ### Section V: Two-step difference identity, route reconstruction, and non-realizability -/

/-- Two-step difference identity:
`routeOffset W (j + 1) - routeOffset W j = W[j].step + W[j + 1].step`. -/
theorem routeOffset_succ_sub_routeOffset (W : DirectionWord) {j : ℕ} (hj : j + 1 < W.length) :
    routeOffset W (j + 1) - routeOffset W j = W[j].step + W[j + 1].step := by
  rw [routeOffset_def, routeOffset_def, walkPos_succ W hj, walkPos_succ W (by omega)]; abel

/-- Full two-step difference alphabet `Σ = {u + v : u, v ∈ Dir}` (including `(0, 0)`). -/
def twoStepAlphabet : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset Dir).biUnion fun d₁ ↦
    (Finset.univ : Finset Dir).image fun d₂ ↦ d₁.step + d₂.step

/-- Eight nonzero two-step differences `{(±2, 0), (0, ±2), (±1, ±1)}`. -/
def nonBacktrackingTwoStepAlphabet : Finset (ℤ × ℤ) :=
  {(2, 0), (-2, 0), (0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)}

theorem twoStepAlphabet_eq_insert :
    twoStepAlphabet = insert (0, 0) nonBacktrackingTwoStepAlphabet := by decide
theorem zero_mem_twoStepAlphabet : ((0, 0) : ℤ × ℤ) ∈ twoStepAlphabet := by decide
theorem zero_notMem_nonBacktrackingTwoStepAlphabet :
    ((0, 0) : ℤ × ℤ) ∉ nonBacktrackingTwoStepAlphabet := by decide
theorem routeOffsets_backtracking_NS : routeOffsets [.N, .S] = [(0, 1), (0, 1)] := by decide

/-- Consecutive route offsets of the backtracking word `[.N, .S]` have difference `(0, 0)`, which
lies outside the eight-element `nonBacktrackingTwoStepAlphabet`. -/
theorem sub_routeOffsets_backtracking_NS_notMem :
    routeOffset [.N, .S] 1 - routeOffset [.N, .S] 0 ∉ nonBacktrackingTwoStepAlphabet := by
  decide

theorem routeOffset_succ_sub_mem_twoStepAlphabet (W : DirectionWord) {j : ℕ}
    (hj : j + 1 < W.length) : routeOffset W (j + 1) - routeOffset W j ∈ twoStepAlphabet := by
  rw [routeOffset_succ_sub_routeOffset W hj]
  exact Finset.mem_biUnion.mpr ⟨W[j], Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem routeOffset_succ_sub_mem_nonBacktrackingTwoStepAlphabet_iff (W : DirectionWord) {j : ℕ}
    (hj : j + 1 < W.length) :
    routeOffset W (j + 1) - routeOffset W j ∈ nonBacktrackingTwoStepAlphabet ↔
      W[j + 1] ≠ W[j].neg := by
  rw [routeOffset_succ_sub_routeOffset W hj]
  generalize W[j] = d₁; generalize W[j + 1] = d₂; cases d₁ <;> cases d₂ <;> decide

/-- Decodes an integer vector `v : ℤ × ℤ` as a cardinal step `Dir` if `v ∈ {(0, ±1), (±1, 0)}`. -/
@[expose]
def dirOfStep (v : ℤ × ℤ) : Option Dir :=
  if v = (0, 1) then some .N else if v = (1, 0) then some .E
  else if v = (0, -1) then some .S else if v = (-1, 0) then some .W else none

theorem dirOfStep_def (v : ℤ × ℤ) :
    dirOfStep v =
      if v = (0, 1) then some .N else if v = (1, 0) then some .E
      else if v = (0, -1) then some .S else if v = (-1, 0) then some .W else none := rfl

@[simp, grind =] theorem dirOfStep_step (d : Dir) : dirOfStep d.step = some d := by
  cases d <;> decide

@[simp]
theorem dirOfStep_eq_some_iff {v : ℤ × ℤ} {d : Dir} : dirOfStep v = some d ↔ d.step = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dirOfStep_step d⟩
  rw [dirOfStep_def] at h
  split_ifs at h with h1 h2 h3 h4
  · obtain ⟨rfl⟩ := Option.some.inj h; exact h1.symm
  · obtain ⟨rfl⟩ := Option.some.inj h; exact h2.symm
  · obtain ⟨rfl⟩ := Option.some.inj h; exact h3.symm
  · obtain ⟨rfl⟩ := Option.some.inj h; exact h4.symm

private def reconstructWordAux : ℤ × ℤ → Dir → List (ℤ × ℤ) → Option DirectionWord
  | _, _, [] => some []
  | prevQ, prevD, q :: qs =>
    match dirOfStep ((q - prevQ) - prevD.step) with
    | none => none
    | some d => Option.map (d :: ·) (reconstructWordAux q d qs)

/-- Recursive route reconstruction algorithm recovering `W` from an ordered offset list `Q` via
`d₀ := Q₀` and `d_{j+1} := (Q_{j+1} - Q_j) - d_j`. -/
def reconstructWord : List (ℤ × ℤ) → Option DirectionWord
  | [] => some []
  | q₀ :: qs =>
    match dirOfStep q₀ with
    | none => none
    | some d₀ => Option.map (d₀ :: ·) (reconstructWordAux q₀ d₀ qs)

/-- Integer-vector sequence `v_0 := Q_0`, `v_{j+1} := (Q_{j+1} - Q_j) - v_j` generated by the
route-reconstruction recursion. -/
def reconstructStepVec (Q : List (ℤ × ℤ)) : ℕ → ℤ × ℤ
  | 0 => Q.headD (0, 0)
  | j + 1 => (Q.getD (j + 1) (0, 0) - Q.getD j (0, 0)) - reconstructStepVec Q j

private lemma walkPos_cons_succ (d : Dir) (ds : DirectionWord) (j : ℕ) :
    walkPos (d :: ds) (j + 1) = d.step + walkPos ds j := by simp [walkPos_def]

private lemma routeOffsets_cons (d : Dir) (ds : DirectionWord) :
    routeOffsets (d :: ds) = d.step :: (routeOffsets ds).map (fun q ↦ (2 : ℤ) • d.step + q) := by
  rw [routeOffsets_def, routeOffsets_def, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.map_map, List.map_map]
  congr 1
  · rw [routeOffset_def, walkPos_zero, walkPos_cons_succ, walkPos_zero]; ext <;> simp
  · refine List.map_congr_left fun j _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [routeOffset_def, routeOffset_def, walkPos_cons_succ, walkPos_cons_succ, two_smul]; abel

private lemma reconstructWordAux_map_add (c prevQ : ℤ × ℤ) (prevD : Dir) (qs : List (ℤ × ℤ)) :
    reconstructWordAux (prevQ + c) prevD (qs.map (fun q ↦ q + c)) =
      reconstructWordAux prevQ prevD qs := by
  induction qs generalizing prevQ prevD with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, reconstructWordAux, show q + c - (prevQ + c) = q - prevQ by abel]
    cases dirOfStep (q - prevQ - prevD.step) <;> simp [ih]

private lemma reconstructWordAux_step_eq (d₀ : Dir) (qs : List (ℤ × ℤ)) :
    reconstructWordAux d₀.step d₀ qs =
      reconstructWord (qs.map (fun q ↦ q - (2 : ℤ) • d₀.step)) := by
  cases qs with
  | nil => rfl
  | cons q₁ rest =>
    simp only [List.map_cons, reconstructWordAux, reconstructWord,
      show q₁ - d₀.step - d₀.step = q₁ - (2 : ℤ) • d₀.step by rw [two_smul]; abel]
    cases dirOfStep (q₁ - (2 : ℤ) • d₀.step) with
    | none => rfl
    | some d₁ =>
      have hmap : rest.map (fun q ↦ q - (2 : ℤ) • d₀.step) =
          rest.map (fun q ↦ q + (-(2 : ℤ) • d₀.step)) :=
        List.map_congr_left fun _ _ ↦ by abel
      have heq := reconstructWordAux_map_add (-(2 : ℤ) • d₀.step) q₁ d₁ rest
      have hq : q₁ + -(2 : ℤ) • d₀.step = q₁ - (2 : ℤ) • d₀.step := by abel
      rw [hq, ← hmap] at heq
      dsimp only; rw [heq]

private lemma reconstructWord_cons_step (d₀ : Dir) (qs : List (ℤ × ℤ)) :
    reconstructWord (d₀.step :: qs) =
      Option.map (d₀ :: ·) (reconstructWord (qs.map (fun q ↦ q - (2 : ℤ) • d₀.step))) := by
  simp [reconstructWord, reconstructWordAux_step_eq]

@[simp, grind =]
theorem reconstructWord_routeOffsets (W : DirectionWord) :
    reconstructWord (routeOffsets W) = some W := by
  induction W with
  | nil => rfl
  | cons d ds ih =>
    rw [routeOffsets_cons, reconstructWord_cons_step, List.map_map,
      show ((fun q ↦ q - (2 : ℤ) • d.step) ∘ fun q ↦ (2 : ℤ) • d.step + q) = id from
        funext fun _ ↦ by dsimp only [Function.comp_apply, id_eq]; abel,
      List.map_id, ih]
    rfl

/-- Distinct direction words generate distinct ordered offset lists `routeOffsets W`. -/
theorem routeOffsets_injective : Function.Injective routeOffsets := fun _ _ h ↦ by
  simpa using congrArg reconstructWord h

theorem routeOffsets_eq_of_reconstructWord {Q : List (ℤ × ℤ)} {W : DirectionWord}
    (h : reconstructWord Q = some W) : routeOffsets W = Q := by
  induction W generalizing Q with
  | nil =>
    cases Q with
    | nil => rfl
    | cons q₀ qs => rw [reconstructWord] at h; cases h0 : dirOfStep q₀ <;> simp [h0] at h
  | cons d ds ih =>
    cases Q with
    | nil => simp [reconstructWord] at h
    | cons q₀ qs =>
      rw [reconstructWord] at h
      cases hdir : dirOfStep q₀ with
      | none => simp [hdir] at h
      | some d₀ =>
        rw [hdir, Option.map_eq_some_iff] at h
        obtain ⟨ds', haux, hcons⟩ := h; obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
        have hq₀ := dirOfStep_eq_some_iff.mp hdir; subst hq₀
        rw [reconstructWordAux_step_eq] at haux
        rw [routeOffsets_cons, ih haux, List.map_map]
        congr 1
        rw [show ((fun q ↦ (2 : ℤ) • d₀.step + q) ∘ fun q ↦ q - (2 : ℤ) • d₀.step) = id from
          funext fun _ ↦ by dsimp only [Function.comp_apply, id_eq]; abel, List.map_id]

theorem reconstructWord_eq_some_iff {Q : List (ℤ × ℤ)} {W : DirectionWord} :
    reconstructWord Q = some W ↔ routeOffsets W = Q :=
  ⟨routeOffsets_eq_of_reconstructWord, fun h ↦ h ▸ reconstructWord_routeOffsets W⟩

private lemma reconstructStepVec_cons_succ (d₀ : Dir) (qs : List (ℤ × ℤ)) (j : ℕ)
    (hj : j < qs.length) :
    reconstructStepVec (d₀.step :: qs) (j + 1) =
      reconstructStepVec (qs.map (fun q ↦ q - (2 : ℤ) • d₀.step)) j := by
  induction j with
  | zero =>
    cases qs with
    | nil => cases hj
    | cons q₁ rest => simp [reconstructStepVec, two_smul]; abel
  | succ j ih =>
    have hj0 : j < qs.length := by omega
    conv_lhs => rw [reconstructStepVec]
    conv_rhs => rw [reconstructStepVec]
    rw [ih hj0]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj0, List.getElem?_map, Option.map_some, Option.getD_some]
    abel

private lemma reconstructWord_isSome_of_stepVec {Q : List (ℤ × ℤ)}
    (hcard : ∀ j, j < Q.length →
      reconstructStepVec Q j ∈ (Finset.univ : Finset Dir).image Dir.step) :
    (reconstructWord Q).isSome := by
  induction ht : Q.length generalizing Q with
  | zero => have hnil := List.eq_nil_of_length_eq_zero ht; subst hnil; rfl
  | succ n ih =>
    cases Q with
    | nil => cases ht
    | cons q₀ qs =>
      obtain ⟨d₀, _, hd₀⟩ := Finset.mem_image.mp (hcard 0 (by simp))
      simp only [reconstructStepVec, List.headD_cons] at hd₀; subst hd₀
      have hqs : ∀ j, j < (qs.map (fun q ↦ q - (2 : ℤ) • d₀.step)).length →
          reconstructStepVec (qs.map (fun q ↦ q - (2 : ℤ) • d₀.step)) j ∈
            (Finset.univ : Finset Dir).image Dir.step := fun j hj ↦ by
        rw [List.length_map] at hj; rw [← reconstructStepVec_cons_succ d₀ qs j hj]
        exact hcard (j + 1) (by simp [hj])
      rw [reconstructWord_cons_step, Option.isSome_map]
      exact ih hqs (by simp_all)

private lemma reconstructStepVec_routeOffsets (W : DirectionWord) {j : ℕ} (hj : j < W.length) :
    reconstructStepVec (routeOffsets W) j = W[j].step := by
  induction j with
  | zero =>
    cases W with | nil => simp at hj | cons d ds => simp [routeOffsets_cons, reconstructStepVec]
  | succ j ih =>
    have h1 : (routeOffsets W).getD (j + 1) (0, 0) = routeOffset W (j + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
      simp [routeOffsets_def]
    have h0 : (routeOffsets W).getD j (0, 0) = routeOffset W j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
      simp [routeOffsets_def]
    rw [reconstructStepVec, h1, h0, ih (by omega), routeOffset_succ_sub_routeOffset W hj]; abel

/-- Exact characterization and uniqueness of ordered integer-offset lists realizable as
`routeOffsets W` for a direction word `W`. -/
theorem existsUnique_routeOffsets_eq_iff (Q : List (ℤ × ℤ)) :
    (∃! W : DirectionWord, routeOffsets W = Q) ↔
      (Q = [] ∨
        ∃ _ : 0 < Q.length,
          Q[0] ∈ (Finset.univ : Finset Dir).image Dir.step ∧
          (∀ j (_ : j + 1 < Q.length), Q[j + 1] - Q[j] ∈ twoStepAlphabet) ∧
          (∀ j (_ : j < Q.length),
            reconstructStepVec Q j ∈ (Finset.univ : Finset Dir).image Dir.step)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, rfl, _⟩
    by_cases hW : W = []
    · subst hW; exact Or.inl (by simp [routeOffsets_def])
    · right
      have hw : 0 < W.length := List.length_pos_iff.mpr hW
      refine ⟨by simpa using hw, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · cases W with | nil => contradiction | cons d ds => simp [routeOffsets_cons]
      · rw [length_routeOffsets] at hj
        simpa [routeOffsets_def] using routeOffset_succ_sub_mem_twoStepAlphabet W hj
      · rw [length_routeOffsets] at hj; rw [reconstructStepVec_routeOffsets W hj]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro (rfl | ⟨_, _, _, hcard⟩)
    · refine ⟨[], by simp [routeOffsets_def], fun W hW ↦ ?_⟩
      exact routeOffsets_injective (hW.trans (by simp [routeOffsets_def]))
    · obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp (reconstructWord_isSome_of_stepVec hcard)
      have hWQ := routeOffsets_eq_of_reconstructWord hW
      exact ⟨W, hWQ, fun W' hW' ↦ routeOffsets_injective (hW'.trans hWQ.symm)⟩

theorem exists_routeOffsets_eq_iff (Q : List (ℤ × ℤ)) :
    (∃ W : DirectionWord, routeOffsets W = Q) ↔
      (Q = [] ∨
        ∃ _ : 0 < Q.length,
          Q[0] ∈ (Finset.univ : Finset Dir).image Dir.step ∧
          (∀ j (_ : j + 1 < Q.length), Q[j + 1] - Q[j] ∈ twoStepAlphabet) ∧
          (∀ j (_ : j < Q.length),
            reconstructStepVec Q j ∈ (Finset.univ : Finset Dir).image Dir.step)) := by
  rw [← existsUnique_routeOffsets_eq_iff]
  exact ⟨fun ⟨W, hW⟩ ↦ ⟨W, hW, fun W' hW' ↦ routeOffsets_injective (hW'.trans hW.symm)⟩,
    fun ⟨W, hW, _⟩ ↦ ⟨W, hW⟩⟩

/-- Non-realizable odd-parity three-point pattern `{(1, 2), (3, 2), (5, 2)}` disjoint from cardinal
unit steps. -/
def nonrealizablePattern : Finset (ℤ × ℤ) := {(1, 2), (3, 2), (5, 2)}

theorem odd_sum_of_mem_nonrealizablePattern :
    ∀ q ∈ nonrealizablePattern, Odd (q.1 + q.2) := by decide
theorem disjoint_nonrealizablePattern_steps :
    Disjoint nonrealizablePattern ((Finset.univ : Finset Dir).image Dir.step) := by decide

/-- No direction word `W` has support pattern equal to `nonrealizablePattern`. -/
theorem not_exists_supportPattern_eq_nonrealizablePattern :
    ¬ ∃ W : DirectionWord, supportPattern W = nonrealizablePattern := by
  rintro ⟨W, hW⟩
  cases W with
  | nil => exact absurd ((by decide : supportPattern [] = ∅).symm.trans hW) (by decide)
  | cons d ds =>
    have hmem : d.step ∈ supportPattern (d :: ds) :=
      mem_supportPattern_iff.mpr ⟨0, by simp, by
        rw [routeOffset_def, walkPos_zero, walkPos_cons_succ, walkPos_zero]; ext <;> simp⟩
    exact Finset.disjoint_left.mp disjoint_nonrealizablePattern_steps (hW ▸ hmem)
      (Finset.mem_image_of_mem _ (Finset.mem_univ d))

/-! ### Section VI: Rectangle admissibility bound and pattern group-algebra encoding -/

/-- Signed route-offset difference set `D(W) = {±(Q_j - Q_i) : i < j}`. -/
def signedDiffSet (W : DirectionWord) : Finset (ℤ × ℤ) :=
  (((Finset.univ : Finset (Fin W.length)) ×ˢ
    (Finset.univ : Finset (Fin W.length))).filter fun p ↦ p.1 < p.2).biUnion
    fun p ↦ {routeOffset W p.2 - routeOffset W p.1, -(routeOffset W p.2 - routeOffset W p.1)}

@[simp]
theorem mem_signedDiffSet_iff {W : DirectionWord} {v : ℤ × ℤ} :
    v ∈ signedDiffSet W ↔
      ∃ i j : Fin W.length, i ≠ j ∧ routeOffset W j - routeOffset W i = v := by
  simp only [signedDiffSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  exact ⟨fun ⟨i, j, hij, h⟩ ↦ h.elim (fun h ↦ ⟨i, j, ne_of_lt hij, h.symm⟩)
      (fun h ↦ ⟨j, i, ne_of_gt hij, by rw [h]; abel⟩),
    fun ⟨i, j, hne, h⟩ ↦ (lt_or_gt_of_ne hne).elim (fun hij ↦ ⟨i, j, hij, Or.inl h.symm⟩)
      (fun hji ↦ ⟨j, i, hji, Or.inr (by rw [← h]; abel)⟩)⟩

/-- Conservative wrap-around collision test set `D(W) ∪ (D(W) + D(W)) ∪ (D(W) - D(W))`. -/
def admissibilityTestSet (W : DirectionWord) : Finset (ℤ × ℤ) :=
  signedDiffSet W ∪
    (signedDiffSet W ×ˢ signedDiffSet W).image (fun p ↦ p.1 + p.2) ∪
    (signedDiffSet W ×ˢ signedDiffSet W).image (fun p ↦ p.1 - p.2)

theorem subset_admissibilityTestSet (W : DirectionWord) :
    signedDiffSet W ⊆ admissibilityTestSet W :=
  Finset.subset_union_left.trans Finset.subset_union_left

private lemma int_eq_zero_of_natAbs_lt_of_cast_eq_zero {z : ℤ} {L : ℕ}
    (hlt : z.natAbs < L) (h0 : (z : ZMod L) = 0) : z = 0 :=
  Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z L).mp h0)) hlt)

/-- Under the rectangle admissibility bound on `admissibilityTestSet W`, any vector in
`admissibilityTestSet W` that vanishes modulo `(Lx, Ly)` must equal `(0, 0)`. -/
theorem eq_zero_of_mem_admissibilityTestSet_of_torus_eq_zero {W : DirectionWord} {Lx Ly : ℕ}
    (hbound : ∀ v ∈ admissibilityTestSet W, v.1.natAbs < Lx ∧ v.2.natAbs < Ly)
    {v : ℤ × ℤ} (hv : v ∈ admissibilityTestSet W)
    (hmod : ((v.1 : ZMod Lx), (v.2 : ZMod Ly)) = (0, 0)) : v = (0, 0) := by
  obtain ⟨hx, hy⟩ := hbound v hv; obtain ⟨hmx, hmy⟩ := Prod.mk.inj hmod
  exact Prod.ext (int_eq_zero_of_natAbs_lt_of_cast_eq_zero hx hmx)
    (int_eq_zero_of_natAbs_lt_of_cast_eq_zero hy hmy)

/-- Contrapositive rectangle admissibility bound: under `hbound`, no nonzero element of
`admissibilityTestSet W` vanishes modulo `(Lx, Ly)`. -/
theorem torus_ne_zero_of_mem_admissibilityTestSet {W : DirectionWord} {Lx Ly : ℕ}
    (hbound : ∀ v ∈ admissibilityTestSet W, v.1.natAbs < Lx ∧ v.2.natAbs < Ly)
    {v : ℤ × ℤ} (hv : v ∈ admissibilityTestSet W) (hne : v ≠ (0, 0)) :
    ((v.1 : ZMod Lx), (v.2 : ZMod Ly)) ≠ (0, 0) :=
  fun hmod ↦ hne (eq_zero_of_mem_admissibilityTestSet_of_torus_eq_zero hbound hv hmod)

/-- When every difference in `signedDiffSet W` has coordinates smaller in absolute value than
`(Lx, Ly)`, a duplicate-free `routeOffsets W` remains duplicate-free modulo `(Lx, Ly)`. -/
theorem nodup_map_routeOffsets_of_signedDiffSet_bound {W : DirectionWord} {Lx Ly : ℕ}
    (hnodup : (routeOffsets W).Nodup)
    (hbound : ∀ v ∈ signedDiffSet W, v.1.natAbs < Lx ∧ v.2.natAbs < Ly) :
    ((routeOffsets W).map (fun q : ℤ × ℤ ↦ ((q.1 : ZMod Lx), (q.2 : ZMod Ly)))).Nodup := by
  rw [routeOffsets_def, List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  have hi' : i < W.length := List.mem_range.mp hi
  have hj' : j < W.length := List.mem_range.mp hj
  by_contra hne
  obtain ⟨hx, hy⟩ := hbound _
    (mem_signedDiffSet_iff.mpr ⟨⟨i, hi'⟩, ⟨j, hj'⟩, fun h ↦ hne (congrArg Fin.val h), rfl⟩)
  obtain ⟨hmx, hmy⟩ := Prod.mk.inj heq
  have hzx := int_eq_zero_of_natAbs_lt_of_cast_eq_zero hx (by simp [hmx])
  have hzy := int_eq_zero_of_natAbs_lt_of_cast_eq_zero hy (by simp [hmy])
  simp only [Prod.fst_sub, Prod.snd_sub] at hzx hzy
  rw [routeOffsets_def] at hnodup
  exact hne ((List.nodup_map_iff_inj_on List.nodup_range).mp hnodup i hi j hj
    (Prod.ext (by omega) (by omega)))

/-- Under the rectangle admissibility bound on `admissibilityTestSet W`, reduction modulo
`(Lx, Ly)` is injective on `signedDiffSet W`. -/
theorem injOn_torusCast_signedDiffSet {W : DirectionWord} {Lx Ly : ℕ}
    (hbound : ∀ v ∈ admissibilityTestSet W, v.1.natAbs < Lx ∧ v.2.natAbs < Ly) :
    Set.InjOn (fun v : ℤ × ℤ ↦ ((v.1 : ZMod Lx), (v.2 : ZMod Ly)))
      (signedDiffSet W : Set (ℤ × ℤ)) := fun u hu v hv heq ↦ by
  obtain ⟨hmx, hmy⟩ := Prod.mk.inj heq
  exact sub_eq_zero.mp (eq_zero_of_mem_admissibilityTestSet_of_torus_eq_zero hbound
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩))
    (Prod.ext (by simp [hmx]) (by simp [hmy])))

/-- Group-algebra encoding `h_P(x, y) = ∑_{(a, b) ∈ P} x^a y^b` of a finite offset pattern `P`
in `AddMonoidAlgebra (ZMod 2) (ZMod Lx × ZMod Ly)`. -/
noncomputable def patternGroupAlgebraElem (Lx Ly : ℕ) (P : Finset (ℤ × ℤ)) :
    AddMonoidAlgebra (ZMod 2) (ZMod Lx × ZMod Ly) :=
  ∑ q ∈ P, AddMonoidAlgebra.single ((q.1 : ZMod Lx), (q.2 : ZMod Ly)) 1

theorem patternGroupAlgebraElem_def (Lx Ly : ℕ) (P : Finset (ℤ × ℤ)) :
    patternGroupAlgebraElem Lx Ly P =
      ∑ q ∈ P, AddMonoidAlgebra.single ((q.1 : ZMod Lx), (q.2 : ZMod Ly)) 1 := by rfl

/-- Translating a finite offset pattern `P` by `(u, v)` multiplies `patternGroupAlgebraElem` on the
left by the monomial `AddMonoidAlgebra.single (u, v) 1`. -/
theorem single_mul_patternGroupAlgebraElem (Lx Ly : ℕ) (P : Finset (ℤ × ℤ)) (u v : ℤ) :
    AddMonoidAlgebra.single ((u : ZMod Lx), (v : ZMod Ly)) (1 : ZMod 2) *
        patternGroupAlgebraElem Lx Ly P =
      patternGroupAlgebraElem Lx Ly (P.image fun q ↦ (q.1 + u, q.2 + v)) := by
  rw [patternGroupAlgebraElem_def, patternGroupAlgebraElem_def, Finset.mul_sum, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [AddMonoidAlgebra.single_mul_single, one_mul]; congr 1
    ext <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
  · intro q₁ _ q₂ _ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)

/-- Translating a finite offset pattern `P` by `(u, v)` multiplies `patternGroupAlgebraElem` on the
right by the monomial `AddMonoidAlgebra.single (u, v) 1`. -/
theorem patternGroupAlgebraElem_mul_single (Lx Ly : ℕ) (P : Finset (ℤ × ℤ)) (u v : ℤ) :
    patternGroupAlgebraElem Lx Ly P *
        AddMonoidAlgebra.single ((u : ZMod Lx), (v : ZMod Ly)) (1 : ZMod 2) =
      patternGroupAlgebraElem Lx Ly (P.image fun q ↦ (q.1 + u, q.2 + v)) := by
  rw [mul_comm, single_mul_patternGroupAlgebraElem]

end Papers.arxiv_2602_19057
