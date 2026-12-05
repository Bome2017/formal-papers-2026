module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28954.LowerBoundRegular
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

/-!
# Unconditional Lower Bounds for `AtMostOne` and `AtMost_k` Encodings

This module formalizes Parts 2 and 3 of Appendix B (`appendix/amo_lower_bound_fixed.tex:98-192`),
Theorem `thm:lower-bound` (`main.tex:204-206`), and Corollary `cor:lower-bound-amk`
(`main.tex:404-409`) of *Near-Optimal Encodings of Cardinality Constraints* (`arXiv:2603.28954`).

All results are proved for arbitrary clause sets (`Cslib.Logic.PL.ClauseSet`) and immediately
transferred to list-based `Cslib.Logic.PL.CNF` formulas via `card_toClauseSet_le_length`.

## Main definitions

* `Papers.arxiv_2603_28954.restrictInputs`: restriction of a clause set by an input assignment.
* `Papers.arxiv_2603_28954.coreClauses`: core clauses `φ \ ⋃ k, Q_{φ, k}`.
* `Papers.arxiv_2603_28954.singleAssign`: one-hot input assignment `τᵢ`.

## Main results

* `Papers.arxiv_2603_28954.lem_distinct_edges` (`lem-distinct-edges`)
* `Papers.arxiv_2603_28954.lem_pairwise_distinct` (`lem-pairwise-distinct`)
* `Papers.arxiv_2603_28954.lem_two_edge_conflict` (`lem-two-edge-conflict`)
* `Papers.arxiv_2603_28954.lem_switching_witness` (`lem-switching-witness`)
* `Papers.arxiv_2603_28954.lem_regular_lb` (`lem-regular-lb`)
* `Papers.arxiv_2603_28954.lem_lower_bound_p` (`lem-lower-bound-p`)
* `Papers.arxiv_2603_28954.thm_lower_bound`, `thm_lower_bound_cnf` (`thm:lower-bound`)
* `Papers.arxiv_2603_28954.cor_lower_bound_amk`, `cor_lower_bound_amk_cnf` (`cor:lower-bound-amk`)
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Part 2: Bounding Generalized `P`-Encodings in Regular Form -/

/-- Helper: in regular form, `qClauses φ i` consists of `{(inl i, false), (inr e.1, e.2)}`
for `e ∈ edgeLiterals φ i`, and `(edgeLiterals φ i).card = 2`. -/
private theorem regularForm_qClauses_and_edgeLiterals {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} (hreg : IsRegularForm φ) (i : Fin n) :
    (edgeLiterals φ i).card = 2 ∧
    (∀ C ∈ qClauses φ i, ∃ e ∈ edgeLiterals φ i,
      C = {(Sum.inl i, false), (Sum.inr e.1, e.2)}) ∧
    (∀ e ∈ edgeLiterals φ i,
      ({(Sum.inl i, false), (Sum.inr e.1, e.2)} : Finset (Literal (Fin n ⊕ Y))) ∈
        qClauses φ i) := by
  have hmap : qClauses φ i =
      (edgeLiterals φ i).image (fun e : Literal Y =>
        ({(Sum.inl i, false), (Sum.inr e.1, e.2)} : Finset (Literal (Fin n ⊕ Y)))) := by
    ext C
    simp only [Finset.mem_image, mem_edgeLiterals_iff]
    constructor
    · intro hC
      obtain ⟨hcard2, honly⟩ := (hreg.2 i).2 C hC
      have hCφ : C ∈ φ := (Finset.mem_filter.mp hC).1
      have hCi : (Sum.inl i, false) ∈ C := (Finset.mem_filter.mp hC).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCi
      rcases hCi with rfl | rfl
      · cases b with
        | mk v p =>
          cases v with
          | inl j =>
            have := honly (Sum.inl j, p) (by simp) j rfl
            exact absurd this.symm hab
          | inr y =>
            exact ⟨(y, p), hCφ, rfl⟩
      · cases a with
        | mk v p =>
          cases v with
          | inl j =>
            have := honly (Sum.inl j, p) (by simp) j rfl
            exact absurd this hab
          | inr y =>
            refine ⟨(y, p), ?_, Finset.pair_comm _ _⟩
            rwa [Finset.pair_comm]
    · rintro ⟨e, hmem, rfl⟩
      exact Finset.mem_filter.mpr ⟨hmem, by simp⟩
  have hinj : Function.Injective (fun e : Literal Y =>
      ({(Sum.inl i, false), (Sum.inr e.1, e.2)} : Finset (Literal (Fin n ⊕ Y)))) := by
    intro e₁ e₂ h
    dsimp only at h
    have hmem : (Sum.inr e₁.1, e₁.2) ∈
        ({(Sum.inl i, false), (Sum.inr e₂.1, e₂.2)} : Finset (Literal (Fin n ⊕ Y))) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sum.inr.injEq] at hmem
    rcases hmem with ⟨habs, -⟩ | ⟨h1, h2⟩
    · simp at habs
    · exact Prod.ext h1 h2
  have hcard_eq : (edgeLiterals φ i).card = 2 := by
    have h1 := (hreg.2 i).1
    rw [hmap, Finset.card_image_of_injective _ hinj] at h1
    exact h1
  refine ⟨hcard_eq, fun C hC => ?_, fun e he => ?_⟩
  · rw [hmap, Finset.mem_image] at hC
    obtain ⟨e, he, rfl⟩ := hC
    exact ⟨e, he, rfl⟩
  · exact Finset.mem_filter.mpr ⟨mem_edgeLiterals_iff.mp he, by simp⟩

/-- **Lemma `lem-distinct-edges`** (`appendix/amo_lower_bound_fixed.tex:100-105`):
If `φ` is a generalized `P`-encoding in regular form and `i ≠ j`, then `L_{φ, i} ≠ L_{φ, j}`. -/
theorem lem_distinct_edges {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} (hreg : IsRegularForm φ) {i j : Fin n} (hij : i ≠ j) :
    edgeLiterals φ i ≠ edgeLiterals φ j := by
  intro heq
  obtain ⟨σ, hσ, hσi⟩ := hreg.1.1 i
  have hLi : ∀ e ∈ edgeLiterals φ i, σ (Sum.inr e.1) = e.2 := by
    intro e he
    have hcl := mem_edgeLiterals_iff.mp he
    obtain ⟨l, hl, hσl⟩ := hσ _ hcl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simp [hσi] at hσl
    · exact hσl
  let σ' := Function.update σ (Sum.inl j) true
  have hσ' : φ.Sat σ' := by
    intro C hC
    by_cases hCj : (Sum.inl j, false) ∈ C
    · have hCq : C ∈ qClauses φ j := Finset.mem_filter.mpr ⟨hC, hCj⟩
      obtain ⟨e, hej, rfl⟩ := (regularForm_qClauses_and_edgeLiterals hreg j).2.1 C hCq
      exact ⟨(Sum.inr e.1, e.2), by simp, by simp [σ', hLi e (heq ▸ hej)]⟩
    · obtain ⟨l, hl, hσl⟩ := hσ C hC
      refine ⟨l, hl, ?_⟩
      by_cases hlj : l.1 = Sum.inl j
      · cases l with
        | mk v b =>
          simp only at hlj; subst hlj
          cases b with
          | false => exact absurd hl hCj
          | true => simp [σ']
      · simp [σ', hlj, hσl]
  exact hreg.1.2 i j hij σ' hσ' ⟨by simp [σ', hij, hσi], by simp [σ']⟩

/-- **Lemma `lem-pairwise-distinct`** (`appendix/amo_lower_bound_fixed.tex:109-114`):
If `φ` is in regular form and three distinct inputs `i, j, k` have `L_{φ, i} = {ℓ, ℓ₁}`,
`L_{φ, j} = {ℓ, ℓ₂}`, `L_{φ, k} = {ℓ, ℓ₃}`, then `ℓ₁.1, ℓ₂.1, ℓ₃.1` are pairwise distinct. -/
theorem lem_pairwise_distinct {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} (hreg : IsRegularForm φ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {l l₁ l₂ l₃ : Literal Y}
    (hi : edgeLiterals φ i = {l, l₁})
    (hj : edgeLiterals φ j = {l, l₂})
    (hk : edgeLiterals φ k = {l, l₃}) :
    l₁.1 ≠ l₂.1 ∧ l₁.1 ≠ l₃.1 ∧ l₂.1 ≠ l₃.1 := by
  have hpair : ∀ {a b c : Fin n} {la lb lc : Literal Y},
      a ≠ b → a ≠ c → b ≠ c →
      edgeLiterals φ a = {l, la} → edgeLiterals φ b = {l, lb} → edgeLiterals φ c = {l, lc} →
      la.1 ≠ lb.1 := by
    intro a b c la lb lc hab hac hbc ha hb hc heqv
    by_cases heql : la = lb
    · exact lem_distinct_edges hreg hab (ha.trans (heql ▸ hb.symm))
    · have hcomp : lb = Std.Sat.Literal.negate la := by
        cases la with | mk y₁ b₁ => cases lb with | mk y₂ b₂ =>
          simp only at heqv; subst heqv
          cases b₁ <;> cases b₂ <;> simp_all [Std.Sat.Literal.negate]
      obtain ⟨σ, hσ, hσc⟩ := hreg.1.1 c
      have hσl : σ (Sum.inr l.1) = l.2 := by
        have hlc : l ∈ edgeLiterals φ c := by rw [hc]; simp
        have hmem := mem_edgeLiterals_iff.mp hlc
        obtain ⟨m, hm, hσm⟩ := hσ _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · simp [hσc] at hσm
        · exact hσm
      have hflip : ∀ (r : Fin n) (lr : Literal Y), r ≠ c → edgeLiterals φ r = {l, lr} →
          σ (Sum.inr lr.1) = lr.2 → False := by
        intro r lr hrc hr hσlr
        let σ' := Function.update σ (Sum.inl r) true
        have hσ' : φ.Sat σ' := by
          intro C hC
          by_cases hCr : (Sum.inl r, false) ∈ C
          · obtain ⟨e, her, rfl⟩ := (regularForm_qClauses_and_edgeLiterals hreg r).2.1 C
              (Finset.mem_filter.mpr ⟨hC, hCr⟩)
            rw [hr, Finset.mem_insert, Finset.mem_singleton] at her
            rcases her with h1 | h2
            · exact ⟨(Sum.inr e.1, e.2), by simp, by rw [h1]; simp [σ', hσl]⟩
            · exact ⟨(Sum.inr e.1, e.2), by simp, by rw [h2]; simp [σ', hσlr]⟩
          · obtain ⟨m, hm, hσm⟩ := hσ C hC
            refine ⟨m, hm, ?_⟩
            by_cases hmr : m.1 = Sum.inl r
            · cases m with
              | mk v p =>
                simp only at hmr; subst hmr
                cases p with
                | false => exact absurd hm hCr
                | true => simp [σ']
            · simp [σ', hmr, hσm]
        exact hreg.1.2 r c hrc σ' hσ' ⟨by simp [σ'], by simp [σ', hrc.symm, hσc]⟩
      by_cases h1 : σ (Sum.inr la.1) = la.2
      · exact hflip a la hac ha h1
      · have h2 : σ (Sum.inr lb.1) = lb.2 := by
          rw [hcomp]
          cases la with | mk y b₁ =>
            simp only [Std.Sat.Literal.negate] at h1 ⊢
            cases b₁ <;> cases hsy : σ (Sum.inr y) <;> simp [hsy] at h1 ⊢
        exact hflip b lb hbc hb h2
  exact ⟨hpair hij hik hjk hi hj hk, hpair hik hij hjk.symm hi hk hj,
    hpair hjk hij.symm hik.symm hj hk hi⟩

/-- Restrict a clause set `ψ` over `Fin n ⊕ Y` by a total assignment `τ : Fin n → Bool` on the
input variables, yielding a clause set over `Y`. -/
def restrictInputs {n : ℕ} {Y : Type*} [DecidableEq Y]
    (ψ : ClauseSet (Fin n ⊕ Y)) (τ : Fin n → Bool) : ClauseSet Y :=
  (ψ.filter fun C => ∀ i : Fin n, (Sum.inl i, τ i) ∉ C).image fun C =>
    C.biUnion fun l =>
      match l.1 with
      | Sum.inl _ => ∅
      | Sum.inr y => {(y, l.2)}

/-- Restricting inputs does not increase clause-set cardinality. -/
theorem card_restrictInputs_le {n : ℕ} {Y : Type*} [DecidableEq Y]
    (ψ : ClauseSet (Fin n ⊕ Y)) (τ : Fin n → Bool) :
    (restrictInputs ψ τ).card ≤ ψ.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Exact satisfaction equivalence for `restrictInputs`. -/
theorem sat_restrictInputs_iff {n : ℕ} {Y : Type*} [DecidableEq Y]
    (ψ : ClauseSet (Fin n ⊕ Y)) (τ : Fin n → Bool) (σ : Y → Bool) :
    (restrictInputs ψ τ).Sat σ ↔ ψ.Sat (Sum.elim τ σ) := by
  simp only [ClauseSet.Sat, restrictInputs, Finset.mem_image, Finset.mem_filter,
    forall_exists_index, and_imp]
  constructor
  · intro h C hC
    by_cases hsat : ∃ i : Fin n, (Sum.inl i, τ i) ∈ C
    · obtain ⟨i, hi⟩ := hsat
      exact ⟨(Sum.inl i, τ i), hi, rfl⟩
    · push Not at hsat
      obtain ⟨e, he, hσe⟩ := h _ C hC hsat rfl
      simp only [Finset.mem_biUnion] at he
      obtain ⟨⟨v, p⟩, hvp, hmem⟩ := he
      cases v with
      | inl _ => simp at hmem
      | inr y =>
        simp only [Finset.mem_singleton] at hmem
        subst hmem
        exact ⟨(Sum.inr y, p), hvp, hσe⟩
  · intro h D C hC hnsat hDeq
    subst hDeq
    obtain ⟨⟨v, p⟩, hvp, hσvp⟩ := h C hC
    cases v with
    | inl i =>
      have hp : p = τ i := hσvp.symm
      subst hp
      exact absurd hvp (hnsat i)
    | inr y =>
      refine ⟨(y, p), Finset.mem_biUnion.mpr ⟨(Sum.inr y, p), hvp, by simp⟩, hσvp⟩

/-- The core subformula `ψ = φ \ ⋃ k, Q_{φ, k}` of a regular-form encoding. -/
def coreClauses {n : ℕ} {Y : Type*} [DecidableEq Y] (φ : ClauseSet (Fin n ⊕ Y)) :
    ClauseSet (Fin n ⊕ Y) :=
  φ \ (Finset.univ : Finset (Fin n)).biUnion (qClauses φ)

/-- The one-hot input assignment `τ_i` setting `x_i = true` and `x_k = false` for `k ≠ i`. -/
def singleAssign {n : ℕ} (i : Fin n) : Fin n → Bool := fun k => decide (k = i)

/-- **Lemma `lem-two-edge-conflict`** (`appendix/amo_lower_bound_fixed.tex:118-138`):
Let `φ` be a generalized `P`-encoding in regular form, `ψ = φ \ ⋃ k, Q_{φ, k}`, and `i ≠ j` with
`L_{φ, i} = {l_{i,1}, l_{i,2}}` and `L_{φ, j} = {l_{j,1}, l_{j,2}}`. Then
`ψ|_{τ_i} ∧ l_{i,1} ∧ l_{i,2} ∧ l_{j,1} ∧ l_{j,2}` is unsatisfiable. -/
theorem lem_two_edge_conflict {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} (hreg : IsRegularForm φ) {i j : Fin n} (hij : i ≠ j)
    {li1 li2 lj1 lj2 : Literal Y}
    (hi : edgeLiterals φ i = {li1, li2}) (hj : edgeLiterals φ j = {lj1, lj2})
    (σ : Y → Bool) :
    ¬((restrictInputs (coreClauses φ) (singleAssign i)).Sat σ ∧
      σ li1.1 = li1.2 ∧ σ li2.1 = li2.2 ∧ σ lj1.1 = lj1.2 ∧ σ lj2.1 = lj2.2) := by
  rintro ⟨hsat_i, hli1, hli2, hlj1, hlj2⟩
  let τij : Fin n → Bool := fun k => decide (k = i ∨ k = j)
  have hsub : restrictInputs (coreClauses φ) τij ⊆
      restrictInputs (coreClauses φ) (singleAssign i) := by
    apply Finset.image_subset_image
    intro C hC
    simp only [Finset.mem_filter] at hC ⊢
    refine ⟨hC.1, fun k hk => ?_⟩
    have hno_neg : (Sum.inl k, false) ∉ C := by
      intro hneg
      have hCφ : C ∈ φ := (Finset.mem_sdiff.mp hC.1).1
      have hCq : C ∈ (Finset.univ : Finset (Fin n)).biUnion (qClauses φ) :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hCφ, hneg⟩⟩
      exact (Finset.mem_sdiff.mp hC.1).2 hCq
    by_cases hki : k = i
    · subst hki
      have h1 : singleAssign k k = true := by simp [singleAssign]
      have h2 : τij k = true := by simp [τij]
      rw [h1] at hk
      exact hC.2 k (h2.symm ▸ hk)
    · have h1 : singleAssign i k = false := by simp [singleAssign, hki]
      rw [h1] at hk
      exact hno_neg hk
  have hsat_ij : (coreClauses φ).Sat (Sum.elim τij σ) :=
    (sat_restrictInputs_iff _ _ _).mp fun D hD => hsat_i D (hsub hD)
  have hsat_φ : φ.Sat (Sum.elim τij σ) := by
    intro C hC
    by_cases hCu : C ∈ (Finset.univ : Finset (Fin n)).biUnion (qClauses φ)
    · obtain ⟨k, -, hCk⟩ := Finset.mem_biUnion.mp hCu
      by_cases hki : k = i
      · subst hki
        obtain ⟨e, he, rfl⟩ := (regularForm_qClauses_and_edgeLiterals hreg k).2.1 C hCk
        rw [hi, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with h1 | h2
        · exact ⟨(Sum.inr e.1, e.2), by simp, by rw [h1]; exact hli1⟩
        · exact ⟨(Sum.inr e.1, e.2), by simp, by rw [h2]; exact hli2⟩
      · by_cases hkj : k = j
        · subst hkj
          obtain ⟨e, he, rfl⟩ := (regularForm_qClauses_and_edgeLiterals hreg k).2.1 C hCk
          rw [hj, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with h1 | h2
          · exact ⟨(Sum.inr e.1, e.2), by simp, by rw [h1]; exact hlj1⟩
          · exact ⟨(Sum.inr e.1, e.2), by simp, by rw [h2]; exact hlj2⟩
        · exact ⟨(Sum.inl k, false), (Finset.mem_filter.mp hCk).2, by simp [τij, hki, hkj]⟩
    · exact hsat_ij C (Finset.mem_sdiff.mpr ⟨hC, hCu⟩)
  exact hreg.1.2 i j hij (Sum.elim τij σ) hsat_φ ⟨by simp [τij], by simp [τij]⟩

/-- **Lemma `lem-switching-witness`** (`appendix/amo_lower_bound_fixed.tex:140-147`):
Let `F` be a clause set satisfied by `α` and falsified by `α_i` (`i ∈ ι`). Then for each `i`,
there exist a clause `C_i ∈ F` and a literal `m_i` such that `α_i ⊨ m_i`, `α ⊨ ¬m_i`, and
`¬m_i ∈ C_i`; moreover, if `C_i = C_j`, then `α_i ⊨ m_j` and `α_j ⊨ m_i`. -/
theorem lem_switching_witness {V ι : Type*} (F : ClauseSet V)
    (α : V → Bool) (hα : F.Sat α) (αs : ι → V → Bool) (hunsat : ∀ i, ¬F.Sat (αs i)) :
    ∃ (C : ι → Finset (Literal V)) (m : ι → Literal V),
      (∀ i, C i ∈ F ∧ αs i (m i).1 = (m i).2 ∧ α (m i).1 = !(m i).2 ∧
        Std.Sat.Literal.negate (m i) ∈ C i) ∧
      (∀ i j, C i = C j → αs i (m j).1 = (m j).2 ∧ αs j (m i).1 = (m i).2) := by
  have hex : ∀ i : ι, ∃ (Ci : Finset (Literal V)) (mi : Literal V),
      Ci ∈ F ∧ (∀ l ∈ Ci, αs i l.1 ≠ l.2) ∧
      αs i mi.1 = mi.2 ∧ α mi.1 = !mi.2 ∧ Std.Sat.Literal.negate mi ∈ Ci := by
    intro i
    have hnot := hunsat i
    unfold ClauseSet.Sat at hnot
    push Not at hnot
    obtain ⟨Ci, hCiF, hfal⟩ := hnot
    obtain ⟨r, hrCi, hαr⟩ := hα Ci hCiF
    let mi : Literal V := Std.Sat.Literal.negate r
    have hneg_mi : Std.Sat.Literal.negate mi = r := by cases r; simp [mi, Std.Sat.Literal.negate]
    have hαi_mi : αs i mi.1 = mi.2 := by
      have hnr := hfal r hrCi
      cases r with | mk v b =>
        simp only [mi, Std.Sat.Literal.negate]
        cases b <;> cases hv : αs i v <;> simp [hv] at hnr ⊢
    have hα_nmi : α mi.1 = !mi.2 := by
      cases r with | mk v b =>
        simp only [mi, Std.Sat.Literal.negate] at hαr ⊢
        cases b <;> simp [hαr]
    exact ⟨Ci, mi, hCiF, hfal, hαi_mi, hα_nmi, hneg_mi.symm ▸ hrCi⟩
  choose C m hC hfal hm_i hm_α hneg_mem using hex
  refine ⟨C, m, fun i => ⟨hC i, hm_i i, hm_α i, hneg_mem i⟩, fun i j hCeq => ?_⟩
  have h1 : αs i (m j).1 = (m j).2 := by
    have hnr := hfal i (Std.Sat.Literal.negate (m j)) (hCeq ▸ hneg_mem j)
    cases hm : m j with | mk v b =>
      rw [hm] at hnr
      simp only [Std.Sat.Literal.negate] at hnr
      cases b <;> cases hv : αs i v <;> simp [hv] at hnr ⊢
  have h2 : αs j (m i).1 = (m i).2 := by
    have hnr := hfal j (Std.Sat.Literal.negate (m i)) (hCeq.symm ▸ hneg_mem i)
    cases hm : m i with | mk v b =>
      rw [hm] at hnr
      simp only [Std.Sat.Literal.negate] at hnr
      cases b <;> cases hv : αs j v <;> simp [hv] at hnr ⊢
  exact ⟨h1, h2⟩

/-- **Lemma `lem-regular-lb`** (`appendix/amo_lower_bound_fixed.tex:149-178`):
If `φ` is a generalized `P`-encoding on `n ≥ 8` input variables in regular form, then
`|φ| ≥ 2n + √(n + 1) - 2`. -/
theorem lem_regular_lb {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} (hn : 8 ≤ n) (hreg : IsRegularForm φ) :
    2 * (n : ℝ) + Real.sqrt ((n : ℝ) + 1) - 2 ≤ (φ.card : ℝ) := by
  let ψ := coreClauses φ
  let Q := (Finset.univ : Finset (Fin n)).biUnion (qClauses φ)
  have hQ_sub : Q ⊆ φ := by
    intro C hC
    obtain ⟨i, -, hCi⟩ := Finset.mem_biUnion.mp hC
    exact (Finset.mem_filter.mp hCi).1
  have hQ_card : Q.card = 2 * n := by
    have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (qClauses φ) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro C hCi hCj
      have h1 := (hreg.2 i).2 C hCi |>.2 (Sum.inl j, false) (Finset.mem_filter.mp hCj).2 j rfl
      exact hij (Sum.inl.inj (Prod.mk.inj h1).1).symm
    rw [Finset.card_biUnion hdisj]
    simp [fun i => (hreg.2 i).1, mul_comm]
  have hφ_split : φ.card = ψ.card + 2 * n := by
    have h := Finset.card_sdiff_add_card_eq_card hQ_sub
    change ψ.card + Q.card = φ.card at h
    omega
  suffices hψ : Real.sqrt ((n : ℝ) + 1) - 2 ≤ (ψ.card : ℝ) by
    have hsplitR : (φ.card : ℝ) = (ψ.card : ℝ) + 2 * (n : ℝ) := by exact_mod_cast hφ_split
    linarith
  have hedge_distinct_vars : ∀ i : Fin n, ∀ e₁ e₂ : Literal Y,
      edgeLiterals φ i = {e₁, e₂} → e₁.1 ≠ e₂.1 := by
    intro i e₁ e₂ heq hv
    have hcard2 := (regularForm_qClauses_and_edgeLiterals hreg i).1
    have hne : e₁ ≠ e₂ := by
      rintro rfl; rw [heq] at hcard2; simp at hcard2
    have hcomp : e₂ = Std.Sat.Literal.negate e₁ := by
      cases e₁ with | mk y₁ b₁ => cases e₂ with | mk y₂ b₂ =>
        simp only at hv; subst hv
        cases b₁ <;> cases b₂ <;> simp_all [Std.Sat.Literal.negate]
    obtain ⟨σ, hσ, hσi⟩ := hreg.1.1 i
    have h1mem : e₁ ∈ edgeLiterals φ i := by rw [heq]; simp
    have h2mem : e₂ ∈ edgeLiterals φ i := by rw [heq]; simp
    have h1 : σ (Sum.inr e₁.1) = e₁.2 := by
      obtain ⟨m, hm, hσm⟩ := hσ _ (mem_edgeLiterals_iff.mp h1mem)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [hσi] at hσm
      · exact hσm
    have h2 : σ (Sum.inr e₂.1) = e₂.2 := by
      obtain ⟨m, hm, hσm⟩ := hσ _ (mem_edgeLiterals_iff.mp h2mem)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [hσi] at hσm
      · exact hσm
    rw [hcomp] at h2
    cases e₁ with | mk y b =>
      simp only [Std.Sat.Literal.negate] at h1 h2
      cases b <;> simp [h1] at h2
  -- Define graph `G` with `V = ⋃ i, L_{φ, i}` and `E = {L_{φ, i} | i ∈ Fin n}`.
  let V : Finset (Literal Y) := (Finset.univ : Finset (Fin n)).biUnion (edgeLiterals φ)
  let E : Finset (Finset (Literal Y)) := (Finset.univ : Finset (Fin n)).image (edgeLiterals φ)
  have hE_card : E.card = n := by
    rw [Finset.card_image_of_injective _ fun i j h => by
      by_contra hij; exact lem_distinct_edges hreg hij h]
    simp
  let deg (v : Literal Y) : ℕ := (E.filter fun e => v ∈ e).card
  let Δ : ℕ := V.sup deg
  let covers := V.powerset.filter fun S => ∀ e ∈ E, ∃ v ∈ S, v ∈ e
  have hV_cov : V ∈ covers := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, fun e he => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    have hpos : 0 < (edgeLiterals φ i).card := by
      rw [(regularForm_qClauses_and_edgeLiterals hreg i).1]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, hv⟩
  have hcov_ne : (covers.image Finset.card).Nonempty := ⟨V.card, Finset.mem_image_of_mem _ hV_cov⟩
  let τ : ℕ := (covers.image Finset.card).min' hcov_ne
  have hτ_le : ∀ S ∈ covers, τ ≤ S.card := fun S hS =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)
  obtain ⟨Smin, hSmin_mem, hSmin_card⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (covers.image Finset.card) hcov_ne)
  have hn_le_Δτ : n ≤ Δ * τ := by
    have hE_sub : E ⊆ Smin.biUnion (fun v => E.filter fun e => v ∈ e) := by
      intro e he
      obtain ⟨v, hvS, hve⟩ := (Finset.mem_filter.mp hSmin_mem).2 e he
      exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨he, hve⟩⟩
    have hS_sub : Smin ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hSmin_mem).1
    calc
      n = E.card := hE_card.symm
      _ ≤ (Smin.biUnion (fun v => E.filter fun e => v ∈ e)).card := Finset.card_le_card hE_sub
      _ ≤ ∑ v ∈ Smin, deg v := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Smin, Δ := Finset.sum_le_sum fun v hv => Finset.le_sup (f := deg) (hS_sub hv)
      _ = Smin.card * Δ := by simp
      _ = Δ * τ := by rw [hSmin_card, mul_comm]
  have hsq3 : (3 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdich :
      Real.sqrt ((n : ℝ) + 1) - 1 < (Δ : ℝ) ∨ Real.sqrt ((n : ℝ) + 1) + 1 ≤ (τ : ℝ) := by
    by_contra hboth
    push Not at hboth
    have hprod :
        (Δ : ℝ) * (τ : ℝ) <
          (Real.sqrt ((n : ℝ) + 1) - 1) * (Real.sqrt ((n : ℝ) + 1) + 1) := by
      have hΔ0 : (0 : ℝ) ≤ Δ := by positivity
      have hτ0 : (0 : ℝ) ≤ τ := by positivity
      have hs1 : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) - 1 := by linarith
      have hs2 : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) + 1 := by linarith
      nlinarith
    have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hleR : (n : ℝ) ≤ (Δ : ℝ) * (τ : ℝ) := by exact_mod_cast hn_le_Δτ
    nlinarith
  rcases hdich with hΔ_gt | hτ_ge
  · -- Case 1: `Δ > √(n + 1) - 1` (hence `Δ ≥ 3`).
    have hΔ_ge3 : 3 ≤ Δ := by
      have : (2 : ℝ) < (Δ : ℝ) := by linarith
      have : 2 < Δ := by exact_mod_cast this
      omega
    have hV_ne : V.Nonempty := by
      have hpos : 0 < (edgeLiterals φ ⟨0, by omega⟩).card := by
        rw [(regularForm_qClauses_and_edgeLiterals hreg _).1]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hv⟩⟩
    obtain ⟨ℓ, hℓV, hℓ_deg⟩ := Finset.exists_mem_eq_sup V hV_ne deg
    have hdeg_eq : (E.filter fun e => ℓ ∈ e).card = Δ := hℓ_deg.symm
    let incIdx : Finset (Fin n) := Finset.univ.filter fun i => ℓ ∈ edgeLiterals φ i
    have hinc_card : incIdx.card = Δ := by
      rw [← hdeg_eq]
      symm
      refine Finset.card_bij
        (fun e he => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp he).1))
        ?_ ?_ ?_
      · intro e he
        have heE := (Finset.mem_filter.mp he).1
        have hℓe := (Finset.mem_filter.mp he).2
        have hspec := Classical.choose_spec (Finset.mem_image.mp heE)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hℓe⟩
      · intro e₁ he₁ e₂ he₂ heq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp he₁).1)).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp he₂).1)).2
        rw [← h1, ← h2, heq]
      · intro i hi
        have hℓi := (Finset.mem_filter.mp hi).2
        refine ⟨edgeLiterals φ i,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hℓi⟩, ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (edgeLiterals φ) (Finset.mem_univ i)))
        by_contra hne
        exact lem_distinct_edges hreg hne hspec.2
    have hpartner_ex : ∀ i ∈ incIdx, ∃ l' : Literal Y, edgeLiterals φ i = {ℓ, l'} ∧ l' ≠ ℓ := by
      intro i hi
      have hℓi := (Finset.mem_filter.mp hi).2
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp
        (regularForm_qClauses_and_edgeLiterals hreg i).1
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at hℓi
      rcases hℓi with rfl | rfl
      · exact ⟨b, heq, hab.symm⟩
      · exact ⟨a, heq.trans (Finset.pair_comm _ _), hab⟩
    let partner (i : incIdx) : Literal Y := Classical.choose (hpartner_ex i.1 i.2)
    have hpartner_eq : ∀ i : incIdx, edgeLiterals φ i.1 = {ℓ, partner i} := fun i =>
      (Classical.choose_spec (hpartner_ex i.1 i.2)).1
    have hpartner_var_ne_ℓ : ∀ i : incIdx, (partner i).1 ≠ ℓ.1 := fun i =>
      (hedge_distinct_vars i.1 ℓ (partner i) (hpartner_eq i)).symm
    have hpartner_var_inj : ∀ i j : incIdx, i ≠ j → (partner i).1 ≠ (partner j).1 := by
      intro i j hij
      have h3 : ∃ k : incIdx, k ≠ i ∧ k ≠ j := by
        have hlt : ({i.1, j.1} : Finset (Fin n)).card < incIdx.card := by
          have : ({i.1, j.1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨k, hk, hkn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkn
        exact ⟨⟨k, hk⟩, fun h => hkn.1 (congrArg Subtype.val h),
          fun h => hkn.2 (congrArg Subtype.val h)⟩
      obtain ⟨k, hki, hkj⟩ := h3
      exact (lem_pairwise_distinct hreg (fun h => hij (Subtype.ext h))
        (fun h => hki (Subtype.ext h.symm)) (fun h => hkj (Subtype.ext h.symm))
        (hpartner_eq i) (hpartner_eq j) (hpartner_eq k)).1
    have hinc_ne : incIdx.Nonempty := Finset.card_pos.mp (by omega)
    let i1 : incIdx := ⟨hinc_ne.choose, hinc_ne.choose_spec⟩
    obtain ⟨σ1, hσ1, hσ1_i1⟩ := hreg.1.1 i1.1
    have hσ1_in : ∀ k : Fin n, σ1 (Sum.inl k) = singleAssign i1.1 k := fun k => by
      by_cases hki : k = i1.1
      · subst hki; simp [singleAssign, hσ1_i1]
      · simp only [singleAssign, hki, decide_false]
        cases hk : σ1 (Sum.inl k)
        · rfl
        · exact absurd ⟨hσ1_i1, hk⟩ (hreg.1.2 i1.1 k (Ne.symm hki) σ1 hσ1)
    let α : Y → Bool := σ1 ∘ Sum.inr
    have hσ1_eq : Sum.elim (singleAssign i1.1) α = σ1 := by
      funext v; cases v with | inl k => exact (hσ1_in k).symm | inr y => rfl
    have hα_sat : (restrictInputs ψ (singleAssign i1.1)).Sat α :=
      (sat_restrictInputs_iff _ _ _).mpr
        (hσ1_eq.symm ▸ fun C hC => hσ1 C (Finset.mem_sdiff.mp hC).1)
    have hℓ_mem1 : ℓ ∈ edgeLiterals φ i1.1 := by rw [hpartner_eq i1]; simp
    have hp1_mem1 : partner i1 ∈ edgeLiterals φ i1.1 := by rw [hpartner_eq i1]; simp
    have hα_ℓ : α ℓ.1 = ℓ.2 := by
      obtain ⟨m, hm, hσm⟩ := hσ1 _ (mem_edgeLiterals_iff.mp hℓ_mem1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [hσ1_i1] at hσm
      · exact hσm
    have hα_p1 : α (partner i1).1 = (partner i1).2 := by
      obtain ⟨m, hm, hσm⟩ := hσ1 _ (mem_edgeLiterals_iff.mp hp1_mem1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [hσ1_i1] at hσm
      · exact hσm
    let Others := { j : incIdx // j ≠ i1 }
    let αs (j : Others) : Y → Bool := Function.update α (partner j.1).1 (partner j.1).2
    have hαs_unsat : ∀ j : Others, ¬(restrictInputs ψ (singleAssign i1.1)).Sat (αs j) := by
      intro j hsat
      have hne_1 : (partner j.1).1 ≠ (partner i1).1 := hpartner_var_inj j.1 i1 j.2
      have hne_ℓ : (partner j.1).1 ≠ ℓ.1 := hpartner_var_ne_ℓ j.1
      exact lem_two_edge_conflict hreg (fun h => j.2 (Subtype.ext h.symm))
        (hpartner_eq i1) (hpartner_eq j.1) (αs j)
        ⟨hsat, by simp [αs, hne_ℓ.symm, hα_ℓ], by simp [αs, hne_1.symm, hα_p1],
          by simp [αs, hne_ℓ.symm, hα_ℓ], by simp [αs]⟩
    obtain ⟨Cw, mw, hCw, hCeq⟩ :=
      lem_switching_witness (restrictInputs ψ (singleAssign i1.1)) α hα_sat αs hαs_unsat
    have hmw_eq : ∀ j : Others, mw j = partner j.1 := by
      intro j
      obtain ⟨-, h1, h2, -⟩ := hCw j
      by_cases hvar : (mw j).1 = (partner j.1).1
      · simp only [αs, hvar, Function.update_self] at h1
        exact Prod.ext hvar h1.symm
      · simp only [αs, Function.update_of_ne hvar] at h1
        rw [h1] at h2
        cases (mw j).2 <;> simp at h2
    have hCw_inj : Function.Injective Cw := by
      intro j₁ j₂ heq
      by_contra hne
      have hvar_ne : (partner j₁.1).1 ≠ (partner j₂.1).1 :=
        hpartner_var_inj j₁.1 j₂.1 (fun h => hne (Subtype.ext h))
      have h1 := (hCeq j₁ j₂ heq).1
      have h2 := (hCw j₂).2.2.1
      rw [hmw_eq j₂] at h1 h2
      simp only [αs, Function.update_of_ne hvar_ne.symm] at h1
      rw [h1] at h2
      cases (partner j₂.1).2 <;> simp at h2
    have hcard_others : Fintype.card Others = Δ - 1 := by
      have h1 : Fintype.card Others = (Finset.univ.erase i1 : Finset incIdx).card := by
        rw [Fintype.card_subtype]
        congr 1; ext j; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe,
        hinc_card]
    have hΔ1_le : Δ - 1 ≤ ψ.card := by
      calc
        Δ - 1 = (Finset.univ.image Cw).card := by
          rw [Finset.card_image_of_injective _ hCw_inj, Finset.card_univ, hcard_others]
        _ ≤ (restrictInputs ψ (singleAssign i1.1)).card :=
          Finset.card_le_card fun D hD => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hD
            exact (hCw j).1
        _ ≤ ψ.card := card_restrictInputs_le _ _
    have hΔ1R : (Δ : ℝ) - 1 ≤ (ψ.card : ℝ) := by
      have : (Δ - 1 : ℕ) ≤ ψ.card := hΔ1_le
      have hle : ((Δ - 1 : ℕ) : ℝ) ≤ (ψ.card : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one] at hle
      exact hle
    linarith
  · -- Case 2: `τ ≥ √(n + 1) + 1`.
    let i1 : Fin n := ⟨0, by omega⟩
    have hpair_ex : ∀ i : Fin n,
        ∃ e₁ e₂ : Literal Y, edgeLiterals φ i = {e₁, e₂} ∧ e₁.1 ≠ e₂.1 := by
      intro i
      obtain ⟨e₁, e₂, -, heq⟩ := Finset.card_eq_two.mp
        (regularForm_qClauses_and_edgeLiterals hreg i).1
      exact ⟨e₁, e₂, heq, hedge_distinct_vars i e₁ e₂ heq⟩
    choose e1 e2 he_eq he_var_ne using hpair_ex
    let F : ClauseSet Y := insert {e1 i1} (insert {e2 i1} (restrictInputs ψ (singleAssign i1)))
    have hF_card : F.card ≤ ψ.card + 2 := by
      calc
        F.card ≤ (insert {e2 i1} (restrictInputs ψ (singleAssign i1))).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ ((restrictInputs ψ (singleAssign i1)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ψ.card + 2 := by have := card_restrictInputs_le ψ (singleAssign i1); omega
    obtain ⟨σ1, hσ1, hσ1_i1⟩ := hreg.1.1 i1
    have hσ1_in : ∀ k : Fin n, σ1 (Sum.inl k) = singleAssign i1 k := fun k => by
      by_cases hki : k = i1
      · subst hki; simp [singleAssign, hσ1_i1]
      · simp only [singleAssign, hki, decide_false]
        cases hk : σ1 (Sum.inl k)
        · rfl
        · exact absurd ⟨hσ1_i1, hk⟩ (hreg.1.2 i1 k (Ne.symm hki) σ1 hσ1)
    let α : Y → Bool := σ1 ∘ Sum.inr
    have hσ1_eq : Sum.elim (singleAssign i1) α = σ1 := by
      funext v; cases v with | inl k => exact (hσ1_in k).symm | inr y => rfl
    have he1_mem1 : e1 i1 ∈ edgeLiterals φ i1 := by rw [he_eq i1]; simp
    have he2_mem1 : e2 i1 ∈ edgeLiterals φ i1 := by rw [he_eq i1]; simp
    have hα_e1 : α (e1 i1).1 = (e1 i1).2 := by
      obtain ⟨m, hm, hσm⟩ := hσ1 _ (mem_edgeLiterals_iff.mp he1_mem1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [hσ1_i1] at hσm
      · exact hσm
    have hα_e2 : α (e2 i1).1 = (e2 i1).2 := by
      obtain ⟨m, hm, hσm⟩ := hσ1 _ (mem_edgeLiterals_iff.mp he2_mem1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [hσ1_i1] at hσm
      · exact hσm
    have hα_F : F.Sat α := by
      intro C hC
      simp only [F, Finset.mem_insert] at hC
      rcases hC with rfl | rfl | hCψ
      · exact ⟨e1 i1, by simp, hα_e1⟩
      · exact ⟨e2 i1, by simp, hα_e2⟩
      · exact (sat_restrictInputs_iff _ _ _).mpr
          (hσ1_eq.symm ▸ fun D hD => hσ1 D (Finset.mem_sdiff.mp hD).1) C hCψ
    let Others := { i : Fin n // i ≠ i1 }
    let αs (i : Others) : Y → Bool :=
      Function.update (Function.update α (e1 i.1).1 (e1 i.1).2) (e2 i.1).1 (e2 i.1).2
    have hαs_e1 : ∀ i : Others, αs i (e1 i.1).1 = (e1 i.1).2 := fun i => by
      simp [αs, he_var_ne i.1]
    have hαs_e2 : ∀ i : Others, αs i (e2 i.1).1 = (e2 i.1).2 := fun i => by
      simp [αs]
    have hαs_unsat : ∀ i : Others, ¬F.Sat (αs i) := by
      intro i hsat
      have hψsat : (restrictInputs ψ (singleAssign i1)).Sat (αs i) := fun C hC =>
        hsat C (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC))
      have he1_1 : αs i (e1 i1).1 = (e1 i1).2 := by
        obtain ⟨l, hl, hval⟩ := hsat {e1 i1} (Finset.mem_insert_self _ _)
        simp only [Finset.mem_singleton] at hl
        exact hl ▸ hval
      have he2_1 : αs i (e2 i1).1 = (e2 i1).2 := by
        obtain ⟨l, hl, hval⟩ := hsat {e2 i1} (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        simp only [Finset.mem_singleton] at hl
        exact hl ▸ hval
      exact lem_two_edge_conflict hreg i.2.symm (he_eq i1) (he_eq i.1) (αs i)
        ⟨hψsat, he1_1, he2_1, hαs_e1 i, hαs_e2 i⟩
    obtain ⟨Cw, mw, hCw, hCeq⟩ := lem_switching_witness F α hα_F αs hαs_unsat
    have hmw_mem : ∀ i : Others, mw i ∈ edgeLiterals φ i.1 := by
      intro i
      obtain ⟨-, h1, h2, -⟩ := hCw i
      rw [he_eq i.1, Finset.mem_insert, Finset.mem_singleton]
      by_cases hv2 : (mw i).1 = (e2 i.1).1
      · right
        simp only [αs, hv2, Function.update_self] at h1
        exact Prod.ext hv2 h1.symm
      · by_cases hv1 : (mw i).1 = (e1 i.1).1
        · left
          rw [hv1] at h1
          simp only [αs, Function.update_of_ne (he_var_ne i.1), Function.update_self] at h1
          exact Prod.ext hv1 h1.symm
        · exfalso
          simp only [αs, Function.update_of_ne hv2, Function.update_of_ne hv1] at h1
          rw [h1] at h2
          cases (mw i).2 <;> simp at h2
    let M : Finset (Literal Y) := Finset.univ.image mw
    have hcov : insert (e1 i1) M ∈ covers := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun e he => ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, M, Finset.mem_image, Finset.mem_univ, true_and] at hv
        rcases hv with rfl | ⟨i, rfl⟩
        · exact Finset.mem_biUnion.mpr ⟨i1, Finset.mem_univ _, he1_mem1⟩
        · exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, hmw_mem i⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        by_cases hi : i = i1
        · subst hi
          exact ⟨e1 i1, Finset.mem_insert_self _ _, he1_mem1⟩
        · exact ⟨mw ⟨i, hi⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            hmw_mem ⟨i, hi⟩⟩
    have hM_ge : τ ≤ M.card + 1 := (hτ_le _ hcov).trans (Finset.card_insert_le _ _)
    have hsep : ∀ i j : Others, mw i ≠ mw j → Cw i ≠ Cw j := by
      intro i j hmne hceq
      obtain ⟨h1, h2⟩ := hCeq i j hceq
      have hmj_in_i : mw j ∈ edgeLiterals φ i.1 := by
        have hα_j := (hCw j).2.2.1
        rw [he_eq i.1, Finset.mem_insert, Finset.mem_singleton]
        by_cases hv2 : (mw j).1 = (e2 i.1).1
        · right
          simp only [αs, hv2, Function.update_self] at h1
          exact Prod.ext hv2 h1.symm
        · by_cases hv1 : (mw j).1 = (e1 i.1).1
          · left
            rw [hv1] at h1
            simp only [αs, Function.update_of_ne (he_var_ne i.1), Function.update_self] at h1
            exact Prod.ext hv1 h1.symm
          · exfalso
            simp only [αs, Function.update_of_ne hv2, Function.update_of_ne hv1] at h1
            rw [h1] at hα_j
            cases (mw j).2 <;> simp at hα_j
      have hmi_in_j : mw i ∈ edgeLiterals φ j.1 := by
        have hα_i := (hCw i).2.2.1
        rw [he_eq j.1, Finset.mem_insert, Finset.mem_singleton]
        by_cases hv2 : (mw i).1 = (e2 j.1).1
        · right
          simp only [αs, hv2, Function.update_self] at h2
          exact Prod.ext hv2 h2.symm
        · by_cases hv1 : (mw i).1 = (e1 j.1).1
          · left
            rw [hv1] at h2
            simp only [αs, Function.update_of_ne (he_var_ne j.1), Function.update_self] at h2
            exact Prod.ext hv1 h2.symm
          · exfalso
            simp only [αs, Function.update_of_ne hv2, Function.update_of_ne hv1] at h2
            rw [h2] at hα_i
            cases (mw i).2 <;> simp at hα_i
      have heq_i : edgeLiterals φ i.1 = {mw i, mw j} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hmw_mem i
          · exact hmj_in_i
        · rw [Finset.card_pair hmne, (regularForm_qClauses_and_edgeLiterals hreg i.1).1]
      have heq_j : edgeLiterals φ j.1 = {mw i, mw j} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hmi_in_j
          · exact hmw_mem j
        · rw [Finset.card_pair hmne, (regularForm_qClauses_and_edgeLiterals hreg j.1).1]
      have hij_ne : i.1 ≠ j.1 := fun h => hmne (by congr 1; exact Subtype.ext h)
      exact lem_distinct_edges hreg hij_ne (heq_i.trans heq_j.symm)
    have hM_le_F : M.card ≤ F.card := by
      let pick (v : Literal Y) (hv : v ∈ M) : Others :=
        Classical.choose (Finset.mem_image.mp hv)
      have hpick : ∀ (v : Literal Y) (hv : v ∈ M), mw (pick v hv) = v := fun v hv =>
        (Classical.choose_spec (Finset.mem_image.mp hv)).2
      refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ M then Cw (pick v hv) else ∅)
        ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe] at hv
        simp only [Finset.mem_coe, hv, ↓reduceDIte]
        exact (hCw _).1
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_coe] at hv₁ hv₂
        simp only [hv₁, hv₂, ↓reduceDIte] at heq
        by_contra hne
        have hmne : mw (pick v₁ hv₁) ≠ mw (pick v₂ hv₂) := by
          rw [hpick v₁ hv₁, hpick v₂ hv₂]; exact hne
        exact hsep _ _ hmne heq
    have hτ_le_ψ : (τ : ℝ) ≤ (ψ.card : ℝ) + 3 := by
      have : τ ≤ ψ.card + 3 := by omega
      exact_mod_cast this
    linarith

/-! ### Part 3: Main Lower Bound Theorems -/

private theorem lem_lower_bound_p_nat : ∀ {n : ℕ} {φ : ClauseSet (Fin n ⊕ ℕ)},
    8 ≤ n → IsGeneralizedPEncoding φ →
    2 * (n : ℝ) + Real.sqrt ((n : ℝ) + 1) - 2 ≤ (φ.card : ℝ) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ m ih =>
    intro φ hn hφ
    obtain ⟨φStar, hpr, hmin⟩ := exists_prime_isMinSize (m + 1)
    have hle_star : (φStar.card : ℝ) ≤ (φ.card : ℝ) := by exact_mod_cast hmin.card_le hφ
    suffices h : 2 * ((m + 1 : ℕ) : ℝ) + Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) - 2 ≤
        (φStar.card : ℝ) by linarith
    rcases lem_regular (by omega : 4 ≤ m + 1) hpr hmin with
        ⟨φ', hreg', hcard'⟩ | ⟨φ', hgen', hcard'⟩
    · rw [← hcard']
      exact lem_regular_lb hn hreg'
    · by_cases hm8 : m + 1 = 8
      · have hm7 : m = 7 := by omega
        subst hm7
        have h7 : min (2 * 7) (3 * 7 - 6) ≤ φ'.card := lem_weaker_lb (by omega) hgen'
        have h17 : 17 ≤ φStar.card := by omega
        have h17R : (17 : ℝ) ≤ (φStar.card : ℝ) := by exact_mod_cast h17
        have hsq9 : Real.sqrt (((7 + 1 : ℕ) : ℝ) + 1) = 3 := by
          have h9 : (((7 + 1 : ℕ) : ℝ) + 1) = 3 * 3 := by norm_num
          rw [h9, Real.sqrt_mul_self (by norm_num)]
        rw [hsq9]
        norm_num
        linarith
      · have hm8' : 8 ≤ m := by omega
        have hih := ih hm8' hgen'
        have hcardR : (φ'.card : ℝ) + 3 ≤ (φStar.card : ℝ) := by exact_mod_cast hcard'
        have hsqrt_diff : Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) + 1) + 1 := by
          rw [Real.sqrt_le_left (by positivity)]
          have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
            Real.mul_self_sqrt (by positivity)
          have hpos : 0 ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_nonneg _
          push_cast
          nlinarith
        push_cast at hsqrt_diff ⊢
        linarith

/-- **Lemma `lem-lower-bound-p`** (`appendix/amo_lower_bound_fixed.tex:182-187`):
If `φ` is a generalized `P`-encoding on `n ≥ 8` input variables, then
`|φ| ≥ 2n + √(n + 1) - 2`. -/
theorem lem_lower_bound_p {n : ℕ} {Y : Type*} {φ : ClauseSet (Fin n ⊕ Y)}
    (hn : 8 ≤ n) (hφ : IsGeneralizedPEncoding φ) :
    2 * (n : ℝ) + Real.sqrt ((n : ℝ) + 1) - 2 ≤ (φ.card : ℝ) := by
  obtain ⟨ψ, hψ, hcard⟩ := exists_natAux_of_isGeneralizedPEncoding hφ
  have hcardR : (ψ.card : ℝ) ≤ (φ.card : ℝ) := by exact_mod_cast hcard
  exact (lem_lower_bound_p_nat hn hψ).trans hcardR

/-- **Theorem `thm:lower-bound`** (`main.tex:204-206`,
`appendix/amo_lower_bound_fixed.tex:189-192`), clause-set form: every clause-set encoding of
`AtMostOne(x₁, ..., xₙ)` has at least `2n + √(n + 1) - 2` clauses for `n ≥ 8`. -/
theorem thm_lower_bound {n : ℕ} {Y : Type*} {φ : ClauseSet (Fin n ⊕ Y)}
    (hn : 8 ≤ n) (henc : ClauseSetEncodes (atMostOne n) φ) :
    2 * (n : ℝ) + Real.sqrt ((n : ℝ) + 1) - 2 ≤ (φ.card : ℝ) :=
  lem_lower_bound_p hn (isGeneralizedPEncoding_of_encodes_amo henc)

/-- **Theorem `thm:lower-bound`** (`main.tex:204-206`), list-`CNF` form: every CNF encoding of
`AtMostOne(x₁, ..., xₙ)` has at least `2n + √(n + 1) - 2` clauses for `n ≥ 8`. -/
theorem thm_lower_bound_cnf {n : ℕ} {Y : Type*} {φ : CNF (Fin n ⊕ Y)}
    (hn : 8 ≤ n) (henc : Encodes (atMostOne n) φ) :
    2 * (n : ℝ) + Real.sqrt ((n : ℝ) + 1) - 2 ≤ (φ.length : ℝ) := by
  classical
  have h1 := thm_lower_bound hn (encodes_iff_toClauseSet.mp henc)
  have h2 : (φ.toClauseSet.card : ℝ) ≤ (φ.length : ℝ) := by
    exact_mod_cast card_toClauseSet_le_length φ
  linarith

/-- **Corollary `cor:lower-bound-amk`** (`main.tex:404-409`), clause-set form:
every clause-set encoding of `AtMost_k(x₁, ..., xₙ)` (with `k ≥ 1` and `n ≥ k + 7`) has at least
`2(n - k) + √(n - k + 2)` clauses. -/
theorem cor_lower_bound_amk {k n : ℕ} {Y : Type*} {φ : ClauseSet (Fin n ⊕ Y)}
    (hk : 1 ≤ k) (hn : k + 7 ≤ n) (henc : ClauseSetEncodes (atMostK k n) φ) :
    2 * ((n : ℝ) - (k : ℝ)) + Real.sqrt ((n : ℝ) - (k : ℝ) + 2) ≤ (φ.card : ℝ) := by
  classical
  let m : ℕ := n - k + 1
  have hm8 : 8 ≤ m := by omega
  let shift (j : Fin m) : Fin n := ⟨(k - 1) + j.val, by omega⟩
  let projClause (C : Finset (Literal (Fin n ⊕ Y))) : Finset (Literal (Fin m ⊕ Y)) :=
    C.biUnion fun l =>
      match l.1 with
      | Sum.inl i =>
        if h : k - 1 ≤ i.val then {(Sum.inl ⟨i.val - (k - 1), by omega⟩, l.2)} else ∅
      | Sum.inr y => {(Sum.inr y, l.2)}
  let φ' : ClauseSet (Fin m ⊕ Y) :=
    (φ.filter fun C => ∀ i : Fin n, i.val < k - 1 → (Sum.inl i, true) ∉ C).image projClause
  have hcard_le : φ'.card ≤ φ.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have henc' : ClauseSetEncodes (atMostOne m) φ' := by
    rw [clauseSetEncodes_iff]
    intro τ
    let τFull : Fin n → Bool := fun i =>
      if h : i.val < k - 1 then true else τ ⟨i.val - (k - 1), by omega⟩
    have hsat_iff : ∀ σ : Y → Bool, φ'.Sat (Sum.elim τ σ) ↔ φ.Sat (Sum.elim τFull σ) := by
      intro σ
      simp only [ClauseSet.Sat, φ', Finset.mem_image, Finset.mem_filter,
        forall_exists_index, and_imp]
      constructor
      · intro h C hC
        by_cases hpre : ∃ i : Fin n, i.val < k - 1 ∧ (Sum.inl i, true) ∈ C
        · obtain ⟨i, hi, hmem⟩ := hpre
          exact ⟨(Sum.inl i, true), hmem, by simp [τFull, hi]⟩
        · push Not at hpre
          obtain ⟨l, hl, hval⟩ := h _ C hC hpre rfl
          simp only [projClause, Finset.mem_biUnion] at hl
          obtain ⟨⟨v, p⟩, hvp, hlm⟩ := hl
          cases v with
          | inl i =>
            dsimp only at hlm
            split_ifs at hlm with hge
            · simp only [Finset.mem_singleton] at hlm
              subst hlm
              have hnotlt : ¬(i.val < k - 1) := by omega
              exact ⟨(Sum.inl i, p), hvp, by simpa [τFull, hnotlt] using hval⟩
            · simp at hlm
          | inr y =>
            simp only [Finset.mem_singleton] at hlm
            subst hlm
            exact ⟨(Sum.inr y, p), hvp, hval⟩
      · intro h D C hC hpre hDeq
        subst hDeq
        obtain ⟨⟨v, p⟩, hvp, hval⟩ := h C hC
        cases v with
        | inl i =>
          by_cases hilt : i.val < k - 1
          · have hp : p = true := by simpa [τFull, hilt] using hval.symm
            subst hp
            exact absurd hvp (hpre i hilt)
          · have hge : k - 1 ≤ i.val := by omega
            refine ⟨(Sum.inl ⟨i.val - (k - 1), by omega⟩, p),
              Finset.mem_biUnion.mpr ⟨(Sum.inl i, p), hvp, by simp [hge]⟩, ?_⟩
            simpa [τFull, hilt] using hval
        | inr y =>
          exact ⟨(Sum.inr y, p), Finset.mem_biUnion.mpr ⟨(Sum.inr y, p), hvp, by simp⟩, hval⟩
    have hcard_full :
        (Finset.univ.filter fun i : Fin n => τFull i = true).card =
          (k - 1) + (Finset.univ.filter fun j : Fin m => τ j = true).card := by
      let S1 := Finset.univ.filter fun i : Fin n => i.val < k - 1
      let S2 := Finset.univ.filter fun i : Fin n => k - 1 ≤ i.val ∧ τFull i = true
      have hunion : (Finset.univ.filter fun i : Fin n => τFull i = true) = S1 ∪ S2 := by
        ext i
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : i.val < k - 1
        · simp [τFull, h]
        · have hge : k - 1 ≤ i.val := by omega
          simp [h, hge]
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hS1 : S1.card = k - 1 := by
        refine Finset.card_bij (fun (i : Fin n) hi =>
            (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (k - 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          |>.trans (by simp)
      have hS2 : S2.card = (Finset.univ.filter fun j : Fin m => τ j = true).card := by
        refine Finset.card_bij (fun (i : Fin n) hi =>
            (⟨i.val - (k - 1), by omega⟩ : Fin m))
          ?_ ?_ ?_
        · intro i hi
          obtain ⟨-, hge, hτ⟩ := Finset.mem_filter.mp hi
          have hnotlt : ¬(i.val < k - 1) := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [τFull, hnotlt] using hτ⟩
        · intro a ha b hb heq
          have hga := (Finset.mem_filter.mp ha).2.1
          have hgb := (Finset.mem_filter.mp hb).2.1
          have hv : a.val - (k - 1) = b.val - (k - 1) := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro j hj
          have hτj := (Finset.mem_filter.mp hj).2
          refine ⟨shift j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [shift], ?_⟩, ?_⟩
          · have hnotlt : ¬((shift j).val < k - 1) := by simp [shift]
            have hsub : (shift j).val - (k - 1) = j.val := by simp [shift]
            simpa [τFull, hnotlt, hsub] using hτj
          · exact Fin.ext (by simp [shift])
      rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
    have hfun : atMostOne m τ = true ↔ atMostK k n τFull = true := by
      rw [atMostOne_eq_true_iff, atMostK_eq_true_iff, hcard_full]
      constructor
      · intro hamo
        have hle1 : (Finset.univ.filter fun j : Fin m => τ j = true).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          exact hamo a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        omega
      · intro hcard a b ha hb
        have hle1 : (Finset.univ.filter fun j : Fin m => τ j = true).card ≤ 1 := by omega
        exact Finset.card_le_one.mp hle1
          a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    rw [hfun, clauseSetEncodes_iff.mp henc τFull]
    exact exists_congr fun σ => (hsat_iff σ).symm
  have hlb := thm_lower_bound hm8 henc'
  have hmR : (m : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    have : m + k = n + 1 := by omega
    have hR : (m : ℝ) + (k : ℝ) = (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hcardR : (φ'.card : ℝ) ≤ (φ.card : ℝ) := by exact_mod_cast hcard_le
  rw [hmR] at hlb
  have harg : (n : ℝ) - (k : ℝ) + 1 + 1 = (n : ℝ) - (k : ℝ) + 2 := by ring
  rw [harg] at hlb
  linarith

/-- **Corollary `cor:lower-bound-amk`** (`main.tex:404-409`), list-`CNF` form:
every CNF encoding of `AtMost_k(x₁, ..., xₙ)` (with `k ≥ 1` and `n ≥ k + 7`) has at least
`2(n - k) + √(n - k + 2)` clauses. -/
theorem cor_lower_bound_amk_cnf {k n : ℕ} {Y : Type*} {φ : CNF (Fin n ⊕ Y)}
    (hk : 1 ≤ k) (hn : k + 7 ≤ n) (henc : Encodes (atMostK k n) φ) :
    2 * ((n : ℝ) - (k : ℝ)) + Real.sqrt ((n : ℝ) - (k : ℝ) + 2) ≤ (φ.length : ℝ) := by
  classical
  have h1 := cor_lower_bound_amk hk hn (encodes_iff_toClauseSet.mp henc)
  have h2 : (φ.toClauseSet.card : ℝ) ≤ (φ.length : ℝ) := by
    exact_mod_cast card_toClauseSet_le_length φ
  linarith

end Papers.arxiv_2603_28954
