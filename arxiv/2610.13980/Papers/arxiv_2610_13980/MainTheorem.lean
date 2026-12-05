module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Wang, Qingrui Yin, Aifa Wang, "The
   strong nonfinite basis property of $S_7$", arXiv:2610.13980,
   https://arxiv.org/abs/2610.13980. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13980.Stability
public import Papers.arxiv_2610_13980.SparseProducts

/-!
# The Strong Nonfinite Basis Property of `S7`

Formalization of the obstruction identity, bounded-variable separation, and main theorem in
Section 5
of Lili Wang, Qingrui Yin, and Aifa Wang, *The strong nonfinite basis property of $S_7$*
(`arXiv:2610.13980`), proving that every finite ai-semiring whose variety contains `S7` is
nonfinitely based and hence that `S7` is strongly nonfinitely based.

## Main declarations

- `symWords`, `obstructionWords`, `obstructionTerm`, `fullRangeWord`: symmetric word families
  `\mathrm{Sym}(E)`, the obstruction polynomial `P`, and the full-length word `w = x₀⋯x_{N-1}`.
- `not_isSupportedBy_add_fullRangeWord`, `satisfiesEquation_obstruction_add_fullRangeWord`:
  realization of the identity `P + w ≈ P` in a finite ai-semiring from a sparse product-realizing
  family while `P + w` fails to be supported by `F`.
- `satisfiesEquation_ulift_S7_iff`: invariance of `S7`-identities under universe lifting.
- `exists_finEquation_not_derives_varCardLe_S7`, `exists_finEquation_not_derives_idLe_S7`: for
  every finite ai-semiring `R` and `n ≥ 1`, some identity of `R` does not follow from `Id_n(S7)`
  together with the ai-semiring axioms.
- `not_isFinitelyBased_of_ulift_S7_mem_variety`, `not_isFinitelyBased_of_S7_mem_variety`,
  `isStronglyNonfinitelyBased_S7`, `isStronglyNonfinitelyBased_ulift_S7`: every finite ai-semiring
  generating a variety containing `S7` is nonfinitely based; `S7` is strongly nonfinitely based.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- `\label{sec:main}`, `\label{eq:obstruction}` (lines 692–714): `symWords`, `obstructionWords`,
  `obstructionTerm`, `fullRangeWord`.
- `\label{eq:witness}` (lines 715–732): `satisfiesEquation_obstruction_add_fullRangeWord`,
  `not_isSupportedBy_add_fullRangeWord`.
- `\label{cor:separation}` (lines 737–749): `exists_finEquation_not_derives_varCardLe_S7`,
  `exists_finEquation_not_derives_idLe_S7`.
- `\label{thm:main}` (lines 144–147, 697–732): `not_isFinitelyBased_of_ulift_S7_mem_variety`,
  `not_isFinitelyBased_of_S7_mem_variety`, `isStronglyNonfinitelyBased_S7`,
  `isStronglyNonfinitelyBased_ulift_S7`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### Symmetric Word Families and the Obstruction Identity -/

section Obstruction

/-- The set `\mathrm{Sym}(E)` of all linear words in `FreeSemigroup α` using each variable of `E`
exactly once. -/
noncomputable def symWords {α : Type*} [DecidableEq α] (E : Finset α) :
    Finset (FreeSemigroup α) :=
  (E.toList.permutations.filterMap fun l ↦
    if hl : l ≠ [] then some (FreeSemigroup.ofList l hl) else none).toFinset

/-- Definitional unfolding of `symWords`. -/
theorem symWords_def {α : Type*} [DecidableEq α] (E : Finset α) :
    symWords E = (E.toList.permutations.filterMap fun l ↦
      if hl : l ≠ [] then some (FreeSemigroup.ofList l hl) else none).toFinset := rfl

private lemma list_perm_of_nodup_toFinset_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (heq : l₁.toFinset = l₂.toFinset) : l₁.Perm l₂ :=
  (List.perm_ext_iff_of_nodup h₁ h₂).mpr fun a ↦ by
    rw [← List.mem_toFinset, ← List.mem_toFinset, heq]

/-- Membership characterization for `symWords`: `w ∈ symWords E` iff `w` is linear (`Nodup`) and
has variable support equal to `E`. -/
@[simp, grind =] theorem mem_symWords_iff {α : Type*} [DecidableEq α] {E : Finset α}
    {w : FreeSemigroup α} :
    w ∈ symWords E ↔ w.toList.Nodup ∧ w.vars = E := by
  rw [symWords_def, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl_perm, hl_eq⟩
    rw [List.mem_permutations] at hl_perm
    by_cases hl : l ≠ []
    · rw [dite_eq_left hl, Option.some.injEq] at hl_eq
      subst hl_eq
      rw [FreeSemigroup.toList_ofList, FreeSemigroup.vars_def, FreeSemigroup.toList_ofList]
      exact ⟨hl_perm.nodup_iff.mpr E.nodup_toList,
        by ext x; simp [hl_perm.mem_iff]⟩
    · rw [dite_eq_right hl] at hl_eq
      cases hl_eq
  · rintro ⟨hnd, rfl⟩
    refine ⟨w.toList, List.mem_permutations.mpr ?_, ?_⟩
    · exact list_perm_of_nodup_toFinset_eq hnd w.vars.nodup_toList (by ext x; simp)
    · simp [w.toList_ne_nil]

/-- For every nonempty finite set `E`, `symWords E` is nonempty. -/
theorem symWords_nonempty {α : Type*} [DecidableEq α] {E : Finset α} (hE : E.Nonempty) :
    (symWords E).Nonempty := by
  have hl : E.toList ≠ [] := fun hnil ↦ by
    obtain ⟨x, hx⟩ := hE
    have hmem : x ∈ E.toList := Finset.mem_toList.mpr hx
    simp [hnil] at hmem
  refine ⟨FreeSemigroup.ofList E.toList hl, (mem_symWords_iff).mpr ?_⟩
  rw [FreeSemigroup.toList_ofList, FreeSemigroup.vars_def, FreeSemigroup.toList_ofList]
  refine ⟨E.nodup_toList, ?_⟩
  ext x
  simp

/-- Union of `symWords E` across all members `E ∈ F`. -/
noncomputable def obstructionWords {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    Finset (FreeSemigroup α) :=
  F.biUnion symWords

/-- Definitional unfolding of `obstructionWords`. -/
theorem obstructionWords_def {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    obstructionWords F = F.biUnion symWords := rfl

/-- Membership characterization for `obstructionWords`: `w ∈ obstructionWords F` iff `w` is linear
and `w.vars ∈ F`. -/
@[simp, grind =] theorem mem_obstructionWords_iff {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {w : FreeSemigroup α} :
    w ∈ obstructionWords F ↔ w.toList.Nodup ∧ w.vars ∈ F := by
  simp only [obstructionWords_def, Finset.mem_biUnion, mem_symWords_iff]
  exact ⟨fun ⟨E, hE, hnd, hvars⟩ ↦ ⟨hnd, hvars ▸ hE⟩, fun ⟨hnd, hvars⟩ ↦ ⟨w.vars, hvars, hnd, rfl⟩⟩

/-- If `F` is nonempty and every member of `F` is nonempty, then `obstructionWords F` is
nonempty. -/
theorem obstructionWords_nonempty {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hF : F.Nonempty) (hFE : ∀ E ∈ F, E.Nonempty) :
    (obstructionWords F).Nonempty := by
  obtain ⟨E, hE⟩ := hF
  obtain ⟨w, hw⟩ := symWords_nonempty (hFE E hE)
  have hw' := (mem_symWords_iff).mp hw
  exact ⟨w, (mem_obstructionWords_iff).mpr ⟨hw'.1, hw'.2 ▸ hE⟩⟩

/-- Syntactic obstruction term `P = ∑_{E ∈ F} ∑_{u ∈ Sym(E)} u` associated to a nonempty family
`F` of nonempty finite variable sets. -/
noncomputable def obstructionTerm {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hF : F.Nonempty) (hFE : ∀ E ∈ F, E.Nonempty) : addIdempSemiring.Term α :=
  termListSum ((obstructionWords F).toList.map FreeSemigroup.toTerm) (by
    intro hnil
    obtain ⟨w, hw⟩ := obstructionWords_nonempty hF hFE
    have hmem : w.toTerm ∈ (obstructionWords F).toList.map FreeSemigroup.toTerm :=
      List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩
    simp [hnil] at hmem)

/-- Definitional unfolding of `obstructionTerm`. -/
theorem obstructionTerm_def {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hF : F.Nonempty) (hFE : ∀ E ∈ F, E.Nonempty) :
    obstructionTerm F hF hFE =
      termListSum ((obstructionWords F).toList.map FreeSemigroup.toTerm) (by
        intro hnil
        obtain ⟨w, hw⟩ := obstructionWords_nonempty hF hFE
        have hmem : w.toTerm ∈ (obstructionWords F).toList.map FreeSemigroup.toTerm :=
          List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩
        simp [hnil] at hmem) := rfl

private lemma wordSupport_termListSum_toTerm {α : Type*} [DecidableEq α] :
    ∀ (L : List (FreeSemigroup α)) (hL : L.map FreeSemigroup.toTerm ≠ []),
      (termListSum (L.map FreeSemigroup.toTerm) hL).wordSupport = L.toFinset
  | [], hL => (hL rfl).elim
  | [w], _ => by simp
  | w₁ :: w₂ :: ws, hL => by
    have htail : (w₂ :: ws).map FreeSemigroup.toTerm ≠ [] := by simp
    have ih := wordSupport_termListSum_toTerm (w₂ :: ws) htail
    change (termListSum (w₁.toTerm :: w₂.toTerm :: ws.map FreeSemigroup.toTerm) hL).wordSupport =
      (w₁ :: w₂ :: ws).toFinset
    rw [termListSum_cons_cons, Term.wordSupport_addTerm, Term.wordSupport_toTerm]
    have ih' : (termListSum (w₂.toTerm :: ws.map FreeSemigroup.toTerm)
        (List.cons_ne_nil _ _)).wordSupport = (w₂ :: ws).toFinset := ih
    rw [ih', ← Finset.insert_eq, ← List.toFinset_cons]

/-- The distributive word support of `obstructionTerm F hF hFE` equals `obstructionWords F`. -/
@[simp] theorem wordSupport_obstructionTerm {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hF : F.Nonempty) (hFE : ∀ E ∈ F, E.Nonempty) :
    (obstructionTerm F hF hFE).wordSupport = obstructionWords F := by
  rw [obstructionTerm_def, wordSupport_termListSum_toTerm]
  ext w
  simp

/-- `obstructionTerm F hF hFE` is supported by `F`. -/
theorem isSupportedBy_obstructionTerm {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hF : F.Nonempty) (hFE : ∀ E ∈ F, E.Nonempty) :
    IsSupportedBy F (obstructionTerm F hF hFE) := by
  intro u hu
  rw [wordSupport_obstructionTerm] at hu
  exact (mem_obstructionWords_iff).mp hu

/-- The full-range word `w = x₀ * x₁ * ⋯ * x_{N-1}` over `Fin N` for `1 ≤ N`. -/
def fullRangeWord (N : ℕ) (hN : 1 ≤ N) : FreeSemigroup (Fin N) :=
  FreeSemigroup.ofList (List.finRange N)
    (fun h ↦ by have := congrArg List.length h; simp at this; omega)

/-- Definitional unfolding of `fullRangeWord`. -/
theorem fullRangeWord_def (N : ℕ) (hN : 1 ≤ N) :
    fullRangeWord N hN = FreeSemigroup.ofList (List.finRange N)
      (fun h ↦ by have := congrArg List.length h; simp at this; omega) := rfl

/-- The underlying list of `fullRangeWord N hN` is `List.finRange N`. -/
@[simp, grind =] theorem toList_fullRangeWord (N : ℕ) (hN : 1 ≤ N) :
    (fullRangeWord N hN).toList = List.finRange N := by
  rw [fullRangeWord_def, FreeSemigroup.toList_ofList]

/-- The variable set of `fullRangeWord N hN` is `Finset.univ : Finset (Fin N)`. -/
@[simp, grind =] theorem vars_fullRangeWord (N : ℕ) (hN : 1 ≤ N) :
    (fullRangeWord N hN).vars = Finset.univ := by
  ext i
  simp [FreeSemigroup.mem_vars]

/-- `fullRangeWord N hN` uses all `N` variables. -/
@[grind =] theorem card_vars_fullRangeWord (N : ℕ) (hN : 1 ≤ N) :
    (fullRangeWord N hN).vars.card = N := by
  rw [vars_fullRangeWord, Finset.card_univ, Fintype.card_fin]

/-- When every member of `F` has size at most `K` and `K < N`, `P + w` is not supported by `F`. -/
theorem not_isSupportedBy_add_fullRangeWord {N K : ℕ} (hN : 1 ≤ N) (hKN : K < N)
    {F : Finset (Finset (Fin N))} (hF : F.Nonempty) (hFE : ∀ E ∈ F, E.Nonempty)
    (hcard : ∀ E ∈ F, E.card ≤ K) :
    ¬ IsSupportedBy F (addTerm (obstructionTerm F hF hFE) (fullRangeWord N hN).toTerm) := by
  intro hsupp
  have hmem : fullRangeWord N hN ∈
      (addTerm (obstructionTerm F hF hFE) (fullRangeWord N hN).toTerm).wordSupport := by
    simp
  have hvars_mem : (fullRangeWord N hN).vars ∈ F := (hsupp (fullRangeWord N hN) hmem).2
  have hle : (fullRangeWord N hN).vars.card ≤ K := hcard _ hvars_mem
  rw [card_vars_fullRangeWord] at hle
  omega

private lemma lift_eq_listProd {α S : Type*} [Semigroup S] (v : α → S) (w : FreeSemigroup α) :
    FreeSemigroup.lift v w = listProd (w.toList.map v) (by simp) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => simp
  | ih2 x y hx hy =>
    rw [map_mul, hx, hy, ← listProd_append]
    exact listProd_eq_of_eq (by rw [FreeSemigroup.toList_mul, List.map_append]) _ _

/-- **Obstruction identity**: if every assignment `ν : Fin N → R` has some member `E ∈ F`
realizing its full product, then `R` satisfies `P + w ≈ P`. -/
theorem satisfiesEquation_obstruction_add_fullRangeWord (R : Type u) [AddIdempSemiring R]
    {N : ℕ} (hN : 1 ≤ N) {F : Finset (Finset (Fin N))} (hF : F.Nonempty)
    (hFE : ∀ E ∈ F, E.Nonempty)
    (hcov : ∀ ν : Fin N → R, ∃ E ∈ F, RealizesFullProduct ν E) :
    SatisfiesEquation R
      (addTerm (obstructionTerm F hF hFE) (fullRangeWord N hN).toTerm)
      (obstructionTerm F hF hFE) := by
  intro ν
  have hw_eq : ((fullRangeWord N hN).toTerm).realize ν =
      listProd ((List.finRange N).map ν)
        (fun h ↦ by have := congrArg List.length h; simp at this; omega) := by
    rw [FreeSemigroup.realize_toTerm, lift_eq_listProd]
    exact listProd_eq_of_eq (by rw [toList_fullRangeWord]) _ _
  rw [realize_addTerm, hw_eq]
  obtain ⟨E, hEF, _, l, hl_ne, hl_nd, hl_fin, hl_prod⟩ := hcov ν
  let u : FreeSemigroup (Fin N) := FreeSemigroup.ofList l hl_ne
  have hu_mem : u ∈ (obstructionTerm F hF hFE).wordSupport := by
    rw [wordSupport_obstructionTerm, mem_obstructionWords_iff]
    refine ⟨?_, ?_⟩
    · rw [FreeSemigroup.toList_ofList]; exact hl_nd
    · rw [FreeSemigroup.vars_def, FreeSemigroup.toList_ofList, hl_fin]; exact hEF
  have hu_eq : FreeSemigroup.lift ν u =
      listProd ((List.finRange N).map ν)
        (fun h ↦ by have := congrArg List.length h; simp at this; omega) := by
    rw [lift_eq_listProd]
    have hmap : u.toList.map ν = l.map ν := by rw [FreeSemigroup.toList_ofList]
    exact (listProd_eq_of_eq hmap _ (by simpa using hl_ne)).trans hl_prod
  have hle : natLE (listProd ((List.finRange N).map ν)
      (fun h ↦ by have := congrArg List.length h; simp at this; omega))
      ((obstructionTerm F hF hFE).realize ν) := by
    rw [← hu_eq, realize_eq_finsetSum_wordSupport]
    exact natLE_finsetSum (obstructionTerm F hF hFE).wordSupport_nonempty
      (FreeSemigroup.lift ν) hu_mem
  have hle' : listProd ((List.finRange N).map ν)
      (fun h ↦ by have := congrArg List.length h; simp at this; omega) +
      (obstructionTerm F hF hFE).realize ν =
      (obstructionTerm F hF hFE).realize ν := natLE_iff.mp hle
  rw [add_comm]
  exact hle'

end Obstruction

/-! ### Bounded-Variable Separation and Strong Nonfinite Basability of `S7` -/

section MainTheorem

/-- An equation holds in `bundled (ULift.{u} S7)` iff it holds in `S7`. -/
theorem satisfiesEquation_ulift_S7_iff {α : Type*} {t₁ t₂ : addIdempSemiring.Term α} :
    SatisfiesEquation (bundled (ULift.{u} S7)) t₁ t₂ ↔ SatisfiesEquation S7 t₁ t₂ := by
  change @SatisfiesEquation _ (ULift.{u} S7) (@toStructure _ instULift) _ t₁ t₂ ↔
    SatisfiesEquation S7 t₁ t₂
  rw [toStructure_ulift_eq_uliftStructure S7]
  exact (FirstOrder.Language.Equiv.ulift addIdempSemiring S7).satisfiesEquation_iff

/-- **Bounded-variable separation (`Id_n(S7)` via distinct-variable count)**: for every finite
ai-semiring `R` and every `n ≥ 1`, there exists an identity of `R` that is not derivable from the
ai-semiring axioms together with all `S7`-identities whose two sides together involve at most `n`
distinct variables. -/
theorem exists_finEquation_not_derives_varCardLe_S7 (R : Type u) [AddIdempSemiring R] [Finite R]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : addIdempSemiring.FinEquation,
      SatisfiesEquation R e.2.1 e.2.2 ∧
      ¬ FirstOrder.Language.Derives
        ((aiAxioms : Set addIdempSemiring.FinEquation) ∪
          finEquationsVarCardLe n
            (FirstOrder.Language.finEqTheory addIdempSemiring S7))
        e.2.1 e.2.2 := by
  obtain ⟨N, K, k, ℓ, F, hKN, _, hk, hF, hcard, ⟨hinter, hgap⟩, hcov⟩ :=
    exists_sparse_realizing_family (S := R) hn
  have hN : 1 ≤ N := by omega
  have hFE : ∀ E ∈ F, E.Nonempty := fun E hE ↦
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_le_iff.mp hk) (hcard E hE).1)
  let P := obstructionTerm F hF hFE
  let wTerm := (fullRangeWord N hN).toTerm
  refine ⟨⟨N, addTerm P wTerm, P⟩,
    satisfiesEquation_obstruction_add_fullRangeWord R hN hF hFE hcov, fun hder ↦ ?_⟩
  have hsupp := S7.isSupportedBy_of_derives_varCardLe hn hk
    (fun E hE ↦ (hcard E hE).1) hinter hgap
    (isSupportedBy_obstructionTerm F hF hFE) hder.symm
  exact not_isSupportedBy_add_fullRangeWord hN hKN hF hFE
    (fun E hE ↦ (hcard E hE).2) hsupp

/-- **Bounded-variable separation (`finEquationsLe`)**: for every finite ai-semiring `R` and every
`n ≥ 1`, there exists an identity of `R` that is not a consequence of `finEquationsLe n` of
`S7`-identities together with the ai-semiring axioms. -/
theorem exists_finEquation_not_derives_idLe_S7 (R : Type u) [AddIdempSemiring R] [Finite R]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : addIdempSemiring.FinEquation,
      SatisfiesEquation R e.2.1 e.2.2 ∧
      ¬ FirstOrder.Language.Derives
        ((aiAxioms : Set addIdempSemiring.FinEquation) ∪
          FirstOrder.Language.finEquationsLe n
            (FirstOrder.Language.finEqTheory addIdempSemiring S7))
        e.2.1 e.2.2 := by
  obtain ⟨e, heR, heNot⟩ := exists_finEquation_not_derives_varCardLe_S7 R hn
  refine ⟨e, heR, fun hder ↦ heNot (hder.mono ?_)⟩
  exact Set.union_subset_union_right _ (finEquationsLe_subset_finEquationsVarCardLe n _)

/-- **Nonfinite basability above `S7` (universe-polymorphic form)**: if `R : Type u` is a finite
ai-semiring such that `ULift.{u} S7 ∈ variety R`, then `R` is nonfinitely based. -/
theorem not_isFinitelyBased_of_ulift_S7_mem_variety (R : Type u) [AddIdempSemiring R] [Finite R]
    (hmem : bundled (ULift.{u} S7) ∈ variety R) :
    ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R := by
  intro hfb
  obtain ⟨B, hBsub, hBder⟩ :=
    (isFinitelyBased_iff_exists_finset_derives (S := R)).mp hfb
  obtain ⟨n, hn, hBle⟩ := exists_subset_finEquationsLe_of_finite B.finite_toSet
  have hRsubS7 : finEqTheory addIdempSemiring R ⊆ finEqTheory addIdempSemiring S7 := by
    intro e he
    rw [mem_finEqTheory_iff] at he ⊢
    exact satisfiesEquation_ulift_S7_iff.mp (mem_variety_iff.mp hmem e he)
  have haxSub :
      ((aiAxioms ∪ B : Finset addIdempSemiring.FinEquation) : Set addIdempSemiring.FinEquation) ⊆
        (aiAxioms : Set addIdempSemiring.FinEquation) ∪
          finEquationsLe n (finEqTheory addIdempSemiring S7) := by
    intro e he
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he
    rcases he with hai | hσ
    · exact Or.inl hai
    · right
      have hle := hBle (Finset.mem_coe.mpr hσ)
      exact ⟨hRsubS7 (hBsub hle.1), hle.2⟩
  obtain ⟨e, heR, heNot⟩ := exists_finEquation_not_derives_idLe_S7 R hn
  exact heNot ((hBder e (mem_finEqTheory_iff.mpr heR)).mono haxSub)

/-- **Nonfinite basability above `S7` (base-universe form)**: if `R : Type` is a finite ai-semiring
with `S7 ∈ variety R`, then `R` is nonfinitely based. -/
theorem not_isFinitelyBased_of_S7_mem_variety (R : Type) [AddIdempSemiring R] [Finite R]
    (hmem : bundled S7 ∈ variety R) :
    ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R := by
  refine not_isFinitelyBased_of_ulift_S7_mem_variety.{0} R ?_
  rw [mem_variety_iff] at hmem ⊢
  exact fun e he ↦ satisfiesEquation_ulift_S7_iff.mpr (hmem e he)

/-- **Strong nonfinite basability of `S7`**: the three-element ai-semiring `S7` is strongly
nonfinitely based. -/
theorem isStronglyNonfinitelyBased_S7 : IsStronglyNonfinitelyBased S7 :=
  ⟨inferInstance, fun R _ _ hmem ↦ not_isFinitelyBased_of_S7_mem_variety R hmem⟩

/-- Universe-lifted `ULift.{u} S7` is strongly nonfinitely based in every universe `u`. -/
theorem isStronglyNonfinitelyBased_ulift_S7 : IsStronglyNonfinitelyBased (ULift.{u} S7) :=
  isStronglyNonfinitelyBased_ulift_iff.mpr isStronglyNonfinitelyBased_S7

end MainTheorem

end Papers.arxiv_2610_13980
