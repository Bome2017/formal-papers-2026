module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.EditDistance
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Notation, Deletion Models, and Systematic Permutation Codes

Formalizes Section 2 (Notation and Preliminaries, §2.1–§2.2) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- `InjSeq`, `subseq`, `filterSeq`, `std`: injective sequences, order-preserving subsequence
  extraction, alphabet restriction, and standardization built on `List.stdPerm` from
  `PaperLib.Combinatorics.Words.Standardization`.
- `delSID`, `delPID`, `sidDescendantsExact`, `pidDescendantsExact`, `sidDescendantsLe`,
  `pidDescendantsLe`: exact-$s$ and up-to-$t$ SID and PID deletion descendants
  (`def:deletion-models`).
- `std_subseq_std`: transitivity of standardization (`lem:std-transitive`).
- `permLCS`, `permLPat`, `permUlamDist`, `permPatternDist`: Ulam and pattern distances via
  `List.lcsLength` from `PaperLib.Combinatorics.Words.EditDistance`, with metric and exact-$t$
  reduction characterizations.
- `example_notation_three`: concrete example $\pi = (1,3,2), \sigma = (2,3,1)$ with
  $d_{\mathrm{U}} = 2$ and $d_{\mathrm{P}} = 1$.
- `card_sidParents`, `card_pidParents_le`: exact SID parent count and PID parent upper bound
  (`lem:parent-enumeration`).
- `IsSIDCode`, `IsPIDCode`, `sidConfusabilityGraph`, `pidConfusabilityGraph`, `maxSIDCodeSize`,
  `maxPIDCodeSize`, `codeRedundancy`, `IsFullSystematic`, `encoderRedundancy`: deletion-correcting
  permutation codes, confusability graphs, independence number correspondence, and full-systematic
  encoders (`def:full-systematic`).

## Source correspondence

- `main_paper/notation.tex` (`def:deletion-models`, `lem:std-transitive`, Example,
  `lem:parent-enumeration`, Definition of Deletion-Correcting Permutation Code,
  `def:full-systematic`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

/-! ### 0. Order-Embedding Helpers -/

private lemma orderEmbOfFin_cast {α : Type*} [LinearOrder α] {a b : ℕ} (S : Finset α)
    (ha : S.card = a) (hb : S.card = b) (i : Fin a) (j : Fin b) (hij : i.val = j.val) :
    S.orderEmbOfFin ha i = S.orderEmbOfFin hb j := by
  subst ha hb
  exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hij)

private lemma orderEmbOfFin_symm_val {α : Type*} [LinearOrder α] {k : ℕ} (S : Finset α)
    (hS : S.card = k) (a : α) (ha : a ∈ S) :
    S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨a, ha⟩) = a := by
  have h := (S.orderIsoOfFin hS).apply_symm_apply ⟨a, ha⟩
  exact congrArg Subtype.val h

private lemma orderIsoOfFin_symm_orderEmbOfFin {α : Type*} [LinearOrder α] {k : ℕ} (S : Finset α)
    (hS : S.card = k) (i : Fin k) :
    (S.orderIsoOfFin hS).symm ⟨S.orderEmbOfFin hS i, S.orderEmbOfFin_mem hS i⟩ = i :=
  (S.orderIsoOfFin hS).symm_apply_apply i

/-! ### 1. Injective Sequences, Subsequences, and Standardization -/

/-- The set $\mathcal{I}_{q,s}$ of injective sequences of length $s$ over `Fin q`. -/
abbrev InjSeq (q s : ℕ) : Type := { x : Fin s → Fin q // Function.Injective x }

/-- Order-preserving subsequence $x_J$ retaining the coordinates in `J : Finset (Fin m)` in
increasing index order. -/
def subseq {α : Type*} {m : ℕ} (x : Fin m → α) (J : Finset (Fin m)) : Fin J.card → α :=
  fun k ↦ x (J.orderEmbOfFin rfl k)

lemma subseq_def {α : Type*} {m : ℕ} (x : Fin m → α) (J : Finset (Fin m)) :
    subseq x J = fun k ↦ x (J.orderEmbOfFin rfl k) := rfl

@[simp]
lemma subseq_apply {α : Type*} {m : ℕ} (x : Fin m → α) (J : Finset (Fin m)) (k : Fin J.card) :
    subseq x J k = x (J.orderEmbOfFin rfl k) := rfl

/-- Restricting a sequence `x : Fin m → α` to the entries satisfying predicate `P` in original
index order, matching $x|_A$. -/
def filterSeq {α : Type*} {m : ℕ} (x : Fin m → α) (P : α → Prop) [DecidablePred P] : List α :=
  (List.ofFn x).filter (fun a ↦ decide (P a))

lemma filterSeq_def {α : Type*} {m : ℕ} (x : Fin m → α) (P : α → Prop) [DecidablePred P] :
    filterSeq x P = (List.ofFn x).filter (fun a ↦ decide (P a)) := rfl

lemma list_ofFn_subseq {α : Type*} {m : ℕ} (x : Fin m → α) (J : Finset (Fin m)) :
    List.ofFn (subseq x J) =
      (List.ofFn x).extractSubword
        (J.map (finCongr (List.length_ofFn (f := x)).symm).toEmbedding) := by
  let emb : Fin m ↪ Fin (List.ofFn x).length :=
    (finCongr (List.length_ofFn (f := x)).symm).toEmbedding
  have hcard : (J.map emb).card = J.card := Finset.card_map _
  have hord : (J.map emb).orderEmbOfFin hcard =
      (J.orderEmbOfFin rfl).trans
        (Fin.castOrderIso (List.length_ofFn (f := x)).symm).toOrderEmbedding := by
    symm
    exact Finset.orderEmbOfFin_unique' hcard fun k ↦
      Finset.mem_map.mpr ⟨J.orderEmbOfFin rfl k, J.orderEmbOfFin_mem rfl k, rfl⟩
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hkJ : k < J.card := by simpa using hk₁
  rw [List.getElem_ofFn, List.getElem_extractSubword]
  simp only [subseq_apply, List.get_eq_getElem, List.getElem_ofFn]
  have hcast := orderEmbOfFin_cast (J.map emb) rfl hcard
    ⟨k, by simpa [hcard] using hkJ⟩ ⟨k, hkJ⟩ rfl
  rw [hcast, hord]
  rfl

lemma ofFn_subseq_sublist {α : Type*} {m : ℕ} (x : Fin m → α) (J : Finset (Fin m)) :
    List.Sublist (List.ofFn (subseq x J)) (List.ofFn x) := by
  rw [list_ofFn_subseq]
  exact List.extractSubword_sublist _ _

lemma subseq_injective {α : Type*} {m : ℕ} {x : Fin m → α} (hx : Function.Injective x)
    (J : Finset (Fin m)) : Function.Injective (subseq x J) :=
  hx.comp (J.orderEmbOfFin rfl).injective

/-- Standardization $\mathrm{std}(x) \in \mathcal{S}_m$ of a sequence `x : Fin m → α` over a
linearly ordered alphabet, defined via `List.stdPerm` from
`PaperLib.Combinatorics.Words.Standardization`. -/
def std {α : Type*} [LinearOrder α] {m : ℕ} (x : Fin m → α) : Equiv.Perm (Fin m) :=
  (finCongr (List.length_ofFn (f := x))).permCongr (List.ofFn x).stdPerm

lemma std_def {α : Type*} [LinearOrder α] {m : ℕ} (x : Fin m → α) :
    std x = (finCongr (List.length_ofFn (f := x))).permCongr (List.ofFn x).stdPerm := rfl

lemma std_lt_iff {α : Type*} [LinearOrder α] {m : ℕ} (x : Fin m → α) (i j : Fin m) :
    std x i < std x j ↔ x i < x j ∨ (x i = x j ∧ i < j) := by
  have hcast : ∀ a b : Fin (List.ofFn x).length,
      finCongr (List.length_ofFn (f := x)) a < finCongr (List.length_ofFn (f := x)) b ↔ a < b :=
    fun _ _ ↦ Iff.rfl
  simp only [std_def, Equiv.permCongr_apply, hcast, List.stdPerm_lt_iff, List.get_eq_getElem,
    List.getElem_ofFn]
  rfl

lemma std_lt_iff_of_injective {α : Type*} [LinearOrder α] {m : ℕ} {x : Fin m → α}
    (hx : Function.Injective x) (i j : Fin m) :
    std x i < std x j ↔ x i < x j := by
  rw [std_lt_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨heq, hij⟩ ↦ absurd (hx heq) hij.ne, Or.inl⟩

/-- Rank formula for standardization on sequences with pairwise distinct entries:
$\mathrm{std}(x)_i = |\{j : x_j < x_i\}|$ (0-indexed). -/
theorem std_val_eq_card_lt {α : Type*} [LinearOrder α] {m : ℕ} {x : Fin m → α}
    (hx : Function.Injective x) (i : Fin m) :
    (std x i).val = (Finset.univ.filter fun j : Fin m ↦ x j < x i).card := by
  have hfilter :
      (Finset.univ.filter fun j : Fin m ↦ x j < x i) =
        (Finset.univ.filter fun j : Fin m ↦ std x j < std x i) := by
    ext j; simp [std_lt_iff_of_injective hx]
  rw [hfilter]
  have hbij : (Finset.univ.filter fun j : Fin m ↦ std x j < std x i).card =
      (Finset.univ.filter fun k : Fin m ↦ k < std x i).card := by
    refine Finset.card_bij (fun j _ ↦ std x j) ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro j₁ _ j₂ _ h; exact (std x).injective h
    · intro k hk; exact ⟨(std x).symm k, by simpa using hk, by simp⟩
  rw [hbij]
  have hIio : (Finset.univ.filter fun k : Fin m ↦ k < std x i) = Finset.Iio (std x i) := by
    ext k; simp
  rw [hIio, Fin.card_Iio]

/-- Uniqueness of standardization for sequences with pairwise distinct entries. -/
theorem eq_std_of_lt_iff {α : Type*} [LinearOrder α] {m : ℕ} {x : Fin m → α}
    (hx : Function.Injective x) {π : Equiv.Perm (Fin m)}
    (hπ : ∀ i j : Fin m, π i < π j ↔ x i < x j) : π = std x := by
  have hlt : ∀ i j : Fin m, π i < π j ↔ std x i < std x j :=
    fun i j ↦ (hπ i j).trans (std_lt_iff_of_injective hx i j).symm
  let e : Fin m ≃o Fin m :=
    { toEquiv := π.symm.trans (std x)
      map_rel_iff' := fun {a b} ↦ by
        rcases eq_or_ne (π.symm a) (π.symm b) with h | hne
        · obtain rfl := π.symm.injective h; simp
        · simp only [Equiv.trans_apply]
          rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ← hlt]
          simp [(std x).injective.eq_iff, π.symm.injective.eq_iff] }
  have he : e = OrderIso.refl (Fin m) := Subsingleton.elim _ _
  ext1 i
  simpa [e] using (congrArg (fun f : Fin m ≃o Fin m ↦ f (π i)) he).symm

@[simp]
theorem std_perm {m : ℕ} (π : Equiv.Perm (Fin m)) : std (⇑π) = π := by
  symm; exact eq_std_of_lt_iff π.injective fun _ _ ↦ Iff.rfl

/-- **Transitivity of Standardization** (`lem:std-transitive`):
for a sequence `x` with pairwise distinct entries and any subset of indices `J`,
$\mathrm{std}((\mathrm{std}(x))_J) = \mathrm{std}(x_J)$. -/
theorem std_subseq_std {α : Type*} [LinearOrder α] {m : ℕ} {x : Fin m → α}
    (hx : Function.Injective x) (J : Finset (Fin m)) :
    std (subseq (std x) J) = std (subseq x J) := by
  apply eq_std_of_lt_iff (subseq_injective hx J)
  intro i j
  rw [std_lt_iff_of_injective (subseq_injective (std x).injective J)]
  simp only [subseq_apply, std_lt_iff_of_injective hx]

/-- Standardization is invariant under strictly increasing maps on the alphabet. -/
theorem std_comp_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    {x : Fin m → α} (hx : Function.Injective x) {f : α → β} (hf : StrictMono f) :
    std (f ∘ x) = std x := by
  apply eq_std_of_lt_iff hx
  intro i j
  rw [std_lt_iff_of_injective (hf.injective.comp hx)]
  exact hf.lt_iff_lt

/-! ### 2. SID and PID Deletion Models (`def:deletion-models`) -/

/-- Symbol-invariant deletion $\mathrm{del}^{\mathrm{SID}}_I(x) = x_{[m] \setminus I}$,
returning a vector of length `m - I.card`. -/
def delSID {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) : Fin (m - I.card) → α :=
  fun k ↦ x (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) k)

lemma delSID_def {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) :
    delSID I x = fun k ↦ x (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) k) :=
  rfl

@[simp]
lemma delSID_apply {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α)
    (k : Fin (m - I.card)) :
    delSID I x k = x (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) k) := rfl

lemma delSID_injective {α : Type*} {m : ℕ} (I : Finset (Fin m)) {x : Fin m → α}
    (hx : Function.Injective x) : Function.Injective (delSID I x) :=
  hx.comp (Iᶜ.orderEmbOfFin _).injective

/-- List form of symbol-invariant deletion $\mathrm{del}^{\mathrm{SID}}_I(x)$. -/
def delSIDList {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) : List α :=
  List.ofFn (delSID I x)

lemma delSIDList_def {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) :
    delSIDList I x = List.ofFn (delSID I x) := rfl

@[simp]
lemma length_delSIDList {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) :
    (delSIDList I x).length = m - I.card := by
  simp [delSIDList]

lemma delSIDList_eq_ofFn_subseq {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) :
    delSIDList I x = List.ofFn (subseq x Iᶜ) := by
  have hcard : Iᶜ.card = m - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  refine List.ext_getElem (by simp [hcard]) fun k hk₁ hk₂ ↦ ?_
  simp only [delSIDList, List.getElem_ofFn, delSID_apply, subseq_apply]
  exact congrArg x (orderEmbOfFin_cast Iᶜ hcard rfl ⟨k, by simpa using hk₁⟩
    ⟨k, by simpa using hk₂⟩ rfl)

lemma delSIDList_sublist {α : Type*} {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) :
    List.Sublist (delSIDList I x) (List.ofFn x) := by
  rw [delSIDList_eq_ofFn_subseq]
  exact ofFn_subseq_sublist x Iᶜ

/-- Permutation-invariant deletion $\mathrm{del}^{\mathrm{PID}}_I(x) =
\mathrm{std}(x_{[m] \setminus I}) \in \mathcal{S}_{m - |I|}$. -/
def delPID {α : Type*} [LinearOrder α] {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) :
    Equiv.Perm (Fin (m - I.card)) :=
  std (delSID I x)

lemma delPID_def {α : Type*} [LinearOrder α] {m : ℕ} (I : Finset (Fin m)) (x : Fin m → α) :
    delPID I x = std (delSID I x) := rfl

/-- Exact-$s$ SID descendant set $\mathcal{D}_s^{\mathrm{SID}}(\pi)$ as lists of length $m - s$. -/
def sidDescendantsExact {m : ℕ} (s : ℕ) (π : Equiv.Perm (Fin m)) : Finset (List (Fin m)) :=
  (Finset.powersetCard s (Finset.univ : Finset (Fin m))).image (fun I ↦ delSIDList I π)

lemma mem_sidDescendantsExact_iff {m : ℕ} {s : ℕ} {π : Equiv.Perm (Fin m)} {y : List (Fin m)} :
    y ∈ sidDescendantsExact s π ↔ ∃ I : Finset (Fin m), I.card = s ∧ delSIDList I π = y := by
  simp [sidDescendantsExact, Finset.mem_powersetCard]

/-- Up-to-$t$ SID descendant set $\mathcal{D}_{\le t}^{\mathrm{SID}}(\pi)$. -/
def sidDescendantsLe {m : ℕ} (t : ℕ) (π : Equiv.Perm (Fin m)) : Finset (List (Fin m)) :=
  (Finset.range (t + 1)).biUnion fun s ↦ sidDescendantsExact s π

lemma mem_sidDescendantsLe_iff {m : ℕ} {t : ℕ} {π : Equiv.Perm (Fin m)} {y : List (Fin m)} :
    y ∈ sidDescendantsLe t π ↔ ∃ I : Finset (Fin m), I.card ≤ t ∧ delSIDList I π = y := by
  simp only [sidDescendantsLe, Finset.mem_biUnion, Finset.mem_range, mem_sidDescendantsExact_iff]
  constructor
  · rintro ⟨s, hs, I, hI, rfl⟩; exact ⟨I, by omega, rfl⟩
  · rintro ⟨I, hI, rfl⟩; exact ⟨I.card, by omega, I, rfl, rfl⟩

/-- Exact-$s$ PID descendant set $\mathcal{D}_s^{\mathrm{PID}}(\pi) \subseteq \mathcal{S}_{m-s}$. -/
def pidDescendantsExact {m : ℕ} (s : ℕ) (π : Equiv.Perm (Fin m)) :
    Finset (Equiv.Perm (Fin (m - s))) :=
  (Finset.powersetCard s (Finset.univ : Finset (Fin m))).attach.image fun ⟨I, hI⟩ ↦
    (finCongr (by rw [(Finset.mem_powersetCard.mp hI).2])).permCongr (delPID I π)

lemma mem_pidDescendantsExact_iff {m : ℕ} {s : ℕ} {π : Equiv.Perm (Fin m)}
    {τ : Equiv.Perm (Fin (m - s))} :
    τ ∈ pidDescendantsExact s π ↔
      ∃ (I : Finset (Fin m)) (hI : I.card = s),
        (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) = τ := by
  simp only [pidDescendantsExact, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- Up-to-$t$ PID descendant set $\mathcal{D}_{\le t}^{\mathrm{PID}}(\pi)$, encoded as sigma pairs
`(k, τ)` with `τ : Equiv.Perm (Fin k)`. -/
def pidDescendantsLe {m : ℕ} (t : ℕ) (π : Equiv.Perm (Fin m)) :
    Finset (Σ k : ℕ, Equiv.Perm (Fin k)) :=
  (Finset.range (t + 1)).biUnion fun s ↦
    (pidDescendantsExact s π).map ⟨fun τ ↦ ⟨m - s, τ⟩, fun _ _ h ↦ by simpa using h⟩

lemma mem_pidDescendantsLe_iff {m : ℕ} {t : ℕ} {π : Equiv.Perm (Fin m)}
    {p : Σ k : ℕ, Equiv.Perm (Fin k)} :
    p ∈ pidDescendantsLe t π ↔
      ∃ s ≤ t, ∃ h : m - s = p.1,
        (finCongr h).symm.permCongr p.2 ∈ pidDescendantsExact s π := by
  simp only [pidDescendantsLe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
  constructor
  · rintro ⟨s, hs, τ, hτ, hp⟩
    cases p with | mk k σ =>
    have hk : m - s = k := congrArg Sigma.fst hp
    subst hk
    have hστ : τ = σ := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    subst hστ
    have hrefl : (finCongr (rfl : m - s = m - s)).symm.permCongr τ = τ := by ext i; rfl
    exact ⟨s, Nat.lt_succ_iff.mp hs, rfl, by rwa [hrefl]⟩
  · rintro ⟨s, hs, hk, hmem⟩
    cases p with | mk k σ =>
    dsimp only at hk hmem
    subst hk
    have hrefl : (finCongr (rfl : m - s = m - s)).symm.permCongr σ = σ := by ext i; rfl
    exact ⟨s, Nat.lt_succ_iff.mpr hs, σ, by rwa [hrefl] at hmem, rfl⟩

/-- Exact-$s$ PID descendants have cardinality at most $\binom{m}{s}$. -/
theorem card_pidDescendantsExact_le {m : ℕ} (s : ℕ) (π : Equiv.Perm (Fin m)) :
    (pidDescendantsExact s π).card ≤ m.choose s := by
  calc
    (pidDescendantsExact s π).card
        ≤ ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).attach).card :=
      Finset.card_image_le
    _ = (Finset.powersetCard s (Finset.univ : Finset (Fin m))).card := Finset.card_attach
    _ = m.choose s := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact-$s$ SID descendants have cardinality at most $\binom{m}{s}$. -/
theorem card_sidDescendantsExact_le {m : ℕ} (s : ℕ) (π : Equiv.Perm (Fin m)) :
    (sidDescendantsExact s π).card ≤ m.choose s := by
  calc
    (sidDescendantsExact s π).card
        ≤ (Finset.powersetCard s (Finset.univ : Finset (Fin m))).card := Finset.card_image_le
    _ = m.choose s := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### 3. Sublist Characterization, Ulam Distance, Pattern Distance, and Exact-$t$ Reduction -/

/-- Every sublist of `List.ofFn x` is realized as `List.ofFn (subseq x J)` for some `J`. -/
lemma exists_finset_ofFn_subseq_eq_of_sublist {α : Type*} {m : ℕ} (x : Fin m → α) {w : List α}
    (hw : List.Sublist w (List.ofFn x)) : ∃ J : Finset (Fin m), List.ofFn (subseq x J) = w := by
  have hsub : Subword.toSubword w ≤ Subword.toSubword (List.ofFn x) := Subword.le_iff.mpr hw
  obtain ⟨e⟩ := Subword.le_iff_nonempty_embedding.mp hsub
  let emb : Fin w.length ↪o Fin m :=
    e.toOrderEmbedding.trans (Fin.castOrderIso (List.length_ofFn (f := x))).toOrderEmbedding
  let J : Finset (Fin m) := Finset.univ.map emb.toEmbedding
  have hcard : J.card = w.length := by simp [J]
  have hord : J.orderEmbOfFin hcard = emb := by
    symm
    exact Finset.orderEmbOfFin_unique' hcard fun i ↦
      Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨J, List.ext_getElem (by simp [hcard]) fun k hk₁ hk₂ ↦ ?_⟩
  rw [List.getElem_ofFn, subseq_apply,
    orderEmbOfFin_cast J rfl hcard ⟨k, by simpa using hk₁⟩ ⟨k, hk₂⟩ rfl, hord]
  have hget := e.get_eq ⟨k, by simpa using hk₂⟩
  simp only [Subword.ofSubword_toSubword, Fin.getElem_fin, List.getElem_ofFn] at hget
  exact (congrArg x (Fin.ext rfl)).trans hget

lemma mem_sidDescendantsExact_iff_sublist {m : ℕ} {s : ℕ} (hs : s ≤ m) {π : Equiv.Perm (Fin m)}
    {y : List (Fin m)} :
    y ∈ sidDescendantsExact s π ↔ List.Sublist y (List.ofFn π) ∧ y.length = m - s := by
  constructor
  · rw [mem_sidDescendantsExact_iff]
    rintro ⟨I, rfl, rfl⟩
    exact ⟨delSIDList_sublist I π, length_delSIDList I π⟩
  · rintro ⟨hsub, hlen⟩
    obtain ⟨J, hJ⟩ := exists_finset_ofFn_subseq_eq_of_sublist π hsub
    have hJcard : J.card = m - s := by
      have := congrArg List.length hJ; simpa using this.trans hlen
    rw [mem_sidDescendantsExact_iff]
    refine ⟨Jᶜ, by rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega, ?_⟩
    rw [delSIDList_eq_ofFn_subseq, compl_compl, hJ]

/-- Composing a PID deletion with a further subset deletion yields a single PID deletion
(by `std_subseq_std`). -/
theorem delPID_compose {m s r : ℕ} {π : Equiv.Perm (Fin m)} {τ : Equiv.Perm (Fin (m - s))}
    (hτ : τ ∈ pidDescendantsExact s π) {ρ : Equiv.Perm (Fin (m - s - r))}
    (hρ : ρ ∈ pidDescendantsExact r τ) :
    (finCongr (Nat.sub_sub m s r)).permCongr ρ ∈ pidDescendantsExact (s + r) π := by
  rw [mem_pidDescendantsExact_iff] at hτ hρ ⊢
  obtain ⟨I, hI, rfl⟩ := hτ
  obtain ⟨K, hK, rfl⟩ := hρ
  let embI : Fin (m - s) ↪o Fin m :=
    (Fin.castOrderIso (congrArg (m - ·) hI.symm)).toOrderEmbedding.trans
      (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
  let S : Finset (Fin m) := Kᶜ.map embI.toEmbedding
  have hScard : S.card = m - s - r := by
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hK]
  have hsr : s + r ≤ m := by
    have hs1 : s ≤ m := hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
    have hr1 : r ≤ m - s := hK ▸ (Finset.card_le_univ K).trans_eq (Fintype.card_fin (m - s))
    omega
  have hSc_card : Sᶜ.card = s + r := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
  refine ⟨Sᶜ, hSc_card, ?_⟩
  have hcast_len : m - Sᶜ.card = m - (s + r) := congrArg (m - ·) hSc_card
  have hS'' : Sᶜᶜ.card = m - (s + r) := by rw [compl_compl, hScard]; omega
  have hS''_c : Sᶜᶜ.card = m - Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hKc_c : Kᶜ.card = m - s - K.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hcomp_emb : ∀ k : Fin (m - (s + r)),
      Sᶜᶜ.orderEmbOfFin hS''_c ((finCongr hcast_len).symm k) =
        embI (Kᶜ.orderEmbOfFin hKc_c
          ((finCongr (by omega : m - s - K.card = m - (s + r))).symm k)) := by
    let f₂ : Fin (m - (s + r)) ↪o Fin m :=
      ((Fin.castOrderIso (by omega : m - (s + r) = m - s - K.card)).toOrderEmbedding.trans
        (Kᶜ.orderEmbOfFin hKc_c)).trans embI
    have hf₂ : f₂ = Sᶜᶜ.orderEmbOfFin hS'' :=
      Finset.orderEmbOfFin_unique' hS'' fun i ↦ by
        rw [compl_compl]
        exact Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem Kᶜ hKc_c _, rfl⟩
    intro k
    have h1 := orderEmbOfFin_cast Sᶜᶜ hS''_c hS'' ((finCongr hcast_len).symm k) k rfl
    rw [h1, ← hf₂]
    rfl
  have hinj : Function.Injective (fun k : Fin (m - (s + r)) ↦
      π (Sᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])
        ((finCongr hcast_len).symm k))) :=
    π.injective.comp ((Sᶜᶜ.orderEmbOfFin _).injective.comp (finCongr hcast_len).symm.injective)
  have hlt_lhs : ∀ i j : Fin (m - (s + r)),
      (finCongr hcast_len).permCongr (delPID Sᶜ π) i <
        (finCongr hcast_len).permCongr (delPID Sᶜ π) j ↔
      π (Sᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])
          ((finCongr hcast_len).symm i)) <
        π (Sᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])
          ((finCongr hcast_len).symm j)) := by
    intro i j
    change delPID Sᶜ π ((finCongr hcast_len).symm i) <
      delPID Sᶜ π ((finCongr hcast_len).symm j) ↔ _
    exact std_lt_iff_of_injective (delSID_injective Sᶜ π.injective) _ _
  have hlt_rhs : ∀ i j : Fin (m - (s + r)),
      (finCongr (Nat.sub_sub m s r)).permCongr
          ((finCongr (congrArg (m - s - ·) hK)).permCongr
            (delPID K ((finCongr (congrArg (m - ·) hI)).permCongr (delPID I π)))) i <
        (finCongr (Nat.sub_sub m s r)).permCongr
          ((finCongr (congrArg (m - s - ·) hK)).permCongr
            (delPID K ((finCongr (congrArg (m - ·) hI)).permCongr (delPID I π)))) j ↔
      π (Sᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])
          ((finCongr hcast_len).symm i)) <
        π (Sᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])
          ((finCongr hcast_len).symm j)) := by
    intro i j
    have h1 : ∀ a b : Fin (m - s - K.card),
        delPID K ((finCongr (congrArg (m - ·) hI)).permCongr (delPID I π)) a <
          delPID K ((finCongr (congrArg (m - ·) hI)).permCongr (delPID I π)) b ↔
        π (embI (Kᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) a)) <
          π (embI (Kᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) b)) := by
      intro a b
      rw [delPID_def, std_lt_iff_of_injective (delSID_injective K (Equiv.injective _))]
      simp only [delSID_apply]
      change delPID I π ((finCongr (congrArg (m - ·) hI)).symm _) <
        delPID I π ((finCongr (congrArg (m - ·) hI)).symm _) ↔ _
      rw [delPID_def, std_lt_iff_of_injective (delSID_injective I π.injective)]
      rfl
    have h2 := h1 ((finCongr (congrArg (m - s - ·) hK)).symm
        ((finCongr (Nat.sub_sub m s r)).symm i))
      ((finCongr (congrArg (m - s - ·) hK)).symm ((finCongr (Nat.sub_sub m s r)).symm j))
    rw [hcomp_emb i, hcomp_emb j]
    exact h2
  exact (eq_std_of_lt_iff hinj hlt_lhs).trans (eq_std_of_lt_iff hinj hlt_rhs).symm

/-- Length of a longest common subsequence $\mathrm{LCS}(\pi, \sigma)$ via `List.lcsLength`. -/
def permLCS {m : ℕ} (π σ : Equiv.Perm (Fin m)) : ℕ :=
  List.lcsLength (List.ofFn π) (List.ofFn σ)

lemma permLCS_def {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    permLCS π σ = List.lcsLength (List.ofFn π) (List.ofFn σ) := rfl

lemma permLCS_le {m : ℕ} (π σ : Equiv.Perm (Fin m)) : permLCS π σ ≤ m := by
  obtain ⟨w, hwu, _, hlen⟩ := List.exists_sublist_length_eq_lcsLength (List.ofFn π) (List.ofFn σ)
  rw [permLCS_def, ← hlen]
  exact hwu.length_le.trans_eq List.length_ofFn

/-- Ulam distance $d_{\mathrm{U}}(\pi, \sigma) = m - \mathrm{LCS}(\pi, \sigma)$. -/
def permUlamDist {m : ℕ} (π σ : Equiv.Perm (Fin m)) : ℕ :=
  m - permLCS π σ

lemma permUlamDist_def {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    permUlamDist π σ = m - permLCS π σ := rfl

/-- Two permutations share a common exact-$t$ SID descendant iff $d_{\mathrm{U}}(\pi, \sigma) \le t$
(for $t \le m$). -/
theorem exists_common_sidDescendantExact_iff {m t : ℕ} (ht : t ≤ m) (π σ : Equiv.Perm (Fin m)) :
    (∃ y, y ∈ sidDescendantsExact t π ∧ y ∈ sidDescendantsExact t σ) ↔
      permUlamDist π σ ≤ t := by
  constructor
  · rintro ⟨y, hyπ, hyσ⟩
    rw [mem_sidDescendantsExact_iff_sublist ht] at hyπ hyσ
    have hle := List.length_le_lcsLength_of_sublist hyπ.1 hyσ.1
    rw [permUlamDist_def, permLCS_def]
    omega
  · intro hd
    obtain ⟨w, hwπ, hwσ, hlen⟩ :=
      List.exists_sublist_length_eq_lcsLength (List.ofFn π) (List.ofFn σ)
    have hge : m - t ≤ w.length := by
      rw [hlen, ← permLCS_def]; rw [permUlamDist_def] at hd; omega
    refine ⟨w.take (m - t), ?_, ?_⟩
    · rw [mem_sidDescendantsExact_iff_sublist ht]
      exact ⟨(List.take_sublist _ w).trans hwπ, by simp [hge]⟩
    · rw [mem_sidDescendantsExact_iff_sublist ht]
      exact ⟨(List.take_sublist _ w).trans hwσ, by simp [hge]⟩

/-- Two permutations share a common up-to-$t$ SID descendant iff they share a common exact-$t$ SID
descendant (when $t \le m$). -/
theorem exists_common_sidDescendantLe_iff_exact {m t : ℕ} (ht : t ≤ m) (π σ : Equiv.Perm (Fin m)) :
    (∃ y, y ∈ sidDescendantsLe t π ∧ y ∈ sidDescendantsLe t σ) ↔
      ∃ y, y ∈ sidDescendantsExact t π ∧ y ∈ sidDescendantsExact t σ := by
  constructor
  · rintro ⟨y, hyπ, hyσ⟩
    rw [mem_sidDescendantsLe_iff] at hyπ hyσ
    obtain ⟨I, hI, rfl⟩ := hyπ
    obtain ⟨J, hJ, hEq⟩ := hyσ
    have hge : m - t ≤ (delSIDList I π).length := by rw [length_delSIDList]; omega
    refine ⟨(delSIDList I π).take (m - t), ?_, ?_⟩
    · rw [mem_sidDescendantsExact_iff_sublist ht]
      exact ⟨(List.take_sublist _ _).trans (delSIDList_sublist I π), by simp; omega⟩
    · rw [mem_sidDescendantsExact_iff_sublist ht]
      exact ⟨(List.take_sublist _ _).trans (hEq ▸ delSIDList_sublist J σ), by simp; omega⟩
  · rintro ⟨y, hyπ, hyσ⟩
    exact ⟨y, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), hyπ⟩,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), hyσ⟩⟩

/-- Predicate: `π` and `σ` admit order-isomorphic subsequences of length `s`. -/
def HasCommonPattern {m : ℕ} (π σ : Equiv.Perm (Fin m)) (s : ℕ) : Prop :=
  ∃ (I J : Finset (Fin m)) (hI : I.card = s) (hJ : J.card = s),
    (finCongr hI).permCongr (std (subseq π I)) = (finCongr hJ).permCongr (std (subseq σ J))

/-- Longest common order-isomorphic pattern length $\mathrm{LPat}(\pi, \sigma)$. -/
noncomputable def permLPat {m : ℕ} (π σ : Equiv.Perm (Fin m)) : ℕ :=
  sSup { s : ℕ | HasCommonPattern π σ s }

lemma hasCommonPattern_le {m s : ℕ} {π σ : Equiv.Perm (Fin m)} (h : HasCommonPattern π σ s) :
    s ≤ m := by
  obtain ⟨I, _, hI, _, _⟩ := h
  exact hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)

lemma hasCommonPattern_zero {m : ℕ} (π σ : Equiv.Perm (Fin m)) : HasCommonPattern π σ 0 :=
  ⟨∅, ∅, Finset.card_empty, Finset.card_empty, by ext i; exact i.elim0⟩

private lemma permCongr_std_subseq_lt_iff {m s : ℕ} (π : Equiv.Perm (Fin m))
    (I : Finset (Fin m)) (hI : I.card = s) (a b : Fin s) :
    (finCongr hI).permCongr (std (subseq π I)) a <
      (finCongr hI).permCongr (std (subseq π I)) b ↔
      π (I.orderEmbOfFin hI a) < π (I.orderEmbOfFin hI b) := by
  change std (subseq π I) ((finCongr hI).symm a) < std (subseq π I) ((finCongr hI).symm b) ↔ _
  rw [std_lt_iff_of_injective (subseq_injective π.injective I)]
  simp only [subseq_apply]
  rw [orderEmbOfFin_cast I rfl hI _ a rfl, orderEmbOfFin_cast I rfl hI _ b rfl]

lemma hasCommonPattern_of_le {m s₁ s₂ : ℕ} {π σ : Equiv.Perm (Fin m)} (h : s₁ ≤ s₂)
    (hs₂ : HasCommonPattern π σ s₂) : HasCommonPattern π σ s₁ := by
  obtain ⟨I, J, hI, hJ, heq⟩ := hs₂
  let embS : Fin s₁ ↪o Fin s₂ := Fin.castLEOrderEmb h
  let I' : Finset (Fin m) := Finset.univ.map (embS.trans (I.orderEmbOfFin hI)).toEmbedding
  let J' : Finset (Fin m) := Finset.univ.map (embS.trans (J.orderEmbOfFin hJ)).toEmbedding
  have hI' : I'.card = s₁ := by simp [I']
  have hJ' : J'.card = s₁ := by simp [J']
  have hordI : I'.orderEmbOfFin hI' = embS.trans (I.orderEmbOfFin hI) :=
    (Finset.orderEmbOfFin_unique' hI' fun k ↦ Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩).symm
  have hordJ : J'.orderEmbOfFin hJ' = embS.trans (J.orderEmbOfFin hJ) :=
    (Finset.orderEmbOfFin_unique' hJ' fun k ↦ Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩).symm
  refine ⟨I', J', hI', hJ', ?_⟩
  have hrel : ∀ a b : Fin s₁,
      π (I'.orderEmbOfFin hI' a) < π (I'.orderEmbOfFin hI' b) ↔
      σ (J'.orderEmbOfFin hJ' a) < σ (J'.orderEmbOfFin hJ' b) := by
    intro a b
    rw [hordI, hordJ]
    simp only [RelEmbedding.trans_apply, ← permCongr_std_subseq_lt_iff π I hI,
      ← permCongr_std_subseq_lt_iff σ J hJ, heq]
  have hinjI : Function.Injective (fun k : Fin s₁ ↦ π (I'.orderEmbOfFin hI' k)) :=
    π.injective.comp (I'.orderEmbOfFin hI').injective
  have h1 := eq_std_of_lt_iff hinjI (permCongr_std_subseq_lt_iff π I' hI')
  have h2 := eq_std_of_lt_iff hinjI fun a b ↦
    (permCongr_std_subseq_lt_iff σ J' hJ' a b).trans (hrel a b).symm
  exact h1.trans h2.symm

lemma permLPat_le {m : ℕ} (π σ : Equiv.Perm (Fin m)) : permLPat π σ ≤ m :=
  csSup_le ⟨0, hasCommonPattern_zero π σ⟩ fun _ h ↦ hasCommonPattern_le h

lemma hasCommonPattern_permLPat {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    HasCommonPattern π σ (permLPat π σ) :=
  Nat.sSup_mem (s := { s : ℕ | HasCommonPattern π σ s })
    ⟨0, hasCommonPattern_zero π σ⟩ ⟨m, fun _ h ↦ hasCommonPattern_le h⟩

lemma le_permLPat_of_hasCommonPattern {m s : ℕ} {π σ : Equiv.Perm (Fin m)}
    (h : HasCommonPattern π σ s) : s ≤ permLPat π σ :=
  le_csSup ⟨m, fun _ hs ↦ hasCommonPattern_le hs⟩ h

lemma hasCommonPattern_iff_le_permLPat {m s : ℕ} {π σ : Equiv.Perm (Fin m)} :
    HasCommonPattern π σ s ↔ s ≤ permLPat π σ :=
  ⟨le_permLPat_of_hasCommonPattern,
    fun h ↦ hasCommonPattern_of_le h (hasCommonPattern_permLPat π σ)⟩

/-- Pattern distance $d_{\mathrm{P}}(\pi, \sigma) = m - \mathrm{LPat}(\pi, \sigma)$. -/
noncomputable def permPatternDist {m : ℕ} (π σ : Equiv.Perm (Fin m)) : ℕ :=
  m - permLPat π σ

lemma permPatternDist_def {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    permPatternDist π σ = m - permLPat π σ := rfl

private lemma permCongr_delPID_eq_std_subseq {m t : ℕ} (π : Equiv.Perm (Fin m))
    (I : Finset (Fin m)) (hI : I.card = t) :
    (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) =
      (finCongr (by rw [Finset.card_compl, Fintype.card_fin, hI] : Iᶜ.card = m - t)).permCongr
        (std (subseq π Iᶜ)) := by
  have hIc : Iᶜ.card = m - t := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hIc' : Iᶜ.card = m - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hinj : Function.Injective (fun k : Fin (m - t) ↦ π (Iᶜ.orderEmbOfFin hIc k)) :=
    π.injective.comp (Iᶜ.orderEmbOfFin hIc).injective
  have h1 : ∀ a b : Fin (m - t),
      (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) a <
        (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) b ↔
      π (Iᶜ.orderEmbOfFin hIc a) < π (Iᶜ.orderEmbOfFin hIc b) := by
    intro a b
    change delPID I π ((finCongr (congrArg (m - ·) hI)).symm a) <
      delPID I π ((finCongr (congrArg (m - ·) hI)).symm b) ↔ _
    rw [delPID_def, std_lt_iff_of_injective (delSID_injective I π.injective)]
    simp only [delSID_apply]
    have ha := orderEmbOfFin_cast Iᶜ hIc' hIc ((finCongr (congrArg (m - ·) hI)).symm a) a rfl
    have hb := orderEmbOfFin_cast Iᶜ hIc' hIc ((finCongr (congrArg (m - ·) hI)).symm b) b rfl
    rw [ha, hb]
  exact (eq_std_of_lt_iff hinj h1).trans
    (eq_std_of_lt_iff hinj (permCongr_std_subseq_lt_iff π Iᶜ hIc)).symm

lemma hasCommonPattern_iff_common_pidDescendantExact {m t : ℕ} (ht : t ≤ m)
    (π σ : Equiv.Perm (Fin m)) :
    HasCommonPattern π σ (m - t) ↔
      ∃ τ, τ ∈ pidDescendantsExact t π ∧ τ ∈ pidDescendantsExact t σ := by
  constructor
  · rintro ⟨I, J, hI, hJ, heq⟩
    have hIc : Iᶜ.card = t := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    have hJc : Jᶜ.card = t := by rw [Finset.card_compl, Fintype.card_fin, hJ]; omega
    have hcongr : ∀ (π₀ : Equiv.Perm (Fin m)) (A B : Finset (Fin m))
        (hA : A.card = m - t) (hB : B.card = m - t), A = B →
        (finCongr hA).permCongr (std (subseq π₀ A)) =
          (finCongr hB).permCongr (std (subseq π₀ B)) := by
      rintro _ _ _ _ _ rfl; rfl
    have hIstep : (finCongr (congrArg (m - ·) hIc)).permCongr (delPID Iᶜ π) =
        (finCongr hI).permCongr (std (subseq π I)) :=
      (permCongr_delPID_eq_std_subseq π Iᶜ hIc).trans (hcongr π Iᶜᶜ I _ hI (compl_compl I))
    have hJstep : (finCongr (congrArg (m - ·) hJc)).permCongr (delPID Jᶜ σ) =
        (finCongr hJ).permCongr (std (subseq σ J)) :=
      (permCongr_delPID_eq_std_subseq σ Jᶜ hJc).trans (hcongr σ Jᶜᶜ J _ hJ (compl_compl J))
    refine ⟨(finCongr hI).permCongr (std (subseq π I)), ?_, ?_⟩
    · exact mem_pidDescendantsExact_iff.mpr ⟨Iᶜ, hIc, hIstep⟩
    · rw [heq]
      exact mem_pidDescendantsExact_iff.mpr ⟨Jᶜ, hJc, hJstep⟩
  · rintro ⟨τ, hτπ, hτσ⟩
    rw [mem_pidDescendantsExact_iff] at hτπ hτσ
    obtain ⟨I, hI, rfl⟩ := hτπ
    obtain ⟨J, hJ, hEq⟩ := hτσ
    refine ⟨Iᶜ, Jᶜ, by rw [Finset.card_compl, Fintype.card_fin, hI],
      by rw [Finset.card_compl, Fintype.card_fin, hJ], ?_⟩
    rw [← permCongr_delPID_eq_std_subseq π I hI, ← permCongr_delPID_eq_std_subseq σ J hJ, hEq]

/-- Two permutations share a common exact-$t$ PID descendant iff $d_{\mathrm{P}}(\pi, \sigma) \le t$
(for $t \le m$). -/
theorem exists_common_pidDescendantExact_iff {m t : ℕ} (ht : t ≤ m) (π σ : Equiv.Perm (Fin m)) :
    (∃ τ, τ ∈ pidDescendantsExact t π ∧ τ ∈ pidDescendantsExact t σ) ↔
      permPatternDist π σ ≤ t := by
  rw [← hasCommonPattern_iff_common_pidDescendantExact ht, hasCommonPattern_iff_le_permLPat,
    permPatternDist_def]
  have := permLPat_le π σ
  omega

/-- Exact-$t$ reduction for PIDs: for $t \le m$, two permutations share a common up-to-$t$ PID
descendant iff they share a common exact-$t$ PID descendant. -/
theorem exists_common_pidDescendantLe_iff_exact {m t : ℕ} (ht : t ≤ m) (π σ : Equiv.Perm (Fin m)) :
    (∃ p, p ∈ pidDescendantsLe t π ∧ p ∈ pidDescendantsLe t σ) ↔
      ∃ τ, τ ∈ pidDescendantsExact t π ∧ τ ∈ pidDescendantsExact t σ := by
  have hrefl : ∀ {k : ℕ} (p : Equiv.Perm (Fin k)),
      (finCongr (rfl : k = k)).symm.permCongr p = p := fun _ ↦ by ext i; rfl
  constructor
  · rintro ⟨⟨k, τ⟩, hπ, hσ⟩
    rw [mem_pidDescendantsLe_iff] at hπ hσ
    obtain ⟨s₁, hs₁, hk₁, hτπ⟩ := hπ
    obtain ⟨s₂, hs₂, hk₂, hτσ⟩ := hσ
    have hs : s₁ = s₂ := by omega
    subst hs
    dsimp only at hk₁ hτπ hτσ
    subst hk₁
    rw [hrefl] at hτπ hτσ
    obtain ⟨r, hsr⟩ : ∃ r, s₁ + r = t := ⟨t - s₁, by omega⟩
    subst hsr
    have hrm : r ≤ m - s₁ := by omega
    obtain ⟨K, -, hK⟩ := Finset.exists_subset_card_eq
      (show r ≤ (Finset.univ : Finset (Fin (m - s₁))).card by simpa using hrm)
    let ρ : Equiv.Perm (Fin (m - s₁ - r)) :=
      (finCongr (congrArg (m - s₁ - ·) hK)).permCongr (delPID K τ)
    have hρ : ρ ∈ pidDescendantsExact r τ := mem_pidDescendantsExact_iff.mpr ⟨K, hK, rfl⟩
    exact ⟨_, delPID_compose hτπ hρ, delPID_compose hτσ hρ⟩
  · rintro ⟨τ, hπ, hσ⟩
    exact ⟨⟨m - t, τ⟩,
      mem_pidDescendantsLe_iff.mpr ⟨t, le_rfl, rfl, by rwa [hrefl]⟩,
      mem_pidDescendantsLe_iff.mpr ⟨t, le_rfl, rfl, by rwa [hrefl]⟩⟩

/-! ### 4. Concrete Example (`main_paper/notation.tex:65-71`) -/

/-- Example from Section 2.1: $\pi = (1, 3, 2)$ and $\sigma = (2, 3, 1)$ in $\mathcal{S}_3$ satisfy
$\mathrm{LPat}(\pi, \sigma) = 2$, $\mathrm{LCS}(\pi, \sigma) = 1$,
$d_{\mathrm{U}}(\pi, \sigma) = 2$, and $d_{\mathrm{P}}(\pi, \sigma) = 1$. -/
theorem example_notation_three :
    let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    permLPat π σ = 2 ∧ permLCS π σ = 1 ∧ permUlamDist π σ = 2 ∧ permPatternDist π σ = 1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hlcs : permLCS π σ = 1 := by
    rw [permLCS_def]
    have h1 : List.ofFn π = [0, 2, 1] := by decide
    have h2 : List.ofFn σ = [1, 2, 0] := by decide
    rw [h1, h2]
    simp
  have hpat2 : HasCommonPattern π σ 2 := by
    have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hord01 : ({0, 1} : Finset (Fin 3)).orderEmbOfFin hcard01 =
        Fin.castLEOrderEmb (by decide : 2 ≤ 3) :=
      (Finset.orderEmbOfFin_unique' hcard01 fun i ↦ by fin_cases i <;> decide).symm
    refine ⟨{0, 1}, {0, 1}, hcard01, hcard01, ?_⟩
    have h1 : (finCongr hcard01).permCongr (std (subseq π {0, 1})) = 1 := by
      have hinj : Function.Injective (fun k : Fin 2 ↦
          π (({0, 1} : Finset (Fin 3)).orderEmbOfFin hcard01 k)) :=
        π.injective.comp (Finset.orderEmbOfFin _ _).injective
      have hstd1 := eq_std_of_lt_iff hinj (permCongr_std_subseq_lt_iff π {0, 1} hcard01)
      have hstd2 : (1 : Equiv.Perm (Fin 2)) = std (fun k : Fin 2 ↦
          π (({0, 1} : Finset (Fin 3)).orderEmbOfFin hcard01 k)) := by
        apply eq_std_of_lt_iff hinj
        intro i j; rw [hord01]; fin_cases i <;> fin_cases j <;> decide
      exact hstd1.trans hstd2.symm
    have h2 : (finCongr hcard01).permCongr (std (subseq σ {0, 1})) = 1 := by
      have hinj : Function.Injective (fun k : Fin 2 ↦
          σ (({0, 1} : Finset (Fin 3)).orderEmbOfFin hcard01 k)) :=
        σ.injective.comp (Finset.orderEmbOfFin _ _).injective
      have hstd1 := eq_std_of_lt_iff hinj (permCongr_std_subseq_lt_iff σ {0, 1} hcard01)
      have hstd2 : (1 : Equiv.Perm (Fin 2)) = std (fun k : Fin 2 ↦
          σ (({0, 1} : Finset (Fin 3)).orderEmbOfFin hcard01 k)) := by
        apply eq_std_of_lt_iff hinj
        intro i j; rw [hord01]; fin_cases i <;> fin_cases j <;> decide
      exact hstd1.trans hstd2.symm
    rw [h1, h2]
  have hnot3 : ¬ HasCommonPattern π σ 3 := by
    rintro ⟨I, J, hI, hJ, heq⟩
    have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
    have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ)
    subst hIu hJu
    have hlt := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0 < p 2) heq
    have hord : ∀ h : (Finset.univ : Finset (Fin 3)).card = 3,
        (Finset.univ : Finset (Fin 3)).orderEmbOfFin h = (OrderIso.refl (Fin 3)).toOrderEmbedding :=
      fun h ↦ (Finset.orderEmbOfFin_unique' h fun _ ↦ Finset.mem_univ _).symm
    have hp : (finCongr hI).permCongr (std (subseq π Finset.univ)) 0 <
        (finCongr hI).permCongr (std (subseq π Finset.univ)) 2 := by
      rw [permCongr_std_subseq_lt_iff, hord hI]; decide
    have hq : ¬ ((finCongr hJ).permCongr (std (subseq σ Finset.univ)) 0 <
        (finCongr hJ).permCongr (std (subseq σ Finset.univ)) 2) := by
      rw [permCongr_std_subseq_lt_iff, hord hJ]; decide
    exact hq (hlt.mp hp)
  have hlpat : permLPat π σ = 2 := by
    have hge := le_permLPat_of_hasCommonPattern hpat2
    have hle := permLPat_le π σ
    by_contra hne
    have h3 : permLPat π σ = 3 := by omega
    have hpat := hasCommonPattern_permLPat π σ
    rw [h3] at hpat
    exact hnot3 hpat
  exact ⟨hlpat, hlcs, by rw [permUlamDist_def, hlcs], by rw [permPatternDist_def, hlpat]⟩

/-! ### 5. Parent Enumeration (`lem:parent-enumeration`) -/

/-- Exact-$t$ SID parents in $\mathcal{S}_{m+t}$ of an injective sequence
$x \in \mathcal{I}_{m+t,m}$. -/
def sidParents (m t : ℕ) (x : InjSeq (m + t) m) : Finset (Equiv.Perm (Fin (m + t))) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin (m + t)) ↦
    List.ofFn x.1 ∈ sidDescendantsExact t π

/-- Exact-$t$ PID parents in $\mathcal{S}_{m+t}$ of a permutation $\tau \in \mathcal{S}_m$. -/
def pidParents (m t : ℕ) (τ : Equiv.Perm (Fin m)) : Finset (Equiv.Perm (Fin (m + t))) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin (m + t)) ↦
    (finCongr (Nat.add_sub_cancel m t).symm).permCongr τ ∈ pidDescendantsExact t π

private def buildSIDParentFun {m t : ℕ} (x : InjSeq (m + t) m)
    (I : { S : Finset (Fin (m + t)) // S.card = t }) (ρ : Equiv.Perm (Fin t))
    (a : Fin (m + t)) : Fin (m + t) :=
  let V : Finset (Fin (m + t)) := (Finset.univ.image x.1)ᶜ
  have hV : V.card = t := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ x.2, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; omega
  have hIc : I.1ᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
  if ha : a ∈ I.1 then
    V.orderEmbOfFin hV (ρ ((I.1.orderIsoOfFin I.2).symm ⟨a, ha⟩))
  else
    x.1 ((I.1ᶜ.orderIsoOfFin hIc).symm ⟨a, Finset.mem_compl.mpr ha⟩)

private lemma buildSIDParentFun_injective {m t : ℕ} (x : InjSeq (m + t) m)
    (I : { S : Finset (Fin (m + t)) // S.card = t }) (ρ : Equiv.Perm (Fin t)) :
    Function.Injective (buildSIDParentFun x I ρ) := by
  let V : Finset (Fin (m + t)) := (Finset.univ.image x.1)ᶜ
  have hV : V.card = t := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ x.2, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; omega
  intro a b hab
  simp only [buildSIDParentFun] at hab
  split_ifs at hab with ha hb hb
  · have h1 := ρ.injective ((V.orderEmbOfFin hV).injective hab)
    have h2 := (I.1.orderIsoOfFin I.2).symm.injective h1
    exact congrArg Subtype.val h2
  · have hmemV : V.orderEmbOfFin hV (ρ ((I.1.orderIsoOfFin I.2).symm ⟨a, ha⟩)) ∈ V :=
      V.orderEmbOfFin_mem hV _
    rw [hab] at hmemV
    exact absurd (Finset.mem_image_of_mem x.1 (Finset.mem_univ _)) (Finset.mem_compl.mp hmemV)
  · have hmemV : V.orderEmbOfFin hV (ρ ((I.1.orderIsoOfFin I.2).symm ⟨b, hb⟩)) ∈ V :=
      V.orderEmbOfFin_mem hV _
    rw [← hab] at hmemV
    exact absurd (Finset.mem_image_of_mem x.1 (Finset.mem_univ _)) (Finset.mem_compl.mp hmemV)
  · have h1 := x.2 hab
    have h2 := (I.1ᶜ.orderIsoOfFin _).symm.injective h1
    exact congrArg Subtype.val h2

private noncomputable def buildSIDParent {m t : ℕ} (x : InjSeq (m + t) m)
    (I : { S : Finset (Fin (m + t)) // S.card = t }) (ρ : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin (m + t)) :=
  Equiv.ofBijective (buildSIDParentFun x I ρ)
    (Finite.injective_iff_bijective.mp (buildSIDParentFun_injective x I ρ))

private lemma buildSIDParent_apply_compl {m t : ℕ} (x : InjSeq (m + t) m)
    (I : { S : Finset (Fin (m + t)) // S.card = t }) (ρ : Equiv.Perm (Fin t)) (k : Fin m) :
    buildSIDParent x I ρ
        (I.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega) k) =
      x.1 k := by
  have hIc : I.1ᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
  have hnotmem : I.1ᶜ.orderEmbOfFin hIc k ∉ I.1 :=
    Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I.1ᶜ hIc k)
  change buildSIDParentFun x I ρ (I.1ᶜ.orderEmbOfFin hIc k) = x.1 k
  simp [buildSIDParentFun, hnotmem, orderIsoOfFin_symm_orderEmbOfFin]

private lemma buildSIDParent_apply_mem {m t : ℕ} (x : InjSeq (m + t) m)
    (I : { S : Finset (Fin (m + t)) // S.card = t }) (ρ : Equiv.Perm (Fin t)) (j : Fin t) :
    buildSIDParent x I ρ (I.1.orderEmbOfFin I.2 j) =
      (Finset.univ.image x.1)ᶜ.orderEmbOfFin
        (by rw [Finset.card_compl, Finset.card_image_of_injective _ x.2, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]; omega) (ρ j) := by
  have hmem : I.1.orderEmbOfFin I.2 j ∈ I.1 := Finset.orderEmbOfFin_mem I.1 I.2 j
  change buildSIDParentFun x I ρ (I.1.orderEmbOfFin I.2 j) = _
  simp [buildSIDParentFun, hmem, orderIsoOfFin_symm_orderEmbOfFin]

/-- **Parent Enumeration (Part 1: SID)** (`lem:parent-enumeration`):
every injective sequence $x \in \mathcal{I}_{m+t,m}$ has exactly $t! \binom{m+t}{t}$ exact-$t$ SID
parents in $\mathcal{S}_{m+t}$. -/
theorem card_sidParents (m t : ℕ) (x : InjSeq (m + t) m) :
    (sidParents m t x).card = t.factorial * (m + t).choose t := by
  let Dom := { S : Finset (Fin (m + t)) // S.card = t } × Equiv.Perm (Fin t)
  have hcardDom : Fintype.card Dom = t.factorial * (m + t).choose t := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, mul_comm]
    congr 1
    have hbij : Fintype.card { S : Finset (Fin (m + t)) // S.card = t } =
        (Finset.powersetCard t (Finset.univ : Finset (Fin (m + t)))).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
          invFun := fun ⟨S, hS⟩ ↦ ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcardDom, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (p : Dom) _ ↦ buildSIDParent x p.1 p.2) ?_ ?_ ?_
  · intro ⟨I, ρ⟩ _
    simp only [sidParents, Finset.mem_filter, Finset.mem_univ, true_and]
    refine mem_sidDescendantsExact_iff.mpr ⟨I.1, I.2, ?_⟩
    have hIc : I.1ᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
    have hIc' : I.1ᶜ.card = m + t - I.1.card := by rw [Finset.card_compl, Fintype.card_fin]
    refine List.ext_getElem (by simp [I.2]) fun k hk₁ hk₂ ↦ ?_
    simp only [delSIDList, List.getElem_ofFn, delSID_apply]
    have hcast := orderEmbOfFin_cast I.1ᶜ hIc' hIc ⟨k, by simpa [delSIDList] using hk₁⟩
      ⟨k, by simpa using hk₂⟩ rfl
    rw [hcast, buildSIDParent_apply_compl]
  · intro ⟨I₁, ρ₁⟩ _ ⟨I₂, ρ₂⟩ _ heq
    have hIeq : I₁ = I₂ := by
      apply Subtype.ext
      ext a
      have hiff : ∀ (I : { S : Finset (Fin (m + t)) // S.card = t }) (ρ : Equiv.Perm (Fin t)),
          a ∈ I.1 ↔ buildSIDParent x I ρ a ∈ (Finset.univ.image x.1)ᶜ := by
        intro I ρ
        constructor
        · intro ha
          rw [← orderEmbOfFin_symm_val I.1 I.2 a ha, buildSIDParent_apply_mem]
          exact Finset.orderEmbOfFin_mem _ _ _
        · intro hmem
          by_contra hnot
          have hIc : I.1ᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
          rw [← orderEmbOfFin_symm_val I.1ᶜ hIc a (Finset.mem_compl.mpr hnot),
            buildSIDParent_apply_compl] at hmem
          exact (Finset.mem_compl.mp hmem) (Finset.mem_image_of_mem x.1 (Finset.mem_univ _))
      rw [hiff I₁ ρ₁, hiff I₂ ρ₂, heq]
    subst hIeq
    congr 1
    ext j
    have hval := congrArg (fun π : Equiv.Perm (Fin (m + t)) ↦ π (I₁.1.orderEmbOfFin I₁.2 j)) heq
    rw [buildSIDParent_apply_mem, buildSIDParent_apply_mem] at hval
    exact congrArg Fin.val ((Finset.orderEmbOfFin _ _).injective hval)
  · intro π hπ
    simp only [sidParents, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨I, hI, hdel⟩ := mem_sidDescendantsExact_iff.mp hπ
    let V : Finset (Fin (m + t)) := (Finset.univ.image x.1)ᶜ
    have hV : V.card = t := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ x.2, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega
    have hIc : Iᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    have hIc' : Iᶜ.card = m + t - I.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hπIc : ∀ k : Fin m, π (Iᶜ.orderEmbOfFin hIc k) = x.1 k := by
      intro k
      have hk := congrArg (fun l : List (Fin (m + t)) ↦ l[k.val]?) hdel
      have h1 : (delSIDList I π)[k.val]? =
          some (π (Iᶜ.orderEmbOfFin hIc' ⟨k.val, by omega⟩)) := by
        simp [delSIDList, show k.val < m + t - I.card by omega]
      have h2 : (List.ofFn x.1)[k.val]? = some (x.1 k) := by simp
      rw [h1, h2] at hk
      have hcast := orderEmbOfFin_cast Iᶜ hIc' hIc ⟨k.val, by omega⟩ k rfl
      rw [← hcast]
      exact Option.some.inj hk
    have hmapsV : ∀ j : Fin t, π (I.orderEmbOfFin hI j) ∈ V := by
      intro j
      rw [Finset.mem_compl, Finset.mem_image]
      rintro ⟨k, _, hk⟩
      have hpos := π.injective (hk.symm.trans (hπIc k).symm)
      exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc k))
        (hpos ▸ Finset.orderEmbOfFin_mem I hI j)
    let f : Fin t → Fin t := fun j ↦
      (V.orderIsoOfFin hV).symm ⟨π (I.orderEmbOfFin hI j), hmapsV j⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      have h1 := congrArg (fun a : Fin t ↦ ((V.orderIsoOfFin hV) a).val) h
      simp only [f, OrderIso.apply_symm_apply] at h1
      exact (I.orderEmbOfFin hI).injective (π.injective h1)
    let ρ : Equiv.Perm (Fin t) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨(⟨I, hI⟩, ρ), Finset.mem_univ _, ?_⟩
    ext a
    by_cases ha : a ∈ I
    · rw [← orderEmbOfFin_symm_val I hI a ha, buildSIDParent_apply_mem]
      exact congrArg Fin.val (orderEmbOfFin_symm_val V hV _ (hmapsV _))
    · have ha' : a ∈ Iᶜ := Finset.mem_compl.mpr ha
      rw [← orderEmbOfFin_symm_val Iᶜ hIc a ha', buildSIDParent_apply_compl, hπIc]

/-- **Parent Enumeration (Part 2: PID)** (`lem:parent-enumeration`):
every permutation $\tau \in \mathcal{S}_m$ has at most $t! \binom{m+t}{t}^2$ exact-$t$ PID parents
in $\mathcal{S}_{m+t}$. -/
theorem card_pidParents_le (m t : ℕ) (τ : Equiv.Perm (Fin m)) :
    (pidParents m t τ).card ≤ t.factorial * ((m + t).choose t) ^ 2 := by
  let vals : Finset (Finset (Fin (m + t))) :=
    Finset.powersetCard m (Finset.univ : Finset (Fin (m + t)))
  have hsub : pidParents m t τ ⊆
      vals.attach.biUnion fun ⟨V, hV⟩ ↦
        sidParents m t ⟨fun k ↦ V.orderEmbOfFin (Finset.mem_powersetCard.mp hV).2 (τ k),
          (V.orderEmbOfFin _).injective.comp τ.injective⟩ := by
    intro π hπ
    simp only [pidParents, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨I, hI, hdel⟩ := mem_pidDescendantsExact_iff.mp hπ
    have hIc : Iᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    have hIc' : Iᶜ.card = m + t - I.card := by rw [Finset.card_compl, Fintype.card_fin]
    let V : Finset (Fin (m + t)) := Iᶜ.image π
    have hVcard : V.card = m := by rw [Finset.card_image_of_injective _ π.injective, hIc]
    have hVmem : V ∈ vals := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V, hVcard⟩
    refine Finset.mem_biUnion.mpr ⟨⟨V, hVmem⟩, Finset.mem_attach _ _, ?_⟩
    simp only [sidParents, Finset.mem_filter, Finset.mem_univ, true_and]
    refine mem_sidDescendantsExact_iff.mpr ⟨I, hI, ?_⟩
    have hord_eq : ∀ k : Fin m,
        π (Iᶜ.orderEmbOfFin hIc k) = V.orderEmbOfFin hVcard (τ k) := by
      let g : Fin m → Fin m := fun k ↦
        (V.orderIsoOfFin hVcard).symm
          ⟨π (Iᶜ.orderEmbOfFin hIc k),
            Finset.mem_image_of_mem π (Finset.orderEmbOfFin_mem Iᶜ hIc k)⟩
      have hg_inj : Function.Injective g := by
        intro a b h
        have h1 := congrArg (fun r ↦ ((V.orderIsoOfFin hVcard) r).val) h
        simp only [g, OrderIso.apply_symm_apply] at h1
        exact (Iᶜ.orderEmbOfFin hIc).injective (π.injective h1)
      let σ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hσ_eq : σ = τ := by
        have hlt_σ : ∀ a b : Fin m,
            σ a < σ b ↔ π (Iᶜ.orderEmbOfFin hIc a) < π (Iᶜ.orderEmbOfFin hIc b) := by
          intro a b
          change g a < g b ↔ _
          rw [← (V.orderIsoOfFin hVcard).lt_iff_lt]
          simp [g]
        have hlt_τ : ∀ a b : Fin m,
            τ a < τ b ↔ π (Iᶜ.orderEmbOfFin hIc a) < π (Iᶜ.orderEmbOfFin hIc b) := by
          intro a b
          have hτeq : τ = (finCongr (Nat.add_sub_cancel m t)).permCongr
              ((finCongr (congrArg (m + t - ·) hI)).permCongr (delPID I π)) := by
            rw [hdel]; ext k; simp
          rw [hτeq]
          change delPID I π ((finCongr (congrArg (m + t - ·) hI)).symm
              ((finCongr (Nat.add_sub_cancel m t)).symm a)) <
            delPID I π ((finCongr (congrArg (m + t - ·) hI)).symm
              ((finCongr (Nat.add_sub_cancel m t)).symm b)) ↔ _
          rw [delPID_def, std_lt_iff_of_injective (delSID_injective I π.injective)]
          simp only [delSID_apply]
          have ha := orderEmbOfFin_cast Iᶜ hIc' hIc
            ((finCongr (congrArg (m + t - ·) hI)).symm
              ((finCongr (Nat.add_sub_cancel m t)).symm a)) a rfl
          have hb := orderEmbOfFin_cast Iᶜ hIc' hIc
            ((finCongr (congrArg (m + t - ·) hI)).symm
              ((finCongr (Nat.add_sub_cancel m t)).symm b)) b rfl
          rw [ha, hb]
        have hinj : Function.Injective (fun k : Fin m ↦ π (Iᶜ.orderEmbOfFin hIc k)) :=
          π.injective.comp (Iᶜ.orderEmbOfFin hIc).injective
        exact (eq_std_of_lt_iff hinj hlt_σ).trans (eq_std_of_lt_iff hinj hlt_τ).symm
      intro k
      have h1 : σ k = τ k := congrArg (fun p : Equiv.Perm (Fin m) ↦ p k) hσ_eq
      rw [← h1]
      exact (orderEmbOfFin_symm_val V hVcard _ _).symm
    refine List.ext_getElem (by simp [hI]) fun k hk₁ hk₂ ↦ ?_
    simp only [delSIDList, List.getElem_ofFn, delSID_apply]
    have hcast := orderEmbOfFin_cast Iᶜ hIc' hIc
      ⟨k, by simpa [delSIDList] using hk₁⟩ ⟨k, by simpa using hk₂⟩ rfl
    rw [hcast]
    exact hord_eq ⟨k, by simpa using hk₂⟩
  calc
    (pidParents m t τ).card
        ≤ (vals.attach.biUnion fun ⟨V, hV⟩ ↦
            sidParents m t ⟨fun k ↦ V.orderEmbOfFin (Finset.mem_powersetCard.mp hV).2 (τ k),
              (V.orderEmbOfFin _).injective.comp τ.injective⟩).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ vals.attach,
          (sidParents m t ⟨fun k ↦ x.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2).2 (τ k),
            (x.1.orderEmbOfFin _).injective.comp τ.injective⟩).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ vals.attach, (t.factorial * (m + t).choose t) :=
          Finset.sum_congr rfl fun x _ ↦ card_sidParents m t _
    _ = vals.card * (t.factorial * (m + t).choose t) := by
          rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    _ = (m + t).choose m * (t.factorial * (m + t).choose t) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = t.factorial * ((m + t).choose t) ^ 2 := by
          rw [Nat.choose_symm_add]; ring

/-! ### 6. Permutation Codes, Confusability Graphs, and Full-Systematic Encoders -/

/-- A code $\mathcal{C} \subseteq \mathcal{S}_m$ corrects up to $t$ SIDs if distinct codewords have
disjoint up-to-$t$ SID descendant sets. -/
def IsSIDCode {m : ℕ} (t : ℕ) (C : Finset (Equiv.Perm (Fin m))) : Prop :=
  (C : Set (Equiv.Perm (Fin m))).Pairwise fun π σ ↦
    Disjoint (sidDescendantsLe t π) (sidDescendantsLe t σ)

lemma isSIDCode_iff {m : ℕ} {t : ℕ} {C : Finset (Equiv.Perm (Fin m))} :
    IsSIDCode t C ↔ ∀ π ∈ C, ∀ σ ∈ C, π ≠ σ →
      Disjoint (sidDescendantsLe t π) (sidDescendantsLe t σ) := Iff.rfl

/-- A code $\mathcal{C} \subseteq \mathcal{S}_m$ corrects up to $t$ PIDs if distinct codewords have
disjoint up-to-$t$ PID descendant sets. -/
def IsPIDCode {m : ℕ} (t : ℕ) (C : Finset (Equiv.Perm (Fin m))) : Prop :=
  (C : Set (Equiv.Perm (Fin m))).Pairwise fun π σ ↦
    Disjoint (pidDescendantsLe t π) (pidDescendantsLe t σ)

lemma isPIDCode_iff {m : ℕ} {t : ℕ} {C : Finset (Equiv.Perm (Fin m))} :
    IsPIDCode t C ↔ ∀ π ∈ C, ∀ σ ∈ C, π ≠ σ →
      Disjoint (pidDescendantsLe t π) (pidDescendantsLe t σ) := Iff.rfl

/-- Exact-$t$ SID confusability graph $G_{m,t}^{\mathrm{SID}}$ on $\mathcal{S}_m$. -/
def sidConfusabilityGraph (m t : ℕ) : SimpleGraph (Equiv.Perm (Fin m)) where
  Adj π σ := π ≠ σ ∧ ¬ Disjoint (sidDescendantsExact t π) (sidDescendantsExact t σ)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelSIDConfusability (m t : ℕ) :
    DecidableRel (sidConfusabilityGraph m t).Adj := fun π σ ↦ by
  unfold sidConfusabilityGraph; infer_instance

/-- Exact-$t$ PID confusability graph $G_{m,t}^{\mathrm{PID}}$ on $\mathcal{S}_m$. -/
def pidConfusabilityGraph (m t : ℕ) : SimpleGraph (Equiv.Perm (Fin m)) where
  Adj π σ := π ≠ σ ∧ ¬ Disjoint (pidDescendantsExact t π) (pidDescendantsExact t σ)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelPIDConfusability (m t : ℕ) :
    DecidableRel (pidConfusabilityGraph m t).Adj := fun π σ ↦ by
  unfold pidConfusabilityGraph; infer_instance

/-- For $t \le m$, up-to-$t$ SID-correcting codes are precisely independent sets in
$G_{m,t}^{\mathrm{SID}}$. -/
theorem isSIDCode_iff_isIndepSet {m t : ℕ} (ht : t ≤ m) (C : Finset (Equiv.Perm (Fin m))) :
    IsSIDCode t C ↔ (sidConfusabilityGraph m t).IsIndepSet (C : Set (Equiv.Perm (Fin m))) := by
  simp only [IsSIDCode, SimpleGraph.IsIndepSet, Set.Pairwise, sidConfusabilityGraph,
    Finset.not_disjoint_iff]
  refine forall₅_congr fun π _ σ _ hne ↦ ?_
  rw [Finset.disjoint_iff_ne]
  constructor
  · rintro h ⟨_, y, hyπ, hyσ⟩
    obtain ⟨z, hzπ, hzσ⟩ := (exists_common_sidDescendantLe_iff_exact ht π σ).mpr ⟨y, hyπ, hyσ⟩
    exact h z hzπ z hzσ rfl
  · intro h y hyπ z hzσ hyz
    subst hyz
    obtain ⟨w, hwπ, hwσ⟩ := (exists_common_sidDescendantLe_iff_exact ht π σ).mp ⟨y, hyπ, hzσ⟩
    exact h ⟨hne, w, hwπ, hwσ⟩

/-- For $t \le m$, up-to-$t$ PID-correcting codes are precisely independent sets in
$G_{m,t}^{\mathrm{PID}}$. -/
theorem isPIDCode_iff_isIndepSet {m t : ℕ} (ht : t ≤ m) (C : Finset (Equiv.Perm (Fin m))) :
    IsPIDCode t C ↔ (pidConfusabilityGraph m t).IsIndepSet (C : Set (Equiv.Perm (Fin m))) := by
  simp only [IsPIDCode, SimpleGraph.IsIndepSet, Set.Pairwise, pidConfusabilityGraph,
    Finset.not_disjoint_iff]
  refine forall₅_congr fun π _ σ _ hne ↦ ?_
  rw [Finset.disjoint_iff_ne]
  constructor
  · rintro h ⟨_, τ, hτπ, hτσ⟩
    obtain ⟨p, hpπ, hpσ⟩ := (exists_common_pidDescendantLe_iff_exact ht π σ).mpr ⟨τ, hτπ, hτσ⟩
    exact h p hpπ p hpσ rfl
  · intro h p hpπ q hqσ hpq
    subst hpq
    obtain ⟨τ, hτπ, hτσ⟩ := (exists_common_pidDescendantLe_iff_exact ht π σ).mp ⟨p, hpπ, hqσ⟩
    exact h ⟨hne, τ, hτπ, hτσ⟩

/-- Every common SID descendant becomes a common PID descendant after standardization, so
$E(G_{m,t}^{\mathrm{SID}}) \subseteq E(G_{m,t}^{\mathrm{PID}})$. -/
theorem sidConfusabilityGraph_le_pidConfusabilityGraph (m t : ℕ) :
    sidConfusabilityGraph m t ≤ pidConfusabilityGraph m t := by
  intro π σ ⟨hne, hnd⟩
  refine ⟨hne, ?_⟩
  rw [Finset.not_disjoint_iff] at hnd ⊢
  obtain ⟨y, hyπ, hyσ⟩ := hnd
  rw [mem_sidDescendantsExact_iff] at hyπ hyσ
  obtain ⟨I, hI, rfl⟩ := hyπ
  obtain ⟨J, hJ, hEq⟩ := hyσ
  refine ⟨(finCongr (congrArg (m - ·) hI)).permCongr (delPID I π),
    mem_pidDescendantsExact_iff.mpr ⟨I, hI, rfl⟩,
    mem_pidDescendantsExact_iff.mpr ⟨J, hJ, ?_⟩⟩
  have hfun : ∀ k : Fin (m - t),
      delSID J σ ((finCongr (congrArg (m - ·) hJ)).symm k) =
      delSID I π ((finCongr (congrArg (m - ·) hI)).symm k) := by
    intro k
    have hk := congrArg (fun l : List (Fin m) ↦ l[k.val]?) hEq
    simp only [delSIDList, List.getElem?_ofFn, show k.val < m - J.card by omega,
      show k.val < m - I.card by omega, ↓reduceDIte] at hk
    exact Option.some.inj hk
  have hinj : Function.Injective (fun k : Fin (m - t) ↦
      delSID I π ((finCongr (congrArg (m - ·) hI)).symm k)) :=
    (delSID_injective I π.injective).comp (finCongr _).symm.injective
  have hlt1 : ∀ a b : Fin (m - t),
      (finCongr (congrArg (m - ·) hJ)).permCongr (delPID J σ) a <
        (finCongr (congrArg (m - ·) hJ)).permCongr (delPID J σ) b ↔
      delSID I π ((finCongr (congrArg (m - ·) hI)).symm a) <
        delSID I π ((finCongr (congrArg (m - ·) hI)).symm b) := by
    intro a b
    change delPID J σ ((finCongr (congrArg (m - ·) hJ)).symm a) <
      delPID J σ ((finCongr (congrArg (m - ·) hJ)).symm b) ↔ _
    rw [delPID_def, std_lt_iff_of_injective (delSID_injective J σ.injective), hfun a, hfun b]
  have hlt2 : ∀ a b : Fin (m - t),
      (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) a <
        (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) b ↔
      delSID I π ((finCongr (congrArg (m - ·) hI)).symm a) <
        delSID I π ((finCongr (congrArg (m - ·) hI)).symm b) := by
    intro a b
    change delPID I π ((finCongr (congrArg (m - ·) hI)).symm a) <
      delPID I π ((finCongr (congrArg (m - ·) hI)).symm b) ↔ _
    rw [delPID_def, std_lt_iff_of_injective (delSID_injective I π.injective)]
  exact (eq_std_of_lt_iff hinj hlt1).trans (eq_std_of_lt_iff hinj hlt2).symm

/-- Maximum cardinality $M_{\mathrm{SID}}(m, t) = \alpha(G_{m,t}^{\mathrm{SID}})$ of a
$t$-SID-correcting permutation code in $\mathcal{S}_m$. -/
noncomputable def maxSIDCodeSize (m t : ℕ) : ℕ :=
  (sidConfusabilityGraph m t).indepNum

/-- Maximum cardinality $M_{\mathrm{PID}}(m, t) = \alpha(G_{m,t}^{\mathrm{PID}})$ of a
$t$-PID-correcting permutation code in $\mathcal{S}_m$. -/
noncomputable def maxPIDCodeSize (m t : ℕ) : ℕ :=
  (pidConfusabilityGraph m t).indepNum

lemma isSIDCode_card_le_maxSIDCodeSize {m t : ℕ} (ht : t ≤ m) {C : Finset (Equiv.Perm (Fin m))}
    (hC : IsSIDCode t C) : C.card ≤ maxSIDCodeSize m t :=
  ((isSIDCode_iff_isIndepSet ht C).mp hC).card_le_indepNum

lemma isPIDCode_card_le_maxPIDCodeSize {m t : ℕ} (ht : t ≤ m) {C : Finset (Equiv.Perm (Fin m))}
    (hC : IsPIDCode t C) : C.card ≤ maxPIDCodeSize m t :=
  ((isPIDCode_iff_isIndepSet ht C).mp hC).card_le_indepNum

lemma maxPIDCodeSize_le_maxSIDCodeSize (m t : ℕ) : maxPIDCodeSize m t ≤ maxSIDCodeSize m t := by
  obtain ⟨I, hI⟩ := (pidConfusabilityGraph m t).exists_isNIndepSet_indepNum
  have hI' : (sidConfusabilityGraph m t).IsIndepSet (I : Set (Equiv.Perm (Fin m))) :=
    fun a ha b hb hne hadj ↦
      hI.1 ha hb hne (sidConfusabilityGraph_le_pidConfusabilityGraph m t hadj)
  rw [maxPIDCodeSize, ← hI.2]
  exact hI'.card_le_indepNum

/-- Code redundancy $\mathrm{red}(\mathcal{C}) = \log_2(m! / |\mathcal{C}|)$ (base 2). -/
noncomputable def codeRedundancy (m : ℕ) (C : Finset (Equiv.Perm (Fin m))) : ℝ :=
  Real.logb 2 ((m.factorial : ℝ) / (C.card : ℝ))

lemma codeRedundancy_def (m : ℕ) (C : Finset (Equiv.Perm (Fin m))) :
    codeRedundancy m C = Real.logb 2 ((m.factorial : ℝ) / (C.card : ℝ)) := rfl

/-- **Full-Systematic Encoder** (`def:full-systematic`): an injective map
$\mathrm{Enc} : \mathcal{S}_n \to \mathcal{S}_{n+r}$ whose restriction to data symbols $[n]$
recovers the message permutation $\mu$ identically. -/
def IsFullSystematic {n r : ℕ} (enc : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + r))) : Prop :=
  Function.Injective enc ∧
    ∀ μ : Equiv.Perm (Fin n),
      filterSeq (enc μ) (fun a : Fin (n + r) ↦ a.val < n) =
        (List.ofFn μ).map (Fin.castAdd r)

lemma isFullSystematic_of_filterSeq {n r : ℕ}
    {enc : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + r))}
    (h : ∀ μ : Equiv.Perm (Fin n),
      filterSeq (enc μ) (fun a : Fin (n + r) ↦ a.val < n) =
        (List.ofFn μ).map (Fin.castAdd r)) : IsFullSystematic enc := by
  refine ⟨fun μ₁ μ₂ heq ↦ ?_, h⟩
  have hmap : (List.ofFn μ₁).map (Fin.castAdd r) = (List.ofFn μ₂).map (Fin.castAdd r) := by
    rw [← h μ₁, ← h μ₂, heq]
  have hlist : List.ofFn μ₁ = List.ofFn μ₂ :=
    List.map_injective_iff.mpr (Fin.castAdd_injective n r) hmap
  ext i
  have hi := congrArg (fun l : List (Fin n) ↦ l[i.val]?) hlist
  have hfin : μ₁ i = μ₂ i := by simpa using hi
  exact congrArg Fin.val hfin

/-- Redundancy of a full-systematic encoder with `n` message symbols and `r` redundancy markers:
$\mathrm{red}(\mathrm{Enc}_n) = \log_2\bigl((n+r)!/n!\bigr)$. -/
noncomputable def encoderRedundancy (n r : ℕ) : ℝ :=
  Real.logb 2 (((n + r).factorial : ℝ) / (n.factorial : ℝ))

lemma encoderRedundancy_def (n r : ℕ) :
    encoderRedundancy n r = Real.logb 2 (((n + r).factorial : ℝ) / (n.factorial : ℝ)) := rfl

/-- Exact redundancy of the image codebook of any injective encoder `enc : S_n → S_{n+r}`. -/
theorem codeRedundancy_image_eq_encoderRedundancy {n r : ℕ}
    {enc : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + r))} (hinj : Function.Injective enc) :
    codeRedundancy (n + r) (Finset.univ.image enc) = encoderRedundancy n r := by
  rw [codeRedundancy_def, encoderRedundancy_def, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Exact sum decomposition (`def:full-systematic`):
$\mathrm{red}(\mathrm{Enc}_n) = \sum_{j=1}^r \log_2(n + j)$. -/
theorem encoderRedundancy_eq_sum (n r : ℕ) :
    encoderRedundancy n r = ∑ j ∈ Finset.range r, Real.logb 2 ((n + j + 1 : ℕ) : ℝ) := by
  induction r with
  | zero =>
    rw [encoderRedundancy_def, Nat.add_zero, div_self (by positivity), Real.logb_one,
      Finset.sum_range_zero]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, encoderRedundancy_def, encoderRedundancy_def]
    have hfac : (((n + (r + 1)).factorial : ℝ) / (n.factorial : ℝ)) =
        (((n + r).factorial : ℝ) / (n.factorial : ℝ)) * ((n + r + 1 : ℕ) : ℝ) := by
      have : (n + (r + 1)).factorial = (n + r + 1) * (n + r).factorial := by
        rw [← Nat.add_assoc, Nat.factorial_succ]
      rw [this]; push_cast; ring
    rw [hfac, Real.logb_mul (by positivity) (by positivity)]

/-- Sharp non-asymptotic bounds showing $\mathrm{red}(\mathrm{Enc}_n) = r \log_2 n + O_r(1)$
for all $n \ge 1$. -/
theorem encoderRedundancy_bounds {n r : ℕ} (hn : 1 ≤ n) :
    (r : ℝ) * Real.logb 2 (n : ℝ) ≤ encoderRedundancy n r ∧
      encoderRedundancy n r ≤
        (r : ℝ) * Real.logb 2 (n : ℝ) + ∑ j ∈ Finset.range r, Real.logb 2 ((j + 2 : ℕ) : ℝ) := by
  rw [encoderRedundancy_eq_sum]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  constructor
  · calc
      (r : ℝ) * Real.logb 2 (n : ℝ)
          = ∑ _j ∈ Finset.range r, Real.logb 2 (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range r, Real.logb 2 ((n + j + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ Real.logb_le_logb_of_le one_lt_two hn_pos ?_
            exact_mod_cast (show n ≤ n + j + 1 by omega)
  · calc
      ∑ j ∈ Finset.range r, Real.logb 2 ((n + j + 1 : ℕ) : ℝ)
          ≤ ∑ j ∈ Finset.range r, Real.logb 2 ((n : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j _ ↦ Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
            have hle : n + j + 1 ≤ n * (j + 2) := by nlinarith
            exact_mod_cast hle
      _ = ∑ j ∈ Finset.range r, (Real.logb 2 (n : ℝ) + Real.logb 2 ((j + 2 : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun j _ ↦ Real.logb_mul hn_pos.ne' (by positivity)
      _ = (r : ℝ) * Real.logb 2 (n : ℝ) +
            ∑ j ∈ Finset.range r, Real.logb 2 ((j + 2 : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Papers.arxiv_2609_37578
