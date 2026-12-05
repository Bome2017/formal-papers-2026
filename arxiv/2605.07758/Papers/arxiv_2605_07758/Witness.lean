module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Kevin Batz, Alexandra
   Silva, "SMT-Based Active Learning of Weighted Automata", arXiv:2605.07758,
   https://arxiv.org/abs/2605.07758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07758.Automata

/-!
# `O`-Correct WFAs and `O`-Witnesses

This module formalizes `O`-correctness (Section 3.1, lines 527–532), `O`-witnesses
(`def:wit`, Section 4.2, lines 765–795), the WFA–Witness correspondence (`thm:wfa_wit_corr`,
lines 802–827), and the existence equivalence (`cor:wfa_exists`, lines 831–840) from
Ferreira, Batz, and Silva, "SMT-Based Active Learning of Weighted Automata" (`arXiv:2605.07758`).

All definitions and theorems hold over an arbitrary semiring `[Semiring S]` and arbitrary
(possibly infinite) nonempty observation set `O : Set (List α)`.
-/

public section

namespace Papers.arxiv_2605_07758

universe u v w

/-! ### `O`-Correctness (Section 3.1, lines 527–532) -/

/-- A WFA `𝒜` is `O`-correct for a weighted language `ℒ` if `⟦𝒜⟧(w) = ℒ(w)` for all `w ∈ O`
(Section 3.1, Definition `O`-Correctness). -/
def IsOCorrect {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (L : List α → S) (O : Set (List α)) (A : WFA S α Q) : Prop :=
  ∀ w ∈ O, A.semantics w = L w

/-- Characterization of `IsOCorrect`. -/
theorem isOCorrect_iff {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    {L : List α → S} {O : Set (List α)} {A : WFA S α Q} :
    IsOCorrect L O A ↔ ∀ w ∈ O, A.semantics w = L w := by rfl

/-- Applying `IsOCorrect` to an observed word `w ∈ O`. -/
theorem IsOCorrect.apply {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    {L : List α → S} {O : Set (List α)} {A : WFA S α Q}
    (h : IsOCorrect L O A) {w : List α} (hw : w ∈ O) :
    A.semantics w = L w :=
  h w hw

/-- Any WFA recognizing `ℒ` is `O`-correct for every observation set `O`. -/
theorem isOCorrect_of_semantics_eq {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    {L : List α → S} {A : WFA S α Q} (hA : A.semantics = L) (O : Set (List α)) :
    IsOCorrect L O A :=
  fun w _ ↦ congrFun hA w

/-- `O`-correctness is antitone in the observation set `O`. -/
theorem IsOCorrect.mono {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    {L : List α → S} {O₁ O₂ : Set (List α)} {A : WFA S α Q}
    (hsub : O₁ ⊆ O₂) (h : IsOCorrect L O₂ A) : IsOCorrect L O₁ A :=
  fun w hw ↦ h w (hsub hw)

/-- Reindexing states along a bijection preserves `O`-correctness. -/
theorem IsOCorrect.reindex {S : Type u} {α : Type v} {Q Q' : Type*}
    [Semiring S] [Fintype Q] [Fintype Q'] {L : List α → S} {O : Set (List α)}
    {A : WFA S α Q} (h : IsOCorrect L O A) (e : Q ≃ Q') :
    IsOCorrect L O (A.reindex e) := by
  intro w hw
  rw [WFA.reindex_semantics]
  exact h w hw

/-! ### `O`-Witnesses (Section 4.2, `def:wit`, lines 765–795) -/

/-- An `n`-dimensional `O`-witness `𝒲 = ⟨ℱ, ι, δ⟩` of a weighted language `ℒ` for a
(possibly infinite) observation set `O ⊆ α*` (Definition `def:wit`, lines 765–795). -/
@[ext]
structure OWitness {S : Type u} {α : Type v} [Semiring S]
    (L : List α → S) (O : Set (List α)) (n : ℕ) where
  /-- Indexed family of `O`-generators `ℱ = (f_i)_{i=1}^n` with type `suffixes(O) → S`. -/
  gen : Fin n → { w : List α // w ∈ suffixesSet O } → S
  /-- Initial weight row vector `ι ∈ 𝒲_S(1 × ℱ)`. -/
  init : Matrix Unit (Fin n) S
  /-- Transition matrices `δ^a ∈ 𝒲_S(ℱ × ℱ)` indexed by `a ∈ α`. -/
  trans : α → Matrix (Fin n) (Fin n) S
  /-- Stabilization (`def:wit:stab`): `δ` stabilizes `ℱ` for `O`. -/
  stabilizes :
    ∀ (i : Fin n) (a : α) (w : List α) (h : a :: w ∈ suffixesSet O),
      gen i ⟨a :: w, h⟩ = ∑ j : Fin n, trans a i j * gen j ⟨w, tail_mem_suffixesSet h⟩
  /-- Spanning (`def:wit:span`): `ι` spans `ℒ` in `ℱ` for `O`. -/
  spans :
    ∀ (w : List α) (h : w ∈ O),
      L w = ∑ i : Fin n, init () i * gen i ⟨w, subset_suffixesSet O h⟩

namespace OWitness

/-! ### WFA–Witness Correspondence (`thm:wfa_wit_corr`, lines 802–827) -/

/-- Construct the `n`-state WFA `𝒜_𝒲 = ⟨Fin n, ι, δ, λ⟩` with `λ(i) = f_i(ε)` from an
`n`-dimensional `O`-witness `𝒲` for a nonempty observation set `O` (`thm:wfa_wit_corr1`). -/
def toWFA {S : Type u} {α : Type v} [Semiring S] {L : List α → S} {O : Set (List α)} {n : ℕ}
    (W : OWitness L O n) (hO : O.Nonempty) : WFA S α (Fin n) where
  init := W.init
  trans := W.trans
  final := Matrix.of fun i _ ↦ W.gen i ⟨[], nil_mem_suffixesSet hO⟩

@[simp]
theorem toWFA_init {S : Type u} {α : Type v} [Semiring S] {L : List α → S}
    {O : Set (List α)} {n : ℕ} (W : OWitness L O n) (hO : O.Nonempty) :
    (W.toWFA hO).init = W.init := by rfl

@[simp]
theorem toWFA_trans {S : Type u} {α : Type v} [Semiring S] {L : List α → S}
    {O : Set (List α)} {n : ℕ} (W : OWitness L O n) (hO : O.Nonempty) :
    (W.toWFA hO).trans = W.trans := by rfl

@[simp]
theorem toWFA_final {S : Type u} {α : Type v} [Semiring S] {L : List α → S}
    {O : Set (List α)} {n : ℕ} (W : OWitness L O n) (hO : O.Nonempty) (i : Fin n) (u : Unit) :
    (W.toWFA hO).final i u = W.gen i ⟨[], nil_mem_suffixesSet hO⟩ := by rfl

/-- The state languages of `W.toWFA hO` agree with the witness generators `W.gen` on all words in
`suffixes(O)`. -/
theorem toWFA_stateLang {S : Type u} {α : Type v} [Semiring S] {L : List α → S}
    {O : Set (List α)} {n : ℕ} (W : OWitness L O n) (hO : O.Nonempty) :
    ∀ (w : List α) (hw : w ∈ suffixesSet O) (i : Fin n),
      (W.toWFA hO).stateLang i w = W.gen i ⟨w, hw⟩ := by
  intro w
  induction w with
  | nil =>
    intro hw i
    simp [WFA.stateLang_nil, toWFA]
  | cons a w ih =>
    intro hw i
    rw [WFA.stateLang_cons, W.stabilizes i a w hw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih (tail_mem_suffixesSet hw) j]
    rfl

/-- **Theorem (`thm:wfa_wit_corr1`, lines 807–815)**: if `𝒲` is an `n`-dimensional `O`-witness
for a nonempty observation set `O`, then `𝒜_𝒲` is an `n`-state `O`-correct WFA. -/
theorem toWFA_isOCorrect {S : Type u} {α : Type v} [Semiring S] {L : List α → S}
    {O : Set (List α)} {n : ℕ} (W : OWitness L O n) (hO : O.Nonempty) :
    IsOCorrect L O (W.toWFA hO) := by
  intro w hw
  rw [WFA.semantics_eq_sum_init_mul_stateLang, W.spans w hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [W.toWFA_stateLang hO w (subset_suffixesSet O hw) i]
  rfl

/-- Uniqueness of the recursive generator family on `suffixes(O)` associated to a WFA `𝒜`
(`thm:wfa_wit_corr2`, lines 821–825). -/
theorem existsUnique_stateLang_generators {S : Type u} {α : Type v} [Semiring S]
    {O : Set (List α)} (hO : O.Nonempty) {n : ℕ} (A : WFA S α (Fin n)) :
    ∃! f : Fin n → { w : List α // w ∈ suffixesSet O } → S,
      (∀ i, f i ⟨[], nil_mem_suffixesSet hO⟩ = A.final i ()) ∧
      (∀ (i : Fin n) (a : α) (w : List α) (h : a :: w ∈ suffixesSet O),
        f i ⟨a :: w, h⟩ = ∑ j : Fin n, A.trans a i j * f j ⟨w, tail_mem_suffixesSet h⟩) := by
  refine ⟨fun i w ↦ A.stateLang i w.1,
    ⟨fun i ↦ A.stateLang_nil i, fun i a w _ ↦ A.stateLang_cons i a w⟩, ?_⟩
  rintro g ⟨h0, hcons⟩
  funext i ⟨w, hw⟩
  induction w generalizing i with
  | nil => rw [WFA.stateLang_nil]; exact h0 i
  | cons a w ih =>
    rw [hcons i a w hw, WFA.stateLang_cons]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j (tail_mem_suffixesSet hw)]

/-- **Theorem (`thm:wfa_wit_corr2`, lines 817–825)**: every `n`-state `O`-correct WFA `𝒜`
induces an `n`-dimensional `O`-witness `𝒲_𝒜` whose generators are the restricted state languages
`f_i(w) = ⟦𝒜, i⟧(w)`. -/
def ofWFA {S : Type u} {α : Type v} [Semiring S] {L : List α → S} {O : Set (List α)} {n : ℕ}
    (A : WFA S α (Fin n)) (hA : IsOCorrect L O A) : OWitness L O n where
  gen i w := A.stateLang i w.1
  init := A.init
  trans := A.trans
  stabilizes i a w _ := A.stateLang_cons i a w
  spans w hw := by
    rw [← hA w hw, A.semantics_eq_sum_init_mul_stateLang]

/-- Round-trip identity `𝒜_{𝒲_𝒜} = 𝒜`. -/
@[simp]
theorem toWFA_ofWFA {S : Type u} {α : Type v} [Semiring S] {L : List α → S}
    {O : Set (List α)} {n : ℕ} (A : WFA S α (Fin n)) (hA : IsOCorrect L O A)
    (hO : O.Nonempty) :
    (ofWFA A hA).toWFA hO = A := by
  ext i j
  · rfl
  · rfl
  · simp [ofWFA, toWFA, WFA.stateLang_nil]

/-- Round-trip identity `𝒲_{𝒜_𝒲} = 𝒲`. -/
@[simp]
theorem ofWFA_toWFA {S : Type u} {α : Type v} [Semiring S] {L : List α → S}
    {O : Set (List α)} {n : ℕ} (W : OWitness L O n) (hO : O.Nonempty) :
    ofWFA (W.toWFA hO) (W.toWFA_isOCorrect hO) = W := by
  ext i w
  · exact W.toWFA_stateLang hO w.1 w.2 i
  · rfl
  · rfl

/-- Explicit one-to-one bijection between `n`-dimensional `O`-witnesses and `n`-state `O`-correct
WFAs (`thm:wfa_wit_corr`, lines 800–827). -/
def wfaWitnessEquiv {S : Type u} {α : Type v} [Semiring S]
    (L : List α → S) (O : Set (List α)) (hO : O.Nonempty) (n : ℕ) :
    OWitness L O n ≃ { A : WFA S α (Fin n) // IsOCorrect L O A } where
  toFun W := ⟨W.toWFA hO, W.toWFA_isOCorrect hO⟩
  invFun A := ofWFA A.1 A.2
  left_inv W := ofWFA_toWFA W hO
  right_inv A := Subtype.ext (toWFA_ofWFA A.1 A.2 hO)

end OWitness

/-! ### Existence of `O`-Correct WFA (`cor:wfa_exists`, lines 831–840) -/

/-- **Corollary (`cor:wfa_exists`, lines 831–840)**: for any `n : ℕ` and nonempty observation set
`O`, an `n`-dimensional `O`-witness exists iff an `n`-state `O`-correct WFA exists. -/
theorem nonempty_oWitness_iff_exists_oCorrect_wfa {S : Type u} {α : Type v} [Semiring S]
    (L : List α → S) {O : Set (List α)} (hO : O.Nonempty) (n : ℕ) :
    Nonempty (OWitness L O n) ↔ ∃ A : WFA S α (Fin n), IsOCorrect L O A :=
  ⟨fun ⟨W⟩ ↦ ⟨W.toWFA hO, W.toWFA_isOCorrect hO⟩,
   fun ⟨A, hA⟩ ↦ ⟨OWitness.ofWFA A hA⟩⟩

/-- Sized-WFA form of Corollary `cor:wfa_exists` with explicit `n ≥ 1` (`0 < n`). -/
theorem nonempty_oWitness_iff_exists_oCorrect_sizedWFA {S : Type u} {α : Type v} [Semiring S]
    (L : List α → S) {O : Set (List α)} (hO : O.Nonempty) {n : ℕ} (hn : 0 < n) :
    Nonempty (OWitness L O n) ↔
      ∃ H : SizedWFA S α, H.numStates = n ∧ IsOCorrect L O H.aut := by
  rw [nonempty_oWitness_iff_exists_oCorrect_wfa L hO n]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨⟨n, hn, A⟩, rfl, hA⟩
  · rintro ⟨⟨m, _, A⟩, rfl, hA⟩
    exact ⟨A, hA⟩

end Papers.arxiv_2605_07758
