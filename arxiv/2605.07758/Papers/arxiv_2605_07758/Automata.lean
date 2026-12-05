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

public import Mathlib.Computability.NFA
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2605_07758.Semirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix

/-!
# Weighted Finite Automata, Semantics, State Languages, and Suffixes

This module formalizes Section 2 (`sec:prelim`) and the state-language semantics of Section 4.2
(`thm:autsem_alt`) from Ferreira, Batz, and Silva, "SMT-Based Active Learning of Weighted Automata"
(`arXiv:2605.07758`):

* `WFA S α Q`: weighted finite automata `⟨Q, ι, δ, λ⟩` over any semiring `S` (`[Semiring S]`).
* `WFA.semantics`: matrix-product semantics `⟦𝒜⟧(w)` and `WFA.semantics_eq_list_prod`.
* `IsRecognizable`, `WFA.IsMinimal`, `SizedWFA`, and `langDim` (`|ℒ|`).
* `WFA.stateLang` and `WFA.semantics_eq_sum_init_mul_stateLang` (`thm:autsem_alt`).
* `WFA.toNFA` / `WFA.ofNFA`: exact equivalence between `BoolSemiring`-WFAs and Mathlib `NFA`s.
* `suffixesSet` and `suffixesFinset`: suffix closure of observation sets.
* `exampleAut1`: verified 2-state tropical WFA from Example `ex:aut1` and Section 4.2.
-/

public section

namespace Papers.arxiv_2605_07758

universe u v w w'

/-! ### Weighted Finite Automata and Matrix Semantics (Section 2) -/

/-- A weighted finite automaton (WFA) `𝒜 = ⟨Q, ι, δ, λ⟩` over a semiring `S` and alphabet `α`
with state type `Q` (Section 2, Definition WFA). -/
@[ext]
structure WFA (S : Type u) (α : Type v) (Q : Type w) where
  /-- Initial weight row vector `ι ∈ 𝒲_S(1 × Q)`. -/
  init : Matrix Unit Q S
  /-- Transition matrices `δ^a ∈ 𝒲_S(Q × Q)` indexed by `a ∈ α`. -/
  trans : α → Matrix Q Q S
  /-- Final weight column vector `λ ∈ 𝒲_S(Q × 1)`. -/
  final : Matrix Q Unit S

namespace WFA

/-- Reindex the states of a WFA along a bijection `e : Q ≃ Q'`. -/
def reindex {S : Type u} {α : Type v} {Q : Type w} {Q' : Type w'}
    (A : WFA S α Q) (e : Q ≃ Q') : WFA S α Q' where
  init := Matrix.of fun u q' ↦ A.init u (e.symm q')
  trans a := Matrix.of fun q₁' q₂' ↦ A.trans a (e.symm q₁') (e.symm q₂')
  final := Matrix.of fun q' u ↦ A.final (e.symm q') u

/-- Row-vector evolution `v × δ^{a₁} × ... × δ^{a_k}` obtained by consuming a word `w` from left
to right. -/
def runInit {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) : Matrix Unit Q S → List α → Matrix Unit Q S
  | v, [] => v
  | v, a :: w => A.runInit (v * A.trans a) w

@[simp]
theorem runInit_nil {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) (v : Matrix Unit Q S) :
    A.runInit v [] = v := by rfl

@[simp]
theorem runInit_cons {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) (v : Matrix Unit Q S) (a : α) (w : List α) :
    A.runInit v (a :: w) = A.runInit (v * A.trans a) w := by rfl

theorem runInit_append {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) (v : Matrix Unit Q S) (w₁ w₂ : List α) :
    A.runInit v (w₁ ++ w₂) = A.runInit (A.runInit v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons a w₁ ih => exact ih (v * A.trans a)

theorem runInit_eq_mul_list_prod {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] [DecidableEq Q]
    (A : WFA S α Q) (v : Matrix Unit Q S) (w : List α) :
    A.runInit v w = v * (w.map A.trans).prod := by
  induction w generalizing v with
  | nil => simp [runInit]
  | cons a w ih =>
    simp only [runInit_cons, List.map_cons, List.prod_cons, ih, Matrix.mul_assoc]

/-- The semantics `⟦𝒜⟧ : α* → S` of a WFA `𝒜` (Section 2, Definition Semantics). -/
def semantics {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) (w : List α) : S :=
  (A.runInit A.init w * A.final) () ()

theorem semantics_eq_runInit_mul_final {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] (A : WFA S α Q) (w : List α) :
    A.semantics w = (A.runInit A.init w * A.final) () () := by rfl

@[simp]
theorem semantics_nil {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) :
    A.semantics [] = (A.init * A.final) () () := by rfl

/-- Exact agreement of `WFA.semantics` with the iterated matrix product
`ι × δ^{a₁} × ... × δ^{a_n} × λ` (Section 2, Definition Semantics). -/
theorem semantics_eq_list_prod {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] [DecidableEq Q]
    (A : WFA S α Q) (w : List α) :
    A.semantics w = (A.init * (w.map A.trans).prod * A.final) () () := by
  simp [semantics, runInit_eq_mul_list_prod]

theorem reindex_runInit {S : Type u} {α : Type v} {Q : Type w} {Q' : Type w'}
    [Semiring S] [Fintype Q] [Fintype Q']
    (A : WFA S α Q) (e : Q ≃ Q') (v : Matrix Unit Q S) (w : List α) :
    (A.reindex e).runInit (Matrix.of fun u q' ↦ v u (e.symm q')) w =
      Matrix.of fun u q' ↦ A.runInit v w u (e.symm q') := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    simp only [runInit_cons]
    have hmul :
        (Matrix.of fun u q' ↦ v u (e.symm q')) * (A.reindex e).trans a =
          Matrix.of fun u q' ↦ (v * A.trans a) u (e.symm q') := by
      ext u q'
      simp only [Matrix.mul_apply, Matrix.of_apply, reindex]
      exact e.symm.sum_comp fun q ↦ v u q * A.trans a q (e.symm q')
    rw [hmul, ih (v * A.trans a)]

/-- Reindexing states along any bijection preserves WFA semantics. -/
theorem reindex_semantics {S : Type u} {α : Type v} {Q : Type w} {Q' : Type w'}
    [Semiring S] [Fintype Q] [Fintype Q']
    (A : WFA S α Q) (e : Q ≃ Q') :
    (A.reindex e).semantics = A.semantics := by
  funext w
  simp only [semantics]
  have hinit : (A.reindex e).init = Matrix.of fun u q' ↦ A.init u (e.symm q') := rfl
  rw [hinit, reindex_runInit]
  simp only [Matrix.mul_apply, Matrix.of_apply, reindex]
  exact e.symm.sum_comp fun q ↦ A.runInit A.init w () q * A.final q ()

/-! ### State Languages and Alternative Semantics (Section 4.2, `thm:autsem_alt`) -/

/-- The state language `⟦𝒜, q⟧ : α* → S` of a state `q ∈ Q` (Section 4.2, lines 726–731):
`⟦𝒜, q⟧(ε) = λ(q)` and `⟦𝒜, q⟧(a w) = ∑ q', δ^a_{q, q'} ⊙ ⟦𝒜, q'⟧(w)`. -/
def stateLang {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) : Q → List α → S
  | q, [] => A.final q ()
  | q, a :: w => ∑ q' : Q, A.trans a q q' * A.stateLang q' w

@[simp]
theorem stateLang_nil {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) (q : Q) :
    A.stateLang q [] = A.final q () := by rfl

@[simp]
theorem stateLang_cons {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) (q : Q) (a : α) (w : List α) :
    A.stateLang q (a :: w) = ∑ q' : Q, A.trans a q q' * A.stateLang q' w := by rfl

private theorem runInit_mul_final_eq_sum_stateLang {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] (A : WFA S α Q) (v : Matrix Unit Q S) (w : List α) :
    (A.runInit v w * A.final) () () = ∑ q : Q, v () q * A.stateLang q w := by
  induction w generalizing v with
  | nil =>
    simp [runInit, Matrix.mul_apply, stateLang]
  | cons a w ih =>
    rw [runInit_cons, ih (v * A.trans a)]
    simp only [Matrix.mul_apply, stateLang_cons, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    exact mul_assoc (v () q) (A.trans a q q') (A.stateLang q' w)

/-- **Theorem (`thm:autsem_alt`, Section 4.2, lines 735–741)**: for every WFA `𝒜 = ⟨Q, ι, δ, λ⟩`
and word `w ∈ α*`, `⟦𝒜⟧(w) = ∑ q ∈ Q, ι(q) ⊙ ⟦𝒜, q⟧(w)`. -/
theorem semantics_eq_sum_init_mul_stateLang {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] (A : WFA S α Q) (w : List α) :
    A.semantics w = ∑ q : Q, A.init () q * A.stateLang q w :=
  A.runInit_mul_final_eq_sum_stateLang A.init w

/-- A WFA `𝒜` with finite nonempty state space `Q` is minimal if no WFA with strictly fewer states
recognizes the same weighted language (Section 2, line 403). -/
def IsMinimal {S : Type u} {α : Type v} {Q : Type w} [Semiring S] [Fintype Q]
    (A : WFA S α Q) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (A' : WFA S α (Fin m)), A'.semantics = A.semantics → Fintype.card Q ≤ m

/-- Minimality against arbitrary finite nonempty state spaces in any universe `Type w'`. -/
theorem isMinimal_card_le {S : Type u} {α : Type v} {Q : Type w} {Q' : Type w'}
    [Semiring S] [Fintype Q] [Fintype Q'] [Nonempty Q']
    {A : WFA S α Q} (hmin : A.IsMinimal) {A' : WFA S α Q'} (hsem : A'.semantics = A.semantics) :
    Fintype.card Q ≤ Fintype.card Q' := by
  have hpos : 0 < Fintype.card Q' := Fintype.card_pos
  have heq : Nonempty (Q' ≃ Fin (Fintype.card Q')) := ⟨Fintype.equivFin Q'⟩
  rcases heq with ⟨e⟩
  exact hmin (Fintype.card Q') hpos (A'.reindex e) (by rw [reindex_semantics, hsem])

/-- Equivalence between `WFA S α Q` and a tuple of functions for `Fintype` enumeration. -/
@[expose] def toTupleEquiv {S : Type u} {α : Type v} {Q : Type w} :
    WFA S α Q ≃ Matrix Unit Q S × (α → Matrix Q Q S) × Matrix Q Unit S where
  toFun A := (A.init, A.trans, A.final)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {S : Type u} {α : Type v} {Q : Type w} [Finite S] [Finite α] [Finite Q] :
    Finite (WFA S α Q) :=
  Finite.of_equiv _ toTupleEquiv.symm

instance {S : Type u} {α : Type v} {Q : Type w}
    [DecidableEq S] [Fintype α] [Fintype Q] : DecidableEq (WFA S α Q) :=
  fun A B ↦
    decidable_of_iff (A.init = B.init ∧ A.trans = B.trans ∧ A.final = B.final)
      ⟨fun ⟨h1, h2, h3⟩ ↦ by cases A; cases B; simp_all,
       fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

instance {S : Type u} {α : Type v} {Q : Type w}
    [Fintype S] [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] :
    Fintype (WFA S α Q) :=
  Fintype.ofEquiv _ toTupleEquiv.symm

/-! ### Correspondence between Boolean WFAs and Mathlib NFAs (Section 2, line 385) -/

/-- Convert a Boolean-semiring WFA into a Mathlib `NFA α Q`. -/
def toNFA {α : Type v} {Q : Type w} (A : WFA BoolSemiring α Q) : NFA α Q where
  step q a := { q' | A.trans a q q' = 1 }
  start := { q | A.init () q = 1 }
  accept := { q | A.final q () = 1 }

/-- Convert a Mathlib `NFA α Q` into a Boolean-semiring WFA. -/
noncomputable def ofNFA {α : Type v} {Q : Type w} (M : NFA α Q) : WFA BoolSemiring α Q := by
  classical
  exact
    { init := Matrix.of fun _ q ↦ if q ∈ M.start then 1 else 0
      trans := fun a ↦ Matrix.of fun q q' ↦ if q' ∈ M.step q a then 1 else 0
      final := Matrix.of fun q _ ↦ if q ∈ M.accept then 1 else 0 }

private theorem toNFA_mem_acceptsFrom_iff {α : Type v} {Q : Type w} [Fintype Q]
    (A : WFA BoolSemiring α Q) (q : Q) (w : List α) :
    w ∈ A.toNFA.acceptsFrom {q} ↔ A.stateLang q w = 1 := by
  induction w generalizing q with
  | nil =>
    simp [NFA.nil_mem_acceptsFrom, toNFA, stateLang]
  | cons a w ih =>
    rw [NFA.cons_mem_acceptsFrom, NFA.mem_acceptsFrom, stateLang_cons,
      BoolSemiring.finset_sum_eq_one_iff]
    constructor
    · rintro ⟨qf, hqf, hreach⟩
      rw [NFA.mem_evalFrom_iff_exists] at hreach
      obtain ⟨q', hq'step, hreach'⟩ := hreach
      have htrans : A.trans a q q' = 1 := by
        simpa [NFA.stepSet, toNFA] using hq'step
      have hstate : A.stateLang q' w = 1 :=
        (ih q').mp (NFA.mem_acceptsFrom.mpr ⟨qf, hqf, hreach'⟩)
      exact ⟨q', Finset.mem_univ q', (BoolSemiring.mul_eq_one_iff _ _).mpr ⟨htrans, hstate⟩⟩
    · rintro ⟨q', _, hmul⟩
      obtain ⟨htrans, hstate⟩ := (BoolSemiring.mul_eq_one_iff _ _).mp hmul
      obtain ⟨qf, hqf, hreach'⟩ := NFA.mem_acceptsFrom.mp ((ih q').mpr hstate)
      refine ⟨qf, hqf, NFA.mem_evalFrom_iff_exists.mpr ⟨q', ?_, hreach'⟩⟩
      simpa [NFA.stepSet, toNFA] using htrans

/-- A Boolean-semiring WFA assigns weight `1` to `w` iff the corresponding Mathlib `NFA` accepts
`w` (Section 2, line 385). -/
theorem toNFA_mem_accepts_iff {α : Type v} {Q : Type w} [Fintype Q]
    (A : WFA BoolSemiring α Q) (w : List α) :
    w ∈ A.toNFA.accepts ↔ A.semantics w = 1 := by
  rw [NFA.accepts_eq_acceptsFrom_start, NFA.mem_acceptsFrom,
    A.semantics_eq_sum_init_mul_stateLang, BoolSemiring.finset_sum_eq_one_iff]
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    rw [NFA.mem_evalFrom_iff_exists] at hreach
    obtain ⟨q, hqstart, hreach'⟩ := hreach
    have hinit : A.init () q = 1 := by simpa [toNFA] using hqstart
    have hstate : A.stateLang q w = 1 :=
      (toNFA_mem_acceptsFrom_iff A q w).mp (NFA.mem_acceptsFrom.mpr ⟨qf, hqf, hreach'⟩)
    exact ⟨q, Finset.mem_univ q, (BoolSemiring.mul_eq_one_iff _ _).mpr ⟨hinit, hstate⟩⟩
  · rintro ⟨q, _, hmul⟩
    obtain ⟨hinit, hstate⟩ := (BoolSemiring.mul_eq_one_iff _ _).mp hmul
    obtain ⟨qf, hqf, hreach'⟩ :=
      NFA.mem_acceptsFrom.mp ((toNFA_mem_acceptsFrom_iff A q w).mpr hstate)
    exact ⟨qf, hqf, NFA.mem_evalFrom_iff_exists.mpr ⟨q, by simpa [toNFA] using hinit, hreach'⟩⟩

/-- Converting a Mathlib `NFA` to a Boolean-semiring WFA preserves accepted words. -/
theorem ofNFA_semantics_eq_one_iff {α : Type v} {Q : Type w} [Fintype Q]
    (M : NFA α Q) (w : List α) :
    (ofNFA M).semantics w = 1 ↔ w ∈ M.accepts := by
  have hto : (ofNFA M).toNFA = M := by
    classical
    cases M with
    | mk step start accept =>
      simp only [toNFA, ofNFA, Matrix.of_apply]
      congr 1
      · funext q a; ext q'; simp
      · ext q; simp
      · ext q; simp
  rw [← toNFA_mem_accepts_iff, hto]

end WFA

/-! ### Sized WFAs, Recognizable Languages, and Dimension (Section 2, lines 401–404) -/

/-- A WFA bundled with its positive state count `n ≥ 1` and canonical state space `Fin n`. -/
@[ext]
structure SizedWFA (S : Type u) (α : Type v) where
  /-- Number of states `n ≥ 1`. -/
  numStates : ℕ
  /-- Positivity of the state count. -/
  numStates_pos : 0 < numStates
  /-- The underlying `numStates`-state WFA over `Fin numStates`. -/
  aut : WFA S α (Fin numStates)

namespace SizedWFA

/-- Semantics of a `SizedWFA`. -/
def semantics {S : Type u} {α : Type v} [Semiring S] (H : SizedWFA S α) : List α → S :=
  H.aut.semantics

@[simp]
theorem semantics_eq {S : Type u} {α : Type v} [Semiring S] (H : SizedWFA S α) :
    H.semantics = H.aut.semantics := by rfl

@[simp]
theorem semantics_apply {S : Type u} {α : Type v} [Semiring S] (H : SizedWFA S α) (w : List α) :
    H.semantics w = H.aut.semantics w := by rfl

/-- Minimality of a `SizedWFA`: no WFA with fewer states recognizes the same language. -/
def IsMinimal {S : Type u} {α : Type v} [Semiring S] (H : SizedWFA S α) : Prop :=
  H.aut.IsMinimal

end SizedWFA

/-- A weighted language `ℒ : α* → S` is recognizable (`ℒ ∈ S⟪α*⟫_rec`) if there exists a finite
nonempty-state WFA recognizing `ℒ` (Section 2, line 401). -/
def IsRecognizable {S : Type u} {α : Type v} [Semiring S] (L : List α → S) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (A : WFA S α (Fin n)), A.semantics = L

/-- Any WFA over a finite nonempty state space `Q` witnesses recognizability of its semantics. -/
theorem isRecognizable_of_wfa {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] [Nonempty Q] (A : WFA S α Q) :
    IsRecognizable A.semantics := by
  refine ⟨Fintype.card Q, Fintype.card_pos, A.reindex (Fintype.equivFin Q), ?_⟩
  exact A.reindex_semantics (Fintype.equivFin Q)

/-- The dimension `|ℒ|` of a recognizable weighted language `ℒ`: the minimum number of states of a
WFA recognizing `ℒ` (Section 2, line 404). -/
noncomputable def langDim {S : Type u} {α : Type v} [Semiring S]
    (L : List α → S) (hrec : IsRecognizable L) : ℕ := by
  classical
  exact Nat.find hrec

/-- The dimension `|ℒ|` is at least `1`. -/
theorem langDim_pos {S : Type u} {α : Type v} [Semiring S]
    {L : List α → S} (hrec : IsRecognizable L) :
    0 < langDim L hrec := by
  classical
  exact (Nat.find_spec hrec).1

/-- There exists a `|ℒ|`-state WFA recognizing `ℒ`. -/
theorem exists_wfa_langDim {S : Type u} {α : Type v} [Semiring S]
    {L : List α → S} (hrec : IsRecognizable L) :
    ∃ A : WFA S α (Fin (langDim L hrec)), A.semantics = L := by
  classical
  exact (Nat.find_spec hrec).2

/-- Every WFA recognizing `ℒ` has at least `|ℒ|` states. -/
theorem langDim_le_of_wfa {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] [Nonempty Q] {L : List α → S} (hrec : IsRecognizable L)
    (A : WFA S α Q) (hsem : A.semantics = L) :
    langDim L hrec ≤ Fintype.card Q := by
  classical
  refine Nat.find_min' hrec ⟨Fintype.card_pos, A.reindex (Fintype.equivFin Q), ?_⟩
  rw [WFA.reindex_semantics, hsem]

/-- A WFA recognizing `ℒ` is minimal iff its number of states equals `|ℒ|`. -/
theorem wfa_isMinimal_iff_card_eq_langDim {S : Type u} {α : Type v} {Q : Type w}
    [Semiring S] [Fintype Q] [Nonempty Q] {L : List α → S} (hrec : IsRecognizable L)
    {A : WFA S α Q} (hsem : A.semantics = L) :
    A.IsMinimal ↔ Fintype.card Q = langDim L hrec := by
  constructor
  · intro hmin
    have hle : langDim L hrec ≤ Fintype.card Q := langDim_le_of_wfa hrec A hsem
    obtain ⟨B, hB⟩ := exists_wfa_langDim hrec
    have hge : Fintype.card Q ≤ langDim L hrec :=
      hmin (langDim L hrec) (langDim_pos hrec) B (hB.trans hsem.symm)
    omega
  · intro hcard m hm A' hA'
    rw [hcard]
    have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa [Fintype.card_fin] using
      langDim_le_of_wfa (Q := Fin m) (hrec := hrec) A' (hA'.trans hsem)

/-- A `SizedWFA` recognizing `ℒ` is minimal iff `H.numStates = langDim L hrec`. -/
theorem sizedWFA_isMinimal_iff_numStates_eq_langDim {S : Type u} {α : Type v}
    [Semiring S] {L : List α → S} (hrec : IsRecognizable L)
    {H : SizedWFA S α} (hsem : H.semantics = L) :
    H.IsMinimal ↔ H.numStates = langDim L hrec := by
  have _ : Nonempty (Fin H.numStates) := ⟨⟨0, H.numStates_pos⟩⟩
  simpa [SizedWFA.IsMinimal, Fintype.card_fin] using
    wfa_isMinimal_iff_card_eq_langDim (A := H.aut) hrec hsem

/-! ### Suffixes of Observation Sets (Section 2, line 387) -/

/-- The set `suffixes(O)` of all suffixes of words in an observation set `O ⊆ α*`
(Section 2, line 387). -/
def suffixesSet {α : Type v} (O : Set (List α)) : Set (List α) :=
  { w' | ∃ w ∈ O, w' <:+ w }

theorem mem_suffixesSet_iff {α : Type v} {O : Set (List α)} {w' : List α} :
    w' ∈ suffixesSet O ↔ ∃ w ∈ O, w' <:+ w := by rfl

/-- Every word in `O` is a suffix of itself, hence belongs to `suffixes(O)`. -/
theorem subset_suffixesSet {α : Type v} (O : Set (List α)) : O ⊆ suffixesSet O :=
  fun w hw ↦ ⟨w, hw, List.suffix_refl w⟩

/-- If `O` is nonempty, then the empty word `ε` belongs to `suffixes(O)` (Section 4.2, line 828). -/
theorem nil_mem_suffixesSet {α : Type v} {O : Set (List α)} (hO : O.Nonempty) :
    ([] : List α) ∈ suffixesSet O := by
  obtain ⟨w, hw⟩ := hO
  exact ⟨w, hw, List.nil_suffix⟩

/-- Suffix sets are closed under taking tails: if `a :: w ∈ suffixes(O)` then `w ∈ suffixes(O)`. -/
theorem tail_mem_suffixesSet {α : Type v} {O : Set (List α)} {a : α} {w : List α}
    (h : a :: w ∈ suffixesSet O) : w ∈ suffixesSet O := by
  obtain ⟨u, hu, hsuf⟩ := h
  exact ⟨u, hu, (List.suffix_cons a w).trans hsuf⟩

/-- Computable finite set `suffixes(O)` of suffixes of a finite observation set
`O : Finset (List α)` (Section 4.2, line 861). -/
def suffixesFinset {α : Type v} [DecidableEq α] (O : Finset (List α)) : Finset (List α) :=
  O.biUnion fun w ↦ w.tails.toFinset

theorem mem_suffixesFinset_iff {α : Type v} [DecidableEq α]
    (O : Finset (List α)) (w' : List α) :
    w' ∈ suffixesFinset O ↔ w' ∈ suffixesSet (O : Set (List α)) := by
  simp only [suffixesFinset, Finset.mem_biUnion, List.mem_toFinset, List.mem_tails,
    suffixesSet, Set.mem_ofPred_eq, Finset.mem_coe]

theorem coe_suffixesFinset {α : Type v} [DecidableEq α] (O : Finset (List α)) :
    (suffixesFinset O : Set (List α)) = suffixesSet (O : Set (List α)) := by
  ext w'
  exact mem_suffixesFinset_iff O w'

/-! ### Running Example (`ex:aut1`, lines 406–495 and Section 4.2, lines 746–762) -/

/-- Two-symbol alphabet `{a, b}` used in Example `ex:aut1` and the encoding examples. -/
inductive ExAlpha where
  /-- Symbol `a`. -/
  | a
  /-- Symbol `b`. -/
  | b
  deriving DecidableEq, Repr

instance : Fintype ExAlpha where
  elems := {ExAlpha.a, ExAlpha.b}
  complete x := by cases x <;> simp

/-- The 2-state tropical WFA `𝒜` from Example `ex:aut1` (lines 406–495):
`ι = (4, 5)`, `δ^a = [[6, ∞], [∞, 4]]`, `δ^b = [[6, 8], [∞, 12]]`, `λ = (∞, 3)^T`. -/
def exampleAut1 : WFA TropicalSemiring ExAlpha (Fin 2) where
  init := Matrix.of fun _ q ↦
    match q.val with
    | 0 => TropicalSemiring.ofNat 4
    | _ => TropicalSemiring.ofNat 5
  trans
    | .a => Matrix.of fun q₁ q₂ ↦
      match q₁.val, q₂.val with
      | 0, 0 => TropicalSemiring.ofNat 6
      | 1, 1 => TropicalSemiring.ofNat 4
      | _, _ => 0
    | .b => Matrix.of fun q₁ q₂ ↦
      match q₁.val, q₂.val with
      | 0, 0 => TropicalSemiring.ofNat 6
      | 0, 1 => TropicalSemiring.ofNat 8
      | 1, 1 => TropicalSemiring.ofNat 12
      | _, _ => 0
  final := Matrix.of fun q _ ↦
    match q.val with
    | 0 => 0
    | _ => TropicalSemiring.ofNat 3

/-- State-language values of `exampleAut1` on `ε`, `b`, and `ab` (Section 4.2, lines 748–757). -/
theorem exampleAut1_stateLang_nil_0 : exampleAut1.stateLang 0 [] = 0 := by rfl

theorem exampleAut1_stateLang_nil_1 :
    exampleAut1.stateLang 1 [] = TropicalSemiring.ofNat 3 := by rfl

theorem exampleAut1_stateLang_b_0 :
    exampleAut1.stateLang 0 [.b] = TropicalSemiring.ofNat 11 := by
  simp [WFA.stateLang, Fin.sum_univ_two, exampleAut1]

theorem exampleAut1_stateLang_b_1 :
    exampleAut1.stateLang 1 [.b] = TropicalSemiring.ofNat 15 := by
  simp [WFA.stateLang, Fin.sum_univ_two, exampleAut1]

theorem exampleAut1_stateLang_ab_0 :
    exampleAut1.stateLang 0 [.a, .b] = TropicalSemiring.ofNat 17 := by
  simp [WFA.stateLang, Fin.sum_univ_two, exampleAut1]

theorem exampleAut1_stateLang_ab_1 :
    exampleAut1.stateLang 1 [.a, .b] = TropicalSemiring.ofNat 19 := by
  simp [WFA.stateLang, Fin.sum_univ_two, exampleAut1]

/-- **Example `ex:aut1` (lines 474–494) and Section 4.2 (line 760)**:
`⟦𝒜⟧(ab) = 21` in `TropicalSemiring`. -/
theorem exampleAut1_semantics_ab :
    exampleAut1.semantics [.a, .b] = TropicalSemiring.ofNat 21 := by
  rw [WFA.semantics_eq_sum_init_mul_stateLang, Fin.sum_univ_two,
    exampleAut1_stateLang_ab_0, exampleAut1_stateLang_ab_1]
  simp [exampleAut1]

end Papers.arxiv_2605_07758
