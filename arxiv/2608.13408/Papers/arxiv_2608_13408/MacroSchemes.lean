module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Carfagna, Giovanni Manzini,
   "Solving Square-Submatrix Equation Systems", arXiv:2608.13408,
   https://arxiv.org/abs/2608.13408. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import Papers.arxiv_2608_13408.Defs
public import Papers.arxiv_2608_13408.ShortenAndSolve
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4: SSES Representations, 2D Macro Schemes, and Optimal Decompression

Formalizes Section 2 (`main.tex:110-120`) and Section 4 (`main.tex:453-502`) of
*Solving Square-Submatrix Equation Systems* (`arXiv:2608.13408`):

* **SSES representations & measure `s(A)` (`main.tex:460-463`)**: `CharAssignment`, `SSESRepr`,
  `SSESRepr.size`, `SSESRepr.IsSolution`, `SSESRepr.HasUniqueSolution`, and `ssesMeasure` `s(A)`.
* **Square bidirectional macro schemes & measure `b_□(A)` (`main.tex:110-120`)**: `MacroPhrase`,
  `MacroScheme`, multi-valued source map `MacroScheme.follow`, validity predicate
  `MacroScheme.IsValid` (Equation (1), `main.tex:115-119`), `MacroScheme.IsFor`, and `bsqMeasure`.
* **Lemma 4 (`lemma:reduction`, `main.tex:468-475`)**: `macroToSSESM` transforms any valid macro
  scheme `B` for `A` in `|B|` steps into an SSES representation of exact size `|B|` whose unique
  solution is `A`.
* **Lemma 5 (`main.tex:481-490`)**: `ssesMeasure_le_bsqMeasure` (`s(A) ≤ b_□(A)`, unconditional)
  and `bsqMeasure_le_two_mul_ssesMeasure` (`b_□(A) ≤ 2 s(A)` under `[Nontrivial α]`), paired with
  the sharp counterexample `counterexample_bsq_le_two_s_singleton` showing `s(A) = 0, b_□(A) = 1`
  on a `1 × 1` matrix over a singleton alphabet `Fin 1`.
* **Corollary 1 (`main.tex:499-501`)**: `decompressMacroM` recovers `A` from any valid macro
  scheme `B` of size `b` in `O(b + m * n)` elementary steps, `O(b + m * n)` MSF input edges, and
  `O(m * n)` Word-RAM DFS instructions.
* **Figure 1 (`main.tex:465`) & non-vacuity**: proves `ssesMeasure exampleMatrix = 10` on the
  `4 × 4` matrix over `Fin 8` from Example 1, plus an unconditional non-degenerate joint witness.

All declarations live in `namespace Papers.arxiv_2608_13408` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_13408

open Finset Cslib.Algorithms.Lean

/-! ## SSES Representations and the Repetitiveness Measure `s(A)` (`main.tex:460-463`) -/

/-- A character assignment `A[row][col] = val` (`main.tex:461`). -/
@[ext]
structure CharAssignment (m n : ℕ) (α : Type*) where
  /-- Row coordinate `0 ≤ row < m`. -/
  row : Fin m
  /-- Column coordinate `0 ≤ col < n`. -/
  col : Fin n
  /-- Assigned alphabet symbol `val ∈ α`. -/
  val : α
deriving DecidableEq, Repr

/-- An SSES representation `(m, n, Eq, Ch)` of an `m × n` matrix over `α` (`main.tex:461`). -/
@[ext]
structure SSESRepr (m n : ℕ) (α : Type*) where
  /-- Set `Eq` of square submatrix equations. -/
  eqs : Finset (Equation m n)
  /-- Set `Ch` of single-cell character assignments. -/
  chars : Finset (CharAssignment m n α)

/-- Size `|Eq| + |Ch|` of an SSES representation (`main.tex:462`). -/
def SSESRepr.size {m n : ℕ} {α : Type*} (R : SSESRepr m n α) : ℕ :=
  R.eqs.card + R.chars.card

theorem SSESRepr.size_eq {m n : ℕ} {α : Type*} (R : SSESRepr m n α) :
    R.size = R.eqs.card + R.chars.card := by rfl

/-- A matrix `A` satisfies an SSES representation `R = (Eq, Ch)` iff it satisfies every equation
in `Eq` and every character assignment in `Ch` (`main.tex:461-462`). -/
def SSESRepr.IsSolution {m n : ℕ} {α : Type*} (R : SSESRepr m n α)
    (A : Matrix (Fin m) (Fin n) α) : Prop :=
  Papers.arxiv_2608_13408.IsSolution R.eqs A ∧ ∀ ch ∈ R.chars, A ch.row ch.col = ch.val

theorem SSESRepr.isSolution_iff {m n : ℕ} {α : Type*} {R : SSESRepr m n α}
    {A : Matrix (Fin m) (Fin n) α} :
    R.IsSolution A ↔
      Papers.arxiv_2608_13408.IsSolution R.eqs A ∧ ∀ ch ∈ R.chars, A ch.row ch.col = ch.val :=
  Iff.rfl

/-- `A` is the unique solution of the SSES representation `R` (`main.tex:462`). -/
def SSESRepr.HasUniqueSolution {m n : ℕ} {α : Type*} (R : SSESRepr m n α)
    (A : Matrix (Fin m) (Fin n) α) : Prop :=
  R.IsSolution A ∧ ∀ B : Matrix (Fin m) (Fin n) α, R.IsSolution B → B = A

theorem SSESRepr.hasUniqueSolution_iff {m n : ℕ} {α : Type*} {R : SSESRepr m n α}
    {A : Matrix (Fin m) (Fin n) α} :
    R.HasUniqueSolution A ↔
      R.IsSolution A ∧ ∀ B : Matrix (Fin m) (Fin n) α, R.IsSolution B → B = A :=
  Iff.rfl

/-- Trivial SSES representation of `A` consisting of all `m * n` explicit cell assignments. -/
def trivialSSESRepr {m n : ℕ} {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) :
    SSESRepr m n α where
  eqs := ∅
  chars := Finset.univ.image fun p : Fin m × Fin n => ⟨p.1, p.2, A p.1 p.2⟩

theorem trivialSSESRepr_hasUniqueSolution {m n : ℕ} {α : Type*} [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : (trivialSSESRepr A).HasUniqueSolution A := by
  refine ⟨⟨isSolution_iff.mpr (fun _ he => (Finset.notMem_empty _ he).elim), ?_⟩, ?_⟩
  · intro ch hch
    rcases Finset.mem_image.mp hch with ⟨p, _, rfl⟩
    rfl
  · intro B hB
    ext r c
    have hmem : (⟨r, c, A r c⟩ : CharAssignment m n α) ∈ (trivialSSESRepr A).chars :=
      Finset.mem_image.mpr ⟨(r, c), Finset.mem_univ _, rfl⟩
    exact hB.2 _ hmem

theorem trivialSSESRepr_size {m n : ℕ} {α : Type*} [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : (trivialSSESRepr A).size = m * n := by
  rw [SSESRepr.size_eq, trivialSSESRepr, Finset.card_empty, zero_add]
  have hinj : Function.Injective (fun p : Fin m × Fin n => (⟨p.1, p.2, A p.1 p.2⟩ :
      CharAssignment m n α)) := by
    rintro ⟨pr, pc⟩ ⟨qr, qc⟩ h
    cases h; rfl
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- The SSES repetitiveness measure `s(A)`: size of the smallest SSES representation whose unique
solution is `A` (`main.tex:462`). -/
noncomputable def ssesMeasure {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) : ℕ :=
  sInf { k : ℕ | ∃ R : SSESRepr m n α, R.HasUniqueSolution A ∧ R.size = k }

theorem ssesMeasure_le_of_hasUniqueSolution {m n : ℕ} {α : Type*}
    {A : Matrix (Fin m) (Fin n) α} {R : SSESRepr m n α} (h : R.HasUniqueSolution A) :
    ssesMeasure A ≤ R.size :=
  Nat.sInf_le ⟨R, h, rfl⟩

theorem exists_ssesRepr_eq_ssesMeasure {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    ∃ R : SSESRepr m n α, R.HasUniqueSolution A ∧ R.size = ssesMeasure A := by
  classical
  have hne : { k : ℕ | ∃ R : SSESRepr m n α, R.HasUniqueSolution A ∧ R.size = k }.Nonempty :=
    ⟨(trivialSSESRepr A).size, trivialSSESRepr A, trivialSSESRepr_hasUniqueSolution A, rfl⟩
  exact Nat.sInf_mem hne

/-- If `A` satisfies `R` and every cell lies in the connected component of some character assignment
in `R.chars`, then `A` is the unique solution of `R`. -/
theorem hasUniqueSolution_of_forall_reachable_char {m n : ℕ} {α : Type*}
    {R : SSESRepr m n α} {A : Matrix (Fin m) (Fin n) α}
    (hsol : R.IsSolution A)
    (hcov : ∀ p : Fin m × Fin n,
      ∃ ch ∈ R.chars, (posGraph R.eqs).Reachable p (ch.row, ch.col)) :
    R.HasUniqueSolution A := by
  refine ⟨hsol, fun B hB => ?_⟩
  ext r c
  obtain ⟨ch, hch, hreach⟩ := hcov (r, c)
  obtain ⟨f, hf⟩ := (isSolution_iff_exists_remap R.eqs B).mp hB.1
  have hgs : genericSolution R.eqs r c = genericSolution R.eqs ch.row ch.col :=
    (genericSolution_eq_iff_reachable R.eqs (r, c) (ch.row, ch.col)).mpr hreach
  have hBeq : B r c = B ch.row ch.col := by
    rw [hf]
    change f (genericSolution R.eqs r c) = f (genericSolution R.eqs ch.row ch.col)
    rw [hgs]
  rw [hBeq, hB.2 ch hch, ← hsol.2 ch hch]
  obtain ⟨g, hg⟩ := (isSolution_iff_exists_remap R.eqs A).mp hsol.1
  rw [hg]
  change g (genericSolution R.eqs ch.row ch.col) = g (genericSolution R.eqs r c)
  rw [hgs]

/-- Over any non-singleton alphabet (`|Σ| ≥ 2`), if `A` is the unique solution of `R`, then every
cell `(r, c)` is connected in `G_{pos}(R.eqs)` to some character assignment `ch ∈ R.chars`. -/
theorem exists_char_reachable_of_hasUniqueSolution {m n : ℕ} {α : Type*} [Nontrivial α]
    {R : SSESRepr m n α} {A : Matrix (Fin m) (Fin n) α}
    (huniq : R.HasUniqueSolution A) (p : Fin m × Fin n) :
    ∃ ch ∈ R.chars, (posGraph R.eqs).Reachable p (ch.row, ch.col) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨a', ha'⟩ := exists_ne (A p.1 p.2)
  let B : Matrix (Fin m) (Fin n) α := fun r c =>
    if (posGraph R.eqs).Reachable p (r, c) then a' else A r c
  have hBsol : R.IsSolution B := by
    refine ⟨isSolution_iff.mpr ?_, ?_⟩
    · intro e heE
      rw [Equation.satisfies_iff]
      intro u v hu hv
      let q₁ : Fin m × Fin n := (⟨e.r₁ + u, by have := e.r₁_bound; omega⟩,
        ⟨e.c₁ + v, by have := e.c₁_bound; omega⟩)
      let q₂ : Fin m × Fin n := (⟨e.r₂ + u, by have := e.r₂_bound; omega⟩,
        ⟨e.c₂ + v, by have := e.c₂_bound; omega⟩)
      have hq12 : (posGraph R.eqs).Reachable q₁ q₂ := by
        by_cases heq : q₁ = q₂
        · rw [heq]
        · exact SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr
            ⟨heq, e, heE, Equation.pairs_iff.mpr
              ⟨u, v, hu, hv, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩⟩)
      have hiff : (posGraph R.eqs).Reachable p q₁ ↔ (posGraph R.eqs).Reachable p q₂ :=
        ⟨fun h => h.trans hq12, fun h => h.trans hq12.symm⟩
      change B q₁.1 q₁.2 = B q₂.1 q₂.2
      dsimp only [B]
      by_cases hr1 : (posGraph R.eqs).Reachable p q₁
      · have hr2 : (posGraph R.eqs).Reachable p q₂ := hiff.mp hr1
        simp only [hr1, hr2, ↓reduceIte]
      · have hr2 : ¬ (posGraph R.eqs).Reachable p q₂ := fun h => hr1 (hiff.mpr h)
        simp only [hr1, hr2, ↓reduceIte]
        exact (Equation.satisfies_iff.mp ((isSolution_iff.mp huniq.1.1) e heE)) u v hu hv
    · intro ch hch
      dsimp only [B]
      have hnr : ¬ (posGraph R.eqs).Reachable p (ch.row, ch.col) := hno ch hch
      simp only [hnr, ↓reduceIte]
      exact huniq.1.2 ch hch
  have hBA : B = A := huniq.2 B hBsol
  have hBp : B p.1 p.2 = a' := by
    dsimp only [B]
    have hrefl : (posGraph R.eqs).Reachable p (p.1, p.2) := SimpleGraph.Reachable.refl p
    simp only [hrefl, ↓reduceIte]
  rw [hBA] at hBp
  exact ha' hBp.symm

/-! ## Square Bidirectional Macro Schemes and `b_□(A)` (`main.tex:110-120`) -/

/-- A phrase of a two-dimensional square bidirectional macro scheme (`main.tex:110-111`): either an
explicit `1 × 1` symbol at `(row, col)` or a copied `len × len` square submatrix from
`(srcRow, srcCol)` to `(dstRow, dstCol)`. -/
inductive MacroPhrase (m n : ℕ) (α : Type*)
  /-- Explicit `1 × 1` symbol `val` at cell `(row, col)`. -/
  | explicit (row : Fin m) (col : Fin n) (val : α)
  /-- Copied `len × len` square phrase at `(dstRow, dstCol)` referencing source
  `(srcRow, srcCol)`. -/
  | copy (dstRow dstCol srcRow srcCol len : ℕ)
      (len_pos : 0 < len)
      (dstRow_bound : dstRow + len ≤ m) (dstCol_bound : dstCol + len ≤ n)
      (srcRow_bound : srcRow + len ≤ m) (srcCol_bound : srcCol + len ≤ n)
deriving DecidableEq, Repr

/-- A square bidirectional macro scheme is a finite set of phrases (`main.tex:110`). -/
abbrev MacroScheme (m n : ℕ) (α : Type*) := Finset (MacroPhrase m n α)

/-- Convert a copied macro phrase into its corresponding square submatrix equation. -/
def MacroPhrase.copyEq {m n : ℕ} (dstRow dstCol srcRow srcCol len : ℕ)
    (len_pos : 0 < len)
    (dstRow_bound : dstRow + len ≤ m) (dstCol_bound : dstCol + len ≤ n)
    (srcRow_bound : srcRow + len ≤ m) (srcCol_bound : srcCol + len ≤ n) : Equation m n where
  r₁ := dstRow
  c₁ := dstCol
  r₂ := srcRow
  c₂ := srcCol
  len := len
  len_pos := len_pos
  r₁_bound := dstRow_bound
  c₁_bound := dstCol_bound
  r₂_bound := srcRow_bound
  c₂_bound := srcCol_bound

/-- The multi-valued source function `f : [m] × [n] → 2^{([m] × [n]) ∪ {⊥}}` of a square
bidirectional macro scheme (`main.tex:110-111`), encoded as `Set (Option (Fin m × Fin n))` where
`none` represents `⊥` (an explicit symbol at `p`) and `some q` represents a copied source cell. -/
def MacroScheme.follow {m n : ℕ} {α : Type*} (B : MacroScheme m n α)
    (p : Fin m × Fin n) : Set (Option (Fin m × Fin n)) :=
  { x |
    (x = none ∧ ∃ v : α, MacroPhrase.explicit p.1 p.2 v ∈ B) ∨
    ∃ (q : Fin m × Fin n) (dr dc sr sc len : ℕ)
      (hpos : 0 < len) (hdr : dr + len ≤ m) (hdc : dc + len ≤ n)
      (hsr : sr + len ≤ m) (hsc : sc + len ≤ n),
      x = some q ∧
      MacroPhrase.copy dr dc sr sc len hpos hdr hdc hsr hsc ∈ B ∧
      dr ≤ p.1.val ∧ p.1.val < dr + len ∧
      dc ≤ p.2.val ∧ p.2.val < dc + len ∧
      q.1.val = sr + (p.1.val - dr) ∧ q.2.val = sc + (p.2.val - dc) }

theorem MacroScheme.none_mem_follow_iff {m n : ℕ} {α : Type*} {B : MacroScheme m n α}
    {p : Fin m × Fin n} :
    none ∈ B.follow p ↔ ∃ v : α, MacroPhrase.explicit p.1 p.2 v ∈ B := by
  simp [MacroScheme.follow]

theorem MacroScheme.some_mem_follow_iff {m n : ℕ} {α : Type*} {B : MacroScheme m n α}
    {p q : Fin m × Fin n} :
    some q ∈ B.follow p ↔
      ∃ (dr dc sr sc len : ℕ)
        (hpos : 0 < len) (hdr : dr + len ≤ m) (hdc : dc + len ≤ n)
        (hsr : sr + len ≤ m) (hsc : sc + len ≤ n),
        MacroPhrase.copy dr dc sr sc len hpos hdr hdc hsr hsc ∈ B ∧
        dr ≤ p.1.val ∧ p.1.val < dr + len ∧
        dc ≤ p.2.val ∧ p.2.val < dc + len ∧
        q.1.val = sr + (p.1.val - dr) ∧ q.2.val = sc + (p.2.val - dc) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨q', dr, dc, sr, sc, len, hp, h1, h2, h3, h4, hq, hrest⟩)
    · cases h
    · cases hq
      exact ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, hrest⟩
  · rintro ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, hrest⟩
    exact Or.inr ⟨q, dr, dc, sr, sc, len, hp, h1, h2, h3, h4, rfl, hrest⟩

/-- Consistency of a macro scheme `B` with a matrix `A`: every explicit phrase agrees with `A`
and every copied phrase copies an identical square submatrix of `A` (`main.tex:110-111`). -/
def MacroScheme.IsFor {m n : ℕ} {α : Type*} (B : MacroScheme m n α)
    (A : Matrix (Fin m) (Fin n) α) : Prop :=
  (∀ r c v, MacroPhrase.explicit r c v ∈ B → A r c = v) ∧
  (∀ dr dc sr sc len hpos hdr hdc hsr hsc,
    MacroPhrase.copy dr dc sr sc len hpos hdr hdc hsr hsc ∈ B →
    (MacroPhrase.copyEq dr dc sr sc len hpos hdr hdc hsr hsc).Satisfies A)

theorem MacroScheme.isFor_iff {m n : ℕ} {α : Type*} {B : MacroScheme m n α}
    {A : Matrix (Fin m) (Fin n) α} :
    B.IsFor A ↔
      (∀ r c v, MacroPhrase.explicit r c v ∈ B → A r c = v) ∧
      (∀ dr dc sr sc len hpos hdr hdc hsr hsc,
        MacroPhrase.copy dr dc sr sc len hpos hdr hdc hsr hsc ∈ B →
        (MacroPhrase.copyEq dr dc sr sc len hpos hdr hdc hsr hsc).Satisfies A) :=
  Iff.rfl

/-- Validity of a square bidirectional macro scheme (**Equation (1)**, `main.tex:114-119`):
for every `(i, j) ∈ [m] × [n]`, there exists a sequence `(i_0, j_0), …, (i_k, j_k)` starting at
`(i, j)` with `(i_{h+1}, j_{h+1}) ∈ f(i_h, j_h)` for `0 ≤ h < k` and `⊥ ∈ f(i_k, j_k)`. -/
def MacroScheme.IsValid {m n : ℕ} {α : Type*} (B : MacroScheme m n α) : Prop :=
  ∀ p : Fin m × Fin n, ∃ (k : ℕ) (seq : Fin (k + 1) → Fin m × Fin n),
    seq 0 = p ∧
    (∀ h : Fin k, some (seq h.succ) ∈ B.follow (seq h.castSucc)) ∧
    none ∈ B.follow (seq (Fin.last k))

theorem MacroScheme.isValid_iff {m n : ℕ} {α : Type*} {B : MacroScheme m n α} :
    B.IsValid ↔
      ∀ p : Fin m × Fin n, ∃ (k : ℕ) (seq : Fin (k + 1) → Fin m × Fin n),
        seq 0 = p ∧
        (∀ h : Fin k, some (seq h.succ) ∈ B.follow (seq h.castSucc)) ∧
        none ∈ B.follow (seq (Fin.last k)) :=
  Iff.rfl

/-- Trivial valid macro scheme of size `m * n` using an explicit symbol at every cell. -/
def trivialMacroScheme {m n : ℕ} {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) :
    MacroScheme m n α :=
  Finset.univ.image fun p : Fin m × Fin n => MacroPhrase.explicit p.1 p.2 (A p.1 p.2)

theorem trivialMacroScheme_isFor {m n : ℕ} {α : Type*} [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : (trivialMacroScheme A).IsFor A := by
  refine ⟨?_, ?_⟩
  · intro r c v hv
    rcases Finset.mem_image.mp hv with ⟨p, _, hp⟩
    cases hp; rfl
  · intro dr dc sr sc len hpos hdr hdc hsr hsc hc
    rcases Finset.mem_image.mp hc with ⟨p, _, hp⟩
    cases hp

theorem trivialMacroScheme_isValid {m n : ℕ} {α : Type*} [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : (trivialMacroScheme A).IsValid := by
  intro p
  refine ⟨0, fun _ => p, rfl, fun h => Fin.elim0 h, ?_⟩
  rw [MacroScheme.none_mem_follow_iff]
  exact ⟨A p.1 p.2, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩

/-- The measure `b_□(A)`: size of the smallest valid square bidirectional macro scheme for `A`
(`main.tex:120`). -/
noncomputable def bsqMeasure {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) : ℕ :=
  sInf { k : ℕ | ∃ B : MacroScheme m n α, B.IsFor A ∧ B.IsValid ∧ B.card = k }

theorem bsqMeasure_le_of_valid {m n : ℕ} {α : Type*} {A : Matrix (Fin m) (Fin n) α}
    {B : MacroScheme m n α} (hfor : B.IsFor A) (hval : B.IsValid) :
    bsqMeasure A ≤ B.card :=
  Nat.sInf_le ⟨B, hfor, hval, rfl⟩

theorem exists_macroScheme_eq_bsqMeasure {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    ∃ B : MacroScheme m n α, B.IsFor A ∧ B.IsValid ∧ B.card = bsqMeasure A := by
  classical
  have hne : { k : ℕ | ∃ B : MacroScheme m n α, B.IsFor A ∧ B.IsValid ∧ B.card = k }.Nonempty :=
    ⟨(trivialMacroScheme A).card, trivialMacroScheme A, trivialMacroScheme_isFor A,
      trivialMacroScheme_isValid A, rfl⟩
  exact Nat.sInf_mem hne

/-! ## Lemma 4 (`lemma:reduction`, `main.tex:468-475`): Macro Scheme to SSES Reduction -/

/-- Linear-time conversion of a list of macro phrases into an SSES representation
(`main.tex:472-474`), charging 1 elementary step per phrase. -/
def macroToSSESM {m n : ℕ} {α : Type*} [DecidableEq α] :
    List (MacroPhrase m n α) → TimeM ℕ (SSESRepr m n α)
  | [] => pure ⟨∅, ∅⟩
  | ph :: phs => do
    let _ ← TimeM.tick 1
    let rest ← macroToSSESM phs
    match ph with
    | .explicit r c v => pure ⟨rest.eqs, insert ⟨r, c, v⟩ rest.chars⟩
    | .copy dr dc sr sc len hpos hdr hdc hsr hsc =>
      pure ⟨insert (MacroPhrase.copyEq dr dc sr sc len hpos hdr hdc hsr hsc) rest.eqs, rest.chars⟩

private theorem macroToSSESM_spec {m n : ℕ} {α : Type*} [DecidableEq α]
    (L : List (MacroPhrase m n α)) :
    let res := macroToSSESM L
    res.time = L.length ∧
    (∀ e, e ∈ res.ret.eqs ↔
      ∃ dr dc sr sc len hpos hdr hdc hsr hsc,
        MacroPhrase.copy dr dc sr sc len hpos hdr hdc hsr hsc ∈ L ∧
        e = MacroPhrase.copyEq dr dc sr sc len hpos hdr hdc hsr hsc) ∧
    (∀ ch, ch ∈ res.ret.chars ↔ MacroPhrase.explicit ch.row ch.col ch.val ∈ L) := by
  induction L with
  | nil =>
    refine ⟨rfl, fun e => by simp [macroToSSESM], fun ch => by simp [macroToSSESM]⟩
  | cons ph phs ih =>
    rcases ih with ⟨ht, heqs, hchars⟩
    cases ph with
    | explicit r c v =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [macroToSSESM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ht,
          List.length_cons]
        omega
      · intro e
        simp only [macroToSSESM, TimeM.ret_bind, TimeM.ret_pure, heqs, List.mem_cons,
          reduceCtorEq, false_or]
      · intro ch
        simp only [macroToSSESM, TimeM.ret_bind, TimeM.ret_pure, Finset.mem_insert, hchars,
          List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr h
        · rintro (h | h)
          · left; cases h; rfl
          · exact Or.inr h
    | copy dr dc sr sc len hpos hdr hdc hsr hsc =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [macroToSSESM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ht,
          List.length_cons]
        omega
      · intro e
        simp only [macroToSSESM, TimeM.ret_bind, TimeM.ret_pure, Finset.mem_insert, heqs,
          List.mem_cons]
        constructor
        · rintro (rfl | ⟨dr', dc', sr', sc', len', hp', h1', h2', h3', h4', hmem, rfl⟩)
          · exact ⟨dr, dc, sr, sc, len, hpos, hdr, hdc, hsr, hsc, Or.inl rfl, rfl⟩
          · exact ⟨dr', dc', sr', sc', len', hp', h1', h2', h3', h4', Or.inr hmem, rfl⟩
        · rintro ⟨dr', dc', sr', sc', len', hp', h1', h2', h3', h4', hmem | hmem, rfl⟩
          · cases hmem; exact Or.inl rfl
          · exact Or.inr ⟨dr', dc', sr', sc', len', hp', h1', h2', h3', h4', hmem, rfl⟩
      · intro ch
        simp only [macroToSSESM, TimeM.ret_bind, TimeM.ret_pure, hchars, List.mem_cons,
          reduceCtorEq, false_or]

private theorem macroToSSESM_size_eq {m n : ℕ} {α : Type*} [DecidableEq α]
    (B : MacroScheme m n α) : (macroToSSESM B.toList).ret.size = B.card := by
  have hsp := macroToSSESM_spec B.toList
  rcases hsp with ⟨_, heqs, hchars⟩
  set R := (macroToSSESM B.toList).ret
  let f : MacroPhrase m n α → Sum (Equation m n) (CharAssignment m n α) := fun ph =>
    match ph with
    | .copy dr dc sr sc len hpos hdr hdc hsr hsc =>
      Sum.inl (MacroPhrase.copyEq dr dc sr sc len hpos hdr hdc hsr hsc)
    | .explicit r c v => Sum.inr ⟨r, c, v⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      MacroPhrase.copyEq, Equation.mk.injEq, CharAssignment.mk.injEq] at hab
    · rcases hab with ⟨rfl, rfl, rfl⟩; rfl
    · rcases hab with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  have himg : B.image f = R.eqs.image Sum.inl ∪ R.chars.image Sum.inr := by
    ext x
    simp only [Finset.mem_image, Finset.mem_union]
    cases x with
    | inl e =>
      simp only [reduceCtorEq, and_false, exists_false, or_false, Sum.inl.injEq, exists_eq_right]
      rw [heqs]
      constructor
      · rintro ⟨ph, hph, hfe⟩
        cases ph with
        | explicit _ _ _ => simp [f] at hfe
        | copy dr dc sr sc len hp h1 h2 h3 h4 =>
          simp only [f, Sum.inl.injEq] at hfe
          exact ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, Finset.mem_toList.mpr hph, hfe.symm⟩
      · rintro ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, hmem, rfl⟩
        exact ⟨MacroPhrase.copy dr dc sr sc len hp h1 h2 h3 h4, Finset.mem_toList.mp hmem, rfl⟩
    | inr ch =>
      simp only [reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right]
      rw [hchars]
      constructor
      · rintro ⟨ph, hph, hfe⟩
        cases ph with
        | copy _ _ _ _ _ _ _ _ _ _ => simp [f] at hfe
        | explicit r c v =>
          simp only [f, Sum.inr.injEq] at hfe
          cases hfe
          exact Finset.mem_toList.mpr hph
      · intro hmem
        exact ⟨MacroPhrase.explicit ch.row ch.col ch.val, Finset.mem_toList.mp hmem, rfl⟩
  have hdisj : Disjoint (R.eqs.image (Sum.inl : Equation m n → _))
      (R.chars.image (Sum.inr : CharAssignment m n α → _)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  rw [← Finset.card_image_of_injective B hfinj, himg, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, SSESRepr.size_eq]

/-- **Lemma 4 (`lemma:reduction`, `main.tex:468-475`)**: for any valid square bidirectional macro
scheme `B` for `A ∈ α^{m × n}`, `macroToSSESM B.toList` computes in `|B|` steps an SSES
representation `R` of exact size `|B|` whose unique solution is `A`. -/
theorem lemma_reduction {m n : ℕ} {α : Type*} [DecidableEq α]
    {A : Matrix (Fin m) (Fin n) α} {B : MacroScheme m n α}
    (hfor : B.IsFor A) (hval : B.IsValid) :
    let res := macroToSSESM B.toList
    res.time = B.card ∧
    res.ret.size = B.card ∧
    res.ret.HasUniqueSolution A := by
  have hsp := macroToSSESM_spec B.toList
  rcases hsp with ⟨ht, heqs, hchars⟩
  set R := (macroToSSESM B.toList).ret
  refine ⟨ht.trans (Finset.length_toList B), macroToSSESM_size_eq B, ?_⟩
  have hsol : R.IsSolution A := by
    refine ⟨isSolution_iff.mpr ?_, ?_⟩
    · intro e heE
      rcases (heqs e).mp heE with ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, hmem, rfl⟩
      exact hfor.2 dr dc sr sc len hp h1 h2 h3 h4 (Finset.mem_toList.mp hmem)
    · intro ch hch
      exact hfor.1 ch.row ch.col ch.val (Finset.mem_toList.mp ((hchars ch).mp hch))
  refine hasUniqueSolution_of_forall_reachable_char hsol fun p => ?_
  obtain ⟨k, seq, h0, hstep, hlast⟩ := hval p
  obtain ⟨v, hv⟩ := MacroScheme.none_mem_follow_iff.mp hlast
  have hch : (⟨(seq (Fin.last k)).1, (seq (Fin.last k)).2, v⟩ : CharAssignment m n α) ∈ R.chars :=
    (hchars _).mpr (Finset.mem_toList.mpr hv)
  refine ⟨⟨(seq (Fin.last k)).1, (seq (Fin.last k)).2, v⟩, hch, ?_⟩
  have hreach_idx : ∀ (i : ℕ) (hi : i ≤ k),
      (posGraph R.eqs).Reachable (seq ⟨0, Nat.zero_lt_succ k⟩) (seq ⟨i, Nat.lt_succ_of_le hi⟩) := by
    intro i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.le_of_succ_le hi)
      have hs := hstep ⟨i, hi⟩
      rcases MacroScheme.some_mem_follow_iff.mp hs with
        ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, hmem, hdr1, hdr2, hdc1, hdc2, hq1, hq2⟩
      set e := MacroPhrase.copyEq dr dc sr sc len hp h1 h2 h3 h4
      have heR : e ∈ R.eqs :=
        (heqs e).mpr ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, Finset.mem_toList.mpr hmem, rfl⟩
      set p₁ := seq ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩
      set p₂ := seq ⟨i + 1, Nat.lt_succ_of_le hi⟩
      have hp1_eq : seq (⟨i, hi⟩ : Fin k).castSucc = p₁ := rfl
      have hp2_eq : seq (⟨i, hi⟩ : Fin k).succ = p₂ := rfl
      rw [hp1_eq] at hdr1 hdr2 hdc1 hdc2 hq1 hq2
      rw [hp2_eq] at hq1 hq2
      have hpairs : e.Pairs p₁ p₂ := by
        rw [Equation.pairs_iff]
        dsimp only [e, MacroPhrase.copyEq]
        refine ⟨p₁.1.val - dr, p₁.2.val - dc, by omega, by omega,
          Or.inl ⟨by omega, by omega, hq1, hq2⟩⟩
      have hedge : (posGraph R.eqs).Reachable p₁ p₂ := by
        by_cases heq : p₁ = p₂
        · rw [heq]
        · exact SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨heq, e, heR, hpairs⟩)
      exact hprev.trans hedge
  have hfin := hreach_idx k (le_refl k)
  simpa only [Fin.zero_eta, h0, Fin.last] using hfin

/-! ## Lemma 5 (`main.tex:481-490`): Equivalence of `s(A)` and `b_□(A)` up to Factor 2 -/

/-- Left inequality of **Lemma 5 (`main.tex:482`)**: `s(A) ≤ b_□(A)` (holds unconditionally for
every alphabet `α`). -/
theorem ssesMeasure_le_bsqMeasure {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    ssesMeasure A ≤ bsqMeasure A := by
  classical
  obtain ⟨B, hfor, hval, hcard⟩ := exists_macroScheme_eq_bsqMeasure A
  have hred := lemma_reduction hfor hval
  rw [← hcard, ← hred.2.1]
  exact ssesMeasure_le_of_hasUniqueSolution hred.2.2

/-- Right inequality of **Lemma 5 (`main.tex:482`)**: `b_□(A) ≤ 2 s(A)` over any non-singleton
alphabet (`|Σ| ≥ 2`, i.e., `[Nontrivial α]`). See `counterexample_bsq_le_two_s_singleton` for the
necessity of `[Nontrivial α]`. -/
theorem bsqMeasure_le_two_mul_ssesMeasure {m n : ℕ} {α : Type*} [Nontrivial α]
    (A : Matrix (Fin m) (Fin n) α) :
    bsqMeasure A ≤ 2 * ssesMeasure A := by
  classical
  obtain ⟨R, huniq, hsize⟩ := exists_ssesRepr_eq_ssesMeasure A
  let expSet : MacroScheme m n α :=
    R.chars.image fun ch => MacroPhrase.explicit ch.row ch.col ch.val
  let fwdSet : MacroScheme m n α :=
    R.eqs.image fun e => MacroPhrase.copy e.r₁ e.c₁ e.r₂ e.c₂ e.len e.len_pos
      e.r₁_bound e.c₁_bound e.r₂_bound e.c₂_bound
  let bwdSet : MacroScheme m n α :=
    R.eqs.image fun e => MacroPhrase.copy e.r₂ e.c₂ e.r₁ e.c₁ e.len e.len_pos
      e.r₂_bound e.c₂_bound e.r₁_bound e.c₁_bound
  let B : MacroScheme m n α := expSet ∪ (fwdSet ∪ bwdSet)
  have hcard : B.card ≤ 2 * R.size := by
    have h1 : B.card ≤ expSet.card + (fwdSet ∪ bwdSet).card := Finset.card_union_le _ _
    have h2 : (fwdSet ∪ bwdSet).card ≤ fwdSet.card + bwdSet.card := Finset.card_union_le _ _
    have h3 : expSet.card ≤ R.chars.card := Finset.card_image_le
    have h4 : fwdSet.card ≤ R.eqs.card := Finset.card_image_le
    have h5 : bwdSet.card ≤ R.eqs.card := Finset.card_image_le
    rw [SSESRepr.size_eq]
    omega
  have hfor : B.IsFor A := by
    refine ⟨?_, ?_⟩
    · intro r c v hv
      simp only [B, expSet, fwdSet, bwdSet, Finset.mem_union, Finset.mem_image,
        reduceCtorEq, and_false, exists_false, or_false] at hv
      rcases hv with ⟨ch, hch, heq⟩
      cases heq
      exact huniq.1.2 ch hch
    · intro dr dc sr sc len hpos hdr hdc hsr hsc hmem
      simp only [B, expSet, fwdSet, bwdSet, Finset.mem_union, Finset.mem_image,
        reduceCtorEq, and_false, exists_false, false_or] at hmem
      rcases hmem with ⟨e, heE, heq⟩ | ⟨e, heE, heq⟩
      · cases heq
        exact (isSolution_iff.mp huniq.1.1) e heE
      · cases heq
        rw [Equation.satisfies_iff]
        intro u v hu hv
        exact ((Equation.satisfies_iff.mp ((isSolution_iff.mp huniq.1.1) e heE)) u v hu hv).symm
  have hval : B.IsValid := by
    intro p
    obtain ⟨ch, hch, hreach⟩ := exists_char_reachable_of_hasUniqueSolution huniq p
    obtain ⟨w⟩ := hreach
    have hwalk_seq : ∀ {a b : Fin m × Fin n}, (posGraph R.eqs).Walk a b →
        ∃ (k : ℕ) (seq : Fin (k + 1) → Fin m × Fin n),
          seq 0 = a ∧ seq (Fin.last k) = b ∧
          ∀ h : Fin k, some (seq h.succ) ∈ B.follow (seq h.castSucc) := by
      intro a b wl
      induction wl with
      | @nil a =>
        exact ⟨0, fun _ => a, rfl, rfl, fun h => Fin.elim0 h⟩
      | @cons a b c hab wl' ih =>
        rcases ih with ⟨k, seq', h0', hlast', hstep'⟩
        let seq : Fin (k + 2) → Fin m × Fin n := fun i =>
          if hi : i.val = 0 then a else seq' ⟨i.val - 1, by omega⟩
        refine ⟨k + 1, seq, by dsimp [seq], ?_, ?_⟩
        · dsimp only [seq]
          rw [dite_eq_right_iff.mpr (by simp)]
          simpa [Fin.last] using hlast'
        · intro h
          by_cases hz : h.val = 0
          · have hs0 : seq h.castSucc = a := by
              dsimp only [seq]; rw [dite_eq_left (show h.castSucc.val = 0 from hz)]
            have hs1 : seq h.succ = b := by
              dsimp only [seq]
              have hne : h.succ.val ≠ 0 := by rw [Fin.val_succ]; omega
              rw [dite_eq_right_iff.mpr (fun he => (hne he).elim)]
              have hidx : (⟨h.succ.val - 1, by omega⟩ : Fin (k + 1)) = 0 := by
                apply Fin.ext; dsimp; exact hz
              rw [hidx, h0']
            rw [hs0, hs1]
            rcases posGraph_adj_iff.mp hab with ⟨_, e, heE, hpairs⟩
            rcases Equation.pairs_iff.mp hpairs with ⟨u, v, hu, hv, hdir⟩
            rw [MacroScheme.some_mem_follow_iff]
            rcases hdir with ⟨ha1, ha2, hb1, hb2⟩ | ⟨ha1, ha2, hb1, hb2⟩
            · refine ⟨e.r₁, e.c₁, e.r₂, e.c₂, e.len, e.len_pos, e.r₁_bound, e.c₁_bound,
                e.r₂_bound, e.c₂_bound, ?_, by omega, by omega, by omega, by omega, by omega,
                by omega⟩
              exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, heE, rfl⟩))
            · refine ⟨e.r₂, e.c₂, e.r₁, e.c₁, e.len, e.len_pos, e.r₂_bound, e.c₂_bound,
                e.r₁_bound, e.c₁_bound, ?_, by omega, by omega, by omega, by omega, by omega,
                by omega⟩
              exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨e, heE, rfl⟩))
          · let j : Fin k := ⟨h.val - 1, by omega⟩
            have hs0 : seq h.castSucc = seq' j.castSucc := by
              dsimp only [seq]
              have hne0 : h.castSucc.val ≠ 0 := hz
              rw [dite_eq_right_iff.mpr (fun he => (hne0 he).elim)]
              rfl
            have hs1 : seq h.succ = seq' j.succ := by
              dsimp only [seq]
              have hne : h.succ.val ≠ 0 := by rw [Fin.val_succ]; omega
              rw [dite_eq_right_iff.mpr (fun he => (hne he).elim)]
              congr 1; apply Fin.ext; simp [j]; omega
            rw [hs0, hs1]
            exact hstep' j
    obtain ⟨k, seq, h0, hlast, hstep⟩ := hwalk_seq w
    refine ⟨k, seq, h0, hstep, ?_⟩
    rw [hlast, MacroScheme.none_mem_follow_iff]
    exact ⟨ch.val, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ch, hch, rfl⟩)⟩
  calc
    bsqMeasure A ≤ B.card := bsqMeasure_le_of_valid hfor hval
    _ ≤ 2 * R.size := hcard
    _ = 2 * ssesMeasure A := by rw [hsize]

/-- **Lemma 5 (`main.tex:481-490`)**: for every matrix `A` over a non-singleton alphabet
(`[Nontrivial α]`), `s(A) ≤ b_□(A) ≤ 2 s(A)`. -/
theorem lemma_s_le_bsq_le_two_s {m n : ℕ} {α : Type*} [Nontrivial α]
    (A : Matrix (Fin m) (Fin n) α) :
    ssesMeasure A ≤ bsqMeasure A ∧ bsqMeasure A ≤ 2 * ssesMeasure A :=
  ⟨ssesMeasure_le_bsqMeasure A, bsqMeasure_le_two_mul_ssesMeasure A⟩

/-- **Sharpness counterexample for Lemma 5 (`main.tex:481-482`) without `[Nontrivial α]`**:
over a singleton alphabet `α = Fin 1`, the `1 × 1` matrix `A = (0)` has `s(A) = 0` (the empty
SSES representation `⟨∅, ∅⟩` already has `A` as its unique solution because `Matrix (Fin 1) (Fin 1)
(Fin 1)` is subsingleton), while every valid macro scheme requires at least one explicit symbol so
`b_□(A) = 1 > 2 * 0 = 2 s(A)`. -/
theorem counterexample_bsq_le_two_s_singleton :
    let A : Matrix (Fin 1) (Fin 1) (Fin 1) := fun _ _ => 0
    ssesMeasure A = 0 ∧ bsqMeasure A = 1 ∧ ¬ (bsqMeasure A ≤ 2 * ssesMeasure A) := by
  let A : Matrix (Fin 1) (Fin 1) (Fin 1) := fun _ _ => 0
  have hs0 : ssesMeasure A = 0 := by
    have huniq : (⟨∅, ∅⟩ : SSESRepr 1 1 (Fin 1)).HasUniqueSolution A := by
      refine ⟨⟨isSolution_iff.mpr (fun _ he => (Finset.notMem_empty _ he).elim),
        fun _ hc => (Finset.notMem_empty _ hc).elim⟩, fun B _ => ?_⟩
      funext r c
      exact Subsingleton.elim _ _
    have hle := ssesMeasure_le_of_hasUniqueSolution huniq
    have hsz : (⟨∅, ∅⟩ : SSESRepr 1 1 (Fin 1)).size = 0 := by rfl
    omega
  have hb1 : bsqMeasure A = 1 := by
    have hle : bsqMeasure A ≤ 1 := by
      have hcard : (trivialMacroScheme A).card ≤ 1 := by
        simpa [trivialMacroScheme] using
          (Finset.card_image_le (s := (Finset.univ : Finset (Fin 1 × Fin 1)))
            (f := fun p => MacroPhrase.explicit p.1 p.2 (A p.1 p.2)))
      exact (bsqMeasure_le_of_valid (trivialMacroScheme_isFor A)
        (trivialMacroScheme_isValid A)).trans hcard
    have hge : 1 ≤ bsqMeasure A := by
      obtain ⟨B, _, hval, hcard⟩ := exists_macroScheme_eq_bsqMeasure A
      obtain ⟨k, seq, _, _, hlast⟩ := hval (0, 0)
      obtain ⟨v, hv⟩ := MacroScheme.none_mem_follow_iff.mp hlast
      have hne : B.Nonempty := ⟨_, hv⟩
      have hpos : 0 < B.card := Finset.card_pos.mpr hne
      omega
    omega
  exact ⟨hs0, hb1, by rw [hs0, hb1]; omega⟩

/-! ## Corollary 1 (`main.tex:499-501`): Optimal 2D Macro Scheme Decompression -/

/-- Fill a component-to-symbol lookup table from a list of character assignments in `|Ch|` steps. -/
private def buildCharTableM {m n : ℕ} {α : Type*} (Φ : Matrix (Fin m) (Fin n) ℕ)
    (hΦ : ∀ r c, Φ r c < m * n) :
    List (CharAssignment m n α) → TimeM ℕ (Fin (m * n) → Option α)
  | [] => pure (fun _ => none)
  | ch :: chs => do
    let _ ← TimeM.tick 1
    let tbl ← buildCharTableM Φ hΦ chs
    pure (Function.update tbl ⟨Φ ch.row ch.col, hΦ ch.row ch.col⟩ (some ch.val))

private theorem buildCharTableM_time {m n : ℕ} {α : Type*} (Φ : Matrix (Fin m) (Fin n) ℕ)
    (hΦ : ∀ r c, Φ r c < m * n) (L : List (CharAssignment m n α)) :
    (buildCharTableM Φ hΦ L).time = L.length := by
  induction L with
  | nil => rfl
  | cons ch chs ih =>
    simp only [buildCharTableM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih,
      List.length_cons]
    omega

private theorem buildCharTableM_apply_eq_some {m n : ℕ} {α : Type*}
    {Φ : Matrix (Fin m) (Fin n) ℕ} {hΦ : ∀ r c, Φ r c < m * n}
    {A : Matrix (Fin m) (Fin n) α}
    (L : List (CharAssignment m n α))
    (hcons : ∀ ch ∈ L, A ch.row ch.col = ch.val)
    (hΦ_A : ∀ r₁ c₁ r₂ c₂, Φ r₁ c₁ = Φ r₂ c₂ → A r₁ c₁ = A r₂ c₂)
    {r : Fin m} {c : Fin n} (hex : ∃ ch ∈ L, Φ ch.row ch.col = Φ r c) :
    (buildCharTableM Φ hΦ L).ret ⟨Φ r c, hΦ r c⟩ = some (A r c) := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons ch chs ih =>
    simp only [buildCharTableM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases heq : (⟨Φ ch.row ch.col, hΦ ch.row ch.col⟩ : Fin (m * n)) = ⟨Φ r c, hΦ r c⟩
    · rw [heq, Function.update_self]
      have hval : Φ ch.row ch.col = Φ r c := congrArg Fin.val heq
      rw [← hcons ch List.mem_cons_self, hΦ_A _ _ _ _ hval]
    · rw [Function.update_of_ne (Ne.symm heq)]
      apply ih (fun x hx => hcons x (List.mem_cons_of_mem ch hx))
      rcases hex with ⟨ch', hmem, hφ⟩
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact (heq (Fin.ext hφ)).elim
      · exact ⟨ch', htail, hφ⟩

/-- Optimal 2D macro-scheme decompression algorithm (**Corollary 1**, `main.tex:499-501`):
1. converts `B` to an SSES representation `R` via Lemma 4 (`macroToSSESM`);
2. solves `R.eqs` via Theorem 1 (`solveSSESM`) to obtain `0`-short `E''` and component labels `Φ`;
3. populates the per-component symbol table from `R.chars` (`|R.chars|` steps);
4. reads out the `m × n` decompressed matrix (`m * n` steps). -/
noncomputable def decompressMacroM {m n : ℕ} {α : Type*} [DecidableEq α]
    (B : MacroScheme m n α) :
    TimeM WorkCost (Finset (TypedEquation m n) × Matrix (Fin m) (Fin n) (Option α)) :=
  let redRes := macroToSSESM B.toList
  let solRes := solveSSESM redRes.ret.eqs
  let hΦ : ∀ r c, solRes.ret.2 r c < m * n := solveSSESM_ret_snd_lt redRes.ret.eqs
  let tblRes := buildCharTableM solRes.ret.2 hΦ redRes.ret.chars.toList
  ⟨(solRes.ret.1, fun r c => tblRes.ret ⟨solRes.ret.2 r c, hΦ r c⟩),
    ⟨redRes.time, 0⟩ + solRes.time + ⟨tblRes.time, 0⟩ + ⟨m * n, 0⟩⟩

/-- **Corollary 1 (`main.tex:499-501`)**: any valid square bidirectional macro scheme `B` of size
`b = B.card` for an `m × n` matrix `A` is decompressed exactly by `decompressMacroM B` with:
1. exact recovery: `out r c = some (A r c)` for every `(r, c) ∈ Fin m × Fin n`;
2. elementary steps `splitSteps ≤ 3 * B.card + 1239517 * (m * n)` (`O(b + m * n)`);
3. total MSF input edges `msfEdges ≤ B.card + 78516 * (m * n)` (`O(b + m * n)`);
4. the final connected-component phase on `G = posGraphCSR (E''.image TypedEquation.toEquation)`
   has `G.n = m * n`, `G.m ≤ 32 * (m * n)`, and runs on the Word RAM via
   `Cslib.Algorithms.WordRAM.DFS.sccCode` in `≤ 256 * (33 * (m * n) + 1)` instructions. -/
theorem corollary_decompress {m n : ℕ} {α : Type*} [DecidableEq α]
    {A : Matrix (Fin m) (Fin n) α} {B : MacroScheme m n α}
    (hfor : B.IsFor A) (hval : B.IsValid) :
    let res := decompressMacroM B
    let E'' := res.ret.1
    let out := res.ret.2
    let G := posGraphCSR (E''.image TypedEquation.toEquation)
    (∀ r c, out r c = some (A r c)) ∧
    res.time.splitSteps ≤ 3 * B.card + 1239517 * (m * n) ∧
    res.time.msfEdges ≤ B.card + 78516 * (m * n) ∧
    G.n = m * n ∧
    G.m ≤ 32 * (m * n) ∧
    ∀ w : ℕ, Cslib.WordRAM.Fits w G.wordBound →
      ∃ y, Cslib.WordRAM.ExecWithin w Cslib.Algorithms.WordRAM.DFS.sccCode
        (Cslib.WordRAM.Data.init G.encodeCSR) y (256 * (33 * (m * n) + 1) - 1) ∧
        Cslib.WordRAM.outputList y.mem
          (y.regs Cslib.Algorithms.WordRAM.DFS.Reg.outReg) =
            Cslib.Algorithms.WordRAM.DFS.sccWords G := by
  have hred := lemma_reduction hfor hval
  set R := (macroToSSESM B.toList).ret
  have hth := theorem_main R.eqs
  rcases hth with ⟨heq, hshort, hacyc, hcard, hΦ_iff, _, hsteps, hmsf, hGn, hGm, hwram⟩
  set sol := solveSSESM R.eqs
  set E'' := sol.ret.1
  set Φ := sol.ret.2
  have hRsize : R.eqs.card + R.chars.card = B.card := hred.2.1
  have hret1 : (decompressMacroM B).ret.1 = E'' := rfl
  have hΦ_A : ∀ r₁ c₁ r₂ c₂, Φ r₁ c₁ = Φ r₂ c₂ → A r₁ c₁ = A r₂ c₂ := by
    intro r₁ c₁ r₂ c₂ hφ
    have hgs := (hΦ_iff (r₁, c₁) (r₂, c₂)).mp hφ
    obtain ⟨g, hg⟩ := (isSolution_iff_exists_remap R.eqs A).mp hred.2.2.1.1
    rw [hg]
    change g (genericSolution R.eqs r₁ c₁) = g (genericSolution R.eqs r₂ c₂)
    rw [hgs]
  have hsp := macroToSSESM_spec B.toList
  have hcov : ∀ r c, ∃ ch ∈ R.chars.toList, Φ ch.row ch.col = Φ r c := by
    intro r c
    obtain ⟨k, seq, h0, hstep, hlast⟩ := hval (r, c)
    obtain ⟨v, hv⟩ := MacroScheme.none_mem_follow_iff.mp hlast
    have hch : (⟨(seq (Fin.last k)).1, (seq (Fin.last k)).2, v⟩ : CharAssignment m n α) ∈
        R.chars := (hsp.2.2 _).mpr (Finset.mem_toList.mpr hv)
    refine ⟨⟨(seq (Fin.last k)).1, (seq (Fin.last k)).2, v⟩, Finset.mem_toList.mpr hch, ?_⟩
    have hgoal := hΦ_iff (seq (Fin.last k)) (r, c)
    rw [genericSolution_eq_iff_reachable] at hgoal
    apply hgoal.mpr
    have hreach_idx : ∀ (i : ℕ) (hi : i ≤ k),
        (posGraph R.eqs).Reachable (seq ⟨0, Nat.zero_lt_succ k⟩)
          (seq ⟨i, Nat.lt_succ_of_le hi⟩) := by
      intro i
      induction i with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.le_of_succ_le hi)
        rcases MacroScheme.some_mem_follow_iff.mp (hstep ⟨i, hi⟩) with
          ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, hmem, hdr1, hdr2, hdc1, hdc2, hq1, hq2⟩
        set e := MacroPhrase.copyEq dr dc sr sc len hp h1 h2 h3 h4
        have heR : e ∈ R.eqs :=
          (hsp.2.1 e).mpr ⟨dr, dc, sr, sc, len, hp, h1, h2, h3, h4, Finset.mem_toList.mpr hmem, rfl⟩
        set p₁ := seq ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩
        set p₂ := seq ⟨i + 1, Nat.lt_succ_of_le hi⟩
        have hp1_eq : seq (⟨i, hi⟩ : Fin k).castSucc = p₁ := rfl
        have hp2_eq : seq (⟨i, hi⟩ : Fin k).succ = p₂ := rfl
        rw [hp1_eq] at hdr1 hdr2 hdc1 hdc2 hq1 hq2
        rw [hp2_eq] at hq1 hq2
        have hpairs : e.Pairs p₁ p₂ := by
          rw [Equation.pairs_iff]
          dsimp only [e, MacroPhrase.copyEq]
          refine ⟨p₁.1.val - dr, p₁.2.val - dc, by omega, by omega,
            Or.inl ⟨by omega, by omega, hq1, hq2⟩⟩
        have hedge : (posGraph R.eqs).Reachable p₁ p₂ := by
          by_cases hpeq : p₁ = p₂
          · rw [hpeq]
          · exact SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨hpeq, e, heR, hpairs⟩)
        exact hprev.trans hedge
    have hfin := hreach_idx k (le_refl k)
    exact (by simpa only [Fin.zero_eta, h0, Fin.last] using hfin :
      (posGraph R.eqs).Reachable (r, c) (seq (Fin.last k))).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c
    change (buildCharTableM Φ (solveSSESM_ret_snd_lt R.eqs) R.chars.toList).ret
      ⟨Φ r c, solveSSESM_ret_snd_lt R.eqs r c⟩ = some (A r c)
    exact buildCharTableM_apply_eq_some R.chars.toList
      (fun ch hch => hred.2.2.1.2 ch (Finset.mem_toList.mp hch)) hΦ_A (hcov r c)
  · simp only [decompressMacroM, WorkCost.add_splitSteps, buildCharTableM_time,
      Finset.length_toList]
    have hred_t : (macroToSSESM B.toList).time = B.card := hred.1
    dsimp only [sol, R] at hsteps hRsize ⊢
    omega
  · simp only [decompressMacroM, WorkCost.add_msfEdges, zero_add, add_zero]
    dsimp only [sol, R] at hmsf hRsize ⊢
    omega
  · rw [hret1]; exact hGn
  · rw [hret1]; exact hGm
  · intro w hfit
    rw [hret1] at hfit ⊢
    exact hwram w hfit

/-! ## Figure 1 (`main.tex:465`): `s(exampleMatrix) = 10` & Non-Degenerate Joint Witness -/

/-- The 8 explicit character assignments for the `4 × 4` matrix of Figure 1 (`main.tex:465`). -/
def exampleChars : Finset (CharAssignment 4 4 (Fin 8)) :=
  { ⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 3⟩,
    ⟨2, 2, 4⟩, ⟨2, 3, 5⟩, ⟨3, 2, 6⟩, ⟨3, 3, 7⟩ }

/-- The size-10 SSES representation of Figure 1 (`exampleSystem` + `exampleChars`). -/
def exampleSSESRepr : SSESRepr 4 4 (Fin 8) where
  eqs := exampleSystem
  chars := exampleChars

theorem exampleSSESRepr_size : exampleSSESRepr.size = 10 := by
  rw [SSESRepr.size_eq, exampleSSESRepr]
  have h1 : exampleSystem.card = 2 := exampleSystem_card
  have h2 : exampleChars.card = 8 := by decide
  dsimp only
  omega

theorem exampleSSESRepr_hasUniqueSolution :
    exampleSSESRepr.HasUniqueSolution exampleMatrix := by
  have hsol : exampleSSESRepr.IsSolution exampleMatrix := by
    refine ⟨exampleMatrix_isSolution, ?_⟩
    intro ch hch
    simp only [exampleSSESRepr, exampleChars, Finset.mem_insert, Finset.mem_singleton] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine hasUniqueSolution_of_forall_reachable_char hsol fun p => ?_
  have hfind : ∀ p : Fin 4 × Fin 4,
      ∃ ch ∈ exampleChars, exampleMatrix p.1 p.2 = exampleMatrix ch.row ch.col := by
    rintro ⟨r, c⟩
    fin_cases r <;> fin_cases c
    · exact ⟨⟨0, 0, 0⟩, by decide, by decide⟩
    · exact ⟨⟨0, 1, 1⟩, by decide, by decide⟩
    · exact ⟨⟨0, 0, 0⟩, by decide, by decide⟩
    · exact ⟨⟨0, 1, 1⟩, by decide, by decide⟩
    · exact ⟨⟨1, 0, 2⟩, by decide, by decide⟩
    · exact ⟨⟨1, 1, 3⟩, by decide, by decide⟩
    · exact ⟨⟨1, 0, 2⟩, by decide, by decide⟩
    · exact ⟨⟨1, 1, 3⟩, by decide, by decide⟩
    · exact ⟨⟨0, 0, 0⟩, by decide, by decide⟩
    · exact ⟨⟨0, 1, 1⟩, by decide, by decide⟩
    · exact ⟨⟨2, 2, 4⟩, by decide, by decide⟩
    · exact ⟨⟨2, 3, 5⟩, by decide, by decide⟩
    · exact ⟨⟨1, 0, 2⟩, by decide, by decide⟩
    · exact ⟨⟨1, 1, 3⟩, by decide, by decide⟩
    · exact ⟨⟨3, 2, 6⟩, by decide, by decide⟩
    · exact ⟨⟨3, 3, 7⟩, by decide, by decide⟩
  obtain ⟨ch, hch, heq⟩ := hfind p
  exact ⟨ch, hch, (exampleMatrix_eq_iff_reachable p (ch.row, ch.col)).mp heq⟩

/-- Every equation of side `≥ 3` satisfied by `exampleMatrix` is trivial (`r₁ = r₂ ∧ c₁ = c₂`),
because every `3 × 3` submatrix covers cell `(2, 2)`, where symbol `4` occurs uniquely. -/
private theorem exampleMatrix_eq_trivial_of_three_le {e : Equation 4 4}
    (hsat : e.Satisfies exampleMatrix) (hlen : 3 ≤ e.len) : e.r₁ = e.r₂ ∧ e.c₁ = e.c₂ := by
  have hr1 : e.r₁ ≤ 1 := by have := e.r₁_bound; omega
  have hc1 : e.c₁ ≤ 1 := by have := e.c₁_bound; omega
  have hr2 : e.r₂ ≤ 1 := by have := e.r₂_bound; omega
  have hc2 : e.c₂ ≤ 1 := by have := e.c₂_bound; omega
  have hu : 2 - e.r₁ < e.len := by omega
  have hv : 2 - e.c₁ < e.len := by omega
  have hval := (Equation.satisfies_iff.mp hsat) (2 - e.r₁) (2 - e.c₁) hu hv
  have h1r : (⟨e.r₁ + (2 - e.r₁), by have := e.r₁_bound; omega⟩ : Fin 4) = 2 :=
    Fin.ext (by dsimp; omega)
  have h1c : (⟨e.c₁ + (2 - e.c₁), by have := e.c₁_bound; omega⟩ : Fin 4) = 2 :=
    Fin.ext (by dsimp; omega)
  rw [h1r, h1c] at hval
  have h4 : exampleMatrix 2 2 = 4 := by decide
  rw [h4] at hval
  have huniq4 : ∀ r c : Fin 4, exampleMatrix r c = 4 → r = 2 ∧ c = 2 := by
    intro r c h
    fin_cases r <;> fin_cases c <;>
      first | exact ⟨rfl, rfl⟩ | (exfalso; revert h; decide)
  obtain ⟨h2r, h2c⟩ := huniq4 _ _ hval.symm
  have h2r' : e.r₂ + (2 - e.r₁) = 2 := congrArg Fin.val h2r
  have h2c' : e.c₂ + (2 - e.c₁) = 2 := congrArg Fin.val h2c
  omega

/-- Adding one edge to a finite undirected graph merges at most two equivalence classes, so any
hitting set `S` intersecting every connected component satisfies `|V| ≤ |S| + |E|`. -/
private theorem card_le_hitting_add_edges {V : Type*} [Fintype V]
    (Elist : List (V × V)) (S : Finset V)
    (hS : ∀ p : V, ∃ s ∈ S, Relation.EqvGen (fun x y => (x, y) ∈ Elist) p s) :
    Fintype.card V ≤ S.card + Elist.length := by
  classical
  induction Elist generalizing S with
  | nil =>
    have hsub : (Finset.univ : Finset V) ⊆ S := by
      intro p _
      obtain ⟨s, hs, hrel⟩ := hS p
      have hpeq : p = s := by
        have hnil : ∀ {a b : V}, Relation.EqvGen (fun x y => (x, y) ∈ ([] : List (V × V))) a b →
            a = b := by
          intro a b h
          induction h with
          | rel _ _ h => cases h
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact hnil hrel
      rwa [hpeq]
    simpa [Finset.card_univ] using Finset.card_le_card hsub
  | cons ab rest ih =>
    let R := Relation.EqvGen (fun x y : V => (x, y) ∈ rest)
    let P : V → V → Prop := fun x y => R x y ∨ ((R x ab.1 ∨ R x ab.2) ∧ (R y ab.1 ∨ R y ab.2))
    have hP : ∀ {x y : V}, Relation.EqvGen (fun u v => (u, v) ∈ ab :: rest) x y → P x y := by
      intro x y h
      induction h with
      | rel u v huv =>
        rcases List.mem_cons.mp huv with heq | hrest
        · cases heq
          exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
        · exact Or.inl (Relation.EqvGen.rel _ _ hrest)
      | refl u => exact Or.inl (Relation.EqvGen.refl u)
      | symm u v _ ih' =>
        rcases ih' with h1 | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h1)
        · exact Or.inr ⟨h2, h1⟩
      | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨hu, hv⟩
        · rcases ih2 with h2 | ⟨hv', hw⟩
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
          · refine Or.inr ⟨?_, hw⟩
            rcases hv' with hv1 | hv2
            · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 hv1)
            · exact Or.inr (Relation.EqvGen.trans _ _ _ h1 hv2)
        · rcases ih2 with h2 | ⟨_, hw⟩
          · refine Or.inr ⟨hu, ?_⟩
            rcases hv with hv1 | hv2
            · exact Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hv1)
            · exact Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hv2)
          · exact Or.inr ⟨hu, hw⟩
    by_cases hhit1 : ∃ s₀ ∈ S, R ab.1 s₀
    · obtain ⟨s₀, hs₀, hr₀⟩ := hhit1
      have hS' : ∀ p : V, ∃ s ∈ insert ab.2 S, R p s := by
        intro p
        obtain ⟨s, hs, hrel⟩ := hS p
        rcases hP hrel with h1 | ⟨hp, _⟩
        · exact ⟨s, Finset.mem_insert_of_mem hs, h1⟩
        · rcases hp with hp1 | hp2
          · exact ⟨s₀, Finset.mem_insert_of_mem hs₀, Relation.EqvGen.trans _ _ _ hp1 hr₀⟩
          · exact ⟨ab.2, Finset.mem_insert_self _ _, hp2⟩
      have hrec := ih (insert ab.2 S) hS'
      have hcard := Finset.card_insert_le ab.2 S
      simp only [List.length_cons]
      omega
    · have hS' : ∀ p : V, ∃ s ∈ insert ab.1 S, R p s := by
        intro p
        obtain ⟨s, hs, hrel⟩ := hS p
        rcases hP hrel with h1 | ⟨hp, hs'⟩
        · exact ⟨s, Finset.mem_insert_of_mem hs, h1⟩
        · rcases hp with hp1 | hp2
          · exact ⟨ab.1, Finset.mem_insert_self _ _, hp1⟩
          · rcases hs' with hs1 | hs2
            · exact (hhit1 ⟨s, hs, Relation.EqvGen.symm _ _ hs1⟩).elim
            · exact ⟨s, Finset.mem_insert_of_mem hs,
                Relation.EqvGen.trans _ _ _ hp2 (Relation.EqvGen.symm _ _ hs2)⟩
      have hrec := ih (insert ab.1 S) hS'
      have hcard := Finset.card_insert_le ab.1 S
      simp only [List.length_cons]
      omega

/-- Auxiliary lower bound: if an SSES representation of `exampleMatrix` has at most 1 equation,
then it requires at least 12 character assignments. -/
private theorem exampleMatrix_chars_ge_twelve_of_card_le_one {R : SSESRepr 4 4 (Fin 8)}
    (huniq : R.HasUniqueSolution exampleMatrix) (hcard : R.eqs.card ≤ 1) :
    12 ≤ R.chars.card := by
  classical
  let S : Finset (Fin 4 × Fin 4) := R.chars.image fun ch => (ch.row, ch.col)
  have hScard : S.card ≤ R.chars.card := Finset.card_image_le
  have hreach_S : ∀ p : Fin 4 × Fin 4, ∃ s ∈ S, (posGraph R.eqs).Reachable p s := by
    intro p
    obtain ⟨ch, hch, hreach⟩ := exists_char_reachable_of_hasUniqueSolution huniq p
    exact ⟨(ch.row, ch.col), Finset.mem_image.mpr ⟨ch, hch, rfl⟩, hreach⟩
  have hElist_bound : ∃ Elist : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)),
      Elist.length ≤ 4 ∧
      ∀ p q, (posGraph R.eqs).Adj p q → (p, q) ∈ Elist ∨ (q, p) ∈ Elist := by
    by_cases h0 : R.eqs = ∅
    · refine ⟨[], by simp, fun p q hadj => ?_⟩
      rcases posGraph_adj_iff.mp hadj with ⟨_, e, he, _⟩
      rw [h0] at he; exact (Finset.notMem_empty _ he).elim
    · obtain ⟨e, heR⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hReq : R.eqs = {e} := by
        have hsub : {e} ⊆ R.eqs := Finset.singleton_subset_iff.mpr heR
        have hge : 1 ≤ R.eqs.card := Finset.card_pos.mpr ⟨e, heR⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
      by_cases hlen : 3 ≤ e.len
      · obtain ⟨hr, hc⟩ :=
          exampleMatrix_eq_trivial_of_three_le ((isSolution_iff.mp huniq.1.1) e heR) hlen
        refine ⟨[], by simp, fun p q hadj => ?_⟩
        rcases posGraph_adj_iff.mp hadj with ⟨hne, e', he', hpairs⟩
        rw [hReq, Finset.mem_singleton] at he'
        subst he'
        rcases Equation.pairs_iff.mp hpairs with
          ⟨u, v, _, _, ⟨hp1, hp2, hq1, hq2⟩ | ⟨hp1, hp2, hq1, hq2⟩⟩
        · exact (hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))).elim
        · exact (hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))).elim
      · have hle2 : e.len ≤ 2 := by omega
        let pairsList : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
          (List.finRange e.len).flatMap fun u =>
            (List.finRange e.len).map fun v =>
              ((⟨e.r₁ + u.val, by have := e.r₁_bound; omega⟩,
                ⟨e.c₁ + v.val, by have := e.c₁_bound; omega⟩),
               (⟨e.r₂ + u.val, by have := e.r₂_bound; omega⟩,
                ⟨e.c₂ + v.val, by have := e.c₂_bound; omega⟩))
        refine ⟨pairsList, ?_, ?_⟩
        · have hlen_eq : pairsList.length = e.len * e.len := by
            simp only [pairsList, List.length_flatMap, List.length_map, List.length_finRange]
            rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
          nlinarith
        · intro p q hadj
          rcases posGraph_adj_iff.mp hadj with ⟨_, e', he', hpairs⟩
          rw [hReq, Finset.mem_singleton] at he'
          subst he'
          rcases Equation.pairs_iff.mp hpairs with
            ⟨u, v, hu, hv, ⟨hp1, hp2, hq1, hq2⟩ | ⟨hp1, hp2, hq1, hq2⟩⟩
          · left
            simp only [pairsList, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
            refine ⟨⟨u, hu⟩, ⟨v, hv⟩, Prod.ext
              (Prod.ext (Fin.ext hp1.symm) (Fin.ext hp2.symm))
              (Prod.ext (Fin.ext hq1.symm) (Fin.ext hq2.symm))⟩
          · right
            simp only [pairsList, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
            refine ⟨⟨u, hu⟩, ⟨v, hv⟩, Prod.ext
              (Prod.ext (Fin.ext hq1.symm) (Fin.ext hq2.symm))
              (Prod.ext (Fin.ext hp1.symm) (Fin.ext hp2.symm))⟩
  obtain ⟨Elist, hElen, hEadj⟩ := hElist_bound
  have hS_eqv : ∀ p : Fin 4 × Fin 4, ∃ s ∈ S,
      Relation.EqvGen (fun x y => (x, y) ∈ Elist) p s := by
    intro p
    obtain ⟨s, hs, hreach⟩ := hreach_S p
    obtain ⟨w⟩ := hreach
    refine ⟨s, hs, ?_⟩
    clear hs
    induction w with
    | nil => exact Relation.EqvGen.refl _
    | @cons a b c hab _ ih =>
      have hab' : Relation.EqvGen (fun x y => (x, y) ∈ Elist) a b := by
        rcases hEadj a b hab with h1 | h2
        · exact Relation.EqvGen.rel _ _ h1
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2)
      exact Relation.EqvGen.trans _ _ _ hab' ih
  have hbound := card_le_hitting_add_edges Elist S hS_eqv
  simp only [Fintype.card_prod, Fintype.card_fin] at hbound
  omega

/-- **Figure 1 (`main.tex:465`)**: the smallest SSES representation of the `4 × 4` matrix
`exampleMatrix` has size `10`. -/
theorem exampleMatrix_ssesMeasure : ssesMeasure exampleMatrix = 10 := by
  refine le_antisymm ?_ ?_
  · rw [← exampleSSESRepr_size]
    exact ssesMeasure_le_of_hasUniqueSolution exampleSSESRepr_hasUniqueSolution
  · obtain ⟨R, huniq, hsize⟩ := exists_ssesRepr_eq_ssesMeasure exampleMatrix
    rw [← hsize, SSESRepr.size_eq]
    by_cases h2 : 2 ≤ R.eqs.card
    · have h8 : 8 ≤ R.chars.card := by
        have hsurj : (Finset.univ : Finset (Fin 8)) ⊆ R.chars.image CharAssignment.val := by
          intro v _
          have hex : ∃ p : Fin 4 × Fin 4, exampleMatrix p.1 p.2 = v := by
            fin_cases v
            · exact ⟨(0, 0), by decide⟩
            · exact ⟨(0, 1), by decide⟩
            · exact ⟨(1, 0), by decide⟩
            · exact ⟨(1, 1), by decide⟩
            · exact ⟨(2, 2), by decide⟩
            · exact ⟨(2, 3), by decide⟩
            · exact ⟨(3, 2), by decide⟩
            · exact ⟨(3, 3), by decide⟩
          obtain ⟨p, hp⟩ := hex
          obtain ⟨ch, hch, hreach⟩ := exists_char_reachable_of_hasUniqueSolution huniq p
          obtain ⟨g, hg⟩ := (isSolution_iff_exists_remap R.eqs exampleMatrix).mp huniq.1.1
          have hgs := (genericSolution_eq_iff_reachable R.eqs p (ch.row, ch.col)).mpr hreach
          have hval : ch.val = v := by
            rw [← huniq.1.2 ch hch, ← hp]
            rw [hg]
            change g (genericSolution R.eqs ch.row ch.col) = g (genericSolution R.eqs p.1 p.2)
            rw [hgs]
          exact Finset.mem_image.mpr ⟨ch, hch, hval⟩
        have h1 := Finset.card_le_card hsurj
        have h2' := Finset.card_image_le (s := R.chars) (f := CharAssignment.val)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      omega
    · have h12 := exampleMatrix_chars_ge_twelve_of_card_le_one huniq (by omega)
      omega

/-- Explicit valid square bidirectional macro scheme of size 10 for the `4 × 4` matrix of
Figure 1 (2 copied `2 × 2` phrases + 8 explicit symbols). -/
def exampleMacroScheme : MacroScheme 4 4 (Fin 8) :=
  { MacroPhrase.copy 0 2 0 0 2 (by omega) (by omega) (by omega) (by omega) (by omega),
    MacroPhrase.copy 2 0 0 0 2 (by omega) (by omega) (by omega) (by omega) (by omega),
    MacroPhrase.explicit 0 0 0, MacroPhrase.explicit 0 1 1,
    MacroPhrase.explicit 1 0 2, MacroPhrase.explicit 1 1 3,
    MacroPhrase.explicit 2 2 4, MacroPhrase.explicit 2 3 5,
    MacroPhrase.explicit 3 2 6, MacroPhrase.explicit 3 3 7 }

theorem exampleMacroScheme_valid_for :
    exampleMacroScheme.IsFor exampleMatrix ∧
    exampleMacroScheme.IsValid ∧
    exampleMacroScheme.card = 10 := by
  refine ⟨⟨?_, ?_⟩, ?_, by decide⟩
  · intro r c v hv
    simp only [exampleMacroScheme, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      false_or] at hv
    rcases hv with h | h | h | h | h | h | h | h <;> cases h <;> decide
  · intro dr dc sr sc len hpos hdr hdc hsr hsc hc
    simp only [exampleMacroScheme, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_false] at hc
    rcases hc with h | h
    · cases h
      rw [Equation.satisfies_iff]
      intro u v hu hv
      dsimp only [MacroPhrase.copyEq] at hu hv ⊢
      have hu' : u = 0 ∨ u = 1 := by omega
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> rfl
    · cases h
      rw [Equation.satisfies_iff]
      intro u v hu hv
      dsimp only [MacroPhrase.copyEq] at hu hv ⊢
      have hu' : u = 0 ∨ u = 1 := by omega
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> rfl
  · rintro ⟨r, c⟩
    fin_cases r <;> fin_cases c
    · refine ⟨0, fun _ => (0, 0), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨0, by decide⟩⟩
    · refine ⟨0, fun _ => (0, 1), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨1, by decide⟩⟩
    · refine ⟨1, ![((0 : Fin 4), (2 : Fin 4)), (0, 0)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨0, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨0, 2, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨1, ![((0 : Fin 4), (3 : Fin 4)), (0, 1)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨1, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨0, 2, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨0, fun _ => (1, 0), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨2, by decide⟩⟩
    · refine ⟨0, fun _ => (1, 1), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨3, by decide⟩⟩
    · refine ⟨1, ![((1 : Fin 4), (2 : Fin 4)), (1, 0)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨2, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨0, 2, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨1, ![((1 : Fin 4), (3 : Fin 4)), (1, 1)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨3, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨0, 2, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨1, ![((2 : Fin 4), (0 : Fin 4)), (0, 0)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨0, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨2, 0, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨1, ![((2 : Fin 4), (1 : Fin 4)), (0, 1)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨1, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨2, 0, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨0, fun _ => (2, 2), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨4, by decide⟩⟩
    · refine ⟨0, fun _ => (2, 3), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨5, by decide⟩⟩
    · refine ⟨1, ![((3 : Fin 4), (0 : Fin 4)), (1, 0)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨2, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨2, 0, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨1, ![((3 : Fin 4), (1 : Fin 4)), (1, 1)], rfl, fun h => ?_,
        MacroScheme.none_mem_follow_iff.mpr ⟨3, by decide⟩⟩
      fin_cases h
      rw [MacroScheme.some_mem_follow_iff]
      exact ⟨2, 0, 0, 0, 2, by omega, by omega, by omega, by omega, by omega,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨0, fun _ => (3, 2), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨6, by decide⟩⟩
    · refine ⟨0, fun _ => (3, 3), rfl, fun h => Fin.elim0 h,
        MacroScheme.none_mem_follow_iff.mpr ⟨7, by decide⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness on the `4 × 4` Figure 1 instance over
`Fin 8`: certifies that `exampleMacroScheme` (size 10, containing both copied `2 × 2` phrases and
8 explicit symbols) is valid for `exampleMatrix`, `s(exampleMatrix) = b_□(exampleMatrix) = 10`,
and `decompressMacroM exampleMacroScheme` recovers `exampleMatrix` identically. -/
theorem joint_nonvacuity_witness :
    exampleMacroScheme.IsFor exampleMatrix ∧
    exampleMacroScheme.IsValid ∧
    ssesMeasure exampleMatrix = 10 ∧
    bsqMeasure exampleMatrix = 10 ∧
    ∀ r c, (decompressMacroM exampleMacroScheme).ret.2 r c = some (exampleMatrix r c) := by
  obtain ⟨hfor, hval, hcard⟩ := exampleMacroScheme_valid_for
  have hs := exampleMatrix_ssesMeasure
  have hb_le : bsqMeasure exampleMatrix ≤ 10 := by
    rw [← hcard]; exact bsqMeasure_le_of_valid hfor hval
  have hb_ge : 10 ≤ bsqMeasure exampleMatrix := by
    rw [← hs]; exact ssesMeasure_le_bsqMeasure exampleMatrix
  exact ⟨hfor, hval, hs, le_antisymm hb_le hb_ge, (corollary_decompress hfor hval).1⟩

end Papers.arxiv_2608_13408
