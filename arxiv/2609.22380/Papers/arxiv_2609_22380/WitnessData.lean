module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
"A Machine-Checked Proof that Gardam's A2-tilde Lattice Does Not Have Unique Products",
arXiv:2609.22380 (v1), https://arxiv.org/abs/2609.22380. Original paper copyright (c) 2026
Ibrahim Mian, Shayaan Siddique, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2609.22380/README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Witness Words, Quotient Evaluators, and Certificates for Gardam's $\tilde{A}_2$ Lattice

This module formalizes the explicit non-unique-product witness words, word-level finite quotient
evaluators, pairwise disequality separations, free-group coincidence count, and all $896$
conjugated-relator partner certificates for Gardam's $\tilde{A}_2$ lattice
$\Gamma = \langle a, b \mid a b a^2 b^{-1} a^2 b^{-2},\; a b^3 a b^4 a^{-1} b \rangle$.

## Main declarations

- `Papers.arxiv_2609_22380.la`, `Papers.arxiv_2609_22380.lA`, `Papers.arxiv_2609_22380.lb`,
  `lB`: the four signed generator letters in $\mathrm{Fin}\,2 \times \mathrm{Bool}$.
- `Papers.arxiv_2609_22380.relatorWord1`, `Papers.arxiv_2609_22380.relatorWord2`: the two
  defining relator words $a b a^2 b^{-1} a^2 b^{-2}$ and $a b^3 a b^4 a^{-1} b$.
- `Papers.arxiv_2609_22380.ConjRelTriple`, `Papers.arxiv_2609_22380.expandTriple`,
  `Papers.arxiv_2609_22380.expandTriples`, `Papers.arxiv_2609_22380.PartnerCert`: data types and
  expansion functions for conjugated-relator equality certificates.
- `Papers.arxiv_2609_22380.witnessWordsA`, `Papers.arxiv_2609_22380.witnessWordsB`: the $32$-word
  and $28$-word reduced witness lists of length at most $6$, together with
  `Papers.arxiv_2609_22380.witnessWordsA_reduced_and_bounded`,
  `Papers.arxiv_2609_22380.witnessWordsB_reduced_and_bounded`, and
  `Papers.arxiv_2609_22380.max_length_witnessWords`.
- `Papers.arxiv_2609_22380.psiLetter`, `Papers.arxiv_2609_22380.psiWord`,
  `Papers.arxiv_2609_22380.phiLetter`, `Papers.arxiv_2609_22380.phiWord`: word-level evaluators
  into $\mathbb{Z}/42\mathbb{Z}$ and $\mathrm{Perm}(\mathrm{Fin}\,4)$, together with
  relator-vanishing, free-reduction invariance, and pairwise separation theorems
  (`Papers.arxiv_2609_22380.witnessWordsB_pairwise_psiWord_ne`,
  `Papers.arxiv_2609_22380.witnessWordsA_pairwise_separated`,
  `Papers.arxiv_2609_22380.psiWord_witnessWordsA_eq_iff`,
  `Papers.arxiv_2609_22380.freeGroupPartnerCount_eq`).
- `Papers.arxiv_2609_22380.partnerCerts`, `Papers.arxiv_2609_22380.checkOnePartnerCert`,
  `Papers.arxiv_2609_22380.partnerCerts_getElem?_valid`,
  `Papers.arxiv_2609_22380.partnerCerts_valid`: all $896$ partner certificates and their
  kernel-checked validity theorems.

## Source correspondence

- Section 2.2 (`\label{sec:gamma}`, `\label{eq:ab}`): word-level abelianization evaluator
  `Papers.arxiv_2609_22380.psiLetter`, `Papers.arxiv_2609_22380.psiWord`.
- Section 3.1 (`\label{sec:eqcerts}`, `\label{eq:conjrel}`, `\label{ex:cert}`): equality
  certificate structures `Papers.arxiv_2609_22380.ConjRelTriple`,
  `Papers.arxiv_2609_22380.PartnerCert`, expansion functions
  `Papers.arxiv_2609_22380.expandTriple`, `Papers.arxiv_2609_22380.expandTriples`, worked
  certificate `Papers.arxiv_2609_22380.checkOnePartnerCert_example`, and free-group coincidence
  count `Papers.arxiv_2609_22380.freeGroupPartnerCount_eq` ($710$ of $896$ products, leaving
  $186$ requiring defining relators in `Papers.arxiv_2609_22380.noFreeGroupPartnerCount_eq`).
- Section 3.2 (`\label{sec:distcerts}`): symmetric-group evaluator
  `Papers.arxiv_2609_22380.phiLetter`, `Papers.arxiv_2609_22380.phiWord`, full separation of
  `witnessWordsB` by `psiWord` ($378$ pairs), full separation of `witnessWordsA` by `psiWord` and
  `phiWord` ($496$ pairs), and exact identification of the $6$ pairs in `witnessWordsA`
  unseparated by `psiWord` (`Papers.arxiv_2609_22380.psiUnseparatedPairsA_eq`,
  `Papers.arxiv_2609_22380.psiWord_witnessWordsA_eq_iff`,
  `Papers.arxiv_2609_22380.phiWord_separates_psiUnseparatedPairsA`).
- Section 6 (`\label{sec:results}`, `\label{tab:summary}`) and Appendix A (`\label{app:witness}`):
  witness lists `Papers.arxiv_2609_22380.witnessWordsA`, `Papers.arxiv_2609_22380.witnessWordsB`
  and kernel-checked certificate table `Papers.arxiv_2609_22380.partnerCerts`,
  `Papers.arxiv_2609_22380.partnerCerts_valid`.

-/

public section

namespace Papers.arxiv_2609_22380

/-! ### Signed Letters and Defining Relator Words -/

/-- Signed letter representing the generator $a$ in $\mathrm{Fin}\,2 \times \mathrm{Bool}$. -/
@[expose] def la : Fin 2 × Bool := (0, true)
theorem la_def : la = (0, true) := rfl

/-- Signed letter representing $a^{-1}$ in $\mathrm{Fin}\,2 \times \mathrm{Bool}$. -/
@[expose] def lA : Fin 2 × Bool := (0, false)
theorem lA_def : lA = (0, false) := rfl

/-- Signed letter representing the generator $b$ in $\mathrm{Fin}\,2 \times \mathrm{Bool}$. -/
@[expose] def lb : Fin 2 × Bool := (1, true)
theorem lb_def : lb = (1, true) := rfl

/-- Signed letter representing $b^{-1}$ in $\mathrm{Fin}\,2 \times \mathrm{Bool}$. -/
@[expose] def lB : Fin 2 × Bool := (1, false)
theorem lB_def : lB = (1, false) := rfl

/-- First defining relator word $a b a^2 b^{-1} a^2 b^{-2}$. -/
@[expose] def relatorWord1 : List (Fin 2 × Bool) := [la, lb, la, la, lB, la, la, lB, lB]
theorem relatorWord1_def : relatorWord1 = [la, lb, la, la, lB, la, la, lB, lB] := rfl

/-- Second defining relator word $a b^3 a b^4 a^{-1} b$. -/
@[expose] def relatorWord2 : List (Fin 2 × Bool) := [la, lb, lb, lb, la, lb, lb, lb, lb, lA, lb]
theorem relatorWord2_def : relatorWord2 = [la, lb, lb, lb, la, lb, lb, lb, lb, lA, lb] := rfl

/-! ### Conjugated-Relator Certificate Data Types -/

/-- A single conjugated-relator factor $w r_i^{\pm 1} w^{-1}$ in an equality certificate. -/
@[ext]
structure ConjRelTriple where
  /-- Conjugating word $w$ in the signed alphabet $\mathrm{Fin}\,2 \times \mathrm{Bool}$. -/
  conjWord : List (Fin 2 × Bool)
  /-- Selects `relatorWord2` when `true` and `relatorWord1` when `false`. -/
  useRel2 : Bool
  /-- Selects positive exponent $+1$ when `true` and formal inverse $-1$ when `false`. -/
  positive : Bool
  deriving DecidableEq, Repr

/-- Expands a conjugated-relator triple $(w, i, \pm 1)$ to the word $w r_i^{\pm 1} w^{-1}$. -/
@[expose] def expandTriple (t : ConjRelTriple) : List (Fin 2 × Bool) :=
  let r := if t.useRel2 then relatorWord2 else relatorWord1
  let rw := if t.positive then r else FreeGroup.invRev r
  t.conjWord ++ rw ++ FreeGroup.invRev t.conjWord

theorem expandTriple_def (t : ConjRelTriple) :
    expandTriple t =
      let r := if t.useRel2 then relatorWord2 else relatorWord1
      let rw := if t.positive then r else FreeGroup.invRev r
      t.conjWord ++ rw ++ FreeGroup.invRev t.conjWord := rfl

/-- Expands a list of conjugated-relator triples by concatenating their individual expansions. -/
@[expose] def expandTriples (ts : List ConjRelTriple) : List (Fin 2 × Bool) :=
  List.foldr (fun t acc ↦ expandTriple t ++ acc) [] ts

theorem expandTriples_def (ts : List ConjRelTriple) :
    expandTriples ts = List.foldr (fun t acc ↦ expandTriple t ++ acc) [] ts := rfl
@[simp, grind =] theorem expandTriples_nil : expandTriples [] = [] := rfl
@[simp, grind =] theorem expandTriples_cons (t : ConjRelTriple) (ts : List ConjRelTriple) :
    expandTriples (t :: ts) = expandTriple t ++ expandTriples ts := rfl
@[simp, grind =] theorem expandTriples_append (ts₁ ts₂ : List ConjRelTriple) :
    expandTriples (ts₁ ++ ts₂) = expandTriples ts₁ ++ expandTriples ts₂ := by
  induction ts₁ with
  | nil => simp
  | cons t ts ih => simp [ih, List.append_assoc]

/-- Certificate recording a partner index pair `(partnerA, partnerB)` and a list of conjugated
relator triples witnessing $(u v)(u' v')^{-1}$ in the free group. -/
@[ext]
structure PartnerCert where
  /-- Index of the partner word $u'$ in `witnessWordsA`. -/
  partnerA : Nat
  /-- Index of the partner word $v'$ in `witnessWordsB`. -/
  partnerB : Nat
  /-- Conjugated-relator triples whose expansion freely reduces to $(u v)(u' v')^{-1}$. -/
  triples : List ConjRelTriple
  deriving DecidableEq, Repr

/-! ### Witness Word Lists -/

/-- The $32$ reduced words forming the first witness list $A$. -/
@[expose] def witnessWordsA : List (List (Fin 2 × Bool)) :=
  [ [], [la], [lA], [lb], [la, lb], [la, lB], [lA, lb], [lb, lb], [la, lb, la], [la, lb, lb],
    [la, lB, lB], [lA, lb, lA], [lA, lb, lb], [la, lb, la, la], [la, lb, la, lb],
    [la, lb, lb, lA], [la, lb, lb, lb], [lA, lb, lA, lb], [lA, lb, lb, lb],
    [la, la, lb, la, la], [la, lb, la, la, lb], [lb, lb, lA, lA], [la, lb, la, lb, lb],
    [la, lb, lb, lA, lA], [la, lb, lb, lA, lb], [la, lb, lb, lb, lb], [lA, lb, lA, lA],
    [lA, lb, lA, lb, lb], [lb, lb, lA, lA, lB], [la, lb, la, la, lb, lb],
    [la, lb, lb, lA, lb, lb], [lA, lb, lA, lA, lb] ]
theorem witnessWordsA_def :
    witnessWordsA =
      [ [], [la], [lA], [lb], [la, lb], [la, lB], [lA, lb], [lb, lb], [la, lb, la], [la, lb, lb],
        [la, lB, lB], [lA, lb, lA], [lA, lb, lb], [la, lb, la, la], [la, lb, la, lb],
        [la, lb, lb, lA], [la, lb, lb, lb], [lA, lb, lA, lb], [lA, lb, lb, lb],
        [la, la, lb, la, la], [la, lb, la, la, lb], [lb, lb, lA, lA], [la, lb, la, lb, lb],
        [la, lb, lb, lA, lA], [la, lb, lb, lA, lb], [la, lb, lb, lb, lb], [lA, lb, lA, lA],
        [lA, lb, lA, lb, lb], [lb, lb, lA, lA, lB], [la, lb, la, la, lb, lb],
        [la, lb, lb, lA, lb, lb], [lA, lb, lA, lA, lb] ] := rfl

/-- The $28$ reduced words forming the second witness list $B$. -/
@[expose] def witnessWordsB : List (List (Fin 2 × Bool)) :=
  [ [], [lA], [lb], [lB], [la, lb], [lA, lA], [lb, lA], [lb, lb], [lB, lA], [lb, lA, lA],
    [lb, lb, lA], [lb, lb, lb], [lB, la, lb], [lB, lB, lA, lB], [lb, lb, lA, lA],
    [la, lb, lb, la, lb], [lA, lb, lA, lA], [lB, lA, lb, lA, lA], [lB, lB, lA, lA, lA],
    [lB, lB, lA, lB, lA], [lB, lB, lB, lA, lB], [la, lb, lb, lb, lb, lb],
    [lb, la, lb, lb, la, lb], [lb, lb, lA, lb, lA, lA], [lB, lB, lB, lA, lA, lA],
    [lB, lB, lB, lA, lB, lA], [lB, lB, lA, lB, la, lb], [lb, lA, lb, lA, lA] ]
theorem witnessWordsB_def :
    witnessWordsB =
      [ [], [lA], [lb], [lB], [la, lb], [lA, lA], [lb, lA], [lb, lb], [lB, lA], [lb, lA, lA],
        [lb, lb, lA], [lb, lb, lb], [lB, la, lb], [lB, lB, lA, lB], [lb, lb, lA, lA],
        [la, lb, lb, la, lb], [lA, lb, lA, lA], [lB, lA, lb, lA, lA], [lB, lB, lA, lA, lA],
        [lB, lB, lA, lB, lA], [lB, lB, lB, lA, lB], [la, lb, lb, lb, lb, lb],
        [lb, la, lb, lb, la, lb], [lb, lb, lA, lb, lA, lA], [lB, lB, lB, lA, lA, lA],
        [lB, lB, lB, lA, lB, lA], [lB, lB, lA, lB, la, lb], [lb, lA, lb, lA, lA] ] := rfl

@[simp, grind =] theorem length_witnessWordsA : witnessWordsA.length = 32 := rfl
@[simp, grind =] theorem length_witnessWordsB : witnessWordsB.length = 28 := rfl

/-- Every word in `witnessWordsA` is freely reduced and has length at most $6$. -/
theorem witnessWordsA_reduced_and_bounded :
    ∀ w ∈ witnessWordsA, FreeGroup.reduce w = w ∧ w.length ≤ 6 := by
  have h :
      witnessWordsA.all (fun w ↦ (FreeGroup.reduce w == w) && decide (w.length ≤ 6)) = true := rfl
  intro w hw
  simpa using List.all_eq_true.mp h w hw

/-- Every word in `witnessWordsB` is freely reduced and has length at most $6$. -/
theorem witnessWordsB_reduced_and_bounded :
    ∀ w ∈ witnessWordsB, FreeGroup.reduce w = w ∧ w.length ≤ 6 := by
  have h :
      witnessWordsB.all (fun w ↦ (FreeGroup.reduce w == w) && decide (w.length ≤ 6)) = true := rfl
  intro w hw
  simpa using List.all_eq_true.mp h w hw

/-- Both `witnessWordsA` and `witnessWordsB` attain the maximum word length $6$. -/
theorem max_length_witnessWords :
    (∃ w ∈ witnessWordsA, w.length = 6) ∧ (∃ w ∈ witnessWordsB, w.length = 6) := by
  have hA : witnessWordsA.any (fun w ↦ w.length == 6) = true := rfl
  have hB : witnessWordsB.any (fun w ↦ w.length == 6) = true := rfl
  exact ⟨by simpa using hA, by simpa using hB⟩

/-! ### Word-Level Quotient Evaluators -/

/-- Evaluates a signed letter in $\mathbb{Z}/42\mathbb{Z}$ via $a \mapsto -8$ and $b \mapsto 1$. -/
@[expose] def psiLetter (p : Fin 2 × Bool) : ZMod 42 :=
  match p with | (0, true) => -8 | (0, false) => 8 | (1, true) => 1 | (1, false) => -1

theorem psiLetter_def (p : Fin 2 × Bool) :
    psiLetter p =
      match p with | (0, true) => -8 | (0, false) => 8 | (1, true) => 1 | (1, false) => -1 :=
  rfl
@[simp, grind =] theorem psiLetter_zero_true : psiLetter (0, true) = -8 := rfl
@[simp, grind =] theorem psiLetter_zero_false : psiLetter (0, false) = 8 := rfl
@[simp, grind =] theorem psiLetter_one_true : psiLetter (1, true) = 1 := rfl
@[simp, grind =] theorem psiLetter_one_false : psiLetter (1, false) = -1 := rfl
@[simp, grind =] theorem psiLetter_la : psiLetter la = -8 := rfl
@[simp, grind =] theorem psiLetter_lA : psiLetter lA = 8 := rfl
@[simp, grind =] theorem psiLetter_lb : psiLetter lb = 1 := rfl
@[simp, grind =] theorem psiLetter_lB : psiLetter lB = -1 := rfl
@[simp, grind =] theorem psiLetter_not (x : Fin 2) (b : Bool) :
    psiLetter (x, !b) = -psiLetter (x, b) := by
  revert x b; decide

/-- Evaluates a word in $\mathbb{Z}/42\mathbb{Z}$ by summing letter images under `psiLetter`. -/
@[expose] def psiWord (w : List (Fin 2 × Bool)) : ZMod 42 := (w.map psiLetter).sum
theorem psiWord_def (w : List (Fin 2 × Bool)) : psiWord w = (w.map psiLetter).sum := rfl
@[simp, grind =] theorem psiWord_nil : psiWord [] = 0 := rfl
@[simp, grind =] theorem psiWord_cons (p : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    psiWord (p :: w) = psiLetter p + psiWord w := by simp [psiWord]

@[simp, grind =] theorem psiWord_append (w₁ w₂ : List (Fin 2 × Bool)) :
    psiWord (w₁ ++ w₂) = psiWord w₁ + psiWord w₂ := by simp [psiWord]

@[simp, grind =] theorem psiWord_invRev (w : List (Fin 2 × Bool)) :
    psiWord (FreeGroup.invRev w) = -psiWord w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨xp, bp⟩
    rw [FreeGroup.invRev_cons, psiWord_append, ih, psiWord_cons]
    have hp : FreeGroup.invRev [(xp, bp)] = [(xp, !bp)] := rfl
    rw [hp, psiWord_cons, psiWord_nil, add_zero, psiLetter_not]
    exact (neg_add_rev (psiLetter (xp, bp)) (psiWord w)).symm

private lemma word_reduce_invariant {α : Type*} (f : List (Fin 2 × Bool) → α)
    (hcons : ∀ p l₁ l₂, f l₁ = f l₂ → f (p :: l₁) = f (p :: l₂))
    (hcancel : ∀ (x : Fin 2) (b : Bool) (tl : List (Fin 2 × Bool)),
      f ((x, !b) :: (x, b) :: tl) = f tl) :
    ∀ w : List (Fin 2 × Bool), f (FreeGroup.reduce w) = f w := by
  intro w
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [FreeGroup.reduce.cons]
    refine Eq.trans ?_ (hcons p (FreeGroup.reduce w) w ih)
    cases h : FreeGroup.reduce w with
    | nil => rfl
    | cons q tl =>
      dsimp only
      split_ifs with hq
      · rcases p with ⟨xp, bp⟩
        rcases q with ⟨xq, bq⟩
        dsimp only at hq
        rcases hq with ⟨rfl, rfl⟩
        exact (hcancel xp bq tl).symm
      · rfl

@[simp, grind =] theorem psiWord_reduce (w : List (Fin 2 × Bool)) :
    psiWord (FreeGroup.reduce w) = psiWord w :=
  word_reduce_invariant psiWord (fun _ _ _ h ↦ by simp [h]) (fun _ _ _ ↦ by simp) w

@[simp, grind =] theorem psiWord_relatorWord1 : psiWord relatorWord1 = 0 := by decide
@[simp, grind =] theorem psiWord_relatorWord2 : psiWord relatorWord2 = 0 := by decide

/-- Evaluates a signed letter in $\mathrm{Perm}(\mathrm{Fin}\,4)$ via $a \mapsto (0\;1\;2)$ and
$b \mapsto (1\;3\;2)$. -/
@[expose] def phiLetter (p : Fin 2 × Bool) : Equiv.Perm (Fin 4) :=
  match p with
  | (0, true) => Equiv.swap 0 1 * Equiv.swap 1 2
  | (0, false) => (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹
  | (1, true) => Equiv.swap 1 3 * Equiv.swap 3 2
  | (1, false) => (Equiv.swap 1 3 * Equiv.swap 3 2)⁻¹
theorem phiLetter_def (p : Fin 2 × Bool) :
    phiLetter p = (match p with
      | (0, true) => Equiv.swap 0 1 * Equiv.swap 1 2
      | (0, false) => (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹
      | (1, true) => Equiv.swap 1 3 * Equiv.swap 3 2
      | (1, false) => (Equiv.swap 1 3 * Equiv.swap 3 2)⁻¹) := rfl
@[simp, grind =] theorem phiLetter_zero_true :
    phiLetter (0, true) = Equiv.swap 0 1 * Equiv.swap 1 2 := rfl
@[simp, grind =] theorem phiLetter_zero_false :
    phiLetter (0, false) = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := rfl
@[simp, grind =] theorem phiLetter_one_true :
    phiLetter (1, true) = Equiv.swap 1 3 * Equiv.swap 3 2 := rfl
@[simp, grind =] theorem phiLetter_one_false :
    phiLetter (1, false) = (Equiv.swap 1 3 * Equiv.swap 3 2)⁻¹ := rfl
@[simp, grind =] theorem phiLetter_la : phiLetter la = Equiv.swap 0 1 * Equiv.swap 1 2 := rfl
@[simp, grind =] theorem phiLetter_lA : phiLetter lA = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := rfl
@[simp, grind =] theorem phiLetter_lb : phiLetter lb = Equiv.swap 1 3 * Equiv.swap 3 2 := rfl
@[simp, grind =] theorem phiLetter_lB : phiLetter lB = (Equiv.swap 1 3 * Equiv.swap 3 2)⁻¹ := rfl
@[simp, grind =] theorem phiLetter_not (x : Fin 2) (b : Bool) :
    phiLetter (x, !b) = (phiLetter (x, b))⁻¹ := by
  revert x b; decide

/-- Evaluates a word in $\mathrm{Perm}(\mathrm{Fin}\,4)$ by multiplying letter images under
`phiLetter`. -/
@[expose] def phiWord (w : List (Fin 2 × Bool)) : Equiv.Perm (Fin 4) := (w.map phiLetter).prod
theorem phiWord_def (w : List (Fin 2 × Bool)) : phiWord w = (w.map phiLetter).prod := rfl
@[simp, grind =] theorem phiWord_nil : phiWord [] = 1 := rfl
@[simp, grind =] theorem phiWord_cons (p : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    phiWord (p :: w) = phiLetter p * phiWord w := by simp [phiWord]

@[simp, grind =] theorem phiWord_append (w₁ w₂ : List (Fin 2 × Bool)) :
    phiWord (w₁ ++ w₂) = phiWord w₁ * phiWord w₂ := by simp [phiWord]

@[simp, grind =] theorem phiWord_invRev (w : List (Fin 2 × Bool)) :
    phiWord (FreeGroup.invRev w) = (phiWord w)⁻¹ := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨xp, bp⟩
    rw [FreeGroup.invRev_cons, phiWord_append, ih, phiWord_cons]
    have hp : FreeGroup.invRev [(xp, bp)] = [(xp, !bp)] := rfl
    rw [hp, phiWord_cons, phiWord_nil, mul_one, phiLetter_not, mul_inv_rev]

@[simp, grind =] theorem phiWord_reduce (w : List (Fin 2 × Bool)) :
    phiWord (FreeGroup.reduce w) = phiWord w :=
  word_reduce_invariant phiWord (fun _ _ _ h ↦ by simp [h]) (fun _ _ _ ↦ by simp) w

@[simp, grind =] theorem phiWord_relatorWord1 : phiWord relatorWord1 = 1 := by decide
@[simp, grind =] theorem phiWord_relatorWord2 : phiWord relatorWord2 = 1 := by decide

/-! ### Pairwise Separation of Witness Lists -/

/-- Checks a Boolean predicate `P` on every ordered index pair `0 ≤ i < j < n` of `w`. -/
@[expose] def checkAllOrderedPairs (w : List (List (Fin 2 × Bool))) (n : Nat)
    (P : List (Fin 2 × Bool) → List (Fin 2 × Bool) → Bool) : Bool :=
  (List.range n).all fun i ↦ (List.range n).all fun j ↦
    !(decide (i < j)) || match w[i]?, w[j]? with | some u, some v => P u v | _, _ => false

private lemma sep_of_all_range {w : List (List (Fin 2 × Bool))} {n : Nat}
    {P : List (Fin 2 × Bool) → List (Fin 2 × Bool) → Bool}
    (hall : checkAllOrderedPairs w n P = true)
    (hlen : w.length = n) {i j : Nat} (hi : i < n) (hj : j < n) (hij : i < j) :
    P (w[i]'(hlen ▸ hi)) (w[j]'(hlen ▸ hj)) = true := by
  unfold checkAllOrderedPairs at hall
  have h1 := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  rw [List.getElem?_eq_getElem (hlen ▸ hi), List.getElem?_eq_getElem (hlen ▸ hj)] at h2
  simpa [hij] using h2

/-- Closed Boolean check that all $\binom{28}{2} = 378$ pairs in `witnessWordsB` have distinct
`psiWord` images in $\mathbb{Z}/42\mathbb{Z}$. -/
@[expose] def checkWitnessBSeparated : Bool :=
  checkAllOrderedPairs witnessWordsB 28 (fun u v ↦ psiWord u != psiWord v)

theorem checkWitnessBSeparated_def :
    checkWitnessBSeparated =
      checkAllOrderedPairs witnessWordsB 28 (fun u v ↦ psiWord u != psiWord v) := rfl

/-- Kernel verification that `psiWord` separates every ordered index pair in `witnessWordsB`. -/
theorem checkWitnessBSeparated_eq_true : checkWitnessBSeparated = true := rfl

/-- Any two words in `witnessWordsB` at indices `0 ≤ i < j < 28` have distinct `psiWord` images. -/
theorem witnessWordsB_psiWord_ne_of_lt {i j : Nat} (hi : i < 28) (hj : j < 28) (hij : i < j) :
    psiWord (witnessWordsB[i]'(by simpa using hi)) ≠
      psiWord (witnessWordsB[j]'(by simpa using hj)) := by
  simpa using sep_of_all_range checkWitnessBSeparated_eq_true length_witnessWordsB hi hj hij

/-- Any two words in `witnessWordsB` at distinct indices `i ≠ j` have distinct `psiWord` images. -/
theorem witnessWordsB_psiWord_ne {i j : Nat} (hi : i < 28) (hj : j < 28) (hij : i ≠ j) :
    psiWord (witnessWordsB[i]'(by simpa using hi)) ≠
      psiWord (witnessWordsB[j]'(by simpa using hj)) :=
  (Nat.lt_or_gt_of_ne hij).elim (witnessWordsB_psiWord_ne_of_lt hi hj)
    fun hgt ↦ (witnessWordsB_psiWord_ne_of_lt hj hi hgt).symm

/-- Pairwise distinctness of `psiWord` across the list `witnessWordsB`. -/
theorem witnessWordsB_pairwise_psiWord_ne :
    witnessWordsB.Pairwise (fun u v ↦ psiWord u ≠ psiWord v) :=
  List.pairwise_iff_getElem.mpr fun _ _ hi hj ↦
    witnessWordsB_psiWord_ne_of_lt (by simpa using hi) (by simpa using hj)

/-- Closed Boolean check that all $\binom{32}{2} = 496$ pairs in `witnessWordsA` are separated by
either `psiWord` or `phiWord`. -/
@[expose] def checkWitnessASeparated : Bool :=
  checkAllOrderedPairs witnessWordsA 32
    (fun u v ↦ (psiWord u != psiWord v) || (phiWord u != phiWord v))

theorem checkWitnessASeparated_def :
    checkWitnessASeparated =
      checkAllOrderedPairs witnessWordsA 32
        (fun u v ↦ (psiWord u != psiWord v) || (phiWord u != phiWord v)) := rfl

/-- Kernel verification that every ordered index pair in `witnessWordsA` is separated by `psiWord`
or `phiWord`. -/
theorem checkWitnessASeparated_eq_true : checkWitnessASeparated = true := rfl

/-- Any two words in `witnessWordsA` at indices `0 ≤ i < j < 32` are separated by `psiWord` or
`phiWord`. -/
theorem witnessWordsA_separated_of_lt {i j : Nat} (hi : i < 32) (hj : j < 32) (hij : i < j) :
    psiWord (witnessWordsA[i]'(by simpa using hi)) ≠
        psiWord (witnessWordsA[j]'(by simpa using hj)) ∨
      phiWord (witnessWordsA[i]'(by simpa using hi)) ≠
        phiWord (witnessWordsA[j]'(by simpa using hj)) := by
  simpa using sep_of_all_range checkWitnessASeparated_eq_true length_witnessWordsA hi hj hij

/-- Pairwise separation of `witnessWordsA` by `psiWord` or `phiWord`. -/
theorem witnessWordsA_pairwise_separated :
    witnessWordsA.Pairwise (fun u v ↦ psiWord u ≠ psiWord v ∨ phiWord u ≠ phiWord v) :=
  List.pairwise_iff_getElem.mpr fun _ _ hi hj ↦
    witnessWordsA_separated_of_lt (by simpa using hi) (by simpa using hj)

/-- Unordered index pairs `(i, j)` with `0 ≤ i < j < 32` whose words in `witnessWordsA` share the
same `psiWord` value in $\mathbb{Z}/42\mathbb{Z}$. -/
@[expose] def psiUnseparatedPairsA : List (Nat × Nat) :=
  (List.range 32).flatMap fun i ↦ ((List.range 32).filter fun j ↦ decide (i < j) &&
    match witnessWordsA[i]?, witnessWordsA[j]? with
    | some u, some v => psiWord u == psiWord v | _, _ => false).map fun j ↦ (i, j)

theorem psiUnseparatedPairsA_def :
    psiUnseparatedPairsA =
      ((List.range 32).flatMap fun i ↦ ((List.range 32).filter fun j ↦ decide (i < j) &&
        match witnessWordsA[i]?, witnessWordsA[j]? with
        | some u, some v => psiWord u == psiWord v | _, _ => false).map fun j ↦ (i, j)) := rfl

/-- The unordered index pairs in `witnessWordsA` unseparated by `psiWord` are precisely the six
pairs `(7, 15)`, `(11, 28)`, `(12, 23)`, `(13, 27)`, `(17, 21)`, and `(18, 19)`, corresponding to
$\{b^2, ab^2a^{-1}\}$, $\{a^{-1}ba^{-1}, b^2a^{-2}b^{-1}\}$, $\{a^{-1}b^2, ab^2a^{-2}\}$,
$\{aba^2, a^{-1}ba^{-1}b^2\}$, $\{a^{-1}ba^{-1}b, b^2a^{-2}\}$, and $\{a^{-1}b^3, a^2ba^2\}$. -/
theorem psiUnseparatedPairsA_eq :
    psiUnseparatedPairsA = [(7, 15), (11, 28), (12, 23), (13, 27), (17, 21), (18, 19)] := rfl

/-- Exact characterization of equal `psiWord` values among ordered index pairs `0 ≤ i < j < 32` in
`witnessWordsA`. -/
theorem psiWord_witnessWordsA_eq_iff {i j : Nat} (hi : i < 32) (hj : j < 32) (hij : i < j) :
    psiWord (witnessWordsA[i]'(by simpa using hi)) =
        psiWord (witnessWordsA[j]'(by simpa using hj)) ↔
      (i, j) ∈ [(7, 15), (11, 28), (12, 23), (13, 27), (17, 21), (18, 19)] := by
  rw [← psiUnseparatedPairsA_eq, psiUnseparatedPairsA_def, List.mem_flatMap]
  have hiA : i < witnessWordsA.length := by simpa using hi
  have hjA : j < witnessWordsA.length := by simpa using hj
  constructor
  · intro heq
    refine ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩
    rw [List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hjA]
    simpa [hij] using heq
  · rintro ⟨i', _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨j', hj', ⟨rfl, rfl⟩⟩
    have hcond := (List.mem_filter.mp hj').2
    rw [List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hjA] at hcond
    simpa [hij] using hcond

/-- Checks that `phiWord` separates all six index pairs of `witnessWordsA` left unseparated by
`psiWord`. -/
theorem phiWord_separates_psiUnseparatedPairsA :
    psiUnseparatedPairsA.all (fun p ↦
      match witnessWordsA[p.1]?, witnessWordsA[p.2]? with
      | some u, some v => phiWord u != phiWord v
      | _, _ => false) = true := rfl

/-! ### Generated $896$ Partner Certificates and Kernel Verification -/

private def decodeWord : Nat → Nat → List (Fin 2 × Bool)
  | 0, _ | _, 0 => []
  | k + 1, n =>
    (match n % 5 with | 1 => la | 2 => lA | 3 => lb | _ => lB) :: decodeWord k (n / 5)

private def decodeTriple (c : Nat) : ConjRelTriple :=
  ⟨decodeWord 10 (c / 4), decide (c % 4 ≥ 2), c % 2 == 1⟩

private def decodeTriples : Nat → Nat → List ConjRelTriple
  | 0, _ | _, 0 => []
  | k + 1, n => decodeTriple (n % 60000000 - 1) :: decodeTriples k (n / 60000000)

private def decodeCert (n : Nat) : PartnerCert :=
  ⟨(n % 1000) / 28, (n % 1000) % 28, decodeTriples 5 (n / 1000)⟩

private def partnerCertRows0 : List (List PartnerCert) :=
  [ [ 29, 33, 60, 265, 30, 57, 85, 86, 271, 44, 90, 91, 278, 104, 93, 256, 65, 13761900000003274,
      108, 109, 1499262, 263, 99, 111, 1499275, 1499266, 299105, 100 ],
    [ 115, 0, 4, 140, 124, 1, 113, 114, 141, 117, 118, 119, 144, 132, 121, 162, 9, 156, 136, 137,
      153, 7488166, 127, 139, 158, 159, 1487133, 128 ],
    [ 1, 5, 168, 209, 2, 214, 169, 170, 215, 16, 174, 175, 222, 188, 177, 200, 185,
      2752380000011218, 192, 193, 7491206, 207, 183, 195, 7491219, 7491210, 1491189, 184 ],
    [ 2, 6, 7, 0, 208, 9, 10, 11, 1, 14, 202, 203, 4, 216, 205, 22, 27, 16, 220, 221, 13, 300026,
      211, 223, 18, 19, 59217, 23 ],
    [ 4, 34, 35, 28, 226, 37, 38, 39, 0, 42, 258, 259, 32, 272, 261, 50, 55, 9, 276, 277, 41, 627,
      267, 279, 46, 47, 287273, 51 ],
    [ 31, 36, 28, 280, 40, 289, 0, 4, 281, 1, 34, 35, 284, 48, 37, 302, 45, 296, 52, 53, 293,
      560160000015022, 43, 55, 298, 299, 7487049, 9 ],
    [ 58, 62, 63, 1, 348, 16, 66, 67, 5, 70, 342, 343, 2, 356, 345, 78, 83, 72, 360, 361, 69,
      1492082, 351, 363, 74, 75, 291357, 79 ],
    [ 7, 10, 11, 2, 71, 14, 94, 95, 6, 98, 7492076, 77, 88, 59, 7492081, 106, 23, 27, 61, 64, 97,
      60110, 720045874073, 7492080, 102, 103, 68, 107 ] ]
  |>.map (List.map decodeCert)

private def partnerCertRows1 : List (List PartnerCert) :=
  [ [ 365, 4, 116, 825, 366, 34, 393, 394, 831, 380, 398, 399, 838, 412, 401, 816, 42,
      1720239900000167834, 416, 417, 187167822, 823, 407, 419, 187167835, 187167826, 37167413,
      408 ],
    [ 35, 38, 39, 4, 15, 42, 122, 123, 34, 126, 454, 21, 116, 3, 457, 134, 51, 55, 5, 8, 125,
      288138, 463, 475, 130, 131, 12, 135 ],
    [ 143, 148, 31, 486881, 152, 486886, 36, 28, 486887, 145, 0, 4, 486894, 160, 1, 486872, 157,
      20641568400029160000487890, 164, 165, 29160187487878, 486879, 155, 9, 29160187487891,
      29160187487882, 15022, 45 ],
    [ 62, 16, 476, 517, 63, 522, 477, 478, 523, 83, 482, 483, 530, 496, 485, 508, 493,
      68812140000271526, 500, 501, 187271514, 515, 491, 503, 187271527, 187271518, 37271497, 492 ],
    [ 63, 66, 67, 58, 516, 70, 178, 179, 62, 182, 510, 511, 172, 524, 513, 190, 79, 83, 528, 529,
      181, 292194, 519, 531, 186, 187, 51525, 191 ],
    [ 563, 224, 228, 2014, 572, 4, 561, 562, 2589, 565, 566, 567, 2592, 580, 569, 2610, 233, 2604,
      584, 585, 2601, 120935668614, 575, 587, 2606, 2607, 185667581, 576 ],
    [ 116, 230, 231, 224, 628, 233, 234, 235, 4, 238, 622, 623, 228, 636, 625, 246, 251, 42, 640,
      641, 237, 37168250, 631, 643, 242, 243, 7167637, 247 ],
    [ 38, 42, 648, 713, 39, 645, 673, 674, 719, 51, 678, 679, 726, 692, 681, 704, 653,
      344061900001367722, 696, 697, 936367710, 711, 687, 699, 936367723, 936367714, 186367693,
      688 ] ]
  |>.map (List.map decodeCert)

private def partnerCertRows2 : List (List PartnerCert) :=
  [ [ 39, 122, 123, 35, 712, 126, 262, 21, 38, 266, 706, 707, 15, 720, 709, 274, 135, 51, 724,
      725, 3, 4012, 715, 727, 5, 8, 267721, 275 ],
    [ 310, 314, 315, 62, 768, 83, 318, 319, 16, 322, 762, 763, 63, 776, 765, 330, 335, 324, 780,
      781, 321, 37272334, 771, 783, 326, 327, 7271777, 331 ],
    [ 67, 178, 179, 63, 323, 182, 346, 347, 66, 350, 187272328, 329, 340, 311, 187272333, 358,
      191, 79, 313, 316, 349, 52362, 16321146870325, 187272332, 354, 355, 320, 359 ],
    [ 6646, 6650, 6651, 6042, 7203639900000006799, 32, 6654, 6655, 6425, 6658,
      432218394000000365540828804, 7203639900000006805, 6422, 7203639900000006787,
      432218394000000365540828809, 6666, 6671, 6660, 7203639900000006789, 7203639900000006792,
      6657, 364678328670, 25933104288218394000000365728326801, 432218394000000365540828808, 6662,
      6663, 7203639900000006796, 6667 ],
    [ 228, 370, 371, 364, 824, 373, 374, 375, 224, 378, 818, 819, 368, 832, 821, 386, 391, 233,
      836, 837, 377, 185668390, 827, 839, 382, 383, 35667833, 387 ],
    [ 14, 790, 791, 784, 1376, 793, 794, 795, 785, 798, 1370, 1371, 788, 1384, 1373, 806, 811,
      800, 1388, 1389, 797, 4200004800100020000001246, 1379, 1391, 802, 803, 56140020000001385,
      807 ],
    [ 231, 234, 235, 116, 50, 238, 402, 403, 230, 406, 1488041, 133, 396, 28, 1488047, 414, 247,
      251, 37, 0, 405, 7168418, 4085734166009, 1488046, 410, 411, 32, 415 ],
    [ 42, 425, 5532, 853, 422, 858, 5533, 5534, 859, 436, 5538, 5539, 866, 5552, 5541, 844, 5549,
      120060665593, 5556, 5557, 4681367850, 851, 5547, 5559, 4681367863, 4681367854,
      280699620000005553, 5548 ] ]
  |>.map (List.map decodeCert)

private def partnerCertRows3 : List (List PartnerCert) :=
  [ [ 422, 426, 427, 38, 852, 51, 430, 431, 42, 434, 846, 847, 39, 860, 849, 442, 447, 436, 864,
      865, 433, 186368446, 855, 867, 438, 439, 36367861, 443 ],
    [ 123, 262, 21, 39, 435, 266, 458, 459, 122, 462, 936368440, 441, 452, 423, 936368445, 470,
      275, 135, 425, 428, 461, 268474, 82085734366437, 936368444, 466, 467, 432, 471 ],
    [ 16, 313, 868, 769, 310, 774, 869, 870, 775, 324, 874, 875, 782, 888, 877, 760, 885, 485145,
      892, 893, 936271766, 767, 883, 895, 936271779, 936271770, 186271889, 884 ],
    [ 315, 318, 319, 310, 743, 322, 486, 487, 314, 490, 936272748, 749, 480, 731, 936272753, 498,
      331, 335, 733, 736, 489, 7272502, 76325734270745, 936272752, 494, 495, 740, 499 ],
    [ 591, 596, 14, 18003639960000001545, 600, 18003639960000001550, 589, 590,
      18003639960000001551, 593, 594, 595, 18003639960000001558, 608, 597, 18003639960000001536,
      605, 74239092000001080218397603640020000001554, 612, 613,
      1196818632000018003639960000001542, 18003639960000001543, 603, 615,
      1196818632000018003639960000001555, 1196818632000018003639960000001546, 100020000001246,
      604 ],
    [ 371, 374, 375, 228, 239, 378, 570, 571, 370, 574, 187168244, 245, 564, 227, 187168249, 582,
      387, 391, 34, 232, 573, 35668586, 10108670666241, 187168248, 578, 579, 236, 583 ],
    [ 427, 430, 431, 422, 659, 434, 682, 683, 426, 686, 4681368664, 665, 676, 647, 4681368669,
      694, 443, 447, 649, 652, 685, 36368698, 382108671366661, 4681368668, 690, 691, 656, 695 ],
    [ 730, 734, 735, 16, 485295, 324, 738, 739, 313, 742, 11249280000485300, 485301, 310, 485283,
      11249280000485305, 750, 755, 744, 485285, 485288, 741, 186272754, 1756800029105733770297,
      11249280000485304, 746, 747, 485292, 751 ] ]
  |>.map (List.map decodeCert)

private def partnerCertRows : List (List PartnerCert) :=
  partnerCertRows0 ++ partnerCertRows1 ++ partnerCertRows2 ++ partnerCertRows3

/-- Complete row-major table of $896$ partner certificates indexed by `ia * 28 + ib` for
`0 ≤ ia < 32` and `0 ≤ ib < 28`. -/
def partnerCerts : List PartnerCert := partnerCertRows.flatten

@[simp, grind =] theorem length_partnerCerts : partnerCerts.length = 896 := by
  unfold partnerCerts; rw [List.length_flatten]; rfl

/-- Checks whether `c` is a valid partner certificate for `(witnessWordsA[ia], witnessWordsB[ib])`:
all four indices are in bounds, `psiWord` separates $v$ from $v'$, and $(u v)(u' v')^{-1}$ has the
same free reduction as `expandTriples c.triples`. -/
@[expose] def checkOnePartnerCert (ia ib : Nat) (c : PartnerCert) : Bool :=
  match witnessWordsA[ia]?, witnessWordsB[ib]?,
      witnessWordsA[c.partnerA]?, witnessWordsB[c.partnerB]? with
  | some u, some v, some u', some v' =>
    (psiWord v != psiWord v') &&
      (FreeGroup.reduce ((u ++ v) ++ FreeGroup.invRev (u' ++ v')) ==
        FreeGroup.reduce (expandTriples c.triples))
  | _, _, _, _ => false

theorem checkOnePartnerCert_def (ia ib : Nat) (c : PartnerCert) :
    checkOnePartnerCert ia ib c =
      match witnessWordsA[ia]?, witnessWordsB[ib]?,
          witnessWordsA[c.partnerA]?, witnessWordsB[c.partnerB]? with
      | some u, some v, some u', some v' =>
        (psiWord v != psiWord v') &&
          (FreeGroup.reduce ((u ++ v) ++ FreeGroup.invRev (u' ++ v')) ==
            FreeGroup.reduce (expandTriples c.triples))
      | _, _, _, _ => false := rfl

/-- Logical characterization of `checkOnePartnerCert ia ib c = true` when `ia < 32` and
`ib < 28`. -/
theorem checkOnePartnerCert_eq_true_of_lt {ia ib : Nat} (hia : ia < 32) (hib : ib < 28)
    {c : PartnerCert} (hc : checkOnePartnerCert ia ib c = true) :
    ∃ (hpa : c.partnerA < 32) (hpb : c.partnerB < 28),
      psiWord (witnessWordsB[ib]'(by simpa using hib)) ≠
        psiWord (witnessWordsB[c.partnerB]'(by simpa using hpb)) ∧
      FreeGroup.reduce
          (((witnessWordsA[ia]'(by simpa using hia)) ++
              (witnessWordsB[ib]'(by simpa using hib))) ++
            FreeGroup.invRev
              ((witnessWordsA[c.partnerA]'(by simpa using hpa)) ++
                (witnessWordsB[c.partnerB]'(by simpa using hpb)))) =
        FreeGroup.reduce (expandTriples c.triples) := by
  have hiaA : ia < witnessWordsA.length := by simpa using hia
  have hibB : ib < witnessWordsB.length := by simpa using hib
  rw [checkOnePartnerCert_def, List.getElem?_eq_getElem hiaA, List.getElem?_eq_getElem hibB] at hc
  rcases hpa? : witnessWordsA[c.partnerA]? with _ | u'
  · rw [hpa?] at hc; cases hc
  · rcases hpb? : witnessWordsB[c.partnerB]? with _ | v'
    · rw [hpa?, hpb?] at hc; cases hc
    · rw [hpa?, hpb?] at hc
      rcases List.getElem?_eq_some_iff.mp hpa? with ⟨hpaA, rfl⟩
      rcases List.getElem?_eq_some_iff.mp hpb? with ⟨hpbB, rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
      exact ⟨by simpa using hpaA, by simpa using hpbB, hc.1, hc.2⟩

/-- Worked single-relator certificate for $u = aba^2$ (`ia = 13`) and $v = b^{-1}$ (`ib = 3`) with
partner $u' = \varepsilon$ (`partnerA = 0`) and $v' = b^2 a^{-2}$ (`partnerB = 14`). -/
theorem checkOnePartnerCert_example :
    checkOnePartnerCert 13 3 ⟨0, 14, [⟨[], false, true⟩]⟩ = true := rfl

private def checkColsWith (f : Nat → Nat → PartnerCert → Bool) :
    Nat → Nat → List PartnerCert → Bool
  | _, _, [] => true
  | ia, ib, c :: cs => f ia ib c && checkColsWith f ia (ib + 1) cs

private def checkRowsWith (f : Nat → Nat → PartnerCert → Bool) :
    Nat → List (List PartnerCert) → Bool
  | _, [] => true
  | ia, row :: rows =>
    (row.length == 28) && checkColsWith f ia 0 row && checkRowsWith f (ia + 1) rows

private lemma check_rows_with_append (f : Nat → Nat → PartnerCert → Bool) (ia : Nat)
    (r₁ r₂ : List (List PartnerCert)) :
    checkRowsWith f ia (r₁ ++ r₂) =
      (checkRowsWith f ia r₁ && checkRowsWith f (ia + r₁.length) r₂) := by
  induction r₁ generalizing ia with
  | nil => simp [checkRowsWith]
  | cons row rs ih =>
    have hadd : ia + 1 + rs.length = ia + (rs.length + 1) := by omega
    simp only [List.cons_append, checkRowsWith, List.length_cons, Bool.and_assoc, ih (ia + 1), hadd]

private lemma check_cols_with_getElem {f : Nat → Nat → PartnerCert → Bool} {ia ib0 : Nat}
    {row : List PartnerCert} (h : checkColsWith f ia ib0 row = true) (k : Nat)
    (hk : k < row.length) : f ia (ib0 + k) row[k] = true := by
  induction row generalizing ib0 k with
  | nil => cases hk
  | cons c cs ih =>
    simp only [checkColsWith, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hadd : ib0 + 1 + k' = ib0 + (k' + 1) := by omega
      simpa [hadd] using ih h.2 k' (Nat.lt_of_succ_lt_succ hk)

private lemma check_rows_with_getElem {f : Nat → Nat → PartnerCert → Bool} {ia0 : Nat}
    {rows : List (List PartnerCert)} (h : checkRowsWith f ia0 rows = true) (k : Nat)
    (hk : k < rows.length) :
    ∃ (hlen : rows[k].length = 28),
      ∀ (ib : Nat) (hib : ib < 28),
        f (ia0 + k) ib (rows[k][ib]'(by rw [hlen]; exact hib)) = true := by
  induction rows generalizing ia0 k with
  | nil => cases hk
  | cons row rs ih =>
    simp only [checkRowsWith, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      refine ⟨h.1.1, fun ib hib ↦ ?_⟩
      simpa using check_cols_with_getElem h.1.2 ib (by rw [h.1.1]; exact hib)
    | succ k' =>
      rcases ih h.2 k' (Nat.lt_of_succ_lt_succ hk) with ⟨hlen, hcols⟩
      refine ⟨hlen, fun ib hib ↦ ?_⟩
      have hadd : ia0 + 1 + k' = ia0 + (k' + 1) := by omega
      simpa [hadd] using hcols ib hib

private lemma getElem?_flatten_28 {α : Type*} {rows : List (List α)}
    (hlen : ∀ (k : Nat) (hk : k < rows.length), rows[k].length = 28)
    {ia ib : Nat} (hia : ia < rows.length) (hib : ib < 28) :
    rows.flatten[ia * 28 + ib]? = some (rows[ia][ib]'(by rw [hlen ia hia]; exact hib)) := by
  induction rows generalizing ia with
  | nil => cases hia
  | cons row rs ih =>
    have hrow : row.length = 28 := hlen 0 (Nat.zero_lt_succ _)
    cases ia with
    | zero =>
      have hidx : 0 * 28 + ib = ib := by omega
      have hib' : ib < row.length := by omega
      rw [List.flatten_cons, hidx, List.getElem?_append_left hib', List.getElem?_eq_getElem hib']
      rfl
    | succ ia' =>
      have hge : row.length ≤ (ia' + 1) * 28 + ib := by omega
      have hsub : (ia' + 1) * 28 + ib - row.length = ia' * 28 + ib := by omega
      rw [List.flatten_cons, List.getElem?_append_right hge, hsub]
      exact ih (fun k hk ↦ hlen (k + 1) (Nat.succ_lt_succ hk)) (Nat.lt_of_succ_lt_succ hia)

private lemma check_cert_rows_0 : checkRowsWith checkOnePartnerCert 0 partnerCertRows0 = true := rfl
private lemma check_cert_rows_8 : checkRowsWith checkOnePartnerCert 8 partnerCertRows1 = true := rfl
private lemma check_cert_rows_16 :
    checkRowsWith checkOnePartnerCert 16 partnerCertRows2 = true := rfl
private lemma check_cert_rows_24 :
    checkRowsWith checkOnePartnerCert 24 partnerCertRows3 = true := rfl
private lemma check_partnerCertRows_all :
    checkRowsWith checkOnePartnerCert 0 partnerCertRows = true := by
  have hl0 : partnerCertRows0.length = 8 := rfl
  have hl1 : partnerCertRows1.length = 8 := rfl
  have hl2 : partnerCertRows2.length = 8 := rfl
  simp only [partnerCertRows, List.append_assoc, check_rows_with_append, hl0, hl1, hl2]
  have h1 : 0 + 8 = 8 := rfl; have h2 : 0 + 8 + 8 = 16 := rfl; have h3 : 0 + 8 + 8 + 8 = 24 := rfl
  rw [check_cert_rows_0, h1, check_cert_rows_8, h2, check_cert_rows_16, h3, check_cert_rows_24]
  rfl

private lemma length_partnerCertRows : partnerCertRows.length = 32 := rfl
private lemma partnerCertRows_entry_valid {ia ib : Nat} (hia : ia < 32) (hib : ib < 28) :
    ∃ (hiaR : ia < partnerCertRows.length) (hlen : partnerCertRows[ia].length = 28),
      partnerCerts[ia * 28 + ib]? = some (partnerCertRows[ia][ib]'(by rw [hlen]; exact hib)) ∧
      checkOnePartnerCert ia ib (partnerCertRows[ia][ib]'(by rw [hlen]; exact hib)) = true := by
  have hiaR : ia < partnerCertRows.length := by rwa [length_partnerCertRows]
  have hlenAll : ∀ (k : Nat) (hk : k < partnerCertRows.length), partnerCertRows[k].length = 28 :=
    fun k hk ↦ (check_rows_with_getElem check_partnerCertRows_all k hk).1
  rcases check_rows_with_getElem check_partnerCertRows_all ia hiaR with ⟨hlen, hcols⟩
  refine ⟨hiaR, hlen, ?_, by simpa using hcols ib hib⟩
  unfold partnerCerts; exact getElem?_flatten_28 hlenAll hiaR hib

/-- Indexed certificate lookup: for every `ia < 32` and `ib < 28`, entry `ia * 28 + ib` of
`partnerCerts` exists and passes `checkOnePartnerCert ia ib`. -/
theorem partnerCerts_getElem?_valid (ia ib : Nat) (hia : ia < 32) (hib : ib < 28) :
    ∃ c, partnerCerts[ia * 28 + ib]? = some c ∧ checkOnePartnerCert ia ib c = true := by
  rcases partnerCertRows_entry_valid hia hib with ⟨_, hlen, hget, hchk⟩
  exact ⟨partnerCertRows[ia][ib]'(by rw [hlen]; exact hib), hget, hchk⟩

/-- For every `ia < 32` and `ib < 28`, `partnerCerts` contains a valid partner certificate for
`(witnessWordsA[ia], witnessWordsB[ib])`. -/
theorem partnerCerts_valid (ia ib : Nat) (hia : ia < 32) (hib : ib < 28) :
    ∃ c ∈ partnerCerts, checkOnePartnerCert ia ib c = true := by
  rcases partnerCerts_getElem?_valid ia ib hia hib with ⟨c, hget, hchk⟩
  exact ⟨c, List.mem_of_getElem? hget, hchk⟩

/-! ### Free-Group Coincidence Count ($710$ of $896$ Products) -/

/-- Checks whether the product `witnessWordsA[ia] ++ witnessWordsB[ib]` shares its reduced free
word with another index pair `(ja, jb) ≠ (ia, ib)` (`ja < 32`, `jb < 28`). -/
@[expose] def hasFreeGroupPartner (ia ib : Nat) : Bool :=
  match witnessWordsA[ia]?, witnessWordsB[ib]? with
  | some u, some v =>
    let r := FreeGroup.reduce (u ++ v)
    (List.range 32).any fun ja ↦ (List.range 28).any fun jb ↦ !(ia == ja && ib == jb) &&
      match witnessWordsA[ja]?, witnessWordsB[jb]? with
      | some u', some v' => r == FreeGroup.reduce (u' ++ v') | _, _ => false
  | _, _ => false

theorem hasFreeGroupPartner_def (ia ib : Nat) :
    hasFreeGroupPartner ia ib =
      match witnessWordsA[ia]?, witnessWordsB[ib]? with
      | some u, some v =>
        let r := FreeGroup.reduce (u ++ v)
        (List.range 32).any fun ja ↦ (List.range 28).any fun jb ↦ !(ia == ja && ib == jb) &&
          match witnessWordsA[ja]?, witnessWordsB[jb]? with
          | some u', some v' => r == FreeGroup.reduce (u' ++ v') | _, _ => false
      | _, _ => false := rfl

/-- Characterization of `hasFreeGroupPartner` as existence of a distinct witness index pair whose
concatenation has the same free reduction. -/
theorem hasFreeGroupPartner_eq_true_iff {ia ib : Nat} (hia : ia < 32) (hib : ib < 28) :
    hasFreeGroupPartner ia ib = true ↔
      ∃ (ja : Nat) (hja : ja < 32) (jb : Nat) (hjb : jb < 28),
        (ja, jb) ≠ (ia, ib) ∧
        FreeGroup.reduce
            ((witnessWordsA[ia]'(by simpa using hia)) ++
              (witnessWordsB[ib]'(by simpa using hib))) =
          FreeGroup.reduce
            ((witnessWordsA[ja]'(by simpa using hja)) ++
              (witnessWordsB[jb]'(by simpa using hjb))) := by
  have hiaA : ia < witnessWordsA.length := by simpa using hia
  have hibB : ib < witnessWordsB.length := by simpa using hib
  rw [hasFreeGroupPartner_def, List.getElem?_eq_getElem hiaA, List.getElem?_eq_getElem hibB]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨ja, hja, jb, hjb, hcond⟩
    rw [List.getElem?_eq_getElem (by simpa using hja),
      List.getElem?_eq_getElem (by simpa using hjb)] at hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      beq_iff_eq] at hcond
    refine ⟨ja, hja, jb, hjb, ?_, hcond.2⟩
    rintro ⟨rfl, rfl⟩; rcases hcond.1 with hne | hne <;> exact hne rfl
  · rintro ⟨ja, hja, jb, hjb, hne, hred⟩
    refine ⟨ja, hja, jb, hjb, ?_⟩
    rw [List.getElem?_eq_getElem (by simpa using hja),
      List.getElem?_eq_getElem (by simpa using hjb)]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      beq_iff_eq]
    refine ⟨?_, hred⟩
    by_cases h1 : ia = ja
    · exact Or.inr fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
    · exact Or.inl h1

/-- Number of index pairs `(ia, ib)` (`0 ≤ ia < 32`, `0 ≤ ib < 28`) whose concatenation coincides
with another listed product already in the free group. -/
@[expose] def freeGroupPartnerCount : Nat :=
  ((List.range 32).map fun ia ↦
    (List.range 28).countP fun ib ↦ hasFreeGroupPartner ia ib).sum

theorem freeGroupPartnerCount_def :
    freeGroupPartnerCount =
      ((List.range 32).map fun ia ↦
        (List.range 28).countP fun ib ↦ hasFreeGroupPartner ia ib).sum := rfl

/-- Equivalence between `freeGroupPartnerCount` and counting over the flattened $896$-element list
of index pairs `(ia, ib)`. -/
theorem freeGroupPartnerCount_eq_countP_flatMap :
    freeGroupPartnerCount =
      ((List.range 32).flatMap fun ia ↦
        (List.range 28).map fun ib ↦ (ia, ib)).countP fun p ↦ hasFreeGroupPartner p.1 p.2 := by
  rw [freeGroupPartnerCount_def, List.countP_flatMap]
  refine congrArg List.sum (List.map_congr_left fun ia _ ↦ ?_)
  simp [List.countP_map, Function.comp_def]

private lemma hasFreeGroupPartner_of_empty_cert {ia ib : Nat} (hia : ia < 32) (hib : ib < 28)
    {c : PartnerCert} (hc : checkOnePartnerCert ia ib c = true) (ht : c.triples.isEmpty = true) :
    hasFreeGroupPartner ia ib = true := by
  rcases checkOnePartnerCert_eq_true_of_lt hia hib hc with ⟨hpa, hpb, hpsi, hred⟩
  rw [List.isEmpty_iff.mp ht, expandTriples_nil, FreeGroup.reduce_nil] at hred
  have hmk :
      FreeGroup.mk
          (((witnessWordsA[ia]'(by simpa using hia)) ++
              (witnessWordsB[ib]'(by simpa using hib))) ++
            FreeGroup.invRev
              ((witnessWordsA[c.partnerA]'(by simpa using hpa)) ++
                (witnessWordsB[c.partnerB]'(by simpa using hpb)))) = 1 :=
    FreeGroup.reduce.exact (hred.trans FreeGroup.reduce_nil.symm)
  rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_eq_one] at hmk
  rw [hasFreeGroupPartner_eq_true_iff hia hib]
  refine ⟨c.partnerA, hpa, c.partnerB, hpb, ?_, FreeGroup.reduce.sound hmk⟩
  rintro ⟨_, rfl⟩
  exact hpsi rfl

private def letterMod42 : Fin 2 × Bool → Nat
  | (0, true) => 34 | (0, false) => 8 | (1, true) => 1 | (1, false) => 41

private lemma letter_mod42_cancel (x : Fin 2) (b : Bool) :
    (letterMod42 (x, b) + letterMod42 (x, !b)) % 42 = 0 := by revert x b; decide

private def wordMod42 (w : List (Fin 2 × Bool)) : Nat := (w.map letterMod42).sum % 42
private lemma wordMod42_append (w₁ w₂ : List (Fin 2 × Bool)) :
    wordMod42 (w₁ ++ w₂) = (wordMod42 w₁ + wordMod42 w₂) % 42 := by simp [wordMod42, Nat.add_mod]

private lemma wordMod42_reduce (w : List (Fin 2 × Bool)) :
    wordMod42 (FreeGroup.reduce w) = wordMod42 w := by
  have hcons : ∀ q l, wordMod42 (q :: l) = (letterMod42 q + wordMod42 l) % 42 :=
    fun q l ↦ by simp [wordMod42, Nat.add_mod]
  refine word_reduce_invariant wordMod42 (fun p l₁ l₂ h ↦ by rw [hcons, hcons, h])
    (fun x b tl ↦ ?_) w
  rw [hcons, hcons]
  have hc := letter_mod42_cancel x b
  have hlt : wordMod42 tl < 42 := Nat.mod_lt _ (by decide)
  omega

private def hasFreeGroupPartnerFast (ia ib : Nat) : Bool :=
  match witnessWordsA[ia]?, witnessWordsB[ib]? with
  | some u, some v =>
    let r := FreeGroup.reduce (u ++ v)
    let mu := (wordMod42 u + wordMod42 v) % 42
    (List.range 32).any fun ja ↦ (List.range 28).any fun jb ↦
      !(ia == ja && ib == jb) &&
        match witnessWordsA[ja]?, witnessWordsB[jb]? with
        | some u', some v' =>
          (mu == (wordMod42 u' + wordMod42 v') % 42) && (r == FreeGroup.reduce (u' ++ v'))
        | _, _ => false
  | _, _ => false

private lemma hasFreeGroupPartnerFast_eq (ia ib : Nat) :
    hasFreeGroupPartnerFast ia ib = hasFreeGroupPartner ia ib := by
  rw [hasFreeGroupPartnerFast, hasFreeGroupPartner]
  rcases witnessWordsA[ia]? with _ | u; · rfl
  rcases witnessWordsB[ib]? with _ | v; · rfl
  refine congrArg (List.range 32 |>.any) (funext fun ja ↦ congrArg (List.range 28 |>.any)
    (funext fun jb ↦ ?_))
  rcases witnessWordsA[ja]? with _ | u'; · rfl
  rcases witnessWordsB[jb]? with _ | v'; · rfl
  by_cases hred : FreeGroup.reduce (u ++ v) == FreeGroup.reduce (u' ++ v')
  · have heq : FreeGroup.reduce (u ++ v) = FreeGroup.reduce (u' ++ v') := beq_iff_eq.mp hred
    have hmod : (wordMod42 u + wordMod42 v) % 42 = (wordMod42 u' + wordMod42 v') % 42 := by
      rw [← wordMod42_append, ← wordMod42_reduce, heq, wordMod42_reduce, wordMod42_append]
    simp [hred, beq_iff_eq.mpr hmod]
  · simp [hred]

private def checkNoFgOne (ia ib : Nat) (c : PartnerCert) : Bool :=
  c.triples.isEmpty || !hasFreeGroupPartnerFast ia ib

private lemma check_no_fg_slice {ia0 : Nat} {rows : List (List PartnerCert)}
    (h1 : checkRowsWith checkNoFgOne ia0 (rows.take 2) = true)
    (h2 : checkRowsWith checkNoFgOne (ia0 + 2) ((rows.drop 2).take 2) = true)
    (h3 : checkRowsWith checkNoFgOne (ia0 + 4) ((rows.drop 4).take 2) = true)
    (h4 : checkRowsWith checkNoFgOne (ia0 + 6) (rows.drop 6) = true)
    (hl1 : (rows.take 2).length = 2) (hl2 : ((rows.drop 2).take 2).length = 2)
    (hl3 : ((rows.drop 4).take 2).length = 2) : checkRowsWith checkNoFgOne ia0 rows = true := by
  have h4' : checkRowsWith checkNoFgOne (ia0 + 4) (rows.drop 4) = true := by
    rw [← List.take_append_drop 2 (rows.drop 4), check_rows_with_append, hl3, h3]
    simpa [List.drop_drop, Nat.add_assoc] using h4
  have h2' : checkRowsWith checkNoFgOne (ia0 + 2) (rows.drop 2) = true := by
    rw [← List.take_append_drop 2 (rows.drop 2), check_rows_with_append, hl2, h2]
    simpa [List.drop_drop, Nat.add_assoc] using h4'
  rw [← List.take_append_drop 2 rows, check_rows_with_append, hl1, h1]
  exact h2'

private lemma nf0a : checkRowsWith checkNoFgOne 0 (partnerCertRows0.take 2) = true := rfl
private lemma nf0b : checkRowsWith checkNoFgOne 2 ((partnerCertRows0.drop 2).take 2) = true := rfl
private lemma nf0c : checkRowsWith checkNoFgOne 4 ((partnerCertRows0.drop 4).take 2) = true := rfl
private lemma nf0d : checkRowsWith checkNoFgOne 6 (partnerCertRows0.drop 6) = true := rfl
private lemma nf1a : checkRowsWith checkNoFgOne 8 (partnerCertRows1.take 2) = true := rfl
private lemma nf1b : checkRowsWith checkNoFgOne 10 ((partnerCertRows1.drop 2).take 2) = true := rfl
private lemma nf1c : checkRowsWith checkNoFgOne 12 ((partnerCertRows1.drop 4).take 2) = true := rfl
private lemma nf1d : checkRowsWith checkNoFgOne 14 (partnerCertRows1.drop 6) = true := rfl
private lemma nf2a : checkRowsWith checkNoFgOne 16 (partnerCertRows2.take 2) = true := rfl
private lemma nf2b : checkRowsWith checkNoFgOne 18 ((partnerCertRows2.drop 2).take 2) = true := rfl
private lemma nf2c : checkRowsWith checkNoFgOne 20 ((partnerCertRows2.drop 4).take 2) = true := rfl
private lemma nf2d : checkRowsWith checkNoFgOne 22 (partnerCertRows2.drop 6) = true := rfl
private lemma nf3a : checkRowsWith checkNoFgOne 24 (partnerCertRows3.take 2) = true := rfl
private lemma nf3b : checkRowsWith checkNoFgOne 26 ((partnerCertRows3.drop 2).take 2) = true := rfl
private lemma nf3c : checkRowsWith checkNoFgOne 28 ((partnerCertRows3.drop 4).take 2) = true := rfl
private lemma nf3d : checkRowsWith checkNoFgOne 30 (partnerCertRows3.drop 6) = true := rfl
private lemma check_no_fg_all : checkRowsWith checkNoFgOne 0 partnerCertRows = true := by
  have s0 := check_no_fg_slice nf0a nf0b nf0c nf0d rfl rfl rfl
  have s1 := check_no_fg_slice nf1a nf1b nf1c nf1d rfl rfl rfl
  have s2 := check_no_fg_slice nf2a nf2b nf2c nf2d rfl rfl rfl
  have s3 := check_no_fg_slice nf3a nf3b nf3c nf3d rfl rfl rfl
  have hl0 : partnerCertRows0.length = 8 := rfl
  have hl1 : partnerCertRows1.length = 8 := rfl
  have hl2 : partnerCertRows2.length = 8 := rfl
  simp only [partnerCertRows, List.append_assoc, check_rows_with_append, hl0, hl1, hl2]
  have h1 : 0 + 8 = 8 := rfl; have h2 : 0 + 8 + 8 = 16 := rfl; have h3 : 0 + 8 + 8 + 8 = 24 := rfl
  rw [s0, h1, s1, h2, s2, h3, s3]; rfl

/-- Exactly $710$ of the $896$ products in $A \times B$ coincide with another product in the free
group. -/
theorem freeGroupPartnerCount_eq : freeGroupPartnerCount = 710 := by
  have hempty_sum :
      ((List.range 32).map fun ia ↦ (List.range 28).countP fun ib ↦
        match partnerCertRows[ia]? with
        | some row => match row[ib]? with | some c => c.triples.isEmpty | none => false
        | none => false).sum = 710 := rfl
  rw [freeGroupPartnerCount_def, ← hempty_sum]
  refine congrArg List.sum (List.map_congr_left fun ia hia_mem ↦ ?_)
  refine List.countP_congr fun ib hib_mem ↦ ?_
  have hia : ia < 32 := List.mem_range.mp hia_mem
  have hib : ib < 28 := List.mem_range.mp hib_mem
  have hiaR : ia < partnerCertRows.length := by rwa [length_partnerCertRows]
  have hlen : partnerCertRows[ia].length = 28 :=
    (check_rows_with_getElem check_partnerCertRows_all ia hiaR).1
  have hibR : ib < partnerCertRows[ia].length := hlen ▸ hib
  rw [List.getElem?_eq_getElem hiaR]; dsimp only; rw [List.getElem?_eq_getElem hibR]; dsimp only
  rcases partnerCertRows_entry_valid hia hib with ⟨_, _, _, hchk⟩
  have hnofg := (check_rows_with_getElem check_no_fg_all ia hiaR).2 ib hib
  simp only [checkNoFgOne] at hnofg
  have hzero : 0 + ia = ia := by omega
  rw [hzero, hasFreeGroupPartnerFast_eq] at hnofg
  cases ht : partnerCertRows[ia][ib].triples.isEmpty
  · rw [ht, Bool.false_or, Bool.not_eq_true'] at hnofg; simp [hnofg]
  · simp [hasFreeGroupPartner_of_empty_cert hia hib hchk ht]

/-- Exactly $186$ of the $896$ products in $A \times B$ have no partner equal in the free group. -/
theorem noFreeGroupPartnerCount_eq : 896 - freeGroupPartnerCount = 186 := by
  rw [freeGroupPartnerCount_eq]

end Papers.arxiv_2609_22380
