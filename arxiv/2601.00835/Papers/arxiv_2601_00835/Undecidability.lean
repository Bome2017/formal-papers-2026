module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rybalov, "On the Diophantine
   problem related to power circuits", arXiv:2601.00835, https://arxiv.org/abs/2601.00835, DOI:
   https://doi.org/10.46298/jgcc.2026.18.1.17270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.AutomaticStructure.KhoussainovNerode
public import Papers.arxiv_2601_00835.Definability
public import Papers.arxiv_2601_00835.RestrictedDP

import Mathlib.Computability.Reduce

/-!
# Undecidability of the Power-Circuit Diophantine Problem and Non-Automaticity (`arXiv:2601.00835`)

This module completes the formalization of Alexander Rybalov, *On the Diophantine problem related
to power circuits* (`Rybalov2.tex`, `arXiv:2601.00835`, DOI
`10.46298/jgcc.2026.18.1.17270`, Section 2, lines 240–264), under standard Lean axioms.

Given any Skolem-form system `S : List SkolemEq`, we compile `S` primitive-recursively into a
pure-equational system `compileSkolemSystem S` over `powerCircuitLang` in `compiledSkolemArity S`
variables, replacing each `.mul i j k` equation by a relabeled copy of `mulGraphEqList`, translating
each `.add` / `.succ` equation directly, and enforcing `1 < x_v` via `1 + z_v = x_v` on variables
in `allVars S` not occurring in any `.mul` equation. This many-one reduction proves undecidability
of both the equational and general Diophantine problems over `ℕ+`, undecidability of the complete
first-order theory of `ℕ+` in `powerCircuitLang`, and non-automaticity (both general and injective)
of the power-circuit structure via the Khoussainov--Nerode theorem.

## Main declarations

- **Pure-equational compilation of Skolem-form systems**:
  - `Papers.arxiv_2601_00835.compiledSkolemArity`,
    `Papers.arxiv_2601_00835.compiledSkolemArity_def`,
    `Papers.arxiv_2601_00835.primrec_compiledSkolemArity`: variable arity of the compiled
    power-circuit system.
  - `Papers.arxiv_2601_00835.compileSkolemSystem`,
    `Papers.arxiv_2601_00835.isEqSolvable_compileSkolemSystem_iff`: pure-equational compilation
    preserving solvability between `SkolemEq.IsSystemGtOneSolvable S` and `ℕ+`-solutions of
    `compileSkolemSystem S`.
  - `Papers.arxiv_2601_00835.encodeCompiledSkolemSystem`,
    `Papers.arxiv_2601_00835.encodeCompiledSkolemSystem_eq`,
    `Papers.arxiv_2601_00835.primrec_encodeCompiledSkolemSystem`,
    `Papers.arxiv_2601_00835.computable_encodeCompiledSkolemSystem`,
    `Papers.arxiv_2601_00835.eqDiophantineSystemCodes_encodeCompiledSkolemSystem_iff`:
    primitive-recursive Gödel-encoded reduction to `powerCircuitLang.eqDiophantineSystemCodes ℕ+`.
- **Main theorem and non-automaticity corollaries**:
  - `Papers.arxiv_2601_00835.not_isDecidableEqDiophantine_powerCircuit`: undecidability of the
    pure-equational Diophantine problem over `ℕ+` in `powerCircuitLang`.
  - `Papers.arxiv_2601_00835.not_isDecidableDiophantine_powerCircuit`: undecidability of the
    Diophantine problem over $\tilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$.
  - `Papers.arxiv_2601_00835.isUndecidable_completeTheory_powerCircuit`: undecidability of the
    complete first-order theory `powerCircuitLang.completeTheory ℕ+`.
  - `Papers.arxiv_2601_00835.not_isAutomaticStructure_powerCircuit`,
    `Papers.arxiv_2601_00835.not_isInjectiveAutomaticStructure_powerCircuit`: $\tilde{N}$ is
    neither automatic nor injective-automatic.
- **Concrete non-vacuity and non-tautology witnesses**:
  - `Papers.arxiv_2601_00835.exists_solvable_compiledSkolemSystem`: solvability of the compiled
    system for a concrete Skolem system (`[.add 1 0 0, .mul 1 0 0]`) in `ℕ+`.
  - `Papers.arxiv_2601_00835.exists_unsolvable_compiledSkolemSystem`: unsolvability of the
    compiled system for `[.succ 0 0]` in `ℕ+`.

## Source correspondence

- `Rybalov2.tex` (`arXiv:2601.00835`, Section 2):
  - Theorem 2.8 (`\label{main}`, lines 240–257):
    `Papers.arxiv_2601_00835.compiledSkolemArity`,
    `Papers.arxiv_2601_00835.compileSkolemSystem`,
    `Papers.arxiv_2601_00835.isEqSolvable_compileSkolemSystem_iff`,
    `Papers.arxiv_2601_00835.encodeCompiledSkolemSystem`,
    `Papers.arxiv_2601_00835.computable_encodeCompiledSkolemSystem`,
    `Papers.arxiv_2601_00835.not_isDecidableEqDiophantine_powerCircuit`,
    `Papers.arxiv_2601_00835.not_isDecidableDiophantine_powerCircuit`.
  - Corollary 2.9 (`lines 259–263`):
    `Papers.arxiv_2601_00835.isUndecidable_completeTheory_powerCircuit`,
    `Papers.arxiv_2601_00835.not_isAutomaticStructure_powerCircuit`,
    `Papers.arxiv_2601_00835.not_isInjectiveAutomaticStructure_powerCircuit`.

## Formalization Notes

None in the statements of Theorem 2.8 or Corollary 2.9; see
`README.md#formalization-notes` for the Lemma 2.5 codomain boundary
discrepancy in Section 2.
-/

public section

namespace Papers.arxiv_2601_00835

open FirstOrder FirstOrder.Language

/-! ### 1. Pure-Equational Power-Circuit Compilation of Skolem Systems -/

/-- Variable arity of the compiled pure-equational `powerCircuitLang` system for `S`: variable slots
`[0, B)` (`B = SkolemEq.varBound S`), `mulGraphWitnessArity`-wide witness blocks `[B + 36 * idx,
B + 36 * (idx + 1))` for each equation index `idx < S.length`, and slack variables
`[B + 36 * S.length, B + 36 * S.length + B)` enforcing `x_v > 1` on non-multiplication
variables. -/
def compiledSkolemArity (S : List SkolemEq) : ℕ :=
  SkolemEq.varBound S + mulGraphWitnessArity * S.length + SkolemEq.varBound S

/-- Definitional unfolding of `compiledSkolemArity`. -/
theorem compiledSkolemArity_def (S : List SkolemEq) :
    compiledSkolemArity S =
      SkolemEq.varBound S + mulGraphWitnessArity * S.length + SkolemEq.varBound S := by rfl

/-- `compiledSkolemArity` is primitive recursive. -/
theorem primrec_compiledSkolemArity : Primrec compiledSkolemArity :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp SkolemEq.primrec_varBound
      (Primrec.nat_mul.comp (Primrec.const mulGraphWitnessArity) Primrec.list_length))
    SkolemEq.primrec_varBound

private def varIdx (S : List SkolemEq) (v : ℕ) (hv : v < SkolemEq.varBound S) :
    Fin (compiledSkolemArity S) :=
  ⟨v, by dsimp [compiledSkolemArity]; omega⟩

private def witIdx (S : List SkolemEq) (idx : Fin S.length) (r : Fin mulGraphWitnessArity) :
    Fin (compiledSkolemArity S) :=
  ⟨SkolemEq.varBound S + mulGraphWitnessArity * idx.val + r.val, by
    have hm : mulGraphWitnessArity * (idx.val + 1) ≤ mulGraphWitnessArity * S.length :=
      Nat.mul_le_mul_left mulGraphWitnessArity idx.isLt
    have hr : r.val < mulGraphWitnessArity := r.isLt
    dsimp [compiledSkolemArity]
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega⟩

private def gtOneIdx (S : List SkolemEq) (v : ℕ) (hv : v < SkolemEq.varBound S) :
    Fin (compiledSkolemArity S) :=
  ⟨SkolemEq.varBound S + mulGraphWitnessArity * S.length + v, by
    dsimp [compiledSkolemArity]; omega⟩

private def compileSkolemEqItem (S : List SkolemEq) (idx : Fin S.length) :
    (eq : SkolemEq) → eq ∈ S →
      List (powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)) ×
        powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)))
  | .mul i j k, h =>
    let hlt := SkolemEq.lt_varBound_of_mul h
    let aIdx : Fin 3 → Fin (compiledSkolemArity S) :=
      ![varIdx S j hlt.2.1, varIdx S k hlt.2.2, varIdx S i hlt.1]
    mulGraphEqList.map fun p ↦
      (p.1.relabel (Sum.map id (Fin.addCases aIdx (witIdx S idx))),
        p.2.relabel (Sum.map id (Fin.addCases aIdx (witIdx S idx))))
  | .add i j k, h =>
    let hlt := SkolemEq.lt_varBound_of_add h
    [(pcVar (varIdx S i hlt.1),
      pcAdd (pcVar (varIdx S j hlt.2.1)) (pcVar (varIdx S k hlt.2.2)))]
  | .succ i j, h =>
    let hlt := SkolemEq.lt_varBound_of_succ h
    [(pcVar (varIdx S i hlt.1), pcAdd (pcVar (varIdx S j hlt.2)) pcOne)]

private def compileOneSkolemEq (S : List SkolemEq) (idx : Fin S.length) :
    List (powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S))) :=
  compileSkolemEqItem S idx S[idx] (List.getElem_mem idx.isLt)

private lemma compileOneSkolemEq_eq {S : List SkolemEq} {idx : Fin S.length} {eq : SkolemEq}
    (heq : S[idx] = eq) :
    compileOneSkolemEq S idx =
      compileSkolemEqItem S idx eq (heq ▸ List.getElem_mem idx.isLt) := by
  dsimp only [compileOneSkolemEq]
  generalize List.getElem_mem idx.isLt = hm
  subst heq; rfl

private def compileEqsGo (S : List SkolemEq) : ℕ →
    List (powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)))
  | 0 => []
  | idx + 1 =>
    compileEqsGo S idx ++
      if h : idx < S.length then compileOneSkolemEq S ⟨idx, h⟩ else []

private lemma mem_compileEqsGo_iff (S : List SkolemEq) :
    ∀ n ≤ S.length,
      ∀ eq : powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)) ×
          powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)),
        eq ∈ compileEqsGo S n ↔
          ∃ idx : Fin S.length, idx.val < n ∧ eq ∈ compileOneSkolemEq S idx
  | 0, _, eq => by simp [compileEqsGo]
  | n + 1, hn, eq => by
    have hn' : n ≤ S.length := Nat.le_of_succ_le hn
    rw [compileEqsGo]
    split_ifs with hlt
    · rw [List.mem_append, mem_compileEqsGo_iff S n hn' eq]
      constructor
      · rintro (⟨idx, hlt', hmem⟩ | hmem)
        · exact ⟨idx, Nat.lt_succ_of_lt hlt', hmem⟩
        · exact ⟨⟨n, hn⟩, Nat.lt_succ_self n, hmem⟩
      · rintro ⟨idx, hlt', hmem⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt'' | heq
        · exact Or.inl ⟨idx, hlt'', hmem⟩
        · exact Or.inr (by cases idx; simp only at heq; subst heq; exact hmem)
    · omega

private def compileVarGtOneGo (S : List SkolemEq) :
    ∀ L : List ℕ, (∀ v ∈ L, v ∈ SkolemEq.allVars S) →
      List (powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)) ×
        powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)))
  | [], _ => []
  | v :: tl, hL =>
    let tail := compileVarGtOneGo S tl fun u hu ↦ hL u (List.mem_cons_of_mem v hu)
    if v ∈ SkolemEq.mulVars S then tail
    else
      have hv : v < SkolemEq.varBound S :=
        SkolemEq.lt_varBound (hL v List.mem_cons_self)
      (pcAdd pcOne (pcVar (gtOneIdx S v hv)), pcVar (varIdx S v hv)) :: tail

private lemma mem_compileVarGtOneGo_iff (S : List SkolemEq) :
    ∀ (L : List ℕ) (hL : ∀ v ∈ L, v ∈ SkolemEq.allVars S)
      (eq : powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)) ×
        powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S))),
      eq ∈ compileVarGtOneGo S L hL ↔
        ∃ (v : ℕ) (hv : v ∈ L) (_ : v ∉ SkolemEq.mulVars S),
          eq = (pcAdd pcOne (pcVar (gtOneIdx S v (SkolemEq.lt_varBound (hL v hv)))),
            pcVar (varIdx S v (SkolemEq.lt_varBound (hL v hv))))
  | [], _, eq => by simp [compileVarGtOneGo]
  | v :: tl, hL, eq => by
    dsimp only [compileVarGtOneGo]
    split_ifs with hmul
    · rw [mem_compileVarGtOneGo_iff S tl _ eq]
      constructor
      · rintro ⟨u, hu, hum, rfl⟩
        exact ⟨u, List.mem_cons_of_mem v hu, hum, rfl⟩
      · rintro ⟨u, hu, hum, rfl⟩
        rcases List.mem_cons.mp hu with rfl | hutl
        · exact (hum hmul).elim
        · exact ⟨u, hutl, hum, rfl⟩
    · rw [List.mem_cons, mem_compileVarGtOneGo_iff S tl _ eq]
      constructor
      · rintro (rfl | ⟨u, hu, hum, rfl⟩)
        · exact ⟨v, List.mem_cons_self, hmul, rfl⟩
        · exact ⟨u, List.mem_cons_of_mem v hu, hum, rfl⟩
      · rintro ⟨u, hu, hum, rfl⟩
        rcases List.mem_cons.mp hu with rfl | hutl
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hutl, hum, rfl⟩

/-- Compiles a finite Skolem-form system `S : List SkolemEq` into an equivalent pure-equational
`powerCircuitLang` system in `compiledSkolemArity S` variables over `ℕ+`. Each `.mul` equation is
replaced by a relabeled copy of `mulGraphEqList`, each `.add`/`.succ` equation is translated
directly, and each variable in `allVars S` not appearing in `mulVars S` receives the `> 1` witness
`1 + z_v = x_v`. -/
def compileSkolemSystem (S : List SkolemEq) :
    List (powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (compiledSkolemArity S))) :=
  compileEqsGo S S.length ++ compileVarGtOneGo S (SkolemEq.allVars S) fun _ hv ↦ hv

private lemma realize_compileSkolemEqItem_mul {S : List SkolemEq} {idx : Fin S.length}
    {i j k : ℕ} (h : SkolemEq.mul i j k ∈ S) (env : Fin (compiledSkolemArity S) → ℕ+)
    (hw : ∀ eq ∈ compileSkolemEqItem S idx (.mul i j k) h,
      eq.1.realize (Sum.elim Empty.elim env) = eq.2.realize (Sum.elim Empty.elim env)) :
    let hlt := SkolemEq.lt_varBound_of_mul h
    1 < env (varIdx S j hlt.2.1) ∧ 1 < env (varIdx S k hlt.2.2) ∧
      env (varIdx S i hlt.1) = env (varIdx S j hlt.2.1) * env (varIdx S k hlt.2.2) := by
  dsimp only [compileSkolemEqItem] at hw
  let hlt := SkolemEq.lt_varBound_of_mul h
  let aIdx : Fin 3 → Fin (compiledSkolemArity S) :=
    ![varIdx S j hlt.2.1, varIdx S k hlt.2.2, varIdx S i hlt.1]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hw
  rw [mulGraphEqList_relabel_iff aIdx (witIdx S idx) env] at hw
  have hspec := (mulGraphEqList_spec (env ∘ aIdx)).mpr ⟨env ∘ witIdx S idx, hw⟩
  simpa [aIdx] using hspec

private lemma realize_compileSkolemEqItem_add {S : List SkolemEq} {idx : Fin S.length}
    {i j k : ℕ} (h : SkolemEq.add i j k ∈ S) (env : Fin (compiledSkolemArity S) → ℕ+) :
    (∀ eq ∈ compileSkolemEqItem S idx (.add i j k) h,
        eq.1.realize (Sum.elim Empty.elim env) = eq.2.realize (Sum.elim Empty.elim env)) ↔
      let hlt := SkolemEq.lt_varBound_of_add h
      env (varIdx S i hlt.1) = env (varIdx S j hlt.2.1) + env (varIdx S k hlt.2.2) := by
  simp only [compileSkolemEqItem, List.mem_singleton, forall_eq, realize_pcVar, realize_pcAdd,
    Sum.elim_inr]

private lemma realize_compileSkolemEqItem_succ {S : List SkolemEq} {idx : Fin S.length}
    {i j : ℕ} (h : SkolemEq.succ i j ∈ S) (env : Fin (compiledSkolemArity S) → ℕ+) :
    (∀ eq ∈ compileSkolemEqItem S idx (.succ i j) h,
        eq.1.realize (Sum.elim Empty.elim env) = eq.2.realize (Sum.elim Empty.elim env)) ↔
      let hlt := SkolemEq.lt_varBound_of_succ h
      env (varIdx S i hlt.1) = env (varIdx S j hlt.2) + 1 := by
  simp only [compileSkolemEqItem, List.mem_singleton, forall_eq, realize_pcVar, realize_pcAdd,
    realize_pcOne, Sum.elim_inr]

private def toPNatGtOne (m : {n : ℕ // 1 < n}) : ℕ+ :=
  ⟨m.1, Nat.lt_trans Nat.zero_lt_one m.2⟩

@[simp] private lemma coe_toPNatGtOne (m : {n : ℕ // 1 < n}) :
    (toPNatGtOne m : ℕ) = m.1 := rfl

private def predPNatGtOne (m : {n : ℕ // 1 < n}) : ℕ+ :=
  ⟨m.1 - 1, by have := m.2; omega⟩

@[simp] private lemma coe_predPNatGtOne (m : {n : ℕ // 1 < n}) :
    (predPNatGtOne m : ℕ) = m.1 - 1 := rfl

private lemma exists_mulWitness (x : ℕ → {m : ℕ // 1 < m}) {i j k : ℕ}
    (hmul : (x i).1 = (x j).1 * (x k).1) :
    ∃ w : Fin mulGraphWitnessArity → ℕ+,
      ∀ eq ∈ mulGraphEqList,
        eq.1.realize (Sum.elim Empty.elim
          (Fin.append ![toPNatGtOne (x j), toPNatGtOne (x k), toPNatGtOne (x i)] w)) =
          eq.2.realize (Sum.elim Empty.elim
            (Fin.append ![toPNatGtOne (x j), toPNatGtOne (x k), toPNatGtOne (x i)] w)) := by
  refine (mulGraphEqList_spec
    ![toPNatGtOne (x j), toPNatGtOne (x k), toPNatGtOne (x i)]).mp ?_
  refine ⟨?_, ?_, PNat.eq ?_⟩
  · rw [← PNat.coe_lt_coe, PNat.one_coe]
    change 1 < (toPNatGtOne (x j) : ℕ)
    simpa using (x j).2
  · rw [← PNat.coe_lt_coe, PNat.one_coe]
    change 1 < (toPNatGtOne (x k) : ℕ)
    simpa using (x k).2
  · change (toPNatGtOne (x i) : ℕ) = ((toPNatGtOne (x j) * toPNatGtOne (x k) : ℕ+) : ℕ)
    simpa [PNat.mul_coe] using hmul

private noncomputable def mulWitnessItem (x : ℕ → {m : ℕ // 1 < m}) {S : List SkolemEq}
    (hx : ∀ eq ∈ S, eq.Eval fun i ↦ (x i).1) :
    (eq : SkolemEq) → eq ∈ S → Fin mulGraphWitnessArity → ℕ+
  | .mul i j k, h => Classical.choose (exists_mulWitness x (i := i) (j := j) (k := k)
      (by simpa [SkolemEq.eval_mul] using hx (.mul i j k) h))
  | .add _ _ _, _ | .succ _ _, _ => fun _ ↦ 1

private lemma mulWitnessItem_congr (x : ℕ → {m : ℕ // 1 < m}) {S : List SkolemEq}
    (hx : ∀ eq ∈ S, eq.Eval fun i ↦ (x i).1)
    {i j : Fin S.length} (hij : i = j) {r₁ r₂ : Fin mulGraphWitnessArity} (hr : r₁ = r₂)
    (h₁ : S[i] ∈ S) (h₂ : S[j] ∈ S) :
    mulWitnessItem x hx S[i] h₁ r₁ = mulWitnessItem x hx S[j] h₂ r₂ := by
  subst hij; subst hr; rfl

private noncomputable def skolemCompiledEnv (S : List SkolemEq) (x : ℕ → {m : ℕ // 1 < m})
    (hx : ∀ eq ∈ S, eq.Eval fun i ↦ (x i).1) (p : Fin (compiledSkolemArity S)) : ℕ+ :=
  let B := SkolemEq.varBound S
  if h₁ : p.val < B then
    toPNatGtOne (x p.val)
  else if h₂ : p.val < B + mulGraphWitnessArity * S.length then
    let q := p.val - B
    have hq : q < mulGraphWitnessArity * S.length := by omega
    have hpos : 0 < mulGraphWitnessArity := by rw [mulGraphWitnessArity_def]; omega
    let idx : Fin S.length := ⟨q / mulGraphWitnessArity, Nat.div_lt_of_lt_mul hq⟩
    let r : Fin mulGraphWitnessArity := ⟨q % mulGraphWitnessArity, Nat.mod_lt q hpos⟩
    mulWitnessItem x hx S[idx] (List.getElem_mem idx.isLt) r
  else
    let v := p.val - (B + mulGraphWitnessArity * S.length)
    predPNatGtOne (x v)

private lemma skolemCompiledEnv_varIdx (S : List SkolemEq) (x : ℕ → {m : ℕ // 1 < m})
    (hx : ∀ eq ∈ S, eq.Eval fun i ↦ (x i).1) (v : ℕ) (hv : v < SkolemEq.varBound S) :
    skolemCompiledEnv S x hx (varIdx S v hv) = toPNatGtOne (x v) := by
  rw [skolemCompiledEnv]
  have hval : (varIdx S v hv).val = v := rfl
  split_ifs with h₁ h₂
  · exact congrArg toPNatGtOne (congrArg x hval)
  · rw [hval] at h₁; exact absurd hv h₁
  · rw [hval] at h₁; exact absurd hv h₁

private lemma skolemCompiledEnv_gtOneIdx (S : List SkolemEq) (x : ℕ → {m : ℕ // 1 < m})
    (hx : ∀ eq ∈ S, eq.Eval fun i ↦ (x i).1) (v : ℕ) (hv : v < SkolemEq.varBound S) :
    skolemCompiledEnv S x hx (gtOneIdx S v hv) = predPNatGtOne (x v) := by
  rw [skolemCompiledEnv]
  have hval : (gtOneIdx S v hv).val =
      SkolemEq.varBound S + mulGraphWitnessArity * S.length + v := rfl
  split_ifs with h₁ h₂
  · rw [hval] at h₁; omega
  · rw [hval] at h₂; omega
  · rw [hval]
    have hsub : SkolemEq.varBound S + mulGraphWitnessArity * S.length + v -
        (SkolemEq.varBound S + mulGraphWitnessArity * S.length) = v := by omega
    exact congrArg predPNatGtOne (congrArg x hsub)

private lemma skolemCompiledEnv_witIdx (S : List SkolemEq) (x : ℕ → {m : ℕ // 1 < m})
    (hx : ∀ eq ∈ S, eq.Eval fun i ↦ (x i).1) (idx : Fin S.length)
    (r : Fin mulGraphWitnessArity) :
    skolemCompiledEnv S x hx (witIdx S idx r) =
      mulWitnessItem x hx S[idx] (List.getElem_mem idx.isLt) r := by
  have hr : r.val < mulGraphWitnessArity := r.isLt
  have hval : (witIdx S idx r).val =
      SkolemEq.varBound S + mulGraphWitnessArity * idx.val + r.val := rfl
  have hlt : SkolemEq.varBound S + mulGraphWitnessArity * idx.val + r.val <
      SkolemEq.varBound S + mulGraphWitnessArity * S.length := by
    have hm : mulGraphWitnessArity * (idx.val + 1) ≤ mulGraphWitnessArity * S.length :=
      Nat.mul_le_mul_left mulGraphWitnessArity idx.isLt
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  rw [skolemCompiledEnv]
  split_ifs with h₁ h₂
  · rw [hval] at h₁; omega
  · have hsub : (witIdx S idx r).val - SkolemEq.varBound S =
        mulGraphWitnessArity * idx.val + r.val := by
      rw [hval]; omega
    have hpos : 0 < mulGraphWitnessArity := by rw [mulGraphWitnessArity_def]; omega
    have hdiv : (mulGraphWitnessArity * idx.val + r.val) / mulGraphWitnessArity = idx.val := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
    have hmod : (mulGraphWitnessArity * idx.val + r.val) % mulGraphWitnessArity = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hidx_eq : (⟨((witIdx S idx r).val - SkolemEq.varBound S) / mulGraphWitnessArity,
        Nat.div_lt_of_lt_mul (by omega)⟩ : Fin S.length) = idx :=
      Fin.ext (by dsimp only; rw [hsub, hdiv])
    have hr_eq : (⟨((witIdx S idx r).val - SkolemEq.varBound S) % mulGraphWitnessArity,
        Nat.mod_lt _ hpos⟩ : Fin mulGraphWitnessArity) = r :=
      Fin.ext (by dsimp only; rw [hsub, hmod])
    exact mulWitnessItem_congr x hx hidx_eq hr_eq _ _
  · rw [hval] at h₂; exact absurd hlt h₂

/-- **Equivalence of Skolem-form systems over `{m : ℕ // 1 < m}` and compiled pure-equational
`powerCircuitLang` systems over `ℕ+`**: `compileSkolemSystem S` has a solution in `ℕ+` if and
only if `S` has a solution over `{m : ℕ // 1 < m}`. -/
theorem isEqSolvable_compileSkolemSystem_iff (S : List SkolemEq) :
    (∃ env : Fin (compiledSkolemArity S) → ℕ+, ∀ eq ∈ compileSkolemSystem S,
        eq.1.realize (Sum.elim Empty.elim env) = eq.2.realize (Sum.elim Empty.elim env)) ↔
      SkolemEq.IsSystemGtOneSolvable S := by
  rw [SkolemEq.isSystemGtOneSolvable_iff]
  constructor
  · rintro ⟨env, henv⟩
    have heqs : ∀ idx : Fin S.length,
        ∀ eq ∈ compileOneSkolemEq S idx,
          eq.1.realize (Sum.elim Empty.elim env) = eq.2.realize (Sum.elim Empty.elim env) :=
      fun idx eq hmem ↦ henv eq (List.mem_append_left _
        ((mem_compileEqsGo_iff S S.length (le_refl _) eq).mpr ⟨idx, idx.isLt, hmem⟩))
    have hgt : ∀ v (hv : v ∈ SkolemEq.allVars S),
        1 < (env (varIdx S v (SkolemEq.lt_varBound hv)) : ℕ) := by
      intro v hv
      by_cases hmul : v ∈ SkolemEq.mulVars S
      · obtain ⟨i, j, k, hmem, hdisj⟩ := SkolemEq.mem_mulVars_iff.mp hmul
        obtain ⟨idx, hidx, hSidx⟩ := List.getElem_of_mem hmem
        have hrel := heqs ⟨idx, hidx⟩
        rw [compileOneSkolemEq_eq (idx := ⟨idx, hidx⟩) hSidx] at hrel
        rcases realize_compileSkolemEqItem_mul (hSidx ▸ List.getElem_mem hidx) env hrel with
          ⟨hj1, hk1, hi_eq⟩
        have hj2 : 1 < (env (varIdx S j (SkolemEq.lt_varBound_of_mul
            (hSidx ▸ List.getElem_mem hidx)).2.1) : ℕ) := hj1
        have hk2 : 1 < (env (varIdx S k (SkolemEq.lt_varBound_of_mul
            (hSidx ▸ List.getElem_mem hidx)).2.2) : ℕ) := hk1
        have hi_coe := congrArg PNat.val hi_eq
        rw [PNat.mul_coe] at hi_coe
        rcases hdisj with rfl | rfl | rfl
        · have hi2 : 1 < (env (varIdx S v (SkolemEq.lt_varBound_of_mul
              (hSidx ▸ List.getElem_mem hidx)).1) : ℕ) := by nlinarith
          simpa [varIdx] using hi2
        · simpa [varIdx] using hj2
        · simpa [varIdx] using hk2
      · have hmem := (mem_compileVarGtOneGo_iff S (SkolemEq.allVars S) (fun _ h ↦ h)
            (pcAdd pcOne (pcVar (gtOneIdx S v (SkolemEq.lt_varBound hv))),
              pcVar (varIdx S v (SkolemEq.lt_varBound hv)))).mpr ⟨v, hv, hmul, rfl⟩
        have hsat := henv _ (List.mem_append_right _ hmem)
        simp only [realize_pcAdd, realize_pcOne, realize_pcVar, Sum.elim_inr] at hsat
        have hcoe := congrArg PNat.val hsat
        rw [PNat.add_coe, PNat.one_coe] at hcoe
        have hz : 1 ≤ (env (gtOneIdx S v (SkolemEq.lt_varBound hv)) : ℕ) := (env _).pos
        omega
    let x : ℕ → {m : ℕ // 1 < m} := fun v ↦
      if hv : v ∈ SkolemEq.allVars S then
        ⟨(env (varIdx S v (SkolemEq.lt_varBound hv)) : ℕ), hgt v hv⟩
      else ⟨2, by decide⟩
    have hx_mem : ∀ {v : ℕ} (hv : v ∈ SkolemEq.allVars S),
        (x v).1 = (env (varIdx S v (SkolemEq.lt_varBound hv)) : ℕ) :=
      fun hv ↦ by simp [x, hv]
    have varIdx_irrel : ∀ {v : ℕ} (h₁ h₂ : v < SkolemEq.varBound S),
        varIdx S v h₁ = varIdx S v h₂ := fun _ _ ↦ rfl
    refine ⟨x, fun eq heq ↦ ?_⟩
    obtain ⟨idx, hidx, hSidx⟩ := List.getElem_of_mem heq
    have hrel := heqs ⟨idx, hidx⟩
    cases eq with
    | mul i j k =>
      rw [compileOneSkolemEq_eq (idx := ⟨idx, hidx⟩) hSidx] at hrel
      have hmul := realize_compileSkolemEqItem_mul (hSidx ▸ List.getElem_mem hidx) env hrel
      have hvi := SkolemEq.mem_allVars_iff.mpr (Or.inl ⟨i, j, k, heq, Or.inl rfl⟩)
      have hvj := SkolemEq.mem_allVars_iff.mpr (Or.inl ⟨i, j, k, heq, Or.inr (Or.inl rfl)⟩)
      have hvk := SkolemEq.mem_allVars_iff.mpr (Or.inl ⟨i, j, k, heq, Or.inr (Or.inr rfl)⟩)
      rw [SkolemEq.eval_mul, hx_mem hvi, hx_mem hvj, hx_mem hvk]
      have hi_coe := congrArg PNat.val hmul.2.2
      rw [PNat.mul_coe] at hi_coe
      simpa only [varIdx_irrel] using hi_coe
    | add i j k =>
      rw [compileOneSkolemEq_eq (idx := ⟨idx, hidx⟩) hSidx,
        realize_compileSkolemEqItem_add] at hrel
      have hvi := SkolemEq.mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, j, k, heq, Or.inl rfl⟩))
      have hvj := SkolemEq.mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, j, k, heq, Or.inr (Or.inl rfl)⟩))
      have hvk := SkolemEq.mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, j, k, heq, Or.inr (Or.inr rfl)⟩))
      rw [SkolemEq.eval_add, hx_mem hvi, hx_mem hvj, hx_mem hvk]
      have hadd_coe := congrArg PNat.val hrel
      rw [PNat.add_coe] at hadd_coe
      simpa only [varIdx_irrel] using hadd_coe
    | succ i j =>
      rw [compileOneSkolemEq_eq (idx := ⟨idx, hidx⟩) hSidx,
        realize_compileSkolemEqItem_succ] at hrel
      have hvi := SkolemEq.mem_allVars_iff.mpr (Or.inr (Or.inr ⟨i, j, heq, Or.inl rfl⟩))
      have hvj := SkolemEq.mem_allVars_iff.mpr (Or.inr (Or.inr ⟨i, j, heq, Or.inr rfl⟩))
      rw [SkolemEq.eval_succ, hx_mem hvi, hx_mem hvj]
      have hsucc_coe := congrArg PNat.val hrel
      rw [PNat.add_coe, PNat.one_coe] at hsucc_coe
      simpa only [varIdx_irrel] using hsucc_coe
  · rintro ⟨x, hx⟩
    let env := skolemCompiledEnv S x hx
    refine ⟨env, fun eq heq ↦ ?_⟩
    rcases List.mem_append.mp heq with hleft | hright
    · obtain ⟨idx, _, hmem⟩ := (mem_compileEqsGo_iff S S.length (le_refl _) eq).mp hleft
      cases hSidx : S[idx] with
      | mul i j k =>
        rw [compileOneSkolemEq_eq (idx := idx) hSidx] at hmem
        have hlt := SkolemEq.lt_varBound_of_mul (hSidx ▸ List.getElem_mem idx.isLt)
        let aIdx : Fin 3 → Fin (compiledSkolemArity S) :=
          ![varIdx S j hlt.2.1, varIdx S k hlt.2.2, varIdx S i hlt.1]
        have ha : env ∘ aIdx =
            ![toPNatGtOne (x j), toPNatGtOne (x k), toPNatGtOne (x i)] := by
          ext r; fin_cases r <;> simp [aIdx, env, skolemCompiledEnv_varIdx]
        have hmul_eval : (x i).1 = (x j).1 * (x k).1 := by
          simpa [SkolemEq.eval_mul] using hx (.mul i j k) (hSidx ▸ List.getElem_mem idx.isLt)
        have hw : env ∘ witIdx S idx = Classical.choose (exists_mulWitness x hmul_eval) := by
          ext r
          change skolemCompiledEnv S x hx (witIdx S idx r) = _
          rw [skolemCompiledEnv_witIdx]
          generalize List.getElem_mem idx.isLt = hm
          have hcongr : ∀ (e : SkolemEq) (he : e ∈ S), e = .mul i j k →
              mulWitnessItem x hx e he r =
                Classical.choose (exists_mulWitness x hmul_eval) r := by
            rintro _ _ rfl; rfl
          exact hcongr S[idx] hm hSidx
        have hall := (mulGraphEqList_relabel_iff aIdx (witIdx S idx) env).mpr (by
          rw [ha, hw]
          exact Classical.choose_spec (exists_mulWitness x hmul_eval))
        dsimp only [compileSkolemEqItem] at hmem
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
        exact hall p hp
      | add i j k =>
        rw [compileOneSkolemEq_eq (idx := idx) hSidx] at hmem
        simp only [compileSkolemEqItem, List.mem_singleton] at hmem
        subst hmem
        simp only [realize_pcVar, realize_pcAdd, Sum.elim_inr, env, skolemCompiledEnv_varIdx]
        have hadd := hx _ (hSidx ▸ List.getElem_mem idx.isLt)
        simp only [SkolemEq.eval_add] at hadd
        exact PNat.eq (by simpa [PNat.add_coe] using hadd)
      | succ i j =>
        rw [compileOneSkolemEq_eq (idx := idx) hSidx] at hmem
        simp only [compileSkolemEqItem, List.mem_singleton] at hmem
        subst hmem
        simp only [realize_pcVar, realize_pcAdd, realize_pcOne, Sum.elim_inr, env,
          skolemCompiledEnv_varIdx]
        have hsucc := hx _ (hSidx ▸ List.getElem_mem idx.isLt)
        simp only [SkolemEq.eval_succ] at hsucc
        exact PNat.eq (by simpa [PNat.add_coe, PNat.one_coe] using hsucc)
    · obtain ⟨v, hv, _, rfl⟩ := (mem_compileVarGtOneGo_iff S (SkolemEq.allVars S) _ eq).mp hright
      simp only [realize_pcAdd, realize_pcOne, realize_pcVar, Sum.elim_inr, env,
        skolemCompiledEnv_gtOneIdx, skolemCompiledEnv_varIdx]
      have hvgt := (x v).2
      exact PNat.eq (by simp only [PNat.add_coe, PNat.one_coe, coe_predPNatGtOne,
        coe_toPNatGtOne]; omega)

/-! ### 2. Primitive-Recursive Gödel Coding of Compiled Power-Circuit Systems -/

private def pcOneCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (L := powerCircuitLang) (n := 0) PowerCircuitNullary.one)
    (Encodable.encode ([] : List ℕ))

private def pcAddCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (L := powerCircuitLang) (n := 2) PowerCircuitBinary.add)
    (Encodable.encode [c₁, c₂])

private lemma encodeTerm_pcVar {n : ℕ} (i : Fin n) :
    encodeTerm (pcVar i) = varCode (2 * i.val + 1) := by
  rw [pcVar_def]
  change encodeTerm (Term.var (Sum.inr i)) = _
  rw [encodeTerm_var]; rfl

private lemma encodeTerm_pcOne {n : ℕ} :
    encodeTerm (pcOne : powerCircuitLang.Term (Empty ⊕ Fin n)) = pcOneCode := by
  have hofFn0 (f : Fin 0 → ℕ) : List.ofFn f = [] := rfl
  rw [pcOne_def, encodeTerm_func, hofFn0, pcOneCode]

private lemma encodeTerm_pcAdd {n : ℕ} (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin n)) :
    encodeTerm (pcAdd t₁ t₂) = pcAddCode (encodeTerm t₁) (encodeTerm t₂) := by
  have hofFn2 (f : Fin 2 → ℕ) : List.ofFn f = [f 0, f 1] := rfl
  rw [pcAdd_def, encodeTerm_func, hofFn2, pcAddCode]; rfl

private def substMulTermCode
    (t : powerCircuitLang.Term (Empty ⊕ Fin (3 + mulGraphWitnessArity)))
    (a0 a1 a2 wBase : ℕ) : ℕ :=
  match t with
  | .var (.inl e) => e.elim
  | .var (.inr j) =>
    let idx :=
      if j.val = 0 then a0
      else if j.val = 1 then a1
      else if j.val = 2 then a2
      else wBase + (j.val - 3)
    varCode (2 * idx + 1)
  | .func (l := n) f ts =>
    funcCode n (ComputableLanguage.encodeFunc f)
      (Encodable.encode (List.ofFn fun i ↦ substMulTermCode (ts i) a0 a1 a2 wBase))

private lemma substMulTermCode_eq_encodeTerm {N : ℕ} (aIdx : Fin 3 → Fin N)
    (wBase : ℕ) (wIdx : Fin mulGraphWitnessArity → Fin N)
    (hwIdx : ∀ r : Fin mulGraphWitnessArity, (wIdx r).val = wBase + r.val)
    (t : powerCircuitLang.Term (Empty ⊕ Fin (3 + mulGraphWitnessArity))) :
    encodeTerm (t.relabel (Sum.map id (Fin.addCases aIdx wIdx))) =
      substMulTermCode t (aIdx 0).val (aIdx 1).val (aIdx 2).val wBase := by
  induction t with
  | var v =>
    rcases v with e | j
    · exact e.elim
    · have henc (k : Fin N) :
          Encodable.encode (Sum.inr k : Empty ⊕ Fin N) = 2 * k.val + 1 := rfl
      refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) j
      · fin_cases r <;> simp [Term.relabel, encodeTerm_var, henc, substMulTermCode]
      · simp only [Term.relabel, Sum.map_inr, Fin.addCases_right, encodeTerm_var, henc,
          substMulTermCode]
        have hval : (Fin.natAdd 3 s).val = 3 + s.val := rfl
        rw [hval]
        split_ifs <;> try omega
        simp [hwIdx s]
  | @func n f ts ih =>
    simp only [Term.relabel, encodeTerm_func, substMulTermCode]
    congr 2
    exact List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.getElem_ofFn]
      exact ih ⟨i, by simpa using hi⟩

private lemma primrec_substMulTermCode
    (t : powerCircuitLang.Term (Empty ⊕ Fin (3 + mulGraphWitnessArity))) :
    Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ substMulTermCode t q.1.1 q.1.2 q.2.1 q.2.2 := by
  induction t with
  | var v =>
    rcases v with e | j
    · exact e.elim
    · have hj : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
          if j.val = 0 then q.1.1 else if j.val = 1 then q.1.2
          else if j.val = 2 then q.2.1 else q.2.2 + (j.val - 3) := by
        split_ifs
        · exact Primrec.fst.comp Primrec.fst
        · exact Primrec.snd.comp Primrec.fst
        · exact Primrec.fst.comp Primrec.snd
        · exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (j.val - 3))
      exact primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hj))
  | @func n f ts ih =>
    exact primrec_funcCode.comp
      ((Primrec.const (n, ComputableLanguage.encodeFunc f)).pair
        (Primrec.encode.comp (Primrec.list_ofFn ih)))

private def compileEqAtCode (B idx : ℕ) : SkolemEq → List (ℕ × ℕ)
  | .mul i j k =>
    mulGraphEqList.map fun p ↦
      (substMulTermCode p.1 j k i (B + mulGraphWitnessArity * idx),
        substMulTermCode p.2 j k i (B + mulGraphWitnessArity * idx))
  | .add i j k => [(varCode (2 * i + 1), pcAddCode (varCode (2 * j + 1)) (varCode (2 * k + 1)))]
  | .succ i j => [(varCode (2 * i + 1), pcAddCode (varCode (2 * j + 1)) pcOneCode)]

private def compileSkolemCodes (S : List SkolemEq) : List (ℕ × ℕ) :=
  ((List.range S.length).flatMap fun idx ↦
      compileEqAtCode (SkolemEq.varBound S) idx (S.getD idx (.succ 0 0))) ++
    (SkolemEq.allVars S).flatMap fun v ↦
      if v ∈ SkolemEq.mulVars S then []
      else
        [(pcAddCode pcOneCode
            (varCode (2 * (SkolemEq.varBound S + mulGraphWitnessArity * S.length + v) + 1)),
          varCode (2 * v + 1))]

private lemma map_compileOneSkolemEq_eq (S : List SkolemEq) (idx : Fin S.length) :
    (compileOneSkolemEq S idx).map (fun p ↦ (encodeTerm p.1, encodeTerm p.2)) =
      compileEqAtCode (SkolemEq.varBound S) idx.val S[idx] := by
  cases h : S[idx] with
  | mul i j k =>
    rw [compileOneSkolemEq_eq (idx := idx) h]
    dsimp only [compileSkolemEqItem, compileEqAtCode]
    rw [List.map_map]
    refine List.map_congr_left fun p _ ↦ ?_
    have h1 := substMulTermCode_eq_encodeTerm
      ![varIdx S j (SkolemEq.lt_varBound_of_mul (h ▸ List.getElem_mem idx.isLt)).2.1,
        varIdx S k (SkolemEq.lt_varBound_of_mul (h ▸ List.getElem_mem idx.isLt)).2.2,
        varIdx S i (SkolemEq.lt_varBound_of_mul (h ▸ List.getElem_mem idx.isLt)).1]
      (SkolemEq.varBound S + mulGraphWitnessArity * idx.val) (witIdx S idx)
      (fun _ ↦ rfl) p.1
    have h2 := substMulTermCode_eq_encodeTerm
      ![varIdx S j (SkolemEq.lt_varBound_of_mul (h ▸ List.getElem_mem idx.isLt)).2.1,
        varIdx S k (SkolemEq.lt_varBound_of_mul (h ▸ List.getElem_mem idx.isLt)).2.2,
        varIdx S i (SkolemEq.lt_varBound_of_mul (h ▸ List.getElem_mem idx.isLt)).1]
      (SkolemEq.varBound S + mulGraphWitnessArity * idx.val) (witIdx S idx)
      (fun _ ↦ rfl) p.2
    exact Prod.ext h1 h2
  | add i j k =>
    rw [compileOneSkolemEq_eq (idx := idx) h]
    simp only [compileSkolemEqItem, compileEqAtCode, List.map_cons, List.map_nil,
      encodeTerm_pcVar, encodeTerm_pcAdd]
    rfl
  | succ i j =>
    rw [compileOneSkolemEq_eq (idx := idx) h]
    simp only [compileSkolemEqItem, compileEqAtCode, List.map_cons, List.map_nil,
      encodeTerm_pcVar, encodeTerm_pcOne, encodeTerm_pcAdd]
    rfl

private lemma map_compileEqsGo_eq (S : List SkolemEq) :
    ∀ n ≤ S.length,
      (compileEqsGo S n).map (fun p ↦ (encodeTerm p.1, encodeTerm p.2)) =
        (List.range n).flatMap fun idx ↦
          compileEqAtCode (SkolemEq.varBound S) idx (S.getD idx (.succ 0 0))
  | 0, _ => by simp [compileEqsGo]
  | n + 1, hn => by
    rw [compileEqsGo]
    split_ifs with hlt
    · rw [List.map_append, map_compileEqsGo_eq S n (Nat.le_of_succ_le hn), List.range_succ,
        List.flatMap_append, List.flatMap_singleton, map_compileOneSkolemEq_eq S ⟨n, hn⟩]
      have hget : S.getD n (.succ 0 0) = S[n] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
      rw [hget]
      rfl
    · omega

private lemma map_compileVarGtOneGo_eq (S : List SkolemEq) :
    ∀ (L : List ℕ) (hL : ∀ v ∈ L, v ∈ SkolemEq.allVars S),
      (compileVarGtOneGo S L hL).map (fun p ↦ (encodeTerm p.1, encodeTerm p.2)) =
        L.flatMap fun v ↦
          if v ∈ SkolemEq.mulVars S then []
          else
            [(pcAddCode pcOneCode
                (varCode (2 * (SkolemEq.varBound S + mulGraphWitnessArity * S.length + v) + 1)),
              varCode (2 * v + 1))]
  | [], _ => by simp [compileVarGtOneGo]
  | v :: tl, hL => by
    dsimp only [compileVarGtOneGo]
    rw [List.flatMap_cons]
    split_ifs with hmul
    · rw [map_compileVarGtOneGo_eq S tl _]; simp
    · rw [List.map_cons, map_compileVarGtOneGo_eq S tl _, List.cons_append]
      congr 1
      simp only [encodeTerm_pcAdd, encodeTerm_pcOne, encodeTerm_pcVar]
      rfl

private lemma map_encodeTerm_compileSkolemSystem (S : List SkolemEq) :
    (compileSkolemSystem S).map (fun p ↦ (encodeTerm p.1, encodeTerm p.2)) =
      compileSkolemCodes S := by
  dsimp only [compileSkolemSystem]
  rw [List.map_append, map_compileEqsGo_eq S S.length (le_refl _),
    map_compileVarGtOneGo_eq S (SkolemEq.allVars S) _, compileSkolemCodes]

private lemma primrec_compileEqAtCode :
    Primrec fun q : (ℕ × ℕ) × SkolemEq ↦ compileEqAtCode q.1.1 q.1.2 q.2 := by
  have haddCode : Primrec₂ pcAddCode :=
    (primrec_funcCode.comp ((Primrec.const (2, ComputableLanguage.encodeFunc
        (L := powerCircuitLang) (n := 2) PowerCircuitBinary.add)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))))))).to₂
  have hvar (f : ((ℕ × ℕ) × SkolemEq) × (ℕ × ℕ × ℕ) → ℕ) (hf : Primrec f) :
      Primrec fun p ↦ varCode (2 * f p + 1) :=
    primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
  have hmulList : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ mulGraphEqList.map fun p ↦
      (substMulTermCode p.1 q.1.1 q.1.2 q.2.1 q.2.2,
        substMulTermCode p.2 q.1.1 q.1.2 q.2.1 q.2.2) := by
    induction mulGraphEqList with
    | nil => exact Primrec.const ([] : List (ℕ × ℕ))
    | cons p tl ih =>
      exact Primrec.list_cons.comp
        (Primrec.pair (primrec_substMulTermCode p.1) (primrec_substMulTermCode p.2)) ih
  have hB : Primrec fun p : ((ℕ × ℕ) × SkolemEq) × (ℕ × ℕ × ℕ) ↦ p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hidx : Primrec fun p : ((ℕ × ℕ) × SkolemEq) × (ℕ × ℕ × ℕ) ↦ p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec fun p : ((ℕ × ℕ) × SkolemEq) × (ℕ × ℕ × ℕ) ↦ p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hj : Primrec fun p : ((ℕ × ℕ) × SkolemEq) × (ℕ × ℕ × ℕ) ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun p : ((ℕ × ℕ) × SkolemEq) × (ℕ × ℕ × ℕ) ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hfm : Primrec₂ fun (q : (ℕ × ℕ) × SkolemEq) (t : ℕ × ℕ × ℕ) ↦
      mulGraphEqList.map fun p ↦
        (substMulTermCode p.1 t.2.1 t.2.2 t.1 (q.1.1 + mulGraphWitnessArity * q.1.2),
          substMulTermCode p.2 t.2.1 t.2.2 t.1 (q.1.1 + mulGraphWitnessArity * q.1.2)) :=
    (hmulList.comp ((hj.pair hk).pair
      (hi.pair (Primrec.nat_add.comp hB
        (Primrec.nat_mul.comp (Primrec.const mulGraphWitnessArity) hidx))))).to₂
  have hfa : Primrec₂ fun (_ : (ℕ × ℕ) × SkolemEq) (t : ℕ × ℕ × ℕ) ↦
      [(varCode (2 * t.1 + 1), pcAddCode (varCode (2 * t.2.1 + 1)) (varCode (2 * t.2.2 + 1)))] :=
    (Primrec.list_cons.comp
      (Primrec.pair (hvar _ hi) (haddCode.comp (hvar _ hj) (hvar _ hk)))
      (Primrec.const ([] : List (ℕ × ℕ)))).to₂
  have hfs : Primrec₂ fun (_ : (ℕ × ℕ) × SkolemEq) (t : ℕ × ℕ) ↦
      [(varCode (2 * t.1 + 1), pcAddCode (varCode (2 * t.2 + 1)) pcOneCode)] :=
    (Primrec.list_cons.comp
      (Primrec.pair
        (primrec_varCode.comp (Primrec.succ.comp
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))))
        (haddCode.comp
          (primrec_varCode.comp (Primrec.succ.comp
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))))
          (Primrec.const pcOneCode)))
      (Primrec.const ([] : List (ℕ × ℕ)))).to₂
  refine (SkolemEq.primrec_casesOn Primrec.snd hfm hfa hfs).of_eq fun q ↦ ?_
  cases h : q.2 <;> simp [compileEqAtCode]

private lemma primrec_compileSkolemCodes : Primrec compileSkolemCodes := by
  have haddCode : Primrec₂ pcAddCode :=
    (primrec_funcCode.comp ((Primrec.const (2, ComputableLanguage.encodeFunc
        (L := powerCircuitLang) (n := 2) PowerCircuitBinary.add)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))))))).to₂
  have hget := (Primrec.list_getD (SkolemEq.succ 0 0)).comp Primrec.fst Primrec.snd
  have hEqs : Primrec fun S : List SkolemEq ↦ (List.range S.length).flatMap fun idx ↦
      compileEqAtCode (SkolemEq.varBound S) idx (S.getD idx (.succ 0 0)) :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
      (primrec_compileEqAtCode.comp
        (((SkolemEq.primrec_varBound.comp Primrec.fst).pair Primrec.snd).pair hget)).to₂
  have hmemPred : PrimrecPred fun p : List SkolemEq × ℕ ↦ p.2 ∈ SkolemEq.mulVars p.1 := by
    have hrel : PrimrecRel (fun (L : List ℕ) (v : ℕ) ↦ v ∈ L) :=
      (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun L v ↦ by simp
    exact hrel.comp (SkolemEq.primrec_mulVars.comp Primrec.fst) Primrec.snd
  have hzIdx : Primrec fun p : List SkolemEq × ℕ ↦
      SkolemEq.varBound p.1 + mulGraphWitnessArity * p.1.length + p.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (SkolemEq.primrec_varBound.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const mulGraphWitnessArity)
          (Primrec.list_length.comp Primrec.fst)))
      Primrec.snd
  have hvar (f : List SkolemEq × ℕ → ℕ) (hf : Primrec f) :
      Primrec fun p ↦ varCode (2 * f p + 1) :=
    primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
  have hGtOne : Primrec fun S : List SkolemEq ↦ (SkolemEq.allVars S).flatMap fun v ↦
      if v ∈ SkolemEq.mulVars S then []
      else
        [(pcAddCode pcOneCode
            (varCode (2 * (SkolemEq.varBound S + mulGraphWitnessArity * S.length + v) + 1)),
          varCode (2 * v + 1))] :=
    Primrec.list_flatMap SkolemEq.primrec_allVars
      (Primrec.ite hmemPred (Primrec.const ([] : List (ℕ × ℕ)))
        (Primrec.list_cons.comp
          (Primrec.pair (haddCode.comp (Primrec.const pcOneCode) (hvar _ hzIdx))
            (hvar _ Primrec.snd))
          (Primrec.const ([] : List (ℕ × ℕ))))).to₂
  exact Primrec.list_append.comp hEqs hGtOne

/-- Gödel code of the compiled pure-equational `powerCircuitLang` system
`(compiledSkolemArity S, compileSkolemSystem S)`. -/
def encodeCompiledSkolemSystem (S : List SkolemEq) : ℕ :=
  Encodable.encode (compiledSkolemArity S, compileSkolemCodes S)

/-- Characterization of `encodeCompiledSkolemSystem` as the Gödel code of the compiled system
`compileSkolemSystem S`. -/
theorem encodeCompiledSkolemSystem_eq (S : List SkolemEq) :
    encodeCompiledSkolemSystem S =
      Encodable.encode (compiledSkolemArity S,
        (compileSkolemSystem S).map fun p ↦ (encodeTerm p.1, encodeTerm p.2)) := by
  rw [encodeCompiledSkolemSystem, map_encodeTerm_compileSkolemSystem]

/-- `encodeCompiledSkolemSystem` is primitive recursive. -/
theorem primrec_encodeCompiledSkolemSystem : Primrec encodeCompiledSkolemSystem :=
  Primrec.encode.comp (primrec_compiledSkolemArity.pair primrec_compileSkolemCodes)

/-- `encodeCompiledSkolemSystem` is computable. -/
theorem computable_encodeCompiledSkolemSystem : Computable encodeCompiledSkolemSystem :=
  primrec_encodeCompiledSkolemSystem.to_comp

/-- Exact correctness of the encoded reduction: `encodeCompiledSkolemSystem S` belongs to
`powerCircuitLang.eqDiophantineSystemCodes ℕ+` iff `S` is solvable over `{m : ℕ // 1 < m}`. -/
theorem eqDiophantineSystemCodes_encodeCompiledSkolemSystem_iff (S : List SkolemEq) :
    powerCircuitLang.eqDiophantineSystemCodes ℕ+ (encodeCompiledSkolemSystem S) ↔
      SkolemEq.IsSystemGtOneSolvable S := by
  rw [encodeCompiledSkolemSystem_eq, eqDiophantineSystemCodes_encode_iff,
    isEqSolvable_compileSkolemSystem_iff]

/-! ### 3. Main Undecidability Theorem, Non-Automaticity Corollaries, and Witnesses -/

/-- **Undecidability of the pure-equational Diophantine problem over $\tilde{N}$**:
`powerCircuitLang.IsDecidableEqDiophantine ℕ+` is false. -/
theorem not_isDecidableEqDiophantine_powerCircuit :
    ¬ powerCircuitLang.IsDecidableEqDiophantine ℕ+ := by
  intro h
  rw [isDecidableEqDiophantine_iff] at h
  exact SkolemEq.not_computablePred_isSystemGtOneSolvable
    (ComputablePred.computable_of_manyOneReducible
      ⟨encodeCompiledSkolemSystem, computable_encodeCompiledSkolemSystem,
        fun S ↦ (eqDiophantineSystemCodes_encodeCompiledSkolemSystem_iff S).symm⟩ h)

/-- **Main Theorem (Undecidability of the Diophantine problem over $\tilde{N}$)**: the Diophantine
problem over $\tilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$ is
undecidable. -/
theorem not_isDecidableDiophantine_powerCircuit :
    ¬ powerCircuitLang.IsDecidableDiophantine ℕ+ :=
  fun h ↦ not_isDecidableEqDiophantine_powerCircuit
    (isDecidableDiophantine_powerCircuit_iff_eq.mp h)

/-- The complete first-order theory of $\tilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le,
1 \rangle$ is undecidable. -/
theorem isUndecidable_completeTheory_powerCircuit :
    (powerCircuitLang.completeTheory ℕ+).IsUndecidable :=
  isUndecidable_completeTheory_of_not_isDecidableDiophantine
    not_isDecidableDiophantine_powerCircuit

/-- **Non-automaticity of $\tilde{N}$**: by undecidability of the Diophantine problem (and complete
first-order theory) over $\tilde{N}$ together with the Khoussainov--Nerode theorem,
$\tilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$ is not an automatic
structure. -/
theorem not_isAutomaticStructure_powerCircuit :
    ¬ powerCircuitLang.IsAutomaticStructure ℕ+ :=
  not_isAutomaticStructure_of_isUndecidable_completeTheory
    isUndecidable_completeTheory_powerCircuit

/-- $\tilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$ is not an injective
automatic structure. -/
theorem not_isInjectiveAutomaticStructure_powerCircuit :
    ¬ powerCircuitLang.IsInjectiveAutomaticStructure ℕ+ :=
  not_isInjectiveAutomaticStructure_of_not_isDecidableDiophantine
    not_isDecidableDiophantine_powerCircuit

/-- Concrete non-vacuity witness: the compiled pure-equational system for `[.add 1 0 0, .mul 1 0
0]` admits a solution in `ℕ+` (`x_0 = 2`, `x_1 = 4`). -/
theorem exists_solvable_compiledSkolemSystem :
    ∃ (S : List SkolemEq) (env : Fin (compiledSkolemArity S) → ℕ+),
      ∀ eq ∈ compileSkolemSystem S,
        eq.1.realize (Sum.elim Empty.elim env) = eq.2.realize (Sum.elim Empty.elim env) := by
  obtain ⟨S, hS⟩ := SkolemEq.exists_isSystemGtOneSolvable
  exact ⟨S, (isEqSolvable_compileSkolemSystem_iff S).mpr hS⟩

/-- Concrete non-tautology witness: the compiled pure-equational system for `[.succ 0 0]` admits no
solution in `ℕ+`. -/
theorem exists_unsolvable_compiledSkolemSystem :
    ∃ S : List SkolemEq, ¬ ∃ env : Fin (compiledSkolemArity S) → ℕ+,
      ∀ eq ∈ compileSkolemSystem S,
        eq.1.realize (Sum.elim Empty.elim env) = eq.2.realize (Sum.elim Empty.elim env) := by
  obtain ⟨S, hS⟩ := SkolemEq.exists_not_isSystemGtOneSolvable
  exact ⟨S, fun h ↦ hS ((isEqSolvable_compileSkolemSystem_iff S).mp h)⟩

end Papers.arxiv_2601_00835

end
