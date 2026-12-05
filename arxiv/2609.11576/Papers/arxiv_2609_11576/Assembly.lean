module

public import Papers.arxiv_2609_11576.FormulaReduction
public import Papers.arxiv_2609_11576.UpperBound
public import Papers.arxiv_2609_11576.UniversalTM
public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Computability.Reduce

import Mathlib.Tactic.FinCases
import Papers.arxiv_2609_11576.RealizationToTorus
import Papers.arxiv_2609_11576.TorusToRealization
import TauCeti.Computability.RE

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# `Π⁰₁`-Completeness and Undecidability of Medvedev Logic (`thm:main`, `cor:nore`)

Combines the computable universal reduction `codeToFinWang`, the formula
reduction `finWangToAlphaNat` (`\eqref{eq:old-5-6}`), and the bounded frame countermodel search
to establish that Medvedev logic `ML` is `Π⁰₁`-complete under computable
many-one reductions, undecidable, not recursively enumerable, and admits no
recursively enumerable sound and complete proof calculus in Section 6 of Pawel Pawlowski,
*Medvedev Logic is Not Decidable. It is
$\Pi^0_1$-complete. Who Would Have Guessed?* (`arXiv:2609.11576v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_11576.codeToAlphaNat`, `primrec_codeToAlphaNat`,
  `computable_codeToAlphaNat`: computable many-one reduction from `Nat.Partrec.Code × ℕ` to
  `IntFormula ℕ`.
- `Papers.arxiv_2609_11576.pairedHaltingSet_iff_not_mem_mlLogic`,
  `Papers.arxiv_2609_11576.not_pairedHaltingSet_iff_mem_mlLogic`: halting and nonhalting
  equivalences (`\eqref{eq:old-5-8}`).
- `Papers.arxiv_2609_11576.IsPiOneHard`, `Papers.arxiv_2609_11576.IsPiOneComplete`,
  `Papers.arxiv_2609_11576.rePred_isManyOneComplete_not_mem_mlLogic`,
  `Papers.arxiv_2609_11576.isPiOneComplete_mlLogic`,
  `Papers.arxiv_2609_11576.isPiOneComplete_mlLogic_nat`: `Π⁰₁`-completeness of Medvedev logic.
- `Papers.arxiv_2609_11576.not_computablePred_mlLogic`,
  `Papers.arxiv_2609_11576.not_rePred_mlLogic`,
  `Papers.arxiv_2609_11576.not_computablePred_and_not_rePred_mlLogic_nat`,
  `Papers.arxiv_2609_11576.no_re_sound_complete_calculus_mlLogic`,
  `Papers.arxiv_2609_11576.no_computable_proof_checker_mlLogic`: undecidability and absence of
  any recursively enumerable sound and complete proof calculus.
- `Papers.arxiv_2609_11576.witness_tiling_finWang_not_mem_mlLogic`,
  `Papers.arxiv_2609_11576.witness_nontiling_finWang_mem_mlLogic`,
  `Papers.arxiv_2609_11576.witness_mlLogic_kpAxiom_and_em`,
  `Papers.arxiv_2609_11576.witness_codeToAlphaNat_halting_and_diverging`: explicit non-vacuity
  witnesses.

## Source correspondence

- `The_one.tex`:
  `codeToAlphaNat`, `IsPiOneHard`, `IsPiOneComplete`.
- `The_one.tex`:
  `pairedHaltingSet_iff_not_mem_mlLogic`, `not_pairedHaltingSet_iff_mem_mlLogic`,
  `rePred_isManyOneComplete_not_mem_mlLogic`, `isPiOneComplete_mlLogic`,
  `isPiOneComplete_mlLogic_nat`.
- `The_one.tex`:
  `not_computablePred_mlLogic`, `not_rePred_mlLogic`,
  `not_computablePred_and_not_rePred_mlLogic_nat`,
  `no_re_sound_complete_calculus_mlLogic`, `no_computable_proof_checker_mlLogic`.
-/

public section

namespace Papers.arxiv_2609_11576

open TauCeti.ArithmeticalHierarchy

universe u

/-! ### 1. Main Completeness Theorem (`thm:main`) -/

section MainTheorem

/-- Computable many-one reduction from `Nat.Partrec.Code × ℕ` into `IntFormula ℕ`. -/
noncomputable def codeToAlphaNat (q : Nat.Partrec.Code × ℕ) : IntFormula ℕ :=
  finWangToAlphaNat (codeToFinWang q)

/-- Definitional unfolding of `codeToAlphaNat`. -/
lemma codeToAlphaNat_def (q : Nat.Partrec.Code × ℕ) :
    codeToAlphaNat q = finWangToAlphaNat (codeToFinWang q) := by rfl

/-- `codeToAlphaNat` is primitive recursive. -/
theorem primrec_codeToAlphaNat : Primrec codeToAlphaNat :=
  (primrec_finWangToAlphaNat.comp primrec_codeToFinWang).of_eq fun _ ↦ rfl

/-- `codeToAlphaNat` is computable. -/
theorem computable_codeToAlphaNat : Computable codeToAlphaNat :=
  primrec_codeToAlphaNat.to_comp

/-- Halting equivalence (`\eqref{eq:old-5-8}` complemented): `(c, x)` halts iff
`codeToAlphaNat (c, x) ∉ mlLogic`. -/
theorem pairedHaltingSet_iff_not_mem_mlLogic (q : Nat.Partrec.Code × ℕ) :
    q ∈ Nat.Partrec.Code.pairedHaltingSet ↔ codeToAlphaNat q ∉ mlLogic := by
  rw [Nat.Partrec.Code.mem_pairedHaltingSet, codeToAlphaNat_def]
  exact (tilesTorus_codeToFinWang_iff q).trans
    (tilesTorus_finWang_iff_not_mem_mlLogic (codeToFinWang q))

/-- Nonhalting equivalence (`\eqref{eq:old-5-8}`): `(c, x)` diverges iff
`codeToAlphaNat (c, x) ∈ mlLogic`. -/
theorem not_pairedHaltingSet_iff_mem_mlLogic (q : Nat.Partrec.Code × ℕ) :
    q ∉ Nat.Partrec.Code.pairedHaltingSet ↔ codeToAlphaNat q ∈ mlLogic :=
  (pairedHaltingSet_iff_not_mem_mlLogic q).not_left

/-- A predicate `q : β → Prop` on a primitive-codable type `β` is **`Π⁰₁`-hard** under computable
many-one reductions if every `Π⁰₁` predicate on `ℕ` reduces many-one to `q`. -/
def IsPiOneHard {β : Type u} [Primcodable β] (q : β → Prop) : Prop :=
  ∀ p : ℕ → Prop, IsPi ∅ 1 p → p ≤₀ q

/-- Definitional unfolding of `IsPiOneHard`. -/
lemma isPiOneHard_def {β : Type u} [Primcodable β] (q : β → Prop) :
    IsPiOneHard q = ∀ p : ℕ → Prop, IsPi ∅ 1 p → p ≤₀ q := by rfl

/-- Characterization of `IsPiOneHard`. -/
@[simp, grind =]
lemma isPiOneHard_iff {β : Type u} [Primcodable β] {q : β → Prop} :
    IsPiOneHard q ↔ ∀ p : ℕ → Prop, IsPi ∅ 1 p → p ≤₀ q := by rfl

/-- A predicate `q : β → Prop` is **`Π⁰₁`-complete** under computable many-one reductions if `q`
belongs to `Π⁰₁` and is `Π⁰₁`-hard. -/
def IsPiOneComplete {β : Type u} [Primcodable β] (q : β → Prop) : Prop :=
  IsPi ∅ 1 q ∧ IsPiOneHard q

/-- Definitional unfolding of `IsPiOneComplete`. -/
lemma isPiOneComplete_def {β : Type u} [Primcodable β] (q : β → Prop) :
    IsPiOneComplete q = (IsPi ∅ 1 q ∧ IsPiOneHard q) := by rfl

/-- Characterization of `IsPiOneComplete`. -/
@[simp, grind =]
lemma isPiOneComplete_iff {β : Type u} [Primcodable β] {q : β → Prop} :
    IsPiOneComplete q ↔ IsPi ∅ 1 q ∧ IsPiOneHard q := by rfl

/-- The complement of Medvedev logic is recursively enumerable and many-one complete. -/
theorem rePred_isManyOneComplete_not_mem_mlLogic :
    REPred.IsManyOneComplete (fun φ : IntFormula ℕ ↦ φ ∉ mlLogic) := by
  refine REPred.isManyOneComplete_iff.mpr ⟨rePred_not_mem_mlLogic, fun p hp ↦ ?_⟩
  have h1 : p ≤₀ (· ∈ Nat.Partrec.Code.pairedHaltingSet) :=
    Nat.Partrec.Code.isOneOneComplete_pairedHaltingSet.isManyOneComplete.manyOneReducible hp
  have h2 : (· ∈ Nat.Partrec.Code.pairedHaltingSet) ≤₀ (fun φ : IntFormula ℕ ↦ φ ∉ mlLogic) :=
    ⟨codeToAlphaNat, computable_codeToAlphaNat, pairedHaltingSet_iff_not_mem_mlLogic⟩
  exact h1.trans h2

/-- Equivalence between `Π⁰₁`-completeness of `q` and c.e. many-one completeness of `¬ q`. -/
theorem isPiOneComplete_iff_compl_isManyOneComplete {β : Type*} [Primcodable β] (q : β → Prop) :
    IsPiOneComplete q ↔ REPred.IsManyOneComplete (fun b ↦ ¬ q b) := by
  rw [isPiOneComplete_iff, isPiOneHard_iff, REPred.isManyOneComplete_iff, ← isSigma_not_iff,
    isSigma_one_empty_iff_rePred]
  refine and_congr Iff.rfl ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hpi : IsPi ∅ 1 (fun n : ℕ ↦ ¬ p n) :=
      isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr hp)
    have hnn : p ≤₀ (fun n : ℕ ↦ ¬ ¬ p n) := ⟨id, Computable.id, fun _ ↦ not_not.symm⟩
    exact hnn.trans (h (fun n ↦ ¬ p n) hpi).compl
  · have hre : REPred (fun n : ℕ ↦ ¬ p n) :=
      isSigma_one_empty_iff_rePred.mp (isSigma_not_iff.mpr hp)
    exact manyOneReducible_compl_iff.mp (h (fun n ↦ ¬ p n) hre)

/-- **Universe-polymorphic lifting of `Π⁰₁`-hardness**: every `Π⁰₁` predicate `p : α → Prop`
on any primitive-codable type `α` reduces many-one to any `Π⁰₁`-hard predicate `q`. -/
theorem IsPiOneHard.manyOneReducible {α : Type*} {β : Type u} [Primcodable α] [Primcodable β]
    {q : β → Prop} (hq : IsPiOneHard q) {p : α → Prop} (hp : IsPi ∅ 1 p) : p ≤₀ q := by
  have hre : REPred (fun a : α ↦ ¬ p a) :=
    isSigma_one_empty_iff_rePred.mp (isSigma_not_iff.mpr hp)
  have hreNat : REPred (fun n : ℕ ↦ ∃ a : α, Encodable.decode (α := α) n = some a ∧ ¬ p a) := by
    have hf : Partrec fun n : ℕ ↦
        (Encodable.decode (α := α) n : Part α).bind fun a ↦
          Part.assert (¬ p a) fun _ ↦ Part.some () :=
      Computable.decode.ofOption.bind (hre.comp Computable.snd).to₂
    refine hf.dom_re.of_eq fun n ↦ ?_
    cases Encodable.decode (α := α) n <;> simp [Part.assert]
  have hpiNat : IsPi ∅ 1 (fun n : ℕ ↦ ¬ ∃ a : α, Encodable.decode (α := α) n = some a ∧ ¬ p a) :=
    isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr hreNat)
  have hred : p ≤₀ (fun n : ℕ ↦ ¬ ∃ a : α, Encodable.decode (α := α) n = some a ∧ ¬ p a) :=
    ⟨Encodable.encode, Computable.encode, fun a ↦ by simp⟩
  exact hred.trans (hq _ hpiNat)

/-- **Main Theorem (`thm:main`)**: Medvedev logic `mlLogic` is `Π⁰₁`-complete under computable
many-one reductions. -/
theorem isPiOneComplete_mlLogic : IsPiOneComplete (· ∈ mlLogic) :=
  (isPiOneComplete_iff_compl_isManyOneComplete (· ∈ mlLogic)).mpr
    rePred_isManyOneComplete_not_mem_mlLogic

/-- Explicit numerical Gödel-coded form of `thm:main`: `{n : ℕ | decodeIntFormula n ∈ mlLogic}`
is `Π⁰₁`-complete under computable many-one reductions. -/
theorem isPiOneComplete_mlLogic_nat :
    IsPiOneComplete (fun n : ℕ ↦ decodeIntFormula n ∈ mlLogic) := by
  rw [isPiOneComplete_iff_compl_isManyOneComplete]
  have heq : ManyOneEquiv (fun φ : IntFormula ℕ ↦ φ ∉ mlLogic)
      (fun n : ℕ ↦ decodeIntFormula n ∉ mlLogic) :=
    ⟨⟨encodeIntFormula, computable_encodeIntFormula, fun φ ↦ by simp⟩,
     ⟨decodeIntFormula, computable_decodeIntFormula, fun _ ↦ Iff.rfl⟩⟩
  exact heq.isManyOneComplete_iff.mp rePred_isManyOneComplete_not_mem_mlLogic

end MainTheorem

/-! ### 2. Undecidability, Non-R.E. (`cor:nore`), and Non-Vacuity Witnesses -/

section UndecidabilityAndWitnesses

/-- **Corollary (`cor:nore`, decidability)**: Medvedev logic is undecidable. -/
theorem not_computablePred_mlLogic : ¬ ComputablePred (· ∈ mlLogic) := by
  intro hcomp
  exact rePred_isManyOneComplete_not_mem_mlLogic.not_computablePred hcomp.not

/-- **Corollary (`cor:nore`, non-r.e.)**: Medvedev logic is not recursively enumerable. -/
theorem not_rePred_mlLogic : ¬ REPred (· ∈ mlLogic) := by
  have h := rePred_isManyOneComplete_not_mem_mlLogic.not_rePred_not
  intro hre
  exact h (hre.of_eq fun _ ↦ not_not.symm)

/-- Numerical form of `cor:nore`: `{n : ℕ | decodeIntFormula n ∈ mlLogic}` is neither computable
nor recursively enumerable. -/
theorem not_computablePred_and_not_rePred_mlLogic_nat :
    ¬ ComputablePred (fun n : ℕ ↦ decodeIntFormula n ∈ mlLogic) ∧
      ¬ REPred (fun n : ℕ ↦ decodeIntFormula n ∈ mlLogic) := by
  have hcomp : REPred.IsManyOneComplete (fun n : ℕ ↦ decodeIntFormula n ∉ mlLogic) :=
    (isPiOneComplete_iff_compl_isManyOneComplete _).mp isPiOneComplete_mlLogic_nat
  refine ⟨fun hc ↦ hcomp.not_computablePred hc.not, fun hr ↦ ?_⟩
  exact hcomp.not_rePred_not (hr.of_eq fun _ ↦ not_not.symm)

/-- **Corollary (`cor:nore`, no r.e. calculus)**: Medvedev logic admits no recursively enumerable
sound and complete proof predicate `Γ`. -/
theorem no_re_sound_complete_calculus_mlLogic :
    ¬ ∃ Γ : IntFormula ℕ → Prop, REPred Γ ∧ ∀ φ : IntFormula ℕ, Γ φ ↔ φ ∈ mlLogic := by
  rintro ⟨Γ, hre, heq⟩
  exact not_rePred_mlLogic (hre.of_eq heq)

/-- Concrete proof-system formulation of `cor:nore`: for any primitive-codable proof type `Proof`,
no computable proof-checking relation `Check : Proof → IntFormula ℕ → Prop` is sound and complete
for Medvedev logic. -/
theorem no_computable_proof_checker_mlLogic {Proof : Type*} [Primcodable Proof]
    (Check : Proof → IntFormula ℕ → Prop) (hCheck : ComputablePred (Function.uncurry Check)) :
    ¬ ∀ φ : IntFormula ℕ, (∃ π : Proof, Check π φ) ↔ φ ∈ mlLogic := by
  intro heq
  obtain ⟨fCheck, hfCheck, hfeq⟩ := ComputablePred.computable_iff.mp hCheck
  have hq : ComputablePred (fun x : (IntFormula ℕ × ℕ) × Proof ↦ Check x.2 x.1.1) :=
    ComputablePred.computable_iff.mpr
      ⟨fun x ↦ fCheck (x.2, x.1.1),
        hfCheck.comp (Computable.snd.pair (Computable.fst.comp Computable.fst)),
        funext fun x ↦ congrFun hfeq (x.2, x.1.1)⟩
  have hcompNat : ComputablePred (fun p : IntFormula ℕ × ℕ ↦
      ∃ π : Proof, Encodable.decode (α := Proof) p.2 = some π ∧ Check π p.1) :=
    ComputablePred.exists_eq_some_and (Computable.decode.comp Computable.snd) hq
  have hre : REPred (· ∈ mlLogic) := by
    refine (@ComputablePred.rePred_exists (IntFormula ℕ) _
      (fun φ n ↦ ∃ π : Proof, Encodable.decode (α := Proof) n = some π ∧ Check π φ)
      hcompNat).of_eq fun φ ↦ ?_
    rw [← heq φ]
    exact ⟨fun ⟨n, π, _, hπ⟩ ↦ ⟨π, hπ⟩,
      fun ⟨π, hπ⟩ ↦ ⟨Encodable.encode π, π, Encodable.encodek π, hπ⟩⟩
  exact not_rePred_mlLogic hre

/-- Non-vacuity witness 1: a concrete 2-tile alternating `FinWangSystem` tiling `ZMod 2 × ZMod 1`
whose recognizing formula lies outside `mlLogic`. -/
theorem witness_tiling_finWang_not_mem_mlLogic :
    let D : FinWangSystem := ⟨1, [(0, 1), (1, 0)], [(0, 0), (1, 1)]⟩
    TilesTorus D.toWangSystem ∧ HasFiniteRealization D.toWangSystem ∧
      finWangToAlphaNat D ∉ mlLogic := by
  intro D
  have ht : TilesTorus D.toWangSystem := by
    let τ : ZMod 2 × ZMod 1 → Fin (D.sizePred + 1) := fun ij ↦ ⟨ij.1.val, ij.1.isLt⟩
    refine tilesTorus_iff.mpr
      ⟨2, 1, τ, isTorusTiling_iff.mpr ⟨by omega, by omega, fun i j ↦ ?_⟩⟩
    rw [D.mem_toWangSystem_horiz, D.mem_toWangSystem_vert]
    fin_cases i <;> fin_cases j <;> decide
  have hr : HasFiniteRealization D.toWangSystem := torusTiling_hasFiniteRealization ht
  exact ⟨ht, hr, (tilesTorus_finWang_iff_not_mem_mlLogic D).mp ht⟩

/-- Non-vacuity witness 2: a concrete 2-tile `FinWangSystem` admitting no torus tiling and whose
recognizing formula belongs to `mlLogic`. -/
theorem witness_nontiling_finWang_mem_mlLogic :
    let D : FinWangSystem := ⟨1, [(0, 1)], [(0, 0), (1, 1)]⟩
    ¬ TilesTorus D.toWangSystem ∧ ¬ HasFiniteRealization D.toWangSystem ∧
      finWangToAlphaNat D ∈ mlLogic := by
  intro D
  have hnt : ¬ TilesTorus D.toWangSystem := by
    rw [tilesTorus_iff]
    rintro ⟨m, n, τ, hτ⟩
    obtain ⟨hm, hn, hτ⟩ := isTorusTiling_iff.mp hτ
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    have h1 := (D.mem_toWangSystem_horiz _ _).mp (hτ 0 0).1
    have h2 := (D.mem_toWangSystem_horiz _ _).mp (hτ (0 + 1) 0).1
    simp only [D, List.mem_singleton, Prod.mk.injEq] at h1 h2
    omega
  refine ⟨hnt, fun hr ↦ hnt (tilesTorus_of_hasFiniteRealization _ hr), ?_⟩
  by_contra hnot
  exact hnt ((tilesTorus_finWang_iff_not_mem_mlLogic D).mpr hnot)

/-- Non-vacuity witness 3: Kreisel–Putnam axiom `kpAxiom ∈ mlLogic` whereas excluded middle fails
on `MedvedevFrame 2` (`countermodelsFrameBool ... 1 = true` and `∉ mlLogic`). -/
theorem witness_mlLogic_kpAxiom_and_em :
    kpAxiom ∈ mlLogic ∧
      ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) ∉ mlLogic ∧
      countermodelsFrameBool ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) 1 = true := by
  refine ⟨kpAxiom_mem_mlLogic, em_not_mem_mlLogic, ?_⟩
  rw [countermodelsFrameBool_eq_true_iff]
  intro hvalid
  have hsym := IntFormula.symm_of_kripkeValidOn_em (0 : ℕ) hvalid
  have hrev := hsym.symm _ _ (MedvedevFrame.univ_le (n := 2) (by decide)
    (MedvedevFrame.singleton (0 : Fin 2)))
  exact (by decide : (1 : Fin 2) ≠ 0) (Finset.mem_singleton.mp (hrev (Finset.mem_univ (1 : Fin 2))))

/-- Non-vacuity witness 4: concrete halting and diverging programs mapped via `codeToAlphaNat`
outside and inside `mlLogic`. -/
theorem witness_codeToAlphaNat_halting_and_diverging :
    codeToAlphaNat (Nat.Partrec.Code.zero, 0) ∉ mlLogic ∧
      codeToAlphaNat (Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1), 0) ∈ mlLogic := by
  refine ⟨(pairedHaltingSet_iff_not_mem_mlLogic _).mp ?_,
      (not_pairedHaltingSet_iff_mem_mlLogic _).mp ?_⟩
  · simp only [Nat.Partrec.Code.mem_pairedHaltingSet, Nat.Partrec.Code.eval]
    exact Part.some_dom _
  · rw [Nat.Partrec.Code.mem_pairedHaltingSet]
    simp only [Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_const, Part.map_Dom]
    intro h
    obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp h
    simp at hn

end UndecidabilityAndWitnesses

end Papers.arxiv_2609_11576
