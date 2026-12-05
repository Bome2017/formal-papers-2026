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

public import PaperLib.ModelTheory.AutomaticStructure.Diophantine
public import Papers.arxiv_2601_00835.Arithmetic

/-!
# Diophantine Definability over the Power-Circuit Structure (`arXiv:2601.00835`)

First-order language, canonical $\mathbb{N}_{>0}$-structure, and Diophantine definability results
for Alexander Rybalov, *On the Diophantine problem related to power circuits*
(`Rybalov2.tex`, Section 2, lines 115–238), under standard Lean
axioms. Over $\tilde{N} = \langle \mathbb{N}_{>0}; +, (x, y) \mapsto x \cdot 2^y, \le, 1 \rangle$,
we eliminate $\le$ between general and pure-equational Diophantine problems, relate
$\mathbb{N}_{>1}$-restricted definability to `ℕ+` definability, and establish Diophantine
definability of divisibility, strict order, $\lfloor \log_2 x \rfloor$ for $x > 1$, squaring, and
multiplication on $\mathbb{N}_{>1}$.

## Main declarations

- **Language & structure**:
  `Papers.arxiv_2601_00835.PowerCircuitNullary`,
  `Papers.arxiv_2601_00835.PowerCircuitBinary`,
  `Papers.arxiv_2601_00835.PowerCircuitRel`,
  `Papers.arxiv_2601_00835.powerCircuitLang`,
  `Papers.arxiv_2601_00835.powerCircuitLang_def`,
  `Papers.arxiv_2601_00835.instFinitePowerCircuitFunctions`,
  `Papers.arxiv_2601_00835.instFinitePowerCircuitRelations`,
  `Papers.arxiv_2601_00835.instComputableLanguagePowerCircuitLang`,
  `Papers.arxiv_2601_00835.instStructurePowerCircuitPNat`,
  `Papers.arxiv_2601_00835.pcVar`, `Papers.arxiv_2601_00835.pcOne`,
  `Papers.arxiv_2601_00835.pcAdd`, `Papers.arxiv_2601_00835.pcPowOp`,
  `Papers.arxiv_2601_00835.pcTwoPow`, `Papers.arxiv_2601_00835.pcLeAtom`.
- **Order elimination & $\mathbb{N}_{>1}$-definability**:
  `Papers.arxiv_2601_00835.isDiophantineDefinable_powerCircuit_iff_eq`,
  `Papers.arxiv_2601_00835.isDecidableDiophantine_powerCircuit_iff_eq`,
  `Papers.arxiv_2601_00835.GtOne`,
  `Papers.arxiv_2601_00835.IsGtOneDiophantineRel`,
  `Papers.arxiv_2601_00835.IsGtOneDiophantineFun`,
  `Papers.arxiv_2601_00835.IsGtOneToPNatDiophantineFun`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineRel_iff_isDiophantineDefinable`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineFun_iff_isDiophantineDefinable_graph`.
- **Arithmetic relations & operations**:
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_dvd`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_dvd`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineRel_dvd`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_lt`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_lt`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineRel_lt`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_gt_one`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_gt_one`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_floorLogTwoGraph`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_floorLogTwoGraph`,
  `Papers.arxiv_2601_00835.isGtOneToPNatDiophantineFun_floorLogTwo`,
  `Papers.arxiv_2601_00835.not_forall_one_lt_floorLogTwoGtOne`,
  `Papers.arxiv_2601_00835.sqGtOne`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_sqGraph`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_sqGraph`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineFun_sq`,
  `Papers.arxiv_2601_00835.mulGtOne`,
  `Papers.arxiv_2601_00835.mulGraphWitnessArity`,
  `Papers.arxiv_2601_00835.mulGraphEqList`,
  `Papers.arxiv_2601_00835.mulGraphEqList_spec`,
  `Papers.arxiv_2601_00835.mulGraphEqList_relabel_iff`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_mulGraph`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_mulGraph`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineFun_mul`.

## Source correspondence

- Structure $\tilde{N}$ (`lines 54, 72, 115, 241`):
  `Papers.arxiv_2601_00835.powerCircuitLang`,
  `Papers.arxiv_2601_00835.instComputableLanguagePowerCircuitLang`,
  `Papers.arxiv_2601_00835.instStructurePowerCircuitPNat`.
- Definability over $\mathbb{N}_{>1}$ (`lines 119–128`):
  `Papers.arxiv_2601_00835.IsGtOneDiophantineRel`,
  `Papers.arxiv_2601_00835.IsGtOneDiophantineFun`,
  `Papers.arxiv_2601_00835.IsGtOneToPNatDiophantineFun`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_powerCircuit_iff_eq`,
  `Papers.arxiv_2601_00835.isDecidableDiophantine_powerCircuit_iff_eq`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineRel_iff_isDiophantineDefinable`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineFun_iff_isDiophantineDefinable_graph`.
- Lemma 2.3 (`\label{div_def}`, `lines 150–158`):
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_dvd`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_dvd`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineRel_dvd`.
- Lemma 2.4 (`\label{str_def}`, `lines 164–172`):
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_lt`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_lt`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineRel_lt`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_gt_one`.
- Lemma 2.5 (`\label{log_def}`, `lines 176–184`):
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_floorLogTwoGraph`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_floorLogTwoGraph`,
  `Papers.arxiv_2601_00835.isGtOneToPNatDiophantineFun_floorLogTwo`,
  `Papers.arxiv_2601_00835.not_forall_one_lt_floorLogTwoGtOne`.
- Lemma 2.6 (`\label{sqr_def}`, `lines 187–227`):
  `Papers.arxiv_2601_00835.sqGtOne`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_sqGraph`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_sqGraph`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineFun_sq`.
- Lemma 2.7 (`\label{mult_def}`, `lines 229–237`):
  `Papers.arxiv_2601_00835.mulGtOne`,
  `Papers.arxiv_2601_00835.mulGraphWitnessArity`,
  `Papers.arxiv_2601_00835.mulGraphEqList`,
  `Papers.arxiv_2601_00835.mulGraphEqList_spec`,
  `Papers.arxiv_2601_00835.isEqDiophantineDefinable_mulGraph`,
  `Papers.arxiv_2601_00835.isDiophantineDefinable_mulGraph`,
  `Papers.arxiv_2601_00835.isGtOneDiophantineFun_mul`.

## Formalization Notes

In `Rybalov2.tex` (`lines 126–127`), function Diophantine definability in $\tilde{N}$ is defined for
$f : \mathbb{N}_{>1}^k \to \mathbb{N}_{>1}$, while Lemma 2.5 (`\label{log_def}`, `lines 176–178`)
applies this notion to $x \mapsto \lfloor \log_2 x \rfloor$ for $x > 1$. Since
$\lfloor \log_2 2 \rfloor = 1 \notin \mathbb{N}_{>1}$ (`not_forall_one_lt_floorLogTwoGtOne`),
we formalize $\mathbb{N}_{>0}$-valued function definability via `IsGtOneToPNatDiophantineFun`
alongside `ℕ+` graph definability (`isDiophantineDefinable_floorLogTwoGraph`,
`isGtOneToPNatDiophantineFun_floorLogTwo`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00835

open FirstOrder FirstOrder.Language

/-! ### 1. First-Order Language and Canonical `ℕ+` Structure for Power Circuits -/

/-- Nullary function symbol `1` of the power-circuit first-order language. -/
inductive PowerCircuitNullary : Type
  /-- The constant symbol `1`. -/
  | one : PowerCircuitNullary
  deriving DecidableEq, Repr
/-- Finite enumeration of `PowerCircuitNullary`. -/
@[no_expose] instance instFintypePowerCircuitNullary : Fintype PowerCircuitNullary :=
  ⟨{.one}, fun | .one => by simp⟩

/-- Binary function symbols `+` and `(x, y) ↦ x · 2^y` of the power-circuit language. -/
inductive PowerCircuitBinary : Type
  /-- Binary addition symbol `+`. -/
  | add : PowerCircuitBinary
  /-- Binary power-circuit operation symbol `(x, y) ↦ x · 2^y`. -/
  | mulTwoPow : PowerCircuitBinary
  deriving DecidableEq, Repr
/-- Finite enumeration of `PowerCircuitBinary`. -/
@[no_expose] instance instFintypePowerCircuitBinary : Fintype PowerCircuitBinary :=
  ⟨{.add, .mulTwoPow}, fun | .add | .mulTwoPow => by simp⟩

/-- Binary relation symbol `≤` of the power-circuit first-order language. -/
inductive PowerCircuitRel : Type
  /-- Binary non-strict order symbol `≤`. -/
  | le : PowerCircuitRel
  deriving DecidableEq, Repr
/-- Finite enumeration of `PowerCircuitRel`. -/
@[no_expose] instance instFintypePowerCircuitRel : Fintype PowerCircuitRel :=
  ⟨{.le}, fun | .le => by simp⟩

/-- First-order language of $\tilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$,
with nullary constant `one`, binary operations `add` and `mulTwoPow`, and binary relation `le`. -/
@[expose, reducible] def powerCircuitLang : Language.{0, 0} where
  Functions | 0 => PowerCircuitNullary | 2 => PowerCircuitBinary | _ => Empty
  Relations | 2 => PowerCircuitRel | _ => Empty
theorem powerCircuitLang_def : powerCircuitLang =
    { Functions := fun | 0 => PowerCircuitNullary | 2 => PowerCircuitBinary | _ => Empty
      Relations := fun | 2 => PowerCircuitRel | _ => Empty } := rfl

private def powerCircuitFunctionsEquiv : (Σ n, powerCircuitLang.Functions n) ≃ Fin 3 where
  toFun | ⟨0, .one⟩ => 0 | ⟨2, .add⟩ => 1 | ⟨2, .mulTwoPow⟩ => 2 | ⟨1, e⟩ | ⟨_ + 3, e⟩ => e.elim
  invFun | 0 => ⟨0, .one⟩ | 1 => ⟨2, .add⟩ | 2 => ⟨2, .mulTwoPow⟩
  left_inv
    | ⟨0, .one⟩ => rfl | ⟨2, .add⟩ => rfl | ⟨2, .mulTwoPow⟩ => rfl | ⟨1, e⟩ | ⟨_ + 3, e⟩ => e.elim
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

private def powerCircuitRelationsEquiv : (Σ n, powerCircuitLang.Relations n) ≃ Fin 1 where
  toFun | ⟨2, .le⟩ => 0 | ⟨0, e⟩ | ⟨1, e⟩ | ⟨_ + 3, e⟩ => e.elim
  invFun | 0 => ⟨2, .le⟩
  left_inv | ⟨2, .le⟩ => rfl | ⟨0, e⟩ | ⟨1, e⟩ | ⟨_ + 3, e⟩ => e.elim
  right_inv | ⟨0, _⟩ => rfl

/-- The arity-indexed function symbols of `powerCircuitLang` form a finite type. -/
instance instFinitePowerCircuitFunctions : Finite (Σ n, powerCircuitLang.Functions n) :=
  Finite.of_equiv (Fin 3) powerCircuitFunctionsEquiv.symm
/-- The arity-indexed relation symbols of `powerCircuitLang` form a finite type. -/
instance instFinitePowerCircuitRelations : Finite (Σ n, powerCircuitLang.Relations n) :=
  Finite.of_equiv (Fin 1) powerCircuitRelationsEquiv.symm

private lemma computablePred_mem_pairList (l : List (ℕ × ℕ)) :
    ComputablePred fun p : ℕ × ℕ ↦ p ∈ l := by
  have hmem : Primrec fun p : ℕ × ℕ ↦ l.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const l) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true ↔ p ∈ l' := by
    intro l' p; induction l' with | nil => simp | cons _ _ ih => simp [ih]
  exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      l.foldr (fun q acc ↦ decide (p = q) || acc) false = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff l)

/-- Explicit `ComputableLanguage` instance for `powerCircuitLang`. -/
@[no_expose]
instance instComputableLanguagePowerCircuitLang : ComputableLanguage powerCircuitLang where
  encodeFunc {n} f := (powerCircuitFunctionsEquiv ⟨n, f⟩).val
  encodeFunc_injective {_} _ _ h :=
    eq_of_heq (Sigma.mk.inj_iff.mp (powerCircuitFunctionsEquiv.injective (Fin.ext h))).2
  encodeRel {n} r := (powerCircuitRelationsEquiv ⟨n, r⟩).val
  encodeRel_injective {_} _ _ h :=
    eq_of_heq (Sigma.mk.inj_iff.mp (powerCircuitRelationsEquiv.injective (Fin.ext h))).2
  computablePred_funcRange := (computablePred_mem_pairList [(0, 0), (2, 1), (2, 2)]).of_eq
    fun ⟨n, c⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨.one, rfl⟩
        · exact ⟨.add, rfl⟩
        · exact ⟨.mulTwoPow, rfl⟩
      · subst hf; match n with
        | 0 => cases f; exact Or.inl ⟨rfl, rfl⟩
        | 2 => cases f <;> [exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact Or.inr (Or.inr ⟨rfl, rfl⟩)]
        | 1 | _ + 3 => exact f.elim
  computablePred_relRange := (computablePred_mem_pairList [(2, 0)]).of_eq fun ⟨n, c⟩ ↦ by
    simp only [List.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨.le, rfl⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    subst hr; match n with | 2 => cases r; exact ⟨rfl, rfl⟩ | 0 | 1 | _ + 3 => exact r.elim

/-- Canonical `powerCircuitLang`-structure on `ℕ+` interpreting `one` as `1`, `add` as `+`,
`mulTwoPow` as `(x, y) ↦ x · 2^y` (`powerCircuitOp`), and `le` as `≤`. -/
instance instStructurePowerCircuitPNat : powerCircuitLang.Structure ℕ+ where
  funMap {n} f v := match n, f with
    | 0, .one => 1 | 2, .add => v 0 + v 1 | 2, .mulTwoPow => powerCircuitOp (v 0) (v 1)
    | 1, e | _ + 3, e => e.elim
  RelMap {n} r v := match n, r with
    | 2, .le => v 0 ≤ v 1 | 0, e | 1, e | _ + 3, e => e.elim

@[simp, grind =] theorem funMap_powerCircuit_one (v : Fin 0 → ℕ+) :
    Structure.funMap (L := powerCircuitLang) (n := 0) PowerCircuitNullary.one v = 1 := by rfl
@[simp, grind =] theorem funMap_powerCircuit_add (v : Fin 2 → ℕ+) :
    Structure.funMap (L := powerCircuitLang) (n := 2) PowerCircuitBinary.add v =
      v 0 + v 1 := by rfl
@[simp, grind =] theorem funMap_powerCircuit_mulTwoPow (v : Fin 2 → ℕ+) :
    Structure.funMap (L := powerCircuitLang) (n := 2) PowerCircuitBinary.mulTwoPow v =
      powerCircuitOp (v 0) (v 1) := by rfl
@[simp, grind =] theorem relMap_powerCircuit_le (v : Fin 2 → ℕ+) :
    Structure.RelMap (L := powerCircuitLang) (n := 2) PowerCircuitRel.le v ↔
      v 0 ≤ v 1 := Iff.rfl

/-- Bound-variable term `x_i` in `powerCircuitLang` with `n` bound variables. -/
def pcVar {n : ℕ} (i : Fin n) : powerCircuitLang.Term (Empty ⊕ Fin n) := &i
theorem pcVar_def {n : ℕ} (i : Fin n) : pcVar i = &i := by rfl
/-- Constant term `1` in `powerCircuitLang`. -/
def pcOne {α : Type*} : powerCircuitLang.Term α :=
  Term.func (l := 0) PowerCircuitNullary.one Fin.elim0
theorem pcOne_def {α : Type*} : (pcOne : powerCircuitLang.Term α) =
    Term.func (l := 0) PowerCircuitNullary.one Fin.elim0 := by rfl
/-- Addition term `t₁ + t₂` in `powerCircuitLang`. -/
def pcAdd {α : Type*} (t₁ t₂ : powerCircuitLang.Term α) : powerCircuitLang.Term α :=
  Term.func (l := 2) PowerCircuitBinary.add ![t₁, t₂]
theorem pcAdd_def {α : Type*} (t₁ t₂ : powerCircuitLang.Term α) :
    pcAdd t₁ t₂ = Term.func (l := 2) PowerCircuitBinary.add ![t₁, t₂] := by rfl
/-- Power-circuit operation term `t₁ · 2^{t₂}` in `powerCircuitLang`. -/
def pcPowOp {α : Type*} (t₁ t₂ : powerCircuitLang.Term α) : powerCircuitLang.Term α :=
  Term.func (l := 2) PowerCircuitBinary.mulTwoPow ![t₁, t₂]
theorem pcPowOp_def {α : Type*} (t₁ t₂ : powerCircuitLang.Term α) :
    pcPowOp t₁ t₂ = Term.func (l := 2) PowerCircuitBinary.mulTwoPow ![t₁, t₂] := by rfl
/-- Base-`2` exponential term `2^t = 1 · 2^t` in `powerCircuitLang`. -/
def pcTwoPow {α : Type*} (t : powerCircuitLang.Term α) : powerCircuitLang.Term α :=
  pcPowOp pcOne t
theorem pcTwoPow_def {α : Type*} (t : powerCircuitLang.Term α) :
    pcTwoPow t = pcPowOp pcOne t := by rfl
/-- Atomic inequality formula `t₁ ≤ t₂` in `powerCircuitLang.Atom n`. -/
def pcLeAtom {n : ℕ} (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin n)) :
    powerCircuitLang.Atom n := Atom.rel (m := 2) PowerCircuitRel.le ![t₁, t₂]
theorem pcLeAtom_def {n : ℕ} (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin n)) :
    pcLeAtom t₁ t₂ = Atom.rel (m := 2) PowerCircuitRel.le ![t₁, t₂] := by rfl

@[simp, grind =] theorem realize_pcVar {M : Type*} [powerCircuitLang.Structure M] {n : ℕ}
    (i : Fin n) (v : Empty ⊕ Fin n → M) : (pcVar i).realize v = v (Sum.inr i) := by rfl
@[simp, grind =] theorem realize_pcOne {α : Type*} (v : α → ℕ+) :
    (pcOne : powerCircuitLang.Term α).realize v = 1 := by rfl
@[simp, grind =] theorem realize_pcAdd {α : Type*} (t₁ t₂ : powerCircuitLang.Term α)
    (v : α → ℕ+) : (pcAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v := by rfl
@[simp, grind =] theorem realize_pcPowOp {α : Type*} (t₁ t₂ : powerCircuitLang.Term α)
    (v : α → ℕ+) :
    (pcPowOp t₁ t₂).realize v = powerCircuitOp (t₁.realize v) (t₂.realize v) := by rfl
@[simp, grind =] theorem realize_pcTwoPow {α : Type*} (t : powerCircuitLang.Term α)
    (v : α → ℕ+) : (pcTwoPow t).realize v = powerCircuitOp 1 (t.realize v) := by rfl
@[simp, grind =] theorem realize_pcLeAtom {n : ℕ}
    (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ+) :
    (pcLeAtom t₁ t₂).Realize ℕ+ xs ↔
      t₁.realize (Sum.elim Empty.elim xs) ≤ t₂.realize (Sum.elim Empty.elim xs) := Iff.rfl

/-! ### 2. Order Elimination and $\mathbb{N}_{>1}$-Restricted Diophantine Definability -/

open PNat

private def elimLeAtomAt {n m : ℕ} (hnm : n ≤ m) (zIdx : Fin m) :
    powerCircuitLang.Atom n →
      powerCircuitLang.Term (Empty ⊕ Fin m) × powerCircuitLang.Term (Empty ⊕ Fin m)
  | .equal t₁ t₂ =>
    (t₁.relabel (Sum.map id (Fin.castLE hnm)), t₂.relabel (Sum.map id (Fin.castLE hnm)))
  | .rel (m := ar) r ts => match ar, r with
    | 2, .le => (pcAdd ((ts 0).relabel (Sum.map id (Fin.castLE hnm))) (pcVar zIdx),
        pcAdd ((ts 1).relabel (Sum.map id (Fin.castLE hnm))) pcOne)
    | 0, e | 1, e | _ + 3, e => e.elim

private lemma realize_relabel_castLE_append {n s : ℕ}
    (t : powerCircuitLang.Term (Empty ⊕ Fin n)) (x : Fin n → ℕ+) (z : Fin s → ℕ+) :
    (t.relabel (Sum.map id (Fin.castLE (Nat.le_add_right n s)))).realize
        (Sum.elim Empty.elim (Fin.append x z)) = t.realize (Sum.elim Empty.elim x) := by
  rw [Term.realize_relabel]; congr 1; ext (e | j) <;> [exact e.elim; exact Fin.append_left x z j]

private def elimLeEqHolds {n s : ℕ} (i : Fin s) (a : powerCircuitLang.Atom n)
    (x : Fin n → ℕ+) (z : Fin s → ℕ+) : Prop :=
  (elimLeAtomAt (Nat.le_add_right n s) (Fin.natAdd n i) a).1.realize
      (Sum.elim Empty.elim (Fin.append x z)) =
    (elimLeAtomAt (Nat.le_add_right n s) (Fin.natAdd n i) a).2.realize
      (Sum.elim Empty.elim (Fin.append x z))

private lemma elimLeEqHolds_congr {n s : ℕ} (i : Fin s) (a : powerCircuitLang.Atom n)
    (x : Fin n → ℕ+) (z₁ z₂ : Fin s → ℕ+) (hz : z₁ i = z₂ i) :
    elimLeEqHolds i a x z₁ ↔ elimLeEqHolds i a x z₂ := by
  cases a with
  | equal _ _ => simp only [elimLeEqHolds, elimLeAtomAt, realize_relabel_castLE_append]
  | @rel ar r ts => match ar, r with
    | 0, e | 1, e | _ + 3, e => exact e.elim
    | 2, .le => simp only [elimLeEqHolds, elimLeAtomAt, realize_pcAdd,
        realize_relabel_castLE_append, realize_pcVar, Sum.elim_inr, Fin.append_right,
        realize_pcOne, hz]

private lemma elimLeAtomAt_exists_iff {n s : ℕ} (i : Fin s) (a : powerCircuitLang.Atom n)
    (x : Fin n → ℕ+) : a.Realize ℕ+ x ↔ ∃ zi : ℕ+, elimLeEqHolds i a x fun _ ↦ zi := by
  cases a with
  | equal _ _ => simp only [Atom.realize_equal, elimLeEqHolds, elimLeAtomAt,
      realize_relabel_castLE_append, exists_const]
  | @rel ar r ts => match ar, r with
    | 0, e | 1, e | _ + 3, e => exact e.elim
    | 2, .le =>
      rw [Atom.realize_rel, relMap_powerCircuit_le]; dsimp only [elimLeEqHolds, elimLeAtomAt]
      simp only [realize_pcAdd, realize_relabel_castLE_append, realize_pcVar, Sum.elim_inr,
        Fin.append_right, realize_pcOne, pnat_le_iff_exists_add_eq_add_one]

private def elimLeSystem {n : ℕ} (S : List (powerCircuitLang.Atom n)) :
    List (powerCircuitLang.Term (Empty ⊕ Fin (n + S.length)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (n + S.length))) :=
  List.ofFn fun i : Fin S.length ↦
    elimLeAtomAt (Nat.le_add_right n S.length) (Fin.natAdd n i) S[i]

private lemma elimLeSystem_spec {n : ℕ} (S : List (powerCircuitLang.Atom n))
    (x : Fin n → ℕ+) :
    (∀ a ∈ S, a.Realize ℕ+ x) ↔ ∃ z : Fin S.length → ℕ+, ∀ eq ∈ elimLeSystem S,
      eq.1.realize (Sum.elim Empty.elim (Fin.append x z)) =
        eq.2.realize (Sum.elim Empty.elim (Fin.append x z)) := by
  simp only [elimLeSystem, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun hS ↦ ?_, fun ⟨z, hz⟩ a ha ↦ ?_⟩
  · choose z hz using fun i : Fin S.length ↦
      (elimLeAtomAt_exists_iff i S[i] x).mp (hS S[i] (List.getElem_mem i.isLt))
    exact ⟨z, fun i ↦ (elimLeEqHolds_congr i S[i] x (fun _ ↦ z i) z rfl).mp (hz i)⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    let idx : Fin S.length := ⟨i, hi⟩
    exact (elimLeAtomAt_exists_iff idx S[idx] x).mpr
      ⟨z idx, (elimLeEqHolds_congr idx S[idx] x z (fun _ ↦ z idx) rfl).mp (hz idx)⟩

/-- Over the canonical power-circuit structure `ℕ+`, general Diophantine definability
(`IsDiophantineDefinable`) coincides with pure-equational Diophantine definability
(`IsEqDiophantineDefinable`), because `u ≤ v` is existentially definable by `u + z = v + 1`. -/
theorem isDiophantineDefinable_powerCircuit_iff_eq {k : ℕ} (R : Set (Fin k → ℕ+)) :
    powerCircuitLang.IsDiophantineDefinable ℕ+ R ↔
      powerCircuitLang.IsEqDiophantineDefinable ℕ+ R := by
  refine ⟨fun ⟨m, S, hS⟩ ↦ ?_, fun h ↦ h.isDiophantineDefinable⟩
  let g : Fin (k + m + S.length) → Fin (k + (m + S.length)) := Fin.cast (Nat.add_assoc k m S.length)
  refine ⟨m + S.length,
    (elimLeSystem S).map fun p ↦ (p.1.relabel (Sum.map id g), p.2.relabel (Sum.map id g)),
    fun a ↦ ?_⟩
  have hrelab : ∀ (t : powerCircuitLang.Term (Empty ⊕ Fin (k + m + S.length)))
      (x : Fin m → ℕ+) (z : Fin S.length → ℕ+),
      (t.relabel (Sum.map id g)).realize (Sum.elim Empty.elim (Fin.append a (Fin.append x z))) =
        t.realize (Sum.elim Empty.elim (Fin.append (Fin.append a x) z)) := fun t x z ↦ by
    rw [Term.realize_relabel]; congr 1; ext (e | j) <;>
      [exact e.elim; exact congrFun (Fin.append_assoc a x z).symm j]
  rw [hS a]; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := (elimLeSystem_spec S (Fin.append a x)).mp hx
    refine ⟨Fin.append x z, ?_⟩
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun eq heq ↦ by rw [hrelab, hrelab]; exact hz eq heq
  · rw [← Fin.append_castAdd_natAdd (f := w)] at hw
    refine ⟨fun j ↦ w (Fin.castAdd S.length j), (elimLeSystem_spec S _).mpr
      ⟨fun j ↦ w (Fin.natAdd m j), fun eq heq ↦ ?_⟩⟩
    simpa only [hrelab] using hw (eq.1.relabel (Sum.map id g), eq.2.relabel (Sum.map id g))
      (List.mem_map_of_mem heq)

private def pcOneTermCode : ℕ :=
  funcCode 0
    (ComputableLanguage.encodeFunc (L := powerCircuitLang) (n := 0) PowerCircuitNullary.one)
    (Encodable.encode ([] : List ℕ))
private def pcAddTermCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2
    (ComputableLanguage.encodeFunc (L := powerCircuitLang) (n := 2) PowerCircuitBinary.add)
    (Encodable.encode [c₁, c₂])
private def elimLeAtomCode (n idx d : ℕ) : ℕ × ℕ :=
  if d.unpair.1 = 1 then (d.unpair.2.unpair.1, d.unpair.2.unpair.2)
  else
    let l := Denumerable.ofNat (List ℕ) d.unpair.2.unpair.2.unpair.2
    (pcAddTermCode (l.getD 0 0) (varCode (2 * (n + idx) + 1)),
      pcAddTermCode (l.getD 1 0) pcOneTermCode)

private lemma primrec_elimLeSysCode :
    Primrec fun q : ℕ × List ℕ ↦ Encodable.encode (q.1 + q.2.length,
      (List.range q.2.length).map fun idx ↦ elimLeAtomCode q.1 idx (q.2.getD idx 0)) := by
  have haddCode : Primrec₂ pcAddTermCode :=
    (primrec_funcCode.comp ((Primrec.const (2, ComputableLanguage.encodeFunc
        (L := powerCircuitLang) (n := 2) PowerCircuitBinary.add)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))))))).to₂
  have hatom : Primrec fun t : (ℕ × ℕ) × ℕ ↦ elimLeAtomCode t.1.1 t.1.2 t.2 := by
    have hd := Primrec.snd (α := ℕ × ℕ) (β := ℕ)
    have hbody := Primrec.snd.comp (Primrec.unpair.comp hd)
    have hl := (Primrec.ofNat (List ℕ)).comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hbody))))
    have hsum : Primrec fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 + t.1.2 :=
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    have hz := primrec_varCode.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hsum))
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp hd))
        (Primrec.const 1))
      ((Primrec.fst.comp (Primrec.unpair.comp hbody)).pair
        (Primrec.snd.comp (Primrec.unpair.comp hbody)))
      ((haddCode.comp ((Primrec.list_getD (0 : ℕ)).comp hl (Primrec.const 0)) hz).pair
        (haddCode.comp ((Primrec.list_getD (0 : ℕ)).comp hl (Primrec.const 1))
          (Primrec.const pcOneTermCode)))
  have hlen := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List ℕ))
  have hget : Primrec fun p : (ℕ × List ℕ) × ℕ ↦ p.1.2.getD p.2 0 :=
    (Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.encode.comp ((Primrec.nat_add.comp Primrec.fst hlen).pair
    (Primrec.list_map (Primrec.list_range.comp hlen)
      (hatom.comp (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair hget)).to₂))

private lemma elimLeAtomCode_encodeAtom {n s : ℕ} (i : Fin s) (a : powerCircuitLang.Atom n) :
    elimLeAtomCode n i.val (encodeAtom a) =
      (encodeTerm (elimLeAtomAt (Nat.le_add_right n s) (Fin.natAdd n i) a).1,
        encodeTerm (elimLeAtomAt (Nat.le_add_right n s) (Fin.natAdd n i) a).2) := by
  cases a with
  | equal t₁ t₂ => simp only [encodeAtom_equal, equalCode_def, elimLeAtomCode, Nat.unpair_pair,
      ↓reduceIte, elimLeAtomAt, encodeTerm_relabel_castLE]
  | @rel ar r ts => match ar, r with
    | 0, e | 1, e | _ + 3, e => exact e.elim
    | 2, .le =>
      have hofFn2 (f : Fin 2 → ℕ) : List.ofFn f = [f 0, f 1] := rfl
      rw [encodeAtom_rel, relCode_def, hofFn2, elimLeAtomCode, Nat.unpair_pair]
      simp only [Nat.reduceEqDiff, ↓reduceIte]; dsimp only [elimLeAtomAt]
      rw [Nat.unpair_pair, Nat.unpair_pair, Denumerable.ofNat_encode, pcAdd_def, pcAdd_def,
        pcVar_def, pcOne_def, encodeTerm_func, encodeTerm_func, hofFn2, hofFn2]
      simp only [List.getD_cons_zero, List.getD_cons_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one, encodeTerm_relabel_castLE, Function.comp_apply, encodeTerm_var,
        encodeTerm_func, pcAddTermCode, pcOneTermCode]; rfl

private lemma elimLeSysCode_eq {n : ℕ} (S : List (powerCircuitLang.Atom n)) :
    (n + (S.map encodeAtom).length, (List.range (S.map encodeAtom).length).map fun idx ↦
      elimLeAtomCode n idx ((S.map encodeAtom).getD idx 0)) =
      (n + S.length, (elimLeSystem S).map fun p ↦ (encodeTerm p.1, encodeTerm p.2)) := by
  refine Prod.ext (by simp) (List.ext_getElem (by simp [elimLeSystem]) fun idx h₁ _ ↦ ?_)
  simp only [List.length_map, List.length_range] at h₁
  let i : Fin S.length := ⟨idx, h₁⟩
  have hgetD : (S.map encodeAtom).getD idx 0 = encodeAtom S[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [h₁]), Option.getD_some,
      List.getElem_map]; rfl
  simp only [List.getElem_map, List.getElem_range, hgetD, elimLeSystem, List.getElem_ofFn]
  exact elimLeAtomCode_encodeAtom i S[i]

private lemma computablePred_allAtomCodes :
    ComputablePred fun q : ℕ × List ℕ ↦ ∀ d ∈ q.2, isAtomCode powerCircuitLang q.1 d := by
  classical
  have hatom := computablePred_isAtomCode powerCircuitLang
  let step (n : ℕ) (cs : List ℕ) (i : ℕ) (acc : Bool) : Bool :=
    ((cs[i]?).map fun d ↦ decide (isAtomCode powerCircuitLang n d)).getD true && acc
  have hget : Computable fun x : (ℕ × List ℕ) × (ℕ × Bool) ↦ x.1.2[x.2.1]? :=
    Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have hstep : Computable₂ fun (q : ℕ × List ℕ) (p : ℕ × Bool) ↦ step q.1 q.2 p.1 p.2 :=
    (Primrec.and.to_comp.comp (Computable.option_getD (Computable.option_map hget
      (hatom.decide.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        Computable.snd)).to₂) (Computable.const true)) (Computable.snd.comp Computable.snd)).to₂
  have hrec : Computable fun q : ℕ × List ℕ ↦
      Nat.rec (motive := fun _ ↦ Bool) true (step q.1 q.2) q.2.length :=
    Computable.nat_rec (Computable.list_length.comp Computable.snd) (Computable.const true) hstep
  have hiff (n : ℕ) (cs : List ℕ) (k : ℕ) :
      Nat.rec (motive := fun _ ↦ Bool) true (step n cs) k = true ↔
        ∀ i < k, ∀ d, cs[i]? = some d → isAtomCode powerCircuitLang n d := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [step, Bool.and_eq_true, ih]
      refine ⟨fun ⟨h1, h2⟩ i hi d hd ↦ ?_, fun h ↦ ⟨?_, fun i hi d hd ↦ h i (by omega) d hd⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · exact h2 i hik d hd
        · rw [hd] at h1; simpa using h1
      · cases hd : cs[k]? <;> [rfl; simpa using h k (Nat.lt_succ_self k) _ hd]
  refine (Computable.computablePred (p := fun q : ℕ × List ℕ ↦
      Nat.rec (motive := fun _ ↦ Bool) true (step q.1 q.2) q.2.length = true)
    (hrec.of_eq fun _ ↦ by simp)).of_eq fun q ↦ ?_
  rw [hiff q.1 q.2 q.2.length]
  exact ⟨fun h d hd ↦ let ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
      hdi ▸ h i hi _ (List.getElem?_eq_getElem hi),
    fun h _ _ d hd ↦ h d (List.mem_of_getElem? hd)⟩

private lemma exists_powerCircuit_atom_list {n : ℕ} {cs : List ℕ}
    (hcs : ∀ d ∈ cs, isAtomCode powerCircuitLang n d) :
    ∃ S : List (powerCircuitLang.Atom n), S.map encodeAtom = cs := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons d cs ih =>
    obtain ⟨a, rfl⟩ := hcs d (List.mem_cons_self ..)
    obtain ⟨S', hS'⟩ := ih fun d' hd' ↦ hcs d' (List.mem_cons_of_mem _ hd')
    exact ⟨a :: S', by simp [hS']⟩

/-- Over the canonical power-circuit structure `ℕ+`, decidability of the general Diophantine
problem (`IsDecidableDiophantine`) is equivalent to decidability of the pure-equational Diophantine
problem (`IsDecidableEqDiophantine`). -/
theorem isDecidableDiophantine_powerCircuit_iff_eq :
    powerCircuitLang.IsDecidableDiophantine ℕ+ ↔
      powerCircuitLang.IsDecidableEqDiophantine ℕ+ := by
  refine ⟨fun h ↦ h.isDecidableEqDiophantine, fun hEq ↦ ?_⟩
  classical
  rw [isDecidableEqDiophantine_iff] at hEq; rw [isDecidableDiophantine_iff]
  let valid := computablePred_allAtomCodes
  let chk (c : ℕ) (q : ℕ × List ℕ) : Bool :=
    decide (Encodable.encode q = c) &&
      (decide (∀ d ∈ q.2, isAtomCode powerCircuitLang q.1 d) &&
        decide (powerCircuitLang.eqDiophantineSystemCodes ℕ+
          (Encodable.encode (q.1 + q.2.length,
            (List.range q.2.length).map fun idx ↦ elimLeAtomCode q.1 idx (q.2.getD idx 0)))))
  have hinner : Computable fun p : ℕ × (ℕ × List ℕ) ↦ chk p.1 p.2 :=
    Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (Primrec.encode.to_comp.comp Computable.snd) Computable.fst)
      (Primrec.and.to_comp.comp (valid.decide.comp Computable.snd)
        (hEq.decide.comp (primrec_elimLeSysCode.to_comp.comp Computable.snd)))
  have hdec : Computable fun c : ℕ ↦
      ((Encodable.decode (α := ℕ × List ℕ) c).map (chk c)).getD false :=
    Computable.option_getD
      (Computable.option_map (Primrec.decode (α := ℕ × List ℕ)).to_comp
        (hinner.comp (Computable.fst.pair Computable.snd)).to₂) (Computable.const false)
  refine (Computable.computablePred (p := fun c : ℕ ↦
      ((Encodable.decode (α := ℕ × List ℕ) c).map (chk c)).getD false = true)
    (hdec.of_eq fun _ ↦ by simp)).of_eq fun c ↦ ?_
  rw [diophantineSystemCodes_iff]
  cases hd : Encodable.decode (α := ℕ × List ℕ) c with
  | none =>
    simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff]
    rintro ⟨n, S, -, rfl⟩; simp at hd
  | some q =>
    rcases q with ⟨n, cs⟩
    simp only [chk, Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, hcs, hsys⟩
      obtain ⟨S, rfl⟩ := exists_powerCircuit_atom_list hcs
      rw [elimLeSysCode_eq S, eqDiophantineSystemCodes_encode_iff] at hsys
      obtain ⟨w, hw⟩ := hsys; rw [← Fin.append_castAdd_natAdd (f := w)] at hw
      exact ⟨n, S, ⟨fun j ↦ w (Fin.castAdd S.length j), (elimLeSystem_spec S _).mpr
        ⟨fun j ↦ w (Fin.natAdd n j), hw⟩⟩, rfl⟩
    · rintro ⟨n', S, ⟨x, hx⟩, henc⟩
      subst henc; rw [Encodable.encodek] at hd; injection hd with hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq.symm
      refine ⟨rfl, ?_, ?_⟩
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          isAtomCode_iff]
        exact fun a _ ↦ ⟨a, rfl⟩
      · rw [elimLeSysCode_eq S, eqDiophantineSystemCodes_encode_iff]
        obtain ⟨z, hz⟩ := (elimLeSystem_spec S x).mp hx
        exact ⟨Fin.append x z, hz⟩

/-- Subtype of integers strictly greater than $1$, modeled as `{x : ℕ+ // 1 < x}`. -/
abbrev GtOne : Type := {x : ℕ+ // 1 < x}

/-- A $k$-ary relation $R \subseteq \mathbb{N}_{>1}^k$ is Diophantine definable in
$\tilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$ if there exist
$n \in \mathbb{N}$ and a finite list $S$ of atomic `powerCircuitLang`-formulas in $k + n$
variables whose existential projection over witnesses $x_1, \dots, x_n \in \mathbb{N}_{>0}$ agrees
with $R$ on all inputs $a_1, \dots, a_k \in \mathbb{N}_{>1}$. -/
def IsGtOneDiophantineRel {k : ℕ} (R : Set (Fin k → {x : ℕ+ // 1 < x})) : Prop :=
  ∃ (n : ℕ) (S : List (powerCircuitLang.Atom (k + n))),
    ∀ a : Fin k → {x : ℕ+ // 1 < x},
      a ∈ R ↔ ∃ x : Fin n → ℕ+, ∀ α ∈ S, α.Realize ℕ+ (Fin.append (fun i ↦ (a i).1) x)

theorem isGtOneDiophantineRel_def {k : ℕ} (R : Set (Fin k → {x : ℕ+ // 1 < x})) :
    IsGtOneDiophantineRel R = (∃ (n : ℕ) (S : List (powerCircuitLang.Atom (k + n))),
      ∀ a : Fin k → {x : ℕ+ // 1 < x},
        a ∈ R ↔ ∃ x : Fin n → ℕ+, ∀ α ∈ S, α.Realize ℕ+ (Fin.append (fun i ↦ (a i).1) x)) := by rfl
@[grind =] theorem isGtOneDiophantineRel_iff {k : ℕ} {R : Set (Fin k → {x : ℕ+ // 1 < x})} :
    IsGtOneDiophantineRel R ↔ ∃ (n : ℕ) (S : List (powerCircuitLang.Atom (k + n))),
      ∀ a : Fin k → {x : ℕ+ // 1 < x},
        a ∈ R ↔ ∃ x : Fin n → ℕ+, ∀ α ∈ S, α.Realize ℕ+ (Fin.append (fun i ↦ (a i).1) x) := Iff.rfl

/-- A function $f : \mathbb{N}_{>1}^k \to \mathbb{N}_{>1}$ is Diophantine definable in $\tilde{N}$
if its graph in $\mathbb{N}_{>1}^{k + 1}$ satisfies `IsGtOneDiophantineRel`. -/
def IsGtOneDiophantineFun {k : ℕ} (f : (Fin k → {x : ℕ+ // 1 < x}) → {x : ℕ+ // 1 < x}) : Prop :=
  IsGtOneDiophantineRel
    {v : Fin (k + 1) → {x : ℕ+ // 1 < x} | v (Fin.last k) = f (fun i ↦ v i.castSucc)}
theorem isGtOneDiophantineFun_def {k : ℕ} (f : (Fin k → {x : ℕ+ // 1 < x}) → {x : ℕ+ // 1 < x}) :
    IsGtOneDiophantineFun f = IsGtOneDiophantineRel
      {v : Fin (k + 1) → {x : ℕ+ // 1 < x} | v (Fin.last k) = f (fun i ↦ v i.castSucc)} := by rfl
@[simp, grind =] theorem isGtOneDiophantineFun_iff {k : ℕ}
    {f : (Fin k → {x : ℕ+ // 1 < x}) → {x : ℕ+ // 1 < x}} :
    IsGtOneDiophantineFun f ↔ IsGtOneDiophantineRel
      {v : Fin (k + 1) → {x : ℕ+ // 1 < x} | v (Fin.last k) = f (fun i ↦ v i.castSucc)} := Iff.rfl

/-- A $\mathbb{N}_{>0}$-valued function $f : \mathbb{N}_{>1}^k \to \mathbb{N}_{>0}$ is Diophantine
definable in $\tilde{N}$ if its graph inside $\mathbb{N}_{>0}^{k + 1}$ (asserting $1 < v_i$ for
each input coordinate $i < k$ and $v_k = f(v_0, \dots, v_{k-1})$) is Diophantine definable on
`ℕ+`. -/
def IsGtOneToPNatDiophantineFun {k : ℕ} (f : (Fin k → {x : ℕ+ // 1 < x}) → ℕ+) : Prop :=
  powerCircuitLang.IsDiophantineDefinable ℕ+
    {v : Fin (k + 1) → ℕ+ |
      ∃ h : ∀ i : Fin k, 1 < v i.castSucc, v (Fin.last k) = f (fun i ↦ ⟨v i.castSucc, h i⟩)}
theorem isGtOneToPNatDiophantineFun_def {k : ℕ} (f : (Fin k → {x : ℕ+ // 1 < x}) → ℕ+) :
    IsGtOneToPNatDiophantineFun f = powerCircuitLang.IsDiophantineDefinable ℕ+
      {v : Fin (k + 1) → ℕ+ |
        ∃ h : ∀ i : Fin k, 1 < v i.castSucc, v (Fin.last k) = f (fun i ↦ ⟨v i.castSucc, h i⟩)} := by
  rfl
@[grind =] theorem isGtOneToPNatDiophantineFun_iff {k : ℕ} {f : (Fin k → {x : ℕ+ // 1 < x}) → ℕ+} :
    IsGtOneToPNatDiophantineFun f ↔ powerCircuitLang.IsDiophantineDefinable ℕ+
      {v : Fin (k + 1) → ℕ+ |
        ∃ h : ∀ i : Fin k, 1 < v i.castSucc, v (Fin.last k) = f (fun i ↦ ⟨v i.castSucc, h i⟩)} :=
  Iff.rfl

/-- Pure-equational Diophantine definability of $1 < x$ on $\mathbb{N}_{>0}$ in
`powerCircuitLang`, witnessed by $1 + z = x$. -/
theorem isEqDiophantineDefinable_gt_one :
    powerCircuitLang.IsEqDiophantineDefinable ℕ+ {v : Fin 1 → ℕ+ | 1 < v 0} := by
  refine ⟨1, [(pcAdd pcOne (pcVar (Fin.natAdd 1 0)), pcVar (Fin.castAdd 1 (0 : Fin 1)))],
    fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq, realize_pcAdd, realize_pcOne,
    realize_pcVar, Sum.elim_inr, Fin.append_left, Fin.append_right, pnat_lt_iff_exists_add_eq]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨x, hx⟩ ↦ ⟨x 0, hx⟩⟩

/-- Diophantine definability of $1 < x$ on $\mathbb{N}_{>0}$ in `powerCircuitLang`. -/
theorem isDiophantineDefinable_gt_one :
    powerCircuitLang.IsDiophantineDefinable ℕ+ {v : Fin 1 → ℕ+ | 1 < v 0} :=
  isEqDiophantineDefinable_gt_one.isDiophantineDefinable

private lemma isDiophantineDefinable_forall_gt_one :
    ∀ k : ℕ, powerCircuitLang.IsDiophantineDefinable ℕ+ {v : Fin k → ℕ+ | ∀ i, 1 < v i}
  | 0 => (isDiophantineDefinable_univ powerCircuitLang ℕ+ 0).congr fun _ ↦
      ⟨fun _ i ↦ i.elim0, fun _ ↦ Set.mem_univ _⟩
  | k + 1 =>
    (((isDiophantineDefinable_forall_gt_one k).preimage_terms fun i ↦ pcVar i.castSucc).inter
      (isDiophantineDefinable_gt_one.preimage_terms ![pcVar (Fin.last k)])).congr fun v ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, realize_pcVar, Sum.elim_inr,
        Matrix.cons_val_zero]
      exact ⟨fun ⟨hinit, hlast⟩ ↦ Fin.lastCases hlast hinit,
        fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last k)⟩⟩

/-- Equivalence between $\mathbb{N}_{>1}$-restricted Diophantine definability of
$R \subseteq \mathbb{N}_{>1}^k$ and full-carrier Diophantine definability on `ℕ+` of the embedded
relation $\{v \in \mathbb{N}_{>0}^k : (\forall i,\, 1 < v_i) \wedge v \in R\}$. -/
theorem isGtOneDiophantineRel_iff_isDiophantineDefinable {k : ℕ}
    (R : Set (Fin k → {x : ℕ+ // 1 < x})) :
    IsGtOneDiophantineRel R ↔ powerCircuitLang.IsDiophantineDefinable ℕ+
      {v : Fin k → ℕ+ | ∃ h : ∀ i : Fin k, 1 < v i, (fun i ↦ ⟨v i, h i⟩) ∈ R} := by
  refine ⟨fun ⟨n, S, hS⟩ ↦ ?_, fun ⟨n, S, hS⟩ ↦ ⟨n, S, fun a ↦ ?_⟩⟩
  · have hR₀ : powerCircuitLang.IsDiophantineDefinable ℕ+
        {v : Fin k → ℕ+ | ∃ x : Fin n → ℕ+, ∀ α ∈ S, α.Realize ℕ+ (Fin.append v x)} :=
      ⟨n, S, fun _ ↦ Iff.rfl⟩
    exact ((isDiophantineDefinable_forall_gt_one k).inter hR₀).congr fun v ↦
      ⟨fun ⟨hv, hx⟩ ↦ ⟨hv, (hS fun i ↦ ⟨v i, hv i⟩).mpr hx⟩,
        fun ⟨hv, hmem⟩ ↦ ⟨hv, (hS fun i ↦ ⟨v i, hv i⟩).mp hmem⟩⟩
  · exact Iff.trans ⟨fun h ↦ ⟨fun i ↦ (a i).2, h⟩, fun ⟨_, h⟩ ↦ h⟩ (hS fun i ↦ (a i).1)

/-- A function $f : \mathbb{N}_{>1}^k \to \mathbb{N}_{>1}$ satisfies `IsGtOneDiophantineFun`
iff its embedded graph in $\mathbb{N}_{>0}^{k + 1}$ is Diophantine definable on `ℕ+`. -/
theorem isGtOneDiophantineFun_iff_isDiophantineDefinable_graph {k : ℕ}
    (f : (Fin k → {x : ℕ+ // 1 < x}) → {x : ℕ+ // 1 < x}) :
    IsGtOneDiophantineFun f ↔ powerCircuitLang.IsDiophantineDefinable ℕ+
      {v : Fin (k + 1) → ℕ+ |
        ∃ h : ∀ i : Fin k, 1 < v i.castSucc,
          v (Fin.last k) = (f (fun i ↦ ⟨v i.castSucc, h i⟩)).1} := by
  rw [isGtOneDiophantineFun_iff, isGtOneDiophantineRel_iff_isDiophantineDefinable]
  refine isDiophantineDefinable_congr fun v ↦ ?_
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, hEq⟩ ↦ ⟨fun i ↦ h i.castSucc, congrArg Subtype.val hEq⟩, fun ⟨h, hEq⟩ ↦
    ⟨Fin.lastCases (hEq.symm ▸ (f (fun i ↦ ⟨v i.castSucc, h i⟩)).2) h, Subtype.ext hEq⟩⟩

private lemma isGtOneDiophantineRel_of_isDiophantineDefinable {k : ℕ} {R : Set (Fin k → ℕ+)}
    (h : powerCircuitLang.IsDiophantineDefinable ℕ+ R) :
    IsGtOneDiophantineRel {a : Fin k → {x : ℕ+ // 1 < x} | (fun i ↦ (a i).1) ∈ R} :=
  let ⟨n, S, hS⟩ := h; ⟨n, S, fun a ↦ hS (fun i ↦ (a i).1)⟩

/-! ### 3. Diophantine Definability of Divisibility, Order, Logarithm, Squaring, and Product -/

/-- Pure-equational Diophantine definability of divisibility $x \mid y$ on $\mathbb{N}_{>0}$ in
`powerCircuitLang`, witnessed by $2^y + z = z \cdot 2^x + 1$. -/
theorem isEqDiophantineDefinable_dvd :
    powerCircuitLang.IsEqDiophantineDefinable ℕ+ {v : Fin 2 → ℕ+ | (v 0 : ℕ) ∣ (v 1 : ℕ)} := by
  refine ⟨1, [(pcAdd (pcTwoPow (pcVar (Fin.castAdd 1 (1 : Fin 2)))) (pcVar (Fin.natAdd 2 0)),
      pcAdd (pcPowOp (pcVar (Fin.natAdd 2 0)) (pcVar (Fin.castAdd 1 (0 : Fin 2)))) pcOne)],
    fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq, realize_pcAdd, realize_pcTwoPow,
    realize_pcVar, Sum.elim_inr, Fin.append_left, Fin.append_right, realize_pcPowOp, realize_pcOne,
    dvd_iff_exists_powerCircuitOp_eq]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨x, hx⟩ ↦ ⟨x 0, hx⟩⟩

/-- Diophantine definability of divisibility $x \mid y$ on $\mathbb{N}_{>0}$ in
`powerCircuitLang`. -/
theorem isDiophantineDefinable_dvd :
    powerCircuitLang.IsDiophantineDefinable ℕ+ {v : Fin 2 → ℕ+ | (v 0 : ℕ) ∣ (v 1 : ℕ)} :=
  isEqDiophantineDefinable_dvd.isDiophantineDefinable
/-- $\mathbb{N}_{>1}$-restricted Diophantine definability of divisibility $x \mid y$ in
$\tilde{N}$. -/
theorem isGtOneDiophantineRel_dvd :
    IsGtOneDiophantineRel {v : Fin 2 → {x : ℕ+ // 1 < x} | ((v 0).1 : ℕ) ∣ ((v 1).1 : ℕ)} :=
  isGtOneDiophantineRel_of_isDiophantineDefinable isDiophantineDefinable_dvd

/-- Pure-equational Diophantine definability of strict order $x < y$ on $\mathbb{N}_{>0}$ in
`powerCircuitLang`, witnessed by $x + z = y$. -/
theorem isEqDiophantineDefinable_lt :
    powerCircuitLang.IsEqDiophantineDefinable ℕ+ {v : Fin 2 → ℕ+ | v 0 < v 1} := by
  refine ⟨1, [(pcAdd (pcVar (Fin.castAdd 1 (0 : Fin 2))) (pcVar (Fin.natAdd 2 0)),
      pcVar (Fin.castAdd 1 (1 : Fin 2)))], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq, realize_pcAdd, realize_pcVar,
    Sum.elim_inr, Fin.append_left, Fin.append_right, pnat_lt_iff_exists_add_eq]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨x, hx⟩ ↦ ⟨x 0, hx⟩⟩
/-- Diophantine definability of strict order $x < y$ on $\mathbb{N}_{>0}$ in
`powerCircuitLang`. -/
theorem isDiophantineDefinable_lt :
    powerCircuitLang.IsDiophantineDefinable ℕ+ {v : Fin 2 → ℕ+ | v 0 < v 1} :=
  isEqDiophantineDefinable_lt.isDiophantineDefinable
/-- $\mathbb{N}_{>1}$-restricted Diophantine definability of strict order $x < y$ in $\tilde{N}$. -/
theorem isGtOneDiophantineRel_lt :
    IsGtOneDiophantineRel {v : Fin 2 → {x : ℕ+ // 1 < x} | (v 0).1 < (v 1).1} :=
  isGtOneDiophantineRel_of_isDiophantineDefinable isDiophantineDefinable_lt

/-- Pure-equational Diophantine definability on `ℕ+` of the graph of the binary logarithm floor
$y = \lfloor \log_2 x \rfloor$ for $1 < x$, witnessed by $2^y + z_0 = x + 1$ and
$x + z_1 = 2^{y + 1}$. -/
theorem isEqDiophantineDefinable_floorLogTwoGraph :
    powerCircuitLang.IsEqDiophantineDefinable ℕ+
      {v : Fin 2 → ℕ+ | 1 < v 0 ∧ ((v 1 : ℕ) : ℤ) = ⌊Real.logb 2 ((v 0 : ℕ) : ℝ)⌋} := by
  refine ⟨2,
    [(pcAdd (pcTwoPow (pcVar (Fin.castAdd 2 (1 : Fin 2)))) (pcVar (Fin.natAdd 2 (0 : Fin 2))),
        pcAdd (pcVar (Fin.castAdd 2 (0 : Fin 2))) pcOne),
      (pcAdd (pcVar (Fin.castAdd 2 (0 : Fin 2))) (pcVar (Fin.natAdd 2 (1 : Fin 2))),
        pcTwoPow (pcAdd (pcVar (Fin.castAdd 2 (1 : Fin 2))) pcOne))], fun a ↦ ?_⟩
  rw [Set.mem_ofPred_eq, ← powerCircuitOp_le_and_lt_iff, pnat_le_iff_exists_add_eq_add_one,
    pnat_lt_iff_exists_add_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    realize_pcAdd, realize_pcTwoPow, realize_pcVar, Sum.elim_inr, Fin.append_left,
    Fin.append_right, realize_pcOne]
  exact ⟨fun ⟨⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩ ↦ ⟨![z₀, z₁], hz₀, hz₁⟩,
    fun ⟨x, hx₀, hx₁⟩ ↦ ⟨⟨x 0, hx₀⟩, ⟨x 1, hx₁⟩⟩⟩

/-- Diophantine definability on `ℕ+` of the graph of $y = \lfloor \log_2 x \rfloor$ for $1 < x$. -/
theorem isDiophantineDefinable_floorLogTwoGraph :
    powerCircuitLang.IsDiophantineDefinable ℕ+
      {v : Fin 2 → ℕ+ | 1 < v 0 ∧ ((v 1 : ℕ) : ℤ) = ⌊Real.logb 2 ((v 0 : ℕ) : ℝ)⌋} :=
  isEqDiophantineDefinable_floorLogTwoGraph.isDiophantineDefinable
/-- Diophantine definability of $x \mapsto \lfloor \log_2 x \rfloor$ as a function
$\mathbb{N}_{>1} \to \mathbb{N}_{>0}$ (`IsGtOneToPNatDiophantineFun`). -/
theorem isGtOneToPNatDiophantineFun_floorLogTwo :
    IsGtOneToPNatDiophantineFun
      (fun v : Fin 1 → {x : ℕ+ // 1 < x} ↦ floorLogTwoGtOne (v 0)) := by
  rw [isGtOneToPNatDiophantineFun_iff]
  refine isDiophantineDefinable_floorLogTwoGraph.congr fun v ↦ ?_
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hv0, hlog⟩ ↦ ⟨fun i ↦ by fin_cases i; exact hv0, ?_⟩, fun ⟨hv, hEq⟩ ↦ ?_⟩
  · rwa [← coe_inj, ← Nat.cast_inj (R := ℤ), intCast_floorLogTwoGtOne]
  · refine ⟨hv 0, ?_⟩; have hEq' : v 1 = floorLogTwoGtOne ⟨v 0, hv 0⟩ := hEq
    rw [hEq', intCast_floorLogTwoGtOne]
/-- Counterexample showing that $x \mapsto \lfloor \log_2 x \rfloor$ on $\mathbb{N}_{>1}$ does not
take all values in $\mathbb{N}_{>1}$: at $x = 2$, $\lfloor \log_2 2 \rfloor = 1 \ngtr 1$. -/
theorem not_forall_one_lt_floorLogTwoGtOne :
    ¬ ∀ x : {x : ℕ+ // 1 < x}, 1 < floorLogTwoGtOne x :=
  fun h ↦ not_one_lt_floorLogTwoGtOne_two (h ⟨2, by decide⟩)

/-- Squaring operation $x \mapsto x^2$ on $\mathbb{N}_{>1}$. -/
def sqGtOne (x : {x : ℕ+ // 1 < x}) : {x : ℕ+ // 1 < x} :=
  ⟨x.1 * x.1, by rw [← coe_lt_coe, mul_coe, one_coe]; have hx : 2 ≤ (x.1 : ℕ) := x.2; nlinarith⟩
theorem sqGtOne_def (x : {x : ℕ+ // 1 < x}) :
    sqGtOne x = ⟨x.1 * x.1, by
      rw [← coe_lt_coe, mul_coe, one_coe]; have hx : 2 ≤ (x.1 : ℕ) := x.2; nlinarith⟩ := by rfl
@[simp, grind =] theorem val_sqGtOne (x : {x : ℕ+ // 1 < x}) : (sqGtOne x).1 = x.1 * x.1 := by rfl

private def sqEqList :
    List (powerCircuitLang.Term (Empty ⊕ Fin (2 + 11)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (2 + 11))) :=
  let x := pcVar (Fin.castAdd 11 (0 : Fin 2)); let y := pcVar (Fin.castAdd 11 (1 : Fin 2))
  let w (j : Fin 11) := pcVar (Fin.natAdd 2 j)
  [(pcAdd (pcTwoPow (w 0)) (w 2), pcAdd x pcOne), (pcAdd x (w 3), pcTwoPow (pcAdd (w 0) pcOne)),
    (pcAdd (pcTwoPow (w 1)) (w 4), pcAdd y pcOne), (pcAdd y (w 5), pcTwoPow (pcAdd (w 1) pcOne)),
    (pcAdd (w 1) (w 6), pcAdd (pcAdd (pcAdd (w 0) (w 0)) pcOne) pcOne),
    (pcAdd (pcTwoPow (pcAdd y x)) (w 7), pcAdd (pcPowOp (w 7) x) pcOne),
    (pcAdd (pcTwoPow (pcAdd y x)) (w 8), pcAdd (pcPowOp (w 8) (pcAdd x pcOne)) pcOne),
    (pcAdd (pcTwoPow (pcAdd (pcAdd y x) x)) (w 9),
      pcAdd (pcPowOp (w 9) (pcAdd (pcAdd x pcOne) pcOne)) pcOne),
    (pcAdd (pcTwoPow (pcAdd (pcAdd (pcAdd y x) x) x)) (w 10),
      pcAdd (pcPowOp (w 10) (pcAdd (pcAdd (pcAdd x pcOne) pcOne) pcOne)) pcOne)]

private lemma sqEqList_spec (a : Fin 2 → ℕ+) :
    (1 < a 0 ∧ a 1 = a 0 * a 0) ↔ ∃ u : Fin 11 → ℕ+, ∀ eq ∈ sqEqList,
      eq.1.realize (Sum.elim Empty.elim (Fin.append a u)) =
        eq.2.realize (Sum.elim Empty.elim (Fin.append a u)) := by
  rw [← sq_characterization_iff (a 0) (a 1)]
  have hc1 : (a 0 : ℕ) + 1 ∣ ((a 1 + a 0 : ℕ+) : ℕ) ↔
      (((a 0 + 1 : ℕ+) : ℕ) ∣ ((a 1 + a 0 : ℕ+) : ℕ)) := by simp only [add_coe, one_coe]
  have hc2 : (a 0 : ℕ) + 2 ∣ (a 1 : ℕ) + 2 * (a 0 : ℕ) ↔
      (((a 0 + 1 + 1 : ℕ+) : ℕ) ∣ ((a 1 + a 0 + a 0 : ℕ+) : ℕ)) := by
    rw [show ((a 0 + 1 + 1 : ℕ+) : ℕ) = (a 0 : ℕ) + 2 by simp only [add_coe, one_coe],
      show ((a 1 + a 0 + a 0 : ℕ+) : ℕ) = (a 1 : ℕ) + 2 * (a 0 : ℕ) by simp only [add_coe]; ring]
  have hc3 : (a 0 : ℕ) + 3 ∣ (a 1 : ℕ) + 3 * (a 0 : ℕ) ↔
      (((a 0 + 1 + 1 + 1 : ℕ+) : ℕ) ∣ ((a 1 + a 0 + a 0 + a 0 : ℕ+) : ℕ)) := by
    rw [show ((a 0 + 1 + 1 + 1 : ℕ+) : ℕ) = (a 0 : ℕ) + 3 by simp only [add_coe, one_coe],
      show ((a 1 + a 0 + a 0 + a 0 : ℕ+) : ℕ) = (a 1 : ℕ) + 3 * (a 0 : ℕ) by
        simp only [add_coe]; ring]
  dsimp only [sqEqList]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    realize_pcAdd, realize_pcTwoPow, realize_pcPowOp, realize_pcVar, realize_pcOne, Sum.elim_inr,
    Fin.append_left, Fin.append_right]
  rw [memMultipleConsecSet_iff, sqFilterPred_iff, hc1, hc2, hc3]
  simp only [pnat_le_iff_exists_add_eq_add_one, pnat_lt_iff_exists_add_eq,
    dvd_iff_exists_powerCircuitOp_eq]
  exact ⟨fun ⟨lx, ly, ⟨⟨z₂, h₂⟩, ⟨z₃, h₃⟩⟩, ⟨⟨z₄, h₄⟩, ⟨z₅, h₅⟩⟩, ⟨z₆, h₆⟩,
      ⟨⟨z₇, h₇⟩, ⟨z₈, h₈⟩⟩, ⟨⟨z₉, h₉⟩, ⟨z₁₀, h₁₀⟩⟩⟩ ↦
      ⟨![lx, ly, z₂, z₃, z₄, z₅, z₆, z₇, z₈, z₉, z₁₀], h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩,
    fun ⟨u, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ ↦
      ⟨u 0, u 1, ⟨⟨u 2, h₂⟩, ⟨u 3, h₃⟩⟩, ⟨⟨u 4, h₄⟩, ⟨u 5, h₅⟩⟩, ⟨u 6, h₆⟩,
        ⟨⟨u 7, h₇⟩, ⟨u 8, h₈⟩⟩, ⟨⟨u 9, h₉⟩, ⟨u 10, h₁₀⟩⟩⟩⟩

/-- Pure-equational Diophantine definability on `ℕ+` of the squaring graph
$\{(x, y) \in \mathbb{N}_{>0}^2 : 1 < x \wedge y = x^2\}$. -/
theorem isEqDiophantineDefinable_sqGraph :
    powerCircuitLang.IsEqDiophantineDefinable ℕ+
      {v : Fin 2 → ℕ+ | 1 < v 0 ∧ v 1 = v 0 * v 0} := ⟨11, sqEqList, sqEqList_spec⟩
/-- Diophantine definability on `ℕ+` of the squaring graph
$\{(x, y) \in \mathbb{N}_{>0}^2 : 1 < x \wedge y = x^2\}$. -/
theorem isDiophantineDefinable_sqGraph :
    powerCircuitLang.IsDiophantineDefinable ℕ+
      {v : Fin 2 → ℕ+ | 1 < v 0 ∧ v 1 = v 0 * v 0} :=
  isEqDiophantineDefinable_sqGraph.isDiophantineDefinable
/-- Diophantine definability of squaring `sqGtOne` on $\mathbb{N}_{>1}$ in $\tilde{N}$. -/
theorem isGtOneDiophantineFun_sq :
    IsGtOneDiophantineFun (fun v : Fin 1 → {x : ℕ+ // 1 < x} ↦ sqGtOne (v 0)) := by
  rw [isGtOneDiophantineFun_iff_isDiophantineDefinable_graph]
  refine isDiophantineDefinable_sqGraph.congr fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, val_sqGtOne]
  exact ⟨fun ⟨hv0, hv1⟩ ↦ ⟨fun i ↦ by fin_cases i; exact hv0, hv1⟩, fun ⟨hv, hv1⟩ ↦ ⟨hv 0, hv1⟩⟩

/-- Multiplication operation $(x, y) \mapsto x y$ on $\mathbb{N}_{>1}$. -/
def mulGtOne (x y : {x : ℕ+ // 1 < x}) : {x : ℕ+ // 1 < x} :=
  ⟨x.1 * y.1, by
    rw [← coe_lt_coe, mul_coe, one_coe]
    have hx : 2 ≤ (x.1 : ℕ) := x.2; have hy : 2 ≤ (y.1 : ℕ) := y.2; nlinarith⟩
theorem mulGtOne_def (x y : {x : ℕ+ // 1 < x}) :
    mulGtOne x y = ⟨x.1 * y.1, by
      rw [← coe_lt_coe, mul_coe, one_coe]
      have hx : 2 ≤ (x.1 : ℕ) := x.2; have hy : 2 ≤ (y.1 : ℕ) := y.2; nlinarith⟩ := by rfl
@[simp, grind =] theorem val_mulGtOne (x y : {x : ℕ+ // 1 < x}) :
    (mulGtOne x y).1 = x.1 * y.1 := by rfl

/-- Number of existential witness variables (`36`) in the pure-equational system
`mulGraphEqList` defining $\{(x, y, z) \in \mathbb{N}_{>0}^3 : 1 < x \wedge 1 < y \wedge
z = x y\}$. -/
def mulGraphWitnessArity : ℕ := 36
theorem mulGraphWitnessArity_def : mulGraphWitnessArity = 36 := by rfl

private def embedSqSubst (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin (3 + 36)))
    (off : ℕ) (hoff : 3 + off + 11 ≤ 36) :
    Empty ⊕ Fin (2 + 11) → powerCircuitLang.Term (Empty ⊕ Fin (3 + 36)) :=
  Sum.elim Empty.elim <|
    Fin.addCases ![t₁, t₂] fun j ↦ pcVar (Fin.natAdd 3 ⟨3 + off + j.val, by omega⟩)
private def embedSqEqs (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin (3 + 36)))
    (off : ℕ) (hoff : 3 + off + 11 ≤ 36) :
    List (powerCircuitLang.Term (Empty ⊕ Fin (3 + 36)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (3 + 36))) :=
  sqEqList.map fun p ↦ (p.1.subst (embedSqSubst t₁ t₂ off hoff),
    p.2.subst (embedSqSubst t₁ t₂ off hoff))
private def subSqEnv (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin (3 + 36)))
    (off : ℕ) (hoff : 3 + off + 11 ≤ 36) (a : Fin 3 → ℕ+) (w : Fin 36 → ℕ+) : Fin (2 + 11) → ℕ+ :=
  Fin.append ![t₁.realize (Sum.elim Empty.elim (Fin.append a w)),
    t₂.realize (Sum.elim Empty.elim (Fin.append a w))]
    (fun j : Fin 11 ↦ w ⟨3 + off + j.val, by omega⟩)

private lemma embedSqEqs_realize_iff (t₁ t₂ : powerCircuitLang.Term (Empty ⊕ Fin (3 + 36)))
    (off : ℕ) (hoff : 3 + off + 11 ≤ 36) (a : Fin 3 → ℕ+) (w : Fin 36 → ℕ+) :
    (∀ eq ∈ embedSqEqs t₁ t₂ off hoff,
      eq.1.realize (Sum.elim Empty.elim (Fin.append a w)) =
        eq.2.realize (Sum.elim Empty.elim (Fin.append a w))) ↔
      ∀ eq ∈ sqEqList,
        eq.1.realize (Sum.elim Empty.elim (subSqEnv t₁ t₂ off hoff a w)) =
          eq.2.realize (Sum.elim Empty.elim (subSqEnv t₁ t₂ off hoff a w)) := by
  have hval : ∀ q : powerCircuitLang.Term (Empty ⊕ Fin (2 + 11)),
      (q.subst (embedSqSubst t₁ t₂ off hoff)).realize (Sum.elim Empty.elim (Fin.append a w)) =
        q.realize (Sum.elim Empty.elim (subSqEnv t₁ t₂ off hoff a w)) := fun q ↦ by
    rw [Term.realize_subst]; congr 1; ext (e | u)
    · exact e.elim
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · simp only [subSqEnv, embedSqSubst, Sum.elim_inr, Fin.addCases_left, Fin.append_left]
        fin_cases i <;> rfl
      · simp only [subSqEnv, embedSqSubst, Sum.elim_inr, Fin.addCases_right, realize_pcVar,
          Fin.append_right]
  simp only [embedSqEqs, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hval]

private def mulGraphEqListAux :
    List (powerCircuitLang.Term (Empty ⊕ Fin (3 + 36)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (3 + 36))) :=
  let x := pcVar (Fin.castAdd 36 (0 : Fin 3)); let y := pcVar (Fin.castAdd 36 (1 : Fin 3))
  let z := pcVar (Fin.castAdd 36 (2 : Fin 3)); let sx := pcVar (Fin.natAdd 3 ⟨0, by decide⟩)
  let sy := pcVar (Fin.natAdd 3 ⟨1, by decide⟩); let sxy := pcVar (Fin.natAdd 3 ⟨2, by decide⟩)
  (pcAdd (pcAdd (pcAdd z z) sx) sy, sxy) ::
    (embedSqEqs x sx 0 (by decide) ++ embedSqEqs y sy 11 (by decide) ++
      embedSqEqs (pcAdd x y) sxy 22 (by decide))

private lemma mulGraphEqListAux_spec (a : Fin 3 → ℕ+) :
    (1 < a 0 ∧ 1 < a 1 ∧ a 2 = a 0 * a 1) ↔ ∃ w : Fin 36 → ℕ+, ∀ eq ∈ mulGraphEqListAux,
      eq.1.realize (Sum.elim Empty.elim (Fin.append a w)) =
        eq.2.realize (Sum.elim Empty.elim (Fin.append a w)) := by
  rw [← mul_characterization_iff (a 0) (a 1) (a 2)]; constructor
  · rintro ⟨sx, sy, sxy, hsx, hsy, hsxy, hpol⟩
    obtain ⟨w₁, hw₁⟩ := (sqEqList_spec ![a 0, sx]).mp hsx
    obtain ⟨w₂, hw₂⟩ := (sqEqList_spec ![a 1, sy]).mp hsy
    obtain ⟨w₃, hw₃⟩ := (sqEqList_spec ![a 0 + a 1, sxy]).mp hsxy
    let w : Fin 36 → ℕ+ := fun k ↦
      if k.val = 0 then sx else if k.val = 1 then sy else if k.val = 2 then sxy
      else if hk3 : k.val < 14 then w₁ ⟨k.val - 3, by omega⟩
      else if hk4 : k.val < 25 then w₂ ⟨k.val - 14, by omega⟩
      else w₃ ⟨k.val - 25, by omega⟩
    have hw_0 : w ⟨0, by decide⟩ = sx := rfl
    have hw_1 : w ⟨1, by decide⟩ = sy := rfl
    have hw_2 : w ⟨2, by decide⟩ = sxy := rfl
    have hw_b1 : (fun j : Fin 11 ↦ w ⟨3 + 0 + j.val, by omega⟩) = w₁ := by
      ext j; dsimp only [w]; split_ifs <;>
        first | omega | exact congrArg w₁ (Fin.ext (by dsimp only; omega))
    have hw_b2 : (fun j : Fin 11 ↦ w ⟨3 + 11 + j.val, by omega⟩) = w₂ := by
      ext j; dsimp only [w]; split_ifs <;>
        first | omega | exact congrArg w₂ (Fin.ext (by dsimp only; omega))
    have hw_b3 : (fun j : Fin 11 ↦ w ⟨3 + 22 + j.val, by omega⟩) = w₃ := by
      ext j; dsimp only [w]; split_ifs <;>
        first | omega | exact congrArg w₃ (Fin.ext (by dsimp only; omega))
    refine ⟨w, ?_⟩; dsimp only [mulGraphEqListAux]
    simp only [List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq,
      embedSqEqs_realize_iff]
    exact ⟨by simp only [realize_pcAdd, realize_pcVar, Sum.elim_inr, Fin.append_left,
        Fin.append_right, hw_0, hw_1, hw_2, hpol],
      ⟨by simpa only [subSqEnv, realize_pcVar, Sum.elim_inr, Fin.append_left, Fin.append_right,
          hw_0, hw_b1] using hw₁,
       by simpa only [subSqEnv, realize_pcVar, Sum.elim_inr, Fin.append_left, Fin.append_right,
          hw_1, hw_b2] using hw₂⟩,
       by simpa only [subSqEnv, realize_pcAdd, realize_pcVar, Sum.elim_inr, Fin.append_left,
          Fin.append_right, hw_2, hw_b3] using hw₃⟩
  · rintro ⟨w, hw⟩; dsimp only [mulGraphEqListAux] at hw
    simp only [List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq,
      embedSqEqs_realize_iff] at hw
    rcases hw with ⟨hpol, ⟨hb₁, hb₂⟩, hb₃⟩
    simp only [subSqEnv, realize_pcAdd, realize_pcVar, Sum.elim_inr, Fin.append_left,
      Fin.append_right] at hpol hb₁ hb₂ hb₃
    exact ⟨w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩,
      (sqEqList_spec ![a 0, w ⟨0, by decide⟩]).mpr ⟨_, hb₁⟩,
      (sqEqList_spec ![a 1, w ⟨1, by decide⟩]).mpr ⟨_, hb₂⟩,
      (sqEqList_spec ![a 0 + a 1, w ⟨2, by decide⟩]).mpr ⟨_, hb₃⟩, hpol⟩

/-- Concrete pure-equational system in $3 + \mathrm{mulGraphWitnessArity}$ variables over
`powerCircuitLang` defining $\{(x, y, z) \in \mathbb{N}_{>0}^3 : 1 < x \wedge 1 < y \wedge
z = x y\}$ via polarization $z + z + x^2 + y^2 = (x + y)^2$ and three embedded squaring systems. -/
def mulGraphEqList :
    List (powerCircuitLang.Term (Empty ⊕ Fin (3 + mulGraphWitnessArity)) ×
      powerCircuitLang.Term (Empty ⊕ Fin (3 + mulGraphWitnessArity))) := mulGraphEqListAux

/-- Exactness of `mulGraphEqList`: a triple $(a_0, a_1, a_2) \in \mathbb{N}_{>0}^3$ satisfies
$1 < a_0 \wedge 1 < a_1 \wedge a_2 = a_0 a_1$ iff $(a_0, a_1, a_2)$ extends to a witness tuple
`w : Fin mulGraphWitnessArity → ℕ+` solving every formal equation in `mulGraphEqList`. -/
theorem mulGraphEqList_spec (a : Fin 3 → ℕ+) :
    (1 < a 0 ∧ 1 < a 1 ∧ a 2 = a 0 * a 1) ↔ ∃ w : Fin mulGraphWitnessArity → ℕ+,
      ∀ eq ∈ mulGraphEqList, eq.1.realize (Sum.elim Empty.elim (Fin.append a w)) =
        eq.2.realize (Sum.elim Empty.elim (Fin.append a w)) := mulGraphEqListAux_spec a

/-- Relabeling `mulGraphEqList` along `Fin.addCases aIdx wIdx` evaluates under `env`
identically to `Fin.append (env ∘ aIdx) (env ∘ wIdx)`. -/
theorem mulGraphEqList_relabel_iff {N : ℕ} (aIdx : Fin 3 → Fin N)
    (wIdx : Fin mulGraphWitnessArity → Fin N) (env : Fin N → ℕ+) :
    (∀ eq ∈ mulGraphEqList,
      (eq.1.relabel (Sum.map id (Fin.addCases aIdx wIdx))).realize (Sum.elim Empty.elim env) =
        (eq.2.relabel (Sum.map id (Fin.addCases aIdx wIdx))).realize (Sum.elim Empty.elim env)) ↔
      ∀ eq ∈ mulGraphEqList,
        eq.1.realize (Sum.elim Empty.elim (Fin.append (env ∘ aIdx) (env ∘ wIdx))) =
          eq.2.realize (Sum.elim Empty.elim (Fin.append (env ∘ aIdx) (env ∘ wIdx))) := by
  have hrel : ∀ t : powerCircuitLang.Term (Empty ⊕ Fin (3 + mulGraphWitnessArity)),
      (t.relabel (Sum.map id (Fin.addCases aIdx wIdx))).realize (Sum.elim Empty.elim env) =
        t.realize (Sum.elim Empty.elim (Fin.append (env ∘ aIdx) (env ∘ wIdx))) := fun t ↦ by
    rw [Term.realize_relabel]; congr 1; ext (e | u) <;>
      [exact e.elim; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) u]
  exact forall₂_congr fun eq _ ↦ by rw [hrel, hrel]

/-- Pure-equational Diophantine definability on `ℕ+` of the multiplication graph
$\{(x, y, z) \in \mathbb{N}_{>0}^3 : 1 < x \wedge 1 < y \wedge z = x y\}$. -/
theorem isEqDiophantineDefinable_mulGraph :
    powerCircuitLang.IsEqDiophantineDefinable ℕ+
      {v : Fin 3 → ℕ+ | 1 < v 0 ∧ 1 < v 1 ∧ v 2 = v 0 * v 1} :=
  ⟨mulGraphWitnessArity, mulGraphEqList, mulGraphEqList_spec⟩
/-- Diophantine definability on `ℕ+` of the multiplication graph
$\{(x, y, z) \in \mathbb{N}_{>0}^3 : 1 < x \wedge 1 < y \wedge z = x y\}$. -/
theorem isDiophantineDefinable_mulGraph :
    powerCircuitLang.IsDiophantineDefinable ℕ+
      {v : Fin 3 → ℕ+ | 1 < v 0 ∧ 1 < v 1 ∧ v 2 = v 0 * v 1} :=
  isEqDiophantineDefinable_mulGraph.isDiophantineDefinable
/-- Diophantine definability of multiplication `mulGtOne` on $\mathbb{N}_{>1}$ in $\tilde{N}$. -/
theorem isGtOneDiophantineFun_mul :
    IsGtOneDiophantineFun (fun v : Fin 2 → {x : ℕ+ // 1 < x} ↦ mulGtOne (v 0) (v 1)) := by
  rw [isGtOneDiophantineFun_iff_isDiophantineDefinable_graph]
  refine isDiophantineDefinable_mulGraph.congr fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, val_mulGtOne]
  exact ⟨fun ⟨hv0, hv1, hv2⟩ ↦ ⟨fun i ↦ by fin_cases i <;> [exact hv0; exact hv1], hv2⟩,
    fun ⟨hv, hv2⟩ ↦ ⟨hv 0, hv 1, hv2⟩⟩

end Papers.arxiv_2601_00835

end
