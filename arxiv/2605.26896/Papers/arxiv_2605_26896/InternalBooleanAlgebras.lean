module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michel Viana Smykalla and Hugo Luiz Mariano,
"Relating forcing relations", arXiv:2605.26896v1 (2026-05-26), https://arxiv.org/abs/2605.26896v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2605.26896/README.md.
-/

public import «Papers».arxiv_2605_26896.DenseMorphisms

/-!
# Internal Complete Boolean Algebras and Regular Open Completions in Transitive Models

Internal `M`-complete Boolean algebras (`IsModelCBA`) and the canonical regular open
completion `roSet` inside any transitive `ZF` model `M` (supporting `Lemma canonicaldensemorphism`,
`main.tex` L304–357, and Boolean-valued forcing over `M`).

## Main declarations

- `IsModelLUB`, `IsModelGLB`, `IsModelCBA`: internal `M`-complete Boolean
  algebras `(bSet, leB, bZero, bOne)` inside a transitive `ZF` model `M`.
- `bPoset`, `bPosLe`, `bSup`, `bInf`, `bAdd`,
  `bMul`, `bNeg`, `bHimp`, `bBihimp`: definable Boolean operations
  on `(bSet, leB, bZero, bOne)`, with Boolean adjunction `bMul_le_iff_le_bHimp` and
  infinite distributivity `bMul_bSup_eq`.
- `roCompl`, `roReg`, `roSet`, `roLe`, `toRoSet`,
  `toRoSetMap`, `isModelCBA_roSet`, `isZFDenseMorphism_toRoSetMap`:
  construction of the regular open completion `roSet M pSet leSet ∈ M` and the canonical dense
  morphism `toRoSetMap M pSet leSet ∈ M` from `(pSet, leSet, one)` into `roSet \ {∅}`.
- `omegaDualLe_roSet_nontrivial`: concrete intended-domain witness inside `Set.univ` for
  `(ω, ≥, 0)`.

## Source correspondence

- `main.tex` (`arXiv:2605.26896`):
  - `Def \ref{densemorphism}` (L294–302) and `Lemma \ref{canonicaldensemorphism}` (L304–351):
    `isModelCBA_roSet`, `roZero_ne_roOne`, `isZFDenseMorphism_toRoSetMap`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open ZFClass ZFSet Forcing

universe u


section InternalCBA

/-- Predicate expressing that `s ∈ bSet` is the least upper bound of `S` in `(bSet, leB)`. -/
def IsModelLUB (bSet leB S s : ZFSet.{u}) : Prop :=
  s ∈ bSet ∧ (∀ x ∈ S, ZFSet.pair x s ∈ leB) ∧
    ∀ u ∈ bSet, (∀ x ∈ S, ZFSet.pair x u ∈ leB) → ZFSet.pair s u ∈ leB

/-- Predicate expressing that `m ∈ bSet` is the greatest lower bound of `S` in `(bSet, leB)`. -/
def IsModelGLB (bSet leB S m : ZFSet.{u}) : Prop :=
  m ∈ bSet ∧ (∀ x ∈ S, ZFSet.pair m x ∈ leB) ∧
    ∀ u ∈ bSet, (∀ x ∈ S, ZFSet.pair u x ∈ leB) → ZFSet.pair u m ∈ leB

/-- Predicate expressing that `(bSet, leB, bZero, bOne)` is an `M`-complete Boolean algebra inside
the transitive ZF model `M` (every `M`-subset `S ∈ M` of `bSet` has a least upper bound in `bSet`,
with binary meets, joins, distributivity, and complements). -/
def IsModelCBA (M : ZFClass.{u}) (bSet leB bZero bOne : ZFSet.{u}) : Prop :=
  bSet ∈ M ∧ leB ∈ M ∧ bZero ∈ bSet ∧ bOne ∈ bSet ∧
  ZFSet.IsZFForcingPoset bSet leB bOne ∧
  (∀ a ∈ bSet, ∀ b ∈ bSet, ZFSet.pair a b ∈ leB → ZFSet.pair b a ∈ leB → a = b) ∧
  (∀ a ∈ bSet, ZFSet.pair bZero a ∈ leB) ∧
  (∀ S ∈ M, S ⊆ bSet → ∃ s ∈ bSet, IsModelLUB bSet leB S s) ∧
  (∀ a ∈ bSet, ∀ b ∈ bSet, ∃ m ∈ bSet,
    ZFSet.pair m a ∈ leB ∧ ZFSet.pair m b ∈ leB ∧
    ∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u b ∈ leB → ZFSet.pair u m ∈ leB) ∧
  (∀ a ∈ bSet, ∀ b ∈ bSet, ∃ j ∈ bSet,
    ZFSet.pair a j ∈ leB ∧ ZFSet.pair b j ∈ leB ∧
    ∀ u ∈ bSet, ZFSet.pair a u ∈ leB → ZFSet.pair b u ∈ leB → ZFSet.pair j u ∈ leB) ∧
  (∀ a ∈ bSet, ∀ b ∈ bSet, ∀ c ∈ bSet, ∀ bc ∈ bSet,
    (ZFSet.pair b bc ∈ leB ∧ ZFSet.pair c bc ∈ leB ∧
      ∀ u ∈ bSet, ZFSet.pair b u ∈ leB → ZFSet.pair c u ∈ leB → ZFSet.pair bc u ∈ leB) →
    ∀ abc ∈ bSet,
    (ZFSet.pair abc a ∈ leB ∧ ZFSet.pair abc bc ∈ leB ∧
      ∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u bc ∈ leB → ZFSet.pair u abc ∈ leB) →
    ∀ ab ∈ bSet,
    (ZFSet.pair ab a ∈ leB ∧ ZFSet.pair ab b ∈ leB ∧
      ∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u b ∈ leB → ZFSet.pair u ab ∈ leB) →
    ∀ ac ∈ bSet,
    (ZFSet.pair ac a ∈ leB ∧ ZFSet.pair ac c ∈ leB ∧
      ∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u c ∈ leB → ZFSet.pair u ac ∈ leB) →
    ∀ abac ∈ bSet,
    (ZFSet.pair ab abac ∈ leB ∧ ZFSet.pair ac abac ∈ leB ∧
      ∀ u ∈ bSet, ZFSet.pair ab u ∈ leB → ZFSet.pair ac u ∈ leB → ZFSet.pair abac u ∈ leB) →
    ZFSet.pair abc abac ∈ leB) ∧
  (∀ a ∈ bSet, ∃ c ∈ bSet,
    (∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u c ∈ leB → u = bZero) ∧
    (∀ v ∈ bSet, ZFSet.pair a v ∈ leB → ZFSet.pair c v ∈ leB → v = bOne))

section CBAConstants

variable {M : ZFClass.{u}} {bSet leB bZero bOne : ZFSet.{u}}

/-- The forcing poset `(bSet \ {bZero}, leB ↾, bOne)` associated to a nontrivial CBA in `M`. -/
noncomputable def bPoset (bSet bZero : ZFSet.{u}) : ZFSet.{u} :=
  bSet.sep (· ≠ bZero)

/-- Induced forcing order relation on `bPoset bSet bZero`. -/
noncomputable def bPosLe (bSet leB bZero : ZFSet.{u}) : ZFSet.{u} :=
  leB.sep fun z ↦ ∃ a b, a ∈ bPoset bSet bZero ∧ b ∈ bPoset bSet bZero ∧ z = ZFSet.pair a b

@[simp]
theorem mem_bPoset_iff {a : ZFSet.{u}} : a ∈ bPoset bSet bZero ↔ a ∈ bSet ∧ a ≠ bZero :=
  ZFSet.mem_sep

@[simp]
theorem pair_mem_bPosLe_iff {a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ bPosLe bSet leB bZero ↔
      ZFSet.pair a b ∈ leB ∧ a ∈ bPoset bSet bZero ∧ b ∈ bPoset bSet bZero := by
  rw [bPosLe, ZFSet.mem_sep]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨a', b', ha', hb', heq⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ⟨a, b, ha, hb, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
  exact ⟨ha', hb'⟩

/-- Both `bPoset bSet bZero` and `bPosLe bSet leB bZero` belong to `M`. -/
theorem IsModelCBA.bPoset_mem (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel) :
    bPoset bSet bZero ∈ M ∧ bPosLe bSet leB bZero ∈ M := by
  have hbZ : bZero ∈ M := hM.isTransitiveClass.mem_of_mem hB.1 hB.2.2.1
  have h1 : bPoset bSet bZero ∈ M :=
    (IsDef.of_const_eq 0 ⟨bZero, hbZ⟩).not.sep_mem hM.isTransitiveClass
      hM.satisfiesComprehension hB.1
  have hdPair := zfDef_isPair.toIsDef hM
  have h2 : bPosLe bSet leB bZero ∈ M :=
    (IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, b, ha, hb, heq⟩
        exact ⟨⟨a, hM.isTransitiveClass.mem_of_mem h1 ha⟩,
          ⟨b, hM.isTransitiveClass.mem_of_mem h1 hb⟩, ha, hb, heq⟩
      · rintro ⟨a, b, ha, hb, heq⟩
        exact ⟨a.1, b.1, ha, hb, heq⟩) <|
      IsDef.ex (IsDef.ex ((IsDef.of_mem_const 1 ⟨bPoset bSet bZero, h1⟩).and
        ((IsDef.of_mem_const 0 ⟨bPoset bSet bZero, h1⟩).and (hdPair.relabel ![1, 0, 2]))))).sep_mem
      hM.isTransitiveClass hM.satisfiesComprehension hB.2.1
  exact ⟨h1, h2⟩

/-- When `bZero ≠ bOne`, `(bPoset bSet bZero, bPosLe bSet leB bZero, bOne)` is a forcing poset. -/
theorem IsModelCBA.isZFForcingPoset_bPoset (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) :
    ZFSet.IsZFForcingPoset (bPoset bSet bZero) (bPosLe bSet leB bZero) bOne := by
  have hP := hB.2.2.2.2.1
  refine ⟨mem_bPoset_iff.mpr ⟨hB.2.2.2.1, hne.symm⟩, fun z hz ↦ ?_, fun p hp ↦ ?_,
    fun p hp q hq r hr hpq hqr ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨_, a, b, ha, hb, rfl⟩ := ZFSet.mem_sep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
  · exact pair_mem_bPosLe_iff.mpr ⟨hP.2.2.1 p (mem_bPoset_iff.mp hp).1, hp, hp⟩
  · obtain ⟨hpq', _, _⟩ := pair_mem_bPosLe_iff.mp hpq
    obtain ⟨hqr', _, _⟩ := pair_mem_bPosLe_iff.mp hqr
    exact pair_mem_bPosLe_iff.mpr ⟨hP.2.2.2.1 p (mem_bPoset_iff.mp hp).1
      q (mem_bPoset_iff.mp hq).1 r (mem_bPoset_iff.mp hr).1 hpq' hqr', hp, hr⟩
  · exact pair_mem_bPosLe_iff.mpr ⟨hP.2.2.2.2 p (mem_bPoset_iff.mp hp).1, hp,
      mem_bPoset_iff.mpr ⟨hB.2.2.2.1, hne.symm⟩⟩

/-- Unique supremum `bSup` of a subset `S ⊆ bSet` in `(bSet, leB)` (defaulting to `bZero`). -/
noncomputable def bSup (bSet leB bZero S : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ s, IsModelLUB bSet leB S s then Classical.choose h else bZero

/-- Unique infimum `bInf` of a subset `S ⊆ bSet` in `(bSet, leB)` (defaulting to `bOne`). -/
noncomputable def bInf (bSet leB bOne S : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ m, IsModelGLB bSet leB S m then Classical.choose h else bOne

/-- Binary join `a + b` in `(bSet, leB)`. -/
noncomputable def bAdd (bSet leB bZero a b : ZFSet.{u}) : ZFSet.{u} :=
  bSup bSet leB bZero {a, b}

/-- Binary meet `a · b` in `(bSet, leB)`. -/
noncomputable def bMul (bSet leB bOne a b : ZFSet.{u}) : ZFSet.{u} :=
  bInf bSet leB bOne {a, b}

/-- Boolean complement `-a` in `(bSet, leB, bZero, bOne)`. -/
noncomputable def bNeg (bSet leB bZero bOne a : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ c ∈ bSet,
    (∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u c ∈ leB → u = bZero) ∧
    (∀ v ∈ bSet, ZFSet.pair a v ∈ leB → ZFSet.pair c v ∈ leB → v = bOne)
    then Classical.choose h else bZero

/-- Boolean implication `a ⇒ b = (-a) + b` in `(bSet, leB, bZero, bOne)`. -/
noncomputable def bHimp (bSet leB bZero bOne a b : ZFSet.{u}) : ZFSet.{u} :=
  bAdd bSet leB bZero (bNeg bSet leB bZero bOne a) b

/-- Boolean bi-implication `(a ⇒ b) · (b ⇒ a)`. -/
noncomputable def bBihimp (bSet leB bZero bOne a b : ZFSet.{u}) : ZFSet.{u} :=
  bMul bSet leB bOne (bHimp bSet leB bZero bOne a b) (bHimp bSet leB bZero bOne b a)

theorem isModelLUB_bSup (hB : IsModelCBA M bSet leB bZero bOne)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) :
    IsModelLUB bSet leB S (bSup bSet leB bZero S) := by
  classical
  obtain ⟨s, _, hs⟩ := hB.2.2.2.2.2.2.2.1 S hSM hSsub
  have hex : ∃ s, IsModelLUB bSet leB S s := ⟨s, hs⟩
  simp only [bSup, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem bSup_eq_of_isModelLUB (hB : IsModelCBA M bSet leB bZero bOne)
    {S s : ZFSet.{u}} (hs : IsModelLUB bSet leB S s) :
    bSup bSet leB bZero S = s := by
  classical
  have hex : ∃ s', IsModelLUB bSet leB S s' := ⟨s, hs⟩
  simp only [bSup, hex, ↓reduceDIte]
  have hcs := Classical.choose_spec hex
  exact hB.2.2.2.2.2.1 _ hcs.1 _ hs.1 (hcs.2.2 s hs.1 hs.2.1) (hs.2.2 _ hcs.1 hcs.2.1)

theorem bSup_mem (hB : IsModelCBA M bSet leB bZero bOne)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) :
    bSup bSet leB bZero S ∈ bSet :=
  (isModelLUB_bSup hB hSM hSsub).1

theorem le_bSup (hB : IsModelCBA M bSet leB bZero bOne)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) {x : ZFSet.{u}} (hx : x ∈ S) :
    ZFSet.pair x (bSup bSet leB bZero S) ∈ leB :=
  (isModelLUB_bSup hB hSM hSsub).2.1 x hx

theorem bSup_le (hB : IsModelCBA M bSet leB bZero bOne)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) {u : ZFSet.{u}} (hu : u ∈ bSet)
    (hle : ∀ x ∈ S, ZFSet.pair x u ∈ leB) :
    ZFSet.pair (bSup bSet leB bZero S) u ∈ leB :=
  (isModelLUB_bSup hB hSM hSsub).2.2 u hu hle

theorem isModelGLB_of_exists (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) :
    ∃ m ∈ bSet, IsModelGLB bSet leB S m := by
  let L := bSet.sep (fun u ↦ ∀ x ∈ S, ZFSet.pair u x ∈ leB)
  have hLM : L ∈ M :=
    (IsDef.all_mem hM.isTransitiveClass ⟨S, hSM⟩ <|
      (isDef_pairMem_const hM ⟨leB, hB.2.1⟩ 1 0).congr fun _ ↦ by
        simp only [Function.comp_apply, Fin.succ_zero_eq_one]).sep_mem
      hM.isTransitiveClass hM.satisfiesComprehension hB.1
  obtain ⟨m, hmB, hm⟩ := hB.2.2.2.2.2.2.2.1 L hLM ZFSet.sep_subset
  refine ⟨m, hmB, hmB, fun x hxS ↦ hm.2.2 x (hSsub hxS) fun u huL ↦ (ZFSet.mem_sep.mp huL).2 x hxS,
    fun u huB hu ↦ hm.2.1 u (ZFSet.mem_sep.mpr ⟨huB, hu⟩)⟩

theorem isModelGLB_bInf (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) :
    IsModelGLB bSet leB S (bInf bSet leB bOne S) := by
  classical
  obtain ⟨m, _, hm⟩ := isModelGLB_of_exists hB hM hSM hSsub
  have hex : ∃ m, IsModelGLB bSet leB S m := ⟨m, hm⟩
  simp only [bInf, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem bInf_eq_of_isModelGLB (hB : IsModelCBA M bSet leB bZero bOne)
    {S m : ZFSet.{u}} (hm : IsModelGLB bSet leB S m) :
    bInf bSet leB bOne S = m := by
  classical
  have hex : ∃ m', IsModelGLB bSet leB S m' := ⟨m, hm⟩
  simp only [bInf, hex, ↓reduceDIte]
  have hcs := Classical.choose_spec hex
  exact hB.2.2.2.2.2.1 _ hcs.1 _ hm.1 (hm.2.2 _ hcs.1 hcs.2.1) (hcs.2.2 _ hm.1 hm.2.1)

theorem bInf_mem (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) :
    bInf bSet leB bOne S ∈ bSet :=
  (isModelGLB_bInf hB hM hSM hSsub).1

theorem bInf_le (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) {x : ZFSet.{u}} (hx : x ∈ S) :
    ZFSet.pair (bInf bSet leB bOne S) x ∈ leB :=
  (isModelGLB_bInf hB hM hSM hSsub).2.1 x hx

theorem le_bInf (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ bSet) {u : ZFSet.{u}} (hu : u ∈ bSet)
    (hle : ∀ x ∈ S, ZFSet.pair u x ∈ leB) :
    ZFSet.pair u (bInf bSet leB bOne S) ∈ leB :=
  (isModelGLB_bInf hB hM hSM hSsub).2.2 u hu hle

theorem bAdd_mem (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    bAdd bSet leB bZero a b ∈ bSet := by
  have hS : ({a, b} : ZFSet.{u}) ∈ M :=
    hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
      (hM.isTransitiveClass.mem_of_mem hB.1 hb)
  refine bSup_mem hB hS fun z hz ↦ ?_
  rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
  · exact ha
  · rw [ZFSet.mem_singleton.mp hz']; exact hb

theorem bMul_mem (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    bMul bSet leB bOne a b ∈ bSet := by
  have hS : ({a, b} : ZFSet.{u}) ∈ M :=
    hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
      (hM.isTransitiveClass.mem_of_mem hB.1 hb)
  refine bInf_mem hB hM hS fun z hz ↦ ?_
  rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
  · exact ha
  · rw [ZFSet.mem_singleton.mp hz']; exact hb

theorem bNeg_spec (hB : IsModelCBA M bSet leB bZero bOne) {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bNeg bSet leB bZero bOne a ∈ bSet ∧
    (∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u (bNeg bSet leB bZero bOne a) ∈ leB →
      u = bZero) ∧
    (∀ v ∈ bSet, ZFSet.pair a v ∈ leB → ZFSet.pair (bNeg bSet leB bZero bOne a) v ∈ leB →
      v = bOne) := by
  classical
  have hex := hB.2.2.2.2.2.2.2.2.2.2.2 a ha
  simp only [bNeg, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem bNeg_mem (hB : IsModelCBA M bSet leB bZero bOne) {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bNeg bSet leB bZero bOne a ∈ bSet :=
  (bNeg_spec hB ha).1

theorem bMul_bNeg (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bMul bSet leB bOne a (bNeg bSet leB bZero bOne a) = bZero := by
  have hc := bNeg_spec hB ha
  have hm := isModelGLB_bInf hB hM
    (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
      (hM.isTransitiveClass.mem_of_mem hB.1 hc.1))
    (fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact ha
      · rw [ZFSet.mem_singleton.mp hz']; exact hc.1)
  exact hc.2.1 _ hm.1 (hm.2.1 a (ZFSet.mem_insert_iff.mpr (.inl rfl)))
    (hm.2.1 _ (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))

theorem bAdd_bNeg (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bAdd bSet leB bZero a (bNeg bSet leB bZero bOne a) = bOne := by
  have hc := bNeg_spec hB ha
  have hj := isModelLUB_bSup hB
    (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
      (hM.isTransitiveClass.mem_of_mem hB.1 hc.1))
    (fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact ha
      · rw [ZFSet.mem_singleton.mp hz']; exact hc.1)
  exact hc.2.2 _ hj.1 (hj.2.1 a (ZFSet.mem_insert_iff.mpr (.inl rfl)))
    (hj.2.1 _ (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))

theorem le_bAdd_left (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    ZFSet.pair a (bAdd bSet leB bZero a b) ∈ leB :=
  le_bSup hB (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
    (hM.isTransitiveClass.mem_of_mem hB.1 hb))
    (fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ ha) fun h ↦ ZFSet.mem_singleton.mp h ▸ hb)
    (ZFSet.mem_insert_iff.mpr (.inl rfl))

theorem le_bAdd_right (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    ZFSet.pair b (bAdd bSet leB bZero a b) ∈ leB :=
  le_bSup hB (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
    (hM.isTransitiveClass.mem_of_mem hB.1 hb))
    (fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ ha) fun h ↦ ZFSet.mem_singleton.mp h ▸ hb)
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

theorem bAdd_le (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b u : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) (hu : u ∈ bSet)
    (hau : ZFSet.pair a u ∈ leB) (hbu : ZFSet.pair b u ∈ leB) :
    ZFSet.pair (bAdd bSet leB bZero a b) u ∈ leB :=
  bSup_le hB (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
    (hM.isTransitiveClass.mem_of_mem hB.1 hb))
    (fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ ha) fun h ↦ ZFSet.mem_singleton.mp h ▸ hb)
    hu fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact hau
      · rw [ZFSet.mem_singleton.mp hz']; exact hbu

theorem bMul_le_left (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    ZFSet.pair (bMul bSet leB bOne a b) a ∈ leB :=
  bInf_le hB hM (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
    (hM.isTransitiveClass.mem_of_mem hB.1 hb))
    (fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ ha) fun h ↦ ZFSet.mem_singleton.mp h ▸ hb)
    (ZFSet.mem_insert_iff.mpr (.inl rfl))

theorem bMul_le_right (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    ZFSet.pair (bMul bSet leB bOne a b) b ∈ leB :=
  bInf_le hB hM (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
    (hM.isTransitiveClass.mem_of_mem hB.1 hb))
    (fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ ha) fun h ↦ ZFSet.mem_singleton.mp h ▸ hb)
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

theorem le_bMul (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b u : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) (hu : u ∈ bSet)
    (hua : ZFSet.pair u a ∈ leB) (hub : ZFSet.pair u b ∈ leB) :
    ZFSet.pair u (bMul bSet leB bOne a b) ∈ leB :=
  le_bInf hB hM (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hB.1 ha)
    (hM.isTransitiveClass.mem_of_mem hB.1 hb))
    (fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ ha) fun h ↦ ZFSet.mem_singleton.mp h ▸ hb)
    hu fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact hua
      · rw [ZFSet.mem_singleton.mp hz']; exact hub

theorem bMul_bAdd_le (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b c : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) (hc : c ∈ bSet) :
    ZFSet.pair (bMul bSet leB bOne a (bAdd bSet leB bZero b c))
      (bAdd bSet leB bZero (bMul bSet leB bOne a b) (bMul bSet leB bOne a c)) ∈ leB := by
  exact hB.2.2.2.2.2.2.2.2.2.2.1 a ha b hb c hc
    (bAdd bSet leB bZero b c) (bAdd_mem hB hM hb hc)
    ⟨le_bAdd_left hB hM hb hc, le_bAdd_right hB hM hb hc, fun u hu ↦ bAdd_le hB hM hb hc hu⟩
    _ (bMul_mem hB hM ha (bAdd_mem hB hM hb hc))
    ⟨bMul_le_left hB hM ha (bAdd_mem hB hM hb hc),
     bMul_le_right hB hM ha (bAdd_mem hB hM hb hc),
     fun u hu ↦ le_bMul hB hM ha (bAdd_mem hB hM hb hc) hu⟩
    _ (bMul_mem hB hM ha hb)
    ⟨bMul_le_left hB hM ha hb, bMul_le_right hB hM ha hb, fun u hu ↦ le_bMul hB hM ha hb hu⟩
    _ (bMul_mem hB hM ha hc)
    ⟨bMul_le_left hB hM ha hc, bMul_le_right hB hM ha hc, fun u hu ↦ le_bMul hB hM ha hc hu⟩
    _ (bAdd_mem hB hM (bMul_mem hB hM ha hb) (bMul_mem hB hM ha hc))
    ⟨le_bAdd_left hB hM (bMul_mem hB hM ha hb) (bMul_mem hB hM ha hc),
     le_bAdd_right hB hM (bMul_mem hB hM ha hb) (bMul_mem hB hM ha hc),
     fun u hu ↦ bAdd_le hB hM (bMul_mem hB hM ha hb) (bMul_mem hB hM ha hc) hu⟩

/-- Fundamental Boolean adjunction inside `M`: `a · x ≤ z ↔ x ≤ (-a) + z`. -/
theorem bMul_le_iff_le_bHimp (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a x z : ZFSet.{u}} (ha : a ∈ bSet) (hx : x ∈ bSet) (hz : z ∈ bSet) :
    ZFSet.pair (bMul bSet leB bOne a x) z ∈ leB ↔
      ZFSet.pair x (bHimp bSet leB bZero bOne a z) ∈ leB := by
  have hna := bNeg_mem hB ha
  have hP := hB.2.2.2.2.1
  constructor
  · intro haxz
    have h1 : ZFSet.pair x
        (bMul bSet leB bOne x (bAdd bSet leB bZero a (bNeg bSet leB bZero bOne a))) ∈ leB := by
      rw [bAdd_bNeg hB hM ha]
      exact le_bMul hB hM hx hB.2.2.2.1 hx (hP.2.2.1 x hx) (hP.2.2.2.2 x hx)
    have h2 : ZFSet.pair
        (bMul bSet leB bOne x (bAdd bSet leB bZero a (bNeg bSet leB bZero bOne a)))
        (bAdd bSet leB bZero (bMul bSet leB bOne x a)
          (bMul bSet leB bOne x (bNeg bSet leB bZero bOne a))) ∈ leB :=
      bMul_bAdd_le hB hM hx ha hna
    have h3 : ZFSet.pair
        (bAdd bSet leB bZero (bMul bSet leB bOne x a)
          (bMul bSet leB bOne x (bNeg bSet leB bZero bOne a)))
        (bHimp bSet leB bZero bOne a z) ∈ leB := by
      refine bAdd_le hB hM (bMul_mem hB hM hx ha) (bMul_mem hB hM hx hna)
        (bAdd_mem hB hM hna hz) ?_ ?_
      · have hxa : ZFSet.pair (bMul bSet leB bOne x a) (bMul bSet leB bOne a x) ∈ leB :=
          le_bMul hB hM ha hx (bMul_mem hB hM hx ha) (bMul_le_right hB hM hx ha)
            (bMul_le_left hB hM hx ha)
        have hxz := hP.2.2.2.1 _ (bMul_mem hB hM hx ha) _ (bMul_mem hB hM ha hx) _ hz hxa haxz
        exact hP.2.2.2.1 _ (bMul_mem hB hM hx ha) _ hz _ (bAdd_mem hB hM hna hz) hxz
          (le_bAdd_right hB hM hna hz)
      · exact hP.2.2.2.1 _ (bMul_mem hB hM hx hna) _ hna _ (bAdd_mem hB hM hna hz)
          (bMul_le_right hB hM hx hna) (le_bAdd_left hB hM hna hz)
    exact hP.2.2.2.1 _ hx _ (bMul_mem hB hM hx (bAdd_mem hB hM ha hna)) _
      (bAdd_mem hB hM hna hz) h1
      (hP.2.2.2.1 _ (bMul_mem hB hM hx (bAdd_mem hB hM ha hna)) _
        (bAdd_mem hB hM (bMul_mem hB hM hx ha) (bMul_mem hB hM hx hna)) _
        (bAdd_mem hB hM hna hz) h2 h3)
  · intro hxh
    have h1 : ZFSet.pair (bMul bSet leB bOne a x)
        (bMul bSet leB bOne a (bAdd bSet leB bZero (bNeg bSet leB bZero bOne a) z)) ∈ leB :=
      le_bMul hB hM ha (bAdd_mem hB hM hna hz) (bMul_mem hB hM ha hx)
        (bMul_le_left hB hM ha hx)
        (hP.2.2.2.1 _ (bMul_mem hB hM ha hx) _ hx _ (bAdd_mem hB hM hna hz)
          (bMul_le_right hB hM ha hx) hxh)
    have h2 : ZFSet.pair
        (bMul bSet leB bOne a (bAdd bSet leB bZero (bNeg bSet leB bZero bOne a) z))
        (bAdd bSet leB bZero (bMul bSet leB bOne a (bNeg bSet leB bZero bOne a))
          (bMul bSet leB bOne a z)) ∈ leB := bMul_bAdd_le hB hM ha hna hz
    have h3 : ZFSet.pair
        (bAdd bSet leB bZero (bMul bSet leB bOne a (bNeg bSet leB bZero bOne a))
          (bMul bSet leB bOne a z)) z ∈ leB := by
      refine bAdd_le hB hM (bMul_mem hB hM ha hna) (bMul_mem hB hM ha hz) hz ?_
        (bMul_le_right hB hM ha hz)
      rw [bMul_bNeg hB hM ha]
      exact hB.2.2.2.2.2.2.1 z hz
    exact hP.2.2.2.1 _ (bMul_mem hB hM ha hx) _
      (bMul_mem hB hM ha (bAdd_mem hB hM hna hz)) _ hz h1
      (hP.2.2.2.1 _ (bMul_mem hB hM ha (bAdd_mem hB hM hna hz)) _
        (bAdd_mem hB hM (bMul_mem hB hM ha hna) (bMul_mem hB hM ha hz)) _ hz h2 h3)

/-- Infinite frame distributivity in `M`: `a · (⋁ S) = ⋁ {a · s | s ∈ S}` for `S ∈ M`,
`S ⊆ bSet`. -/
theorem bMul_bSup_eq (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a S : ZFSet.{u}} (ha : a ∈ bSet) (hSM : S ∈ M) (hSsub : S ⊆ bSet) :
    let aS := bSet.sep (fun z ↦ ∃ s ∈ S, z = bMul bSet leB bOne a s)
    aS ∈ M ∧
    bMul bSet leB bOne a (bSup bSet leB bZero S) = bSup bSet leB bZero aS := by
  let aS := bSet.sep (fun z ↦ ∃ s ∈ S, z = bMul bSet leB bOne a s)
  have hmul_iff : ∀ x ∈ bSet, ∀ y ∈ bSet, ∀ m : ZFSet.{u},
      m = bMul bSet leB bOne x y ↔
        (m ∈ bSet ∧ ZFSet.pair m x ∈ leB ∧ ZFSet.pair m y ∈ leB ∧
          ∀ u ∈ bSet, ZFSet.pair u x ∈ leB → ZFSet.pair u y ∈ leB → ZFSet.pair u m ∈ leB) := by
    intro x hx y hy m
    constructor
    · rintro rfl
      exact ⟨bMul_mem hB hM hx hy, bMul_le_left hB hM hx hy, bMul_le_right hB hM hx hy,
        fun u hu ↦ le_bMul hB hM hx hy hu⟩
    · rintro ⟨hmB, hmx, hmy, hmin⟩
      refine (bInf_eq_of_isModelGLB hB ⟨hmB, fun z hz ↦ ?_, fun u hu huS ↦ ?_⟩).symm
      · rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
        · exact hmx
        · rw [ZFSet.mem_singleton.mp hz']; exact hmy
      · exact hmin u hu (huS x (ZFSet.mem_insert_iff.mpr (.inl rfl)))
          (huS y (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
  have haM : a ∈ M := hM.isTransitiveClass.mem_of_mem hB.1 ha
  have hdMul : IsDef M 3 (fun xs : Fin 3 → M ↦
      (xs 2).1 ∈ bSet ∧ ZFSet.pair (xs 2).1 (xs 0).1 ∈ leB ∧
      ZFSet.pair (xs 2).1 (xs 1).1 ∈ leB ∧
      ∀ u : M, u.1 ∈ bSet → ZFSet.pair u.1 (xs 0).1 ∈ leB →
        ZFSet.pair u.1 (xs 1).1 ∈ leB → ZFSet.pair u.1 (xs 2).1 ∈ leB) :=
    (IsDef.of_mem_const 2 ⟨bSet, hB.1⟩).and <|
    (isDef_pairMem_const hM ⟨leB, hB.2.1⟩ 2 0).and <|
    (isDef_pairMem_const hM ⟨leB, hB.2.1⟩ 2 1).and <|
    IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hB.1⟩).imp
      ((isDef_pairMem_const hM ⟨leB, hB.2.1⟩ 0 1).imp
        ((isDef_pairMem_const hM ⟨leB, hB.2.1⟩ 0 2).imp
          (isDef_pairMem_const hM ⟨leB, hB.2.1⟩ 0 3))))
  have haSM : aS ∈ M := by
    refine (IsDef.congr (fun xs ↦ ?_)
      (IsDef.ex ((IsDef.of_mem_const 0 ⟨S, hSM⟩).and
        (hdMul.fix ⟨a, haM⟩)))).sep_mem
      hM.isTransitiveClass hM.satisfiesComprehension hB.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hmul' : ∀ s ∈ S, ∀ z : ZFSet.{u}, z = bMul bSet leB bOne a s ↔
        z ∈ bSet ∧ ZFSet.pair z a ∈ leB ∧ ZFSet.pair z s ∈ leB ∧
          ∀ u : M, u.1 ∈ bSet → ZFSet.pair u.1 a ∈ leB → ZFSet.pair u.1 s ∈ leB →
            ZFSet.pair u.1 z ∈ leB := fun s hsS z ↦ by
      rw [hmul_iff a ha s (hSsub hsS) z]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h u ↦ h u.1, fun h u hu ↦ h ⟨u, hM.isTransitiveClass.mem_of_mem hB.1 hu⟩ hu⟩
    constructor
    · rintro ⟨s, hsS, heq⟩
      exact ⟨⟨s, hM.isTransitiveClass.mem_of_mem hSM hsS⟩, hsS, (hmul' s hsS (xs 0).1).mp heq⟩
    · rintro ⟨s, hsS, hspec⟩
      exact ⟨s.1, hsS, (hmul' s.1 hsS (xs 0).1).mpr hspec⟩
  have haSsub : aS ⊆ bSet := fun _ hz ↦ (ZFSet.mem_sep.mp hz).1
  refine ⟨haSM, hB.2.2.2.2.2.1 _ (bMul_mem hB hM ha (bSup_mem hB hSM hSsub)) _
    (bSup_mem hB haSM haSsub) ?_ ?_⟩
  · rw [bMul_le_iff_le_bHimp hB hM ha (bSup_mem hB hSM hSsub) (bSup_mem hB haSM haSsub)]
    refine bSup_le hB hSM hSsub (bAdd_mem hB hM (bNeg_mem hB ha) (bSup_mem hB haSM haSsub))
      fun s hsS ↦ ?_
    rw [← bMul_le_iff_le_bHimp hB hM ha (hSsub hsS) (bSup_mem hB haSM haSsub)]
    exact le_bSup hB haSM haSsub
      (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM ha (hSsub hsS), s, hsS, rfl⟩)
  · refine bSup_le hB haSM haSsub (bMul_mem hB hM ha (bSup_mem hB hSM hSsub)) fun z hz ↦ ?_
    obtain ⟨_, s, hsS, rfl⟩ := ZFSet.mem_sep.mp hz
    exact le_bMul hB hM ha (bSup_mem hB hSM hSsub) (bMul_mem hB hM ha (hSsub hsS))
      (bMul_le_left hB hM ha (hSsub hsS))
      (hB.2.2.2.2.1.2.2.2.1 _ (bMul_mem hB hM ha (hSsub hsS)) _ (hSsub hsS) _
        (bSup_mem hB hSM hSsub) (bMul_le_right hB hM ha (hSsub hsS))
        (le_bSup hB hSM hSsub hsS))

end CBAConstants

end InternalCBA

section InternalRO

/-- Principal downward cone `↓p = {q ∈ pSet | q ≤ p}` inside `pSet`. -/
noncomputable def roLower (pSet leSet p : ZFSet.{u}) : ZFSet.{u} :=
  pSet.sep fun q ↦ ZFSet.pair q p ∈ leSet

/-- Heyting pseudocomplement `u⊥ = {q ∈ pSet | ∀ r ≤ q, r ∉ u}` of `u` inside `(pSet, leSet)`. -/
noncomputable def roCompl (pSet leSet u : ZFSet.{u}) : ZFSet.{u} :=
  pSet.sep fun q ↦ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → r ∉ u

/-- Regularization `u⊥⊥ = roCompl pSet leSet (roCompl pSet leSet u)` inside `(pSet, leSet)`. -/
noncomputable def roReg (pSet leSet u : ZFSet.{u}) : ZFSet.{u} :=
  roCompl pSet leSet (roCompl pSet leSet u)

/-- The internal regular open complete Boolean algebra `RO(P)^M` of all `M`-subsets `u ⊆ pSet`
satisfying `u⊥⊥ = u`. -/
noncomputable def roSet (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) : ZFSet.{u} :=
  (powersetM M pSet).sep fun u ↦ roReg pSet leSet u = u

/-- Inclusion order on `roSet M pSet leSet`. -/
noncomputable def roLe (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) : ZFSet.{u} :=
  ((roSet M pSet leSet).prod (roSet M pSet leSet)).sep fun z ↦
    ∃ a b, a ⊆ b ∧ z = ZFSet.pair a b

/-- Canonical regular open `int(cl(↓p))` assigned to `p ∈ pSet`. -/
noncomputable def toRoSet (pSet leSet p : ZFSet.{u}) : ZFSet.{u} :=
  roReg pSet leSet (roLower pSet leSet p)

/-- Graph inside `M` of the canonical dense morphism `p ↦ toRoSet pSet leSet p` into
`bPoset (roSet M pSet leSet) ∅`. -/
noncomputable def toRoSetMap (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) : ZFSet.{u} :=
  (pSet.prod (bPoset (roSet M pSet leSet) ∅)).sep fun z ↦
    ∃ p ∈ pSet, z = ZFSet.pair p (toRoSet pSet leSet p)

@[simp]
theorem mem_roLower_iff {pSet leSet p q : ZFSet.{u}} :
    q ∈ roLower pSet leSet p ↔ q ∈ pSet ∧ ZFSet.pair q p ∈ leSet :=
  ZFSet.mem_sep

@[simp]
theorem mem_roCompl_iff {pSet leSet u q : ZFSet.{u}} :
    q ∈ roCompl pSet leSet u ↔ q ∈ pSet ∧ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → r ∉ u :=
  ZFSet.mem_sep

theorem mem_roReg_iff {pSet leSet one u q : ZFSet.{u}}
    (_hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    q ∈ roReg pSet leSet u ↔
      q ∈ pSet ∧ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
        ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ s ∈ u := by
  simp only [roReg, mem_roCompl_iff, not_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ imp_congr_right fun _ ↦ ?_
  push Not
  exact ⟨fun h ↦ h hr, fun h _ ↦ h⟩

theorem roCompl_subset_pSet {pSet leSet u : ZFSet.{u}} : roCompl pSet leSet u ⊆ pSet :=
  ZFSet.sep_subset

theorem roReg_subset_pSet {pSet leSet u : ZFSet.{u}} : roReg pSet leSet u ⊆ pSet :=
  roCompl_subset_pSet

theorem mem_roReg_mono_down {pSet leSet one u q q' : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hq : q ∈ roReg pSet leSet u)
    (hq' : q' ∈ pSet) (hqq' : ZFSet.pair q' q ∈ leSet) :
    q' ∈ roReg pSet leSet u := by
  rw [mem_roReg_iff hP] at hq ⊢
  exact ⟨hq', fun r hr hrq' ↦ hq.2 r hr (hP.2.2.2.1 r hr q' hq' q hq.1 hrq' hqq')⟩

theorem roReg_mono {pSet leSet one u v : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (huv : u ⊆ v) :
    roReg pSet leSet u ⊆ roReg pSet leSet v := by
  intro q hq
  rw [mem_roReg_iff hP] at hq ⊢
  refine ⟨hq.1, fun r hr hrq ↦ ?_⟩
  obtain ⟨s, hs, hsr, hsu⟩ := hq.2 r hr hrq
  exact ⟨s, hs, hsr, huv hsu⟩

theorem roReg_roReg {pSet leSet one u : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    roReg pSet leSet (roReg pSet leSet u) = roReg pSet leSet u := by
  ext q
  rw [mem_roReg_iff hP]
  constructor
  · rintro ⟨hq, hall⟩
    rw [mem_roReg_iff hP]
    refine ⟨hq, fun r hr hrq ↦ ?_⟩
    obtain ⟨s, hs, hsr, hsu⟩ := hall r hr hrq
    obtain ⟨t, ht, hts, htu⟩ := ((mem_roReg_iff hP).mp hsu).2 s hs (hP.2.2.1 s hs)
    exact ⟨t, ht, hP.2.2.2.1 t ht s hs r hr hts hsr, htu⟩
  · intro hq
    refine ⟨roReg_subset_pSet hq, fun r hr hrq ↦ ?_⟩
    exact ⟨r, hr, hP.2.2.1 r hr, mem_roReg_mono_down hP hq hr hrq⟩

theorem subset_roReg_of_lower {pSet leSet one u : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hu : u ⊆ pSet)
    (hlow : ∀ p ∈ u, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → q ∈ u) :
    u ⊆ roReg pSet leSet u := fun p hp ↦
  (mem_roReg_iff hP).mpr ⟨hu hp, fun r hr hrp ↦ ⟨r, hr, hP.2.2.1 r hr, hlow p hp r hr hrp⟩⟩

theorem roCompl_isRegular {pSet leSet one a : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hlow : ∀ p ∈ a, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → q ∈ a) :
    roReg pSet leSet (roCompl pSet leSet a) = roCompl pSet leSet a := by
  ext q
  constructor
  · intro hq
    rw [mem_roReg_iff hP] at hq
    rw [mem_roCompl_iff]
    refine ⟨hq.1, fun r hr hrq hra ↦ ?_⟩
    obtain ⟨s, hs, hsr, hsc⟩ := hq.2 r hr hrq
    exact (mem_roCompl_iff.mp hsc).2 s hs (hP.2.2.1 s hs) (hlow r hra s hs hsr)
  · intro hq
    refine subset_roReg_of_lower hP roCompl_subset_pSet (fun p hp q' hq' hqp ↦ ?_) hq
    rw [mem_roCompl_iff] at hp ⊢
    exact ⟨hq', fun r hr hrq' ↦ hp.2 r hr (hP.2.2.2.1 r hr q' hq' p hp.1 hrq' hqp)⟩

private theorem isDef_roDenseStep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    IsDef M 2 (fun xs ↦
      ∀ r ∈ pSet, ZFSet.pair r (xs 0).1 ∈ leSet →
        ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ s ∈ (xs 1).1) :=
  IsDef.all_mem hM.isTransitiveClass ⟨pSet, hpM⟩ <|
    (isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).imp <|
      IsDef.ex_mem hM.isTransitiveClass ⟨pSet, hpM⟩ <|
        (isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).and (IsDef.of_mem 0 3)

private theorem isDef_toRoSetCond {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    IsDef M 2 (fun xs ↦
      ∀ q ∈ pSet, q ∈ (xs 1).1 ↔
        ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
          ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s (xs 0).1 ∈ leSet) :=
  IsDef.all_mem hM.isTransitiveClass ⟨pSet, hpM⟩ <|
    (IsDef.of_mem 0 2).iff <|
      IsDef.all_mem hM.isTransitiveClass ⟨pSet, hpM⟩ <|
        (isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).imp <|
          IsDef.ex_mem hM.isTransitiveClass ⟨pSet, hpM⟩ <|
            (isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).and
              (isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 3)

theorem roReg_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one u : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (huM : u ∈ M) :
    roReg pSet leSet u ∈ M := by
  have heq : roReg pSet leSet u = pSet.sep (fun q ↦
      ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ s ∈ u) := by
    ext q; rw [mem_roReg_iff hP, ZFSet.mem_sep]
  rw [heq]
  exact ((isDef_roDenseStep hM hpM hleM).relabel ![0, 1] |>.fixRight ![⟨u, huM⟩] |>.congr
    fun _ ↦ iff_of_eq (by simp [Fin.addCases])).sep_mem
    hM.isTransitiveClass hM.satisfiesComprehension hpM

theorem roCompl_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet u : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) (huM : u ∈ M) :
    roCompl pSet leSet u ∈ M :=
  (IsDef.all_mem hM.isTransitiveClass ⟨pSet, hpM⟩ <|
    (isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).imp (IsDef.of_mem_const 0 ⟨u, huM⟩).not).sep_mem
    hM.isTransitiveClass hM.satisfiesComprehension hpM

theorem roSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    roSet M pSet leSet ∈ M ∧ roLe M pSet leSet ∈ M := by
  have hpowM := hM.satisfiesPowerset pSet hpM
  have heq : ∀ u ∈ powersetM M pSet,
      (roReg pSet leSet u = u ↔
        ∀ q ∈ pSet, q ∈ u ↔
          ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ s ∈ u) := by
    intro u hu
    obtain ⟨husub, _⟩ := mem_powersetM_iff.mp hu
    constructor
    · intro h q hq
      have h' := congrArg (q ∈ ·) h
      simpa [mem_roReg_iff hP, hq] using h'.symm
    · intro hall
      ext q
      rw [mem_roReg_iff hP]
      exact ⟨fun ⟨hq, hr⟩ ↦ (hall q hq).mpr hr,
        fun hq ↦ ⟨husub hq, (hall q (husub hq)).mp hq⟩⟩
  have hcond : IsDef M 1 (fun xs ↦
      ∀ q ∈ pSet, q ∈ (xs 0).1 ↔
        ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ s ∈ (xs 0).1) :=
    IsDef.all_mem hM.isTransitiveClass ⟨pSet, hpM⟩ <|
      (IsDef.of_mem 0 1).iff ((isDef_roDenseStep hM hpM hleM).relabel ![0, 1])
  have hroM : roSet M pSet leSet ∈ M := by
    have hsep : roSet M pSet leSet = (powersetM M pSet).sep (fun u ↦
        ∀ q ∈ pSet, q ∈ u ↔
          ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ s ∈ u) := by
      ext u; simp only [roSet, ZFSet.mem_sep]
      exact and_congr_right fun hu ↦ heq u hu
    rw [hsep]
    exact hcond.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hpowM
  have hdPair := zfDef_isPair.toIsDef hM
  have hdSub := zfDef_sub.toIsDef hM
  have hleM' : roLe M pSet leSet ∈ M :=
    (IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, b, hab, heq'⟩ ↦ ⟨⟨a, ZFClass.pair_left_mem_of_isTransitive
          hM.isTransitiveClass (heq' ▸ (xs 0).2)⟩,
          ⟨b, ZFClass.pair_right_mem_of_isTransitive
          hM.isTransitiveClass (heq' ▸ (xs 0).2)⟩, hab, heq'⟩,
        fun ⟨a, b, hab, heq'⟩ ↦ ⟨a.1, b.1, hab, heq'⟩⟩) <|
      IsDef.ex (IsDef.ex ((hdSub.relabel ![1, 0]).and (hdPair.relabel ![1, 0, 2])))).sep_mem
      hM.isTransitiveClass hM.satisfiesComprehension
      (hM.isRudimentaryClosed.prod_mem hroM hroM)
  exact ⟨hroM, hleM'⟩

@[simp]
theorem mem_roSet_iff {M : ZFClass.{u}} {pSet leSet u : ZFSet.{u}} :
    u ∈ roSet M pSet leSet ↔ u ∈ M ∧ u ⊆ pSet ∧ roReg pSet leSet u = u := by
  rw [roSet, ZFSet.mem_sep, mem_powersetM_iff]
  tauto

@[simp]
theorem pair_mem_roLe_iff {M : ZFClass.{u}} {pSet leSet a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ roLe M pSet leSet ↔
      a ∈ roSet M pSet leSet ∧ b ∈ roSet M pSet leSet ∧ a ⊆ b := by
  rw [roLe, ZFSet.mem_sep, ZFSet.pair_mem_prod, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨a', b', hab, heq⟩ ↦ ?_, fun hab ↦ ⟨a, b, hab, rfl⟩⟩
  obtain ⟨h1, h2⟩ := ZFSet.pair_injective heq
  exact h1 ▸ h2 ▸ hab

/-- **Lemma `canonicaldensemorphism` inside `M` (part 1)**: `(roSet M pSet leSet, roLe M pSet leSet,
∅, pSet)` is an `M`-complete Boolean algebra inside `M`. -/
theorem isModelCBA_roSet {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    IsModelCBA M (roSet M pSet leSet) (roLe M pSet leSet) ∅ pSet := by
  obtain ⟨hroM, hleM'⟩ := roSet_mem hM hP hpM hleM
  have hro_lower : ∀ a ∈ roSet M pSet leSet,
      ∀ p ∈ a, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → q ∈ a := by
    intro a ha p hp q hq hqp
    obtain ⟨_, _, hreg⟩ := mem_roSet_iff.mp ha
    rw [← hreg] at hp ⊢
    exact mem_roReg_mono_down hP hp hq hqp
  have h0mem : (∅ : ZFSet.{u}) ∈ roSet M pSet leSet := by
    refine mem_roSet_iff.mpr ⟨hM.isRudimentaryClosed.empty_mem, ZFSet.empty_subset _, ?_⟩
    ext q
    rw [mem_roReg_iff hP]
    exact ⟨fun ⟨hq, hall⟩ ↦
        let ⟨_, _, _, h⟩ := hall q hq (hP.2.2.1 q hq); (ZFSet.notMem_empty _ h).elim,
      fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
  have h1mem : pSet ∈ roSet M pSet leSet := by
    refine mem_roSet_iff.mpr ⟨hpM, le_rfl, ?_⟩
    ext q
    rw [mem_roReg_iff hP]
    exact ⟨fun ⟨hq, _⟩ ↦ hq, fun hq ↦ ⟨hq, fun r hr _ ↦ ⟨r, hr, hP.2.2.1 r hr, hr⟩⟩⟩
  have hmeet : ∀ a ∈ roSet M pSet leSet, ∀ b ∈ roSet M pSet leSet,
      a.sep (· ∈ b) ∈ roSet M pSet leSet := by
    intro a ha b hb
    obtain ⟨haM, hasub, hareg⟩ := mem_roSet_iff.mp ha
    obtain ⟨hbM, _, hbreg⟩ := mem_roSet_iff.mp hb
    have hmM : a.sep (· ∈ b) ∈ M :=
      (IsDef.of_mem_const 0 ⟨b, hbM⟩).sep_mem hM.isTransitiveClass hM.satisfiesComprehension haM
    refine mem_roSet_iff.mpr ⟨hmM, ZFSet.sep_subset.trans hasub, subset_antisymm ?_ ?_⟩
    · intro q hq
      refine ZFSet.mem_sep.mpr ⟨?_, ?_⟩
      · rw [← hareg]; exact roReg_mono hP ZFSet.sep_subset hq
      · rw [← hbreg]
        exact roReg_mono hP (fun _ hz ↦ (ZFSet.mem_sep.mp hz).2) hq
    · refine subset_roReg_of_lower hP (ZFSet.sep_subset.trans hasub) fun p hp q hq hqp ↦ ?_
      obtain ⟨hpa, hpb⟩ := ZFSet.mem_sep.mp hp
      exact ZFSet.mem_sep.mpr ⟨hro_lower a ha p hpa q hq hqp, hro_lower b hb p hpb q hq hqp⟩
  refine ⟨hroM, hleM', h0mem, h1mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h1mem, fun z hz ↦ (ZFSet.mem_sep.mp hz).1,
      fun a ha ↦ pair_mem_roLe_iff.mpr ⟨ha, ha, le_rfl⟩,
      fun a ha _ _ c hc hab hbc ↦ pair_mem_roLe_iff.mpr
        ⟨ha, hc, (pair_mem_roLe_iff.mp hab).2.2.trans (pair_mem_roLe_iff.mp hbc).2.2⟩,
      fun a ha ↦ pair_mem_roLe_iff.mpr ⟨ha, h1mem, (mem_roSet_iff.mp ha).2.1⟩⟩
  · exact fun a _ b _ hab hba ↦
      subset_antisymm (pair_mem_roLe_iff.mp hab).2.2 (pair_mem_roLe_iff.mp hba).2.2
  · exact fun a ha ↦ pair_mem_roLe_iff.mpr ⟨h0mem, ha, ZFSet.empty_subset _⟩
  · intro S hSM hSsub
    let s := roReg pSet leSet S.sUnion
    have hsM : s ∈ M := roReg_mem hM hP hpM hleM (hM.isRudimentaryClosed.sUnion_mem hSM)
    have hs : s ∈ roSet M pSet leSet :=
      mem_roSet_iff.mpr ⟨hsM, roReg_subset_pSet, roReg_roReg hP⟩
    refine ⟨s, hs, hs, fun x hxS ↦ pair_mem_roLe_iff.mpr ⟨hSsub hxS, hs, ?_⟩,
      fun u hu hle ↦ pair_mem_roLe_iff.mpr ⟨hs, hu, ?_⟩⟩
    · have hxs : x ⊆ S.sUnion := fun z hz ↦ ZFSet.mem_sUnion.mpr ⟨x, hxS, hz⟩
      calc x = roReg pSet leSet x := (mem_roSet_iff.mp (hSsub hxS)).2.2.symm
        _ ⊆ roReg pSet leSet S.sUnion := roReg_mono hP hxs
    · rw [← (mem_roSet_iff.mp hu).2.2]
      exact roReg_mono hP fun z hz ↦ by
        obtain ⟨x, hxS, hzx⟩ := ZFSet.mem_sUnion.mp hz
        exact (pair_mem_roLe_iff.mp (hle x hxS)).2.2 hzx
  · intro a ha b hb
    let m := a.sep (· ∈ b)
    have hm := hmeet a ha b hb
    refine ⟨m, hm, pair_mem_roLe_iff.mpr ⟨hm, ha, ZFSet.sep_subset⟩,
      pair_mem_roLe_iff.mpr ⟨hm, hb, fun _ hz ↦ (ZFSet.mem_sep.mp hz).2⟩, fun u hu hua hub ↦ ?_⟩
    exact pair_mem_roLe_iff.mpr ⟨hu, hm, fun z hz ↦
      ZFSet.mem_sep.mpr ⟨(pair_mem_roLe_iff.mp hua).2.2 hz, (pair_mem_roLe_iff.mp hub).2.2 hz⟩⟩
  · intro a ha b hb
    let ab := ({a, b} : ZFSet.{u}).sUnion
    have habM : ab ∈ M := hM.isRudimentaryClosed.sUnion_mem
      (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hroM ha)
        (hM.isTransitiveClass.mem_of_mem hroM hb))
    let j := roReg pSet leSet ab
    have hj : j ∈ roSet M pSet leSet :=
      mem_roSet_iff.mpr ⟨roReg_mem hM hP hpM hleM habM, roReg_subset_pSet, roReg_roReg hP⟩
    refine ⟨j, hj, pair_mem_roLe_iff.mpr ⟨ha, hj, ?_⟩, pair_mem_roLe_iff.mpr ⟨hb, hj, ?_⟩,
      fun u hu hau hbu ↦ pair_mem_roLe_iff.mpr ⟨hj, hu, ?_⟩⟩
    · calc a = roReg pSet leSet a := (mem_roSet_iff.mp ha).2.2.symm
        _ ⊆ j := roReg_mono hP fun z hz ↦
            ZFSet.mem_sUnion.mpr ⟨a, ZFSet.mem_insert_iff.mpr (.inl rfl), hz⟩
    · calc b = roReg pSet leSet b := (mem_roSet_iff.mp hb).2.2.symm
        _ ⊆ j := roReg_mono hP fun z hz ↦
            ZFSet.mem_sUnion.mpr ⟨b, ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl), hz⟩
    · rw [← (mem_roSet_iff.mp hu).2.2]
      refine roReg_mono hP fun z hz ↦ ?_
      obtain ⟨x, hx, hzx⟩ := ZFSet.mem_sUnion.mp hz
      rcases ZFSet.mem_insert_iff.mp hx with rfl | hx'
      · exact (pair_mem_roLe_iff.mp hau).2.2 hzx
      · exact (ZFSet.mem_singleton.mp hx' ▸ (pair_mem_roLe_iff.mp hbu).2.2) hzx
  · intro a ha b hb c hc bc hbc ⟨_, _, hbc_lub⟩ abc habc ⟨habca, habcbc, _⟩
      ab hab ⟨_, _, hab_glb⟩ ac hac ⟨_, _, hac_glb⟩ abac habac ⟨hab1, hac1, _⟩
    refine pair_mem_roLe_iff.mpr ⟨habc, habac, ?_⟩
    rw [← (mem_roSet_iff.mp habac).2.2]
    intro q hq
    have hqa : q ∈ a := (pair_mem_roLe_iff.mp habca).2.2 hq
    have hqbc : q ∈ bc := (pair_mem_roLe_iff.mp habcbc).2.2 hq
    have hbc_sub : bc ⊆ roReg pSet leSet ({b, c} : ZFSet.{u}).sUnion := by
      have jmem : roReg pSet leSet ({b, c} : ZFSet.{u}).sUnion ∈ roSet M pSet leSet :=
        mem_roSet_iff.mpr ⟨roReg_mem hM hP hpM hleM (hM.isRudimentaryClosed.sUnion_mem
          (hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hroM hb)
            (hM.isTransitiveClass.mem_of_mem hroM hc))),
          roReg_subset_pSet, roReg_roReg hP⟩
      refine (pair_mem_roLe_iff.mp (hbc_lub _ jmem ?_ ?_)).2.2
      · refine pair_mem_roLe_iff.mpr ⟨hb, jmem, ?_⟩
        calc b = roReg pSet leSet b := (mem_roSet_iff.mp hb).2.2.symm
          _ ⊆ _ := roReg_mono hP fun z hz ↦
              ZFSet.mem_sUnion.mpr ⟨b, ZFSet.mem_insert_iff.mpr (.inl rfl), hz⟩
      · refine pair_mem_roLe_iff.mpr ⟨hc, jmem, ?_⟩
        calc c = roReg pSet leSet c := (mem_roSet_iff.mp hc).2.2.symm
          _ ⊆ _ := roReg_mono hP fun z hz ↦
              ZFSet.mem_sUnion.mpr ⟨c, ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl), hz⟩
    have hqreg : q ∈ roReg pSet leSet ({b, c} : ZFSet.{u}).sUnion := hbc_sub hqbc
    rw [mem_roReg_iff hP] at hqreg ⊢
    refine ⟨hqreg.1, fun r hr hrq ↦ ?_⟩
    obtain ⟨s, hs, hsr, hsun⟩ := hqreg.2 r hr hrq
    obtain ⟨x, hx, hsx⟩ := ZFSet.mem_sUnion.mp hsun
    have hsa : s ∈ a := hro_lower a ha q hqa s hs (hP.2.2.2.1 s hs r hr q hqreg.1 hsr hrq)
    rcases ZFSet.mem_insert_iff.mp hx with hxb | hx'
    · rw [hxb] at hsx
      refine ⟨s, hs, hsr, (pair_mem_roLe_iff.mp hab1).2.2 ?_⟩
      exact (pair_mem_roLe_iff.mp (hab_glb _ (hmeet a ha b hb)
        (pair_mem_roLe_iff.mpr ⟨hmeet a ha b hb, ha, ZFSet.sep_subset⟩)
        (pair_mem_roLe_iff.mpr ⟨hmeet a ha b hb, hb, fun _ hz ↦
          (ZFSet.mem_sep.mp hz).2⟩))).2.2 (ZFSet.mem_sep.mpr ⟨hsa, hsx⟩)
    · rw [ZFSet.mem_singleton.mp hx'] at hsx
      refine ⟨s, hs, hsr, (pair_mem_roLe_iff.mp hac1).2.2 ?_⟩
      exact (pair_mem_roLe_iff.mp (hac_glb _ (hmeet a ha c hc)
        (pair_mem_roLe_iff.mpr ⟨hmeet a ha c hc, ha, ZFSet.sep_subset⟩)
        (pair_mem_roLe_iff.mpr ⟨hmeet a ha c hc, hc, fun _ hz ↦
          (ZFSet.mem_sep.mp hz).2⟩))).2.2 (ZFSet.mem_sep.mpr ⟨hsa, hsx⟩)
  · intro a ha
    let c := roCompl pSet leSet a
    have hcM : c ∈ M := roCompl_mem hM hpM hleM (hM.isTransitiveClass.mem_of_mem hroM ha)
    have hc : c ∈ roSet M pSet leSet := mem_roSet_iff.mpr
      ⟨hcM, roCompl_subset_pSet, roCompl_isRegular hP (hro_lower a ha)⟩
    refine ⟨c, hc, fun u _ hua huc ↦ subset_antisymm (fun x hx ↦ ?_) (ZFSet.empty_subset _),
      fun v hv hav hcv ↦ subset_antisymm (mem_roSet_iff.mp hv).2.1 fun q hq ↦ ?_⟩
    · have hxa : x ∈ a := (pair_mem_roLe_iff.mp hua).2.2 hx
      have hxc : x ∈ c := (pair_mem_roLe_iff.mp huc).2.2 hx
      exact ((mem_roCompl_iff.mp hxc).2 x ((mem_roSet_iff.mp ha).2.1 hxa)
        (hP.2.2.1 x ((mem_roSet_iff.mp ha).2.1 hxa)) hxa).elim
    · rw [← (mem_roSet_iff.mp hv).2.2, mem_roReg_iff hP]
      refine ⟨hq, fun r hr hrq ↦ ?_⟩
      by_cases hrc : r ∈ c
      · exact ⟨r, hr, hP.2.2.1 r hr, (pair_mem_roLe_iff.mp hcv).2.2 hrc⟩
      · rw [mem_roCompl_iff] at hrc
        push Not at hrc
        obtain ⟨s, hs, hsr, hsa⟩ := hrc hr
        exact ⟨s, hs, hsr, (pair_mem_roLe_iff.mp hav).2.2 hsa⟩

/-- The regular open algebra of any forcing poset `(pSet, leSet, one)` is nontrivial (`∅ ≠ pSet`).
-/
theorem roZero_ne_roOne {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    (∅ : ZFSet.{u}) ≠ pSet := fun h ↦
  ZFSet.notMem_empty one (h ▸ hP.1)

/-- **Lemma `canonicaldensemorphism` inside `M` (part 2, L304–351)**:
the map `toRoSetMap M pSet leSet` belongs to `M` and is a `IsZFDenseMorphism` from
`(pSet, leSet, one)` to `roSet M pSet leSet \ {∅}`. -/
theorem isZFDenseMorphism_toRoSetMap {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    toRoSetMap M pSet leSet ∈ M ∧
    IsZFDenseMorphism pSet leSet one (bPoset (roSet M pSet leSet) ∅)
      (bPosLe (roSet M pSet leSet) (roLe M pSet leSet) ∅) pSet (toRoSetMap M pSet leSet) := by
  have hB := isModelCBA_roSet hM hP hpM hleM
  obtain ⟨hbpM, _⟩ := hB.bPoset_mem hM
  have hmem_toRo : ∀ p ∈ pSet, toRoSet pSet leSet p ∈ bPoset (roSet M pSet leSet) ∅ := by
    intro p hp
    have hlowM : roLower pSet leSet p ∈ M :=
      (isDef_pairMem_fixedRight hM ⟨leSet, hleM⟩
        ⟨p, hM.isTransitiveClass.mem_of_mem hpM hp⟩).sep_mem
        hM.isTransitiveClass hM.satisfiesComprehension hpM
    have hro : toRoSet pSet leSet p ∈ roSet M pSet leSet := mem_roSet_iff.mpr
      ⟨roReg_mem hM hP hpM hleM hlowM, roReg_subset_pSet, roReg_roReg hP⟩
    have hne : toRoSet pSet leSet p ≠ ∅ := by
      intro hemp
      have hpin : p ∈ toRoSet pSet leSet p :=
        subset_roReg_of_lower hP ZFSet.sep_subset (fun x hx q hq hqx ↦
          ZFSet.mem_sep.mpr ⟨hq, hP.2.2.2.1 q hq x (ZFSet.mem_sep.mp hx).1 p hp hqx
            (ZFSet.mem_sep.mp hx).2⟩) (ZFSet.mem_sep.mpr ⟨hp, hP.2.2.1 p hp⟩)
      rw [hemp] at hpin
      exact ZFSet.notMem_empty _ hpin
    exact mem_bPoset_iff.mpr ⟨hro, hne⟩
  have htoRo_iff : ∀ p ∈ pSet, ∀ u ∈ roSet M pSet leSet,
      (u = toRoSet pSet leSet p ↔
        ∀ q ∈ pSet, q ∈ u ↔
          ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
            ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s p ∈ leSet) := by
    intro p hp u hu
    obtain ⟨_, husub, _⟩ := mem_roSet_iff.mp hu
    constructor
    · rintro rfl q hq
      rw [toRoSet, mem_roReg_iff hP]
      refine ⟨fun ⟨_, hall⟩ r hr hrq ↦ ?_, fun hall ↦ ⟨hq, fun r hr hrq ↦ ?_⟩⟩
      · obtain ⟨s, hs, hsr, hsm⟩ := hall r hr hrq
        exact ⟨s, hs, hsr, (mem_roLower_iff.mp hsm).2⟩
      · obtain ⟨s, hs, hsr, hsp⟩ := hall r hr hrq
        exact ⟨s, hs, hsr, mem_roLower_iff.mpr ⟨hs, hsp⟩⟩
    · intro hall
      ext q
      rw [toRoSet, mem_roReg_iff hP]
      constructor
      · intro hqu
        refine ⟨husub hqu, fun r hr hrq ↦ ?_⟩
        obtain ⟨s, hs, hsr, hsp⟩ := (hall q (husub hqu)).mp hqu r hr hrq
        exact ⟨s, hs, hsr, ZFSet.mem_sep.mpr ⟨hs, hsp⟩⟩
      · rintro ⟨hq, hall'⟩
        refine (hall q hq).mpr fun r hr hrq ↦ ?_
        obtain ⟨s, hs, hsr, hsmem⟩ := hall' r hr hrq
        exact ⟨s, hs, hsr, (ZFSet.mem_sep.mp hsmem).2⟩
  have hmapM : toRoSetMap M pSet leSet ∈ M := by
    have hdPair := zfDef_isPair.toIsDef hM
    have hdCond := isDef_toRoSetCond hM hpM hleM
    have hsep : toRoSetMap M pSet leSet = (pSet.prod (bPoset (roSet M pSet leSet) ∅)).sep fun z ↦
        ∃ p ∈ pSet, ∃ u ∈ bPoset (roSet M pSet leSet) ∅, z = ZFSet.pair p u ∧
          ∀ q ∈ pSet, q ∈ u ↔
            ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
              ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s p ∈ leSet := by
      ext z
      simp only [toRoSetMap, ZFSet.mem_sep, ZFSet.mem_prod]
      refine and_congr_right fun ⟨_, _⟩ ↦
        ⟨fun ⟨p, hp, heq⟩ ↦ ?_, fun ⟨p, hp, u, hu, heq, hall⟩ ↦ ?_⟩
      · refine ⟨p, hp, toRoSet pSet leSet p, hmem_toRo p hp, heq, ?_⟩
        exact (htoRo_iff p hp _ (mem_bPoset_iff.mp (hmem_toRo p hp)).1).mp rfl
      · have htu : u = toRoSet pSet leSet p :=
          (htoRo_iff p hp u (mem_bPoset_iff.mp hu).1).mpr hall
        exact ⟨p, hp, htu ▸ heq⟩
    rw [hsep]
    refine (IsDef.congr (fun xs ↦ ?_)
      (IsDef.ex ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
        IsDef.ex ((IsDef.of_mem_const 0 ⟨bPoset (roSet M pSet leSet) ∅, hbpM⟩).and <|
          (hdPair.relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
            (hdCond.relabel (![1, 0] : Fin 2 → Fin 3)))))).sep_mem
      hM.isTransitiveClass hM.satisfiesComprehension
      (hM.isRudimentaryClosed.prod_mem hpM hbpM)
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨p, hp, u, hu, heq, hall⟩ ↦
        ⟨⟨p, hM.isTransitiveClass.mem_of_mem hpM hp⟩, hp,
         ⟨u, hM.isTransitiveClass.mem_of_mem hbpM hu⟩, hu, heq, hall⟩,
      fun ⟨p, hp, u, hu, heq, hall⟩ ↦ ⟨p.1, hp, u.1, hu, heq, hall⟩⟩
  have hfunc : ZFSet.IsFunc pSet (bPoset (roSet M pSet leSet) ∅) (toRoSetMap M pSet leSet) := by
    refine ⟨fun _ hz ↦ (ZFSet.mem_sep.mp hz).1,
      fun p hp ↦ ⟨toRoSet pSet leSet p, ?_, fun y hy ↦ ?_⟩⟩
    · exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hmem_toRo p hp⟩, p, hp, rfl⟩
    · obtain ⟨_, p', _, heq⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective heq
      exact h2.trans (congrArg (toRoSet pSet leSet) h1.symm)
  have happ : ∀ p ∈ pSet, ZFSet.zfApp (toRoSetMap M pSet leSet) p = toRoSet pSet leSet p := by
    intro p hp
    refine ZFSet.zfApp_eq_of_pair_mem hfunc.isZFPartialFunc ?_
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hmem_toRo p hp⟩, p, hp, rfl⟩
  refine ⟨hmapM, hfunc, ?_, ?_, ?_, ?_⟩
  · rw [happ one hP.1]
    refine subset_antisymm roReg_subset_pSet fun q hq ↦ (mem_roReg_iff hP).mpr ⟨hq, fun r hr _ ↦ ?_⟩
    exact ⟨r, hr, hP.2.2.1 r hr, ZFSet.mem_sep.mpr ⟨hr, hP.2.2.2.2 r hr⟩⟩
  · intro p hp q hq hqp
    rw [happ q hq, happ p hp]
    refine pair_mem_bPosLe_iff.mpr ⟨pair_mem_roLe_iff.mpr
      ⟨(mem_bPoset_iff.mp (hmem_toRo q hq)).1, (mem_bPoset_iff.mp (hmem_toRo p hp)).1, ?_⟩,
      hmem_toRo q hq, hmem_toRo p hp⟩
    refine roReg_mono hP fun z hz ↦ ?_
    obtain ⟨hzp, hzq⟩ := ZFSet.mem_sep.mp hz
    exact ZFSet.mem_sep.mpr ⟨hzp, hP.2.2.2.1 z hzp q hq p hp hzq hqp⟩
  · intro p hp q hq
    rw [happ p hp, happ q hq, not_iff_not]
    constructor
    · rintro ⟨r, hr, hrp, hrq⟩
      refine ⟨toRoSet pSet leSet r, hmem_toRo r hr, ?_, ?_⟩
      · exact pair_mem_bPosLe_iff.mpr ⟨pair_mem_roLe_iff.mpr
          ⟨(mem_bPoset_iff.mp (hmem_toRo r hr)).1, (mem_bPoset_iff.mp (hmem_toRo p hp)).1,
            roReg_mono hP fun z hz ↦ ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp hz).1,
              hP.2.2.2.1 z (ZFSet.mem_sep.mp hz).1 r hr p hp (ZFSet.mem_sep.mp hz).2 hrp⟩⟩,
          hmem_toRo r hr, hmem_toRo p hp⟩
      · exact pair_mem_bPosLe_iff.mpr ⟨pair_mem_roLe_iff.mpr
          ⟨(mem_bPoset_iff.mp (hmem_toRo r hr)).1, (mem_bPoset_iff.mp (hmem_toRo q hq)).1,
            roReg_mono hP fun z hz ↦ ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp hz).1,
              hP.2.2.2.1 z (ZFSet.mem_sep.mp hz).1 r hr q hq (ZFSet.mem_sep.mp hz).2 hrq⟩⟩,
          hmem_toRo r hr, hmem_toRo q hq⟩
    · rintro ⟨w, hw, hwp, hwq⟩
      obtain ⟨hwro, hwne⟩ := mem_bPoset_iff.mp hw
      have hne : ∃ x, x ∈ w := by
        by_contra! hemp
        exact hwne (ZFSet.ext fun x ↦
          ⟨fun hx ↦ (hemp x hx).elim, fun hx ↦ (ZFSet.notMem_empty _ hx).elim⟩)
      obtain ⟨x, hxw⟩ := hne
      have hxp : x ∈ toRoSet pSet leSet p :=
        (pair_mem_roLe_iff.mp (pair_mem_bPosLe_iff.mp hwp).1).2.2 hxw
      have hx_mem : x ∈ pSet := (mem_roSet_iff.mp hwro).2.1 hxw
      obtain ⟨s, hs, hsx, hsin⟩ := (mem_roReg_iff hP).mp hxp |>.2 x hx_mem (hP.2.2.1 x hx_mem)
      have hsp := (ZFSet.mem_sep.mp hsin).2
      have hsw : s ∈ w := by
        rw [← (mem_roSet_iff.mp hwro).2.2] at hxw ⊢
        exact mem_roReg_mono_down hP hxw hs hsx
      have hsq : s ∈ toRoSet pSet leSet q :=
        (pair_mem_roLe_iff.mp (pair_mem_bPosLe_iff.mp hwq).1).2.2 hsw
      obtain ⟨t, ht, hts, htin⟩ := (mem_roReg_iff hP).mp hsq |>.2 s hs (hP.2.2.1 s hs)
      exact ⟨t, ht, hP.2.2.2.1 t ht s hs p hp hts hsp, (ZFSet.mem_sep.mp htin).2⟩
  · intro u hu
    obtain ⟨huro, hune⟩ := mem_bPoset_iff.mp hu
    have hne : ∃ p, p ∈ u := by
      by_contra! hemp
      exact hune (ZFSet.ext fun x ↦
        ⟨fun hx ↦ (hemp x hx).elim, fun hx ↦ (ZFSet.notMem_empty _ hx).elim⟩)
    obtain ⟨p, hpu⟩ := hne
    have hp : p ∈ pSet := (mem_roSet_iff.mp huro).2.1 hpu
    refine ⟨p, hp, ?_⟩
    rw [happ p hp]
    refine pair_mem_bPosLe_iff.mpr ⟨pair_mem_roLe_iff.mpr
      ⟨(mem_bPoset_iff.mp (hmem_toRo p hp)).1, huro, ?_⟩, hmem_toRo p hp, hu⟩
    rw [← (mem_roSet_iff.mp huro).2.2]
    refine roReg_mono hP fun z hz ↦ ?_
    obtain ⟨hzp, hzp'⟩ := ZFSet.mem_sep.mp hz
    rw [← (mem_roSet_iff.mp huro).2.2] at hpu ⊢
    exact mem_roReg_mono_down hP hpu hzp hzp'

/-- Intended-domain witness: inside `Set.univ`, `(ω, ≥, 0)` embeds into its nontrivial complete
regular-open algebra `roSet Set.univ Ordinal.omega0.toZFSet omegaDualLe` via `toRoSetMap`. -/
theorem omegaDualLe_roSet_nontrivial :
    let pSet := Ordinal.omega0.toZFSet
    let leSet := omegaDualLe
    let one := (0 : Ordinal.{u}).toZFSet
    let ro := roSet (Set.univ : ZFClass.{u}) pSet leSet
    let leR := roLe (Set.univ : ZFClass.{u}) pSet leSet
    IsModelCBA Set.univ ro leR ∅ pSet ∧ (∅ : ZFSet.{u}) ≠ pSet ∧
      IsZFDenseMorphism pSet leSet one (bPoset ro ∅) (bPosLe ro leR ∅) pSet
        (toRoSetMap Set.univ pSet leSet) :=
  let hP := isZFForcingPoset_omega
  ⟨isModelCBA_roSet isZFCModel_univ.isZFModel hP trivial trivial,
   roZero_ne_roOne hP,
   (isZFDenseMorphism_toRoSetMap isZFCModel_univ.isZFModel hP trivial trivial).2⟩

end InternalRO


end Papers.arxiv_2605_26896
