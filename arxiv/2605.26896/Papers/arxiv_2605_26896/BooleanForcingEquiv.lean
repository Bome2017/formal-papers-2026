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

public import «Papers».arxiv_2605_26896.ForcingComparison
public import «Papers».arxiv_2605_26896.FunctionalNames
public import «Papers».arxiv_2605_26896.InternalBooleanModels

/-!
# Equivalence of Poset Forcing and Boolean-Valued Semantics (`Theorem HugoMicheltheorem1`)

Second half of Section 3 (`Forcing as Boolean valuation`, L536–698) and
`Def \ref{forcingrelationbooleanalgebra}` (L354–357) of Smykalla and Mariano, *Relating forcing
relations* (`arXiv:2605.26896`, dated 2026-05-26):

1. **Boolean values of forcing formulas `⟦φ⟧` (`forcingBoolVal`, `Def quadradinhokunen`,
   L538–541)**:
   the supremum `⋁ {b ∈ B \ {0} | b ⊩* φ}` in an internal `M`-complete Boolean algebra `B`,
   its `M`-definability, and the fundamental forcing-order equivalence
   `b ⊩* φ ↔ b ≤ ⟦φ⟧` (`pNameForces_iff_le_forcingBoolVal`, `Lemma Booleanvalueforces`,
   L545–551).
2. **Atomic and propositional/quantifier laws for `⟦φ⟧` (`Lemma quadradinhodokunenparaatomicas`
   L554–564 & `Lemma quadradinhokunenproperty` L573–593)**:
   the atomic supremum/infimum formulas for `⟦ẋ ∈ ẏ⟧` and `⟦ẋ = ẏ⟧`, and the 7 Boolean
   connective and functional-name quantifier equations for `⟦φ⟧`.
3. **Coincidence of `⟦φ⟧` and `‖φ‖` on functional names (`Lemma Equalityofboolanvalues`
   L613–664 & `Corolary osquadradinhossaoiguais` L666–672)**:
   rank-inductive proof that `⟦ẋ ∈ ẏ⟧ = ‖ẋ ∈ ẏ‖` and `⟦ẋ = ẏ⟧ = ‖ẋ = ẏ‖` for all
   `ẋ, ẏ ∈ M^B_fun`, extending structurally to `⟦φ(ẋ)⟧ = ‖φ(ẋ)‖` for every formula `φ`.
4. **Main equivalence theorem (`Def forcingrelationbooleanalgebra` L354–357 &
   `Theo HugoMicheltheorem1` L677–697)**:
   for any forcing poset `P` and canonical dense morphism `i : P → RO(P) \ {∅}`,
   `p ⊩*_P φ(ẋ₁, ..., ẋₙ) ↔ p ⊩_B φ(r(i_*(ẋ₁)), ..., r(i_*(ẋₙ)))`, along with an
   intended-domain witness on `(ω, ≥, 0)`.

## Source correspondence

- `main.tex` (`arXiv:2605.26896`, L354–357, L536–698):
  - `Def \ref{quadradinhokunen}` (L538–541): `forcingBoolVal`, `forcingBoolVal_mem_bSet`.
  - `Lemma \ref{Booleanvalueforces}` (L545–551): `pNameForces_iff_le_forcingBoolVal`.
  - `Lemma \ref{quadradinhodokunenparaatomicas}` (L554–564):
    `forcingBoolVal_mem_eq_bSup`, `forcingBoolVal_mem_eq_bSup_functional`,
    `forcingBoolVal_equal_eq_bInf`.
  - `Lemma \ref{quadradinhokunenproperty}` (L573–593):
    `forcingBoolVal_not`, `forcingBoolVal_and`, `forcingBoolVal_or`, `forcingBoolVal_imp`,
    `forcingBoolVal_iff`, `forcingBoolVal_all`, `forcingBoolVal_ex`.
  - `Lemma \ref{Equalityofboolanvalues}` (L613–664): `forcingBoolVal_atomic_eq_bv`.
  - `Corolary \ref{osquadradinhossaoiguais}` (L666–672): `forcingBoolVal_eq_bvEvalM`.
  - `Def \ref{forcingrelationbooleanalgebra}` (L354–357): `BooleanForces`.
  - `Theo \ref{HugoMicheltheorem1}` (L677–697): `hugoMichelTheorem1`, `hugoMichelTheorem1_omega`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open ZFClass ZFSet Forcing

universe u


/-! ### 1. Boolean Values `⟦φ⟧` and `Lemma Booleanvalueforces` (`L538–551`) -/

section ForcingBoolVal

/-- **Definition `quadradinhokunen`** (`main.tex` L538–541): for an internal complete Boolean
algebra `B` and formula `φ(τ)`, `⟦φ(τ)⟧ = ⋁ {b ∈ B \ {0} | b ⊩* φ(τ)}`. -/
noncomputable def forcingBoolVal (M : ZFClass.{u}) (bSet leB bZero : ZFSet.{u})
    {n : ℕ} (φ : SetFormula n) (τ : Fin n → M) : ZFSet.{u} :=
  bSup bSet leB bZero ((bPoset bSet bZero).sep fun b ↦
    PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ τ)

/-- The set `{b ∈ B \ {0} | b ⊩* φ(τ)}` belongs to `M` and is a subset of `bSet`. -/
theorem sep_pNameForces_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula n) (τ : Fin n → M) :
    let S := (bPoset bSet bZero).sep fun b ↦
      PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ τ
    S ∈ M ∧ S ⊆ bSet := by
  let htr := hM.isTransitiveClass
  obtain ⟨hbpM, hbplM⟩ := hB.bPoset_mem hM
  have hb1M : bOne ∈ M := htr.mem_of_mem hB.1 hB.2.2.2.1
  have hP := hB.isZFForcingPoset_bPoset hne
  have hd : IsDef M 1 (fun xs ↦
      PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) (xs 0).1 φ τ) :=
    (isDef_forces_fixed hM hbpM hbplM hb1M φ.toBoundedFormula τ).congr fun xs ↦
      pNameForces_iff_forces hM hP hbpM (p := (xs 0).1) φ τ
  exact ⟨hd.sep_mem htr hM.satisfiesComprehension hbpM,
    ZFSet.sep_subset.trans ZFSet.sep_subset⟩

/-- `forcingBoolVal M bSet leB bZero φ τ` belongs to `bSet`. -/
theorem forcingBoolVal_mem_bSet {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula n) (τ : Fin n → M) :
    forcingBoolVal M bSet leB bZero φ τ ∈ bSet := by
  obtain ⟨hSM, hSsub⟩ := sep_pNameForces_mem hM hB hne φ τ
  exact bSup_mem hB hSM hSsub

/-- **Lemma `Booleanvalueforces`** (`main.tex` L545–551): for every nonzero condition
`b ∈ B \ {0}`, `b ⊩* φ(τ) ↔ b ≤ ⟦φ(τ)⟧`. -/
theorem pNameForces_iff_le_forcingBoolVal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula n) (τ : Fin n → M)
    {b : ZFSet.{u}} (hb : b ∈ bPoset bSet bZero) :
    PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ τ ↔
      ZFSet.pair b (forcingBoolVal M bSet leB bZero φ τ) ∈ leB := by
  let htr := hM.isTransitiveClass
  have hP := hB.isZFForcingPoset_bPoset hne
  obtain ⟨hbpM, _⟩ := hB.bPoset_mem hM
  obtain ⟨hSM, hSsub⟩ := sep_pNameForces_mem hM hB hne φ τ
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  constructor
  · intro hf
    exact le_bSup hB hSM hSsub (ZFSet.mem_sep.mpr ⟨hb, hf⟩)
  · intro hble
    rw [pNameForces_iff_forces hM hP hbpM]
    refine Forces.of_dense hP hb fun q hq hqp ↦ ?_
    have hqB : q ∈ bSet := (mem_bPoset_iff.mp hq).1
    have hqle : ZFSet.pair q (forcingBoolVal M bSet leB bZero φ τ) ∈ leB :=
      bLe_trans hB hqB hbB (bSup_mem hB hSM hSsub) (pair_mem_bPosLe_iff.mp hqp).1 hble
    obtain ⟨hqSM, hmul⟩ := bMul_bSup_eq hB hM hqB hSM hSsub
    have hq_eq : bMul bSet leB bOne q (forcingBoolVal M bSet leB bZero φ τ) = q :=
      bLe_antisymm hB (bMul_mem hB hM hqB (bSup_mem hB hSM hSsub)) hqB
        (bMul_le_left hB hM hqB (bSup_mem hB hSM hSsub))
        (le_bMul hB hM hqB (bSup_mem hB hSM hSsub) hqB (bLe_refl hB hqB) hqle)
    have hex : ∃ s ∈ (bPoset bSet bZero).sep (fun b ↦
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ τ),
        bMul bSet leB bOne q s ≠ bZero := by
      by_contra! hall
      have hsub0 : bSet.sep (fun z ↦ ∃ s ∈ (bPoset bSet bZero).sep (fun b ↦
          PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ τ),
          z = bMul bSet leB bOne q s) ⊆ {bZero} := by
        intro z hz
        obtain ⟨_, s, hsS, rfl⟩ := ZFSet.mem_sep.mp hz
        exact ZFSet.mem_singleton.mpr (hall s hsS)
      have hq0 : ZFSet.pair q bZero ∈ leB := by
        rw [← hq_eq, forcingBoolVal, hmul]
        exact bSup_le hB hqSM ZFSet.sep_subset hB.2.2.1 fun z hz ↦ by
          rw [ZFSet.mem_singleton.mp (hsub0 hz)]
          exact bZero_le hB hB.2.2.1
      exact (mem_bPoset_iff.mp hq).2
        (bLe_antisymm hB hqB hB.2.2.1 hq0 (bZero_le hB hqB))
    obtain ⟨s, hsS, hqs_ne⟩ := hex
    obtain ⟨hs_pos, hsf⟩ := ZFSet.mem_sep.mp hsS
    have hsB : s ∈ bSet := (mem_bPoset_iff.mp hs_pos).1
    have hr_pos : bMul bSet leB bOne q s ∈ bPoset bSet bZero :=
      mem_bPoset_iff.mpr ⟨bMul_mem hB hM hqB hsB, hqs_ne⟩
    have hrq : ZFSet.pair (bMul bSet leB bOne q s) q ∈ bPosLe bSet leB bZero :=
      pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hqB hsB, hr_pos, hq⟩
    have hrs : ZFSet.pair (bMul bSet leB bOne q s) s ∈ bPosLe bSet leB bZero :=
      pair_mem_bPosLe_iff.mpr ⟨bMul_le_right hB hM hqB hsB, hr_pos, hs_pos⟩
    exact ⟨bMul bSet leB bOne q s, hr_pos, hrq,
      ((pNameForces_iff_forces hM hP hbpM φ τ).mp hsf).mono hP hr_pos hrs⟩

/-- Extensionality of elements in an internal `M`-complete Boolean algebra with respect to
nonzero lower bounds `b ∈ B \ {0}`. -/
theorem bEq_of_forall_bPoset_le {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {u v : ZFSet.{u}} (hu : u ∈ bSet) (hv : v ∈ bSet)
    (hiff : ∀ b ∈ bPoset bSet bZero, (ZFSet.pair b u ∈ leB ↔ ZFSet.pair b v ∈ leB)) :
    u = v := by
  have hle : ∀ x ∈ bSet, ∀ y ∈ bSet,
      (∀ b ∈ bPoset bSet bZero, ZFSet.pair b x ∈ leB → ZFSet.pair b y ∈ leB) →
      ZFSet.pair x y ∈ leB := by
    intro x hx y hy hxy
    have hmul0 : bMul bSet leB bOne x (bNeg bSet leB bZero bOne y) = bZero := by
      by_contra hne0
      let b := bMul bSet leB bOne x (bNeg bSet leB bZero bOne y)
      have hbB : b ∈ bSet := bMul_mem hB hM hx (bNeg_mem hB hy)
      have hb_pos : b ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hbB, hne0⟩
      have hbx : ZFSet.pair b x ∈ leB := bMul_le_left hB hM hx (bNeg_mem hB hy)
      have hbny : ZFSet.pair b (bNeg bSet leB bZero bOne y) ∈ leB :=
        bMul_le_right hB hM hx (bNeg_mem hB hy)
      have hby : ZFSet.pair b y ∈ leB := hxy b hb_pos hbx
      exact hne0 ((bNeg_spec hB hy).2.1 b hbB hby hbny)
    have hx_le_nny : ZFSet.pair x (bNeg bSet leB bZero bOne (bNeg bSet leB bZero bOne y)) ∈ leB :=
      (bLe_bNeg_iff hB hM (bNeg_mem hB hy) hx).mpr hmul0
    rwa [bNeg_bNeg hB hM hy] at hx_le_nny
  exact bLe_antisymm hB hu hv
    (hle u hu v hv fun b hb hbu ↦ (hiff b hb).mp hbu)
    (hle v hv u hu fun b hb hbv ↦ (hiff b hb).mpr hbv)

/-- Retraction invariance of `forcingBoolVal`: `⟦φ(r(τ))⟧ = ⟦φ(τ)⟧` for all `(B \ {0})`-names. -/
theorem forcingBoolVal_retractName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula n) (τ : Fin n → M)
    (hτ : ∀ k : Fin n, IsPName (bPoset bSet bZero) (τ k).1) :
    forcingBoolVal M bSet leB bZero φ
        (fun k ↦ ⟨retractName bSet leB bZero (τ k).1,
          (IsZFModel.retractName_mem_and_def hM hB).1 _ (τ k).2⟩) =
      forcingBoolVal M bSet leB bZero φ τ := by
  simp only [forcingBoolVal]
  congr 1; ext b
  simp only [ZFSet.mem_sep]
  exact and_congr_right fun hb ↦ (retractionPreservesForcing hM hB hne φ τ hτ hb).symm

end ForcingBoolVal


/-! ### 2. Atomic & Propositional/Quantifier Laws
(`Lemmas quadradinhodokunenparaatomicas` & `quadradinhokunenproperty`) -/

section ForcingBoolValLaws

private lemma bSet_sep_bPoset_eq {bSet bZero : ZFSet.{u}} (P : ZFSet.{u} → Prop) :
    bSet.sep (fun b ↦ b ∈ bPoset bSet bZero ∧ P b) = (bPoset bSet bZero).sep P := by
  ext b; simp only [ZFSet.mem_sep]
  exact ⟨fun ⟨_, hb, hf⟩ ↦ ⟨hb, hf⟩, fun ⟨hb, hf⟩ ↦ ⟨(mem_bPoset_iff.mp hb).1, hb, hf⟩⟩

private lemma isDef_isModelLUB {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB : ZFSet.{u}} (hbM : bSet ∈ M) (hleM : leB ∈ M) :
    IsDef M 2 fun xs ↦ IsModelLUB bSet leB (xs 0).1 (xs 1).1 :=
  let htr := hM.isTransitiveClass
  IsDef.congr (fun xs ↦ by
    simp only [IsModelLUB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦ and_congr
      ⟨fun h a ha ↦ h a.1 ha, fun h z hz ↦ h ⟨z, htr.mem_of_mem (xs 0).2 hz⟩ hz⟩
      ⟨fun h a ha hu ↦ h a.1 ha fun z hz ↦ hu ⟨z, htr.mem_of_mem (xs 0).2 hz⟩ hz,
        fun h u hu hle ↦ h ⟨u, htr.mem_of_mem hbM hu⟩ hu fun a ha ↦ hle a.1 ha⟩) <|
  (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
  ((IsDef.all ((IsDef.of_mem 0 1).imp (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 2))).and
    (IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp
      ((IsDef.all ((IsDef.of_mem 0 2).imp (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 1))).imp
        (isDef_pairMem_const hM ⟨leB, hleM⟩ 2 0)))))

/-- **Lemma `quadradinhodokunenparaatomicas` (1)** (`main.tex` L554–564, general relational
form for all `(B \ {0})`-names):
`⟦ẋ ∈ ẏ⟧ = ⋁_{(t, s) ∈ ẏ} (⟦t = ẋ⟧ · s)`. -/
theorem forcingBoolVal_mem_eq_bSup {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {x y : M} (hy : IsPName (bPoset bSet bZero) y.1) :
    let R := bSet.sep fun b ↦ ∃ t s : ZFSet.{u}, ∃ htM : t ∈ M,
      ZFSet.pair t s ∈ y.1 ∧ s ∈ bSet ∧
      b = bMul bSet leB bOne (forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x]) s
    R ∈ M ∧ forcingBoolVal M bSet leB bZero (.mem 0 1) ![x, y] = bSup bSet leB bZero R := by
  let htr := hM.isTransitiveClass
  have hbM := hB.1
  have hleM := hB.2.1
  have hb0M := htr.mem_of_mem hbM hB.2.2.1
  have hb1M := htr.mem_of_mem hbM hB.2.2.2.1
  obtain ⟨hbpM, hbplM⟩ := hB.bPoset_mem hM
  have hP := hB.isZFForcingPoset_bPoset hne
  have hdEq2 : IsDef M 2 (fun xs : Fin 2 → M ↦
      PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) (xs 0).1
        (.equal 0 1) ![xs 1, x]) := by
    have hd0 := (zfDef_forces 2 ((SetFormula.equal (n := 2) 0 1).toBoundedFormula)).toIsDef hM
    let cs : Fin 4 → M := ![⟨bPoset bSet bZero, hbpM⟩, ⟨bPosLe bSet leB bZero, hbplM⟩,
      ⟨bOne, hb1M⟩, x]
    let g : Fin 6 → Fin (4 + 2) := ![4, 0, 1, 2, 5, 3]
    refine ((hd0.relabel g).fixLeft cs).congr fun xs ↦ ?_
    have hg0 : Fin.addCases cs xs (g 0) = xs 0 := by
      rw [show g 0 = Fin.natAdd 4 (0 : Fin 2) from rfl]
      exact Fin.addCases_right (0 : Fin 2)
    have hg1 : Fin.addCases cs xs (g 1) = cs 0 := by
      rw [show g 1 = Fin.castAdd 2 (0 : Fin 4) from rfl]
      exact Fin.addCases_left (0 : Fin 4)
    have hg2 : Fin.addCases cs xs (g 2) = cs 1 := by
      rw [show g 2 = Fin.castAdd 2 (1 : Fin 4) from rfl]
      exact Fin.addCases_left (1 : Fin 4)
    have hg3 : Fin.addCases cs xs (g 3) = cs 2 := by
      rw [show g 3 = Fin.castAdd 2 (2 : Fin 4) from rfl]
      exact Fin.addCases_left (2 : Fin 4)
    have htail : (fun i : Fin 2 ↦ Fin.addCases cs xs (g i.succ.succ.succ.succ)) = ![xs 1, x] :=
      funext fun i ↦ by
        fin_cases i
        · have h4 : g ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩).succ.succ.succ.succ =
              Fin.natAdd 4 (1 : Fin 2) := rfl
          rw [h4]; exact Fin.addCases_right (1 : Fin 2)
        · have h5 : g ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩).succ.succ.succ.succ =
              Fin.castAdd 2 (3 : Fin 4) := rfl
          rw [h5]; exact Fin.addCases_left (3 : Fin 4)
    rw [pNameForces_iff_forces hM hP hbpM]
    simp only [Function.comp_apply, hg0, hg1, hg2, hg3, htail, cs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdVal : IsDef M 2 (fun xs : Fin 2 → M ↦
      (xs 0).1 = forcingBoolVal M bSet leB bZero (.equal 0 1) ![xs 1, x]) := by
    have hdSet : IsDef M 2 (fun xs : Fin 2 → M ↦
        (xs 0).1 ∈ bPoset bSet bZero ∧
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) (xs 0).1
          (.equal 0 1) ![xs 1, x]) :=
      (IsDef.of_mem_const 0 ⟨bPoset bSet bZero, hbpM⟩).and hdEq2
    have hdLUB := isDef_isModelLUB hM hbM hleM
    refine IsDef.congr (fun xs ↦ by
      simp only [forcingBoolVal, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      obtain ⟨hSM, hSsub⟩ := sep_pNameForces_mem hM hB hne (.equal 0 1) ![xs 1, x]
      have hSepEq := bSet_sep_bPoset_eq (bSet := bSet) (bZero := bZero) (fun b ↦
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b (.equal 0 1) ![xs 1, x])
      constructor
      · intro h0
        refine ⟨⟨_, hSepEq ▸ hSM⟩, rfl, ?_⟩
        dsimp only
        rw [hSepEq, h0]
        exact isModelLUB_bSup hB hSM hSsub
      · rintro ⟨S, hSeq, hlub⟩
        have hSeq' : S.1 = bSet.sep (fun b ↦ b ∈ bPoset bSet bZero ∧
            PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b
              (.equal 0 1) ![xs 1, x]) :=
          hSeq
        rw [hSeq', hSepEq] at hlub
        exact (bSup_eq_of_isModelLUB hB hlub).symm) <|
      IsDef.ex (((hM.isDef_eq_sep (P := fun ys b ↦ b ∈ bPoset bSet bZero ∧
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b (.equal 0 1) ![ys 0, x])
        hbM hdSet).relabel ![0, 2]).and (hdLUB.relabel ![0, 1]))
  let R := bSet.sep fun b ↦ ∃ t s : ZFSet.{u}, ∃ htM : t ∈ M,
    ZFSet.pair t s ∈ y.1 ∧ s ∈ bSet ∧
    b = bMul bSet leB bOne (forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x]) s
  have hRM : R ∈ M := by
    have hdMul := isDef_isBMul hM hbM hleM
    refine IsDef.sep_mem htr hM.satisfiesComprehension hbM ?_
    refine IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨t, s, htM, hts, hsB, heq⟩
        have hvB := forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![⟨t, htM⟩, x]
        exact ⟨⟨t, htM⟩, ⟨s, htr.mem_of_mem hbM hsB⟩,
          ⟨_, htr.mem_of_mem hbM hvB⟩, hts, hsB, rfl, (isBMul_iff hB hM hvB hsB).mpr heq⟩
      · rintro ⟨t, s, v, hts, hsB, hv, hm⟩
        have hv' : v.1 = forcingBoolVal M bSet leB bZero (.equal 0 1) ![t, x] := hv
        have hvB := forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![t, x]
        exact ⟨t.1, s.1, t.2, hts, hsB, (isBMul_iff hB hM hvB hsB).mp (hv' ▸ hm)⟩) <|
      IsDef.ex (IsDef.ex (IsDef.ex <|
        (isDef_pairMem_const hM y 2 1).and <|
        (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
        (hdVal.relabel ![0, 2]).and <|
        (hdMul.relabel ![0, 1, 3])))
  refine ⟨hRM, bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.mem 0 1) ![x, y])
    (bSup_mem hB hRM ZFSet.sep_subset) fun b hb ↦ ?_⟩
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.mem 0 1) ![x, y] hb]
  change PNameForcesMem (bPoset bSet bZero) (bPosLe bSet leB bZero) b x.1 y.1 ↔ _
  rw [pNameForcesMem_iff]
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  constructor
  · rintro ⟨_, hdense⟩
    have hmul0 :
        bMul bSet leB bOne b (bNeg bSet leB bZero bOne (bSup bSet leB bZero R)) = bZero := by
      by_contra hne0
      let q := bMul bSet leB bOne b (bNeg bSet leB bZero bOne (bSup bSet leB bZero R))
      have hqB : q ∈ bSet := bMul_mem hB hM hbB (bNeg_mem hB (bSup_mem hB hRM ZFSet.sep_subset))
      have hq_pos : q ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hqB, hne0⟩
      have hqb : ZFSet.pair q b ∈ bPosLe bSet leB bZero :=
        pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hbB
          (bNeg_mem hB (bSup_mem hB hRM ZFSet.sep_subset)), hq_pos, hb⟩
      obtain ⟨r, hr_pos, hrq, t, s, hts, hrs, hfeq⟩ := hdense q hq_pos hqb
      have hrB : r ∈ bSet := (mem_bPoset_iff.mp hr_pos).1
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem y.2 hts)
      obtain ⟨_, _, heq, hs_pos, _⟩ := (isPName_iff.mp hy) (ZFSet.pair t s) hts
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      have hsB : s ∈ bSet := (mem_bPoset_iff.mp hs_pos).1
      have hfeq' : PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r
          (.equal 0 1) ![⟨t, htM⟩, x] := by
        change PNameForcesEq (bPoset bSet bZero) (bPosLe bSet leB bZero) r t x.1
        rw [pNameForcesEq_iff_forcesEq hP] at hfeq ⊢
        exact ZFSet.forcesEq_symm hfeq
      have hr_le_val : ZFSet.pair r
          (forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x]) ∈ leB :=
        (pNameForces_iff_le_forcingBoolVal hM hB hne (.equal 0 1) ![⟨t, htM⟩, x] hr_pos).mp hfeq'
      have hr_le_elem : ZFSet.pair r
          (bMul bSet leB bOne (forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x]) s) ∈
          leB :=
        le_bMul hB hM (forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![⟨t, htM⟩, x]) hsB hrB
          hr_le_val (pair_mem_bPosLe_iff.mp hrs).1
      have hr_le_sup : ZFSet.pair r (bSup bSet leB bZero R) ∈ leB :=
        bLe_trans hB hrB
          (bMul_mem hB hM (forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![⟨t, htM⟩, x]) hsB)
          (bSup_mem hB hRM ZFSet.sep_subset) hr_le_elem
          (le_bSup hB hRM ZFSet.sep_subset (ZFSet.mem_sep.mpr ⟨bMul_mem hB hM
            (forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![⟨t, htM⟩, x]) hsB,
            t, s, htM, hts, hsB, rfl⟩))
      have hr_le_neg : ZFSet.pair r
          (bNeg bSet leB bZero bOne (bSup bSet leB bZero R)) ∈ leB :=
        bLe_trans hB hrB hqB (bNeg_mem hB (bSup_mem hB hRM ZFSet.sep_subset))
          (pair_mem_bPosLe_iff.mp hrq).1
          (bMul_le_right hB hM hbB (bNeg_mem hB (bSup_mem hB hRM ZFSet.sep_subset)))
      exact (mem_bPoset_iff.mp hr_pos).2
        ((bNeg_spec hB (bSup_mem hB hRM ZFSet.sep_subset)).2.1 r hrB hr_le_sup hr_le_neg)
    have hb_le_nn : ZFSet.pair b
        (bNeg bSet leB bZero bOne (bNeg bSet leB bZero bOne (bSup bSet leB bZero R))) ∈ leB :=
      (bLe_bNeg_iff hB hM (bNeg_mem hB (bSup_mem hB hRM ZFSet.sep_subset)) hbB).mpr hmul0
    exact bEq_of_forall_bPoset_le_aux hB hM (bSup_mem hB hRM ZFSet.sep_subset) hb_le_nn
  · intro hb_le_sup
    refine ⟨hb, fun q hq hqb ↦ ?_⟩
    have hqB : q ∈ bSet := (mem_bPoset_iff.mp hq).1
    have hqle : ZFSet.pair q (bSup bSet leB bZero R) ∈ leB :=
      bLe_trans hB hqB hbB (bSup_mem hB hRM ZFSet.sep_subset)
        (pair_mem_bPosLe_iff.mp hqb).1 hb_le_sup
    obtain ⟨hqRM, hmul⟩ := bMul_bSup_eq hB hM hqB hRM ZFSet.sep_subset
    have hq_eq : bMul bSet leB bOne q (bSup bSet leB bZero R) = q :=
      bLe_antisymm hB (bMul_mem hB hM hqB (bSup_mem hB hRM ZFSet.sep_subset)) hqB
        (bMul_le_left hB hM hqB (bSup_mem hB hRM ZFSet.sep_subset))
        (le_bMul hB hM hqB (bSup_mem hB hRM ZFSet.sep_subset) hqB (bLe_refl hB hqB) hqle)
    have hex : ∃ z ∈ R, bMul bSet leB bOne q z ≠ bZero := by
      by_contra! hall
      have hsub0 : bSet.sep (fun w ↦ ∃ z ∈ R, w = bMul bSet leB bOne q z) ⊆ {bZero} := by
        intro w hw
        obtain ⟨_, z, hzR, rfl⟩ := ZFSet.mem_sep.mp hw
        exact ZFSet.mem_singleton.mpr (hall z hzR)
      have hq0 : ZFSet.pair q bZero ∈ leB := by
        rw [← hq_eq, hmul]
        exact bSup_le hB hqRM ZFSet.sep_subset hB.2.2.1 fun w hw ↦ by
          rw [ZFSet.mem_singleton.mp (hsub0 hw)]
          exact bZero_le hB hB.2.2.1
      exact (mem_bPoset_iff.mp hq).2 (bLe_antisymm hB hqB hB.2.2.1 hq0 (bZero_le hB hqB))
    obtain ⟨z, hzR, hqz_ne⟩ := hex
    obtain ⟨_, t, s, htM, hts, hsB, rfl⟩ := ZFSet.mem_sep.mp hzR
    let v := forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x]
    have hvB : v ∈ bSet := forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![⟨t, htM⟩, x]
    let r := bMul bSet leB bOne q (bMul bSet leB bOne v s)
    have hrB : r ∈ bSet := bMul_mem hB hM hqB (bMul_mem hB hM hvB hsB)
    have hr_pos : r ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hrB, hqz_ne⟩
    have hrq : ZFSet.pair r q ∈ bPosLe bSet leB bZero :=
      pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hqB (bMul_mem hB hM hvB hsB), hr_pos, hq⟩
    have hrvs : ZFSet.pair r (bMul bSet leB bOne v s) ∈ leB :=
      bMul_le_right hB hM hqB (bMul_mem hB hM hvB hsB)
    have hrs : ZFSet.pair r s ∈ bPosLe bSet leB bZero := by
      obtain ⟨_, _, heq, hs_pos, _⟩ := (isPName_iff.mp hy) (ZFSet.pair t s) hts
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      exact pair_mem_bPosLe_iff.mpr ⟨bLe_trans hB hrB (bMul_mem hB hM hvB hsB) hsB hrvs
        (bMul_le_right hB hM hvB hsB), hr_pos, hs_pos⟩
    have hrv : ZFSet.pair r v ∈ leB :=
      bLe_trans hB hrB (bMul_mem hB hM hvB hsB) hvB hrvs (bMul_le_left hB hM hvB hsB)
    have hfeq' := (pNameForces_iff_le_forcingBoolVal hM hB hne (.equal 0 1)
      ![⟨t, htM⟩, x] hr_pos).mpr hrv
    have hfeq : PNameForcesEq (bPoset bSet bZero) (bPosLe bSet leB bZero) r x.1 t := by
      change PNameForcesEq (bPoset bSet bZero) (bPosLe bSet leB bZero) r t x.1 at hfeq'
      rw [pNameForcesEq_iff_forcesEq hP] at hfeq' ⊢
      exact ZFSet.forcesEq_symm hfeq'
    exact ⟨r, hr_pos, hrq, t, s, hts, hrs, hfeq⟩
where
  bEq_of_forall_bPoset_le_aux {M : ZFClass.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
      (hM : M.IsZFModel) {b u : ZFSet.{u}} (hu : u ∈ bSet)
      (hnn : ZFSet.pair b (bNeg bSet leB bZero bOne (bNeg bSet leB bZero bOne u)) ∈ leB) :
      ZFSet.pair b u ∈ leB := by
    rwa [bNeg_bNeg hB hM hu] at hnn

/-- **Lemma `quadradinhodokunenparaatomicas` (1)** (`main.tex` L557, functional-name form):
when `ẏ ∈ M^B_fun` is a functional name,
`⟦ẋ ∈ ẏ⟧ = ⋁_{t ∈ dom(ẏ)} (⟦t = ẋ⟧ · ẏ(t))`. -/
theorem forcingBoolVal_mem_eq_bSup_functional {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {x y : M} (hyFn : IsFunctionalName (bPoset bSet bZero) y.1) :
    let R := bSet.sep fun b ↦ ∃ t ∈ nameDom y.1, ∃ htM : t ∈ M,
      b = bMul bSet leB bOne (forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x])
        (ZFSet.zfApp y.1 t)
    R ∈ M ∧ forcingBoolVal M bSet leB bZero (.mem 0 1) ![x, y] = bSup bSet leB bZero R := by
  obtain ⟨hRM0, heq0⟩ := forcingBoolVal_mem_eq_bSup hM hB hne hyFn.isPName
  have hR_eq : (bSet.sep fun b ↦ ∃ t ∈ nameDom y.1, ∃ htM : t ∈ M,
      b = bMul bSet leB bOne (forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x])
        (ZFSet.zfApp y.1 t)) =
    (bSet.sep fun b ↦ ∃ t s : ZFSet.{u}, ∃ htM : t ∈ M,
      ZFSet.pair t s ∈ y.1 ∧ s ∈ bSet ∧
      b = bMul bSet leB bOne (forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨t, htM⟩, x]) s) := by
    ext b
    simp only [ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨t, htDom, htM, rfl⟩
      obtain ⟨s, hts⟩ := mem_nameDom_iff.mp htDom
      obtain ⟨_, _, heq, hs_pos, _⟩ := (isPName_iff.mp hyFn.isPName) (ZFSet.pair t s) hts
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      have hs_eq : ZFSet.zfApp y.1 t = s := ZFSet.zfApp_eq_of_pair_mem hyFn.isZFPartialFunc hts
      exact ⟨t, s, htM, hts, (mem_bPoset_iff.mp hs_pos).1, by rw [hs_eq]⟩
    · rintro ⟨t, s, htM, hts, _, rfl⟩
      have hs_eq : ZFSet.zfApp y.1 t = s := ZFSet.zfApp_eq_of_pair_mem hyFn.isZFPartialFunc hts
      exact ⟨t, mem_nameDom_iff.mpr ⟨s, hts⟩, htM, by rw [hs_eq]⟩
  rw [hR_eq]
  exact ⟨hRM0, heq0⟩

/-- **Lemma `quadradinhodokunenparaatomicas` (2)** (`main.tex` L558):
`⟦ẋ = ẏ⟧ = ⋀_{t ∈ dom(ẋ) ∪ dom(ẏ)} (⟦t ∈ ẋ⟧ ↔ ⟦t ∈ ẏ⟧)`. -/
theorem forcingBoolVal_equal_eq_bInf {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) (x y : M) :
    let I := bSet.sep fun b ↦ ∃ t ∈ nameDom x.1 ∪ nameDom y.1, ∃ htM : t ∈ M,
      b = bBihimp bSet leB bZero bOne
        (forcingBoolVal M bSet leB bZero (.mem 0 1) ![⟨t, htM⟩, x])
        (forcingBoolVal M bSet leB bZero (.mem 0 1) ![⟨t, htM⟩, y])
    I ∈ M ∧ forcingBoolVal M bSet leB bZero (.equal 0 1) ![x, y] = bInf bSet leB bOne I := by
  let htr := hM.isTransitiveClass
  have hbM := hB.1
  have hleM := hB.2.1
  have hb0M := htr.mem_of_mem hbM hB.2.2.1
  have hb1M := htr.mem_of_mem hbM hB.2.2.2.1
  obtain ⟨hbpM, hbplM⟩ := hB.bPoset_mem hM
  have hP := hB.isZFForcingPoset_bPoset hne
  let D := nameDom x.1 ∪ nameDom y.1
  have hDM : D ∈ M := by
    have hD1 : nameDom x.1 ∈ M :=
      (IsDef.ex (isDef_pairMem_const hM x 1 0)).congr (fun _ ↦
        ⟨fun ⟨p, hp⟩ ↦ ⟨⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem x.2 hp)⟩, hp⟩,
          fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩⟩) |>.sep_mem htr hM.satisfiesComprehension
        (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem x.2))
    have hD2 : nameDom y.1 ∈ M :=
      (IsDef.ex (isDef_pairMem_const hM y 1 0)).congr (fun _ ↦
        ⟨fun ⟨p, hp⟩ ↦ ⟨⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem y.2 hp)⟩, hp⟩,
          fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩⟩) |>.sep_mem htr hM.satisfiesComprehension
        (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem y.2))
    exact hM.isRudimentaryClosed.union_mem hD1 hD2
  have mkValDef : ∀ z : M, IsDef M 2 (fun xs : Fin 2 → M ↦
      (xs 0).1 = forcingBoolVal M bSet leB bZero (.mem 0 1) ![xs 1, z]) := by
    intro z
    have hdMem2 : IsDef M 2 (fun xs : Fin 2 → M ↦
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) (xs 0).1
          (.mem 0 1) ![xs 1, z]) := by
      have hd0 := (zfDef_forces 2 ((SetFormula.mem (n := 2) 0 1).toBoundedFormula)).toIsDef hM
      let cs : Fin 4 → M := ![⟨bPoset bSet bZero, hbpM⟩, ⟨bPosLe bSet leB bZero, hbplM⟩,
        ⟨bOne, hb1M⟩, z]
      let g : Fin 6 → Fin (4 + 2) := ![4, 0, 1, 2, 5, 3]
      refine ((hd0.relabel g).fixLeft cs).congr fun xs ↦ ?_
      have hg0 : Fin.addCases cs xs (g 0) = xs 0 := by
        rw [show g 0 = Fin.natAdd 4 (0 : Fin 2) from rfl]
        exact Fin.addCases_right (0 : Fin 2)
      have hg1 : Fin.addCases cs xs (g 1) = cs 0 := by
        rw [show g 1 = Fin.castAdd 2 (0 : Fin 4) from rfl]
        exact Fin.addCases_left (0 : Fin 4)
      have hg2 : Fin.addCases cs xs (g 2) = cs 1 := by
        rw [show g 2 = Fin.castAdd 2 (1 : Fin 4) from rfl]
        exact Fin.addCases_left (1 : Fin 4)
      have hg3 : Fin.addCases cs xs (g 3) = cs 2 := by
        rw [show g 3 = Fin.castAdd 2 (2 : Fin 4) from rfl]
        exact Fin.addCases_left (2 : Fin 4)
      have htail : (fun i : Fin 2 ↦ Fin.addCases cs xs (g i.succ.succ.succ.succ)) = ![xs 1, z] :=
        funext fun i ↦ by
          fin_cases i
          · have h4 : g ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩).succ.succ.succ.succ =
                Fin.natAdd 4 (1 : Fin 2) := rfl
            rw [h4]; exact Fin.addCases_right (1 : Fin 2)
          · have h5 : g ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩).succ.succ.succ.succ =
                Fin.castAdd 2 (3 : Fin 4) := rfl
            rw [h5]; exact Fin.addCases_left (3 : Fin 4)
      rw [pNameForces_iff_forces hM hP hbpM]
      simp only [Function.comp_apply, hg0, hg1, hg2, hg3, htail, cs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdSet : IsDef M 2 (fun xs : Fin 2 → M ↦
        (xs 0).1 ∈ bPoset bSet bZero ∧
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) (xs 0).1
          (.mem 0 1) ![xs 1, z]) :=
      (IsDef.of_mem_const 0 ⟨bPoset bSet bZero, hbpM⟩).and hdMem2
    have hdLUB := isDef_isModelLUB hM hbM hleM
    refine IsDef.congr (fun xs ↦ by
      simp only [forcingBoolVal, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      obtain ⟨hSM, hSsub⟩ := sep_pNameForces_mem hM hB hne (.mem 0 1) ![xs 1, z]
      have hSepEq := bSet_sep_bPoset_eq (bSet := bSet) (bZero := bZero) (fun b ↦
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b (.mem 0 1) ![xs 1, z])
      constructor
      · intro h0
        refine ⟨⟨_, hSepEq ▸ hSM⟩, rfl, ?_⟩
        dsimp only
        rw [hSepEq, h0]
        exact isModelLUB_bSup hB hSM hSsub
      · rintro ⟨S, hSeq, hlub⟩
        have hSeq' : S.1 = bSet.sep (fun b ↦ b ∈ bPoset bSet bZero ∧
            PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b (.mem 0 1) ![xs 1, z]) :=
          hSeq
        rw [hSeq', hSepEq] at hlub
        exact (bSup_eq_of_isModelLUB hB hlub).symm) <|
      IsDef.ex (((hM.isDef_eq_sep (P := fun ys b ↦ b ∈ bPoset bSet bZero ∧
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b (.mem 0 1) ![ys 0, z])
        hbM hdSet).relabel ![0, 2]).and (hdLUB.relabel ![0, 1]))
  let I := bSet.sep fun b ↦ ∃ t ∈ D, ∃ htM : t ∈ M,
    b = bBihimp bSet leB bZero bOne
      (forcingBoolVal M bSet leB bZero (.mem 0 1) ![⟨t, htM⟩, x])
      (forcingBoolVal M bSet leB bZero (.mem 0 1) ![⟨t, htM⟩, y])
  have hIM : I ∈ M := by
    let hdBih : IsDef M 3 fun xs ↦
        (xs 0).1 ∈ bSet ∧ (xs 1).1 ∈ bSet ∧
          (xs 2).1 = bBihimp bSet leB bZero bOne (xs 0).1 (xs 1).1 :=
      IsDef.congr (fun xs ↦ by
        simp only [bBihimp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        refine and_congr_right fun h0 ↦ and_congr_right fun h1 ↦ ?_
        have h12 := bHimp_mem hB hM h0 h1
        have h21 := bHimp_mem hB hM h1 h0
        constructor
        · intro heq
          exact ⟨⟨_, htr.mem_of_mem hbM h12⟩, ⟨_, htr.mem_of_mem hbM h21⟩,
            (isBHimp_iff hB hM h0 h1).mpr rfl, (isBHimp_iff hB hM h1 h0).mpr rfl,
            (isBMul_iff hB hM h12 h21).mpr heq⟩
        · rintro ⟨a, b, ha, hb, hm⟩
          have ha' := (isBHimp_iff hB hM h0 h1).mp ha
          have hb' := (isBHimp_iff hB hM h1 h0).mp hb
          rw [ha', hb'] at hm
          exact (isBMul_iff hB hM h12 h21).mp hm) <|
      (IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
      (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
      IsDef.ex (IsDef.ex <|
        ((isDef_isBHimp hM hbM hleM hb0M hb1M).relabel ![2, 3, 1]).and <|
        ((isDef_isBHimp hM hbM hleM hb0M hb1M).relabel ![3, 2, 0]).and <|
        (isDef_isBMul hM hbM hleM).relabel ![1, 0, 4])
    refine IsDef.sep_mem htr hM.satisfiesComprehension hbM ?_
    refine IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨t, htD, htM, heq⟩
        have hv1 := forcingBoolVal_mem_bSet hM hB hne (.mem 0 1) ![⟨t, htM⟩, x]
        have hv2 := forcingBoolVal_mem_bSet hM hB hne (.mem 0 1) ![⟨t, htM⟩, y]
        exact ⟨⟨t, htM⟩, ⟨_, htr.mem_of_mem hbM hv1⟩, ⟨_, htr.mem_of_mem hbM hv2⟩,
          htD, rfl, rfl, hv1, hv2, heq⟩
      · rintro ⟨t, v1, v2, htD, hv1, hv2, _, _, hb⟩
        have hv1' : v1.1 = forcingBoolVal M bSet leB bZero (.mem 0 1) ![t, x] := hv1
        have hv2' : v2.1 = forcingBoolVal M bSet leB bZero (.mem 0 1) ![t, y] := hv2
        exact ⟨t.1, htD, t.2, by rw [← hv1', ← hv2']; exact hb⟩) <|
      IsDef.ex (IsDef.ex (IsDef.ex <|
        (IsDef.of_mem_const 2 ⟨D, hDM⟩).and <|
        ((mkValDef x).relabel ![1, 2]).and <|
        ((mkValDef y).relabel ![0, 2]).and <|
        (hdBih.relabel ![1, 0, 3])))
  refine ⟨hIM, bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![x, y])
    (bInf_mem hB hM hIM ZFSet.sep_subset) fun b hb ↦ ?_⟩
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.equal 0 1) ![x, y] hb]
  change PNameForcesEq (bPoset bSet bZero) (bPosLe bSet leB bZero) b x.1 y.1 ↔ _
  rw [pNameForcesEq_iff]
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  have hbih_iff : ∀ u ∈ bSet, ∀ v ∈ bSet,
      (ZFSet.pair b (bBihimp bSet leB bZero bOne u v) ∈ leB ↔
        ∀ q ∈ bPoset bSet bZero, ZFSet.pair q b ∈ bPosLe bSet leB bZero →
          (ZFSet.pair q u ∈ leB ↔ ZFSet.pair q v ∈ leB)) := by
    intro u hu v hv
    have huv := bHimp_mem hB hM hu hv
    have hvu := bHimp_mem hB hM hv hu
    constructor
    · intro hbih q hq hqb
      have hqB : q ∈ bSet := (mem_bPoset_iff.mp hq).1
      have hqb' : ZFSet.pair q b ∈ leB := (pair_mem_bPosLe_iff.mp hqb).1
      have hqbih := bLe_trans hB hqB hbB (bMul_mem hB hM huv hvu) hqb' hbih
      have hq_uv : ZFSet.pair q (bHimp bSet leB bZero bOne u v) ∈ leB :=
        bLe_trans hB hqB (bMul_mem hB hM huv hvu) huv hqbih (bMul_le_left hB hM huv hvu)
      have hq_vu : ZFSet.pair q (bHimp bSet leB bZero bOne v u) ∈ leB :=
        bLe_trans hB hqB (bMul_mem hB hM huv hvu) hvu hqbih (bMul_le_right hB hM huv hvu)
      exact ⟨fun hqu ↦ bLe_trans hB hqB (bMul_mem hB hM hu hqB) hv
        (le_bMul hB hM hu hqB hqB hqu (bLe_refl hB hqB))
        ((bMul_le_iff_le_bHimp hB hM hu hqB hv).mpr hq_uv),
       fun hqv ↦ bLe_trans hB hqB (bMul_mem hB hM hv hqB) hu
        (le_bMul hB hM hv hqB hqB hqv (bLe_refl hB hqB))
        ((bMul_le_iff_le_bHimp hB hM hv hqB hu).mpr hq_vu)⟩
    · intro hall
      have hhalf : ∀ w₁ ∈ bSet, ∀ w₂ ∈ bSet,
          (∀ q ∈ bPoset bSet bZero, ZFSet.pair q b ∈ bPosLe bSet leB bZero →
            ZFSet.pair q w₁ ∈ leB → ZFSet.pair q w₂ ∈ leB) →
          ZFSet.pair b (bHimp bSet leB bZero bOne w₁ w₂) ∈ leB := by
        intro w₁ hw₁ w₂ hw₂ hdir
        rw [← bMul_le_iff_le_bHimp hB hM hw₁ hbB hw₂]
        have hmul0 : bMul bSet leB bOne (bMul bSet leB bOne w₁ b)
            (bNeg bSet leB bZero bOne w₂) = bZero := by
          by_contra hne0
          let q := bMul bSet leB bOne (bMul bSet leB bOne w₁ b) (bNeg bSet leB bZero bOne w₂)
          have hqB : q ∈ bSet := bMul_mem hB hM (bMul_mem hB hM hw₁ hbB) (bNeg_mem hB hw₂)
          have hq_pos : q ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hqB, hne0⟩
          have hqw1b : ZFSet.pair q (bMul bSet leB bOne w₁ b) ∈ leB :=
            bMul_le_left hB hM (bMul_mem hB hM hw₁ hbB) (bNeg_mem hB hw₂)
          have hqb : ZFSet.pair q b ∈ bPosLe bSet leB bZero :=
            pair_mem_bPosLe_iff.mpr ⟨bLe_trans hB hqB (bMul_mem hB hM hw₁ hbB) hbB hqw1b
              (bMul_le_right hB hM hw₁ hbB), hq_pos, hb⟩
          have hqw1 : ZFSet.pair q w₁ ∈ leB :=
            bLe_trans hB hqB (bMul_mem hB hM hw₁ hbB) hw₁ hqw1b (bMul_le_left hB hM hw₁ hbB)
          have hqw2 : ZFSet.pair q w₂ ∈ leB := hdir q hq_pos hqb hqw1
          have hqnw2 : ZFSet.pair q (bNeg bSet leB bZero bOne w₂) ∈ leB :=
            bMul_le_right hB hM (bMul_mem hB hM hw₁ hbB) (bNeg_mem hB hw₂)
          exact hne0 ((bNeg_spec hB hw₂).2.1 q hqB hqw2 hqnw2)
        have hle_nn := (bLe_bNeg_iff hB hM (bNeg_mem hB hw₂) (bMul_mem hB hM hw₁ hbB)).mpr hmul0
        rwa [bNeg_bNeg hB hM hw₂] at hle_nn
      exact le_bMul hB hM huv hvu hbB
        (hhalf u hu v hv fun q hq hqb hqu ↦ (hall q hq hqb).mp hqu)
        (hhalf v hv u hu fun q hq hqb hqv ↦ (hall q hq hqb).mpr hqv)
  constructor
  · rintro ⟨_, hfor⟩
    refine le_bInf hB hM hIM ZFSet.sep_subset hbB fun z hz ↦ ?_
    obtain ⟨_, t, htD, htM, rfl⟩ := ZFSet.mem_sep.mp hz
    have hu := forcingBoolVal_mem_bSet hM hB hne (.mem 0 1) ![⟨t, htM⟩, x]
    have hv := forcingBoolVal_mem_bSet hM hB hne (.mem 0 1) ![⟨t, htM⟩, y]
    refine (hbih_iff _ hu _ hv).mpr fun q hq hqb ↦ ?_
    rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.mem 0 1) ![⟨t, htM⟩, x] hq,
        ← pNameForces_iff_le_forcingBoolVal hM hB hne (.mem 0 1) ![⟨t, htM⟩, y] hq]
    exact hfor t htD q hq hqb
  · intro hleI
    refine ⟨hb, fun t htD q hq hqb ↦ ?_⟩
    have htM : t ∈ M := htr.mem_of_mem hDM htD
    have hu := forcingBoolVal_mem_bSet hM hB hne (.mem 0 1) ![⟨t, htM⟩, x]
    have hv := forcingBoolVal_mem_bSet hM hB hne (.mem 0 1) ![⟨t, htM⟩, y]
    have hmemI : bBihimp bSet leB bZero bOne
        (forcingBoolVal M bSet leB bZero (.mem 0 1) ![⟨t, htM⟩, x])
        (forcingBoolVal M bSet leB bZero (.mem 0 1) ![⟨t, htM⟩, y]) ∈ I :=
      ZFSet.mem_sep.mpr ⟨bMul_mem hB hM (bHimp_mem hB hM hu hv) (bHimp_mem hB hM hv hu),
        t, htD, htM, rfl⟩
    have hble_bih := bLe_trans hB hbB (bInf_mem hB hM hIM ZFSet.sep_subset)
      (bBihimp_mem hB hM hu hv) hleI
      (bInf_le hB hM hIM ZFSet.sep_subset hmemI)
    change PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q (.mem 0 1) ![⟨t, htM⟩, x] ↔
      PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q (.mem 0 1) ![⟨t, htM⟩, y]
    rw [pNameForces_iff_le_forcingBoolVal hM hB hne (.mem 0 1) ![⟨t, htM⟩, x] hq,
        pNameForces_iff_le_forcingBoolVal hM hB hne (.mem 0 1) ![⟨t, htM⟩, y] hq]
    exact (hbih_iff _ hu _ hv).mp hble_bih q hq hqb

/-- **Lemma `quadradinhokunenproperty` (1)** (`main.tex` L576): `⟦¬ φ⟧ = - ⟦φ⟧`. -/
theorem forcingBoolVal_not {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula n) (τ : Fin n → M) :
    forcingBoolVal M bSet leB bZero (.not φ) τ =
      bNeg bSet leB bZero bOne (forcingBoolVal M bSet leB bZero φ τ) := by
  have hv := forcingBoolVal_mem_bSet hM hB hne φ τ
  refine bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.not φ) τ) (bNeg_mem hB hv) fun b hb ↦ ?_
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.not φ) τ hb,
      bLe_bNeg_iff hB hM hv hbB]
  constructor
  · rintro ⟨_, hnot⟩
    by_contra hne0
    let q := bMul bSet leB bOne b (forcingBoolVal M bSet leB bZero φ τ)
    have hqB : q ∈ bSet := bMul_mem hB hM hbB hv
    have hq_pos : q ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hqB, hne0⟩
    have hqb : ZFSet.pair q b ∈ bPosLe bSet leB bZero :=
      pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hbB hv, hq_pos, hb⟩
    have hqf := (pNameForces_iff_le_forcingBoolVal hM hB hne φ τ hq_pos).mpr
      (bMul_le_right hB hM hbB hv)
    exact hnot q hq_pos hqb hqf
  · intro hmul0
    refine ⟨hb, fun q hq hqb hqf ↦ ?_⟩
    have hqB : q ∈ bSet := (mem_bPoset_iff.mp hq).1
    have hqv := (pNameForces_iff_le_forcingBoolVal hM hB hne φ τ hq).mp hqf
    have hq_le_mul : ZFSet.pair q (bMul bSet leB bOne b (forcingBoolVal M bSet leB bZero φ τ)) ∈
        leB :=
      le_bMul hB hM hbB hv hqB (pair_mem_bPosLe_iff.mp hqb).1 hqv
    rw [hmul0] at hq_le_mul
    exact (mem_bPoset_iff.mp hq).2 (bLe_antisymm hB hqB hB.2.2.1 hq_le_mul (bZero_le hB hqB))

/-- **Lemma `quadradinhokunenproperty` (2)** (`main.tex` L578): `⟦φ ∧ ψ⟧ = ⟦φ⟧ · ⟦ψ⟧`. -/
theorem forcingBoolVal_and {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ ψ : SetFormula n) (τ : Fin n → M) :
    forcingBoolVal M bSet leB bZero (.and φ ψ) τ =
      bMul bSet leB bOne
        (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ) := by
  have hv1 := forcingBoolVal_mem_bSet hM hB hne φ τ
  have hv2 := forcingBoolVal_mem_bSet hM hB hne ψ τ
  refine bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.and φ ψ) τ) (bMul_mem hB hM hv1 hv2) fun b hb ↦ ?_
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.and φ ψ) τ hb]
  change (PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ τ ∧
      PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b ψ τ) ↔
    ZFSet.pair b (bMul bSet leB bOne
      (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ)) ∈ leB
  rw [pNameForces_iff_le_forcingBoolVal hM hB hne φ τ hb,
      pNameForces_iff_le_forcingBoolVal hM hB hne ψ τ hb]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_bMul hB hM hv1 hv2 hbB h1 h2,
    fun hm ↦ ⟨bLe_trans hB hbB (bMul_mem hB hM hv1 hv2) hv1 hm (bMul_le_left hB hM hv1 hv2),
      bLe_trans hB hbB (bMul_mem hB hM hv1 hv2) hv2 hm (bMul_le_right hB hM hv1 hv2)⟩⟩

/-- **Lemma `quadradinhokunenproperty` (3)** (`main.tex` L580): `⟦φ ∨ ψ⟧ = ⟦φ⟧ + ⟦ψ⟧`. -/
theorem forcingBoolVal_or {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ ψ : SetFormula n) (τ : Fin n → M) :
    forcingBoolVal M bSet leB bZero (.or φ ψ) τ =
      bAdd bSet leB bZero
        (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ) := by
  have hP := hB.isZFForcingPoset_bPoset hne
  obtain ⟨hbpM, _⟩ := hB.bPoset_mem hM
  have hv1 := forcingBoolVal_mem_bSet hM hB hne φ τ
  have hv2 := forcingBoolVal_mem_bSet hM hB hne ψ τ
  have hadd := bAdd_mem hB hM hv1 hv2
  refine bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.or φ ψ) τ) hadd fun b hb ↦ ?_
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.or φ ψ) τ hb]
  change (b ∈ bPoset bSet bZero ∧ ∀ q ∈ bPoset bSet bZero, ZFSet.pair q b ∈ bPosLe bSet leB bZero →
      ∃ r ∈ bPoset bSet bZero, ZFSet.pair r q ∈ bPosLe bSet leB bZero ∧
        (PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r φ τ ∨
         PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r ψ τ)) ↔
    ZFSet.pair b (bAdd bSet leB bZero
      (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ)) ∈ leB
  constructor
  · rintro ⟨_, hfor⟩
    have hmul0 : bMul bSet leB bOne b (bNeg bSet leB bZero bOne
        (bAdd bSet leB bZero (forcingBoolVal M bSet leB bZero φ τ)
          (forcingBoolVal M bSet leB bZero ψ τ))) = bZero := by
      by_contra hne0
      let q := bMul bSet leB bOne b (bNeg bSet leB bZero bOne
        (bAdd bSet leB bZero (forcingBoolVal M bSet leB bZero φ τ)
          (forcingBoolVal M bSet leB bZero ψ τ)))
      have hqB : q ∈ bSet := bMul_mem hB hM hbB (bNeg_mem hB hadd)
      have hq_pos : q ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hqB, hne0⟩
      have hqb : ZFSet.pair q b ∈ bPosLe bSet leB bZero :=
        pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hbB (bNeg_mem hB hadd), hq_pos, hb⟩
      obtain ⟨r, hr_pos, hrq, hdisj⟩ := hfor q hq_pos hqb
      have hrB : r ∈ bSet := (mem_bPoset_iff.mp hr_pos).1
      have hr_le_add : ZFSet.pair r (bAdd bSet leB bZero
          (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ)) ∈ leB := by
        rcases hdisj with h1 | h2
        · exact bLe_trans hB hrB hv1 hadd
            ((pNameForces_iff_le_forcingBoolVal hM hB hne φ τ hr_pos).mp h1)
            (le_bAdd_left hB hM hv1 hv2)
        · exact bLe_trans hB hrB hv2 hadd
            ((pNameForces_iff_le_forcingBoolVal hM hB hne ψ τ hr_pos).mp h2)
            (le_bAdd_right hB hM hv1 hv2)
      have hr_le_neg : ZFSet.pair r (bNeg bSet leB bZero bOne
          (bAdd bSet leB bZero (forcingBoolVal M bSet leB bZero φ τ)
            (forcingBoolVal M bSet leB bZero ψ τ))) ∈ leB :=
        bLe_trans hB hrB hqB (bNeg_mem hB hadd) (pair_mem_bPosLe_iff.mp hrq).1
          (bMul_le_right hB hM hbB (bNeg_mem hB hadd))
      exact (mem_bPoset_iff.mp hr_pos).2 ((bNeg_spec hB hadd).2.1 r hrB hr_le_add hr_le_neg)
    have hnn := (bLe_bNeg_iff hB hM (bNeg_mem hB hadd) hbB).mpr hmul0
    rwa [bNeg_bNeg hB hM hadd] at hnn
  · intro hb_add
    refine ⟨hb, fun q hq hqb ↦ ?_⟩
    have hqB : q ∈ bSet := (mem_bPoset_iff.mp hq).1
    have hq_add : ZFSet.pair q (bAdd bSet leB bZero
        (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ)) ∈ leB :=
      bLe_trans hB hqB hbB hadd (pair_mem_bPosLe_iff.mp hqb).1 hb_add
    have hq_eq : bMul bSet leB bOne q (bAdd bSet leB bZero
        (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ)) = q :=
      bLe_antisymm hB (bMul_mem hB hM hqB hadd) hqB (bMul_le_left hB hM hqB hadd)
        (le_bMul hB hM hqB hadd hqB (bLe_refl hB hqB) hq_add)
    by_cases h1 : bMul bSet leB bOne q (forcingBoolVal M bSet leB bZero φ τ) ≠ bZero
    · let r := bMul bSet leB bOne q (forcingBoolVal M bSet leB bZero φ τ)
      have hrB : r ∈ bSet := bMul_mem hB hM hqB hv1
      have hr_pos : r ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hrB, h1⟩
      exact ⟨r, hr_pos, pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hqB hv1, hr_pos, hq⟩,
        .inl ((pNameForces_iff_le_forcingBoolVal hM hB hne φ τ hr_pos).mpr
          (bMul_le_right hB hM hqB hv1))⟩
    · push Not at h1
      have h2 : bMul bSet leB bOne q (forcingBoolVal M bSet leB bZero ψ τ) ≠ bZero := by
        intro h20
        have hq0 : ZFSet.pair q bZero ∈ leB := by
          rw [← hq_eq]
          have hdist := bMul_bAdd_le hB hM hqB hv1 hv2
          rw [h1, h20, bZero_bAdd hB hM hB.2.2.1] at hdist
          exact hdist
        exact (mem_bPoset_iff.mp hq).2 (bLe_antisymm hB hqB hB.2.2.1 hq0 (bZero_le hB hqB))
      let r := bMul bSet leB bOne q (forcingBoolVal M bSet leB bZero ψ τ)
      have hrB : r ∈ bSet := bMul_mem hB hM hqB hv2
      have hr_pos : r ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hrB, h2⟩
      exact ⟨r, hr_pos, pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hqB hv2, hr_pos, hq⟩,
        .inr ((pNameForces_iff_le_forcingBoolVal hM hB hne ψ τ hr_pos).mpr
          (bMul_le_right hB hM hqB hv2))⟩

/-- **Lemma `quadradinhokunenproperty` (4)** (`main.tex` L582): `⟦φ → ψ⟧ = ⟦¬ φ ∨ ψ⟧`. -/
theorem forcingBoolVal_imp {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ ψ : SetFormula n) (τ : Fin n → M) :
    forcingBoolVal M bSet leB bZero (.imp φ ψ) τ =
      forcingBoolVal M bSet leB bZero (.or (.not φ) ψ) τ := by
  have hv1 := forcingBoolVal_mem_bSet hM hB hne φ τ
  have hv2 := forcingBoolVal_mem_bSet hM hB hne ψ τ
  rw [forcingBoolVal_or hM hB hne (.not φ) ψ τ, forcingBoolVal_not hM hB hne φ τ]
  refine bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.imp φ ψ) τ) (bAdd_mem hB hM (bNeg_mem hB hv1) hv2)
    fun b hb ↦ ?_
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.imp φ ψ) τ hb]
  change (b ∈ bPoset bSet bZero ∧ ∀ q ∈ bPoset bSet bZero, ZFSet.pair q b ∈ bPosLe bSet leB bZero →
      ¬ (PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q φ τ ∧
         PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q (.not ψ) τ)) ↔
    ZFSet.pair b (bHimp bSet leB bZero bOne
      (forcingBoolVal M bSet leB bZero φ τ) (forcingBoolVal M bSet leB bZero ψ τ)) ∈ leB
  rw [← bMul_le_iff_le_bHimp hB hM hv1 hbB hv2]
  have hiff_mul : (ZFSet.pair (bMul bSet leB bOne (forcingBoolVal M bSet leB bZero φ τ) b)
      (forcingBoolVal M bSet leB bZero ψ τ) ∈ leB) ↔
    bMul bSet leB bOne (forcingBoolVal M bSet leB bZero φ τ)
      (bMul bSet leB bOne b (bNeg bSet leB bZero bOne (forcingBoolVal M bSet leB bZero ψ τ))) =
      bZero := by
    rw [← bMul_assoc hB hM hv1 hbB (bNeg_mem hB hv2),
      ← bLe_bNeg_iff hB hM (bNeg_mem hB hv2) (bMul_mem hB hM hv1 hbB),
      bNeg_bNeg hB hM hv2]
  rw [hiff_mul]
  constructor
  · rintro ⟨_, hfor⟩
    by_contra hne0
    let q := bMul bSet leB bOne (forcingBoolVal M bSet leB bZero φ τ)
      (bMul bSet leB bOne b (bNeg bSet leB bZero bOne (forcingBoolVal M bSet leB bZero ψ τ)))
    have hqB : q ∈ bSet := bMul_mem hB hM hv1 (bMul_mem hB hM hbB (bNeg_mem hB hv2))
    have hq_pos : q ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hqB, hne0⟩
    have hq_bn : ZFSet.pair q
        (bMul bSet leB bOne b (bNeg bSet leB bZero bOne (forcingBoolVal M bSet leB bZero ψ τ))) ∈
        leB :=
      bMul_le_right hB hM hv1 (bMul_mem hB hM hbB (bNeg_mem hB hv2))
    have hqb : ZFSet.pair q b ∈ bPosLe bSet leB bZero :=
      pair_mem_bPosLe_iff.mpr ⟨bLe_trans hB hqB
        (bMul_mem hB hM hbB (bNeg_mem hB hv2)) hbB hq_bn
        (bMul_le_left hB hM hbB (bNeg_mem hB hv2)), hq_pos, hb⟩
    have hqf := (pNameForces_iff_le_forcingBoolVal hM hB hne φ τ hq_pos).mpr
      (bMul_le_left hB hM hv1 (bMul_mem hB hM hbB (bNeg_mem hB hv2)))
    have hqn := (pNameForces_iff_le_forcingBoolVal hM hB hne (.not ψ) τ hq_pos).mpr
      ((forcingBoolVal_not hM hB hne ψ τ).symm ▸
        bLe_trans hB hqB (bMul_mem hB hM hbB (bNeg_mem hB hv2)) (bNeg_mem hB hv2) hq_bn
          (bMul_le_right hB hM hbB (bNeg_mem hB hv2)))
    exact hfor q hq_pos hqb ⟨hqf, hqn⟩
  · intro hmul0
    refine ⟨hb, fun q hq hqb ⟨hqf, hqn⟩ ↦ ?_⟩
    have hqB : q ∈ bSet := (mem_bPoset_iff.mp hq).1
    have hqv1 := (pNameForces_iff_le_forcingBoolVal hM hB hne φ τ hq).mp hqf
    have hqnv2 := (pNameForces_iff_le_forcingBoolVal hM hB hne (.not ψ) τ hq).mp hqn
    rw [forcingBoolVal_not hM hB hne ψ τ] at hqnv2
    have hq_le : ZFSet.pair q (bMul bSet leB bOne (forcingBoolVal M bSet leB bZero φ τ)
        (bMul bSet leB bOne b (bNeg bSet leB bZero bOne (forcingBoolVal M bSet leB bZero ψ τ)))) ∈
        leB :=
      le_bMul hB hM hv1 (bMul_mem hB hM hbB (bNeg_mem hB hv2)) hqB hqv1
        (le_bMul hB hM hbB (bNeg_mem hB hv2) hqB (pair_mem_bPosLe_iff.mp hqb).1 hqnv2)
    rw [hmul0] at hq_le
    exact (mem_bPoset_iff.mp hq).2 (bLe_antisymm hB hqB hB.2.2.1 hq_le (bZero_le hB hqB))

/-- **Lemma `quadradinhokunenproperty` (5)** (`main.tex` L584):
`⟦φ ↔ ψ⟧ = ⟦(φ → ψ) ∧ (ψ → φ)⟧`. -/
theorem forcingBoolVal_iff (M : ZFClass.{u}) (bSet leB bZero : ZFSet.{u})
    {n : ℕ} (φ ψ : SetFormula n) (τ : Fin n → M) :
    forcingBoolVal M bSet leB bZero (.iff φ ψ) τ =
      forcingBoolVal M bSet leB bZero (.and (.imp φ ψ) (.imp ψ φ)) τ := by
  simp only [forcingBoolVal]
  congr 1; ext b
  simp only [ZFSet.mem_sep]
  refine and_congr_right fun hb ↦ ?_
  change (b ∈ bPoset bSet bZero ∧
      (∀ q ∈ bPoset bSet bZero, ZFSet.pair q b ∈ bPosLe bSet leB bZero →
        ¬ (PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q φ τ ∧
           PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q (.not ψ) τ)) ∧
      (∀ r ∈ bPoset bSet bZero, ZFSet.pair r b ∈ bPosLe bSet leB bZero →
        ¬ (PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r (.not φ) τ ∧
           PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r ψ τ))) ↔
    ((b ∈ bPoset bSet bZero ∧
      ∀ q ∈ bPoset bSet bZero, ZFSet.pair q b ∈ bPosLe bSet leB bZero →
        ¬ (PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q φ τ ∧
           PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) q (.not ψ) τ)) ∧
     (b ∈ bPoset bSet bZero ∧
      ∀ r ∈ bPoset bSet bZero, ZFSet.pair r b ∈ bPosLe bSet leB bZero →
        ¬ (PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r ψ τ ∧
           PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r (.not φ) τ)))
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨hb, h1⟩, ⟨hb, fun r hr hrb ⟨hψ, hnφ⟩ ↦ h2 r hr hrb ⟨hnφ, hψ⟩⟩⟩,
    fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hb, h1, fun r hr hrb ⟨hnφ, hψ⟩ ↦ h2 r hr hrb ⟨hψ, hnφ⟩⟩⟩

/-- **Lemma `quadradinhokunenproperty` (6)** (`main.tex` L586):
`⟦∀ x φ(x)⟧ = ⋀ {⟦φ(ẋ)⟧ | ẋ ∈ M^B_fun}`. -/
theorem forcingBoolVal_all {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula (n + 1)) (τ : Fin n → M) :
    let S := bSet.sep fun b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
      b = forcingBoolVal M bSet leB bZero φ (Fin.snoc τ a)
    S ∈ M ∧ forcingBoolVal M bSet leB bZero (.all φ) τ = bInf bSet leB bOne S := by
  let htr := hM.isTransitiveClass
  have hbM := hB.1
  have hleM := hB.2.1
  have hb1M := htr.mem_of_mem hbM hB.2.2.2.1
  obtain ⟨hbpM, hbplM⟩ := hB.bPoset_mem hM
  have hP := hB.isZFForcingPoset_bPoset hne
  have hdFN := isDef_isFunctionalName hM hbpM
  have hdVal : IsDef M (n + 2) (fun xs : Fin (n + 2) → M ↦
      (xs 0).1 = forcingBoolVal M bSet leB bZero φ (xs ∘ Fin.succ)) := by
    have hd0 := (zfDef_forces (n + 1) φ.toBoundedFormula).toIsDef hM
    let cs : Fin 3 → M := ![⟨bPoset bSet bZero, hbpM⟩, ⟨bPosLe bSet leB bZero, hbplM⟩,
      ⟨bOne, hb1M⟩]
    let g : Fin (n + 1 + 4) → Fin (3 + (n + 2)) := fun i ↦
      if i.val = 0 then ⟨3, by omega⟩
      else if i.val = 1 then ⟨0, by omega⟩
      else if i.val = 2 then ⟨1, by omega⟩
      else if i.val = 3 then ⟨2, by omega⟩
      else ⟨i.val, by omega⟩
    have hdF : IsDef M (n + 2) (fun xs : Fin (n + 2) → M ↦
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) (xs 0).1 φ (xs ∘ Fin.succ)) := by
      refine ((hd0.relabel g).fixLeft cs).congr fun xs ↦ ?_
      have hg0 : Fin.addCases cs xs (g 0) = xs 0 := by
        rw [show g 0 = Fin.natAdd 3 (0 : Fin (n + 2)) from Fin.ext (by simp [g])]
        exact Fin.addCases_right (0 : Fin (n + 2))
      have hg1 : Fin.addCases cs xs (g 1) = cs 0 := by
        rw [show g 1 = Fin.castAdd (n + 2) (0 : Fin 3) from Fin.ext (by simp [g])]
        exact Fin.addCases_left (0 : Fin 3)
      have hg2 : Fin.addCases cs xs (g 2) = cs 1 := by
        rw [show g 2 = Fin.castAdd (n + 2) (1 : Fin 3) from
          Fin.ext (by simp [g, Nat.mod_eq_of_lt (by omega : 2 < n + 1 + 4)]; rfl)]
        exact Fin.addCases_left (1 : Fin 3)
      have hg3 : Fin.addCases cs xs (g 3) = cs 2 := by
        rw [show g 3 = Fin.castAdd (n + 2) (2 : Fin 3) from
          Fin.ext (by simp [g, Nat.mod_eq_of_lt (by omega : 3 < n + 1 + 4)]; rfl)]
        exact Fin.addCases_left (2 : Fin 3)
      have htail : (fun i : Fin (n + 1) ↦ Fin.addCases cs xs (g i.succ.succ.succ.succ)) =
          xs ∘ Fin.succ := funext fun i ↦ by
        rcases i with ⟨iv, hi⟩
        rw [show g (Fin.mk iv hi).succ.succ.succ.succ = Fin.natAdd 3 (Fin.mk iv hi).succ from
          Fin.ext (by
            dsimp only [g, Fin.val_succ, Fin.val_natAdd]
            split_ifs <;> (try dsimp only) <;> first | contradiction | omega)]
        exact Fin.addCases_right (Fin.mk iv hi).succ
      rw [pNameForces_iff_forces hM hP hbpM]
      simp only [Function.comp_apply, hg0, hg1, hg2, hg3, htail, cs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdSet : IsDef M (n + 2) (fun xs : Fin (n + 2) → M ↦
        (xs 0).1 ∈ bPoset bSet bZero ∧
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) (xs 0).1 φ (xs ∘ Fin.succ)) :=
      (IsDef.of_mem_const 0 ⟨bPoset bSet bZero, hbpM⟩).and hdF
    have hdLUB := isDef_isModelLUB hM hbM hleM
    refine IsDef.congr (fun xs ↦ by
      simp only [forcingBoolVal, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      obtain ⟨hSM, hSsub⟩ := sep_pNameForces_mem hM hB hne φ (xs ∘ Fin.succ)
      have hSepEq := bSet_sep_bPoset_eq (bSet := bSet) (bZero := bZero) (fun b ↦
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ (xs ∘ Fin.succ))
      constructor
      · intro h0
        refine ⟨⟨_, hSepEq ▸ hSM⟩, rfl, ?_⟩
        dsimp only
        rw [hSepEq, h0]
        exact isModelLUB_bSup hB hSM hSsub
      · rintro ⟨S, hSeq, hlub⟩
        have hSeq' : S.1 = bSet.sep (fun b ↦ b ∈ bPoset bSet bZero ∧
            PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ (xs ∘ Fin.succ)) :=
          hSeq
        rw [hSeq', hSepEq] at hlub
        exact (bSup_eq_of_isModelLUB hB hlub).symm) <|
      IsDef.ex (((hM.isDef_eq_sep (P := fun y b ↦ b ∈ bPoset bSet bZero ∧
        PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ y) hbM hdSet).relabel
        (Fin.cases 0 (fun i ↦ i.succ.succ))).and (hdLUB.relabel ![0, 1]))
  have hdSet : IsDef M (n + 1) fun xs ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
      (xs 0).1 = forcingBoolVal M bSet leB bZero φ (Fin.snoc (xs ∘ Fin.succ) a) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero]
      refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
      have hsnoc : ((Matrix.vecCons a xs) ∘
          Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0)) ∘ Fin.succ =
          Fin.snoc (xs ∘ Fin.succ) a :=
        funext fun k ↦ Fin.lastCases (by simp [-Fin.succ_last]) (fun j ↦ by simp) k
      exact iff_of_eq (by
        change ((xs 0).1 = forcingBoolVal M bSet leB bZero φ (Fin.snoc (xs ∘ Fin.succ) a)) =
          ((Matrix.vecCons a xs 1).1 = forcingBoolVal M bSet leB bZero φ
            (((Matrix.vecCons a xs) ∘ Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0)) ∘
              Fin.succ))
        rw [hsnoc]; rfl)) <|
      IsDef.ex ((hdFN.relabel ![0]).and
        (hdVal.relabel (Fin.cases 1 (Fin.snoc (fun i ↦ i.succ.succ) 0))))
  let S := bSet.sep fun b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
    b = forcingBoolVal M bSet leB bZero φ (Fin.snoc τ a)
  have hSM : S ∈ M :=
    hM.sep_mem_param (P := fun y b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
      b = forcingBoolVal M bSet leB bZero φ (Fin.snoc y a)) hbM hdSet τ
  refine ⟨hSM, bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.all φ) τ)
    (bInf_mem hB hM hSM ZFSet.sep_subset) fun b hb ↦ ?_⟩
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.all φ) τ hb]
  change (b ∈ bPoset bSet bZero ∧ ∀ σ : M, IsPName (bPoset bSet bZero) σ.1 →
      PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) b φ (Fin.snoc τ σ)) ↔
    ZFSet.pair b (bInf bSet leB bOne S) ∈ leB
  constructor
  · rintro ⟨_, hall⟩
    refine le_bInf hB hM hSM ZFSet.sep_subset hbB fun z hz ↦ ?_
    obtain ⟨_, a, haFn, rfl⟩ := ZFSet.mem_sep.mp hz
    exact (pNameForces_iff_le_forcingBoolVal hM hB hne φ (Fin.snoc τ a) hb).mp
      (hall a haFn.isPName)
  · intro hble
    refine ⟨hb, fun σ hσP ↦ ?_⟩
    let σr : M := ⟨retractName bSet leB bZero σ.1,
      (IsZFModel.retractName_mem_and_def hM hB).1 _ σ.2⟩
    have hmemS : forcingBoolVal M bSet leB bZero φ (Fin.snoc τ σr) ∈ S :=
      ZFSet.mem_sep.mpr ⟨forcingBoolVal_mem_bSet hM hB hne φ (Fin.snoc τ σr),
        σr, retractName_isFunctionalName hM hB σ.1 σ.2, rfl⟩
    have hble_r : ZFSet.pair b (forcingBoolVal M bSet leB bZero φ (Fin.snoc τ σr)) ∈ leB :=
      bLe_trans hB hbB (bInf_mem hB hM hSM ZFSet.sep_subset)
        (forcingBoolVal_mem_bSet hM hB hne φ (Fin.snoc τ σr)) hble
        (bInf_le hB hM hSM ZFSet.sep_subset hmemS)
    have hfr := (pNameForces_iff_le_forcingBoolVal hM hB hne φ (Fin.snoc τ σr) hb).mpr hble_r
    rw [pNameForces_iff_forces hM hP hbpM] at hfr ⊢
    exact Forces.congr_eq hP φ.toBoundedFormula (fun i ↦ Fin.lastCases
      (by
        have hfeq := ZFSet.forcesEq_symm
          ((forcesEq_one_retractName hM hB hne σ.1 σ.2 hσP).mono hP hb (hP.2.2.2.2 b hb))
        simpa [σr] using hfeq)
      (fun j ↦ by simpa using ZFSet.forcesEq_refl hP hb (τ j).1) i) hfr

/-- **Lemma `quadradinhokunenproperty` (7)** (`main.tex` L588):
`⟦∃ x φ(x)⟧ = ⋁ {⟦φ(ẋ)⟧ | ẋ ∈ M^B_fun}`. -/
theorem forcingBoolVal_ex {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula (n + 1)) (τ : Fin n → M) :
    let S := bSet.sep fun b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
      b = forcingBoolVal M bSet leB bZero φ (Fin.snoc τ a)
    S ∈ M ∧ forcingBoolVal M bSet leB bZero (.ex φ) τ = bSup bSet leB bZero S := by
  let htr := hM.isTransitiveClass
  have hbM := hB.1
  obtain ⟨hSM, _⟩ := forcingBoolVal_all hM hB hne φ τ
  let S := bSet.sep fun b ↦ ∃ a : M, IsFunctionalName (bPoset bSet bZero) a.1 ∧
    b = forcingBoolVal M bSet leB bZero φ (Fin.snoc τ a)
  refine ⟨hSM, bEq_of_forall_bPoset_le hM hB
    (forcingBoolVal_mem_bSet hM hB hne (.ex φ) τ)
    (bSup_mem hB hSM ZFSet.sep_subset) fun b hb ↦ ?_⟩
  have hbB : b ∈ bSet := (mem_bPoset_iff.mp hb).1
  rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.ex φ) τ hb]
  change (b ∈ bPoset bSet bZero ∧ ∀ q ∈ bPoset bSet bZero, ZFSet.pair q b ∈ bPosLe bSet leB bZero →
      ∃ r ∈ bPoset bSet bZero, ZFSet.pair r q ∈ bPosLe bSet leB bZero ∧
        ∃ σ : M, IsPName (bPoset bSet bZero) σ.1 ∧
          PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r φ (Fin.snoc τ σ)) ↔
    ZFSet.pair b (bSup bSet leB bZero S) ∈ leB
  constructor
  · rintro ⟨_, hex⟩
    have hmul0 :
        bMul bSet leB bOne b (bNeg bSet leB bZero bOne (bSup bSet leB bZero S)) = bZero := by
      by_contra hne0
      let q := bMul bSet leB bOne b (bNeg bSet leB bZero bOne (bSup bSet leB bZero S))
      have hqB : q ∈ bSet := bMul_mem hB hM hbB (bNeg_mem hB (bSup_mem hB hSM ZFSet.sep_subset))
      have hq_pos : q ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hqB, hne0⟩
      have hqb : ZFSet.pair q b ∈ bPosLe bSet leB bZero :=
        pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hbB
          (bNeg_mem hB (bSup_mem hB hSM ZFSet.sep_subset)), hq_pos, hb⟩
      obtain ⟨r, hr_pos, hrq, σ, hσP, hrf⟩ := hex q hq_pos hqb
      have hrB : r ∈ bSet := (mem_bPoset_iff.mp hr_pos).1
      let σr : M := ⟨retractName bSet leB bZero σ.1,
        (IsZFModel.retractName_mem_and_def hM hB).1 _ σ.2⟩
      have hrf' : PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) r φ
          (Fin.snoc τ σr) := by
        have hP := hB.isZFForcingPoset_bPoset hne
        obtain ⟨hbpM, _⟩ := hB.bPoset_mem hM
        rw [pNameForces_iff_forces hM hP hbpM] at hrf ⊢
        exact Forces.congr_eq hP φ.toBoundedFormula (fun i ↦ Fin.lastCases
          (by
            have hfeq :=
              (forcesEq_one_retractName hM hB hne σ.1 σ.2 hσP).mono hP
                hr_pos (hP.2.2.2.2 r hr_pos)
            simpa [σr] using hfeq)
          (fun j ↦ by simpa using ZFSet.forcesEq_refl hP hr_pos (τ j).1) i) hrf
      have hr_le_val :=
        (pNameForces_iff_le_forcingBoolVal hM hB hne φ (Fin.snoc τ σr) hr_pos).mp hrf'
      have hmemS : forcingBoolVal M bSet leB bZero φ (Fin.snoc τ σr) ∈ S :=
        ZFSet.mem_sep.mpr ⟨forcingBoolVal_mem_bSet hM hB hne φ (Fin.snoc τ σr),
          σr, retractName_isFunctionalName hM hB σ.1 σ.2, rfl⟩
      have hr_le_sup : ZFSet.pair r (bSup bSet leB bZero S) ∈ leB :=
        bLe_trans hB hrB (forcingBoolVal_mem_bSet hM hB hne φ (Fin.snoc τ σr))
          (bSup_mem hB hSM ZFSet.sep_subset) hr_le_val
          (le_bSup hB hSM ZFSet.sep_subset hmemS)
      have hr_le_neg : ZFSet.pair r
          (bNeg bSet leB bZero bOne (bSup bSet leB bZero S)) ∈ leB :=
        bLe_trans hB hrB hqB (bNeg_mem hB (bSup_mem hB hSM ZFSet.sep_subset))
          (pair_mem_bPosLe_iff.mp hrq).1
          (bMul_le_right hB hM hbB (bNeg_mem hB (bSup_mem hB hSM ZFSet.sep_subset)))
      exact (mem_bPoset_iff.mp hr_pos).2
        ((bNeg_spec hB (bSup_mem hB hSM ZFSet.sep_subset)).2.1 r hrB hr_le_sup hr_le_neg)
    have hnn := (bLe_bNeg_iff hB hM (bNeg_mem hB (bSup_mem hB hSM ZFSet.sep_subset)) hbB).mpr hmul0
    rwa [bNeg_bNeg hB hM (bSup_mem hB hSM ZFSet.sep_subset)] at hnn
  · intro hb_sup
    refine ⟨hb, fun q hq hqb ↦ ?_⟩
    have hqB : q ∈ bSet := (mem_bPoset_iff.mp hq).1
    have hq_sup : ZFSet.pair q (bSup bSet leB bZero S) ∈ leB :=
      bLe_trans hB hqB hbB (bSup_mem hB hSM ZFSet.sep_subset) (pair_mem_bPosLe_iff.mp hqb).1 hb_sup
    obtain ⟨hqSM, hmul⟩ := bMul_bSup_eq hB hM hqB hSM ZFSet.sep_subset
    have hq_eq : bMul bSet leB bOne q (bSup bSet leB bZero S) = q :=
      bLe_antisymm hB (bMul_mem hB hM hqB (bSup_mem hB hSM ZFSet.sep_subset)) hqB
        (bMul_le_left hB hM hqB (bSup_mem hB hSM ZFSet.sep_subset))
        (le_bMul hB hM hqB (bSup_mem hB hSM ZFSet.sep_subset) hqB (bLe_refl hB hqB) hq_sup)
    have hex : ∃ z ∈ S, bMul bSet leB bOne q z ≠ bZero := by
      by_contra! hall
      have hsub0 : bSet.sep (fun w ↦ ∃ z ∈ S, w = bMul bSet leB bOne q z) ⊆ {bZero} := by
        intro w hw
        obtain ⟨_, z, hzS, rfl⟩ := ZFSet.mem_sep.mp hw
        exact ZFSet.mem_singleton.mpr (hall z hzS)
      have hq0 : ZFSet.pair q bZero ∈ leB := by
        rw [← hq_eq, hmul]
        exact bSup_le hB hqSM ZFSet.sep_subset hB.2.2.1 fun w hw ↦ by
          rw [ZFSet.mem_singleton.mp (hsub0 hw)]
          exact bZero_le hB hB.2.2.1
      exact (mem_bPoset_iff.mp hq).2 (bLe_antisymm hB hqB hB.2.2.1 hq0 (bZero_le hB hqB))
    obtain ⟨z, hzS, hqz_ne⟩ := hex
    obtain ⟨_, a, haFn, rfl⟩ := ZFSet.mem_sep.mp hzS
    have hvB := forcingBoolVal_mem_bSet hM hB hne φ (Fin.snoc τ a)
    let r := bMul bSet leB bOne q (forcingBoolVal M bSet leB bZero φ (Fin.snoc τ a))
    have hrB : r ∈ bSet := bMul_mem hB hM hqB hvB
    have hr_pos : r ∈ bPoset bSet bZero := mem_bPoset_iff.mpr ⟨hrB, hqz_ne⟩
    refine ⟨r, hr_pos, pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM hqB hvB, hr_pos, hq⟩,
      a, haFn.isPName, ?_⟩
    exact (pNameForces_iff_le_forcingBoolVal hM hB hne φ (Fin.snoc τ a) hr_pos).mpr
      (bMul_le_right hB hM hqB hvB)

end ForcingBoolValLaws


/-! ### 3. Equality of `⟦φ⟧` and `‖φ‖` (`Lemma Equalityofboolanvalues` &
`Corolary osquadradinhossaoiguais`) -/

section EqualityOfBoolVals

/-- **Lemma `Equalityofboolanvalues`** (`main.tex` L613–664): for all functional `B`-names
`ẋ, ẏ ∈ M^B_fun`:
1. `⟦ẋ ∈ ẏ⟧ = ‖ẋ ∈ ẏ‖`.
2. `⟦ẋ = ẏ⟧ = ‖ẋ = ẏ‖`. -/
theorem forcingBoolVal_atomic_eq_bv {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) :
    ∀ k : Bool × ZFSet.{u} × ZFSet.{u},
      ∀ (hxM : k.2.1 ∈ M) (hyM : k.2.2 ∈ M),
      IsFunctionalName (bPoset bSet bZero) k.2.1 →
      IsFunctionalName (bPoset bSet bZero) k.2.2 →
      if k.1 = true then
        forcingBoolVal M bSet leB bZero (.equal 0 1) ![⟨k.2.1, hxM⟩, ⟨k.2.2, hyM⟩] =
          bvEqM bSet leB bZero bOne k.2.1 k.2.2
      else
        forcingBoolVal M bSet leB bZero (.mem 0 1) ![⟨k.2.1, hxM⟩, ⟨k.2.2, hyM⟩] =
          bvMemM bSet leB bZero bOne k.2.1 k.2.2 := by
  let htr := hM.isTransitiveClass
  have heq_symm : ∀ {a b : M},
      forcingBoolVal M bSet leB bZero (.equal 0 1) ![a, b] =
        forcingBoolVal M bSet leB bZero (.equal 0 1) ![b, a] := by
    intro a b
    have hP := hB.isZFForcingPoset_bPoset hne
    obtain ⟨hbpM, _⟩ := hB.bPoset_mem hM
    refine bEq_of_forall_bPoset_le hM hB
      (forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![a, b])
      (forcingBoolVal_mem_bSet hM hB hne (.equal 0 1) ![b, a]) fun p hp ↦ ?_
    rw [← pNameForces_iff_le_forcingBoolVal hM hB hne (.equal 0 1) ![a, b] hp,
        ← pNameForces_iff_le_forcingBoolVal hM hB hne (.equal 0 1) ![b, a] hp,
        pNameForces_iff_forces hM hP hbpM, pNameForces_iff_forces hM hP hbpM]
    exact ⟨fun hf ↦ ZFSet.forcesEq_symm hf, fun hf ↦ ZFSet.forcesEq_symm hf⟩
  intro k
  induction k using wf_atomicRel.induction with
  | h k ih =>
    rcases k with ⟨b, x, y⟩
    intro hxM hyM hxFn hyFn
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(forcingBoolVal_mem_eq_bSup hM hB hne (x := ⟨x, hxM⟩) (y := ⟨y, hyM⟩)
        hyFn.isPName).2, bvMemM_unfold]
      congr 1; ext z
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨t, s, htM, hts, hsB, rfl⟩
        obtain ⟨_, _, heq, _, htFn⟩ := (isFunctionalName_iff.mp hyFn).2 (ZFSet.pair t s) hts
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
        have hih := ih (true, x, t)
          (atomicRel_eq_mem (x := x) (mem_nameDom_iff.mpr ⟨s, hts⟩)) hxM htM hxFn htFn
        simp only [↓reduceIte] at hih
        exact ⟨t, s, hts, hsB, by rw [heq_symm, hih, bvEqM_symm hM hB hxM htM]⟩
      · rintro ⟨t, s, hts, hsB, rfl⟩
        have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hyM hts)
        obtain ⟨_, _, heq, _, htFn⟩ := (isFunctionalName_iff.mp hyFn).2 (ZFSet.pair t s) hts
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
        have hih := ih (true, x, t)
          (atomicRel_eq_mem (x := x) (mem_nameDom_iff.mpr ⟨s, hts⟩)) hxM htM hxFn htFn
        simp only [↓reduceIte] at hih
        exact ⟨t, s, htM, hts, hsB, by rw [heq_symm, hih, bvEqM_symm hM hB hxM htM]⟩
    | true =>
      simp only [↓reduceIte]
      rw [(forcingBoolVal_equal_eq_bInf hM hB hne ⟨x, hxM⟩ ⟨y, hyM⟩).2,
        (bvEqM_eq_bInf_bBihimp hM hB hxM hyM).2]
      congr 1; ext z
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨t, htD, htM, rfl⟩
        have htFn : IsFunctionalName (bPoset bSet bZero) t := by
          rcases ZFSet.mem_union.mp htD with htx | hty
          · obtain ⟨s, hts⟩ := mem_nameDom_iff.mp htx
            obtain ⟨_, _, heq, _, htFn⟩ := (isFunctionalName_iff.mp hxFn).2 (ZFSet.pair t s) hts
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
            exact htFn
          · obtain ⟨s, hts⟩ := mem_nameDom_iff.mp hty
            obtain ⟨_, _, heq, _, htFn⟩ := (isFunctionalName_iff.mp hyFn).2 (ZFSet.pair t s) hts
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
            exact htFn
        have hih1 := ih (false, t, x) (atomicRel_mem_left_eq htD) htM hxM htFn hxFn
        have hih2 := ih (false, t, y) (atomicRel_mem_right_eq htD) htM hyM htFn hyFn
        simp only [Bool.false_eq_true, ↓reduceIte] at hih1 hih2
        exact ⟨t, htD, by rw [hih1, hih2]⟩
      · rintro ⟨t, htD, rfl⟩
        have htM : t ∈ M := by
          rcases ZFSet.mem_union.mp htD with htx | hty
          · obtain ⟨s, hts⟩ := mem_nameDom_iff.mp htx
            exact pair_left_mem_of_isTransitive htr (htr.mem_of_mem hxM hts)
          · obtain ⟨s, hts⟩ := mem_nameDom_iff.mp hty
            exact pair_left_mem_of_isTransitive htr (htr.mem_of_mem hyM hts)
        have htFn : IsFunctionalName (bPoset bSet bZero) t := by
          rcases ZFSet.mem_union.mp htD with htx | hty
          · obtain ⟨s, hts⟩ := mem_nameDom_iff.mp htx
            obtain ⟨_, _, heq, _, htFn⟩ := (isFunctionalName_iff.mp hxFn).2 (ZFSet.pair t s) hts
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
            exact htFn
          · obtain ⟨s, hts⟩ := mem_nameDom_iff.mp hty
            obtain ⟨_, _, heq, _, htFn⟩ := (isFunctionalName_iff.mp hyFn).2 (ZFSet.pair t s) hts
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
            exact htFn
        have hih1 := ih (false, t, x) (atomicRel_mem_left_eq htD) htM hxM htFn hxFn
        have hih2 := ih (false, t, y) (atomicRel_mem_right_eq htD) htM hyM htFn hyFn
        simp only [Bool.false_eq_true, ↓reduceIte] at hih1 hih2
        exact ⟨t, htD, htM, by rw [hih1, hih2]⟩

/-- **Corollary `osquadradinhossaoiguais`** (`main.tex` L666–672): for every formula `φ` of the
forcing language with functional `(B \ {0})`-names `τ`, `⟦φ(τ)⟧ = ‖φ(τ)‖_B`. -/
theorem forcingBoolVal_eq_bvEvalM {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) :
    ∀ {n : ℕ} (φ : SetFormula n) (τ : Fin n → M),
      (∀ k : Fin n, IsFunctionalName (bPoset bSet bZero) (τ k).1) →
      forcingBoolVal M bSet leB bZero φ τ = bvEvalM M bSet leB bZero bOne φ τ := by
  intro n φ
  induction φ with
  | falsum =>
    intro τ _
    refine bLe_antisymm hB (forcingBoolVal_mem_bSet hM hB hne .falsum τ) hB.2.2.1 ?_
      (bZero_le hB (forcingBoolVal_mem_bSet hM hB hne .falsum τ))
    obtain ⟨hSM, hSsub⟩ := sep_pNameForces_mem hM hB hne .falsum τ
    refine bSup_le hB hSM hSsub hB.2.2.1 fun b hb ↦ ?_
    obtain ⟨_, hbot⟩ := ZFSet.mem_sep.mp hb
    exact hbot.elim
  | equal i j =>
    intro τ hτ
    have h := forcingBoolVal_atomic_eq_bv hM hB hne (true, (τ i).1, (τ j).1)
      (τ i).2 (τ j).2 (hτ i) (hτ j)
    simp only [↓reduceIte] at h
    exact h
  | mem i j =>
    intro τ hτ
    have h := forcingBoolVal_atomic_eq_bv hM hB hne (false, (τ i).1, (τ j).1)
      (τ i).2 (τ j).2 (hτ i) (hτ j)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  | not φ ih =>
    intro τ hτ
    rw [forcingBoolVal_not hM hB hne φ τ, ih τ hτ]
    rfl
  | and φ ψ ihφ ihψ =>
    intro τ hτ
    rw [forcingBoolVal_and hM hB hne φ ψ τ, ihφ τ hτ, ihψ τ hτ]
    rfl
  | or φ ψ ihφ ihψ =>
    intro τ hτ
    rw [forcingBoolVal_or hM hB hne φ ψ τ, ihφ τ hτ, ihψ τ hτ]
    rfl
  | imp φ ψ ihφ ihψ =>
    intro τ hτ
    rw [forcingBoolVal_imp hM hB hne φ ψ τ, forcingBoolVal_or hM hB hne (.not φ) ψ τ,
      forcingBoolVal_not hM hB hne φ τ, ihφ τ hτ, ihψ τ hτ]
    rfl
  | iff φ ψ ihφ ihψ =>
    intro τ hτ
    rw [forcingBoolVal_iff M bSet leB bZero φ ψ τ,
      forcingBoolVal_and hM hB hne (.imp φ ψ) (.imp ψ φ) τ,
      forcingBoolVal_imp hM hB hne φ ψ τ, forcingBoolVal_imp hM hB hne ψ φ τ,
      forcingBoolVal_or hM hB hne (.not φ) ψ τ, forcingBoolVal_or hM hB hne (.not ψ) φ τ,
      forcingBoolVal_not hM hB hne φ τ, forcingBoolVal_not hM hB hne ψ τ,
      ihφ τ hτ, ihψ τ hτ]
    rfl
  | all φ ih =>
    intro τ hτ
    rw [(forcingBoolVal_all hM hB hne φ τ).2]
    simp only [bvEvalM]
    congr 1; ext b
    simp only [ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun haFn ↦ ?_
    rw [ih (Fin.snoc τ a) (fun i ↦
      Fin.lastCases (by simpa using haFn) (fun j ↦ by simpa using hτ j) i)]
  | ex φ ih =>
    intro τ hτ
    rw [(forcingBoolVal_ex hM hB hne φ τ).2]
    simp only [bvEvalM]
    congr 1; ext b
    simp only [ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun haFn ↦ ?_
    rw [ih (Fin.snoc τ a) (fun i ↦
      Fin.lastCases (by simpa using haFn) (fun j ↦ by simpa using hτ j) i)]

end EqualityOfBoolVals


/-! ### 4. Boolean Forcing Relation and `Theorem HugoMicheltheorem1` (`L354–357`, `L677–697`) -/

section MainTheorem1

/-- **Definition `forcingrelationbooleanalgebra`** (`main.tex` L354–357): given a forcing poset
`(pSet, leSet, one)`, its complete Boolean algebra `B = roSet M pSet leSet` of regular open
sets, and the canonical dense morphism `i = toRoSetMap M pSet leSet : pSet → B \ {∅}`,
`p ⊩_B φ(a⃗)` holds iff `i(p) ≤ ‖φ(a⃗)‖_B`. -/
noncomputable def BooleanForces (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) (p : ZFSet.{u})
    {n : ℕ} (φ : SetFormula n) (a : Fin n → M) : Prop :=
  p ∈ pSet ∧
  ZFSet.pair (ZFSet.zfApp (toRoSetMap M pSet leSet) p)
    (bvEvalM M (roSet M pSet leSet) (roLe M pSet leSet) ∅ pSet φ a) ∈
    roLe M pSet leSet

/-- **Theorem `HugoMicheltheorem1`** (`main.tex` L677–697): for any forcing poset
`(pSet, leSet, one)` in `M`, canonical dense morphism `i : P → RO(P) \ {∅}`, retraction
`r : M^{RO(P) \ {∅}} → M^{RO(P)}_{fun}`, formula `φ(ẋ₁, ..., ẋₙ)`, and `P`-names
`ẋ₁, ..., ẋₙ`, for every `p ∈ P`:
`p ⊩*_P φ(ẋ₁, ..., ẋₙ) ↔ p ⊩_B φ(r(i_*(ẋ₁)), ..., r(i_*(ẋₙ)))`. -/
theorem hugoMichelTheorem1 {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    {n : ℕ} (φ : SetFormula n) (τ : Fin n → M) (hτ : ∀ k : Fin n, IsPName pSet (τ k).1)
    {p : ZFSet.{u}} (hp : p ∈ pSet) :
    PNameForces M pSet leSet p φ τ ↔
      BooleanForces M pSet leSet p φ
        (fun k ↦ ⟨retractName (roSet M pSet leSet) (roLe M pSet leSet) ∅
          (iPush (toRoSetMap M pSet leSet) (τ k).1),
          (IsZFModel.retractName_mem_and_def hM (isModelCBA_roSet hM hP hpM hleM)).1 _
            ((IsZFModel.iPush_mem_and_def hM
              (isZFDenseMorphism_toRoSetMap hM hP hpM hleM).1
              (isZFDenseMorphism_toRoSetMap hM hP hpM hleM).2.1.isZFPartialFunc).1
              _ (τ k).2)⟩) := by
  let B := roSet M pSet leSet
  let leB := roLe M pSet leSet
  let i := toRoSetMap M pSet leSet
  have hB : IsModelCBA M B leB ∅ pSet := isModelCBA_roSet hM hP hpM hleM
  have hne : (∅ : ZFSet.{u}) ≠ pSet := roZero_ne_roOne hP
  obtain ⟨hiM, hi⟩ := isZFDenseMorphism_toRoSetMap hM hP hpM hleM
  obtain ⟨hbpM, hbplM⟩ := hB.bPoset_mem hM
  have hBP := hB.isZFForcingPoset_bPoset hne
  let τi : Fin n → M := fun k ↦ ⟨iPush i (τ k).1,
    (IsZFModel.iPush_mem_and_def hM hiM hi.1.isZFPartialFunc).1 _ (τ k).2⟩
  let τri : Fin n → M := fun k ↦ ⟨retractName B leB ∅ (τi k).1,
    (IsZFModel.retractName_mem_and_def hM hB).1 _ (τi k).2⟩
  have hτiP : ∀ k : Fin n, IsPName (bPoset B ∅) (τi k).1 := fun k ↦
    isPName_iPush hi.1 (hτ k)
  have hτriFn : ∀ k : Fin n, IsFunctionalName (bPoset B ∅) (τri k).1 := fun k ↦
    retractName_isFunctionalName hM hB (τi k).1 (τi k).2
  have hip : ZFSet.zfApp i p ∈ bPoset B ∅ := zfApp_mem_of_isFunc hi.1 hp
  -- Step 1: dense morphism pushforward (`Theorem forcinganddensemorphism` (4))
  rw [pNameForces_iPush_iff hM hpM hbpM hbplM hiM hP hBP hi φ τ hτ hp]
  -- Step 2: Retraction preservation (`Lemma retractionpreservesforcing`)
  rw [retractionPreservesForcing hM hB hne φ τi hτiP hip]
  -- Step 3: Equivalence with `⟦φ(r(i_*(τ)))⟧` (`Lemma Booleanvalueforces`)
  rw [pNameForces_iff_le_forcingBoolVal hM hB hne φ τri hip]
  -- Step 4: Equality `⟦φ(r(i_*(τ)))⟧ = ‖φ(r(i_*(τ)))‖_B` (`Corolary osquadradinhossaoiguais`)
  rw [forcingBoolVal_eq_bvEvalM hM hB hne φ τri hτriFn]
  -- Step 5: `Def forcingrelationbooleanalgebra`
  exact ⟨fun hle ↦ ⟨hp, hle⟩, fun h ↦ h.2⟩

/-- Concrete intended-domain witness inside `Set.univ` for `hugoMichelTheorem1` on Example 1.2's
forcing poset `(ω, ≥, 0)`. -/
theorem hugoMichelTheorem1_omega {n : ℕ} (φ : SetFormula n) (τ : Fin n → Set.univ)
    (hτ : ∀ k : Fin n, IsPName Ordinal.omega0.toZFSet (τ k).1)
    {p : ZFSet.{u}} (hp : p ∈ Ordinal.omega0.toZFSet) :
    PNameForces Set.univ Ordinal.omega0.toZFSet omegaDualLe p φ τ ↔
      BooleanForces Set.univ Ordinal.omega0.toZFSet omegaDualLe p φ
        (fun k ↦ ⟨retractName
          (roSet Set.univ Ordinal.omega0.toZFSet omegaDualLe)
          (roLe Set.univ Ordinal.omega0.toZFSet omegaDualLe) ∅
          (iPush (toRoSetMap Set.univ Ordinal.omega0.toZFSet omegaDualLe) (τ k).1),
          trivial⟩) :=
  hugoMichelTheorem1 isZFCModel_univ.isZFModel isZFForcingPoset_omega trivial trivial φ τ hτ hp

end MainTheorem1


end Papers.arxiv_2605_26896
