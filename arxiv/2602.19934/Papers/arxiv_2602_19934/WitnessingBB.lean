module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.WitnessingUtils
import Mathlib.Tactic.FinCases

/-!
# Witnessing for Bounded Replacement: `PV_j(∥, α, b)` and `lemma_open_bb`

This module formalizes the parallel-oracle language `PVParLang i`, the universal theory
`PVParTheory i b hb tBound` (`PV_{i+1}(∥, α, b)`), and `lemma_open_bb` from Section 3.2
(`witnessing.tex:69-102`):

* `PVParFunc i`, `PVParLang i`, `pvToParHom i`, `pv0ToParHom i`.
* `PVParTheory i b hb tBound`, proved universal (`isUniversal_PVParTheory`) and closed under
  definition by cases (`closedUnderDefByCases_PVParTheory`).
* `lemma_open_bb_term` and `lemma_open_bb` (`witnessing.tex:85-102`): every `PVParLang i`-term
  can be evaluated simultaneously on `j < (b(|x|) + 1)^c` by a single `PVParLang i`-term.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

/-! ### Parallel-oracle language `PVParLang i` and universal theory `PVParTheory` -/

/-- Function symbols of `PV_{i+1}(∥, α, b)`: all `PV_{i+1}` symbols, binary oracle `α`, and
parallel query operators `Read_c` for every `c : ℕ`. -/
inductive PVParFunc (i : ℕ) : ℕ → Type
  | pv {k : ℕ} (f : PVFunc i k) : PVParFunc i k
  | alpha : PVParFunc i 2
  | read (c : ℕ) : PVParFunc i 2

/-- First-order language of `PV_{i+1}(∥, α, b)` (`witnessing.tex:69-80`). -/
@[expose]
def PVParLang (i : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := PVParFunc i
  Relations := PVRel

/-- Canonical inclusion `PVLang i →ᴸ PVParLang i`. -/
@[expose]
def pvToParHom (i : ℕ) : PVLang i →ᴸ PVParLang i where
  onFunction _ f := .pv f
  onRelation _ r := r

/-- Canonical inclusion `PVLang 0 →ᴸ PVParLang i`. -/
@[expose]
def pv0ToParHom (i : ℕ) : PVLang 0 →ᴸ PVParLang i :=
  (pvToParHom i).comp (pvLangHom (Nat.zero_le i))

theorem pv0ToParHom_onFunction (i : ℕ) {k : ℕ} (f : PVFunc 0 k) :
    (pv0ToParHom i).onFunction f = PVParFunc.pv (pvFuncLift (Nat.zero_le i) f) := by
  change (pvToParHom i).onFunction ((pvLangHom (Nat.zero_le i)).onFunction f) = _
  rw [pvLangHom_onFunction]; rfl

theorem pv0ToParHom_onRelation (i : ℕ) {k : ℕ} (r : PVRel k) :
    (pv0ToParHom i).onRelation r = r := by
  change (pvToParHom i).onRelation ((pvLangHom (Nat.zero_le i)).onRelation r) = r
  rw [pvLangHom_onRelation]; rfl

theorem pv0ToParHom_onSentence (i : ℕ) (σ : (PVLang 0).Sentence) :
    (pv0ToParHom i).onSentence σ =
      (pvToParHom i).onSentence ((pvLangHom (Nat.zero_le i)).onSentence σ) := by
  rw [pv0ToParHom, LHom.onSentence, LHom.onSentence, LHom.onSentence,
    LHom.onFormula, LHom.onFormula, LHom.onFormula]
  exact congrFun (LHom.comp_onBoundedFormula (pvToParHom i) (pvLangHom (Nat.zero_le i))) σ

/-- Universal `Read_c` axiom 1: valid input sequences of length `≤ (b(|x|) + 1)^c` produce valid
output sequences of the same length. -/
@[expose]
def pvReadAxiom1 (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b) (c : ℕ) :
    (PVParLang i).Sentence :=
  let e := pv0ToParHom i
  let lT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let xT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let rT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.func (.read c) ![lT, xT]
  let guard : (PVParLang i).Formula (Fin 2) :=
    (pvFuncT e (pvSeqIs 0) ![lT] =' pvOneT e) ⊓
    pvLe e (pvFuncT e (pvSeqLen 0) ![lT]) (pvFuncT e (pvBoundPow b hb c 0) ![xT])
  let concl : (PVParLang i).Formula (Fin 2) :=
    (pvFuncT e (pvSeqIs 0) ![rT] =' pvOneT e) ⊓
    (pvFuncT e (pvSeqLen 0) ![rT] =' pvFuncT e (pvSeqLen 0) ![lT])
  closeAllFin (guard ⟹ concl)

/-- Universal `Read_c` axiom 2: entry `j < Len(l)` of `Read_c(l, x)` equals `α((l_j)^1, (l_j)^2)`.
-/
@[expose]
def pvReadAxiom2 (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b) (c : ℕ) :
    (PVParLang i).Sentence :=
  let e := pv0ToParHom i
  let lT : (PVParLang i).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let xT : (PVParLang i).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let jT : (PVParLang i).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  let rT : (PVParLang i).Term (Fin 3 ⊕ Fin 0) := Term.func (.read c) ![lT, xT]
  let ljT := pvSeqGetT e lT jT
  let guard : (PVParLang i).Formula (Fin 3) :=
    (pvFuncT e (pvSeqIs 0) ![lT] =' pvOneT e) ⊓
    pvLe e (pvFuncT e (pvSeqLen 0) ![lT]) (pvFuncT e (pvBoundPow b hb c 0) ![xT]) ⊓
    pvLt e jT (pvFuncT e (pvSeqLen 0) ![lT])
  let concl : (PVParLang i).Formula (Fin 3) :=
    pvSeqGetT e rT jT ='
      Term.func .alpha ![pvFuncT e (pvFst 0) ![ljT], pvFuncT e (pvSnd 0) ![ljT] ]
  closeAllFin (guard ⟹ concl)

/-- Universal `Read_c` axiom 3: malformed or overly long inputs map to `0`. -/
@[expose]
def pvReadAxiom3 (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b) (c : ℕ) :
    (PVParLang i).Sentence :=
  let e := pv0ToParHom i
  let lT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let xT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let rT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.func (.read c) ![lT, xT]
  let guard : (PVParLang i).Formula (Fin 2) :=
    (pvFuncT e (pvSeqIs 0) ![lT] =' pvOneT e) ⊓
    pvLe e (pvFuncT e (pvSeqLen 0) ![lT]) (pvFuncT e (pvBoundPow b hb c 0) ![xT])
  closeAllFin ((∼guard) ⟹ (rT =' pvZeroT e))

/-- All `Read_c` axioms for `c : ℕ`. -/
@[expose]
def pvReadAxioms (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b) : (PVParLang i).Theory :=
  {σ | ∃ c : ℕ, σ = pvReadAxiom1 i b hb c ∨ σ = pvReadAxiom2 i b hb c ∨ σ = pvReadAxiom3 i b hb c}

/-- Universal oracle growth-bound axiom `∀ x y, α(x, y) ≤ tBound(x, y)`. -/
@[expose]
def pvAlphaBoundAxiom (i : ℕ) (tBound : PVFunc i 2) : (PVParLang i).Sentence :=
  let xT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let yT : (PVParLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  closeAllFin (pvLe (pv0ToParHom i) (Term.func .alpha ![xT, yT])
    (Term.func (.pv tBound) ![xT, yT]))

/-- **Definition (`witnessing.tex:69-80`)**: The universal parallel-oracle theory
`PV_{i+1}(∥, α, b)` with oracle output bound `α(x, y) ≤ tBound(x, y)`. -/
@[expose]
def PVParTheory (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b) (tBound : PVFunc i 2) :
    (PVParLang i).Theory :=
  (pvToParHom i).onTheory (TPV i) ∪ pvReadAxioms i b hb ∪ {pvAlphaBoundAxiom i tBound}

instance isUniversal_PVParTheory (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b)
    (tBound : PVFunc i 2) : (PVParTheory i b hb tBound).IsUniversal := by
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with (h1 | h2) | h3
  · exact (isUniversal_onTheory (pvToParHom i) (T := TPV i)).isUniversal_of_mem h1
  · rcases h2 with ⟨c, rfl | rfl | rfl⟩
    · exact isUniversal_closeAllFin
        (((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).imp
          ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF))
    · exact isUniversal_closeAllFin
        ((((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).inf
            ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
              (BoundedFormula.IsAtomic.equal _ _).isQF.not)).imp
          (BoundedFormula.IsAtomic.equal _ _).isQF)
    · exact isUniversal_closeAllFin
        (((BoundedFormula.IsAtomic.equal _ _).isQF.inf
            (BoundedFormula.IsAtomic.rel _ _).isQF).not.imp
          (BoundedFormula.IsAtomic.equal _ _).isQF)
  · rw [Set.mem_singleton_iff] at h3
    subst h3
    exact isUniversal_closeAllFin (BoundedFormula.IsAtomic.rel _ _).isQF

theorem pv0ToParHom_onTheory_TPV0_subset (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b)
    (tBound : PVFunc i 2) :
    (pv0ToParHom i).onTheory (TPV 0) ⊆ PVParTheory i b hb tBound := by
  rintro σ ⟨τ, hτ, rfl⟩
  exact Or.inl (Or.inl ⟨(pvLangHom (Nat.zero_le i)).onSentence τ,
    pvLangHom_onTheory_TPV_subset (Nat.zero_le i) ⟨τ, hτ, rfl⟩, (pv0ToParHom_onSentence i τ).symm⟩)

theorem closedUnderDefByCases_PVParTheory (i : ℕ) (b : PVFunc 0 1) (hb : IsValidBound b)
    (tBound : PVFunc i 2) {U : (PVParLang i).Theory} :
    ClosedUnderDefByCases (PVParTheory i b hb tBound ∪ U) :=
  lemmapvifthenelse (pv0ToParHom i) (fun _ R => ⟨R, pv0ToParHom_onRelation i R⟩)
    (PVParTheory i b hb tBound ∪ U)
    ((pv0ToParHom_onTheory_TPV0_subset i b hb tBound).trans Set.subset_union_left)

/-! ### `PVParTheory` semantic realization helpers -/

theorem par_models_TPV {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b} {tBound : PVFunc i 2}
    {M : Type*} [(PVParLang i).Structure M] [hM : M ⊨ PVParTheory i b hb tBound] :
    let _ : (PVLang i).Structure M := (pvToParHom i).reduct M
    M ⊨ TPV i := by
  let _ : (PVLang i).Structure M := (pvToParHom i).reduct M
  exact (LHom.onTheory_model (pvToParHom i) (TPV i)).mp
    (Theory.Model.mono hM (Set.subset_union_of_subset_left Set.subset_union_left _))

theorem par_models_TPV0 {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b} {tBound : PVFunc i 2}
    {M : Type*} [(PVParLang i).Structure M] [hM : M ⊨ PVParTheory i b hb tBound] :
    let _ : (PVLang 0).Structure M := (pv0ToParHom i).reduct M
    M ⊨ TPV 0 := by
  let _ : (PVLang 0).Structure M := (pv0ToParHom i).reduct M
  exact (LHom.onTheory_model (pv0ToParHom i) (TPV 0)).mp
    (Theory.Model.mono hM (pv0ToParHom_onTheory_TPV0_subset i b hb tBound))

private theorem pv0_nat_rel' (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun' {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

private theorem par_reduct_rel {i : ℕ} {M : Type*} [(PVParLang i).Structure M] (a b : M) :
    @Structure.RelMap (PVLang 0) M ((pv0ToParHom i).reduct M) 2
        (pvId.onRelation PVRel.le) ![a, b] ↔
      Structure.RelMap (L := PVParLang i) PVRel.le ![a, b] := by
  change Structure.RelMap (L := PVParLang i) ((pv0ToParHom i).onRelation PVRel.le) ![a, b] ↔ _
  rw [pv0ToParHom_onRelation]

private theorem par_reduct_fun {i k : ℕ} {M : Type*} [(PVParLang i).Structure M]
    (f : PVFunc 0 k) (v : Fin k → M) :
    @Structure.funMap (PVLang 0) M ((pv0ToParHom i).reduct M) k (pvId.onFunction f) v =
      Structure.funMap ((pv0ToParHom i).onFunction f) v := by
  rfl

private theorem par_var2_realize {i m : ℕ} {M : Type*} [(PVParLang i).Structure M]
    (v : Fin (m + 2) → M) :
    (fun k : Fin 2 =>
      (![(Term.var (Sum.inl 0) : (PVParLang i).Term (Fin (m + 2) ⊕ Fin 0)),
        Term.var (Sum.inl 1)] k).realize (Sum.elim v (default : Fin 0 → M))) = ![v 0, v 1] := by
  ext k; fin_cases k <;> rfl

theorem realize_pvAlphaBoundAxiom {i : ℕ} {tBound : PVFunc i 2}
    {M : Type*} [(PVParLang i).Structure M] :
    M ⊨ pvAlphaBoundAxiom i tBound ↔
      ∀ x y : M, Structure.RelMap (L := PVParLang i) PVRel.le
        ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, y],
          Structure.funMap (L := PVParLang i) (.pv tBound) ![x, y] ] := by
  rw [pvAlphaBoundAxiom, realize_closeAllFin]
  refine ⟨fun h x y => by
    simpa only [Formula.Realize, realize_pvLe, pv0ToParHom_onRelation, Term.realize,
      par_var2_realize, Matrix.cons_val_zero, Matrix.cons_val_one] using h ![x, y],
    fun h v => by
    simpa only [Formula.Realize, realize_pvLe, pv0ToParHom_onRelation, Term.realize,
      par_var2_realize] using h (v 0) (v 1)⟩

theorem realize_pvReadAxiom1 {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b} (c : ℕ)
    {M : Type*} [(PVParLang i).Structure M] :
    M ⊨ pvReadAxiom1 i b hb c ↔
      ∀ l x : M,
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqIs 0)) ![l] =
          Structure.funMap ((pv0ToParHom i).onFunction (pvOne 0)) ![] →
        Structure.RelMap (L := PVParLang i) PVRel.le
          ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![l],
            Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x] ] →
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqIs 0))
            ![Structure.funMap (L := PVParLang i) (PVParFunc.read c) ![l, x] ] =
          Structure.funMap ((pv0ToParHom i).onFunction (pvOne 0)) ![] ∧
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0))
            ![Structure.funMap (L := PVParLang i) (PVParFunc.read c) ![l, x] ] =
          Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![l] := by
  rw [pvReadAxiom1, realize_closeAllFin]
  refine ⟨fun h l x his hlen => by
    have h' := h ![l, x]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_pvLe, pv0ToParHom_onRelation, realize_pvFuncT1,
      realize_pvOneT, Term.realize, Sum.elim_inl, par_var2_realize, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h'
    exact h' ⟨his, hlen⟩,
    fun h v => by
    simpa only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_pvLe, pv0ToParHom_onRelation, realize_pvFuncT1,
      realize_pvOneT, Term.realize, Sum.elim_inl, par_var2_realize] using
      fun ⟨his, hlen⟩ => h (v 0) (v 1) his hlen⟩

theorem realize_pvReadAxiom2 {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b} (c : ℕ)
    {M : Type*} [(PVParLang i).Structure M] :
    M ⊨ pvReadAxiom2 i b hb c ↔
      ∀ l x j : M,
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqIs 0)) ![l] =
          Structure.funMap ((pv0ToParHom i).onFunction (pvOne 0)) ![] →
        Structure.RelMap (L := PVParLang i) PVRel.le
          ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![l],
            Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x] ] →
        (Structure.RelMap (L := PVParLang i) PVRel.le
            ![j, Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![l] ] ∧
          j ≠ Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![l]) →
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0))
            ![Structure.funMap (L := PVParLang i) (PVParFunc.read c) ![l, x], j] =
          Structure.funMap (L := PVParLang i) PVParFunc.alpha
            ![Structure.funMap ((pv0ToParHom i).onFunction (pvFst 0))
                ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![l, j] ],
              Structure.funMap ((pv0ToParHom i).onFunction (pvSnd 0))
                ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![l, j] ] ] := by
  rw [pvReadAxiom2, realize_closeAllFin]
  have hvA : ∀ v : Fin 3 → M, (fun k : Fin 2 =>
      (![pvFuncT (pv0ToParHom i) (pvFst 0) ![pvSeqGetT (pv0ToParHom i)
            (Term.var (Sum.inl 0)) (Term.var (Sum.inl 2))],
        pvFuncT (pv0ToParHom i) (pvSnd 0) ![pvSeqGetT (pv0ToParHom i)
            (Term.var (Sum.inl 0)) (Term.var (Sum.inl 2))] ] k).realize
        (Sum.elim v (default : Fin 0 → M))) =
      ![Structure.funMap ((pv0ToParHom i).onFunction (pvFst 0))
          ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![v 0, v 2] ],
        Structure.funMap ((pv0ToParHom i).onFunction (pvSnd 0))
          ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![v 0, v 2] ] ] :=
    fun v => by ext k; fin_cases k <;> simp [realize_pvSeqGetT, realize_pvFuncT1, Term.realize]
  refine ⟨fun h l x j his hlen hj => by
    have h' := h ![l, x, j]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt, pv0ToParHom_onRelation,
      realize_pvSeqGetT, realize_pvFuncT1, realize_pvOneT, Term.realize, Sum.elim_inl,
      par_var2_realize, hvA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h'
    exact h' ⟨⟨his, hlen⟩, hj⟩,
    fun h v => by
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt, pv0ToParHom_onRelation,
      realize_pvSeqGetT, realize_pvFuncT1, realize_pvOneT, Term.realize, Sum.elim_inl,
      par_var2_realize, hvA]
    exact fun ⟨⟨his, hlen⟩, hj⟩ => h (v 0) (v 1) (v 2) his hlen hj⟩

theorem realize_pvReadAxiom3 {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b} (c : ℕ)
    {M : Type*} [(PVParLang i).Structure M] :
    M ⊨ pvReadAxiom3 i b hb c ↔
      ∀ l x : M,
        ¬(Structure.funMap ((pv0ToParHom i).onFunction (pvSeqIs 0)) ![l] =
            Structure.funMap ((pv0ToParHom i).onFunction (pvOne 0)) ![] ∧
          Structure.RelMap (L := PVParLang i) PVRel.le
            ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![l],
              Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x] ]) →
        Structure.funMap (L := PVParLang i) (PVParFunc.read c) ![l, x] =
          Structure.funMap ((pv0ToParHom i).onFunction (pvZero 0)) ![] := by
  rw [pvReadAxiom3, realize_closeAllFin]
  refine ⟨fun h l x hbad => by
    have h' := h ![l, x]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_pvLe,
      pv0ToParHom_onRelation, realize_pvFuncT1, realize_pvOneT, realize_pvZeroT, Term.realize,
      Sum.elim_inl, par_var2_realize, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h'
    exact h' hbad,
    fun h v => by
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_pvLe,
      pv0ToParHom_onRelation, realize_pvFuncT1, realize_pvOneT, realize_pvZeroT, Term.realize,
      Sum.elim_inl, par_var2_realize]
    exact h (v 0) (v 1)⟩

private theorem par_models_read1 {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    {tBound : PVFunc i 2} {M : Type*} [(PVParLang i).Structure M]
    [hM : M ⊨ PVParTheory i b hb tBound] (c : ℕ) : M ⊨ pvReadAxiom1 i b hb c :=
  hM.realize_of_mem _ (Or.inl (Or.inr ⟨c, Or.inl rfl⟩))

private theorem par_models_read2 {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    {tBound : PVFunc i 2} {M : Type*} [(PVParLang i).Structure M]
    [hM : M ⊨ PVParTheory i b hb tBound] (c : ℕ) : M ⊨ pvReadAxiom2 i b hb c :=
  hM.realize_of_mem _ (Or.inl (Or.inr ⟨c, Or.inr (Or.inl rfl)⟩))

private theorem par_models_read3 {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    {tBound : PVFunc i 2} {M : Type*} [(PVParLang i).Structure M]
    [hM : M ⊨ PVParTheory i b hb tBound] (c : ℕ) : M ⊨ pvReadAxiom3 i b hb c :=
  hM.realize_of_mem _ (Or.inl (Or.inr ⟨c, Or.inr (Or.inr rfl)⟩))

private theorem par_seq_ext {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    {tBound : PVFunc i 2} {M : Type*} [(PVParLang i).Structure M]
    [hM : M ⊨ PVParTheory i b hb tBound] {u v : M}
    (hu : Structure.funMap ((pv0ToParHom i).onFunction (pvSeqIs 0)) ![u] =
      Structure.funMap ((pv0ToParHom i).onFunction (pvOne 0)) ![])
    (hv : Structure.funMap ((pv0ToParHom i).onFunction (pvSeqIs 0)) ![v] =
      Structure.funMap ((pv0ToParHom i).onFunction (pvOne 0)) ![])
    (hlen : Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![u] =
      Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![v])
    (hget : ∀ k : M,
      (Structure.RelMap (L := PVParLang i) PVRel.le
          ![k, Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![u] ] ∧
        k ≠ Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![u]) →
      Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![u, k] =
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![v, k]) :
    u = v := by
  by_contra hne
  let _ : (PVLang 0).Structure M := (pv0ToParHom i).reduct M
  have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
  let v0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let dT : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId (pvSeqDiffIdx 0) ![v0, v1]
  let fForm : (PVLang 0).Formula (Fin 2) :=
    ((pvFuncT pvId (pvSeqIs 0) ![v0] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqIs 0) ![v1] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqLen 0) ![v0] =' pvFuncT pvId (pvSeqLen 0) ![v1]) ⊓
      ∼(v0 =' v1)) ⟹
    (pvLt pvId dT (pvFuncT pvId (pvSeqLen 0) ![v0]) ⊓
      ∼(pvSeqGetT pvId v0 dT =' pvSeqGetT pvId v1 dT))
  have hqf : fForm.IsQF :=
    (((((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF).inf
      (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
      (((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF.not))
  have h := pv0_fact (M := M) fForm hqf (fun w => by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [fForm, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvSeqGetT,
      realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, dT, v0, v1, Term.realize, Sum.elim_inl,
      pv0_nat_fun', pv0_nat_rel',
        pvSeqIs_fn, pvSeqLen_fn, pvSeqGet_fn,
      pvSeqDiffIdx_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨hlt, hdiff⟩ := pvSeqDiffIdxFn_spec h1 h2 h3 h4
    exact ⟨⟨Nat.le_of_lt hlt, Nat.ne_of_lt hlt⟩, hdiff⟩) ![u, v]
  simp only [fForm, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvSeqGetT,
    realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, dT, v0, v1, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, par_reduct_rel,
      par_reduct_fun] at h
  obtain ⟨hlt, hdiff⟩ := h ⟨⟨⟨hu, hv⟩, hlen⟩, hne⟩
  exact hdiff (hget _ hlt)

/-! ### `lemma_open_bb` (`witnessing.tex:85-102`) -/

private def packParSeqTerms {i : ℕ} {α : Type} :
    ∀ {n : ℕ}, (Fin (n + 1) → (PVParLang i).Term α) → (PVParLang i).Term α
  | 0, ws => ws 0
  | _ + 1, ws => pvFuncT (pv0ToParHom i) (pvSeqPairUp 0) ![ws 0, packParSeqTerms fun r => ws r.succ]

private theorem packParSeqTerms_spec {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    {tBound : PVFunc i 2} {M : Type*} [(PVParLang i).Structure M]
    [hM : M ⊨ PVParTheory i b hb tBound] {α : Type} (v : α → M) (L : M) :
    ∀ {n : ℕ} (ws : Fin (n + 1) → (PVParLang i).Term α),
      (∀ r : Fin (n + 1),
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![(ws r).realize v] = L) →
      Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0))
          ![(packParSeqTerms ws).realize v] = L ∧
      ∀ (g : PVFunc i (n + 1)) (j : M),
        (Structure.RelMap (L := PVParLang i) PVRel.le ![j, L] ∧ j ≠ L) →
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0))
            ![Structure.funMap (L := PVParLang i) (PVParFunc.pv (pvSeqApply (pvFuncPack g)))
                ![(packParSeqTerms ws).realize v], j] =
          Structure.funMap (L := PVParLang i) (PVParFunc.pv g)
            (fun r => Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0))
              ![(ws r).realize v, j]) := by
  let _ : (PVLang i).Structure M := (pvToParHom i).reduct M
  have hMi : M ⊨ TPV i := par_models_TPV (hM := hM)
  let _ : (PVLang 0).Structure M := (pv0ToParHom i).reduct M
  have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
  have hpairUp_len : ∀ a c : M,
      Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![a] = L →
      Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![c] = L →
      Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0))
        ![Structure.funMap ((pv0ToParHom i).onFunction (pvSeqPairUp 0)) ![a, c] ] = L := by
    intro a c ha hc
    let v0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
    let v1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
    have h := pv0_fact (M := M)
      ((pvFuncT pvId (pvSeqLen 0) ![v0] =' pvFuncT pvId (pvSeqLen 0) ![v1]) ⟹
        (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqPairUp 0) ![v0, v1] ] ='
          pvFuncT pvId (pvSeqLen 0) ![v0]))
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
      (fun w => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
          realize_pvFuncT2, realize_pvFuncT1, v0, v1, Term.realize, Sum.elim_inl,
          pv0_nat_fun', pvSeqLen_fn, pvSeqPairUp_fn,
            Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        intro heq; rw [pvSeqLenFn_pairUp, heq, Nat.min_self]) ![a, c]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      realize_pvFuncT2, realize_pvFuncT1, v0, v1, Term.realize, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, par_reduct_fun] at h
    exact (h (ha.trans hc.symm)).trans ha
  intro n ws hlen
  have hpackLen : ∀ {k : ℕ} (us : Fin (k + 1) → (PVParLang i).Term α),
      (∀ r, Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![(us r).realize v] = L) →
      Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0))
        ![(packParSeqTerms us).realize v] = L := by
    intro k
    induction k with
    | zero => intro us hus; exact hus 0
    | succ k ih =>
      intro us hus
      simp only [packParSeqTerms, realize_pvFuncT2]
      exact hpairUp_len _ _ (hus 0) (ih (fun r => us r.succ) (fun r => hus r.succ))
  refine ⟨hpackLen ws hlen, fun g j hj => ?_⟩
  have hpackLang_nat : ∀ (k : ℕ) (w : Fin (k + 1) → ℕ),
      (∀ r, pvSeqLenFn (w r) = pvSeqLenFn (w 0)) →
      let pk := @Term.realize (PVLang i) ℕ (pvNatStructure i) _
        (Sum.elim w default) (packLangTerm i k)
      pvSeqLenFn pk = pvSeqLenFn (w 0) ∧
      ∀ idx < pvSeqLenFn (w 0), pvSeqGetFn pk idx = packVec (fun r => pvSeqGetFn (w r) idx) := by
    intro k
    induction k with
    | zero =>
      intro w _
      refine ⟨by rw [packLangTerm_zero]; rfl, fun idx _ => ?_⟩
      rw [packLangTerm_zero, packVec_zero]; rfl
    | succ k ih =>
      intro w hw
      have hlen1 : pvSeqLenFn (w (Fin.succ 0)) = pvSeqLenFn (w 0) := hw (Fin.succ 0)
      have hsub := ih (fun r => w r.succ) (fun r => (hw r.succ).trans hlen1.symm)
      let _ : (PVLang i).Structure ℕ := pvNatStructure i
      have hre : ((packLangTerm i k).relabel (Sum.map Fin.succ id)).realize
            (Sum.elim w default) =
          (packLangTerm i k).realize (Sum.elim (fun r => w r.succ) default) := by
        rw [Term.realize_relabel]; congr 1; ext (a | b)
        · rfl
        · exact b.elim0
      have hpk : (packLangTerm i (k + 1)).realize (Sum.elim w default) =
          pvSeqPairUpFn (w 0)
            ((packLangTerm i k).realize (Sum.elim (fun r => w r.succ) default)) := by
        simp only [packLangTerm_succ, realize_pvFuncT2, pvNatStructure_funMap, pvLangHom_onFunction,
          pvFuncLift_fn, pvSeqPairUp_fn, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
          Matrix.cons_val_one, hre]
      change pvSeqLenFn ((packLangTerm i (k + 1)).realize (Sum.elim w default)) =
          pvSeqLenFn (w 0) ∧
        ∀ idx < pvSeqLenFn (w 0),
          pvSeqGetFn ((packLangTerm i (k + 1)).realize (Sum.elim w default)) idx =
            packVec (fun r => pvSeqGetFn (w r) idx)
      rw [hpk]
      refine ⟨by rw [pvSeqLenFn_pairUp, hsub.1, hlen1, Nat.min_self], fun idx hidx => ?_⟩
      rw [pvSeqGetFn_pairUp hidx (by rw [hsub.1, hlen1]; exact hidx),
        hsub.2 idx (by rwa [hlen1]), packVec_succ]
  let e0i := pvLangHom (Nat.zero_le i)
  let liftW : Fin (n + 1) ⊕ Fin 0 → Fin (n + 2) ⊕ Fin 0 := Sum.map Fin.castSucc id
  let pkT : (PVLang i).Term (Fin (n + 2) ⊕ Fin 0) := (packLangTerm i n).relabel liftW
  let jVar : (PVLang i).Term (Fin (n + 2) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last (n + 1)))
  let fForm : (PVLang i).Formula (Fin (n + 2)) :=
    (lenEqsForm i n n (fun r => Term.var (Sum.inl r.castSucc)) ⊓
      pvLt e0i jVar (pvFuncT e0i (pvSeqLen 0) ![Term.var (Sum.inl (0 : Fin (n + 2)))])) ⟹
    (pvSeqGetT e0i (Term.func (pvSeqApply (pvFuncPack g)) ![pkT]) jVar ='
      Term.func g (fun r => pvSeqGetT e0i (Term.var (Sum.inl r.castSucc)) jVar))
  have hf_qf : fForm.IsQF :=
    ((lenEqsForm_isQF i n n _).inf ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      (BoundedFormula.IsAtomic.equal _ _).isQF.not)).imp (BoundedFormula.IsAtomic.equal _ _).isQF
  have hf_nat : ∀ u : Fin (n + 2) → ℕ,
      @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ fForm u := by
    intro u
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    let w : Fin (n + 1) → ℕ := fun r => u r.castSucc
    let idx : ℕ := u (Fin.last (n + 1))
    rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf]
    rintro ⟨hlenU, hltU⟩
    have hw : ∀ r : Fin (n + 1), pvSeqLenFn (w r) = pvSeqLenFn (w 0) := by
      have h1 := (lenEqsForm_realize (N := ℕ) n (fun r => Term.var (Sum.inl r.castSucc)) u).mp hlenU
      intro r
      simpa [pvNatStructure_funMap, pvLangHom_onFunction, pvFuncLift_fn, pvSeqLen_fn,
        Term.realize, w] using h1 r
    have hidx : idx < pvSeqLenFn (w 0) := by
      rw [realize_pvLt] at hltU
      have h1 : idx ≤ pvSeqLenFn (w 0) := by
        simpa [e0i, jVar, realize_pvFuncT1, pvLangHom_onRelation, pvNatStructure_relMap_le,
          pvNatStructure_funMap, pvLangHom_onFunction, pvFuncLift_fn, pvSeqLen_fn, Term.realize,
          w, idx] using hltU.1
      have h2 : idx ≠ pvSeqLenFn (w 0) := by
        simpa [e0i, jVar, realize_pvFuncT1, pvNatStructure_funMap, pvLangHom_onFunction,
          pvFuncLift_fn, pvSeqLen_fn, Term.realize, w, idx] using hltU.2
      exact Nat.lt_of_le_of_ne h1 h2
    obtain ⟨hpkLen, hpkGet⟩ := hpackLang_nat n w hw
    have hpkEq : ∀ d0 : Fin 0 → ℕ, pkT.realize (Sum.elim u d0) =
        (packLangTerm i n).realize (Sum.elim w default) := fun d0 => by
      dsimp only [pkT]
      rw [Term.realize_relabel]; congr 1; ext (a | b)
      · rfl
      · exact b.elim0
    rw [BoundedFormula.realize_bdEqual, realize_pvSeqGetT]
    have hRhs : ∀ (d0 : Fin 0 → ℕ) (r : Fin (n + 1)),
        (pvSeqGetT e0i (Term.var (Sum.inl r.castSucc)) jVar).realize (Sum.elim u d0) =
          pvSeqGetFn (w r) idx := fun d0 r => by
      simp only [realize_pvSeqGetT, Term.realize, pvNatStructure_funMap, e0i,
        pvLangHom_onFunction, pvFuncLift_fn, pvSeqGet_fn, jVar, w, idx, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [Term.realize, pvNatStructure_funMap, e0i, pvLangHom_onFunction, pvFuncLift_fn,
      pvSeqGet_fn, pvSeqApply_fn, jVar, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hpkEq _, pvSeqGetFn_apply _ (by rw [hpkLen]; exact hidx), pvFuncPack_fn,
      hpkGet idx hidx, unpackVec_packVec]
    congr 1; funext r
    exact (hRhs _ r).symm
  let uM : Fin (n + 2) → M := Fin.snoc (fun r => (ws r).realize v) j
  have hMres := tpv_fact (pvToParHom i) ((LHom.onTheory_model _ _).mpr hMi) fForm hf_qf hf_nat uM
  rw [(pvToParHom i).realize_onFormula] at hMres
  have hpkM : ((packLangTerm i n).relabel liftW).realize (Sum.elim uM default) =
      (packParSeqTerms ws).realize v := by
    have hgo : ∀ (k : ℕ) (us : Fin (k + 1) → (PVParLang i).Term α),
        (packLangTerm i k).realize (Sum.elim (fun r => (us r).realize v) default) =
          (packParSeqTerms us).realize v := by
      intro k
      induction k with
      | zero => intro us; rw [packLangTerm_zero]; rfl
      | succ k ih =>
        intro us
        simp only [packLangTerm_succ, packParSeqTerms, realize_pvFuncT2, Term.realize, Sum.elim_inl]
        have hre : ((packLangTerm i k).relabel (Sum.map Fin.succ id)).realize
            (Sum.elim (fun r => (us r).realize v) default) =
            (packLangTerm i k).realize (Sum.elim (fun r => (us r.succ).realize v) default) := by
          rw [Term.realize_relabel]; congr 1; ext (a | b)
          · rfl
          · exact b.elim0
        rw [hre, ih (fun r => us r.succ)]
        rfl
    rw [Term.realize_relabel]
    have hcomp : Sum.elim uM default ∘ liftW = Sum.elim (fun r => (ws r).realize v) default := by
      ext (a | b)
      · simp [liftW, uM]
      · exact b.elim0
    rw [hcomp]
    exact hgo n ws
  rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hMres
  have hprem1 : (lenEqsForm i n n (fun r => Term.var (Sum.inl r.castSucc))).Realize uM := by
    rw [lenEqsForm_realize]
    intro r
    simp only [Term.realize, Sum.elim_inl, uM, Fin.snoc_castSucc]
    exact (hlen r).trans (hlen 0).symm
  have hprem2 : (pvLt e0i jVar (pvFuncT e0i (pvSeqLen 0)
      ![Term.var (Sum.inl (0 : Fin (n + 2)))])).Realize uM default := by
    rw [realize_pvLt]
    have h0 : (Term.var (Sum.inl (0 : Fin (n + 2))) : (PVLang i).Term (Fin (n + 2) ⊕ Fin 0)).realize
        (Sum.elim uM default) = (ws 0).realize v := by
      change uM (0 : Fin (n + 1)).castSucc = (ws 0).realize v
      simp only [uM, Fin.snoc_castSucc]
    have hjv : jVar.realize (Sum.elim uM default) = j := by simp [jVar, uM]
    rw [realize_pvFuncT1, h0, hjv]
    change Structure.RelMap (L := PVParLang i) ((pv0ToParHom i).onRelation PVRel.le) ![j,
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![(ws 0).realize v] ] ∧
      j ≠ Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0)) ![(ws 0).realize v]
    rw [pv0ToParHom_onRelation, hlen 0]
    exact hj
  have hout := hMres ⟨hprem1, hprem2⟩
  rw [BoundedFormula.realize_bdEqual, realize_pvSeqGetT] at hout
  have hjv : jVar.realize (Sum.elim uM default) = j := by simp [jVar, uM]
  have hargs : (fun r : Fin (n + 1) =>
      (pvSeqGetT e0i (Term.var (Sum.inl r.castSucc)) jVar).realize (Sum.elim uM default)) =
      (fun r => Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0))
        ![(ws r).realize v, j]) := by
    ext r
    simp only [realize_pvSeqGetT, Term.realize, Sum.elim_inl, hjv, uM,
      Fin.snoc_castSucc]
    rfl
  have hsingM : (fun k : Fin 1 => (![pkT] k).realize (Sum.elim uM (default : Fin 0 → M))) =
      ![pkT.realize (Sum.elim uM default)] := by ext r; fin_cases r; rfl
  simp only [Term.realize, hsingM] at hout
  change Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0))
      ![Structure.funMap (L := PVParLang i) (PVParFunc.pv (pvSeqApply (pvFuncPack g)))
          ![pkT.realize (Sum.elim uM default)], jVar.realize (Sum.elim uM default)] =
    Structure.funMap (L := PVParLang i) (PVParFunc.pv g) _ at hout
  rw [hpkM, hjv, hargs] at hout
  exact hout

/-- **Term-level `lemma_open_bb` (`witnessing.tex:85-102`)**: For every `PVParLang i`-term
`s(p, x, j)` and every `c : ℕ`, there is a `PVParLang i`-term `w(p, x)` such that in every model
`M ⊨ PVParTheory i b hb tBound`, `w(p, x)` is a valid sequence of length `(b(|x|) + 1)^c` whose
`j`-th entry equals `s(p, x, j)` for all `j < (b(|x|) + 1)^c`. -/
theorem lemma_open_bb_term {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b) (tBound : PVFunc i 2)
    {m : ℕ} (s : (PVParLang i).Term (Fin m ⊕ Fin 2)) :
    ∀ c : ℕ, ∃ w : (PVParLang i).Term (Fin m ⊕ Fin 1),
      ∀ (M : Type*) [(PVParLang i).Structure M] [M ⊨ PVParTheory i b hb tBound]
        (p : Fin m → M) (x : M),
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqIs 0))
            ![w.realize (Sum.elim p ![x])] =
          Structure.funMap ((pv0ToParHom i).onFunction (pvOne 0)) ![] ∧
        Structure.funMap ((pv0ToParHom i).onFunction (pvSeqLen 0))
            ![w.realize (Sum.elim p ![x])] =
          Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x] ∧
        ∀ j : M,
          (Structure.RelMap (L := PVParLang i) PVRel.le
              ![j, Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x] ] ∧
            j ≠ Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x]) →
          Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0))
              ![w.realize (Sum.elim p ![x]), j] =
            s.realize (Sum.elim p ![x, j]) := by
  let e := pv0ToParHom i
  let xT : (PVParLang i).Term (Fin m ⊕ Fin 1) := Term.var (Sum.inr 0)
  induction s with
  | var a =>
    intro c
    cases a with
    | inl r =>
      refine ⟨pvFuncT e (pvSeqConstB b hb c 0) ![Term.var (Sum.inl r), xT], fun M _ hM p x => ?_⟩
      let _ : (PVLang 0).Structure M := e.reduct M
      have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
      let v0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
      let v1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
      let cT := pvFuncT pvId (pvSeqConstB b hb c 0) ![v0, v1]
      have h12 := pv0_fact (M := M)
        ((pvFuncT pvId (pvSeqIs 0) ![cT] =' pvOneT pvId) ⊓
          (pvFuncT pvId (pvSeqLen 0) ![cT] =' pvFuncT pvId (pvBoundPow b hb c 0) ![v1]))
        ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
        (fun w => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
            cT, realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, v0, v1, Term.realize,
            Sum.elim_inl, pv0_nat_fun', pvSeqIs_fn, pvSeqLen_fn,
              pvSeqConstB_fn,
            pvBoundPow_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, pvSeqConstBFn_is, pvSeqConstBFn_len, and_self]) ![p r, x]
      simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, cT,
        realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, v0, v1, Term.realize, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, par_reduct_fun] at h12
      refine ⟨by simpa [realize_pvFuncT2, xT] using h12.1,
        by simpa [realize_pvFuncT2, xT] using h12.2, fun j hj => ?_⟩
      let u0 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
      let u1 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
      let u2 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
      have h3 := pv0_fact (M := M)
        (pvLt pvId u2 (pvFuncT pvId (pvBoundPow b hb c 0) ![u1]) ⟹
          (pvSeqGetT pvId (pvFuncT pvId (pvSeqConstB b hb c 0) ![u0, u1]) u2 =' u0))
        (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
            (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
          (BoundedFormula.IsAtomic.equal _ _).isQF)
        (fun w => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
            BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT2, realize_pvFuncT1,
            u0, u1, u2, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvSeqGet_fn,
            pvSeqConstB_fn, pvBoundPow_fn,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rintro ⟨hle, hne⟩
          exact pvSeqConstBFn_get b c (w 0) (w 1) (w 2) (Nat.lt_of_le_of_ne hle hne)) ![p r, x, j]
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
        BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT2, realize_pvFuncT1, u0,
          u1, u2,
        Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, par_reduct_rel, par_reduct_fun] at h3
      simpa [realize_pvFuncT2, xT] using h3 hj
    | inr k =>
      fin_cases k
      · refine ⟨pvFuncT e (pvSeqConstB b hb c 0) ![xT, xT], fun M _ hM p x => ?_⟩
        let _ : (PVLang 0).Structure M := e.reduct M
        have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
        let v0 : (PVLang 0).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let cT := pvFuncT pvId (pvSeqConstB b hb c 0) ![v0, v0]
        have h12 := pv0_fact (M := M)
          ((pvFuncT pvId (pvSeqIs 0) ![cT] =' pvOneT pvId) ⊓
            (pvFuncT pvId (pvSeqLen 0) ![cT] =' pvFuncT pvId (pvBoundPow b hb c 0) ![v0]))
          ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
              cT, realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, v0, Term.realize,
              Sum.elim_inl, pv0_nat_fun', pvSeqIs_fn, pvSeqLen_fn,
                pvSeqConstB_fn,
              pvBoundPow_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, pvSeqConstBFn_is, pvSeqConstBFn_len, and_self]) ![x]
        simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, cT,
          realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, v0, Term.realize, Sum.elim_inl,
          Matrix.cons_val_fin_one, par_reduct_fun] at h12
        refine ⟨by simpa [realize_pvFuncT2, xT] using h12.1,
          by simpa [realize_pvFuncT2, xT] using h12.2, fun j hj => ?_⟩
        let u0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let u1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
        have h3 := pv0_fact (M := M)
          (pvLt pvId u1 (pvFuncT pvId (pvBoundPow b hb c 0) ![u0]) ⟹
            (pvSeqGetT pvId (pvFuncT pvId (pvSeqConstB b hb c 0) ![u0, u0]) u1 =' u0))
          (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
              (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
            (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
              BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT2, realize_pvFuncT1,
              u0, u1, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvSeqGet_fn,
                pvSeqConstB_fn, pvBoundPow_fn,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rintro ⟨hle, hne⟩
            exact pvSeqConstBFn_get b c (w 0) (w 0) (w 1) (Nat.lt_of_le_of_ne hle hne)) ![x, j]
        simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
          BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT2, realize_pvFuncT1, u0,
            u1,
          Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, par_reduct_rel, par_reduct_fun] at h3
        simpa [realize_pvFuncT2, xT] using h3 hj
      · refine ⟨pvFuncT e (pvSeqRangeB b hb c 0) ![xT], fun M _ hM p x => ?_⟩
        let _ : (PVLang 0).Structure M := e.reduct M
        have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
        let v0 : (PVLang 0).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let rT := pvFuncT pvId (pvSeqRangeB b hb c 0) ![v0]
        have h12 := pv0_fact (M := M)
          ((pvFuncT pvId (pvSeqIs 0) ![rT] =' pvOneT pvId) ⊓
            (pvFuncT pvId (pvSeqLen 0) ![rT] =' pvFuncT pvId (pvBoundPow b hb c 0) ![v0]))
          ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
              rT, realize_pvFuncT1, realize_pvOneT, v0, Term.realize, Sum.elim_inl,
              pv0_nat_fun', pvSeqIs_fn, pvSeqLen_fn, pvSeqRangeB_fn,
                pvBoundPow_fn,
              pvOne_fn, Matrix.cons_val_fin_one, pvSeqRangeBFn_is, pvSeqRangeBFn_len, and_self])
          ![x]
        simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, rT,
          realize_pvFuncT1, realize_pvOneT, v0, Term.realize, Sum.elim_inl,
          Matrix.cons_val_fin_one, par_reduct_fun] at h12
        refine ⟨by simpa [realize_pvFuncT1, xT] using h12.1,
          by simpa [realize_pvFuncT1, xT] using h12.2, fun j hj => ?_⟩
        let u0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let u1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
        have h3 := pv0_fact (M := M)
          (pvLt pvId u1 (pvFuncT pvId (pvBoundPow b hb c 0) ![u0]) ⟹
            (pvSeqGetT pvId (pvFuncT pvId (pvSeqRangeB b hb c 0) ![u0]) u1 =' u1))
          (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
              (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
            (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
              BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1,
              u0, u1, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvSeqGet_fn,
                pvSeqRangeB_fn, pvBoundPow_fn,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rintro ⟨hle, hne⟩
            exact pvSeqRangeBFn_get b c (w 0) (w 1) (Nat.lt_of_le_of_ne hle hne)) ![x, j]
        simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
          BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, u0,
            u1,
          Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, par_reduct_rel, par_reduct_fun] at h3
        simpa [realize_pvFuncT1, xT] using h3 hj
  | func f ts ih =>
    intro c
    cases f with
    | pv g =>
      rename_i k
      cases k with
      | zero =>
        let g0 : (PVParLang i).Term (Fin m ⊕ Fin 1) := Term.func (.pv g) Fin.elim0
        refine ⟨pvFuncT e (pvSeqConstB b hb c 0) ![g0, xT], fun M _ hM p x => ?_⟩
        let _ : (PVLang 0).Structure M := e.reduct M
        have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
        let gv : M := g0.realize (Sum.elim p ![x])
        let v0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let v1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
        let cT := pvFuncT pvId (pvSeqConstB b hb c 0) ![v0, v1]
        have h12 := pv0_fact (M := M)
          ((pvFuncT pvId (pvSeqIs 0) ![cT] =' pvOneT pvId) ⊓
            (pvFuncT pvId (pvSeqLen 0) ![cT] =' pvFuncT pvId (pvBoundPow b hb c 0) ![v1]))
          ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
              cT, realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, v0, v1, Term.realize,
              Sum.elim_inl, pv0_nat_fun', pvSeqIs_fn, pvSeqLen_fn,
                pvSeqConstB_fn,
              pvBoundPow_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, pvSeqConstBFn_is, pvSeqConstBFn_len, and_self]) ![gv, x]
        simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, cT,
          realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT, v0, v1, Term.realize, Sum.elim_inl,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, par_reduct_fun] at h12
        refine ⟨by simpa [realize_pvFuncT2, xT, gv] using h12.1,
          by simpa [realize_pvFuncT2, xT, gv] using h12.2, fun j hj => ?_⟩
        let u0 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let u1 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
        let u2 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
        have h3 := pv0_fact (M := M)
          (pvLt pvId u2 (pvFuncT pvId (pvBoundPow b hb c 0) ![u1]) ⟹
            (pvSeqGetT pvId (pvFuncT pvId (pvSeqConstB b hb c 0) ![u0, u1]) u2 =' u0))
          (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
              (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
            (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
              BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT2, realize_pvFuncT1,
              u0, u1, u2, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvSeqGet_fn,
                pvSeqConstB_fn, pvBoundPow_fn,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rintro ⟨hle, hne⟩
            exact pvSeqConstBFn_get b c (w 0) (w 1) (w 2) (Nat.lt_of_le_of_ne hle hne)) ![gv, x, j]
        simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
          BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT2, realize_pvFuncT1, u0,
            u1, u2,
          Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, par_reduct_rel,
            par_reduct_fun] at h3
        have hres := h3 hj
        simp only [realize_pvFuncT2, xT, Term.realize, Sum.elim_inr, Matrix.cons_val_fin_one]
        refine hres.trans ?_
        dsimp only [gv, g0, Term.realize]
        congr 1; ext r; exact r.elim0
      | succ k =>
        have hws : ∀ r : Fin (k + 1), ∃ w : (PVParLang i).Term (Fin m ⊕ Fin 1), _ := fun r => ih r c
        choose ws hws using hws
        let pk := packParSeqTerms ws
        let wOut : (PVParLang i).Term (Fin m ⊕ Fin 1) :=
          Term.func (.pv (pvSeqApply (pvFuncPack g))) ![pk]
        refine ⟨wOut, fun M _ hM p x => ?_⟩
        let _ : (PVLang i).Structure M := (pvToParHom i).reduct M
        have hMi : M ⊨ TPV i := par_models_TPV (hM := hM)
        let L : M := Structure.funMap (e.onFunction (pvBoundPow b hb c 0)) ![x]
        have hlenR : ∀ r, Structure.funMap (e.onFunction (pvSeqLen 0))
            ![(ws r).realize (Sum.elim p ![x])] = L := fun r => (hws r M p x).2.1
        obtain ⟨hpkLen, hpkApply⟩ := packParSeqTerms_spec (hM := hM) (Sum.elim p ![x]) L ws hlenR
        let e0i := pvLangHom (Nat.zero_le i)
        let v0 : (PVLang i).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let aT := Term.func (pvSeqApply (pvFuncPack g)) ![v0]
        have ha12 := tpv_fact (pvToParHom i) ((LHom.onTheory_model _ _).mpr hMi)
          ((pvFuncT e0i (pvSeqIs 0) ![aT] =' pvOneT e0i) ⊓
            (pvFuncT e0i (pvSeqLen 0) ![aT] =' pvFuncT e0i (pvSeqLen 0) ![v0]))
          ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang i).Structure ℕ := pvNatStructure i
            simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
              aT, realize_pvFuncT1, realize_pvOneT, v0, Term.realize, Sum.elim_inl,
              pvNatStructure_funMap, e0i, pvLangHom_onFunction, pvFuncLift_fn, pvSeqIs_fn,
              pvSeqLen_fn, pvSeqApply_fn, pvOne_fn, Matrix.cons_val_fin_one, pvSeqIsFn_apply,
              pvSeqLenFn_apply, and_self])
          ![pk.realize (Sum.elim p ![x])]
        rw [(pvToParHom i).realize_onFormula] at ha12
        simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, aT,
          realize_pvFuncT1, realize_pvOneT, v0, Term.realize, Sum.elim_inl,
          Matrix.cons_val_fin_one] at ha12
        have hsing : (fun _ : Fin 1 => pk.realize (Sum.elim p ![x])) =
            ![pk.realize (Sum.elim p ![x])] := by ext r; fin_cases r; rfl
        rw [hsing] at ha12
        have hwOutVal : wOut.realize (Sum.elim p ![x]) =
            Structure.funMap (L := PVParLang i) (PVParFunc.pv (pvSeqApply (pvFuncPack g)))
              ![pk.realize (Sum.elim p ![x])] := by
          simp only [wOut, Term.realize]; congr 1; ext r; fin_cases r; rfl
        refine ⟨by rw [hwOutVal]; exact ha12.1,
          by rw [hwOutVal]; exact ha12.2.trans hpkLen, fun j hj => ?_⟩
        rw [hwOutVal, hpkApply g j hj]
        simp only [Term.realize]
        congr 1; ext r; exact (hws r M p x).2.2 j hj
    | alpha =>
      obtain ⟨wU, hwU⟩ := ih 0 c
      obtain ⟨wV, hwV⟩ := ih 1 c
      let pUV : (PVParLang i).Term (Fin m ⊕ Fin 1) := pvFuncT e (pvSeqPairUp 0) ![wU, wV]
      refine ⟨Term.func (.read c) ![pUV, xT], fun M _ hM p x => ?_⟩
      let _ : (PVLang 0).Structure M := e.reduct M
      have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
      obtain ⟨_, huL, huG⟩ := hwU M p x
      obtain ⟨_, hvL, hvG⟩ := hwV M p x
      let uVal := wU.realize (Sum.elim p ![x])
      let vVal := wV.realize (Sum.elim p ![x])
      let pVal := Structure.funMap (e.onFunction (pvSeqPairUp 0)) ![uVal, vVal]
      have hpUV : pUV.realize (Sum.elim p ![x]) = pVal := by
        simp [pUV, realize_pvFuncT2, pVal, uVal, vVal]
      have hpu_facts : Structure.funMap (e.onFunction (pvSeqIs 0)) ![pVal] =
            Structure.funMap (e.onFunction (pvOne 0)) ![] ∧
          Structure.funMap (e.onFunction (pvSeqLen 0)) ![pVal] =
            Structure.funMap (e.onFunction (pvBoundPow b hb c 0)) ![x] := by
        let a0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
        let a1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
        let pu := pvFuncT pvId (pvSeqPairUp 0) ![a0, a1]
        have h := pv0_fact (M := M)
          ((pvFuncT pvId (pvSeqLen 0) ![a0] =' pvFuncT pvId (pvSeqLen 0) ![a1]) ⟹
            ((pvFuncT pvId (pvSeqIs 0) ![pu] =' pvOneT pvId) ⊓
              (pvFuncT pvId (pvSeqLen 0) ![pu] =' pvFuncT pvId (pvSeqLen 0) ![a0])))
          ((BoundedFormula.IsAtomic.equal _ _).isQF.imp
            ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF))
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
              BoundedFormula.realize_bdEqual, pu, realize_pvFuncT2, realize_pvFuncT1,
              realize_pvOneT, a0, a1, Term.realize, Sum.elim_inl, pv0_nat_fun',
              pvSeqIs_fn, pvSeqLen_fn, pvSeqPairUp_fn, pvOne_fn, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            intro heq
            exact ⟨pvSeqIsFn_pairUp _ _, by rw [pvSeqLenFn_pairUp, heq, Nat.min_self]⟩) ![uVal,
              vVal]
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_bdEqual, pu, realize_pvFuncT2, realize_pvFuncT1, realize_pvOneT,
          a0, a1, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, par_reduct_fun] at h
        obtain ⟨h1, h2⟩ := h (huL.trans hvL.symm)
        exact ⟨h1, h2.trans huL⟩
      have hleB : Structure.RelMap (L := PVParLang i) PVRel.le
          ![Structure.funMap (e.onFunction (pvSeqLen 0)) ![pVal],
            Structure.funMap (e.onFunction (pvBoundPow b hb c 0)) ![x] ] := by
        rw [hpu_facts.2]; exact (par_reduct_rel _ _).mp (pv0_le_refl _)
      obtain ⟨hrIs, hrLen⟩ :=
        (realize_pvReadAxiom1 c).mp (par_models_read1 (hM := hM) c) pVal x hpu_facts.1 hleB
      have htermVal : (Term.func (PVParFunc.read c) ![pUV, xT]).realize (Sum.elim p ![x]) =
          Structure.funMap (L := PVParLang i) (PVParFunc.read c) ![pVal, x] := by
        simp only [Term.realize]
        congr 1; ext k; fin_cases k
        · exact hpUV
        · rfl
      refine ⟨by rw [htermVal]; exact hrIs, by rw [htermVal, hrLen, hpu_facts.2], fun j hj => ?_⟩
      rw [htermVal, (realize_pvReadAxiom2 c).mp (par_models_read2 (hM := hM) c)
        pVal x j hpu_facts.1 hleB (by rwa [hpu_facts.2])]
      have hpair_get : Structure.funMap (e.onFunction (pvFst 0))
            ![Structure.funMap (e.onFunction (pvSeqGet 0)) ![pVal, j] ] =
            Structure.funMap (e.onFunction (pvSeqGet 0)) ![uVal, j] ∧
          Structure.funMap (e.onFunction (pvSnd 0))
            ![Structure.funMap (e.onFunction (pvSeqGet 0)) ![pVal, j] ] =
            Structure.funMap (e.onFunction (pvSeqGet 0)) ![vVal, j] := by
        let a : Fin 3 → (PVLang 0).Term (Fin 3 ⊕ Fin 0) := fun t => Term.var (Sum.inl t)
        let pg := pvSeqGetT pvId (pvFuncT pvId (pvSeqPairUp 0) ![a 0, a 1]) (a 2)
        have h := pv0_fact (M := M)
          ((pvLt pvId (a 2) (pvFuncT pvId (pvSeqLen 0) ![a 0]) ⊓
              pvLt pvId (a 2) (pvFuncT pvId (pvSeqLen 0) ![a 1])) ⟹
            ((pvFuncT pvId (pvFst 0) ![pg] =' pvSeqGetT pvId (a 0) (a 2)) ⊓
              (pvFuncT pvId (pvSnd 0) ![pg] =' pvSeqGetT pvId (a 1) (a 2))))
          (by
            have hlt : ∀ t₁ t₂ : (PVLang 0).Term (Fin 3 ⊕ Fin 0), (pvLt pvId t₁ t₂).IsQF :=
              fun _ _ => (BoundedFormula.IsAtomic.rel _ _).isQF.inf
                (BoundedFormula.IsAtomic.equal _ _).isQF.not
            exact ((hlt _ _).inf (hlt _ _)).imp
              ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                (BoundedFormula.IsAtomic.equal _ _).isQF))
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
              realize_pvLt, BoundedFormula.realize_bdEqual, pg, realize_pvSeqGetT, realize_pvFuncT2,
              realize_pvFuncT1, a, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun',
              pvSeqGet_fn, pvSeqLen_fn, pvSeqPairUp_fn, pvFst_fn, pvSnd_fn,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
            rw [pvSeqGetFn_pairUp (Nat.lt_of_le_of_ne h1a h1b) (Nat.lt_of_le_of_ne h2a h2b),
              pvFstFn_pair, pvSndFn_pair]
            exact ⟨rfl, rfl⟩) ![uVal, vVal, j]
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          realize_pvLt, BoundedFormula.realize_bdEqual, pg, realize_pvSeqGetT, realize_pvFuncT2,
          realize_pvFuncT1, a, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          par_reduct_rel, par_reduct_fun] at h
        exact h ⟨by rwa [huL], by rwa [hvL]⟩
      rw [hpair_get.1, hpair_get.2, huG j hj, hvG j hj]
      simp only [Term.realize]
      congr 1; ext k; fin_cases k <;> rfl
    | read d =>
      obtain ⟨wU, hwU⟩ := ih 0 c
      obtain ⟨wV, hwV⟩ := ih 1 c
      let xBig : (PVParLang i).Term (Fin m ⊕ Fin 1) :=
        pvFuncT e (pvMax2 0) ![xT, pvFuncT e (pvSeqMax 0) ![wV] ]
      let capT : (PVParLang i).Term (Fin m ⊕ Fin 1) :=
        pvFuncT e (pvBoundPow b hb d 0) ![xBig]
      let wMask : (PVParLang i).Term (Fin m ⊕ Fin 1) :=
        pvFuncT e (pvSeqMaskRead b hb d 0) ![wU, wV, capT]
      let flatIn : (PVParLang i).Term (Fin m ⊕ Fin 1) := pvFuncT e (pvSeqConcat 0) ![wMask]
      let flatOut : (PVParLang i).Term (Fin m ⊕ Fin 1) := Term.func (.read (c + d)) ![flatIn, xBig]
      let regT : (PVParLang i).Term (Fin m ⊕ Fin 1) := pvFuncT e (pvSeqRegroup 0) ![flatOut, wMask]
      let outT : (PVParLang i).Term (Fin m ⊕ Fin 1) :=
        pvFuncT e (pvSeqUnmaskRead b hb d 0) ![regT, wU, wV]
      refine ⟨outT, fun M _ hM p x => ?_⟩
      let _ : (PVLang 0).Structure M := e.reduct M
      have hM0 : M ⊨ TPV 0 := par_models_TPV0 (hM := hM)
      obtain ⟨_, huL, huG⟩ := hwU M p x
      obtain ⟨hvIs, hvL, hvG⟩ := hwV M p x
      let uVal := wU.realize (Sum.elim p ![x])
      let vVal := wV.realize (Sum.elim p ![x])
      let xBVal := xBig.realize (Sum.elim p ![x])
      let capVal := capT.realize (Sum.elim p ![x])
      let maskVal := wMask.realize (Sum.elim p ![x])
      let flatInVal := flatIn.realize (Sum.elim p ![x])
      let flatOutVal := flatOut.realize (Sum.elim p ![x])
      let regVal := regT.realize (Sum.elim p ![x])
      have hxB_eq : xBVal = Structure.funMap (e.onFunction (pvMax2 0))
          ![x, Structure.funMap (e.onFunction (pvSeqMax 0)) ![vVal] ] := by
        simp [xBVal, xBig, realize_pvFuncT2, realize_pvFuncT1, xT, vVal]
      have hcap_eq : capVal = Structure.funMap (e.onFunction (pvBoundPow b hb d 0)) ![xBVal] := by
        simp [capVal, capT, realize_pvFuncT1, xBVal]
      have hmask_eq : maskVal =
          Structure.funMap (e.onFunction (pvSeqMaskRead b hb d 0)) ![uVal, vVal, capVal] := by
        simp [maskVal, wMask, realize_pvFuncT3, uVal, vVal, capVal]
      have hflatIn_eq : flatInVal =
          Structure.funMap (e.onFunction (pvSeqConcat 0)) ![maskVal] := by
        simp [flatInVal, flatIn, realize_pvFuncT1, maskVal]
      have hflatOut_eq : flatOutVal =
          Structure.funMap (L := PVParLang i) (PVParFunc.read (c + d)) ![flatInVal, xBVal] := by
        simp only [flatOutVal, flatOut, Term.realize]
        congr 1; ext k; fin_cases k <;> rfl
      have hreg_eq : regVal =
          Structure.funMap (e.onFunction (pvSeqRegroup 0)) ![flatOutVal, maskVal] := by
        simp [regVal, regT, realize_pvFuncT2, flatOutVal, maskVal]
      have hout_eq : outT.realize (Sum.elim p ![x]) =
          Structure.funMap (e.onFunction (pvSeqUnmaskRead b hb d 0)) ![regVal, uVal, vVal] := by
        simp [outT, realize_pvFuncT3, regVal, uVal, vVal]
      have hout12 : Structure.funMap (e.onFunction (pvSeqIs 0))
            ![outT.realize (Sum.elim p ![x])] = Structure.funMap (e.onFunction (pvOne 0)) ![] ∧
          Structure.funMap (e.onFunction (pvSeqLen 0)) ![outT.realize (Sum.elim p ![x])] =
            Structure.funMap (e.onFunction (pvBoundPow b hb c 0)) ![x] := by
        let a : Fin 3 → (PVLang 0).Term (Fin 3 ⊕ Fin 0) := fun t => Term.var (Sum.inl t)
        let uT := pvFuncT pvId (pvSeqUnmaskRead b hb d 0) ![a 0, a 1, a 2]
        have h := pv0_fact (M := M)
          ((pvFuncT pvId (pvSeqLen 0) ![a 1] =' pvFuncT pvId (pvSeqLen 0) ![a 2]) ⟹
            ((pvFuncT pvId (pvSeqIs 0) ![uT] =' pvOneT pvId) ⊓
              (pvFuncT pvId (pvSeqLen 0) ![uT] =' pvFuncT pvId (pvSeqLen 0) ![a 1])))
          ((BoundedFormula.IsAtomic.equal _ _).isQF.imp
            ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF))
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
              BoundedFormula.realize_bdEqual, uT, realize_pvFuncT3, realize_pvFuncT1,
              realize_pvOneT, a, Term.realize, Sum.elim_inl, pv0_nat_fun', pvSeqIs_fn, pvSeqLen_fn,
              pvSeqUnmaskRead_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
              pvSeqUnmaskReadFn_is, pvSeqUnmaskReadFn_len]
            intro heq; exact ⟨trivial, by rw [heq, Nat.min_self]⟩) ![regVal, uVal, vVal]
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_bdEqual, uT, realize_pvFuncT3, realize_pvFuncT1, realize_pvOneT,
          a, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, par_reduct_fun] at h
        obtain ⟨h1, h2⟩ := h (huL.trans hvL.symm)
        rw [hout_eq]; exact ⟨h1, h2.trans huL⟩
      have hflat_ok : Structure.funMap (e.onFunction (pvSeqIs 0)) ![flatInVal] =
            Structure.funMap (e.onFunction (pvOne 0)) ![] ∧
          Structure.RelMap (L := PVParLang i) PVRel.le
            ![Structure.funMap (e.onFunction (pvSeqLen 0)) ![flatInVal],
              Structure.funMap (e.onFunction (pvBoundPow b hb (c + d) 0)) ![xBVal] ] := by
        let a : Fin 4 → (PVLang 0).Term (Fin 4 ⊕ Fin 0) := fun t => Term.var (Sum.inl t)
        let mT := pvFuncT pvId (pvSeqMaskRead b hb d 0)
          ![a 0, a 1, pvFuncT pvId (pvBoundPow b hb d 0) ![a 3] ]
        let fT := pvFuncT pvId (pvSeqConcat 0) ![mT]
        have h := pv0_fact (M := M)
          ((pvLe pvId (a 2) (a 3) ⊓
              (pvFuncT pvId (pvSeqLen 0) ![a 0] =' pvFuncT pvId (pvBoundPow b hb c 0) ![a 2])) ⟹
            ((pvFuncT pvId (pvSeqIs 0) ![fT] =' pvOneT pvId) ⊓
              pvLe pvId (pvFuncT pvId (pvSeqLen 0) ![fT])
                (pvFuncT pvId (pvBoundPow b hb (c + d) 0) ![a 3])))
          (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
              (BoundedFormula.IsAtomic.equal _ _).isQF).imp
            ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF))
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
              BoundedFormula.realize_bdEqual, realize_pvLe, fT, mT, realize_pvFuncT3,
              realize_pvFuncT1, realize_pvOneT, a, Term.realize, Sum.elim_inl, pv0_nat_rel',
              pv0_nat_fun', pvSeqIs_fn, pvSeqLen_fn, pvSeqConcat_fn, pvSeqMaskRead_fn,
              pvBoundPow_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
            rintro ⟨h23, hlen0⟩
            refine ⟨pvSeqIsFn_concat _, ?_⟩
            have hle1 := pvSeqLenFn_concat_maskRead_le b d (w 0) (w 1) (pvBoundPowFn b d (w 3))
            rw [hlen0] at hle1; rw [pvBoundPowFn_add]
            exact hle1.trans (Nat.mul_le_mul_right _ (pvBoundPowFn_mono hb c h23)))
          ![uVal, vVal, x, xBVal]
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_bdEqual, realize_pvLe, fT, mT, realize_pvFuncT3, realize_pvFuncT1,
          realize_pvOneT, a, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          par_reduct_rel, par_reduct_fun] at h
        have hxle : Structure.RelMap (L := PVParLang i) PVRel.le ![x, xBVal] := by
          rw [hxB_eq]
          let b0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
          let b1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
          have hm := pv0_fact (M := M) (pvLe pvId b0 (pvFuncT pvId (pvMax2 0) ![b0, b1]))
            (BoundedFormula.IsAtomic.rel _ _).isQF (fun w => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, realize_pvLe, realize_pvFuncT2, b0, b1, Term.realize,
                Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvMax2_fn,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              exact le_max_left _ _) ![x, Structure.funMap (e.onFunction (pvSeqMax 0)) ![vVal] ]
          simpa [Formula.Realize, realize_pvLe, realize_pvFuncT2, b0, b1, Term.realize,
            par_reduct_rel, par_reduct_fun] using hm
        rw [hflatIn_eq, hmask_eq, hcap_eq]
        exact h ⟨hxle, huL⟩
      obtain ⟨hfoIs, hfoLen⟩ := (realize_pvReadAxiom1 (c + d)).mp
        (par_models_read1 (hM := hM) (c + d)) flatInVal xBVal hflat_ok.1 hflat_ok.2
      refine ⟨hout12.1, hout12.2, fun j hj => ?_⟩
      let uj := Structure.funMap (e.onFunction (pvSeqGet 0)) ![uVal, j]
      let vj := Structure.funMap (e.onFunction (pvSeqGet 0)) ![vVal, j]
      have hts_eq : (Term.func (PVParFunc.read d) ts).realize (Sum.elim p ![x, j]) =
          Structure.funMap (L := PVParLang i) (PVParFunc.read d) ![uj, vj] := by
        simp only [Term.realize]
        congr 1; ext k; fin_cases k
        · exact (huG j hj).symm
        · exact (hvG j hj).symm
      rw [hts_eq, hout_eq]
      by_cases hvalid : Structure.funMap (e.onFunction (pvSeqIs 0)) ![uj] =
            Structure.funMap (e.onFunction (pvOne 0)) ![] ∧
          Structure.RelMap (L :=
            PVParLang i) PVRel.le ![Structure.funMap (e.onFunction (pvSeqLen 0)) ![uj],
            Structure.funMap (e.onFunction (pvBoundPow b hb d 0)) ![vj] ]
      · have hvj_le_cap : Structure.RelMap (L := PVParLang i) PVRel.le
            ![Structure.funMap (e.onFunction (pvBoundPow b hb d 0)) ![vj], capVal] := by
          have hvj_le_max : Structure.RelMap (L := PVParLang i) PVRel.le
              ![vj, Structure.funMap (e.onFunction (pvSeqMax 0)) ![vVal] ] := by
            let b0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
            let b1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
            have hm := pv0_fact (M := M)
              (((pvFuncT pvId (pvSeqIs 0) ![b0] =' pvOneT pvId) ⊓
                  pvLt pvId b1 (pvFuncT pvId (pvSeqLen 0) ![b0])) ⟹
                pvLe pvId (pvSeqGetT pvId b0 b1) (pvFuncT pvId (pvSeqMax 0) ![b0]))
              (((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
                  (BoundedFormula.IsAtomic.equal _ _).isQF.not)).imp
                (BoundedFormula.IsAtomic.rel _ _).isQF)
              (fun w => by
                let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
                simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
                  BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvLe, realize_pvSeqGetT,
                  realize_pvFuncT1, realize_pvOneT, b0, b1, Term.realize,
                  Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvSeqIs_fn, pvSeqLen_fn, pvSeqGet_fn,
                  pvSeqMax_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_fin_one]
                rintro ⟨his, hja, hjb⟩
                have hlt : w 1 < (pvSeqDecode (w 0)).length := by
                  rw [← pvSeqLenFn_eq]; exact Nat.lt_of_le_of_ne hja hjb
                have hmax := pvSeqMaxFn_encode_le_iff.mp
                  (by rw [pvSeqEncode_of_is his] : pvSeqMaxFn (pvSeqEncode (pvSeqDecode (w 0))) ≤
                    pvSeqMaxFn (w 0))
                rw [pvSeqGetFn_eq, List.getD_eq_getElem _ _ hlt]
                exact hmax _ (List.getElem_mem hlt)) ![vVal, j]
            simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
              BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvLe, realize_pvSeqGetT,
              realize_pvFuncT1, realize_pvOneT, b0, b1, Term.realize,
              Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              par_reduct_rel, par_reduct_fun] at hm
            exact hm ⟨hvIs, by rwa [hvL]⟩
          have hmax_le_xB : Structure.RelMap (L := PVParLang i) PVRel.le
              ![Structure.funMap (e.onFunction (pvSeqMax 0)) ![vVal], xBVal] := by
            rw [hxB_eq]
            let b0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
            let b1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
            have hm := pv0_fact (M := M) (pvLe pvId b1 (pvFuncT pvId (pvMax2 0) ![b0, b1]))
              (BoundedFormula.IsAtomic.rel _ _).isQF (fun w => by
                let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
                simp only [Formula.Realize, realize_pvLe, realize_pvFuncT2, b0, b1, Term.realize,
                  Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvMax2_fn,
                  Matrix.cons_val_zero, Matrix.cons_val_one]
                exact le_max_right _ _) ![x, Structure.funMap (e.onFunction (pvSeqMax 0)) ![vVal] ]
            simpa [Formula.Realize, realize_pvLe, realize_pvFuncT2, b0, b1, Term.realize,
              par_reduct_rel, par_reduct_fun] using hm
          rw [hcap_eq]
          let b0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
          let b1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
          have hmono := pv0_fact (M := M)
            (pvLe pvId b0 b1 ⟹ pvLe pvId (pvFuncT pvId (pvBoundPow b hb d 0) ![b0])
              (pvFuncT pvId (pvBoundPow b hb d 0) ![b1]))
            ((BoundedFormula.IsAtomic.rel _ _).isQF.imp (BoundedFormula.IsAtomic.rel _ _).isQF)
            (fun w => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
                realize_pvFuncT1, b0, b1, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun',
                  pvBoundPow_fn, Matrix.cons_val_fin_one]
              exact pvBoundPowFn_mono hb d) ![vj, xBVal]
          simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvFuncT1,
            b0, b1, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, par_reduct_rel, par_reduct_fun] at hmono
          exact hmono ((par_reduct_rel _ _).mp
            (pv0_le_trans ((par_reduct_rel _ _).mpr hvj_le_max)
              ((par_reduct_rel _ _).mpr hmax_le_xB)))
        have hunmask_eq : Structure.funMap (e.onFunction (pvSeqGet 0))
            ![Structure.funMap (e.onFunction (pvSeqUnmaskRead b hb d 0)) ![regVal, uVal, vVal],
              j] = Structure.funMap (e.onFunction (pvSeqGet 0)) ![regVal, j] := by
          let a0 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 0)
          let a1 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 1)
          let a2 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 2)
          let a3 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 3)
          let ug := pvSeqGetT pvId a1 a3
          let vg := pvSeqGetT pvId a2 a3
          have h := pv0_fact (M := M)
            (((pvLt pvId a3 (pvFuncT pvId (pvSeqLen 0) ![a1]) ⊓
                pvLt pvId a3 (pvFuncT pvId (pvSeqLen 0) ![a2])) ⊓
              ((pvFuncT pvId (pvSeqIs 0) ![ug] =' pvOneT pvId) ⊓
                pvLe pvId (pvFuncT pvId (pvSeqLen 0) ![ug])
                  (pvFuncT pvId (pvBoundPow b hb d 0) ![vg]))) ⟹
              (pvSeqGetT pvId (pvFuncT pvId (pvSeqUnmaskRead b hb d 0) ![a0, a1, a2]) a3 ='
                pvSeqGetT pvId a0 a3))
            (((((BoundedFormula.IsAtomic.rel _ _).isQF.inf
                  (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
                ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
                  (BoundedFormula.IsAtomic.equal _ _).isQF.not)).inf
              ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                (BoundedFormula.IsAtomic.rel _ _).isQF)).imp
              (BoundedFormula.IsAtomic.equal _ _).isQF)
            (fun w => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
                realize_pvLt, realize_pvLe, BoundedFormula.realize_bdEqual, ug, vg,
                  realize_pvSeqGetT,
                realize_pvFuncT3, realize_pvFuncT1, realize_pvOneT, a0, a1, a2,
                a3, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun',
                pvSeqGet_fn, pvSeqLen_fn, pvSeqIs_fn, pvSeqUnmaskRead_fn, pvBoundPow_fn, pvOne_fn,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons, Matrix.cons_val_fin_one]
              rintro ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, ⟨his, hle⟩⟩
              have hjlt : w 3 < min (pvSeqLenFn (w 1)) (pvSeqLenFn (w 2)) :=
                lt_min (Nat.lt_of_le_of_ne h1a h1b) (Nat.lt_of_le_of_ne h2a h2b)
              rw [pvSeqUnmaskReadFn_get b d (w 0) (w 1) (w 2) (w 3) hjlt]
              simp only [his, hle, and_self, ↓reduceIte])
            ![regVal, uVal, vVal, j]
          simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
            realize_pvLt, realize_pvLe, BoundedFormula.realize_bdEqual, ug, vg, realize_pvSeqGetT,
            realize_pvFuncT3, realize_pvFuncT1, realize_pvOneT, a0, a1, a2, a3,
            Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            par_reduct_rel, par_reduct_fun] at h
          exact h ⟨⟨by rwa [huL], by rwa [hvL]⟩, hvalid⟩
        have hmask_j : Structure.funMap (e.onFunction (pvSeqLen 0)) ![maskVal] =
              Structure.funMap (e.onFunction (pvBoundPow b hb c 0)) ![x] ∧
            Structure.funMap (e.onFunction (pvSeqGet 0)) ![maskVal, j] = uj := by
          let a0 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 0)
          let a1 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 1)
          let a2 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 2)
          let a3 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 3)
          let ug := pvSeqGetT pvId a0 a3
          let vg := pvSeqGetT pvId a1 a3
          let mT := pvFuncT pvId (pvSeqMaskRead b hb d 0) ![a0, a1, a2]
          have h := pv0_fact (M := M)
            ((((pvFuncT pvId (pvSeqLen 0) ![a0] =' pvFuncT pvId (pvSeqLen 0) ![a1]) ⊓
                pvLt pvId a3 (pvFuncT pvId (pvSeqLen 0) ![a0])) ⊓
              (((pvFuncT pvId (pvSeqIs 0) ![ug] =' pvOneT pvId) ⊓
                pvLe pvId (pvFuncT pvId (pvSeqLen 0) ![ug])
                  (pvFuncT pvId (pvBoundPow b hb d 0) ![vg])) ⊓
                pvLe pvId (pvFuncT pvId (pvBoundPow b hb d 0) ![vg]) a2)) ⟹
              ((pvFuncT pvId (pvSeqLen 0) ![mT] =' pvFuncT pvId (pvSeqLen 0) ![a0]) ⊓
                (pvSeqGetT pvId mT a3 =' ug)))
            (((((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
                  (BoundedFormula.IsAtomic.equal _ _).isQF.not)).inf
              (((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                (BoundedFormula.IsAtomic.rel _ _).isQF).inf
                (BoundedFormula.IsAtomic.rel _ _).isQF))).imp
              ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                (BoundedFormula.IsAtomic.equal _ _).isQF))
            (fun w => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
                realize_pvLt, realize_pvLe, BoundedFormula.realize_bdEqual, mT, ug, vg,
                  realize_pvSeqGetT,
                realize_pvFuncT3, realize_pvFuncT1, realize_pvOneT, a0, a1, a2,
                a3, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun',
                pvSeqGet_fn, pvSeqLen_fn, pvSeqIs_fn, pvSeqMaskRead_fn, pvBoundPow_fn, pvOne_fn,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons, Matrix.cons_val_fin_one]
              rintro ⟨⟨heq, ⟨hja, hjb⟩⟩, ⟨⟨his, hle⟩, hcap⟩⟩
              have hjlt : w 3 < min (pvSeqLenFn (w 0)) (pvSeqLenFn (w 1)) := by
                rw [← heq, Nat.min_self]; exact Nat.lt_of_le_of_ne hja hjb
              refine ⟨by rw [pvSeqMaskReadFn_len, heq, Nat.min_self], ?_⟩
              rw [pvSeqMaskReadFn_get b d (w 0) (w 1) (w 2) (w 3) hjlt]
              simp only [his, hle, hcap, and_self, ↓reduceIte]) ![uVal, vVal, capVal, j]
          simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
            realize_pvLt, realize_pvLe, BoundedFormula.realize_bdEqual, mT, ug, vg,
              realize_pvSeqGetT,
            realize_pvFuncT3, realize_pvFuncT1, realize_pvOneT, a0, a1, a2, a3,
            Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            par_reduct_rel, par_reduct_fun] at h
          rw [hmask_eq]
          obtain ⟨h1, h2⟩ := h ⟨⟨huL.trans hvL.symm, by rwa [huL]⟩, ⟨hvalid, hvj_le_cap⟩⟩
          exact ⟨h1.trans huL, h2⟩
        rw [hunmask_eq]
        obtain ⟨hrdIs, hrdLen⟩ :=
          (realize_pvReadAxiom1 d).mp (par_models_read1 (hM := hM) d) uj vj hvalid.1 hvalid.2
        have hreg_is_len : Structure.funMap (e.onFunction (pvSeqIs 0))
              ![Structure.funMap (e.onFunction (pvSeqGet 0)) ![regVal, j] ] =
              Structure.funMap (e.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (e.onFunction (pvSeqLen 0))
              ![Structure.funMap (e.onFunction (pvSeqGet 0)) ![regVal, j] ] =
              Structure.funMap (e.onFunction (pvSeqLen 0)) ![uj] := by
          let a0 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
          let a1 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
          let a2 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
          let rj := pvSeqGetT pvId (pvFuncT pvId (pvSeqRegroup 0) ![a0, a1]) a2
          have h := pv0_fact (M := M)
            (((pvFuncT pvId (pvSeqLen 0) ![a0] ='
                pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqConcat 0) ![a1] ]) ⊓
              pvLt pvId a2 (pvFuncT pvId (pvSeqLen 0) ![a1])) ⟹
              ((pvFuncT pvId (pvSeqIs 0) ![rj] =' pvOneT pvId) ⊓
                (pvFuncT pvId (pvSeqLen 0) ![rj] ='
                  pvFuncT pvId (pvSeqLen 0) ![pvSeqGetT pvId a1 a2])))
            (((BoundedFormula.IsAtomic.equal _ _).isQF.inf
              ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
                (BoundedFormula.IsAtomic.equal _ _).isQF.not)).imp
              ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                (BoundedFormula.IsAtomic.equal _ _).isQF))
            (fun w => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
                realize_pvLt, BoundedFormula.realize_bdEqual, rj, realize_pvSeqGetT,
                  realize_pvFuncT2,
                realize_pvFuncT1, realize_pvOneT, a0, a1, a2, Term.realize, Sum.elim_inl,
                pv0_nat_rel', pv0_nat_fun', pvSeqGet_fn, pvSeqLen_fn,
                pvSeqIs_fn, pvSeqRegroup_fn, pvSeqConcat_fn, pvOne_fn, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rintro ⟨hfl, ⟨hja, hjb⟩⟩
              have hjlt : w 2 < pvSeqLenFn (w 1) := Nat.lt_of_le_of_ne hja hjb
              rw [pvSeqGetFn_regroup_block hjlt]
              refine ⟨pvSeqIsFn_encode _, ?_⟩
              rw [pvSeqLenFn_encode, List.length_take, List.length_drop]
              have hsum_ge := pvSeqOffsetFn_add_le_concat hjlt
              rw [pvSeqOffsetFn_eq] at hsum_ge
              have hfl' : (pvSeqDecode (w 0)).length = pvSeqLenFn (pvSeqConcatFn (w 1)) := by
                simpa [pvSeqLenFn_eq] using hfl
              omega) ![flatOutVal, maskVal, j]
          simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
            realize_pvLt, BoundedFormula.realize_bdEqual, rj, realize_pvSeqGetT, realize_pvFuncT2,
            realize_pvFuncT1, realize_pvOneT, a0, a1, a2, Term.realize, Sum.elim_inl,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, par_reduct_rel, par_reduct_fun] at h
          rw [hreg_eq]
          obtain ⟨h1, h2⟩ := h ⟨by rw [hflatOut_eq, ← hflatIn_eq]; exact hfoLen,
            by rwa [hmask_j.1]⟩
          exact ⟨h1, h2.trans (by rw [hmask_j.2])⟩
        apply par_seq_ext (hM := hM) hreg_is_len.1 hrdIs (hreg_is_len.2.trans hrdLen.symm)
        intro k hk
        rw [hreg_is_len.2] at hk
        let off := Structure.funMap (e.onFunction (pvSeqOffset 0)) ![maskVal, j]
        let pos := Structure.funMap (e.onFunction (pvAdd 0)) ![off, k]
        have hpos_facts : (Structure.RelMap (L := PVParLang i) PVRel.le
              ![pos, Structure.funMap (e.onFunction (pvSeqLen 0)) ![flatInVal] ] ∧
            pos ≠ Structure.funMap (e.onFunction (pvSeqLen 0)) ![flatInVal]) ∧
          Structure.funMap (e.onFunction (pvSeqGet 0))
              ![Structure.funMap (e.onFunction (pvSeqGet 0)) ![regVal, j], k] =
            Structure.funMap (e.onFunction (pvSeqGet 0)) ![flatOutVal, pos] ∧
          Structure.funMap (e.onFunction (pvSeqGet 0)) ![flatInVal, pos] =
            Structure.funMap (e.onFunction (pvSeqGet 0)) ![uj, k] := by
          let a : Fin 4 → (PVLang 0).Term (Fin 4 ⊕ Fin 0) := fun t => Term.var (Sum.inl t)
          let cT := pvFuncT pvId (pvSeqConcat 0) ![a 1]
          let posT := pvFuncT pvId (pvAdd 0) ![pvFuncT pvId (pvSeqOffset 0) ![a 1, a 2], a 3]
          let rg := pvFuncT pvId (pvSeqRegroup 0) ![a 0, a 1]
          have h := pv0_fact (M := M)
            ((((pvFuncT pvId (pvSeqLen 0) ![a 0] =' pvFuncT pvId (pvSeqLen 0) ![cT]) ⊓
                pvLt pvId (a 2) (pvFuncT pvId (pvSeqLen 0) ![a 1])) ⊓
              pvLt pvId (a 3) (pvFuncT pvId (pvSeqLen 0) ![pvSeqGetT pvId (a 1) (a 2)])) ⟹
              ((pvLt pvId posT (pvFuncT pvId (pvSeqLen 0) ![cT]) ⊓
                (pvSeqGetT pvId (pvSeqGetT pvId rg (a 2)) (a 3) =' pvSeqGetT pvId (a 0) posT)) ⊓
                (pvSeqGetT pvId cT posT =' pvSeqGetT pvId (pvSeqGetT pvId (a 1) (a 2)) (a 3))))
            (by
              have hlt : ∀ t₁ t₂ : (PVLang 0).Term (Fin 4 ⊕ Fin 0), (pvLt pvId t₁ t₂).IsQF :=
                fun _ _ => (BoundedFormula.IsAtomic.rel _ _).isQF.inf
                  (BoundedFormula.IsAtomic.equal _ _).isQF.not
              exact (((BoundedFormula.IsAtomic.equal _ _).isQF.inf (hlt _ _)).inf (hlt _ _)).imp
                (((hlt _ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF).inf
                  (BoundedFormula.IsAtomic.equal _ _).isQF))
            (fun w => by
              let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
              simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
                realize_pvLt, BoundedFormula.realize_bdEqual, cT, posT, rg, realize_pvSeqGetT,
                realize_pvFuncT2, realize_pvFuncT1, a, Term.realize, Sum.elim_inl, pv0_nat_rel',
                pv0_nat_fun', pvSeqGet_fn, pvSeqLen_fn, pvSeqRegroup_fn, pvSeqConcat_fn,
                pvSeqOffset_fn, pvAdd_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              rintro ⟨⟨hfl, ⟨hja, hjb⟩⟩, ⟨hka, hkb⟩⟩
              have hjlt : w 2 < pvSeqLenFn (w 1) := Nat.lt_of_le_of_ne hja hjb
              have hklt : w 3 < pvSeqLenFn (pvSeqGetFn (w 1) (w 2)) := Nat.lt_of_le_of_ne hka hkb
              have hsum_ge := pvSeqOffsetFn_add_le_concat hjlt
              have hposlt : pvSeqOffsetFn (w 1) (w 2) + w 3 < pvSeqLenFn (pvSeqConcatFn (w 1)) := by
                omega
              refine ⟨⟨⟨Nat.le_of_lt hposlt, Nat.ne_of_lt hposlt⟩, ?_⟩, ?_⟩
              · rw [pvSeqOffsetFn_eq]
                exact pvSeqGetFn_regroup hjlt hklt (by rw [hfl, ← pvSeqOffsetFn_eq]; exact hposlt)
              · rw [pvSeqOffsetFn_eq]; exact pvSeqGetFn_concat hjlt hklt)
            ![flatOutVal, maskVal, j, k]
          simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
            realize_pvLt, BoundedFormula.realize_bdEqual, cT, posT, rg, realize_pvSeqGetT,
            realize_pvFuncT2, realize_pvFuncT1, a, Term.realize, Sum.elim_inl,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, par_reduct_rel, par_reduct_fun] at h
          rw [hflatIn_eq, hreg_eq]
          obtain ⟨⟨h1, h2⟩, h3⟩ := h ⟨⟨by rw [hflatOut_eq, ← hflatIn_eq]; exact hfoLen,
            by rwa [hmask_j.1]⟩, by rwa [hmask_j.2]⟩
          exact ⟨h1, h2, by rwa [hmask_j.2] at h3⟩
        rw [hpos_facts.2.1, hflatOut_eq,
          (realize_pvReadAxiom2 (c + d)).mp (par_models_read2 (hM := hM) (c + d)) flatInVal xBVal
            pos hflat_ok.1 hflat_ok.2 hpos_facts.1, hpos_facts.2.2,
          (realize_pvReadAxiom2 d).mp (par_models_read2 (hM := hM) d) uj vj k hvalid.1 hvalid.2 hk]
      · rw [(realize_pvReadAxiom3 d).mp (par_models_read3 (hM := hM) d) uj vj hvalid]
        let a : Fin 4 → (PVLang 0).Term (Fin 4 ⊕ Fin 0) := fun t => Term.var (Sum.inl t)
        let ug := pvSeqGetT pvId (a 1) (a 3)
        let vg := pvSeqGetT pvId (a 2) (a 3)
        have h := pv0_fact (M := M)
          (((pvLt pvId (a 3) (pvFuncT pvId (pvSeqLen 0) ![a 1]) ⊓
              pvLt pvId (a 3) (pvFuncT pvId (pvSeqLen 0) ![a 2])) ⊓
            ∼((pvFuncT pvId (pvSeqIs 0) ![ug] =' pvOneT pvId) ⊓
              pvLe pvId (pvFuncT pvId (pvSeqLen 0) ![ug])
                (pvFuncT pvId (pvBoundPow b hb d 0) ![vg]))) ⟹
            (pvSeqGetT pvId (pvFuncT pvId (pvSeqUnmaskRead b hb d 0) ![a 0, a 1, a 2]) (a 3) ='
              pvZeroT pvId))
          (by
            have hlt : ∀ t₁ t₂ : (PVLang 0).Term (Fin 4 ⊕ Fin 0), (pvLt pvId t₁ t₂).IsQF :=
              fun _ _ => (BoundedFormula.IsAtomic.rel _ _).isQF.inf
                (BoundedFormula.IsAtomic.equal _ _).isQF.not
            exact (((hlt _ _).inf (hlt _ _)).inf
              ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
                (BoundedFormula.IsAtomic.rel _ _).isQF).not).imp
              (BoundedFormula.IsAtomic.equal _ _).isQF)
          (fun w => by
            let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
            simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
              BoundedFormula.realize_not, realize_pvLt, realize_pvLe,
              BoundedFormula.realize_bdEqual, ug, vg, realize_pvSeqGetT, realize_pvFuncT3,
              realize_pvFuncT1, realize_pvOneT, realize_pvZeroT, a, Term.realize,
              Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvSeqGet_fn, pvSeqLen_fn, pvSeqIs_fn,
              pvSeqUnmaskRead_fn, pvBoundPow_fn, pvOne_fn, pvZero_fn, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
              Matrix.cons_val_fin_one]
            rintro ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hbad⟩
            have hjlt : w 3 < min (pvSeqLenFn (w 1)) (pvSeqLenFn (w 2)) :=
              lt_min (Nat.lt_of_le_of_ne h1a h1b) (Nat.lt_of_le_of_ne h2a h2b)
            rw [pvSeqUnmaskReadFn_get b d (w 0) (w 1) (w 2) (w 3) hjlt]
            simp only [hbad, ↓reduceIte])
          ![regVal, uVal, vVal, j]
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_not, realize_pvLt, realize_pvLe, BoundedFormula.realize_bdEqual,
          ug, vg, realize_pvSeqGetT, realize_pvFuncT3, realize_pvFuncT1,
          realize_pvOneT, realize_pvZeroT, a, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, par_reduct_rel, par_reduct_fun] at h
        exact h ⟨⟨by rwa [huL], by rwa [hvL]⟩, hvalid⟩

end Papers.arxiv_2602_19934
