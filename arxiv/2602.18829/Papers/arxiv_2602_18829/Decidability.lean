/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathasivam Kalithasan, Viji Z. Thomas, "On
   the decidability of the integrability of finite groups", arXiv:2602.18829 (v1),
   https://arxiv.org/abs/2602.18829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Papers.arxiv_2602_18829.Basic
public import Papers.arxiv_2602_18829.CayleyTable

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Data.Fintype.EquivFin
import Papers.arxiv_2602_18829.CentralizerLemmas
import Papers.arxiv_2602_18829.MainTheorem
import TauCeti.Computability.Primrec.Bitwise

/-!
# Decidability of the Integrability of Finite Groups (`arXiv:2602.18829`)

Formalization (under standard Lean axioms) of the Main Corollary from Sathasivam Kalithasan and
Viji Z. Thomas, *On the decidability of the integrability of finite groups*
(`02.tex`, `arXiv:2602.18829`): deciding whether a finite group $G$
is integrable by searching finite groups of order divisible by $|G|$ up to the Kalithasan–Thomas
bound $(|\mathrm{Aut}(G)|\,|Z(G)|^{2\mu(G)})^{d(Z(G)) + 1}$ and testing whether their derived
subgroups are isomorphic to $G$.

## Main declarations

- **Cayley-table integrability predicates**:
  `Papers.arxiv_2602_18829.IsIntegrableGroupTable`,
  `Papers.arxiv_2602_18829.isIntegrableGroupTable_def`,
  `Papers.arxiv_2602_18829.isIntegrableGroupTable_iff`,
  `Papers.arxiv_2602_18829.IsIntegrableGroupCode`,
  `Papers.arxiv_2602_18829.isIntegrableGroupCode_def`,
  `Papers.arxiv_2602_18829.isIntegrableGroupCode_iff`,
  `Papers.arxiv_2602_18829.isIntegrableGroupCode_encode`,
  `Papers.arxiv_2602_18829.exists_tableList_mulEquiv_and_isIntegrable_iff` (representation
  completeness over `Papers.arxiv_2602_18829.IsGroupTableList`).
- **Decidability theorems (`02.tex:108–115`)**:
  `Papers.arxiv_2602_18829.primrecPred_isIntegrableGroupTable`,
  `Papers.arxiv_2602_18829.computablePred_isIntegrableGroupTable`,
  `Papers.arxiv_2602_18829.primrecPred_isIntegrableGroupCode`,
  `Papers.arxiv_2602_18829.computablePred_isIntegrableGroupCode`, and
  `Papers.arxiv_2602_18829.decidableIsIntegrable` for `Papers.arxiv_2602_18829.IsIntegrable`.
- **Positive and non-abelian negative witnesses**:
  `Papers.arxiv_2602_18829.isIntegrableGroupTable_two` (order-`2` table `[0, 1, 1, 0]`),
  `Papers.arxiv_2602_18829.not_isIntegrable_perm_fin_three` ($S_3$), and
  `Papers.arxiv_2602_18829.exists_finite_not_isIntegrable_and_table`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18829

open scoped commutatorElement IsMulCommutative

universe u

/-! ### 1. Cayley-Table Integrability Predicates and Representation Completeness -/

/-- A pair `(n, L) : ℕ × List ℕ` represents an integrable finite group if `IsGroupTableList n L`
holds and there exists a group `G : Type` realized by the Cayley table `(n, L)` that is
integrable. -/
@[expose] def IsIntegrableGroupTable (p : ℕ × List ℕ) : Prop :=
  IsGroupTableList p.1 p.2 ∧
    ∃ (G : Type) (_ : Group G) (e : G ≃ Fin p.1),
      (∀ x y : G, (e (x * y)).1 = p.2.getD ((e x).1 * p.1 + (e y).1) 0) ∧
      IsIntegrable G

/-- Definitional unfolding of `Papers.arxiv_2602_18829.IsIntegrableGroupTable`. -/
theorem isIntegrableGroupTable_def (p : ℕ × List ℕ) :
    IsIntegrableGroupTable p =
      (IsGroupTableList p.1 p.2 ∧
        ∃ (G : Type) (_ : Group G) (e : G ≃ Fin p.1),
          (∀ x y : G, (e (x * y)).1 = p.2.getD ((e x).1 * p.1 + (e y).1) 0) ∧
          IsIntegrable G) :=
  rfl

/-- Characterization of `Papers.arxiv_2602_18829.IsIntegrableGroupTable`. -/
@[simp, grind =]
theorem isIntegrableGroupTable_iff (p : ℕ × List ℕ) :
    IsIntegrableGroupTable p ↔
      IsGroupTableList p.1 p.2 ∧
        ∃ (G : Type) (_ : Group G) (e : G ≃ Fin p.1),
          (∀ x y : G, (e (x * y)).1 = p.2.getD ((e x).1 * p.1 + (e y).1) 0) ∧
          IsIntegrable G :=
  Iff.rfl

private lemma isIntegrableGroupTable_iff_tableFin {n : ℕ} {L : List ℕ} (hL : IsGroupTableList n L) :
    IsIntegrableGroupTable (n, L) ↔
      @IsIntegrable (CayleyElem n) (groupOfTableList hL) := by
  let _inst : Group (CayleyElem n) := groupOfTableList hL
  constructor
  · rintro ⟨-, G, instG, e, hmul, hG⟩
    exact (isIntegrable_congr (mulEquivOfTableRel hL e hmul)).mp hG
  · intro hFin
    refine ⟨hL, CayleyElem n, _inst, cayleyElemEquiv n, ?_, hFin⟩
    intro x y
    rw [cayleyElemEquiv_apply, cayleyElemEquiv_apply, cayleyElemEquiv_apply,
      groupOfTableList_mul_val hL x y]

/-- A natural number `c : ℕ` codes an integrable finite group table if `Encodable.decode c`
yields a pair `(n, L) : ℕ × List ℕ` satisfying `IsIntegrableGroupTable (n, L)`. -/
@[expose] def IsIntegrableGroupCode (c : ℕ) : Prop :=
  ∃ p ∈ (Encodable.decode (α := ℕ × List ℕ) c), IsIntegrableGroupTable p

/-- Definitional unfolding of `Papers.arxiv_2602_18829.IsIntegrableGroupCode`. -/
theorem isIntegrableGroupCode_def (c : ℕ) :
    IsIntegrableGroupCode c =
      ∃ p ∈ (Encodable.decode (α := ℕ × List ℕ) c), IsIntegrableGroupTable p :=
  rfl

/-- Characterization of `Papers.arxiv_2602_18829.IsIntegrableGroupCode`. -/
@[simp, grind =]
theorem isIntegrableGroupCode_iff (c : ℕ) :
    IsIntegrableGroupCode c ↔
      ∃ p ∈ (Encodable.decode (α := ℕ × List ℕ) c), IsIntegrableGroupTable p :=
  Iff.rfl

/-- Encoding a table pair `(n, L)` preserves `Papers.arxiv_2602_18829.IsIntegrableGroupTable`. -/
theorem isIntegrableGroupCode_encode (p : ℕ × List ℕ) :
    IsIntegrableGroupCode (Encodable.encode p) ↔ IsIntegrableGroupTable p := by
  rw [isIntegrableGroupCode_iff, Encodable.encodek]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']

private lemma getD_tableListOfEquiv_normEquiv {G : Type*} [Group G] (n : ℕ) (hn : 0 < n)
    (e : G ≃ Fin n) (x y : G) :
    let e₀ := normEquiv n hn e
    (e₀ (x * y)).1 =
      (tableListOfEquiv n hn e).getD ((e₀ x).1 * n + (e₀ y).1) 0 := by
  intro e₀
  rw [getD_tableListOfEquiv n hn e (e₀ x).2 (e₀ y).2]
  dsimp only [e₀]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- **Representation completeness**: every finite group `G` admits an explicit Cayley table
`(n, L)` satisfying `IsGroupTableList n L` realized by `G` such that
`IsIntegrable G ↔ IsIntegrableGroupTable (n, L)`. -/
theorem exists_tableList_mulEquiv_and_isIntegrable_iff (G : Type u) [Group G] [Finite G] :
    ∃ (n : ℕ) (L : List ℕ), IsGroupTableList n L ∧
      (∃ e : G ≃ Fin n, ∀ x y : G, (e (x * y)).1 = L.getD ((e x).1 * n + (e y).1) 0) ∧
      (IsIntegrable G ↔ IsIntegrableGroupTable (n, L)) := by
  classical
  have instF : Fintype G := Fintype.ofFinite G
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  have hn : 0 < Fintype.card G := Fintype.card_pos
  let L := tableListOfEquiv (Fintype.card G) hn e
  have hL : IsGroupTableList (Fintype.card G) L :=
    isGroupTableList_tableListOfEquiv (Fintype.card G) hn e
  let e₀ := normEquiv (Fintype.card G) hn e
  have hmul : ∀ x y : G,
      (e₀ (x * y)).1 = L.getD ((e₀ x).1 * Fintype.card G + (e₀ y).1) 0 :=
    getD_tableListOfEquiv_normEquiv (Fintype.card G) hn e
  let em : @MulEquiv G (CayleyElem (Fintype.card G)) _ (groupOfTableList hL).toMul :=
    mulEquivOfTableRel hL e₀ hmul
  refine ⟨Fintype.card G, L, hL, ⟨e₀, hmul⟩, ?_⟩
  rw [isIntegrableGroupTable_iff_tableFin hL]
  exact @isIntegrable_congr _ _ _ (groupOfTableList hL) em

/-! ### 2. Commutator-Subgroup Matching, Bounded Search, and Decidability Theorems -/

private lemma primrecPred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a ↦ p a → q a :=
  (hp.not.or hq).of_eq fun _ ↦ imp_iff_not_or.symm

private lemma primrecPred_eq_of {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a ↦ f a = g a :=
  Primrec.eq.comp hf hg

private lemma primrecPred_lt_of {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a ↦ f a < g a :=
  Primrec.nat_lt.comp hf hg

private lemma primrecPred_testBit_of {α : Type*} [Primcodable α] {m k : α → ℕ}
    (hm : Primrec m) (hk : Primrec k) :
    PrimrecPred fun a ↦ (m a).testBit (k a) = true :=
  primrecPred_eq_of (Primrec.nat_testBit.comp hm hk) (Primrec.const true)

private def codeComm (n c i j : ℕ) : ℕ :=
  codeMul n c (codeMul n c i j) (codeMul n c (codeInv n c i) (codeInv n c j))

private def commGensPred (p : ℕ × ℕ) (k : ℕ) : Prop :=
  ∃ i < p.1, ∃ j < p.1, codeComm p.1 p.2 i j = k

private instance (p : ℕ × ℕ) : DecidablePred (commGensPred p) :=
  fun k ↦ inferInstanceAs (Decidable (∃ i < p.1, ∃ j < p.1, codeComm p.1 p.2 i j = k))

private def commClosureMask (q d : ℕ) : ℕ :=
  codeClosure q d (maskOfFun q (commGensPred (q, d)))

private lemma primrec_commClosureMask_of {α : Type*} [Primcodable α] {q d : α → ℕ}
    (hq : Primrec q) (hd : Primrec d) :
    Primrec fun a ↦ commClosureMask (q a) (d a) := by
  have hcomm_j : PrimrecRel fun (r : ((ℕ × ℕ) × ℕ) × ℕ) (j : ℕ) ↦
      codeComm r.1.1.1 r.1.1.2 r.2 j = r.1.2 := by
    let hq4 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    let hd4 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    let hk4 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hi4 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2 := Primrec.snd.comp Primrec.fst
    exact (primrecPred_eq_of
      (primrec_codeMul_of hq4 hd4
        (primrec_codeMul_of hq4 hd4 hi4 Primrec.snd)
        (primrec_codeMul_of hq4 hd4
          (primrec_codeInv_of hq4 hd4 hi4) (primrec_codeInv_of hq4 hd4 Primrec.snd)))
      hk4).primrecRel
  have hcomm_i : PrimrecRel fun (r : (ℕ × ℕ) × ℕ) (i : ℕ) ↦
      ∃ j < r.1.1, codeComm r.1.1 r.1.2 i j = r.2 :=
    (hcomm_j.exists_lt_bound (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).primrecRel
  have hgens : PrimrecRel commGensPred :=
    (hcomm_i.exists_lt_bound (Primrec.fst.comp Primrec.fst)).primrecRel
  have hbase : Primrec₂ commClosureMask :=
    (primrec_codeClosure_of Primrec.fst Primrec.snd (primrec_maskOfFun Primrec.fst hgens)).to₂
  exact hbase.comp hq hd

private lemma coe_maskToFinset_commClosureMask {q d : ℕ} (hd : isGroupCode q d) :
    let _ : Group (CayleyElem q) := groupOfCode hd
    (maskToFinset q (commClosureMask q d) : Set (CayleyElem q)) =
      (_root_.commutator (CayleyElem q) : Set (CayleyElem q)) := by
  intro _
  rw [commClosureMask, coe_maskToFinset_codeClosure hd, _root_.commutator_eq_closure]
  congr 2
  ext ⟨⟨k, hk⟩⟩
  rw [Finset.mem_coe, mem_maskToFinset, testBit_maskOfFun]
  simp only [hk, true_and, decide_eq_true_eq, _root_.mem_commutatorSet_iff, commGensPred,
    codeComm]
  constructor
  · rintro ⟨i, hi, j, hj, hkeq⟩
    refine ⟨⟨⟨i, hi⟩⟩, ⟨⟨j, hj⟩⟩, CayleyElem.val_ext ?_⟩
    rw [commutatorElement_def, mul_assoc, groupOfCode_mul_val hd, groupOfCode_mul_val hd,
      groupOfCode_mul_val hd, groupOfCode_inv_val hd, groupOfCode_inv_val hd]
    exact hkeq
  · rintro ⟨⟨⟨i, hi⟩⟩, ⟨⟨j, hj⟩⟩, hkeq⟩
    refine ⟨i, hi, j, hj, ?_⟩
    have hval := congrArg (fun z : CayleyElem q ↦ z.toFin.1) hkeq
    rw [commutatorElement_def, mul_assoc, groupOfCode_mul_val hd, groupOfCode_mul_val hd,
      groupOfCode_mul_val hd, groupOfCode_inv_val hd, groupOfCode_inv_val hd] at hval
    exact hval

private def isCommutatorIsoCode (n c q d fc : ℕ) : Prop :=
  fc < q ^ n ∧
    (∀ i < n, (commClosureMask q d).testBit (seqGet q fc i) = true) ∧
    (∀ i < n, ∀ j < n,
      seqGet q fc (codeMul n c i j) = codeMul q d (seqGet q fc i) (seqGet q fc j)) ∧
    (∀ i < n, ∀ j < n, seqGet q fc i = seqGet q fc j → i = j) ∧
    (∀ k < q, (commClosureMask q d).testBit k = true → ∃ i < n, seqGet q fc i = k)

private instance (n c q d : ℕ) : DecidablePred (isCommutatorIsoCode n c q d) :=
  fun fc ↦ inferInstanceAs (Decidable
    (fc < q ^ n ∧
      (∀ i < n, (commClosureMask q d).testBit (seqGet q fc i) = true) ∧
      (∀ i < n, ∀ j < n,
        seqGet q fc (codeMul n c i j) = codeMul q d (seqGet q fc i) (seqGet q fc j)) ∧
      (∀ i < n, ∀ j < n, seqGet q fc i = seqGet q fc j → i = j) ∧
      (∀ k < q, (commClosureMask q d).testBit k = true → ∃ i < n, seqGet q fc i = k)))

private lemma primrecRel_isCommutatorIsoCode :
    PrimrecRel fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (fc : ℕ) ↦
      isCommutatorIsoCode p.1.1.1 p.1.1.2 p.1.2 p.2 fc := by
  let hn1 : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hq1 : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hn2 : Primrec fun s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1.1 :=
    hn1.comp Primrec.fst
  let hc2 : Primrec fun s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  let hq2 : Primrec fun s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.2 :=
    hq1.comp Primrec.fst
  let hd2 : Primrec fun s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hfc2 : Primrec fun s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2 := Primrec.snd.comp Primrec.fst
  let hn3 : Primrec fun t : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.1.1.1 :=
    hn2.comp Primrec.fst
  let hc3 : Primrec fun t : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.1.1.2 :=
    hc2.comp Primrec.fst
  let hq3 : Primrec fun t : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.1.2 :=
    hq2.comp Primrec.fst
  let hd3 : Primrec fun t : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.2 :=
    hd2.comp Primrec.fst
  let hfc3 : Primrec fun t : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.2 :=
    hfc2.comp Primrec.fst
  let hi3 : Primrec fun t : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.2 :=
    Primrec.snd.comp Primrec.fst
  have h1 : PrimrecRel fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (fc : ℕ) ↦ fc < p.1.2 ^ p.1.1.1 :=
    (primrecPred_lt_of Primrec.snd (Primrec.nat_pow.comp hq1 hn1)).primrecRel
  have h2_rel : PrimrecRel fun (r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (i : ℕ) ↦
      (commClosureMask r.1.1.2 r.1.2).testBit (seqGet r.1.1.2 r.2 i) = true :=
    (primrecPred_testBit_of (primrec_commClosureMask_of hq2 hd2)
      (primrec_seqGet_of hq2 hfc2 Primrec.snd)).primrecRel
  have h2 : PrimrecRel fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (fc : ℕ) ↦
      ∀ i < p.1.1.1, (commClosureMask p.1.2 p.2).testBit (seqGet p.1.2 fc i) = true :=
    (h2_rel.forall_lt_bound hn1).primrecRel
  have h3_j : PrimrecRel fun (s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (j : ℕ) ↦
      seqGet s.1.1.1.2 s.1.2 (codeMul s.1.1.1.1.1 s.1.1.1.1.2 s.2 j) =
        codeMul s.1.1.1.2 s.1.1.2 (seqGet s.1.1.1.2 s.1.2 s.2) (seqGet s.1.1.1.2 s.1.2 j) :=
    (primrecPred_eq_of
      (primrec_seqGet_of hq3 hfc3 (primrec_codeMul_of hn3 hc3 hi3 Primrec.snd))
      (primrec_codeMul_of hq3 hd3 (primrec_seqGet_of hq3 hfc3 hi3)
        (primrec_seqGet_of hq3 hfc3 Primrec.snd))).primrecRel
  have h3 : PrimrecRel fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (fc : ℕ) ↦
      ∀ i < p.1.1.1, ∀ j < p.1.1.1,
        seqGet p.1.2 fc (codeMul p.1.1.1 p.1.1.2 i j) =
          codeMul p.1.2 p.2 (seqGet p.1.2 fc i) (seqGet p.1.2 fc j) :=
    ((h3_j.forall_lt_bound hn2).primrecRel.forall_lt_bound hn1).primrecRel
  have h4_j : PrimrecRel fun (s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (j : ℕ) ↦
      seqGet s.1.1.1.2 s.1.2 s.2 = seqGet s.1.1.1.2 s.1.2 j → s.2 = j :=
    (primrecPred_imp
      (primrecPred_eq_of (primrec_seqGet_of hq3 hfc3 hi3) (primrec_seqGet_of hq3 hfc3 Primrec.snd))
      (primrecPred_eq_of hi3 Primrec.snd)).primrecRel
  have h4 : PrimrecRel fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (fc : ℕ) ↦
      ∀ i < p.1.1.1, ∀ j < p.1.1.1,
        seqGet p.1.2 fc i = seqGet p.1.2 fc j → i = j :=
    ((h4_j.forall_lt_bound hn2).primrecRel.forall_lt_bound hn1).primrecRel
  have h5_i : PrimrecRel fun (s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (i : ℕ) ↦
      seqGet s.1.1.1.2 s.1.2 i = s.2 :=
    (primrecPred_eq_of (primrec_seqGet_of hq3 hfc3 Primrec.snd) hi3).primrecRel
  have h5_k : PrimrecRel fun (r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (k : ℕ) ↦
      (commClosureMask r.1.1.2 r.1.2).testBit k = true →
        ∃ i < r.1.1.1.1, seqGet r.1.1.2 r.2 i = k :=
    (primrecPred_imp (primrecPred_testBit_of (primrec_commClosureMask_of hq2 hd2) Primrec.snd)
      (h5_i.exists_lt_bound hn2)).primrecRel
  have h5 : PrimrecRel fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (fc : ℕ) ↦
      ∀ k < p.1.2, (commClosureMask p.1.2 p.2).testBit k = true →
        ∃ i < p.1.1.1, seqGet p.1.2 fc i = k :=
    (h5_k.forall_lt_bound hq1).primrecRel
  exact (h1.and (h2.and (h3.and (h4.and h5)))).primrecRel

private def isIntegrableCodePair (p : ℕ × ℕ) : Prop :=
  isGroupCode p.1 p.2 ∧
    ∃ q ≤ codeBound p.1 p.2,
      0 < q ∧ p.1 ∣ q ∧
        ∃ d < q ^ (q * q),
          isGroupCode q d ∧
            ∃ fc < q ^ p.1, isCommutatorIsoCode p.1 p.2 q d fc

private instance (p : ℕ × ℕ) : Decidable (isIntegrableCodePair p) :=
  inferInstanceAs (Decidable
    (isGroupCode p.1 p.2 ∧
      ∃ q ≤ codeBound p.1 p.2,
        0 < q ∧ p.1 ∣ q ∧
          ∃ d < q ^ (q * q),
            isGroupCode q d ∧
              ∃ fc < q ^ p.1, isCommutatorIsoCode p.1 p.2 q d fc))

private lemma primrecPred_isIntegrableCodePair : PrimrecPred isIntegrableCodePair := by
  have hfc : PrimrecRel fun (p : (ℕ × ℕ) × ℕ) (d : ℕ) ↦
      isGroupCode p.2 d ∧ ∃ fc < p.2 ^ p.1.1, isCommutatorIsoCode p.1.1 p.1.2 p.2 d fc :=
    ((primrecRel_isGroupCode.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).and
      (primrecRel_isCommutatorIsoCode.exists_lt_bound
        (Primrec.nat_pow.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).primrecRel
  have hd : PrimrecRel fun (p : ℕ × ℕ) (q : ℕ) ↦
      0 < q ∧ p.1 ∣ q ∧ ∃ d < q ^ (q * q),
        isGroupCode q d ∧ ∃ fc < q ^ p.1, isCommutatorIsoCode p.1 p.2 q d fc :=
    ((primrecPred_lt_of (Primrec.const 0) Primrec.snd).and
      ((Primrec.nat_dvd.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).and
        (hfc.exists_lt_bound
          (Primrec.nat_pow.comp Primrec.snd
            (Primrec.nat_mul.comp Primrec.snd Primrec.snd))))).primrecRel
  exact primrecRel_isGroupCode.and (hd.exists_le_bound primrec_codeBound)

private lemma isIntegrableCodePair_sound {n c : ℕ} (hc : isGroupCode n c)
    (hpair : isIntegrableCodePair (n, c)) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    IsIntegrable (CayleyElem n) := by
  intro _
  obtain ⟨-, q, -, -, -, d, -, hd, fc, -, hcomm⟩ := hpair
  let _instQ : Group (CayleyElem q) := groupOfCode hd
  have hmem : ∀ i : CayleyElem n,
      (⟨⟨seqGet q fc i.toFin.1, seqGet_lt hd.1⟩⟩ : CayleyElem q) ∈
        _root_.commutator (CayleyElem q) := by
    intro ⟨⟨i, hi⟩⟩
    rw [← SetLike.mem_coe, ← coe_maskToFinset_commClosureMask hd, Finset.mem_coe, mem_maskToFinset]
    exact hcomm.2.1 i hi
  have hmap_mul : ∀ x y : CayleyElem n,
      (⟨⟨⟨seqGet q fc (x * y).toFin.1, seqGet_lt hd.1⟩⟩, hmem (x * y)⟩ :
        _root_.commutator (CayleyElem q)) =
      ⟨⟨⟨seqGet q fc x.toFin.1, seqGet_lt hd.1⟩⟩, hmem x⟩ *
        ⟨⟨⟨seqGet q fc y.toFin.1, seqGet_lt hd.1⟩⟩, hmem y⟩ := by
    intro x y
    refine Subtype.ext (CayleyElem.val_ext ?_)
    dsimp only
    have hmul_xy : (x * y).toFin.1 = codeMul n c x.toFin.1 y.toFin.1 :=
      groupOfCode_mul_val hc x y
    have hmul_rhs :
        ((⟨⟨⟨seqGet q fc x.toFin.1, seqGet_lt hd.1⟩⟩, hmem x⟩ *
            ⟨⟨⟨seqGet q fc y.toFin.1, seqGet_lt hd.1⟩⟩, hmem y⟩ :
          _root_.commutator (CayleyElem q)) : CayleyElem q).toFin.1 =
          codeMul q d (seqGet q fc x.toFin.1) (seqGet q fc y.toFin.1) := by
      rw [Subgroup.coe_mul, groupOfCode_mul_val hd]
    rw [hmul_xy, hmul_rhs]
    exact hcomm.2.2.1 x.toFin.1 x.toFin.2 y.toFin.1 y.toFin.2
  let f : CayleyElem n →* _root_.commutator (CayleyElem q) :=
    { toFun := fun i ↦ ⟨⟨⟨seqGet q fc i.toFin.1, seqGet_lt hd.1⟩⟩, hmem i⟩
      map_one' := by
        let m : CayleyElem n → _root_.commutator (CayleyElem q) := fun i ↦
          ⟨⟨⟨seqGet q fc i.toFin.1, seqGet_lt hd.1⟩⟩, hmem i⟩
        have h11 : m 1 * m 1 = m 1 := by rw [← hmap_mul 1 1, mul_one]
        exact mul_right_cancel (b := m 1) (h11.trans (one_mul _).symm)
      map_mul' := hmap_mul }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, ?_⟩
    · exact CayleyElem.val_ext (hcomm.2.2.2.1 x.toFin.1 x.toFin.2 y.toFin.1 y.toFin.2
        (congrArg (fun z : _root_.commutator (CayleyElem q) ↦ z.1.toFin.1) hxy))
    · rintro ⟨⟨⟨k, hk⟩⟩, hkc⟩
      have hbit : (commClosureMask q d).testBit k = true := by
        rw [← SetLike.mem_coe, ← coe_maskToFinset_commClosureMask hd, Finset.mem_coe,
          mem_maskToFinset] at hkc
        exact hkc
      obtain ⟨i, hi, hik⟩ := hcomm.2.2.2.2 k hk hbit
      exact ⟨⟨⟨i, hi⟩⟩, Subtype.ext (CayleyElem.val_ext hik)⟩
  have heq : IsIntegralOf (CayleyElem q) (CayleyElem n) := ⟨(MulEquiv.ofBijective f hbij).symm⟩
  exact heq.isIntegrable

private lemma exists_groupCode_iso {Q : Type*} [Group Q] [Finite Q] :
    ∃ (q d : ℕ) (hd : isGroupCode q d),
      Nat.card Q = q ∧
      d < q ^ (q * q) ∧
      Nonempty (@MulEquiv Q (CayleyElem q) _ (groupOfCode hd).toMul) := by
  classical
  have instF : Fintype Q := Fintype.ofFinite Q
  let q := Fintype.card Q
  have hq_pos : 0 < q := Fintype.card_pos
  let e : Q ≃ Fin q := Fintype.equivFin Q
  let L := tableListOfEquiv q hq_pos e
  have hL : IsGroupTableList q L := isGroupTableList_tableListOfEquiv q hq_pos e
  let d := tableListToCode q L
  have hd : isGroupCode q d := isGroupCode_tableListToCode hL
  let e₀ := normEquiv q hq_pos e
  have hmul : ∀ x y : Q, (e₀ (x * y)).1 = L.getD ((e₀ x).1 * q + (e₀ y).1) 0 :=
    getD_tableListOfEquiv_normEquiv q hq_pos e
  let _inst : Group (CayleyElem q) := groupOfCode hd
  let em : @MulEquiv Q (CayleyElem q) _ (groupOfCode hd).toMul :=
    { toEquiv := e₀.trans (cayleyElemEquiv q).symm
      map_mul' := fun x y ↦ CayleyElem.val_ext <| by
        rw [groupOfCode_mul_val hd]
        change (e₀ (x * y)).1 = codeMul q d (e₀ x).1 (e₀ y).1
        rw [codeMul_tableListToCode hL.1 hL.2.2.1 (e₀ x).2 (e₀ y).2, hmul x y] }
  exact ⟨q, d, hd, Nat.card_eq_fintype_card, hd.2.1, ⟨em⟩⟩

private lemma isIntegrableCodePair_complete {n c : ℕ} (hc : isGroupCode n c)
    (hG : @IsIntegrable (CayleyElem n) (groupOfCode hc)) :
    isIntegrableCodePair (n, c) := by
  classical
  let _instG : Group (CayleyElem n) := groupOfCode hc
  obtain ⟨Q, _instQ, _instFinQ, hQ_int, hQ_bound⟩ := hG.exists_integral_card_le
  obtain ⟨q, d, hd, hq_eq, hd_lt, ⟨em⟩⟩ := exists_groupCode_iso (Q := Q)
  let _instTq : Group (CayleyElem q) := groupOfCode hd
  have hq_pos : 0 < q := hd.1
  have hq_bound : q ≤ codeBound n c := by
    rw [← hq_eq, codeBound_eq hc]
    exact hQ_bound
  have hdvd : n ∣ q := by
    rw [← card_cayleyElem n, ← Nat.card_eq_fintype_card, ← hq_eq]
    exact hQ_int.natCard_dvd
  have hT_int : IsIntegralOf (CayleyElem q) (CayleyElem n) :=
    hQ_int.congr em (MulEquiv.refl (CayleyElem n))
  obtain ⟨e_comm⟩ := hT_int
  let ψ : CayleyElem n ≃* _root_.commutator (CayleyElem q) := e_comm.symm
  let fa : ℕ → ℕ := fun i ↦ if hi : i < n then (ψ ⟨⟨i, hi⟩⟩).1.toFin.1 else 0
  have hfa_lt : ∀ i < n, fa i < q := fun i hi ↦ by
    simp only [fa, hi, ↓reduceDIte]
    exact (ψ ⟨⟨i, hi⟩⟩).1.toFin.2
  let fc : ℕ := ∑ i ∈ Finset.range n, fa i * q ^ i
  have hfc_lt : fc < q ^ n := baseCode_lt q n fa hfa_lt
  have hfc_get : ∀ {i : ℕ} (hi : i < n), seqGet q fc i = (ψ ⟨⟨i, hi⟩⟩).1.toFin.1 := fun hi ↦ by
    rw [seqGet_baseCode hq_pos fa hfa_lt hi]
    simp only [fa, hi, ↓reduceDIte]
  refine ⟨hc, q, hq_bound, hq_pos, hdvd, d, hd_lt, hd, fc, hfc_lt, hfc_lt, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hfc_get hi]
    have hmem : (ψ ⟨⟨i, hi⟩⟩).1 ∈ _root_.commutator (CayleyElem q) := (ψ ⟨⟨i, hi⟩⟩).2
    rw [← SetLike.mem_coe, ← coe_maskToFinset_commClosureMask hd, Finset.mem_coe,
      mem_maskToFinset] at hmem
    exact hmem
  · intro i hi j hj
    have hmul_lt : codeMul n c i j < n := (codeMul_def n c i j).symm ▸ seqGet_lt hc.1
    have hmul_eq : (⟨⟨codeMul n c i j, hmul_lt⟩⟩ : CayleyElem n) =
        ⟨⟨i, hi⟩⟩ * ⟨⟨j, hj⟩⟩ :=
      CayleyElem.val_ext (groupOfCode_mul_val hc ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩).symm
    rw [hfc_get hmul_lt, hfc_get hi, hfc_get hj, hmul_eq, map_mul, Subgroup.coe_mul,
      groupOfCode_mul_val hd]
  · intro i hi j hj hseq
    rw [hfc_get hi, hfc_get hj] at hseq
    have hψ : ψ ⟨⟨i, hi⟩⟩ = ψ ⟨⟨j, hj⟩⟩ := Subtype.ext (CayleyElem.val_ext hseq)
    exact congrArg (fun z : CayleyElem n ↦ z.toFin.1) (ψ.injective hψ)
  · intro k hk hbit
    have hmem : (⟨⟨k, hk⟩⟩ : CayleyElem q) ∈ _root_.commutator (CayleyElem q) := by
      rw [← SetLike.mem_coe, ← coe_maskToFinset_commClosureMask hd, Finset.mem_coe,
        mem_maskToFinset]
      exact hbit
    obtain ⟨⟨⟨i, hi⟩⟩, hψ⟩ := ψ.surjective ⟨⟨⟨k, hk⟩⟩, hmem⟩
    refine ⟨i, hi, ?_⟩
    rw [hfc_get hi]
    exact congrArg (fun z : _root_.commutator (CayleyElem q) ↦ z.1.toFin.1) hψ

private def isBoundedTableList (n : ℕ) (L : List ℕ) : Prop :=
  L.length = n * n ∧ ∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n

private instance (n : ℕ) (L : List ℕ) : Decidable (isBoundedTableList n L) :=
  inferInstanceAs (Decidable (L.length = n * n ∧ ∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n))

private def tableDecider (p : ℕ × List ℕ) : Bool :=
  decide (isBoundedTableList p.1 p.2 ∧ isIntegrableCodePair (p.1, tableListToCode p.1 p.2))

private lemma primrec_tableDecider : Primrec tableDecider := by
  have hlen : PrimrecPred fun p : ℕ × List ℕ ↦ p.2.length = p.1 * p.1 :=
    primrecPred_eq_of (Primrec.list_length.comp Primrec.snd)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  have hent_j : PrimrecRel fun (q : (ℕ × List ℕ) × ℕ) (j : ℕ) ↦
      q.1.2.getD (q.2 * q.1.1 + j) 0 < q.1.1 := by
    let hn3 : Primrec fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hL3 : Primrec fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hi3 : Primrec fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp Primrec.fst
    exact (primrecPred_lt_of
      ((Primrec.list_getD 0).comp hL3 (Primrec.nat_add.comp (Primrec.nat_mul.comp hi3 hn3)
        Primrec.snd))
      hn3).primrecRel
  have hent : PrimrecPred fun p : ℕ × List ℕ ↦
      ∀ i < p.1, ∀ j < p.1, p.2.getD (i * p.1 + j) 0 < p.1 :=
    (hent_j.forall_lt_bound (Primrec.fst.comp Primrec.fst)).primrecRel.forall_lt_bound Primrec.fst
  have hpair : PrimrecPred fun p : ℕ × List ℕ ↦
      isBoundedTableList p.1 p.2 ∧ isIntegrableCodePair (p.1, tableListToCode p.1 p.2) :=
    (hlen.and hent).and
      (primrecPred_isIntegrableCodePair.comp (Primrec.pair Primrec.fst primrec_tableListToCode))
  exact hpair.decide

private lemma isGroupTableList_of_isBoundedTableList_and_code {n : ℕ} {L : List ℕ}
    (hbdd : isBoundedTableList n L) (hc : isGroupCode n (tableListToCode n L)) :
    IsGroupTableList n L := by
  refine ⟨hc.1, hbdd.1, hbdd.2, ?_, ?_, ?_⟩
  · intro i hi
    have h0 := hc.2.2.1 i hi
    rwa [codeMul_tableListToCode hc.1 hbdd.2 hc.1 hi,
      codeMul_tableListToCode hc.1 hbdd.2 hi hc.1] at h0
  · intro i hi j hj k hk
    have hassoc := hc.2.2.2.1 i hi j hj k hk
    have hij_lt := hbdd.2 i hi j hj
    have hjk_lt := hbdd.2 j hj k hk
    rwa [codeMul_tableListToCode hc.1 hbdd.2 hi hj,
      codeMul_tableListToCode hc.1 hbdd.2 hij_lt hk,
      codeMul_tableListToCode hc.1 hbdd.2 hj hk,
      codeMul_tableListToCode hc.1 hbdd.2 hi hjk_lt] at hassoc
  · intro i hi
    obtain ⟨j, hj, h1, h2⟩ := hc.2.2.2.2 i hi
    refine ⟨j, hj, ?_, ?_⟩
    · rwa [codeMul_tableListToCode hc.1 hbdd.2 hj hi] at h1
    · rwa [codeMul_tableListToCode hc.1 hbdd.2 hi hj] at h2

private lemma tableDecider_eq_true_iff (p : ℕ × List ℕ) :
    tableDecider p = true ↔ IsIntegrableGroupTable p := by
  rw [tableDecider, decide_eq_true_iff]
  constructor
  · rintro ⟨hbdd, hpair⟩
    have hL := isGroupTableList_of_isBoundedTableList_and_code hbdd hpair.1
    rw [isIntegrableGroupTable_iff_tableFin hL, isIntegrable_tableList_iff_code hL]
    exact isIntegrableCodePair_sound (isGroupCode_tableListToCode hL) hpair
  · intro htab
    have hL : IsGroupTableList p.1 p.2 := htab.1
    have hbdd : isBoundedTableList p.1 p.2 := ⟨hL.2.1, hL.2.2.1⟩
    rw [isIntegrableGroupTable_iff_tableFin hL, isIntegrable_tableList_iff_code hL] at htab
    exact ⟨hbdd, isIntegrableCodePair_complete (isGroupCode_tableListToCode hL) htab⟩

/-- **Main Corollary (`02.tex:108–115`, primitive-recursive table predicate)**:
integrability of finite group Cayley tables `(n, L) : ℕ × List ℕ` is a primitive recursive
predicate. -/
theorem primrecPred_isIntegrableGroupTable : PrimrecPred IsIntegrableGroupTable :=
  (primrecPred_eq_of primrec_tableDecider (Primrec.const true)).of_eq tableDecider_eq_true_iff

/-- **Main Corollary (`02.tex:108–115`, computable table predicate)**:
integrability of finite group Cayley tables `(n, L) : ℕ × List ℕ` is computable. -/
theorem computablePred_isIntegrableGroupTable : ComputablePred IsIntegrableGroupTable :=
  primrecPred_isIntegrableGroupTable.computablePred

/-- **Main Corollary (`02.tex:108–115`, primitive-recursive code predicate)**:
integrability of natural-number codes of finite group Cayley tables is a primitive recursive
predicate. -/
theorem primrecPred_isIntegrableGroupCode : PrimrecPred IsIntegrableGroupCode := by
  let f : ℕ → Bool := fun c ↦
    Option.casesOn (Encodable.decode (α := ℕ × List ℕ) c) false tableDecider
  have hf : Primrec f :=
    Primrec.option_casesOn Primrec.decode (Primrec.const false)
      (primrec_tableDecider.comp Primrec.snd).to₂
  refine (primrecPred_eq_of hf (Primrec.const true)).of_eq fun c ↦ ?_
  dsimp only [f, IsIntegrableGroupCode]
  cases hdec : Encodable.decode (α := ℕ × List ℕ) c with
  | none => simp
  | some p => simp [tableDecider_eq_true_iff]

/-- **Main Corollary (`02.tex:108–115`, computable code predicate)**:
integrability of natural-number codes of finite group Cayley tables is computable. -/
theorem computablePred_isIntegrableGroupCode : ComputablePred IsIntegrableGroupCode :=
  primrecPred_isIntegrableGroupCode.computablePred

private lemma decide_tableListOfEquiv_eq {G : Type u} [Group G] [Fintype G]
    (e : G ≃ Fin (Fintype.card G)) :
    tableDecider (Fintype.card G, tableListOfEquiv (Fintype.card G) Fintype.card_pos e) = true ↔
      IsIntegrable G := by
  have hn : 0 < Fintype.card G := Fintype.card_pos
  let L := tableListOfEquiv (Fintype.card G) hn e
  have hL : IsGroupTableList (Fintype.card G) L :=
    isGroupTableList_tableListOfEquiv (Fintype.card G) hn e
  let e₀ := normEquiv (Fintype.card G) hn e
  have hmul : ∀ x y : G,
      (e₀ (x * y)).1 = L.getD ((e₀ x).1 * Fintype.card G + (e₀ y).1) 0 :=
    getD_tableListOfEquiv_normEquiv (Fintype.card G) hn e
  rw [tableDecider_eq_true_iff, isIntegrableGroupTable_iff_tableFin hL]
  exact (@isIntegrable_congr _ _ _ (groupOfTableList hL) (mulEquivOfTableRel hL e₀ hmul)).symm

/-- **Main Corollary (`02.tex:113–115`, constructive decidability)**:
for every finite group `G`, `Papers.arxiv_2602_18829.IsIntegrable G` admits a constructive
`Decidable` decision procedure. -/
def decidableIsIntegrable (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    Decidable (IsIntegrable G) :=
  Trunc.lift
    (fun e : G ≃ Fin (Fintype.card G) ↦
      decidable_of_bool
        (tableDecider (Fintype.card G, tableListOfEquiv (Fintype.card G) Fintype.card_pos e))
        (decide_tableListOfEquiv_eq e))
    (fun _ _ ↦ Subsingleton.elim _ _)
    (Fintype.truncEquivFin G)

/-! ### 3. Positive and Non-Abelian Negative Decision Witnesses -/

/-- Positive Cayley-table witness: `(2, [0, 1, 1, 0])` is a valid integrable group Cayley table
(encoding $C_2$, with integral $M_{2^3} \cong D_4$ / $Q_8$). -/
theorem isIntegrableGroupTable_two : IsIntegrableGroupTable (2, [0, 1, 1, 0]) := by
  have hL : IsGroupTableList 2 [0, 1, 1, 0] := by decide
  let e : Multiplicative (ZMod 2) ≃ Fin 2 :=
    { toFun := fun x ↦ ⟨(Multiplicative.toAdd x).val, (Multiplicative.toAdd x).val_lt⟩
      invFun := fun i ↦ Multiplicative.ofAdd (i.1 : ZMod 2)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        simp
      right_inv := fun i ↦ Fin.ext <| by
        change ((i.1 : ZMod 2)).val = i.1
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.2] }
  have hmul : ∀ x y : Multiplicative (ZMod 2),
      (e (x * y)).1 = ([0, 1, 1, 0] : List ℕ).getD ((e x).1 * 2 + (e y).1) 0 := by
    decide
  have hint : IsIntegrable (Multiplicative (ZMod 2)) :=
    IsIntegralOf.isIntegrable (H := ModularMaximalCyclicGroup 2 0)
      (modularMaximalCyclicGroup_commutator_mulEquiv_zmod_two (n := 3) (by decide))
  exact ⟨hL, Multiplicative (ZMod 2), inferInstance, e, hmul, hint⟩

/-- Non-abelian negative witness: the symmetric group $S_3 \simeq \mathrm{Perm}(\mathrm{Fin}\ 3)$
is finite, non-abelian, and not integrable. -/
theorem not_isIntegrable_perm_fin_three : ¬ IsIntegrable (Equiv.Perm (Fin 3)) := by
  rintro ⟨H, _instH, ⟨e⟩⟩
  let S3 := Equiv.Perm (Fin 3)
  let K := Subgroup.centralizer (_root_.commutator H : Set H)
  have hZ : Subgroup.center S3 = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    have hdec : ∀ x : S3, (∀ y : S3, y * x = x * y) → x = 1 := by decide
    exact Subgroup.mem_bot.mpr (hdec σ (Subgroup.mem_center_iff.mp hσ))
  have eComm : _root_.commutator (H ⧸ K) ≃* S3 :=
    (commutatorQuotientCentralizerCommutatorMulEquivOfIso e).trans
      ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot)
  let conjHom : H →* MulAut (_root_.commutator H) := MulAut.conjNormal
  have hker : conjHom.ker = K := by
    ext h
    simp only [MonoidHom.mem_ker, DFunLike.ext_iff, MulAut.one_apply, MulAut.conjNormal_apply,
      Subtype.ext_iff, Subtype.forall, Subgroup.mem_centralizer_iff, SetLike.mem_coe, K, conjHom]
    refine ⟨fun hc c hcm ↦ ?_, fun hc c hcm ↦ ?_⟩
    · calc c * h = (h * c * h⁻¹) * h := by rw [hc c hcm]
        _ = h * c := inv_mul_cancel_right _ _
    · rw [← hc c hcm, mul_inv_cancel_right]
  let eAut : MulAut (_root_.commutator H) ≃* MulAut S3 :=
    { toFun := fun φ ↦ (e.symm.trans φ).trans e
      invFun := fun ψ ↦ (e.trans ψ).trans e.symm
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext g; simp
      map_mul' := fun _ _ ↦ by ext g; simp }
  let Inv3 := { σ : S3 // σ ≠ 1 ∧ σ * σ = 1 }
  let restrictInv : MulAut S3 →* Equiv.Perm Inv3 :=
    { toFun := fun φ ↦
        { toFun := fun x ↦ ⟨φ x.1, fun h1 ↦ x.2.1 (φ.injective (h1.trans (map_one φ).symm)),
            by rw [← map_mul, x.2.2, map_one]⟩
          invFun := fun x ↦ ⟨φ.symm x.1,
            fun h1 ↦ x.2.1 (φ.symm.injective (h1.trans (map_one φ.symm).symm)),
            by rw [← map_mul, x.2.2, map_one]⟩
          left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x.1) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun _ _ ↦ by ext ⟨x, _⟩; rfl }
  have hres_inj : Function.Injective restrictInv := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro φ hφ
    have hfix : Subgroup.closure {σ : S3 | σ.IsSwap} ≤ MonoidHom.eqLocus φ (MonoidHom.id S3) := by
      rw [Subgroup.closure_le]
      rintro σ ⟨a, b, hab, rfl⟩
      have hne : Equiv.swap a b ≠ 1 :=
        fun h ↦ hab ((Equiv.congr_fun h a).symm.trans (Equiv.swap_apply_left a b))
      have hinv : Equiv.swap a b ≠ 1 ∧ Equiv.swap a b * Equiv.swap a b = 1 :=
        ⟨hne, Equiv.swap_mul_self a b⟩
      have heq := DFunLike.congr_fun hφ ⟨Equiv.swap a b, hinv⟩
      exact congrArg Subtype.val heq
    rw [Equiv.Perm.closure_isSwap, top_le_iff] at hfix
    exact Subgroup.mem_bot.mpr (MulEquiv.ext fun x ↦ by
      have hx : x ∈ MonoidHom.eqLocus φ (MonoidHom.id S3) := hfix ▸ Subgroup.mem_top x
      exact hx)
  let emb : H ⧸ K → Equiv.Perm Inv3 :=
    fun q ↦ restrictInv (eAut (conjHom.range.subtype
      (((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivRange conjHom)) q)))
  have hemb_inj : Function.Injective emb :=
    hres_inj.comp (eAut.injective.comp (Subtype.coe_injective.comp
      (((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivRange conjHom)).injective)))
  have hfinHK : Finite (H ⧸ K) := Finite.of_injective emb hemb_inj
  have hInv3_card : Nat.card Inv3 = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hcard_le : Nat.card (H ⧸ K) ≤ 6 := by
    calc Nat.card (H ⧸ K) ≤ Nat.card (Equiv.Perm Inv3) := Nat.card_le_card_of_injective _ hemb_inj
      _ = (Nat.card Inv3).factorial := Nat.card_perm
      _ = 6 := by rw [hInv3_card]; decide
  have hcard_comm : Nat.card (_root_.commutator (H ⧸ K)) = 6 := by
    rw [Nat.card_congr eComm.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcard_ge : 6 ≤ Nat.card (H ⧸ K) := by
    simpa only [hcard_comm] using
      Nat.card_le_card_of_injective (_root_.commutator (H ⧸ K)).subtype Subtype.coe_injective
  have hcomm_top : _root_.commutator (H ⧸ K) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (hcard_comm.trans (le_antisymm hcard_ge hcard_le))
  let eHK : H ⧸ K ≃* S3 := (Subgroup.topEquiv.symm.trans
    (MulEquiv.subgroupCongr hcomm_top.symm)).trans eComm
  have hS3_top : _root_.commutator S3 = ⊤ := by
    rw [← _root_.map_commutator_of_surjective (f := (eHK : H ⧸ K →* S3)) eHK.surjective,
      hcomm_top, Subgroup.map_top_of_surjective _ eHK.surjective]
  have hswap_mem : Equiv.swap (0 : Fin 3) 1 ∈ _root_.commutator S3 :=
    hS3_top ▸ Subgroup.mem_top _
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 := by
    have hle : _root_.commutator S3 ≤ Equiv.Perm.sign.ker := by
      rw [_root_.commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    exact MonoidHom.mem_ker.mp (hle hswap_mem)
  have hneg : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
  rw [hsign] at hneg
  exact absurd hneg (by decide)

/-- Combined concrete Cayley-table negative witness: there exist `n`, `L` satisfying
`Papers.arxiv_2602_18829.IsGroupTableList n L` with
`¬ Papers.arxiv_2602_18829.IsIntegrableGroupTable (n, L)`. -/
theorem exists_finite_not_isIntegrable_and_table :
    ∃ (n : ℕ) (L : List ℕ), IsGroupTableList n L ∧ ¬ IsIntegrableGroupTable (n, L) := by
  obtain ⟨n, L, hL, -, hiff⟩ := exists_tableList_mulEquiv_and_isIntegrable_iff (Equiv.Perm (Fin 3))
  exact ⟨n, L, hL, fun htab ↦ not_isIntegrable_perm_fin_three (hiff.mpr htab)⟩

end Papers.arxiv_2602_18829
