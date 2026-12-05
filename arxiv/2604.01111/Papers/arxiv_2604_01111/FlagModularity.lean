module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Further results on modularity in evolution algebras", arXiv:2604.01111,
   https://arxiv.org/abs/2604.01111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01111.Defs
public import PaperLib.Algebra.EvolutionAlgebra.NaturalVector
import PaperLib.Algebra.EvolutionAlgebra.Complete
import PaperLib.Algebra.EvolutionAlgebra.NilpotentComplete
import PaperLib.Algebra.EvolutionAlgebra.NilpotentPath
import PaperLib.Algebra.EvolutionAlgebra.NilpotentStructure
import PaperLib.Algebra.NonAssoc.Series
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.JordanHolder
import Mathlib.Order.RelSeries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flag Modularity and Completeness Implying Modularity

Formalization of the Jordan–Hölder subalgebra-flag characterization of modularity and Section 3
of *Further results on modularity in evolution algebras* (`arXiv:2604.01111`):

1. **Modularity vs. quasi-ideals under a complete flag (`rem:flag`, `prop:equiv_mod_qi`)**:
   - `isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag`: directly via the
     Jordan–Hölder theorem (`CompositionSeries.jordan_holder`) and the diamond isomorphism
     (`infIccOrderIsoIccSup`), a finite-dimensional algebra admitting a complete flag of
     subalgebras has a modular subalgebra lattice if and only if every subalgebra is a
     quasi-ideal.
   - `isModularLattice_iff_forall_isQuasiIdeal_of_isSolvable`: specialization to finite-dimensional
     solvable algebras via `hasCompleteSubalgebraFlag_of_isSolvable`.
2. **Completeness implies modularity (`prop:comp_imp_mod`)**:
   - `isTwoSidedIdealSubmodule_of_isComplete` & `isModularLattice_of_isComplete`: over any field,
     every subalgebra of a complete evolution algebra is a two-sided ideal, whence the subalgebra
     lattice is modular.
   - `hasCompleteSubalgebraFlag_of_isComplete` & `isModularLattice_of_isComplete_complex`: the
     paper's proof via `exists_iso_complete_classification` showing that each of the four complete
     evolution algebra families over an algebraically closed field (and in particular over `ℂ`)
     admits a complete flag of subalgebras, hence is modular.
3. **Solvable modular non-complete example**:
   - `example32Matrix`, `Example32Alg`, `isSolvable_example32Alg`, full classification of nonzero
     proper subalgebras (`example32Alg_subalgebras_classification`),
     `isModularLattice_example32Alg`, `not_isNaturalVector_example32Alg`, and
     `not_isComplete_example32Alg`.

## Main declarations

- `isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag`
- `isModularLattice_iff_forall_isQuasiIdeal_of_isSolvable`
- `isTwoSidedIdealSubmodule_of_isComplete`, `isModularLattice_of_isComplete`
- `hasCompleteSubalgebraFlag_of_isComplete`, `isModularLattice_of_isComplete_complex`
- `example32Matrix`, `Example32Alg`, `isSolvable_example32Alg`
- `example32Alg_subalgebras_classification`, `isModularLattice_example32Alg`
- `not_isNaturalVector_example32Alg`, `not_isComplete_example32Alg`

## Source correspondence

- `modularity_evolution.tex` (`arXiv:2604.01111`):
  - Section 2 (`\label{prop:equiv_mod_qi}`, `\label{rem:flag}`, lines 212–226):
    `isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag`,
    `isModularLattice_iff_forall_isQuasiIdeal_of_isSolvable`.
  - Section 3 (`\label{sec:3}`, `\label{prop:comp_imp_mod}`, lines 229–245):
    `isTwoSidedIdealSubmodule_of_isComplete`, `isModularLattice_of_isComplete`,
    `hasCompleteSubalgebraFlag_of_isComplete`, `isModularLattice_of_isComplete_complex`,
    `example32Matrix`, `Example32Alg`, `isSolvable_example32Alg`,
    `example32Alg_subalgebras_classification`, `isModularLattice_example32Alg`,
    `not_isNaturalVector_example32Alg`, `not_isComplete_example32Alg`.
-/

namespace Papers.arxiv_2604_01111

open EvolutionAlgebra NonAssocAlgebra

public section

/-! ### 1. Jordan–Hölder equivalence between modularity and quasi-ideals -/

section FlagModularity

variable {K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]

omit [IsScalarTower K E E] [SMulCommClass K E E] in
private lemma wellFoundedLT_nonUnitalSubalgebra [FiniteDimensional K E] :
    WellFoundedLT (NonUnitalSubalgebra K E) := by
  refine StrictMono.wellFoundedLT
    (f := fun S : NonUnitalSubalgebra K E ↦ Module.finrank K S.toSubmodule) fun S T hST ↦ ?_
  have hlt : S.toSubmodule < T.toSubmodule :=
    NonUnitalSubalgebra.toSubmodule'.lt_iff_lt.mpr hST
  exact Submodule.finrank_lt_finrank_of_lt hlt

omit [IsScalarTower K E E] [SMulCommClass K E E] in
private lemma wellFoundedGT_nonUnitalSubalgebra [FiniteDimensional K E] :
    WellFoundedGT (NonUnitalSubalgebra K E) := by
  have wf : WellFounded (fun S T : NonUnitalSubalgebra K E ↦ T < S) := by
    refine Subrelation.wf (r := InvImage (· < ·)
      (fun S : NonUnitalSubalgebra K E ↦ Module.finrank K E - Module.finrank K S.toSubmodule))
      (fun {T S} hST ↦ ?_) (InvImage.wf _ wellFounded_lt)
    have hlt_sub : S.toSubmodule < T.toSubmodule :=
      NonUnitalSubalgebra.toSubmodule'.lt_iff_lt.mpr hST
    have hlt_dim : Module.finrank K S.toSubmodule < Module.finrank K T.toSubmodule :=
      Submodule.finrank_lt_finrank_of_lt hlt_sub
    have hle_top : Module.finrank K T.toSubmodule ≤ Module.finrank K E :=
      Submodule.finrank_le T.toSubmodule
    change Module.finrank K E - Module.finrank K T.toSubmodule <
      Module.finrank K E - Module.finrank K S.toSubmodule
    omega
  exact ⟨wf.apply⟩

private lemma finrank_subalgebra_bot :
    Module.finrank K (⊥ : NonUnitalSubalgebra K E).toSubmodule = 0 := by
  have hbot : (⊥ : NonUnitalSubalgebra K E).toSubmodule = (⊥ : Submodule K E) :=
    NonUnitalAlgebra.toSubmodule_bot
  rw [hbot, finrank_bot]

private lemma finrank_subalgebra_top :
    Module.finrank K (⊤ : NonUnitalSubalgebra K E).toSubmodule = Module.finrank K E := by
  rw [NonUnitalAlgebra.top_toSubmodule, finrank_top]

private lemma covBy_relSeries_length_eq_finrank [FiniteDimensional K E]
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (hflag : HasCompleteSubalgebraFlag K E)
    (t : RelSeries {(A, B) : NonUnitalSubalgebra K E × NonUnitalSubalgebra K E | A ⋖ B})
    (hhead : t.head = ⊥) (htop : t.last = ⊤) :
    t.length = Module.finrank K E := by
  let _ : IsModularLattice (NonUnitalSubalgebra K E) := hmod
  let _ : IsWeakLowerModularLattice (NonUnitalSubalgebra K E) :=
    IsLowerModularLattice.to_isWeakLowerModularLattice
  let _ : JordanHolderLattice (NonUnitalSubalgebra K E) := inferInstance
  obtain ⟨f, hf_mono, hf_dim⟩ := ((hasCompleteSubalgebraFlag_iff K E).mp hflag).2
  let s_flag : CompositionSeries (NonUnitalSubalgebra K E) :=
    { length := Module.finrank K E
      toFun := f
      step := fun i ↦ by
        change f (Fin.castSucc i) ⋖ f i.succ
        refine ⟨hf_mono (Fin.castSucc_lt_succ (i := i)), fun C hC1 hC2 ↦ ?_⟩
        have hlt1 : Module.finrank K (f (Fin.castSucc i)).toSubmodule <
            Module.finrank K C.toSubmodule :=
          Submodule.finrank_lt_finrank_of_lt (NonUnitalSubalgebra.toSubmodule'.lt_iff_lt.mpr hC1)
        have hlt2 : Module.finrank K C.toSubmodule <
            Module.finrank K (f i.succ).toSubmodule :=
          Submodule.finrank_lt_finrank_of_lt (NonUnitalSubalgebra.toSubmodule'.lt_iff_lt.mpr hC2)
        have h1 := hf_dim (Fin.castSucc i)
        have h2 := hf_dim i.succ
        rw [h1] at hlt1
        rw [h2] at hlt2
        simp only [Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2
        omega }
  have hflag_head : s_flag.head = ⊥ := by
    apply NonUnitalSubalgebra.toSubmodule_injective
    have h0 : Module.finrank K (s_flag.head).toSubmodule = 0 := by
      change Module.finrank K (f 0).toSubmodule = 0
      exact hf_dim 0
    have hsub : (s_flag.head).toSubmodule = (⊥ : Submodule K E) :=
      Submodule.finrank_eq_zero.mp h0
    exact hsub.trans NonUnitalAlgebra.toSubmodule_bot.symm
  have hflag_last : s_flag.last = ⊤ := by
    apply NonUnitalSubalgebra.toSubmodule_injective
    have hn : Module.finrank K (s_flag.last).toSubmodule = Module.finrank K E := by
      change Module.finrank K (f (Fin.last (Module.finrank K E))).toSubmodule = Module.finrank K E
      exact hf_dim (Fin.last (Module.finrank K E))
    have hsub : (s_flag.last).toSubmodule = (⊤ : Submodule K E) :=
      Submodule.eq_top_of_finrank_eq (by rw [hn])
    exact hsub.trans NonUnitalAlgebra.top_toSubmodule.symm
  let t_cs : CompositionSeries (NonUnitalSubalgebra K E) := t
  have heq : CompositionSeries.Equivalent t_cs s_flag :=
    CompositionSeries.jordan_holder t_cs s_flag (hhead.trans hflag_head.symm)
      (htop.trans hflag_last.symm)
  exact heq.length_eq

private lemma finrank_succ_of_covBy [FiniteDimensional K E]
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (hflag : HasCompleteSubalgebraFlag K E)
    {A B : NonUnitalSubalgebra K E} (hAB : A ⋖ B) :
    Module.finrank K B.toSubmodule = Module.finrank K A.toSubmodule + 1 := by
  let _ : WellFoundedLT (NonUnitalSubalgebra K E) := wellFoundedLT_nonUnitalSubalgebra
  let _ : WellFoundedGT (NonUnitalSubalgebra K E) := wellFoundedGT_nonUnitalSubalgebra
  let s : LTSeries (NonUnitalSubalgebra K E) :=
    { length := 1
      toFun := ![A, B]
      step := fun i ↦ by
        fin_cases i
        exact hAB.lt }
  obtain ⟨t, emb, hcomp, hhead, hlast⟩ :=
    LTSeries.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot s
  have hlen : t.length = Module.finrank K E :=
    covBy_relSeries_length_eq_finrank hmod hflag t hhead hlast
  have hstep_pos : ∀ k : Fin t.length,
      1 ≤ Module.finrank K (t k.succ).toSubmodule -
        Module.finrank K (t (Fin.castSucc k)).toSubmodule := by
    intro k
    have hlt : Module.finrank K (t (Fin.castSucc k)).toSubmodule <
        Module.finrank K (t k.succ).toSubmodule :=
      Submodule.finrank_lt_finrank_of_lt
        (NonUnitalSubalgebra.toSubmodule'.lt_iff_lt.mpr (t.step k).lt)
    omega
  have hstep_le : ∀ k : Fin t.length,
      Module.finrank K (t (Fin.castSucc k)).toSubmodule ≤
        Module.finrank K (t k.succ).toSubmodule := by
    intro k
    exact Submodule.finrank_mono (NonUnitalSubalgebra.toSubmodule'.monotone (t.step k).le)
  have ht_tele : ∀ m : ℕ, (hm : m ≤ t.length) →
      Module.finrank K (t ⟨m, Nat.lt_succ_of_le hm⟩).toSubmodule =
        Module.finrank K (t 0).toSubmodule +
          ∑ k ∈ Finset.univ.filter (fun k : Fin t.length ↦ k.val < m),
            (Module.finrank K (t k.succ).toSubmodule -
              Module.finrank K (t (Fin.castSucc k)).toSubmodule) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le t.length)⟩ : Fin (t.length + 1)) = 0 := rfl
      have hfilt0 : Finset.univ.filter (fun k : Fin t.length ↦ k.val < 0) = ∅ := by
        ext k; simp
      rw [h0, hfilt0, Finset.sum_empty, add_zero]
    | succ m ih =>
      intro hm
      have ih_m := ih (Nat.le_of_lt hm)
      let km : Fin t.length := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun k : Fin t.length ↦ k.val < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin t.length ↦ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, km, Fin.ext_iff]
        omega
      have hkm_nmem : km ∉ Finset.univ.filter (fun k : Fin t.length ↦ k.val < m) := by
        simp [km]
      rw [hfilt, Finset.sum_insert hkm_nmem]
      have hle_m := hstep_le km
      have hEq1 : t ⟨m + 1, Nat.lt_succ_of_le hm⟩ = t km.succ := rfl
      have hEq0 : t ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩ = t (Fin.castSucc km) := rfl
      rw [hEq1]
      rw [hEq0] at ih_m
      omega
  have htotal : Module.finrank K E =
      ∑ k : Fin t.length,
        (Module.finrank K (t k.succ).toSubmodule -
          Module.finrank K (t (Fin.castSucc k)).toSubmodule) := by
    have ht_end := ht_tele t.length le_rfl
    have hlast_idx : (⟨t.length, Nat.lt_succ_self t.length⟩ : Fin (t.length + 1)) =
        Fin.last t.length := rfl
    have h0_eq : t 0 = ⊥ := hhead
    have hlast_eq : t (Fin.last t.length) = ⊤ := hlast
    rw [hlast_idx, hlast_eq, h0_eq, finrank_subalgebra_top, finrank_subalgebra_bot, zero_add]
      at ht_end
    have hfilt_univ :
        Finset.univ.filter (fun k : Fin t.length ↦ k.val < t.length) = Finset.univ := by
      ext k
      simp
    rwa [hfilt_univ] at ht_end
  have hstep_one : ∀ k : Fin t.length,
      Module.finrank K (t k.succ).toSubmodule =
        Module.finrank K (t (Fin.castSucc k)).toSubmodule + 1 := by
    intro k
    have hsum_split := Finset.add_sum_erase Finset.univ
      (fun j : Fin t.length ↦
        Module.finrank K (t j.succ).toSubmodule -
          Module.finrank K (t (Fin.castSucc j)).toSubmodule)
      (Finset.mem_univ k)
    have hrest_ge : (Finset.univ.erase k).card ≤
        ∑ j ∈ Finset.univ.erase k,
          (Module.finrank K (t j.succ).toSubmodule -
            Module.finrank K (t (Fin.castSucc j)).toSubmodule) := by
      calc (Finset.univ.erase k).card
          = ∑ _j ∈ Finset.univ.erase k, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hstep_pos j
    have hcard_erase : (Finset.univ.erase k).card + 1 = t.length := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      have hk_pos : 1 ≤ t.length := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      omega
    have hk_pos := hstep_pos k
    have hle_k := hstep_le k
    omega
  have ht_mon : StrictMono t := fun i j hij ↦
    RelSeries.rel_of_lt (r := {p : NonUnitalSubalgebra K E × NonUnitalSubalgebra K E | p.1 < p.2})
      (t.ofLE fun p hp ↦ CovBy.lt hp) hij
  have hemb0 : t (emb 0) = A := congrFun hcomp 0
  have hemb1 : t (emb 1) = B := congrFun hcomp 1
  have hemb_lt : emb 0 < emb 1 := by
    by_contra hge
    have hle := not_lt.mp hge
    have hBA : B ≤ A := by
      rw [← hemb0, ← hemb1]
      exact ht_mon.monotone hle
    exact not_lt_of_ge hBA hAB.lt
  obtain ⟨k, hk0, hk1⟩ : ∃ k : Fin t.length,
      emb 0 = Fin.castSucc k ∧ emb 1 = k.succ := by
    by_cases hsucc : (emb 0).val + 1 = (emb 1).val
    · refine ⟨⟨(emb 0).val, by omega⟩, Fin.ext rfl, Fin.ext hsucc.symm⟩
    · exfalso
      have hmid_lt1 : (emb 0).val < (emb 0).val + 1 := Nat.lt_succ_self _
      have hmid_lt2 : (emb 0).val + 1 < (emb 1).val := by
        have h01 : (emb 0).val < (emb 1).val := Fin.lt_def.mp hemb_lt
        omega
      let mid : Fin (t.length + 1) := ⟨(emb 0).val + 1, by omega⟩
      have h1 : A < t mid := by rw [← hemb0]; exact ht_mon (Fin.mk_lt_mk.mpr hmid_lt1)
      have h2 : t mid < B := by rw [← hemb1]; exact ht_mon (Fin.mk_lt_mk.mpr hmid_lt2)
      exact hAB.2 h1 h2
  rw [← hemb1, ← hemb0, hk0, hk1]
  exact hstep_one k

private lemma exists_covBy_chain_finrank_diff [FiniteDimensional K E]
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (hflag : HasCompleteSubalgebraFlag K E)
    {X Y : NonUnitalSubalgebra K E} (hXY : X ≤ Y) :
    ∃ t : RelSeries {(A, B) : NonUnitalSubalgebra K E × NonUnitalSubalgebra K E | A ⋖ B},
      t.head = X ∧ t.last = Y ∧
      Module.finrank K Y.toSubmodule = Module.finrank K X.toSubmodule + t.length := by
  let _ : WellFoundedLT (NonUnitalSubalgebra K E) := wellFoundedLT_nonUnitalSubalgebra
  let _ : WellFoundedGT (NonUnitalSubalgebra K E) := wellFoundedGT_nonUnitalSubalgebra
  obtain ⟨t, ht_head, m, ht_last, ht_cov⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le hXY
  let t' : RelSeries {(A, B) : NonUnitalSubalgebra K E × NonUnitalSubalgebra K E | A ⋖ B} :=
    { length := m
      toFun := fun i ↦ t i
      step := fun i ↦ ht_cov i i.isLt }
  have hdim_tele : ∀ k : ℕ, (hk : k ≤ m) →
      Module.finrank K (t' ⟨k, Nat.lt_succ_of_le hk⟩).toSubmodule =
        Module.finrank K X.toSubmodule + k := by
    intro k
    induction k with
    | zero =>
      intro _
      change Module.finrank K (t 0).toSubmodule = Module.finrank K X.toSubmodule + 0
      rw [ht_head, add_zero]
    | succ k ih =>
      intro hk
      have ih_k := ih (Nat.le_of_lt hk)
      have hcov : t' (Fin.castSucc ⟨k, hk⟩) ⋖ t' (⟨k, hk⟩ : Fin m).succ :=
        t'.step ⟨k, hk⟩
      have hsucc := finrank_succ_of_covBy hmod hflag hcov
      change Module.finrank K (t' ⟨k + 1, Nat.lt_succ_of_le hk⟩).toSubmodule =
        Module.finrank K X.toSubmodule + (k + 1)
      have hcast : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).succ := rfl
      have hprev : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨k, hk⟩ := rfl
      rw [hcast, hsucc, ← hprev, ih_k, add_assoc]
  refine ⟨t', ht_head, ht_last, ?_⟩
  have hm := hdim_tele m le_rfl
  change Module.finrank K (t m).toSubmodule = Module.finrank K X.toSubmodule + m at hm
  rwa [ht_last] at hm

/-- **Modularity vs. quasi-ideals via complete flags** (Anquela 1994): in a
finite-dimensional algebra `E` admitting a complete flag of subalgebras, the subalgebra lattice
`NonUnitalSubalgebra K E` is modular if and only if every subalgebra of `E` is a quasi-ideal. -/
theorem isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag
    [FiniteDimensional K E] (hflag : HasCompleteSubalgebraFlag K E) :
    IsModularLattice (NonUnitalSubalgebra K E) ↔
      ∀ U : NonUnitalSubalgebra K E, IsQuasiIdeal K E U := by
  refine ⟨fun hmod U ↦ ?_, isModularLattice_of_forall_isQuasiIdeal⟩
  rw [isQuasiIdeal_iff]
  intro V
  let _ : IsModularLattice (NonUnitalSubalgebra K E) := hmod
  obtain ⟨t, hhead, hlast, hdim_left⟩ :=
    exists_covBy_chain_finrank_diff hmod hflag (inf_le_left : U ⊓ V ≤ U)
  let e : Set.Icc (U ⊓ V) U ≃o Set.Icc V (U ⊔ V) := infIccOrderIsoIccSup U V
  have hmem_Icc : ∀ i : Fin (t.length + 1), t i ∈ Set.Icc (U ⊓ V) U := fun i ↦ by
    have hmon : Monotone t := fun a b hab ↦
      (RelSeries.rel_or_eq_of_le
        (r := {p : NonUnitalSubalgebra K E × NonUnitalSubalgebra K E | p.1 ≤ p.2})
        (t.ofLE fun p hp ↦ CovBy.le hp) hab).elim id le_of_eq
    have h1 : U ⊓ V ≤ t i := hhead ▸ hmon (Fin.zero_le i)
    have h2 : t i ≤ U := hlast ▸ hmon (Fin.le_last i)
    exact ⟨h1, h2⟩
  let f : Fin (t.length + 1) → NonUnitalSubalgebra K E := fun i ↦
    (e ⟨t i, hmem_Icc i⟩).1
  have hf_cov : ∀ i : Fin t.length, f (Fin.castSucc i) ⋖ f i.succ := by
    intro i
    have hcov_t : t (Fin.castSucc i) ⋖ t i.succ := t.step i
    have hcov_Icc :
        (⟨t (Fin.castSucc i), hmem_Icc (Fin.castSucc i)⟩ : Set.Icc (U ⊓ V) U) ⋖
          ⟨t i.succ, hmem_Icc i.succ⟩ :=
      ⟨hcov_t.lt, fun c hc1 hc2 ↦ hcov_t.2 hc1 hc2⟩
    have hcov_e : e ⟨t (Fin.castSucc i), hmem_Icc (Fin.castSucc i)⟩ ⋖
        e ⟨t i.succ, hmem_Icc i.succ⟩ :=
      (apply_covBy_apply_iff e).mpr hcov_Icc
    exact ⟨hcov_e.lt, fun C hC1 hC2 ↦
      hcov_e.2
        (c := ⟨C, le_trans (e ⟨t (Fin.castSucc i), hmem_Icc (Fin.castSucc i)⟩).2.1 hC1.le,
          le_trans hC2.le (e ⟨t i.succ, hmem_Icc i.succ⟩).2.2⟩)
        hC1 hC2⟩
  have hdim_f : ∀ k : ℕ, (hk : k ≤ t.length) →
      Module.finrank K (f ⟨k, Nat.lt_succ_of_le hk⟩).toSubmodule =
        Module.finrank K V.toSubmodule + k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hf0 : f ⟨0, Nat.zero_lt_succ t.length⟩ = V := by
        change (t 0 ⊔ V) = V
        have h0 : t 0 = U ⊓ V := hhead
        rw [h0, sup_eq_right]
        exact inf_le_right
      rw [hf0, add_zero]
    | succ k ih =>
      intro hk
      have ih_k := ih (Nat.le_of_lt hk)
      have hsucc := finrank_succ_of_covBy hmod hflag (hf_cov ⟨k, hk⟩)
      have hcast :
          (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (t.length + 1)) = (⟨k, hk⟩ : Fin t.length).succ :=
        rfl
      have hprev : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (t.length + 1)) =
          Fin.castSucc ⟨k, hk⟩ := rfl
      rw [hcast, hsucc, ← hprev, ih_k, add_assoc]
  have hdim_right :
      Module.finrank K (U ⊔ V).toSubmodule =
        Module.finrank K V.toSubmodule + t.length := by
    have hflast : f ⟨t.length, Nat.lt_succ_self t.length⟩ = U ⊔ V := by
      change t (Fin.last t.length) ⊔ V = U ⊔ V
      have hlast' : t (Fin.last t.length) = U := hlast
      rw [hlast']
    rw [← hflast]
    exact hdim_f t.length le_rfl
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule V.toSubmodule
  have hinf_eq : (U ⊓ V).toSubmodule = U.toSubmodule ⊓ V.toSubmodule := rfl
  rw [← hinf_eq] at hgrass
  have hdim_sub : Module.finrank K (U.toSubmodule ⊔ V.toSubmodule : Submodule K E) =
      Module.finrank K (U ⊔ V).toSubmodule := by
    omega
  have hle_sub : U.toSubmodule ⊔ V.toSubmodule ≤ (U ⊔ V).toSubmodule :=
    sup_le (fun x hx ↦ (le_sup_left : U ≤ U ⊔ V) hx) (fun x hx ↦ (le_sup_right : V ≤ U ⊔ V) hx)
  exact (Submodule.eq_of_le_of_finrank_eq hle_sub hdim_sub).symm

/-- **Modularity vs. quasi-ideals for solvable algebras** (Anquela 1994): in a
finite-dimensional solvable algebra `E`, the subalgebra lattice is modular if and only if every
subalgebra of `E` is a quasi-ideal. -/
theorem isModularLattice_iff_forall_isQuasiIdeal_of_isSolvable
    [FiniteDimensional K E] (hsolv : IsSolvable K E) :
    IsModularLattice (NonUnitalSubalgebra K E) ↔
      ∀ U : NonUnitalSubalgebra K E, IsQuasiIdeal K E U :=
  isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag
    (hasCompleteSubalgebraFlag_of_isSolvable hsolv)

end FlagModularity

/-! ### 2. Completeness implies modularity -/

section CompletenessAndModularity

variable {K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]

/-- In any complete evolution algebra over a field `K` (Tian 2008), every non-unital subalgebra
`S` is a two-sided ideal of `E`. -/
theorem isTwoSidedIdealSubmodule_of_isComplete (hcomp : IsComplete K E)
    (S : NonUnitalSubalgebra K E) : IsTwoSidedIdealSubmodule K S.toSubmodule := by
  classical
  obtain ⟨U, bS, _, T, b, f, hb, _, hcompat⟩ := hcomp.exists_naturalBasis_extension S
  have hright : IsRightIdealSubmodule K S.toSubmodule := by
    intro x hx y
    let xS : S := ⟨x, hx⟩
    have hx_sum : x = ∑ u ∈ support bS xS, bS.repr xS u • (bS u : E) := by
      have h := congrArg Subtype.val (sum_support_smul_basis bS xS).symm
      rw [Submodule.coe_sum S.toSubmodule] at h
      simpa only [xS, SetLike.val_smul] using h
    have hy_sum : y = ∑ t ∈ support b y, b.repr y t • b t :=
      (sum_support_smul_basis b y).symm
    rw [hx_sum, hy_sum, Finset.sum_mul]
    refine S.sum_mem fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine S.sum_mem fun t _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    refine S.smul_mem _ (S.smul_mem _ ?_)
    by_cases htu : t = f u
    · subst htu
      rw [← hcompat u]
      exact S.mul_mem (bS u).2 (bS u).2
    · rw [hcompat u, (isNaturalBasis_iff b).mp hb (f u) t (Ne.symm htu)]
      exact S.zero_mem
  have hleft : IsLeftIdealSubmodule K S.toSubmodule := by
    intro a x hx
    rw [hb.comm a x]
    exact hright x hx a
  exact ⟨hleft, hright⟩

/-- **Completeness implies modularity**: over any field `K`, if an evolution algebra `E` is
complete, then its subalgebra lattice `NonUnitalSubalgebra K E` is modular. -/
theorem isModularLattice_of_isComplete (hcomp : IsComplete K E) :
    IsModularLattice (NonUnitalSubalgebra K E) :=
  isModularLattice_of_forall_isQuasiIdeal fun U ↦
    isQuasiIdeal_of_isTwoSidedIdealSubmodule (isTwoSidedIdealSubmodule_of_isComplete hcomp U)

omit [IsScalarTower K E E] [SMulCommClass K E E] in
private lemma hasCompleteSubalgebraFlag_congr {F : Type*} [NonUnitalNonAssocRing F] [Module K F]
    (e : E ≃ₙₐ[K] F) (hflag : HasCompleteSubalgebraFlag K E) :
    HasCompleteSubalgebraFlag K F := by
  obtain ⟨hfinE, f, hf_mono, hf_dim⟩ := (hasCompleteSubalgebraFlag_iff K E).mp hflag
  have hfinF : Module.Finite K F :=
    @Module.Finite.equiv K E F _ _ _ _ _ hfinE (NonAssocAlgebra.toLinearEquiv e)
  have hdim_eq : Module.finrank K E = Module.finrank K F :=
    (NonAssocAlgebra.toLinearEquiv e).finrank_eq
  rw [hasCompleteSubalgebraFlag_iff]
  refine ⟨hfinF, fun i ↦ (f (i.cast (congrArg (· + 1) hdim_eq.symm))).map e.toNonUnitalAlgHom,
    fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hcast : (i.cast (congrArg (· + 1) hdim_eq.symm)) <
        (j.cast (congrArg (· + 1) hdim_eq.symm)) := Fin.lt_def.mpr (Fin.lt_def.mp hij)
    have hlt := hf_mono hcast
    refine lt_of_le_of_ne (NonUnitalSubalgebra.map_mono hlt.le) fun heq ↦ hlt.ne ?_
    exact NonUnitalSubalgebra.map_injective e.injective heq
  · rw [NonUnitalSubalgebra.map_toSubmodule]
    change Module.finrank K
        ((f (i.cast (congrArg (· + 1) hdim_eq.symm))).toSubmodule.map
          (NonAssocAlgebra.toLinearEquiv e).toLinearMap) =
      i.val
    rw [(NonAssocAlgebra.toLinearEquiv e).finrank_map_eq]
    exact hf_dim (i.cast (congrArg (· + 1) hdim_eq.symm))

private lemma hasCompleteSubalgebraFlag_ofMatrix_one :
    HasCompleteSubalgebraFlag K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) := by
  let A₁ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)
  have hfin1 : Module.Finite K A₁ :=
    Module.Finite.of_basis (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))
  have hdim1 : Module.finrank K A₁ = 1 := by
    rw [finrank_ofMatrix, Fintype.card_fin]
  let f : Fin (Module.finrank K A₁ + 1) → NonUnitalSubalgebra K A₁ := fun i ↦
    if _ : i.val = 0 then (⊥ : NonUnitalSubalgebra K A₁) else ⊤
  rw [hasCompleteSubalgebraFlag_iff]
  refine ⟨hfin1, f, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hi_lt : i.val < 2 := by simpa [A₁, hdim1] using i.isLt
    have hj_lt : j.val < 2 := by simpa [A₁, hdim1] using j.isLt
    change i.val < j.val at hij
    have hi0 : i.val = 0 := by omega
    have hj0 : j.val ≠ 0 := by omega
    have hfi : f i = ⊥ := dite_eq_left hi0
    have hfj : f j = ⊤ := dite_eq_right hj0
    rw [hfi, hfj]
    refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have h0 := finrank_subalgebra_bot (K := K) (E := A₁)
    rw [hbot, finrank_subalgebra_top, hdim1] at h0
    omega
  · have hi_lt : i.val < 2 := by simpa [A₁, hdim1] using i.isLt
    by_cases hi0 : i.val = 0
    · have hfi : f i = ⊥ := dite_eq_left hi0
      rw [hfi, finrank_subalgebra_bot, hi0]
    · have hfi : f i = ⊤ := dite_eq_right hi0
      have hi1 : i.val = 1 := by omega
      have hdim1' : Module.finrank K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) = 1 := hdim1
      rw [hfi, finrank_subalgebra_top]
      omega

private lemma hasCompleteSubalgebraFlag_ofMatrix_one_prod
    {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [FiniteDimensional K B]
    (hB : HasCompleteSubalgebraFlag K B) :
    HasCompleteSubalgebraFlag K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × B) := by
  let A₁ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)
  have : FiniteDimensional K A₁ := Module.Finite.of_basis (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))
  have hdim1 : Module.finrank K A₁ = 1 := by rw [finrank_ofMatrix, Fintype.card_fin]
  have hdim_prod : Module.finrank K (A₁ × B) = 1 + Module.finrank K B := by
    rw [Module.finrank_prod, hdim1]
  have hlt_bound : ∀ k : Fin (Module.finrank K (A₁ × B) + 1),
      k.val < 1 + Module.finrank K B + 1 := fun k ↦ by
    rw [← hdim_prod]
    exact k.isLt
  obtain ⟨_, g, hg_mono, hg_dim⟩ := (hasCompleteSubalgebraFlag_iff K B).mp hB
  let f : Fin (Module.finrank K (A₁ × B) + 1) → NonUnitalSubalgebra K (A₁ × B) := fun i ↦
    if hi : i.val = 0 then (⊥ : NonUnitalSubalgebra K A₁).prod (⊥ : NonUnitalSubalgebra K B)
    else (⊤ : NonUnitalSubalgebra K A₁).prod
      (g ⟨i.val - 1, by have := hlt_bound i; omega⟩)
  have hprod_dim : ∀ (U : NonUnitalSubalgebra K A₁) (V : NonUnitalSubalgebra K B),
      Module.finrank K (U.prod V).toSubmodule =
        Module.finrank K U.toSubmodule + Module.finrank K V.toSubmodule := by
    intro U V
    rw [NonUnitalSubalgebra.prod_toSubmodule]
    exact (Submodule.prodEquiv U.toSubmodule V.toSubmodule).finrank_eq.trans Module.finrank_prod
  rw [hasCompleteSubalgebraFlag_iff]
  refine ⟨inferInstance, f, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hi_lt : i.val < 1 + Module.finrank K B + 1 := hlt_bound i
    have hj_lt : j.val < 1 + Module.finrank K B + 1 := hlt_bound j
    change i.val < j.val at hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by omega
      have hfi : f i = (⊥ : NonUnitalSubalgebra K A₁).prod ⊥ := dite_eq_left hi
      have hfj : f j = (⊤ : NonUnitalSubalgebra K A₁).prod (g ⟨j.val - 1, by omega⟩) :=
        dite_eq_right hj
      rw [hfi, hfj]
      refine lt_of_le_of_ne (NonUnitalSubalgebra.prod_mono bot_le bot_le) fun heq ↦ ?_
      have hdim_eq := congrArg (fun S : NonUnitalSubalgebra K (A₁ × B) ↦
        Module.finrank K S.toSubmodule) heq
      rw [hprod_dim, hprod_dim, finrank_subalgebra_bot, finrank_subalgebra_bot,
        finrank_subalgebra_top, hdim1, hg_dim] at hdim_eq
      dsimp only at hdim_eq
      omega
    · have hj : j.val ≠ 0 := by omega
      have hfi : f i = (⊤ : NonUnitalSubalgebra K A₁).prod (g ⟨i.val - 1, by omega⟩) :=
        dite_eq_right hi
      have hfj : f j = (⊤ : NonUnitalSubalgebra K A₁).prod (g ⟨j.val - 1, by omega⟩) :=
        dite_eq_right hj
      rw [hfi, hfj]
      have hlt_g : g ⟨i.val - 1, by omega⟩ < g ⟨j.val - 1, by omega⟩ :=
        hg_mono (Fin.mk_lt_mk.mpr (by omega))
      refine lt_of_le_of_ne (NonUnitalSubalgebra.prod_mono le_rfl hlt_g.le) fun heq ↦ ?_
      have hdim_eq := congrArg (fun S : NonUnitalSubalgebra K (A₁ × B) ↦
        Module.finrank K S.toSubmodule) heq
      rw [hprod_dim, hprod_dim, hg_dim, hg_dim] at hdim_eq
      dsimp only at hdim_eq
      omega
  · have hi_lt : i.val < 1 + Module.finrank K B + 1 := hlt_bound i
    by_cases hi : i.val = 0
    · have hfi : f i = (⊥ : NonUnitalSubalgebra K A₁).prod ⊥ := dite_eq_left hi
      rw [hfi, hprod_dim, finrank_subalgebra_bot, finrank_subalgebra_bot]
      omega
    · have hfi : f i = (⊤ : NonUnitalSubalgebra K A₁).prod (g ⟨i.val - 1, by omega⟩) :=
        dite_eq_right hi
      rw [hfi, hprod_dim, finrank_subalgebra_top, hdim1, hg_dim]
      dsimp only
      omega

/-- **Complete-flag property for complete evolution algebras**: over an algebraically closed field
`K`, every finite-dimensional complete evolution algebra `E` admits a complete flag of subalgebras
(`HasCompleteSubalgebraFlag K E`), proved via `exists_iso_complete_classification`. -/
theorem hasCompleteSubalgebraFlag_of_isComplete [IsAlgClosed K] [FiniteDimensional K E]
    (hcomp : IsComplete K E) : HasCompleteSubalgebraFlag K E := by
  by_cases hn0 : Module.finrank K E = 0
  · refine (hasCompleteSubalgebraFlag_iff K E).mpr ?_
    refine ⟨‹FiniteDimensional K E›, fun _ ↦ ⊥,
      fun i j hij ↦ absurd (by ext; omega : i = j) (ne_of_lt hij), fun i ↦ ?_⟩
    have hi0 : i.val = 0 := by omega
    rw [hi0, finrank_subalgebra_bot]
  · have hn : 1 ≤ Module.finrank K E := Nat.pos_of_ne_zero hn0
    have : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) K), FiniteDimensional K (OfMatrix M) :=
      fun M ↦ Module.Finite.of_basis (stdBasis M)
    rcases exists_iso_complete_classification hcomp hn rfl with
      ⟨_, ⟨iso⟩⟩ | (⟨⟨iso⟩⟩ | ⟨s, ω, _, _, hidx, ⟨iso⟩⟩) | ⟨⟨iso⟩⟩ |
      ⟨s, ω, _, _, hidx, ⟨iso⟩⟩
    · exact hasCompleteSubalgebraFlag_congr iso.symm hasCompleteSubalgebraFlag_ofMatrix_one
    · exact hasCompleteSubalgebraFlag_congr iso.symm
        (hasCompleteSubalgebraFlag_of_isSolvable
          isNilpotent_ofMatrix_zero.isLeftNilpotent.isSolvable)
    · have hnil : IsNilpotent K
          (OfMatrix ω × OfMatrix (0 : Matrix (Fin (Module.finrank K E - s))
            (Fin (Module.finrank K E - s)) K)) :=
        isNilpotent_prod ⟨2 ^ (s - 1) + 1, Nat.le_add_left 1 _, hidx.2.1⟩
          isNilpotent_ofMatrix_zero
      exact hasCompleteSubalgebraFlag_congr iso.symm
        (hasCompleteSubalgebraFlag_of_isSolvable hnil.isLeftNilpotent.isSolvable)
    · exact hasCompleteSubalgebraFlag_congr iso.symm
        (hasCompleteSubalgebraFlag_ofMatrix_one_prod
          (hasCompleteSubalgebraFlag_of_isSolvable
            isNilpotent_ofMatrix_zero.isLeftNilpotent.isSolvable))
    · have hnil : IsNilpotent K
          (OfMatrix ω × OfMatrix (0 : Matrix (Fin (Module.finrank K E - s - 1))
            (Fin (Module.finrank K E - s - 1)) K)) :=
        isNilpotent_prod ⟨2 ^ (s - 1) + 1, Nat.le_add_left 1 _, hidx.2.1⟩
          isNilpotent_ofMatrix_zero
      exact hasCompleteSubalgebraFlag_congr iso.symm
        (hasCompleteSubalgebraFlag_ofMatrix_one_prod
          (hasCompleteSubalgebraFlag_of_isSolvable hnil.isLeftNilpotent.isSolvable))

end CompletenessAndModularity

/-- **Complex completeness-implies-modularity specialization**: every finite-dimensional complete
complex evolution algebra `E` has a modular subalgebra lattice, deduced from
`hasCompleteSubalgebraFlag_of_isComplete` and
`isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag`. -/
theorem isModularLattice_of_isComplete_complex {E : Type*} [NonUnitalNonAssocRing E] [Module ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [FiniteDimensional ℂ E]
    (hcomp : IsComplete ℂ E) : IsModularLattice (NonUnitalSubalgebra ℂ E) := by
  have hflag := hasCompleteSubalgebraFlag_of_isComplete hcomp
  exact (isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag hflag).mpr
    fun U ↦ isQuasiIdeal_of_isTwoSidedIdealSubmodule
      (isTwoSidedIdealSubmodule_of_isComplete hcomp U)

/-! ### 3. Solvable modular non-complete example -/

section Example32

/-- Structure matrix of the 3-dimensional solvable modular non-complete evolution algebra
(Ladra–Páez-Guillán–Pérez-Rodríguez 2025): `e₁² = e₁ + e₂`, `e₂² = -(e₁ + e₂)`, `e₃² = e₂`. -/
def example32Matrix (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => -1
    | 2, 1 => 1
    | _, _ => 0

theorem example32Matrix_def (K : Type*) [Ring K] :
    example32Matrix K = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => -1
      | 2, 1 => 1
      | _, _ => 0 := by
  rfl

@[simp, grind =] theorem example32Matrix_apply {K : Type*} [Ring K] (i j : Fin 3) :
    example32Matrix K i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => -1
      | 2, 1 => 1
      | _, _ => 0 := by
  rfl

/-- The 3-dimensional solvable modular non-complete evolution algebra
(Ladra–Páez-Guillán–Pérez-Rodríguez 2025): `e₁² = e₁ + e₂`, `e₂² = -(e₁ + e₂)`, `e₃² = e₂`. -/
abbrev Example32Alg (K : Type*) [Ring K] : Type _ :=
  OfMatrix (example32Matrix K)

private lemma example32_ext {K : Type*} [Ring K] {x y : Example32Alg K}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma example32Alg_mul_coord {K : Type*} [CommRing K] (u v : Example32Alg K) :
    (u * v) 0 = u 0 * v 0 - u 1 * v 1 ∧
    (u * v) 1 = u 0 * v 0 - u 1 * v 1 + u 2 * v 2 ∧
    (u * v) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example32Matrix_apply]; ring
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example32Matrix_apply]; ring
  · rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example32Matrix_apply]

private lemma example32Alg_stdBasis_mul_self {K : Type*} [CommRing K] :
    let e := stdBasis (example32Matrix K)
    e 0 * e 0 = e 0 + e 1 ∧
    e 1 * e 1 = -(e 0 + e 1) ∧
    e 2 * e 2 = e 1 := by
  intro e
  refine ⟨?_, ?_, ?_⟩
  · apply example32_ext <;> rw [stdBasis_mul_self] <;>
      simp [e, ofMatrix_add_apply, stdBasis_apply]
  · apply example32_ext <;> rw [stdBasis_mul_self] <;>
      simp [e, ofMatrix_neg_apply, ofMatrix_add_apply, stdBasis_apply]
  · apply example32_ext <;> rw [stdBasis_mul_self] <;> simp [e, stdBasis_apply]

private lemma example32Alg_stdBasis_01 {K : Type*} [CommRing K] :
    stdBasis (example32Matrix K) 0 * stdBasis (example32Matrix K) 1 = 0 :=
  isNaturalBasis_stdBasis _ 0 1 (by decide)

private lemma example32Alg_stdBasis_10 {K : Type*} [CommRing K] :
    stdBasis (example32Matrix K) 1 * stdBasis (example32Matrix K) 0 = 0 :=
  isNaturalBasis_stdBasis _ 1 0 (by decide)

private lemma example32Alg_add_mul_add {K : Type*} [CommRing K] :
    (stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1) *
      (stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1) = 0 := by
  have hsq := example32Alg_stdBasis_mul_self (K := K)
  rw [add_mul, mul_add, mul_add, example32Alg_stdBasis_01, example32Alg_stdBasis_10,
    hsq.1, hsq.2.1]
  simp

private lemma example32Alg_sub_mul_sub {K : Type*} [CommRing K] :
    (stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1) *
      (stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1) = 0 := by
  have hsq := example32Alg_stdBasis_mul_self (K := K)
  rw [sub_mul, mul_sub, mul_sub, example32Alg_stdBasis_01, example32Alg_stdBasis_10,
    hsq.1, hsq.2.1]
  simp

/-- `Example32Alg K` is solvable (`(E^{(3)}) = ⊥`). -/
theorem isSolvable_example32Alg (K : Type*) [Field K] :
    IsSolvable K (Example32Alg K) := by
  refine ⟨3, le_bot_iff.mp ?_⟩
  rw [NonAssocAlgebra.derivedSeries_succ, mulSubmodule_le_iff]
  intro x hx y hy
  have hcoord1 :
      ∀ w : Example32Alg K, w ∈ NonAssocAlgebra.derivedSeries K (Example32Alg K) 1 → w 2 = 0 := by
    intro w hw
    rw [NonAssocAlgebra.derivedSeries_one, squareSubmodule_def, mulSubmodule_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨a, _, b, _, rfl⟩ := hz
      exact (example32Alg_mul_coord a b).2.2
    | zero => rfl
    | add _ _ _ _ ha hb => rw [ofMatrix_add_apply, ha, hb, add_zero]
    | smul r _ _ ha => rw [ofMatrix_smul_apply, ha, mul_zero]
  have hcoord2 :
      ∀ w : Example32Alg K, w ∈ NonAssocAlgebra.derivedSeries K (Example32Alg K) 2 →
        w 0 = w 1 ∧ w 2 = 0 := by
    intro w hw
    rw [NonAssocAlgebra.derivedSeries_succ, mulSubmodule_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      have hmul := example32Alg_mul_coord a b
      rw [hcoord1 a ha, hcoord1 b hb, mul_zero, add_zero] at hmul
      exact ⟨hmul.1.trans hmul.2.1.symm, hmul.2.2⟩
    | zero => exact ⟨rfl, rfl⟩
    | add _ _ _ _ ha hb =>
      exact ⟨by rw [ofMatrix_add_apply, ofMatrix_add_apply, ha.1, hb.1],
        by rw [ofMatrix_add_apply, ha.2, hb.2, add_zero]⟩
    | smul r _ _ ha =>
      exact ⟨by rw [ofMatrix_smul_apply, ofMatrix_smul_apply, ha.1],
        by rw [ofMatrix_smul_apply, ha.2, mul_zero]⟩
  obtain ⟨hx01, hx2⟩ := hcoord2 x hx
  obtain ⟨hy01, hy2⟩ := hcoord2 y hy
  have hmul := example32Alg_mul_coord x y
  rw [Submodule.mem_bot]
  apply example32_ext
  · rw [hmul.1, hx01, hy01, sub_self, ofMatrix_zero_apply]
  · rw [hmul.2.1, hx01, hy01, hx2, hy2, mul_zero, add_zero, sub_self, ofMatrix_zero_apply]
  · rw [hmul.2.2, ofMatrix_zero_apply]

private lemma span_add_closed {K : Type*} [Field K] :
    ∀ x y : Example32Alg K,
      x ∈ Submodule.span K {stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1} →
      y ∈ Submodule.span K {stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1} →
      x * y ∈
        Submodule.span K {stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1} := by
  intro x y hx hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_mul_assoc, mul_smul_comm, example32Alg_add_mul_add, smul_zero, smul_zero]
  exact Submodule.zero_mem _

private lemma span_sub_closed {K : Type*} [Field K] :
    ∀ x y : Example32Alg K,
      x ∈ Submodule.span K {stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1} →
      y ∈ Submodule.span K {stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1} →
      x * y ∈
        Submodule.span K {stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1} := by
  intro x y hx hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_mul_assoc, mul_smul_comm, example32Alg_sub_mul_sub, smul_zero, smul_zero]
  exact Submodule.zero_mem _

private lemma span_pair_closed {K : Type*} [Field K] :
    ∀ x y : Example32Alg K,
      x ∈ Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1} →
      y ∈ Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1} →
      x * y ∈
        Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1} := by
  intro x y hx hy
  obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hy
  have hsq := example32Alg_stdBasis_mul_self (K := K)
  have hprod : (a₁ • stdBasis (example32Matrix K) 0 + b₁ • stdBasis (example32Matrix K) 1) *
      (a₂ • stdBasis (example32Matrix K) 0 + b₂ • stdBasis (example32Matrix K) 1) =
      (a₁ * a₂ - b₁ * b₂) • stdBasis (example32Matrix K) 0 +
      (a₁ * a₂ - b₁ * b₂) • stdBasis (example32Matrix K) 1 := by
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, example32Alg_stdBasis_01,
      example32Alg_stdBasis_10, hsq.1, hsq.2.1]
    simp only [smul_zero, add_zero, zero_add, smul_add, smul_neg, smul_smul]
    rw [sub_smul, sub_smul]
    abel
  rw [hprod]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- The nonzero proper subalgebra `span {e₁ + e₂}` of `Example32Alg K`. -/
noncomputable def example32SubalgAdd (K : Type*) [Field K] :
    NonUnitalSubalgebra K (Example32Alg K) :=
  Submodule.toNonUnitalSubalgebra
    (Submodule.span K {stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1})
    span_add_closed

/-- The nonzero proper subalgebra `span {e₁ - e₂}` of `Example32Alg K`. -/
noncomputable def example32SubalgSub (K : Type*) [Field K] :
    NonUnitalSubalgebra K (Example32Alg K) :=
  Submodule.toNonUnitalSubalgebra
    (Submodule.span K {stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1})
    span_sub_closed

/-- The nonzero proper subalgebra `span {e₁, e₂}` of `Example32Alg K`. -/
noncomputable def example32SubalgPair (K : Type*) [Field K] :
    NonUnitalSubalgebra K (Example32Alg K) :=
  Submodule.toNonUnitalSubalgebra
    (Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1})
    span_pair_closed

private lemma eq_lincomb_stdBasis {K : Type*} [Field K] (u : Example32Alg K) :
    u = u 0 • stdBasis (example32Matrix K) 0 + u 1 • stdBasis (example32Matrix K) 1 +
      u 2 • stdBasis (example32Matrix K) 2 := by
  apply example32_ext <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]

private lemma mem_example32SubalgPair_iff {K : Type*} [Field K] (u : Example32Alg K) :
    u ∈ example32SubalgPair K ↔ u 2 = 0 := by
  change u ∈ Submodule.span K
    {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1} ↔ u 2 = 0
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
  · intro hu2
    refine ⟨u 0, u 1, ?_⟩
    apply example32_ext <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hu2]

private lemma example32_mem_top_of_mem_pair_and_z_ne_zero {K : Type*} [Field K]
    {U : NonUnitalSubalgebra K (Example32Alg K)} {v : Example32Alg K} (hvU : v ∈ U) (hv2 : v 2 ≠ 0)
    (he0 : stdBasis (example32Matrix K) 0 ∈ U) (he1 : stdBasis (example32Matrix K) 1 ∈ U) :
    U = ⊤ := by
  have he2 : stdBasis (example32Matrix K) 2 ∈ U := by
    have hdiff : v - (v 0 • stdBasis (example32Matrix K) 0 + v 1 • stdBasis (example32Matrix K) 1) =
        v 2 • stdBasis (example32Matrix K) 2 := by
      apply example32_ext <;>
        simp [ofMatrix_sub_apply, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
    have hmem : v 2 • stdBasis (example32Matrix K) 2 ∈ U := by
      rw [← hdiff]
      exact U.sub_mem hvU (U.add_mem (U.smul_mem _ he0) (U.smul_mem _ he1))
    simpa [inv_smul_smul₀ hv2] using U.smul_mem (v 2)⁻¹ hmem
  rw [NonUnitalAlgebra.eq_top_iff]
  intro x
  rw [eq_lincomb_stdBasis x]
  exact U.add_mem (U.add_mem (U.smul_mem _ he0) (U.smul_mem _ he1)) (U.smul_mem _ he2)

private lemma example32_subalgebra_le_pair {K : Type*} [Field K] [NeZero (2 : K)]
    {U : NonUnitalSubalgebra K (Example32Alg K)} (hUtop : U ≠ ⊤) :
    U ≤ example32SubalgPair K := by
  intro v hvU
  rw [mem_example32SubalgPair_iff]
  by_contra hv2
  let e := stdBasis (example32Matrix K)
  let α : K := (v 2)⁻¹ * v 0
  let β : K := (v 2)⁻¹ * v 1
  let v₁ : Example32Alg K := (v 2)⁻¹ • v
  have hv₁U : v₁ ∈ U := U.smul_mem _ hvU
  have hv₁_coord : v₁ 0 = α ∧ v₁ 1 = β ∧ v₁ 2 = 1 := by
    refine ⟨rfl, rfl, ?_⟩
    change ((v 2)⁻¹ • v) 2 = 1
    rw [ofMatrix_smul_apply, inv_mul_cancel₀ hv2]
  have hv₁_sq : v₁ * v₁ = (α ^ 2 - β ^ 2) • e 0 + (α ^ 2 - β ^ 2 + 1) • e 1 := by
    have hmul := example32Alg_mul_coord v₁ v₁
    rw [hv₁_coord.1, hv₁_coord.2.1, hv₁_coord.2.2, mul_one, ← sq, ← sq] at hmul
    apply example32_ext
    · rw [hmul.1]; simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
    · rw [hmul.2.1]; simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
    · rw [hmul.2.2]; simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
  let r : K := α ^ 2 - β ^ 2
  let w : Example32Alg K := v₁ * v₁
  have hwU : w ∈ U := U.mul_mem hv₁U hv₁U
  have hw_eq : w = r • e 0 + (r + 1) • e 1 := hv₁_sq
  have hw_coord : w 0 = r ∧ w 1 = r + 1 ∧ w 2 = 0 := by
    rw [hw_eq]
    refine ⟨?_, ?_, ?_⟩ <;> simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
  have hw_sq : w * w = -(2 * r + 1) • (e 0 + e 1) := by
    have hmul := example32Alg_mul_coord w w
    rw [hw_coord.1, hw_coord.2.1, hw_coord.2.2, mul_zero, add_zero] at hmul
    apply example32_ext
    · rw [hmul.1]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]; ring
    · rw [hmul.2.1]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]; ring
    · rw [hmul.2.2]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
  have he01_not : ¬ (e 0 + e 1 ∈ U ∧ e 1 ∈ U) := by
    rintro ⟨h01, h1⟩
    have h0 : e 0 ∈ U := by
      have hsub : (e 0 + e 1) - e 1 = e 0 := by abel
      rw [← hsub]
      exact U.sub_mem h01 h1
    exact hUtop (example32_mem_top_of_mem_pair_and_z_ne_zero hvU hv2 h0 h1)
  have hadd_mem_contr : e 0 + e 1 ∈ U → False := fun h01 ↦ by
    have he1 : e 1 ∈ U := by
      have hsub : w - r • (e 0 + e 1) = e 1 := by
        rw [hw_eq]
        apply example32_ext <;>
          simp [e, ofMatrix_sub_apply, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
      rw [← hsub]
      exact U.sub_mem hwU (U.smul_mem r h01)
    exact he01_not ⟨h01, he1⟩
  by_cases h2r1 : 2 * r + 1 = 0
  · have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    have hr_val : r = -(2 : K)⁻¹ := by
      have h1 : 2 * r = -1 := eq_neg_of_add_eq_zero_left h2r1
      calc r = (2 : K)⁻¹ * (2 * r) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
        _ = (2 : K)⁻¹ * (-1) := by rw [h1]
        _ = -(2 : K)⁻¹ := by ring
    have hr1_val : r + 1 = (2 : K)⁻¹ := by
      rw [hr_val]
      have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2ne
      calc -(2 : K)⁻¹ + 1 = -(2 : K)⁻¹ + 2 * (2 : K)⁻¹ := by rw [h2inv]
        _ = (2 : K)⁻¹ := by ring
    have hw_sub : w = -(2 : K)⁻¹ • (e 0 - e 1) := by
      rw [hw_eq]
      apply example32_ext
      · simp [e, hr_val, ofMatrix_neg_apply, ofMatrix_add_apply, ofMatrix_sub_apply,
          ofMatrix_smul_apply, stdBasis_apply]
      · simp [e, hr1_val, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply,
          stdBasis_apply]
      · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
    have he_sub : e 0 - e 1 ∈ U := by
      have hmul := U.smul_mem (-(2 : K)) hwU
      rw [hw_sub, smul_smul] at hmul
      have hcoef : -(2 : K) * -(2 : K)⁻¹ = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ h2ne]
      rwa [hcoef, one_smul] at hmul
    have hprod_eq : v₁ * (e 0 - e 1) = (α + β) • (e 0 + e 1) := by
      have hcoord_sub : (e 0 - e 1) 0 = 1 ∧ (e 0 - e 1) 1 = -1 ∧ (e 0 - e 1) 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> simp [e, ofMatrix_sub_apply, stdBasis_apply]
      have hmul := example32Alg_mul_coord v₁ (e 0 - e 1)
      rw [hv₁_coord.1, hv₁_coord.2.1, hv₁_coord.2.2, hcoord_sub.1, hcoord_sub.2.1,
        hcoord_sub.2.2] at hmul
      apply example32_ext
      · rw [hmul.1]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
      · rw [hmul.2.1]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
      · rw [hmul.2.2]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
    have hαβ_ne : α + β ≠ 0 := by
      intro h0
      have hr0 : r = 0 := by
        dsimp [r]
        calc α ^ 2 - β ^ 2 = (α + β) * (α - β) := by ring
          _ = 0 := by rw [h0, zero_mul]
      rw [hr0, mul_zero, zero_add] at h2r1
      exact one_ne_zero h2r1
    have h01U : e 0 + e 1 ∈ U := by
      have hmem := U.smul_mem (α + β)⁻¹ (U.mul_mem hv₁U he_sub)
      rw [hprod_eq, smul_smul, inv_mul_cancel₀ hαβ_ne, one_smul] at hmem
      exact hmem
    have he1U : e 1 ∈ U := by
      have hsum : (e 0 + e 1) - (e 0 - e 1) = (2 : K) • e 1 := by
        rw [two_smul]; abel
      have hmem := U.smul_mem (2 : K)⁻¹ (U.sub_mem h01U he_sub)
      rwa [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul] at hmem
    exact he01_not ⟨h01U, he1U⟩
  · have h01U : e 0 + e 1 ∈ U := by
      have hmem := U.smul_mem (-(2 * r + 1))⁻¹ (U.mul_mem hwU hwU)
      rw [hw_sq, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h2r1), one_smul] at hmem
      exact hmem
    exact hadd_mem_contr h01U

/-- **Subalgebra classification of `Example32Alg K`**: over any field `K` of characteristic `≠ 2`,
the nonzero proper subalgebras of `Example32Alg K` are precisely `span {e₁ + e₂}`, `span {e₁ - e₂}`,
and `span {e₁, e₂}`. -/
theorem example32Alg_subalgebras_classification (K : Type*) [Field K] [NeZero (2 : K)]
    (U : NonUnitalSubalgebra K (Example32Alg K)) :
    (U ≠ ⊥ ∧ U ≠ ⊤) ↔
      U = example32SubalgAdd K ∨ U = example32SubalgSub K ∨ U = example32SubalgPair K := by
  let e := stdBasis (example32Matrix K)
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  have hadd_ne_bot : example32SubalgAdd K ≠ ⊥ := fun h ↦ by
    have hmem : e 0 + e 1 ∈ (⊥ : NonUnitalSubalgebra K (Example32Alg K)) := by
      rw [← h]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [NonUnitalAlgebra.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [e, ofMatrix_add_apply, stdBasis_apply, ofMatrix_zero_apply] at h0
  have hsub_ne_bot : example32SubalgSub K ≠ ⊥ := fun h ↦ by
    have hmem : e 0 - e 1 ∈ (⊥ : NonUnitalSubalgebra K (Example32Alg K)) := by
      rw [← h]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [NonUnitalAlgebra.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [e, ofMatrix_sub_apply, stdBasis_apply, ofMatrix_zero_apply] at h0
  have hpair_ne_bot : example32SubalgPair K ≠ ⊥ := fun h ↦ by
    have hmem : e 0 ∈ (⊥ : NonUnitalSubalgebra K (Example32Alg K)) := by
      rw [← h]
      exact Submodule.subset_span (Set.mem_insert _ _)
    rw [NonUnitalAlgebra.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [e, stdBasis_apply, ofMatrix_zero_apply] at h0
  have hadd_ne_top : example32SubalgAdd K ≠ ⊤ := fun h ↦ by
    have hmem : e 2 ∈ example32SubalgAdd K := by rw [h]; exact NonUnitalAlgebra.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have h2 := congrFun ha 2
    simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply] at h2
  have hsub_ne_top : example32SubalgSub K ≠ ⊤ := fun h ↦ by
    have hmem : e 2 ∈ example32SubalgSub K := by rw [h]; exact NonUnitalAlgebra.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have h2 := congrFun ha 2
    simp [e, ofMatrix_smul_apply, ofMatrix_sub_apply, stdBasis_apply] at h2
  have hpair_ne_top : example32SubalgPair K ≠ ⊤ := fun h ↦ by
    have hmem : e 2 ∈ example32SubalgPair K := by rw [h]; exact NonUnitalAlgebra.mem_top
    rw [mem_example32SubalgPair_iff] at hmem
    simp [e, stdBasis_apply] at hmem
  constructor
  · rintro ⟨hUbot, hUtop⟩
    have hle : U ≤ example32SubalgPair K := example32_subalgebra_le_pair hUtop
    by_cases he01 : e 0 ∈ U ∧ e 1 ∈ U
    · right; right
      refine le_antisymm hle ?_
      change Submodule.span K {e 0, e 1} ≤ U.toSubmodule
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact he01.1
      · exact he01.2
    · have hex : ∃ u ∈ U, u ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hUbot (le_bot_iff.mp fun x hx ↦ NonUnitalAlgebra.mem_bot.mpr (hall x hx))
      obtain ⟨u, huU, hu0⟩ := hex
      have hu2 : u 2 = 0 := (mem_example32SubalgPair_iff u).mp (hle huU)
      have helim : ∀ w ∈ U, w 0 ≠ w 1 → w 0 ≠ -w 1 → False := fun w hwU h1 h2 ↦ by
        have hsq_nz : w 0 ^ 2 - w 1 ^ 2 ≠ 0 := by
          have hfac : w 0 ^ 2 - w 1 ^ 2 = (w 0 - w 1) * (w 0 + w 1) := by ring
          rw [hfac, mul_ne_zero_iff]
          exact ⟨sub_ne_zero.mpr h1, fun h0 ↦ h2 (eq_neg_of_add_eq_zero_left h0)⟩
        have hw2 : w 2 = 0 := (mem_example32SubalgPair_iff w).mp (hle hwU)
        have hw_sq : w * w = (w 0 ^ 2 - w 1 ^ 2) • (e 0 + e 1) := by
          have hmul := example32Alg_mul_coord w w
          rw [hw2, mul_zero, add_zero, ← sq, ← sq] at hmul
          apply example32_ext
          · rw [hmul.1]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
          · rw [hmul.2.1]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
          · rw [hmul.2.2]; simp [e, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
        have h01U : e 0 + e 1 ∈ U := by
          have hmem := U.smul_mem (w 0 ^ 2 - w 1 ^ 2)⁻¹ (U.mul_mem hwU hwU)
          rwa [hw_sq, smul_smul, inv_mul_cancel₀ hsq_nz, one_smul] at hmem
        have hdiff : w - w 0 • (e 0 + e 1) = (w 1 - w 0) • e 1 := by
          apply example32_ext <;>
            simp [e, hw2, ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_add_apply,
              stdBasis_apply]
        have he1U : e 1 ∈ U := by
          have hmem := U.smul_mem (w 1 - w 0)⁻¹ (U.sub_mem hwU (U.smul_mem (w 0) h01U))
          rwa [hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h1)), one_smul] at hmem
        have he0U : e 0 ∈ U := by
          have hsub : (e 0 + e 1) - e 1 = e 0 := by abel
          rw [← hsub]
          exact U.sub_mem h01U he1U
        exact he01 ⟨he0U, he1U⟩
      have hu_span : (∀ w ∈ U, w 0 = w 1) ∨ (∀ w ∈ U, w 0 = -w 1) := by
        by_contra hnot
        push Not at hnot
        obtain ⟨⟨w₁, hw₁U, hw₁⟩, ⟨w₂, hw₂U, hw₂⟩⟩ := hnot
        have hw₁_sub : w₁ 0 = -w₁ 1 := by_contra fun hne ↦ helim w₁ hw₁U hw₁ hne
        have hw₂_add : w₂ 0 = w₂ 1 := by_contra fun hne ↦ helim w₂ hw₂U hne hw₂
        have hw₁_ne : w₁ 1 ≠ 0 := by
          intro h0; apply hw₁; rw [hw₁_sub, h0, neg_zero]
        have hw₂_ne : w₂ 1 ≠ 0 := by
          intro h0; apply hw₂; rw [hw₂_add, h0, neg_zero]
        have hw₁2 : w₁ 2 = 0 := (mem_example32SubalgPair_iff w₁).mp (hle hw₁U)
        have hw₂2 : w₂ 2 = 0 := (mem_example32SubalgPair_iff w₂).mp (hle hw₂U)
        have he_subU : e 0 - e 1 ∈ U := by
          let c : K := -w₁ 1
          have hw₁_eq : w₁ = c • (e 0 - e 1) := by
            apply example32_ext <;>
              simp [e, c, hw₁_sub, hw₁2, ofMatrix_smul_apply, ofMatrix_sub_apply, stdBasis_apply]
          have hmem := U.smul_mem c⁻¹ hw₁U
          rwa [hw₁_eq, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hw₁_ne), one_smul] at hmem
        have he_addU : e 0 + e 1 ∈ U := by
          let c : K := w₂ 1
          have hw₂_eq : w₂ = c • (e 0 + e 1) := by
            apply example32_ext <;>
              simp [e, c, hw₂_add, hw₂2, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
          have hmem := U.smul_mem c⁻¹ hw₂U
          rwa [hw₂_eq, smul_smul, inv_mul_cancel₀ hw₂_ne, one_smul] at hmem
        have he1U : e 1 ∈ U := by
          have hsum : (e 0 + e 1) - (e 0 - e 1) = (2 : K) • e 1 := by rw [two_smul]; abel
          have hmem := U.smul_mem (2 : K)⁻¹ (U.sub_mem he_addU he_subU)
          rwa [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul] at hmem
        have he0U : e 0 ∈ U := by
          have hsub : (e 0 + e 1) - e 1 = e 0 := by abel
          rw [← hsub]; exact U.sub_mem he_addU he1U
        exact he01 ⟨he0U, he1U⟩
      rcases hu_span with hadd | hsub
      · left
        have hu1_ne : u 1 ≠ 0 := by
          intro h0
          apply hu0
          apply example32_ext <;> simp [hadd u huU, h0, hu2, ofMatrix_zero_apply]
        have he_addU : e 0 + e 1 ∈ U := by
          let c : K := u 1
          have hu_eq : u = c • (e 0 + e 1) := by
            apply example32_ext <;>
              simp [e, c, hadd u huU, hu2, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
          have hmem := U.smul_mem c⁻¹ huU
          rwa [hu_eq, smul_smul, inv_mul_cancel₀ hu1_ne, one_smul] at hmem
        ext x
        change x ∈ U ↔ x ∈ Submodule.span K {e 0 + e 1}
        rw [Submodule.mem_span_singleton]
        constructor
        · intro hxU
          have hx2 : x 2 = 0 := (mem_example32SubalgPair_iff x).mp (hle hxU)
          refine ⟨x 1, ?_⟩
          apply example32_ext <;>
            simp [e, hadd x hxU, hx2, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply]
        · rintro ⟨a, rfl⟩
          exact U.smul_mem a he_addU
      · right; left
        have hu1_ne : u 1 ≠ 0 := by
          intro h0
          apply hu0
          apply example32_ext <;> simp [hsub u huU, h0, hu2, ofMatrix_zero_apply]
        have he_subU : e 0 - e 1 ∈ U := by
          let c : K := -u 1
          have hu_eq : u = c • (e 0 - e 1) := by
            apply example32_ext <;>
              simp [e, c, hsub u huU, hu2, ofMatrix_smul_apply, ofMatrix_sub_apply, stdBasis_apply]
          have hmem := U.smul_mem c⁻¹ huU
          rwa [hu_eq, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hu1_ne), one_smul] at hmem
        ext x
        change x ∈ U ↔ x ∈ Submodule.span K {e 0 - e 1}
        rw [Submodule.mem_span_singleton]
        constructor
        · intro hxU
          have hx2 : x 2 = 0 := (mem_example32SubalgPair_iff x).mp (hle hxU)
          refine ⟨-x 1, ?_⟩
          apply example32_ext <;>
            simp [e, hsub x hxU, hx2, ofMatrix_smul_apply, ofMatrix_sub_apply, stdBasis_apply]
        · rintro ⟨a, rfl⟩
          exact U.smul_mem a he_subU
  · rintro (rfl | rfl | rfl)
    · exact ⟨hadd_ne_bot, hadd_ne_top⟩
    · exact ⟨hsub_ne_bot, hsub_ne_top⟩
    · exact ⟨hpair_ne_bot, hpair_ne_top⟩

/-- **Modularity of `Example32Alg K`**: over any field `K` of characteristic `≠ 2`, every
subalgebra of `Example32Alg K` is a quasi-ideal, and hence `NonUnitalSubalgebra K (Example32Alg K)`
is modular. -/
theorem isModularLattice_example32Alg (K : Type*) [Field K] [NeZero (2 : K)] :
    IsModularLattice (NonUnitalSubalgebra K (Example32Alg K)) := by
  refine isModularLattice_of_forall_isQuasiIdeal fun U ↦ ?_
  by_cases hUbot : U = ⊥
  · subst hUbot
    exact isQuasiIdeal_of_isTwoSidedIdealSubmodule
      (by rw [NonUnitalAlgebra.toSubmodule_bot]; exact isTwoSidedIdealSubmodule_bot K)
  by_cases hUtop : U = ⊤
  · subst hUtop
    exact isQuasiIdeal_of_isTwoSidedIdealSubmodule
      (by rw [NonUnitalAlgebra.top_toSubmodule]; exact isTwoSidedIdealSubmodule_top K)
  have hclass := (example32Alg_subalgebras_classification K U).mp ⟨hUbot, hUtop⟩
  have he_add_sub : example32SubalgAdd K ⊔ example32SubalgSub K = example32SubalgPair K := by
    let e := stdBasis (example32Matrix K)
    have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    refine le_antisymm (sup_le ?_ ?_) ?_
    · change Submodule.span K {e 0 + e 1} ≤ Submodule.span K {e 0, e 1}
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · change Submodule.span K {e 0 - e 1} ≤ Submodule.span K {e 0, e 1}
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · change Submodule.span K {e 0, e 1} ≤ (example32SubalgAdd K ⊔ example32SubalgSub K).toSubmodule
      rw [Submodule.span_le]
      have hadd_mem : e 0 + e 1 ∈ example32SubalgAdd K ⊔ example32SubalgSub K :=
        (le_sup_left : example32SubalgAdd K ≤ example32SubalgAdd K ⊔ example32SubalgSub K)
          (Submodule.subset_span (Set.mem_singleton _))
      have hsub_mem : e 0 - e 1 ∈ example32SubalgAdd K ⊔ example32SubalgSub K :=
        (le_sup_right : example32SubalgSub K ≤ example32SubalgAdd K ⊔ example32SubalgSub K)
          (Submodule.subset_span (Set.mem_singleton _))
      have he0 : e 0 ∈ example32SubalgAdd K ⊔ example32SubalgSub K := by
        have hsum : (e 0 + e 1) + (e 0 - e 1) = (2 : K) • e 0 := by rw [two_smul]; abel
        have hmem := (example32SubalgAdd K ⊔ example32SubalgSub K).smul_mem (2 : K)⁻¹
          ((example32SubalgAdd K ⊔ example32SubalgSub K).add_mem hadd_mem hsub_mem)
        rwa [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul] at hmem
      have he1 : e 1 ∈ example32SubalgAdd K ⊔ example32SubalgSub K := by
        have hsub : (e 0 + e 1) - e 0 = e 1 := by abel
        rw [← hsub]
        exact (example32SubalgAdd K ⊔ example32SubalgSub K).sub_mem hadd_mem he0
      rintro z (rfl | rfl)
      · exact he0
      · exact he1
  have hadd_qi : IsQuasiIdeal K (Example32Alg K) (example32SubalgAdd K) := by
    rw [isQuasiIdeal_iff]
    intro V
    by_cases hVbot : V = ⊥
    · subst hVbot
      have h1 : example32SubalgAdd K ⊔ ⊥ = example32SubalgAdd K := sup_bot_eq _
      have h2 : (⊥ : NonUnitalSubalgebra K (Example32Alg K)).toSubmodule = ⊥ :=
        NonUnitalAlgebra.toSubmodule_bot
      rw [h1, h2, sup_bot_eq]
    by_cases hVtop : V = ⊤
    · subst hVtop
      have h1 : example32SubalgAdd K ⊔ ⊤ = ⊤ := sup_top_eq _
      have h2 : (⊤ : NonUnitalSubalgebra K (Example32Alg K)).toSubmodule = ⊤ :=
        NonUnitalAlgebra.top_toSubmodule
      rw [h1, h2, sup_top_eq]
    have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    rcases (example32Alg_subalgebras_classification K V).mp ⟨hVbot, hVtop⟩ with rfl | rfl | rfl
    · simp
    · rw [he_add_sub]
      refine le_antisymm ?_ ?_
      · change Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1} ≤
          (example32SubalgAdd K).toSubmodule ⊔ (example32SubalgSub K).toSubmodule
        rw [Submodule.span_le]
        have hadd_m : stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1 ∈
            (example32SubalgAdd K).toSubmodule ⊔ (example32SubalgSub K).toSubmodule :=
          Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
        have hsub_m : stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1 ∈
            (example32SubalgAdd K).toSubmodule ⊔ (example32SubalgSub K).toSubmodule :=
          Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have he0 : stdBasis (example32Matrix K) 0 ∈
            (example32SubalgAdd K).toSubmodule ⊔ (example32SubalgSub K).toSubmodule := by
          have hsum : (stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1) +
              (stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1) =
              (2 : K) • stdBasis (example32Matrix K) 0 := by rw [two_smul]; abel
          have hmem := Submodule.smul_mem _ (2 : K)⁻¹ (Submodule.add_mem _ hadd_m hsub_m)
          rwa [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul] at hmem
        have he1 : stdBasis (example32Matrix K) 1 ∈
            (example32SubalgAdd K).toSubmodule ⊔ (example32SubalgSub K).toSubmodule := by
          have hsub : (stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1) -
              stdBasis (example32Matrix K) 0 = stdBasis (example32Matrix K) 1 := by abel
          rw [← hsub]
          exact Submodule.sub_mem _ hadd_m he0
        rintro z (rfl | rfl)
        · exact he0
        · exact he1
      · rw [← he_add_sub]
        exact sup_le
          (fun x hx ↦ (le_sup_left : example32SubalgAdd K ≤
            example32SubalgAdd K ⊔ example32SubalgSub K) hx)
          (fun x hx ↦ (le_sup_right : example32SubalgSub K ≤
            example32SubalgAdd K ⊔ example32SubalgSub K) hx)
    · have hle : example32SubalgAdd K ≤ example32SubalgPair K := by
        change Submodule.span K {stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1} ≤
          Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1}
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [sup_of_le_right hle, sup_of_le_right (show (example32SubalgAdd K).toSubmodule ≤
        (example32SubalgPair K).toSubmodule from hle)]
  have hsub_qi : IsQuasiIdeal K (Example32Alg K) (example32SubalgSub K) := by
    rw [isQuasiIdeal_iff]
    intro V
    by_cases hVbot : V = ⊥
    · subst hVbot
      rw [sup_bot_eq, NonUnitalAlgebra.toSubmodule_bot, sup_bot_eq]
    by_cases hVtop : V = ⊤
    · subst hVtop
      rw [sup_top_eq, NonUnitalAlgebra.top_toSubmodule, sup_top_eq]
    rcases (example32Alg_subalgebras_classification K V).mp ⟨hVbot, hVtop⟩ with rfl | rfl | rfl
    · rw [sup_comm (example32SubalgSub K), sup_comm (example32SubalgSub K).toSubmodule]
      exact (isQuasiIdeal_iff K (Example32Alg K) (example32SubalgAdd K)).mp hadd_qi
        (example32SubalgSub K)
    · simp
    · have hle : example32SubalgSub K ≤ example32SubalgPair K := by
        change Submodule.span K {stdBasis (example32Matrix K) 0 - stdBasis (example32Matrix K) 1} ≤
          Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1}
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [sup_of_le_right hle, sup_of_le_right (show (example32SubalgSub K).toSubmodule ≤
        (example32SubalgPair K).toSubmodule from hle)]
  have : FiniteDimensional K (Example32Alg K) :=
    Module.Finite.of_basis (stdBasis (example32Matrix K))
  have hpair_qi : IsQuasiIdeal K (Example32Alg K) (example32SubalgPair K) :=
    isQuasiIdeal_of_finrank_eq_pred (by
      have hdimE : Module.finrank K (Example32Alg K) = 3 := by
        rw [finrank_ofMatrix, Fintype.card_fin]
      have hli : LinearIndependent K
          (![stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1] :
            Fin 2 → Example32Alg K) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0 := congrFun hg 0
        have h1 := congrFun hg 1
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, ofMatrix_zero_apply] at h0 h1
        fin_cases i
        · simpa using h0
        · simpa using h1
      have hrange : Set.range (![stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1] :
            Fin 2 → Example32Alg K) =
          {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm),
          fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
      have hdimP : Module.finrank K (example32SubalgPair K).toSubmodule = 2 := by
        change Module.finrank K
          (Submodule.span K {stdBasis (example32Matrix K) 0, stdBasis (example32Matrix K) 1}) = 2
        rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
      rw [hdimP, hdimE])
  rcases hclass with rfl | rfl | rfl
  · exact hadd_qi
  · exact hsub_qi
  · exact hpair_qi

private lemma example32Alg_add_not_mem_annihilator {K : Type*} [Field K] :
    stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1 ∉
      NonAssocAlgebra.annihilator K (Example32Alg K) := by
  intro hann
  have hsq := example32Alg_stdBasis_mul_self (K := K)
  have hmul0 : (stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1) *
      stdBasis (example32Matrix K) 1 = 0 :=
    (NonAssocAlgebra.mem_annihilator_iff.mp hann (stdBasis (example32Matrix K) 1)).1
  rw [add_mul, example32Alg_stdBasis_01, zero_add, hsq.2.1, neg_eq_zero] at hmul0
  have h0 := congrFun hmul0 0
  simp [ofMatrix_add_apply, stdBasis_apply, ofMatrix_zero_apply] at h0

/-- In `Example32Alg K`, the vector `e₁ + e₂` is not a natural vector
(Bustamante–Cabrera–Siles Molina 2022). -/
theorem not_isNaturalVector_example32Alg (K : Type*) [Field K] :
    ¬ IsNaturalVector K (Example32Alg K)
      (stdBasis (example32Matrix K) 0 + stdBasis (example32Matrix K) 1) := by
  let b := stdBasis (example32Matrix K)
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis (example32Matrix K)
  intro hnv
  obtain ⟨T, c, hc, hval, huT⟩ := hnv
  let u₀ : T := ⟨b 0 + b 1, huT⟩
  have hu₀ : c u₀ = b 0 + b 1 := hval u₀
  have hann : b 0 + b 1 ∈ NonAssocAlgebra.annihilator K (Example32Alg K) := by
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    have hmul : (b 0 + b 1) * y = 0 := by
      rw [← sum_support_smul_basis c y, Finset.mul_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [mul_smul_comm]
      by_cases ht : t = u₀
      · subst ht; rw [hu₀, example32Alg_add_mul_add, smul_zero]
      · rw [← hu₀, (isNaturalBasis_iff c).mp hc u₀ t (Ne.symm ht), smul_zero]
    exact ⟨hmul, hb.comm (b 0 + b 1) y ▸ hmul⟩
  exact example32Alg_add_not_mem_annihilator hann

/-- **Non-completeness of `Example32Alg K`**: `Example32Alg K` is not complete over any field
`K`. -/
theorem not_isComplete_example32Alg (K : Type*) [Field K] :
    ¬ IsComplete K (Example32Alg K) := fun hcomp ↦
  example32Alg_add_not_mem_annihilator
    (hcomp.mem_annihilator_of_mul_self_eq_zero example32Alg_add_mul_add)

end Example32

end

end Papers.arxiv_2604_01111
