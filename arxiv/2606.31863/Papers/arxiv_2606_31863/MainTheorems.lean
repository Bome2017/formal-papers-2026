module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Chen, Tenyo Takahashi, "Most
   Properties are Undecidable for Transitive Tense Logics", arXiv:2606.31863,
   https://arxiv.org/abs/2606.31863, DOI: https://doi.org/10.4204/EPTCS.447.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Halting.MinskyUndecidability
public import Papers.arxiv_2606_31863.IncompletenessReduction

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Main Undecidability Theorems for Transitive Tense Logics

This module formalizes the remaining main results of `main.tex`:

- `prop_finite_extension`: Proposition `prop:finite-extension` (Section 2.2), monotonicity of
  undecidability under finite extensions.
- `undecStateCount`, `undecMachine`, `undecInitConfig`, `undecMachine_reachable_undecidable`,
  `chagrovUndecFrame`: the fixed Minsky machine and Chagrov general frame associated with
  Theorem `Thm:undec-minsky`.
- `KC`, `DEC`: the classes of Kripke complete and decidable transitive tense logics.
- `thm_reduction_K4t_P_of_undec`, `thm_reduction_K4t_P`: Theorem `thm:reduction-K4t-P` (Section 3),
  the general undecidability criterion for properties $P \subseteq \mathsf{KC} \cup \mathsf{DEC}$
  in $\mathrm{NExt}(\mathbf{K4}_t)$.
- `not_isTabular_chagrovFrame`: non-tabularity of `chagrovFrame M c₀`.
- `cor_undec_properties_1` through `cor_undec_properties_9` (plus `cor_undec_properties_3_strong`):
  Corollary `Thm:undec-properties` (1)–(9) (Section 3), undecidability of Kripke completeness,
  canonicity, first-order definability, the finite model property, local tabularity, tabularity,
  decidability, coincidence with any fixed tabular logic $L \in \mathrm{NExt}(\mathbf{K4}_t)$, and
  consistency in $\mathrm{NExt}(\mathbf{K4}_t)$.
- `remark_undec_nextKt_1` through `remark_undec_nextKt_9` (plus `remark_undec_nextKt_3_strong`):
  Remark in Section 3 lifting all nine undecidability results to $\mathrm{NExt}(\mathbf{K}_t)$.
-/

public section

namespace Papers.arxiv_2606_31863

open MultiModal Minsky

section FiniteExtensionProposition

/-- Proposition `prop:finite-extension` (`main.tex`, Section 2.2): if a property `P_prop` is
undecidable in $\mathrm{NExt}(L')$ where $L'$ extends $L$ by a finite set of axioms `Γ`, then
`P_prop` is undecidable in $\mathrm{NExt}(L)$. -/
theorem prop_finite_extension {I P : Type*} [Primcodable I] [Primcodable P]
    {L : Set (Formula I P)} {Γ : Set (Formula I P)} (hfin : Γ.Finite)
    {P_prop : Set (Set (Formula I P))}
    (h : ¬ IsDecidableProperty (logicAddSet L Γ) P_prop) :
    ¬ IsDecidableProperty L P_prop := by
  have heq : {ψ : Formula I P | ψ ∈ hfin.toFinset.toList} = Γ := by
    ext ψ
    simp
  rw [← heq] at h
  exact not_isDecidableProperty_of_finite_extension hfin.toFinset.toList h

end FiniteExtensionProposition

section FixedUndecidableMachine

/-- State count $t_0$ of the Minsky machine witnessing Theorem `Thm:undec-minsky`. -/
noncomputable def undecStateCount : ℕ :=
  Machine.exists_undecidable_secondConfigProblem.choose

/-- Positivity of `undecStateCount`. -/
instance undecStateCount_neZero : NeZero undecStateCount :=
  Machine.exists_undecidable_secondConfigProblem.choose_spec.choose

/-- Fixed finite-state two-register Minsky machine $\mathcal{M}$ with undecidable single-source
reachability (`main.tex`, Theorem `Thm:undec-minsky`). -/
noncomputable def undecMachine : Machine (Fin undecStateCount) :=
  Machine.exists_undecidable_secondConfigProblem.choose_spec.choose_spec.choose

/-- Fixed initial configuration $\langle s, n, m \rangle$ for `undecMachine`
(`main.tex`, Theorem `Thm:undec-minsky`). -/
noncomputable def undecInitConfig : Config (Fin undecStateCount) :=
  Machine.exists_undecidable_secondConfigProblem.choose_spec.choose_spec.choose_spec.choose

/-- Undecidability of reachability from `undecInitConfig` in `undecMachine`
(`main.tex`, Theorem `Thm:undec-minsky`). -/
theorem undecMachine_reachable_undecidable :
    ¬ ComputablePred (fun c : Config (Fin undecStateCount) ↦
      undecMachine.Reachable undecInitConfig c) :=
  Machine.exists_undecidable_secondConfigProblem.choose_spec.choose_spec.choose_spec.choose_spec

/-- Chagrov's general frame $\mathfrak{F}(\mathcal{M}, s, n, m)$ attached to the fixed
undecidable Minsky machine (`main.tex`, Section 3). -/
@[expose] noncomputable def chagrovUndecFrame : TenseGeneralFrame.{0} :=
  chagrovFrame undecMachine undecInitConfig

lemma chagrovUndecFrame_def :
    chagrovUndecFrame = chagrovFrame undecMachine undecInitConfig := rfl

end FixedUndecidableMachine

section GeneralReductionTheorem

/-- The class $\mathsf{KC}$ of Kripke complete logics in $\mathrm{NExt}(\mathbf{K4}_t)$
(`main.tex`, Section 3). -/
def KC : Set (Set (Formula (Fin 2) ℕ)) :=
  {L ∈ NExt (logicK4t : Set (Formula (Fin 2) ℕ)) | IsKripkeComplete.{0, 0} L}

lemma kc_def :
    KC = {L ∈ NExt (logicK4t : Set (Formula (Fin 2) ℕ)) | IsKripkeComplete.{0, 0} L} := by
  unfold KC; rfl

@[simp] theorem mem_kc_iff {L : Set (Formula (Fin 2) ℕ)} :
    L ∈ KC ↔ L ∈ NExt (logicK4t : Set (Formula (Fin 2) ℕ)) ∧ IsKripkeComplete.{0, 0} L := by
  rw [kc_def, Set.mem_ofPred_eq]

/-- The class $\mathsf{DEC}$ of decidable logics in $\mathrm{NExt}(\mathbf{K4}_t)$
(`main.tex`, Section 3). -/
def DEC : Set (Set (Formula (Fin 2) ℕ)) :=
  {L ∈ NExt (logicK4t : Set (Formula (Fin 2) ℕ)) | IsDecidableLogic L}

lemma dec_def :
    DEC = {L ∈ NExt (logicK4t : Set (Formula (Fin 2) ℕ)) | IsDecidableLogic L} := by
  unfold DEC; rfl

@[simp] theorem mem_dec_iff {L : Set (Formula (Fin 2) ℕ)} :
    L ∈ DEC ↔ L ∈ NExt (logicK4t : Set (Formula (Fin 2) ℕ)) ∧ IsDecidableLogic L := by
  rw [dec_def, Set.mem_ofPred_eq]

/-- Parametric form of Theorem `thm:reduction-K4t-P` for an arbitrary Minsky machine `(M, c₀)`
with undecidable single-source reachability. -/
theorem thm_reduction_K4t_P_of_undec {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (hundec : ¬ ComputablePred (fun c : Config (Fin t₀) ↦ M.Reachable c₀ c))
    (P_prop : Set (Set (Formula (Fin 2) ℕ))) (α : Formula (Fin 2) ℕ)
    (hnval : ¬ (chagrovFrame M c₀).ValidOnFrame α)
    (hα : logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α ∈ P_prop)
    (hP_sub : P_prop ⊆ KC ∪ DEC) :
    ¬ IsDecidableProperty (logicK4t : Set (Formula (Fin 2) ℕ)) P_prop := by
  rw [isDecidableProperty_def]
  intro hdec
  apply hundec
  refine ComputablePred.computable_of_manyOneReducible
    ⟨fun c ↦ reductionAxiom α M c₀ c, (primrec_reductionAxiom α M c₀).to_comp, fun c ↦ ?_⟩ hdec
  dsimp only
  rw [← reductionLogic_def]
  refine ⟨fun hreach ↦ ?_, fun hmem ↦ ?_⟩
  · rw [lem_reduction_K4t α M hreach]
    exact hα
  · by_contra hnot
    rcases hP_sub hmem with hkc | hdecL
    · rw [mem_kc_iff] at hkc
      exact lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_2 hnot hnval hkc.2
    · rw [mem_dec_iff] at hdecL
      exact lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_3 hundec hnot hnval hdecL.2

/-- Theorem `thm:reduction-K4t-P` (`main.tex`, Section 3): if
$\mathfrak{F}(\mathcal{M}, s, n, m) \not\models \alpha$, $\mathbf{K4}_t \oplus \alpha \in P$, and
$P \subseteq \mathsf{KC} \cup \mathsf{DEC}$, then $P$ is undecidable in
$\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem thm_reduction_K4t_P (P_prop : Set (Set (Formula (Fin 2) ℕ))) (α : Formula (Fin 2) ℕ)
    (hnval : ¬ chagrovUndecFrame.ValidOnFrame α)
    (hα : logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α ∈ P_prop)
    (hP_sub : P_prop ⊆ KC ∪ DEC) :
    ¬ IsDecidableProperty (logicK4t : Set (Formula (Fin 2) ℕ)) P_prop :=
  thm_reduction_K4t_P_of_undec undecMachine_reachable_undecidable P_prop α hnval hα hP_sub

end GeneralReductionTheorem

section NonTabularityAndCorollaries

private lemma exists_mapVar_fin0_of_varsOf_empty (φ : Formula (Fin 2) ℕ) (h : φ.varsOf = ∅) :
    ∃ φ₀ : Formula (Fin 2) (Fin 0), φ₀.mapVar Fin.elim0 = φ := by
  induction φ with
  | bot => exact ⟨.bot, by simp⟩
  | var p => simp at h
  | neg ψ ih =>
    obtain ⟨ψ₀, hψ⟩ := ih (by simpa using h)
    exact ⟨ψ₀.neg, by simp [hψ]⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [Formula.varsOf_and, Finset.union_eq_empty] at h
    obtain ⟨φ₁, h₁⟩ := ih₁ h.1
    obtain ⟨φ₂, h₂⟩ := ih₂ h.2
    exact ⟨φ₁.and φ₂, by simp [h₁, h₂]⟩
  | box i ψ ih =>
    obtain ⟨ψ₀, hψ⟩ := ih (by simpa using h)
    exact ⟨.box i ψ₀, by simp [hψ]⟩

/-- Chagrov's general frame logic $\mathrm{Log}(\mathfrak{F}(\mathcal{M}, c_0))$ is not tabular
(`main.tex`, Section 3, proof of Corollary `Thm:undec-properties` (8)). -/
theorem not_isTabular_chagrovFrame {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    ¬ IsTabular ((chagrovFrame M c₀).logic : Set (Formula (Fin 2) ℕ)) := by
  classical
  intro htab
  obtain ⟨S, hS⟩ := (isLocallyTabular_def _).mp htab.isLocallyTabular 0 Fin.elim0
  have hpre : ∀ i : ℕ, ∃ φ₀ : Formula (Fin 2) (Fin 0), φ₀.mapVar Fin.elim0 = phiC i := fun i ↦
    exists_mapVar_fin0_of_varsOf_empty (phiC i) (varsOf_phiC i)
  let ψ : ℕ → S := fun i ↦
    let h := hS (hpre i).choose
    ⟨h.choose, h.choose_spec.1⟩
  have hψ_iff : ∀ i : ℕ, ((phiC i).iff ((ψ i).1.mapVar Fin.elim0)) ∈
      ((chagrovFrame M c₀).logic : Set (Formula (Fin 2) ℕ)) := fun i ↦ by
    rw [← (hpre i).choose_spec]
    exact (hS (hpre i).choose).choose_spec.2
  have hcard : Fintype.card S < Fintype.card (Fin (S.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (S.card + 1) ↦ ψ k.1) hcard
  have hL : IsNormalLogic ((chagrovFrame M c₀).logic : Set (Formula (Fin 2) ℕ)) :=
    (chagrovFrame M c₀).isNormalLogic_logic
  have hiff_eq : ((ψ i.1).1.mapVar (Fin.elim0 : Fin 0 → ℕ)) =
      ((ψ j.1).1.mapVar (Fin.elim0 : Fin 0 → ℕ)) :=
    congrArg (fun x : S ↦ x.1.mapVar (Fin.elim0 : Fin 0 → ℕ)) heq
  have hiff_ij : (phiC i.1).iff (phiC j.1) ∈
      ((chagrovFrame M c₀).logic : Set (Formula (Fin 2) ℕ)) :=
    hL.mem_iff_trans (hψ_iff i.1) (hL.mem_iff_symm (hiff_eq ▸ hψ_iff j.1))
  let V : ℕ → Set (ChagrovWorld M c₀) := fun _ ↦ ∅
  have hadm : (chagrovFrame M c₀).IsAdmissibleVal V :=
    (TenseGeneralFrame.isAdmissibleVal_def (G := chagrovFrame M c₀) V).mpr
      fun _ ↦ (chagrovFrame M c₀).empty_mem
  have hval := Formula.kripkeSatisfies_iff.mp (TenseGeneralFrame.satisfies_iff.mp
    ((TenseGeneralFrame.validOnFrame_iff.mp
      (TenseGeneralFrame.mem_logic_iff.mp hiff_ij)) V hadm (.cNode i.1)))
  have hsat_i : (chagrovFrame M c₀).Satisfies V (.cNode i.1) (phiC i.1) :=
    (lem_FMsnm_ch_1 V (.cNode i.1) i.1).mpr rfl
  have hsat_j : (chagrovFrame M c₀).Satisfies V (.cNode i.1) (phiC j.1) :=
    TenseGeneralFrame.satisfies_iff.mpr
      (hval.mp (TenseGeneralFrame.satisfies_iff.mp hsat_i))
  have hc_eq : ChagrovWorld.cNode i.1 = (.cNode j.1 : ChagrovWorld M c₀) :=
    (lem_FMsnm_ch_1 V (.cNode i.1) j.1).mp hsat_j
  exact hij (Fin.ext (ChagrovWorld.cNode.inj hc_eq))

private lemma not_valid_pointAx_chagrovFrame {t₀ : ℕ} (M : Machine (Fin t₀))
    (c₀ : Config (Fin t₀)) :
    ¬ (chagrovFrame M c₀).ValidOnFrame
        ((Formula.futBox (.bot : Formula (Fin 2) ℕ)).and (Formula.pastBox .bot)) := by
  intro hval
  rw [TenseGeneralFrame.validOnFrame_iff] at hval
  let V : ℕ → Set (ChagrovWorld M c₀) := fun _ ↦ ∅
  have hadm : (chagrovFrame M c₀).IsAdmissibleVal V :=
    (TenseGeneralFrame.isAdmissibleVal_def (G := chagrovFrame M c₀) V).mpr
      fun _ ↦ (chagrovFrame M c₀).empty_mem
  have hsat := Formula.kripkeSatisfies_and.mp (TenseGeneralFrame.satisfies_iff.mp
    (hval V hadm (.cfg c₀ (Machine.Reachable.refl c₀))))
  have hfut := (Formula.kripkeSatisfies_futBox _).mp hsat.1 (.cNode 0)
    (by rw [tenseRel_zero]; exact chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _))
  exact Formula.kripkeSatisfies_bot.mp hfut

private lemma not_computable_of_thm_reduction (α : Formula (Fin 2) ℕ)
    (Q : Set (Formula (Fin 2) ℕ) → Prop)
    (hnval : ¬ chagrovUndecFrame.ValidOnFrame α)
    (hα : Q (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α))
    (hQ_sub : ∀ L : Set (Formula (Fin 2) ℕ),
      IsNormalLogic L → (logicK4t : Set (Formula (Fin 2) ℕ)) ⊆ L → Q L →
      IsKripkeComplete.{0, 0} L ∨ IsDecidableLogic L) :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      Q (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) := by
  let P_prop : Set (Set (Formula (Fin 2) ℕ)) :=
    {L ∈ NExt (logicK4t : Set (Formula (Fin 2) ℕ)) | Q L}
  have hαP : logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α ∈ P_prop :=
    ⟨mem_nExt_iff.mpr ⟨isNormalLogic_logicAdd _ _,
      fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h)⟩, hα⟩
  have hsub : P_prop ⊆ KC ∪ DEC := by
    intro L hL
    rcases hL with ⟨hNExt, hQ⟩
    obtain ⟨hnorm, hK4t⟩ := mem_nExt_iff.mp hNExt
    rcases hQ_sub L hnorm hK4t hQ with hkc | hdec
    · exact Or.inl (mem_kc_iff.mpr ⟨hNExt, hkc⟩)
    · exact Or.inr (mem_dec_iff.mpr ⟨hNExt, hdec⟩)
  have hred := thm_reduction_K4t_P P_prop α hnval hαP hsub
  rw [isDecidableProperty_def] at hred
  intro hc
  apply hred
  refine hc.of_eq fun φ ↦ ?_
  have hNExt : logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ ∈
      NExt (logicK4t : Set (Formula (Fin 2) ℕ)) :=
    mem_nExt_iff.mpr ⟨isNormalLogic_logicAdd _ _,
      fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h)⟩
  simp only [P_prop, Set.mem_ofPred_eq, hNExt, true_and]

private lemma not_computable_pointProp (Q : Set (Formula (Fin 2) ℕ) → Prop)
    (hpt : Q (pointTenseFrame.logic : Set (Formula (Fin 2) ℕ)))
    (hQ_sub : ∀ L : Set (Formula (Fin 2) ℕ),
      IsNormalLogic L → (logicK4t : Set (Formula (Fin 2) ℕ)) ⊆ L → Q L →
      IsKripkeComplete.{0, 0} L ∨ IsDecidableLogic L) :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      Q (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_of_thm_reduction
    ((Formula.futBox .bot).and (Formula.pastBox .bot)) Q
    (not_valid_pointAx_chagrovFrame undecMachine undecInitConfig)
    (pointTenseFrame_logic_eq (P := ℕ) ▸ hpt) hQ_sub

/-- Corollary `Thm:undec-properties` (1) (`main.tex`, Section 3): Kripke completeness is
undecidable in $\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_1 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsKripkeComplete.{0, 0} (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_pointProp IsKripkeComplete.{0, 0} isKripkeComplete_pointTenseFrame
    fun _ _ _ h ↦ Or.inl h

/-- Corollary `Thm:undec-properties` (2) (`main.tex`, Section 3): canonicity is undecidable in
$\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_2 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsCanonical.{0} (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_pointProp IsCanonical.{0} isCanonical_pointTenseFrame
    fun _ hL hK4t h ↦ Or.inl (h.isKripkeComplete hL (logicKt_subset_logicK4t.trans hK4t))

/-- Corollary `Thm:undec-properties` (3) (`main.tex`, Section 3): first-order definability
($L = \mathrm{Log}(\mathcal{K})$ for a first-order definable frame class $\mathcal{K}$) is
undecidable in $\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_3 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      ∃ T : FirstOrder.Language.graph.Theory,
        (tenseClassLogic {F : TenseKripkeFrame.{0} | F.SatisfiesTheory T} :
          Set (Formula (Fin 2) ℕ)) = logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ) := by
  refine not_computable_pointProp
    (fun L ↦ ∃ T : FirstOrder.Language.graph.Theory,
      (tenseClassLogic {F : TenseKripkeFrame.{0} | F.SatisfiesTheory T} :
        Set (Formula (Fin 2) ℕ)) = L)
    ?_ ?_
  · obtain ⟨T, _, hlog⟩ := (isFirstOrderDefinable_def _).mp isFirstOrderDefinable_pointTenseFrame
    exact ⟨T, hlog⟩
  · rintro L _ _ ⟨T, rfl⟩
    refine Or.inl ?_
    rw [isKripkeComplete_def]
    refine Set.Subset.antisymm (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
    · rw [mem_tenseClassLogic_iff] at hφ ⊢
      intro F hF
      refine hφ F (mem_tenseFr_iff.mpr fun ψ hψ ↦ ?_)
      exact TenseKripkeFrame.mem_logic_iff.mpr ((mem_tenseClassLogic_iff.mp hψ) F hF)
    · rw [mem_tenseClassLogic_iff]
      intro F hF
      exact TenseKripkeFrame.mem_logic_iff.mp ((mem_tenseFr_iff.mp hF) hφ)

/-- Stronger frame-class form of Corollary `Thm:undec-properties` (3) using `IsFirstOrderDefinable`
(requiring both $\mathrm{Fr}(L) = \mathrm{Mod}(T)$ and $L = \mathrm{Log}(\mathrm{Mod}(T))$). -/
theorem cor_undec_properties_3_strong :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsFirstOrderDefinable.{0, 0} (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_pointProp IsFirstOrderDefinable.{0, 0} isFirstOrderDefinable_pointTenseFrame
    fun _ _ _ h ↦ Or.inl h.isKripkeComplete

/-- Corollary `Thm:undec-properties` (4) (`main.tex`, Section 3): the finite model property (FMP)
is undecidable in $\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_4 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      HasFMP (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_pointProp HasFMP hasFMP_pointTenseFrame
    fun _ _ _ h ↦ Or.inl h.isKripkeComplete

/-- Corollary `Thm:undec-properties` (5) (`main.tex`, Section 3): local tabularity is undecidable
in $\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_5 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsLocallyTabular (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_pointProp IsLocallyTabular isLocallyTabular_pointTenseFrame
    fun _ hL hK4t h ↦ Or.inl (h.isKripkeComplete hL (logicKt_subset_logicK4t.trans hK4t))

/-- Corollary `Thm:undec-properties` (6) (`main.tex`, Section 3): tabularity is undecidable in
$\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_6 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsTabular (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_pointProp IsTabular isTabular_pointTenseFrame
    fun _ _ _ h ↦ Or.inl h.isKripkeComplete

/-- Corollary `Thm:undec-properties` (7) (`main.tex`, Section 3): decidability is undecidable in
$\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_7 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsDecidableLogic (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_pointProp IsDecidableLogic isDecidableLogic_pointTenseFrame
    fun _ _ _ h ↦ Or.inr h

/-- Corollary `Thm:undec-properties` (8) (`main.tex`, Section 3): coincidence with any fixed
tabular logic $L \in \mathrm{NExt}(\mathbf{K4}_t)$ is undecidable in
$\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_8 {L : Set (Formula (Fin 2) ℕ)} (hL : IsNormalLogic L)
    (hK4t : (logicK4t : Set (Formula (Fin 2) ℕ)) ⊆ L) (htab : IsTabular L) :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ = L) := by
  obtain ⟨α, hα_eq⟩ := exists_eq_logicAdd_of_isTabular hL hK4t htab
  have hnval : ¬ chagrovUndecFrame.ValidOnFrame α := by
    intro hval
    have hL_sub : L ⊆ chagrovUndecFrame.logic := by
      rw [hα_eq]
      exact normalLogicClosure_minimal
        (Set.insert_subset (TenseGeneralFrame.mem_logic_iff.mpr hval)
          (chagrovFrame_logicK4t_subset undecMachine undecInitConfig))
        chagrovUndecFrame.isNormalLogic_logic
    have hcon : IsConsistentLogic (chagrovUndecFrame.logic : Set (Formula (Fin 2) ℕ)) := by
      rw [isConsistentLogic_def]
      exact chagrovFrame_bot_notMem undecMachine undecInitConfig
    have htab_chag := IsConsistentLogic.isTabular_of_isTabular_subset
      (logicKt_subset_logicK4t.trans hK4t) htab
      chagrovUndecFrame.isNormalLogic_logic hL_sub hcon
    exact not_isTabular_chagrovFrame undecMachine undecInitConfig htab_chag
  exact not_computable_of_thm_reduction α (· = L) hnval hα_eq.symm
    fun _ _ _ heq ↦ Or.inl (heq ▸ htab.isKripkeComplete)

/-- Corollary `Thm:undec-properties` (9) (`main.tex`, Section 3): consistency is undecidable in
$\mathrm{NExt}(\mathbf{K4}_t)$. -/
theorem cor_undec_properties_9 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsConsistentLogic (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) := by
  have hincon : ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      ¬ IsConsistentLogic (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ)) := by
    refine not_computable_of_thm_reduction .bot (fun L ↦ ¬ IsConsistentLogic L) ?_ ?_ ?_
    · intro hval
      exact chagrovFrame_bot_notMem undecMachine undecInitConfig
        (TenseGeneralFrame.mem_logic_iff.mpr hval)
    · rw [isConsistentLogic_def]
      exact not_not.mpr (subset_normalLogicClosure _ (Set.mem_insert _ _))
    · intro L hL _ hnc
      refine Or.inl ?_
      rw [isConsistentLogic_def, not_not] at hnc
      have huniv : L = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ ↦ hL.mp hnc (hL.taut _ fun _ ↦ by simp)
      rw [isKripkeComplete_def]
      refine Set.Subset.antisymm (fun _ _ ↦ by rw [huniv]; trivial) ?_
      intro φ hφ
      rw [mem_tenseClassLogic_iff]
      intro F hF
      exact TenseKripkeFrame.mem_logic_iff.mp ((mem_tenseFr_iff.mp hF) hφ)
  intro hc
  exact hincon hc.not

end NonTabularityAndCorollaries

section NextKtRemarks

private lemma logicAddSet_singleton_eq_logicAdd {I P : Type*} {L : Set (Formula I P)}
    (ψ : Formula I P) : logicAddSet L {χ | χ ∈ [ψ]} = logicAdd L ψ := by
  rw [logicAddSet_def, logicAdd_def, show {χ | χ ∈ [ψ]} = ({ψ} : Set (Formula I P)) from by
    ext χ; simp]
  rw [Set.union_singleton]

private lemma not_computable_nextKt_of_nextK4t (Q : Set (Formula (Fin 2) ℕ) → Prop)
    (h : ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      Q (logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) φ))) :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      Q (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) := by
  let ax4 : Formula (Fin 2) ℕ := (Formula.var 0).futDia.futDia.imp (Formula.var 0).futDia
  have hK4t : (logicK4t : Set (Formula (Fin 2) ℕ)) =
      logicAddSet (logicKt : Set (Formula (Fin 2) ℕ)) {χ | χ ∈ [ax4]} := by
    rw [logicK4t_eq_logicAdd_var 0, logicAddSet_singleton_eq_logicAdd]
  have hnd : ¬ IsDecidableProperty (logicAddSet (logicKt : Set (Formula (Fin 2) ℕ))
      {χ | χ ∈ [ax4]}) {L | Q L} := by
    rw [isDecidableProperty_def, ← hK4t]
    exact h
  have hkt := not_isDecidableProperty_of_finite_extension [ax4] hnd
  rw [isDecidableProperty_def] at hkt
  exact hkt

/-- Remark (`main.tex`, Section 3): Kripke completeness is undecidable in
$\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_1 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsKripkeComplete.{0, 0} (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t IsKripkeComplete.{0, 0} cor_undec_properties_1

/-- Remark (`main.tex`, Section 3): canonicity is undecidable in $\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_2 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsCanonical.{0} (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t IsCanonical.{0} cor_undec_properties_2

/-- Remark (`main.tex`, Section 3): first-order definability is undecidable in
$\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_3 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      ∃ T : FirstOrder.Language.graph.Theory,
        (tenseClassLogic {F : TenseKripkeFrame.{0} | F.SatisfiesTheory T} :
          Set (Formula (Fin 2) ℕ)) = logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ) :=
  not_computable_nextKt_of_nextK4t
    (fun L ↦ ∃ T : FirstOrder.Language.graph.Theory,
      (tenseClassLogic {F : TenseKripkeFrame.{0} | F.SatisfiesTheory T} :
        Set (Formula (Fin 2) ℕ)) = L)
    cor_undec_properties_3

/-- Stronger frame-class form of Section 3 Remark (3) for `IsFirstOrderDefinable`. -/
theorem remark_undec_nextKt_3_strong :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsFirstOrderDefinable.{0, 0} (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t IsFirstOrderDefinable.{0, 0} cor_undec_properties_3_strong

/-- Remark (`main.tex`, Section 3): the finite model property is undecidable in
$\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_4 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      HasFMP (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t HasFMP cor_undec_properties_4

/-- Remark (`main.tex`, Section 3): local tabularity is undecidable in
$\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_5 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsLocallyTabular (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t IsLocallyTabular cor_undec_properties_5

/-- Remark (`main.tex`, Section 3): tabularity is undecidable in $\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_6 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsTabular (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t IsTabular cor_undec_properties_6

/-- Remark (`main.tex`, Section 3): decidability is undecidable in $\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_7 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsDecidableLogic (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t IsDecidableLogic cor_undec_properties_7

/-- Remark (`main.tex`, Section 3): coincidence with any fixed tabular logic
$L \in \mathrm{NExt}(\mathbf{K4}_t)$ is undecidable in $\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_8 {L : Set (Formula (Fin 2) ℕ)} (hL : IsNormalLogic L)
    (hK4t : (logicK4t : Set (Formula (Fin 2) ℕ)) ⊆ L) (htab : IsTabular L) :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ = L) :=
  not_computable_nextKt_of_nextK4t (· = L) (cor_undec_properties_8 hL hK4t htab)

/-- Remark (`main.tex`, Section 3): consistency is undecidable in $\mathrm{NExt}(\mathbf{K}_t)$. -/
theorem remark_undec_nextKt_9 :
    ¬ ComputablePred (fun φ : Formula (Fin 2) ℕ ↦
      IsConsistentLogic (logicAdd (logicKt : Set (Formula (Fin 2) ℕ)) φ)) :=
  not_computable_nextKt_of_nextK4t IsConsistentLogic cor_undec_properties_9

end NextKtRemarks

end Papers.arxiv_2606_31863
