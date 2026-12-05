module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Wei Ji, "Every countable
   meet-continuous lattice is Scott sober", arXiv:2609.19612, https://arxiv.org/abs/2609.19612v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.PrimeLattice.Basic
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Papers.arxiv_2609_19612.CardinalSpectra
public import Papers.arxiv_2609_19612.ProductSobriety

/-!
# Cardinal Threshold Bounds, Non-Distributive Witnesses, and Open Questions

This module formalizes the second half of Section 7 of Xiaoquan Xu and Wei Ji,
*"Every countable meet-continuous lattice is Scott sober"* (`arXiv:2609.19612v1`), establishing
the ZFC bounds $\aleph_1 \le \mathfrak{s}_{\mathrm{mc}} \le \mathfrak{s}_{\mathrm{fr}} \le
\mathfrak{s}_{\mathrm{sp}} \le \mathfrak{c}$ and strict failure of the square Scott-product
identity at every $\kappa \ge \mathfrak{c}$ (`thm:mc-cardinal-bounds`), deducing the collapse to
all uncountable cardinals under the Continuum Hypothesis (`cor:mc-ch`), proving invariance of
$\mathrm{NSpec}_{\mathrm{mc}}$ under restricting to non-distributive witnesses via $K \times M_3$,
and formalizing the ZFC open questions and structural equivalences of Section 7.2
(`ques:mc-aleph-one`, `ques:mc-frame-threshold`, `ques:mc-consistency`).

## Main declarations

- `Papers.arxiv_2609_19612.aleph_one_le_of_mem_nSpec_mc`,
  `Papers.arxiv_2609_19612.heZhao_gives_mem_nSpec_sp_le_continuum`,
  `Papers.arxiv_2609_19612.mc_cardinal_bounds`,
  `Papers.arxiv_2609_19612.exists_isSpatial_nonSober_strict_prod_of_ge_continuum`: ZFC bounds
  and strict square product failure for $\kappa \ge \mathfrak{c}$ (`thm:mc-cardinal-bounds`).
- `Papers.arxiv_2609_19612.mc_cardinal_bounds_of_ch`: collapse under the Continuum Hypothesis
  (`cor:mc-ch`).
- `Papers.arxiv_2609_19612.completeLatticeDiamondM3`,
  `Papers.arxiv_2609_19612.exists_nonDistrib_meetContinuous_nonSober_of_mem_nSpec_mc`,
  `Papers.arxiv_2609_19612.nSpec_mc_nonDistrib_eq_nSpec_mc`: non-distributive witnesses via
  $K \times M_3$ and equality with $\mathrm{NSpec}_{\mathrm{mc}}$ (Section 7.1 Remark).
- `Papers.arxiv_2609_19612.QuestionMcAlephOne`,
  `Papers.arxiv_2609_19612.questionMcAlephOne_iff`,
  `Papers.arxiv_2609_19612.questionMcAlephOne_iff_forall_uncountable`,
  `Papers.arxiv_2609_19612.questionMcAlephOne_imp_strict_prod`,
  `Papers.arxiv_2609_19612.QuestionMcFrameThresholdEq`,
  `Papers.arxiv_2609_19612.QuestionMcAboveAlephOne`,
  `Papers.arxiv_2609_19612.questionMcAboveAlephOne_imp`: ZFC open questions and structural
  equivalences (`ques:mc-aleph-one`, `ques:mc-frame-threshold`, `ques:mc-consistency`).

## Source correspondence

- `Every_countable_meet_continuous_lattice_is_Scott_sober.tex`:
  - `\label{thm:mc-cardinal-bounds}`,
    `\label{eq:mc-strict-product}` (lines 448--464): `aleph_one_le_of_mem_nSpec_mc`,
    `heZhao_gives_mem_nSpec_sp_le_continuum`, `mc_cardinal_bounds`,
    `exists_isSpatial_nonSober_strict_prod_of_ge_continuum`
  - `\label{cor:mc-ch}` (lines 468--477): `mc_cardinal_bounds_of_ch`
  - Section 7.1 $M_3$ remark (lines 479--481): `completeLatticeDiamondM3`,
    `exists_nonDistrib_meetContinuous_nonSober_of_mem_nSpec_mc`, `nSpec_mc_nonDistrib_eq_nSpec_mc`
  - `\label{ques:mc-aleph-one}`,
    `\label{ques:mc-consistency}` (lines 486--503): `QuestionMcAlephOne`,
    `questionMcAlephOne_iff`, `questionMcAlephOne_iff_forall_uncountable`,
    `questionMcAlephOne_imp_strict_prod`, `QuestionMcFrameThresholdEq`,
    `QuestionMcAboveAlephOne`, `questionMcAboveAlephOne_imp`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19612

open Set Order TopologicalSpace Topology
open CompleteLattice (IsMeetContinuous)
open PaperLib.Order (DiamondM3)

universe u

/-- Hypothesis that there exists a countable topological space whose frame of opens has a
non-sober Scott space (He--Zhao). -/
def HeZhaoLowerScottNonSoberHypothesis : Prop :=
  ∃ (X₀ : Type) (_ : TopologicalSpace X₀), Countable X₀ ∧ ¬ QuasiSober (WithScott (Opens X₀))

private theorem heZhaoLowerScottNonSoberHypothesis_imp_exists_isSpatial_le_continuum
    (hHZ : HeZhaoLowerScottNonSoberHypothesis) :
    ∃ (K : Type u) (_ : Order.Frame K),
      IsSpatial K ∧ Cardinal.mk K ≤ Cardinal.continuum.{u} ∧ ¬ QuasiSober (WithScott K) := by
  obtain ⟨X₀, _, _, hns⟩ := hHZ
  have ⟨hsp, hle, _⟩ :=
    PaperLib.TopologicalSpace.Opens.ulift_isSpatial_and_cardinalMk_le_continuum.{u, 0} X₀
  have hns' : ¬ QuasiSober (WithScott (Opens (ULift.{u, 0} X₀))) := by
    rwa [PaperLib.Topology.WithScott.quasiSober_opens_ulift_iff.{u, 0} X₀]
  exact ⟨Opens (ULift.{u, 0} X₀), inferInstance, hsp, hle, hns'⟩

/-! ### ZFC Cardinal Bounds and Continuum Hypothesis Collapse
(`thm:mc-cardinal-bounds`, `cor:mc-ch`) -/

/-- Every member of $\mathrm{NSpec}_{\mathrm{mc}}$ is at least $\aleph_1$, by `thm:main`. -/
theorem aleph_one_le_of_mem_nSpec_mc {κ : Cardinal.{u}} (hκ : κ ∈ NSpec_mc.{u}) :
    Cardinal.aleph 1 ≤ κ := by
  obtain ⟨_, K, instCL, instMC, hcardK, hnsK⟩ := mem_nSpec_mc_iff.mp hκ
  have hnot_le : ¬ (κ ≤ Cardinal.aleph0) := by
    intro hle
    rw [← hcardK, ← Cardinal.mk_univ, Cardinal.le_aleph0_iff_set_countable] at hle
    have : Countable K := Set.countable_univ_iff.mp hle
    exact hnsK (quasiSober_withScott_of_countable_meetContinuous K)
  exact Cardinal.aleph_one_le_iff.mpr (lt_of_not_ge hnot_le)

/-- Under `Topology.HeZhaoLowerScottNonSoberHypothesis`, the He--Zhao lower-topology frame gives
$\mathfrak{s}_{\mathrm{sp}} \le \mathfrak{c}$ and nonemptiness of all three spectra in universe
`u`. -/
theorem heZhao_gives_mem_nSpec_sp_le_continuum (hHZ : HeZhaoLowerScottNonSoberHypothesis) :
    ∃ κ ∈ NSpec_sp.{u}, κ ≤ Cardinal.continuum.{u} := by
  obtain ⟨K, instFr, hspK, hle_c, hnsK⟩ :=
    heZhaoLowerScottNonSoberHypothesis_imp_exists_isSpatial_le_continuum.{u} hHZ
  have hinfK : Cardinal.aleph0 ≤ Cardinal.mk K := by
    by_contra hlt
    rw [not_le] at hlt
    have : Finite K := Cardinal.lt_aleph0_iff_finite.mp hlt
    exact hnsK (quasiSober_withScott_of_countable_meetContinuous K)
  exact ⟨Cardinal.mk K, mem_nSpec_sp_iff.mpr ⟨hinfK, K, instFr, hspK, rfl, hnsK⟩, hle_c⟩

/-- **Cardinal Bounds Theorem (`thm:mc-cardinal-bounds`, inequalities `eq:mc-cardinal-bounds`)**:
assuming `Topology.HeZhaoLowerScottNonSoberHypothesis`,
$\aleph_1 \le \mathfrak{s}_{\mathrm{mc}} \le \mathfrak{s}_{\mathrm{fr}} \le
\mathfrak{s}_{\mathrm{sp}} \le \mathfrak{c}$. -/
theorem mc_cardinal_bounds (hHZ : HeZhaoLowerScottNonSoberHypothesis) :
    Cardinal.aleph 1 ≤ s_mc.{u} ∧ s_mc.{u} ≤ s_fr.{u} ∧ s_fr.{u} ≤ s_sp.{u} ∧
      s_sp.{u} ≤ Cardinal.continuum.{u} := by
  obtain ⟨κ₀, hκ₀_sp, hκ₀_c⟩ := heZhao_gives_mem_nSpec_sp_le_continuum.{u} hHZ
  have hne_sp : NSpec_sp.{u}.Nonempty := ⟨κ₀, hκ₀_sp⟩
  have hne_fr : NSpec_fr.{u}.Nonempty := ⟨κ₀, nSpec_sp_subset_nSpec_fr hκ₀_sp⟩
  have hne_mc : NSpec_mc.{u}.Nonempty :=
    ⟨κ₀, nSpec_fr_subset_nSpec_mc (nSpec_sp_subset_nSpec_fr hκ₀_sp)⟩
  refine ⟨aleph_one_le_of_mem_nSpec_mc (csInf_mem hne_mc), ?_, ?_, ?_⟩
  · exact csInf_le_csInf ⟨0, fun _ _ ↦ zero_le⟩ hne_fr nSpec_fr_subset_nSpec_mc
  · exact csInf_le_csInf ⟨0, fun _ _ ↦ zero_le⟩ hne_sp nSpec_sp_subset_nSpec_fr
  · exact le_trans (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hκ₀_sp) hκ₀_c

private theorem strict_scott_prod_of_not_quasiSober {K : Type u} [CompleteLattice K]
    (hnsK : ¬ QuasiSober (WithScott K)) :
    scott (K × K) univ < @instTopologicalSpaceProd K K (scott K univ) (scott K univ) ∧
      {W : Set (K × K) | (@instTopologicalSpaceProd K K (scott K univ) (scott K univ)).IsOpen W} ⊂
        {W : Set (K × K) | IsOpen[scott (K × K) univ] W} := by
  have hlt : scott (K × K) univ < @instTopologicalSpaceProd K K (scott K univ) (scott K univ) :=
    lt_of_le_of_ne (scott_prod_le_prod_scott K K) fun heq ↦
      hnsK (PaperLib.Topology.IsScott.quasiSober_of_scott_prod_eq heq)
  refine ⟨hlt, ⟨fun W hW ↦ hlt.le W hW, fun hsub ↦ hlt.ne ?_⟩⟩
  exact TopologicalSpace.ext_iff.mpr fun W ↦ ⟨fun hW ↦ hsub hW, fun hW ↦ hlt.le W hW⟩

/-- **Cardinal Bounds Theorem (`thm:mc-cardinal-bounds`, strict square product failure
`eq:mc-strict-product`)**: assuming `Topology.HeZhaoLowerScottNonSoberHypothesis`, for every
cardinal $\kappa \ge \mathfrak{c}$, there exists a spatial frame (hence meet-continuous complete
lattice) $K_\kappa$ of cardinality $\kappa$ whose Scott space is non-sober and whose square
satisfies $\sigma(K_\kappa) \times \sigma(K_\kappa) \subsetneq \sigma(K_\kappa \times K_\kappa)$. -/
theorem exists_isSpatial_nonSober_strict_prod_of_ge_continuum
    (hHZ : HeZhaoLowerScottNonSoberHypothesis) {κ : Cardinal.{u}}
    (hκ : Cardinal.continuum.{u} ≤ κ) :
    ∃ (K : Type u) (_ : Order.Frame K),
      IsSpatial K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) ∧
      scott (K × K) univ <
        @instTopologicalSpaceProd K K (scott K univ) (scott K univ) ∧
      {W : Set (K × K) | (@instTopologicalSpaceProd K K (scott K univ) (scott K univ)).IsOpen W} ⊂
        {W : Set (K × K) | IsOpen[scott (K × K) univ] W} := by
  obtain ⟨κ₀, hκ₀_sp, hκ₀_c⟩ := heZhao_gives_mem_nSpec_sp_le_continuum.{u} hHZ
  obtain ⟨_, K, instFr, hspK, hcardK, hnsK⟩ :=
    mem_nSpec_sp_iff.mp (nSpec_sp_upward hκ₀_sp (le_trans hκ₀_c hκ))
  have ⟨hlt, hssub⟩ := strict_scott_prod_of_not_quasiSober hnsK
  exact ⟨K, instFr, hspK, hcardK, hnsK, hlt, hssub⟩

/-- **Continuum Hypothesis Collapse (`cor:mc-ch`)**: under `Cardinal.ContinuumHypothesis` (and
`Topology.HeZhaoLowerScottNonSoberHypothesis`),
$\mathfrak{s}_{\mathrm{mc}} = \mathfrak{s}_{\mathrm{fr}} = \mathfrak{s}_{\mathrm{sp}} =
\aleph_1$, all three spectra equal the uncountable cardinals $[\aleph_1, \infty)$, and every
uncountable cardinal admits a witness with strict square Scott-product failure. -/
theorem mc_cardinal_bounds_of_ch (hHZ : HeZhaoLowerScottNonSoberHypothesis)
    (hCH : Cardinal.ContinuumHypothesis) :
    (s_mc.{u} = Cardinal.aleph 1 ∧ s_fr.{u} = Cardinal.aleph 1 ∧ s_sp.{u} = Cardinal.aleph 1) ∧
    (NSpec_mc.{u} = Set.Ici (Cardinal.aleph 1) ∧ NSpec_fr.{u} = Set.Ici (Cardinal.aleph 1) ∧
      NSpec_sp.{u} = Set.Ici (Cardinal.aleph 1)) ∧
    ∀ {κ : Cardinal.{u}}, Cardinal.aleph 1 ≤ κ →
      ∃ (K : Type u) (_ : CompleteLattice K),
        IsMeetContinuous K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) ∧
        scott (K × K) univ <
          @instTopologicalSpaceProd K K (scott K univ) (scott K univ) ∧
        {W : Set (K × K) |
          (@instTopologicalSpaceProd K K (scott K univ) (scott K univ)).IsOpen W} ⊂
          {W : Set (K × K) | IsOpen[scott (K × K) univ] W} := by
  have hc_eq : Cardinal.continuum.{u} = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{u}.mp hCH
  obtain ⟨h1, h2, h3, h4⟩ := mc_cardinal_bounds.{u} hHZ
  rw [hc_eq] at h4
  have hsp1 : s_sp.{u} = Cardinal.aleph 1 := le_antisymm h4 (le_trans h1 (le_trans h2 h3))
  have hfr1 : s_fr.{u} = Cardinal.aleph 1 := le_antisymm (hsp1 ▸ h3) (le_trans h1 h2)
  have hmc1 : s_mc.{u} = Cardinal.aleph 1 := le_antisymm (hfr1 ▸ h2) h1
  obtain ⟨κ₀, hκ₀_sp, _⟩ := heZhao_gives_mem_nSpec_sp_le_continuum.{u} hHZ
  have hne_sp : NSpec_sp.{u}.Nonempty := ⟨κ₀, hκ₀_sp⟩
  have hne_fr : NSpec_fr.{u}.Nonempty := ⟨κ₀, nSpec_sp_subset_nSpec_fr hκ₀_sp⟩
  have hne_mc : NSpec_mc.{u}.Nonempty :=
    ⟨κ₀, nSpec_fr_subset_nSpec_mc (nSpec_sp_subset_nSpec_fr hκ₀_sp)⟩
  refine ⟨⟨hmc1, hfr1, hsp1⟩, ⟨?_, ?_, ?_⟩, fun {κ} hκ ↦ ?_⟩
  · rw [nSpec_mc_eq_Ici_s_mc hne_mc, hmc1]
  · rw [nSpec_fr_eq_Ici_s_fr hne_fr, hfr1]
  · rw [nSpec_sp_eq_Ici_s_sp hne_sp, hsp1]
  · rw [← hc_eq] at hκ
    obtain ⟨K, instFr, _, hcardK, hnsK, hlt, hssub⟩ :=
      exists_isSpatial_nonSober_strict_prod_of_ge_continuum.{u} hHZ hκ
    exact ⟨K, inferInstance, inferInstance, hcardK, hnsK, hlt, hssub⟩

/-! ### Non-Distributive Witnesses via the Diamond Lattice $M_3$ (Section 7.1 Remark) -/

/-- Complete lattice instance on the finite diamond lattice `Order.DiamondM3`. -/
@[instance_reducible]
noncomputable def completeLatticeDiamondM3 : CompleteLattice DiamondM3 :=
  let eqv : DiamondM3 ≃ Option (Option (Fin 3)) :=
    { toFun := fun x ↦ match x with
        | .bot => none
        | .top => some none
        | .atom i => some (some i)
      invFun := fun z ↦ match z with
        | none => .bot
        | some none => .top
        | some (some i) => .atom i
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun z ↦ by rcases z with _ | _ | i <;> rfl }
  let _ : Fintype DiamondM3 := Fintype.ofEquiv (Option (Option (Fin 3))) eqv.symm
  Fintype.toCompleteLattice DiamondM3

/-- **Non-Distributive Witness Construction (Section 7.1 Remark)**: for every
$\kappa \in \mathrm{NSpec}_{\mathrm{mc}}$, taking $K \times M_3$ yields a meet-continuous
complete lattice in the same universe of the same cardinality $\kappa$ with non-sober Scott space
that fails distributivity. -/
theorem exists_nonDistrib_meetContinuous_nonSober_of_mem_nSpec_mc
    {κ : Cardinal.{u}} (hκ : κ ∈ NSpec_mc.{u}) :
    ∃ (K : Type u) (_ : CompleteLattice K),
      IsMeetContinuous K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) ∧
      ∃ a b c : K, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c) := by
  obtain ⟨hinf, K, instCL, instMC, hcardK, hnsK⟩ := mem_nSpec_mc_iff.mp hκ
  let eqv : DiamondM3 ≃ Option (Option (Fin 3)) :=
    { toFun := fun x ↦ match x with
        | .bot => none
        | .top => some none
        | .atom i => some (some i)
      invFun := fun z ↦ match z with
        | none => .bot
        | some none => .top
        | some (some i) => .atom i
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun z ↦ by rcases z with _ | _ | i <;> rfl }
  let _ : Fintype DiamondM3 := Fintype.ofEquiv (Option (Option (Fin 3))) eqv.symm
  let _ : CompleteLattice DiamondM3 := completeLatticeDiamondM3
  have hmc_M3 : IsMeetContinuous DiamondM3 := IsMeetContinuous.of_finite
  have hcard_M3 : Cardinal.mk DiamondM3 = 5 := by
    rw [Cardinal.mk_fintype]
    have hcard_eq : Fintype.card DiamondM3 = Fintype.card (Option (Option (Fin 3))) :=
      Fintype.card_congr eqv
    rw [hcard_eq]
    norm_num
  have hnd : (DiamondM3.atom 0 : DiamondM3) ⊓ (DiamondM3.atom 1 ⊔ DiamondM3.atom 2) ≠
      ((DiamondM3.atom 0 : DiamondM3) ⊓ DiamondM3.atom 1) ⊔
        ((DiamondM3.atom 0 : DiamondM3) ⊓ DiamondM3.atom 2) := by
    rw [DiamondM3.atom_sup_atom_of_ne (by decide : (1 : Fin 3) ≠ 2),
      DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 1),
      DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    decide
  refine ⟨K × DiamondM3, inferInstance, inferInstance, ?_,
    not_quasiSober_withScott_prod_of_left hnsK,
    (⊥, DiamondM3.atom 0), (⊥, DiamondM3.atom 1), (⊥, DiamondM3.atom 2), ?_⟩
  · rw [Cardinal.mk_prod, Cardinal.lift_uzero, hcardK, hcard_M3, Cardinal.lift_ofNat]
    have h5lt : (5 : Cardinal.{u}) < Cardinal.aleph0 :=
      (Cardinal.natCast_lt_aleph0 (n := 5))
    exact Cardinal.mul_eq_left hinf (le_trans h5lt.le hinf) (by norm_num)
  · intro heq
    have hsnd := congrArg Prod.snd heq
    simp only [Prod.snd_inf, Prod.snd_sup] at hsnd
    exact hnd hsnd

/-- **Invariance of $\mathrm{NSpec}_{\mathrm{mc}}$ under Non-Distributivity (Section 7.1 Remark)**:
requiring the witnessing meet-continuous complete lattice to be non-distributive does not change
$\mathrm{NSpec}_{\mathrm{mc}}$. -/
theorem nSpec_mc_nonDistrib_eq_nSpec_mc :
    {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
      ∃ (K : Type u) (_ : CompleteLattice K),
        IsMeetContinuous K ∧ (∃ a b c : K, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) ∧
        Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K)} = NSpec_mc.{u} := by
  ext κ
  constructor
  · rintro ⟨hinf, K, instCL, instMC, _, hcardK, hnsK⟩
    exact mem_nSpec_mc_iff.mpr ⟨hinf, K, instCL, instMC, hcardK, hnsK⟩
  · intro hκ
    obtain ⟨K, instCL, instMC, hcardK, hnsK, hnd⟩ :=
      exists_nonDistrib_meetContinuous_nonSober_of_mem_nSpec_mc hκ
    exact ⟨(mem_nSpec_mc_iff.mp hκ).1, K, instCL, instMC, hnd, hcardK, hnsK⟩

/-! ### Questions Beyond Countability (Section 7.2) -/

/-- **Question 7.5 (`ques:mc-aleph-one`)**: does ZFC prove $\mathfrak{s}_{\mathrm{mc}} = \aleph_1$?
Here formulated in universe `u` as the statement $\mathfrak{s}_{\mathrm{mc}} = \aleph_1$. -/
def QuestionMcAlephOne : Prop :=
  s_mc.{u} = Cardinal.aleph 1

/-- Characterization of `QuestionMcAlephOne`. -/
@[simp, grind =]
theorem questionMcAlephOne_def_iff :
    QuestionMcAlephOne.{u} ↔ s_mc.{u} = Cardinal.aleph 1 :=
  Iff.rfl

/-- Unfolding equation for `QuestionMcAlephOne`. -/
theorem questionMcAlephOne_def :
    QuestionMcAlephOne.{u} = (s_mc.{u} = Cardinal.aleph 1) :=
  propext questionMcAlephOne_def_iff

/-- Under `Topology.HeZhaoLowerScottNonSoberHypothesis`, $\mathfrak{s}_{\mathrm{mc}} = \aleph_1$
holds if and only if there exists a meet-continuous complete lattice of cardinality $\aleph_1$
whose Scott space is non-sober (`ques:mc-aleph-one`). -/
theorem questionMcAlephOne_iff (hHZ : HeZhaoLowerScottNonSoberHypothesis) :
    QuestionMcAlephOne.{u} ↔
      ∃ (K : Type u) (_ : CompleteLattice K),
        IsMeetContinuous K ∧ Cardinal.mk K = Cardinal.aleph 1 ∧ ¬ QuasiSober (WithScott K) := by
  obtain ⟨κ₀, hκ₀_sp, _⟩ := heZhao_gives_mem_nSpec_sp_le_continuum.{u} hHZ
  have hne_mc : NSpec_mc.{u}.Nonempty :=
    ⟨κ₀, nSpec_fr_subset_nSpec_mc (nSpec_sp_subset_nSpec_fr hκ₀_sp)⟩
  constructor
  · intro hq
    rw [questionMcAlephOne_def_iff] at hq
    have hmem : (Cardinal.aleph 1 : Cardinal.{u}) ∈ NSpec_mc.{u} := by
      rw [nSpec_mc_eq_Ici_s_mc hne_mc, mem_Ici, hq]
    exact (mem_nSpec_mc_iff.mp hmem).2
  · rintro ⟨K, instCL, instMC, hcardK, hnsK⟩
    rw [questionMcAlephOne_def_iff]
    have hmem : (Cardinal.aleph 1 : Cardinal.{u}) ∈ NSpec_mc.{u} :=
      mem_nSpec_mc_iff.mpr ⟨Cardinal.aleph0_le_aleph 1, K, instCL, instMC, hcardK, hnsK⟩
    exact le_antisymm (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hmem)
      (aleph_one_le_of_mem_nSpec_mc (csInf_mem hne_mc))

/-- Under `Topology.HeZhaoLowerScottNonSoberHypothesis`, $\mathfrak{s}_{\mathrm{mc}} = \aleph_1$
holds if and only if every uncountable cardinal $\kappa \ge \aleph_1$ is realized by a
meet-continuous complete lattice with non-sober Scott space (Section 7.2). -/
theorem questionMcAlephOne_iff_forall_uncountable (hHZ : HeZhaoLowerScottNonSoberHypothesis) :
    QuestionMcAlephOne.{u} ↔
      ∀ (κ : Cardinal.{u}), Cardinal.aleph 1 ≤ κ →
        ∃ (K : Type u) (_ : CompleteLattice K),
          IsMeetContinuous K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) := by
  rw [questionMcAlephOne_iff.{u} hHZ]
  constructor
  · rintro ⟨K, instCL, instMC, hcardK, hnsK⟩ κ hκ
    have hmem1 : (Cardinal.aleph 1 : Cardinal.{u}) ∈ NSpec_mc.{u} :=
      mem_nSpec_mc_iff.mpr ⟨Cardinal.aleph0_le_aleph 1, K, instCL, instMC, hcardK, hnsK⟩
    exact (mem_nSpec_mc_iff.mp (nSpec_mc_upward hmem1 hκ)).2
  · intro hall
    exact hall (Cardinal.aleph 1) le_rfl

/-- An affirmative answer to `ques:mc-aleph-one` yields, at every uncountable cardinal
$\kappa \ge \aleph_1$, a meet-continuous complete lattice of cardinality $\kappa$ whose square
violates the Scott-product identity $\sigma(K \times K) = \sigma(K) \times \sigma(K)$
(Section 7.2). -/
theorem questionMcAlephOne_imp_strict_prod (hHZ : HeZhaoLowerScottNonSoberHypothesis)
    (hq : QuestionMcAlephOne.{u}) {κ : Cardinal.{u}} (hκ : Cardinal.aleph 1 ≤ κ) :
    ∃ (K : Type u) (_ : CompleteLattice K),
      IsMeetContinuous K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) ∧
      scott (K × K) univ <
        @instTopologicalSpaceProd K K (scott K univ) (scott K univ) ∧
      {W : Set (K × K) | (@instTopologicalSpaceProd K K (scott K univ) (scott K univ)).IsOpen W} ⊂
        {W : Set (K × K) | IsOpen[scott (K × K) univ] W} := by
  obtain ⟨K, instCL, instMC, hcardK, hnsK⟩ :=
    (questionMcAlephOne_iff_forall_uncountable.{u} hHZ).mp hq κ hκ
  have ⟨hlt, hssub⟩ := strict_scott_prod_of_not_quasiSober hnsK
  exact ⟨K, instCL, instMC, hcardK, hnsK, hlt, hssub⟩

/-- **Question 7.6 (`ques:mc-frame-threshold`)**: does $\mathfrak{s}_{\mathrm{mc}} =
\mathfrak{s}_{\mathrm{fr}}$ hold? -/
def QuestionMcFrameThresholdEq : Prop :=
  s_mc.{u} = s_fr.{u}

/-- Characterization of `QuestionMcFrameThresholdEq`. -/
@[simp, grind =]
theorem questionMcFrameThresholdEq_iff :
    QuestionMcFrameThresholdEq.{u} ↔ s_mc.{u} = s_fr.{u} :=
  Iff.rfl

/-- Unfolding equation for `QuestionMcFrameThresholdEq`. -/
theorem questionMcFrameThresholdEq_def :
    QuestionMcFrameThresholdEq.{u} = (s_mc.{u} = s_fr.{u}) :=
  propext questionMcFrameThresholdEq_iff

/-- **Question 7.7 (`ques:mc-consistency`)**: the statement $\mathfrak{s}_{\mathrm{mc}} > \aleph_1$
(asked to be consistent with ZFC in `ques:mc-consistency`). -/
def QuestionMcAboveAlephOne : Prop :=
  Cardinal.aleph 1 < s_mc.{u}

/-- Characterization of `QuestionMcAboveAlephOne`. -/
@[simp, grind =]
theorem questionMcAboveAlephOne_iff :
    QuestionMcAboveAlephOne.{u} ↔ Cardinal.aleph 1 < s_mc.{u} :=
  Iff.rfl

/-- Unfolding equation for `QuestionMcAboveAlephOne`. -/
theorem questionMcAboveAlephOne_def :
    QuestionMcAboveAlephOne.{u} = (Cardinal.aleph 1 < s_mc.{u}) :=
  propext questionMcAboveAlephOne_iff

/-- Whenever $\mathfrak{s}_{\mathrm{mc}} > \aleph_1$, every meet-continuous complete lattice of
cardinality $\aleph_1$ has a sober Scott space, and (assuming
`Topology.HeZhaoLowerScottNonSoberHypothesis`) the ZFC bounds force
$\mathfrak{s}_{\mathrm{fr}} > \aleph_1$, $\mathfrak{s}_{\mathrm{sp}} > \aleph_1$, and
$\mathfrak{c} > \aleph_1$ (Section 7.2). -/
theorem questionMcAboveAlephOne_imp (hHZ : HeZhaoLowerScottNonSoberHypothesis)
    (hq : QuestionMcAboveAlephOne.{u}) :
    (∀ (K : Type u) [CompleteLattice K],
      IsMeetContinuous K → Cardinal.mk K = Cardinal.aleph 1 → QuasiSober (WithScott K)) ∧
    Cardinal.aleph 1 < s_fr.{u} ∧ Cardinal.aleph 1 < s_sp.{u} ∧
    Cardinal.aleph 1 < Cardinal.continuum.{u} := by
  rw [questionMcAboveAlephOne_iff] at hq
  obtain ⟨_, h2, h3, h4⟩ := mc_cardinal_bounds.{u} hHZ
  refine ⟨fun K _ instMC hcardK ↦ ?_, lt_of_lt_of_le hq h2,
    lt_of_lt_of_le (lt_of_lt_of_le hq h2) h3,
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hq h2) h3) h4⟩
  by_contra hnsK
  have hmem : (Cardinal.aleph 1 : Cardinal.{u}) ∈ NSpec_mc.{u} :=
    mem_nSpec_mc_iff.mpr ⟨Cardinal.aleph0_le_aleph 1, K, inferInstance, instMC, hcardK, hnsK⟩
  exact not_le_of_gt hq (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hmem)

end Papers.arxiv_2609_19612
