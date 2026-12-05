module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Mandal, Lakshmi Kanta Dey,
   Pratikshan Mondal, "Unlocking novel topological structures via rough families",
   arXiv:2607.22018, https://arxiv.org/abs/2607.22018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.Regular
public import Papers.arxiv_2607_22018.RoughContinuity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Topology Induced by Rough Open Sets

This module formalizes Section 4 of Sourav Mandal, Lakshmi Kanta Dey, and Pratikshan Mondal,
*Unlocking Novel Topological Structures via Rough Families* (`arXiv:2607.22018`), in Lean with
standard axioms.

## Source correspondence

- Section 4, Def. 4.1: `roughTopology`, `isOpen_roughTopology_iff`,
  `isClosed_roughTopology_iff`, `roughTopology_bot`, `roughTopology_top`, `le_roughTopology`,
  `lt_roughTopology_of_t1Space`.
- Section 4, Ex. 7: `isRoughOpen_sorgenfreyHalf_Ioo_neg_zero`,
  `isRoughOpen_sorgenfreyHalf_Ioo_zero_pos`, `isRoughOpen_sorgenfreyHalf_Ico_neg_zero`,
  `isRoughOpen_sorgenfreyHalf_Ico_zero_pos`, `isRoughOpen_sorgenfreyHalf_Ico_neg_pos`,
  `isRoughOpen_sorgenfreyHalf_Ioo_neg_pos`, `roughInterior_sorgenfreyHalf_Ico_one_two`,
  `not_isRoughOpen_sorgenfreyHalf_Ico_one_two`, `sorgenfrey_lt_roughTopology`,
  `sorgenfrey_roughTopology_ne`, `sorgenfreyExample7Beta`, `counterexample_example7_not_basis`,
  `sorgenfreyHalfStarHull`, `sorgenfreyHalfStarHullBasis`,
  `isTopologicalBasis_sorgenfreyHalf_starHulls`.
- Section 4, Ex. 8 & Remark 4: `fixedPointTopology`, `isOpen_fixedPointTopology_iff`,
  `fixedPointRoughFamily`, `fixedPointRoughFamily_apply`,
  `roughTopology_discrete_fixedPointRoughFamily`,
  `lt_roughTopology_of_exists_isOpen_not_isRoughOpen`,
  `continuous_roughTopology_iff_isRoughContinuous_bot`,
  `continuous_roughTopology_imp_isRoughContinuous_bot`.
- Section 4, Thm. 4.1: `roughTopology_mono_topologicalSpace`,
  `roughTopology_mono_roughFamily`, `roughTopology_discrete_top`.
- Section 4, Thm. 4.2: `roughHull`, `subset_roughHull`, `apply_subset_roughHull`,
  `roughHull_subset_of_subset_of_forall`, `isRoughOpen_roughHull_of_isOpen`,
  `isRoughOpen_roughHull_singleton`, `alexandrovDiscrete_roughTopology_of_isOpen`,
  `firstCountableTopology_roughTopology_of_isOpen`, `thm4_2ProofCounterexampleFamily`,
  `counterexample_thm4_2_proof_candidate`, `secondCountableTopology_roughTopology_of_isOpen`,
  `realTwoAbsRoughFamily`, `counterexample_thm4_2_real_twoAbs`, `intCollapseRoughFamily`,
  `counterexample_thm4_2_without_open_fibers`.
- Section 4, Thm. 4.3: `IsRoughSeqLim.tendsto_roughTopology`,
  `sorgenfreyAlternatingSeq`, `counterexample_thm4_3_converse_sorgenfrey`.
- Section 4, Thm. 4.4, Cor. 3, Thm. 4.5, Cor. 4 & Open Question: `not_t2Space_roughTopology`,
  `not_t3Space_not_t4Space_not_metrizableSpace_roughTopology`,
  `exists_roughTopology_discrete_eq_iff_alexandrovDiscrete`,
  `exists_ne_bot_roughTopology_discrete_eq_iff`,
  `not_t2Space_imp_no_ne_bot_roughTopology_discrete_eq`, `cofiniteTopology`,
  `counterexample_thm4_5_cofinite_nat`, `answer_open_question_real_cofinite`.
- Section 4, Thm. 4.6, Thm. 4.7, Thm. 4.8:
  `compactSpace_roughTopology`, `connectedSpace_roughTopology`, `natIciRoughFamily`,
  `counterexample_thm4_6_compact_nat_discrete`, `sorgenfreyTwoAbsRoughFamily`,
  `counterexample_thm4_6_connected_sorgenfrey`, `compactSpace_roughTopology_iff_fip`,
  `connectedSpace_roughTopology_iff_clopen`, `isRoughContinuous_iff_continuous_roughTopology`,
  `isRoughHomeomorph_iff_isHomeomorph_roughTopology`,
  `RoughHomeomorph.equivHomeomorphRoughTopology`,
  `areRoughHomeomorphic_iff_nonempty_homeomorph_roughTopology`.

## Formalization Notes

- **Example 7**: $\beta^{\mathscr{F}}$ is not a basis for
  $\mathbb{R}_{\ell}^{\mathscr{F}}$ (`counterexample_example7_not_basis`); forward-halving
  dyadic star hulls form a genuine basis (`isTopologicalBasis_sorgenfreyHalf_starHulls`).
- **Theorem 4.2**: $\beta_N^x \cup F_x$ need not be a $\tau^{\mathscr{F}}$-nhd
  (`counterexample_thm4_2_proof_candidate`), though $\tau^{\mathscr{F}}$ is Alexandrov-discrete
  and first-countable (`alexandrovDiscrete_roughTopology_of_isOpen`,
  `firstCountableTopology_roughTopology_of_isOpen`). Second-countability transfers whenever every
  $F_x$ is open (`secondCountableTopology_roughTopology_of_isOpen`,
  `counterexample_thm4_2_real_twoAbs`), but fails without open fibers
  (`counterexample_thm4_2_without_open_fibers`).
- **Theorem 4.5 & Corollary 4**: Non-$T_2$ does not suffice for $\tau =
  \tau_{\mathrm{disc}}^{\mathscr{F}}$; the exact condition is Alexandrov discreteness
  (`exists_roughTopology_discrete_eq_iff_alexandrovDiscrete`,
  `counterexample_thm4_5_cofinite_nat`).
- **Theorem 4.6**: On $\mathbb{R}_{\ell}$ with $\mathcal{G}(x) = \{x, 2|x|\}$,
  $(0, \infty)$ is also $\mathcal{G}$-open, while $\mathbb{R}_{\ell}^{\mathcal{G}}$ remains
  connected (`counterexample_thm4_6_connected_sorgenfrey`).
-/

public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2607_22018

/-! ### Definition 4.1: Rough topology induced by rough open sets -/

section RoughTopologyDef

variable {X : Type*} [TopologicalSpace X]

/-- The **rough topology** $\tau^{\mathscr{F}}$ induced on `(X, τ)` by a rough family `ℱ`,
whose open sets are the `ℱ`-open subsets of `X`. -/
abbrev roughTopology (ℱ : RoughFamily X) : TopologicalSpace X where
  IsOpen := IsRoughOpen ℱ
  isOpen_univ := isRoughOpen_univ ℱ
  isOpen_inter _ _ hA hB := hA.inter hB
  isOpen_sUnion _ h𝒮 := IsRoughOpen.sUnion h𝒮

/-- Open sets in `roughTopology ℱ` are precisely the `ℱ`-open sets. -/
@[simp] theorem isOpen_roughTopology_iff {ℱ : RoughFamily X} {U : Set X} :
    @IsOpen X (roughTopology ℱ) U ↔ IsRoughOpen ℱ U := Iff.rfl

private lemma isClosed_iff_isOpen_compl_of {α : Type*} {t : TopologicalSpace α} {A : Set α} :
    @IsClosed α t A ↔ @IsOpen α t Aᶜ := by
  let _ : TopologicalSpace α := t; exact isOpen_compl_iff.symm

/-- Closed sets in `roughTopology ℱ` are precisely the `ℱ`-closed sets. -/
@[simp] theorem isClosed_roughTopology_iff {ℱ : RoughFamily X} {A : Set X} :
    @IsClosed X (roughTopology ℱ) A ↔ IsRoughClosed ℱ A := by
  rw [isClosed_iff_isOpen_compl_of, isOpen_roughTopology_iff, isRoughClosed_iff_isRoughOpen_compl]

/-- At the singleton rough family `⊥`, `roughTopology ⊥` equals the original topology. -/
@[simp] theorem roughTopology_bot :
    roughTopology (⊥ : RoughFamily X) = ‹TopologicalSpace X› := by
  ext U; simp

/-- At the universal rough family `⊤`, `roughTopology ⊤` is the indiscrete topology `⊤`. -/
@[simp] theorem roughTopology_top :
    roughTopology (⊤ : RoughFamily X) = ⊤ := by
  ext U; change IsRoughOpen (⊤ : RoughFamily X) U ↔ @IsOpen X ⊤ U
  rw [isRoughOpen_top_iff, isOpen_top_iff]

/-- `roughTopology ℱ` is coarser than the original topology
(`‹TopologicalSpace X› ≤ roughTopology ℱ`). -/
theorem le_roughTopology (ℱ : RoughFamily X) :
    ‹TopologicalSpace X› ≤ roughTopology ℱ :=
  fun _ hU ↦ hU.isOpen

/-- On any $T_1$ space, `roughTopology ℱ` is strictly coarser than the original topology whenever
`ℱ ≠ ⊥`. -/
theorem lt_roughTopology_of_t1Space [T1Space X] {ℱ : RoughFamily X} (hℱ : ℱ ≠ ⊥) :
    ‹TopologicalSpace X› < roughTopology ℱ := by
  refine lt_of_le_of_ne (le_roughTopology ℱ) fun heq ↦ ?_
  rcases RoughFamily.ne_bot_iff.mp hℱ with ⟨z, a, ha, haz⟩
  have hop : IsRoughOpen ℱ ({a}ᶜ : Set X) := by
    change @IsOpen X (roughTopology ℱ) ({a}ᶜ : Set X); rw [← heq]; exact isOpen_compl_singleton
  exact hop.subset_of_mem (mem_compl_singleton_iff.mpr haz.symm) ha rfl

end RoughTopologyDef

/-! ### Example 7: Sorgenfrey line with $x \mapsto \{x, x / 2\}$ -/

section Example7

open TopologicalSpace.SorgenfreyLine

private lemma mem_sorgenfreyIco_real_iff {x : SorgenfreyLine} {a b : ℝ} :
    x ∈ Set.Ico (ofReal a) (ofReal b) ↔ a ≤ x.toReal ∧ x.toReal < b := by
  rw [Set.mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]

private lemma mem_sorgenfreyIoo_real_iff {x : SorgenfreyLine} {a b : ℝ} :
    x ∈ Set.Ioo (ofReal a) (ofReal b) ↔ a < x.toReal ∧ x.toReal < b := by
  rw [Set.mem_Ioo, ← toReal_lt_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]

private lemma isOpen_sorgenfrey_Ioo_real (a b : ℝ) :
    IsOpen (Set.Ioo (ofReal a) (ofReal b)) := by
  have hpre : Set.Ioo (ofReal a) (ofReal b) = SorgenfreyLine.toReal ⁻¹' Set.Ioo a b := by
    ext x; rw [mem_sorgenfreyIoo_real_iff, mem_preimage, Set.mem_Ioo]
  rw [hpre]; exact isOpen_Ioo.preimage SorgenfreyLine.continuous_toReal

private lemma isRoughOpen_sorgenfreyHalf_Ioo_of_nonpos_nonneg {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ioo (ofReal l) (ofReal r)) := by
  rw [isRoughOpen_iff]; refine ⟨isOpen_sorgenfrey_Ioo_real l r, fun x hx ↦ ?_⟩
  rw [sorgenfreyHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
  rw [mem_sorgenfreyIoo_real_iff] at hx
  rw [mem_sorgenfreyIoo_real_iff, mem_sorgenfreyIoo_real_iff, toReal_ofReal]
  exact ⟨hx, ⟨by linarith, by linarith⟩⟩

private lemma isRoughOpen_sorgenfreyHalf_Ico_of_nonpos_nonneg {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ico (ofReal l) (ofReal r)) := by
  rw [isRoughOpen_iff]; refine ⟨SorgenfreyLine.isOpen_Ico _ _, fun x hx ↦ ?_⟩
  rw [sorgenfreyHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
  rw [mem_sorgenfreyIco_real_iff] at hx
  rw [mem_sorgenfreyIco_real_iff, mem_sorgenfreyIco_real_iff, toReal_ofReal]
  exact ⟨hx, ⟨by linarith, by linarith⟩⟩

/-- Each open interval `(-a, 0)` is `sorgenfreyHalfRoughFamily`-open. -/
theorem isRoughOpen_sorgenfreyHalf_Ioo_neg_zero (a : ℝ) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ioo (ofReal (-a)) (ofReal 0)) := by
  by_cases ha : 0 < a
  · exact isRoughOpen_sorgenfreyHalf_Ioo_of_nonpos_nonneg (by linarith) le_rfl
  · rw [show Set.Ioo (ofReal (-a)) (ofReal 0) = ∅ from Set.Ioo_eq_empty (by
      rw [← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]; linarith)]
    exact isRoughOpen_empty _

/-- Each open interval `(0, a)` is `sorgenfreyHalfRoughFamily`-open. -/
theorem isRoughOpen_sorgenfreyHalf_Ioo_zero_pos (a : ℝ) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ioo (ofReal 0) (ofReal a)) := by
  by_cases ha : 0 < a
  · exact isRoughOpen_sorgenfreyHalf_Ioo_of_nonpos_nonneg le_rfl ha.le
  · rw [show Set.Ioo (ofReal 0) (ofReal a) = ∅ from Set.Ioo_eq_empty (by
      rw [← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]; linarith)]
    exact isRoughOpen_empty _

/-- Each half-open interval `[-a, 0)` (`a > 0`) is `sorgenfreyHalfRoughFamily`-open. -/
theorem isRoughOpen_sorgenfreyHalf_Ico_neg_zero {a : ℝ} (ha : 0 < a) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ico (ofReal (-a)) (ofReal 0)) :=
  isRoughOpen_sorgenfreyHalf_Ico_of_nonpos_nonneg (by linarith) le_rfl

/-- Each half-open interval `[0, a)` (`a > 0`) is `sorgenfreyHalfRoughFamily`-open. -/
theorem isRoughOpen_sorgenfreyHalf_Ico_zero_pos {a : ℝ} (ha : 0 < a) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ico (ofReal 0) (ofReal a)) :=
  isRoughOpen_sorgenfreyHalf_Ico_of_nonpos_nonneg le_rfl ha.le

/-- Each half-open interval `[-a, b)` (`a, b > 0`) is `sorgenfreyHalfRoughFamily`-open. -/
theorem isRoughOpen_sorgenfreyHalf_Ico_neg_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ico (ofReal (-a)) (ofReal b)) :=
  isRoughOpen_sorgenfreyHalf_Ico_of_nonpos_nonneg (by linarith) hb.le

/-- Each open interval `(-a, b)` (`a, b > 0`) is `sorgenfreyHalfRoughFamily`-open. -/
theorem isRoughOpen_sorgenfreyHalf_Ioo_neg_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ioo (ofReal (-a)) (ofReal b)) :=
  isRoughOpen_sorgenfreyHalf_Ioo_of_nonpos_nonneg (by linarith) hb.le

/-- The rough interior of `[1, 2)` in `SorgenfreyLine` under `x ↦ {x, x / 2}` is empty. -/
theorem roughInterior_sorgenfreyHalf_Ico_one_two :
    roughInterior sorgenfreyHalfRoughFamily (Set.Ico (ofReal 1) (ofReal 2)) = ∅ := by
  ext x
  rw [mem_roughInterior_iff_subset_interior,
    (SorgenfreyLine.isOpen_Ico (ofReal 1) (ofReal 2)).interior_eq,
    sorgenfreyHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff,
    mem_sorgenfreyIco_real_iff, mem_sorgenfreyIco_real_iff, toReal_ofReal,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, h₂⟩, ⟨h₃, _⟩⟩; linarith

/-- `[1, 2)` is open in `SorgenfreyLine` but not `sorgenfreyHalfRoughFamily`-open. -/
theorem not_isRoughOpen_sorgenfreyHalf_Ico_one_two :
    IsOpen (Set.Ico (ofReal 1) (ofReal 2)) ∧
      ¬ IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ico (ofReal 1) (ofReal 2)) := by
  refine ⟨SorgenfreyLine.isOpen_Ico _ _, fun hop ↦ ?_⟩
  have heq : (∅ : Set SorgenfreyLine) = Set.Ico (ofReal 1) (ofReal 2) :=
    roughInterior_sorgenfreyHalf_Ico_one_two.symm.trans hop
  have hmem : ofReal 1 ∈ Set.Ico (ofReal 1) (ofReal 2) :=
    mem_sorgenfreyIco_real_iff.mpr ⟨le_rfl, by norm_num⟩
  rw [← heq] at hmem; exact hmem

/-- `roughTopology sorgenfreyHalfRoughFamily` is strictly coarser than `SorgenfreyLine`. -/
theorem sorgenfrey_lt_roughTopology :
    SorgenfreyLine.instTopologicalSpace < roughTopology sorgenfreyHalfRoughFamily := by
  refine lt_of_le_of_ne (le_roughTopology sorgenfreyHalfRoughFamily) fun heq ↦ ?_
  have hop : @IsOpen SorgenfreyLine (roughTopology sorgenfreyHalfRoughFamily)
      (Set.Ico (ofReal 1) (ofReal 2)) := by
    rw [← heq]; exact SorgenfreyLine.isOpen_Ico _ _
  exact not_isRoughOpen_sorgenfreyHalf_Ico_one_two.2 hop

/-- `roughTopology sorgenfreyHalfRoughFamily` differs from `SorgenfreyLine`. -/
theorem sorgenfrey_roughTopology_ne :
    roughTopology sorgenfreyHalfRoughFamily ≠ SorgenfreyLine.instTopologicalSpace :=
  sorgenfrey_lt_roughTopology.ne'

/-- The six-family collection $\beta^{\mathscr{F}}$ stated in Example 7 of the paper. -/
def sorgenfreyExample7Beta : Set (Set SorgenfreyLine) :=
  {U | (∃ a : ℝ, 0 < a ∧ U = Set.Ioo (ofReal (-a)) (ofReal 0)) ∨
       (∃ a : ℝ, 0 < a ∧ U = Set.Ioo (ofReal 0) (ofReal a)) ∨
       (∃ a : ℝ, 0 < a ∧ U = Set.Ico (ofReal (-a)) (ofReal 0)) ∨
       (∃ a : ℝ, 0 < a ∧ U = Set.Ico (ofReal 0) (ofReal a)) ∨
       (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ U = Set.Ico (ofReal (-a)) (ofReal b)) ∨
       (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ U = Set.Ioo (ofReal (-a)) (ofReal b))}

private lemma mem_sorgenfreyExample7Beta_imp_negThree_mem {B : Set SorgenfreyLine}
    (hB : B ∈ sorgenfreyExample7Beta) (h4 : ofReal (-4) ∈ B) :
    ofReal (-3) ∈ B := by
  rcases hB with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ |
      ⟨a, _, rfl⟩ | ⟨a, b, _, _, rfl⟩ | ⟨a, b, _, _, rfl⟩
  all_goals first
    | (rw [mem_sorgenfreyIoo_real_iff, toReal_ofReal] at h4 ⊢; exact ⟨by linarith, by linarith⟩)
    | (rw [mem_sorgenfreyIco_real_iff, toReal_ofReal] at h4 ⊢; exact ⟨by linarith, by linarith⟩)

private lemma not_isTopologicalBasis_of_not_nhds {α : Type*} {t : TopologicalSpace α}
    {B : Set (Set α)} (U : Set α) (hU : @IsOpen α t U) (x : α) (hx : x ∈ U)
    (hno : ∀ b ∈ B, x ∈ b → ¬ b ⊆ U) :
    ¬ @IsTopologicalBasis α t B := by
  let _ : TopologicalSpace α := t
  intro hbasis
  rcases hbasis.isOpen_iff.mp hU x hx with ⟨b, hb, hxb, hbU⟩
  exact hno b hb hxb hbU

/-- Erratum witness for Example 7: the dyadic star union
$U = \bigcup_{k : \mathbb{N}} [-4 / 2^k, -3 / 2^k)$ is `sorgenfreyHalfRoughFamily`-open and
contains `-4`, yet contains no member of $\beta^{\mathscr{F}}$ containing `-4`. -/
theorem counterexample_example7_not_basis :
    let U : Set SorgenfreyLine :=
      ⋃ k : ℕ, Set.Ico (ofReal (-4 / (2 : ℝ) ^ k)) (ofReal (-3 / (2 : ℝ) ^ k))
    IsRoughOpen sorgenfreyHalfRoughFamily U ∧
      ofReal (-4) ∈ U ∧
      (∀ B ∈ sorgenfreyExample7Beta, ofReal (-4) ∈ B → ¬ B ⊆ U) ∧
      ¬ @IsTopologicalBasis SorgenfreyLine
          (roughTopology sorgenfreyHalfRoughFamily) sorgenfreyExample7Beta := by
  intro U
  have hUopen : IsRoughOpen sorgenfreyHalfRoughFamily U := by
    rw [isRoughOpen_iff]
    refine ⟨isOpen_iUnion fun k ↦ SorgenfreyLine.isOpen_Ico _ _, fun x hx ↦ ?_⟩
    rcases mem_iUnion.mp hx with ⟨k, hxk⟩
    rw [mem_sorgenfreyIco_real_iff] at hxk
    rw [sorgenfreyHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
    refine ⟨hx, mem_iUnion.mpr ⟨k + 1, mem_sorgenfreyIco_real_iff.mpr ?_⟩⟩
    rw [toReal_ofReal, pow_succ, ← div_div, ← div_div]
    exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
  have h4 : ofReal (-4) ∈ U := by
    refine mem_iUnion.mpr ⟨0, mem_sorgenfreyIco_real_iff.mpr ?_⟩
    rw [toReal_ofReal, pow_zero]; norm_num
  have h3 : ofReal (-3) ∉ U := by
    intro h3mem
    rcases mem_iUnion.mp h3mem with ⟨k, h3k⟩
    rw [mem_sorgenfreyIco_real_iff, toReal_ofReal] at h3k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num at h3k
    · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)
        simpa using h2
      have hdiv : (-2 : ℝ) ≤ -4 / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith [h3k.1]
  have hnoB : ∀ B ∈ sorgenfreyExample7Beta, ofReal (-4) ∈ B → ¬ B ⊆ U :=
    fun B hB h4B hsub ↦ h3 (hsub (mem_sorgenfreyExample7Beta_imp_negThree_mem hB h4B))
  exact ⟨hUopen, h4, hnoB, not_isTopologicalBasis_of_not_nhds U hUopen (ofReal (-4)) h4 hnoB⟩

/-- Forward-halving dyadic star hull $\bigcup_{k : \mathbb{N}} [x / 2^k, y / 2^k)$ of $[x, y)$ in
`SorgenfreyLine`. -/
noncomputable def sorgenfreyHalfStarHull (x y : ℝ) : Set SorgenfreyLine :=
  ⋃ k : ℕ, Set.Ico (ofReal (x / (2 : ℝ) ^ k)) (ofReal (y / (2 : ℝ) ^ k))

/-- Genuine topological basis for `@roughTopology SorgenfreyLine _ sorgenfreyHalfRoughFamily`,
consisting of forward-halving dyadic star hulls of nonempty half-open intervals `[x, y)`. -/
def sorgenfreyHalfStarHullBasis : Set (Set SorgenfreyLine) :=
  {U | ∃ x y : ℝ, x < y ∧ U = sorgenfreyHalfStarHull x y}

private lemma isRoughOpen_sorgenfreyHalfStarHull (x y : ℝ) :
    IsRoughOpen sorgenfreyHalfRoughFamily (sorgenfreyHalfStarHull x y) := by
  rw [isRoughOpen_iff]
  refine ⟨isOpen_iUnion fun k ↦ SorgenfreyLine.isOpen_Ico _ _, fun z hz ↦ ?_⟩
  rcases mem_iUnion.mp hz with ⟨k, hzk⟩
  rw [mem_sorgenfreyIco_real_iff] at hzk
  rw [sorgenfreyHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
  refine ⟨hz, mem_iUnion.mpr ⟨k + 1, mem_sorgenfreyIco_real_iff.mpr ?_⟩⟩
  rw [toReal_ofReal, pow_succ, ← div_div, ← div_div]
  exact ⟨by linarith [hzk.1], by linarith [hzk.2]⟩

private lemma sorgenfreyHalfStarHull_subset_of_isRoughOpen {U : Set SorgenfreyLine}
    (hU : IsRoughOpen sorgenfreyHalfRoughFamily U) {x y : ℝ}
    (hIco : Set.Ico (ofReal x) (ofReal y) ⊆ U) :
    sorgenfreyHalfStarHull x y ⊆ U := by
  refine iUnion_subset fun k ↦ ?_
  induction k with
  | zero => simpa using hIco
  | succ k ih =>
    intro w hw
    rw [mem_sorgenfreyIco_real_iff, pow_succ, ← div_div, ← div_div] at hw
    let p : SorgenfreyLine := ofReal (2 * w.toReal)
    have hp : p ∈ Set.Ico (ofReal (x / (2 : ℝ) ^ k)) (ofReal (y / (2 : ℝ) ^ k)) := by
      rw [mem_sorgenfreyIco_real_iff, toReal_ofReal]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hw_eq : ofReal (p.toReal / 2) = w := by apply SorgenfreyLine.ext; simp [p]
    have hmem : w ∈ sorgenfreyHalfRoughFamily p := by
      rw [sorgenfreyHalfRoughFamily_apply, hw_eq]; simp
    exact hU.subset_of_mem (ih hp) hmem

/-- Repair for Example 7: forward-halving star hulls form a topological basis
for `@roughTopology SorgenfreyLine _ sorgenfreyHalfRoughFamily`. -/
theorem isTopologicalBasis_sorgenfreyHalf_starHulls :
    @IsTopologicalBasis SorgenfreyLine
      (roughTopology sorgenfreyHalfRoughFamily) sorgenfreyHalfStarHullBasis := by
  refine @isTopologicalBasis_of_isOpen_of_nhds SorgenfreyLine
    (roughTopology sorgenfreyHalfRoughFamily) sorgenfreyHalfStarHullBasis ?_ ?_
  · rintro _ ⟨x, y, _, rfl⟩; exact isRoughOpen_sorgenfreyHalfStarHull x y
  · intro z U hz hU
    have hU' : IsRoughOpen sorgenfreyHalfRoughFamily U := hU
    rcases SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hU'.isOpen z hz with ⟨b, hzb, hsub⟩
    refine ⟨sorgenfreyHalfStarHull z.toReal b.toReal, ⟨z.toReal, b.toReal, hzb, rfl⟩, ?_, ?_⟩
    · refine mem_iUnion.mpr ⟨0, mem_sorgenfreyIco_real_iff.mpr ?_⟩
      rw [pow_zero, div_one, div_one]; exact ⟨le_rfl, hzb⟩
    · refine sorgenfreyHalfStarHull_subset_of_isRoughOpen hU' ?_
      simpa [ofReal_toReal] using hsub

end Example7

/-! ### Example 8 & Remark 4: Fixed-point topology and comparison properties -/

section Example8AndRemark4

/-- The **fixed-point topology** $\tau_a = \{A \subseteq X \mid A = \emptyset \lor a \in A\}$
on `X` with focal point `a : X`. -/
abbrev fixedPointTopology {X : Type*} (a : X) : TopologicalSpace X where
  IsOpen A := A = ∅ ∨ a ∈ A
  isOpen_univ := Or.inr (mem_univ a)
  isOpen_inter A B hA hB := by
    rcases hA with rfl | haA; · exact Or.inl (empty_inter B)
    rcases hB with rfl | haB; · exact Or.inl (inter_empty A)
    exact Or.inr ⟨haA, haB⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    by_cases hex : ∃ A ∈ 𝒮, a ∈ A
    · rcases hex with ⟨A, hA𝒮, haA⟩; exact Or.inr ⟨A, hA𝒮, haA⟩
    · push Not at hex
      exact Or.inl (sUnion_eq_empty.mpr fun A hA𝒮 ↦ (h𝒮 A hA𝒮).resolve_right (hex A hA𝒮))

/-- Open sets in `fixedPointTopology a` are `∅` and the sets containing `a`. -/
@[simp] theorem isOpen_fixedPointTopology_iff {X : Type*} {a : X} {A : Set X} :
    @IsOpen X (fixedPointTopology a) A ↔ A = ∅ ∨ a ∈ A := Iff.rfl

/-- The fixed-point rough family `x ↦ {a, x}` on `X`. -/
@[expose]
def fixedPointRoughFamily {X : Type*} (a : X) : RoughFamily X where
  toFun x := {a, x}
  mem_self x := by simp

/-- Pointwise evaluation of `fixedPointRoughFamily`. -/
@[simp, grind =] lemma fixedPointRoughFamily_apply {X : Type*} (a x : X) :
    fixedPointRoughFamily a x = {a, x} := rfl

private lemma isRoughOpen_discrete_iff' {α : Type*} {ℱ : RoughFamily α} {A : Set α} :
    @IsRoughOpen α ⊥ ℱ A ↔ ∀ x ∈ A, ℱ x ⊆ A := by
  rw [@isRoughOpen_iff α ⊥ ℱ A]
  exact and_iff_right (@isOpen_discrete α ⊥ (@DiscreteTopology.mk α ⊥ rfl) A)

/-- Example 8: on any discrete space `(X, ⊥)`, `roughTopology` for `x ↦ {a, x}` coincides with
the fixed-point topology `fixedPointTopology a`. -/
theorem roughTopology_discrete_fixedPointRoughFamily {X : Type*} (a : X) :
    @roughTopology X ⊥ (fixedPointRoughFamily a) = fixedPointTopology a := by
  ext A
  rw [@isOpen_roughTopology_iff X ⊥, isRoughOpen_discrete_iff', isOpen_fixedPointTopology_iff]
  constructor
  · intro h
    by_cases hA : A = ∅
    · exact Or.inl hA
    · rcases nonempty_iff_ne_empty.mpr hA with ⟨x, hxA⟩
      exact Or.inr ((h x hxA) (mem_insert a {x}))
  · rintro (rfl | haA) x hx
    · exact False.elim hx
    · rw [fixedPointRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
      exact ⟨haA, hx⟩

/-- Remark 4(i): if some open set in `(X, τ)` fails to be `ℱ`-open, then `roughTopology ℱ` is
strictly coarser than `τ`. -/
theorem lt_roughTopology_of_exists_isOpen_not_isRoughOpen {X : Type*} [TopologicalSpace X]
    {ℱ : RoughFamily X} (h : ∃ U : Set X, IsOpen U ∧ ¬ IsRoughOpen ℱ U) :
    ‹TopologicalSpace X› < roughTopology ℱ := by
  refine lt_of_le_of_ne (le_roughTopology ℱ) fun heq ↦ ?_
  rcases h with ⟨U, hU, hnot⟩
  have hU' : @IsOpen X (roughTopology ℱ) U := by rwa [← heq]
  exact hnot hU'

/-- Remark 4(ii): continuity into `(Y, roughTopology ℒ)` is equivalent to `(⊥, ℒ)`-rough
continuity. -/
theorem continuous_roughTopology_iff_isRoughContinuous_bot {X Y : Type*}
    [τ : TopologicalSpace X] [TopologicalSpace Y] {ℒ : RoughFamily Y} {f : X → Y} :
    @Continuous X Y τ (roughTopology ℒ) f ↔ IsRoughContinuous (⊥ : RoughFamily X) ℒ f := by
  rw [@continuous_def X Y τ (roughTopology ℒ), isRoughContinuous_iff]
  simp only [isRoughOpen_bot_iff]
  rfl

/-- Remark 4(ii), self-map specialization: any continuous map `(X, τ) → (X, roughTopology ℱ)` is
`(⊥, ℱ)`-rough continuous. -/
theorem continuous_roughTopology_imp_isRoughContinuous_bot {X : Type*}
    [τ : TopologicalSpace X] {ℱ : RoughFamily X} {f : X → X}
    (hf : @Continuous X X τ (roughTopology ℱ) f) :
    IsRoughContinuous (⊥ : RoughFamily X) ℱ f :=
  continuous_roughTopology_iff_isRoughContinuous_bot.mp hf

end Example8AndRemark4

/-! ### Theorem 4.1: Monotonicity in topology and rough family -/

section Theorem4_1

/-- Theorem 4.1(i): if `ζ ≤ τ`, then `@roughTopology X ζ ℱ ≤ @roughTopology X τ ℱ`. -/
theorem roughTopology_mono_topologicalSpace {X : Type*} {ζ τ : TopologicalSpace X} (h : ζ ≤ τ)
    (ℱ : RoughFamily X) :
    @roughTopology X ζ ℱ ≤ @roughTopology X τ ℱ :=
  fun _ hU ↦ IsRoughOpen.mono_topologicalSpace h hU

/-- Theorem 4.1(ii): if `ℱ ≤ ℛ`, then `roughTopology ℱ ≤ roughTopology ℛ`. -/
theorem roughTopology_mono_roughFamily {X : Type*} [TopologicalSpace X]
    {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) :
    roughTopology ℱ ≤ roughTopology ℛ :=
  fun _ hU ↦ IsRoughOpen.antitone_roughFamily h hU

/-- On a discrete space `(X, ⊥)`, the universal rough family `⊤` induces `⊤`. -/
theorem roughTopology_discrete_top (X : Type*) :
    @roughTopology X ⊥ ⊤ = ⊤ :=
  @roughTopology_top X ⊥

end Theorem4_1

/-! ### Theorem 4.2: Countability axioms and sharp counterexamples -/

section Theorem4_2

/-- The $\mathscr{F}$-hull of `S ⊆ X`, obtained by closing `S` under all finite iterations of
$T \mapsto \bigcup_{x \in T} \mathscr{F}(x)$. -/
def roughHull {X : Type*} (ℱ : RoughFamily X) (S : Set X) : Set X :=
  ⋃ k : ℕ, Nat.iterate (fun T : Set X ↦ ⋃ x ∈ T, ℱ x) k S

/-- Every subset `S` is contained in `roughHull ℱ S`. -/
theorem subset_roughHull {X : Type*} (ℱ : RoughFamily X) (S : Set X) :
    S ⊆ roughHull ℱ S :=
  subset_iUnion (fun k : ℕ ↦ Nat.iterate (fun T : Set X ↦ ⋃ x ∈ T, ℱ x) k S) 0

/-- `roughHull ℱ S` is saturated under `ℱ`: `y ∈ roughHull ℱ S → ℱ y ⊆ roughHull ℱ S`. -/
theorem apply_subset_roughHull {X : Type*} (ℱ : RoughFamily X) (S : Set X) {y : X}
    (hy : y ∈ roughHull ℱ S) :
    ℱ y ⊆ roughHull ℱ S := by
  rcases mem_iUnion.mp hy with ⟨k, hyk⟩
  have hsub : ℱ y ⊆ ⋃ x ∈ Nat.iterate (fun T : Set X ↦ ⋃ z ∈ T, ℱ z) k S, ℱ x :=
    fun _ hz ↦ mem_biUnion hyk hz
  refine hsub.trans ?_
  rw [← Function.iterate_succ_apply' (fun T : Set X ↦ ⋃ x ∈ T, ℱ x) k S]
  exact subset_iUnion (fun m : ℕ ↦ Nat.iterate (fun T : Set X ↦ ⋃ x ∈ T, ℱ x) m S) (k + 1)

/-- `roughHull ℱ S` is contained in every `ℱ`-saturated superset `U` of `S`. -/
theorem roughHull_subset_of_subset_of_forall {X : Type*} {ℱ : RoughFamily X} {S U : Set X}
    (hSU : S ⊆ U) (hU : ∀ x ∈ U, ℱ x ⊆ U) :
    roughHull ℱ S ⊆ U := by
  refine iUnion_subset fun k ↦ ?_
  induction k with
  | zero => exact hSU
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact iUnion₂_subset fun x hx ↦ hU x (ih hx)

/-- If every fiber `ℱ x` is open, then `roughHull ℱ S` is `ℱ`-open whenever `S` is open. -/
theorem isRoughOpen_roughHull_of_isOpen {X : Type*} [TopologicalSpace X] {ℱ : RoughFamily X}
    (hopen : ∀ x : X, IsOpen (ℱ x)) (S : Set X) (hS : IsOpen S) :
    IsRoughOpen ℱ (roughHull ℱ S) := by
  rw [isRoughOpen_iff]
  refine ⟨isOpen_iUnion fun k ↦ ?_, fun _ hy ↦ apply_subset_roughHull ℱ S hy⟩
  induction k with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isOpen_biUnion fun x _ ↦ hopen x

private lemma roughHull_singleton_eq_roughHull_apply {X : Type*} (ℱ : RoughFamily X) (x : X) :
    roughHull ℱ {x} = roughHull ℱ (ℱ x) := by
  refine Subset.antisymm ?_ ?_
  · refine roughHull_subset_of_subset_of_forall
      ((singleton_subset_iff.mpr (ℱ.mem_self x)).trans (subset_roughHull ℱ (ℱ x)))
      (fun _ hy ↦ apply_subset_roughHull ℱ (ℱ x) hy)
  · refine roughHull_subset_of_subset_of_forall ?_ (fun _ hy ↦ apply_subset_roughHull ℱ {x} hy)
    have h1 : ℱ x ⊆ Nat.iterate (fun T : Set X ↦ ⋃ z ∈ T, ℱ z) 1 {x} := by simp [Nat.iterate]
    exact h1.trans
      (subset_iUnion (fun k : ℕ ↦ Nat.iterate (fun T : Set X ↦ ⋃ z ∈ T, ℱ z) k {x}) 1)

/-- If every fiber `ℱ x` is open, then `roughHull ℱ {x}` is `ℱ`-open. -/
theorem isRoughOpen_roughHull_singleton {X : Type*} [TopologicalSpace X] {ℱ : RoughFamily X}
    (hopen : ∀ x : X, IsOpen (ℱ x)) (x : X) :
    IsRoughOpen ℱ (roughHull ℱ {x}) := by
  rw [roughHull_singleton_eq_roughHull_apply]
  exact isRoughOpen_roughHull_of_isOpen hopen (ℱ x) (hopen x)

/-- Theorem 4.2 (strengthened): if every fiber `ℱ x` is open in `(X, τ)`, then
`(X, roughTopology ℱ)` is Alexandrov-discrete. -/
theorem alexandrovDiscrete_roughTopology_of_isOpen {X : Type*} [TopologicalSpace X]
    {ℱ : RoughFamily X} (hopen : ∀ x : X, IsOpen (ℱ x)) :
    @AlexandrovDiscrete X (roughTopology ℱ) := by
  refine @AlexandrovDiscrete.mk X (roughTopology ℱ) fun 𝒮 h𝒮 ↦ ?_
  change IsRoughOpen ℱ (⋂₀ 𝒮)
  rw [isRoughOpen_iff]
  have hsat : ∀ x ∈ ⋂₀ 𝒮, ℱ x ⊆ ⋂₀ 𝒮 :=
    fun x hx ↦ subset_sInter fun U hU𝒮 ↦ (h𝒮 U hU𝒮).subset_of_mem (hx U hU𝒮)
  refine ⟨isOpen_iff_forall_mem_open.mpr fun x hx ↦
    ⟨ℱ x, hsat x hx, hopen x, ℱ.mem_self x⟩, hsat⟩

/-- Theorem 4.2(i): if every fiber `ℱ x` is open in `(X, τ)`, then `(X, roughTopology ℱ)` is
first-countable. -/
theorem firstCountableTopology_roughTopology_of_isOpen {X : Type*} [TopologicalSpace X]
    {ℱ : RoughFamily X} (hopen : ∀ x : X, IsOpen (ℱ x)) :
    @FirstCountableTopology X (roughTopology ℱ) :=
  @AlexandrovDiscrete.toFirstCountable X (roughTopology ℱ)
    (alexandrovDiscrete_roughTopology_of_isOpen hopen)

/-- Rough family on `ℝ` sending `0 ↦ (-1, 1)` and `x ≠ 0 ↦ Set.univ`. -/
noncomputable def thm4_2ProofCounterexampleFamily : RoughFamily ℝ where
  toFun x := if x = 0 then Set.Ioo (-1) 1 else Set.univ
  mem_self x := by by_cases hx : x = 0 <;> simp [hx]

/-- Erratum witness for the proof step of Theorem 4.2: `Metric.ball 0 1 ∪ F 0` is
not a neighborhood of `0` in `roughTopology thm4_2ProofCounterexampleFamily`. -/
theorem counterexample_thm4_2_proof_candidate :
    (∀ x : ℝ, IsOpen (thm4_2ProofCounterexampleFamily x)) ∧
      Metric.ball (0 : ℝ) 1 ∪ thm4_2ProofCounterexampleFamily 0 = Set.Ioo (-1 : ℝ) 1 ∧
      Set.Ioo (-1 : ℝ) 1 ∉
        @nhds ℝ (roughTopology thm4_2ProofCounterexampleFamily) 0 := by
  have hopen : ∀ x : ℝ, IsOpen (thm4_2ProofCounterexampleFamily x) := by
    intro x; by_cases hx : x = 0 <;> simp [thm4_2ProofCounterexampleFamily, hx, isOpen_Ioo]
  have hunion :
      Metric.ball (0 : ℝ) 1 ∪ thm4_2ProofCounterexampleFamily 0 = Set.Ioo (-1 : ℝ) 1 := by
    rw [Real.ball_eq_Ioo]; simp [thm4_2ProofCounterexampleFamily]
  refine ⟨hopen, hunion, fun hnhds ↦ ?_⟩
  rcases (@mem_nhds_iff ℝ (roughTopology thm4_2ProofCounterexampleFamily) 0
    (Set.Ioo (-1 : ℝ) 1)).mp hnhds with ⟨U, hUsub, hUopen, h0U⟩
  have hU' : IsRoughOpen thm4_2ProofCounterexampleFamily U := hUopen
  have hIoo : Set.Ioo (-1 : ℝ) 1 ⊆ U := by
    simpa [thm4_2ProofCounterexampleFamily] using hU'.subset_of_mem h0U
  have hhalf : (1 / 2 : ℝ) ∈ U := hIoo ⟨by norm_num, by norm_num⟩
  have huniv : Set.univ ⊆ U := by
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    simpa [thm4_2ProofCounterexampleFamily, hne] using hU'.subset_of_mem hhalf
  have h2 : (2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := hUsub (huniv (mem_univ 2))
  norm_num at h2

/-- Erratum correction for Theorem 4.2(ii): whenever `(X, τ)` is second-countable and every
fiber `ℱ x` is open, `(X, roughTopology ℱ)` is always second-countable. -/
theorem secondCountableTopology_roughTopology_of_isOpen {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {ℱ : RoughFamily X} (hopen : ∀ x : X, IsOpen (ℱ x)) :
    @SecondCountableTopology X (roughTopology ℱ) := by
  rcases TopologicalSpace.exists_countable_basis X with ⟨B, hBcount, _, hB⟩
  have hbasis : @IsTopologicalBasis X (roughTopology ℱ) (roughHull ℱ '' B) := by
    refine @isTopologicalBasis_of_isOpen_of_nhds X (roughTopology ℱ) (roughHull ℱ '' B) ?_ ?_
    · rintro _ ⟨b, hbB, rfl⟩; exact isRoughOpen_roughHull_of_isOpen hopen b (hB.isOpen hbB)
    · intro x U hxU hU
      have hU' : IsRoughOpen ℱ U := hU
      rcases hB.isOpen_iff.mp hU'.isOpen x hxU with ⟨b, hbB, hxb, hbU⟩
      exact ⟨roughHull ℱ b, ⟨b, hbB, rfl⟩, subset_roughHull ℱ b hxb,
        roughHull_subset_of_subset_of_forall hbU fun _ hy ↦ hU'.subset_of_mem hy⟩
  exact @IsTopologicalBasis.secondCountableTopology X (roughTopology ℱ) _ hbasis
    (hBcount.image (roughHull ℱ))

/-- The Euclidean rough family `x ↦ {x, 2|x|}` on `ℝ`. -/
@[expose]
def realTwoAbsRoughFamily : RoughFamily ℝ where
  toFun x := {x, 2 * |x|}
  mem_self x := by simp

private def dyadicPosHull (p q : ℚ) : Set ℝ :=
  ⋃ n : ℕ, Set.Ioo ((2 : ℝ) ^ n * p) ((2 : ℝ) ^ n * q)

private def dyadicNegHull (a b : ℚ) : Set ℝ :=
  Set.Ioo (a : ℝ) (b : ℝ) ∪ dyadicPosHull (-2 * b) (-2 * a)

private lemma isRoughOpen_realTwoAbs_Ioi (r : ℝ) :
    IsRoughOpen realTwoAbsRoughFamily (Set.Ioi r) := by
  rw [isRoughOpen_iff]; refine ⟨isOpen_Ioi, fun x hx ↦ ?_⟩
  rw [realTwoAbsRoughFamily, RoughFamily.mk_apply, insert_subset_iff, singleton_subset_iff]
  rw [Set.mem_Ioi] at hx; refine ⟨hx, ?_⟩
  change r < 2 * |x|
  have h1 : x ≤ |x| := le_abs_self x; have h2 : 0 ≤ |x| := abs_nonneg x; linarith

private lemma isRoughOpen_dyadicPosHull {p q : ℚ} (hp : 0 < p) :
    IsRoughOpen realTwoAbsRoughFamily (dyadicPosHull p q) := by
  rw [isRoughOpen_iff]; refine ⟨isOpen_iUnion fun _ ↦ isOpen_Ioo, fun x hx ↦ ?_⟩
  rcases mem_iUnion.mp hx with ⟨n, hxn⟩; rw [Set.mem_Ioo] at hxn
  have hp0 : (0 : ℝ) < p := Rat.cast_pos.mpr hp
  have hxpos : 0 < x := by
    have : 0 < (2 : ℝ) ^ n * p := by positivity
    linarith [hxn.1]
  rw [realTwoAbsRoughFamily, RoughFamily.mk_apply, insert_subset_iff, singleton_subset_iff]
  refine ⟨hx, mem_iUnion.mpr ⟨n + 1, Set.mem_Ioo.mpr ?_⟩⟩
  rw [pow_succ, abs_of_pos hxpos]; exact ⟨by linarith [hxn.1], by linarith [hxn.2]⟩

private lemma isRoughOpen_dyadicNegHull {a b : ℚ} (hb : b < 0) :
    IsRoughOpen realTwoAbsRoughFamily (dyadicNegHull a b) := by
  have hpos : 0 < -2 * b := by linarith
  rw [isRoughOpen_iff]
  refine ⟨isOpen_Ioo.union (isRoughOpen_dyadicPosHull (q := -2 * a) hpos).isOpen, fun x hx ↦ ?_⟩
  rw [realTwoAbsRoughFamily, RoughFamily.mk_apply, insert_subset_iff, singleton_subset_iff]
  refine ⟨hx, ?_⟩
  rcases hx with hxo | hxp
  · rw [Set.mem_Ioo] at hxo
    have hxneg : x < 0 := lt_trans hxo.2 (Rat.cast_lt_zero.mpr hb)
    refine Or.inr (mem_iUnion.mpr ⟨0, Set.mem_Ioo.mpr ?_⟩)
    rw [pow_zero, one_mul, one_mul, abs_of_neg hxneg]; push_cast
    exact ⟨by linarith [hxo.2], by linarith [hxo.1]⟩
  · refine Or.inr ((isRoughOpen_dyadicPosHull (q := -2 * a) hpos).subset_of_mem hxp ?_)
    rw [realTwoAbsRoughFamily, RoughFamily.mk_apply]; exact mem_insert_of_mem _ (mem_singleton _)

private lemma exists_rat_Ioi_subset_of_zero_mem_realTwoAbs {U : Set ℝ}
    (hU : IsRoughOpen realTwoAbsRoughFamily U) (h0 : (0 : ℝ) ∈ U) :
    ∃ r : ℚ, (r : ℝ) < 0 ∧ Set.Ioi (r : ℝ) ⊆ U := by
  rcases Metric.isOpen_iff.mp hU.isOpen 0 h0 with ⟨δ, hδ, hball⟩
  have hnonneg : ∀ n : ℕ, Set.Ico (0 : ℝ) ((2 : ℝ) ^ n * δ) ⊆ U := by
    intro n; induction n with
    | zero =>
      intro x hx; rw [pow_zero, one_mul] at hx; apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2
    | succ n ih =>
      intro x hx; rw [Set.mem_Ico, pow_succ] at hx
      by_cases hx0 : x = 0
      · rwa [hx0]
      · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hmem : x ∈ realTwoAbsRoughFamily (x / 2) := by
          rw [realTwoAbsRoughFamily, RoughFamily.mk_apply, abs_of_pos (by linarith)]
          simp only [mem_insert_iff, mem_singleton_iff]; right; ring
        exact hU.subset_of_mem (ih ⟨by linarith, by linarith [hx.2]⟩) hmem
  have hray : Set.Ioi (-δ) ⊆ U := by
    intro x hx; rw [Set.mem_Ioi] at hx
    rcases le_or_gt 0 x with hnonneg_x | hneg_x
    · rcases exists_nat_gt (x / δ) with ⟨n, hn⟩
      have hlt : x < (2 : ℝ) ^ n * δ := by
        have hn' : x < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
        have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
        nlinarith
      exact hnonneg n ⟨hnonneg_x, hlt⟩
    · apply hball; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg_x]; linarith
  rcases exists_rat_btwn (by linarith : -δ < 0) with ⟨r, hlr, hr0⟩
  exact ⟨r, hr0, fun z hz ↦ hray (lt_trans hlr hz)⟩

private lemma dyadicPosHull_subset_of_isRoughOpen {U : Set ℝ}
    (hU : IsRoughOpen realTwoAbsRoughFamily U) {p q : ℚ} (hp : 0 < p)
    (hbase : Set.Ioo (p : ℝ) (q : ℝ) ⊆ U) :
    dyadicPosHull p q ⊆ U := by
  refine iUnion_subset fun n ↦ ?_
  induction n with
  | zero => intro z hz; rw [pow_zero, one_mul, one_mul] at hz; exact hbase hz
  | succ n ih =>
    intro z hz; rw [Set.mem_Ioo, pow_succ] at hz
    have hp0 : (0 : ℝ) < p := Rat.cast_pos.mpr hp
    have hpos2 : 0 < (2 : ℝ) ^ n * p * 2 := by positivity
    have hzpos : 0 < z := by linarith [hz.1]
    have hmem : z ∈ realTwoAbsRoughFamily (z / 2) := by
      rw [realTwoAbsRoughFamily, RoughFamily.mk_apply, abs_of_pos (by linarith)]
      simp only [mem_insert_iff, mem_singleton_iff]; right; ring
    exact hU.subset_of_mem (ih ⟨by linarith [hz.1], by linarith [hz.2]⟩) hmem

/-- Erratum witness for Theorem 4.2: on Euclidean `ℝ` with
$\mathscr{F}(x) = \{x, 2|x|\}$, $(X, \tau^{\mathscr{F}})$ IS second-countable, and
$(-2, -1) \cup (2, \infty)$ is $\mathscr{F}$-open. -/
theorem counterexample_thm4_2_real_twoAbs :
    @SecondCountableTopology ℝ (roughTopology realTwoAbsRoughFamily) ∧
      IsRoughOpen realTwoAbsRoughFamily (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioi 2) := by
  have hEx : IsRoughOpen realTwoAbsRoughFamily (Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioi 2) := by
    rw [isRoughOpen_iff]; refine ⟨(isOpen_Ioo.union isOpen_Ioi), fun x hx ↦ ?_⟩
    rw [realTwoAbsRoughFamily, RoughFamily.mk_apply, insert_subset_iff, singleton_subset_iff]
    refine ⟨hx, Or.inr ?_⟩
    rcases hx with ⟨hx1, hx2⟩ | hx2
    · rw [Set.mem_Ioi, abs_of_neg (by linarith)]; linarith
    · rw [Set.mem_Ioi] at hx2; change 2 < 2 * |x|
      have h1 : x ≤ |x| := le_abs_self x; have h2 : 0 ≤ |x| := abs_nonneg x; linarith
  let ℬ : Set (Set ℝ) := (Set.range fun r : ℚ ↦ Set.Ioi (r : ℝ)) ∪
    ((Set.range fun t : {p : ℚ // 0 < p} × ℚ ↦ dyadicPosHull t.1.1 t.2) ∪
      (Set.range fun t : ℚ × {b : ℚ // b < 0} ↦ dyadicNegHull t.1 t.2.1))
  have hbasis : @IsTopologicalBasis ℝ (roughTopology realTwoAbsRoughFamily) ℬ := by
    refine @isTopologicalBasis_of_isOpen_of_nhds ℝ (roughTopology realTwoAbsRoughFamily) ℬ ?_ ?_
    · rintro B (⟨r, rfl⟩ | ⟨⟨p, q⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
      · exact isRoughOpen_realTwoAbs_Ioi r
      · exact isRoughOpen_dyadicPosHull p.2
      · exact isRoughOpen_dyadicNegHull b.2
    · intro x U hxU hU
      have hU' : IsRoughOpen realTwoAbsRoughFamily U := hU
      rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
      · rcases Metric.isOpen_iff.mp hU'.isOpen x hxU with ⟨δ, hδ, hball⟩
        let d : ℝ := min δ (-x / 2); have hd0 : 0 < d := lt_min hδ (by linarith)
        rcases exists_rat_btwn (by linarith : x - d < x) with ⟨a, hax, hax'⟩
        rcases exists_rat_btwn (by linarith : x < x + d) with ⟨b, hxb, hbx⟩
        have hbneg : b < 0 := by
          have : (b : ℝ) < 0 := by have : d ≤ -x / 2 := min_le_right _ _; linarith
          exact Rat.cast_lt_zero.mp this
        have habU : Set.Ioo (a : ℝ) (b : ℝ) ⊆ U := fun z hz ↦ by
          apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : d ≤ δ := min_le_left _ _; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        refine ⟨dyadicNegHull a b, Or.inr (Or.inr ⟨⟨a, ⟨b, hbneg⟩⟩, rfl⟩),
          Or.inl ⟨hax', hxb⟩, union_subset habU (dyadicPosHull_subset_of_isRoughOpen hU'
            (by linarith) fun w hw ↦ ?_)⟩
        rw [Set.mem_Ioo] at hw; push_cast at hw
        have hwpos : 0 < w := by have : (b : ℝ) < 0 := Rat.cast_lt_zero.mpr hbneg; linarith
        have hmem : w ∈ realTwoAbsRoughFamily (-w / 2) := by
          rw [realTwoAbsRoughFamily, RoughFamily.mk_apply, abs_of_neg (by linarith)]
          simp only [mem_insert_iff, mem_singleton_iff]; right; ring
        exact hU'.subset_of_mem (habU ⟨by linarith, by linarith⟩) hmem
      · rcases exists_rat_Ioi_subset_of_zero_mem_realTwoAbs hU' hxU with ⟨r, hr0, hray⟩
        exact ⟨Set.Ioi (r : ℝ), Or.inl ⟨r, rfl⟩, hr0, hray⟩
      · rcases Metric.isOpen_iff.mp hU'.isOpen x hxU with ⟨δ, hδ, hball⟩
        let d : ℝ := min δ (x / 2); have hd0 : 0 < d := lt_min hδ (by linarith)
        rcases exists_rat_btwn (by linarith : x - d < x) with ⟨p, hpx, hpx'⟩
        rcases exists_rat_btwn (by linarith : x < x + d) with ⟨q, hxq, hqx⟩
        have hppos : 0 < p := by
          have : (0 : ℝ) < (p : ℝ) := by have : d ≤ x / 2 := min_le_right _ _; linarith
          exact Rat.cast_pos.mp this
        have hpqU : Set.Ioo (p : ℝ) (q : ℝ) ⊆ U := fun z hz ↦ by
          apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : d ≤ δ := min_le_left _ _; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        refine ⟨dyadicPosHull p q, Or.inr (Or.inl ⟨⟨⟨p, hppos⟩, q⟩, rfl⟩),
          mem_iUnion.mpr ⟨0, ?_⟩, dyadicPosHull_subset_of_isRoughOpen hU' hppos hpqU⟩
        rw [pow_zero, one_mul, one_mul]; exact ⟨hpx', hxq⟩
  exact ⟨@IsTopologicalBasis.secondCountableTopology ℝ (roughTopology realTwoAbsRoughFamily)
    _ hbasis ((Set.countable_range _).union ((Set.countable_range _).union
      (Set.countable_range _))), hEx⟩

/-- Rough family on `ℝ` collapsing `ℤ` to a single equivalence class. -/
noncomputable def intCollapseRoughFamily : RoughFamily ℝ where
  toFun x :=
    @ite (Set ℝ) (x ∈ Set.range ((↑) : ℤ → ℝ)) (Classical.propDecidable _)
      (Set.range ((↑) : ℤ → ℝ)) {x}
  mem_self x := by
    classical
    split_ifs with hx
    · exact hx
    · exact mem_singleton x

private lemma not_firstCountable_intCollapse :
    ¬ @FirstCountableTopology ℝ (roughTopology intCollapseRoughFamily) := by
  intro hfc
  have hcg : (@nhds ℝ (roughTopology intCollapseRoughFamily) 0).IsCountablyGenerated :=
    @FirstCountableTopology.nhds_generated_countable ℝ
      (roughTopology intCollapseRoughFamily) hfc 0
  rcases Filter.exists_antitone_basis (@nhds ℝ (roughTopology intCollapseRoughFamily) 0) with
    ⟨U, hUbasis⟩
  have hchoose : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ (n : ℝ) + r ∈ U n := by
    intro n
    rcases (@mem_nhds_iff ℝ (roughTopology intCollapseRoughFamily) 0 (U n)).mp (hUbasis.mem n)
      with ⟨V, hVU, hVopen, h0V⟩
    have hV' : IsRoughOpen intCollapseRoughFamily V := hVopen
    have hZsub : Set.range ((↑) : ℤ → ℝ) ⊆ V := by
      have hsub := hV'.subset_of_mem h0V; classical
      change (if (0 : ℝ) ∈ Set.range ((↑) : ℤ → ℝ) then Set.range ((↑) : ℤ → ℝ) else {0}) ⊆ V
        at hsub
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, Int.cast_zero⟩ h] at hsub
    rcases Metric.isOpen_iff.mp hV'.isOpen (n : ℝ) (hZsub ⟨(n : ℤ), Int.cast_natCast n⟩) with
      ⟨δ, hδ, hball⟩
    let r : ℝ := min (δ / 2) (1 / 4)
    refine ⟨r, lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), hVU (hball ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (lt_min (by linarith) (by norm_num))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  choose r hrpos hrlt hrU using hchoose
  let W : Set ℝ := {x : ℝ | ∀ n : ℕ, x ≠ (n : ℝ) + r n}
  have hWopen : IsOpen W := by
    rw [Metric.isOpen_iff]; intro x hxW
    obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
    let bad : Finset ℝ := (Finset.range N).image (fun n : ℕ ↦ (n : ℝ) + r n)
    have hx_not_bad : x ∉ (bad : Set ℝ) := by
      simp only [bad, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range, not_exists,
        not_and]
      exact fun n _ hne ↦ hxW n hne.symm
    rcases Metric.isOpen_iff.mp
      (bad.finite_toSet.isClosed.isOpen_compl.inter Metric.isOpen_ball) x
      ⟨hx_not_bad, Metric.mem_ball_self zero_lt_one⟩ with ⟨ε, hε, hεball⟩
    refine ⟨ε, hε, fun y hy n hyn ↦ ?_⟩
    rcases lt_or_ge n N with hnN | hnN
    · exact (hεball hy).1 (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnN, hyn.symm⟩))
    · have hyball : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using (hεball hy).2
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      have hr0 : 0 < r n := hrpos n; linarith [(abs_lt.mp hyball).2]
  have hZsubW : Set.range ((↑) : ℤ → ℝ) ⊆ W := by
    rintro _ ⟨m, rfl⟩ n hmn
    rcases le_or_gt m (n : ℤ) with hle | hgt
    · have hle' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith [hrpos n]
    · have hge' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hrlt n]
  have hWrough : IsRoughOpen intCollapseRoughFamily W := by
    rw [isRoughOpen_iff]; refine ⟨hWopen, fun x hxW ↦ ?_⟩; classical
    change (if x ∈ Set.range ((↑) : ℤ → ℝ) then Set.range ((↑) : ℤ → ℝ) else {x}) ⊆ W
    split_ifs
    · exact hZsubW
    · exact singleton_subset_iff.mpr hxW
  have hWnhds : W ∈ @nhds ℝ (roughTopology intCollapseRoughFamily) 0 :=
    @IsOpen.mem_nhds ℝ (roughTopology intCollapseRoughFamily) _ _ hWrough
      (hZsubW ⟨0, Int.cast_zero⟩)
  rcases hUbasis.mem_iff.mp hWnhds with ⟨n, hUnW⟩
  exact hUnW (hrU n) n rfl

private lemma firstCountable_of_secondCountable {α : Type*} {t : TopologicalSpace α}
    (h : @SecondCountableTopology α t) : @FirstCountableTopology α t := by
  let _ : TopologicalSpace α := t; have _ : SecondCountableTopology α := h; infer_instance

/-- Repaired counterexample for Theorem 4.2(ii) without open fibers. -/
theorem counterexample_thm4_2_without_open_fibers :
    SecondCountableTopology ℝ ∧
      ¬ @FirstCountableTopology ℝ (roughTopology intCollapseRoughFamily) ∧
      ¬ @SecondCountableTopology ℝ (roughTopology intCollapseRoughFamily) :=
  ⟨inferInstance, not_firstCountable_intCollapse,
    fun hsc ↦ not_firstCountable_intCollapse (firstCountable_of_secondCountable hsc)⟩

end Theorem4_2

/-! ### Theorem 4.3: Sequential convergence in $\tau^{\mathscr{F}}$ -/

section Theorem4_3

/-- Theorem 4.3 (forward direction): `IsRoughSeqLim ℱ x a` implies convergence in
`roughTopology ℱ`. -/
theorem IsRoughSeqLim.tendsto_roughTopology {X : Type*} [TopologicalSpace X]
    {ℱ : RoughFamily X} {x : ℕ → X} {a : X} (h : IsRoughSeqLim ℱ x a) :
    Filter.Tendsto x Filter.atTop (@nhds X (roughTopology ℱ) a) := by
  rw [@tendsto_nhds X (roughTopology ℱ)]
  intro U hU ha
  have hU' : IsRoughOpen ℱ U := hU
  exact isRoughSeqLim_iff_eventually.mp h U hU'.isOpen (hU'.subset_of_mem ha)

/-- Alternating sequence $x_n = 1/4$ ($n$ even), $1$ ($n$ odd) in `SorgenfreyLine`. -/
@[expose]
noncomputable def sorgenfreyAlternatingSeq (n : ℕ) : SorgenfreyLine :=
  if Even n then SorgenfreyLine.ofReal (1 / 4) else SorgenfreyLine.ofReal 1

/-- Theorem 4.3 (converse counterexample): `sorgenfreyAlternatingSeq` converges to `1` in
`roughTopology` without converging roughly to `1`. -/
theorem counterexample_thm4_3_converse_sorgenfrey :
    Filter.Tendsto sorgenfreyAlternatingSeq Filter.atTop
        (@nhds SorgenfreyLine (roughTopology sorgenfreyHalfRoughFamily)
          (SorgenfreyLine.ofReal 1)) ∧
      ¬ IsRoughSeqLim sorgenfreyHalfRoughFamily sorgenfreyAlternatingSeq
        (SorgenfreyLine.ofReal 1) := by
  open TopologicalSpace.SorgenfreyLine in
  refine ⟨?_, fun hlim ↦ ?_⟩
  · rw [@tendsto_nhds SorgenfreyLine (roughTopology sorgenfreyHalfRoughFamily)]
    intro U hU h1U
    have hU' : IsRoughOpen sorgenfreyHalfRoughFamily U := hU
    have hhalf : ofReal (1 / 2) ∈ U := by
      have hsub := hU'.subset_of_mem h1U
      rw [sorgenfreyHalfRoughFamily_apply, toReal_ofReal] at hsub; exact hsub (by norm_num)
    have hquarter : ofReal (1 / 4) ∈ U := by
      have hsub := hU'.subset_of_mem hhalf
      rw [sorgenfreyHalfRoughFamily_apply, toReal_ofReal] at hsub; exact hsub (by norm_num)
    refine Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only [sorgenfreyAlternatingSeq]; split_ifs <;> assumption
  · have hVopen : IsOpen (Set.Ico (ofReal (1 / 2)) (ofReal 2)) := SorgenfreyLine.isOpen_Ico _ _
    have hsub : sorgenfreyHalfRoughFamily (ofReal 1) ⊆
        Set.Ico (ofReal (1 / 2)) (ofReal 2) := by
      rw [sorgenfreyHalfRoughFamily_apply, toReal_ofReal, insert_subset_iff, singleton_subset_iff,
        mem_sorgenfreyIco_real_iff, mem_sorgenfreyIco_real_iff, toReal_ofReal, toReal_ofReal]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    rcases Filter.eventually_atTop.mp
      (isRoughSeqLim_iff_eventually.mp hlim _ hVopen hsub) with ⟨N, hN⟩
    have h2N := hN (2 * N) (by omega)
    have heven : Even (2 * N) := even_two_mul N
    simp only [sorgenfreyAlternatingSeq, ite_eq_left_iff.mpr fun h ↦ absurd heven h,
      mem_sorgenfreyIco_real_iff, toReal_ofReal] at h2N
    linarith [h2N.1]

end Theorem4_3

/-! ### Theorem 4.4, Corollary 3, Theorem 4.5, Corollary 4 & Open Question -/

section SeparationAndDiscreteCharacterization

private lemma t2Space_of_t3Space {α : Type*} {t : TopologicalSpace α} (h : @T3Space α t) :
    @T2Space α t := by
  let _ : TopologicalSpace α := t; have _ : T3Space α := h; infer_instance

private lemma t2Space_of_t4Space {α : Type*} {t : TopologicalSpace α} (h : @T4Space α t) :
    @T2Space α t := by
  let _ : TopologicalSpace α := t; have _ : T4Space α := h; infer_instance

private lemma t2Space_of_metrizableSpace {α : Type*} {t : TopologicalSpace α}
    (h : @TopologicalSpace.MetrizableSpace α t) : @T2Space α t := by
  let _ : TopologicalSpace α := t; have _ : TopologicalSpace.MetrizableSpace α := h; infer_instance

/-- Theorem 4.4: whenever `ℱ ≠ ⊥`, `(X, roughTopology ℱ)` is never a $T_2$ space. -/
theorem not_t2Space_roughTopology {X : Type*} [TopologicalSpace X] {ℱ : RoughFamily X}
    (hℱ : ℱ ≠ ⊥) :
    ¬ @T2Space X (roughTopology ℱ) := by
  intro hT2
  rcases RoughFamily.ne_bot_iff.mp hℱ with ⟨z, a, ha, haz⟩
  rcases @t2_separation X (roughTopology ℱ) hT2 a z haz with ⟨U, V, _, hV, haU, hzV, hdisj⟩
  have hV' : IsRoughOpen ℱ V := hV
  exact Set.disjoint_left.mp hdisj haU (hV'.subset_of_mem hzV ha)

/-- Corollary 3: whenever `ℱ ≠ ⊥`, `(X, roughTopology ℱ)` is never $T_3$, $T_4$, or
metrizable. -/
theorem not_t3Space_not_t4Space_not_metrizableSpace_roughTopology {X : Type*}
    [TopologicalSpace X] {ℱ : RoughFamily X} (hℱ : ℱ ≠ ⊥) :
    ¬ @T3Space X (roughTopology ℱ) ∧
      ¬ @T4Space X (roughTopology ℱ) ∧
      ¬ @TopologicalSpace.MetrizableSpace X (roughTopology ℱ) :=
  ⟨fun h3 ↦ not_t2Space_roughTopology hℱ (t2Space_of_t3Space h3),
    fun h4 ↦ not_t2Space_roughTopology hℱ (t2Space_of_t4Space h4),
    fun hm ↦ not_t2Space_roughTopology hℱ (t2Space_of_metrizableSpace hm)⟩

private lemma roughTopology_discrete_nhdsKer {α : Type*} {t : TopologicalSpace α}
    (h : @AlexandrovDiscrete α t) :
    @roughTopology α ⊥
      ⟨fun x ↦ @nhdsKer α t {x},
        fun x ↦ singleton_subset_iff.mp (@subset_nhdsKer α t {x})⟩ = t := by
  let _ : TopologicalSpace α := t; have _ : AlexandrovDiscrete α := h
  ext U; rw [@isOpen_roughTopology_iff α ⊥, isRoughOpen_discrete_iff']
  simp only [RoughFamily.mk_apply, nhdsKer_singleton_subset_iff_mem_nhds]
  exact isOpen_iff_mem_nhds.symm

/-- Theorem 4.5 (sharp repaired form): `τ = @roughTopology X ⊥ ℱ` for some `ℱ` iff `(X, τ)` is
Alexandrov-discrete. -/
theorem exists_roughTopology_discrete_eq_iff_alexandrovDiscrete {X : Type*}
    (τ : TopologicalSpace X) :
    (∃ ℱ : RoughFamily X, @roughTopology X ⊥ ℱ = τ) ↔ @AlexandrovDiscrete X τ := by
  constructor
  · rintro ⟨ℱ, rfl⟩
    exact @alexandrovDiscrete_roughTopology_of_isOpen X ⊥ ℱ
      (fun x ↦ @isOpen_discrete X ⊥ (@DiscreteTopology.mk X ⊥ rfl) (ℱ x))
  · intro hAlex; exact ⟨_, roughTopology_discrete_nhdsKer hAlex⟩

/-- Theorem 4.5 (non-trivial `ℱ ≠ ⊥` form): `τ = @roughTopology X ⊥ ℱ` for some `ℱ ≠ ⊥` iff
`(X, τ)` is non-$T_2$ and Alexandrov-discrete. -/
theorem exists_ne_bot_roughTopology_discrete_eq_iff {X : Type*} (τ : TopologicalSpace X) :
    (∃ ℱ : RoughFamily X, ℱ ≠ ⊥ ∧ @roughTopology X ⊥ ℱ = τ) ↔
      ¬ @T2Space X τ ∧ @AlexandrovDiscrete X τ := by
  constructor
  · rintro ⟨ℱ, hℱ, rfl⟩
    exact ⟨@not_t2Space_roughTopology X ⊥ ℱ hℱ,
      @alexandrovDiscrete_roughTopology_of_isOpen X ⊥ ℱ
        (fun x ↦ @isOpen_discrete X ⊥ (@DiscreteTopology.mk X ⊥ rfl) _)⟩
  · rintro ⟨hnotT2, hAlex⟩
    rcases (exists_roughTopology_discrete_eq_iff_alexandrovDiscrete τ).mpr hAlex with ⟨ℱ, hℱeq⟩
    refine ⟨ℱ, fun hbot ↦ ?_, hℱeq⟩
    rw [hbot, @roughTopology_bot X ⊥] at hℱeq; rw [← hℱeq] at hnotT2
    exact hnotT2 (@DiscreteTopology.toT2Space X ⊥ (@DiscreteTopology.mk X ⊥ rfl))

/-- Corollary 4: if `(X, τ)` is $T_2$, no `ℱ ≠ ⊥` on `(X, ⊥)` satisfies
`@roughTopology X ⊥ ℱ = τ`. -/
theorem not_t2Space_imp_no_ne_bot_roughTopology_discrete_eq {X : Type*} (τ : TopologicalSpace X)
    (hT2 : @T2Space X τ) :
    ¬ ∃ ℱ : RoughFamily X, ℱ ≠ ⊥ ∧ @roughTopology X ⊥ ℱ = τ :=
  fun h ↦ ((exists_ne_bot_roughTopology_discrete_eq_iff τ).mp h).1 hT2

/-- The **cofinite topology** on `α`, whose open sets are `∅` and cofinite subsets. -/
abbrev cofiniteTopology (α : Type*) : TopologicalSpace α where
  IsOpen U := U = ∅ ∨ Uᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hUc; · exact Or.inl (empty_inter V)
    rcases hV with rfl | hVc; · exact Or.inl (inter_empty U)
    rw [compl_inter]; exact Or.inr (hUc.union hVc)
  isOpen_sUnion 𝒮 h𝒮 := by
    by_cases hex : ∃ U ∈ 𝒮, U.Nonempty
    · rcases hex with ⟨U, hU𝒮, hUne⟩
      rcases h𝒮 U hU𝒮 with hUemp | hUc
      · exact absurd hUemp hUne.ne_empty
      · exact Or.inr (hUc.subset (compl_subset_compl.mpr (subset_sUnion_of_mem hU𝒮)))
    · push Not at hex; exact Or.inl (sUnion_eq_empty.mpr hex)

private lemma not_t2Space_cofiniteTopology {α : Type*} [Infinite α] :
    ¬ @T2Space α (cofiniteTopology α) := by
  intro hT2; obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  rcases @t2_separation α (cofiniteTopology α) hT2 x y hxy with ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
  have hUc : Uᶜ.Finite := (hU : U = ∅ ∨ Uᶜ.Finite).resolve_left fun h ↦ by rw [h] at hxU; exact hxU
  have hVc : Vᶜ.Finite := (hV : V = ∅ ∨ Vᶜ.Finite).resolve_left fun h ↦ by rw [h] at hyV; exact hyV
  have hfin : (U ∩ V)ᶜ.Finite := by rw [compl_inter]; exact hUc.union hVc
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, compl_empty] at hfin
  exact Set.infinite_univ hfin

private lemma isOpen_iInter_of_alexandrov {α : Type*} {t : TopologicalSpace α}
    (h : @AlexandrovDiscrete α t) {ι : Sort*} (f : ι → Set α)
    (hf : ∀ i, @IsOpen α t (f i)) : @IsOpen α t (⋂ i, f i) := by
  let _ : TopologicalSpace α := t; have _ : AlexandrovDiscrete α := h; exact isOpen_iInter hf

/-- Erratum witness for Theorem 4.5 and Corollary 4: cofinite `ℕ` is not $T_2$, yet is not
Alexandrov-discrete and is not `@roughTopology ℕ ⊥ ℱ` for any `ℱ`. -/
theorem counterexample_thm4_5_cofinite_nat :
    let τ_cofin : TopologicalSpace ℕ := cofiniteTopology ℕ
    ¬ @T2Space ℕ τ_cofin ∧
      ¬ @AlexandrovDiscrete ℕ τ_cofin ∧
      ¬ ∃ ℱ : RoughFamily ℕ, @roughTopology ℕ ⊥ ℱ = τ_cofin := by
  intro τ_cofin
  have hnotAlex : ¬ @AlexandrovDiscrete ℕ τ_cofin := by
    intro hAlex
    have hop := isOpen_iInter_of_alexandrov hAlex
      (fun n : ℕ ↦ ({2 * n + 1}ᶜ : Set ℕ)) (fun n ↦ Or.inr (by simp))
    rcases show (⋂ n : ℕ, ({2 * n + 1}ᶜ : Set ℕ)) = ∅ ∨
        (⋂ n : ℕ, ({2 * n + 1}ᶜ : Set ℕ))ᶜ.Finite from hop with hemp | hfin
    · have h0 : (0 : ℕ) ∈ ⋂ n : ℕ, ({2 * n + 1}ᶜ : Set ℕ) := mem_iInter.mpr fun n ↦ by simp
      rw [hemp] at h0; exact h0
    · have hsub : Set.range (fun n : ℕ ↦ 2 * n + 1) ⊆ (⋂ n : ℕ, ({2 * n + 1}ᶜ : Set ℕ))ᶜ := by
        rintro _ ⟨n, rfl⟩ hmem; exact (mem_iInter.mp hmem n) rfl
      exact (Set.infinite_range_of_injective (fun a b h ↦ by simp only [add_left_inj,
        mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at h; exact h)) (hfin.subset hsub)
  exact ⟨not_t2Space_cofiniteTopology, hnotAlex,
    fun h ↦ hnotAlex ((exists_roughTopology_discrete_eq_iff_alexandrovDiscrete τ_cofin).mp h)⟩

/-- Negative resolution of the Open Question (Section 4): on `ℝ`, no rough family `ℱ` satisfies
`@roughTopology ℝ τ_eucl ℱ = cofiniteTopology ℝ`. -/
theorem answer_open_question_real_cofinite :
    @T2Space ℝ (inferInstance : TopologicalSpace ℝ) ∧
      (inferInstance : TopologicalSpace ℝ) ≠ ⊥ ∧
      ¬ @T2Space ℝ (cofiniteTopology ℝ) ∧
      (inferInstance : TopologicalSpace ℝ) ≤ cofiniteTopology ℝ ∧
      ¬ ∃ ℱ : RoughFamily ℝ,
        @roughTopology ℝ (inferInstance : TopologicalSpace ℝ) ℱ = cofiniteTopology ℝ := by
  have hne_bot : (inferInstance : TopologicalSpace ℝ) ≠ ⊥ := by
    intro hbot
    have hop : IsOpen ({0} : Set ℝ) := by
      change @IsOpen ℝ inferInstance ({0} : Set ℝ)
      rw [hbot]; exact @isOpen_discrete ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl) _
    rcases Metric.isOpen_iff.mp hop 0 (mem_singleton 0) with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have heq : ε / 2 = 0 := mem_singleton_iff.mp (hball hmem); linarith
  have hle : (inferInstance : TopologicalSpace ℝ) ≤ cofiniteTopology ℝ := by
    rintro U (rfl | hUc)
    · exact isOpen_empty
    · simpa using hUc.isClosed.isOpen_compl
  refine ⟨inferInstance, hne_bot, not_t2Space_cofiniteTopology, hle, ?_⟩
  rintro ⟨ℱ, heq⟩
  have hbot : ℱ = ⊥ := by
    ext x y; simp only [RoughFamily.bot_apply, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ ℱ.mem_self x⟩
    by_contra hyx
    have hopen : @IsOpen ℝ (cofiniteTopology ℝ) ({y}ᶜ : Set ℝ) := Or.inr (by simp)
    rw [← heq] at hopen; have hopen' : IsRoughOpen ℱ ({y}ᶜ : Set ℝ) := hopen
    exact hopen'.subset_of_mem (mem_compl_singleton_iff.mpr (Ne.symm hyx)) hy rfl
  rw [hbot, roughTopology_bot] at heq
  exact not_t2Space_cofiniteTopology (by rw [← heq]; exact (inferInstance : T2Space ℝ))

end SeparationAndDiscreteCharacterization

/-! ### Theorem 4.6 & Theorem 4.7: Compactness and connectedness -/

section CompactnessAndConnectedness

private lemma compactSpace_of_isCompact_univ {α : Type*} {t : TopologicalSpace α}
    (h : @IsCompact α t Set.univ) : @CompactSpace α t := @CompactSpace.mk α t h

/-- Theorem 4.6 (compactness): if `(X, τ)` is compact, then `(X, roughTopology ℱ)` is compact. -/
theorem compactSpace_roughTopology {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (ℱ : RoughFamily X) :
    @CompactSpace X (roughTopology ℱ) :=
  compactSpace_of_isCompact_univ
    ((@isCompact_iff_finite_subcover X (roughTopology ℱ) Set.univ).mpr fun U hU hcov ↦
      isCompact_univ.elim_finite_subcover U (fun i ↦ (hU i).isOpen) hcov)

/-- Theorem 4.6 (connectedness): if `(X, τ)` is connected, then `(X, roughTopology ℱ)` is
connected. -/
theorem connectedSpace_roughTopology {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (ℱ : RoughFamily X) :
    @ConnectedSpace X (roughTopology ℱ) :=
  @ConnectedSpace.mk X (roughTopology ℱ)
    (@PreconnectedSpace.mk X (roughTopology ℱ) fun U V hU hV hsub hneU hneV ↦
      isPreconnected_univ U V hU.isOpen hV.isOpen hsub hneU hneV)
    inferInstance

/-- Upper-ray rough family `n ↦ Set.Ici n` on `ℕ`. -/
@[expose]
def natIciRoughFamily : RoughFamily ℕ where
  toFun n := Set.Ici n
  mem_self _ := Set.mem_Ici.mpr le_rfl

/-- Theorem 4.6 (compactness converse witness): `(ℕ, ⊥)` is not compact, whereas
`@roughTopology ℕ ⊥ natIciRoughFamily` is compact. -/
theorem counterexample_thm4_6_compact_nat_discrete :
    ¬ @CompactSpace ℕ ⊥ ∧ @CompactSpace ℕ (@roughTopology ℕ ⊥ natIciRoughFamily) := by
  refine ⟨fun hcomp ↦ ?_, ?_⟩
  · rcases (@isCompact_iff_finite_subcover ℕ ⊥ Set.univ).mp
      (@CompactSpace.isCompact_univ ℕ ⊥ hcomp) (fun n : ℕ ↦ ({n} : Set ℕ))
      (fun _ ↦ @isOpen_discrete ℕ ⊥ (@DiscreteTopology.mk ℕ ⊥ rfl) _)
      (fun n _ ↦ mem_iUnion.mpr ⟨n, mem_singleton n⟩) with ⟨t, ht⟩
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset t
    rcases mem_iUnion₂.mp (ht (mem_univ m)) with ⟨n, hnt, hmn⟩
    exact hm (mem_singleton_iff.mp hmn ▸ hnt)
  · refine compactSpace_of_isCompact_univ
      ((@isCompact_iff_finite_subcover ℕ (@roughTopology ℕ ⊥ natIciRoughFamily) Set.univ).mpr
        fun U hU hcov ↦ ?_)
    rcases mem_iUnion.mp (hcov (mem_univ (0 : ℕ))) with ⟨i₀, h0⟩
    have hU0 : @IsRoughOpen ℕ ⊥ natIciRoughFamily (U i₀) := hU i₀
    have huniv : Set.univ ⊆ U i₀ := fun n _ ↦
      hU0.subset_of_mem h0 (Set.mem_Ici.mpr (Nat.zero_le n))
    exact ⟨{i₀}, fun n _ ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, huniv (mem_univ n)⟩⟩

/-- The rough family `x ↦ {x, 2|x|}` on `SorgenfreyLine`. -/
@[expose]
noncomputable def sorgenfreyTwoAbsRoughFamily : RoughFamily SorgenfreyLine where
  toFun x := {x, SorgenfreyLine.ofReal (2 * |x.toReal|)}
  mem_self x := by simp

/-- Theorem 4.6 (connectedness converse witness): `SorgenfreyLine` is disconnected, whereas
`roughTopology sorgenfreyTwoAbsRoughFamily` is connected. -/
theorem counterexample_thm4_6_connected_sorgenfrey :
    ¬ ConnectedSpace SorgenfreyLine ∧
      @ConnectedSpace SorgenfreyLine (roughTopology sorgenfreyTwoAbsRoughFamily) := by
  open TopologicalSpace.SorgenfreyLine in
  refine ⟨fun hconn ↦ ?_, ?_⟩
  · rcases isClopen_iff.mp (SorgenfreyLine.isClopen_Ico (ofReal 0) (ofReal 1)) with hemp | huniv
    · have h0 : ofReal 0 ∈ Set.Ico (ofReal 0) (ofReal 1) :=
        mem_sorgenfreyIco_real_iff.mpr ⟨le_rfl, zero_lt_one⟩
      rw [hemp] at h0; exact h0
    · have h1 : ofReal 1 ∈ Set.Ico (ofReal 0) (ofReal 1) := by rw [huniv]; exact mem_univ _
      rw [mem_sorgenfreyIco_real_iff, toReal_ofReal] at h1; exact lt_irrefl _ h1.2
  · refine @ConnectedSpace.mk SorgenfreyLine (roughTopology sorgenfreyTwoAbsRoughFamily)
      (@PreconnectedSpace.mk SorgenfreyLine (roughTopology sorgenfreyTwoAbsRoughFamily) ?_)
      inferInstance
    rw [@isPreconnected_iff_subset_of_disjoint SorgenfreyLine
      (roughTopology sorgenfreyTwoAbsRoughFamily)]
    intro U V hU hV hsub hdisj; rw [univ_inter] at hdisj
    have hU' : IsRoughOpen sorgenfreyTwoAbsRoughFamily U := hU
    have hV' : IsRoughOpen sorgenfreyTwoAbsRoughFamily V := hV
    have hhelper : ∀ A B : Set SorgenfreyLine,
        IsRoughOpen sorgenfreyTwoAbsRoughFamily A → IsRoughOpen sorgenfreyTwoAbsRoughFamily B →
        Set.univ ⊆ A ∪ B → A ∩ B = ∅ → ofReal 0 ∈ A → Set.univ ⊆ A := by
      intro A B hA hB hAB hABemp h0A
      rcases SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hA.isOpen (ofReal 0) h0A with
        ⟨b, hb0, hIco⟩
      have hbpos : 0 < b.toReal := hb0
      have hpow : ∀ n : ℕ, Set.Ico (ofReal 0) (ofReal ((2 : ℝ) ^ n * b.toReal)) ⊆ A := by
        intro n; induction n with
        | zero => simpa [ofReal_toReal] using hIco
        | succ n ih =>
          intro x hx; rw [mem_sorgenfreyIco_real_iff, pow_succ] at hx
          let p : SorgenfreyLine := ofReal (x.toReal / 2)
          have hp : p ∈ Set.Ico (ofReal 0) (ofReal ((2 : ℝ) ^ n * b.toReal)) := by
            rw [mem_sorgenfreyIco_real_iff, toReal_ofReal]
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hmem : x ∈ sorgenfreyTwoAbsRoughFamily p := by
            rw [sorgenfreyTwoAbsRoughFamily, RoughFamily.mk_apply]
            have heq : ofReal (2 * |p.toReal|) = x := by
              apply SorgenfreyLine.ext
              rw [toReal_ofReal, toReal_ofReal, abs_of_nonneg (by linarith [hx.1])]; ring
            rw [heq]; simp
          exact hA.subset_of_mem (ih hp) hmem
      intro y _; by_contra hyA
      have hyB : y ∈ B := (hAB (mem_univ y)).resolve_left hyA
      have hy0 : y.toReal ≠ 0 := fun h0 ↦
        hyA (by have : y = ofReal 0 := SorgenfreyLine.ext h0; rwa [this])
      let z : SorgenfreyLine := ofReal (2 * |y.toReal|)
      have hzB : z ∈ B := hB.subset_of_mem hyB (by simp [sorgenfreyTwoAbsRoughFamily, z])
      have hzpos : 0 < z.toReal := by
        rw [toReal_ofReal]; have : 0 < |y.toReal| := abs_pos.mpr hy0; linarith
      rcases exists_nat_gt (z.toReal / b.toReal) with ⟨n, hn⟩
      have hlt : z.toReal < (2 : ℝ) ^ n * b.toReal := by
        have hn' : z.toReal < (n : ℝ) * b.toReal := (div_lt_iff₀ hbpos).mp hn
        have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
        nlinarith
      have hmem_inter : z ∈ A ∩ B := ⟨hpow n (mem_sorgenfreyIco_real_iff.mpr ⟨hzpos.le, hlt⟩), hzB⟩
      rw [hABemp] at hmem_inter; exact hmem_inter
    rcases hsub (mem_univ (ofReal 0)) with h0U | h0V
    · exact Or.inl (hhelper U V hU' hV' hsub hdisj h0U)
    · exact Or.inr (hhelper V U hV' hU' (union_comm U V ▸ hsub) (inter_comm U V ▸ hdisj) h0V)

private lemma compactSpace_fip_imp {α : Type*} {t : TopologicalSpace α}
    (hcomp : @CompactSpace α t) {ι : Type*} (C : ι → Set α) (hC : ∀ i, @IsOpen α t (C i)ᶜ)
    (hfip : ∀ s : Finset ι, (⋂ i ∈ s, C i).Nonempty) : (⋂ i, C i).Nonempty := by
  let _ : TopologicalSpace α := t; have _ : CompactSpace α := hcomp
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hcov : Set.univ ⊆ ⋃ i, (C i)ᶜ := fun x _ ↦ by
    by_contra hnx; rw [mem_iUnion, not_exists] at hnx
    have hx : x ∈ ⋂ i, C i := mem_iInter.mpr fun i ↦ not_not.mp (hnx i)
    rw [hemp] at hx; exact hx
  rcases CompactSpace.isCompact_univ.elim_finite_subcover (fun i ↦ (C i)ᶜ) hC hcov with ⟨s, hs⟩
  rcases hfip s with ⟨x, hx⟩
  rcases mem_iUnion₂.mp (hs (mem_univ x)) with ⟨i, his, hxi⟩
  exact hxi (mem_iInter₂.mp hx i his)

private lemma compactSpace_of_fip.{u} {α : Type u} {t : TopologicalSpace α}
    (hfip_imp : ∀ {ι : Type u} (C : ι → Set α), (∀ i, @IsOpen α t (C i)ᶜ) →
      (∀ s : Finset ι, (⋂ i ∈ s, C i).Nonempty) → (⋂ i, C i).Nonempty) :
    @CompactSpace α t := by
  let _ : TopologicalSpace α := t
  refine compactSpace_of_isCompact_univ (isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_)
  by_contra hnofin; rw [not_exists] at hnofin
  have hfip : ∀ s : Finset _, (⋂ i ∈ s, (U i)ᶜ).Nonempty := fun s ↦ by
    rcases not_subset.mp (fun hsub ↦ hnofin s hsub) with ⟨x, _, hnx⟩
    exact ⟨x, mem_iInter₂.mpr fun i his hxi ↦ hnx (mem_iUnion₂.mpr ⟨i, his, hxi⟩)⟩
  rcases hfip_imp (fun i ↦ (U i)ᶜ) (fun i ↦ by simpa using hU i) hfip with ⟨x, hx⟩
  rcases mem_iUnion.mp (hcov (mem_univ x)) with ⟨i, hxi⟩
  exact mem_iInter.mp hx i hxi

/-- Theorem 4.7(i): `(X, roughTopology ℱ)` is compact iff every family of `ℱ`-closed sets with the
finite intersection property has nonempty intersection. -/
theorem compactSpace_roughTopology_iff_fip.{u} {X : Type u} [TopologicalSpace X]
    (ℱ : RoughFamily X) :
    @CompactSpace X (roughTopology ℱ) ↔
      ∀ {ι : Type u} (C : ι → Set X), (∀ i, IsRoughClosed ℱ (C i)) →
        (∀ t : Finset ι, (⋂ i ∈ t, C i).Nonempty) → (⋂ i, C i).Nonempty := by
  refine ⟨fun hcomp {ι} C hC hfip ↦
      compactSpace_fip_imp hcomp C (fun i ↦ (hC i).isRoughOpen_compl) hfip,
    fun hfip_imp ↦ compactSpace_of_fip fun {ι} (C : ι → Set X) hC hfip ↦
      hfip_imp C (fun i ↦ isRoughClosed_iff_isRoughOpen_compl.mpr (hC i)) hfip⟩

/-- Theorem 4.7(ii): `(X, roughTopology ℱ)` is connected iff `X` is nonempty and `∅` and
`Set.univ` are the only subsets both `ℱ`-open and `ℱ`-closed. -/
theorem connectedSpace_roughTopology_iff_clopen {X : Type*} [TopologicalSpace X]
    (ℱ : RoughFamily X) :
    @ConnectedSpace X (roughTopology ℱ) ↔
      Nonempty X ∧ ∀ A : Set X, IsRoughOpen ℱ A → IsRoughClosed ℱ A → A = ∅ ∨ A = Set.univ := by
  rw [@connectedSpace_iff_clopen X (roughTopology ℱ)]
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun h A hAo hAc ↦ h A ⟨isClosed_roughTopology_iff.mpr hAc, hAo⟩,
    fun h A hAcl ↦ h A hAcl.2 (isClosed_roughTopology_iff.mp hAcl.1)⟩

end CompactnessAndConnectedness

/-! ### Theorem 4.8: Rough continuity and rough homeomorphisms via `roughTopology` -/

section Theorem4_8

private def homeomorph_toEquiv {α β : Type*}
    {t₁ : TopologicalSpace α} {t₂ : TopologicalSpace β} (h : @Homeomorph α β t₁ t₂) : α ≃ β :=
  let _ : TopologicalSpace α := t₁; let _ : TopologicalSpace β := t₂; h.toEquiv

private lemma homeomorph_to_components {α β : Type*}
    {t₁ : TopologicalSpace α} {t₂ : TopologicalSpace β} (h : @Homeomorph α β t₁ t₂) :
    @Continuous α β t₁ t₂ (homeomorph_toEquiv h) ∧
      @Continuous β α t₂ t₁ (homeomorph_toEquiv h).symm := by
  let _ : TopologicalSpace α := t₁; let _ : TopologicalSpace β := t₂
  exact ⟨h.continuous_toFun, h.continuous_invFun⟩

private def homeomorph_of_components {α β : Type*}
    {t₁ : TopologicalSpace α} {t₂ : TopologicalSpace β} (e : α ≃ β)
    (hf : @Continuous α β t₁ t₂ e) (hg : @Continuous β α t₂ t₁ e.symm) :
    @Homeomorph α β t₁ t₂ := by
  let _ : TopologicalSpace α := t₁; let _ : TopologicalSpace β := t₂
  exact { toEquiv := e, continuous_toFun := hf, continuous_invFun := hg }

private lemma isHomeomorph_to_components {α β : Type*}
    {t₁ : TopologicalSpace α} {t₂ : TopologicalSpace β} {f : α → β}
    (hf : @IsHomeomorph α β t₁ t₂ f) :
    ∃ (g : β → α), Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      @Continuous α β t₁ t₂ f ∧ @Continuous β α t₂ t₁ g := by
  let _ : TopologicalSpace α := t₁; let _ : TopologicalSpace β := t₂
  let e := hf.homeomorph
  exact ⟨e.symm, e.left_inv, e.right_inv, e.continuous_toFun, e.continuous_invFun⟩

private lemma isHomeomorph_of_bijective_continuous {α β : Type*}
    {t₁ : TopologicalSpace α} {t₂ : TopologicalSpace β} {f : α → β} {g : β → α}
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (hf : @Continuous α β t₁ t₂ f) (hg : @Continuous β α t₂ t₁ g) :
    @IsHomeomorph α β t₁ t₂ f := by
  let _ : TopologicalSpace α := t₁; let _ : TopologicalSpace β := t₂
  let h : α ≃ₜ β :=
    { toFun := f, invFun := g, left_inv := hl, right_inv := hr,
      continuous_toFun := hf, continuous_invFun := hg }
  exact h.isHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `(ℱ, ℒ)`-continuity of `f : X → Y` is equivalent to continuity between `roughTopology ℱ`
and `roughTopology ℒ`. -/
theorem isRoughContinuous_iff_continuous_roughTopology {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} :
    IsRoughContinuous ℱ ℒ f ↔ @Continuous X Y (roughTopology ℱ) (roughTopology ℒ) f := by
  rw [@continuous_def X Y (roughTopology ℱ) (roughTopology ℒ), isRoughContinuous_iff]
  rfl

/-- Theorem 4.8 (unbundled): `f : X → Y` is an `(ℱ, ℒ)`-homeomorphism iff `f` is a
homeomorphism between `(X, roughTopology ℱ)` and `(Y, roughTopology ℒ)`. -/
theorem isRoughHomeomorph_iff_isHomeomorph_roughTopology {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} :
    IsRoughHomeomorph ℱ ℒ f ↔ @IsHomeomorph X Y (roughTopology ℱ) (roughTopology ℒ) f := by
  constructor
  · rintro ⟨g, hleft, hright, hf, hg⟩
    exact isHomeomorph_of_bijective_continuous hleft hright
      (isRoughContinuous_iff_continuous_roughTopology.mp hf)
      (isRoughContinuous_iff_continuous_roughTopology.mp hg)
  · intro hf
    rcases isHomeomorph_to_components hf with ⟨g, hl, hr, hfc, hgc⟩
    exact ⟨g, hl, hr,
      isRoughContinuous_iff_continuous_roughTopology.mpr hfc,
      isRoughContinuous_iff_continuous_roughTopology.mpr hgc⟩

/-- Bundled equivalence between `RoughHomeomorph ℱ ℒ` and
`@Homeomorph X Y (roughTopology ℱ) (roughTopology ℒ)`. -/
def RoughHomeomorph.equivHomeomorphRoughTopology {ℱ : RoughFamily X} {ℒ : RoughFamily Y} :
    RoughHomeomorph ℱ ℒ ≃ (@Homeomorph X Y (roughTopology ℱ) (roughTopology ℒ)) where
  toFun e := homeomorph_of_components e.toEquiv
    (isRoughContinuous_iff_continuous_roughTopology.mp e.roughContinuous_toFun)
    (isRoughContinuous_iff_continuous_roughTopology.mp e.roughContinuous_invFun)
  invFun h :=
    { toEquiv := @homeomorph_toEquiv X Y (roughTopology ℱ) (roughTopology ℒ) h
      roughContinuous_toFun := isRoughContinuous_iff_continuous_roughTopology.mpr
        (@homeomorph_to_components X Y (roughTopology ℱ) (roughTopology ℒ) h).1
      roughContinuous_invFun := isRoughContinuous_iff_continuous_roughTopology.mpr
        (@homeomorph_to_components X Y (roughTopology ℱ) (roughTopology ℒ) h).2 }
  left_inv _ := by ext; rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Theorem 4.8: `(X, τ)` and `(Y, ζ)` are `(ℱ, ℒ)`-rough homeomorphic iff
`(X, roughTopology ℱ)` and `(Y, roughTopology ℒ)` are homeomorphic. -/
theorem areRoughHomeomorphic_iff_nonempty_homeomorph_roughTopology
    {ℱ : RoughFamily X} {ℒ : RoughFamily Y} :
    AreRoughHomeomorphic ℱ ℒ ↔
      Nonempty (@Homeomorph X Y (roughTopology ℱ) (roughTopology ℒ)) :=
  RoughHomeomorph.equivHomeomorphRoughTopology.nonempty_congr

end Theorem4_8

end Papers.arxiv_2607_22018
