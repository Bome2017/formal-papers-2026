module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2607_12980.AuxiliarySets
public import Papers.arxiv_2607_12980.PosetConstruction
public import Papers.arxiv_2607_12980.PosetDecomp
public import Papers.arxiv_2607_12980.PosetLayering
public import Papers.arxiv_2607_12980.RefinedRegularity

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_12980.AsymptoticCounting

/-! # Local Profile Bounds and Upper Bound on Universal Posets
Completes *Even smaller universal posets* (`arXiv:2607.12980v1` by József Balogh, Ramon I. Garcia,
and Marcelo Sales) under standard Lean axioms, bounding local profiles for $x \notin S$, $x \in
S$, and their template sum, and proving Theorem 1.2:
`exists_universal_poset_bound` and `minUniversalPosetCard_le_two_rpow`. Source discrepancies:
None. -/
public section
open Finset
namespace Papers.arxiv_2607_12980
/-- Classical decidability of adjacency in `posetCompGraph inst`. -/
noncomputable local instance instDecidableRelPosetCompGraph {n : ℕ}
    (inst : PartialOrder (Fin n)) : DecidableRel (posetCompGraph inst).Adj := Classical.decRel _

/-! ### Relabeling and Per-Poset Regularity Decomposition -/
/-- Pushforward partial order on `Fin n` induced by `inst` along `ψ : Fin n ≃ Fin n`. -/
@[instance_reducible] def relabeledPosetOrder {n : ℕ} (inst : PartialOrder (Fin n))
    (ψ : Fin n ≃ Fin n) : PartialOrder (Fin n) :=
  @PartialOrder.lift (Fin n) (Fin n) inst ψ.symm ψ.symm.injective
/-- Order characterization for `relabeledPosetOrder`. -/
@[simp] lemma relabeledPosetOrder_le {n : ℕ} (inst : PartialOrder (Fin n)) (ψ : Fin n ≃ Fin n)
    (x y : Fin n) : (relabeledPosetOrder inst ψ).le x y ↔ inst.le (ψ.symm x) (ψ.symm y) := Iff.rfl
/-- A refined `ε`-regular partition of `posetCompGraph inst` respecting `layerBlock hk inst`,
with between `k` and `M` non-exceptional parts. -/
structure PosetRegularDecomp {n k : ℕ} (hk : 1 ≤ k) (M : ℕ) (ε : ℝ)
    (inst : PartialOrder (Fin n)) where
  /-- Underlying `ε`-regular partition of the comparability graph. -/
  partReg : RegularPartition (posetCompGraph inst) ε
  /-- Lower bound `k ≤ t` on the number of non-exceptional parts. -/
  ht_ge : k ≤ partReg.t
  /-- Upper bound `t ≤ M` on the number of non-exceptional parts. -/
  ht_le : partReg.t ≤ M
  /-- Block assignment map sending each part index to its containing layer block. -/
  omega : Fin partReg.t → Fin k
  /-- Refinement property `V_i ⊆ W_{ω(i)}` for every non-exceptional part. -/
  part_subset : ∀ i : Fin partReg.t, partReg.part i ⊆ layerBlock hk inst (omega i)
section DecompProjections
variable {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ} {inst : PartialOrder (Fin n)}
  (D : PosetRegularDecomp hk M ε inst)
private noncomputable abbrev PosetRegularDecomp.bij : Fin n ≃ Fin n :=
  regularPartitionBijection inst D.partReg D.omega
/-- Combinatorial template `X(P)` associated to `D` at density threshold `δ`. -/
noncomputable abbrev PosetRegularDecomp.template (δ : ℝ) : RegularTemplate n k M :=
  templateOfPartition inst D.partReg D.ht_ge D.ht_le D.omega δ
/-- Combined auxiliary set `φ(P) = S_1(P) ∪ S_2(X(P))` associated to `D` at threshold `δ`. -/
noncomputable abbrev PosetRegularDecomp.auxSet (δ : ℝ) : Finset (Fin n) :=
  partitionAuxSet hk inst D.partReg D.ht_ge D.ht_le D.omega δ
/-- Relabeled partial order on `Fin n` pushed forward along `D.bij`. -/
@[instance_reducible] noncomputable def PosetRegularDecomp.relabeled : PartialOrder (Fin n) :=
  relabeledPosetOrder inst D.bij
private noncomputable abbrev PosetRegularDecomp.setS1 (δ : ℝ) : Finset (Fin n) :=
  auxHighDegSet hk inst D.partReg δ D.bij
private noncomputable abbrev PosetRegularDecomp.graphAux (δ : ℝ) : SimpleGraph (Fin n) :=
  auxGraph hk inst D.partReg δ D.bij
private lemma PosetRegularDecomp.auxSet_eq_union (δ : ℝ) :
    D.auxSet δ = D.setS1 δ ∪ templateSetS2 (D.template δ) :=
  partitionAuxSet_def hk inst D.partReg D.ht_ge D.ht_le D.omega δ
private lemma image_part_of_template_eq {δ : ℝ} {X : RegularTemplate n k M}
    (hX : D.template δ = X) (i : Fin D.partReg.t) : Finset.image D.bij (D.partReg.part i) =
      templateInterval X (i.cast (congrArg RegularTemplate.t hX)) := by
  subst hX; exact regularPartitionBijection_image_part inst D.partReg D.omega i
private lemma omega_of_template_eq {δ : ℝ} {X : RegularTemplate n k M} (hX : D.template δ = X)
    (i : Fin D.partReg.t) : X.omega (i.cast (congrArg RegularTemplate.t hX)) = D.omega i := by
  subst hX; rfl
private lemma symChi_of_template_eq {δ : ℝ} {X : RegularTemplate n k M} (hX : D.template δ = X)
    {i j : Fin D.partReg.t} (hij : i ≠ j) :
    symChi X.chi (i.cast (congrArg RegularTemplate.t hX))
      (j.cast (congrArg RegularTemplate.t hX)) =
      pairColorOf (posetCompGraph inst) ε δ (D.partReg.part i) (D.partReg.part j) := by
  subst hX; exact symChi_partitionChi_of_ne inst D.partReg δ hij
end DecompProjections
private lemma templateInterval_pairwiseDisjoint {n k M : ℕ} (X : RegularTemplate n k M) :
    Pairwise fun i j : Fin X.t ↦ Disjoint (templateInterval X i) (templateInterval X j) := by
  intro i j hij; rw [templateInterval_def, templateInterval_def]
  exact intervalPart_pairwiseDisjoint n X.ell X.t ((omegaBar X.omega).injective.ne hij)
private lemma exists_mem_templateInterval_iff {n k M : ℕ} (X : RegularTemplate n k M) {y : Fin n}
    {jy₀ : Fin X.t} (hy : y ∈ templateInterval X jy₀) (P : Fin X.t → Prop) :
    (∃ jy : Fin X.t, y ∈ templateInterval X jy ∧ P jy) ↔ P jy₀ :=
  ⟨fun ⟨jy, hy', hp⟩ ↦ (by
      by_contra hne
      exact Finset.disjoint_left.1 (templateInterval_pairwiseDisjoint X hne) hy' hy : jy = jy₀) ▸
    hp, fun hp ↦ ⟨jy₀, hy, hp⟩⟩
/-- Family of relabeled partial orders on `Fin n` arising from `decomp`. -/
noncomputable def relabeledFamily {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst) :
    Set (PartialOrder (Fin n)) := Set.range fun inst ↦ (decomp inst).relabeled
/-- Auxiliary set assignment on `relabeledFamily decomp` via canonical preimage selection. -/
noncomputable def relabeledAuxMap {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst) (δ : ℝ)
    (inst' : PartialOrder (Fin n)) : Finset (Fin n) := by
  classical exact if h : inst' ∈ relabeledFamily decomp
    then (decomp (Classical.choose h)).auxSet δ else ∅
private lemma relabeledAuxMap_of_mem {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst) (δ : ℝ)
    {inst' : PartialOrder (Fin n)} (h : inst' ∈ relabeledFamily decomp) :
    relabeledAuxMap decomp δ inst' = (decomp (Classical.choose h)).auxSet δ := by
  classical rw [relabeledAuxMap]; split_ifs; rfl
/-- Universality of `UniversalGroundSet (relabeledFamily decomp) (relabeledAuxMap decomp δ)` for
all `n`-element posets in any universe `u`. -/
theorem isUniversalForCard_universalGroundSet_relabeled.{u} {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst) (δ : ℝ) :
    IsUniversalForCard.{u} n
      (UniversalGroundSet (relabeledFamily decomp) (relabeledAuxMap decomp δ)) :=
  isUniversalForCard_of_forall_fin fun inst ↦ ⟨@posetToUniversalEmb_of_equiv n (Fin n) inst
    (decomp inst).bij (relabeledFamily decomp) (relabeledAuxMap decomp δ) ⟨inst, rfl⟩⟩
/-- Set of local compressed profiles `(U, D)` at `(S, x)` arising from posets whose regularity
decomposition has template `X` and auxiliary set `S`. -/
noncomputable def templateProfileFinset {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst) (δ : ℝ)
    (X : RegularTemplate n k M) (S : Finset (Fin n)) (x : Fin n) :
    Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical exact Finset.univ.filter fun p ↦ ∃ inst₀ : PartialOrder (Fin n),
    (decomp inst₀).template δ = X ∧ (decomp inst₀).auxSet δ = S ∧
    compressedUpset (decomp inst₀).relabeled S x = p.1 ∧
    compressedDownset (decomp inst₀).relabeled S x = p.2
/-- Membership characterization for `templateProfileFinset`. -/
@[simp] lemma mem_templateProfileFinset {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    {decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst} {δ : ℝ}
    {X : RegularTemplate n k M} {S : Finset (Fin n)} {x : Fin n}
    {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ templateProfileFinset decomp δ X S x ↔ ∃ inst₀ : PartialOrder (Fin n),
      (decomp inst₀).template δ = X ∧ (decomp inst₀).auxSet δ = S ∧
      compressedUpset (decomp inst₀).relabeled S x = p.1 ∧
      compressedDownset (decomp inst₀).relabeled S x = p.2 := by
  classical simp [templateProfileFinset]
private lemma card_localProfileFinset_le_sum_templates {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst) (δ : ℝ)
    (S : Finset (Fin n)) (x : Fin n) :
    #(localProfileFinset (relabeledFamily decomp) (relabeledAuxMap decomp δ) S x) ≤
      ∑ X ∈ templateFinset n k M ε, #(templateProfileFinset decomp δ X S x) := by
  classical refine (Finset.card_le_card fun p hp ↦ ?_).trans Finset.card_biUnion_le
  obtain ⟨inst', hinst', hφ, hU, hD⟩ := mem_localProfileFinset.1 hp
  let inst₀ := Classical.choose hinst'
  have hrel : (decomp inst₀).relabeled = inst' := Classical.choose_spec hinst'
  exact Finset.mem_biUnion.2 ⟨(decomp inst₀).template δ,
    templateOfPartition_mem_templateFinset _ _ _ _ _ _, mem_templateProfileFinset.2
      ⟨inst₀, rfl, (relabeledAuxMap_of_mem decomp δ hinst').symm.trans hφ, hrel ▸ hU, hrel ▸ hD⟩⟩

/-! ### Local Profile Bound When `x ∉ S` -/
private noncomputable def greyCandSet {n k M : ℕ} (X : RegularTemplate n k M) (ix : Fin X.t) :
    Finset (Fin n) :=
  ((greyReducedGraphOfChi X.chi).neighborFinset ix).biUnion (templateInterval X)
private lemma notMem_greyCandSet_of_ne_grey {n k M : ℕ} (X : RegularTemplate n k M) (ix : Fin X.t)
    {jy : Fin X.t} {y : Fin n} (hy : y ∈ templateInterval X jy)
    (hng : symChi X.chi ix jy ≠ .grey) : y ∉ greyCandSet X ix := by
  intro hyg; obtain ⟨j', hj'_nb, hyj'⟩ := Finset.mem_biUnion.1 hyg
  have hj' : j' = jy := by
    by_contra hne; exact Finset.disjoint_left.1 (templateInterval_pairwiseDisjoint X hne) hyj' hy
  exact hng ((greyReducedGraphOfChi_adj X.chi ix jy).1
    ((SimpleGraph.mem_neighborFinset _ _ _).1 (hj' ▸ hj'_nb))).2
private lemma caseA_nonNeighbor_iff {n k M : ℕ} {hk : 1 ≤ k} {ε δ : ℝ}
    {inst₀ : PartialOrder (Fin n)} (D : PosetRegularDecomp hk M ε inst₀)
    {X : RegularTemplate n k M} (hX : D.template δ = X) {S U U_d : Finset (Fin n)} {x y : Fin n}
    (hx : x ∉ S) (hU : compressedUpset D.relabeled S x = U)
    (hD : compressedDownset D.relabeled S x = U_d) {i₀ : Fin D.partReg.t}
    (hxi₀ : D.bij.symm x ∈ D.partReg.part i₀) (ix : Fin X.t)
    (hix_eq : i₀.cast (congrArg RegularTemplate.t hX) = ix) (hxy : x ≠ y)
    (hnadj : ¬ (D.graphAux δ).Adj x y) :
    (y ∈ U ↔ ∃ jy : Fin X.t, y ∈ templateInterval X jy ∧ X.omega ix < X.omega jy ∧
      (symChi X.chi ix jy = .black ∨ ∃ hyg : y ∈ greyCandSet X ix,
        decide ((⟨y, hyg⟩ : greyCandSet X ix).1 ∈ U ∪ U_d) = true)) ∧
    (y ∈ U_d ↔ ∃ jy : Fin X.t, y ∈ templateInterval X jy ∧ X.omega jy < X.omega ix ∧
      (symChi X.chi ix jy = .black ∨ ∃ hyg : y ∈ greyCandSet X ix,
        decide ((⟨y, hyg⟩ : greyCandSet X ix).1 ∈ U ∪ U_d) = true)) := by
  obtain ⟨j₀, hyj₀⟩ := exists_mem_part_of_notMem_V0 inst₀ D.partReg
    (notMem_V0_of_not_adj_auxGraph hk inst₀ D.partReg δ D.bij hxy hnadj).2
  let jy : Fin X.t := j₀.cast (congrArg RegularTemplate.t hX)
  have hy_int : y ∈ templateInterval X jy := image_part_of_template_eq D hX j₀ ▸
    Finset.mem_image.2 ⟨D.bij.symm y, hyj₀, D.bij.apply_symm_apply y⟩
  rw [exists_mem_templateInterval_iff X hy_int, exists_mem_templateInterval_iff X hy_int]
  have hij₀ := part_ne_of_not_adj_auxGraph hk inst₀ D.partReg δ D.bij D.part_subset
    hxy hnadj hxi₀ hyj₀
  have hix_ne_jy : ix ≠ jy := fun h ↦ hij₀ (Fin.cast_injective _ (hix_eq.trans h))
  have hω_ne : X.omega ix ≠ X.omega jy := by
    rw [← hix_eq, omega_of_template_eq D hX i₀, omega_of_template_eq D hX j₀]
    exact omega_ne_of_not_adj_auxGraph hk inst₀ D.partReg δ D.bij D.part_subset
      hxy hnadj hxi₀ hyj₀
  have hcol_eq : symChi X.chi ix jy =
      pairColorOf (posetCompGraph inst₀) ε δ (D.partReg.part i₀) (D.partReg.part j₀) :=
    hix_eq ▸ symChi_of_template_eq D hX hij₀
  have hyU : y ∈ U ↔ inst₀.le (D.bij.symm x) (D.bij.symm y) := by
    rw [← hU, compressedUpset_of_notMem _ hx, PosetRegularDecomp.relabeled, mem_closedUpset,
      relabeledPosetOrder_le]
  have hyD : y ∈ U_d ↔ inst₀.le (D.bij.symm y) (D.bij.symm x) := by
    rw [← hD, compressedDownset_of_notMem _ hx, PosetRegularDecomp.relabeled, mem_closedDownset,
      relabeledPosetOrder_le]
  have hnle {p q : Fin D.partReg.t} {u v : Fin n} (hlt : D.omega p < D.omega q)
      (hu : u ∈ D.partReg.part p) (hv : v ∈ D.partReg.part q) : ¬ inst₀.le v u := fun hvu ↦
    @not_le_of_gt (Fin n) inst₀.toPreorder _ _
      (layerBlock_lt_of_comparable hk inst₀ hlt (D.part_subset p hu) (D.part_subset q hv)
        (Or.inr hvu)) hvu
  have hnle2 (hlt : X.omega ix < X.omega jy) : ¬ inst₀.le (D.bij.symm y) (D.bij.symm x) :=
    hnle (by rwa [← omega_of_template_eq D hX i₀, ← omega_of_template_eq D hX j₀, hix_eq])
      hxi₀ hyj₀
  have hnle1 (hgt : X.omega jy < X.omega ix) : ¬ inst₀.le (D.bij.symm x) (D.bij.symm y) :=
    hnle (by rwa [← omega_of_template_eq D hX j₀, ← omega_of_template_eq D hX i₀, hix_eq])
      hyj₀ hxi₀
  cases hcol : symChi X.chi ix jy
  · exact absurd (hcol_eq.symm.trans hcol)
      (pairColorOf_ne_red_of_not_adj_auxGraph hk inst₀ D.partReg δ D.bij hxy hnadj hxi₀ hyj₀)
  · obtain ⟨hn1, hn2⟩ := incomparable_of_not_adj_auxGraph_white hk inst₀ D.partReg δ D.bij
      hxy hnadj hxi₀ hyj₀ (hcol_eq.symm.trans hcol)
    have hng := notMem_greyCandSet_of_ne_grey X ix hy_int (by simp [hcol])
    simp [hyU, hyD, hn1, hn2, hng]
  · have hyg : y ∈ greyCandSet X ix := Finset.mem_biUnion.2 ⟨jy,
      (SimpleGraph.mem_neighborFinset _ _ _).2 ((greyReducedGraphOfChi_adj _ _ _).2
        ⟨hix_ne_jy, hcol⟩), hy_int⟩
    simp only [reduceCtorEq, false_or, exists_prop, hyg, true_and, decide_eq_true_eq]
    rcases lt_or_gt_of_ne hω_ne with hlt | hgt
    · simp only [hlt, not_lt_of_gt hlt, true_and, false_and, hyU, hyD, hnle2 hlt,
        Finset.mem_union]; tauto
    · simp only [hgt, not_lt_of_gt hgt, true_and, false_and, hyU, hyD, hnle1 hgt,
        Finset.mem_union]; tauto
  · have hng := notMem_greyCandSet_of_ne_grey X ix hy_int (by simp [hcol])
    have hcomp := ((posetCompGraph_adj inst₀ _ _).1 (adj_posetCompGraph_of_not_adj_auxGraph_black
      hk inst₀ D.partReg δ D.bij hxy hnadj hxi₀ hyj₀ (hcol_eq.symm.trans hcol))).2
    rcases lt_or_gt_of_ne hω_ne with hlt | hgt
    · simp [hyU, hyD, hcomp.resolve_right (hnle2 hlt), hnle2 hlt, hlt, not_lt_of_gt hlt, hng]
    · simp [hyU, hyD, hcomp.resolve_left (hnle1 hgt), hnle1 hgt, hgt, not_lt_of_gt hgt, hng]

/-- Local profile bound for `x ∉ S`: when `2 * n / √k ≤ n - 1` and every decomposition has a
triangle-free grey reduced graph, the profile count is at most
`(∑_{z ≤ m₁} C(n, z) 3^z) * 2^{n/2}`. -/
theorem card_templateProfileFinset_le_of_notMem {n k M : ℕ} {hk : 1 ≤ k} {ε δ : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst)
    (hdeg_lt : 2 * (n : ℝ) / Real.sqrt (k : ℝ) ≤ (n : ℝ) - 1)
    (hcf_all : ∀ inst₀ : PartialOrder (Fin n),
      (greyReducedGraphOfChi (partitionChi inst₀ (decomp inst₀).partReg δ)).CliqueFree 3)
    (X : RegularTemplate n k M) (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) :
    (#(templateProfileFinset decomp δ X S x) : ℝ) ≤
      (∑ z ∈ Finset.range (⌊2 * (n : ℝ) / Real.sqrt (k : ℝ)⌋₊ + 1),
        (n.choose z : ℝ) * (3 : ℝ) ^ z) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  classical let m₁ : ℕ := ⌊2 * (n : ℝ) / Real.sqrt (k : ℝ)⌋₊
  set T := templateProfileFinset decomp δ X S x
  rcases T.eq_empty_or_nonempty with h_emp | ⟨p₀, hp₀⟩
  · rw [h_emp, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨inst_w, hX_w, hS_w, _, _⟩ := mem_templateProfileFinset.1 hp₀
  have hxS₁_w : x ∉ (decomp inst_w).setS1 δ := fun h ↦
    hx (hS_w ▸ ((decomp inst_w).auxSet_eq_union δ ▸ Finset.mem_union_left _ h))
  have hxS₂ : x ∉ templateSetS2 X := fun h ↦
    hx (hS_w ▸ ((decomp inst_w).auxSet_eq_union δ ▸ Finset.mem_union_right _ (hX_w.symm ▸ h)))
  obtain ⟨iw, hxiw⟩ := exists_mem_part_of_notMem_V0 inst_w (decomp inst_w).partReg
    (notMem_V0_of_notMem_auxHighDegSet hk inst_w _ δ _ hxS₁_w hdeg_lt)
  let ix : Fin X.t := iw.cast (congrArg RegularTemplate.t hX_w)
  have hix_mem : x ∈ templateInterval X ix := image_part_of_template_eq (decomp inst_w) hX_w iw ▸
    Finset.mem_image.2 ⟨_, hxiw, (decomp inst_w).bij.apply_symm_apply x⟩
  have hcf_X : (greyReducedGraphOfChi X.chi).CliqueFree 3 := by subst hX_w; exact hcf_all inst_w
  have hgrey_card : (#(greyCandSet X ix) : ℝ) ≤ (n : ℝ) / 2 :=
    card_biUnion_neighborFinset_templateInterval_le X ix
      (degree_grey_le_of_not_subset_templateSetS2 X hcf_X ix fun hsub ↦ hxS₂ (hsub hix_mem))
  let Target := (Σ Z : {Z : Finset (Fin n) // #Z ≤ m₁}, Z.1 → Fin 3) × (greyCandSet X ix → Bool)
  let enc : {p // p ∈ T} → Target := fun q ↦
    let inst₀ := Classical.choose (mem_templateProfileFinset.1 q.2)
    let hs := Classical.choose_spec (mem_templateProfileFinset.1 q.2)
    have hxS₁ : x ∉ (decomp inst₀).setS1 δ := fun h ↦
      hx (hs.2.1 ▸ ((decomp inst₀).auxSet_eq_union δ ▸ Finset.mem_union_left _ h))
    have hZ_le : #(((decomp inst₀).graphAux δ).neighborFinset x) ≤ m₁ := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.le_floor (degree_auxGraph_lt_of_notMem_auxHighDegSet hk inst₀ _ δ _ hxS₁).le
    (⟨⟨((decomp inst₀).graphAux δ).neighborFinset x, hZ_le⟩,
      fun y ↦ if y.1 ∈ q.1.1 then 0 else if y.1 ∈ q.1.2 then 1 else 2⟩,
     fun y ↦ decide (y.1 ∈ q.1.1 ∪ q.1.2))
  let predA (val : Fin 3) (ord : Fin X.t → Prop) (t : Target) (y : Fin n) : Prop :=
    if y = x then True else if hyZ : y ∈ t.1.1.1 then t.1.2 ⟨y, hyZ⟩ = val
    else ∃ jy : Fin X.t, y ∈ templateInterval X jy ∧ ord jy ∧
      (symChi X.chi ix jy = .black ∨ ∃ hyg : y ∈ greyCandSet X ix, t.2 ⟨y, hyg⟩ = true)
  have hrec : ∀ (q : {p // p ∈ T}) (y : Fin n),
      (y ∈ q.1.1 ↔ predA 0 (X.omega ix < X.omega ·) (enc q) y) ∧
      (y ∈ q.1.2 ↔ predA 1 (X.omega · < X.omega ix) (enc q) y) := by
    rintro ⟨⟨U, D⟩, hp⟩ y; let inst₀ := Classical.choose (mem_templateProfileFinset.1 hp)
    have hsp := Classical.choose_spec (mem_templateProfileFinset.1 hp)
    have hU : compressedUpset (decomp inst₀).relabeled S x = U := hsp.2.2.1
    have hD : compressedDownset (decomp inst₀).relabeled S x = D := hsp.2.2.2
    have hUD : U ∩ D = {x} :=
      (congrArg₂ (· ∩ ·) hU hD).symm.trans (compressedUpset_inter_compressedDownset _ S x)
    dsimp only [predA]; split_ifs with hxy hyZ
    · subst hxy; exact ⟨iff_of_true (hU ▸ self_mem_compressedUpset _ _ _) trivial,
        iff_of_true (hD ▸ self_mem_compressedDownset _ _ _) trivial⟩
    · dsimp only [enc]; have hnb : ¬ (y ∈ U ∧ y ∈ D) := fun hb ↦
        hxy (Finset.mem_singleton.1 (hUD ▸ Finset.mem_inter.2 hb))
      by_cases h1 : y ∈ U <;> by_cases h2 : y ∈ D <;> simp_all
    · dsimp only [enc] at hyZ ⊢
      have hxS₁ : x ∉ (decomp inst₀).setS1 δ := fun h ↦
        hx (hsp.2.1 ▸ ((decomp inst₀).auxSet_eq_union δ ▸ Finset.mem_union_left _ h))
      obtain ⟨i₀, hxi₀⟩ := exists_mem_part_of_notMem_V0 inst₀ (decomp inst₀).partReg
        (notMem_V0_of_notMem_auxHighDegSet hk inst₀ _ δ _ hxS₁ hdeg_lt)
      have hi₀_eq : i₀.cast (congrArg RegularTemplate.t hsp.1) = ix := by
        have hm := image_part_of_template_eq (decomp inst₀) hsp.1 i₀ ▸
          Finset.mem_image.2 ⟨_, hxi₀, (decomp inst₀).bij.apply_symm_apply x⟩
        by_contra hne_i
        exact Finset.disjoint_left.1 (templateInterval_pairwiseDisjoint X hne_i) hm hix_mem
      exact caseA_nonNeighbor_iff (decomp inst₀) hsp.1 hx hU hD hxi₀ ix hi₀_eq (Ne.symm hxy)
        fun hadj ↦ hyZ ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)
  have henc_inj : Function.Injective enc := fun q₁ q₂ heq ↦
    Subtype.ext (Prod.ext (Finset.ext fun y ↦ by rw [(hrec q₁ y).1, (hrec q₂ y).1, heq])
      (Finset.ext fun y ↦ by rw [(hrec q₁ y).2, (hrec q₂ y).2, heq]))
  have hcard_nat : #T ≤
      (∑ z ∈ Finset.range (m₁ + 1), n.choose z * 3 ^ z) * 2 ^ #(greyCandSet X ix) :=
    (Fintype.card_coe T).symm.trans_le ((Fintype.card_le_of_injective enc henc_inj).trans_eq
      (by rw [Fintype.card_prod, card_sigma_finset_card_le_fun_fin, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe]))
  have hc : (#T : ℝ) ≤ Nat.cast ((∑ z ∈ Finset.range (m₁ + 1), n.choose z * 3 ^ z) *
      2 ^ #(greyCandSet X ix)) := Nat.cast_le.2 hcard_nat
  push_cast at hc; rw [← Real.rpow_natCast] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hgrey_card) (by positivity))

/-! ### Local Profile Bound When `x ∈ S` -/
private noncomputable def reconstructedWa {n k M : ℕ} (X : RegularTemplate n k M)
    (a : Fin k) (v0Class : intervalZero n X.ell → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun y : Fin n ↦ if hy0 : y ∈ intervalZero n X.ell then v0Class ⟨y, hy0⟩ = 0
    else ∃ j : Fin X.t, y ∈ templateInterval X j ∧ X.omega j = a
private noncomputable def reconstructedBlockLt {n k M : ℕ} (X : RegularTemplate n k M)
    (a : Fin k) (v0Class : intervalZero n X.ell → Fin 3) (y : Fin n) : Prop :=
  if hy0 : y ∈ intervalZero n X.ell then v0Class ⟨y, hy0⟩ = 1
  else ∃ j : Fin X.t, y ∈ templateInterval X j ∧ X.omega j < a
private noncomputable def v0ClassOfDecomp {n k M : ℕ} {hk : 1 ≤ k} {ε : ℝ}
    {inst₀ : PartialOrder (Fin n)} (D : PosetRegularDecomp hk M ε inst₀)
    (X : RegularTemplate n k M) (a : Fin k) (y : intervalZero n X.ell) : Fin 3 :=
  let b := consecutiveBlockIdx hk (layerOrdEquiv inst₀ (D.bij.symm y.1))
  if b = a then 0 else if b < a then 1 else 2
private lemma exists_part_of_notMem_intervalZero {n k M : ℕ} {hk : 1 ≤ k} {ε δ : ℝ}
    {inst₀ : PartialOrder (Fin n)} (D : PosetRegularDecomp hk M ε inst₀)
    {X : RegularTemplate n k M} (hX : D.template δ = X) {y : Fin n}
    (hy0 : y ∉ intervalZero n X.ell) : ∃ jy : Fin X.t, y ∈ templateInterval X jy ∧
      consecutiveBlockIdx hk (layerOrdEquiv inst₀ (D.bij.symm y)) = X.omega jy := by
  subst hX; obtain ⟨j₀, hyj₀⟩ := exists_mem_part_of_notMem_V0 inst₀ D.partReg fun hv0 ↦ hy0
    (regularPartitionBijection_image_V0 inst₀ D.partReg D.omega ▸
      Finset.mem_image.2 ⟨_, hv0, D.bij.apply_symm_apply y⟩)
  exact ⟨j₀, image_part_of_template_eq D rfl j₀ ▸
    Finset.mem_image.2 ⟨_, hyj₀, D.bij.apply_symm_apply y⟩,
    (mem_layerBlock hk inst₀ (D.omega j₀) _).1 (D.part_subset j₀ hyj₀)⟩
private lemma reconstructedWa_eq_image {n k M : ℕ} {hk : 1 ≤ k} {ε δ : ℝ}
    {inst₀ : PartialOrder (Fin n)} (D : PosetRegularDecomp hk M ε inst₀)
    {X : RegularTemplate n k M} (hX : D.template δ = X) (a : Fin k) :
    reconstructedWa X a (v0ClassOfDecomp D X a) = Finset.image D.bij (layerBlock hk inst₀ a) := by
  ext y; have himg : y ∈ Finset.image D.bij (layerBlock hk inst₀ a) ↔
      consecutiveBlockIdx hk (layerOrdEquiv inst₀ (D.bij.symm y)) = a :=
    ⟨fun h ↦ by
        rcases Finset.mem_image.1 h with ⟨u, hu, huy⟩
        exact D.bij.injective (huy.trans (D.bij.apply_symm_apply y).symm) ▸
          (mem_layerBlock hk inst₀ a u).1 hu,
     fun h ↦ Finset.mem_image.2 ⟨_, (mem_layerBlock hk inst₀ a _).2 h, D.bij.apply_symm_apply y⟩⟩
  rw [himg]; simp only [reconstructedWa, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hy0
  · simp only [v0ClassOfDecomp]; split_ifs <;> simp_all
  · obtain ⟨jy, hy_int, hblk⟩ := exists_part_of_notMem_intervalZero D hX hy0
    rw [exists_mem_templateInterval_iff X hy_int, hblk]
private lemma reconstructedBlockLt_iff {n k M : ℕ} {hk : 1 ≤ k} {ε δ : ℝ}
    {inst₀ : PartialOrder (Fin n)} (D : PosetRegularDecomp hk M ε inst₀)
    {X : RegularTemplate n k M} (hX : D.template δ = X) (a : Fin k) {y : Fin n}
    (hy_notWa : y ∉ reconstructedWa X a (v0ClassOfDecomp D X a)) :
    reconstructedBlockLt X a (v0ClassOfDecomp D X a) y ↔
      consecutiveBlockIdx hk (layerOrdEquiv inst₀ (D.bij.symm y)) < a := by
  have hne_a : consecutiveBlockIdx hk (layerOrdEquiv inst₀ (D.bij.symm y)) ≠ a := fun heq ↦
    hy_notWa (reconstructedWa_eq_image D hX a ▸ Finset.mem_image.2
      ⟨_, (mem_layerBlock hk inst₀ a _).2 heq, D.bij.apply_symm_apply y⟩)
  simp only [reconstructedBlockLt]; split_ifs with hy0
  · simp only [v0ClassOfDecomp, hne_a, ↓reduceIte]; split_ifs <;> simp_all
  · obtain ⟨jy, hy_int, hblk⟩ := exists_part_of_notMem_intervalZero D hX hy0
    rw [exists_mem_templateInterval_iff X hy_int, hblk]
private lemma card_templateProfileFinset_le_of_mem_nat {n k M : ℕ} {hk : 1 ≤ k} {ε δ : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst)
    (X : RegularTemplate n k M) (S : Finset (Fin n)) {x : Fin n} (hx : x ∈ S) :
    #(templateProfileFinset decomp δ X S x) ≤
      k * 3 ^ X.ell * 2 ^ #S * 3 ^ ((n + k - 1) / k) := by
  -- `v0Class : intervalZero n X.ell → Fin 3` (`3 ^ X.ell ≤ 2 ^ (2 * ε * n)`) fixes `ψ_P(W_a)` and
  -- the relative block order `< a` vs `> a` on all of `S \ ψ_P(W_a)`, including `S ∩ I_0 \ Z`.
  classical let mWa : ℕ := (n + k - 1) / k; set T := templateProfileFinset decomp δ X S x
  let Target := Fin k × (intervalZero n X.ell → Fin 3) × (S → Bool) × (Fin mWa → Fin 3)
  let enc : {p // p ∈ T} → Target := fun q ↦
    let inst₀ := Classical.choose (mem_templateProfileFinset.1 q.2); let D := decomp inst₀
    let a : Fin k := consecutiveBlockIdx hk (layerOrdEquiv inst₀ (D.bij.symm x))
    let v0c := v0ClassOfDecomp D X a; let Wint : Finset (Fin n) := S ∩ reconstructedWa X a v0c
    let eW : Fin #Wint ≃o Wint := Wint.orderIsoOfFin rfl
    (a, v0c, fun y ↦ decide (y.1 ∈ q.1.1 ∪ q.1.2), fun r ↦ if hr : r.1 < #Wint then
      let y := (eW ⟨r.1, hr⟩).1; if y ∈ q.1.1 then 0 else if y ∈ q.1.2 then 1 else 2 else 0)
  let predB (val : Fin 3) (wantLt : Bool) (t : Target) (y : Fin n) : Prop :=
    if hyS : y ∈ S then if y = x then True else if hyWa : y ∈ reconstructedWa X t.1 t.2.1 then
      let idx := ((S ∩ reconstructedWa X t.1 t.2.1).orderIsoOfFin rfl).symm
        ⟨y, Finset.mem_inter.2 ⟨hyS, hyWa⟩⟩; ∃ hr : idx.1 < mWa, t.2.2.2 ⟨idx.1, hr⟩ = val
    else t.2.2.1 ⟨y, hyS⟩ = true ∧ (if wantLt then reconstructedBlockLt X t.1 t.2.1 y
      else ¬ reconstructedBlockLt X t.1 t.2.1 y) else False
  have hrec : ∀ (q : {p // p ∈ T}) (y : Fin n),
      (y ∈ q.1.1 ↔ predB 0 false (enc q) y) ∧ (y ∈ q.1.2 ↔ predB 1 true (enc q) y) := by
    rintro ⟨⟨U, D⟩, hp⟩ y; let inst₀ := Classical.choose (mem_templateProfileFinset.1 hp)
    have hsp := Classical.choose_spec (mem_templateProfileFinset.1 hp); let Dc := decomp inst₀
    let a : Fin k := consecutiveBlockIdx hk (layerOrdEquiv inst₀ (Dc.bij.symm x))
    let v0c := v0ClassOfDecomp Dc X a
    have hU : compressedUpset Dc.relabeled S x = U := hsp.2.2.1
    have hD : compressedDownset Dc.relabeled S x = D := hsp.2.2.2
    have hUD : U ∩ D = {x} :=
      (congrArg₂ (· ∩ ·) hU hD).symm.trans (compressedUpset_inter_compressedDownset _ S x)
    have hU_sub : U ⊆ S := hU ▸ (compressedUpset_of_mem _ hx ▸ Finset.inter_subset_right)
    have hD_sub : D ⊆ S := hD ▸ (compressedDownset_of_mem _ hx ▸ Finset.inter_subset_right)
    dsimp only [predB]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hyS hxy hyWa
    · subst hxy; exact ⟨iff_of_true (hU ▸ self_mem_compressedUpset _ _ _) trivial,
        iff_of_true (hD ▸ self_mem_compressedDownset _ _ _) trivial⟩
    · let Wint := S ∩ reconstructedWa X a v0c
      have hWcard : #Wint ≤ mWa := (Finset.card_le_card (show Wint ⊆
        Finset.image Dc.bij (layerBlock hk inst₀ a) by
          rw [← reconstructedWa_eq_image Dc hsp.1 a]; exact Finset.inter_subset_right)).trans
        (Finset.card_image_le.trans (card_layerBlock_le hk inst₀ a))
      let eW := Wint.orderIsoOfFin rfl; let idx := eW.symm ⟨y, Finset.mem_inter.2 ⟨hyS, hyWa⟩⟩
      have hr_lt : idx.1 < mWa := lt_of_lt_of_le idx.2 hWcard
      have heW : (eW ⟨idx.1, idx.2⟩).1 = y :=
        congrArg Subtype.val (eW.apply_symm_apply ⟨y, Finset.mem_inter.2 ⟨hyS, hyWa⟩⟩)
      have hwa_eval : ∀ hr : idx.1 < mWa,
          (enc ⟨(U, D), hp⟩).2.2.2 ⟨idx.1, hr⟩ = if y ∈ U then 0 else if y ∈ D then 1 else 2 := by
        intro hr; change (if hr' : idx.1 < #Wint then if (eW ⟨idx.1, hr'⟩).1 ∈ U then (0 : Fin 3)
          else if (eW ⟨idx.1, hr'⟩).1 ∈ D then 1 else 2 else 0) = _
        simp only [idx.2, ↓reduceDIte, heW]
      have hnb : ¬ (y ∈ U ∧ y ∈ D) := fun hb ↦
        hxy (Finset.mem_singleton.1 (hUD ▸ Finset.mem_inter.2 hb))
      change (y ∈ U ↔ ∃ hr : idx.1 < mWa, (enc ⟨(U, D), hp⟩).2.2.2 ⟨idx.1, hr⟩ = 0) ∧
        (y ∈ D ↔ ∃ hr : idx.1 < mWa, (enc ⟨(U, D), hp⟩).2.2.2 ⟨idx.1, hr⟩ = 1)
      simp only [hwa_eval, exists_prop, hr_lt, true_and]
      by_cases h1 : y ∈ U <;> by_cases h2 : y ∈ D <;> simp_all
    · dsimp only [enc] at hyWa ⊢
      have hyU : y ∈ U ↔ inst₀.le (Dc.bij.symm x) (Dc.bij.symm y) := by
        rw [← hU, compressedUpset_of_mem _ hx, Finset.mem_inter, PosetRegularDecomp.relabeled,
          mem_closedUpset, relabeledPosetOrder_le]; exact and_iff_left hyS
      have hyD : y ∈ D ↔ inst₀.le (Dc.bij.symm y) (Dc.bij.symm x) := by
        rw [← hD, compressedDownset_of_mem _ hx, Finset.mem_inter, PosetRegularDecomp.relabeled,
          mem_closedDownset, relabeledPosetOrder_le]; exact and_iff_left hyS
      rw [reconstructedBlockLt_iff Dc hsp.1 a hyWa, decide_eq_true_eq, Finset.mem_union]
      set b := consecutiveBlockIdx hk (layerOrdEquiv inst₀ (Dc.bij.symm y))
      have hb_ne : b ≠ a := fun hba ↦ hyWa (reconstructedWa_eq_image Dc hsp.1 a ▸
        Finset.mem_image.2 ⟨_, (mem_layerBlock hk inst₀ a _).2 hba, Dc.bij.apply_symm_apply y⟩)
      rcases lt_or_gt_of_ne hb_ne with hba | hab
      · have hnU : y ∉ U := fun hu ↦ @not_le_of_gt (Fin n) inst₀.toPreorder _ _
          (layerBlock_lt_of_comparable hk inst₀ hba ((mem_layerBlock hk inst₀ b _).2 rfl)
            ((mem_layerBlock hk inst₀ a _).2 rfl) (Or.inr (hyU.1 hu))) (hyU.1 hu)
        simp [hba, hnU]
      · have hnD : y ∉ D := fun hd ↦ @not_le_of_gt (Fin n) inst₀.toPreorder _ _
          (layerBlock_lt_of_comparable hk inst₀ hab ((mem_layerBlock hk inst₀ a _).2 rfl)
            ((mem_layerBlock hk inst₀ b _).2 rfl) (Or.inr (hyD.1 hd))) (hyD.1 hd)
        simp [not_lt_of_gt hab, hnD]
    · exact ⟨iff_of_false (fun h ↦ hyS (hU_sub h)) id, iff_of_false (fun h ↦ hyS (hD_sub h)) id⟩
  have henc_inj : Function.Injective enc := fun q₁ q₂ heq ↦
    Subtype.ext (Prod.ext (Finset.ext fun y ↦ by rw [(hrec q₁ y).1, (hrec q₂ y).1, heq])
      (Finset.ext fun y ↦ by rw [(hrec q₁ y).2, (hrec q₂ y).2, heq]))
  have hcard := (Fintype.card_coe T).symm.trans_le (Fintype.card_le_of_injective enc henc_inj)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_intervalZero X.hell_le] at hcard
  exact hcard.trans_eq (by ring)
/-- Real exponential local profile bound for `x ∈ S` (`≤ 2 ^ (n / 2 + η * n / 3)`). -/
theorem card_templateProfileFinset_le_of_mem {n k M : ℕ} {hk : 1 ≤ k} {ε δ η : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst)
    (hkn : k ≤ n) (hε_nonneg : 0 ≤ ε) (hδ_nonneg : 0 ≤ δ) (hparam : 2 * ε + 2 * δ ≤ 1 / (k : ℝ))
    (hη_pos : 0 < η) (hε_eta : ε ≤ η / 120) (hk_sqrt : 2 / Real.sqrt (k : ℝ) ≤ η / 10)
    (hk_lin : 4 / (k : ℝ) ≤ η / 10) (hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ ((η / 60) * (n : ℝ)))
    {X : RegularTemplate n k M} (hX : X ∈ templateFinset n k M ε) (S : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ S) : (#(templateProfileFinset decomp δ X S x) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 3) := by
  set T := templateProfileFinset decomp δ X S x
  rcases T.eq_empty_or_nonempty with h_emp | ⟨p₀, hp₀⟩
  · rw [h_emp, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨inst_w, _, hS_w, _, _⟩ := mem_templateProfileFinset.1 hp₀
  have hedge := card_edgeFinset_auxGraph_le hk inst_w (decomp inst_w).partReg δ
    (decomp inst_w).bij hkn hε_nonneg hδ_nonneg hparam (decomp inst_w).part_subset
  have hS_le : (#S : ℝ) ≤ (n : ℝ) / 2 + η * (n : ℝ) / 10 := by
    have h1 : (#S : ℝ) ≤ (n : ℝ) / 2 + 2 * (n : ℝ) / Real.sqrt (k : ℝ) :=
      hS_w ▸ card_partitionAuxSet_le hk inst_w _ _ _ _ δ hedge
    have h2 := mul_le_mul_of_nonneg_right hk_sqrt (Nat.cast_nonneg n)
    linarith [show 2 * (n : ℝ) / Real.sqrt (k : ℝ) = (2 / Real.sqrt (k : ℝ)) * (n : ℝ) by ring]
  let mWa : ℕ := (n + k - 1) / k
  have hcast : (#T : ℝ) ≤ (k : ℝ) * (3 : ℝ) ^ X.ell * (2 : ℝ) ^ (#S : ℝ) * (3 : ℝ) ^ mWa := by
    have hc : (#T : ℝ) ≤ Nat.cast (k * 3 ^ X.ell * 2 ^ #S * 3 ^ mWa) :=
      Nat.cast_le.2 (card_templateProfileFinset_le_of_mem_nat decomp X S hx)
    push_cast at hc; rwa [Real.rpow_natCast]
  have hell_bound : (3 : ℝ) ^ X.ell ≤ (2 : ℝ) ^ ((η / 60) * (n : ℝ)) :=
    (three_pow_le_two_pow_two_mul X.ell).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have := mem_templateFinset.1 hX; nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  have hmWa_bound : (3 : ℝ) ^ mWa ≤ (2 : ℝ) ^ ((η / 10) * (n : ℝ)) := by
    have hm_r : (mWa : ℝ) * (k : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self (n + k - 1) k).trans (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact (three_pow_le_two_pow_two_mul mWa).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((show 2 * (mWa : ℝ) ≤ (4 / (k : ℝ)) * (n : ℝ) by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]; linarith).trans
        (mul_le_mul_of_nonneg_right hk_lin (Nat.cast_nonneg n))))
  have hS_bound : (2 : ℝ) ^ (#S : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_le
  have hmul : (#T : ℝ) ≤ (2 : ℝ) ^ ((η / 60) * (n : ℝ)) * (2 : ℝ) ^ ((η / 60) * (n : ℝ)) *
      (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 10) * (2 : ℝ) ^ ((η / 10) * (n : ℝ)) :=
    hcast.trans (by gcongr)
  refine hmul.trans ?_; simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
/-- Summed local profile bound across all templates (`≤ 2 ^ (n / 2 + η * n / 2)`). -/
theorem card_localProfileFinset_le_two_rpow {n k M : ℕ} {hk : 1 ≤ k} {ε δ η : ℝ}
    (decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst)
    (hkn : k ≤ n) (hdeg_lt : 2 * (n : ℝ) / Real.sqrt (k : ℝ) ≤ (n : ℝ) - 1)
    (hcf_all : ∀ inst₀ : PartialOrder (Fin n),
      (greyReducedGraphOfChi (partitionChi inst₀ (decomp inst₀).partReg δ)).CliqueFree 3)
    (hε_nonneg : 0 ≤ ε) (hδ_nonneg : 0 ≤ δ) (hparam : 2 * ε + 2 * δ ≤ 1 / (k : ℝ))
    (hη_pos : 0 < η) (hε_eta : ε ≤ η / 120) (hk_sqrt : 2 / Real.sqrt (k : ℝ) ≤ η / 10)
    (hk_lin : 4 / (k : ℝ) ≤ η / 10) (hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ ((η / 60) * (n : ℝ)))
    (hsum3 : (∑ z ∈ Finset.range (⌊2 * (n : ℝ) / Real.sqrt (k : ℝ)⌋₊ + 1),
      (n.choose z : ℝ) * (3 : ℝ) ^ z) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 5))
    (hX_card : (#(templateFinset n k M ε) : ℝ) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 10))
    (S : Finset (Fin n)) (x : Fin n) :
    (#(localProfileFinset (relabeledFamily decomp) (relabeledAuxMap decomp δ) S x) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 2) := by
  have hper_X : ∀ X ∈ templateFinset n k M ε, (#(templateProfileFinset decomp δ X S x) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 3) := fun X hX ↦ by
    by_cases hx : x ∈ S
    · exact card_templateProfileFinset_le_of_mem decomp hkn hε_nonneg hδ_nonneg hparam
        hη_pos hε_eta hk_sqrt hk_lin hk_pow hX S hx
    · refine ((card_templateProfileFinset_le_of_notMem decomp hdeg_lt hcf_all X S hx).trans
        ((mul_le_mul_of_nonneg_right hsum3 (by positivity)).trans_eq
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hsum_r : (#(localProfileFinset (relabeledFamily decomp) (relabeledAuxMap decomp δ) S x) :
      ℝ) ≤ ∑ X ∈ templateFinset n k M ε, (#(templateProfileFinset decomp δ X S x) : ℝ) := by
    exact_mod_cast card_localProfileFinset_le_sum_templates decomp δ S x
  calc (#(localProfileFinset (relabeledFamily decomp) (relabeledAuxMap decomp δ) S x) : ℝ)
      ≤ ∑ _X ∈ templateFinset n k M ε, (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 3) :=
        hsum_r.trans (Finset.sum_le_sum hper_X)
    _ = (#(templateFinset n k M ε) : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 3) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (η * (n : ℝ) / 10 + ((n : ℝ) / 2 + η * (n : ℝ) / 3)) :=
        (mul_le_mul_of_nonneg_right hX_card (by positivity)).trans_eq
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
/-! ### Main Upper Bound on Universal Posets -/
/-- For every `η ∈ (0, 1)`, there exists `n₀ : ℕ` such that for every `n ≥ n₀` there exists a
finite poset `Q` of cardinality at most `2 ^ (n / 2 + η * n)` universal for all `n`-element
posets in universe `u`. -/
theorem exists_universal_poset_bound.{u} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      IsUniversalForCard.{u} n Q ∧
      (Fintype.card Q : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ)) := by
  obtain ⟨α₁, hα₁_pos, _, hα₁_sum⟩ := sum_choose_le_two_rpow (β := η / 10) (by positivity)
  obtain ⟨α₂, hα₂_pos, _, hα₂_sum⟩ :=
    sum_choose_mul_three_pow_le_two_rpow (β := η / 20) (by positivity)
  let α₀ : ℝ := min α₁ (min α₂ (η / 10))
  have hα₀_pos : 0 < α₀ := lt_min hα₁_pos (lt_min hα₂_pos (by positivity))
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (4 / α₀ ^ 2); obtain ⟨K₂, hK₂⟩ := exists_nat_ge (40 / η)
  let k : ℕ := max 16 (max K₁ K₂); have hk : 1 ≤ k := by omega
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left 16 (max K₁ K₂))
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
      Real.sqrt_le_sqrt (show (4 : ℝ) ^ 2 ≤ k by linarith)
  have hk_α₀ : 2 / Real.sqrt (k : ℝ) ≤ α₀ := by
    have hk_K₁ := hK₁.trans (Nat.cast_le.2 ((le_max_left K₁ K₂).trans (le_max_right 16 _)))
    have hsq : (2 / α₀) ^ 2 ≤ (k : ℝ) := (by ring : (2 / α₀) ^ 2 = 4 / α₀ ^ 2).trans_le hk_K₁
    have hle_sqrt : 2 / α₀ ≤ Real.sqrt (k : ℝ) := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / α₀)] using Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (by linarith)]; linarith [(div_le_iff₀ hα₀_pos).1 hle_sqrt]
  have ⟨hk_α₁, hk_α₂, hk_sqrt⟩ : 2 / Real.sqrt (k : ℝ) ≤ α₁ ∧ 2 / Real.sqrt (k : ℝ) ≤ α₂ ∧
      2 / Real.sqrt (k : ℝ) ≤ η / 10 := ⟨hk_α₀.trans (min_le_left _ _),
    hk_α₀.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hk_α₀.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hk_lin : 4 / (k : ℝ) ≤ η / 10 := by
    have hk_K₂ := hK₂.trans (Nat.cast_le.2 ((le_max_right K₁ K₂).trans (le_max_right 16 _)))
    rw [div_le_iff₀ hk_pos_r]; linarith [(div_le_iff₀ hη₀).1 hk_K₂]
  let δ : ℝ := 1 / (4 * (k : ℝ)); have hδ_pos : 0 < δ := by positivity
  obtain ⟨ε₀, n₀_F, hε₀_pos, hcf_claim1⟩ := greyReducedGraph_cliqueFree_three hδ_pos
  let ε : ℝ := min ε₀ (min δ (η / 120)); have hε_pos : 0 < ε :=
    lt_min hε₀_pos (lt_min hδ_pos (by positivity))
  have ⟨hε_le_ε₀, hε_le_δ, hε_eta⟩ : ε ≤ ε₀ ∧ ε ≤ δ ∧ ε ≤ η / 120 := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have h1_sub_ε_pos : 0 < 1 - ε := by linarith
  have hparam : 2 * ε + 2 * δ ≤ 1 / (k : ℝ) := by
    have : 4 * δ = 1 / (k : ℝ) := by dsimp only [δ]; field_simp [hk_pos_r.ne']
    linarith
  obtain ⟨M, hM_reg⟩ := exists_refined_regular_partition hε_pos k k hk
  let C_tmpl : ℝ := ∑ t ∈ Finset.Icc k M, (k : ℝ) ^ t * (4 : ℝ) ^ (t.choose 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((M : ℝ) * (n₀_F : ℝ) / (1 - ε))
  obtain ⟨N₃, hN₃⟩ := linear_mul_le_two_rpow (C := C_tmpl) (β := η / 10) (by positivity)
    (by positivity)
  obtain ⟨N₄, hN₄⟩ := const_le_two_rpow (C := (k : ℝ)) (β := η / 60) (Nat.cast_nonneg k)
    (by positivity)
  obtain ⟨N₅, hN₅⟩ := linear_mul_le_two_rpow (C := 1) (β := 3 * η / 10) zero_le_one
    (by positivity)
  refine ⟨max (max M (max k 4)) (max N₂ (max N₃ (max N₄ N₅))), fun n hn ↦ ?_⟩
  have ⟨hnM, hkn, hn4, hn₂, hn₃, hn₄, hn₅⟩ :
      M ≤ n ∧ k ≤ n ∧ 4 ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n ∧ N₄ ≤ n ∧ N₅ ≤ n := by omega
  let decomp : ∀ inst : PartialOrder (Fin n), PosetRegularDecomp hk M ε inst := fun inst ↦
    Classical.choice (by
      obtain ⟨P, ht_ge, ht_le, ω, hsub⟩ := hM_reg (posetCompGraph inst) (by simpa using hnM)
        (layerBlock hk inst) (layerBlock_pairwiseDisjoint hk inst) (biUnion_layerBlock hk inst)
      exact ⟨⟨P, (le_max_left k k).trans ht_ge, ht_le, ω, hsub⟩⟩)
  let ℱ := relabeledFamily decomp; let φ := relabeledAuxMap decomp δ
  have hdeg_lt : 2 * (n : ℝ) / Real.sqrt (k : ℝ) ≤ (n : ℝ) - 1 := by
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hd := div_le_div_of_nonneg_left (a := 2 * (n : ℝ)) (by positivity)
      (by norm_num) hsqrt_ge4; linarith
  have hcf_all : ∀ inst₀ : PartialOrder (Fin n),
      (greyReducedGraphOfChi (partitionChi inst₀ (decomp inst₀).partReg δ)).CliqueFree 3 := by
    intro inst₀; let P := (decomp inst₀).partReg
    refine hcf_claim1 inst₀ P hε_pos hε_le_ε₀ fun i ↦ ?_
    rw [card_part_eq_div P i, Fintype.card_fin, Nat.le_div_iff_mul_le P.ht_pos]
    have hMn := (div_le_iff₀ h1_sub_ε_pos).1 (hN₂.trans (Nat.cast_le.2 hn₂))
    have hsum_r : ((n₀_F * P.t + #P.V0 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; have ht_r : (P.t : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 (decomp inst₀).ht_le
      have hV0_r : (#P.V0 : ℝ) ≤ ε * (n : ℝ) := by simpa using P.card_V0_le
      nlinarith [Nat.cast_nonneg (α := ℝ) n₀_F]
    have := Nat.cast_le.1 hsum_r; omega
  let m₁ : ℕ := ⌊2 * (n : ℝ) / Real.sqrt (k : ℝ)⌋₊
  have hm₁_r : (m₁ : ℝ) ≤ (2 / Real.sqrt (k : ℝ)) * (n : ℝ) := by
    have hfl := Nat.floor_le (a := 2 * (n : ℝ) / Real.sqrt (k : ℝ)) (by positivity)
    linarith [show 2 * (n : ℝ) / Real.sqrt (k : ℝ) = (2 / Real.sqrt (k : ℝ)) * (n : ℝ) by ring]
  have hS₁_choices : (∑ i ∈ Finset.range (m₁ + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ (η * (n : ℝ) / 10) := by
    simpa [mul_div_right_comm] using
      hα₁_sum n m₁ (hm₁_r.trans (mul_le_mul_of_nonneg_right hk_α₁ (Nat.cast_nonneg n)))
  have hsum3 : (∑ z ∈ Finset.range (m₁ + 1), (n.choose z : ℝ) * (3 : ℝ) ^ z) ≤
      (2 : ℝ) ^ (η * (n : ℝ) / 5) :=
    (hα₂_sum n m₁ (hm₁_r.trans (mul_le_mul_of_nonneg_right hk_α₂ (Nat.cast_nonneg n)))).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  have hX_card : (#(templateFinset n k M ε) : ℝ) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 10) := by
    refine (card_templateFinset_le_real n k M hε_pos.le).trans ?_
    have h1 : (ε * (n : ℝ) + 1) * C_tmpl ≤ C_tmpl * ((n : ℝ) + 1) := by
      have : ε * (n : ℝ) + 1 ≤ (n : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [show 0 ≤ C_tmpl by positivity]
    exact h1.trans ((hN₃ n hn₃).trans_eq (by ring_nf))
  have haux_card : (#(auxiliarySetFinset ℱ φ) : ℝ) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 5) := by
    refine card_auxiliarySetFinset_le_two_rpow ℱ φ (fun inst' hinst' ↦ ?_) hS₁_choices hX_card
    let inst₀ := Classical.choose hinst'
    exact ⟨(decomp inst₀).setS1 δ, (decomp inst₀).template δ, card_auxHighDegSet_le_floor hk
      inst₀ _ δ _ (card_edgeFinset_auxGraph_le hk inst₀ (decomp inst₀).partReg δ
        (decomp inst₀).bij hkn hε_pos.le hδ_pos.le hparam (decomp inst₀).part_subset),
      templateOfPartition_mem_templateFinset _ _ _ _ _ _,
      (relabeledAuxMap_of_mem decomp δ hinst').trans ((decomp inst₀).auxSet_eq_union δ)⟩
  let M_prof : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 2)⌋₊
  have hQ_nat := card_universalGroundSet_le ℱ φ M_prof fun S _ x ↦ Nat.le_floor
    (card_localProfileFinset_le_two_rpow decomp hkn hdeg_lt hcf_all hε_pos.le hδ_pos.le hparam
      hη₀ hε_eta hk_sqrt hk_lin (hN₄ n hn₄) hsum3 hX_card S x)
  have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ ((3 * η / 10) * (n : ℝ)) := by linarith [hN₅ n hn₅]
  have hM_prof_r : (M_prof : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 2) :=
    Nat.floor_le (by positivity)
  refine ⟨UniversalGroundSet ℱ φ, inferInstance, inferInstance,
    isUniversalForCard_universalGroundSet_relabeled.{u} decomp δ, ?_⟩
  have hQ_cast : (Fintype.card (UniversalGroundSet ℱ φ) : ℝ) ≤
      (n : ℝ) * (#(auxiliarySetFinset ℱ φ) : ℝ) * (M_prof : ℝ) := by exact_mod_cast hQ_nat
  refine (hQ_cast.trans (show (n : ℝ) * (#(auxiliarySetFinset ℱ φ) : ℝ) * (M_prof : ℝ) ≤
    (2 : ℝ) ^ ((3 * η / 10) * (n : ℝ)) * (2 : ℝ) ^ (η * (n : ℝ) / 5) *
      (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ) / 2) by gcongr)).trans_eq ?_
  simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
/-- Asymptotic upper bound on the minimum universal poset size: for every `η ∈ (0, 1)`,
`minUniversalPosetCard n ≤ 2 ^ (n / 2 + η * n)` for all sufficiently large `n`. -/
theorem minUniversalPosetCard_le_two_rpow {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (minUniversalPosetCard n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + η * (n : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := exists_universal_poset_bound.{0} hη₀ hη₁
  refine ⟨n₀, fun n hn ↦ ?_⟩; obtain ⟨Q, _, _, hUniv, hcard⟩ := hn₀ n hn
  exact (Nat.cast_le.2 (minUniversalPosetCard_le_of_universal hUniv)).trans hcard
/-- Concrete non-vacuity check instantiating `exists_universal_poset_bound` at `η = 1 / 2`. -/
theorem nonvacuity_exists_universal_poset_bound :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      IsUniversalForCard.{0} n Q ∧ (Fintype.card Q : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_universal_poset_bound.{0} (η := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨n₀, fun n hn ↦ ?_⟩; obtain ⟨Q, hPO, hFin, hUniv, hcard⟩ := hn₀ n hn
  exact ⟨Q, hPO, hFin, hUniv, hcard.trans_eq (by congr 1; ring)⟩
end Papers.arxiv_2607_12980
