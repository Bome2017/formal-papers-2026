module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh S. Kadu, Vishnu Tanpure, "Zero
   divisors of Gorenstein Rings", arXiv:2609.36021, https://arxiv.org/abs/2609.36021v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2609_36021.ArtinianProduct
public import Papers.arxiv_2609_36021.CompressedDominationCount
public import Papers.arxiv_2609_36021.CompressedGraphs
public import Papers.arxiv_2609_36021.CoreStructure
public import Papers.arxiv_2609_36021.GorensteinRelations

import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Associate-Class Domination Bounds and Graph Characterization of Artinian Gorenstein Rings

This module formalizes the core-dominating cardinality lower bound for the associate class graph
$\Gamma_A(R)$, the graph-isomorphism characterization of Artinian Gorenstein rings, and multi-factor
benchmarks under standard Lean axioms (building on `CompressedDominationCount` for the exact
count $|D(\Gamma_E(R))| = 2^k - 1 + m + \delta$):

1. **Core-dominating lower bound in $\Gamma_A(R)$**: on `SplitArtinianProd Rloc Kfld`, disjointness
   and core-domination of the $m$ field-idempotent associate classes `fieldIdemAssociateSet` and the
   $\prod_{i=1}^k (1 + P_i) - 1$ nonzero product-socle associate classes `socleProdAssociateSet`,
   yielding the extended-cardinality lower bound
   $|D(\Gamma_A(R))| \ge \prod_{i=1}^k (1 + P_i) - 1 + m$.
2. **Graph-theoretic characterization of Artinian Gorenstein rings**: strict inequality
   $|D(\Gamma_E(R))| < |D(\Gamma_A(R))|$ whenever a non-reduced local factor is non-Gorenstein, and
   the unconditional four-way equivalence (`List.TFAE`) for every commutative Artinian ring $R$
   between `IsArtinianGorenstein R`, $|D(\Gamma_A(R))| = |D(\Gamma_E(R))|$,
   $\Gamma_A(R) \simeq_g \Gamma_E(R)$, and `IsGraphIso` of the natural map
   $\varphi : \Gamma_A(R) \to \Gamma_E(R)$.
3. **Multi-factor Gorenstein and non-Gorenstein benchmarks**: concrete verification on the finite
   non-local non-reduced Gorenstein product $\mathbb{Z}_8 \times \mathbb{Z}_2$ ($k = 1, m = 1,
   \delta = 1$, $|D(\Gamma_E)| = 3$), the infinite non-local non-reduced Gorenstein product
   $\mathbb{Q}[\varepsilon]/(\varepsilon^2) \times \mathbb{Q}$, and the non-Gorenstein product
   $(\mathbb{Z}_2[x, y]/(x^2, x y, y^2)) \times \mathbb{Z}_2$.

## Main declarations

* `Papers.arxiv_2609_36021.fieldIdemAssociateSet`,
  `Papers.arxiv_2609_36021.fieldIdemAssociateEquiv`,
  `Papers.arxiv_2609_36021.socleProdAssociateSet`,
  `Papers.arxiv_2609_36021.socleProdAssociateEquiv`,
  `Papers.arxiv_2609_36021.enatCard_socleProdAssociateSet`,
  `Papers.arxiv_2609_36021.le_enatCard_coreDominatingSet_associateClassGraph_splitArtinianProd`.
* `enatCard_coreDominatingSet_compressed_lt_associate_of_not_isGorensteinArtin`,
  `Papers.arxiv_2609_36021.isArtinianGorenstein_mainA_tfae`,
  `Papers.arxiv_2609_36021.isArtinianGorenstein_iff_nonempty_associateClassGraph_iso`,
  `Papers.arxiv_2609_36021.isArtinianGorenstein_iff_enatCard_coreDominatingSet_eq`,
  `Papers.arxiv_2609_36021.isArtinianGorenstein_iff_cardinalMk_coreDominatingSet_eq`,
  `Papers.arxiv_2609_36021.isQuasiFrobeniusRing_iff_nonempty_associateClassGraph_iso`.
* Benchmarks: `isArtinianGorenstein_zmod_eight_prod_zmod_two`,
  `nonempty_associateClassGraph_iso_zmod_eight_prod_zmod_two`,
  `ncard_coreDominatingSet_compressedZeroDivisorGraph_zmod_eight_prod_zmod_two`,
  `infinite_dualNumber_rat_prod_rat`, `isArtinianGorenstein_dualNumber_rat_prod_rat`,
  `nonempty_associateClassGraph_iso_dualNumber_rat_prod_rat`,
  `not_nonempty_associateClassGraph_iso_basicNonGorenstein_prod_zmod_two`.

## Source correspondence

* Section 1, Theorem A (`\newtheorem*{theoremA}`):
  `isArtinianGorenstein_iff_nonempty_associateClassGraph_iso`,
  `isQuasiFrobeniusRing_iff_nonempty_associateClassGraph_iso`.
* Section 5, Proposition 5.6: `fieldIdemAssociateSet`,
  `fieldIdemAssociateSet_subset_coreDominatingSet`, `fieldIdemAssociateEquiv`,
  `enatCard_fieldIdemAssociateSet`, `socleProdAssociateSet`,
  `socleProdAssociateSet_subset_coreDominatingSet`,
  `disjoint_fieldIdemAssociateSet_socleProdAssociateSet`, `socleProdAssociateEquiv`,
  `enatCard_socleProdAssociateSet`,
  `le_enatCard_coreDominatingSet_associateClassGraph_splitArtinianProd`.
* Section 5, Theorem 5.7:
  `enatCard_coreDominatingSet_compressed_lt_associate_of_not_isGorensteinArtin`,
  `isArtinianGorenstein_mainA_tfae`, `isArtinianGorenstein_iff_nonempty_associateClassGraph_iso`,
  `isArtinianGorenstein_iff_enatCard_coreDominatingSet_eq`,
  `isArtinianGorenstein_iff_cardinalMk_coreDominatingSet_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36021

universe u

private lemma associated_splitArtinianProd_coord_iff {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]
    {x y : SplitArtinianProd Rloc Kfld} :
    Associated x y ↔
      (∀ i : Fin k, Associated (x.1 i) (y.1 i)) ∧
        (∀ j : Fin m, Associated (x.2 j) (y.2 j)) := by
  rw [← mem_associateClass_iff, mem_associateClass_prod_iff, mem_associateClass_pi_iff,
    mem_associateClass_pi_iff]
  simp_rw [mem_associateClass_iff]

/-! ### 1. Core-Dominating Lower Bound for $D(\Gamma_A(R))$ on `SplitArtinianProd` -/

section AssociateComponentDefs

/-- The subset of `AssociateVertex (SplitArtinianProd Rloc Kfld)` consisting of the field
idempotent associate classes $[\varepsilon_j]_A$ ($j \in \mathrm{Fin}\,m$). -/
@[expose]
def fieldIdemAssociateSet {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)] :
    Set (AssociateVertex (SplitArtinianProd Rloc Kfld)) :=
  {v | ∃ (j : Fin m) (hj : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
      Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)),
    v = toAssociateVertex (SplitArtinianProd Rloc Kfld) ⟨fldIdem j, hj⟩}

/-- Definitional unfolding of `fieldIdemAssociateSet`. -/
theorem fieldIdemAssociateSet_def {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)] :
    fieldIdemAssociateSet Rloc Kfld =
      {v | ∃ (j : Fin m) (hj : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
          Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)),
        v = toAssociateVertex (SplitArtinianProd Rloc Kfld) ⟨fldIdem j, hj⟩} := rfl

/-- Membership characterization for `fieldIdemAssociateSet`. -/
@[simp, grind =]
theorem mem_fieldIdemAssociateSet_iff {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]
    {v : AssociateVertex (SplitArtinianProd Rloc Kfld)} :
    v ∈ fieldIdemAssociateSet Rloc Kfld ↔
      ∃ (j : Fin m) (hj : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
          Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)),
        v = toAssociateVertex (SplitArtinianProd Rloc Kfld) ⟨fldIdem j, hj⟩ := Iff.rfl

/-- The subset of `AssociateVertex (SplitArtinianProd Rloc Kfld)` consisting of associate classes
$[x]_A$ of nonzero elements $x \in \mathrm{Soc}\,R_1 \times \cdots \times \mathrm{Soc}\,R_k \times
0$. -/
@[expose]
def socleProdAssociateSet {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)] :
    Set (AssociateVertex (SplitArtinianProd Rloc Kfld)) :=
  {v | ∃ x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
    x.1 ∈ socleProdSet Rloc Kfld ∧ v = toAssociateVertex (SplitArtinianProd Rloc Kfld) x}

/-- Definitional unfolding of `socleProdAssociateSet`. -/
theorem socleProdAssociateSet_def {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)] :
    socleProdAssociateSet Rloc Kfld =
      {v | ∃ x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
        x.1 ∈ socleProdSet Rloc Kfld ∧
          v = toAssociateVertex (SplitArtinianProd Rloc Kfld) x} := rfl

/-- Membership characterization for `socleProdAssociateSet`. -/
@[simp, grind =]
theorem mem_socleProdAssociateSet_iff {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]
    {v : AssociateVertex (SplitArtinianProd Rloc Kfld)} :
    v ∈ socleProdAssociateSet Rloc Kfld ↔
      ∃ x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
        x.1 ∈ socleProdSet Rloc Kfld ∧
          v = toAssociateVertex (SplitArtinianProd Rloc Kfld) x := Iff.rfl

end AssociateComponentDefs

section AssociateCardHelpers

private lemma enat_add_one_sub_one (a : ℕ∞) : a + 1 - 1 = a := by
  cases a with
  | top => rfl
  | coe n => norm_cast

private lemma enatCard_pi_fin {n : ℕ} (β : Fin n → Type u) :
    ENat.card (∀ i : Fin n, β i) = ∏ i : Fin n, ENat.card (β i) := by
  simp only [← Cardinal.toENat_mk, Cardinal.mk_pi, Cardinal.prod_eq_of_fintype,
    Cardinal.toENat_lift, map_prod]

private lemma enatCard_option (α : Type*) : ENat.card (Option α) = 1 + ENat.card α := by
  have heq : ({o : Option α | o ≠ none}).encard = ENat.card α := by
    rw [← ENat.card_coe_set_eq]
    exact ENat.card_congr
      { toFun := fun o ↦ Option.get o.1 (Option.isSome_iff_ne_none.mpr o.2)
        invFun := fun a ↦ ⟨some a, Option.some_ne_none a⟩
        left_inv := fun ⟨o, ho⟩ ↦ by
          cases o with
          | none => exact absurd rfl ho
          | some _ => rfl
        right_inv := fun _ ↦ rfl }
  rw [← Set.encard_ne_add_one (none : Option α), heq, add_comm]

private lemma associated_fldIdem_fldSingle {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]
    (j : Fin m) (c : (Kfld j)ˣ) :
    Associated (fldIdem (Rloc := Rloc) (Kfld := Kfld) j) (fldSingle j (c : Kfld j)) := by
  rw [associated_splitArtinianProd_coord_iff]
  refine ⟨fun _ ↦ Associated.refl 0, fun j' ↦ ?_⟩
  by_cases hjj' : j' = j
  · subst hjj'
    simp only [snd_fldIdem, snd_fldSingle, Pi.single_eq_same]
    exact ⟨c, one_mul _⟩
  · simp [snd_fldIdem, snd_fldSingle, Pi.single_eq_of_ne hjj']

end AssociateCardHelpers

section AssociateBasic

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]

/-- `fieldIdemAssociateSet Rloc Kfld` and `socleProdAssociateSet Rloc Kfld` are disjoint. -/
theorem disjoint_fieldIdemAssociateSet_socleProdAssociateSet :
    Disjoint (fieldIdemAssociateSet Rloc Kfld) (socleProdAssociateSet Rloc Kfld) := by
  rw [Set.disjoint_left]
  rintro v ⟨j, _, rfl⟩ ⟨x, hx_soc, hv₂⟩
  have hassoc := toAssociateVertex_eq_iff.mp hv₂
  have hj_assoc := (associated_splitArtinianProd_coord_iff.mp hassoc).2 j
  simp [snd_fldIdem, (mem_socleProdSet_iff.mp hx_soc).2] at hj_assoc

/-- Under `1 ≤ k ∨ 2 ≤ m`, `Fin m` bijects onto `fieldIdemAssociateSet Rloc Kfld` via
`j ↦ [fldIdem j]_A`. -/
@[expose]
noncomputable def fieldIdemAssociateEquiv (hNF : 1 ≤ k ∨ 2 ≤ m) :
    Fin m ≃ fieldIdemAssociateSet Rloc Kfld :=
  Equiv.ofBijective
    (fun j ↦ ⟨toAssociateVertex (SplitArtinianProd Rloc Kfld)
        ⟨fldIdem j, fldIdem_mem_nonZeroZeroDivisors hNF j⟩,
      ⟨j, fldIdem_mem_nonZeroZeroDivisors hNF j, rfl⟩⟩)
    (by
      refine ⟨fun j₁ j₂ h ↦ ?_, fun ⟨_, j, _, hv⟩ ↦ ⟨j, Subtype.ext hv.symm⟩⟩
      have hval : toAssociateVertex (SplitArtinianProd Rloc Kfld)
            ⟨fldIdem j₁, fldIdem_mem_nonZeroZeroDivisors hNF j₁⟩ =
          toAssociateVertex (SplitArtinianProd Rloc Kfld)
            ⟨fldIdem j₂, fldIdem_mem_nonZeroZeroDivisors hNF j₂⟩ :=
        congrArg Subtype.val h
      rw [toAssociateVertex_eq_iff] at hval
      exact elemAnnihilator_fldIdem_injective (elemAnnihilator_eq_of_associated hval))

/-- Forward evaluation of `fieldIdemAssociateEquiv`. -/
@[simp, grind =]
theorem fieldIdemAssociateEquiv_apply (hNF : 1 ≤ k ∨ 2 ≤ m) (j : Fin m) :
    (fieldIdemAssociateEquiv (Rloc := Rloc) (Kfld := Kfld) hNF j :
      AssociateVertex (SplitArtinianProd Rloc Kfld)) =
      toAssociateVertex (SplitArtinianProd Rloc Kfld)
        ⟨fldIdem j, fldIdem_mem_nonZeroZeroDivisors hNF j⟩ := rfl

/-- Under `1 ≤ k ∨ 2 ≤ m`, `ENat.card (fieldIdemAssociateSet Rloc Kfld) = m`. -/
theorem enatCard_fieldIdemAssociateSet (hNF : 1 ≤ k ∨ 2 ≤ m) :
    ENat.card (fieldIdemAssociateSet Rloc Kfld) = (m : ℕ∞) := by
  rw [← ENat.card_congr (fieldIdemAssociateEquiv (Rloc := Rloc) (Kfld := Kfld) hNF),
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

private noncomputable def coordToOptionSocle {i : Fin k} (a : Rloc i)
    (ha : a ∈ localSocle (Rloc i)) : Option (SocleAssociateClass (Rloc i)) := by
  classical
  exact if ha0 : a = 0 then none else some (toSocleAssociateClass (Rloc i) ⟨a, ha, ha0⟩)

private lemma coordToOptionSocle_eq_none_iff {i : Fin k} {a : Rloc i}
    (ha : a ∈ localSocle (Rloc i)) :
    coordToOptionSocle a ha = none ↔ a = 0 := by
  classical
  change (if ha0 : a = 0 then none else some (toSocleAssociateClass (Rloc i) ⟨a, ha, ha0⟩)) =
    none ↔ a = 0
  split_ifs with ha0 <;> simp [ha0]

private lemma coordToOptionSocle_eq_iff {i : Fin k} {a b : Rloc i}
    (ha : a ∈ localSocle (Rloc i)) (hb : b ∈ localSocle (Rloc i)) :
    coordToOptionSocle a ha = coordToOptionSocle b hb ↔ Associated a b := by
  classical
  change (if ha0 : a = 0 then none else some (toSocleAssociateClass (Rloc i) ⟨a, ha, ha0⟩)) =
    (if hb0 : b = 0 then none else some (toSocleAssociateClass (Rloc i) ⟨b, hb, hb0⟩)) ↔
    Associated a b
  split_ifs with ha0 hb0 hb0
  · subst ha0 hb0; simp
  · refine ⟨False.elim, fun ⟨u, hu⟩ ↦ ?_⟩
    rw [ha0, zero_mul] at hu
    exact absurd hu.symm hb0
  · refine ⟨False.elim, fun ⟨u, hu⟩ ↦ ?_⟩
    exact absurd (u.isUnit.mul_left_eq_zero.mp (hu.trans hb0)) ha0
  · rw [Option.some.injEq, toSocleAssociateClass_eq_iff]

private noncomputable def socleProdRep (v : socleProdAssociateSet Rloc Kfld) :
    Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
  Classical.choose v.2

private lemma socleProdRep_spec (v : socleProdAssociateSet Rloc Kfld) :
    (socleProdRep v).1 ∈ socleProdSet Rloc Kfld ∧ v.1 = toAssociateVertex _ (socleProdRep v) :=
  Classical.choose_spec v.2

private noncomputable def socleProdAssociateInv (v : socleProdAssociateSet Rloc Kfld) :
    {f : ∀ i : Fin k, Option (SocleAssociateClass (Rloc i)) // f ≠ fun _ ↦ none} :=
  ⟨fun i ↦ coordToOptionSocle ((socleProdRep v).1.1 i)
      ((mem_socleProdSet_iff.mp (socleProdRep_spec v).1).1 i), fun hall ↦ by
    refine (socleProdRep v).2.1
      (Prod.ext (funext fun i ↦ ?_) (mem_socleProdSet_iff.mp (socleProdRep_spec v).1).2)
    exact (coordToOptionSocle_eq_none_iff _).mp (congrFun hall i)⟩

private lemma socleProdAssociateInv_injective :
    Function.Injective (socleProdAssociateInv (Rloc := Rloc) (Kfld := Kfld)) := by
  intro v₁ v₂ h
  have hx₁ := socleProdRep_spec v₁
  have hx₂ := socleProdRep_spec v₂
  apply Subtype.ext
  rw [hx₁.2, hx₂.2, toAssociateVertex_eq_iff, associated_splitArtinianProd_coord_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
  · rw [← coordToOptionSocle_eq_iff ((mem_socleProdSet_iff.mp hx₁.1).1 i)
      ((mem_socleProdSet_iff.mp hx₂.1).1 i)]
    exact congrFun (congrArg Subtype.val h) i
  · rw [(mem_socleProdSet_iff.mp hx₁.1).2, (mem_socleProdSet_iff.mp hx₂.1).2]

private noncomputable def socleClassRep {i : Fin k} (c : SocleAssociateClass (Rloc i)) :
    NonZeroLocalSocle (Rloc i) :=
  Classical.choose (toSocleAssociateClass_surjective (Rloc i) c)

private lemma socleClassRep_spec {i : Fin k} (c : SocleAssociateClass (Rloc i)) :
    toSocleAssociateClass (Rloc i) (socleClassRep c) = c :=
  Classical.choose_spec (toSocleAssociateClass_surjective (Rloc i) c)

end AssociateBasic

section AssociateArtinianLowerBound

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
  [∀ j, Field (Kfld j)]

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, every class in `fieldIdemAssociateSet Rloc Kfld` is
core-dominating in `associateClassGraph (SplitArtinianProd Rloc Kfld)`. -/
theorem fieldIdemAssociateSet_subset_coreDominatingSet (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    fieldIdemAssociateSet Rloc Kfld ⊆
      coreDominatingSet (associateClassGraph (SplitArtinianProd Rloc Kfld)) := by
  rintro v ⟨j, hj, rfl⟩
  rw [mem_coreDominatingSet_iff]
  intro w hwC hwv
  rw [graphCore_associateClassGraph_eq_image] at hwC
  obtain ⟨y, hyC, rfl⟩ := hwC
  refine associateClassGraph_adj_mk_iff_ne.mpr ⟨hwv.symm, ?_⟩
  change fldIdem j * y.1 = 0
  rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR y).mp hyC with
    hy_nil | ⟨j', c', hy_eq⟩
  · rw [fldIdem_mul, (mem_nilradical_splitArtinianProd_iff.mp hy_nil).2, Pi.zero_apply,
      fldSingle_zero]
  · by_cases hjj' : j = j'
    · subst hjj'
      exfalso
      apply hwv
      rw [toAssociateVertex_eq_iff, hy_eq]
      exact (associated_fldIdem_fldSingle j c').symm
    · rw [hy_eq, fldIdem_def, fldSingle_mul_fldSingle_of_ne hjj']

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, every class in `socleProdAssociateSet Rloc Kfld` is
core-dominating in `associateClassGraph (SplitArtinianProd Rloc Kfld)`. -/
theorem socleProdAssociateSet_subset_coreDominatingSet (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    socleProdAssociateSet Rloc Kfld ⊆
      coreDominatingSet (associateClassGraph (SplitArtinianProd Rloc Kfld)) := by
  rintro v ⟨x, hx_soc, rfl⟩
  rw [mem_coreDominatingSet_iff]
  intro w hwC hwv
  rw [graphCore_associateClassGraph_eq_image] at hwC
  obtain ⟨y, hyC, rfl⟩ := hwC
  exact associateClassGraph_adj_mk_iff_ne.mpr
    ⟨hwv.symm, mul_eq_zero_of_mem_socleProdSet_of_mem_graphCore hNR hx_soc hyC⟩

private lemma socleProdAssociateInv_surjective (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    Function.Surjective (socleProdAssociateInv (Rloc := Rloc) (Kfld := Kfld)) := by
  rintro ⟨f, hf⟩
  let a : ∀ i : Fin k, Rloc i := fun i ↦
    match f i with
    | none => 0
    | some c => (socleClassRep c).1
  have ha_soc : ∀ i : Fin k, a i ∈ localSocle (Rloc i) := fun i ↦ by
    change (match f i with | none => 0 | some c => (socleClassRep c).1) ∈ _
    cases f i with
    | none => exact Submodule.zero_mem _
    | some c => exact (socleClassRep c).2.1
  have ha_opt : ∀ i : Fin k, coordToOptionSocle (a i) (ha_soc i) = f i := fun i ↦ by
    classical
    cases hfi : f i with
    | none =>
      have ha0 : a i = 0 := by simp [a, hfi]
      exact (coordToOptionSocle_eq_none_iff (ha_soc i)).mpr ha0
    | some c =>
      have hai_eq : a i = (socleClassRep c).1 := by simp [a, hfi]
      have hai_ne0 : a i ≠ 0 := hai_eq ▸ (socleClassRep c).2.2
      change (if ha0 : a i = 0 then none else
        some (toSocleAssociateClass (Rloc i) ⟨a i, ha_soc i, ha0⟩)) = some c
      split_ifs with ha0
      · exact False.elim (hai_ne0 ha0)
      · rw [Option.some.injEq]
        have hsub : (⟨a i, ha_soc i, hai_ne0⟩ : NonZeroLocalSocle (Rloc i)) = socleClassRep c :=
          Subtype.ext hai_eq
        rw [hsub, socleClassRep_spec]
  let x₀ : SplitArtinianProd Rloc Kfld := (a, 0)
  have hx₀_soc : x₀ ∈ socleProdSet Rloc Kfld := ⟨ha_soc, rfl⟩
  have hx₀_ne0 : x₀ ≠ 0 := fun h0 ↦ hf <| funext fun i ↦ by
    rw [← ha_opt i, coordToOptionSocle_eq_none_iff]
    exact congrFun (congrArg Prod.fst h0) i
  have hx₀_zd := mem_nonZeroZeroDivisors_of_mem_socleProdSet_of_ne_zero hNR hx₀_soc hx₀_ne0
  let v : socleProdAssociateSet Rloc Kfld :=
    ⟨toAssociateVertex _ ⟨x₀, hx₀_zd⟩, ⟨⟨x₀, hx₀_zd⟩, hx₀_soc, rfl⟩⟩
  refine ⟨v, Subtype.ext (funext fun i ↦ ?_)⟩
  have hx := socleProdRep_spec v
  have hassoc : Associated (socleProdRep v).1 x₀ := toAssociateVertex_eq_iff.mp hx.2.symm
  have hi_assoc : Associated ((socleProdRep v).1.1 i) (a i) :=
    (associated_splitArtinianProd_coord_iff.mp hassoc).1 i
  have hopt_eq : coordToOptionSocle ((socleProdRep v).1.1 i)
      ((mem_socleProdSet_iff.mp hx.1).1 i) = coordToOptionSocle (a i) (ha_soc i) :=
    (coordToOptionSocle_eq_iff _ _).mpr hi_assoc
  exact hopt_eq.trans (ha_opt i)

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, the non-constant-`none` tuples in
`∀ i : Fin k, Option (SocleAssociateClass (Rloc i))` biject onto `socleProdAssociateSet Rloc Kfld`.
-/
noncomputable def socleProdAssociateEquiv (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    {f : ∀ i : Fin k, Option (SocleAssociateClass (Rloc i)) // f ≠ fun _ ↦ none} ≃
      socleProdAssociateSet Rloc Kfld :=
  (Equiv.ofBijective (socleProdAssociateInv (Rloc := Rloc) (Kfld := Kfld))
    ⟨socleProdAssociateInv_injective, socleProdAssociateInv_surjective hNR⟩).symm

/-- `socleProdAssociateSet Rloc Kfld` has extended cardinality
$\prod_{i=1}^k (1 + P(R_i)) - 1$. -/
theorem enatCard_socleProdAssociateSet (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    ENat.card (socleProdAssociateSet Rloc Kfld) =
      (∏ i : Fin k, (1 + socleOrbitCard (Rloc i))) - 1 := by
  let z0 : ∀ i : Fin k, Option (SocleAssociateClass (Rloc i)) := fun _ ↦ none
  have hcongr : ENat.card (socleProdAssociateSet Rloc Kfld) =
      ({f : ∀ i : Fin k, Option (SocleAssociateClass (Rloc i)) | f ≠ z0}).encard := by
    rw [← ENat.card_congr (socleProdAssociateEquiv (Kfld := Kfld) hNR), Set.encard_ofPred]
  have hadd : ({f : ∀ i : Fin k, Option (SocleAssociateClass (Rloc i)) | f ≠ z0}).encard + 1 =
      ∏ i : Fin k, (1 + socleOrbitCard (Rloc i)) := by
    rw [Set.encard_ne_add_one z0, enatCard_pi_fin]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [enatCard_option, socleOrbitCard_def]
  rw [hcongr, ← hadd, enat_add_one_sub_one]

/-- Extended-cardinality lower bound for $D(\Gamma_A(R))$ on `SplitArtinianProd Rloc Kfld`:
$|D(\Gamma_A(R))| \ge \prod_{i=1}^k (1 + P_i) - 1 + m$. -/
theorem le_enatCard_coreDominatingSet_associateClassGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m) :
    (∏ i : Fin k, (1 + socleOrbitCard (Rloc i))) - 1 + (m : ℕ∞) ≤
      ENat.card (coreDominatingSet (associateClassGraph (SplitArtinianProd Rloc Kfld))) := by
  have hsub : socleProdAssociateSet Rloc Kfld ∪ fieldIdemAssociateSet Rloc Kfld ⊆
      coreDominatingSet (associateClassGraph (SplitArtinianProd Rloc Kfld)) :=
    Set.union_subset (socleProdAssociateSet_subset_coreDominatingSet hNR)
      (fieldIdemAssociateSet_subset_coreDominatingSet hNR)
  have hdisj : Disjoint (socleProdAssociateSet Rloc Kfld) (fieldIdemAssociateSet Rloc Kfld) :=
    disjoint_fieldIdemAssociateSet_socleProdAssociateSet.symm
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_union_eq hdisj, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq,
    ← ENat.card_coe_set_eq, enatCard_socleProdAssociateSet hNR,
    enatCard_fieldIdemAssociateSet hNF] at hle
  exact hle

end AssociateArtinianLowerBound

/-! ### 2. Graph-Isomorphism Characterization of Artinian Gorenstein Rings -/

section MainTheoremA

private lemma natCast_sub_one_le_enat {N : ℕ} {a : ℕ∞} (h : (N : ℕ∞) ≤ a) :
    ((N - 1 : ℕ) : ℕ∞) ≤ a - 1 := by
  cases a with
  | top => exact le_top
  | coe n =>
    have hn : N ≤ n := Nat.cast_le.mp h
    exact Nat.cast_le.mpr (Nat.sub_le_sub_right hn 1)

/-- Strict domination-count inequality $|D(\Gamma_E(R))| < |D(\Gamma_A(R))|$ on
`SplitArtinianProd Rloc Kfld` whenever some local factor `Rloc j` is not Gorenstein Artinian. -/
theorem enatCard_coreDominatingSet_compressed_lt_associate_of_not_isGorensteinArtin
    {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
    [∀ j, Field (Kfld j)] (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m)
    (hNG : ∃ j : Fin k, ¬ IsLocalRing.IsGorensteinArtin (Rloc j)) :
    ENat.card (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) <
      ENat.card (coreDominatingSet (associateClassGraph (SplitArtinianProd Rloc Kfld))) := by
  obtain ⟨j₀, hj₀⟩ := hNG
  have hDE := enatCard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd
    (Kfld := Kfld) hNR hNF
  have hDA := le_enatCard_coreDominatingSet_associateClassGraph_splitArtinianProd
    (Kfld := Kfld) hNR hNF
  rw [hDE]
  refine lt_of_lt_of_le ?_ hDA
  have hPj₀ : (4 : ℕ∞) ≤ 1 + socleOrbitCard (Rloc j₀) := by
    have h3 : (3 : ℕ∞) ≤ socleOrbitCard (Rloc j₀) :=
      three_le_socleOrbitCard_of_not_isGorensteinArtin hj₀
    have h13 : (4 : ℕ∞) = 1 + 3 := rfl
    rw [h13]
    exact add_le_add le_rfl h3
  by_cases hk1 : k = 1
  · have huniv : (Finset.univ : Finset (Fin k)) = {j₀} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    have hprod : (4 : ℕ∞) ≤ ∏ i : Fin k, (1 + socleOrbitCard (Rloc i)) := by
      rw [huniv, Finset.prod_singleton]
      exact hPj₀
    have hsub : ((4 - 1 : ℕ) : ℕ∞) ≤ (∏ i : Fin k, (1 + socleOrbitCard (Rloc i))) - 1 :=
      natCast_sub_one_le_enat hprod
    have hmid : ((3 + m : ℕ) : ℕ∞) ≤
        (∏ i : Fin k, (1 + socleOrbitCard (Rloc i))) - 1 + (m : ℕ∞) := by
      rw [Nat.cast_add]
      exact add_le_add hsub le_rfl
    have hdelta := compressedDelta_le_one Rloc
    have hlt_nat : 2 ^ k - 1 + m + compressedDelta Rloc < 3 + m := by
      subst hk1; omega
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt_nat) hmid
  · classical
    have hk_pos : 1 ≤ k := by have := j₀.isLt; omega
    have hdelta0 : compressedDelta Rloc = 0 := compressedDelta_of_ne_one hk1
    have hPi : ∀ i ∈ (Finset.univ : Finset (Fin k)).erase j₀,
        (2 : ℕ∞) ≤ 1 + socleOrbitCard (Rloc i) := fun i _ ↦ by
      have h11 : (2 : ℕ∞) = 1 + 1 := rfl
      rw [h11]
      exact add_le_add le_rfl (socleOrbitCard_pos (R := Rloc i))
    have herase_prod : (2 : ℕ∞) ^ (k - 1) ≤
        ∏ i ∈ (Finset.univ : Finset (Fin k)).erase j₀, (1 + socleOrbitCard (Rloc i)) := by
      have hcard : ((Finset.univ : Finset (Fin k)).erase j₀).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod hPi
    have hpow_eq : ((2 ^ (k + 1) : ℕ) : ℕ∞) = (4 : ℕ∞) * (2 : ℕ∞) ^ (k - 1) := by
      have hnat : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
        have hk_eq : k + 1 = (k - 1) + 2 := by omega
        rw [hk_eq, Nat.pow_add]
        ring
      rw [hnat, Nat.cast_mul, Nat.cast_pow]
      rfl
    have hprod : ((2 ^ (k + 1) : ℕ) : ℕ∞) ≤ ∏ i : Fin k, (1 + socleOrbitCard (Rloc i)) := by
      rw [hpow_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      exact mul_le_mul' hPj₀ herase_prod
    have hsub : ((2 ^ (k + 1) - 1 : ℕ) : ℕ∞) ≤
        (∏ i : Fin k, (1 + socleOrbitCard (Rloc i))) - 1 :=
      natCast_sub_one_le_enat hprod
    have hmid : ((2 ^ (k + 1) - 1 + m : ℕ) : ℕ∞) ≤
        (∏ i : Fin k, (1 + socleOrbitCard (Rloc i))) - 1 + (m : ℕ∞) := by
      rw [Nat.cast_add]
      exact add_le_add hsub le_rfl
    have hlt_nat : 2 ^ k - 1 + m + compressedDelta Rloc < 2 ^ (k + 1) - 1 + m := by
      rw [hdelta0, add_zero]
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt_nat) hmid

/-- Four-way equivalence (`List.TFAE`) for a commutative Artinian ring `R` between:
1. `IsArtinianGorenstein R`;
2. $|D(\Gamma_A(R))| = |D(\Gamma_E(R))|$ in `ℕ∞`;
3. $\Gamma_A(R) \simeq_g \Gamma_E(R)$ as graphs;
4. the natural compression map `associateToCompressed R` is a graph isomorphism. -/
theorem isArtinianGorenstein_mainA_tfae (R : Type u) [CommRing R] [IsArtinianRing R] :
    List.TFAE
      [ IsArtinianGorenstein R,
        ENat.card (coreDominatingSet (associateClassGraph R)) =
          ENat.card (coreDominatingSet (compressedZeroDivisorGraph R)),
        Nonempty (associateClassGraph R ≃g compressedZeroDivisorGraph R),
        IsGraphIso (associateClassGraph R) (compressedZeroDivisorGraph R)
          (associateToCompressed R) ] := by
  tfae_have 1 ↔ 4 := isArtinianGorenstein_iff_isGraphIso_associateToCompressed
  tfae_have 4 → 3 := fun h ↦ ⟨h.toIso⟩
  tfae_have 3 → 2 := fun ⟨e⟩ ↦ enatCard_coreDominatingSet_eq_of_iso e
  tfae_have 2 → 1 := by
    intro heq
    by_contra hNG
    obtain ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨e⟩⟩ :=
      exists_splitArtinianProd_ringEquiv R
    rw [isArtinianGorenstein_iff_of_ringEquiv e, isArtinianGorenstein_splitArtinianProd_iff] at hNG
    push Not at hNG
    obtain ⟨j₀, hj₀⟩ := hNG
    have hk1 : 1 ≤ k := by have := j₀.isLt; omega
    have hlt := enatCard_coreDominatingSet_compressed_lt_associate_of_not_isGorensteinArtin
      (Kfld := Kfld) hNR (Or.inl hk1) ⟨j₀, hj₀⟩
    have heq_prod :
        ENat.card (coreDominatingSet (associateClassGraph (SplitArtinianProd Rloc Kfld))) =
          ENat.card
            (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) := by
      rw [← enatCard_coreDominatingSet_eq_of_iso (associateClassGraphIso e),
        ← enatCard_coreDominatingSet_eq_of_iso (compressedZeroDivisorGraphIso e), heq]
    exact hlt.ne heq_prod.symm
  tfae_finish

/-- Graph-isomorphism characterization of Artinian Gorenstein rings: a commutative Artinian ring
`R` is Gorenstein if and only if $\Gamma_A(R) \simeq_g \Gamma_E(R)$. -/
theorem isArtinianGorenstein_iff_nonempty_associateClassGraph_iso (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    IsArtinianGorenstein R ↔
      Nonempty (associateClassGraph R ≃g compressedZeroDivisorGraph R) :=
  (isArtinianGorenstein_mainA_tfae R).out 1 3

/-- Extended-cardinality characterization of Artinian Gorenstein rings via equal core-dominating
counts in $\Gamma_A(R)$ and $\Gamma_E(R)$. -/
theorem isArtinianGorenstein_iff_enatCard_coreDominatingSet_eq (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    IsArtinianGorenstein R ↔
      ENat.card (coreDominatingSet (associateClassGraph R)) =
        ENat.card (coreDominatingSet (compressedZeroDivisorGraph R)) :=
  (isArtinianGorenstein_mainA_tfae R).out 1 2

/-- `Cardinal.mk` characterization of Artinian Gorenstein rings via equal cardinalities of
core-dominating vertex sets in $\Gamma_A(R)$ and $\Gamma_E(R)$. -/
theorem isArtinianGorenstein_iff_cardinalMk_coreDominatingSet_eq (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    IsArtinianGorenstein R ↔
      Cardinal.mk (coreDominatingSet (associateClassGraph R)) =
        Cardinal.mk (coreDominatingSet (compressedZeroDivisorGraph R)) := by
  refine ⟨fun hG ↦ ?_, fun hcard ↦ ?_⟩
  · obtain ⟨e⟩ := (isArtinianGorenstein_iff_nonempty_associateClassGraph_iso R).mp hG
    exact cardinalMk_coreDominatingSet_eq_of_iso e
  · rw [isArtinianGorenstein_iff_enatCard_coreDominatingSet_eq]
    simpa only [Cardinal.toENat_mk] using congrArg Cardinal.toENat hcard

/-- Quasi-Frobenius formulation of the graph-isomorphism characterization for commutative Artinian
rings: `IsQuasiFrobeniusRing R` holds if and only if $\Gamma_A(R) \simeq_g \Gamma_E(R)$. -/
theorem isQuasiFrobeniusRing_iff_nonempty_associateClassGraph_iso (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    IsQuasiFrobeniusRing R ↔
      Nonempty (associateClassGraph R ≃g compressedZeroDivisorGraph R) :=
  isArtinianGorenstein_iff_isQuasiFrobeniusRing.symm.trans
    (isArtinianGorenstein_iff_nonempty_associateClassGraph_iso R)

end MainTheoremA

/-! ### 3. Intended-Domain Multi-Factor Benchmarks -/

section MultiFactorBenchmarks

private lemma not_isLocalRing_prod {A B : Type*} [CommRing A] [CommRing B] [Nontrivial A]
    [Nontrivial B] : ¬ IsLocalRing (A × B) := by
  intro _
  have hnu1 : ¬ IsUnit ((1, 0) : A × B) := fun ⟨u, hu⟩ ↦
    zero_ne_one (α := B) (by
      have h := congrArg Prod.snd u.mul_inv
      rw [hu] at h
      simp at h)
  have hnu2 : ¬ IsUnit ((1 : A × B) - (1, 0)) := fun ⟨u, hu⟩ ↦
    zero_ne_one (α := A) (by
      have h := congrArg Prod.fst u.mul_inv
      rw [hu] at h
      simp at h)
  exact (IsLocalRing.isUnit_or_isUnit_one_sub_self ((1, 0) : A × B)).elim hnu1 hnu2

private lemma isLocalRing_zmod_eight_bench : IsLocalRing (ZMod 8) := by
  have _ : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have hsq : ∀ a : ZMod 8, a * a = 1 ∨ (1 - a) * (1 - a) = 1 := by decide
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    (hsq a).imp (IsUnit.of_mul_eq_one a) (IsUnit.of_mul_eq_one (1 - a))

private lemma not_isReduced_zmod_eight_bench : ¬ IsReduced (ZMod 8) := by
  intro hR
  exact absurd (IsReduced.eq_zero (4 : ZMod 8) ⟨2, by decide⟩) (by decide)

/-- `ZMod 8 × ZMod 2` is not a local ring. -/
theorem not_isLocalRing_zmod_eight_prod_zmod_two : ¬ IsLocalRing (ZMod 8 × ZMod 2) := by
  have _ : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have _ : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  exact not_isLocalRing_prod

/-- `ZMod 8 × ZMod 2` is not reduced. -/
theorem not_isReduced_zmod_eight_prod_zmod_two : ¬ IsReduced (ZMod 8 × ZMod 2) := by
  intro hR
  have h0 : ((4, 0) : ZMod 8 × ZMod 2) = 0 := IsReduced.eq_zero (4, 0) ⟨2, by decide⟩
  exact absurd (congrArg Prod.fst h0) (by decide)

/-- `ZMod 8 × ZMod 2` is a non-local, non-reduced Artinian Gorenstein ring. -/
theorem isArtinianGorenstein_zmod_eight_prod_zmod_two :
    IsArtinianGorenstein (ZMod 8 × ZMod 2) := by
  rw [isArtinianGorenstein_prod_iff]
  exact ⟨isArtinianGorenstein_iff_isQuasiFrobeniusRing.mpr inferInstance,
    isArtinianGorenstein_iff_isQuasiFrobeniusRing.mpr inferInstance⟩

/-- The associate class graph and compressed zero-divisor graph of `ZMod 8 × ZMod 2` are
isomorphic. -/
theorem nonempty_associateClassGraph_iso_zmod_eight_prod_zmod_two :
    Nonempty
      (associateClassGraph (ZMod 8 × ZMod 2) ≃g compressedZeroDivisorGraph (ZMod 8 × ZMod 2)) := by
  have _ : IsArtinianRing (ZMod 8 × ZMod 2) :=
    isArtinianGorenstein_zmod_eight_prod_zmod_two.isArtinianRing
  exact (isArtinianGorenstein_iff_nonempty_associateClassGraph_iso (ZMod 8 × ZMod 2)).mp
    isArtinianGorenstein_zmod_eight_prod_zmod_two

/-- In `ZMod 8 × ZMod 2` ($k = 1, m = 1, \delta = 1$), the core-dominating vertex set of
$\Gamma_E(\mathbb{Z}_8 \times \mathbb{Z}_2)$ has cardinality $2^1 - 1 + 1 + 1 = 3$. -/
theorem ncard_coreDominatingSet_compressedZeroDivisorGraph_zmod_eight_prod_zmod_two :
    (coreDominatingSet (compressedZeroDivisorGraph (ZMod 8 × ZMod 2))).ncard = 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : IsLocalRing (ZMod 8) := isLocalRing_zmod_eight_bench
  let _ : IsArtinianRing (ZMod 8) := IsArtinianRing.of_finite (ZMod 8) (ZMod 8)
  let Rloc : Fin 1 → Type := fun _ ↦ ZMod 8
  let Kfld : Fin 1 → Type := fun _ ↦ ZMod 2
  let e : (ZMod 8 × ZMod 2) ≃+* SplitArtinianProd Rloc Kfld :=
    RingEquiv.prodCongr (RingEquiv.piUnique Rloc).symm (RingEquiv.piUnique Kfld).symm
  have hNR : ∀ i : Fin 1, ¬ IsReduced (Rloc i) := fun _ ↦ not_isReduced_zmod_eight_bench
  have hNF : (1 ≤ 1 ∨ 2 ≤ 1) := Or.inl le_rfl
  have hdelta : compressedDelta Rloc = 1 :=
    compressedDelta_eq_one_iff.mpr ⟨rfl, enatCard_compressedVertex_zmod_eight⟩
  rw [ncard_coreDominatingSet_eq_of_iso (compressedZeroDivisorGraphIso e),
    ncard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd hNR hNF, hdelta]
  rfl

/-- `DualNumber ℚ × ℚ` is infinite. -/
theorem infinite_dualNumber_rat_prod_rat : Infinite (DualNumber ℚ × ℚ) :=
  Infinite.of_surjective Prod.snd fun q ↦ ⟨(0, q), rfl⟩

/-- `DualNumber ℚ × ℚ` is not a local ring. -/
theorem not_isLocalRing_dualNumber_rat_prod_rat : ¬ IsLocalRing (DualNumber ℚ × ℚ) :=
  not_isLocalRing_prod

/-- `DualNumber ℚ × ℚ` is not reduced. -/
theorem not_isReduced_dualNumber_rat_prod_rat : ¬ IsReduced (DualNumber ℚ × ℚ) := by
  intro hR
  have heps_sq : ((DualNumber.eps : DualNumber ℚ), (0 : ℚ)) ^ 2 = 0 := by
    ext <;> simp [sq]
  have h0 := IsReduced.eq_zero ((DualNumber.eps : DualNumber ℚ), (0 : ℚ)) ⟨2, heps_sq⟩
  have hsnd : ((DualNumber.eps : DualNumber ℚ).snd : ℚ) = 0 :=
    congrArg TrivSqZeroExt.snd (congrArg Prod.fst h0)
  exact one_ne_zero hsnd

/-- `DualNumber ℚ × ℚ` is an infinite, non-local, non-reduced Artinian Gorenstein ring. -/
theorem isArtinianGorenstein_dualNumber_rat_prod_rat :
    IsArtinianGorenstein (DualNumber ℚ × ℚ) := by
  rw [isArtinianGorenstein_prod_iff]
  exact ⟨isArtinianGorenstein_local_iff.mpr (DualNumber.isGorensteinArtin ℚ),
    isArtinianGorenstein_of_field ℚ⟩

/-- The associate class graph and compressed zero-divisor graph of the infinite Artinian Gorenstein
ring `DualNumber ℚ × ℚ` are isomorphic. -/
theorem nonempty_associateClassGraph_iso_dualNumber_rat_prod_rat :
    Nonempty
      (associateClassGraph (DualNumber ℚ × ℚ) ≃g
        compressedZeroDivisorGraph (DualNumber ℚ × ℚ)) := by
  have _ : IsArtinianRing (DualNumber ℚ × ℚ) :=
    isArtinianGorenstein_dualNumber_rat_prod_rat.isArtinianRing
  exact (isArtinianGorenstein_iff_nonempty_associateClassGraph_iso (DualNumber ℚ × ℚ)).mp
    isArtinianGorenstein_dualNumber_rat_prod_rat

/-- Multi-factor negative witness: `BasicNonGorensteinRing × ZMod 2` is not Artinian Gorenstein. -/
theorem not_isArtinianGorenstein_basicNonGorenstein_prod_zmod_two :
    ¬ IsArtinianGorenstein (BasicNonGorensteinRing × ZMod 2) := by
  rw [isArtinianGorenstein_prod_iff]
  exact fun ⟨h1, _⟩ ↦ not_isArtinianGorenstein_basicNonGorensteinRing h1

/-- Multi-factor negative witness: the associate class graph and compressed zero-divisor graph of
`BasicNonGorensteinRing × ZMod 2` are not isomorphic. -/
theorem not_nonempty_associateClassGraph_iso_basicNonGorenstein_prod_zmod_two :
    ¬ Nonempty
      (associateClassGraph (BasicNonGorensteinRing × ZMod 2) ≃g
        compressedZeroDivisorGraph (BasicNonGorensteinRing × ZMod 2)) := by
  have _ : IsArtinianRing (BasicNonGorensteinRing × ZMod 2) := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact inferInstance
  exact mt (isArtinianGorenstein_iff_nonempty_associateClassGraph_iso
    (BasicNonGorensteinRing × ZMod 2)).mpr
    not_isArtinianGorenstein_basicNonGorenstein_prod_zmod_two

end MultiFactorBenchmarks

end Papers.arxiv_2609_36021
