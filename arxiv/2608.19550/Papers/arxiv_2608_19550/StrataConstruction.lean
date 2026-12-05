module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.Defs
public import Papers.arxiv_2608_19550.SubspaceCounting

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Hamming-Weight Strata Construction and Point/Plane Incidence Enumeration

This module formalizes the Hamming-weight-symmetric projective multiset family and the explicit
discrete Wang–Yaakobi strata construction $\mathcal{H}_q \subseteq \mathrm{PG}(3, q)$ of
Van de Voorde and Zullo (`arXiv:2608.19550v1`), proving its coordinate-permutation symmetry,
defining its closed-form rational recovery expectation formula, and establishing the point and
plane incidence enumerations in $\mathrm{PG}(3, q)$, under standard Lean axioms.

## Main declarations

- **Hamming-weight-symmetric strata multisets and coordinate symmetry**:
  - `Papers.arxiv_2608_19550.hammingStrataMultiset`,
    `Papers.arxiv_2608_19550.card_hammingStrataMultiset`,
    `Papers.arxiv_2608_19550.multisetRecoveryExpectation_hammingStrataMultiset_eq`:
    general Hamming-weight-symmetric multiset $\sum_{j=0}^k m_j \Omega_{j+1}$ in $\mathrm{PG}(k, F)$
    of total size $\sum_{j=0}^k m_j \binom{k+1}{j+1} (q - 1)^j$, with coordinate-permutation
    invariance across all fundamental points.
  - `Papers.arxiv_2608_19550.discreteWYMultiset`,
    `Papers.arxiv_2608_19550.discreteWYMultiset_eq_hammingStrataMultiset`,
    `Papers.arxiv_2608_19550.card_discreteWYMultiset`,
    `Papers.arxiv_2608_19550.multisetRecoveryExpectation_discreteWYMultiset_congr`:
    the explicit projective multiset
    $\mathcal{H}_q = 5(q - 1)^3 \Omega_1 + 4(q - 1)^2 \Omega_2 + 3 \Omega_4$ in
    $\mathrm{PG}(3, F)$ of total size $47(q - 1)^3$.
- **Rational expectation formula and point/plane incidence sums**:
  - `Papers.arxiv_2608_19550.discreteWYExpectationFormula`: exact partial-fraction rational
    formula for $\mathbb{E}[\tau_{P_i}(\mathcal{H}_q)]$.
  - `Papers.arxiv_2608_19550.count_discreteWYMultiset`,
    `Papers.arxiv_2608_19550.betaCount_one_discreteWYMultiset`,
    `Papers.arxiv_2608_19550.finsum_points_discreteWYMultiset`,
    `Papers.arxiv_2608_19550.finsum_planes_discreteWYMultiset`: exact point multiplicities,
    $s = 1$ count, and point/plane intersection-multiplicity sums avoiding $P_0$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

- Section 4.3 (, Equation ,
  Proposition ): `hammingStrataMultiset`, `discreteWYMultiset`,
  `card_discreteWYMultiset`, `multisetRecoveryExpectation_discreteWYMultiset_congr`.
- Appendix B (`Proof of Proposition \ref{prop:fullstrata}`): `discreteWYExpectationFormula`,
  `betaCount_one_discreteWYMultiset`, `finsum_points_discreteWYMultiset`,
  `finsum_planes_discreteWYMultiset`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Hamming-Weight-Symmetric Strata Multisets and Coordinate Symmetry -/

/-- General Hamming-weight-symmetric projective multiset
$\sum_{j=0}^k m_j \Omega_{j+1}$ in $\mathrm{PG}(k, F)$, assigning multiplicity $m_j \in \mathbb{N}$
to every projective point of coordinate support size $j + 1$. -/
noncomputable def hammingStrataMultiset (k : ℕ) (F : Type*) [Field F] [Fintype F]
    (m : Fin (k + 1) → ℕ) : Multiset (PG k F) :=
  ∑ j : Fin (k + 1), (m j) • (supportStratum k F (j.val + 1)).val

/-- Explicit unfolding of `hammingStrataMultiset`. -/
theorem hammingStrataMultiset_def (k : ℕ) (F : Type*) [Field F] [Fintype F]
    (m : Fin (k + 1) → ℕ) :
    hammingStrataMultiset k F m =
      ∑ j : Fin (k + 1), (m j) • (supportStratum k F (j.val + 1)).val := by
  rfl

/-- Total cardinality of `hammingStrataMultiset k F m`:
$\sum_{j=0}^k m_j \binom{k+1}{j+1} (q - 1)^j$. -/
theorem card_hammingStrataMultiset (k : ℕ) (F : Type*) [Field F] [Fintype F]
    (m : Fin (k + 1) → ℕ) :
    (hammingStrataMultiset k F m).card =
      ∑ j : Fin (k + 1), m j * (k + 1).choose (j.val + 1) * (Fintype.card F - 1) ^ j.val := by
  rw [hammingStrataMultiset_def, Multiset.card_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Multiset.card_nsmul, Finset.card_val, card_supportStratum k F (by omega : 1 ≤ j.val + 1),
    Nat.add_sub_cancel, mul_assoc]

/-- The explicit discrete Wang–Yaakobi projective multiset
$\mathcal{H}_q = 5(q - 1)^3 \Omega_1 + 4(q - 1)^2 \Omega_2 + 3 \Omega_4$ in $\mathrm{PG}(3, F)$. -/
noncomputable def discreteWYMultiset (F : Type*) [Field F] [Fintype F] : Multiset (PG 3 F) :=
  (5 * (Fintype.card F - 1) ^ 3) • (supportStratum 3 F 1).val +
    (4 * (Fintype.card F - 1) ^ 2) • (supportStratum 3 F 2).val +
    3 • (supportStratum 3 F 4).val

/-- Explicit unfolding of `discreteWYMultiset`. -/
theorem discreteWYMultiset_def (F : Type*) [Field F] [Fintype F] :
    discreteWYMultiset F =
      (5 * (Fintype.card F - 1) ^ 3) • (supportStratum 3 F 1).val +
        (4 * (Fintype.card F - 1) ^ 2) • (supportStratum 3 F 2).val +
        3 • (supportStratum 3 F 4).val := by
  rfl

/-- `discreteWYMultiset F` is the specialization of `hammingStrataMultiset 3 F` at weight vector
$![5(q - 1)^3, 4(q - 1)^2, 0, 3]$. -/
theorem discreteWYMultiset_eq_hammingStrataMultiset (F : Type*) [Field F] [Fintype F] :
    discreteWYMultiset F =
      hammingStrataMultiset 3 F
        ![5 * (Fintype.card F - 1) ^ 3, 4 * (Fintype.card F - 1) ^ 2, 0, 3] := by
  rw [discreteWYMultiset_def, hammingStrataMultiset_def, Fin.sum_univ_four]
  simp

/-- Over a finite field $F$ of order $q$, the multiset $\mathcal{H}_q$ has total size
$47(q - 1)^3$. -/
@[simp, grind =]
theorem card_discreteWYMultiset (F : Type*) [Field F] [Fintype F] :
    (discreteWYMultiset F).card = 47 * (Fintype.card F - 1) ^ 3 := by
  rw [discreteWYMultiset_def, Multiset.card_add, Multiset.card_add, Multiset.card_nsmul,
    Multiset.card_nsmul, Multiset.card_nsmul, Finset.card_val, Finset.card_val, Finset.card_val,
    card_supportStratum_three_one, card_supportStratum_three_two, card_supportStratum_three_four]
  ring

private def coordPermLinearEquiv (k : ℕ) (F : Type*) [Field F]
    (σ : Equiv.Perm (Fin (k + 1))) : (Fin (k + 1) → F) ≃ₗ[F] (Fin (k + 1) → F) :=
  LinearEquiv.funCongrLeft F F σ.symm

private lemma mapEquiv_coordPermLinearEquiv_fundamentalPoint {k : ℕ} {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    Projectivization.mapEquiv (coordPermLinearEquiv k F σ) (fundamentalPoint k F i) =
      fundamentalPoint k F (σ i) := by
  rw [fundamentalPoint_def, fundamentalPoint_def, Projectivization.mapEquiv_apply,
    Projectivization.map_mk]
  congr 1
  ext j
  simp only [coordPermLinearEquiv, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
    Pi.single_apply]
  by_cases h : σ.symm j = i
  · have hj : j = σ i := (σ.symm_apply_eq).mp h
    simp [hj]
  · have hj : j ≠ σ i := fun heq ↦ h ((σ.symm_apply_eq).mpr heq)
    simp [h, hj]

private lemma supportSize_mapEquiv_coordPermLinearEquiv {k : ℕ} {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin (k + 1))) (Q : PG k F) :
    supportSize (Projectivization.mapEquiv (coordPermLinearEquiv k F σ) Q) = supportSize Q := by
  induction Q using Projectivization.ind with | h v hv =>
  rw [Projectivization.mapEquiv_apply, Projectivization.map_mk, supportSize_def, supportSize_def]
  refine Finset.card_bij (fun j _ ↦ σ.symm j)
    (fun j hj ↦ by rw [mem_pointSupport_mk_iff] at hj ⊢; exact hj)
    (fun _ _ _ _ h ↦ σ.symm.injective h)
    (fun i hi ↦ ⟨σ i, by
      rw [mem_pointSupport_mk_iff] at hi ⊢
      simpa [coordPermLinearEquiv] using hi, σ.symm_apply_apply i⟩)

private lemma map_supportStratum_coordPermLinearEquiv {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (σ : Equiv.Perm (Fin (k + 1))) (j : ℕ) :
    (supportStratum k F j).val.map
        (Projectivization.mapEquiv (coordPermLinearEquiv k F σ)) =
      (supportStratum k F j).val := by
  let e : PG k F ≃ PG k F := Projectivization.mapEquiv (coordPermLinearEquiv k F σ)
  have hfin : (supportStratum k F j).map e.toEmbedding = supportStratum k F j := by
    ext Q
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_supportStratum_iff]
    refine ⟨?_, fun hQ ↦ ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    · rintro ⟨R, hR, rfl⟩
      rwa [supportSize_mapEquiv_coordPermLinearEquiv]
    · have h := supportSize_mapEquiv_coordPermLinearEquiv σ (e.symm Q)
      have happ : Projectivization.mapEquiv (coordPermLinearEquiv k F σ) (e.symm Q) = Q :=
        e.apply_symm_apply Q
      rw [happ] at h
      exact h.symm.trans hQ
  exact congr_arg Finset.val hfin

private lemma multiset_map_sum {α β ι : Type*} (f : α → β) (s : Finset ι)
    (g : ι → Multiset α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

private lemma map_hammingStrataMultiset_coordPermLinearEquiv {k : ℕ} {F : Type*} [Field F]
    [Fintype F] (m : Fin (k + 1) → ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    (hammingStrataMultiset k F m).map
        (Projectivization.mapEquiv (coordPermLinearEquiv k F σ)) =
      hammingStrataMultiset k F m := by
  rw [hammingStrataMultiset_def, multiset_map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Multiset.map_nsmul, map_supportStratum_coordPermLinearEquiv]

private lemma map_discreteWYMultiset_coordPermLinearEquiv {F : Type*} [Field F] [Fintype F]
    (σ : Equiv.Perm (Fin 4)) :
    (discreteWYMultiset F).map (Projectivization.mapEquiv (coordPermLinearEquiv 3 F σ)) =
      discreteWYMultiset F := by
  rw [discreteWYMultiset_eq_hammingStrataMultiset]
  exact map_hammingStrataMultiset_coordPermLinearEquiv _ σ

/-- Coordinate-permutation symmetry of `hammingStrataMultiset`: every fundamental point $P_i$ in
$\mathrm{PG}(k, F)$ has the same expected recovery read count. -/
theorem multisetRecoveryExpectation_hammingStrataMultiset_eq (k : ℕ) (F : Type*) [Field F]
    [Fintype F] (m : Fin (k + 1) → ℕ) (i j : Fin (k + 1)) :
    multisetRecoveryExpectation (fundamentalPoint k F i) (hammingStrataMultiset k F m) =
      multisetRecoveryExpectation (fundamentalPoint k F j) (hammingStrataMultiset k F m) := by
  classical
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap i j
  have hmap := multisetRecoveryExpectation_mapEquiv (coordPermLinearEquiv k F σ)
    (fundamentalPoint k F i) (hammingStrataMultiset k F m)
  rw [mapEquiv_coordPermLinearEquiv_fundamentalPoint, Equiv.swap_apply_left,
    map_hammingStrataMultiset_coordPermLinearEquiv] at hmap
  exact hmap.symm

/-- Coordinate-permutation symmetry of $\mathcal{H}_q$: the expected recovery read count
$\mathbb{E}[\tau_{P_i}(\mathcal{H}_q)]$ is independent of $i \in \mathrm{Fin}\, 4$. -/
theorem multisetRecoveryExpectation_discreteWYMultiset_congr (F : Type*) [Field F] [Fintype F]
    (i j : Fin 4) :
    multisetRecoveryExpectation (fundamentalPoint 3 F i) (discreteWYMultiset F) =
      multisetRecoveryExpectation (fundamentalPoint 3 F j) (discreteWYMultiset F) := by
  rw [discreteWYMultiset_eq_hammingStrataMultiset]
  exact multisetRecoveryExpectation_hammingStrataMultiset_eq 3 F _ i j

private lemma multisetSubspaceCount_discreteWYMultiset_map_coordPerm {F : Type*} [Field F]
    [Fintype F] (σ : Equiv.Perm (Fin 4)) (W : Projectivization.Subspace F (Fin 4 → F)) :
    multisetSubspaceCount (discreteWYMultiset F)
        (Projectivization.Subspace.map (coordPermLinearEquiv 3 F σ).toLinearMap
          (coordPermLinearEquiv 3 F σ).injective W) =
      multisetSubspaceCount (discreteWYMultiset F) W := by
  classical
  let e := coordPermLinearEquiv 3 F σ
  rw [multisetSubspaceCount_def, multisetSubspaceCount_def]
  conv_lhs => rw [← map_discreteWYMultiset_coordPermLinearEquiv (F := F) σ]
  rw [Multiset.filter_map, Multiset.card_map]
  refine congr_arg Multiset.card (Multiset.filter_congr fun Q _ ↦ ?_)
  change Projectivization.mapEquiv e Q ∈
    (Projectivization.Subspace.map e.toLinearMap e.injective W : Set (PG 3 F)) ↔ Q ∈ W
  rw [Projectivization.Subspace.coe_map, Projectivization.mapEquiv_apply]
  exact (Projectivization.map_injective e.toLinearMap e.injective).mem_set_image

/-! ### 2. Exact Closed-Form Rational Formula -/

/-- Exact partial-fraction closed-form rational expression for the expected recovery read count
$\mathbb{E}[\tau_{P_i}(\mathcal{H}_q)]$ of `discreteWYMultiset`. -/
noncomputable def discreteWYExpectationFormula (q : ℝ) : ℝ :=
  37968534049 / 11001615240 +
  (-3411 * q ^ 2 + 8703 * q - 5562) / (2209 * (47 * q ^ 3 - 141 * q ^ 2 + 138 * q - 38)) +
  (11467308 * q ^ 2 - 27062628 * q + 15125322) /
    (4879681 * (47 * q ^ 3 - 145 * q ^ 2 + 146 * q - 45)) +
  2303 / (363 * (33 * q - 40)) -
  188 / (1029 * (21 * q - 23)) +
  (846 * q ^ 2 - 1692 * q + 873) / (2209 * (47 * q ^ 3 - 141 * q ^ 2 + 141 * q - 50)) +
  150528 / (4879681 * (47 * q - 51)) +
  (188 - 705 * q) / (2744 * (14 * q ^ 2 - 33 * q + 20)) -
  82944 / (103823 * (47 * q - 59)) +
  (-47 * q + 47) / (196 * (14 * q ^ 2 - 28 * q + 13)) +
  (128235 - 153147 * q) / (103823 * (47 * q ^ 2 - 102 * q + 52)) +
  (600813 * q ^ 2 - 1174806 * q + 630081) /
    (103823 * (47 * q ^ 3 - 168 * q ^ 2 + 198 * q - 80))

/-- Explicit unfolding of `discreteWYExpectationFormula`. -/
theorem discreteWYExpectationFormula_def (q : ℝ) :
    discreteWYExpectationFormula q =
      37968534049 / 11001615240 +
      (-3411 * q ^ 2 + 8703 * q - 5562) / (2209 * (47 * q ^ 3 - 141 * q ^ 2 + 138 * q - 38)) +
      (11467308 * q ^ 2 - 27062628 * q + 15125322) /
        (4879681 * (47 * q ^ 3 - 145 * q ^ 2 + 146 * q - 45)) +
      2303 / (363 * (33 * q - 40)) -
      188 / (1029 * (21 * q - 23)) +
      (846 * q ^ 2 - 1692 * q + 873) / (2209 * (47 * q ^ 3 - 141 * q ^ 2 + 141 * q - 50)) +
      150528 / (4879681 * (47 * q - 51)) +
      (188 - 705 * q) / (2744 * (14 * q ^ 2 - 33 * q + 20)) -
      82944 / (103823 * (47 * q - 59)) +
      (-47 * q + 47) / (196 * (14 * q ^ 2 - 28 * q + 13)) +
      (128235 - 153147 * q) / (103823 * (47 * q ^ 2 - 102 * q + 52)) +
      (600813 * q ^ 2 - 1174806 * q + 630081) /
        (103823 * (47 * q ^ 3 - 168 * q ^ 2 + 198 * q - 80)) := by
  rfl

/-! ### 3. Point, Plane, and Line Incidence Counts in $\mathrm{PG}(3, F)$ -/

private lemma card_field_ge_two (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

private lemma card_filter_ne_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (Finset.univ.filter (fun x : α ↦ x ≠ a)).card = Fintype.card α - 1 := by
  rw [show Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a by
    ext x; simp [and_comm], Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private lemma sum_univ_eq_add_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) (h : α → ℝ) :
    (∑ x : α, h x) = h a + ∑ x ∈ Finset.univ.filter (· ≠ a), h x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 2; ext x; simp [and_comm]

private lemma card_filter_planeChart {α : Type*} [Fintype α]
    (P : Unit ⊕ α ⊕ (α × α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P (Sum.inl ()) then 1 else 0) +
        (Finset.univ.filter (fun t : α ↦ P (Sum.inr (Sum.inl t)))).card +
        ∑ s : α, (Finset.univ.filter (fun t : α ↦ P (Sum.inr (Sum.inr (s, t))))).card := by
  simp_rw [Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    add_assoc]

/-- Cardinality of a filtered `Option α` `Finset.univ` split between `none` and `some`. -/
theorem card_filter_option {α : Type*} [Fintype α]
    (P : Option α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P none then 1 else 0) +
        (Finset.univ.filter (fun t : α ↦ P (some t))).card := by
  simp_rw [Finset.card_filter]
  rw [Fintype.sum_option]

/-- Support size of `Projectivization.mk F v hv` in $\mathrm{PG}(3, F)$ as a four-term indicator
sum. -/
theorem supportSize_mk_fin4 {F : Type*} [Field F] [DecidableEq F] (v : Fin 4 → F)
    (hv : v ≠ 0) :
    supportSize (Projectivization.mk F v hv) =
      (if v 0 = 0 then 0 else 1) + (if v 1 = 0 then 0 else 1) +
        (if v 2 = 0 then 0 else 1) + (if v 3 = 0 then 0 else 1) := by
  rw [supportSize_def, show pointSupport (Projectivization.mk F v hv) =
      Finset.univ.filter (fun i : Fin 4 ↦ v i ≠ 0) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_pointSupport_mk_iff hv i,
    Finset.card_filter, Fin.sum_univ_four]
  simp [ite_not, add_assoc]

private lemma multisetSubspaceCount_discreteWYMultiset_eq_strata {F : Type*} [Field F] [Fintype F]
    (W : Projectivization.Subspace F (Fin 4 → F)) :
    multisetSubspaceCount (discreteWYMultiset F) W = by
      classical exact
        5 * (Fintype.card F - 1) ^ 3 * ((supportStratum 3 F 1).filter (· ∈ W)).card +
          4 * (Fintype.card F - 1) ^ 2 * ((supportStratum 3 F 2).filter (· ∈ W)).card +
          3 * ((supportStratum 3 F 4).filter (· ∈ W)).card := by
  classical
  rw [multisetSubspaceCount_def, discreteWYMultiset_def, Multiset.filter_add, Multiset.filter_add,
    Multiset.filter_nsmul, Multiset.filter_nsmul, Multiset.filter_nsmul, Multiset.card_add,
    Multiset.card_add, Multiset.card_nsmul, Multiset.card_nsmul, Multiset.card_nsmul,
    ← Finset.filter_val, ← Finset.filter_val, ← Finset.filter_val, Finset.card_val,
    Finset.card_val, Finset.card_val]

/-- Total multiplicity of `discreteWYMultiset F` inside a projective subspace $W$ computed via a
parametrizing equivalence `e : ι ≃ {Q : PG 3 F // Q ∈ W}`. -/
theorem multisetSubspaceCount_discreteWYMultiset_of_equiv {F ι : Type*} [Field F]
    [Fintype F] [Fintype ι] {W : Projectivization.Subspace F (Fin 4 → F)}
    (e : ι ≃ {Q : PG 3 F // Q ∈ W}) :
    multisetSubspaceCount (discreteWYMultiset F) W = by
      classical exact
        5 * (Fintype.card F - 1) ^ 3 *
            (Finset.univ.filter (fun x : ι ↦ supportSize (e x).1 = 1)).card +
          4 * (Fintype.card F - 1) ^ 2 *
            (Finset.univ.filter (fun x : ι ↦ supportSize (e x).1 = 2)).card +
          3 * (Finset.univ.filter (fun x : ι ↦ supportSize (e x).1 = 4)).card := by
  classical
  rw [multisetSubspaceCount_discreteWYMultiset_eq_strata]
  have hbij : ∀ j : ℕ, ((supportStratum 3 F j).filter (· ∈ W)).card =
      (Finset.univ.filter (fun x : ι ↦ supportSize (e x).1 = j)).card := fun j ↦
    Finset.card_bij (fun Q hQ ↦ e.symm ⟨Q, (Finset.mem_filter.mp hQ).2⟩)
      (fun Q hQ ↦ by
        simp only [Finset.mem_filter, mem_supportStratum_iff, Finset.mem_univ, true_and] at hQ ⊢
        simpa using hQ.1)
      (fun _ _ _ _ h ↦ by
        have := congr_arg e h
        simpa using congr_arg Subtype.val this)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(e x).1, Finset.mem_filter.mpr ⟨mem_supportStratum_iff.mpr hx, (e x).2⟩, ?_⟩
        simp)
  rw [hbij 1, hbij 2, hbij 4]

/-- Exact multiplicity of any point $Q \in \mathrm{PG}(3, F)$ in `discreteWYMultiset F` according
to its coordinate support size. -/
theorem count_discreteWYMultiset {F : Type*} [Field F] [Fintype F] [DecidableEq (PG 3 F)]
    (Q : PG 3 F) :
    (discreteWYMultiset F).count Q =
      if supportSize Q = 1 then 5 * (Fintype.card F - 1) ^ 3
      else if supportSize Q = 2 then 4 * (Fintype.card F - 1) ^ 2
      else if supportSize Q = 4 then 3
      else 0 := by
  rw [discreteWYMultiset_def, Multiset.count_add, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_nsmul, Multiset.count_nsmul,
    Multiset.count_eq_of_nodup (supportStratum 3 F 1).nodup,
    Multiset.count_eq_of_nodup (supportStratum 3 F 2).nodup,
    Multiset.count_eq_of_nodup (supportStratum 3 F 4).nodup]
  simp only [Finset.mem_val, mem_supportStratum_iff]
  have h1 := one_le_supportSize Q
  have h4 := supportSize_le Q
  rcases (by omega : supportSize Q = 1 ∨ supportSize Q = 2 ∨
    supportSize Q = 3 ∨ supportSize Q = 4) with hs | hs | hs | hs <;> simp [hs]

/-- Every standard fundamental point $P_i \in \mathrm{PG}(3, F)$ belongs to
`discreteWYMultiset F`. -/
theorem fundamentalPoint_mem_discreteWYMultiset {F : Type*} [Field F] [Fintype F]
    (i : Fin 4) :
    fundamentalPoint 3 F i ∈ discreteWYMultiset F := by
  classical
  rw [← Multiset.count_pos, count_discreteWYMultiset, supportSize_fundamentalPoint,
    ite_eq_left rfl]
  have hq := card_field_ge_two F
  exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

/-- For $s = 1$, $\beta_{P_0}(\mathcal{H}_q, 1) = 42(q - 1)^3$. -/
theorem betaCount_one_discreteWYMultiset (F : Type*) [Field F] [Fintype F] :
    betaCount (fundamentalPoint 3 F 0) (discreteWYMultiset F) 1 =
      42 * (Fintype.card F - 1) ^ 3 := by
  classical
  rw [betaCount_one, card_discreteWYMultiset, count_discreteWYMultiset,
    supportSize_fundamentalPoint, ite_eq_left rfl]
  exact (Nat.sub_mul 47 5 _).symm

/-- Point multiplicity sum $\sum_{Q \ne P_0} f(\mathrm{count}_{\mathcal{H}_q}(Q))$ evaluated across
the four support strata in $\mathrm{PG}(3, F)$. -/
theorem finsum_points_discreteWYMultiset {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] (f : ℕ → ℝ) :
    (∑ᶠ Q ∈ {Q : PG 3 F | Q ≠ fundamentalPoint 3 F 0},
        f ((discreteWYMultiset F).count Q)) =
      3 * f (5 * (Fintype.card F - 1) ^ 3) +
        6 * ((Fintype.card F - 1 : ℕ) : ℝ) * f (4 * (Fintype.card F - 1) ^ 2) +
        4 * (((Fintype.card F - 1) ^ 2 : ℕ) : ℝ) * f 0 +
        (((Fintype.card F - 1) ^ 3 : ℕ) : ℝ) * f 3 := by
  have _ : Finite (Fin 4 → F) := Module.finite_of_finite F
  have _ : Fintype (PG 3 F) := Fintype.ofFinite (PG 3 F)
  let P₀ := fundamentalPoint 3 F 0
  let S₁ := (supportStratum 3 F 1).erase P₀
  let S₂ := supportStratum 3 F 2
  let S₃ := supportStratum 3 F 3
  let S₄ := supportStratum 3 F 4
  have hfin : ({Q : PG 3 F | Q ≠ P₀} : Set (PG 3 F)).Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hunion : hfin.toFinset = (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    ext Q
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, S₁, S₂, S₃, S₄,
      Finset.mem_erase, mem_supportStratum_iff]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · have h1 := one_le_supportSize Q
      have h4 := supportSize_le Q
      rcases (by omega : supportSize Q = 1 ∨ supportSize Q = 2 ∨
        supportSize Q = 3 ∨ supportSize Q = 4) with hs | hs | hs | hs
      · exact Or.inl (Or.inl ⟨hne, hs⟩)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hs)
    · rintro ((⟨hne, _⟩ | hs) | (hs | hs))
      · exact hne
      · intro h; subst h; rw [supportSize_fundamentalPoint] at hs; omega
      · intro h; subst h; rw [supportSize_fundamentalPoint] at hs; omega
      · intro h; subst h; rw [supportSize_fundamentalPoint] at hs; omega
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun Q h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_erase, mem_supportStratum_iff] at h1 h2; omega
  have hd34 : Disjoint S₃ S₄ := Finset.disjoint_left.mpr fun Q h3 h4 ↦ by
    simp only [S₃, S₄, mem_supportStratum_iff] at h3 h4; omega
  have hd1234 : Disjoint (S₁ ∪ S₂) (S₃ ∪ S₄) := Finset.disjoint_left.mpr fun Q h12 h34 ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, S₄, Finset.mem_erase, mem_supportStratum_iff]
      at h12 h34
    rcases h12 with ⟨_, h⟩ | h <;> rcases h34 with h' | h' <;> omega
  rw [hunion, Finset.sum_union hd1234, Finset.sum_union hd12, Finset.sum_union hd34]
  have hs1 : (∑ Q ∈ S₁, f ((discreteWYMultiset F).count Q)) =
      3 * f (5 * (Fintype.card F - 1) ^ 3) := by
    have hc : ∀ Q ∈ S₁, f ((discreteWYMultiset F).count Q) = f (5 * (Fintype.card F - 1) ^ 3) :=
      fun Q hQ ↦ by
        rw [count_discreteWYMultiset,
          ite_eq_left (mem_supportStratum_iff.mp (Finset.erase_subset _ _ hQ))]
    have hP₀_mem : P₀ ∈ supportStratum 3 F 1 :=
      mem_supportStratum_iff.mpr (supportSize_fundamentalPoint 3 F 0)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hP₀_mem, card_supportStratum_three_one]
    norm_num
  have hs2 : (∑ Q ∈ S₂, f ((discreteWYMultiset F).count Q)) =
      6 * ((Fintype.card F - 1 : ℕ) : ℝ) * f (4 * (Fintype.card F - 1) ^ 2) := by
    have hc : ∀ Q ∈ S₂, f ((discreteWYMultiset F).count Q) = f (4 * (Fintype.card F - 1) ^ 2) :=
      fun Q hQ ↦ by rw [count_discreteWYMultiset, mem_supportStratum_iff.mp hQ]; simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_supportStratum_three_two]
    push_cast; ring
  have hs3 : (∑ Q ∈ S₃, f ((discreteWYMultiset F).count Q)) =
      4 * (((Fintype.card F - 1) ^ 2 : ℕ) : ℝ) * f 0 := by
    have hc : ∀ Q ∈ S₃, f ((discreteWYMultiset F).count Q) = f 0 := fun Q hQ ↦ by
      rw [count_discreteWYMultiset, mem_supportStratum_iff.mp hQ]; simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_supportStratum_three_three]
    push_cast; ring
  have hs4 : (∑ Q ∈ S₄, f ((discreteWYMultiset F).count Q)) =
      (((Fintype.card F - 1) ^ 3 : ℕ) : ℝ) * f 3 := by
    have hc : ∀ Q ∈ S₄, f ((discreteWYMultiset F).count Q) = f 3 := fun Q hQ ↦ by
      rw [count_discreteWYMultiset, mem_supportStratum_iff.mp hQ]; simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_supportStratum_three_four]
  rw [hs1, hs2, hs3, hs4]; ring

private lemma card_filter_linear_nz {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F) :
    (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + v * t = 0)).card =
      if v = 0 then (if u = 0 then Fintype.card F - 1 else 0)
      else if u = 0 then 0 else 1 := by
  by_cases hv : v = 0
  · subst hv
    by_cases hu : u = 0
    · simp [hu, card_filter_ne_one (0 : F)]
    · simp [hu]
  · rw [ite_eq_right hv]
    by_cases hu : u = 0
    · subst hu
      rw [ite_eq_left rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ⟨ht, hvt⟩
      simp [hv, ht] at hvt
    · have hr : -u / v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) hv
      rw [ite_eq_right hu, show Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + v * t = 0) = {-u / v} by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ ↦ mul_left_cancel₀ hv ?_, fun h ↦ ⟨h ▸ hr, ?_⟩⟩
        · rw [mul_div_cancel₀ _ hv]; exact eq_neg_of_add_eq_zero_right h
        · rw [h, mul_div_cancel₀ _ hv]; ring, Finset.card_singleton]

private lemma card_filter_linear_both_nz {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F) :
    (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + v * t ≠ 0)).card =
      if v = 0 then (if u = 0 then 0 else Fintype.card F - 1)
      else if u = 0 then Fintype.card F - 1 else Fintype.card F - 2 := by
  have hq := card_field_ge_two F
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + v * t = 0))
      (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + v * t ≠ 0)) :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦
      (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hunion : Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + v * t = 0) ∪
      Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + v * t ≠ 0) =
      Finset.univ.filter (fun t : F ↦ t ≠ 0) := by
    ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsum := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_filter_ne_one (0 : F),
    card_filter_linear_nz] at hsum
  by_cases hv : v = 0 <;> by_cases hu : u = 0 <;> simp [hv, hu] at hsum ⊢ <;> omega

/-! #### 3.1 Planes Avoiding $P_0$ -/

private def planeFromTail {F : Type*} [Field F] (b₀ b₁ b₂ : F) :
    Projectivization.Subspace F (Fin 4 → F) :=
  coordHyperplane ![1, b₀, b₁, b₂]

private lemma planeFromTail_mem_planes {F : Type*} [Field F] (b₀ b₁ b₂ : F) :
    Module.finrank F (planeFromTail b₀ b₁ b₂).submodule = 3 ∧
      fundamentalPoint 3 F 0 ∉ planeFromTail b₀ b₁ b₂ := by
  have hne : (![1, b₀, b₁, b₂] : Fin 4 → F) ≠ 0 := fun h0 ↦
    one_ne_zero (α := F) (by simpa using congr_fun h0 0)
  have hH : IsHyperplane (planeFromTail b₀ b₁ b₂) := isHyperplane_coordHyperplane_iff.mpr hne
  rw [isHyperplane_iff, Module.finrank_fin_fun] at hH
  refine ⟨by omega, ?_⟩
  rw [planeFromTail, fundamentalPoint_mem_coordHyperplane_iff]
  exact one_ne_zero

private noncomputable def planesAvoidingEquiv (F : Type*) [Field F] :
    (F × F × F) ≃
      {W : Projectivization.Subspace F (Fin 4 → F) //
        Module.finrank F W.submodule = 3 ∧ fundamentalPoint 3 F 0 ∉ W} := by
  refine Equiv.ofBijective
    (fun b ↦ ⟨planeFromTail b.1 b.2.1 b.2.2, planeFromTail_mem_planes b.1 b.2.1 b.2.2⟩)
    ⟨fun b₁ b₂ h ↦ ?_, fun ⟨H, hdim, hP₀⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := coordHyperplane_eq_coordHyperplane_iff.mp (congr_arg Subtype.val h)
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
    have h2 := congr_fun hc 2; have h3 := congr_fun hc 3
    have hc1 : (c : F) = 1 := by
      change (c : F) * 1 = 1 at h0; simpa using h0
    have hb0 : b₁.1 = b₂.1 := by
      change (c : F) * b₁.1 = b₂.1 at h1; rwa [hc1, one_mul] at h1
    have hb1 : b₁.2.1 = b₂.2.1 := by
      change (c : F) * b₁.2.1 = b₂.2.1 at h2; rwa [hc1, one_mul] at h2
    have hb2 : b₁.2.2 = b₂.2.2 := by
      change (c : F) * b₁.2.2 = b₂.2.2 at h3; rwa [hc1, one_mul] at h3
    exact Prod.ext hb0 (Prod.ext hb1 hb2)
  · have hH : IsHyperplane H := by rw [isHyperplane_iff, Module.finrank_fin_fun]; omega
    obtain ⟨a, _, rfl⟩ := exists_coordHyperplane_of_isHyperplane hH
    have ha0 : a 0 ≠ 0 := (fundamentalPoint_mem_coordHyperplane_iff 0).not.mp hP₀
    refine ⟨((a 0)⁻¹ * a 1, (a 0)⁻¹ * a 2, (a 0)⁻¹ * a 3), Subtype.ext ?_⟩
    refine coordHyperplane_eq_coordHyperplane_iff.mpr ⟨Units.mk0 (a 0) ha0, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [Units.smul_def, ← mul_assoc, mul_inv_cancel₀ ha0]

private def planeChartVec {F : Type*} [Field F] (b₀ b₁ b₂ : F) :
    Unit ⊕ F ⊕ (F × F) → (Fin 4 → F)
  | Sum.inl () => ![-b₂, 0, 0, 1]
  | Sum.inr (Sum.inl t) => ![-(b₁ + b₂ * t), 0, 1, t]
  | Sum.inr (Sum.inr (s, t)) => ![-(b₀ + b₁ * s + b₂ * t), 1, s, t]

private lemma planeChartVec_ne_zero {F : Type*} [Field F] (b₀ b₁ b₂ : F)
    (x : Unit ⊕ F ⊕ (F × F)) : planeChartVec b₀ b₁ b₂ x ≠ 0 := by
  rcases x with ⟨⟩ | t | ⟨s, t⟩
  · exact fun h ↦ one_ne_zero (α := F) (by simpa [planeChartVec] using congr_fun h 3)
  · exact fun h ↦ one_ne_zero (α := F) (by simpa [planeChartVec] using congr_fun h 2)
  · exact fun h ↦ one_ne_zero (α := F) (by simpa [planeChartVec] using congr_fun h 1)

private noncomputable def planeChartEquiv {F : Type*} [Field F] (b₀ b₁ b₂ : F) :
    (Unit ⊕ F ⊕ (F × F)) ≃ {Q : PG 3 F // Q ∈ planeFromTail b₀ b₁ b₂} := by
  let fwd : (Unit ⊕ F ⊕ (F × F)) → {Q : PG 3 F // Q ∈ planeFromTail b₀ b₁ b₂} := fun x ↦
    ⟨Projectivization.mk F (planeChartVec b₀ b₁ b₂ x) (planeChartVec_ne_zero b₀ b₁ b₂ x), by
      rw [planeFromTail, mem_coordHyperplane_mk_iff, Fin.sum_univ_four]
      rcases x with ⟨⟩ | t | ⟨s, t⟩
      · simp [planeChartVec]
      · simp [planeChartVec]
      · simp [planeChartVec]; ring⟩
  refine Equiv.ofBijective fwd ⟨fun x₁ x₂ h ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp (congr_arg Subtype.val h)
    have h1 := congr_fun hc 1; have h2 := congr_fun hc 2; have h3 := congr_fun hc 3
    rcases x₁ with ⟨⟩ | t₁ | ⟨s₁, t₁⟩ <;> rcases x₂ with ⟨⟩ | t₂ | ⟨s₂, t₂⟩
    · rfl
    · simp [planeChartVec] at h2; simp [planeChartVec, h2] at h3
    · simp [planeChartVec] at h1; simp [planeChartVec, h1] at h3
    · simp [planeChartVec] at h2
    · have hc1 : c = 1 := by simpa [planeChartVec] using h2
      have ht : t₂ = t₁ := by simpa [planeChartVec, hc1] using h3
      rw [ht]
    · simp [planeChartVec] at h1; simp [planeChartVec, h1] at h2
    · simp [planeChartVec] at h1
    · simp [planeChartVec] at h1
    · have hc1 : c = 1 := by simpa [planeChartVec] using h1
      have hs : s₂ = s₁ := by simpa [planeChartVec, hc1] using h2
      have ht : t₂ = t₁ := by simpa [planeChartVec, hc1] using h3
      rw [hs, ht]
  · rw [planeFromTail, mem_coordHyperplane_iff, Fin.sum_univ_four] at hQ
    have h0_eq : Q.rep 0 = -(b₀ * Q.rep 1 + b₁ * Q.rep 2 + b₂ * Q.rep 3) := by
      have hQ' : Q.rep 0 + (b₀ * Q.rep 1 + b₁ * Q.rep 2 + b₂ * Q.rep 3) = 0 := by
        simpa [add_assoc] using hQ
      exact eq_neg_of_add_eq_zero_left hQ'
    by_cases hq1 : Q.rep 1 ≠ 0
    · refine ⟨Sum.inr (Sum.inr ((Q.rep 1)⁻¹ * Q.rep 2, (Q.rep 1)⁻¹ * Q.rep 3)), Subtype.ext ?_⟩
      change Projectivization.mk F _ _ = Q
      conv_rhs => rw [← Q.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(Q.rep 1)⁻¹, funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, planeChartVec,
          Matrix.cons_val_zero, h0_eq]
        calc (Q.rep 1)⁻¹ * -(b₀ * Q.rep 1 + b₁ * Q.rep 2 + b₂ * Q.rep 3)
            = -(b₀ * ((Q.rep 1)⁻¹ * Q.rep 1) + b₁ * ((Q.rep 1)⁻¹ * Q.rep 2) +
                b₂ * ((Q.rep 1)⁻¹ * Q.rep 3)) := by ring
          _ = -(b₀ + b₁ * ((Q.rep 1)⁻¹ * Q.rep 2) + b₂ * ((Q.rep 1)⁻¹ * Q.rep 3)) := by
              rw [inv_mul_cancel₀ hq1, mul_one]
      · simp [planeChartVec, inv_mul_cancel₀ hq1]
      · simp [planeChartVec]
      · simp [planeChartVec]
    · push Not at hq1
      by_cases hq2 : Q.rep 2 ≠ 0
      · refine ⟨Sum.inr (Sum.inl ((Q.rep 2)⁻¹ * Q.rep 3)), Subtype.ext ?_⟩
        change Projectivization.mk F _ _ = Q
        conv_rhs => rw [← Q.mk_rep]
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨(Q.rep 2)⁻¹, funext fun i ↦ ?_⟩
        fin_cases i
        · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, planeChartVec,
            Matrix.cons_val_zero, h0_eq, hq1, mul_zero, zero_add]
          calc (Q.rep 2)⁻¹ * -(b₁ * Q.rep 2 + b₂ * Q.rep 3)
              = -(b₁ * ((Q.rep 2)⁻¹ * Q.rep 2) + b₂ * ((Q.rep 2)⁻¹ * Q.rep 3)) := by ring
            _ = -(b₁ + b₂ * ((Q.rep 2)⁻¹ * Q.rep 3)) := by rw [inv_mul_cancel₀ hq2, mul_one]
        · simp [planeChartVec, hq1]
        · simp [planeChartVec, inv_mul_cancel₀ hq2]
        · simp [planeChartVec]
      · push Not at hq2
        have hq3 : Q.rep 3 ≠ 0 := fun hq3 ↦ Q.rep_ne_zero <| funext fun i ↦ by
          fin_cases i <;> simp [h0_eq, hq1, hq2, hq3]
        refine ⟨Sum.inl (), Subtype.ext ?_⟩
        change Projectivization.mk F _ _ = Q
        conv_rhs => rw [← Q.mk_rep]
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨(Q.rep 3)⁻¹, funext fun i ↦ ?_⟩
        fin_cases i
        · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, planeChartVec,
            Matrix.cons_val_zero, h0_eq, hq1, hq2, mul_zero, zero_add]
          rw [mul_neg, ← mul_assoc, mul_comm _ b₂, mul_assoc, inv_mul_cancel₀ hq3, mul_one]
        · simp [planeChartVec, hq1]
        · simp [planeChartVec, hq2]
        · simp [planeChartVec, inv_mul_cancel₀ hq3]

private lemma supportSize_planeChart_inl {F : Type*} [Field F] [DecidableEq F] (b₀ b₁ b₂ : F) :
    supportSize (planeChartEquiv b₀ b₁ b₂ (Sum.inl ())).1 =
      (if b₂ = 0 then 0 else 1) + 1 := by
  have h : (planeChartEquiv b₀ b₁ b₂ (Sum.inl ())).1 =
      Projectivization.mk F (planeChartVec b₀ b₁ b₂ (Sum.inl ()))
        (planeChartVec_ne_zero b₀ b₁ b₂ (Sum.inl ())) := rfl
  rw [h, supportSize_mk_fin4]
  change (if -b₂ = 0 then 0 else 1) + (if (0 : F) = 0 then 0 else 1) +
    (if (0 : F) = 0 then 0 else 1) + (if (1 : F) = 0 then 0 else 1) = _
  simp only [neg_eq_zero, one_ne_zero, ite_true, ite_false, add_zero]

private lemma supportSize_planeChart_inl_t {F : Type*} [Field F] [DecidableEq F] (b₀ b₁ b₂ t : F) :
    supportSize (planeChartEquiv b₀ b₁ b₂ (Sum.inr (Sum.inl t))).1 =
      (if b₁ + b₂ * t = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) := by
  have h : (planeChartEquiv b₀ b₁ b₂ (Sum.inr (Sum.inl t))).1 =
      Projectivization.mk F (planeChartVec b₀ b₁ b₂ (Sum.inr (Sum.inl t)))
        (planeChartVec_ne_zero b₀ b₁ b₂ (Sum.inr (Sum.inl t))) := rfl
  rw [h, supportSize_mk_fin4]
  change (if -(b₁ + b₂ * t) = 0 then 0 else 1) + (if (0 : F) = 0 then 0 else 1) +
    (if (1 : F) = 0 then 0 else 1) + (if t = 0 then 0 else 1) = _
  simp only [neg_eq_zero, one_ne_zero, ite_true, ite_false, add_zero]

private lemma supportSize_planeChart_inr_st {F : Type*} [Field F] [DecidableEq F]
    (b₀ b₁ b₂ s t : F) :
    supportSize (planeChartEquiv b₀ b₁ b₂ (Sum.inr (Sum.inr (s, t)))).1 =
      (if b₀ + b₁ * s + b₂ * t = 0 then 0 else 1) + 1 +
        (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) := by
  have h : (planeChartEquiv b₀ b₁ b₂ (Sum.inr (Sum.inr (s, t)))).1 =
      Projectivization.mk F (planeChartVec b₀ b₁ b₂ (Sum.inr (Sum.inr (s, t))))
        (planeChartVec_ne_zero b₀ b₁ b₂ (Sum.inr (Sum.inr (s, t)))) := rfl
  rw [h, supportSize_mk_fin4]
  change (if -(b₀ + b₁ * s + b₂ * t) = 0 then 0 else 1) + (if (1 : F) = 0 then 0 else 1) +
    (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) = _
  simp only [neg_eq_zero, one_ne_zero, ite_false]

private lemma card_planeChart_wt1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b₀ b₁ b₂ : F) :
    (Finset.univ.filter (fun x : Unit ⊕ F ⊕ (F × F) ↦
      supportSize (planeChartEquiv b₀ b₁ b₂ x).1 = 1)).card =
      (if b₂ = 0 then 1 else 0) + (if b₁ = 0 then 1 else 0) + (if b₀ = 0 then 1 else 0) := by
  classical
  rw [card_filter_planeChart]
  simp only [supportSize_planeChart_inl, supportSize_planeChart_inl_t,
    supportSize_planeChart_inr_st]
  have ha : (if (if b₂ = 0 then 0 else 1) + 1 = 1 then 1 else 0) =
      if b₂ = 0 then 1 else 0 := by
    by_cases hb2 : b₂ = 0 <;> simp [hb2]
  have hb : (Finset.univ.filter (fun t : F ↦
      (if b₁ + b₂ * t = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 1)).card =
      if b₁ = 0 then 1 else 0 := by
    have heq : Finset.univ.filter (fun t : F ↦
        (if b₁ + b₂ * t = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 1) =
        if b₁ = 0 then {0} else ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hb1 : b₁ = 0 <;> by_cases ht : t = 0
      · simp [hb1, ht]
      · simp [hb1, ht]
      · subst ht; simp [hb1]
      · simp [hb1, ht]
    rw [heq]; by_cases hb1 : b₁ = 0 <;> simp [hb1]
  have hc : (∑ s : F, (Finset.univ.filter (fun t : F ↦
      (if b₀ + b₁ * s + b₂ * t = 0 then 0 else 1) + 1 +
        (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 1)).card) =
      if b₀ = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single (0 : F)]
    · have heq : Finset.univ.filter (fun t : F ↦
          (if b₀ + b₁ * 0 + b₂ * t = 0 then 0 else 1) + 1 +
            (if (0 : F) = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 1) =
          if b₀ = 0 then {0} else ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_zero, add_zero, ite_true]
        by_cases hb0 : b₀ = 0 <;> by_cases ht : t = 0
        · simp [hb0, ht]
        · simp [hb0, ht]
        · subst ht; simp [hb0]
        · simp [hb0, ht]
      rw [heq]; by_cases hb0 : b₀ = 0 <;> simp [hb0]
    · intro s _ hs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      by_cases hc : b₀ + b₁ * s + b₂ * t = 0 <;> by_cases ht : t = 0 <;> simp [hs, hc, ht]
    · simp
  rw [ha, hb, hc]

private lemma card_planeChart_wt2_s0 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b₀ b₁ b₂ : F) :
    (Finset.univ.filter (fun t : F ↦
      supportSize (planeChartEquiv b₀ b₁ b₂ (Sum.inr (Sum.inl t))).1 = 2)).card =
      (if b₂ = 0 then (if b₁ = 0 then Fintype.card F - 1 else 1) else
        if b₁ = 0 then 0 else 2) := by
  simp only [supportSize_planeChart_inl_t]
  have h1 : (Finset.univ.filter (fun t : F ↦
      (if b₁ + b₂ * t = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 2)) =
      (if b₁ ≠ 0 then {0} else ∅) ∪
        Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ b₁ + b₂ * t = 0) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases ht : t = 0
    · subst ht; by_cases hb1 : b₁ = 0 <;> simp [hb1]
    · by_cases hb1 : b₁ = 0 <;> by_cases hlin : b₁ + b₂ * t = 0 <;> simp [ht, hb1, hlin]
  have hdisj : Disjoint (if b₁ ≠ 0 then ({0} : Finset F) else ∅)
      (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ b₁ + b₂ * t = 0)) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      have ht_ne := (Finset.mem_filter.mp ht2).2.1
      by_cases hb1 : b₁ = 0
      · simp only [ne_eq, hb1, not_true_eq_false, ite_false, Finset.notMem_empty] at ht1
      · simp only [ne_eq, hb1, not_false_eq_true, ite_true, Finset.mem_singleton] at ht1
        exact ht_ne ht1
  rw [h1, Finset.card_union_of_disjoint hdisj, card_filter_linear_nz]
  by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0 <;> simp [hb1, hb2]

private lemma card_planeChart_wt2_snz {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b₀ b₁ b₂ : F) :
    (∑ s : F, (Finset.univ.filter (fun t : F ↦
      supportSize (planeChartEquiv b₀ b₁ b₂ (Sum.inr (Sum.inr (s, t)))).1 = 2)).card) =
      (if b₂ = 0 then (if b₀ = 0 then Fintype.card F - 1 else 1) else
        if b₀ = 0 then 0 else 2) +
      (if b₁ = 0 then (if b₀ = 0 then Fintype.card F - 1 else 0) else
        if b₀ = 0 then 0 else 1) := by
  simp only [supportSize_planeChart_inr_st]
  have h0 : (Finset.univ.filter (fun t : F ↦
      (if b₀ + b₁ * 0 + b₂ * t = 0 then 0 else 1) + 1 +
        (if (0 : F) = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 2)).card =
      if b₂ = 0 then (if b₀ = 0 then Fintype.card F - 1 else 1) else
        if b₀ = 0 then 0 else 2 := by
    have hset : (Finset.univ.filter (fun t : F ↦
        (if b₀ + b₁ * 0 + b₂ * t = 0 then 0 else 1) + 1 +
          (if (0 : F) = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 2)) =
        (if b₀ ≠ 0 then {0} else ∅) ∪
          Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ b₀ + b₂ * t = 0) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mul_zero,
        add_zero, ite_true]
      by_cases ht : t = 0
      · subst ht; by_cases hb0 : b₀ = 0 <;> simp [hb0]
      · by_cases hb0 : b₀ = 0 <;> by_cases hlin : b₀ + b₂ * t = 0 <;> simp [ht, hb0, hlin]
    have hdisj : Disjoint (if b₀ ≠ 0 then ({0} : Finset F) else ∅)
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ b₀ + b₂ * t = 0)) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        have ht_ne := (Finset.mem_filter.mp ht2).2.1
        by_cases hb0 : b₀ = 0
        · simp only [ne_eq, hb0, not_true_eq_false, ite_false, Finset.notMem_empty] at ht1
        · simp only [ne_eq, hb0, not_false_eq_true, ite_true, Finset.mem_singleton] at ht1
          exact ht_ne ht1
    rw [hset, Finset.card_union_of_disjoint hdisj, card_filter_linear_nz]
    by_cases hb0 : b₀ = 0 <;> by_cases hb2 : b₂ = 0 <;> simp [hb0, hb2]
  have hs_nz : (∑ s ∈ Finset.univ.filter (· ≠ (0 : F)), (Finset.univ.filter (fun t : F ↦
      (if b₀ + b₁ * s + b₂ * t = 0 then 0 else 1) + 1 +
        (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 2)).card) =
      if b₁ = 0 then (if b₀ = 0 then Fintype.card F - 1 else 0) else
        if b₀ = 0 then 0 else 1 := by
    have hterm : ∀ s ∈ Finset.univ.filter (· ≠ (0 : F)), (Finset.univ.filter (fun t : F ↦
        (if b₀ + b₁ * s + b₂ * t = 0 then 0 else 1) + 1 +
          (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 2)).card =
        if b₀ + b₁ * s = 0 then 1 else 0 := fun s hs ↦ by
      have hs_ne : s ≠ 0 := (Finset.mem_filter.mp hs).2
      have hset : Finset.univ.filter (fun t : F ↦
          (if b₀ + b₁ * s + b₂ * t = 0 then 0 else 1) + 1 +
            (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 2) =
          if b₀ + b₁ * s = 0 then {0} else ∅ := by
        ext t; simp only [hs_ne, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : t = 0
        · subst ht; by_cases hc : b₀ + b₁ * s = 0 <;> simp [hc]
        · by_cases hc : b₀ + b₁ * s = 0 <;> by_cases hlin : b₀ + b₁ * s + b₂ * t = 0 <;>
            simp [ht, hc, hlin]
      rw [hset]; by_cases hc : b₀ + b₁ * s = 0 <;> simp [hc]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      show (Finset.univ.filter (· ≠ (0 : F))).filter (fun s : F ↦ b₀ + b₁ * s = 0) =
        Finset.univ.filter (fun s : F ↦ s ≠ 0 ∧ b₀ + b₁ * s = 0) by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and],
      card_filter_linear_nz]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
    show (Finset.univ : Finset F).erase 0 = Finset.univ.filter (· ≠ (0 : F)) by
      ext s; simp [and_comm],
    h0, hs_nz]

private lemma card_planeChart_wt4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b₀ b₁ b₂ : F) :
    (Finset.univ.filter (fun x : Unit ⊕ F ⊕ (F × F) ↦
      supportSize (planeChartEquiv b₀ b₁ b₂ x).1 = 4)).card =
      if b₀ = 0 then
        if b₁ = 0 then
          if b₂ = 0 then 0 else (Fintype.card F - 1) ^ 2
        else if b₂ = 0 then (Fintype.card F - 1) ^ 2
        else (Fintype.card F - 1) * (Fintype.card F - 2)
      else if b₁ = 0 then
        if b₂ = 0 then (Fintype.card F - 1) ^ 2 else (Fintype.card F - 1) * (Fintype.card F - 2)
      else if b₂ = 0 then (Fintype.card F - 1) * (Fintype.card F - 2)
      else (Fintype.card F - 1) * (Fintype.card F - 2) + 1 := by
  classical
  have hq := card_field_ge_two F
  rw [card_filter_planeChart]
  simp only [supportSize_planeChart_inl, supportSize_planeChart_inl_t,
    supportSize_planeChart_inr_st]
  have ha : (if (if b₂ = 0 then 0 else 1) + 1 = 4 then 1 else 0) = 0 := by
    by_cases hb2 : b₂ = 0 <;> simp [hb2]
  have hb : (Finset.univ.filter (fun t : F ↦
      (if b₁ + b₂ * t = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 4)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _; split_ifs <;> omega
  have h0 : (Finset.univ.filter (fun t : F ↦
      (if b₀ + b₁ * 0 + b₂ * t = 0 then 0 else 1) + 1 +
        (if (0 : F) = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 4)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _; simp only [ite_true]; split_ifs <;> omega
  have hs_nz : (∑ s ∈ Finset.univ.filter (· ≠ (0 : F)), (Finset.univ.filter (fun t : F ↦
      (if b₀ + b₁ * s + b₂ * t = 0 then 0 else 1) + 1 +
        (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 4)).card) =
      ∑ s ∈ Finset.univ.filter (· ≠ (0 : F)),
        (if b₂ = 0 then (if b₀ + b₁ * s = 0 then 0 else Fintype.card F - 1)
         else if b₀ + b₁ * s = 0 then Fintype.card F - 1 else Fintype.card F - 2) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_ne : s ≠ 0 := (Finset.mem_filter.mp hs).2
    rw [show Finset.univ.filter (fun t : F ↦
        (if b₀ + b₁ * s + b₂ * t = 0 then 0 else 1) + 1 +
          (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) = 4) =
        Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ (b₀ + b₁ * s) + b₂ * t ≠ 0) by
          ext t; simp only [hs_ne, ite_false, Finset.mem_filter, Finset.mem_univ, true_and,
            add_assoc]
          split_ifs <;> simp_all,
      card_filter_linear_both_nz]
  rw [ha, hb, add_zero, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
    show (Finset.univ : Finset F).erase 0 = Finset.univ.filter (· ≠ (0 : F)) by
      ext s; simp [and_comm],
    h0, zero_add, hs_nz]
  by_cases hb2 : b₂ = 0
  · subst hb2; simp only [ite_true]
    have hsplit : (∑ s ∈ Finset.univ.filter (· ≠ (0 : F)),
        if b₀ + b₁ * s = 0 then 0 else Fintype.card F - 1) =
        (Finset.univ.filter (fun s : F ↦ s ≠ 0 ∧ b₀ + b₁ * s ≠ 0)).card *
          (Fintype.card F - 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
      congr 2; ext s; simp [Finset.mem_filter]
    rw [hsplit, card_filter_linear_both_nz]
    by_cases hb0 : b₀ = 0 <;> by_cases hb1 : b₁ = 0 <;> simp [hb0, hb1, sq, mul_comm]
  · simp only [hb2, ite_false]
    let Z := Finset.univ.filter (fun s : F ↦ s ≠ 0 ∧ b₀ + b₁ * s = 0)
    let N := Finset.univ.filter (fun s : F ↦ s ≠ 0 ∧ b₀ + b₁ * s ≠ 0)
    have hsplit : (∑ s ∈ Finset.univ.filter (· ≠ (0 : F)),
        if b₀ + b₁ * s = 0 then Fintype.card F - 1 else Fintype.card F - 2) =
        Z.card * (Fintype.card F - 1) + N.card * (Fintype.card F - 2) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      refine congrArg₂ (· * (Fintype.card F - 1) + · * (Fintype.card F - 2))
        (congr_arg Finset.card (by ext s; simp [Z, Finset.mem_filter]))
        (congr_arg Finset.card (by ext s; simp [N, Finset.mem_filter]))
    rw [hsplit, card_filter_linear_nz, card_filter_linear_both_nz]
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 2 := ⟨Fintype.card F - 2, by omega⟩
    have hqm1 : Fintype.card F - 1 = k + 1 := by omega
    have hqm2 : Fintype.card F - 2 = k := by omega
    by_cases hb0 : b₀ = 0 <;> by_cases hb1 : b₁ = 0
    · simp [hb0, hb1, sq]
    · simp [hb0, hb1, hqm2, mul_comm]
    · simp [hb0, hb1]
    · simp only [hb0, hb1, ite_false, Nat.one_mul, hqm1, hqm2]; ring

private lemma card_planeChart_wt2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b₀ b₁ b₂ : F) :
    (Finset.univ.filter (fun x : Unit ⊕ F ⊕ (F × F) ↦
      supportSize (planeChartEquiv b₀ b₁ b₂ x).1 = 2)).card =
      (if b₂ = 0 then 0 else 1) +
        (if b₂ = 0 then (if b₁ = 0 then Fintype.card F - 1 else 1) else
          if b₁ = 0 then 0 else 2) +
        (if b₂ = 0 then (if b₀ = 0 then Fintype.card F - 1 else 1) else
          if b₀ = 0 then 0 else 2) +
        (if b₁ = 0 then (if b₀ = 0 then Fintype.card F - 1 else 0) else
          if b₀ = 0 then 0 else 1) := by
  classical
  rw [card_filter_planeChart]
  have ha : (if supportSize (planeChartEquiv b₀ b₁ b₂ (Sum.inl ())).1 = 2 then 1 else 0) =
      if b₂ = 0 then 0 else 1 := by
    rw [supportSize_planeChart_inl]; by_cases hb2 : b₂ = 0 <;> simp [hb2]
  rw [ha, card_planeChart_wt2_s0, card_planeChart_wt2_snz]
  ring

private lemma multisetSubspaceCount_planeFromTail_cases {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (b₀ b₁ b₂ : F) :
    multisetSubspaceCount (discreteWYMultiset F) (planeFromTail b₀ b₁ b₂) =
      let q := Fintype.card F
      let w₁ := 5 * (q - 1) ^ 3
      let w₂ := 4 * (q - 1) ^ 2
      if b₀ = 0 then
        if b₁ = 0 then
          if b₂ = 0 then 3 * w₁ + 3 * (q - 1) * w₂
          else 2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3
        else if b₂ = 0 then 2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3
        else w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3
      else if b₁ = 0 then
        if b₂ = 0 then 2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3
        else w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3
      else if b₂ = 0 then w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3
      else 6 * w₂ + ((q - 1) * (q - 2) + 1) * 3 := by
  have hq := card_field_ge_two F
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 2 := ⟨Fintype.card F - 2, by omega⟩
  have hqm1 : k + 2 - 1 = k + 1 := rfl
  have hqm2 : k + 2 - 2 = k := rfl
  rw [multisetSubspaceCount_discreteWYMultiset_of_equiv (planeChartEquiv b₀ b₁ b₂),
    card_planeChart_wt1, card_planeChart_wt2, card_planeChart_wt4]
  dsimp only
  by_cases hb0 : b₀ = 0 <;> by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0 <;>
    simp only [hb0, hb1, hb2, ite_true, ite_false] <;>
    rw [hk] <;> simp only [hqm1, hqm2] <;> ring

/-- Plane multiplicity sum $\sum_{H \not\ni P_0} f(c_H)$ for `discreteWYMultiset F` over all $q^3$
projective planes avoiding $P_0$ in $\mathrm{PG}(3, F)$. -/
theorem finsum_planes_discreteWYMultiset {F : Type*} [Field F] [Fintype F] (f : ℕ → ℝ) :
    (∑ᶠ H ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 3 ∧ fundamentalPoint 3 F 0 ∉ W},
        f (multisetSubspaceCount (discreteWYMultiset F) H)) =
      let q := Fintype.card F
      let w₁ := 5 * (q - 1) ^ 3
      let w₂ := 4 * (q - 1) ^ 2
      f (3 * w₁ + 3 * (q - 1) * w₂) +
        3 * ((q - 1 : ℕ) : ℝ) * f (2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3) +
        3 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3) +
        (((q - 1) ^ 3 : ℕ) : ℝ) * f (6 * w₂ + ((q - 1) * (q - 2) + 1) * 3) := by
  classical
  have _ : Finite (Fin 4 → F) := Module.finite_of_finite F
  have _ : Finite (Projectivization.Subspace F (Fin 4 → F)) :=
    Finite.of_injective
      (fun W : Projectivization.Subspace F (Fin 4 → F) ↦ (W.submodule : Set (Fin 4 → F)))
      (SetLike.coe_injective.comp Projectivization.Subspace.submodule.injective)
  have hfin : ({W : Projectivization.Subspace F (Fin 4 → F) |
      Module.finrank F W.submodule = 3 ∧ fundamentalPoint 3 F 0 ∉ W} : Set _).Finite :=
    Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hbij : (∑ H ∈ hfin.toFinset, f (multisetSubspaceCount (discreteWYMultiset F) H)) =
      ∑ b : F × F × F, f (multisetSubspaceCount (discreteWYMultiset F)
        (planeFromTail b.1 b.2.1 b.2.2)) := by
    refine Finset.sum_bij (fun H hH ↦ (planesAvoidingEquiv F).symm ⟨H, hfin.mem_toFinset.mp hH⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun H₁ hH₁ H₂ hH₂ h ↦ by
        have h1 := congr_arg (planesAvoidingEquiv F) h
        rw [(planesAvoidingEquiv F).apply_symm_apply,
          (planesAvoidingEquiv F).apply_symm_apply] at h1
        exact congr_arg Subtype.val h1)
      (fun b _ ↦ ⟨planeFromTail b.1 b.2.1 b.2.2,
        hfin.mem_toFinset.mpr (planeFromTail_mem_planes b.1 b.2.1 b.2.2),
        (planesAvoidingEquiv F).symm_apply_apply b⟩)
      (fun H hH ↦ by
        have happ := congr_arg Subtype.val ((planesAvoidingEquiv F).apply_symm_apply
          ⟨H, hfin.mem_toFinset.mp hH⟩)
        exact congr_arg (fun W ↦ f (multisetSubspaceCount (discreteWYMultiset F) W)) happ.symm)
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  let q := Fintype.card F
  let w₁ := 5 * (q - 1) ^ 3
  let w₂ := 4 * (q - 1) ^ 2
  let a₀ := f (3 * w₁ + 3 * (q - 1) * w₂)
  let a₁ := f (2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3)
  let a₂ := f (w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3)
  let a₃ := f (6 * w₂ + ((q - 1) * (q - 2) + 1) * 3)
  have hsplit : ∀ g : F → ℝ, (∑ x : F, g x) = g 0 + ∑ x ∈ Finset.univ.filter (· ≠ (0 : F)), g x :=
    fun g ↦ sum_univ_eq_add_ne 0 g
  have hU_card : (Finset.univ.filter (· ≠ (0 : F))).card = q - 1 := card_filter_ne_one 0
  have hinner : ∀ (u v : F),
      (∑ b₂ : F, f (multisetSubspaceCount (discreteWYMultiset F) (planeFromTail u v b₂))) =
        if u = 0 then
          if v = 0 then a₀ + ((q - 1 : ℕ) : ℝ) * a₁
          else a₁ + ((q - 1 : ℕ) : ℝ) * a₂
        else if v = 0 then a₁ + ((q - 1 : ℕ) : ℝ) * a₂
        else a₂ + ((q - 1 : ℕ) : ℝ) * a₃ := fun u v ↦ by
    simp_rw [multisetSubspaceCount_planeFromTail_cases]
    rw [hsplit]
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
      simp only [hu, hv, ite_true, ite_false]
    · have hnz : ∀ b₂ ∈ Finset.univ.filter (· ≠ (0 : F)),
          f (if b₂ = 0 then 3 * w₁ + 3 * (q - 1) * w₂ else 2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3) =
            a₁ := fun b₂ hb₂ ↦ by simp [(Finset.mem_filter.mp hb₂).2, a₁, q, w₁, w₂]
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hU_card]
    · have hnz : ∀ b₂ ∈ Finset.univ.filter (· ≠ (0 : F)),
          f (if b₂ = 0 then 2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3
             else w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3) = a₂ :=
        fun b₂ hb₂ ↦ by simp [(Finset.mem_filter.mp hb₂).2, a₂, q, w₁, w₂]
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hU_card]
    · have hnz : ∀ b₂ ∈ Finset.univ.filter (· ≠ (0 : F)),
          f (if b₂ = 0 then 2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3
             else w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3) = a₂ :=
        fun b₂ hb₂ ↦ by simp [(Finset.mem_filter.mp hb₂).2, a₂, q, w₁, w₂]
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hU_card]
    · have hnz : ∀ b₂ ∈ Finset.univ.filter (· ≠ (0 : F)),
          f (if b₂ = 0 then w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3
             else 6 * w₂ + ((q - 1) * (q - 2) + 1) * 3) = a₃ :=
        fun b₂ hb₂ ↦ by simp [(Finset.mem_filter.mp hb₂).2, a₃, q, w₂]
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hU_card]
  simp_rw [hinner]
  have hmid : ∀ u : F, (∑ v : F, if u = 0 then
      if v = 0 then a₀ + ((q - 1 : ℕ) : ℝ) * a₁ else a₁ + ((q - 1 : ℕ) : ℝ) * a₂
    else if v = 0 then a₁ + ((q - 1 : ℕ) : ℝ) * a₂ else a₂ + ((q - 1 : ℕ) : ℝ) * a₃) =
      if u = 0 then a₀ + 2 * ((q - 1 : ℕ) : ℝ) * a₁ + (((q - 1) ^ 2 : ℕ) : ℝ) * a₂
      else a₁ + 2 * ((q - 1 : ℕ) : ℝ) * a₂ + (((q - 1) ^ 2 : ℕ) : ℝ) * a₃ := fun u ↦ by
    rw [hsplit]
    by_cases hu : u = 0 <;> simp only [hu, ite_true, ite_false]
    · have hnz : ∀ v ∈ Finset.univ.filter (· ≠ (0 : F)),
          (if v = 0 then a₀ + ((q - 1 : ℕ) : ℝ) * a₁ else a₁ + ((q - 1 : ℕ) : ℝ) * a₂) =
            a₁ + ((q - 1 : ℕ) : ℝ) * a₂ := fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hU_card]
      push_cast; ring
    · have hnz : ∀ v ∈ Finset.univ.filter (· ≠ (0 : F)),
          (if v = 0 then a₁ + ((q - 1 : ℕ) : ℝ) * a₂ else a₂ + ((q - 1 : ℕ) : ℝ) * a₃) =
            a₂ + ((q - 1 : ℕ) : ℝ) * a₃ := fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hU_card]
      push_cast; ring
  simp_rw [hmid]
  rw [hsplit]
  simp only [ite_true]
  have hnz : ∀ u ∈ Finset.univ.filter (· ≠ (0 : F)),
      (if u = 0 then a₀ + 2 * ((q - 1 : ℕ) : ℝ) * a₁ + (((q - 1) ^ 2 : ℕ) : ℝ) * a₂
       else a₁ + 2 * ((q - 1 : ℕ) : ℝ) * a₂ + (((q - 1) ^ 2 : ℕ) : ℝ) * a₃) =
        a₁ + 2 * ((q - 1 : ℕ) : ℝ) * a₂ + (((q - 1) ^ 2 : ℕ) : ℝ) * a₃ :=
    fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
  rw [Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hU_card]
  push_cast; ring

end Papers.arxiv_2608_19550
