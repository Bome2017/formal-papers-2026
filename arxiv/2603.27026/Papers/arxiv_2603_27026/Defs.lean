module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "A set theoretic
   version of equations on groups", arXiv:2603.27026 (v1), https://arxiv.org/abs/2603.27026v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.FrobeniusRoots

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.IndexNormal

/-!
# Definitions and Section 1 Foundations for Set-Theoretic Equations on Groups

This module formalizes the foundational notions and Section 1 preliminary results from
Mihai-Silviu Lazorec, *A set theoretic version of equations on groups*, `arXiv:2603.27026v1`.

Given a monoid or group $G$, $n \in \mathbb{N}$, and a subset $L \subseteq G$, we define:
- $\mathcal{P}^*(A)$ (`nonemptySubsets A`), the family of nonempty subsets of $A$;
- $\mho^{\{n\}}(S) = \{s^n \mid s \in S\}$ (`nonemptyPowerMap n S`), the $n$-th power image;
- $N_{n, L} = \{S \in \mathcal{P}^*(G) \mid \mho^{\{n\}}(S) = L\}$ (`setPowSol n L`), together
  with its explicit fiber product equivalence onto the point-root families over $L$ and the
  exact cardinality formula $|N_{n, L}| = \prod_{l \in L} (2^{|N_{n, l}|} - 1)$ for finite $G$;
- the class $\mathcal{D}$ (`IsDivisiblePowerGroup G`) of finite groups $G$ satisfying
  $|N_{n, L}| \mid |\mathcal{P}^*(G)|^{|L|}$ whenever $n > 0$, $L \in \mathcal{P}^*(G)$, and
  $N_{n, L} \ne \emptyset$;
- $\Omega_{\{i\}}(G) = \{x \in G \mid o(x) \mid p^i\}$ (`orderDivPowSet G p i`).

We also record the Section 1 literature theorems (Frobenius 1903, Iwasaki /
Klyachko--Mkrtchyan, and Snapper) via `PaperLib.GroupTheory.Order.FrobeniusRoots` together
with the $S_3$ incomparability witness showing $|L|$ and $(n, |G|)$ are incomparable for
normal subgroups $L \trianglelefteq G$.

## Main declarations

- **Nonempty subsets**: `nonemptySubsets`, `nonemptySubsets_def`, `mem_nonemptySubsets_iff`,
  `natCard_nonemptySubsets`, `natCard_nonemptySubsets_pos`, `nonemptySubsetsCoeEquiv`.
- **Power-map image**: `nonemptyPowerMap`, `nonemptyPowerMap_def`, `mem_nonemptyPowerMap_iff`,
  `nonemptyPowerMap_nonempty`, `nonemptyPowerMap_singleton`, `nonemptyPowerMap_union`,
  `nonemptyPowerMap_comp`, `nonemptyPowerMap_id`, `natCard_nonemptyPowerMap_le`,
  `MulEquiv.image_nonemptyPowerMap`.
- **Solution sets**: `setPowSol`, `setPowSol_def`, `mem_setPowSol_iff`,
  `setPowSol_subset_nonemptySubsets`, `setPowSol_empty`, `mem_setPowSol_iff_of_nonempty`,
  `MulEquiv.setPowSolEquiv`, `MulEquiv.natCard_setPowSol_eq`, `setPowSolEquivPi`,
  `natCard_setPowSol_eq_prod`, `natCard_setPowSol_singleton`,
  `natCard_setPowSol_eq_zero_of_exists_empty`, `setPowSol_nonempty_iff`,
  `natCard_setPowSol_ne_zero_iff`.
- **Class $\mathcal{D}$ and $\Omega_{\{i\}}(G)$**: `IsDivisiblePowerGroup`,
  `isDivisiblePowerGroup_def`, `isDivisiblePowerGroup_finite`, `isDivisiblePowerGroup_iff`,
  `isDivisiblePowerGroup_iff_natCard_ne_zero`, `IsDivisiblePowerGroup.of_mulEquiv`,
  `isDivisiblePowerGroup_congr`, `orderDivPowSet`, `orderDivPowSet_def`,
  `mem_orderDivPowSet_iff`, `mem_orderDivPowSet_iff_pow_eq_one`,
  `orderDivPowSet_eq_powSolSet`, `MulEquiv.natCard_orderDivPowSet_eq`.
- **Section 1 theorems & witness**: `theorem1_1`, `theorem1_2_i`, `theorem1_2_ii`,
  `incomparability_witness_perm_fin_three`.

## Source correspondence

- `A_set_theoretic_version_of_equations_on_groups-REVISED2.tex`:
  - Section 1 (lines 69--70): Theorem 1.1 -> `theorem1_1`.
  - Section 1 (lines 73--77): Theorem 1.2 (i), (ii) -> `theorem1_2_i`, `theorem1_2_ii`.
  - Section 1 (lines 79): $S_3$ incomparability example ->
    `incomparability_witness_perm_fin_three`.
  - Section 1 (lines 81--83): $\mathcal{P}^*(A)$, $\mho^{\{n\}}(S)$, $N_{n, L}$ ->
    `nonemptySubsets`, `nonemptyPowerMap`, `setPowSol`.
  - Section 2 (lines 169--170): Class $\mathcal{D}$ -> `IsDivisiblePowerGroup`.
  - Section 2 (line 175): $\Omega_{\{i\}}(G)$ -> `orderDivPowSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27026

/-! ### 1. Nonempty Subsets $\mathcal{P}^*(A)$ -/

section NonemptySubsets

/-- The set $\mathcal{P}^*(A)$ of all nonempty subsets of a type $A$. -/
def nonemptySubsets (A : Type*) : Set (Set A) := {S : Set A | S.Nonempty}

/-- Definitional expansion of `nonemptySubsets`. -/
theorem nonemptySubsets_def (A : Type*) :
    nonemptySubsets A = {S : Set A | S.Nonempty} := by rfl

/-- A subset $S \subseteq A$ belongs to $\mathcal{P}^*(A)$ if and only if $S$ is nonempty. -/
@[simp, grind =]
theorem mem_nonemptySubsets_iff {A : Type*} {S : Set A} :
    S ∈ nonemptySubsets A ↔ S.Nonempty := by rfl

/-- For a finite type $A$, $|\mathcal{P}^*(A)| = 2^{|A|} - 1$. -/
theorem natCard_nonemptySubsets (A : Type*) [Finite A] :
    Nat.card (nonemptySubsets A) = 2 ^ Nat.card A - 1 := by
  classical
  let _ := Fintype.ofFinite A
  have hpow : (Finset.univ : Finset (Set A)).card = 2 ^ Nat.card A := by
    rw [Finset.card_univ, Fintype.card_set, Nat.card_eq_fintype_card]
  have hne : nonemptySubsets A = {S : Set A | S ≠ ∅} := by
    ext S; simp [Set.nonempty_iff_ne_empty]
  have hcard : Nat.card (nonemptySubsets A) =
      (Finset.univ.erase (∅ : Set A)).card := by
    rw [hne, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext S
    simp
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), hpow]

/-- When $A$ is finite and nonempty, $|\mathcal{P}^*(A)| > 0$. -/
theorem natCard_nonemptySubsets_pos (A : Type*) [Finite A] [Nonempty A] :
    0 < Nat.card (nonemptySubsets A) := by
  rw [natCard_nonemptySubsets]
  have h1 : 1 ≤ Nat.card A := Nat.card_pos
  have h2 : 2 ≤ 2 ^ Nat.card A := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Nat.card A := Nat.pow_le_pow_right (by omega) h1
  omega

/-- Equivalence between nonempty subsets of $A$ contained in $U$ and $\mathcal{P}^*(U)$. -/
def nonemptySubsetsCoeEquiv {A : Type*} (U : Set A) :
    {T : Set A // T.Nonempty ∧ T ⊆ U} ≃ nonemptySubsets U where
  toFun T := ⟨Subtype.val ⁻¹' T.1, by
    obtain ⟨x, hx⟩ := T.2.1
    exact ⟨⟨x, T.2.2 hx⟩, hx⟩⟩
  invFun V := ⟨Subtype.val '' V.1, V.2.image Subtype.val, by
    rintro x ⟨⟨y, hyU⟩, _, rfl⟩
    exact hyU⟩
  left_inv T := Subtype.ext <| by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨T.2.2 hx, hx⟩⟩
  right_inv V := Subtype.ext <| Set.preimage_image_eq V.1 Subtype.val_injective

@[simp, grind =]
theorem nonemptySubsetsCoeEquiv_apply {A : Type*} (U : Set A)
    (T : {T : Set A // T.Nonempty ∧ T ⊆ U}) :
    ((nonemptySubsetsCoeEquiv U T : Set U)) = Subtype.val ⁻¹' T.1 := by rfl

@[simp, grind =]
theorem nonemptySubsetsCoeEquiv_symm_apply {A : Type*} (U : Set A)
    (V : nonemptySubsets U) :
    ((nonemptySubsetsCoeEquiv U).symm V : Set A) = Subtype.val '' V.1 := by rfl

/-- For a finite subset $U \subseteq A$, there are $2^{|U|} - 1$ nonempty subsets
$T \subseteq U$. -/
theorem natCard_nonempty_subset_eq {A : Type*} {U : Set A} [Finite U] :
    Nat.card {T : Set A // T.Nonempty ∧ T ⊆ U} = 2 ^ Nat.card U - 1 := by
  rw [Nat.card_congr (nonemptySubsetsCoeEquiv U), natCard_nonemptySubsets]

end NonemptySubsets

/-! ### 2. Power-Map Image $\mho^{\{n\}}(S)$ -/

section PowerMap

/-- The $n$-th power-map image $\mho^{\{n\}}(S) = \{s^n \mid s \in S\}$ in a monoid $G$. -/
def nonemptyPowerMap {G : Type*} [Monoid G] (n : ℕ) (S : Set G) : Set G :=
  (fun s : G ↦ s ^ n) '' S

/-- Definitional expansion of `nonemptyPowerMap`. -/
theorem nonemptyPowerMap_def {G : Type*} [Monoid G] (n : ℕ) (S : Set G) :
    nonemptyPowerMap n S = (fun s : G ↦ s ^ n) '' S := by rfl

/-- Membership characterization for `nonemptyPowerMap`:
$y \in \mho^{\{n\}}(S) \iff \exists s \in S,\ s^n = y$. -/
@[simp, grind =]
theorem mem_nonemptyPowerMap_iff {G : Type*} [Monoid G] {n : ℕ} {S : Set G} {y : G} :
    y ∈ nonemptyPowerMap n S ↔ ∃ s ∈ S, s ^ n = y := by rfl

/-- The image $\mho^{\{n\}}(S)$ is nonempty whenever $S$ is nonempty. -/
theorem nonemptyPowerMap_nonempty {G : Type*} [Monoid G] {n : ℕ} {S : Set G}
    (hS : S.Nonempty) : (nonemptyPowerMap n S).Nonempty := by
  obtain ⟨s, hs⟩ := hS
  exact ⟨s ^ n, s, hs, rfl⟩

/-- $\mho^{\{n\}}(S)$ is nonempty if and only if $S$ is nonempty. -/
@[simp]
theorem nonemptyPowerMap_nonempty_iff {G : Type*} [Monoid G] {n : ℕ} {S : Set G} :
    (nonemptyPowerMap n S).Nonempty ↔ S.Nonempty := by
  rw [nonemptyPowerMap_def, Set.image_nonempty]

/-- $\mho^{\{n\}}(\emptyset) = \emptyset$. -/
@[simp]
theorem nonemptyPowerMap_empty {G : Type*} [Monoid G] (n : ℕ) :
    nonemptyPowerMap n (∅ : Set G) = ∅ := by
  rw [nonemptyPowerMap_def, Set.image_empty]

/-- $\mho^{\{n\}}(\{s\}) = \{s^n\}$. -/
@[simp]
theorem nonemptyPowerMap_singleton {G : Type*} [Monoid G] (n : ℕ) (s : G) :
    nonemptyPowerMap n ({s} : Set G) = {s ^ n} := by
  rw [nonemptyPowerMap_def, Set.image_singleton]

/-- $\mho^{\{0\}}(S) = \{1\}$ for any nonempty $S \subseteq G$. -/
theorem nonemptyPowerMap_zero_of_nonempty {G : Type*} [Monoid G] {S : Set G}
    (hS : S.Nonempty) : nonemptyPowerMap 0 S = {1} := by
  ext y
  obtain ⟨s, hs⟩ := hS
  simp only [mem_nonemptyPowerMap_iff, pow_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨s, hs, hy.symm⟩⟩

/-- $\mho^{\{n\}}(S \cup T) = \mho^{\{n\}}(S) \cup \mho^{\{n\}}(T)$. -/
theorem nonemptyPowerMap_union {G : Type*} [Monoid G] (n : ℕ) (S T : Set G) :
    nonemptyPowerMap n (S ∪ T) = nonemptyPowerMap n S ∪ nonemptyPowerMap n T := by
  rw [nonemptyPowerMap_def, Set.image_union, nonemptyPowerMap_def, nonemptyPowerMap_def]

/-- $\mho^{\{n\}}\!\left(\bigcup_i S_i\right) = \bigcup_i \mho^{\{n\}}(S_i)$. -/
theorem nonemptyPowerMap_iUnion {G : Type*} [Monoid G] {ι : Type*}
    (n : ℕ) (S : ι → Set G) :
    nonemptyPowerMap n (⋃ i, S i) = ⋃ i, nonemptyPowerMap n (S i) := by
  simp only [nonemptyPowerMap_def, Set.image_iUnion]

/-- Composition law: $\mho^{\{m\}}(\mho^{\{n\}}(S)) = \mho^{\{m n\}}(S)$. -/
theorem nonemptyPowerMap_comp {G : Type*} [Monoid G] (m n : ℕ) (S : Set G) :
    nonemptyPowerMap m (nonemptyPowerMap n S) = nonemptyPowerMap (m * n) S := by
  ext y
  simp only [mem_nonemptyPowerMap_iff]
  constructor
  · rintro ⟨t, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by rw [mul_comm, pow_mul]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s ^ n, ⟨s, hs, rfl⟩, by rw [mul_comm, pow_mul]⟩

/-- Identity power map: $\mho^{\{1\}}(S) = S$. -/
@[simp]
theorem nonemptyPowerMap_id {G : Type*} [Monoid G] (S : Set G) :
    nonemptyPowerMap 1 S = S := by
  ext y
  simp

/-- Monotonicity of `nonemptyPowerMap`: $S \subseteq T \implies \mho^{\{n\}}(S) \subseteq
\mho^{\{n\}}(T)$. -/
theorem nonemptyPowerMap_mono {G : Type*} [Monoid G] {n : ℕ} {S T : Set G}
    (hST : S ⊆ T) : nonemptyPowerMap n S ⊆ nonemptyPowerMap n T := by
  rw [nonemptyPowerMap_def, nonemptyPowerMap_def]
  exact Set.image_mono hST

/-- $\mho^{\{n\}}(S) \subseteq L$ if and only if $s^n \in L$ for all $s \in S$. -/
theorem nonemptyPowerMap_subset_iff {G : Type*} [Monoid G] {n : ℕ} {S L : Set G} :
    nonemptyPowerMap n S ⊆ L ↔ ∀ s ∈ S, s ^ n ∈ L := by
  rw [nonemptyPowerMap_def, Set.image_subset_iff]
  rfl

/-- If $s^n = s$ for all $s \in S$, then $\mho^{\{n\}}(S) = S$. -/
theorem nonemptyPowerMap_eq_self_of_forall {G : Type*} [Monoid G] {n : ℕ} {S : Set G}
    (h : ∀ s ∈ S, s ^ n = s) : nonemptyPowerMap n S = S := by
  ext y
  simp only [mem_nonemptyPowerMap_iff]
  exact ⟨fun ⟨s, hs, hy⟩ ↦ by rwa [← hy, h s hs], fun hy ↦ ⟨y, hy, h y hy⟩⟩

/-- In a finite monoid, $|\mho^{\{n\}}(S)| \le |S|$. -/
theorem natCard_nonemptyPowerMap_le {G : Type*} [Monoid G] [Finite G]
    (n : ℕ) (S : Set G) :
    Nat.card (nonemptyPowerMap n S) ≤ Nat.card S := by
  rw [nonemptyPowerMap_def]
  exact Nat.card_image_le (Set.toFinite S)

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ intertwines `nonemptyPowerMap`. -/
theorem MulEquiv.image_nonemptyPowerMap {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (S : Set M₁) :
    e '' nonemptyPowerMap n S = nonemptyPowerMap n (e '' S) := by
  ext y
  simp only [Set.mem_image, mem_nonemptyPowerMap_iff]
  constructor
  · rintro ⟨z, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, (map_pow e s n).symm⟩
  · rintro ⟨t, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s ^ n, ⟨s, hs, rfl⟩, map_pow e s n⟩

end PowerMap

/-! ### 3. Solution Sets $N_{n, L}$ and Fiber Product Decomposition -/

section SolutionSets

/-- The set $N_{n, L}$ of nonempty subsets $S \subseteq G$ satisfying $\mho^{\{n\}}(S) = L$. -/
def setPowSol {G : Type*} [Monoid G] (n : ℕ) (L : Set G) : Set (Set G) :=
  {S : Set G | S.Nonempty ∧ nonemptyPowerMap n S = L}

/-- Definitional expansion of `setPowSol`. -/
theorem setPowSol_def {G : Type*} [Monoid G] (n : ℕ) (L : Set G) :
    setPowSol n L = {S : Set G | S.Nonempty ∧ nonemptyPowerMap n S = L} := by rfl

/-- Membership characterization for `setPowSol`:
$S \in N_{n, L} \iff S.\mathrm{Nonempty} \land \mho^{\{n\}}(S) = L$. -/
@[simp, grind =]
theorem mem_setPowSol_iff {G : Type*} [Monoid G] {n : ℕ} {L S : Set G} :
    S ∈ setPowSol n L ↔ S.Nonempty ∧ nonemptyPowerMap n S = L := by rfl

/-- Every solution $S \in N_{n, L}$ belongs to $\mathcal{P}^*(G)$. -/
theorem setPowSol_subset_nonemptySubsets {G : Type*} [Monoid G] (n : ℕ) (L : Set G) :
    setPowSol n L ⊆ nonemptySubsets G :=
  fun _ hS ↦ hS.1

/-- No nonempty subset can map onto $\emptyset$, so $N_{n, \emptyset} = \emptyset$. -/
@[simp]
theorem setPowSol_empty {G : Type*} [Monoid G] (n : ℕ) :
    setPowSol n (∅ : Set G) = ∅ := by
  ext S
  simp only [mem_setPowSol_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hS h
  obtain ⟨y, hy⟩ := nonemptyPowerMap_nonempty (n := n) hS
  rw [h] at hy
  exact hy

/-- When $L$ is nonempty, $S \in N_{n, L} \iff \mho^{\{n\}}(S) = L$. -/
theorem mem_setPowSol_iff_of_nonempty {G : Type*} [Monoid G] {n : ℕ} {L S : Set G}
    (hL : L.Nonempty) :
    S ∈ setPowSol n L ↔ nonemptyPowerMap n S = L := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [← nonemptyPowerMap_nonempty_iff (n := n), h]
  exact hL

/-- For a singleton target $L = \{l\}$, $S \in N_{n, \{l\}}$ if and only if $S$ is nonempty and
$S \subseteq N_{n, l}$. -/
theorem mem_setPowSol_singleton_iff {G : Type*} [Monoid G] {n : ℕ} {l : G} {S : Set G} :
    S ∈ setPowSol n {l} ↔ S.Nonempty ∧ S ⊆ Monoid.powEqSet n l := by
  rw [mem_setPowSol_iff]
  refine and_congr_right fun hS ↦ ?_
  constructor
  · intro h s hs
    have hmem : s ^ n ∈ ({l} : Set G) := h ▸ ⟨s, hs, rfl⟩
    exact Monoid.mem_powEqSet_iff.mpr (Set.mem_singleton_iff.mp hmem)
  · intro hsub
    ext y
    simp only [mem_nonemptyPowerMap_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact Monoid.mem_powEqSet_iff.mp (hsub hs)
    · rintro rfl
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, hs, Monoid.mem_powEqSet_iff.mp (hsub hs)⟩

/-- A multiplicative isomorphism $e : M_1 \simeq_* M_2$ induces an equivalence
$N_{n, L}(M_1) \simeq N_{n, e(L)}(M_2)$. -/
def MulEquiv.setPowSolEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (L : Set M₁) :
    setPowSol n L ≃ setPowSol n (e '' L) where
  toFun S := ⟨e '' S.1, S.2.1.image e, by
    rw [← MulEquiv.image_nonemptyPowerMap, S.2.2]⟩
  invFun T := ⟨e.symm '' T.1, T.2.1.image e.symm, by
    have hL : e.symm '' (e '' L) = L := by
      ext x
      simp only [Set.mem_image, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right]
    rw [← MulEquiv.image_nonemptyPowerMap, T.2.2, hL]⟩
  left_inv S := Subtype.ext <| by
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right]
  right_inv T := Subtype.ext <| by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and, e.apply_symm_apply, exists_eq_right]

@[simp, grind =]
theorem MulEquiv.setPowSolEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (L : Set M₁) (S : setPowSol n L) :
    (MulEquiv.setPowSolEquiv e n L S : Set M₂) = e '' S.1 := by rfl

@[simp, grind =]
theorem MulEquiv.setPowSolEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (L : Set M₁) (T : setPowSol n (e '' L)) :
    ((MulEquiv.setPowSolEquiv e n L).symm T : Set M₁) = e.symm '' T.1 := by rfl

/-- Multiplicative isomorphisms preserve $|N_{n, L}|$. -/
theorem MulEquiv.natCard_setPowSol_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (L : Set M₁) :
    Nat.card (setPowSol n L) = Nat.card (setPowSol n (e '' L)) :=
  Nat.card_congr (MulEquiv.setPowSolEquiv e n L)

/-- When $L$ is nonempty, $N_{n, L}$ is in bijection with the product over $l \in L$ of the
families of nonempty subsets of the point-root fibers $N_{n, l}$. -/
def setPowSolEquivPi {G : Type*} [Monoid G] {n : ℕ} {L : Set G} (hL : L.Nonempty) :
    setPowSol n L ≃ ((l : L) → {T : Set G // T.Nonempty ∧ T ⊆ Monoid.powEqSet n l.1}) where
  toFun S l := ⟨S.1 ∩ Monoid.powEqSet n l.1, by
    have hl : l.1 ∈ nonemptyPowerMap n S.1 := by rw [S.2.2]; exact l.2
    obtain ⟨s, hsS, hsn⟩ := mem_nonemptyPowerMap_iff.mp hl
    exact ⟨s, hsS, Monoid.mem_powEqSet_iff.mpr hsn⟩, Set.inter_subset_right⟩
  invFun f := ⟨⋃ l : L, (f l).1, by
    obtain ⟨l₀, hl₀⟩ := hL
    obtain ⟨s, hs⟩ := (f ⟨l₀, hl₀⟩).2.1
    exact ⟨s, Set.mem_iUnion.mpr ⟨⟨l₀, hl₀⟩, hs⟩⟩, by
    ext y
    simp only [mem_nonemptyPowerMap_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨s, ⟨l, hsl⟩, rfl⟩
      rw [Monoid.mem_powEqSet_iff.mp ((f l).2.2 hsl)]
      exact l.2
    · rintro hy
      obtain ⟨s, hs⟩ := (f ⟨y, hy⟩).2.1
      exact ⟨s, ⟨⟨y, hy⟩, hs⟩, Monoid.mem_powEqSet_iff.mp ((f ⟨y, hy⟩).2.2 hs)⟩⟩
  left_inv S := Subtype.ext <| by
    ext s
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Monoid.mem_powEqSet_iff]
    constructor
    · rintro ⟨_, hs, _⟩
      exact hs
    · intro hs
      have hmem : s ^ n ∈ L := S.2.2 ▸ ⟨s, hs, rfl⟩
      exact ⟨⟨s ^ n, hmem⟩, hs, rfl⟩
  right_inv f := funext fun l ↦ Subtype.ext <| by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Monoid.mem_powEqSet_iff]
    constructor
    · rintro ⟨⟨l', hsl'⟩, hsl⟩
      have hl'_eq : l'.1 = s ^ n := (Monoid.mem_powEqSet_iff.mp ((f l').2.2 hsl')).symm
      have hll' : l' = l := Subtype.ext (hl'_eq.trans hsl)
      exact hll' ▸ hsl'
    · intro hsl
      exact ⟨⟨l, hsl⟩, Monoid.mem_powEqSet_iff.mp ((f l).2.2 hsl)⟩

@[simp, grind =]
theorem setPowSolEquivPi_apply {G : Type*} [Monoid G] {n : ℕ} {L : Set G}
    (hL : L.Nonempty) (S : setPowSol n L) (l : L) :
    (setPowSolEquivPi hL S l : Set G) = S.1 ∩ Monoid.powEqSet n l.1 := by rfl

@[simp, grind =]
theorem setPowSolEquivPi_symm_apply {G : Type*} [Monoid G] {n : ℕ} {L : Set G}
    (hL : L.Nonempty)
    (f : (l : L) → {T : Set G // T.Nonempty ∧ T ⊆ Monoid.powEqSet n l.1}) :
    ((setPowSolEquivPi hL).symm f : Set G) = ⋃ l : L, (f l).1 := by rfl

/-- Exact product formula for $|N_{n, L}|$ when $G$ is finite and $L \in \mathcal{P}^*(G)$:
$|N_{n, L}| = \prod_{l \in L} (2^{|N_{n, l}|} - 1)$. -/
theorem natCard_setPowSol_eq_prod {G : Type*} [Monoid G] [Finite G]
    {n : ℕ} {L : Set G} [Fintype L] (hL : L.Nonempty) :
    Nat.card (setPowSol n L) =
      ∏ l ∈ L.toFinset, (2 ^ Nat.card (Monoid.powEqSet n l) - 1) := by
  classical
  rw [Nat.card_congr (setPowSolEquivPi hL), Nat.card_pi]
  have hfac : ∀ l : L,
      Nat.card {T : Set G // T.Nonempty ∧ T ⊆ Monoid.powEqSet n l.1} =
        2 ^ Nat.card (Monoid.powEqSet n l.1) - 1 :=
    fun _ ↦ natCard_nonempty_subset_eq
  simp_rw [hfac]
  let heq : L ≃ L.toFinset := Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm
  refine (Fintype.prod_equiv heq
    (fun l : L ↦ 2 ^ Nat.card (Monoid.powEqSet n l.1) - 1)
    (fun l : L.toFinset ↦ 2 ^ Nat.card (Monoid.powEqSet n l.1) - 1)
    (fun _ ↦ by simp [heq])).trans ?_
  exact Finset.prod_coe_sort L.toFinset (fun l ↦ 2 ^ Nat.card (Monoid.powEqSet n l) - 1)

/-- For a finite monoid $G$ and singleton target $L = \{l\}$,
$|N_{n, \{l\}}| = 2^{|N_{n, l}|} - 1$. -/
theorem natCard_setPowSol_singleton {G : Type*} [Monoid G] [Finite G]
    (n : ℕ) (l : G) :
    Nat.card (setPowSol n {l}) = 2 ^ Nat.card (Monoid.powEqSet n l) - 1 := by
  have heq : setPowSol n {l} ≃ {T : Set G // T.Nonempty ∧ T ⊆ Monoid.powEqSet n l} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_setPowSol_singleton_iff
  rw [Nat.card_congr heq, natCard_nonempty_subset_eq]

/-- If some $l \in L$ has $N_{n, l} = \emptyset$, then $|N_{n, L}| = 0$. -/
theorem natCard_setPowSol_eq_zero_of_exists_empty {G : Type*} [Monoid G]
    {n : ℕ} {L : Set G} (hex : ∃ l ∈ L, Monoid.powEqSet n l = ∅) :
    Nat.card (setPowSol n L) = 0 := by
  obtain ⟨l, hl, hemp⟩ := hex
  have hsol : setPowSol n L = ∅ := by
    ext S
    simp only [mem_setPowSol_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hS
    have hl_im : l ∈ nonemptyPowerMap n S := hS.symm ▸ hl
    obtain ⟨s, _, hsn⟩ := mem_nonemptyPowerMap_iff.mp hl_im
    have hs_in : s ∈ Monoid.powEqSet n l := Monoid.mem_powEqSet_iff.mpr hsn
    rw [hemp] at hs_in
    exact hs_in
  rw [hsol]
  simp

/-- When $L$ is a nonempty subset of a monoid $G$, $N_{n, L}$ is nonempty if and only if
every $l \in L$ has at least one $n$-th root in $G$. -/
theorem setPowSol_nonempty_iff {G : Type*} [Monoid G]
    {n : ℕ} {L : Set G} (hL : L.Nonempty) :
    (setPowSol n L).Nonempty ↔ ∀ l ∈ L, (Monoid.powEqSet n l).Nonempty := by
  constructor
  · rintro ⟨S, hS⟩ l hl
    have hl_im : l ∈ nonemptyPowerMap n S := hS.2.symm ▸ hl
    obtain ⟨s, _, hsn⟩ := mem_nonemptyPowerMap_iff.mp hl_im
    exact ⟨s, Monoid.mem_powEqSet_iff.mpr hsn⟩
  · intro hall
    refine ⟨(setPowSolEquivPi hL).symm fun l ↦
        ⟨Monoid.powEqSet n l.1, hall l.1 l.2, subset_rfl⟩, ?_⟩
    exact ((setPowSolEquivPi hL).symm _).2

/-- When $G$ is finite and $L \in \mathcal{P}^*(G)$, $|N_{n, L}| \ne 0$ if and only if
every $l \in L$ has at least one $n$-th root in $G$. -/
theorem natCard_setPowSol_ne_zero_iff {G : Type*} [Monoid G] [Finite G]
    {n : ℕ} {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) ≠ 0 ↔ ∀ l ∈ L, (Monoid.powEqSet n l).Nonempty := by
  rw [Nat.card_ne_zero, Set.nonempty_coe_sort, setPowSol_nonempty_iff hL]
  exact and_iff_left (inferInstance : Finite (setPowSol n L))

end SolutionSets

/-! ### 4. The Class $\mathcal{D}$ and Order-Divisibility Sets $\Omega_{\{i\}}(G)$ -/

section ClassDAndOmega

/-- The class $\mathcal{D}$ of finite groups $G$ such that
$|N_{n, L}| \mid |\mathcal{P}^*(G)|^{|L|}$ for every $n > 0$ and $L \in \mathcal{P}^*(G)$ with
$N_{n, L} \ne \emptyset$. -/
def IsDivisiblePowerGroup (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∀ (n : ℕ) (L : Set G), 0 < n → L.Nonempty → (setPowSol n L).Nonempty →
    Nat.card (setPowSol n L) ∣ Nat.card (nonemptySubsets G) ^ Nat.card L

/-- Definitional expansion of `IsDivisiblePowerGroup`. -/
theorem isDivisiblePowerGroup_def (G : Type*) [Group G] :
    IsDivisiblePowerGroup G = (Finite G ∧ ∀ (n : ℕ) (L : Set G),
      0 < n → L.Nonempty → (setPowSol n L).Nonempty →
      Nat.card (setPowSol n L) ∣ Nat.card (nonemptySubsets G) ^ Nat.card L) := by rfl

/-- Any group in the class $\mathcal{D}$ is finite. -/
theorem isDivisiblePowerGroup_finite {G : Type*} [Group G]
    (hG : IsDivisiblePowerGroup G) : Finite G :=
  hG.1

/-- For a finite group $G$, $G \in \mathcal{D}$ if and only if
$|N_{n, L}| \mid |\mathcal{P}^*(G)|^{|L|}$ for all $n > 0$ and nonempty $L \subseteq G$ with
$N_{n, L} \ne \emptyset$. -/
@[simp, grind =]
theorem isDivisiblePowerGroup_iff (G : Type*) [Group G] [Finite G] :
    IsDivisiblePowerGroup G ↔ ∀ (n : ℕ) (L : Set G), 0 < n → L.Nonempty →
      (setPowSol n L).Nonempty →
      Nat.card (setPowSol n L) ∣ Nat.card (nonemptySubsets G) ^ Nat.card L :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Equivalent formulation of `IsDivisiblePowerGroup` using $|N_{n, L}| \ne 0$. -/
theorem isDivisiblePowerGroup_iff_natCard_ne_zero (G : Type*) [Group G] [Finite G] :
    IsDivisiblePowerGroup G ↔ ∀ (n : ℕ) (L : Set G), 0 < n → L.Nonempty →
      Nat.card (setPowSol n L) ≠ 0 →
      Nat.card (setPowSol n L) ∣ Nat.card (nonemptySubsets G) ^ Nat.card L := by
  rw [isDivisiblePowerGroup_iff]
  refine forall_congr' fun n ↦ forall_congr' fun L ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ?_
  have hiff : (setPowSol n L).Nonempty ↔ Nat.card (setPowSol n L) ≠ 0 := by
    rw [Nat.card_ne_zero, Set.nonempty_coe_sort]
    exact (and_iff_left (inferInstance : Finite (setPowSol n L))).symm
  rw [hiff]

/-- Membership in $\mathcal{D}$ is preserved under group isomorphisms. -/
theorem IsDivisiblePowerGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsDivisiblePowerGroup G) : IsDivisiblePowerGroup H := by
  have _ : Finite G := hG.1
  have _ : Finite H := Finite.of_equiv G e.toEquiv
  rw [isDivisiblePowerGroup_iff]
  intro n L hn hL hne
  let L₀ : Set G := e.symm '' L
  have hL₀ : L₀.Nonempty := hL.image e.symm
  have heL₀ : e '' L₀ = L := by
    ext y
    simp only [L₀, Set.mem_image, exists_exists_and_eq_and, e.apply_symm_apply, exists_eq_right]
  have heq_sol : setPowSol n L₀ ≃ setPowSol n L :=
    heL₀ ▸ MulEquiv.setPowSolEquiv e n L₀
  have hne₀ : (setPowSol n L₀).Nonempty := by
    obtain ⟨T, hT⟩ := hne
    exact ⟨heq_sol.symm ⟨T, hT⟩, (heq_sol.symm ⟨T, hT⟩).2⟩
  have hcard_sol : Nat.card (setPowSol n L) = Nat.card (setPowSol n L₀) :=
    (Nat.card_congr heq_sol).symm
  have hcard_L : Nat.card L = Nat.card L₀ :=
    Nat.card_congr (Equiv.Set.image e.symm L e.symm.injective)
  have hcard_sub : Nat.card (nonemptySubsets H) = Nat.card (nonemptySubsets G) := by
    rw [natCard_nonemptySubsets, natCard_nonemptySubsets, Nat.card_congr e.toEquiv]
  rw [hcard_sol, hcard_L, hcard_sub]
  exact hG.2 n L₀ hn hL₀ hne₀

/-- Membership in $\mathcal{D}$ is invariant under group isomorphisms. -/
theorem isDivisiblePowerGroup_congr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsDivisiblePowerGroup G ↔ IsDivisiblePowerGroup H :=
  ⟨IsDivisiblePowerGroup.of_mulEquiv e, IsDivisiblePowerGroup.of_mulEquiv e.symm⟩

/-- The set $\Omega_{\{i\}}(G) = \{x \in G \mid o(x) \mid p^i\}$ of elements whose order
divides $p^i$. -/
def orderDivPowSet (G : Type*) [Group G] (p i : ℕ) : Set G :=
  {x : G | orderOf x ∣ p ^ i}

/-- Definitional expansion of `orderDivPowSet`. -/
theorem orderDivPowSet_def (G : Type*) [Group G] (p i : ℕ) :
    orderDivPowSet G p i = {x : G | orderOf x ∣ p ^ i} := by rfl

/-- An element $x \in G$ lies in $\Omega_{\{i\}}(G)$ if and only if $o(x) \mid p^i$. -/
@[simp, grind =]
theorem mem_orderDivPowSet_iff {G : Type*} [Group G] {p i : ℕ} {x : G} :
    x ∈ orderDivPowSet G p i ↔ orderOf x ∣ p ^ i := by rfl

/-- $1 \in \Omega_{\{i\}}(G)$ for every $p$ and $i$. -/
theorem one_mem_orderDivPowSet (G : Type*) [Group G] (p i : ℕ) :
    (1 : G) ∈ orderDivPowSet G p i := by
  simp [orderDivPowSet_def]

/-- $\Omega_{\{i\}}(G)$ is always nonempty since $1 \in \Omega_{\{i\}}(G)$. -/
theorem orderDivPowSet_nonempty (G : Type*) [Group G] (p i : ℕ) :
    (orderDivPowSet G p i).Nonempty :=
  ⟨1, one_mem_orderDivPowSet G p i⟩

/-- $x \in \Omega_{\{i\}}(G)$ if and only if $x^{p^i} = 1$. -/
theorem mem_orderDivPowSet_iff_pow_eq_one {G : Type*} [Group G] {p i : ℕ} {x : G} :
    x ∈ orderDivPowSet G p i ↔ x ^ p ^ i = 1 := by
  rw [mem_orderDivPowSet_iff, orderOf_dvd_iff_pow_eq_one]

/-- $\Omega_{\{i\}}(G)$ coincides with the power-solution locus $S_{p^i}(G)$. -/
theorem orderDivPowSet_eq_powSolSet (G : Type*) [Group G] (p i : ℕ) :
    orderDivPowSet G p i = Monoid.powSolSet (p ^ i) G := by
  ext x
  rw [mem_orderDivPowSet_iff_pow_eq_one, Monoid.mem_powSolSet_iff]

/-- Multiplicative isomorphisms map $\Omega_{\{i\}}(G)$ onto $\Omega_{\{i\}}(H)$. -/
theorem MulEquiv.image_orderDivPowSet {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (p i : ℕ) :
    e '' orderDivPowSet G p i = orderDivPowSet H p i := by
  rw [orderDivPowSet_eq_powSolSet, orderDivPowSet_eq_powSolSet]
  exact MulEquiv.image_powSolSet e (p ^ i)

/-- Explicit bijection $\Omega_{\{i\}}(G) \simeq \Omega_{\{i\}}(H)$ induced by
$e : G \simeq_* H$. -/
def MulEquiv.orderDivPowSetEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (p i : ℕ) :
    orderDivPowSet G p i ≃ orderDivPowSet H p i where
  toFun x := ⟨e x.1, by
    rw [mem_orderDivPowSet_iff, e.orderOf_eq]
    exact mem_orderDivPowSet_iff.mp x.2⟩
  invFun y := ⟨e.symm y.1, by
    rw [mem_orderDivPowSet_iff, e.symm.orderOf_eq]
    exact mem_orderDivPowSet_iff.mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp, grind =]
theorem MulEquiv.orderDivPowSetEquiv_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (p i : ℕ) (x : orderDivPowSet G p i) :
    (MulEquiv.orderDivPowSetEquiv e p i x : H) = e x.1 := by rfl

@[simp, grind =]
theorem MulEquiv.orderDivPowSetEquiv_symm_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (p i : ℕ) (y : orderDivPowSet H p i) :
    ((MulEquiv.orderDivPowSetEquiv e p i).symm y : G) = e.symm y.1 := by rfl

/-- Multiplicative isomorphisms preserve $|\Omega_{\{i\}}(G)|$. -/
theorem MulEquiv.natCard_orderDivPowSet_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (p i : ℕ) :
    Nat.card (orderDivPowSet G p i) = Nat.card (orderDivPowSet H p i) :=
  Nat.card_congr (MulEquiv.orderDivPowSetEquiv e p i)

end ClassDAndOmega

/-! ### 5. Section 1 Literature Theorems and Incomparability Witness -/

section Section1

/-- **Frobenius's 1903 theorem**: for any finite group $G$, $n \in \mathbb{N}$, and $l \in G$,
$\gcd(n, |C_G(l)|)$ divides $|N_{n, l}|$. -/
theorem theorem1_1 {G : Type*} [Group G] [Finite G] (n : ℕ) (l : G) :
    Nat.gcd n (Nat.card (Subgroup.centralizer ({l} : Set G))) ∣
      Nat.card (Monoid.powEqSet n l) :=
  Group.gcd_natCard_centralizer_dvd_natCard_powEqSet n l

/-- **Iwasaki / Klyachko--Mkrtchyan theorem**: for any finite group $G$, subgroup $L \le G$,
and $n \in \mathbb{N}$, $|L|$ divides $\sum_{l \in L} |N_{n, l}|$. -/
theorem theorem1_2_i {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) [Fintype L] (n : ℕ) :
    Nat.card L ∣ ∑ l : L, Nat.card (Monoid.powEqSet n (l : G)) := by
  rw [Group.sum_natCard_powEqSet_subgroup]
  exact Group.natCard_subgroup_dvd_natCard_pow_mem_subgroup L n

/-- **Snapper's theorem**: for any finite group $G$, conjugation-invariant subset $L \subseteq G$,
and $n \in \mathbb{N}$, $\gcd(n, |G|)$ divides $\sum_{l \in L} |N_{n, l}|$. -/
theorem theorem1_2_ii {G : Type*} [Group G] [Finite G] {L : Set G} [Fintype L]
    (hL : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) (n : ℕ) :
    Nat.gcd n (Nat.card G) ∣ ∑ l ∈ L.toFinset, Nat.card (Monoid.powEqSet n l) := by
  rw [Group.sum_natCard_powEqSet_set]
  exact Group.gcd_natCard_dvd_natCard_pow_mem_normalSubset hL n

/-- Concrete witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ with $L = \langle (0\ 1\ 2) \rangle$
and $n = 2$: $L \trianglelefteq S_3$, $|L| = 3$, $(2, |S_3|) = 2$,
$\sum_{l \in L} |N_{2, l}| = 6$, and neither $3 \mid 2$ nor $2 \mid 3$. -/
theorem incomparability_witness_perm_fin_three :
    let L : Subgroup (Equiv.Perm (Fin 3)) :=
      Subgroup.zpowers (Equiv.swap 0 1 * Equiv.swap 1 2)
    L.Normal ∧ Nat.card L = 3 ∧
      Nat.gcd 2 (Nat.card (Equiv.Perm (Fin 3))) = 2 ∧
      (∀ [Fintype L],
        (∑ l : L, Nat.card (Monoid.powEqSet 2 (l : Equiv.Perm (Fin 3)))) = 6) ∧
      ¬ (3 ∣ 2) ∧ ¬ (2 ∣ 3) := by
  intro L
  have hw := Group.frobeniusRoots_perm_fin_three_witness
  have hL_card : Nat.card L = 3 := hw.2.2.2.1.1
  have hsum_card : Nat.card {x : Equiv.Perm (Fin 3) | x ^ 2 ∈ L} = 6 := hw.2.2.2.1.2.1
  have hG_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hidx : L.index = 2 := by
    have hmul := L.card_mul_index
    rw [hL_card, hG_card] at hmul
    omega
  have hnorm : L.Normal := Subgroup.normal_of_index_eq_two hidx
  refine ⟨hnorm, hL_card, ?_, ?_, by decide, by decide⟩
  · rw [hG_card]
    decide
  · intro _
    rw [Group.sum_natCard_powEqSet_subgroup]
    exact hsum_card

end Section1

end Papers.arxiv_2603_27026
