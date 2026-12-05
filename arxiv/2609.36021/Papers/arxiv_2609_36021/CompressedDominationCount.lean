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

public import Papers.arxiv_2609_36021.ArtinianProduct
public import Papers.arxiv_2609_36021.CompressedGraphs
public import Papers.arxiv_2609_36021.CoreStructure
public import Papers.arxiv_2609_36021.GorensteinRelations

import Mathlib.Tactic.FinCases

/-!
# Core-Dominating Set and Exact Cardinality of Compressed Zero-Divisor Graphs

This module formalizes the exact classification, cardinality formula, and unconditional finiteness
of the core-dominating vertex set $D(\Gamma_E(R))$ of the compressed zero-divisor graph of a
commutative Artinian ring $R$ under standard Lean axioms:

1. **Components of $D(\Gamma_E(R))$ on `SplitArtinianProd Rloc Kfld`**: the $2^k - 1$ nonempty
   socle-support classes `socleSupportCompressedSet`, the $m$ field-idempotent classes
   `fieldIdemCompressedSet`, and the correction set `compressedDeltaSet` of cardinality
   $\delta \in \{0, 1\}$ (`compressedDelta`, equal to $1$ precisely when $k = 1$ and
   $|V(\Gamma_E(R_1))| = 2$).
2. **Exact decomposition and cardinality $|D(\Gamma_E(R))| = 2^k - 1 + m + \delta$**: pairwise
   disjointness, bijections `socleSupportCompressedEquiv` and `fieldIdemCompressedEquiv`, exact
   membership characterization `coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
   and the `Set.ncard` / `ENat.card` formulas.
3. **Global finiteness**: `finite_coreDominatingSet_compressedZeroDivisorGraph` and
   `enatCard_coreDominatingSet_compressedZeroDivisorGraph_ne_top` for every commutative Artinian
   ring $R$.

## Main declarations

* `Papers.arxiv_2609_36021.locSingle_mem_nonZeroZeroDivisors_of_mem`,
  `Papers.arxiv_2609_36021.elemAnnihilator_splitArtinianProd_eq_iff`,
  `Papers.arxiv_2609_36021.elemAnnihilator_fldIdem_injective`.
* `Papers.arxiv_2609_36021.socleSupportCompressedSet`,
  `Papers.arxiv_2609_36021.socleSupportCompressedSet_eq_socleProdSet`,
  `Papers.arxiv_2609_36021.socleSupportCompressedEquiv`,
  `Papers.arxiv_2609_36021.ncard_socleSupportCompressedSet`.
* `Papers.arxiv_2609_36021.fieldIdemCompressedSet`,
  `Papers.arxiv_2609_36021.fieldIdemCompressedEquiv`,
  `Papers.arxiv_2609_36021.ncard_fieldIdemCompressedSet`.
* `Papers.arxiv_2609_36021.compressedDelta`,
  `Papers.arxiv_2609_36021.compressedDeltaSet`,
  `Papers.arxiv_2609_36021.ncard_compressedDeltaSet`.
* `Papers.arxiv_2609_36021.coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.finite_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.ncard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `enatCard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.finite_coreDominatingSet_compressedZeroDivisorGraph`,
  `Papers.arxiv_2609_36021.enatCard_coreDominatingSet_compressedZeroDivisorGraph_ne_top`.

## Source correspondence

* Section 5, Proposition 5.5: `socleSupportCompressedSet`,
  `socleSupportCompressedSet_eq_socleProdSet`, `socleSupportCompressedEquiv`,
  `finite_socleSupportCompressedSet`, `ncard_socleSupportCompressedSet`, `fieldIdemCompressedSet`,
  `fieldIdemCompressedEquiv`, `finite_fieldIdemCompressedSet`, `ncard_fieldIdemCompressedSet`,
  `compressedDelta`, `compressedDeltaSet`, `finite_compressedDeltaSet`, `ncard_compressedDeltaSet`,
  `coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `finite_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `ncard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `enatCard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd`,
  `finite_coreDominatingSet_compressedZeroDivisorGraph`,
  `enatCard_coreDominatingSet_compressedZeroDivisorGraph_ne_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36021

universe u

/-! ### 1. Split-Product Embedding and Annihilator Helpers -/

/-- Any nonzero zero divisor `a` in a local factor `Rloc i` embeds via `locSingle i a` as a nonzero
zero divisor of `SplitArtinianProd Rloc Kfld`. -/
theorem locSingle_mem_nonZeroZeroDivisors_of_mem {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)] {i : Fin k}
    {a : Rloc i} (ha : a ∈ Ring.nonZeroZeroDivisors (Rloc i)) :
    locSingle (Kfld := Kfld) i a ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
  obtain ⟨ha0, b, hb0, hab⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp ha
  exact Ring.mem_nonZeroZeroDivisors_iff.mpr
    ⟨mt locSingle_eq_zero_iff.mp ha0, locSingle i b, mt locSingle_eq_zero_iff.mp hb0,
      by rw [locSingle_mul_locSingle_same, hab, locSingle_zero]⟩

/-- Equality of element annihilators in `SplitArtinianProd Rloc Kfld` holds if and only if
it holds in every local coordinate `i : Fin k` and every field coordinate `j : Fin m`. -/
theorem elemAnnihilator_splitArtinianProd_eq_iff {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]
    {x y : SplitArtinianProd Rloc Kfld} :
    elemAnnihilator (SplitArtinianProd Rloc Kfld) x =
        elemAnnihilator (SplitArtinianProd Rloc Kfld) y ↔
      (∀ i : Fin k, elemAnnihilator (Rloc i) (x.1 i) = elemAnnihilator (Rloc i) (y.1 i)) ∧
        (∀ j : Fin m, elemAnnihilator (Kfld j) (x.2 j) = elemAnnihilator (Kfld j) (y.2 j)) := by
  rw [← annihilatorEquiv_iff, annihilatorEquiv_prod_iff, annihilatorEquiv_pi_iff,
    annihilatorEquiv_pi_iff]
  simp_rw [annihilatorEquiv_iff]

/-! ### 2. Component Sets and Correction Indicator $\delta$ -/

section CompressedComponentDefs

/-- The subset of `CompressedVertex (SplitArtinianProd Rloc Kfld)` consisting of classes
$\bigl[\sum_{i \in S} s_i e_i\bigr]_E$ over nonempty supports $S \subseteq \{1, \dots, k\}$ and
nonzero socle elements $0 \neq s_i \in \mathrm{Soc}(R_i)$. -/
@[expose]
def socleSupportCompressedSet {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)] :
    Set (CompressedVertex (SplitArtinianProd Rloc Kfld)) :=
  {v | ∃ (S : Finset (Fin k)) (_ : S.Nonempty) (s : ∀ i : Fin k, Rloc i),
    (∀ i ∈ S, s i ∈ localSocle (Rloc i) ∧ s i ≠ 0) ∧
      ∃ hs : (∑ i ∈ S, locSingle (Kfld := Kfld) i (s i)) ∈
          Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
        v = toCompressedVertex (SplitArtinianProd Rloc Kfld) ⟨_, hs⟩}

/-- Definitional unfolding of `socleSupportCompressedSet`. -/
theorem socleSupportCompressedSet_def {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)] :
    socleSupportCompressedSet Rloc Kfld =
      {v | ∃ (S : Finset (Fin k)) (_ : S.Nonempty) (s : ∀ i : Fin k, Rloc i),
        (∀ i ∈ S, s i ∈ localSocle (Rloc i) ∧ s i ≠ 0) ∧
          ∃ hs : (∑ i ∈ S, locSingle (Kfld := Kfld) i (s i)) ∈
              Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
            v = toCompressedVertex (SplitArtinianProd Rloc Kfld) ⟨_, hs⟩} := rfl

/-- Membership characterization for `socleSupportCompressedSet`. -/
@[simp, grind =]
theorem mem_socleSupportCompressedSet_iff {k m : ℕ} {Rloc : Fin k → Type u}
    {Kfld : Fin m → Type u} [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)]
    [∀ j, Field (Kfld j)] {v : CompressedVertex (SplitArtinianProd Rloc Kfld)} :
    v ∈ socleSupportCompressedSet Rloc Kfld ↔
      ∃ (S : Finset (Fin k)) (_ : S.Nonempty) (s : ∀ i : Fin k, Rloc i),
        (∀ i ∈ S, s i ∈ localSocle (Rloc i) ∧ s i ≠ 0) ∧
          ∃ hs : (∑ i ∈ S, locSingle (Kfld := Kfld) i (s i)) ∈
              Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
            v = toCompressedVertex (SplitArtinianProd Rloc Kfld) ⟨_, hs⟩ := Iff.rfl

/-- The subset of `CompressedVertex (SplitArtinianProd Rloc Kfld)` consisting of the field
idempotent classes $[\varepsilon_j]_E$ ($j \in \mathrm{Fin}\,m$). -/
@[expose]
def fieldIdemCompressedSet {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)] :
    Set (CompressedVertex (SplitArtinianProd Rloc Kfld)) :=
  {v | ∃ (j : Fin m) (hj : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
      Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)),
    v = toCompressedVertex (SplitArtinianProd Rloc Kfld) ⟨fldIdem j, hj⟩}

/-- Definitional unfolding of `fieldIdemCompressedSet`. -/
theorem fieldIdemCompressedSet_def {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)] :
    fieldIdemCompressedSet Rloc Kfld =
      {v | ∃ (j : Fin m) (hj : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
          Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)),
        v = toCompressedVertex (SplitArtinianProd Rloc Kfld) ⟨fldIdem j, hj⟩} := rfl

/-- Membership characterization for `fieldIdemCompressedSet`. -/
@[simp, grind =]
theorem mem_fieldIdemCompressedSet_iff {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]
    {v : CompressedVertex (SplitArtinianProd Rloc Kfld)} :
    v ∈ fieldIdemCompressedSet Rloc Kfld ↔
      ∃ (j : Fin m) (hj : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
          Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)),
        v = toCompressedVertex (SplitArtinianProd Rloc Kfld) ⟨fldIdem j, hj⟩ := Iff.rfl

/-- Correction indicator $\delta \in \{0, 1\}$, equal to $1$ when $k = 1$ and
$|V(\Gamma_E(R_1))| = 2$, and $0$ otherwise. -/
@[expose]
noncomputable def compressedDelta {k : ℕ} (Rloc : Fin k → Type u) [∀ i, CommSemiring (Rloc i)] :
    ℕ :=
  if hk : k = 1 then
    if ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2 then 1 else 0
  else 0

/-- Definitional unfolding of `compressedDelta`. -/
theorem compressedDelta_def {k : ℕ} (Rloc : Fin k → Type u) [∀ i, CommSemiring (Rloc i)] :
    compressedDelta Rloc =
      (if hk : k = 1 then
        if ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2 then 1 else 0
      else 0) := rfl

/-- The correction subset $\Delta \subseteq V(\Gamma_E(R))$, empty unless $k = 1$ and
$|V(\Gamma_E(R_1))| = 2$, in which case it contains the non-socle compressed vertex of $R_1$. -/
@[expose]
def compressedDeltaSet {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)] :
    Set (CompressedVertex (SplitArtinianProd Rloc Kfld)) :=
  {v | ∃ (hk : k = 1)
      (_ : ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2)
      (x₀ : Ring.nonZeroZeroDivisors (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)),
    elemAnnihilator (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) x₀.1 ≠
        IsLocalRing.maximalIdeal (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) ∧
      v = toCompressedVertex (SplitArtinianProd Rloc Kfld)
        ⟨locSingle (Kfld := Kfld) ⟨0, hk ▸ Nat.zero_lt_one⟩ x₀.1,
          locSingle_mem_nonZeroZeroDivisors_of_mem x₀.2⟩}

/-- Definitional unfolding of `compressedDeltaSet`. -/
theorem compressedDeltaSet_def {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)] :
    compressedDeltaSet Rloc Kfld =
      {v | ∃ (hk : k = 1)
          (_ : ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2)
          (x₀ : Ring.nonZeroZeroDivisors (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)),
        elemAnnihilator (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) x₀.1 ≠
            IsLocalRing.maximalIdeal (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) ∧
          v = toCompressedVertex (SplitArtinianProd Rloc Kfld)
            ⟨locSingle (Kfld := Kfld) ⟨0, hk ▸ Nat.zero_lt_one⟩ x₀.1,
              locSingle_mem_nonZeroZeroDivisors_of_mem x₀.2⟩} := rfl

/-- Membership characterization for `compressedDeltaSet`. -/
@[simp, grind =]
theorem mem_compressedDeltaSet_iff {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]
    {v : CompressedVertex (SplitArtinianProd Rloc Kfld)} :
    v ∈ compressedDeltaSet Rloc Kfld ↔
      ∃ (hk : k = 1)
          (_ : ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2)
          (x₀ : Ring.nonZeroZeroDivisors (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)),
        elemAnnihilator (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) x₀.1 ≠
            IsLocalRing.maximalIdeal (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) ∧
          v = toCompressedVertex (SplitArtinianProd Rloc Kfld)
            ⟨locSingle (Kfld := Kfld) ⟨0, hk ▸ Nat.zero_lt_one⟩ x₀.1,
              locSingle_mem_nonZeroZeroDivisors_of_mem x₀.2⟩ := Iff.rfl

end CompressedComponentDefs

section CompressedDeltaBasic

/-- `compressedDelta Rloc` is at most `1`. -/
theorem compressedDelta_le_one {k : ℕ} (Rloc : Fin k → Type u) [∀ i, CommSemiring (Rloc i)] :
    compressedDelta Rloc ≤ 1 := by
  rw [compressedDelta_def]
  split_ifs <;> omega

/-- When `k ≠ 1`, `compressedDelta Rloc = 0`. -/
theorem compressedDelta_of_ne_one {k : ℕ} {Rloc : Fin k → Type u} [∀ i, CommSemiring (Rloc i)]
    (hk : k ≠ 1) : compressedDelta Rloc = 0 := by
  rw [compressedDelta_def]
  split_ifs with h1
  · exact absurd h1 hk
  · rfl
  · rfl

/-- `compressedDelta Rloc = 1` iff `k = 1` and `ENat.card (CompressedVertex (Rloc 0)) = 2`. -/
theorem compressedDelta_eq_one_iff {k : ℕ} {Rloc : Fin k → Type u} [∀ i, CommSemiring (Rloc i)] :
    compressedDelta Rloc = 1 ↔
      ∃ hk : k = 1, ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2 := by
  rw [compressedDelta_def]
  split_ifs with hk h2
  · exact ⟨fun _ ↦ ⟨hk, h2⟩, fun _ ↦ rfl⟩
  · refine ⟨fun h01 ↦ absurd h01 (by decide), fun ⟨hk', h2'⟩ ↦ ?_⟩
    have heq : hk' = hk := Subsingleton.elim _ _
    cases heq
    exact absurd h2' h2
  · exact ⟨fun h01 ↦ absurd h01 (by decide), fun ⟨hk', _⟩ ↦ absurd hk' hk⟩

end CompressedDeltaBasic

/-! ### 3. Counting Field Idempotent and Socle-Support Classes -/

section CompressedFieldIdemCount

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]

private lemma elemAnnihilator_fldSingle_eq_fldIdem (j : Fin m) (c : (Kfld j)ˣ) :
    elemAnnihilator (SplitArtinianProd Rloc Kfld) (fldSingle j (c : Kfld j)) =
      elemAnnihilator (SplitArtinianProd Rloc Kfld) (fldIdem j) := by
  ext z
  rw [mem_elemAnnihilator_iff, mem_elemAnnihilator_iff, fldSingle_mul, fldIdem_mul,
    fldSingle_eq_zero_iff, fldSingle_eq_zero_iff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left c.ne_zero, fun h ↦ Or.inr h⟩

/-- Distinct field idempotents `fldIdem j` have distinct annihilator ideals in
`SplitArtinianProd Rloc Kfld`. -/
theorem elemAnnihilator_fldIdem_injective :
    Function.Injective fun j : Fin m ↦
      elemAnnihilator (SplitArtinianProd Rloc Kfld) (fldIdem (Rloc := Rloc) (Kfld := Kfld) j) := by
  intro j₁ j₂ h
  dsimp only at h
  by_contra hne
  have hmem : fldIdem (Rloc := Rloc) (Kfld := Kfld) j₁ ∈
      elemAnnihilator (SplitArtinianProd Rloc Kfld) (fldIdem j₂) := by
    rw [mem_elemAnnihilator_iff, fldIdem_mul_of_ne (Ne.symm hne)]
  rw [← h, mem_elemAnnihilator_iff, fldIdem_mul_self] at hmem
  exact fldIdem_ne_zero j₁ hmem

/-- `fieldIdemCompressedSet Rloc Kfld` is finite. -/
theorem finite_fieldIdemCompressedSet :
    (fieldIdemCompressedSet Rloc Kfld).Finite := by
  classical
  let P : Set (Fin m) := {j | fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
    Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)}
  have hsub : fieldIdemCompressedSet Rloc Kfld ⊆
      Set.range (fun j : P ↦ toCompressedVertex _ ⟨fldIdem j.1, j.2⟩) := by
    rintro v ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  exact (Set.finite_range _).subset hsub

private lemma fst_sum_locSingle (S : Finset (Fin k)) (s : ∀ i : Fin k, Rloc i) (i₀ : Fin k) :
    (∑ i ∈ S, locSingle (Kfld := Kfld) i (s i)).1 i₀ = if i₀ ∈ S then s i₀ else 0 := by
  classical
  have h1 : (∑ i ∈ S, locSingle (Kfld := Kfld) i (s i)).1 i₀ =
      ∑ i ∈ S, (locSingle (Kfld := Kfld) i (s i)).1 i₀ := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S' ha ih => simp [Finset.sum_insert ha, ih]
  rw [h1]
  simp_rw [fst_locSingle]
  split_ifs with hi₀
  · rw [Finset.sum_eq_single i₀
      (fun b _ hb ↦ Pi.single_eq_of_ne (Ne.symm hb) (s b))
      (fun hnot ↦ False.elim (hnot hi₀)), Pi.single_eq_same]
  · exact Finset.sum_eq_zero fun b hb ↦
      Pi.single_eq_of_ne (fun h ↦ by subst h; exact hi₀ hb) (s b)

private lemma snd_sum_locSingle (S : Finset (Fin k)) (s : ∀ i : Fin k, Rloc i) :
    (∑ i ∈ S, locSingle (Kfld := Kfld) i (s i)).2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S' ha ih => simp [Finset.sum_insert ha, ih]

end CompressedFieldIdemCount

section CompressedLocalComponents

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]

private lemma sum_locSingle_mem_socleProdSet {S : Finset (Fin k)} {s : ∀ i : Fin k, Rloc i}
    (hs : ∀ i ∈ S, s i ∈ localSocle (Rloc i)) :
    (∑ i ∈ S, locSingle (Kfld := Kfld) i (s i)) ∈ socleProdSet Rloc Kfld := by
  rw [mem_socleProdSet_iff]
  refine ⟨fun i₀ ↦ ?_, snd_sum_locSingle S s⟩
  rw [fst_sum_locSingle]
  split_ifs with hi₀
  · exact hs i₀ hi₀
  · exact Submodule.zero_mem _

/-- `socleSupportCompressedSet Rloc Kfld` coincides with the compressed classes of nonzero zero
divisors lying in `socleProdSet Rloc Kfld`. -/
theorem socleSupportCompressedSet_eq_socleProdSet :
    socleSupportCompressedSet Rloc Kfld =
      {v | ∃ x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
        x.1 ∈ socleProdSet Rloc Kfld ∧ v = toCompressedVertex _ x} := by
  ext v
  rw [mem_socleSupportCompressedSet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, _, s, hs_soc, hs_zd, rfl⟩
    exact ⟨⟨_, hs_zd⟩, sum_locSingle_mem_socleProdSet fun i hi ↦ (hs_soc i hi).1, rfl⟩
  · rintro ⟨x, hx_soc, rfl⟩
    classical
    obtain ⟨hx1, hx2⟩ := mem_socleProdSet_iff.mp hx_soc
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ x.1.1 i ≠ 0
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      refine x.2.1 (Prod.ext (funext fun i ↦ ?_) hx2)
      by_contra hne0
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩
      rw [hEmp] at hiS
      exact Finset.notMem_empty i hiS
    have hsum_eq : (∑ i ∈ S, locSingle (Kfld := Kfld) i (x.1.1 i)) = x.1 := by
      refine Prod.ext (funext fun i₀ ↦ ?_) ((snd_sum_locSingle S x.1.1).trans hx2.symm)
      rw [fst_sum_locSingle]
      split_ifs with hi₀
      · rfl
      · by_contra hne0
        exact hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun h ↦ hne0 h.symm⟩)
    exact ⟨S, hS_ne, x.1.1,
      fun i hi ↦ ⟨hx1 i, (Finset.mem_filter.mp hi).2⟩,
      hsum_eq.symm ▸ x.2,
      congrArg (toCompressedVertex _) (Subtype.ext hsum_eq.symm)⟩

private lemma elemAnnihilator_socleProdSet_eq_iff {x y : SplitArtinianProd Rloc Kfld}
    (hx : x ∈ socleProdSet Rloc Kfld) (hy : y ∈ socleProdSet Rloc Kfld) :
    elemAnnihilator _ x = elemAnnihilator _ y ↔
      ∀ i : Fin k, (x.1 i = 0 ↔ y.1 i = 0) := by
  rw [elemAnnihilator_splitArtinianProd_eq_iff]
  obtain ⟨hx1, hx2⟩ := mem_socleProdSet_iff.mp hx
  obtain ⟨hy1, hy2⟩ := mem_socleProdSet_iff.mp hy
  refine ⟨fun ⟨h, _⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j ↦ by simp [hx2, hy2]⟩⟩
  · have hi := h i
    refine ⟨fun hxi0 ↦ ?_, fun hyi0 ↦ ?_⟩
    · by_contra hyi_ne
      rw [hxi0, elemAnnihilator_zero, elemAnnihilator_def,
        annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hy1 i, hyi_ne⟩] at hi
      exact (IsLocalRing.maximalIdeal.isMaximal (Rloc i)).ne_top hi.symm
    · by_contra hxi_ne
      rw [hyi0, elemAnnihilator_zero, elemAnnihilator_def,
        annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hx1 i, hxi_ne⟩] at hi
      exact (IsLocalRing.maximalIdeal.isMaximal (Rloc i)).ne_top hi
  · by_cases hxi0 : x.1 i = 0
    · rw [hxi0, (h i).mp hxi0]
    · have hyi0 : y.1 i ≠ 0 := mt (h i).mpr hxi0
      rw [elemAnnihilator_def, elemAnnihilator_def,
        annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hx1 i, hxi0⟩,
        annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hy1 i, hyi0⟩]

/-- Under `1 ≤ k ∨ 2 ≤ m`, `Fin m` bijects onto `fieldIdemCompressedSet Rloc Kfld` via
`j ↦ [fldIdem j]_E`. -/
@[expose]
noncomputable def fieldIdemCompressedEquiv (hNF : 1 ≤ k ∨ 2 ≤ m) :
    Fin m ≃ fieldIdemCompressedSet Rloc Kfld :=
  Equiv.ofBijective
    (fun j ↦ ⟨toCompressedVertex (SplitArtinianProd Rloc Kfld)
        ⟨fldIdem j, fldIdem_mem_nonZeroZeroDivisors hNF j⟩,
      ⟨j, fldIdem_mem_nonZeroZeroDivisors hNF j, rfl⟩⟩)
    (by
      refine ⟨fun j₁ j₂ h ↦ ?_, fun ⟨_, j, _, hv⟩ ↦ ⟨j, Subtype.ext hv.symm⟩⟩
      have hval : toCompressedVertex (SplitArtinianProd Rloc Kfld)
            ⟨fldIdem j₁, fldIdem_mem_nonZeroZeroDivisors hNF j₁⟩ =
          toCompressedVertex (SplitArtinianProd Rloc Kfld)
            ⟨fldIdem j₂, fldIdem_mem_nonZeroZeroDivisors hNF j₂⟩ :=
        congrArg Subtype.val h
      rw [toCompressedVertex_eq_iff] at hval
      exact elemAnnihilator_fldIdem_injective hval)

/-- Forward evaluation of `fieldIdemCompressedEquiv`. -/
@[simp, grind =]
theorem fieldIdemCompressedEquiv_apply (hNF : 1 ≤ k ∨ 2 ≤ m) (j : Fin m) :
    (fieldIdemCompressedEquiv (Rloc := Rloc) (Kfld := Kfld) hNF j :
      CompressedVertex (SplitArtinianProd Rloc Kfld)) =
      toCompressedVertex (SplitArtinianProd Rloc Kfld)
        ⟨fldIdem j, fldIdem_mem_nonZeroZeroDivisors hNF j⟩ := rfl

/-- Under `1 ≤ k ∨ 2 ≤ m`, `(fieldIdemCompressedSet Rloc Kfld).ncard = m`. -/
theorem ncard_fieldIdemCompressedSet (hNF : 1 ≤ k ∨ 2 ≤ m) :
    (fieldIdemCompressedSet Rloc Kfld).ncard = m := by
  have _ : Finite (fieldIdemCompressedSet Rloc Kfld) := finite_fieldIdemCompressedSet.to_subtype
  let _ : Fintype (fieldIdemCompressedSet Rloc Kfld) := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (fieldIdemCompressedEquiv (Rloc := Rloc) (Kfld := Kfld) hNF),
    Fintype.card_fin]

private lemma disjoint_socleSupport_fieldIdem :
    Disjoint (socleSupportCompressedSet Rloc Kfld) (fieldIdemCompressedSet Rloc Kfld) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [socleSupportCompressedSet_eq_socleProdSet] at hv₁
  obtain ⟨x, hx_soc, rfl⟩ := hv₁
  obtain ⟨j, _, hv₂⟩ := hv₂
  have hann := toCompressedVertex_eq_iff.mp hv₂
  have hmem : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈ elemAnnihilator _ x.1 := by
    rw [mem_elemAnnihilator_iff, fldIdem_def]
    exact mul_fldSingle_eq_zero_of_mem_socleProdSet hx_soc j 1
  rw [hann, mem_elemAnnihilator_iff, fldIdem_mul_self] at hmem
  exact fldIdem_ne_zero j hmem

private lemma disjoint_socleSupport_compressedDelta :
    Disjoint (socleSupportCompressedSet Rloc Kfld) (compressedDeltaSet Rloc Kfld) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₃
  rw [socleSupportCompressedSet_eq_socleProdSet] at hv₁
  obtain ⟨y, hy_soc, rfl⟩ := hv₁
  obtain ⟨hk, _, x₀, hx₀_ne, hv₃⟩ := hv₃
  let i₀ : Fin k := ⟨0, hk ▸ Nat.zero_lt_one⟩
  obtain ⟨hy1, hy2⟩ := mem_socleProdSet_iff.mp hy_soc
  have hyi₀_ne0 : y.1.1 i₀ ≠ 0 := fun h0 ↦ y.2.1 <| Prod.ext
    (funext fun i ↦ by have hii₀ : i = i₀ := Fin.ext (by omega); subst hii₀; exact h0) hy2
  have hann :=
    (elemAnnihilator_splitArtinianProd_eq_iff.mp (toCompressedVertex_eq_iff.mp hv₃)).1 i₀
  have hloc : (locSingle (Kfld := Kfld) i₀ x₀.1).1 i₀ = x₀.1 := Pi.single_eq_same i₀ x₀.1
  change elemAnnihilator (Rloc i₀) (y.1.1 i₀) =
    elemAnnihilator (Rloc i₀) ((locSingle (Kfld := Kfld) i₀ x₀.1).1 i₀) at hann
  rw [hloc, elemAnnihilator_def,
    annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hy1 i₀, hyi₀_ne0⟩] at hann
  exact hx₀_ne hann.symm

private lemma disjoint_fieldIdem_compressedDelta :
    Disjoint (fieldIdemCompressedSet Rloc Kfld) (compressedDeltaSet Rloc Kfld) := by
  rw [Set.disjoint_left]
  rintro v ⟨j, _, rfl⟩ ⟨hk, _, x₀, _, hv₃⟩
  have hann := toCompressedVertex_eq_iff.mp hv₃
  have hmem : fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
      elemAnnihilator _ (locSingle ⟨0, hk ▸ Nat.zero_lt_one⟩ x₀.1) := by
    rw [mem_elemAnnihilator_iff, fldIdem_def, locSingle_mul_fldSingle]
  rw [← hann, mem_elemAnnihilator_iff, fldIdem_mul_self] at hmem
  exact fldIdem_ne_zero j hmem

omit [∀ i, IsLocalRing (Rloc i)] in
private lemma locSingle_compressedVertex_eq_iff (hk : k = 1)
    {x₀ y₀ : Ring.nonZeroZeroDivisors (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)} :
    toCompressedVertex (SplitArtinianProd Rloc Kfld)
        ⟨locSingle ⟨0, hk ▸ Nat.zero_lt_one⟩ x₀.1, locSingle_mem_nonZeroZeroDivisors_of_mem x₀.2⟩ =
      toCompressedVertex (SplitArtinianProd Rloc Kfld)
        ⟨locSingle ⟨0, hk ▸ Nat.zero_lt_one⟩ y₀.1, locSingle_mem_nonZeroZeroDivisors_of_mem y₀.2⟩ ↔
      toCompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) x₀ =
        toCompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩) y₀ := by
  rw [toCompressedVertex_eq_iff, toCompressedVertex_eq_iff,
    elemAnnihilator_splitArtinianProd_eq_iff]
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun _ ↦ rfl⟩⟩
  · have hi₀ := h ⟨0, hk ▸ Nat.zero_lt_one⟩
    simpa [fst_locSingle] using hi₀
  · have hii₀ : i = ⟨0, hk ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hii₀
    simpa [fst_locSingle] using h

end CompressedLocalComponents

/-! ### 4. Exact Core-Dominating Characterization and Global Finiteness -/

section CompressedArtinianCount

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
  [∀ j, Field (Kfld j)]

private noncomputable def socleRep (i : Fin k) : Rloc i :=
  Classical.choose (exists_mem_localSocle_ne_zero (R := Rloc i))

private lemma socleRep_spec (i : Fin k) :
    socleRep (Rloc := Rloc) i ∈ localSocle (Rloc i) ∧ socleRep (Rloc := Rloc) i ≠ 0 :=
  Classical.choose_spec (exists_mem_localSocle_ne_zero (R := Rloc i))

private lemma sum_locSingle_socleRep_mem_nonZeroZeroDivisors
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (S : {S : Finset (Fin k) // S.Nonempty}) :
    (∑ i ∈ S.1, locSingle (Kfld := Kfld) i (socleRep (Rloc := Rloc) i)) ∈
      Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
  obtain ⟨i₀, hi₀⟩ := S.2
  refine mem_nonZeroZeroDivisors_of_mem_socleProdSet_of_ne_zero hNR
    (sum_locSingle_mem_socleProdSet fun i _ ↦ (socleRep_spec i).1) fun h0 ↦
      (socleRep_spec (Rloc := Rloc) i₀).2 ?_
  have hc := congrFun (congrArg Prod.fst h0) i₀
  rw [fst_sum_locSingle] at hc
  split_ifs at hc
  exact hc

private noncomputable def socleSupportCompressedFun (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (S : {S : Finset (Fin k) // S.Nonempty}) : socleSupportCompressedSet Rloc Kfld :=
  ⟨toCompressedVertex (SplitArtinianProd Rloc Kfld)
      ⟨_, sum_locSingle_socleRep_mem_nonZeroZeroDivisors (Kfld := Kfld) hNR S⟩,
    ⟨S.1, S.2, socleRep (Rloc := Rloc), fun i _ ↦ socleRep_spec i,
      sum_locSingle_socleRep_mem_nonZeroZeroDivisors (Kfld := Kfld) hNR S, rfl⟩⟩

private lemma socleSupportCompressedFun_injective (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    Function.Injective (socleSupportCompressedFun (Rloc := Rloc) (Kfld := Kfld) hNR) := by
  intro S₁ S₂ h
  have hann := toCompressedVertex_eq_iff.mp (congrArg Subtype.val h)
  have hiff := (elemAnnihilator_socleProdSet_eq_iff
    (sum_locSingle_mem_socleProdSet fun i _ ↦ (socleRep_spec (Rloc := Rloc) i).1)
    (sum_locSingle_mem_socleProdSet fun i _ ↦ (socleRep_spec (Rloc := Rloc) i).1)).mp hann
  refine Subtype.ext (Finset.ext fun i ↦ ?_)
  have hi := hiff i
  rw [fst_sum_locSingle, fst_sum_locSingle] at hi
  split_ifs at hi with hi1 hi2 hi2
  · simp [hi1, hi2]
  · exact False.elim ((socleRep_spec (Rloc := Rloc) i).2 (hi.mpr rfl))
  · exact False.elim ((socleRep_spec (Rloc := Rloc) i).2 (hi.mp rfl))
  · simp [hi1, hi2]

private lemma socleSupportCompressedFun_surjective (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    Function.Surjective (socleSupportCompressedFun (Rloc := Rloc) (Kfld := Kfld) hNR) := by
  rintro ⟨v, hv⟩
  rw [socleSupportCompressedSet_eq_socleProdSet] at hv
  obtain ⟨x, hx_soc, rfl⟩ := hv
  classical
  obtain ⟨_, hx2⟩ := mem_socleProdSet_iff.mp hx_soc
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ x.1.1 i ≠ 0
  have hmem_S : ∀ i : Fin k, i ∈ S ↔ x.1.1 i ≠ 0 := fun i ↦ by simp [S]
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    refine x.2.1 (Prod.ext (funext fun i ↦ ?_) hx2)
    by_contra hne0
    have hiS : i ∈ S := (hmem_S i).mpr hne0
    rw [hEmp] at hiS
    exact Finset.notMem_empty i hiS
  have hval : (socleSupportCompressedFun (Rloc := Rloc) (Kfld := Kfld) hNR ⟨S, hS_ne⟩).1 =
      toCompressedVertex (SplitArtinianProd Rloc Kfld) x := by
    change toCompressedVertex (SplitArtinianProd Rloc Kfld)
        ⟨_, sum_locSingle_socleRep_mem_nonZeroZeroDivisors (Kfld := Kfld) hNR ⟨S, hS_ne⟩⟩ =
      toCompressedVertex (SplitArtinianProd Rloc Kfld) x
    rw [toCompressedVertex_eq_iff]
    have hiff := elemAnnihilator_socleProdSet_eq_iff
      (sum_locSingle_mem_socleProdSet (S := S) (Kfld := Kfld)
        fun i _ ↦ (socleRep_spec (Rloc := Rloc) i).1)
      hx_soc
    rw [hiff]
    intro i
    rw [fst_sum_locSingle]
    split_ifs with hi
    · exact ⟨fun h0 ↦ False.elim ((socleRep_spec (Rloc := Rloc) i).2 h0),
        fun h0 ↦ False.elim ((hmem_S i).mp hi h0)⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      by_contra hne0
      exact hi ((hmem_S i).mpr hne0)
  exact ⟨⟨S, hS_ne⟩, Subtype.ext hval⟩

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, the nonempty subsets of `Fin k` biject onto
`socleSupportCompressedSet Rloc Kfld` via $S \mapsto \bigl[\sum_{i \in S} s_i e_i\bigr]_E$. -/
noncomputable def socleSupportCompressedEquiv (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    {S : Finset (Fin k) // S.Nonempty} ≃ socleSupportCompressedSet Rloc Kfld :=
  Equiv.ofBijective (socleSupportCompressedFun hNR)
    ⟨socleSupportCompressedFun_injective hNR, socleSupportCompressedFun_surjective hNR⟩

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, `socleSupportCompressedSet Rloc Kfld` is finite. -/
theorem finite_socleSupportCompressedSet (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    (socleSupportCompressedSet Rloc Kfld).Finite :=
  Finite.of_equiv _ (socleSupportCompressedEquiv (Kfld := Kfld) hNR)

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, `(socleSupportCompressedSet Rloc Kfld).ncard = 2 ^ k - 1`. -/
theorem ncard_socleSupportCompressedSet (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    (socleSupportCompressedSet Rloc Kfld).ncard = 2 ^ k - 1 := by
  classical
  let E : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  let eE : {S : Finset (Fin k) // S.Nonempty} ≃ E :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_erase.mpr
        ⟨Finset.nonempty_iff_ne_empty.mp S.2, Finset.mem_univ _⟩⟩
      invFun := fun S ↦ ⟨S.1, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard : Fintype.card {S : Finset (Fin k) // S.Nonempty} = 2 ^ k - 1 := by
    rw [Fintype.card_congr eE, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ ∅),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have _ : Finite (socleSupportCompressedSet Rloc Kfld) :=
    (finite_socleSupportCompressedSet (Kfld := Kfld) hNR).to_subtype
  let _ : Fintype (socleSupportCompressedSet Rloc Kfld) := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (socleSupportCompressedEquiv (Kfld := Kfld) hNR), hcard]

private lemma univ_eq_pair_of_enatCard_compressedVertex_eq_two {S : Type*} [CommRing S]
    [IsLocalRing S] [IsArtinianRing S] (hNR : ¬ IsReduced S)
    (hcard : ENat.card (CompressedVertex S) = 2) {u : CompressedVertex S}
    (hus₀ : u ≠ localSocleCompressedVertex hNR) :
    (Set.univ : Set (CompressedVertex S)) = {u, localSocleCompressedVertex hNR} := by
  let s₀ := localSocleCompressedVertex hNR
  have _ : Finite (CompressedVertex S) := ENat.card_lt_top.mp (by rw [hcard]; decide)
  let _ : Fintype (CompressedVertex S) := Fintype.ofFinite _
  have hfcard : Fintype.card (CompressedVertex S) = 2 := by
    have hc : (Fintype.card (CompressedVertex S) : ℕ∞) = 2 := by
      rwa [← ENat.card_eq_coe_fintype_card]
    exact_mod_cast hc
  have hinj : Function.Injective ![u, s₀] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hus₀ hij)
    · exact False.elim (hus₀ hij.symm)
    · rfl
  have hbij : Function.Bijective ![u, s₀] :=
    (Fintype.bijective_iff_injective_and_card ![u, s₀]).mpr
      ⟨hinj, by rw [Fintype.card_fin, hfcard]⟩
  ext w
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  obtain ⟨i, rfl⟩ := hbij.2 w
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma compressedDeltaSet_eq_singleton_of_card_two (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (hk : k = 1) (hcard2 : ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2) :
    ∃ v₀ : CompressedVertex (SplitArtinianProd Rloc Kfld),
      compressedDeltaSet Rloc Kfld = {v₀} := by
  let i₀ : Fin k := ⟨0, hk ▸ Nat.zero_lt_one⟩
  have _ : Nontrivial (CompressedVertex (Rloc i₀)) :=
    (ENat.one_lt_card_iff_nontrivial _).mp (by rw [hcard2]; decide)
  obtain ⟨u, hus₀⟩ := exists_ne (localSocleCompressedVertex (hNR i₀))
  have huniv := univ_eq_pair_of_enatCard_compressedVertex_eq_two (hNR i₀) hcard2 hus₀
  obtain ⟨y₀, rfl⟩ := toCompressedVertex_surjective (Rloc i₀) u
  have hy₀_ne : elemAnnihilator (Rloc i₀) y₀.1 ≠ IsLocalRing.maximalIdeal (Rloc i₀) := fun heq ↦
    hus₀ ((toCompressedVertex_eq_localSocleCompressedVertex_iff (hNR i₀)).mpr
      (annihilator_span_singleton_eq_maximalIdeal_iff.mp heq).1)
  refine ⟨toCompressedVertex _
      ⟨locSingle i₀ y₀.1, locSingle_mem_nonZeroZeroDivisors_of_mem y₀.2⟩,
    Set.Subset.antisymm ?_ ?_⟩
  · rintro v ⟨hk', _, x₀, hx₀_ne, rfl⟩
    have hk_eq : hk' = hk := Subsingleton.elim _ _
    cases hk_eq
    rw [Set.mem_singleton_iff, locSingle_compressedVertex_eq_iff hk]
    have hx₀_nsoc : toCompressedVertex (Rloc i₀) x₀ ≠ localSocleCompressedVertex (hNR i₀) := by
      rw [ne_eq, toCompressedVertex_eq_localSocleCompressedVertex_iff (hNR i₀)]
      exact fun hsoc ↦ hx₀_ne
        (annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hsoc, x₀.2.1⟩)
    have hmem : toCompressedVertex (Rloc i₀) x₀ ∈
        ({toCompressedVertex (Rloc i₀) y₀, localSocleCompressedVertex (hNR i₀)} :
          Set (CompressedVertex (Rloc i₀))) := huniv ▸ Set.mem_univ _
    exact hmem.resolve_right hx₀_nsoc
  · rw [Set.singleton_subset_iff, mem_compressedDeltaSet_iff]
    exact ⟨hk, hcard2, y₀, hy₀_ne, rfl⟩

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, `compressedDeltaSet Rloc Kfld` is finite. -/
theorem finite_compressedDeltaSet (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    (compressedDeltaSet Rloc Kfld).Finite := by
  by_cases h : ∃ hk : k = 1,
      ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2
  · obtain ⟨hk, hcard2⟩ := h
    obtain ⟨v₀, hv₀⟩ :=
      compressedDeltaSet_eq_singleton_of_card_two (Kfld := Kfld) hNR hk hcard2
    rw [hv₀]
    exact Set.finite_singleton v₀
  · have hemp : compressedDeltaSet Rloc Kfld = ∅ := by
      ext v
      rw [mem_compressedDeltaSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hk, hcard2, -⟩
      exact h ⟨hk, hcard2⟩
    rw [hemp]
    exact Set.finite_empty

/-- Under `∀ i, ¬ IsReduced (Rloc i)`,
`(compressedDeltaSet Rloc Kfld).ncard = compressedDelta Rloc`. -/
theorem ncard_compressedDeltaSet (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    (compressedDeltaSet Rloc Kfld).ncard = compressedDelta Rloc := by
  by_cases h : ∃ hk : k = 1,
      ENat.card (CompressedVertex (Rloc ⟨0, hk ▸ Nat.zero_lt_one⟩)) = 2
  · obtain ⟨hk, hcard2⟩ := h
    obtain ⟨v₀, hv₀⟩ :=
      compressedDeltaSet_eq_singleton_of_card_two (Kfld := Kfld) hNR hk hcard2
    rw [hv₀, Set.ncard_singleton, compressedDelta_eq_one_iff.mpr ⟨hk, hcard2⟩]
  · have hdelta : compressedDelta Rloc = 0 := by
      have hle := compressedDelta_le_one Rloc
      have hne1 : compressedDelta Rloc ≠ 1 := mt compressedDelta_eq_one_iff.mp h
      omega
    have hemp : compressedDeltaSet Rloc Kfld = ∅ := by
      ext v
      rw [mem_compressedDeltaSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hk, hcard2, -⟩
      exact h ⟨hk, hcard2⟩
    rw [hemp, Set.ncard_empty, hdelta]

private lemma eq_locSingle_of_mem_nilradical_of_k_eq_one (hk : k = 1)
    {x : SplitArtinianProd Rloc Kfld} (hx : x ∈ nilradical (SplitArtinianProd Rloc Kfld)) :
    x = locSingle ⟨0, hk ▸ Nat.zero_lt_one⟩ (x.1 ⟨0, hk ▸ Nat.zero_lt_one⟩) := by
  let i₀ : Fin k := ⟨0, hk ▸ Nat.zero_lt_one⟩
  obtain ⟨_, hx2⟩ := mem_nilradical_splitArtinianProd_iff.mp hx
  refine Prod.ext (funext fun i ↦ ?_) (hx2.trans (snd_locSingle i₀ _).symm)
  have hii₀ : i = i₀ := Fin.ext (by omega)
  subst hii₀
  exact (Pi.single_eq_same i₀ (x.1 i₀)).symm

/-- Exact characterization of the core-dominating vertex set $D(\Gamma_E(R))$ on
`SplitArtinianProd Rloc Kfld` under non-reduced local factors and `1 ≤ k ∨ 2 ≤ m`. -/
theorem coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m) :
    coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) =
      socleSupportCompressedSet Rloc Kfld ∪ fieldIdemCompressedSet Rloc Kfld ∪
        compressedDeltaSet Rloc Kfld := by
  refine Set.Subset.antisymm ?_ ?_
  · intro v hvD
    have hvC : v ∈ graphCore (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
      coreDominatingSet_compressedZeroDivisorGraph_subset_graphCore _ hvD
    rw [graphCore_compressedZeroDivisorGraph_eq_image] at hvC
    obtain ⟨x, hxC, rfl⟩ := hvC
    rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR x).mp hxC with
      hx_nil | ⟨j, c, hx_eq⟩
    · by_cases hall_soc : ∀ i : Fin k, x.1.1 i ∈ localSocle (Rloc i)
      · refine Or.inl (Or.inl ?_)
        rw [socleSupportCompressedSet_eq_socleProdSet]
        exact ⟨x, mem_socleProdSet_iff.mpr
          ⟨hall_soc, (mem_nilradical_splitArtinianProd_iff.mp hx_nil).2⟩, rfl⟩
      · push Not at hall_soc
        obtain ⟨i, hxi_nsoc⟩ := hall_soc
        by_cases hk1 : k = 1
        · refine Or.inr ?_
          let i₀ : Fin k := ⟨0, hk1 ▸ Nat.zero_lt_one⟩
          have hii₀ : i = i₀ := Fin.ext (by omega)
          subst hii₀
          have hx_single : x.1 = locSingle i₀ (x.1.1 i₀) :=
            eq_locSingle_of_mem_nilradical_of_k_eq_one hk1 hx_nil
          have hxi₀_ne0 : x.1.1 i₀ ≠ 0 :=
            fun h0 ↦ x.2.1 (by rw [hx_single, h0, locSingle_zero])
          have hxi₀_max : x.1.1 i₀ ∈ IsLocalRing.maximalIdeal (Rloc i₀) :=
            (mem_nilradical_splitArtinianProd_iff.mp hx_nil).1 i₀
          have hxi₀_zd : x.1.1 i₀ ∈ Ring.nonZeroZeroDivisors (Rloc i₀) := by
            rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
            exact ⟨hxi₀_max, hxi₀_ne0⟩
          let x₀ : Ring.nonZeroZeroDivisors (Rloc i₀) := ⟨x.1.1 i₀, hxi₀_zd⟩
          have hx₀_ann_ne : elemAnnihilator (Rloc i₀) x₀.1 ≠
              IsLocalRing.maximalIdeal (Rloc i₀) := fun heq ↦
            hxi_nsoc (annihilator_span_singleton_eq_maximalIdeal_iff.mp heq).1
          have hx₀_nsoc_v : toCompressedVertex (Rloc i₀) x₀ ≠
              localSocleCompressedVertex (hNR i₀) :=
            mt (toCompressedVertex_eq_localSocleCompressedVertex_iff (hNR i₀)).mp hxi_nsoc
          have hx₀_univ : toCompressedVertex (Rloc i₀) x₀ ∈
              (compressedZeroDivisorGraph (Rloc i₀)).universalVerts := by
            intro w₀ hw₀_ne
            induction w₀ using CompressedVertex.ind with | mk y₀ =>
            let y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
              ⟨locSingle i₀ y₀.1, locSingle_mem_nonZeroZeroDivisors_of_mem y₀.2⟩
            have hy₀_max : y₀.1 ∈ IsLocalRing.maximalIdeal (Rloc i₀) :=
              (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset y₀.2).1
            have hyC : toCompressedVertex _ y ∈
                graphCore (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
              toCompressedVertex_mem_graphCore_iff.mpr
                (mem_graphCore_of_mem_nilradical_splitArtinianProd
                  (locSingle_mem_nilradical hy₀_max))
            have hx_eq_mk : x = ⟨locSingle i₀ x₀.1,
                locSingle_mem_nonZeroZeroDivisors_of_mem x₀.2⟩ := Subtype.ext hx_single
            have hyx_ne : toCompressedVertex _ y ≠ toCompressedVertex _ x := by
              rw [hx_eq_mk, ne_eq, locSingle_compressedVertex_eq_iff hk1]
              exact hw₀_ne.symm
            have hadj := compressedZeroDivisorGraph_adj_mk.mp
              (mem_coreDominatingSet_iff.mp hvD _ hyC hyx_ne)
            have hmul0 : x₀.1 * y₀.1 = 0 := by
              have hm : x.1 * locSingle i₀ y₀.1 = 0 := hadj.2
              rw [hx_single, locSingle_mul_locSingle_same, locSingle_eq_zero_iff] at hm
              exact hm
            exact compressedZeroDivisorGraph_adj_mk_iff_ne.mpr ⟨hw₀_ne, hmul0⟩
          have hcard2 := enatCard_compressedVertex_eq_two_of_mem_universalVerts_ne_localSocle
            (hNR i₀) hx₀_univ hx₀_nsoc_v
          exact ⟨hk1, hcard2, x₀, hx₀_ann_ne,
            congrArg (toCompressedVertex _) (Subtype.ext hx_single)⟩
        · exfalso
          have hk2 : 2 ≤ k := by have := i.isLt; omega
          rw [mem_localSocle_iff_mul_right] at hxi_nsoc
          push Not at hxi_nsoc
          obtain ⟨yi, hyi_max, hxiyi_ne0⟩ := hxi_nsoc
          have hyi_ne0 : yi ≠ 0 := fun h0 ↦ hxiyi_ne0 (by rw [h0, mul_zero])
          have hex_l : ∃ l : Fin k, l ≠ i := by
            by_cases hi0 : i.1 = 0
            · exact ⟨⟨1, hk2⟩, fun h ↦ by
                have hv : (1 : ℕ) = i.1 := congrArg Fin.val h
                omega⟩
            · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
          obtain ⟨l, hli⟩ := hex_l
          by_cases hxl : x.1.1 l = 0
          · obtain ⟨sl, hsl_soc, hsl_ne0⟩ := exists_mem_localSocle_ne_zero (R := Rloc l)
            let y₀ : SplitArtinianProd Rloc Kfld := locSingle i yi + locSingle l sl
            have hy₀_nil : y₀ ∈ nilradical (SplitArtinianProd Rloc Kfld) :=
              Ideal.add_mem _ (locSingle_mem_nilradical hyi_max)
                (locSingle_mem_nilradical (localSocle_le_maximalIdeal (hNR l) hsl_soc))
            have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦ hyi_ne0 <| by
              have hc := congrFun (congrArg Prod.fst h0) i
              simpa [y₀, fst_locSingle, Pi.single_eq_of_ne hli.symm] using hc
            have hy₀_zd : y₀ ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
              have hmem_z : y₀ ∈ Ring.zeroDivisors (SplitArtinianProd Rloc Kfld) := by
                rw [mem_zeroDivisors_splitArtinianProd_iff]
                exact ⟨Sum.inl i, inl_mem_nonUnitSupport_iff.mpr
                  ((mem_nilradical_splitArtinianProd_iff.mp hy₀_nil).1 i)⟩
              rw [Ring.nonZeroZeroDivisors_eq_diff_zero]
              exact ⟨hmem_z, hy₀_ne0⟩
            let y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := ⟨y₀, hy₀_zd⟩
            have hyC : toCompressedVertex _ y ∈
                graphCore (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
              toCompressedVertex_mem_graphCore_iff.mpr
                (mem_graphCore_of_mem_nilradical_splitArtinianProd hy₀_nil)
            have hyx_ne : toCompressedVertex _ y ≠ toCompressedVertex _ x := by
              rw [ne_eq, toCompressedVertex_eq_iff]
              intro hann
              have hmem_x : locSingle (Kfld := Kfld) l 1 ∈ elemAnnihilator _ x.1 := by
                rw [mem_elemAnnihilator_iff, mul_locSingle, hxl, zero_mul, locSingle_zero]
              rw [← hann, mem_elemAnnihilator_iff] at hmem_x
              change (locSingle i yi + locSingle l sl) * locSingle l 1 = 0 at hmem_x
              rw [add_mul, locSingle_mul_locSingle_of_ne hli.symm, zero_add,
                locSingle_mul_locSingle_same, mul_one, locSingle_eq_zero_iff] at hmem_x
              exact hsl_ne0 hmem_x
            have hadj := compressedZeroDivisorGraph_adj_mk.mp
              (mem_coreDominatingSet_iff.mp hvD _ hyC hyx_ne)
            have hmul : x.1 * y₀ = locSingle i (x.1.1 i * yi) := by
              change x.1 * (locSingle i yi + locSingle l sl) = _
              rw [mul_add, mul_locSingle, mul_locSingle, hxl, zero_mul, locSingle_zero, add_zero]
            have hmul0 : x.1 * y₀ = 0 := hadj.2
            rw [hmul, locSingle_eq_zero_iff] at hmul0
            exact hxiyi_ne0 hmul0
          · let y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
              ⟨locSingle i yi, locSingle_mem_nonZeroZeroDivisors hyi_max hyi_ne0⟩
            have hyC : toCompressedVertex _ y ∈
                graphCore (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
              toCompressedVertex_mem_graphCore_iff.mpr
                (mem_graphCore_of_mem_nilradical_splitArtinianProd
                  (locSingle_mem_nilradical hyi_max))
            have hyx_ne : toCompressedVertex _ y ≠ toCompressedVertex _ x := by
              rw [ne_eq, toCompressedVertex_eq_iff]
              intro hann
              have hmem_y : locSingle (Kfld := Kfld) l 1 ∈ elemAnnihilator _ y.1 := by
                change locSingle l 1 ∈ elemAnnihilator _ (locSingle i yi)
                rw [mem_elemAnnihilator_iff, locSingle_mul_locSingle_of_ne hli.symm]
              rw [hann, mem_elemAnnihilator_iff, mul_locSingle, mul_one,
                locSingle_eq_zero_iff] at hmem_y
              exact hxl hmem_y
            have hadj := compressedZeroDivisorGraph_adj_mk.mp
              (mem_coreDominatingSet_iff.mp hvD _ hyC hyx_ne)
            have hmul0 : x.1 * locSingle i yi = 0 := hadj.2
            rw [mul_locSingle, locSingle_eq_zero_iff] at hmul0
            exact hxiyi_ne0 hmul0
    · refine Or.inl (Or.inr ⟨j, fldIdem_mem_nonZeroZeroDivisors hNF j, ?_⟩)
      rw [toCompressedVertex_eq_iff, hx_eq]
      exact elemAnnihilator_fldSingle_eq_fldIdem j c
  · intro v hv
    rw [mem_coreDominatingSet_iff]
    intro w hwC hwv
    rw [graphCore_compressedZeroDivisorGraph_eq_image] at hwC
    obtain ⟨y, hyC, rfl⟩ := hwC
    rcases hv with (hv₁ | hv₂) | hv₃
    · rw [socleSupportCompressedSet_eq_socleProdSet] at hv₁
      obtain ⟨x, hx_soc, rfl⟩ := hv₁
      exact compressedZeroDivisorGraph_adj_mk_iff_ne.mpr
        ⟨hwv.symm, mul_eq_zero_of_mem_socleProdSet_of_mem_graphCore hNR hx_soc hyC⟩
    · obtain ⟨j, hj, rfl⟩ := hv₂
      refine compressedZeroDivisorGraph_adj_mk_iff_ne.mpr ⟨hwv.symm, ?_⟩
      change fldIdem j * y.1 = 0
      rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR y).mp hyC with
        hy_nil | ⟨j', c', hy_eq⟩
      · rw [fldIdem_mul, (mem_nilradical_splitArtinianProd_iff.mp hy_nil).2, Pi.zero_apply,
          fldSingle_zero]
      · by_cases hjj' : j = j'
        · subst hjj'
          exfalso
          apply hwv
          rw [toCompressedVertex_eq_iff, hy_eq]
          exact elemAnnihilator_fldSingle_eq_fldIdem j c'
        · rw [hy_eq, fldIdem_def, fldSingle_mul_fldSingle_of_ne hjj']
    · obtain ⟨hk, hcard2, x₀, hx₀_ne, rfl⟩ := hv₃
      let i₀ : Fin k := ⟨0, hk ▸ Nat.zero_lt_one⟩
      refine compressedZeroDivisorGraph_adj_mk_iff_ne.mpr ⟨hwv.symm, ?_⟩
      change locSingle i₀ x₀.1 * y.1 = 0
      rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR y).mp hyC with
        hy_nil | ⟨j', c', hy_eq⟩
      · have hy_single : y.1 = locSingle i₀ (y.1.1 i₀) :=
          eq_locSingle_of_mem_nilradical_of_k_eq_one hk hy_nil
        have hyi₀_ne0 : y.1.1 i₀ ≠ 0 :=
          fun h0 ↦ y.2.1 (by rw [hy_single, h0, locSingle_zero])
        have hyi₀_max : y.1.1 i₀ ∈ IsLocalRing.maximalIdeal (Rloc i₀) :=
          (mem_nilradical_splitArtinianProd_iff.mp hy_nil).1 i₀
        have hyi₀_zd : y.1.1 i₀ ∈ Ring.nonZeroZeroDivisors (Rloc i₀) := by
          rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
          exact ⟨hyi₀_max, hyi₀_ne0⟩
        let y₀ : Ring.nonZeroZeroDivisors (Rloc i₀) := ⟨y.1.1 i₀, hyi₀_zd⟩
        have hy_mk : y = ⟨locSingle i₀ y₀.1, locSingle_mem_nonZeroZeroDivisors_of_mem y₀.2⟩ :=
          Subtype.ext hy_single
        have hy₀x₀_ne :
            toCompressedVertex (Rloc i₀) y₀ ≠ toCompressedVertex (Rloc i₀) x₀ := by
          rw [hy_mk] at hwv
          exact (locSingle_compressedVertex_eq_iff hk).not.mp hwv
        have hx₀_nsoc :
            toCompressedVertex (Rloc i₀) x₀ ≠ localSocleCompressedVertex (hNR i₀) := by
          rw [ne_eq, toCompressedVertex_eq_localSocleCompressedVertex_iff (hNR i₀)]
          exact fun hsoc ↦ hx₀_ne
            (annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hsoc, x₀.2.1⟩)
        have huniv :=
          univ_eq_pair_of_enatCard_compressedVertex_eq_two (hNR i₀) hcard2 hx₀_nsoc
        have hy₀_mem : toCompressedVertex (Rloc i₀) y₀ ∈
            ({toCompressedVertex (Rloc i₀) x₀, localSocleCompressedVertex (hNR i₀)} :
              Set (CompressedVertex (Rloc i₀))) := huniv ▸ Set.mem_univ _
        have hy₀_soc : y₀.1 ∈ localSocle (Rloc i₀) :=
          (toCompressedVertex_eq_localSocleCompressedVertex_iff (hNR i₀)).mp
            (hy₀_mem.resolve_left hy₀x₀_ne)
        have hx₀_max : x₀.1 ∈ IsLocalRing.maximalIdeal (Rloc i₀) :=
          (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset x₀.2).1
        rw [hy_single, locSingle_mul_locSingle_same,
          mem_localSocle_iff.mp hy₀_soc x₀.1 hx₀_max, locSingle_zero]
      · rw [hy_eq, locSingle_mul_fldSingle]

/-- On `SplitArtinianProd Rloc Kfld` with non-reduced local factors,
`coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))` is finite. -/
theorem finite_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))).Finite := by
  by_cases hNF : 1 ≤ k ∨ 2 ≤ m
  · rw [coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd hNR hNF]
    exact ((finite_socleSupportCompressedSet hNR).union finite_fieldIdemCompressedSet).union
      (finite_compressedDeltaSet hNR)
  · have _ : IsEmpty (Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)) :=
      ⟨fun x ↦ hNF (one_le_or_two_le_of_mem_nonZeroZeroDivisors hNR x)⟩
    exact Set.toFinite _

/-- Exact `Set.ncard` formula $|D(\Gamma_E(R))| = 2^k - 1 + m + \delta$ on
`SplitArtinianProd Rloc Kfld`. -/
theorem ncard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m) :
    (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))).ncard =
      2 ^ k - 1 + m + compressedDelta Rloc := by
  have hdisj12 : Disjoint (socleSupportCompressedSet Rloc Kfld)
      (fieldIdemCompressedSet Rloc Kfld) := disjoint_socleSupport_fieldIdem
  have hdisj12_3 : Disjoint
      (socleSupportCompressedSet Rloc Kfld ∪ fieldIdemCompressedSet Rloc Kfld)
      (compressedDeltaSet Rloc Kfld) :=
    Disjoint.union_left disjoint_socleSupport_compressedDelta disjoint_fieldIdem_compressedDelta
  have hf1 := finite_socleSupportCompressedSet (Kfld := Kfld) hNR
  have hf2 := finite_fieldIdemCompressedSet (Rloc := Rloc) (Kfld := Kfld)
  have hf3 := finite_compressedDeltaSet (Kfld := Kfld) hNR
  rw [coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd hNR hNF,
    Set.ncard_union_eq hdisj12_3 (hf1.union hf2) hf3,
    Set.ncard_union_eq hdisj12 hf1 hf2,
    ncard_socleSupportCompressedSet hNR, ncard_fieldIdemCompressedSet hNF,
    ncard_compressedDeltaSet hNR]

/-- Exact `ENat.card` formula $|D(\Gamma_E(R))| = 2^k - 1 + m + \delta$ on
`SplitArtinianProd Rloc Kfld`. -/
theorem enatCard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m) :
    ENat.card (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) =
      ((2 ^ k - 1 + m + compressedDelta Rloc : ℕ) : ℕ∞) := by
  have hfin := finite_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd
    (Kfld := Kfld) hNR
  have _ : Finite (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :=
    hfin.to_subtype
  have hlt : ENat.card
      (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) < ⊤ :=
    ENat.card_lt_top_of_finite
  rw [← ENat.natCast_toNat_eq_self.mpr hlt.ne, ENat.toNat_card, Nat.card_coe_set_eq,
    ncard_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd hNR hNF]

end CompressedArtinianCount

section GlobalCompressedFiniteness

/-- For every commutative Artinian ring `R`, the core-dominating vertex set $D(\Gamma_E(R))$ is
finite. -/
theorem finite_coreDominatingSet_compressedZeroDivisorGraph (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    (coreDominatingSet (compressedZeroDivisorGraph R)).Finite := by
  obtain ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨e⟩⟩ :=
    exists_splitArtinianProd_ringEquiv R
  have _ : Finite (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :=
    (finite_coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd hNR).to_subtype
  exact Finite.of_equiv _ (coreDominatingSetEquivOfIso (compressedZeroDivisorGraphIso e)).symm

/-- For every commutative Artinian ring `R`,
`ENat.card (coreDominatingSet (compressedZeroDivisorGraph R))` is finite (`≠ ⊤`). -/
theorem enatCard_coreDominatingSet_compressedZeroDivisorGraph_ne_top (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    ENat.card (coreDominatingSet (compressedZeroDivisorGraph R)) ≠ ⊤ := by
  have _ : Finite (coreDominatingSet (compressedZeroDivisorGraph R)) :=
    (finite_coreDominatingSet_compressedZeroDivisorGraph R).to_subtype
  exact ENat.card_lt_top_of_finite.ne

end GlobalCompressedFiniteness

end Papers.arxiv_2609_36021
