module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Jie Wang, "Note on unique
   representation bases", arXiv:2602.07743, https://arxiv.org/abs/2602.07743, DOI:
   https://doi.org/10.1016/j.disc.2026.115243. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BoseSidon

/-!
# Definitions, Representation Counts, and Growth Constants for Unique Representation Bases

This module formalizes the foundational definitions, basic cardinality/Sidon properties, open
problems, growth constants, and Erdős–Turán asymptotic upper-bound infrastructure for unique
representation bases of $\mathbb{Z}$ from Section 1 of Yuchen Ding and Jie Wang,
*Note on unique representation bases* (`arXiv:2602.07743`,
`Ding-Wang-unique-basis.tex`):

1. **Representation pairs, counts, and unique representation bases**: the ordered sumset pairs
   `repPairs A n`, the extended representation count `repCount A n : ℕ∞`, equivalence with
   `Set.IsAddSidon`, finite-set evaluation, and `IsUniqueRepBasis A` together with infinite-set
   necessity and concrete small witnesses (`isAddSidon_pair_neg_one_one`,
   `not_isAddSidon_triple_witness`).
2. **Symmetric interval counting**: `symmIntervalSet A x` and `symmIntervalCount A x` modeling
   $A(-x, x) = |A \cap [-x, x]|$, with monotonicity, floor reduction, and finite-set bounds.
3. **Open problems, growth constants, and conjecture**: `nathansonProblem1`, `chenProblem2`,
   `chenProblem3`, `denseUniqueRepBases` ($\mathscr{A}$), `growthConst` ($c_A$), `supGrowthConst`
   ($c_{\mathscr{A}}$), and `dingWangConjecture` ($c_{\mathscr{A}} = \sqrt{2}$).
4. **Upper bound and `limsup`/`sSup` API**: the extremal Sidon bound
   `symmIntervalCount_le_maxSidonCard`, boundedness/coboundedness of $A(-x, x)/\sqrt{x}$, and the
   universal upper bounds $c_A \le \sqrt{2}$ and $c_{\mathscr{A}} \le \sqrt{2}$.

All declarations live inside `namespace Papers.arxiv_2602_07743`.

## Main declarations

* `repPairs`, `repPairs_def`, `mem_repPairs_iff`, `repPairs_mono`, `repCount`, `repCount_def`,
  `repCount_mono`, `one_le_repCount_iff`, `repCount_le_one_iff`, `repCount_eq_one_iff`,
  `repCount_empty`, `repCount_univ`, `repCount_coe_finset`, `isAddSidon_iff_forall_repCount_le_one`,
  `repCount_le_one_of_isAddSidon`, `repCount_coe_finset_le_one_iff`:
  ordered pair representation counts $r_A(n)$ in $\mathbb{N}\cup\{\infty\}$.
* `IsUniqueRepBasis`, `isUniqueRepBasis_def`, `isUniqueRepBasis_iff`,
  `isUniqueRepBasis_iff_isAddSidon_and_exists`, `IsUniqueRepBasis.isAddSidon`,
  `IsUniqueRepBasis.infinite`, `not_isUniqueRepBasis_coe_finset`, `not_isUniqueRepBasis_univ`,
  `isAddSidon_pair_neg_one_one`, `not_isAddSidon_triple_witness`: unique representation bases of
  $\mathbb{Z}$ and witnesses.
* `symmIntervalSet`, `symmIntervalSet_def`, `mem_symmIntervalSet_iff`, `finite_symmIntervalSet`,
  `symmIntervalSet_mono_set`, `symmIntervalSet_mono_radius`, `symmIntervalSet_eq_floor`,
  `coe_finset_subset_symmIntervalSet`, `symmIntervalCount`, `symmIntervalCount_def`,
  `symmIntervalCount_empty`, `symmIntervalCount_of_neg`, `symmIntervalCount_mono_set`,
  `symmIntervalCount_mono_radius`, `symmIntervalCount_eq_floor`, `card_le_symmIntervalCount`,
  `card_symmIntervalCount_of_coe_finset`, `symmIntervalCount_coe_finset_le`: symmetric interval
  count $A(-x, x)$.
* `nathansonProblem1`, `nathansonProblem1_def`, `chenProblem2`, `chenProblem2_def`,
  `chenProblem2_iff_infinite`, `chenProblem3`, `chenProblem3_def`, `denseUniqueRepBases`,
  `denseUniqueRepBases_def`, `mem_denseUniqueRepBases_iff`, `mem_denseUniqueRepBases_iff_le`,
  `growthConst`, `growthConst_def`, `supGrowthConst`, `supGrowthConst_def`, `dingWangConjecture`,
  `dingWangConjecture_def`: problems, $\mathscr{A}$, $c_A$, $c_{\mathscr{A}}$, and conjecture.
* `symmIntervalCount_le_maxSidonCard`, `symmIntervalCount_div_sqrt_nonneg`,
  `isBoundedUnder_symmIntervalCount_div_sqrt`, `isCoboundedUnder_symmIntervalCount_div_sqrt`,
  `growthConst_le_sqrt_two_of_isAddSidon`, `growthConst_le_sqrt_two`, `growthConst_coe_finset`,
  `bddAbove_growthConst_image`, `supGrowthConst_le_sqrt_two`,
  `le_growthConst_of_frequently_le`, `le_supGrowthConst`: Sidon upper bound and `limsup`/`sSup`
  bounds.

## Source correspondence

Section 1 of `Ding-Wang-unique-basis.tex`:
* `r_A(n)` and unique representation bases (lines 120–123):
  `repPairs`, `repCount`, `IsUniqueRepBasis`
* `A(-x, x)` (lines 106, 126): `symmIntervalSet`, `symmIntervalCount`
* `\label{problem1}`: `nathansonProblem1`
* `\label{problem2}`: `chenProblem2`, `chenProblem2_iff_infinite`
* `\label{problem3}`: `chenProblem3`
* `\label{eq-0204-2}`: `denseUniqueRepBases`, `growthConst`, `supGrowthConst`
* Sidon upper bound (lines 161–168): `symmIntervalCount_le_maxSidonCard`,
  `growthConst_le_sqrt_two`, `supGrowthConst_le_sqrt_two`
* Conjecture (line 177): `dingWangConjecture`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07743

open Filter Finset PaperLib
open scoped Topology

/-! ### 1. Representation pairs, counts, and unique representation bases -/

section RepCount

/-- Ordered representation pairs `(a, b) ∈ A × A` with `a ≤ b` and `a + b = n`. -/
def repPairs (A : Set ℤ) (n : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}

/-- Definitional unfolding of `repPairs`. -/
theorem repPairs_def (A : Set ℤ) (n : ℤ) :
    repPairs A n = {p : ℤ × ℤ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n} :=
  rfl

/-- Membership characterization for `repPairs`. -/
@[simp, grind =]
theorem mem_repPairs_iff {A : Set ℤ} {n : ℤ} {p : ℤ × ℤ} :
    p ∈ repPairs A n ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n :=
  Iff.rfl

/-- Monotonicity of `repPairs` under set inclusion. -/
theorem repPairs_mono {A B : Set ℤ} (hAB : A ⊆ B) (n : ℤ) :
    repPairs A n ⊆ repPairs B n :=
  fun _ hp ↦ ⟨hAB hp.1, hAB hp.2.1, hp.2.2⟩

/-- Extended representation count $r_A(n) = \#\{(a, a') \in A^2 : a \le a',\, a + a' = n\}$ in
`ℕ∞`. -/
noncomputable def repCount (A : Set ℤ) (n : ℤ) : ℕ∞ :=
  (repPairs A n).encard

/-- Definitional unfolding of `repCount`. -/
theorem repCount_def (A : Set ℤ) (n : ℤ) :
    repCount A n = (repPairs A n).encard :=
  rfl

/-- Monotonicity of `repCount` under set inclusion. -/
theorem repCount_mono {A B : Set ℤ} (hAB : A ⊆ B) (n : ℤ) :
    repCount A n ≤ repCount B n :=
  Set.encard_le_encard (repPairs_mono hAB n)

/-- Characterization of `1 ≤ repCount A n` by existence of an ordered representation. -/
theorem one_le_repCount_iff {A : Set ℤ} {n : ℤ} :
    1 ≤ repCount A n ↔ ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧ a + b = n := by
  rw [repCount_def, Set.one_le_encard_iff_nonempty]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2.1, hp.2.2.2⟩,
    fun ⟨a, ha, b, hb, hab, hsum⟩ ↦ ⟨(a, b), ha, hb, hab, hsum⟩⟩

/-- Characterization of `repCount A n ≤ 1` by uniqueness of ordered representations. -/
theorem repCount_le_one_iff {A : Set ℤ} {n : ℤ} :
    repCount A n ≤ 1 ↔
      ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a + b = n →
        ∀ c ∈ A, ∀ d ∈ A, c ≤ d → c + d = n → a = c ∧ b = d := by
  rw [repCount_def, Set.encard_le_one_iff]
  refine ⟨fun h a ha b hb hab hsum c hc d hd hcd hsum' ↦ ?_,
    fun h p q hp hq ↦ ?_⟩
  · have heq := h (a, b) (c, d) ⟨ha, hb, hab, hsum⟩ ⟨hc, hd, hcd, hsum'⟩
    exact Prod.ext_iff.mp heq
  · exact Prod.ext_iff.mpr (h p.1 hp.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2
      q.1 hq.1 q.2 hq.2.1 hq.2.2.1 hq.2.2.2)

/-- Characterization of `repCount A n = 1` by existence and uniqueness of an ordered
representation. -/
theorem repCount_eq_one_iff {A : Set ℤ} {n : ℤ} :
    repCount A n = 1 ↔
      (∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧ a + b = n) ∧
        ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a + b = n →
          ∀ c ∈ A, ∀ d ∈ A, c ≤ d → c + d = n → a = c ∧ b = d := by
  rw [le_antisymm_iff, and_comm, one_le_repCount_iff, repCount_le_one_iff]

/-- The empty set has zero representations for every integer. -/
@[simp, grind =]
theorem repCount_empty (n : ℤ) : repCount (∅ : Set ℤ) n = 0 := by
  have hempty : repPairs (∅ : Set ℤ) n = ∅ := by
    ext p
    simp
  rw [repCount_def, hempty, Set.encard_empty]

/-- Every integer has infinitely many ordered representations in `Set.univ`. -/
theorem repCount_univ (n : ℤ) : repCount (Set.univ : Set ℤ) n = ⊤ := by
  rw [repCount_def]
  apply Set.Infinite.encard_eq
  let f : ℕ → ℤ × ℤ := fun k ↦ (-((k : ℤ) + n.natAbs), n + ((k : ℤ) + n.natAbs))
  have hf_mem : ∀ k : ℕ, f k ∈ repPairs (Set.univ : Set ℤ) n := by
    intro k
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
    · dsimp only [f]
      have hle : -n ≤ (n.natAbs : ℤ) := by
        simpa [Int.natAbs_neg] using Int.le_natAbs (a := -n)
      omega
    · dsimp only [f]
      ring
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h1 := (Prod.ext_iff.mp h).1
    dsimp only [f] at h1
    omega
  exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)

/-- Representation count of a coerced `Finset ℤ` equals the filtered cardinality on `S ×ˢ S`. -/
theorem repCount_coe_finset (S : Finset ℤ) (n : ℤ) :
    repCount (S : Set ℤ) n =
      (#(Finset.filter (fun p : ℤ × ℤ ↦ p.1 ≤ p.2 ∧ p.1 + p.2 = n) (S ×ˢ S)) : ℕ∞) := by
  have hcoe :
      ((Finset.filter (fun p : ℤ × ℤ ↦ p.1 ≤ p.2 ∧ p.1 + p.2 = n) (S ×ˢ S) :
        Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) = repPairs (S : Set ℤ) n := by
    ext p
    simp [Finset.mem_product, mem_repPairs_iff, and_assoc]
  rw [repCount_def, ← hcoe, Set.encard_coe_eq_coe_finsetCard]

/-- A subset of `ℤ` is an additive Sidon set if and only if every integer has at most one ordered
representation. -/
theorem isAddSidon_iff_forall_repCount_le_one {A : Set ℤ} :
    A.IsAddSidon ↔ ∀ n : ℤ, repCount A n ≤ 1 := by
  rw [Set.isAddSidon_iff]
  simp_rw [repCount_le_one_iff]
  refine ⟨fun h n a ha b hb hab hsum c hc d hd hcd hsum' ↦ ?_,
    fun h a ha b hb c hc d hd hsum ↦ ?_⟩
  · rcases h ha hb hc hd (hsum.trans hsum'.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · omega
  · rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · obtain ⟨rfl, rfl⟩ := h (a + b) a ha b hb hab rfl c hc d hd hcd hsum.symm
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ :=
        h (a + b) a ha b hb hab rfl d hd c hc hdc (by rw [add_comm d c, ← hsum])
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ :=
        h (b + a) b hb a ha hba rfl c hc d hd hcd (by rw [add_comm b a, hsum])
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ :=
        h (b + a) b hb a ha hba rfl d hd c hc hdc (by rw [add_comm b a, hsum, add_comm c d])
      exact Or.inl ⟨rfl, rfl⟩

/-- Every additive Sidon subset of `ℤ` satisfies `repCount A n ≤ 1` for all `n`. -/
theorem repCount_le_one_of_isAddSidon {A : Set ℤ} (hA : A.IsAddSidon) (n : ℤ) :
    repCount A n ≤ 1 :=
  isAddSidon_iff_forall_repCount_le_one.mp hA n

/-- Finite-set criterion for `repCount (S : Set ℤ) n ≤ 1`. -/
theorem repCount_coe_finset_le_one_iff (S : Finset ℤ) (n : ℤ) :
    repCount (S : Set ℤ) n ≤ 1 ↔
      #(Finset.filter (fun p : ℤ × ℤ ↦ p.1 ≤ p.2 ∧ p.1 + p.2 = n) (S ×ˢ S)) ≤ 1 := by
  rw [repCount_coe_finset, ← Nat.cast_one, Nat.cast_le]

/-- A subset `A ⊆ ℤ` is a *unique representation basis* for `ℤ` if `repCount A n = 1` for every
`n : ℤ`. -/
def IsUniqueRepBasis (A : Set ℤ) : Prop :=
  ∀ n : ℤ, repCount A n = 1

/-- Definitional unfolding of `IsUniqueRepBasis`. -/
theorem isUniqueRepBasis_def (A : Set ℤ) :
    IsUniqueRepBasis A = (∀ n : ℤ, repCount A n = 1) :=
  rfl

/-- Logical characterization of `IsUniqueRepBasis`. -/
@[grind =]
theorem isUniqueRepBasis_iff {A : Set ℤ} :
    IsUniqueRepBasis A ↔ ∀ n : ℤ, repCount A n = 1 :=
  Iff.rfl

/-- A subset `A ⊆ ℤ` is a unique representation basis if and only if it is an additive Sidon set
and every integer has at least one ordered representation in `A`. -/
theorem isUniqueRepBasis_iff_isAddSidon_and_exists {A : Set ℤ} :
    IsUniqueRepBasis A ↔ A.IsAddSidon ∧ ∀ n : ℤ, ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧ a + b = n := by
  rw [isUniqueRepBasis_iff, isAddSidon_iff_forall_repCount_le_one]
  simp_rw [← one_le_repCount_iff]
  exact ⟨fun h ↦ ⟨fun n ↦ (h n).le, fun n ↦ (h n).ge⟩,
    fun ⟨hle, hge⟩ n ↦ le_antisymm (hle n) (hge n)⟩

/-- Every unique representation basis is an additive Sidon set. -/
theorem IsUniqueRepBasis.isAddSidon {A : Set ℤ} (hA : IsUniqueRepBasis A) : A.IsAddSidon :=
  (isUniqueRepBasis_iff_isAddSidon_and_exists.mp hA).1

/-- Every unique representation basis for `ℤ` is infinite. -/
theorem IsUniqueRepBasis.infinite {A : Set ℤ} (hA : IsUniqueRepBasis A) : A.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨a, ha, b, hb, _, hab⟩ := (isUniqueRepBasis_iff_isAddSidon_and_exists.mp hA).2 (2 * M + 1)
  have haM : a ≤ M := hM ha
  have hbM : b ≤ M := hM hb
  omega

/-- No coerced finite subset of `ℤ` is a unique representation basis. -/
theorem not_isUniqueRepBasis_coe_finset (S : Finset ℤ) :
    ¬ IsUniqueRepBasis (S : Set ℤ) :=
  fun h ↦ h.infinite S.finite_toSet

/-- `Set.univ : Set ℤ` is not a unique representation basis. -/
theorem not_isUniqueRepBasis_univ : ¬ IsUniqueRepBasis (Set.univ : Set ℤ) := by
  intro h
  have h0 := h 0
  rw [repCount_univ] at h0
  simp at h0

/-- Non-vacuity Sidon witness: `{-1, 1}` is an additive Sidon set in `ℤ`. -/
theorem isAddSidon_pair_neg_one_one : Set.IsAddSidon ({-1, 1} : Set ℤ) :=
  Set.isAddSidon_pair_iff.mpr (by omega)

/-- Non-tautology Sidon witness: `{-1, 0, 1}` is not an additive Sidon set in `ℤ`. -/
theorem not_isAddSidon_triple_witness : ¬ Set.IsAddSidon ({-1, 0, 1} : Set ℤ) := by
  intro h
  have h1 : (-1 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
  have h2 : (1 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
  have h0 : (0 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
  rcases h h1 h2 h0 h0 (by norm_num) with ⟨hneg, _⟩ | ⟨hneg, _⟩ <;> omega

end RepCount

/-! ### 2. Symmetric interval counting `A(-x, x)` -/

section SymmInterval

/-- The symmetric interval slice `A ∩ [-x, x]` in `ℤ` for `A : Set ℤ` and `x : ℝ`. -/
def symmIntervalSet (A : Set ℤ) (x : ℝ) : Set ℤ :=
  {a ∈ A | -x ≤ (a : ℝ) ∧ (a : ℝ) ≤ x}

/-- Definitional unfolding of `symmIntervalSet`. -/
theorem symmIntervalSet_def (A : Set ℤ) (x : ℝ) :
    symmIntervalSet A x = {a ∈ A | -x ≤ (a : ℝ) ∧ (a : ℝ) ≤ x} :=
  rfl

/-- Membership characterization for `symmIntervalSet`. -/
@[simp, grind =]
theorem mem_symmIntervalSet_iff {A : Set ℤ} {x : ℝ} {a : ℤ} :
    a ∈ symmIntervalSet A x ↔ a ∈ A ∧ -x ≤ (a : ℝ) ∧ (a : ℝ) ≤ x :=
  Iff.rfl

/-- Every symmetric interval slice `symmIntervalSet A x` is finite. -/
theorem finite_symmIntervalSet (A : Set ℤ) (x : ℝ) : (symmIntervalSet A x).Finite := by
  refine (Set.finite_Icc ⌈-x⌉ ⌊x⌋).subset fun a ha ↦ ?_
  rw [mem_symmIntervalSet_iff] at ha
  exact ⟨Int.ceil_le.mpr ha.2.1, Int.le_floor.mpr ha.2.2⟩

/-- Monotonicity of `symmIntervalSet` with respect to subset inclusion. -/
theorem symmIntervalSet_mono_set {A B : Set ℤ} (hAB : A ⊆ B) (x : ℝ) :
    symmIntervalSet A x ⊆ symmIntervalSet B x :=
  fun _ ha ↦ ⟨hAB ha.1, ha.2⟩

/-- Monotonicity of `symmIntervalSet` with respect to the radius `x`. -/
theorem symmIntervalSet_mono_radius (A : Set ℤ) {x y : ℝ} (hxy : x ≤ y) :
    symmIntervalSet A x ⊆ symmIntervalSet A y :=
  fun _ ha ↦ ⟨ha.1, by linarith [ha.2.1], ha.2.2.trans hxy⟩

private lemma neg_le_cast_and_cast_le_iff_floor {x : ℝ} (hx : 0 ≤ x) (a : ℤ) :
    (-x ≤ (a : ℝ) ∧ (a : ℝ) ≤ x) ↔ -(⌊x⌋₊ : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlt_fl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2.trans hfl_le⟩⟩
  have ha_lt : a < (⌊x⌋₊ : ℤ) + 1 := by
    exact_mod_cast (h2.trans_lt hlt_fl)
  have hna_lt : -a < (⌊x⌋₊ : ℤ) + 1 := by
    have : ((-a : ℤ) : ℝ) < ((⌊x⌋₊ : ℤ) + 1 : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  constructor
  · have : -(⌊x⌋₊ : ℤ) ≤ a := by omega
    exact_mod_cast this
  · have : a ≤ (⌊x⌋₊ : ℤ) := by omega
    exact_mod_cast this

/-- For `0 ≤ x`, the symmetric interval slice `symmIntervalSet A x` agrees with
`symmIntervalSet A (⌊x⌋₊ : ℝ)`. -/
theorem symmIntervalSet_eq_floor (A : Set ℤ) {x : ℝ} (hx : 0 ≤ x) :
    symmIntervalSet A x = symmIntervalSet A (⌊x⌋₊ : ℝ) := by
  ext a
  simp only [mem_symmIntervalSet_iff]
  rw [neg_le_cast_and_cast_le_iff_floor hx a]

/-- Coercing a `Finset ℤ` inside `A` with elements in `[-x, x]` yields a subset of
`symmIntervalSet A x`. -/
theorem coe_finset_subset_symmIntervalSet {A : Set ℤ} {S : Finset ℤ} {x : ℝ}
    (hSA : (S : Set ℤ) ⊆ A) (hx : ∀ a ∈ S, -x ≤ (a : ℝ) ∧ (a : ℝ) ≤ x) :
    (S : Set ℤ) ⊆ symmIntervalSet A x :=
  fun a ha ↦ ⟨hSA ha, hx a ha⟩

/-- Symmetric interval counting function $A(-x, x) = |A \cap [-x, x]|$ on `Set ℤ`. -/
noncomputable def symmIntervalCount (A : Set ℤ) (x : ℝ) : ℕ :=
  (symmIntervalSet A x).ncard

/-- Definitional unfolding of `symmIntervalCount`. -/
theorem symmIntervalCount_def (A : Set ℤ) (x : ℝ) :
    symmIntervalCount A x = (symmIntervalSet A x).ncard :=
  rfl

/-- The symmetric interval count of the empty set is `0`. -/
@[simp, grind =]
theorem symmIntervalCount_empty (x : ℝ) : symmIntervalCount (∅ : Set ℤ) x = 0 := by
  have hempty : symmIntervalSet (∅ : Set ℤ) x = ∅ := by
    ext a
    simp
  rw [symmIntervalCount_def, hempty, Set.ncard_empty]

/-- For negative radius `x < 0`, `symmIntervalCount A x = 0`. -/
theorem symmIntervalCount_of_neg (A : Set ℤ) {x : ℝ} (hx : x < 0) :
    symmIntervalCount A x = 0 := by
  have hempty : symmIntervalSet A x = ∅ := by
    ext a
    simp only [mem_symmIntervalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    linarith
  rw [symmIntervalCount_def, hempty, Set.ncard_empty]

/-- Monotonicity of `symmIntervalCount` with respect to subset inclusion. -/
theorem symmIntervalCount_mono_set {A B : Set ℤ} (hAB : A ⊆ B) (x : ℝ) :
    symmIntervalCount A x ≤ symmIntervalCount B x :=
  Set.ncard_le_ncard (symmIntervalSet_mono_set hAB x) (finite_symmIntervalSet B x)

/-- Monotonicity of `symmIntervalCount` with respect to the radius `x`. -/
theorem symmIntervalCount_mono_radius (A : Set ℤ) {x y : ℝ} (hxy : x ≤ y) :
    symmIntervalCount A x ≤ symmIntervalCount A y :=
  Set.ncard_le_ncard (symmIntervalSet_mono_radius A hxy) (finite_symmIntervalSet A y)

/-- Floor invariance of `symmIntervalCount` for `0 ≤ x`. -/
theorem symmIntervalCount_eq_floor (A : Set ℤ) {x : ℝ} (hx : 0 ≤ x) :
    symmIntervalCount A x = symmIntervalCount A (⌊x⌋₊ : ℝ) := by
  rw [symmIntervalCount_def, symmIntervalCount_def, symmIntervalSet_eq_floor A hx]

/-- Any finite subset `S ⊆ A` contained in `[-x, x]` has `#S ≤ symmIntervalCount A x`. -/
theorem card_le_symmIntervalCount {A : Set ℤ} {S : Finset ℤ} {x : ℝ}
    (hSA : (S : Set ℤ) ⊆ A) (hx : ∀ a ∈ S, -x ≤ (a : ℝ) ∧ (a : ℝ) ≤ x) :
    #S ≤ symmIntervalCount A x := by
  rw [symmIntervalCount_def, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (coe_finset_subset_symmIntervalSet hSA hx) (finite_symmIntervalSet A x)

/-- Exact evaluation `symmIntervalCount (S : Set ℤ) x = #S` when `S ⊆ [-x, x]`. -/
theorem card_symmIntervalCount_of_coe_finset (S : Finset ℤ) {x : ℝ}
    (hx : ∀ a ∈ S, -x ≤ (a : ℝ) ∧ (a : ℝ) ≤ x) :
    symmIntervalCount (S : Set ℤ) x = #S := by
  have heq : symmIntervalSet (S : Set ℤ) x = (S : Set ℤ) :=
    Set.Subset.antisymm (fun _ h ↦ h.1) (coe_finset_subset_symmIntervalSet Set.Subset.rfl hx)
  rw [symmIntervalCount_def, heq, Set.ncard_coe_finset]

/-- Every coerced finite set `S : Finset ℤ` satisfies `symmIntervalCount (S : Set ℤ) x ≤ #S`. -/
theorem symmIntervalCount_coe_finset_le (S : Finset ℤ) (x : ℝ) :
    symmIntervalCount (S : Set ℤ) x ≤ #S := by
  rw [symmIntervalCount_def, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun _ h ↦ h.1) S.finite_toSet

end SymmInterval

/-! ### 3. Open problems, $\mathscr{A}$, growth constants, and conjecture -/

section ProblemsAndConstants

/-- Nathanson's growth problem asking whether there exists $\theta < 1/2$ such that
$A(-x, x) \le x^\theta$ for every unique representation basis $A \subseteq \mathbb{Z}$ and all
sufficiently large $x$. -/
def nathansonProblem1 : Prop :=
  ∃ θ : ℝ, θ < 1 / 2 ∧
    ∀ A : Set ℤ, IsUniqueRepBasis A →
      ∀ᶠ x : ℝ in Filter.atTop, (symmIntervalCount A x : ℝ) ≤ x ^ θ

/-- Definitional unfolding of `nathansonProblem1`. -/
theorem nathansonProblem1_def :
    nathansonProblem1 =
      (∃ θ : ℝ, θ < 1 / 2 ∧
        ∀ A : Set ℤ, IsUniqueRepBasis A →
          ∀ᶠ x : ℝ in Filter.atTop, (symmIntervalCount A x : ℝ) ≤ x ^ θ) :=
  rfl

/-- Chen's frequent square-root growth problem asking whether there exist $c > 0$ and a unique
representation basis $A \subseteq \mathbb{Z}$ such that $A(-x, x) \ge c\sqrt{x}$ for infinitely
many positive integers $x$. -/
def chenProblem2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Set ℤ, IsUniqueRepBasis A ∧
    ∃ᶠ x : ℕ in Filter.atTop, c * Real.sqrt x ≤ (symmIntervalCount A (x : ℝ) : ℝ)

/-- Definitional unfolding of `chenProblem2`. -/
theorem chenProblem2_def :
    chenProblem2 =
      (∃ c : ℝ, 0 < c ∧ ∃ A : Set ℤ, IsUniqueRepBasis A ∧
        ∃ᶠ x : ℕ in Filter.atTop, c * Real.sqrt x ≤ (symmIntervalCount A (x : ℝ) : ℝ)) :=
  rfl

/-- Equivalence between `chenProblem2` and explicit infinitude over positive integers `0 < x`. -/
theorem chenProblem2_iff_infinite :
    chenProblem2 ↔
      ∃ c : ℝ, 0 < c ∧ ∃ A : Set ℤ, IsUniqueRepBasis A ∧
        {x : ℕ | 0 < x ∧ c * Real.sqrt x ≤ (symmIntervalCount A (x : ℝ) : ℝ)}.Infinite := by
  refine exists_congr fun c ↦ and_congr_right fun _ ↦
    exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  rw [← Nat.frequently_atTop_iff_infinite]
  refine ⟨fun h ↦ (Filter.eventually_gt_atTop 0).and_frequently h, fun h ↦ h.mono fun _ hx ↦ hx.2⟩

/-- Chen's eventual square-root growth problem asking whether there exist $c > 0$ and a unique
representation basis $A \subseteq \mathbb{Z}$ such that $A(-x, x) \ge c\sqrt{x}$ for all real
numbers $x \ge 1$. -/
def chenProblem3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Set ℤ, IsUniqueRepBasis A ∧
    ∀ x : ℝ, 1 ≤ x → c * Real.sqrt x ≤ (symmIntervalCount A x : ℝ)

/-- Definitional unfolding of `chenProblem3`. -/
theorem chenProblem3_def :
    chenProblem3 =
      (∃ c : ℝ, 0 < c ∧ ∃ A : Set ℤ, IsUniqueRepBasis A ∧
        ∀ x : ℝ, 1 ≤ x → c * Real.sqrt x ≤ (symmIntervalCount A x : ℝ)) :=
  rfl

/-- The family $\mathscr{A}$ of all unique representation bases $A \subseteq \mathbb{Z}$ admitting
some $c > 0$ such that $A(-x, x) > c\sqrt{x}$ for infinitely many positive integers $x$. -/
def denseUniqueRepBases : Set (Set ℤ) :=
  {A : Set ℤ | IsUniqueRepBasis A ∧ ∃ c : ℝ, 0 < c ∧
    ∃ᶠ x : ℕ in Filter.atTop, c * Real.sqrt x < (symmIntervalCount A (x : ℝ) : ℝ)}

/-- Definitional unfolding of `denseUniqueRepBases`. -/
theorem denseUniqueRepBases_def :
    denseUniqueRepBases =
      {A : Set ℤ | IsUniqueRepBasis A ∧ ∃ c : ℝ, 0 < c ∧
        ∃ᶠ x : ℕ in Filter.atTop, c * Real.sqrt x < (symmIntervalCount A (x : ℝ) : ℝ)} :=
  rfl

/-- Membership characterization for `denseUniqueRepBases`. -/
theorem mem_denseUniqueRepBases_iff {A : Set ℤ} :
    A ∈ denseUniqueRepBases ↔
      IsUniqueRepBasis A ∧ ∃ c : ℝ, 0 < c ∧
        ∃ᶠ x : ℕ in Filter.atTop, c * Real.sqrt x < (symmIntervalCount A (x : ℝ) : ℝ) :=
  Iff.rfl

/-- Membership in `denseUniqueRepBases` is equivalent to the non-strict inequality `c * √x ≤`
for infinitely many `x : ℕ`. -/
theorem mem_denseUniqueRepBases_iff_le {A : Set ℤ} :
    A ∈ denseUniqueRepBases ↔
      IsUniqueRepBasis A ∧ ∃ c : ℝ, 0 < c ∧
        ∃ᶠ x : ℕ in Filter.atTop, c * Real.sqrt x ≤ (symmIntervalCount A (x : ℝ) : ℝ) := by
  rw [mem_denseUniqueRepBases_iff, and_congr_right_iff]
  intro _
  refine ⟨fun ⟨c, hc, hfreq⟩ ↦ ⟨c, hc, hfreq.mono fun _ hx ↦ hx.le⟩,
    fun ⟨c, hc, hfreq⟩ ↦ ⟨c / 2, half_pos hc, ?_⟩⟩
  refine ((Filter.eventually_gt_atTop 0).and_frequently hfreq).mono fun x ⟨hx0, hle⟩ ↦ ?_
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hx0)
  nlinarith

/-- Growth constant $c_A := \limsup_{x \to \infty} A(-x, x) / \sqrt{x}$ of a set
$A \subseteq \mathbb{Z}$. -/
noncomputable def growthConst (A : Set ℤ) : ℝ :=
  Filter.limsup (fun x : ℝ ↦ (symmIntervalCount A x : ℝ) / Real.sqrt x) Filter.atTop

/-- Definitional unfolding of `growthConst`. -/
theorem growthConst_def (A : Set ℤ) :
    growthConst A =
      Filter.limsup (fun x : ℝ ↦ (symmIntervalCount A x : ℝ) / Real.sqrt x) Filter.atTop :=
  rfl

/-- Supremum growth constant $c_{\mathscr{A}} := \sup_{A \in \mathscr{A}} c_A$. -/
noncomputable def supGrowthConst : ℝ :=
  sSup (growthConst '' denseUniqueRepBases)

/-- Definitional unfolding of `supGrowthConst`. -/
theorem supGrowthConst_def :
    supGrowthConst = sSup (growthConst '' denseUniqueRepBases) :=
  rfl

/-- The Ding--Wang conjecture asserting that $c_{\mathscr{A}} = \sqrt{2}$. -/
def dingWangConjecture : Prop :=
  supGrowthConst = Real.sqrt 2

/-- Definitional unfolding of `dingWangConjecture`. -/
theorem dingWangConjecture_def :
    dingWangConjecture = (supGrowthConst = Real.sqrt 2) :=
  rfl

end ProblemsAndConstants

/-! ### 4. Extremal Sidon upper bound and `limsup`/`sSup` API -/

section UpperBounds

/-- For any additive Sidon set $A \subseteq \mathbb{Z}$ and any $x \ge 0$, the elements of
$(A \cap [-x, x]) + (\lfloor x \rfloor + 1)$ form an additive Sidon subset of
$\{1, \dots, 2\lfloor x \rfloor + 1\}$, so $A(-x, x) \le f_2(2\lfloor x \rfloor + 1)$. -/
theorem symmIntervalCount_le_maxSidonCard {A : Set ℤ} (hA : A.IsAddSidon) {x : ℝ} (hx : 0 ≤ x) :
    symmIntervalCount A x ≤ Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) := by
  classical
  have hfin := finite_symmIntervalSet A x
  let S : Finset ℤ := hfin.toFinset
  have hS_coe : (S : Set ℤ) = symmIntervalSet A x := hfin.coe_toFinset
  have hcard : #S = symmIntervalCount A x := by
    rw [symmIntervalCount_def, ← hS_coe, Set.ncard_coe_finset]
  have hSid : Set.IsAddSidon (S : Set ℤ) := by
    rw [hS_coe]
    exact hA.mono fun _ ha ↦ ha.1
  have hsub : S ⊆ Finset.Icc ((-(⌊x⌋₊ : ℤ) - 1) + 1) ((-(⌊x⌋₊ : ℤ) - 1) + (2 * ⌊x⌋₊ + 1)) := by
    intro a ha
    have ha' : a ∈ symmIntervalSet A x := hS_coe ▸ Finset.mem_coe.mpr ha
    rw [mem_symmIntervalSet_iff, neg_le_cast_and_cast_le_iff_floor hx a] at ha'
    have hlo : -(⌊x⌋₊ : ℤ) ≤ a := by exact_mod_cast ha'.2.1
    have hhi : a ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast ha'.2.2
    rw [Finset.mem_Icc]
    omega
  rw [← hcard]
  exact Finset.card_le_maxSidonCard_of_subset_Icc_int hsub hSid

/-- Nonnegativity of `(symmIntervalCount A x : ℝ) / Real.sqrt x` for all `x : ℝ`. -/
theorem symmIntervalCount_div_sqrt_nonneg (A : Set ℤ) (x : ℝ) :
    0 ≤ (symmIntervalCount A x : ℝ) / Real.sqrt x := by
  positivity

private lemma tendsto_two_mul_floor_add_one_atTop :
    Filter.Tendsto (fun x : ℝ ↦ 2 * ⌊x⌋₊ + 1) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℝ), fun x hx ↦ ?_⟩
  have hfl : b ≤ ⌊x⌋₊ := Nat.le_floor hx
  omega

private lemma tendsto_maxSidonCard_bound :
    Filter.Tendsto
      (fun x : ℝ ↦
        ((Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)) *
          Real.sqrt (2 + 1 / x))
      Filter.atTop (𝓝 (Real.sqrt 2)) := by
  have h1 :
      Filter.Tendsto
        (fun x : ℝ ↦
          (Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ))
        Filter.atTop (𝓝 1) :=
    Finset.tendsto_maxSidonCard_div_sqrt.comp tendsto_two_mul_floor_add_one_atTop
  have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (2 + 1 / x)) Filter.atTop (𝓝 (Real.sqrt 2)) := by
    have hadd : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) + 1 / x) Filter.atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using hadd.sqrt
  simpa using h1.mul h2

private lemma eventually_symmIntervalCount_div_sqrt_le_bound {A : Set ℤ} (hA : A.IsAddSidon) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (symmIntervalCount A x : ℝ) / Real.sqrt x ≤
        ((Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)) *
          Real.sqrt (2 + 1 / x) := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hsqrtx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hNpos : (0 : ℝ) < ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hsqrtN : 0 < Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hNpos
  have hcard :
      (symmIntervalCount A x : ℝ) ≤ (Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) := by
    exact_mod_cast symmIntervalCount_le_maxSidonCard hA hx0
  have hfl : ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x + 1 := by
    push_cast
    linarith [Nat.floor_le hx0]
  have hdiv_le : ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) / x ≤ 2 + 1 / x := by
    have h1 : ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) / x ≤ (2 * x + 1) / x :=
      div_le_div_of_nonneg_right hfl hx0
    have h2 : (2 * x + 1) / x = 2 + 1 / x := by
      field_simp [hxpos.ne']
    linarith
  have hsqrt_le :
      Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) / Real.sqrt x ≤ Real.sqrt (2 + 1 / x) := by
    rw [← Real.sqrt_div hNpos.le]
    exact Real.sqrt_le_sqrt hdiv_le
  calc
    (symmIntervalCount A x : ℝ) / Real.sqrt x
      ≤ (Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt x :=
        div_le_div_of_nonneg_right hcard hsqrtx.le
    _ = ((Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)) *
          (Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) / Real.sqrt x) := by
        field_simp [hsqrtN.ne', hsqrtx.ne']
    _ ≤ ((Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)) *
          Real.sqrt (2 + 1 / x) := by
        gcongr

/-- Eventual upper boundedness of `symmIntervalCount A x / Real.sqrt x` along `Filter.atTop` for
any additive Sidon set `A ⊆ ℤ`. -/
theorem isBoundedUnder_symmIntervalCount_div_sqrt {A : Set ℤ} (hA : A.IsAddSidon) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      fun x : ℝ ↦ (symmIntervalCount A x : ℝ) / Real.sqrt x := by
  have hlt :
      ∀ᶠ x : ℝ in Filter.atTop,
        ((Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)) *
          Real.sqrt (2 + 1 / x) < Real.sqrt 2 + 1 :=
    tendsto_maxSidonCard_bound.eventually (Iio_mem_nhds (lt_add_one (Real.sqrt 2)))
  refine ⟨Real.sqrt 2 + 1, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [eventually_symmIntervalCount_div_sqrt_le_bound hA, hlt] with x hx1 hx2
  exact hx1.trans hx2.le

/-- Coboundedness of `symmIntervalCount A x / Real.sqrt x` from below along `Filter.atTop`. -/
theorem isCoboundedUnder_symmIntervalCount_div_sqrt (A : Set ℤ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      fun x : ℝ ↦ (symmIntervalCount A x : ℝ) / Real.sqrt x :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (symmIntervalCount_div_sqrt_nonneg A)

/-- For any additive Sidon set `A ⊆ ℤ`, `growthConst A ≤ Real.sqrt 2`. -/
theorem growthConst_le_sqrt_two_of_isAddSidon {A : Set ℤ} (hA : A.IsAddSidon) :
    growthConst A ≤ Real.sqrt 2 := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hlt :
      ∀ᶠ x : ℝ in Filter.atTop,
        ((Finset.maxSidonCard (2 * ⌊x⌋₊ + 1) : ℝ) / Real.sqrt ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ)) *
          Real.sqrt (2 + 1 / x) < b :=
    tendsto_maxSidonCard_bound.eventually (Iio_mem_nhds hb)
  refine Filter.limsup_le_of_le (isCoboundedUnder_symmIntervalCount_div_sqrt A) ?_
  filter_upwards [eventually_symmIntervalCount_div_sqrt_le_bound hA, hlt] with x hx1 hx2
  exact hx1.trans hx2.le

/-- For any unique representation basis `A ⊆ ℤ`, `growthConst A ≤ Real.sqrt 2`. -/
theorem growthConst_le_sqrt_two {A : Set ℤ} (hA : IsUniqueRepBasis A) :
    growthConst A ≤ Real.sqrt 2 :=
  growthConst_le_sqrt_two_of_isAddSidon hA.isAddSidon

/-- Every finite subset of `ℤ` has zero growth constant. -/
theorem growthConst_coe_finset (S : Finset ℤ) : growthConst (S : Set ℤ) = 0 := by
  rw [growthConst_def]
  have hsqrt_top : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
    calc
      b ≤ max b 0 := le_max_left _ _
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hupper :
      Filter.Tendsto (fun x : ℝ ↦ (#S : ℝ) / Real.sqrt x) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hle :
      ∀ᶠ x : ℝ in Filter.atTop,
        (symmIntervalCount (S : Set ℤ) x : ℝ) / Real.sqrt x ≤ (#S : ℝ) / Real.sqrt x := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hcard : (symmIntervalCount (S : Set ℤ) x : ℝ) ≤ (#S : ℝ) := by
      exact_mod_cast symmIntervalCount_coe_finset_le S x
    exact div_le_div_of_nonneg_right hcard (Real.sqrt_nonneg x)
  have htend :
      Filter.Tendsto (fun x : ℝ ↦ (symmIntervalCount (S : Set ℤ) x : ℝ) / Real.sqrt x)
        Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall (symmIntervalCount_div_sqrt_nonneg (S : Set ℤ))) hle
  exact htend.limsup_eq

/-- The image `growthConst '' denseUniqueRepBases` is bounded above (by `Real.sqrt 2`). -/
theorem bddAbove_growthConst_image : BddAbove (growthConst '' denseUniqueRepBases) := by
  refine ⟨Real.sqrt 2, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact growthConst_le_sqrt_two (mem_denseUniqueRepBases_iff.mp hA).1

/-- Universal upper bound $c_{\mathscr{A}} \le \sqrt{2}$. -/
theorem supGrowthConst_le_sqrt_two : supGrowthConst ≤ Real.sqrt 2 := by
  rw [supGrowthConst_def]
  by_cases hne : (growthConst '' denseUniqueRepBases).Nonempty
  · exact csSup_le hne fun _ ⟨A, hA, hEq⟩ ↦
      hEq ▸ growthConst_le_sqrt_two (mem_denseUniqueRepBases_iff.mp hA).1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    positivity

/-- For an additive Sidon set `A ⊆ ℤ`, frequent lower bounds `c * √x ≤ A(-x, x)` along `x : ℕ`
imply `c ≤ growthConst A`. -/
theorem le_growthConst_of_frequently_le {A : Set ℤ} (hA : A.IsAddSidon) {c : ℝ}
    (hfreq : ∃ᶠ x : ℕ in Filter.atTop, c * Real.sqrt x ≤ (symmIntervalCount A (x : ℝ) : ℝ)) :
    c ≤ growthConst A := by
  rw [growthConst_def]
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_symmIntervalCount_div_sqrt hA)
  rw [Filter.frequently_atTop] at hfreq ⊢
  intro b
  obtain ⟨N, hNb⟩ := exists_nat_ge (max b 1)
  obtain ⟨n, hNn, hn⟩ := hfreq N
  refine ⟨(n : ℝ), ?_, ?_⟩
  · exact (le_max_left b 1).trans (hNb.trans (Nat.cast_le.mpr hNn))
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_right b 1).trans (hNb.trans (Nat.cast_le.mpr hNn))
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    exact (le_div_iff₀ hsqrt_pos).mpr hn

/-- Monotonicity into the supremum growth constant: every `A ∈ denseUniqueRepBases` satisfies
`growthConst A ≤ supGrowthConst`. -/
theorem le_supGrowthConst {A : Set ℤ} (hA : A ∈ denseUniqueRepBases) :
    growthConst A ≤ supGrowthConst := by
  rw [supGrowthConst_def]
  exact le_csSup bddAbove_growthConst_image (Set.mem_image_of_mem growthConst hA)

end UpperBounds

end Papers.arxiv_2602_07743
