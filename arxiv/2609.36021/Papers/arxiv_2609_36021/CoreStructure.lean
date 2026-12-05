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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_36021.ArtinianProduct
public import Papers.arxiv_2609_36021.CompressedGraphs

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Core Structure and Core-Dominating Vertices of Artinian Zero-Divisor Graphs

This module determines the distance-three pairs, core, boundary, and core-dominating vertex set of
the zero-divisor graph $\Gamma(R)$ of a commutative Artinian ring $R$ via its split-product
decomposition $R \cong \prod_{i=1}^k R_i \times \prod_{j=1}^m K_j$ into non-reduced Artinian local
rings and fields, under standard Lean axioms:

1. **Distance-three criteria in zero-divisor graphs**: general characterization of
   $\mathrm{edist}_{\Gamma(R)}(x, y) \le 2$ and $\mathrm{edist}_{\Gamma(R)}(x, y) = 3$ for distinct
   vertices $x \neq y$ in terms of $x y = 0$ and $\mathrm{ann}_R(x) \cap \mathrm{ann}_R(y)$,
   together with the coordinate-support criterion $\mathcal{N}(x) \cap \mathcal{N}(y) = \emptyset
   \wedge x y \neq 0$ on `SplitArtinianProd Rloc Kfld`.
2. **Core and boundary of $\Gamma(R)$**: explicit characterization
   $C(\Gamma(R)) = (N(R) \cup \varepsilon_1 R \cup \cdots \cup \varepsilon_m R) \setminus \{0\}$
   and $B(\Gamma(R)) = Z^*(R) \setminus (N(R) \cup \varepsilon_1 R \cup \cdots \cup
   \varepsilon_m R)$ on `SplitArtinianProd Rloc Kfld`, together with specializations to $m = 0$,
   local Artinian rings ($k = 1, m = 0$), and reduced products of fields ($k = 0$).
3. **Core-dominating vertices lie in the core**: every boundary vertex in $\Gamma(R)$,
   $\Gamma_A(R)$, and $\Gamma_E(R)$ of a commutative Artinian ring has a neighbor in the core,
   yielding the inclusions $D(\Gamma(R)) \subseteq C(\Gamma(R))$,
   $D(\Gamma_A(R)) \subseteq C(\Gamma_A(R))$, and $D(\Gamma_E(R)) \subseteq C(\Gamma_E(R))$ for
   every commutative Artinian ring $R$.
4. **Classification and cardinality of $D(\Gamma(R))$**: explicit description
   $D(\Gamma(R)) = ((\prod_{i=1}^k \mathrm{Soc}\,R_i \times 0) \setminus \{0\}) \cup
   \{\varepsilon_j \mid K_j \cong \mathbb{F}_2\}$ on `SplitArtinianProd Rloc Kfld`, the exact
   extended-natural cardinality formula
   $|D(\Gamma(R))| = \prod_{i=1}^k |\mathrm{Soc}\,R_i| - 1 + t$ valid for both finite and infinite
   Artinian rings, and `Nat.card` / `Set.ncard` and local-finiteness corollaries.

## Main declarations

* `Papers.arxiv_2609_36021.zeroDivisorGraph_edist_le_two_iff`,
  `Papers.arxiv_2609_36021.zeroDivisorGraph_edist_eq_three_iff_general`,
  `Papers.arxiv_2609_36021.elemAnnihilator_inf_ne_bot_splitArtinianProd_iff`,
  `Papers.arxiv_2609_36021.zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff`,
  `Papers.arxiv_2609_36021.zeroDivisorGraph_edist_eq_three_splitArtinianProd_iff`.
* `Papers.arxiv_2609_36021.locSingle_mem_nonZeroZeroDivisors`,
  `Papers.arxiv_2609_36021.fldSingle_mem_nonZeroZeroDivisors`,
  `Papers.arxiv_2609_36021.fldIdem_mem_nonZeroZeroDivisors`,
  `Papers.arxiv_2609_36021.mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff`,
  `Papers.arxiv_2609_36021.image_val_graphCore_zeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.image_val_graphBoundary_zeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.graphCore_zeroDivisorGraph_eq_univ_of_isLocalRing`.
* `Papers.arxiv_2609_36021.coreDominatingSet_zeroDivisorGraph_subset_graphCore`,
  `Papers.arxiv_2609_36021.coreDominatingSet_associateClassGraph_subset_graphCore`,
  `Papers.arxiv_2609_36021.coreDominatingSet_compressedZeroDivisorGraph_subset_graphCore`.
* `Papers.arxiv_2609_36021.socleProdSet`, `Papers.arxiv_2609_36021.twoElemFieldCount`,
  `Papers.arxiv_2609_36021.enatCard_field_eq_two_iff_ringEquiv_zmod_two`,
  `Papers.arxiv_2609_36021.mem_coreDominatingSet_zeroDivisorGraph_splitArtinianProd_iff`,
  `Papers.arxiv_2609_36021.image_val_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.enatCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.natCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`,
  `Papers.arxiv_2609_36021.ncard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`.

## Source correspondence

* Section 4, Lemma 4.5: `zeroDivisorGraph_edist_le_two_iff`,
  `zeroDivisorGraph_dist_le_two_iff`, `zeroDivisorGraph_edist_eq_three_iff_general`,
  `zeroDivisorGraph_dist_eq_three_iff_general`,
  `elemAnnihilator_inf_ne_bot_splitArtinianProd_iff`,
  `zeroDivisorGraph_edist_eq_three_splitArtinianProd_iff`,
  `zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff`,
  `zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff_disjoint`.
* Section 4, Theorem 4.6: `locSingle_mem_nonZeroZeroDivisors`,
  `fldSingle_mem_nonZeroZeroDivisors`, `fldIdem_mem_nonZeroZeroDivisors`,
  `mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff`,
  `mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff_isNilpotent`,
  `image_val_graphCore_zeroDivisorGraph_splitArtinianProd`,
  `image_val_graphBoundary_zeroDivisorGraph_splitArtinianProd`.
* Section 4, Remark (lines 500–504):
  `image_val_graphCore_zeroDivisorGraph_splitArtinianProd_of_m_eq_zero`,
  `graphCore_zeroDivisorGraph_splitArtinianProd_eq_univ`,
  `zeroDivisorGraph_diam_le_two_splitArtinianProd`,
  `graphCore_zeroDivisorGraph_eq_univ_of_isLocalRing`,
  `zeroDivisorGraph_diam_le_two_of_isLocalRing`,
  `mem_graphCore_zeroDivisorGraph_splitArtinianProd_of_k_eq_zero_iff`.
* Section 5, Lemma 5.2:
  `exists_adj_graphCore_zeroDivisorGraph_splitArtinianProd`,
  `exists_adj_graphCore_associateClassGraph_splitArtinianProd`,
  `exists_adj_graphCore_compressedZeroDivisorGraph_splitArtinianProd`,
  `coreDominatingSet_zeroDivisorGraph_subset_graphCore`,
  `coreDominatingSet_associateClassGraph_subset_graphCore`,
  `coreDominatingSet_compressedZeroDivisorGraph_subset_graphCore`.
* Section 5, Proposition 5.3: `socleProdSet`, `twoElemFieldCount`,
  `enatCard_field_eq_two_iff_ringEquiv_zmod_two`,
  `mem_coreDominatingSet_zeroDivisorGraph_splitArtinianProd_iff`,
  `image_val_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`,
  `enatCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`,
  `natCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`,
  `ncard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd`,
  `finite_localSocle_of_enatCard_coreDominatingSet_ne_top`,
  `finite_localFactor_of_finite_coreDominatingSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_36021

universe u

/-! ### 1. Distance-Three Characterization in Zero-Divisor Graphs -/

section GeneralZeroDivisorDistance

variable {R : Type*} [CommSemiring R]

/-- Distinct vertices `x ≠ y` in `SimpleGraph.zeroDivisorGraph R` have extended distance at most `2`
if and only if `x * y = 0` or `elemAnnihilator R x ⊓ elemAnnihilator R y ≠ ⊥`. -/
theorem zeroDivisorGraph_edist_le_two_iff {x y : Ring.nonZeroZeroDivisors R} (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph R).edist x y ≤ 2 ↔
      x.1 * y.1 = 0 ∨ (elemAnnihilator R x.1 ⊓ elemAnnihilator R y.1) ≠ ⊥ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle)
    rw [← hk] at hle
    have hk2 : k ≤ 2 := by exact_mod_cast hle
    interval_cases k
    · exact absurd (SimpleGraph.edist_eq_zero_iff.mp hk.symm) hxy
    · exact Or.inl
        (SimpleGraph.zeroDivisorGraph_adj.mp (SimpleGraph.edist_eq_one_iff_adj.mp hk.symm)).2
    · obtain ⟨-, -, z, hz⟩ := SimpleGraph.edist_eq_two_iff.mp hk.symm
      rw [SimpleGraph.mem_commonNeighbors] at hz
      refine Or.inr ((Submodule.ne_bot_iff _).mpr ⟨z.1, ?_, z.2.1⟩)
      exact ⟨mem_elemAnnihilator_iff.mpr (SimpleGraph.zeroDivisorGraph_adj.mp hz.1).2,
        mem_elemAnnihilator_iff.mpr (SimpleGraph.zeroDivisorGraph_adj.mp hz.2).2⟩
  · rcases h with hmul | hne
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
        (SimpleGraph.zeroDivisorGraph_adj.mpr ⟨hxy, hmul⟩)).le.trans (by decide)
    · obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hxz : x.1 * z = 0 := mem_elemAnnihilator_iff.mp hz_mem.1
      have hyz : y.1 * z = 0 := mem_elemAnnihilator_iff.mp hz_mem.2
      let z' : Ring.nonZeroZeroDivisors R :=
        ⟨z, Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hz0, x.1, x.2.1, mul_comm z x.1 ▸ hxz⟩⟩
      by_cases hzx : z' = x
      · have hmul : x.1 * y.1 = 0 := by rw [mul_comm, ← congrArg Subtype.val hzx]; exact hyz
        exact (SimpleGraph.edist_eq_one_iff_adj.mpr
          (SimpleGraph.zeroDivisorGraph_adj.mpr ⟨hxy, hmul⟩)).le.trans (by decide)
      · by_cases hzy : z' = y
        · have hmul : x.1 * y.1 = 0 := by rw [← congrArg Subtype.val hzy]; exact hxz
          exact (SimpleGraph.edist_eq_one_iff_adj.mpr
            (SimpleGraph.zeroDivisorGraph_adj.mpr ⟨hxy, hmul⟩)).le.trans (by decide)
        · have h1 : (SimpleGraph.zeroDivisorGraph R).Adj x z' :=
            SimpleGraph.zeroDivisorGraph_adj.mpr ⟨Ne.symm hzx, hxz⟩
          have h2 : (SimpleGraph.zeroDivisorGraph R).Adj z' y :=
            SimpleGraph.zeroDivisorGraph_adj.mpr ⟨hzy, mul_comm z y.1 ▸ hyz⟩
          exact (SimpleGraph.Walk.cons h1 (.cons h2 .nil)).edist_le

/-- Distinct vertices `x ≠ y` in `SimpleGraph.zeroDivisorGraph R` have `ℕ`-valued distance at most
`2` if and only if `x * y = 0` or `elemAnnihilator R x ⊓ elemAnnihilator R y ≠ ⊥`. -/
theorem zeroDivisorGraph_dist_le_two_iff {x y : Ring.nonZeroZeroDivisors R} (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph R).dist x y ≤ 2 ↔
      x.1 * y.1 = 0 ∨ (elemAnnihilator R x.1 ⊓ elemAnnihilator R y.1) ≠ ⊥ := by
  rw [← zeroDivisorGraph_edist_le_two_iff hxy, ← SimpleGraph.natCast_dist_zeroDivisorGraph R x y]
  exact_mod_cast Iff.rfl

/-- Distinct vertices `x ≠ y` in `SimpleGraph.zeroDivisorGraph R` lie at extended distance `3` if
and only if `x * y ≠ 0` and `elemAnnihilator R x ⊓ elemAnnihilator R y = ⊥`. -/
theorem zeroDivisorGraph_edist_eq_three_iff_general {x y : Ring.nonZeroZeroDivisors R}
    (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph R).edist x y = 3 ↔
      x.1 * y.1 ≠ 0 ∧ (elemAnnihilator R x.1 ⊓ elemAnnihilator R y.1) = ⊥ := by
  have hle3 := SimpleGraph.zeroDivisorGraph_edist_le_three R x y
  have hiff : (SimpleGraph.zeroDivisorGraph R).edist x y = 3 ↔
      ¬ (SimpleGraph.zeroDivisorGraph R).edist x y ≤ 2 := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle3)
    rw [← hk] at hle3 ⊢
    have hk3 : k ≤ 3 := by exact_mod_cast hle3
    refine ⟨fun h3 h2 ↦ ?_, fun hnot2 ↦ ?_⟩
    · have hk_eq : k = 3 := by exact_mod_cast h3
      have hk_le : k ≤ 2 := by exact_mod_cast h2
      omega
    · have hk_not : ¬ k ≤ 2 := fun h2 ↦ hnot2 (by exact_mod_cast h2)
      exact_mod_cast (show k = 3 by omega)
  rw [hiff, zeroDivisorGraph_edist_le_two_iff hxy, not_or, ne_eq, Classical.not_not]

/-- Distinct vertices `x ≠ y` in `SimpleGraph.zeroDivisorGraph R` lie at `ℕ`-valued distance `3` if
and only if `x * y ≠ 0` and `elemAnnihilator R x ⊓ elemAnnihilator R y = ⊥`. -/
theorem zeroDivisorGraph_dist_eq_three_iff_general {x y : Ring.nonZeroZeroDivisors R}
    (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph R).dist x y = 3 ↔
      x.1 * y.1 ≠ 0 ∧ (elemAnnihilator R x.1 ⊓ elemAnnihilator R y.1) = ⊥ := by
  rw [← zeroDivisorGraph_edist_eq_three_iff_general hxy,
    ← SimpleGraph.natCast_dist_zeroDivisorGraph R x y]
  exact_mod_cast Iff.rfl

end GeneralZeroDivisorDistance

section SplitArtinianDistance

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]

private lemma nontrivial_sumElim_factor (t : Fin k ⊕ Fin m) :
    Nontrivial (Sum.elim Rloc Kfld t) := by
  cases t with
  | inl i => exact inferInstanceAs (Nontrivial (Rloc i))
  | inr j => exact inferInstanceAs (Nontrivial (Kfld j))

variable [∀ i, IsArtinianRing (Rloc i)]

/-- On `SplitArtinianProd Rloc Kfld`, two elements share a nonzero common annihilator if and only
if their non-unit coordinate supports overlap (`(nonUnitSupport x ∩ nonUnitSupport y).Nonempty`). -/
theorem elemAnnihilator_inf_ne_bot_splitArtinianProd_iff
    {x y : SplitArtinianProd Rloc Kfld} :
    (elemAnnihilator (SplitArtinianProd Rloc Kfld) x ⊓
        elemAnnihilator (SplitArtinianProd Rloc Kfld) y) ≠ ⊥ ↔
      (nonUnitSupport x ∩ nonUnitSupport y).Nonempty := by
  refine ⟨fun hne ↦ ?_, fun ⟨t, htx, hty⟩ ↦ ?_⟩
  · obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxz : x * z = 0 := mem_elemAnnihilator_iff.mp hz_mem.1
    have hyz : y * z = 0 := mem_elemAnnihilator_iff.mp hz_mem.2
    have hex : ∃ t : Fin k ⊕ Fin m, coordAt z t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz0 (ext_coordAt fun t ↦ (hall t).trans (coordAt_zero t).symm)
    obtain ⟨t, hzt⟩ := hex
    refine ⟨t, mem_nonUnitSupport_iff.mpr fun hux ↦ ?_, mem_nonUnitSupport_iff.mpr fun huy ↦ ?_⟩
    · exact hzt (hux.mul_right_eq_zero.mp (by rw [← coordAt_mul, hxz, coordAt_zero]))
    · exact hzt (huy.mul_right_eq_zero.mp (by rw [← coordAt_mul, hyz, coordAt_zero]))
  · cases t with
    | inl i =>
      have hxi : x.1 i ∈ IsLocalRing.maximalIdeal (Rloc i) := inl_mem_nonUnitSupport_iff.mp htx
      have hyi : y.1 i ∈ IsLocalRing.maximalIdeal (Rloc i) := inl_mem_nonUnitSupport_iff.mp hty
      obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := Rloc i)
      refine (Submodule.ne_bot_iff _).mpr ⟨locSingle i s, ⟨?_, ?_⟩,
        mt locSingle_eq_zero_iff.mp hs_ne⟩
      · rw [SetLike.mem_coe, mem_elemAnnihilator_iff, mul_locSingle,
          mem_localSocle_iff.mp hs_soc (x.1 i) hxi, locSingle_zero]
      · rw [SetLike.mem_coe, mem_elemAnnihilator_iff, mul_locSingle,
          mem_localSocle_iff.mp hs_soc (y.1 i) hyi, locSingle_zero]
    | inr j =>
      have hxj : x.2 j = 0 := inr_mem_nonUnitSupport_iff.mp htx
      have hyj : y.2 j = 0 := inr_mem_nonUnitSupport_iff.mp hty
      refine (Submodule.ne_bot_iff _).mpr ⟨fldIdem j, ⟨?_, ?_⟩, fldIdem_ne_zero j⟩
      · rw [SetLike.mem_coe, mem_elemAnnihilator_iff, mul_fldIdem, hxj, fldSingle_zero]
      · rw [SetLike.mem_coe, mem_elemAnnihilator_iff, mul_fldIdem, hyj, fldSingle_zero]

/-- On `SplitArtinianProd Rloc Kfld`, distinct vertices `x ≠ y` of the zero-divisor graph have
extended distance at most `2` iff `x * y = 0` or `(nonUnitSupport x ∩ nonUnitSupport y).Nonempty`.
-/
theorem zeroDivisorGraph_edist_le_two_splitArtinianProd_iff
    {x y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)} (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).edist x y ≤ 2 ↔
      x.1 * y.1 = 0 ∨ (nonUnitSupport x.1 ∩ nonUnitSupport y.1).Nonempty := by
  rw [zeroDivisorGraph_edist_le_two_iff hxy, elemAnnihilator_inf_ne_bot_splitArtinianProd_iff]

/-- On `SplitArtinianProd Rloc Kfld`, distinct vertices `x ≠ y` of the zero-divisor graph lie at
extended distance `3` iff `nonUnitSupport x ∩ nonUnitSupport y = ∅` and `x * y ≠ 0`. -/
theorem zeroDivisorGraph_edist_eq_three_splitArtinianProd_iff
    {x y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)} (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).edist x y = 3 ↔
      nonUnitSupport x.1 ∩ nonUnitSupport y.1 = ∅ ∧ x.1 * y.1 ≠ 0 := by
  rw [zeroDivisorGraph_edist_eq_three_iff_general hxy, ← not_iff_not]
  simp only [not_and_or, ne_eq, Classical.not_not, elemAnnihilator_inf_ne_bot_splitArtinianProd_iff,
    Set.nonempty_iff_ne_empty, or_comm]

/-- On `SplitArtinianProd Rloc Kfld`, distinct vertices `x ≠ y` of the zero-divisor graph lie at
distance `3` iff `nonUnitSupport x ∩ nonUnitSupport y = ∅` and `x * y ≠ 0`. -/
theorem zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff
    {x y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)} (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).dist x y = 3 ↔
      nonUnitSupport x.1 ∩ nonUnitSupport y.1 = ∅ ∧ x.1 * y.1 ≠ 0 := by
  rw [← zeroDivisorGraph_edist_eq_three_splitArtinianProd_iff hxy,
    ← SimpleGraph.natCast_dist_zeroDivisorGraph]
  exact_mod_cast Iff.rfl

/-- `Disjoint`-support formulation of distance `3` on `SplitArtinianProd Rloc Kfld`. -/
theorem zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff_disjoint
    {x y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)} (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).dist x y = 3 ↔
      Disjoint (nonUnitSupport x.1) (nonUnitSupport y.1) ∧ x.1 * y.1 ≠ 0 := by
  rw [zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff hxy, Set.disjoint_iff_inter_eq_empty]

end SplitArtinianDistance

/-! ### 2. Core and Boundary of $\Gamma(R)$ on `SplitArtinianProd` and Specializations -/

section CoreAndBoundary

private lemma mem_nonZeroZeroDivisors_of_isNilpotent_of_ne_zero {R : Type*} [CommSemiring R]
    {a : R} (hnil : IsNilpotent a) (ha0 : a ≠ 0) : a ∈ Ring.nonZeroZeroDivisors R := by
  obtain ⟨n, hn⟩ := hnil
  induction n with
  | zero =>
    rw [pow_zero] at hn
    exact absurd (by rw [← mul_one a, hn, mul_zero]) ha0
  | succ n ih =>
    by_cases han : a ^ n = 0
    · exact ih han
    · exact Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨ha0, a ^ n, han, by rwa [← pow_succ']⟩

/-- The principal ideal generated by `fldIdem j` consists of all `fldSingle j c` (`c : Kfld j`). -/
theorem mem_span_singleton_fldIdem_iff {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)] {j : Fin m}
    {x : SplitArtinianProd Rloc Kfld} :
    x ∈ Ideal.span {fldIdem (Rloc := Rloc) (Kfld := Kfld) j} ↔
      ∃ c : Kfld j, x = fldSingle j c := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.2 j, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨fldSingle j c, ?_⟩⟩
  · rw [hr, fldIdem_mul]
  · rw [hc, fldIdem_def, fldSingle_mul_fldSingle_same, one_mul]

section SplitArtinianCore

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]

/-- Under `1 ≤ k ∨ 2 ≤ m`, any nonzero element `c : Kfld j` embeds via `fldSingle j c` into
`Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)`. -/
theorem fldSingle_mem_nonZeroZeroDivisors (hNF : 1 ≤ k ∨ 2 ≤ m) {j : Fin m} {c : Kfld j}
    (hc : c ≠ 0) :
    fldSingle (Rloc := Rloc) j c ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  refine ⟨mt fldSingle_eq_zero_iff.mp hc, ?_⟩
  rcases hNF with hk1 | hm2
  · let i₀ : Fin k := ⟨0, hk1⟩
    exact ⟨locSingle i₀ 1, mt locSingle_eq_zero_iff.mp one_ne_zero,
      fldSingle_mul_locSingle j c i₀ 1⟩
  · by_cases hj0 : j.1 = 0
    · let j₁ : Fin m := ⟨1, hm2⟩
      have hne : j ≠ j₁ := fun h ↦ by
        have hv : j.1 = 1 := congrArg Fin.val h
        omega
      exact ⟨fldIdem j₁, fldIdem_ne_zero j₁,
        by rw [fldIdem_def, fldSingle_mul_fldSingle_of_ne hne]⟩
    · let j₀ : Fin m := ⟨0, by omega⟩
      have hne : j ≠ j₀ := fun h ↦ hj0 (congrArg Fin.val h)
      exact ⟨fldIdem j₀, fldIdem_ne_zero j₀,
        by rw [fldIdem_def, fldSingle_mul_fldSingle_of_ne hne]⟩

/-- Under `1 ≤ k ∨ 2 ≤ m`, every field idempotent `fldIdem j` belongs to
`Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)`. -/
theorem fldIdem_mem_nonZeroZeroDivisors (hNF : 1 ≤ k ∨ 2 ≤ m) (j : Fin m) :
    fldIdem (Rloc := Rloc) (Kfld := Kfld) j ∈
      Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
  rw [fldIdem_def]
  exact fldSingle_mem_nonZeroZeroDivisors hNF one_ne_zero

variable [∀ i, IsArtinianRing (Rloc i)]

/-- Any nonzero element `a ∈ IsLocalRing.maximalIdeal (Rloc i)` embeds via `locSingle i a` as a
nonzero zero divisor of `SplitArtinianProd Rloc Kfld`. -/
theorem locSingle_mem_nonZeroZeroDivisors {i : Fin k} {a : Rloc i}
    (ha : a ∈ IsLocalRing.maximalIdeal (Rloc i)) (ha0 : a ≠ 0) :
    locSingle (Kfld := Kfld) i a ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
  rw [Ring.nonZeroZeroDivisors_eq_diff_zero]
  refine ⟨mem_zeroDivisors_splitArtinianProd_iff.mpr ⟨Sum.inl i, ?_⟩,
    mt locSingle_eq_zero_iff.mp ha0⟩
  rw [inl_mem_nonUnitSupport_iff]
  change coordAt (locSingle (Kfld := Kfld) i a) (Sum.inl i) ∈ IsLocalRing.maximalIdeal (Rloc i)
  rwa [coordAt_locSingle_same]

/-- Under `¬ IsReduced (Rloc i)`, any nonzero socle element `s ∈ localSocle (Rloc i)` embeds via
`locSingle i s` into `Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)`. -/
theorem locSingle_mem_nonZeroZeroDivisors_of_mem_localSocle {i : Fin k}
    (hNRi : ¬ IsReduced (Rloc i)) {s : Rloc i} (hs : s ∈ localSocle (Rloc i)) (hs0 : s ≠ 0) :
    locSingle (Kfld := Kfld) i s ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
  locSingle_mem_nonZeroZeroDivisors (localSocle_le_maximalIdeal hNRi hs) hs0

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, the existence of a nonzero zero divisor in
`SplitArtinianProd Rloc Kfld` implies `1 ≤ k ∨ 2 ≤ m`. -/
theorem one_le_or_two_le_of_mem_nonZeroZeroDivisors (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)) : 1 ≤ k ∨ 2 ≤ m := by
  refine (nontrivial_and_not_isField_splitArtinianProd_iff hNR).mp ⟨⟨⟨x.1, 0, x.2.1⟩⟩, fun hF ↦ ?_⟩
  let _ : Field (SplitArtinianProd Rloc Kfld) := hF.toField
  exact isEmptyElim x

private lemma exists_zero_one_zds_of_ne {t₀ t : Fin k ⊕ Fin m} (htt₀ : t ≠ t₀) :
    ∃ y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
      coordAt y.1 t₀ = 0 ∧ (∀ s : Fin k ⊕ Fin m, s ≠ t₀ → coordAt y.1 s = 1) ∧
        nonUnitSupport y.1 = {t₀} := by
  classical
  let y₀ : SplitArtinianProd Rloc Kfld :=
    splitArtinianProdEquivPiSum.symm (fun s ↦ if s = t₀ then 0 else 1)
  have hco : ∀ s : Fin k ⊕ Fin m, coordAt y₀ s = if s = t₀ then 0 else 1 := fun s ↦ by
    rw [coordAt_def]
    exact congrFun (splitArtinianProdEquivPiSum.apply_symm_apply _) s
  have hsupp : nonUnitSupport y₀ = {t₀} := by
    ext s
    have _ : Nontrivial (Sum.elim Rloc Kfld s) := nontrivial_sumElim_factor s
    rw [mem_nonUnitSupport_iff, hco, Set.mem_singleton_iff]
    by_cases hs : s = t₀ <;> simp [hs]
  have _ : Nontrivial (Sum.elim Rloc Kfld t) := nontrivial_sumElim_factor t
  have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦
    one_ne_zero ((by simp [hco, htt₀] : coordAt y₀ t = 1).symm.trans (h0 ▸ coordAt_zero t))
  have hy₀_zd : y₀ ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
    rw [Ring.nonZeroZeroDivisors_eq_diff_zero]
    exact ⟨mem_zeroDivisors_splitArtinianProd_iff.mpr (hsupp ▸ ⟨t₀, rfl⟩), hy₀_ne0⟩
  exact ⟨⟨y₀, hy₀_zd⟩, by simp [hco], fun s hs ↦ by simp [hco, hs], hsupp⟩

/-- Characterization of core vertices of the zero-divisor graph on `SplitArtinianProd Rloc Kfld`
under `∀ i, ¬ IsReduced (Rloc i)`: a vertex `x` lies in `graphCore` if and only if `x` lies in the
nilradical or equals `fldSingle j c` for some field coordinate `j` and unit `c : (Kfld j)ˣ`. -/
theorem mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)) :
    x ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) ↔
      x.1 ∈ nilradical (SplitArtinianProd Rloc Kfld) ∨
        ∃ (j : Fin m) (c : (Kfld j)ˣ), x.1 = fldSingle j (c : Kfld j) := by
  refine ⟨fun hx_core ↦ ?_, fun h ↦ ?_⟩
  · by_cases hU : unitSupport x.1 = ∅
    · exact Or.inl (mem_nilradical_splitArtinianProd_iff_unitSupport_eq_empty.mpr hU)
    · obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hU
      have ht₀_not : t₀ ∉ nonUnitSupport x.1 := by
        rw [nonUnitSupport_eq_compl_unitSupport]; exact fun h ↦ h ht₀
      by_cases hcase2 : ∃ t ∈ nonUnitSupport x.1, coordAt x.1 t ≠ 0
      · obtain ⟨t, htx, hxt_ne0⟩ := hcase2
        have htt₀ : t ≠ t₀ := fun heq ↦ ht₀_not (heq ▸ htx)
        obtain ⟨y, _, hy_one, hy_supp⟩ :=
          exists_zero_one_zds_of_ne (Rloc := Rloc) (Kfld := Kfld) htt₀
        have hxy : x ≠ y := fun heq ↦ (mem_nonUnitSupport_iff.mp htx)
          (congrArg Subtype.val heq ▸ by rw [hy_one t htt₀]; exact isUnit_one)
        have hdisj : nonUnitSupport x.1 ∩ nonUnitSupport y.1 = ∅ := by
          rw [hy_supp, Set.inter_singleton_eq_empty]; exact ht₀_not
        have hmul_ne : x.1 * y.1 ≠ 0 := fun hmul ↦ hxt_ne0 <| by
          have hc : coordAt (x.1 * y.1) t = 0 := hmul ▸ coordAt_zero t
          rwa [coordAt_mul, hy_one t htt₀, mul_one] at hc
        have hd3 := (zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff hxy).mpr ⟨hdisj, hmul_ne⟩
        exact False.elim ((mem_graphCore_iff.mp hx_core) (mem_graphBoundary_iff_dist.mpr ⟨y, hd3⟩))
      · push Not at hcase2
        by_cases hsub1 : ∃ t₁ ∈ unitSupport x.1, t₁ ≠ t₀
        · obtain ⟨t₁, ht₁, ht₁t₀⟩ := hsub1
          obtain ⟨y, hy_zero, hy_one, hy_supp⟩ :=
            exists_zero_one_zds_of_ne (Rloc := Rloc) (Kfld := Kfld) ht₁t₀
          have _ : Nontrivial (Sum.elim Rloc Kfld t₀) := nontrivial_sumElim_factor t₀
          have _ : Nontrivial (Sum.elim Rloc Kfld t₁) := nontrivial_sumElim_factor t₁
          have hxy : x ≠ y := fun heq ↦ by
            have hu : IsUnit (coordAt x.1 t₀) := mem_unitSupport_iff.mp ht₀
            rw [congrArg Subtype.val heq, hy_zero] at hu; exact not_isUnit_zero hu
          have hdisj : nonUnitSupport x.1 ∩ nonUnitSupport y.1 = ∅ := by
            rw [hy_supp, Set.inter_singleton_eq_empty]; exact ht₀_not
          have hmul_ne : x.1 * y.1 ≠ 0 := fun hmul ↦ (mem_unitSupport_iff.mp ht₁).ne_zero <| by
            have hc : coordAt (x.1 * y.1) t₁ = 0 := hmul ▸ coordAt_zero t₁
            rwa [coordAt_mul, hy_one t₁ ht₁t₀, mul_one] at hc
          have hd3 :=
            (zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff hxy).mpr ⟨hdisj, hmul_ne⟩
          exact False.elim
            ((mem_graphCore_iff.mp hx_core) (mem_graphBoundary_iff_dist.mpr ⟨y, hd3⟩))
        · push Not at hsub1
          have hx_zero_of_ne : ∀ s : Fin k ⊕ Fin m, s ≠ t₀ → coordAt x.1 s = 0 := fun s hs ↦
            hcase2 s (by
              rw [nonUnitSupport_eq_compl_unitSupport, Set.mem_compl_iff]
              exact fun hsU ↦ hs (hsub1 s hsU))
          cases t₀ with
          | inl i =>
            classical
            obtain ⟨m₀, hm₀⟩ := nonempty_nonZeroZeroDivisors_of_not_isReduced (hNR i)
            rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero] at hm₀
            obtain ⟨hm₀_max, hm₀_ne0⟩ := hm₀
            let y₀ : SplitArtinianProd Rloc Kfld := (Function.update 1 i m₀, 1)
            have hy₀_i : y₀.1 i = m₀ := Function.update_self i m₀ 1
            have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦ hm₀_ne0 (hy₀_i ▸ congrFun (congrArg Prod.fst h0) i)
            have hy₀_supp : nonUnitSupport y₀ = {Sum.inl i} := by
              ext s
              cases s with
              | inl i' =>
                rw [inl_mem_nonUnitSupport_iff, Set.mem_singleton_iff, Sum.inl.injEq]
                by_cases hii' : i' = i
                · subst hii'; exact ⟨fun _ ↦ rfl, fun _ ↦ hy₀_i.symm ▸ hm₀_max⟩
                · rw [show y₀.1 i' = 1 from Function.update_of_ne hii' m₀ 1]
                  exact ⟨fun h1m ↦ False.elim
                    ((IsLocalRing.mem_maximalIdeal _).mp h1m isUnit_one), fun h ↦ absurd h hii'⟩
              | inr j =>
                rw [inr_mem_nonUnitSupport_iff, Set.mem_singleton_iff]
                exact ⟨fun h01 ↦ False.elim (one_ne_zero (h01 : (1 : Kfld j) = 0)),
                  fun h ↦ nomatch h⟩
            have hy₀_zd : y₀ ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
              rw [Ring.nonZeroZeroDivisors_eq_diff_zero]
              exact ⟨mem_zeroDivisors_splitArtinianProd_iff.mpr (hy₀_supp ▸ ⟨Sum.inl i, rfl⟩),
                hy₀_ne0⟩
            let y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := ⟨y₀, hy₀_zd⟩
            have hxi_unit : IsUnit (x.1.1 i) := mem_unitSupport_iff.mp ht₀
            have hxy : x ≠ y := fun heq ↦ by
              have heq_i : x.1.1 i = m₀ :=
                (congrFun (congrArg Prod.fst (congrArg Subtype.val heq)) i).trans hy₀_i
              exact (IsLocalRing.mem_maximalIdeal _).mp hm₀_max (heq_i ▸ hxi_unit)
            have hdisj : nonUnitSupport x.1 ∩ nonUnitSupport y.1 = ∅ := by
              change nonUnitSupport x.1 ∩ nonUnitSupport y₀ = ∅
              rw [hy₀_supp, Set.inter_singleton_eq_empty]; exact ht₀_not
            have hmul_ne : x.1 * y.1 ≠ 0 := fun hmul ↦ hm₀_ne0 <|
              hxi_unit.mul_right_eq_zero.mp <| by
                calc x.1.1 i * m₀ = x.1.1 i * y₀.1 i := by rw [hy₀_i]
                  _ = (x.1 * y.1).1 i := rfl
                  _ = 0 := by rw [hmul]; rfl
            have hd3 :=
              (zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff hxy).mpr ⟨hdisj, hmul_ne⟩
            exact False.elim
              ((mem_graphCore_iff.mp hx_core) (mem_graphBoundary_iff_dist.mpr ⟨y, hd3⟩))
          | inr j =>
            have hxj_unit : IsUnit (x.1.2 j) := mem_unitSupport_iff.mp ht₀
            refine Or.inr ⟨j, hxj_unit.unit, ext_coordAt fun s ↦ ?_⟩
            cases s with
            | inl i =>
              rw [hx_zero_of_ne (Sum.inl i) (fun h ↦ nomatch h), coordAt_fldSingle_inl]
            | inr j' =>
              by_cases hjj' : j' = j
              · subst hjj'
                rw [coordAt_inr, coordAt_fldSingle_same, IsUnit.unit_spec]
              · rw [hx_zero_of_ne (Sum.inr j') (fun h ↦ hjj' (Sum.inr.inj h)),
                  coordAt_fldSingle_inr_of_ne hjj']
  · rw [mem_graphCore_iff, mem_graphBoundary_iff_dist]
    rintro ⟨y, hd3⟩
    have hxy : x ≠ y := fun heq ↦ by subst heq; simp at hd3
    obtain ⟨hdisj, hmul_ne⟩ :=
      (zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff hxy).mp hd3
    obtain ⟨ty, hty⟩ := mem_zeroDivisors_splitArtinianProd_iff.mp
      (Ring.nonZeroZeroDivisors_subset_zeroDivisors y.2)
    rcases h with hx_nil | ⟨j, c, hx_eq⟩
    · have hU : unitSupport x.1 = ∅ :=
        mem_nilradical_splitArtinianProd_iff_unitSupport_eq_empty.mp hx_nil
      have htx : ty ∈ nonUnitSupport x.1 := by
        rw [nonUnitSupport_eq_compl_unitSupport, hU, Set.compl_empty]; trivial
      exact Set.eq_empty_iff_forall_notMem.mp hdisj ty ⟨htx, hty⟩
    · have hy_inr : ty = Sum.inr j := by
        by_contra hne
        have htx : ty ∈ nonUnitSupport x.1 := by
          cases ty with
          | inl i =>
            rw [inl_mem_nonUnitSupport_iff, hx_eq, fst_fldSingle, Pi.zero_apply]
            exact Submodule.zero_mem _
          | inr j' =>
            rw [inr_mem_nonUnitSupport_iff, hx_eq, snd_fldSingle,
              Pi.single_eq_of_ne (fun h ↦ hne (congrArg Sum.inr h))]
        exact Set.eq_empty_iff_forall_notMem.mp hdisj ty ⟨htx, hty⟩
      subst hy_inr
      have hyj : y.1.2 j = 0 := inr_mem_nonUnitSupport_iff.mp hty
      apply hmul_ne
      rw [hx_eq, fldSingle_mul, hyj, mul_zero, fldSingle_zero]

/-- Nilpotence formulation of `mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff`. -/
theorem mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff_isNilpotent
    (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)) :
    x ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) ↔
      IsNilpotent x.1 ∨ ∃ (j : Fin m) (c : (Kfld j)ˣ), x.1 = fldSingle j (c : Kfld j) := by
  rw [mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR, mem_nilradical]

/-- Every vertex of `SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)` lying in the
nilradical belongs to `graphCore`. -/
theorem mem_graphCore_of_mem_nilradical_splitArtinianProd
    {x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)}
    (hx : x.1 ∈ nilradical (SplitArtinianProd Rloc Kfld)) :
    x ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) := by
  rw [mem_graphCore_iff, mem_graphBoundary_iff_dist]
  rintro ⟨y, hd3⟩
  have hxy : x ≠ y := fun heq ↦ by subst heq; simp at hd3
  obtain ⟨hdisj, -⟩ := (zeroDivisorGraph_dist_eq_three_splitArtinianProd_iff hxy).mp hd3
  obtain ⟨ty, hty⟩ := mem_zeroDivisors_splitArtinianProd_iff.mp
    (Ring.nonZeroZeroDivisors_subset_zeroDivisors y.2)
  have hU : unitSupport x.1 = ∅ :=
    mem_nilradical_splitArtinianProd_iff_unitSupport_eq_empty.mp hx
  have htx : ty ∈ nonUnitSupport x.1 := by
    rw [nonUnitSupport_eq_compl_unitSupport, hU, Set.compl_empty]; trivial
  exact Set.eq_empty_iff_forall_notMem.mp hdisj ty ⟨htx, hty⟩

/-- Any nonzero maximal-ideal singleton `locSingle i a` lies in the nilradical of
`SplitArtinianProd Rloc Kfld`. -/
theorem locSingle_mem_nilradical {i : Fin k} {a : Rloc i}
    (ha : a ∈ IsLocalRing.maximalIdeal (Rloc i)) :
    locSingle (Kfld := Kfld) i a ∈ nilradical (SplitArtinianProd Rloc Kfld) := by
  rw [mem_nilradical_splitArtinianProd_iff]
  refine ⟨fun i' ↦ ?_, snd_locSingle i a⟩
  by_cases h : i' = i
  · subst h; simpa [fst_locSingle] using ha
  · simp [fst_locSingle, Pi.single_eq_of_ne h]

/-- Set-image description of `graphCore` of the zero-divisor graph on `SplitArtinianProd Rloc Kfld`
matching $C(\Gamma(R)) = (N(R) \cup \varepsilon_1 R \cup \cdots \cup \varepsilon_m R) \setminus
\{0\}$. -/
theorem image_val_graphCore_zeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m) :
    Subtype.val '' graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) =
      ((nilradical (SplitArtinianProd Rloc Kfld) : Set _) ∪
        ⋃ j : Fin m,
          (Ideal.span {fldIdem (Rloc := Rloc) (Kfld := Kfld) j} :
            Set (SplitArtinianProd Rloc Kfld))) \ {0} := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_core, rfl⟩
    refine ⟨?_, x.2.1⟩
    rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR x).mp hx_core with
      hx_nil | ⟨j, c, hx_eq⟩
    · exact Or.inl hx_nil
    · exact Or.inr
        (Set.mem_iUnion.mpr ⟨j, mem_span_singleton_fldIdem_iff.mpr ⟨(c : Kfld j), hx_eq⟩⟩)
  · rintro ⟨hw_union, hw_ne0⟩
    have hw_ne0' : w ≠ 0 := hw_ne0
    rcases hw_union with hw_nil | hw_iUnion
    · have hw_zd : w ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
        mem_nonZeroZeroDivisors_of_isNilpotent_of_ne_zero (mem_nilradical.mp hw_nil) hw_ne0'
      exact ⟨⟨w, hw_zd⟩,
        (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR ⟨w, hw_zd⟩).mpr (Or.inl hw_nil),
        rfl⟩
    · obtain ⟨j, hw_span⟩ := Set.mem_iUnion.mp hw_iUnion
      obtain ⟨c, rfl⟩ := mem_span_singleton_fldIdem_iff.mp hw_span
      have hc0 : c ≠ 0 := mt (fun h ↦ fldSingle_eq_zero_iff.mpr h) hw_ne0'
      have hw_zd := fldSingle_mem_nonZeroZeroDivisors (Rloc := Rloc) hNF hc0
      exact ⟨⟨_, hw_zd⟩,
        (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR ⟨_, hw_zd⟩).mpr
          (Or.inr ⟨j, Units.mk0 c hc0, rfl⟩), rfl⟩

/-- Set-image description of `graphBoundary` of the zero-divisor graph on
`SplitArtinianProd Rloc Kfld`:
$B(\Gamma(R)) = Z^*(R) \setminus (N(R) \cup \varepsilon_1 R \cup \cdots \cup \varepsilon_m R)$. -/
theorem image_val_graphBoundary_zeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    Subtype.val '' graphBoundary (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) =
      Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) \
        ((nilradical (SplitArtinianProd Rloc Kfld) : Set _) ∪
          ⋃ j : Fin m,
            (Ideal.span {fldIdem (Rloc := Rloc) (Kfld := Kfld) j} :
              Set (SplitArtinianProd Rloc Kfld))) := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_bd, rfl⟩
    refine ⟨x.2, fun h ↦ (mem_graphCore_iff.mp ?_) hx_bd⟩
    rw [mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR]
    rcases h with hx_nil | hx_iUnion
    · exact Or.inl hx_nil
    · obtain ⟨j, hx_span⟩ := Set.mem_iUnion.mp hx_iUnion
      obtain ⟨c, hxc⟩ := mem_span_singleton_fldIdem_iff.mp hx_span
      have hc0 : c ≠ 0 := fun h0 ↦ x.2.1 (by rw [hxc, h0, fldSingle_zero])
      exact Or.inr ⟨j, Units.mk0 c hc0, hxc⟩
  · rintro ⟨hw_zd, hnot⟩
    refine ⟨⟨w, hw_zd⟩, ?_, rfl⟩
    by_contra hnbd
    have hcore : (⟨w, hw_zd⟩ : Ring.nonZeroZeroDivisors _) ∈
        graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
      mem_graphCore_iff.mpr hnbd
    apply hnot
    rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR ⟨w, hw_zd⟩).mp hcore with
      hw_nil | ⟨j, c, heq⟩
    · exact Or.inl hw_nil
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, mem_span_singleton_fldIdem_iff.mpr ⟨(c : Kfld j), heq⟩⟩)

/-- Specialization of the core description when `m = 0`: the core equals `nilradical \ {0}`. -/
theorem image_val_graphCore_zeroDivisorGraph_splitArtinianProd_of_m_eq_zero
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hm : m = 0) :
    Subtype.val '' graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) =
      (nilradical (SplitArtinianProd Rloc Kfld) : Set _) \ {0} := by
  by_cases hk : 1 ≤ k
  · rw [image_val_graphCore_zeroDivisorGraph_splitArtinianProd hNR (Or.inl hk)]
    have hemp : (⋃ j : Fin m,
        (Ideal.span {fldIdem (Rloc := Rloc) (Kfld := Kfld) j} :
          Set (SplitArtinianProd Rloc Kfld))) = ∅ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun j ↦ Fin.elim0 (hm ▸ j)
    rw [hemp, Set.union_empty]
  · have hk0 : k = 0 := by omega
    have hsub : Subsingleton (SplitArtinianProd Rloc Kfld) :=
      ⟨fun a b ↦ Prod.ext (funext fun i ↦ Fin.elim0 (hk0 ▸ i))
        (funext fun j ↦ Fin.elim0 (hm ▸ j))⟩
    ext w
    exact ⟨by rintro ⟨x, -, rfl⟩; exact False.elim (x.2.1 (Subsingleton.elim x.1 0)),
      fun ⟨_, hw0⟩ ↦ False.elim (hw0 (Subsingleton.elim w 0))⟩

/-- Specialization to a single local factor (`k = 1, m = 0`): every vertex of
`SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)` lies in `graphCore`. -/
theorem graphCore_zeroDivisorGraph_splitArtinianProd_eq_univ (hk : k = 1) (hm : m = 0) :
    graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  refine mem_graphCore_of_mem_nilradical_splitArtinianProd ?_
  rw [mem_nilradical_splitArtinianProd_iff_unitSupport_eq_empty, Set.eq_empty_iff_forall_notMem]
  obtain ⟨t, ht⟩ := mem_zeroDivisors_splitArtinianProd_iff.mp
    (Ring.nonZeroZeroDivisors_subset_zeroDivisors x.2)
  intro s hs
  cases s with
  | inl i =>
    cases t with
    | inl i' =>
      have hii' : i = i' := Fin.ext (by omega)
      subst hii'
      exact ht hs
    | inr j => exact Fin.elim0 (hm ▸ j)
  | inr j => exact Fin.elim0 (hm ▸ j)

/-- When `k = 1` and `m = 0`, `(SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).ediam`
is at most `2`. -/
theorem zeroDivisorGraph_ediam_le_two_splitArtinianProd (hk : k = 1) (hm : m = 0) :
    (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).ediam ≤ 2 := by
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  have hx : x ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) := by
    rw [graphCore_zeroDivisorGraph_splitArtinianProd_eq_univ hk hm]; trivial
  exact (mem_graphCore_iff_edist_le_two
    (SimpleGraph.zeroDivisorGraph_ediam_le_three _)).mp hx y

/-- When `k = 1` and `m = 0`, `(SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).diam`
is at most `2`. -/
theorem zeroDivisorGraph_diam_le_two_splitArtinianProd (hk : k = 1) (hm : m = 0) :
    (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (zeroDivisorGraph_ediam_le_two_splitArtinianProd hk hm)

/-- Specialization to a product of fields (`k = 0`): a vertex `x` lies in `graphCore` if and only
if `x` has a unique nonzero field coordinate. -/
theorem mem_graphCore_zeroDivisorGraph_splitArtinianProd_of_k_eq_zero_iff (hk : k = 0)
    (x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)) :
    x ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) ↔
      ∃! j : Fin m, x.1.2 j ≠ 0 := by
  have hNR : ∀ i : Fin k, ¬ IsReduced (Rloc i) := fun i ↦ Fin.elim0 (hk ▸ i)
  rw [mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR]
  refine ⟨?_, fun ⟨j, hj_ne, hj_uniq⟩ ↦ ?_⟩
  · rintro (hx_nil | ⟨j, c, hx_eq⟩)
    · obtain ⟨-, hx2⟩ := mem_nilradical_splitArtinianProd_iff.mp hx_nil
      exact False.elim (x.2.1 (Prod.ext (funext fun i ↦ Fin.elim0 (hk ▸ i)) hx2))
    · refine ⟨j, by simp [hx_eq, snd_fldSingle, c.ne_zero], fun j' hj' ↦ ?_⟩
      by_contra hne
      simp [hx_eq, snd_fldSingle, Pi.single_eq_of_ne hne] at hj'
  · refine Or.inr ⟨j, Units.mk0 (x.1.2 j) hj_ne, Prod.ext ?_ (funext fun j' ↦ ?_)⟩
    · exact funext fun i ↦ Fin.elim0 (hk ▸ i)
    · by_cases hjj' : j' = j
      · subst hjj'; simp [snd_fldSingle]
      · rw [snd_fldSingle, Pi.single_eq_of_ne hjj']
        exact Classical.not_not.mp fun hne0 ↦ hjj' (hj_uniq j' hne0)

end SplitArtinianCore

section LocalArtinianCore

variable (S : Type*) [CommRing S] [IsLocalRing S] [IsArtinianRing S]

/-- Over any commutative Artinian local ring `S`, `(SimpleGraph.zeroDivisorGraph S).ediam ≤ 2`. -/
theorem zeroDivisorGraph_ediam_le_two_of_isLocalRing :
    (SimpleGraph.zeroDivisorGraph S).ediam ≤ 2 := by
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [zeroDivisorGraph_edist_le_two_iff hxy]
    obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := S)
    have hx_max : x.1 ∈ IsLocalRing.maximalIdeal S :=
      ((Set.ext_iff.mp nonZeroZeroDivisors_eq_maximalIdeal_diff_zero x.1).mp x.2).1
    have hy_max : y.1 ∈ IsLocalRing.maximalIdeal S :=
      ((Set.ext_iff.mp nonZeroZeroDivisors_eq_maximalIdeal_diff_zero y.1).mp y.2).1
    refine Or.inr ((Submodule.ne_bot_iff _).mpr ⟨s, ⟨?_, ?_⟩, hs_ne⟩)
    · exact mem_elemAnnihilator_iff.mpr (mem_localSocle_iff.mp hs_soc x.1 hx_max)
    · exact mem_elemAnnihilator_iff.mpr (mem_localSocle_iff.mp hs_soc y.1 hy_max)

/-- Over any commutative Artinian local ring `S`, `(SimpleGraph.zeroDivisorGraph S).diam ≤ 2`. -/
theorem zeroDivisorGraph_diam_le_two_of_isLocalRing :
    (SimpleGraph.zeroDivisorGraph S).diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (zeroDivisorGraph_ediam_le_two_of_isLocalRing S)

/-- Over any commutative Artinian local ring `S`, `graphCore (SimpleGraph.zeroDivisorGraph S)` is
`Set.univ`. -/
theorem graphCore_zeroDivisorGraph_eq_univ_of_isLocalRing :
    graphCore (SimpleGraph.zeroDivisorGraph S) = Set.univ :=
  graphCore_eq_univ_of_ediam_le_two (zeroDivisorGraph_ediam_le_two_of_isLocalRing S)

/-- Over any commutative Artinian local ring `S`, `graphCore (compressedZeroDivisorGraph S)` is
`Set.univ`. -/
theorem graphCore_compressedZeroDivisorGraph_eq_univ_of_isLocalRing :
    graphCore (compressedZeroDivisorGraph S) = Set.univ := by
  rw [graphCore_compressedZeroDivisorGraph_eq_image,
    graphCore_zeroDivisorGraph_eq_univ_of_isLocalRing, Set.image_univ,
    (toCompressedVertex_surjective S).range_eq]

/-- Over any commutative Artinian local ring `S`, `graphCore (associateClassGraph S)` is
`Set.univ`. -/
theorem graphCore_associateClassGraph_eq_univ_of_isLocalRing :
    graphCore (associateClassGraph S) = Set.univ := by
  rw [graphCore_associateClassGraph_eq_image,
    graphCore_zeroDivisorGraph_eq_univ_of_isLocalRing, Set.image_univ,
    (toAssociateVertex_surjective S).range_eq]

/-- Over any commutative Artinian local ring `S`, `coreDominatingSet (compressedZeroDivisorGraph S)`
coincides with `(compressedZeroDivisorGraph S).universalVerts`. -/
theorem coreDominatingSet_compressedZeroDivisorGraph_eq_universalVerts_of_isLocalRing :
    coreDominatingSet (compressedZeroDivisorGraph S) =
      (compressedZeroDivisorGraph S).universalVerts :=
  coreDominatingSet_eq_universalVerts_of_graphCore_eq_univ
    (graphCore_compressedZeroDivisorGraph_eq_univ_of_isLocalRing S)

end LocalArtinianCore

end CoreAndBoundary

/-! ### 3. Core-Dominating Vertices Lie in the Core -/

section CoreDominationInCore

section SplitArtinianBoundaryAdj

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
  [∀ j, Field (Kfld j)]

/-- On `SplitArtinianProd Rloc Kfld` with non-reduced local factors, every boundary vertex of
`SimpleGraph.zeroDivisorGraph` has a neighbor in `graphCore`. -/
theorem exists_adj_graphCore_zeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i))
    {z : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)}
    (hz : z ∈ graphBoundary (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :
    ∃ y ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)),
      (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)).Adj z y := by
  have hNF : 1 ≤ k ∨ 2 ≤ m := one_le_or_two_le_of_mem_nonZeroZeroDivisors hNR z
  obtain ⟨t, ht⟩ := mem_zeroDivisors_splitArtinianProd_iff.mp
    (Ring.nonZeroZeroDivisors_subset_zeroDivisors z.2)
  cases t with
  | inl i =>
    have hzi : z.1.1 i ∈ IsLocalRing.maximalIdeal (Rloc i) := inl_mem_nonUnitSupport_iff.mp ht
    obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := Rloc i)
    let y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
      ⟨locSingle i s, locSingle_mem_nonZeroZeroDivisors_of_mem_localSocle (hNR i) hs_soc hs_ne⟩
    have hy_core : y ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
      mem_graphCore_of_mem_nilradical_splitArtinianProd
        (locSingle_mem_nilradical (localSocle_le_maximalIdeal (hNR i) hs_soc))
    have hzy_ne : z ≠ y := fun heq ↦ (mem_graphCore_iff.mp hy_core) (heq ▸ hz)
    have hmul : z.1 * y.1 = 0 := by
      change z.1 * locSingle i s = 0
      rw [mul_locSingle, mem_localSocle_iff.mp hs_soc (z.1.1 i) hzi, locSingle_zero]
    exact ⟨y, hy_core, SimpleGraph.zeroDivisorGraph_adj.mpr ⟨hzy_ne, hmul⟩⟩
  | inr j =>
    have hzj : z.1.2 j = 0 := inr_mem_nonUnitSupport_iff.mp ht
    let y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
      ⟨fldIdem j, fldIdem_mem_nonZeroZeroDivisors hNF j⟩
    have hy_core : y ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
      (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR y).mpr
        (Or.inr ⟨j, 1, fldIdem_def j⟩)
    have hzy_ne : z ≠ y := fun heq ↦ (mem_graphCore_iff.mp hy_core) (heq ▸ hz)
    have hmul : z.1 * y.1 = 0 := by
      change z.1 * fldIdem j = 0
      rw [mul_fldIdem, hzj, fldSingle_zero]
    exact ⟨y, hy_core, SimpleGraph.zeroDivisorGraph_adj.mpr ⟨hzy_ne, hmul⟩⟩

/-- On `SplitArtinianProd Rloc Kfld` with non-reduced local factors, every boundary vertex of
`associateClassGraph` has a neighbor in `graphCore`. -/
theorem exists_adj_graphCore_associateClassGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i))
    {u : AssociateVertex (SplitArtinianProd Rloc Kfld)}
    (hu : u ∈ graphBoundary (associateClassGraph (SplitArtinianProd Rloc Kfld))) :
    ∃ v ∈ graphCore (associateClassGraph (SplitArtinianProd Rloc Kfld)),
      (associateClassGraph (SplitArtinianProd Rloc Kfld)).Adj u v := by
  induction u using AssociateVertex.ind with | mk z =>
  have hz : z ∈ graphBoundary (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
    toAssociateVertex_mem_graphBoundary_iff.mp hu
  obtain ⟨y, hy_core, hadj⟩ := exists_adj_graphCore_zeroDivisorGraph_splitArtinianProd hNR hz
  have hv_core : toAssociateVertex _ y ∈
      graphCore (associateClassGraph (SplitArtinianProd Rloc Kfld)) :=
    toAssociateVertex_mem_graphCore_iff.mpr hy_core
  have huv_ne : toAssociateVertex _ z ≠ toAssociateVertex _ y :=
    fun heq ↦ (mem_graphCore_iff.mp hv_core) (heq ▸ hu)
  exact ⟨toAssociateVertex _ y, hv_core,
    associateClassGraph_adj_mk_iff_ne.mpr ⟨huv_ne, (SimpleGraph.zeroDivisorGraph_adj.mp hadj).2⟩⟩

/-- On `SplitArtinianProd Rloc Kfld` with non-reduced local factors, every boundary vertex of
`compressedZeroDivisorGraph` has a neighbor in `graphCore`. -/
theorem exists_adj_graphCore_compressedZeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i))
    {u : CompressedVertex (SplitArtinianProd Rloc Kfld)}
    (hu : u ∈ graphBoundary (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :
    ∃ v ∈ graphCore (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)),
      (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)).Adj u v := by
  induction u using CompressedVertex.ind with | mk z =>
  have hz : z ∈ graphBoundary (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
    toCompressedVertex_mem_graphBoundary_iff.mp hu
  obtain ⟨y, hy_core, hadj⟩ := exists_adj_graphCore_zeroDivisorGraph_splitArtinianProd hNR hz
  have hv_core : toCompressedVertex _ y ∈
      graphCore (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
    toCompressedVertex_mem_graphCore_iff.mpr hy_core
  have huv_ne : toCompressedVertex _ z ≠ toCompressedVertex _ y :=
    fun heq ↦ (mem_graphCore_iff.mp hv_core) (heq ▸ hu)
  exact ⟨toCompressedVertex _ y, hv_core,
    compressedZeroDivisorGraph_adj_mk_iff_ne.mpr
      ⟨huv_ne, (SimpleGraph.zeroDivisorGraph_adj.mp hadj).2⟩⟩

/-- `coreDominatingSet ⊆ graphCore` for `SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)`
when all local factors are non-reduced. -/
theorem coreDominatingSet_zeroDivisorGraph_splitArtinianProd_subset_graphCore
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) ⊆
      graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
  coreDominatingSet_subset_graphCore_of_forall_boundary_adj
    (SimpleGraph.zeroDivisorGraph_ediam_le_three _)
    fun _ hz ↦ exists_adj_graphCore_zeroDivisorGraph_splitArtinianProd hNR hz

/-- `coreDominatingSet ⊆ graphCore` for `associateClassGraph (SplitArtinianProd Rloc Kfld)` when all
local factors are non-reduced. -/
theorem coreDominatingSet_associateClassGraph_splitArtinianProd_subset_graphCore
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    coreDominatingSet (associateClassGraph (SplitArtinianProd Rloc Kfld)) ⊆
      graphCore (associateClassGraph (SplitArtinianProd Rloc Kfld)) :=
  coreDominatingSet_subset_graphCore_of_forall_boundary_adj
    (associateClassGraph_ediam_le_three _)
    fun _ hu ↦ exists_adj_graphCore_associateClassGraph_splitArtinianProd hNR hu

/-- `coreDominatingSet ⊆ graphCore` for `compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)`
when all local factors are non-reduced. -/
theorem coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd_subset_graphCore
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) ⊆
      graphCore (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
  coreDominatingSet_subset_graphCore_of_forall_boundary_adj
    (compressedZeroDivisorGraph_ediam_le_three _)
    fun _ hu ↦ exists_adj_graphCore_compressedZeroDivisorGraph_splitArtinianProd hNR hu

end SplitArtinianBoundaryAdj

private lemma coreDominatingSet_subset_graphCore_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hH : coreDominatingSet H ⊆ graphCore H) :
    coreDominatingSet G ⊆ graphCore G :=
  fun _ hv ↦ (mem_graphCore_map_iff e).mp (hH ((mem_coreDominatingSet_map_iff e).mpr hv))

/-- For every commutative Artinian ring `R`, every core-dominating vertex of
`SimpleGraph.zeroDivisorGraph R` belongs to `graphCore (SimpleGraph.zeroDivisorGraph R)`. -/
theorem coreDominatingSet_zeroDivisorGraph_subset_graphCore (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    coreDominatingSet (SimpleGraph.zeroDivisorGraph R) ⊆
      graphCore (SimpleGraph.zeroDivisorGraph R) := by
  obtain ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨e⟩⟩ :=
    exists_splitArtinianProd_ringEquiv R
  exact coreDominatingSet_subset_graphCore_of_iso e.zeroDivisorGraphIso
    (coreDominatingSet_zeroDivisorGraph_splitArtinianProd_subset_graphCore hNR)

/-- For every commutative Artinian ring `R`, every core-dominating vertex of
`associateClassGraph R` belongs to `graphCore (associateClassGraph R)`. -/
theorem coreDominatingSet_associateClassGraph_subset_graphCore (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    coreDominatingSet (associateClassGraph R) ⊆ graphCore (associateClassGraph R) := by
  obtain ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨e⟩⟩ :=
    exists_splitArtinianProd_ringEquiv R
  exact coreDominatingSet_subset_graphCore_of_iso (associateClassGraphIso e)
    (coreDominatingSet_associateClassGraph_splitArtinianProd_subset_graphCore hNR)

/-- For every commutative Artinian ring `R`, every core-dominating vertex of
`compressedZeroDivisorGraph R` belongs to `graphCore (compressedZeroDivisorGraph R)`. -/
theorem coreDominatingSet_compressedZeroDivisorGraph_subset_graphCore (R : Type u) [CommRing R]
    [IsArtinianRing R] :
    coreDominatingSet (compressedZeroDivisorGraph R) ⊆
      graphCore (compressedZeroDivisorGraph R) := by
  obtain ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨e⟩⟩ :=
    exists_splitArtinianProd_ringEquiv R
  exact coreDominatingSet_subset_graphCore_of_iso (compressedZeroDivisorGraphIso e)
    (coreDominatingSet_compressedZeroDivisorGraph_splitArtinianProd_subset_graphCore hNR)

end CoreDominationInCore

/-! ### 4. Classification and Cardinality of $D(\Gamma(R))$ -/

section SocleProdExplicit

variable {k m : ℕ} (Rloc : Fin k → Type u) (Kfld : Fin m → Type u)
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]

/-- The product socle subset $\mathrm{Soc}\,R_1 \times \cdots \times \mathrm{Soc}\,R_k \times 0$ in
`SplitArtinianProd Rloc Kfld`. -/
def socleProdSet : Set (SplitArtinianProd Rloc Kfld) :=
  {x | (∀ i : Fin k, x.1 i ∈ localSocle (Rloc i)) ∧ x.2 = 0}

/-- Definitional unfolding of `socleProdSet`. -/
theorem socleProdSet_def :
    socleProdSet Rloc Kfld = {x | (∀ i : Fin k, x.1 i ∈ localSocle (Rloc i)) ∧ x.2 = 0} := rfl

/-- Equivalence identifying `socleProdSet Rloc Kfld` with `∀ i : Fin k, localSocle (Rloc i)`. -/
def socleProdSetEquivPi : socleProdSet Rloc Kfld ≃ ∀ i : Fin k, localSocle (Rloc i) where
  toFun x i := ⟨x.1.1 i, x.2.1 i⟩
  invFun f := ⟨(fun i ↦ (f i).1, 0), fun i ↦ (f i).2, rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.2.symm)
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

/-- Definitional unfolding of `socleProdSetEquivPi`. -/
theorem socleProdSetEquivPi_def (x : socleProdSet Rloc Kfld) (i : Fin k) :
    (socleProdSetEquivPi Rloc Kfld x i : Rloc i) = x.1.1 i := rfl

end SocleProdExplicit

section SocleProdImplicit

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]

/-- Membership characterization for `socleProdSet`. -/
@[simp, grind =]
theorem mem_socleProdSet_iff {x : SplitArtinianProd Rloc Kfld} :
    x ∈ socleProdSet Rloc Kfld ↔ (∀ i : Fin k, x.1 i ∈ localSocle (Rloc i)) ∧ x.2 = 0 := Iff.rfl

/-- `0` belongs to `socleProdSet Rloc Kfld`. -/
theorem zero_mem_socleProdSet : (0 : SplitArtinianProd Rloc Kfld) ∈ socleProdSet Rloc Kfld :=
  ⟨fun i ↦ Submodule.zero_mem (localSocle (Rloc i)), rfl⟩

/-- `locSingle i s` belongs to `socleProdSet Rloc Kfld` whenever `s ∈ localSocle (Rloc i)`. -/
theorem locSingle_mem_socleProdSet {i : Fin k} {s : Rloc i} (hs : s ∈ localSocle (Rloc i)) :
    locSingle (Kfld := Kfld) i s ∈ socleProdSet Rloc Kfld := by
  rw [mem_socleProdSet_iff]
  refine ⟨fun i' ↦ ?_, snd_locSingle i s⟩
  by_cases h : i' = i
  · subst h; simpa [fst_locSingle] using hs
  · simp [fst_locSingle, Pi.single_eq_of_ne h]

/-- Every element of `socleProdSet Rloc Kfld` annihilates every `fldSingle j c`. -/
theorem mul_fldSingle_eq_zero_of_mem_socleProdSet {x : SplitArtinianProd Rloc Kfld}
    (hx : x ∈ socleProdSet Rloc Kfld) (j : Fin m) (c : Kfld j) :
    x * fldSingle j c = 0 := by
  rw [mul_fldSingle, (mem_socleProdSet_iff.mp hx).2, Pi.zero_apply, zero_mul, fldSingle_zero]

/-- Evaluation of `socleProdSetEquivPi` at local index `i`. -/
@[simp, grind =]
theorem socleProdSetEquivPi_apply (x : socleProdSet Rloc Kfld) (i : Fin k) :
    (socleProdSetEquivPi Rloc Kfld x i : Rloc i) = x.1.1 i := rfl

/-- Inverse evaluation of `socleProdSetEquivPi`. -/
@[simp, grind =]
theorem socleProdSetEquivPi_symm_apply (f : ∀ i : Fin k, localSocle (Rloc i)) :
    (socleProdSetEquivPi Rloc Kfld |>.symm f : SplitArtinianProd Rloc Kfld) =
      (fun i ↦ (f i).1, 0) := rfl

end SocleProdImplicit

section TwoElemFields

/-- Number $t = \#\{j \mid |K_j| = 2\}$ of two-element factors in `Kfld`. -/
noncomputable def twoElemFieldCount {m : ℕ} (Kfld : Fin m → Type u) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun j ↦ ENat.card (Kfld j) = 2)).card

/-- Definitional unfolding of `twoElemFieldCount`. -/
theorem twoElemFieldCount_def {m : ℕ} (Kfld : Fin m → Type u) :
    twoElemFieldCount Kfld =
      ((Finset.univ : Finset (Fin m)).filter (fun j ↦ ENat.card (Kfld j) = 2)).card := rfl

/-- In a field `K` with `ENat.card K = 2`, every element is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_enatCard_eq_two {K : Type u} [Field K] (hK : ENat.card K = 2)
    (x : K) : x = 0 ∨ x = 1 := by
  classical
  have _ : Finite K := ENat.card_lt_top.mp (by rw [hK]; decide)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 := by
    have hc : (Fintype.card K : ℕ∞) = 2 := by rwa [← ENat.card_eq_coe_fintype_card]
    exact_mod_cast hc
  have hpair : ({0, 1} : Finset K).card = 2 := Finset.card_pair zero_ne_one
  have huniv : ({0, 1} : Finset K) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hpair, Finset.card_univ, hcard])
  simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({0, 1} : Finset K))

/-- A field `K` has `ENat.card K = 2` if and only if `K` is ring-isomorphic to `ZMod 2`. -/
theorem enatCard_field_eq_two_iff_ringEquiv_zmod_two (K : Type u) [Field K] :
    ENat.card K = 2 ↔ Nonempty (K ≃+* ZMod 2) := by
  refine ⟨fun hK ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · classical
    have h01 : ∀ x : K, x = 0 ∨ x = 1 := eq_zero_or_eq_one_of_enatCard_eq_two hK
    have h11 : (1 : K) + 1 = 0 :=
      (h01 (1 + 1)).elim id fun h1 ↦ False.elim (one_ne_zero (add_eq_left.mp h1))
    have ha01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    let iso : ZMod 2 ≃+* K :=
      { toFun := fun a ↦ if a = 0 then 0 else 1
        invFun := fun x ↦ if x = 0 then 0 else 1
        left_inv := fun a ↦ by rcases ha01 a with rfl | rfl <;> simp
        right_inv := fun x ↦ by rcases h01 x with rfl | rfl <;> simp
        map_mul' := fun a b ↦ by
          rcases ha01 a with rfl | rfl <;> rcases ha01 b with rfl | rfl <;> simp
        map_add' := fun a b ↦ by
          rcases ha01 a with rfl | rfl <;> rcases ha01 b with rfl | rfl
          · simp
          · simp
          · simp
          · simp [h2, h11] }
    exact ⟨iso.symm⟩
  · rw [ENat.card_congr e.toEquiv, ENat.card_eq_coe_fintype_card, ZMod.card]; rfl

private lemma exists_unit_ne_of_enatCard_ne_two {K : Type u} [Field K] (hK : ENat.card K ≠ 2)
    (c : Kˣ) : ∃ c' : Kˣ, c' ≠ c := by
  have hgt1 : 1 < ENat.card K := ENat.one_lt_card
  have h3 : 3 ≤ ENat.card K := by
    cases hc : ENat.card K with
    | top => exact le_top
    | coe n =>
      rw [hc] at hgt1 hK
      have hn1 : 1 < n := by exact_mod_cast hgt1
      have hn2 : n ≠ 2 := fun h ↦ hK (by rw [h]; rfl)
      exact_mod_cast (show 3 ≤ n by omega)
  obtain ⟨y, hy0, hyc⟩ := ENat.exists_ne_ne_of_three_le h3 0 (c : K)
  exact ⟨Units.mk0 y hy0, fun h ↦ hyc (by simpa using congrArg Units.val h)⟩

end TwoElemFields

section CoreDominatingClassificationAndCount

variable {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
  [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
  [∀ j, Field (Kfld j)]

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, `socleProdSet Rloc Kfld` is contained in the nilradical. -/
theorem socleProdSet_subset_nilradical (hNR : ∀ i, ¬ IsReduced (Rloc i)) :
    socleProdSet Rloc Kfld ⊆ (nilradical (SplitArtinianProd Rloc Kfld) : Set _) :=
  fun _ hx ↦ mem_nilradical_splitArtinianProd_iff.mpr
    ⟨fun i ↦ localSocle_le_maximalIdeal (hNR i) (hx.1 i), hx.2⟩

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, every nonzero element of `socleProdSet Rloc Kfld` is a
nonzero zero divisor. -/
theorem mem_nonZeroZeroDivisors_of_mem_socleProdSet_of_ne_zero (hNR : ∀ i, ¬ IsReduced (Rloc i))
    {x : SplitArtinianProd Rloc Kfld} (hx : x ∈ socleProdSet Rloc Kfld) (hx0 : x ≠ 0) :
    x ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
  mem_nonZeroZeroDivisors_of_isNilpotent_of_ne_zero
    (mem_nilradical.mp (socleProdSet_subset_nilradical hNR hx)) hx0

/-- Every element of `socleProdSet Rloc Kfld` annihilates the nilradical of
`SplitArtinianProd Rloc Kfld`. -/
theorem mul_eq_zero_of_mem_socleProdSet_of_mem_nilradical {x y : SplitArtinianProd Rloc Kfld}
    (hx : x ∈ socleProdSet Rloc Kfld) (hy : y ∈ nilradical (SplitArtinianProd Rloc Kfld)) :
    x * y = 0 := by
  obtain ⟨hx1, hx2⟩ := mem_socleProdSet_iff.mp hx
  obtain ⟨hy1, hy2⟩ := mem_nilradical_splitArtinianProd_iff.mp hy
  exact Prod.ext (funext fun i ↦ mem_localSocle_iff_mul_right.mp (hx1 i) (y.1 i) (hy1 i))
    (by simp [hx2, hy2])

/-- Under `∀ i, ¬ IsReduced (Rloc i)`, every element of `socleProdSet Rloc Kfld` annihilates every
vertex in `graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))`. -/
theorem mul_eq_zero_of_mem_socleProdSet_of_mem_graphCore (hNR : ∀ i, ¬ IsReduced (Rloc i))
    {x : SplitArtinianProd Rloc Kfld} (hx : x ∈ socleProdSet Rloc Kfld)
    {y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)}
    (hy : y ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :
    x * y.1 = 0 := by
  rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR y).mp hy with
    hy_nil | ⟨j, c, hy_eq⟩
  · exact mul_eq_zero_of_mem_socleProdSet_of_mem_nilradical hx hy_nil
  · rw [hy_eq]; exact mul_fldSingle_eq_zero_of_mem_socleProdSet hx j (c : Kfld j)

/-- Characterization of core-dominating vertices of
`SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)` under `∀ i, ¬ IsReduced (Rloc i)`:
a vertex `x` is core-dominating if and only if `x` belongs to `socleProdSet Rloc Kfld` or equals
`fldIdem j` for some field coordinate `j` with `ENat.card (Kfld j) = 2`. -/
theorem mem_coreDominatingSet_zeroDivisorGraph_splitArtinianProd_iff
    (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (x : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)) :
    x ∈ coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) ↔
      x.1 ∈ socleProdSet Rloc Kfld ∨
        ∃ j : Fin m, ENat.card (Kfld j) = 2 ∧ x.1 = fldIdem j := by
  have hNF : 1 ≤ k ∨ 2 ≤ m := one_le_or_two_le_of_mem_nonZeroZeroDivisors hNR x
  refine ⟨fun hxD ↦ ?_, fun h ↦ ?_⟩
  · have hxC : x ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
      coreDominatingSet_zeroDivisorGraph_subset_graphCore _ hxD
    rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR x).mp hxC with
      hx_nil | ⟨j, c, hx_eq⟩
    · obtain ⟨hx_max, hx2⟩ := mem_nilradical_splitArtinianProd_iff.mp hx_nil
      refine Or.inl (mem_socleProdSet_iff.mpr ⟨fun i ↦ ?_, hx2⟩)
      by_contra hnot_soc
      rw [mem_localSocle_iff_mul_right] at hnot_soc
      push Not at hnot_soc
      obtain ⟨yi, hyi_max, hxiyi_ne0⟩ := hnot_soc
      have hyi_ne0 : yi ≠ 0 := fun h0 ↦ hxiyi_ne0 (by rw [h0, mul_zero])
      let y : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
        ⟨locSingle i yi, locSingle_mem_nonZeroZeroDivisors hyi_max hyi_ne0⟩
      have hyC : y ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
        mem_graphCore_of_mem_nilradical_splitArtinianProd (locSingle_mem_nilradical hyi_max)
      have hxy_mul : x.1 * y.1 ≠ 0 := by
        change x.1 * locSingle i yi ≠ 0
        rw [mul_locSingle]; exact mt locSingle_eq_zero_iff.mp hxiyi_ne0
      by_cases hyx : y = x
      · have hval : locSingle (Kfld := Kfld) i yi = x.1 := congrArg Subtype.val hyx
        have hyi_eq : yi = x.1.1 i := by
          simpa [fst_locSingle] using congrFun (congrArg Prod.fst hval) i
        have hxi_eq : x.1 = locSingle i (x.1.1 i) := by
          exact hval.symm.trans (congrArg (locSingle i) hyi_eq)
        have hx_sq : x.1.1 i * x.1.1 i ≠ 0 := by rwa [hyi_eq] at hxiyi_ne0
        obtain ⟨si, hsi_soc, hsi_ne0⟩ := exists_mem_localSocle_ne_zero (R := Rloc i)
        have ha'_max : x.1.1 i + si ∈ IsLocalRing.maximalIdeal (Rloc i) :=
          Ideal.add_mem _ (hx_max i) (localSocle_le_maximalIdeal (hNR i) hsi_soc)
        have ha'_ne0 : x.1.1 i + si ≠ 0 := fun hsum ↦ by
          have hxi_soc : x.1.1 i ∈ localSocle (Rloc i) :=
            (eq_neg_of_add_eq_zero_left hsum) ▸ Submodule.neg_mem _ hsi_soc
          exact hxiyi_ne0 (mem_localSocle_iff_mul_right.mp hxi_soc yi hyi_max)
        let y' : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
          ⟨locSingle i (x.1.1 i + si), locSingle_mem_nonZeroZeroDivisors ha'_max ha'_ne0⟩
        have hy'C : y' ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
          mem_graphCore_of_mem_nilradical_splitArtinianProd (locSingle_mem_nilradical ha'_max)
        have hy'x : y' ≠ x := fun heq ↦ hsi_ne0 <| add_eq_left.mp <|
          locSingle_injective i ((congrArg Subtype.val heq).trans hxi_eq)
        have hadj :=
          SimpleGraph.zeroDivisorGraph_adj.mp (mem_coreDominatingSet_iff.mp hxD y' hy'C hy'x)
        have hprod : x.1 * y'.1 = locSingle i (x.1.1 i * x.1.1 i) := by
          change x.1 * locSingle i (x.1.1 i + si) = _
          rw [mul_locSingle, mul_add, mem_localSocle_iff.mp hsi_soc (x.1.1 i) (hx_max i), add_zero]
        rw [hprod, locSingle_eq_zero_iff] at hadj
        exact hx_sq hadj.2
      · exact hxy_mul
          (SimpleGraph.zeroDivisorGraph_adj.mp (mem_coreDominatingSet_iff.mp hxD y hyC hyx)).2
    · by_cases hcard2 : ENat.card (Kfld j) = 2
      · have hc1 : (c : Kfld j) = 1 :=
          (eq_zero_or_eq_one_of_enatCard_eq_two hcard2 (c : Kfld j)).resolve_left c.ne_zero
        exact Or.inr ⟨j, hcard2, by rw [hx_eq, hc1, fldIdem_def]⟩
      · obtain ⟨c', hc'ne⟩ := exists_unit_ne_of_enatCard_ne_two hcard2 c
        let w : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
          ⟨fldSingle j (c' : Kfld j), fldSingle_mem_nonZeroZeroDivisors hNF c'.ne_zero⟩
        have hwC : w ∈ graphCore (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) :=
          (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR w).mpr (Or.inr ⟨j, c', rfl⟩)
        have hwx : w ≠ x := fun heq ↦ hc'ne <| Units.ext <|
          fldSingle_injective j ((congrArg Subtype.val heq).trans hx_eq)
        have hadj :=
          SimpleGraph.zeroDivisorGraph_adj.mp (mem_coreDominatingSet_iff.mp hxD w hwC hwx)
        have hmul : x.1 * w.1 = fldSingle j ((c : Kfld j) * (c' : Kfld j)) := by
          change x.1 * fldSingle j (c' : Kfld j) = _
          rw [hx_eq, fldSingle_mul_fldSingle_same]
        rw [hmul, fldSingle_eq_zero_iff] at hadj
        exact False.elim (mul_ne_zero c.ne_zero c'.ne_zero hadj.2)
  · rw [mem_coreDominatingSet_iff]
    intro w hwC hwx
    rw [SimpleGraph.zeroDivisorGraph_adj]
    refine ⟨hwx.symm, ?_⟩
    rcases h with hx_soc | ⟨j, hcard2, hx_eq⟩
    · exact mul_eq_zero_of_mem_socleProdSet_of_mem_graphCore hNR hx_soc hwC
    · rcases (mem_graphCore_zeroDivisorGraph_splitArtinianProd_iff hNR w).mp hwC with
        hw_nil | ⟨j', c', hw_eq⟩
      · rw [hx_eq, fldIdem_mul, (mem_nilradical_splitArtinianProd_iff.mp hw_nil).2, Pi.zero_apply,
          fldSingle_zero]
      · by_cases hjj' : j = j'
        · subst hjj'
          have hc'1 : (c' : Kfld j) = 1 :=
            (eq_zero_or_eq_one_of_enatCard_eq_two hcard2 (c' : Kfld j)).resolve_left c'.ne_zero
          exact False.elim (hwx (Subtype.ext (by rw [hw_eq, hc'1, ← fldIdem_def, hx_eq])))
        · rw [hx_eq, hw_eq, fldIdem_def, fldSingle_mul_fldSingle_of_ne hjj']

/-- Set-image description of `coreDominatingSet` of the zero-divisor graph on
`SplitArtinianProd Rloc Kfld` matching
$D(\Gamma(R)) = ((\prod_i \mathrm{Soc}\,R_i \times 0) \setminus \{0\}) \cup
\{\varepsilon_j \mid K_j \cong \mathbb{F}_2\}$. -/
theorem image_val_coreDominatingSet_zeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m) :
    Subtype.val ''
        coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)) =
      (socleProdSet Rloc Kfld \ {0}) ∪
        {x | ∃ j : Fin m, Nonempty (Kfld j ≃+* ZMod 2) ∧ x = fldIdem j} := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxD, rfl⟩
    rcases (mem_coreDominatingSet_zeroDivisorGraph_splitArtinianProd_iff hNR x).mp hxD
      with hx_soc | ⟨j, hcard2, hx_eq⟩
    · exact Or.inl ⟨hx_soc, x.2.1⟩
    · exact Or.inr ⟨j, (enatCard_field_eq_two_iff_ringEquiv_zmod_two (Kfld j)).mp hcard2, hx_eq⟩
  · rintro (⟨hw_soc, hw_ne0⟩ | ⟨j, hequiv, rfl⟩)
    · have hw_zd := mem_nonZeroZeroDivisors_of_mem_socleProdSet_of_ne_zero hNR hw_soc hw_ne0
      exact ⟨⟨w, hw_zd⟩,
        (mem_coreDominatingSet_zeroDivisorGraph_splitArtinianProd_iff hNR ⟨w, hw_zd⟩).mpr
          (Or.inl hw_soc), rfl⟩
    · have hw_zd := fldIdem_mem_nonZeroZeroDivisors (Rloc := Rloc) (Kfld := Kfld) hNF j
      have hcard2 := (enatCard_field_eq_two_iff_ringEquiv_zmod_two (Kfld j)).mpr hequiv
      exact ⟨⟨_, hw_zd⟩,
        (mem_coreDominatingSet_zeroDivisorGraph_splitArtinianProd_iff hNR ⟨_, hw_zd⟩).mpr
          (Or.inr ⟨j, hcard2, rfl⟩), rfl⟩

private lemma enat_add_one_sub_one (a : ℕ∞) : a + 1 - 1 = a := by
  cases a with
  | top => rfl
  | coe n => norm_cast

private lemma enatCard_pi_fin {n : ℕ} (β : Fin n → Type u) :
    ENat.card (∀ i : Fin n, β i) = ∏ i : Fin n, ENat.card (β i) := by
  simp only [← Cardinal.toENat_mk, Cardinal.mk_pi, Cardinal.prod_eq_of_fintype,
    Cardinal.toENat_lift, map_prod]

/-- Over any commutative Artinian local ring `S`, `2 ≤ ENat.card (localSocle S)`. -/
theorem two_le_enatCard_localSocle (S : Type*) [CommRing S] [IsLocalRing S] [IsArtinianRing S] :
    2 ≤ ENat.card (localSocle S) := by
  obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := S)
  have _ : Nontrivial (localSocle S) :=
    ⟨⟨0, ⟨s, hs_soc⟩, fun h ↦ hs_ne (congrArg Subtype.val h.symm)⟩⟩
  have hgt : 1 < ENat.card (localSocle S) := ENat.one_lt_card
  cases hc : ENat.card (localSocle S) with
  | top => exact le_top
  | coe n =>
    rw [hc] at hgt
    have hn : 1 < n := by exact_mod_cast hgt
    exact_mod_cast (show 2 ≤ n by omega)

/-- Exact extended-natural cardinality formula for `coreDominatingSet` of the zero-divisor graph on
`SplitArtinianProd Rloc Kfld` (valid for both finite and infinite Artinian rings):
$|D(\Gamma(R))| = \prod_{i=1}^k |\mathrm{Soc}\,R_i| - 1 + t$. -/
theorem enatCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m) :
    ENat.card (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) =
      (∏ i : Fin k, ENat.card (localSocle (Rloc i))) - 1 + (twoElemFieldCount Kfld : ℕ∞) := by
  let A : Set (SplitArtinianProd Rloc Kfld) := socleProdSet Rloc Kfld \ {0}
  let B : Set (SplitArtinianProd Rloc Kfld) :=
    {x | ∃ j : Fin m, Nonempty (Kfld j ≃+* ZMod 2) ∧ x = fldIdem j}
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x ⟨hx_soc, -⟩ ⟨j, -, rfl⟩
    have h01 : (1 : Kfld j) = 0 := by
      simpa [snd_fldIdem] using congrFun (mem_socleProdSet_iff.mp hx_soc).2 j
    exact one_ne_zero h01
  have himg : ENat.card
      (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) =
      (A ∪ B).encard := by
    rw [← ENat.card_image_of_injective Subtype.val _ Subtype.val_injective,
      image_val_coreDominatingSet_zeroDivisorGraph_splitArtinianProd hNR hNF,
      ENat.card_coe_set_eq]
  rw [himg, Set.encard_union_eq hdisj]
  have hA : A.encard = (∏ i : Fin k, ENat.card (localSocle (Rloc i))) - 1 := by
    let z0 : socleProdSet Rloc Kfld := ⟨0, zero_mem_socleProdSet⟩
    let eA : A ≃ {u : socleProdSet Rloc Kfld // u ≠ z0} :=
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
        invFun := fun u ↦ ⟨u.1.1, u.1.2, fun h ↦ u.2 (Subtype.ext h)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    have henc : A.encard = ({u : socleProdSet Rloc Kfld | u ≠ z0}).encard := by
      rw [← ENat.card_coe_set_eq, Set.encard_ofPred]
      exact ENat.card_congr eA
    have hadd : ({u : socleProdSet Rloc Kfld | u ≠ z0}).encard + 1 =
        ∏ i : Fin k, ENat.card (localSocle (Rloc i)) := by
      rw [Set.encard_ne_add_one z0, ENat.card_congr (socleProdSetEquivPi Rloc Kfld),
        enatCard_pi_fin]
    rw [henc, ← hadd, enat_add_one_sub_one]
  have hB : B.encard = (twoElemFieldCount Kfld : ℕ∞) := by
    let F : Finset (Fin m) :=
      (Finset.univ : Finset (Fin m)).filter (fun j ↦ ENat.card (Kfld j) = 2)
    have hbij : Function.Bijective (fun j : F ↦
        (⟨fldIdem j.1, j.1,
          (enatCard_field_eq_two_iff_ringEquiv_zmod_two (Kfld j.1)).mp
            (Finset.mem_filter.mp j.2).2, rfl⟩ : B)) := by
      refine ⟨fun a b h ↦ Subtype.ext (fldIdem_injective (congrArg Subtype.val h)), ?_⟩
      rintro ⟨x, j, heq_f2, rfl⟩
      have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (enatCard_field_eq_two_iff_ringEquiv_zmod_two (Kfld j)).mpr heq_f2⟩
      exact ⟨⟨j, hjF⟩, rfl⟩
    rw [← ENat.card_coe_set_eq, ← ENat.card_congr (Equiv.ofBijective _ hbij),
      ENat.card_eq_coe_fintype_card, Fintype.card_coe, twoElemFieldCount_def]
  rw [hA, hB]

/-- When every local socle `localSocle (Rloc i)` is finite, `coreDominatingSet` of the zero-divisor
graph on `SplitArtinianProd Rloc Kfld` is finite. -/
theorem finite_coreDominatingSet_zeroDivisorGraph_splitArtinianProd
    [∀ i, Finite (localSocle (Rloc i))] (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (hNF : 1 ≤ k ∨ 2 ≤ m) :
    Finite (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) := by
  rw [← ENat.card_lt_top,
    enatCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd (Kfld := Kfld) hNR hNF]
  let _ : ∀ i, Fintype (localSocle (Rloc i)) := fun i ↦ Fintype.ofFinite _
  have hprod : (∏ i : Fin k, ENat.card (localSocle (Rloc i))) =
      ((∏ i : Fin k, Fintype.card (localSocle (Rloc i)) : ℕ) : ℕ∞) := by
    simp_rw [ENat.card_eq_coe_fintype_card, Nat.cast_prod]
  rw [hprod]
  have hpos : 1 ≤ ∏ i : Fin k, Fintype.card (localSocle (Rloc i)) :=
    Finset.one_le_prod fun i _ ↦ Fintype.card_pos
  have hsub : (((∏ i : Fin k, Fintype.card (localSocle (Rloc i)) : ℕ) : ℕ∞) - 1) =
      (((∏ i : Fin k, Fintype.card (localSocle (Rloc i))) - 1 : ℕ) : ℕ∞) := by
    norm_cast
  rw [hsub, ← Nat.cast_add]
  exact ENat.natCast_lt_top _

/-- `Nat.card` formula for `coreDominatingSet` of the zero-divisor graph on
`SplitArtinianProd Rloc Kfld` when every `localSocle (Rloc i)` is finite. -/
theorem natCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd
    [∀ i, Finite (localSocle (Rloc i))] (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (hNF : 1 ≤ k ∨ 2 ≤ m) :
    Nat.card (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) =
      (∏ i : Fin k, Nat.card (localSocle (Rloc i))) - 1 + twoElemFieldCount Kfld := by
  have _ : Finite
      (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :=
    finite_coreDominatingSet_zeroDivisorGraph_splitArtinianProd (Kfld := Kfld) hNR hNF
  let _ : Fintype
      (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :=
    Fintype.ofFinite _
  let _ : ∀ i, Fintype (localSocle (Rloc i)) := fun i ↦ Fintype.ofFinite _
  have heq :=
    enatCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd (Kfld := Kfld) hNR hNF
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card] at heq
  have hprod : (∏ i : Fin k, ENat.card (localSocle (Rloc i))) =
      ((∏ i : Fin k, Nat.card (localSocle (Rloc i)) : ℕ) : ℕ∞) := by
    simp_rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, Nat.cast_prod]
  have hpos : 1 ≤ ∏ i : Fin k, Nat.card (localSocle (Rloc i)) :=
    Finset.one_le_prod fun i _ ↦ by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  rw [hprod] at heq
  have hcast :
      ((Nat.card
        (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) : ℕ) :
        ℕ∞) =
      ((((∏ i : Fin k, Nat.card (localSocle (Rloc i))) - 1 + twoElemFieldCount Kfld : ℕ)) :
        ℕ∞) := by
    rw [heq]; norm_cast
  exact_mod_cast hcast

/-- `Set.ncard` formula for `coreDominatingSet` of the zero-divisor graph on
`SplitArtinianProd Rloc Kfld` when every `localSocle (Rloc i)` is finite. -/
theorem ncard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd
    [∀ i, Finite (localSocle (Rloc i))] (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (hNF : 1 ≤ k ∨ 2 ≤ m) :
    (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))).ncard =
      (∏ i : Fin k, (localSocle (Rloc i) : Set (Rloc i)).ncard) - 1 + twoElemFieldCount Kfld := by
  change Nat.card (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) =
    (∏ i : Fin k, Nat.card (localSocle (Rloc i) : Set (Rloc i))) - 1 + twoElemFieldCount Kfld
  exact natCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd (Kfld := Kfld) hNR hNF

/-- Conversely, if `ENat.card (coreDominatingSet ...)` is not `⊤`, then every local socle
`localSocle (Rloc i)` is finite. -/
theorem finite_localSocle_of_enatCard_coreDominatingSet_ne_top
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m)
    (hfin : ENat.card
      (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) ≠ ⊤)
    (i : Fin k) : Finite (localSocle (Rloc i)) := by
  by_contra hinf
  have _ : Infinite (localSocle (Rloc i)) := not_finite_iff_infinite.mp hinf
  apply hfin
  rw [enatCard_coreDominatingSet_zeroDivisorGraph_splitArtinianProd (Kfld := Kfld) hNR hNF]
  have hne0 : ∀ i' : Fin k, ENat.card (localSocle (Rloc i')) ≠ 0 := fun i' h0 ↦ by
    have h2 := two_le_enatCard_localSocle (Rloc i')
    rw [h0] at h2
    exact absurd h2 (by decide)
  have hprod_top : (∏ i' : Fin k, ENat.card (localSocle (Rloc i'))) = ⊤ := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ENat.card_eq_top_of_infinite]
    have herase : (∏ x ∈ Finset.univ.erase i, ENat.card (localSocle (Rloc x))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ ↦ hne0 x
    exact ENat.top_mul herase
  rw [hprod_top]
  rfl

/-- If `coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))` is finite,
then every local socle `localSocle (Rloc i)` is finite. -/
theorem finite_localSocle_of_finite_coreDominatingSet
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m)
    [Finite (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)))]
    (i : Fin k) : Finite (localSocle (Rloc i)) :=
  finite_localSocle_of_enatCard_coreDominatingSet_ne_top (Kfld := Kfld) hNR hNF
    (ENat.card_lt_top_of_finite (α :=
      coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)))).ne i

/-- If `coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))` is finite,
then every local factor `Rloc i` is finite. -/
theorem finite_localFactor_of_finite_coreDominatingSet
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hNF : 1 ≤ k ∨ 2 ≤ m)
    [Finite (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld)))]
    (i : Fin k) : Finite (Rloc i) := by
  have _ : Finite (localSocle (Rloc i)) :=
    finite_localSocle_of_finite_coreDominatingSet (Kfld := Kfld) hNR hNF i
  obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := Rloc i)
  let v0 : localSocle (Rloc i) := ⟨s, hs_soc⟩
  have hv0_ne : v0 ≠ 0 := fun h ↦ hs_ne (congrArg Subtype.val h)
  have hinj : Function.Injective (fun c : IsLocalRing.ResidueField (Rloc i) ↦ c • v0) := by
    intro c₁ c₂ h
    have h' : c₁ • v0 = c₂ • v0 := h
    by_contra hne
    have hsub : (c₁ - c₂) • v0 = 0 := by rw [sub_smul, h', sub_self]
    exact hv0_ne ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
  have _ : Finite (IsLocalRing.ResidueField (Rloc i)) := Finite.of_injective _ hinj
  exact finite_of_finite_residueField

end CoreDominatingClassificationAndCount

end Papers.arxiv_2609_36021
