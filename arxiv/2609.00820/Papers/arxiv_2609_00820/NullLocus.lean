module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Band.Rings
public import PaperLib.Algebra.Band.Subband
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Null Loci of Bands, Subbands, and Topological Commutative Rings

This module formalizes the null-locus definitions and closedness properties from Section 2 of
Toshiro Hiranouchi, *"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **The `r`-th null locus (`nullLocus`)**: for any band `B` and arity `r : ℕ`,
   $\mathcal{N}_r(B) = \{(a_1, \dots, a_r) \in B^r \mid a_1 + \cdots + a_r \in N_B\}$
   (Definition `dfn:null-locus`), together with preservation under `BandHom` and the null-reflection
   isomorphism criterion `\eqref{eq:isom}` (`reflectsNull_iff_forall_mem_nullLocus`).
2. **Subband restriction (`nullLocus_subband_eq_preimage`)**:
   $\mathcal{N}_r(S) = S^r \cap \mathcal{N}_r(C)$ for every `S : Subband C`.
3. **Closedness for topological commutative rings (`isClosed_nullLocus_commRing`)**: for every
   commutative ring `R` equipped with a `T1` topology with continuous addition, `nullLocus R r` is
   closed in `Fin r → R` as the preimage of `{0}` under the continuous finite sum map.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - `\eqref{eq:isom}`: `Papers.arxiv_2609_00820.reflectsNull_iff_forall_mem_nullLocus`.
  - `\label{dfn:subband}`: `Papers.arxiv_2609_00820.nullLocus_subband_eq_preimage`.
  - `\label{dfn:null-locus}`: `Papers.arxiv_2609_00820.nullLocus`,
    `Papers.arxiv_2609_00820.mem_nullLocus_commRing_iff`,
    `Papers.arxiv_2609_00820.isClosed_nullLocus_commRing`.
-/

public section

namespace Papers.arxiv_2609_00820

open scoped Band

universe u v

section TopologyHelpers

private lemma continuous_fin_sum {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    [ContinuousAdd R] : ∀ r : ℕ, Continuous (fun x : Fin r → R ↦ ∑ i, x i)
  | 0 => by simpa using continuous_const
  | r + 1 => by
      simp_rw [Fin.sum_univ_succ]
      exact (continuous_apply 0).add
        ((continuous_fin_sum r).comp (continuous_pi fun i ↦ continuous_apply i.succ))

end TopologyHelpers

section NullLocus

/-- The `r`-th null locus $\mathcal{N}_r(B) = \{a \in B^r \mid \sum_{i=1}^r a_i \in N_B\}$ of a
band `B`. -/
def nullLocus (B : Type u) [Band B] (r : ℕ) : Set (Fin r → B) :=
  {a | Band.IsNullFamily Finset.univ a}

/-- Unfolding lemma for `nullLocus`. -/
lemma nullLocus_def (B : Type u) [Band B] (r : ℕ) :
    nullLocus B r = {a | Band.IsNullFamily Finset.univ a} := by rfl

/-- Membership in `nullLocus B r` holds iff `a` is a null family on `Finset.univ`. -/
@[simp, grind =] theorem mem_nullLocus_iff {B : Type u} [Band B] {r : ℕ} {a : Fin r → B} :
    a ∈ nullLocus B r ↔ Band.IsNullFamily Finset.univ a := by rfl

/-- Formal-sum form of membership in `nullLocus B r`. -/
theorem mem_nullLocus_iff_sum_mem_nullIdeal {B : Type u} [Band B] {r : ℕ} {a : Fin r → B} :
    a ∈ nullLocus B r ↔ (∑ i, PointedFormalSum.of (a i)) ∈ Band.nullIdeal B := by
  rw [mem_nullLocus_iff, Band.sum_of_mem_nullIdeal_iff]

/-- The identically zero tuple `0 : Fin r → B` belongs to `nullLocus B r` for every `r : ℕ`. -/
theorem zero_mem_nullLocus (B : Type u) [Band B] (r : ℕ) :
    (0 : Fin r → B) ∈ nullLocus B r := by
  rw [mem_nullLocus_iff_sum_mem_nullIdeal]
  simp

/-- The `0`-th null locus `nullLocus B 0` is all of `Fin 0 → B`. -/
@[simp] lemma nullLocus_zero (B : Type u) [Band B] : nullLocus B 0 = Set.univ := by
  ext a
  simp only [mem_nullLocus_iff, Set.mem_univ, iff_true]
  rw [Finset.univ_eq_empty]
  exact Band.isNullFamily_empty a

/-- Every band morphism `f : B →ᵇ C` maps tuples in `nullLocus B r` into `nullLocus C r`. -/
theorem map_mem_nullLocus {B : Type u} {C : Type v} [Band B] [Band C] (f : B →ᵇ C) {r : ℕ}
    {a : Fin r → B} (ha : a ∈ nullLocus B r) :
    (fun i ↦ f (a i)) ∈ nullLocus C r :=
  f.map_isNullFamily (mem_nullLocus_iff.mp ha)

/-- Characterization of `BandHom.ReflectsNull` via preimages of `nullLocus C r` for `r ≥ 1`
(`\eqref{eq:isom}`). -/
theorem reflectsNull_iff_forall_mem_nullLocus {B : Type u} {C : Type v} [Band B] [Band C]
    (f : B →ᵇ C) :
    f.ReflectsNull ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ a : Fin r → B,
        (fun i ↦ f (a i)) ∈ nullLocus C r → a ∈ nullLocus B r := by
  simp_rw [mem_nullLocus_iff]
  exact f.reflectsNull_iff_forall_fin_one_le

/-- For any subband `S : Subband C` and `r : ℕ`, `nullLocus S r` is the preimage of `nullLocus C r`
under coordinatewise coercion `(Fin r → S) → (Fin r → C)`. -/
theorem nullLocus_subband_eq_preimage {C : Type u} [Band C] (S : Subband C) (r : ℕ) :
    nullLocus S r = (fun (a : Fin r → S) i ↦ (a i : C)) ⁻¹' nullLocus C r := by
  ext a
  exact S.isNullFamily_iff

/-- Membership in `nullLocus S r` for a subband `S : Subband C` reduces to membership in
`nullLocus C r`. -/
@[grind =] lemma mem_nullLocus_subband_iff {C : Type u} [Band C] (S : Subband C) {r : ℕ}
    {a : Fin r → S} :
    a ∈ nullLocus S r ↔ (fun i ↦ (a i : C)) ∈ nullLocus C r :=
  S.isNullFamily_iff

/-- For a commutative ring `R`, `a ∈ nullLocus R r` holds iff `∑ i, a i = 0`. -/
@[grind =] theorem mem_nullLocus_commRing_iff {R : Type u} [CommRing R] {r : ℕ}
    {a : Fin r → R} :
    a ∈ nullLocus R r ↔ ∑ i, a i = 0 := by
  rw [mem_nullLocus_iff, isNullFamily_ofCommRing_iff]

/-- For any commutative ring `R` equipped with a `T1` topology with continuous addition, every
null locus `nullLocus R r` is closed in the product topology on `Fin r → R`. -/
theorem isClosed_nullLocus_commRing (R : Type u) [CommRing R] [TopologicalSpace R]
    [ContinuousAdd R] [T1Space R] (r : ℕ) :
    IsClosed (nullLocus R r) := by
  have hEq : nullLocus R r = (fun x : Fin r → R ↦ ∑ i, x i) ⁻¹' {(0 : R)} := by
    ext a
    simp only [mem_nullLocus_commRing_iff, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hEq]
  exact isClosed_singleton.preimage (continuous_fin_sum r)

end NullLocus

end Papers.arxiv_2609_00820

end
