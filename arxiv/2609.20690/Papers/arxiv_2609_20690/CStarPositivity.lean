module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20690.Defs
public import TauCeti.Algebra.Star.Projection.Family

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# C⋆-Algebra Positivity, Theta Bounds, and Monotonicity Properties

This module establishes the C⋆-algebra positivity facts, monotonicity and pullback operations on
projective colorings (together with the `TauCeti.IsCompleteOrthogonalProjectionFamily` equivalence),
the semidefinite Lovász $\bar\vartheta$ bound `lem_psd`, its lexicographic blowup `cor_blowup`
and universe-polymorphic impossibility criterion `not_isCStarColoring_lexProd_top_of_lt`, Hoffman's
eigenvalue lower bound `rem_hoffman`, equivalences on odd walks and spectral separation
(`rem_hypotheses_i`, `rem_hypotheses_ii`, `seven_le_eoddGirth_of_theta_hypothesis`), the
characterization of `2`-C⋆-colorability by bipartiteness, and concrete evaluations on `K_2` and
`K_3`.

## Main declarations

* `(C1)–(C7)`: `star_mul_self_nonneg`, `sum_nonneg`, `eq_zero_of_nonneg_of_neg_nonneg`,
  `conjugate_le_conjugate`, `eq_zero_of_star_mul_self_eq_zero`, `nonneg_of_algebraMap_nonneg`,
  `nonneg_of_spectralOrder_algebraMap_nonneg`, `eq_zero_of_sum_eq_zero_of_nonneg`,
  `isStarProjection_nonneg_and_le_one`, `isStarProjection_sum_of_orthog`,
  `orthog_of_sum_eq_one`.
* Coloring operations and chromatic hierarchy: `IsCStarColoring.orthog_colors`,
  `IsCStarColoring.isCompleteOrthogonalProjectionFamily`,
  `isCStarColoring_iff_completeOrthogonalProjectionFamily`,
  `IsCStarColoring.comap`, `IsCStarColoring.extend`, `IsCStarColoring.of_coloring`,
  `IsCStarColorable.mono`, `IsQuantumColorable.mono`, `IsCStarColorable.of_colorable`,
  `IsQuantumColorable.of_colorable`, `isCStarColorable_iff_cstarChromaticNumber_le`,
  `isQuantumColorable_iff_quantumChromaticNumber_le`,
  `cstarChromaticNumber_le_quantumChromaticNumber`, `quantumChromaticNumber_le_chromaticNumber`,
  `cstarChromaticNumber_tensorProd_le_min`, `quantumChromaticNumber_tensorProd_le_min`,
  `chromaticNumber_tensorProd_le_min`.
* Semidefinite and spectral bounds: `lem_psd`, `cor_blowup`,
  `not_isCStarColoring_lexProd_top_of_lt`, `not_isCStarColorable_lexProd_top_of_lt`,
  `rem_hoffman`, `rem_hypotheses_i`, `no_walk_three_of_no_walk_five`, `rem_hypotheses_ii`,
  `matrixSum_le_two_mul_trace_of_isBipartite`, `not_theta_hypothesis_of_isBipartite`,
  `seven_le_eoddGirth_of_theta_hypothesis`.
* Small chromatic characterizations and witnesses: `isBipartite_of_isCStarColoring_two`,
  `isCStarColoring_two_iff_isBipartite`, `isCStarColorable_two_iff_isBipartite`,
  `isQuantumColorable_two_iff_isBipartite`, `isCStarColorable_one_iff_eq_bot`,
  `isQuantumColorable_one_iff_eq_bot`, `cstarChromaticNumber_top_fin_two`,
  `cstarChromaticNumber_top_fin_three`.

## Source correspondence

Corresponds to Sections 1, 2, and 7 of `main.tex`:
* Section 1 (`\eqref{eq:relations}`, `\eqref{eq:hierarchy}`): coloring extension, pullback,
  classical-to-quantum embedding, chromatic inequalities, and categorical product upper bounds.
* Section 1 (`\ref{rem:hypotheses}`(i)–(ii)): `rem_hypotheses_i`,
  `no_walk_three_of_no_walk_five`, `rem_hypotheses_ii`,
  `matrixSum_le_two_mul_trace_of_isBipartite`, `not_theta_hypothesis_of_isBipartite`,
  `seven_le_eoddGirth_of_theta_hypothesis`.
* Section 2 (`\ref{C:cone}`–`\ref{C:pvm}`): `(C1)–(C7)` positivity and projection lemmas,
  `IsCStarColoring.orthog_colors`.
* Section 2: `lem_psd`,
  `cor_blowup`, `rem_hoffman`.
* Section 7 (`c ≤ 2`): `isCStarColoring_two_iff_isBipartite`,
  `isCStarColorable_two_iff_isBipartite`, `isQuantumColorable_two_iff_isBipartite`,
  `isCStarColorable_one_iff_eq_bot`, `isQuantumColorable_one_iff_eq_bot`.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix ComplexOrder

namespace Papers.arxiv_2609_20690

/-! ### C⋆-algebra positivity and projection identities -/

section Positivity

/-- Elements of the form `star x * x` are nonnegative in a star-ordered C⋆-algebra. -/
theorem star_mul_self_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x : A) :
    0 ≤ star x * x :=
  _root_.star_mul_self_nonneg x

/-- Finite sums of nonnegative elements are nonnegative in a star-ordered C⋆-algebra. -/
theorem sum_nonneg {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {s : Finset ι} {f : ι → A} (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i :=
  Finset.sum_nonneg hf

/-- If both `x` and `-x` are nonnegative in a star-ordered C⋆-algebra, then `x = 0`. -/
theorem eq_zero_of_nonneg_of_neg_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : 0 ≤ x) (hnx : 0 ≤ -x) :
    x = 0 :=
  le_antisymm (neg_nonneg.mp hnx) hx

/-- Conjugation by `z` preserves the order in a star-ordered C⋆-algebra. -/
theorem conjugate_le_conjugate {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {x y : A} (hxy : x ≤ y) (z : A) :
    star z * x * z ≤ star z * y * z :=
  star_left_conjugate_le_conjugate hxy z

/-- An element `x` of a unital C⋆-algebra satisfying `star x * x = 0` is zero. -/
theorem eq_zero_of_star_mul_self_eq_zero {A : Type*} [CStarAlgebra A] {x : A}
    (h : star x * x = 0) :
    x = 0 := by
  rw [← norm_eq_zero]
  have hnorm : ‖x‖ * ‖x‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, h, norm_zero]
  exact mul_self_eq_zero.mp hnorm

/-- In a nonzero star-ordered unital C⋆-algebra, if a real scalar multiple of `1` is
nonnegative, then the scalar is nonnegative. -/
theorem nonneg_of_algebraMap_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {r : ℝ} (hr : 0 ≤ algebraMap ℝ A r) :
    0 ≤ r := by
  have hmem : r ∈ spectrum ℝ (algebraMap ℝ A r) :=
    spectrum.mem_iff.mpr (by simp)
  exact spectrum_nonneg_of_nonneg hr hmem

/-- Spectral-order version of `nonneg_of_algebraMap_nonneg` without requiring a `PartialOrder`
instance on `A`. -/
theorem nonneg_of_spectralOrder_algebraMap_nonneg {A : Type*} [CStarAlgebra A] [Nontrivial A]
    {r : ℝ} (hr : (CStarAlgebra.spectralOrder A).le 0 (algebraMap ℝ A r)) :
    0 ≤ r := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact nonneg_of_algebraMap_nonneg hr

/-- If a finite sum of nonnegative elements in a star-ordered C⋆-algebra is zero, then every
summand vanishes. -/
theorem eq_zero_of_sum_eq_zero_of_nonneg {A ι : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {s : Finset ι} {f : ι → A} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hsum : ∑ i ∈ s, f i = 0) {i : ι} (hi : i ∈ s) :
    f i = 0 :=
  le_antisymm (hsum ▸ Finset.single_le_sum hf hi) (hf i hi)

/-- Every star projection `p` in a star-ordered unital C⋆-algebra satisfies `0 ≤ p ≤ 1`. -/
theorem isStarProjection_nonneg_and_le_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : A} (hp : IsStarProjection p) :
    0 ≤ p ∧ p ≤ 1 :=
  ⟨hp.nonneg, hp.le_one⟩

/-- A finite sum of pairwise orthogonal star projections is a star projection. -/
theorem isStarProjection_sum_of_orthog {A ι : Type*} [NonUnitalRing A] [StarRing A]
    {s : Finset ι} {f : ι → A} (hproj : ∀ i ∈ s, IsStarProjection (f i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    IsStarProjection (∑ i ∈ s, f i) := by
  classical
  refine ⟨?_, ?_⟩
  · change (∑ i ∈ s, f i) * (∑ j ∈ s, f j) = ∑ i ∈ s, f i
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · exact (hproj i hi).isIdempotentElem.eq
    · intro j hj hji
      exact horth i hi j hj hji.symm
    · intro hi'
      exact absurd hi hi'
  · rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hproj i hi).isSelfAdjoint.star_eq

/-- Star projections in a unital C⋆-algebra summing to `1` are pairwise orthogonal. -/
theorem orthog_of_sum_eq_one {A ι : Type*} [CStarAlgebra A] {s : Finset ι} {f : ι → A}
    (hproj : ∀ i ∈ s, IsStarProjection (f i)) (hsum : ∑ i ∈ s, f i = 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    f i * f j = 0 := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hsum_erase : ∑ k ∈ s.erase j, f k + f j = 1 := by
    rw [Finset.sum_erase_add _ _ hj, hsum]
  have hsum_erase_eq : ∑ k ∈ s.erase j, f k = 1 - f j := eq_sub_of_add_eq hsum_erase
  have hzero : ∑ k ∈ s.erase j, star (f k * f j) * (f k * f j) = 0 := by
    have hterm : ∀ k ∈ s.erase j, star (f k * f j) * (f k * f j) = f j * f k * f j := by
      intro k hk
      have hk' := Finset.mem_of_mem_erase hk
      rw [star_mul, (hproj k hk').isSelfAdjoint.star_eq, (hproj j hj).isSelfAdjoint.star_eq,
        mul_assoc, ← mul_assoc (f k) (f k), (hproj k hk').isIdempotentElem.eq, ← mul_assoc]
    rw [Finset.sum_congr rfl hterm]
    calc ∑ k ∈ s.erase j, f j * f k * f j
      _ = f j * (∑ k ∈ s.erase j, f k) * f j := by simp only [Finset.mul_sum, Finset.sum_mul]
      _ = f j * (1 - f j) * f j := by rw [hsum_erase_eq]
      _ = 0 := by rw [mul_sub, mul_one, (hproj j hj).isIdempotentElem.eq, sub_self, zero_mul]
  have hmem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have hterm_zero : star (f i * f j) * (f i * f j) = 0 :=
    eq_zero_of_sum_eq_zero_of_nonneg (fun k _ ↦ star_mul_self_nonneg (f k * f j)) hzero hmem
  exact eq_zero_of_star_mul_self_eq_zero hterm_zero

end Positivity

/-! ### Projective coloring operations and chromatic hierarchy -/

section ColoringAPI

/-- Projections assigned to distinct colors at the same vertex in a unital C⋆-algebra are
orthogonal. -/
theorem IsCStarColoring.orthog_colors {V : Type*} {G : SimpleGraph V} {k : ℕ} {A : Type*}
    [CStarAlgebra A] {P : V → Fin k → A} (hP : IsCStarColoring G k P) {v : V} {a b : Fin k}
    (hab : a ≠ b) :
    P v a * P v b = 0 :=
  orthog_of_sum_eq_one (fun c _ ↦ hP.isProj v c) (hP.sum_eq_one v)
    (Finset.mem_univ a) (Finset.mem_univ b) hab

/-- Every vertex family of a projective `k`-coloring in a unital C⋆-algebra forms a
`TauCeti.IsCompleteOrthogonalProjectionFamily`. -/
theorem IsCStarColoring.isCompleteOrthogonalProjectionFamily {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {A : Type*} [CStarAlgebra A] {P : V → Fin k → A} (hP : IsCStarColoring G k P)
    (v : V) :
    TauCeti.IsCompleteOrthogonalProjectionFamily (P v) where
  idem a := (hP.isProj v a).isIdempotentElem
  ortho _ _ hab := hP.orthog_colors hab
  complete := hP.sum_eq_one v
  isSelfAdjoint a := (hP.isProj v a).isSelfAdjoint

/-- Characterization of `IsCStarColoring` in a unital C⋆-algebra via
`TauCeti.IsCompleteOrthogonalProjectionFamily`. -/
theorem isCStarColoring_iff_completeOrthogonalProjectionFamily {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {A : Type*} [CStarAlgebra A] {P : V → Fin k → A} :
    IsCStarColoring G k P ↔
      (∀ v, TauCeti.IsCompleteOrthogonalProjectionFamily (P v)) ∧
      (∀ {u v}, G.Adj u v → ∀ a, P u a * P v a = 0) :=
  ⟨fun hP ↦ ⟨hP.isCompleteOrthogonalProjectionFamily, hP.orthog_adj⟩,
   fun ⟨hfam, hadj⟩ ↦
     ⟨fun v a ↦ (hfam v).isStarProjection a, fun v ↦ (hfam v).complete, hadj⟩⟩

/-- Pulling back a projective `k`-coloring along a graph homomorphism yields a projective
`k`-coloring. -/
theorem IsCStarColoring.comap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {A : Type*} [Ring A] [StarRing A] {P : W → Fin k → A} (hP : IsCStarColoring H k P)
    (f : G →g H) :
    IsCStarColoring G k (fun v a ↦ P (f v) a) where
  isProj v a := hP.isProj (f v) a
  sum_eq_one v := hP.sum_eq_one (f v)
  orthog_adj hadj a := hP.orthog_adj (f.map_rel hadj) a

/-- Extending a projective `k`-coloring to `k' ≥ k` colors by padding with `0`. -/
theorem IsCStarColoring.extend {V : Type*} {G : SimpleGraph V} {k k' : ℕ} (hk : k ≤ k')
    {A : Type*} [Ring A] [StarRing A] {P : V → Fin k → A} (hP : IsCStarColoring G k P) :
    IsCStarColoring G k' (fun v a ↦ if h : (a : ℕ) < k then P v ⟨a, h⟩ else 0) where
  isProj v a := by
    split_ifs with h
    · exact hP.isProj v ⟨a, h⟩
    · exact IsStarProjection.zero A
  sum_eq_one v := by
    have hsub : Finset.univ.map (Fin.castLEEmb hk) ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ x ∈ (Finset.univ : Finset (Fin k')),
        x ∉ Finset.univ.map (Fin.castLEEmb hk) →
          (if h : (x : ℕ) < k then P v ⟨x, h⟩ else 0) = 0 := by
      intro x _ hx
      split_ifs with hlt
      · exact absurd (Finset.mem_map.mpr ⟨(⟨x, hlt⟩ : Fin k), Finset.mem_univ _, rfl⟩) hx
      · rfl
    rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta]
    exact hP.sum_eq_one v
  orthog_adj {u v} hadj a := by
    split_ifs with h
    · exact hP.orthog_adj hadj ⟨a, h⟩
    · exact mul_zero 0

/-- Embedding an ordinary graph coloring into any unital star-ring using indicator projections. -/
theorem IsCStarColoring.of_coloring {V : Type*} {G : SimpleGraph V} {k : ℕ} {A : Type*}
    [Ring A] [StarRing A] (C : G.Coloring (Fin k)) :
    IsCStarColoring G k (fun v a ↦ if C v = a then (1 : A) else 0) where
  isProj v a := by
    split_ifs
    · exact IsStarProjection.one A
    · exact IsStarProjection.zero A
  sum_eq_one v := by
    simp
  orthog_adj {u v} hadj a := by
    have hne : C u ≠ C v := C.valid hadj
    split_ifs with hu hv
    · exact absurd (hu.trans hv.symm) hne
    · simp
    · simp
    · simp

/-- A projective `k`-coloring of a nonempty graph in a nontrivial star-ring forces `1 ≤ k`. -/
theorem IsCStarColoring.one_le_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {A : Type*} [Ring A] [Nontrivial A] [StarRing A] {P : V → Fin k → A}
    (hP : IsCStarColoring G k P) :
    1 ≤ k := by
  by_contra! hk0
  have hk : k = 0 := Nat.lt_one_iff.mp hk0
  subst hk
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsum := hP.sum_eq_one v
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- C⋆-colorability is monotone in the number of colors. -/
theorem IsCStarColorable.mono {V : Type*} {G : SimpleGraph V} {k k' : ℕ} (hk : k ≤ k')
    (h : IsCStarColorable G k) :
    IsCStarColorable G k' := by
  obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp h
  exact isCStarColorable_iff.mpr ⟨A, ‹_›, ‹_›, _, hP.extend hk⟩

/-- Quantum colorability is monotone in the number of colors. -/
theorem IsQuantumColorable.mono {V : Type*} {G : SimpleGraph V} {k k' : ℕ} (hk : k ≤ k')
    (h : IsQuantumColorable G k) :
    IsQuantumColorable G k' := by
  obtain ⟨d, _, P, hP⟩ := isQuantumColorable_iff.mp h
  exact isQuantumColorable_iff.mpr ⟨d, ‹_›, _, hP.extend hk⟩

/-- C⋆-colorability pulls back along graph homomorphisms. -/
theorem IsCStarColorable.of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : G →g H) (h : IsCStarColorable H k) :
    IsCStarColorable G k := by
  obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp h
  exact isCStarColorable_iff.mpr ⟨A, ‹_›, ‹_›, _, hP.comap f⟩

/-- Quantum colorability pulls back along graph homomorphisms. -/
theorem IsQuantumColorable.of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : G →g H) (h : IsQuantumColorable H k) :
    IsQuantumColorable G k := by
  obtain ⟨d, _, P, hP⟩ := isQuantumColorable_iff.mp h
  exact isQuantumColorable_iff.mpr ⟨d, ‹_›, _, hP.comap f⟩

/-- Every classically `k`-colorable graph is `k`-C⋆-colorable (realized over `ℂ`). -/
theorem IsCStarColorable.of_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.Colorable k) :
    IsCStarColorable G k := by
  obtain ⟨C⟩ := h
  exact isCStarColorable_iff.mpr
    ⟨ℂ, inferInstance, inferInstance, _, IsCStarColoring.of_coloring C⟩

/-- Every classically `k`-colorable graph is quantum `k`-colorable (realized in `1 × 1`
matrices). -/
theorem IsQuantumColorable.of_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.Colorable k) :
    IsQuantumColorable G k := by
  obtain ⟨C⟩ := h
  exact isQuantumColorable_iff.mpr ⟨1, inferInstance, _, IsCStarColoring.of_coloring C⟩

/-- Every quantum `k`-colorable graph is `k`-C⋆-colorable. -/
theorem IsCStarColorable.of_isQuantumColorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsQuantumColorable G k) :
    IsCStarColorable G k := by
  obtain ⟨d, hd, P, hP⟩ := isQuantumColorable_iff.mp h
  exact isCStarColorable_iff.mpr
    ⟨CStarMatrix (Fin d) (Fin d) ℂ, inferInstance, inferInstance, P, hP⟩

/-- C⋆-colorability in `k` colors is equivalent to `cstarChromaticNumber G ≤ k`. -/
theorem isCStarColorable_iff_cstarChromaticNumber_le {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsCStarColorable G k ↔ cstarChromaticNumber G ≤ k := by
  refine ⟨cstarChromaticNumber_le_of_isCStarColorable, fun hle ↦ ?_⟩
  have hex : ∃ m : ℕ, IsCStarColorable G m := by
    by_contra! hnone
    have hk1 : (((k + 1 : ℕ) : ℕ∞)) ≤ cstarChromaticNumber G :=
      le_cstarChromaticNumber_iff.mpr fun m hm ↦ absurd hm (hnone m)
    have hcontra := hk1.trans hle
    exact absurd (ENat.natCast_le_natCast.mp hcontra) (by omega)
  let S : Set ℕ := {m : ℕ | IsCStarColorable G m}
  have hS_ne : S.Nonempty := hex
  let m₀ : ℕ := sInf S
  have hm₀_mem : m₀ ∈ S := Nat.sInf_mem hS_ne
  have hm₀_le : (m₀ : ℕ∞) ≤ cstarChromaticNumber G :=
    le_cstarChromaticNumber_iff.mpr fun m hm ↦ ENat.natCast_le_natCast.mpr (Nat.sInf_le hm)
  exact hm₀_mem.mono (ENat.natCast_le_natCast.mp (hm₀_le.trans hle))

/-- Quantum colorability in `k` colors is equivalent to `quantumChromaticNumber G ≤ k`. -/
theorem isQuantumColorable_iff_quantumChromaticNumber_le {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsQuantumColorable G k ↔ quantumChromaticNumber G ≤ k := by
  refine ⟨quantumChromaticNumber_le_of_isQuantumColorable, fun hle ↦ ?_⟩
  have hex : ∃ m : ℕ, IsQuantumColorable G m := by
    by_contra! hnone
    have hk1 : (((k + 1 : ℕ) : ℕ∞)) ≤ quantumChromaticNumber G :=
      le_quantumChromaticNumber_iff.mpr fun m hm ↦ absurd hm (hnone m)
    have hcontra := hk1.trans hle
    exact absurd (ENat.natCast_le_natCast.mp hcontra) (by omega)
  let S : Set ℕ := {m : ℕ | IsQuantumColorable G m}
  have hS_ne : S.Nonempty := hex
  let m₀ : ℕ := sInf S
  have hm₀_mem : m₀ ∈ S := Nat.sInf_mem hS_ne
  have hm₀_le : (m₀ : ℕ∞) ≤ quantumChromaticNumber G :=
    le_quantumChromaticNumber_iff.mpr fun m hm ↦ ENat.natCast_le_natCast.mpr (Nat.sInf_le hm)
  exact hm₀_mem.mono (ENat.natCast_le_natCast.mp (hm₀_le.trans hle))

/-- A graph homomorphism `G →g H` implies `cstarChromaticNumber G ≤ cstarChromaticNumber H`. -/
theorem cstarChromaticNumber_mono_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) :
    cstarChromaticNumber G ≤ cstarChromaticNumber H :=
  le_cstarChromaticNumber_iff.mpr fun _ hk ↦
    cstarChromaticNumber_le_of_isCStarColorable (hk.of_hom f)

/-- A graph homomorphism `G →g H` implies `quantumChromaticNumber G ≤ quantumChromaticNumber H`. -/
theorem quantumChromaticNumber_mono_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) :
    quantumChromaticNumber G ≤ quantumChromaticNumber H :=
  le_quantumChromaticNumber_iff.mpr fun _ hk ↦
    quantumChromaticNumber_le_of_isQuantumColorable (hk.of_hom f)

/-- The C⋆-chromatic number is at most the quantum chromatic number. -/
theorem cstarChromaticNumber_le_quantumChromaticNumber {V : Type*} (G : SimpleGraph V) :
    cstarChromaticNumber G ≤ quantumChromaticNumber G :=
  le_quantumChromaticNumber_iff.mpr fun _ hk ↦
    cstarChromaticNumber_le_of_isCStarColorable (IsCStarColorable.of_isQuantumColorable hk)

/-- The quantum chromatic number is at most the classical chromatic number. -/
theorem quantumChromaticNumber_le_chromaticNumber {V : Type*} (G : SimpleGraph V) :
    quantumChromaticNumber G ≤ G.chromaticNumber := by
  rw [SimpleGraph.chromaticNumber_eq_biInf]
  exact le_iInf₂ fun _ hk ↦
    quantumChromaticNumber_le_of_isQuantumColorable
      (IsQuantumColorable.of_colorable (Set.mem_ofPred_eq.mp hk))

/-- The C⋆-chromatic number of `G.tensorProd H` is at most the minimum of the factors. -/
theorem cstarChromaticNumber_tensorProd_le_min {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) :
    cstarChromaticNumber (G.tensorProd H) ≤
      min (cstarChromaticNumber G) (cstarChromaticNumber H) :=
  le_min (cstarChromaticNumber_mono_of_hom (G.tensorProdFst H))
    (cstarChromaticNumber_mono_of_hom (G.tensorProdSnd H))

/-- The quantum chromatic number of `G.tensorProd H` is at most the minimum of the factors. -/
theorem quantumChromaticNumber_tensorProd_le_min {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) :
    quantumChromaticNumber (G.tensorProd H) ≤
      min (quantumChromaticNumber G) (quantumChromaticNumber H) :=
  le_min (quantumChromaticNumber_mono_of_hom (G.tensorProdFst H))
    (quantumChromaticNumber_mono_of_hom (G.tensorProdSnd H))

/-- The classical chromatic number of `G.tensorProd H` is at most the minimum of the factors. -/
theorem chromaticNumber_tensorProd_le_min {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).chromaticNumber ≤ min G.chromaticNumber H.chromaticNumber :=
  le_min (SimpleGraph.chromaticNumber_mono_of_hom (G.tensorProdFst H))
    (SimpleGraph.chromaticNumber_mono_of_hom (G.tensorProdSnd H))

end ColoringAPI

/-! ### Semidefinite theta bound, blowup, and Hoffman bound -/

section ThetaBounds

/-- Every real positive-semidefinite matrix `M` supported on a `k`-C⋆-colorable graph `X`
(`1 ≤ k`) satisfies `matrixSum M ≤ k * M.trace`. -/
theorem lem_psd {V : Type*} [Fintype V] {X : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix V V ℝ} (hM_psd : M.PosSemidef) (hM_supp : IsSupportedOn X M)
    {A : Type*} [CStarAlgebra A] [Nontrivial A] {P : V → Fin k → A}
    (hP : IsCStarColoring X k P) :
    matrixSum M ≤ (k : ℝ) * M.trace := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hspec := hM_psd.isHermitian.spectral_theorem
  let U : Matrix V V ℝ := (hM_psd.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hM_eq : M = U * Matrix.diagonal hM_psd.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hspec
  let B : Matrix V V ℝ :=
    Matrix.diagonal (fun r ↦ √(hM_psd.isHermitian.eigenvalues r)) * Uᵀ
  have hDD :
      Matrix.diagonal (fun r ↦ √(hM_psd.isHermitian.eigenvalues r)) *
        Matrix.diagonal (fun r ↦ √(hM_psd.isHermitian.eigenvalues r)) =
      Matrix.diagonal hM_psd.isHermitian.eigenvalues := by
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp [Real.mul_self_sqrt (hM_psd.eigenvalues_nonneg r)]
    · simp [hrs]
  have hBB : Bᵀ * B = M := by
    calc Bᵀ * B
      _ = U * ((Matrix.diagonal (fun r ↦ √(hM_psd.isHermitian.eigenvalues r)) *
            Matrix.diagonal (fun r ↦ √(hM_psd.isHermitian.eigenvalues r))) * Uᴴ) := by
          simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      _ = U * Matrix.diagonal hM_psd.isHermitian.eigenvalues * Uᴴ := by
          rw [hDD, Matrix.mul_assoc]
      _ = M := hM_eq.symm
  have hM_entry : ∀ u v : V, M u v = ∑ r : V, B r u * B r v := by
    intro u v
    have h := congrFun (congrFun hBB u) v
    simpa [Matrix.mul_apply] using h.symm
  let Y : V → Fin k → A := fun v a ↦ (k : ℝ) • P v a - 1
  have hY_sa : ∀ v a, IsSelfAdjoint (Y v a) := fun v a ↦
    ((IsSelfAdjoint.all (k : ℝ)).smul (hP.isProj v a).isSelfAdjoint).sub (IsSelfAdjoint.one A)
  have hpos_a : ∀ a : Fin k, 0 ≤ ∑ u : V, ∑ v : V, M u v • (Y u a * Y v a) := by
    intro a
    have hsum_eq : ∑ r : V, star (∑ u : V, B r u • Y u a) * (∑ v : V, B r v • Y v a) =
        ∑ u : V, ∑ v : V, M u v • (Y u a * Y v a) := by
      have hterm : ∀ r : V,
          star (∑ u : V, B r u • Y u a) * (∑ v : V, B r v • Y v a) =
            ∑ u : V, ∑ v : V, (B r u * B r v) • (Y u a * Y v a) := by
        intro r
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [star_smul, star_trivial, (hY_sa u a).star_eq, smul_mul_assoc, mul_smul_comm,
          smul_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_smul, hM_entry u v]
    rw [← hsum_eq]
    exact sum_nonneg fun r _ ↦ star_mul_self_nonneg _
  have hpos_total : 0 ≤ ∑ a : Fin k, ∑ u : V, ∑ v : V, M u v • (Y u a * Y v a) :=
    sum_nonneg fun a _ ↦ hpos_a a
  have hsum_Y : ∀ u v : V,
      ∑ a : Fin k, Y u a * Y v a =
        ((k : ℝ) ^ 2) • (∑ a : Fin k, P u a * P v a) - (k : ℝ) • (1 : A) := by
    intro u v
    have hmul : ∀ a : Fin k,
        Y u a * Y v a =
          ((k : ℝ) ^ 2) • (P u a * P v a) - (k : ℝ) • P u a - (k : ℝ) • P v a + 1 := by
      intro a
      simp only [Y, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_smul, sq]
      abel
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hP.sum_eq_one u, hP.sum_eq_one v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ k (1 : A)]
    abel
  have hoff_sum : ∀ u v : V,
      M u v • (∑ a : Fin k, P u a * P v a) = if u = v then M u u • (1 : A) else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hidem : ∀ a : Fin k, P u a * P u a = P u a :=
        fun a ↦ (hP.isProj u a).isIdempotentElem.eq
      simp only [hidem, hP.sum_eq_one u, ↓reduceIte]
    · have hzero : (M u v : ℝ) = 0 ∨ ∀ a : Fin k, P u a * P v a = 0 := by
        by_cases hadj : X.Adj u v
        · exact Or.inr (hP.orthog_adj hadj)
        · exact Or.inl (hM_supp.2 u v huv hadj)
      rcases hzero with hM0 | hP0
      · simp [huv, hM0]
      · simp [huv, hP0]
  have hswap :
      (∑ a : Fin k, ∑ u : V, ∑ v : V, M u v • (Y u a * Y v a)) =
        algebraMap ℝ A ((k : ℝ) * ((k : ℝ) * M.trace - matrixSum M)) := by
    calc ∑ a : Fin k, ∑ u : V, ∑ v : V, M u v • (Y u a * Y v a)
      _ = ∑ u : V, ∑ v : V, M u v • (∑ a : Fin k, Y u a * Y v a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.smul_sum]
      _ = ∑ u : V, ∑ v : V,
            (((M u v * (k : ℝ) ^ 2) • (∑ a : Fin k, P u a * P v a)) -
              (M u v * (k : ℝ)) • (1 : A)) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hsum_Y u v, smul_sub, smul_smul, smul_smul]
      _ = (∑ u : V, ∑ v : V, (k : ℝ) ^ 2 • (M u v • (∑ a : Fin k, P u a * P v a))) -
            ∑ u : V, ∑ v : V, (M u v * (k : ℝ)) • (1 : A) := by
          simp_rw [Finset.sum_sub_distrib, smul_smul, mul_comm ((k : ℝ) ^ 2)]
      _ = ((k : ℝ) ^ 2 * M.trace) • (1 : A) - ((k : ℝ) * matrixSum M) • (1 : A) := by
          congr 1
          · simp only [hoff_sum, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte, smul_smul, ← Finset.sum_smul, ← Finset.mul_sum, Matrix.trace,
              Matrix.diag_apply]
          · simp only [← Finset.sum_smul, ← Finset.sum_mul, matrixSum_def]
            rw [mul_comm _ (k : ℝ)]
      _ = algebraMap ℝ A ((k : ℝ) * ((k : ℝ) * M.trace - matrixSum M)) := by
          rw [← sub_smul, Algebra.algebraMap_eq_smul_one]
          congr 1
          ring
  rw [hswap] at hpos_total
  have hreal_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) * M.trace - matrixSum M) :=
    nonneg_of_algebraMap_nonneg hpos_total
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  nlinarith

/-- If `X` has a projective `k`-coloring in a nonzero unital C⋆-algebra (`1 ≤ k`) and `V` is
nonempty, then `Xᶜ.lovaszTheta ≤ k`. -/
theorem lovaszTheta_compl_le_of_isCStarColoring {V : Type*} [Fintype V] [Nonempty V]
    {X : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {A : Type*} [CStarAlgebra A] [Nontrivial A]
    {P : V → Fin k → A} (hP : IsCStarColoring X k P) :
    Xᶜ.lovaszTheta ≤ (k : ℝ) := by
  rw [lovaszTheta_compl_le_iff]
  intro B hB
  rcases mem_lovaszThetaSet_compl_iff.mp hB with ⟨hpsd, htr, hsupp⟩
  simpa [htr] using lem_psd hk hpsd hsupp hP

/-- Lexicographic blowup bound: if `M` is real positive semidefinite and supported on `F`, and
`F.lexProd (⊤ : SimpleGraph (Fin t))` has a `k`-coloring in a nonzero unital C⋆-algebra
(`1 ≤ t`, `1 ≤ k`), then `t * matrixSum M ≤ k * M.trace`. -/
theorem cor_blowup {V : Type*} [Fintype V] {F : SimpleGraph V} {t k : ℕ} (ht : 1 ≤ t)
    (hk : 1 ≤ k) {M : Matrix V V ℝ} (hM_psd : M.PosSemidef) (hM_supp : IsSupportedOn F M)
    {A : Type*} [CStarAlgebra A] [Nontrivial A] {P : V × Fin t → Fin k → A}
    (hP : IsCStarColoring (F.lexProd (⊤ : SimpleGraph (Fin t))) k P) :
    (t : ℝ) * matrixSum M ≤ (k : ℝ) * M.trace := by
  let M' : Matrix (V × Fin t) (V × Fin t) ℝ := M.submatrix Prod.fst Prod.fst
  have hM'_psd : M'.PosSemidef := hM_psd.submatrix Prod.fst
  have hM'_supp : IsSupportedOn (F.lexProd (⊤ : SimpleGraph (Fin t))) M' := by
    refine isSupportedOn_iff.mpr ⟨?_, fun x y hne hnad ↦ ?_⟩
    · ext x y
      exact hM_supp.1.apply x.1 y.1
    · rw [SimpleGraph.lexProd_adj, not_or] at hnad
      have hfst_ne : x.1 ≠ y.1 := by
        intro heq
        have hsnd_ne : x.2 ≠ y.2 := fun hsnd ↦ hne (Prod.ext heq hsnd)
        exact hnad.2 ⟨heq, hsnd_ne⟩
      exact hM_supp.2 x.1 y.1 hfst_ne hnad.1
  have htr : M'.trace = (t : ℝ) * M.trace := by
    simp only [M', Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum : matrixSum M' = (t : ℝ) * ((t : ℝ) * matrixSum M) := by
    simp only [M', matrixSum_def, Matrix.submatrix_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hpsd := lem_psd hk hM'_psd hM'_supp hP
  rw [hsum, htr] at hpsd
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  nlinarith

/-- Criterion ruling out a projective `k`-coloring of `F.lexProd (⊤ : SimpleGraph (Fin t))` in
any nonzero unital C⋆-algebra `A` from a semidefinite matrix witness supported on `F`. -/
theorem not_isCStarColoring_lexProd_top_of_lt {V : Type*} [Fintype V] {F : SimpleGraph V}
    {t k : ℕ} (ht : 1 ≤ t) {M : Matrix V V ℝ} (hM_psd : M.PosSemidef)
    (hM_supp : IsSupportedOn F M) (hgap : (k : ℝ) * M.trace < (t : ℝ) * matrixSum M)
    {A : Type*} [CStarAlgebra A] [Nontrivial A] (P : V × Fin t → Fin k → A) :
    ¬ IsCStarColoring (F.lexProd (⊤ : SimpleGraph (Fin t))) k P := by
  intro hP
  have hneV : Nonempty V := by
    by_contra! hV
    have hsum0 : matrixSum M = 0 := by simp [matrixSum_def]
    simp [hsum0] at hgap
  have : Nonempty V := hneV
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hk : 1 ≤ k := hP.one_le_of_nonempty
  have hle := cor_blowup ht hk hM_psd hM_supp hP
  linarith

/-- Criterion ruling out `k`-C⋆-colorability of `F.lexProd (⊤ : SimpleGraph (Fin t))` from a
semidefinite matrix witness supported on `F`. -/
theorem not_isCStarColorable_lexProd_top_of_lt {V : Type*} [Fintype V] {F : SimpleGraph V}
    {t k : ℕ} (ht : 1 ≤ t) {M : Matrix V V ℝ} (hM_psd : M.PosSemidef)
    (hM_supp : IsSupportedOn F M) (hgap : (k : ℝ) * M.trace < (t : ℝ) * matrixSum M) :
    ¬ IsCStarColorable (F.lexProd (⊤ : SimpleGraph (Fin t))) k := by
  intro hc
  obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp hc
  exact not_isCStarColoring_lexProd_top_of_lt ht hM_psd hM_supp hgap P hP

/-- For any finite simple graph `X` on a nonempty vertex set, shifting the adjacency matrix by
minus its least eigenvalue yields a positive-semidefinite matrix. -/
theorem posSemidef_adjMatrix_sub_minEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (X : SimpleGraph V) [DecidableRel X.Adj] :
    let hA := (X.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (X.adjMatrix ℝ - μ • (1 : Matrix V V ℝ)).PosSemidef := by
  intro hA μ
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hA_eq : X.adjMatrix ℝ = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hA.spectral_theorem
  have h1_eq : (1 : Matrix V V ℝ) = U * (1 : Matrix V V ℝ) * Uᴴ := by
    have hUU : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
    rw [Matrix.mul_one, hUU]
  have hM_eq : X.adjMatrix ℝ - μ • (1 : Matrix V V ℝ) =
      U * Matrix.diagonal (fun i ↦ hA.eigenvalues i - μ) * Uᴴ := by
    conv_lhs => rw [hA_eq, h1_eq]
    rw [← Matrix.diagonal_one, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    simp only [Pi.smul_def, smul_eq_mul, mul_one, ← Matrix.mul_sub, ← Matrix.sub_mul,
      ← Matrix.diagonal_sub]
  rw [hM_eq]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  refine Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr ?_
  change hA.eigenvalues₀ ⟨Fintype.card V - 1, _⟩ ≤
    hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
  exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _))

/-- `X.adjMatrix ℝ - r • 1` is supported on `X` for any scalar `r`. -/
theorem isSupportedOn_adjMatrix_sub_smul_one {V : Type*} [DecidableEq V] (X : SimpleGraph V)
    [DecidableRel X.Adj] (r : ℝ) :
    IsSupportedOn X (X.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) := by
  refine isSupportedOn_iff.mpr ⟨?_, fun u v huv hnad ↦ ?_⟩
  · exact (X.isSymm_adjMatrix (α := ℝ)).sub (Matrix.isSymm_one.smul r)
  · simp [SimpleGraph.adjMatrix_apply, hnad, huv]

/-- Trace of `X.adjMatrix ℝ - r • 1`. -/
theorem trace_adjMatrix_sub_smul_one {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    [DecidableRel X.Adj] (r : ℝ) :
    (X.adjMatrix ℝ - r • (1 : Matrix V V ℝ)).trace = -(Fintype.card V : ℝ) * r := by
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, SimpleGraph.trace_adjMatrix,
    Matrix.trace_one, zero_sub]
  ring

/-- Entry sum of `X.adjMatrix ℝ - r • 1` for a `d`-regular graph `X`. -/
theorem matrixSum_adjMatrix_sub_smul_one_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {d : ℕ} (hreg : X.IsRegularOfDegree d) (r : ℝ) :
    matrixSum (X.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) =
      (Fintype.card V : ℝ) * ((d : ℝ) - r) := by
  rw [matrixSum_sub, matrixSum_smul, matrixSum_one]
  have hA_sum : matrixSum (X.adjMatrix ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    rw [matrixSum_def]
    have hrow : ∀ u : V, (∑ v : V, X.adjMatrix ℝ u v) = (d : ℝ) := by
      intro u
      have h := X.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := u)
      simpa [Matrix.mulVec, dotProduct] using h
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hA_sum]
  ring

/-- Hoffman's ratio lower bound on `Xᶜ.lovaszTheta` for a nonempty `d`-regular graph (`1 ≤ d`). -/
theorem hoffman_le_lovaszTheta_compl {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {d : ℕ} (hreg : X.IsRegularOfDegree d)
    (hd : 1 ≤ d) :
    let hA := (X.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    μ < 0 ∧ 1 + (d : ℝ) / |μ| ≤ Xᶜ.lovaszTheta := by
  intro hA μ
  have hμ_lt : μ < 0 := X.eigenvalues₀_last_adjMatrix_lt_zero hreg hd
  refine ⟨hμ_lt, ?_⟩
  let M : Matrix V V ℝ := X.adjMatrix ℝ - μ • (1 : Matrix V V ℝ)
  have hM_psd : M.PosSemidef := posSemidef_adjMatrix_sub_minEigenvalue X
  have hM_supp : IsSupportedOn X M := isSupportedOn_adjMatrix_sub_smul_one X μ
  have hM_tr : M.trace = -(Fintype.card V : ℝ) * μ := trace_adjMatrix_sub_smul_one X μ
  have hM_sum : matrixSum M = (Fintype.card V : ℝ) * ((d : ℝ) - μ) :=
    matrixSum_adjMatrix_sub_smul_one_of_regular hreg μ
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have htr_pos : 0 < M.trace := by
    rw [hM_tr]
    nlinarith
  let B : Matrix V V ℝ := (M.trace)⁻¹ • M
  have hB_mem : B ∈ Xᶜ.lovaszThetaSet := by
    refine mem_lovaszThetaSet_compl_iff.mpr ⟨hM_psd.smul (inv_nonneg.mpr htr_pos.le), ?_, ?_⟩
    · simp [B, Matrix.trace_smul, htr_pos.ne']
    · refine isSupportedOn_iff.mpr ⟨hM_supp.1.smul _, fun u v huv hnad ↦ ?_⟩
      simp [B, hM_supp.2 u v huv hnad]
  have hB_sum : matrixSum B = 1 + (d : ℝ) / |μ| := by
    rw [matrixSum_smul, hM_sum, hM_tr, abs_of_neg hμ_lt]
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    have hμ_ne : μ ≠ 0 := hμ_lt.ne
    field_simp [hn_ne, hμ_ne]
    ring
  exact hB_sum ▸ matrixSum_le_lovaszTheta_compl hB_mem

/-- Hoffman's ratio lower bound for C⋆-colorings of a nonempty `d`-regular graph (`1 ≤ d`). -/
theorem rem_hoffman {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {X : SimpleGraph V}
    [DecidableRel X.Adj] {d k : ℕ} (hreg : X.IsRegularOfDegree d) (hd : 1 ≤ d)
    {A : Type*} [CStarAlgebra A] [Nontrivial A] {P : V → Fin k → A}
    (hP : IsCStarColoring X k P) :
    let hA := (X.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    μ < 0 ∧ 1 + (d : ℝ) / |μ| ≤ Xᶜ.lovaszTheta ∧ 1 + (d : ℝ) / |μ| ≤ (k : ℝ) := by
  intro hA μ
  obtain ⟨hμ_lt, htheta⟩ := hoffman_le_lovaszTheta_compl hreg hd
  have hk : 1 ≤ k := hP.one_le_of_nonempty
  have hle_k : Xᶜ.lovaszTheta ≤ (k : ℝ) := lovaszTheta_compl_le_of_isCStarColoring hk hP
  exact ⟨hμ_lt, htheta, htheta.trans hle_k⟩

/-- Excluding closed walks of length `5` already excludes closed walks of length `3`. -/
theorem no_walk_three_of_no_walk_five {V : Type*} {F : SimpleGraph V}
    (h5 : ∀ (u : V) (w : F.Walk u u), w.length ≠ 5) :
    ∀ (u : V) (w : F.Walk u u), w.length ≠ 3 := by
  intro u w hlen
  cases w with
  | nil => simp at hlen
  | @cons _ v _ hadj q =>
    have h5walk : (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm
        (SimpleGraph.Walk.cons hadj q))).length = 5 := by
      simp only [SimpleGraph.Walk.length_cons] at hlen ⊢
      omega
    exact h5 u _ h5walk

/-- Equivalence between having no closed walk of length `3` or `5`, having no cycle of length `3`
or `5`, and being bipartite or having extended odd girth at least `7`. -/
theorem rem_hypotheses_i {V : Type*} (F : SimpleGraph V) :
    List.TFAE
      [∀ (u : V) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5,
       ∀ (u : V) (w : F.Walk u u), w.IsCycle → w.length ≠ 3 ∧ w.length ≠ 5,
       F.IsBipartite ∨ 7 ≤ F.eoddGirth] := by
  tfae_have 1 → 2 := fun h u w _ ↦ h u w
  tfae_have 2 → 3 := by
    intro hcyc
    by_cases hb : F.IsBipartite
    · exact Or.inl hb
    · refine Or.inr (SimpleGraph.le_eoddGirth.mpr fun a w hw hodd ↦ ?_)
      have h3 : 3 ≤ w.length := hw.three_le_length
      have hne := hcyc a w hw
      obtain ⟨m, hm⟩ := hodd
      have h7 : 7 ≤ w.length := by omega
      exact_mod_cast h7
  tfae_have 3 → 1 := by
    intro h3 u w
    constructor
    · intro hlen3
      have hodd : Odd w.length := hlen3 ▸ by decide
      obtain ⟨v, c, hc, hcodd, hcle, _⟩ := w.exists_isCycle_odd_length_le hodd
      rcases h3 with hb | hg
      · exact (SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mp hb) ⟨v, c, hc, hcodd⟩
      · have hle : F.eoddGirth ≤ c.length := hc.eoddGirth_le_length hcodd
        have h7c : (7 : ℕ∞) ≤ c.length := hg.trans hle
        have h7c' : 7 ≤ c.length := ENat.natCast_le_natCast.mp h7c
        omega
    · intro hlen5
      have hodd : Odd w.length := hlen5 ▸ by decide
      obtain ⟨v, c, hc, hcodd, hcle, _⟩ := w.exists_isCycle_odd_length_le hodd
      rcases h3 with hb | hg
      · exact (SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mp hb) ⟨v, c, hc, hcodd⟩
      · have hle : F.eoddGirth ≤ c.length := hc.eoddGirth_le_length hcodd
        have h7c : (7 : ℕ∞) ≤ c.length := hg.trans hle
        have h7c' : 7 ≤ c.length := ENat.natCast_le_natCast.mp h7c
        omega
  tfae_finish

/-- Equivalence between having no closed walk of length `5` and being bipartite or having extended
odd girth at least `7`. -/
theorem no_walk_five_iff_isBipartite_or_seven_le_eoddGirth {V : Type*} (F : SimpleGraph V) :
    (∀ (u : V) (w : F.Walk u u), w.length ≠ 5) ↔ F.IsBipartite ∨ 7 ≤ F.eoddGirth := by
  have h13 : (∀ (u : V) (w : F.Walk u u), w.length ≠ 3 ∧ w.length ≠ 5) ↔
      F.IsBipartite ∨ 7 ≤ F.eoddGirth :=
    (rem_hypotheses_i F).out 1 3
  exact ⟨fun h5 ↦ h13.mp (fun u w ↦ ⟨no_walk_three_of_no_walk_five h5 u w, h5 u w⟩),
    fun h u w ↦ (h13.mpr h u w).2⟩

/-- Equivalence between the existence of a semidefinite matrix witness supported on `F` with
`t * matrixSum M > c * M.trace` and `Fᶜ.lovaszTheta > c / t`. -/
theorem rem_hypotheses_ii {V : Type*} [Fintype V] [Nonempty V] (F : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t) (c : ℝ) :
    (∃ M : Matrix V V ℝ, M.PosSemidef ∧ IsSupportedOn F M ∧
        (t : ℝ) * matrixSum M > c * M.trace) ↔
      Fᶜ.lovaszTheta > c / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  constructor
  · rintro ⟨M, hM_psd, hM_supp, hgap⟩
    have htr_ne : M.trace ≠ 0 := by
      intro htr0
      have hM0 : M = 0 := Matrix.PosSemidef.trace_eq_zero_iff hM_psd |>.mp htr0
      simp [hM0] at hgap
    have htr_pos : 0 < M.trace := lt_of_le_of_ne hM_psd.trace_nonneg htr_ne.symm
    let B : Matrix V V ℝ := (M.trace)⁻¹ • M
    have hB_mem : B ∈ Fᶜ.lovaszThetaSet := by
      refine mem_lovaszThetaSet_compl_iff.mpr ⟨hM_psd.smul (inv_nonneg.mpr htr_pos.le), ?_, ?_⟩
      · simp [B, Matrix.trace_smul, htr_pos.ne']
      · refine isSupportedOn_iff.mpr ⟨hM_supp.1.smul _, fun u v huv hnad ↦ ?_⟩
        simp [B, hM_supp.2 u v huv hnad]
    have hB_gt : c / (t : ℝ) < matrixSum B := by
      rw [matrixSum_smul, mul_comm M.trace⁻¹, lt_mul_inv_iff₀ htr_pos, div_mul_eq_mul_div,
        div_lt_iff₀ ht_pos, mul_comm (matrixSum M) (t : ℝ)]
      exact hgap
    exact hB_gt.trans_le (matrixSum_le_lovaszTheta_compl hB_mem)
  · intro htheta
    obtain ⟨B, hB_mem, hB_sum⟩ := exists_mem_lovaszThetaSet_compl_eq_lovaszTheta F
    rcases mem_lovaszThetaSet_compl_iff.mp hB_mem with ⟨hB_psd, hB_tr, hB_supp⟩
    refine ⟨B, hB_psd, hB_supp, ?_⟩
    rw [hB_sum, hB_tr, mul_one]
    exact (div_lt_iff₀ ht_pos).mp htheta |>.trans_eq (mul_comm _ _)

/-- Every real positive-semidefinite matrix `M` supported on a bipartite graph `F` satisfies
`matrixSum M ≤ 2 * M.trace`. -/
theorem matrixSum_le_two_mul_trace_of_isBipartite {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hb : F.IsBipartite) {M : Matrix V V ℝ} (hM_psd : M.PosSemidef)
    (hM_supp : IsSupportedOn F M) :
    matrixSum M ≤ 2 * M.trace := by
  obtain ⟨C⟩ := hb
  simpa using lem_psd (k := 2) (by decide) hM_psd hM_supp
    (IsCStarColoring.of_coloring (A := ℂ) C)

/-- A bipartite graph `F` admits no positive-semidefinite matrix `M` supported on `F` satisfying
`c * M.trace < t * matrixSum M` whenever `2 * t ≤ c`. -/
theorem not_theta_hypothesis_of_isBipartite {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hb : F.IsBipartite) {t c : ℕ} (htc : 2 * t ≤ c) {M : Matrix V V ℝ} (hM_psd : M.PosSemidef)
    (hM_supp : IsSupportedOn F M) :
    ¬ ((c : ℝ) * M.trace < (t : ℝ) * matrixSum M) := by
  intro hgap
  have hle : matrixSum M ≤ 2 * M.trace :=
    matrixSum_le_two_mul_trace_of_isBipartite hb hM_psd hM_supp
  have htr : 0 ≤ M.trace := hM_psd.trace_nonneg
  have h2tc : (2 * t : ℝ) ≤ (c : ℝ) := by exact_mod_cast htc
  have h1 : (t : ℝ) * matrixSum M ≤ (t : ℝ) * (2 * M.trace) :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg t)
  have h2 : (2 * t : ℝ) * M.trace ≤ (c : ℝ) * M.trace :=
    mul_le_mul_of_nonneg_right h2tc htr
  linarith

/-- Any graph `F` without closed walks of length `5` that admits a positive-semidefinite matrix
`M` supported on `F` with `c * M.trace < t * matrixSum M` (`2 * t ≤ c`) is non-bipartite and has
odd girth at least `7`. -/
theorem seven_le_eoddGirth_of_theta_hypothesis {V : Type*} [Fintype V] {F : SimpleGraph V}
    (h5 : ∀ (u : V) (w : F.Walk u u), w.length ≠ 5) {t c : ℕ} (htc : 2 * t ≤ c)
    {M : Matrix V V ℝ} (hM_psd : M.PosSemidef) (hM_supp : IsSupportedOn F M)
    (hgap : (c : ℝ) * M.trace < (t : ℝ) * matrixSum M) :
    ¬ F.IsBipartite ∧ 7 ≤ F.eoddGirth ∧ 7 ≤ F.oddGirth := by
  have hnb : ¬ F.IsBipartite := fun hb ↦
    not_theta_hypothesis_of_isBipartite hb htc hM_psd hM_supp hgap
  have h7e : 7 ≤ F.eoddGirth := by
    rcases (no_walk_five_iff_isBipartite_or_seven_le_eoddGirth F).mp h5 with hb | h7
    · exact absurd hb hnb
    · exact h7
  have h7o : 7 ≤ F.oddGirth := by
    have hcast : ((F.oddGirth : ℕ) : ℕ∞) = F.eoddGirth :=
      SimpleGraph.natCast_oddGirth_eq_eoddGirth hnb
    exact ENat.natCast_le_natCast.mp (hcast ▸ h7e)
  exact ⟨hnb, h7e, h7o⟩

end ThetaBounds

/-! ### Characterization of 1- and 2-colorability and small witnesses -/

section SmallChromatic

/-- A graph admitting a projective `1`-coloring in a nontrivial unital star-ring is edgeless. -/
theorem eq_bot_of_isCStarColoring_one {V : Type*} {X : SimpleGraph V} {A : Type*} [Ring A]
    [Nontrivial A] [StarRing A] {P : V → Fin 1 → A} (hP : IsCStarColoring X 1 P) :
    X = ⊥ := by
  refine SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ ?_
  have hu : P u 0 = 1 := by simpa using hP.sum_eq_one u
  have hv : P v 0 = 1 := by simpa using hP.sum_eq_one v
  have h0 : P u 0 * P v 0 = 0 := hP.orthog_adj hadj 0
  rw [hu, hv, one_mul] at h0
  exact one_ne_zero h0

/-- A graph is `1`-C⋆-colorable if and only if it is edgeless. -/
theorem isCStarColorable_one_iff_eq_bot {V : Type*} (X : SimpleGraph V) :
    IsCStarColorable X 1 ↔ X = ⊥ := by
  constructor
  · intro h
    obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp h
    exact eq_bot_of_isCStarColoring_one hP
  · intro h
    subst h
    exact IsCStarColorable.of_colorable (SimpleGraph.colorable_one_iff.mpr rfl)

/-- A graph is quantum `1`-colorable if and only if it is edgeless. -/
theorem isQuantumColorable_one_iff_eq_bot {V : Type*} (X : SimpleGraph V) :
    IsQuantumColorable X 1 ↔ X = ⊥ := by
  constructor
  · intro h
    obtain ⟨d, _, P, hP⟩ := isQuantumColorable_iff.mp h
    exact eq_bot_of_isCStarColoring_one hP
  · intro h
    subst h
    exact IsQuantumColorable.of_colorable (SimpleGraph.colorable_one_iff.mpr rfl)

/-- Any graph admitting a projective `2`-coloring in a nontrivial unital star-ring is bipartite. -/
theorem isBipartite_of_isCStarColoring_two {V : Type*} {X : SimpleGraph V} {A : Type*} [Ring A]
    [Nontrivial A] [StarRing A] {P : V → Fin 2 → A} (hP : IsCStarColoring X 2 P) :
    X.IsBipartite := by
  have h01 : ∀ v : V, P v 0 + P v 1 = 1 := fun v ↦ by
    simpa [Fin.sum_univ_two] using hP.sum_eq_one v
  have hadj : ∀ {u v : V}, X.Adj u v → P v 0 = 1 - P u 0 := by
    intro u v huv
    have hp0 : P u 0 * P v 0 = 0 := hP.orthog_adj huv 0
    have hp1 : P u 1 * P v 1 = 0 := hP.orthog_adj huv 1
    have hu1 : P u 1 = 1 - P u 0 := eq_sub_of_add_eq' (h01 u)
    have hv1 : P v 1 = 1 - P v 0 := eq_sub_of_add_eq' (h01 v)
    simp only [hu1, hv1, sub_mul, mul_sub, one_mul, mul_one, hp0, sub_zero] at hp1
    calc P v 0
      _ = P v 0 + (1 - P u 0 - P v 0) := by rw [hp1, add_zero]
      _ = 1 - P u 0 := by abel
  have hwalk : ∀ {u v : V} (w : X.Walk u v),
      P v 0 = if Even w.length then P u 0 else 1 - P u 0 := by
    intro u v w
    induction w with
    | nil => simp
    | @cons x y z hxy q ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih, hadj hxy]
      split_ifs <;> simp
  refine SimpleGraph.isBipartite_iff_forall_walk_even.mpr fun u w ↦ ?_
  by_contra hnot_even
  have hw := hwalk w
  simp only [hnot_even, ↓reduceIte] at hw
  have h2 : P u 0 + P u 0 = 1 := eq_sub_iff_add_eq.mp hw
  have hidem : P u 0 * P u 0 = P u 0 := (hP.isProj u 0).isIdempotentElem.eq
  have hsq : (1 : A) + 1 = 1 := by
    calc (1 : A) + 1
      _ = (P u 0 + P u 0) + (P u 0 + P u 0) := by rw [h2]
      _ = (P u 0 * P u 0 + P u 0 * P u 0) + (P u 0 * P u 0 + P u 0 * P u 0) := by rw [hidem]
      _ = (P u 0 + P u 0) * (P u 0 + P u 0) := by rw [add_mul, mul_add]
      _ = 1 * 1 := by rw [h2]
      _ = 1 := one_mul 1
  exact one_ne_zero (add_eq_right.mp hsq)

/-- Existence of a projective `2`-coloring in any nontrivial unital star-ring is equivalent to
bipartiteness. -/
theorem isCStarColoring_two_iff_isBipartite {V : Type*} (X : SimpleGraph V) (A : Type*) [Ring A]
    [Nontrivial A] [StarRing A] :
    (∃ P : V → Fin 2 → A, IsCStarColoring X 2 P) ↔ X.IsBipartite := by
  refine ⟨fun ⟨_, hP⟩ ↦ isBipartite_of_isCStarColoring_two hP, fun hb ↦ ?_⟩
  obtain ⟨C⟩ := hb
  exact ⟨_, IsCStarColoring.of_coloring C⟩

/-- A graph is `2`-C⋆-colorable if and only if it is bipartite. -/
theorem isCStarColorable_two_iff_isBipartite {V : Type*} (X : SimpleGraph V) :
    IsCStarColorable X 2 ↔ X.IsBipartite := by
  refine ⟨fun h ↦ ?_, IsCStarColorable.of_colorable⟩
  obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp h
  exact isBipartite_of_isCStarColoring_two hP

/-- A graph is quantum `2`-colorable if and only if it is bipartite. -/
theorem isQuantumColorable_two_iff_isBipartite {V : Type*} (X : SimpleGraph V) :
    IsQuantumColorable X 2 ↔ X.IsBipartite := by
  refine ⟨fun h ↦ ?_, IsQuantumColorable.of_colorable⟩
  obtain ⟨d, _, P, hP⟩ := isQuantumColorable_iff.mp h
  exact isBipartite_of_isCStarColoring_two hP

/-- Concrete witness: `K_2` admits a projective `2`-coloring in `ℂ`. -/
theorem exists_isCStarColoring_top_fin_two :
    ∃ P : Fin 2 → Fin 2 → ℂ, IsCStarColoring (⊤ : SimpleGraph (Fin 2)) 2 P :=
  ⟨_, IsCStarColoring.of_coloring (⊤ : SimpleGraph (Fin 2)).selfColoring⟩

/-- Exact evaluation on `K_2`: `cstarChromaticNumber (⊤ : SimpleGraph (Fin 2)) = 2`. -/
theorem cstarChromaticNumber_top_fin_two :
    cstarChromaticNumber (⊤ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP⟩ := exists_isCStarColoring_top_fin_two
    exact cstarChromaticNumber_le_of_isCStarColoring hP
  · change ((2 : ℕ) : ℕ∞) ≤ cstarChromaticNumber (⊤ : SimpleGraph (Fin 2))
    rw [natCast_le_cstarChromaticNumber_iff]
    intro k hk
    by_contra! hlt
    have hk1 : k ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hbot : (⊤ : SimpleGraph (Fin 2)) = ⊥ :=
      (isCStarColorable_one_iff_eq_bot _).mp (hk.mono hk1)
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj

/-- Exact evaluation on `K_3`: `cstarChromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem cstarChromaticNumber_top_fin_three :
    cstarChromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3 := by
  refine le_antisymm ?_ ?_
  · exact cstarChromaticNumber_le_of_isCStarColorable
      (IsCStarColorable.of_colorable (⊤ : SimpleGraph (Fin 3)).selfColoring.colorable)
  · change ((3 : ℕ) : ℕ∞) ≤ cstarChromaticNumber (⊤ : SimpleGraph (Fin 3))
    rw [natCast_le_cstarChromaticNumber_iff]
    intro k hk
    obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp hk
    have hk1 : 1 ≤ k := hP.one_le_of_nonempty
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    have hJ_psd : J.PosSemidef := TauCeti.posSemidef_const_one
    have hJ_supp : IsSupportedOn (⊤ : SimpleGraph (Fin 3)) J :=
      isSupportedOn_iff.mpr ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl,
        fun u v huv hnad ↦ absurd huv hnad⟩
    have hpsd := lem_psd hk1 hJ_psd hJ_supp hP
    have htr : J.trace = 3 := by simp [J, Matrix.trace]
    have hsum : matrixSum J = 9 := by simp [J, matrixSum_def]; norm_num
    rw [htr, hsum] at hpsd
    have h3 : (3 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h3

/-- Exact evaluation on `K_2`: `quantumChromaticNumber (⊤ : SimpleGraph (Fin 2)) = 2`. -/
theorem quantumChromaticNumber_top_fin_two :
    quantumChromaticNumber (⊤ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm ?_ ?_
  · calc quantumChromaticNumber (⊤ : SimpleGraph (Fin 2))
      _ ≤ (⊤ : SimpleGraph (Fin 2)).chromaticNumber :=
        quantumChromaticNumber_le_chromaticNumber _
      _ = 2 := by simp
  · exact cstarChromaticNumber_top_fin_two ▸
      cstarChromaticNumber_le_quantumChromaticNumber (⊤ : SimpleGraph (Fin 2))

/-- Exact evaluation on `K_3`: `quantumChromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem quantumChromaticNumber_top_fin_three :
    quantumChromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3 := by
  refine le_antisymm ?_ ?_
  · calc quantumChromaticNumber (⊤ : SimpleGraph (Fin 3))
      _ ≤ (⊤ : SimpleGraph (Fin 3)).chromaticNumber :=
        quantumChromaticNumber_le_chromaticNumber _
      _ = 3 := by simp
  · exact cstarChromaticNumber_top_fin_three ▸
      cstarChromaticNumber_le_quantumChromaticNumber (⊤ : SimpleGraph (Fin 3))

end SmallChromatic

end Papers.arxiv_2609_20690
