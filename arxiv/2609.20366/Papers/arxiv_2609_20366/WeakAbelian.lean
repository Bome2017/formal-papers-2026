module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, J. Shallit,
   "Brown-Gerver-Ramsey Theorems in Small Dimensions", arXiv:2609.20366,
   https://arxiv.org/abs/2609.20366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Weak Abelian Powers and Lattice Walks

This module formalizes Section 2 of Stijn Cambie, Erik Kalviainen, and J. Shallit,
*Brown-Gerver-Ramsey Theorems in Small Dimensions* (`arXiv:2609.20366`,
`shortversion9.tex`). It develops lattice walks in
`ℕ^k` using standard unit basis vector steps, collinearity-avoidance predicates and their
equivariance/pullback properties (including the `EuclideanSpace ℝ (Fin k)` bridge), normalized
Parikh vectors built over `List.abelianVector` (`PaperLib.Combinatorics.Words.Standardization`),
weak abelian `t`-th powers and avoidance for finite and infinite words, the equivalence between
avoiding `t + 1` collinear walk points and avoiding weak abelian `t`-th powers, and the
normalized-Parikh-multiplicity characterization of the minimal avoidance exponent.

## Main declarations

- `Papers.arxiv_2609_20366.stdBasis`, `Papers.arxiv_2609_20366.toRealVec`,
  `Papers.arxiv_2609_20366.IsStdBasisWalk`:
  standard unit basis vectors in `ℕ^k`, coercion to `ℝ^k`, and infinite standard-basis lattice
  walks (with coordinate sum and injectivity).
- `Papers.arxiv_2609_20366.basisWalkPoints`, `Papers.arxiv_2609_20366.infBasisWalkPoints`:
  finite and infinite lattice walks induced by words over `Fin k`.
- `Papers.arxiv_2609_20366.AvoidsCollinearPointsOn`,
  `Papers.arxiv_2609_20366.AvoidsCollinearPoints`:
  collinearity avoidance on `m` points, `Fin m` injective/monotone characterizations, affine line
  intersection cardinality bounds (`2 ≤ m`), `LinearEquiv` transfer, injective `LinearMap`
  pullback, and the `EuclideanSpace ℝ (Fin k)` bridge via `WithLp.linearEquiv 2 ℝ (Fin k → ℝ)`.
- `Papers.arxiv_2609_20366.normParikhVec`,
  `Papers.arxiv_2609_20366.IsWeakAbelianPower`,
  `Papers.arxiv_2609_20366.AvoidsWeakAbelianPower`,
  `Papers.arxiv_2609_20366.InfAvoidsWeakAbelianPower`:
  normalized Parikh vectors in `ℚ^α` via `List.abelianVector`, weak abelian `t`-th powers, and
  finite/infinite avoidance predicates.
- `Papers.arxiv_2609_20366.infAvoidsWeakAbelianPower_iff_forall_avoids`,
  `Papers.arxiv_2609_20366.avoidsCollinear_basisWalkPoints_iff`,
  `Papers.arxiv_2609_20366.avoidsCollinear_infBasisWalkPoints_iff`:
  prefix characterization of infinite avoidance and finite/infinite walk-to-word correspondence.
- `Papers.arxiv_2609_20366.normParikhMultiplicity`,
  `Papers.arxiv_2609_20366.maxNormParikhMultiplicity`,
  `Papers.arxiv_2609_20366.one_le_maxNormParikhMultiplicity`,
  `Papers.arxiv_2609_20366.isLeast_avoidsWeakAbelianPower_succ_maxNormParikhMultiplicity`:
  maximum multiplicity of normalized Parikh vectors over nonempty factors starting at `j` and the
  least exponent `p ≥ 2` for which a nonempty finite word avoids weak abelian `p`-th powers.

## Source correspondence

Corresponds to Section 2 of `shortversion9.tex`:
- Standing conventions and standard unit basis vectors (Section 1–2):
  `stdBasis`, `toRealVec`, `IsStdBasisWalk`, `basisWalkPoints`, `infBasisWalkPoints`.
- Parikh vector (`List.abelianVector`), normalized Parikh vector, weak abelian `t`-th powers and
  avoidance: `normParikhVec`, `IsWeakAbelianPower`, `AvoidsWeakAbelianPower`,
  `InfAvoidsWeakAbelianPower`.
- Proposition 1 (equivalence of collinearity avoidance and weak abelian power avoidance):
  `avoidsCollinear_basisWalkPoints_iff`, `avoidsCollinear_infBasisWalkPoints_iff`,
  `infAvoidsWeakAbelianPower_iff_forall_avoids`.
- Remark 2 (least avoidance exponent via maximum normalized Parikh multiplicity):
  `normParikhMultiplicity`, `maxNormParikhMultiplicity`, `one_le_maxNormParikhMultiplicity`,
  `isLeast_avoidsWeakAbelianPower_succ_maxNormParikhMultiplicity`.
- Concrete witnesses: `avoidsWeakAbelianPower_two_zero_one`,
  `isWeakAbelianPower_two_zero_one_zero_one`, `not_avoidsWeakAbelianPower_two_zero_one_zero_one`,
  `avoidsWeakAbelianPower_three_zero_one_zero_one`.
-/

@[expose] public section

namespace Papers.arxiv_2609_20366

section LatticeWalks

/-- The `i`-th standard unit basis vector in `ℕ^k`. -/
def stdBasis (k : ℕ) (i : Fin k) : Fin k → ℕ := Pi.single i 1

lemma stdBasis_def (k : ℕ) (i : Fin k) : stdBasis k i = Pi.single i 1 := rfl

@[simp, grind =]
lemma stdBasis_apply (k : ℕ) (i j : Fin k) :
    stdBasis k i j = if j = i then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

lemma sum_stdBasis (k : ℕ) (i : Fin k) : ∑ j : Fin k, stdBasis k i j = 1 := by
  simp [stdBasis_apply]

/-- Embeds a lattice point in `ℕ^k` into `ℝ^k`. -/
def toRealVec {k : ℕ} (x : Fin k → ℕ) : Fin k → ℝ := fun i ↦ (x i : ℝ)

lemma toRealVec_def {k : ℕ} (x : Fin k → ℕ) : toRealVec x = fun i ↦ (x i : ℝ) := rfl

@[simp, grind =]
lemma toRealVec_apply {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : toRealVec x i = (x i : ℝ) := rfl

@[simp]
lemma toRealVec_zero {k : ℕ} : toRealVec (0 : Fin k → ℕ) = 0 := by
  ext i; simp

@[simp]
lemma toRealVec_add {k : ℕ} (x y : Fin k → ℕ) :
    toRealVec (x + y) = toRealVec x + toRealVec y := by
  ext i; simp

lemma toRealVec_injective {k : ℕ} : Function.Injective (@toRealVec k) := by
  intro x y hxy
  ext i
  exact Nat.cast_injective (congrFun hxy i)

@[simp]
lemma toRealVec_inj {k : ℕ} {x y : Fin k → ℕ} : toRealVec x = toRealVec y ↔ x = y :=
  toRealVec_injective.eq_iff

/-- An infinite walk `P : ℕ → (Fin k → ℕ)` starts at `0` and advances by one standard unit basis
vector at each step. -/
def IsStdBasisWalk (k : ℕ) (P : ℕ → (Fin k → ℕ)) : Prop :=
  P 0 = 0 ∧ ∀ n, ∃ i : Fin k, P (n + 1) = P n + stdBasis k i

lemma isStdBasisWalk_def (k : ℕ) (P : ℕ → (Fin k → ℕ)) :
    IsStdBasisWalk k P ↔ P 0 = 0 ∧ ∀ n, ∃ i : Fin k, P (n + 1) = P n + stdBasis k i :=
  Iff.rfl

/-- At time `n`, the coordinate sum of a standard-basis walk equals `n`. -/
lemma IsStdBasisWalk.sum_eq {k : ℕ} {P : ℕ → (Fin k → ℕ)}
    (hP : IsStdBasisWalk k P) (n : ℕ) : ∑ a : Fin k, P n a = n := by
  induction n with
  | zero => simp [hP.1]
  | succ n ih =>
    obtain ⟨i, hi⟩ := hP.2 n
    simp [hi, Finset.sum_add_distrib, ih]

/-- Every standard-basis walk visits pairwise distinct lattice points. -/
lemma IsStdBasisWalk.injective {k : ℕ} {P : ℕ → (Fin k → ℕ)}
    (hP : IsStdBasisWalk k P) : Function.Injective P := by
  intro m n hmn
  have hm := hP.sum_eq m
  have hn := hP.sum_eq n
  rw [hmn] at hm
  exact hm.symm.trans hn

/-- The real embedding of a standard-basis walk is injective. -/
lemma IsStdBasisWalk.injective_toRealVec {k : ℕ} {P : ℕ → (Fin k → ℕ)}
    (hP : IsStdBasisWalk k P) : Function.Injective (toRealVec ∘ P) :=
  toRealVec_injective.comp hP.injective

/-- The sequence of `w.length + 1` lattice points in `ℕ^k` traced by a finite word
`w : List (Fin k)`. -/
def basisWalkPoints {k : ℕ} (w : List (Fin k)) (i : Fin (w.length + 1)) : Fin k → ℕ :=
  fun a ↦ (w.take i).count a

lemma basisWalkPoints_def {k : ℕ} (w : List (Fin k)) (i : Fin (w.length + 1)) :
    basisWalkPoints w i = fun a ↦ (w.take i).count a := rfl

@[simp, grind =]
lemma basisWalkPoints_apply {k : ℕ} (w : List (Fin k)) (i : Fin (w.length + 1)) (a : Fin k) :
    basisWalkPoints w i a = (w.take i).count a := rfl

@[simp]
lemma basisWalkPoints_zero {k : ℕ} (w : List (Fin k)) : basisWalkPoints w 0 = 0 := by
  ext a; simp

/-- Step recurrence for `basisWalkPoints w` at index `j < w.length`. -/
lemma basisWalkPoints_succ {k : ℕ} (w : List (Fin k)) {j : ℕ} (hj : j < w.length) :
    basisWalkPoints w ⟨j + 1, Nat.succ_lt_succ hj⟩ =
      basisWalkPoints w ⟨j, Nat.lt_succ_of_lt hj⟩ + stdBasis k (w[j]) := by
  ext a
  simp only [basisWalkPoints_apply, Pi.add_apply, stdBasis_apply]
  rw [List.take_succ_eq_append_getElem hj, List.count_append, List.count_singleton]
  by_cases h : a = w[j]
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The coordinate sum of `basisWalkPoints w i` equals `i`. -/
lemma sum_basisWalkPoints {k : ℕ} (w : List (Fin k)) (i : Fin (w.length + 1)) :
    ∑ a : Fin k, basisWalkPoints w i a = i.1 := by
  have hsum : ∑ a : Fin k, (w.take i).count a = (w.take i).length := by
    simpa [Finsupp.sum_fintype] using (w.take i).sum_abelianVector_eq_length
  simp only [basisWalkPoints_apply, hsum, List.length_take]
  exact Nat.min_eq_left (Nat.lt_succ_iff.mp i.2)

/-- The finite walk `basisWalkPoints w` is injective. -/
lemma basisWalkPoints_injective {k : ℕ} (w : List (Fin k)) :
    Function.Injective (basisWalkPoints w) := by
  intro i j hij
  ext1
  have hi := sum_basisWalkPoints w i
  have hj := sum_basisWalkPoints w j
  rw [hij] at hi
  exact hi.symm.trans hj

/-- The real embedding of `basisWalkPoints w` is injective. -/
lemma toRealVec_basisWalkPoints_injective {k : ℕ} (w : List (Fin k)) :
    Function.Injective (fun i ↦ toRealVec (basisWalkPoints w i)) :=
  toRealVec_injective.comp (basisWalkPoints_injective w)

/-- The infinite sequence of lattice points in `ℕ^k` traced by a right-infinite word
`w : ℕ → Fin k`. -/
def infBasisWalkPoints {k : ℕ} (w : ℕ → Fin k) (n : ℕ) : Fin k → ℕ :=
  fun a ↦ (List.infPrefix w n).count a

lemma infBasisWalkPoints_def {k : ℕ} (w : ℕ → Fin k) (n : ℕ) :
    infBasisWalkPoints w n = fun a ↦ (List.infPrefix w n).count a := rfl

@[simp, grind =]
lemma infBasisWalkPoints_apply {k : ℕ} (w : ℕ → Fin k) (n : ℕ) (a : Fin k) :
    infBasisWalkPoints w n a = (List.infPrefix w n).count a := rfl

@[simp]
lemma infBasisWalkPoints_zero {k : ℕ} (w : ℕ → Fin k) : infBasisWalkPoints w 0 = 0 := by
  ext a; simp [List.infPrefix_zero]

/-- Step recurrence for `infBasisWalkPoints w`: each step adds `stdBasis k (w n)`. -/
lemma infBasisWalkPoints_succ {k : ℕ} (w : ℕ → Fin k) (n : ℕ) :
    infBasisWalkPoints w (n + 1) = infBasisWalkPoints w n + stdBasis k (w n) := by
  ext a
  simp only [infBasisWalkPoints_apply, Pi.add_apply, stdBasis_apply]
  rw [List.infPrefix_succ, List.count_append, List.count_singleton]
  by_cases h : a = w n
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The walk `infBasisWalkPoints w` is a standard-basis walk in `ℕ^k`. -/
lemma isStdBasisWalk_infBasisWalkPoints {k : ℕ} (w : ℕ → Fin k) :
    IsStdBasisWalk k (infBasisWalkPoints w) :=
  ⟨infBasisWalkPoints_zero w, fun n ↦ ⟨w n, infBasisWalkPoints_succ w n⟩⟩

/-- Every point of `basisWalkPoints (List.infPrefix w n)` agrees with `infBasisWalkPoints w`. -/
lemma basisWalkPoints_infPrefix {k : ℕ} (w : ℕ → Fin k) (n : ℕ)
    (i : Fin ((List.infPrefix w n).length + 1)) :
    basisWalkPoints (List.infPrefix w n) i = infBasisWalkPoints w i.1 := by
  ext a
  have hi : i.1 ≤ n := Nat.lt_succ_iff.mp (by simpa [List.length_infPrefix] using i.2)
  simp only [basisWalkPoints_apply, infBasisWalkPoints_apply, List.infPrefix_take,
    Nat.min_eq_left hi]

/-- The `n`-th point of `infBasisWalkPoints w` equals the endpoint of
`basisWalkPoints (List.infPrefix w n)`. -/
lemma infBasisWalkPoints_eq_basisWalkPoints {k : ℕ} (w : ℕ → Fin k) (n : ℕ) :
    infBasisWalkPoints w n =
      basisWalkPoints (List.infPrefix w n)
        ⟨n, by rw [List.length_infPrefix]; exact Nat.lt_succ_self n⟩ :=
  (basisWalkPoints_infPrefix w n
    ⟨n, by rw [List.length_infPrefix]; exact Nat.lt_succ_self n⟩).symm

end LatticeWalks

section CollinearityAvoidance

/-- A family `P : ι → E` avoids `m` collinear points if no `m`-element subset of its range is
collinear. -/
def AvoidsCollinearPointsOn {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (m : ℕ) (P : ι → E) : Prop :=
  ∀ S : Finset E, S.card = m → (S : Set E) ⊆ Set.range P → ¬ Collinear ℝ (S : Set E)

lemma avoidsCollinearPointsOn_def {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (m : ℕ) (P : ι → E) :
    AvoidsCollinearPointsOn m P ↔
      ∀ S : Finset E, S.card = m → (S : Set E) ⊆ Set.range P → ¬ Collinear ℝ (S : Set E) :=
  Iff.rfl

/-- An infinite sequence `P : ℕ → E` avoids `m` collinear points. -/
abbrev AvoidsCollinearPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : ℕ) (P : ℕ → E) : Prop :=
  AvoidsCollinearPointsOn m P

private lemma collinear_map_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {s : Set E} (hs : Collinear ℝ s) (T : E →ₗ[ℝ] F) :
    Collinear ℝ (T '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p₀, v, hv⟩ := hs
  refine ⟨T p₀, T v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by simp [vadd_eq_add]⟩

/-- `AvoidsCollinearPointsOn m P` in terms of `m`-tuples with pairwise distinct images under `P`. -/
lemma avoidsCollinearPointsOn_iff_forall_fin_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} {m : ℕ} {P : ι → E} :
    AvoidsCollinearPointsOn m P ↔
      ∀ f : Fin m → ι, Function.Injective (P ∘ f) → ¬ Collinear ℝ (Set.range (P ∘ f)) := by
  classical
  constructor
  · intro h f hf hcol
    have hcard : (Finset.univ.image (P ∘ f)).card = m := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    have hsub : ((Finset.univ.image (P ∘ f) : Finset E) : Set E) ⊆ Set.range P := by
      rintro x hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Function.comp_apply] at hx
      obtain ⟨j, rfl⟩ := hx
      exact ⟨f j, rfl⟩
    refine h (Finset.univ.image (P ∘ f)) hcard hsub ?_
    convert hcol using 1
    ext x
    simp
  · intro h S hcard hsub hcol
    have hcard_coe : Fintype.card S = m := by simpa using hcard
    let e : Fin m ≃ S := (Fintype.equivFinOfCardEq hcard_coe).symm
    have hex : ∀ j : Fin m, ∃ i : ι, P i = (e j : E) := fun j ↦ hsub (e j).2
    choose f hf using hex
    have hcomp : P ∘ f = fun j ↦ (e j : E) := funext hf
    have hinj : Function.Injective (P ∘ f) := by
      rw [hcomp]
      exact Subtype.coe_injective.comp e.injective
    have hrange : Set.range (P ∘ f) = (S : Set E) := by
      rw [hcomp]
      ext x
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨j, rfl⟩; exact (e j).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    exact h f hinj (hrange.symm ▸ hcol)

/-- When `P` is injective, `AvoidsCollinearPointsOn m P` quantifies over injective `f : Fin m → ι`.
-/
lemma avoidsCollinearPointsOn_iff_forall_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} {m : ℕ} {P : ι → E} (hP : Function.Injective P) :
    AvoidsCollinearPointsOn m P ↔
      ∀ f : Fin m → ι, Function.Injective f → ¬ Collinear ℝ (Set.range (P ∘ f)) := by
  rw [avoidsCollinearPointsOn_iff_forall_fin_injective]
  constructor
  · intro h f hf; exact h f (hP.comp hf)
  · intro h f hf; exact h f (Function.Injective.of_comp (f := P) hf)

/-- When `P` is injective and `ι` is linearly ordered, `AvoidsCollinearPointsOn m P` quantifies
over strictly increasing `f : Fin m → ι`. -/
lemma avoidsCollinearPointsOn_iff_forall_strictMono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [LinearOrder ι] {m : ℕ} {P : ι → E} (hP : Function.Injective P) :
    AvoidsCollinearPointsOn m P ↔
      ∀ f : Fin m → ι, StrictMono f → ¬ Collinear ℝ (Set.range (P ∘ f)) := by
  classical
  rw [avoidsCollinearPointsOn_iff_forall_injective hP]
  constructor
  · intro h f hf; exact h f hf.injective
  · intro h f hf
    let s : Finset ι := Finset.univ.image f
    have hs : s.card = m := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let g : Fin m → ι := s.orderEmbOfFin hs
    have hg : StrictMono g := (s.orderEmbOfFin hs).strictMono
    have hrange : Set.range g = Set.range f := by
      have hg_mem : Set.range g = (s : Set ι) := by
        simp [g]
      rw [hg_mem]
      simp [s]
    have hrangeP : Set.range (P ∘ g) = Set.range (P ∘ f) := by
      rw [Set.range_comp, Set.range_comp, hrange]
    intro hcol
    exact h g hg (hrangeP.symm ▸ hcol)

/-- For `2 ≤ m`, `AvoidsCollinearPointsOn m P` is equivalent to every affine line intersecting
`Set.range P` in a finite set of cardinality strictly less than `m`. -/
lemma avoidsCollinearPointsOn_iff_affineLine_ncard_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} {m : ℕ} (hm : 2 ≤ m) {P : ι → E} :
    AvoidsCollinearPointsOn m P ↔
      ∀ L : AffineSubspace ℝ E, L ≠ ⊥ → Module.finrank ℝ L.direction = 1 →
        ((L : Set E) ∩ Set.range P).Finite ∧ ((L : Set E) ∩ Set.range P).ncard < m := by
  classical
  constructor
  · intro h L hLne hLdim
    have hLcol : Collinear ℝ (L : Set E) := by
      have hfin : FiniteDimensional ℝ L.direction :=
        Module.finite_of_finrank_pos (by omega)
      have hsub : vectorSpan ℝ (L : Set E) ≤ L.direction := by
        rw [← direction_affineSpan ℝ]
        exact AffineSubspace.direction_le (affineSpan_le.mpr le_rfl)
      rw [collinear_iff_rank_le_one]
      have hrk : Module.rank ℝ L.direction = 1 := by
        rw [← Module.finrank_eq_rank, hLdim]; norm_num
      exact (Submodule.rank_mono hsub).trans hrk.le
    have hcard_lt : ∀ S : Finset E, (S : Set E) ⊆ (L : Set E) ∩ Set.range P → S.card < m := by
      intro S hSL
      by_contra hge
      have hm_le : m ≤ S.card := Nat.le_of_not_lt hge
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hm_le
      have hTsub : (T : Set E) ⊆ (L : Set E) ∩ Set.range P :=
        (Finset.coe_subset.mpr hTS).trans hSL
      exact h T hTcard (hTsub.trans Set.inter_subset_right)
        (hLcol.subset (hTsub.trans Set.inter_subset_left))
    have hfin : ((L : Set E) ∩ Set.range P).Finite := by
      by_contra hinf
      obtain ⟨S, hSL, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf m
      exact (hcard_lt S hSL).ne hScard
    refine ⟨hfin, ?_⟩
    have hlt := hcard_lt hfin.toFinset (by simp)
    rwa [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset] at hlt
  · intro h S hcard hsub hcol
    have h1 : 1 < S.card := by omega
    obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp h1
    let L : AffineSubspace ℝ E := line[ℝ, p, q]
    have hLne : L ≠ ⊥ :=
      (AffineSubspace.coe_eq_bot_iff L).not.mp
        (Set.Nonempty.ne_empty ⟨p, left_mem_affineSpan_pair ℝ p q⟩)
    have hLdim : Module.finrank ℝ L.direction = 1 := by
      have hv : q -ᵥ p ≠ 0 := vsub_ne_zero.mpr hpq.symm
      rw [direction_affineSpan ℝ, vectorSpan_pair_rev,
        finrank_span_singleton hv]
    obtain ⟨hfin, hlt⟩ := h L hLne hLdim
    have hSL : (S : Set E) ⊆ (L : Set E) ∩ Set.range P := by
      intro r hr
      refine ⟨?_, hsub hr⟩
      exact hcol.mem_affineSpan_of_mem_of_ne hpS hqS hr hpq
    have hncard_le : (S : Set E).ncard ≤ ((L : Set E) ∩ Set.range P).ncard :=
      Set.ncard_le_ncard hSL hfin
    rw [Set.ncard_coe_finset, hcard] at hncard_le
    omega

/-- Pullback of `AvoidsCollinearPointsOn` along a linear map `T` that is injective on `P`. -/
lemma AvoidsCollinearPointsOn.of_linearMap {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ} {P : ι → E} (T : E →ₗ[ℝ] F)
    (hTP : Function.Injective (T ∘ P)) (h : AvoidsCollinearPointsOn m (T ∘ P)) :
    AvoidsCollinearPointsOn m P := by
  classical
  intro S hcard hsub hcol
  have hinjOn : Set.InjOn T (S : Set E) := by
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := hsub hx
    obtain ⟨j, rfl⟩ := hsub hy
    have hij : i = j := hTP hxy
    rw [hij]
  have himg_card : (S.image T).card = m := by
    rw [Finset.card_image_of_injOn hinjOn, hcard]
  have himg_sub : ((S.image T : Finset F) : Set F) ⊆ Set.range (T ∘ P) := by
    simp only [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := hsub hx
    exact ⟨i, rfl⟩
  have himg_col : Collinear ℝ ((S.image T : Finset F) : Set F) := by
    simpa [Finset.coe_image] using collinear_map_linear hcol T
  exact h (S.image T) himg_card himg_sub himg_col

private lemma avoidsCollinearPointsOn_of_linearEquiv {E F ι : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {m : ℕ} {P : ι → E} (e : E ≃ₗ[ℝ] F)
    (h : AvoidsCollinearPointsOn m (e ∘ P)) : AvoidsCollinearPointsOn m P := by
  classical
  intro S hcard hsub hcol
  have himg_card : (S.image e).card = m := by
    rw [Finset.card_image_of_injective _ e.injective, hcard]
  have himg_sub : ((S.image e : Finset F) : Set F) ⊆ Set.range (e ∘ P) := by
    simp only [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := hsub hx
    exact ⟨i, rfl⟩
  have himg_col : Collinear ℝ ((S.image e : Finset F) : Set F) := by
    simpa [Finset.coe_image] using collinear_map_linear hcol (e : E →ₗ[ℝ] F)
  exact h (S.image e) himg_card himg_sub himg_col

/-- Invariance of `AvoidsCollinearPointsOn` under a `LinearEquiv`. -/
lemma avoidsCollinearPointsOn_linearEquiv_iff {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ} {P : ι → E} (e : E ≃ₗ[ℝ] F) :
    AvoidsCollinearPointsOn m (e ∘ P) ↔ AvoidsCollinearPointsOn m P := by
  refine ⟨avoidsCollinearPointsOn_of_linearEquiv e, fun h ↦ ?_⟩
  have hP : P = e.symm ∘ (e ∘ P) := by ext i; simp
  rw [hP] at h
  exact avoidsCollinearPointsOn_of_linearEquiv e.symm h

/-- Bridge between `Fin k → ℝ` and `EuclideanSpace ℝ (Fin k)` via `WithLp.linearEquiv`. -/
lemma avoidsCollinearPointsOn_toLp_iff {k : ℕ} {ι : Type*} {m : ℕ} {P : ι → (Fin k → ℝ)} :
    AvoidsCollinearPointsOn m (fun i ↦ WithLp.toLp 2 (P i)) ↔ AvoidsCollinearPointsOn m P :=
  avoidsCollinearPointsOn_linearEquiv_iff (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm

/-- Bridge between `EuclideanSpace ℝ (Fin k)` and `Fin k → ℝ` via `WithLp.linearEquiv`. -/
lemma avoidsCollinearPointsOn_ofLp_iff {k : ℕ} {ι : Type*} {m : ℕ}
    {P : ι → EuclideanSpace ℝ (Fin k)} :
    AvoidsCollinearPointsOn m (fun i ↦ WithLp.ofLp (P i)) ↔ AvoidsCollinearPointsOn m P :=
  avoidsCollinearPointsOn_linearEquiv_iff (WithLp.linearEquiv 2 ℝ (Fin k → ℝ))

end CollinearityAvoidance

section WeakAbelianPowers

/-- The normalized Parikh vector `ψ(w) / |w|` in `ℚ^α` (taking the value `0` on the empty word),
built from `List.abelianVector w`. -/
def normParikhVec {α : Type*} [DecidableEq α] (w : List α) (a : α) : ℚ :=
  (w.abelianVector a : ℚ) / (w.length : ℚ)

lemma normParikhVec_def {α : Type*} [DecidableEq α] (w : List α) :
    normParikhVec w = fun a ↦ (w.abelianVector a : ℚ) / (w.length : ℚ) := rfl

@[simp, grind =]
lemma normParikhVec_apply {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    normParikhVec w a = (w.count a : ℚ) / (w.length : ℚ) := by
  simp [normParikhVec]

/-- A finite word `w` is a weak abelian `t`-th power if it factors into `t` nonempty blocks having
the same normalized Parikh vector. -/
def IsWeakAbelianPower {α : Type*} [DecidableEq α] (t : ℕ) (w : List α) : Prop :=
  ∃ xs : Fin t → List α,
    (∀ i, xs i ≠ []) ∧ w = (List.ofFn xs).flatten ∧
      ∀ i j, normParikhVec (xs i) = normParikhVec (xs j)

@[simp, grind =]
lemma isWeakAbelianPower_iff {α : Type*} [DecidableEq α] {t : ℕ} {w : List α} :
    IsWeakAbelianPower t w ↔
      ∃ xs : Fin t → List α,
        (∀ i, xs i ≠ []) ∧ w = (List.ofFn xs).flatten ∧
          ∀ i j, normParikhVec (xs i) = normParikhVec (xs j) :=
  Iff.rfl

/-- A finite word `w` avoids weak abelian `t`-th powers if no nonempty factor (infix) of `w` is a
weak abelian `t`-th power. -/
def AvoidsWeakAbelianPower {α : Type*} [DecidableEq α] (t : ℕ) (w : List α) : Prop :=
  ∀ u : List α, u ≠ [] → u <:+: w → ¬ IsWeakAbelianPower t u

@[simp, grind =]
lemma avoidsWeakAbelianPower_iff {α : Type*} [DecidableEq α] {t : ℕ} {w : List α} :
    AvoidsWeakAbelianPower t w ↔
      ∀ u : List α, u ≠ [] → u <:+: w → ¬ IsWeakAbelianPower t u :=
  Iff.rfl

/-- A right-infinite word `w : ℕ → α` avoids weak abelian `t`-th powers if no nonempty finite
factor of `w` is a weak abelian `t`-th power. -/
def InfAvoidsWeakAbelianPower {α : Type*} [DecidableEq α] (t : ℕ) (w : ℕ → α) : Prop :=
  ∀ u : List α, u ≠ [] → List.IsFactorOfInf u w → ¬ IsWeakAbelianPower t u

@[simp, grind =]
lemma infAvoidsWeakAbelianPower_iff {α : Type*} [DecidableEq α] {t : ℕ} {w : ℕ → α} :
    InfAvoidsWeakAbelianPower t w ↔
      ∀ u : List α, u ≠ [] → List.IsFactorOfInf u w → ¬ IsWeakAbelianPower t u :=
  Iff.rfl

/-- A right-infinite word avoids weak abelian `t`-th powers if and only if every finite prefix
avoids weak abelian `t`-th powers. -/
theorem infAvoidsWeakAbelianPower_iff_forall_avoids {α : Type*} [DecidableEq α]
    {t : ℕ} {w : ℕ → α} :
    InfAvoidsWeakAbelianPower t w ↔ ∀ n, AvoidsWeakAbelianPower t (List.infPrefix w n) := by
  simp only [infAvoidsWeakAbelianPower_iff, avoidsWeakAbelianPower_iff,
    List.isFactorOfInf_iff_exists_infix_infPrefix]
  exact ⟨fun h n u hu hux ↦ h u hu ⟨n, hux⟩, fun h u hu ⟨n, hn⟩ ↦ h n u hu hn⟩

private lemma basisWalkPoints_sub_eq_count {k : ℕ} (w : List (Fin k))
    {i j : Fin (w.length + 1)} (hij : i ≤ j) (a : Fin k) :
    toRealVec (basisWalkPoints w j) a - toRealVec (basisWalkPoints w i) a =
      (((w.drop i.1).take (j.1 - i.1)).count a : ℝ) := by
  have hij' : i.1 ≤ j.1 := hij
  have htake : w.take j.1 = w.take i.1 ++ (w.drop i.1).take (j.1 - i.1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hij', List.take_add]
  simp only [toRealVec_apply, basisWalkPoints_apply]
  rw [htake, List.count_append, Nat.cast_add]
  ring

private lemma take_ofFn {α : Type*} {t : ℕ} (xs : Fin t → α) {m : ℕ} (hm : m ≤ t) :
    (List.ofFn xs).take m = List.ofFn (fun i : Fin m ↦ xs (Fin.castLE hm i)) := by
  refine List.ext_getElem (by simp [hm]) fun r hr1 hr2 ↦ ?_
  simp only [List.getElem_take, List.getElem_ofFn, Fin.castLE]

private lemma flatten_ofFn_drop_take {α : Type*} (w : List α) :
    ∀ {t : ℕ} (a : Fin (t + 1) → ℕ),
      (∀ i : Fin t, a i.castSucc ≤ a i.succ) →
      (List.ofFn fun m : Fin t ↦ (w.drop (a m.castSucc)).take (a m.succ - a m.castSucc)).flatten =
        (w.drop (a 0)).take (a (Fin.last t) - a 0)
  | 0, a, _ => by simp [Fin.last]
  | t + 1, a, ha => by
    have ha_le : ∀ r s : Fin (t + 2), r ≤ s → a r ≤ a s := by
      intro r s hrs
      have hmon : Monotone a := Fin.monotone_iff_le_succ.mpr ha
      exact hmon hrs
    rw [List.ofFn_succ_last, List.flatten_append, List.flatten_singleton]
    have ih := flatten_ofFn_drop_take w (fun i : Fin (t + 1) ↦ a i.castSucc) (fun i ↦ ha i.castSucc)
    have h0 : Fin.castSucc (0 : Fin (t + 1)) = 0 := rfl
    rw [h0] at ih
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih]
    have h0le : a 0 ≤ a (Fin.last t).castSucc := ha_le 0 (Fin.last t).castSucc (Fin.zero_le _)
    have hleLast : a (Fin.last t).castSucc ≤ a (Fin.last (t + 1)) := ha (Fin.last t)
    have hadd : a (Fin.last (t + 1)) - a 0 =
        (a (Fin.last t).castSucc - a 0) + (a (Fin.last (t + 1)) - a (Fin.last t).castSucc) := by
      omega
    have hdrop : (w.drop (a 0)).drop (a (Fin.last t).castSucc - a 0) =
        w.drop (a (Fin.last t).castSucc) := by
      rw [List.drop_drop, Nat.add_sub_of_le h0le]
    have hlast : (Fin.last t).succ = Fin.last (t + 1) := rfl
    rw [hadd, List.take_add, hdrop, hlast]

private lemma filter_lt_succ {t m : ℕ} (hm : m < t) :
    Finset.univ.filter (fun j : Fin t ↦ j.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin t ↦ j.1 < m)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma sum_flatten_take_ofFn {α : Type*} (f : List α → ℕ)
    (hf0 : f [] = 0) (hfapp : ∀ l₁ l₂, f (l₁ ++ l₂) = f l₁ + f l₂)
    {t : ℕ} (xs : Fin t → List α) {m : ℕ} (hm : m ≤ t) :
    f ((List.ofFn xs).take m).flatten =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < m), f (xs j) := by
  induction m with
  | zero => simp [hf0]
  | succ m ih =>
    have hm' : m ≤ t := Nat.le_of_lt hm
    have hsplit : ((List.ofFn xs).take (m + 1)) = (List.ofFn xs).take m ++ [xs ⟨m, hm⟩] := by
      rw [take_ofFn xs hm, take_ofFn xs hm', List.ofFn_succ_last]
      rfl
    have hnotmem : ⟨m, hm⟩ ∉ Finset.univ.filter (fun j : Fin t ↦ j.1 < m) := by simp
    rw [hsplit, List.flatten_append, List.flatten_singleton, hfapp, ih hm',
      filter_lt_succ hm, Finset.sum_insert hnotmem, add_comm]

private lemma length_flatten_take_ofFn_lt {α : Type*} {t : ℕ} (xs : Fin t → List α)
    {m : ℕ} (hm : m ≤ t) :
    ((List.ofFn xs).take m).flatten.length =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < m), (xs j).length :=
  sum_flatten_take_ofFn List.length rfl (fun _ _ ↦ List.length_append) xs hm

private lemma count_flatten_take_ofFn {α : Type*} [DecidableEq α] {t : ℕ} (xs : Fin t → List α)
    {m : ℕ} (hm : m ≤ t) (a : α) :
    ((List.ofFn xs).take m).flatten.count a =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < m), (xs j).count a :=
  sum_flatten_take_ofFn (List.count a) rfl (fun _ _ ↦ List.count_append) xs hm

private lemma avoidsCollinear_basisWalkPoints_of_avoidsWeakAbelianPower {k t : ℕ} (ht : 1 ≤ t)
    {w : List (Fin k)} (hpow : AvoidsWeakAbelianPower t w) :
    AvoidsCollinearPointsOn (t + 1) (fun i ↦ toRealVec (basisWalkPoints w i)) := by
  rw [avoidsCollinearPointsOn_iff_forall_strictMono (toRealVec_basisWalkPoints_injective w)]
  intro idx hidx hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  have hex : ∀ m : Fin (t + 1), ∃ r : ℝ,
      toRealVec (basisWalkPoints w (idx m)) = r • v +ᵥ p₀ := fun m ↦ hv _ ⟨m, rfl⟩
  choose r hr using hex
  let xs : Fin t → List (Fin k) := fun m ↦
    (w.drop (idx m.castSucc).1).take ((idx m.succ).1 - (idx m.castSucc).1)
  let u : List (Fin k) := (w.drop (idx 0).1).take ((idx (Fin.last t)).1 - (idx 0).1)
  have hidx_le : ∀ m : Fin t, (idx m.castSucc).1 ≤ (idx m.succ).1 := fun m ↦
    Nat.le_of_lt (hidx (@Fin.castSucc_lt_succ _ m))
  have hidx_lt : ∀ m : Fin t, (idx m.castSucc).1 < (idx m.succ).1 := fun m ↦
    hidx (@Fin.castSucc_lt_succ _ m)
  have hidx_last_le : (idx (Fin.last t)).1 ≤ w.length :=
    Nat.lt_succ_iff.mp (idx (Fin.last t)).2
  have hu_flat : u = (List.ofFn xs).flatten :=
    (flatten_ofFn_drop_take w (fun m ↦ (idx m).1) hidx_le).symm
  have hxs_ne : ∀ m : Fin t, xs m ≠ [] := by
    intro m
    rw [← List.length_pos_iff_ne_nil]
    dsimp [xs]
    rw [List.length_take, List.length_drop]
    have hm1 : (idx m.castSucc).1 < (idx m.succ).1 := hidx_lt m
    have hm2 : (idx m.succ).1 ≤ w.length := Nat.lt_succ_iff.mp (idx m.succ).2
    omega
  have hu_ne : u ≠ [] := by
    rw [← List.length_pos_iff_ne_nil]
    dsimp [u]
    rw [List.length_take, List.length_drop]
    have h0lt : (idx 0).1 < (idx (Fin.last t)).1 :=
      hidx (show (0 : Fin (t + 1)) < Fin.last t from by
        rw [Fin.lt_def]; simp; omega)
    omega
  have hu_inf : u <:+: w := by
    refine ⟨w.take (idx 0).1, w.drop (idx (Fin.last t)).1, ?_⟩
    have h0le : (idx 0).1 ≤ (idx (Fin.last t)).1 :=
      (hidx.monotone (Fin.zero_le _))
    have hsplit : w.take (idx 0).1 ++ u = w.take (idx (Fin.last t)).1 := by
      dsimp [u]
      conv_rhs => rw [← Nat.add_sub_of_le h0le, List.take_add]
    rw [hsplit, List.take_append_drop]
  have hxs_eq : ∀ m₁ m₂ : Fin t, normParikhVec (xs m₁) = normParikhVec (xs m₂) := by
    have hdisp : ∀ m : Fin t, ∀ a : Fin k,
        ((xs m).count a : ℝ) = (r m.succ - r m.castSucc) * v a := by
      intro m a
      have hsub := basisWalkPoints_sub_eq_count w (hidx.monotone (Fin.castSucc_le_succ m)) a
      rw [hr m.succ, hr m.castSucc] at hsub
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsub
      dsimp [xs]
      linarith
    let c : ℝ := ∑ a : Fin k, v a
    have hsum_m : ∀ m : Fin t, ((xs m).length : ℝ) = (r m.succ - r m.castSucc) * c := by
      intro m
      calc
        ((xs m).length : ℝ) = ((∑ a : Fin k, (xs m).count a : ℕ) : ℝ) := by
          have hsum : ∑ a : Fin k, (xs m).count a = (xs m).length := by
            simpa [Finsupp.sum_fintype] using (xs m).sum_abelianVector_eq_length
          rw [hsum]
        _ = ∑ a : Fin k, ((xs m).count a : ℝ) := by rw [Nat.cast_sum]
        _ = ∑ a : Fin k, (r m.succ - r m.castSucc) * v a :=
          Finset.sum_congr rfl fun a _ ↦ hdisp m a
        _ = (r m.succ - r m.castSucc) * c := by rw [← Finset.mul_sum]
    let m0 : Fin t := ⟨0, ht⟩
    have hlen_pos : (0 : ℝ) < ((xs m0).length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_of_ne_nil (hxs_ne m0))
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hm0 := hsum_m m0
      rw [hc0, mul_zero] at hm0
      linarith
    have hratio : ∀ m : Fin t, ∀ a : Fin k,
        ((xs m).count a : ℝ) / ((xs m).length : ℝ) = v a / c := by
      intro m a
      have hm_len_pos : ((xs m).length : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (hxs_ne m)).ne'
      have hrm : r m.succ - r m.castSucc = ((xs m).length : ℝ) / c :=
        eq_div_of_mul_eq hc_ne (hsum_m m).symm
      rw [hdisp m a, hrm]
      field_simp [hm_len_pos, hc_ne]
    intro m₁ m₂
    ext a
    apply Rat.cast_injective (α := ℝ)
    simp only [normParikhVec_apply, Rat.cast_div, Rat.cast_natCast]
    exact (hratio m₁ a).trans (hratio m₂ a).symm
  exact hpow u hu_ne hu_inf ⟨xs, hxs_ne, hu_flat, hxs_eq⟩

private lemma avoidsWeakAbelianPower_of_avoidsCollinear_basisWalkPoints {k t : ℕ} (ht : 1 ≤ t)
    {w : List (Fin k)}
    (hcol : AvoidsCollinearPointsOn (t + 1) (fun i ↦ toRealVec (basisWalkPoints w i))) :
    AvoidsWeakAbelianPower t w := by
  rw [avoidsCollinearPointsOn_iff_forall_strictMono (toRealVec_basisWalkPoints_injective w)] at hcol
  intro u _ ⟨l, r, hlr⟩ ⟨xs, hxs_ne, hxs_flat, hxs_eq⟩
  have hu_len : u.length =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < t), (xs j).length := by
    have htake_t : (List.ofFn xs).take t = List.ofFn xs := by simp [List.length_ofFn]
    rw [hxs_flat, ← htake_t, length_flatten_take_ofFn_lt xs le_rfl]
  have hlen_w : l.length + u.length ≤ w.length := by rw [← hlr]; simp
  let pos : Fin (t + 1) → ℕ := fun m ↦
    l.length + ((List.ofFn xs).take m.1).flatten.length
  have hpos_le : ∀ m : Fin (t + 1), pos m ≤ w.length := by
    intro m
    have h1 : ((List.ofFn xs).take m.1).flatten.length ≤ u.length := by
      have hm_le : m.1 ≤ t := Nat.lt_succ_iff.mp m.2
      rw [length_flatten_take_ofFn_lt xs hm_le, hu_len]
      refine Finset.sum_le_sum_of_subset ?_
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    dsimp [pos]
    omega
  let idx : Fin (t + 1) → Fin (w.length + 1) := fun m ↦
    ⟨pos m, Nat.lt_succ_of_le (hpos_le m)⟩
  have hidx_mono : StrictMono idx := by
    refine Fin.strictMono_iff_lt_succ.mpr fun m ↦ ?_
    change pos m.castSucc < pos m.succ
    dsimp [pos]
    have hm_le : m.1 ≤ t := Nat.le_of_lt m.2
    have hm1_le : m.1 + 1 ≤ t := m.2
    have hnotmem : m ∉ Finset.univ.filter (fun j : Fin t ↦ j.1 < m.1) := by simp
    rw [length_flatten_take_ofFn_lt xs hm_le, length_flatten_take_ofFn_lt xs hm1_le,
      filter_lt_succ m.2, Finset.sum_insert hnotmem]
    have hne : 0 < (xs m).length := List.length_pos_of_ne_nil (hxs_ne m)
    omega
  refine hcol idx hidx_mono ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  let j0 : Fin t := ⟨0, ht⟩
  let v : Fin k → ℝ := fun a ↦ (normParikhVec (xs j0) a : ℝ)
  refine ⟨toRealVec (basisWalkPoints w (idx 0)), v, ?_⟩
  rintro _ ⟨m, rfl⟩
  refine ⟨(((List.ofFn xs).take m.1).flatten.length : ℝ), ?_⟩
  ext a
  simp only [Function.comp_apply, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hm_le : m.1 ≤ t := Nat.lt_succ_iff.mp m.2
  have htake_m : w.take (pos m) = l ++ ((List.ofFn xs).take m.1).flatten := by
    have hpref : ((List.ofFn xs).take m.1).flatten <+: u := by
      rw [hxs_flat]
      have hsub : ((List.ofFn xs).take m.1) <+: List.ofFn xs := List.take_prefix _ _
      rcases hsub with ⟨tail, htail⟩
      refine ⟨tail.flatten, ?_⟩
      rw [← List.flatten_append, htail]
    rcases hpref with ⟨rest, hrest⟩
    have htake_u : w.take (l.length + ((List.ofFn xs).take m.1).flatten.length) =
        l ++ ((List.ofFn xs).take m.1).flatten := by
      rw [← hlr, List.append_assoc, ← hrest, List.append_assoc]
      simpa [List.length_append] using
        (List.take_left' (l₁ := l ++ ((List.ofFn xs).take m.1).flatten)
          (l₂ := rest ++ r) (i := l.length + ((List.ofFn xs).take m.1).flatten.length)
          (by simp))
    exact htake_u
  have h0_take : w.take (pos 0) = l := by
    simp [pos, ← hlr]
  have hdiff : toRealVec (basisWalkPoints w (idx m)) a -
      toRealVec (basisWalkPoints w (idx 0)) a =
      (((List.ofFn xs).take m.1).flatten.count a : ℝ) := by
    simp only [toRealVec_apply, basisWalkPoints_apply, idx]
    rw [htake_m, h0_take, List.count_append, Nat.cast_add]
    ring
  have hcount_sum : (((List.ofFn xs).take m.1).flatten.count a : ℝ) =
      (((List.ofFn xs).take m.1).flatten.length : ℝ) * v a := by
    rw [count_flatten_take_ofFn xs hm_le a, length_flatten_take_ofFn_lt xs hm_le,
      Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : normParikhVec (xs j) a = normParikhVec (xs j0) a :=
      congrFun (hxs_eq j j0) a
    have hj_ne : ((xs j).length : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (hxs_ne j)).ne'
    have hj_q : ((xs j).count a : ℚ) / ((xs j).length : ℚ) = normParikhVec (xs j0) a := by
      simpa [normParikhVec_apply] using hj_eq
    have hj_r : ((xs j).count a : ℝ) / ((xs j).length : ℝ) = v a := by
      have := congrArg (fun q : ℚ ↦ (q : ℝ)) hj_q
      simpa [v] using this
    exact ((div_eq_iff hj_ne).mp hj_r).trans (mul_comm _ _)
  linarith

/-- A finite walk `basisWalkPoints w` avoids `t + 1` collinear points (`1 ≤ t`) if and only if
`w` avoids weak abelian `t`-th powers. -/
theorem avoidsCollinear_basisWalkPoints_iff {k t : ℕ} (ht : 1 ≤ t) (w : List (Fin k)) :
    AvoidsCollinearPointsOn (t + 1) (fun i ↦ toRealVec (basisWalkPoints w i)) ↔
      AvoidsWeakAbelianPower t w :=
  ⟨avoidsWeakAbelianPower_of_avoidsCollinear_basisWalkPoints ht,
    avoidsCollinear_basisWalkPoints_of_avoidsWeakAbelianPower ht⟩

/-- Euclidean-space version of `avoidsCollinear_basisWalkPoints_iff`. -/
theorem avoidsCollinear_euclidean_basisWalkPoints_iff {k t : ℕ} (ht : 1 ≤ t)
    (w : List (Fin k)) :
    AvoidsCollinearPointsOn (t + 1)
        (fun i ↦ WithLp.toLp 2 (toRealVec (basisWalkPoints w i))) ↔
      AvoidsWeakAbelianPower t w :=
  avoidsCollinearPointsOn_toLp_iff.trans (avoidsCollinear_basisWalkPoints_iff ht w)

/-- An infinite walk `infBasisWalkPoints w` avoids `t + 1` collinear points (`1 ≤ t`) if and only
if the infinite word `w` avoids weak abelian `t`-th powers. -/
theorem avoidsCollinear_infBasisWalkPoints_iff {k t : ℕ} (ht : 1 ≤ t) (w : ℕ → Fin k) :
    AvoidsCollinearPoints (t + 1) (toRealVec ∘ infBasisWalkPoints w) ↔
      InfAvoidsWeakAbelianPower t w := by
  rw [infAvoidsWeakAbelianPower_iff_forall_avoids]
  constructor
  · intro h n
    rw [← avoidsCollinear_basisWalkPoints_iff ht (List.infPrefix w n)]
    intro S hcard hsub hcol
    have hsub' : (S : Set (Fin k → ℝ)) ⊆ Set.range (toRealVec ∘ infBasisWalkPoints w) := by
      intro x hx
      obtain ⟨i, rfl⟩ := hsub hx
      refine ⟨i.1, ?_⟩
      simp [basisWalkPoints_infPrefix]
    exact h S hcard hsub' hcol
  · intro h
    dsimp only [AvoidsCollinearPoints]
    rw [avoidsCollinearPointsOn_iff_forall_fin_injective]
    intro f hf hcol
    let n : ℕ := Finset.univ.sup f
    have hfn : ∀ m : Fin (t + 1), f m ≤ n := fun m ↦ Finset.le_sup (Finset.mem_univ m)
    let g : Fin (t + 1) → Fin ((List.infPrefix w n).length + 1) := fun m ↦
      ⟨f m, Nat.lt_succ_of_le (by rw [List.length_infPrefix]; exact hfn m)⟩
    have hwalk := (avoidsCollinear_basisWalkPoints_iff ht (List.infPrefix w n)).mpr (h n)
    rw [avoidsCollinearPointsOn_iff_forall_fin_injective] at hwalk
    have hcomp : (fun i ↦ toRealVec (basisWalkPoints (List.infPrefix w n) i)) ∘ g =
        (toRealVec ∘ infBasisWalkPoints w) ∘ f := by
      ext m a
      simp [g, basisWalkPoints_infPrefix]
    have hginj : Function.Injective
        ((fun i ↦ toRealVec (basisWalkPoints (List.infPrefix w n) i)) ∘ g) := by
      rw [hcomp]
      exact hf
    exact hwalk g hginj (hcomp.symm ▸ hcol)

/-- Euclidean-space version of `avoidsCollinear_infBasisWalkPoints_iff`. -/
theorem avoidsCollinear_euclidean_infBasisWalkPoints_iff {k t : ℕ} (ht : 1 ≤ t) (w : ℕ → Fin k) :
    AvoidsCollinearPoints (t + 1)
        (fun n ↦ WithLp.toLp 2 (toRealVec (infBasisWalkPoints w n))) ↔
      InfAvoidsWeakAbelianPower t w :=
  avoidsCollinearPointsOn_toLp_iff.trans (avoidsCollinear_infBasisWalkPoints_iff ht w)

end WeakAbelianPowers

section MinimalExponent

/-- Number of endpoints `ℓ ∈ (j, w.length]` such that the factor `w[j..ℓ)` has normalized Parikh
vector `v`. -/
noncomputable def normParikhMultiplicity {α : Type*} [DecidableEq α]
    (w : List α) (j : ℕ) (v : α → ℚ) : ℕ :=
  {ℓ : ℕ | j < ℓ ∧ ℓ ≤ w.length ∧ normParikhVec ((w.drop j).take (ℓ - j)) = v}.ncard

lemma normParikhMultiplicity_def {α : Type*} [DecidableEq α]
    (w : List α) (j : ℕ) (v : α → ℚ) :
    normParikhMultiplicity w j v =
      {ℓ : ℕ | j < ℓ ∧ ℓ ≤ w.length ∧ normParikhVec ((w.drop j).take (ℓ - j)) = v}.ncard :=
  rfl

/-- Maximum multiplicity of a normalized Parikh vector over nonempty prefixes of `w.drop j`, taken
over all starting indices `0 ≤ j < w.length`. -/
noncomputable def maxNormParikhMultiplicity {α : Type*} [DecidableEq α] (w : List α) : ℕ :=
  (Finset.range w.length).sup fun j ↦
    (Finset.Ioc j w.length).sup fun ℓ₀ ↦
      normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ₀ - j)))

lemma maxNormParikhMultiplicity_def {α : Type*} [DecidableEq α] (w : List α) :
    maxNormParikhMultiplicity w =
      (Finset.range w.length).sup fun j ↦
        (Finset.Ioc j w.length).sup fun ℓ₀ ↦
          normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ₀ - j))) :=
  rfl

private lemma normParikhMultiplicity_set_finite {α : Type*} [DecidableEq α]
    (w : List α) (j : ℕ) (v : α → ℚ) :
    {ℓ : ℕ | j < ℓ ∧ ℓ ≤ w.length ∧ normParikhVec ((w.drop j).take (ℓ - j)) = v}.Finite :=
  (Finset.Ioc j w.length).finite_toSet.subset fun _ h ↦ Finset.mem_Ioc.mpr ⟨h.1, h.2.1⟩

/-- Every multiplicity `normParikhMultiplicity w j v` for `j < w.length` is at most
`maxNormParikhMultiplicity w`. -/
lemma normParikhMultiplicity_le_maxNormParikhMultiplicity {α : Type*} [DecidableEq α]
    (w : List α) {j : ℕ} (hj : j < w.length) (v : α → ℚ) :
    normParikhMultiplicity w j v ≤ maxNormParikhMultiplicity w := by
  by_cases h0 : normParikhMultiplicity w j v = 0
  · simp [h0]
  have hne :
      {ℓ : ℕ | j < ℓ ∧ ℓ ≤ w.length ∧ normParikhVec ((w.drop j).take (ℓ - j)) = v}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero h0
  obtain ⟨ℓ₀, hℓ₀1, hℓ₀2, hℓ₀eq⟩ := hne
  have hℓ₀_mem : ℓ₀ ∈ Finset.Ioc j w.length := Finset.mem_Ioc.mpr ⟨hℓ₀1, hℓ₀2⟩
  have hj_mem : j ∈ Finset.range w.length := Finset.mem_range.mpr hj
  calc
    normParikhMultiplicity w j v
      = normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ₀ - j))) := by rw [hℓ₀eq]
    _ ≤ (Finset.Ioc j w.length).sup fun ℓ ↦
          normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ - j))) :=
        Finset.le_sup (f := fun ℓ ↦
          normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ - j)))) hℓ₀_mem
    _ ≤ maxNormParikhMultiplicity w := Finset.le_sup (f := fun j ↦
        (Finset.Ioc j w.length).sup fun ℓ ↦
          normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ - j)))) hj_mem

/-- For a nonempty word `w`, `maxNormParikhMultiplicity w` is attained at some starting index
`j < w.length` and normalized Parikh vector `v`. -/
lemma exists_normParikhMultiplicity_eq_maxNormParikhMultiplicity {α : Type*} [DecidableEq α]
    {w : List α} (hw : w ≠ []) :
    ∃ j < w.length, ∃ v : α → ℚ, normParikhMultiplicity w j v = maxNormParikhMultiplicity w := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hne_j : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hlen⟩
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup (Finset.range w.length) hne_j
    (fun j ↦ (Finset.Ioc j w.length).sup fun ℓ₀ ↦
      normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ₀ - j))))
  have hj : j < w.length := Finset.mem_range.mp hj_mem
  have hne_l : (Finset.Ioc j w.length).Nonempty :=
    ⟨j + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self j, hj⟩⟩
  obtain ⟨ℓ₀, _, hℓ₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc j w.length) hne_l
    (fun ℓ₀ ↦ normParikhMultiplicity w j (normParikhVec ((w.drop j).take (ℓ₀ - j))))
  refine ⟨j, hj, normParikhVec ((w.drop j).take (ℓ₀ - j)), ?_⟩
  rw [maxNormParikhMultiplicity, hj_eq, hℓ₀_eq]

/-- For a nonempty word `w`, `1 ≤ maxNormParikhMultiplicity w`. -/
theorem one_le_maxNormParikhMultiplicity {α : Type*} [DecidableEq α]
    {w : List α} (hw : w ≠ []) : 1 ≤ maxNormParikhMultiplicity w := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  let v : α → ℚ := normParikhVec ((w.drop 0).take 1)
  have h1 : 1 ∈ {ℓ : ℕ | 0 < ℓ ∧ ℓ ≤ w.length ∧ normParikhVec ((w.drop 0).take (ℓ - 0)) = v} :=
    ⟨Nat.one_pos, hlen, rfl⟩
  have hpos : 0 < normParikhMultiplicity w 0 v :=
    (Set.ncard_pos (normParikhMultiplicity_set_finite w 0 v)).mpr ⟨1, h1⟩
  exact hpos.trans_le (normParikhMultiplicity_le_maxNormParikhMultiplicity w hlen v)

private lemma normParikhVec_tail_of_prefix {α : Type*} [DecidableEq α]
    {p r : List α} (hp : p ≠ []) (hr : r ≠ []) {v : α → ℚ}
    (h1 : normParikhVec p = v) (h2 : normParikhVec (p ++ r) = v) :
    normParikhVec r = v := by
  ext a
  have hp_len : (p.length : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hp).ne'
  have hr_len : (r.length : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hr).ne'
  have hp_eq : (p.count a : ℚ) = (p.length : ℚ) * v a := by
    have h1a := congrFun h1 a
    simp only [normParikhVec_apply] at h1a
    exact ((div_eq_iff hp_len).mp h1a).trans (mul_comm _ _)
  have hpr_len : ((p ++ r).length : ℚ) ≠ 0 := by
    rw [List.length_append, Nat.cast_add]
    have hp_pos : (0 : ℚ) < (p.length : ℚ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hp)
    have hr_pos : (0 : ℚ) < (r.length : ℚ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hr)
    linarith
  have hpr_eq : ((p ++ r).count a : ℚ) = ((p ++ r).length : ℚ) * v a := by
    have h2a := congrFun h2 a
    simp only [normParikhVec_apply] at h2a
    exact ((div_eq_iff hpr_len).mp h2a).trans (mul_comm _ _)
  rw [List.count_append, List.length_append, Nat.cast_add, Nat.cast_add] at hpr_eq
  have hr_eq : (r.count a : ℚ) = (r.length : ℚ) * v a := by linarith
  simp only [normParikhVec_apply]
  exact (div_eq_iff hr_len).mpr (hr_eq.trans (mul_comm _ _))

private lemma normParikhVec_take_ofFn_flatten {α : Type*} [DecidableEq α] {t : ℕ}
    (xs : Fin t → List α) (hxs_ne : ∀ i, xs i ≠ [])
    {v : α → ℚ} (hxs_eq : ∀ i, normParikhVec (xs i) = v)
    {m : ℕ} (hm0 : 0 < m) (hm : m ≤ t) :
    normParikhVec ((List.ofFn xs).take m).flatten = v := by
  ext a
  have hlen_pos : 0 < ((List.ofFn xs).take m).flatten.length := by
    rw [length_flatten_take_ofFn_lt xs hm]
    refine Finset.sum_pos (fun j _ ↦ List.length_pos_of_ne_nil (hxs_ne j)) ?_
    exact ⟨⟨0, hm0.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hlen_ne : (((List.ofFn xs).take m).flatten.length : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hlen_pos.ne'
  have hcount : (((List.ofFn xs).take m).flatten.count a : ℚ) =
      (((List.ofFn xs).take m).flatten.length : ℚ) * v a := by
    rw [count_flatten_take_ofFn xs hm a, length_flatten_take_ofFn_lt xs hm,
      Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ne : ((xs j).length : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (hxs_ne j)).ne'
    have hj_eq : ((xs j).count a : ℚ) / ((xs j).length : ℚ) = v a := by
      simpa [normParikhVec_apply] using congrFun (hxs_eq j) a
    exact ((div_eq_iff hj_ne).mp hj_eq).trans (mul_comm _ _)
  simp only [normParikhVec_apply]
  exact (div_eq_iff hlen_ne).mpr (hcount.trans (mul_comm _ _))

private lemma le_maxNormParikhMultiplicity_of_weakAbelianPower {α : Type*} [DecidableEq α]
    {w u : List α} {t : ℕ} (ht : 1 ≤ t) (hu : u ≠ []) (hux : u <:+: w)
    (hpow : IsWeakAbelianPower t u) :
    t ≤ maxNormParikhMultiplicity w := by
  classical
  rcases hux with ⟨l, r, hlr⟩
  rcases hpow with ⟨xs, hxs_ne, hxs_flat, hxs_eq⟩
  let j : ℕ := l.length
  let j0 : Fin t := ⟨0, ht⟩
  let v : α → ℚ := normParikhVec (xs j0)
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hj : j < w.length := by
    have := congrArg List.length hlr
    simp only [List.length_append] at this
    dsimp [j]
    omega
  let ℓ : Fin t → ℕ := fun m ↦ j + ((List.ofFn xs).take (m.1 + 1)).flatten.length
  have hℓ_mono : StrictMono ℓ := by
    intro m₁ m₂ hm
    dsimp [ℓ]
    rw [length_flatten_take_ofFn_lt xs (show m₁.1 + 1 ≤ t from m₁.2),
      length_flatten_take_ofFn_lt xs (show m₂.1 + 1 ≤ t from m₂.2)]
    have hsub : Finset.univ.filter (fun s : Fin t ↦ s.1 < m₁.1 + 1) ⊆
        (Finset.univ.filter (fun s : Fin t ↦ s.1 < m₂.1 + 1)).erase m₂ := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hs ⊢
      have hm_lt : m₁.1 < m₂.1 := hm
      exact ⟨Fin.ne_of_val_ne (by omega), by omega⟩
    have hm₂_mem : m₂ ∈ Finset.univ.filter (fun s : Fin t ↦ s.1 < m₂.1 + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self m₂.1⟩
    have hsum_le : ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.1 < m₁.1 + 1), (xs s).length ≤
        ∑ s ∈ (Finset.univ.filter (fun s : Fin t ↦ s.1 < m₂.1 + 1)).erase m₂, (xs s).length :=
      Finset.sum_le_sum_of_subset hsub
    have hsum_eq := Finset.add_sum_erase
      (Finset.univ.filter (fun s : Fin t ↦ s.1 < m₂.1 + 1)) (fun s ↦ (xs s).length) hm₂_mem
    have hpos : 0 < (xs m₂).length := List.length_pos_of_ne_nil (hxs_ne m₂)
    omega
  have hℓ_mem : ∀ m : Fin t,
      ℓ m ∈ {ℓ' : ℕ | j < ℓ' ∧ ℓ' ≤ w.length ∧ normParikhVec ((w.drop j).take (ℓ' - j)) = v} := by
    intro m
    have htake_len_pos : 0 < ((List.ofFn xs).take (m.1 + 1)).flatten.length := by
      rw [length_flatten_take_ofFn_lt xs m.2]
      refine Finset.sum_pos (fun s _ ↦ List.length_pos_of_ne_nil (hxs_ne s)) ?_
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self m.1⟩⟩
    have htake_len_le : ((List.ofFn xs).take (m.1 + 1)).flatten.length ≤ u.length := by
      have htake_t : (List.ofFn xs).take t = List.ofFn xs := by
        simp [List.length_ofFn]
      rw [hxs_flat]
      conv_lhs => rw [length_flatten_take_ofFn_lt xs m.2]
      conv_rhs => rw [← htake_t, length_flatten_take_ofFn_lt xs le_rfl]
      refine Finset.sum_le_sum_of_subset ?_
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      omega
    have hw_len : j + u.length ≤ w.length := by
      rw [← hlr]
      simp [j, List.length_append]
    have hslice : (w.drop j).take (ℓ m - j) = ((List.ofFn xs).take (m.1 + 1)).flatten := by
      have hj_drop : w.drop j = u ++ r := by
        rw [← hlr, List.append_assoc]
        exact List.drop_left' (by rfl)
      have hsub : ((List.ofFn xs).take (m.1 + 1)).flatten <+: u := by
        rw [hxs_flat]
        rcases List.take_prefix (m.1 + 1) (List.ofFn xs) with ⟨tail, htail⟩
        exact ⟨tail.flatten, by rw [← List.flatten_append, htail]⟩
      rcases hsub with ⟨rest, hrest⟩
      rw [hj_drop, Nat.add_sub_cancel_left, ← hrest, List.append_assoc]
      exact List.take_left
    refine ⟨by dsimp [ℓ]; omega, by dsimp [ℓ]; omega, ?_⟩
    rw [hslice]
    exact normParikhVec_take_ofFn_flatten xs hxs_ne (fun i ↦ hxs_eq i j0) (Nat.succ_pos m.1) m.2
  have himg_sub : (Finset.univ.image ℓ : Set ℕ) ⊆
      {ℓ' : ℕ | j < ℓ' ∧ ℓ' ≤ w.length ∧ normParikhVec ((w.drop j).take (ℓ' - j)) = v} := by
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨m, rfl⟩
    exact hℓ_mem m
  have hle_mult : t ≤ normParikhMultiplicity w j v := by
    rw [normParikhMultiplicity, ← Finset.card_fin t,
      ← Finset.card_image_of_injective Finset.univ hℓ_mono.injective, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg_sub (normParikhMultiplicity_set_finite w j v)
  exact hle_mult.trans (normParikhMultiplicity_le_maxNormParikhMultiplicity w hj v)

private lemma exists_weakAbelianPower_of_le_normParikhMultiplicity {α : Type*} [DecidableEq α]
    {w : List α} {j p : ℕ} (hp : 1 ≤ p) {v : α → ℚ}
    (hle : p ≤ normParikhMultiplicity w j v) :
    ∃ u : List α, u ≠ [] ∧ u <:+: w ∧ IsWeakAbelianPower p u := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  let S : Finset ℕ := (Finset.Ioc j w.length).filter
    fun ℓ ↦ normParikhVec ((w.drop j).take (ℓ - j)) = v
  have hS_coe : (S : Set ℕ) =
      {ℓ : ℕ | j < ℓ ∧ ℓ ≤ w.length ∧ normParikhVec ((w.drop j).take (ℓ - j)) = v} := by
    ext ℓ
    simp [S, Finset.mem_Ioc, and_assoc]
  have hS_card : q + 1 ≤ S.card := by
    rw [normParikhMultiplicity, ← hS_coe, Set.ncard_coe_finset] at hle
    exact hle
  let f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let ℓ : Fin (q + 1) → ℕ := fun i ↦ f ⟨i.1, i.2.trans_le hS_card⟩
  have hℓ_mono : StrictMono ℓ := fun i₁ i₂ h ↦ f.strictMono h
  have hℓ_mem : ∀ i : Fin (q + 1), ℓ i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S rfl _
  have hℓ_gt : ∀ i : Fin (q + 1), j < ℓ i :=
    fun i ↦ (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hℓ_mem i)).1).1
  have hℓ_le : ∀ i : Fin (q + 1), ℓ i ≤ w.length :=
    fun i ↦ (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hℓ_mem i)).1).2
  have hℓ_v : ∀ i : Fin (q + 1), normParikhVec ((w.drop j).take (ℓ i - j)) = v :=
    fun i ↦ (Finset.mem_filter.mp (hℓ_mem i)).2
  let a : Fin (q + 2) → ℕ := Fin.cases j ℓ
  have ha0 : a 0 = j := Fin.cases_zero
  have ha_succ : ∀ i : Fin (q + 1), a i.succ = ℓ i := fun i ↦ Fin.cases_succ i
  have ha_castSucc_succ : ∀ i : Fin q, a i.succ.castSucc = ℓ i.castSucc := fun i ↦ by
    rw [← Fin.succ_castSucc, ha_succ]
  have ha_mono : StrictMono a := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · change a 0 < a (0 : Fin (q + 1)).succ
      rw [ha0, ha_succ]
      exact hℓ_gt 0
    · change a i'.succ.castSucc < a i'.succ.succ
      rw [ha_castSucc_succ, ha_succ]
      exact hℓ_mono (@Fin.castSucc_lt_succ _ i')
  have ha_le : ∀ i : Fin (q + 1), a i.castSucc ≤ a i.succ := fun i ↦
    (ha_mono (@Fin.castSucc_lt_succ _ i)).le
  let xs : Fin (q + 1) → List α := fun i ↦
    (w.drop (a i.castSucc)).take (a i.succ - a i.castSucc)
  let u : List α := (w.drop (a 0)).take (a (Fin.last (q + 1)) - a 0)
  have hu_flat : u = (List.ofFn xs).flatten :=
    (flatten_ofFn_drop_take w a ha_le).symm
  have hxs_ne : ∀ i : Fin (q + 1), xs i ≠ [] := by
    intro i
    rw [← List.length_pos_iff_ne_nil]
    dsimp [xs]
    rw [List.length_take, List.length_drop]
    have hlt : a i.castSucc < a i.succ := ha_mono (@Fin.castSucc_lt_succ _ i)
    have hle_w : a i.succ ≤ w.length := by
      rw [ha_succ]
      exact hℓ_le i
    omega
  have hu_ne : u ≠ [] := by
    rw [← List.length_pos_iff_ne_nil]
    dsimp [u]
    rw [List.length_take, List.length_drop]
    have h0lt : a 0 < a (Fin.last (q + 1)) := ha_mono (Fin.pos_iff_ne_zero.mpr (by
      intro h0
      have := congrArg Fin.val h0
      simp only [Fin.val_last, Fin.val_zero] at this
      omega))
    have hlast_le : a (Fin.last (q + 1)) ≤ w.length := by
      have hlast_eq : (Fin.last (q + 1) : Fin (q + 2)) = (Fin.last q).succ := rfl
      rw [hlast_eq, ha_succ]
      exact hℓ_le (Fin.last q)
    omega
  have hu_inf : u <:+: w := by
    refine ⟨w.take (a 0), w.drop (a (Fin.last (q + 1))), ?_⟩
    have h0le : a 0 ≤ a (Fin.last (q + 1)) := ha_mono.monotone (Fin.zero_le _)
    have hsplit : w.take (a 0) ++ u = w.take (a (Fin.last (q + 1))) := by
      dsimp [u]
      conv_rhs => rw [← Nat.add_sub_of_le h0le, List.take_add]
    rw [hsplit, List.take_append_drop]
  have hxs_v : ∀ i : Fin (q + 1), normParikhVec (xs i) = v := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have h00 : a 0 = j := ha0
      have h0s : a 1 = ℓ 0 := ha_succ 0
      dsimp [xs]
      rw [h00, h0s]
      exact hℓ_v 0
    · have hjle : j ≤ a i'.succ.castSucc := by
        rw [← ha0]
        exact ha_mono.monotone (Fin.zero_le _)
      have hle' : a i'.succ.castSucc ≤ a i'.succ.succ := ha_le i'.succ
      have hpref_app : (w.drop j).take (a i'.succ.succ - j) =
          (w.drop j).take (a i'.succ.castSucc - j) ++ xs i'.succ := by
        have hadd : a i'.succ.succ - j =
            (a i'.succ.castSucc - j) + (a i'.succ.succ - a i'.succ.castSucc) := by omega
        have hdrop : (w.drop j).drop (a i'.succ.castSucc - j) = w.drop (a i'.succ.castSucc) := by
          rw [List.drop_drop, Nat.add_sub_of_le hjle]
        dsimp [xs]
        rw [hadd, List.take_add, hdrop, Fin.succ_castSucc]
      have hp_ne : (w.drop j).take (a i'.succ.castSucc - j) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_drop, ha_castSucc_succ]
        have hjlt := hℓ_gt i'.castSucc
        have hle_w := hℓ_le i'.castSucc
        omega
      refine normParikhVec_tail_of_prefix hp_ne (hxs_ne i'.succ) ?_ ?_
      · rw [ha_castSucc_succ]; exact hℓ_v i'.castSucc
      · rw [← hpref_app, ha_succ]; exact hℓ_v i'.succ
  refine ⟨u, hu_ne, hu_inf, ⟨xs, hxs_ne, hu_flat, fun i₁ i₂ ↦ (hxs_v i₁).trans (hxs_v i₂).symm⟩⟩

/-- For a nonempty finite word `w` and `1 ≤ p`, `w` avoids weak abelian `p`-th powers if and only
if `maxNormParikhMultiplicity w < p`. -/
theorem avoidsWeakAbelianPower_iff_maxNormParikhMultiplicity_lt {α : Type*} [DecidableEq α]
    {w : List α} (hw : w ≠ []) {p : ℕ} (hp : 1 ≤ p) :
    AvoidsWeakAbelianPower p w ↔ maxNormParikhMultiplicity w < p := by
  constructor
  · intro hav
    by_contra hge
    have hp_le : p ≤ maxNormParikhMultiplicity w := Nat.le_of_not_lt hge
    obtain ⟨j, _, v, hv⟩ := exists_normParikhMultiplicity_eq_maxNormParikhMultiplicity hw
    rw [← hv] at hp_le
    obtain ⟨u, hu_ne, hu_inf, hpow⟩ := exists_weakAbelianPower_of_le_normParikhMultiplicity hp hp_le
    exact hav u hu_ne hu_inf hpow
  · intro hlt u hu_ne hu_inf hpow
    have hle := le_maxNormParikhMultiplicity_of_weakAbelianPower hp hu_ne hu_inf hpow
    omega

/-- For a nonempty finite word `w`, `maxNormParikhMultiplicity w + 1` is the least exponent `p ≥ 2`
such that `w` avoids weak abelian `p`-th powers. -/
theorem isLeast_avoidsWeakAbelianPower_succ_maxNormParikhMultiplicity {α : Type*} [DecidableEq α]
    {w : List α} (hw : w ≠ []) :
    IsLeast {p : ℕ | 2 ≤ p ∧ AvoidsWeakAbelianPower p w} (maxNormParikhMultiplicity w + 1) := by
  have h1 : 1 ≤ maxNormParikhMultiplicity w := one_le_maxNormParikhMultiplicity hw
  refine ⟨⟨by omega, (avoidsWeakAbelianPower_iff_maxNormParikhMultiplicity_lt hw (by omega)).mpr
    (Nat.lt_succ_self _)⟩, ?_⟩
  rintro p ⟨hp2, hpav⟩
  have hp1 : 1 ≤ p := by omega
  exact (avoidsWeakAbelianPower_iff_maxNormParikhMultiplicity_lt hw hp1).mp hpav

end MinimalExponent

section ConcreteWitnesses

/-- Non-vacuity witness: `[0, 1]` over `Fin 2` avoids weak abelian squares. -/
theorem avoidsWeakAbelianPower_two_zero_one :
    AvoidsWeakAbelianPower 2 ([0, 1] : List (Fin 2)) := by
  rintro u hu_ne ⟨l, r, hlr⟩ ⟨xs, hxs_ne, hxs_flat, hxs_eq⟩
  have hlen : u.length ≤ 2 := by
    have := congrArg List.length hlr
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hu_len_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  have hxs_len : u.length = (xs 0).length + (xs 1).length := by
    rw [hxs_flat, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [List.flatten]
  have h0_pos : 0 < (xs 0).length := List.length_pos_of_ne_nil (hxs_ne 0)
  have h1_pos : 0 < (xs 1).length := List.length_pos_of_ne_nil (hxs_ne 1)
  have hu_len2 : u.length = 2 := by omega
  have hl_nil : l = [] := by
    have := congrArg List.length hlr
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hr_nil : r = [] := by
    have := congrArg List.length hlr
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hl_nil hr_nil
  simp only [List.nil_append, List.append_nil] at hlr
  have h0_len1 : (xs 0).length = 1 := by omega
  have h1_len1 : (xs 1).length = 1 := by omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h0_len1
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp h1_len1
  have hu_eq : u = [a, b] := by
    rw [hxs_flat, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, ha,
      show (Fin.succ 0 : Fin 2) = 1 from rfl, hb]
    simp [List.flatten]
  rw [hu_eq] at hlr
  simp only [List.cons.injEq, and_true] at hlr
  obtain ⟨rfl, rfl⟩ := hlr
  have heq0 := congrFun (hxs_eq 0 1) 0
  rw [ha, hb] at heq0
  simp [normParikhVec_apply] at heq0

/-- `[0, 1, 0, 1]` over `Fin 2` is a weak abelian square. -/
theorem isWeakAbelianPower_two_zero_one_zero_one :
    IsWeakAbelianPower 2 ([0, 1, 0, 1] : List (Fin 2)) := by
  refine ⟨fun _ ↦ [0, 1], fun _ ↦ List.cons_ne_nil _ _, ?_, fun _ _ ↦ rfl⟩
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- `[0, 1, 0, 1]` over `Fin 2` does not avoid weak abelian squares. -/
theorem not_avoidsWeakAbelianPower_two_zero_one_zero_one :
    ¬ AvoidsWeakAbelianPower 2 ([0, 1, 0, 1] : List (Fin 2)) :=
  fun h ↦ h [0, 1, 0, 1] (by decide) (List.infix_refl _) isWeakAbelianPower_two_zero_one_zero_one

/-- `[0, 1, 0, 1]` over `Fin 2` avoids weak abelian cubes. -/
theorem avoidsWeakAbelianPower_three_zero_one_zero_one :
    AvoidsWeakAbelianPower 3 ([0, 1, 0, 1] : List (Fin 2)) := by
  rintro u _ ⟨l, r, hlr⟩ ⟨xs, hxs_ne, hxs_flat, hxs_eq⟩
  have hlen : u.length ≤ 4 := by
    have := congrArg List.length hlr
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hu_len : u.length = (xs 0).length + (xs 1).length + (xs 2).length := by
    rw [hxs_flat, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [List.flatten, Nat.add_assoc]
  have h0p : 0 < (xs 0).length := List.length_pos_of_ne_nil (hxs_ne 0)
  have h1p : 0 < (xs 1).length := List.length_pos_of_ne_nil (hxs_ne 1)
  have h2p : 0 < (xs 2).length := List.length_pos_of_ne_nil (hxs_ne 2)
  have hno_adj_eq : ∀ a : Fin 2, ¬ [a, a] <:+: ([0, 1, 0, 1] : List (Fin 2)) := by
    intro a ha
    fin_cases a <;> revert ha <;> decide
  have hall_one : ∃ i : Fin 3, (xs i).length = 1 := by
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨i, hi1⟩ := hall_one
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hi1
  have hcount_all : ∀ j : Fin 3, (xs j).count a = (xs j).length := by
    intro j
    have heq := congrFun (hxs_eq j i) a
    rw [ha] at heq
    simp only [normParikhVec_apply, List.length_singleton, List.count_singleton, beq_self_eq_true,
      ↓reduceIte, Nat.cast_one, div_one] at heq
    have hne0 : ((xs j).length : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (hxs_ne j)).ne'
    have hmul := (div_eq_iff hne0).mp heq
    rw [one_mul] at hmul
    exact Nat.cast_injective hmul
  have hxs_rep : ∀ j : Fin 3, xs j = List.replicate (xs j).length a := by
    intro j
    refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ ?_⟩
    exact (List.count_eq_length.mp (hcount_all j) b hb).symm
  have hu_rep : u = List.replicate u.length a := by
    rw [hxs_flat, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      hxs_rep 0, show (Fin.succ 0 : Fin 3) = 1 from rfl, hxs_rep 1,
      show ((Fin.succ 0).succ : Fin 3) = 2 from rfl, hxs_rep 2]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.replicate_add]
    rw [← Nat.add_assoc, ← hu_len, List.length_replicate]
  have h2le : 2 ≤ u.length := by omega
  have haa : [a, a] <:+: u := by
    rw [hu_rep]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h2le
    rw [hm, List.replicate_add]
    exact ⟨List.replicate m a, [], by simp [List.replicate_succ]⟩
  exact hno_adj_eq a (haa.trans ⟨l, r, hlr⟩)

/-- The maximum normalized Parikh multiplicity of `[0, 1]` over `Fin 2` is `1`. -/
lemma maxNormParikhMultiplicity_zero_one :
    maxNormParikhMultiplicity ([0, 1] : List (Fin 2)) = 1 := by
  have hne : ([0, 1] : List (Fin 2)) ≠ [] := by decide
  have h1 := one_le_maxNormParikhMultiplicity hne
  have h2 := (avoidsWeakAbelianPower_iff_maxNormParikhMultiplicity_lt hne (by omega)).mp
    avoidsWeakAbelianPower_two_zero_one
  omega

/-- The maximum normalized Parikh multiplicity of `[0, 1, 0, 1]` over `Fin 2` is `2`. -/
lemma maxNormParikhMultiplicity_zero_one_zero_one :
    maxNormParikhMultiplicity ([0, 1, 0, 1] : List (Fin 2)) = 2 := by
  have hne : ([0, 1, 0, 1] : List (Fin 2)) ≠ [] := by decide
  have h3 := (avoidsWeakAbelianPower_iff_maxNormParikhMultiplicity_lt hne (by omega)).mp
    avoidsWeakAbelianPower_three_zero_one_zero_one
  have h2 : ¬ maxNormParikhMultiplicity ([0, 1, 0, 1] : List (Fin 2)) < 2 := by
    intro hlt
    exact not_avoidsWeakAbelianPower_two_zero_one_zero_one
      ((avoidsWeakAbelianPower_iff_maxNormParikhMultiplicity_lt hne (by omega)).mpr hlt)
  omega

/-- Walk witness: the walk induced by `[0, 1]` has no `3` collinear points. -/
lemma avoidsCollinear_basisWalkPoints_zero_one :
    AvoidsCollinearPointsOn 3 (fun i ↦ toRealVec (basisWalkPoints ([0, 1] : List (Fin 2)) i)) :=
  (avoidsCollinear_basisWalkPoints_iff (by omega) ([0, 1] : List (Fin 2))).mpr
    avoidsWeakAbelianPower_two_zero_one

end ConcreteWitnesses

end Papers.arxiv_2609_20366


