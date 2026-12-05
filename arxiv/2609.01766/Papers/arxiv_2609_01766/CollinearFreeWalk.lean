module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, "An infinite
   small-step $\mathbb Z^3$-walk with no collinear triple", arXiv:2609.01766,
   https://arxiv.org/abs/2609.01766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2609_01766.GaussianWalk

/-!
# An Infinite Small-Step Walk in Z^3 with No Collinear Triple

This module completes the formalization, under standard Lean axioms, of the construction by Stijn
Cambie and Erik Kalviainen of an infinite walk $(P_n)_{n \ge 0}$ in $\mathbb{Z}^3$ whose steps come
from a fixed set of sixteen vectors in $\{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$ and no
three of whose vertices are collinear, resolving a problem of Gerver and Ramsey (Erdős Problem 193).

Starting from the lifted Gaussian-lattice sequence $w_n = 2 z_n + c_{\alpha_n} \in \mathbb{Z}[i]$
and strictly increasing height sequence $h_n = 4n + \alpha_n \in \mathbb{Z}$ constructed in
`Papers.arxiv_2609_01766.GaussianWalk`, we define the three-dimensional lattice points
$P_n = (\Re w_n, \Im w_n, h_n) \in \mathbb{Z}^3$. Successive displacements $P_{n+1} - P_n$ are
determined by the state pair $(\alpha_n, \alpha_{n+1}) \in \{0, 1, 2, 3\}^2$; all sixteen pairs
produce distinct vectors inside $\{-2, -1, 0, 1, 2\}^2 \times \{1, \dots, 7\}$, and every one of
these sixteen displacement vectors occurs along the walk.

To exclude collinearity, suppose $P_a, P_b, P_c$ are collinear for $a < b < c$. Setting
$A = h_b - h_a > 0$, $B = h_c - h_b > 0$, $X = w_b - w_a$, and $Y = w_c - w_b$, collinearity in
$\mathbb{R}^3$ forces equality of complex slopes $X / A = Y / B = (X + Y) / (A + B)$. Extending the
$2$-adic valuation $\nu_2$ to nonzero rational numbers and applying the all-pairs identity
$\nu_2(|w_n - w_m|^2) = \nu_2(h_n - h_m)$ to the squared moduli of all three slopes yields
$\nu_2(A) = \nu_2(B) = \nu_2(A + B)$, which is impossible for positive integers $A, B$ because
factoring out $2^t$ leaves the sum of two odd integers even.

## Main declarations

* `Papers.arxiv_2609_01766.walkPoint`: the vertex sequence
  $P_n = (\Re w_n, \Im w_n, h_n) \in \mathbb{Z}^3$, represented canonically in `Fin 3 → ℤ`, together
  with canonical embeddings `castReal3`, `castRat3`, and `castEuclidean3`.
* `Papers.arxiv_2609_01766.injective_walkPoint`: injectivity of $n \mapsto P_n$.
* `Papers.arxiv_2609_01766.stepBoxFinset`, `Papers.arxiv_2609_01766.statePairStep`,
  `Papers.arxiv_2609_01766.walkStepFinset`: the bounding box
  $\{-2, -1, 0, 1, 2\}^2 \times \{1, \dots, 7\}$, the state-transition step map on
  `Fin 4 × Fin 4`, and the exact $16$-element step set.
* `Papers.arxiv_2609_01766.range_walkPoint_succ_sub`,
  `Papers.arxiv_2609_01766.ncard_range_walkPoint_succ_sub`: exact characterization and cardinality
  $16$ of the set of successive displacement vectors $\{P_{n+1} - P_n : n \in \mathbb{N}\}$.
* `Papers.arxiv_2609_01766.not_padicValInt_two_add_eq`,
  `Papers.arxiv_2609_01766.padicValRat_two_norm_slope_eq`: the $2$-adic impossibility lemma
  $\nu_2(A + B) \ne \nu_2(A)$ when $\nu_2(A) = \nu_2(B)$ for $A, B > 0$, and the rational $2$-adic
  slope valuation formula $\nu_2(|w_n - w_m|^2 / (h_n - h_m)^2) = -\nu_2(h_n - h_m)$.
* `Papers.arxiv_2609_01766.not_collinear_walkPoint`,
  `Papers.arxiv_2609_01766.not_collinear_rat_walkPoint`,
  `Papers.arxiv_2609_01766.not_collinear_euclidean_walkPoint`,
  `Papers.arxiv_2609_01766.affineIndependent_walkPoint_triple`,
  `Papers.arxiv_2609_01766.encard_le_two_of_subset_range_walkPoint_of_collinear`: non-collinearity
  of every triple of distinct vertices of the walk across $\mathbb{R}^3$, $\mathbb{Q}^3$, and
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2609_01766.walkPoint_no_collinear_triple_and_sixteen_steps`,
  `Papers.arxiv_2609_01766.exists_infinite_walk_no_collinear_triple`,
  `Papers.arxiv_2609_01766.exists_infinite_euclidean_walk_no_collinear_triple`: the main theorem
  both directly for `walkPoint` and in unconditional existential form.

## Source correspondence

* `erdos193.tex` (`arXiv:2609.01766`), `\label{eq:points}` and lines 105–106: `walkPoint`,
  `injective_walkPoint`.
* `erdos193.tex` (`arXiv:2609.01766`), `\label{eq:steps}` and lines 30–34, 95–106:
  `stepBoxFinset`, `statePairStep`, `walkStepFinset`, `injective_statePairStep`,
  `card_walkStepFinset`, `walkStepFinset_subset_stepBoxFinset`,
  `walkPoint_succ_sub_mem_walkStepFinset`, `walkPoint_succ_sub_mem_stepBoxFinset`,
  `range_walkPoint_succ_sub`, `ncard_range_walkPoint_succ_sub`.
* `erdos193.tex` (`arXiv:2609.01766`), lines 108–127 (complex-slope identity and $2$-adic valuation
  contradiction): `padicValRat_two_norm_slope_eq`, `not_padicValInt_two_add_eq`,
  `not_collinear_walkPoint_of_lt`, `not_collinear_walkPoint`,
  `encard_le_two_of_subset_range_walkPoint_of_collinear`.
* `erdos193.tex` (`arXiv:2609.01766`), Theorem 1 (lines 27–35):
  `walkPoint_no_collinear_triple_and_sixteen_steps`, `exists_infinite_walk_no_collinear_triple`,
  `exists_infinite_euclidean_walk_no_collinear_triple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_01766

/-! ### Three-dimensional lattice walk points and canonical affine embeddings -/

/-- The $n$-th lattice vertex $P_n = (\Re w_n, \Im w_n, h_n) \in \mathbb{Z}^3$ of the lifted walk,
represented canonically as a coordinate vector `Fin 3 → ℤ`. -/
def walkPoint (n : ℕ) : Fin 3 → ℤ :=
  ![(liftedPlanar n).re, (liftedPlanar n).im, walkHeight n]

/-- Unfolding identity for `walkPoint`. -/
theorem walkPoint_def (n : ℕ) :
    walkPoint n = ![(liftedPlanar n).re, (liftedPlanar n).im, walkHeight n] := by
  rfl

/-- The zeroth coordinate of `walkPoint n` is the real part $\Re w_n$. -/
@[simp, grind =]
theorem walkPoint_zero_coord (n : ℕ) : walkPoint n 0 = (liftedPlanar n).re := by
  rfl

/-- The first coordinate of `walkPoint n` is the imaginary part $\Im w_n$. -/
@[simp, grind =]
theorem walkPoint_one_coord (n : ℕ) : walkPoint n 1 = (liftedPlanar n).im := by
  rfl

/-- The second coordinate of `walkPoint n` is the height $h_n$. -/
@[simp, grind =]
theorem walkPoint_two_coord (n : ℕ) : walkPoint n 2 = walkHeight n := by
  rfl

/-- The walk starts at the origin $P_0 = (0, 0, 0)$ in $\mathbb{Z}^3$. -/
@[simp]
theorem walkPoint_zero : walkPoint 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Because the height sequence $h_n$ is strictly increasing, all vertices $P_n$ of the walk are
pairwise distinct. -/
theorem injective_walkPoint : Function.Injective walkPoint := by
  intro m n hmn
  have hh : walkHeight m = walkHeight n := by
    simpa using congr_fun hmn 2
  exact strictMono_walkHeight.injective hh

/-- Canonical coordinatewise embedding of $\mathbb{Z}^3$ (`Fin 3 → ℤ`) into the real affine space
$\mathbb{R}^3$ (`Fin 3 → ℝ`). -/
def castReal3 (p : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun i ↦ (p i : ℝ)

/-- Unfolding identity for `castReal3`. -/
theorem castReal3_def (p : Fin 3 → ℤ) : castReal3 p = fun i ↦ (p i : ℝ) := by
  rfl

/-- Coordinatewise evaluation of `castReal3`. -/
@[simp, grind =]
theorem castReal3_apply (p : Fin 3 → ℤ) (i : Fin 3) : castReal3 p i = (p i : ℝ) := by
  rfl

/-- The embedding `castReal3` of $\mathbb{Z}^3$ into $\mathbb{R}^3$ is injective. -/
theorem injective_castReal3 : Function.Injective castReal3 := by
  intro p q hpq
  ext i
  exact Int.cast_injective (congr_fun hpq i)

/-- Canonical coordinatewise embedding of $\mathbb{Z}^3$ (`Fin 3 → ℤ`) into the rational affine
space $\mathbb{Q}^3$ (`Fin 3 → ℚ`). -/
def castRat3 (p : Fin 3 → ℤ) : Fin 3 → ℚ :=
  fun i ↦ (p i : ℚ)

/-- Unfolding identity for `castRat3`. -/
theorem castRat3_def (p : Fin 3 → ℤ) : castRat3 p = fun i ↦ (p i : ℚ) := by
  rfl

/-- Coordinatewise evaluation of `castRat3`. -/
@[simp, grind =]
theorem castRat3_apply (p : Fin 3 → ℤ) (i : Fin 3) : castRat3 p i = (p i : ℚ) := by
  rfl

/-- The embedding `castRat3` of $\mathbb{Z}^3$ into $\mathbb{Q}^3$ is injective. -/
theorem injective_castRat3 : Function.Injective castRat3 := by
  intro p q hpq
  ext i
  exact Int.cast_injective (congr_fun hpq i)

/-- Canonical embedding of $\mathbb{Z}^3$ (`Fin 3 → ℤ`) into three-dimensional real Euclidean space
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def castEuclidean3 (p : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (castReal3 p)

/-- Unfolding identity for `castEuclidean3`. -/
theorem castEuclidean3_def (p : Fin 3 → ℤ) :
    castEuclidean3 p = WithLp.toLp 2 (castReal3 p) := by
  rfl

/-- Coordinatewise evaluation of `castEuclidean3`. -/
@[simp, grind =]
theorem castEuclidean3_apply (p : Fin 3 → ℤ) (i : Fin 3) : castEuclidean3 p i = (p i : ℝ) := by
  rfl

/-- The embedding `castEuclidean3` of $\mathbb{Z}^3$ into `EuclideanSpace ℝ (Fin 3)` is injective.
-/
theorem injective_castEuclidean3 : Function.Injective castEuclidean3 := by
  intro p q hpq
  exact injective_castReal3 (WithLp.toLp_injective 2 hpq)

private lemma collinear_image_affineEquiv_iff {k P₁ P₂ V₁ V₂ : Type*} [DivisionRing k]
    [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[k] P₂) (t : Set P₁) :
    Collinear k (e '' t) ↔ Collinear k t := by
  constructor
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    obtain ⟨q₀, w, hw⟩ := h
    refine ⟨e.symm q₀, e.symm.linear w, fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := hw (e p) ⟨p, hp, rfl⟩
    refine ⟨r, ?_⟩
    have h1 := congr_arg e.symm hr
    simpa [AffineEquiv.map_vadd] using h1
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    obtain ⟨p₀, v, hv⟩ := h
    refine ⟨e p₀, e.linear v, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, rfl⟩ := hv p hp
    exact ⟨r, by simp [AffineEquiv.map_vadd]⟩

/-- Collinearity of a subset of $\mathbb{Z}^3$ in `EuclideanSpace ℝ (Fin 3)` is equivalent to
collinearity in `Fin 3 → ℝ`. -/
theorem collinear_image_castEuclidean3_iff {s : Set (Fin 3 → ℤ)} :
    Collinear ℝ (castEuclidean3 '' s) ↔ Collinear ℝ (castReal3 '' s) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] (Fin 3 → ℝ) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toAffineEquiv
  have himg : e '' (castEuclidean3 '' s) = castReal3 '' s := by
    rw [← Set.image_comp]
    rfl
  rw [← himg]
  exact (collinear_image_affineEquiv_iff e (castEuclidean3 '' s)).symm

/-! ### Step-box membership and the exact 16-displacement set -/

private def tupleToVec3 (q : (ℤ × ℤ) × ℤ) : Fin 3 → ℤ :=
  ![q.1.1, q.1.2, q.2]

private lemma injective_tupleToVec3 : Function.Injective tupleToVec3 := by
  rintro ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h
  have hx : x₁ = x₂ := congr_fun h 0
  have hy : y₁ = y₂ := congr_fun h 1
  have hz : z₁ = z₂ := congr_fun h 2
  subst hx hy hz
  rfl

/-- The finite step box $\{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\} \subseteq \mathbb{Z}^3$,
represented as a `Finset (Fin 3 → ℤ)`. -/
def stepBoxFinset : Finset (Fin 3 → ℤ) :=
  (((Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2) ×ˢ Finset.Icc (1 : ℤ) 7).map
    ⟨tupleToVec3, injective_tupleToVec3⟩)

/-- A lattice vector belongs to `stepBoxFinset` if and only if its first two coordinates lie in
$\{-2, -1, 0, 1, 2\}$ and its third coordinate lies in $\{1, 2, \dots, 7\}$. -/
@[simp, grind =]
theorem mem_stepBoxFinset {v : Fin 3 → ℤ} :
    v ∈ stepBoxFinset ↔
      v 0 ∈ Finset.Icc (-2 : ℤ) 2 ∧
      v 1 ∈ Finset.Icc (-2 : ℤ) 2 ∧
      v 2 ∈ Finset.Icc (1 : ℤ) 7 := by
  simp only [stepBoxFinset, Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩
    exact ⟨hx, hy, hz⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨((v 0, v 1), v 2), ⟨⟨h0, h1⟩, h2⟩, ?_⟩
    ext i
    fin_cases i <;> rfl

/-- The step box $\{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$ contains $5 \cdot 5 \cdot 7 =
175$ lattice vectors. -/
@[simp]
theorem card_stepBoxFinset : stepBoxFinset.card = 175 := by
  simp [stepBoxFinset]

/-- The displacement vector in $\mathbb{Z}^3$ associated with a consecutive state transition
$(j, k) \in \{0, 1, 2, 3\}^2$: planar coordinates of $2 i^j + c_k - c_j$ and height increment
$4 + k - j$. -/
def statePairStep (p : Fin 4 × Fin 4) : Fin 3 → ℤ :=
  ![(2 * gaussianI ^ p.1.val + squareCorner p.2.val - squareCorner p.1.val).re,
    (2 * gaussianI ^ p.1.val + squareCorner p.2.val - squareCorner p.1.val).im,
    4 + (p.2.val : ℤ) - (p.1.val : ℤ)]

/-- Unfolding identity for `statePairStep`. -/
theorem statePairStep_def (p : Fin 4 × Fin 4) :
    statePairStep p =
      ![(2 * gaussianI ^ p.1.val + squareCorner p.2.val - squareCorner p.1.val).re,
        (2 * gaussianI ^ p.1.val + squareCorner p.2.val - squareCorner p.1.val).im,
        4 + (p.2.val : ℤ) - (p.1.val : ℤ)] := by
  rfl

/-- Every successive step $P_{n+1} - P_n$ of the walk is given by `statePairStep` evaluated at the
state pair $(\alpha_n, \alpha_{n+1})$. -/
theorem walkPoint_succ_sub_eq_statePairStep (n : ℕ) :
    walkPoint (n + 1) - walkPoint n =
      statePairStep (⟨walkState n, walkState_lt_four n⟩,
        ⟨walkState (n + 1), walkState_lt_four (n + 1)⟩) := by
  ext i
  fin_cases i
  · change (liftedPlanar (n + 1)).re - (liftedPlanar n).re = _
    rw [← Zsqrtd.re_sub, liftedPlanar_succ_sub]
    rfl
  · change (liftedPlanar (n + 1)).im - (liftedPlanar n).im = _
    rw [← Zsqrtd.im_sub, liftedPlanar_succ_sub]
    rfl
  · change walkHeight (n + 1) - walkHeight n = _
    rw [walkHeight_succ_sub]
    rfl

/-- The finite set of sixteen displacement vectors in $\mathbb{Z}^3$ generated by all state pairs in
$\{0, 1, 2, 3\}^2$. -/
def walkStepFinset : Finset (Fin 3 → ℤ) :=
  Finset.univ.image statePairStep

/-- Unfolding identity for `walkStepFinset`. -/
theorem walkStepFinset_def : walkStepFinset = Finset.univ.image statePairStep := by
  rfl

private lemma step_planar_values (j k : Fin 4) :
    ∃ x y : ℤ,
      -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧
      (2 * gaussianI ^ j.val + squareCorner k.val - squareCorner j.val).re = x ∧
      (2 * gaussianI ^ j.val + squareCorner k.val - squareCorner j.val).im = y := by
  fin_cases j <;> fin_cases k <;>
    exact ⟨_, _, by simp [gaussianI_sq, gaussianI_pow_three],
      by simp [gaussianI_sq, gaussianI_pow_three],
      by simp [gaussianI_sq, gaussianI_pow_three],
      by simp [gaussianI_sq, gaussianI_pow_three], rfl, rfl⟩

/-- Distinct state-transition pairs in `Fin 4 × Fin 4` produce distinct displacement vectors in
$\mathbb{Z}^3$. -/
theorem injective_statePairStep : Function.Injective statePairStep := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  have h0 : (2 * gaussianI ^ j₁.val + squareCorner k₁.val - squareCorner j₁.val).re =
      (2 * gaussianI ^ j₂.val + squareCorner k₂.val - squareCorner j₂.val).re :=
    congr_fun h 0
  have h1 : (2 * gaussianI ^ j₁.val + squareCorner k₁.val - squareCorner j₁.val).im =
      (2 * gaussianI ^ j₂.val + squareCorner k₂.val - squareCorner j₂.val).im :=
    congr_fun h 1
  have h2 : 4 + (k₁.val : ℤ) - (j₁.val : ℤ) = 4 + (k₂.val : ℤ) - (j₂.val : ℤ) :=
    congr_fun h 2
  fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> fin_cases k₂ <;>
    simp_all [gaussianI_sq, gaussianI_pow_three]

/-- The step set `walkStepFinset` has exact cardinality $16$. -/
@[simp]
theorem card_walkStepFinset : walkStepFinset.card = 16 := by
  rw [walkStepFinset_def, Finset.card_image_of_injective _ injective_statePairStep]
  decide

/-- Every displacement vector in `walkStepFinset` belongs to the bounding box
$\{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$. -/
theorem walkStepFinset_subset_stepBoxFinset : walkStepFinset ⊆ stepBoxFinset := by
  intro v hv
  rw [walkStepFinset_def, Finset.mem_image] at hv
  rcases hv with ⟨⟨j, k⟩, -, rfl⟩
  rw [mem_stepBoxFinset]
  simp only [Finset.mem_Icc, statePairStep]
  obtain ⟨x, y, hx1, hx2, hy1, hy2, hre, him⟩ := step_planar_values j k
  have hj : j.val < 4 := j.isLt
  have hk : k.val < 4 := k.isLt
  refine ⟨?_, ?_, ?_⟩
  · change -2 ≤ (2 * gaussianI ^ j.val + squareCorner k.val - squareCorner j.val).re ∧
      (2 * gaussianI ^ j.val + squareCorner k.val - squareCorner j.val).re ≤ 2
    exact ⟨hre ▸ hx1, hre ▸ hx2⟩
  · change -2 ≤ (2 * gaussianI ^ j.val + squareCorner k.val - squareCorner j.val).im ∧
      (2 * gaussianI ^ j.val + squareCorner k.val - squareCorner j.val).im ≤ 2
    exact ⟨him ▸ hy1, him ▸ hy2⟩
  · change 1 ≤ 4 + (k.val : ℤ) - (j.val : ℤ) ∧ 4 + (k.val : ℤ) - (j.val : ℤ) ≤ 7
    omega

/-- For every $n \in \mathbb{N}$, the successive displacement $P_{n+1} - P_n$ belongs to the
$16$-element set `walkStepFinset`. -/
theorem walkPoint_succ_sub_mem_walkStepFinset (n : ℕ) :
    walkPoint (n + 1) - walkPoint n ∈ walkStepFinset := by
  rw [walkPoint_succ_sub_eq_statePairStep, walkStepFinset_def]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- For every $n \in \mathbb{N}$, the successive displacement $P_{n+1} - P_n$ lies in the step box
$\{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$. -/
theorem walkPoint_succ_sub_mem_stepBoxFinset (n : ℕ) :
    walkPoint (n + 1) - walkPoint n ∈ stepBoxFinset :=
  walkStepFinset_subset_stepBoxFinset (walkPoint_succ_sub_mem_walkStepFinset n)

/-- Coordinatewise bounds for every successive displacement $P_{n+1} - P_n$ of the walk: the first
two coordinates have absolute value at most $2$, and the third coordinate lies between $1$ and $7$.
-/
theorem walkPoint_succ_sub_bounds (n : ℕ) :
    (-2 ≤ (walkPoint (n + 1) - walkPoint n) 0 ∧ (walkPoint (n + 1) - walkPoint n) 0 ≤ 2) ∧
    (-2 ≤ (walkPoint (n + 1) - walkPoint n) 1 ∧ (walkPoint (n + 1) - walkPoint n) 1 ≤ 2) ∧
    (1 ≤ (walkPoint (n + 1) - walkPoint n) 2 ∧ (walkPoint (n + 1) - walkPoint n) 2 ≤ 7) := by
  have h := mem_stepBoxFinset.mp (walkPoint_succ_sub_mem_stepBoxFinset n)
  simpa only [Finset.mem_Icc] using h

/-- The set of successive displacement vectors $\{P_{n+1} - P_n : n \in \mathbb{N}\}$ equals
`walkStepFinset` identically: every one of the sixteen state-transition steps occurs along the walk.
-/
theorem range_walkPoint_succ_sub :
    Set.range (fun n : ℕ ↦ walkPoint (n + 1) - walkPoint n) =
      (walkStepFinset : Set (Fin 3 → ℤ)) := by
  ext v
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨n, rfl⟩
    exact walkPoint_succ_sub_mem_walkStepFinset n
  · intro hv
    rw [walkStepFinset_def, Finset.mem_image] at hv
    rcases hv with ⟨⟨j, k⟩, -, rfl⟩
    obtain ⟨n, hnj, hnk⟩ := exists_walkState_succ_eq j.isLt k.isLt
    refine ⟨n, ?_⟩
    rw [walkPoint_succ_sub_eq_statePairStep]
    congr 1
    ext <;> simp [hnj, hnk]

/-- Exactly sixteen distinct successive displacement vectors occur in the walk $(P_n)_{n \ge 0}$. -/
theorem ncard_range_walkPoint_succ_sub :
    (Set.range (fun n : ℕ ↦ walkPoint (n + 1) - walkPoint n)).ncard = 16 := by
  rw [range_walkPoint_succ_sub, Set.ncard_coe_finset, card_walkStepFinset]

/-! ### 2-adic impossibility lemma and complex-slope non-collinearity proof -/

/-- Two-adic impossibility lemma: if two strictly positive integers $A$ and $B$ have equal $2$-adic
valuations $\nu_2(A) = \nu_2(B)$, then $\nu_2(A + B) \ne \nu_2(A)$ (in fact,
$\nu_2(A + B) \ge \nu_2(A) + 1$ because $A / 2^t$ and $B / 2^t$ are both odd). -/
theorem not_padicValInt_two_add_eq {A B : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hAB : padicValInt 2 A = padicValInt 2 B) :
    padicValInt 2 (A + B) ≠ padicValInt 2 A := by
  let t : ℕ := padicValInt 2 A
  have htA : (2 : ℤ) ^ t ∣ A := padicValInt_dvd (p := 2) A
  have htB : (2 : ℤ) ^ t ∣ B := by
    change ((2 : ℕ) : ℤ) ^ padicValInt 2 A ∣ B
    rw [hAB]
    exact padicValInt_dvd (p := 2) B
  obtain ⟨qA, hqA⟩ := htA
  obtain ⟨qB, hqB⟩ := htB
  have hnotA : ¬ (2 : ℤ) ^ (t + 1) ∣ A := by
    change ¬ ((2 : ℕ) : ℤ) ^ (t + 1) ∣ A
    rw [padicValInt_dvd_iff (p := 2) (t + 1) A]
    change ¬ (A = 0 ∨ t + 1 ≤ t)
    omega
  have hnotB : ¬ (2 : ℤ) ^ (t + 1) ∣ B := by
    change ¬ ((2 : ℕ) : ℤ) ^ (t + 1) ∣ B
    rw [padicValInt_dvd_iff (p := 2) (t + 1) B, ← hAB]
    change ¬ (B = 0 ∨ t + 1 ≤ t)
    omega
  have hqA_odd : ¬ (2 : ℤ) ∣ qA := by
    rintro ⟨r, rfl⟩
    exact hnotA ⟨r, by rw [hqA, pow_succ]; ring⟩
  have hqB_odd : ¬ (2 : ℤ) ∣ qB := by
    rintro ⟨r, rfl⟩
    exact hnotB ⟨r, by rw [hqB, pow_succ]; ring⟩
  have hsum_even : (2 : ℤ) ∣ qA + qB := by
    omega
  obtain ⟨s, hs⟩ := hsum_even
  have hdvd_sum : ((2 : ℕ) : ℤ) ^ (t + 1) ∣ A + B := by
    refine ⟨s, ?_⟩
    push_cast
    rw [hqA, hqB, ← mul_add, hs, pow_succ]
    ring
  have hle : t + 1 ≤ padicValInt 2 (A + B) := by
    rcases (padicValInt_dvd_iff (p := 2) (t + 1) (A + B)).mp hdvd_sum with hzero | hle
    · omega
    · exact hle
  change padicValInt 2 (A + B) ≠ t
  omega

/-- Rational $2$-adic slope valuation identity: for every $m < n$, the rational squared modulus
$|w_n - w_m|^2 / (h_n - h_m)^2$ of the complex chord slope has $2$-adic valuation
$-\nu_2(h_n - h_m)$. -/
theorem padicValRat_two_norm_slope_eq {m n : ℕ} (hmn : m < n) :
    padicValRat 2 (((liftedPlanar n - liftedPlanar m).norm : ℚ) /
        ((walkHeight n - walkHeight m : ℚ) ^ 2)) =
      -(padicValInt 2 (walkHeight n - walkHeight m) : ℤ) := by
  have hnorm_pos : 0 < (liftedPlanar n - liftedPlanar m).norm := norm_liftedPlanar_sub_pos hmn
  have hh_pos : 0 < walkHeight n - walkHeight m := walkHeight_sub_pos hmn
  have hnum_ne : ((liftedPlanar n - liftedPlanar m).norm : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt hnorm_pos
  have hbase_ne : ((walkHeight n - walkHeight m : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt hh_pos
  have hsub_cast : (walkHeight n - walkHeight m : ℚ) = ((walkHeight n - walkHeight m : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [hsub_cast, padicValRat.div hnum_ne (pow_ne_zero 2 hbase_ne),
    padicValRat.pow (p := 2) _ (k := 2), padicValRat.of_int, padicValRat.of_int,
    padicValInt_two_norm_liftedPlanar_sub hmn]
  push_cast
  ring

private lemma chord_complex_slope_eq {W : GaussianInt} {H : ℤ} {r v0 v1 v2 : ℝ}
    (hr_ne : r ≠ 0) (hH : (H : ℝ) = r * v2)
    (hre : (W.re : ℝ) = r * v0) (him : (W.im : ℝ) = r * v1) :
    ((W : ℂ) / (H : ℂ)) = (⟨v0 / v2, v1 / v2⟩ : ℂ) := by
  have hHc_eq : (H : ℂ) = ((H : ℝ) : ℂ) := by norm_cast
  rw [hHc_eq, GaussianInt.toComplex_def]
  apply Complex.ext
  · simp only [Complex.div_ofReal_re, Complex.add_re, Complex.intCast_re,
      Complex.mul_re, Complex.intCast_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      sub_zero, add_zero]
    rw [hre, hH, mul_div_mul_left _ _ hr_ne]
  · simp only [Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im,
      Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, zero_add]
    rw [him, hH, mul_div_mul_left _ _ hr_ne]

private lemma complex_slope_eq_of_collinear {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hcol : Collinear ℝ
      ({castReal3 (walkPoint a), castReal3 (walkPoint b), castReal3 (walkPoint c)} :
        Set (Fin 3 → ℝ))) :
    (((liftedPlanar b - liftedPlanar a : GaussianInt) : ℂ) /
        ((walkHeight b - walkHeight a : ℤ) : ℂ) =
      ((liftedPlanar c - liftedPlanar b : GaussianInt) : ℂ) /
        ((walkHeight c - walkHeight b : ℤ) : ℂ)) ∧
    (((liftedPlanar b - liftedPlanar a : GaussianInt) : ℂ) /
        ((walkHeight b - walkHeight a : ℤ) : ℂ) =
      ((liftedPlanar c - liftedPlanar a : GaussianInt) : ℂ) /
        ((walkHeight c - walkHeight a : ℤ) : ℂ)) := by
  have hmem_a :
      castReal3 (walkPoint a) ∈
        ({castReal3 (walkPoint a), castReal3 (walkPoint b), castReal3 (walkPoint c)} :
          Set (Fin 3 → ℝ)) := by
    simp
  rw [collinear_iff_of_mem hmem_a] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hrb⟩ := hv (castReal3 (walkPoint b)) (by simp)
  obtain ⟨rc, hrc⟩ := hv (castReal3 (walkPoint c)) (by simp)
  have hrb0 : (walkPoint b 0 : ℝ) = rb * v 0 + (walkPoint a 0 : ℝ) := congr_fun hrb 0
  have hrb1 : (walkPoint b 1 : ℝ) = rb * v 1 + (walkPoint a 1 : ℝ) := congr_fun hrb 1
  have hrb2 : (walkPoint b 2 : ℝ) = rb * v 2 + (walkPoint a 2 : ℝ) := congr_fun hrb 2
  have hrc0 : (walkPoint c 0 : ℝ) = rc * v 0 + (walkPoint a 0 : ℝ) := congr_fun hrc 0
  have hrc1 : (walkPoint c 1 : ℝ) = rc * v 1 + (walkPoint a 1 : ℝ) := congr_fun hrc 1
  have hrc2 : (walkPoint c 2 : ℝ) = rc * v 2 + (walkPoint a 2 : ℝ) := congr_fun hrc 2
  simp only [walkPoint_zero_coord, walkPoint_one_coord, walkPoint_two_coord]
    at hrb0 hrb1 hrb2 hrc0 hrc1 hrc2
  set A : ℤ := walkHeight b - walkHeight a
  set B : ℤ := walkHeight c - walkHeight b
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast walkHeight_sub_pos hab
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast walkHeight_sub_pos hbc
  have hA_eq : (A : ℝ) = rb * v 2 := by push_cast [A]; linarith
  have hAC_eq : ((walkHeight c - walkHeight a : ℤ) : ℝ) = rc * v 2 := by push_cast; linarith
  have hB_eq : (B : ℝ) = (rc - rb) * v 2 := by push_cast [B]; linarith
  have hrb_ne : rb ≠ 0 := by intro h0; rw [h0, zero_mul] at hA_eq; linarith
  have hrc_ne : rc ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hAC_eq
    have hAB_pos : (0 : ℝ) < ((walkHeight c - walkHeight a : ℤ) : ℝ) := by
      exact_mod_cast walkHeight_sub_pos (lt_trans hab hbc)
    linarith
  have hrcb_ne : rc - rb ≠ 0 := by intro h0; rw [h0, zero_mul] at hB_eq; linarith
  have hs1 := chord_complex_slope_eq hrb_ne hA_eq
    (W := liftedPlanar b - liftedPlanar a) (v0 := v 0) (v1 := v 1)
    (by rw [Zsqrtd.re_sub, Int.cast_sub]; linarith)
    (by rw [Zsqrtd.im_sub, Int.cast_sub]; linarith)
  have hs2 := chord_complex_slope_eq hrcb_ne hB_eq
    (W := liftedPlanar c - liftedPlanar b) (v0 := v 0) (v1 := v 1)
    (by rw [Zsqrtd.re_sub, Int.cast_sub]; linarith)
    (by rw [Zsqrtd.im_sub, Int.cast_sub]; linarith)
  have hs3 := chord_complex_slope_eq hrc_ne hAC_eq
    (W := liftedPlanar c - liftedPlanar a) (v0 := v 0) (v1 := v 1)
    (by rw [Zsqrtd.re_sub, Int.cast_sub]; linarith)
    (by rw [Zsqrtd.im_sub, Int.cast_sub]; linarith)
  exact ⟨hs1.trans hs2.symm, hs1.trans hs3.symm⟩

private lemma rat_norm_div_sq_eq_normSq (W : GaussianInt) (H : ℤ) :
    (((W.norm : ℚ) / ((H : ℚ) ^ 2) : ℚ) : ℝ) = Complex.normSq ((W : ℂ) / (H : ℂ)) := by
  have hnorm : (W.norm : ℝ) = Complex.normSq (W : ℂ) := GaussianInt.intCast_real_norm W
  have hH : Complex.normSq (H : ℂ) = (H : ℝ) ^ 2 := by
    have hHc : (H : ℂ) = ((H : ℝ) : ℂ) := by norm_cast
    rw [hHc, Complex.normSq_ofReal, sq]
  push_cast
  rw [map_div₀, hnorm, hH]

/-- For any strictly increasing indices $a < b < c$, the points $P_a, P_b, P_c$ are not collinear
in $\mathbb{R}^3$. -/
theorem not_collinear_walkPoint_of_lt {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ¬ Collinear ℝ
      ({castReal3 (walkPoint a), castReal3 (walkPoint b), castReal3 (walkPoint c)} :
        Set (Fin 3 → ℝ)) := by
  intro hcol
  have hac : a < c := lt_trans hab hbc
  obtain ⟨hsl_ab_bc, hsl_ab_ac⟩ := complex_slope_eq_of_collinear hab hbc hcol
  set A : ℤ := walkHeight b - walkHeight a
  set B : ℤ := walkHeight c - walkHeight b
  have hA_pos : 0 < A := walkHeight_sub_pos hab
  have hB_pos : 0 < B := walkHeight_sub_pos hbc
  have hAC_eq : walkHeight c - walkHeight a = A + B := by ring
  have hsq_ab_bc :
      ((liftedPlanar b - liftedPlanar a).norm : ℚ) / ((A : ℚ) ^ 2) =
        ((liftedPlanar c - liftedPlanar b).norm : ℚ) / ((B : ℚ) ^ 2) := by
    apply Rat.cast_injective (α := ℝ)
    rw [rat_norm_div_sq_eq_normSq, rat_norm_div_sq_eq_normSq, hsl_ab_bc]
  have hsq_ab_ac :
      ((liftedPlanar b - liftedPlanar a).norm : ℚ) / ((A : ℚ) ^ 2) =
        ((liftedPlanar c - liftedPlanar a).norm : ℚ) /
          (((walkHeight c - walkHeight a : ℤ) : ℚ) ^ 2) := by
    apply Rat.cast_injective (α := ℝ)
    rw [rat_norm_div_sq_eq_normSq, rat_norm_div_sq_eq_normSq, hsl_ab_ac]
  have hv_ab :
      padicValRat 2 (((liftedPlanar b - liftedPlanar a).norm : ℚ) / ((A : ℚ) ^ 2)) =
        -(padicValInt 2 A : ℤ) := by
    simpa [A] using padicValRat_two_norm_slope_eq hab
  have hv_bc :
      padicValRat 2 (((liftedPlanar c - liftedPlanar b).norm : ℚ) / ((B : ℚ) ^ 2)) =
        -(padicValInt 2 B : ℤ) := by
    simpa [B] using padicValRat_two_norm_slope_eq hbc
  have hv_ac :
      padicValRat 2 (((liftedPlanar c - liftedPlanar a).norm : ℚ) /
          (((walkHeight c - walkHeight a : ℤ) : ℚ) ^ 2)) =
        -(padicValInt 2 (A + B) : ℤ) := by
    have h := padicValRat_two_norm_slope_eq hac
    have hcast : (walkHeight c - walkHeight a : ℚ) = ((walkHeight c - walkHeight a : ℤ) : ℚ) := by
      push_cast
      rfl
    rw [← hcast, h, hAC_eq]
  have hval_AB : padicValInt 2 A = padicValInt 2 B := by
    have h1 := congr_arg (padicValRat 2) hsq_ab_bc
    rw [hv_ab, hv_bc] at h1
    omega
  have hval_sum : padicValInt 2 (A + B) = padicValInt 2 A := by
    have h2 := congr_arg (padicValRat 2) hsq_ab_ac
    rw [hv_ab, hv_ac] at h2
    omega
  exact not_padicValInt_two_add_eq hA_pos hB_pos hval_AB hval_sum

private lemma exists_strict_order_triple {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ ({i, j, k} : Set ℕ) = {a, b, c} := by
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · exact ⟨i, j, k, hij', hjk', rfl⟩
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · refine ⟨i, k, j, hik', hkj', ?_⟩
        ext x; simp; tauto
      · refine ⟨k, i, j, hki', hij', ?_⟩
        ext x; simp; tauto
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · refine ⟨j, i, k, hji', hik', ?_⟩
      ext x; simp; tauto
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · refine ⟨j, k, i, hjk', hki', ?_⟩
        ext x; simp; tauto
      · refine ⟨k, j, i, hkj', hji', ?_⟩
        ext x; simp; tauto

/-- No three distinct vertices $P_i, P_j, P_k$ of the walk are collinear in $\mathbb{R}^3$. -/
theorem not_collinear_walkPoint {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ
      ({castReal3 (walkPoint i), castReal3 (walkPoint j), castReal3 (walkPoint k)} :
        Set (Fin 3 → ℝ)) := by
  obtain ⟨a, b, c, hab, hbc, hset⟩ := exists_strict_order_triple hij hik hjk
  have himg :
      ({castReal3 (walkPoint i), castReal3 (walkPoint j), castReal3 (walkPoint k)} :
          Set (Fin 3 → ℝ)) =
        {castReal3 (walkPoint a), castReal3 (walkPoint b), castReal3 (walkPoint c)} := by
    have h1 := congr_arg (Set.image (castReal3 ∘ walkPoint)) hset
    simpa only [Set.image_insert_eq, Set.image_singleton, Function.comp_apply] using h1
  rw [himg]
  exact not_collinear_walkPoint_of_lt hab hbc

/-- No three distinct vertices $P_i, P_j, P_k$ of the walk are collinear in $\mathbb{Q}^3$. -/
theorem not_collinear_rat_walkPoint {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℚ
      ({castRat3 (walkPoint i), castRat3 (walkPoint j), castRat3 (walkPoint k)} :
        Set (Fin 3 → ℚ)) := by
  intro hcol
  apply not_collinear_walkPoint hij hik hjk
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p₀, v, hv⟩ := hcol
  refine ⟨fun m ↦ (p₀ m : ℝ), fun m ↦ (v m : ℝ), ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨r, hr⟩ := hv (castRat3 (walkPoint i)) (by simp)
    refine ⟨(r : ℝ), ?_⟩
    ext m
    have hm := congr_fun hr m
    simpa [castRat3_apply, castReal3_apply] using congr_arg (Rat.cast (K := ℝ)) hm
  · obtain ⟨r, hr⟩ := hv (castRat3 (walkPoint j)) (by simp)
    refine ⟨(r : ℝ), ?_⟩
    ext m
    have hm := congr_fun hr m
    simpa [castRat3_apply, castReal3_apply] using congr_arg (Rat.cast (K := ℝ)) hm
  · obtain ⟨r, hr⟩ := hv (castRat3 (walkPoint k)) (by simp)
    refine ⟨(r : ℝ), ?_⟩
    ext m
    have hm := congr_fun hr m
    simpa [castRat3_apply, castReal3_apply] using congr_arg (Rat.cast (K := ℝ)) hm

/-- No three distinct vertices $P_i, P_j, P_k$ of the walk are collinear in three-dimensional
Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_collinear_euclidean_walkPoint {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ
      ({castEuclidean3 (walkPoint i), castEuclidean3 (walkPoint j),
          castEuclidean3 (walkPoint k)} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  have heuc :
      ({castEuclidean3 (walkPoint i), castEuclidean3 (walkPoint j),
          castEuclidean3 (walkPoint k)} : Set (EuclideanSpace ℝ (Fin 3))) =
        castEuclidean3 '' {walkPoint i, walkPoint j, walkPoint k} := by
    simp [Set.image_insert_eq]
  have hreal :
      castReal3 '' ({walkPoint i, walkPoint j, walkPoint k} : Set (Fin 3 → ℤ)) =
        {castReal3 (walkPoint i), castReal3 (walkPoint j), castReal3 (walkPoint k)} := by
    simp [Set.image_insert_eq]
  rw [heuc, collinear_image_castEuclidean3_iff, hreal]
  exact not_collinear_walkPoint hij hik hjk

/-- Any injective triple of indices defines three affinely independent walk vertices in
$\mathbb{R}^3$. -/
theorem affineIndependent_walkPoint_triple {t : Fin 3 → ℕ} (ht : Function.Injective t) :
    AffineIndependent ℝ (fun i ↦ castReal3 (walkPoint (t i))) := by
  rw [affineIndependent_iff_not_collinear_of_ne (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)]
  exact not_collinear_walkPoint (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide))

/-- Every collinear subset of the walk's vertex set in $\mathbb{R}^3$ has extended cardinality at
most $2$; equivalently, no line in $\mathbb{R}^3$ contains three or more vertices of the walk. -/
theorem encard_le_two_of_subset_range_walkPoint_of_collinear {s : Set (Fin 3 → ℝ)}
    (hs : s ⊆ Set.range (castReal3 ∘ walkPoint)) (hcol : Collinear ℝ s) :
    s.encard ≤ 2 := by
  by_contra hgt
  have hlt : (2 : ℕ∞) < s.encard := lt_of_not_ge hgt
  have h3 : ((3 : ℕ) : ℕ∞) ≤ s.encard := by
    cases hs_card : s.encard with
    | top => exact le_top
    | coe n =>
      rw [hs_card] at hlt
      exact ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp hlt)
  obtain ⟨f, hf_mem, hf_inj⟩ := (Set.le_encard_iff_exists_fin_injective s 3).mp h3
  obtain ⟨i, hi⟩ := hs (hf_mem 0)
  obtain ⟨j, hj⟩ := hs (hf_mem 1)
  obtain ⟨k, hk⟩ := hs (hf_mem 2)
  have hi' : castReal3 (walkPoint i) = f 0 := hi
  have hj' : castReal3 (walkPoint j) = f 1 := hj
  have hk' : castReal3 (walkPoint k) = f 2 := hk
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (hf_inj (hi'.symm.trans hj')) (by decide)
  have hik : i ≠ k := by
    rintro rfl
    exact absurd (hf_inj (hi'.symm.trans hk')) (by decide)
  have hjk : j ≠ k := by
    rintro rfl
    exact absurd (hf_inj (hj'.symm.trans hk')) (by decide)
  have hsub :
      ({castReal3 (walkPoint i), castReal3 (walkPoint j), castReal3 (walkPoint k)} :
          Set (Fin 3 → ℝ)) ⊆ s := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hi' ▸ hf_mem 0
    · exact hj' ▸ hf_mem 1
    · exact hk' ▸ hf_mem 2
  exact not_collinear_walkPoint hij hik hjk (hcol.subset hsub)

/-! ### Main theorems on the infinite collinear-free $\mathbb{Z}^3$-walk -/

/-- Complete property bundle for the explicit sequence `walkPoint` in $\mathbb{Z}^3$: the vertices
are pairwise distinct, no three distinct vertices are collinear in $\mathbb{R}^3$, every step lies
in $\{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$, and the set of successive displacement
vectors is finite of exact cardinality $16$. -/
theorem walkPoint_no_collinear_triple_and_sixteen_steps :
    Function.Injective walkPoint ∧
    (∀ ⦃i j k : ℕ⦄, i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ
        ({castReal3 (walkPoint i), castReal3 (walkPoint j), castReal3 (walkPoint k)} :
          Set (Fin 3 → ℝ))) ∧
    (∀ n : ℕ,
      (walkPoint (n + 1) - walkPoint n) 0 ∈ Finset.Icc (-2 : ℤ) 2 ∧
      (walkPoint (n + 1) - walkPoint n) 1 ∈ Finset.Icc (-2 : ℤ) 2 ∧
      (walkPoint (n + 1) - walkPoint n) 2 ∈ Finset.Icc (1 : ℤ) 7) ∧
    (Set.range (fun n : ℕ ↦ walkPoint (n + 1) - walkPoint n)).Finite ∧
    (Set.range (fun n : ℕ ↦ walkPoint (n + 1) - walkPoint n)).ncard = 16 := by
  refine ⟨injective_walkPoint, fun _ _ _ hij hik hjk ↦ not_collinear_walkPoint hij hik hjk,
    fun n ↦ mem_stepBoxFinset.mp (walkPoint_succ_sub_mem_stepBoxFinset n), ?_,
    ncard_range_walkPoint_succ_sub⟩
  rw [range_walkPoint_succ_sub]
  exact walkStepFinset.finite_toSet

/-- There exists an infinite sequence $(P_n)_{n \ge 0}$ of distinct points in $\mathbb{Z}^3$ with no
three collinear terms in $\mathbb{R}^3$, satisfying
$P_{n+1} - P_n \in \{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$ for all $n \ge 0$, in which
exactly sixteen successive displacement vectors occur. -/
theorem exists_infinite_walk_no_collinear_triple :
    ∃ P : ℕ → Fin 3 → ℤ,
      Function.Injective P ∧
      (∀ ⦃i j k : ℕ⦄, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({castReal3 (P i), castReal3 (P j), castReal3 (P k)} : Set (Fin 3 → ℝ))) ∧
      (∀ n : ℕ,
        (P (n + 1) - P n) 0 ∈ Finset.Icc (-2 : ℤ) 2 ∧
        (P (n + 1) - P n) 1 ∈ Finset.Icc (-2 : ℤ) 2 ∧
        (P (n + 1) - P n) 2 ∈ Finset.Icc (1 : ℤ) 7) ∧
      (Set.range (fun n : ℕ ↦ P (n + 1) - P n)).Finite ∧
      (Set.range (fun n : ℕ ↦ P (n + 1) - P n)).ncard = 16 := by
  exact ⟨walkPoint, walkPoint_no_collinear_triple_and_sixteen_steps⟩

/-- Euclidean-space counterpart of `exists_infinite_walk_no_collinear_triple`: there exists an
infinite sequence $(P_n)_{n \ge 0}$ of distinct points in $\mathbb{Z}^3$ with no three collinear
terms in `EuclideanSpace ℝ (Fin 3)`, satisfying
$P_{n+1} - P_n \in \{-2, -1, 0, 1, 2\}^2 \times \{1, 2, \dots, 7\}$ for all $n \ge 0$, in which
exactly sixteen successive displacement vectors occur. -/
theorem exists_infinite_euclidean_walk_no_collinear_triple :
    ∃ P : ℕ → Fin 3 → ℤ,
      Function.Injective P ∧
      (∀ ⦃i j k : ℕ⦄, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ
          ({castEuclidean3 (P i), castEuclidean3 (P j), castEuclidean3 (P k)} :
            Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ n : ℕ,
        (P (n + 1) - P n) 0 ∈ Finset.Icc (-2 : ℤ) 2 ∧
        (P (n + 1) - P n) 1 ∈ Finset.Icc (-2 : ℤ) 2 ∧
        (P (n + 1) - P n) 2 ∈ Finset.Icc (1 : ℤ) 7) ∧
      (Set.range (fun n : ℕ ↦ P (n + 1) - P n)).Finite ∧
      (Set.range (fun n : ℕ ↦ P (n + 1) - P n)).ncard = 16 := by
  obtain ⟨hinj, _, hbox, hfin, hncard⟩ := walkPoint_no_collinear_triple_and_sixteen_steps
  exact ⟨walkPoint, hinj, fun _ _ _ hij hik hjk ↦ not_collinear_euclidean_walkPoint hij hik hjk,
    hbox, hfin, hncard⟩

end Papers.arxiv_2609_01766
