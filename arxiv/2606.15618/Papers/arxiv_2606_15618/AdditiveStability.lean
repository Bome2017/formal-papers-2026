module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chang, Hong Liu, Miao Liu, "A sharp
   $p$-biased product bound for $r$-cross-intersecting families", arXiv:2606.15618 (v1),
   https://arxiv.org/abs/2606.15618v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BiasedFKN
public import PaperLib.Combinatorics.SetFamily.CrossIntersectingTuple

/-!
# Critical-Bias Additive Stability for Cross-Intersecting Families

This module formalizes the Fourier-analytic critical-bias additive stability theory for
$r$-cross-intersecting set families at $p_* = (r - 1) / r$:

1. **Monotone biased Friedgut–Kalai–Naor theorem and Alexander-dual partition covering**:
   upward-closed families with small degree-$\ge 2$ biased Fourier tail lie close in
   symmetric-difference measure to $\emptyset$, $\mathcal{P}(X)$, or a principal star, and
   the Alexander duals $\mathcal{B}_i = \mathcal{A}_i^*$ of upward-closed $r$-cross-intersecting
   families are upward closed, invert the critical bias $(r - 1) / r \mapsto 1 / r$, and intersect
   every ordered $r$-partition of $X$.
2. **Uniform $r$-coloring characters, orthogonality, and Gram-matrix block bound**:
   single-coordinate $(1 / r)$-biased characters `coloringCoordChar` and product characters
   `coloringBasis` satisfy exact first and second moments, distinct-support orthogonality, and
   the uniform quadratic-form lower bound $\frac{r(r - 2)}{(r - 1)^2} \sum_i c_i^2$ for all
   subsets $S \subseteq X$ of cardinality $|S| \ge 2$ when $r \ge 3$.
3. **Critical-bias additive stability and balanced star stability**:
   when $r \ge 3$ and $\sum_i \mu_{(r - 1)/r}(\mathcal{A}_i) \ge r - 1 - \eta$ for sufficiently
   small $\eta > 0$, either all $\mathcal{A}_i$ lie within $O_r(\eta)$ of a common principal star,
   or a unique family has measure $O_r(\eta)$ while all remaining $r - 1$ families have measure
   at least $1 - O_r(\eta)$; under the balanced measure condition
   $|\mu_{p_*}(\mathcal{A}_i) - p_*| \le \frac{1}{4 r}$, the degenerate alternative is ruled out.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_15618.biased_fkn_monotone`
- `Papers.arxiv_2606_15618.dual_family_covering`,
  `Papers.arxiv_2606_15618.dual_family_properties`
- `Papers.arxiv_2606_15618.coloringCoordChar`,
  `Papers.arxiv_2606_15618.coloringBasis`,
  `Papers.arxiv_2606_15618.coloringBasis_eq_pBiasedBasis_colorClass`,
  `Papers.arxiv_2606_15618.coloringCoordChar_expect_eq_zero`,
  `Papers.arxiv_2606_15618.coloringCoordChar_expect_sq_eq_one`,
  `Papers.arxiv_2606_15618.coloringCoordChar_expect_mul_of_ne`,
  `Papers.arxiv_2606_15618.coloringBasis_orthog_of_ne`,
  `Papers.arxiv_2606_15618.coloringBasis_gram_entry`,
  `Papers.arxiv_2606_15618.coloringBasis_gram_quadForm_ge`
- `Papers.arxiv_2606_15618.additiveStabilityEta`,
  `Papers.arxiv_2606_15618.additiveStabilityEta_pos`,
  `Papers.arxiv_2606_15618.additiveStabilityConst`,
  `Papers.arxiv_2606_15618.additiveStabilityConst_pos`,
  `Papers.arxiv_2606_15618.additiveStabilityConst_mul_eta_le_one_third`,
  `Papers.arxiv_2606_15618.critical_additive_stability`,
  `Papers.arxiv_2606_15618.balanced_critical_additive_stability`

## Source correspondence

`arXiv:2606.15618v1` (`cross-int-Jun12.tex`):

- Theorem 2.1 (`\label{lem:biased-FKN}`, lines 321–325): `biased_fkn_monotone`.
- Lemma 4.1 (`\label{lem:dual-family}`, lines 502–523): `dual_family_covering`,
  `dual_family_properties`.
- Section 4.2, Claim 4.2 (lines 558–561), Claim 4.3 (lines 563–569), and Gram-matrix eigenvalue
  bound (lines 583–595): `coloringCoordChar`, `coloringBasis`,
  `coloringBasis_eq_pBiasedBasis_colorClass`, `coloringCoordChar_expect_eq_zero`,
  `coloringCoordChar_expect_sq_eq_one`, `coloringCoordChar_expect_mul_of_ne`,
  `coloringBasis_orthog_of_ne`, `coloringBasis_gram_entry`, `coloringBasis_gram_quadForm_ge`.
- Theorem 1.3 (`\label{lem:q-stability-r}`, lines 189–198; proof lines 531–648):
  `additiveStabilityEta`, `additiveStabilityEta_pos`, `additiveStabilityConst`,
  `additiveStabilityConst_pos`, `additiveStabilityConst_mul_eta_le_one_third`,
  `critical_additive_stability`.
- Corollary 4.4 (`\label{cor:q-stability-balanced-r}`, lines 651–661):
  `balanced_critical_additive_stability`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_15618

open BooleanFunction GlobalHypercontractivity
open scoped symmDiff

/-! ### 1. Monotone Biased Friedgut–Kalai–Naor Theorem and Dual-Family Covering -/

/-- Monotone $p$-biased Friedgut–Kalai–Naor stability: every upward-closed set family
$\mathcal{F} \subseteq \mathcal{P}(X)$ with degree-$\ge 2$ $p$-biased Fourier tail at most
$\varepsilon$ lies within $\mu_p$-symmetric difference `monotoneBiasedFKNConst p * ε` of
$\emptyset$, $\mathcal{P}(X)$, or a principal star $\mathcal{S}_j$. -/
theorem biased_fkn_monotone {X : Type*} [Fintype X] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {ε : ℝ} (hε : pBiasedFourierTail p ℱ ≤ ε) :
    ∃ ℋ : Set (Finset X),
      (ℋ = ∅ ∨ ℋ = Set.univ ∨ ∃ j : X, ℋ = principalStar j) ∧
      pBiasedMeasure p (ℱ ∆ ℋ) ≤ monotoneBiasedFKNConst p * ε :=
  exists_star_or_const_of_isUpperSet_pBiasedFourierTail_le hp0 hp1 hℱ hε

/-- Covering property of Alexander dual families: if $\mathcal{A}$ is an $r$-cross-intersecting
tuple on $X$ and $P_1, \dots, P_r \subseteq X$ cover $X$, then $P_i \in \mathcal{A}_i^*$ for some
index $i$. -/
theorem dual_family_covering {X : Type*} [Fintype X] {r : ℕ} {𝒜 : Fin r → Set (Finset X)}
    (hCross : Set.IsCrossIntersectingTuple 𝒜) {P : Fin r → Finset X}
    (hCov : ∀ x : X, ∃ i, x ∈ P i) :
    ∃ i, P i ∈ dualFamily (𝒜 i) :=
  exists_mem_dualFamily_of_isCrossIntersectingTuple hCross hCov

/-- Structural properties of the Alexander dual tuple $\mathcal{B}_i = \mathcal{A}_i^*$ of an
upward-closed $r$-cross-intersecting tuple ($r \ge 2$):
(i) each $\mathcal{B}_i$ is upward closed;
(ii) $\mu_{1/r}(\mathcal{B}_i) = 1 - \mu_{(r - 1)/r}(\mathcal{A}_i)$ for every $i$; and
(iii) every ordered $r$-partition $P$ of $X$ into pairwise disjoint, possibly empty parts satisfies
$P_i \in \mathcal{B}_i$ for at least one index $i$. -/
theorem dual_family_properties {X : Type*} [Fintype X] {r : ℕ} (hr : 2 ≤ r)
    {𝒜 : Fin r → Set (Finset X)} (hUp : ∀ i, IsUpperSet (𝒜 i))
    (hCross : Set.IsCrossIntersectingTuple 𝒜) :
    (∀ i, IsUpperSet (dualFamily (𝒜 i))) ∧
    (∀ i, pBiasedMeasure (1 / (r : ℝ)) (dualFamily (𝒜 i)) =
      1 - pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i)) ∧
    (∀ P : Fin r → Finset X,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
      (∀ x : X, ∃ i, x ∈ P i) →
      ∃ i, P i ∈ dualFamily (𝒜 i)) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun i ↦ isUpperSet_dualFamily (hUp i), fun i ↦ ?_, fun P _hDisj hCov ↦ ?_⟩
  · rw [pBiasedMeasure_dualFamily, show 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) by
      rw [sub_div, div_self hr0]]
  · exact dual_family_covering hCross hCov

/-! ### 2. Coloring Characters, Orthogonality, and Gram-Matrix Quadratic-Form Bound -/

/-- Normalized single-coordinate $(1 / r)$-biased character
$u_i(y) = \frac{\mathbf{1}_{y = i} - 1 / r}{\sqrt{(1 / r)(1 - 1 / r)}}$ for color $i$ evaluated at
$y \in \mathrm{Fin}\, r$. -/
def coloringCoordChar {r : ℕ} (i y : Fin r) : ℝ :=
  ((if y = i then (1 : ℝ) else 0) - 1 / (r : ℝ)) /
    Real.sqrt ((1 / (r : ℝ)) * (1 - 1 / (r : ℝ)))

/-- Unapplied definitional equality for `coloringCoordChar`. -/
theorem coloringCoordChar_def {r : ℕ} :
    coloringCoordChar (r := r) = fun i y ↦
      ((if y = i then (1 : ℝ) else 0) - 1 / (r : ℝ)) /
        Real.sqrt ((1 / (r : ℝ)) * (1 - 1 / (r : ℝ))) := by rfl

/-- Evaluation formula for `coloringCoordChar`. -/
@[simp, grind =]
theorem coloringCoordChar_apply (r : ℕ) (i y : Fin r) :
    coloringCoordChar i y =
      ((if y = i then (1 : ℝ) else 0) - 1 / (r : ℝ)) /
        Real.sqrt ((1 / (r : ℝ)) * (1 - 1 / (r : ℝ))) := by rfl

/-- Product character $u_i^S(x) = \prod_{a \in S} u_i(x_a)$ over a subset $S \subseteq X$ of
coordinates for an $r$-coloring $x : X \to \mathrm{Fin}\, r$. -/
def coloringBasis {X : Type*} {r : ℕ} (i : Fin r) (S : Finset X) (x : X → Fin r) : ℝ :=
  ∏ a ∈ S, coloringCoordChar i (x a)

/-- Unapplied definitional equality for `coloringBasis`. -/
theorem coloringBasis_def {X : Type*} {r : ℕ} :
    coloringBasis (X := X) (r := r) = fun i S x ↦ ∏ a ∈ S, coloringCoordChar i (x a) := by rfl

/-- Evaluation formula for `coloringBasis`. -/
theorem coloringBasis_apply {X : Type*} {r : ℕ} (i : Fin r) (S : Finset X) (x : X → Fin r) :
    coloringBasis i S x = ∏ a ∈ S, coloringCoordChar i (x a) := by rfl

/-- The empty-support product character `coloringBasis i ∅ x` is identically $1$. -/
@[simp, grind =]
theorem coloringBasis_empty {X : Type*} {r : ℕ} (i : Fin r) (x : X → Fin r) :
    coloringBasis i (∅ : Finset X) x = 1 := by rfl

/-- Singleton-support evaluation of `coloringBasis`. -/
@[simp, grind =]
theorem coloringBasis_singleton {X : Type*} {r : ℕ} (i : Fin r) (a : X) (x : X → Fin r) :
    coloringBasis i ({a} : Finset X) x = coloringCoordChar i (x a) :=
  Finset.prod_singleton _ _

/-- Compatibility between `coloringBasis` on $r$-colorings and the $(1 / r)$-biased Boolean
Fourier basis evaluated on `colorClass x i`. -/
theorem coloringBasis_eq_pBiasedBasis_colorClass {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} (i : Fin r) (S : Finset X) (x : X → Fin r) :
    coloringBasis i S x = pBiasedBasis (1 / (r : ℝ)) S (colorClass x i) := by
  classical
  rw [coloringBasis_apply, pBiasedBasis_def]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [coloringCoordChar_apply, pBiasedChar_def]
  congr 2
  by_cases h : x a = i <;> simp [h]

/-- Mean-zero property of the single-coordinate coloring character over $y \in \mathrm{Fin}\, r$. -/
theorem coloringCoordChar_expect_eq_zero {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    (∑ y : Fin r, coloringCoordChar i y) = 0 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [coloringCoordChar_apply, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hrr : (r : ℝ) * 1 * (r : ℝ)⁻¹ = 1 := by field_simp [hr0]
  rw [hrr, sub_self, zero_mul]

/-- Unit second moment $\mathbb{E}_{y \sim [r]}[u_i(y)^2] = 1$ for $r \ge 2$. -/
theorem coloringCoordChar_expect_sq_eq_one {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    (1 / (r : ℝ)) * (∑ y : Fin r, (coloringCoordChar i y) ^ 2) = 1 := by
  set p : ℝ := 1 / (r : ℝ)
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrGt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  have hp0 : 0 < p := div_pos zero_lt_one hrPos
  have hp1 : p < 1 := (div_lt_one hrPos).mpr hrGt1
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) := Real.sq_sqrt hlam.le
  have hTerm : ∀ y : Fin r, (coloringCoordChar i y) ^ 2 =
      ((if y = i then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2) / (p * (1 - p)) := fun y ↦ by
    rw [coloringCoordChar_apply, show (1 / (r : ℝ)) = p from rfl, div_pow, hsq]
    by_cases hy : y = i <;> simp [hy]
    ring
  simp only [hTerm, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hrp : (r : ℝ) * p = 1 := mul_one_div_cancel hrPos.ne'
  have hnum : (1 * (1 - 2 * p) + (r : ℝ) * p ^ 2) = 1 - p := by
    calc 1 * (1 - 2 * p) + (r : ℝ) * p ^ 2
        = 1 - 2 * p + ((r : ℝ) * p) * p := by ring
      _ = 1 - p := by rw [hrp]; ring
  rw [hnum]
  have h1pNe : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp [hp0.ne', h1pNe]

/-- Off-diagonal correlation $\mathbb{E}_{y \sim [r]}[u_i(y)\, u_j(y)] = -\frac{1}{r - 1}$ for
distinct colors $i \ne j$ and $r \ge 2$. -/
theorem coloringCoordChar_expect_mul_of_ne {r : ℕ} (hr : 2 ≤ r) {i j : Fin r} (hij : i ≠ j) :
    (1 / (r : ℝ)) * (∑ y : Fin r, coloringCoordChar i y * coloringCoordChar j y) =
      -1 / ((r : ℝ) - 1) := by
  set p : ℝ := 1 / (r : ℝ)
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrGt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  have hp0 : 0 < p := div_pos zero_lt_one hrPos
  have hp1 : p < 1 := (div_lt_one hrPos).mpr hrGt1
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsq : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
    Real.mul_self_sqrt hlam.le
  have hTerm : ∀ y : Fin r, coloringCoordChar i y * coloringCoordChar j y =
      (-((if y = i then (1 : ℝ) else 0) * p) -
        (if y = j then (1 : ℝ) else 0) * p + p ^ 2) / (p * (1 - p)) := fun y ↦ by
    rw [coloringCoordChar_apply, coloringCoordChar_apply, show (1 / (r : ℝ)) = p from rfl,
      div_mul_div_comm, hsq]
    by_cases hyi : y = i
    · subst hyi; simp [hij]; ring
    · by_cases hyj : y = j
      · subst hyj; simp [hij.symm]; ring
      · simp [hyi, hyj]; ring
  simp only [hTerm, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrp : (r : ℝ) * p = 1 := mul_one_div_cancel hrPos.ne'
  have hr1Ne : (r : ℝ) - 1 ≠ 0 := by linarith
  have h1pNe : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hSumEq : (∑ x : Fin r, -((if x = i then 1 else 0) * p)) = -p := by
    simp [Finset.sum_ite_eq']
  rw [hSumEq]
  have hnum' : -p - 1 * p + (r : ℝ) * p ^ 2 = -p := by
    calc -p - 1 * p + (r : ℝ) * p ^ 2
        = -2 * p + ((r : ℝ) * p) * p := by ring
      _ = -p := by rw [hrp]; ring
  rw [hnum']
  dsimp [p]
  field_simp [hrPos.ne', hr1Ne, h1pNe]

private lemma sum_coloringBasis_mul_eq_prod {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (i j : Fin r) (S T : Finset X) :
    (∑ x : X → Fin r, coloringBasis i S x * coloringBasis j T x) =
      ∏ a : X, ∑ y : Fin r,
        (if a ∈ S then coloringCoordChar i y else 1) *
          (if a ∈ T then coloringCoordChar j y else 1) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_mul_distrib, coloringBasis_apply, coloringBasis_apply]
  congr 1 <;> simp

/-- Orthogonality of product coloring characters on distinct subsets $S \ne T$ for $r \ge 2$. -/
theorem coloringBasis_orthog_of_ne {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} (hr : 2 ≤ r)
    {S T : Finset X} (hST : S ≠ T) (i j : Fin r) :
    (∑ x : X → Fin r, coloringBasis i S x * coloringBasis j T x) = 0 := by
  rw [sum_coloringBasis_mul_eq_prod]
  have hex : ∃ a : X, (a ∈ S ∧ a ∉ T) ∨ (a ∉ S ∧ a ∈ T) := by
    by_contra! h
    exact hST (Finset.ext fun a ↦ ⟨(h a).1, not_imp_not.mp (h a).2⟩)
  obtain ⟨a, ha | ha⟩ := hex
  · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp only [ha.1, ha.2, ↓reduceIte, mul_one]
    exact coloringCoordChar_expect_eq_zero hr i
  · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp only [ha.1, ha.2, ↓reduceIte, one_mul]
    exact coloringCoordChar_expect_eq_zero hr j

/-- Exact Gram-matrix entries of `{coloringBasis i S}_{i : Fin r}` under the uniform distribution
on $X \to \mathrm{Fin}\, r$ ($r \ge 2$): $1$ on the diagonal and $(-1 / (r - 1))^{|S|}$ off the
diagonal. -/
theorem coloringBasis_gram_entry {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} (hr : 2 ≤ r)
    (S : Finset X) (i j : Fin r) :
    (1 / (r : ℝ) ^ Fintype.card X) *
        (∑ x : X → Fin r, coloringBasis i S x * coloringBasis j S x) =
      if i = j then 1 else (-1 / ((r : ℝ) - 1)) ^ S.card := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_coloringBasis_mul_eq_prod, one_div, ← inv_pow,
    show ((r : ℝ)⁻¹) ^ Fintype.card X = ∏ _a : X, (1 / (r : ℝ)) by simp [one_div],
    ← Finset.prod_mul_distrib]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    by_cases ha : a ∈ S
    · simpa [ha, sq] using coloringCoordChar_expect_sq_eq_one hr i
    · simp [ha, hr0]
  · simp only [hij, ↓reduceIte]
    have hFac : ∀ a : X,
        (1 / (r : ℝ)) * (∑ y : Fin r,
          (if a ∈ S then coloringCoordChar i y else 1) *
            (if a ∈ S then coloringCoordChar j y else 1)) =
        if a ∈ S then -1 / ((r : ℝ) - 1) else 1 := fun a ↦ by
      by_cases ha : a ∈ S
      · simpa [ha] using coloringCoordChar_expect_mul_of_ne hr hij
      · simp [ha, hr0]
    simp_rw [hFac]
    simp [div_pow]

private lemma sq_sum_le_card_mul_sum_sq {r : ℕ} (c : Fin r → ℝ) :
    (∑ i : Fin r, c i) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (c i) ^ 2 := by
  have hNonneg : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (c i - c j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hExpand : (∑ i : Fin r, ∑ j : Fin r, (c i - c j) ^ 2) =
      2 * ((r : ℝ) * ∑ i : Fin r, (c i) ^ 2) - 2 * (∑ i : Fin r, c i) ^ 2 := by
    have hRow : ∀ i : Fin r, (∑ j : Fin r, (c i - c j) ^ 2) =
        (r : ℝ) * (c i) ^ 2 - 2 * c i * (∑ j : Fin r, c j) + ∑ j : Fin r, (c j) ^ 2 := fun i ↦ by
      calc (∑ j : Fin r, (c i - c j) ^ 2)
          = ∑ j : Fin r, ((c i) ^ 2 - 2 * c i * c j + (c j) ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (r : ℝ) * (c i) ^ 2 - 2 * c i * (∑ j : Fin r, c j) + ∑ j : Fin r, (c j) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [hRow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- Uniform Gram-matrix quadratic-form lower bound: for $r \ge 3$, every $S \subseteq X$ with
$|S| \ge 2$, and any real vector $c : \mathrm{Fin}\, r \to \mathbb{R}$,
$\mathbb{E}_{x \sim [r]^X}\!\left[(\sum_i c_i\, u_i^S(x))^2\right] \ge
\frac{r(r - 2)}{(r - 1)^2} \sum_i c_i^2$. -/
theorem coloringBasis_gram_quadForm_ge {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hr : 3 ≤ r) {S : Finset X} (hS : 2 ≤ S.card) (c : Fin r → ℝ) :
    ((r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ 2) * (∑ i : Fin r, (c i) ^ 2) ≤
      (1 / (r : ℝ) ^ Fintype.card X) *
        ∑ x : X → Fin r, (∑ i : Fin r, c i * coloringBasis i S x) ^ 2 := by
  have hr2 : 2 ≤ r := by omega
  set m : ℝ := (r : ℝ) - 1
  have hmGe2 : (2 : ℝ) ≤ m := by
    dsimp [m]
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmPos : 0 < m := by linarith
  set ρ : ℝ := (-1 / m) ^ S.card
  have hQuadEq : (1 / (r : ℝ) ^ Fintype.card X) *
        (∑ x : X → Fin r, (∑ i : Fin r, c i * coloringBasis i S x) ^ 2) =
      (1 - ρ) * (∑ i : Fin r, (c i) ^ 2) + ρ * (∑ i : Fin r, c i) ^ 2 := by
    have hSq : ∀ x : X → Fin r, (∑ i : Fin r, c i * coloringBasis i S x) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r,
          (c i * c j) * (coloringBasis i S x * coloringBasis j S x) := fun x ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [hSq]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hInner : ∀ i : Fin r,
        (1 / (r : ℝ) ^ Fintype.card X) *
          (∑ x : X → Fin r, ∑ j : Fin r,
            (c i * c j) * (coloringBasis i S x * coloringBasis j S x)) =
        ∑ j : Fin r, (c i * c j) * (if i = j then (1 : ℝ) else ρ) := fun i ↦ by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (r : ℝ) ^ Fintype.card X), mul_assoc,
        coloringBasis_gram_entry hr2 S i j]
    simp only [hInner]
    have hSplit : ∀ i j : Fin r,
        (c i * c j) * (if i = j then (1 : ℝ) else ρ) =
          (1 - ρ) * (if i = j then (c i) ^ 2 else 0) + ρ * (c i * c j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte]; ring
    simp only [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul]
    ring
  rw [hQuadEq]
  have hr1Ne : (r : ℝ) - 1 ≠ 0 := by linarith
  have hTarget : (r : ℝ) * ((r : ℝ) - 2) / m ^ 2 = 1 - 1 / m ^ 2 := by
    dsimp [m]; field_simp [hr1Ne]; ring
  rw [hTarget]
  have hSumSqNonneg : 0 ≤ ∑ i : Fin r, (c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hInvGe0 : 0 ≤ 1 / m := by positivity
  have hInvLe1 : 1 / m ≤ 1 := (div_le_one hmPos).mpr (by linarith)
  rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    have hρEq : ρ = (1 / m ^ 2) ^ k := by
      dsimp [ρ]; rw [hk, ← two_mul, pow_mul]; congr 1; ring_nf
    have hρNonneg : 0 ≤ ρ := by rw [hρEq]; positivity
    have hρLe : ρ ≤ 1 / m ^ 2 := by
      rw [hρEq]
      calc (1 / m ^ 2) ^ k ≤ (1 / m ^ 2) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; nlinarith) hk1
        _ = 1 / m ^ 2 := pow_one _
    have h1 : (1 - 1 / m ^ 2) * (∑ i : Fin r, (c i) ^ 2) ≤
        (1 - ρ) * (∑ i : Fin r, (c i) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hSumSqNonneg
    have h2 : 0 ≤ ρ * (∑ i : Fin r, c i) ^ 2 := mul_nonneg hρNonneg (sq_nonneg _)
    linarith
  · have hs3 : 3 ≤ S.card := by omega
    have hρEq : ρ = -((1 / m) ^ S.card) := by
      dsimp [ρ]
      rw [show -1 / m = (-1 : ℝ) * (1 / m) by ring, mul_pow, hk, Odd.neg_one_pow ⟨k, rfl⟩,
        neg_one_mul]
    have hρNonpos : ρ ≤ 0 := by rw [hρEq]; linarith [pow_nonneg hInvGe0 S.card]
    have hPowLe : (1 / m) ^ S.card ≤ 1 / m ^ 3 := by
      calc (1 / m) ^ S.card ≤ (1 / m) ^ 3 := pow_le_pow_of_le_one hInvGe0 hInvLe1 hs3
        _ = 1 / m ^ 3 := one_div_pow m 3
    have hCS := mul_le_mul_of_nonpos_left (sq_sum_le_card_mul_sum_sq c) hρNonpos
    have hEig : 1 - 1 / m ^ 2 ≤ 1 + m * ρ := by
      have hmρ : -(1 / m ^ 2) ≤ m * ρ := by
        calc -(1 / m ^ 2) = -(m * (1 / m ^ 3)) := by field_simp [hmPos.ne']
          _ ≤ -(m * (1 / m) ^ S.card) := neg_le_neg (mul_le_mul_of_nonneg_left hPowLe hmPos.le)
          _ = m * ρ := by rw [hρEq, mul_neg]
      linarith
    calc (1 - 1 / m ^ 2) * (∑ i : Fin r, (c i) ^ 2)
        ≤ (1 + m * ρ) * (∑ i : Fin r, (c i) ^ 2) :=
          mul_le_mul_of_nonneg_right hEig hSumSqNonneg
      _ = (1 - ρ) * (∑ i : Fin r, (c i) ^ 2) + ρ * ((r : ℝ) * ∑ i : Fin r, (c i) ^ 2) := by
          dsimp [m]; ring
      _ ≤ (1 - ρ) * (∑ i : Fin r, (c i) ^ 2) + ρ * (∑ i : Fin r, c i) ^ 2 := by linarith

/-! ### 3. High-Degree Fourier Concentration of Dual Families -/

private lemma r_sub_consts_pos {r : ℕ} (hr : 3 ≤ r) :
    (0 : ℝ) < (r : ℝ) ∧ (1 : ℝ) < (r : ℝ) ∧ (0 : ℝ) < (r : ℝ) - 2 ∧
      (0 : ℝ) < (r : ℝ) - 1 ∧ 0 < monotoneBiasedFKNConst (1 / (r : ℝ)) := by
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrGt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  have hrSub2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrSub1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  exact ⟨hrPos, hrGt1, hrSub2, hrSub1,
    monotoneBiasedFKNConst_pos (div_pos zero_lt_one hrPos) ((div_lt_one hrPos).mpr hrGt1)⟩

private lemma dualFamily_fourierTail_le {X : Type*} [Fintype X] {r : ℕ} (hr : 3 ≤ r)
    {𝒜 : Fin r → Set (Finset X)} (hCross : Set.IsCrossIntersectingTuple 𝒜) :
    let p := 1 / (r : ℝ)
    let pStar := ((r : ℝ) - 1) / (r : ℝ)
    let ξ := (r : ℝ) - 1 - ∑ i : Fin r, pBiasedMeasure pStar (𝒜 i)
    0 ≤ ξ ∧
    ∀ i : Fin r,
      pBiasedFourierTail p (dualFamily (𝒜 i)) ≤
        (((r : ℝ) - 1) ^ 3 / ((r : ℝ) * ((r : ℝ) - 2))) * ξ := by
  classical
  intro p pStar ξ
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  obtain ⟨hrPos, hrGt1, hrSub2Pos, _, _⟩ := r_sub_consts_pos hr
  have hrPowPos : (0 : ℝ) < (r : ℝ) ^ Fintype.card X := pow_pos hrPos _
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one hrPos, (div_lt_one hrPos).mpr hrGt1⟩
  have hξNonneg : 0 ≤ ξ :=
    sub_nonneg.mpr (sum_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple hr2 hCross)
  refine ⟨hξNonneg, ?_⟩
  let ℬ : Fin r → Set (Finset X) := fun i ↦ dualFamily (𝒜 i)
  let ind : Fin r → Finset X → ℝ := fun i B ↦ if B ∈ ℬ i then (1 : ℝ) else 0
  let g : Fin r → (X → Fin r) → ℝ := fun i x ↦ ind i (colorClass x i)
  let GSum : (X → Fin r) → ℝ := fun x ↦ (∑ i : Fin r, g i x) - 1
  have hDualMeas : ∀ i : Fin r, pBiasedMeasure p (ℬ i) = 1 - pBiasedMeasure pStar (𝒜 i) :=
    fun i ↦ by
      rw [pBiasedMeasure_dualFamily, show 1 - p = pStar by
        dsimp [p, pStar]; rw [sub_div, div_self hrPos.ne']]
  have hSumB : (∑ i : Fin r, pBiasedMeasure p (ℬ i)) = 1 + ξ := by
    simp only [hDualMeas, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [ξ]; ring
  have hExpectG : ∀ i : Fin r,
      (1 / (r : ℝ) ^ Fintype.card X) * (∑ x : X → Fin r, g i x) = pBiasedMeasure p (ℬ i) :=
    fun i ↦ by
      dsimp [g]
      rw [sum_colorClass_eq_pow_mul_pBiased hr1 i (f := ind i), pBiasedMeasure_def, ← mul_assoc,
        one_div_mul_cancel hrPowPos.ne', one_mul]
      exact Finset.sum_congr rfl fun B _ ↦ by dsimp [ind]; split_ifs <;> ring
  have hGSumBounds : ∀ x : X → Fin r, 0 ≤ GSum x ∧ GSum x ≤ (r : ℝ) - 1 := fun x ↦ by
    obtain ⟨i₀, hi₀⟩ := dual_family_covering hCross (exists_mem_colorClass x)
    have hGe1 : (1 : ℝ) ≤ ∑ i : Fin r, g i x := by
      have h0 := Finset.single_le_sum (f := fun i : Fin r ↦ g i x)
        (fun i _ ↦ by dsimp [g, ind]; split_ifs <;> norm_num) (Finset.mem_univ i₀)
      have hg1 : g i₀ x = 1 := by
        dsimp [g, ind, ℬ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h
      linarith
    have hLeR : (∑ i : Fin r, g i x) ≤ (r : ℝ) := by
      calc (∑ i : Fin r, g i x) ≤ ∑ _i : Fin r, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by dsimp [g, ind]; split_ifs <;> norm_num
        _ = (r : ℝ) := by simp
    exact ⟨by dsimp [GSum]; linarith, by dsimp [GSum]; linarith⟩
  have hL2Le : (1 / (r : ℝ) ^ Fintype.card X) * (∑ x : X → Fin r, (GSum x) ^ 2) ≤
      ((r : ℝ) - 1) * ξ := by
    have hPt : ∀ x : X → Fin r, (GSum x) ^ 2 ≤ ((r : ℝ) - 1) * GSum x := fun x ↦ by
      have ⟨h0, h1⟩ := hGSumBounds x
      nlinarith
    calc (1 / (r : ℝ) ^ Fintype.card X) * (∑ x : X → Fin r, (GSum x) ^ 2)
        ≤ (1 / (r : ℝ) ^ Fintype.card X) * (∑ x : X → Fin r, ((r : ℝ) - 1) * GSum x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hPt x) (by positivity)
      _ = ((r : ℝ) - 1) * ((1 / (r : ℝ) ^ Fintype.card X) * ∑ x : X → Fin r, GSum x) := by
          rw [← Finset.mul_sum]; ring
      _ = ((r : ℝ) - 1) * ξ := by
          congr 1
          dsimp [GSum]
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
          simp only [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
            Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub, Finset.mul_sum, hExpectG,
            Nat.cast_pow, one_div_mul_cancel hrPowPos.ne', hSumB]
          ring
  let chat : Fin r → Finset X → ℝ := fun i S ↦ pBiasedFourierCoeff p (ind i) S
  let block : Finset X → (X → Fin r) → ℝ := fun S x ↦
    if S = ∅ then (∑ i : Fin r, chat i ∅) - 1
    else ∑ i : Fin r, chat i S * coloringBasis i S x
  have hDecomp : ∀ x : X → Fin r, GSum x = ∑ S : Finset X, block S x := fun x ↦ by
    have hgExp : ∀ i : Fin r, g i x = ∑ S : Finset X, chat i S * coloringBasis i S x := fun i ↦ by
      dsimp [g, chat]
      rw [← pBiasedFourier_expansion hpIoo (ind i) (colorClass x i)]
      exact Finset.sum_congr rfl fun S _ ↦ by rw [coloringBasis_eq_pBiasedBasis_colorClass]
    dsimp [GSum]
    simp only [hgExp]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset X)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset X))]
    simp only [block, ↓reduceIte, coloringBasis_empty, mul_one]
    have hRest : (∑ S ∈ Finset.univ.erase (∅ : Finset X),
          ∑ i : Fin r, chat i S * coloringBasis i S x) =
        ∑ S ∈ Finset.univ.erase (∅ : Finset X),
          if S = ∅ then (∑ i : Fin r, chat i ∅) - 1
          else ∑ i : Fin r, chat i S * coloringBasis i S x :=
      Finset.sum_congr rfl fun S hS ↦ by simp [(Finset.mem_erase.mp hS).1]
    linarith
  have hBlockOrthog : ∀ {S T : Finset X}, S ≠ T →
      (∑ x : X → Fin r, block S x * block T x) = 0 := by
    intro S T hST
    let i0 : Fin r := ⟨0, by omega⟩
    have hAsBasis : ∀ U : Finset X, ∃ d : Fin r → ℝ,
        ∀ x : X → Fin r, block U x = ∑ i : Fin r, d i * coloringBasis i U x := fun U ↦ by
      by_cases hU : U = ∅
      · subst hU
        refine ⟨fun i ↦ if i = i0 then (∑ k : Fin r, chat k ∅) - 1 else 0, fun x ↦ ?_⟩
        simp [block]
      · exact ⟨fun i ↦ chat i U, fun x ↦ by simp [block, hU]⟩
    obtain ⟨dS, hdS⟩ := hAsBasis S
    obtain ⟨dT, hdT⟩ := hAsBasis T
    simp only [hdS, hdT, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hTerm : (∑ x : X → Fin r, dS i * coloringBasis i S x * (dT j * coloringBasis j T x)) =
        (dS i * dT j) * ∑ x : X → Fin r, coloringBasis i S x * coloringBasis j T x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hTerm, coloringBasis_orthog_of_ne hr2 hST i j, mul_zero]
  have hParsevalBlocks : (∑ x : X → Fin r, (GSum x) ^ 2) =
      ∑ S : Finset X, ∑ x : X → Fin r, (block S x) ^ 2 := by
    have hSq : ∀ x : X → Fin r, (GSum x) ^ 2 =
        ∑ S : Finset X, ∑ T : Finset X, block S x * block T x := fun x ↦ by
      rw [hDecomp x, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ Finset.mul_sum _ _ _
    simp only [hSq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
    have hZero : (∑ T ∈ Finset.univ.erase S, ∑ x : X → Fin r, block S x * block T x) = 0 :=
      Finset.sum_eq_zero fun T hT ↦ hBlockOrthog (Finset.mem_erase.mp hT).1.symm
    rw [hZero, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  let highS : Finset (Finset X) := Finset.univ.filter (fun S : Finset X ↦ 2 ≤ S.card)
  have hTailSum : ((r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ 2) *
        (∑ i : Fin r, pBiasedFourierTail p (ℬ i)) ≤ ((r : ℝ) - 1) * ξ := by
    have hRew : (∑ i : Fin r, pBiasedFourierTail p (ℬ i)) =
        ∑ S ∈ highS, ∑ i : Fin r, (chat i S) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ pBiasedFourierTail_def p (ℬ i)
    rw [hRew, Finset.mul_sum]
    calc (∑ S ∈ highS,
            ((r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ 2) * ∑ i : Fin r, (chat i S) ^ 2)
        ≤ ∑ S ∈ highS, (1 / (r : ℝ) ^ Fintype.card X) * ∑ x : X → Fin r, (block S x) ^ 2 := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hCard : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
          have hNe : S ≠ ∅ := by intro h; rw [h] at hCard; simp at hCard
          simpa [block, hNe] using coloringBasis_gram_quadForm_ge hr hCard (fun i ↦ chat i S)
      _ ≤ ∑ S : Finset X,
            (1 / (r : ℝ) ^ Fintype.card X) * ∑ x : X → Fin r, (block S x) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S ↦
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (1 / (r : ℝ) ^ Fintype.card X) * ∑ x : X → Fin r, (GSum x) ^ 2 := by
          rw [← Finset.mul_sum, ← hParsevalBlocks]
      _ ≤ ((r : ℝ) - 1) * ξ := hL2Le
  intro i
  have hSingle : pBiasedFourierTail p (ℬ i) ≤ ∑ k : Fin r, pBiasedFourierTail p (ℬ k) :=
    Finset.single_le_sum (fun k _ ↦ pBiasedFourierTail_nonneg p (ℬ k)) (Finset.mem_univ i)
  have hCoeffPos : 0 < (r : ℝ) * ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ 2 := by positivity
  have hSumLe : (∑ k : Fin r, pBiasedFourierTail p (ℬ k)) ≤
      (((r : ℝ) - 1) ^ 3 / ((r : ℝ) * ((r : ℝ) - 2))) * ξ := by
    rw [← le_div_iff₀' hCoeffPos] at hTailSum
    refine hTailSum.trans (le_of_eq ?_)
    have hr1Ne : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hrPos.ne', hrSub2Pos.ne', hr1Ne]
  exact hSingle.trans hSumLe

/-! ### 4. Critical-Bias Additive Stability and Balanced Corollary -/

/-- Quantitative threshold parameter $\eta(r) > 0$ governing critical-bias additive stability at
$p_* = (r - 1) / r$ for $r \ge 3$. -/
def additiveStabilityEta (r : ℕ) : ℝ :=
  min
    (((r : ℝ) * ((r : ℝ) - 2)) /
      (3 * monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 +
        3 * (r : ℝ) * ((r : ℝ) - 2)))
    (min
      (((r : ℝ) - 2) /
        (2 * monotoneBiasedFKNConst (1 / (r : ℝ)) * (r : ℝ) * ((r : ℝ) - 1) ^ 3))
      (((r : ℝ) - 2) /
        (2 * (r : ℝ) ^ r * monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3)))

/-- Explicit definition of `additiveStabilityEta`. -/
theorem additiveStabilityEta_def (r : ℕ) :
    additiveStabilityEta r =
      min
        (((r : ℝ) * ((r : ℝ) - 2)) /
          (3 * monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 +
            3 * (r : ℝ) * ((r : ℝ) - 2)))
        (min
          (((r : ℝ) - 2) /
            (2 * monotoneBiasedFKNConst (1 / (r : ℝ)) * (r : ℝ) * ((r : ℝ) - 1) ^ 3))
          (((r : ℝ) - 2) /
            (2 * (r : ℝ) ^ r * monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3))) := by
  rfl

/-- For every $r \ge 3$, `additiveStabilityEta r` is strictly positive. -/
theorem additiveStabilityEta_pos {r : ℕ} (hr : 3 ≤ r) : 0 < additiveStabilityEta r := by
  rw [additiveStabilityEta_def]
  obtain ⟨hrPos, _, hrSub2, hrSub1, hK⟩ := r_sub_consts_pos hr
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Quantitative linear-error constant $C(r) > 0$ in critical-bias additive stability at
$p_* = (r - 1) / r$ for $r \ge 3$. -/
def additiveStabilityConst (r : ℕ) : ℝ :=
  (monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 + (r : ℝ) * ((r : ℝ) - 2)) /
    ((r : ℝ) * ((r : ℝ) - 2))

/-- Explicit definition of `additiveStabilityConst`. -/
theorem additiveStabilityConst_def (r : ℕ) :
    additiveStabilityConst r =
      (monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 + (r : ℝ) * ((r : ℝ) - 2)) /
        ((r : ℝ) * ((r : ℝ) - 2)) := by
  rfl

/-- For every $r \ge 3$, `additiveStabilityConst r` is strictly positive. -/
theorem additiveStabilityConst_pos {r : ℕ} (hr : 3 ≤ r) : 0 < additiveStabilityConst r := by
  rw [additiveStabilityConst_def]
  obtain ⟨hrPos, _, hrSub2, hrSub1, hK⟩ := r_sub_consts_pos hr
  positivity

/-- Calibration bound $C(r)\,\eta(r) \le 1 / 3$ separating the small-family and large-family
regimes for $r \ge 3$. -/
theorem additiveStabilityConst_mul_eta_le_one_third {r : ℕ} (hr : 3 ≤ r) :
    additiveStabilityConst r * additiveStabilityEta r ≤ 1 / 3 := by
  obtain ⟨hrPos, _, hrSub2, hrSub1, hK⟩ := r_sub_consts_pos hr
  have hC := (additiveStabilityConst_pos hr).le
  have hMin : additiveStabilityEta r ≤
      ((r : ℝ) * ((r : ℝ) - 2)) /
        (3 * monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 +
          3 * (r : ℝ) * ((r : ℝ) - 2)) := by
    rw [additiveStabilityEta_def]; exact min_le_left _ _
  refine (mul_le_mul_of_nonneg_left hMin hC).trans (le_of_eq ?_)
  rw [additiveStabilityConst_def]
  set N : ℝ := monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 + (r : ℝ) * ((r : ℝ) - 2)
  have hNPos : 0 < N := by dsimp [N]; positivity
  have hDen : 3 * monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 +
      3 * (r : ℝ) * ((r : ℝ) - 2) = 3 * N := by dsimp [N]; ring
  rw [hDen]
  field_simp [hrPos.ne', hrSub2.ne', hNPos.ne']

private lemma pBiasedMeasure_le_add_symmDiff {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ℱ 𝒢 : Set (Finset X)) :
    pBiasedMeasure p ℱ ≤ pBiasedMeasure p 𝒢 + pBiasedMeasure p (ℱ ∆ 𝒢) := by
  have hSub : ℱ ⊆ 𝒢 ∪ (ℱ ∆ 𝒢) := fun A hA ↦ by
    by_cases hG : A ∈ 𝒢
    · exact Or.inl hG
    · exact Or.inr (Or.inl ⟨hA, hG⟩)
  exact (pBiasedMeasure_mono hp hSub).trans (pBiasedMeasure_union_le hp 𝒢 (ℱ ∆ 𝒢))

private lemma pBiasedMeasure_symmDiff_le_add_diff_of_subset {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {𝒜 ℬ : Set (Finset X)} (hSub : 𝒜 ⊆ ℬ) (𝒮 : Set (Finset X)) :
    pBiasedMeasure p (𝒜 ∆ 𝒮) ≤ pBiasedMeasure p (ℬ ∆ 𝒮) + pBiasedMeasure p (ℬ \ 𝒜) := by
  have hInc : 𝒜 ∆ 𝒮 ⊆ (ℬ ∆ 𝒮) ∪ (ℬ \ 𝒜) := fun A hA ↦ by
    rcases hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩
    · exact Or.inl (Or.inl ⟨hSub hA1, hA2⟩)
    · by_cases hB : A ∈ ℬ
      · exact Or.inr ⟨hB, hA2⟩
      · exact Or.inl (Or.inr ⟨hA1, hB⟩)
  exact (pBiasedMeasure_mono hp hInc).trans (pBiasedMeasure_union_le hp (ℬ ∆ 𝒮) (ℬ \ 𝒜))

private lemma pBiasedMeasure_diff_of_subset {X : Type*} [Fintype X] (p : ℝ)
    {𝒜 ℬ : Set (Finset X)} (hSub : 𝒜 ⊆ ℬ) :
    pBiasedMeasure p (ℬ \ 𝒜) = pBiasedMeasure p ℬ - pBiasedMeasure p 𝒜 := by
  have hUnion : 𝒜 ∪ (ℬ \ 𝒜) = ℬ := Set.union_sdiff_cancel hSub
  have hInter : 𝒜 ∩ (ℬ \ 𝒜) = ∅ := Set.inter_sdiff_self 𝒜 ℬ
  have h := pBiasedMeasure_union_add_inter p 𝒜 (ℬ \ 𝒜)
  rw [hUnion, hInter, pBiasedMeasure_empty, add_zero] at h
  linarith

private lemma star_centers_eq_of_dual_symmDiff_bound {X : Type*} [Fintype X] {r : ℕ} (hr : 3 ≤ r)
    {𝒜 : Fin r → Set (Finset X)} (hCross : Set.IsCrossIntersectingTuple 𝒜)
    (jStar : Fin r → X) {δ : ℝ}
    (hDist : ∀ i : Fin r,
      pBiasedMeasure (1 / (r : ℝ)) (dualFamily (𝒜 i) ∆ principalStar (jStar i)) ≤ δ)
    (hSmall : (r : ℝ) * δ < 1 / (r : ℝ) ^ r) :
    ∃ j : X, ∀ i : Fin r, jStar i = j := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrPowXPos : (0 : ℝ) < (r : ℝ) ^ Fintype.card X := pow_pos hrPos _
  by_contra hNotConst
  let J : Finset X := Finset.univ.image jStar
  have hJCardLe : J.card ≤ r := by
    simpa [Fintype.card_fin] using Finset.card_image_le (f := jStar) (s := Finset.univ)
  let ACol : X → Finset (Fin r) := fun a ↦
    if a ∈ J then Finset.univ.filter (fun c : Fin r ↦ jStar c ≠ a) else Finset.univ
  have hAColPos : ∀ a ∈ J, 1 ≤ (ACol a).card := fun a haJ ↦ by
    have hNotAll : ¬ ∀ c : Fin r, jStar c = a := fun hAll ↦ hNotConst ⟨a, hAll⟩
    push Not at hNotAll
    obtain ⟨c, hc⟩ := hNotAll
    exact Finset.card_pos.mpr ⟨c, by simp [ACol, haJ, hc]⟩
  let G : Finset (X → Fin r) := Fintype.piFinset ACol
  have hGCard : G.card = ∏ a : X, (ACol a).card := Fintype.card_piFinset ACol
  have hCountGe : r ^ Fintype.card X ≤ r ^ r * G.card := by
    have hSplitUniv : r ^ Fintype.card X = r ^ J.card * ∏ a ∈ Jᶜ, r := by
      have hC : J.card + (Jᶜ).card = Fintype.card X := by
        rw [Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ J)]
      rw [Finset.prod_const, ← pow_add, hC]
    have hSplitG : (∏ a : X, (ACol a).card) =
        (∏ a ∈ J, (ACol a).card) * (∏ a ∈ Jᶜ, (ACol a).card) :=
      (Finset.prod_sdiff (Finset.subset_univ J)).symm.trans (mul_comm _ _)
    have hComplEq : (∏ a ∈ Jᶜ, (ACol a).card) = ∏ a ∈ Jᶜ, r :=
      Finset.prod_congr rfl fun a ha ↦ by simp [ACol, Finset.mem_compl.mp ha]
    have hJProdPos : 1 ≤ ∏ a ∈ J, (ACol a).card :=
      Finset.one_le_prod fun a ha ↦ hAColPos a ha
    have hPowMono : r ^ J.card ≤ r ^ r := Nat.pow_le_pow_right hr1 hJCardLe
    calc r ^ Fintype.card X
        = r ^ J.card * ∏ a ∈ Jᶜ, r := hSplitUniv
      _ ≤ r ^ J.card * ((∏ a ∈ J, (ACol a).card) * ∏ a ∈ Jᶜ, r) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hJProdPos)
      _ = r ^ J.card * G.card := by rw [hGCard, hSplitG, hComplEq]
      _ ≤ r ^ r * G.card := Nat.mul_le_mul_right _ hPowMono
  have hGProbGe : (r : ℝ) ^ Fintype.card X / (r : ℝ) ^ r ≤ (G.card : ℝ) := by
    rw [div_le_iff₀' (pow_pos hrPos r)]
    exact_mod_cast hCountGe
  have hMemDiff : ∀ x ∈ G, ∃ i : Fin r,
      colorClass x i ∈ dualFamily (𝒜 i) ∆ principalStar (jStar i) := fun x hxG ↦ by
    obtain ⟨i, hiDual⟩ := dual_family_covering hCross (exists_mem_colorClass x)
    refine ⟨i, Or.inl ⟨hiDual, ?_⟩⟩
    have hjMemJ : jStar i ∈ J := Finset.mem_image_of_mem jStar (Finset.mem_univ i)
    have hxCol := (Fintype.mem_piFinset.mp hxG) (jStar i)
    simp only [ACol, hjMemJ, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hxCol
    rw [mem_principalStar_iff, mem_colorClass_iff]
    intro hEq
    exact hxCol (congrArg jStar hEq)
  have hGCardLeSum : (G.card : ℝ) ≤
      ∑ x : X → Fin r, ∑ i : Fin r,
        if colorClass x i ∈ dualFamily (𝒜 i) ∆ principalStar (jStar i) then (1 : ℝ) else 0 := by
    calc (G.card : ℝ)
        = ∑ _x ∈ G, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ G, ∑ i : Fin r,
            if colorClass x i ∈ dualFamily (𝒜 i) ∆ principalStar (jStar i) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x hxG ↦ ?_
          obtain ⟨i₀, hi₀⟩ := hMemDiff x hxG
          have h0 := Finset.single_le_sum
            (f := fun i : Fin r ↦
              if colorClass x i ∈ dualFamily (𝒜 i) ∆ principalStar (jStar i) then (1 : ℝ) else 0)
            (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
          simpa [hi₀] using h0
      _ ≤ ∑ x : X → Fin r, ∑ i : Fin r,
            if colorClass x i ∈ dualFamily (𝒜 i) ∆ principalStar (jStar i) then (1 : ℝ) else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦
            Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have hSumEq : (∑ x : X → Fin r, ∑ i : Fin r,
        if colorClass x i ∈ dualFamily (𝒜 i) ∆ principalStar (jStar i) then (1 : ℝ) else 0) =
      (r : ℝ) ^ Fintype.card X *
        ∑ i : Fin r, pBiasedMeasure (1 / (r : ℝ)) (dualFamily (𝒜 i) ∆ principalStar (jStar i)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_colorClass_eq_pow_mul_pBiased hr1 i
        (f := fun B : Finset X ↦
          if B ∈ dualFamily (𝒜 i) ∆ principalStar (jStar i) then (1 : ℝ) else 0),
      pBiasedMeasure_def]
    exact congrArg ((r : ℝ) ^ Fintype.card X * ·)
      (Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> ring)
  have hSumMeasLe :
      (∑ i : Fin r,
        pBiasedMeasure (1 / (r : ℝ)) (dualFamily (𝒜 i) ∆ principalStar (jStar i))) ≤
        (r : ℝ) * δ := by
    calc (∑ i : Fin r,
            pBiasedMeasure (1 / (r : ℝ)) (dualFamily (𝒜 i) ∆ principalStar (jStar i)))
        ≤ ∑ _i : Fin r, δ := Finset.sum_le_sum fun i _ ↦ hDist i
      _ = (r : ℝ) * δ := by simp
  have hChain : (r : ℝ) ^ Fintype.card X * (1 / (r : ℝ) ^ r) ≤
      (r : ℝ) ^ Fintype.card X * ((r : ℝ) * δ) := by
    calc (r : ℝ) ^ Fintype.card X * (1 / (r : ℝ) ^ r)
        = (r : ℝ) ^ Fintype.card X / (r : ℝ) ^ r := by ring
      _ ≤ (G.card : ℝ) := hGProbGe
      _ ≤ (r : ℝ) ^ Fintype.card X *
            ∑ i : Fin r,
              pBiasedMeasure (1 / (r : ℝ)) (dualFamily (𝒜 i) ∆ principalStar (jStar i)) := by
          linarith [hGCardLeSum, hSumEq]
      _ ≤ (r : ℝ) ^ Fintype.card X * ((r : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hSumMeasLe hrPowXPos.le
  have hGe := le_of_mul_le_mul_left hChain hrPowXPos
  linarith

private lemma dual_fkn_dichotomy_of_isUpperSet {X : Type*} [Fintype X] {r : ℕ} (hr : 3 ≤ r)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ additiveStabilityEta r)
    {𝒜 : Fin r → Set (Finset X)} (hUp : ∀ i, IsUpperSet (𝒜 i))
    (hCross : Set.IsCrossIntersectingTuple 𝒜)
    (hsum : (r : ℝ) - 1 - η ≤
      ∑ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i)) :
    let pStar := ((r : ℝ) - 1) / (r : ℝ)
    let ξ := (r : ℝ) - 1 - ∑ i : Fin r, pBiasedMeasure pStar (𝒜 i)
    let AConst := monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 /
      ((r : ℝ) * ((r : ℝ) - 2))
    0 ≤ ξ ∧ ξ ≤ η ∧
    ((∃ j : X, ∀ i : Fin r, pBiasedMeasure pStar (𝒜 i ∆ principalStar j) ≤ AConst * ξ) ∨
      (∃ s : Fin r, pBiasedMeasure pStar (𝒜 s) ≤ AConst * ξ ∧
        ∀ i : Fin r, i ≠ s → 1 - (AConst + 1) * ξ ≤ pBiasedMeasure pStar (𝒜 i))) := by
  classical
  intro pStar ξ AConst
  have hr2 : 2 ≤ r := by omega
  obtain ⟨hrPos, hrGt1, hrSub2, hrSub1, hKPos⟩ := r_sub_consts_pos hr
  have hKNe : monotoneBiasedFKNConst (1 / (r : ℝ)) ≠ 0 := hKPos.ne'
  set p : ℝ := 1 / (r : ℝ)
  have hp0 : 0 < p := div_pos zero_lt_one hrPos
  have hp1 : p < 1 := (div_lt_one hrPos).mpr hrGt1
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  set K : ℝ := monotoneBiasedFKNConst p
  have hAConstPos : 0 < AConst := by dsimp [AConst, p]; positivity
  obtain ⟨hDualUp, hDualMeas, _⟩ := dual_family_properties hr2 hUp hCross
  obtain ⟨hξ0, hTail⟩ := dualFamily_fourierTail_le hr hCross
  have hξLe : ξ ≤ η := by dsimp [ξ]; linarith
  refine ⟨hξ0, hξLe, ?_⟩
  let ℬ : Fin r → Set (Finset X) := fun i ↦ dualFamily (𝒜 i)
  have hSumB : (∑ i : Fin r, pBiasedMeasure p (ℬ i)) = 1 + ξ := by
    dsimp only [ℬ, p]
    simp only [hDualMeas, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [ξ, pStar]; ring
  have hFKN : ∀ i : Fin r, ∃ ℋ : Set (Finset X),
      (ℋ = ∅ ∨ ℋ = Set.univ ∨ ∃ j : X, ℋ = principalStar j) ∧
      pBiasedMeasure p (ℬ i ∆ ℋ) ≤ AConst * ξ := fun i ↦ by
    obtain ⟨ℋ, hCases, hDist⟩ := biased_fkn_monotone hp0 hp1 (hDualUp i) (hTail i)
    refine ⟨ℋ, hCases, hDist.trans (le_of_eq ?_)⟩
    dsimp [AConst, p]; ring
  choose ℋ hℋCases hℋDist using hFKN
  by_cases hHasUniv : ∃ s : Fin r, ℋ s = Set.univ
  · obtain ⟨s, hsUniv⟩ := hHasUniv
    refine Or.inr ⟨s, ?_, fun i his ↦ ?_⟩
    · have hSymmUniv : ℬ s ∆ Set.univ = (ℬ s)ᶜ := by ext B; simp [Set.mem_symmDiff]
      have hBsDist := hℋDist s
      rw [hsUniv, hSymmUniv, pBiasedMeasure_compl] at hBsDist
      have hMeasBs := hDualMeas s
      linarith
    · have hSymmUniv : ℬ s ∆ Set.univ = (ℬ s)ᶜ := by ext B; simp [Set.mem_symmDiff]
      have hBsDist := hℋDist s
      rw [hsUniv, hSymmUniv, pBiasedMeasure_compl] at hBsDist
      have hPairLe : pBiasedMeasure p (ℬ s) + pBiasedMeasure p (ℬ i) ≤ 1 + ξ := by
        rw [← hSumB, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have hiMem : i ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩
        have hSingle := Finset.single_le_sum (f := fun k : Fin r ↦ pBiasedMeasure p (ℬ k))
          (fun k _ ↦ pBiasedMeasure_nonneg hpIcc (ℬ k)) hiMem
        linarith
      have hMeasBi := hDualMeas i
      linarith
  · push Not at hHasUniv
    have hNoEmpty : ∀ s : Fin r, ℋ s ≠ ∅ := fun s hsEmpty ↦ by
      have hBsLe : pBiasedMeasure p (ℬ s) ≤ AConst * ξ := by
        have hSymmEmp : ℬ s ∆ (∅ : Set (Finset X)) = ℬ s := by ext B; simp [Set.mem_symmDiff]
        have hd := hℋDist s
        rwa [hsEmpty, hSymmEmp] at hd
      have hOtherLe : ∀ i : Fin r, i ≠ s → pBiasedMeasure p (ℬ i) ≤ p + AConst * ξ :=
        fun i _ ↦ by
          have hHLe : pBiasedMeasure p (ℋ i) ≤ p := by
            rcases hℋCases i with hE | hU | ⟨j, hj⟩
            · rw [hE, pBiasedMeasure_empty]; exact hp0.le
            · exact False.elim (hHasUniv i hU)
            · rw [hj, pBiasedMeasure_principalStar]
          exact (pBiasedMeasure_le_add_symmDiff hpIcc (ℬ i) (ℋ i)).trans
            (add_le_add hHLe (hℋDist i))
      have hSumUpper : (∑ i : Fin r, pBiasedMeasure p (ℬ i)) ≤
          ((r : ℝ) - 1) / (r : ℝ) + (r : ℝ) * (AConst * ξ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have hEr : (∑ i ∈ Finset.univ.erase s, pBiasedMeasure p (ℬ i)) ≤
            ∑ _i ∈ Finset.univ.erase s, (p + AConst * ξ) :=
          Finset.sum_le_sum fun i hi ↦ hOtherLe i (Finset.mem_erase.mp hi).1
        have hCardEr : ((Finset.univ.erase s).card : ℝ) = (r : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega), Nat.cast_one]
        rw [Finset.sum_const, nsmul_eq_mul, hCardEr] at hEr
        have hpEq : ((r : ℝ) - 1) * p = ((r : ℝ) - 1) / (r : ℝ) := by dsimp [p]; ring
        linarith
      have hEta2 : η ≤ ((r : ℝ) - 2) / (2 * K * (r : ℝ) * ((r : ℝ) - 1) ^ 3) :=
        hη1.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hErrLt : (r : ℝ) * (AConst * ξ) ≤ 1 / (2 * (r : ℝ)) := by
        calc (r : ℝ) * (AConst * ξ)
            ≤ (r : ℝ) * (AConst * η) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξLe hAConstPos.le) hrPos.le
          _ ≤ (r : ℝ) * (AConst * (((r : ℝ) - 2) / (2 * K * (r : ℝ) * ((r : ℝ) - 1) ^ 3))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (le_refl AConst) hEta2 hη0.le hAConstPos.le) hrPos.le
          _ = 1 / (2 * (r : ℝ)) := by
              dsimp [AConst, K, p]
              field_simp [hrPos.ne', hrSub2.ne', hKNe, hrSub1.ne']
              rw [div_self hKPos.ne']
      have hLt1 : ((r : ℝ) - 1) / (r : ℝ) + 1 / (2 * (r : ℝ)) < 1 := by
        rw [show ((r : ℝ) - 1) / (r : ℝ) + 1 / (2 * (r : ℝ)) =
            (2 * (r : ℝ) - 1) / (2 * (r : ℝ)) by field_simp [hrPos.ne']; ring,
          div_lt_one (by positivity)]
        linarith
      linarith
    have hAllStar : ∀ i : Fin r, ∃ j : X, ℋ i = principalStar j := fun i ↦ by
      rcases hℋCases i with hE | hU | ⟨j, hj⟩
      · exact False.elim (hNoEmpty i hE)
      · exact False.elim (hHasUniv i hU)
      · exact ⟨j, hj⟩
    choose jStar hjStar using hAllStar
    have hStarDist : ∀ i : Fin r,
        pBiasedMeasure p (ℬ i ∆ principalStar (jStar i)) ≤ AConst * ξ := fun i ↦ by
      rw [← hjStar i]; exact hℋDist i
    have hEta3 : η ≤ ((r : ℝ) - 2) / (2 * (r : ℝ) ^ r * K * ((r : ℝ) - 1) ^ 3) :=
      hη1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hSmallAlign : (r : ℝ) * (AConst * ξ) < 1 / (r : ℝ) ^ r := by
      have hLeHalf : (r : ℝ) * (AConst * ξ) ≤ 1 / (2 * (r : ℝ) ^ r) := by
        calc (r : ℝ) * (AConst * ξ)
            ≤ (r : ℝ) * (AConst * η) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξLe hAConstPos.le) hrPos.le
          _ ≤ (r : ℝ) * (AConst *
                (((r : ℝ) - 2) / (2 * (r : ℝ) ^ r * K * ((r : ℝ) - 1) ^ 3))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (le_refl AConst) hEta3 hη0.le hAConstPos.le) hrPos.le
          _ = 1 / (2 * (r : ℝ) ^ r) := by
              dsimp [AConst, K, p]
              field_simp [hrPos.ne', hrSub2.ne', hKNe, hrSub1.ne', (pow_pos hrPos r).ne']
              rw [div_self hKPos.ne']
      have hHalfLt : 1 / (2 * (r : ℝ) ^ r) < 1 / (r : ℝ) ^ r := by
        have hPow : 0 < (r : ℝ) ^ r := pow_pos hrPos r
        exact one_div_lt_one_div_of_lt hPow (by linarith)
      exact hLeHalf.trans_lt hHalfLt
    obtain ⟨j, hjEq⟩ := star_centers_eq_of_dual_symmDiff_bound hr hCross jStar
      hStarDist hSmallAlign
    refine Or.inl ⟨j, fun i ↦ ?_⟩
    have hDualSymm := pBiasedMeasure_symmDiff_dualFamily_star p (𝒜 i) j
    rw [show 1 - p = pStar by dsimp [p, pStar]; rw [sub_div, div_self hrPos.ne'],
      ← principalStar_def j] at hDualSymm
    rw [← hDualSymm, ← hjEq i]
    exact hStarDist i

/-- **Critical-bias additive stability** for $r$-cross-intersecting set families ($r \ge 3$):
if $0 < \eta \le \eta(r)$ and $\sum_{i=1}^r \mu_{(r - 1)/r}(\mathcal{A}_i) \ge r - 1 - \eta$,
then either (i) all $\mathcal{A}_i$ lie within $\mu_{(r - 1)/r}$-symmetric difference
`additiveStabilityConst r * η` of a common principal star $\mathcal{S}_j$, or (ii) there exists a
unique index $i$ with $\mu_{(r - 1)/r}(\mathcal{A}_i) \le C(r)\,\eta$ while every $j \ne i$ has
$\mu_{(r - 1)/r}(\mathcal{A}_j) \ge 1 - C(r)\,\eta$. -/
theorem critical_additive_stability {X : Type*} [Fintype X] {r : ℕ} (hr : 3 ≤ r)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ additiveStabilityEta r)
    {𝒜 : Fin r → Set (Finset X)} (h𝒜 : Set.IsCrossIntersectingTuple 𝒜)
    (hsum : (r : ℝ) - 1 - η ≤
      ∑ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i)) :
    (∃ j : X, ∀ i : Fin r,
      pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i ∆ principalStar j) ≤
        additiveStabilityConst r * η) ∨
    (∃! i : Fin r,
      pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i) ≤ additiveStabilityConst r * η ∧
      ∀ j : Fin r, j ≠ i →
        1 - additiveStabilityConst r * η ≤
          pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 j)) := by
  classical
  set pStar : ℝ := ((r : ℝ) - 1) / (r : ℝ)
  obtain ⟨hrPos, _, hrSub2, _, hKPos⟩ := r_sub_consts_pos hr
  have hpStarIcc : pStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hrPos.le, (div_le_one hrPos).mpr (by linarith)⟩
  let 𝒜Up : Fin r → Set (Finset X) := fun i ↦ (_root_.upperClosure (𝒜 i) : Set (Finset X))
  have hSubUp : ∀ i : Fin r, 𝒜 i ⊆ 𝒜Up i := fun i ↦ subset_upperClosure
  have hUp : ∀ i : Fin r, IsUpperSet (𝒜Up i) := fun i ↦ (_root_.upperClosure (𝒜 i)).upper
  have hCrossUp : Set.IsCrossIntersectingTuple 𝒜Up := h𝒜.upperClosure
  have hSumUpGe : (r : ℝ) - 1 - η ≤ ∑ i : Fin r, pBiasedMeasure pStar (𝒜Up i) :=
    hsum.trans (Finset.sum_le_sum fun i _ ↦ pBiasedMeasure_mono hpStarIcc (hSubUp i))
  obtain ⟨hξ0, hξLe, hDich⟩ :=
    dual_fkn_dichotomy_of_isUpperSet hr hη0 hη1 hUp hCrossUp hSumUpGe
  set ξ : ℝ := (r : ℝ) - 1 - ∑ i : Fin r, pBiasedMeasure pStar (𝒜Up i)
  set AConst : ℝ :=
    monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 / ((r : ℝ) * ((r : ℝ) - 2))
  have hAConstNonneg : 0 ≤ AConst := by dsimp [AConst]; positivity
  have hConstEq : additiveStabilityConst r = AConst + 1 := by
    rw [additiveStabilityConst_def]; dsimp [AConst]
    field_simp [hrPos.ne', hrSub2.ne']
  have hDiffSingle : ∀ i : Fin r, pBiasedMeasure pStar (𝒜Up i \ 𝒜 i) ≤ η - ξ := fun i ↦ by
    have hSingle : pBiasedMeasure pStar (𝒜Up i \ 𝒜 i) ≤
        ∑ k : Fin r, pBiasedMeasure pStar (𝒜Up k \ 𝒜 k) :=
      Finset.single_le_sum (f := fun k : Fin r ↦ pBiasedMeasure pStar (𝒜Up k \ 𝒜 k))
        (fun k _ ↦ pBiasedMeasure_nonneg hpStarIcc _) (Finset.mem_univ i)
    have hSumDiff : (∑ k : Fin r, pBiasedMeasure pStar (𝒜Up k \ 𝒜 k)) =
        (∑ k : Fin r, pBiasedMeasure pStar (𝒜Up k)) -
          ∑ k : Fin r, pBiasedMeasure pStar (𝒜 k) := by
      simp [pBiasedMeasure_diff_of_subset pStar (hSubUp _), Finset.sum_sub_distrib]
    dsimp [ξ]; linarith
  rcases hDich with ⟨j, hjStar⟩ | ⟨s, hsSmall, hsLarge⟩
  · refine Or.inl ⟨j, fun i ↦ ?_⟩
    calc pBiasedMeasure pStar (𝒜 i ∆ principalStar j)
        ≤ pBiasedMeasure pStar (𝒜Up i ∆ principalStar j) +
            pBiasedMeasure pStar (𝒜Up i \ 𝒜 i) :=
          pBiasedMeasure_symmDiff_le_add_diff_of_subset hpStarIcc (hSubUp i) (principalStar j)
      _ ≤ AConst * ξ + (η - ξ) := add_le_add (hjStar i) (hDiffSingle i)
      _ ≤ AConst * η + η := by
          linarith [mul_le_mul_of_nonneg_left hξLe hAConstNonneg]
      _ = additiveStabilityConst r * η := by rw [hConstEq]; ring
  · refine Or.inr ⟨s, ⟨?_, fun j hjs ↦ ?_⟩, fun s' ⟨hs'Small, _⟩ ↦ ?_⟩
    · calc pBiasedMeasure pStar (𝒜 s)
          ≤ pBiasedMeasure pStar (𝒜Up s) := pBiasedMeasure_mono hpStarIcc (hSubUp s)
        _ ≤ AConst * ξ := hsSmall
        _ ≤ AConst * η + η := by
            linarith [mul_le_mul_of_nonneg_left hξLe hAConstNonneg, hη0.le]
        _ = additiveStabilityConst r * η := by rw [hConstEq]; ring
    · have hEqDiff := pBiasedMeasure_diff_of_subset pStar (hSubUp j)
      have hUpGe := hsLarge j hjs
      have hDLe := hDiffSingle j
      have hC : additiveStabilityConst r * η = AConst * η + η := by rw [hConstEq]; ring
      linarith [mul_le_mul_of_nonneg_left hξLe hAConstNonneg]
    · by_contra hs'Ne
      have hGe : 1 - additiveStabilityConst r * η ≤ pBiasedMeasure pStar (𝒜 s') := by
        have hEqDiff := pBiasedMeasure_diff_of_subset pStar (hSubUp s')
        have hUpGe := hsLarge s' hs'Ne
        have hDLe := hDiffSingle s'
        have hC : additiveStabilityConst r * η = AConst * η + η := by rw [hConstEq]; ring
        linarith [mul_le_mul_of_nonneg_left hξLe hAConstNonneg]
      have hCEtaLe : additiveStabilityConst r * η ≤ 1 / 3 :=
        (mul_le_mul_of_nonneg_left hη1 (additiveStabilityConst_pos hr).le).trans
          (additiveStabilityConst_mul_eta_le_one_third hr)
      linarith

/-- **Balanced critical-bias additive stability** ($r \ge 3$): if upward-closed
$r$-cross-intersecting families $\mathcal{A}_i$ satisfy
$\sum_i \mu_{p_*}(\mathcal{A}_i) \ge r - 1 - \eta$ with $0 < \eta < \eta(r)$ and the balanced
condition $|\mu_{p_*}(\mathcal{A}_i) - p_*| \le \frac{1}{4 r}$ for every $i$, then all
$\mathcal{A}_i$ lie within $\mu_{p_*}$-symmetric difference $C(r)\,\eta$ of a common principal star
$\mathcal{S}_j$. -/
theorem balanced_critical_additive_stability {X : Type*} [Fintype X] {r : ℕ} (hr : 3 ≤ r)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < additiveStabilityEta r)
    {𝒜 : Fin r → Set (Finset X)} (hUp : ∀ i, IsUpperSet (𝒜 i))
    (hCross : Set.IsCrossIntersectingTuple 𝒜)
    (hsum : (r : ℝ) - 1 - η ≤
      ∑ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i))
    (hbal : ∀ i : Fin r,
      |pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i) - ((r : ℝ) - 1) / (r : ℝ)| ≤
        1 / (4 * (r : ℝ))) :
    ∃ j : X, ∀ i : Fin r,
      pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (𝒜 i ∆ principalStar j) ≤
        additiveStabilityConst r * η := by
  classical
  obtain ⟨hrPos, _, hrSub2, _, _⟩ := r_sub_consts_pos hr
  obtain ⟨_, hξLe, hDich⟩ :=
    dual_fkn_dichotomy_of_isUpperSet hr hη0 hη1.le hUp hCross hsum
  set pStar : ℝ := ((r : ℝ) - 1) / (r : ℝ)
  set ξ : ℝ := (r : ℝ) - 1 - ∑ i : Fin r, pBiasedMeasure pStar (𝒜 i)
  set AConst : ℝ :=
    monotoneBiasedFKNConst (1 / (r : ℝ)) * ((r : ℝ) - 1) ^ 3 / ((r : ℝ) * ((r : ℝ) - 2))
  have hAConstNonneg : 0 ≤ AConst := by dsimp [AConst]; positivity
  have hConstEq : additiveStabilityConst r = AConst + 1 := by
    rw [additiveStabilityConst_def]; dsimp [AConst]
    field_simp [hrPos.ne', hrSub2.ne']
  rcases hDich with ⟨j, hjStar⟩ | ⟨s, hsSmall, _⟩
  · refine ⟨j, fun i ↦ ?_⟩
    calc pBiasedMeasure pStar (𝒜 i ∆ principalStar j)
        ≤ AConst * ξ := hjStar i
      _ ≤ AConst * η + η := by
          linarith [mul_le_mul_of_nonneg_left hξLe hAConstNonneg, hη0.le]
      _ = additiveStabilityConst r * η := by rw [hConstEq]; ring
  · exfalso
    have hsUpper : pBiasedMeasure pStar (𝒜 s) ≤ additiveStabilityConst r * η := by
      calc pBiasedMeasure pStar (𝒜 s)
          ≤ AConst * ξ := hsSmall
        _ ≤ AConst * η + η := by
            linarith [mul_le_mul_of_nonneg_left hξLe hAConstNonneg, hη0.le]
        _ = additiveStabilityConst r * η := by rw [hConstEq]; ring
    have hCLt : additiveStabilityConst r * η < 1 / 3 :=
      (mul_lt_mul_of_pos_left hη1 (additiveStabilityConst_pos hr)).trans_le
        (additiveStabilityConst_mul_eta_le_one_third hr)
    have hBalLower : (4 * (r : ℝ) - 5) / (4 * (r : ℝ)) ≤ pBiasedMeasure pStar (𝒜 s) := by
      have hAbs := (abs_le.mp (hbal s)).1
      have hId : pStar - 1 / (4 * (r : ℝ)) = (4 * (r : ℝ) - 5) / (4 * (r : ℝ)) := by
        dsimp [pStar]; field_simp [hrPos.ne']; ring
      linarith
    have hThirdLt : (1 / 3 : ℝ) < (4 * (r : ℝ) - 5) / (4 * (r : ℝ)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith

end Papers.arxiv_2606_15618
