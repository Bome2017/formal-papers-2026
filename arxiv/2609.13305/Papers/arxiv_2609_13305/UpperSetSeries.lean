module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Rationality and
   Quasipolynomiality of Restricted Rectangle Partitions", arXiv:2609.13305v1,
   https://arxiv.org/abs/2609.13305v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Finite Generation of Upper Sets and Weighted Rational Generating Series

Formalization of Section 2 of Mubin Shaikh, *Rationality and Quasipolynomiality of Restricted
Rectangle Partitions* (`arXiv:2609.13305v1`). On $\mathbb{Z}_{\ge 0}^d$ (`Fin d → ℕ`) equipped with
the coordinatewise order:

1. Every subset $U \subseteq \mathbb{Z}_{\ge 0}^d$ has finitely many coordinatewise minimal
   elements (`finite_minimalVecs`, `minimalVecsFinset`), and every upward-closed subset decomposes
   as the finite union of translated orthants $a + \mathbb{Z}_{\ge 0}^d$ over its minimal elements
   (`eq_biUnion_upperCone_minimalVecsFinset`).
2. For positive integer weights $w = (w_1, \dots, w_d)$, every weight fiber
   $\{u \in U : w \cdot u = n\}$ is finite (`finite_weightFiber`), so the weighted enumerating
   formal power series $\sum_{u \in U} x^{w \cdot u} \in \mathbb{Z}\llbracket x \rrbracket$
   (`upperSetSeries`) is well-defined both coefficientwise and as an unconditional topological sum
   in the product topology (`hasSum_X_pow_dotWeight`, `tsum_X_pow_dotWeight_eq_upperSetSeries`).
3. Finite inclusion–exclusion over nonempty subsets $S \subseteq M$ of minimal vectors gives the
   rational generating-series identity
   $(\prod_{j=1}^d (1 - x^{w_j})) \sum_{u \in U} x^{w \cdot u} = A_U(x)$ with explicit integer
   polynomial numerator $A_U(x) = \sum_{\varnothing \ne S \subseteq M} (-1)^{|S|+1}
   x^{w \cdot \bigvee S}$ (`coe_weightDenomPoly_mul_upperSetSeries`,
   `upperSetSeries_eq_mul_invOfUnit`, `map_rat_upperSetSeries_eq_mul_inv`,
   `exists_int_poly_upperSetSeries`).

## Main declarations

* `Papers.arxiv_2609_13305.minimalVecs`,
  `Papers.arxiv_2609_13305.finite_minimalVecs`,
  `Papers.arxiv_2609_13305.minimalVecsFinset`,
  `Papers.arxiv_2609_13305.upperCone`,
  `Papers.arxiv_2609_13305.eq_biUnion_upperCone_minimalVecsFinset`: coordinatewise minimal
  elements, translated positive cones, and Dickson's finite-generation decomposition of upper sets
  in `Fin d → ℕ`.
* `Papers.arxiv_2609_13305.dotWeight`,
  `Papers.arxiv_2609_13305.finite_weightFiber`,
  `Papers.arxiv_2609_13305.upperSetSeries`,
  `Papers.arxiv_2609_13305.summable_X_pow_dotWeight`,
  `Papers.arxiv_2609_13305.hasSum_X_pow_dotWeight`,
  `Papers.arxiv_2609_13305.tsum_X_pow_dotWeight_eq_upperSetSeries`: weighted dot product,
  finiteness of weight fibers for positive weights, formal power series of an upper set, and
  convergence of $\sum_{u \in U} X^{w \cdot u}$ in `PowerSeries.WithPiTopology`.
* `Papers.arxiv_2609_13305.vecSup`,
  `Papers.arxiv_2609_13305.iInter_upperCone_eq_upperCone_vecSup`,
  `Papers.arxiv_2609_13305.weightDenomPoly`,
  `Papers.arxiv_2609_13305.upperSetNumerator`,
  `Papers.arxiv_2609_13305.coe_weightDenomPoly_mul_upperSetSeries_upperCone`,
  `Papers.arxiv_2609_13305.coe_weightDenomPoly_mul_upperSetSeries`,
  `Papers.arxiv_2609_13305.upperSetSeries_eq_mul_invOfUnit`,
  `Papers.arxiv_2609_13305.map_rat_upperSetSeries_eq_mul_inv`,
  `Papers.arxiv_2609_13305.exists_int_poly_upperSetSeries`: coordinatewise supremum, cone
  generating series, and finite inclusion–exclusion rationality of weighted upper-set series.
* `Papers.arxiv_2609_13305.isUpperSet_upperCone_pair_example`,
  `Papers.arxiv_2609_13305.minimalVecsFinset_upperCone_pair_example`,
  `Papers.arxiv_2609_13305.upperSetNumerator_upperCone_pair_example`,
  `Papers.arxiv_2609_13305.upperCone_pair_benchmark`: concrete two-dimensional benchmark on
  $U = ((1, 0) + \mathbb{N}^2) \cup ((0, 2) + \mathbb{N}^2)$ with weights $w = (1, 2)$.

## Source correspondence

* `rectangle_partition_quasipolynomial.tex`, Section 2, Lemma 2
  (`\label{lem:dickson}`, lines 63–87): `finite_minimalVecs` and
  `eq_biUnion_upperCone_minimalVecsFinset`.
* `rectangle_partition_quasipolynomial.tex`, Section 2, Lemma 3 and
  equation (2) (`\label{lem:series}`, `\label{eq:ie}`, lines 89–117): `finite_weightFiber`,
  `hasSum_X_pow_dotWeight`, `tsum_X_pow_dotWeight_eq_upperSetSeries`,
  `iInter_upperCone_eq_upperCone_vecSup`, `coe_weightDenomPoly_mul_upperSetSeries_upperCone`,
  `coe_weightDenomPoly_mul_upperSetSeries`, `upperSetSeries_eq_mul_invOfUnit`,
  `map_rat_upperSetSeries_eq_mul_inv`, and `exists_int_poly_upperSetSeries`.
-/

@[expose] public section

open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2609_13305

/-! ### Minimal vectors and Dickson's lemma on $\mathbb{N}^d$ -/

/-- The set of coordinatewise minimal elements of a subset `U` of `Fin d → ℕ`. -/
def minimalVecs {d : ℕ} (U : Set (Fin d → ℕ)) : Set (Fin d → ℕ) :=
  {a : Fin d → ℕ | Minimal (· ∈ U) a}

/-- Definitional unfolding of `minimalVecs`. -/
theorem minimalVecs_def {d : ℕ} (U : Set (Fin d → ℕ)) :
    minimalVecs U = {a : Fin d → ℕ | Minimal (· ∈ U) a} :=
  rfl

/-- Membership in `minimalVecs U` is coordinatewise minimality in `U`. -/
@[simp, grind =]
theorem mem_minimalVecs_iff {d : ℕ} {U : Set (Fin d → ℕ)} {a : Fin d → ℕ} :
    a ∈ minimalVecs U ↔ Minimal (· ∈ U) a :=
  Iff.rfl

/-- Every minimal vector of `U` belongs to `U`. -/
theorem minimalVecs_subset {d : ℕ} (U : Set (Fin d → ℕ)) : minimalVecs U ⊆ U :=
  fun _ ha ↦ ha.prop

/-- Distinct minimal vectors of `U` are pairwise incomparable in the coordinatewise order. -/
theorem isAntichain_minimalVecs {d : ℕ} (U : Set (Fin d → ℕ)) :
    IsAntichain (· ≤ ·) (minimalVecs U) :=
  setOfPred_minimal_antichain (· ∈ U)

/-- Every subset of `Fin d → ℕ` has only finitely many coordinatewise minimal elements
(Dickson's lemma). -/
theorem finite_minimalVecs {d : ℕ} (U : Set (Fin d → ℕ)) : (minimalVecs U).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (isAntichain_minimalVecs U)

/-- The finite set (`Finset`) of coordinatewise minimal elements of `U ⊆ (Fin d → ℕ)`. -/
noncomputable def minimalVecsFinset {d : ℕ} (U : Set (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  (finite_minimalVecs U).toFinset

/-- Definitional unfolding of `minimalVecsFinset`. -/
theorem minimalVecsFinset_def {d : ℕ} (U : Set (Fin d → ℕ)) :
    minimalVecsFinset U = (finite_minimalVecs U).toFinset :=
  rfl

/-- Coercing `minimalVecsFinset U` to `Set` recovers `minimalVecs U`. -/
@[simp]
theorem coe_minimalVecsFinset {d : ℕ} (U : Set (Fin d → ℕ)) :
    (minimalVecsFinset U : Set (Fin d → ℕ)) = minimalVecs U :=
  (finite_minimalVecs U).coe_toFinset

/-- Membership in `minimalVecsFinset U` is coordinatewise minimality in `U`. -/
@[simp, grind =]
theorem mem_minimalVecsFinset_iff {d : ℕ} {U : Set (Fin d → ℕ)} {a : Fin d → ℕ} :
    a ∈ minimalVecsFinset U ↔ Minimal (· ∈ U) a := by
  rw [minimalVecsFinset_def, Set.Finite.mem_toFinset, mem_minimalVecs_iff]

/-- The empty set in `Fin d → ℕ` has empty minimal generating set. -/
@[simp]
theorem minimalVecsFinset_empty {d : ℕ} :
    minimalVecsFinset (∅ : Set (Fin d → ℕ)) = ∅ := by
  ext a
  simp

/-- The translated nonnegative orthant $a + \mathbb{N}^d$ in `Fin d → ℕ`. -/
def upperCone {d : ℕ} (a : Fin d → ℕ) : Set (Fin d → ℕ) :=
  (a + ·) '' Set.univ

/-- Definitional unfolding of `upperCone`. -/
theorem upperCone_def {d : ℕ} (a : Fin d → ℕ) :
    upperCone a = (a + ·) '' Set.univ :=
  rfl

/-- A vector `u` lies in the translated orthant `upperCone a` if and only if `a ≤ u`
coordinatewise. -/
@[simp, grind =]
theorem mem_upperCone_iff {d : ℕ} {a u : Fin d → ℕ} :
    u ∈ upperCone a ↔ a ≤ u := by
  rw [upperCone_def]
  constructor
  · rintro ⟨v, -, rfl⟩ j
    exact Nat.le_add_right (a j) (v j)
  · intro hau
    refine ⟨u - a, Set.mem_univ _, ?_⟩
    ext j
    exact Nat.add_sub_of_le (hau j)

/-- The translated orthant `upperCone a` coincides with the principal upper interval `Set.Ici a`. -/
theorem upperCone_eq_Ici {d : ℕ} (a : Fin d → ℕ) :
    upperCone a = Set.Ici a := by
  ext u
  simp

/-- Every translated orthant `upperCone a` is upward closed. -/
theorem isUpperSet_upperCone {d : ℕ} (a : Fin d → ℕ) :
    IsUpperSet (upperCone a) := by
  rw [upperCone_eq_Ici]
  exact IsUpperSet.Ici a

/-- Every upward-closed subset $U \subseteq \mathbb{N}^d$ is the finite union of the translated
orthants $a + \mathbb{N}^d$ over its coordinatewise minimal elements $a \in M$. -/
theorem eq_biUnion_upperCone_minimalVecsFinset {d : ℕ} {U : Set (Fin d → ℕ)}
    (hU : IsUpperSet U) :
    U = ⋃ a ∈ minimalVecsFinset U, upperCone a := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.iUnion₂_subset fun a ha u hu ↦ ?_)
  · obtain ⟨a, hau, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) u hu
    exact Set.mem_biUnion (mem_minimalVecsFinset_iff.mpr hmin) (mem_upperCone_iff.mpr hau)
  · exact hU (mem_upperCone_iff.mp hu) (mem_minimalVecsFinset_iff.mp ha).prop

/-! ### Positive integer weights and weighted formal power series -/

/-- Weighted inner product $w \cdot a = \sum_{j=1}^d w_j a_j$ on `Fin d → ℕ`. -/
def dotWeight {d : ℕ} (w a : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, w j * a j

/-- Definitional unfolding of `dotWeight`. -/
theorem dotWeight_def {d : ℕ} (w a : Fin d → ℕ) :
    dotWeight w a = ∑ j : Fin d, w j * a j :=
  rfl

/-- Evaluating `dotWeight` at the zero vector gives `0`. -/
@[simp]
theorem dotWeight_zero_right {d : ℕ} (w : Fin d → ℕ) :
    dotWeight w 0 = 0 := by
  simp [dotWeight_def]

/-- `dotWeight w` is additive in its vector argument. -/
@[simp]
theorem dotWeight_add_right {d : ℕ} (w a b : Fin d → ℕ) :
    dotWeight w (a + b) = dotWeight w a + dotWeight w b := by
  simp [dotWeight_def, mul_add, Finset.sum_add_distrib]

/-- `dotWeight w` is homogeneous with respect to `ℕ`-scalar multiplication. -/
theorem dotWeight_smul_right {d : ℕ} (c : ℕ) (w a : Fin d → ℕ) :
    dotWeight w (c • a) = c * dotWeight w a := by
  rw [dotWeight_def, dotWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Evaluating `dotWeight w` on a coordinate multiple `Pi.single j c` extracts `w j * c`. -/
theorem dotWeight_single_right {d : ℕ} (w : Fin d → ℕ) (j : Fin d) (c : ℕ) :
    dotWeight w (Pi.single j c) = w j * c := by
  rw [dotWeight_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For strictly positive integer weights `w`, each coordinate `u j` is bounded by
`dotWeight w u`. -/
private lemma coord_le_dotWeight {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j)
    (u : Fin d → ℕ) (j : Fin d) :
    u j ≤ dotWeight w u := by
  calc
    u j = 1 * u j := (one_mul (u j)).symm
    _ ≤ w j * u j := Nat.mul_le_mul_right (u j) (hw j)
    _ ≤ ∑ i : Fin d, w i * u i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (w i * u i)) (Finset.mem_univ j)
    _ = dotWeight w u := rfl

/-- For strictly positive integer weights `w`, every weight fiber `{u ∈ U | w · u = n}` is
finite. -/
theorem finite_weightFiber {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j)
    (U : Set (Fin d → ℕ)) (n : ℕ) :
    {u ∈ U | dotWeight w u = n}.Finite := by
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iic n).subset ?_
  rintro u ⟨-, rfl⟩ j -
  exact coord_le_dotWeight hw u j

/-- The weighted enumerating formal power series
$\sum_{n \ge 0} |\{u \in U : w \cdot u = n\}| X^n \in \mathbb{Z}\llbracket X \rrbracket$
associated to a subset `U ⊆ (Fin d → ℕ)` and weight vector `w`. -/
noncomputable def upperSetSeries {d : ℕ} (w : Fin d → ℕ) (U : Set (Fin d → ℕ)) :
    PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Set.ncard {u ∈ U | dotWeight w u = n} : ℤ)

/-- Definitional unfolding of `upperSetSeries`. -/
theorem upperSetSeries_def {d : ℕ} (w : Fin d → ℕ) (U : Set (Fin d → ℕ)) :
    upperSetSeries w U =
      PowerSeries.mk fun n ↦ (Set.ncard {u ∈ U | dotWeight w u = n} : ℤ) :=
  rfl

/-- The degree-`n` coefficient of `upperSetSeries w U` is the integer cardinality of the weight-`n`
fiber `{u ∈ U | dotWeight w u = n}`. -/
@[simp, grind =]
theorem coeff_upperSetSeries {d : ℕ} (w : Fin d → ℕ) (U : Set (Fin d → ℕ)) (n : ℕ) :
    PowerSeries.coeff n (upperSetSeries w U) = (Set.ncard {u ∈ U | dotWeight w u = n} : ℤ) := by
  simp [upperSetSeries_def]

/-- The weighted enumerating series of the empty subset is zero. -/
@[simp]
theorem upperSetSeries_empty {d : ℕ} (w : Fin d → ℕ) :
    upperSetSeries w (∅ : Set (Fin d → ℕ)) = 0 := by
  ext n
  simp

/-- Under the product topology on $\mathbb{Z}\llbracket X \rrbracket$, for strictly positive
weights `w`, the monomial family $u \mapsto X^{w \cdot u}$ over $u \in U$ has topological sum
`upperSetSeries w U`. -/
theorem hasSum_X_pow_dotWeight {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j)
    (U : Set (Fin d → ℕ)) :
    HasSum (fun u : U ↦ (PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1)
      (upperSetSeries w U) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hsub : {u : U | dotWeight w u.1 = n}.Finite :=
    ((finite_weightFiber hw U n).preimage Subtype.val_injective.injOn).subset
      fun u hu ↦ ⟨u.2, hu⟩
  let F : Finset U := hsub.toFinset
  have hsum : HasSum (fun u : U ↦ PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1))
      (∑ u ∈ F, PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1)) := by
    refine hasSum_sum_of_ne_finset_zero fun u hu ↦ ?_
    have hne : dotWeight w u.1 ≠ n := by
      simpa [F] using hu
    simp [PowerSeries.coeff_X_pow, hne.symm]
  have hval : (∑ u ∈ F, PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1)) =
      PowerSeries.coeff n (upperSetSeries w U) := by
    have hterm : ∑ u ∈ F, PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1) = (#F : ℤ) := by
      calc
        ∑ u ∈ F, PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1)
          = ∑ _u ∈ F, (1 : ℤ) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have heq : dotWeight w u.1 = n := by simpa [F] using hu
            simp [PowerSeries.coeff_X_pow, heq]
        _ = (#F : ℤ) := by simp
    have hcard : #F = Set.ncard {u ∈ U | dotWeight w u = n} := by
      have himg : Subtype.val '' (F : Set U) = {u ∈ U | dotWeight w u = n} := by
        ext v
        simp [F, and_comm]
      rw [← Set.ncard_coe_finset F, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    rw [hterm, coeff_upperSetSeries, hcard]
  rwa [hval] at hsum

/-- Under the product topology on $\mathbb{Z}\llbracket X \rrbracket$, for strictly positive
weights `w`, the monomial family $u \mapsto X^{w \cdot u}$ over $u \in U$ is summable. -/
theorem summable_X_pow_dotWeight {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j)
    (U : Set (Fin d → ℕ)) :
    Summable (fun u : U ↦ (PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1) :=
  (hasSum_X_pow_dotWeight hw U).summable

/-- Under the product topology on $\mathbb{Z}\llbracket X \rrbracket$, for strictly positive
weights `w`, the unconditional topological sum $\sum'_{u \in U} X^{w \cdot u}$ equals
`upperSetSeries w U`. -/
theorem tsum_X_pow_dotWeight_eq_upperSetSeries {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j)
    (U : Set (Fin d → ℕ)) :
    (∑' u : U, (PowerSeries.X : PowerSeries ℤ) ^ dotWeight w u.1) = upperSetSeries w U :=
  (hasSum_X_pow_dotWeight hw U).tsum_eq

/-! ### Coordinatewise maximum and inclusion–exclusion rational series -/

/-- Coordinatewise supremum $\bigvee S$ of a finite set `S` of vectors in `Fin d → ℕ` (with `0`
on the empty set). -/
def vecSup {d : ℕ} (S : Finset (Fin d → ℕ)) : Fin d → ℕ :=
  S.sup id

/-- Definitional unfolding of `vecSup`. -/
theorem vecSup_def {d : ℕ} (S : Finset (Fin d → ℕ)) :
    vecSup S = S.sup id :=
  rfl

/-- Evaluating `vecSup S` at coordinate `j` takes the `Finset.sup` of the `j`-th coordinates. -/
@[simp, grind =]
theorem vecSup_apply {d : ℕ} (S : Finset (Fin d → ℕ)) (j : Fin d) :
    vecSup S j = S.sup fun a ↦ a j :=
  Finset.sup_apply S id j

/-- For a nonempty finite set `S`, the `j`-th coordinate of `vecSup S` equals `Finset.sup'` of the
`j`-th coordinates. -/
theorem vecSup_apply_eq_sup' {d : ℕ} {S : Finset (Fin d → ℕ)} (hS : S.Nonempty) (j : Fin d) :
    vecSup S j = S.sup' hS fun a ↦ a j := by
  rw [vecSup_apply, Finset.sup'_eq_sup]

/-- For a nonempty finite set `S` of vectors in `Fin d → ℕ`, the intersection of the translated
orthants `upperCone a` over `a ∈ S` is the single translated orthant `upperCone (vecSup S)`. -/
theorem iInter_upperCone_eq_upperCone_vecSup {d : ℕ} {S : Finset (Fin d → ℕ)}
    (hS : S.Nonempty) :
    (⋂ a ∈ S, upperCone a) = upperCone (vecSup S) := by
  ext u
  simp only [Set.mem_iInter, mem_upperCone_iff]
  constructor
  · intro hu j
    rw [vecSup_apply_eq_sup' hS]
    exact Finset.sup'_le hS (fun a ↦ a j) fun a ha ↦ hu a ha j
  · intro hu a ha j
    exact (Finset.le_sup' (fun b : Fin d → ℕ ↦ b j) ha).trans
      ((vecSup_apply_eq_sup' hS j).symm.trans_le (hu j))

/-- The product denominator polynomial $\prod_{j=1}^d (1 - X^{w_j}) \in \mathbb{Z}[X]$ associated
to a weight vector `w`. -/
noncomputable def weightDenomPoly {d : ℕ} (w : Fin d → ℕ) : Polynomial ℤ :=
  ∏ j : Fin d, (1 - Polynomial.X ^ w j)

/-- Definitional unfolding of `weightDenomPoly`. -/
theorem weightDenomPoly_def {d : ℕ} (w : Fin d → ℕ) :
    weightDenomPoly w = ∏ j : Fin d, (1 - Polynomial.X ^ w j) :=
  rfl

/-- Coercing `weightDenomPoly w` to `PowerSeries ℤ` yields
$\prod_{j=1}^d (1 - X^{w_j}) \in \mathbb{Z}\llbracket X \rrbracket$. -/
theorem coe_weightDenomPoly {d : ℕ} (w : Fin d → ℕ) :
    (weightDenomPoly w : PowerSeries ℤ) =
      ∏ j : Fin d, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w j) := by
  rw [weightDenomPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- For strictly positive integer weights `w`, the constant coefficient of `weightDenomPoly w`
viewed in `PowerSeries ℤ` is `1`. -/
theorem constantCoeff_coe_weightDenomPoly {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j) :
    PowerSeries.constantCoeff (weightDenomPoly w : PowerSeries ℤ) = 1 := by
  rw [coe_weightDenomPoly, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (hw j).ne', sub_zero]

/-- For strictly positive integer weights `w`, `weightDenomPoly w` is a unit when coerced into
`PowerSeries ℤ`. -/
theorem isUnit_coe_weightDenomPoly {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j) :
    IsUnit (weightDenomPoly w : PowerSeries ℤ) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_coe_weightDenomPoly hw]
    exact isUnit_one

/-- The explicit inclusion–exclusion numerator polynomial
$A_U(X) = \sum_{\varnothing \ne S \subseteq M} (-1)^{|S|+1} X^{w \cdot \bigvee S} \in \mathbb{Z}[X]$
associated to `U ⊆ (Fin d → ℕ)` and weight vector `w`. -/
noncomputable def upperSetNumerator {d : ℕ} (w : Fin d → ℕ) (U : Set (Fin d → ℕ)) :
    Polynomial ℤ :=
  ∑ S ∈ (minimalVecsFinset U).powerset.filter Finset.Nonempty,
    (-1 : Polynomial ℤ) ^ (#S + 1) * Polynomial.X ^ dotWeight w (vecSup S)

/-- Definitional unfolding of `upperSetNumerator`. -/
theorem upperSetNumerator_def {d : ℕ} (w : Fin d → ℕ) (U : Set (Fin d → ℕ)) :
    upperSetNumerator w U =
      ∑ S ∈ (minimalVecsFinset U).powerset.filter Finset.Nonempty,
        (-1 : Polynomial ℤ) ^ (#S + 1) * Polynomial.X ^ dotWeight w (vecSup S) :=
  rfl

/-- Reformulation of `upperSetNumerator` using `ℤ`-scalar multiplication on `Polynomial ℤ`. -/
theorem upperSetNumerator_eq_sum_zsmul {d : ℕ} (w : Fin d → ℕ) (U : Set (Fin d → ℕ)) :
    upperSetNumerator w U =
      ∑ S ∈ (minimalVecsFinset U).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (#S + 1) • (Polynomial.X : Polynomial ℤ) ^ dotWeight w (vecSup S) := by
  rw [upperSetNumerator_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [zsmul_eq_mul]

/-- The inclusion–exclusion numerator polynomial of the empty set is `0`. -/
@[simp]
theorem upperSetNumerator_empty {d : ℕ} (w : Fin d → ℕ) :
    upperSetNumerator w (∅ : Set (Fin d → ℕ)) = 0 := by
  simp [upperSetNumerator_def, Finset.filter_singleton]

/-- Translating the ambient orthant by `b` multiplies `upperSetSeries w Set.univ` by
$X^{w \cdot b}$. -/
private lemma upperSetSeries_upperCone {d : ℕ} (w b : Fin d → ℕ) :
    upperSetSeries w (upperCone b) =
      (PowerSeries.X : PowerSeries ℤ) ^ dotWeight w b * upperSetSeries w Set.univ := by
  ext n
  rw [coeff_upperSetSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with hbn
  · rw [coeff_upperSetSeries]
    congr 1
    have himg : (b + ·) '' {v ∈ (Set.univ : Set (Fin d → ℕ)) | dotWeight w v = n - dotWeight w b} =
        {u ∈ upperCone b | dotWeight w u = n} := by
      ext u
      constructor
      · rintro ⟨v, ⟨-, hv⟩, rfl⟩
        exact ⟨mem_upperCone_iff.mpr fun j ↦ Nat.le_add_right (b j) (v j),
          by rw [dotWeight_add_right, hv, Nat.add_sub_of_le hbn]⟩
      · rintro ⟨hu, hwu⟩
        refine ⟨u - b, ⟨Set.mem_univ _, ?_⟩, ?_⟩
        · have hsub : u = b + (u - b) := by
            ext j
            exact (Nat.add_sub_of_le (mem_upperCone_iff.mp hu j)).symm
          have hadd : dotWeight w b + dotWeight w (u - b) = n := by
            rw [← dotWeight_add_right, ← hsub, hwu]
          omega
        · ext j
          exact Nat.add_sub_of_le (mem_upperCone_iff.mp hu j)
    rw [← himg, Set.ncard_image_of_injective _ (add_right_injective b)]
  · have h_empty : {u ∈ upperCone b | dotWeight w u = n} = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu, hwu⟩
      apply hbn
      rw [← hwu, dotWeight_def, dotWeight_def]
      exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left (w j) (mem_upperCone_iff.mp hu j)
    rw [h_empty, Set.ncard_empty, Nat.cast_zero]

/-- Multiplying `upperSetSeries w Set.univ` on `Fin (d + 1) → ℕ` by `1 - X ^ (w 0)` projects out
the first coordinate and leaves `upperSetSeries (Fin.tail w) Set.univ`. -/
private lemma one_sub_X_pow_mul_upperSetSeries_univ {d : ℕ} {w : Fin (d + 1) → ℕ}
    (hw : ∀ j, 0 < w j) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ w 0) * upperSetSeries w Set.univ =
      upperSetSeries (Fin.tail w) Set.univ := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_upperSetSeries, coeff_upperSetSeries,
    PowerSeries.coeff_X_pow_mul']
  set F : Set (Fin (d + 1) → ℕ) := {u ∈ Set.univ | dotWeight w u = n}
  set F₀ : Set (Fin (d + 1) → ℕ) := {u ∈ F | u 0 = 0}
  set F₁ : Set (Fin (d + 1) → ℕ) := {u ∈ F | 1 ≤ u 0}
  have hF_fin : F.Finite := finite_weightFiber hw Set.univ n
  have hF_union : F = F₀ ∪ F₁ := by
    ext u
    change (u ∈ Set.univ ∧ dotWeight w u = n) ↔
      ((u ∈ Set.univ ∧ dotWeight w u = n) ∧ u 0 = 0) ∨
      ((u ∈ Set.univ ∧ dotWeight w u = n) ∧ 1 ≤ u 0)
    simp only [Set.mem_univ, true_and]
    omega
  have hF_disj : Disjoint F₀ F₁ := by
    rw [Set.disjoint_left]
    intro u hu0 hu1
    exact absurd (hu0.2 ▸ hu1.2) (by decide)
  have hncard_union : F.ncard = F₀.ncard + F₁.ncard := by
    rw [hF_union, Set.ncard_union_eq hF_disj (hF_fin.subset fun _ h ↦ h.1)
      (hF_fin.subset fun _ h ↦ h.1)]
  have hF₀_card : F₀.ncard = {v ∈ (Set.univ : Set (Fin d → ℕ)) |
      dotWeight (Fin.tail w) v = n}.ncard := by
    let cons₀ : (Fin d → ℕ) → (Fin (d + 1) → ℕ) := fun v ↦ Fin.cons 0 v
    have hinj : Function.Injective cons₀ := fun v₁ v₂ h ↦ by
      ext i
      simpa [cons₀] using congr_fun h i.succ
    have himg : cons₀ '' {v ∈ (Set.univ : Set (Fin d → ℕ)) |
        dotWeight (Fin.tail w) v = n} = F₀ := by
      ext u
      constructor
      · rintro ⟨v, ⟨-, hv⟩, rfl⟩
        refine ⟨⟨Set.mem_univ _, ?_⟩, by simp [cons₀]⟩
        simp only [cons₀, dotWeight_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          mul_zero, zero_add]
        exact hv
      · rintro ⟨⟨-, hwu⟩, hu0⟩
        refine ⟨Fin.tail u, ⟨Set.mem_univ _, ?_⟩, ?_⟩
        · rw [dotWeight_def, Fin.sum_univ_succ, hu0, mul_zero, zero_add] at hwu
          exact hwu
        · simp only [cons₀]
          rw [← hu0, Fin.cons_self_tail]
    rw [← himg, Set.ncard_image_of_injective _ hinj]
  split_ifs with hwn
  · rw [coeff_upperSetSeries]
    have hF₁_card : F₁.ncard =
        {u ∈ (Set.univ : Set (Fin (d + 1) → ℕ)) | dotWeight w u = n - w 0}.ncard := by
      let shift : (Fin (d + 1) → ℕ) → (Fin (d + 1) → ℕ) :=
        fun u ↦ Fin.cons (u 0 + 1) (Fin.tail u)
      have hinj : Function.Injective shift := fun u₁ u₂ h ↦ by
        have h0 : u₁ 0 = u₂ 0 := Nat.succ.inj (by simpa [shift] using congr_fun h 0)
        have ht : Fin.tail u₁ = Fin.tail u₂ := by
          ext i
          simpa [shift] using congr_fun h i.succ
        rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, h0, ht]
      have himg : shift '' {u ∈ (Set.univ : Set (Fin (d + 1) → ℕ)) |
          dotWeight w u = n - w 0} = F₁ := by
        ext u
        constructor
        · rintro ⟨v, ⟨-, hvw⟩, rfl⟩
          refine ⟨⟨Set.mem_univ _, ?_⟩, by simp [shift]⟩
          have hv_sum : dotWeight w (shift v) = dotWeight w v + w 0 := by
            simp only [shift, dotWeight_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
              Fin.tail, mul_add, mul_one]
            omega
          rw [hv_sum, hvw, Nat.sub_add_cancel hwn]
        · rintro ⟨⟨-, hwu⟩, hu1⟩
          refine ⟨Fin.cons (u 0 - 1) (Fin.tail u), ⟨Set.mem_univ _, ?_⟩, ?_⟩
          · have hrestore : shift (Fin.cons (u 0 - 1) (Fin.tail u)) = u := by
              simp only [shift, Fin.cons_zero, Fin.tail_cons, Nat.sub_add_cancel hu1,
                Fin.cons_self_tail]
            have hsum : dotWeight w (Fin.cons (u 0 - 1) (Fin.tail u)) + w 0 = n := by
              have hstep : dotWeight w (shift (Fin.cons (u 0 - 1) (Fin.tail u))) =
                  dotWeight w (Fin.cons (u 0 - 1) (Fin.tail u)) + w 0 := by
                simp only [shift, dotWeight_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
                  Fin.tail, mul_add, mul_one]
                omega
              rw [← hstep, hrestore, hwu]
            omega
          · simp only [shift, Fin.cons_zero, Fin.tail_cons, Nat.sub_add_cancel hu1,
              Fin.cons_self_tail]
      rw [← himg, Set.ncard_image_of_injective _ hinj]
    change (F.ncard : ℤ) - _ = _
    rw [hncard_union, hF₀_card, hF₁_card]
    push_cast
    ring
  · have hF₁_empty : F₁ = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, hwu⟩, hu1⟩
      apply hwn
      calc
        w 0 = w 0 * 1 := (mul_one (w 0)).symm
        _ ≤ w 0 * u 0 := Nat.mul_le_mul_left (w 0) hu1
        _ ≤ ∑ j : Fin (d + 1), w j * u j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (w j * u j)) (Finset.mem_univ 0)
        _ = n := hwu
    change (F.ncard : ℤ) - 0 = _
    rw [sub_zero, hncard_union, hF₁_empty, Set.ncard_empty, add_zero, hF₀_card]

/-- For strictly positive integer weights `w`, the full orthant series `upperSetSeries w Set.univ`
is the multiplicative inverse of `weightDenomPoly w` in `PowerSeries ℤ`. -/
private lemma coe_weightDenomPoly_mul_upperSetSeries_univ {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ j, 0 < w j) :
    (weightDenomPoly w : PowerSeries ℤ) * upperSetSeries w Set.univ = 1 := by
  induction d with
  | zero =>
    rw [coe_weightDenomPoly, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    ext n
    rw [coeff_upperSetSeries, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn
      have huniv : {u ∈ (Set.univ : Set (Fin 0 → ℕ)) | dotWeight w u = 0} = Set.univ := by
        ext u
        simp [dotWeight_def]
      rw [huniv, Set.ncard_univ, Nat.card_unique, Nat.cast_one]
    · have hempty : {u ∈ (Set.univ : Set (Fin 0 → ℕ)) | dotWeight w u = n} = ∅ := by
        ext u
        simp [dotWeight_def, Ne.symm hn]
      rw [hempty, Set.ncard_empty, Nat.cast_zero]
  | succ d ih =>
    have hdenom : (weightDenomPoly w : PowerSeries ℤ) =
        (weightDenomPoly (Fin.tail w) : PowerSeries ℤ) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ w 0) := by
      rw [coe_weightDenomPoly, coe_weightDenomPoly, Fin.prod_univ_succ, mul_comm]
      rfl
    rw [hdenom, mul_assoc, one_sub_X_pow_mul_upperSetSeries_univ hw]
    exact ih fun j ↦ hw j.succ

/-- For strictly positive integer weights `w` and any base vector `b : Fin d → ℕ`, the weighted
enumerating series of the translated orthant `upperCone b` satisfies
$(\prod_{j=1}^d (1 - X^{w_j})) \sum_{u \in b + \mathbb{N}^d} X^{w \cdot u} = X^{w \cdot b}$. -/
theorem coe_weightDenomPoly_mul_upperSetSeries_upperCone {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ j, 0 < w j) (b : Fin d → ℕ) :
    (weightDenomPoly w : PowerSeries ℤ) * upperSetSeries w (upperCone b) =
      ((Polynomial.X ^ dotWeight w b : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [upperSetSeries_upperCone, ← mul_assoc, mul_comm (weightDenomPoly w : PowerSeries ℤ),
    mul_assoc, coe_weightDenomPoly_mul_upperSetSeries_univ hw, mul_one, Polynomial.coe_pow,
    Polynomial.coe_X]

/-- Finite inclusion–exclusion expansion of `upperSetSeries w U` as an alternating sum of cone
generating series over nonempty subsets of `minimalVecsFinset U`. -/
private lemma upperSetSeries_eq_sum_powerset_minimalVecsFinset {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ j, 0 < w j) {U : Set (Fin d → ℕ)} (hU : IsUpperSet U) :
    upperSetSeries w U =
      ∑ S ∈ (minimalVecsFinset U).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (#S + 1) • upperSetSeries w (upperCone (vecSup S)) := by
  classical
  ext n
  rw [map_sum]
  let B : Finset (Fin d → ℕ) := (finite_weightFiber hw Set.univ n).toFinset
  have hcard_ind : ∀ V : Set (Fin d → ℕ),
      (Set.ncard {u ∈ V | dotWeight w u = n} : ℤ) =
        ∑ u ∈ B, Set.indicator V (1 : (Fin d → ℕ) → ℤ) u := by
    intro V
    have hset : ((B.filter (· ∈ V) : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) =
        {u ∈ V | dotWeight w u = n} := by
      ext u
      simp [B, and_comm]
    rw [← hset, Set.ncard_coe_finset]
    calc
      (#(B.filter (· ∈ V)) : ℤ) = ∑ _u ∈ B.filter (· ∈ V), (1 : ℤ) := by simp
      _ = ∑ u ∈ B, Set.indicator V (1 : (Fin d → ℕ) → ℤ) u := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [Set.indicator]
  conv_lhs => rw [coeff_upperSetSeries, hcard_ind U, eq_biUnion_upperCone_minimalVecsFinset hU]
  calc
    ∑ u ∈ B, Set.indicator (⋃ a ∈ minimalVecsFinset U, upperCone a) (1 : (Fin d → ℕ) → ℤ) u
      = ∑ u ∈ B, ∑ S ∈ (minimalVecsFinset U).powerset.filter Finset.Nonempty,
          (-1 : ℤ) ^ (#S + 1) • Set.indicator (⋂ a ∈ S, upperCone a) (1 : (Fin d → ℕ) → ℤ) u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact Finset.indicator_biUnion_eq_sum_powerset (minimalVecsFinset U) upperCone 1 u
    _ = ∑ S ∈ (minimalVecsFinset U).powerset.filter Finset.Nonempty,
          (-1 : ℤ) ^ (#S + 1) •
            ∑ u ∈ B, Set.indicator (⋂ a ∈ S, upperCone a) (1 : (Fin d → ℕ) → ℤ) u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.smul_sum]
    _ = ∑ S ∈ (minimalVecsFinset U).powerset.filter Finset.Nonempty,
          PowerSeries.coeff n
            ((-1 : ℤ) ^ (#S + 1) • upperSetSeries w (upperCone (vecSup S))) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
        rw [iInter_upperCone_eq_upperCone_vecSup hSne, ← hcard_ind, map_zsmul, coeff_upperSetSeries]

/-- Polynomial-clearing form of the rational generating series for an upward-closed subset
$U \subseteq \mathbb{N}^d$: multiplying `upperSetSeries w U` by $\prod_{j=1}^d (1 - X^{w_j})$
produces the explicit integer polynomial `upperSetNumerator w U`. -/
theorem coe_weightDenomPoly_mul_upperSetSeries {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ j, 0 < w j) {U : Set (Fin d → ℕ)} (hU : IsUpperSet U) :
    (weightDenomPoly w : PowerSeries ℤ) * upperSetSeries w U =
      (upperSetNumerator w U : PowerSeries ℤ) := by
  rw [upperSetSeries_eq_sum_powerset_minimalVecsFinset hw hU, Finset.mul_sum]
  conv_rhs => rw [upperSetNumerator_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [zsmul_eq_mul, ← mul_assoc, mul_comm (weightDenomPoly w : PowerSeries ℤ), mul_assoc,
    coe_weightDenomPoly_mul_upperSetSeries_upperCone hw (vecSup S)]
  simp

/-- Explicit inverse-series form in $\mathbb{Z}\llbracket X \rrbracket$: for positive weights `w`
and upward-closed `U`, `upperSetSeries w U` equals `upperSetNumerator w U` times the formal
power-series inverse of `weightDenomPoly w`. -/
theorem upperSetSeries_eq_mul_invOfUnit {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ j, 0 < w j) {U : Set (Fin d → ℕ)} (hU : IsUpperSet U) :
    upperSetSeries w U =
      (upperSetNumerator w U : PowerSeries ℤ) *
        PowerSeries.invOfUnit (weightDenomPoly w : PowerSeries ℤ) 1 := by
  have hunit : PowerSeries.constantCoeff (weightDenomPoly w : PowerSeries ℤ) = (1 : ℤˣ) := by
    simpa using constantCoeff_coe_weightDenomPoly hw
  calc
    upperSetSeries w U
      = upperSetSeries w U *
          ((weightDenomPoly w : PowerSeries ℤ) *
            PowerSeries.invOfUnit (weightDenomPoly w : PowerSeries ℤ) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 hunit, mul_one]
    _ = ((weightDenomPoly w : PowerSeries ℤ) * upperSetSeries w U) *
          PowerSeries.invOfUnit (weightDenomPoly w : PowerSeries ℤ) 1 := by
        ring
    _ = (upperSetNumerator w U : PowerSeries ℤ) *
          PowerSeries.invOfUnit (weightDenomPoly w : PowerSeries ℤ) 1 := by
        rw [coe_weightDenomPoly_mul_upperSetSeries hw hU]

/-- Rational generating-series identity over $\mathbb{Q}\llbracket X \rrbracket$: mapping
`upperSetSeries w U` along $\mathbb{Z} \to \mathbb{Q}$ gives the fraction
`upperSetNumerator w U / weightDenomPoly w`. -/
theorem map_rat_upperSetSeries_eq_mul_inv {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ j, 0 < w j) {U : Set (Fin d → ℕ)} (hU : IsUpperSet U) :
    PowerSeries.map (algebraMap ℤ ℚ) (upperSetSeries w U) =
      ((upperSetNumerator w U).map (algebraMap ℤ ℚ) : PowerSeries ℚ) *
        ((weightDenomPoly w).map (algebraMap ℤ ℚ) : PowerSeries ℚ)⁻¹ := by
  have hconst :
      PowerSeries.constantCoeff ((weightDenomPoly w).map (algebraMap ℤ ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [Polynomial.polynomial_map_coe, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_coe_weightDenomPoly hw, map_one]
    exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, Polynomial.polynomial_map_coe,
    Polynomial.polynomial_map_coe, ← map_mul, mul_comm,
    coe_weightDenomPoly_mul_upperSetSeries hw hU]

/-- Existential rationality statement for upward-closed subsets $U \subseteq \mathbb{N}^d$: there
exists an integer polynomial $A_U(X) \in \mathbb{Z}[X]$ such that
$(\prod_{j=1}^d (1 - X^{w_j})) \sum_{u \in U} X^{w \cdot u} = A_U(X)$. -/
theorem exists_int_poly_upperSetSeries {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ j, 0 < w j) {U : Set (Fin d → ℕ)} (hU : IsUpperSet U) :
    ∃ A_U : Polynomial ℤ,
      (weightDenomPoly w : PowerSeries ℤ) * upperSetSeries w U = (A_U : PowerSeries ℤ) :=
  ⟨upperSetNumerator w U, coe_weightDenomPoly_mul_upperSetSeries hw hU⟩

/-! ### Non-degenerate two-dimensional benchmark sanity check -/

/-- The union of two incomparable translated cones
$((1, 0) + \mathbb{N}^2) \cup ((0, 2) + \mathbb{N}^2)$ in `Fin 2 → ℕ` is upward closed. -/
theorem isUpperSet_upperCone_pair_example :
    IsUpperSet (upperCone (![1, 0] : Fin 2 → ℕ) ∪ upperCone ![0, 2]) :=
  (isUpperSet_upperCone ![1, 0]).union (isUpperSet_upperCone ![0, 2])

/-- The finite set of coordinatewise minimal elements of
$((1, 0) + \mathbb{N}^2) \cup ((0, 2) + \mathbb{N}^2)$ is `{(1, 0), (0, 2)}`. -/
theorem minimalVecsFinset_upperCone_pair_example :
    minimalVecsFinset (upperCone (![1, 0] : Fin 2 → ℕ) ∪ upperCone ![0, 2]) =
      {![1, 0], ![0, 2]} := by
  ext u
  rw [mem_minimalVecsFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu | hu, hmin⟩
    · left
      rw [mem_upperCone_iff] at hu
      have ha_mem : (![1, 0] : Fin 2 → ℕ) ∈
          upperCone (![1, 0] : Fin 2 → ℕ) ∪ upperCone ![0, 2] :=
        Or.inl (mem_upperCone_iff.mpr le_rfl)
      exact le_antisymm (hmin ha_mem hu) hu
    · right
      rw [mem_upperCone_iff] at hu
      have hb_mem : (![0, 2] : Fin 2 → ℕ) ∈
          upperCone (![1, 0] : Fin 2 → ℕ) ∪ upperCone ![0, 2] :=
        Or.inr (mem_upperCone_iff.mpr le_rfl)
      exact le_antisymm (hmin hb_mem hu) hu
  · rintro (rfl | rfl)
    · refine ⟨Or.inl (mem_upperCone_iff.mpr le_rfl), fun v hv hvu ↦ ?_⟩
      rcases hv with hv | hv
      · exact mem_upperCone_iff.mp hv
      · exfalso
        have h1 : 2 ≤ v 1 := mem_upperCone_iff.mp hv 1
        have h2 : v 1 ≤ 0 := hvu 1
        omega
    · refine ⟨Or.inr (mem_upperCone_iff.mpr le_rfl), fun v hv hvu ↦ ?_⟩
      rcases hv with hv | hv
      · exfalso
        have h1 : 1 ≤ v 0 := mem_upperCone_iff.mp hv 0
        have h2 : v 0 ≤ 0 := hvu 0
        omega
      · exact mem_upperCone_iff.mp hv

/-- For $U = ((1, 0) + \mathbb{N}^2) \cup ((0, 2) + \mathbb{N}^2)$ and weights $w = (1, 2)$, the
inclusion–exclusion numerator polynomial is $X + X^4 - X^5$. -/
theorem upperSetNumerator_upperCone_pair_example :
    upperSetNumerator ![1, 2] (upperCone (![1, 0] : Fin 2 → ℕ) ∪ upperCone ![0, 2]) =
      Polynomial.X + Polynomial.X ^ 4 - Polynomial.X ^ 5 := by
  rw [upperSetNumerator_def, minimalVecsFinset_upperCone_pair_example]
  have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 2] := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  have hsub_ne : ({![1, 0]} : Finset (Fin 2 → ℕ)) ≠ {![0, 2]} := fun h ↦
    hne (Finset.singleton_injective h)
  have hpair_ne1 : ({![1, 0], ![0, 2]} : Finset (Fin 2 → ℕ)) ≠ {![1, 0]} := fun h ↦ by
    have hmem : (![0, 2] : Fin 2 → ℕ) ∈ ({![1, 0]} : Finset (Fin 2 → ℕ)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact hne.symm (Finset.mem_singleton.mp hmem)
  have hpair_ne2 : ({![1, 0], ![0, 2]} : Finset (Fin 2 → ℕ)) ≠ {![0, 2]} := fun h ↦ by
    have hmem : (![1, 0] : Fin 2 → ℕ) ∈ ({![0, 2]} : Finset (Fin 2 → ℕ)) :=
      h ▸ Finset.mem_insert_self _ _
    exact hne (Finset.mem_singleton.mp hmem)
  have hfilter :
      (({![1, 0], ![0, 2]} : Finset (Fin 2 → ℕ)).powerset.filter Finset.Nonempty) =
        {{![1, 0]}, {![0, 2]}, {![1, 0], ![0, 2]}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, hSne⟩
      have ha_or : ∀ x ∈ S, x = (![1, 0] : Fin 2 → ℕ) ∨ x = ![0, 2] := fun x hx ↦ by
        simpa using hS hx
      by_cases ha : (![1, 0] : Fin 2 → ℕ) ∈ S <;> by_cases hb : (![0, 2] : Fin 2 → ℕ) ∈ S
      · right; right
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨ha_or x, by rintro (rfl | rfl) <;> assumption⟩
      · left
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ (ha_or x hx).resolve_right fun hxb ↦ hb (hxb ▸ hx), fun hxa ↦ hxa ▸ ha⟩
      · right; left
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ (ha_or x hx).resolve_left fun hxa ↦ ha (hxa ▸ hx), fun hxb ↦ hxb ▸ hb⟩
      · obtain ⟨x, hx⟩ := hSne
        rcases ha_or x hx with rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl)
      · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
          Finset.singleton_nonempty _⟩
      · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)), Finset.singleton_nonempty _⟩
      · exact ⟨Finset.Subset.refl _, ⟨![1, 0], Finset.mem_insert_self _ _⟩⟩
  have hdot1 : dotWeight ![1, 2] (vecSup ({![1, 0]} : Finset (Fin 2 → ℕ))) = 1 := by
    simp [dotWeight_def, Fin.sum_univ_two, vecSup_def]
  have hdot2 : dotWeight ![1, 2] (vecSup ({![0, 2]} : Finset (Fin 2 → ℕ))) = 4 := by
    simp [dotWeight_def, Fin.sum_univ_two, vecSup_def]
  have hdot12 : dotWeight ![1, 2] (vecSup ({![1, 0], ![0, 2]} : Finset (Fin 2 → ℕ))) = 5 := by
    simp [dotWeight_def, Fin.sum_univ_two, vecSup_def]
  rw [hfilter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [Finset.card_singleton, Finset.card_singleton, Finset.card_pair hne, hdot1, hdot2, hdot12]
    ring
  · exact Finset.notMem_singleton.mpr hpair_ne2.symm
  · simp [hsub_ne, hpair_ne1.symm]

/-- Combined benchmark verification on $U = ((1, 0) + \mathbb{N}^2) \cup ((0, 2) + \mathbb{N}^2)$
with weights $w = (1, 2)$: $U$ is upward closed with minimal generating set $\{(1, 0), (0, 2)\}$,
numerator $X + X^4 - X^5$, and exact cleared generating-series identity
$(1 - X)(1 - X^2) \sum_{u \in U} X^{u_0 + 2 u_1} = X + X^4 - X^5$. -/
theorem upperCone_pair_benchmark :
    let U := upperCone (![1, 0] : Fin 2 → ℕ) ∪ upperCone ![0, 2]
    IsUpperSet U ∧
      minimalVecsFinset U = {![1, 0], ![0, 2]} ∧
      upperSetNumerator ![1, 2] U = Polynomial.X + Polynomial.X ^ 4 - Polynomial.X ^ 5 ∧
      (weightDenomPoly ![1, 2] : PowerSeries ℤ) * upperSetSeries ![1, 2] U =
        ((Polynomial.X + Polynomial.X ^ 4 - Polynomial.X ^ 5 : Polynomial ℤ) : PowerSeries ℤ) := by
  have hw : ∀ j : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) j := by
    intro j
    fin_cases j <;> simp
  refine ⟨isUpperSet_upperCone_pair_example, minimalVecsFinset_upperCone_pair_example,
    upperSetNumerator_upperCone_pair_example, ?_⟩
  rw [coe_weightDenomPoly_mul_upperSetSeries hw isUpperSet_upperCone_pair_example,
    upperSetNumerator_upperCone_pair_example]

end Papers.arxiv_2609_13305
