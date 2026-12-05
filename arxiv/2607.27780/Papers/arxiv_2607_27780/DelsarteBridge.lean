module

public import PaperLib.Analysis.Fourier.TorusDelsarte.Basic
public import PaperLib.Analysis.Fourier.TorusDelsarte.StrongDuality
public import Papers.arxiv_2607_27780.MinkowskiHyperbola

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial

/-!
# Torus Hyperbolic Packing and the Delsarte Extremal Bridge

This module formalizes Section 3 of Frederik Broucke, Máté Matolcsi, and Szilárd Gy. Révész,
*On a question of Gowers related to Littlewood's conjecture* (`arXiv:2607.27780v2`,
`hyperbola_version25-9.tex`, lines 189–234), connecting hyperbolic point packings on the compact
$d$-dimensional torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (`UnitAddTorus (Fin d)`) to the
primal and dual Delsarte extremal problems:

1. **Torus hyperbolic region $\mathcal{H}^d_\varepsilon \subseteq \mathbb{T}^d$**: definition of
   `torusHyperbolicRegion`, exact coordinate identification with
   $\{x \in [-1/2, 1/2)^d : |\prod_{i=1}^d x_i| < \varepsilon\}$ via
   `AddCircle.equivIco (1 : ℝ) (-1 / 2)`, openness, origin membership, and negation symmetry.
2. **Maximal torus packing number $N_d(\varepsilon)$**: definition of `torusPackingNumber`,
   attainment on a difference-avoiding `Finset`, and automatic finiteness together with the
   cardinality bound `S.ncard ≤ torusPackingNumber d ε` for arbitrary difference-avoiding subsets
   $S \subseteq \mathbb{T}^d$.
3. **Torus lattice packing $Z_\varepsilon$ and asymptotic size**: projection `toTorus`, injectivity
   and exact coordinate difference-norm preservation on $[-1/4, 1/4]^d$, construction of
   `torusLatticeSet`, difference avoidance from $\Lambda \cap H^d = \{0\}$, and the asymptotic
   count $\# Z_\varepsilon \sim (2^d\,\mathrm{vol}(\mathbb{R}^d/\Lambda)\,\varepsilon)^{-1}$ as
   $\varepsilon \to 0^+$.
4. **Delsarte strong duality, discrete packing bound, and explicit tent convolution witness**:
   strong duality $\mathcal{D}(\mathcal{H}^d_\varepsilon)\,\mathcal{D}'(\mathcal{H}^d_\varepsilon)
   = 1$ (Footnote 2 of `hyperbola_version25-9.tex`, line 214: the multiplicative formulation
   obtained by renormalizing the dual problem from standard linear programming strong duality),
   the pair-difference bound $N_d(\varepsilon) \le \mathcal{D}'(\mathcal{H}^d_\varepsilon)$,
   the box indicator `torusBoxIndicator` and continuous tent witness `hyperbolaTentWitness` with
   its exact torus autoconvolution identity $\varphi = \varepsilon^{-1} (\chi * \chi)$, the
   duality-free pairing bound $0 \le 1 - \varepsilon\,\nu(\mathbb{T}^d)$, and the order-of-magnitude
   estimate $N_d(\varepsilon) \asymp 1/\varepsilon$ on $(0, 2^{-d}]$.
5. **Asymptotic Delsarte constant bounds and three-dimensional witness**: two-sided bounds on
   $\mathcal{D}(\mathcal{H}^d_\varepsilon)$ and $\mathcal{D}'(\mathcal{H}^d_\varepsilon)$ in terms
   of $c_d = (\min \Delta_K)^{-1/2}$ as $\varepsilon \to 0^+$, together with a joint
   three-dimensional witness on $\mathbb{Q}(2\cos(2\pi/7))$ and `exampleLattice3D`.

## Main declarations

* `Papers.arxiv_2607_27780.torusHyperbolicRegion`,
  `Papers.arxiv_2607_27780.abs_equivIco_eq_norm`,
  `Papers.arxiv_2607_27780.mem_torusHyperbolicRegion_iff_equivIco`,
  `Papers.arxiv_2607_27780.isOpen_torusHyperbolicRegion`: open torus hyperbolic region
  $\mathcal{H}^d_\varepsilon$ and its $[-1/2, 1/2)^d$ coordinate identification.
* `Papers.arxiv_2607_27780.torusPackingNumber`,
  `Papers.arxiv_2607_27780.exists_finset_card_eq_torusPackingNumber`,
  `Papers.arxiv_2607_27780.card_le_torusPackingNumber`,
  `Papers.arxiv_2607_27780.finite_and_ncard_le_torusPackingNumber`: maximal torus packing number
  $N_d(\varepsilon)$, attainment, and arbitrary-subset finiteness and cardinality bounds.
* `Papers.arxiv_2607_27780.toTorus`, `Papers.arxiv_2607_27780.norm_toTorus_sub_apply`,
  `Papers.arxiv_2607_27780.injOn_toTorus_Icc_quarter`,
  `Papers.arxiv_2607_27780.torusLatticeSet`,
  `Papers.arxiv_2607_27780.isDifferenceAvoiding_torusLatticeSet`,
  `Papers.arxiv_2607_27780.tendsto_mul_card_torusLatticeSet`,
  `Papers.arxiv_2607_27780.card_torusLatticeSet_isEquivalent`: scaled lattice packing
  $Z_\varepsilon$ on $\mathbb{T}^d$, difference avoidance, and exact $\varepsilon \to 0^+$
  asymptotics.
* `Papers.arxiv_2607_27780.delsarte_strongDuality_torusHyperbolicRegion`,
  `Papers.arxiv_2607_27780.torusPackingNumber_le_delsarteDualConstant`,
  `Papers.arxiv_2607_27780.torusBoxIndicator`,
  `Papers.arxiv_2607_27780.hyperbolaTentWitness`,
  `Papers.arxiv_2607_27780.hyperbolaTentWitness_eq_conv`,
  `Papers.arxiv_2607_27780.hyperbolaTentWitness_mem_delsartePrimalSet`,
  `Papers.arxiv_2607_27780.integral_hyperbolaTentWitness`,
  `Papers.arxiv_2607_27780.one_sub_mul_toReal_univ_nonneg`,
  `Papers.arxiv_2607_27780.exists_torusPackingNumber_asymp`: Delsarte strong duality, explicit
  tent witness $\varphi = \varepsilon^{-1}(\chi * \chi)$, duality-free dual bound, and
  $N_d(\varepsilon) \asymp 1/\varepsilon$.
* `Papers.arxiv_2607_27780.eventually_delsarteConstant_torusHyperbolicRegion_bounds`,
  `Papers.arxiv_2607_27780.eventually_delsarteDualConstant_torusHyperbolicRegion_bounds`,
  `Papers.arxiv_2607_27780.nonvacuity_dimension_three_delsarte_and_lattice`: asymptotic bounds on
  $\mathcal{D}(\mathcal{H}^d_\varepsilon)$ and $\mathcal{D}'(\mathcal{H}^d_\varepsilon)$ as
  $\varepsilon \to 0^+$ and concrete $d = 3$ certification.

## Source correspondence

* `hyperbola_version25-9.tex` (`arXiv:2607.27780v2`, Section 3):
  * Lines 190–193 ($\mathcal{H}^d_\varepsilon$ on $\mathbb{T}^d \cong [-1/2, 1/2)^d$):
    `Papers.arxiv_2607_27780.torusHyperbolicRegion`,
    `Papers.arxiv_2607_27780.abs_equivIco_eq_norm`,
    `Papers.arxiv_2607_27780.mem_torusHyperbolicRegion_iff_equivIco`,
    `Papers.arxiv_2607_27780.isOpen_torusHyperbolicRegion`,
    `Papers.arxiv_2607_27780.zero_mem_torusHyperbolicRegion`,
    `Papers.arxiv_2607_27780.neg_mem_torusHyperbolicRegion`.
  * Line 194 ($N_d(\varepsilon)$): `Papers.arxiv_2607_27780.torusPackingNumber`,
    `Papers.arxiv_2607_27780.exists_finset_card_eq_torusPackingNumber`,
    `Papers.arxiv_2607_27780.card_le_torusPackingNumber`,
    `Papers.arxiv_2607_27780.finite_and_ncard_le_torusPackingNumber`.
  * Lines 195–199 ($Z_\varepsilon$ and asymptotic lattice count):
    `Papers.arxiv_2607_27780.toTorus`, `Papers.arxiv_2607_27780.norm_toTorus_sub_apply`,
    `Papers.arxiv_2607_27780.injOn_toTorus_Icc_quarter`,
    `Papers.arxiv_2607_27780.torusLatticeSet`,
    `Papers.arxiv_2607_27780.isDifferenceAvoiding_torusLatticeSet`,
    `Papers.arxiv_2607_27780.card_torusLatticeSet_le_torusPackingNumber`,
    `Papers.arxiv_2607_27780.tendsto_mul_card_torusLatticeSet`,
    `Papers.arxiv_2607_27780.card_torusLatticeSet_isEquivalent`.
  * Lines 201–220 (primal and dual Delsarte constants, strong duality and Footnote 2, and
    $\nu = (\# Z)^{-1} \delta_Z * \delta_{-Z}$):
    `Papers.arxiv_2607_27780.delsarte_strongDuality_torusHyperbolicRegion`,
    `Papers.arxiv_2607_27780.delsarteDualConstant_torusHyperbolicRegion_eq_inv`,
    `Papers.arxiv_2607_27780.delsarteMeasureOfFinset_mem_delsarteDualSet_torusHyperbolicRegion`,
    `Papers.arxiv_2607_27780.torusPackingNumber_le_delsarteDualConstant`.
  * Lines 222–231 ($\varphi = \varepsilon^{-1}(\chi * \chi)$, duality-free pairing, and
    $N_d(\varepsilon) \asymp 1/\varepsilon$):
    `Papers.arxiv_2607_27780.torusBoxIndicator`,
    `Papers.arxiv_2607_27780.torusBoxSet_eq_equivIco_Icc`,
    `Papers.arxiv_2607_27780.hyperbolaTentWitness`,
    `Papers.arxiv_2607_27780.hyperbolaTentWitness_eq_conv`,
    `Papers.arxiv_2607_27780.integral_hyperbolaTentWitness`,
    `Papers.arxiv_2607_27780.hyperbolaTentWitness_mem_delsartePrimalSet`,
    `Papers.arxiv_2607_27780.le_delsarteConstant_torusHyperbolicRegion`,
    `Papers.arxiv_2607_27780.integral_hyperbolaTentWitness_sub_univ_eq`,
    `Papers.arxiv_2607_27780.one_sub_mul_toReal_univ_nonneg`,
    `Papers.arxiv_2607_27780.delsarteDualConstant_torusHyperbolicRegion_le`,
    `Papers.arxiv_2607_27780.torusPackingNumber_le_one_div`,
    `Papers.arxiv_2607_27780.exists_torusPackingNumber_asymp`.
  * Lines 232–234 (asymptotic bounds on $\mathcal{D}(\mathcal{H}^d_\varepsilon)$ and
    $\mathcal{D}'(\mathcal{H}^d_\varepsilon)$ as $\varepsilon \to 0^+$):
    `Papers.arxiv_2607_27780.eventually_delsarteConstant_torusHyperbolicRegion_bounds`,
    `Papers.arxiv_2607_27780.eventually_delsarteDualConstant_torusHyperbolicRegion_bounds`,
    `Papers.arxiv_2607_27780.nonvacuity_dimension_three_delsarte_and_lattice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27780

open Filter MeasureTheory Set PaperLib
open scoped ComplexConjugate ENNReal Finset Topology

/-! ### 1. The Torus Hyperbolic Region $\mathcal{H}^d_\varepsilon \subseteq \mathbb{T}^d$ -/

section TorusHyperbolicRegion

/-- The open torus hyperbolic region
$\mathcal{H}^d_\varepsilon = \{x \in \mathbb{T}^d : \prod_{i=1}^d \|x_i\| < \varepsilon\}$
on `UnitAddTorus (Fin d) = (ℝ / ℤ)^(Fin d)`. -/
def torusHyperbolicRegion (d : ℕ) (ε : ℝ) : Set (UnitAddTorus (Fin d)) :=
  { x | (∏ i : Fin d, ‖x i‖) < ε }

/-- Definitional unfolding of `Papers.arxiv_2607_27780.torusHyperbolicRegion`. -/
theorem torusHyperbolicRegion_def (d : ℕ) (ε : ℝ) :
    torusHyperbolicRegion d ε = { x | (∏ i : Fin d, ‖x i‖) < ε } := by rfl

@[simp, grind =]
theorem mem_torusHyperbolicRegion_iff {d : ℕ} {ε : ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ torusHyperbolicRegion d ε ↔ (∏ i : Fin d, ‖x i‖) < ε := by rfl

/-- Under the fundamental-domain bijection `AddCircle.equivIco (1 : ℝ) (-1 / 2)` from
`UnitAddCircle` onto $[-1/2, 1/2)$, the absolute value of the representative equals the quotient
norm on `UnitAddCircle`. -/
theorem abs_equivIco_eq_norm (u : UnitAddCircle) :
    |(AddCircle.equivIco (1 : ℝ) (-1 / 2) u : ℝ)| = ‖u‖ := by
  set t : ℝ := (AddCircle.equivIco (1 : ℝ) (-1 / 2) u : ℝ)
  have ht : t ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIco (1 : ℝ) (-1 / 2) u).2
  have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcoe : (t : UnitAddCircle) = u := AddCircle.coe_equivIco
  rw [← hcoe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using habs)]

/-- Coordinate identification of `torusHyperbolicRegion d ε` via $\mathbb{T}^d \cong [-1/2, 1/2)^d$:
$x \in \mathcal{H}^d_\varepsilon$ if and only if the product of its $[-1/2, 1/2)$ coordinates has
absolute value strictly less than $\varepsilon$. -/
theorem mem_torusHyperbolicRegion_iff_equivIco {d : ℕ} {ε : ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ torusHyperbolicRegion d ε ↔
      |∏ i : Fin d, (AddCircle.equivIco (1 : ℝ) (-1 / 2) (x i) : ℝ)| < ε := by
  rw [mem_torusHyperbolicRegion_iff, Finset.abs_prod]
  simp_rw [abs_equivIco_eq_norm]

/-- The torus hyperbolic region $\mathcal{H}^d_\varepsilon \subseteq \mathbb{T}^d$ is open. -/
theorem isOpen_torusHyperbolicRegion (d : ℕ) (ε : ℝ) :
    IsOpen (torusHyperbolicRegion d ε) :=
  isOpen_lt
    (continuous_finsetProd Finset.univ fun i _ ↦ continuous_norm.comp (continuous_apply i))
    continuous_const

/-- For $d > 0$ and $\varepsilon > 0$, the origin $0 \in \mathbb{T}^d$ belongs to
$\mathcal{H}^d_\varepsilon$. -/
theorem zero_mem_torusHyperbolicRegion {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    (0 : UnitAddTorus (Fin d)) ∈ torusHyperbolicRegion d ε := by
  rw [mem_torusHyperbolicRegion_iff, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp)]
  exact hε

/-- The torus hyperbolic region $\mathcal{H}^d_\varepsilon$ is symmetric under negation. -/
theorem neg_mem_torusHyperbolicRegion {d : ℕ} {ε : ℝ} {x : UnitAddTorus (Fin d)}
    (hx : x ∈ torusHyperbolicRegion d ε) :
    -x ∈ torusHyperbolicRegion d ε := by
  simpa [mem_torusHyperbolicRegion_iff] using hx

end TorusHyperbolicRegion

/-! ### 2. Maximal Torus Packing Number $N_d(\varepsilon)$ -/

section TorusPackingNumber

/-- Maximal cardinality $N_d(\varepsilon)$ of a finite subset $Z \subseteq \mathbb{T}^d$ whose
distinct elements satisfy $x - y \notin \mathcal{H}^d_\varepsilon$. -/
noncomputable def torusPackingNumber (d : ℕ) (ε : ℝ) : ℕ :=
  sSup { n : ℕ | ∃ Z : Finset (UnitAddTorus (Fin d)),
    Z.card = n ∧ Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z }

/-- Definitional unfolding of `Papers.arxiv_2607_27780.torusPackingNumber`. -/
theorem torusPackingNumber_def (d : ℕ) (ε : ℝ) :
    torusPackingNumber d ε =
      sSup { n : ℕ | ∃ Z : Finset (UnitAddTorus (Fin d)),
        Z.card = n ∧ Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z } := by rfl

/-- The set of cardinalities of finite $\mathcal{H}^d_\varepsilon$-difference-avoiding subsets of
$\mathbb{T}^d$ is nonempty (containing $1$, witnessed by $\{0\}$). -/
theorem torusPackingCardSet_nonempty (d : ℕ) (ε : ℝ) :
    { n : ℕ | ∃ Z : Finset (UnitAddTorus (Fin d)),
      Z.card = n ∧ Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z }.Nonempty :=
  ⟨1, {0}, Finset.card_singleton 0,
    (Finset.isDifferenceAvoiding_iff _ _).mpr fun _ hx _ hy hne ↦
      False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))⟩

/-- For $d > 0$ and $\varepsilon > 0$, the set of cardinalities of finite
$\mathcal{H}^d_\varepsilon$-difference-avoiding subsets of $\mathbb{T}^d$ is bounded above by
$\lfloor \mathcal{D}'(\mathcal{H}^d_\varepsilon) \rfloor$. -/
theorem bddAbove_torusPackingCardSet {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    BddAbove { n : ℕ | ∃ Z : Finset (UnitAddTorus (Fin d)),
      Z.card = n ∧ Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z } := by
  refine ⟨⌊UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε)⌋₊, ?_⟩
  rintro n ⟨Z, rfl, havoid⟩
  exact Nat.le_floor <| UnitAddTorus.card_le_delsarteDualConstant_of_isOpen
    (isOpen_torusHyperbolicRegion d ε) (zero_mem_torusHyperbolicRegion hd hε) havoid

/-- **Attainment of $N_d(\varepsilon)$**: for $d > 0$ and $\varepsilon > 0$, there exists a finite
$\mathcal{H}^d_\varepsilon$-difference-avoiding subset $Z \subseteq \mathbb{T}^d$ of cardinality
`torusPackingNumber d ε`. -/
theorem exists_finset_card_eq_torusPackingNumber {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ Z : Finset (UnitAddTorus (Fin d)),
      Z.card = torusPackingNumber d ε ∧
        Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z :=
  Nat.sSup_mem (torusPackingCardSet_nonempty d ε) (bddAbove_torusPackingCardSet hd hε)

/-- Every finite $\mathcal{H}^d_\varepsilon$-difference-avoiding subset $Z \subseteq \mathbb{T}^d$
has cardinality at most `torusPackingNumber d ε` when $d > 0$ and $\varepsilon > 0$. -/
theorem card_le_torusPackingNumber {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {Z : Finset (UnitAddTorus (Fin d))}
    (hZ : Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z) :
    Z.card ≤ torusPackingNumber d ε :=
  le_csSup (bddAbove_torusPackingCardSet hd hε) ⟨Z, rfl, hZ⟩

/-- For $d > 0$ and $\varepsilon > 0$, `1 ≤ torusPackingNumber d ε`. -/
theorem one_le_torusPackingNumber {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    1 ≤ torusPackingNumber d ε := by
  have h0 : Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε)
      ({0} : Finset (UnitAddTorus (Fin d))) :=
    (Finset.isDifferenceAvoiding_iff _ _).mpr fun _ hx _ hy hne ↦
      False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
  simpa using card_le_torusPackingNumber hd hε h0

/-- **Arbitrary-subset packing bound**: for $d > 0$ and $\varepsilon > 0$, any subset
$S \subseteq \mathbb{T}^d$ (not assumed finite a priori) whose distinct elements satisfy
$x - y \notin \mathcal{H}^d_\varepsilon$ is automatically finite and satisfies
`S.ncard ≤ torusPackingNumber d ε`. -/
theorem finite_and_ncard_le_torusPackingNumber {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {S : Set (UnitAddTorus (Fin d))}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x - y ∉ torusHyperbolicRegion d ε) :
    S.Finite ∧ S.ncard ≤ torusPackingNumber d ε := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨Z, hZS, hZcard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (torusPackingNumber d ε + 1)
    have havoid : Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z :=
      (Finset.isDifferenceAvoiding_iff _ _).mpr fun x hx y hy hxy ↦
        hS x (hZS hx) y (hZS hy) hxy
    have hle := card_le_torusPackingNumber hd hε havoid
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  refine card_le_torusPackingNumber hd hε ?_
  rw [Finset.isDifferenceAvoiding_iff]
  intro x hx y hy hxy
  exact hS x (hfin.mem_toFinset.mp hx) y (hfin.mem_toFinset.mp hy) hxy

end TorusPackingNumber

/-! ### 3. Torus Lattice Packing $Z_\varepsilon$ and Asymptotic Count -/

section TorusLatticePacking

/-- Canonical quotient projection $\mathbb{R}^d \to \mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$. -/
def toTorus {d : ℕ} (u : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i ↦ (u i : UnitAddCircle)

/-- Definitional unfolding of `Papers.arxiv_2607_27780.toTorus`. -/
theorem toTorus_def {d : ℕ} (u : Fin d → ℝ) :
    toTorus u = fun i ↦ (u i : UnitAddCircle) := by rfl

@[simp, grind =]
theorem toTorus_apply {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    toTorus u i = (u i : UnitAddCircle) := by rfl

@[simp, grind =]
theorem toTorus_zero (d : ℕ) : toTorus (0 : Fin d → ℝ) = 0 := by
  ext i; simp [toTorus]

@[simp, grind =]
theorem toTorus_add {d : ℕ} (u v : Fin d → ℝ) :
    toTorus (u + v) = toTorus u + toTorus v := by
  ext i; simp [toTorus]

@[simp, grind =]
theorem toTorus_sub {d : ℕ} (u v : Fin d → ℝ) :
    toTorus (u - v) = toTorus u - toTorus v := by
  ext i; simp [toTorus]

@[simp, grind =]
theorem toTorus_neg {d : ℕ} (u : Fin d → ℝ) :
    toTorus (-u) = -toTorus u := by
  ext i; simp [toTorus]

/-- Continuity of `toTorus : (Fin d → ℝ) → UnitAddTorus (Fin d)`. -/
theorem continuous_toTorus (d : ℕ) : Continuous (toTorus (d := d)) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)

/-- On $[-1/4, 1/4]^d$, coordinatewise torus norms of differences coincide with Euclidean
coordinatewise absolute differences: $\|(u - v)_i\|_{\mathbb{T}} = |u_i - v_i|$. -/
theorem norm_toTorus_sub_apply {d : ℕ} {u v : Fin d → ℝ}
    (hu : u ∈ Set.Icc (fun _ : Fin d ↦ (-1 / 4 : ℝ)) (fun _ ↦ 1 / 4))
    (hv : v ∈ Set.Icc (fun _ : Fin d ↦ (-1 / 4 : ℝ)) (fun _ ↦ 1 / 4)) (i : Fin d) :
    ‖(toTorus u - toTorus v) i‖ = |u i - v i| := by
  have habs : |u i - v i| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hu.1 i, hv.2 i], by linarith [hu.2 i, hv.1 i]⟩
  rw [← toTorus_sub, toTorus_apply]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using habs)

/-- The projection `toTorus` is injective on $[-1/4, 1/4]^d$. -/
theorem injOn_toTorus_Icc_quarter (d : ℕ) :
    Set.InjOn (toTorus (d := d)) (Set.Icc (fun _ : Fin d ↦ (-1 / 4 : ℝ)) (fun _ ↦ 1 / 4)) := by
  intro u hu v hv huv
  ext i
  have hnorm : ‖(toTorus u - toTorus v) i‖ = 0 := by simp [huv]
  rw [norm_toTorus_sub_apply hu hv i, abs_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

private lemma finite_lattice_inter_Icc {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] (a b : Fin d → ℝ) :
    ((Λ : Set (Fin d → ℝ)) ∩ Set.Icc a b).Finite := by
  have : DiscreteTopology Λ.toAddSubgroup := ‹DiscreteTopology Λ›
  change ((Λ.toAddSubgroup : Set (Fin d → ℝ)) ∩ Set.Icc a b).Finite
  rw [Set.inter_comm]
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    isCompact_Icc.isBounded inferInstance

/-- The scaled lattice torus packing
$$Z_\varepsilon = \bigl\{\mathrm{toTorus}(\varepsilon^{1/d}\lambda) :
  \lambda \in \Lambda \cap [-\varepsilon^{-1/d}/4, \varepsilon^{-1/d}/4]^d\bigr\} \subseteq
  \mathbb{T}^d.$$ -/
noncomputable def torusLatticeSet {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    (ε : ℝ) : Finset (UnitAddTorus (Fin d)) := by
  classical
  exact (finite_lattice_inter_Icc Λ
    (fun _ ↦ -(ε ^ (-(1 / (d : ℝ))) / 4))
    (fun _ ↦ ε ^ (-(1 / (d : ℝ))) / 4)).toFinset.image
    (fun v ↦ toTorus ((ε ^ (1 / (d : ℝ))) • v))

/-- Definitional unfolding of `Papers.arxiv_2607_27780.torusLatticeSet` via its underlying set
coercion. -/
theorem torusLatticeSet_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    (ε : ℝ) :
    (torusLatticeSet Λ ε : Set (UnitAddTorus (Fin d))) =
      (fun v ↦ toTorus ((ε ^ (1 / (d : ℝ))) • v)) ''
        ((Λ : Set (Fin d → ℝ)) ∩
          Set.Icc (fun _ : Fin d ↦ -(ε ^ (-(1 / (d : ℝ))) / 4))
            (fun _ ↦ ε ^ (-(1 / (d : ℝ))) / 4)) := by
  classical
  ext x
  simp [torusLatticeSet]

@[simp, grind =]
theorem mem_torusLatticeSet_iff {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    {ε : ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ torusLatticeSet Λ ε ↔
      ∃ v ∈ Λ,
        v ∈ Set.Icc (fun _ : Fin d ↦ -(ε ^ (-(1 / (d : ℝ))) / 4))
          (fun _ ↦ ε ^ (-(1 / (d : ℝ))) / 4) ∧
        toTorus ((ε ^ (1 / (d : ℝ))) • v) = x := by
  rw [← Finset.mem_coe, torusLatticeSet_def]
  simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe]
  tauto

private lemma rpow_one_div_pow {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) :
    (ε ^ (1 / (d : ℝ))) ^ d = ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

private lemma smul_mem_Icc_quarter_of_mem_box {d : ℕ} {ε : ℝ} (hε : 0 < ε) {v : Fin d → ℝ}
    (hv : v ∈ Set.Icc (fun _ : Fin d ↦ -(ε ^ (-(1 / (d : ℝ))) / 4))
      (fun _ ↦ ε ^ (-(1 / (d : ℝ))) / 4)) :
    ((ε ^ (1 / (d : ℝ))) • v) ∈ Set.Icc (fun _ : Fin d ↦ (-1 / 4 : ℝ)) (fun _ ↦ 1 / 4) := by
  set s : ℝ := ε ^ (1 / (d : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hε _
  have hinv : ε ^ (-(1 / (d : ℝ))) = s⁻¹ := Real.rpow_neg hε.le _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlo : -(s⁻¹ / 4) ≤ v i := hinv ▸ hv.1 i
    have hm := mul_le_mul_of_nonneg_left hlo hs_pos.le
    calc (-1 / 4 : ℝ) = s * -(s⁻¹ / 4) := by field_simp [hs_pos.ne']
      _ ≤ s * v i := hm
  · have hhi : v i ≤ s⁻¹ / 4 := hinv ▸ hv.2 i
    have hm := mul_le_mul_of_nonneg_left hhi hs_pos.le
    calc s * v i ≤ s * (s⁻¹ / 4) := hm
      _ = 1 / 4 := by field_simp [hs_pos.ne']

/-- **Difference avoidance of `torusLatticeSet`**: if $d > 0$, $\varepsilon > 0$, and
$\Lambda \cap H^d = \{0\}$, then distinct points of `torusLatticeSet Λ ε` have torus difference
outside $\mathcal{H}^d_\varepsilon$. -/
theorem isDifferenceAvoiding_torusLatticeSet {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)}
    [DiscreteTopology Λ] {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hΛ : (Λ : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0}) :
    Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) (torusLatticeSet Λ ε) := by
  rw [Finset.isDifferenceAvoiding_iff]
  intro x hx y hy hxy hmem
  obtain ⟨u, huΛ, hu_box, rfl⟩ := (mem_torusLatticeSet_iff Λ).mp hx
  obtain ⟨v, hvΛ, hv_box, rfl⟩ := (mem_torusLatticeSet_iff Λ).mp hy
  have huv_ne : u ≠ v := fun h ↦ hxy (by rw [h])
  have hdiff_notH : u - v ∉ hyperbolicRegion d := fun hH ↦
    sub_ne_zero.mpr huv_ne (Set.mem_singleton_iff.mp (hΛ ▸ ⟨Λ.sub_mem huΛ hvΛ, hH⟩))
  have hprod_ge : 1 ≤ ∏ i : Fin d, |(u - v) i| := by
    rw [← Finset.abs_prod]
    exact one_le_abs_prod_of_notMem_hyperbolicRegion hdiff_notH
  have hu_q := smul_mem_Icc_quarter_of_mem_box hε hu_box
  have hv_q := smul_mem_Icc_quarter_of_mem_box hε hv_box
  set s : ℝ := ε ^ (1 / (d : ℝ))
  have hs_nn : 0 ≤ s := Real.rpow_nonneg hε.le _
  have hcoord (i : Fin d) :
      ‖(toTorus (s • u) - toTorus (s • v)) i‖ = s * |(u - v) i| := by
    rw [norm_toTorus_sub_apply hu_q hv_q i]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg hs_nn]
  rw [mem_torusHyperbolicRegion_iff] at hmem
  simp_rw [hcoord] at hmem
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    rpow_one_div_pow hd hε.le] at hmem
  linarith [le_mul_of_one_le_right hε.le hprod_ge]

/-- Lower bound on `torusPackingNumber d ε` from any discrete $\mathbb{Z}$-submodule $\Lambda$ with
$\Lambda \cap H^d = \{0\}$. -/
theorem card_torusLatticeSet_le_torusPackingNumber {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)}
    [DiscreteTopology Λ] {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hΛ : (Λ : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0}) :
    (torusLatticeSet Λ ε).card ≤ torusPackingNumber d ε :=
  card_le_torusPackingNumber hd hε (isDifferenceAvoiding_torusLatticeSet hd hε hΛ)

private lemma card_torusLatticeSet_eq_natCard {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] {ε : ℝ} (hε : 0 < ε) :
    (torusLatticeSet Λ ε).card =
      Nat.card ↥((Λ : Set (Fin d → ℝ)) ∩
        Set.Icc (fun _ : Fin d ↦ -(ε ^ (-(1 / (d : ℝ))) / 4))
          (fun _ ↦ ε ^ (-(1 / (d : ℝ))) / 4)) := by
  classical
  let S : Set (Fin d → ℝ) := (Λ : Set (Fin d → ℝ)) ∩
    Set.Icc (fun _ : Fin d ↦ -(ε ^ (-(1 / (d : ℝ))) / 4))
      (fun _ ↦ ε ^ (-(1 / (d : ℝ))) / 4)
  have hfin : S.Finite := finite_lattice_inter_Icc Λ _ _
  have hinj : Set.InjOn (fun v : Fin d → ℝ ↦ toTorus ((ε ^ (1 / (d : ℝ))) • v)) S := by
    intro u hu v hv huv
    have hsmul := injOn_toTorus_Icc_quarter d (smul_mem_Icc_quarter_of_mem_box hε hu.2)
      (smul_mem_Icc_quarter_of_mem_box hε hv.2) huv
    exact smul_right_injective (Fin d → ℝ) (Real.rpow_pos_of_pos hε _).ne' hsmul
  have hcard_img : (torusLatticeSet Λ ε).card = hfin.toFinset.card := by
    unfold torusLatticeSet
    exact Finset.card_image_of_injOn (by simpa [S] using hinj)
  change (torusLatticeSet Λ ε).card = Nat.card S
  rw [hcard_img, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hfin]

private lemma setOf_norm_pow_le_eq_Icc {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    {x : Fin d → ℝ | ‖x‖ ^ d ≤ t ^ d} =
      Set.Icc (fun _ : Fin d ↦ -t) (fun _ ↦ t) := by
  ext x
  rw [Set.mem_ofPred_eq, pow_le_pow_iff_left₀ (norm_nonneg x) ht hd.ne',
    pi_norm_le_iff_of_nonneg ht, Set.mem_Icc, Pi.le_def, Pi.le_def]
  simp_rw [Real.norm_eq_abs, abs_le]
  exact forall_and

/-- **Asymptotic lattice packing limit**: for any full-rank lattice $\Lambda \subseteq \mathbb{R}^d$
($d > 0$), $\varepsilon \cdot \# Z_\varepsilon \to (2^d\,\mathrm{covol}(\Lambda))^{-1}$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_mul_card_torusLatticeSet {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ ε * ((torusLatticeSet Λ ε).card : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((2 ^ d * ZLattice.covolume Λ)⁻¹)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let F : (Fin d → ℝ) → ℝ := fun x ↦ ‖x‖ ^ d
  have hunit : {x ∈ (Set.univ : Set (Fin d → ℝ)) | F x ≤ 1} =
      Metric.closedBall (0 : Fin d → ℝ) 1 := by
    ext x
    simp only [Set.mem_univ, true_and, F, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
    exact pow_le_one_iff_of_nonneg (norm_nonneg x) hd.ne'
  have hunit_Icc : {x ∈ (Set.univ : Set (Fin d → ℝ)) | F x ≤ 1} =
      Set.Icc (-1 : Fin d → ℝ) 1 := by
    have h1 := setOf_norm_pow_le_eq_Icc hd zero_le_one
    rw [one_pow] at h1
    simpa [F, Pi.neg_def, Pi.one_def] using h1
  have hfront : volume (frontier {x : Fin d → ℝ | x ∈ (Set.univ : Set (Fin d → ℝ)) ∧ F x ≤ 1}) =
      0 := by
    rw [hunit]
    exact measure_mono_null Metric.frontier_closedBall_subset_sphere
      (Measure.addHaar_sphere_of_ne_zero volume (0 : Fin d → ℝ) one_ne_zero)
  have hvol : volume.real {x ∈ (Set.univ : Set (Fin d → ℝ)) | F x ≤ 1} = (2 : ℝ) ^ d := by
    rw [hunit_Icc, measureReal_def,
      Real.volume_Icc_pi_toReal (a := (-1 : Fin d → ℝ)) (b := 1) (fun _ ↦ by norm_num)]
    norm_num
  have hcov_tendsto := ZLattice.covolume.tendsto_card_le_div Λ
    (X := Set.univ) (fun _ _ _ _ ↦ trivial)
    (F := F) (fun x r hr ↦ by
      simp only [F, norm_smul, Real.norm_of_nonneg hr, mul_pow, Fintype.card_fin])
    (hunit ▸ Metric.isBounded_closedBall)
    (hunit ▸ measurableSet_closedBall)
    hfront
  rw [hvol] at hcov_tendsto
  have hc_atTop : Tendsto (fun ε : ℝ ↦ ((4 : ℝ) ^ d * ε)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    have hmul0 : Tendsto (fun ε : ℝ ↦ (4 : ℝ) ^ d * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ε : ℝ ↦ (4 : ℝ) ^ d * ε) (𝓝 0) (𝓝 ((4 : ℝ) ^ d * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Set.mem_Ioi.mpr (mul_pos h4pos hε)
    exact tendsto_inv_nhdsGT_zero.comp hmul0
  have hcomp := (hcov_tendsto.comp hc_atTop).const_mul ((4 : ℝ) ^ d)⁻¹
  have hlim_eq : ((4 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d / ZLattice.covolume Λ) =
      (2 ^ d * ZLattice.covolume Λ)⁻¹ := by
    have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    rw [h4]
    field_simp [h2ne]
  rw [hlim_eq] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Set.mem_Ioi] at hε
  dsimp only [Function.comp_apply]
  set t : ℝ := ε ^ (-(1 / (d : ℝ))) / 4
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_pow : t ^ d = ((4 : ℝ) ^ d * ε)⁻¹ := by
    dsimp [t]
    rw [div_pow, Real.rpow_neg hε.le, inv_pow, rpow_one_div_pow hd hε.le]
    field_simp [hε.ne']
  have hset_eq : ({x ∈ (Set.univ : Set (Fin d → ℝ)) | F x ≤ ((4 : ℝ) ^ d * ε)⁻¹} ∩
      (Λ : Set (Fin d → ℝ))) =
      ((Λ : Set (Fin d → ℝ)) ∩
        Set.Icc (fun _ : Fin d ↦ -(ε ^ (-(1 / (d : ℝ))) / 4))
          (fun _ ↦ ε ^ (-(1 / (d : ℝ))) / 4)) := by
    rw [← ht_pow, Set.inter_comm]
    congr 1
    have huniv : {x ∈ (Set.univ : Set (Fin d → ℝ)) | F x ≤ t ^ d} =
        {x : Fin d → ℝ | ‖x‖ ^ d ≤ t ^ d} := by
      ext x; simp [F]
    rw [huniv]
    exact setOf_norm_pow_le_eq_Icc hd ht_pos.le
  rw [hset_eq, ← card_torusLatticeSet_eq_natCard Λ hε]
  have h4ne : (4 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h4ne, hε.ne']

/-- **Asymptotic equivalence `#(torusLatticeSet Λ ε) ~ (2^d * covolume Λ * ε)⁻¹`** as
$\varepsilon \to 0^+$. -/
theorem card_torusLatticeSet_isEquivalent {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hd : 0 < d) :
    Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ ↦ ((torusLatticeSet Λ ε).card : ℝ))
      (fun ε : ℝ ↦ (2 ^ d * ZLattice.covolume Λ * ε)⁻¹) := by
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  have h2_pos : (0 : ℝ) < 2 ^ d := by positivity
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hm := (tendsto_mul_card_torusLatticeSet Λ hd).const_mul (2 ^ d * ZLattice.covolume Λ)
  rw [mul_inv_cancel₀ (mul_ne_zero h2_pos.ne' hcov_pos.ne')] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Set.mem_Ioi] at hε
  change _ = ((torusLatticeSet Λ ε).card : ℝ) / (2 ^ d * ZLattice.covolume Λ * ε)⁻¹
  field_simp [h2_pos.ne', hcov_pos.ne', hε.ne']

end TorusLatticePacking

/-! ### 4. Delsarte Strong Duality, Packing Bound, and Explicit Tent Convolution Witness -/

section DelsarteTentWitness

/-- **Delsarte strong duality for $\mathcal{H}^d_\varepsilon$** (`hyperbola_version25-9.tex`,
line 214 and Footnote 2): for $d > 0$ and $\varepsilon > 0$,
$\mathcal{D}(\mathcal{H}^d_\varepsilon)\,\mathcal{D}'(\mathcal{H}^d_\varepsilon) = 1$. Here the
multiplicative formulation is obtained by renormalizing the dual problem from standard linear
programming strong duality. -/
theorem delsarte_strongDuality_torusHyperbolicRegion {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    UnitAddTorus.delsarteConstant (torusHyperbolicRegion d ε) *
      UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) = 1 :=
  UnitAddTorus.delsarte_strongDuality (isOpen_torusHyperbolicRegion d ε)
    (zero_mem_torusHyperbolicRegion hd hε) fun _ hx ↦ neg_mem_torusHyperbolicRegion hx

/-- Reciprocal form of strong duality for $\mathcal{H}^d_\varepsilon$
(`hyperbola_version25-9.tex`, line 214 and Footnote 2):
$\mathcal{D}'(\mathcal{H}^d_\varepsilon) = \mathcal{D}(\mathcal{H}^d_\varepsilon)^{-1}$ for
$d > 0$ and $\varepsilon > 0$, corresponding to the multiplicative formulation obtained by
renormalizing the dual problem from standard linear programming strong duality. -/
theorem delsarteDualConstant_torusHyperbolicRegion_eq_inv {d : ℕ} {ε : ℝ} (hd : 0 < d)
    (hε : 0 < ε) :
    UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) =
      (UnitAddTorus.delsarteConstant (torusHyperbolicRegion d ε))⁻¹ :=
  UnitAddTorus.delsarteDualConstant_eq_inv_delsarteConstant (isOpen_torusHyperbolicRegion d ε)
    (zero_mem_torusHyperbolicRegion hd hε) fun _ hx ↦ neg_mem_torusHyperbolicRegion hx

/-- For any nonempty $\mathcal{H}^d_\varepsilon$-difference-avoiding finite subset
$Z \subseteq \mathbb{T}^d$, the normalized pair-difference measure
$\nu = (\# Z)^{-1} \delta_Z * \delta_{-Z}$ belongs to $\mathcal{M}(\mathcal{H}^d_\varepsilon)$ and
has total mass $\# Z$. -/
theorem delsarteMeasureOfFinset_mem_delsarteDualSet_torusHyperbolicRegion {d : ℕ} {ε : ℝ}
    {Z : Finset (UnitAddTorus (Fin d))} (hZ : Z.Nonempty)
    (havoid : Finset.IsDifferenceAvoiding (torusHyperbolicRegion d ε) Z) :
    UnitAddTorus.delsarteMeasureOfFinset Z ∈
      UnitAddTorus.DelsarteDualSet (torusHyperbolicRegion d ε) ∧
      (UnitAddTorus.delsarteMeasureOfFinset Z Set.univ).toReal = Z.card :=
  ⟨UnitAddTorus.delsarteMeasureOfFinset_mem_delsarteDualSet hZ havoid,
    UnitAddTorus.toReal_delsarteMeasureOfFinset_univ hZ⟩

/-- **Dual Delsarte upper bound on $N_d(\varepsilon)$**: for $d > 0$ and $\varepsilon > 0$,
`torusPackingNumber d ε ≤ delsarteDualConstant (torusHyperbolicRegion d ε)`. -/
theorem torusPackingNumber_le_delsarteDualConstant {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    (torusPackingNumber d ε : ℝ) ≤
      UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) := by
  obtain ⟨Z, hZcard, havoid⟩ := exists_finset_card_eq_torusPackingNumber hd hε
  rw [← hZcard]
  exact UnitAddTorus.card_le_delsarteDualConstant_of_isOpen
    (isOpen_torusHyperbolicRegion d ε) (zero_mem_torusHyperbolicRegion hd hε) havoid

/-- Indicator function $\chi$ of the centered torus box
$\{x \in \mathbb{T}^d : \forall i,\, \|x_i\| \le \varepsilon^{1/d}/2\}$. -/
noncomputable def torusBoxIndicator (d : ℕ) (ε : ℝ) : UnitAddTorus (Fin d) → ℝ :=
  Set.indicator { x | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } 1

/-- Definitional unfolding of `Papers.arxiv_2607_27780.torusBoxIndicator`. -/
theorem torusBoxIndicator_def (d : ℕ) (ε : ℝ) :
    torusBoxIndicator d ε =
      Set.indicator { x | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } 1 := by rfl

private lemma rpow_one_div_le_half {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    ε ^ (1 / (d : ℝ)) ≤ 1 / 2 := by
  calc ε ^ (1 / (d : ℝ))
      ≤ (((2 : ℝ)⁻¹ ^ d) : ℝ) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow hε0 hε (by positivity)
    _ = ((2 : ℝ)⁻¹ ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by rw [Real.rpow_natCast]
    _ = (2 : ℝ)⁻¹ ^ ((d : ℝ) * (1 / (d : ℝ))) := by rw [← Real.rpow_mul (by positivity)]
    _ = 1 / 2 := by
        rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
        norm_num

/-- Under `AddCircle.equivIco (1 : ℝ) (-1 / 2)`, the torus box supporting `torusBoxIndicator d ε`
coincides literally with $[-\varepsilon^{1/d}/2, \varepsilon^{1/d}/2]^d$, and for
$0 \le \varepsilon \le 2^{-d}$ ($d > 0$) each coordinate interval lies inside $[-1/2, 1/2)$. -/
theorem torusBoxSet_eq_equivIco_Icc {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    { x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } =
      { x | ∀ i : Fin d,
        (AddCircle.equivIco (1 : ℝ) (-1 / 2) (x i) : ℝ) ∈
          Set.Icc (-ε ^ (1 / (d : ℝ)) / 2) (ε ^ (1 / (d : ℝ)) / 2) } ∧
    Set.Icc (-ε ^ (1 / (d : ℝ)) / 2) (ε ^ (1 / (d : ℝ)) / 2) ⊆ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · ext x
    simp_rw [Set.mem_ofPred_eq, ← abs_equivIco_eq_norm, abs_le, Set.mem_Icc, neg_div]
  · have hle := rpow_one_div_le_half hd hε0 hε
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Continuous tent witness
$$\varphi(x) = \prod_{i=1}^d \max\bigl(0, 1 - \varepsilon^{-1/d}\|x_i\|\bigr)$$
on `UnitAddTorus (Fin d)`. -/
noncomputable def hyperbolaTentWitness (d : ℕ) (ε : ℝ) : C(UnitAddTorus (Fin d), ℝ) where
  toFun x := ∏ i : Fin d, max 0 (1 - (ε ^ (1 / (d : ℝ)))⁻¹ * ‖x i‖)
  continuous_toFun := by fun_prop

/-- Definitional unfolding of `Papers.arxiv_2607_27780.hyperbolaTentWitness` on elements. -/
theorem hyperbolaTentWitness_def (d : ℕ) (ε : ℝ) (x : UnitAddTorus (Fin d)) :
    hyperbolaTentWitness d ε x =
      ∏ i : Fin d, max 0 (1 - (ε ^ (1 / (d : ℝ)))⁻¹ * ‖x i‖) := by rfl

@[simp, grind =]
theorem hyperbolaTentWitness_apply (d : ℕ) (ε : ℝ) (x : UnitAddTorus (Fin d)) :
    hyperbolaTentWitness d ε x =
      ∏ i : Fin d, max 0 (1 - (ε ^ (1 / (d : ℝ)))⁻¹ * ‖x i‖) := by rfl

private noncomputable def circleBoxInd (δ : ℝ) : UnitAddCircle → ℝ :=
  Set.indicator { u : UnitAddCircle | ‖u‖ ≤ δ / 2 } 1

private lemma torusBoxIndicator_eq_prod (d : ℕ) (ε : ℝ) (y : UnitAddTorus (Fin d)) :
    torusBoxIndicator d ε y = ∏ i : Fin d, circleBoxInd (ε ^ (1 / (d : ℝ))) (y i) := by
  classical
  rw [torusBoxIndicator_def]
  by_cases hy : ∀ i : Fin d, ‖y i‖ ≤ ε ^ (1 / (d : ℝ)) / 2
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hy i) 1).symm
  · rw [Set.indicator_of_notMem hy]
    push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    have hnot : y i₀ ∉ { u : UnitAddCircle | ‖u‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } := not_le.mpr hi₀
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hnot 1)).symm

private lemma integral_circleBoxInd_mul_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (u : UnitAddCircle) :
    (∫ v : UnitAddCircle, circleBoxInd δ v * circleBoxInd δ (u - v)) =
      max 0 (δ - ‖u‖) := by
  set t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u : ℝ)
  have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2) u).2
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have ht_coe : (t : UnitAddCircle) = u := AddCircle.coe_equivIoc
  have ht_norm : ‖u‖ = |t| := by
    rw [← ht_coe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using ht_abs)]
  rw [← UnitAddCircle.integral_preimage (-1 / 2)]
  set a : ℝ := max (-δ / 2) (t - δ / 2)
  set b : ℝ := min (δ / 2) (t + δ / 2)
  have hab_sub : Set.Icc a b ⊆ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := fun s hs ↦
    ⟨by linarith [le_max_left (-δ / 2) (t - δ / 2), hs.1],
      by linarith [min_le_left (δ / 2) (t + δ / 2), hs.2]⟩
  have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ -1 / 4 := by rw [ae_iff]; simp
  have hcongr : ∫ s in Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1),
        circleBoxInd δ (s : UnitAddCircle) * circleBoxInd δ (u - (s : UnitAddCircle)) =
      ∫ s in Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1),
        Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ (1 : ℝ)) s := by
    refine setIntegral_congr_ae measurableSet_Ioc (hae_ne.mono fun s hs_ne hs_mem ↦ ?_)
    have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hs_norm : ‖(s : UnitAddCircle)‖ = |s| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using hs_abs)
    rw [← ht_coe, ← QuotientAddGroup.mk_sub]
    by_cases hs_ab : s ∈ Set.Icc a b
    · have hs_le : |s| ≤ δ / 2 := abs_le.mpr
        ⟨by linarith [le_max_left (-δ / 2) (t - δ / 2), hs_ab.1],
          by linarith [min_le_left (δ / 2) (t + δ / 2), hs_ab.2]⟩
      have hts_le : |t - s| ≤ δ / 2 := abs_le.mpr
        ⟨by linarith [min_le_right (δ / 2) (t + δ / 2), hs_ab.2],
          by linarith [le_max_right (-δ / 2) (t - δ / 2), hs_ab.1]⟩
      have hts_norm : ‖((t - s : ℝ) : UnitAddCircle)‖ = |t - s| :=
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simp; linarith)
      have h1 : circleBoxInd δ (s : UnitAddCircle) = 1 :=
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hs_norm]; exact hs_le) 1
      have h2 : circleBoxInd δ ((t - s : ℝ) : UnitAddCircle) = 1 :=
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hts_norm]; exact hts_le) 1
      rw [h1, h2, mul_one, Set.indicator_of_mem hs_ab]
    · rw [Set.indicator_of_notMem hs_ab]
      by_contra hprod_ne
      have hs_box : |s| ≤ δ / 2 := by
        by_contra hnot
        exact left_ne_zero_of_mul hprod_ne
          (Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hs_norm]; exact hnot) 1)
      have hts_box : ‖((t - s : ℝ) : UnitAddCircle)‖ ≤ δ / 2 := by
        by_contra hnot
        exact right_ne_zero_of_mul hprod_ne (Set.indicator_of_notMem hnot 1)
      set r : ℝ := (AddCircle.equivIco (1 : ℝ) (-1 / 2) ((t - s : ℝ) : UnitAddCircle) : ℝ)
      have hr_abs : |r| ≤ δ / 2 := by rw [abs_equivIco_eq_norm]; exact hts_box
      have hr_coe : (((t - s) - r : ℝ) : UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_equivIco, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hr_coe
      rw [zsmul_one] at hk
      have hs_lu := abs_le.mp hs_box
      have hr_lu := abs_le.mp hr_abs
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [ht_mem.1, hs_lu.2, hr_lu.2]
      have hk_lt : (k : ℝ) < 1 := by
        refine lt_of_le_of_ne (by linarith [ht_mem.2, hs_lu.1, hr_lu.1]) fun hk1 ↦ hs_ne ?_
        linarith [ht_mem.2, hs_lu.1, hr_lu.1]
      have hk_lo : -1 < k := by exact_mod_cast hk_gt
      have hk_hi : k < 1 := by exact_mod_cast hk_lt
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero] at hk
      exact hs_ab ⟨max_le (by linarith [hs_lu.1]) (by linarith [hr_lu.2, hk]),
        le_min hs_lu.2 (by linarith [hr_lu.1, hk])⟩
  rw [hcongr, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right hab_sub, integral_const, measureReal_def,
    Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul, mul_one, ENNReal.toReal_ofReal', max_comm]
  have hba : b - a = δ - |t| := by
    dsimp [a, b]
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg ht0]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg ht0]; ring
  rw [hba, ht_norm]

/-- **Exact torus convolution identity** (`hyperbola_version25-9.tex`, line 224): for $d > 0$ and
$0 < \varepsilon \le 2^{-d}$, `hyperbolaTentWitness d ε` equals
$\varepsilon^{-1}(\chi * \chi)$ on $\mathbb{T}^d$. -/
theorem hyperbolaTentWitness_eq_conv {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) (x : UnitAddTorus (Fin d)) :
    hyperbolaTentWitness d ε x =
      ε⁻¹ * ∫ y : UnitAddTorus (Fin d),
        torusBoxIndicator d ε y * torusBoxIndicator d ε (x - y) := by
  set δ : ℝ := ε ^ (1 / (d : ℝ))
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hε0 _
  have hδ : δ ≤ 1 / 2 := rpow_one_div_le_half hd hε0.le hε
  have hfact (y : UnitAddTorus (Fin d)) :
      torusBoxIndicator d ε y * torusBoxIndicator d ε (x - y) =
        ∏ i : Fin d, (circleBoxInd δ (y i) * circleBoxInd δ (x i - y i)) := by
    rw [torusBoxIndicator_eq_prod, torusBoxIndicator_eq_prod, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hfact]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (v : UnitAddCircle) ↦ circleBoxInd δ v * circleBoxInd δ (x i - v))]
  simp_rw [integral_circleBoxInd_mul_sub hδ0 hδ]
  have hscale (i : Fin d) :
      max 0 (δ - ‖x i‖) = δ * max 0 (1 - δ⁻¹ * ‖x i‖) := by
    rcases le_or_gt δ ‖x i‖ with hle | hlt
    · have h1 : 1 - δ⁻¹ * ‖x i‖ ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ0.le)
        rw [inv_mul_cancel₀ hδ0.ne'] at hm
        linarith
      rw [max_eq_left (by linarith), max_eq_left h1, mul_zero]
    · have h1 : 0 ≤ 1 - δ⁻¹ * ‖x i‖ := by
        have hm := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hδ0.le)
        rw [inv_mul_cancel₀ hδ0.ne'] at hm
        linarith
      rw [max_eq_right (by linarith), max_eq_right h1]
      field_simp [hδ0.ne']
  simp_rw [hscale]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    rpow_one_div_pow hd hε0.le, ← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul,
    hyperbolaTentWitness_apply]

/-- For $d > 0$ and $0 < \varepsilon \le 2^{-d}$, `hyperbolaTentWitness d ε` vanishes outside
`torusHyperbolicRegion d ε`. -/
theorem hyperbolaTentWitness_eq_zero_of_notMem {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    {x : UnitAddTorus (Fin d)} (hx : x ∉ torusHyperbolicRegion d ε) :
    hyperbolaTentWitness d ε x = 0 := by
  set δ : ℝ := ε ^ (1 / (d : ℝ))
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hε0 _
  by_contra hne
  have hpos_all : ∀ i : Fin d, ‖x i‖ < δ := by
    intro i
    by_contra hi
    push Not at hi
    have hfac0 : max (0 : ℝ) (1 - δ⁻¹ * ‖x i‖) = 0 := by
      refine max_eq_left ?_
      have hm := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hδ0.le)
      rw [inv_mul_cancel₀ hδ0.ne'] at hm
      linarith
    exact hne <| by
      rw [hyperbolaTentWitness_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hfac0
  have i₀ : Fin d := ⟨0, hd⟩
  have hprod_lt : (∏ i : Fin d, ‖x i‖) < ∏ _ : Fin d, δ := by
    rw [← Finset.insert_erase (Finset.mem_univ i₀),
      Finset.prod_insert (Finset.notMem_erase i₀ _),
      Finset.prod_insert (Finset.notMem_erase i₀ _)]
    have hrest_le : (∏ i ∈ Finset.univ.erase i₀, ‖x i‖) ≤ ∏ _ ∈ Finset.univ.erase i₀, δ := by
      gcongr with i
      exact (hpos_all i).le
    have hrest_pos : 0 < ∏ _ ∈ Finset.univ.erase i₀, δ := Finset.prod_pos fun _ _ ↦ hδ0
    calc ‖x i₀‖ * ∏ i ∈ Finset.univ.erase i₀, ‖x i‖
        ≤ ‖x i₀‖ * ∏ _ ∈ Finset.univ.erase i₀, δ :=
          mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
      _ < δ * ∏ _ ∈ Finset.univ.erase i₀, δ :=
          mul_lt_mul_of_pos_right (hpos_all i₀) hrest_pos
  rw [Finset.prod_const, Finset.card_fin, rpow_one_div_pow hd hε0.le] at hprod_lt
  exact hx (mem_torusHyperbolicRegion_iff.mpr hprod_lt)

private lemma measurable_torusBoxIndicator (d : ℕ) (ε : ℝ) :
    Measurable (torusBoxIndicator d ε) := by
  have hclosed : IsClosed
      { x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } := by
    have : { x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } =
        ⋂ i : Fin d, { x : UnitAddTorus (Fin d) | ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_norm.comp (continuous_apply i))
      continuous_const
  rw [torusBoxIndicator_def]
  exact measurable_const.indicator hclosed.measurableSet

private lemma torusBoxIndicator_neg (d : ℕ) (ε : ℝ) (z : UnitAddTorus (Fin d)) :
    torusBoxIndicator d ε (-z) = torusBoxIndicator d ε z := by
  rw [torusBoxIndicator_def]
  have hiff : (-z ∈ { x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 }) ↔
      z ∈ { x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 } := by
    simp [Set.mem_ofPred_eq]
  by_cases hz : z ∈ { x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 }
  · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt hiff.mp hz), Set.indicator_of_notMem hz]

private lemma abs_torusBoxIndicator_le_one (d : ℕ) (ε : ℝ) (y : UnitAddTorus (Fin d)) :
    |torusBoxIndicator d ε y| ≤ 1 := by
  rw [torusBoxIndicator_def]
  by_cases hy : y ∈ { x : UnitAddTorus (Fin d) | ∀ i : Fin d, ‖x i‖ ≤ ε ^ (1 / (d : ℝ)) / 2 }
  · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_one]
  · rw [Set.indicator_of_notMem hy, abs_zero]; exact zero_le_one

private lemma abs_mul_torusBoxIndicator_le_one (d : ℕ) (ε : ℝ)
    (u v : UnitAddTorus (Fin d)) :
    |torusBoxIndicator d ε u| * |torusBoxIndicator d ε v| ≤ 1 :=
  (mul_le_mul (abs_torusBoxIndicator_le_one d ε u) (abs_torusBoxIndicator_le_one d ε v)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma integral_torusBoxIndicator {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    (∫ y : UnitAddTorus (Fin d), torusBoxIndicator d ε y) = ε := by
  set δ : ℝ := ε ^ (1 / (d : ℝ))
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hε0 _
  have hδ : δ ≤ 1 / 2 := rpow_one_div_le_half hd hε0.le hε
  simp_rw [torusBoxIndicator_eq_prod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin d) (v : UnitAddCircle) ↦ circleBoxInd δ v)]
  have h1D : (∫ v : UnitAddCircle, circleBoxInd δ v) = δ := by
    rw [← UnitAddCircle.integral_preimage (-1 / 2)]
    have hsub : Set.Icc (-δ / 2) (δ / 2) ⊆ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcongr : ∫ s in Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1), circleBoxInd δ (s : UnitAddCircle) =
        ∫ s in Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1),
          Set.indicator (Set.Icc (-δ / 2) (δ / 2)) (fun _ : ℝ ↦ (1 : ℝ)) s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs_mem ↦ ?_
      have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      have hs_norm : ‖(s : UnitAddCircle)‖ = |s| :=
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using hs_abs)
      have hiff : (s : UnitAddCircle) ∈ { u : UnitAddCircle | ‖u‖ ≤ δ / 2 } ↔
          s ∈ Set.Icc (-δ / 2) (δ / 2) := by
        rw [Set.mem_ofPred_eq, hs_norm, abs_le, Set.mem_Icc, neg_div]
      by_cases hs : s ∈ Set.Icc (-δ / 2) (δ / 2)
      · rw [circleBoxInd, Set.indicator_of_mem (hiff.mpr hs), Set.indicator_of_mem hs, Pi.one_apply]
      · rw [circleBoxInd, Set.indicator_of_notMem (mt hiff.mp hs), Set.indicator_of_notMem hs]
    rw [hcongr, setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub,
      integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      smul_eq_mul, mul_one, show δ / 2 - -δ / 2 = δ by ring, ENNReal.toReal_ofReal hδ0.le]
  simp_rw [h1D]
  rw [Finset.prod_const, Finset.card_fin, rpow_one_div_pow hd hε0.le]

/-- **Total Haar integral of `hyperbolaTentWitness`**: for $d > 0$ and $0 < \varepsilon \le 2^{-d}$,
$\int_{\mathbb{T}^d} \varphi = \varepsilon$. -/
theorem integral_hyperbolaTentWitness {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    (∫ x : UnitAddTorus (Fin d), hyperbolaTentWitness d ε x) = ε := by
  simp_rw [hyperbolaTentWitness_eq_conv hd hε0 hε]
  rw [integral_const_mul]
  let χ := torusBoxIndicator d ε
  have hmeas : Measurable (Function.uncurry fun x y : UnitAddTorus (Fin d) ↦ χ y * χ (x - y)) :=
    ((measurable_torusBoxIndicator d ε).comp measurable_snd).mul
      ((measurable_torusBoxIndicator d ε).comp (measurable_fst.sub measurable_snd))
  have hprod_int : Integrable (Function.uncurry fun x y : UnitAddTorus (Fin d) ↦ χ y * χ (x - y))
      (volume.prod volume) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    exact abs_mul_torusBoxIndicator_le_one d ε p.2 (p.1 - p.2)
  rw [integral_integral_swap hprod_int]
  have hinner (y : UnitAddTorus (Fin d)) :
      (∫ x : UnitAddTorus (Fin d), χ y * χ (x - y)) = χ y * ∫ x : UnitAddTorus (Fin d), χ x := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun x : UnitAddTorus (Fin d) ↦ χ x) y]
  simp_rw [hinner, integral_mul_const]
  rw [integral_torusBoxIndicator hd hε0 hε]
  field_simp [hε0.ne']

/-- **Primal Delsarte admissibility of `hyperbolaTentWitness`**: for $d > 0$ and
$0 < \varepsilon \le 2^{-d}$, $\varphi = \varepsilon^{-1}(\chi * \chi)$ belongs to
`UnitAddTorus.DelsartePrimalSet (torusHyperbolicRegion d ε)`. -/
theorem hyperbolaTentWitness_mem_delsartePrimalSet {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    hyperbolaTentWitness d ε ∈ UnitAddTorus.DelsartePrimalSet (torusHyperbolicRegion d ε) := by
  rw [UnitAddTorus.mem_delsartePrimalSet_iff]
  refine ⟨fun x hx ↦ (hyperbolaTentWitness_eq_zero_of_notMem hd hε0 hx).le, ?_, ?_⟩
  · simp [hyperbolaTentWitness_apply]
  · rw [UnitAddTorus.isPosDefFourier_iff]
    intro k
    let χ := torusBoxIndicator d ε
    let χℂ : UnitAddTorus (Fin d) → ℂ := fun y ↦ (χ y : ℂ)
    have hχ_meas : Measurable χ := measurable_torusBoxIndicator d ε
    have hconv_plus (x : UnitAddTorus (Fin d)) :
        (∫ y : UnitAddTorus (Fin d), χ y * χ (x - y)) =
          ∫ y : UnitAddTorus (Fin d), χ (x + y) * χ y := by
      have hshift := integral_add_left_eq_self
        (μ := (volume : Measure (UnitAddTorus (Fin d))))
        (fun y : UnitAddTorus (Fin d) ↦ χ y * χ (x - y)) x
      rw [← hshift]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [χ]
      rw [sub_add_cancel_left, torusBoxIndicator_neg]
    have hF_meas : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) p.1 * ((χ (p.1 + p.2) : ℂ) * (χ p.2 : ℂ)) :=
      ((UnitAddTorus.mFourier (-k)).continuous.measurable.comp measurable_fst).mul
        (((Complex.continuous_ofReal.measurable.comp hχ_meas).comp
          (measurable_fst.add measurable_snd)).mul
          ((Complex.continuous_ofReal.measurable.comp hχ_meas).comp measurable_snd))
    have hF_int : Integrable (Function.uncurry fun x y : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) x * ((χ (x + y) : ℂ) * (χ y : ℂ))) (volume.prod volume) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
      rw [Function.uncurry_apply_pair, norm_mul, norm_mul,
        UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_mul_torusBoxIndicator_le_one d ε (p.1 + p.2) p.2
    have hcoeff : UnitAddTorus.mFourierCoeff (fun x ↦ (hyperbolaTentWitness d ε x : ℂ)) k =
        ((ε⁻¹ * Complex.normSq (UnitAddTorus.mFourierCoeff χℂ k) : ℝ) : ℂ) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hcast (x : UnitAddTorus (Fin d)) :
          UnitAddTorus.mFourier (-k) x • (hyperbolaTentWitness d ε x : ℂ) =
            (ε : ℂ)⁻¹ * ∫ y : UnitAddTorus (Fin d),
              UnitAddTorus.mFourier (-k) x * ((χ (x + y) : ℂ) * (χ y : ℂ)) := by
        rw [hyperbolaTentWitness_eq_conv hd hε0 hε x, hconv_plus x]
        have hy_int : Integrable (fun y : UnitAddTorus (Fin d) ↦ χ (x + y) * χ y) := by
          refine Integrable.of_bound
            ((hχ_meas.comp (measurable_const.add measurable_id)).mul hχ_meas).aestronglyMeasurable
            1 (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact abs_mul_torusBoxIndicator_le_one d ε (x + y) y
        have hofR := Complex.ofRealCLM.integral_comp_comm hy_int
        rw [Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul, ← mul_left_comm (ε : ℂ)⁻¹,
          show ((∫ y : UnitAddTorus (Fin d), χ (x + y) * χ y : ℝ) : ℂ) =
            Complex.ofRealCLM (∫ y : UnitAddTorus (Fin d), χ (x + y) * χ y) from rfl,
          ← hofR, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp [Complex.ofReal_mul]
      simp_rw [hcast]
      rw [integral_const_mul, integral_integral_swap hF_int]
      have hinner (y : UnitAddTorus (Fin d)) :
          (∫ x : UnitAddTorus (Fin d),
              UnitAddTorus.mFourier (-k) x * ((χ (x + y) : ℂ) * (χ y : ℂ))) =
            (UnitAddTorus.mFourier k y * (χ y : ℂ)) * UnitAddTorus.mFourierCoeff χℂ k := by
        have hshift := integral_add_right_eq_self
          (μ := (volume : Measure (UnitAddTorus (Fin d))))
          (fun z : UnitAddTorus (Fin d) ↦
            UnitAddTorus.mFourier (-k) (z - y) * ((χ z : ℂ) * (χ y : ℂ))) y
        simp only [add_sub_cancel_right] at hshift
        rw [hshift]
        have hrew (z : UnitAddTorus (Fin d)) :
            UnitAddTorus.mFourier (-k) (z - y) * ((χ z : ℂ) * (χ y : ℂ)) =
              (UnitAddTorus.mFourier k y * (χ y : ℂ)) *
                (UnitAddTorus.mFourier (-k) z * χℂ z) := by
          have hm : UnitAddTorus.mFourier (-k) (z - y) =
              UnitAddTorus.mFourier (-k) z * UnitAddTorus.mFourier k y := by
            rw [sub_eq_add_neg, UnitAddTorus.mFourier_apply_add]
            congr 1
            simp [UnitAddTorus.mFourier, fourier_apply]
          rw [hm]; ring
        simp_rw [hrew, integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          smul_eq_mul]
      simp_rw [hinner, integral_mul_const]
      have hconj : (∫ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier k y * (χ y : ℂ)) =
          conj (UnitAddTorus.mFourierCoeff χℂ k) := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        have hχℂ_int : Integrable (fun y : UnitAddTorus (Fin d) ↦
            UnitAddTorus.mFourier (-k) y • χℂ y) := by
          refine Integrable.of_bound
            (((UnitAddTorus.mFourier (-k)).continuous.measurable).smul
              (Complex.continuous_ofReal.measurable.comp hχ_meas)).aestronglyMeasurable
            1 (Eventually.of_forall fun y ↦ ?_)
          rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          exact abs_torusBoxIndicator_le_one d ε y
        have hc := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hχℂ_int).symm
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hc
        rw [hc]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [χℂ]
        rw [smul_eq_mul, map_mul, ← UnitAddTorus.mFourier_neg, neg_neg, Complex.conj_ofReal]
      rw [hconj, mul_comm (conj _), Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [hcoeff]
    exact ⟨Complex.ofReal_im _, mul_nonneg (inv_nonneg.mpr hε0.le) (Complex.normSq_nonneg _)⟩

/-- **Primal Delsarte lower bound**: for $d > 0$ and $0 < \varepsilon \le 2^{-d}$,
$\varepsilon \le \mathcal{D}(\mathcal{H}^d_\varepsilon)$. -/
theorem le_delsarteConstant_torusHyperbolicRegion {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    ε ≤ UnitAddTorus.delsarteConstant (torusHyperbolicRegion d ε) := by
  conv_lhs => rw [← integral_hyperbolaTentWitness hd hε0 hε]
  exact UnitAddTorus.integral_le_delsarteConstant
    (hyperbolaTentWitness_mem_delsartePrimalSet hd hε0 hε)

/-- **Exact mean-subtracted pairing identity** (`hyperbola_version25-9.tex`, line 228): for
$d > 0$, $0 < \varepsilon \le 2^{-d}$, and any dual admissible measure
$\nu \in \mathcal{M}(\mathcal{H}^d_\varepsilon)$,
$\langle \nu - \nu(\mathbb{T}^d)\,\mathrm{d}x, \varphi \rangle =
1 - \varepsilon\,\nu(\mathbb{T}^d)$. -/
theorem integral_hyperbolaTentWitness_sub_univ_eq {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) {ν : Measure (UnitAddTorus (Fin d))}
    (hν : ν ∈ UnitAddTorus.DelsarteDualSet (torusHyperbolicRegion d ε)) :
    (∫ x, hyperbolaTentWitness d ε x ∂ν) -
      (ν Set.univ).toReal * (∫ x, hyperbolaTentWitness d ε x) =
      1 - ε * (ν Set.univ).toReal := by
  obtain ⟨hν_fin, hν_diff, hν0, -⟩ := UnitAddTorus.mem_delsarteDualSet_iff.mp hν
  let φ := hyperbolaTentWitness d ε
  have hint : Integrable φ ν :=
    φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit : ∫ x, φ x ∂ν =
      (∫ x in ({0} : Set (UnitAddTorus (Fin d))), φ x ∂ν) +
        ∫ x in ({0} : Set (UnitAddTorus (Fin d)))ᶜ, φ x ∂ν :=
    (integral_add_compl (measurableSet_singleton 0) hint).symm
  have hzero_pt : ∫ x in ({0} : Set (UnitAddTorus (Fin d))), φ x ∂ν = 1 := by
    rw [integral_singleton, measureReal_def, hν0, ENNReal.toReal_one, one_smul]
    simp [φ, hyperbolaTentWitness_apply]
  have hae0 : ∀ᵐ x ∂ν.restrict ({0} : Set (UnitAddTorus (Fin d)))ᶜ, φ x = 0 := by
    rw [ae_restrict_iff' (measurableSet_singleton 0).compl, Filter.Eventually, mem_ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hν_diff
    change ¬ (x ∈ ({0} : Set (UnitAddTorus (Fin d)))ᶜ → φ x = 0) at hx
    push Not at hx
    refine ⟨?_, hx.1⟩
    by_contra hxH
    exact hx.2 (hyperbolaTentWitness_eq_zero_of_notMem hd hε0 hxH)
  have hcompl0 : ∫ x in ({0} : Set (UnitAddTorus (Fin d)))ᶜ, φ x ∂ν = 0 := by
    rw [integral_congr_ae hae0, integral_zero]
  change (∫ x, φ x ∂ν) - (ν Set.univ).toReal * (∫ x, φ x) = 1 - ε * (ν Set.univ).toReal
  rw [hsplit, hzero_pt, hcompl0, add_zero, integral_hyperbolaTentWitness hd hε0 hε, mul_comm]

/-- **Duality-free pairing inequality** (`hyperbola_version25-9.tex`, lines 226–229): for
$d > 0$, $0 < \varepsilon \le 2^{-d}$, and any $\nu \in \mathcal{M}(\mathcal{H}^d_\varepsilon)$,
$0 \le 1 - \varepsilon\,\nu(\mathbb{T}^d)$, proved directly from
`UnitAddTorus.IsPosDefMeasure.sub_toReal_univ_mul_integral_nonneg` paired with
`hyperbolaTentWitness d ε` without invoking strong duality. -/
theorem one_sub_mul_toReal_univ_nonneg {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) {ν : Measure (UnitAddTorus (Fin d))}
    (hν : ν ∈ UnitAddTorus.DelsarteDualSet (torusHyperbolicRegion d ε)) :
    0 ≤ 1 - ε * (ν Set.univ).toReal := by
  obtain ⟨-, -, -, hν_pd⟩ := UnitAddTorus.mem_delsarteDualSet_iff.mp hν
  have hφ_pd := (UnitAddTorus.mem_delsartePrimalSet_iff.mp
    (hyperbolaTentWitness_mem_delsartePrimalSet hd hε0 hε)).2.2
  have hnn := hν_pd.sub_toReal_univ_mul_integral_nonneg hφ_pd
  rwa [integral_hyperbolaTentWitness_sub_univ_eq hd hε0 hε hν] at hnn

/-- **Dual Delsarte upper bound**: for $d > 0$ and $0 < \varepsilon \le 2^{-d}$,
$\mathcal{D}'(\mathcal{H}^d_\varepsilon) \le 1 / \varepsilon$. -/
theorem delsarteDualConstant_torusHyperbolicRegion_le {d : ℕ} {ε : ℝ} (hd : 0 < d)
    (hε0 : 0 < ε) (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) ≤ 1 / ε := by
  rw [UnitAddTorus.delsarteDualConstant_def]
  have hne : ((fun ν : Measure (UnitAddTorus (Fin d)) ↦ (ν Set.univ).toReal) ''
      UnitAddTorus.DelsarteDualSet (torusHyperbolicRegion d ε)).Nonempty :=
    Set.Nonempty.image _ ⟨Measure.dirac 0, UnitAddTorus.dirac_zero_mem_delsarteDualSet _⟩
  refine csSup_le hne ?_
  rintro _ ⟨ν, hν, rfl⟩
  have h1 := one_sub_mul_toReal_univ_nonneg hd hε0 hε hν
  rw [le_div_iff₀' hε0]
  linarith

/-- **Explicit upper bound on $N_d(\varepsilon)$**: for $d > 0$ and $0 < \varepsilon \le 2^{-d}$,
`torusPackingNumber d ε ≤ 1 / ε`. -/
theorem torusPackingNumber_le_one_div {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ)⁻¹ ^ d) :
    (torusPackingNumber d ε : ℝ) ≤ 1 / ε :=
  (torusPackingNumber_le_delsarteDualConstant hd hε0).trans
    (delsarteDualConstant_torusHyperbolicRegion_le hd hε0 hε)

/-- **Order of magnitude $N_d(\varepsilon) \asymp 1 / \varepsilon$** (`hyperbola_version25-9.tex`,
line 231): for every $d > 0$, there exists $c_1 > 0$ such that
$c_1 / \varepsilon \le N_d(\varepsilon) \le 1 / \varepsilon$ for all
$\varepsilon \in (0, 2^{-d}]$. -/
theorem exists_torusPackingNumber_asymp {d : ℕ} (hd : 0 < d) :
    ∃ c₁ > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) ((2 : ℝ)⁻¹ ^ d),
      c₁ / ε ≤ (torusPackingNumber d ε : ℝ) ∧ (torusPackingNumber d ε : ℝ) ≤ 1 / ε := by
  obtain ⟨Λ, _, hZL, hΛ_avoid, -, -, hΛ_inv⟩ := exists_lattice_achieving_gowersLatticeConstant hd
  set L : ℝ := (2 ^ d * ZLattice.covolume Λ)⁻¹
  have hL_pos : 0 < L := by
    dsimp [L]
    rw [mul_inv, hΛ_inv]
    exact mul_pos (by positivity) (gowersLatticeConstant_pos hd)
  have htend := tendsto_mul_card_torusLatticeSet Λ hd
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      L / 2 < ε * ((torusLatticeSet Λ ε).card : ℝ) :=
    (tendsto_order.mp htend).1 (L / 2) (half_lt_self hL_pos)
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min (L / 2) ε₀, lt_min (half_pos hL_pos) hε₀_pos, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · rcases lt_or_ge ε ε₀ with hlt | hge
    · have hmem : ε ∈ Metric.ball (0 : ℝ) ε₀ ∩ Set.Ioi 0 := by
        refine ⟨?_, hε.1⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
        exact hlt
      have hcard_gt : L / 2 < ε * ((torusLatticeSet Λ ε).card : ℝ) := hε₀_ball hmem
      have hpack : ((torusLatticeSet Λ ε).card : ℝ) ≤ torusPackingNumber d ε := by
        exact_mod_cast card_torusLatticeSet_le_torusPackingNumber hd hε.1 hΛ_avoid
      rw [div_le_iff₀' hε.1]
      calc min (L / 2) ε₀ ≤ L / 2 := min_le_left _ _
        _ ≤ ε * ((torusLatticeSet Λ ε).card : ℝ) := hcard_gt.le
        _ ≤ ε * (torusPackingNumber d ε : ℝ) := mul_le_mul_of_nonneg_left hpack hε.1.le
    · have h1 : (1 : ℝ) ≤ torusPackingNumber d ε := by
        exact_mod_cast one_le_torusPackingNumber hd hε.1
      have hdiv : min (L / 2) ε₀ / ε ≤ 1 := by
        rw [div_le_one hε.1]
        exact (min_le_right _ _).trans hge
      exact hdiv.trans h1
  · exact torusPackingNumber_le_one_div hd hε.1 hε.2

end DelsarteTentWitness

/-! ### 5. Final Asymptotic Delsarte Bounds as $\varepsilon \to 0^+$ and $d = 3$ Witness -/

section AsymptoticBoundsAndWitness

private lemma eventually_Ioc_mem_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioc 0 r := by
  have hlt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).eventually (gt_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, hlt] with ε hε0 hεr
  exact ⟨hε0, hεr.le⟩

/-- **Asymptotic bounds on the dual Delsarte constant $\mathcal{D}'(\mathcal{H}^d_\varepsilon)$**
(`hyperbola_version25-9.tex`, line 233): for every $d > 0$ and $\delta > 0$, eventually as
$\varepsilon \to 0^+$,
$$\frac{c_d}{2^d \varepsilon}(1 - \delta) \le \mathcal{D}'(\mathcal{H}^d_\varepsilon) \le
  \frac{1}{\varepsilon}.$$ -/
theorem eventually_delsarteDualConstant_torusHyperbolicRegion_bounds {d : ℕ} (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (gowersLatticeConstant d / (2 ^ d * ε)) * (1 - δ) ≤
        UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) ∧
      UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) ≤ 1 / ε := by
  obtain ⟨Λ, _, hZL, hΛ_avoid, -, -, hΛ_inv⟩ := exists_lattice_achieving_gowersLatticeConstant hd
  have hlim_eq : (2 ^ d * ZLattice.covolume Λ)⁻¹ = gowersLatticeConstant d / 2 ^ d := by
    rw [mul_inv, hΛ_inv, div_eq_inv_mul]
  have hL_pos : 0 < gowersLatticeConstant d / 2 ^ d :=
    div_pos (gowersLatticeConstant_pos hd) (by positivity)
  have htend := tendsto_mul_card_torusLatticeSet Λ hd
  rw [hlim_eq] at htend
  have hlt_lim : (gowersLatticeConstant d / 2 ^ d) * (1 - δ) <
      gowersLatticeConstant d / 2 ^ d :=
    mul_lt_of_lt_one_right hL_pos (by linarith)
  have hev_lo := (tendsto_order.mp htend).1 _ hlt_lim
  filter_upwards [eventually_Ioc_mem_nhdsGT_zero (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d),
    hev_lo] with ε ⟨hε0, hε_le⟩ hcard_gt
  refine ⟨?_, delsarteDualConstant_torusHyperbolicRegion_le hd hε0 hε_le⟩
  have hpack : ((torusLatticeSet Λ ε).card : ℝ) ≤
      UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) :=
    (Nat.cast_le.mpr (card_torusLatticeSet_le_torusPackingNumber hd hε0 hΛ_avoid)).trans
      (torusPackingNumber_le_delsarteDualConstant hd hε0)
  have hmul_le : (gowersLatticeConstant d / 2 ^ d) * (1 - δ) ≤
      ε * UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion d ε) :=
    hcard_gt.le.trans (mul_le_mul_of_nonneg_left hpack hε0.le)
  have hrew : (gowersLatticeConstant d / (2 ^ d * ε)) * (1 - δ) =
      ((gowersLatticeConstant d / 2 ^ d) * (1 - δ)) / ε := by
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h2ne, hε0.ne']
  rw [hrew, div_le_iff₀' hε0]
  exact hmul_le

/-- **Asymptotic bounds on the primal Delsarte constant $\mathcal{D}(\mathcal{H}^d_\varepsilon)$**
(`hyperbola_version25-9.tex`, line 233): for every $d > 0$ and $\delta > 0$, eventually as
$\varepsilon \to 0^+$,
$$\varepsilon \le \mathcal{D}(\mathcal{H}^d_\varepsilon) \le
  \frac{2^d \varepsilon}{c_d}(1 + \delta).$$ -/
theorem eventually_delsarteConstant_torusHyperbolicRegion_bounds {d : ℕ} (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ε ≤ UnitAddTorus.delsarteConstant (torusHyperbolicRegion d ε) ∧
      UnitAddTorus.delsarteConstant (torusHyperbolicRegion d ε) ≤
        (2 ^ d * ε / gowersLatticeConstant d) * (1 + δ) := by
  let η : ℝ := δ / (1 + δ)
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  have h1_sub : 1 - η = (1 + δ)⁻¹ := by
    dsimp [η]
    field_simp [show (1 + δ : ℝ) ≠ 0 by positivity]
    ring
  have hc_pos : 0 < gowersLatticeConstant d := gowersLatticeConstant_pos hd
  filter_upwards [eventually_Ioc_mem_nhdsGT_zero (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d),
    eventually_delsarteDualConstant_torusHyperbolicRegion_bounds hd hη_pos]
    with ε ⟨hε0, hε_le⟩ hdual
  have hdual_lo := hdual.1
  refine ⟨le_delsarteConstant_torusHyperbolicRegion hd hε0 hε_le, ?_⟩
  rw [h1_sub] at hdual_lo
  have hsd := delsarte_strongDuality_torusHyperbolicRegion hd hε0
  have hd_pos : 0 < UnitAddTorus.delsarteConstant (torusHyperbolicRegion d ε) :=
    hε0.trans_le (le_delsarteConstant_torusHyperbolicRegion hd hε0 hε_le)
  have hlo_pos : 0 < (gowersLatticeConstant d / (2 ^ d * ε)) * (1 + δ)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdual_lo hd_pos.le
  rw [hsd] at hmul
  have hinv_eq : ((gowersLatticeConstant d / (2 ^ d * ε)) * (1 + δ)⁻¹)⁻¹ =
      (2 ^ d * ε / gowersLatticeConstant d) * (1 + δ) := by
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h1d : (1 + δ : ℝ) ≠ 0 := by positivity
    field_simp [hc_pos.ne', h2ne, hε0.ne', h1d]
  have hmul2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hlo_pos.le)
  rwa [mul_assoc, mul_inv_cancel₀ hlo_pos.ne', mul_one, one_mul, hinv_eq] at hmul2

/-- **Intended-domain three-dimensional witness**: joint certification of the degree-$3$ totally
real field $\mathbb{Q}(2\cos(2\pi/7))$ ($\Delta_K = 49$), the concrete lattice `exampleLattice3D`
of covolume $7$ ($c_3 \ge 1/7$), the explicit tent witness and strong duality at $\varepsilon = 1/16
\le 2^{-3}$, and the asymptotic lattice count and Delsarte bounds in dimension $3$ as
$\varepsilon \to 0^+$. -/
theorem nonvacuity_dimension_three_delsarte_and_lattice :
    Module.finrank ℚ cubicSevenField = 3 ∧
    NumberField.discr cubicSevenField = 49 ∧
    ZLattice.covolume exampleLattice3D = 7 ∧
    (exampleLattice3D : Set (Fin 3 → ℝ)) ∩ hyperbolicRegion 3 = {0} ∧
    1 / 7 ≤ gowersLatticeConstant 3 ∧
    Finset.IsDifferenceAvoiding (torusHyperbolicRegion 3 (1 / 16))
      (torusLatticeSet exampleLattice3D (1 / 16)) ∧
    hyperbolaTentWitness 3 (1 / 16) ∈
      UnitAddTorus.DelsartePrimalSet (torusHyperbolicRegion 3 (1 / 16)) ∧
    (∫ x : UnitAddTorus (Fin 3), hyperbolaTentWitness 3 (1 / 16) x) = 1 / 16 ∧
    1 / 16 ≤ UnitAddTorus.delsarteConstant (torusHyperbolicRegion 3 (1 / 16)) ∧
    UnitAddTorus.delsarteConstant (torusHyperbolicRegion 3 (1 / 16)) *
      UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion 3 (1 / 16)) = 1 ∧
    (torusPackingNumber 3 (1 / 16) : ℝ) ≤
      UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion 3 (1 / 16)) ∧
    UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion 3 (1 / 16)) ≤ 16 ∧
    Tendsto (fun ε : ℝ ↦ ε * ((torusLatticeSet exampleLattice3D ε).card : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 56)) ∧
    (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      1 / (112 * ε) ≤ UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion 3 ε) ∧
      UnitAddTorus.delsarteDualConstant (torusHyperbolicRegion 3 ε) ≤ 1 / ε) := by
  have hd3 : 0 < 3 := by decide
  have hε0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hε_le : (1 / 16 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 3 := by norm_num
  have htend := tendsto_mul_card_torusLatticeSet exampleLattice3D hd3
  rw [covolume_exampleLattice3D, show ((2 : ℝ) ^ 3 * 7)⁻¹ = (1 / 56 : ℝ) by norm_num] at htend
  have hev := eventually_delsarteDualConstant_torusHyperbolicRegion_bounds hd3
    (δ := 1 / 2) (by norm_num)
  refine ⟨finrank_cubicSevenField, discr_cubicSevenField, covolume_exampleLattice3D,
    exampleLattice3D_inter_hyperbolicRegion_eq_zero, one_div_seven_le_gowersLatticeConstant_three,
    isDifferenceAvoiding_torusLatticeSet hd3 hε0 exampleLattice3D_inter_hyperbolicRegion_eq_zero,
    hyperbolaTentWitness_mem_delsartePrimalSet hd3 hε0 hε_le,
    integral_hyperbolaTentWitness hd3 hε0 hε_le,
    le_delsarteConstant_torusHyperbolicRegion hd3 hε0 hε_le,
    delsarte_strongDuality_torusHyperbolicRegion hd3 hε0,
    torusPackingNumber_le_delsarteDualConstant hd3 hε0,
    by simpa using delsarteDualConstant_torusHyperbolicRegion_le hd3 hε0 hε_le,
    htend, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev] with ε hε_pos ⟨hlo, hhi⟩
  rw [Set.mem_Ioi] at hε_pos
  refine ⟨?_, hhi⟩
  have hc3 := one_div_seven_le_gowersLatticeConstant_three
  have hstep : 1 / (112 * ε) ≤ (gowersLatticeConstant 3 / (2 ^ 3 * ε)) * (1 - 1 / 2) := by
    have h1 : (1 / 7 : ℝ) / (8 * ε) * (1 / 2) ≤
        (gowersLatticeConstant 3 / (8 * ε)) * (1 / 2) := by
      gcongr
    calc (1 : ℝ) / (112 * ε) = (1 / 7 : ℝ) / (8 * ε) * (1 / 2) := by field_simp [hε_pos.ne']; ring
      _ ≤ (gowersLatticeConstant 3 / (8 * ε)) * (1 / 2) := h1
      _ = (gowersLatticeConstant 3 / (2 ^ 3 * ε)) * (1 - 1 / 2) := by norm_num
  exact hstep.trans hlo

end AsymptoticBoundsAndWitness

end Papers.arxiv_2607_27780
