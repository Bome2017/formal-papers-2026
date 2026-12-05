module

public import PaperLib.NumberTheory.Cyclotomic.GaussianPeriod
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Minkowski Embeddings of Totally Real Number Fields and the Hyperbolic Region

This module formalizes the algebraic number-theoretic lattice construction in Section 2 of
Frederik Broucke, Máté Matolcsi, and Szilárd Gy. Révész, *On a question of Gowers related to
Littlewood's conjecture* (`arXiv:2607.27780v2`, `hyperbola_version25-9.tex`, lines 123–155 and
170–174).

For every positive dimension $d$, we study the open unit hyperbolic region
$$H^d = \{x \in \mathbb{R}^d : |x_1 \cdots x_d| < 1\}$$
and construct full-rank $\mathbb{Z}$-lattices $\Lambda \subseteq \mathbb{R}^d$ satisfying
$\Lambda \cap H^d = \{0\}$ via the Minkowski embedding of the ring of integers $\mathcal{O}_K$
(and finite-index additive subgroups thereof) of any totally real number field $K/\mathbb{Q}$ of
degree $d$, establishing the norm-product identity and the covolume formula
$\mathrm{vol}(\mathbb{R}^d/\Lambda) = \sqrt{\Delta_K}$. We prove unconditional existence in all
dimensions $d \ge 1$ via real Gaussian period subfields of prime cyclotomic extensions
$\mathbb{Q}(\zeta_p)$ with $p \equiv 1 \pmod{2d}$, work out the concrete $d = 2$ and $d = 3$
examples of covolumes $2\sqrt{2}$ and $7$, and define the optimal totally-real discriminant
constant $c_d = (\min \Delta_K)^{-1/2}$ with $c_1 = 1$, $c_2 = 1/\sqrt{5}$, and $c_3 \ge 1/7$.

## Main declarations

* `Papers.arxiv_2607_27780.hyperbolicRegion`,
  `Papers.arxiv_2607_27780.isOpen_hyperbolicRegion`,
  `Papers.arxiv_2607_27780.one_le_abs_prod_of_notMem_hyperbolicRegion`: the open unit hyperbolic
  region $H^d = \{x \in \mathbb{R}^d : |\prod_i x_i| < 1\}$ and its basic properties.
* `Papers.arxiv_2607_27780.minkowskiEmbedding`, `Papers.arxiv_2607_27780.minkowskiLattice`,
  `Papers.arxiv_2607_27780.isIntegral_minkowskiEmbedding_apply`,
  `Papers.arxiv_2607_27780.exists_ringOfIntegers_eq_minkowskiEmbedding_of_isGalois`,
  `Papers.arxiv_2607_27780.abs_prod_minkowskiEmbedding`,
  `Papers.arxiv_2607_27780.minkowskiLattice_inter_hyperbolicRegion_eq_zero`,
  `Papers.arxiv_2607_27780.covolume_minkowskiLattice`: Minkowski ring embedding
  $K \to \mathbb{R}^d$, integrality and Galois inclusion $\Lambda_K \subseteq (\mathcal{O}_K)^d$,
  integer lattice $\Lambda_K \subseteq \mathbb{R}^d$,
  $|\prod_i \sigma_i(x)| = |N_{K/\mathbb{Q}}(x)|$, $\Lambda_K \cap H^d = \{0\}$, and
  $\mathrm{covol}(\Lambda_K) = \sqrt{\Delta_K}$.
* `Papers.arxiv_2607_27780.minkowskiSublattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiSublattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiLattice_le_covolume_minkowskiSublattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiLattice_lt_covolume_minkowskiSublattice`,
  `Papers.arxiv_2607_27780.inv_covolume_minkowskiSublattice_lt_inv_covolume_minkowskiLattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiSublattice_ideal`,
  `Papers.arxiv_2607_27780.covolume_minkowskiSublattice_adjoin`: finite-index sublattices from
  additive subgroups $L \le \mathcal{O}_K$, covolume monotonicity and strict density reduction for
  proper subgroups, nonzero ideals, and monogenic orders $\mathbb{Z}[\theta]$.
* `Papers.arxiv_2607_27780.exists_totallyReal_galois_intermediateField`,
  `Papers.arxiv_2607_27780.exists_fullRank_lattice_inter_hyperbolicRegion_eq_zero`,
  `Papers.arxiv_2607_27780.footnoteOne_cyclotomicSeven_counterexample`: repaired cyclotomic
  construction of a real cyclic degree-$d$ Galois extension, unconditional lattice existence, and
  the $(d, p) = (3, 7)$ counterexample to the literal generator in Footnote 1.
* `Papers.arxiv_2607_27780.exampleLattice2D`, `Papers.arxiv_2607_27780.cosSevenGenerator`,
  `Papers.arxiv_2607_27780.cosSevenGenerator_eq_zeta_add_conj`,
  `Papers.arxiv_2607_27780.cubicSevenField`, `Papers.arxiv_2607_27780.exampleLattice3D`:
  explicit $d = 2$ and $d = 3$ lattices of covolumes $2\sqrt{2}$ and $7$, with
  $\alpha = \zeta_7 + \overline{\zeta_7} = 2\cos(2\pi/7)$ and
  $\Delta_{\mathbb{Q}(2\cos(2\pi/7))} = 49$.
* `Papers.arxiv_2607_27780.TotallyRealDiscrSet`,
  `Papers.arxiv_2607_27780.minTotallyRealDiscr`,
  `Papers.arxiv_2607_27780.gowersLatticeConstant`,
  `Papers.arxiv_2607_27780.exists_lattice_achieving_gowersLatticeConstant`: minimal totally real
  discriminant in degree $d$, constant $c_d = (\min \Delta_K)^{-1/2}$, attainment, and small-$d$
  values $c_1 = 1$, $c_2 = 1/\sqrt{5}$, $c_3 \ge 1/7$.

## Source correspondence

* Section 2, `H^d` display (L124–127): `Papers.arxiv_2607_27780.hyperbolicRegion`,
  `Papers.arxiv_2607_27780.isOpen_hyperbolicRegion`.
* `\label{construction}` (L128–142):
  `Papers.arxiv_2607_27780.exists_fullRank_lattice_inter_hyperbolicRegion_eq_zero`,
  `Papers.arxiv_2607_27780.exists_totallyReal_galois_intermediateField`,
  `Papers.arxiv_2607_27780.isIntegral_minkowskiEmbedding_apply`,
  `Papers.arxiv_2607_27780.exists_ringOfIntegers_eq_minkowskiEmbedding_of_isGalois`,
  `Papers.arxiv_2607_27780.abs_prod_minkowskiEmbedding`,
  `Papers.arxiv_2607_27780.minkowskiLattice_inter_hyperbolicRegion_eq_zero`.
* Section 2, Remark 3 on totally real fields (explicitly defined in `v2` at L145 as degree-$d$
  extensions all of whose field embeddings in $\mathbb{C}$ end up in $\mathbb{R}$, matching
  `NumberField.IsTotallyReal K`) and finite-index subgroups (L144–146):
  `Papers.arxiv_2607_27780.minkowskiLattice`, `Papers.arxiv_2607_27780.minkowskiSublattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiSublattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiLattice_le_covolume_minkowskiSublattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiLattice_lt_covolume_minkowskiSublattice`,
  `Papers.arxiv_2607_27780.inv_covolume_minkowskiSublattice_lt_inv_covolume_minkowskiLattice`,
  `Papers.arxiv_2607_27780.covolume_minkowskiSublattice_ideal`,
  `Papers.arxiv_2607_27780.covolume_minkowskiSublattice_adjoin`.
* Section 2, $d = 2$ and $d = 3$ examples and covolume formula (L148–154):
  `Papers.arxiv_2607_27780.covolume_minkowskiLattice`,
  `Papers.arxiv_2607_27780.exampleLattice2D`,
  `Papers.arxiv_2607_27780.covolume_exampleLattice2D`,
  `Papers.arxiv_2607_27780.cosSevenGenerator_eq_zeta_add_conj`,
  `Papers.arxiv_2607_27780.cubicSevenField`,
  `Papers.arxiv_2607_27780.discr_cubicSevenField`, `Papers.arxiv_2607_27780.exampleLattice3D`,
  `Papers.arxiv_2607_27780.covolume_exampleLattice3D`,
  `Papers.arxiv_2607_27780.coord_mem_cubicSevenField_of_mem_exampleLattice3D`.
* `\label{cd}` (L170–174): `Papers.arxiv_2607_27780.TotallyRealDiscrSet`,
  `Papers.arxiv_2607_27780.minTotallyRealDiscr`,
  `Papers.arxiv_2607_27780.gowersLatticeConstant`,
  `Papers.arxiv_2607_27780.exists_lattice_achieving_gowersLatticeConstant`,
  `Papers.arxiv_2607_27780.minTotallyRealDiscr_two`,
  `Papers.arxiv_2607_27780.gowersLatticeConstant_two`,
  `Papers.arxiv_2607_27780.minTotallyRealDiscr_three_le`.

## Formalization Notes

* In Footnote 1 (`hyperbola_version25-9.tex`, line 133, `arXiv:2607.27780v2`), for a prime
  $p \equiv 1 \pmod{2d}$ the text defines $H \le \mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ as
  the subgroup generated by $\zeta_p \mapsto \zeta_p^d$ and states $|H| = (p - 1)/d$. In fact
  $\zeta_p \mapsto \zeta_p^d$ has order $\mathrm{ord}_p(d)$, which need not equal $(p - 1)/d$: for
  $d = 3$ and $p = 7$, $3$ is a primitive root modulo $7$, so $\zeta_7 \mapsto \zeta_7^3$ has
  order $6 \ne 2$ and its fixed field has degree $1 \ne 3$
  (`Papers.arxiv_2607_27780.footnoteOne_cyclotomicSeven_counterexample`).
  Replacing $\zeta_p \mapsto \zeta_p^d$ by $\sigma^d$ for a generator $\sigma$ of
  $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ (via `ZMod.gaussianPeriodField`) gives
  $|H| = (p - 1)/d$ and a totally real Galois subfield of exact degree $d$
  (`Papers.arxiv_2607_27780.exists_totallyReal_galois_intermediateField`).
-/

public section

namespace Papers.arxiv_2607_27780

open scoped Finset NumberField Polynomial
open IntermediateField MeasureTheory NumberField NumberField.InfinitePlace Polynomial

/-! ### 1. The unit hyperbolic region $H^d$ -/

section HyperbolicRegion

/-- The open unit hyperbolic region $H^d = \{x \in \mathbb{R}^d : |\prod_{i=1}^d x_i| < 1\}$. -/
def hyperbolicRegion (d : ℕ) : Set (Fin d → ℝ) :=
  {x | |∏ i : Fin d, x i| < 1}

/-- Definitional unfolding of `Papers.arxiv_2607_27780.hyperbolicRegion`. -/
theorem hyperbolicRegion_def (d : ℕ) :
    hyperbolicRegion d = {x | |∏ i : Fin d, x i| < 1} := by rfl

@[simp, grind =]
theorem mem_hyperbolicRegion_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ hyperbolicRegion d ↔ |∏ i : Fin d, x i| < 1 := Iff.rfl

/-- The unit hyperbolic region $H^d \subseteq \mathbb{R}^d$ is open. -/
theorem isOpen_hyperbolicRegion (d : ℕ) : IsOpen (hyperbolicRegion d) :=
  isOpen_lt (continuous_abs.comp (continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i))
    continuous_const

/-- The unit hyperbolic region $H^d$ is symmetric under negation. -/
theorem neg_mem_hyperbolicRegion {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ hyperbolicRegion d) :
    -x ∈ hyperbolicRegion d := by
  rw [mem_hyperbolicRegion_iff] at hx ⊢
  have hprod : (∏ i : Fin d, (-x) i) = (-1 : ℝ) ^ d * ∏ i : Fin d, x i := by
    simp [Pi.neg_apply, Finset.prod_neg]
  rw [hprod, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hx

/-- For every positive dimension $d > 0$, the origin belongs to $H^d$. -/
theorem zero_mem_hyperbolicRegion {d : ℕ} (hd : 0 < d) :
    (0 : Fin d → ℝ) ∈ hyperbolicRegion d := by
  rw [mem_hyperbolicRegion_iff, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl, abs_zero]
  exact zero_lt_one

/-- Every vector outside $H^d$ has coordinate product of absolute value at least $1$. -/
theorem one_le_abs_prod_of_notMem_hyperbolicRegion {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∉ hyperbolicRegion d) : 1 ≤ |∏ i : Fin d, x i| :=
  le_of_not_gt (mt mem_hyperbolicRegion_iff.mpr hx)

end HyperbolicRegion

/-! ### 2. Minkowski lattice of a totally real number field and finite-index sublattices -/

section MinkowskiLattice

/-- A totally real field has no complex infinite places. -/
private local instance instIsEmptyComplexPlaces (K : Type*) [Field K]
    [NumberField.IsTotallyReal K] : IsEmpty {w : InfinitePlace K // IsComplex w} :=
  ⟨fun w ↦ (not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩

section

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K] {d : ℕ}

/-- The discriminant of any totally real number field is strictly positive. -/
theorem discr_pos_of_isTotallyReal : 0 < NumberField.discr K := by
  have hsign := NumberField.sign_discr K
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, pow_zero] at hsign
  exact Int.sign_eq_one_iff_pos.mp hsign

/-- Bijection between the real infinite places of a degree-$d$ totally real number field $K$
and `Fin d`. -/
noncomputable def realPlaceEquiv (hd : Module.finrank ℚ K = d) :
    {w : InfinitePlace K // IsReal w} ≃ Fin d := by
  classical
  exact Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, ← nrRealPlaces, ← NumberField.IsTotallyReal.finrank K, hd]

/-- The Minkowski ring embedding $K \to \mathbb{R}^d$ of a degree-$d$ totally real number field
$K$, sending $x \in K$ to its real embeddings indexed by `Fin d`. -/
noncomputable def minkowskiEmbedding (hd : Module.finrank ℚ K = d) : K →+* (Fin d → ℝ) :=
  RingHom.pi fun i ↦ embedding_of_isReal ((realPlaceEquiv K hd).symm i).2

/-- Definitional unfolding of `Papers.arxiv_2607_27780.minkowskiEmbedding`. -/
theorem minkowskiEmbedding_def (hd : Module.finrank ℚ K = d) :
    minkowskiEmbedding K hd =
      RingHom.pi fun i ↦ embedding_of_isReal ((realPlaceEquiv K hd).symm i).2 := by rfl

@[simp, grind =]
theorem minkowskiEmbedding_apply (hd : Module.finrank ℚ K = d) (x : K) (i : Fin d) :
    minkowskiEmbedding K hd x i =
      embedding_of_isReal ((realPlaceEquiv K hd).symm i).2 x := by rfl

/-- `minkowskiEmbedding K hd` is injective. -/
theorem minkowskiEmbedding_injective (hd : Module.finrank ℚ K = d) :
    Function.Injective (minkowskiEmbedding K hd) := by
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  exact RingHom.injective (minkowskiEmbedding K hd)

/-- Every coordinate of the Minkowski image of an algebraic integer $\alpha \in \mathcal{O}_K$
is integral over $\mathbb{Z}$. -/
theorem isIntegral_minkowskiEmbedding_apply (hd : Module.finrank ℚ K = d) (α : 𝓞 K) (i : Fin d) :
    IsIntegral ℤ (minkowskiEmbedding K hd (α : K) i) :=
  α.2.map (embedding_of_isReal ((realPlaceEquiv K hd).symm i).2).toIntAlgHom

/-- **Norm-product identity**: for any totally real number field $K$ of degree $d$ and $x \in K$,
the absolute value of the coordinate product of `minkowskiEmbedding K hd x` equals
$|N_{K/\mathbb{Q}}(x)|$. -/
theorem abs_prod_minkowskiEmbedding (hd : Module.finrank ℚ K = d) (x : K) :
    |∏ i : Fin d, minkowskiEmbedding K hd x i| = |(Algebra.norm ℚ x : ℝ)| := by
  classical
  rw [Finset.abs_prod]
  have h1 : (∏ i : Fin d, |minkowskiEmbedding K hd x i|) =
      ∏ w : {w : InfinitePlace K // IsReal w}, |embedding_of_isReal w.2 x| :=
    Equiv.prod_comp (realPlaceEquiv K hd).symm (fun w ↦ |embedding_of_isReal w.2 x|)
  have h2 : (∏ w : {w : InfinitePlace K // IsReal w}, |embedding_of_isReal w.2 x|) =
      ∏ v : InfinitePlace K, v x ^ mult v := by
    rw [← Equiv.prod_comp (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
      (fun v : InfinitePlace K ↦ v x ^ mult v)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change |embedding_of_isReal w.2 x| = w.1 x ^ w.1.mult
    rw [← Real.norm_eq_abs, norm_embedding_of_isReal w.2, NumberField.IsTotallyReal.mult_eq w.1,
      pow_one]
  rw [h1, h2, prod_eq_abs_norm, Rat.cast_abs]

/-- The full-rank Minkowski integer lattice $\Lambda_K \subseteq \mathbb{R}^d$ of a totally real
number field $K$ of degree $d$, defined as the image of $\mathcal{O}_K$ under
`minkowskiEmbedding K hd`. -/
noncomputable def minkowskiLattice (hd : Module.finrank ℚ K = d) : Submodule ℤ (Fin d → ℝ) :=
  LinearMap.range (((minkowskiEmbedding K hd).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap)

/-- Definitional unfolding of `Papers.arxiv_2607_27780.minkowskiLattice`. -/
theorem minkowskiLattice_def (hd : Module.finrank ℚ K = d) :
    minkowskiLattice K hd = LinearMap.range
      (((minkowskiEmbedding K hd).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap) := by rfl

@[simp, grind =]
theorem mem_minkowskiLattice_iff (hd : Module.finrank ℚ K = d) {x : Fin d → ℝ} :
    x ∈ minkowskiLattice K hd ↔ ∃ α : 𝓞 K, minkowskiEmbedding K hd (α : K) = x :=
  LinearMap.mem_range

/-- The all-ones vector $(1, \dots, 1)$ belongs to `minkowskiLattice K hd`. -/
theorem one_mem_minkowskiLattice (hd : Module.finrank ℚ K = d) :
    (fun _ : Fin d ↦ (1 : ℝ)) ∈ minkowskiLattice K hd :=
  (mem_minkowskiLattice_iff K hd).mpr ⟨1, by ext i; simp⟩

private noncomputable def mixedEquivAux (hd : Module.finrank ℚ K = d) :
    NumberField.mixedEmbedding.mixedSpace K ≃ₗ[ℝ] (Fin d → ℝ) :=
  let rpe := realPlaceEquiv K hd
  { toFun := fun x i ↦ x.1 (rpe.symm i)
    invFun := fun y ↦ (fun w ↦ y (rpe w), 0)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun x ↦ Prod.ext (funext fun w ↦ by simp [rpe]) (Subsingleton.elim _ _)
    right_inv := fun y ↦ funext fun i ↦ by simp [rpe] }

private lemma minkowskiLattice_eq_comap_aux (hd : Module.finrank ℚ K = d)
    [Fintype {w : InfinitePlace K // IsReal w}] [Fintype {w : InfinitePlace K // IsComplex w}] :
    minkowskiLattice K hd = ZLattice.comap ℝ (NumberField.mixedEmbedding.integerLattice K)
      (LinearEquiv.toContinuousLinearEquiv (mixedEquivAux K hd)).symm.toLinearMap := by
  ext y
  rw [mem_minkowskiLattice_iff, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage,
    SetLike.mem_coe, LinearMap.mem_range]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨α, ?_⟩, fun ⟨α, hα⟩ ↦ ⟨α, ?_⟩⟩
  · subst hα
    refine Prod.ext (funext fun w ↦ ?_) (Subsingleton.elim _ _)
    simp [mixedEquivAux]
  · ext i
    have hfst := congrFun (congrArg Prod.fst hα) ((realPlaceEquiv K hd).symm i)
    simpa [mixedEquivAux] using hfst

/-- `minkowskiLattice K hd` carries the discrete topology in $\mathbb{R}^d$. -/
instance instDiscreteTopologyMinkowskiLattice (hd : Module.finrank ℚ K = d) :
    DiscreteTopology (minkowskiLattice K hd) := by
  classical
  rw [minkowskiLattice_eq_comap_aux K hd]
  infer_instance

/-- `minkowskiLattice K hd` is a full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^d$. -/
instance instIsZLatticeMinkowskiLattice (hd : Module.finrank ℚ K = d) :
    IsZLattice ℝ (minkowskiLattice K hd) where
  span_top := by
    classical
    rw [minkowskiLattice_eq_comap_aux K hd]
    exact IsZLattice.span_top

/-- For any totally real number field $K$ of degree $d$, the Minkowski lattice $\Lambda_K$
intersects the unit hyperbolic region $H^d$ solely at the origin. -/
theorem minkowskiLattice_inter_hyperbolicRegion_eq_zero (hd : Module.finrank ℚ K = d) :
    (minkowskiLattice K hd : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0} := by
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  refine Set.Subset.antisymm (fun x ⟨hxΛ, hxH⟩ ↦ ?_) ?_
  · obtain ⟨α, rfl⟩ := (mem_minkowskiLattice_iff K hd).mp hxΛ
    rw [mem_hyperbolicRegion_iff, abs_prod_minkowskiEmbedding] at hxH
    have hnorm : (Algebra.norm ℚ (α : K) : ℝ) = ((Algebra.norm ℤ α : ℤ) : ℝ) := by
      exact_mod_cast (Algebra.coe_norm_int α).symm
    rw [hnorm, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hxH
    have hq : Algebra.norm ℚ (α : K) = 0 := by rw [← Algebra.coe_norm_int, hxH, Int.cast_zero]
    simp [Algebra.norm_eq_zero_iff.mp hq]
  · rw [Set.singleton_subset_iff]
    exact ⟨Submodule.zero_mem _, zero_mem_hyperbolicRegion hd_pos⟩

/-- **Covolume of the Minkowski lattice**: $\mathrm{vol}(\mathbb{R}^d/\Lambda_K) = \sqrt{\Delta_K}$
for every totally real number field $K$ of degree $d$. -/
theorem covolume_minkowskiLattice (hd : Module.finrank ℚ K = d) :
    ZLattice.covolume (minkowskiLattice K hd) = Real.sqrt (NumberField.discr K : ℝ) := by
  classical
  have : IsProbabilityMeasure (volume : Measure ({w : InfinitePlace K // IsComplex w} → ℂ)) := by
    rw [MeasureTheory.volume_pi, Measure.pi_of_empty]; infer_instance
  have hfst : MeasurePreserving Prod.fst
      (volume : Measure (NumberField.mixedEmbedding.mixedSpace K))
      (volume : Measure ({w : InfinitePlace K // IsReal w} → ℝ)) :=
    MeasureTheory.measurePreserving_fst
  have hpi : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (realPlaceEquiv K hd) (MeasurableEquiv.refl ℝ))
      volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (realPlaceEquiv K hd) (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
  have hmp : MeasurePreserving
      (LinearEquiv.toContinuousLinearEquiv (mixedEquivAux K hd)).toHomeomorph.toMeasurableEquiv
      volume volume :=
    hpi.comp hfst
  rw [minkowskiLattice_eq_comap_aux K hd,
    ZLattice.covolume_comap (NumberField.mixedEmbedding.integerLattice K) volume volume hmp.symm,
    NumberField.mixedEmbedding.covolume_integerLattice,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, pow_zero, one_mul,
    abs_of_pos (Int.cast_pos.mpr (discr_pos_of_isTotallyReal K))]

/-- The Minkowski image in $\mathbb{R}^d$ of an additive subgroup (`ℤ`-submodule)
$L \le \mathcal{O}_K$ of a degree-$d$ totally real number field $K$. -/
noncomputable def minkowskiSublattice (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) : Submodule ℤ (Fin d → ℝ) :=
  L.map (((minkowskiEmbedding K hd).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap)

/-- Definitional unfolding of `Papers.arxiv_2607_27780.minkowskiSublattice`. -/
theorem minkowskiSublattice_def (hd : Module.finrank ℚ K = d) (L : Submodule ℤ (𝓞 K)) :
    minkowskiSublattice K hd L =
      L.map (((minkowskiEmbedding K hd).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap) := by
  rfl

@[simp, grind =]
theorem mem_minkowskiSublattice_iff (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) {x : Fin d → ℝ} :
    x ∈ minkowskiSublattice K hd L ↔ ∃ α ∈ L, minkowskiEmbedding K hd (α : K) = x :=
  Submodule.mem_map

/-- At $L = \top$, `minkowskiSublattice K hd ⊤` coincides with `minkowskiLattice K hd`. -/
@[simp]
theorem minkowskiSublattice_top (hd : Module.finrank ℚ K = d) :
    minkowskiSublattice K hd ⊤ = minkowskiLattice K hd :=
  Submodule.map_top _

/-- Every `minkowskiSublattice K hd L` is contained in `minkowskiLattice K hd`. -/
theorem minkowskiSublattice_le_minkowskiLattice (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) :
    minkowskiSublattice K hd L ≤ minkowskiLattice K hd := by
  rw [← minkowskiSublattice_top K hd]
  exact Submodule.map_mono le_top

/-- Every `minkowskiSublattice K hd L` carries the discrete topology in $\mathbb{R}^d$. -/
instance instDiscreteTopologyMinkowskiSublattice (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) : DiscreteTopology (minkowskiSublattice K hd L) :=
  DiscreteTopology.of_continuous_injective
    (Continuous.subtype_mk continuous_subtype_val fun x ↦
      minkowskiSublattice_le_minkowskiLattice K hd L x.2)
    (Submodule.inclusion_injective (minkowskiSublattice_le_minkowskiLattice K hd L))

/-- If $L \le \mathcal{O}_K$ has finite additive index, then `minkowskiSublattice K hd L` is a
full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^d$. -/
instance instIsZLatticeMinkowskiSublattice (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) [L.toAddSubgroup.FiniteIndex] :
    IsZLattice ℝ (minkowskiSublattice K hd L) where
  span_top := by
    rw [eq_top_iff, ← (instIsZLatticeMinkowskiLattice K hd).span_top, Submodule.span_le]
    intro x hx
    obtain ⟨α, rfl⟩ := (mem_minkowskiLattice_iff K hd).mp hx
    set m : ℕ := L.toAddSubgroup.index
    have hm_pos : 0 < m := AddSubgroup.index_pos
    have hm_mem : m • α ∈ L := by
      change m • α ∈ L.toAddSubgroup
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      have : Fintype (𝓞 K ⧸ L.toAddSubgroup) := AddSubgroup.fintypeQuotientOfFiniteIndex
      rw [show m = Fintype.card (𝓞 K ⧸ L.toAddSubgroup) by
        rw [← Nat.card_eq_fintype_card]; rfl]
      exact card_nsmul_eq_zero
    have hmx : (m : ℝ) • minkowskiEmbedding K hd (α : K) ∈ minkowskiSublattice K hd L := by
      refine (mem_minkowskiSublattice_iff K hd L).mpr ⟨m • α, hm_mem, ?_⟩
      ext i; simp [nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simpa [inv_smul_smul₀ hm_ne] using
      Submodule.smul_mem (Submodule.span ℝ (minkowskiSublattice K hd L : Set (Fin d → ℝ)))
        (m : ℝ)⁻¹ (Submodule.subset_span hmx)

/-- For any $\mathbb{Z}$-submodule $L \le \mathcal{O}_K$, `minkowskiSublattice K hd L` intersects
the unit hyperbolic region $H^d$ solely at $0$. -/
theorem minkowskiSublattice_inter_hyperbolicRegion_eq_zero (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) :
    (minkowskiSublattice K hd L : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0} := by
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  refine Set.Subset.antisymm ?_ ?_
  · rw [← minkowskiLattice_inter_hyperbolicRegion_eq_zero K hd]
    exact Set.inter_subset_inter_left _ (minkowskiSublattice_le_minkowskiLattice K hd L)
  · rw [Set.singleton_subset_iff]
    exact ⟨Submodule.zero_mem _, zero_mem_hyperbolicRegion hd_pos⟩

/-- **Covolume of a finite-index Minkowski sublattice**: for any finite-index $\mathbb{Z}$-submodule
$L \le \mathcal{O}_K$, $\mathrm{covol}(\Lambda_L) = [\mathcal{O}_K : L]\sqrt{\Delta_K}$. -/
theorem covolume_minkowskiSublattice (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) [L.toAddSubgroup.FiniteIndex] :
    ZLattice.covolume (minkowskiSublattice K hd L) =
      (L.toAddSubgroup.index : ℝ) * Real.sqrt (NumberField.discr K : ℝ) := by
  have hpos : 0 < ZLattice.covolume (minkowskiLattice K hd) :=
    ZLattice.covolume_pos (minkowskiLattice K hd) volume
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex
    (minkowskiSublattice K hd L) (minkowskiLattice K hd)
    (minkowskiSublattice_le_minkowskiLattice K hd L)
  let f := ((minkowskiEmbedding K hd).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap
  have hf_inj : Function.Injective f :=
    (minkowskiEmbedding_injective K hd).comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hrel : (minkowskiSublattice K hd L).toAddSubgroup.relIndex
      (minkowskiLattice K hd).toAddSubgroup = L.toAddSubgroup.index := by
    rw [← minkowskiSublattice_top K hd]
    change (L.toAddSubgroup.map f.toAddMonoidHom).relIndex
        ((⊤ : AddSubgroup (𝓞 K)).map f.toAddMonoidHom) = L.toAddSubgroup.index
    rw [AddSubgroup.relIndex_map_map_of_injective _ _ hf_inj, AddSubgroup.relIndex_top_right]
  rw [hrel, div_eq_iff hpos.ne', covolume_minkowskiLattice K hd] at hdiv
  exact hdiv

/-- Covolume specialization for a nonzero ideal $I \trianglelefteq \mathcal{O}_K$. -/
theorem covolume_minkowskiSublattice_ideal (hd : Module.finrank ℚ K = d)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ZLattice.covolume (minkowskiSublattice K hd (I.restrictScalars ℤ)) =
      ((I.restrictScalars ℤ).toAddSubgroup.index : ℝ) * Real.sqrt (NumberField.discr K : ℝ) := by
  have : (I.restrictScalars ℤ).toAddSubgroup.FiniteIndex := Ideal.finiteIndex hI
  exact covolume_minkowskiSublattice K hd (I.restrictScalars ℤ)

/-- Every monogenic order $\mathbb{Z}[\theta] \subseteq \mathcal{O}_K$ generated by an integral
primitive element $\theta$ has finite additive index in $\mathcal{O}_K$, and its Minkowski
sublattice has covolume $[\mathcal{O}_K : \mathbb{Z}[\theta]] \sqrt{\Delta_K}$. -/
theorem covolume_minkowskiSublattice_adjoin (hd : Module.finrank ℚ K = d)
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    ZLattice.covolume (minkowskiSublattice K hd θ.adjoin.toSubmodule) =
      (θ.index : ℝ) * Real.sqrt (NumberField.discr K : ℝ) := by
  have : Finite (𝓞 K ⧸ θ.adjoin.toSubmodule.toAddSubgroup) := θ.finite_quotient
  have : θ.adjoin.toSubmodule.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  rw [covolume_minkowskiSublattice K hd θ.adjoin.toSubmodule, θ.index_def]
  rfl

/-- Passing to any finite-index additive subgroup $L \le \mathcal{O}_K$ cannot decrease the
covolume of the Minkowski lattice. -/
theorem covolume_minkowskiLattice_le_covolume_minkowskiSublattice (hd : Module.finrank ℚ K = d)
    (L : Submodule ℤ (𝓞 K)) [L.toAddSubgroup.FiniteIndex] :
    ZLattice.covolume (minkowskiLattice K hd) ≤ ZLattice.covolume (minkowskiSublattice K hd L) := by
  rw [covolume_minkowskiLattice K hd, covolume_minkowskiSublattice K hd L]
  have h1 : (1 : ℝ) ≤ (L.toAddSubgroup.index : ℝ) := by
    exact_mod_cast (AddSubgroup.index_pos (H := L.toAddSubgroup))
  nlinarith [Real.sqrt_nonneg (NumberField.discr K : ℝ)]

/-- Passing to any proper finite-index additive subgroup $L < \mathcal{O}_K$ strictly increases
the covolume of the Minkowski lattice (reducing lattice density). -/
theorem covolume_minkowskiLattice_lt_covolume_minkowskiSublattice (hd : Module.finrank ℚ K = d)
    {L : Submodule ℤ (𝓞 K)} [L.toAddSubgroup.FiniteIndex] (hL : L ≠ ⊤) :
    ZLattice.covolume (minkowskiLattice K hd) < ZLattice.covolume (minkowskiSublattice K hd L) := by
  rw [covolume_minkowskiLattice K hd, covolume_minkowskiSublattice K hd L]
  have hne : L.toAddSubgroup ≠ ⊤ := fun h ↦ hL (Submodule.ext fun x ↦ by
    change x ∈ L.toAddSubgroup ↔ x ∈ (⊤ : AddSubgroup (𝓞 K)); rw [h])
  have hidx_pos : 0 < L.toAddSubgroup.index := AddSubgroup.index_pos
  have hidx_ne1 : L.toAddSubgroup.index ≠ 1 := mt AddSubgroup.index_eq_one.mp hne
  have h1 : (1 : ℝ) < (L.toAddSubgroup.index : ℝ) := by
    exact_mod_cast (by omega : 1 < L.toAddSubgroup.index)
  have hsqrt : 0 < Real.sqrt (NumberField.discr K : ℝ) :=
    Real.sqrt_pos.mpr (Int.cast_pos.mpr (discr_pos_of_isTotallyReal K))
  nlinarith

/-- Passing to any proper finite-index additive subgroup $L < \mathcal{O}_K$ strictly decreases
the inverse covolume (density) of the Minkowski lattice. -/
theorem inv_covolume_minkowskiSublattice_lt_inv_covolume_minkowskiLattice
    (hd : Module.finrank ℚ K = d) {L : Submodule ℤ (𝓞 K)} [L.toAddSubgroup.FiniteIndex]
    (hL : L ≠ ⊤) :
    (ZLattice.covolume (minkowskiSublattice K hd L))⁻¹ <
      (ZLattice.covolume (minkowskiLattice K hd))⁻¹ :=
  inv_strictAnti₀ (ZLattice.covolume_pos (minkowskiLattice K hd) volume)
    (covolume_minkowskiLattice_lt_covolume_minkowskiSublattice K hd hL)

end

/-- For a real Galois extension $K \subseteq \mathbb{R}$ of degree $d$ over $\mathbb{Q}$, every
coordinate of the Minkowski image of $\alpha \in \mathcal{O}_K$ lies in $\mathcal{O}_K$, so
$\Lambda_K \subseteq (\mathcal{O}_K)^d \subseteq \mathbb{R}^d$. -/
theorem exists_ringOfIntegers_eq_minkowskiEmbedding_of_isGalois
    (K : IntermediateField ℚ ℝ) [NumberField K] [IsGalois ℚ K] [NumberField.IsTotallyReal K]
    {d : ℕ} (hd : Module.finrank ℚ K = d) (α : 𝓞 K) (i : Fin d) :
    ∃ β : 𝓞 K, ((β : K) : ℝ) = minkowskiEmbedding K hd (α : K) i := by
  let φ : K →ₐ[ℚ] ℝ := (embedding_of_isReal ((realPlaceEquiv K hd).symm i).2).toRatAlgHom
  set p : K[X] := (minpoly ℚ (α : K)).map (algebraMap ℚ K)
  have hsplit : p.Splits := Normal.splits (F := ℚ) (K := K) inferInstance (α : K)
  have hmon : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (α : K))).map _
  have heval : Polynomial.aeval (φ (α : K)) p = 0 := by
    rw [show p = (minpoly ℚ (α : K)).map (algebraMap ℚ K) from rfl,
      Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [hsplit.eq_prod_roots, hmon.leadingCoeff, C_1, one_mul, map_multiset_prod,
    Multiset.map_map] at heval
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval)
  have hr_eq : (r : ℝ) = minkowskiEmbedding K hd (α : K) i :=
    (sub_eq_zero.mp (by simpa using hr : φ (α : K) - (r : ℝ) = 0)).symm
  have hr_int : IsIntegral ℤ r :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℝ)).mp <| by
      change IsIntegral ℤ (r : ℝ)
      rw [hr_eq]
      exact isIntegral_minkowskiEmbedding_apply K hd α i
  exact ⟨⟨r, hr_int⟩, hr_eq⟩

end MinkowskiLattice

/-! ### 3. Repaired Footnote 1 cyclotomic construction and counterexample -/

section CyclotomicExistence

/-- **Repaired Footnote 1 construction**: for every positive integer $d$, there exist a prime
$p > 2d$ with $p \equiv 1 \pmod{2d}$, a primitive $p$-th root of unity
$\zeta \in \mathbb{Q}(\zeta_p)$, and a primitive root $g \in (\mathbb{Z}/p\mathbb{Z})^\times$
such that the Gaussian period subfield $\mathbb{Q}(\delta_d(p)) \subseteq \mathbb{Q}(\zeta_p)$
is a totally real Galois extension of $\mathbb{Q}$ of exact degree $d$. -/
theorem exists_totallyReal_galois_intermediateField {d : ℕ} (hd : 0 < d) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ζ : CyclotomicField p ℚ) (g : (ZMod p)ˣ),
      2 * d < p ∧ p ≡ 1 [MOD 2 * d] ∧ IsPrimitiveRoot ζ p ∧ orderOf g = p - 1 ∧
      IsGalois ℚ (ZMod.gaussianPeriodField ζ p d g) ∧
      NumberField.IsTotallyReal (ZMod.gaussianPeriodField ζ p d g) ∧
      Module.finrank ℚ (ZMod.gaussianPeriodField ζ p d g) = d := by
  obtain ⟨p, hp_gt, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * d) (by omega) (Nat.coprime_one_left (2 * d))
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let L := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ L := CyclotomicField.isCyclotomicExtension p ℚ
  have h2d_dvd : 2 * d ∣ p - 1 := by
    have hmod' : p % (2 * d) = 1 % (2 * d) := hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * d)] at hmod'
    exact ⟨p / (2 * d), by have := Nat.div_add_mod p (2 * d); omega⟩
  obtain ⟨m, hm⟩ := h2d_dvd
  have hd_dvd : d ∣ p - 1 := ⟨2 * m, by rw [hm]; ring⟩
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 :=
    (ZMod.orderOf_eq_pred_iff_zpowers_eq_top g).mpr <| by ext x; simpa using hg_gen x
  let ζ := IsCyclotomicExtension.zeta p ℚ L
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  let E := ZMod.gaussianPeriodField ζ p d g
  have hgal : IsGalois ℚ E := ZMod.isGalois_gaussianPeriodField hd_dvd hζ hg_ord
  have hdeg : Module.finrank ℚ E = d := ZMod.finrank_gaussianPeriodField hd_dvd hζ hg_ord
  have htr : NumberField.IsTotallyReal E := by
    have hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
    let χ := IsCyclotomicExtension.autEquivPow L hirr
    have hdiv_eq : (p - 1) / d = 2 * m := by
      rw [hm, show 2 * d * m = d * (2 * m) by ring, Nat.mul_div_right _ hd]
    have hneg_mem : (-1 : (ZMod p)ˣ) ∈ Subgroup.zpowers (g ^ d) := by
      rw [ZMod.mem_zpowers_pow_iff_pow_div_eq_one hd_dvd hg_ord, hdiv_eq, pow_mul, neg_one_sq,
        one_pow]
    let τ_conj : Gal(L/ℚ) := χ.symm (-1)
    let δ : L := ZMod.gaussianPeriod ζ p d g
    have hτ_δ : τ_conj δ = δ := by
      rw [ZMod.aut_gaussianPeriod_eq_self_iff hd_dvd hζ hg_ord τ_conj]
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hneg_mem
      exact Subgroup.mem_zpowers_iff.mpr ⟨r, by rw [← map_pow, ← map_zpow, hr]⟩
    set k := ((-1 : (ZMod p)ˣ) : ZMod p).val
    obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff (k + 1) p).1 <| by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, Nat.cast_one,
        neg_add_cancel]
    have hτζ : τ_conj ζ = ζ⁻¹ := by
      have hpow := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr τ_conj hζ.pow_eq_one
      rw [show (IsCyclotomicExtension.autEquivPow L hirr τ_conj : ZMod p).val = k by
        simp [τ_conj, χ, k]] at hpow
      rw [hpow]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hu, pow_mul, hζ.pow_eq_one, one_pow])
    have hδ_real : δ ∈ NumberField.maximalRealSubfield L := fun φ ↦ by
      have hz : (φ ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      have hφζ : star (φ ζ) = (φ ζ)⁻¹ :=
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz hp.ne_zero)).symm
      calc star (φ δ)
          = ∑ j ∈ Finset.range ((p - 1) / d),
              (star (φ ζ)) ^ ((g ^ (j * d) : (ZMod p)ˣ).val.val) := by
            simp [δ, ZMod.gaussianPeriod_def]
        _ = ∑ j ∈ Finset.range ((p - 1) / d),
              φ ((τ_conj ζ) ^ ((g ^ (j * d) : (ZMod p)ˣ).val.val)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hφζ, hτζ, map_pow, map_inv₀]
        _ = φ (τ_conj δ) := by simp [δ, ZMod.gaussianPeriod_def]
        _ = φ δ := by rw [hτ_δ]
    have hle : E.toSubfield ≤ NumberField.maximalRealSubfield L := by
      let M : IntermediateField ℚ L :=
        { NumberField.maximalRealSubfield L with
          algebraMap_mem' := fun q φ ↦ by simp }
      change E ≤ M
      rw [show E = IntermediateField.adjoin ℚ {δ} from ZMod.gaussianPeriodField_def ζ p d g,
        IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hδ_real
    exact NumberField.isTotallyReal_iff_le_maximalRealSubfield.mpr hle
  exact ⟨p, ⟨hp⟩, ζ, g, hp_gt, hmod, hζ, hg_ord, hgal, htr, hdeg⟩

/-- **Existence of full-rank hyperbolic-avoiding lattices in every positive dimension**: for any
$d > 0$, there exists a full-rank $\mathbb{Z}$-lattice $\Lambda \subseteq \mathbb{R}^d$ satisfying
$\Lambda \cap H^d = \{0\}$. -/
theorem exists_fullRank_lattice_inter_hyperbolicRegion_eq_zero {d : ℕ} (hd : 0 < d) :
    ∃ (Λ : Submodule ℤ (Fin d → ℝ)) (_ : DiscreteTopology Λ),
      IsZLattice ℝ Λ ∧ (Λ : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0} := by
  obtain ⟨p, _, ζ, g, -, -, -, -, _, htr, hdeg⟩ := exists_totallyReal_galois_intermediateField hd
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let E := ZMod.gaussianPeriodField ζ p d g
  exact ⟨minkowskiLattice E hdeg, inferInstance, inferInstance,
    minkowskiLattice_inter_hyperbolicRegion_eq_zero E hdeg⟩

/-- **Footnote 1 literal-generator counterexample at $(d, p) = (3, 7)$**: $7$ is prime with
$7 \equiv 1 \pmod{2 \cdot 3}$, yet in $\mathrm{Gal}(\mathbb{Q}(\zeta_7)/\mathbb{Q})$ the
automorphism $\tau$ sending $\zeta_7 \mapsto \zeta_7^3$ has order $6 \ne (7 - 1)/3$ and its fixed
field has degree $1 \ne 3$ over $\mathbb{Q}$. -/
theorem footnoteOne_cyclotomicSeven_counterexample :
    Nat.Prime 7 ∧ 7 ≡ 1 [MOD 2 * 3] ∧
      ∃ (ζ : CyclotomicField 7 ℚ) (τ : Gal(CyclotomicField 7 ℚ / ℚ)),
        IsPrimitiveRoot ζ 7 ∧ τ ζ = ζ ^ 3 ∧
        orderOf τ = 6 ∧ orderOf τ ≠ (7 - 1) / 3 ∧
        Module.finrank ℚ (IntermediateField.fixedField (Subgroup.zpowers τ)) = 1 ∧
        Module.finrank ℚ (IntermediateField.fixedField (Subgroup.zpowers τ)) ≠ 3 := by
  refine ⟨by decide, by decide, ?_⟩
  have hord3 : orderOf (3 : ZMod 7) = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
    interval_cases m <;> decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let u₃ : (ZMod 7)ˣ := (ZMod.isUnit_natCast_of_orderOf_eq_pred hord3).unit
  have hu₃_val : (u₃ : ZMod 7) = 3 := IsUnit.unit_spec _
  have hu₃_ord : orderOf u₃ = 6 := ZMod.orderOf_unit_eq_pred_of_natCast hord3
  let L := CyclotomicField 7 ℚ
  let ζ := IsCyclotomicExtension.zeta 7 ℚ L
  have hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ L
  have hirr := Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 7)
  let χ := IsCyclotomicExtension.autEquivPow L hirr
  let τ : Gal(L/ℚ) := χ.symm u₃
  have hτ_zeta : τ ζ = ζ ^ 3 := by
    have h := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr τ hζ.pow_eq_one
    have hval3 : (3 : ZMod 7).val = 3 := rfl
    rw [show (IsCyclotomicExtension.autEquivPow L hirr τ : ZMod 7) = 3 by
      simpa [τ, χ] using hu₃_val, hval3] at h
    exact h
  have hτ_ord : orderOf τ = 6 := by
    rw [← orderOf_injective χ.toMonoidHom χ.injective, MulEquiv.coe_toMonoidHom,
      χ.apply_symm_apply, hu₃_ord]
  have hfin : Module.finrank ℚ (IntermediateField.fixedField (Subgroup.zpowers τ)) = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField (Subgroup.zpowers τ)) L
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hτ_ord,
      IsCyclotomicExtension.finrank L hirr, Nat.totient_prime (by decide : Nat.Prime 7)] at hmul
    omega
  exact ⟨ζ, τ, hζ, hτ_zeta, hτ_ord, by rw [hτ_ord]; decide, hfin, by rw [hfin]; decide⟩

end CyclotomicExistence

/-! ### 4. Concrete two- and three-dimensional lattice examples -/

section ConcreteExamples

/-- The explicit two-dimensional lattice
$\Lambda_2 = (1, 1)\mathbb{Z} + (\sqrt{2}, -\sqrt{2})\mathbb{Z} \subseteq \mathbb{R}^2$. -/
noncomputable def exampleLattice2D : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ ({![1, 1], ![Real.sqrt 2, -Real.sqrt 2]} : Set (Fin 2 → ℝ))

/-- Definitional unfolding of `Papers.arxiv_2607_27780.exampleLattice2D`. -/
theorem exampleLattice2D_def :
    exampleLattice2D =
      Submodule.span ℤ ({![1, 1], ![Real.sqrt 2, -Real.sqrt 2]} : Set (Fin 2 → ℝ)) := by rfl

private noncomputable def basis2DVec : Fin 2 → Fin 2 → ℝ :=
  ![![1, 1], ![Real.sqrt 2, -Real.sqrt 2]]

private lemma det_basis2DVec : (Matrix.of basis2DVec).det = -2 * Real.sqrt 2 := by
  rw [Matrix.det_fin_two]; simp [basis2DVec]; ring

private noncomputable def basis2D : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := by
  have hdet : (Pi.basisFun ℝ (Fin 2)).det basis2DVec = (Matrix.of basis2DVec).det := by
    rw [Pi.basisFun_det_apply]
  have hunit : IsUnit ((Pi.basisFun ℝ (Fin 2)).det basis2DVec) := by
    rw [hdet, det_basis2DVec, isUnit_iff_ne_zero]
    positivity
  exact basisOfLinearIndependentOfCardEqFinrank
    ((Pi.basisFun ℝ (Fin 2)).is_basis_iff_det.mpr hunit).1
    (Module.finrank_fintype_fun_eq_card ℝ).symm

private lemma coe_basis2D : (basis2D : Fin 2 → Fin 2 → ℝ) = basis2DVec := by
  ext i j; simp [basis2D]

private lemma exampleLattice2D_eq_span_basis2D :
    exampleLattice2D = Submodule.span ℤ (Set.range basis2D) := by
  rw [exampleLattice2D_def, coe_basis2D]
  congr 1; ext x; constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [basis2DVec]

/-- `exampleLattice2D` carries the discrete topology in $\mathbb{R}^2$. -/
instance instDiscreteTopologyExampleLattice2D : DiscreteTopology exampleLattice2D := by
  rw [exampleLattice2D_eq_span_basis2D]; infer_instance

/-- `exampleLattice2D` is a full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^2$. -/
instance instIsZLatticeExampleLattice2D : IsZLattice ℝ exampleLattice2D where
  span_top := by rw [exampleLattice2D_eq_span_basis2D]; exact ZSpan.span_top basis2D

/-- The vector $(1, 1)$ belongs to `exampleLattice2D`. -/
theorem one_mem_exampleLattice2D : ![1, 1] ∈ exampleLattice2D :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- `exampleLattice2D` intersects the two-dimensional hyperbolic region $H^2$ only at $0$. -/
theorem exampleLattice2D_inter_hyperbolicRegion_eq_zero :
    (exampleLattice2D : Set (Fin 2 → ℝ)) ∩ hyperbolicRegion 2 = {0} := by
  refine Set.Subset.antisymm (fun v ⟨hvΛ, hvH⟩ ↦ ?_) ?_
  · rw [SetLike.mem_coe, exampleLattice2D_def, Submodule.mem_span_pair] at hvΛ
    obtain ⟨a, b, rfl⟩ := hvΛ
    set u : Fin 2 → ℝ := ![1, 1]
    set w : Fin 2 → ℝ := ![Real.sqrt 2, -Real.sqrt 2]
    rw [mem_hyperbolicRegion_iff, Fin.prod_univ_two] at hvH
    have hprod : (a • u + b • w) 0 * (a • u + b • w) 1 = ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) := by
      have h0 : (a • u + b • w) 0 = (a : ℝ) * 1 + (b : ℝ) * Real.sqrt 2 := by
        simp [u, w, zsmul_eq_mul]
      have h1 : (a • u + b • w) 1 = (a : ℝ) * 1 + (b : ℝ) * (-Real.sqrt 2) := by
        simp [u, w, zsmul_eq_mul]
      rw [h0, h1]
      push_cast
      calc ((a : ℝ) * 1 + (b : ℝ) * Real.sqrt 2) * ((a : ℝ) * 1 + (b : ℝ) * -Real.sqrt 2)
          = (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
        _ = (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [hprod, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hvH
    have hb0 : b = 0 := by
      by_contra hb
      have hsq : ((a : ℚ) / (b : ℚ)) ^ 2 = 2 := by
        have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hb')]
        exact_mod_cast sub_eq_zero.mp hvH
      have h2 : IsSquare (2 : ℚ) := ⟨(a : ℚ) / (b : ℚ), by linear_combination -hsq⟩
      exact absurd h2 (by norm_num)
    have ha0 : a = 0 := by rw [hb0] at hvH; simpa using hvH
    simp [ha0, hb0]
  · rw [Set.singleton_subset_iff]
    exact ⟨Submodule.zero_mem _, zero_mem_hyperbolicRegion (by decide)⟩

/-- The covolume of `exampleLattice2D` is $2\sqrt{2}$. -/
theorem covolume_exampleLattice2D :
    ZLattice.covolume exampleLattice2D = 2 * Real.sqrt 2 := by
  have hfd : IsAddFundamentalDomain exampleLattice2D (ZSpan.fundamentalDomain basis2D) volume := by
    rw [exampleLattice2D_eq_span_basis2D]; exact ZSpan.isAddFundamentalDomain basis2D volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain exampleLattice2D volume hfd,
    ZSpan.volume_real_fundamentalDomain, coe_basis2D, det_basis2DVec, abs_mul,
    abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))]

/-- The algebraic integer $\alpha = 2\cos(2\pi/7)$ generating the maximal real subfield of
$\mathbb{Q}(\zeta_7)$ inside $\mathbb{R}$. -/
noncomputable def cosSevenGenerator : ℝ :=
  2 * Real.cos (2 * Real.pi / 7)

/-- Definitional unfolding of `Papers.arxiv_2607_27780.cosSevenGenerator`. -/
theorem cosSevenGenerator_def : cosSevenGenerator = 2 * Real.cos (2 * Real.pi / 7) := by rfl

/-- In $\mathbb{C}$, the generator $2\cos(2\pi/7)$ equals $\zeta_7 + \overline{\zeta_7}$ for the
primitive $7$-th root of unity $\zeta_7 = e^{2\pi i / 7}$. -/
theorem cosSevenGenerator_eq_zeta_add_conj :
    (cosSevenGenerator : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / 7) +
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 7)) := by
  have harg : (2 * Real.pi * Complex.I / 7 : ℂ) = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [cosSevenGenerator_def, harg, Complex.exp_mul_I, map_add, map_mul, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The real cubic subfield $K = \mathbb{Q}(2\cos(2\pi/7)) \subseteq \mathbb{R}$. -/
noncomputable def cubicSevenField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {cosSevenGenerator}

/-- Definitional unfolding of `Papers.arxiv_2607_27780.cubicSevenField`. -/
theorem cubicSevenField_def :
    cubicSevenField = IntermediateField.adjoin ℚ {cosSevenGenerator} := by rfl

/-- The explicit three-dimensional lattice
$$\Lambda_3 = (1,1,1)\mathbb{Z} + 2\bigl(\cos\tfrac{2\pi}{7}, \cos\tfrac{4\pi}{7},
\cos\tfrac{6\pi}{7}\bigr)\mathbb{Z} + 4\bigl(\cos^2\tfrac{2\pi}{7}, \cos^2\tfrac{4\pi}{7},
\cos^2\tfrac{6\pi}{7}\bigr)\mathbb{Z}.$$ -/
noncomputable def exampleLattice3D : Submodule ℤ (Fin 3 → ℝ) :=
  Submodule.span ℤ
    ({![1, 1, 1],
      (2 : ℝ) • ![Real.cos (2 * Real.pi / 7), Real.cos (4 * Real.pi / 7),
        Real.cos (6 * Real.pi / 7)],
      (4 : ℝ) • ![Real.cos (2 * Real.pi / 7) ^ 2, Real.cos (4 * Real.pi / 7) ^ 2,
        Real.cos (6 * Real.pi / 7) ^ 2]} : Set (Fin 3 → ℝ))

/-- Definitional unfolding of `Papers.arxiv_2607_27780.exampleLattice3D`. -/
theorem exampleLattice3D_def :
    exampleLattice3D = Submodule.span ℤ
      ({![1, 1, 1],
        (2 : ℝ) • ![Real.cos (2 * Real.pi / 7), Real.cos (4 * Real.pi / 7),
          Real.cos (6 * Real.pi / 7)],
        (4 : ℝ) • ![Real.cos (2 * Real.pi / 7) ^ 2, Real.cos (4 * Real.pi / 7) ^ 2,
          Real.cos (6 * Real.pi / 7) ^ 2]} : Set (Fin 3 → ℝ)) := by rfl

private lemma two_mul_cos_seven_sum_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    1 + 2 * Real.cos (2 * (k : ℝ) * Real.pi / 7) +
      2 * Real.cos (4 * (k : ℝ) * Real.pi / 7) +
      2 * Real.cos (6 * (k : ℝ) * Real.pi / 7) = 0 := by
  set x : ℝ := (k : ℝ) * Real.pi / 7
  have hx_pos : 0 < x := by have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); positivity
  have hx_lt_pi : x < Real.pi := by
    have hk_lt : (k : ℝ) < 7 := by exact_mod_cast (by omega : k < 7)
    dsimp [x]; nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi).ne'
  have htel : Real.sin x * (1 + 2 * Real.cos (2 * x) + 2 * Real.cos (4 * x) +
      2 * Real.cos (6 * x)) = Real.sin (7 * x) := by
    have h1 : Real.sin (3 * x) - Real.sin x = 2 * Real.cos (2 * x) * Real.sin x := by
      calc Real.sin (3 * x) - Real.sin x
          = Real.sin (2 * x + x) - Real.sin (2 * x - x) := by congr 2 <;> ring
        _ = 2 * Real.cos (2 * x) * Real.sin x := by rw [Real.sin_add, Real.sin_sub]; ring
    have h2 : Real.sin (5 * x) - Real.sin (3 * x) = 2 * Real.cos (4 * x) * Real.sin x := by
      calc Real.sin (5 * x) - Real.sin (3 * x)
          = Real.sin (4 * x + x) - Real.sin (4 * x - x) := by congr 2 <;> ring
        _ = 2 * Real.cos (4 * x) * Real.sin x := by rw [Real.sin_add, Real.sin_sub]; ring
    have h3 : Real.sin (7 * x) - Real.sin (5 * x) = 2 * Real.cos (6 * x) * Real.sin x := by
      calc Real.sin (7 * x) - Real.sin (5 * x)
          = Real.sin (6 * x + x) - Real.sin (6 * x - x) := by congr 2 <;> ring
        _ = 2 * Real.cos (6 * x) * Real.sin x := by rw [Real.sin_add, Real.sin_sub]; ring
    linear_combination -h1 - h2 - h3
  have hsin7 : Real.sin (7 * x) = 0 := by
    rw [show 7 * x = (k : ℝ) * Real.pi by dsimp [x]; ring]
    exact Real.sin_nat_mul_pi k
  have hmul : Real.sin x * (1 + 2 * Real.cos (2 * (k : ℝ) * Real.pi / 7) +
      2 * Real.cos (4 * (k : ℝ) * Real.pi / 7) +
      2 * Real.cos (6 * (k : ℝ) * Real.pi / 7)) = 0 := by
    rw [show 2 * (k : ℝ) * Real.pi / 7 = 2 * x by dsimp [x]; ring,
      show 4 * (k : ℝ) * Real.pi / 7 = 4 * x by dsimp [x]; ring,
      show 6 * (k : ℝ) * Real.pi / 7 = 6 * x by dsimp [x]; ring]
    exact htel.trans hsin7
  exact (mul_eq_zero.mp hmul).resolve_left hsin_ne

private lemma two_mul_cos_seven_cubic_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    (2 * Real.cos (2 * (k : ℝ) * Real.pi / 7)) ^ 3 +
      (2 * Real.cos (2 * (k : ℝ) * Real.pi / 7)) ^ 2 -
      2 * (2 * Real.cos (2 * (k : ℝ) * Real.pi / 7)) - 1 = 0 := by
  set φ : ℝ := 2 * (k : ℝ) * Real.pi / 7
  set c : ℝ := 2 * Real.cos φ
  have hsum := two_mul_cos_seven_sum_eq_zero hk1 hk3
  have hc2 : 2 * Real.cos (2 * φ) = c ^ 2 - 2 := by dsimp [c, φ]; rw [Real.cos_two_mul]; ring
  have hc3 : 2 * Real.cos (3 * φ) = c ^ 3 - 3 * c := by dsimp [c, φ]; rw [Real.cos_three_mul]; ring
  rw [show 4 * (k : ℝ) * Real.pi / 7 = 2 * φ by dsimp [φ]; ring,
    show 6 * (k : ℝ) * Real.pi / 7 = 3 * φ by dsimp [φ]; ring,
    show 2 * Real.cos (2 * (k : ℝ) * Real.pi / 7) = c from rfl, hc2, hc3] at hsum
  linear_combination hsum

private lemma cosSeven_second_eq :
    2 * Real.cos (4 * Real.pi / 7) = cosSevenGenerator ^ 2 - 2 := by
  rw [cosSevenGenerator_def, show 4 * Real.pi / 7 = 2 * (2 * Real.pi / 7) by ring,
    Real.cos_two_mul]
  ring

private lemma cosSeven_third_eq :
    2 * Real.cos (6 * Real.pi / 7) = 1 - cosSevenGenerator - cosSevenGenerator ^ 2 := by
  have hsum := two_mul_cos_seven_sum_eq_zero (k := 1) le_rfl (by decide)
  simp only [Nat.cast_one, mul_one, ← cosSevenGenerator_def, cosSeven_second_eq] at hsum
  linear_combination hsum

private lemma irreducible_cubicSevenPoly :
    Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) := by
  obtain ⟨ζ, m, hζ, -, -, -, -, hmin, -⟩ := ZMod.gaussianPeriod_cyclotomicField_seven_witness
  rw [← hmin]
  exact minpoly.irreducible ((ZMod.isIntegral_gaussianPeriod (by decide) hζ 3 m).tower_top)

private lemma discr_cubicSevenPoly_int :
    (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]).discr = 49 := by
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree!)]
  simp [coeff_one, coeff_X]

/-- The three values $2\cos(2\pi/7) > 2\cos(4\pi/7) > 2\cos(6\pi/7)$ are strictly ordered
distinct real roots of the irreducible polynomial $X^3 + X^2 - 2X - 1 \in \mathbb{Q}[X]$, whose
integral polynomial discriminant equals $49$. -/
theorem two_mul_cos_seven_roots_cubic :
    Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) ∧
    (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]).discr = 49 ∧
    2 * Real.cos (6 * Real.pi / 7) < 2 * Real.cos (4 * Real.pi / 7) ∧
    2 * Real.cos (4 * Real.pi / 7) < 2 * Real.cos (2 * Real.pi / 7) ∧
    Polynomial.aeval (2 * Real.cos (2 * Real.pi / 7))
      (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 ∧
    Polynomial.aeval (2 * Real.cos (4 * Real.pi / 7))
      (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 ∧
    Polynomial.aeval (2 * Real.cos (6 * Real.pi / 7))
      (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 := by
  have hpi := Real.pi_pos
  have hlt1 : 2 * Real.cos (6 * Real.pi / 7) < 2 * Real.cos (4 * Real.pi / 7) := by
    have hanti := Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (show 4 * Real.pi / 7 < 6 * Real.pi / 7 by linarith)
    linarith
  have hlt2 : 2 * Real.cos (4 * Real.pi / 7) < 2 * Real.cos (2 * Real.pi / 7) := by
    have hanti := Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (show 2 * Real.pi / 7 < 4 * Real.pi / 7 by linarith)
    linarith
  have hr1 := two_mul_cos_seven_cubic_eq_zero (k := 1) le_rfl (by decide)
  have hr2 := two_mul_cos_seven_cubic_eq_zero (k := 2) (by decide) (by decide)
  have hr3 := two_mul_cos_seven_cubic_eq_zero (k := 3) (by decide) le_rfl
  refine ⟨irreducible_cubicSevenPoly, discr_cubicSevenPoly_int, hlt1, hlt2, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, mul_one] at hr1
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using hr1
  · rw [show (2 : ℝ) * (2 : ℕ) * Real.pi / 7 = 4 * Real.pi / 7 by push_cast; ring] at hr2
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using hr2
  · rw [show (2 : ℝ) * (3 : ℕ) * Real.pi / 7 = 6 * Real.pi / 7 by push_cast; ring] at hr3
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using hr3

private lemma minpoly_cosSevenGenerator :
    minpoly ℚ cosSevenGenerator = X ^ 3 + X ^ 2 - 2 * X - 1 := by
  have hmonic : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).Monic :=
    (by ring : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = X ^ 3 + (X ^ 2 - 2 * X - 1)) ▸
      Polynomial.monic_X_pow_add (by compute_degree!)
  exact (minpoly.eq_of_irreducible_of_monic irreducible_cubicSevenPoly
    two_mul_cos_seven_roots_cubic.2.2.2.2.1 hmonic).symm

private lemma isIntegral_cosSevenGenerator : IsIntegral ℤ cosSevenGenerator := by
  refine ⟨X ^ 3 + X ^ 2 - 2 * X - 1, ?_, ?_⟩
  · exact (by ring : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]) = X ^ 3 + (X ^ 2 - 2 * X - 1)) ▸
      Polynomial.monic_X_pow_add (by compute_degree!)
  · have hr1 := two_mul_cos_seven_cubic_eq_zero (k := 1) le_rfl (by decide)
    simp only [Nat.cast_one, mul_one, ← cosSevenGenerator_def] at hr1
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using hr1

/-- The cubic field `cubicSevenField = ℚ(2 cos(2π/7))` has degree $3$ over $\mathbb{Q}$. -/
theorem finrank_cubicSevenField : Module.finrank ℚ cubicSevenField = 3 := by
  rw [cubicSevenField_def, IntermediateField.adjoin.finrank isIntegral_cosSevenGenerator.tower_top,
    minpoly_cosSevenGenerator]
  compute_degree!

/-- `cubicSevenField` is a number field. -/
instance instNumberFieldCubicSevenField : NumberField cubicSevenField where
  to_charZero := inferInstance
  to_finiteDimensional :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_cubicSevenField]; decide)

private noncomputable def cubicSevenGen : cubicSevenField :=
  ⟨cosSevenGenerator, cubicSevenField_def ▸ IntermediateField.mem_adjoin_simple_self ℚ _⟩

private lemma adjoin_gen_cubicSevenField_eq_top :
    Algebra.adjoin ℚ ({cubicSevenGen} : Set cubicSevenField) = ⊤ := by
  rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)]
  exact IntermediateField.lift_injective _ <| by
    simp only [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_singleton]
    exact cubicSevenField_def.symm

/-- `cubicSevenField` is totally real. -/
instance instIsTotallyRealCubicSevenField : NumberField.IsTotallyReal cubicSevenField where
  isReal w := by
    rw [isReal_iff, ComplexEmbedding.isReal_iff]
    let φ : cubicSevenField →+* ℂ := w.embedding
    let α : cubicSevenField := cubicSevenGen
    have hc1 := two_mul_cos_seven_cubic_eq_zero (k := 1) le_rfl (by decide)
    simp only [Nat.cast_one, mul_one, ← cosSevenGenerator_def] at hc1
    have hα : α ^ 3 + α ^ 2 - 2 * α - 1 = 0 := Subtype.ext <| by
      change cosSevenGenerator ^ 3 + cosSevenGenerator ^ 2 - 2 * cosSevenGenerator - 1 = 0
      exact hc1
    have hφ : φ α ^ 3 + φ α ^ 2 - 2 * φ α - 1 = 0 := by simpa [map_ofNat] using congrArg φ hα
    set r₁ : ℂ := (cosSevenGenerator : ℂ)
    set r₂ : ℂ := r₁ ^ 2 - 2
    set r₃ : ℂ := 1 - r₁ - r₁ ^ 2
    have hfac : (φ α - r₁) * (φ α - r₂) * (φ α - r₃) = 0 := by
      have hc1C : r₁ ^ 3 + r₁ ^ 2 - 2 * r₁ - 1 = 0 := by dsimp [r₁]; exact_mod_cast hc1
      dsimp [r₂, r₃]
      linear_combination hφ + (-φ α * r₁ + r₁ ^ 2 - 1) * hc1C
    have hreal_α : star (φ α) = φ α := by
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [sub_eq_zero.mp h1]; simp [r₁]
        · rw [sub_eq_zero.mp h2]; simp [r₂, r₁]
      · rw [sub_eq_zero.mp h3]; simp [r₃, r₁]
    have hext : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom := by
      refine AlgHom.ext_of_adjoin_eq_top adjoin_gen_cubicSevenField_eq_top ?_
      rintro _ rfl
      rw [RingHom.toRatAlgHom_apply, RingHom.toRatAlgHom_apply, ComplexEmbedding.conjugate_coe_eq]
      exact hreal_α
    ext x
    exact congr($hext x)

/-- The field discriminant of `cubicSevenField = ℚ(2 cos(2π/7))` is $49$. -/
theorem discr_cubicSevenField : NumberField.discr cubicSevenField = 49 := by
  let α : cubicSevenField := cubicSevenGen
  have hc1 := two_mul_cos_seven_cubic_eq_zero (k := 1) le_rfl (by decide)
  simp only [Nat.cast_one, mul_one, ← cosSevenGenerator_def] at hc1
  have hα : α ^ 3 + α ^ 2 - 2 * α - 1 = 0 := Subtype.ext <| by
    change cosSevenGenerator ^ 3 + cosSevenGenerator ^ 2 - 2 * cosSevenGenerator - 1 = 0
    exact hc1
  have hα_int : IsIntegral ℤ α := by
    refine ⟨X ^ 3 + X ^ 2 - 2 * X - 1, ?_, ?_⟩
    · exact (by ring : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]) = X ^ 3 + (X ^ 2 - 2 * X - 1)) ▸
        Polynomial.monic_X_pow_add (by compute_degree!)
    · simpa [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat] using hα
  let θ₀ : 𝓞 cubicSevenField := ⟨α, hα_int⟩
  let θ : TauCeti.NumberField.IntegralPrimitiveElement cubicSevenField :=
    ⟨θ₀, adjoin_gen_cubicSevenField_eq_top⟩
  have hmin_rat : minpoly ℚ (θ₀ : cubicSevenField) = X ^ 3 + X ^ 2 - 2 * X - 1 := by
    rw [← minpoly.algebraMap_eq cubicSevenField.val.injective]
    exact minpoly_cosSevenGenerator
  have hmin_int : minpoly ℤ θ₀ = X ^ 3 + X ^ 2 - 2 * X - 1 := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [← NumberField.RingOfIntegers.minpoly_rat_coe θ₀, hmin_rat]
    simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat]
  have hidx_eq := θ.discr_minpoly_eq_index_sq_mul_discr
  rw [show θ.1 = θ₀ from rfl, hmin_int, discr_cubicSevenPoly_int] at hidx_eq
  have hpos := discr_pos_of_isTotallyReal cubicSevenField
  have hgt2 := NumberField.abs_discr_gt_two (K := cubicSevenField)
    (by rw [finrank_cubicSevenField]; decide)
  rw [abs_of_pos hpos] at hgt2
  have hidx_pos : 0 < θ.index := θ.index_pos
  have hidx_le : θ.index ≤ 4 := by
    by_contra hlt
    have h5 : (5 : ℤ) ≤ (θ.index : ℤ) := by omega
    nlinarith [sq_nonneg ((θ.index : ℤ) - 5)]
  interval_cases hidx : θ.index <;> omega

private noncomputable def basis3DVec : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, 1],
    (2 : ℝ) • ![Real.cos (2 * Real.pi / 7), Real.cos (4 * Real.pi / 7),
      Real.cos (6 * Real.pi / 7)],
    (4 : ℝ) • ![Real.cos (2 * Real.pi / 7) ^ 2, Real.cos (4 * Real.pi / 7) ^ 2,
      Real.cos (6 * Real.pi / 7) ^ 2]]

private lemma det_basis3DVec : (Matrix.of basis3DVec).det = -7 := by
  have hc1 := two_mul_cos_seven_cubic_eq_zero (k := 1) le_rfl (by decide)
  simp only [Nat.cast_one, mul_one, ← cosSevenGenerator_def] at hc1
  set c₁ := cosSevenGenerator
  have hc₂ : 2 * Real.cos (4 * Real.pi / 7) = c₁ ^ 2 - 2 := cosSeven_second_eq
  have hc₃ : 2 * Real.cos (6 * Real.pi / 7) = 1 - c₁ - c₁ ^ 2 := cosSeven_third_eq
  have hsq1 : 4 * Real.cos (2 * Real.pi / 7) ^ 2 = c₁ ^ 2 := by
    dsimp [c₁]; rw [cosSevenGenerator_def]; ring
  have hsq2 : 4 * Real.cos (4 * Real.pi / 7) ^ 2 = (c₁ ^ 2 - 2) ^ 2 := by
    calc 4 * Real.cos (4 * Real.pi / 7) ^ 2 = (2 * Real.cos (4 * Real.pi / 7)) ^ 2 := by ring
      _ = (c₁ ^ 2 - 2) ^ 2 := by rw [hc₂]
  have hsq3 : 4 * Real.cos (6 * Real.pi / 7) ^ 2 = (1 - c₁ - c₁ ^ 2) ^ 2 := by
    calc 4 * Real.cos (6 * Real.pi / 7) ^ 2 = (2 * Real.cos (6 * Real.pi / 7)) ^ 2 := by ring
      _ = (1 - c₁ - c₁ ^ 2) ^ 2 := by rw [hc₃]
  rw [Matrix.det_fin_three]
  simp only [basis3DVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
  rw [show 2 * Real.cos (2 * Real.pi / 7) = c₁ from cosSevenGenerator_def.symm,
    hc₂, hc₃, hsq1, hsq2, hsq3]
  linear_combination ((2 * c₁ - 3) * (c₁ ^ 2 + 2 * c₁ - 1) - (c₁ + 4)) * hc1

private noncomputable def basis3D : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := by
  have hdet : (Pi.basisFun ℝ (Fin 3)).det basis3DVec = (Matrix.of basis3DVec).det := by
    rw [Pi.basisFun_det_apply]
  have hunit : IsUnit ((Pi.basisFun ℝ (Fin 3)).det basis3DVec) := by
    rw [hdet, det_basis3DVec, isUnit_iff_ne_zero]
    norm_num
  exact basisOfLinearIndependentOfCardEqFinrank
    ((Pi.basisFun ℝ (Fin 3)).is_basis_iff_det.mpr hunit).1
    (Module.finrank_fintype_fun_eq_card ℝ).symm

private lemma coe_basis3D : (basis3D : Fin 3 → Fin 3 → ℝ) = basis3DVec := by
  ext i j; simp [basis3D]

private lemma exampleLattice3D_eq_span_basis3D :
    exampleLattice3D = Submodule.span ℤ (Set.range basis3D) := by
  rw [exampleLattice3D_def, coe_basis3D]
  congr 1; ext x; constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [basis3DVec]

/-- `exampleLattice3D` carries the discrete topology in $\mathbb{R}^3$. -/
instance instDiscreteTopologyExampleLattice3D : DiscreteTopology exampleLattice3D := by
  rw [exampleLattice3D_eq_span_basis3D]; infer_instance

/-- `exampleLattice3D` is a full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^3$. -/
instance instIsZLatticeExampleLattice3D : IsZLattice ℝ exampleLattice3D where
  span_top := by rw [exampleLattice3D_eq_span_basis3D]; exact ZSpan.span_top basis3D

/-- The all-ones vector $(1, 1, 1)$ belongs to `exampleLattice3D`. -/
theorem one_mem_exampleLattice3D : ![1, 1, 1] ∈ exampleLattice3D :=
  Submodule.subset_span (Set.mem_insert _ _)

private lemma mem_exampleLattice3D_coords {v : Fin 3 → ℝ} (hv : v ∈ exampleLattice3D) :
    ∃ a b d : ℤ,
      v 0 = a + b * (2 * Real.cos (2 * Real.pi / 7)) +
        d * (2 * Real.cos (2 * Real.pi / 7)) ^ 2 ∧
      v 1 = a + b * (2 * Real.cos (4 * Real.pi / 7)) +
        d * (2 * Real.cos (4 * Real.pi / 7)) ^ 2 ∧
      v 2 = a + b * (2 * Real.cos (6 * Real.pi / 7)) +
        d * (2 * Real.cos (6 * Real.pi / 7)) ^ 2 := by
  rw [exampleLattice3D_def, Submodule.mem_span_insert] at hv
  obtain ⟨a, w, hw, rfl⟩ := hv
  rw [Submodule.mem_span_pair] at hw
  obtain ⟨b, d, rfl⟩ := hw
  set u₀ : Fin 3 → ℝ := ![1, 1, 1]
  set u₁ : Fin 3 → ℝ := (2 : ℝ) • ![Real.cos (2 * Real.pi / 7), Real.cos (4 * Real.pi / 7),
    Real.cos (6 * Real.pi / 7)]
  set u₂ : Fin 3 → ℝ := (4 : ℝ) • ![Real.cos (2 * Real.pi / 7) ^ 2, Real.cos (4 * Real.pi / 7) ^ 2,
    Real.cos (6 * Real.pi / 7) ^ 2]
  refine ⟨a, b, d, ?_, ?_, ?_⟩
  · change a • u₀ 0 + (b • u₁ 0 + d • u₂ 0) = _
    simp only [u₀, u₁, u₂, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Matrix.cons_val_zero]
    ring
  · change a • u₀ 1 + (b • u₁ 1 + d • u₂ 1) = _
    simp only [u₀, u₁, u₂, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  · change a • u₀ 2 + (b • u₁ 2 + d • u₂ 2) = _
    simp only [u₀, u₁, u₂, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Matrix.cons_val]
    ring

/-- `exampleLattice3D` intersects the three-dimensional hyperbolic region $H^3$ only at $0$. -/
theorem exampleLattice3D_inter_hyperbolicRegion_eq_zero :
    (exampleLattice3D : Set (Fin 3 → ℝ)) ∩ hyperbolicRegion 3 = {0} := by
  refine Set.Subset.antisymm (fun v ⟨hvΛ, hvH⟩ ↦ ?_) ?_
  · obtain ⟨a, b, d, hv0, hv1, hv2⟩ := mem_exampleLattice3D_coords hvΛ
    set c₁ := 2 * Real.cos (2 * Real.pi / 7)
    set c₂ := 2 * Real.cos (4 * Real.pi / 7)
    set c₃ := 2 * Real.cos (6 * Real.pi / 7)
    have hc1_eq : c₁ ^ 3 + c₁ ^ 2 - 2 * c₁ - 1 = 0 := by
      simpa [c₁] using two_mul_cos_seven_cubic_eq_zero (k := 1) le_rfl (by decide)
    have hc2_def : c₂ = c₁ ^ 2 - 2 := by
      simpa [c₁, c₂, cosSevenGenerator_def] using cosSeven_second_eq
    have hc3_def : c₃ = 1 - c₁ - c₁ ^ 2 := by
      simpa [c₁, c₃, cosSevenGenerator_def] using cosSeven_third_eq
    have hs1 : c₁ + c₂ + c₃ = -1 := by rw [hc2_def, hc3_def]; ring
    have hs2 : c₁ * c₂ + c₁ * c₃ + c₂ * c₃ = -2 := by
      rw [hc2_def, hc3_def]; linear_combination -c₁ * hc1_eq
    have hs3 : c₁ * c₂ * c₃ = 1 := by
      rw [hc2_def, hc3_def]; linear_combination (-c₁ ^ 2 + 1) * hc1_eq
    have hsym : ((a : ℝ) + b * c₁ + d * c₁ ^ 2) * ((a : ℝ) + b * c₂ + d * c₂ ^ 2) *
        ((a : ℝ) + b * c₃ + d * c₃ ^ 2) =
        (a : ℝ) ^ 3 + (a : ℝ) ^ 2 * b * (c₁ + c₂ + c₃) +
          (a : ℝ) ^ 2 * d * ((c₁ + c₂ + c₃) ^ 2 - 2 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)) +
          (a : ℝ) * b ^ 2 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) +
          (a : ℝ) * b * d * ((c₁ + c₂ + c₃) * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) - 3 * (c₁ * c₂ * c₃)) +
          (a : ℝ) * d ^ 2 * ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃) ^ 2 -
            2 * (c₁ + c₂ + c₃) * (c₁ * c₂ * c₃)) +
          (b : ℝ) ^ 3 * (c₁ * c₂ * c₃) + (b : ℝ) ^ 2 * d * ((c₁ * c₂ * c₃) * (c₁ + c₂ + c₃)) +
          (b : ℝ) * d ^ 2 * ((c₁ * c₂ * c₃) * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃)) +
          (d : ℝ) ^ 3 * (c₁ * c₂ * c₃) ^ 2 := by ring
    set N : ℤ := a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * d - 2 * a * b ^ 2 - a * b * d +
      6 * a * d ^ 2 + b ^ 3 - b ^ 2 * d - 2 * b * d ^ 2 + d ^ 3
    have hprod_int : v 0 * v 1 * v 2 = (N : ℝ) := by
      rw [hv0, hv1, hv2, hsym, hs1, hs2, hs3]; dsimp [N]; push_cast; ring
    rw [mem_hyperbolicRegion_iff, Fin.prod_univ_three, hprod_int, ← Int.cast_abs, ← Int.cast_one,
      Int.cast_lt, Int.abs_lt_one_iff] at hvH
    have hprod_zero : v 0 * v 1 * v 2 = 0 := by rw [hprod_int, hvH, Int.cast_zero]
    let Q : ℚ[X] := C (a : ℚ) + C (b : ℚ) * X + C (d : ℚ) * X ^ 2
    have hroot : ∃ r : ℝ, Polynomial.aeval r (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 ∧
        Polynomial.aeval r Q = 0 := by
      have hroots := two_mul_cos_seven_roots_cubic
      rcases mul_eq_zero.mp hprod_zero with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact ⟨c₁, hroots.2.2.2.2.1, by simpa [Q, map_add, map_mul, map_pow, hv0] using h0⟩
        · exact ⟨c₂, hroots.2.2.2.2.2.1, by simpa [Q, map_add, map_mul, map_pow, hv1] using h1⟩
      · exact ⟨c₃, hroots.2.2.2.2.2.2, by simpa [Q, map_add, map_mul, map_pow, hv2] using h2⟩
    obtain ⟨r, hr_cub, hr_Q⟩ := hroot
    have hmonic : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).Monic :=
      (by ring : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = X ^ 3 + (X ^ 2 - 2 * X - 1)) ▸
        Polynomial.monic_X_pow_add (by compute_degree!)
    have hmin_r : minpoly ℚ r = X ^ 3 + X ^ 2 - 2 * X - 1 :=
      (minpoly.eq_of_irreducible_of_monic irreducible_cubicSevenPoly hr_cub hmonic).symm
    have hdvd : X ^ 3 + X ^ 2 - 2 * X - 1 ∣ Q := hmin_r ▸ minpoly.dvd ℚ r hr_Q
    have hQ0 : Q = 0 := by
      by_contra hQ
      have hle := Polynomial.natDegree_le_of_dvd hdvd hQ
      have hdeg3 : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).natDegree = 3 := by compute_degree!
      have hdegQ : Q.natDegree ≤ 2 := by dsimp [Q]; compute_degree!
      omega
    have hev0 : (a : ℚ) = 0 := by simpa [Q] using congrArg (Polynomial.eval (0 : ℚ)) hQ0
    have hev1 : (a : ℚ) + b + d = 0 := by simpa [Q] using congrArg (Polynomial.eval (1 : ℚ)) hQ0
    have hev2 : (a : ℚ) - b + d = 0 := by
      have h := congrArg (Polynomial.eval (-1 : ℚ)) hQ0
      simp only [Q, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero] at h
      linear_combination h
    have hbQ : (b : ℚ) = 0 := by linear_combination (hev1 - hev2) / 2
    have hdQ : (d : ℚ) = 0 := by linear_combination -hev0 + (hev1 + hev2) / 2
    have ha0 : a = 0 := Int.cast_eq_zero.mp hev0
    have hb0 : b = 0 := Int.cast_eq_zero.mp hbQ
    have hd0 : d = 0 := Int.cast_eq_zero.mp hdQ
    ext i; fin_cases i <;> simp [hv0, hv1, hv2, ha0, hb0, hd0]
  · rw [Set.singleton_subset_iff]
    exact ⟨Submodule.zero_mem _, zero_mem_hyperbolicRegion (by decide)⟩

/-- The covolume of `exampleLattice3D` is $7$. -/
theorem covolume_exampleLattice3D :
    ZLattice.covolume exampleLattice3D = 7 := by
  have hfd : IsAddFundamentalDomain exampleLattice3D (ZSpan.fundamentalDomain basis3D) volume := by
    rw [exampleLattice3D_eq_span_basis3D]; exact ZSpan.isAddFundamentalDomain basis3D volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain exampleLattice3D volume hfd,
    ZSpan.volume_real_fundamentalDomain, coe_basis3D, det_basis3DVec]
  norm_num

/-- Every vector in `exampleLattice3D` has all three coordinates in the fixed cubic field
`cubicSevenField = ℚ(2 cos(2π/7))`. -/
theorem coord_mem_cubicSevenField_of_mem_exampleLattice3D {v : Fin 3 → ℝ}
    (hv : v ∈ exampleLattice3D) (i : Fin 3) : v i ∈ (cubicSevenField : Set ℝ) := by
  obtain ⟨a, b, d, hv0, hv1, hv2⟩ := mem_exampleLattice3D_coords hv
  have hc1_mem : cosSevenGenerator ∈ cubicSevenField :=
    cubicSevenField_def ▸ IntermediateField.mem_adjoin_simple_self ℚ cosSevenGenerator
  have hc2_mem : 2 * Real.cos (4 * Real.pi / 7) ∈ cubicSevenField := by
    rw [cosSeven_second_eq]; exact sub_mem (pow_mem hc1_mem 2) (ofNat_mem cubicSevenField 2)
  have hc3_mem : 2 * Real.cos (6 * Real.pi / 7) ∈ cubicSevenField := by
    rw [cosSeven_third_eq]
    exact sub_mem (sub_mem (one_mem cubicSevenField) hc1_mem) (pow_mem hc1_mem 2)
  fin_cases i
  · rw [Fin.zero_eta, hv0, ← cosSevenGenerator_def]
    exact add_mem (add_mem (intCast_mem cubicSevenField a)
      (mul_mem (intCast_mem cubicSevenField b) hc1_mem))
      (mul_mem (intCast_mem cubicSevenField d) (pow_mem hc1_mem 2))
  · rw [Fin.mk_one, hv1]
    exact add_mem (add_mem (intCast_mem cubicSevenField a)
      (mul_mem (intCast_mem cubicSevenField b) hc2_mem))
      (mul_mem (intCast_mem cubicSevenField d) (pow_mem hc2_mem 2))
  · change v 2 ∈ (cubicSevenField : Set ℝ)
    rw [hv2]
    exact add_mem (add_mem (intCast_mem cubicSevenField a)
      (mul_mem (intCast_mem cubicSevenField b) hc3_mem))
      (mul_mem (intCast_mem cubicSevenField d) (pow_mem hc3_mem 2))

end ConcreteExamples

/-! ### 5. Minimal totally real discriminant and the Gowers lattice constant $c_d$ -/

section MinimalDiscriminant

/-- The set of absolute discriminants $|\Delta_E| = \Delta_E \in \mathbb{N}$ of all totally real
number fields $E \subseteq \overline{\mathbb{Q}}$ of degree $d$ over $\mathbb{Q}$. -/
def TotallyRealDiscrSet (d : ℕ) : Set ℕ :=
  {Δ : ℕ | ∃ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField E)
    (_ : NumberField.IsTotallyReal E), Module.finrank ℚ E = d ∧ (NumberField.discr E).natAbs = Δ}

/-- Definitional unfolding of `Papers.arxiv_2607_27780.TotallyRealDiscrSet`. -/
theorem totallyRealDiscrSet_def (d : ℕ) :
    TotallyRealDiscrSet d =
      {Δ : ℕ | ∃ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField E)
        (_ : NumberField.IsTotallyReal E),
        Module.finrank ℚ E = d ∧ (NumberField.discr E).natAbs = Δ} := by rfl

@[simp, grind =]
theorem mem_totallyRealDiscrSet_iff {d Δ : ℕ} :
    Δ ∈ TotallyRealDiscrSet d ↔
      ∃ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField E)
        (_ : NumberField.IsTotallyReal E),
        Module.finrank ℚ E = d ∧ (NumberField.discr E).natAbs = Δ := Iff.rfl

/-- Every totally real number field $K$ of degree $d$ contributes $|\Delta_K|$ to
`TotallyRealDiscrSet d`. -/
theorem natAbs_discr_mem_totallyRealDiscrSet (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {d : ℕ} (hd : Module.finrank ℚ K = d) :
    (NumberField.discr K).natAbs ∈ TotallyRealDiscrSet d := by
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  let j : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := j.fieldRange
  let e : K ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField j
  have hNF : NumberField E :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.equiv e.toLinearEquiv }
  have hTR : NumberField.IsTotallyReal E := NumberField.IsTotallyReal.ofRingEquiv e.toRingEquiv
  exact ⟨E, hNF, hTR, (LinearEquiv.finrank_eq e.toLinearEquiv.symm).trans hd,
    congrArg Int.natAbs (NumberField.discr_eq_discr_of_algEquiv K e).symm⟩

/-- For every positive degree $d > 0$, `TotallyRealDiscrSet d` is nonempty. -/
theorem totallyRealDiscrSet_nonempty {d : ℕ} (hd : 0 < d) :
    (TotallyRealDiscrSet d).Nonempty := by
  obtain ⟨p, _, ζ, g, -, -, -, -, _, hTR, hdeg⟩ := exists_totallyReal_galois_intermediateField hd
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let E := ZMod.gaussianPeriodField ζ p d g
  exact ⟨(NumberField.discr E).natAbs, natAbs_discr_mem_totallyRealDiscrSet E hdeg⟩

/-- The minimal discriminant $\min\{\Delta_K : K \text{ totally real of degree } d\}$ among all
totally real number fields of degree $d$. -/
noncomputable def minTotallyRealDiscr (d : ℕ) : ℕ :=
  sInf (TotallyRealDiscrSet d)

/-- Definitional unfolding of `Papers.arxiv_2607_27780.minTotallyRealDiscr`. -/
theorem minTotallyRealDiscr_def (d : ℕ) :
    minTotallyRealDiscr d = sInf (TotallyRealDiscrSet d) := by rfl

/-- The Gowers lattice constant
$$c_d = \bigl(\min\{\Delta_K : K \text{ totally real number field of degree } d\}\bigr)^{-1/2}.$$ -/
noncomputable def gowersLatticeConstant (d : ℕ) : ℝ :=
  (minTotallyRealDiscr d : ℝ) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2607_27780.gowersLatticeConstant`. -/
theorem gowersLatticeConstant_def (d : ℕ) :
    gowersLatticeConstant d = (minTotallyRealDiscr d : ℝ) ^ (-(1 / 2 : ℝ)) := by rfl

/-- For $d > 0$, `minTotallyRealDiscr d` belongs to `TotallyRealDiscrSet d`. -/
theorem minTotallyRealDiscr_mem {d : ℕ} (hd : 0 < d) :
    minTotallyRealDiscr d ∈ TotallyRealDiscrSet d :=
  Nat.sInf_mem (totallyRealDiscrSet_nonempty hd)

/-- For $d > 0$, the minimal totally real discriminant `minTotallyRealDiscr d` is positive. -/
theorem minTotallyRealDiscr_pos {d : ℕ} (hd : 0 < d) :
    0 < minTotallyRealDiscr d := by
  obtain ⟨E, _, _, -, hdiscr⟩ := minTotallyRealDiscr_mem hd
  rw [← hdiscr]
  exact Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)

/-- For $d > 0$, the Gowers lattice constant $c_d$ is strictly positive. -/
theorem gowersLatticeConstant_pos {d : ℕ} (hd : 0 < d) :
    0 < gowersLatticeConstant d := by
  rw [gowersLatticeConstant_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (minTotallyRealDiscr_pos hd)) _

/-- Square-root form of the Gowers lattice constant:
$c_d = 1 / \sqrt{\mathrm{minTotallyRealDiscr}(d)}$. -/
theorem gowersLatticeConstant_eq_one_div_sqrt (d : ℕ) :
    gowersLatticeConstant d = 1 / Real.sqrt (minTotallyRealDiscr d : ℝ) := by
  rw [gowersLatticeConstant_def, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, one_div]

/-- `minTotallyRealDiscr d` is a lower bound for the discriminant of every totally real number
field $K$ of degree $d$. -/
theorem minTotallyRealDiscr_le_discr (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {d : ℕ} (hd : Module.finrank ℚ K = d) :
    (minTotallyRealDiscr d : ℤ) ≤ NumberField.discr K := by
  have hle : minTotallyRealDiscr d ≤ (NumberField.discr K).natAbs :=
    Nat.sInf_le (natAbs_discr_mem_totallyRealDiscrSet K hd)
  have hcast : ((NumberField.discr K).natAbs : ℤ) = NumberField.discr K :=
    Int.natAbs_of_nonneg (discr_pos_of_isTotallyReal K).le
  exact hcast ▸ Int.ofNat_le.mpr hle

/-- The inverse covolume of the Minkowski lattice of any degree-$d$ totally real number field is
at most `gowersLatticeConstant d`. -/
theorem inv_covolume_minkowskiLattice_le_gowersLatticeConstant (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {d : ℕ} (hd : Module.finrank ℚ K = d) :
    (ZLattice.covolume (minkowskiLattice K hd))⁻¹ ≤ gowersLatticeConstant d := by
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  rw [covolume_minkowskiLattice K hd, gowersLatticeConstant_eq_one_div_sqrt, one_div]
  refine inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (minTotallyRealDiscr_pos hd_pos))) ?_
  exact Real.sqrt_le_sqrt (by exact_mod_cast minTotallyRealDiscr_le_discr K hd)

/-- For every $d > 0$, there exists a full-rank $\mathbb{Z}$-lattice
$\Lambda \subseteq \mathbb{R}^d$ containing $(1, \dots, 1)$ with $\Lambda \cap H^d = \{0\}$ whose
inverse covolume equals `gowersLatticeConstant d`. -/
theorem exists_lattice_achieving_gowersLatticeConstant {d : ℕ} (hd : 0 < d) :
    ∃ (Λ : Submodule ℤ (Fin d → ℝ)) (_ : DiscreteTopology Λ),
      IsZLattice ℝ Λ ∧
      (Λ : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0} ∧
      (fun _ : Fin d ↦ (1 : ℝ)) ∈ Λ ∧
      ZLattice.covolume Λ = Real.sqrt (minTotallyRealDiscr d : ℝ) ∧
      (ZLattice.covolume Λ)⁻¹ = gowersLatticeConstant d := by
  obtain ⟨E, _, _, hdeg, hdiscr⟩ := minTotallyRealDiscr_mem hd
  have hcast : ((NumberField.discr E).natAbs : ℤ) = NumberField.discr E :=
    Int.natAbs_of_nonneg (discr_pos_of_isTotallyReal E).le
  have hdiscr_real : (NumberField.discr E : ℝ) = (minTotallyRealDiscr d : ℝ) := by
    calc (NumberField.discr E : ℝ)
        = (((NumberField.discr E).natAbs : ℤ) : ℝ) := by rw [hcast]
      _ = (minTotallyRealDiscr d : ℝ) := by rw [hdiscr, Int.cast_natCast]
  have hcov : ZLattice.covolume (minkowskiLattice E hdeg) =
      Real.sqrt (minTotallyRealDiscr d : ℝ) := by
    rw [covolume_minkowskiLattice E hdeg, hdiscr_real]
  exact ⟨minkowskiLattice E hdeg, inferInstance, inferInstance,
    minkowskiLattice_inter_hyperbolicRegion_eq_zero E hdeg,
    one_mem_minkowskiLattice E hdeg, hcov, by
      rw [hcov, gowersLatticeConstant_eq_one_div_sqrt, one_div]⟩

/-- In degree $d = 1$, the minimal totally real discriminant is $1$ (attained by $\mathbb{Q}$). -/
@[simp]
theorem minTotallyRealDiscr_one : minTotallyRealDiscr 1 = 1 := by
  apply le_antisymm
  · have hmem := natAbs_discr_mem_totallyRealDiscrSet ℚ (Module.finrank_self ℚ)
    rw [Rat.numberField_discr] at hmem
    exact Nat.sInf_le hmem
  · exact minTotallyRealDiscr_pos (by decide)

/-- In degree $d = 1$, the Gowers lattice constant is $c_1 = 1$. -/
@[simp]
theorem gowersLatticeConstant_one : gowersLatticeConstant 1 = 1 := by
  rw [gowersLatticeConstant_eq_one_div_sqrt, minTotallyRealDiscr_one, Nat.cast_one,
    Real.sqrt_one, div_one]

/-- Every totally real quadratic number field $K$ has discriminant at least $5$. -/
theorem five_le_discr_of_isTotallyReal_of_finrank_eq_two (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hK : Module.finrank ℚ K = 2) :
    5 ≤ NumberField.discr K := by
  obtain ⟨θ, m, hmin, hgen, hsq⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hm_nonneg : 0 ≤ m := by
    by_contra hm_neg
    push Not at hm_neg
    have htc : NumberField.IsTotallyComplex K :=
      NumberField.isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin hm_neg
    have hnr0 : nrRealPlaces K = 0 := htc.nrRealPlaces_eq_zero
    have hnr2 : nrRealPlaces K = 2 := (NumberField.IsTotallyReal.finrank K).symm.trans hK
    omega
  have hm_ne0 : m ≠ 0 := hsq.ne_zero
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    exact NumberField.not_isSquare_radicand hmin ⟨1, by ring⟩
  have hm_ge2 : 2 ≤ m := by omega
  by_cases hmod : m % 4 = 1
  · have hm_ge5 : 5 ≤ m := by omega
    rw [NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsq hmod]
    exact hm_ge5
  · rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsq hmod]
    omega

/-- **Minimal totally real quadratic discriminant**: `minTotallyRealDiscr 2 = 5`, attained by
$\mathbb{Q}(\sqrt{5})$. -/
theorem minTotallyRealDiscr_two : minTotallyRealDiscr 2 = 5 := by
  apply le_antisymm
  · have : Fact (¬ IsSquare (5 : ℤ)) :=
      ⟨by rw [← Rat.isSquare_intCast_iff, Int.cast_ofNat]; norm_num⟩
    have hsf5 : Squarefree (5 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_five.squarefree
    let F := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
    have hfin : Module.finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two (5 : ℚ) 0
    have htr : NumberField.IsTotallyReal F :=
      NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg
        (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 5))
        (QuadraticAlgebra.adjoin_integralSqrt_omega (d := 5)) (by omega)
    have hdiscr : NumberField.discr F = 5 :=
      QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := 5) hsf5 rfl
    have hmem := natAbs_discr_mem_totallyRealDiscrSet F hfin
    rw [hdiscr] at hmem
    exact Nat.sInf_le hmem
  · obtain ⟨E, _, _, hdeg, hdiscr⟩ := minTotallyRealDiscr_mem (d := 2) (by decide)
    have h5 := five_le_discr_of_isTotallyReal_of_finrank_eq_two E hdeg
    omega

/-- **Two-dimensional Gowers lattice constant**: $c_2 = 1 / \sqrt{5}$. -/
theorem gowersLatticeConstant_two : gowersLatticeConstant 2 = 1 / Real.sqrt 5 := by
  rw [gowersLatticeConstant_eq_one_div_sqrt, minTotallyRealDiscr_two, Nat.cast_ofNat]

/-- Upper bound `minTotallyRealDiscr 3 ≤ 49` witnessed by $\mathbb{Q}(2\cos(2\pi/7))$. -/
theorem minTotallyRealDiscr_three_le : minTotallyRealDiscr 3 ≤ 49 := by
  have hmem := natAbs_discr_mem_totallyRealDiscrSet cubicSevenField finrank_cubicSevenField
  rw [discr_cubicSevenField] at hmem
  exact Nat.sInf_le hmem

/-- Lower bound $c_3 \ge 1 / 7$ on the three-dimensional Gowers lattice constant. -/
theorem one_div_seven_le_gowersLatticeConstant_three :
    1 / 7 ≤ gowersLatticeConstant 3 := by
  rw [gowersLatticeConstant_eq_one_div_sqrt]
  have hpos : (0 : ℝ) < Real.sqrt (minTotallyRealDiscr 3 : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (minTotallyRealDiscr_pos (by decide)))
  have hle : Real.sqrt (minTotallyRealDiscr 3 : ℝ) ≤ 7 := by
    rw [show (7 : ℝ) = Real.sqrt 49 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast minTotallyRealDiscr_three_le)
  exact one_div_le_one_div_of_le hpos hle

end MinimalDiscriminant

end Papers.arxiv_2607_27780
