module

public import Papers.arxiv_2607_27780.LittlewoodGowers
public import Papers.arxiv_2607_27780.MinkowskiHyperbola
public import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly

/-!
# Rescaled Lattice Cube Sets, Gowers' Question, and Minimal Cubic Discriminants

This module formalizes the rescaled lattice-cube construction, asymptotic admissibility, the
unconditional affirmative resolution of Gowers' question in every positive dimension, Remark 4,
and the minimal totally real cubic discriminant $\Delta_K \ge 49$ (hence $c_3 = 1 / 7$) from
Section 2 of Frederik Broucke, Máté Matolcsi, and Szilárd Gy. Révész, *On a question of Gowers
related to Littlewood's conjecture* (`arXiv:2607.27780v2`, `hyperbola_version25-9.tex`, L157--180):

1. **Rescaled lattice cube sets $Y_R$**: `latticeCubeSet`, unit-cube containment, exact
   cardinality, asymptotic density $\#Y_R / R \to \mathrm{covol}(\Lambda)^{-1}$, repaired pairwise
   separation $\mathrm{hyperbolicDist}(x, y) \ge 1 / R$, and counterexamples to $> 1 / R$.
2. **Affirmative resolution of Gowers' question**: asymptotic admissibility of $0 < c < c_d$,
   unconditional `GowersQuestion d` for $d > 0$ (`GowersQuestion 3`), and cubic-field coordinates.
3. **Minimal totally real cubic discriminant**: unconditional proof that $49 \le \Delta_K$ for
   every totally real cubic field $K$, yielding `minTotallyRealDiscr 3 = 49` and $c_3 = 1 / 7$.

## Main declarations

- `Papers.arxiv_2607_27780.latticeCubeSet`,
  `Papers.arxiv_2607_27780.latticeCubeSet_subset_unitCube`,
  `Papers.arxiv_2607_27780.card_latticeCubeSet_eq`,
  `Papers.arxiv_2607_27780.tendsto_card_latticeCubeSet_div`,
  `Papers.arxiv_2607_27780.card_latticeCubeSet_isEquivalent`,
  `Papers.arxiv_2607_27780.latticeCubeSet_pairwise_hyperbolicDist_ge`,
  `Papers.arxiv_2607_27780.exists_mem_latticeCubeSet_hyperbolicDist_eq_one_div`,
  `Papers.arxiv_2607_27780.exists_mem_latticeCubeSet_minkowskiLattice_hyperbolicDist_eq_one_div`,
  `Papers.arxiv_2607_27780.exists_mem_latticeCubeSet_exampleLattice2D_not_gt_one_div`,
  `Papers.arxiv_2607_27780.exists_mem_latticeCubeSet_exampleLattice3D_not_gt_one_div`.
- `Papers.arxiv_2607_27780.isAsymptoticallyGowersAdmissible_of_lt_inv_covolume`,
  `Papers.arxiv_2607_27780.gowersQuestion_of_fullRank_lattice_inter_hyperbolicRegion_eq_zero`,
  `Papers.arxiv_2607_27780.isAsymptoticallyGowersAdmissible_of_lt_gowersLatticeConstant`,
  `Papers.arxiv_2607_27780.gowersQuestion_of_pos`,
  `Papers.arxiv_2607_27780.gowersQuestion_three`,
  `Papers.arxiv_2607_27780.exists_minkowskiEmbedding_eq_scaled_of_mem_latticeCubeSet`,
  `Papers.arxiv_2607_27780.latticeCubeSet_exampleLattice3D_scaled_coord_mem_cubicSevenField`.
- `Papers.arxiv_2607_27780.fortyNine_le_discr_of_isTotallyReal_of_finrank_eq_three`,
  `Papers.arxiv_2607_27780.minTotallyRealDiscr_three`,
  `Papers.arxiv_2607_27780.gowersLatticeConstant_three`,
  `Papers.arxiv_2607_27780.isAsymptoticallyGowersAdmissible_two_of_lt_one_div_sqrt_five`,
  `Papers.arxiv_2607_27780.isAsymptoticallyGowersAdmissible_three_of_lt_one_div_seven`.

## Source correspondence

- `hyperbola_version25-9.tex` (Section 2, lines 157--168):
  `latticeCubeSet`, `tendsto_card_latticeCubeSet_div`, `card_latticeCubeSet_isEquivalent`,
  `latticeCubeSet_pairwise_hyperbolicDist_ge`,
  `exists_mem_latticeCubeSet_minkowskiLattice_hyperbolicDist_eq_one_div`,
  `exists_mem_latticeCubeSet_exampleLattice3D_not_gt_one_div`.
- `hyperbola_version25-9.tex` (`\label{cd}`, lines 157, 169--175):
  `isAsymptoticallyGowersAdmissible_of_lt_inv_covolume`,
  `isAsymptoticallyGowersAdmissible_of_lt_gowersLatticeConstant`, `gowersQuestion_of_pos`,
  `gowersQuestion_three`, `fortyNine_le_discr_of_isTotallyReal_of_finrank_eq_three`,
  `minTotallyRealDiscr_three`, `gowersLatticeConstant_three`,
  `isAsymptoticallyGowersAdmissible_two_of_lt_one_div_sqrt_five`,
  `isAsymptoticallyGowersAdmissible_three_of_lt_one_div_seven`.
- `hyperbola_version25-9.tex` (Section 2, Remark 4, lines 177--179):
  `exists_minkowskiEmbedding_eq_scaled_of_mem_latticeCubeSet`,
  `latticeCubeSet_exampleLattice3D_scaled_coord_mem_cubicSevenField`.

## Formalization Notes

In Section 2 (`hyperbola_version25-9.tex`, line 167, `arXiv:2607.27780v2`), for distinct points
$\lambda / R^{1/d}$ and $\lambda' / R^{1/d}$ of $Y_R$ the display writes strict inequality
$\lvert \prod_{i=1}^d (\lambda_i - \lambda'_i) / R^{1/d} \rvert > 1 / R$. Since
$\Lambda \cap H^d = \{0\}$ excludes $|\prod_i x_i| < 1$ rather than $|\prod_i x_i| \le 1$, any
nonzero lattice difference on $|\prod_i (\lambda_i - \lambda'_i)| = 1$ gives equality $1 / R$:
every Minkowski lattice $\Lambda_K$ (and both $\Lambda_2, \Lambda_3$) contains $(1, \dots, 1)$, so
for all $R \ge 1$ the points $0$ and $(R^{-1/d}, \dots, R^{-1/d})$ in $Y_R$ have hyperbolic
distance $1 / R$. Replacing $>$ by $\ge 1 / R$ (`latticeCubeSet_pairwise_hyperbolicDist_ge`)
suffices unchanged for Problem 1.
-/

public section

namespace Papers.arxiv_2607_27780

open scoped Finset NumberField Polynomial Topology
open Asymptotics Bornology Filter MeasureTheory NumberField NumberField.InfinitePlace Polynomial

/-! ### 1. Rescaled lattice cube sets $Y_R$, asymptotics, and hyperbolic separation -/

section LatticeCubeSet

/-- The rescaled lattice cube point set
$Y_R = \{R^{-1/d} v : v \in \Lambda \cap [0, R^{1/d}]^d\} \subseteq [0, 1]^d$ for $d > 0$ and
$R > 0$ (and $\emptyset$ otherwise). -/
noncomputable def latticeCubeSet {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    (R : ℝ) : Finset (Fin d → ℝ) :=
  if 0 < d ∧ 0 < R then
    (((Λ.toAddSubgroup.finite_inter
      (Metric.isBounded_Icc (0 : Fin d → ℝ) (fun _ ↦ R ^ (1 / (d : ℝ))))).subset
        fun _ hx ↦ Set.mem_inter (Set.mem_of_mem_inter_right hx)
          (Set.mem_of_mem_inter_left hx)).image fun v ↦ (R ^ (1 / (d : ℝ)))⁻¹ • v).toFinset
  else ∅

/-- Definitional unfolding of `Papers.arxiv_2607_27780.latticeCubeSet`. -/
theorem latticeCubeSet_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    (R : ℝ) :
    latticeCubeSet Λ R =
      if 0 < d ∧ 0 < R then
        (((Λ.toAddSubgroup.finite_inter
          (Metric.isBounded_Icc (0 : Fin d → ℝ) (fun _ ↦ R ^ (1 / (d : ℝ))))).subset
            fun _ hx ↦ Set.mem_inter (Set.mem_of_mem_inter_right hx)
              (Set.mem_of_mem_inter_left hx)).image fun v ↦ (R ^ (1 / (d : ℝ)))⁻¹ • v).toFinset
      else ∅ := by rfl

/-- When $d = 0$ or $R \le 0$, `latticeCubeSet Λ R` is empty. -/
theorem latticeCubeSet_of_not_pos {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    {R : ℝ} (h : ¬(0 < d ∧ 0 < R)) :
    latticeCubeSet Λ R = ∅ := by
  rw [latticeCubeSet_def, ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]

/-- In dimension $d = 0$, `latticeCubeSet Λ R` is empty. -/
@[simp]
theorem latticeCubeSet_zero_dim (Λ : Submodule ℤ (Fin 0 → ℝ)) [DiscreteTopology Λ] (R : ℝ) :
    latticeCubeSet Λ R = ∅ :=
  latticeCubeSet_of_not_pos Λ (by simp)

/-- For $R \le 0$, `latticeCubeSet Λ R` is empty. -/
theorem latticeCubeSet_of_nonpos {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    {R : ℝ} (hR : R ≤ 0) :
    latticeCubeSet Λ R = ∅ :=
  latticeCubeSet_of_not_pos Λ fun ⟨_, hpos⟩ ↦ hR.not_gt hpos

/-- At $R = 0$, `latticeCubeSet Λ 0` is empty. -/
@[simp]
theorem latticeCubeSet_zero_right {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] :
    latticeCubeSet Λ 0 = ∅ :=
  latticeCubeSet_of_nonpos Λ le_rfl

/-- Membership characterization for `latticeCubeSet Λ R` when $d > 0$ and $R > 0$. -/
@[simp, grind =]
theorem mem_latticeCubeSet_iff {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {R : ℝ} (hd : 0 < d) (hR : 0 < R) {y : Fin d → ℝ} :
    y ∈ latticeCubeSet Λ R ↔
      ∃ v ∈ (Λ : Set (Fin d → ℝ)) ∩ Set.Icc 0 (fun _ : Fin d ↦ R ^ (1 / (d : ℝ))),
        (R ^ (1 / (d : ℝ)))⁻¹ • v = y := by
  rw [latticeCubeSet_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hd, hR⟩).elim,
    Set.Finite.mem_toFinset, Set.mem_image, Submodule.coe_toAddSubgroup]

/-- Every element of `latticeCubeSet Λ R` belongs to the unit cube $[0, 1]^d$. -/
theorem latticeCubeSet_subset_unitCube {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] (R : ℝ) :
    ∀ y ∈ latticeCubeSet Λ R, y ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  intro y hy
  by_cases h : 0 < d ∧ 0 < R
  · obtain ⟨v, ⟨_, hv0, hvt⟩, rfl⟩ := (mem_latticeCubeSet_iff h.1 h.2).mp hy
    set t : ℝ := R ^ (1 / (d : ℝ))
    have ht : 0 < t := Real.rpow_pos_of_pos h.2 _
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hv0 i), fun i ↦ ?_⟩
    change t⁻¹ * v i ≤ 1
    exact (inv_mul_le_iff₀ ht).mpr (by simpa only [mul_one] using hvt i)
  · simp [latticeCubeSet_of_not_pos Λ h] at hy

/-- For $d > 0$ and $R > 0$, `latticeCubeSet Λ R` has cardinality equal to
$\mathrm{ncard}(\Lambda \cap [0, R^{1/d}]^d)$. -/
theorem card_latticeCubeSet_eq {d : ℕ} (hd : 0 < d) (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] {R : ℝ} (hR : 0 < R) :
    (latticeCubeSet Λ R).card =
      ((Λ : Set (Fin d → ℝ)) ∩ Set.Icc 0 (fun _ : Fin d ↦ R ^ (1 / (d : ℝ)))).ncard := by
  have ht_ne : (R ^ (1 / (d : ℝ)))⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos hR _).ne'
  let hf := ((Λ.toAddSubgroup.finite_inter
    (Metric.isBounded_Icc (0 : Fin d → ℝ) (fun _ ↦ R ^ (1 / (d : ℝ))))).subset
      fun _ hx ↦ Set.mem_inter (Set.mem_of_mem_inter_right hx)
        (Set.mem_of_mem_inter_left hx)).image fun v ↦ (R ^ (1 / (d : ℝ)))⁻¹ • v
  rw [latticeCubeSet_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hd, hR⟩).elim,
    ← Set.ncard_eq_toFinset_card _ hf,
    Set.ncard_image_of_injective _ (smul_right_injective (Fin d → ℝ) ht_ne),
    Submodule.coe_toAddSubgroup]

private lemma rpow_one_div_pow_eq {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    (R ^ (1 / (d : ℝ))) ^ d = R := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR, one_div_mul_cancel hd_ne, Real.rpow_one]

private lemma orthant_norm_pow_le_eq_Icc {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    {x : Fin d → ℝ | 0 ≤ x ∧ ‖x‖ ^ d ≤ c} =
      Set.Icc (0 : Fin d → ℝ) (fun _ ↦ c ^ (1 / (d : ℝ))) := by
  set t : ℝ := c ^ (1 / (d : ℝ))
  have ht : 0 ≤ t := Real.rpow_nonneg hc.le _
  have htc : t ^ d = c := rpow_one_div_pow_eq hd hc.le
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine and_congr_right fun hx0 ↦ ?_
  have hpow : ‖x‖ ^ d ≤ c ↔ ‖x‖ ≤ t := by
    rw [← htc]
    exact pow_le_pow_iff_left₀ (norm_nonneg x) ht hd.ne'
  rw [hpow, pi_norm_le_iff_of_nonneg ht]
  refine ⟨fun h i ↦ (le_abs_self (x i)).trans (Real.norm_eq_abs (x i) ▸ h i), fun h i ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hx0 i)]
  exact h i

private lemma volume_frontier_unitCube (d : ℕ) :
    volume (frontier (Set.Icc (0 : Fin d → ℝ) 1)) = 0 := by
  have hint : interior (Set.Icc (0 : Fin d → ℝ) 1) =
      Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1 := by
    rw [← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]; simp [interior_Icc]
  have hvol_closed : volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  have hvol_open : volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) = 1 := by
    simp [Real.volume_pi_Ioo]
  rw [frontier, isClosed_Icc.closure_eq, hint,
    measure_sdiff (hint ▸ interior_subset)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
      (by rw [hvol_open]; exact ENNReal.one_ne_top),
    hvol_closed, hvol_open, tsub_self]

/-- **Asymptotic density of `latticeCubeSet`**: for any full-rank $\mathbb{Z}$-lattice
$\Lambda \subseteq \mathbb{R}^d$ in dimension $d > 0$,
$\lim_{R \to \infty} \#Y_R / R = \mathrm{covol}(\Lambda)^{-1}$. -/
theorem tendsto_card_latticeCubeSet_div {d : ℕ} (hd : 0 < d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Tendsto (fun R : ℝ ↦ ((latticeCubeSet Λ R).card : ℝ) / R) atTop
      (nhds ((ZLattice.covolume Λ)⁻¹)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let X : Set (Fin d → ℝ) := {x | 0 ≤ x}
  let F : (Fin d → ℝ) → ℝ := fun x ↦ ‖x‖ ^ d
  have hunit : {x ∈ X | F x ≤ 1} = Set.Icc (0 : Fin d → ℝ) 1 := by
    convert orthant_norm_pow_le_eq_Icc hd zero_lt_one using 2
    ext i
    simp [Real.one_rpow]
  have hlim := ZLattice.covolume.tendsto_card_le_div Λ
    (X := X) (fun x r hx hr i ↦ mul_nonneg hr.le (hx i))
    (F := F) (fun x r hr ↦ by
      simp only [F, Fintype.card_fin, norm_smul, Real.norm_of_nonneg hr, mul_pow])
    (hunit ▸ Metric.isBounded_Icc 0 1) (hunit ▸ measurableSet_Icc) (by
      rw [hunit]
      exact volume_frontier_unitCube d)
  have hvol1 : volume.real {x ∈ X | F x ≤ 1} = 1 := by
    rw [hunit, Measure.real, Real.volume_Icc_pi_toReal (zero_le_one : (0 : Fin d → ℝ) ≤ 1)]
    simp
  rw [hvol1, one_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hset : ((Λ : Set (Fin d → ℝ)) ∩ Set.Icc 0 (fun _ ↦ R ^ (1 / (d : ℝ)))) =
      {x ∈ X | F x ≤ R} ∩ (Λ : Set (Fin d → ℝ)) := by
    rw [Set.inter_comm]
    congr 1
    exact (orthant_norm_pow_le_eq_Icc hd hR).symm
  rw [card_latticeCubeSet_eq hd Λ hR, hset, Nat.card_coe_set_eq]

/-- **Asymptotic equivalence `#Y_R ~ R / covol(Λ)`** along `Filter.atTop` for any full-rank
$\mathbb{Z}$-lattice $\Lambda \subseteq \mathbb{R}^d$ ($d > 0$). -/
theorem card_latticeCubeSet_isEquivalent {d : ℕ} (hd : 0 < d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsEquivalent atTop (fun R : ℝ ↦ ((latticeCubeSet Λ R).card : ℝ))
      (fun R : ℝ ↦ R / ZLattice.covolume Λ) := by
  refine isEquivalent_of_tendsto_one ?_
  have hcov_ne : ZLattice.covolume Λ ≠ 0 := ZLattice.covolume_ne_zero Λ volume
  have hmul := (tendsto_card_latticeCubeSet_div hd Λ).mul_const (ZLattice.covolume Λ)
  rw [inv_mul_cancel₀ hcov_ne] at hmul
  refine hmul.congr fun R ↦ ?_
  change (((latticeCubeSet Λ R).card : ℝ) / R) * ZLattice.covolume Λ =
    ((latticeCubeSet Λ R).card : ℝ) / (R / ZLattice.covolume Λ)
  rw [div_div_eq_mul_div, mul_div_right_comm]

/-- **Repaired pairwise hyperbolic separation on `latticeCubeSet`**: if $d > 0$, $R > 0$, and
$\Lambda \cap H^d = \{0\}$, then any two distinct points $x \ne y$ of `latticeCubeSet Λ R` satisfy
$1 / R \le \mathrm{hyperbolicDist}(x, y)$. -/
theorem latticeCubeSet_pairwise_hyperbolicDist_ge {d : ℕ} (hd : 0 < d)
    {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    (hΛ : (Λ : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0}) {R : ℝ} (hR : 0 < R)
    {x y : Fin d → ℝ} (hx : x ∈ latticeCubeSet Λ R) (hy : y ∈ latticeCubeSet Λ R)
    (hxy : x ≠ y) :
    1 / R ≤ hyperbolicDist x y := by
  obtain ⟨u, ⟨huΛ, _⟩, rfl⟩ := (mem_latticeCubeSet_iff hd hR).mp hx
  obtain ⟨v, ⟨hvΛ, _⟩, rfl⟩ := (mem_latticeCubeSet_iff hd hR).mp hy
  set t : ℝ := R ^ (1 / (d : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hR _
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr fun huv ↦ hxy (by rw [huv])
  have hnotH : u - v ∉ hyperbolicRegion d := fun hH ↦
    huv_ne (Set.mem_singleton_iff.mp (hΛ ▸ ⟨Λ.sub_mem huΛ hvΛ, hH⟩))
  have hprod_ge : 1 ≤ |∏ i : Fin d, (u - v) i| :=
    one_le_abs_prod_of_notMem_hyperbolicRegion hnotH
  have hscale : hyperbolicDist (t⁻¹ • u) (t⁻¹ • v) =
      (t ^ d)⁻¹ * |∏ i : Fin d, (u - v) i| := by
    rw [hyperbolicDist_def]
    have h1 : (∏ i : Fin d, ((t⁻¹ • u) i - (t⁻¹ • v) i)) =
        (t⁻¹) ^ d * ∏ i : Fin d, (u - v) i := by
      calc (∏ i : Fin d, (t⁻¹ * u i - t⁻¹ * v i))
          = ∏ i : Fin d, t⁻¹ * (u - v) i := Finset.prod_congr rfl fun _ _ ↦ by
            simp only [Pi.sub_apply]; ring
        _ = (t⁻¹) ^ d * ∏ i : Fin d, (u - v) i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ht) d), inv_pow]
  rw [hscale, rpow_one_div_pow_eq hd hR.le, one_div]
  exact le_mul_of_one_le_right (inv_nonneg.mpr hR.le) hprod_ge

/-! ### Counterexamples to strict hyperbolic separation `> 1 / R` -/

/-- For $d > 0$ and $R > 0$, the origin belongs to `latticeCubeSet Λ R`. -/
theorem zero_mem_latticeCubeSet {d : ℕ} (hd : 0 < d) (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] {R : ℝ} (hR : 0 < R) :
    (0 : Fin d → ℝ) ∈ latticeCubeSet Λ R :=
  (mem_latticeCubeSet_iff hd hR).mpr
    ⟨0, ⟨Λ.zero_mem, le_rfl, fun _ ↦ Real.rpow_nonneg hR.le _⟩, smul_zero _⟩

/-- Whenever $(1, \dots, 1) \in \Lambda$, $d > 0$, and $1 \le R$, the points $0$ and
$(R^{-1/d}, \dots, R^{-1/d})$ both belong to `latticeCubeSet Λ R`, are distinct, and have exact
`hyperbolicDist` equal to $1 / R$ (so strict inequality $1 / R < \mathrm{hyperbolicDist}(x, y)$
fails). -/
theorem exists_mem_latticeCubeSet_hyperbolicDist_eq_one_div {d : ℕ} (hd : 0 < d)
    {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    (hone : (fun _ : Fin d ↦ (1 : ℝ)) ∈ Λ) {R : ℝ} (hR : 1 ≤ R) :
    (0 : Fin d → ℝ) ∈ latticeCubeSet Λ R ∧
      (fun _ : Fin d ↦ (R ^ (1 / (d : ℝ)))⁻¹) ∈ latticeCubeSet Λ R ∧
      (0 : Fin d → ℝ) ≠ (fun _ : Fin d ↦ (R ^ (1 / (d : ℝ)))⁻¹) ∧
      hyperbolicDist (0 : Fin d → ℝ) (fun _ : Fin d ↦ (R ^ (1 / (d : ℝ)))⁻¹) = 1 / R ∧
      ¬1 / R < hyperbolicDist (0 : Fin d → ℝ) (fun _ : Fin d ↦ (R ^ (1 / (d : ℝ)))⁻¹) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  set t : ℝ := R ^ (1 / (d : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hR_pos _
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hR (by positivity)
  have hy_mem : (fun _ : Fin d ↦ t⁻¹) ∈ latticeCubeSet Λ R := by
    refine (mem_latticeCubeSet_iff hd hR_pos).mpr
      ⟨fun _ ↦ 1, ⟨hone, fun _ ↦ zero_le_one, fun _ ↦ ht_ge1⟩, ?_⟩
    ext i
    simp [t]
  have hne : (0 : Fin d → ℝ) ≠ (fun _ : Fin d ↦ t⁻¹) := fun heq ↦
    (inv_pos.mpr ht_pos).ne (congr_fun heq ⟨0, hd⟩)
  have hdist : hyperbolicDist (0 : Fin d → ℝ) (fun _ : Fin d ↦ t⁻¹) = 1 / R := by
    rw [hyperbolicDist_eq_prod_abs]
    simp only [Pi.zero_apply, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr ht_pos),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [inv_pow, rpow_one_div_pow_eq hd hR_pos.le, one_div]
  exact ⟨zero_mem_latticeCubeSet hd Λ hR_pos, hy_mem, hne, hdist, by rw [hdist]; exact lt_irrefl _⟩

/-- For every totally real number field $K$ of degree $d > 0$ and every $R \ge 1$, the Minkowski
lattice cube set `latticeCubeSet (minkowskiLattice K hd) R` satisfies
$\Lambda_K \cap H^d = \{0\}$ yet contains distinct points of `hyperbolicDist` equal to $1 / R$. -/
theorem exists_mem_latticeCubeSet_minkowskiLattice_hyperbolicDist_eq_one_div
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K] {d : ℕ}
    (hd : Module.finrank ℚ K = d) {R : ℝ} (hR : 1 ≤ R) :
    ∃ x ∈ latticeCubeSet (minkowskiLattice K hd) R,
      ∃ y ∈ latticeCubeSet (minkowskiLattice K hd) R,
        x ≠ y ∧ hyperbolicDist x y = 1 / R ∧ ¬1 / R < hyperbolicDist x y := by
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨hx, hy, hne, hdist, hnot⟩ :=
    exists_mem_latticeCubeSet_hyperbolicDist_eq_one_div hd_pos (one_mem_minkowskiLattice K hd) hR
  exact ⟨0, hx, _, hy, hne, hdist, hnot⟩

/-- For every $R \ge 1$, `latticeCubeSet exampleLattice2D R` contains distinct points whose
`hyperbolicDist` equals $1 / R$ (refuting strict inequality $> 1 / R$). -/
theorem exists_mem_latticeCubeSet_exampleLattice2D_not_gt_one_div {R : ℝ} (hR : 1 ≤ R) :
    ∃ x ∈ latticeCubeSet exampleLattice2D R, ∃ y ∈ latticeCubeSet exampleLattice2D R,
      x ≠ y ∧ hyperbolicDist x y = 1 / R ∧ ¬1 / R < hyperbolicDist x y := by
  have hone : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ exampleLattice2D := by
    convert one_mem_exampleLattice2D with i
    fin_cases i <;> rfl
  obtain ⟨hx, hy, hne, hdist, hnot⟩ :=
    exists_mem_latticeCubeSet_hyperbolicDist_eq_one_div (by decide : 0 < 2) hone hR
  exact ⟨0, hx, _, hy, hne, hdist, hnot⟩

/-- For every $R \ge 1$, `latticeCubeSet exampleLattice3D R` contains distinct points whose
`hyperbolicDist` equals $1 / R$ (refuting strict inequality $> 1 / R$). -/
theorem exists_mem_latticeCubeSet_exampleLattice3D_not_gt_one_div {R : ℝ} (hR : 1 ≤ R) :
    ∃ x ∈ latticeCubeSet exampleLattice3D R, ∃ y ∈ latticeCubeSet exampleLattice3D R,
      x ≠ y ∧ hyperbolicDist x y = 1 / R ∧ ¬1 / R < hyperbolicDist x y := by
  have hone : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ exampleLattice3D := by
    convert one_mem_exampleLattice3D with i
    fin_cases i <;> rfl
  obtain ⟨hx, hy, hne, hdist, hnot⟩ :=
    exists_mem_latticeCubeSet_hyperbolicDist_eq_one_div (by decide : 0 < 3) hone hR
  exact ⟨0, hx, _, hy, hne, hdist, hnot⟩

end LatticeCubeSet

/-! ### 2. Asymptotic admissibility, Gowers' question, and cubic-field coordinates -/

section GowersResolution

/-- **Asymptotic admissibility from a hyperbolic-avoiding full-rank lattice**: if $d > 0$,
$\Lambda \subseteq \mathbb{R}^d$ is a full-rank $\mathbb{Z}$-lattice with
$\Lambda \cap H^d = \{0\}$, and $0 < c < \mathrm{covol}(\Lambda)^{-1}$, then
`IsAsymptoticallyGowersAdmissible d c` holds. -/
theorem isAsymptoticallyGowersAdmissible_of_lt_inv_covolume {d : ℕ} (hd : 0 < d)
    {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : (Λ : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0}) {c : ℝ} (hc0 : 0 < c)
    (hc : c < (ZLattice.covolume Λ)⁻¹) :
    IsAsymptoticallyGowersAdmissible d c := by
  rw [isAsymptoticallyGowersAdmissible_iff]
  have hev : ∀ᶠ R : ℝ in atTop, c < ((latticeCubeSet Λ R).card : ℝ) / R :=
    (tendsto_card_latticeCubeSet_div hd Λ).eventually (lt_mem_nhds hc)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  refine ⟨hc0, max 1 ⌈R₀ * c⌉₊, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  set R : ℝ := (n : ℝ) / c
  have hR_pos : 0 < R := div_pos hnR_pos hc0
  have hR_ge : R₀ ≤ R := by
    have hceil : R₀ * c ≤ (n : ℝ) :=
      (Nat.le_ceil (R₀ * c)).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn))
    exact (le_div_iff₀ hc0).mpr hceil
  have hgt : c < ((latticeCubeSet Λ R).card : ℝ) / R := hR₀ R hR_ge
  have hn_lt : (n : ℝ) < (latticeCubeSet Λ R).card := by
    have hmul := (lt_div_iff₀ hR_pos).mp hgt
    rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
  have hn_le : n ≤ (latticeCubeSet Λ R).card := (Nat.cast_lt.mp hn_lt).le
  obtain ⟨X, hX_sub, hX_card⟩ := Finset.exists_subset_card_eq hn_le
  refine ⟨X, hX_card, fun x hx ↦ latticeCubeSet_subset_unitCube Λ R x (hX_sub hx),
    fun x hx y hy hxy ↦ ?_⟩
  have hsep :=
    latticeCubeSet_pairwise_hyperbolicDist_ge hd hΛ hR_pos (hX_sub hx) (hX_sub hy) hxy
  rwa [one_div_div] at hsep

/-- Any full-rank $\mathbb{Z}$-lattice $\Lambda \subseteq \mathbb{R}^d$ ($d > 0$) satisfying
$\Lambda \cap H^d = \{0\}$ yields `GowersQuestion d`. -/
theorem gowersQuestion_of_fullRank_lattice_inter_hyperbolicRegion_eq_zero {d : ℕ} (hd : 0 < d)
    {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : (Λ : Set (Fin d → ℝ)) ∩ hyperbolicRegion d = {0}) :
    GowersQuestion d := by
  have hpos : 0 < (ZLattice.covolume Λ)⁻¹ := inv_pos.mpr (ZLattice.covolume_pos Λ volume)
  exact gowersQuestion_of_isAsymptoticallyGowersAdmissible
    (isAsymptoticallyGowersAdmissible_of_lt_inv_covolume hd hΛ (half_pos hpos) (half_lt_self hpos))

/-- Every positive constant $c < c_d = \mathrm{gowersLatticeConstant}(d)$ is asymptotically
admissible in Gowers' question in dimension $d > 0$. -/
theorem isAsymptoticallyGowersAdmissible_of_lt_gowersLatticeConstant {d : ℕ} (hd : 0 < d)
    {c : ℝ} (hc0 : 0 < c) (hc : c < gowersLatticeConstant d) :
    IsAsymptoticallyGowersAdmissible d c := by
  obtain ⟨Λ, _, _, hΛ, -, -, hinv⟩ := exists_lattice_achieving_gowersLatticeConstant hd
  rw [← hinv] at hc
  exact isAsymptoticallyGowersAdmissible_of_lt_inv_covolume hd hΛ hc0 hc

/-- **Unconditional affirmative answer to Gowers' question in every positive dimension**: for all
$d > 0$, `GowersQuestion d` holds. -/
theorem gowersQuestion_of_pos {d : ℕ} (hd : 0 < d) : GowersQuestion d := by
  have hpos : 0 < gowersLatticeConstant d := gowersLatticeConstant_pos hd
  exact gowersQuestion_of_isAsymptoticallyGowersAdmissible
    (isAsymptoticallyGowersAdmissible_of_lt_gowersLatticeConstant hd
      (half_pos hpos) (half_lt_self hpos))

/-- **Unconditional affirmative answer to Gowers' three-dimensional question**:
`GowersQuestion 3` holds. -/
theorem gowersQuestion_three : GowersQuestion 3 :=
  gowersQuestion_of_pos (by decide)

/-- Every point $y \in Y_R$ built from the Minkowski lattice of a degree-$d$ totally real number
field $K$ ($R > 0$) rescales by $R^{1/d}$ to the Minkowski embedding of an algebraic integer
$\alpha \in \mathcal{O}_K$. -/
theorem exists_minkowskiEmbedding_eq_scaled_of_mem_latticeCubeSet
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K] {d : ℕ}
    (hd : Module.finrank ℚ K = d) {R : ℝ} (hR : 0 < R) {y : Fin d → ℝ}
    (hy : y ∈ latticeCubeSet (minkowskiLattice K hd) R) :
    ∃ α : 𝓞 K, R ^ (1 / (d : ℝ)) • y = minkowskiEmbedding K hd (α : K) := by
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨v, ⟨hvΛ, _⟩, rfl⟩ := (mem_latticeCubeSet_iff hd_pos hR).mp hy
  obtain ⟨α, rfl⟩ := (mem_minkowskiLattice_iff K hd).mp hvΛ
  exact ⟨α, smul_inv_smul₀ (Real.rpow_pos_of_pos hR _).ne' _⟩

/-- For every $R > 0$ and every point $y$ in `latticeCubeSet exampleLattice3D R`, all three
rescaled coordinates $R^{1/3} y_i$ belong to the fixed totally real cubic field
`cubicSevenField = ℚ(2 cos(2π/7))`. -/
theorem latticeCubeSet_exampleLattice3D_scaled_coord_mem_cubicSevenField {R : ℝ} (hR : 0 < R)
    {y : Fin 3 → ℝ} (hy : y ∈ latticeCubeSet exampleLattice3D R) (i : Fin 3) :
    R ^ (1 / 3 : ℝ) * y i ∈ (cubicSevenField : Set ℝ) := by
  obtain ⟨v, ⟨hvΛ, _⟩, rfl⟩ := (mem_latticeCubeSet_iff (by decide : 0 < 3) hR).mp hy
  have ht_ne : R ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3]
  change R ^ (1 / 3 : ℝ) * ((R ^ (1 / 3 : ℝ))⁻¹ * v i) ∈ (cubicSevenField : Set ℝ)
  rw [mul_inv_cancel_left₀ ht_ne]
  exact coord_mem_cubicSevenField_of_mem_exampleLattice3D hvΛ i

end GowersResolution

/-! ### 3. Minimal totally real cubic discriminant $\Delta_K \ge 49$ and $c_3 = 1/7$ -/

section CubicMinimalDiscr

/-- Minkowski bound specialized to a totally real cubic number field: $21 \le \Delta_K$. -/
private lemma twentyOne_le_discr_of_isTotallyReal_of_finrank_eq_three (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] (hK : Module.finrank ℚ K = 3) :
    21 ≤ NumberField.discr K := by
  have hge := NumberField.abs_discr_ge' K
  rw [hK, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, mul_zero, pow_zero, one_mul,
    abs_of_pos (discr_pos_of_isTotallyReal K)] at hge
  have h81 : (81 / 4 : ℝ) ≤ (NumberField.discr K : ℝ) := by
    norm_num [Nat.factorial] at hge
    exact hge
  have hmul : (81 : ℤ) ≤ 4 * NumberField.discr K := by
    exact_mod_cast (by linarith : (81 : ℝ) ≤ 4 * (NumberField.discr K : ℝ))
  omega

private def cubicShearMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![1, -1, 0], ![1, 1, -2]]

private lemma det_cubicShearMatrix : cubicShearMatrix.det = 6 := by
  rw [Matrix.det_fin_three]
  norm_num [cubicShearMatrix]

/-- Geometry-of-numbers step on `minkowskiLattice K hK`: there exists a nonzero algebraic integer
$\alpha \in \mathcal{O}_K$ whose real conjugates $x = \mathrm{minkowskiEmbedding}(K, \alpha)$
satisfy $0 \le x_0 + x_1 + x_2 < 149 / 100$ and
$3 (x_0 - x_1)^2 + (x_0 + x_1 - 2 x_2)^2 < (6755 / 484) \sqrt{\Delta_K}$. -/
private lemma exists_cubic_short_integer (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hK : Module.finrank ℚ K = 3) :
    ∃ α : 𝓞 K, α ≠ 0 ∧
      0 ≤ minkowskiEmbedding K hK (α : K) 0 + minkowskiEmbedding K hK (α : K) 1 +
          minkowskiEmbedding K hK (α : K) 2 ∧
      minkowskiEmbedding K hK (α : K) 0 + minkowskiEmbedding K hK (α : K) 1 +
          minkowskiEmbedding K hK (α : K) 2 < 149 / 100 ∧
      3 * (minkowskiEmbedding K hK (α : K) 0 - minkowskiEmbedding K hK (α : K) 1) ^ 2 +
          (minkowskiEmbedding K hK (α : K) 0 + minkowskiEmbedding K hK (α : K) 1 -
            2 * minkowskiEmbedding K hK (α : K) 2) ^ 2 <
        (6755 / 484 : ℝ) * Real.sqrt (NumberField.discr K : ℝ) := by
  set Λ := minkowskiLattice K hK
  have hΔ_pos : (0 : ℝ) < NumberField.discr K :=
    Int.cast_pos.mpr (discr_pos_of_isTotallyReal K)
  have hsqrt_pos : 0 < Real.sqrt (NumberField.discr K : ℝ) := Real.sqrt_pos.mpr hΔ_pos
  set t : ℝ := Real.sqrt ((5 / 484 : ℝ) * Real.sqrt (NumberField.discr K : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = (5 / 484 : ℝ) * Real.sqrt (NumberField.discr K : ℝ) :=
    Real.sq_sqrt (by positivity)
  let hi : Fin 3 → ℝ := ![149 / 100, 15 * t, 26 * t]
  let B : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 ↦ Set.Ioo (-hi i) (hi i)
  let U : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' cubicShearMatrix
  have hdetU : LinearMap.det U = 6 := by rw [LinearMap.det_toLin', det_cubicShearMatrix]
  let S : Set (Fin 3 → ℝ) := U ⁻¹' B
  have hS_symm : ∀ v ∈ S, -v ∈ S := fun v hv i hi_u ↦ by
    rw [LinearMap.map_neg, Pi.neg_apply, Set.mem_Ioo]
    exact ⟨by linarith [(hv i hi_u).2], by linarith [(hv i hi_u).1]⟩
  have hS_conv : Convex ℝ S :=
    (convex_pi fun i _ ↦ convex_Ioo (-hi i) (hi i)).linear_preimage U
  have hvolB : volume B = ENNReal.ofReal ((23244 / 5 : ℝ) * t ^ 2) := by
    rw [Real.volume_pi_Ioo, Fin.prod_univ_three]
    have hi0 : hi 0 = 149 / 100 := rfl
    have hi1 : hi 1 = 15 * t := rfl
    have hi2 : hi 2 = 26 * t := rfl
    rw [hi0, hi1, hi2, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvolS : volume S =
      ENNReal.ofReal ((1937 / 242 : ℝ) * Real.sqrt (NumberField.discr K : ℝ)) := by
    change volume (U ⁻¹' B) = _
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hdetU]; norm_num) B, hdetU, hvolB,
      abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹), ← ENNReal.ofReal_mul (by positivity), ht_sq]
    congr 1; ring
  let b := Module.Free.chooseBasis ℤ Λ
  have hfund := ZLattice.isAddFundamentalDomain b volume
  have hcov := (ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hfund).symm.trans
    (covolume_minkowskiLattice K hK)
  have hlt_vol : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      (2 : ENNReal) ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      ← MeasureTheory.ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne,
      hcov, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by norm_num,
      ← ENNReal.ofReal_mul hsqrt_pos.le, mul_comm, hvolS,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have : Countable Λ.toAddSubgroup := (inferInstance : Countable Λ)
  obtain ⟨⟨v, hvΛ⟩, hv0, hvS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L := Λ.toAddSubgroup)
      hfund hS_symm hS_conv hlt_vol
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  obtain ⟨α₀, hα₀_eq⟩ := (mem_minkowskiLattice_iff K hK).mp hvΛ
  have hα₀_ne : α₀ ≠ 0 := fun h ↦ hv_ne (by rw [← hα₀_eq, h]; simp)
  have hcoord (β : 𝓞 K) (hβ : minkowskiEmbedding K hK (β : K) ∈ S) :
      |minkowskiEmbedding K hK (β : K) 0 + minkowskiEmbedding K hK (β : K) 1 +
          minkowskiEmbedding K hK (β : K) 2| < 149 / 100 ∧
      3 * (minkowskiEmbedding K hK (β : K) 0 - minkowskiEmbedding K hK (β : K) 1) ^ 2 +
          (minkowskiEmbedding K hK (β : K) 0 + minkowskiEmbedding K hK (β : K) 1 -
            2 * minkowskiEmbedding K hK (β : K) 2) ^ 2 <
        (6755 / 484 : ℝ) * Real.sqrt (NumberField.discr K : ℝ) := by
    set y := minkowskiEmbedding K hK (β : K)
    have h0 : y 0 + y 1 + y 2 ∈ Set.Ioo (-(149 / 100 : ℝ)) (149 / 100) := by
      simpa [hi, U, cubicShearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        hβ 0 (Set.mem_univ 0)
    have hu1 : (U y) 1 = y 0 - y 1 := by
      simp [U, cubicShearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hu2 : (U y) 2 = y 0 + y 1 - 2 * y 2 := by
      simp [U, cubicShearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have h1 : y 0 - y 1 ∈ Set.Ioo (-(15 * t)) (15 * t) := hu1 ▸ hβ 1 (Set.mem_univ 1)
    have h2 : y 0 + y 1 - 2 * y 2 ∈ Set.Ioo (-(26 * t)) (26 * t) := hu2 ▸ hβ 2 (Set.mem_univ 2)
    refine ⟨abs_lt.mpr h0, ?_⟩
    calc 3 * (y 0 - y 1) ^ 2 + (y 0 + y 1 - 2 * y 2) ^ 2
        < 3 * (15 * t) ^ 2 + (26 * t) ^ 2 := by nlinarith only [h1.1, h1.2, h2.1, h2.2]
      _ = (6755 / 484 : ℝ) * Real.sqrt (NumberField.discr K : ℝ) := by
        rw [show 3 * (15 * t) ^ 2 + (26 * t) ^ 2 = 1351 * t ^ 2 by ring, ht_sq]; ring
  have hvS' : minkowskiEmbedding K hK (α₀ : K) ∈ S := hα₀_eq.symm ▸ hvS
  rcases le_or_gt 0 (minkowskiEmbedding K hK (α₀ : K) 0 +
      minkowskiEmbedding K hK (α₀ : K) 1 + minkowskiEmbedding K hK (α₀ : K) 2) with htr | htr
  · obtain ⟨h0, hquad⟩ := hcoord α₀ hvS'
    exact ⟨α₀, hα₀_ne, htr, (abs_lt.mp h0).2, hquad⟩
  · have hnegS : minkowskiEmbedding K hK ((-α₀ : 𝓞 K) : K) ∈ S := by
      simpa only [map_neg] using hS_symm _ hvS'
    obtain ⟨h0, hquad⟩ := hcoord (-α₀) hnegS
    refine ⟨-α₀, neg_ne_zero.mpr hα₀_ne, ?_, (abs_lt.mp h0).2, hquad⟩
    simp only [map_neg, Pi.neg_apply]; linarith

private lemma adjoin_eq_top_of_trace_abs_lt_three (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hK : Module.finrank ℚ K = 3) {α : 𝓞 K} (hα : α ≠ 0)
    (htr : |minkowskiEmbedding K hK (α : K) 0 + minkowskiEmbedding K hK (α : K) 1 +
      minkowskiEmbedding K hK (α : K) 2| < 3) :
    Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤ := by
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ {(α : K)}
  have hmul := (Module.finrank_mul_finrank ℚ E K).trans hK
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ⟨Module.finrank E K, hmul.symm⟩ with h1 | h3
  · exfalso
    have hmem : (α : K) ∈ (⊥ : Subalgebra ℚ K) :=
      (Subalgebra.eq_bot_of_finrank_one h1) ▸ IntermediateField.mem_adjoin_simple_self ℚ (α : K)
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp hmem
    have hmin_q : minpoly ℚ (α : K) = X - C q :=
      hq ▸ minpoly.eq_X_sub_C_of_algebraMap_inj q (algebraMap ℚ K).injective
    have hc0 : -q = ((minpoly ℤ α).coeff 0 : ℚ) := by
      have h := congrArg (fun p ↦ p.coeff 0) (NumberField.RingOfIntegers.minpoly_rat_coe α)
      rw [hmin_q] at h; simpa using h
    set m : ℤ := -(minpoly ℤ α).coeff 0
    have hqm : q = (m : ℚ) := by simp [m, ← hc0]
    have hm_ne : m ≠ 0 := fun hm0 ↦ hα (by ext; simpa [hqm, hm0] using hq.symm)
    have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    rw [show (α : K) = (m : K) by simpa [hqm] using hq.symm] at htr
    simp only [map_intCast, Pi.intCast_apply] at htr
    have : |(m : ℝ) + m + m| = 3 * |(m : ℝ)| := by
      rw [show (m : ℝ) + m + m = 3 * m by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  · rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z)]
    exact IntermediateField.toSubalgebra_inj.mp (Subalgebra.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (h3.trans hK.symm)))

private lemma eq_cubic_vieta_form {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3) :
    ∃ s₁ s₂ s₃ : ℤ, P = X ^ 3 - C s₁ * X ^ 2 + C s₂ * X - C s₃ := by
  refine ⟨-P.coeff 2, P.coeff 1, -P.coeff 0, ?_⟩
  ext n; rcases n with _ | _ | _ | _ | n
  · simp [coeff_X, coeff_C, -eq_intCast]
  · simp [coeff_C, -eq_intCast]
  · simp [-eq_intCast]
  · simp [show P.coeff 3 = 1 by rw [← hdeg, coeff_natDegree, hmon.leadingCoeff], -eq_intCast]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [-eq_intCast]

private lemma vieta_of_three_distinct_real_roots {s₁ s₂ s₃ : ℤ} {x₀ x₁ x₂ : ℝ}
    (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h02 : x₀ ≠ x₂)
    (hr0 : x₀ ^ 3 - (s₁ : ℝ) * x₀ ^ 2 + (s₂ : ℝ) * x₀ - (s₃ : ℝ) = 0)
    (hr1 : x₁ ^ 3 - (s₁ : ℝ) * x₁ ^ 2 + (s₂ : ℝ) * x₁ - (s₃ : ℝ) = 0)
    (hr2 : x₂ ^ 3 - (s₁ : ℝ) * x₂ ^ 2 + (s₂ : ℝ) * x₂ - (s₃ : ℝ) = 0) :
    (s₁ : ℝ) = x₀ + x₁ + x₂ ∧
      (s₂ : ℝ) = x₀ * x₁ + x₁ * x₂ + x₂ * x₀ ∧
      (s₃ : ℝ) = x₀ * x₁ * x₂ := by
  have g01 : x₀ ^ 2 + x₀ * x₁ + x₁ ^ 2 - (s₁ : ℝ) * (x₀ + x₁) + (s₂ : ℝ) = 0 :=
    (mul_eq_zero.mp (by linear_combination hr0 - hr1 :
      (x₀ - x₁) * (x₀ ^ 2 + x₀ * x₁ + x₁ ^ 2 - (s₁ : ℝ) * (x₀ + x₁) + (s₂ : ℝ)) = 0)).resolve_left
      (sub_ne_zero.mpr h01)
  have g12 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (s₁ : ℝ) * (x₁ + x₂) + (s₂ : ℝ) = 0 :=
    (mul_eq_zero.mp (by linear_combination hr1 - hr2 :
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (s₁ : ℝ) * (x₁ + x₂) + (s₂ : ℝ)) = 0)).resolve_left
      (sub_ne_zero.mpr h12)
  have hs1 : (s₁ : ℝ) = x₀ + x₁ + x₂ := by
    linarith [(mul_eq_zero.mp (by linear_combination g01 - g12 :
      (x₀ - x₂) * (x₀ + x₁ + x₂ - (s₁ : ℝ)) = 0)).resolve_left (sub_ne_zero.mpr h02)]
  have hs2 : (s₂ : ℝ) = x₀ * x₁ + x₁ * x₂ + x₂ * x₀ := by rw [hs1] at g01; linarith
  exact ⟨hs1, hs2, by rw [hs1, hs2] at hr0; linarith⟩

private lemma discr_cubic_vieta_form (s₁ s₂ s₃ : ℤ) :
    (X ^ 3 - C s₁ * X ^ 2 + C s₂ * X - C s₃ : ℤ[X]).discr =
      s₁ ^ 2 * s₂ ^ 2 - 4 * s₂ ^ 3 - 4 * s₁ ^ 3 * s₃ - 27 * s₃ ^ 2 + 18 * s₁ * s₂ * s₃ := by
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree!)]
  simp [coeff_X, coeff_C, -eq_intCast]; ring

/-- Decidable integer classification of all candidate cubic minimal-polynomial tuples
`(s₁, s₂, s₃, idx, dk)` with `21 ≤ dk ≤ 48` and Stickelberger / Minkowski bounds. Each `decide`
goal ranges over `Fin 20 × Fin 10` ($200 \le 250$ pairs). -/
private def cubicCandidateCheck (s₁ s₂ s₃ idx : ℤ) : Bool :=
  let D : ℤ := s₁ ^ 2 * s₂ ^ 2 - 4 * s₂ ^ 3 - 4 * s₁ ^ 3 * s₃ - 27 * s₃ ^ 2 + 18 * s₁ * s₂ * s₃
  let q : ℤ := D / idx ^ 2
  !(0 < D && D % idx ^ 2 == 0 && 21 ≤ q && q ≤ 48 && (q % 4 == 0 || q % 4 == 1) &&
    0 < s₁ ^ 2 - 3 * s₂ && (1936 * (s₁ ^ 2 - 3 * s₂)) ^ 2 < 6755 ^ 2 * q &&
    ((-2 : ℤ) ^ 3 - s₁ * (-2) ^ 2 + s₂ * (-2) - s₃ != 0) &&
    ((-1 : ℤ) ^ 3 - s₁ * (-1) ^ 2 + s₂ * (-1) - s₃ != 0) &&
    (s₃ != 0) &&
    ((1 : ℤ) ^ 3 - s₁ + s₂ - s₃ != 0) &&
    ((2 : ℤ) ^ 3 - s₁ * 2 ^ 2 + s₂ * 2 - s₃ != 0)) ||
  (q == 37 && ((s₁ == 0 && s₂ == -4 && s₃ == -2 && idx == 2) ||
    (s₁ == 0 && s₂ == -4 && s₃ == 2 && idx == 2) ||
    (s₁ == 1 && s₂ == -3 && s₃ == -1 && idx == 2) ||
    (s₁ == 1 && s₂ == -5 && s₃ == -1 && idx == 4)))

private lemma cubicCandidateCheck_true {s₁ s₂ : ℤ} (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ 1)
    (hs₂0 : -8 ≤ s₂) (hs₂1 : s₂ ≤ 0) :
    ∀ (i : Fin 20) (j : Fin 10),
      cubicCandidateCheck s₁ s₂ ((i : ℤ) - 11) ((j : ℤ) + 1) = true := by
  interval_cases s₁ <;> interval_cases s₂ <;> decide

private lemma classify_cubic_candidates {s₁ s₂ s₃ idx dk : ℤ}
    (hdk_lo : 21 ≤ dk) (hdk_hi : dk ≤ 48) (hmod : dk % 4 = 0 ∨ dk % 4 = 1)
    (hidx_pos : 1 ≤ idx) (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ 1)
    (hp_pos : 0 < s₁ ^ 2 - 3 * s₂)
    (hp_hi : (1936 * (s₁ ^ 2 - 3 * s₂)) ^ 2 < 6755 ^ 2 * dk)
    (hdiscr : s₁ ^ 2 * s₂ ^ 2 - 4 * s₂ ^ 3 - 4 * s₁ ^ 3 * s₃ - 27 * s₃ ^ 2 + 18 * s₁ * s₂ * s₃ =
      idx ^ 2 * dk)
    (hroot : ∀ z : ℤ, z ^ 3 - s₁ * z ^ 2 + s₂ * z - s₃ ≠ 0) :
    dk = 37 ∧ ((s₁ = 0 ∧ s₂ = -4 ∧ s₃ = -2 ∧ idx = 2) ∨
      (s₁ = 0 ∧ s₂ = -4 ∧ s₃ = 2 ∧ idx = 2) ∨
      (s₁ = 1 ∧ s₂ = -3 ∧ s₃ = -1 ∧ idx = 2) ∨
      (s₁ = 1 ∧ s₂ = -5 ∧ s₃ = -1 ∧ idx = 4)) := by
  have hs1_sq : s₁ ^ 2 ≤ 1 := by nlinarith only [hs₁0, hs₁1]
  have hs₂_nonpos : s₂ ≤ 0 := by linarith [hp_pos, hs1_sq]
  have hs₂_lo : -8 ≤ s₂ := by
    by_contra hlt
    have h27 : 27 ≤ s₁ ^ 2 - 3 * s₂ := by nlinarith only [hs₁0, (by omega : s₂ ≤ -9)]
    have hsq27 : (1936 * 27 : ℤ) ^ 2 ≤ (1936 * (s₁ ^ 2 - 3 * s₂)) ^ 2 := by nlinarith only [h27]
    linarith [hp_hi, hdk_hi, hsq27]
  have hD_pos : 0 < idx ^ 2 * dk := mul_pos (pow_pos (by omega) 2) (by omega)
  have hs1_cb0 : 0 ≤ s₁ ^ 3 := by positivity
  have hs1_cb1 : s₁ ^ 3 ≤ 1 := by nlinarith only [hs₁0, hs₁1, hs1_sq]
  have hs2_sq : s₂ ^ 2 ≤ 64 := by nlinarith only [hs₂_lo, hs₂_nonpos]
  have hs2_cb : -512 ≤ s₂ ^ 3 := by nlinarith only [hs₂_lo, hs₂_nonpos, hs2_sq]
  have h18_lo : -144 ≤ 18 * s₁ * s₂ := by nlinarith only [hs₁0, hs₁1, hs₂_lo, hs₂_nonpos]
  have h18_hi : 18 * s₁ * s₂ ≤ 0 := by nlinarith only [hs₁0, hs₂_nonpos]
  have hc_lo : -148 ≤ -4 * s₁ ^ 3 + 18 * s₁ * s₂ := by linarith
  have hc_hi : -4 * s₁ ^ 3 + 18 * s₁ * s₂ ≤ 0 := by linarith
  have hprod_le : s₁ ^ 2 * s₂ ^ 2 ≤ 64 := by nlinarith only [hs1_sq, hs2_sq]
  have hs₃_lo : -11 ≤ s₃ := by
    by_contra hlt
    have h12 : s₃ ≤ -12 := by omega
    have hmul : (-4 * s₁ ^ 3 + 18 * s₁ * s₂) * s₃ ≤ -148 * s₃ := by nlinarith only [hc_lo, h12]
    have hquad_s3 : 2112 ≤ 27 * s₃ ^ 2 + 148 * s₃ := by
      nlinarith only [h12, sq_nonneg (s₃ + 12)]
    linarith [hD_pos, hdiscr, hmul, hquad_s3, hprod_le, hs2_cb]
  have hs₃_hi : s₃ ≤ 8 := by
    by_contra hgt
    have h9 : 9 ≤ s₃ := by omega
    have hmul : (-4 * s₁ ^ 3 + 18 * s₁ * s₂) * s₃ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc_hi (by omega)
    have hquad_s3 : 2187 ≤ 27 * s₃ ^ 2 := by nlinarith only [h9]
    linarith [hD_pos, hdiscr, hmul, hquad_s3, hprod_le, hs2_cb]
  have hidx_hi : idx ≤ 10 := by
    have hlin_s3 : (-4 * s₁ ^ 3 + 18 * s₁ * s₂) * s₃ - 27 * s₃ ^ 2 ≤ 203 := by
      rcases le_or_gt 0 s₃ with hs3 | hs3
      · linarith [mul_nonpos_of_nonpos_of_nonneg hc_hi hs3, sq_nonneg s₃]
      · have hmul : (-4 * s₁ ^ 3 + 18 * s₁ * s₂) * s₃ ≤ -148 * s₃ := by
          nlinarith only [hc_lo, hs3]
        nlinarith only [hmul, sq_nonneg (9 * s₃ + 25)]
    have hD_le : idx ^ 2 * dk ≤ 2315 := by linarith [hdiscr, hprod_le, hs2_cb, hlin_s3]
    have h21 : 21 * idx ^ 2 ≤ idx ^ 2 * dk := by nlinarith only [hdk_lo, sq_nonneg idx]
    by_contra hgt
    nlinarith only [(by omega : 11 ≤ idx), h21, hD_le]
  obtain ⟨i, hi_eq⟩ : ∃ i : Fin 20, (i : ℤ) - 11 = s₃ :=
    ⟨⟨(s₃ + 11).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨j, hj_eq⟩ : ∃ j : Fin 10, (j : ℤ) + 1 = idx :=
    ⟨⟨(idx - 1).toNat, by omega⟩, by simp only; omega⟩
  have hchk := cubicCandidateCheck_true hs₁0 hs₁1 hs₂_lo hs₂_nonpos i j
  rw [hi_eq, hj_eq] at hchk
  unfold cubicCandidateCheck at hchk
  dsimp only at hchk
  have hdiv : (idx ^ 2 * dk) / idx ^ 2 = dk :=
    Int.mul_ediv_cancel_left dk (pow_ne_zero 2 (by omega))
  have hrem : (idx ^ 2 * dk) % idx ^ 2 = 0 := Int.mul_emod_right _ _
  rw [hdiscr, hdiv, hrem] at hchk
  have hcond :
      (decide (0 < idx ^ 2 * dk) && ((0 : ℤ) == 0) && decide (21 ≤ dk) && decide (dk ≤ 48) &&
        (dk % 4 == 0 || dk % 4 == 1) && decide (0 < s₁ ^ 2 - 3 * s₂) &&
        decide ((1936 * (s₁ ^ 2 - 3 * s₂)) ^ 2 < 6755 ^ 2 * dk) &&
        ((-2 : ℤ) ^ 3 - s₁ * (-2) ^ 2 + s₂ * (-2) - s₃ != 0) &&
        ((-1 : ℤ) ^ 3 - s₁ * (-1) ^ 2 + s₂ * (-1) - s₃ != 0) &&
        (s₃ != 0) && ((1 : ℤ) ^ 3 - s₁ + s₂ - s₃ != 0) &&
        ((2 : ℤ) ^ 3 - s₁ * 2 ^ 2 + s₂ * 2 - s₃ != 0)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD_pos, trivial⟩, hdk_lo⟩, hdk_hi⟩, hmod⟩, hp_pos⟩, hp_hi⟩, hroot (-2)⟩,
      hroot (-1)⟩, fun hs3 ↦ hroot 0 (by simp [hs3])⟩, by simpa using hroot 1⟩, hroot 2⟩
  rw [hcond] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  obtain ⟨rfl, hcases⟩ := hchk
  refine ⟨rfl, ?_⟩
  rcases hcases with ((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
      ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

private lemma not_two_dvd_index_of_X_cube_sub_four_X_pm_two {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {c : ℤ} (hc : c = 2 ∨ c = -2)
    (hmin : minpoly ℤ θ.1 = X ^ 3 - 4 * X + C c) : ¬2 ∣ θ.index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : Unit → (ZMod 2)[X] := fun _ ↦ X
  let e : Unit → ℕ := fun _ ↦ 3
  let Φ : Unit → ℤ[X] := fun _ ↦ X
  let H : ℤ[X] := -2 * X + C (c / 2)
  have hH : C (2 : ℤ) * H = minpoly ℤ θ.1 - ∏ i : Unit, Φ i ^ e i := by
    rw [hmin, Finset.univ_unique, Finset.prod_singleton]; dsimp [Φ, e, H]
    rcases hc with rfl | rfl <;> (norm_num; ring)
  rw [θ.not_dvd_index_iff (fun _ ↦ Polynomial.irreducible_X) (fun _ ↦ monic_X)
    (Function.injective_of_subsingleton φ) (fun _ ↦ by decide) (fun _ ↦ by simp [Φ]) hH]
  refine fun _ ↦ Or.inr fun hdvd ↦ ?_
  have hev0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (Polynomial.eval_X (x := 0))
  have hevH : Polynomial.eval (0 : ZMod 2) (H.map (Int.castRingHom (ZMod 2))) ≠ 0 := by
    rcases hc with rfl | rfl <;> simp [H]
  exact hevH hev0

private lemma eval_one_zmod2_X_sq_sub_three_X_add_one_ne_zero :
    Polynomial.eval (1 : ZMod 2)
      ((X ^ 2 - 3 * X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) ≠ 0 := by
  simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_one,
    Polynomial.eval₂_ofNat]
  decide

private lemma not_two_dvd_index_of_X_cube_sub_X_sq_sub_three_X_add_one {K : Type*} [Field K]
    [NumberField K] (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = X ^ 3 - X ^ 2 - 3 * X + 1) : ¬2 ∣ θ.index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH : C (2 : ℤ) * (X ^ 2 - 3 * X + 1 : ℤ[X]) =
      minpoly ℤ θ.1 - ∏ _i : Unit, (X - 1 : ℤ[X]) ^ 3 := by
    rw [hmin, Finset.univ_unique, Finset.prod_singleton]; simp only [C_ofNat]; ring
  rw [θ.not_dvd_index_iff (φ := fun _ : Unit ↦ (X - 1 : (ZMod 2)[X]))
    (fun _ ↦ by simpa using Polynomial.irreducible_X_sub_C (1 : ZMod 2))
    (fun _ ↦ by simpa using Polynomial.monic_X_sub_C (1 : ZMod 2))
    (Function.injective_of_subsingleton _) (fun _ ↦ by decide) (fun _ ↦ by simp) hH]
  exact fun _ ↦ Or.inr fun hdvd ↦ eval_one_zmod2_X_sq_sub_three_X_add_one_ne_zero
    (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp))

/-- **Minimal discriminant of a totally real cubic number field**: every totally real number field
$K$ of degree $3$ over $\mathbb{Q}$ satisfies $49 \le \Delta_K$. -/
theorem fortyNine_le_discr_of_isTotallyReal_of_finrank_eq_three (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] (hK : Module.finrank ℚ K = 3) :
    49 ≤ NumberField.discr K := by
  by_contra hlt49
  push Not at hlt49
  have hge21 := twentyOne_le_discr_of_isTotallyReal_of_finrank_eq_three K hK
  have hle48 : NumberField.discr K ≤ 48 := by omega
  have hmod := TauCeti.NumberField.discr_emod_four_eq_zero_or_one K
  obtain ⟨α, hα_ne, htr_nonneg, htr_lt, hquad⟩ := exists_cubic_short_integer K hK
  set x : Fin 3 → ℝ := minkowskiEmbedding K hK (α : K)
  have hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤ :=
    adjoin_eq_top_of_trace_abs_lt_three K hK hα_ne (abs_lt.mpr ⟨by linarith, by linarith⟩)
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨α, hgen⟩
  have hdeg_rat : (minpoly ℚ (α : K)).natDegree = 3 := by
    rw [show (α : K) = θ.powerBasis.gen from θ.powerBasis_gen.symm,
      θ.powerBasis.natDegree_minpoly, ← θ.powerBasis.finrank, hK]
  have hdeg_int : (minpoly ℤ α).natDegree = 3 := by
    rw [← (minpoly.monic α.isIntegral).natDegree_map (algebraMap ℤ ℚ),
      ← NumberField.RingOfIntegers.minpoly_rat_coe α, hdeg_rat]
  obtain ⟨s₁, s₂, s₃, hmin⟩ := eq_cubic_vieta_form (minpoly.monic α.isIntegral) hdeg_int
  have hdistinct : ∀ {i j : Fin 3}, i ≠ j → x i ≠ x j := fun {i j} hij hxij ↦ by
    let wi := (realPlaceEquiv K hK).symm i
    let wj := (realPlaceEquiv K hK).symm j
    have halg : (embedding_of_isReal wi.2).toRatAlgHom = (embedding_of_isReal wj.2).toRatAlgHom :=
      AlgHom.ext_of_adjoin_eq_top hgen
        (by rintro _ rfl; simpa [wi, wj, x, minkowskiEmbedding_apply] using hxij)
    have hemb : embedding wi.1 = embedding wj.1 := by
      ext z; rw [← embedding_of_isReal_apply wi.2 z, ← embedding_of_isReal_apply wj.2 z]
      exact congrArg Complex.ofReal (congr($halg z))
    exact hij ((realPlaceEquiv K hK).symm.injective
      (Subtype.ext (by rw [← mk_embedding wi.1, ← mk_embedding wj.1, hemb])))
  have hroot_x (i : Fin 3) :
      (x i) ^ 3 - (s₁ : ℝ) * (x i) ^ 2 + (s₂ : ℝ) * (x i) - (s₃ : ℝ) = 0 := by
    have haev := minpoly.aeval ℤ α; rw [hmin] at haev
    simpa [x] using congrArg (fun u : 𝓞 K ↦ minkowskiEmbedding K hK (u : K) i) haev
  obtain ⟨hs₁R, hs₂R, _⟩ := vieta_of_three_distinct_real_roots
    (hdistinct (by decide)) (hdistinct (by decide)) (hdistinct (by decide))
    (hroot_x 0) (hroot_x 1) (hroot_x 2)
  have hs₁0 : 0 ≤ s₁ := by exact_mod_cast (hs₁R ▸ htr_nonneg : (0 : ℝ) ≤ (s₁ : ℝ))
  have hs₁1 : s₁ ≤ 1 := by
    have : s₁ < 2 := by exact_mod_cast (by linarith : (s₁ : ℝ) < 2)
    omega
  have hp_id : 4 * ((s₁ : ℝ) ^ 2 - 3 * (s₂ : ℝ)) =
      3 * (x 0 - x 1) ^ 2 + (x 0 + x 1 - 2 * x 2) ^ 2 := by rw [hs₁R, hs₂R]; ring
  have hp_pos_R : (0 : ℝ) < 4 * ((s₁ : ℝ) ^ 2 - 3 * (s₂ : ℝ)) := by
    rw [hp_id]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (hdistinct (by decide : (0 : Fin 3) ≠ 1))),
      sq_nonneg (x 0 + x 1 - 2 * x 2)]
  have hp_pos : 0 < s₁ ^ 2 - 3 * s₂ := by
    exact_mod_cast (by push_cast; linarith : (0 : ℝ) < ((s₁ ^ 2 - 3 * s₂ : ℤ) : ℝ))
  have hp_lt_R : (1936 : ℝ) * ((s₁ : ℝ) ^ 2 - 3 * (s₂ : ℝ)) <
      6755 * Real.sqrt (NumberField.discr K : ℝ) := by linarith
  have hΔ_pos : (0 : ℝ) < NumberField.discr K := Int.cast_pos.mpr (discr_pos_of_isTotallyReal K)
  have hp_hi : (1936 * (s₁ ^ 2 - 3 * s₂)) ^ 2 < 6755 ^ 2 * NumberField.discr K := by
    have hsq : ((1936 : ℝ) * ((s₁ : ℝ) ^ 2 - 3 * (s₂ : ℝ))) ^ 2 <
        (6755 * Real.sqrt (NumberField.discr K : ℝ)) ^ 2 := by
      refine sq_lt_sq.mpr ?_
      rw [abs_of_pos (by exact_mod_cast mul_pos (by decide : (0 : ℤ) < 1936) hp_pos),
        abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hΔ_pos))]
      exact hp_lt_R
    rw [mul_pow, mul_pow, Real.sq_sqrt hΔ_pos.le] at hsq
    exact_mod_cast (by push_cast; linarith :
      (((1936 * (s₁ ^ 2 - 3 * s₂)) ^ 2 : ℤ) : ℝ) < ((6755 ^ 2 * NumberField.discr K : ℤ) : ℝ))
  have hno_int_root (z : ℤ) : z ^ 3 - s₁ * z ^ 2 + s₂ * z - s₃ ≠ 0 := fun hz0 ↦ by
    have hq_root : Polynomial.IsRoot (minpoly ℚ (α : K)) (z : ℚ) := by
      rw [NumberField.RingOfIntegers.minpoly_rat_coe α, hmin]
      simp only [IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [eq_intCast]; exact_mod_cast hz0
    have hsymm := (Polynomial.irreducible_X_sub_C (z : ℚ)).dvd_symm
      (minpoly.irreducible (IsIntegral.of_finite ℚ (α : K))) (Polynomial.dvd_iff_isRoot.mpr hq_root)
    have hle := Polynomial.natDegree_le_of_dvd hsymm (Polynomial.X_sub_C_ne_zero (z : ℚ))
    rw [hdeg_rat, Polynomial.natDegree_X_sub_C] at hle; omega
  have hidx_eq := θ.discr_minpoly_eq_index_sq_mul_discr
  rw [show θ.1 = α from rfl, hmin, discr_cubic_vieta_form] at hidx_eq
  obtain ⟨hdk37, hcases⟩ := classify_cubic_candidates hge21 hle48 hmod
    (by exact_mod_cast θ.index_pos) hs₁0 hs₁1 hp_pos hp_hi hidx_eq hno_int_root
  rcases hcases with ⟨rfl, rfl, rfl, hidx⟩ | ⟨rfl, rfl, rfl, hidx⟩ |
      ⟨rfl, rfl, rfl, hidx⟩ | ⟨rfl, rfl, rfl, _⟩
  · exact not_two_dvd_index_of_X_cube_sub_four_X_pm_two θ (Or.inl rfl)
      (by change minpoly ℤ α = _; rw [hmin]; simp; ring) ⟨1, by omega⟩
  · exact not_two_dvd_index_of_X_cube_sub_four_X_pm_two θ (Or.inr rfl)
      (by change minpoly ℤ α = _; rw [hmin]; simp; ring) ⟨1, by omega⟩
  · exact not_two_dvd_index_of_X_cube_sub_X_sq_sub_three_X_add_one θ
      (by change minpoly ℤ α = _; rw [hmin]; simp; ring) ⟨1, by omega⟩
  · have hα_cub : (α : K) ^ 3 - (α : K) ^ 2 - 5 * (α : K) + 1 = 0 := by
      have haev := congrArg (algebraMap (𝓞 K) K) (minpoly.aeval ℤ α)
      rw [hmin] at haev
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, aeval_X, map_one, map_neg,
        map_ofNat, Int.reduceNeg] at haev
      linear_combination haev
    set γK : K := ((α : K) ^ 2 - 3) / 2
    have hγ_cub : γK ^ 3 - γK ^ 2 - 3 * γK + 1 = 0 := by
      dsimp [γK]; linear_combination ((α : K) ^ 3 + (α : K) ^ 2 - 5 * (α : K) - 1) / 8 * hα_cub
    have hγ_rec : γK ^ 2 - 2 = (α : K) := by
      dsimp [γK]; linear_combination ((α : K) + 1) / 4 * hα_cub
    have hmonP : (X ^ 3 - X ^ 2 - 3 * X + 1 : ℤ[X]).Monic := by
      rw [show (X ^ 3 - X ^ 2 - 3 * X + 1 : ℤ[X]) = X ^ 3 + (-X ^ 2 - 3 * X + 1) by ring]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    let γ₀ : 𝓞 K := ⟨γK, ⟨X ^ 3 - X ^ 2 - 3 * X + 1, hmonP, by
      simpa [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat]
        using hγ_cub⟩⟩
    have hγ_gen : Algebra.adjoin ℚ ({(γ₀ : K)} : Set K) = ⊤ := by
      rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      change (α : K) ∈ Algebra.adjoin ℚ ({γK} : Set K); rw [← hγ_rec]
      exact sub_mem (pow_mem (Algebra.self_mem_adjoin_singleton ℚ γK) 2)
        (ofNat_mem (Algebra.adjoin ℚ ({γK} : Set K)) 2)
    let ϑ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨γ₀, hγ_gen⟩
    have hdeg_γ : (minpoly ℚ (γ₀ : K)).natDegree = 3 := by
      rw [show (γ₀ : K) = ϑ.powerBasis.gen from ϑ.powerBasis_gen.symm,
        ϑ.powerBasis.natDegree_minpoly, ← ϑ.powerBasis.finrank, hK]
    have hmin_γ_rat : minpoly ℚ (γ₀ : K) = X ^ 3 - X ^ 2 - 3 * X + 1 := by
      have hmonQ : (X ^ 3 - X ^ 2 - 3 * X + 1 : ℚ[X]).Monic := by
        rw [show (X ^ 3 - X ^ 2 - 3 * X + 1 : ℚ[X]) = X ^ 3 + (-X ^ 2 - 3 * X + 1) by ring]
        exact Polynomial.monic_X_pow_add (by compute_degree!)
      have hdvd : minpoly ℚ (γ₀ : K) ∣ (X ^ 3 - X ^ 2 - 3 * X + 1 : ℚ[X]) :=
        minpoly.dvd ℚ γK (by simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using hγ_cub)
      have hdegQ : (X ^ 3 - X ^ 2 - 3 * X + 1 : ℚ[X]).natDegree = 3 := by compute_degree!
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (IsIntegral.of_finite ℚ (γ₀ : K))) hmonQ hdvd (by omega)).symm
    have hmin_γ_int : minpoly ℤ ϑ.1 = X ^ 3 - X ^ 2 - 3 * X + 1 := by
      apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
      rw [← NumberField.RingOfIntegers.minpoly_rat_coe ϑ.1, hmin_γ_rat]
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_ofNat]
    have hdiscr_γ : (minpoly ℤ ϑ.1).discr = 148 := by
      rw [hmin_γ_int, show (X ^ 3 - X ^ 2 - 3 * X + 1 : ℤ[X]) =
        X ^ 3 - C 1 * X ^ 2 + C (-3) * X - C (-1) by simp; ring, discr_cubic_vieta_form]
      norm_num
    have hidx_γ := ϑ.discr_minpoly_eq_index_sq_mul_discr
    rw [hdiscr_γ, hdk37] at hidx_γ
    have hpos_γ : 0 < ϑ.index := ϑ.index_pos
    have hle_γ : ϑ.index ≤ 3 := by
      by_contra hgt; nlinarith [(by omega : (4 : ℤ) ≤ ϑ.index), sq_nonneg ((ϑ.index : ℤ) - 4)]
    exact not_two_dvd_index_of_X_cube_sub_X_sq_sub_three_X_add_one ϑ hmin_γ_int
      ⟨1, by interval_cases ϑ.index <;> omega⟩

/-- **Minimal totally real cubic discriminant**: `minTotallyRealDiscr 3 = 49`, attained by
`cubicSevenField = ℚ(2 cos(2π/7))`. -/
@[simp]
theorem minTotallyRealDiscr_three : minTotallyRealDiscr 3 = 49 := by
  apply le_antisymm minTotallyRealDiscr_three_le
  have hmem := minTotallyRealDiscr_mem (d := 3) (by decide)
  rw [mem_totallyRealDiscrSet_iff] at hmem
  obtain ⟨E, _, _, hdeg, hdiscr⟩ := hmem
  have h49 := fortyNine_le_discr_of_isTotallyReal_of_finrank_eq_three E hdeg
  omega

/-- **Three-dimensional Gowers lattice constant**: $c_3 = 1 / 7$. -/
theorem gowersLatticeConstant_three : gowersLatticeConstant 3 = 1 / 7 := by
  rw [gowersLatticeConstant_eq_one_div_sqrt, minTotallyRealDiscr_three,
    show ((49 : ℕ) : ℝ) = (7 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Every positive constant $0 < c < 1 / \sqrt{5}$ is asymptotically admissible in Gowers'
two-dimensional question. -/
theorem isAsymptoticallyGowersAdmissible_two_of_lt_one_div_sqrt_five {c : ℝ} (hc0 : 0 < c)
    (hc : c < 1 / Real.sqrt 5) :
    IsAsymptoticallyGowersAdmissible 2 c := by
  rw [← gowersLatticeConstant_two] at hc
  exact isAsymptoticallyGowersAdmissible_of_lt_gowersLatticeConstant (by decide) hc0 hc

/-- Every positive constant $0 < c < 1 / 7$ is asymptotically admissible in Gowers'
three-dimensional question. -/
theorem isAsymptoticallyGowersAdmissible_three_of_lt_one_div_seven {c : ℝ} (hc0 : 0 < c)
    (hc : c < 1 / 7) :
    IsAsymptoticallyGowersAdmissible 3 c := by
  rw [← gowersLatticeConstant_three] at hc
  exact isAsymptoticallyGowersAdmissible_of_lt_gowersLatticeConstant (by decide) hc0 hc

end CubicMinimalDiscr

end Papers.arxiv_2607_27780
