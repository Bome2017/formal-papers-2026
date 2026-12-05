module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Papers.arxiv_2611_23097.CompactProbes
public import Papers.arxiv_2611_23097.GramCongruence

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Quotient

/-!
# Euclidean-Space Probes, Upper Banach Density, and Periodic Reduction

Formalization of Section 4 (`\label{sec:euclidean}`) of `main.tex`
(`arXiv:2611.23097v1`): the Euclidean rigid motion group $E(n) = O(n) \ltimes \mathbb{R}^n$,
upper Banach density $\overline{d}(A)$ and independence density $m_{\mathcal{P}}(\mathbb{R}^n)$,
periodic sets on lattice quotient tori $\mathbb{T}_L = \mathbb{R}^n / L$ with normalized Haar
probability measure $m_L$, the periodic probe bound, the periodic reduction lemma under bounded
forbidden diameter, and the Euclidean probe bound.

## Main declarations

- **Euclidean rigid motion group $E(n)$**: `EuclideanGeometry.EuclideanMotion`,
  `EuclideanGeometry.EuclideanMotion.isPretransitive`,
  `EuclideanGeometry.EuclideanMotion.isometry_smul`,
  `EuclideanGeometry.EuclideanMotion.probeLPVal_eq_of_mem`.
- **Upper Banach density & independence density**: `MeasureTheory.unitBox`,
  `MeasureTheory.boxDensity`, `MeasureTheory.upperBanachDensity`,
  `MeasureTheory.upperBanachDensity_nonneg`, `MeasureTheory.upperBanachDensity_le_one`,
  `MeasureTheory.upperBanachDensity_mono`, `MeasureTheory.upperBanachDensity_congr`,
  `MeasureTheory.euclideanIndepDensity`, `MeasureTheory.euclideanIndepDensity_nonneg`,
  `MeasureTheory.euclideanIndepDensity_le_one`, `MeasureTheory.euclideanIndepDensity_empty`.
- **Lattice quotient torus $\mathbb{T}_L$ & periodic probes**: `MeasureTheory.EuclideanTorus`,
  `MeasureTheory.torusProbMeasure`, `MeasureTheory.torusPhi`, `MeasureTheory.torusProductMeasure`,
  `MeasureTheory.torusExactObsEvent`, `MeasureTheory.torusGammaObs`, `MeasureTheory.torusHitEvent`,
  `MeasureTheory.torusPiHit`, `MeasureTheory.torusPiHit_eq_gammaAgg`,
  `MeasureTheory.torusGammaObs_eq_zero_of_not_independent`,
  `MeasureTheory.torusPiHit_eq_of_congruent`, `MeasureTheory.torusPiHit_singleton_eq_measure`,
  `MeasureTheory.torusGammaObs_isProbeFeasible`, `MeasureTheory.periodic_euclidean_probe_bound`.
- **Periodic reduction & Euclidean probe bound**:
  `MeasureTheory.periodic_reduction_euclidean`, `MeasureTheory.euclideanIndepDensity_le_probeLPVal`.

## Source correspondence

- Section 4 (`\label{sec:euclidean}`):
  - Euclidean isometry group $E(n) = O(n) \ltimes \mathbb{R}^n$:
    `EuclideanGeometry.EuclideanMotion`.
  - Upper Banach density $\overline{d}(A)$ & $m_{\mathcal{P}}(\mathbb{R}^n)$:
    `MeasureTheory.upperBanachDensity`, `MeasureTheory.euclideanIndepDensity`.
  - Quotient torus $\mathbb{T}_L$ & normalized Haar measure $m_L$:
    `MeasureTheory.EuclideanTorus`, `MeasureTheory.torusProbMeasure`.
  - Random periodic placement $\phi_{R,t}(x) = q_L(Rx) + t$ & observation/hit probabilities:
    `MeasureTheory.torusPhi`, `MeasureTheory.torusGammaObs`, `MeasureTheory.torusPiHit`,
    `MeasureTheory.torusPiHit_eq_gammaAgg`,
    `MeasureTheory.torusGammaObs_eq_zero_of_not_independent`,
    `MeasureTheory.torusPiHit_eq_of_congruent`, `MeasureTheory.torusPiHit_singleton_eq_measure`.
  - Periodic probe bound (`\label{prop:periodic-euclidean-bound}`):
    `MeasureTheory.periodic_euclidean_probe_bound`.
  - Periodic reduction (`\label{lem:periodic-reduction-euclidean}`):
    `MeasureTheory.periodic_reduction_euclidean`.
  - Euclidean probe bound (`\label{thm:euclidean-probe-bound}`):
    `MeasureTheory.euclideanIndepDensity_le_probeLPVal`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23097

/-! ### 1. Euclidean Rigid Motion Group $E(n) = O(n) \ltimes \mathbb{R}^n$ -/

namespace EuclideanGeometry

/-- An element of the Euclidean rigid motion group $E(n) = O(n) \ltimes \mathbb{R}^n$,
representing the affine isometry `x ↦ R x + v`. -/
@[ext]
structure EuclideanMotion (n : ℕ) where
  /-- Orthogonal linear part in $O(n)$. -/
  rot : Matrix.orthogonalGroup (Fin n) ℝ
  /-- Translation vector in $\mathbb{R}^n$. -/
  trans : EuclideanSpace ℝ (Fin n)

namespace EuclideanMotion

/-- Action of a Euclidean rigid motion `g` on `x : EuclideanSpace ℝ (Fin n)` by
`g • x = g.rot x + g.trans`. -/
noncomputable instance instSMul (n : ℕ) :
    SMul (EuclideanMotion n) (EuclideanSpace ℝ (Fin n)) where
  smul g x := Matrix.UnitaryGroup.toLinearIsometryEquiv g.rot x + g.trans

/-- Definitional formula for the action of `EuclideanMotion n` on `EuclideanSpace ℝ (Fin n)`. -/
theorem smul_def {n : ℕ} (g : EuclideanMotion n) (x : EuclideanSpace ℝ (Fin n)) :
    g • x = Matrix.UnitaryGroup.toLinearIsometryEquiv g.rot x + g.trans := rfl

@[simp, grind =]
theorem smul_mk {n : ℕ} (R : Matrix.orthogonalGroup (Fin n) ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) :
    (⟨R, v⟩ : EuclideanMotion n) • x =
      Matrix.UnitaryGroup.toLinearIsometryEquiv R x + v := rfl

noncomputable instance instOne (n : ℕ) : One (EuclideanMotion n) where
  one := ⟨1, 0⟩

noncomputable instance instMul (n : ℕ) : Mul (EuclideanMotion n) where
  mul g₁ g₂ :=
    ⟨g₁.rot * g₂.rot,
      Matrix.UnitaryGroup.toLinearIsometryEquiv g₁.rot g₂.trans + g₁.trans⟩

noncomputable instance instInv (n : ℕ) : Inv (EuclideanMotion n) where
  inv g := ⟨g.rot⁻¹, -Matrix.UnitaryGroup.toLinearIsometryEquiv g.rot⁻¹ g.trans⟩

@[simp, grind =]
theorem one_rot (n : ℕ) : (1 : EuclideanMotion n).rot = 1 := rfl

@[simp, grind =]
theorem one_trans (n : ℕ) : (1 : EuclideanMotion n).trans = 0 := rfl

@[simp, grind =]
theorem mul_rot {n : ℕ} (g₁ g₂ : EuclideanMotion n) :
    (g₁ * g₂).rot = g₁.rot * g₂.rot := rfl

@[simp, grind =]
theorem mul_trans {n : ℕ} (g₁ g₂ : EuclideanMotion n) :
    (g₁ * g₂).trans =
      Matrix.UnitaryGroup.toLinearIsometryEquiv g₁.rot g₂.trans + g₁.trans := rfl

@[simp, grind =]
theorem inv_rot {n : ℕ} (g : EuclideanMotion n) : g⁻¹.rot = g.rot⁻¹ := rfl

@[simp, grind =]
theorem inv_trans {n : ℕ} (g : EuclideanMotion n) :
    g⁻¹.trans = -Matrix.UnitaryGroup.toLinearIsometryEquiv g.rot⁻¹ g.trans := rfl

noncomputable instance instGroup (n : ℕ) : Group (EuclideanMotion n) where
  mul_assoc a b c := by
    ext : 1
    · exact mul_assoc a.rot b.rot c.rot
    · simp only [mul_trans, mul_rot, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply,
        map_add]
      abel
  one_mul a := by
    ext : 1
    · exact one_mul a.rot
    · simp
  mul_one a := by
    ext : 1
    · exact mul_one a.rot
    · simp
  inv_mul_cancel a := by
    ext : 1
    · exact inv_mul_cancel a.rot
    · simp only [mul_trans, inv_rot, inv_trans, one_trans]
      exact add_neg_cancel _

noncomputable instance instMulAction (n : ℕ) :
    MulAction (EuclideanMotion n) (EuclideanSpace ℝ (Fin n)) where
  one_smul x := by simp [smul_def]
  mul_smul g₁ g₂ x := by
    simp only [smul_def, mul_rot, mul_trans,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, map_add]
    abel

/-- Every Euclidean rigid motion acts as an isometry on `EuclideanSpace ℝ (Fin n)`. -/
theorem isometry_smul {n : ℕ} (g : EuclideanMotion n) :
    Isometry (g • · : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  simp only [smul_def, dist_add_right]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv g.rot).isometry.dist_eq x y

@[simp, grind =]
theorem dist_smul_eq {n : ℕ} (g : EuclideanMotion n) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (g • x) (g • y) = dist x y :=
  (isometry_smul g).dist_eq x y

/-- The action of `EuclideanMotion n` on `EuclideanSpace ℝ (Fin n)` is transitive. -/
instance isPretransitive (n : ℕ) :
    MulAction.IsPretransitive (EuclideanMotion n) (EuclideanSpace ℝ (Fin n)) where
  exists_smul_eq x y := by
    refine ⟨⟨1, y - x⟩, ?_⟩
    simp [smul_mk]

/-- Base-point invariance of `MeasureTheory.probeLPVal` for Euclidean probes under
`EuclideanMotion n`. -/
theorem probeLPVal_eq_of_mem {n : ℕ} (F : Set (Finset (EuclideanSpace ℝ (Fin n))))
    (X : Finset (EuclideanSpace ℝ (Fin n))) {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X) :
    MeasureTheory.probeLPVal (EuclideanMotion n) F X x₀ =
      MeasureTheory.probeLPVal (EuclideanMotion n) F X x₁ :=
  MeasureTheory.probeLPVal_eq_of_mem F X hx₀ hx₁

end EuclideanMotion

end EuclideanGeometry

/-! ### 2. Upper Banach Density and Euclidean Independence Density -/

namespace MeasureTheory

open Filter Set TopologicalSpace EuclideanGeometry _root_.MeasureTheory

section BanachDensity

/-- Coordinate-aligned closed box `u + [a, b]^n` in `EuclideanSpace ℝ (Fin n)`. -/
private def coordBox (n : ℕ) (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i, x.ofLp i ∈ Set.Icc (a i) (b i)}

private lemma coordBox_eq_preimage (n : ℕ) (a b : Fin n → ℝ) :
    coordBox n a b =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
  ext x
  simp only [coordBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left]

private lemma isCompact_coordBox (n : ℕ) (a b : Fin n → ℝ) : IsCompact (coordBox n a b) := by
  rw [coordBox_eq_preimage]
  have h_comp : IsCompact (Set.univ.pi fun i : Fin n ↦ Set.Icc (a i) (b i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isCompact_preimage.mpr h_comp

private lemma measurableSet_coordBox (n : ℕ) (a b : Fin n → ℝ) :
    MeasurableSet (coordBox n a b) :=
  (isCompact_coordBox n a b).measurableSet

private lemma volume_coordBox (n : ℕ) (a b : Fin n → ℝ) :
    volume (coordBox n a b) = ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  rw [coordBox_eq_preimage]
  have h_meas : MeasurableSet (Set.univ.pi fun i : Fin n ↦ Set.Icc (a i) (b i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage h_meas.nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.volume_Icc]

/-- Closed box `u + [0, T]^n` of side length `T` anchored at `u` in `EuclideanSpace ℝ (Fin n)`. -/
def unitBox (n : ℕ) (T : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i, x.ofLp i ∈ Set.Icc (u.ofLp i) (u.ofLp i + T)}

/-- Definitional characterization of `unitBox`. -/
theorem unitBox_def (n : ℕ) (T : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    unitBox n T u =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ i, x.ofLp i ∈ Set.Icc (u.ofLp i) (u.ofLp i + T)} := rfl

@[simp, grind =]
theorem mem_unitBox {n : ℕ} {T : ℝ} {u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBox n T u ↔ ∀ i, x.ofLp i ∈ Set.Icc (u.ofLp i) (u.ofLp i + T) := Iff.rfl

private lemma unitBox_eq_coordBox (n : ℕ) (T : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    unitBox n T u = coordBox n u.ofLp (fun i ↦ u.ofLp i + T) := rfl

/-- Measurability of `unitBox n T u`. -/
theorem measurableSet_unitBox (n : ℕ) (T : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (unitBox n T u) :=
  measurableSet_coordBox n u.ofLp (fun i ↦ u.ofLp i + T)

/-- Volume of `unitBox n T u` for `0 ≤ T`. -/
theorem volume_unitBox {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : EuclideanSpace ℝ (Fin n)) :
    volume (unitBox n T u) = ENNReal.ofReal (T ^ n) := by
  rw [unitBox_eq_coordBox, volume_coordBox n u.ofLp (fun i ↦ u.ofLp i + T)]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow hT]

/-- Real volume of `unitBox n T u` for `0 ≤ T`. -/
theorem volume_real_unitBox {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : EuclideanSpace ℝ (Fin n)) :
    volume.real (unitBox n T u) = T ^ n := by
  rw [measureReal_def, volume_unitBox hT u, ENNReal.toReal_ofReal (pow_nonneg hT n)]

/-- Density of `A` in the box `unitBox n T u`. -/
noncomputable def boxDensity (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  volume.real (A ∩ unitBox n T u) / T ^ n

/-- Definitional formula for `boxDensity`. -/
theorem boxDensity_def (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    boxDensity n A T u = volume.real (A ∩ unitBox n T u) / T ^ n := rfl

/-- `boxDensity n A T u` is nonnegative for `0 ≤ T`. -/
theorem boxDensity_nonneg {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {T : ℝ} (hT : 0 ≤ T) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ boxDensity n A T u :=
  div_nonneg measureReal_nonneg (pow_nonneg hT n)

/-- `boxDensity n A T u ≤ 1` for `0 < T`. -/
theorem boxDensity_le_one {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {T : ℝ} (hT : 0 < T) (u : EuclideanSpace ℝ (Fin n)) :
    boxDensity n A T u ≤ 1 := by
  rw [boxDensity_def, div_le_one (pow_pos hT n), ← volume_real_unitBox hT.le u]
  refine measureReal_mono inter_subset_right ?_
  rw [volume_unitBox hT.le u]
  exact ENNReal.ofReal_ne_top

private lemma boxDensity_sup_nonneg {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ sSup (Set.range fun u ↦ boxDensity n A T u) := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨u, rfl⟩
  exact boxDensity_nonneg A hT u

private lemma boxDensity_sup_le_one {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {T : ℝ} (hT : 0 < T) :
    sSup (Set.range fun u ↦ boxDensity n A T u) ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨u, rfl⟩
  exact boxDensity_le_one A hT u

/-- Upper Banach density $\overline{d}(A)$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def upperBanachDensity (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Filter.limsup (fun T : ℝ ↦ sSup (Set.range fun u ↦ boxDensity n A T u)) Filter.atTop

/-- Definitional formula for `upperBanachDensity`. -/
theorem upperBanachDensity_def (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    upperBanachDensity n A =
      Filter.limsup (fun T : ℝ ↦ sSup (Set.range fun u ↦ boxDensity n A T u))
        Filter.atTop := rfl

private lemma isBoundedUnder_boxDensity_sup (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun T : ℝ ↦ sSup (Set.range fun u ↦ boxDensity n A T u)) :=
  ⟨1, eventually_atTop.mpr ⟨1, fun _ hT ↦ boxDensity_sup_le_one A (by linarith)⟩⟩

private lemma isCoboundedUnder_boxDensity_sup (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Filter.atTop.IsCoboundedUnder (· ≤ ·)
      (fun T : ℝ ↦ sSup (Set.range fun u ↦ boxDensity n A T u)) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (eventually_atTop.mpr ⟨1, fun _ hT ↦ boxDensity_sup_nonneg A (by linarith)⟩)

/-- `upperBanachDensity n A` is nonnegative. -/
theorem upperBanachDensity_nonneg (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ upperBanachDensity n A := by
  rw [upperBanachDensity_def]
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_boxDensity_sup n A)
  exact (eventually_atTop.mpr
    ⟨1, fun _ hT ↦ boxDensity_sup_nonneg A (by linarith)⟩).frequently

/-- `upperBanachDensity n A` is at most `1`. -/
theorem upperBanachDensity_le_one (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    upperBanachDensity n A ≤ 1 := by
  rw [upperBanachDensity_def]
  refine Filter.limsup_le_of_le (isCoboundedUnder_boxDensity_sup n A) ?_
  exact eventually_atTop.mpr ⟨1, fun _ hT ↦ boxDensity_sup_le_one A (by linarith)⟩

/-- Monotonicity of `upperBanachDensity` under set inclusion. -/
theorem upperBanachDensity_mono {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    upperBanachDensity n A ≤ upperBanachDensity n B := by
  rw [upperBanachDensity_def, upperBanachDensity_def]
  refine Filter.limsup_le_limsup ?_
    (isCoboundedUnder_boxDensity_sup n A) (isBoundedUnder_boxDensity_sup n B)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  dsimp only
  refine le_trans ?_ (le_csSup ⟨1, ?_⟩ ⟨u, rfl⟩)
  · dsimp only
    rw [boxDensity_def, boxDensity_def]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hT.le n)
    refine measureReal_mono (inter_subset_inter_left (unitBox n T u) hAB) ?_
    refine ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) ?_)
    rw [volume_unitBox hT.le u]
    exact ENNReal.ofReal_lt_top
  · rintro _ ⟨v, rfl⟩
    exact boxDensity_le_one B hT v

/-- Congruence of `upperBanachDensity` under `volume`-almost-everywhere equality. -/
theorem upperBanachDensity_congr {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A =ᵐ[volume] B) :
    upperBanachDensity n A = upperBanachDensity n B := by
  rw [upperBanachDensity_def, upperBanachDensity_def]
  refine Filter.limsup_congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
  congr 1
  ext r
  have h_eq : ∀ u, boxDensity n A T u = boxDensity n B T u := fun u ↦ by
    rw [boxDensity_def, boxDensity_def, measureReal_congr (hAB.inter .rfl)]
  simp_rw [h_eq]

/-- Euclidean independence density $m_{\mathcal{P}}(\mathbb{R}^n)$: supremum of
`upperBanachDensity n A` over Lebesgue-measurable (`NullMeasurableSet A volume`)
`F`-independent sets `A`. -/
noncomputable def euclideanIndepDensity {n : ℕ}
    (F : Set (Finset (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  sSup {upperBanachDensity n A |
    (A : Set (EuclideanSpace ℝ (Fin n))) (_ : NullMeasurableSet A volume)
    (_ : IsFamilyIndependent F A)}

/-- Definitional formula for `euclideanIndepDensity`. -/
theorem euclideanIndepDensity_def {n : ℕ}
    (F : Set (Finset (EuclideanSpace ℝ (Fin n)))) :
    euclideanIndepDensity F =
      sSup {upperBanachDensity n A |
        (A : Set (EuclideanSpace ℝ (Fin n))) (_ : NullMeasurableSet A volume)
        (_ : IsFamilyIndependent F A)} := rfl

/-- `euclideanIndepDensity F` is nonnegative. -/
theorem euclideanIndepDensity_nonneg {n : ℕ}
    (F : Set (Finset (EuclideanSpace ℝ (Fin n)))) :
    0 ≤ euclideanIndepDensity F := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨A, _, _, rfl⟩
  exact upperBanachDensity_nonneg n A

/-- `euclideanIndepDensity F` is at most `1`. -/
theorem euclideanIndepDensity_le_one {n : ℕ}
    (F : Set (Finset (EuclideanSpace ℝ (Fin n)))) :
    euclideanIndepDensity F ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨A, _, _, rfl⟩
  exact upperBanachDensity_le_one n A

/-- Lower bound on `euclideanIndepDensity F` from any null-measurable `F`-independent set. -/
theorem le_euclideanIndepDensity {n : ℕ}
    (F : Set (Finset (EuclideanSpace ℝ (Fin n))))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_null : NullMeasurableSet A volume)
    (hA_indep : IsFamilyIndependent F A) :
    upperBanachDensity n A ≤ euclideanIndepDensity F := by
  refine le_csSup ⟨1, ?_⟩ ⟨A, hA_null, hA_indep, rfl⟩
  rintro _ ⟨B, _, _, rfl⟩
  exact upperBanachDensity_le_one n B

/-- Upper Banach density of `Set.univ` is `1`. -/
theorem upperBanachDensity_univ (n : ℕ) : upperBanachDensity n Set.univ = 1 := by
  refine le_antisymm (upperBanachDensity_le_one n Set.univ) ?_
  rw [upperBanachDensity_def]
  refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_boxDensity_sup n Set.univ)
  refine (eventually_gt_atTop (0 : ℝ)).frequently.mono fun T hT ↦ ?_
  have h_one : boxDensity n Set.univ T 0 = 1 := by
    rw [boxDensity_def, Set.univ_inter, volume_real_unitBox hT.le 0,
      div_self (pow_pos hT n).ne']
  rw [← h_one]
  refine le_csSup ⟨1, ?_⟩ ⟨0, rfl⟩
  rintro _ ⟨u, rfl⟩
  exact boxDensity_le_one Set.univ hT u

/-- Benchmark sanity check: for the empty forbidden family, `euclideanIndepDensity ∅ = 1`. -/
theorem euclideanIndepDensity_empty (n : ℕ) :
    euclideanIndepDensity (∅ : Set (Finset (EuclideanSpace ℝ (Fin n)))) = 1 := by
  refine le_antisymm (euclideanIndepDensity_le_one _) ?_
  rw [← upperBanachDensity_univ n]
  exact le_euclideanIndepDensity _ MeasurableSet.univ.nullMeasurableSet (by simp)

end BanachDensity

/-! ### 3. Lattice Quotient Torus $\mathbb{T}_L$ and Periodic Euclidean Probe Bound -/

section LatticeTorus

open scoped Pointwise

/-- Quotient torus $\mathbb{T}_L = \mathbb{R}^n / L$ associated with a `ℤ`-submodule
`L ⊆ EuclideanSpace ℝ (Fin n)`. -/
abbrev EuclideanTorus {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
  EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup

section TorusInstances

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))

private lemma isClosed_lattice_coe [DiscreteTopology L] :
    IsClosed (L.toAddSubgroup : Set (EuclideanSpace ℝ (Fin n))) :=
  @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ L.toAddSubgroup
    (inferInstanceAs (DiscreteTopology L))

instance instT2SpaceEuclideanTorus [DiscreteTopology L] : T2Space (EuclideanTorus L) := by
  have : IsClosed (L.toAddSubgroup : Set (EuclideanSpace ℝ (Fin n))) :=
    isClosed_lattice_coe L
  exact inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup))

instance instCompactSpaceEuclideanTorus [DiscreteTopology L] [IsZLattice ℝ L] :
    CompactSpace (EuclideanTorus L) := by
  refine ⟨?_⟩
  have h_range : Set.range (QuotientAddGroup.mk : EuclideanSpace ℝ (Fin n) → EuclideanTorus L) =
      Set.univ :=
    Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective
  rw [← h_range]
  refine IsZLattice.isCompact_range_of_periodic L QuotientAddGroup.mk
    QuotientAddGroup.continuous_mk fun z w hw ↦ ?_
  exact QuotientAddGroup.eq.mpr (by simpa [sub_eq_add_neg] using L.toAddSubgroup.neg_mem hw)

instance instSecondCountableTopologyEuclideanTorus :
    SecondCountableTopology (EuclideanTorus L) :=
  inferInstance

instance instBorelSpaceEuclideanTorus [DiscreteTopology L] :
    BorelSpace (EuclideanTorus L) :=
  QuotientAddGroup.borelSpace

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- Normalized Haar probability measure $m_L$ on the quotient torus `EuclideanTorus L`. -/
noncomputable def torusProbMeasure : Measure (EuclideanTorus L) :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts (EuclideanTorus L))

/-- Definitional formula for `torusProbMeasure`. -/
theorem torusProbMeasure_def :
    torusProbMeasure L = Measure.addHaarMeasure (⊤ : PositiveCompacts (EuclideanTorus L)) := rfl

instance instIsAddHaarMeasureTorusProbMeasure :
    Measure.IsAddHaarMeasure (torusProbMeasure L) := by
  rw [torusProbMeasure_def]
  infer_instance

instance instIsAddLeftInvariantTorusProbMeasure :
    Measure.IsAddLeftInvariant (torusProbMeasure L) := by
  rw [torusProbMeasure_def]
  infer_instance

instance instIsProbabilityMeasureTorusProbMeasure :
    IsProbabilityMeasure (torusProbMeasure L) where
  measure_univ := by
    rw [torusProbMeasure_def]
    simpa using Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (EuclideanTorus L)))

instance instIsAddRightInvariantTorusProbMeasure :
    Measure.IsAddRightInvariant (torusProbMeasure L) :=
  Measure.isAddRightInvariant_of_isAddHaarMeasure_of_isFiniteMeasure (torusProbMeasure L)

/-- Right translation on `EuclideanTorus L` preserves `torusProbMeasure L`. -/
theorem measurePreserving_add_right_torusProbMeasure (t : EuclideanTorus L) :
    MeasurePreserving (· + t) (torusProbMeasure L) (torusProbMeasure L) :=
  measurePreserving_add_right (torusProbMeasure L) t

/-- Left translation on `EuclideanTorus L` preserves `torusProbMeasure L`. -/
theorem measurePreserving_add_left_torusProbMeasure (t : EuclideanTorus L) :
    MeasurePreserving (t + ·) (torusProbMeasure L) (torusProbMeasure L) :=
  measurePreserving_add_left (torusProbMeasure L) t

private lemma isAddFundamentalDomain_op_chooseBasis :
    IsAddFundamentalDomain L.toAddSubgroup.op
      (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)) volume := by
  have h_orig : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)) volume :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume
  refine IsAddFundamentalDomain.mk' h_orig.nullMeasurableSet fun x ↦ ?_
  obtain ⟨l, hl, h_uniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain
    ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ) x
  have hl_mem : (l : EuclideanSpace ℝ (Fin n)) ∈ L.toAddSubgroup := by
    have h_span : (Submodule.span ℤ
        (Set.range ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)) :
        Set (EuclideanSpace ℝ (Fin n))) = (L : Set (EuclideanSpace ℝ (Fin n))) :=
      congrArg SetLike.coe ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ)
    exact SetLike.mem_coe.mp (h_span ▸ (l.2 : (l : EuclideanSpace ℝ (Fin n)) ∈ _))
  refine ⟨⟨AddOpposite.op (l : EuclideanSpace ℝ (Fin n)),
      AddSubgroup.mem_op.mpr hl_mem⟩, ?_, ?_⟩
  · have h_vadd : (⟨AddOpposite.op (l : EuclideanSpace ℝ (Fin n)),
        AddSubgroup.mem_op.mpr hl_mem⟩ : L.toAddSubgroup.op) +ᵥ x = l +ᵥ x :=
      add_comm x (l : EuclideanSpace ℝ (Fin n))
    dsimp only
    rw [h_vadd]
    exact hl
  · intro l' hl'
    have hl'_mem : l'.1.unop ∈ Submodule.span ℤ
        (Set.range ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)) := by
      have h_span : (L : Set (EuclideanSpace ℝ (Fin n))) =
          (Submodule.span ℤ
            (Set.range ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)) :
            Set (EuclideanSpace ℝ (Fin n))) :=
        congrArg SetLike.coe ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ).symm
      exact SetLike.mem_coe.mp
        (h_span ▸ (l'.2 : l'.1.unop ∈ (L : Set (EuclideanSpace ℝ (Fin n)))))
    have hl'_vadd : (⟨l'.1.unop, hl'_mem⟩ : Submodule.span ℤ
        (Set.range ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ))) +ᵥ x ∈
        ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ) := by
      have h_vadd : (⟨l'.1.unop, hl'_mem⟩ : Submodule.span ℤ
          (Set.range ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ))) +ᵥ x = l' +ᵥ x :=
        add_comm (l'.1.unop) x
      rw [h_vadd]
      exact hl'
    have h_eq := congrArg Subtype.val (h_uniq ⟨l'.1.unop, hl'_mem⟩ hl'_vadd)
    ext1
    exact AddOpposite.unop_injective h_eq

private lemma addQuotientMeasureEqMeasurePreimage_covolume :
    AddQuotientMeasureEqMeasurePreimage volume
      (ENNReal.ofReal (ZLattice.covolume L volume) • torusProbMeasure L) := by
  let 𝓕 := ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)
  have h𝓕 : IsAddFundamentalDomain L.toAddSubgroup.op 𝓕 volume :=
    isAddFundamentalDomain_op_chooseBasis L
  have h_cnt : Countable L := inferInstance
  have h_cnt_op : Countable L.toAddSubgroup.op :=
    Function.Injective.countable (f := fun l : L.toAddSubgroup.op ↦ (⟨l.1.unop, l.2⟩ : L))
      fun a b h ↦ by
        ext1
        exact AddOpposite.unop_injective (congrArg Subtype.val h)
  have h_has : HasAddFundamentalDomain L.toAddSubgroup.op (EuclideanSpace ℝ (Fin n)) volume :=
    ⟨𝓕, h𝓕⟩
  have h_cov :
      _root_.MeasureTheory.addCovolume L.toAddSubgroup.op (EuclideanSpace ℝ (Fin n)) volume =
        ENNReal.ofReal (ZLattice.covolume L volume) := by
    rw [h𝓕.covolume_eq_volume volume]
    have h_orig : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume :=
      ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume h_orig,
      measureReal_def, ENNReal.ofReal_toReal]
    exact (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  have h_fin :
      IsFiniteMeasure (ENNReal.ofReal (ZLattice.covolume L volume) • torusProbMeasure L) :=
    ⟨by simp⟩
  refine _root_.MeasureTheory.leftInvariantIsAddQuotientMeasureEqMeasurePreimage
    (ν := volume) (μ := ENNReal.ofReal (ZLattice.covolume L volume) • torusProbMeasure L) ?_
  simp [h_cov]

/-- Exact measure of `q_L '' K` for a compact set `K ⊆ EuclideanSpace ℝ (Fin n)` on which
the quotient map `q_L` is injective:
`(torusProbMeasure L).real (q_L '' K) = volume.real K / ZLattice.covolume L volume`. -/
theorem torusProbMeasure_real_image_eq_div_covolume {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K)
    (hK_inj : Set.InjOn (QuotientAddGroup.mk : EuclideanSpace ℝ (Fin n) → EuclideanTorus L) K) :
    (torusProbMeasure L).real (QuotientAddGroup.mk '' K) =
      volume.real K / ZLattice.covolume L volume := by
  have h_aq : AddQuotientMeasureEqMeasurePreimage volume
      (ENNReal.ofReal (ZLattice.covolume L volume) • torusProbMeasure L) :=
    addQuotientMeasureEqMeasurePreimage_covolume L
  let 𝓕 := ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)
  have h𝓕_op : IsAddFundamentalDomain L.toAddSubgroup.op 𝓕 volume :=
    isAddFundamentalDomain_op_chooseBasis L
  have h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume
  have h_cnt : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  let q : EuclideanSpace ℝ (Fin n) → EuclideanTorus L := QuotientAddGroup.mk
  have h_img_comp : IsCompact (q '' K) := hK_comp.image QuotientAddGroup.continuous_mk
  have h_img_meas : MeasurableSet (q '' K) := h_img_comp.measurableSet
  have h_proj := h𝓕_op.addProjection_respects_measure_apply
    (ENNReal.ofReal (ZLattice.covolume L volume) • torusProbMeasure L) h_img_meas
  have h_mk_eq :
      (@Quotient.mk (EuclideanSpace ℝ (Fin n))
        (AddAction.orbitRel L.toAddSubgroup.op (EuclideanSpace ℝ (Fin n))) :
        EuclideanSpace ℝ (Fin n) → EuclideanTorus L) = q := rfl
  rw [h_mk_eq] at h_proj
  have h_pre : (q ⁻¹' (q '' K)) = ⋃ l : L.toAddSubgroup, (l +ᵥ K) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, hkq⟩
      have h_sub : x - k ∈ L.toAddSubgroup := by
        rw [sub_eq_neg_add]
        exact QuotientAddGroup.eq.mp hkq
      refine ⟨⟨x - k, h_sub⟩, k, hk, ?_⟩
      change (x - k) + k = x
      abel
    · rintro ⟨l, k, hk, rfl⟩
      refine ⟨k, hk, ?_⟩
      change q k = q ((l : EuclideanSpace ℝ (Fin n)) + k)
      exact QuotientAddGroup.eq.mpr (by
        change -k + ((l : EuclideanSpace ℝ (Fin n)) + k) ∈ L.toAddSubgroup
        rw [add_comm (l : EuclideanSpace ℝ (Fin n)) k, neg_add_cancel_left]
        exact l.2)
  have h_disj :
      Pairwise (Function.onFun Disjoint fun l : L.toAddSubgroup ↦ (l +ᵥ K) ∩ 𝓕) := by
    intro l₁ l₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨⟨k₁, hk₁, rfl⟩, _⟩ ⟨⟨k₂, hk₂, h_eq⟩, _⟩
    have h_eq' :
        (l₂ : EuclideanSpace ℝ (Fin n)) + k₂ = (l₁ : EuclideanSpace ℝ (Fin n)) + k₁ :=
      h_eq
    have h_mk : q k₁ = q k₂ := by
      refine QuotientAddGroup.eq.mpr ?_
      have h_sub :
          -k₁ + k₂ =
            (l₁ : EuclideanSpace ℝ (Fin n)) - (l₂ : EuclideanSpace ℝ (Fin n)) := by
        rw [eq_sub_iff_add_eq]
        calc -k₁ + k₂ + (l₂ : EuclideanSpace ℝ (Fin n))
            = ((l₂ : EuclideanSpace ℝ (Fin n)) + k₂) - k₁ := by abel
          _ = ((l₁ : EuclideanSpace ℝ (Fin n)) + k₁) - k₁ := by rw [h_eq']
          _ = (l₁ : EuclideanSpace ℝ (Fin n)) := by abel
      rw [h_sub]
      exact L.toAddSubgroup.sub_mem l₁.2 l₂.2
    have hk_eq : k₁ = k₂ := hK_inj hk₁ hk₂ h_mk
    subst hk_eq
    apply hne
    ext1
    exact (add_right_cancel h_eq').symm
  have h_vol_pre : volume (q ⁻¹' (q '' K) ∩ 𝓕) = volume K := by
    rw [h_pre, Set.iUnion_inter]
    have h_null_term : ∀ l : L.toAddSubgroup, NullMeasurableSet ((l +ᵥ K) ∩ 𝓕) volume :=
      fun l ↦ (hK_comp.measurableSet.nullMeasurableSet.vadd l).inter h𝓕.nullMeasurableSet
    rw [measure_iUnion₀ h_disj.aedisjoint h_null_term]
    exact (h𝓕.measure_eq_tsum K).symm
  rw [h_vol_pre] at h_proj
  have h_cov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have h_proj_real := congrArg ENNReal.toReal h_proj
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h_cov_pos.le] at h_proj_real
  rw [measureReal_def, measureReal_def, eq_div_iff h_cov_pos.ne', mul_comm]
  exact h_proj_real

end TorusInstances

section ScaledGridLattice

/-- Scaled standard grid basis `(T • e_i)` of `EuclideanSpace ℝ (Fin n)` for `T > 0`. -/
noncomputable def scaledGridBasis (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.unitsSMul (fun _ ↦ Units.mk0 T hT.ne')

/-- Scaled grid lattice $L = T \mathbb{Z}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def scaledGridLattice (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (scaledGridBasis n hT))

lemma scaledGridBasis_apply (n : ℕ) {T : ℝ} (hT : 0 < T) (i : Fin n) :
    scaledGridBasis n hT i = T • (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [scaledGridBasis, Module.Basis.unitsSMul_apply]
  rfl

instance instDiscreteTopologyScaledGridLattice (n : ℕ) {T : ℝ} (hT : 0 < T) :
    DiscreteTopology (scaledGridLattice n hT) := by
  let b := scaledGridBasis n hT
  exact (inferInstance : DiscreteTopology ↥(Submodule.span ℤ (Set.range b)))

instance instIsZLatticeScaledGridLattice (n : ℕ) {T : ℝ} (hT : 0 < T) :
    IsZLattice ℝ (scaledGridLattice n hT) := by
  dsimp [scaledGridLattice]
  infer_instance

/-- Covolume of `scaledGridLattice n hT` equals `T ^ n`. -/
theorem covolume_scaledGridLattice (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ZLattice.covolume (scaledGridLattice n hT) volume = T ^ n := by
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let bT := scaledGridBasis n hT
  have h_orig : IsAddFundamentalDomain (scaledGridLattice n hT).toAddSubgroup
      (ZSpan.fundamentalDomain bT) volume :=
    ZSpan.isAddFundamentalDomain' bT volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (scaledGridLattice n hT) volume h_orig]
  rw [ZSpan.measureReal_fundamentalDomain bT volume b₀]
  have h_det : b₀.det bT = T ^ n := by
    rw [Module.Basis.det_apply]
    have h_mat : b₀.toMatrix bT = Matrix.diagonal (fun _ ↦ T) := by
      ext i j
      rw [Module.Basis.toMatrix_apply, scaledGridBasis_apply, map_smul, Finsupp.smul_apply,
        smul_eq_mul]
      simp [b₀, Matrix.diagonal_apply]
    rw [h_mat, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
  have h_dom0 : ZSpan.fundamentalDomain b₀ =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [ZSpan.mem_fundamentalDomain, b₀, EuclideanSpace.basisFun_repr]
  have h_vol0 : volume.real (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [measureReal_def, h_dom0]
    have h_meas : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Set.Ico (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage h_meas.nullMeasurableSet,
      volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico]
  rw [h_det, h_vol0, mul_one, abs_of_pos (pow_pos hT n)]

private lemma scaledGridLattice_coord {n : ℕ} {T : ℝ} (hT : 0 < T)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ scaledGridLattice n hT) :
    ∃ c : Fin n → ℤ, ∀ i, z.ofLp i = T * (c i : ℝ) := by
  have h_repr := ((scaledGridBasis n hT).mem_span_iff_repr_mem ℤ z).mp hz
  choose c hc using h_repr
  refine ⟨c, fun i ↦ ?_⟩
  let L_ofLp := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have h_eq := congrArg L_ofLp ((scaledGridBasis n hT).sum_repr z).symm
  rw [map_sum] at h_eq
  have h_coord := congrArg (fun f : Fin n → ℝ ↦ f i) h_eq
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h_coord
  have h_term : ∀ j : Fin n,
      ((scaledGridBasis n hT).repr z j * (L_ofLp (scaledGridBasis n hT j)) i) =
        if j = i then (c i : ℝ) * T else 0 := fun j ↦ by
    have h_j : (L_ofLp (scaledGridBasis n hT j)) i =
        T * (if j = i then (1 : ℝ) else 0) := by
      change (scaledGridBasis n hT j).ofLp i = T * (if j = i then (1 : ℝ) else 0)
      rw [scaledGridBasis_apply, EuclideanSpace.basisFun_apply]
      change T * (EuclideanSpace.single j (1 : ℝ)).ofLp i = T * (if j = i then (1 : ℝ) else 0)
      congr 1
      simp [EuclideanSpace.single, eq_comm]
    rw [h_j]
    by_cases hji : j = i
    · subst hji
      simp [← hc j]
    · simp [hji]
  have h_sum_eq :
      (∑ j : Fin n, (scaledGridBasis n hT).repr z j * (L_ofLp (scaledGridBasis n hT j)) i) =
        ∑ j : Fin n, if j = i then (c i : ℝ) * T else 0 :=
    Finset.sum_congr rfl fun j _ ↦ h_term j
  rw [h_sum_eq] at h_coord
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h_coord
  rw [mul_comm] at h_coord
  exact h_coord

/-- Exact torus measure of `q_L '' K` for `L = scaledGridLattice n hT` when `K` is compact and
contained in `u + [ρ, T - ρ]^n` with `0 < ρ`. -/
theorem torusProbMeasure_real_image_scaledGrid {n : ℕ} {T ρ : ℝ} (hT : 0 < T)
    (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ {x | ∀ i, x.ofLp i ∈ Set.Icc (u.ofLp i + ρ) (u.ofLp i + (T - ρ))}) :
    (torusProbMeasure (scaledGridLattice n hT)).real (QuotientAddGroup.mk '' K) =
      volume.real K / T ^ n := by
  have hK_inj : Set.InjOn (QuotientAddGroup.mk :
      EuclideanSpace ℝ (Fin n) → EuclideanTorus (scaledGridLattice n hT)) K := by
    intro x hx y hy h_mk
    have h_mem : x - y ∈ scaledGridLattice n hT := by
      rw [sub_eq_neg_add]
      exact QuotientAddGroup.eq.mp h_mk.symm
    obtain ⟨c, hc⟩ := scaledGridLattice_coord hT h_mem
    have hx' := hK_sub hx
    have hy' := hK_sub hy
    ext i
    have hxi := hx' i
    have hyi := hy' i
    have h_abs : |(x - y).ofLp i| < T := by
      rw [PiLp.sub_apply, abs_lt]
      constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
    rw [hc i, abs_mul, abs_of_pos hT, ← Int.cast_abs] at h_abs
    have h_mul : T * ((|c i| : ℤ) : ℝ) < T * 1 := by simpa using h_abs
    have hc_lt : ((|c i| : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_left h_mul hT.le
    have hc_int : |c i| < 1 := by exact_mod_cast hc_lt
    have hc0 : c i = 0 := Int.abs_lt_one_iff.mp hc_int
    have h0 : (x - y).ofLp i = 0 := by rw [hc i, hc0, Int.cast_zero, mul_zero]
    exact sub_eq_zero.mp h0
  rw [torusProbMeasure_real_image_eq_div_covolume (scaledGridLattice n hT) hK_comp hK_inj,
    covolume_scaledGridLattice n hT]

end ScaledGridLattice

section PeriodicPlacement

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))

/-- Random periodic placement map $\phi_{R,t}(x) = q_L(R x) + t$ for
`(R, t) : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L`. -/
noncomputable def torusPhi (p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanTorus L :=
  QuotientAddGroup.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 x) + p.2

/-- Definitional formula for `torusPhi`. -/
theorem torusPhi_def (p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L)
    (x : EuclideanSpace ℝ (Fin n)) :
    torusPhi L p x =
      QuotientAddGroup.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 x) + p.2 := rfl

lemma continuous_torusPhi (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L ↦
      torusPhi L p x) := by
  have h_rot : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv R x) := by
    have h_clm := Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv
      (ι := Fin n) (𝕜 := ℝ)
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) x).continuous.comp h_clm
  exact (QuotientAddGroup.continuous_mk.comp (h_rot.comp continuous_fst)).add continuous_snd

/-- Exact observation event on `O(n) × EuclideanTorus L` for a periodic set `q_L ⁻¹' A_L`. -/
def torusExactObsEvent (A_L : Set (EuclideanTorus L))
    (X Y : Finset (EuclideanSpace ℝ (Fin n))) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L) :=
  {p | ∀ x ∈ X, torusPhi L p x ∈ A_L ↔ x ∈ Y}

/-- Definitional characterization of `torusExactObsEvent`. -/
theorem torusExactObsEvent_def (A_L : Set (EuclideanTorus L))
    (X Y : Finset (EuclideanSpace ℝ (Fin n))) :
    torusExactObsEvent L A_L X Y = {p | ∀ x ∈ X, torusPhi L p x ∈ A_L ↔ x ∈ Y} := rfl

@[simp, grind =]
theorem mem_torusExactObsEvent (A_L : Set (EuclideanTorus L))
    (X Y : Finset (EuclideanSpace ℝ (Fin n)))
    (p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L) :
    p ∈ torusExactObsEvent L A_L X Y ↔
      ∀ x ∈ X, torusPhi L p x ∈ A_L ↔ x ∈ Y := Iff.rfl

/-- Disjointness of `torusExactObsEvent` for distinct subsets of `X`. -/
theorem pairwiseDisjoint_torusExactObsEvent (A_L : Set (EuclideanTorus L))
    (X : Finset (EuclideanSpace ℝ (Fin n))) :
    (X.powerset : Set (Finset (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint
      (torusExactObsEvent L A_L X) := by
  intro Y₁ hY₁ Y₂ hY₂ hne
  rw [Finset.mem_coe, Finset.mem_powerset] at hY₁ hY₂
  refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  apply hne
  ext x
  constructor
  · intro hx
    have hxX : x ∈ X := hY₁ hx
    exact (hp₂ x hxX).mp ((hp₁ x hxX).mpr hx)
  · intro hx
    have hxX : x ∈ X := hY₂ hx
    exact (hp₁ x hxX).mp ((hp₂ x hxX).mpr hx)

/-- Hitting event on `O(n) × EuclideanTorus L` for `Z ⊆ EuclideanSpace ℝ (Fin n)`. -/
def torusHitEvent (A_L : Set (EuclideanTorus L))
    (Z : Finset (EuclideanSpace ℝ (Fin n))) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L) :=
  {p | ∀ z ∈ Z, torusPhi L p z ∈ A_L}

/-- Definitional characterization of `torusHitEvent`. -/
theorem torusHitEvent_def (A_L : Set (EuclideanTorus L))
    (Z : Finset (EuclideanSpace ℝ (Fin n))) :
    torusHitEvent L A_L Z = {p | ∀ z ∈ Z, torusPhi L p z ∈ A_L} := rfl

@[simp, grind =]
theorem mem_torusHitEvent (A_L : Set (EuclideanTorus L))
    (Z : Finset (EuclideanSpace ℝ (Fin n)))
    (p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L) :
    p ∈ torusHitEvent L A_L Z ↔ ∀ z ∈ Z, torusPhi L p z ∈ A_L := Iff.rfl

end PeriodicPlacement

section PeriodicProbeLP

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
  [DiscreteTopology L] [IsZLattice ℝ L]

/-- Product Haar probability measure on `O(n) × EuclideanTorus L`. -/
noncomputable def torusProductMeasure :
    Measure (Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L) :=
  (Matrix.OrthogonalGroup.haarProbMeasure n).prod (torusProbMeasure L)

/-- Definitional formula for `torusProductMeasure`. -/
theorem torusProductMeasure_def :
    torusProductMeasure L =
      (Matrix.OrthogonalGroup.haarProbMeasure n).prod (torusProbMeasure L) := rfl

instance instIsProbabilityMeasureTorusProductMeasure :
    IsProbabilityMeasure (torusProductMeasure L) := by
  rw [torusProductMeasure_def]
  infer_instance

omit [IsZLattice ℝ L] in
/-- Measurability of `torusExactObsEvent` for Borel sets `A_L`. -/
theorem measurableSet_torusExactObsEvent {A_L : Set (EuclideanTorus L)}
    (hA : MeasurableSet A_L) (X Y : Finset (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (torusExactObsEvent L A_L X Y) := by
  classical
  have h_eq : torusExactObsEvent L A_L X Y =
      ⋂ x ∈ X, if x ∈ Y then (fun p ↦ torusPhi L p x) ⁻¹' A_L
        else ((fun p ↦ torusPhi L p x) ⁻¹' A_L)ᶜ := by
    ext p
    simp only [mem_torusExactObsEvent, mem_iInter]
    refine forall₂_congr fun x _ ↦ ?_
    by_cases hx : x ∈ Y <;> simp [hx]
  rw [h_eq]
  refine Finset.measurableSet_biInter X fun x _ ↦ ?_
  have hm : Measurable (fun p ↦ torusPhi L p x) := (continuous_torusPhi L x).measurable
  split_ifs
  · exact hA.preimage hm
  · exact (hA.preimage hm).compl

/-- Periodic observation probability $\gamma_{A,X}(Y)$ for `A = q_L ⁻¹' A_L`. -/
noncomputable def torusGammaObs (A_L : Set (EuclideanTorus L))
    (X Y : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (torusProductMeasure L).real (torusExactObsEvent L A_L X Y)

/-- Definitional formula for `torusGammaObs`. -/
theorem torusGammaObs_def (A_L : Set (EuclideanTorus L))
    (X Y : Finset (EuclideanSpace ℝ (Fin n))) :
    torusGammaObs L A_L X Y =
      (torusProductMeasure L).real (torusExactObsEvent L A_L X Y) := rfl

/-- `torusGammaObs` is nonnegative. -/
theorem torusGammaObs_nonneg (A_L : Set (EuclideanTorus L))
    (X Y : Finset (EuclideanSpace ℝ (Fin n))) :
    0 ≤ torusGammaObs L A_L X Y :=
  measureReal_nonneg

omit [IsZLattice ℝ L] in
/-- Measurability of `torusHitEvent` for Borel sets `A_L`. -/
theorem measurableSet_torusHitEvent {A_L : Set (EuclideanTorus L)}
    (hA : MeasurableSet A_L) (Z : Finset (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (torusHitEvent L A_L Z) := by
  have h_eq : torusHitEvent L A_L Z = ⋂ z ∈ Z, (fun p ↦ torusPhi L p z) ⁻¹' A_L := by
    ext p
    simp
  rw [h_eq]
  exact Finset.measurableSet_biInter Z fun z _ ↦ hA.preimage (continuous_torusPhi L z).measurable

/-- Hitting probability $\pi_A(Z)$ for a periodic set `A = q_L ⁻¹' A_L`. -/
noncomputable def torusPiHit (A_L : Set (EuclideanTorus L))
    (Z : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (torusProductMeasure L).real (torusHitEvent L A_L Z)

/-- Definitional formula for `torusPiHit`. -/
theorem torusPiHit_def (A_L : Set (EuclideanTorus L))
    (Z : Finset (EuclideanSpace ℝ (Fin n))) :
    torusPiHit L A_L Z = (torusProductMeasure L).real (torusHitEvent L A_L Z) := rfl

/-- Aggregate probability identity for periodic placements:
`torusPiHit L A_L Z = gammaAgg X (torusGammaObs L A_L X) Z` for `Z ⊆ X`. -/
theorem torusPiHit_eq_gammaAgg {A_L : Set (EuclideanTorus L)} (hA : MeasurableSet A_L)
    {X Z : Finset (EuclideanSpace ℝ (Fin n))} (hZX : Z ⊆ X) :
    torusPiHit L A_L Z = gammaAgg X (torusGammaObs L A_L X) Z := by
  classical
  let s : Finset (Finset (EuclideanSpace ℝ (Fin n))) := X.powerset.filter (Z ⊆ ·)
  have hs_eq : s =
      @Finset.filter (Finset (EuclideanSpace ℝ (Fin n))) (Z ⊆ ·)
        (Classical.decPred _) X.powerset := by
    ext Y
    simp [s]
  have h_union : torusHitEvent L A_L Z = ⋃ Y ∈ s, torusExactObsEvent L A_L X Y := by
    ext p
    simp only [s, mem_torusHitEvent, mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      mem_torusExactObsEvent]
    constructor
    · intro hp
      refine ⟨X.filter (fun x ↦ torusPhi L p x ∈ A_L),
        ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · intro z hz
        rw [Finset.mem_filter]
        exact ⟨hZX hz, hp z hz⟩
      · intro x hx
        simp [hx]
    · rintro ⟨Y, ⟨_, hZY⟩, hp⟩ z hz
      exact (hp z (hZX hz)).mpr (hZY hz)
  rw [torusPiHit_def, h_union, measureReal_biUnion_finset]
  · simp only [gammaAgg_def, torusGammaObs_def, ← hs_eq]
  · intro Y₁ hY₁ Y₂ hY₂ hne
    have hY₁' : Y₁ ∈ X.powerset := Finset.mem_of_mem_filter Y₁ (Finset.mem_coe.mp hY₁)
    have hY₂' : Y₂ ∈ X.powerset := Finset.mem_of_mem_filter Y₂ (Finset.mem_coe.mp hY₂)
    exact pairwiseDisjoint_torusExactObsEvent L A_L X hY₁' hY₂' hne
  · intro Y _
    exact measurableSet_torusExactObsEvent L hA X Y

/-- Total mass of `torusGammaObs L A_L X` over `X.powerset` equals `1`. -/
theorem sum_torusGammaObs_eq_one {A_L : Set (EuclideanTorus L)} (hA : MeasurableSet A_L)
    (X : Finset (EuclideanSpace ℝ (Fin n))) :
    ∑ Y ∈ X.powerset, torusGammaObs L A_L X Y = 1 := by
  have h_empty : gammaAgg X (torusGammaObs L A_L X) ∅ =
      ∑ Y ∈ X.powerset, torusGammaObs L A_L X Y := by
    simp [gammaAgg_def]
  rw [← h_empty, ← torusPiHit_eq_gammaAgg L hA (Finset.empty_subset X), torusPiHit_def]
  have h_univ : torusHitEvent L A_L (∅ : Finset (EuclideanSpace ℝ (Fin n))) = univ := by
    ext; simp
  rw [h_univ, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Non-independent subsets `Y ⊆ X` receive zero periodic observation probability
`torusGammaObs L A_L X Y = 0` when `q_L ⁻¹' A_L` is `F`-independent and `F` is
`E(n)`-invariant. -/
theorem torusGammaObs_eq_zero_of_not_independent
    {F : Set (Finset (EuclideanSpace ℝ (Fin n)))}
    (hF : IsGroupInvariantFamily (EuclideanMotion n) F)
    {A_L : Set (EuclideanTorus L)}
    (hA_indep : IsFamilyIndependent F (QuotientAddGroup.mk ⁻¹' A_L))
    {X Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hYX : Y ⊆ X) (hY : ¬ IsFamilyIndependent F Y) :
    torusGammaObs L A_L X Y = 0 := by
  have h_empty : torusExactObsEvent L A_L X Y = ∅ := by
    ext ⟨R, t⟩
    simp only [mem_torusExactObsEvent, mem_empty_iff_false, iff_false, not_forall]
    rw [isFamilyIndependent_iff] at hY
    push Not at hY
    obtain ⟨P, hP, hPY⟩ := hY
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
    let g : EuclideanMotion n := ⟨R, v⟩
    obtain ⟨Q, hQ, hQ_eq⟩ := hF g P hP
    have hQA : ¬ (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ QuotientAddGroup.mk ⁻¹' A_L :=
      hA_indep Q hQ
    rw [hQ_eq, Set.not_subset] at hQA
    obtain ⟨_, ⟨x, hxP, rfl⟩, hxA⟩ := hQA
    have hxY : x ∈ Y := hPY hxP
    refine ⟨x, hYX hxY, fun h_iff ↦ hxA ?_⟩
    have h_phi : torusPhi L (R, QuotientAddGroup.mk v) x = QuotientAddGroup.mk (g • x) := by
      simp [torusPhi_def, g, EuclideanMotion.smul_mk]
    rw [mem_preimage, ← h_phi]
    exact h_iff.mpr hxY
  rw [torusGammaObs_def, h_empty, measureReal_empty]

private lemma measurePreserving_torusShear (v : EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L ↦
        (p.1, p.2 + QuotientAddGroup.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 v)))
      (torusProductMeasure L) (torusProductMeasure L) := by
  let ψ : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L →
      Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L :=
    fun p ↦ (p.1, p.2 + QuotientAddGroup.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 v))
  have h_rot : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv R v) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).continuous.comp
      (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv (ι := Fin n) (𝕜 := ℝ))
  have hψ_cont : Continuous ψ :=
    continuous_fst.prodMk
      (continuous_snd.add (QuotientAddGroup.continuous_mk.comp (h_rot.comp continuous_fst)))
  refine ⟨hψ_cont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hψ_cont.measurable hs]
  rw [torusProductMeasure_def, Measure.prod_apply (hs.preimage hψ_cont.measurable),
    Measure.prod_apply hs]
  refine lintegral_congr fun R ↦ ?_
  have h_slice : Prod.mk R ⁻¹' (ψ ⁻¹' s) =
      (· + QuotientAddGroup.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv R v)) ⁻¹'
        (Prod.mk R ⁻¹' s) := by
    ext t
    simp [ψ]
  rw [h_slice]
  exact (measurePreserving_add_right_torusProbMeasure L _).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet

/-- Periodic hitting probabilities are invariant under `EuclideanMotion n`-congruence, via the
measure-preserving change of variables `(R, t) ↦ (R * R₀, t + q_L (R • v))`. -/
theorem torusPiHit_eq_of_congruent {A_L : Set (EuclideanTorus L)} (hA : MeasurableSet A_L)
    {U V : Finset (EuclideanSpace ℝ (Fin n))} {h : EuclideanMotion n}
    (hUV : (V : Set (EuclideanSpace ℝ (Fin n))) =
      (h • ·) '' (U : Set (EuclideanSpace ℝ (Fin n)))) :
    torusPiHit L A_L U = torusPiHit L A_L V := by
  let Φ₁ : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L →
      Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L :=
    fun p ↦
      (p.1, p.2 + QuotientAddGroup.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 h.trans))
  let Φ₂ : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L →
      Matrix.orthogonalGroup (Fin n) ℝ × EuclideanTorus L :=
    fun p ↦ (p.1 * h.rot, p.2)
  let Φ := Φ₂ ∘ Φ₁
  have hmp₁ : MeasurePreserving Φ₁ (torusProductMeasure L) (torusProductMeasure L) :=
    measurePreserving_torusShear L h.trans
  have hmp₂ : MeasurePreserving Φ₂ (torusProductMeasure L) (torusProductMeasure L) :=
    (measurePreserving_mul_right (Matrix.OrthogonalGroup.haarProbMeasure n) h.rot).prod
      (MeasurePreserving.id (torusProbMeasure L))
  have hmp : MeasurePreserving Φ (torusProductMeasure L) (torusProductMeasure L) :=
    hmp₂.comp hmp₁
  have h_pre : torusHitEvent L A_L V = Φ ⁻¹' torusHitEvent L A_L U := by
    ext ⟨R, t⟩
    simp only [mem_torusHitEvent, mem_preimage]
    constructor
    · intro hp u hu
      have hhu : h • u ∈ V := by
        rw [← Finset.mem_coe, hUV]
        exact ⟨u, hu, rfl⟩
      have h_phi : torusPhi L (Φ (R, t)) u = torusPhi L (R, t) (h • u) := by
        simp only [Φ, Φ₂, Φ₁, Function.comp_apply, torusPhi_def, EuclideanMotion.smul_def,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, map_add, QuotientAddGroup.mk_add]
        abel
      rw [h_phi]
      exact hp (h • u) hhu
    · intro hp v hv
      rw [← Finset.mem_coe, hUV] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have h_phi : torusPhi L (R, t) (h • u) = torusPhi L (Φ (R, t)) u := by
        simp only [Φ, Φ₂, Φ₁, Function.comp_apply, torusPhi_def, EuclideanMotion.smul_def,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, map_add, QuotientAddGroup.mk_add]
        abel
      rw [h_phi]
      exact hp u hu
  rw [torusPiHit_def, torusPiHit_def, h_pre, measureReal_def, measureReal_def,
    hmp.measure_preimage (measurableSet_torusHitEvent L hA U).nullMeasurableSet]

/-- For any single point `x : EuclideanSpace ℝ (Fin n)`, `torusPiHit L A_L {x}` equals
`(torusProbMeasure L).real A_L`. -/
theorem torusPiHit_singleton_eq_measure {A_L : Set (EuclideanTorus L)} (hA : MeasurableSet A_L)
    (x : EuclideanSpace ℝ (Fin n)) :
    torusPiHit L A_L {x} = (torusProbMeasure L).real A_L := by
  have h_meas : MeasurableSet (torusHitEvent L A_L {x}) :=
    measurableSet_torusHitEvent L hA {x}
  rw [torusPiHit_def, measureReal_def, torusProductMeasure_def, Measure.prod_apply h_meas]
  have h_slice : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
      torusProbMeasure L (Prod.mk R ⁻¹' torusHitEvent L A_L {x}) = torusProbMeasure L A_L := by
    intro R
    have h_eq : Prod.mk R ⁻¹' torusHitEvent L A_L {x} =
        (QuotientAddGroup.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv R x) + ·) ⁻¹' A_L := by
      ext t
      simp [torusPhi_def]
    rw [h_eq]
    exact (measurePreserving_add_left_torusProbMeasure L _).measure_preimage hA.nullMeasurableSet
  simp_rw [h_slice, lintegral_const, measure_univ, mul_one, ← measureReal_def]

/-- Feasibility of `torusGammaObs L A_L X` for the Euclidean probe LP when `q_L ⁻¹' A_L` is
`F`-independent and `F` is `E(n)`-invariant. -/
theorem torusGammaObs_isProbeFeasible
    {F : Set (Finset (EuclideanSpace ℝ (Fin n)))}
    (hF : IsGroupInvariantFamily (EuclideanMotion n) F)
    {A_L : Set (EuclideanTorus L)} (hA_meas : MeasurableSet A_L)
    (hA_indep : IsFamilyIndependent F (QuotientAddGroup.mk ⁻¹' A_L))
    (X : Finset (EuclideanSpace ℝ (Fin n))) :
    IsProbeFeasible (EuclideanMotion n) F X (torusGammaObs L A_L X) where
  nonneg Y _ := torusGammaObs_nonneg L A_L X Y
  zero_of_not_indep Y hY h_not :=
    torusGammaObs_eq_zero_of_not_independent L hF hA_indep (Finset.mem_powerset.mp hY) h_not
  sum_eq_one := sum_torusGammaObs_eq_one L hA_meas X
  congr_eq U hU V hV := by
    rintro ⟨h, hUV⟩
    rw [← torusPiHit_eq_gammaAgg L hA_meas (Finset.mem_powerset.mp hU),
      ← torusPiHit_eq_gammaAgg L hA_meas (Finset.mem_powerset.mp hV)]
    exact torusPiHit_eq_of_congruent L hA_meas hUV

/-- Periodic Euclidean probe bound (`\label{prop:periodic-euclidean-bound}`): every `L`-periodic
Borel `F`-independent set `q_L ⁻¹' A_L` satisfies
`(torusProbMeasure L).real A_L ≤ probeLPVal (EuclideanMotion n) F X x₀`. -/
theorem periodic_euclidean_probe_bound
    {F : Set (Finset (EuclideanSpace ℝ (Fin n)))}
    (hF : IsGroupInvariantFamily (EuclideanMotion n) F)
    {A_L : Set (EuclideanTorus L)} (hA_meas : MeasurableSet A_L)
    (hA_indep : IsFamilyIndependent F (QuotientAddGroup.mk ⁻¹' A_L))
    {X : Finset (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ X) :
    (torusProbMeasure L).real A_L ≤ probeLPVal (EuclideanMotion n) F X x₀ := by
  have h_feas := torusGammaObs_isProbeFeasible L hF hA_meas hA_indep X
  have h_obj : gammaAgg X (torusGammaObs L A_L X) {x₀} = (torusProbMeasure L).real A_L := by
    rw [← torusPiHit_eq_gammaAgg L hA_meas (Finset.singleton_subset_iff.mpr hx₀)]
    exact torusPiHit_singleton_eq_measure L hA_meas x₀
  rw [← h_obj]
  refine le_csSup ⟨1, ?_⟩ ⟨torusGammaObs L A_L X, h_feas, rfl⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact hγ.gammaAgg_le_one {x₀}

end PeriodicProbeLP

end LatticeTorus

/-! ### 4. Periodic Reduction and Euclidean Probe Bound -/

section PeriodicReduction

open scoped Topology

private lemma abs_ofLp_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |z.ofLp i| ≤ ‖z‖ := by
  have h_sq : |z.ofLp i| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h_nonneg : ∀ j : Fin n, 0 ≤ ‖z.ofLp j‖ ^ 2 := fun _ ↦ sq_nonneg _
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (fun j _ ↦ h_nonneg j) (Finset.mem_univ i)
  nlinarith [abs_nonneg (z.ofLp i), norm_nonneg z]

private lemma tendsto_boundary_strip_ratio (n : ℕ) (ρ : ℝ) :
    Filter.Tendsto (fun T : ℝ ↦ 1 - (1 - 2 * ρ / T) ^ n) Filter.atTop (𝓝 0) := by
  have h_div : Filter.Tendsto (fun T : ℝ ↦ 2 * ρ / T) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_base : Filter.Tendsto (fun T : ℝ ↦ 1 - 2 * ρ / T) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h_div
  rw [sub_zero] at h_base
  have h_pow :
      Filter.Tendsto (fun T : ℝ ↦ (1 - 2 * ρ / T) ^ n) Filter.atTop (𝓝 ((1 : ℝ) ^ n)) :=
    h_base.pow n
  rw [one_pow] at h_pow
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_pow

/-- Periodic reduction lemma (`\label{lem:periodic-reduction-euclidean}`): if `F` is
`E(n)`-invariant with uniformly bounded diameter and `A` is null-measurable and `F`-independent,
then for every `ε > 0` there exist a full-rank lattice `L` and a Borel set
`A_L ⊆ EuclideanTorus L` whose lift `q_L ⁻¹' A_L` is `F`-independent and satisfies
`upperBanachDensity n A - ε ≤ (torusProbMeasure L).real A_L`. -/
theorem periodic_reduction_euclidean {n : ℕ}
    {F : Set (Finset (EuclideanSpace ℝ (Fin n)))}
    (hF_inv : IsGroupInvariantFamily (EuclideanMotion n) F)
    (hF_diam : BddAbove {Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) | P ∈ F})
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_null : NullMeasurableSet A volume)
    (hA_indep : IsFamilyIndependent F A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (A_L : Set (EuclideanTorus L)),
      MeasurableSet A_L ∧
      IsFamilyIndependent F (QuotientAddGroup.mk ⁻¹' A_L) ∧
      upperBanachDensity n A - ε ≤ (torusProbMeasure L).real A_L := by
  let D : ℝ := sSup {Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) | P ∈ F}
  have hD_nonneg : 0 ≤ D := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨P, _, rfl⟩
    exact Metric.diam_nonneg
  have hD_bound : ∀ P ∈ F, Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) ≤ D :=
    fun P hP ↦ le_csSup hF_diam ⟨P, hP, rfl⟩
  let ρ : ℝ := D / 2 + 1
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hD_lt_2ρ : D < 2 * ρ := by simp only [ρ]; linarith
  have h_ev_T : ∀ᶠ T : ℝ in Filter.atTop,
      2 * ρ < T ∧ 1 - (1 - 2 * ρ / T) ^ n ≤ ε / 3 := by
    have h1 : ∀ᶠ T : ℝ in Filter.atTop, 2 * ρ < T := eventually_gt_atTop (2 * ρ)
    have h2 : ∀ᶠ T : ℝ in Filter.atTop, 1 - (1 - 2 * ρ / T) ^ n ≤ ε / 3 :=
      (tendsto_boundary_strip_ratio n ρ).eventually
        (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 3))
    exact h1.and h2
  have h_freq : ∃ᶠ T : ℝ in Filter.atTop,
      upperBanachDensity n A - ε / 3 <
        sSup (Set.range fun u ↦ boxDensity n A T u) := by
    refine Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_boxDensity_sup n A) ?_
    change upperBanachDensity n A - ε / 3 < upperBanachDensity n A
    linarith
  obtain ⟨T, h_dens_T, hT_2ρ, hT_strip⟩ := (h_freq.and_eventually h_ev_T).exists
  have hT_pos : 0 < T := by linarith
  have h_sup_bdd : BddAbove (Set.range fun u ↦ boxDensity n A T u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact boxDensity_le_one A hT_pos v
  obtain ⟨_, ⟨u, rfl⟩, hu_gt⟩ :=
    (lt_csSup_iff h_sup_bdd (Set.range_nonempty _)).mp h_dens_T
  let innerBox : Set (EuclideanSpace ℝ (Fin n)) :=
    coordBox n (fun i ↦ u.ofLp i + ρ) (fun i ↦ u.ofLp i + (T - ρ))
  have h_inner_comp : IsCompact innerBox :=
    isCompact_coordBox n (fun i ↦ u.ofLp i + ρ) (fun i ↦ u.ofLp i + (T - ρ))
  have h_inner_sub : innerBox ⊆ unitBox n T u := by
    intro x hx i
    have hxi := hx i
    simp only [Set.mem_Icc] at hxi ⊢
    constructor <;> linarith
  have h_vol_inner : volume innerBox = ENNReal.ofReal ((T - 2 * ρ) ^ n) := by
    rw [volume_coordBox n _ _]
    have h_diff : ∀ i : Fin n, u.ofLp i + (T - ρ) - (u.ofLp i + ρ) = T - 2 * ρ :=
      fun _ ↦ by ring
    simp_rw [h_diff, Finset.prod_const, Finset.card_fin,
      ← ENNReal.ofReal_pow (by linarith : 0 ≤ T - 2 * ρ)]
  have h_vol_real_inner : volume.real innerBox = (T - 2 * ρ) ^ n := by
    rw [measureReal_def, h_vol_inner, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)]
  have h_strip_vol : volume.real (unitBox n T u \ innerBox) ≤ (ε / 3) * T ^ n := by
    have h_meas_inner := h_inner_comp.measurableSet
    have h_fin_unit : volume (unitBox n T u) ≠ ⊤ := by
      rw [volume_unitBox hT_pos.le u]; exact ENNReal.ofReal_ne_top
    rw [measureReal_sdiff h_inner_sub h_meas_inner h_fin_unit,
      volume_real_unitBox hT_pos.le u, h_vol_real_inner]
    have h_eq_ratio : T ^ n - (T - 2 * ρ) ^ n = (1 - (1 - 2 * ρ / T) ^ n) * T ^ n := by
      have hT_ne : T ≠ 0 := hT_pos.ne'
      have h_pow : (1 - 2 * ρ / T) ^ n * T ^ n = (T - 2 * ρ) ^ n := by
        rw [← mul_pow]
        congr 1
        field_simp
      linarith
    rw [h_eq_ratio]
    exact mul_le_mul_of_nonneg_right hT_strip (pow_nonneg hT_pos.le n)
  have h_A_inner_ge :
      (upperBanachDensity n A - 2 * ε / 3) * T ^ n ≤ volume.real (A ∩ innerBox) := by
    have h_sub_union : A ∩ unitBox n T u ⊆ (A ∩ innerBox) ∪ (unitBox n T u \ innerBox) := by
      intro x ⟨hxA, hxBox⟩
      by_cases hxIn : x ∈ innerBox
      · exact Or.inl ⟨hxA, hxIn⟩
      · exact Or.inr ⟨hxBox, hxIn⟩
    have h_fin_A_inner : volume (A ∩ innerBox) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) ?_)
      rw [h_vol_inner]; exact ENNReal.ofReal_lt_top
    have h_fin_strip : volume (unitBox n T u \ innerBox) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) ?_)
      rw [volume_unitBox hT_pos.le u]; exact ENNReal.ofReal_lt_top
    have h_mono := measureReal_mono h_sub_union (measure_union_lt_top h_fin_A_inner.lt_top
      h_fin_strip.lt_top).ne
    have h_union := measureReal_union_le (μ := volume) (A ∩ innerBox) (unitBox n T u \ innerBox)
    have h_box_gt :
        (upperBanachDensity n A - ε / 3) * T ^ n < volume.real (A ∩ unitBox n T u) := by
      dsimp only at hu_gt
      rw [boxDensity_def] at hu_gt
      exact (lt_div_iff₀ (pow_pos hT_pos n)).mp hu_gt
    linarith
  have h_A_inner_null : NullMeasurableSet (A ∩ innerBox) volume :=
    hA_null.inter h_inner_comp.measurableSet.nullMeasurableSet
  obtain ⟨B, hB_sub, hB_meas, hB_ae⟩ := h_A_inner_null.exists_measurable_subset_ae_eq
  have hB_vol : volume.real B = volume.real (A ∩ innerBox) := measureReal_congr hB_ae
  have hB_fin : volume B ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (hB_sub.trans inter_subset_right)) ?_)
    rw [h_vol_inner]; exact ENNReal.ofReal_lt_top
  obtain ⟨K, hK_sub_B, hK_closed, hK_vol⟩ :
      ∃ K : Set (EuclideanSpace ℝ (Fin n)),
        K ⊆ B ∧ IsClosed K ∧ volume.real B - (ε / 3) * T ^ n ≤ volume.real K := by
    by_cases hB_zero : volume B = 0
    · refine ⟨∅, empty_subset B, isClosed_empty, ?_⟩
      have hB_real : volume.real B = 0 := by simp [measureReal_def, hB_zero]
      have h_nonneg : 0 ≤ (ε / 3) * T ^ n := mul_nonneg (by linarith) (pow_nonneg hT_pos.le n)
      simp only [measureReal_empty, hB_real]
      linarith
    · have : (volume : Measure (EuclideanSpace ℝ (Fin n))).Regular :=
        Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
      have hδ_pos : 0 < (ε / 3) * T ^ n := mul_pos (by linarith) (pow_pos hT_pos n)
      obtain ⟨K, hKB, hK_closed, hK_lt⟩ :=
        hB_meas.exists_isClosed_lt_add hB_fin (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      refine ⟨K, hKB, hK_closed, ?_⟩
      have hK_fin : volume K ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono hKB) hB_fin.lt_top)
      have h_ne : volume K + ENNReal.ofReal ((ε / 3) * T ^ n) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hK_fin, ENNReal.ofReal_ne_top⟩
      have h1 := (ENNReal.toReal_lt_toReal hB_fin h_ne).mpr hK_lt
      rw [ENNReal.toReal_add hK_fin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ_pos.le] at h1
      rw [measureReal_def, measureReal_def]
      linarith
  have hK_comp : IsCompact K :=
    h_inner_comp.of_isClosed_subset hK_closed (hK_sub_B.trans (hB_sub.trans inter_subset_right))
  have hK_sub_A : K ⊆ A := hK_sub_B.trans (hB_sub.trans inter_subset_left)
  have hK_sub_inner : K ⊆ innerBox := hK_sub_B.trans (hB_sub.trans inter_subset_right)
  let L := scaledGridLattice n hT_pos
  let A_L : Set (EuclideanTorus L) := QuotientAddGroup.mk '' K
  refine ⟨L, inferInstance, inferInstance, A_L,
    (hK_comp.image QuotientAddGroup.continuous_mk).measurableSet, ?_, ?_⟩
  · intro P hP hP_sub
    have hP_ne : P.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      subst h_empty
      exact hA_indep ∅ hP (by simp)
    obtain ⟨p₀, hp₀⟩ := hP_ne
    have hp₀_pre : p₀ ∈ QuotientAddGroup.mk ⁻¹' A_L := hP_sub hp₀
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := hp₀_pre
    have hl₀ : p₀ - k₀ ∈ L := by
      change p₀ - k₀ ∈ L.toAddSubgroup
      rw [sub_eq_neg_add]
      exact QuotientAddGroup.eq.mp hk₀_eq
    let l₀ := p₀ - k₀
    have hP_sub_k₀ : ∀ p ∈ P, p - l₀ ∈ K := by
      intro p hp
      obtain ⟨k, hk, hk_eq⟩ := hP_sub hp
      have hl : p - k ∈ L := by
        change p - k ∈ L.toAddSubgroup
        rw [sub_eq_neg_add]
        exact QuotientAddGroup.eq.mp hk_eq
      suffices p - k = l₀ by
        have h_eq : p - l₀ = k := by rw [← this]; abel
        rwa [h_eq]
      by_contra h_ne
      have h_l_diff : (p - k) - l₀ ∈ L := L.sub_mem hl hl₀
      have h_ne_zero : (p - k) - l₀ ≠ 0 := sub_ne_zero.mpr h_ne
      obtain ⟨i, hi_ne⟩ : ∃ i : Fin n, ((p - k) - l₀).ofLp i ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply h_ne_zero
        ext i
        exact h_all i
      obtain ⟨c, hc⟩ := scaledGridLattice_coord hT_pos h_l_diff
      have hc_ne : c i ≠ 0 := by
        intro hc0
        apply hi_ne
        rw [hc i, hc0, Int.cast_zero, mul_zero]
      have h_abs_c : (1 : ℝ) ≤ |(c i : ℝ)| := by
        have : (1 : ℤ) ≤ |c i| := Int.one_le_abs hc_ne
        exact_mod_cast this
      have h_lat_ge : T ≤ |((p - k) - l₀).ofLp i| := by
        rw [hc i, abs_mul, abs_of_pos hT_pos]
        exact le_mul_of_one_le_right hT_pos.le h_abs_c
      have hk_in := hK_sub_inner hk i
      have hk₀_in := hK_sub_inner hk₀ i
      have hk_diff_le : |(k - k₀).ofLp i| ≤ T - 2 * ρ := by
        rw [PiLp.sub_apply, abs_le]
        constructor <;> linarith [hk_in.1, hk_in.2, hk₀_in.1, hk₀_in.2]
      have h_p_eq : p - p₀ = ((p - k) - l₀) + (k - k₀) := by
        simp only [l₀]; abel
      have h_coord_lb : 2 * ρ ≤ |(p - p₀).ofLp i| := by
        rw [h_p_eq, PiLp.add_apply]
        have h_tri := abs_sub_abs_le_abs_add (((p - k) - l₀).ofLp i) ((k - k₀).ofLp i)
        linarith
      have h_dist_lb : 2 * ρ ≤ dist p p₀ := by
        rw [dist_eq_norm]
        exact h_coord_lb.trans (abs_ofLp_le_norm (p - p₀) i)
      have h_dist_ub : dist p p₀ ≤ D :=
        (Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hp hp₀).trans (hD_bound P hP)
      linarith
    let g : EuclideanMotion n := ⟨1, -l₀⟩
    obtain ⟨Q, hQ, hQ_eq⟩ := hF_inv g P hP
    apply hA_indep Q hQ
    rw [hQ_eq]
    rintro _ ⟨p, hp, rfl⟩
    have hg_eq : g • p = p - l₀ := by
      simp [g, EuclideanMotion.smul_mk, sub_eq_add_neg]
    dsimp only
    rw [hg_eq]
    exact hK_sub_A (hP_sub_k₀ p hp)
  · rw [torusProbMeasure_real_image_scaledGrid hT_pos hρ_pos u hK_comp hK_sub_inner]
    rw [le_div_iff₀ (pow_pos hT_pos n)]
    linarith [hK_vol, hB_vol, h_A_inner_ge]

/-- Euclidean probe bound (`\label{thm:euclidean-probe-bound}`): if `F` is `E(n)`-invariant
with uniformly bounded diameter, then for every finite probe `X` and `x₀ ∈ X`,
`euclideanIndepDensity F ≤ probeLPVal (EuclideanMotion n) F X x₀`. -/
theorem euclideanIndepDensity_le_probeLPVal {n : ℕ}
    {F : Set (Finset (EuclideanSpace ℝ (Fin n)))}
    (hF_inv : IsGroupInvariantFamily (EuclideanMotion n) F)
    (hF_diam : BddAbove {Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) | P ∈ F})
    {X : Finset (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ X) :
    euclideanIndepDensity F ≤ probeLPVal (EuclideanMotion n) F X x₀ := by
  refine Real.sSup_le ?_ (probeLPVal_nonneg (EuclideanMotion n) F X x₀)
  rintro _ ⟨A, hA_null, hA_indep, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L, _, _, A_L, hA_L_meas, hA_L_indep, h_dens⟩ :=
    periodic_reduction_euclidean hF_inv hF_diam hA_null hA_indep hε
  have h_bound := periodic_euclidean_probe_bound L hF_inv hA_L_meas hA_L_indep hx₀
  linarith

end PeriodicReduction

end MeasureTheory

end Papers.arxiv_2611_23097

