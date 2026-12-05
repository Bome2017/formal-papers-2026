module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dzmitry Badziahin, Volodymyr Pavlenkov,
   and Evgeniy Zorin, "Positive Logarithmic Hausdorff Measures of Exceptional Sets for the
   $p$-adic and $t$-adic Littlewood Conjectures", arXiv:2608.22078 (v1),
   https://arxiv.org/abs/2608.22078v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PadicLittlewood
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Compact Ultrametric Geometry and Shift Dynamics on $t^{-1}\mathbb{F}_q\llbracket t^{-1}\rrbracket$

Formalizes the compact ultrametric space
$\mathbb{I}_q = t^{-1}\mathbb{F}_q\llbracket t^{-1}\rrbracket$, cylinder balls, $t$-adic
Diophantine mark $m_t(\Theta)$, exceptional set $E_q^{(t)}$, one-sided left shift $T$, orbit
closure $K(\Theta)$, cylinder return-time bounds, and inverse similarity branches $S_a$ and $S_w$
from Section 3.1 of Badziahin, Pavlenkov, and Zorin (`arXiv:2608.22078v1`).

## Main declarations

- `LaurentSeries.TAdicUnitBall`, `LaurentSeries.tAdicCoeffEquiv`,
  `LaurentSeries.completeSpace_tAdicUnitBall`, `LaurentSeries.polishSpace_tAdicUnitBall`,
  `LaurentSeries.cardinal_tAdicUnitBall_eq_continuum`, `LaurentSeries.toTAdicUnitBall`,
  `LaurentSeries.hasSum_coeff_tAdicUnitBall`, `LaurentSeries.tAdicCylinder`,
  `LaurentSeries.tAdicCylinder_eq_closedBall`, `LaurentSeries.isClopen_tAdicCylinder`,
  `LaurentSeries.diam_tAdicCylinder`, `LaurentSeries.exists_subset_tAdicCylinder_of_diam_le`
- `LaurentSeries.tAdicMark`, `LaurentSeries.tAdicExceptionalSet`,
  `LaurentSeries.mem_tAdicExceptionalSet_iff_not_satisfiesTAdicLittlewood`,
  `LaurentSeries.le_tAdicMark_iff_forall_poly_pow`, `LaurentSeries.tAdicMark_eq_iInf_poly_pow`,
  `LaurentSeries.isClosed_setOf_le_tAdicMark`
- `LaurentSeries.tAdicShift`, `LaurentSeries.series_tAdicShift_iterate`,
  `LaurentSeries.tAdicMark_le_tAdicShift_iterate`, `LaurentSeries.tAdicOrbitClosure`,
  `LaurentSeries.tAdicOrbitClosure_subset_setOf_le_tAdicMark`,
  `LaurentSeries.le_of_mem_tAdicOrbitClosure_mem_tAdicCylinder`,
  `LaurentSeries.le_sub_of_tAdicShift_mem_tAdicCylinder`, `LaurentSeries.tAdicReturnConst`,
  `LaurentSeries.pairwiseDisjoint_preimage_tAdicCylinder`
- `LaurentSeries.tAdicInvBranch`, `LaurentSeries.dist_tAdicInvBranch`,
  `LaurentSeries.tAdicShift_tAdicInvBranch`,
  `LaurentSeries.inv_card_mul_tAdicMark_le_tAdicInvBranch`, `LaurentSeries.tAdicWordBranch`,
  `LaurentSeries.dist_tAdicWordBranch`, `LaurentSeries.tAdicWordBranch_mem_tAdicCylinder`,
  `LaurentSeries.pairwiseDisjoint_image_tAdicWordBranch`,
  `LaurentSeries.zpow_neg_mul_tAdicMark_le_tAdicWordBranch`,
  `LaurentSeries.image_tAdicWordBranch_subset_tAdicExceptionalSet`

## Source correspondence

In `log_hausdorff_measure_Final.tex` (Section 3.1):
- `\label{eq:t-metric}`: `LaurentSeries.TAdicUnitBall`, `LaurentSeries.tAdicCoeffEquiv`,
  `LaurentSeries.toTAdicUnitBall`, `LaurentSeries.tAdicCylinder`,
  `LaurentSeries.tAdicCylinder_eq_closedBall`, `LaurentSeries.diam_tAdicCylinder`,
  `LaurentSeries.exists_subset_tAdicCylinder_of_diam_le`.
- `\label{eq:mt-definition}`, `\label{eq:mt-equivalent}`:
  `LaurentSeries.tAdicMark`, `LaurentSeries.tAdicExceptionalSet`,
  `LaurentSeries.mem_tAdicExceptionalSet_iff_not_satisfiesTAdicLittlewood`,
  `LaurentSeries.le_tAdicMark_iff_forall_poly_pow`, `LaurentSeries.tAdicMark_eq_iInf_poly_pow`,
  `LaurentSeries.isClosed_setOf_le_tAdicMark`.
- `\label{eq:t-shift}`,
  `\label{eq:t-closure-stability}`: `LaurentSeries.tAdicShift`,
  `LaurentSeries.series_tAdicShift_iterate`, `LaurentSeries.tAdicMark_le_tAdicShift_iterate`,
  `LaurentSeries.tAdicOrbitClosure`, `LaurentSeries.tAdicOrbitClosure_subset_setOf_le_tAdicMark`.
- `\label{eq:t-return-computation}`, `\label{eq:t-return-constant}`:
  `LaurentSeries.le_of_mem_tAdicOrbitClosure_mem_tAdicCylinder`,
  `LaurentSeries.le_sub_of_tAdicShift_mem_tAdicCylinder`, `LaurentSeries.tAdicReturnConst`,
  `LaurentSeries.pairwiseDisjoint_preimage_tAdicCylinder`.
- `\label{eq:inverse-branch}`, `\label{eq:prefixed-copies}`:
  `LaurentSeries.tAdicInvBranch`, `LaurentSeries.dist_tAdicInvBranch`,
  `LaurentSeries.tAdicShift_tAdicInvBranch`,
  `LaurentSeries.inv_card_mul_tAdicMark_le_tAdicInvBranch`, `LaurentSeries.tAdicWordBranch`,
  `LaurentSeries.dist_tAdicWordBranch`, `LaurentSeries.tAdicWordBranch_mem_tAdicCylinder`,
  `LaurentSeries.pairwiseDisjoint_image_tAdicWordBranch`,
  `LaurentSeries.zpow_neg_mul_tAdicMark_le_tAdicWordBranch`,
  `LaurentSeries.image_tAdicWordBranch_subset_tAdicExceptionalSet`,
  `LaurentSeries.image_tAdicWordBranch_tAdicOrbitClosure_subset_tAdicExceptionalSet`.

## Formalization Notes
None.
-/

@[expose] public section
open scoped LaurentSeries Polynomial
namespace LaurentSeries

/-! ### Compact ultrametric carrier `TAdicUnitBall` and cylinder balls -/

/-- The compact ultrametric unit ball
$\mathbb{I}_q = t^{-1}\mathbb{F}_q\llbracket t^{-1}\rrbracket$ of formal Laurent series over a
finite field `Fq` whose non-positive-exponent coefficients vanish. -/
@[ext]
structure TAdicUnitBall (Fq : Type*) [Field Fq] [Fintype Fq] where
  /-- Underlying formal Laurent series in $\mathbb{F}_q((t^{-1}))$. -/
  series : LaurentSeries Fq
  /-- Vanishing of all Laurent coefficients at exponents $n \le 0$. -/
  coeff_eq_zero_of_le_zero : ∀ n ≤ (0 : ℤ), series.coeff n = 0

section LaurentHelpers
private noncomputable def toInf (k : Type*) [Field k] : k[X] →+* LaurentSeries k :=
  (RatFunc.toLaurentInf k).toRingHom.comp (algebraMap k[X] (RatFunc k))
private lemma toInf_apply {k : Type*} [Field k] (P : k[X]) :
    toInf k P = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) P) := rfl
private lemma toInf_X {k : Type*} [Field k] :
    toInf k Polynomial.X = HahnSeries.single (-1) 1 := by
  rw [toInf_apply, RatFunc.algebraMap_X, RatFunc.toLaurentInf_X]
private lemma infNorm_infFracPart_le {k : Type*} [Field k] {q : ℝ} (hq : 1 < q)
    (w : LaurentSeries k) : infNorm q (infFracPart k w) ≤ infNorm q w := by
  simpa using infNorm_infFracPart_le_sub_toLaurentInf_poly hq w 0
private lemma coeff_eq_zero_of_infNorm_lt_zpow {k : Type*} [Zero k] {q : ℝ} (hq : 1 < q)
    {x : LaurentSeries k} {n : ℤ} (h : infNorm q x < q ^ (-n)) : x.coeff n = 0 := by
  by_contra hne
  have hx : x ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hord : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hne
  have hle : q ^ (-n) ≤ infNorm q x := by
    rw [infNorm_of_ne_zero q hx, zpow_le_zpow_iff_right₀ hq, infDeg_def]; omega
  exact h.not_ge hle
private lemma infFracPart_toInf_mul_infFracPart {k : Type*} [Field k] (P : k[X])
    (w : LaurentSeries k) :
    infFracPart k (toInf k P * infFracPart k w) = infFracPart k (toInf k P * w) := by
  have hsplit := toLaurentInf_infPolyPart_add_infFracPart w
  rw [← toInf_apply] at hsplit
  conv_rhs => rw [← hsplit, mul_add, ← map_mul, map_add, toInf_apply,
    infFracPart_toLaurentInf_poly, zero_add]
private lemma one_lt_card_real (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
private lemma zero_lt_card_real (Fq : Type*) [Field Fq] [Fintype Fq] :
    (0 : ℝ) < (Fintype.card Fq : ℝ) := zero_lt_one.trans (one_lt_card_real Fq)
private lemma zero_le_card_real (Fq : Type*) [Field Fq] [Fintype Fq] :
    (0 : ℝ) ≤ (Fintype.card Fq : ℝ) := (zero_lt_card_real Fq).le
private lemma card_real_ne_zero (Fq : Type*) [Field Fq] [Fintype Fq] :
    (Fintype.card Fq : ℝ) ≠ 0 := (zero_lt_card_real Fq).ne'
end LaurentHelpers

section UnitBallInstances
variable {Fq : Type*} [Field Fq] [Fintype Fq]
private lemma infFracPart_series (Θ : TAdicUnitBall Fq) :
    infFracPart Fq Θ.series = Θ.series := by
  ext n; rw [coeff_infFracPart]
  split_ifs with hn <;> [rfl; exact (Θ.coeff_eq_zero_of_le_zero n (by omega)).symm]

/-- Zero element of `TAdicUnitBall Fq`. -/
instance instZeroTAdicUnitBall : Zero (TAdicUnitBall Fq) := ⟨⟨0, fun _ _ ↦ HahnSeries.coeff_zero⟩⟩
/-- Addition on `TAdicUnitBall Fq`. -/
instance instAddTAdicUnitBall : Add (TAdicUnitBall Fq) where
  add Θ Φ := ⟨Θ.series + Φ.series, fun n hn ↦ by
    rw [HahnSeries.coeff_add, Θ.coeff_eq_zero_of_le_zero n hn,
      Φ.coeff_eq_zero_of_le_zero n hn, add_zero]⟩
/-- Negation on `TAdicUnitBall Fq`. -/
instance instNegTAdicUnitBall : Neg (TAdicUnitBall Fq) where
  neg Θ := ⟨-Θ.series, fun n hn ↦ by
    rw [HahnSeries.coeff_neg, Θ.coeff_eq_zero_of_le_zero n hn, neg_zero]⟩
/-- Subtraction on `TAdicUnitBall Fq`. -/
instance instSubTAdicUnitBall : Sub (TAdicUnitBall Fq) where
  sub Θ Φ := ⟨Θ.series - Φ.series, fun n hn ↦ by
    rw [HahnSeries.coeff_sub, Θ.coeff_eq_zero_of_le_zero n hn,
      Φ.coeff_eq_zero_of_le_zero n hn, sub_zero]⟩
/-- Scalar multiplication by `Fq` on `TAdicUnitBall Fq`. -/
instance instSMulTAdicUnitBall : SMul Fq (TAdicUnitBall Fq) where
  smul c Θ := ⟨c • Θ.series, fun n hn ↦ by
    rw [HahnSeries.coeff_smul, Θ.coeff_eq_zero_of_le_zero n hn, smul_zero]⟩

@[simp, grind =] theorem series_zero : (0 : TAdicUnitBall Fq).series = 0 := rfl
@[simp, grind =] theorem series_add (Θ Φ : TAdicUnitBall Fq) :
    (Θ + Φ).series = Θ.series + Φ.series := rfl
@[simp, grind =] theorem series_neg (Θ : TAdicUnitBall Fq) : (-Θ).series = -Θ.series := rfl
@[simp, grind =] theorem series_sub (Θ Φ : TAdicUnitBall Fq) :
    (Θ - Φ).series = Θ.series - Φ.series := rfl
@[simp, grind =] theorem series_smul (c : Fq) (Θ : TAdicUnitBall Fq) :
    (c • Θ).series = c • Θ.series := rfl

/-- Additive commutative group structure on `TAdicUnitBall Fq`. -/
instance instAddCommGroupTAdicUnitBall : AddCommGroup (TAdicUnitBall Fq) where
  add_assoc Θ Ψ Φ := by ext1; exact add_assoc Θ.series Ψ.series Φ.series
  zero_add Θ := by ext1; exact zero_add Θ.series
  add_zero Θ := by ext1; exact add_zero Θ.series
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel Θ := by ext1; exact neg_add_cancel Θ.series
  add_comm Θ Φ := by ext1; exact add_comm Θ.series Φ.series
  sub_eq_add_neg Θ Φ := by ext1; exact sub_eq_add_neg Θ.series Φ.series

/-- `Fq`-vector space structure on `TAdicUnitBall Fq`. -/
instance instModuleTAdicUnitBall : Module Fq (TAdicUnitBall Fq) where
  one_smul Θ := by ext1; rw [series_smul, one_smul]
  mul_smul a b Θ := by ext1; rw [series_smul, series_smul, series_smul, mul_smul]
  smul_zero a := by ext1; rw [series_smul, series_zero, smul_zero]
  smul_add a Θ Φ := by
    ext1; rw [series_smul, series_add, series_add, series_smul, series_smul, smul_add]
  add_smul a b Θ := by ext1; rw [series_smul, series_add, series_smul, series_smul, add_smul]
  zero_smul Θ := by ext1; rw [series_smul, series_zero, zero_smul]

@[simp, grind =] theorem series_sum {ι : Type*} (s : Finset ι) (f : ι → TAdicUnitBall Fq) :
    (∑ i ∈ s, f i).series = ∑ i ∈ s, (f i).series := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, series_add, ih, Finset.sum_insert ha]

/-- Normed additive commutative group structure on `TAdicUnitBall Fq` induced by
`infNorm (Fintype.card Fq : ℝ)`. -/
noncomputable instance instNormedAddCommGroupTAdicUnitBall :
    NormedAddCommGroup (TAdicUnitBall Fq) where
  toAddCommGroup := instAddCommGroupTAdicUnitBall
  norm Θ := infNorm (Fintype.card Fq : ℝ) Θ.series
  dist Θ Φ := infNorm (Fintype.card Fq : ℝ) (Θ.series - Φ.series)
  dist_self Θ := by simp
  dist_comm Θ Φ := by rw [← neg_sub Φ.series Θ.series, infNorm_neg]
  dist_triangle Θ Ψ Φ := by
    have hsplit : Θ.series - Φ.series = (Θ.series - Ψ.series) + (Ψ.series - Φ.series) := by abel
    rw [hsplit]
    exact (infNorm_add_le_max (one_lt_card_real Fq) _ _).trans
      (max_le_add_of_nonneg (infNorm_nonneg (zero_le_card_real Fq) _)
        (infNorm_nonneg (zero_le_card_real Fq) _))
  eq_of_dist_eq_zero {Θ Φ} h := by
    exact TAdicUnitBall.ext (sub_eq_zero.mp ((infNorm_eq_zero_iff (zero_lt_card_real Fq)).mp h))
  dist_eq Θ Φ := by
    change infNorm _ (Θ.series - Φ.series) = infNorm _ (-Θ.series + Φ.series)
    have hneg : Θ.series - Φ.series = -(-Θ.series + Φ.series) := by abel
    rw [hneg, infNorm_neg]

lemma norm_tAdicUnitBall_def (Θ : TAdicUnitBall Fq) :
    ‖Θ‖ = infNorm (Fintype.card Fq : ℝ) Θ.series := rfl
lemma dist_tAdicUnitBall_def (Θ Φ : TAdicUnitBall Fq) :
    dist Θ Φ = infNorm (Fintype.card Fq : ℝ) (Θ.series - Φ.series) := rfl

/-- Every element of `TAdicUnitBall Fq` has norm at most $q^{-1}$. -/
theorem norm_tAdicUnitBall_le_inv_card (Θ : TAdicUnitBall Fq) :
    ‖Θ‖ ≤ (Fintype.card Fq : ℝ)⁻¹ := by
  rw [norm_tAdicUnitBall_def, ← infFracPart_series Θ, ← zpow_neg_one]
  exact infNorm_infFracPart_le_zpow_neg_one (one_lt_card_real Fq) Θ.series

/-- Ultrametricity of the distance on `TAdicUnitBall Fq`. -/
instance instIsUltrametricDistTAdicUnitBall : IsUltrametricDist (TAdicUnitBall Fq) where
  dist_triangle_max Θ Ψ Φ := by
    rw [dist_tAdicUnitBall_def, dist_tAdicUnitBall_def, dist_tAdicUnitBall_def]
    have hsplit : Θ.series - Φ.series = (Θ.series - Ψ.series) + (Ψ.series - Φ.series) := by abel
    rw [hsplit]; exact infNorm_add_le_max (one_lt_card_real Fq) _ _

/-- Borel measurable space structure on `TAdicUnitBall Fq`. -/
noncomputable instance instMeasurableSpaceTAdicUnitBall :
    MeasurableSpace (TAdicUnitBall Fq) := borel (TAdicUnitBall Fq)
/-- `TAdicUnitBall Fq` is a Borel space for its ultrametric topology. -/
instance instBorelSpaceTAdicUnitBall : BorelSpace (TAdicUnitBall Fq) := ⟨rfl⟩
end UnitBallInstances

/-- Coordinate bijection $\mathbb{I}_q \simeq (\mathbb{N} \to \mathbb{F}_q)$ sending $\Theta$ to
$k \mapsto [t^{-(k+1)}]\Theta$. -/
def tAdicCoeffEquiv (Fq : Type*) [Field Fq] [Fintype Fq] : TAdicUnitBall Fq ≃ (ℕ → Fq) where
  toFun Θ k := Θ.series.coeff ((k : ℤ) + 1)
  invFun c :=
    ⟨HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ if 1 ≤ n then c (n - 1).toNat else 0)
        (by refine ⟨1, fun n hn ↦ ?_⟩; by_contra hlt; exact hn (ite_eq_right hlt)),
      fun n hn ↦ by rw [HahnSeries.ofSuppBddBelow_coeff, ite_eq_right (by omega)]⟩
  left_inv Θ := by
    ext n; dsimp only; rw [HahnSeries.ofSuppBddBelow_coeff]
    split_ifs with hn <;>
      [rw [show ((n - 1).toNat : ℤ) + 1 = n by omega];
        exact (Θ.coeff_eq_zero_of_le_zero n (by omega)).symm]
  right_inv c := by
    funext k; dsimp only; rw [HahnSeries.ofSuppBddBelow_coeff, ite_eq_left (by omega)]
    congr 1; omega

/-- The `Fq`-linear fractional-part projection
$\langle \cdot \rangle : \mathbb{F}_q((t^{-1})) \to \mathbb{I}_q$. -/
noncomputable def toTAdicUnitBall (Fq : Type*) [Field Fq] [Fintype Fq] :
    LaurentSeries Fq →ₗ[Fq] TAdicUnitBall Fq where
  toFun Γ := ⟨infFracPart Fq Γ, fun n hn ↦ by rw [coeff_infFracPart, ite_eq_right (by omega)]⟩
  map_add' Γ₁ Γ₂ := TAdicUnitBall.ext (map_add (infFracPart Fq) Γ₁ Γ₂)
  map_smul' c Γ := TAdicUnitBall.ext (map_smul (infFracPart Fq) c Γ)

/-- The cylinder $[w] \subseteq \mathbb{I}_q$ of elements whose first `n` tail coefficients equal
`w : Fin n → Fq`. -/
def tAdicCylinder (Fq : Type*) [Field Fq] [Fintype Fq] {n : ℕ} (w : Fin n → Fq) :
    Set (TAdicUnitBall Fq) := {Θ : TAdicUnitBall Fq | infTailCoords Fq n Θ.series = w}

section UnitBallTopologyAndCylinders
variable {Fq : Type*} [Field Fq] [Fintype Fq]

lemma tAdicCoeffEquiv_def (Θ : TAdicUnitBall Fq) :
    tAdicCoeffEquiv Fq Θ = fun k : ℕ ↦ Θ.series.coeff ((k : ℤ) + 1) := rfl
@[simp, grind =] theorem tAdicCoeffEquiv_apply (Θ : TAdicUnitBall Fq) (k : ℕ) :
    tAdicCoeffEquiv Fq Θ k = Θ.series.coeff ((k : ℤ) + 1) := rfl
@[simp, grind =] theorem coeff_series_tAdicCoeffEquiv_symm (c : ℕ → Fq) (n : ℤ) :
    ((tAdicCoeffEquiv Fq).symm c).series.coeff n =
      if 1 ≤ n then c (n - 1).toNat else 0 := rfl

/-- Compactness of `TAdicUnitBall Fq` via Tychonoff's theorem on `ℕ → Fq` with the discrete
topology on `Fq`. -/
instance instCompactSpaceTAdicUnitBall : CompactSpace (TAdicUnitBall Fq) := by
  let _ : TopologicalSpace Fq := ⊥
  have _ : DiscreteTopology Fq := ⟨rfl⟩
  have _ : CompactSpace (ℕ → Fq) := Pi.compactSpace
  have hcont : Continuous (tAdicCoeffEquiv Fq).symm := by
    rw [continuous_iff_continuousAt]; intro c; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real Fq
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq1)
    let S : Set (ℕ → Fq) := (Finset.range N : Set ℕ).pi fun k ↦ ({c k} : Set Fq)
    have hSopen : IsOpen S := isOpen_set_pi (Finset.finite_toSet _) fun k _ ↦ isOpen_discrete _
    refine Filter.mem_of_superset (hSopen.mem_nhds fun _ _ ↦ rfl) fun c' hc' ↦ ?_
    rw [Set.mem_ofPred_eq, dist_tAdicUnitBall_def]
    have hle : infNorm (Fintype.card Fq : ℝ)
        (((tAdicCoeffEquiv Fq).symm c').series - ((tAdicCoeffEquiv Fq).symm c).series) ≤
        (Fintype.card Fq : ℝ) ^ (-(N : ℤ) - 1) := by
      rw [infNorm_le_zpow_iff_forall_coeff_eq_zero hq1]; intro n hn
      rw [HahnSeries.coeff_sub, coeff_series_tAdicCoeffEquiv_symm,
        coeff_series_tAdicCoeffEquiv_symm]
      split_ifs with h1 <;>
        [rw [hc' (n - 1).toNat (Finset.mem_range.mpr (by omega)), sub_self]; exact sub_zero 0]
    have hzpow : (Fintype.card Fq : ℝ) ^ (-(N : ℤ) - 1) ≤ (Fintype.card Fq : ℝ)⁻¹ ^ N := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]; exact (zpow_le_zpow_iff_right₀ hq1).mpr (by omega)
    exact (hle.trans hzpow).trans_lt hN
  rw [← isCompact_univ_iff, ← (tAdicCoeffEquiv Fq).symm.surjective.range_eq]
  exact isCompact_range hcont

/-- `TAdicUnitBall Fq` is a complete metric space. -/
theorem completeSpace_tAdicUnitBall : CompleteSpace (TAdicUnitBall Fq) := inferInstance
/-- `TAdicUnitBall Fq` is a Polish space. -/
theorem polishSpace_tAdicUnitBall : PolishSpace (TAdicUnitBall Fq) := inferInstance
/-- The compact ultrametric space $\mathbb{I}_q$ has the cardinality of the continuum. -/
theorem cardinal_tAdicUnitBall_eq_continuum :
    Cardinal.mk (TAdicUnitBall Fq) = Cardinal.continuum := by
  rw [Cardinal.mk_congr (tAdicCoeffEquiv Fq), Cardinal.mk_arrow, Cardinal.lift_uzero,
    Cardinal.mk_fintype, Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact Cardinal.nat_power_aleph0 (Nat.succ_le_of_lt Fintype.one_lt_card)

lemma toTAdicUnitBall_def (Γ : LaurentSeries Fq) :
    toTAdicUnitBall Fq Γ =
      ⟨infFracPart Fq Γ, fun n hn ↦ by rw [coeff_infFracPart, ite_eq_right (by omega)]⟩ := rfl
@[simp, grind =] theorem series_toTAdicUnitBall (Γ : LaurentSeries Fq) :
    (toTAdicUnitBall Fq Γ).series = infFracPart Fq Γ := rfl
@[simp, grind =] theorem toTAdicUnitBall_series (Θ : TAdicUnitBall Fq) :
    toTAdicUnitBall Fq Θ.series = Θ := TAdicUnitBall.ext (infFracPart_series Θ)
@[simp, grind =] theorem toTAdicUnitBall_infFracPart (Γ : LaurentSeries Fq) :
    toTAdicUnitBall Fq (infFracPart Fq Γ) = toTAdicUnitBall Fq Γ := by ext1; simp
@[simp, grind =] theorem toTAdicUnitBall_toLaurentInf_poly (P : Fq[X]) :
    toTAdicUnitBall Fq (RatFunc.toLaurentInf Fq (algebraMap Fq[X] (RatFunc Fq) P)) = 0 := by
  ext1; simp

/-- Finite-truncation formula for Laurent coefficients of a convergent series in
`TAdicUnitBall Fq`. -/
theorem hasSum_coeff_tAdicUnitBall {f : ℕ → TAdicUnitBall Fq} {s : TAdicUnitBall Fq} {N : ℕ}
    (hf : HasSum f s) (n : ℤ) (hN : ∀ k ≥ N, ‖f k‖ < (Fintype.card Fq : ℝ) ^ (-n)) :
    s.series.coeff n = ∑ k ∈ Finset.range N, (f k).series.coeff n := by
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real Fq
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf.tendsto_sum_nat _
    (zpow_pos (zero_lt_card_real Fq) (-n))
  let M := max N M₀
  have hsub : ((∑ k ∈ Finset.range M, f k).series - s.series).coeff n = 0 :=
    coeff_eq_zero_of_infNorm_lt_zpow hq1 (hM₀ M (le_max_right N M₀))
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hsub
  rw [← hsub, series_sum, HahnSeries.coeff_sum]
  exact (Finset.sum_subset (Finset.range_mono (le_max_left N M₀)) fun k _ hkN ↦
    coeff_eq_zero_of_infNorm_lt_zpow hq1 (hN k (not_lt.mp (mt Finset.mem_range.mpr hkN)))).symm

lemma tAdicCylinder_def {n : ℕ} (w : Fin n → Fq) :
    tAdicCylinder Fq w = {Θ : TAdicUnitBall Fq | infTailCoords Fq n Θ.series = w} := rfl
@[simp, grind =] theorem mem_tAdicCylinder_iff {n : ℕ} {w : Fin n → Fq}
    {Θ : TAdicUnitBall Fq} :
    Θ ∈ tAdicCylinder Fq w ↔ infTailCoords Fq n Θ.series = w := Iff.rfl

/-- Two elements of `TAdicUnitBall Fq` share the first `n` coefficients iff their distance is at
most $q^{-n-1}$. -/
theorem infTailCoords_series_eq_iff_dist_le {n : ℕ} (Θ Φ : TAdicUnitBall Fq) :
    infTailCoords Fq n Θ.series = infTailCoords Fq n Φ.series ↔
      dist Θ Φ ≤ (Fintype.card Fq : ℝ) ^ (-(n : ℤ) - 1) := by
  rw [← sub_eq_zero, ← map_sub, infTailCoords_eq_zero_iff (one_lt_card_real Fq),
    ← series_sub, infFracPart_series, series_sub, dist_tAdicUnitBall_def]
/-- Every cylinder $[w]$ of order `n` equals the closed ultrametric ball of radius $q^{-n-1}$
around any of its elements. -/
theorem tAdicCylinder_eq_closedBall {n : ℕ} {w : Fin n → Fq} {Θ₀ : TAdicUnitBall Fq}
    (hΘ₀ : Θ₀ ∈ tAdicCylinder Fq w) :
    tAdicCylinder Fq w = Metric.closedBall Θ₀ ((Fintype.card Fq : ℝ) ^ (-(n : ℤ) - 1)) := by
  ext Θ; rw [mem_tAdicCylinder_iff, ← mem_tAdicCylinder_iff.mp hΘ₀,
    infTailCoords_series_eq_iff_dist_le, Metric.mem_closedBall]
/-- Every cylinder `tAdicCylinder Fq w` is nonempty. -/
theorem nonempty_tAdicCylinder {n : ℕ} (w : Fin n → Fq) : (tAdicCylinder Fq w).Nonempty := by
  refine ⟨(tAdicCoeffEquiv Fq).symm (fun k ↦ if hk : k < n then w ⟨k, hk⟩ else 0), ?_⟩
  rw [mem_tAdicCylinder_iff]; ext i
  rw [infTailCoords_apply, coeff_series_tAdicCoeffEquiv_symm, ite_eq_left (by omega)]
  have hi : ((i : ℤ) + 1 - 1).toNat = i.1 := by omega
  rw [hi, dite_eq_left i.isLt]
/-- Cylinders in `TAdicUnitBall Fq` are both closed and open. -/
theorem isClopen_tAdicCylinder {n : ℕ} (w : Fin n → Fq) : IsClopen (tAdicCylinder Fq w) := by
  obtain ⟨Θ₀, hΘ₀⟩ := nonempty_tAdicCylinder w; rw [tAdicCylinder_eq_closedBall hΘ₀]
  exact IsUltrametricDist.isClopen_closedBall Θ₀ (zpow_ne_zero _ (card_real_ne_zero Fq))
/-- Cylinders in `TAdicUnitBall Fq` are Borel measurable. -/
theorem measurableSet_tAdicCylinder {n : ℕ} (w : Fin n → Fq) :
    MeasurableSet (tAdicCylinder Fq w) := (isClopen_tAdicCylinder w).isClosed.measurableSet
/-- Distinct words of length `n` determine disjoint cylinders in `TAdicUnitBall Fq`. -/
theorem disjoint_tAdicCylinder_of_ne {n : ℕ} {w₁ w₂ : Fin n → Fq} (h : w₁ ≠ w₂) :
    Disjoint (tAdicCylinder Fq w₁) (tAdicCylinder Fq w₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (h₁.symm.trans h₂)
/-- Every cylinder of order `n` in `TAdicUnitBall Fq` has exact diameter $q^{-(n+1)}$. -/
theorem diam_tAdicCylinder {n : ℕ} (w : Fin n → Fq) :
    Metric.diam (tAdicCylinder Fq w) = (Fintype.card Fq : ℝ) ^ (-(n : ℤ) - 1) := by
  obtain ⟨Θ₀, hΘ₀⟩ := nonempty_tAdicCylinder w
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (zpow_nonneg (zero_le_card_real Fq) _)
    fun Θ hΘ Φ hΦ ↦ (infTailCoords_series_eq_iff_dist_le Θ Φ).mp
      ((mem_tAdicCylinder_iff.mp hΘ).trans (mem_tAdicCylinder_iff.mp hΦ).symm)) ?_
  let δ : TAdicUnitBall Fq :=
    ⟨HahnSeries.single ((n : ℤ) + 1) 1, fun m hm ↦ HahnSeries.coeff_single_of_ne (by omega)⟩
  have hΘ₁ : Θ₀ + δ ∈ tAdicCylinder Fq w := by
    rw [mem_tAdicCylinder_iff, series_add, map_add, mem_tAdicCylinder_iff.mp hΘ₀]
    have hδ : infTailCoords Fq n δ.series = 0 := by
      ext i; rw [infTailCoords_apply, Pi.zero_apply]; exact HahnSeries.coeff_single_of_ne (by omega)
    rw [hδ, add_zero]
  have hdist : dist (Θ₀ + δ) Θ₀ = (Fintype.card Fq : ℝ) ^ (-(n : ℤ) - 1) := by
    rw [dist_tAdicUnitBall_def, series_add, add_sub_cancel_left,
      infNorm_single _ (one_ne_zero : (1 : Fq) ≠ 0)]; congr 1; omega
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ _)) hΘ₁ hΘ₀
/-- Any subset $U \subseteq \mathbb{I}_q$ of diameter at most $q^{-(n+1)}$ is contained in a
cylinder of order `n`. -/
theorem exists_subset_tAdicCylinder_of_diam_le {n : ℕ} {U : Set (TAdicUnitBall Fq)}
    (hU : Metric.diam U ≤ (Fintype.card Fq : ℝ) ^ (-(n : ℤ) - 1)) :
    ∃ w : Fin n → Fq, U ⊆ tAdicCylinder Fq w := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨Θ₀, hΘ₀⟩
  · exact ⟨0, Set.empty_subset _⟩
  · refine ⟨infTailCoords Fq n Θ₀.series, fun Θ hΘ ↦ ?_⟩
    rw [tAdicCylinder_eq_closedBall (mem_tAdicCylinder_iff.mpr rfl), Metric.mem_closedBall]
    exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ _))
      hΘ hΘ₀).trans hU
end UnitBallTopologyAndCylinders

/-! ### $t$-adic Diophantine mark $m_t(\Theta)$ and exceptional set $E_q^{(t)}$ -/

/-- The $t$-adic Diophantine mark
$m_t(\Theta) = \inf_{0 \neq Q \in \mathbb{F}_q[t]} |Q|\,|Q|_t\,|\langle Q \Theta \rangle|$. -/
noncomputable def tAdicMark (Fq : Type*) [Field Fq] [Fintype Fq] (Θ : TAdicUnitBall Fq) : ℝ :=
  tAdicLittlewoodInf (Fintype.card Fq : ℝ) Θ.series
lemma tAdicMark_def (Fq : Type*) [Field Fq] [Fintype Fq] (Θ : TAdicUnitBall Fq) :
    tAdicMark Fq Θ = tAdicLittlewoodInf (Fintype.card Fq : ℝ) Θ.series := rfl

/-- The exceptional set $E_q^{(t)} = \{\Theta \in \mathbb{I}_q : m_t(\Theta) > 0\}$. -/
def tAdicExceptionalSet (Fq : Type*) [Field Fq] [Fintype Fq] : Set (TAdicUnitBall Fq) :=
  {Θ : TAdicUnitBall Fq | 0 < tAdicMark Fq Θ}
lemma tAdicExceptionalSet_def (Fq : Type*) [Field Fq] [Fintype Fq] :
    tAdicExceptionalSet Fq = {Θ : TAdicUnitBall Fq | 0 < tAdicMark Fq Θ} := rfl

section MarkAndExceptionalSet
variable {Fq : Type*} [Field Fq] [Fintype Fq]
@[simp, grind =] theorem mem_tAdicExceptionalSet_iff {Θ : TAdicUnitBall Fq} :
    Θ ∈ tAdicExceptionalSet Fq ↔ 0 < tAdicMark Fq Θ := Iff.rfl
/-- The $t$-adic mark $m_t(\Theta)$ is nonnegative for every $\Theta \in \mathbb{I}_q$. -/
theorem tAdicMark_nonneg (Θ : TAdicUnitBall Fq) : 0 ≤ tAdicMark Fq Θ := by
  rw [tAdicMark_def, tAdicLittlewoodInf_def]
  exact padicLittlewoodInf_nonneg (zero_le_card_real Fq) Polynomial.X Θ.series
/-- Testing $Q = 1$ bounds $m_t(\Theta)$ above by $q^{-1}$. -/
theorem tAdicMark_le_inv_card (Θ : TAdicUnitBall Fq) :
    tAdicMark Fq Θ ≤ (Fintype.card Fq : ℝ)⁻¹ := by
  rw [tAdicMark_def, tAdicLittlewoodInf_def]
  refine (padicLittlewoodInf_le_of_ne_zero (zero_le_card_real Fq) Polynomial.X Θ.series
    (one_ne_zero : (1 : Fq[X]) ≠ 0)).trans ?_
  rw [padicLittlewoodProd_def, map_one, map_one, infNorm_one, polyPadicNorm_X _ one_ne_zero,
    Polynomial.natTrailingDegree_one, Nat.cast_zero, neg_zero, zpow_zero, one_mul, one_mul,
    one_mul, ← zpow_neg_one]
  exact infNorm_infFracPart_le_zpow_neg_one (one_lt_card_real Fq) Θ.series
/-- An element $\Theta \in \mathbb{I}_q$ lies in $E_q^{(t)}$ iff its series fails
`SatisfiesTAdicLittlewood`. -/
theorem mem_tAdicExceptionalSet_iff_not_satisfiesTAdicLittlewood {Θ : TAdicUnitBall Fq} :
    Θ ∈ tAdicExceptionalSet Fq ↔ ¬ SatisfiesTAdicLittlewood (Fintype.card Fq : ℝ) Θ.series := by
  rw [mem_tAdicExceptionalSet_iff, satisfiesTAdicLittlewood_def, satisfiesPadicLittlewood_def,
    ← tAdicLittlewoodInf_def, ← tAdicMark_def]
  exact ⟨fun h h0 ↦ h.ne' h0, fun h ↦ lt_of_le_of_ne (tAdicMark_nonneg Θ) (Ne.symm h)⟩
/-- Lower-bound characterization of $m_t(\Theta)$ via products $|M|\,|\langle M t^k \Theta \rangle|$
over nonzero $M \in \mathbb{F}_q[t]$ and $k \ge 0$. -/
theorem le_tAdicMark_iff_forall_poly_pow {c : ℝ} {Θ : TAdicUnitBall Fq} :
    c ≤ tAdicMark Fq Θ ↔ ∀ (M : Fq[X]), M ≠ 0 → ∀ k : ℕ,
      c ≤ infNorm (Fintype.card Fq : ℝ)
            (RatFunc.toLaurentInf Fq (algebraMap Fq[X] (RatFunc Fq) M)) *
          infNorm (Fintype.card Fq : ℝ)
            (infFracPart Fq (RatFunc.toLaurentInf Fq
              (algebraMap Fq[X] (RatFunc Fq) (M * Polynomial.X ^ k)) * Θ.series)) := by
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real Fq
  have hq0 : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) := zero_le_card_real Fq
  have hqne : (Fintype.card Fq : ℝ) ≠ 0 := card_real_ne_zero Fq
  rw [tAdicMark_def, tAdicLittlewoodInf_def, le_padicLittlewoodInf_iff hq0]
  constructor
  · intro hc M hM k
    have hXk : (Polynomial.X : Fq[X]) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
    have hQ : M * Polynomial.X ^ k ≠ 0 := mul_ne_zero hM hXk
    refine (hc (M * Polynomial.X ^ k) hQ).trans ?_
    rw [padicLittlewoodProd_def]; refine mul_le_mul_of_nonneg_right ?_ (infNorm_nonneg hq0 _)
    rw [infNorm_mul_polyPadicNorm_X hqne hQ, infNorm_toLaurentInf_poly _ hM,
      Polynomial.natDegree_mul hM hXk, Polynomial.natDegree_X_pow,
      Polynomial.natTrailingDegree_mul hM hXk, Polynomial.natTrailingDegree_X_pow, ← zpow_natCast]
    exact (zpow_le_zpow_iff_right₀ hq1).mpr (by omega)
  · intro h Q hQ
    obtain ⟨M, hM0, hQeq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hQ
    have hM : M ≠ 0 := fun hm ↦ hM0 (by simp [hm])
    have hXk : (Polynomial.X : Fq[X]) ^ Q.natTrailingDegree ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    refine (h M hM Q.natTrailingDegree).trans_eq ?_
    rw [padicLittlewoodProd_def, mul_comm M, ← hQeq]; congr 1
    rw [infNorm_toLaurentInf_poly _ hM, infNorm_mul_polyPadicNorm_X hqne hQ, ← zpow_natCast]
    have hdeg : Q.natDegree = Q.natTrailingDegree + M.natDegree := by
      conv_lhs => rw [hQeq]; rw [Polynomial.natDegree_mul hXk hM, Polynomial.natDegree_X_pow]
    congr 1; omega

/-- Equivalent infimum representation of $m_t(\Theta)$ over nonzero $M \in \mathbb{F}_q[t]$ and
$k \ge 0$. -/
theorem tAdicMark_eq_iInf_poly_pow (Θ : TAdicUnitBall Fq) :
    tAdicMark Fq Θ = ⨅ (M : {f : Fq[X] // f ≠ 0}) (k : ℕ),
      infNorm (Fintype.card Fq : ℝ)
        (RatFunc.toLaurentInf Fq (algebraMap Fq[X] (RatFunc Fq) M.1)) *
      infNorm (Fintype.card Fq : ℝ)
        (infFracPart Fq (RatFunc.toLaurentInf Fq
          (algebraMap Fq[X] (RatFunc Fq) (M.1 * Polynomial.X ^ k)) * Θ.series)) := by
  have hq0 : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) := zero_le_card_real Fq
  let F : {f : Fq[X] // f ≠ 0} → ℕ → ℝ := fun M k ↦
    infNorm (Fintype.card Fq : ℝ) (toInf Fq M.1) *
    infNorm (Fintype.card Fq : ℝ) (infFracPart Fq (toInf Fq (M.1 * Polynomial.X ^ k) * Θ.series))
  have hF_nonneg : ∀ M k, 0 ≤ F M k := fun M k ↦
    mul_nonneg (infNorm_nonneg hq0 _) (infNorm_nonneg hq0 _)
  have : Nonempty {f : Fq[X] // f ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine le_antisymm (le_ciInf fun M ↦ le_ciInf fun k ↦
    (le_tAdicMark_iff_forall_poly_pow.mp le_rfl) M.1 M.2 k) ?_
  rw [le_tAdicMark_iff_forall_poly_pow]; intro M hM k
  have hbdd1 : BddBelow (Set.range fun M' : {f : Fq[X] // f ≠ 0} ↦ ⨅ j : ℕ, F M' j) :=
    ⟨0, Set.forall_mem_range.mpr fun M' ↦ Real.iInf_nonneg (hF_nonneg M')⟩
  have hbdd2 : BddBelow (Set.range (F ⟨M, hM⟩)) :=
    ⟨0, Set.forall_mem_range.mpr (hF_nonneg ⟨M, hM⟩)⟩
  exact (ciInf_le hbdd1 ⟨M, hM⟩).trans (ciInf_le hbdd2 k)
private lemma continuous_toTAdicUnitBall_poly_mul (P : Fq[X]) :
    Continuous (fun Φ : TAdicUnitBall Fq ↦ toTAdicUnitBall Fq (toInf Fq P * Φ.series)) := by
  let L := infNorm (Fintype.card Fq : ℝ) (toInf Fq P)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun Φ₁ Φ₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal L (infNorm_nonneg (zero_le_card_real Fq) _), dist_tAdicUnitBall_def,
    series_toTAdicUnitBall, series_toTAdicUnitBall, ← map_sub, ← mul_sub]
  exact (infNorm_infFracPart_le (one_lt_card_real Fq) _).trans_eq
    (by rw [infNorm_mul (card_real_ne_zero Fq), dist_tAdicUnitBall_def])
/-- For every real threshold $c$, the superlevel set $\{\Phi \in \mathbb{I}_q : m_t(\Phi) \ge c\}$
is closed in $\mathbb{I}_q$. -/
theorem isClosed_setOf_le_tAdicMark (c : ℝ) :
    IsClosed {Φ : TAdicUnitBall Fq | c ≤ tAdicMark Fq Φ} := by
  have heq : {Φ : TAdicUnitBall Fq | c ≤ tAdicMark Fq Φ} =
      ⋂ (M : {f : Fq[X] // f ≠ 0}) (k : ℕ),
        {Φ : TAdicUnitBall Fq | c ≤ infNorm (Fintype.card Fq : ℝ) (toInf Fq M.1) *
          ‖toTAdicUnitBall Fq (toInf Fq (M.1 * Polynomial.X ^ k) * Φ.series)‖} := by
    ext Φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall,
      le_tAdicMark_iff_forall_poly_pow, norm_tAdicUnitBall_def, series_toTAdicUnitBall, toInf_apply]
  rw [heq]
  exact isClosed_iInter fun M ↦ isClosed_iInter fun k ↦ isClosed_le continuous_const
    (continuous_const.mul (continuous_norm.comp
      (continuous_toTAdicUnitBall_poly_mul (M.1 * Polynomial.X ^ k))))
end MarkAndExceptionalSet
/-! ### Left shift $T$, orbit closure $K(\Theta)$, return times, and inverse branches -/

/-- The one-sided left shift $T : \mathbb{I}_q \to \mathbb{I}_q$ sending $\Theta$ to
$\langle t \Theta \rangle$. -/
noncomputable def tAdicShift (Fq : Type*) [Field Fq] [Fintype Fq] :
    TAdicUnitBall Fq →ₗ[Fq] TAdicUnitBall Fq where
  toFun Θ := toTAdicUnitBall Fq (HahnSeries.single (-1) 1 * Θ.series)
  map_add' Θ₁ Θ₂ := by
    ext1; rw [series_toTAdicUnitBall, series_add, series_add, series_toTAdicUnitBall,
      series_toTAdicUnitBall, mul_add, map_add]
  map_smul' c Θ := by
    ext1; rw [series_toTAdicUnitBall, series_smul, series_smul, series_toTAdicUnitBall,
      mul_smul_comm, map_smul, RingHom.id_apply]
lemma tAdicShift_def {Fq : Type*} [Field Fq] [Fintype Fq] (Θ : TAdicUnitBall Fq) :
    tAdicShift Fq Θ = toTAdicUnitBall Fq (HahnSeries.single (-1) 1 * Θ.series) := rfl

/-- The forward orbit closure $K(\Theta) = \overline{\{T^j \Theta : j \ge 0\}}$ in
$\mathbb{I}_q$. -/
noncomputable def tAdicOrbitClosure (Fq : Type*) [Field Fq] [Fintype Fq]
    (Θ : TAdicUnitBall Fq) : Set (TAdicUnitBall Fq) :=
  closure (Set.range fun j : ℕ ↦ (tAdicShift Fq)^[j] Θ)

/-- The integer return-time constant $C(\Theta) = \lceil \log_q(1 / m_t(\Theta)) \rceil$. -/
noncomputable def tAdicReturnConst (Fq : Type*) [Field Fq] [Fintype Fq]
    (Θ : TAdicUnitBall Fq) : ℕ :=
  ⌈Real.logb (Fintype.card Fq : ℝ) (1 / tAdicMark Fq Θ)⌉₊

section ShiftAndOrbitClosure
variable {Fq : Type*} [Field Fq] [Fintype Fq]

@[grind =] theorem series_tAdicShift (Θ : TAdicUnitBall Fq) :
    (tAdicShift Fq Θ).series = infFracPart Fq (HahnSeries.single (-1) 1 * Θ.series) := rfl
@[simp, grind =] theorem coeff_tAdicShift (Θ : TAdicUnitBall Fq) {n : ℤ} (hn : 1 ≤ n) :
    (tAdicShift Fq Θ).series.coeff n = Θ.series.coeff (n + 1) := by
  rw [series_tAdicShift, coeff_infFracPart, ite_eq_left hn, HahnSeries.coeff_single_mul,
    sub_neg_eq_add, one_mul]

/-- The left shift `tAdicShift Fq` expands distances by at most $q$. -/
theorem dist_tAdicShift_le (Θ₁ Θ₂ : TAdicUnitBall Fq) :
    dist (tAdicShift Fq Θ₁) (tAdicShift Fq Θ₂) ≤ (Fintype.card Fq : ℝ) * dist Θ₁ Θ₂ := by
  rw [dist_tAdicUnitBall_def, series_tAdicShift, series_tAdicShift, ← map_sub, ← mul_sub]
  refine (infNorm_infFracPart_le (one_lt_card_real Fq) _).trans ?_
  rw [infNorm_mul (card_real_ne_zero Fq), infNorm_single _ (one_ne_zero : (1 : Fq) ≠ 0),
    neg_neg, zpow_one, dist_tAdicUnitBall_def]
/-- Continuity of the one-sided left shift `tAdicShift Fq`. -/
theorem continuous_tAdicShift : Continuous (tAdicShift Fq) := by
  have hEq : (tAdicShift Fq : TAdicUnitBall Fq → TAdicUnitBall Fq) =
      fun Φ ↦ toTAdicUnitBall Fq (toInf Fq Polynomial.X * Φ.series) := by
    funext Φ; rw [tAdicShift_def, toInf_X]
  rw [hEq]; exact continuous_toTAdicUnitBall_poly_mul Polynomial.X
/-- Underlying series of the $j$-th shift iterate $T^j \Theta = \langle t^j \Theta \rangle$. -/
theorem series_tAdicShift_iterate (j : ℕ) (Θ : TAdicUnitBall Fq) :
    ((tAdicShift Fq)^[j] Θ).series =
      infFracPart Fq (RatFunc.toLaurentInf Fq
        (algebraMap Fq[X] (RatFunc Fq) (Polynomial.X ^ j)) * Θ.series) := by
  rw [← toInf_apply]
  induction j with
  | zero => simp [infFracPart_series]
  | succ j ih =>
    rw [Function.iterate_succ_apply', series_tAdicShift, ← toInf_X, ih,
      infFracPart_toInf_mul_infFracPart, ← mul_assoc, ← map_mul, ← pow_succ']
/-- Shift stability of the $t$-adic mark: $m_t(T^j \Theta) \ge m_t(\Theta)$ for every $j \ge 0$. -/
theorem tAdicMark_le_tAdicShift_iterate (j : ℕ) (Θ : TAdicUnitBall Fq) :
    tAdicMark Fq Θ ≤ tAdicMark Fq ((tAdicShift Fq)^[j] Θ) := by
  rw [le_tAdicMark_iff_forall_poly_pow]; intro M hM k
  rw [series_tAdicShift_iterate]; simp_rw [← toInf_apply]
  rw [infFracPart_toInf_mul_infFracPart, ← mul_assoc, ← map_mul (toInf Fq), mul_assoc M, ← pow_add]
  simpa only [toInf_apply] using (le_tAdicMark_iff_forall_poly_pow.mp le_rfl) M hM (k + j)
lemma tAdicOrbitClosure_def (Θ : TAdicUnitBall Fq) :
    tAdicOrbitClosure Fq Θ = closure (Set.range fun j : ℕ ↦ (tAdicShift Fq)^[j] Θ) := rfl
/-- Every forward shift iterate $T^j \Theta$ belongs to `tAdicOrbitClosure Fq Θ`. -/
theorem tAdicShift_iterate_mem_tAdicOrbitClosure (j : ℕ) (Θ : TAdicUnitBall Fq) :
    (tAdicShift Fq)^[j] Θ ∈ tAdicOrbitClosure Fq Θ := subset_closure ⟨j, rfl⟩
/-- The base point $\Theta$ belongs to its orbit closure `tAdicOrbitClosure Fq Θ`. -/
theorem self_mem_tAdicOrbitClosure (Θ : TAdicUnitBall Fq) :
    Θ ∈ tAdicOrbitClosure Fq Θ := tAdicShift_iterate_mem_tAdicOrbitClosure 0 Θ
/-- The orbit closure `tAdicOrbitClosure Fq Θ` is closed. -/
theorem isClosed_tAdicOrbitClosure (Θ : TAdicUnitBall Fq) :
    IsClosed (tAdicOrbitClosure Fq Θ) := isClosed_closure
/-- The orbit closure `tAdicOrbitClosure Fq Θ` is compact. -/
theorem isCompact_tAdicOrbitClosure (Θ : TAdicUnitBall Fq) :
    IsCompact (tAdicOrbitClosure Fq Θ) := (isClosed_tAdicOrbitClosure Θ).isCompact
/-- The orbit closure `tAdicOrbitClosure Fq Θ` is nonempty. -/
theorem nonempty_tAdicOrbitClosure (Θ : TAdicUnitBall Fq) :
    (tAdicOrbitClosure Fq Θ).Nonempty := ⟨Θ, self_mem_tAdicOrbitClosure Θ⟩
/-- Forward invariance of the orbit closure $K(\Theta)$ under the shift $T$. -/
theorem mapsTo_tAdicShift_tAdicOrbitClosure (Θ : TAdicUnitBall Fq) :
    Set.MapsTo (tAdicShift Fq) (tAdicOrbitClosure Fq Θ) (tAdicOrbitClosure Fq Θ) := by
  have hrange : Set.MapsTo (tAdicShift Fq) (Set.range fun j : ℕ ↦ (tAdicShift Fq)^[j] Θ)
      (Set.range fun j : ℕ ↦ (tAdicShift Fq)^[j] Θ) := by
    rintro _ ⟨j, rfl⟩; exact ⟨j + 1, by simp only [Function.iterate_succ_apply']⟩
  exact hrange.closure continuous_tAdicShift
/-- Closure stability of the $t$-adic mark: every $\Phi \in K(\Theta)$ satisfies
$m_t(\Phi) \ge m_t(\Theta)$. -/
theorem tAdicOrbitClosure_subset_setOf_le_tAdicMark (Θ : TAdicUnitBall Fq) :
    tAdicOrbitClosure Fq Θ ⊆ {Φ : TAdicUnitBall Fq | tAdicMark Fq Θ ≤ tAdicMark Fq Φ} := by
  refine closure_minimal ?_ (isClosed_setOf_le_tAdicMark (tAdicMark Fq Θ))
  rintro _ ⟨j, rfl⟩; exact tAdicMark_le_tAdicShift_iterate j Θ

/-- Uniform cylinder return-time lower bound on $K(\Theta)$: if $m_t(\Theta) > 0$,
$\Phi \in K(\Theta)$, $d \ge 1$, and both $\Phi$ and $T^d \Phi$ belong to a cylinder $[w]$ of
order $n$, then $d \ge n + 1 - \log_q(1 / m_t(\Theta))$. -/
theorem le_of_mem_tAdicOrbitClosure_mem_tAdicCylinder {Θ Φ : TAdicUnitBall Fq} {d n : ℕ}
    {w : Fin n → Fq} (hΘ : 0 < tAdicMark Fq Θ) (hΦ : Φ ∈ tAdicOrbitClosure Fq Θ) (hd : 1 ≤ d)
    (hΦw : Φ ∈ tAdicCylinder Fq w) (hdw : (tAdicShift Fq)^[d] Φ ∈ tAdicCylinder Fq w) :
    (n : ℝ) + 1 - Real.logb (Fintype.card Fq) (1 / tAdicMark Fq Θ) ≤ (d : ℝ) := by
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real Fq
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := zero_lt_card_real Fq
  have hcΦ : tAdicMark Fq Θ ≤ tAdicMark Fq Φ :=
    tAdicOrbitClosure_subset_setOf_le_tAdicMark Θ hΦ
  have hdeg_lt : (1 : Fq[X]).natDegree < (Polynomial.X ^ d : Fq[X]).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
  have hMne : (Polynomial.X ^ d - 1 : Fq[X]) ≠ 0 := fun h0 ↦
    hdeg_lt.ne' (congrArg Polynomial.natDegree (sub_eq_zero.mp h0))
  have hMdeg : (Polynomial.X ^ d - 1 : Fq[X]).natDegree = d := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hprod := (le_tAdicMark_iff_forall_poly_pow.mp hcΦ) (Polynomial.X ^ d - 1) hMne 0
  rw [pow_zero, mul_one, infNorm_toLaurentInf_poly _ hMne, hMdeg, map_sub, map_sub, sub_mul,
    map_one, map_one, one_mul, map_sub, ← series_tAdicShift_iterate d Φ, infFracPart_series Φ,
    ← dist_tAdicUnitBall_def] at hprod
  have hdist : dist ((tAdicShift Fq)^[d] Φ) Φ ≤ (Fintype.card Fq : ℝ) ^ (-(n : ℤ) - 1) := by
    rw [← infTailCoords_series_eq_iff_dist_le, mem_tAdicCylinder_iff.mp hdw,
      mem_tAdicCylinder_iff.mp hΦw]
  have hczpow : tAdicMark Fq Θ ≤ (Fintype.card Fq : ℝ) ^ ((d : ℤ) - (n : ℤ) - 1) := by
    refine hprod.trans ?_
    calc ((Fintype.card Fq : ℝ) ^ d) * dist ((tAdicShift Fq)^[d] Φ) Φ
        ≤ ((Fintype.card Fq : ℝ) ^ (d : ℤ)) * ((Fintype.card Fq : ℝ) ^ (-(n : ℤ) - 1)) := by
          rw [zpow_natCast]; exact mul_le_mul_of_nonneg_left hdist (pow_nonneg hq0.le d)
      _ = (Fintype.card Fq : ℝ) ^ ((d : ℤ) - (n : ℤ) - 1) := by
          rw [← zpow_add₀ hq0.ne']; congr 1; omega
  have hinv : (Fintype.card Fq : ℝ) ^ ((n : ℤ) + 1 - (d : ℤ)) ≤ 1 / tAdicMark Fq Θ := by
    have h1 := one_div_le_one_div_of_le hΘ hczpow
    rwa [one_div, ← zpow_neg, show -((d : ℤ) - (n : ℤ) - 1) = (n : ℤ) + 1 - (d : ℤ) by omega] at h1
  have hlog := Real.logb_le_logb_of_le hq1 (zpow_pos hq0 _) hinv
  rw [← Real.rpow_intCast, Real.logb_rpow hq0 hq1.ne'] at hlog
  push_cast at hlog; linarith

/-- Orbit return-time lower bound: if $m_t(\Theta) > 0$, $i < j$, and both $T^i \Theta$ and
$T^j \Theta$ lie in `tAdicCylinder Fq w` ($w : \mathrm{Fin}\,n \to \mathbb{F}_q$), then
$j - i \ge n + 1 - \log_q(1 / m_t(\Theta))$. -/
theorem le_sub_of_tAdicShift_mem_tAdicCylinder {Θ : TAdicUnitBall Fq} {i j n : ℕ}
    {w : Fin n → Fq} (hΘ : 0 < tAdicMark Fq Θ) (hij : i < j)
    (hi : (tAdicShift Fq)^[i] Θ ∈ tAdicCylinder Fq w)
    (hj : (tAdicShift Fq)^[j] Θ ∈ tAdicCylinder Fq w) :
    (n : ℝ) + 1 - Real.logb (Fintype.card Fq) (1 / tAdicMark Fq Θ) ≤ (j : ℝ) - (i : ℝ) := by
  have hiter : (tAdicShift Fq)^[j - i] ((tAdicShift Fq)^[i] Θ) = (tAdicShift Fq)^[j] Θ := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  have hbound := le_of_mem_tAdicOrbitClosure_mem_tAdicCylinder hΘ
    (tAdicShift_iterate_mem_tAdicOrbitClosure i Θ) (by omega : 1 ≤ j - i) hi (hiter ▸ hj)
  rwa [Nat.cast_sub hij.le] at hbound

lemma tAdicReturnConst_def (Θ : TAdicUnitBall Fq) :
    tAdicReturnConst Fq Θ = ⌈Real.logb (Fintype.card Fq : ℝ) (1 / tAdicMark Fq Θ)⌉₊ := rfl
/-- When $m_t(\Theta) > 0$, `(tAdicReturnConst Fq Θ : ℤ)` agrees with the integer ceiling
`⌈Real.logb (Fintype.card Fq) (1 / tAdicMark Fq Θ)⌉`. -/
theorem coe_tAdicReturnConst_eq_intCeil {Θ : TAdicUnitBall Fq} (hΘ : 0 < tAdicMark Fq Θ) :
    (tAdicReturnConst Fq Θ : ℤ) =
      ⌈Real.logb (Fintype.card Fq : ℝ) (1 / tAdicMark Fq Θ)⌉ := by
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real Fq
  have h1le : (1 : ℝ) ≤ 1 / tAdicMark Fq Θ :=
    (one_le_div hΘ).mpr ((tAdicMark_le_inv_card Θ).trans (inv_le_one_of_one_le₀ hq1.le))
  exact Int.natCast_ceil_eq_ceil (Real.logb_nonneg hq1 h1le)

/-- For $n > C(\Theta)$, the relative preimages $K(\Theta) \cap T^{-i}[w]$
($0 \le i \le n - C(\Theta)$) of any length-$n$ cylinder $[w]$ are pairwise disjoint. -/
theorem pairwiseDisjoint_preimage_tAdicCylinder {Θ : TAdicUnitBall Fq}
    (hΘ : 0 < tAdicMark Fq Θ) {n : ℕ} (hn : tAdicReturnConst Fq Θ < n) (w : Fin n → Fq) :
    (Set.Iic (n - tAdicReturnConst Fq Θ)).PairwiseDisjoint
      fun i : ℕ ↦ tAdicOrbitClosure Fq Θ ∩ (tAdicShift Fq)^[i] ⁻¹' tAdicCylinder Fq w := by
  intro i hi j hj hij
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun Φ hΦi hΦj ↦ ?_
  have hΨ : (tAdicShift Fq)^[i] Φ ∈ tAdicOrbitClosure Fq Θ :=
    ((mapsTo_tAdicShift_tAdicOrbitClosure Θ).iterate i) hΦi.1
  have hiter : (tAdicShift Fq)^[j - i] ((tAdicShift Fq)^[i] Φ) = (tAdicShift Fq)^[j] Φ := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
  have hbound := le_of_mem_tAdicOrbitClosure_mem_tAdicCylinder hΘ hΨ (by omega : 1 ≤ j - i)
    hΦi.2 (hiter ▸ hΦj.2)
  have hceil : Real.logb (Fintype.card Fq : ℝ) (1 / tAdicMark Fq Θ) ≤
      (tAdicReturnConst Fq Θ : ℝ) := Nat.le_ceil _
  have hjle : j ≤ n - tAdicReturnConst Fq Θ := Set.mem_Iic.mp hj
  have hdle : ((j - i : ℕ) : ℝ) ≤ (n : ℝ) - (tAdicReturnConst Fq Θ : ℝ) := by
    calc ((j - i : ℕ) : ℝ)
        ≤ ((n - tAdicReturnConst Fq Θ : ℕ) : ℝ) := by exact_mod_cast (by omega : j - i ≤ _)
      _ = (n : ℝ) - (tAdicReturnConst Fq Θ : ℝ) := Nat.cast_sub hn.le
  linarith
end ShiftAndOrbitClosure

/-! ### Inverse similarity branches $S_a$ and $S_w$ -/

/-- The single-letter inverse shift branch $S_a(\Phi) = a t^{-1} + t^{-1} \Phi$. -/
noncomputable def tAdicInvBranch (Fq : Type*) [Field Fq] [Fintype Fq] (a : Fq)
    (Φ : TAdicUnitBall Fq) : TAdicUnitBall Fq where
  series := HahnSeries.single 1 a + HahnSeries.single 1 1 * Φ.series
  coeff_eq_zero_of_le_zero n hn := by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega), zero_add,
      HahnSeries.coeff_single_mul, one_mul]
    exact Φ.coeff_eq_zero_of_le_zero (n - 1) (by omega)

/-- Word-iterated inverse similarity branch $S_w : \mathbb{I}_q \to \mathbb{I}_q$ prepending
`w : Fin m → Fq` to `Φ`. -/
noncomputable def tAdicWordBranch (Fq : Type*) [Field Fq] [Fintype Fq] :
    ∀ {m : ℕ}, (Fin m → Fq) → TAdicUnitBall Fq → TAdicUnitBall Fq
  | 0, _, Φ => Φ
  | _ + 1, w, Φ => tAdicInvBranch Fq (w 0) (tAdicWordBranch Fq (Fin.tail w) Φ)

section InverseBranches
variable {Fq : Type*} [Field Fq] [Fintype Fq]

lemma tAdicInvBranch_def (a : Fq) (Φ : TAdicUnitBall Fq) :
    (tAdicInvBranch Fq a Φ).series = HahnSeries.single 1 a + HahnSeries.single 1 1 * Φ.series :=
  rfl
@[grind =] theorem series_tAdicInvBranch (a : Fq) (Φ : TAdicUnitBall Fq) :
    (tAdicInvBranch Fq a Φ).series = HahnSeries.single 1 a + HahnSeries.single 1 1 * Φ.series :=
  rfl
@[simp, grind =] theorem coeff_tAdicInvBranch_one (a : Fq) (Φ : TAdicUnitBall Fq) :
    (tAdicInvBranch Fq a Φ).series.coeff 1 = a := by
  rw [series_tAdicInvBranch, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_mul, sub_self, Φ.coeff_eq_zero_of_le_zero 0 le_rfl, mul_zero,
    add_zero]
@[simp, grind =] theorem coeff_tAdicInvBranch_of_two_le (a : Fq) (Φ : TAdicUnitBall Fq)
    {n : ℤ} (hn : 2 ≤ n) :
    (tAdicInvBranch Fq a Φ).series.coeff n = Φ.series.coeff (n - 1) := by
  rw [series_tAdicInvBranch, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega),
    zero_add, HahnSeries.coeff_single_mul, one_mul]

/-- Each inverse branch `tAdicInvBranch Fq a` is a contracting similarity of ratio $q^{-1}$. -/
theorem dist_tAdicInvBranch (a : Fq) (Φ₁ Φ₂ : TAdicUnitBall Fq) :
    dist (tAdicInvBranch Fq a Φ₁) (tAdicInvBranch Fq a Φ₂) =
      (Fintype.card Fq : ℝ)⁻¹ * dist Φ₁ Φ₂ := by
  rw [dist_tAdicUnitBall_def, series_tAdicInvBranch, series_tAdicInvBranch]
  have hsub : (HahnSeries.single 1 a + HahnSeries.single 1 1 * Φ₁.series) -
      (HahnSeries.single 1 a + HahnSeries.single 1 1 * Φ₂.series) =
      HahnSeries.single 1 1 * (Φ₁.series - Φ₂.series) := by ring
  rw [hsub, infNorm_mul (card_real_ne_zero Fq),
    infNorm_single _ (one_ne_zero : (1 : Fq) ≠ 0), zpow_neg_one, dist_tAdicUnitBall_def]
/-- Left-inverse identity $T(S_a(\Phi)) = \Phi$. -/
@[simp, grind =] theorem tAdicShift_tAdicInvBranch (a : Fq) (Φ : TAdicUnitBall Fq) :
    tAdicShift Fq (tAdicInvBranch Fq a Φ) = Φ := by
  ext n; by_cases hn : 1 ≤ n
  · rw [coeff_tAdicShift _ hn, coeff_tAdicInvBranch_of_two_le a Φ (by omega), add_sub_cancel_right]
  · rw [(tAdicShift Fq (tAdicInvBranch Fq a Φ)).coeff_eq_zero_of_le_zero n (by omega),
      Φ.coeff_eq_zero_of_le_zero n (by omega)]
private lemma toInf_X_mul_series_tAdicInvBranch (a : Fq) (Φ : TAdicUnitBall Fq) :
    toInf Fq Polynomial.X * (tAdicInvBranch Fq a Φ).series =
      toInf Fq (Polynomial.C a) + Φ.series := by
  rw [toInf_X, series_tAdicInvBranch, mul_add, HahnSeries.single_mul_single, neg_add_cancel,
    one_mul, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
    HahnSeries.single_zero_one, one_mul, toInf_apply, RatFunc.algebraMap_C,
    RatFunc.toLaurentInf_C, HahnSeries.C_apply]
/-- Prefix stability of the $t$-adic mark: $m_t(S_a \Phi) \ge q^{-1} m_t(\Phi)$. -/
theorem inv_card_mul_tAdicMark_le_tAdicInvBranch (a : Fq) (Φ : TAdicUnitBall Fq) :
    (Fintype.card Fq : ℝ)⁻¹ * tAdicMark Fq Φ ≤ tAdicMark Fq (tAdicInvBranch Fq a Φ) := by
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := zero_lt_card_real Fq
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real Fq
  rw [le_tAdicMark_iff_forall_poly_pow]; intro M hM k; simp_rw [← toInf_apply]
  rcases k with _ | m
  · rw [pow_zero, mul_one]
    let z : TAdicUnitBall Fq := toTAdicUnitBall Fq (toInf Fq M * (tAdicInvBranch Fq a Φ).series)
    have hshift : (tAdicShift Fq z).series = infFracPart Fq (toInf Fq M * Φ.series) := by
      rw [series_tAdicShift, ← toInf_X, series_toTAdicUnitBall, infFracPart_toInf_mul_infFracPart,
        mul_left_comm _ (toInf Fq M), toInf_X_mul_series_tAdicInvBranch, mul_add,
        ← map_mul (toInf Fq), map_add, toInf_apply, infFracPart_toLaurentInf_poly, zero_add]
    have hnorm : infNorm (Fintype.card Fq : ℝ) (infFracPart Fq (toInf Fq M * Φ.series)) ≤
        (Fintype.card Fq : ℝ) * ‖z‖ := by
      simpa [norm_tAdicUnitBall_def, dist_tAdicUnitBall_def, hshift] using dist_tAdicShift_le z 0
    have hmark0 := (le_tAdicMark_iff_forall_poly_pow (Θ := Φ)).mp le_rfl M hM 0
    rw [pow_zero, mul_one, ← toInf_apply] at hmark0
    calc (Fintype.card Fq : ℝ)⁻¹ * tAdicMark Fq Φ
        ≤ (Fintype.card Fq : ℝ)⁻¹ *
            (infNorm (Fintype.card Fq : ℝ) (toInf Fq M) * ((Fintype.card Fq : ℝ) * ‖z‖)) := by
            refine mul_le_mul_of_nonneg_left (hmark0.trans ?_) (inv_nonneg.mpr hq0.le)
            exact mul_le_mul_of_nonneg_left hnorm (infNorm_nonneg hq0.le _)
      _ = infNorm (Fintype.card Fq : ℝ) (toInf Fq M) * ‖z‖ := by field_simp [hq0.ne']
      _ = _ := by rw [norm_tAdicUnitBall_def, series_toTAdicUnitBall]
  · have hfrac : infFracPart Fq (toInf Fq (M * Polynomial.X ^ (m + 1)) *
          (tAdicInvBranch Fq a Φ).series) =
        infFracPart Fq (toInf Fq (M * Polynomial.X ^ m) * Φ.series) := by
      rw [pow_succ, ← mul_assoc, map_mul (toInf Fq), mul_assoc, toInf_X_mul_series_tAdicInvBranch,
        mul_add, ← map_mul (toInf Fq), map_add, toInf_apply, infFracPart_toLaurentInf_poly,
        zero_add]
    rw [hfrac]
    have hinv_le : (Fintype.card Fq : ℝ)⁻¹ * tAdicMark Fq Φ ≤ tAdicMark Fq Φ := by
      simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hq1.le) (tAdicMark_nonneg Φ)
    exact hinv_le.trans ((le_tAdicMark_iff_forall_poly_pow (Θ := Φ)).mp le_rfl M hM m)

@[simp, grind =] theorem tAdicWordBranch_zero (w : Fin 0 → Fq) (Φ : TAdicUnitBall Fq) :
    tAdicWordBranch Fq w Φ = Φ := rfl
@[simp, grind =] theorem tAdicWordBranch_succ {m : ℕ} (w : Fin (m + 1) → Fq)
    (Φ : TAdicUnitBall Fq) :
    tAdicWordBranch Fq w Φ = tAdicInvBranch Fq (w 0) (tAdicWordBranch Fq (Fin.tail w) Φ) := rfl

/-- Left-inverse identity $T^m(S_w(\Phi)) = \Phi$ for any word $w$ of length $m$. -/
@[simp, grind =] theorem tAdicShift_iterate_tAdicWordBranch {m : ℕ} (w : Fin m → Fq)
    (Φ : TAdicUnitBall Fq) : (tAdicShift Fq)^[m] (tAdicWordBranch Fq w Φ) = Φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, tAdicWordBranch_succ, tAdicShift_tAdicInvBranch, ih]
/-- For every word `w : Fin m → Fq`, `tAdicWordBranch Fq w` is a similarity of ratio $q^{-m}$. -/
theorem dist_tAdicWordBranch {m : ℕ} (w : Fin m → Fq) (Φ₁ Φ₂ : TAdicUnitBall Fq) :
    dist (tAdicWordBranch Fq w Φ₁) (tAdicWordBranch Fq w Φ₂) =
      (Fintype.card Fq : ℝ) ^ (-(m : ℤ)) * dist Φ₁ Φ₂ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tAdicWordBranch_succ, tAdicWordBranch_succ, dist_tAdicInvBranch, ih, ← mul_assoc,
      ← zpow_neg_one, ← zpow_add₀ (card_real_ne_zero Fq)]; congr 2; omega
/-- Continuity of the word similarity branch `tAdicWordBranch Fq w`. -/
theorem continuous_tAdicWordBranch {m : ℕ} (w : Fin m → Fq) :
    Continuous (tAdicWordBranch Fq w) := by
  let r := (Fintype.card Fq : ℝ) ^ (-(m : ℤ))
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal r) fun Φ₁ Φ₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal r (zpow_nonneg (zero_le_card_real Fq) _), dist_tAdicWordBranch]
/-- The image `tAdicWordBranch Fq w Φ` lies in the cylinder `tAdicCylinder Fq w`. -/
theorem tAdicWordBranch_mem_tAdicCylinder {m : ℕ} (w : Fin m → Fq) (Φ : TAdicUnitBall Fq) :
    tAdicWordBranch Fq w Φ ∈ tAdicCylinder Fq w := by
  induction m with
  | zero => rw [mem_tAdicCylinder_iff]; ext i; exact Fin.elim0 i
  | succ m ih =>
    rw [mem_tAdicCylinder_iff]; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [infTailCoords_apply, Fin.val_zero, Nat.cast_zero, zero_add, tAdicWordBranch_succ,
        coeff_tAdicInvBranch_one]
    · have hj : 2 ≤ ((j.succ : Fin (m + 1)) : ℤ) + 1 := by rw [Fin.val_succ]; omega
      have hsub : ((j.succ : Fin (m + 1)) : ℤ) + 1 - 1 = (j : ℤ) + 1 := by
        rw [Fin.val_succ]; omega
      rw [infTailCoords_apply, tAdicWordBranch_succ, coeff_tAdicInvBranch_of_two_le _ _ hj, hsub]
      have htail := congrFun (mem_tAdicCylinder_iff.mp (ih (Fin.tail w))) j
      rwa [infTailCoords_apply, Fin.tail_def] at htail
/-- For fixed length $m$ and $E \subseteq \mathbb{I}_q$, the copies $S_w(E)$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_image_tAdicWordBranch (m : ℕ) (E : Set (TAdicUnitBall Fq)) :
    (Set.univ : Set (Fin m → Fq)).PairwiseDisjoint fun w ↦ tAdicWordBranch Fq w '' E := by
  intro w₁ _ w₂ _ hne
  refine (disjoint_tAdicCylinder_of_ne hne).mono ?_ ?_
  · rintro _ ⟨Φ, -, rfl⟩; exact tAdicWordBranch_mem_tAdicCylinder w₁ Φ
  · rintro _ ⟨Φ, -, rfl⟩; exact tAdicWordBranch_mem_tAdicCylinder w₂ Φ
/-- Iterated prefix stability: $m_t(S_w \Phi) \ge q^{-m} m_t(\Phi)$ for `w : Fin m → Fq`. -/
theorem zpow_neg_mul_tAdicMark_le_tAdicWordBranch {m : ℕ} (w : Fin m → Fq)
    (Φ : TAdicUnitBall Fq) :
    (Fintype.card Fq : ℝ) ^ (-(m : ℤ)) * tAdicMark Fq Φ ≤
      tAdicMark Fq (tAdicWordBranch Fq w Φ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tAdicWordBranch_succ]
    have hexp : (Fintype.card Fq : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * tAdicMark Fq Φ =
        (Fintype.card Fq : ℝ)⁻¹ * ((Fintype.card Fq : ℝ) ^ (-(m : ℤ)) * tAdicMark Fq Φ) := by
      rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ (card_real_ne_zero Fq)]; congr 2; omega
    rw [hexp]
    exact (mul_le_mul_of_nonneg_left (ih (Fin.tail w))
      (inv_nonneg.mpr (zero_le_card_real Fq))).trans
      (inv_card_mul_tAdicMark_le_tAdicInvBranch (w 0) _)
/-- Every word branch `tAdicWordBranch Fq w` maps subsets of $E_q^{(t)}$ into $E_q^{(t)}$. -/
theorem image_tAdicWordBranch_subset_tAdicExceptionalSet {m : ℕ} (w : Fin m → Fq)
    {E : Set (TAdicUnitBall Fq)} (hE : E ⊆ tAdicExceptionalSet Fq) :
    tAdicWordBranch Fq w '' E ⊆ tAdicExceptionalSet Fq := by
  rintro _ ⟨Φ, hΦ, rfl⟩; rw [mem_tAdicExceptionalSet_iff]
  exact (mul_pos (zpow_pos (zero_lt_card_real Fq) _) (hE hΦ)).trans_le
    (zpow_neg_mul_tAdicMark_le_tAdicWordBranch w Φ)
/-- For every $\Theta \in E_q^{(t)}$ and `w : Fin m → Fq`, $S_w(K(\Theta)) \subseteq E_q^{(t)}$. -/
theorem image_tAdicWordBranch_tAdicOrbitClosure_subset_tAdicExceptionalSet {m : ℕ}
    (w : Fin m → Fq) {Θ : TAdicUnitBall Fq} (hΘ : Θ ∈ tAdicExceptionalSet Fq) :
    tAdicWordBranch Fq w '' tAdicOrbitClosure Fq Θ ⊆ tAdicExceptionalSet Fq := by
  refine image_tAdicWordBranch_subset_tAdicExceptionalSet w fun Φ hΦ ↦ ?_
  rw [mem_tAdicExceptionalSet_iff]
  exact (mem_tAdicExceptionalSet_iff.mp hΘ).trans_le
    (tAdicOrbitClosure_subset_setOf_le_tAdicMark Θ hΦ)
end InverseBranches

/-! ### Concrete finite-field sanity witnesses -/

section Witnesses
/-- Over $\mathbb{F}_2$, the rational element $t^{-1} = S_1(0) \in \mathbb{I}_2$ has norm $2^{-1}$,
mark $0$, and lies outside $E_2^{(t)}$. -/
theorem tAdicInvBranch_one_zero_notMem_tAdicExceptionalSet_zmod2 :
    ‖tAdicInvBranch (ZMod 2) 1 0‖ = (2 : ℝ)⁻¹ ∧
      tAdicInvBranch (ZMod 2) 1 0 ∉ tAdicExceptionalSet (ZMod 2) := by
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  constructor
  · rw [norm_tAdicUnitBall_def, series_tAdicInvBranch, series_zero, mul_zero, add_zero,
      infNorm_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0), hcard, zpow_neg_one]
  · rw [mem_tAdicExceptionalSet_iff_not_satisfiesTAdicLittlewood, not_not,
      satisfiesTAdicLittlewood_def, series_tAdicInvBranch, series_zero, mul_zero, add_zero, hcard]
    exact satisfiesPadicLittlewood_inv_X_zmod2 Polynomial.X

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
/-- Over $\mathbb{F}_3$, any length-$2$ cylinder in $\mathbb{I}_3$ has exact diameter $3^{-3}$. -/
theorem diam_tAdicCylinder_length_two_zmod3 (w : Fin 2 → ZMod 3) :
    Metric.diam (tAdicCylinder (ZMod 3) w) = (3 : ℝ) ^ (-3 : ℤ) := by
  rw [diam_tAdicCylinder, show (Fintype.card (ZMod 3) : ℝ) = 3 by simp]; norm_num
end Witnesses

end LaurentSeries
