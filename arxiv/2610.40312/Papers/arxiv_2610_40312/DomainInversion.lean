module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue

/-!
# Domain Geometry, Inversion Homeomorphism, Polygonal Convexity, and Finite-Dimensional Affinity

This module formalizes the curve inversion operator on $C([0, 1])$, the dual mixture operation
$L \oplus_\lambda M$ on $\mathcal{L}^\uparrow$, the dual mixture independence axiom, and the
auxiliary geometric, topological, and finite-dimensional lemmas from Appendix A of the source paper.

## Main declarations

* `Papers.arxiv_2610_40312.curveInv`: continuous inverse $f^{-1} \in C([0, 1])$ of a strictly
  increasing continuous curve $f \in C([0, 1])$ with $f(0) = 0$ and $f(1) = 1$ (defaulting to
  `equalityCurve` outside this class).
* `Papers.arxiv_2610_40312.dualMixture`: the dual mixture
  $L \oplus_\lambda M = (\lambda L^{-1} + (1 - \lambda)M^{-1})^{-1}$.
* `Papers.arxiv_2610_40312.SatisfiesDualIndependence` and
  `Papers.arxiv_2610_40312.IsLorenzPreferenceRel`: Axiom 6 (dual mixture independence) and the
  complete bundle of Axioms 1–6.
* `Papers.arxiv_2610_40312.satisfiesUniformContinuity_iff_seq`: sequential characterization of
  closed-graph uniform continuity on $\mathcal{L}$.
* `Papers.arxiv_2610_40312.strictLorenzApproximant`: the strictly increasing convex approximant
  $L^\varepsilon = (1 - \varepsilon)L + \varepsilon E$, proving uniform density of
  $\mathcal{L}^\uparrow$ in $\mathcal{L}$.
* `Papers.arxiv_2610_40312.separationModulus`, `Papers.arxiv_2610_40312.modulusOfContinuity`,
  and `Papers.arxiv_2610_40312.inversionHomeomorph`: the separation modulus $m_f(r)$, modulus of
  continuity $\omega_g(r)$, and the uniform-topology homeomorphism
  $\iota : \mathcal{L}^\uparrow \simeq_t Y$.
* `Papers.arxiv_2610_40312.nontrivial_on_strictLorenzDomain_of_lorenzDomain`: transfer of
  nontriviality from $\mathcal{L}$ to $\mathcal{L}^\uparrow$ under completeness and continuity.
* `Papers.arxiv_2610_40312.IsPiecewiseAffineOn` and slope criteria for convexity and monotonicity
  of continuous piecewise-affine functions on compact intervals.
* `Papers.arxiv_2610_40312.exists_affine_coords_on_open_convex` and
  `Papers.arxiv_2610_40312.exists_affine_coords_on_open_square`: coordinate representation
  $f(x) = a_0 + a \cdot x$ of real-valued affine functions on nonempty open convex sets in
  $\mathbb{R}^m$ and $(-\delta, \delta)^2$.

## Source correspondence

* Definition 2 (`\label{def:mixtures}`, lines 202–220): `curveInv`, `dualMixture`.
* Axiom 3 (`\label{ax:continuity}`, lines 246–252): `satisfiesUniformContinuity_iff_seq`.
* Axiom 6 (`\label{ax:dual-independence}`, lines 266–273): `SatisfiesDualIndependence`,
  `IsLorenzPreferenceRel`.
* Appendix A, Lemma 4 (`\label{lem:domain-inversion}`, lines 3655–3744): `convex_lorenzDomain`,
  `convex_strictLorenzDomain`, `convex_inverseLorenzDomain`,
  `nonneg_and_le_of_mem_lorenzDomain`, `strictLorenzApproximant`,
  `lorenzDomain_subset_closure_strictLorenzDomain`, `separationModulus`, `modulusOfContinuity`,
  `inversionHomeomorph`, `nontrivial_on_strictLorenzDomain_of_lorenzDomain`.
* Appendix A, Lemma 5 (`\label{lem:polygonal-slope-criterion}`, lines 3746–3767):
  `convexOn_of_sub_eq_integral_monotoneOn`, `IsPiecewiseAffineOn`,
  `convexOn_of_isPiecewiseAffineOn_monotone_slopes`,
  `monotoneOn_of_isPiecewiseAffineOn_nonneg_slopes`,
  `strictMonoOn_of_isPiecewiseAffineOn_pos_slopes`.
* Appendix A, Lemma 6 (`\label{lem:finite-affine}`, lines 3769–3796):
  `exists_affine_coords_on_open_convex`, `exists_affine_coords_on_open_square`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open scoped unitInterval Topology

/-! ### 1. Curve inversion on $[0, 1]$, dual mixture, and Axiom 6 -/

theorem mem_unitInterval_of_invertible {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (x : unitInterval) :
    f x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← hf.1]
    exact hf.2.2.monotone (unitInterval.nonneg x)
  · rw [← hf.2.1]
    exact hf.2.2.monotone (unitInterval.le_one x)

/-- Restriction of an endpoint-fixing strictly increasing curve $f \in C([0, 1])$ to a map
$[0, 1] \to [0, 1]$. -/
def toUnitIntervalFun (f : C(unitInterval, ℝ))
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (x : unitInterval) : unitInterval :=
  ⟨f x, mem_unitInterval_of_invertible hf x⟩

theorem strictMono_toUnitIntervalFun {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) :
    StrictMono (toUnitIntervalFun f hf) :=
  fun _ _ hxy ↦ Subtype.coe_lt_coe.mp (hf.2.2 hxy)

theorem surjective_toUnitIntervalFun {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) :
    Function.Surjective (toUnitIntervalFun f hf) := by
  intro y
  have hivt := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
    (continuousOn_extendIcc f (Set.Icc 0 1))
  have hy : (y : ℝ) ∈ Set.Icc (extendIcc f 0) (extendIcc f 1) := by
    rw [extendIcc_of_le_zero f le_rfl, extendIcc_of_one_le f le_rfl, hf.1, hf.2.1]
    exact y.2
  rcases hivt hy with ⟨x, hx, hfx⟩
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  change f ⟨x, hx⟩ = (y : ℝ)
  rw [← extendIcc_of_mem f hx, hfx]

/-- The order isomorphism $[0, 1] \simeq_o [0, 1]$ induced by an endpoint-fixing strictly
increasing continuous curve $f \in C([0, 1])$. -/
noncomputable def invertibleOrderIso (f : C(unitInterval, ℝ))
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) : unitInterval ≃o unitInterval :=
  StrictMono.orderIsoOfSurjective (toUnitIntervalFun f hf)
    (strictMono_toUnitIntervalFun hf) (surjective_toUnitIntervalFun hf)

/-- The homeomorphism $[0, 1] \simeq_t [0, 1]$ induced by an endpoint-fixing strictly increasing
continuous curve $f \in C([0, 1])$. -/
noncomputable def invertibleHomeomorph (f : C(unitInterval, ℝ))
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) : unitInterval ≃ₜ unitInterval :=
  (invertibleOrderIso f hf).toHomeomorph

/-- The inverse curve $f^{-1} \in C([0, 1])$ of a strictly increasing continuous bijection $f$ of
$[0, 1]$ with $f(0) = 0$ and $f(1) = 1$ (defaulting to `equalityCurve` outside this domain). -/
noncomputable def curveInv (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  @dite _ (f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (Classical.propDecidable _)
    (fun hf ↦ ⟨fun y ↦ ((invertibleHomeomorph f hf).symm y : ℝ),
      continuous_subtype_val.comp (invertibleHomeomorph f hf).symm.continuous⟩)
    (fun _ ↦ equalityCurve)

theorem invertible_of_mem_strictLorenzDomain {L : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) : L 0 = 0 ∧ L 1 = 1 ∧ StrictMono L :=
  ⟨hL.1.1, hL.1.2.1, hL.2⟩

theorem invertible_of_mem_inverseLorenzDomain {F : C(unitInterval, ℝ)}
    (hF : F ∈ InverseLorenzDomain) : F 0 = 0 ∧ F 1 = 1 ∧ StrictMono F :=
  ⟨hF.1, hF.2.1, hF.2.2.1⟩

private theorem curveInv_apply_eq_symm {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (y : unitInterval) :
    curveInv f y = ((invertibleOrderIso f hf).symm y : ℝ) := by
  have h : curveInv f = ⟨fun y ↦ ((invertibleHomeomorph f hf).symm y : ℝ),
      continuous_subtype_val.comp (invertibleHomeomorph f hf).symm.continuous⟩ := by
    unfold curveInv
    split_ifs
    rfl
  rw [h]
  rfl

theorem curveInv_mem_unitInterval {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (y : unitInterval) :
    curveInv f y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [curveInv_apply_eq_symm hf y]
  exact ((invertibleOrderIso f hf).symm y).2

theorem curveInv_apply_comp {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (x : unitInterval) :
    curveInv f ⟨f x, mem_unitInterval_of_invertible hf x⟩ = (x : ℝ) := by
  rw [curveInv_apply_eq_symm hf]
  exact congr_arg Subtype.val ((invertibleOrderIso f hf).symm_apply_apply x)

theorem apply_curveInv {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (y : unitInterval) :
    f ⟨curveInv f y, curveInv_mem_unitInterval hf y⟩ = (y : ℝ) := by
  have h : (⟨curveInv f y, curveInv_mem_unitInterval hf y⟩ : unitInterval) =
      (invertibleOrderIso f hf).symm y := by
    ext
    exact curveInv_apply_eq_symm hf y
  rw [h]
  exact congr_arg Subtype.val ((invertibleOrderIso f hf).apply_symm_apply y)

theorem extendIcc_curveInv_apply {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (x : unitInterval) :
    extendIcc (curveInv f) (f x) = (x : ℝ) := by
  rw [extendIcc_of_mem _ (mem_unitInterval_of_invertible hf x)]
  exact curveInv_apply_comp hf x

theorem extendIcc_apply_curveInv {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (y : unitInterval) :
    extendIcc f (curveInv f y) = (y : ℝ) := by
  rw [extendIcc_of_mem _ (curveInv_mem_unitInterval hf y)]
  exact apply_curveInv hf y

theorem extendIcc_curveInv_extendIcc {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc (curveInv f) (extendIcc f x) = x := by
  rw [extendIcc_of_mem f hx]
  exact extendIcc_curveInv_apply hf ⟨x, hx⟩

theorem extendIcc_extendIcc_curveInv {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc f (extendIcc (curveInv f) y) = y := by
  rw [extendIcc_of_mem (curveInv f) hy]
  exact extendIcc_apply_curveInv hf ⟨y, hy⟩

theorem curveInv_zero {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) : curveInv f 0 = 0 := by
  have h := extendIcc_curveInv_apply hf 0
  rwa [hf.1, extendIcc_of_le_zero _ le_rfl] at h

theorem curveInv_one {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) : curveInv f 1 = 1 := by
  have h := extendIcc_curveInv_apply hf 1
  rwa [hf.2.1, extendIcc_of_one_le _ le_rfl] at h

theorem strictMono_curveInv {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) : StrictMono (curveInv f) := by
  intro y₁ y₂ hy
  rw [curveInv_apply_eq_symm hf y₁, curveInv_apply_eq_symm hf y₂]
  exact Subtype.coe_lt_coe.mpr ((invertibleOrderIso f hf).symm.strictMono hy)

theorem invertible_curveInv {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) :
    curveInv f 0 = 0 ∧ curveInv f 1 = 1 ∧ StrictMono (curveInv f) :=
  ⟨curveInv_zero hf, curveInv_one hf, strictMono_curveInv hf⟩

theorem curveInv_eq_iff {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (x y : unitInterval) :
    curveInv f y = (x : ℝ) ↔ f x = (y : ℝ) := by
  constructor
  · intro h
    have h1 := extendIcc_apply_curveInv hf y
    rwa [h, extendIcc_coe] at h1
  · intro h
    have h1 := extendIcc_curveInv_apply hf x
    rwa [h, extendIcc_coe] at h1

theorem curveInv_curveInv {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) : curveInv (curveInv f) = f := by
  have hinv := invertible_curveInv hf
  ext x
  let y : unitInterval := ⟨f x, mem_unitInterval_of_invertible hf x⟩
  have hy : curveInv f y = (x : ℝ) := curveInv_apply_comp hf x
  have h := extendIcc_curveInv_apply hinv y
  rwa [hy, extendIcc_coe] at h

@[simp]
theorem curveInv_equalityCurve : curveInv equalityCurve = equalityCurve := by
  have hE := invertible_of_mem_strictLorenzDomain equalityCurve_mem_strictLorenzDomain
  ext x
  have h := extendIcc_apply_curveInv hE x
  rwa [extendIcc_equalityCurve_of_mem (curveInv_mem_unitInterval hE x)] at h

theorem extendIcc_curveInv_mem_Icc {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) (t : ℝ) :
    extendIcc (curveInv f) t ∈ Set.Icc (0 : ℝ) 1 :=
  curveInv_mem_unitInterval hf (Set.projIcc 0 1 zero_le_one t)

theorem strictMonoOn_extendIcc {f : C(unitInterval, ℝ)} (hf : StrictMono f) :
    StrictMonoOn (extendIcc f) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [extendIcc_of_mem f hx, extendIcc_of_mem f hy]
  exact hf (Subtype.coe_lt_coe.mp hxy)

theorem monotoneOn_extendIcc {f : C(unitInterval, ℝ)} (hf : Monotone f) :
    MonotoneOn (extendIcc f) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [extendIcc_of_mem f hx, extendIcc_of_mem f hy]
  exact hf (Subtype.coe_le_coe.mp hxy)

/-- Inversion maps $\mathcal{L}^\uparrow$ into $Y$. -/
theorem curveInv_mem_inverseLorenzDomain {L : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) : curveInv L ∈ InverseLorenzDomain := by
  have hinv := invertible_of_mem_strictLorenzDomain hL
  refine ⟨curveInv_zero hinv, curveInv_one hinv, strictMono_curveInv hinv,
    convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
  set F := curveInv L
  have hFs : extendIcc F s ∈ Set.Icc (0 : ℝ) 1 := extendIcc_curveInv_mem_Icc hinv s
  have hFt : extendIcc F t ∈ Set.Icc (0 : ℝ) 1 := extendIcc_curveInv_mem_Icc hinv t
  have hcomb_F : a • extendIcc F s + b • extendIcc F t ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1) hFs hFt ha hb hab
  have hcomb_st : a • s + b • t ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1) hs ht ha hb hab
  have hconv_L := hL.1.2.2.2.2 hFs hFt ha hb hab
  rw [extendIcc_extendIcc_curveInv hinv hs, extendIcc_extendIcc_curveInv hinv ht] at hconv_L
  have hmono_F := monotoneOn_extendIcc (strictMono_curveInv hinv).monotone
  have hL_in : extendIcc L (a • extendIcc F s + b • extendIcc F t) ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_mem_lorenzDomain hL.1 (Set.projIcc 0 1 zero_le_one _)
  have hstep := hmono_F hL_in hcomb_st hconv_L
  rwa [extendIcc_curveInv_extendIcc hinv hcomb_F] at hstep

/-- Inversion maps $Y$ into $\mathcal{L}^\uparrow$. -/
theorem curveInv_mem_strictLorenzDomain {F : C(unitInterval, ℝ)}
    (hF : F ∈ InverseLorenzDomain) : curveInv F ∈ StrictLorenzDomain := by
  have hinv := invertible_of_mem_inverseLorenzDomain hF
  set L := curveInv F
  refine ⟨⟨curveInv_zero hinv, curveInv_one hinv, (strictMono_curveInv hinv).monotone,
    convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩, strictMono_curveInv hinv⟩
  have hLx : extendIcc L x ∈ Set.Icc (0 : ℝ) 1 := extendIcc_curveInv_mem_Icc hinv x
  have hLy : extendIcc L y ∈ Set.Icc (0 : ℝ) 1 := extendIcc_curveInv_mem_Icc hinv y
  have hcomb_L : a • extendIcc L x + b • extendIcc L y ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1) hLx hLy ha hb hab
  have hcomb_xy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1) hx hy ha hb hab
  have hconc_F := hF.2.2.2.2 hLx hLy ha hb hab
  rw [extendIcc_extendIcc_curveInv hinv hx, extendIcc_extendIcc_curveInv hinv hy] at hconc_F
  have hmono_L := monotoneOn_extendIcc (strictMono_curveInv hinv).monotone
  have hF_in : extendIcc F (a • extendIcc L x + b • extendIcc L y) ∈ Set.Icc (0 : ℝ) 1 :=
    mem_unitInterval_of_invertible hinv (Set.projIcc 0 1 zero_le_one _)
  have hstep := hmono_L hcomb_xy hF_in hconc_F
  rwa [extendIcc_curveInv_extendIcc hinv hcomb_L] at hstep

theorem curveInv_curveInv_of_mem_strictLorenzDomain {L : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) : curveInv (curveInv L) = L :=
  curveInv_curveInv (invertible_of_mem_strictLorenzDomain hL)

theorem curveInv_curveInv_of_mem_inverseLorenzDomain {F : C(unitInterval, ℝ)}
    (hF : F ∈ InverseLorenzDomain) : curveInv (curveInv F) = F :=
  curveInv_curveInv (invertible_of_mem_inverseLorenzDomain hF)

/-- The dual mixture $L \oplus_\lambda M := (\lambda L^{-1} + (1 - \lambda)M^{-1})^{-1}$. -/
noncomputable def dualMixture (l : ℝ) (L M : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  curveInv (primalMixture l (curveInv L) (curveInv M))

theorem dualMixture_def (l : ℝ) (L M : C(unitInterval, ℝ)) :
    dualMixture l L M = curveInv (primalMixture l (curveInv L) (curveInv M)) :=
  rfl

theorem dualMixture_mem_strictLorenzDomain {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    dualMixture l L M ∈ StrictLorenzDomain :=
  curveInv_mem_strictLorenzDomain
    (primalMixture_mem_inverseLorenzDomain hl
      (curveInv_mem_inverseLorenzDomain hL) (curveInv_mem_inverseLorenzDomain hM))

theorem curveInv_dualMixture {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    curveInv (dualMixture l L M) = primalMixture l (curveInv L) (curveInv M) :=
  curveInv_curveInv_of_mem_inverseLorenzDomain
    (primalMixture_mem_inverseLorenzDomain hl
      (curveInv_mem_inverseLorenzDomain hL) (curveInv_mem_inverseLorenzDomain hM))

theorem curveInv_primalMixture (l : ℝ)
    {F H : C(unitInterval, ℝ)} (hF : F ∈ InverseLorenzDomain) (hH : H ∈ InverseLorenzDomain) :
    curveInv (primalMixture l F H) = dualMixture l (curveInv F) (curveInv H) := by
  rw [dualMixture_def, curveInv_curveInv_of_mem_inverseLorenzDomain hF,
    curveInv_curveInv_of_mem_inverseLorenzDomain hH]

@[simp]
theorem dualMixture_zero {L M : C(unitInterval, ℝ)} (hM : M ∈ StrictLorenzDomain) :
    dualMixture 0 L M = M := by
  rw [dualMixture_def, primalMixture_zero, curveInv_curveInv_of_mem_strictLorenzDomain hM]

@[simp]
theorem dualMixture_one {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) :
    dualMixture 1 L M = L := by
  rw [dualMixture_def, primalMixture_one, curveInv_curveInv_of_mem_strictLorenzDomain hL]

@[simp]
theorem dualMixture_self (l : ℝ) {L : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) :
    dualMixture l L L = L := by
  rw [dualMixture_def, primalMixture_self, curveInv_curveInv_of_mem_strictLorenzDomain hL]

/-- Dual mixture independence on $\mathcal{L}^\uparrow$: for all
$L, M, N \in \mathcal{L}^\uparrow$ and $\lambda \in (0, 1)$,
$L \succsim M \iff L \oplus_\lambda N \succsim M \oplus_\lambda N$. -/
def SatisfiesDualIndependence (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  ∀ ⦃L M N : C(unitInterval, ℝ)⦄,
    L ∈ StrictLorenzDomain → M ∈ StrictLorenzDomain → N ∈ StrictLorenzDomain →
      ∀ ⦃l : ℝ⦄, l ∈ Set.Ioo (0 : ℝ) 1 →
        (r L M ↔ r (dualMixture l L N) (dualMixture l M N))

theorem satisfiesDualIndependence_def
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    SatisfiesDualIndependence r ↔
      ∀ ⦃L M N : C(unitInterval, ℝ)⦄,
        L ∈ StrictLorenzDomain → M ∈ StrictLorenzDomain → N ∈ StrictLorenzDomain →
          ∀ ⦃l : ℝ⦄, l ∈ Set.Ioo (0 : ℝ) 1 →
            (r L M ↔ r (dualMixture l L N) (dualMixture l M N)) :=
  Iff.rfl

/-- Full bundle of the six preference axioms on $\mathcal{L}$ and $\mathcal{L}^\uparrow$. -/
structure IsLorenzPreferenceRel (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop where
  completePreorder : IsCompletePreorderOnLorenz r
  primalIndependence : SatisfiesPrimalIndependence r
  uniformContinuity : SatisfiesUniformContinuity r
  weakDominance : SatisfiesWeakLorenzDominance r
  nontriviality : SatisfiesNontriviality r
  dualIndependence : SatisfiesDualIndependence r

/-- Sequential characterization of uniform-topology closed-graph continuity on $\mathcal{L}$. -/
theorem satisfiesUniformContinuity_iff_seq
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    SatisfiesUniformContinuity r ↔
      ∀ (L_seq M_seq : ℕ → C(unitInterval, ℝ)) (L M : C(unitInterval, ℝ)),
        (∀ n, L_seq n ∈ LorenzDomain) → (∀ n, M_seq n ∈ LorenzDomain) →
        L ∈ LorenzDomain → M ∈ LorenzDomain →
        (∀ n, r (L_seq n) (M_seq n)) →
        Filter.Tendsto (fun n ↦ ‖L_seq n - L‖ + ‖M_seq n - M‖) Filter.atTop (𝓝 0) →
        r L M := by
  change IsClosed {p : LorenzDomain × LorenzDomain | r p.1.1 p.2.1} ↔ _
  rw [← isSeqClosed_iff_isClosed]
  constructor
  · intro hseq L_seq M_seq L M hLn hMn hL hM hr hlim
    have hL_lim : Filter.Tendsto (fun n ↦ ‖L_seq n - L‖) Filter.atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ le_add_of_nonneg_right (norm_nonneg (M_seq n - M))) hlim
    have hM_lim : Filter.Tendsto (fun n ↦ ‖M_seq n - M‖) Filter.atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ le_add_of_nonneg_left (norm_nonneg (L_seq n - L))) hlim
    have hL_tend : Filter.Tendsto L_seq Filter.atTop (𝓝 L) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hL_lim
    have hM_tend : Filter.Tendsto M_seq Filter.atTop (𝓝 M) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hM_lim
    let p_seq : ℕ → LorenzDomain × LorenzDomain :=
      fun n ↦ (⟨L_seq n, hLn n⟩, ⟨M_seq n, hMn n⟩)
    let p : LorenzDomain × LorenzDomain := (⟨L, hL⟩, ⟨M, hM⟩)
    have hp_tend : Filter.Tendsto p_seq Filter.atTop (𝓝 p) :=
      Filter.Tendsto.prodMk_nhds
        (tendsto_subtype_rng.mpr hL_tend) (tendsto_subtype_rng.mpr hM_tend)
    exact hseq hr hp_tend
  · intro hseq p_seq p hp_mem hp_tend
    have h1 : Filter.Tendsto (fun n ↦ (p_seq n).1.1) Filter.atTop (𝓝 p.1.1) :=
      continuous_subtype_val.tendsto _ |>.comp (continuous_fst.tendsto _ |>.comp hp_tend)
    have h2 : Filter.Tendsto (fun n ↦ (p_seq n).2.1) Filter.atTop (𝓝 p.2.1) :=
      continuous_subtype_val.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hp_tend)
    have hlim : Filter.Tendsto
        (fun n ↦ ‖(p_seq n).1.1 - p.1.1‖ + ‖(p_seq n).2.1 - p.2.1‖) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h1).add
        (tendsto_iff_norm_sub_tendsto_zero.mp h2)
    exact hseq (fun n ↦ (p_seq n).1.1) (fun n ↦ (p_seq n).2.1) p.1.1 p.2.1
      (fun n ↦ (p_seq n).1.2) (fun n ↦ (p_seq n).2.2) p.1.2 p.2.2 hp_mem hlim

/-! ### 2. Domain geometry, density, and inversion homeomorphism (Appendix A, Lemma 4) -/

/-- The Lorenz domain $\mathcal{L}$ is convex. -/
theorem convex_lorenzDomain : Convex ℝ LorenzDomain := by
  intro L hL M hM a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  rw [hb_eq]
  exact primalMixture_mem_lorenzDomain ha_mem hL hM

/-- The strictly increasing Lorenz domain $\mathcal{L}^\uparrow$ is convex. -/
theorem convex_strictLorenzDomain : Convex ℝ StrictLorenzDomain := by
  intro L hL M hM a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  rw [hb_eq]
  exact primalMixture_mem_strictLorenzDomain ha_mem hL hM

/-- The inverse chart $Y$ is convex. -/
theorem convex_inverseLorenzDomain : Convex ℝ InverseLorenzDomain := by
  intro F hF G hG a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  rw [hb_eq]
  exact primalMixture_mem_inverseLorenzDomain ha_mem hF hG

/-- Every $L \in \mathcal{L}$ satisfies $0 \le L(x) \le x$ on $[0, 1]$. -/
theorem nonneg_and_le_of_mem_lorenzDomain {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    (x : unitInterval) : 0 ≤ L x ∧ L x ≤ (x : ℝ) :=
  ⟨nonneg_of_mem_lorenzDomain hL x, le_coe_of_mem_lorenzDomain hL x⟩

theorem extendIcc_nonneg_and_le_of_mem_lorenzDomain {L : C(unitInterval, ℝ)}
    (hL : L ∈ LorenzDomain) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ extendIcc L t ∧ extendIcc L t ≤ t := by
  rw [extendIcc_of_mem L ht]
  exact nonneg_and_le_of_mem_lorenzDomain hL ⟨t, ht⟩

/-- The strictly increasing Lorenz approximant $L^\varepsilon := (1 - \varepsilon)L + \varepsilon E$
for $L \in \mathcal{L}$ and $\varepsilon \in (0, 1)$. -/
def strictLorenzApproximant (ε : ℝ) (L : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (1 - ε) • L + ε • equalityCurve

theorem strictLorenzApproximant_def (ε : ℝ) (L : C(unitInterval, ℝ)) :
    strictLorenzApproximant ε L = (1 - ε) • L + ε • equalityCurve :=
  rfl

@[simp, grind =]
theorem strictLorenzApproximant_apply (ε : ℝ) (L : C(unitInterval, ℝ)) (x : unitInterval) :
    strictLorenzApproximant ε L x = (1 - ε) * L x + ε * (x : ℝ) :=
  rfl

theorem strictLorenzApproximant_eq_primalMixture (ε : ℝ) (L : C(unitInterval, ℝ)) :
    strictLorenzApproximant ε L = primalMixture (1 - ε) L equalityCurve := by
  ext x
  simp [strictLorenzApproximant_apply, primalMixture_apply]

theorem strictLorenzApproximant_sub_ge {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) {x y : unitInterval} (hxy : x ≤ y) :
    ε * ((y : ℝ) - (x : ℝ)) ≤
      strictLorenzApproximant ε L y - strictLorenzApproximant ε L x := by
  have hmono : L x ≤ L y := hL.2.2.1 hxy
  have h1 : 0 ≤ (1 - ε) * (L y - L x) :=
    mul_nonneg (sub_nonneg.mpr hε.2) (sub_nonneg.mpr hmono)
  simp only [strictLorenzApproximant_apply]
  linarith

theorem strictLorenzApproximant_mem_strictLorenzDomain {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) :
    strictLorenzApproximant ε L ∈ StrictLorenzDomain := by
  have hε_sub : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · rw [strictLorenzApproximant_eq_primalMixture]
    exact primalMixture_mem_lorenzDomain hε_sub hL equalityCurve_mem_lorenzDomain
  · have hge := strictLorenzApproximant_sub_ge ⟨le_of_lt hε.1, le_of_lt hε.2⟩ hL (le_of_lt hxy)
    have hpos : 0 < ε * ((y : ℝ) - (x : ℝ)) :=
      mul_pos hε.1 (sub_pos.mpr (Subtype.coe_lt_coe.mpr hxy))
    linarith

theorem strictLorenzApproximant_sub_self (ε : ℝ) (L : C(unitInterval, ℝ)) :
    strictLorenzApproximant ε L - L = ε • (equalityCurve - L) := by
  ext x
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, strictLorenzApproximant_apply,
    equalityCurve_apply, smul_eq_mul]
  ring

theorem norm_strictLorenzApproximant_sub {ε : ℝ} (hε : 0 ≤ ε) (L : C(unitInterval, ℝ)) :
    ‖strictLorenzApproximant ε L - L‖ = ε * ‖equalityCurve - L‖ := by
  rw [strictLorenzApproximant_sub_self, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]

/-- Uniform density of $\mathcal{L}^\uparrow$ in $\mathcal{L}$: every $L \in \mathcal{L}$ can be
approximated arbitrarily closely in uniform norm by curves in $\mathcal{L}^\uparrow$. -/
theorem exists_strictLorenzDomain_norm_sub_lt {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    {ε : ℝ} (hε : 0 < ε) : ∃ M ∈ StrictLorenzDomain, ‖M - L‖ < ε := by
  let δ : ℝ := min (1 / 2) (ε / (‖equalityCurve - L‖ + 1))
  have hdenom : 0 < ‖equalityCurve - L‖ + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨strictLorenzApproximant δ L,
    strictLorenzApproximant_mem_strictLorenzDomain ⟨hδ_pos, hδ_lt_one⟩ hL, ?_⟩
  rw [norm_strictLorenzApproximant_sub (le_of_lt hδ_pos)]
  have hδ_le : δ ≤ ε / (‖equalityCurve - L‖ + 1) := min_le_right _ _
  have hmul : δ * ‖equalityCurve - L‖ ≤ (ε / (‖equalityCurve - L‖ + 1)) * ‖equalityCurve - L‖ :=
    mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
  have hlt : (ε / (‖equalityCurve - L‖ + 1)) * ‖equalityCurve - L‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    linarith
  exact lt_of_le_of_lt hmul hlt

theorem lorenzDomain_subset_closure_strictLorenzDomain :
    LorenzDomain ⊆ closure StrictLorenzDomain := by
  intro L hL
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases exists_strictLorenzDomain_norm_sub_lt hL hε with ⟨M, hM, hdist⟩
  exact ⟨M, hM, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩

/-- The separation modulus
$m_f(r) := \inf \{|f(x) - f(y)| : x, y \in [0, 1], |x - y| \ge r\}$ of $f \in C([0, 1])$. -/
noncomputable def separationModulus (f : C(unitInterval, ℝ)) (r : ℝ) : ℝ :=
  sInf ((fun p : unitInterval × unitInterval ↦ |f p.1 - f p.2|) ''
    {p : unitInterval × unitInterval | r ≤ |(p.1 : ℝ) - (p.2 : ℝ)|})

theorem separationModulus_def (f : C(unitInterval, ℝ)) (r : ℝ) :
    separationModulus f r =
      sInf ((fun p : unitInterval × unitInterval ↦ |f p.1 - f p.2|) ''
        {p : unitInterval × unitInterval | r ≤ |(p.1 : ℝ) - (p.2 : ℝ)|}) :=
  rfl

private theorem isCompact_sepSet (r : ℝ) :
    IsCompact {p : unitInterval × unitInterval | r ≤ |(p.1 : ℝ) - (p.2 : ℝ)|} :=
  IsCompact.of_isClosed_subset isCompact_univ
    (isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).abs)
    (Set.subset_univ _)

private theorem nonempty_sepSet {r : ℝ} (hr : r ≤ 1) :
    {p : unitInterval × unitInterval | r ≤ |(p.1 : ℝ) - (p.2 : ℝ)|}.Nonempty := by
  refine ⟨(0, 1), ?_⟩
  change r ≤ |(0 : ℝ) - 1|
  simpa using hr

theorem separationModulus_le_of_le_abs_sub (f : C(unitInterval, ℝ)) {r : ℝ}
    {x y : unitInterval} (hxy : r ≤ |(x : ℝ) - (y : ℝ)|) :
    separationModulus f r ≤ |f x - f y| := by
  refine csInf_le ⟨0, ?_⟩ ⟨(x, y), hxy, rfl⟩
  rintro _ ⟨p, -, rfl⟩
  exact abs_nonneg _

theorem separationModulus_pos {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    0 < separationModulus f r := by
  let K := {p : unitInterval × unitInterval | r ≤ |(p.1 : ℝ) - (p.2 : ℝ)|}
  let φ : unitInterval × unitInterval → ℝ := fun p ↦ |f p.1 - f p.2|
  have hK_comp : IsCompact K := isCompact_sepSet r
  have hK_ne : K.Nonempty := nonempty_sepSet hr.2
  have hφ_cont : Continuous φ :=
    ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).abs
  rcases hK_comp.exists_isMinOn hK_ne hφ_cont.continuousOn with ⟨p₀, hp₀_mem, hp₀_min⟩
  have h_eq : separationModulus f r = φ p₀ := by
    apply le_antisymm
    · exact separationModulus_le_of_le_abs_sub f hp₀_mem
    · refine le_csInf (hK_ne.image φ) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hp₀_min hp
  rw [h_eq]
  have hne : p₀.1 ≠ p₀.2 := by
    intro heq
    have h0 : |(p₀.1 : ℝ) - (p₀.2 : ℝ)| = 0 := by simp [heq]
    have : r ≤ 0 := h0 ▸ hp₀_mem
    linarith [hr.1]
  exact abs_pos.mpr (sub_ne_zero.mpr (hf.2.2.injective.ne hne))

theorem abs_curveInv_sub_lt_of_lt_separationModulus {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) {r : ℝ} {s t : unitInterval}
    (hst : |(s : ℝ) - (t : ℝ)| < separationModulus f r) :
    |curveInv f s - curveInv f t| < r := by
  by_contra hge
  push Not at hge
  let x : unitInterval := ⟨curveInv f s, curveInv_mem_unitInterval hf s⟩
  let y : unitInterval := ⟨curveInv f t, curveInv_mem_unitInterval hf t⟩
  have hxy : r ≤ |(x : ℝ) - (y : ℝ)| := hge
  have hle := separationModulus_le_of_le_abs_sub f hxy
  rw [apply_curveInv hf s, apply_curveInv hf t] at hle
  linarith

/-- The modulus of continuity
$\omega_g(r) := \sup \{|g(s) - g(t)| : s, t \in [0, 1], |s - t| \le r\}$ of $g \in C([0, 1])$. -/
noncomputable def modulusOfContinuity (g : C(unitInterval, ℝ)) (r : ℝ) : ℝ :=
  sSup ((fun p : unitInterval × unitInterval ↦ |g p.1 - g p.2|) ''
    {p : unitInterval × unitInterval | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ r})

theorem modulusOfContinuity_def (g : C(unitInterval, ℝ)) (r : ℝ) :
    modulusOfContinuity g r =
      sSup ((fun p : unitInterval × unitInterval ↦ |g p.1 - g p.2|) ''
        {p : unitInterval × unitInterval | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ r}) :=
  rfl

private theorem isCompact_modSet (r : ℝ) :
    IsCompact {p : unitInterval × unitInterval | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ r} :=
  IsCompact.of_isClosed_subset isCompact_univ
    (isClosed_le
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).abs
      continuous_const)
    (Set.subset_univ _)

private theorem bddAbove_modImage (g : C(unitInterval, ℝ)) (r : ℝ) :
    BddAbove ((fun p : unitInterval × unitInterval ↦ |g p.1 - g p.2|) ''
      {p : unitInterval × unitInterval | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ r}) :=
  ((isCompact_modSet r).image
    (((g.continuous.comp continuous_fst).sub (g.continuous.comp continuous_snd)).abs)).bddAbove

theorem abs_sub_le_modulusOfContinuity (g : C(unitInterval, ℝ)) {r : ℝ}
    {s t : unitInterval} (hst : |(s : ℝ) - (t : ℝ)| ≤ r) :
    |g s - g t| ≤ modulusOfContinuity g r :=
  le_csSup (bddAbove_modImage g r) ⟨(s, t), hst, rfl⟩

theorem modulusOfContinuity_nonneg (g : C(unitInterval, ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ modulusOfContinuity g r := by
  have h0 : |((0 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| ≤ r := by simpa using hr
  have hle := abs_sub_le_modulusOfContinuity g h0
  simpa using hle

theorem exists_pos_modulusOfContinuity_lt (g : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃r : ℝ⦄, 0 ≤ r → r ≤ δ → modulusOfContinuity g r < ε := by
  have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  rcases Metric.uniformContinuous_iff.mp hunif (ε / 2) (half_pos hε) with ⟨δ₀, hδ₀_pos, hδ₀⟩
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun r hr_nonneg hr_le ↦ ?_⟩
  have hle_half : modulusOfContinuity g r ≤ ε / 2 := by
    have hne : ((fun p : unitInterval × unitInterval ↦ |g p.1 - g p.2|) ''
        {p : unitInterval × unitInterval | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ r}).Nonempty :=
      ⟨|g 0 - g 0|, (0, 0), by simpa using hr_nonneg, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp' : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ r := hp
    have hdist : dist p.1 p.2 < δ₀ := by
      change |(p.1 : ℝ) - (p.2 : ℝ)| < δ₀
      linarith
    exact le_of_lt (hδ₀ hdist)
  linarith

/-- Key inversion continuity estimate:
$\|f_1^{-1} - f_2^{-1}\|_\infty \le \omega_{f_2^{-1}}(\|f_1 - f_2\|_\infty)$. -/
theorem norm_curveInv_sub_le_modulusOfContinuity {f₁ f₂ : C(unitInterval, ℝ)}
    (hf₁ : f₁ 0 = 0 ∧ f₁ 1 = 1 ∧ StrictMono f₁)
    (hf₂ : f₂ 0 = 0 ∧ f₂ 1 = 1 ∧ StrictMono f₂) :
    ‖curveInv f₁ - curveInv f₂‖ ≤ modulusOfContinuity (curveInv f₂) ‖f₁ - f₂‖ := by
  refine (ContinuousMap.norm_le _
    (modulusOfContinuity_nonneg (curveInv f₂) (norm_nonneg _))).mpr fun y ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  let x : unitInterval := ⟨curveInv f₁ y, curveInv_mem_unitInterval hf₁ y⟩
  have hfx₁ : f₁ x = (y : ℝ) := apply_curveInv hf₁ y
  let z : unitInterval := ⟨f₂ x, mem_unitInterval_of_invertible hf₂ x⟩
  have hinv₂ : curveInv f₂ z = curveInv f₁ y := curveInv_apply_comp hf₂ x
  have hzy : |(z : ℝ) - (y : ℝ)| ≤ ‖f₁ - f₂‖ := by
    change |f₂ x - (y : ℝ)| ≤ ‖f₁ - f₂‖
    rw [← hfx₁, abs_sub_comm]
    exact ContinuousMap.norm_coe_le_norm (f₁ - f₂) x
  rw [← hinv₂]
  exact abs_sub_le_modulusOfContinuity (curveInv f₂) hzy

theorem continuousOn_curveInv :
    ContinuousOn curveInv
      {f : C(unitInterval, ℝ) | f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f} := by
  rw [Metric.continuousOn_iff]
  intro f hf ε hε
  rcases exists_pos_modulusOfContinuity_lt (curveInv f) hε with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun g hg hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  exact lt_of_le_of_lt (norm_curveInv_sub_le_modulusOfContinuity hg hf)
    (hδ (norm_nonneg _) (le_of_lt hdist))

theorem continuousOn_curveInv_strictLorenzDomain :
    ContinuousOn curveInv StrictLorenzDomain :=
  continuousOn_curveInv.mono fun _ hL ↦ invertible_of_mem_strictLorenzDomain hL

theorem continuousOn_curveInv_inverseLorenzDomain :
    ContinuousOn curveInv InverseLorenzDomain :=
  continuousOn_curveInv.mono fun _ hF ↦ invertible_of_mem_inverseLorenzDomain hF

/-- The homeomorphism $\iota : \mathcal{L}^\uparrow \simeq_t Y$, $\iota(L) = L^{-1}$, for the
relative uniform topologies. -/
noncomputable def inversionHomeomorph : StrictLorenzDomain ≃ₜ InverseLorenzDomain where
  toFun L := ⟨curveInv L.1, curveInv_mem_inverseLorenzDomain L.2⟩
  invFun F := ⟨curveInv F.1, curveInv_mem_strictLorenzDomain F.2⟩
  left_inv L := Subtype.ext (curveInv_curveInv_of_mem_strictLorenzDomain L.2)
  right_inv F := Subtype.ext (curveInv_curveInv_of_mem_inverseLorenzDomain F.2)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp
      continuousOn_curveInv_strictLorenzDomain).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.mp
      continuousOn_curveInv_inverseLorenzDomain).subtype_mk _

@[simp, grind =]
theorem inversionHomeomorph_apply_coe (L : StrictLorenzDomain) :
    (inversionHomeomorph L : C(unitInterval, ℝ)) = curveInv L.1 :=
  rfl

@[simp, grind =]
theorem inversionHomeomorph_symm_apply_coe (F : InverseLorenzDomain) :
    (inversionHomeomorph.symm F : C(unitInterval, ℝ)) = curveInv F.1 :=
  rfl

/-- Under completeness and closed-graph uniform continuity on $\mathcal{L}$, nontriviality on
$\mathcal{L}$ implies nontriviality on $\mathcal{L}^\uparrow$. -/
theorem nontrivial_on_strictLorenzDomain_of_lorenzDomain
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}
    (hPre : IsCompletePreorderOnLorenz r) (hCont : SatisfiesUniformContinuity r)
    (hNontriv : ∃ L ∈ LorenzDomain, ∃ M ∈ LorenzDomain, StrictRel r L M) :
    ∃ L ∈ StrictLorenzDomain, ∃ M ∈ StrictLorenzDomain, StrictRel r L M := by
  by_contra hTriv
  have hAll : ∀ ⦃A B : C(unitInterval, ℝ)⦄,
      A ∈ StrictLorenzDomain → B ∈ StrictLorenzDomain → r A B := by
    intro A B hA hB
    rcases hPre.1 hA.1 hB.1 with hAB | hBA
    · exact hAB
    · by_contra hnotAB
      exact hTriv ⟨B, hB, A, hA, hBA, hnotAB⟩
  rcases hNontriv with ⟨L, hL, M, hM, _, hnotML⟩
  let ε_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hε_mem : ∀ n, ε_seq n ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    have hdenom : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr hdenom⟩
  let M_seq : ℕ → C(unitInterval, ℝ) := fun n ↦ strictLorenzApproximant (ε_seq n) M
  let L_seq : ℕ → C(unitInterval, ℝ) := fun n ↦ strictLorenzApproximant (ε_seq n) L
  have hM_strict : ∀ n, M_seq n ∈ StrictLorenzDomain :=
    fun n ↦ strictLorenzApproximant_mem_strictLorenzDomain (hε_mem n) hM
  have hL_strict : ∀ n, L_seq n ∈ StrictLorenzDomain :=
    fun n ↦ strictLorenzApproximant_mem_strictLorenzDomain (hε_mem n) hL
  have hε_tend : Filter.Tendsto ε_seq Filter.atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp [ε_seq]
        push_cast
        ring_nf
  have hlim : Filter.Tendsto (fun n ↦ ‖M_seq n - M‖ + ‖L_seq n - L‖) Filter.atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖M_seq n - M‖ + ‖L_seq n - L‖) =
        fun n ↦ ε_seq n * (‖equalityCurve - M‖ + ‖equalityCurve - L‖) := by
      ext n
      rw [norm_strictLorenzApproximant_sub (le_of_lt (hε_mem n).1),
        norm_strictLorenzApproximant_sub (le_of_lt (hε_mem n).1), mul_add]
    rw [heq]
    simpa using hε_tend.mul_const (‖equalityCurve - M‖ + ‖equalityCurve - L‖)
  have hML : r M L :=
    (satisfiesUniformContinuity_iff_seq r).mp hCont M_seq L_seq M L
      (fun n ↦ (hM_strict n).1) (fun n ↦ (hL_strict n).1) hM hL
      (fun n ↦ hAll (hM_strict n) (hL_strict n)) hlim
  exact hnotML hML

/-! ### 3. Convexity and monotonicity from polygonal slopes -/

/-- If $P(y) - P(x) = \int_x^y v(t)\,dt$ on $[a, b]$ with $v$ nondecreasing on $[a, b]$, then $P$
is convex on $[a, b]$. -/
theorem convexOn_of_sub_eq_integral_monotoneOn {a b : ℝ} {P v : ℝ → ℝ}
    (hv : MonotoneOn v (Set.Icc a b))
    (hP : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      P y - P x = ∫ t in x..y, v t) :
    ConvexOn ℝ (Set.Icc a b) P := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc a b) ?_
  intro x y z hx hz hxy hyz
  have hy : y ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hxy), le_trans (le_of_lt hyz) hz.2⟩
  have hxy_sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hyz_sub : Set.Icc y z ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hz.2
  have hint_xy : IntervalIntegrable v MeasureTheory.volume x y :=
    (hv.mono (by rw [Set.uIcc_of_le (le_of_lt hxy)]; exact hxy_sub)).intervalIntegrable
  have hint_yz : IntervalIntegrable v MeasureTheory.volume y z :=
    (hv.mono (by rw [Set.uIcc_of_le (le_of_lt hyz)]; exact hyz_sub)).intervalIntegrable
  have hle_left : P y - P x ≤ (y - x) * v y := by
    rw [hP hx hy (le_of_lt hxy)]
    have hconst : (y - x) * v y = ∫ _ in x..y, v y := by simp
    rw [hconst]
    exact intervalIntegral.integral_mono_on (le_of_lt hxy) hint_xy
      intervalIntegrable_const fun t ht ↦ hv (hxy_sub ht) hy ht.2
  have hle_right : (z - y) * v y ≤ P z - P y := by
    rw [hP hy hz (le_of_lt hyz)]
    have hconst : (z - y) * v y = ∫ _ in y..z, v y := by simp
    rw [hconst]
    exact intervalIntegral.integral_mono_on (le_of_lt hyz) intervalIntegrable_const
      hint_yz fun t ht ↦ hv hy (hyz_sub ht) ht.1
  have h1 : (P y - P x) / (y - x) ≤ v y :=
    (div_le_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)
  have h2 : v y ≤ (P z - P y) / (z - y) :=
    (le_div_iff₀ (sub_pos.mpr hyz)).mpr (by linarith)
  exact le_trans h1 h2

/-- If $P(y) - P(x) = \int_x^y v(t)\,dt$ on $[a, b]$ with $v \ge 0$ on $[a, b]$, then $P$ is
nondecreasing on $[a, b]$. -/
theorem monotoneOn_of_sub_eq_integral_nonneg {a b : ℝ} {P v : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Icc a b, 0 ≤ v t)
    (hP : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      P y - P x = ∫ t in x..y, v t) :
    MonotoneOn P (Set.Icc a b) := by
  intro x hx y hy hxy
  have hnonneg : 0 ≤ ∫ t in x..y, v t :=
    intervalIntegral.integral_nonneg hxy fun t ht ↦
      hv t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
  linarith [hP hx hy hxy]

/-- If $P(y) - P(x) = \int_x^y v(t)\,dt$ on $[a, b]$ with $v(t) \ge m$ on $[a, b]$, then
$P(y) - P(x) \ge m(y - x)$ for $a \le x \le y \le b$. -/
theorem sub_ge_mul_of_sub_eq_integral_ge {a b m : ℝ} {P v : ℝ → ℝ}
    (hint : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      IntervalIntegrable v MeasureTheory.volume x y)
    (hv : ∀ t ∈ Set.Icc a b, m ≤ v t)
    (hP : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      P y - P x = ∫ t in x..y, v t)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    m * (y - x) ≤ P y - P x := by
  rw [hP hx hy hxy]
  have hconst : m * (y - x) = ∫ _ in x..y, m := by simp [mul_comm]
  rw [hconst]
  exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hint hx hy hxy)
    fun t ht ↦ hv t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩

/-- If $P(y) - P(x) = \int_x^y v(t)\,dt$ on $[a, b]$ with $v(t) \ge m > 0$ on $[a, b]$, then $P$
is strictly increasing on $[a, b]$. -/
theorem strictMonoOn_of_sub_eq_integral_ge {a b m : ℝ} {P v : ℝ → ℝ} (hm : 0 < m)
    (hint : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      IntervalIntegrable v MeasureTheory.volume x y)
    (hv : ∀ t ∈ Set.Icc a b, m ≤ v t)
    (hP : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      P y - P x = ∫ t in x..y, v t) :
    StrictMonoOn P (Set.Icc a b) := by
  intro x hx y hy hxy
  have hle := sub_ge_mul_of_sub_eq_integral_ge hint hv hP hx hy (le_of_lt hxy)
  have hpos : 0 < m * (y - x) := mul_pos hm (sub_pos.mpr hxy)
  linarith

/-- Explicit finite-knot piecewise-affine specification of a continuous function $P$ on $[a, b]$
with knots $a = t_0 < t_1 < \dots < t_n = b$ and slopes $s_0, \dots, s_{n-1}$ on the subintervals
$[t_i, t_{i+1}]$. -/
structure IsPiecewiseAffineOn {n : ℕ} (a b : ℝ) (knots : Fin (n + 1) → ℝ)
    (slopes : Fin n → ℝ) (P : ℝ → ℝ) : Prop where
  knot_zero : knots 0 = a
  knot_last : knots (Fin.last n) = b
  strictMono_knots : StrictMono knots
  affine_on_piece : ∀ (i : Fin n) ⦃x : ℝ⦄,
    x ∈ Set.Icc (knots (Fin.castSucc i)) (knots i.succ) →
      P x - P (knots (Fin.castSucc i)) = slopes i * (x - knots (Fin.castSucc i))

theorem isPiecewiseAffineOn_sub_eq_on_piece {n : ℕ} {a b : ℝ} {knots : Fin (n + 1) → ℝ}
    {slopes : Fin n → ℝ} {P : ℝ → ℝ} (hP : IsPiecewiseAffineOn a b knots slopes P)
    (i : Fin n) {x y : ℝ}
    (hx : x ∈ Set.Icc (knots (Fin.castSucc i)) (knots i.succ))
    (hy : y ∈ Set.Icc (knots (Fin.castSucc i)) (knots i.succ)) :
    P y - P x = slopes i * (y - x) := by
  have hx_eq := hP.affine_on_piece i hx
  have hy_eq := hP.affine_on_piece i hy
  linarith

private theorem isPiecewiseAffineOn_init {m : ℕ} {a b : ℝ} {knots : Fin (m + 2) → ℝ}
    {slopes : Fin (m + 1) → ℝ} {P : ℝ → ℝ} (hP : IsPiecewiseAffineOn a b knots slopes P) :
    IsPiecewiseAffineOn a (knots (Fin.castSucc (Fin.last m)))
      (fun j : Fin (m + 1) ↦ knots (Fin.castSucc j))
      (fun j : Fin m ↦ slopes (Fin.castSucc j)) P where
  knot_zero := hP.knot_zero
  knot_last := rfl
  strictMono_knots _ _ hj := hP.strictMono_knots (Fin.castSucc_lt_castSucc_iff.mpr hj)
  affine_on_piece j _ hx := hP.affine_on_piece (Fin.castSucc j) hx

private theorem exists_piece_of_mem_Ico {n : ℕ} {a b : ℝ} {knots : Fin (n + 1) → ℝ}
    {slopes : Fin n → ℝ} {P : ℝ → ℝ} (hP : IsPiecewiseAffineOn a b knots slopes P)
    {t : ℝ} (ht : t ∈ Set.Ico a b) :
    ∃ i : Fin n, t ∈ Set.Ico (knots (Fin.castSucc i)) (knots i.succ) := by
  induction n generalizing b with
  | zero =>
    have hab : a = b := hP.knot_zero.symm.trans hP.knot_last
    exfalso
    linarith [ht.1, ht.2]
  | succ m ih =>
    by_cases hlast : knots (Fin.castSucc (Fin.last m)) ≤ t
    · refine ⟨Fin.last m, hlast, ?_⟩
      simpa [hP.knot_last] using ht.2
    · push Not at hlast
      rcases ih (isPiecewiseAffineOn_init hP) ⟨ht.1, hlast⟩ with ⟨j, hj⟩
      exact ⟨Fin.castSucc j, hj⟩

/-- The right-continuous step slope function $v_P$ associated to a piecewise-affine function $P$
with knots `knots` and slopes `slopes`. -/
noncomputable def polygonalSlopeStep {n : ℕ} (knots : Fin (n + 1) → ℝ)
    (slopes : Fin n → ℝ) (t : ℝ) : ℝ :=
  @dite _ (∃ i : Fin n, t ∈ Set.Ico (knots (Fin.castSucc i)) (knots i.succ))
    (Classical.propDecidable _)
    (fun h ↦ slopes (Classical.choose h))
    (fun _ ↦ @dite _ (0 < n) (Classical.propDecidable _)
      (fun hn ↦ slopes ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      (fun _ ↦ 0))

private theorem piece_unique {n : ℕ} {knots : Fin (n + 1) → ℝ} (hmono : StrictMono knots)
    {i j : Fin n} {t : ℝ}
    (hi : t ∈ Set.Ico (knots (Fin.castSucc i)) (knots i.succ))
    (hj : t ∈ Set.Ico (knots (Fin.castSucc j)) (knots j.succ)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i.succ ≤ Fin.castSucc j := Fin.succ_le_castSucc_iff.mpr hlt
    have hknot : knots i.succ ≤ knots (Fin.castSucc j) := hmono.monotone hle
    linarith [hi.2, hj.1]
  · have hle : j.succ ≤ Fin.castSucc i := Fin.succ_le_castSucc_iff.mpr hgt
    have hknot : knots j.succ ≤ knots (Fin.castSucc i) := hmono.monotone hle
    linarith [hj.2, hi.1]

theorem polygonalSlopeStep_of_mem_Ico {n : ℕ} {knots : Fin (n + 1) → ℝ}
    (hmono : StrictMono knots) (slopes : Fin n → ℝ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ico (knots (Fin.castSucc i)) (knots i.succ)) :
    polygonalSlopeStep knots slopes t = slopes i := by
  have hex : ∃ j : Fin n, t ∈ Set.Ico (knots (Fin.castSucc j)) (knots j.succ) := ⟨i, ht⟩
  unfold polygonalSlopeStep
  split_ifs
  congr 1
  exact piece_unique hmono (Classical.choose_spec hex) ht

private theorem polygonalSlopeStep_at_last {n : ℕ} {a b : ℝ} {knots : Fin (n + 1) → ℝ}
    {slopes : Fin n → ℝ} {P : ℝ → ℝ} (hP : IsPiecewiseAffineOn a b knots slopes P)
    (hn : 0 < n) :
    polygonalSlopeStep knots slopes b = slopes ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  have hnot : ¬∃ j : Fin n, b ∈ Set.Ico (knots (Fin.castSucc j)) (knots j.succ) := by
    rintro ⟨j, -, hjb⟩
    have hle : knots j.succ ≤ b := by
      rw [← hP.knot_last]
      exact hP.strictMono_knots.monotone (Fin.le_last j.succ)
    linarith
  unfold polygonalSlopeStep
  split_ifs
  rfl

theorem monotoneOn_polygonalSlopeStep {n : ℕ} {a b : ℝ} {knots : Fin (n + 1) → ℝ}
    {slopes : Fin n → ℝ} {P : ℝ → ℝ} (hP : IsPiecewiseAffineOn a b knots slopes P)
    (hslopes : Monotone slopes) :
    MonotoneOn (polygonalSlopeStep knots slopes) (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hlt_ab : a < b := lt_of_le_of_lt hx.1 (lt_of_lt_of_le hlt hy.2)
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      subst hn0
      have hab : a = b := hP.knot_zero.symm.trans hP.knot_last
      linarith
    rcases exists_piece_of_mem_Ico hP ⟨hx.1, lt_of_lt_of_le hlt hy.2⟩ with ⟨i, hi⟩
    rw [polygonalSlopeStep_of_mem_Ico hP.strictMono_knots slopes i hi]
    rcases eq_or_lt_of_le hy.2 with rfl | hyb
    · rw [polygonalSlopeStep_at_last hP hn]
      exact hslopes (Nat.le_sub_one_of_lt i.2)
    · rcases exists_piece_of_mem_Ico hP ⟨le_trans hx.1 (le_of_lt hlt), hyb⟩ with ⟨j, hj⟩
      rw [polygonalSlopeStep_of_mem_Ico hP.strictMono_knots slopes j hj]
      apply hslopes
      by_contra hji
      push Not at hji
      have hle : j.succ ≤ Fin.castSucc i := Fin.succ_le_castSucc_iff.mpr hji
      have hknot : knots j.succ ≤ knots (Fin.castSucc i) := hP.strictMono_knots.monotone hle
      linarith [hi.1, hj.2]

theorem continuousOn_of_isPiecewiseAffineOn {n : ℕ} {a b : ℝ} {knots : Fin (n + 1) → ℝ}
    {slopes : Fin n → ℝ} {P : ℝ → ℝ} (hP : IsPiecewiseAffineOn a b knots slopes P) :
    ContinuousOn P (Set.Icc a b) := by
  induction n generalizing b with
  | zero =>
    have hab : a = b := hP.knot_zero.symm.trans hP.knot_last
    subst hab
    rw [Set.Icc_self]
    exact continuousOn_singleton P a
  | succ m ih =>
    let c := knots (Fin.castSucc (Fin.last m))
    have hcont_left : ContinuousOn P (Set.Icc a c) := ih (isPiecewiseAffineOn_init hP)
    have hcont_right : ContinuousOn P (Set.Icc c b) := by
      have haff : ContinuousOn
          (fun x ↦ P c + slopes (Fin.last m) * (x - c)) (Set.Icc c b) := by fun_prop
      refine haff.congr fun x hx ↦ ?_
      have hx' : x ∈ Set.Icc (knots (Fin.castSucc (Fin.last m))) (knots (Fin.last m).succ) := by
        simpa [c, hP.knot_last] using hx
      linarith [hP.affine_on_piece (Fin.last m) hx']
    have hac : a ≤ c := by
      rw [← hP.knot_zero]
      exact hP.strictMono_knots.monotone (Fin.zero_le _)
    have hcb : c ≤ b := by
      rw [← hP.knot_last]
      exact hP.strictMono_knots.monotone (Fin.le_last _)
    have hunion : Set.Icc a b = Set.Icc a c ∪ Set.Icc c b :=
      (Set.Icc_union_Icc_eq_Icc hac hcb).symm
    rw [hunion]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc

private theorem hasDerivWithinAt_Ioi_of_isPiecewiseAffineOn {n : ℕ} {a b : ℝ}
    {knots : Fin (n + 1) → ℝ} {slopes : Fin n → ℝ} {P : ℝ → ℝ}
    (hP : IsPiecewiseAffineOn a b knots slopes P) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    HasDerivWithinAt P (polygonalSlopeStep knots slopes x) (Set.Ioi x) x := by
  rcases exists_piece_of_mem_Ico hP hx with ⟨i, hi⟩
  rw [polygonalSlopeStep_of_mem_Ico hP.strictMono_knots slopes i hi]
  let c := knots (Fin.castSucc i)
  let d := knots i.succ
  have haff : HasDerivWithinAt (fun y ↦ P c + slopes i * (y - c)) (slopes i) (Set.Ioi x) x := by
    have h1 := ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x c)).const_mul (slopes i)
    have h2 := (hasDerivAt_const x (P c)).add h1
    have heq : (0 : ℝ) + slopes i * (1 - 0) = slopes i := by ring
    rw [heq] at h2
    exact h2.hasDerivWithinAt
  refine haff.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hi.2)] with y hy_gt hy_lt
    have hy_mem : y ∈ Set.Icc c d := ⟨le_trans hi.1 (le_of_lt hy_gt), le_of_lt hy_lt⟩
    linarith [hP.affine_on_piece i hy_mem]
  · have hx_mem : x ∈ Set.Icc c d := ⟨hi.1, le_of_lt hi.2⟩
    linarith [hP.affine_on_piece i hx_mem]

/-- A continuous piecewise-affine function on $[a, b]$ with nondecreasing successive slopes is
convex on $[a, b]$. -/
theorem convexOn_of_isPiecewiseAffineOn_monotone_slopes {n : ℕ} {a b : ℝ}
    {knots : Fin (n + 1) → ℝ} {slopes : Fin n → ℝ} {P : ℝ → ℝ}
    (hP : IsPiecewiseAffineOn a b knots slopes P) (hslopes : Monotone slopes) :
    ConvexOn ℝ (Set.Icc a b) P := by
  have hv_mono := monotoneOn_polygonalSlopeStep hP hslopes
  have hcont := continuousOn_of_isPiecewiseAffineOn hP
  refine convexOn_of_sub_eq_integral_monotoneOn hv_mono ?_
  intro x y hx hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hint : IntervalIntegrable (polygonalSlopeStep knots slopes) MeasureTheory.volume x y :=
    (hv_mono.mono (by rw [Set.uIcc_of_le hxy]; exact hsub)).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy (hcont.mono hsub)
    (fun t ht ↦ hasDerivWithinAt_Ioi_of_isPiecewiseAffineOn hP
      ⟨le_trans hx.1 (le_of_lt ht.1), lt_of_lt_of_le ht.2 hy.2⟩)
    hint).symm

/-- If all slopes of a continuous piecewise-affine function $P$ on $[a, b]$ are bounded below by
$m$, then $P(y) - P(x) \ge m(y - x)$ for all $a \le x \le y \le b$. -/
theorem sub_ge_of_isPiecewiseAffineOn_le_slopes {n : ℕ} {a b m : ℝ}
    {knots : Fin (n + 1) → ℝ} {slopes : Fin n → ℝ} {P : ℝ → ℝ}
    (hP : IsPiecewiseAffineOn a b knots slopes P) (hm : ∀ i : Fin n, m ≤ slopes i) :
    ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → m * (y - x) ≤ P y - P x := by
  induction n generalizing b with
  | zero =>
    intro x y hx hy _
    have hab : a = b := hP.knot_zero.symm.trans hP.knot_last
    have hxy : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
    subst hxy
    simp
  | succ k ih =>
    let c := knots (Fin.castSucc (Fin.last k))
    have hP' := isPiecewiseAffineOn_init hP
    have hac : a ≤ c := by
      rw [← hP.knot_zero]
      exact hP.strictMono_knots.monotone (Fin.zero_le _)
    have hcb : c ≤ b := by
      rw [← hP.knot_last]
      exact hP.strictMono_knots.monotone (Fin.le_last _)
    have hright : ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc c b → v ∈ Set.Icc c b → u ≤ v →
        m * (v - u) ≤ P v - P u := by
      intro u v hu hv huv
      have hu' : u ∈ Set.Icc (knots (Fin.castSucc (Fin.last k))) (knots (Fin.last k).succ) := by
        simpa [c, hP.knot_last] using hu
      have hv' : v ∈ Set.Icc (knots (Fin.castSucc (Fin.last k))) (knots (Fin.last k).succ) := by
        simpa [c, hP.knot_last] using hv
      rw [isPiecewiseAffineOn_sub_eq_on_piece hP (Fin.last k) hu' hv']
      exact mul_le_mul_of_nonneg_right (hm (Fin.last k)) (sub_nonneg.mpr huv)
    intro x y hx hy hxy
    by_cases hyc : y ≤ c
    · exact ih hP' (fun j ↦ hm (Fin.castSucc j)) ⟨hx.1, le_trans hxy hyc⟩ ⟨hy.1, hyc⟩ hxy
    · push Not at hyc
      by_cases hxc : c ≤ x
      · exact hright ⟨hxc, hx.2⟩ ⟨le_of_lt hyc, hy.2⟩ hxy
      · push Not at hxc
        have h1 := ih hP' (fun j ↦ hm (Fin.castSucc j))
          ⟨hx.1, le_of_lt hxc⟩ ⟨hac, le_rfl⟩ (le_of_lt hxc)
        have h2 := hright ⟨le_rfl, hcb⟩ ⟨le_of_lt hyc, hy.2⟩ (le_of_lt hyc)
        linarith

/-- If all slopes of a continuous piecewise-affine function $P$ on $[a, b]$ are nonnegative, then
$P$ is nondecreasing on $[a, b]$. -/
theorem monotoneOn_of_isPiecewiseAffineOn_nonneg_slopes {n : ℕ} {a b : ℝ}
    {knots : Fin (n + 1) → ℝ} {slopes : Fin n → ℝ} {P : ℝ → ℝ}
    (hP : IsPiecewiseAffineOn a b knots slopes P) (hslopes : ∀ i : Fin n, 0 ≤ slopes i) :
    MonotoneOn P (Set.Icc a b) := by
  intro x hx y hy hxy
  have h := sub_ge_of_isPiecewiseAffineOn_le_slopes hP hslopes hx hy hxy
  linarith

/-- If all slopes of a continuous piecewise-affine function $P$ on $[a, b]$ are strictly positive,
then $P$ is strictly increasing on $[a, b]$. -/
theorem strictMonoOn_of_isPiecewiseAffineOn_pos_slopes {n : ℕ} {a b : ℝ}
    {knots : Fin (n + 1) → ℝ} {slopes : Fin n → ℝ} {P : ℝ → ℝ}
    (hP : IsPiecewiseAffineOn a b knots slopes P) (hslopes : ∀ i : Fin n, 0 < slopes i) :
    StrictMonoOn P (Set.Icc a b) := by
  intro x hx y hy hxy
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hab : a = b := hP.knot_zero.symm.trans hP.knot_last
    linarith [hx.1, hx.2, hy.1, hy.2]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases Finset.exists_min_image Finset.univ slopes Finset.univ_nonempty with ⟨i₀, -, hi₀_min⟩
  have hm_pos : 0 < slopes i₀ := hslopes i₀
  have hge := sub_ge_of_isPiecewiseAffineOn_le_slopes hP
    (fun i ↦ hi₀_min i (Finset.mem_univ i)) hx hy (le_of_lt hxy)
  have hmul_pos : 0 < slopes i₀ * (y - x) := mul_pos hm_pos (sub_pos.mpr hxy)
  linarith

/-! ### 4. Coordinate form of an affine function -/

private def coordSingle {m : ℕ} (i : Fin m) (t : ℝ) : Fin m → ℝ :=
  fun j ↦ if j = i then t else 0

private def coordProj {m : ℕ} (S : Finset (Fin m)) (w : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ if j ∈ S then w j else 0

private theorem norm_coordSingle_le {m : ℕ} (i : Fin m) (t : ℝ) :
    ‖coordSingle i t‖ ≤ |t| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).mpr fun j ↦ ?_
  dsimp [coordSingle]
  split_ifs
  · exact le_rfl
  · simp

private theorem coordSingle_mul {m : ℕ} (i : Fin m) (s t : ℝ) :
    coordSingle i (s * t) = s • coordSingle i t := by
  ext j
  dsimp [coordSingle]
  split_ifs <;> ring

private theorem coordSingle_neg {m : ℕ} (i : Fin m) (t : ℝ) :
    coordSingle i (-t) = -coordSingle i t := by
  ext j
  dsimp [coordSingle]
  split_ifs <;> ring

private theorem norm_coordProj_le {m : ℕ} (S : Finset (Fin m)) (w : Fin m → ℝ) :
    ‖coordProj S w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j ↦ ?_
  dsimp [coordProj]
  split_ifs
  · exact norm_le_pi_norm w j
  · simp

private theorem coordProj_empty {m : ℕ} (w : Fin m → ℝ) :
    coordProj ∅ w = 0 := by
  ext j
  simp [coordProj]

private theorem coordProj_univ {m : ℕ} (w : Fin m → ℝ) :
    coordProj Finset.univ w = w := by
  ext j
  simp [coordProj]

private theorem coordProj_insert {m : ℕ} {S : Finset (Fin m)} {i : Fin m}
    (hi : i ∉ S) (w : Fin m → ℝ) :
    coordProj (insert i S) w = coordProj S w + coordSingle i (w i) := by
  ext j
  dsimp [coordProj, coordSingle]
  by_cases hji : j = i
  · subst hji
    simp [hi]
  · simp [hji]

private theorem affine_ray_sub {m : ℕ} {D : Set (Fin m → ℝ)} (hD_conv : Convex ℝ D)
    {f : (Fin m → ℝ) → ℝ}
    (hf : ∀ ⦃x y : Fin m → ℝ⦄, x ∈ D → y ∈ D → ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
      f (l • x + (1 - l) • y) = l * f x + (1 - l) * f y)
    {p u : Fin m → ℝ} (hp : p ∈ D) (hpu : p + u ∈ D) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    p + s • u ∈ D ∧ f (p + s • u) - f p = s * (f (p + u) - f p) := by
  have hcomb : s • (p + u) + (1 - s) • p = p + s • u := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmem : p + s • u ∈ D :=
    hcomb ▸ hD_conv hpu hp hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
  have h := hf hpu hp hs
  rw [hcomb] at h
  exact ⟨hmem, by linarith⟩

private theorem affine_neg_sub {m : ℕ} {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hf : ∀ ⦃x y : Fin m → ℝ⦄, x ∈ D → y ∈ D → ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
      f (l • x + (1 - l) • y) = l * f x + (1 - l) * f y)
    {p u : Fin m → ℝ} (hpu : p + u ∈ D) (hpmu : p + (-u) ∈ D) :
    f (p + (-u)) - f p = -(f (p + u) - f p) := by
  have hmid : (1 / 2 : ℝ) • (p + u) + (1 - (1 / 2 : ℝ)) • (p + (-u)) = p := by
    ext j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := hf hpu hpmu (l := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hmid] at h
  linarith

private theorem affine_add_sub {m : ℕ} {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hf : ∀ ⦃x y : Fin m → ℝ⦄, x ∈ D → y ∈ D → ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
      f (l • x + (1 - l) • y) = l * f x + (1 - l) * f y)
    {p u v : Fin m → ℝ} (hp : p ∈ D) (hpu : p + u ∈ D) (hpv : p + v ∈ D)
    (hpuv : p + (u + v) ∈ D) :
    f (p + (u + v)) - f p = (f (p + u) - f p) + (f (p + v) - f p) := by
  have hmid :
      (1 / 2 : ℝ) • (p + (u + v)) + (1 - (1 / 2 : ℝ)) • p =
        (1 / 2 : ℝ) • (p + u) + (1 - (1 / 2 : ℝ)) • (p + v) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := hf hpuv hp (l := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := hf hpu hpv (l := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hmid, h2] at h1
  linarith

/-- Coordinate form of a real-valued affine function on a nonempty open convex subset
$D \subseteq \mathbb{R}^m$: there exist $a_0 \in \mathbb{R}$ and $a \in \mathbb{R}^m$ such that
$f(x) = a_0 + \sum_{i=1}^m a_i x_i$ for all $x \in D$. -/
theorem exists_affine_coords_on_open_convex {m : ℕ} {D : Set (Fin m → ℝ)}
    (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {f : (Fin m → ℝ) → ℝ}
    (hf : ∀ ⦃x y : Fin m → ℝ⦄, x ∈ D → y ∈ D → ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
      f (l • x + (1 - l) • y) = l * f x + (1 - l) * f y) :
    ∃ (a₀ : ℝ) (a : Fin m → ℝ), ∀ x ∈ D, f x = a₀ + ∑ i : Fin m, a i * x i := by
  rcases hD_ne with ⟨p, hp⟩
  rcases Metric.isOpen_iff.mp hD_open p hp with ⟨r, hr_pos, hball⟩
  let h : ℝ := r / 2
  have hh_pos : 0 < h := half_pos hr_pos
  have hh_lt_r : h < r := half_lt_self hr_pos
  let a : Fin m → ℝ := fun i ↦ (f (p + coordSingle i h) - f p) / h
  have hmem_of_norm : ∀ ⦃u : Fin m → ℝ⦄, ‖u‖ < r → p + u ∈ D := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, dist_self_add_left]
    exact hu
  have hsingle_mem : ∀ (i : Fin m) ⦃t : ℝ⦄, |t| < r → p + coordSingle i t ∈ D := by
    intro i t ht
    exact hmem_of_norm (lt_of_le_of_lt (norm_coordSingle_le i t) ht)
  have hcoord_pos : ∀ (i : Fin m) ⦃t : ℝ⦄, 0 ≤ t → t < r →
      f (p + coordSingle i t) - f p = a i * t := by
    intro i t ht_nonneg ht_lt
    by_cases hth : t ≤ h
    · have hs_mem : t / h ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht_nonneg (le_of_lt hh_pos), (div_le_one hh_pos).mpr hth⟩
      have hscale : (t / h) * h = t := div_mul_cancel₀ t (ne_of_gt hh_pos)
      have hray :=
        (affine_ray_sub hD_conv hf hp (hsingle_mem i (by rwa [abs_of_pos hh_pos])) hs_mem).2
      rw [← coordSingle_mul i (t / h) h, hscale] at hray
      rw [hray]
      dsimp [a]
      ring
    · push Not at hth
      have ht_pos : 0 < t := lt_trans hh_pos hth
      have hs_mem : h / t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (le_of_lt hh_pos) (le_of_lt ht_pos),
          (div_le_one ht_pos).mpr (le_of_lt hth)⟩
      have hscale : (h / t) * t = h := div_mul_cancel₀ h (ne_of_gt ht_pos)
      have hray :=
        (affine_ray_sub hD_conv hf hp (hsingle_mem i (by rwa [abs_of_pos ht_pos])) hs_mem).2
      rw [← coordSingle_mul i (h / t) t, hscale] at hray
      have hmul : (f (p + coordSingle i h) - f p) * (t / h) =
          f (p + coordSingle i t) - f p := by
        rw [hray]
        field_simp [ne_of_gt hh_pos, ne_of_gt ht_pos]
      rw [← hmul]
      dsimp [a]
      ring
  have hcoord : ∀ (i : Fin m) ⦃t : ℝ⦄, |t| < r →
      f (p + coordSingle i t) - f p = a i * t := by
    intro i t ht
    rcases le_or_gt 0 t with ht_nonneg | ht_neg
    · exact hcoord_pos i ht_nonneg (by rwa [abs_of_nonneg ht_nonneg] at ht)
    · have hmt_pos : 0 ≤ -t := by linarith
      have hmt_lt : -t < r := by
        have : |-t| < r := by simpa using ht
        rwa [abs_of_nonneg hmt_pos] at this
      have hpos_eq := hcoord_pos i hmt_pos hmt_lt
      have hneg_eq := affine_neg_sub hf (hsingle_mem i ht)
        (by rw [← coordSingle_neg]; exact hsingle_mem i (by simpa using ht))
      rw [← coordSingle_neg] at hneg_eq
      linarith
  have hball_sum : ∀ (S : Finset (Fin m)) ⦃w : Fin m → ℝ⦄, ‖w‖ < r →
      f (p + coordProj S w) - f p = ∑ i ∈ S, a i * w i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w _
      simp [coordProj_empty]
    | @insert i S hi ih =>
      intro w hw
      have hS_mem : p + coordProj S w ∈ D :=
        hmem_of_norm (lt_of_le_of_lt (norm_coordProj_le S w) hw)
      have hwi_lt : |w i| < r := lt_of_le_of_lt (norm_le_pi_norm w i) hw
      have hi_mem : p + coordSingle i (w i) ∈ D := hsingle_mem i hwi_lt
      have hins_mem : p + (coordProj S w + coordSingle i (w i)) ∈ D := by
        rw [← coordProj_insert hi w]
        exact hmem_of_norm (lt_of_le_of_lt (norm_coordProj_le (insert i S) w) hw)
      rw [coordProj_insert hi w, affine_add_sub hf hp hS_mem hi_mem hins_mem,
        ih hw, hcoord i hwi_lt, Finset.sum_insert hi, add_comm]
  refine ⟨f p - ∑ i : Fin m, a i * p i, a, fun q hq ↦ ?_⟩
  let t : ℝ := min (1 / 2) ((r / 2) / (‖q - p‖ + 1))
  have hdenom : 0 < ‖q - p‖ + 1 := by positivity
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hh_pos hdenom)
  have ht_le_one : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hnorm_t : ‖t • (q - p)‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have ht_le : t ≤ (r / 2) / (‖q - p‖ + 1) := min_le_right _ _
    have h1 : t * ‖q - p‖ ≤ ((r / 2) / (‖q - p‖ + 1)) * ‖q - p‖ :=
      mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    have h2 : ((r / 2) / (‖q - p‖ + 1)) * ‖q - p‖ < r / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
      linarith
    linarith
  have hray_q : f (p + t • (q - p)) - f p = t * (f q - f p) := by
    have hpu : p + (q - p) ∈ D := by simpa using hq
    have h := (affine_ray_sub hD_conv hf hp hpu ⟨le_of_lt ht_pos, ht_le_one⟩).2
    simpa using h
  have hball_q := hball_sum Finset.univ hnorm_t
  rw [coordProj_univ] at hball_q
  have hsum_t : (∑ i : Fin m, a i * (t • (q - p)) i) =
      t * ((∑ i : Fin m, a i * q i) - ∑ i : Fin m, a i * p i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hsum_t] at hball_q
  have hmul_eq : t * (f q - f p) =
      t * ((∑ i : Fin m, a i * q i) - ∑ i : Fin m, a i * p i) :=
    hray_q.symm.trans hball_q
  have hsub_eq : f q - f p = (∑ i : Fin m, a i * q i) - ∑ i : Fin m, a i * p i :=
    mul_left_cancel₀ (ne_of_gt ht_pos) hmul_eq
  linarith

/-- Two-dimensional coordinate form on an open square $(-\delta, \delta)^2$: if
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is affine on $(-\delta, \delta)^2$ ($\delta > 0$),
then there exist $a_0, a_1, a_2 \in \mathbb{R}$ such that $f(s, t) = a_0 + a_1 s + a_2 t$ for all
$|s| < \delta, |t| < \delta$. -/
theorem exists_affine_coords_on_open_square {δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ∀ ⦃p q : ℝ × ℝ⦄,
      (|p.1| < δ ∧ |p.2| < δ) → (|q.1| < δ ∧ |q.2| < δ) →
        ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
          f (l * p.1 + (1 - l) * q.1, l * p.2 + (1 - l) * q.2) =
            l * f p + (1 - l) * f q) :
    ∃ a₀ a₁ a₂ : ℝ, ∀ ⦃s t : ℝ⦄, |s| < δ → |t| < δ → f (s, t) = a₀ + a₁ * s + a₂ * t := by
  let D : Set (Fin 2 → ℝ) := Metric.ball 0 δ
  have hmem_D : ∀ (v : Fin 2 → ℝ), v ∈ D ↔ |v 0| < δ ∧ |v 1| < δ := by
    intro v
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
    simp [Fin.forall_fin_two, Real.norm_eq_abs]
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_ball_self hδ⟩
  have hD_open : IsOpen D := Metric.isOpen_ball
  have hD_conv : Convex ℝ D := convex_ball 0 δ
  let g : (Fin 2 → ℝ) → ℝ := fun v ↦ f (v 0, v 1)
  have hg : ∀ ⦃x y : Fin 2 → ℝ⦄, x ∈ D → y ∈ D → ∀ ⦃l : ℝ⦄, l ∈ Set.Icc (0 : ℝ) 1 →
      g (l • x + (1 - l) • y) = l * g x + (1 - l) * g y := by
    intro x y hx hy l hl
    exact @hf (x 0, x 1) (y 0, y 1) ((hmem_D x).mp hx) ((hmem_D y).mp hy) l hl
  rcases exists_affine_coords_on_open_convex hD_ne hD_open hD_conv hg with ⟨a₀, a, ha⟩
  refine ⟨a₀, a 0, a 1, fun s t hs ht ↦ ?_⟩
  let v : Fin 2 → ℝ := ![s, t]
  have hv : v ∈ D := (hmem_D v).mpr ⟨hs, ht⟩
  have h := ha v hv
  simpa [g, v, Fin.sum_univ_two, add_assoc] using h

end Papers.arxiv_2610_40312
