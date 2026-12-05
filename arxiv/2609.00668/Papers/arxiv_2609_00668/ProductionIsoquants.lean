module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongha Lee, Suhwan Lee, Jae Won Lee,
   "Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations",
   arXiv:2609.00668, https://arxiv.org/abs/2609.00668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00668.MainRigidity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_00668.ResonantExamples
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Weighted-Homogeneous Production Functions and Finite-Output-Level Isoquant Rigidity

This module formalizes the microeconomic production-function application: weighted-homogeneous
production functions on the positive orthant `ℝ_{++}^n`, transport of isoquants under diagonal
dilations, finite-output-level isoquant rigidity under pair-sum nonresonance, the explicit gauge
representation `f(x) = c_0 \rho(x)^q`, a three-input realization with weights `(1, 2, 3)`,
marginal rates of technical substitution (`\mathrm{MRTS}_{ij}`), and quasi-concavity, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00668.posOrthant`,
  `Papers.arxiv_2609_00668.IsWeightedHomProductionFun`,
  `Papers.arxiv_2609_00668.isoquant`: positive orthant `ℝ_{++}^n`, weighted-homogeneous
  production functions, and isoquant level sets `M_c = f^{-1}(c) ∩ ℝ_{++}^n`.
- `Papers.arxiv_2609_00668.lem_isoquanttransport_image`,
  `Papers.arxiv_2609_00668.lem_isoquanttransport_nonempty`,
  `Papers.arxiv_2609_00668.isRegularDefiningFunction_isoquant`,
  `Papers.arxiv_2609_00668.isEmbeddedC2Hypersurface_isoquant`,
  `Papers.arxiv_2609_00668.unitNormal_isoquant_pos`: isoquant transport `D_t(M_c) = M_{t^q c}`,
  nonemptiness, regularity, and positive unit normal components.
- `Papers.arxiv_2609_00668.prodGauge`, `Papers.arxiv_2609_00668.prodGauge_spec`,
  `Papers.arxiv_2609_00668.cor_production`: finite-output-level (`n.choose 2` levels) isoquant
  rigidity and explicit representation `f(x) = c_0 \rho(x)^q`.
- `Papers.arxiv_2609_00668.threeInputWeights`,
  `Papers.arxiv_2609_00668.threeInputProductionFun`,
  `Papers.arxiv_2609_00668.ex_production`: nonresonant three-input realization with weights
  `(1, 2, 3)`.
- `Papers.arxiv_2609_00668.mrts`, `Papers.arxiv_2609_00668.mrts_eq_on_isoquant`,
  `Papers.arxiv_2609_00668.convex_upperContourSet_of_prodGauge`: pairwise marginal rate of
  technical substitution along isoquants and convexity of upper contour sets (quasi-concavity).

## Source correspondence

- `\label{def:production}`, `\label{eq:weightedhom}`: `posOrthant`,
  `IsWeightedHomProductionFun`, `isoquant`.
- `\label{lem:isoquanttransport}`, `\label{eq:isoquanttransport}`: `lem_isoquanttransport_image`,
  `lem_isoquanttransport_nonempty`, `isRegularDefiningFunction_isoquant`,
  `isEmbeddedC2Hypersurface_isoquant`, `unitNormal_isoquant_pos`.
- `\label{cor:production}`,
  `\label{eq:gaugeeq}`: `prodGauge`, `prodGauge_spec`, `prodGauge_unique`, `cor_production`.
- `\label{ex:production}`, `\label{eq:threeinputrho}`: `threeInputWeights`,
  `threeInputProductionFun`, `ex_production`.
- `\label{eq:mrts}`: `mrts`, `mrts_eq_of_prodGauge`, `mrts_eq_on_isoquant`,
  `convex_upperContourSet_of_prodGauge`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_00668

/-! ### 1. Weighted-homogeneous production functions and isoquant transport -/

section ProductionDefinitions

/-- The positive orthant `ℝ_{++}^n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i}`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 < x i}

theorem mem_posOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posOrthant n ↔ ∀ i : Fin n, 0 < x i := by rfl

theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x i} := by
    ext x; simp [posOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (contDiff_coord (n := n) (r := 1) i).continuous

theorem nonempty_posOrthant (n : ℕ) : (posOrthant n).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases lt_or_eq_of_le ha with ha0 | rfl
  · nlinarith [hx i, hy i]
  · simp only [zero_add] at hab
    subst hab
    simpa using hy i

theorem diagDilation_mem_posOrthant {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n) :
    diagDilation g t x ∈ posOrthant n := fun i ↦ by
  rw [diagDilation_apply]
  exact mul_pos (Real.rpow_pos_of_pos ht _) (hx i)

/-- A `C^2` function `f : ℝ_{++}^n → ℝ_{++}` (`1 ≤ n`) is a **weighted-homogeneous production
function** with positive weights `g` and degree `q > 0` if `∂_i f > 0` on `ℝ_{++}^n` for all `i`
and `f(D_t x) = t^q f(x)` for all `x ∈ ℝ_{++}^n` and `t > 0`. -/
def IsWeightedHomProductionFun {n : ℕ} (g : Fin n → ℝ) (q : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  1 ≤ n ∧ IsPosWeights g ∧ 0 < q ∧
    ContDiffOn ℝ 2 f (posOrthant n) ∧
    (∀ x ∈ posOrthant n, 0 < f x) ∧
    (∀ x ∈ posOrthant n, ∀ i : Fin n, 0 < coordPartial f i x) ∧
    (∀ x ∈ posOrthant n, ∀ t : ℝ, 0 < t → f (diagDilation g t x) = t ^ q * f x)

/-- The isoquant `M_c = {x ∈ ℝ_{++}^n | f x = c}` at output level `c`. -/
def isoquant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ posOrthant n | f x = c}

theorem mem_isoquant_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ isoquant f c ↔ x ∈ posOrthant n ∧ f x = c := by rfl

theorem isoquant_subset_posOrthant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    isoquant f c ⊆ posOrthant n := fun _ hx ↦ hx.1

private theorem mem_diagDilation_image {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (S : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ diagDilation g t '' S ↔ diagDilation g t⁻¹ y ∈ S := by
  refine ⟨?_, fun hy ↦ ⟨diagDilation g t⁻¹ y, hy, diagDilation_apply_inv g ht y⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [diagDilation_inv_apply g ht]

/-- **Isoquant transport**:
`diagDilation g t '' isoquant f c = isoquant f (t ^ q * c)` for all `t > 0`. -/
theorem lem_isoquanttransport_image {n : ℕ} {g : Fin n → ℝ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeightedHomProductionFun g q f)
    (c : ℝ) {t : ℝ} (ht : 0 < t) :
    diagDilation g t '' isoquant f c = isoquant f (t ^ q * c) := by
  obtain ⟨_, _, _, _, _, _, hhom⟩ := hf
  ext y
  rw [mem_diagDilation_image g ht, mem_isoquant_iff, mem_isoquant_iff]
  refine ⟨fun ⟨hxpos, hfx⟩ ↦ ⟨?_, ?_⟩, fun ⟨hypos, hfy⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa [diagDilation_apply_inv g ht] using diagDilation_mem_posOrthant g ht hxpos
  · have h := hhom (diagDilation g t⁻¹ y) hxpos t ht
    rwa [diagDilation_apply_inv g ht, hfx] at h
  · exact diagDilation_mem_posOrthant g (inv_pos.2 ht) hypos
  · rw [hhom y hypos t⁻¹ (inv_pos.2 ht), hfy, Real.inv_rpow ht.le, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos ht q).ne', one_mul]

/-- Every isoquant `isoquant f c` (`c > 0`) is nonempty. -/
theorem lem_isoquanttransport_nonempty {n : ℕ} {g : Fin n → ℝ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeightedHomProductionFun g q f)
    {c : ℝ} (hc : 0 < c) :
    (isoquant f c).Nonempty := by
  obtain ⟨_, _, hq, _, hpos, _, hhom⟩ := hf
  obtain ⟨x₀, hx₀⟩ := nonempty_posOrthant n
  have hfx₀ : 0 < f x₀ := hpos x₀ hx₀
  let t : ℝ := (c / f x₀) ^ (1 / q)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hc hfx₀) _
  refine ⟨diagDilation g t x₀, diagDilation_mem_posOrthant g ht hx₀, ?_⟩
  rw [hhom x₀ hx₀ t ht]
  dsimp [t]
  rw [← Real.rpow_mul (div_nonneg hc.le hfx₀.le), one_div_mul_cancel hq.ne', Real.rpow_one,
    div_mul_cancel₀ _ hfx₀.ne']

/-- `x ↦ f x - c` is a global regular defining function for `isoquant f c` on `posOrthant n`. -/
theorem isRegularDefiningFunction_isoquant {n : ℕ} {g : Fin n → ℝ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeightedHomProductionFun g q f) (c : ℝ) :
    IsRegularDefiningFunction (isoquant f c) (posOrthant n) (fun x ↦ f x - c) := by
  obtain ⟨hn, _, _, hcd, _, hpart, _⟩ := hf
  rw [isRegularDefiningFunction_iff]
  refine ⟨isOpen_posOrthant n, hcd.sub contDiffOn_const, ?_, ?_⟩
  · ext x; simp [isoquant, sub_eq_zero]
  · intro x hx hgrad0
    let i₀ : Fin n := ⟨0, by omega⟩
    have hdiff : DifferentiableAt ℝ f x :=
      (hcd.contDiffAt ((isOpen_posOrthant n).mem_nhds hx.2)).differentiableAt (by norm_num)
    have hp := hpart x hx.2 i₀
    have hsub_grad : gradient (fun z ↦ f z - c) x = gradient f x := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, inner_gradient_left]
      have hd : fderiv ℝ (fun z ↦ f z - c) x = fderiv ℝ f x :=
        (hdiff.hasFDerivAt.sub_const c).fderiv
      rw [hd]
    rw [hsub_grad] at hgrad0
    rw [coordPartial_eq_gradient_apply, hgrad0] at hp
    simp at hp

/-- Every isoquant `isoquant f c` is an embedded `C^2` hypersurface in `ℝ^n`. -/
theorem isEmbeddedC2Hypersurface_isoquant {n : ℕ} {g : Fin n → ℝ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeightedHomProductionFun g q f) (c : ℝ) :
    IsEmbeddedC2Hypersurface (isoquant f c) :=
  isEmbeddedC2Hypersurface_of_global_regularDefiningFunction hf.1
    (isoquant_subset_posOrthant f c) (isRegularDefiningFunction_isoquant hf c)

/-- Along any isoquant, the outward unit normal `‖gradient f x‖⁻¹ • gradient f x` has strictly
positive coordinates. -/
theorem unitNormal_isoquant_pos {n : ℕ} {g : Fin n → ℝ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeightedHomProductionFun g q f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n) (i : Fin n) :
    0 < (‖gradient f x‖⁻¹ • gradient f x) i := by
  obtain ⟨_, _, _, _, _, hpart, _⟩ := hf
  have hpi : 0 < gradient f x i := by
    rw [← coordPartial_eq_gradient_apply]
    exact hpart x hx i
  have hnorm : 0 < ‖gradient f x‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0, PiLp.zero_apply] at hpi
    exact lt_irrefl 0 hpi
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 hnorm) hpi

end ProductionDefinitions

/-! ### 2. Gauge representation and finite-output-level isoquant rigidity -/

section GaugeAndRigidity

/-- Existence and uniqueness of the positive gauge root `r > 0` of
`∑ i, A i * x i * r ^ (-g i) = 1` whenever `1 ≤ n`, `IsPosWeights g`, `∀ i, 0 < A i`, and
`x ∈ posOrthant n`. -/
theorem existsUnique_prodGauge_root {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) :
    ∃! r : ℝ, 0 < r ∧ (∑ i : Fin n, A i * x i * r ^ (-g i)) = 1 := by
  let φ : ℝ → ℝ := fun r ↦ ∑ i : Fin n, A i * x i * r ^ (-g i)
  have hcoeff_pos : ∀ i : Fin n, 0 < A i * x i := fun i ↦ mul_pos (hA i) (hx i)
  have hanti : StrictAntiOn φ (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2
      ⟨⟨0, by omega⟩⟩) fun i _ ↦ ?_
    refine mul_lt_mul_of_pos_left ?_ (hcoeff_pos i)
    exact Real.rpow_lt_rpow_of_neg hr₁ hlt (neg_lt_zero.2 (isPosWeights_iff.1 hg i))
  have hcont : ContinuousOn φ (Set.Ioi 0) := by
    have hsum_cont : ∀ s : Finset (Fin n),
        ContinuousOn (fun r : ℝ ↦ ∑ i ∈ s, A i * x i * r ^ (-g i)) (Set.Ioi 0) := by
      intro s
      refine Finset.induction_on s continuousOn_const fun i s' hns ih ↦ ?_
      simp_rw [Finset.sum_insert hns]
      exact (continuousOn_const.mul
        (continuousOn_id.rpow_const fun r hr ↦ Or.inl (ne_of_gt hr))).add ih
    exact hsum_cont Finset.univ
  let i₀ : Fin n := ⟨0, by omega⟩
  have hgi₀ : 0 < g i₀ := isPosWeights_iff.1 hg i₀
  have hci₀ : 0 < A i₀ * x i₀ := hcoeff_pos i₀
  let r_lo : ℝ := min (1 / 2) ((A i₀ * x i₀ / 2) ^ (1 / g i₀))
  have hr_lo_pos : 0 < r_lo := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hφ_lo : 1 < φ r_lo := by
    have hle_sum : A i₀ * x i₀ * r_lo ^ (-g i₀) ≤ φ r_lo :=
      Finset.single_le_sum (f := fun i : Fin n ↦ A i * x i * r_lo ^ (-g i))
        (fun i _ ↦ mul_nonneg (hcoeff_pos i).le (Real.rpow_nonneg hr_lo_pos.le _))
        (Finset.mem_univ i₀)
    have hr_le : r_lo ≤ (A i₀ * x i₀ / 2) ^ (1 / g i₀) := min_le_right _ _
    have hpow_ge : (2 : ℝ) / (A i₀ * x i₀) ≤ r_lo ^ (-g i₀) := by
      have h1 : r_lo ^ g i₀ ≤ A i₀ * x i₀ / 2 := by
        calc
          r_lo ^ g i₀ ≤ ((A i₀ * x i₀ / 2) ^ (1 / g i₀)) ^ g i₀ :=
            Real.rpow_le_rpow hr_lo_pos.le hr_le hgi₀.le
          _ = A i₀ * x i₀ / 2 := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgi₀.ne', Real.rpow_one]
      rw [Real.rpow_neg hr_lo_pos.le, ← one_div,
        show (2 : ℝ) / (A i₀ * x i₀) = 1 / (A i₀ * x i₀ / 2) by ring]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hr_lo_pos _) h1
    have hterm : 2 ≤ A i₀ * x i₀ * r_lo ^ (-g i₀) := by
      calc
        (2 : ℝ) = (A i₀ * x i₀) * (2 / (A i₀ * x i₀)) := (mul_div_cancel₀ 2 hci₀.ne').symm
        _ ≤ A i₀ * x i₀ * r_lo ^ (-g i₀) := mul_le_mul_of_nonneg_left hpow_ge hci₀.le
    linarith
  let S_tot : ℝ := ∑ i : Fin n, A i * x i
  have hS_pos : 0 < S_tot :=
    Finset.sum_pos (fun i _ ↦ hcoeff_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  let g_min : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ g
  have hg_min_pos : 0 < g_min :=
    (Finset.lt_inf'_iff _).2 fun i _ ↦ isPosWeights_iff.1 hg i
  let r_hi : ℝ := max 2 ((2 * S_tot) ^ (1 / g_min))
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_hi_ge1 : 1 ≤ r_hi := le_trans (by norm_num) (le_max_left _ _)
  have hφ_hi : φ r_hi < 1 := by
    have hpow_le : ∀ i : Fin n, r_hi ^ (-g i) ≤ 1 / (2 * S_tot) := by
      intro i
      have hgi_ge : g_min ≤ g i := Finset.inf'_le g (Finset.mem_univ i)
      have h1 : r_hi ^ (-g i) ≤ r_hi ^ (-g_min) :=
        Real.rpow_le_rpow_of_exponent_le hr_hi_ge1 (neg_le_neg hgi_ge)
      have h2 : (2 * S_tot) ^ (1 / g_min) ≤ r_hi := le_max_right _ _
      have h3 : 2 * S_tot ≤ r_hi ^ g_min := by
        calc
          2 * S_tot = ((2 * S_tot) ^ (1 / g_min)) ^ g_min := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hg_min_pos.ne', Real.rpow_one]
          _ ≤ r_hi ^ g_min := Real.rpow_le_rpow (by positivity) h2 hg_min_pos.le
      refine h1.trans ?_
      rw [Real.rpow_neg hr_hi_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h3
    calc
      φ r_hi ≤ ∑ i : Fin n, A i * x i * (1 / (2 * S_tot)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpow_le i) (hcoeff_pos i).le
      _ = S_tot * (1 / (2 * S_tot)) := by rw [← Finset.sum_mul]
      _ = 1 / 2 := by field_simp [hS_pos.ne']
      _ < 1 := by norm_num
  have hlo_lt_hi : r_lo < r_hi :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hlo_lt_hi.le
    (hcont.mono ((Set.Icc_subset_Ioi_iff hlo_lt_hi.le).2 hr_lo_pos)) ⟨hφ_hi.le, hφ_lo.le⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hr_mem.1
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · exact absurd (hr'_eq.trans hr_eq.symm) (hanti hr'_pos hr_pos hlt).ne'
  · rfl
  · exact absurd (hr'_eq.trans hr_eq.symm) (hanti hr_pos hr'_pos hgt).ne

/-- Canonical positive gauge function `ρ(x) > 0` defined implicitly by
`∑ i, A i * x i * ρ(x) ^ (-g i) = 1` on `posOrthant n` (`0` outside). -/
def prodGauge {n : ℕ} (A g : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if h : 1 ≤ n ∧ (∀ i, 0 < A i) ∧ IsPosWeights g ∧ x ∈ posOrthant n then
    (existsUnique_prodGauge_root h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

theorem prodGauge_pos {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ} (hA : ∀ i, 0 < A i)
    (hg : IsPosWeights g) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n) :
    0 < prodGauge A g x := by
  have h : 1 ≤ n ∧ (∀ i, 0 < A i) ∧ IsPosWeights g ∧ x ∈ posOrthant n := ⟨hn, hA, hg, hx⟩
  unfold prodGauge
  split_ifs
  exact (existsUnique_prodGauge_root hn hA hg hx).choose_spec.1.1

theorem prodGauge_spec {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ} (hA : ∀ i, 0 < A i)
    (hg : IsPosWeights g) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n) :
    (∑ i : Fin n, A i * x i * (prodGauge A g x) ^ (-g i)) = 1 := by
  have h : 1 ≤ n ∧ (∀ i, 0 < A i) ∧ IsPosWeights g ∧ x ∈ posOrthant n := ⟨hn, hA, hg, hx⟩
  unfold prodGauge
  split_ifs
  exact (existsUnique_prodGauge_root hn hA hg hx).choose_spec.1.2

theorem prodGauge_unique {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ} (hA : ∀ i, 0 < A i)
    (hg : IsPosWeights g) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n)
    {r : ℝ} (hr : 0 < r) (heq : (∑ i : Fin n, A i * x i * r ^ (-g i)) = 1) :
    r = prodGauge A g x := by
  have h : 1 ≤ n ∧ (∀ i, 0 < A i) ∧ IsPosWeights g ∧ x ∈ posOrthant n := ⟨hn, hA, hg, hx⟩
  unfold prodGauge
  split_ifs
  exact (existsUnique_prodGauge_root hn hA hg hx).choose_spec.2 r ⟨hr, heq⟩

/-- Weighted homogeneity of `prodGauge A g`: `ρ(D_t x) = t * ρ(x)` for `t > 0`. -/
theorem prodGauge_diagDilation {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ} (hA : ∀ i, 0 < A i)
    (hg : IsPosWeights g) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n)
    {t : ℝ} (ht : 0 < t) :
    prodGauge A g (diagDilation g t x) = t * prodGauge A g x := by
  have hρ := prodGauge_pos hn hA hg hx
  symm
  refine prodGauge_unique hn hA hg (diagDilation_mem_posOrthant g ht hx) (mul_pos ht hρ) ?_
  rw [← prodGauge_spec hn hA hg hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagDilation_apply, Real.mul_rpow ht.le hρ.le, Real.rpow_neg ht.le, ← Real.rpow_neg ht.le]
  calc
    A i * (t ^ g i * x i) * (t ^ (-g i) * prodGauge A g x ^ (-g i)) =
        A i * x i * (t ^ g i * t ^ (-g i)) * prodGauge A g x ^ (-g i) := by ring
    _ = A i * x i * 1 * prodGauge A g x ^ (-g i) := by
        rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    _ = A i * x i * prodGauge A g x ^ (-g i) := by ring

private theorem isConnected_isoquant {n : ℕ} {g : Fin n → ℝ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeightedHomProductionFun g q f)
    {c : ℝ} (hc : 0 < c) :
    IsConnected (isoquant f c) := by
  obtain ⟨hn, hg_pos, hq, hcd, hpos, _, hhom⟩ := hf
  let i₀ : Fin n := ⟨0, by omega⟩
  let S_slice : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ posOrthant n | z i₀ = 1}
  have hS_ne : S_slice.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp⟩⟩
  have hS_conv : Convex ℝ S_slice := by
    intro u hu v hv a b ha hb hab
    refine ⟨convex_posOrthant n hu.1 hv.1 ha hb hab, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu.2, hv.2, mul_one]
    exact hab
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ diagDilation g ((c / f z) ^ (1 / q)) z
  have hΦ_eq : Φ = fun z ↦ WithLp.toLp 2 fun i : Fin n ↦ ((c / f z) ^ (1 / q)) ^ g i * z i := by
    ext z i; simp [Φ, diagDilation_apply]
  have hΦ_cont : ContinuousOn Φ S_slice := by
    rw [hΦ_eq]
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.2 fun i ↦ ?_)
      (mapsTo_univ _ _)
    have hf_cont : ContinuousOn f S_slice := hcd.continuousOn.mono fun _ hz ↦ hz.1
    have hdiv_cont : ContinuousOn (fun z ↦ c / f z) S_slice :=
      continuousOn_const.div hf_cont fun z hz ↦ (hpos z hz.1).ne'
    have hpow1 : ContinuousOn (fun z ↦ (c / f z) ^ (1 / q)) S_slice :=
      hdiv_cont.rpow_const fun z hz ↦ Or.inl (div_pos hc (hpos z hz.1)).ne'
    have hpow2 : ContinuousOn (fun z ↦ ((c / f z) ^ (1 / q)) ^ g i) S_slice :=
      hpow1.rpow_const fun z hz ↦ Or.inl (Real.rpow_pos_of_pos (div_pos hc (hpos z hz.1)) _).ne'
    exact hpow2.mul (contDiff_coord (n := n) (r := 1) i).continuous.continuousOn
  have himg : Φ '' S_slice = isoquant f c := by
    ext x
    simp only [mem_image, S_slice, mem_ofPred_eq, mem_isoquant_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hzpos, _⟩, rfl⟩
      have ht : 0 < (c / f z) ^ (1 / q) :=
        Real.rpow_pos_of_pos (div_pos hc (hpos z hzpos)) _
      refine ⟨diagDilation_mem_posOrthant g ht hzpos, ?_⟩
      rw [hhom z hzpos _ ht, ← Real.rpow_mul (div_nonneg hc.le (hpos z hzpos).le),
        one_div_mul_cancel hq.ne', Real.rpow_one, div_mul_cancel₀ _ (hpos z hzpos).ne']
    · rintro ⟨hxpos, hfx⟩
      let s : ℝ := (x i₀) ^ (-1 / g i₀)
      have hs : 0 < s := Real.rpow_pos_of_pos (hxpos i₀) _
      let z := diagDilation g s x
      have hzpos : z ∈ posOrthant n := diagDilation_mem_posOrthant g hs hxpos
      have hzi₀ : z i₀ = 1 := by
        simp only [z, diagDilation_apply, s]
        rw [← Real.rpow_mul (hxpos i₀).le,
          div_mul_cancel₀ (-1 : ℝ) (isPosWeights_iff.1 hg_pos i₀).ne',
          Real.rpow_neg_one, inv_mul_cancel₀ (hxpos i₀).ne']
      have hfz : f z = s ^ q * c := by rw [hhom x hxpos s hs, hfx]
      have ht_eq : (c / f z) ^ (1 / q) = s⁻¹ := by
        rw [hfz, div_mul_cancel_right₀ hc.ne', ← Real.rpow_neg_one,
          ← Real.rpow_mul (Real.rpow_nonneg hs.le q) (-1) (1 / q),
          ← Real.rpow_mul hs.le q (-1 * (1 / q))]
        have hexp : q * (-1 * (1 / q)) = -1 := by field_simp [hq.ne']
        rw [hexp, Real.rpow_neg_one]
      refine ⟨z, ⟨hzpos, hzi₀⟩, ?_⟩
      simp only [Φ, ht_eq, z, diagDilation_inv_apply g hs]
  rw [← himg]
  exact (hS_conv.isConnected hS_ne).image Φ hΦ_cont

/-- **Finite-output-level isoquant rigidity**: under pair-sum nonresonance (`3 ≤ n`), if `f` is a
weighted-homogeneous production function with degree `q > 0` whose isoquants `isoquant f c` are
Euclidean minimal for at least `n.choose 2` distinct positive output levels `c ∈ C`, then every
isoquant is the full positive-orthant intersection of an affine hyperplane, and for any reference
level `c₀ > 0` there exist positive constants `A : Fin n → ℝ` such that
`isoquant f c = {x ∈ posOrthant n | ∑ i, A i * (c / c₀) ^ (-g i / q) * x i = 1}` for every
`c > 0` and `f x = c₀ * prodGauge A g x ^ q` for every `x ∈ posOrthant n`. -/
theorem cor_production {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ} (hg_nr : IsPairSumNonresonant g)
    {q : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeightedHomProductionFun g q f)
    {C : Finset ℝ} (hC_card : n.choose 2 ≤ C.card) (hC_pos : ∀ c ∈ C, 0 < c)
    (hC_min : ∀ c ∈ C, IsEuclideanMinimal (isoquant f c)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ A : Fin n → ℝ, (∀ i : Fin n, 0 < A i) ∧
      (∀ c : ℝ, 0 < c →
        isoquant f c =
          {x ∈ posOrthant n | ∑ i : Fin n, A i * (c / c₀) ^ (-g i / q) * x i = 1}) ∧
      (∀ x ∈ posOrthant n, f x = c₀ * prodGauge A g x ^ q) := by
  have ⟨_, hg_pos, hq, hcd, hpos, hpart, hhom⟩ := hf
  have hC_ne : C.Nonempty := Finset.card_pos.1 (by
    have hch : 1 ≤ n.choose 2 := by
      have h2 : Nat.choose 3 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
      norm_num at h2
      omega
    omega)
  obtain ⟨c₁, hc₁C⟩ := hC_ne
  have hc₁ : 0 < c₁ := hC_pos c₁ hc₁C
  let tOf : ℝ → ℝ := fun c ↦ (c / c₁) ^ (1 / q)
  have htOf_inj : Set.InjOn tOf ↑C := by
    intro a ha b hb hab
    have ha0 : 0 < a := hC_pos a ha
    have hb0 : 0 < b := hC_pos b hb
    have hpow := congrArg (fun u : ℝ ↦ u ^ q) hab
    dsimp [tOf] at hpow
    rw [← Real.rpow_mul (div_nonneg ha0.le hc₁.le), ← Real.rpow_mul (div_nonneg hb0.le hc₁.le),
      one_div_mul_cancel hq.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact (div_left_inj₀ hc₁.ne').1 hpow
  let T : Finset ℝ := C.image tOf
  have hT_card : n.choose 2 ≤ T.card := by
    rw [Finset.card_image_of_injOn htOf_inj]; exact hC_card
  have hT_pos : ∀ t ∈ T, 0 < t := by
    intro t ht
    rcases Finset.mem_image.1 ht with ⟨c, hcC, rfl⟩
    exact Real.rpow_pos_of_pos (div_pos (hC_pos c hcC) hc₁) _
  have hT_min : ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' isoquant f c₁) := by
    intro t ht
    rcases Finset.mem_image.1 ht with ⟨c, hcC, rfl⟩
    have ht_pos : 0 < tOf c := Real.rpow_pos_of_pos (div_pos (hC_pos c hcC) hc₁) _
    rw [lem_isoquanttransport_image hf c₁ ht_pos]
    have htc : (tOf c) ^ q * c₁ = c := by
      dsimp [tOf]
      rw [← Real.rpow_mul (div_nonneg (hC_pos c hcC).le hc₁.le), one_div_mul_cancel hq.ne',
        Real.rpow_one, div_mul_cancel₀ _ hc₁.ne']
    rw [htc]
    exact hC_min c hcC
  have haff_c₁ : IsConnectedOpenInAffineHyperplane (isoquant f c₁) :=
    ((thm_main hn hg_pos hg_nr (isConnected_isoquant hf hc₁)
      (isEmbeddedC2Hypersurface_isoquant hf c₁)).out 2 3).1
      (⟨T, hT_card, hT_pos, hT_min⟩ :
        ∃ T : Finset ℝ, n.choose 2 ≤ T.card ∧ (∀ t ∈ T, 0 < t) ∧
          ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' isoquant f c₁))
  obtain ⟨_, a, b, U, ha, hU, hMc₁_eq⟩ := isConnectedOpenInAffineHyperplane_iff.1 haff_c₁
  obtain ⟨x₁, hx₁M⟩ := lem_isoquanttransport_nonempty hf hc₁
  have hx₁U : x₁ ∈ U := (hMc₁_eq ▸ hx₁M).2
  have hx₁P : ⟪a, x₁⟫ = b := (hMc₁_eq ▸ hx₁M).1
  have hReg_f := isRegularDefiningFunction_isoquant hf c₁
  have horth_a : a ∈ (hypersurfaceTangentSpace (isoquant f c₁) x₁)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU x₁ hx₁U
    have horth_f : ∀ w ∈ hypersurfaceTangentSpace (isoquant f c₁) x₁,
        ⟪gradient f x₁, w⟫ = 0 := by
      intro w hw
      have hw' : w ∈ (ℝ ∙ gradient (fun z ↦ f z - c₁) x₁)ᗮ := by
        rw [← hypersurfaceTangentSpace_eq_orthogonal_gradient hReg_f ⟨hx₁M, hx₁M.1⟩]
        exact hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm] at hw'
      have hsub_grad : gradient (fun z ↦ f z - c₁) x₁ = gradient f x₁ := by
        refine ext_inner_right ℝ fun z ↦ ?_
        rw [inner_gradient_left, inner_gradient_left]
        have hdiff := (hcd.contDiffAt ((isOpen_posOrthant n).mem_nhds hx₁M.1)).differentiableAt
          (by norm_num)
        rw [(hdiff.hasFDerivAt.sub_const c₁).fderiv]
      rwa [hsub_grad] at hw'
    -- Every `v ∈ hypersurfaceTangentSpace (isoquant f c₁) x₁` lies in `(ℝ ∙ a)ᗮ` because
    -- `isoquant f c₁` agrees with `affineHyperplane a b` on `U`
    have ha_span : a ∈ ℝ ∙ gradient (fun z ↦ f z - c₁) x₁ := by
      rw [← orthogonal_hypersurfaceTangentSpace_eq_span_gradient hReg_f ⟨hx₁M, hx₁M.1⟩,
        Submodule.mem_orthogonal]
      intro w hw
      -- Use local `C^2` parameterization `φ` around `x₁`
      obtain ⟨φ, u₀, hparam⟩ :=
        (isEmbeddedC2Hypersurface_isoquant hf c₁).exists_isLocalC2ParamAt hx₁M
      obtain ⟨_, W, O, _, hW, hu₀W, _, _, hφW, _, hφu₀, _, hSO, _⟩ := isLocalC2ParamAt_iff.1 hparam
      rw [← hparam.range_fderiv_eq_hypersurfaceTangentSpace] at hw
      obtain ⟨ξ, rfl⟩ := hw
      have hφ_diff : DifferentiableAt ℝ φ u₀ :=
        (hφW.contDiffAt (hW.mem_nhds hu₀W)).differentiableAt (by norm_num)
      have hφ_cont : ContinuousAt φ u₀ := hφ_diff.continuousAt
      have hev : (fun u ↦ ⟪a, φ u⟫) =ᶠ[𝓝 u₀] fun _ ↦ b := by
        have hnhds : W ∩ φ ⁻¹' U ∈ 𝓝 u₀ :=
          Filter.inter_mem (hW.mem_nhds hu₀W)
            (hφ_cont.preimage_mem_nhds (hU.mem_nhds (hφu₀.symm ▸ hx₁U)))
        filter_upwards [hnhds] with u ⟨huW, huU⟩
        have hφu_mem : φ u ∈ isoquant f c₁ ∩ O := hSO ▸ mem_image_of_mem φ huW
        have hmem1 : φ u ∈ isoquant f c₁ := hφu_mem.1
        rw [hMc₁_eq] at hmem1
        exact hmem1.1
      have hfd0 : fderiv ℝ (fun u ↦ ⟪a, φ u⟫) u₀ = 0 := by
        rw [hev.fderiv_eq]; simp
      have hcomp := fderiv_comp u₀ (innerSL ℝ a).differentiableAt hφ_diff
      rw [(innerSL ℝ a).fderiv] at hcomp
      have happly := DFunLike.congr_fun (hcomp.symm.trans hfd0) ξ
      rw [real_inner_comm]
      simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using happly
    obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.1 ha_span
    have hv_orth := horth_f v hv
    have hsub_grad : gradient (fun z ↦ f z - c₁) x₁ = gradient f x₁ := by
      refine ext_inner_right ℝ fun z ↦ ?_
      rw [inner_gradient_left, inner_gradient_left]
      have hdiff := (hcd.contDiffAt ((isOpen_posOrthant n).mem_nhds hx₁M.1)).differentiableAt
        (by norm_num)
      rw [(hdiff.hasFDerivAt.sub_const c₁).fderiv]
    rw [← hκ, hsub_grad, inner_smul_right]
    rw [real_inner_comm] at hv_orth
    rw [hv_orth, mul_zero]
  -- Extract positive normal `B` with `isoquant f c₁ = {x ∈ posOrthant n | ∑ i, B i * x i = 1}`
  have ha_span_grad : a ∈ ℝ ∙ gradient (fun z ↦ f z - c₁) x₁ := by
    rwa [← orthogonal_hypersurfaceTangentSpace_eq_span_gradient hReg_f ⟨hx₁M, hx₁M.1⟩]
  obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.1 ha_span_grad
  have hsub_grad : gradient (fun z ↦ f z - c₁) x₁ = gradient f x₁ := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_gradient_left, inner_gradient_left]
    have hdiff := (hcd.contDiffAt ((isOpen_posOrthant n).mem_nhds hx₁M.1)).differentiableAt
      (by norm_num)
    rw [(hdiff.hasFDerivAt.sub_const c₁).fderiv]
  rw [hsub_grad] at hκ
  have hκ_ne : κ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hκ; exact ha hκ.symm
  have hinner_grad_pos : 0 < ⟪gradient f x₁, x₁⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [← coordPartial_eq_gradient_apply]
    have hp₁i : 0 < coordPartial f i x₁ := hpart x₁ hx₁M.1 i
    have hx₁i : 0 < x₁ i := hx₁M.1 i
    exact mul_pos hx₁i hp₁i
  have hb_eq : b = κ * ⟪gradient f x₁, x₁⟫ := by
    rw [← hx₁P, ← hκ, inner_smul_left, starRingEnd_apply, star_trivial]
  have hb_ne : b ≠ 0 := by rw [hb_eq]; exact mul_ne_zero hκ_ne hinner_grad_pos.ne'
  let B : Fin n → ℝ := fun i ↦ a i / b
  have hB_pos : ∀ i : Fin n, 0 < B i := by
    intro i
    have hai : a i = κ * gradient f x₁ i := by
      have := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp) hκ.symm) i
      simpa using this
    dsimp [B]
    rw [hai, hb_eq, mul_div_mul_left _ _ hκ_ne, ← coordPartial_eq_gradient_apply]
    exact div_pos (hpart x₁ hx₁M.1 i) hinner_grad_pos
  have hP_eq_B :
      affineHyperplane a b = {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, B i * x i = 1} := by
    ext x
    rw [mem_affineHyperplane_iff, real_inner_comm]
    simp only [mem_ofPred_eq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, B]
    have hsum : (∑ i : Fin n, a i / b * x i) = (∑ i : Fin n, a i * x i) / b := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, div_eq_one_iff_eq hb_ne]
  let H_plus : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ posOrthant n | ∑ i : Fin n, B i * x i = 1}
  have hH_conv : Convex ℝ H_plus := by
    intro u hu v hv α β hα hβ hαβ
    refine ⟨convex_posOrthant n hu.1 hv.1 hα hβ hαβ, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      ∑ i : Fin n, B i * (α * u i + β * v i) =
          α * (∑ i : Fin n, B i * u i) + β * (∑ i : Fin n, B i * v i) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = α * 1 + β * 1 := by rw [hu.2, hv.2]
      _ = 1 := by linarith
  have hMc₁_full : isoquant f c₁ = H_plus := by
    have hsub_H : isoquant f c₁ ⊆ H_plus := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      have hxP : x ∈ affineHyperplane a b := by
        rw [mem_affineHyperplane_iff]
        exact (hMc₁_eq ▸ hx).1
      rwa [hP_eq_B] at hxP
    let S_sub : Set H_plus := Subtype.val ⁻¹' isoquant f c₁
    have hS_ne : S_sub.Nonempty := ⟨⟨x₁, hsub_H hx₁M⟩, hx₁M⟩
    have hS_open : IsOpen S_sub := by
      rw [isOpen_induced_iff]
      refine ⟨U, hU, ?_⟩
      ext ⟨x, hxH⟩
      simp only [S_sub, mem_preimage]
      constructor
      · intro hxU
        rw [hMc₁_eq]
        refine ⟨?_, hxU⟩
        have hxP : x ∈ affineHyperplane a b := by
          rw [hP_eq_B]
          exact hxH.2
        rwa [mem_affineHyperplane_iff] at hxP
      · intro hxM
        rw [hMc₁_eq] at hxM
        exact hxM.2
    have hS_closed : IsClosed S_sub := by
      have hcont_sub : Continuous (fun x : H_plus ↦ f x.1) :=
        hcd.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2.1
      have hS_eq_pre : S_sub = (fun x : H_plus ↦ f x.1) ⁻¹' ({c₁} : Set ℝ) := by
        ext ⟨x, hxH⟩
        simp [S_sub, isoquant, hxH.1]
      rw [hS_eq_pre]
      exact isClosed_singleton.preimage hcont_sub
    have hpre : PreconnectedSpace H_plus :=
      (isConnected_iff_connectedSpace.1 (hH_conv.isConnected ⟨x₁, hsub_H hx₁M⟩)).toPreconnectedSpace
    have huniv : S_sub = Set.univ := (IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne)
    ext x
    refine ⟨fun hx ↦ hsub_H hx, fun hxH ↦ ?_⟩
    have hmem : (⟨x, hxH⟩ : H_plus) ∈ S_sub := huniv ▸ Set.mem_univ _
    exact hmem
  -- Transport from `c₁` to `c₀` and from `c₀` to any `c > 0`
  have htransport_affine : ∀ (c_from c_to : ℝ) (D : Fin n → ℝ),
      0 < c_from → 0 < c_to →
      isoquant f c_from = {x ∈ posOrthant n | ∑ i : Fin n, D i * x i = 1} →
      isoquant f c_to =
        {x ∈ posOrthant n | ∑ i : Fin n, D i * (c_to / c_from) ^ (-g i / q) * x i = 1} := by
    intro c_from c_to D hc_from hc_to hM_from
    let t : ℝ := (c_to / c_from) ^ (1 / q)
    have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hc_to hc_from) _
    have htc : t ^ q * c_from = c_to := by
      dsimp [t]
      rw [← Real.rpow_mul (div_nonneg hc_to.le hc_from.le), one_div_mul_cancel hq.ne',
        Real.rpow_one, div_mul_cancel₀ _ hc_from.ne']
    rw [← htc, ← lem_isoquanttransport_image hf c_from ht, htc, hM_from]
    ext y
    rw [mem_diagDilation_image g ht]
    simp only [mem_ofPred_eq, diagDilation_apply]
    refine and_congr ?_ ?_
    · refine ⟨fun h ↦ by
          simpa [diagDilation_apply_inv g ht] using diagDilation_mem_posOrthant g ht h,
        fun h ↦ diagDilation_mem_posOrthant g (inv_pos.2 ht) h⟩
    · refine Eq.congr ?_ rfl
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have ht_pow : (t⁻¹) ^ g i = (c_to / c_from) ^ (-g i / q) := by
        dsimp [t]
        rw [Real.inv_rpow (Real.rpow_nonneg (div_nonneg hc_to.le hc_from.le) _),
          ← Real.rpow_neg (Real.rpow_nonneg (div_nonneg hc_to.le hc_from.le) _),
          ← Real.rpow_mul (div_nonneg hc_to.le hc_from.le)]
        congr 1; ring
      rw [ht_pow]
      ring
  let A : Fin n → ℝ := fun i ↦ B i * (c₀ / c₁) ^ (-g i / q)
  have hA_pos : ∀ i : Fin n, 0 < A i := fun i ↦
    mul_pos (hB_pos i) (Real.rpow_pos_of_pos (div_pos hc₀ hc₁) _)
  have hMc₀ : isoquant f c₀ = {x ∈ posOrthant n | ∑ i : Fin n, A i * x i = 1} :=
    htransport_affine c₁ c₀ B hc₁ hc₀ hMc₁_full
  refine ⟨A, hA_pos, fun c hc ↦ htransport_affine c₀ c A hc₀ hc hMc₀, fun x hx ↦ ?_⟩
  let r : ℝ := prodGauge A g x
  have hr_pos : 0 < r := prodGauge_pos hf.1 hA_pos hg_pos hx
  have hr_spec : (∑ i : Fin n, A i * x i * r ^ (-g i)) = 1 :=
    prodGauge_spec hf.1 hA_pos hg_pos hx
  let y : EuclideanSpace ℝ (Fin n) := diagDilation g r⁻¹ x
  have hy_pos : y ∈ posOrthant n := diagDilation_mem_posOrthant g (inv_pos.2 hr_pos) hx
  have hy_sum : (∑ i : Fin n, A i * y i) = 1 := by
    rw [← hr_spec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [y, diagDilation_apply, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
    ring
  have hy_Mc₀ : y ∈ isoquant f c₀ := by
    rw [hMc₀]
    exact ⟨hy_pos, hy_sum⟩
  have hfy : f y = c₀ := hy_Mc₀.2
  have hx_eq : x = diagDilation g r y := by
    simp only [y, diagDilation_apply_inv g hr_pos]
  have hrhs : prodGauge A g x = r := rfl
  rw [hrhs, hx_eq, hhom y hy_pos r hr_pos, hfy, mul_comm]

end GaugeAndRigidity

/-! ### 3. Three-input realization, MRTS, and quasi-concavity -/

section ThreeInputAndMRTS

/-- Smoothness (`ContDiffOn ℝ 2`) of `prodGauge A g` on `posOrthant n` (`1 ≤ n`, `0 < A i`,
`IsPosWeights g`), proved via the inverse function theorem on `posOrthant n × (0, ∞)`. -/
theorem contDiffOn_prodGauge {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) :
    ContDiffOn ℝ 2 (prodGauge A g) (posOrthant n) := by
  intro x₀ hx₀
  let E := EuclideanSpace ℝ (Fin n) × ℝ
  let U₀ : Set E := posOrthant n ×ˢ Set.Ioi (0 : ℝ)
  have hU₀ : IsOpen U₀ := (isOpen_posOrthant n).prod isOpen_Ioi
  let Φ : E → E := fun p ↦ (p.1, (∑ i : Fin n, A i * p.1 i * p.2 ^ (-g i)) - 1)
  have hΦ_cd : ContDiffOn ℝ 2 Φ U₀ := by
    refine contDiffOn_fst.prodMk ((ContDiffOn.sum fun i _ ↦ ?_).sub contDiffOn_const)
    have hxi : ContDiffOn ℝ 2 (fun p : E ↦ p.1 i) U₀ :=
      ((contDiff_coord (n := n) (r := 2) i).comp contDiff_fst).contDiffOn
    have hpow : ContDiffOn ℝ 2 (fun p : E ↦ p.2 ^ (-g i)) U₀ :=
      fun p hp ↦ ((Real.contDiffAt_rpow_const_of_ne (p := -g i) hp.2.ne').of_le
        le_top).comp_contDiffWithinAt p (contDiffAt_snd (𝕜 := ℝ)).contDiffWithinAt
    exact (contDiffOn_const.mul hxi).mul hpow
  let r₀ : ℝ := prodGauge A g x₀
  have hr₀ : 0 < r₀ := prodGauge_pos hn hA hg hx₀
  let p₀ : E := (x₀, r₀)
  have hp₀U₀ : p₀ ∈ U₀ := ⟨hx₀, hr₀⟩
  let L_coord : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun i ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x₀
  have hL_coord_apply : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)), L_coord i v = v i := by
    intro i v
    dsimp [L_coord]
    rw [fderiv_apply_eq_sum_coordPartial]
    simp [coordPartial_coord]
  let Dx : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, (A i * r₀ ^ (-g i)) • L_coord i
  let Dr : ℝ := -∑ i : Fin n, g i * A i * x₀ i * r₀ ^ (-g i - 1)
  have hDr_neg : Dr < 0 := by
    dsimp [Dr]
    rw [neg_lt_zero]
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact mul_pos (mul_pos (mul_pos (isPosWeights_iff.1 hg i) (hA i)) (hx₀ i))
      (Real.rpow_pos_of_pos hr₀ _)
  have hDr_ne : Dr ≠ 0 := hDr_neg.ne
  have hfd_Φ : HasFDerivAt Φ
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
        (Dx.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
          Dr • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) p₀ := by
    refine (hasFDerivAt_fst).prodMk ?_
    refine HasFDerivAt.sub_const 1 ?_
    have hsum : HasFDerivAt
        (fun p : E ↦ ∑ i : Fin n, A i * p.1 i * p.2 ^ (-g i))
        (∑ i : Fin n, ((A i * r₀ ^ (-g i)) •
            ((L_coord i).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) +
          (-(g i * A i * x₀ i * r₀ ^ (-g i - 1))) •
            ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) p₀ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hx_fd : HasFDerivAt (fun p : E ↦ A i * p.1 i)
          (A i • ((L_coord i).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ))) p₀ :=
        ((differentiableAt_coord i p₀.1).hasFDerivAt.comp p₀ hasFDerivAt_fst).const_mul (A i)
      have hr_pow : HasDerivAt (fun s : ℝ ↦ s ^ (-g i)) (-g i * r₀ ^ (-g i - 1)) p₀.2 :=
        Real.hasDerivAt_rpow_const (p := -g i) (Or.inl hr₀.ne')
      have hr_fd : HasFDerivAt (fun p : E ↦ p.2 ^ (-g i))
          ((-g i * r₀ ^ (-g i - 1)) •
            ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) p₀ := by
        have hcomp := hr_pow.hasFDerivAt.comp p₀
          (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (p := p₀))
        convert hcomp using 1
        · rfl
        · refine ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ ?_
          simp only [smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_snd',
            smul_eq_mul, mul_comm]
      convert hx_fd.mul hr_fd using 1
      refine ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hL_coord_apply,
        smul_eq_mul, p₀]
      ring
    convert hsum using 1
    refine ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ ?_
    simp only [Dx, Dr, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hL_coord_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  let e : E ≃L[ℝ] E :=
    { toFun := fun q ↦ (q.1, Dx q.1 + Dr * q.2)
      invFun := fun q ↦ (q.1, Dr⁻¹ * (q.2 - Dx q.1))
      left_inv := fun ⟨v, s⟩ ↦ by
        ext
        · rfl
        · dsimp; field_simp [hDr_ne]; ring
      right_inv := fun ⟨w, t⟩ ↦ by
        ext
        · rfl
        · dsimp; field_simp [hDr_ne]; ring
      map_add' := fun ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ ↦ by
        dsimp [E]
        ext
        · rfl
        · dsimp; rw [map_add]; ring
      map_smul' := fun c ⟨v, s⟩ ↦ by
        dsimp [E]
        ext
        · rfl
        · dsimp; rw [map_smul, smul_eq_mul]; ring
      continuous_toFun :=
        continuous_fst.prodMk ((Dx.continuous.comp continuous_fst).add
          (continuous_const.mul continuous_snd))
      continuous_invFun :=
        continuous_fst.prodMk (continuous_const.mul
          (continuous_snd.sub (Dx.continuous.comp continuous_fst))) }
  have he : (e : E →L[ℝ] E) = fderiv ℝ Φ p₀ := by
    rw [hfd_Φ.fderiv]
    refine ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ ?_
    refine Prod.ext rfl ?_
    change Dx v + Dr * s = Dx v + Dr * s
    rfl
  obtain ⟨Θ, hΘ, hp₀Θ, hΘU, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_cd hU₀ hp₀U₀ (by norm_num) he
  let V : Set (EuclideanSpace ℝ (Fin n)) := posOrthant n ∩ (fun x ↦ (x, (0 : ℝ))) ⁻¹' Θ.target
  have hV_open : IsOpen V :=
    (isOpen_posOrthant n).inter (Θ.open_target.preimage (continuous_id.prodMk continuous_const))
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀, ?_⟩
    change (x₀, (0 : ℝ)) ∈ Θ.target
    have hΘp₀ : Θ p₀ = (x₀, 0) := by
      rw [hΘ]
      exact Prod.ext rfl (sub_eq_zero.2 (prodGauge_spec hn hA hg hx₀))
    rw [← hΘp₀]
    exact Θ.map_source hp₀Θ
  have hV_sub : V ⊆ posOrthant n := inter_subset_left
  have hcd_V : ContDiffOn ℝ 2 (prodGauge A g) V := by
    have hψ_cd : ContDiffOn ℝ 2 (fun x ↦ (Θ.symm (x, (0 : ℝ))).2) V :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff.contDiffOn.comp
        (hΘ_symm.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ hx.2)
        (mapsTo_univ _ _)
    refine hψ_cd.congr fun x hx ↦ ?_
    have hsrc : Θ.symm (x, (0 : ℝ)) ∈ Θ.source := Θ.map_target hx.2
    have hΦ_eq : Φ (Θ.symm (x, (0 : ℝ))) = (x, 0) := by
      rw [← hΘ]
      exact Θ.right_inv hx.2
    have h1 : (Θ.symm (x, (0 : ℝ))).1 = x := congrArg Prod.fst hΦ_eq
    have hr_pos : 0 < (Θ.symm (x, (0 : ℝ))).2 := (hΘU hsrc).2
    have hsum1 : (∑ i : Fin n, A i * x i * ((Θ.symm (x, (0 : ℝ))).2) ^ (-g i)) = 1 := by
      have h2 := congrArg Prod.snd hΦ_eq
      dsimp [Φ] at h2
      rw [h1, sub_eq_zero] at h2
      exact h2
    exact (prodGauge_unique hn hA hg hx.1 hr_pos hsum1).symm
  exact (hcd_V.contDiffAt (hV_open.mem_nhds hx₀V)).contDiffWithinAt

/-- **Implicit differentiation of `prodGauge`**: on `posOrthant n`,
`∂_{x_i} ρ = (A_i ρ^{1 - g_i}) / (∑_j g_j A_j x_j ρ^{-g_j}) > 0`. -/
theorem coordPartial_prodGauge {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) (i : Fin n) :
    coordPartial (prodGauge A g) i x =
      (A i * (prodGauge A g x) ^ (1 - g i)) /
        (∑ j : Fin n, g j * A j * x j * (prodGauge A g x) ^ (-g j)) := by
  let ρ := prodGauge A g
  have hρ_pos : 0 < ρ x := prodGauge_pos hn hA hg hx
  have hρ_diff : DifferentiableAt ℝ ρ x :=
    ((contDiffOn_prodGauge hn hA hg).contDiffAt
      ((isOpen_posOrthant n).mem_nhds hx)).differentiableAt (by norm_num)
  have hconst : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, A j * z j * (ρ z) ^ (-g j)) =ᶠ[𝓝 x]
      fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem ((isOpen_posOrthant n).mem_nhds hx) fun z hz ↦
      prodGauge_spec hn hA hg hz
  have hpart0 : coordPartial
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, A j * z j * (ρ z) ^ (-g j)) i x = 0 := by
    rw [coordPartial_congr_nhds hconst i, coordPartial_const]
  have hsum_part : ∀ s : Finset (Fin n),
      coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, A j * z j * (ρ z) ^ (-g j)) i x =
        ∑ j ∈ s,
          coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ A j * z j * (ρ z) ^ (-g j)) i x := by
    intro s
    refine Finset.induction_on s (by simp [coordPartial_const]) fun j s' hjs ih ↦ ?_
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ insert j s', A k * z k * (ρ z) ^ (-g k)) =
        fun z ↦ A j * z j * (ρ z) ^ (-g j) + ∑ k ∈ s', A k * z k * (ρ z) ^ (-g k) := by
      ext z; rw [Finset.sum_insert hjs]
    have hd1 :
        DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ A j * z j * (ρ z) ^ (-g j)) x :=
      ((differentiableAt_coord j x).const_mul (A j)).fun_mul
        (hρ_diff.rpow_const (Or.inl hρ_pos.ne'))
    have hd2 : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ s', A k * z k * (ρ z) ^ (-g k)) x :=
      DifferentiableAt.fun_sum fun k _ ↦
        ((differentiableAt_coord k x).const_mul (A k)).fun_mul
          (hρ_diff.rpow_const (Or.inl hρ_pos.ne'))
    rw [heq, @coordPartial_add n _ _ x hd1 hd2 i, ih, Finset.sum_insert hjs]
  rw [hsum_part] at hpart0
  have hterm : ∀ j : Fin n,
      coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ A j * z j * (ρ z) ^ (-g j)) i x =
        (if i = j then A j * (ρ x) ^ (-g j) else 0) -
          g j * A j * x j * (ρ x) ^ (-g j - 1) * coordPartial ρ i x := by
    intro j
    have hrpow_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (ρ z) ^ (-g j))
        ((-g j * (ρ x) ^ (-g j - 1)) • fderiv ℝ ρ x) x :=
      (Real.hasDerivAt_rpow_const (p := -g j) (Or.inl hρ_pos.ne')).comp_hasFDerivAt x
        hρ_diff.hasFDerivAt
    have hrpow_part : coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ (ρ z) ^ (-g j)) i x =
        -g j * (ρ x) ^ (-g j - 1) * coordPartial ρ i x := by
      rw [coordPartial_def, hrpow_fd.fderiv, smul_apply, smul_eq_mul, ← coordPartial_def]
    rw [coordPartial_mul ((differentiableAt_coord j x).const_mul (A j))
      (hρ_diff.rpow_const (Or.inl hρ_pos.ne')) i,
      coordPartial_const_mul, coordPartial_coord, hrpow_part]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.sum_mul] at hpart0
  simp only [Finset.mem_univ, ↓reduceIte] at hpart0
  let D : ℝ := ∑ j : Fin n, g j * A j * x j * (ρ x) ^ (-g j - 1)
  have hD_pos : 0 < D :=
    Finset.sum_pos (fun j _ ↦ mul_pos (mul_pos (mul_pos (isPosWeights_iff.1 hg j) (hA j)) (hx j))
      (Real.rpow_pos_of_pos hρ_pos _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsol : coordPartial ρ i x = (A i * (ρ x) ^ (-g i)) / D := by
    have hmul : D * coordPartial ρ i x = A i * (ρ x) ^ (-g i) := by linarith
    rw [← hmul, mul_div_cancel_left₀ _ hD_pos.ne']
  rw [hsol]
  have hnum : A i * (ρ x) ^ (1 - g i) = (A i * (ρ x) ^ (-g i)) * ρ x := by
    have heq : 1 - g i = -g i + 1 := by ring
    rw [heq, Real.rpow_add hρ_pos, Real.rpow_one]
    ring
  have hden : (∑ j : Fin n, g j * A j * x j * (ρ x) ^ (-g j)) = D * ρ x := by
    dsimp [D]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : -g j = (-g j - 1) + 1 := by ring
    conv_lhs => rw [heq, Real.rpow_add hρ_pos, Real.rpow_one]
    ring
  rw [hnum, hden, mul_div_mul_right _ _ hρ_pos.ne']

theorem coordPartial_prodGauge_pos {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) (i : Fin n) :
    0 < coordPartial (prodGauge A g) i x := by
  rw [coordPartial_prodGauge hn hA hg hx i]
  have hρ := prodGauge_pos hn hA hg hx
  refine div_pos (mul_pos (hA i) (Real.rpow_pos_of_pos hρ _)) ?_
  exact Finset.sum_pos (fun j _ ↦
    mul_pos (mul_pos (mul_pos (isPosWeights_iff.1 hg j) (hA j)) (hx j))
    (Real.rpow_pos_of_pos hρ _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Any gauge-generated function `f(x) = c₀ * prodGauge A g x ^ q` (`1 ≤ n`, `0 < A i`, `0 < g i`,
`0 < c₀`, `0 < q`) is an `IsWeightedHomProductionFun g q`. -/
theorem isWeightedHomProductionFun_of_prodGauge {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) {c₀ q : ℝ} (hc₀ : 0 < c₀) (hq : 0 < q) :
    IsWeightedHomProductionFun g q (fun x ↦ c₀ * prodGauge A g x ^ q) := by
  let ρ := prodGauge A g
  have hρ_cd : ContDiffOn ℝ 2 ρ (posOrthant n) := contDiffOn_prodGauge hn hA hg
  refine ⟨hn, hg, hq, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_const.mul fun x hx ↦
      ((Real.contDiffAt_rpow_const_of_ne (p := q) (prodGauge_pos hn hA hg hx).ne').of_le
        le_top).comp_contDiffWithinAt x (hρ_cd x hx)
  · intro x hx
    exact mul_pos hc₀ (Real.rpow_pos_of_pos (prodGauge_pos hn hA hg hx) _)
  · intro x hx i
    have hρ_pos : 0 < ρ x := prodGauge_pos hn hA hg hx
    have hρ_diff : DifferentiableAt ℝ ρ x :=
      (hρ_cd.contDiffAt ((isOpen_posOrthant n).mem_nhds hx)).differentiableAt (by norm_num)
    have hfd : HasFDerivAt (fun z ↦ c₀ * (ρ z) ^ q)
        ((c₀ * q * (ρ x) ^ (q - 1)) • fderiv ℝ ρ x) x := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hρ_pos.ne')).comp_hasFDerivAt x
        hρ_diff.hasFDerivAt).const_mul c₀
      convert h1 using 1
      · rfl
      · rw [mul_assoc, mul_smul]
    rw [coordPartial_def, hfd.fderiv, smul_apply, smul_eq_mul, ← coordPartial_def]
    exact mul_pos (mul_pos (mul_pos hc₀ hq) (Real.rpow_pos_of_pos hρ_pos _))
      (coordPartial_prodGauge_pos hn hA hg hx i)
  · intro x hx t ht
    dsimp only
    rw [prodGauge_diagDilation hn hA hg hx ht, Real.mul_rpow ht.le (prodGauge_pos hn hA hg hx).le]
    ring

/-- The nonresonant three-input weights `g = (1, 2, 3)`. -/
def threeInputWeights : Fin 3 → ℝ := ![1, 2, 3]

theorem isPosWeights_threeInputWeights : IsPosWeights threeInputWeights := by
  rw [isPosWeights_iff]; intro i; fin_cases i <;> simp [threeInputWeights]

theorem isPairSumNonresonant_threeInputWeights : IsPairSumNonresonant threeInputWeights := by
  rw [isPairSumNonresonant_iff]
  intro i₁ j₁ i₂ j₂ h₁ h₂ heq
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp_all [threeInputWeights] <;> norm_num at heq

/-- The three-input production function `f(x) = c₀ * prodGauge A ![1, 2, 3] x ^ q`. -/
def threeInputProductionFun (c₀ : ℝ) (A : Fin 3 → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c₀ * prodGauge A threeInputWeights x ^ q

/-- **Nonresonant three-input realization**: for `g = (1, 2, 3)`, `q > 0`,
`c₀ > 0`, and `A₁, A₂, A₃ > 0`, `threeInputProductionFun c₀ A q` is a weighted-homogeneous
production function with pair-sum nonresonant weights whose isoquants are affine planes and
Euclidean minimal. -/
theorem ex_production {c₀ q : ℝ} (hc₀ : 0 < c₀) (hq : 0 < q) {A : Fin 3 → ℝ}
    (hA : ∀ i : Fin 3, 0 < A i) :
    IsPosWeights threeInputWeights ∧
    IsPairSumNonresonant threeInputWeights ∧
    IsWeightedHomProductionFun threeInputWeights q (threeInputProductionFun c₀ A q) ∧
    (∀ c : ℝ, 0 < c →
      isoquant (threeInputProductionFun c₀ A q) c =
        {x ∈ posOrthant 3 |
          ∑ i : Fin 3, A i * (c / c₀) ^ (-threeInputWeights i / q) * x i = 1}) ∧
    (∀ c : ℝ, 0 < c → IsEuclideanMinimal (isoquant (threeInputProductionFun c₀ A q) c)) := by
  have hprod := isWeightedHomProductionFun_of_prodGauge (by norm_num : 1 ≤ 3) hA
    isPosWeights_threeInputWeights hc₀ hq
  have hiso : ∀ c : ℝ, 0 < c →
      isoquant (threeInputProductionFun c₀ A q) c =
        {x ∈ posOrthant 3 |
          ∑ i : Fin 3, A i * (c / c₀) ^ (-threeInputWeights i / q) * x i = 1} := by
    intro c hc
    ext x
    simp only [mem_isoquant_iff, threeInputProductionFun, mem_ofPred_eq]
    refine and_congr_right fun hx ↦ ?_
    have hρ := prodGauge_pos (by norm_num) hA isPosWeights_threeInputWeights hx
    refine ⟨fun hfc ↦ ?_, fun hsum ↦ ?_⟩
    · have hpow : prodGauge A threeInputWeights x ^ q = c / c₀ :=
        eq_div_of_mul_eq hc₀.ne' (by linarith)
      have hρ_eq : prodGauge A threeInputWeights x = (c / c₀) ^ (1 / q) := by
        calc
          prodGauge A threeInputWeights x = (prodGauge A threeInputWeights x ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hρ.le, mul_one_div_cancel hq.ne', Real.rpow_one]
          _ = (c / c₀) ^ (1 / q) := by rw [hpow]
      rw [← prodGauge_spec (by norm_num) hA isPosWeights_threeInputWeights hx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hρ_eq, ← Real.rpow_mul (div_nonneg hc.le hc₀.le)]
      have hexp : (1 / q) * (-threeInputWeights i) = -threeInputWeights i / q := by ring
      rw [hexp]
      ring
    · have ht_pos : 0 < (c / c₀) ^ (1 / q) := Real.rpow_pos_of_pos (div_pos hc hc₀) _
      have hρ_eq : (c / c₀) ^ (1 / q) = prodGauge A threeInputWeights x := by
        refine prodGauge_unique (by norm_num) hA isPosWeights_threeInputWeights hx ht_pos ?_
        have hsum' :
            (∑ i : Fin 3, A i * x i * ((c / c₀) ^ (1 / q)) ^ (-threeInputWeights i)) =
              ∑ i : Fin 3, A i * (c / c₀) ^ (-threeInputWeights i / q) * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Real.rpow_mul (div_nonneg hc.le hc₀.le)]
          have hexp : (1 / q) * (-threeInputWeights i) = -threeInputWeights i / q := by ring
          rw [hexp]
          ring
        exact hsum'.trans hsum
      rw [← hρ_eq, ← Real.rpow_mul (div_nonneg hc.le hc₀.le), one_div_mul_cancel hq.ne',
        Real.rpow_one, mul_div_cancel₀ _ hc₀.ne']
  refine ⟨isPosWeights_threeInputWeights, isPairSumNonresonant_threeInputWeights, hprod, hiso,
    fun c hc ↦ ?_⟩
  rw [hiso c hc]
  let w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ A i * (c / c₀) ^ (-threeInputWeights i / q)
  have hw_ne : w ≠ 0 := by
    intro h0
    have h0' : w 0 = 0 := by rw [h0]; rfl
    simp only [w] at h0'
    exact (mul_pos (hA 0) (Real.rpow_pos_of_pos (div_pos hc hc₀) _)).ne' h0'
  have heq : {x ∈ posOrthant 3 |
      ∑ i : Fin 3, A i * (c / c₀) ^ (-threeInputWeights i / q) * x i = 1} =
      affineHyperplane w 1 ∩ posOrthant 3 := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_affineHyperplane_iff,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, w]
    rw [and_comm]
    refine and_congr_left fun _ ↦ Eq.congr ?_ rfl
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq]
  exact isEuclideanMinimal_affineHyperplane_inter (by norm_num) hw_ne 1 (isOpen_posOrthant 3)

/-- **Pairwise marginal rate of technical substitution**:
`\mathrm{MRTS}_{ij}(x) = f_i(x) / f_j(x)`. -/
def mrts {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  coordPartial f i x / coordPartial f j x

theorem mrts_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    mrts f i j x = coordPartial f i x / coordPartial f j x := by rfl

/-- Explicit MRTS formula for `f(x) = c₀ * prodGauge A g x ^ q`:
`\mathrm{MRTS}_{ij}(x) = (A_i / A_j) * (f(x) / c₀) ^ (-(g_i - g_j) / q)`. -/
theorem mrts_eq_of_prodGauge {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) {c₀ q : ℝ} (hc₀ : 0 < c₀) (hq : 0 < q)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : ∀ x ∈ posOrthant n, f x = c₀ * prodGauge A g x ^ q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ posOrthant n) (i j : Fin n) :
    mrts f i j x = (A i / A j) * (f x / c₀) ^ (-(g i - g j) / q) := by
  let ρ := prodGauge A g
  have hρ_pos : 0 < ρ x := prodGauge_pos hn hA hg hx
  have hρ_cd : ContDiffOn ℝ 2 ρ (posOrthant n) := contDiffOn_prodGauge hn hA hg
  have hρ_diff : DifferentiableAt ℝ ρ x :=
    (hρ_cd.contDiffAt ((isOpen_posOrthant n).mem_nhds hx)).differentiableAt (by norm_num)
  have hev : f =ᶠ[𝓝 x] fun z ↦ c₀ * (ρ z) ^ q :=
    Filter.eventuallyEq_of_mem ((isOpen_posOrthant n).mem_nhds hx) hf_eq
  have hpart_f : ∀ k : Fin n,
      coordPartial f k x = c₀ * q * (ρ x) ^ (q - 1) * coordPartial ρ k x := by
    intro k
    have hfd : HasFDerivAt (fun z ↦ c₀ * (ρ z) ^ q)
        ((c₀ * q * (ρ x) ^ (q - 1)) • fderiv ℝ ρ x) x := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hρ_pos.ne')).comp_hasFDerivAt x
        hρ_diff.hasFDerivAt).const_mul c₀
      convert h1 using 1
      · rfl
      · rw [mul_assoc, mul_smul]
    rw [coordPartial_congr_nhds hev k, coordPartial_def, hfd.fderiv, smul_apply, smul_eq_mul,
      ← coordPartial_def]
  have hpref_ne : c₀ * q * (ρ x) ^ (q - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc₀.ne' hq.ne') (Real.rpow_pos_of_pos hρ_pos _).ne'
  rw [mrts_def, hpart_f i, hpart_f j, mul_div_mul_left _ _ hpref_ne,
    coordPartial_prodGauge hn hA hg hx i, coordPartial_prodGauge hn hA hg hx j]
  let D : ℝ := ∑ k : Fin n, g k * A k * x k * (ρ x) ^ (-g k)
  have hD_pos : 0 < D :=
    Finset.sum_pos (fun k _ ↦ mul_pos (mul_pos (mul_pos (isPosWeights_iff.1 hg k) (hA k)) (hx k))
      (Real.rpow_pos_of_pos hρ_pos _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [div_div_div_cancel_right₀ hD_pos.ne', mul_div_mul_comm, ← Real.rpow_sub hρ_pos]
  have hfx_div : f x / c₀ = (ρ x) ^ q := by
    rw [hf_eq x hx, mul_div_cancel_left₀ _ hc₀.ne']
  rw [hfx_div, ← Real.rpow_mul hρ_pos.le]
  congr 2
  field_simp [hq.ne']
  ring

/-- Along any isoquant `isoquant f c` (`c > 0`), `\mathrm{MRTS}_{ij}|_{M_c}` is constant and
equals `(A_i / A_j) * (c / c₀) ^ (-(g_i - g_j) / q)`. -/
theorem mrts_eq_on_isoquant {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) {c₀ q : ℝ} (hc₀ : 0 < c₀) (hq : 0 < q)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : ∀ x ∈ posOrthant n, f x = c₀ * prodGauge A g x ^ q)
    {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ isoquant f c) (i j : Fin n) :
    mrts f i j x = (A i / A j) * (c / c₀) ^ (-(g i - g j) / q) := by
  rw [mrts_eq_of_prodGauge hn hA hg hc₀ hq hf_eq hx.1 i j, hx.2]

/-- **Quasi-concavity** of any production function represented by `f(x) = c₀ * prodGauge A g x ^ q`:
every upper contour set `{x ∈ posOrthant n | c ≤ f x}` is convex (`Convex ℝ`). -/
theorem convex_upperContourSet_of_prodGauge {n : ℕ} (hn : 1 ≤ n) {A g : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hg : IsPosWeights g) {c₀ q : ℝ} (hc₀ : 0 < c₀) (hq : 0 < q)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : ∀ x ∈ posOrthant n, f x = c₀ * prodGauge A g x ^ q) (c : ℝ) :
    Convex ℝ {x ∈ posOrthant n | c ≤ f x} := by
  by_cases hc : c ≤ 0
  · have heq : {x ∈ posOrthant n | c ≤ f x} = posOrthant n := by
      ext x
      simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx
      rw [hf_eq x hx]
      exact hc.trans (mul_pos hc₀ (Real.rpow_pos_of_pos (prodGauge_pos hn hA hg hx) _)).le
    rw [heq]
    exact convex_posOrthant n
  · push Not at hc
    let r_c : ℝ := (c / c₀) ^ (1 / q)
    have hr_c : 0 < r_c := Real.rpow_pos_of_pos (div_pos hc hc₀) _
    have heq : {x ∈ posOrthant n | c ≤ f x} =
        {x ∈ posOrthant n | 1 ≤ ∑ i : Fin n, A i * (c / c₀) ^ (-g i / q) * x i} := by
      ext x
      simp only [mem_ofPred_eq]
      refine and_congr_right fun hx ↦ ?_
      have hρ := prodGauge_pos hn hA hg hx
      rw [hf_eq x hx]
      have hiff1 : c ≤ c₀ * prodGauge A g x ^ q ↔ r_c ≤ prodGauge A g x := by
        refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
        · have h1 : c / c₀ ≤ prodGauge A g x ^ q := (div_le_iff₀' hc₀).2 hle
          calc
            r_c = (c / c₀) ^ (1 / q) := rfl
            _ ≤ (prodGauge A g x ^ q) ^ (1 / q) :=
                Real.rpow_le_rpow (div_nonneg hc.le hc₀.le) h1 (by positivity)
            _ = prodGauge A g x := by
                rw [← Real.rpow_mul hρ.le, mul_one_div_cancel hq.ne', Real.rpow_one]
        · calc
            c = c₀ * (r_c ^ q) := by
              dsimp [r_c]
              rw [← Real.rpow_mul (div_nonneg hc.le hc₀.le), one_div_mul_cancel hq.ne',
                Real.rpow_one, mul_div_cancel₀ _ hc₀.ne']
            _ ≤ c₀ * prodGauge A g x ^ q :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_c.le hle hq.le) hc₀.le
      have hsum_eq : (∑ i : Fin n, A i * (c / c₀) ^ (-g i / q) * x i) =
          ∑ i : Fin n, A i * x i * r_c ^ (-g i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [r_c]
        rw [← Real.rpow_mul (div_nonneg hc.le hc₀.le)]
        have hexp : (1 / q) * (-g i) = -g i / q := by ring
        rw [hexp]
        ring
      rw [hiff1, hsum_eq, ← prodGauge_spec hn hA hg hx]
      refine ⟨fun hle ↦ Finset.sum_le_sum fun i _ ↦ ?_, fun hsum ↦ ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr_c hle
            (Left.neg_nonpos_iff.2 (isPosWeights_iff.1 hg i).le))
          (mul_pos (hA i) (hx i)).le
      · by_contra hlt
        push Not at hlt
        have hstrict : (∑ i : Fin n, A i * x i * r_c ^ (-g i)) <
            ∑ i : Fin n, A i * x i * (prodGauge A g x) ^ (-g i) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦
            mul_lt_mul_of_pos_left
              (Real.rpow_lt_rpow_of_neg hρ hlt (neg_lt_zero.2 (isPosWeights_iff.1 hg i)))
              (mul_pos (hA i) (hx i))
        linarith
    rw [heq]
    intro u hu v hv α β hα hβ hαβ
    refine ⟨convex_posOrthant n hu.1 hv.1 hα hβ hαβ, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      (1 : ℝ) = α * 1 + β * 1 := by linarith
      _ ≤ α * (∑ i : Fin n, A i * (c / c₀) ^ (-g i / q) * u i) +
            β * (∑ i : Fin n, A i * (c / c₀) ^ (-g i / q) * v i) :=
          add_le_add (mul_le_mul_of_nonneg_left hu.2 hα) (mul_le_mul_of_nonneg_left hv.2 hβ)
      _ = ∑ i : Fin n, A i * (c / c₀) ^ (-g i / q) * (α * u i + β * v i) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring

end ThreeInputAndMRTS

end Papers.arxiv_2609_00668
end
