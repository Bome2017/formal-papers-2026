module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Gavin Ball, Matthew D.
   Kvalheim, "The Maxwell Conjecture is False", arXiv:2607.27197 (v1),
   https://arxiv.org/abs/2607.27197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27197.Defs
public import Papers.arxiv_2607_27197.TriangleEquilibria
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Index
public import Mathlib.Data.Set.Card
import Papers.arxiv_2607_27197.CoulombCalculus
import Papers.arxiv_2607_27197.DeformedExpansion
import Papers.arxiv_2607_27197.Phi0Calculus
import Papers.arxiv_2607_27197.Phi0CriticalPoints
import Papers.arxiv_2607_27197.Transversality
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Main Theorem, General Parameter Range, and Morse Index Remarks

This module proves Theorem 1 of Arathoon–Ball–Kvalheim (the five-charge counterexample to
Maxwell's conjecture with at least 24 nondegenerate critical points), together with Remark 1
(persistence for every `c₅ ∈ (-45/256, 0)` and necessity of `q_ε = (3/4) ε³ + o(ε⁴)`) and
Remark 2 (the Morse index breakdown and Euler characteristic consistency for both the three-charge
triangle configuration and the five-charge configuration), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_27197.isNondegenerateCriticalPoint_rescale_shift_iff`,
  `Papers.arxiv_2607_27197.isNondegenerateCriticalPoint_of_rescale_shift`,
  `Papers.arxiv_2607_27197.morseIndex_of_rescale_shift`: invariance of nondegeneracy and Morse
  index under spatial dilation and affine value rescaling.
* `Papers.arxiv_2607_27197.fiveChargeVecWithC5`,
  `Papers.arxiv_2607_27197.fiveChargePotentialWithC5_exists_twentyfour_nondegenerate`: general
  `c₅ ∈ (-45/256, 0)` persistence of 21 inner equilibria and 3 outer edge equilibria with exact
  Morse indices (10 of index 1, 14 of index 2).
* `Papers.arxiv_2607_27197.theorem_one_part1`,
  `Papers.arxiv_2607_27197.theorem_one`,
  `Papers.arxiv_2607_27197.maxwell_conjecture_counterexample`: Theorem 1 and the resulting
  counterexample to Maxwell's conjecture for `n = 5` positive point charges (`(5 - 1)² = 16 < 24`).
* `Papers.arxiv_2607_27197.remark_one_general_c5`,
  `Papers.arxiv_2607_27197.remark_one_charge_necessity`,
  `Papers.arxiv_2607_27197.remark_one_charge_order_three`: Remark 1.
* `Papers.arxiv_2607_27197.remark_two_triangle_morse_indices`,
  `Papers.arxiv_2607_27197.remark_two_fiveCharge_morse_indices`: Remark 2.

## Source correspondence

* `counterexample.tex` (`arXiv:2607.27197v1`):
  Theorem 1 (`\label{thm:maintheorem}`, L172–178, proof L305–325), Remark 1 (L269–271),
  and Remark 2 (L296–302).

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2607_27197

/-! ### Section 1: Rescaling and Constant-Shift Invariance -/

private noncomputable def homothetyCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) : E ≃L[ℝ] E where
  toFun y := c • y
  invFun y := c⁻¹ • y
  map_add' x y := smul_add c x y
  map_smul' r x := smul_comm c r x
  left_inv x := inv_smul_smul₀ hc x
  right_inv x := smul_inv_smul₀ hc x
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private lemma morseIndex_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (k : ℝ) (x : E) :
    TauCeti.morseIndex (fun y ↦ f y + k) x = TauCeti.morseIndex f x := by
  have hfd : fderiv ℝ (fun y ↦ f y + k) = fderiv ℝ f := funext fun y ↦ fderiv_add_const k
  rw [TauCeti.morseIndex_def, TauCeti.morseIndex_def, TauCeti.hessianQuadraticForm_def,
    TauCeti.hessianQuadraticForm_def, hfd]

/-- Spatial dilation by `c ≠ 0` and affine value rescaling `v ↦ (v - V 0) / a` (`a ≠ 0`) preserve
nondegenerate critical points. -/
theorem isNondegenerateCriticalPoint_rescale_shift_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    {X : E} :
    TauCeti.IsNondegenerateCriticalPoint (fun Y ↦ (V (c • Y) - V 0) / a) X ↔
      TauCeti.IsNondegenerateCriticalPoint V (c • X) := by
  have hfun : (fun Y ↦ (V (c • Y) - V 0) / a) = fun Y ↦ a⁻¹ * (V (c • Y) + (-V 0)) := by
    ext Y; ring
  rw [hfun, isNondegenerateCriticalPoint_smul_iff (inv_ne_zero ha),
    TauCeti.isNondegenerateCriticalPoint_add_const_iff (-V 0)]
  let L : E ≃L[ℝ] E := homothetyCLE hc
  have hcomp : (fun Y ↦ V (c • Y)) = V ∘ (L : E → E) := rfl
  have hLX : (L : E → E) X = c • X := rfl
  have hL_cd : ContDiffAt ℝ 2 (L : E → E) X := L.contDiff.contDiffAt
  have hL_inv : (fderiv ℝ (L : E → E) X).IsInvertible := by
    rw [L.fderiv]
    exact ⟨L, rfl⟩
  constructor
  · intro h
    have hV_cd : ContDiffAt ℝ 2 V (c • X) := by
      have hVeq : V = (fun Y ↦ V (c • Y)) ∘ (L.symm : E → E) := by
        ext y
        change V y = V (c • (c⁻¹ • y))
        rw [smul_inv_smul₀ hc]
      rw [hVeq]
      have hsymm_eq : (L.symm : E → E) (c • X) = X := L.symm_apply_apply X
      exact (hsymm_eq ▸ h.contDiffAt).comp (c • X) L.symm.contDiff.contDiffAt
    rw [hcomp] at h
    exact (TauCeti.isNondegenerateCriticalPoint_comp_iff hV_cd hL_cd hL_inv).1 h
  · intro h
    rw [hcomp]
    exact h.comp hL_cd hL_inv

/-- If `X` is a nondegenerate critical point of `Y ↦ (V (c • Y) - V 0) / a` with `c > 0` and
`a > 0`, then `c • X` is a nondegenerate critical point of `V`. -/
theorem isNondegenerateCriticalPoint_of_rescale_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {X : E} (h : TauCeti.IsNondegenerateCriticalPoint (fun Y ↦ (V (c • Y) - V 0) / a) X) :
    TauCeti.IsNondegenerateCriticalPoint V (c • X) :=
  (isNondegenerateCriticalPoint_rescale_shift_iff hc.ne' ha.ne').1 h

/-- Spatial dilation by `c > 0` and positive affine value rescaling `v ↦ (v - V 0) / a` (`a > 0`)
preserve the Morse index at a nondegenerate critical point. -/
theorem morseIndex_of_rescale_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {X : E} (h : TauCeti.IsNondegenerateCriticalPoint (fun Y ↦ (V (c • Y) - V 0) / a) X) :
    TauCeti.morseIndex V (c • X) =
      TauCeti.morseIndex (fun Y ↦ (V (c • Y) - V 0) / a) X := by
  have hV : TauCeti.IsNondegenerateCriticalPoint V (c • X) :=
    isNondegenerateCriticalPoint_of_rescale_shift hc ha h
  have hfun : (fun Y ↦ (V (c • Y) - V 0) / a) = fun Y ↦ a⁻¹ * (V (c • Y) + (-V 0)) := by
    ext Y; ring
  rw [hfun, morseIndex_smul_of_pos (inv_pos.2 ha), morseIndex_add_const]
  let L : E ≃L[ℝ] E := homothetyCLE hc.ne'
  have hcomp : (fun Y ↦ V (c • Y)) = V ∘ (L : E → E) := rfl
  have hL_inv : (fderiv ℝ (L : E → E) X).IsInvertible := by
    rw [L.fderiv]
    exact ⟨L, rfl⟩
  rw [hcomp]
  exact (TauCeti.morseIndex_comp hV.contDiffAt L.contDiff.contDiffAt hV.fderiv_eq_zero hL_inv).symm

/-! ### Section 2: General `c₅ ∈ (-45/256, 0)` Persistence Theorem -/

/-- Five-charge strength vector `(1, 1, 1, (3/4) ε³ + c₅ ε⁵, (3/4) ε³ + c₅ ε⁵)` parameterized by
the `ε⁵`-coefficient `c₅`. -/
noncomputable def fiveChargeVecWithC5 (c₅ ε : ℝ) : Fin 5 → ℝ :=
  ![1, 1, 1, (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5, (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5]

lemma fiveChargeVecWithC5_def (c₅ ε : ℝ) :
    fiveChargeVecWithC5 c₅ ε =
      ![1, 1, 1, (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5, (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5] := by
  unfold fiveChargeVecWithC5; rfl

@[simp] lemma fiveChargeVecWithC5_zero (c₅ ε : ℝ) : fiveChargeVecWithC5 c₅ ε 0 = 1 := by
  rw [fiveChargeVecWithC5_def]; rfl

@[simp] lemma fiveChargeVecWithC5_one (c₅ ε : ℝ) : fiveChargeVecWithC5 c₅ ε 1 = 1 := by
  rw [fiveChargeVecWithC5_def]; rfl

@[simp] lemma fiveChargeVecWithC5_two (c₅ ε : ℝ) : fiveChargeVecWithC5 c₅ ε 2 = 1 := by
  rw [fiveChargeVecWithC5_def]; rfl

@[simp] lemma fiveChargeVecWithC5_three (c₅ ε : ℝ) :
    fiveChargeVecWithC5 c₅ ε 3 = (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5 := by
  rw [fiveChargeVecWithC5_def]; rfl

@[simp] lemma fiveChargeVecWithC5_four (c₅ ε : ℝ) :
    fiveChargeVecWithC5 c₅ ε 4 = (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5 := by
  rw [fiveChargeVecWithC5_def]; rfl

/-- At `c₅ = -5 / 32`, `fiveChargeVecWithC5` coincides with `fiveChargeVec`. -/
@[simp]
lemma fiveChargeVecWithC5_neg_five_thirtytwo :
    fiveChargeVecWithC5 (-(5 / 32 : ℝ)) = fiveChargeVec := by
  ext ε i
  fin_cases i
  · simp
  · simp
  · simp
  · simp [chargeStrength_def]; ring
  · simp [chargeStrength_def]; ring

/-- The Coulomb potential of `fiveChargeVecWithC5 c₅ ε` splits into the triangle potential plus the
axial potential with charge strength `(3 / 4) ε³ + c₅ ε⁵`. -/
lemma coulombPotential_fiveChargeVecWithC5_eq_add (c₅ ε : ℝ) (x : R3) :
    coulombPotential (fiveChargePos ε) (fiveChargeVecWithC5 c₅ ε) x =
      trianglePotential x + axialPotentialWith ε ((3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5) x := by
  rw [coulombPotential_def, trianglePotential_def, axialPotentialWith_def, Fin.sum_univ_five,
    Fin.sum_univ_three]
  simp only [fiveChargePos_zero, fiveChargePos_one, fiveChargePos_two, fiveChargePos_three,
    fiveChargePos_four, fiveChargeVecWithC5_zero, fiveChargeVecWithC5_one, fiveChargeVecWithC5_two,
    fiveChargeVecWithC5_three, fiveChargeVecWithC5_four]
  ring

private lemma exists_fin_continuation_with_morseIndex {N : ℕ} {F : ℝ × R3 → ℝ} {p₀ : ℝ}
    {pts : Fin N → R3} {U : Set (ℝ × R3)} (hU : IsOpen U) (hptsU : ∀ k, (p₀, pts k) ∈ U)
    (hinj : Function.Injective pts)
    (hcrit : ∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p₀, x)) (pts k))
    (hF : ∀ k, ContDiffAt ℝ 3 F (p₀, pts k)) :
    ∃ (ψ : Fin N → ℝ → R3) (δ : ℝ),
      0 < δ ∧
      (∀ k, ψ k p₀ = pts k) ∧
      (∀ k, ContinuousAt (ψ k) p₀) ∧
      (∀ p, |p - p₀| < δ → Function.Injective (fun k ↦ ψ k p)) ∧
      (∀ p, |p - p₀| < δ → ∀ k, (p, ψ k p) ∈ U) ∧
      (∀ p, |p - p₀| < δ →
        ∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψ k p)) ∧
      (∀ p, |p - p₀| < δ → ∀ k,
        TauCeti.morseIndex (fun x ↦ F (p, x)) (ψ k p) =
          TauCeti.morseIndex (fun x ↦ F (p₀, x)) (pts k)) := by
  have hex : ∀ k : Fin N, ∃ ψk : ℝ → R3,
      ψk p₀ = pts k ∧ ContinuousAt ψk p₀ ∧
      (∀ᶠ p in 𝓝 p₀, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψk p)) ∧
      (∀ᶠ p in 𝓝 p₀, TauCeti.morseIndex (fun x ↦ F (p, x)) (ψk p) =
        TauCeti.morseIndex (fun x ↦ F (p₀, x)) (pts k)) := by
    intro k
    obtain ⟨ψk, h0, hcd, hnd, hmi, -, -, -⟩ :=
      (hcrit k).exists_contDiffAt_criticalPoint_continuation (hF k)
    exact ⟨ψk, h0, hcd.continuousAt, hnd, hmi⟩
  choose ψ hψ0 hψcont hψnd hψmi using hex
  have hψU : ∀ k : Fin N, ∀ᶠ p in 𝓝 p₀, (p, ψ k p) ∈ U := fun k ↦ by
    have hc : ContinuousAt (fun p : ℝ ↦ (p, ψ k p)) p₀ := continuousAt_id.prodMk (hψcont k)
    exact hc.eventually (hU.mem_nhds (by simpa only [hψ0 k] using hptsU k))
  have hψne : ∀ pair : Fin N × Fin N,
      ∀ᶠ p in 𝓝 p₀, pair.1 ≠ pair.2 → ψ pair.1 p ≠ ψ pair.2 p := by
    rintro ⟨k, l⟩
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hkl hne
    · have hne0 : ψ k p₀ - ψ l p₀ ≠ 0 := by
        rw [hψ0 k, hψ0 l]
        exact sub_ne_zero.2 (hinj.ne hkl)
      filter_upwards [((hψcont k).sub (hψcont l)).eventually_ne hne0] with p hp _
      exact sub_ne_zero.1 hp
  have hall : ∀ᶠ p in 𝓝 p₀,
      (∀ k, TauCeti.IsNondegenerateCriticalPoint (fun x ↦ F (p, x)) (ψ k p)) ∧
      (∀ k, TauCeti.morseIndex (fun x ↦ F (p, x)) (ψ k p) =
        TauCeti.morseIndex (fun x ↦ F (p₀, x)) (pts k)) ∧
      (∀ k, (p, ψ k p) ∈ U) ∧
      (∀ pair : Fin N × Fin N, pair.1 ≠ pair.2 → ψ pair.1 p ≠ ψ pair.2 p) :=
    (Filter.eventually_all.2 hψnd).and
      ((Filter.eventually_all.2 hψmi).and
        ((Filter.eventually_all.2 hψU).and (Filter.eventually_all.2 hψne)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨ψ, δ, hδ_pos, hψ0, hψcont, ?_, ?_, ?_, ?_⟩
  · intro p hp k l hkl
    by_contra hne
    exact (hδ (by simpa [Real.dist_eq] using hp)).2.2.2 (k, l) hne hkl
  · intro p hp
    exact (hδ (by simpa [Real.dist_eq] using hp)).2.2.1
  · intro p hp
    exact (hδ (by simpa [Real.dist_eq] using hp)).1
  · intro p hp
    exact (hδ (by simpa [Real.dist_eq] using hp)).2.1

private lemma contDiffAt_axialPotentialWith_prod (c₅ : ℝ) {x : R3} (hx : x ≠ 0) :
    ContDiffAt ℝ 3
      (fun p : ℝ × R3 ↦ axialPotentialWith p.1 ((3 / 4 : ℝ) * p.1 ^ 3 + c₅ * p.1 ^ 5) p.2)
      (0, x) := by
  have heq :
      (fun p : ℝ × R3 ↦ axialPotentialWith p.1 ((3 / 4 : ℝ) * p.1 ^ 3 + c₅ * p.1 ^ 5) p.2) =
      fun p : ℝ × R3 ↦
        ((3 / 4 : ℝ) * p.1 ^ 3 + c₅ * p.1 ^ 5) * ‖(p.2 - p.1 • vec3 0 0 1) - 0‖⁻¹ +
        ((3 / 4 : ℝ) * p.1 ^ 3 + c₅ * p.1 ^ 5) * ‖(p.2 - (-p.1) • vec3 0 0 1) - 0‖⁻¹ := by
    ext p
    rw [axialPotentialWith_def, axialPoint_zero, axialPoint_one]
    have h1 : p.1 • vec3 0 0 1 = vec3 0 0 p.1 := by rw [smul_vec3]; simp
    have h2 : (-p.1) • vec3 0 0 1 = vec3 0 0 (-p.1) := by rw [smul_vec3]; simp
    simp only [h1, h2, sub_zero, div_eq_mul_inv]
  rw [heq]
  have hq : ContDiffAt ℝ 3 (fun p : ℝ × R3 ↦ (3 / 4 : ℝ) * p.1 ^ 3 + c₅ * p.1 ^ 5) (0, x) := by
    fun_prop
  have hg1_val : (fun p : ℝ × R3 ↦ p.2 - p.1 • vec3 0 0 1) (0, x) = x := by simp
  have hg2_val : (fun p : ℝ × R3 ↦ p.2 - (-p.1) • vec3 0 0 1) (0, x) = x := by simp
  have hc1 : ContDiffAt ℝ 3 (fun p : ℝ × R3 ↦ ‖(p.2 - p.1 • vec3 0 0 1) - 0‖⁻¹) (0, x) := by
    have h : AnalyticAt ℝ (fun p : ℝ × R3 ↦ ‖(p.2 - p.1 • vec3 0 0 1) - 0‖⁻¹) (0, x) :=
      (analyticAt_inv_norm_sub hx).comp_of_eq
        (analyticAt_snd.sub (analyticAt_fst.smul analyticAt_const)) hg1_val
    exact (h.contDiffAt (n := ⊤)).of_le (by simp)
  have hc2 : ContDiffAt ℝ 3 (fun p : ℝ × R3 ↦ ‖(p.2 - (-p.1) • vec3 0 0 1) - 0‖⁻¹) (0, x) := by
    have h : AnalyticAt ℝ (fun p : ℝ × R3 ↦ ‖(p.2 - (-p.1) • vec3 0 0 1) - 0‖⁻¹) (0, x) :=
      (analyticAt_inv_norm_sub hx).comp_of_eq
        (analyticAt_snd.sub (analyticAt_fst.neg.smul analyticAt_const)) hg2_val
    exact (h.contDiffAt (n := ⊤)).of_le (by simp)
  exact (hq.mul hc1).add (hq.mul hc2)

/-- General `c₅ ∈ (-45 / 256, 0)` persistence theorem (Theorem 1 core + Remark 1 + Remark 2):
for all sufficiently small `ε > 0`, all five charges of `fiveChargeVecWithC5 c₅ ε` are positive,
and the potential admits 24 distinct nondegenerate critical points away from the charges, of which
10 have Morse index `1` and 14 have Morse index `2`. -/
theorem fiveChargePotentialWithC5_exists_twentyfour_nondegenerate {c₅ : ℝ}
    (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ i : Fin 5, 0 < fiveChargeVecWithC5 c₅ ε i) ∧
      ∃ pts : Fin 24 → R3,
        Function.Injective pts ∧
        (∀ k, pts k ∉ Set.range (fiveChargePos ε)) ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint
          (coulombPotential (fiveChargePos ε) (fiveChargeVecWithC5 c₅ ε)) (pts k)) ∧
        (∀ k, TauCeti.morseIndex
          (coulombPotential (fiveChargePos ε) (fiveChargeVecWithC5 c₅ ε)) (pts k) =
            if k.val = 0 ∨ (3 ≤ k.val ∧ k.val < 6) ∨ (15 ≤ k.val ∧ k.val < 21) then 1 else 2) := by
  -- Step 1: 21 inner critical points via Lemma 1 (`deformedPotentialWithC5`) around the origin.
  obtain ⟨U_in, hU_in_open, hU_in_0, hU_in_ne, Ψ, hΨ_an, hΨ_eq⟩ :=
    exists_analyticOnNhd_deformedPotentialWithC5_eq c₅
  let F_in : ℝ × R3 → ℝ := fun p ↦ phi0WithC5 c₅ p.2 + p.1 * Ψ p
  have hF_in_zero : (fun X ↦ F_in (0, X)) = phi0WithC5 c₅ := by
    ext X; simp [F_in]
  have hF_in_cd : ∀ k : Fin 21, ContDiffAt ℝ 3 F_in (0, phi0WithC5CritPt c₅ k) := fun k ↦ by
    have h1 : ContDiffAt ℝ 3 (fun p : ℝ × R3 ↦ phi0WithC5 c₅ p.2) (0, phi0WithC5CritPt c₅ k) :=
      ((phi0WithC5_contDiff c₅).of_le (by simp)).contDiffAt.comp (0, phi0WithC5CritPt c₅ k)
        contDiffAt_snd
    have h2 : ContDiffAt ℝ 3 Ψ (0, phi0WithC5CritPt c₅ k) :=
      ((hΨ_an (0, phi0WithC5CritPt c₅ k) (hU_in_0 _)).contDiffAt (n := ⊤)).of_le (by simp)
    exact h1.add (contDiffAt_fst.mul h2)
  obtain ⟨ψ_in, δ_in, hδ_in_pos, hψ_in_0, hψ_in_cont, hψ_in_inj, hψ_in_U, hψ_in_nd, hψ_in_mi⟩ :=
    exists_fin_continuation_with_morseIndex hU_in_open (fun k ↦ hU_in_0 _)
      (phi0WithC5CritPt_injective hc₅)
      (fun k ↦ by rw [hF_in_zero]; exact phi0WithC5CritPt_isNondegenerate hc₅ k) hF_in_cd
  -- Ensure inner rescaled points stay inside the ball of radius `1 / 8`.
  have hnorm_ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ k : Fin 21, ‖t • ψ_in k t‖ < 1 / 8 := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have hc : ContinuousAt (fun t : ℝ ↦ ‖t • ψ_in k t‖) 0 :=
      (continuousAt_id.smul (hψ_in_cont k)).norm
    exact hc.eventually (Iio_mem_nhds (by simp))
  obtain ⟨δ_norm, hδ_norm_pos, hδ_norm⟩ := Metric.eventually_nhds_iff.1 hnorm_ev
  -- Step 2: 3 outer edge equilibria persisting from `trianglePotential`
  let H_out : ℝ × R3 → ℝ := fun p ↦
    trianglePotential p.2 + axialPotentialWith p.1 ((3 / 4 : ℝ) * p.1 ^ 3 + c₅ * p.1 ^ 5) p.2
  have hH_out_zero : (fun x ↦ H_out (0, x)) = trianglePotential := by
    ext x
    simp [H_out, axialPotentialWith_def]
  let U_out : Set (ℝ × R3) :=
    {p : ℝ × R3 | p.2 ∈ triangleDomain ∧ p.2 ≠ axialPoint p.1 0 ∧ p.2 ≠ axialPoint p.1 1 ∧
      (1 / 8 : ℝ) < ‖p.2‖}
  have hU_out_open : IsOpen U_out := by
    have h1 : IsOpen {p : ℝ × R3 | p.2 ∈ triangleDomain} :=
      isOpen_triangleDomain.preimage continuous_snd
    have hax0 : Continuous (fun p : ℝ × R3 ↦ axialPoint p.1 0) := by
      have : (fun p : ℝ × R3 ↦ axialPoint p.1 0) = fun p ↦ p.1 • vec3 0 0 1 := by
        ext p; rw [axialPoint_zero, smul_vec3]; simp
      rw [this]; fun_prop
    have hax1 : Continuous (fun p : ℝ × R3 ↦ axialPoint p.1 1) := by
      have : (fun p : ℝ × R3 ↦ axialPoint p.1 1) = fun p ↦ (-p.1) • vec3 0 0 1 := by
        ext p; rw [axialPoint_one, smul_vec3]; simp
      rw [this]; fun_prop
    have h2 : IsOpen {p : ℝ × R3 | p.2 ≠ axialPoint p.1 0} := isOpen_ne_fun continuous_snd hax0
    have h3 : IsOpen {p : ℝ × R3 | p.2 ≠ axialPoint p.1 1} := isOpen_ne_fun continuous_snd hax1
    have h4 : IsOpen {p : ℝ × R3 | (1 / 8 : ℝ) < ‖p.2‖} :=
      isOpen_lt continuous_const continuous_snd.norm
    exact h1.inter (h2.inter (h3.inter h4))
  have htri_mem_U_out : ∀ j : Fin 3, (0, triEdgePt j) ∈ U_out := fun j ↦ by
    refine ⟨triEdgePt_mem_domain j, ?_, ?_, ?_⟩
    · simpa [axialPoint_zero, vec3_zero] using triEdgePt_ne_zero j
    · simpa [axialPoint_one, vec3_zero] using triEdgePt_ne_zero j
    · rw [triEdgePt_norm j]; linarith [triEdgeRadius_mem_Ioo.1]
  have hH_out_cd : ∀ j : Fin 3, ContDiffAt ℝ 3 H_out (0, triEdgePt j) := fun j ↦ by
    have htri : ContDiffAt ℝ 3 (fun p : ℝ × R3 ↦ trianglePotential p.2) (0, triEdgePt j) :=
      ((trianglePotential_contDiffAt (triEdgePt_mem_domain j)).of_le (by simp)).comp
        (0, triEdgePt j) contDiffAt_snd
    exact htri.add (contDiffAt_axialPotentialWith_prod c₅ (triEdgePt_ne_zero j))
  obtain ⟨ψ_out, δ_out, hδ_out_pos, -, -, hψ_out_inj, hψ_out_U, hψ_out_nd, hψ_out_mi⟩ :=
    exists_fin_continuation_with_morseIndex hU_out_open htri_mem_U_out triEdgePt_injective
      (fun j ↦ by rw [hH_out_zero]; exact triEdgePt_isNondegenerate j) hH_out_cd
  -- Step 3: Combine parameters and assemble all 24 critical points
  let ε₀ : ℝ := min 1 (min (Real.sqrt (min δ_in δ_norm)) δ_out)
  have hε₀_pos : 0 < ε₀ :=
    lt_min zero_lt_one (lt_min (Real.sqrt_pos.2 (lt_min hδ_in_pos hδ_norm_pos)) hδ_out_pos)
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt ↦ ?_⟩
  have hε_lt_one : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_sqrt : ε < Real.sqrt (min δ_in δ_norm) :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_out : ε < δ_out :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hε_sq_lt : ε ^ 2 < min δ_in δ_norm := by
    have hmin_nonneg : 0 ≤ min δ_in δ_norm := (lt_min hδ_in_pos hδ_norm_pos).le
    calc ε ^ 2 < (Real.sqrt (min δ_in δ_norm)) ^ 2 := sq_lt_sq' (by linarith) hε_lt_sqrt
      _ = min δ_in δ_norm := Real.sq_sqrt hmin_nonneg
  have hε_sq_in : |ε ^ 2 - 0| < δ_in := by
    rw [sub_zero, abs_of_pos (sq_pos_of_pos hε)]
    exact lt_of_lt_of_le hε_sq_lt (min_le_left _ _)
  have hε_sq_norm : |ε ^ 2 - 0| < δ_norm := by
    rw [sub_zero, abs_of_pos (sq_pos_of_pos hε)]
    exact lt_of_lt_of_le hε_sq_lt (min_le_right _ _)
  have hε_out_abs : |ε - 0| < δ_out := by rwa [sub_zero, abs_of_pos hε]
  -- Positivity of all five charges
  have hq_pos : ∀ i : Fin 5, 0 < fiveChargeVecWithC5 c₅ ε i := by
    have hax_pos : 0 < (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5 := by
      have hfac : (3 / 4 : ℝ) * ε ^ 3 + c₅ * ε ^ 5 = ε ^ 3 * ((3 / 4 : ℝ) + c₅ * ε ^ 2) := by
        ring
      rw [hfac]
      have hsq_lt1 : ε ^ 2 < 1 := by nlinarith
      have hmul : c₅ < c₅ * ε ^ 2 := by nlinarith [hc₅.2]
      exact mul_pos (pow_pos hε 3) (by linarith [hc₅.1])
    intro i
    fin_cases i <;> simp [hax_pos]
  -- Identify `H_out (ε, ·)` with `V`
  let V : R3 → ℝ := coulombPotential (fiveChargePos ε) (fiveChargeVecWithC5 c₅ ε)
  have hH_out_eq_V : (fun x ↦ H_out (ε, x)) = V :=
    funext fun x ↦ (coulombPotential_fiveChargeVecWithC5_eq_add c₅ ε x).symm
  -- Identify `deformedPotentialWithC5 c₅ ε` with the rescaled shifted `V`
  have hdef_eq : deformedPotentialWithC5 c₅ ε = fun Y ↦ (V (ε ^ 2 • Y) - V 0) / ε ^ 6 := by
    ext Y
    rw [deformedPotentialWithC5_def]
    simp only [V, coulombPotential_fiveChargeVecWithC5_eq_add]
  -- Properties of the 21 inner points
  have hinner_ev : ∀ i : Fin 21,
      (fun X ↦ F_in (ε ^ 2, X)) =ᶠ[𝓝 (ψ_in i (ε ^ 2))] deformedPotentialWithC5 c₅ ε := fun i ↦ by
    have hmem : (ε ^ 2, ψ_in i (ε ^ 2)) ∈ U_in := hψ_in_U (ε ^ 2) hε_sq_in i
    have hopen_slice : IsOpen {X : R3 | (ε ^ 2, X) ∈ U_in} :=
      hU_in_open.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen_slice.mem_nhds hmem] with X hXU
    exact (hΨ_eq hε hXU).symm
  have hinner_nd : ∀ i : Fin 21,
      TauCeti.IsNondegenerateCriticalPoint V (ε ^ 2 • ψ_in i (ε ^ 2)) := fun i ↦ by
    have hnd_def : TauCeti.IsNondegenerateCriticalPoint
        (deformedPotentialWithC5 c₅ ε) (ψ_in i (ε ^ 2)) :=
      (hψ_in_nd (ε ^ 2) hε_sq_in i).congr_of_eventuallyEq (hinner_ev i)
    rw [hdef_eq] at hnd_def
    exact isNondegenerateCriticalPoint_of_rescale_shift (sq_pos_of_pos hε) (pow_pos hε 6) hnd_def
  have hinner_mi : ∀ i : Fin 21,
      TauCeti.morseIndex V (ε ^ 2 • ψ_in i (ε ^ 2)) =
        if i.val = 0 ∨ (3 ≤ i.val ∧ i.val < 6) ∨ 15 ≤ i.val then 1 else 2 := fun i ↦ by
    have hnd_def : TauCeti.IsNondegenerateCriticalPoint
        (deformedPotentialWithC5 c₅ ε) (ψ_in i (ε ^ 2)) :=
      (hψ_in_nd (ε ^ 2) hε_sq_in i).congr_of_eventuallyEq (hinner_ev i)
    rw [hdef_eq] at hnd_def
    rw [morseIndex_of_rescale_shift (sq_pos_of_pos hε) (pow_pos hε 6) hnd_def, ← hdef_eq,
      ← TauCeti.morseIndex_congr_of_eventuallyEq (hinner_ev i), hψ_in_mi (ε ^ 2) hε_sq_in i,
      hF_in_zero, phi0WithC5CritPt_morseIndex hc₅ i]
  have hinner_norm : ∀ i : Fin 21, ‖ε ^ 2 • ψ_in i (ε ^ 2)‖ < 1 / 8 :=
    hδ_norm (by simpa [Real.dist_eq] using hε_sq_norm)
  -- Assemble the 24 points
  let pts : Fin 24 → R3 := fun k ↦
    if hk : k.val < 21 then ε ^ 2 • ψ_in ⟨k.val, hk⟩ (ε ^ 2)
    else ψ_out ⟨k.val - 21, by omega⟩ ε
  refine ⟨hq_pos, pts, ?_, ?_, ?_, ?_⟩
  · -- Injectivity
    intro k₁ k₂ hEq
    by_cases hk₁ : k₁.val < 21 <;> by_cases hk₂ : k₂.val < 21
    · simp only [pts, hk₁, hk₂, ↓reduceDIte] at hEq
      have hψeq : ψ_in ⟨k₁.val, hk₁⟩ (ε ^ 2) = ψ_in ⟨k₂.val, hk₂⟩ (ε ^ 2) :=
        smul_right_injective R3 (sq_pos_of_pos hε).ne' hEq
      have hfin := hψ_in_inj (ε ^ 2) hε_sq_in hψeq
      have hval : k₁.val = k₂.val := congrArg (fun x : Fin 21 ↦ x.val) hfin
      exact Fin.ext hval
    · simp only [pts, hk₁, hk₂, ↓reduceDIte] at hEq
      have h1 := hinner_norm ⟨k₁.val, hk₁⟩
      have h2 := (hψ_out_U ε hε_out_abs ⟨k₂.val - 21, by omega⟩).2.2.2
      rw [hEq] at h1
      linarith
    · simp only [pts, hk₁, hk₂, ↓reduceDIte] at hEq
      have h1 := hinner_norm ⟨k₂.val, hk₂⟩
      have h2 := (hψ_out_U ε hε_out_abs ⟨k₁.val - 21, by omega⟩).2.2.2
      rw [← hEq] at h1
      linarith
    · simp only [pts, hk₁, hk₂, ↓reduceDIte] at hEq
      have hfin := hψ_out_inj ε hε_out_abs hEq
      have hval : k₁.val - 21 = k₂.val - 21 := congrArg (fun x : Fin 3 ↦ x.val) hfin
      exact Fin.ext (by omega)
  · -- Disjointness from charge locations
    intro k
    by_cases hk : k.val < 21
    · simp only [pts, hk, ↓reduceDIte]
      rintro ⟨i, hi⟩
      exact hU_in_ne hε (hψ_in_U (ε ^ 2) hε_sq_in ⟨k.val, hk⟩) i hi.symm
    · simp only [pts, hk, ↓reduceDIte]
      have hmem := hψ_out_U ε hε_out_abs ⟨k.val - 21, by omega⟩
      have hdom := mem_triangleDomain_iff.1 hmem.1
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hdom 0 (by simpa using hi.symm)
      · exact hdom 1 (by simpa using hi.symm)
      · exact hdom 2 (by simpa using hi.symm)
      · exact hmem.2.1 (by simpa using hi.symm)
      · exact hmem.2.2.1 (by simpa using hi.symm)
  · -- Nondegeneracy
    intro k
    by_cases hk : k.val < 21
    · simp only [pts, hk, ↓reduceDIte]
      exact hinner_nd ⟨k.val, hk⟩
    · simp only [pts, hk, ↓reduceDIte]
      have hnd := hψ_out_nd ε hε_out_abs ⟨k.val - 21, by omega⟩
      rwa [hH_out_eq_V] at hnd
  · -- Morse index breakdown
    intro k
    by_cases hk : k.val < 21
    · simp only [pts, hk, ↓reduceDIte, and_true]
      exact hinner_mi ⟨k.val, hk⟩
    · simp only [pts, hk, ↓reduceDIte, and_false, or_false]
      have hmi := hψ_out_mi ε hε_out_abs ⟨k.val - 21, by omega⟩
      rw [hH_out_eq_V, hH_out_zero, triEdgePt_morseIndex] at hmi
      rw [hmi]
      have hnot : ¬(k.val = 0 ∨ (3 ≤ k.val ∧ k.val < 6)) := by omega
      simp only [hnot, ↓reduceIte]

/-! ### Section 3: Remark 1 (General `c₅` Theorem & Charge Necessity) -/

/-- Remark 1 (general `c₅` theorem): the full conclusion of Theorem 1 holds for every
`c₅ ∈ (-45 / 256, 0)` in `q_ε = (3 / 4) ε³ + c₅ ε⁵`. -/
theorem remark_one_general_c5 {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ i, 0 < fiveChargeVecWithC5 c₅ ε i) ∧
      (∃ pts : Fin 24 → R3,
        Function.Injective pts ∧
        (∀ k, pts k ∉ Set.range (fiveChargePos ε)) ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint
          (coulombPotential (fiveChargePos ε) (fiveChargeVecWithC5 c₅ ε)) (pts k))) ∧
      (∀ δ > 0, ∃ q : Fin 5 → ℝ,
        (∀ i, |q i - fiveChargeVecWithC5 c₅ ε i| < δ) ∧
        (∀ i, 0 < q i) ∧
        TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential (fiveChargePos ε) q)
          (Set.range (fiveChargePos ε))ᶜ ∧
        {x ∈ (Set.range (fiveChargePos ε))ᶜ |
          fderiv ℝ (coulombPotential (fiveChargePos ε) q) x = 0}.Finite ∧
        24 ≤ {x ∈ (Set.range (fiveChargePos ε))ᶜ |
          fderiv ℝ (coulombPotential (fiveChargePos ε) q) x = 0}.ncard) := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := fiveChargePotentialWithC5_exists_twentyfour_nondegenerate hc₅
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨hq_pos, pts, hinj, hpts_avoid, hpts_nd, -⟩ := hmain ε hε hε_lt
  refine ⟨hq_pos, ⟨pts, hinj, hpts_avoid, hpts_nd⟩, fun δ hδ ↦ ?_⟩
  exact exists_morse_charge_perturbation (by decide : 0 < 5) (fiveChargePos_injective hε.ne')
    (hasFourNonCoplanar_fiveChargePos hε.ne') hq_pos hinj hpts_avoid hpts_nd hδ

private lemma trianglePotential_zAxis (z : ℝ) :
    trianglePotential (vec3 0 0 z) = 3 / Real.sqrt (1 + z ^ 2) := by
  have hnorm : ∀ j : Fin 3, ‖vec3 0 0 z - triVertex j‖ = Real.sqrt (1 + z ^ 2) := fun j ↦ by
    have hpos : 0 ≤ Real.sqrt (1 + z ^ 2) := Real.sqrt_nonneg _
    rw [← sq_eq_sq₀ (norm_nonneg _) hpos, Real.sq_sqrt (by positivity)]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j
    · simp [triVertex_zero]
    · simp [triVertex_one]; linear_combination ((1 : ℝ) / 4) * hsq3
    · simp [triVertex_two]; linear_combination ((1 : ℝ) / 4) * hsq3
  rw [trianglePotential_def, Fin.sum_univ_three, hnorm 0, hnorm 1, hnorm 2]
  ring

private lemma axialPotentialWith_zAxis_sub_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (q : ℝ) :
    axialPotentialWith ε q (vec3 0 0 (ε ^ 2)) - axialPotentialWith ε q 0 =
      2 * ε * q / (1 - ε ^ 2) := by
  have h1 : ‖vec3 0 0 (ε ^ 2) - axialPoint ε 0‖ = ε * (1 - ε) := by
    have hnn : 0 ≤ ε * (1 - ε) := mul_nonneg hε.le (by linarith)
    rw [axialPoint_zero, vec3_sub, ← sq_eq_sq₀ (norm_nonneg _) hnn, norm_sq_vec3]; ring
  have h2 : ‖vec3 0 0 (ε ^ 2) - axialPoint ε 1‖ = ε * (1 + ε) := by
    have hnn : 0 ≤ ε * (1 + ε) := mul_nonneg hε.le (by linarith)
    rw [axialPoint_one, vec3_sub, ← sq_eq_sq₀ (norm_nonneg _) hnn, norm_sq_vec3]; ring
  have h3 : ‖(0 : R3) - axialPoint ε 0‖ = ε := by
    rw [axialPoint_zero, ← vec3_zero, vec3_sub, ← sq_eq_sq₀ (norm_nonneg _) hε.le,
      norm_sq_vec3]; ring
  have h4 : ‖(0 : R3) - axialPoint ε 1‖ = ε := by
    rw [axialPoint_one, ← vec3_zero, vec3_sub, ← sq_eq_sq₀ (norm_nonneg _) hε.le,
      norm_sq_vec3]; ring
  rw [axialPotentialWith_def, axialPotentialWith_def, h1, h2, h3, h4]
  have h1m : 1 - ε ≠ 0 := by linarith
  have h1p : 1 + ε ≠ 0 := by linarith
  have h1m2 : 1 - ε ^ 2 ≠ 0 := by nlinarith
  field_simp [hε.ne', h1m, h1p, h1m2]
  ring

/-- Remark 1 (necessity of the axial charge expansion): if the rescaled potential
`((V_△ + V_±)(ε² X) - (V_△ + V_±)(0)) / ε⁶` converges pointwise on `ℝ³` as `ε → 0⁺`, then
`(q ε - (3 / 4) ε³) / ε⁴ → 0`, so `q ε` must have order at least `ε³`, leading coefficient `3 / 4`,
and vanishing `ε⁴` term. -/
theorem remark_one_charge_necessity {q : ℝ → ℝ}
    (hlim : ∀ X : R3, ∃ L : ℝ,
      Filter.Tendsto
        (fun ε ↦ ((trianglePotential (ε ^ 2 • X) + axialPotentialWith ε (q ε) (ε ^ 2 • X)) -
          (trianglePotential 0 + axialPotentialWith ε (q ε) 0)) / ε ^ 6)
        (𝓝[>] 0) (𝓝 L)) :
    Filter.Tendsto (fun ε ↦ (q ε - (3 / 4 : ℝ) * ε ^ 3) / ε ^ 4) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L, hL⟩ := hlim (vec3 0 0 1)
  let Φ : ℝ → ℝ := fun ε ↦
    ((trianglePotential (ε ^ 2 • vec3 0 0 1) +
        axialPotentialWith ε (q ε) (ε ^ 2 • vec3 0 0 1)) -
      (trianglePotential 0 + axialPotentialWith ε (q ε) 0)) / ε ^ 6
  let s : ℝ → ℝ := fun ε ↦ Real.sqrt (1 + ε ^ 4)
  let D : ℝ → ℝ := fun ε ↦ s ε * (1 + s ε)
  let g : ℝ → ℝ := fun ε ↦
    Φ ε * (ε * (1 - ε ^ 2) / 2) +
      (3 / (4 * D ε)) * (-(ε ^ 3) / (s ε + 1) - 2 * ε - ε ^ 3)
  have hterm1 : Filter.Tendsto (fun ε : ℝ ↦ Φ ε * (ε * (1 - ε ^ 2) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ ε * (1 - ε ^ 2) / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ ε * (1 - ε ^ 2) / 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hL' : Filter.Tendsto Φ (𝓝[>] 0) (𝓝 L) := hL
    simpa only [mul_zero] using hL'.mul hmul
  have hs_lim : Filter.Tendsto s (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt s 0 := by
      refine ContinuousAt.sqrt ?_
      fun_prop
    simpa [s] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hD_lim : Filter.Tendsto D (𝓝[>] 0) (𝓝 2) := by
    have h12 : (1 : ℝ) * ((1 : ℝ) + 1) = 2 := by norm_num
    rw [← h12]
    exact hs_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hs_lim)
  have hterm2 : Filter.Tendsto
      (fun ε : ℝ ↦ (3 / (4 * D ε)) * (-(ε ^ 3) / (s ε + 1) - 2 * ε - ε ^ 3))
      (𝓝[>] 0) (𝓝 0) := by
    have hleft : Filter.Tendsto (fun ε : ℝ ↦ 3 / (4 * D ε)) (𝓝[>] 0) (𝓝 (3 / 8)) := by
      have hval : (3 : ℝ) / (4 * 2) = 3 / 8 := by norm_num
      rw [← hval]
      exact (tendsto_const_nhds (x := (3 : ℝ))).div
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hD_lim) (by norm_num)
    have hε0 : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hε3 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using hε0.pow 3
    have hright1 : Filter.Tendsto (fun ε : ℝ ↦ -(ε ^ 3) / (s ε + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hneg : Filter.Tendsto (fun ε : ℝ ↦ -(ε ^ 3)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [neg_zero] using hε3.neg
      have hden : Filter.Tendsto (fun ε : ℝ ↦ s ε + 1) (𝓝[>] 0) (𝓝 (1 + 1)) :=
        hs_lim.add (tendsto_const_nhds (x := (1 : ℝ)))
      have hdiv := hneg.div hden (by norm_num : (1 : ℝ) + 1 ≠ 0)
      rw [zero_div] at hdiv
      exact hdiv
    have hright2 : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hε0
    have hright : Filter.Tendsto
        (fun ε : ℝ ↦ -(ε ^ 3) / (s ε + 1) - 2 * ε - ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_zero] using (hright1.sub hright2).sub hε3
    simpa only [mul_zero] using hleft.mul hright
  have hg_lim : Filter.Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  refine hg_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  obtain ⟨hε_pos, hε_lt1⟩ := hε
  have hsmul : ε ^ 2 • vec3 0 0 1 = vec3 0 0 (ε ^ 2) := by simp [smul_vec3]
  have htri0 : trianglePotential 0 = 3 := by
    rw [← vec3_zero, trianglePotential_zAxis]; norm_num
  have htri_val : trianglePotential (ε ^ 2 • vec3 0 0 1) - trianglePotential 0 =
      -(3 * ε ^ 4) / D ε := by
    rw [hsmul, trianglePotential_zAxis, htri0]
    have hs_pos : 0 < s ε := Real.sqrt_pos.2 (by positivity)
    have hs_sq : s ε ^ 2 = 1 + ε ^ 4 := Real.sq_sqrt (by positivity)
    have h1ps : 0 < 1 + s ε := by linarith
    have hpow : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
    rw [hpow]
    change 3 / s ε - 3 = -(3 * ε ^ 4) / (s ε * (1 + s ε))
    field_simp [hs_pos.ne', h1ps.ne']
    nlinarith [hs_sq]
  have hax_val : axialPotentialWith ε (q ε) (ε ^ 2 • vec3 0 0 1) -
      axialPotentialWith ε (q ε) 0 = 2 * ε * q ε / (1 - ε ^ 2) := by
    rw [hsmul]
    exact axialPotentialWith_zAxis_sub_zero hε_pos hε_lt1 (q ε)
  have hΦ_eq : Φ ε = -(3 * ε ^ 4) / (D ε * ε ^ 6) + 2 * ε * q ε / ((1 - ε ^ 2) * ε ^ 6) := by
    have hsplit : (trianglePotential (ε ^ 2 • vec3 0 0 1) +
          axialPotentialWith ε (q ε) (ε ^ 2 • vec3 0 0 1)) -
        (trianglePotential 0 + axialPotentialWith ε (q ε) 0) =
        (trianglePotential (ε ^ 2 • vec3 0 0 1) - trianglePotential 0) +
          (axialPotentialWith ε (q ε) (ε ^ 2 • vec3 0 0 1) - axialPotentialWith ε (q ε) 0) := by
      ring
    simp only [Φ]
    rw [hsplit, htri_val, hax_val, add_div, div_div, div_div]
  have hs_pos : 0 < s ε := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ε ^ 2 = 1 + ε ^ 4 := Real.sq_sqrt (by positivity)
  have hsp1 : 0 < s ε + 1 := by linarith
  have hD_pos : 0 < D ε := mul_pos hs_pos (by linarith)
  have h1m2 : 1 - ε ^ 2 ≠ 0 := by nlinarith
  simp only [g]
  rw [hΦ_eq]
  change (-(3 * ε ^ 4) / (D ε * ε ^ 6) + 2 * ε * q ε / ((1 - ε ^ 2) * ε ^ 6)) *
      (ε * (1 - ε ^ 2) / 2) +
    (3 / (4 * D ε)) * (-(ε ^ 3) / (s ε + 1) - 2 * ε - ε ^ 3) =
    (q ε - (3 / 4 : ℝ) * ε ^ 3) / ε ^ 4
  have hD_eq : D ε = s ε + 1 + ε ^ 4 := by
    simp only [D]; nlinarith [hs_sq]
  field_simp [hε_pos.ne', hD_pos.ne', h1m2, hsp1.ne']
  rw [hD_eq]
  linear_combination 6 * ε ^ 3 * hs_sq

/-- Corollary of `remark_one_charge_necessity`: `q ε / ε³ → 3 / 4` as `ε → 0⁺`. -/
theorem remark_one_charge_order_three {q : ℝ → ℝ}
    (hlim : ∀ X : R3, ∃ L : ℝ,
      Filter.Tendsto
        (fun ε ↦ ((trianglePotential (ε ^ 2 • X) + axialPotentialWith ε (q ε) (ε ^ 2 • X)) -
          (trianglePotential 0 + axialPotentialWith ε (q ε) 0)) / ε ^ 6)
        (𝓝[>] 0) (𝓝 L)) :
    Filter.Tendsto (fun ε ↦ q ε / ε ^ 3) (𝓝[>] 0) (𝓝 (3 / 4 : ℝ)) := by
  have h4 := remark_one_charge_necessity hlim
  have hε0 : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Filter.Tendsto
      (fun ε : ℝ ↦ (3 / 4 : ℝ) + ε * ((q ε - (3 / 4 : ℝ) * ε ^ 3) / ε ^ 4))
      (𝓝[>] 0) (𝓝 (3 / 4 : ℝ)) := by
    simpa using tendsto_const_nhds.add (hε0.mul h4)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  field_simp [hε.ne']
  ring

/-! ### Section 4: Main Theorem 1 and Counterexample to Maxwell's Conjecture -/

private lemma neg_five_thirtytwo_mem_Ioo : (-(5 / 32 : ℝ)) ∈ Set.Ioo (-(45 / 256 : ℝ)) 0 := by
  constructor <;> norm_num

private lemma coulombPotential_fiveChargeVecWithC5_neg (ε : ℝ) :
    coulombPotential (fiveChargePos ε) (fiveChargeVecWithC5 (-(5 / 32 : ℝ)) ε) =
      fiveChargePotential ε := by
  ext x
  rw [fiveChargeVecWithC5_neg_five_thirtytwo, fiveChargePotential_eq_add, trianglePotential_def,
    axialPotential_def, coulombPotential_def, Fin.sum_univ_five, Fin.sum_univ_three]
  simp only [fiveChargePos_zero, fiveChargePos_one, fiveChargePos_two, fiveChargePos_three,
    fiveChargePos_four, fiveChargeVec_zero, fiveChargeVec_one, fiveChargeVec_two,
    fiveChargeVec_three, fiveChargeVec_four]
  ring

/-- Theorem 1 (Part 1): for all sufficiently small `ε > 0`, the five charges `fiveChargeVec ε` are
positive and the nominal potential `fiveChargePotential ε` admits at least 24 distinct
nondegenerate critical points away from the charges. -/
theorem theorem_one_part1 :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ i, 0 < fiveChargeVec ε i) ∧
      ∃ pts : Fin 24 → R3,
        Function.Injective pts ∧
        (∀ k, pts k ∉ Set.range (fiveChargePos ε)) ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint (fiveChargePotential ε) (pts k)) := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ :=
    fiveChargePotentialWithC5_exists_twentyfour_nondegenerate neg_five_thirtytwo_mem_Ioo
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨hq, pts, hinj, havoid, hnd, -⟩ := hmain ε hε hε_lt
  rw [fiveChargeVecWithC5_neg_five_thirtytwo] at hq
  rw [coulombPotential_fiveChargeVecWithC5_neg ε] at hnd
  exact ⟨hq, pts, hinj, havoid, hnd⟩

/-- Theorem 1: for all sufficiently small `ε > 0`, the five charges
`fiveChargeVec ε` are positive, `fiveChargePotential ε` has at least 24 distinct nondegenerate
critical points, and every arbitrarily small perturbation of the charge strengths contains a
positive charge vector `q` whose Coulomb potential is Morse on `(Set.range (fiveChargePos ε))ᶜ`
with finitely many critical points, at least 24 in number. -/
theorem theorem_one :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ i, 0 < fiveChargeVec ε i) ∧
      (∃ pts : Fin 24 → R3,
        Function.Injective pts ∧
        (∀ k, pts k ∉ Set.range (fiveChargePos ε)) ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint (fiveChargePotential ε) (pts k))) ∧
      (∀ δ > 0, ∃ q : Fin 5 → ℝ,
        (∀ i, |q i - fiveChargeVec ε i| < δ) ∧
        (∀ i, 0 < q i) ∧
        TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential (fiveChargePos ε) q)
          (Set.range (fiveChargePos ε))ᶜ ∧
        {x ∈ (Set.range (fiveChargePos ε))ᶜ |
          fderiv ℝ (coulombPotential (fiveChargePos ε) q) x = 0}.Finite ∧
        24 ≤ {x ∈ (Set.range (fiveChargePos ε))ᶜ |
          fderiv ℝ (coulombPotential (fiveChargePos ε) q) x = 0}.ncard) := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := remark_one_general_c5 neg_five_thirtytwo_mem_Ioo
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨hq, ⟨pts, hinj, havoid, hnd⟩, hpert⟩ := hmain ε hε hε_lt
  rw [fiveChargeVecWithC5_neg_five_thirtytwo] at hq hpert
  rw [coulombPotential_fiveChargeVecWithC5_neg ε] at hnd
  exact ⟨hq, ⟨pts, hinj, havoid, hnd⟩, hpert⟩

/-- Disproof of Maxwell's conjecture for `n = 5`: there exist 5 distinct point charges in `ℝ³` with
positive strengths whose Coulomb potential is Morse on the complement of the charges and has
finitely many critical points, strictly exceeding `(5 - 1)² = 16` (in fact at least `24`). -/
theorem maxwell_conjecture_counterexample :
    ∃ (a : Fin 5 → R3) (q : Fin 5 → ℝ),
      Function.Injective a ∧
      (∀ i, 0 < q i) ∧
      TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential a q) (Set.range a)ᶜ ∧
      {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.Finite ∧
      (5 - 1) ^ 2 < {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.ncard ∧
      24 ≤ {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.ncard := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := theorem_one
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_lt : ε < ε₀ := half_lt_self hε₀_pos
  obtain ⟨-, -, hpert⟩ := hmain ε hε_pos hε_lt
  obtain ⟨q, -, hq_pos, hmorse, hfin, hcard⟩ := hpert 1 zero_lt_one
  exact ⟨fiveChargePos ε, q, fiveChargePos_injective hε_pos.ne', hq_pos, hmorse, hfin,
    by omega, hcard⟩

/-! ### Section 5: Remark 2 (Morse Indices and Euler Characteristic Relation) -/

/-- Remark 2 (triangle configuration): `trianglePotential` has exactly `1` critical point of Morse
index `1` (the origin) and `3` critical points of Morse index `2` (the three edge equilibria),
satisfying the Euler characteristic identity `m₀ - m₁ + m₂ - m₃ = 1 - 1 + 3 - 3 = 0`. -/
theorem remark_two_triangle_morse_indices :
    {x ∈ triangleDomain |
      fderiv ℝ trianglePotential x = 0 ∧ TauCeti.morseIndex trianglePotential x = 1}.ncard = 1 ∧
    {x ∈ triangleDomain |
      fderiv ℝ trianglePotential x = 0 ∧ TauCeti.morseIndex trianglePotential x = 2}.ncard = 3 ∧
    (1 : ℤ) -
      ({x ∈ triangleDomain |
        fderiv ℝ trianglePotential x = 0 ∧
          TauCeti.morseIndex trianglePotential x = 1}.ncard : ℤ) +
      ({x ∈ triangleDomain |
        fderiv ℝ trianglePotential x = 0 ∧
          TauCeti.morseIndex trianglePotential x = 2}.ncard : ℤ) - 3 = 0 := by
  have hset1 :
      {x ∈ triangleDomain |
        fderiv ℝ trianglePotential x = 0 ∧ TauCeti.morseIndex trianglePotential x = 1} = {0} := by
    ext x
    constructor
    · rintro ⟨hx, hcrit, hmi⟩
      have hmem : x ∈ ({0} ∪ Set.range triEdgePt : Set R3) := by
        rw [← trianglePotential_criticalPoints_eq]
        exact ⟨hx, hcrit⟩
      rcases hmem with rfl | ⟨k, rfl⟩
      · rfl
      · rw [triEdgePt_morseIndex k] at hmi
        omega
    · rintro rfl
      exact ⟨zero_mem_triangleDomain, fderiv_trianglePotential_zero,
        trianglePotential_morseIndex_zero⟩
  have hset2 :
      {x ∈ triangleDomain |
        fderiv ℝ trianglePotential x = 0 ∧ TauCeti.morseIndex trianglePotential x = 2} =
      Set.range triEdgePt := by
    ext x
    constructor
    · rintro ⟨hx, hcrit, hmi⟩
      have hmem : x ∈ ({0} ∪ Set.range triEdgePt : Set R3) := by
        rw [← trianglePotential_criticalPoints_eq]
        exact ⟨hx, hcrit⟩
      rcases hmem with rfl | ⟨k, rfl⟩
      · rw [trianglePotential_morseIndex_zero] at hmi
        omega
      · exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨triEdgePt_mem_domain k, fderiv_trianglePotential_triEdgePt k,
        triEdgePt_morseIndex k⟩
  have h1 : {x ∈ triangleDomain |
      fderiv ℝ trianglePotential x = 0 ∧ TauCeti.morseIndex trianglePotential x = 1}.ncard = 1 := by
    rw [hset1, Set.ncard_singleton]
  have h2 : {x ∈ triangleDomain |
      fderiv ℝ trianglePotential x = 0 ∧ TauCeti.morseIndex trianglePotential x = 2}.ncard = 3 := by
    rw [hset2, Set.ncard_range_of_injective triEdgePt_injective, Nat.card_fin]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

private def indexOneIdx : Fin 10 → Fin 24 :=
  ![0, 3, 4, 5, 15, 16, 17, 18, 19, 20]

private def indexTwoIdx : Fin 14 → Fin 24 :=
  ![1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23]

private lemma indexOneIdx_injective : Function.Injective indexOneIdx := by decide

private lemma indexTwoIdx_injective : Function.Injective indexTwoIdx := by decide

private lemma indexOneIdx_cond (i : Fin 10) :
    (indexOneIdx i).val = 0 ∨ (3 ≤ (indexOneIdx i).val ∧ (indexOneIdx i).val < 6) ∨
      (15 ≤ (indexOneIdx i).val ∧ (indexOneIdx i).val < 21) := by
  revert i; decide

private lemma indexTwoIdx_not_cond (j : Fin 14) :
    ¬ ((indexTwoIdx j).val = 0 ∨ (3 ≤ (indexTwoIdx j).val ∧ (indexTwoIdx j).val < 6) ∨
      (15 ≤ (indexTwoIdx j).val ∧ (indexTwoIdx j).val < 21)) := by
  revert j; decide

/-- Remark 2 (five-charge configuration): for all sufficiently small `ε > 0`,
`fiveChargePotential ε` admits at least `10` distinct nondegenerate critical points of Morse
index `1` and `14` distinct nondegenerate critical points of Morse index `2`, consistent with the
Euler characteristic relation `m₀ - m₁ + m₂ - m₃ = 1 - 10 + 14 - 5 = 0`. -/
theorem remark_two_fiveCharge_morse_indices :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∃ pts₁ : Fin 10 → R3,
        Function.Injective pts₁ ∧
        (∀ i, pts₁ i ∉ Set.range (fiveChargePos ε)) ∧
        (∀ i, TauCeti.IsNondegenerateCriticalPoint (fiveChargePotential ε) (pts₁ i)) ∧
        (∀ i, TauCeti.morseIndex (fiveChargePotential ε) (pts₁ i) = 1)) ∧
      (∃ pts₂ : Fin 14 → R3,
        Function.Injective pts₂ ∧
        (∀ j, pts₂ j ∉ Set.range (fiveChargePos ε)) ∧
        (∀ j, TauCeti.IsNondegenerateCriticalPoint (fiveChargePotential ε) (pts₂ j)) ∧
        (∀ j, TauCeti.morseIndex (fiveChargePotential ε) (pts₂ j) = 2)) ∧
      (1 : ℤ) - 10 + 14 - 5 = 0 := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ :=
    fiveChargePotentialWithC5_exists_twentyfour_nondegenerate neg_five_thirtytwo_mem_Ioo
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨-, pts, hinj, havoid, hnd, hmi⟩ := hmain ε hε hε_lt
  rw [coulombPotential_fiveChargeVecWithC5_neg ε] at hnd hmi
  refine ⟨⟨fun i ↦ pts (indexOneIdx i), hinj.comp indexOneIdx_injective,
      fun i ↦ havoid _, fun i ↦ hnd _, fun i ↦ ?_⟩,
    ⟨fun j ↦ pts (indexTwoIdx j), hinj.comp indexTwoIdx_injective,
      fun j ↦ havoid _, fun j ↦ hnd _, fun j ↦ ?_⟩,
    by norm_num⟩
  · rw [hmi (indexOneIdx i), ite_eq_left_iff.2 (fun h ↦ absurd (indexOneIdx_cond i) h)]
  · rw [hmi (indexTwoIdx j), ite_eq_right_iff.2 (fun h ↦ absurd h (indexTwoIdx_not_cond j))]

end Papers.arxiv_2607_27197
