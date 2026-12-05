module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06704.BianchiIntegrability
public import Papers.arxiv_2605_06704.LocalIntegration

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Frobenius Curvatures and Sufficiency of Theorems 3.1 and 3.2

This module establishes the sufficiency directions (`theorem_3_1_sufficient` and
`theorem_3_2_sufficient`) of Section 3 (`Theorem 3.1`, `Theorem 3.2`) in Abuloha, Aloqeili,
Al-Dweik, and Mahomed (`arXiv:2605.06704v1`) via local Poincaré integration, scalar submersion
factorization, Riccati integration, and local Frobenius integration on open balls in `Jet2`:

1. **Five-symmetry sufficiency (`theorem_3_1_sufficient`)**: given smooth $f$ on an open set `U`
   satisfying the Cartan invariant conditions `(3.1)`–`(3.2)` (`SatisfiesTheorem31InvariantsOn`),
   integrates $a_1$, $\varphi$, and the involutive Pfaffian system for $(\psi, \chi, \eta)$, factors
   through `projJet1`, and invokes `prop41_construct_contact_equiv` to construct a local contact
   equivalence to `canonicalL51 s`.
2. **Four-symmetry sufficiency (`theorem_3_2_sufficient`)**: given smooth $f$ on an open set `U`
   satisfying the Cartan invariant conditions `(3.1)`–`(3.2)` (`SatisfiesTheorem32InvariantsOn`),
   factors $K = \kappa(\tilde{\varphi})$ along the closed 1-form $-\theta_0^4$, solves the Riccati
   auxiliary system for $(H, b, \varphi, \bar{a})$, integrates $a_1$ and the involutive Pfaffian
   system for $(\psi, \chi, \eta)$, invokes `prop42_construct_contact_equiv`, and verifies
   smoothness and admissibility (`IsAdmissibleL41Coeff`) of $\bar{a}$.

## Main declarations

- `Papers.arxiv_2605_06704.theorem_3_1_sufficient`
- `Papers.arxiv_2605_06704.theorem_3_2_sufficient`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 3 (`Theorem 3.1`, and `Theorem 3.2`), Section 4
  (`Proposition 4.1`, `Proposition 4.2`, equations `(4.3)`–`(4.19)`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Common smoothness, coframe evaluation, and closed-form integration helpers -/

private lemma fin1_const_eq_vec (v : Jet2) : (fun _ : Fin 1 ↦ v) = ![v] := by
  ext i; fin_cases i; rfl

private lemma diffAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Set E} (hB : IsOpen B)
    {g : E → F} (hg : ContDiffOn ℝ ∞ g B) {z : E} (hz : z ∈ B) :
    DifferentiableAt ℝ g z :=
  (hg.contDiffAt (hB.mem_nhds hz)).differentiableAt (by decide)

private lemma contDiffOn_oneForm_eval {B : Set Jet2}
    {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} (hθ : ContDiffOn ℝ ∞ θ B) (v : Jet2) :
    ContDiffOn ℝ ∞ (fun y ↦ θ y ![v]) B := by
  let L0 := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Jet2) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ev : (Jet2 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp L0
  have heq : (fun y ↦ θ y ![v]) = ev ∘ θ := by
    funext y; rw [← fin1_const_eq_vec v]; rfl
  rw [heq]
  exact ev.contDiff.comp_contDiffOn hθ

private lemma contDiffOn_prod_fst {B : Set Jet2} {d : ℕ} {g : Jet2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g B) :
    ContDiffOn ℝ ∞ (fun p : Jet2 × (Fin d → ℝ) ↦ g p.1) (B ×ˢ Set.univ) :=
  hg.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)

private lemma contDiffOn_prod_snd_coord {B : Set Jet2} {d : ℕ} (i : Fin d) :
    ContDiffOn ℝ ∞ (fun p : Jet2 × (Fin d → ℝ) ↦ p.2 i) (B ×ˢ Set.univ) :=
  ((contDiff_pi.mp contDiff_id i).comp contDiff_snd).contDiffOn

private lemma contDiffOn_coframeForms {B : Set Jet2} (hB : IsOpen B) {f : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f B) (hi3 : ∀ z ∈ B, invI3 f z ≠ 0) :
    ContDiffOn ℝ ∞ (baseTheta1 f) B ∧ ContDiffOn ℝ ∞ (baseTheta2 f) B ∧
    ContDiffOn ℝ ∞ (baseTheta3 f) B ∧ ContDiffOn ℝ ∞ (baseTheta4 f) B ∧
    ContDiffOn ℝ ∞ (basePi0 f) B := by
  have hcf : ∀ z ∈ B,
      ContDiffAt ℝ ∞ (baseTheta1 f) z ∧ ContDiffAt ℝ ∞ (baseTheta2 f) z ∧
      ContDiffAt ℝ ∞ (baseTheta3 f) z ∧ ContDiffAt ℝ ∞ (baseTheta4 f) z ∧
      ContDiffAt ℝ ∞ (basePi0 f) z :=
    fun z hz ↦ contDiffAt_baseTheta_and_pi0 (hf.contDiffAt (hB.mem_nhds hz)) (hi3 z hz)
  exact ⟨fun z hz ↦ (hcf z hz).1.contDiffWithinAt,
    fun z hz ↦ (hcf z hz).2.1.contDiffWithinAt,
    fun z hz ↦ (hcf z hz).2.2.1.contDiffWithinAt,
    fun z hz ↦ (hcf z hz).2.2.2.1.contDiffWithinAt,
    fun z hz ↦ (hcf z hz).2.2.2.2.contDiffWithinAt⟩

private lemma closed_pi0_theta4_of_vanish {U B : Set Jet2} (hB : IsOpen B) (hB_sub : B ⊆ U)
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hi3 : ∀ z ∈ U, invI3 f z ≠ 0) (hi6 : ∀ z ∈ U, invI6 f z = 0)
    (hi8 : ∀ z ∈ U, invI8 f z = 0) (hi10 : ∀ z ∈ U, invI10 f z = 0)
    (hi11 : ∀ z ∈ U, invI11 f z = 0) (hi12 : ∀ z ∈ U, invI12 f z = 0) :
    ∀ z ∈ B, extDeriv (basePi0 f) z = 0 ∧ extDeriv (baseTheta4 f) z = 0 := by
  intro z hz
  have hfz : ContDiffAt ℝ ∞ f z := hf.contDiffAt (mem_nhds_iff.mpr ⟨B, hB_sub, hB, hz⟩)
  have hzU : z ∈ U := hB_sub hz
  have ev0 {g : Jet2 → ℝ} (hg : ∀ y ∈ U, g y = 0) : g =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem (hB.mem_nhds hz) fun y hy ↦ hg y (hB_sub hy)
  exact ⟨(bianchi_integrability_of_invariants hfz (hi3 z hzU)
    (ev0 hi6) (ev0 hi8) (ev0 hi10) (ev0 hi11) (ev0 hi12)).1,
    extDeriv_baseTheta4 hfz (hi3 z hzU) (ev0 hi6) (ev0 hi8) (hi10 z hzU) (hi11 z hzU)⟩

private lemma extDeriv_neg_oneForm {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} (z : Jet2) :
    extDeriv (fun y ↦ -θ y) z = -extDeriv θ z := by
  have heq : (fun y ↦ -θ y) = (-1 : ℝ) • θ := by ext y; simp
  rw [heq, TauCeti.extDeriv_smul_field]
  simp

private lemma exists_potential_of_closed_oneForm {z₀ : Jet2} {r : ℝ}
    {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (Metric.ball z₀ r))
    (hclosed : ∀ z ∈ Metric.ball z₀ r, extDeriv θ z = 0) :
    ∃ φ : Jet2 → ℝ,
      ContDiffOn ℝ ∞ φ (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ k : Fin 4, jet2Partial k φ z = θ z ![Pi.single k 1] := by
  let C : Fin 4 → Jet2 → ℝ := fun k y ↦ θ y ![Pi.single k 1]
  have hC : ∀ k : Fin 4, ContDiffOn ℝ ∞ (C k) (Metric.ball z₀ r) :=
    fun k ↦ contDiffOn_oneForm_eval hθ (Pi.single k 1)
  have hcurl : ∀ z ∈ Metric.ball z₀ r, ∀ i j : Fin 4,
      jet2Partial j (C i) z = jet2Partial i (C j) z :=
    fun z hz i j ↦ jet2Partial_commute_of_extDeriv_eq_zero
      (diffAt_of_contDiffOn Metric.isOpen_ball hθ hz) (hclosed z hz) j i
  obtain ⟨hsm, _, hpart⟩ := exists_potential_of_closed_ball hC hcurl
  exact ⟨poincareIntegral z₀ C, hsm, hpart⟩

private lemma exists_pos_scalar_of_closed_oneForm {z₀ : Jet2} {r : ℝ}
    {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (Metric.ball z₀ r))
    (hclosed : ∀ z ∈ Metric.ball z₀ r, extDeriv θ z = 0) :
    ∃ a₁ : Jet2 → ℝ,
      ContDiffOn ℝ ∞ a₁ (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, 0 < a₁ z) ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ k : Fin 4, jet2Partial k a₁ z = θ z ![Pi.single k 1] * a₁ z := by
  let C : Fin 4 → Jet2 → ℝ := fun k y ↦ θ y ![Pi.single k 1]
  have hC : ∀ k : Fin 4, ContDiffOn ℝ ∞ (C k) (Metric.ball z₀ r) :=
    fun k ↦ contDiffOn_oneForm_eval hθ (Pi.single k 1)
  have hcurl : ∀ z ∈ Metric.ball z₀ r, ∀ i j : Fin 4,
      jet2Partial j (C i) z = jet2Partial i (C j) z :=
    fun z hz i j ↦ jet2Partial_commute_of_extDeriv_eq_zero
      (diffAt_of_contDiffOn Metric.isOpen_ball hθ hz) (hclosed z hz) j i
  exact exists_pos_scalar_pfaffian_of_closed_ball hC hcurl

private lemma coframeDeriv_of_combo {f g : Jet2 → ℝ} {z : Jet2} (hg : DifferentiableAt ℝ g z)
    (c₁ c₂ c₃ c₄ c₀ : ℝ)
    (hpart : ∀ k : Fin 4, jet2Partial k g z =
      c₁ * baseTheta1 f z ![Pi.single k 1] + c₂ * baseTheta2 f z ![Pi.single k 1] +
      c₃ * baseTheta3 f z ![Pi.single k 1] + c₄ * baseTheta4 f z ![Pi.single k 1] +
      c₀ * basePi0 f z ![Pi.single k 1]) :
    (∀ v : Jet2, fderiv ℝ g z v =
      c₁ * baseTheta1 f z ![v] + c₂ * baseTheta2 f z ![v] +
      c₃ * baseTheta3 f z ![v] + c₄ * baseTheta4 f z ![v] +
      c₀ * basePi0 f z ![v]) ∧
    partialU g z = c₁ + c₂ * invI5 f z +
      c₃ * (invI5 f z ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) +
      c₄ * invI7 f z + c₀ * invQ f z ∧
    partialP g z = c₂ * (1 / invJ3 f z) +
      c₃ * (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) +
      c₄ * invI4 f z + c₀ * (invI7 f z / invJ3 f z - invI4 f z * invI5 f z) ∧
    partialQ g z = c₃ * (1 / invJ3 f z ^ 2) ∧
    totalDeriv f g z = c₄ * invJ3 f z + c₀ * (-invI5 f z * invJ3 f z) := by
  let a0 := c₁ + c₂ * invI5 f z +
    c₃ * (invI5 f z ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) + c₄ * invI7 f z + c₀ * invQ f z
  let a1 := c₂ * (1 / invJ3 f z) +
    c₃ * (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) +
    c₄ * invI4 f z + c₀ * (invI7 f z / invJ3 f z - invI4 f z * invI5 f z)
  let a2 := c₃ * (1 / invJ3 f z ^ 2)
  let a3 := c₄ * invJ3 f z + c₀ * (-invI5 f z * invJ3 f z)
  let A : Fin 4 → Jet2 → ℝ := ![fun _ ↦ a0, fun _ ↦ a1, fun _ ↦ a2, fun _ ↦ a3]
  have heq : ∀ v : Jet2,
      c₁ * baseTheta1 f z ![v] + c₂ * baseTheta2 f z ![v] +
      c₃ * baseTheta3 f z ![v] + c₄ * baseTheta4 f z ![v] +
      c₀ * basePi0 f z ![v] = omegaForm f A z ![v] := by
    intro v
    rw [← fin1_const_eq_vec v]
    simp only [A, a0, a1, a2, a3, baseTheta1_def, baseTheta2_def, baseTheta3_def, baseTheta4_def,
      basePi0_def, omegaForm_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.one_apply, Pi.zero_apply]
    ring
  obtain ⟨hfd, hu, hp, hq, htd⟩ := coframeDeriv_of_jet2Partial_eq_omegaForm (f := f) (A := A) hg
    fun k ↦ (hpart k).trans (heq (Pi.single k 1))
  exact ⟨fun v ↦ (hfd v).trans (heq v).symm, hu, hp, hq, htd⟩

private lemma integrate_neg_theta4 {U : Set Jet2} {z₀ : Jet2} {r : ℝ}
    (hB_sub : Metric.ball z₀ r ⊆ U) {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball z₀ r))
    (hi3 : ∀ z ∈ U, invI3 f z ≠ 0)
    (hclosed : ∀ z ∈ Metric.ball z₀ r, extDeriv (baseTheta4 f) z = 0) :
    ∃ φ : Jet2 → ℝ,
      ContDiffOn ℝ ∞ φ (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r,
        (∀ v : Jet2, fderiv ℝ φ z v = -baseTheta4 f z ![v]) ∧
        totalDeriv f φ z = -invJ3 f z ∧ partialU φ z = -invI7 f z ∧
        partialP φ z = -invI4 f z ∧ partialQ φ z = 0 := by
  obtain ⟨_, _, _, ht4, _⟩ := contDiffOn_coframeForms Metric.isOpen_ball hf
    (fun z hz ↦ hi3 z (hB_sub hz))
  have hclosed_neg : ∀ z ∈ Metric.ball z₀ r, extDeriv (fun y ↦ -baseTheta4 f y) z = 0 := by
    intro z hz; rw [extDeriv_neg_oneForm, hclosed z hz, neg_zero]
  obtain ⟨φ, hφ_sm, hφ_part⟩ := exists_potential_of_closed_oneForm ht4.neg hclosed_neg
  refine ⟨φ, hφ_sm, fun z hz ↦ ?_⟩
  have hd := diffAt_of_contDiffOn Metric.isOpen_ball hφ_sm hz
  obtain ⟨hfd, hu, hp, hq, htd⟩ := coframeDeriv_of_combo (f := f) hd 0 0 0 (-1) 0 fun k ↦ by
    have hk := hφ_part z hz k
    change jet2Partial k φ z = -(baseTheta4 f z ![Pi.single k 1]) at hk
    rw [hk]; ring
  exact ⟨fun v ↦ by rw [hfd v]; ring, by rw [htd]; ring, by rw [hu]; ring,
    by rw [hp]; ring, by rw [hq]; ring⟩

private lemma integrate_a1_of_H {U : Set Jet2} {z₀ : Jet2} {r : ℝ} (hB_sub : Metric.ball z₀ r ⊆ U)
    {f H : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball z₀ r))
    (hH : ContDiffOn ℝ ∞ H (Metric.ball z₀ r)) (hi3 : ∀ z ∈ U, invI3 f z ≠ 0)
    (hcl_pi : ∀ z ∈ Metric.ball z₀ r, extDeriv (basePi0 f) z = 0)
    (hcl_H : ∀ z ∈ Metric.ball z₀ r, extDeriv (fun y ↦ H y • baseTheta4 f y) z = 0) :
    ∃ a₁ : Jet2 → ℝ,
      ContDiffOn ℝ ∞ a₁ (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r,
        0 < a₁ z ∧
        (∀ v : Jet2, fderiv ℝ a₁ z v = a₁ z * (H z * baseTheta4 f z ![v] - basePi0 f z ![v])) ∧
        totalDeriv f a₁ z = invJ3 f z * (H z + invI5 f z) * a₁ z ∧
        partialU a₁ z = (H z * invI7 f z - invQ f z) * a₁ z ∧
        partialP a₁ z = (invI4 f z * (H z + invI5 f z) - invI7 f z / invJ3 f z) * a₁ z ∧
        partialQ a₁ z = 0 := by
  obtain ⟨_, _, _, ht4, hpi⟩ := contDiffOn_coframeForms Metric.isOpen_ball hf
    (fun z hz ↦ hi3 z (hB_sub hz))
  let θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ := fun y ↦ H y • baseTheta4 f y - basePi0 f y
  have hθ_sm : ContDiffOn ℝ ∞ θ (Metric.ball z₀ r) := (hH.smul ht4).sub hpi
  have hθ_cl : ∀ z ∈ Metric.ball z₀ r, extDeriv θ z = 0 := by
    intro z hz
    have hH_d := diffAt_of_contDiffOn Metric.isOpen_ball hH hz
    have ht4_d := diffAt_of_contDiffOn Metric.isOpen_ball ht4 hz
    have hpi_d := diffAt_of_contDiffOn Metric.isOpen_ball hpi hz
    have hH_cl : extDeriv (H • baseTheta4 f) z = 0 := hcl_H z hz
    change extDeriv (H • baseTheta4 f - basePi0 f) z = 0
    rw [TauCeti.extDeriv_sub (hH_d.smul ht4_d) hpi_d, hH_cl, hcl_pi z hz, sub_zero]
  obtain ⟨a₁, ha₁_sm, ha₁_pos, ha₁_part⟩ := exists_pos_scalar_of_closed_oneForm hθ_sm hθ_cl
  refine ⟨a₁, ha₁_sm, fun z hz ↦ ?_⟩
  have hd := diffAt_of_contDiffOn Metric.isOpen_ball ha₁_sm hz
  obtain ⟨hfd, hu, hp, hq, htd⟩ := coframeDeriv_of_combo (f := f) hd 0 0 0 (H z * a₁ z) (-a₁ z)
    fun k ↦ by
      have hk := ha₁_part z hz k
      change jet2Partial k a₁ z =
        (H z * baseTheta4 f z ![Pi.single k 1] - basePi0 f z ![Pi.single k 1]) * a₁ z at hk
      rw [hk]; ring
  exact ⟨ha₁_pos z hz, fun v ↦ by rw [hfd v]; ring, by rw [htd]; ring,
    by rw [hu]; ring, by rw [hp]; ring, by rw [hq]; ring⟩

/-! ### 2. Frobenius curvature, exterior derivative, and factorization helpers -/

private lemma jet2Partial_sub_eq_extDeriv {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hθ : DifferentiableAt ℝ θ z) (j k : Fin 4) :
    jet2Partial j (fun w ↦ θ w ![Pi.single k 1]) z -
      jet2Partial k (fun w ↦ θ w ![Pi.single j 1]) z =
      extDeriv θ z ![Pi.single j 1, Pi.single k 1] := by
  have hfn (a : Jet2) : (fun y ↦ θ y ![a]) = fun y ↦ θ y (fun _ ↦ a) := by
    funext y; rw [← fin1_const_eq_vec]
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hθ,
    ← hfn (Pi.single k (1 : ℝ)), ← hfn (Pi.single j (1 : ℝ)),
    ← jet2Partial_eq_fderiv_pt (by simpa only [hfn] using
      hθ.continuousAlternatingMap_apply_const (fun _ ↦ Pi.single k 1)) j,
    ← jet2Partial_eq_fderiv_pt (by simpa only [hfn] using
      hθ.continuousAlternatingMap_apply_const (fun _ ↦ Pi.single j 1)) k]

private lemma frob_curv_comp {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hθ : DifferentiableAt ℝ θ z) (j k : Fin 4) {dj dk : ℝ}
    (hid : extDeriv θ z ![Pi.single j 1, Pi.single k 1] + dj - dk = 0) :
    jet2Partial j (fun w ↦ θ w ![Pi.single k 1]) z + dj =
      jet2Partial k (fun w ↦ θ w ![Pi.single j 1]) z + dk := by
  have hsub := jet2Partial_sub_eq_extDeriv hθ j k
  linear_combination hsub + hid

private lemma fderiv_fin3_affine (c0 c1 c2 : ℝ)
    (l0 l1 l2 : (Fin 3 → ℝ) →L[ℝ] ℝ) (y v : Fin 3 → ℝ) :
    fderiv ℝ (fun u : Fin 3 → ℝ ↦ ![c0 + l0 u, c1 + l1 u, c2 + l2 u]) y v =
      ![l0 v, l1 v, l2 v] := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![l0, l1, l2]
  have heq : (fun u : Fin 3 → ℝ ↦ ![c0 + l0 u, c1 + l1 u, c2 + l2 u]) =
      fun u ↦ ![c0, c1, c2] + L u := by
    ext u i; fin_cases i <;> simp [L]
  rw [heq, (L.hasFDerivAt.const_add ![c0, c1, c2]).fderiv]
  ext i; fin_cases i <;> simp [L]

private lemma fderiv_theta_pi_mul {f u w : Jet2 → ℝ} {z : Jet2}
    (hu : DifferentiableAt ℝ u z) (hw : DifferentiableAt ℝ w z) {m₄ m₀ n₄ n₀ : ℝ}
    (hfu : ∀ v : Jet2, fderiv ℝ u z v = m₄ * baseTheta4 f z ![v] + m₀ * basePi0 f z ![v])
    (hfw : ∀ v : Jet2, fderiv ℝ w z v = n₄ * baseTheta4 f z ![v] + n₀ * basePi0 f z ![v])
    (v : Jet2) :
    fderiv ℝ (fun y ↦ u y * w y) z v =
      (m₄ * w z + u z * n₄) * baseTheta4 f z ![v] +
      (m₀ * w z + u z * n₀) * basePi0 f z ![v] := by
  rw [(hu.hasFDerivAt.fun_mul hw.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hfu v, hfw v]
  ring

private lemma extDeriv_smul_baseTheta4_eq_zero {f c : Jet2 → ℝ} {z : Jet2}
    (hc : DifferentiableAt ℝ c z) (ht4 : DifferentiableAt ℝ (baseTheta4 f) z)
    (hclosed4 : extDeriv (baseTheta4 f) z = 0)
    {m : ℝ} (hfc : ∀ v : Jet2, fderiv ℝ c z v = m * baseTheta4 f z ![v]) (v w : Jet2) :
    extDeriv (fun y ↦ c y • baseTheta4 f y) z ![v, w] = 0 := by
  rw [extDeriv_smul_oneForm_apply hc ht4 v w, hfc v, hfc w, hclosed4]
  change (m * baseTheta4 f z ![v] * baseTheta4 f z ![w] -
    m * baseTheta4 f z ![w] * baseTheta4 f z ![v]) + c z * 0 = 0
  ring

private lemma extDeriv_scalar_smul_theta1 {f c : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0)
    (hc : DifferentiableAt ℝ c z) (ht1 : DifferentiableAt ℝ (baseTheta1 f) z)
    {m₄ : ℝ} (hfc : ∀ v : Jet2, fderiv ℝ c z v = m₄ * baseTheta4 f z ![v] + -c z * basePi0 f z ![v])
    (v w : Jet2) :
    extDeriv (fun y ↦ c y • baseTheta1 f y) z ![v, w] =
      -m₄ * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
        c z * wedge11 (baseTheta2 f z) (baseTheta4 f z) v w := by
  rw [extDeriv_smul_oneForm_apply hc ht1 v w, hfc v, hfc w, extDeriv_baseTheta1 hf hi3]
  simp only [wedge11_def, fin1_const_eq_vec]
  ring

private lemma extDeriv_scalar_smul_theta2 {f c : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0)
    (hc : DifferentiableAt ℝ c z) (ht2 : DifferentiableAt ℝ (baseTheta2 f) z)
    {m₄ : ℝ} (hfc : ∀ v : Jet2, fderiv ℝ c z v = m₄ * baseTheta4 f z ![v] + -c z * basePi0 f z ![v])
    (v w : Jet2) :
    extDeriv (fun y ↦ c y • baseTheta2 f y) z ![v, w] =
      -m₄ * wedge11 (baseTheta2 f z) (baseTheta4 f z) v w -
        c z * (invK f z / 2) * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
        c z * wedge11 (baseTheta3 f z) (baseTheta4 f z) v w := by
  rw [extDeriv_smul_oneForm_apply hc ht2 v w, hfc v, hfc w, extDeriv_baseTheta2 hf hi3]
  simp only [wedge11_def, fin1_const_eq_vec]
  ring

private lemma extDeriv_scalar_smul_theta3 {f c : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0)
    (hi6 : invI6 f =ᶠ[𝓝 z] 0) (hi12 : invI12 f z = 0)
    (hc : DifferentiableAt ℝ c z) (ht3 : DifferentiableAt ℝ (baseTheta3 f) z)
    {m₄ : ℝ} (hfc : ∀ v : Jet2, fderiv ℝ c z v = m₄ * baseTheta4 f z ![v] + -c z * basePi0 f z ![v])
    (v w : Jet2) :
    extDeriv (fun y ↦ c y • baseTheta3 f y) z ![v, w] =
      -m₄ * wedge11 (baseTheta3 f z) (baseTheta4 f z) v w +
        c z * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
        c z * (invK f z / 2) * wedge11 (baseTheta2 f z) (baseTheta4 f z) v w := by
  rw [extDeriv_smul_oneForm_apply hc ht3 v w, hfc v, hfc w, extDeriv_baseTheta3 hf hi3 hi6 hi12]
  simp only [wedge11_def, fin1_const_eq_vec]
  ring

private lemma partialX_psi_of_coframe {f : Jet2 → ℝ} (φ ψ χ : Jet2 → ℝ) (a₁v c : ℝ) {z : Jet2}
    (hqφ : partialQ φ z = 0) (hqψ : partialQ ψ z = 0)
    (hu : partialU ψ z - χ z * partialU φ z = a₁v)
    (hp : partialP ψ z - χ z * partialP φ z = 0)
    (htdφ : totalDeriv f φ z = c) (htdψ : totalDeriv f ψ z = χ z * c) :
    partialX ψ z = χ z * partialX φ z - pCoord z * a₁v := by
  rw [totalDeriv_def, hqψ] at htdψ
  rw [totalDeriv_def, hqφ] at htdφ
  linear_combination htdψ - χ z * htdφ - pCoord z * hu - qCoord z * hp

private lemma projJet1_congr_on_ball {z₀ : Jet2} {r : ℝ} (hr : 0 < r)
    {f g : Jet2 → ℝ} (hg : ContDiffOn ℝ ∞ g (Metric.ball z₀ r))
    (hq : ∀ z ∈ Metric.ball z₀ r, partialQ g z = 0) :
    ∃ (U₁ : Set Jet1) (g₀ : Jet1 → ℝ),
      IsOpen U₁ ∧ ContDiffOn ℝ ∞ g₀ U₁ ∧
      (∀ z ∈ Metric.ball z₀ (r / 2), projJet1 z ∈ U₁) ∧
      ContDiffOn ℝ ∞ (fun y ↦ g₀ (projJet1 y)) (Metric.ball z₀ (r / 2)) ∧
      (∀ z ∈ Metric.ball z₀ (r / 2),
        g₀ (projJet1 z) = g z ∧
        partialX (fun y ↦ g₀ (projJet1 y)) z = partialX g z ∧
        partialU (fun y ↦ g₀ (projJet1 y)) z = partialU g z ∧
        partialP (fun y ↦ g₀ (projJet1 y)) z = partialP g z ∧
        partialQ (fun y ↦ g₀ (projJet1 y)) z = partialQ g z ∧
        totalDeriv f (fun y ↦ g₀ (projJet1 y)) z = totalDeriv f g z) := by
  obtain ⟨U₁, g₀, hU₁, hg₀, hproj, heq⟩ := factor_through_projJet1_of_partialQ_zero hr hg hq
  let V := Metric.ball z₀ (r / 2)
  have hsm : ContDiffOn ℝ ∞ (fun y ↦ g₀ (projJet1 y)) V :=
    (hg.mono (Metric.ball_subset_ball (half_le_self hr.le))).congr fun y hy ↦ (heq y hy).symm
  refine ⟨U₁, g₀, hU₁, hg₀, hproj, hsm, fun z hz ↦ ?_⟩
  have hev : (fun y ↦ g₀ (projJet1 y)) =ᶠ[𝓝 z] g :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦ (heq y hy).symm
  exact ⟨(heq z hz).symm,
    jet2Partial_congr_nhds_jet (i := 0) hev, jet2Partial_congr_nhds_jet (i := 1) hev,
    jet2Partial_congr_nhds_jet (i := 2) hev, jet2Partial_congr_nhds_jet (i := 3) hev,
    totalDeriv_congr_nhds hev⟩

/-! ### 3. Sufficiency of Theorem 3.1 (`L_{5;1}`) -/

private lemma thm31_step3_frob {U : Set Jet2} {z₀ : Jet2} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball z₀ r ⊆ U) {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {s : ℝ}
    (hinv : SatisfiesTheorem31InvariantsOn U f s)
    {a₁ φ : Jet2 → ℝ} (ha₁ : ContDiffOn ℝ ∞ a₁ (Metric.ball z₀ r))
    (ha₁_fd : ∀ z ∈ Metric.ball z₀ r, ∀ v : Jet2, fderiv ℝ a₁ z v = -a₁ z * basePi0 f z ![v])
    (hφ_eq : ∀ z ∈ Metric.ball z₀ r,
      totalDeriv f φ z = -invJ3 f z ∧ partialU φ z = -invI7 f z ∧
      partialP φ z = -invI4 f z ∧ partialQ φ z = 0) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ ψ χ η : Jet2 → ℝ,
      ContDiffOn ℝ ∞ ψ (Metric.ball z₀ r') ∧ ContDiffOn ℝ ∞ χ (Metric.ball z₀ r') ∧
      ContDiffOn ℝ ∞ η (Metric.ball z₀ r') ∧
      ∀ z ∈ Metric.ball z₀ r',
        partialQ ψ z = 0 ∧ partialQ χ z = 0 ∧
        χ z = totalDeriv f ψ z / totalDeriv f φ z ∧
        η z = totalDeriv f χ z / totalDeriv f φ z ∧
        let fbar := s * χ z + ψ z
        totalDeriv f η z = -invJ3 f z * fbar ∧
        partialU η z =
          ((s + invI5 f z ^ 2) / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * a₁ z - invI7 f z * fbar ∧
        partialP η z =
          (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * a₁ z - invI4 f z * fbar ∧
        partialQ η z = a₁ z / invJ3 f z ^ 2 ∧
        totalDeriv f χ z = -invJ3 f z * η z ∧
        partialU χ z = -invI5 f z * a₁ z - invI7 f z * η z ∧
        partialP χ z = -a₁ z / invJ3 f z - invI4 f z * η z ∧
        invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) ∧
        partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z ∧
        partialP ψ z = -invI4 f z * χ z := by
  let B := Metric.ball z₀ r
  have hfB : ContDiffOn ℝ ∞ f B := hf.mono hB_sub
  have hinv_u := (satisfiesTheorem31InvariantsOn_iff U f s).mp hinv
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ :=
    contDiffOn_coframeForms Metric.isOpen_ball hfB (fun z hz ↦ (hinv_u z (hB_sub hz)).1)
  have hcl := closed_pi0_theta4_of_vanish Metric.isOpen_ball hB_sub hf
    (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hinv_u z hz).2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.2.2.1)
  let α₀ : (Fin 3 → ℝ) → Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
    fun Y ↦ a₁ • baseTheta1 f - Y 1 • baseTheta4 f
  let α₁ : (Fin 3 → ℝ) → Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
    fun Y ↦ -(a₁ • baseTheta2 f) - Y 2 • baseTheta4 f
  let α₂ : (Fin 3 → ℝ) → Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
    fun Y ↦ (a₁ • baseTheta3 f + (s / 2) • (a₁ • baseTheta1 f)) -
      (s * Y 1 + Y 0) • baseTheta4 f
  let Φ : Fin 4 → Jet2 → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun k w Y ↦
    ![α₀ Y w ![Pi.single k 1], α₁ Y w ![Pi.single k 1], α₂ Y w ![Pi.single k 1]]
  have hΦ : ∀ k : Fin 4, ContDiffOn ℝ ∞
      (fun p : Jet2 × (Fin 3 → ℝ) ↦ Φ k p.1 p.2) (B ×ˢ Set.univ) := by
    intro k
    have hp1 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht1 (Pi.single k 1))
    have hp2 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht2 (Pi.single k 1))
    have hp3 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht3 (Pi.single k 1))
    have hp4 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht4 (Pi.single k 1))
    have hpa := contDiffOn_prod_fst (d := 3) ha₁
    have hy0 := contDiffOn_prod_snd_coord (B := B) (d := 3) 0
    have hy1 := contDiffOn_prod_snd_coord (B := B) (d := 3) 1
    have hy2 := contDiffOn_prod_snd_coord (B := B) (d := 3) 2
    rw [contDiffOn_pi]
    intro a; fin_cases a
    · exact (hpa.mul hp1).sub (hy1.mul hp4)
    · exact (hpa.mul hp2).neg.sub (hy2.mul hp4)
    · exact ((hpa.mul hp3).add (contDiffOn_const.mul (hpa.mul hp1))).sub
        (((contDiffOn_const.mul hy1).add hy0).mul hp4)
  have hcurv : ∀ z ∈ B, ∀ Y : Fin 3 → ℝ, ∀ j k : Fin 4,
      (fun a : Fin 3 ↦ jet2Partial j (fun w ↦ Φ k w Y a) z) +
        fderiv ℝ (fun u ↦ Φ k z u) Y (Φ j z Y) =
      (fun a : Fin 3 ↦ jet2Partial k (fun w ↦ Φ j w Y a) z) +
        fderiv ℝ (fun u ↦ Φ j z u) Y (Φ k z Y) := by
    intro z hz Y j k
    have hzU : z ∈ U := hB_sub hz
    have hfz : ContDiffAt ℝ ∞ f z := hfB.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hi3z : invI3 f z ≠ 0 := (hinv_u z hzU).1
    have h6ev : invI6 f =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
        fun y hy ↦ (hinv_u y (hB_sub hy)).2.1
    have hi12z : invI12 f z = 0 := (hinv_u z hzU).2.2.2.2.2.1
    have hKz : invK f z = s := (hinv_u z hzU).2.2.2.2.2.2.2.2.2.2
    have ha_d := diffAt_of_contDiffOn Metric.isOpen_ball ha₁ hz
    have ht1_d := diffAt_of_contDiffOn Metric.isOpen_ball ht1 hz
    have ht2_d := diffAt_of_contDiffOn Metric.isOpen_ball ht2 hz
    have ht3_d := diffAt_of_contDiffOn Metric.isOpen_ball ht3 hz
    have ht4_d := diffAt_of_contDiffOn Metric.isOpen_ball ht4 hz
    have ha_fd' : ∀ v : Jet2,
        fderiv ℝ a₁ z v = 0 * baseTheta4 f z ![v] + -a₁ z * basePi0 f z ![v] :=
      fun v ↦ by rw [ha₁_fd z hz v]; ring
    have hcl4 : extDeriv (baseTheta4 f) z = 0 := (hcl z hz).2
    have hsm1 := ha_d.smul ht1_d
    have hsm2 := ha_d.smul ht2_d
    have hsm3 := ha_d.smul ht3_d
    have h0d : DifferentiableAt ℝ (α₀ Y) z := hsm1.sub (ht4_d.const_smul (Y 1))
    have h1d : DifferentiableAt ℝ (α₁ Y) z := hsm2.neg.sub (ht4_d.const_smul (Y 2))
    have h2d : DifferentiableAt ℝ (α₂ Y) z :=
      (hsm3.add (hsm1.const_smul (s / 2))).sub (ht4_d.const_smul (s * Y 1 + Y 0))
    have hdα0 : extDeriv (α₀ Y) z ![Pi.single j 1, Pi.single k 1] =
        -a₁ z * wedge11 (baseTheta2 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) := by
      dsimp only [α₀]
      rw [TauCeti.extDeriv_sub hsm1 (ht4_d.const_smul (Y 1)), ContinuousAlternatingMap.sub_apply,
        show extDeriv (a₁ • baseTheta1 f) z =
          extDeriv (fun y ↦ a₁ y • baseTheta1 f y) z from rfl,
        extDeriv_scalar_smul_theta1 hfz hi3z ha_d ht1_d ha_fd',
        TauCeti.extDeriv_smul_field, ContinuousAlternatingMap.smul_apply, hcl4]
      simp
    have hdα1 : extDeriv (α₁ Y) z ![Pi.single j 1, Pi.single k 1] =
        a₁ z * ((s / 2) *
          wedge11 (baseTheta1 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) +
          wedge11 (baseTheta3 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1)) := by
      dsimp only [α₁]
      rw [TauCeti.extDeriv_sub hsm2.neg (ht4_d.const_smul (Y 2)),
        ContinuousAlternatingMap.sub_apply,
        show extDeriv (-(a₁ • baseTheta2 f)) z =
          extDeriv (fun y ↦ -(a₁ • baseTheta2 f) y) z from rfl,
        extDeriv_neg_oneForm, ContinuousAlternatingMap.neg_apply,
        show extDeriv (a₁ • baseTheta2 f) z =
          extDeriv (fun y ↦ a₁ y • baseTheta2 f y) z from rfl,
        extDeriv_scalar_smul_theta2 hfz hi3z ha_d ht2_d ha_fd', hKz,
        TauCeti.extDeriv_smul_field, ContinuousAlternatingMap.smul_apply, hcl4]
      have hz0 : (0 : Jet2 [⋀^Fin 2]→L[ℝ] ℝ) ![Pi.single j 1, Pi.single k 1] = 0 := rfl
      rw [hz0]; simp only [smul_eq_mul]; ring
    have hdα2 : extDeriv (α₂ Y) z ![Pi.single j 1, Pi.single k 1] =
        a₁ z * (wedge11 (baseTheta1 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) -
          s * wedge11 (baseTheta2 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1)) := by
      have hs1 := hsm1.const_smul (s / 2)
      dsimp only [α₂]
      rw [TauCeti.extDeriv_sub (hsm3.add hs1) (ht4_d.const_smul (s * Y 1 + Y 0)),
        ContinuousAlternatingMap.sub_apply, extDeriv_add hsm3 hs1,
        ContinuousAlternatingMap.add_apply,
        show extDeriv (a₁ • baseTheta3 f) z =
          extDeriv (fun y ↦ a₁ y • baseTheta3 f y) z from rfl,
        extDeriv_scalar_smul_theta3 hfz hi3z h6ev hi12z ha_d ht3_d ha_fd', hKz,
        TauCeti.extDeriv_smul_field, ContinuousAlternatingMap.smul_apply,
        show extDeriv (a₁ • baseTheta1 f) z =
          extDeriv (fun y ↦ a₁ y • baseTheta1 f y) z from rfl,
        extDeriv_scalar_smul_theta1 hfz hi3z ha_d ht1_d ha_fd',
        TauCeti.extDeriv_smul_field, ContinuousAlternatingMap.smul_apply, hcl4]
      have hz0 : (0 : Jet2 [⋀^Fin 2]→L[ℝ] ℝ) ![Pi.single j 1, Pi.single k 1] = 0 := rfl
      rw [hz0]; simp only [smul_eq_mul]; ring
    let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
    let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
    let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    have hfd_Φ (m : Fin 4) (v : Fin 3 → ℝ) :
        fderiv ℝ (fun u ↦ Φ m z u) Y v =
          ![-(baseTheta4 f z ![Pi.single m 1]) * v 1,
            -(baseTheta4 f z ![Pi.single m 1]) * v 2,
            -(s * v 1 + v 0) * baseTheta4 f z ![Pi.single m 1]] := by
      have heq : (fun u : Fin 3 → ℝ ↦ Φ m z u) = fun u ↦
          ![a₁ z * baseTheta1 f z ![Pi.single m 1] + (-(baseTheta4 f z ![Pi.single m 1]) • p1) u,
            -(a₁ z * baseTheta2 f z ![Pi.single m 1]) + (-(baseTheta4 f z ![Pi.single m 1]) • p2) u,
            (a₁ z * baseTheta3 f z ![Pi.single m 1] +
              (s / 2) * (a₁ z * baseTheta1 f z ![Pi.single m 1])) +
              ((-(s * baseTheta4 f z ![Pi.single m 1])) • p1 +
                (-(baseTheta4 f z ![Pi.single m 1])) • p0) u] := by
        ext u i; fin_cases i <;> simp [Φ, α₀, α₁, α₂, p0, p1, p2, smul_eq_mul] <;> ring
      rw [heq, fderiv_fin3_affine]
      ext i; fin_cases i <;> simp [p0, p1, p2, smul_eq_mul]; ring
    have hΦ0 (m : Fin 4) : Φ m z Y 0 =
        a₁ z * baseTheta1 f z ![Pi.single m 1] - Y 1 * baseTheta4 f z ![Pi.single m 1] := by
      change (a₁ z • baseTheta1 f z - Y 1 • baseTheta4 f z) ![Pi.single m 1] = _
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
    have hΦ1 (m : Fin 4) : Φ m z Y 1 =
        -(a₁ z * baseTheta2 f z ![Pi.single m 1]) - Y 2 * baseTheta4 f z ![Pi.single m 1] := by
      change (-(a₁ z • baseTheta2 f z) - Y 2 • baseTheta4 f z) ![Pi.single m 1] = _
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hΦ2 (m : Fin 4) : Φ m z Y 2 =
        a₁ z * baseTheta3 f z ![Pi.single m 1] +
          (s / 2) * (a₁ z * baseTheta1 f z ![Pi.single m 1]) -
          (s * Y 1 + Y 0) * baseTheta4 f z ![Pi.single m 1] := by
      change (a₁ z • baseTheta3 f z + (s / 2) • (a₁ z • baseTheta1 f z) -
        (s * Y 1 + Y 0) • baseTheta4 f z) ![Pi.single m 1] = _
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ext a
    simp only [Pi.add_apply]
    fin_cases a
    · refine frob_curv_comp h0d j k ?_
      erw [hdα0, congrFun (hfd_Φ k (Φ j z Y)) 0, congrFun (hfd_Φ j (Φ k z Y)) 0]
      change -a₁ z * wedge11 (baseTheta2 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) +
        (-(baseTheta4 f z ![Pi.single k 1]) * Φ j z Y 1) -
        (-(baseTheta4 f z ![Pi.single j 1]) * Φ k z Y 1) = 0
      rw [hΦ1 j, hΦ1 k]
      simp only [wedge11_def, fin1_const_eq_vec]
      ring
    · refine frob_curv_comp h1d j k ?_
      erw [hdα1, congrFun (hfd_Φ k (Φ j z Y)) 1, congrFun (hfd_Φ j (Φ k z Y)) 1]
      change a₁ z * ((s / 2) *
          wedge11 (baseTheta1 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) +
          wedge11 (baseTheta3 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1)) +
        (-(baseTheta4 f z ![Pi.single k 1]) * Φ j z Y 2) -
        (-(baseTheta4 f z ![Pi.single j 1]) * Φ k z Y 2) = 0
      rw [hΦ2 j, hΦ2 k]
      simp only [wedge11_def, fin1_const_eq_vec]
      ring
    · refine frob_curv_comp h2d j k ?_
      erw [hdα2, congrFun (hfd_Φ k (Φ j z Y)) 2, congrFun (hfd_Φ j (Φ k z Y)) 2]
      change a₁ z * (wedge11 (baseTheta1 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) -
          s * wedge11 (baseTheta2 f z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1)) +
        (-(s * Φ j z Y 1 + Φ j z Y 0) * baseTheta4 f z ![Pi.single k 1]) -
        (-(s * Φ k z Y 1 + Φ k z Y 0) * baseTheta4 f z ![Pi.single j 1]) = 0
      rw [hΦ0 j, hΦ0 k, hΦ1 j, hΦ1 k]
      simp only [wedge11_def, fin1_const_eq_vec]
      ring
  obtain ⟨r', hr'_pos, hr'_le, Y, hY_sm, _, hY_pde⟩ :=
    exists_smooth_pfaffian_vec_ball hr hΦ hcurv 0
  let ψ : Jet2 → ℝ := fun z ↦ Y z 0
  let χ : Jet2 → ℝ := fun z ↦ Y z 1
  let η : Jet2 → ℝ := fun z ↦ Y z 2
  have hψ_sm : ContDiffOn ℝ ∞ ψ (Metric.ball z₀ r') := (contDiffOn_pi.mp hY_sm) 0
  have hχ_sm : ContDiffOn ℝ ∞ χ (Metric.ball z₀ r') := (contDiffOn_pi.mp hY_sm) 1
  have hη_sm : ContDiffOn ℝ ∞ η (Metric.ball z₀ r') := (contDiffOn_pi.mp hY_sm) 2
  refine ⟨r', hr'_pos, hr'_le, ψ, χ, η, hψ_sm, hχ_sm, hη_sm, fun z hz ↦ ?_⟩
  have hzB : z ∈ B := Metric.ball_subset_ball hr'_le hz
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr (hinv_u z (hB_sub hzB)).1
  have hpart (a : Fin 3) (k : Fin 4) : jet2Partial k (fun w ↦ Y w a) z = Φ k z (Y z) a :=
    congrFun (hY_pde z hz k) a
  obtain ⟨_, huψ, hpψ, hqψ, htdψ⟩ := coframeDeriv_of_combo (f := f)
    (diffAt_of_contDiffOn Metric.isOpen_ball hψ_sm hz) (a₁ z) 0 0 (-χ z) 0 fun k ↦ by
      have hk : jet2Partial k (fun w ↦ Y w 0) z =
          a₁ z * baseTheta1 f z ![Pi.single k 1] - χ z * baseTheta4 f z ![Pi.single k 1] := by
        rw [hpart 0 k]
        change (a₁ z • baseTheta1 f z - χ z • baseTheta4 f z) ![Pi.single k 1] = _
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul]
      dsimp only [ψ]; rw [hk]; ring
  obtain ⟨_, huχ, hpχ, hqχ, htdχ⟩ := coframeDeriv_of_combo (f := f)
    (diffAt_of_contDiffOn Metric.isOpen_ball hχ_sm hz) 0 (-a₁ z) 0 (-η z) 0 fun k ↦ by
      have hk : jet2Partial k (fun w ↦ Y w 1) z =
          -(a₁ z * baseTheta2 f z ![Pi.single k 1]) - η z * baseTheta4 f z ![Pi.single k 1] := by
        rw [hpart 1 k]
        change (-(a₁ z • baseTheta2 f z) - η z • baseTheta4 f z) ![Pi.single k 1] = _
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      dsimp only [χ]; rw [hk]; ring
  obtain ⟨_, huη, hpη, hqη, htdη⟩ := coframeDeriv_of_combo (f := f)
    (diffAt_of_contDiffOn Metric.isOpen_ball hη_sm hz) ((s / 2) * a₁ z) 0 (a₁ z)
    (-(s * χ z + ψ z)) 0 fun k ↦ by
      have hk : jet2Partial k (fun w ↦ Y w 2) z =
          a₁ z * baseTheta3 f z ![Pi.single k 1] +
            (s / 2) * (a₁ z * baseTheta1 f z ![Pi.single k 1]) -
            (s * χ z + ψ z) * baseTheta4 f z ![Pi.single k 1] := by
        rw [hpart 2 k]
        change (a₁ z • baseTheta3 f z + (s / 2) • (a₁ z • baseTheta1 f z) -
          (s * χ z + ψ z) • baseTheta4 f z) ![Pi.single k 1] = _
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      dsimp only [η]; rw [hk]; ring
  obtain ⟨htdφ, huφ, hpφ, hqφ⟩ := hφ_eq z hzB
  have hqψ0 : partialQ ψ z = 0 := by rw [hqψ]; ring
  have hqχ0 : partialQ χ z = 0 := by rw [hqχ]; ring
  have hxψ := partialX_psi_of_coframe φ ψ χ (a₁ z) (-invJ3 f z) hqφ hqψ0
    (by rw [huψ, huφ]; ring) (by rw [hpψ, hpφ]; ring) htdφ (by rw [htdψ]; ring)
  refine ⟨hqψ0, hqχ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxψ, ?_⟩
  · rw [htdψ, htdφ]; field_simp; ring
  · rw [htdχ, htdφ]; field_simp; ring
  · rw [htdη]; ring
  · rw [huη]; ring
  · rw [hpη]; ring
  · rw [hqη]; ring
  · rw [htdχ]; ring
  · rw [huχ]; ring
  · rw [hpχ]; ring
  · rw [htdψ, huψ]; ring
  · rw [hpψ]; ring

/-- Given a smooth scalar third-order ODE $u''' = f(x, u, p, q)$ on an open set `U` satisfying
`SatisfiesTheorem31InvariantsOn U f s`, around every `z₀ ∈ U` there exist an open neighborhood
`V ⊆ U` of `z₀` and a contact transformation `(φ, ψ, χ)` on `Jet1` realizing contact equivalence on
`V` to the constant-coefficient linear canonical form `canonicalL51 s`. -/
theorem theorem_3_1_sufficient {U : Set Jet2} (hU : IsOpen U) {z₀ : Jet2} (hz₀ : z₀ ∈ U)
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {s : ℝ}
    (hinv : SatisfiesTheorem31InvariantsOn U f s) :
    ∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧
      ∃ φ ψ χ : Jet1 → ℝ, IsContactEquivOn V f (canonicalL51 s) φ ψ χ := by
  obtain ⟨r, hr, hB_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let B := Metric.ball z₀ r
  have hfB : ContDiffOn ℝ ∞ f B := hf.mono hB_sub
  have hinv_u := (satisfiesTheorem31InvariantsOn_iff U f s).mp hinv
  have hcl := closed_pi0_theta4_of_vanish Metric.isOpen_ball hB_sub hf
    (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hinv_u z hz).2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.2.2.1)
  obtain ⟨a₁, ha₁_sm, ha₁_eq⟩ := integrate_a1_of_H hB_sub hfB (contDiffOn_const (c := (0 : ℝ)))
    (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hcl z hz).1) fun z _ ↦ by
      change extDeriv ((0 : ℝ) • baseTheta4 f) z = 0
      rw [TauCeti.extDeriv_smul_field, zero_smul]
  obtain ⟨φ, hφ_sm, hφ_eq⟩ := integrate_neg_theta4 hB_sub hfB
    (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hcl z hz).2)
  have ha₁_fd : ∀ z ∈ B, ∀ v : Jet2, fderiv ℝ a₁ z v = -a₁ z * basePi0 f z ![v] := by
    intro z hz v; rw [(ha₁_eq z hz).2.1 v]; ring
  obtain ⟨r', hr'_pos, hr'_le, ψ, χ, η, hψ_sm, hχ_sm, hη_sm, h3_eq⟩ :=
    thm31_step3_frob hr hB_sub hf hinv ha₁_sm ha₁_fd
      (fun z hz ↦ ⟨(hφ_eq z hz).2.1, (hφ_eq z hz).2.2.1, (hφ_eq z hz).2.2.2.1,
        (hφ_eq z hz).2.2.2.2⟩)
  let B' := Metric.ball z₀ r'
  have hB'_sub : B' ⊆ B := Metric.ball_subset_ball hr'_le
  obtain ⟨Ua, a₁₀, hUa, ha₁₀_sm, hpa, ha₁_lift, ha₁_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) (ha₁_sm.mono hB'_sub) (fun z hz ↦ (ha₁_eq z (hB'_sub hz)).2.2.2.2.2)
  obtain ⟨Uφ, φ₀, hUφ, hφ₀_sm, hpφ, hφ_lift, hφ_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) (hφ_sm.mono hB'_sub) (fun z hz ↦ (hφ_eq z (hB'_sub hz)).2.2.2.2)
  obtain ⟨Uψ, ψ₀, hUψ, hψ₀_sm, hpψ, hψ_lift, hψ_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) hψ_sm (fun z hz ↦ (h3_eq z hz).1)
  obtain ⟨Uχ, χ₀, hUχ, hχ₀_sm, hpχ, hχ_lift, hχ_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) hχ_sm (fun z hz ↦ (h3_eq z hz).2.1)
  let U₁ := Ua ∩ Uφ ∩ Uψ ∩ Uχ
  let V := Metric.ball z₀ (r' / 2)
  have hU₁ : IsOpen U₁ := ((hUa.inter hUφ).inter hUψ).inter hUχ
  have hV_sub_B' : V ⊆ B' := Metric.ball_subset_ball (half_le_self hr'_pos.le)
  have hV_sub : V ⊆ U := hV_sub_B'.trans (hB'_sub.trans hB_sub)
  have hproj : ∀ z ∈ V, projJet1 z ∈ U₁ :=
    fun z hz ↦ ⟨⟨⟨hpa z hz, hpφ z hz⟩, hpψ z hz⟩, hpχ z hz⟩
  have hsol : IsProp41PdeSolutionOn V f s
      (fun z ↦ a₁₀ (projJet1 z)) (fun z ↦ φ₀ (projJet1 z))
      (fun z ↦ ψ₀ (projJet1 z)) (fun z ↦ χ₀ (projJet1 z)) η := by
    refine ⟨ha₁_lift, hφ_lift, hψ_lift, hχ_lift, hη_sm.mono hV_sub_B', fun z hz ↦ ?_⟩
    have hzB' : z ∈ B' := hV_sub_B' hz
    have hzB : z ∈ B := hB'_sub hzB'
    obtain ⟨ea, _, eua, epa, eqa, etda⟩ := ha₁_cg z hz
    obtain ⟨_, exφ, euφ, epφ, eqφ, etdφ⟩ := hφ_cg z hz
    obtain ⟨eψ, exψ, euψ, epψ, eqψ, etdψ⟩ := hψ_cg z hz
    obtain ⟨eχ, _, euχ, epχ, eqχ, etdχ⟩ := hχ_cg z hz
    obtain ⟨ha_pos, _, htd_a, hu_a, hp_a, hq_a⟩ := ha₁_eq z hzB
    obtain ⟨_, htd_φ, hu_φ, hp_φ, hq_φ⟩ := hφ_eq z hzB
    obtain ⟨hq_ψ, hq_χ, hχ_eq, hη_eq, htd_η, hu_η, hp_η, hq_η,
      htd_χ, hu_χ, hp_χ, hψu, hx_ψ, hp_ψ⟩ := h3_eq z hzB'
    dsimp only
    rw [ea, eψ, eχ, exψ, exφ, eua, epa, eqa, etda, euφ, epφ, eqφ, etdφ,
      euψ, epψ, eqψ, etdψ, euχ, epχ, eqχ, etdχ]
    exact ⟨hq_a, hq_φ, hq_ψ, hq_χ, ha_pos.ne', (hinv_u z (hV_sub hz)).1,
      hχ_eq, hη_eq, by simpa using htd_a, by simpa using hu_a, by simpa using hp_a,
      htd_φ, hu_φ, hp_φ, htd_η, hu_η, hp_η, hq_η, htd_χ, hu_χ, hp_χ, hψu, hx_ψ, hp_ψ⟩
  refine ⟨V, hV_sub, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr'_pos), φ₀, ψ₀, χ₀, ?_⟩
  exact (prop41_construct_contact_equiv hU₁ Metric.isOpen_ball (hf.mono hV_sub)
    (ha₁₀_sm.mono fun _ hw ↦ hw.1.1.1) (hφ₀_sm.mono fun _ hw ↦ hw.1.1.2)
    (hψ₀_sm.mono fun _ hw ↦ hw.1.2) (hχ₀_sm.mono fun _ hw ↦ hw.2) hproj hsol).2

/-! ### 4. Sufficiency of Theorem 3.2 (`L_{4;1}`) -/

private lemma jet2Partial_comp_scalar {phiTilde : Jet2 → ℝ} {g₁ : ℝ → ℝ} {z : Jet2}
    (hphi : DifferentiableAt ℝ phiTilde z) (hg₁ : DifferentiableAt ℝ g₁ (phiTilde z)) (i : Fin 4) :
    jet2Partial i (fun y ↦ g₁ (phiTilde y)) z =
      deriv g₁ (phiTilde z) * jet2Partial i phiTilde z := by
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ phiTilde (jet2Line z i t)) (0 : ℝ) :=
    diffAt_partial hphi i
  have hg₁' : HasDerivAt g₁ (deriv g₁ (phiTilde (jet2Line z i 0))) (phiTilde (jet2Line z i 0)) := by
    rw [jet2Line_zero]; exact hg₁.hasDerivAt
  have hcomp := hg₁'.comp (0 : ℝ) hline.hasDerivAt
  rw [jet2Line_zero] at hcomp
  rw [jet2Partial_eq_deriv, jet2Partial_eq_deriv]
  exact hcomp.deriv

private lemma totalDeriv_comp_scalar {f phiTilde : Jet2 → ℝ} {g₁ : ℝ → ℝ} {z : Jet2}
    (hphi : DifferentiableAt ℝ phiTilde z) (hg₁ : DifferentiableAt ℝ g₁ (phiTilde z)) :
    totalDeriv f (fun y ↦ g₁ (phiTilde y)) z =
      deriv g₁ (phiTilde z) * totalDeriv f phiTilde z := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_comp_scalar hphi hg₁]
  ring

private lemma thm32_admissible_of_riccati {J : Set ℝ} (hJ : IsOpen J)
    {ε t₀ : ℝ} {κ H₁ b₁ φ₁ abar : ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ ∞ φ₁ (Metric.ball t₀ ε)) (habar : ContDiffOn ℝ ∞ abar J)
    (hric : ∀ t ∈ Metric.ball t₀ ε,
      φ₁ t ∈ J ∧ 0 < b₁ t ∧ b₁ t = abar (φ₁ t) ∧
      H₁ t = deriv abar (φ₁ t) / abar (φ₁ t) ^ 2 ∧
      2 * deriv H₁ t + H₁ t ^ 2 = κ t ∧
      deriv b₁ t = H₁ t * b₁ t ∧ deriv φ₁ t = 1 / b₁ t) :
    ∀ t ∈ Metric.ball t₀ ε,
      ContDiffAt ℝ ∞ abar (φ₁ t) ∧ abar (φ₁ t) ≠ 0 ∧
      ∃ Kbar : ℝ → ℝ,
        Kbar = (fun x ↦ (2 * abar x * deriv (deriv abar) x - 3 * deriv abar x ^ 2) / abar x ^ 4) ∧
        DifferentiableAt ℝ Kbar (φ₁ t) ∧ deriv κ t = deriv Kbar (φ₁ t) * (1 / b₁ t) := by
  let Kbar : ℝ → ℝ := fun x ↦
    (2 * abar x * deriv (deriv abar) x - 3 * deriv abar x ^ 2) / abar x ^ 4
  have habar_d1 : ContDiffOn ℝ ∞ (deriv abar) J :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hJ).mp habar).2
  have habar_d2 : ContDiffOn ℝ ∞ (deriv (deriv abar)) J :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hJ).mp habar_d1).2
  have hKbar_eq : ∀ s ∈ Metric.ball t₀ ε, Kbar (φ₁ s) = κ s := by
    intro s hs
    obtain ⟨hφJ, hb_pos, hba, hH_eq, hric_s, _, hdφ⟩ := hric s hs
    have ha_d := diffAt_of_contDiffOn hJ habar hφJ
    have hap_d := diffAt_of_contDiffOn hJ habar_d1 hφJ
    have hφ_hd : HasDerivAt φ₁ (1 / abar (φ₁ s)) s := by
      rw [← hba, ← hdφ]; exact (diffAt_of_contDiffOn Metric.isOpen_ball hφ₁ hs).hasDerivAt
    have ha_ne : abar (φ₁ s) ≠ 0 := by rw [← hba]; exact hb_pos.ne'
    have ha_comp : HasDerivAt (fun r ↦ abar (φ₁ r)) (deriv abar (φ₁ s) * (1 / abar (φ₁ s))) s :=
      ha_d.hasDerivAt.comp s hφ_hd
    have hap_comp : HasDerivAt (fun r ↦ deriv abar (φ₁ r))
        (deriv (deriv abar) (φ₁ s) * (1 / abar (φ₁ s))) s :=
      hap_d.hasDerivAt.comp s hφ_hd
    have ha2_comp : HasDerivAt (fun r ↦ abar (φ₁ r) ^ 2)
        (2 * abar (φ₁ s) ^ 1 * (deriv abar (φ₁ s) * (1 / abar (φ₁ s)))) s :=
      ha_comp.fun_pow 2
    have hquot := hap_comp.fun_div ha2_comp (pow_ne_zero 2 ha_ne)
    have hev : H₁ =ᶠ[𝓝 s] fun r ↦ deriv abar (φ₁ r) / abar (φ₁ r) ^ 2 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) fun r hr ↦ (hric r hr).2.2.2.1
    rw [hev.deriv_eq, hquot.deriv, hH_eq] at hric_s
    rw [← hric_s]
    dsimp only [Kbar]
    field_simp; ring
  intro t ht
  obtain ⟨hφJ, hb_pos, hba, _⟩ := hric t ht
  have ha_cd := habar.contDiffAt (hJ.mem_nhds hφJ)
  have hap_d := diffAt_of_contDiffOn hJ habar_d1 hφJ
  have happ_d := diffAt_of_contDiffOn hJ habar_d2 hφJ
  have ha_ne : abar (φ₁ t) ≠ 0 := by rw [← hba]; exact hb_pos.ne'
  have hKbar_d : DifferentiableAt ℝ Kbar (φ₁ t) := by
    have h1 := ((ha_cd.differentiableAt (by decide)).const_mul 2).mul happ_d
    exact (h1.sub ((hap_d.fun_pow 2).const_mul 3)).div
      ((ha_cd.differentiableAt (by decide)).fun_pow 4) (pow_ne_zero 4 ha_ne)
  have hφ_hd : HasDerivAt φ₁ (1 / b₁ t) t := by
    rw [← (hric t ht).2.2.2.2.2.2]
    exact (diffAt_of_contDiffOn Metric.isOpen_ball hφ₁ ht).hasDerivAt
  have hev : (Kbar ∘ φ₁) =ᶠ[𝓝 t] κ :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ hKbar_eq s hs
  refine ⟨ha_cd, ha_ne, Kbar, rfl, hKbar_d, ?_⟩
  rw [← hev.deriv_eq, (hKbar_d.hasDerivAt.comp t hφ_hd).deriv]

private lemma thm32_riccati_submersion {U : Set Jet2} {z₀ : Jet2} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball z₀ r ⊆ U) {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hinv : SatisfiesTheorem32InvariantsOn U f) :
    ∃ (r₂ : ℝ) (abar₀ : ℝ → ℝ) (H' b' φ' : Jet2 → ℝ),
      0 < r₂ ∧ r₂ ≤ r ∧
      ContDiffOn ℝ ∞ H' (Metric.ball z₀ r₂) ∧ ContDiffOn ℝ ∞ b' (Metric.ball z₀ r₂) ∧
      ContDiffOn ℝ ∞ φ' (Metric.ball z₀ r₂) ∧
      (∀ z ∈ Metric.ball z₀ r₂,
        (∀ v : Jet2, fderiv ℝ H' z v = ((H' z ^ 2 - invK f z) / 2) * baseTheta4 f z ![v]) ∧
        (∀ v : Jet2, fderiv ℝ b' z v = -(H' z * b' z) * baseTheta4 f z ![v]) ∧
        partialQ H' z = 0 ∧ partialQ b' z = 0 ∧ partialQ φ' z = 0) ∧
      (∀ z ∈ Metric.ball z₀ r₂,
        0 < b' z ∧ b' z = abar₀ (φ' z) ∧ H' z = deriv abar₀ (φ' z) / abar₀ (φ' z) ^ 2 ∧
        -(2 / invJ3 f z) * totalDeriv f H' z + H' z ^ 2 = invK f z ∧
        totalDeriv f b' z = -(invJ3 f z * H' z) * b' z ∧
        totalDeriv f φ' z = -invJ3 f z / b' z ∧
        partialU φ' z = -invI7 f z / b' z ∧ partialP φ' z = -invI4 f z / b' z ∧
        ContDiffAt ℝ ∞ abar₀ (φ' z) ∧ IsAdmissibleL41Coeff abar₀ (φ' z)) := by
  let B := Metric.ball z₀ r
  have hfB : ContDiffOn ℝ ∞ f B := hf.mono hB_sub
  have hinv_u := (satisfiesTheorem32InvariantsOn_iff U f).mp hinv
  have hcl := closed_pi0_theta4_of_vanish Metric.isOpen_ball hB_sub hf
    (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hinv_u z hz).2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.2.2.1)
  obtain ⟨phiTilde, hphi_sm, hphi_eq⟩ := integrate_neg_theta4 hB_sub hfB
    (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hcl z hz).2)
  have hK_sm : ContDiffOn ℝ ∞ (invK f) B := fun z hz ↦
    (contDiffAt_invariants_of_ne (hfB.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
      (hinv_u z (hB_sub hz)).1).2.2.2.2.2.2.2.2.2.2.2.2.2.1.contDiffWithinAt
  have hsubm : fderiv ℝ phiTilde z₀ ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun h0 (totalDerivVec f z₀)
    have h1 := (hphi_eq z₀ (Metric.mem_ball_self hr)).1 (totalDerivVec f z₀)
    have h2 : baseTheta4 f z₀ ![totalDerivVec f z₀] = invJ3 f z₀ := by
      rw [← fin1_const_eq_vec, baseTheta4_def, omegaForm_apply, Fin.sum_univ_four]
      simp [baseCoframe_totalDerivVec]
    rw [hval, zero_apply, h2] at h1
    exact ((invJ3_ne_zero_iff f z₀).mpr (hinv_u z₀ (hB_sub (Metric.mem_ball_self hr))).1)
      (by linarith)
  have hker : ∀ z ∈ B, ∀ v : Jet2, fderiv ℝ phiTilde z v = 0 → fderiv ℝ (invK f) z v = 0 := by
    intro z hz v hv
    have hzU : z ∈ U := hB_sub hz
    rw [fderiv_invK_eq_theta4 (hfB.contDiffAt (Metric.isOpen_ball.mem_nhds hz)) (hinv_u z hzU).1
      (hinv_u z hzU).2.2.2.2.2.2.1 (hinv_u z hzU).2.2.2.2.2.2.2.1
      (hinv_u z hzU).2.2.2.2.2.2.2.2.1 v]
    have ht4_0 : baseTheta4 f z ![v] = 0 := by have hfd := (hphi_eq z hz).1 v; linarith
    rw [ht4_0, mul_zero]
  obtain ⟨r₁, I, κ₀, hr₁_pos, hr₁_le, hI_open, hφz₀_I, hκ_sm, hfact⟩ :=
    exists_factor_through_submersion_ball hr hphi_sm hK_sm hsubm hker
  obtain ⟨ε, J, H₁, b₁, φ₁, abar₀, hε_pos, _, hJ_open, hH₁_sm, hb₁_sm, hφ₁_sm, habar_sm, hric⟩ :=
    exists_pos_riccati_primitive hI_open hφz₀_I hκ_sm
  have hphi_cont : ContinuousAt phiTilde z₀ :=
    (hphi_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hphi_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)))
  let r₂ := min δ r₁
  have hr₂_pos : 0 < r₂ := lt_min hδ_pos hr₁_pos
  have hr₂_le : r₂ ≤ r := (min_le_right _ _).trans hr₁_le
  let B₂ := Metric.ball z₀ r₂
  have hB₂_B₁ : B₂ ⊆ Metric.ball z₀ r₁ := Metric.ball_subset_ball (min_le_right _ _)
  have hB₂_B : B₂ ⊆ B := Metric.ball_subset_ball hr₂_le
  have hphi_ball : ∀ z ∈ B₂, phiTilde z ∈ Metric.ball (phiTilde z₀) ε :=
    fun z hz ↦ hδ_sub z (Metric.ball_subset_ball (min_le_left _ _) hz)
  let H' : Jet2 → ℝ := fun z ↦ H₁ (phiTilde z)
  let b' : Jet2 → ℝ := fun z ↦ b₁ (phiTilde z)
  let φ' : Jet2 → ℝ := fun z ↦ φ₁ (phiTilde z)
  have hadm := thm32_admissible_of_riccati hJ_open hφ₁_sm habar_sm hric
  refine ⟨r₂, abar₀, H', b', φ', hr₂_pos, hr₂_le,
    hH₁_sm.comp (hphi_sm.mono hB₂_B) hphi_ball, hb₁_sm.comp (hphi_sm.mono hB₂_B) hphi_ball,
    hφ₁_sm.comp (hphi_sm.mono hB₂_B) hphi_ball, ?_, ?_⟩
  · intro z hz
    have hzB : z ∈ B := hB₂_B hz
    have htz : phiTilde z ∈ Metric.ball (phiTilde z₀) ε := hphi_ball z hz
    have hphi_d := diffAt_of_contDiffOn Metric.isOpen_ball hphi_sm hzB
    have hH₁_d := diffAt_of_contDiffOn Metric.isOpen_ball hH₁_sm htz
    have hb₁_d := diffAt_of_contDiffOn Metric.isOpen_ball hb₁_sm htz
    have hφ₁_d := diffAt_of_contDiffOn Metric.isOpen_ball hφ₁_sm htz
    obtain ⟨hfd_phi, _, _, _, hq_phi⟩ := hphi_eq z hzB
    have hfd_comp (g₁ : ℝ → ℝ) (hg₁ : DifferentiableAt ℝ g₁ (phiTilde z)) (v : Jet2) :
        fderiv ℝ (fun y ↦ g₁ (phiTilde y)) z v = -deriv g₁ (phiTilde z) * baseTheta4 f z ![v] := by
      change fderiv ℝ (g₁ ∘ phiTilde) z v = _
      rw [fderiv_comp z hg₁ hphi_d, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv,
        smul_eq_mul, hfd_phi v]; ring
    have hq_comp (g₁ : ℝ → ℝ) (hg₁ : DifferentiableAt ℝ g₁ (phiTilde z)) :
        partialQ (fun y ↦ g₁ (phiTilde y)) z = 0 := by
      rw [partialQ_def, jet2Partial_comp_scalar hphi_d hg₁ 3, ← partialQ_def, hq_phi, mul_zero]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, hq_comp H₁ hH₁_d, hq_comp b₁ hb₁_d, hq_comp φ₁ hφ₁_d⟩
    · rw [hfd_comp H₁ hH₁_d v]; congr 1
      dsimp only [H']; linarith [(hric (phiTilde z) htz).2.2.2.2.1, (hfact z (hB₂_B₁ hz)).2]
    · rw [hfd_comp b₁ hb₁_d v, (hric (phiTilde z) htz).2.2.2.2.2.1]
  · intro z hz
    have hzB : z ∈ B := hB₂_B hz
    have hzU : z ∈ U := hB_sub hzB
    have htz : phiTilde z ∈ Metric.ball (phiTilde z₀) ε := hphi_ball z hz
    obtain ⟨_, hb₁_pos, hba, hH_ab, hric_t, hdb₁, hdφ₁⟩ := hric (phiTilde z) htz
    obtain ⟨ha_cd, ha_ne, Kbar, hKbar_eq, _, hdκ⟩ := hadm (phiTilde z) htz
    have hphi_d := diffAt_of_contDiffOn Metric.isOpen_ball hphi_sm hzB
    have hH₁_d := diffAt_of_contDiffOn Metric.isOpen_ball hH₁_sm htz
    have hb₁_d := diffAt_of_contDiffOn Metric.isOpen_ball hb₁_sm htz
    have hφ₁_d := diffAt_of_contDiffOn Metric.isOpen_ball hφ₁_sm htz
    have hκ_d := diffAt_of_contDiffOn hI_open hκ_sm (hfact z (hB₂_B₁ hz)).1
    obtain ⟨_, htd_phi, hu_phi, hp_phi, _⟩ := hphi_eq z hzB
    have htd_H : -(2 / invJ3 f z) * totalDeriv f H' z + H' z ^ 2 = invK f z := by
      have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr (hinv_u z hzU).1
      rw [totalDeriv_comp_scalar hphi_d hH₁_d, htd_phi]
      have h1 : -(2 / invJ3 f z) * (deriv H₁ (phiTilde z) * -invJ3 f z) + H' z ^ 2 =
          2 * deriv H₁ (phiTilde z) + H₁ (phiTilde z) ^ 2 := by field_simp; ring
      rw [h1, hric_t, (hfact z (hB₂_B₁ hz)).2]
    have hev_K : invK f =ᶠ[𝓝 z] fun y ↦ κ₀ (phiTilde y) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
        fun y hy ↦ (hfact y (hB₂_B₁ hy)).2
    have htd_K : totalDeriv f (invK f) z = -deriv κ₀ (phiTilde z) * invJ3 f z := by
      rw [totalDeriv_congr_nhds hev_K, totalDeriv_comp_scalar hphi_d hκ_d, htd_phi]; ring
    have hdκ_ne : deriv κ₀ (phiTilde z) ≠ 0 := fun h0 ↦
      (hinv_u z hzU).2.2.2.2.2.2.2.2.2 (by rw [htd_K, h0, neg_zero, zero_mul])
    have hdKbar_ne : deriv Kbar (φ' z) ≠ 0 := fun h0 ↦
      hdκ_ne (by
        have h0' : deriv Kbar (φ₁ (phiTilde z)) = 0 := h0
        rw [hdκ, h0', zero_mul])
    refine ⟨hb₁_pos, hba, hH_ab, htd_H, ?_, ?_, ?_, ?_, ha_cd, ⟨ha_ne, ?_⟩⟩
    · rw [totalDeriv_comp_scalar hphi_d hb₁_d, htd_phi, hdb₁]; ring
    · rw [totalDeriv_comp_scalar hphi_d hφ₁_d, htd_phi, hdφ₁]; ring
    · rw [partialU_def, jet2Partial_comp_scalar hphi_d hφ₁_d 1, ← partialU_def, hu_phi, hdφ₁]; ring
    · rw [partialP_def, jet2Partial_comp_scalar hphi_d hφ₁_d 2, ← partialP_def, hp_phi, hdφ₁]; ring
    · rwa [← hKbar_eq]

private def thm32Phi (f H b a₁ : Jet2 → ℝ) (k : Fin 4) (w : Jet2) (Y : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let α₁ := a₁ w • baseTheta1 f w
  let α₂ := (b w * a₁ w) • baseTheta2 f w + (b w * a₁ w * H w) • baseTheta1 f w
  let α₃ := (b w ^ 2 * a₁ w) • baseTheta3 f w + (b w ^ 2 * a₁ w * H w) • baseTheta2 f w +
    (b w ^ 2 * a₁ w * H w ^ 2 / 2) • baseTheta1 f w
  ![α₁ ![Pi.single k 1] - (Y 1 / b w) * baseTheta4 f w ![Pi.single k 1],
    -(α₂ ![Pi.single k 1]) - (Y 2 / b w) * baseTheta4 f w ![Pi.single k 1],
    α₃ ![Pi.single k 1] - (b w ^ 2 * Y 0) * baseTheta4 f w ![Pi.single k 1]]

private lemma thm32_frob_curv {U : Set Jet2} {z₀ : Jet2} {r₂ : ℝ}
    (hB_sub : Metric.ball z₀ r₂ ⊆ U) {f H b a₁ : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hH_sm : ContDiffOn ℝ ∞ H (Metric.ball z₀ r₂))
    (hb_sm : ContDiffOn ℝ ∞ b (Metric.ball z₀ r₂))
    (ha₁_sm : ContDiffOn ℝ ∞ a₁ (Metric.ball z₀ r₂))
    (hi3 : ∀ z ∈ U, invI3 f z ≠ 0) (hi6 : ∀ z ∈ U, invI6 f z = 0)
    (hi12 : ∀ z ∈ U, invI12 f z = 0)
    (hcl : ∀ z ∈ Metric.ball z₀ r₂, extDeriv (baseTheta4 f) z = 0)
    (hH_fd : ∀ z ∈ Metric.ball z₀ r₂, ∀ v : Jet2,
      fderiv ℝ H z v = ((H z ^ 2 - invK f z) / 2) * baseTheta4 f z ![v])
    (hb_fd : ∀ z ∈ Metric.ball z₀ r₂, ∀ v : Jet2,
      fderiv ℝ b z v = -(H z * b z) * baseTheta4 f z ![v])
    (hb_pos : ∀ z ∈ Metric.ball z₀ r₂, 0 < b z)
    (ha₁_fd : ∀ z ∈ Metric.ball z₀ r₂, ∀ v : Jet2,
      fderiv ℝ a₁ z v = a₁ z * (H z * baseTheta4 f z ![v] - basePi0 f z ![v])) :
    ∀ z ∈ Metric.ball z₀ r₂, ∀ Y : Fin 3 → ℝ, ∀ j k : Fin 4,
      (fun a : Fin 3 ↦ jet2Partial j (fun w ↦ thm32Phi f H b a₁ k w Y a) z) +
        fderiv ℝ (fun u ↦ thm32Phi f H b a₁ k z u) Y (thm32Phi f H b a₁ j z Y) =
      (fun a : Fin 3 ↦ jet2Partial k (fun w ↦ thm32Phi f H b a₁ j w Y a) z) +
        fderiv ℝ (fun u ↦ thm32Phi f H b a₁ j z u) Y (thm32Phi f H b a₁ k z Y) := by
  intro z hz Y j k
  let B₂ := Metric.ball z₀ r₂
  have hfB : ContDiffOn ℝ ∞ f B₂ := hf.mono hB_sub
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := contDiffOn_coframeForms Metric.isOpen_ball hfB
    (fun y hy ↦ hi3 y (hB_sub hy))
  have hfz : ContDiffAt ℝ ∞ f z := hfB.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hzU : z ∈ U := hB_sub hz
  have hi3z : invI3 f z ≠ 0 := hi3 z hzU
  have h6ev : invI6 f =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦ hi6 y (hB_sub hy)
  have hH_d := diffAt_of_contDiffOn Metric.isOpen_ball hH_sm hz
  have hb_d := diffAt_of_contDiffOn Metric.isOpen_ball hb_sm hz
  have ha_d := diffAt_of_contDiffOn Metric.isOpen_ball ha₁_sm hz
  have ht1_d := diffAt_of_contDiffOn Metric.isOpen_ball ht1 hz
  have ht2_d := diffAt_of_contDiffOn Metric.isOpen_ball ht2 hz
  have ht3_d := diffAt_of_contDiffOn Metric.isOpen_ball ht3 hz
  have ht4_d := diffAt_of_contDiffOn Metric.isOpen_ball ht4 hz
  have hba_d := hb_d.fun_mul ha_d
  have hbaH_d := hba_d.fun_mul hH_d
  have hb2a_d := (hb_d.fun_pow 2).fun_mul ha_d
  have hb2aH_d := hb2a_d.fun_mul hH_d
  have hb2aH2_d : DifferentiableAt ℝ (fun y ↦ b y ^ 2 * a₁ y * H y ^ 2 / 2) z := by
    have heq : (fun y ↦ b y ^ 2 * a₁ y * H y ^ 2 / 2) =
        fun y ↦ (1 / 2 : ℝ) * (b y ^ 2 * a₁ y * H y ^ 2) := by funext y; ring
    rw [heq]
    exact (hb2a_d.fun_mul (hH_d.fun_pow 2)).const_mul (1 / 2 : ℝ)
  have hbne : b z ≠ 0 := (hb_pos z hz).ne'
  have hH_fd' : ∀ v, fderiv ℝ H z v =
      ((H z ^ 2 - invK f z) / 2) * baseTheta4 f z ![v] + 0 * basePi0 f z ![v] :=
    fun v ↦ by rw [hH_fd z hz v]; ring
  have hb_fd' : ∀ v, fderiv ℝ b z v =
      (-(H z * b z)) * baseTheta4 f z ![v] + 0 * basePi0 f z ![v] :=
    fun v ↦ by rw [hb_fd z hz v]; ring
  have ha_fd' : ∀ v, fderiv ℝ a₁ z v =
      (a₁ z * H z) * baseTheta4 f z ![v] + -a₁ z * basePi0 f z ![v] :=
    fun v ↦ by rw [ha₁_fd z hz v]; ring
  have hba_fd : ∀ v, fderiv ℝ (fun y ↦ b y * a₁ y) z v =
      0 * baseTheta4 f z ![v] + -(b z * a₁ z) * basePi0 f z ![v] := by
    intro v; convert fderiv_theta_pi_mul hb_d ha_d hb_fd' ha_fd' v using 2 <;> ring
  have hbaH_fd : ∀ v, fderiv ℝ (fun y ↦ b y * a₁ y * H y) z v =
      (b z * a₁ z * ((H z ^ 2 - invK f z) / 2)) * baseTheta4 f z ![v] +
        -(b z * a₁ z * H z) * basePi0 f z ![v] := by
    intro v; convert fderiv_theta_pi_mul hba_d hH_d hba_fd hH_fd' v using 2 <;> ring
  have hb2a_fd : ∀ v, fderiv ℝ (fun y ↦ b y ^ 2 * a₁ y) z v =
      (-(b z ^ 2 * a₁ z * H z)) * baseTheta4 f z ![v] + -(b z ^ 2 * a₁ z) * basePi0 f z ![v] := by
    intro v
    have heq : (fun y ↦ b y ^ 2 * a₁ y) = fun y ↦ b y * (b y * a₁ y) := by funext y; ring
    rw [heq]; convert fderiv_theta_pi_mul hb_d hba_d hb_fd' hba_fd v using 2 <;> ring
  have hb2aH_fd : ∀ v, fderiv ℝ (fun y ↦ b y ^ 2 * a₁ y * H y) z v =
      (-(b z ^ 2 * a₁ z * (H z ^ 2 + invK f z) / 2)) * baseTheta4 f z ![v] +
        -(b z ^ 2 * a₁ z * H z) * basePi0 f z ![v] := by
    intro v; convert fderiv_theta_pi_mul hb2a_d hH_d hb2a_fd hH_fd' v using 2 <;> ring
  have hb2aH2_fd : ∀ v, fderiv ℝ (fun y ↦ b y ^ 2 * a₁ y * H y ^ 2 / 2) z v =
      (-(b z ^ 2 * a₁ z * H z * invK f z / 2)) * baseTheta4 f z ![v] +
        -(b z ^ 2 * a₁ z * H z ^ 2 / 2) * basePi0 f z ![v] := by
    intro v
    have heq : (fun y ↦ b y ^ 2 * a₁ y * H y ^ 2 / 2) =
        fun y ↦ (1 / 2 : ℝ) * ((b y ^ 2 * a₁ y * H y) * H y) := by funext y; ring
    rw [heq, ((hb2aH_d.hasFDerivAt.fun_mul hH_d.hasFDerivAt).const_mul (1 / 2)).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, hb2aH_fd v, hH_fd' v]
    ring
  have hinvb_fd (c : ℝ) (v : Jet2) :
      fderiv ℝ (fun y ↦ c / b y) z v = (c * H z / b z) * baseTheta4 f z ![v] := by
    have hinv_d : HasDerivAt (fun x : ℝ ↦ c / x) (-(c * (b z ^ 2)⁻¹)) (b z) := by
      have heq : (fun x : ℝ ↦ c / x) = fun x ↦ c * x⁻¹ := by funext x; rw [div_eq_mul_inv]
      rw [heq]; simpa using (hasDerivAt_inv hbne).const_mul c
    change fderiv ℝ ((fun x : ℝ ↦ c / x) ∘ b) z v = _
    rw [fderiv_comp z hinv_d.differentiableAt hb_d, ContinuousLinearMap.comp_apply,
      fderiv_eq_smul_deriv, smul_eq_mul, hinv_d.deriv, hb_fd z hz v]
    field_simp
  have hdiv_d (c : ℝ) : DifferentiableAt ℝ (fun y ↦ c / b y) z :=
    (contDiffAt_const.div (hb_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
      hbne).differentiableAt (by decide)
  have hb2y_fd (v : Jet2) :
      fderiv ℝ (fun y ↦ b y ^ 2 * Y 0) z v = (-2 * b z ^ 2 * H z * Y 0) * baseTheta4 f z ![v] := by
    have heq : (fun y ↦ b y ^ 2 * Y 0) = fun y ↦ (b y * b y) * Y 0 := by funext y; ring
    rw [heq, ((hb_d.hasFDerivAt.fun_mul hb_d.hasFDerivAt).mul_const (Y 0)).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, hb_fd z hz v]
    ring
  let α₁ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ := fun w ↦ a₁ w • baseTheta1 f w
  let α₂ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
    fun w ↦ (b w * a₁ w) • baseTheta2 f w + (b w * a₁ w * H w) • baseTheta1 f w
  let α₃ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
    fun w ↦ (b w ^ 2 * a₁ w) • baseTheta3 f w + (b w ^ 2 * a₁ w * H w) • baseTheta2 f w +
      (b w ^ 2 * a₁ w * H w ^ 2 / 2) • baseTheta1 f w
  let γ0 : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ := fun w ↦ α₁ w - (Y 1 / b w) • baseTheta4 f w
  let γ1 : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ := fun w ↦ -α₂ w - (Y 2 / b w) • baseTheta4 f w
  let γ2 : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ := fun w ↦ α₃ w - (b w ^ 2 * Y 0) • baseTheta4 f w
  have hα1_d : DifferentiableAt ℝ α₁ z := ha_d.smul ht1_d
  have hα2_d : DifferentiableAt ℝ α₂ z := (hba_d.smul ht2_d).add (hbaH_d.smul ht1_d)
  have hα3_d : DifferentiableAt ℝ α₃ z :=
    ((hb2a_d.smul ht3_d).add (hb2aH_d.smul ht2_d)).add (hb2aH2_d.smul ht1_d)
  have hdγ0 : extDeriv γ0 z ![Pi.single j 1, Pi.single k 1] =
      -(1 / b z) * wedge11 (α₂ z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) := by
    change extDeriv (α₁ - (fun y ↦ Y 1 / b y) • baseTheta4 f) z _ = _
    rw [TauCeti.extDeriv_sub hα1_d ((hdiv_d (Y 1)).smul ht4_d),
      ContinuousAlternatingMap.sub_apply,
      show extDeriv ((fun y ↦ Y 1 / b y) • baseTheta4 f) z =
        extDeriv (fun y ↦ (Y 1 / b y) • baseTheta4 f y) z from rfl,
      extDeriv_smul_baseTheta4_eq_zero (hdiv_d (Y 1)) ht4_d (hcl z hz) (hinvb_fd (Y 1)), sub_zero,
      show extDeriv α₁ z = extDeriv (fun y ↦ a₁ y • baseTheta1 f y) z from rfl,
      extDeriv_scalar_smul_theta1 hfz hi3z ha_d ht1_d ha_fd']
    simp only [α₂, wedge11_def, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, fin1_const_eq_vec]
    field_simp; ring
  have hdγ1 : extDeriv γ1 z ![Pi.single j 1, Pi.single k 1] =
      (1 / b z) * wedge11 (α₃ z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) := by
    change extDeriv (-α₂ - (fun y ↦ Y 2 / b y) • baseTheta4 f) z _ = _
    rw [TauCeti.extDeriv_sub hα2_d.neg ((hdiv_d (Y 2)).smul ht4_d),
      ContinuousAlternatingMap.sub_apply,
      show extDeriv ((fun y ↦ Y 2 / b y) • baseTheta4 f) z =
        extDeriv (fun y ↦ (Y 2 / b y) • baseTheta4 f y) z from rfl,
      extDeriv_smul_baseTheta4_eq_zero (hdiv_d (Y 2)) ht4_d (hcl z hz) (hinvb_fd (Y 2)), sub_zero,
      show extDeriv (-α₂) z = extDeriv (fun y ↦ -α₂ y) z from rfl,
      extDeriv_neg_oneForm, ContinuousAlternatingMap.neg_apply]
    change -(extDeriv ((fun y ↦ b y * a₁ y) • baseTheta2 f +
        (fun y ↦ b y * a₁ y * H y) • baseTheta1 f) z _) = _
    rw [extDeriv_add (hba_d.smul ht2_d) (hbaH_d.smul ht1_d), ContinuousAlternatingMap.add_apply,
      show extDeriv ((fun y ↦ b y * a₁ y) • baseTheta2 f) z =
        extDeriv (fun y ↦ (b y * a₁ y) • baseTheta2 f y) z from rfl,
      extDeriv_scalar_smul_theta2 hfz hi3z hba_d ht2_d hba_fd,
      show extDeriv ((fun y ↦ b y * a₁ y * H y) • baseTheta1 f) z =
        extDeriv (fun y ↦ (b y * a₁ y * H y) • baseTheta1 f y) z from rfl,
      extDeriv_scalar_smul_theta1 hfz hi3z hbaH_d ht1_d hbaH_fd]
    simp only [α₃, wedge11_def, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, fin1_const_eq_vec]
    field_simp; ring
  have hdγ2 : extDeriv γ2 z ![Pi.single j 1, Pi.single k 1] =
      b z ^ 2 * wedge11 (α₁ z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) := by
    change extDeriv (α₃ - (fun y ↦ b y ^ 2 * Y 0) • baseTheta4 f) z _ = _
    rw [TauCeti.extDeriv_sub hα3_d (((hb_d.fun_pow 2).mul_const (Y 0)).smul ht4_d),
      ContinuousAlternatingMap.sub_apply,
      show extDeriv ((fun y ↦ b y ^ 2 * Y 0) • baseTheta4 f) z =
        extDeriv (fun y ↦ (b y ^ 2 * Y 0) • baseTheta4 f y) z from rfl,
      extDeriv_smul_baseTheta4_eq_zero ((hb_d.fun_pow 2).mul_const (Y 0)) ht4_d
        (hcl z hz) hb2y_fd, sub_zero]
    change extDeriv (((fun y ↦ b y ^ 2 * a₁ y) • baseTheta3 f +
        (fun y ↦ b y ^ 2 * a₁ y * H y) • baseTheta2 f) +
        (fun y ↦ b y ^ 2 * a₁ y * H y ^ 2 / 2) • baseTheta1 f) z _ = _
    rw [extDeriv_add ((hb2a_d.smul ht3_d).add (hb2aH_d.smul ht2_d)) (hb2aH2_d.smul ht1_d),
      ContinuousAlternatingMap.add_apply,
      extDeriv_add (hb2a_d.smul ht3_d) (hb2aH_d.smul ht2_d), ContinuousAlternatingMap.add_apply,
      show extDeriv ((fun y ↦ b y ^ 2 * a₁ y) • baseTheta3 f) z =
        extDeriv (fun y ↦ (b y ^ 2 * a₁ y) • baseTheta3 f y) z from rfl,
      extDeriv_scalar_smul_theta3 hfz hi3z h6ev (hi12 z hzU) hb2a_d ht3_d hb2a_fd,
      show extDeriv ((fun y ↦ b y ^ 2 * a₁ y * H y) • baseTheta2 f) z =
        extDeriv (fun y ↦ (b y ^ 2 * a₁ y * H y) • baseTheta2 f y) z from rfl,
      extDeriv_scalar_smul_theta2 hfz hi3z hb2aH_d ht2_d hb2aH_fd,
      show extDeriv ((fun y ↦ b y ^ 2 * a₁ y * H y ^ 2 / 2) • baseTheta1 f) z =
        extDeriv (fun y ↦ (b y ^ 2 * a₁ y * H y ^ 2 / 2) • baseTheta1 f y) z from rfl,
      extDeriv_scalar_smul_theta1 hfz hi3z hb2aH2_d ht1_d hb2aH2_fd]
    simp only [α₁, wedge11_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul, fin1_const_eq_vec]
    ring
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hfd_Φ (m : Fin 4) (v : Fin 3 → ℝ) :
      fderiv ℝ (fun u ↦ thm32Phi f H b a₁ m z u) Y v =
        ![-(baseTheta4 f z ![Pi.single m 1] / b z) * v 1,
          -(baseTheta4 f z ![Pi.single m 1] / b z) * v 2,
          -(b z ^ 2 * baseTheta4 f z ![Pi.single m 1]) * v 0] := by
    have heq : (fun u : Fin 3 → ℝ ↦ thm32Phi f H b a₁ m z u) = fun u ↦
        ![α₁ z ![Pi.single m 1] + ((-(baseTheta4 f z ![Pi.single m 1] / b z)) • p1) u,
          -(α₂ z ![Pi.single m 1]) + ((-(baseTheta4 f z ![Pi.single m 1] / b z)) • p2) u,
          α₃ z ![Pi.single m 1] + ((-(b z ^ 2 * baseTheta4 f z ![Pi.single m 1])) • p0) u] := by
      ext u i; fin_cases i <;> simp [thm32Phi, α₁, α₂, α₃, p0, p1, p2, smul_eq_mul] <;> ring
    rw [heq, fderiv_fin3_affine]
    ext i; fin_cases i <;> simp [p0, p1, p2, smul_eq_mul]
  have hΦ0 (m : Fin 4) : thm32Phi f H b a₁ m z Y 0 =
      a₁ z * baseTheta1 f z ![Pi.single m 1] - (Y 1 / b z) * baseTheta4 f z ![Pi.single m 1] := by
    change (a₁ z • baseTheta1 f z) ![Pi.single m 1] -
      (Y 1 / b z) * baseTheta4 f z ![Pi.single m 1] = _
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hΦ1 (m : Fin 4) : thm32Phi f H b a₁ m z Y 1 =
      -((b z * a₁ z) * baseTheta2 f z ![Pi.single m 1] +
        (b z * a₁ z * H z) * baseTheta1 f z ![Pi.single m 1]) -
        (Y 2 / b z) * baseTheta4 f z ![Pi.single m 1] := by
    change -(((b z * a₁ z) • baseTheta2 f z +
      (b z * a₁ z * H z) • baseTheta1 f z) ![Pi.single m 1]) -
      (Y 2 / b z) * baseTheta4 f z ![Pi.single m 1] = _
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hΦ2 (m : Fin 4) : thm32Phi f H b a₁ m z Y 2 =
      ((b z ^ 2 * a₁ z) * baseTheta3 f z ![Pi.single m 1] +
        (b z ^ 2 * a₁ z * H z) * baseTheta2 f z ![Pi.single m 1] +
        (b z ^ 2 * a₁ z * H z ^ 2 / 2) * baseTheta1 f z ![Pi.single m 1]) -
        (b z ^ 2 * Y 0) * baseTheta4 f z ![Pi.single m 1] := by
    change (((b z ^ 2 * a₁ z) • baseTheta3 f z + (b z ^ 2 * a₁ z * H z) • baseTheta2 f z +
      (b z ^ 2 * a₁ z * H z ^ 2 / 2) • baseTheta1 f z) ![Pi.single m 1]) -
      (b z ^ 2 * Y 0) * baseTheta4 f z ![Pi.single m 1] = _
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ext a
  simp only [Pi.add_apply]
  fin_cases a
  · refine frob_curv_comp (hα1_d.sub ((hdiv_d (Y 1)).smul ht4_d)) j k ?_
    erw [hdγ0, congrFun (hfd_Φ k (thm32Phi f H b a₁ j z Y)) 0,
      congrFun (hfd_Φ j (thm32Phi f H b a₁ k z Y)) 0]
    change -(1 / b z) * wedge11 (α₂ z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) +
      (-(baseTheta4 f z ![Pi.single k 1] / b z) * thm32Phi f H b a₁ j z Y 1) -
      (-(baseTheta4 f z ![Pi.single j 1] / b z) * thm32Phi f H b a₁ k z Y 1) = 0
    rw [hΦ1 j, hΦ1 k]
    simp only [α₂, wedge11_def, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, fin1_const_eq_vec]
    field_simp; ring
  · refine frob_curv_comp (hα2_d.neg.sub ((hdiv_d (Y 2)).smul ht4_d)) j k ?_
    erw [hdγ1, congrFun (hfd_Φ k (thm32Phi f H b a₁ j z Y)) 1,
      congrFun (hfd_Φ j (thm32Phi f H b a₁ k z Y)) 1]
    change (1 / b z) * wedge11 (α₃ z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) +
      (-(baseTheta4 f z ![Pi.single k 1] / b z) * thm32Phi f H b a₁ j z Y 2) -
      (-(baseTheta4 f z ![Pi.single j 1] / b z) * thm32Phi f H b a₁ k z Y 2) = 0
    rw [hΦ2 j, hΦ2 k]
    simp only [α₃, wedge11_def, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, fin1_const_eq_vec]
    field_simp; ring
  · refine frob_curv_comp (hα3_d.sub (((hb_d.fun_pow 2).mul_const (Y 0)).smul ht4_d)) j k ?_
    erw [hdγ2, congrFun (hfd_Φ k (thm32Phi f H b a₁ j z Y)) 2,
      congrFun (hfd_Φ j (thm32Phi f H b a₁ k z Y)) 2]
    change b z ^ 2 * wedge11 (α₁ z) (baseTheta4 f z) (Pi.single j 1) (Pi.single k 1) +
      (-(b z ^ 2 * baseTheta4 f z ![Pi.single k 1]) * thm32Phi f H b a₁ j z Y 0) -
      (-(b z ^ 2 * baseTheta4 f z ![Pi.single j 1]) * thm32Phi f H b a₁ k z Y 0) = 0
    rw [hΦ0 j, hΦ0 k]
    simp only [α₁, wedge11_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul, fin1_const_eq_vec]
    ring

private lemma thm32_step_frob {U : Set Jet2} {z₀ : Jet2} {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hB_sub : Metric.ball z₀ r₂ ⊆ U) {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {abar : ℝ → ℝ} {H b a₁ φ : Jet2 → ℝ}
    (hH_sm : ContDiffOn ℝ ∞ H (Metric.ball z₀ r₂)) (hb_sm : ContDiffOn ℝ ∞ b (Metric.ball z₀ r₂))
    (ha₁_sm : ContDiffOn ℝ ∞ a₁ (Metric.ball z₀ r₂))
    (hi3 : ∀ z ∈ U, invI3 f z ≠ 0) (hi6 : ∀ z ∈ U, invI6 f z = 0)
    (hi12 : ∀ z ∈ U, invI12 f z = 0)
    (hcl4 : ∀ z ∈ Metric.ball z₀ r₂, extDeriv (baseTheta4 f) z = 0)
    (hH_fd : ∀ z ∈ Metric.ball z₀ r₂, ∀ v : Jet2,
      fderiv ℝ H z v = ((H z ^ 2 - invK f z) / 2) * baseTheta4 f z ![v])
    (hb_fd : ∀ z ∈ Metric.ball z₀ r₂, ∀ v : Jet2,
      fderiv ℝ b z v = -(H z * b z) * baseTheta4 f z ![v])
    (ha₁_fd : ∀ z ∈ Metric.ball z₀ r₂, ∀ v : Jet2,
      fderiv ℝ a₁ z v = a₁ z * (H z * baseTheta4 f z ![v] - basePi0 f z ![v]))
    (hb_aux : ∀ z ∈ Metric.ball z₀ r₂, 0 < b z ∧ b z = abar (φ z))
    (hφ_eq : ∀ z ∈ Metric.ball z₀ r₂,
      totalDeriv f φ z = -invJ3 f z / b z ∧ partialU φ z = -invI7 f z / b z ∧
      partialP φ z = -invI4 f z / b z ∧ partialQ φ z = 0) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r₂ ∧ ∃ ψ χ η : Jet2 → ℝ,
      ContDiffOn ℝ ∞ ψ (Metric.ball z₀ r') ∧ ContDiffOn ℝ ∞ χ (Metric.ball z₀ r') ∧
      ContDiffOn ℝ ∞ η (Metric.ball z₀ r') ∧
      ∀ z ∈ Metric.ball z₀ r',
        partialQ ψ z = 0 ∧ partialQ χ z = 0 ∧
        χ z = totalDeriv f ψ z / totalDeriv f φ z ∧
        η z = totalDeriv f χ z / totalDeriv f φ z ∧
        let fbar := abar (φ z) ^ 3 * ψ z
        totalDeriv f η z = -(invJ3 f z / b z) * fbar ∧
        partialU η z =
          ((H z + invI5 f z) ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z -
            (invI7 f z / b z) * fbar ∧
        partialP η z =
          ((H z + invI5 f z) / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z -
            (invI4 f z / b z) * fbar ∧
        partialQ η z = b z ^ 2 * a₁ z / invJ3 f z ^ 2 ∧
        totalDeriv f χ z = -(invJ3 f z / b z) * η z ∧
        partialU χ z = -(H z + invI5 f z) * b z * a₁ z - (invI7 f z / b z) * η z ∧
        partialP χ z = -(b z * a₁ z / invJ3 f z) - (invI4 f z / b z) * η z ∧
        invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) ∧
        partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z ∧
        partialP ψ z = -(invI4 f z / b z) * χ z := by
  let B₂ := Metric.ball z₀ r₂
  have hfB : ContDiffOn ℝ ∞ f B₂ := hf.mono hB_sub
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := contDiffOn_coframeForms Metric.isOpen_ball hfB
    (fun z hz ↦ hi3 z (hB_sub hz))
  have hΦ : ∀ k : Fin 4, ContDiffOn ℝ ∞
      (fun p : Jet2 × (Fin 3 → ℝ) ↦ thm32Phi f H b a₁ k p.1 p.2) (B₂ ×ˢ Set.univ) := by
    intro k
    have hp1 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht1 (Pi.single k 1))
    have hp2 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht2 (Pi.single k 1))
    have hp3 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht3 (Pi.single k 1))
    have hp4 := contDiffOn_prod_fst (d := 3) (contDiffOn_oneForm_eval ht4 (Pi.single k 1))
    have hpH := contDiffOn_prod_fst (d := 3) hH_sm
    have hpb := contDiffOn_prod_fst (d := 3) hb_sm
    have hpa := contDiffOn_prod_fst (d := 3) ha₁_sm
    have hpb_ne : ∀ p ∈ B₂ ×ˢ (Set.univ : Set (Fin 3 → ℝ)), b p.1 ≠ 0 :=
      fun p hp ↦ (hb_aux p.1 hp.1).1.ne'
    have hy0 := contDiffOn_prod_snd_coord (B := B₂) (d := 3) 0
    have hy1 := contDiffOn_prod_snd_coord (B := B₂) (d := 3) 1
    have hy2 := contDiffOn_prod_snd_coord (B := B₂) (d := 3) 2
    rw [contDiffOn_pi]
    intro a; fin_cases a
    · exact (hpa.mul hp1).sub ((hy1.div hpb hpb_ne).mul hp4)
    · exact (((hpb.mul hpa).mul hp2).add (((hpb.mul hpa).mul hpH).mul hp1)).neg.sub
        ((hy2.div hpb hpb_ne).mul hp4)
    · exact ((((hpb.pow 2).mul hpa).mul hp3).add
        ((((hpb.pow 2).mul hpa).mul hpH).mul hp2)).add
        (((((hpb.pow 2).mul hpa).mul (hpH.pow 2)).div contDiffOn_const
          (fun _ _ ↦ by norm_num)).mul hp1) |>.sub (((hpb.pow 2).mul hy0).mul hp4)
  have hcurv := thm32_frob_curv hB_sub hf hH_sm hb_sm ha₁_sm hi3 hi6 hi12 hcl4
    hH_fd hb_fd (fun z hz ↦ (hb_aux z hz).1) ha₁_fd
  obtain ⟨r', hr'_pos, hr'_le, Y, hY_sm, _, hY_pde⟩ :=
    exists_smooth_pfaffian_vec_ball hr₂ hΦ hcurv 0
  let ψ : Jet2 → ℝ := fun z ↦ Y z 0
  let χ : Jet2 → ℝ := fun z ↦ Y z 1
  let η : Jet2 → ℝ := fun z ↦ Y z 2
  have hψ_sm : ContDiffOn ℝ ∞ ψ (Metric.ball z₀ r') := (contDiffOn_pi.mp hY_sm) 0
  have hχ_sm : ContDiffOn ℝ ∞ χ (Metric.ball z₀ r') := (contDiffOn_pi.mp hY_sm) 1
  have hη_sm : ContDiffOn ℝ ∞ η (Metric.ball z₀ r') := (contDiffOn_pi.mp hY_sm) 2
  refine ⟨r', hr'_pos, hr'_le, ψ, χ, η, hψ_sm, hχ_sm, hη_sm, fun z hz ↦ ?_⟩
  have hzB : z ∈ B₂ := Metric.ball_subset_ball hr'_le hz
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr (hi3 z (hB_sub hzB))
  obtain ⟨hb_pos, hba⟩ := hb_aux z hzB
  have hbne : b z ≠ 0 := hb_pos.ne'
  have hpart (a : Fin 3) (k : Fin 4) : jet2Partial k (fun w ↦ Y w a) z =
      thm32Phi f H b a₁ k z (Y z) a := congrFun (hY_pde z hz k) a
  obtain ⟨_, huψ, hpψ, hqψ, htdψ⟩ := coframeDeriv_of_combo (f := f)
    (diffAt_of_contDiffOn Metric.isOpen_ball hψ_sm hz) (a₁ z) 0 0 (-(χ z / b z)) 0 fun k ↦ by
      have hk : jet2Partial k (fun w ↦ Y w 0) z =
          a₁ z * baseTheta1 f z ![Pi.single k 1] -
            (χ z / b z) * baseTheta4 f z ![Pi.single k 1] := by
        rw [hpart 0 k]
        change (a₁ z • baseTheta1 f z) ![Pi.single k 1] -
          (χ z / b z) * baseTheta4 f z ![Pi.single k 1] = _
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      dsimp only [ψ]; rw [hk]; ring
  obtain ⟨_, huχ, hpχ, hqχ, htdχ⟩ := coframeDeriv_of_combo (f := f)
    (diffAt_of_contDiffOn Metric.isOpen_ball hχ_sm hz) (-(b z * a₁ z * H z)) (-(b z * a₁ z)) 0
    (-(η z / b z)) 0 fun k ↦ by
      have hk : jet2Partial k (fun w ↦ Y w 1) z =
          -((b z * a₁ z) * baseTheta2 f z ![Pi.single k 1] +
            (b z * a₁ z * H z) * baseTheta1 f z ![Pi.single k 1]) -
            (η z / b z) * baseTheta4 f z ![Pi.single k 1] := by
        rw [hpart 1 k]
        change -(((b z * a₁ z) • baseTheta2 f z +
          (b z * a₁ z * H z) • baseTheta1 f z) ![Pi.single k 1]) -
          (η z / b z) * baseTheta4 f z ![Pi.single k 1] = _
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul]
      dsimp only [χ]; rw [hk]; ring
  obtain ⟨_, huη, hpη, hqη, htdη⟩ := coframeDeriv_of_combo (f := f)
    (diffAt_of_contDiffOn Metric.isOpen_ball hη_sm hz)
    (b z ^ 2 * a₁ z * H z ^ 2 / 2) (b z ^ 2 * a₁ z * H z) (b z ^ 2 * a₁ z)
    (-(b z ^ 2 * ψ z)) 0 fun k ↦ by
      have hk : jet2Partial k (fun w ↦ Y w 2) z =
          ((b z ^ 2 * a₁ z) * baseTheta3 f z ![Pi.single k 1] +
            (b z ^ 2 * a₁ z * H z) * baseTheta2 f z ![Pi.single k 1] +
            (b z ^ 2 * a₁ z * H z ^ 2 / 2) * baseTheta1 f z ![Pi.single k 1]) -
            (b z ^ 2 * ψ z) * baseTheta4 f z ![Pi.single k 1] := by
        rw [hpart 2 k]
        change (((b z ^ 2 * a₁ z) • baseTheta3 f z + (b z ^ 2 * a₁ z * H z) • baseTheta2 f z +
          (b z ^ 2 * a₁ z * H z ^ 2 / 2) • baseTheta1 f z) ![Pi.single k 1]) -
          (b z ^ 2 * ψ z) * baseTheta4 f z ![Pi.single k 1] = _
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul]
      dsimp only [η]; rw [hk]; ring
  obtain ⟨htdφ, huφ, hpφ, hqφ⟩ := hφ_eq z hzB
  have hqψ0 : partialQ ψ z = 0 := by rw [hqψ]; ring
  have hqχ0 : partialQ χ z = 0 := by rw [hqχ]; ring
  have hxψ := partialX_psi_of_coframe φ ψ χ (a₁ z) (-invJ3 f z / b z) hqφ hqψ0
    (by rw [huψ, huφ]; field_simp; ring) (by rw [hpψ, hpφ]; ring) htdφ (by rw [htdψ]; ring)
  refine ⟨hqψ0, hqχ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxψ, ?_⟩
  · rw [htdψ, htdφ]; field_simp; ring
  · rw [htdχ, htdφ]; field_simp; ring
  · rw [htdη, ← hba]; field_simp; ring
  · rw [huη, ← hba]; field_simp; ring
  · rw [hpη, ← hba]; field_simp; ring
  · rw [hqη]; ring
  · rw [htdχ]; ring
  · rw [huχ]; ring
  · rw [hpχ]; ring
  · rw [htdψ, huψ]; field_simp; ring
  · rw [hpψ]; ring

/-- Given a smooth scalar third-order ODE $u''' = f(x, u, p, q)$ on an open set `U` satisfying
`SatisfiesTheorem32InvariantsOn U f`, around every `z₀ ∈ U` there exist an open neighborhood
`V ⊆ U` of `z₀`, a smooth coefficient `abar : ℝ → ℝ`, and a contact transformation `(φ, ψ, χ)`
on `Jet1` realizing contact equivalence on `V` to `canonicalL41 abar` with `abar` smooth and
satisfying `IsAdmissibleL41Coeff abar (φ (projJet1 z))` on `V`. -/
theorem theorem_3_2_sufficient {U : Set Jet2} (hU : IsOpen U) {z₀ : Jet2} (hz₀ : z₀ ∈ U)
    {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hinv : SatisfiesTheorem32InvariantsOn U f) :
    ∃ V ⊆ U, IsOpen V ∧ z₀ ∈ V ∧
      ∃ (abar : ℝ → ℝ) (φ ψ χ : Jet1 → ℝ),
        IsContactEquivOn V f (canonicalL41 abar) φ ψ χ ∧
        ∀ z ∈ V, ContDiffAt ℝ ∞ abar (φ (projJet1 z)) ∧
          IsAdmissibleL41Coeff abar (φ (projJet1 z)) := by
  obtain ⟨r, hr, hB_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hinv_u := (satisfiesTheorem32InvariantsOn_iff U f).mp hinv
  obtain ⟨r₂, abar, H, b, φ, hr₂_pos, hr₂_le, hH_sm, hb_sm, hφ_sm, hric1, hric2⟩ :=
    thm32_riccati_submersion hr hB_sub hf hinv
  let B₂ := Metric.ball z₀ r₂
  have hB₂_sub : B₂ ⊆ U := (Metric.ball_subset_ball hr₂_le).trans hB_sub
  have hfB₂ : ContDiffOn ℝ ∞ f B₂ := hf.mono hB₂_sub
  have hcl := closed_pi0_theta4_of_vanish Metric.isOpen_ball hB₂_sub hf
    (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hinv_u z hz).2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.1)
    (fun z hz ↦ (hinv_u z hz).2.2.2.2.1) (fun z hz ↦ (hinv_u z hz).2.2.2.2.2.1)
  obtain ⟨_, _, _, ht4, _⟩ := contDiffOn_coframeForms Metric.isOpen_ball hfB₂
    (fun z hz ↦ (hinv_u z (hB₂_sub hz)).1)
  have hcl_H : ∀ z ∈ B₂, extDeriv (fun y ↦ H y • baseTheta4 f y) z = 0 := by
    intro z hz
    ext a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha]
    exact extDeriv_smul_baseTheta4_eq_zero (diffAt_of_contDiffOn Metric.isOpen_ball hH_sm hz)
      (diffAt_of_contDiffOn Metric.isOpen_ball ht4 hz) (hcl z hz).2 (hric1 z hz).1 (a 0) (a 1)
  obtain ⟨a₁, ha₁_sm, ha₁_eq⟩ := integrate_a1_of_H hB₂_sub hfB₂ hH_sm (fun z hz ↦ (hinv_u z hz).1)
    (fun z hz ↦ (hcl z hz).1) hcl_H
  obtain ⟨r', hr'_pos, hr'_le, ψ, χ, η, hψ_sm, hχ_sm, hη_sm, h5_eq⟩ :=
    thm32_step_frob hr₂_pos hB₂_sub hf hH_sm hb_sm ha₁_sm
      (fun z hz ↦ (hinv_u z hz).1) (fun z hz ↦ (hinv_u z hz).2.1)
      (fun z hz ↦ (hinv_u z hz).2.2.2.2.2.1) (fun z hz ↦ (hcl z hz).2)
      (fun z hz ↦ (hric1 z hz).1) (fun z hz ↦ (hric1 z hz).2.1)
      (fun z hz ↦ (ha₁_eq z hz).2.1)
      (fun z hz ↦ ⟨(hric2 z hz).1, (hric2 z hz).2.1⟩)
      (fun z hz ↦ ⟨(hric2 z hz).2.2.2.2.2.1, (hric2 z hz).2.2.2.2.2.2.1,
        (hric2 z hz).2.2.2.2.2.2.2.1, (hric1 z hz).2.2.2.2⟩)
  let B' := Metric.ball z₀ r'
  have hB'_sub : B' ⊆ B₂ := Metric.ball_subset_ball hr'_le
  obtain ⟨UH, H₀, hUH, hH₀_sm, hpH, hH_lift, hH_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) (hH_sm.mono hB'_sub) (fun z hz ↦ (hric1 z (hB'_sub hz)).2.2.1)
  obtain ⟨Ub, b₀, hUb, hb₀_sm, hpb, hb_lift, hb_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) (hb_sm.mono hB'_sub) (fun z hz ↦ (hric1 z (hB'_sub hz)).2.2.2.1)
  obtain ⟨Ua, a₁₀, hUa, ha₁₀_sm, hpa, ha₁_lift, ha₁_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) (ha₁_sm.mono hB'_sub) (fun z hz ↦ (ha₁_eq z (hB'_sub hz)).2.2.2.2.2)
  obtain ⟨Uφ, φ₀, hUφ, hφ₀_sm, hpφ, hφ_lift, hφ_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) (hφ_sm.mono hB'_sub) (fun z hz ↦ (hric1 z (hB'_sub hz)).2.2.2.2)
  obtain ⟨Uψ, ψ₀, hUψ, hψ₀_sm, hpψ, hψ_lift, hψ_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) hψ_sm (fun z hz ↦ (h5_eq z hz).1)
  obtain ⟨Uχ, χ₀, hUχ, hχ₀_sm, hpχ, hχ_lift, hχ_cg⟩ := projJet1_congr_on_ball hr'_pos
    (f := f) hχ_sm (fun z hz ↦ (h5_eq z hz).2.1)
  let U₁ := UH ∩ Ub ∩ Ua ∩ Uφ ∩ Uψ ∩ Uχ
  let V := Metric.ball z₀ (r' / 2)
  have hU₁ : IsOpen U₁ := ((((hUH.inter hUb).inter hUa).inter hUφ).inter hUψ).inter hUχ
  have hV_sub_B' : V ⊆ B' := Metric.ball_subset_ball (half_le_self hr'_pos.le)
  have hV_sub : V ⊆ U := hV_sub_B'.trans (hB'_sub.trans hB₂_sub)
  have hproj : ∀ z ∈ V, projJet1 z ∈ U₁ :=
    fun z hz ↦ ⟨⟨⟨⟨⟨hpH z hz, hpb z hz⟩, hpa z hz⟩, hpφ z hz⟩, hpψ z hz⟩, hpχ z hz⟩
  have hsol : IsProp42PdeSolutionOn V f abar
      (fun z ↦ H₀ (projJet1 z)) (fun z ↦ b₀ (projJet1 z)) (fun z ↦ a₁₀ (projJet1 z))
      (fun z ↦ φ₀ (projJet1 z)) (fun z ↦ ψ₀ (projJet1 z)) (fun z ↦ χ₀ (projJet1 z)) η := by
    refine ⟨hH_lift, hb_lift, ha₁_lift, hφ_lift, hψ_lift, hχ_lift, hη_sm.mono hV_sub_B',
      fun z hz ↦ ?_⟩
    have hzB' : z ∈ B' := hV_sub_B' hz
    have hzB₂ : z ∈ B₂ := hB'_sub hzB'
    obtain ⟨eH, _, _, _, eqH, etdH⟩ := hH_cg z hz
    obtain ⟨eb, _, _, _, eqb, etdb⟩ := hb_cg z hz
    obtain ⟨ea, _, eua, epa, eqa, etda⟩ := ha₁_cg z hz
    obtain ⟨eφ, exφ, euφ, epφ, eqφ, etdφ⟩ := hφ_cg z hz
    obtain ⟨eψ, exψ, euψ, epψ, eqψ, etdψ⟩ := hψ_cg z hz
    obtain ⟨eχ, exχ, euχ, epχ, eqχ, etdχ⟩ := hχ_cg z hz
    obtain ⟨_, _, hq_H, hq_b, hq_φ⟩ := hric1 z hzB₂
    obtain ⟨hb_pos, hba, hHab, htd_H, htd_b, htd_φ, hu_φ, hp_φ, hcd_a, _⟩ := hric2 z hzB₂
    obtain ⟨ha_pos, _, htd_a, hu_a, hp_a, hq_a⟩ := ha₁_eq z hzB₂
    obtain ⟨hq_ψ, hq_χ, hχ_eq, hη_eq, htd_η, hu_η, hp_η, hq_η,
      htd_χ, hu_χ, hp_χ, hψu, hx_ψ, hp_ψ⟩ := h5_eq z hzB'
    dsimp only
    rw [eH, eb, ea, eφ, eψ, eχ, exψ, exφ, eqH, etdH, eqb, etdb, eua, epa, eqa, etda,
      euφ, epφ, eqφ, etdφ, euψ, epψ, eqψ, etdψ, euχ, epχ, eqχ, etdχ]
    exact ⟨hcd_a, hq_H, hq_b, hq_a, hq_φ, hq_ψ, hq_χ, ha_pos.ne', hb_pos.ne',
      (hinv_u z (hV_sub hz)).1, hba, hHab, hχ_eq, hη_eq, htd_H, htd_b, htd_a, hu_a, hp_a,
      htd_φ, hu_φ, hp_φ, htd_η, hu_η, hp_η, hq_η, htd_χ, hu_χ, hp_χ, hψu, hx_ψ, hp_ψ⟩
  refine ⟨V, hV_sub, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr'_pos),
    abar, φ₀, ψ₀, χ₀, ?_, fun z hz ↦ ?_⟩
  · exact (prop42_construct_contact_equiv hU₁ Metric.isOpen_ball (hf.mono hV_sub)
      (hH₀_sm.mono fun _ hw ↦ hw.1.1.1.1.1) (hb₀_sm.mono fun _ hw ↦ hw.1.1.1.1.2)
      (ha₁₀_sm.mono fun _ hw ↦ hw.1.1.1.2) (hφ₀_sm.mono fun _ hw ↦ hw.1.1.2)
      (hψ₀_sm.mono fun _ hw ↦ hw.1.2) (hχ₀_sm.mono fun _ hw ↦ hw.2) hproj hsol).2
  · obtain ⟨_, _, _, _, _, _, _, _, hcd_a, hadm_a⟩ := hric2 z (hB'_sub (hV_sub_B' hz))
    rw [(hφ_cg z hz).1]
    exact ⟨hcd_a, hadm_a⟩

end Papers.arxiv_2605_06704
