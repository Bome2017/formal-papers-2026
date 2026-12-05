module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_05680.PrimaryODE
public import Papers.arxiv_2602_05680.PeriodicOrbits

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# SH357 Equation, Appendix E Variational Principle, and `ac`-Boussinesq System

Formalizes Section 5 (the SH357 equation `(1.20)`, `(5.1)`–`(5.3)`, the Case-1 disproof and sharp
repair of Lemma 5.1 / `(5.4)`, and the moving orthonormal frame `(t, n)`), Appendix E (the
constrained variational characterization `∇H = k ∇A`, `H_k = k A_k`, and the SH357
linear-parameter Hamiltonian splitting `H₀ - μ H₁ - a H₂ - b H₃`), and Section 6 (the
`ac`-Boussinesq moving-frame reduction `(1.24)`–`(1.27)`, `(6.1)`–`(6.8)`, Hamiltonian and
ensemble action conservation laws, and `H_k = k A_k`, `H_{kk} = A_k + k A_{kk}`). All results
are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter Matrix MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

/-! ### 1. Section 5: SH357 Equation, Lemma 5.1, and Moving Orthonormal Frame -/

section SH357AndLemma51

/-- SH357 potential `V(u) = (1/2)(1 - μ) u² + (1/4) a u⁴ - (1/6) b u⁶ + (1/8) u⁸` (`(1.20)`). -/
noncomputable def sh357Potential (μ a b u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - μ) * u ^ 2 + (1 / 4 : ℝ) * a * u ^ 4 -
    (1 / 6 : ℝ) * b * u ^ 6 + (1 / 8 : ℝ) * u ^ 8

theorem sh357Potential_def (μ a b : ℝ) :
    sh357Potential μ a b = fun u ↦ (1 / 2 : ℝ) * (1 - μ) * u ^ 2 +
      (1 / 4 : ℝ) * a * u ^ 4 - (1 / 6 : ℝ) * b * u ^ 6 + (1 / 8 : ℝ) * u ^ 8 := by rfl

@[simp] theorem sh357Potential_apply (μ a b u : ℝ) :
    sh357Potential μ a b u = 2⁻¹ * (1 - μ) * u ^ 2 + 4⁻¹ * a * u ^ 4 -
      6⁻¹ * b * u ^ 6 + 8⁻¹ * u ^ 8 := by rw [sh357Potential_def]; simp only [one_div]

/-- SH357 nonlinearity `V'(u) = (1 - μ) u + a u³ - b u⁵ + u⁷` from `(5.1)`. -/
noncomputable def sh357Deriv (μ a b u : ℝ) : ℝ :=
  (1 - μ) * u + a * u ^ 3 - b * u ^ 5 + u ^ 7

theorem sh357Deriv_def (μ a b : ℝ) :
    sh357Deriv μ a b = fun u ↦ (1 - μ) * u + a * u ^ 3 - b * u ^ 5 + u ^ 7 := by rfl

@[simp] theorem sh357Deriv_apply (μ a b u : ℝ) :
    sh357Deriv μ a b u = (1 - μ) * u + a * u ^ 3 - b * u ^ 5 + u ^ 7 := by rfl

/-- Pointwise derivative of `sh357Potential μ a b` equals `sh357Deriv μ a b`. -/
theorem hasDerivAt_sh357Potential (μ a b u : ℝ) :
    HasDerivAt (sh357Potential μ a b) (sh357Deriv μ a b u) u := by
  have h := ((((hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * (1 - μ))).add
    ((hasDerivAt_pow 4 u).const_mul ((1 / 4 : ℝ) * a))).sub
    ((hasDerivAt_pow 6 u).const_mul ((1 / 6 : ℝ) * b))).add
    ((hasDerivAt_pow 8 u).const_mul (1 / 8 : ℝ))
  refine h.congr_deriv ?_; rw [sh357Deriv_def]; ring

/-- Equivalence between `fourthOrderResidual 2 (sh357Deriv μ a b)` and `(5.1)`. -/
theorem fourthOrderResidual_sh357_iff (μ a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fourthOrderResidual 2 (sh357Deriv μ a b) u x = 0 ↔
      iteratedDeriv 4 u x + 2 * iteratedDeriv 2 u x + (1 - μ) * u x +
        a * u x ^ 3 - b * u x ^ 5 + u x ^ 7 = 0 := by
  rw [fourthOrderResidual_def, sh357Deriv_def]; constructor <;> intro h <;> linarith

/-- SH357 energy functional `(5.2)` on `[l, r]`:
`ℰ(u, μ) = ∫_l^r ((1/2) u_{xx}² + u u_{xx} + V(u)) dx`. -/
noncomputable def sh357EnergyFunctional (μ a b : ℝ) (u : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ x in l..r, ((1 / 2 : ℝ) * iteratedDeriv 2 u x ^ 2 + u x * iteratedDeriv 2 u x +
    sh357Potential μ a b (u x))

theorem sh357EnergyFunctional_def (μ a b : ℝ) (u : ℝ → ℝ) (l r : ℝ) :
    sh357EnergyFunctional μ a b u l r =
      ∫ x in l..r, ((1 / 2 : ℝ) * iteratedDeriv 2 u x ^ 2 + u x * iteratedDeriv 2 u x +
        sh357Potential μ a b (u x)) := by rfl

/-- Parameter derivative `(5.3)`: `-∂_μ ℰ(u, μ) = (1/2) ∫_l^r u(x)² dx`. -/
theorem hasDerivAt_neg_sh357EnergyFunctional {a b l r : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (μ : ℝ) :
    HasDerivAt (fun μ' ↦ -sh357EnergyFunctional μ' a b u l r)
      ((1 / 2 : ℝ) * ∫ x in l..r, u x ^ 2) μ := by
  have hu2 : ContDiff ℝ 1 (iteratedDeriv 2 u) := contDiff_iteratedDeriv_of_le (k := 2) (m := 1) hu
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * iteratedDeriv 2 u p.2 ^ 2 +
    u p.2 * iteratedDeriv 2 u p.2 + sh357Potential p.1 a b (u p.2)
  have hG : ContDiffOn ℝ 1 G Set.univ := by
    have hV : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ sh357Potential p.1 a b (u p.2) := by
      simp only [sh357Potential_def]
      exact (((contDiff_const.mul (contDiff_const.sub contDiff_fst)).mul
          ((hu1.comp contDiff_snd).pow 2)).add
        (contDiff_const.mul ((hu1.comp contDiff_snd).pow 4))).sub
        (contDiff_const.mul ((hu1.comp contDiff_snd).pow 6)) |>.add
        (contDiff_const.mul ((hu1.comp contDiff_snd).pow 8))
    exact (((contDiff_const.mul ((hu2.comp contDiff_snd).pow 2)).add
      ((hu1.comp contDiff_snd).mul (hu2.comp contDiff_snd))).add hV).contDiffOn
  obtain ⟨_, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG
    (x₀ := μ) (a := l) (b := r) (Set.subset_univ _)
  have hderiv : ∀ x, fderiv ℝ G (μ, x) (1, 0) = -(1 / 2 : ℝ) * u x ^ 2 := fun x ↦ by
    rw [← contDiffOn_partialFst_eq_fderiv hG isOpen_univ le_rfl (Set.mem_univ _), partialFst_def]
    have h1 : HasDerivAt (fun μ' : ℝ ↦ (1 / 2 : ℝ) * (1 - μ') * u x ^ 2)
        (-(1 / 2 : ℝ) * u x ^ 2) μ := by
      refine ((((hasDerivAt_const μ (1 : ℝ)).sub (hasDerivAt_id μ)).const_mul
        (1 / 2 : ℝ)).mul_const (u x ^ 2)).congr_deriv ?_; ring
    have h2 := (((h1.add_const ((1 / 4 : ℝ) * a * u x ^ 4)).sub_const
      ((1 / 6 : ℝ) * b * u x ^ 6)).add_const ((1 / 8 : ℝ) * u x ^ 8)).const_add
      ((1 / 2 : ℝ) * iteratedDeriv 2 u x ^ 2 + u x * iteratedDeriv 2 u x)
    exact (by simpa [G, sh357Potential_def] using h2 : HasDerivAt (fun μ' ↦ G (μ', x)) _ μ).deriv
  have heq : (fun μ' ↦ -sh357EnergyFunctional μ' a b u l r) =
      fun μ' ↦ -∫ x in l..r, G (μ', x) := funext fun _ ↦ by rw [sh357EnergyFunctional_def]
  rw [heq]; refine hd.neg.congr_deriv ?_
  rw [intervalIntegral.integral_congr fun x _ ↦ hderiv x, intervalIntegral.integral_const_mul]
  ring

/-- Chain-rule identity along a codimension-1 curve `A_k(k(s), b(s)) = 0` (`Lemma 5.1`):
`A_{kk}(k(s), b(s)) * k'(s) + A_{kb}(k(s), b(s)) * b'(s) = 0`. -/
theorem codim1_curve_deriv_eq_zero {A : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ 2 A Ω) {k b : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {s : ℝ} (hs : s ∈ I)
    (hmem : (k s, b s) ∈ Ω) (hk : DifferentiableAt ℝ k s) (hb : DifferentiableAt ℝ b s)
    (hAk : ∀ t ∈ I, partialFst A (k t, b t) = 0) :
    partialFst (partialFst A) (k s, b s) * deriv k s +
      partialSnd (partialFst A) (k s, b s) * deriv b s = 0 := by
  have hchain := hasDerivAt_comp_curve hΩ (contDiffOn_partialFst hA hΩ) hmem hk.hasDerivAt
    hb.hasDerivAt
  have hzero : HasDerivAt (fun t ↦ partialFst A (k t, b t)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.2 ⟨I, hI.mem_nhds hs, hAk⟩)
  have heq := HasDerivAt.unique hchain hzero
  simp only [smul_eq_mul] at heq; linarith

/-- Explicit Case-1 counterexample witness for the literal `⇒` direction of `(5.4)`
(`Lemma 5.1`, `Heteroclinics_BLRS_2025.tex:1632–1642`): `A(k, b) = k b + k³ / 3` and
`(k(s), b(s)) = (s³, -s⁶)` satisfy `A_k = 0`, `A_{kb} = 1 ≠ 0`, `A_{kk}(0, 0) = 0`, `b'(0) = 0`,
yet `k'(0) = 0`. -/
theorem literal_lemma5_1_witness :
    let A : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 + p.1 ^ 3 / 3
    let k : ℝ → ℝ := fun s ↦ s ^ 3
    let b : ℝ → ℝ := fun s ↦ -(s ^ 6)
    ContDiff ℝ (⊤ : ℕ∞) A ∧ ContDiff ℝ (⊤ : ℕ∞) k ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧
      (∀ s, partialFst A (k s, b s) = 0) ∧ partialSnd (partialFst A) (k 0, b 0) = 1 ∧
      partialFst (partialFst A) (k 0, b 0) = 0 ∧ deriv b 0 = 0 ∧ deriv k 0 = 0 := by
  dsimp only
  have hAk_eq : partialFst (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.1 ^ 3 / 3) =
      fun p ↦ p.2 + p.1 ^ 2 := funext fun p ↦ by
    rw [partialFst_def]
    exact ((((hasDerivAt_id p.1).mul_const p.2).add
      ((hasDerivAt_pow 3 p.1).div_const 3)).congr_deriv (by ring)).deriv
  have hAkk_eq : partialFst (partialFst (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.1 ^ 3 / 3)) =
      fun p ↦ 2 * p.1 := funext fun p ↦ by
    rw [hAk_eq, partialFst_def]
    exact (((hasDerivAt_const p.1 p.2).add (hasDerivAt_pow 2 p.1)).congr_deriv (by ring)).deriv
  have hAkb_eq : partialSnd (partialFst (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.1 ^ 3 / 3)) =
      fun _ ↦ (1 : ℝ) := funext fun p ↦ by
    rw [hAk_eq, partialSnd_def]
    exact ((hasDerivAt_id p.2).add_const (p.1 ^ 2)).deriv
  refine ⟨(contDiff_fst.mul contDiff_snd).add ((contDiff_fst.pow 3).div_const 3),
    contDiff_id.pow 3, (contDiff_id.pow 6).neg, fun s ↦ by rw [hAk_eq]; ring,
    by rw [hAkb_eq], by rw [hAkk_eq]; norm_num, ?_, ?_⟩
  · exact ((hasDerivAt_pow 6 (0 : ℝ)).neg.congr_deriv (by norm_num)).deriv
  · exact ((hasDerivAt_pow 3 (0 : ℝ)).congr_deriv (by norm_num)).deriv

/-- Case-1 Disproof of the literal `(5.4)` equivalence in Lemma 5.1 when curve regularity
`(k'(s), b'(s)) ≠ (0, 0)` is omitted. -/
theorem literal_lemma5_1_false :
    ¬ (∀ (A : ℝ × ℝ → ℝ) (k b : ℝ → ℝ) (s : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) A → ContDiff ℝ (⊤ : ℕ∞) k → ContDiff ℝ (⊤ : ℕ∞) b →
        (∀ t, partialFst A (k t, b t) = 0) → partialSnd (partialFst A) (k s, b s) ≠ 0 →
        (partialFst (partialFst A) (k s, b s) = 0 ↔ deriv k s ≠ 0 ∧ deriv b s = 0)) := by
  intro hall
  obtain ⟨hA, hk, hb, hAk, hAkb, hAkk, _, hdk⟩ := literal_lemma5_1_witness
  exact ((hall _ _ _ 0 hA hk hb hAk (by rw [hAkb]; norm_num)).mp hAkk).1 hdk

/-- Sharp `⇐` direction of Lemma 5.1 (`(5.4)`): a fold point `b'(s) = 0, k'(s) ≠ 0` along
`A_k(k(s), b(s)) = 0` is always a codimension-two point `A_{kk} = 0`. -/
theorem codim2_of_fold_point {A : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ 2 A Ω) {k b : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {s : ℝ} (hs : s ∈ I)
    (hmem : (k s, b s) ∈ Ω) (hk : DifferentiableAt ℝ k s) (hb : DifferentiableAt ℝ b s)
    (hAk : ∀ t ∈ I, partialFst A (k t, b t) = 0) (hdb : deriv b s = 0) (hdk : deriv k s ≠ 0) :
    partialFst (partialFst A) (k s, b s) = 0 := by
  have h := codim1_curve_deriv_eq_zero hΩ hA hI hs hmem hk hb hAk
  rw [hdb, mul_zero, add_zero, mul_eq_zero] at h; exact h.resolve_right hdk

/-- Sharp Repair of Lemma 5.1 (`(5.4)`): under curve regularity `k'(s) ≠ 0 ∨ b'(s) ≠ 0` and
nondegeneracy `A_{kb}(k(s), b(s)) ≠ 0`, `A_{kk}(k(s), b(s)) = 0 ↔ k'(s) ≠ 0 ∧ b'(s) = 0`. -/
theorem codim2_iff_fold_point {A : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ 2 A Ω) {k b : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {s : ℝ} (hs : s ∈ I)
    (hmem : (k s, b s) ∈ Ω) (hk : DifferentiableAt ℝ k s) (hb : DifferentiableAt ℝ b s)
    (hAk : ∀ t ∈ I, partialFst A (k t, b t) = 0) (hreg : deriv k s ≠ 0 ∨ deriv b s ≠ 0)
    (hAkb : partialSnd (partialFst A) (k s, b s) ≠ 0) :
    partialFst (partialFst A) (k s, b s) = 0 ↔ deriv k s ≠ 0 ∧ deriv b s = 0 := by
  refine ⟨fun hAkk ↦ ?_, fun ⟨hdk, hdb⟩ ↦
    codim2_of_fold_point hΩ hA hI hs hmem hk hb hAk hdb hdk⟩
  have h := codim1_curve_deriv_eq_zero hΩ hA hI hs hmem hk hb hAk
  rw [hAkk, zero_mul, zero_add, mul_eq_zero] at h
  have hdb : deriv b s = 0 := h.resolve_left hAkb
  exact ⟨hreg.resolve_right (not_not.2 hdb), hdb⟩

/-- Arc-length speed `ℓ(s) = √(k'(s)² + b'(s)²)` of the `(k, b)` curve (`L1664`). -/
noncomputable def frameSpeed (k b : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (deriv k s ^ 2 + deriv b s ^ 2)

theorem frameSpeed_def (k b : ℝ → ℝ) (s : ℝ) :
    frameSpeed k b s = Real.sqrt (deriv k s ^ 2 + deriv b s ^ 2) := by rfl

/-- Unit tangent vector `t(s) = (1 / ℓ(s)) (k'(s), b'(s))` (`L1661`). -/
noncomputable def curveTangent (k b : ℝ → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  (frameSpeed k b s)⁻¹ • ![deriv k s, deriv b s]

theorem curveTangent_def (k b : ℝ → ℝ) (s : ℝ) :
    curveTangent k b s = (frameSpeed k b s)⁻¹ • ![deriv k s, deriv b s] := by rfl

/-- Unit normal vector `n(s) = (1 / ℓ(s)) (b'(s), -k'(s))` (`L1662`). -/
noncomputable def curveNormal (k b : ℝ → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  (frameSpeed k b s)⁻¹ • ![deriv b s, -deriv k s]

theorem curveNormal_def (k b : ℝ → ℝ) (s : ℝ) :
    curveNormal k b s = (frameSpeed k b s)⁻¹ • ![deriv b s, -deriv k s] := by rfl

/-- Curve regularity `k'(s) ≠ 0 ∨ b'(s) ≠ 0` is equivalent to `0 < frameSpeed k b s`. -/
theorem frameSpeed_pos_iff (k b : ℝ → ℝ) (s : ℝ) :
    0 < frameSpeed k b s ↔ deriv k s ≠ 0 ∨ deriv b s ≠ 0 := by
  rw [frameSpeed_def, Real.sqrt_pos]; constructor
  · intro h; by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; norm_num at h
  · rintro (hk | hb)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

/-- Unit norm `t(s) · t(s) = 1` whenever `0 < ℓ(s)`. -/
theorem curveTangent_dot_self {k b : ℝ → ℝ} {s : ℝ} (hl : 0 < frameSpeed k b s) :
    curveTangent k b s ⬝ᵥ curveTangent k b s = 1 := by
  have hsq : frameSpeed k b s ^ 2 = deriv k s ^ 2 + deriv b s ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp only [curveTangent_def, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hl.ne']; linarith

/-- Unit norm `n(s) · n(s) = 1` whenever `0 < ℓ(s)`. -/
theorem curveNormal_dot_self {k b : ℝ → ℝ} {s : ℝ} (hl : 0 < frameSpeed k b s) :
    curveNormal k b s ⬝ᵥ curveNormal k b s = 1 := by
  have hsq : frameSpeed k b s ^ 2 = deriv k s ^ 2 + deriv b s ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp only [curveNormal_def, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hl.ne']; linarith

/-- Orthogonality `t(s) · n(s) = 0` of the moving frame. -/
theorem curveTangent_dot_curveNormal (k b : ℝ → ℝ) (s : ℝ) :
    curveTangent k b s ⬝ᵥ curveNormal k b s = 0 := by
  simp only [curveTangent_def, curveNormal_def, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Normal derivative of `A_k` at a fold point `b'(s) = 0`:
`n(s) · (A_{kk}, A_{kb}) = -(k'(s) / ℓ(s)) * A_{kb}` (`L1668`). -/
theorem curveNormal_dot_grad_of_deriv_b_eq_zero {k b : ℝ → ℝ} {s : ℝ}
    (hdb : deriv b s = 0) (Akk Akb : ℝ) :
    curveNormal k b s ⬝ᵥ ![Akk, Akb] = -(deriv k s / frameSpeed k b s) * Akb := by
  simp only [curveNormal_def, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hdb]; ring

end SH357AndLemma51

/-! ### 2. Appendix E: Constrained Variational Principle and SH357 Splitting -/

section AppendixEVariational

/-- Canonical Hamiltonian in `Fin 4 → ℝ` coordinates `U = (q₁, q₂, p₁, p₂)` (`Appendix E`). -/
noncomputable def canonicalHamVec (σ : ℝ) (V : ℝ → ℝ) (U : Fin 4 → ℝ) : ℝ :=
  U 2 * U 3 - (1 / 2 : ℝ) * σ * U 3 ^ 2 - (1 / 2 : ℝ) * U 1 ^ 2 + V (U 0)

theorem canonicalHamVec_def (σ : ℝ) (V : ℝ → ℝ) (U : Fin 4 → ℝ) :
    canonicalHamVec σ V U =
      U 2 * U 3 - (1 / 2 : ℝ) * σ * U 3 ^ 2 - (1 / 2 : ℝ) * U 1 ^ 2 + V (U 0) := by rfl

/-- Gradient `∇H(U) = (∂_{q₁} H, ∂_{q₂} H, ∂_{p₁} H, ∂_{p₂} H)` in `Fin 4 → ℝ`. -/
noncomputable def gradCanonicalHamVec (σ : ℝ) (V' : ℝ → ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![V' (U 0), -U 1, U 3, U 2 - σ * U 3]

theorem gradCanonicalHamVec_def (σ : ℝ) (V' : ℝ → ℝ) (U : Fin 4 → ℝ) :
    gradCanonicalHamVec σ V' U = ![V' (U 0), -U 1, U 3, U 2 - σ * U 3] := by rfl

/-- Pullback of `canonicalHamVec` under `symplecticTransformMatrix σ` recovers
`phaseHamiltonian`. -/
theorem canonicalHamVec_mulVec_symplecticTransformMatrix (σ : ℝ) (V : ℝ → ℝ) (u : Fin 4 → ℝ) :
    canonicalHamVec σ V (symplecticTransformMatrix σ *ᵥ u) = phaseHamiltonian σ V u := by
  simp [canonicalHamVec_def, phaseHamiltonian_def, symplecticTransformMatrix_def,
    dotProduct, Fin.sum_univ_four]; ring

/-- Canonical periodic phase curve `U(z) = T (û(z), k û_z, k² û_{zz}, k³ û_{zzz})`
for `z = k x`. -/
noncomputable def canonicalPeriodicCurve (σ k : ℝ) (û : ℝ → ℝ) (z : ℝ) : Fin 4 → ℝ :=
  symplecticTransformMatrix σ *ᵥ
    ![û z, k * deriv û z, k ^ 2 * iteratedDeriv 2 û z, k ^ 3 * iteratedDeriv 3 û z]

theorem canonicalPeriodicCurve_def (σ k : ℝ) (û : ℝ → ℝ) (z : ℝ) :
    canonicalPeriodicCurve σ k û z = symplecticTransformMatrix σ *ᵥ
      ![û z, k * deriv û z, k ^ 2 * iteratedDeriv 2 û z, k ^ 3 * iteratedDeriv 3 û z] := by rfl

private lemma canonicalPeriodicCurve_eval (σ k : ℝ) (û : ℝ → ℝ) (z : ℝ) :
    canonicalPeriodicCurve σ k û z =
      ![û z, k ^ 2 * iteratedDeriv 2 û z,
        k ^ 3 * iteratedDeriv 3 û z + σ * k * deriv û z, k * deriv û z] := by
  ext i; fin_cases i <;>
    simp [canonicalPeriodicCurve_def, symplecticTransformMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]; ring

private lemma hasDerivAt_canonicalPeriodicCurve {σ k : ℝ} {û : ℝ → ℝ} {z : ℝ}
    (hû : ContDiffAt ℝ 4 û z) :
    HasDerivAt (canonicalPeriodicCurve σ k û)
      ![deriv û z, k ^ 2 * iteratedDeriv 3 û z,
        k ^ 3 * iteratedDeriv 4 û z + σ * k * iteratedDeriv 2 û z,
        k * iteratedDeriv 2 û z] z := by
  rw [show canonicalPeriodicCurve σ k û = fun w ↦
    ![û w, k ^ 2 * iteratedDeriv 2 û w,
      k ^ 3 * iteratedDeriv 3 û w + σ * k * deriv û w, k * deriv û w] from
    funext (canonicalPeriodicCurve_eval σ k û)]
  have hd0 : HasDerivAt û (deriv û z) z := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_lt (k := 0) (n := 4) hû (by omega)
  have hd1 : HasDerivAt (deriv û) (iteratedDeriv 2 û z) z := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 4) hû (by omega)
  have hd2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 4) hû (by omega)
  have hd3 := hasDerivAt_iteratedDeriv_of_lt (k := 3) (n := 4) hû (by omega)
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hd0
  · exact hd2.const_mul (k ^ 2)
  · exact (hd3.const_mul (k ^ 3)).add (hd1.const_mul (σ * k))
  · exact hd1.const_mul k

/-- Equation `(canon-ham-k)` (`L2377`): along `z = k x`, `U = (q, p)` satisfies
`k J_C U_z = ∇H(U)` (`k (-p_z) = ∂_q H`, `k q_z = ∂_p H`) iff `û` solves `(3.2)`. -/
theorem canonicalPeriodicCurve_canonHam_iff {σ k : ℝ} {V' : ℝ → ℝ} {û : ℝ → ℝ} {z : ℝ}
    (hû : ContDiffAt ℝ 4 û z) :
    k • (canonicalJ *ᵥ deriv (canonicalPeriodicCurve σ k û) z) =
        gradCanonicalHamVec σ V' (canonicalPeriodicCurve σ k û z) ↔
      rescaledFourthOrderResidual σ V' k û z = 0 := by
  rw [(hasDerivAt_canonicalPeriodicCurve hû).deriv, canonicalPeriodicCurve_eval,
    rescaledFourthOrderResidual_def]
  constructor
  · intro h; have h0 := congrFun h 0
    simp [canonicalJ_def, gradCanonicalHamVec_def] at h0; linarith
  · intro hres; ext i; fin_cases i <;>
      simp [canonicalJ_def, gradCanonicalHamVec_def] <;> linarith

/-- Vector-valued `2π`-periodic inner product `⟪F, G⟫ = (1/(2π)) ∫₀^{2π} (F(z) · G(z)) dz`
generalizing `periodicInnerProd` (`L2388`). -/
noncomputable def periodicVecInnerProd (F G : ℝ → Fin 4 → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), F z ⬝ᵥ G z

theorem periodicVecInnerProd_def (F G : ℝ → Fin 4 → ℝ) :
    periodicVecInnerProd F G =
      (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), F z ⬝ᵥ G z := by rfl

@[simp] theorem periodicVecInnerProd_apply (F G : ℝ → Fin 4 → ℝ) :
    periodicVecInnerProd F G =
      Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi), F z ⬝ᵥ G z := by
  rw [periodicVecInnerProd_def, one_div, _root_.mul_inv_rev]

/-- `periodicVecInnerProd` decomposes into the sum of componentwise `periodicInnerProd`s. -/
theorem periodicVecInnerProd_eq_sum {F G : ℝ → Fin 4 → ℝ}
    (hint : ∀ i : Fin 4, IntervalIntegrable (fun z ↦ F z i * G z i) volume 0 (2 * Real.pi)) :
    periodicVecInnerProd F G =
      ∑ i : Fin 4, periodicInnerProd (fun z ↦ F z i) (fun z ↦ G z i) := by
  simp only [periodicVecInnerProd_apply, periodicInnerProd_apply, dotProduct, Fin.sum_univ_four]
  rw [intervalIntegral.integral_add (((hint 0).add (hint 1)).add (hint 2)) (hint 3),
    intervalIntegral.integral_add ((hint 0).add (hint 1)) (hint 2),
    intervalIntegral.integral_add (hint 0) (hint 1)]
  ring

/-- Averaged canonical Hamiltonian `H̄[U] = (1/(2π)) ∫₀^{2π} H(U(z)) dz`. -/
noncomputable def avgCanonicalHamVec (σ : ℝ) (V : ℝ → ℝ) (U : ℝ → Fin 4 → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), canonicalHamVec σ V (U z)

theorem avgCanonicalHamVec_def (σ : ℝ) (V : ℝ → ℝ) (U : ℝ → Fin 4 → ℝ) :
    avgCanonicalHamVec σ V U =
      (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), canonicalHamVec σ V (U z) := by rfl

/-- Canonical periodic action `A[U] = (1/(2π)) ∫₀^{2π} (p₁ (q₁)_z + p₂ (q₂)_z) dz`. -/
noncomputable def canonicalAction (U : ℝ → Fin 4 → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (U z 2 * deriv (fun w ↦ U w 0) z + U z 3 * deriv (fun w ↦ U w 1) z)

theorem canonicalAction_def (U : ℝ → Fin 4 → ℝ) :
    canonicalAction U = (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (U z 2 * deriv (fun w ↦ U w 0) z + U z 3 * deriv (fun w ↦ U w 1) z) := by rfl

/-- On `canonicalPeriodicCurve σ k û`, `canonicalAction` equals `periodicAction σ k û`. -/
theorem canonicalAction_canonicalPeriodicCurve {σ k : ℝ} {û : ℝ → ℝ}
    (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 3 û) :
    canonicalAction (canonicalPeriodicCurve σ k û) = periodicAction σ k û := by
  have hd0 : ∀ z, deriv (fun w ↦ canonicalPeriodicCurve σ k û w 0) z = deriv û z := fun z ↦ by
    simp_rw [canonicalPeriodicCurve_eval, Matrix.cons_val_zero]
  have hd1 : ∀ z, deriv (fun w ↦ canonicalPeriodicCurve σ k û w 1) z =
      k ^ 2 * iteratedDeriv 3 û z := fun z ↦ by
    simp_rw [canonicalPeriodicCurve_eval, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 3) hû.contDiffAt (by omega)).const_mul
      (k ^ 2)).deriv
  have h1c := hû.continuous_deriv (by norm_num)
  have h2c := hû.continuous_iteratedDeriv 2 (by norm_num)
  have h3c := hû.continuous_iteratedDeriv 3 le_rfl
  have hdu1 : ContDiff ℝ 1 (deriv û) := by
    simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_of_le (k := 1) (m := 1)
      (hû.of_le (by norm_num))
  have hibp : ∫ z in (0 : ℝ)..(2 * Real.pi), deriv û z * iteratedDeriv 3 û z =
      -∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 û z ^ 2 := by
    have h := intervalIntegral_mul_iteratedDeriv_succ_periodic (k := 2)
      (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv hper 1) hper hdu1 hû
    simpa [iteratedDeriv_succ, iteratedDeriv_one, sq] using h
  have hi1 : IntervalIntegrable (fun z ↦ σ * k * deriv û z ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (h1c.pow 2)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun z ↦ 2 * k ^ 3 * (deriv û z * iteratedDeriv 3 û z))
      volume 0 (2 * Real.pi) := (continuous_const.mul (h1c.mul h3c)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun z ↦ 2 * k ^ 3 * iteratedDeriv 2 û z ^ 2)
      volume 0 (2 * Real.pi) := (continuous_const.mul (h2c.pow 2)).intervalIntegrable _ _
  rw [canonicalAction_def, periodicAction_def]; congr 1
  rw [intervalIntegral.integral_congr fun z _ ↦ show
        canonicalPeriodicCurve σ k û z 2 * deriv (fun w ↦ canonicalPeriodicCurve σ k û w 0) z +
          canonicalPeriodicCurve σ k û z 3 * deriv (fun w ↦ canonicalPeriodicCurve σ k û w 1) z =
        σ * k * deriv û z ^ 2 + 2 * k ^ 3 * (deriv û z * iteratedDeriv 3 û z) by
      rw [hd0, hd1, canonicalPeriodicCurve_eval]; simp; ring,
    intervalIntegral.integral_add hi1 hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hibp]
  ring

/-- First variation of `avgCanonicalHamVec`: `H_k = ⟪∇H, U_k⟫` (`L2386`). -/
theorem hasDerivAt_avgCanonicalHamVec {σ : ℝ} {V V' : ℝ → ℝ} {U : ℝ → ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hU : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ U p.1 p.2 i) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V') :
    HasDerivAt (fun k' ↦ avgCanonicalHamVec σ V (U k'))
      (periodicVecInnerProd (fun z ↦ gradCanonicalHamVec σ V' (U k z))
        (fun z i ↦ partialFst (fun p : ℝ × ℝ ↦ U p.1 p.2 i) (k, z))) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  have hV1 : ContDiff ℝ 1 V := contDiff_one_of_hasDerivAt hV hV'
  let G : ℝ × ℝ → ℝ := fun p ↦ canonicalHamVec σ V (U p.1 p.2)
  have hG : ContDiffOn ℝ 1 G Ω := by
    simp only [G, canonicalHamVec_def]
    exact (((hU 2).mul (hU 3)).sub (contDiffOn_const.mul ((hU 3).pow 2))).sub
      (contDiffOn_const.mul ((hU 1).pow 2)) |>.add
      (hV1.contDiffOn.comp (hU 0) fun _ _ ↦ Set.mem_univ _)
  refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  rw [periodicVecInnerProd_def]
  refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
  have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
  have hd : ∀ i : Fin 4, HasDerivAt (fun k' ↦ U k' z i)
      (partialFst (fun p : ℝ × ℝ ↦ U p.1 p.2 i) (k, z)) k := fun i ↦
    (contDiffOn_differentiableAt_fst (hU i) hΩ le_rfl hkz).hasDerivAt
  have hpt : HasDerivAt (fun k' ↦ G (k', z))
      (gradCanonicalHamVec σ V' (U k z) ⬝ᵥ
        fun i ↦ partialFst (fun p : ℝ × ℝ ↦ U p.1 p.2 i) (k, z)) k := by
    have hcomp := (((hd 2).mul (hd 3)).sub (((hd 3).pow 2).const_mul ((1 / 2 : ℝ) * σ))).sub
      (((hd 1).pow 2).const_mul (1 / 2 : ℝ)) |>.add ((hV (U k z 0)).comp k (hd 0))
    refine hcomp.congr_deriv ?_
    simp [gradCanonicalHamVec_def, dotProduct, Fin.sum_univ_four]; ring
  change _ = partialFst G (k, z); rw [partialFst_def G (k, z), hpt.deriv]

/-- First variation of `canonicalAction`: `A_k = ⟪J_C U_z, U_k⟫` (`L2386`). -/
theorem hasDerivAt_canonicalAction {U : ℝ → ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I)
    (hU : ∀ i : Fin 4, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 i) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, ∀ i : Fin 4, Function.Periodic (fun z ↦ U k' z i) (2 * Real.pi)) :
    HasDerivAt (fun k' ↦ canonicalAction (U k'))
      (periodicVecInnerProd (fun z ↦ canonicalJ *ᵥ deriv (U k) z)
        (fun z i ↦ partialFst (fun p : ℝ × ℝ ↦ U p.1 p.2 i) (k, z))) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let Fi : Fin 4 → ℝ × ℝ → ℝ := fun i p ↦ U p.1 p.2 i
  have hUs : ∀ i : Fin 4, ContDiffOn ℝ 1 (partialSnd (Fi i)) Ω := fun i ↦ by
    simpa [Function.iterate_one] using
      contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ (hU i) (by norm_num)
  have hUf : ∀ i : Fin 4, ContDiffOn ℝ 1 (partialFst (Fi i)) Ω := fun i ↦ by
    simpa [Function.iterate_one] using
      contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ (hU i) (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦ Fi 2 p * partialSnd (Fi 0) p + Fi 3 p * partialSnd (Fi 1) p
  have hG : ContDiffOn ℝ 1 G Ω :=
    (((hU 2).of_le (by norm_num)).mul (hUs 0)).add (((hU 3).of_le (by norm_num)).mul (hUs 1))
  have hGeq : (fun k' ↦ canonicalAction (U k')) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) :=
    funext fun _ ↦ by rw [canonicalAction_def]; rfl
  rw [hGeq]; refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  rw [periodicVecInnerProd_def]; congr 1
  have hslice : ∀ i : Fin 4, ContDiff ℝ 2 (fun z ↦ U k z i) := fun i ↦
    contDiff_slice_fst hk (hU i)
  have hdk : ∀ i : Fin 4, ContDiff ℝ 1 (fun z ↦ partialFst (Fi i) (k, z)) := fun i ↦
    contDiff_slice_fst hk (hUf i)
  have hper_k : ∀ i : Fin 4, Function.Periodic (fun z ↦ partialFst (Fi i) (k, z)) (2 * Real.pi) :=
    fun i ↦ partialFst_periodic_of_periodic hI hk (fun k' hk' ↦ hper k' hk' i)
  have hderivU : ∀ z i, deriv (U k) z i = deriv (fun w ↦ U k w i) z := fun z i ↦
    congrFun
      (hasDerivAt_pi.2 fun j ↦ ((hslice j).differentiable (by norm_num) z).hasDerivAt).deriv i
  have hibp : ∀ (i j : Fin 4),
      ∫ z in (0 : ℝ)..(2 * Real.pi), U k z i * deriv (fun w ↦ partialFst (Fi j) (k, w)) z =
      -∫ z in (0 : ℝ)..(2 * Real.pi), deriv (fun w ↦ U k w i) z * partialFst (Fi j) (k, z) :=
    fun i j ↦ intervalIntegral_mul_deriv_periodic (hper k hk i) (hper_k j)
      (fun z _ ↦ (hslice i).differentiable (by norm_num) z)
      (fun z _ ↦ (hdk j).differentiable one_ne_zero z)
      ((hslice i).continuous_deriv (by norm_num)).continuousOn
      ((hdk j).continuous_deriv le_rfl).continuousOn
  have hpf : ∀ z, partialFst G (k, z) =
      (partialFst (Fi 2) (k, z) * deriv (fun w ↦ U k w 0) z +
        partialFst (Fi 3) (k, z) * deriv (fun w ↦ U k w 1) z) +
      (U k z 2 * deriv (fun w ↦ partialFst (Fi 0) (k, w)) z +
        U k z 3 * deriv (fun w ↦ partialFst (Fi 1) (k, w)) z) := fun z ↦ by
    have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
    have hd2 := (contDiffOn_differentiableAt_fst ((hU 2).of_le (by norm_num)) hΩ le_rfl
      hkz).hasDerivAt
    have hd3 := (contDiffOn_differentiableAt_fst ((hU 3).of_le (by norm_num)) hΩ le_rfl
      hkz).hasDerivAt
    have hd0s := (contDiffOn_differentiableAt_fst (hUs 0) hΩ le_rfl hkz).hasDerivAt
    have hd1s := (contDiffOn_differentiableAt_fst (hUs 1) hΩ le_rfl hkz).hasDerivAt
    have hpt : HasDerivAt (fun k' ↦ G (k', z))
        (partialFst (Fi 2) (k, z) * partialSnd (Fi 0) (k, z) +
          Fi 2 (k, z) * partialFst (partialSnd (Fi 0)) (k, z) +
          (partialFst (Fi 3) (k, z) * partialSnd (Fi 1) (k, z) +
            Fi 3 (k, z) * partialFst (partialSnd (Fi 1)) (k, z))) k := by
      convert (hd2.mul hd0s).add (hd3.mul hd1s) using 1
      simp only [partialFst_def, Fi]
    change deriv (fun k' ↦ G (k', z)) k = _
    rw [hpt.deriv, partialFst_partialSnd_eq_partialSnd_partialFst hΩ (hU 0) hkz,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ (hU 1) hkz]
    simp only [partialSnd_def, Fi]; ring
  have hdot : ∀ z, (canonicalJ *ᵥ deriv (U k) z) ⬝ᵥ (fun i ↦ partialFst (Fi i) (k, z)) =
      (partialFst (Fi 2) (k, z) * deriv (fun w ↦ U k w 0) z +
        partialFst (Fi 3) (k, z) * deriv (fun w ↦ U k w 1) z) -
      (deriv (fun w ↦ U k w 2) z * partialFst (Fi 0) (k, z) +
        deriv (fun w ↦ U k w 3) z * partialFst (Fi 1) (k, z)) := fun z ↦ by
    simp [canonicalJ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hderivU]; ring
  have hiA : IntervalIntegrable (fun z ↦ partialFst (Fi 2) (k, z) * deriv (fun w ↦ U k w 0) z +
      partialFst (Fi 3) (k, z) * deriv (fun w ↦ U k w 1) z) volume 0 (2 * Real.pi) :=
    (((hdk 2).continuous.mul ((hslice 0).continuous_deriv (by norm_num))).add
      ((hdk 3).continuous.mul ((hslice 1).continuous_deriv (by norm_num)))).intervalIntegrable _ _
  have hiB1 : IntervalIntegrable (fun z ↦ U k z 2 * deriv (fun w ↦ partialFst (Fi 0) (k, w)) z)
      volume 0 (2 * Real.pi) :=
    ((hslice 2).continuous.mul ((hdk 0).continuous_deriv le_rfl)).intervalIntegrable _ _
  have hiB2 : IntervalIntegrable (fun z ↦ U k z 3 * deriv (fun w ↦ partialFst (Fi 1) (k, w)) z)
      volume 0 (2 * Real.pi) :=
    ((hslice 3).continuous.mul ((hdk 1).continuous_deriv le_rfl)).intervalIntegrable _ _
  have hiC1 : IntervalIntegrable (fun z ↦ deriv (fun w ↦ U k w 2) z * partialFst (Fi 0) (k, z))
      volume 0 (2 * Real.pi) :=
    (((hslice 2).continuous_deriv (by norm_num)).mul (hdk 0).continuous).intervalIntegrable _ _
  have hiC2 : IntervalIntegrable (fun z ↦ deriv (fun w ↦ U k w 3) z * partialFst (Fi 1) (k, z))
      volume 0 (2 * Real.pi) :=
    (((hslice 3).continuous_deriv (by norm_num)).mul (hdk 1).continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun z _ ↦ hdot z,
    intervalIntegral.integral_congr fun z _ ↦ hpf z,
    intervalIntegral.integral_sub hiA (hiC1.add hiC2),
    intervalIntegral.integral_add hiA (hiB1.add hiB2),
    intervalIntegral.integral_add hiB1 hiB2, intervalIntegral.integral_add hiC1 hiC2,
    hibp 2 0, hibp 3 1]
  ring

/-- Constrained variational proof of `H_k = k A_k` (`Appendix E`, `L2386`):
`⟪∇H, U_k⟫ = ⟪∇H - k ∇A, U_k⟫ + k ⟪∇A, U_k⟫ = k A_k` along solutions of `∇H = k ∇A`. -/
theorem constrained_variational_Hk_eq_mul_Ak {σ : ℝ} {V V' : ℝ → ℝ} {U : ℝ → ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hU : ∀ i : Fin 4, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 i) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, ∀ i : Fin 4, Function.Periodic (fun z ↦ U k' z i) (2 * Real.pi))
    (hlag : ∀ z, gradCanonicalHamVec σ V' (U k z) = k • (canonicalJ *ᵥ deriv (U k) z)) :
    HasDerivAt (fun k' ↦ avgCanonicalHamVec σ V (U k'))
      (k * deriv (fun k' ↦ canonicalAction (U k')) k) k := by
  have hdH := hasDerivAt_avgCanonicalHamVec (σ := σ) hI hk
    (fun i ↦ (hU i).of_le (by norm_num)) hV hV'
  have hdA := hasDerivAt_canonicalAction hI hk hU hper
  refine hdH.congr_deriv ?_
  rw [hdA.deriv, periodicVecInnerProd_def, periodicVecInnerProd_def]
  rw [intervalIntegral.integral_congr fun z _ ↦ by
      rw [hlag z, smul_dotProduct, smul_eq_mul], intervalIntegral.integral_const_mul]
  ring

/-- Parameter-independent part `H₀` of the SH357 Hamiltonian (`L2403`). -/
noncomputable def sh357Ham0 (u : Fin 4 → ℝ) : ℝ :=
  u 1 * u 3 - (1 / 2 : ℝ) * u 2 ^ 2 + u 1 ^ 2 + (1 / 2 : ℝ) * u 0 ^ 2 + (1 / 8 : ℝ) * u 0 ^ 8
theorem sh357Ham0_def (u : Fin 4 → ℝ) :
    sh357Ham0 u = u 1 * u 3 - (1 / 2 : ℝ) * u 2 ^ 2 + u 1 ^ 2 +
      (1 / 2 : ℝ) * u 0 ^ 2 + (1 / 8 : ℝ) * u 0 ^ 8 := by rfl

/-- `μ`-coefficient Hamiltonian `H₁(u) = (1/2) u₁²` in `H = H₀ - μ H₁ - a H₂ - b H₃`. -/
noncomputable def sh357Ham1 (u : Fin 4 → ℝ) : ℝ := (1 / 2 : ℝ) * u 0 ^ 2
theorem sh357Ham1_def (u : Fin 4 → ℝ) : sh357Ham1 u = (1 / 2 : ℝ) * u 0 ^ 2 := by rfl

/-- `a`-coefficient Hamiltonian `H₂(u) = -(1/4) u₁⁴` in `H = H₀ - μ H₁ - a H₂ - b H₃`. -/
noncomputable def sh357Ham2 (u : Fin 4 → ℝ) : ℝ := -(1 / 4 : ℝ) * u 0 ^ 4
theorem sh357Ham2_def (u : Fin 4 → ℝ) : sh357Ham2 u = -(1 / 4 : ℝ) * u 0 ^ 4 := by rfl

/-- `b`-coefficient Hamiltonian `H₃(u) = (1/6) u₁⁶` in `H = H₀ - μ H₁ - a H₂ - b H₃`. -/
noncomputable def sh357Ham3 (u : Fin 4 → ℝ) : ℝ := (1 / 6 : ℝ) * u 0 ^ 6
theorem sh357Ham3_def (u : Fin 4 → ℝ) : sh357Ham3 u = (1 / 6 : ℝ) * u 0 ^ 6 := by rfl

/-- Linear-parameter splitting `H = H₀ - μ H₁ - a H₂ - b H₃` for SH357 (`L2403`). -/
theorem phaseHamiltonian_sh357_split (μ a b : ℝ) (u : Fin 4 → ℝ) :
    phaseHamiltonian 2 (sh357Potential μ a b) u =
      sh357Ham0 u - μ * sh357Ham1 u - a * sh357Ham2 u - b * sh357Ham3 u := by
  rw [phaseHamiltonian_def, sh357Potential_def, sh357Ham0_def, sh357Ham1_def,
    sh357Ham2_def, sh357Ham3_def]; ring

/-- Gradient `∇H₀` of `sh357Ham0`. -/
noncomputable def gradSh357Ham0 (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 0 + u 0 ^ 7, u 3 + 2 * u 1, -u 2, u 1]
theorem gradSh357Ham0_def (u : Fin 4 → ℝ) :
    gradSh357Ham0 u = ![u 0 + u 0 ^ 7, u 3 + 2 * u 1, -u 2, u 1] := by rfl

/-- Gradient `∇H₁` of `sh357Ham1`. -/
noncomputable def gradSh357Ham1 (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![u 0, 0, 0, 0]
theorem gradSh357Ham1_def (u : Fin 4 → ℝ) : gradSh357Ham1 u = ![u 0, 0, 0, 0] := by rfl

/-- Gradient `∇H₂` of `sh357Ham2`. -/
noncomputable def gradSh357Ham2 (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![-(u 0 ^ 3), 0, 0, 0]
theorem gradSh357Ham2_def (u : Fin 4 → ℝ) : gradSh357Ham2 u = ![-(u 0 ^ 3), 0, 0, 0] := by rfl

/-- Gradient `∇H₃` of `sh357Ham3`. -/
noncomputable def gradSh357Ham3 (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![u 0 ^ 5, 0, 0, 0]
theorem gradSh357Ham3_def (u : Fin 4 → ℝ) : gradSh357Ham3 u = ![u 0 ^ 5, 0, 0, 0] := by rfl

/-- Gradient splitting `∇H = ∇H₀ - μ ∇H₁ - a ∇H₂ - b ∇H₃` for SH357 (`L2408`). -/
theorem gradPhaseHamiltonian_sh357_split (μ a b : ℝ) (u : Fin 4 → ℝ) :
    gradPhaseHamiltonian 2 (sh357Deriv μ a b) u =
      gradSh357Ham0 u - μ • gradSh357Ham1 u - a • gradSh357Ham2 u - b • gradSh357Ham3 u := by
  ext i; fin_cases i <;>
    simp [gradPhaseHamiltonian_def, sh357Deriv_def, gradSh357Ham0_def, gradSh357Ham1_def,
      gradSh357Ham2_def, gradSh357Ham3_def]; ring

/-- Multi-multiplier Lagrange condition `∇H₀ = k ∇A + μ ∇H₁ + a ∇H₂ + b ∇H₃` (`L2408`). -/
theorem sh357_multi_lagrange_iff (k μ a b : ℝ) (u gradA : Fin 4 → ℝ) :
    gradPhaseHamiltonian 2 (sh357Deriv μ a b) u = k • gradA ↔
      gradSh357Ham0 u = k • gradA + μ • gradSh357Ham1 u +
        a • gradSh357Ham2 u + b • gradSh357Ham3 u := by
  rw [gradPhaseHamiltonian_sh357_split]; constructor
  · intro h; ext i; have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hi ⊢; linarith
  · intro h; ext i; have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hi ⊢; linarith

end AppendixEVariational

/-! ### 3. Section 6: `ac`-Boussinesq System, Conservation Laws, and `H_k = k A_k` -/

section AcBoussinesq

/-- Extended Boussinesq flux `f(u) = (1/2) u² + (α/3) u³` from `(1.25)`. -/
noncomputable def boussinesqFlux (α u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * u ^ 2 + (α / 3 : ℝ) * u ^ 3
theorem boussinesqFlux_def (α : ℝ) :
    boussinesqFlux α = fun u ↦ (1 / 2 : ℝ) * u ^ 2 + (α / 3 : ℝ) * u ^ 3 := by rfl
@[simp] theorem boussinesqFlux_apply (α u : ℝ) :
    boussinesqFlux α u = 2⁻¹ * u ^ 2 + α / 3 * u ^ 3 := by
  rw [boussinesqFlux_def]; simp only [one_div]

/-- Derivative `f'(u) = u + α u²` of `boussinesqFlux α`. -/
noncomputable def boussinesqFluxDeriv (α u : ℝ) : ℝ := u + α * u ^ 2
theorem boussinesqFluxDeriv_def (α : ℝ) :
    boussinesqFluxDeriv α = fun u ↦ u + α * u ^ 2 := by rfl
@[simp] theorem boussinesqFluxDeriv_apply (α u : ℝ) :
    boussinesqFluxDeriv α u = u + α * u ^ 2 := by rfl

/-- `HasDerivAt` for `boussinesqFlux α`. -/
theorem hasDerivAt_boussinesqFlux (α u : ℝ) :
    HasDerivAt (boussinesqFlux α) (boussinesqFluxDeriv α u) u := by
  refine (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).add
    ((hasDerivAt_pow 3 u).const_mul (α / 3 : ℝ))).congr_deriv ?_
  rw [boussinesqFluxDeriv_def]; ring

/-- Steady Boussinesq potential `F(h, u) = A u + B h - (1/2) g h² - (1/2) u² - h f(u) + C h u`
from `(1.27)`. -/
noncomputable def boussinesqF (g α A B C h u : ℝ) : ℝ :=
  A * u + B * h - (1 / 2 : ℝ) * g * h ^ 2 - (1 / 2 : ℝ) * u ^ 2 -
    h * boussinesqFlux α u + C * h * u
theorem boussinesqF_def (g α A B C h u : ℝ) :
    boussinesqF g α A B C h u = A * u + B * h - (1 / 2 : ℝ) * g * h ^ 2 -
      (1 / 2 : ℝ) * u ^ 2 - h * boussinesqFlux α u + C * h * u := by rfl

/-- Partial derivative `F_h(h, u) = B - g h - f(u) + C u`. -/
noncomputable def boussinesqFh (g α B C h u : ℝ) : ℝ :=
  B - g * h - boussinesqFlux α u + C * u
theorem boussinesqFh_def (g α B C h u : ℝ) :
    boussinesqFh g α B C h u = B - g * h - boussinesqFlux α u + C * u := by rfl

/-- Partial derivative `F_u(h, u) = A - u - h f'(u) + C h`. -/
noncomputable def boussinesqFu (α A C h u : ℝ) : ℝ :=
  A - u - h * boussinesqFluxDeriv α u + C * h
theorem boussinesqFu_def (α A C h u : ℝ) :
    boussinesqFu α A C h u = A - u - h * boussinesqFluxDeriv α u + C * h := by rfl

/-- Derivative of `h ↦ boussinesqF g α A B C h u` equals `boussinesqFh`. -/
theorem hasDerivAt_boussinesqF_h (g α A B C h u : ℝ) :
    HasDerivAt (fun h' ↦ boussinesqF g α A B C h' u) (boussinesqFh g α B C h u) h := by
  have hd := (((((hasDerivAt_const h (A * u)).add ((hasDerivAt_id h).const_mul B)).sub
    ((hasDerivAt_pow 2 h).const_mul ((1 / 2 : ℝ) * g))).sub_const
    ((1 / 2 : ℝ) * u ^ 2)).sub ((hasDerivAt_id h).mul_const (boussinesqFlux α u))).add
    (((hasDerivAt_id h).const_mul C).mul_const u)
  refine hd.congr_deriv ?_; rw [boussinesqFh_def]; ring

/-- Derivative of `u ↦ boussinesqF g α A B C h u` equals `boussinesqFu`. -/
theorem hasDerivAt_boussinesqF_u (g α A B C h u : ℝ) :
    HasDerivAt (fun u' ↦ boussinesqF g α A B C h u') (boussinesqFu α A C h u) u := by
  have hd := ((((((hasDerivAt_id u).const_mul A).add_const (B * h)).sub_const
    ((1 / 2 : ℝ) * g * h ^ 2)).sub ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ))).sub
    ((hasDerivAt_boussinesqFlux α u).const_mul h)).add ((hasDerivAt_id u).const_mul (C * h))
  refine hd.congr_deriv ?_; rw [boussinesqFu_def]; ring

/-- Time-dependent `ac`-Boussinesq mass equation `(1.24a)`. -/
noncomputable def boussinesqTimePDE1 (a α : ℝ) (H U : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ H x s) t +
    deriv (fun y ↦ U y t + H y t * boussinesqFluxDeriv α (U y t)) x +
    a * iteratedDeriv 3 (fun y ↦ U y t) x
theorem boussinesqTimePDE1_def (a α : ℝ) (H U : ℝ → ℝ → ℝ) (x t : ℝ) :
    boussinesqTimePDE1 a α H U x t = deriv (fun s ↦ H x s) t +
      deriv (fun y ↦ U y t + H y t * boussinesqFluxDeriv α (U y t)) x +
      a * iteratedDeriv 3 (fun y ↦ U y t) x := by rfl

/-- Time-dependent `ac`-Boussinesq momentum equation `(1.24b)`. -/
noncomputable def boussinesqTimePDE2 (c g α : ℝ) (H U : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ U x s) t + deriv (fun y ↦ boussinesqFlux α (U y t)) x +
    g * deriv (fun y ↦ H y t) x + c * iteratedDeriv 3 (fun y ↦ H y t) x
theorem boussinesqTimePDE2_def (c g α : ℝ) (H U : ℝ → ℝ → ℝ) (x t : ℝ) :
    boussinesqTimePDE2 c g α H U x t = deriv (fun s ↦ U x s) t +
      deriv (fun y ↦ boussinesqFlux α (U y t)) x + g * deriv (fun y ↦ H y t) x +
      c * iteratedDeriv 3 (fun y ↦ H y t) x := by rfl

/-- Moving-frame `ac`-Boussinesq residuals `(6.1a)` and `(6.1b)`. -/
noncomputable def boussinesqMovingFrame1 (a α C : ℝ) (h u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -C * deriv h x + deriv (fun y ↦ u y + h y * boussinesqFluxDeriv α (u y)) x +
    a * iteratedDeriv 3 u x
theorem boussinesqMovingFrame1_def (a α C : ℝ) (h u : ℝ → ℝ) (x : ℝ) :
    boussinesqMovingFrame1 a α C h u x = -C * deriv h x +
      deriv (fun y ↦ u y + h y * boussinesqFluxDeriv α (u y)) x +
      a * iteratedDeriv 3 u x := by rfl

/-- Moving-frame `ac`-Boussinesq residual `(6.1b)` (`-C u_x + f(u)_x + g h_x + c h_{xxx}`). -/
noncomputable def boussinesqMovingFrame2 (c g α C : ℝ) (h u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -C * deriv u x + deriv (fun y ↦ boussinesqFlux α (u y)) x +
    g * deriv h x + c * iteratedDeriv 3 h x
theorem boussinesqMovingFrame2_def (c g α C : ℝ) (h u : ℝ → ℝ) (x : ℝ) :
    boussinesqMovingFrame2 c g α C h u x = -C * deriv u x +
      deriv (fun y ↦ boussinesqFlux α (u y)) x + g * deriv h x + c * iteratedDeriv 3 h x := by rfl

private lemma deriv_comp_sub_const (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y ↦ f (y - c)) x = deriv f (x - c) := by
  simpa [sub_eq_add_neg] using deriv_comp_add_const f (-c) x

private lemma iteratedDeriv_comp_sub_const (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv n (fun y ↦ f (y - c)) x = iteratedDeriv n f (x - c) := by
  simpa [sub_eq_add_neg] using congrFun (iteratedDeriv_comp_add_const n f (-c)) x

/-- Moving-frame reduction `x ↦ x - C t` from `(1.24)` to `(6.1)`. -/
theorem boussinesqMovingFrame_reduction {a c g α C x t : ℝ} {h u : ℝ → ℝ}
    (hh : ContDiffAt ℝ 3 h (x - C * t)) (hu : ContDiffAt ℝ 3 u (x - C * t)) :
    boussinesqTimePDE1 a α (fun y s ↦ h (y - C * s)) (fun y s ↦ u (y - C * s)) x t =
        boussinesqMovingFrame1 a α C h u (x - C * t) ∧
      boussinesqTimePDE2 c g α (fun y s ↦ h (y - C * s)) (fun y s ↦ u (y - C * s)) x t =
        boussinesqMovingFrame2 c g α C h u (x - C * t) := by
  have harg : HasDerivAt (fun s ↦ x - C * s) (-C) t := by
    refine ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul C)).congr_deriv ?_; ring
  have hht : HasDerivAt (fun s ↦ h (x - C * s)) (-C * deriv h (x - C * t)) t :=
    ((hh.differentiableAt (by norm_num)).hasDerivAt.comp t harg).congr_deriv (by ring)
  have hut : HasDerivAt (fun s ↦ u (x - C * s)) (-C * deriv u (x - C * t)) t :=
    ((hu.differentiableAt (by norm_num)).hasDerivAt.comp t harg).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · rw [boussinesqTimePDE1_def, boussinesqMovingFrame1_def, hht.deriv,
      iteratedDeriv_comp_sub_const 3 u (C * t) x,
      deriv_comp_sub_const (fun y ↦ u y + h y * boussinesqFluxDeriv α (u y)) (C * t) x]
  · rw [boussinesqTimePDE2_def, boussinesqMovingFrame2_def, hut.deriv,
      deriv_comp_sub_const (fun y ↦ boussinesqFlux α (u y)) (C * t) x,
      deriv_comp_sub_const h (C * t) x, iteratedDeriv_comp_sub_const 3 h (C * t) x]

/-- Integrated steady Boussinesq residuals `(6.2)`: `a u_{xx} - F_u` and `c h_{xx} - F_h`. -/
noncomputable def boussinesqSteadyRes1 (a α A C : ℝ) (h u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * iteratedDeriv 2 u x - boussinesqFu α A C (h x) (u x)
theorem boussinesqSteadyRes1_def (a α A C : ℝ) (h u : ℝ → ℝ) (x : ℝ) :
    boussinesqSteadyRes1 a α A C h u x =
      a * iteratedDeriv 2 u x - boussinesqFu α A C (h x) (u x) := by rfl

/-- Integrated steady Boussinesq residual `(6.2b)`: `c h_{xx} - F_h`. -/
noncomputable def boussinesqSteadyRes2 (c g α B C : ℝ) (h u : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * iteratedDeriv 2 h x - boussinesqFh g α B C (h x) (u x)
theorem boussinesqSteadyRes2_def (c g α B C : ℝ) (h u : ℝ → ℝ) (x : ℝ) :
    boussinesqSteadyRes2 c g α B C h u x =
      c * iteratedDeriv 2 h x - boussinesqFh g α B C (h x) (u x) := by rfl

/-- Differentiating `(6.2)` yields the moving-frame equations `(6.1)`. -/
theorem hasDerivAt_boussinesqSteadyRes {a c g α A B C x : ℝ} {h u : ℝ → ℝ}
    (hh : ContDiffAt ℝ 3 h x) (hu : ContDiffAt ℝ 3 u x) :
    HasDerivAt (boussinesqSteadyRes1 a α A C h u) (boussinesqMovingFrame1 a α C h u x) x ∧
      HasDerivAt (boussinesqSteadyRes2 c g α B C h u)
        (boussinesqMovingFrame2 c g α C h u x) x := by
  have hd_h : HasDerivAt h (deriv h x) x := (hh.differentiableAt (by norm_num)).hasDerivAt
  have hd_u : HasDerivAt u (deriv u x) x := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hd_u2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 3) hu (by omega)
  have hd_h2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 3) hh (by omega)
  have hfd : HasDerivAt (fun y ↦ u y + h y * boussinesqFluxDeriv α (u y))
      (deriv (fun y ↦ u y + h y * boussinesqFluxDeriv α (u y)) x) x := by
    have hf' : DifferentiableAt ℝ (boussinesqFluxDeriv α) (u x) := by
      rw [boussinesqFluxDeriv_def]
      exact differentiableAt_id.add ((differentiableAt_id.pow 2).const_mul α)
    exact (hd_u.differentiableAt.add
      (hd_h.differentiableAt.mul (hf'.comp x hd_u.differentiableAt))).hasDerivAt
  have hflux : HasDerivAt (fun y ↦ boussinesqFlux α (u y))
      (deriv (fun y ↦ boussinesqFlux α (u y)) x) x :=
    ((hasDerivAt_boussinesqFlux α (u x)).comp x hd_u).differentiableAt.hasDerivAt
  refine ⟨?_, ?_⟩
  · convert (hd_u2.const_mul a).sub
        (((hasDerivAt_const x A).sub hfd).add (hd_h.const_mul C)) using 1
    · funext y; rw [boussinesqSteadyRes1_def, boussinesqFu_def]
      simp only [Pi.sub_apply, Pi.add_apply]; ring
    · rw [boussinesqMovingFrame1_def]; ring
  · convert (hd_h2.const_mul c).sub
        ((((hasDerivAt_const x B).sub (hd_h.const_mul g)).sub hflux).add
          (hd_u.const_mul C)) using 1
    · funext y; rw [boussinesqSteadyRes2_def, boussinesqFh_def]
      simp only [Pi.sub_apply, Pi.add_apply]
    · rw [boussinesqMovingFrame2_def]; ring

/-- Rescaled `2π`-periodic system `(6.7)` at `g = 1, A = -2, B = 2, C = 0` (`L1863`). -/
theorem boussinesqRescaledSteady_eq_zero_iff {a c α k x : ℝ} {û ĥ : ℝ → ℝ}
    (hû : ContDiffAt ℝ 2 û (k * x)) (hĥ : ContDiffAt ℝ 2 ĥ (k * x)) :
    (boussinesqSteadyRes1 a α (-2) 0 (fun y ↦ ĥ (k * y)) (fun y ↦ û (k * y)) x = 0 ∧
        boussinesqSteadyRes2 c 1 α 2 0 (fun y ↦ ĥ (k * y)) (fun y ↦ û (k * y)) x = 0) ↔
      (a * k ^ 2 * iteratedDeriv 2 û (k * x) + û (k * x) +
          ĥ (k * x) * (û (k * x) + α * û (k * x) ^ 2) = -2 ∧
        c * k ^ 2 * iteratedDeriv 2 ĥ (k * x) + ĥ (k * x) +
          (1 / 2 : ℝ) * û (k * x) ^ 2 + (α / 3 : ℝ) * û (k * x) ^ 3 = 2) := by
  have hu2 : iteratedDeriv 2 (fun y ↦ û (k * y)) x = k ^ 2 * iteratedDeriv 2 û (k * x) := by
    simpa [add_zero] using
      (iteratedDeriv_comp_affine_at k 0 2 (by simpa [add_zero] using hû)).trans (smul_eq_mul _ _)
  have hh2 : iteratedDeriv 2 (fun y ↦ ĥ (k * y)) x = k ^ 2 * iteratedDeriv 2 ĥ (k * x) := by
    simpa [add_zero] using
      (iteratedDeriv_comp_affine_at k 0 2 (by simpa [add_zero] using hĥ)).trans (smul_eq_mul _ _)
  rw [boussinesqSteadyRes1_def, boussinesqSteadyRes2_def, boussinesqFu_def, boussinesqFh_def,
    boussinesqFluxDeriv_def, boussinesqFlux_def, hu2, hh2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Steady Boussinesq Lagrangian `(6.3a)` and Hamiltonian `(6.3b)` densities. -/
noncomputable def boussinesqLagrangian (a c g α A B C : ℝ) (h u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * deriv u x ^ 2 + (1 / 2 : ℝ) * c * deriv h x ^ 2 +
    boussinesqF g α A B C (h x) (u x)
theorem boussinesqLagrangian_def (a c g α A B C : ℝ) (h u : ℝ → ℝ) (x : ℝ) :
    boussinesqLagrangian a c g α A B C h u x = (1 / 2 : ℝ) * a * deriv u x ^ 2 +
      (1 / 2 : ℝ) * c * deriv h x ^ 2 + boussinesqF g α A B C (h x) (u x) := by rfl

/-- Steady Boussinesq Hamiltonian `(6.3b)`: `(a/2) u_x² + (c/2) h_x² - F(h, u)`. -/
noncomputable def boussinesqHamiltonian (a c g α A B C : ℝ) (h u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * deriv u x ^ 2 + (1 / 2 : ℝ) * c * deriv h x ^ 2 -
    boussinesqF g α A B C (h x) (u x)
theorem boussinesqHamiltonian_def (a c g α A B C : ℝ) (h u : ℝ → ℝ) (x : ℝ) :
    boussinesqHamiltonian a c g α A B C h u x = (1 / 2 : ℝ) * a * deriv u x ^ 2 +
      (1 / 2 : ℝ) * c * deriv h x ^ 2 - boussinesqF g α A B C (h x) (u x) := by rfl

/-- Ensemble action density `(6.4)`: `A = a u_x u_s + c h_x h_s`. -/
noncomputable def boussinesqEnsembleAction (a c : ℝ) (h u : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  a * deriv (fun x' ↦ u x' s) x * deriv (fun s' ↦ u x s') s +
    c * deriv (fun x' ↦ h x' s) x * deriv (fun s' ↦ h x s') s
theorem boussinesqEnsembleAction_def (a c : ℝ) (h u : ℝ → ℝ → ℝ) (x s : ℝ) :
    boussinesqEnsembleAction a c h u x s =
      a * deriv (fun x' ↦ u x' s) x * deriv (fun s' ↦ u x s') s +
        c * deriv (fun x' ↦ h x' s) x * deriv (fun s' ↦ h x s') s := by rfl

private lemma hasDerivAt_boussinesqF_comp (g α A B C : ℝ) {x h' u' : ℝ} {h u : ℝ → ℝ}
    (hh : HasDerivAt h h' x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y ↦ boussinesqF g α A B C (h y) (u y))
      (boussinesqFh g α B C (h x) (u x) * h' + boussinesqFu α A C (h x) (u x) * u') x := by
  have hf := (hasDerivAt_boussinesqFlux α (u x)).comp x hu
  convert (((((hu.const_mul A).add (hh.const_mul B)).sub
    ((hh.pow 2).const_mul ((1 / 2 : ℝ) * g))).sub
    ((hu.pow 2).const_mul (1 / 2 : ℝ))).sub (hh.mul hf)).add ((hh.const_mul C).mul hu) using 1
  · funext y; exact (boussinesqF_def g α A B C (h y) (u y)).symm
  · rw [boussinesqFh_def, boussinesqFu_def]; dsimp only [Function.comp_apply]; ring

/-- Spatial derivative `dH/dx = u_x (a u_{xx} - F_u) + h_x (c h_{xx} - F_h)`. -/
theorem hasDerivAt_boussinesqHamiltonian {a c g α A B C x : ℝ} {h u : ℝ → ℝ}
    (hh : ContDiffAt ℝ 2 h x) (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt (boussinesqHamiltonian a c g α A B C h u)
      (deriv u x * boussinesqSteadyRes1 a α A C h u x +
        deriv h x * boussinesqSteadyRes2 c g α B C h u x) x := by
  have hu0 : HasDerivAt u (deriv u x) x := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hh0 : HasDerivAt h (deriv h x) x := (hh.differentiableAt (by norm_num)).hasDerivAt
  have hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 2) hu (by omega)
  have hh1 : HasDerivAt (deriv h) (iteratedDeriv 2 h x) x := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 2) hh (by omega)
  convert (((hu1.pow 2).const_mul ((1 / 2 : ℝ) * a)).add
    ((hh1.pow 2).const_mul ((1 / 2 : ℝ) * c))).sub
      (hasDerivAt_boussinesqF_comp g α A B C hh0 hu0) using 1
  · funext y; exact (boussinesqHamiltonian_def a c g α A B C h u y).symm
  · rw [boussinesqSteadyRes1_def, boussinesqSteadyRes2_def]; ring

/-- Conservation of `boussinesqHamiltonian` along solutions of `(6.2)`. -/
theorem boussinesqHamiltonian_eq_of_steady {a c g α A B C : ℝ} {h u : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hh : ∀ x ∈ s, ContDiffAt ℝ 2 h x) (hu : ∀ x ∈ s, ContDiffAt ℝ 2 u x)
    (h1 : ∀ x ∈ s, boussinesqSteadyRes1 a α A C h u x = 0)
    (h2 : ∀ x ∈ s, boussinesqSteadyRes2 c g α B C h u x = 0)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    boussinesqHamiltonian a c g α A B C h u x = boussinesqHamiltonian a c g α A B C h u x₀ := by
  have hd : ∀ y ∈ s, HasDerivWithinAt (boussinesqHamiltonian a c g α A B C h u) 0 s y :=
    fun y hy ↦ by
      have h' := (hasDerivAt_boussinesqHamiltonian (a := a) (c := c) (g := g) (α := α) (A := A)
        (B := B) (C := C) (hh y hy) (hu y hy)).hasDerivWithinAt (s := s)
      rwa [h1 y hy, h2 y hy, mul_zero, mul_zero, add_zero] at h'
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := boussinesqHamiltonian a c g α A B C h u) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hx₀ hx

private lemma boussinesq_lagrangian_hasDerivAt_s {a c g α A B C x s : ℝ} {h u : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hh : ContDiffOn ℝ 2 (Function.uncurry h) Ω)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hxs : (x, s) ∈ Ω) :
    HasDerivAt (fun s' ↦ boussinesqLagrangian a c g α A B C
        (fun x' ↦ h x' s') (fun x' ↦ u x' s') x)
      (a * partialFst (Function.uncurry u) (x, s) *
          partialSnd (partialFst (Function.uncurry u)) (x, s) +
        c * partialFst (Function.uncurry h) (x, s) *
          partialSnd (partialFst (Function.uncurry h)) (x, s) +
        boussinesqFh g α B C (h x s) (u x s) * partialSnd (Function.uncurry h) (x, s) +
        boussinesqFu α A C (h x s) (u x s) * partialSnd (Function.uncurry u) (x, s)) s := by
  have huf : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hu
      (by norm_num)
  have hhf : ContDiffOn ℝ 1 (partialFst (Function.uncurry h)) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hh
      (by norm_num)
  have hux := (contDiffOn_differentiableAt_snd huf hΩ le_rfl hxs).hasDerivAt
  have hhx := (contDiffOn_differentiableAt_snd hhf hΩ le_rfl hxs).hasDerivAt
  have hu0 := (contDiffOn_differentiableAt_snd hu hΩ (by norm_num) hxs).hasDerivAt
  have hh0 := (contDiffOn_differentiableAt_snd hh hΩ (by norm_num) hxs).hasDerivAt
  convert (((hux.pow 2).const_mul ((1 / 2 : ℝ) * a)).add
    ((hhx.pow 2).const_mul ((1 / 2 : ℝ) * c))).add
      (hasDerivAt_boussinesqF_comp g α A B C hh0 hu0) using 1
  · funext s'; rw [boussinesqLagrangian_def]; rfl
  · simp only [partialSnd_def, Function.uncurry_apply_pair]; ring

/-- Ensemble conservation law `(6.5)`:
`L_s + u_s (a u_{xx} - F_u) + h_s (c h_{xx} - F_h) = A_x`. -/
theorem boussinesqEnsembleConservationLaw {a c g α A B C x s : ℝ} {h u : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hh : ContDiffOn ℝ 2 (Function.uncurry h) Ω)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) Ω) (hxs : (x, s) ∈ Ω) :
    deriv (fun s' ↦ boussinesqLagrangian a c g α A B C
        (fun x' ↦ h x' s') (fun x' ↦ u x' s') x) s +
      deriv (fun s' ↦ u x s') s * boussinesqSteadyRes1 a α A C (fun x' ↦ h x' s)
        (fun x' ↦ u x' s) x +
      deriv (fun s' ↦ h x s') s * boussinesqSteadyRes2 c g α B C (fun x' ↦ h x' s)
        (fun x' ↦ u x' s) x =
      deriv (fun x' ↦ boussinesqEnsembleAction a c h u x' s) x := by
  let Fu := Function.uncurry u; let Fh := Function.uncurry h
  have huf : ContDiffOn ℝ 1 (partialFst Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hu
      (by norm_num)
  have hus : ContDiffOn ℝ 1 (partialSnd Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hu
      (by norm_num)
  have hhf : ContDiffOn ℝ 1 (partialFst Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hh
      (by norm_num)
  have hhs : ContDiffOn ℝ 1 (partialSnd Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hh
      (by norm_num)
  have hAx : HasDerivAt (fun x' ↦ boussinesqEnsembleAction a c h u x' s)
      (a * partialFst (partialFst Fu) (x, s) * partialSnd Fu (x, s) +
        a * partialFst Fu (x, s) * partialFst (partialSnd Fu) (x, s) +
        c * partialFst (partialFst Fh) (x, s) * partialSnd Fh (x, s) +
        c * partialFst Fh (x, s) * partialFst (partialSnd Fh) (x, s)) x := by
    convert (((contDiffOn_differentiableAt_fst huf hΩ le_rfl hxs).hasDerivAt.const_mul a).mul
        (contDiffOn_differentiableAt_fst hus hΩ le_rfl hxs).hasDerivAt).add
      (((contDiffOn_differentiableAt_fst hhf hΩ le_rfl hxs).hasDerivAt.const_mul c).mul
        (contDiffOn_differentiableAt_fst hhs hΩ le_rfl hxs).hasDerivAt) using 1
    · funext x'; rw [boussinesqEnsembleAction_def]; rfl
    · simp only [partialFst_def]; ring
  have hu2 : iteratedDeriv 2 (fun x' ↦ u x' s) x = partialFst (partialFst Fu) (x, s) :=
    (partialFst_iterate_uncurry u 2 x s).symm
  have hh2 : iteratedDeriv 2 (fun x' ↦ h x' s) x = partialFst (partialFst Fh) (x, s) :=
    (partialFst_iterate_uncurry h 2 x s).symm
  rw [(boussinesq_lagrangian_hasDerivAt_s hΩ hh hu hxs).deriv, hAx.deriv,
    boussinesqSteadyRes1_def, boussinesqSteadyRes2_def, hu2, hh2,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu hxs,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hh hxs]
  change _ + partialSnd Fu (x, s) * _ + partialSnd Fh (x, s) * _ = _; ring

/-- Relative integral invariant `(6.6)` (`L1851`): `d/dx ∫₀^{2π} A(x, s) ds = 0` for
`2π`-periodic ensembles solving `(6.2)`. -/
theorem hasDerivAt_integral_boussinesqEnsembleAction_eq_zero {a c g α A B C x : ℝ}
    {h u : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hx : x ∈ I)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) (I ×ˢ Set.univ))
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (I ×ˢ Set.univ))
    (hhper : ∀ x' ∈ I, Function.Periodic (h x') (2 * Real.pi))
    (huper : ∀ x' ∈ I, Function.Periodic (u x') (2 * Real.pi))
    (h1 : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      boussinesqSteadyRes1 a α A C (fun x' ↦ h x' s) (fun x' ↦ u x' s) x = 0)
    (h2 : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      boussinesqSteadyRes2 c g α B C (fun x' ↦ h x' s) (fun x' ↦ u x' s) x = 0) :
    HasDerivAt (fun x' ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), boussinesqEnsembleAction a c h u x' s)
      0 x := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let Fu := Function.uncurry u; let Fh := Function.uncurry h
  have huf : ContDiffOn ℝ 1 (partialFst Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hu
      (by norm_num)
  have hus : ContDiffOn ℝ 1 (partialSnd Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hu
      (by norm_num)
  have hhf : ContDiffOn ℝ 1 (partialFst Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hh
      (by norm_num)
  have hhs : ContDiffOn ℝ 1 (partialSnd Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hh
      (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦
    a * partialFst Fu p * partialSnd Fu p + c * partialFst Fh p * partialSnd Fh p
  have hG : ContDiffOn ℝ 1 G Ω :=
    ((contDiffOn_const.mul huf).mul hus).add ((contDiffOn_const.mul hhf).mul hhs)
  obtain ⟨_, hderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hΩ hG
    (fun p hp ↦ ⟨by simpa using hp.1 ▸ hx, Set.mem_univ _⟩)
  let Ls : ℝ → ℝ := fun s ↦ boussinesqLagrangian a c g α A B C
    (fun x' ↦ h x' s) (fun x' ↦ u x' s) x
  have hLs_per : Function.Periodic Ls (2 * Real.pi) := fun s ↦ by
    have heu : (fun x' ↦ u x' (s + 2 * Real.pi)) =ᶠ[𝓝 x] fun x' ↦ u x' s := by
      filter_upwards [hI.mem_nhds hx] with x' hx'; exact huper x' hx' s
    have heh : (fun x' ↦ h x' (s + 2 * Real.pi)) =ᶠ[𝓝 x] fun x' ↦ h x' s := by
      filter_upwards [hI.mem_nhds hx] with x' hx'; exact hhper x' hx' s
    simp only [Ls, boussinesqLagrangian_def, huper x hx s, hhper x hx s,
      heu.deriv_eq, heh.deriv_eq]
  have hLs_eq : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), fderiv ℝ G (x, s) (1, 0) = deriv Ls s :=
    fun s hs ↦ by
      have hxs : (x, s) ∈ Ω := ⟨hx, Set.mem_univ _⟩
      rw [← contDiffOn_partialFst_eq_fderiv hG hΩ le_rfl hxs, partialFst_def]
      change deriv (fun x' ↦ boussinesqEnsembleAction a c h u x' s) x = deriv Ls s
      rw [← boussinesqEnsembleConservationLaw (g := g) (α := α) (A := A) (B := B) (C := C)
        hΩ hh hu hxs, h1 s hs, h2 s hs, mul_zero, mul_zero, add_zero, add_zero]
  have hcont : ContinuousOn (deriv Ls) (Icc (0 : ℝ) (2 * Real.pi)) :=
    (((hG.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨hx, Set.mem_univ _⟩)).clm_apply continuousOn_const).congr
      fun s hs ↦ (hLs_eq s hs).symm
  have hint0 : ∫ s in (0 : ℝ)..(2 * Real.pi), fderiv ℝ G (x, s) (1, 0) = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      hLs_eq s (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hs)]
    exact integral_deriv_periodic_eq_zero hLs_per
      (fun s _ ↦ (boussinesq_lagrangian_hasDerivAt_s hΩ hh hu
        ⟨hx, Set.mem_univ _⟩).differentiableAt)
      ((Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hcont).intervalIntegrable)
  rwa [hint0] at hderiv

/-- Periodic action `(6.8)` for `ac`-Boussinesq:
`A(k) = (1/(2π)) ∫₀^{2π} (a k û_z² + c k ĥ_z²) dz`. -/
noncomputable def boussinesqPeriodicAction (a c k : ℝ) (û ĥ : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (a * k * deriv û z ^ 2 + c * k * deriv ĥ z ^ 2)
theorem boussinesqPeriodicAction_def (a c k : ℝ) (û ĥ : ℝ → ℝ) :
    boussinesqPeriodicAction a c k û ĥ = (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (a * k * deriv û z ^ 2 + c * k * deriv ĥ z ^ 2) := by rfl
@[simp] theorem boussinesqPeriodicAction_apply (a c k : ℝ) (û ĥ : ℝ → ℝ) :
    boussinesqPeriodicAction a c k û ĥ = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (a * k * deriv û z ^ 2 + c * k * deriv ĥ z ^ 2) := by
  rw [boussinesqPeriodicAction_def, one_div, _root_.mul_inv_rev]

/-- Rescaled periodic Boussinesq Hamiltonian, averaged Hamiltonian, and averaged Lagrangian. -/
noncomputable def boussinesqPeriodicHamiltonian (a c g α A B C k : ℝ) (ĥ û : ℝ → ℝ)
    (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 + (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 -
    boussinesqF g α A B C (ĥ z) (û z)
theorem boussinesqPeriodicHamiltonian_def (a c g α A B C k : ℝ) (ĥ û : ℝ → ℝ) (z : ℝ) :
    boussinesqPeriodicHamiltonian a c g α A B C k ĥ û z =
      (1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 + (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 -
        boussinesqF g α A B C (ĥ z) (û z) := by rfl

/-- Averaged rescaled periodic Boussinesq Hamiltonian. -/
noncomputable def boussinesqAvgHamiltonian (a c g α A B C k : ℝ) (ĥ û : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    boussinesqPeriodicHamiltonian a c g α A B C k ĥ û z
theorem boussinesqAvgHamiltonian_def (a c g α A B C k : ℝ) (ĥ û : ℝ → ℝ) :
    boussinesqAvgHamiltonian a c g α A B C k ĥ û = (1 / (2 * Real.pi)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), boussinesqPeriodicHamiltonian a c g α A B C k ĥ û z := by rfl

/-- Averaged rescaled periodic Boussinesq Lagrangian. -/
noncomputable def boussinesqAvgLagrangian (a c g α A B C k : ℝ) (ĥ û : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    ((1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 + (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 +
      boussinesqF g α A B C (ĥ z) (û z))
theorem boussinesqAvgLagrangian_def (a c g α A B C k : ℝ) (ĥ û : ℝ → ℝ) :
    boussinesqAvgLagrangian a c g α A B C k ĥ û = (1 / (2 * Real.pi)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 +
        (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 + boussinesqF g α A B C (ĥ z) (û z)) := by rfl

/-- Rescaled steady residuals `a k² û_{zz} - F_u(ĥ, û)` and `c k² ĥ_{zz} - F_h(ĥ, û)`. -/
noncomputable def boussinesqRescaledRes1 (a α A C k : ℝ) (ĥ û : ℝ → ℝ) (z : ℝ) : ℝ :=
  a * k ^ 2 * iteratedDeriv 2 û z - boussinesqFu α A C (ĥ z) (û z)
theorem boussinesqRescaledRes1_def (a α A C k : ℝ) (ĥ û : ℝ → ℝ) (z : ℝ) :
    boussinesqRescaledRes1 a α A C k ĥ û z =
      a * k ^ 2 * iteratedDeriv 2 û z - boussinesqFu α A C (ĥ z) (û z) := by rfl

/-- Rescaled steady residual `c k² ĥ_{zz} - F_h(ĥ, û)`. -/
noncomputable def boussinesqRescaledRes2 (c g α B C k : ℝ) (ĥ û : ℝ → ℝ) (z : ℝ) : ℝ :=
  c * k ^ 2 * iteratedDeriv 2 ĥ z - boussinesqFh g α B C (ĥ z) (û z)
theorem boussinesqRescaledRes2_def (c g α B C k : ℝ) (ĥ û : ℝ → ℝ) (z : ℝ) :
    boussinesqRescaledRes2 c g α B C k ĥ û z =
      c * k ^ 2 * iteratedDeriv 2 ĥ z - boussinesqFh g α B C (ĥ z) (û z) := by rfl

/-- Legendre identity `H̄ + L̄ = k * A` for `ac`-Boussinesq. -/
theorem boussinesqAvgHamiltonian_add_boussinesqAvgLagrangian {a c g α A B C k : ℝ}
    {ĥ û : ℝ → ℝ} (hĥ : ContDiff ℝ 1 ĥ) (hû : ContDiff ℝ 1 û) :
    boussinesqAvgHamiltonian a c g α A B C k ĥ û +
        boussinesqAvgLagrangian a c g α A B C k ĥ û =
      k * boussinesqPeriodicAction a c k û ĥ := by
  have hFc : Continuous fun z ↦ boussinesqF g α A B C (ĥ z) (û z) := by
    simp only [boussinesqF_def, boussinesqFlux_def]
    exact (((((continuous_const.mul hû.continuous).add (continuous_const.mul hĥ.continuous)).sub
      (continuous_const.mul (hĥ.continuous.pow 2))).sub
      (continuous_const.mul (hû.continuous.pow 2))).sub
      (hĥ.continuous.mul ((continuous_const.mul (hû.continuous.pow 2)).add
        (continuous_const.mul (hû.continuous.pow 3))))).add
      ((continuous_const.mul hĥ.continuous).mul hû.continuous)
  have hK : Continuous fun z ↦ (1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 +
      (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 :=
    (continuous_const.mul ((hû.continuous_deriv le_rfl).pow 2)).add
      (continuous_const.mul ((hĥ.continuous_deriv le_rfl).pow 2))
  have hiH : IntervalIntegrable (fun z ↦ (1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 +
      (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 - boussinesqF g α A B C (ĥ z) (û z))
      volume 0 (2 * Real.pi) := (hK.sub hFc).intervalIntegrable _ _
  have hiL : IntervalIntegrable (fun z ↦ (1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 +
      (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 + boussinesqF g α A B C (ĥ z) (û z))
      volume 0 (2 * Real.pi) := (hK.add hFc).intervalIntegrable _ _
  rw [boussinesqAvgHamiltonian_def, boussinesqAvgLagrangian_def, boussinesqPeriodicAction_def]
  simp_rw [boussinesqPeriodicHamiltonian_def]
  rw [← mul_add, ← intervalIntegral.integral_add hiH hiL,
    show (fun z ↦ ((1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 +
        (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 - boussinesqF g α A B C (ĥ z) (û z)) +
      ((1 / 2 : ℝ) * a * k ^ 2 * deriv û z ^ 2 + (1 / 2 : ℝ) * c * k ^ 2 * deriv ĥ z ^ 2 +
        boussinesqF g α A B C (ĥ z) (û z))) =
      fun z ↦ k * (a * k * deriv û z ^ 2 + c * k * deriv ĥ z ^ 2) from funext fun z ↦ by ring,
    intervalIntegral.integral_const_mul]; ring

/-- `d/dk boussinesqAvgLagrangian = boussinesqPeriodicAction` along periodic solutions
of `(6.2)`. -/
theorem hasDerivAt_boussinesqAvgLagrangian_eq_periodicAction {a c g α A B C : ℝ}
    {ĥ û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hĥ : ContDiffOn ℝ 2 (Function.uncurry ĥ) (I ×ˢ Set.univ))
    (hû : ContDiffOn ℝ 2 (Function.uncurry û) (I ×ˢ Set.univ))
    (hhper : ∀ k' ∈ I, Function.Periodic (ĥ k') (2 * Real.pi))
    (huper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hr1 : ∀ z, boussinesqRescaledRes1 a α A C k (ĥ k) (û k) z = 0)
    (hr2 : ∀ z, boussinesqRescaledRes2 c g α B C k (ĥ k) (û k) z = 0) :
    HasDerivAt (fun k' ↦ boussinesqAvgLagrangian a c g α A B C k' (ĥ k') (û k'))
      (boussinesqPeriodicAction a c k (û k) (ĥ k)) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let Fu := Function.uncurry û; let Fh := Function.uncurry ĥ
  have huz : ContDiffOn ℝ 1 (partialSnd Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hû
      (by norm_num)
  have hhz : ContDiffOn ℝ 1 (partialSnd Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hĥ
      (by norm_num)
  have huf : ContDiffOn ℝ 1 (partialFst Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hû
      (by norm_num)
  have hhf : ContDiffOn ℝ 1 (partialFst Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hĥ
      (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * a * p.1 ^ 2 * partialSnd Fu p ^ 2 +
    (1 / 2 : ℝ) * c * p.1 ^ 2 * partialSnd Fh p ^ 2 + boussinesqF g α A B C (Fh p) (Fu p)
  have hG : ContDiffOn ℝ 1 G Ω := by
    have hu1 : ContDiffOn ℝ 1 Fu Ω := hû.of_le (by norm_num)
    have hh1 : ContDiffOn ℝ 1 Fh Ω := hĥ.of_le (by norm_num)
    have hF1 : ContDiffOn ℝ 1 (fun p ↦ boussinesqF g α A B C (Fh p) (Fu p)) Ω := by
      simp only [boussinesqF_def, boussinesqFlux_def]
      exact (((((contDiffOn_const.mul hu1).add (contDiffOn_const.mul hh1)).sub
        (contDiffOn_const.mul (hh1.pow 2))).sub (contDiffOn_const.mul (hu1.pow 2))).sub
        (hh1.mul ((contDiffOn_const.mul (hu1.pow 2)).add
          (contDiffOn_const.mul (hu1.pow 3))))).add ((contDiffOn_const.mul hh1).mul hu1)
    exact (((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul (huz.pow 2)).add
      ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul (hhz.pow 2))).add hF1
  have hGeq : (fun k' ↦ boussinesqAvgLagrangian a c g α A B C k' (ĥ k') (û k')) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) := funext fun _ ↦ by
    rw [boussinesqAvgLagrangian_def]; rfl
  rw [hGeq]; refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  rw [boussinesqPeriodicAction_def]; congr 1
  have hsu : ContDiff ℝ 2 (û k) := contDiff_slice_fst hk hû
  have hsh : ContDiff ℝ 2 (ĥ k) := contDiff_slice_fst hk hĥ
  have huk := contDiff_slice_fst hk huf; have hhk := contDiff_slice_fst hk hhf
  have hibpU : ∫ z in (0 : ℝ)..(2 * Real.pi),
      deriv (û k) z * deriv (fun w ↦ partialFst Fu (k, w)) z =
      -∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 (û k) z * partialFst Fu (k, z) := by
    have hdu := contDiff_iteratedDeriv_of_le (k := 1) (m := 1) hsu
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using intervalIntegral_mul_deriv_periodic
      (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv (huper k hk) 1)
      (partialFst_periodic_of_periodic hI hk huper)
      (fun z _ ↦ by simpa [iteratedDeriv_one] using hdu.differentiable one_ne_zero z)
      (fun z _ ↦ huk.differentiable one_ne_zero z)
      (by simpa [iteratedDeriv_one] using (hdu.continuous_deriv le_rfl).continuousOn)
      (huk.continuous_deriv le_rfl).continuousOn
  have hibpH : ∫ z in (0 : ℝ)..(2 * Real.pi),
      deriv (ĥ k) z * deriv (fun w ↦ partialFst Fh (k, w)) z =
      -∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 (ĥ k) z * partialFst Fh (k, z) := by
    have hdh := contDiff_iteratedDeriv_of_le (k := 1) (m := 1) hsh
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using intervalIntegral_mul_deriv_periodic
      (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv (hhper k hk) 1)
      (partialFst_periodic_of_periodic hI hk hhper)
      (fun z _ ↦ by simpa [iteratedDeriv_one] using hdh.differentiable one_ne_zero z)
      (fun z _ ↦ hhk.differentiable one_ne_zero z)
      (by simpa [iteratedDeriv_one] using (hdh.continuous_deriv le_rfl).continuousOn)
      (hhk.continuous_deriv le_rfl).continuousOn
  have hpf : ∀ z, partialFst G (k, z) = (a * k * deriv (û k) z ^ 2 + c * k * deriv (ĥ k) z ^ 2) +
      (a * k ^ 2 * (deriv (û k) z * deriv (fun w ↦ partialFst Fu (k, w)) z) +
        c * k ^ 2 * (deriv (ĥ k) z * deriv (fun w ↦ partialFst Fh (k, w)) z) +
        (boussinesqFu α A C (ĥ k z) (û k z) * partialFst Fu (k, z) +
          boussinesqFh g α B C (ĥ k z) (û k z) * partialFst Fh (k, z))) := fun z ↦ by
    have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
    have hd0u := (contDiffOn_differentiableAt_fst hû hΩ (by norm_num) hkz).hasDerivAt
    have hd0h := (contDiffOn_differentiableAt_fst hĥ hΩ (by norm_num) hkz).hasDerivAt
    have hd1u := (contDiffOn_differentiableAt_fst huz hΩ le_rfl hkz).hasDerivAt
    have hd1h := (contDiffOn_differentiableAt_fst hhz hΩ le_rfl hkz).hasDerivAt
    have hpt : HasDerivAt (fun x ↦ G (x, z))
        (a * k * partialSnd Fu (k, z) ^ 2 +
          a * k ^ 2 * partialSnd Fu (k, z) * partialFst (partialSnd Fu) (k, z) +
          c * k * partialSnd Fh (k, z) ^ 2 +
          c * k ^ 2 * partialSnd Fh (k, z) * partialFst (partialSnd Fh) (k, z) +
          boussinesqFh g α B C (Fh (k, z)) (Fu (k, z)) * partialFst Fh (k, z) +
          boussinesqFu α A C (Fh (k, z)) (Fu (k, z)) * partialFst Fu (k, z)) k := by
      refine (((((hasDerivAt_id k).fun_pow 2).const_mul ((1 / 2 : ℝ) * a)).fun_mul
        (hd1u.fun_pow 2)).fun_add ((((hasDerivAt_id k).fun_pow 2).const_mul
        ((1 / 2 : ℝ) * c)).fun_mul (hd1h.fun_pow 2)) |>.fun_add
        (hasDerivAt_boussinesqF_comp g α A B C hd0h hd0u)).congr_deriv ?_
      simp only [partialFst_def, id_eq]; ring
    change deriv (fun k' ↦ G (k', z)) k = _
    rw [hpt.deriv, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hû hkz,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hĥ hkz]
    simp only [partialSnd_def, Fu, Fh, Function.uncurry_apply_pair]; ring
  have hiA : IntervalIntegrable (fun z ↦ a * k * deriv (û k) z ^ 2 + c * k * deriv (ĥ k) z ^ 2)
      volume 0 (2 * Real.pi) :=
    ((continuous_const.mul ((hsu.continuous_deriv (by norm_num)).pow 2)).add
      (continuous_const.mul ((hsh.continuous_deriv (by norm_num)).pow 2))).intervalIntegrable _ _
  have hiU1 : IntervalIntegrable (fun z ↦ a * k ^ 2 *
      (deriv (û k) z * deriv (fun w ↦ partialFst Fu (k, w)) z)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((hsu.continuous_deriv (by norm_num)).mul
      (huk.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hiH1 : IntervalIntegrable (fun z ↦ c * k ^ 2 *
      (deriv (ĥ k) z * deriv (fun w ↦ partialFst Fh (k, w)) z)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((hsh.continuous_deriv (by norm_num)).mul
      (hhk.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hiFu : IntervalIntegrable
      (fun z ↦ boussinesqFu α A C (ĥ k z) (û k z) * partialFst Fu (k, z))
      volume 0 (2 * Real.pi) := by
    simp only [boussinesqFu_def, boussinesqFluxDeriv_def]
    exact (((((continuous_const.sub hsu.continuous).sub
      (hsh.continuous.mul (hsu.continuous.add (continuous_const.mul (hsu.continuous.pow 2))))).add
      (continuous_const.mul hsh.continuous)).mul huk.continuous)).intervalIntegrable _ _
  have hiFh : IntervalIntegrable
      (fun z ↦ boussinesqFh g α B C (ĥ k z) (û k z) * partialFst Fh (k, z))
      volume 0 (2 * Real.pi) := by
    simp only [boussinesqFh_def, boussinesqFlux_def]
    exact (((((continuous_const.sub (continuous_const.mul hsh.continuous)).sub
      ((continuous_const.mul (hsu.continuous.pow 2)).add
        (continuous_const.mul (hsu.continuous.pow 3)))).add
      (continuous_const.mul hsu.continuous)).mul hhk.continuous)).intervalIntegrable _ _
  have hiU2 : IntervalIntegrable (fun z ↦ -(a * k ^ 2 *
      (iteratedDeriv 2 (û k) z * partialFst Fu (k, z)))) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul ((hsu.continuous_iteratedDeriv 2 le_rfl).mul
      huk.continuous)).neg).intervalIntegrable _ _
  have hiH2 : IntervalIntegrable (fun z ↦ -(c * k ^ 2 *
      (iteratedDeriv 2 (ĥ k) z * partialFst Fh (k, z)))) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul ((hsh.continuous_iteratedDeriv 2 le_rfl).mul
      hhk.continuous)).neg).intervalIntegrable _ _
  have hvar0 : ∫ z in (0 : ℝ)..(2 * Real.pi),
      (a * k ^ 2 * (deriv (û k) z * deriv (fun w ↦ partialFst Fu (k, w)) z) +
        c * k ^ 2 * (deriv (ĥ k) z * deriv (fun w ↦ partialFst Fh (k, w)) z) +
        (boussinesqFu α A C (ĥ k z) (û k z) * partialFst Fu (k, z) +
          boussinesqFh g α B C (ĥ k z) (û k z) * partialFst Fh (k, z))) = 0 := by
    rw [intervalIntegral.integral_add (hiU1.add hiH1) (hiFu.add hiFh),
      intervalIntegral.integral_add hiU1 hiH1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hibpU, hibpH, mul_neg, mul_neg,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hiU2 hiH2,
      ← intervalIntegral.integral_add (hiU2.add hiH2) (hiFu.add hiFh)]
    trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ)
    · refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have h1z := hr1 z; have h2z := hr2 z
      rw [boussinesqRescaledRes1_def] at h1z; rw [boussinesqRescaledRes2_def] at h2z
      linear_combination -(partialFst Fu (k, z)) * h1z - (partialFst Fh (k, z)) * h2z
    · exact intervalIntegral.integral_zero
  rw [intervalIntegral.integral_congr fun z _ ↦ hpf z,
    intervalIntegral.integral_add hiA ((hiU1.add hiH1).add (hiFu.add hiFh)), hvar0, add_zero]

private lemma hasDerivAt_boussinesqPeriodicAction_aux {a c : ℝ} {ĥ û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hĥ : ContDiffOn ℝ 2 (Function.uncurry ĥ) (I ×ˢ Set.univ))
    (hû : ContDiffOn ℝ 2 (Function.uncurry û) (I ×ˢ Set.univ)) :
    HasDerivAt (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k'))
      ((1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
        (a * partialSnd (Function.uncurry û) (k, z) ^ 2 +
          2 * a * k * partialSnd (Function.uncurry û) (k, z) *
            partialFst (partialSnd (Function.uncurry û)) (k, z) +
          c * partialSnd (Function.uncurry ĥ) (k, z) ^ 2 +
          2 * c * k * partialSnd (Function.uncurry ĥ) (k, z) *
            partialFst (partialSnd (Function.uncurry ĥ)) (k, z))) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let Fu := Function.uncurry û; let Fh := Function.uncurry ĥ
  have huz : ContDiffOn ℝ 1 (partialSnd Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hû
      (by norm_num)
  have hhz : ContDiffOn ℝ 1 (partialSnd Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 1) (m := 2) 1 hΩ hĥ
      (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦ a * p.1 * partialSnd Fu p ^ 2 + c * p.1 * partialSnd Fh p ^ 2
  have hG : ContDiffOn ℝ 1 G Ω :=
    ((contDiffOn_const.mul contDiffOn_fst).mul (huz.pow 2)).add
      ((contDiffOn_const.mul contDiffOn_fst).mul (hhz.pow 2))
  have hGeq : (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k')) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) := funext fun _ ↦ by
    rw [boussinesqPeriodicAction_def]; rfl
  rw [hGeq]; refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
  have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
  have hdu := (contDiffOn_differentiableAt_fst huz hΩ le_rfl hkz).hasDerivAt
  have hdh := (contDiffOn_differentiableAt_fst hhz hΩ le_rfl hkz).hasDerivAt
  have hd : HasDerivAt (fun x ↦ G (x, z))
      (a * partialSnd Fu (k, z) ^ 2 + 2 * a * k * partialSnd Fu (k, z) *
          partialFst (partialSnd Fu) (k, z) +
        c * partialSnd Fh (k, z) ^ 2 + 2 * c * k * partialSnd Fh (k, z) *
          partialFst (partialSnd Fh) (k, z)) k := by
    refine ((((hasDerivAt_id k).const_mul a).fun_mul (hdu.fun_pow 2)).fun_add
      (((hasDerivAt_id k).const_mul c).fun_mul (hdh.fun_pow 2))).congr_deriv ?_
    simp only [partialFst_def, id_eq]; ring
  change _ = partialFst G (k, z); rw [partialFst_def G (k, z), hd.deriv]

/-- Boussinesq `H_k = k A_k` for `boussinesqAvgHamiltonian` (`L1872`). -/
theorem hasDerivAt_boussinesqAvgHamiltonian_eq_mul_action {a c g α A B C : ℝ}
    {ĥ û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hĥ : ContDiffOn ℝ 2 (Function.uncurry ĥ) (I ×ˢ Set.univ))
    (hû : ContDiffOn ℝ 2 (Function.uncurry û) (I ×ˢ Set.univ))
    (hhper : ∀ k' ∈ I, Function.Periodic (ĥ k') (2 * Real.pi))
    (huper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hr1 : ∀ z, boussinesqRescaledRes1 a α A C k (ĥ k) (û k) z = 0)
    (hr2 : ∀ z, boussinesqRescaledRes2 c g α B C k (ĥ k) (û k) z = 0) :
    HasDerivAt (fun k' ↦ boussinesqAvgHamiltonian a c g α A B C k' (ĥ k') (û k'))
      (k * deriv (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k')) k) k := by
  have hdA := (hasDerivAt_boussinesqPeriodicAction_aux (a := a) (c := c) hI hk hĥ hû
    ).differentiableAt.hasDerivAt
  have hdL := hasDerivAt_boussinesqAvgLagrangian_eq_periodicAction hI hk hĥ hû hhper huper hr1 hr2
  have heq : (fun k' ↦ boussinesqAvgHamiltonian a c g α A B C k' (ĥ k') (û k')) =ᶠ[𝓝 k]
      fun k' ↦ k' * boussinesqPeriodicAction a c k' (û k') (ĥ k') -
        boussinesqAvgLagrangian a c g α A B C k' (ĥ k') (û k') := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    have hsh : ContDiff ℝ 2 (ĥ k') := contDiff_slice_fst hk' hĥ
    have hsu : ContDiff ℝ 2 (û k') := contDiff_slice_fst hk' hû
    linarith [boussinesqAvgHamiltonian_add_boussinesqAvgLagrangian (a := a) (c := c) (g := g)
      (α := α) (A := A) (B := B) (C := C) (k := k') (hsh.of_le (by norm_num))
      (hsu.of_le (by norm_num))]
  refine ((((hasDerivAt_id k).fun_mul hdA).fun_sub hdL).congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [id_eq]; ring

/-- Boussinesq `H_{kk} = A_k + k A_{kk}` for `boussinesqAvgHamiltonian` (`L1872`). -/
theorem secondDeriv_boussinesqAvgHamiltonian_eq {a c g α A B C : ℝ}
    {ĥ û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hĥ : ContDiffOn ℝ 3 (Function.uncurry ĥ) (I ×ˢ Set.univ))
    (hû : ContDiffOn ℝ 3 (Function.uncurry û) (I ×ˢ Set.univ))
    (hhper : ∀ k' ∈ I, Function.Periodic (ĥ k') (2 * Real.pi))
    (huper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hr1 : ∀ k' ∈ I, ∀ z, boussinesqRescaledRes1 a α A C k' (ĥ k') (û k') z = 0)
    (hr2 : ∀ k' ∈ I, ∀ z, boussinesqRescaledRes2 c g α B C k' (ĥ k') (û k') z = 0) :
    HasDerivAt (deriv (fun k' ↦ boussinesqAvgHamiltonian a c g α A B C k' (ĥ k') (û k')))
      (deriv (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k')) k +
        k * deriv (deriv (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k'))) k) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let Fu := Function.uncurry û; let Fh := Function.uncurry ĥ
  have huz : ContDiffOn ℝ 2 (partialSnd Fu) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 2) (m := 3) 1 hΩ hû
      (by norm_num)
  have hhz : ContDiffOn ℝ 2 (partialSnd Fh) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialSnd_iterate (n := 2) (m := 3) 1 hΩ hĥ
      (by norm_num)
  have huzk : ContDiffOn ℝ 1 (partialFst (partialSnd Fu)) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ huz
      (by norm_num)
  have hhzk : ContDiffOn ℝ 1 (partialFst (partialSnd Fh)) Ω := by
    simpa [Function.iterate_one] using contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ hhz
      (by norm_num)
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ a * partialSnd Fu p ^ 2 +
    2 * a * p.1 * partialSnd Fu p * partialFst (partialSnd Fu) p +
    c * partialSnd Fh p ^ 2 + 2 * c * p.1 * partialSnd Fh p * partialFst (partialSnd Fh) p
  have hG₁ : ContDiffOn ℝ 1 G₁ Ω :=
    (((contDiffOn_const.mul ((huz.of_le (by norm_num)).pow 2)).add
      (((contDiffOn_const.mul contDiffOn_fst).mul (huz.of_le (by norm_num))).mul huzk)).add
      (contDiffOn_const.mul ((hhz.of_le (by norm_num)).pow 2))).add
      (((contDiffOn_const.mul contDiffOn_fst).mul (hhz.of_le (by norm_num))).mul hhzk)
  have hdA1 : DifferentiableAt ℝ
      (deriv (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k'))) k := by
    have heqA : deriv (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k')) =ᶠ[𝓝 k]
        fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G₁ (k', z) := by
      filter_upwards [hI.mem_nhds hk] with k' hk'
      exact (hasDerivAt_boussinesqPeriodicAction_aux (a := a) (c := c) hI hk'
        (hĥ.of_le (by norm_num)) (hû.of_le (by norm_num))).deriv
    exact (hasDerivAt_avg_intervalIntegral hI hk hG₁ rfl).differentiableAt.congr_of_eventuallyEq
      heqA
  have heqH : deriv (fun k' ↦ boussinesqAvgHamiltonian a c g α A B C k' (ĥ k') (û k')) =ᶠ[𝓝 k]
      fun k' ↦ k' * deriv (fun k'' ↦ boussinesqPeriodicAction a c k'' (û k'') (ĥ k'')) k' := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    exact (hasDerivAt_boussinesqAvgHamiltonian_eq_mul_action hI hk' (hĥ.of_le (by norm_num))
      (hû.of_le (by norm_num)) hhper huper (hr1 k' hk') (hr2 k' hk')).deriv
  simpa using ((hasDerivAt_id k).fun_mul hdA1.hasDerivAt).congr_of_eventuallyEq heqH

/-- Equivalence of codimension-two conditions `A_k = A_{kk} = 0 ↔ H_k = H_{kk} = 0` for `k ≠ 0`
in the `ac`-Boussinesq system (`L1872`). -/
theorem boussinesq_codim2_iff {a c g α A B C : ℝ} {ĥ û : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0)
    (hĥ : ContDiffOn ℝ 3 (Function.uncurry ĥ) (I ×ˢ Set.univ))
    (hû : ContDiffOn ℝ 3 (Function.uncurry û) (I ×ˢ Set.univ))
    (hhper : ∀ k' ∈ I, Function.Periodic (ĥ k') (2 * Real.pi))
    (huper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hr1 : ∀ k' ∈ I, ∀ z, boussinesqRescaledRes1 a α A C k' (ĥ k') (û k') z = 0)
    (hr2 : ∀ k' ∈ I, ∀ z, boussinesqRescaledRes2 c g α B C k' (ĥ k') (û k') z = 0) :
    (deriv (fun k' ↦ boussinesqAvgHamiltonian a c g α A B C k' (ĥ k') (û k')) k = 0 ∧
        deriv (deriv (fun k' ↦ boussinesqAvgHamiltonian a c g α A B C k' (ĥ k') (û k'))) k = 0) ↔
      (deriv (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k')) k = 0 ∧
        deriv (deriv (fun k' ↦ boussinesqPeriodicAction a c k' (û k') (ĥ k'))) k = 0) := by
  have h1 := (hasDerivAt_boussinesqAvgHamiltonian_eq_mul_action hI hk (hĥ.of_le (by norm_num))
    (hû.of_le (by norm_num)) hhper huper (hr1 k hk) (hr2 k hk)).deriv
  have h2 := (secondDeriv_boussinesqAvgHamiltonian_eq hI hk hĥ hû hhper huper hr1 hr2).deriv
  rw [h1, h2]
  constructor
  · rintro ⟨hHk, hHkk⟩
    have hAk := (mul_eq_zero.1 hHk).resolve_left hk0
    rw [hAk, zero_add] at hHkk
    exact ⟨hAk, (mul_eq_zero.1 hHkk).resolve_left hk0⟩
  · rintro ⟨hAk, hAkk⟩; exact ⟨by rw [hAk, mul_zero], by rw [hAk, hAkk, mul_zero, add_zero]⟩

end AcBoussinesq

end Papers.arxiv_2602_05680
