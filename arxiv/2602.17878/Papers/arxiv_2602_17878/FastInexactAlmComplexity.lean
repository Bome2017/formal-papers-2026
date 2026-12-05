module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.FastInexactAlm

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Total ACG Complexity of Inexact Fast Augmented Lagrangian Method (I-FALM)

Formalization of the outer iteration bound, constructive Algorithm 4 realization, strengthened
FLOrA-or-stop dichotomy, uniform perturbed-dual radius bound `ifalmRCalUpper`, Theorem 3
(`\label{thm:acc_alm_complexity_1}`, `\eqref{cmplx:total_aalm}`), and the objective-rescaling
remark (`\ref{thm:acc_alm_complexity_1}`, `cleaned_arxiv_2.19.26.tex:852`), proved under standard
Lean axioms.

## Main declarations

- `ifalmOuterBound`, `ifalmOuterBound_def`, `exists_ifalmPrefix_of_innerBound`.
- `isFloraPrefix_or_exists_isIfalmStop_of_ifalmPrefix`, `isFloraPrefix_of_ifalmPrefix_not_stop`.
- `ifalmRCalUpper`, `ifalmRCalUpper_def`, `ifalm_gamma_d_req_of_params`,
  `ifalmRCal_le_const_mul_max_one_tilde`, `ifalmRCal_le_upper`.
- `fastInexactAlm_total_complexity_of_prefix`, `fastInexactAlm_total_complexity`.
- `ifalmRescaleH`, `isClosedProperConvex_ifalmRescaleH`, `ifalm_rescaled_total_complexity`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`): Subsection 3.2
(`\label{alg:dsc_aalm}`, rescaling remark at line 852) and
Subsection 5.3.

## Formalization Notes

None (all results in this module match the compiled source; the Corollary 2 primal-gap erratum
is treated in `FastInexactAlmPrimal.lean`).
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Outer iteration bound and constructive Algorithm 4 prefix -/

section IfalmOuterAndSeq

/-- Outer iteration bound `1 + max ⌈√(D / (ρ * ε))⌉₊ ⌈log(max 1 (R_cal / (ρ * ε))) /
log(1 + √(ρ * γ_d) / 2)⌉₊` for Algorithm `\ref{alg:dsc_aalm}` (`\label{thm:acc_alm_complexity_1}`,
`\eqref{def:Nalpha}`, `\eqref{cmplx:outer_aalm}`). -/
def ifalmOuterBound (ρ γ_d D ε R_cal : ℝ) : ℕ :=
  1 + max (Nat.ceil (Real.sqrt (D / (ρ * ε))))
    (Nat.ceil (Real.log (max 1 (R_cal / (ρ * ε))) / Real.log (1 + Real.sqrt (ρ * γ_d) / 2)))

/-- Definitional formula for `ifalmOuterBound`. -/
theorem ifalmOuterBound_def (ρ γ_d D ε R_cal : ℝ) :
    ifalmOuterBound ρ γ_d D ε R_cal =
      1 + max (Nat.ceil (Real.sqrt (D / (ρ * ε))))
        (Nat.ceil (Real.log (max 1 (R_cal / (ρ * ε))) /
          Real.log (1 + Real.sqrt (ρ * γ_d) / 2))) := by rfl

private lemma ifalmStepSize_pos' {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L_f ρ γ_p ε_k D : ℝ} (hL_f : 0 ≤ L_f)
    (hρ : 0 ≤ ρ) (hγ_p : 0 < γ_p) (hε_k : 0 ≤ ε_k) (A : E →L[ℝ] F) :
    0 < ifalmStepSize L_f ρ A γ_p ε_k D := by
  rw [ifalmStepSize_def, Real.toNNReal_pos, inv_pos, ifalmSubMu_apply]; positivity

private def ifalmSeq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : E → ℝ) (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (x₀ : E)
    (L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ) : ℕ → E × F × F
  | 0 => (x₀, 0, 0)
  | k + 1 =>
      let prev := ifalmSeq f grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k
      let x_k := prev.1
      let lam_k := prev.2.1
      let nu_k := prev.2.2
      let tnu_k := floraTildeX γ_d ρ k nu_k lam_k
      let ε_k := ifalmTol ε₀ α σ ρ ε k
      let η_k := ifalmStepSize L_f ρ A γ_p ε_k D
      let L := L_f + ρ * ‖A‖ ^ 2
      let μ := ifalmSubMu γ_p ε_k D
      let j := ifalmInnerBound L_f ρ ‖A‖ D γ_p ε_k
      let tx_k := acgTildeX (ifalmSubSmooth f A b x₀ x_k tnu_k ρ γ_p ε_k D)
        (ifalmSubGrad grad_f A b x₀ x_k tnu_k ρ γ_p ε_k D) h L μ x_k (j - 1)
      let grad_Lpt := fun z : E ↦
        grad_f z + γ_p • (z - x₀) + A.adjoint tnu_k + ρ • A.adjoint (A z - b)
      let x_next := TauCeti.proxGradStep grad_Lpt h η_k tx_k
      let lam_next := tnu_k + ρ • (A x_next - b)
      let nu_next := ifalmNextNu γ_d ρ k nu_k tnu_k lam_next
      (x_next, lam_next, nu_next)

/-- Constructive realization of Algorithm `\ref{alg:dsc_aalm}`: starting from `x₀ ∈ dom h` and
`lam 0 = nu 0 = 0`, executing `ifalmInnerBound L_f ρ ‖A‖ D γ_p ε_k` ACG iterations at each outer
step `k` builds sequences `(x, tx, nu, lam, tnu)` forming a valid `IsIfalmPrefix` for every
horizon `K : ℕ`. -/
theorem exists_ifalmPrefix_of_innerBound {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {x₀ : E} {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} (hh : IsClosedProperConvex h)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 < ρ)
    (hL : 0 < L_f + ρ * ‖A‖ ^ 2) (hγ_d : 0 < γ_d) (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (h4σρε : 4 * σ * ρ * ε ≤ 1) (hα0 : 0 ≤ α)
    (hα_lt : α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2) (hD1 : 1 ≤ D)
    (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D) (hγ_p : γ_p = ε / (2 * D))
    (hx₀ : h x₀ ≠ ⊤) :
    ∃ (x tx : ℕ → E) (nu lam tnu : ℕ → F),
      x 0 = x₀ ∧ lam 0 = 0 ∧ nu 0 = 0 ∧
      (∀ k : ℕ,
        let ε_k := ifalmTol ε₀ α σ ρ ε k
        let L := L_f + ρ * ‖A‖ ^ 2
        let μ := ifalmSubMu γ_p ε_k D
        let j := ifalmInnerBound L_f ρ ‖A‖ D γ_p ε_k
        tx k = acgTildeX (ifalmSubSmooth f A b x₀ (x k) (tnu k) ρ γ_p ε_k D)
          (ifalmSubGrad grad_f A b x₀ (x k) (tnu k) ρ γ_p ε_k D) h L μ (x k) (j - 1) ∧
        IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k (tx k) (x (k + 1)) (nu k)
          (lam k) (tnu k) (nu (k + 1)) (lam (k + 1))) ∧
      ∀ K : ℕ, IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K := by
  let seq := ifalmSeq f grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε
  let x : ℕ → E := fun k ↦ (seq k).1
  let lam : ℕ → F := fun k ↦ (seq k).2.1
  let nu : ℕ → F := fun k ↦ (seq k).2.2
  let tnu : ℕ → F := fun k ↦ floraTildeX γ_d ρ k (nu k) (lam k)
  let tx : ℕ → E := fun k ↦
    let ε_k := ifalmTol ε₀ α σ ρ ε k
    acgTildeX (ifalmSubSmooth f A b x₀ (x k) (tnu k) ρ γ_p ε_k D)
      (ifalmSubGrad grad_f A b x₀ (x k) (tnu k) ρ γ_p ε_k D) h
      (L_f + ρ * ‖A‖ ^ 2) (ifalmSubMu γ_p ε_k D) (x k) (ifalmInnerBound L_f ρ ‖A‖ D γ_p ε_k - 1)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hγ_p_pos : 0 < γ_p := by rw [hγ_p]; positivity
  have hε₀_nn : 0 ≤ ε₀ := (hε.trans_le hεε₀).le
  have hx_dom : ∀ k : ℕ, h (x k) ≠ ⊤ := fun k ↦ by
    rcases k with _ | k
    · exact hx₀
    · dsimp only [x, seq, ifalmSeq]
      exact TauCeti.apply_proxGradStep_ne_top _ hh.isProper hh.lowerSemicontinuous
        hh.convex_epigraph
        (ifalmStepSize_pos' hf_lip.nonneg hρ.le hγ_p_pos
          (ifalmTol_pos hε₀_nn hα0 hσ0 hρ hε k).le A) _
  have hstep : ∀ k : ℕ,
      IsIfalmStep grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε k (tx k) (x (k + 1)) (nu k) (lam k)
        (tnu k) (nu (k + 1)) (lam (k + 1)) := by
    intro k
    rw [isIfalmStep_iff]
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    exact acgTildeX_norm_gradMapping_le_of_ifalmInnerBound hh hf_conv hf_lip hρ.le hL hγ_p_pos
      hD_pos (ifalmTol_pos hε₀_nn hα0 hσ0 hρ hε k) (hx_dom k) hD le_rfl
  exact ⟨x, tx, nu, lam, tnu, rfl, rfl, rfl, fun k ↦ ⟨rfl, hstep k⟩, fun K ↦
    isIfalmPrefix_iff.2 ⟨hρ, hγ_d, hε, hεε₀, hσ0, hσ1, h4σρε, hα0, hα_lt, hD1, hγ_p, rfl, rfl,
      rfl, fun k _ ↦ hstep k⟩⟩

end IfalmOuterAndSeq

/-! ### 2. Strengthened stopping dichotomy and uniform `R_cal` bound -/

section IfalmDichotomyAndRCal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma isFloraStep_of_ifalm_key' [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {k : ℕ} {x tx : ℕ → E} {nu lam tnu : ℕ → F}
    (hh : IsClosedProperConvex h) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hρ : 0 < ρ) (hγ_d : 0 ≤ γ_d)
    (hγ_p : 0 < γ_p) (hε_k : 0 ≤ ifalmTol ε₀ α σ ρ ε k) (hstep : IsIfalmStep grad_f h A b x₀
      L_f D ρ γ_p γ_d ε₀ α σ ε k (tx k) (x (k + 1)) (nu k) (lam k) (tnu k) (nu (k + 1))
      (lam (k + 1))) (hkey : -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (k + 1)) +
      (2 * ρ)⁻¹ * ‖lam (k + 1) - tnu k‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (k + 1))
      (tnu k) (lam (k + 1)) (ifalmHatLam γ_d ρ (lam (k + 1)))).toReal ≤
      σ / (2 * ρ) * ‖lam (k + 1) - tnu k‖ ^ 2 + ε₀ * α ^ k) :
    IsFloraStep (fun ν : F ↦ ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν : ℝ) : EReal))
      γ_d σ ρ k (nu k) (lam k) (tnu k) (lam (k + 1)) (ifalmHatLam γ_d ρ (lam (k + 1)))
      (lam (k + 1)) (nu (k + 1)) (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (k + 1)) (tnu k)
      (lam (k + 1))) ⊤ (ε₀ * α ^ k) := by
  obtain ⟨htnu, _, hx_eq, hlam_eq, hnu_eq⟩ := isIfalmStep_iff.1 hstep
  have hx_dom : h (x (k + 1)) ≠ ⊤ := hx_eq ▸ TauCeti.apply_proxGradStep_ne_top _ hh.isProper
    hh.lowerSemicontinuous hh.convex_epigraph
    (ifalmStepSize_pos' hf_lip.nonneg hρ.le hγ_p hε_k A) (tx k)
  rw [isFloraStep_iff]
  refine ⟨htnu, by simp, EReal.coe_ne_top _, isClosedProperStrongConvex_ifalmDualGamma f h A b x₀
    hγ_d hρ (x (k + 1)) (tnu k) (lam (k + 1)), fun ν ↦ ?_,
    ⟨by rw [ifalmDualGamma_apply]; exact EReal.coe_ne_top _, fun ν ↦ ?_⟩,
    ?_, le_rfl, by rw [hnu_eq, ifalmNextNu_eq_floraNextX]⟩
  · simpa only [EReal.coe_add] using
      ifalmDualGamma_le (γ_p := γ_p) (γ_d := γ_d) hh hf_lip.continuous hdom_bdd hρ hx_dom hlam_eq ν
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero, add_zero]
    exact ifalmHatLam_isMin_ifalmDualGamma f h A b x₀ hγ_d hρ (x (k + 1)) (tnu k) (lam (k + 1)) ν
  · simp only [floraHatU_top, smul_zero, norm_zero, sq, zero_mul, zero_add, EReal.toReal_coe]
    have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 2 * ρ)
    have h1 : 2 * ρ * (σ / (2 * ρ) * ‖lam (k + 1) - tnu k‖ ^ 2 + ε₀ * α ^ k) =
        σ * ‖lam (k + 1) - tnu k‖ ^ 2 + 2 * ρ * (ε₀ * α ^ k) := by field_simp [hρ.ne']
    linarith

/-- Strengthened FLOrA-or-stop dichotomy: for every `k < K` along an
`IsIfalmPrefix`, either the first `k + 1` steps embed into FLOrA or some `i ≤ k` satisfies the
algorithmic stopping condition `IsIfalmStop`. -/
theorem isFloraPrefix_or_exists_isIfalmStop_of_ifalmPrefix
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {x₀ : E} {x tx : ℕ → E} {nu lam tnu : ℕ → F} {K k : ℕ}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤})
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hpref : IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K)
    (hγ_d_req : let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      γ_d ≤ min (Real.sqrt σ / (2 * Real.sqrt 3 * ρ)) (Real.sqrt σ * ε /
        (4 * Real.sqrt 3 * floraRadius γ_d σ ρ ε₀ α ‖(0 : F) - tildeLamStar‖))) (hk : k < K) :
    IsFloraPrefix (fun ν : F ↦ ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν : ℝ) : EReal))
      γ_d σ ρ ε₀ α nu lam tnu lam (fun i ↦ ifalmHatLam γ_d ρ (lam i))
      (fun i ↦ ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1)) (tnu i) (lam (i + 1)))
      (fun _ ↦ (⊤ : ℝ≥0∞)) (k + 1) ∨
      ∃ i ≤ k, IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε i (tx i) (x (i + 1)) (tnu i) := by
  dsimp only at hγ_d_req
  obtain ⟨hρ, hγ_d, hε, hεε₀, hσ0, hσ1, h4σρε, hα0, hα_lt, hD1, hγ_p,
    _, hlam0, hnu0, hsteps⟩ := isIfalmPrefix_iff.1 hpref
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hγ_p_pos : 0 < γ_p := by rw [hγ_p]; positivity
  have hε₀_pos : 0 < ε₀ := lt_of_lt_of_le hε hεε₀
  set Φ : F → EReal := fun ν ↦ ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν : ℝ) : EReal)
  have hΦ_sc := isClosedProperStrongConvex_neg_perturbedDualObj hh hf_lip.continuous hdom_bdd A b x₀
    0 γ_p hγ_d.le
  set tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
  set R := floraRadius γ_d σ ρ ε₀ α ‖(0 : F) - tildeLamStar‖
  have hγ_d_sq_1 : 3 * γ_d ^ 2 * ρ / 2 ≤ σ / (8 * ρ) := by
    have hsq := pow_le_pow_left₀ hγ_d.le (hγ_d_req.trans (min_le_left _ _)) 2
    rw [div_pow, Real.sq_sqrt hσ0.le, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 3 * ρ / 2)).trans_eq' (by ring)
      |>.trans_eq (by field_simp [hρ.ne']; ring)
  have hγ_d_coeff : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) ≤ γ_d ^ 2 * ρ / 2 :=
    div_le_div_of_nonneg_left (by positivity) two_pos (by linarith [mul_pos hγ_d hρ])
  have hstep_of_key : ∀ i (hi : i < K),
      -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (i + 1)) +
          (2 * ρ)⁻¹ * ‖lam (i + 1) - tnu i‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ
          (x (i + 1)) (tnu i) (lam (i + 1)) (ifalmHatLam γ_d ρ (lam (i + 1)))).toReal ≤
        σ / (2 * ρ) * ‖lam (i + 1) - tnu i‖ ^ 2 + ε₀ * α ^ i →
      IsFloraStep Φ γ_d σ ρ i (nu i) (lam i) (tnu i) (lam (i + 1))
        (ifalmHatLam γ_d ρ (lam (i + 1))) (lam (i + 1)) (nu (i + 1))
        (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1)) (tnu i) (lam (i + 1)))
        ⊤ (ε₀ * α ^ i) := fun i hi hkey ↦ isFloraStep_of_ifalm_key' hh hf_lip hdom_bdd hρ hγ_d.le
    hγ_p_pos (ifalmTol_pos hε₀_pos.le hα0 hσ0 hρ hε i).le (hsteps i hi) hkey
  have hLd_bound : ∀ i (hi : i < K), -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (i + 1)) +
      (2 * ρ)⁻¹ * ‖lam (i + 1) - tnu i‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1))
      (tnu i) (lam (i + 1)) (ifalmHatLam γ_d ρ (lam (i + 1)))).toReal ≤
      ifalmTol ε₀ α σ ρ ε i + γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam (i + 1)‖ ^ 2 := by
    intro i hi
    have hmin := ifalmDualGamma_at_ifalmHatLam f h A b x₀ (γ_p := γ_p) (γ_d := γ_d) hγ_d.le hρ
      (x (i + 1)) (tnu i) (lam (i + 1))
    have hlag := ifalm_lag_error_bound hh hf_conv hf_lip hdom_bdd hD hD_pos hρ.le hγ_p_pos
      (ifalmTol_pos hε₀_pos.le hα0 hσ0 hρ hε i).le (hsteps i hi)
    linarith
  induction k with
  | zero =>
    left; rw [isFloraPrefix_iff]
    refine ⟨hΦ_sc, hσ0.le, hσ1.le, hρ, hε₀_pos.le, hα0, hα_lt, EReal.coe_ne_top _,
      by rw [hlam0, hnu0], fun i hi ↦ ?_⟩
    rcases Nat.lt_one_iff.1 hi with rfl
    have htnu_zero : tnu 0 = 0 := by
      rw [(isIfalmStep_iff.1 (hsteps 0 hk)).1, floraTildeX_zero hρ, hnu0]
    have hcoeff0 : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) ≤ σ / (2 * ρ) := by
      have h1 : γ_d ^ 2 * ρ / 2 ≤ σ / (8 * ρ) := by nlinarith
      have h2 : σ / (8 * ρ) ≤ σ / (2 * ρ) :=
        div_le_div_of_nonneg_left hσ0.le (by positivity) (by linarith)
      linarith [hγ_d_coeff, h1, h2]
    have hquad0 : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam 1‖ ^ 2 ≤
        σ / (2 * ρ) * ‖lam 1 - tnu 0‖ ^ 2 := by
      rw [htnu_zero, sub_zero]; exact mul_le_mul_of_nonneg_right hcoeff0 (sq_nonneg _)
    have hσρε2 : σ * ρ * ε ^ 2 ≤ ε₀ / 4 := by
      calc σ * ρ * ε ^ 2 = (4 * σ * ρ * ε) * (ε / 4) := by ring
        _ ≤ 1 * (ε₀ / 4) := mul_le_mul h4σρε (by linarith) (by positivity) (by norm_num)
        _ = ε₀ / 4 := one_mul _
    have htol0 : ifalmTol ε₀ α σ ρ ε 0 ≤ ε₀ * α ^ 0 := by
      rw [ifalmTol_apply, pow_zero, mul_one, mul_one]; linarith
    exact hstep_of_key 0 hk (by linarith [hLd_bound 0 hk])
  | succ k ih =>
    rcases ih (Nat.lt_of_succ_lt hk) with hflora_prev | ⟨i, hi, hstop⟩
    · have hC_nn := floraConstC_nonneg hγ_d.le hρ hα0
      have hR_pos : 0 < R := zero_lt_one.trans_le <| by
        rw [show R = _ from floraRadius_def _ _ _ _ _ _]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (le_add_of_nonneg_left (by positivity))
      have hstar_min : ∀ w : F, Φ tildeLamStar ≤ Φ w := fun w ↦ by
        simp only [Φ, EReal.coe_le_coe_iff, neg_le_neg_iff]
        exact perturbedDualOpt_spec hh hf_lip.continuous hdom_bdd A b x₀ 0 γ_p hγ_d w
      have htnu_bound : ‖tnu (k + 1) - tildeLamStar‖ ≤ R := by
        rw [(isIfalmStep_iff.1 (hsteps (k + 1) hk)).1]
        simpa only [hnu0] using flora_norm_tildeX_sub_le_floraRadius_of_prefix hflora_prev hσ1
          (fun _ _ ↦ rfl) hstar_min le_rfl
      have htl_bound : ‖tildeLamStar‖ ≤ R := by
        calc ‖tildeLamStar‖ = ‖(0 : F) - tildeLamStar‖ := by rw [zero_sub, norm_neg]
          _ ≤ max (1 : ℝ) ‖(0 : F) - tildeLamStar‖ := le_max_right _ _
          _ ≤ max (1 : ℝ) ‖(0 : F) - tildeLamStar‖ *
              (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) :=
              le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          _ ≤ R := by
              rw [show R = _ from floraRadius_def _ _ _ _ _ _]
              exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
      have htri : ‖lam (k + 2)‖ ≤ ‖lam (k + 2) - tnu (k + 1)‖ + R + R := by
        calc ‖lam (k + 2)‖
            = ‖(lam (k + 2) - tnu (k + 1)) + (tnu (k + 1) - tildeLamStar) + tildeLamStar‖ := by
                congr 1; abel
          _ ≤ ‖lam (k + 2) - tnu (k + 1)‖ + ‖tnu (k + 1) - tildeLamStar‖ + ‖tildeLamStar‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ ‖lam (k + 2) - tnu (k + 1)‖ + R + R := by linarith
      have hsq_lam : ‖lam (k + 2)‖ ^ 2 ≤ 3 * (‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + 2 * R ^ 2) := by
        set a := ‖lam (k + 2) - tnu (k + 1)‖
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (a - R)]
      have hγ_d_sq_2 : 3 * γ_d ^ 2 * ρ * R ^ 2 ≤ σ * ρ * ε ^ 2 / 16 := by
        have hsq := pow_le_pow_left₀ hγ_d.le (hγ_d_req.trans (min_le_right _ _)) 2
        rw [div_pow, mul_pow, Real.sq_sqrt hσ0.le, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num)] at hsq
        exact (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 3 * ρ * R ^ 2)).trans_eq'
          (by ring) |>.trans_eq (by field_simp [hR_pos.ne']; ring)
      have hquad_next : γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam (k + 2)‖ ^ 2 ≤
          σ / (8 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + σ * ρ * ε ^ 2 / 16 := by
        calc γ_d ^ 2 * ρ / (2 * (1 + γ_d * ρ)) * ‖lam (k + 2)‖ ^ 2
            ≤ (γ_d ^ 2 * ρ / 2) * (3 * (‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + 2 * R ^ 2)) :=
              mul_le_mul hγ_d_coeff hsq_lam (sq_nonneg _) (by positivity)
          _ = (3 * γ_d ^ 2 * ρ / 2) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + 3 * γ_d ^ 2 * ρ * R ^ 2 :=
              by ring
          _ ≤ σ / (8 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + σ * ρ * ε ^ 2 / 16 :=
              add_le_add (mul_le_mul_of_nonneg_right hγ_d_sq_1 (sq_nonneg _)) hγ_d_sq_2
      have hind_bound : -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (k + 2)) +
          (2 * ρ)⁻¹ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ
          (x (k + 2)) (tnu (k + 1)) (lam (k + 2)) (ifalmHatLam γ_d ρ (lam (k + 2)))).toReal ≤
          7 * ε₀ * α ^ (k + 1) / 8 + 3 * σ * ρ * ε ^ 2 / 16 +
          σ / (8 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 := by
        have hld := hLd_bound (k + 1) hk; rw [ifalmTol_apply] at hld; linarith
      have hextend : ∀ hkey : -perturbedDualObj f h A b x₀ 0 γ_p γ_d (lam (k + 2)) +
          (2 * ρ)⁻¹ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 - (ifalmDualGamma f h A b x₀ γ_p γ_d ρ
          (x (k + 2)) (tnu (k + 1)) (lam (k + 2)) (ifalmHatLam γ_d ρ (lam (k + 2)))).toReal ≤
          σ / (2 * ρ) * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 + ε₀ * α ^ (k + 1),
          IsFloraPrefix Φ γ_d σ ρ ε₀ α nu lam tnu lam (fun i ↦ ifalmHatLam γ_d ρ (lam i))
            (fun i ↦ ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1)) (tnu i) (lam (i + 1)))
            (fun _ ↦ (⊤ : ℝ≥0∞)) (k + 2) := fun hkey ↦
        isFloraPrefix_iff.2 ⟨hΦ_sc, hσ0.le, hσ1.le, hρ, hε₀_pos.le, hα0, hα_lt, EReal.coe_ne_top _,
          by rw [hlam0, hnu0], fun j hj ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
            · exact hflora_prev.step hj'
            · exact hstep_of_key (k + 1) hk hkey⟩
      by_cases hfeas : ε ≤ ‖A (x (k + 2)) - b‖
      · left; refine hextend ?_
        have hnorm_lam : ‖lam (k + 2) - tnu (k + 1)‖ = ρ * ‖A (x (k + 2)) - b‖ := by
          rw [(isIfalmStep_iff.1 (hsteps (k + 1) hk)).2.2.2.1, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hρ.le]
        have hsq_feas : σ * ρ * ε ^ 2 ≤ σ / ρ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 := by
          calc σ * ρ * ε ^ 2 ≤ σ * ρ * ‖A (x (k + 2)) - b‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hfeas 2) (by positivity)
            _ = σ / ρ * (ρ * ‖A (x (k + 2)) - b‖) ^ 2 := by field_simp [hρ.ne']
            _ = σ / ρ * ‖lam (k + 2) - tnu (k + 1)‖ ^ 2 := by rw [hnorm_lam]
        have hcoeff : 3 / 16 * (σ / ρ) + σ / (8 * ρ) ≤ σ / (2 * ρ) := by
          have hnn : 0 ≤ σ / ρ := by positivity
          linarith [show σ / (8 * ρ) = 2 / 16 * (σ / ρ) by ring,
            show σ / (2 * ρ) = 8 / 16 * (σ / ρ) by ring]
        linarith [show 0 ≤ ε₀ * α ^ (k + 1) by positivity,
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖lam (k + 2) - tnu (k + 1)‖)]
      · by_cases hgrad : ε / 4 ≤ ‖TauCeti.gradMapping (fun z : E ↦ grad_f z + γ_p • (z - x₀) +
            A.adjoint (tnu (k + 1)) + ρ • A.adjoint (A z - b)) h
            (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε (k + 1)) D) (tx (k + 1))‖
        · left; refine hextend ?_
          have htol_lb : D * ε / 2 ≤ ifalmTol ε₀ α σ ρ ε (k + 1) := by
            have hm := mul_le_mul_of_nonneg_right
              (hgrad.trans (isIfalmStep_iff.1 (hsteps (k + 1) hk)).2.1) (by positivity : 0 ≤ 2 * D)
            calc D * ε / 2 = (ε / 4) * (2 * D) := by ring
              _ ≤ ifalmTol ε₀ α σ ρ ε (k + 1) / (2 * D) * (2 * D) := hm
              _ = ifalmTol ε₀ α σ ρ ε (k + 1) := div_mul_cancel₀ _ (by positivity)
          have hσρε2 : σ * ρ * ε ^ 2 ≤ D * ε / 4 := by
            calc σ * ρ * ε ^ 2 = (4 * σ * ρ * ε) * (ε / 4) := by ring
              _ ≤ 1 * (D * ε / 4) := mul_le_mul h4σρε
                  (div_le_div_of_nonneg_right (le_mul_of_one_le_left hε.le hD1) (by norm_num))
                  (by positivity) (by norm_num)
              _ = D * ε / 4 := one_mul _
          rw [ifalmTol_apply] at htol_lb
          have hα_big : 3 * σ * ρ * ε ^ 2 / 16 ≤ 7 * ε₀ * α ^ (k + 1) / 80 := by linarith
          have hcoeff : σ / (8 * ρ) ≤ σ / (2 * ρ) :=
            div_le_div_of_nonneg_left hσ0.le (by positivity) (by linarith)
          linarith [show 0 ≤ ε₀ * α ^ (k + 1) by positivity,
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖lam (k + 2) - tnu (k + 1)‖)]
        · push Not at hfeas hgrad; right
          exact ⟨k + 1, le_rfl, isIfalmStop_iff.2 ⟨hgrad.le, hfeas.le⟩⟩
    · exact Or.inr ⟨i, Nat.le_succ_of_le hi, hstop⟩

/-- Any non-stopping prefix of Algorithm 4 (`∀ i < K, ¬ IsIfalmStop ... i`) embeds as a `K`-step
FLOrA prefix (`1 ≤ K`). -/
theorem isFloraPrefix_of_ifalmPrefix_not_stop
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f D ρ γ_p γ_d ε₀ α σ ε : ℝ} {x₀ : E} {x tx : ℕ → E} {nu lam tnu : ℕ → F} {K : ℕ}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤})
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hpref : IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K)
    (hγ_d_req : let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      γ_d ≤ min (Real.sqrt σ / (2 * Real.sqrt 3 * ρ)) (Real.sqrt σ * ε /
        (4 * Real.sqrt 3 * floraRadius γ_d σ ρ ε₀ α ‖(0 : F) - tildeLamStar‖)))
    (hK1 : 1 ≤ K)
    (hno_stop : ∀ i < K,
      ¬ IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε i (tx i) (x (i + 1)) (tnu i)) :
    IsFloraPrefix (fun ν : F ↦ ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d ν : ℝ) : EReal))
      γ_d σ ρ ε₀ α nu lam tnu lam (fun i ↦ ifalmHatLam γ_d ρ (lam i))
      (fun i ↦ ifalmDualGamma f h A b x₀ γ_p γ_d ρ (x (i + 1)) (tnu i) (lam (i + 1)))
      (fun _ ↦ (⊤ : ℝ≥0∞)) K := by
  have hk_lt : K - 1 < K := Nat.sub_lt hK1 zero_lt_one
  have hk_eq : K - 1 + 1 = K := Nat.sub_add_cancel hK1
  have hdisj := isFloraPrefix_or_exists_isIfalmStop_of_ifalmPrefix hh hf_conv hf_lip hdom_bdd hD
    hpref hγ_d_req hk_lt
  rw [hk_eq] at hdisj
  refine hdisj.resolve_right ?_
  rintro ⟨i, hi, hstop⟩
  exact hno_stop i (lt_of_le_of_lt hi hk_lt) hstop

/-- Uniform explicit upper bound `20575296 * (hatR + D)` on the FLOrA dual radius `R_cal` in
Theorem 3 (`\label{thm:acc_alm_complexity_1}`, `\eqref{def:R-R}`). -/
def ifalmRCalUpper (hatR D : ℝ) : ℝ := 20575296 * (hatR + D)

/-- Definitional formula for `ifalmRCalUpper`. -/
theorem ifalmRCalUpper_def (hatR D : ℝ) :
    ifalmRCalUpper hatR D = 20575296 * (hatR + D) := by rfl

private lemma one_fourth_rpow_three_halves : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

/-- Verifies the Proposition `\ref{prop:OR}` threshold `hγ_d_req` under Theorem 3 parameter
choices (`σ = 1 / 4`, `4 * σ * ρ * ε ≤ 1`, `γ_d = σ ^ (3 / 2) * ε / (√3 * R_cal)`). -/
theorem ifalm_gamma_d_req_of_params
    {f : E → ℝ} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {ρ γ_p γ_d ε₀ α ε : ℝ} (hρ : 0 < ρ) (hγ_d : 0 ≤ γ_d) (hε : 0 < ε)
    (hα : 0 ≤ α) (h4σρε : 4 * (1 / 4 : ℝ) * ρ * ε ≤ 1)
    (hγ_d_eq :
      let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - 1 / 4) + 1)
      γ_d = (1 / 4 : ℝ) ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal)) :
    let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
    γ_d ≤ min (Real.sqrt (1 / 4 : ℝ) / (2 * Real.sqrt 3 * ρ))
      (Real.sqrt (1 / 4 : ℝ) * ε /
        (4 * Real.sqrt 3 * floraRadius γ_d (1 / 4) ρ ε₀ α ‖(0 : F) - tildeLamStar‖)) := by
  dsimp only at hγ_d_eq ⊢
  set tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
  set R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
    (2 / Real.sqrt (1 - 1 / 4) + 1)
  have hC_nn : 0 ≤ floraConstC γ_d ρ α := floraConstC_nonneg hγ_d hρ hα
  have hR_ge1 : 1 ≤ R_cal := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    (le_add_of_nonneg_left (by positivity))
  have hrad_eq : floraRadius γ_d (1 / 4) ρ ε₀ α ‖(0 : F) - tildeLamStar‖ = R_cal := by
    rw [floraRadius_def, zero_sub, norm_neg]
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρε : ρ * ε ≤ 1 := by linarith
  have hε_le_inv : ε ≤ ρ⁻¹ := by
    calc ε = (ρ * ε) * ρ⁻¹ := by field_simp [hρ.ne']
      _ ≤ 1 * ρ⁻¹ := mul_le_mul_of_nonneg_right hρε (inv_nonneg.2 hρ.le)
      _ = ρ⁻¹ := one_mul _
  rw [hrad_eq, hsqrt4]
  refine le_min ?_ ?_
  · calc γ_d = (1 / 8 : ℝ) * ε / (Real.sqrt 3 * R_cal) := by
          rw [hγ_d_eq, one_fourth_rpow_three_halves]
      _ ≤ (1 / 8 : ℝ) * ρ⁻¹ / (Real.sqrt 3 * 1) := by gcongr
      _ = (1 / 2 : ℝ) / (4 * Real.sqrt 3 * ρ) := by field_simp [hρ.ne']; ring
      _ ≤ (1 / 2 : ℝ) / (2 * Real.sqrt 3 * ρ) := by gcongr; norm_num
  · rw [hγ_d_eq, one_fourth_rpow_three_halves]
    exact le_of_eq (by ring)

/-- Bound `R_cal ≤ 2268 * max 1 ‖tildeLamStar‖` under `ε₀ = ρ⁻¹`, `σ = 1 / 4`, and
`α ≤ (9 / 10) * (1 + √(ρ * γ_d))⁻¹ ^ 2`. -/
theorem ifalmRCal_le_const_mul_max_one_tilde
    {f : E → ℝ} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {ρ γ_p γ_d α : ℝ} (hρ : 0 < ρ) (hγ_d : 0 ≤ γ_d) (hα : 0 ≤ α)
    (hα_le : α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2) :
    max 1 ‖perturbedDualOpt f h A b x₀ 0 γ_p γ_d‖ *
        (1 + Real.sqrt (2 * ρ⁻¹ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1) ≤
      2268 * max 1 ‖perturbedDualOpt f h A b x₀ 0 γ_p γ_d‖ := by
  have hsqrt910 : Real.sqrt (9 / 10 : ℝ) < 19 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1s_gt : (1 / 20 : ℝ) < 1 - Real.sqrt (9 / 10) := by linarith
  have hpow_gt : (1 / 160000 : ℝ) < (1 - Real.sqrt (9 / 10)) ^ 4 := by
    calc (1 / 160000 : ℝ) = (1 / 20 : ℝ) ^ 4 := by norm_num
      _ < (1 - Real.sqrt (9 / 10)) ^ 4 := pow_lt_pow_left₀ h1s_gt (by norm_num) (by norm_num)
  have hC_le : floraConstC γ_d ρ α ≤ 160000 * ρ := by
    have hc := floraConstC_le_of_le_nine_tenths hγ_d hρ hα hα_le
    have hinv := div_le_div_of_nonneg_left hρ.le (by norm_num : (0 : ℝ) < 1 / 160000) hpow_gt.le
    exact hc.trans (hinv.trans_eq (by ring))
  have h2εC : 2 * ρ⁻¹ * floraConstC γ_d ρ α ≤ 566 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hC_le (by positivity : 0 ≤ 2 * ρ⁻¹)
    have h2 : 2 * ρ⁻¹ * (160000 * ρ) = 320000 := by field_simp [hρ.ne']; ring
    linarith
  have hfac1 : 1 + Real.sqrt (2 * ρ⁻¹ * floraConstC γ_d ρ α) ≤ 567 := by
    have hs := (Real.sqrt_le_sqrt h2εC).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  have hsqrt34 : (3 / 4 : ℝ) ≤ Real.sqrt (1 - 1 / 4 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hfac2 : 2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1 ≤ 4 := by
    have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hsqrt34
    linarith
  set M := max 1 ‖perturbedDualOpt f h A b x₀ 0 γ_p γ_d‖
  have hM_pos : 0 ≤ M := by positivity
  calc M * (1 + Real.sqrt (2 * ρ⁻¹ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
      ≤ M * 567 * 4 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hM_pos) hfac2 (by positivity)
          (by positivity)
    _ = 2268 * M := by ring

/-- Uniform bound `R_cal ≤ ifalmRCalUpper (max 1 ‖lamStar‖) D` independent of `ε`, `α`, and
`tildeLamStar` via double-perturbation distance (`max_one_perturbedDualOpt_dist_le`). -/
theorem ifalmRCal_le_upper [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → ℝ} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E} {lamStar : F}
    {ρ γ_p γ_d α ε D : ℝ} (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hlamStar :
      ∀ lam : F, linearCompositeDualObj f h A b lam ≤ linearCompositeDualObj f h A b lamStar)
    (hρ : 0 < ρ) (hγ_d : 0 < γ_d) (hα : 0 ≤ α)
    (hα_le : α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
    (hε : 0 < ε) (hD_pos : 0 < D) (hx₀ : h x₀ ≠ ⊤)
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hγ_p : γ_p = ε / (2 * D))
    (hγ_d_eq :
      let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ρ⁻¹ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
      γ_d = (1 / 4 : ℝ) ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal)) :
    let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
    let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ρ⁻¹ * floraConstC γ_d ρ α)) *
      (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
    R_cal ≤ ifalmRCalUpper (max 1 ‖lamStar‖) D := by
  dsimp only at hγ_d_eq ⊢
  set tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
  set R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ρ⁻¹ * floraConstC γ_d ρ α)) *
    (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
  have hR_le : R_cal ≤ 2268 * max 1 ‖tildeLamStar‖ :=
    ifalmRCal_le_const_mul_max_one_tilde hρ hγ_d.le hα hα_le
  have hR_pos : 0 < R_cal := zero_lt_one.trans_le <| one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    (le_add_of_nonneg_left (by positivity))
  have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hden_le : Real.sqrt 3 * R_cal ≤ 4536 * max 1 ‖tildeLamStar‖ := by
    calc Real.sqrt 3 * R_cal ≤ 2 * (2268 * max 1 ‖tildeLamStar‖) :=
          mul_le_mul hsqrt3 hR_le hR_pos.le (by norm_num)
      _ = 4536 * max 1 ‖tildeLamStar‖ := by ring
  have hC0 : (1 / 36288 : ℝ) * ε ≤ max 1 ‖tildeLamStar - 0‖ * γ_d := by
    rw [sub_zero, hγ_d_eq, one_fourth_rpow_three_halves]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 / 8 : ℝ) * ε)
      (by positivity : 0 < Real.sqrt 3 * R_cal) hden_le
    have hM_pos : (0 : ℝ) < max 1 ‖tildeLamStar‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hleft : (1 / 8 : ℝ) * ε / (4536 * max 1 ‖tildeLamStar‖) * max 1 ‖tildeLamStar‖ =
        (1 / 36288 : ℝ) * ε := by field_simp [hM_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right hdiv hM_pos.le
    rw [hleft] at hmul
    exact hmul.trans_eq (by ring)
  have hdist := max_one_perturbedDualOpt_dist_le hh hf_cont hdom_bdd hlamStar hε hD_pos
    (by norm_num : (0 : ℝ) < 1 / 36288) hx₀ hD hγ_p hγ_d hC0
  rw [sub_zero, zero_sub, norm_neg] at hdist
  have hsimp : D / (4 * (1 / 36288 : ℝ)) = 9072 * D := by ring
  rw [hsimp] at hdist
  have hmax_pos : 0 ≤ max 1 ‖lamStar‖ := by positivity
  rw [ifalmRCalUpper_def]
  calc R_cal ≤ 2268 * max 1 ‖tildeLamStar‖ := hR_le
    _ ≤ 2268 * (max 1 ‖lamStar‖ + 9072 * D) := mul_le_mul_of_nonneg_left hdist (by norm_num)
    _ ≤ 20575296 * (max 1 ‖lamStar‖ + D) := by nlinarith

end IfalmDichotomyAndRCal

/-! ### 3. Main Theorem 3 (`\label{thm:acc_alm_complexity_1}`, `\eqref{cmplx:total_aalm}`) -/

section Theorem3

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma ifalm_alpha_pow_le_tol_bound {ε₀ α ρ ε D : ℝ} {k : ℕ}
    (hε₀ : 0 < ε₀) (hρ : 0 < ρ) (hε : 0 < ε) (hD_pos : 0 < D) (hα0 : 0 ≤ α)
    (hα_lt1 : α < 1) (hk1 : 1 ≤ k) (hk_ge : Real.sqrt (D / (ρ * ε)) ≤ (k : ℝ))
    (hα_exp : α ≤ (15 * D * ε / (28 * ε₀)) ^ Real.sqrt (ρ * ε / D)) :
    α ^ k ≤ 15 * D * ε / (28 * ε₀) := by
  set c : ℝ := 15 * D * ε / (28 * ε₀)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  by_cases hc1 : 1 ≤ c
  · exact (pow_le_one₀ hα0 hα_lt1.le).trans hc1
  · push Not at hc1
    by_cases hαz : α = 0
    · rw [hαz, zero_pow (by omega : k ≠ 0)]; exact hc_pos.le
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      set r : ℝ := Real.sqrt (ρ * ε / D)
      have hr_pos : 0 < r := by dsimp only [r]; positivity
      have hr_inv : r⁻¹ = Real.sqrt (D / (ρ * ε)) := by
        dsimp only [r]; rw [← Real.sqrt_inv, inv_div]
      have hrk : 1 ≤ r * (k : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (hr_inv ▸ hk_ge) hr_pos.le
        rwa [mul_inv_cancel₀ hr_pos.ne'] at h
      calc α ^ k = α ^ ((k : ℝ)) := (Real.rpow_natCast α k).symm
        _ ≤ (c ^ r) ^ ((k : ℝ)) := Real.rpow_le_rpow hα0 hα_exp (Nat.cast_nonneg k)
        _ = c ^ (r * (k : ℝ)) := by rw [← Real.rpow_mul hc_pos.le]
        _ ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hc_pos hc1.le hrk
        _ = c := Real.rpow_one c

private lemma ifalm_total_sum_le {L_f A_norm D ε γ_d α hatR R_cal : ℝ} {k : ℕ}
    (hLf_pos : 0 < L_f) (hA_pos : 0 < A_norm) (hD1 : 1 ≤ D) (hε : 0 < ε)
    (hε_le : ε ≤ A_norm ^ 2 / L_f) (hhatR_ge1 : 1 ≤ hatR) (hγ_d_pos : 0 < γ_d) (hα0 : 0 ≤ α)
    (hα_910 : let ρ := L_f / A_norm ^ 2; α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
    (hγ_d_eq : γ_d = (1 / 4 : ℝ) ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal))
    (hR_ge1 : 1 ≤ R_cal) (hR_upper : R_cal ≤ ifalmRCalUpper hatR D)
    (hk_lt : k < ifalmOuterBound (L_f / A_norm ^ 2) γ_d D ε R_cal) :
    let ρ := L_f / A_norm ^ 2
    let ε₀ := ρ⁻¹
    let σ : ℝ := 1 / 4
    let γ_p := ε / (2 * D)
    let L_out := Real.log (max 1 (4536 ^ 2 * (hatR + D) * A_norm ^ 2 / (L_f * ε)))
    let L_in := Real.log (max 1 (1600 * D ^ 2 *
      (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2))))
    ((∑ i ∈ Finset.range (k + 1),
        ifalmInnerBound L_f ρ A_norm D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
      440000 * (1 + Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε +
        Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε) +
        Real.sqrt (D * L_f) / Real.sqrt ε) * (1 + L_out) * (1 + L_in) := by
  dsimp only at hα_910 hγ_d_eq ⊢
  set ρ : ℝ := L_f / A_norm ^ 2
  set ε₀ : ℝ := ρ⁻¹
  set σ : ℝ := 1 / 4
  set γ_p : ℝ := ε / (2 * D)
  set L_out : ℝ := Real.log (max 1 (4536 ^ 2 * (hatR + D) * A_norm ^ 2 / (L_f * ε)))
  set L_in : ℝ := Real.log (max 1 (1600 * D ^ 2 *
    (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2))))
  have hA2_pos : 0 < A_norm ^ 2 := sq_pos_of_pos hA_pos
  have hρ_pos : 0 < ρ := div_pos hLf_pos hA2_pos
  have hε₀_pos : 0 < ε₀ := inv_pos.2 hρ_pos
  have hε₀_eq : ε₀ = A_norm ^ 2 / L_f := by dsimp only [ε₀, ρ]; rw [inv_div]
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hL_eq : L_f + ρ * A_norm ^ 2 = 2 * L_f := by
    dsimp only [ρ]; field_simp [hA_pos.ne']; ring
  have hL_pos : 0 < L_f + ρ * A_norm ^ 2 := by rw [hL_eq]; positivity
  have hρε : ρ * ε ≤ 1 := by
    dsimp only [ρ]; rw [div_mul_eq_mul_div, div_le_one hA2_pos, mul_comm L_f ε]
    exact (le_div_iff₀ hLf_pos).1 hε_le
  have hα_le1 : α ≤ 1 := by
    have hs : 1 ≤ 1 + Real.sqrt (ρ * γ_d) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hinv : (1 + Real.sqrt (ρ * γ_d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have hsq : (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hinv
    linarith [hα_910]
  have hL_out_nn : 0 ≤ L_out := Real.log_nonneg (le_max_left _ _)
  have hL_in_nn : 0 ≤ L_in := Real.log_nonneg (le_max_left _ _)
  have hsqrt_ρA : Real.sqrt ρ * A_norm = Real.sqrt L_f := by
    dsimp only [ρ]
    rw [Real.sqrt_div hLf_pos.le, Real.sqrt_sq hA_pos.le, div_mul_cancel₀ _ hA_pos.ne']
  set T1 : ℝ := Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε
  set T2 : ℝ := Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε)
  set T3 : ℝ := Real.sqrt (D * L_f) / Real.sqrt ε
  have hT1_nn : 0 ≤ T1 := by positivity
  have hT2_nn : 0 ≤ T2 := by positivity
  have hT3_nn : 0 ≤ T3 := by positivity
  have hT23 : T2 * T3 = T1 := by
    dsimp only [T1, T2, T3]
    have hnum : Real.sqrt (D + hatR) * Real.sqrt (D * L_f) =
        Real.sqrt (D ^ 2 + D * hatR) * Real.sqrt L_f := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hden : Real.sqrt (L_f * ε) * Real.sqrt ε = Real.sqrt L_f * ε := by
      rw [Real.sqrt_mul hLf_pos.le, mul_assoc, Real.mul_self_sqrt hε.le]
    calc Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε) *
            (Real.sqrt (D * L_f) / Real.sqrt ε)
        = (Real.sqrt (D + hatR) * Real.sqrt (D * L_f)) * A_norm /
            (Real.sqrt (L_f * ε) * Real.sqrt ε) := by ring
      _ = (Real.sqrt (D ^ 2 + D * hatR) * Real.sqrt L_f) * A_norm /
            (Real.sqrt L_f * ε) := by rw [hnum, hden]
      _ = Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε := by
          field_simp [(Real.sqrt_pos.2 hLf_pos).ne']
  have hM_max_le :
      max 1 (64 * Real.sqrt 2 * (2 * (L_f + ρ * A_norm ^ 2) + ε / (2 * D) +
          (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)) * D ^ 2 / (σ * ρ * ε ^ 2)) ≤
        1600 * D ^ 2 * (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)) := by
    have hge1 : 1 ≤ A_norm ^ 4 / (L_f ^ 2 * ε ^ 2) := by
      have h1 : 1 ≤ A_norm ^ 2 / (L_f * ε) := (one_le_div (mul_pos hLf_pos hε)).2
        (by linarith [(le_div_iff₀ hLf_pos).1 hε_le])
      have hsq : (1 : ℝ) ^ 2 ≤ (A_norm ^ 2 / (L_f * ε)) ^ 2 :=
        pow_le_pow_left₀ zero_le_one h1 2
      simpa only [one_pow, div_pow, mul_pow, ← pow_mul] using hsq
    have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    have h1_le : 1 ≤ 1600 * D ^ 2 * (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)) := by
      have hnn : 0 ≤ A_norm ^ 2 / ε ^ 2 := by positivity
      calc (1 : ℝ) ≤ 1600 * 1 * (0 + 1) := by norm_num
        _ ≤ 1600 * D ^ 2 * (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)) := by gcongr
    refine max_le h1_le ?_
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h2L : 2 * (L_f + ρ * A_norm ^ 2) = 4 * L_f := by rw [hL_eq]; ring
    have hε2D : ε / (2 * D) ≤ ε₀ / 2 := by
      calc ε / (2 * D) ≤ ε₀ / (2 * 1) :=
            div_le_div₀ (by positivity) (hε₀_eq ▸ hε_le) (by norm_num) (by linarith)
        _ = ε₀ / 2 := by ring
    have hrem : (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2) ≤ ε₀ / 2 := by
      have hσρε2 : σ * ρ * ε ^ 2 ≤ ε₀ / 4 := by
        calc σ * ρ * ε ^ 2 = (1 / 4) * (ρ * ε) * ε := by dsimp only [σ]; ring
          _ ≤ (1 / 4) * 1 * ε₀ := mul_le_mul (mul_le_mul_of_nonneg_left hρε (by norm_num))
              (hε₀_eq ▸ hε_le) hε.le (by positivity)
          _ = ε₀ / 4 := by ring
      calc (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)
          ≤ (7 * ε₀ + ε₀ / 4) / (32 * 1) :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
        _ ≤ ε₀ / 2 := by linarith
    have hden_eq : σ * ρ * ε ^ 2 = L_f * ε ^ 2 / (4 * A_norm ^ 2) := by
      dsimp only [σ, ρ]; ring
    have hfac : 64 * Real.sqrt 2 * (2 * (L_f + ρ * A_norm ^ 2) + ε / (2 * D) +
          (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)) ≤ 96 * (4 * L_f + ε₀) := by
      have hpos_br : 0 ≤ 2 * (L_f + ρ * A_norm ^ 2) + ε / (2 * D) +
          (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2) := by positivity
      calc 64 * Real.sqrt 2 * _
          ≤ 64 * (3 / 2) * (4 * L_f + ε₀) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2 (by norm_num)) ?_ hpos_br
              (by norm_num)
            linarith
        _ = 96 * (4 * L_f + ε₀) := by ring
    calc 64 * Real.sqrt 2 * (2 * (L_f + ρ * A_norm ^ 2) + ε / (2 * D) +
            (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)) * D ^ 2 / (σ * ρ * ε ^ 2)
        ≤ 96 * (4 * L_f + ε₀) * D ^ 2 / (σ * ρ * ε ^ 2) := by gcongr
      _ = 384 * D ^ 2 * (4 * A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)) := by
          rw [hden_eq, hε₀_eq]; field_simp [hLf_pos.ne', hA_pos.ne', hε.ne']; ring
      _ = 1536 * (D ^ 2 * (A_norm ^ 2 / ε ^ 2)) +
            384 * (D ^ 2 * (A_norm ^ 4 / (L_f ^ 2 * ε ^ 2))) := by ring
      _ ≤ 1600 * (D ^ 2 * (A_norm ^ 2 / ε ^ 2)) +
            1600 * (D ^ 2 * (A_norm ^ 4 / (L_f ^ 2 * ε ^ 2))) := by gcongr <;> norm_num
      _ = 1600 * D ^ 2 * (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)) := by ring
  have hinner_le : ∀ i : ℕ,
      (ifalmInnerBound L_f ρ A_norm D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℝ) ≤
        8 * (1 + T3) * (1 + L_in) := fun i ↦ by
    have hib := ifalmInnerBound_le (σ := σ) (ε₀ := ε₀) (α := α) (k := i) hLf_pos.le hρ_pos
      hA_pos.le hL_pos hD_pos (by dsimp only [σ]; norm_num) hε hε₀_pos.le hα0 hα_le1 rfl
    dsimp only at hib
    have hlog_le : Real.log (max 1 (64 * Real.sqrt 2 * (2 * (L_f + ρ * A_norm ^ 2) + ε / (2 * D) +
        (7 * ε₀ + σ * ρ * ε ^ 2) / (32 * D ^ 2)) * D ^ 2 / (σ * ρ * ε ^ 2))) ≤ L_in :=
      Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (hM_max_le.trans (le_max_right _ _))
    have hcoeff : 1 + 4 * Real.sqrt D * (Real.sqrt L_f + Real.sqrt ρ * A_norm) / Real.sqrt ε =
        1 + 8 * T3 := by
      rw [hsqrt_ρA]
      have hrt : Real.sqrt D * Real.sqrt L_f = Real.sqrt (D * L_f) :=
        (Real.sqrt_mul hD_pos.le L_f).symm
      dsimp only [T3]
      calc 1 + 4 * Real.sqrt D * (Real.sqrt L_f + Real.sqrt L_f) / Real.sqrt ε
          = 1 + 8 * (Real.sqrt D * Real.sqrt L_f) / Real.sqrt ε := by ring
        _ = 1 + 8 * (Real.sqrt (D * L_f) / Real.sqrt ε) := by rw [hrt]; ring
    have h1 : (ifalmInnerBound L_f ρ A_norm D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℝ) ≤
        2 + (1 + 8 * T3) * L_in := by
      have hm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 + 4 * Real.sqrt D *
        (Real.sqrt L_f + Real.sqrt ρ * A_norm) / Real.sqrt ε)
      rw [hcoeff] at hm hib
      linarith
    have h2 : 2 + (1 + 8 * T3) * L_in ≤ (2 + 8 * T3) * (1 + L_in) := by nlinarith
    have h3 : (2 + 8 * T3) * (1 + L_in) ≤ 8 * (1 + T3) * (1 + L_in) := by nlinarith
    exact h1.trans (h2.trans h3)
  have hK_le : ((k + 1 : ℕ) : ℝ) ≤ (2 + 36288 * T2) * (1 + L_out) := by
    have hk_succ_le : ((k + 1 : ℕ) : ℝ) ≤ (ifalmOuterBound ρ γ_d D ε R_cal : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hk_lt
    set A_t : ℕ := Nat.ceil (Real.sqrt (D / (ρ * ε)))
    set B_t : ℕ := Nat.ceil (Real.log (max 1 (R_cal / (ρ * ε))) /
      Real.log (1 + Real.sqrt (ρ * γ_d) / 2))
    have hAt_le : (A_t : ℝ) ≤ 1 + T2 := by
      have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (D / (ρ * ε)))
      have hs_eq : Real.sqrt (D / (ρ * ε)) = Real.sqrt D * A_norm / Real.sqrt (L_f * ε) := by
        have h1 : D / (ρ * ε) = D * A_norm ^ 2 / (L_f * ε) := by
          dsimp only [ρ]; field_simp [hLf_pos.ne', hA_pos.ne', hε.ne']
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul hD_pos.le, Real.sqrt_sq hA_pos.le]
      have hD_le_dh : Real.sqrt D ≤ Real.sqrt (D + hatR) := Real.sqrt_le_sqrt (by linarith)
      have hs_le : Real.sqrt (D / (ρ * ε)) ≤ T2 := by
        rw [hs_eq]; dsimp only [T2]; gcongr
      linarith
    set s : ℝ := Real.sqrt (ρ * γ_d)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hρ_pos hγ_d_pos)
    have hlog_q_lb : s / (2 + s) ≤ Real.log (1 + s / 2) := by
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + s / 2)⁻¹)
      rw [Real.log_inv] at hlog
      have hrw : 1 - (1 + s / 2)⁻¹ = s / (2 + s) := by
        field_simp [(by positivity : 1 + s / 2 ≠ 0)]; ring
      linarith
    have hinv_q : (Real.log (1 + s / 2))⁻¹ ≤ 1 + 2 / s :=
      (inv_anti₀ (by positivity) hlog_q_lb).trans_eq (by field_simp [hs_pos.ne']; ring)
    have h2_div_s : 2 / s ≤ 36288 * T2 := by
      have hργ : ρ * γ_d = (L_f * ε) / (8 * Real.sqrt 3 * A_norm ^ 2 * R_cal) := by
        rw [hγ_d_eq, one_fourth_rpow_three_halves]
        dsimp only [ρ]; ring
      have hinv_s : 2 / s = 2 * Real.sqrt (8 * Real.sqrt 3) * Real.sqrt R_cal * A_norm /
          Real.sqrt (L_f * ε) := by
        dsimp only [s]
        rw [hργ, div_eq_mul_inv, ← Real.sqrt_inv, inv_div,
          Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq hA_pos.le]
        ring
      have h8sqrt3 : Real.sqrt (8 * Real.sqrt 3) ≤ 4 := by
        have h3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      have hR_sqrt : Real.sqrt R_cal ≤ 4536 * Real.sqrt (D + hatR) := by
        have hRu : R_cal ≤ 4536 ^ 2 * (D + hatR) := by
          have h := hR_upper
          rw [ifalmRCalUpper_def] at h
          linarith
        calc Real.sqrt R_cal ≤ Real.sqrt (4536 ^ 2 * (D + hatR)) := Real.sqrt_le_sqrt hRu
          _ = 4536 * Real.sqrt (D + hatR) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      rw [hinv_s]
      dsimp only [T2]
      calc 2 * Real.sqrt (8 * Real.sqrt 3) * Real.sqrt R_cal * A_norm / Real.sqrt (L_f * ε)
          ≤ 2 * 4 * (4536 * Real.sqrt (D + hatR)) * A_norm / Real.sqrt (L_f * ε) := by gcongr
        _ = 36288 * (Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε)) := by ring
    have hlog_R_le : Real.log (max 1 (R_cal / (ρ * ε))) ≤ L_out := by
      refine Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max_left 1 ?_)
      have hRu : R_cal ≤ 4536 ^ 2 * (hatR + D) := by
        have h := hR_upper; rw [ifalmRCalUpper_def] at h; linarith
      calc R_cal / (ρ * ε) ≤ (4536 ^ 2 * (hatR + D)) / (ρ * ε) := by gcongr
        _ = 4536 ^ 2 * (hatR + D) * A_norm ^ 2 / (L_f * ε) := by
          dsimp only [ρ]; field_simp [hA_pos.ne', hLf_pos.ne', hε.ne']
    have hlog_R_nn : 0 ≤ Real.log (max 1 (R_cal / (ρ * ε))) := Real.log_nonneg (le_max_left _ _)
    have hBt_le : (B_t : ℝ) ≤ 1 + (1 + 36288 * T2) * L_out := by
      have hc := Nat.ceil_lt_add_one (div_nonneg hlog_R_nn (lt_of_lt_of_le (by positivity)
        hlog_q_lb).le)
      have hdiv_le : Real.log (max 1 (R_cal / (ρ * ε))) / Real.log (1 + s / 2) ≤
          (1 + 36288 * T2) * L_out := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul (hinv_q.trans (add_le_add le_rfl h2_div_s)) hlog_R_le hlog_R_nn
          (by positivity)
      linarith
    have hmax_le : max (A_t : ℝ) (B_t : ℝ) ≤ (1 + 36288 * T2) * (1 + L_out) := by
      refine max_le ?_ ?_
      · have h1 : 1 + T2 ≤ 1 + 36288 * T2 := by linarith
        have h2 : 1 + 36288 * T2 ≤ (1 + 36288 * T2) * (1 + L_out) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        exact hAt_le.trans (h1.trans h2)
      · have h1 : 1 + (1 + 36288 * T2) * L_out ≤
            (1 + 36288 * T2) + (1 + 36288 * T2) * L_out := by linarith
        exact hBt_le.trans (h1.trans_eq (by ring))
    have hK_eq : (ifalmOuterBound ρ γ_d D ε R_cal : ℝ) = 1 + max (A_t : ℝ) (B_t : ℝ) := by
      rw [ifalmOuterBound_def]
      push_cast [Nat.cast_max]
      rfl
    have hK_ub : (ifalmOuterBound ρ γ_d D ε R_cal : ℝ) ≤ (2 + 36288 * T2) * (1 + L_out) := by
      rw [hK_eq]
      have h1 : 1 + (1 + 36288 * T2) * (1 + L_out) ≤
          (1 + L_out) + (1 + 36288 * T2) * (1 + L_out) := by linarith
      linarith [hmax_le]
    exact hk_succ_le.trans hK_ub
  have hsum_le : ((∑ i ∈ Finset.range (k + 1),
      ifalmInnerBound L_f ρ A_norm D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (8 * (1 + T3) * (1 + L_in)) := by
    calc ((∑ i ∈ Finset.range (k + 1),
            ifalmInnerBound L_f ρ A_norm D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ)
        = ∑ i ∈ Finset.range (k + 1),
            (ifalmInnerBound L_f ρ A_norm D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℝ) := by
            push_cast; rfl
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (8 * (1 + T3) * (1 + L_in)) :=
            Finset.sum_le_sum fun i _ ↦ hinner_le i
      _ = ((k + 1 : ℕ) : ℝ) * (8 * (1 + T3) * (1 + L_in)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hprod : ((2 + 36288 * T2) * (1 + L_out)) * (8 * (1 + T3) * (1 + L_in)) ≤
      440000 * (1 + T1 + T2 + T3) * (1 + L_out) * (1 + L_in) := by
    have hmain : (2 + 36288 * T2) * (8 * (1 + T3)) ≤ 440000 * (1 + T1 + T2 + T3) := by
      have hexp : (2 + 36288 * T2) * (8 * (1 + T3)) =
          16 + 290304 * T2 + 16 * T3 + 290304 * (T2 * T3) := by ring
      rw [hexp, hT23]
      linarith
    calc ((2 + 36288 * T2) * (1 + L_out)) * (8 * (1 + T3) * (1 + L_in))
        = ((2 + 36288 * T2) * (8 * (1 + T3))) * (1 + L_out) * (1 + L_in) := by ring
      _ ≤ (440000 * (1 + T1 + T2 + T3)) * (1 + L_out) * (1 + L_in) := by gcongr
  exact hsum_le.trans ((mul_le_mul_of_nonneg_right hK_le (by positivity)).trans hprod)

/-- Prefix form of Theorem 3 (`\label{thm:acc_alm_complexity_1}`, `\eqref{cmplx:total_aalm}`): along
any `K = ifalmOuterBound ρ γ_d D ε R_cal` prefix of Algorithm `\ref{alg:dsc_aalm}` under the
Theorem 3 parameter settings, some iterate `k < K` satisfies `IsIfalmStop`, yields an
`ε`-primal-dual solution, and satisfies `\eqref{cmplx:total_aalm}` free of `tildeLamStar`, `α`,
and `γ_d`. -/
theorem fastInexactAlm_total_complexity_of_prefix
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ε γ_d α : ℝ} {lamStar : F} {x tx : ℕ → E} {nu lam tnu : ℕ → F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f) (hA : ‖A‖ ≠ 0)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hx₀ : h x₀ ≠ ⊤)
    (hε : 0 < ε) (hε_le : ε ≤ ‖A‖ ^ 2 / L_f)
    (hlamStar : linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b)
    (hγ_d_pos : 0 < γ_d) (hα0 : 0 ≤ α)
    (hα_cond :
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      α ≤ min ((9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
        ((15 * D * ε / (28 * ε₀)) ^ Real.sqrt (ρ * ε / D)))
    (hγ_d_eq :
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε / (2 * D)
      let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - σ) + 1)
      γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal))
    (hpref :
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε / (2 * D)
      let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - σ) + 1)
      IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu
        (ifalmOuterBound ρ γ_d D ε R_cal)) :
    let ρ := L_f / ‖A‖ ^ 2
    let ε₀ := ρ⁻¹
    let σ : ℝ := 1 / 4
    let γ_p := ε / (2 * D)
    let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
    let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
      (2 / Real.sqrt (1 - σ) + 1)
    let K := ifalmOuterBound ρ γ_d D ε R_cal
    let hatR := max 1 ‖lamStar‖
    let L_out := Real.log (max 1 (4536 ^ 2 * (hatR + D) * ‖A‖ ^ 2 / (L_f * ε)))
    let L_in := Real.log (max 1 (1600 * D ^ 2 * (‖A‖ ^ 2 / ε ^ 2 + ‖A‖ ^ 4 / (L_f ^ 2 * ε ^ 2))))
    ∃ k < K,
      IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k (tx k) (x (k + 1)) (tnu k) ∧
      IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) ∧
      ((∑ i ∈ Finset.range (k + 1),
          ifalmInnerBound L_f ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
        440000 * (1 + Real.sqrt (D ^ 2 + D * hatR) * ‖A‖ / ε +
          Real.sqrt (D + hatR) * ‖A‖ / Real.sqrt (L_f * ε) +
          Real.sqrt (D * L_f) / Real.sqrt ε) * (1 + L_out) * (1 + L_in) := by
  dsimp only at hα_cond hγ_d_eq hpref ⊢
  set ρ := L_f / ‖A‖ ^ 2
  set ε₀ := ρ⁻¹
  set σ : ℝ := 1 / 4
  set γ_p := ε / (2 * D)
  set tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
  set R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
    (2 / Real.sqrt (1 - σ) + 1)
  set K := ifalmOuterBound ρ γ_d D ε R_cal
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) hA.symm
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos hA_pos
  have hρ_pos : 0 < ρ := div_pos hLf_pos hA2_pos
  have hε₀_pos : 0 < ε₀ := inv_pos.2 hρ_pos
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hγ_p_pos : 0 < γ_p := by dsimp only [γ_p]; positivity
  have hε_le_ε₀ : ε ≤ ε₀ := by
    have h1 : ε₀ = ‖A‖ ^ 2 / L_f := by dsimp only [ε₀, ρ]; rw [inv_div]
    exact h1 ▸ hε_le
  have hρε : ρ * ε ≤ 1 := by
    dsimp only [ρ]; rw [div_mul_eq_mul_div, div_le_one hA2_pos, mul_comm L_f ε]
    exact (le_div_iff₀ hLf_pos).1 hε_le
  have h4σρε : 4 * σ * ρ * ε ≤ 1 := by
    calc 4 * σ * ρ * ε = ρ * ε := by dsimp only [σ]; ring
      _ ≤ 1 := hρε
  have hα_910 : α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 := hα_cond.trans (min_le_left _ _)
  have hα_exp : α ≤ (15 * D * ε / (28 * ε₀)) ^ Real.sqrt (ρ * ε / D) :=
    hα_cond.trans (min_le_right _ _)
  have hα_lt : α < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 := by
    have hinv_pos : 0 < (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 := by positivity
    linarith only [hα_910, hinv_pos]
  have hα_lt1 : α < 1 := by
    have hs : 1 < 1 + Real.sqrt (ρ * γ_d) := by linarith [Real.sqrt_pos.2 (mul_pos hρ_pos hγ_d_pos)]
    have hinv : (1 + Real.sqrt (ρ * γ_d))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
    have hsq : (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 < 1 :=
      pow_lt_one₀ (by positivity) hinv two_ne_zero
    exact lt_of_le_of_lt hα_lt.le hsq
  have hγ_d_req := ifalm_gamma_d_req_of_params (f := f) (h := h) (A := A) (b := b) (x₀ := x₀)
    (γ_p := γ_p) hρ_pos hγ_d_pos.le hε hα0 h4σρε hγ_d_eq
  have hK2 : 2 ≤ K := by
    have hceil1 : 1 ≤ Nat.ceil (Real.sqrt (D / (ρ * ε))) := Nat.one_le_ceil_iff.2 (by positivity)
    dsimp only [K]; rw [ifalmOuterBound_def]
    exact Nat.add_le_add_left (hceil1.trans (le_max_left _ _)) 1
  have hK1 : 1 ≤ K := by omega
  have hstop_ex : ∃ k < K,
      IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k (tx k) (x (k + 1)) (tnu k) := by
    by_contra! hno_stop
    have hflora := isFloraPrefix_of_ifalmPrefix_not_stop hh hf_conv hf_lip hdom_bdd hD hpref
      hγ_d_req hK1 hno_stop
    set k := K - 1
    have hk_lt : k < K := Nat.sub_lt hK1 zero_lt_one
    have hk1 : 1 ≤ k := by omega
    have hk_eq : k = max (Nat.ceil (Real.sqrt (D / (ρ * ε))))
        (Nat.ceil (Real.log (max 1 (R_cal / (ρ * ε))) /
          Real.log (1 + Real.sqrt (ρ * γ_d) / 2))) := by
      dsimp only [k, K]; rw [ifalmOuterBound_def, Nat.add_sub_cancel_left]
    have hk_ge_sqrt : Real.sqrt (D / (ρ * ε)) ≤ (k : ℝ) := by
      refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
      rw [hk_eq]; exact le_max_left _ _
    have hα_pow := ifalm_alpha_pow_le_tol_bound hε₀_pos hρ_pos hε hD_pos hα0 hα_lt1 hk1
      hk_ge_sqrt hα_exp
    have htol_le : ifalmTol ε₀ α σ ρ ε k ≤ D * ε / 2 := by
      rw [ifalmTol_apply]
      have h7 : 7 * ε₀ * α ^ k / 8 ≤ 15 * D * ε / 32 := by
        calc 7 * ε₀ * α ^ k / 8 ≤ 7 * ε₀ * (15 * D * ε / (28 * ε₀)) / 8 := by gcongr
          _ = 15 * D * ε / 32 := by field_simp [hε₀_pos.ne']; ring
      have hσρε2 : σ * ρ * ε ^ 2 / 8 ≤ D * ε / 32 := by
        have h1 : σ * ρ * ε ≤ 1 / 4 := by linarith
        have h2 : σ * ρ * ε ^ 2 ≤ D * ε / 4 := by
          calc σ * ρ * ε ^ 2 = (σ * ρ * ε) * ε := by ring
            _ ≤ (1 / 4) * (D * ε) :=
                mul_le_mul h1 (le_mul_of_one_le_left hε.le hD1) hε.le (by norm_num)
            _ = D * ε / 4 := by ring
        linarith
      linarith
    have hstep_k := (isIfalmPrefix_iff.1 hpref).2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk_lt
    have hgrad_le : ‖TauCeti.gradMapping (fun z : E ↦ grad_f z + γ_p • (z - x₀) +
        A.adjoint (tnu k) + ρ • A.adjoint (A z - b)) h
        (ifalmStepSize L_f ρ A γ_p (ifalmTol ε₀ α σ ρ ε k) D) (tx k)‖ ≤ ε / 4 := by
      have hg := (isIfalmStep_iff.1 hstep_k).2.1
      have hd := div_le_div_of_nonneg_right htol_le (by positivity : 0 ≤ 2 * D)
      exact hg.trans (hd.trans_eq (by field_simp [hD_pos.ne']; ring))
    have hxStar_t : ∀ w : F,
        ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d tildeLamStar : ℝ) : EReal) ≤
          ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d w : ℝ) : EReal) := fun w ↦
      EReal.coe_le_coe_iff.2 (neg_le_neg (perturbedDualOpt_spec hh hf_lip.continuous hdom_bdd A b x₀
        0 γ_p hγ_d_pos w))
    have hstep_norm :=
      flora_step_norm_le_of_prefix hflora (by norm_num [σ] : σ < 1) hxStar_t hk_lt
    rw [(isIfalmPrefix_iff.1 hpref).2.2.2.2.2.2.2.2.2.2.2.2.2.1, zero_sub, norm_neg] at hstep_norm
    have hlam_diff : ‖lam (k + 1) - tnu k‖ = ρ * ‖A (x (k + 1)) - b‖ := by
      rw [(isIfalmStep_iff.1 hstep_k).2.2.2.1, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ_pos.le]
    have hB_exp := floraBCum_ge_exp hγ_d_pos.le hρ_pos k
    set q := 1 + Real.sqrt (ρ * γ_d) / 2
    have hq_gt : 1 < q := by dsimp only [q]; linarith [Real.sqrt_pos.2 (mul_pos hρ_pos hγ_d_pos)]
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt
    have hsqrt_B : Real.sqrt (1 - σ) * Real.sqrt ρ * q ^ k ≤
        Real.sqrt ((1 - σ) * floraBCum γ_d ρ (k + 1)) := by
      rw [← Real.sqrt_mul (by norm_num [σ]), ← Real.sqrt_sq (pow_nonneg hq_pos.le k),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h1σ : 0 ≤ 1 - σ := by dsimp only [σ]; norm_num
      have hp : (q ^ k) ^ 2 = q ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
      rw [mul_assoc, hp]
      exact mul_le_mul_of_nonneg_left hB_exp h1σ
    have hnum_le : Real.sqrt ρ * ‖tildeLamStar‖ +
        Real.sqrt (2 * ρ * ε₀ * floraConstC γ_d ρ α) ≤
        Real.sqrt ρ * (max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α))) := by
      have hrw : Real.sqrt (2 * ρ * ε₀ * floraConstC γ_d ρ α) =
          Real.sqrt ρ * Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α) := by
        rw [← Real.sqrt_mul hρ_pos.le]; congr 1; ring
      rw [hrw, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg ρ)
      rw [mul_add, mul_one]
      exact add_le_add (le_max_right _ _)
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left _ _))
    have hR_ge_ratio : (max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α))) /
        Real.sqrt (1 - σ) ≤ R_cal := by
      have hs1σ : 0 < Real.sqrt (1 - σ) := Real.sqrt_pos.2 (by dsimp only [σ]; norm_num)
      have hinv : (Real.sqrt (1 - σ))⁻¹ ≤ 2 / Real.sqrt (1 - σ) + 1 := by
        have h1 : 1 / Real.sqrt (1 - σ) ≤ 2 / Real.sqrt (1 - σ) :=
          div_le_div_of_nonneg_right one_le_two hs1σ.le
        linarith [inv_eq_one_div (Real.sqrt (1 - σ))]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have hpow_ge : R_cal / (ρ * ε) ≤ q ^ k := by
      have hk_ge_log : Real.log (max 1 (R_cal / (ρ * ε))) / Real.log q ≤ (k : ℝ) := by
        refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
        rw [hk_eq]; exact le_max_right _ _
      have hlog_pow : Real.log (max 1 (R_cal / (ρ * ε))) ≤ Real.log (q ^ k) := by
        rw [Real.log_pow]
        exact (div_le_iff₀ (Real.log_pos hq_gt)).1 hk_ge_log
      have hmax_pos : 0 < max 1 (R_cal / (ρ * ε)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact (le_max_right _ _).trans ((Real.log_le_log_iff hmax_pos (pow_pos hq_pos k)).1 hlog_pow)
    have hden_pos : 0 < Real.sqrt (1 - σ) * Real.sqrt ρ * q ^ k := by
      have hs1σ : 0 < Real.sqrt (1 - σ) := Real.sqrt_pos.2 (by dsimp only [σ]; norm_num)
      positivity
    have hfeas_le : ‖A (x (k + 1)) - b‖ ≤ ε := by
      have h1 := hstep_norm.trans (div_le_div₀ (by positivity) hnum_le hden_pos hsqrt_B)
      rw [hlam_diff] at h1
      have hrw : Real.sqrt ρ * (max 1 ‖tildeLamStar‖ *
          (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α))) /
          (Real.sqrt (1 - σ) * Real.sqrt ρ * q ^ k) =
          ((max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α))) /
            Real.sqrt (1 - σ)) / q ^ k := by
        field_simp [(Real.sqrt_pos.2 hρ_pos).ne']
      rw [hrw] at h1
      have h2 := h1.trans (div_le_div_of_nonneg_right hR_ge_ratio (pow_nonneg hq_pos.le k))
      have h3 : R_cal / q ^ k ≤ ρ * ε := by
        rw [div_le_iff₀ (pow_pos hq_pos k)]
        have hm := (div_le_iff₀ (mul_pos hρ_pos hε)).1 hpow_ge
        linarith
      exact (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.2 hρ_pos.le)).trans_eq'
        (by field_simp [hρ_pos.ne']) |>.trans_eq (by field_simp [hρ_pos.ne'])
    exact hno_stop k hk_lt (isIfalmStop_iff.2 ⟨hgrad_le, hfeas_le⟩)
  obtain ⟨k, hk_lt, hk_stop⟩ := hstop_ex
  have hsol := isEpsPrimalDualSol_of_isIfalmStop hh hf_conv hf_lip hD_pos hε hx₀ hD hρ_pos.le
    rfl (ifalmTol_pos hε₀_pos.le hα0 (by dsimp only [σ]; norm_num) hρ_pos hε k).le
    ((isIfalmPrefix_iff.1 hpref).2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk_lt) hk_stop
  have hweak := (exists_linearCompositeDualMax_of_slater hh hf_conv hf_lip.continuous hdom_bdd
    hsl).2
  have hlamStar_max : ∀ w : F,
      linearCompositeDualObj f h A b w ≤ linearCompositeDualObj f h A b lamStar := fun w ↦
    hlamStar ▸ hweak w
  have hR_upper : R_cal ≤ ifalmRCalUpper (max 1 ‖lamStar‖) D :=
    ifalmRCal_le_upper hh hf_lip.continuous hdom_bdd hlamStar_max hρ_pos hγ_d_pos hα0 hα_910
      hε hD_pos hx₀ hD rfl hγ_d_eq
  have hR_ge1 : 1 ≤ R_cal := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    (le_add_of_nonneg_left (by positivity))
  have hsum_le := ifalm_total_sum_le hLf_pos hA_pos hD1 hε hε_le (le_max_left _ _) hγ_d_pos
    hα0 hα_910 (by simpa only [R_cal] using hγ_d_eq) hR_ge1 hR_upper hk_lt
  exact ⟨k, hk_lt, hk_stop, hsol, hsum_le⟩

/-- Full constructive Theorem 3 (`\label{thm:acc_alm_complexity_1}`, `\eqref{cmplx:total_aalm}`):
under bounded domain, Slater's condition, and `ε ≤ ‖A‖ ^ 2 / L_f`, there exist a minimum-norm
dual maximizer `lamStar`, valid parameters `(γ_d, α)`, and an Algorithm 4 run from any
`x₀ ∈ dom h` (`lam 0 = nu 0 = 0`) that finds an `ε`-primal-dual solution within the
`\eqref{cmplx:total_aalm}` total ACG iteration bound. -/
theorem fastInexactAlm_total_complexity
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ε : ℝ} (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f) (hA : ‖A‖ ≠ 0)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hx₀ : h x₀ ≠ ⊤)
    (hε : 0 < ε) (hε_le : ε ≤ ‖A‖ ^ 2 / L_f) :
    ∃ lamStar : F,
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ lam : F, linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖lam‖) ∧
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε / (2 * D)
      ∃ γ_d α : ℝ,
        0 < γ_d ∧ 0 < α ∧
        α ≤ min ((9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
          ((15 * D * ε / (28 * ε₀)) ^ Real.sqrt (ρ * ε / D)) ∧
        let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
        let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
          (2 / Real.sqrt (1 - σ) + 1)
        γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal) ∧
        let K := ifalmOuterBound ρ γ_d D ε R_cal
        let hatR := max 1 ‖lamStar‖
        let L_out := Real.log (max 1 (4536 ^ 2 * (hatR + D) * ‖A‖ ^ 2 / (L_f * ε)))
        let L_in := Real.log (max 1 (1600 * D ^ 2 *
          (‖A‖ ^ 2 / ε ^ 2 + ‖A‖ ^ 4 / (L_f ^ 2 * ε ^ 2))))
        ∃ (x tx : ℕ → E) (nu lam tnu : ℕ → F) (k : ℕ),
          x 0 = x₀ ∧ lam 0 = 0 ∧ nu 0 = 0 ∧
          IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K ∧
          k < K ∧
          IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k (tx k) (x (k + 1)) (tnu k) ∧
          IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) ∧
          ((∑ i ∈ Finset.range (k + 1),
              ifalmInnerBound L_f ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
            440000 * (1 + Real.sqrt (D ^ 2 + D * hatR) * ‖A‖ / ε +
              Real.sqrt (D + hatR) * ‖A‖ / Real.sqrt (L_f * ε) +
              Real.sqrt (D * L_f) / Real.sqrt ε) * (1 + L_out) * (1 + L_in) := by
  dsimp only
  obtain ⟨lamStar, ⟨hlamStar_eq, hlamStar_min⟩, _⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hdom_bdd hsl 0
  have hmin : ∀ lam : F,
      linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖lam‖ := fun lam hlam ↦ by
    simpa only [zero_sub, norm_neg] using hlamStar_min lam hlam
  obtain ⟨γ_d, α, hγ_d_pos, hα_pos, hεε₀, h4σρε, _, hα_lt, hα_cond, hγ_d_eq⟩ :=
    exists_ifalm_params hh hf_conv hf_lip hLf_pos hA hsl hdom_bdd hD1 hD hx₀ hε hε_le
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg A) hA.symm)
  have hρ_pos : 0 < L_f / ‖A‖ ^ 2 := div_pos hLf_pos hA2_pos
  have hL_pos : 0 < L_f + (L_f / ‖A‖ ^ 2) * ‖A‖ ^ 2 := by positivity
  obtain ⟨x, tx, nu, lam, tnu, hx0, hlam0, hnu0, _, hprefs⟩ :=
    exists_ifalmPrefix_of_innerBound hh hf_conv hf_lip hρ_pos hL_pos hγ_d_pos hε hεε₀
      (by norm_num) (by norm_num) h4σρε hα_pos.le hα_lt hD1 hD rfl hx₀
  set R_cal := max 1 ‖perturbedDualOpt f h A b x₀ 0 (ε / (2 * D)) γ_d‖ *
    (1 + Real.sqrt (2 * (L_f / ‖A‖ ^ 2)⁻¹ * floraConstC γ_d (L_f / ‖A‖ ^ 2) α)) *
    (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
  have hpref := hprefs (ifalmOuterBound (L_f / ‖A‖ ^ 2) γ_d D ε R_cal)
  obtain ⟨k, hk_lt, hk_stop, hsol, hbound⟩ :=
    fastInexactAlm_total_complexity_of_prefix hh hf_conv hf_lip hLf_pos hA hdom_bdd hsl hD1 hD
      hx₀ hε hε_le hlamStar_eq hγ_d_pos hα_pos.le hα_cond hγ_d_eq hpref
  exact ⟨lamStar, ⟨hlamStar_eq, hmin⟩, γ_d, α, hγ_d_pos, hα_pos, hα_cond, hγ_d_eq, x, tx, nu,
    lam, tnu, k, hx0, hlam0, hnu0, hpref, hk_lt, hk_stop, hsol, hbound⟩

end Theorem3

/-! ### 4. Objective-rescaling remark for `‖A‖ ^ 2 ≤ ε * L_f` (L852) -/

section RescalingRemark

/-- Rescaled extended-real regularizer `χ * h` matching the objective rescaling remark
(`cleaned_arxiv_2.19.26.tex:852`). -/
def ifalmRescaleH {E : Type*} (χ : ℝ) (h : E → EReal) (x : E) : EReal :=
  if h x = ⊤ then ⊤ else ((χ * (h x).toReal : ℝ) : EReal)

/-- Definitional unfolding of `ifalmRescaleH`. -/
theorem ifalmRescaleH_def {E : Type*} (χ : ℝ) (h : E → EReal) (x : E) :
    ifalmRescaleH χ h x = if h x = ⊤ then ⊤ else ((χ * (h x).toReal : ℝ) : EReal) := by rfl

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Closed proper convexity is preserved under positive scalar rescaling `ifalmRescaleH χ h`. -/
theorem isClosedProperConvex_ifalmRescaleH {χ : ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hχ : 0 < χ) :
    IsClosedProperConvex (ifalmRescaleH χ h) := by
  have hle_iff (x : E) (t : ℝ) :
      ifalmRescaleH χ h x ≤ (t : EReal) ↔ h x ≤ ((t / χ : ℝ) : EReal) := by
    rw [ifalmRescaleH_def]
    by_cases hx : h x = ⊤
    · simp [hx]
    · simp only [hx, ↓reduceIte, EReal.coe_le_coe_iff]
      conv_rhs => rw [← EReal.coe_toReal hx (hh.ne_bot x)]
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hχ, mul_comm]
  have hprop : TauCeti.IsProper (ifalmRescaleH χ h) := by
    refine TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, ?_⟩
    · rw [ifalmRescaleH_def]
      split_ifs with hx
      · simp
      · exact EReal.coe_ne_bot _
    · obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
      exact ⟨x₀, by
        rw [ifalmRescaleH_def]
        split_ifs with h0
        · exact absurd h0 hx₀
        · exact EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous (ifalmRescaleH χ h) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · have heq : ifalmRescaleH χ h ⁻¹' Iic ⊤ = univ := by ext x; simp
      exact heq ▸ isClosed_univ
    · rcases eq_or_ne r ⊥ with rfl | hr_bot
      · have heq : ifalmRescaleH χ h ⁻¹' Iic ⊥ = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
          change ifalmRescaleH χ h x ≤ ⊥ at hx
          exact hprop.ne_bot x (le_bot_iff.1 hx)
        exact heq ▸ isClosed_empty
      · have hr_coe : (r.toReal : EReal) = r := EReal.coe_toReal hr_top hr_bot
        have heq : ifalmRescaleH χ h ⁻¹' Iic r = h ⁻¹' Iic ((r.toReal / χ : ℝ) : EReal) := by
          ext x; change ifalmRescaleH χ h x ≤ r ↔ h x ≤ ((r.toReal / χ : ℝ) : EReal)
          conv_lhs => rw [← hr_coe]
          exact hle_iff x r.toReal
        exact heq ▸ hh.lowerSemicontinuous.isClosed_preimage _
  have hepi : Convex ℝ {p : E × ℝ | ifalmRescaleH χ h p.1 ≤ p.2} := by
    let T : E × ℝ →ₗ[ℝ] E × ℝ :=
      { toFun := fun p ↦ (p.1, p.2 / χ)
        map_add' := fun p q ↦ by ext <;> simp [add_div]
        map_smul' := fun c p ↦ by ext <;> simp [mul_div_assoc] }
    have heq : {p : E × ℝ | ifalmRescaleH χ h p.1 ≤ p.2} =
        T ⁻¹' {q : E × ℝ | h q.1 ≤ q.2} := by
      ext p; exact hle_iff p.1 p.2
    exact heq ▸ hh.convex_epigraph.linear_preimage T
  exact isClosedProperConvex_iff.2 ⟨hprop, hepi, hlsc⟩

/-- Primal-dual approximate solution correspondence under objective rescaling: an `(χ * ε)`-PD
solution `(x, lam)` to `(χ * f, χ * h)` yields an `ε`-PD solution `(x, χ⁻¹ • lam)` to `(f, h)`. -/
theorem isEpsPrimalDualSol_of_ifalmRescale [CompleteSpace E] [CompleteSpace F]
    {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {χ ε : ℝ} {x : E} {lam : F} (hh : IsClosedProperConvex h) (hχ0 : 0 < χ) (hχ1 : χ ≤ 1)
    (hsol : IsEpsPrimalDualSol (fun z ↦ χ • grad_f z) (ifalmRescaleH χ h) A b (χ * ε) x lam) :
    IsEpsPrimalDualSol grad_f h A b ε x (χ⁻¹ • lam) := by
  obtain ⟨hχε_pos, hx_dom', w, hw_sub, hv_norm, hfeas⟩ := isEpsPrimalDualSol_iff.1 hsol
  have hε_pos : 0 < ε := pos_of_mul_pos_right hχε_pos hχ0.le
  have hx_dom : h x ≠ ⊤ := by
    intro htop; apply hx_dom'; rw [ifalmRescaleH_def]; simp [htop]
  refine isEpsPrimalDualSol_iff.2 ⟨hε_pos, hx_dom, χ⁻¹ • w, ?_, ?_, ?_⟩
  · rw [TauCeti.mem_subdifferential_iff] at hw_sub ⊢
    obtain ⟨_, _, hw_ineq⟩ := hw_sub
    refine ⟨hh.ne_bot x, hx_dom, fun y ↦ ?_⟩
    by_cases hy : h y = ⊤
    · simp [hy]
    · have h1 := hw_ineq y
      have hx_real : ifalmRescaleH χ h x = ((χ * (h x).toReal : ℝ) : EReal) := by
        rw [ifalmRescaleH_def]; simp [hx_dom]
      have hy_real : ifalmRescaleH χ h y = ((χ * (h y).toReal : ℝ) : EReal) := by
        rw [ifalmRescaleH_def]; simp [hy]
      rw [hx_real, hy_real, innerₗ_apply_apply] at h1
      rw [← EReal.coe_toReal hx_dom (hh.ne_bot x), ← EReal.coe_toReal hy (hh.ne_bot y),
        innerₗ_apply_apply, real_inner_smul_right]
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h1 ⊢
      have heq_mul : χ * (h x).toReal + ⟪y - x, w⟫ =
          χ * ((h x).toReal + χ⁻¹ * ⟪y - x, w⟫) := by
        rw [mul_add, mul_inv_cancel_left₀ hχ0.ne']
      calc (h x).toReal + χ⁻¹ * ⟪y - x, w⟫
          = χ⁻¹ * (χ * (h x).toReal + ⟪y - x, w⟫) := by rw [heq_mul, inv_mul_cancel_left₀ hχ0.ne']
        _ ≤ χ⁻¹ * (χ * (h y).toReal) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hχ0.le)
        _ = (h y).toReal := inv_mul_cancel_left₀ hχ0.ne' _
  · have hsum : χ⁻¹ • w + grad_f x + A.adjoint (χ⁻¹ • lam) =
        χ⁻¹ • (w + χ • grad_f x + A.adjoint lam) := by
      rw [map_smul, smul_add, smul_add, smul_smul, inv_mul_cancel₀ hχ0.ne', one_smul]
    rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hχ0.le)]
    exact (mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.2 hχ0.le)).trans_eq
      (inv_mul_cancel_left₀ hχ0.ne' ε)
  · exact hfeas.trans (mul_le_of_le_one_left hε_pos.le hχ1)

/-- Optimal dual multiplier correspondence under objective rescaling (`L852`):
`linearCompositeDualObj (χ * f) (χ * h) A b (χ • lam) = χ * linearCompositeDualObj f h A b lam`
and `linearCompositePrimalVal (χ * f) (χ * h) A b = χ * linearCompositePrimalVal f h A b`. -/
theorem linearCompositeDual_ifalmRescale [FiniteDimensional ℝ E]
    {f : E → ℝ} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {χ : ℝ}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hχ : 0 < χ) (lamStar : F)
    (hlamStar : linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b) :
    let f_χ : E → ℝ := fun x ↦ χ * f x
    let h_χ : E → EReal := ifalmRescaleH χ h
    linearCompositeDualObj f_χ h_χ A b (χ • lamStar) = linearCompositePrimalVal f_χ h_χ A b ∧
      (∀ lam : F, linearCompositeDualObj f_χ h_χ A b lam = linearCompositePrimalVal f_χ h_χ A b →
        linearCompositeDualObj f h A b (χ⁻¹ • lam) = linearCompositePrimalVal f h A b) := by
  dsimp only
  set f_χ : E → ℝ := fun x ↦ χ * f x
  set h_χ : E → EReal := ifalmRescaleH χ h
  have hh_χ := isClosedProperConvex_ifalmRescaleH hh hχ
  have hdom_iff (z : E) : h_χ z ≠ ⊤ ↔ h z ≠ ⊤ := by
    dsimp only [h_χ, ifalmRescaleH]
    split_ifs with hz
    · simp [hz]
    · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
  have hdom_eq : {z : E | h_χ z ≠ ⊤} = {z : E | h z ≠ ⊤} := Set.ext hdom_iff
  have hbdd_χ : Bornology.IsBounded {z : E | h_χ z ≠ ⊤} := hdom_eq ▸ hdom_bdd
  have hcomp_eq (z : E) (hz : h z ≠ ⊤) :
      TauCeti.compositeObj f_χ h_χ z = χ * TauCeti.compositeObj f h z := by
    simp only [TauCeti.compositeObj_def, f_χ, h_χ, ifalmRescaleH, hz, ↓reduceIte, EReal.toReal_coe]
    ring
  have hdual_eq (μ : F) :
      linearCompositeDualObj f_χ h_χ A b (χ • μ) = χ * linearCompositeDualObj f h A b μ := by
    obtain ⟨⟨u, hu_dom, hu_eq⟩, hbdd_u⟩ :=
      exists_isMinOn_linearCompositeDualObj hh hf_cont hdom_bdd A b μ
    obtain ⟨⟨v, hv_dom', hv_eq⟩, hbdd_v⟩ :=
      exists_isMinOn_linearCompositeDualObj hh_χ (hf_cont.const_mul χ) hbdd_χ A b (χ • μ)
    have hv_dom : h v ≠ ⊤ := (hdom_iff v).1 hv_dom'
    have hu_dom' : h_χ u ≠ ⊤ := (hdom_iff u).2 hu_dom
    have hlag_scale (z : E) (hz : h z ≠ ⊤) :
        linearLagrangian (TauCeti.compositeObj f_χ h_χ) A b z (χ • μ) =
          χ * linearLagrangian (TauCeti.compositeObj f h) A b z μ := by
      simp only [linearLagrangian_def, hcomp_eq z hz, real_inner_smul_left]; ring
    have hle1 : χ * linearCompositeDualObj f h A b μ ≤
        linearCompositeDualObj f_χ h_χ A b (χ • μ) := by
      rw [← hv_eq, hlag_scale v hv_dom]
      exact mul_le_mul_of_nonneg_left
        (linearCompositeDualObj_le_linearLagrangian hh hf_cont hdom_bdd A b μ hv_dom) hχ.le
    have hle2 : linearCompositeDualObj f_χ h_χ A b (χ • μ) ≤
        χ * linearCompositeDualObj f h A b μ := by
      rw [← hu_eq, ← hlag_scale u hu_dom]
      exact linearCompositeDualObj_le_linearLagrangian hh_χ (hf_cont.const_mul χ) hbdd_χ A b
        (χ • μ) hu_dom'
    exact le_antisymm hle2 hle1
  have hprimal_eq :
      linearCompositePrimalVal f_χ h_χ A b = χ * linearCompositePrimalVal f h A b := by
    have hsl_χ : HasLinearCompositeSlater h_χ A b :=
      hasLinearCompositeSlater_iff.2 (by rw [hdom_eq]; exact hasLinearCompositeSlater_iff.1 hsl)
    obtain ⟨x_p, hxp_dom, hxp_feas, hxp_eq, hxp_min⟩ :=
      exists_isMinOn_linearCompositePrimalVal hh hf_cont hdom_bdd hsl
    obtain ⟨x_q, hxq_dom', hxq_feas, hxq_eq, hxq_min⟩ :=
      exists_isMinOn_linearCompositePrimalVal hh_χ (hf_cont.const_mul χ) hbdd_χ hsl_χ
    have hxq_dom : h x_q ≠ ⊤ := (hdom_iff x_q).1 hxq_dom'
    have hxp_dom' : h_χ x_p ≠ ⊤ := (hdom_iff x_p).2 hxp_dom
    have hle1 : linearCompositePrimalVal f_χ h_χ A b ≤ χ * linearCompositePrimalVal f h A b := by
      rw [← hxp_eq, ← hcomp_eq x_p hxp_dom, ← hxq_eq]
      exact hxq_min x_p hxp_dom' hxp_feas
    have hle2 : χ * linearCompositePrimalVal f h A b ≤ linearCompositePrimalVal f_χ h_χ A b := by
      rw [← hxq_eq, hcomp_eq x_q hxq_dom, ← hxp_eq]
      exact mul_le_mul_of_nonneg_left (hxp_min x_q hxq_dom hxq_feas) hχ.le
    exact le_antisymm hle1 hle2
  refine ⟨by rw [hdual_eq lamStar, hprimal_eq, hlamStar], fun lam hlam ↦ ?_⟩
  have h1 := hdual_eq (χ⁻¹ • lam)
  rw [smul_inv_smul₀ hχ.ne', hlam, hprimal_eq] at h1
  exact mul_left_cancel₀ hχ.ne' h1.symm

/-- Objective-rescaling remark for Theorem 3 (`cleaned_arxiv_2.19.26.tex:852`) in the large-`ε`
regime `‖A‖ ^ 2 ≤ ε * L_f`: applying Theorem 3 to `(χ * f, χ * h)` at `χ = ‖A‖ ^ 2 / (ε * L_f)`
and tolerance `χ * ε` finds an `ε`-primal-dual solution `(x, χ⁻¹ • lam)` to the original problem
with non-increasing minimum-norm dual multiplier (`‖lamStar_χ‖ ≤ ‖lamStar‖`). -/
theorem ifalm_rescaled_total_complexity [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ε : ℝ} (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f) (hA : ‖A‖ ≠ 0)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hx₀ : h x₀ ≠ ⊤)
    (hε : 0 < ε) (hregime : ‖A‖ ^ 2 ≤ ε * L_f) :
    let χ := ‖A‖ ^ 2 / (ε * L_f)
    let f_χ : E → ℝ := fun z ↦ χ * f z
    let grad_f_χ : E → E := fun z ↦ χ • grad_f z
    let h_χ := ifalmRescaleH χ h
    let L_f_χ := χ * L_f
    let ε_χ := χ * ε
    ∃ lamStar_χ lamStar : F,
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ w : F, linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖w‖) ∧
      (linearCompositeDualObj f_χ h_χ A b lamStar_χ = linearCompositePrimalVal f_χ h_χ A b ∧
        ∀ w : F, linearCompositeDualObj f_χ h_χ A b w = linearCompositePrimalVal f_χ h_χ A b →
          ‖lamStar_χ‖ ≤ ‖w‖) ∧
      ‖lamStar_χ‖ ≤ ‖lamStar‖ ∧
      let ρ := L_f_χ / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε_χ / (2 * D)
      ∃ γ_d α : ℝ,
        0 < γ_d ∧ 0 < α ∧
        let tildeLamStar := perturbedDualOpt f_χ h_χ A b x₀ 0 γ_p γ_d
        let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
          (2 / Real.sqrt (1 - σ) + 1)
        let K := ifalmOuterBound ρ γ_d D ε_χ R_cal
        let hatR_χ := max 1 ‖lamStar_χ‖
        let L_out := Real.log (max 1 (4536 ^ 2 * (hatR_χ + D) * ‖A‖ ^ 2 / (L_f_χ * ε_χ)))
        let L_in := Real.log (max 1 (1600 * D ^ 2 *
          (‖A‖ ^ 2 / ε_χ ^ 2 + ‖A‖ ^ 4 / (L_f_χ ^ 2 * ε_χ ^ 2))))
        ∃ (x tx : ℕ → E) (nu lam tnu : ℕ → F) (k : ℕ),
          IsIfalmPrefix grad_f_χ h_χ A b x₀ L_f_χ D ρ γ_p γ_d ε₀ α σ ε_χ x tx nu lam tnu K ∧
          k < K ∧
          IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (χ⁻¹ • lam (k + 1)) ∧
          ((∑ i ∈ Finset.range (k + 1),
              ifalmInnerBound L_f_χ ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε_χ i) : ℕ) : ℝ) ≤
            440000 * (1 + Real.sqrt (D ^ 2 + D * hatR_χ) * ‖A‖ / ε_χ +
              Real.sqrt (D + hatR_χ) * ‖A‖ / Real.sqrt (L_f_χ * ε_χ) +
              Real.sqrt (D * L_f_χ) / Real.sqrt ε_χ) * (1 + L_out) * (1 + L_in) := by
  dsimp only
  set χ := ‖A‖ ^ 2 / (ε * L_f)
  set f_χ : E → ℝ := fun z ↦ χ * f z
  set grad_f_χ : E → E := fun z ↦ χ • grad_f z
  set h_χ := ifalmRescaleH χ h
  set L_f_χ := χ * L_f
  set ε_χ := χ * ε
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg A) hA.symm)
  have hχ_pos : 0 < χ := div_pos hA2_pos (mul_pos hε hLf_pos)
  have hχ_le1 : χ ≤ 1 := (div_le_one (mul_pos hε hLf_pos)).2 hregime
  have hLf_χ_pos : 0 < L_f_χ := mul_pos hχ_pos hLf_pos
  have hε_χ_pos : 0 < ε_χ := mul_pos hχ_pos hε
  have hε_χ_le : ε_χ ≤ ‖A‖ ^ 2 / L_f_χ := by
    have h1 : ‖A‖ ^ 2 / L_f_χ = ε := by dsimp only [L_f_χ, χ]; field_simp [hLf_pos.ne', hε.ne']
    rw [h1]; exact mul_le_of_le_one_left hε.le hχ_le1
  have hh_χ := isClosedProperConvex_ifalmRescaleH hh hχ_pos
  have hf_conv_χ : ConvexOn ℝ univ f_χ := hf_conv.smul hχ_pos.le
  have hf_lip_χ : TauCeti.HasLipschitzGrad L_f_χ f_χ grad_f_χ := by
    refine ⟨hLf_χ_pos.le, fun z ↦ ?_, fun y z ↦ ?_⟩
    · simpa only [f_χ, grad_f_χ, map_smul] using (hf_lip.hasFDerivAt z).const_mul χ
    · dsimp only [grad_f_χ]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hχ_pos.le]
      exact (mul_le_mul_of_nonneg_left (hf_lip.lipschitz y z) hχ_pos.le).trans_eq (by ring)
  have hdom_iff (z : E) : h_χ z ≠ ⊤ ↔ h z ≠ ⊤ := by
    dsimp only [h_χ, ifalmRescaleH]
    split_ifs with hz
    · simp [hz]
    · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
  have hdom_eq : {z : E | h_χ z ≠ ⊤} = {z : E | h z ≠ ⊤} := Set.ext hdom_iff
  have hbdd_χ : Bornology.IsBounded {z : E | h_χ z ≠ ⊤} := hdom_eq ▸ hdom_bdd
  have hsl_χ : HasLinearCompositeSlater h_χ A b :=
    hasLinearCompositeSlater_iff.2 (by rw [hdom_eq]; exact hasLinearCompositeSlater_iff.1 hsl)
  have hD_χ : ∀ y z : E, h_χ y ≠ ⊤ → h_χ z ≠ ⊤ → ‖y - z‖ ≤ D := fun y z hy hz ↦
    hD y z ((hdom_iff y).1 hy) ((hdom_iff z).1 hz)
  have hx₀_χ : h_χ x₀ ≠ ⊤ := (hdom_iff x₀).2 hx₀
  obtain ⟨lamStar, ⟨hlamStar_eq, hlamStar_min⟩, _⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hdom_bdd hsl 0
  have hlamStar_norm : ∀ w : F,
      linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖w‖ := fun w hw ↦ by
    simpa only [zero_sub, norm_neg] using hlamStar_min w hw
  obtain ⟨lamStar_χ, ⟨hlamStar_χ_eq, hlamStar_χ_min⟩, γ_d, α, hγ_d_pos, hα_pos, _, _, x, tx, nu,
      lam, tnu, k, _, _, _, hpref, hk_lt, _, hsol_χ, hbound⟩ :=
    fastInexactAlm_total_complexity hh_χ hf_conv_χ hf_lip_χ hLf_χ_pos hA hbdd_χ hsl_χ hD1 hD_χ
      hx₀_χ hε_χ_pos hε_χ_le
  have hrescale := linearCompositeDual_ifalmRescale hh hf_lip.continuous hdom_bdd hsl hχ_pos
    lamStar hlamStar_eq
  have hnorm_le : ‖lamStar_χ‖ ≤ ‖lamStar‖ := by
    calc ‖lamStar_χ‖ ≤ ‖χ • lamStar‖ := hlamStar_χ_min (χ • lamStar) hrescale.1
      _ = χ * ‖lamStar‖ := by rw [norm_smul, Real.norm_of_nonneg hχ_pos.le]
      _ ≤ 1 * ‖lamStar‖ := mul_le_mul_of_nonneg_right hχ_le1 (norm_nonneg _)
      _ = ‖lamStar‖ := one_mul _
  exact ⟨lamStar_χ, lamStar, ⟨hlamStar_eq, hlamStar_norm⟩, ⟨hlamStar_χ_eq, hlamStar_χ_min⟩,
    hnorm_le, γ_d, α, hγ_d_pos, hα_pos, x, tx, nu, lam, tnu, k, hpref, hk_lt,
    isEpsPrimalDualSol_of_ifalmRescale hh hχ_pos hχ_le1 hsol_χ, hbound⟩

end RescalingRemark

end Papers.arxiv_2602_17878

end
