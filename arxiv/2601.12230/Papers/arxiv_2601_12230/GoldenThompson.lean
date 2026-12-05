module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LiebConcavity
public import Papers.arxiv_2601_12230.ChannelSetup

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Functional Calculus Order, Exponential Bounds, and Golden–Thompson Inequality

This module formalizes Appendix A and the Golden–Thompson trace inequality for `arXiv:2601.12230v1`:

- Spectral comparison `cfc_le_cfc_of_le_on_spectrum` (Lemma 2)
- Scalar and matrix exponential bounds (`exp_neg_mul_le_one_sub_one_sub_exp_neg_mul`,
  `exp_neg_smul_le_one_sub_of_posSemidef_le_one`, Claim A;
  `mul_one_sub_le_one_sub_exp_neg`, Claim B)
- Golden–Thompson trace inequality `re_trace_exp_add_le_re_trace_exp_mul_exp` via Lieb concavity.

## Main declarations

- `Papers.arxiv_2601_12230.cfc_le_cfc_of_le_on_spectrum`,
  `Papers.arxiv_2601_12230.spectrum_subset_Icc_of_posSemidef_le_one`,
  `Papers.arxiv_2601_12230.exp_neg_mul_le_one_sub_one_sub_exp_neg_mul`,
  `Papers.arxiv_2601_12230.exp_neg_smul_le_one_sub_of_posSemidef_le_one`,
  `Papers.arxiv_2601_12230.mul_one_sub_le_one_sub_exp_neg`,
  `Papers.arxiv_2601_12230.re_trace_exp_add_le_re_trace_exp_mul_exp`
-/

public section

noncomputable section

open Filter Matrix NormedSpace Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### Appendix A.1 & A.2: Functional Calculus Order, Exponential Bounds, and Golden–Thompson -/

section AppendixBounds

variable {d : Type*} [Fintype d]

theorem re_trace_mul_nonneg_of_posSemidef {P Q : Matrix d d ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ RCLike.re (P * Q).trace := by
  classical
  rw [show P * Q = cfc (fun x : ℝ ↦ x) P * cfc (fun x : ℝ ↦ x) Q by
    rw [cfc_id' ℝ P hP.isHermitian.isSelfAdjoint, cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint],
    IsHermitian.re_trace_cfc_mul_cfc hP.isHermitian hQ.isHermitian]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hP.eigenvalues_nonneg i) (hQ.eigenvalues_nonneg j)) (sq_nonneg _)

variable [DecidableEq d]

/-- **Lemma 2**: if `g x ≤ f x` for all `x ∈ D` where `D ⊆ ℝ` contains
the real spectrum of a Hermitian matrix `A`, then `cfc g A ≤ cfc f A` in the Loewner order. -/
theorem cfc_le_cfc_of_le_on_spectrum {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} {D : Set ℝ} (hD : spectrum ℝ A ⊆ D) (hfg : ∀ x ∈ D, g x ≤ f x) :
    cfc g A ≤ cfc f A := by
  have hfin := A.finite_real_spectrum
  rw [← sub_nonneg, ← cfc_sub f g A (hfin.continuousOn f) (hfin.continuousOn g),
    cfc_nonneg_iff (fun x ↦ f x - g x) A (hfin.continuousOn _) hA.isSelfAdjoint]
  exact fun x hx ↦ sub_nonneg.mpr (hfg x (hD hx))

/-- If `A : Matrix d d ℂ` is positive semidefinite and `A ≤ 1`, then its real spectrum lies in
`Set.Icc 0 1`. -/
theorem spectrum_subset_Icc_of_posSemidef_le_one {A : Matrix d d ℂ}
    (hA0 : A.PosSemidef) (hA1 : A ≤ 1) :
    spectrum ℝ A ⊆ Set.Icc 0 1 := by
  rw [hA0.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  refine ⟨hA0.eigenvalues_nonneg i, ?_⟩
  have h1A : (1 - A).PosSemidef := Matrix.le_iff.mp hA1
  set u := hA0.isHermitian.eigenvectorBasis i
  have hu := h1A.re_dotProduct_nonneg u.ofLp
  have h1 : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hnorm : ⟪u, u⟫_ℂ = 1 := hA0.isHermitian.eigenvectorBasis.inner_eq_one i
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hnorm
  rw [sub_mulVec, one_mulVec, hA0.isHermitian.mulVec_eigenvectorBasis, dotProduct_sub,
    dotProduct_smul, h1, map_sub, RCLike.smul_re, RCLike.one_re, mul_one, sub_nonneg] at hu
  exact hu

/-- **Claim A, scalar inequality (`\label{claim:A}`, `\eqref{eq:appe:nontrivial_1}`)**: for
`0 ≤ ε` and `z ∈ [0, 1]`, $\exp(-\varepsilon z) \le 1 - (1 - \exp(-\varepsilon)) z$. -/
theorem exp_neg_mul_le_one_sub_one_sub_exp_neg_mul {ε z : ℝ}
    (hε : 0 ≤ ε) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (-ε * z) ≤ 1 - (1 - Real.exp (-ε)) * z := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t * z) - (1 - (1 - Real.exp (-t)) * z)
  let f' : ℝ → ℝ := fun t ↦ -z * Real.exp (-t * z) + z * Real.exp (-t)
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) ε),
      HasDerivWithinAt f (f' t) (interior (Set.Icc 0 ε)) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * z)) (-z * Real.exp (-t * z)) t := by
      convert ((hasDerivAt_neg t).mul_const z).exp using 1
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - (1 - Real.exp (-s)) * z) (-z * Real.exp (-t)) t := by
      convert (((((hasDerivAt_neg t).exp).const_sub (1 : ℝ)).mul_const z).const_sub (1 : ℝ))
        using 1
      ring
    convert (hd1.sub hd2).hasDerivWithinAt using 1
    dsimp [f']
    ring
  have hf'_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) ε), f' t ≤ 0 := by
    intro t ht
    have ht' := interior_subset ht
    have hle : -t ≤ -t * z := by nlinarith [ht'.1, hz1]
    have hexp : Real.exp (-t) ≤ Real.exp (-t * z) := Real.exp_le_exp.mpr hle
    dsimp [f']
    nlinarith [hz0, hexp]
  have hcont : ContinuousOn f (Set.Icc 0 ε) := by dsimp [f]; fun_prop
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 ε) hcont hderiv hf'_nonpos
  have hle0 := hanti (Set.left_mem_Icc.mpr hε) (Set.right_mem_Icc.mpr hε) hε
  dsimp [f] at hle0
  rw [neg_zero, zero_mul, Real.exp_zero] at hle0
  linarith

/-- **Claim A, matrix inequality (`\label{claim:A}`, `\eqref{eq:appe:nontrivial_1}`)**: for `0 ≤ ε`
and `0 ≤ A ≤ 1`, $\exp(-\varepsilon A) \preceq I - (1 - e^{-\varepsilon}) A$. -/
theorem exp_neg_smul_le_one_sub_of_posSemidef_le_one {A : Matrix d d ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hA0 : A.PosSemidef) (hA1 : A ≤ 1) :
    NormedSpace.exp (-(ε • A)) ≤ 1 - (1 - Real.exp (-ε)) • A := by
  have hA : A.IsHermitian := hA0.isHermitian
  have hfin := A.finite_real_spectrum
  have hneg : (-(ε • A)).IsHermitian := (hA.smul (IsSelfAdjoint.all ε)).neg
  have hlhs : NormedSpace.exp (-(ε • A)) = cfc (fun z : ℝ ↦ Real.exp (-ε * z)) A := by
    rw [← hneg.cfc_exp, ← neg_smul,
      ← cfc_comp_smul (-ε) Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint]
    rfl
  have hrhs : (1 : Matrix d d ℂ) - (1 - Real.exp (-ε)) • A =
      cfc (fun z : ℝ ↦ 1 - (1 - Real.exp (-ε)) * z) A := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun z : ℝ ↦ (1 - Real.exp (-ε)) * z) A
        (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const (1 : ℝ) A, map_one,
      cfc_const_mul (1 - Real.exp (-ε)) (fun z : ℝ ↦ z) A (hfin.continuousOn _),
      cfc_id' ℝ A hA.isSelfAdjoint]
  rw [hlhs, hrhs]
  exact cfc_le_cfc_of_le_on_spectrum hA (spectrum_subset_Icc_of_posSemidef_le_one hA0 hA1)
    fun z hz ↦ exp_neg_mul_le_one_sub_one_sub_exp_neg_mul hε hz.1 hz.2

/-- **Claim B (`\label{claim:B}`, `\eqref{eq:appe:nontrivial_2}`)**: for `0 ≤ ε ≤ 1 / 2`,
$\varepsilon(1 - \varepsilon) \le 1 - e^{-\varepsilon}$. -/
theorem mul_one_sub_le_one_sub_exp_neg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ε * (1 - ε) ≤ 1 - Real.exp (-ε) := by
  let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - t * (1 - t)
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + 2 * t
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) ε),
      HasDerivWithinAt g (g' t) (interior (Set.Icc 0 ε)) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 * (1 - t) + t * (0 - 1)) t :=
      (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
    convert (hd1.sub hd2).hasDerivWithinAt using 1
    dsimp [g']
    ring
  have hg'_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) ε), 0 ≤ g' t := by
    intro t ht
    have ht' := interior_subset ht
    have ht1 : t ≤ 1 / 2 := ht'.2.trans hε1
    have hexp := Real.add_one_le_exp (-t)
    dsimp [g']
    linarith [ht'.1, ht1]
  have hcont : ContinuousOn g (Set.Icc 0 ε) := by
    dsimp [g]
    fun_prop
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ε) hcont hderiv hg'_nonneg
  have h0le := hmono (Set.left_mem_Icc.mpr hε0) (Set.right_mem_Icc.mpr hε0) hε0
  dsimp [g] at h0le
  rw [neg_zero, Real.exp_zero] at h0le
  linarith

/-! #### Golden–Thompson Inequality via Lieb's Concavity Theorem -/

private lemma cfc_log_smul_posDef {X : Matrix d d ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • X) = cfc Real.log X + Real.log c • (1 : Matrix d d ℂ) := by
  have hfin := X.finite_real_spectrum
  rw [← cfc_comp_smul c Real.log X ((X.finite_real_spectrum.image _).continuousOn _)
      hX.isHermitian.isSelfAdjoint]
  have hcongr : cfc (fun x : ℝ ↦ Real.log (c • x)) X =
      cfc (fun x : ℝ ↦ Real.log x + Real.log c) X := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    simp only [smul_eq_mul]
    rw [Real.log_mul hc.ne' (hX.eigenvalues_pos i).ne', add_comm]
  rw [hcongr, cfc_add X Real.log (fun _ : ℝ ↦ Real.log c) (hfin.continuousOn _)
      (hfin.continuousOn _), cfc_const (Real.log c) X hX.isHermitian.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one]

private lemma re_trace_exp_add_cfc_log_smul (A : Matrix d d ℂ) {X : Matrix d d ℂ}
    (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    RCLike.re (NormedSpace.exp (A + cfc Real.log (c • X))).trace =
      c * RCLike.re (NormedSpace.exp (A + cfc Real.log X)).trace := by
  rw [cfc_log_smul_posDef hX hc, ← add_assoc]
  set K := A + cfc Real.log X
  have hcomm : Commute K (Real.log c • (1 : Matrix d d ℂ)) :=
    (Commute.one_right K).smul_right (Real.log c)
  have hsc : (Real.log c • (1 : Matrix d d ℂ)).IsHermitian :=
    isHermitian_one.smul (IsSelfAdjoint.all (Real.log c))
  rw [Matrix.exp_add_of_commute K (Real.log c • 1) hcomm, ← hsc.cfc_exp,
    ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Real.exp_log hc,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, trace_smul, RCLike.smul_re]

private lemma cfc_log_one_add_smul_eq_cfc {B : Matrix d d ℂ} (hB : B.IsHermitian) (s : ℝ) :
    cfc Real.log (1 + s • NormedSpace.exp B) =
      cfc (fun x : ℝ ↦ Real.log (1 + s * Real.exp x)) B := by
  have hfin := B.finite_real_spectrum
  have h1 : (1 : Matrix d d ℂ) + s • NormedSpace.exp B =
      cfc (fun x : ℝ ↦ 1 + s * Real.exp x) B := by
    rw [← hB.cfc_exp, cfc_add B (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ s * Real.exp x)
        (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const (1 : ℝ) B, map_one,
      cfc_const_mul s Real.exp B (hfin.continuousOn _)]
  rw [h1, ← cfc_comp' Real.log (fun x : ℝ ↦ 1 + s * Real.exp x) B
    ((hfin.image _).continuousOn _) (hfin.continuousOn _) hB.isSelfAdjoint]

private lemma cfc_log_one_add_smul_le_smul {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) :
    cfc Real.log (1 + s • NormedSpace.exp B) ≤ s • NormedSpace.exp B := by
  have hfin := B.finite_real_spectrum
  rw [cfc_log_one_add_smul_eq_cfc hB s, ← hB.cfc_exp,
    ← cfc_const_mul s Real.exp B (hfin.continuousOn _)]
  refine cfc_mono (fun x _ ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  have hpos : 0 < 1 + s * Real.exp x := by
    have := Real.exp_pos x
    positivity
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- **Golden–Thompson Inequality** (`\eqref{eq:appe:1}` in Appendix A.1): for any two Hermitian
matrices `A B : Matrix d d ℂ`,
$\mathrm{Re}\mathrm{Tr}(e^{A+B}) \le \mathrm{Re}\mathrm{Tr}(e^A e^B)$.
Proved from Lieb's concavity theorem (`Matrix.concaveOn_re_trace_exp_add_cfc_log`) and Klein's
inequality. -/
theorem re_trace_exp_add_le_re_trace_exp_mul_exp {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (A + B)).trace ≤
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
  set Y : Matrix d d ℂ := NormedSpace.exp B
  have hY : Y.PosDef := hB.posDef_exp
  let f : Matrix d d ℂ → ℝ := fun X ↦ RCLike.re (NormedSpace.exp (A + cfc Real.log X)).trace
  have hf1 : f 1 = RCLike.re (NormedSpace.exp A).trace := by
    simp [f, cfc_apply_one]
  have hfY : f Y = RCLike.re (NormedSpace.exp (A + B)).trace := by
    simp [f, Y, hB.cfc_log_exp]
  let H : ℝ → Matrix d d ℂ := fun s ↦ cfc Real.log (1 + s • Y)
  let σ : ℝ → Matrix d d ℂ := fun s ↦ NormedSpace.exp (A + H s)
  have hstep : ∀ s ∈ Set.Ioi (0 : ℝ), f Y ≤ RCLike.re (σ s * Y).trace := by
    intro s hs
    have hs' : 0 < s := hs
    have hs1 : 0 < 1 + s := by linarith
    set a : ℝ := (1 + s)⁻¹
    set b : ℝ := s * (1 + s)⁻¹
    have ha : 0 ≤ a := inv_nonneg.mpr hs1.le
    have hb : 0 ≤ b := mul_nonneg hs'.le ha
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [hs1.ne']
    have h1sY : (1 + s • Y).PosDef := PosDef.one.add (hY.smul hs')
    have hcomb : a • (1 : Matrix d d ℂ) + b • Y = (1 + s)⁻¹ • (1 + s • Y) := by
      dsimp [a, b]
      rw [smul_add, smul_smul, mul_comm (1 + s)⁻¹ s]
    have hconc := (concaveOn_re_trace_exp_add_cfc_log hA).2 PosDef.one hY ha hb hab
    change a * f 1 + b * f Y ≤ f (a • 1 + b • Y) at hconc
    have hscale : f ((1 + s)⁻¹ • (1 + s • Y)) = (1 + s)⁻¹ * f (1 + s • Y) :=
      re_trace_exp_add_cfc_log_smul A h1sY (inv_pos.mpr hs1)
    rw [hcomb, hscale] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hs1.le
    have hmul_lhs : (1 + s) * (a * f 1 + b * f Y) = f 1 + s * f Y := by
      dsimp [a, b]
      field_simp [hs1.ne']
    have hmul_rhs : (1 + s) * ((1 + s)⁻¹ * f (1 + s • Y)) = f (1 + s • Y) := by
      field_simp [hs1.ne']
    rw [hmul_lhs, hmul_rhs] at hmul
    have hHs : (H s).IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (1 + s • Y))
    have hAHs : (A + H s).IsHermitian := hA.add hHs
    have hklein := (hAHs.posDef_exp).posSemidef.re_trace_sub_trace_le_relativeEntropy
      hA.posDef_exp.posSemidef
    rw [relativeEntropy_of_posDef hA.posDef_exp, EReal.coe_le_coe_iff, map_sub,
      hAHs.cfc_log_exp, hA.cfc_log_exp, add_sub_cancel_left] at hklein
    change f (1 + s • Y) - RCLike.re (NormedSpace.exp A).trace ≤
      RCLike.re (σ s * H s).trace at hklein
    rw [← hf1] at hklein
    have hle_sY : RCLike.re (σ s * H s).trace ≤ s * RCLike.re (σ s * Y).trace := by
      have hdiff : (s • Y - H s).PosSemidef :=
        Matrix.le_iff.mp (cfc_log_one_add_smul_le_smul hB hs'.le)
      have hnn := re_trace_mul_nonneg_of_posSemidef (hAHs.posDef_exp).posSemidef hdiff
      rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, map_sub, RCLike.smul_re] at hnn
      linarith
    have hsfY : s * f Y ≤ s * RCLike.re (σ s * Y).trace := by linarith
    exact le_of_mul_le_mul_left hsfY hs'
  have hH_lim : Tendsto H (𝓝 0) (𝓝 0) := by
    have hH_eq : H = fun s : ℝ ↦ cfc (fun x : ℝ ↦ Real.log (1 + s * Real.exp x)) B :=
      funext (cfc_log_one_add_smul_eq_cfc hB)
    rw [hH_eq, show (0 : Matrix d d ℂ) = cfc (fun _ : ℝ ↦ (0 : ℝ)) B by
      rw [cfc_const 0 B hB.isSelfAdjoint, map_zero]]
    refine TauCeti.tendsto_matrix_cfc_fun (fun t ↦ ?_) B
    have hcont : ContinuousAt (fun s : ℝ ↦ Real.log (1 + s * Real.exp t)) 0 := by
      refine ContinuousAt.log (by fun_prop) ?_
      simp
    simpa using hcont.tendsto
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℝ (Matrix d d ℂ)
  have hexp_cont : Continuous (NormedSpace.exp : Matrix d d ℂ → Matrix d d ℂ) :=
    NormedSpace.exp_continuous
  have hσ_lim : Tendsto (fun s : ℝ ↦ RCLike.re (σ s * Y).trace) (𝓝 0)
      (𝓝 (RCLike.re (NormedSpace.exp A * Y).trace)) := by
    have hA_H : Tendsto (fun s : ℝ ↦ A + H s) (𝓝 0) (𝓝 A) := by
      simpa using tendsto_const_nhds.add hH_lim
    have hσ : Tendsto σ (𝓝 0) (𝓝 (NormedSpace.exp A)) :=
      (hexp_cont.tendsto A).comp hA_H
    have hmul : Tendsto (fun s : ℝ ↦ σ s * Y) (𝓝 0) (𝓝 (NormedSpace.exp A * Y)) :=
      hσ.mul tendsto_const_nhds
    have htr_cont : Continuous (fun M : Matrix d d ℂ ↦ RCLike.re M.trace) := by fun_prop
    exact (htr_cont.tendsto _).comp hmul
  rw [← hfY]
  exact ge_of_tendsto (hσ_lim.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hstep)

end AppendixBounds

end Papers.arxiv_2601_12230
