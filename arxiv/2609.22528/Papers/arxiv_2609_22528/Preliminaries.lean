module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Ruchi, Lalit Kumar Vashisht, "Nagy
   and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames", arXiv:2609.22528v2,
   https://arxiv.org/abs/2609.22528v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GeneralizedFrame.DualCascade
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Preliminaries on Hilbert–Schmidt Frames, Rank-One Operators, and Auxiliary Inequalities

Formalizes Section 2 (`\label{sec2}`) of Jyoti, Ruchi, and Lalit Kumar Vashisht,
*Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames* (`arXiv:2609.22528`).

## Main declarations

- Rank-one Hilbert–Schmidt operators and properties $(i)$–$(v)$: `rankOneHS`,
  `toContinuousLinearMap_rankOneHS_apply`, `opNorm_toContinuousLinearMap_rankOneHS`,
  `norm_rankOneHS`, `adjoint_toContinuousLinearMap_rankOneHS`,
  `operatorTrace_toContinuousLinearMap_rankOneHS`, `inner_rankOneHS`,
  `comp_toContinuousLinearMap_rankOneHS`, `comp_left_toContinuousLinearMap_rankOneHS`,
  `comp_right_toContinuousLinearMap_rankOneHS`.
- Hilbert–Schmidt frames, Bessel sequences, operators, and duals:
  `IsHSBesselWithBound`, `IsHSBessel`, `IsHSFrameWithBounds`, `IsHSFrame`, `IsParsevalHSFrame`,
  `hsPreFrameOp`, `hsAnalysisOp`, `hsFrameOp`, `opNorm_hsPreFrameOp_eq_hsAnalysisOp`,
  `IsHSBesselWithBound.opNorm_hsAnalysisOp_le`, `IsHSBesselWithBound.opNorm_hsPreFrameOp_le`,
  `isPositive_hsFrameOp`, `isHSFrame_iff_isUnit_hsFrameOp`, `IsHSFrame.isUnit_hsFrameOp`,
  `IsHSFrame.hasSum_decomposition_right`, `IsHSFrame.hasSum_decomposition_left`,
  `IsDualHSFrame`, `canonicalDualHSFrame`.
- Auxiliary inequalities and Retherford stability predicates:
  `young_ineq`, `mul_le_eps_sq_add`, `rpow_mul_rpow_le_weighted`,
  `IsPollardHildingStableSeq`, `IsNagyStableSeq`.

## Source correspondence

From `LalitKV.tex` (`arXiv:2609.22528`):

- Section 2 (`\label{sec2}`, lines 93–116): Hilbert–Schmidt trace/norm/inner-product identities
  (`TauCeti.HilbertSchmidtOp.sq_norm_eq_tsum`, `TauCeti.HilbertSchmidtOp.inner_eq_tsum`,
  `ContinuousLinearMap.operatorTrace_adjoint_comp`) and rank-one tensor operator $x \otimes y$ on
  $\mathcal{K}$ with properties $(i)$–$(v)$ (`rankOneHS` and associated lemmas).
- Definition 2.1 (`\label{eq3.2mf}`, lines 120–128): Hilbert–Schmidt frames, Parseval HS-frames,
  and HS-Bessel sequences (`IsHSFrameWithBounds`, `IsHSFrame`, `IsParsevalHSFrame`,
  `IsHSBesselWithBound`, `IsHSBessel`).
- Lines 129–145 (`\label{fo}`): pre-frame operator $\mathcal{T}_G$ (`hsPreFrameOp`), analysis
  operator $\mathcal{T}_G^*$ (`hsAnalysisOp`), frame operator $\mathcal{S}_G$ (`hsFrameOp`),
  norm bounds (`opNorm_hsPreFrameOp_eq_hsAnalysisOp`, `IsHSBesselWithBound.opNorm_hsAnalysisOp_le`,
  `IsHSBesselWithBound.opNorm_hsPreFrameOp_le`), positivity/invertibility (`isPositive_hsFrameOp`,
  `isHSFrame_iff_isUnit_hsFrameOp`), and reconstruction formulas
  (`IsHSFrame.hasSum_decomposition_right`, `IsHSFrame.hasSum_decomposition_left`).
- Definition 2.2 (lines 147–153): dual HS-frames (`IsDualHSFrame` via
  `InnerProductSpace.IsDualGFramePair`) and canonical dual HS-frame (`canonicalDualHSFrame`,
  `IsHSFrameWithBounds.canonicalDualHSFrame`, `IsHSFrame.isDualHSFrame_canonicalDualHSFrame`).
- Lemma 2.3 (`\label{L1}`, lines 157–167): Casazza–Christensen Banach-space invertibility lemma
  (reused from `PaperLib.Analysis.NormedSpace.CasazzaChristensen`).
- Theorem 2.4 (`\label{Young,y2}`, lines 169–177): Young's inequality (`young_ineq`) and its
  $\epsilon$-quadratic form (`mul_le_eps_sq_add`).
- Theorem 2.5 (`\label{Theorem 2.8}`, lines 179–187): Hilding's power-sum inequality (reused
  from `PaperLib.Analysis.GeneralizedFrame.Perturbation`,
  `Real.rpow_add_rpow_le_hildingPowerConst`).
- Definition 2.6 (lines 191–210): Retherford's Pollard–Hilding (`IsPollardHildingStableSeq`) and
  Nagy (`IsNagyStableSeq`) sequence stability conditions.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace TauCeti
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2609_22528

/-! ### Rank-one Hilbert–Schmidt operators -/

section RankOne

variable {𝕜 K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- The rank-one Hilbert–Schmidt operator $(x \otimes y)(u) = \langle u, y \rangle x$ on $K$,
realized as `TauCeti.HilbertSchmidtOp.rankOne y x` (since Mathlib's `⟪y, u⟫_𝕜` is linear in $u$ and
conjugate-linear in $y$). -/
@[expose] noncomputable def rankOneHS (x y : K) : TauCeti.HilbertSchmidtOp 𝕜 K K :=
  TauCeti.HilbertSchmidtOp.rankOne y x

/-- Definitional formula for `rankOneHS`. -/
theorem rankOneHS_def (x y : K) :
    rankOneHS (𝕜 := 𝕜) x y = TauCeti.HilbertSchmidtOp.rankOne y x := rfl

/-- Pointwise evaluation `(x ⊗ y) u = ⟪y, u⟫_𝕜 • x`. -/
@[simp, grind =] theorem toContinuousLinearMap_rankOneHS_apply (x y u : K) :
    (rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap u = ⟪y, u⟫_𝕜 • x := by
  simp [rankOneHS_def]

/-- Operator norm `‖x ⊗ y‖ = ‖x‖ * ‖y‖`. -/
@[simp] theorem opNorm_toContinuousLinearMap_rankOneHS (x y : K) :
    ‖(rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap‖ = ‖x‖ * ‖y‖ := by
  rw [rankOneHS_def, HilbertSchmidtOp.toContinuousLinearMap_rankOne, norm_smulRight_apply,
    innerSL_apply_norm, mul_comm]

/-- Hilbert–Schmidt norm `‖x ⊗ y‖₂ = ‖x‖ * ‖y‖`. -/
@[simp] theorem norm_rankOneHS (x y : K) :
    ‖rankOneHS (𝕜 := 𝕜) x y‖ = ‖x‖ * ‖y‖ := by
  rw [rankOneHS_def, HilbertSchmidtOp.norm_rankOne, mul_comm]

/-- Adjoint of a rank-one Hilbert–Schmidt operator `(x ⊗ y)* = y ⊗ x`. -/
theorem adjoint_toContinuousLinearMap_rankOneHS (x y : K) :
    ContinuousLinearMap.adjoint (rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap =
      (rankOneHS (𝕜 := 𝕜) y x).toContinuousLinearMap := by
  ext u
  rw [rankOneHS_def, rankOneHS_def, HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    ← InnerProductSpace.rankOne_def, InnerProductSpace.adjoint_rankOne,
    InnerProductSpace.rankOne_def]

/-- Canonical operator trace `trace(x ⊗ y) = ⟪y, x⟫_𝕜` of a rank-one operator. -/
theorem operatorTrace_toContinuousLinearMap_rankOneHS (x y : K) :
    (rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap.operatorTrace = ⟪y, x⟫_𝕜 := by
  by_cases hy : y = 0
  · subst hy
    have h0 : (rankOneHS (𝕜 := 𝕜) x 0).toContinuousLinearMap = 0 := by ext u; simp
    rw [h0, ContinuousLinearMap.operatorTrace_zero, inner_zero_left]
  · set e : K := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
    have he : ⟪e, e⟫_𝕜 = 1 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal]
      have hn : (‖y‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
      push_cast; field_simp [hn]
    have hadj : ContinuousLinearMap.adjoint (rankOneHS (𝕜 := 𝕜) e x).toContinuousLinearMap ∘L
        (rankOneHS (𝕜 := 𝕜) e y).toContinuousLinearMap =
        (rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap := by
      ext u
      simp only [ContinuousLinearMap.comp_apply, adjoint_toContinuousLinearMap_rankOneHS,
        toContinuousLinearMap_rankOneHS_apply, inner_smul_right, he, mul_one]
    rw [← hadj, ContinuousLinearMap.operatorTrace_adjoint_comp,
      ← HilbertSchmidtOp.inner_def, rankOneHS_def, rankOneHS_def,
      HilbertSchmidtOp.inner_rankOne, he, mul_one]

/-- Hilbert–Schmidt inner product `⟪x ⊗ y, u ⊗ v⟫_HS = ⟪v, y⟫_𝕜 * ⟪x, u⟫_𝕜` (conjugate-linear in
the first slot and linear in the second slot, matching `trace((x ⊗ y)* (u ⊗ v))`). -/
theorem inner_rankOneHS (x y u v : K) :
    ⟪rankOneHS (𝕜 := 𝕜) x y, rankOneHS (𝕜 := 𝕜) u v⟫_𝕜 = ⟪v, y⟫_𝕜 * ⟪x, u⟫_𝕜 := by
  rw [rankOneHS_def, rankOneHS_def, HilbertSchmidtOp.inner_rankOne]

/-- Composition of two rank-one operators `(x ⊗ y) ∘ (u ⊗ v) = ⟪y, u⟫_𝕜 • (x ⊗ v)`. -/
theorem comp_toContinuousLinearMap_rankOneHS (x y u v : K) :
    (rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap.comp
      (rankOneHS (𝕜 := 𝕜) u v).toContinuousLinearMap =
      ⟪y, u⟫_𝕜 • (rankOneHS (𝕜 := 𝕜) x v).toContinuousLinearMap := by
  ext w
  simp [smul_smul, mul_comm]

/-- Left composition of a bounded operator with a rank-one operator: `U ∘ (x ⊗ y) = (U x) ⊗ y`. -/
theorem comp_left_toContinuousLinearMap_rankOneHS (U : K →L[𝕜] K) (x y : K) :
    U.comp (rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap =
      (rankOneHS (𝕜 := 𝕜) (U x) y).toContinuousLinearMap := by
  ext w
  simp

/-- Right composition of a rank-one operator with a bounded operator: `(x ⊗ y) ∘ U = x ⊗ (U* y)`.
-/
theorem comp_right_toContinuousLinearMap_rankOneHS (U : K →L[𝕜] K) (x y : K) :
    (rankOneHS (𝕜 := 𝕜) x y).toContinuousLinearMap.comp U =
      (rankOneHS (𝕜 := 𝕜) x (ContinuousLinearMap.adjoint U y)).toContinuousLinearMap := by
  ext w
  simp [ContinuousLinearMap.adjoint_inner_left]

end RankOne

/-! ### Hilbert–Schmidt frames, Bessel sequences, operators, and duals -/

section HSFramesBasic

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A B : ℝ}

/-- A family `G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K` is an HS-Bessel sequence with bound
`B` if `0 ≤ B` and `∑' i, ‖G i x‖ ^ 2 ≤ B * ‖x‖ ^ 2` for every `x : H`. -/
abbrev IsHSBesselWithBound (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (B : ℝ) : Prop :=
  InnerProductSpace.IsGBesselWithBound (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G B

/-- Definitional equation for `IsHSBesselWithBound`. -/
theorem isHSBesselWithBound_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (B : ℝ) :
    IsHSBesselWithBound G B =
      InnerProductSpace.IsGBesselWithBound (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G B :=
  rfl

/-- Characterization of `IsHSBesselWithBound`. -/
theorem isHSBesselWithBound_iff :
    IsHSBesselWithBound G B ↔
      0 ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖G i x‖ ^ 2) ∧ (∑' i, ‖G i x‖ ^ 2) ≤ B * ‖x‖ ^ 2 :=
  InnerProductSpace.isGBesselWithBound_iff

/-- A family `G` is an HS-Bessel sequence if it admits some HS-Bessel bound `B`. -/
abbrev IsHSBessel (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) : Prop :=
  InnerProductSpace.IsGBessel (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G

/-- Definitional equation for `IsHSBessel`. -/
theorem isHSBessel_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    IsHSBessel G =
      InnerProductSpace.IsGBessel (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G :=
  rfl

/-- Characterization of `IsHSBessel`. -/
theorem isHSBessel_iff :
    IsHSBessel G ↔ ∃ B, IsHSBesselWithBound G B :=
  InnerProductSpace.isGBessel_iff

/-- A family `G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K` is an HS-frame for `H` with
respect to `K` with frame bounds `A, B > 0` if
`A * ‖x‖ ^ 2 ≤ ∑' i, ‖G i x‖ ^ 2 ≤ B * ‖x‖ ^ 2` for every `x : H`. -/
abbrev IsHSFrameWithBounds (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (A B : ℝ) : Prop :=
  InnerProductSpace.IsGFrameWithBounds (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G A B

/-- Definitional equation for `IsHSFrameWithBounds`. -/
theorem isHSFrameWithBounds_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (A B : ℝ) :
    IsHSFrameWithBounds G A B =
      InnerProductSpace.IsGFrameWithBounds
        (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G A B :=
  rfl

/-- Characterization of `IsHSFrameWithBounds`. -/
theorem isHSFrameWithBounds_iff :
    IsHSFrameWithBounds G A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x : H, Summable (fun i ↦ ‖G i x‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' i, ‖G i x‖ ^ 2) ∧ (∑' i, ‖G i x‖ ^ 2) ≤ B * ‖x‖ ^ 2 :=
  InnerProductSpace.isGFrameWithBounds_iff

/-- Positivity of the lower HS-frame bound `A`. -/
theorem IsHSFrameWithBounds.lower_pos (hG : IsHSFrameWithBounds G A B) : 0 < A :=
  InnerProductSpace.IsGFrameWithBounds.lower_pos hG

/-- Ordering `A ≤ B` between the lower and upper HS-frame bounds. -/
theorem IsHSFrameWithBounds.le (hG : IsHSFrameWithBounds G A B) : A ≤ B :=
  InnerProductSpace.IsGFrameWithBounds.le hG

/-- Positivity of the upper HS-frame bound `B`. -/
theorem IsHSFrameWithBounds.upper_pos (hG : IsHSFrameWithBounds G A B) : 0 < B :=
  InnerProductSpace.IsGFrameWithBounds.upper_pos hG

/-- Every `(A, B)`-HS-frame is a `B`-HS-Bessel sequence. -/
theorem IsHSFrameWithBounds.isHSBesselWithBound (hG : IsHSFrameWithBounds G A B) :
    IsHSBesselWithBound G B :=
  InnerProductSpace.IsGFrameWithBounds.isGBesselWithBound hG

/-- A family `G` is an HS-frame for `H` with respect to `K` if it admits positive frame bounds. -/
abbrev IsHSFrame (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) : Prop :=
  InnerProductSpace.IsGFrame (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G

/-- Definitional equation for `IsHSFrame`. -/
theorem isHSFrame_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    IsHSFrame G =
      InnerProductSpace.IsGFrame (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G :=
  rfl

/-- Characterization of `IsHSFrame`. -/
theorem isHSFrame_iff :
    IsHSFrame G ↔ ∃ A B, IsHSFrameWithBounds G A B :=
  InnerProductSpace.isGFrame_iff

/-- Every `(A, B)`-HS-frame is an HS-frame. -/
theorem IsHSFrameWithBounds.isHSFrame (hG : IsHSFrameWithBounds G A B) : IsHSFrame G :=
  InnerProductSpace.IsGFrameWithBounds.isGFrame hG

/-- A Parseval HS-frame is an HS-frame with bounds `A = B = 1`. -/
abbrev IsParsevalHSFrame (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) : Prop :=
  InnerProductSpace.IsParsevalGFrame (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G

/-- Definitional equation for `IsParsevalHSFrame`. -/
theorem isParsevalHSFrame_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    IsParsevalHSFrame G =
      InnerProductSpace.IsParsevalGFrame (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G :=
  rfl

/-- Characterization of `IsParsevalHSFrame`. -/
theorem isParsevalHSFrame_iff :
    IsParsevalHSFrame G ↔ IsHSFrameWithBounds G 1 1 :=
  InnerProductSpace.isParsevalGFrame_iff

/-- The analysis operator `𝒯_G* : H →L[𝕜] lp (fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) 2`
sending `x` to `i ↦ G i x`. -/
noncomputable abbrev hsAnalysisOp (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    H →L[𝕜] lp (fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) 2 :=
  InnerProductSpace.gAnalysisCLM G

/-- Definitional equation for `hsAnalysisOp`. -/
theorem hsAnalysisOp_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    hsAnalysisOp G = InnerProductSpace.gAnalysisCLM G := rfl

/-- Pointwise evaluation of `hsAnalysisOp` for an HS-Bessel family. -/
theorem hsAnalysisOp_apply (hG : IsHSBessel G) (x : H) (i : ι) :
    (hsAnalysisOp G x : ∀ _ : ι, TauCeti.HilbertSchmidtOp 𝕜 K K) i = G i x :=
  InnerProductSpace.gAnalysisCLM_apply hG x i

/-- Operator norm bound `‖hsAnalysisOp G‖ ≤ √B` for a `B`-HS-Bessel sequence `G`. -/
theorem IsHSBesselWithBound.opNorm_hsAnalysisOp_le (hG : IsHSBesselWithBound G B) :
    ‖hsAnalysisOp G‖ ≤ Real.sqrt B :=
  InnerProductSpace.IsGBesselWithBound.opNorm_gAnalysisCLM_le hG

end HSFramesBasic

section HSFramesComplete

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G Gtilde : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A B : ℝ}

/-- The pre-frame (synthesis) operator
`𝒯_G : lp (fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) 2 →L[𝕜] H`, sending `{A_i}` to
`∑' i, (G i).adjoint (A i)`. -/
noncomputable abbrev hsPreFrameOp (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    lp (fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) 2 →L[𝕜] H :=
  InnerProductSpace.gSynthesisCLM G

/-- Definitional equation for `hsPreFrameOp`. -/
theorem hsPreFrameOp_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    hsPreFrameOp G = InnerProductSpace.gSynthesisCLM G := rfl

/-- Unconditional series representation `HasSum (fun i ↦ (G i).adjoint (A i)) (hsPreFrameOp G A)`
for an HS-Bessel family. -/
theorem hasSum_hsPreFrameOp (hG : IsHSBessel G)
    (A : lp (fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) 2) :
    HasSum (fun i ↦ (G i).adjoint (A i)) (hsPreFrameOp G A) :=
  InnerProductSpace.hasSum_gSynthesisCLM hG A

/-- Norm equality `‖hsPreFrameOp G‖ = ‖hsAnalysisOp G‖`. -/
theorem opNorm_hsPreFrameOp_eq_hsAnalysisOp
    (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    ‖hsPreFrameOp G‖ = ‖hsAnalysisOp G‖ := by
  rw [hsPreFrameOp_def, InnerProductSpace.gSynthesisCLM_def, hsAnalysisOp_def,
    LinearIsometryEquiv.norm_map]

/-- Operator norm bound `‖hsPreFrameOp G‖ ≤ √B` for a `B`-HS-Bessel sequence `G`. -/
theorem IsHSBesselWithBound.opNorm_hsPreFrameOp_le (hG : IsHSBesselWithBound G B) :
    ‖hsPreFrameOp G‖ ≤ Real.sqrt B :=
  InnerProductSpace.IsGBesselWithBound.opNorm_gSynthesisCLM_le hG

/-- The HS-frame operator `𝒮_G = 𝒯_G ∘L 𝒯_G* : H →L[𝕜] H`, sending `x` to
`∑' i, (G i).adjoint (G i x)`. -/
noncomputable abbrev hsFrameOp (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) : H →L[𝕜] H :=
  InnerProductSpace.gFrameCLM G

/-- Definitional equation for `hsFrameOp`. -/
theorem hsFrameOp_def (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    hsFrameOp G = InnerProductSpace.gFrameCLM G := rfl

/-- Composition identity `hsFrameOp G = (hsPreFrameOp G).comp (hsAnalysisOp G)`. -/
theorem hsFrameOp_eq_comp (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    hsFrameOp G = (hsPreFrameOp G).comp (hsAnalysisOp G) :=
  InnerProductSpace.gFrameCLM_def G

/-- Factorization `hsFrameOp G x = hsPreFrameOp G (hsAnalysisOp G x)`. -/
theorem hsFrameOp_apply (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (x : H) :
    hsFrameOp G x = hsPreFrameOp G (hsAnalysisOp G x) :=
  InnerProductSpace.gFrameCLM_apply G x

/-- Unconditional series representation `HasSum (fun i ↦ (G i).adjoint (G i x)) (hsFrameOp G x)`
for an HS-Bessel family. -/
theorem hasSum_hsFrameOp (hG : IsHSBessel G) (x : H) :
    HasSum (fun i ↦ (G i).adjoint (G i x)) (hsFrameOp G x) :=
  InnerProductSpace.hasSum_gFrameCLM hG x

/-- Positivity of the HS-frame operator `hsFrameOp G`. -/
theorem isPositive_hsFrameOp (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    (hsFrameOp G).IsPositive :=
  InnerProductSpace.isPositive_gFrameCLM G

/-- A family `G` is an HS-frame if and only if its HS-frame operator `hsFrameOp G` is a unit. -/
theorem isHSFrame_iff_isUnit_hsFrameOp :
    IsHSFrame G ↔ IsUnit (hsFrameOp G) :=
  InnerProductSpace.isGFrame_iff_isUnit_gFrameCLM

/-- The HS-frame operator of an HS-frame is invertible in `H →L[𝕜] H`. -/
theorem IsHSFrame.isUnit_hsFrameOp (hG : IsHSFrame G) :
    IsUnit (hsFrameOp G) :=
  isHSFrame_iff_isUnit_hsFrameOp.mp hG

/-- Right-inverse reconstruction formula
`HasSum (fun i ↦ (G i).adjoint (G i (Ring.inverse (hsFrameOp G) x))) x` for an HS-frame `G`. -/
theorem IsHSFrame.hasSum_decomposition_right (hG : IsHSFrame G) (x : H) :
    HasSum (fun i ↦ (G i).adjoint (G i (Ring.inverse (hsFrameOp G) x))) x := by
  simpa [InnerProductSpace.canonicalDualGFrame_apply] using
    InnerProductSpace.hasSum_canonicalDualGFrame_right hG x

/-- Left-inverse reconstruction formula
`HasSum (fun i ↦ Ring.inverse (hsFrameOp G) ((G i).adjoint (G i x))) x` for an HS-frame `G`. -/
theorem IsHSFrame.hasSum_decomposition_left (hG : IsHSFrame G) (x : H) :
    HasSum (fun i ↦ Ring.inverse (hsFrameOp G) ((G i).adjoint (G i x))) x := by
  have h1 := (Ring.inverse (hsFrameOp G)).hasSum (hasSum_hsFrameOp hG.isGBessel x)
  have hid : Ring.inverse (hsFrameOp G) (hsFrameOp G x) = x := by
    rw [← ContinuousLinearMap.comp_apply,
      InnerProductSpace.ringInverse_comp_gFrameCLM hG, one_apply_eq_self]
  rwa [hid] at h1

/-- `Gtilde` is a dual HS-frame of an HS-frame `G` if both are HS-frames and
`∑' i, (G i).adjoint (Gtilde i x) = ∑' i, (Gtilde i).adjoint (G i x) = x` for all `x : H`. -/
abbrev IsDualHSFrame (G Gtilde : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) : Prop :=
  InnerProductSpace.IsDualGFramePair
    (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G Gtilde

/-- Definitional equation for `IsDualHSFrame`. -/
theorem isDualHSFrame_def (G Gtilde : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) :
    IsDualHSFrame G Gtilde =
      InnerProductSpace.IsDualGFramePair
        (K := fun _ : ι ↦ TauCeti.HilbertSchmidtOp 𝕜 K K) G Gtilde := rfl

/-- Characterization of `IsDualHSFrame` via unconditional two-sided reconstruction series. -/
theorem isDualHSFrame_iff :
    IsDualHSFrame G Gtilde ↔
      IsHSFrame G ∧ IsHSFrame Gtilde ∧
        (∀ x : H, HasSum (fun i ↦ (G i).adjoint (Gtilde i x)) x) ∧
        (∀ x : H, HasSum (fun i ↦ (Gtilde i).adjoint (G i x)) x) := by
  refine ⟨fun h ↦ ⟨h.isGFrame_left, h.isGFrame_right,
      fun x ↦ h.hasSum_right x, fun x ↦ h.hasSum_left x⟩,
    fun ⟨hG, hGt, _, hleft⟩ ↦ ?_⟩
  exact InnerProductSpace.isDualGFramePair_iff_forall_hasSum.mpr ⟨hG, hGt, hleft⟩

/-- Symmetry of `IsDualHSFrame`. -/
theorem IsDualHSFrame.symm (h : IsDualHSFrame G Gtilde) : IsDualHSFrame Gtilde G :=
  InnerProductSpace.IsDualGFramePair.symm h

/-- First reconstruction identity `HasSum (fun i ↦ (G i).adjoint (Gtilde i x)) x` for a dual
HS-frame pair. -/
theorem IsDualHSFrame.hasSum_right (h : IsDualHSFrame G Gtilde) (x : H) :
    HasSum (fun i ↦ (G i).adjoint (Gtilde i x)) x :=
  InnerProductSpace.IsDualGFramePair.hasSum_right h x

/-- Second reconstruction identity `HasSum (fun i ↦ (Gtilde i).adjoint (G i x)) x` for a dual
HS-frame pair. -/
theorem IsDualHSFrame.hasSum_left (h : IsDualHSFrame G Gtilde) (x : H) :
    HasSum (fun i ↦ (Gtilde i).adjoint (G i x)) x :=
  InnerProductSpace.IsDualGFramePair.hasSum_left h x

/-- Canonical dual HS-frame `i ↦ (G i).comp (Ring.inverse (hsFrameOp G))`. -/
noncomputable abbrev canonicalDualHSFrame
    (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (i : ι) :
    H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K :=
  InnerProductSpace.canonicalDualGFrame G i

/-- Definitional equation for `canonicalDualHSFrame`. -/
theorem canonicalDualHSFrame_def
    (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (i : ι) :
    canonicalDualHSFrame G i = (G i).comp (Ring.inverse (hsFrameOp G)) :=
  InnerProductSpace.canonicalDualGFrame_def G i

/-- Pointwise evaluation of `canonicalDualHSFrame`. -/
theorem canonicalDualHSFrame_apply
    (G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K) (i : ι) (x : H) :
    canonicalDualHSFrame G i x = G i (Ring.inverse (hsFrameOp G) x) :=
  InnerProductSpace.canonicalDualGFrame_apply G i x

/-- Frame bounds `B⁻¹` and `A⁻¹` for the canonical dual HS-frame. -/
theorem IsHSFrameWithBounds.canonicalDualHSFrame (hG : IsHSFrameWithBounds G A B) :
    IsHSFrameWithBounds (canonicalDualHSFrame G) B⁻¹ A⁻¹ :=
  InnerProductSpace.IsGFrameWithBounds.canonicalDualGFrame hG

/-- The canonical dual HS-frame is a dual HS-frame of `G`. -/
theorem IsHSFrame.isDualHSFrame_canonicalDualHSFrame (hG : IsHSFrame G) :
    IsDualHSFrame G (canonicalDualHSFrame G) :=
  InnerProductSpace.IsGFrame.isDualGFramePair_canonicalDualGFrame hG

end HSFramesComplete

/-! ### Auxiliary inequalities and sequence stability predicates -/

section InequalitiesAndSequenceStability

/-- Young's inequality: for conjugate exponents `1 < p, q < ∞` with `1 / p + 1 / q = 1` and
`a, b ≥ 0`, `a * b ≤ a ^ p / p + b ^ q / q`. -/
theorem young_ineq {p q a b : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ p / p + b ^ q / q :=
  Real.young_inequality_of_nonneg ha hb
    ⟨by simpa [one_div] using hpq, zero_lt_one.trans hp, zero_lt_one.trans hq⟩

/-- Weighted $\epsilon$-Young inequality: for any `ε > 0` and `a, b : ℝ`,
`a * b ≤ ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2`. -/
theorem mul_le_eps_sq_add {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    a * b ≤ ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt ε * a - b / (2 * Real.sqrt ε)) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hexp : (Real.sqrt ε * a - b / (2 * Real.sqrt ε)) ^ 2 =
      ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 - a * b := by
    calc (Real.sqrt ε * a - b / (2 * Real.sqrt ε)) ^ 2
        = Real.sqrt ε ^ 2 * a ^ 2 - 2 * (Real.sqrt ε * a) * (b / (2 * Real.sqrt ε)) +
            b ^ 2 / (4 * Real.sqrt ε ^ 2) := by ring
      _ = ε * a ^ 2 - a * b + (1 / (4 * ε)) * b ^ 2 := by
          rw [hrt]
          have hcross : 2 * (Real.sqrt ε * a) * (b / (2 * Real.sqrt ε)) = a * b := by
            field_simp [hne]
          rw [hcross]; ring
      _ = ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 - a * b := by ring
  linarith

/-- Weighted Young inequality for convex exponents `α, β ∈ (0, 1)` with `α + β = 1` and
nonnegative reals `u, v ≥ 0`: `u ^ α * v ^ β ≤ α * u + β * v`. -/
theorem rpow_mul_rpow_le_weighted {α β u v : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ α * v ^ β ≤ α * u + β * v :=
  Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le hu hv hαβ

/-- Retherford's Pollard–Hilding stability condition for two sequences `x, y : ℕ → X` in a normed
space `X`. -/
abbrev IsPollardHildingStableSeq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x y : ℕ → X) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ lam1 lam2 : ℝ,
    0 ≤ lam1 ∧ lam1 < min 1 ((2 : ℝ) ^ (1 - 1 / k)) ∧
    0 ≤ lam2 ∧ lam2 < min 1 ((2 : ℝ) ^ (1 - 1 / k)) ∧
    ∀ (n : ℕ) (a : ℕ → 𝕜),
      ‖∑ i ∈ Finset.range n, a i • (x i - y i)‖ ≤
        (lam1 * ‖∑ i ∈ Finset.range n, a i • x i‖ ^ k +
          lam2 * ‖∑ i ∈ Finset.range n, a i • y i‖ ^ k) ^ (1 / k)

/-- Definitional equation for `IsPollardHildingStableSeq`. -/
theorem isPollardHildingStableSeq_def {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x y : ℕ → X) :
    IsPollardHildingStableSeq (𝕜 := 𝕜) x y =
      (∀ k : ℝ, 0 < k → ∃ lam1 lam2 : ℝ,
        0 ≤ lam1 ∧ lam1 < min 1 ((2 : ℝ) ^ (1 - 1 / k)) ∧
        0 ≤ lam2 ∧ lam2 < min 1 ((2 : ℝ) ^ (1 - 1 / k)) ∧
        ∀ (n : ℕ) (a : ℕ → 𝕜),
          ‖∑ i ∈ Finset.range n, a i • (x i - y i)‖ ≤
            (lam1 * ‖∑ i ∈ Finset.range n, a i • x i‖ ^ k +
              lam2 * ‖∑ i ∈ Finset.range n, a i • y i‖ ^ k) ^ (1 / k)) := rfl

/-- Retherford's Nagy stability condition for two sequences `x, y : ℕ → X` in a normed space `X`.
-/
abbrev IsNagyStableSeq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x y : ℕ → X) : Prop :=
  ∃ lam mu nu : ℝ,
    0 ≤ lam ∧ lam < 1 ∧ 0 ≤ nu ∧ nu < 1 ∧ 0 ≤ mu ∧
    mu ^ 2 ≤ (1 - lam) * (1 - nu) ∧
    ∀ (n : ℕ) (a : ℕ → 𝕜),
      ‖∑ i ∈ Finset.range n, a i • (x i - y i)‖ ^ 2 ≤
        lam * ‖∑ i ∈ Finset.range n, a i • x i‖ ^ 2 +
          mu * ‖∑ i ∈ Finset.range n, a i • x i‖ * ‖∑ i ∈ Finset.range n, a i • y i‖ +
          nu * ‖∑ i ∈ Finset.range n, a i • y i‖ ^ 2

/-- Definitional equation for `IsNagyStableSeq`. -/
theorem isNagyStableSeq_def {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x y : ℕ → X) :
    IsNagyStableSeq (𝕜 := 𝕜) x y =
      (∃ lam mu nu : ℝ,
        0 ≤ lam ∧ lam < 1 ∧ 0 ≤ nu ∧ nu < 1 ∧ 0 ≤ mu ∧
        mu ^ 2 ≤ (1 - lam) * (1 - nu) ∧
        ∀ (n : ℕ) (a : ℕ → 𝕜),
          ‖∑ i ∈ Finset.range n, a i • (x i - y i)‖ ^ 2 ≤
            lam * ‖∑ i ∈ Finset.range n, a i • x i‖ ^ 2 +
              mu * ‖∑ i ∈ Finset.range n, a i • x i‖ * ‖∑ i ∈ Finset.range n, a i • y i‖ +
              nu * ‖∑ i ∈ Finset.range n, a i • y i‖ ^ 2) := rfl

end InequalitiesAndSequenceStability

end Papers.arxiv_2609_22528
