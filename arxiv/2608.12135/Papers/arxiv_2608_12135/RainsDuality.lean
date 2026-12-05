module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12135.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Strong Duality and Multiplicativity of the Min-Rains Support Program

This module proves strong duality (`main.tex` Eq. (2.10), `(i)`), equivalence of the min-Rains
relative entropy `R_min(ρ) = -log₂ M(P)` with the order-zero divergence minimization over the
Rains set (`main.tex` Eqs. (2.7)–(2.8)), and multiplicativity `M(P ⊗ Q) = M(P) M(Q)` (`main.tex`
line 455), all unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2608_12135.minRainsVal_eq_minRainsDualVal`: strong duality
  `M(P) = min { ‖R^Γ‖_∞ : R ≥ P }` via Hahn–Banach separation on the closed convex set
  `{ R - S : R = Rᴴ, ‖R^Γ‖_∞ ≤ λ, S ≥ 0 }`.
* `Papers.arxiv_2608_12135.minRainsRelativeEntropy_eq_sInf_divZero`: equivalence between
  `-log₂ M(P)` and `inf_{σ ∈ PPT'} D_0(ρ ‖ σ)`.
* `Papers.arxiv_2608_12135.minRainsVal_bipartiteKron` and
  `Papers.arxiv_2608_12135.minRainsVal_bipartitePow`: multiplicativity `M(P ⊗ Q) = M(P) M(Q)`
  and `M(P^{⊗ n}) = M(P)^n`.
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {α β α' β' : Type*}

/-! ### Strong duality via Hahn–Banach separation -/

section StrongDuality

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Every `ℝ`-linear functional `f` on `Matrix n n ℂ` agrees on Hermitian matrices with the real
trace pairing `X ↦ Re Tr(V * X)` for an explicit Hermitian matrix `V`. -/
private theorem exists_hermitian_re_trace_mul_eq {n : Type*} [Fintype n]
    (f : Matrix n n ℂ →ₗ[ℝ] ℝ) :
    ∃ V : Matrix n n ℂ, V.IsHermitian ∧
      ∀ X : Matrix n n ℂ, X.IsHermitian → f X = (V * X).trace.re := by
  classical
  let V₀ : Matrix n n ℂ :=
    Matrix.of fun i j => ⟨f (Matrix.single j i 1), -f (Complex.I • Matrix.single j i 1)⟩
  have hfV₀ : ∀ X : Matrix n n ℂ, f X = (V₀ * X).trace.re := by
    intro X
    have hX : X = ∑ j : n, ∑ i : n,
        ((X j i).re • Matrix.single j i (1 : ℂ) +
          (X j i).im • (Complex.I • Matrix.single j i (1 : ℂ))) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
        Complex.real_smul, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte, and_self, mul_one]
        exact (Complex.re_add_im (X a b)).symm
      · intro j _ hj
        refine Finset.sum_eq_zero fun i _ => by simp [hj]
      · simp
    conv_lhs => rw [hX]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
      V₀, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let V : Matrix n n ℂ := (2⁻¹ : ℂ) • (V₀ + V₀ᴴ)
  have hVH : V.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    simp [V, add_comm]
  refine ⟨V, hVH, fun X hX => ?_⟩
  have h1 : (V₀ᴴ * X).trace.re = (V₀ * X).trace.re := by
    have h := (Complex.conj_re (V₀ᴴ * X).trace).symm
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, hX.eq, trace_mul_comm X V₀] at h
    exact h
  have h2 : (V * X).trace.re = (V₀ * X).trace.re := by
    simp only [V, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul,
      Complex.mul_re, Complex.add_re, h1]
    have hinv_re : (2⁻¹ : ℂ).re = 2⁻¹ := by norm_num
    have hinv_im : (2⁻¹ : ℂ).im = 0 := by norm_num
    rw [hinv_re, hinv_im]
    ring
  rw [h2, hfV₀]

/-- The set `{ R : R.IsHermitian ∧ ‖R^Γ‖_∞ ≤ lam }` is compact in `Matrix (α × β) (α × β) ℂ`. -/
private theorem isCompact_hermitian_partialTranspose_norm_le (lam : ℝ) :
    IsCompact { R : Matrix (α × β) (α × β) ℂ | R.IsHermitian ∧ ‖partialTranspose R‖ ≤ lam } := by
  have hclosed : IsClosed
      { R : Matrix (α × β) (α × β) ℂ | R.IsHermitian ∧ ‖partialTranspose R‖ ≤ lam } := by
    have hH : IsClosed { R : Matrix (α × β) (α × β) ℂ | R.IsHermitian } := by
      have heq : { R : Matrix (α × β) (α × β) ℂ | R.IsHermitian } =
          ⋂ p : α × β, ⋂ q : α × β,
            { R : Matrix (α × β) (α × β) ℂ | star (R q p) = R p q } := by
        ext R
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, IsHermitian]
        exact ⟨fun h p q => by simpa [conjTranspose_apply] using congrFun (congrFun h p) q,
          fun h => by ext p q; simpa [conjTranspose_apply] using h p q⟩
      rw [heq]
      have hcont_entry (p q : α × β) :
          Continuous (fun R : Matrix (α × β) (α × β) ℂ => R p q) := by
        let f : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] ℂ :=
          { toFun := fun R => R p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact LinearMap.continuous_of_finiteDimensional f
      exact isClosed_iInter fun p => isClosed_iInter fun q =>
        isClosed_eq (continuous_star.comp (hcont_entry q p)) (hcont_entry p q)
    exact hH.inter (isClosed_le continuous_norm_partialTranspose continuous_const)
  have hbdd : Bornology.IsBounded
      { R : Matrix (α × β) (α × β) ℂ | R.IsHermitian ∧ ‖partialTranspose R‖ ≤ lam } := by
    let T : Matrix (α × β) (α × β) ℂ →L[ℂ] Matrix (α × β) (α × β) ℂ :=
      (partialTransposeLinearMap α β).toContinuousLinearMap
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖T‖ * max lam 0, fun R ⟨_, hle⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR : R = T (partialTranspose R) := by
      change R = partialTranspose (partialTranspose R)
      exact (partialTranspose_partialTranspose R).symm
    calc ‖R‖ = ‖T (partialTranspose R)‖ := congrArg norm hR
      _ ≤ ‖T‖ * ‖partialTranspose R‖ := T.le_opNorm _
      _ ≤ ‖T‖ * max lam 0 :=
          mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) (norm_nonneg _)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The Minkowski difference `K - C` of a compact set `K` and a closed set `C` is closed. -/
private theorem isClosed_sub_of_isCompact_isClosed {E : Type*} [NormedAddCommGroup E]
    {K C : Set E} (hK : IsCompact K) (hC : IsClosed C) :
    IsClosed { x : E | ∃ r ∈ K, ∃ s ∈ C, x = r - s } := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  choose r hr s hs hEq using hu
  obtain ⟨r₀, hr₀, φ, hφ, hrlim⟩ := hK.tendsto_subseq hr
  have hs_eq : (fun n => s (φ n)) = (fun n => r (φ n) - u (φ n)) := by
    funext n
    rw [hEq (φ n)]
    abel
  have hslim : Filter.Tendsto (fun n => s (φ n)) Filter.atTop (nhds (r₀ - x)) := by
    rw [hs_eq]
    exact hrlim.sub (hlim.comp hφ.tendsto_atTop)
  have hs₀ : r₀ - x ∈ C := hC.mem_of_tendsto hslim (Filter.Eventually.of_forall fun n => hs (φ n))
  exact ⟨r₀, hr₀, r₀ - x, hs₀, by abel⟩

/-- **Strong duality for the min-Rains support program** (`main.tex` Eq. (2.10), `(i)`):
for every positive semidefinite `P`, `minRainsVal P = minRainsDualVal P`. -/
theorem minRainsVal_eq_minRainsDualVal {P : Matrix (α × β) (α × β) ℂ} (hP : P.PosSemidef) :
    minRainsVal P = minRainsDualVal P := by
  apply le_antisymm (minRainsVal_le_minRainsDualVal P)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let lam : ℝ := minRainsVal P + ε
  have hMP_nn : 0 ≤ minRainsVal P := minRainsVal_nonneg P
  have hlam_pos : 0 < lam := by linarith
  suffices hmem : ∃ R : Matrix (α × β) (α × β) ℂ, P ≤ R ∧ ‖partialTranspose R‖ ≤ lam by
    obtain ⟨R, hPR, hRnorm⟩ := hmem
    exact (minRainsDualVal_le_of_le hPR).trans hRnorm
  let B : Set (Matrix (α × β) (α × β) ℂ) :=
    { R | R.IsHermitian ∧ ‖partialTranspose R‖ ≤ lam }
  let C : Set (Matrix (α × β) (α × β) ℂ) := { S | S.PosSemidef }
  let K : Set (Matrix (α × β) (α × β) ℂ) := { X | ∃ R ∈ B, ∃ S ∈ C, X = R - S }
  suffices hPK : P ∈ K by
    obtain ⟨R, hRB, S, hSC, hEq⟩ := hPK
    refine ⟨R, ?_, hRB.2⟩
    rw [Matrix.le_iff]
    have hsub : R - P = S := by rw [hEq]; abel
    rwa [hsub]
  by_contra hnot
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨R₁, hR₁, S₁, hS₁, rfl⟩ _ ⟨R₂, hR₂, S₂, hS₂, rfl⟩ a b ha hb hab
    refine ⟨(a : ℂ) • R₁ + (b : ℂ) • R₂, ⟨?_, ?_⟩, (a : ℂ) • S₁ + (b : ℂ) • S₂, ?_, ?_⟩
    · have h1 : ((a : ℂ) • R₁).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hR₁.1.eq]
      have h2 : ((b : ℂ) • R₂).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hR₂.1.eq]
      exact h1.add h2
    · rw [partialTranspose_add, partialTranspose_smul, partialTranspose_smul]
      calc ‖(a : ℂ) • partialTranspose R₁ + (b : ℂ) • partialTranspose R₂‖
          ≤ ‖(a : ℂ) • partialTranspose R₁‖ + ‖(b : ℂ) • partialTranspose R₂‖ :=
            norm_add_le _ _
        _ = a * ‖partialTranspose R₁‖ + b * ‖partialTranspose R₂‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * lam + b * lam := add_le_add
            (mul_le_mul_of_nonneg_left hR₁.2 ha) (mul_le_mul_of_nonneg_left hR₂.2 hb)
        _ = lam := by rw [← add_mul, hab, one_mul]
    · exact (hS₁.smul (Complex.zero_le_real.mpr ha)).add (hS₂.smul (Complex.zero_le_real.mpr hb))
    · ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]
      ring
  have hK_closed : IsClosed K :=
    isClosed_sub_of_isCompact_isClosed
      (isCompact_hermitian_partialTranspose_norm_le lam) isClosed_posSemidef
  -- Apply geometric Hahn–Banach separation over `ℝ`.
  let := Matrix.l2OpNormedAlgebraReal (𝕜 := ℂ) (n := α × β)
  obtain ⟨f, c, hfK, hfP⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
  obtain ⟨V, hVH, hfV⟩ := exists_hermitian_re_trace_mul_eq f.toLinearMap
  have hfK' : ∀ X ∈ K, X.IsHermitian → (V * X).trace.re < c := fun X hXK hXH => by
    rw [← hfV X hXH]; exact hfK X hXK
  have hfP' : c < (V * P).trace.re := by
    rw [← hfV P hP.isHermitian]; exact hfP
  have hc_pos : 0 < c := by
    have h0K : (0 : Matrix (α × β) (α × β) ℂ) ∈ K :=
      ⟨0, ⟨isHermitian_zero, by simp [hlam_pos.le]⟩, 0, PosSemidef.zero, by simp⟩
    have h0 := hfK' 0 h0K isHermitian_zero
    simpa using h0
  -- Step 1: `V` is positive semidefinite (ray test on `S ≥ 0`).
  have hVS_nn : ∀ S : Matrix (α × β) (α × β) ℂ, S.PosSemidef → 0 ≤ (V * S).trace.re := by
    intro S hS
    by_contra hneg
    push Not at hneg
    let t : ℝ := (c + 1) / (-(V * S).trace.re)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hmemK : -((t : ℂ) • S) ∈ K :=
      ⟨0, ⟨isHermitian_zero, by simp [hlam_pos.le]⟩, (t : ℂ) • S,
        hS.smul (Complex.zero_le_real.mpr ht_pos.le), by simp⟩
    have hH : (-((t : ℂ) • S)).IsHermitian := by
      rw [IsHermitian, conjTranspose_neg, conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hS.isHermitian.eq]
    have hlt := hfK' _ hmemK hH
    have hval : (V * -((t : ℂ) • S)).trace.re = c + 1 := by
      rw [Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul, Complex.neg_re,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hne : (V * S).trace.re ≠ 0 := by linarith
      dsimp only [t]
      field_simp [hne]
    linarith
  have hV_psd : V.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg hVH
    intro v
    have hquad : star v ⬝ᵥ (V *ᵥ v) = (V * vecMulVec v (star v)).trace := by
      simp only [dotProduct, Matrix.mulVec, Matrix.trace, diag_apply, Matrix.mul_apply,
        vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad, Complex.nonneg_iff]
    refine ⟨hVS_nn _ (posSemidef_vecMulVec_self_star v), ?_⟩
    have hconj : star (star v ⬝ᵥ (V *ᵥ v)) = star v ⬝ᵥ (V *ᵥ v) := by
      conv_lhs => rw [star_dotProduct, star_star, star_mulVec, hVH.eq, ← dotProduct_mulVec]
    rw [← hquad]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  -- Step 2: test `R = lam • (U^Γ)` where `U` is the Helstrom sign observable of `V^Γ`.
  have hVpt_sub : (partialTranspose V - 0).IsHermitian := by
    simpa only [sub_zero] using isHermitian_partialTranspose hVH
  let U : Matrix (α × β) (α × β) ℂ := Cslib.Quantum.helstromObservable hVpt_sub
  have hUH : U.IsHermitian := Cslib.Quantum.isHermitian_helstromObservable hVpt_sub
  have hU2 : U * U = 1 := Cslib.Quantum.helstromObservable_mul_self hVpt_sub
  have hUnorm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ ^ 2 ≤ 1 ^ 2 := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, hUH.eq, hU2, one_pow]
      exact Matrix.l2_opNorm_one_le
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hUtr : (U * partialTranspose V).trace.re = (partialTranspose V).traceNorm := by
    simpa only [sub_zero] using Cslib.Quantum.re_trace_helstromObservable_mul_sub hVpt_sub
  let R : Matrix (α × β) (α × β) ℂ := (lam : ℂ) • partialTranspose U
  have hRH : R.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (isHermitian_partialTranspose hUH).eq]
  have hRK : R ∈ K := by
    refine ⟨R, ⟨hRH, ?_⟩, 0, PosSemidef.zero, (sub_zero R).symm⟩
    rw [partialTranspose_smul, partialTranspose_partialTranspose, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hlam_pos.le]
    calc lam * ‖U‖ ≤ lam * 1 := mul_le_mul_of_nonneg_left hUnorm hlam_pos.le
      _ = lam := mul_one lam
  have hltR := hfK' R hRK hRH
  have hVR : (V * R).trace.re = lam * (partialTranspose V).traceNorm := by
    have h1 : (V * R).trace = (lam : ℂ) * (U * partialTranspose V).trace := by
      simp only [R, Matrix.mul_smul, trace_smul, smul_eq_mul]
      congr 1
      rw [← trace_partialTranspose_mul_partialTranspose V (partialTranspose U),
        partialTranspose_partialTranspose, trace_mul_comm]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hUtr]
  rw [hVR] at hltR
  -- Step 3: normalize `V` to a primal feasible witness contradicting `lam > minRainsVal P`.
  have hVne : V ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mul, trace_zero, Complex.zero_re] at hfP'
    linarith
  have hVpt_ne : partialTranspose V ≠ 0 := by
    intro h0
    apply hVne
    rw [← partialTranspose_partialTranspose V, h0, partialTranspose_zero]
  have htn_pos : 0 < (partialTranspose V).traceNorm :=
    lt_of_le_of_ne (traceNorm_nonneg _) (Ne.symm (mt (traceNorm_eq_zero_iff _).mp hVpt_ne))
  let invN : ℝ := (partialTranspose V).traceNorm⁻¹
  have hinvN_pos : 0 < invN := inv_pos.mpr htn_pos
  let V' : Matrix (α × β) (α × β) ℂ := (invN : ℂ) • V
  have hV'_mem : V' ∈ rainsSet α β := by
    rw [mem_rainsSet_iff]
    refine ⟨hV_psd.smul (Complex.zero_le_real.mpr hinvN_pos.le), ?_⟩
    rw [partialTranspose_smul, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg hinvN_pos.le]
    exact (inv_mul_cancel₀ htn_pos.ne').le
  have hval' : (P * V').trace.re ≤ minRainsVal P := le_minRainsVal_of_mem_rainsSet hV'_mem
  have hPV' : (P * V').trace.re = invN * (V * P).trace.re := by
    rw [trace_mul_comm, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hPV'] at hval'
  have hlt_all : lam * (partialTranspose V).traceNorm < (V * P).trace.re := hltR.trans hfP'
  have hgt : lam < invN * (V * P).trace.re := by
    dsimp only [invN]
    rw [inv_mul_eq_div, lt_div_iff₀ htn_pos]
    exact hlt_all
  linarith

/-- Equivalence of `minRainsRelativeEntropy ρ = -log₂ M(P)` with the infimum of the order-zero
divergence `D_0(ρ ‖ σ)` over the Rains set `PPT'` (`main.tex` Eqs. (2.7)–(2.8)). -/
theorem minRainsRelativeEntropy_eq_sInf_divZero {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (minRainsRelativeEntropy ρ : WithTop ℝ) =
      sInf { d : WithTop ℝ | ∃ σ ∈ rainsSet α β, divZero ρ σ = d } := by
  let P := supportProj ρ
  have hP : IsOrthProj P := isOrthProj_supportProj ρ
  have hPne : P ≠ 0 := supportProj_ne_zero_of_isDensityMatrix hρ
  have hMP_pos : 0 < minRainsVal P := minRainsVal_pos hP hPne
  let S : Set (WithTop ℝ) := { d : WithTop ℝ | ∃ σ ∈ rainsSet α β, divZero ρ σ = d }
  change (minRainsRelativeEntropy ρ : WithTop ℝ) = sInf S
  have hS_ne : S.Nonempty := ⟨divZero ρ 0, 0, zero_mem_rainsSet, rfl⟩
  have hlb : ∀ d ∈ S, (minRainsRelativeEntropy ρ : WithTop ℝ) ≤ d := by
    rintro d ⟨σ, hσ, rfl⟩
    by_cases hpos : 0 < (P * σ).trace.re
    · rw [divZero_of_pos hpos, WithTop.coe_le_coe]
      change -Real.logb 2 (minRainsVal P) ≤ -Real.logb 2 (P * σ).trace.re
      have hle : (P * σ).trace.re ≤ minRainsVal P := le_minRainsVal_of_mem_rainsSet hσ
      linarith [Real.logb_le_logb_of_le one_lt_two hpos hle]
    · rw [divZero_of_not_pos hpos]
      exact le_top
  have hS_bdd : BddBelow S := ⟨(minRainsRelativeEntropy ρ : WithTop ℝ), hlb⟩
  apply le_antisymm
  · exact le_csInf hS_ne hlb
  · have hfor : ∀ ε : ℝ, 0 < ε →
        sInf S ≤ ((minRainsRelativeEntropy ρ + ε : ℝ) : WithTop ℝ) := by
      intro ε hε
      let t : ℝ := minRainsVal P * (2 : ℝ) ^ (-ε)
      have ht_lt : t < minRainsVal P := by
        have hpow : (2 : ℝ) ^ (-ε) < 1 := by
          have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hε)
          simpa using this
        calc t = minRainsVal P * (2 : ℝ) ^ (-ε) := rfl
          _ < minRainsVal P * 1 := mul_lt_mul_of_pos_left hpow hMP_pos
          _ = minRainsVal P := mul_one _
      obtain ⟨σ, hσ, htr⟩ := exists_mem_rainsSet_gt ht_lt
      have ht_pos : 0 < t := mul_pos hMP_pos (Real.rpow_pos_of_pos two_pos _)
      have hpos : 0 < (P * σ).trace.re := ht_pos.trans htr
      have hdiv : divZero ρ σ = ((-Real.logb 2 (P * σ).trace.re : ℝ) : WithTop ℝ) :=
        divZero_of_pos hpos
      have hlog_le : -Real.logb 2 (P * σ).trace.re ≤ minRainsRelativeEntropy ρ + ε := by
        change -Real.logb 2 (P * σ).trace.re ≤ -Real.logb 2 (minRainsVal P) + ε
        have hlt := Real.logb_lt_logb one_lt_two ht_pos htr
        have ht_log : Real.logb 2 t = Real.logb 2 (minRainsVal P) - ε := by
          dsimp only [t]
          rw [Real.logb_mul hMP_pos.ne' (Real.rpow_pos_of_pos two_pos _).ne',
            Real.logb_rpow two_pos (by norm_num)]
          ring
        linarith
      have hmemS : divZero ρ σ ∈ S := ⟨σ, hσ, rfl⟩
      exact (csInf_le hS_bdd hmemS).trans (by rw [hdiv]; exact WithTop.coe_le_coe.mpr hlog_le)
    cases hs : sInf S with
    | top =>
      have h1 := hfor 1 one_pos
      rw [hs] at h1
      simp at h1
    | coe r =>
      rw [WithTop.coe_le_coe]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h := hfor ε hε
      rw [hs, WithTop.coe_le_coe] at h
      exact h

end StrongDuality

/-! ### Reindexing and multiplicativity of `minRainsVal` -/

section Multiplicativity

/-- `minRainsVal` is invariant under local bipartite coordinate reindexing `eA × eB`. -/
theorem minRainsVal_reindex_prod {α β α' β' : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
    (eA : α ≃ α') (eB : β ≃ β') (P : Matrix (α × β) (α × β) ℂ) :
    minRainsVal (reindex (eA.prodCongr eB) (eA.prodCongr eB) P) = minRainsVal P := by
  let e := eA.prodCongr eB
  apply le_antisymm
  · refine minRainsVal_le_of_forall fun V hV => ?_
    rw [mem_rainsSet_iff] at hV
    let W := reindex e.symm e.symm V
    have hW : W ∈ rainsSet α β := by
      rw [mem_rainsSet_iff]
      refine ⟨(posSemidef_reindex_iff e.symm V).mpr hV.1, ?_⟩
      have hpt : partialTranspose W = reindex e.symm e.symm (partialTranspose V) :=
        partialTranspose_reindex_prod eA.symm eB.symm V
      rw [hpt, traceNorm_reindex]
      exact hV.2
    have hmul : reindex e e P * V = reindex e e (P * W) := by
      have hVeq : V = reindex e e W := by simp [W, reindex_apply]
      rw [hVeq]
      change reindexStarAlgEquiv ℂ ℂ e P * reindexStarAlgEquiv ℂ ℂ e W =
        reindexStarAlgEquiv ℂ ℂ e (P * W)
      exact (map_mul _ P W).symm
    have htr : (reindex e e P * V).trace.re = (P * W).trace.re := by
      rw [hmul, trace_reindex]
    rw [htr]
    exact le_minRainsVal_of_mem_rainsSet hW
  · refine minRainsVal_le_of_forall fun W hW => ?_
    rw [mem_rainsSet_iff] at hW
    let V := reindex e e W
    have hV : V ∈ rainsSet α' β' := by
      rw [mem_rainsSet_iff]
      refine ⟨(posSemidef_reindex_iff e W).mpr hW.1, ?_⟩
      have hpt : partialTranspose V = reindex e e (partialTranspose W) :=
        partialTranspose_reindex_prod eA eB W
      rw [hpt, traceNorm_reindex]
      exact hW.2
    have hmul : reindex e e P * V = reindex e e (P * W) := by
      change reindexStarAlgEquiv ℂ ℂ e P * reindexStarAlgEquiv ℂ ℂ e W =
        reindexStarAlgEquiv ℂ ℂ e (P * W)
      exact (map_mul _ P W).symm
    have htr : (P * W).trace.re = (reindex e e P * V).trace.re := by
      rw [hmul, trace_reindex]
    rw [htr]
    exact le_minRainsVal_of_mem_rainsSet hV

/-- **Multiplicativity of the min-Rains support value** (`main.tex` line 455):
for positive semidefinite `P` and `Q`, `M(P ⊗ Q) = M(P) M(Q)`. -/
theorem minRainsVal_bipartiteKron {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [DecidableEq α₁] [DecidableEq β₁]
    [Fintype α₂] [Fintype β₂] [DecidableEq α₂] [DecidableEq β₂]
    {P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    minRainsVal (bipartiteKron P Q) = minRainsVal P * minRainsVal Q := by
  have hMP_nn : 0 ≤ minRainsVal P := minRainsVal_nonneg P
  have hMPQ_nn : 0 ≤ minRainsVal (bipartiteKron P Q) := minRainsVal_nonneg _
  apply le_antisymm
  · -- Upper bound `M(P ⊗ Q) ≤ M(P) M(Q)` via dual feasibility + strong duality.
    have hRS : ∀ R : Matrix (α₁ × β₁) (α₁ × β₁) ℂ, P ≤ R →
        ∀ S : Matrix (α₂ × β₂) (α₂ × β₂) ℂ, Q ≤ S →
        minRainsVal (bipartiteKron P Q) ≤ ‖partialTranspose R‖ * ‖partialTranspose S‖ := by
      intro R hPR S hQS
      have hle := minRainsVal_le_of_le (bipartiteKron_le_bipartiteKron hP hPR hQ hQS)
      rw [partialTranspose_bipartiteKron, l2_opNorm_bipartiteKron] at hle
      exact hle
    have hS_bound : ∀ S : Matrix (α₂ × β₂) (α₂ × β₂) ℂ, Q ≤ S →
        minRainsVal (bipartiteKron P Q) ≤ minRainsVal P * ‖partialTranspose S‖ := by
      intro S hQS
      by_cases hS0 : ‖partialTranspose S‖ = 0
      · have h0 := hRS P le_rfl S hQS
        rw [hS0, mul_zero] at h0 ⊢
        exact h0
      · have hSpos : 0 < ‖partialTranspose S‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS0)
        have hdiv : minRainsVal (bipartiteKron P Q) / ‖partialTranspose S‖ ≤ minRainsDualVal P :=
          le_minRainsDualVal_of_forall fun R hPR => (div_le_iff₀ hSpos).mpr (hRS R hPR S hQS)
        rw [← minRainsVal_eq_minRainsDualVal hP] at hdiv
        exact (div_le_iff₀ hSpos).mp hdiv
    by_cases hP0 : minRainsVal P = 0
    · rw [hP0, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      let δ : ℝ := ε / (‖partialTranspose Q‖ + 1)
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      have hlt : minRainsDualVal P < δ := by
        rw [← minRainsVal_eq_minRainsDualVal hP, hP0]; exact hδ_pos
      obtain ⟨R, hPR, hrlt⟩ := exists_le_norm_partialTranspose_lt hlt
      calc minRainsVal (bipartiteKron P Q)
          ≤ ‖partialTranspose R‖ * ‖partialTranspose Q‖ := hRS R hPR Q le_rfl
        _ ≤ δ * ‖partialTranspose Q‖ :=
            mul_le_mul_of_nonneg_right hrlt.le (norm_nonneg _)
        _ ≤ δ * (‖partialTranspose Q‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ = ε := by dsimp only [δ]; field_simp
    · have hPpos : 0 < minRainsVal P := lt_of_le_of_ne hMP_nn (Ne.symm hP0)
      have hdiv : minRainsVal (bipartiteKron P Q) / minRainsVal P ≤ minRainsDualVal Q :=
        le_minRainsDualVal_of_forall fun S hQS =>
          (div_le_iff₀ hPpos).mpr (by rw [mul_comm]; exact hS_bound S hQS)
      rw [← minRainsVal_eq_minRainsDualVal hQ] at hdiv
      rw [mul_comm]
      exact (div_le_iff₀ hPpos).mp hdiv
  · -- Lower bound `M(P) M(Q) ≤ M(P ⊗ Q)` via primal tensor product `V ⊗ W`.
    have hVW : ∀ V ∈ rainsSet α₁ β₁, ∀ W ∈ rainsSet α₂ β₂,
        (P * V).trace.re * (Q * W).trace.re ≤ minRainsVal (bipartiteKron P Q) := by
      intro V hV W hW
      rw [mem_rainsSet_iff] at hV hW
      have hmem : bipartiteKron V W ∈ rainsSet (α₁ × α₂) (β₁ × β₂) := by
        rw [mem_rainsSet_iff]
        refine ⟨posSemidef_bipartiteKron hV.1 hW.1, ?_⟩
        rw [partialTranspose_bipartiteKron, traceNorm_bipartiteKron]
        calc (partialTranspose V).traceNorm * (partialTranspose W).traceNorm
            ≤ 1 * 1 := mul_le_mul hV.2 hW.2 (traceNorm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hle := le_minRainsVal_of_mem_rainsSet (P := bipartiteKron P Q) hmem
      have htr : (bipartiteKron P Q * bipartiteKron V W).trace.re =
          (P * V).trace.re * (Q * W).trace.re := by
        rw [bipartiteKron_mul, trace_bipartiteKron, Complex.mul_re,
          posSemidef_trace_mul_im_eq_zero hP hV.1,
          posSemidef_trace_mul_im_eq_zero hQ hW.1, mul_zero, sub_zero]
      rwa [htr] at hle
    have hW_bound : ∀ W ∈ rainsSet α₂ β₂,
        minRainsVal P * (Q * W).trace.re ≤ minRainsVal (bipartiteKron P Q) := by
      intro W hW
      have hQW_nn : 0 ≤ (Q * W).trace.re :=
        re_trace_mul_nonneg_of_posSemidef hQ ((mem_rainsSet_iff.mp hW).1)
      by_cases hQW0 : (Q * W).trace.re = 0
      · rw [hQW0, mul_zero]; exact hMPQ_nn
      · have hQWpos : 0 < (Q * W).trace.re := lt_of_le_of_ne hQW_nn (Ne.symm hQW0)
        have hsup : minRainsVal P ≤ minRainsVal (bipartiteKron P Q) / (Q * W).trace.re :=
          minRainsVal_le_of_forall fun V hV => (le_div_iff₀ hQWpos).mpr (hVW V hV W hW)
        exact (le_div_iff₀ hQWpos).mp hsup
    by_cases hP0 : minRainsVal P = 0
    · rw [hP0, zero_mul]; exact hMPQ_nn
    · have hPpos : 0 < minRainsVal P := lt_of_le_of_ne hMP_nn (Ne.symm hP0)
      have hsup : minRainsVal Q ≤ minRainsVal (bipartiteKron P Q) / minRainsVal P :=
        minRainsVal_le_of_forall fun W hW =>
          (le_div_iff₀ hPpos).mpr (by rw [mul_comm]; exact hW_bound W hW)
      rw [mul_comm]
      exact (le_div_iff₀ hPpos).mp hsup

/-- **Power multiplicativity of the min-Rains support value**:
for positive semidefinite `P`, `M(P^{⊗ n}) = M(P)^n`. -/
theorem minRainsVal_bipartitePow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Matrix (α × β) (α × β) ℂ}
    (hP : P.PosSemidef) (n : ℕ) :
    minRainsVal (bipartitePow P n) = (minRainsVal P) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, bipartitePow_zero]
    apply le_antisymm
    · have hle := minRainsVal_le_of_le
        (P := (1 : Matrix ((Fin 0 → α) × (Fin 0 → β)) ((Fin 0 → α) × (Fin 0 → β)) ℂ)) le_rfl
      rw [partialTranspose_one] at hle
      exact hle.trans Matrix.l2_opNorm_one_le
    · have h1mem : (1 : Matrix ((Fin 0 → α) × (Fin 0 → β)) ((Fin 0 → α) × (Fin 0 → β)) ℂ) ∈
          rainsSet (Fin 0 → α) (Fin 0 → β) := by
        rw [mem_rainsSet_iff]
        refine ⟨PosSemidef.one, ?_⟩
        rw [partialTranspose_one]
        have hdiag : (1 : Matrix ((Fin 0 → α) × (Fin 0 → β)) ((Fin 0 → α) × (Fin 0 → β)) ℂ) =
            diagonal (fun _ => (1 : ℂ)) := Matrix.diagonal_one.symm
        rw [hdiag, traceNorm_diagonal]
        simp
      have hle := le_minRainsVal_of_mem_rainsSet (P := 1) h1mem
      have htr :
          ((1 : Matrix ((Fin 0 → α) × (Fin 0 → β)) ((Fin 0 → α) × (Fin 0 → β)) ℂ) * 1).trace.re =
          1 := by
        simp
      rwa [htr] at hle
  | succ n ih =>
    have h1 : minRainsVal (bipartitePow P 1) = minRainsVal P := by
      have hr := minRainsVal_reindex_prod (finOneArrowEquiv α) (finOneArrowEquiv β)
        (bipartitePow P 1)
      rw [bipartitePow_one_reindex] at hr
      exact hr.symm
    have hadd := minRainsVal_reindex_prod (finAddArrowEquiv α n 1) (finAddArrowEquiv β n 1)
      (bipartitePow P (n + 1))
    rw [bipartitePow_add_reindex,
      minRainsVal_bipartiteKron (posSemidef_bipartitePow hP n) (posSemidef_bipartitePow hP 1),
      ih, h1, ← pow_succ] at hadd
    exact hadd.symm

end Multiplicativity

end Papers.arxiv_2608_12135
