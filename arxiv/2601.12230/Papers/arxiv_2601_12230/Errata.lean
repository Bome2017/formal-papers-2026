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

public import Papers.arxiv_2601_12230.IIDResolvability

/-!
# Source Discrepancy Counterexamples for `arXiv:2601.12230v1`

This module provides explicit, compiling counterexamples on canonical matrix carriers verifying the
three discrepancies documented in `README.md#formalization-notes`:

1. **Missing trace-normalization hypothesis `Tr(E_x) ≤ 1` in Theorem 2
   (Section IV, lines 274 and 294, Eq. (20) lines 560–567 of `arXiv:2601.12230v1`)**:
   On $\mathcal{V} = \mathbb{C}^2$ with $\mathcal{X} = \{0, 1\}$, $E_0 = I_2$, $E_1 = 0$, and
   uniform distribution $p(0) = p(1) = 1/2$, we have $0 \preceq E_x \preceq I_2$ for all $x$,
   exact normalization $\mathrm{Tr}(E_p) = 1 \ge 1 - \tau$, and $M'(0) - M'(1) = M'(0) \succ 0$, so
   the MMWU algorithm selects $x_l = 0$ at every step. Hence $E_{\mathcal{C}} = I_2$ and
   $d_{\mathrm{tr}}(E_p, E_{\mathcal{C}}) = 1/2$, strictly exceeding
   $3\varepsilon + 3\tau + \frac{7}{2}\tau_0 + \sqrt{2\varepsilon + \tau + \tau_0} =
   19/2000 + 1/\sqrt{250} < 1/2$ for $\varepsilon = \tau = \tau_0 = 1/1000$ and $\eta = 1$.
2. **Missing support-inclusion condition `supp(E_x) ⊆ supp(E_p)` in Lemma 6
   (Section IV-A, lines 381–390 and commented note at line 456 of `arXiv:2601.12230v1`)**:
   On $\mathcal{V} = \mathbb{C}^2$ with $\mathcal{X} = \{0, 1\}$,
   $E_0 = \frac{1}{6}\begin{pmatrix}4 & 2 \\ 2 & 1\end{pmatrix}$, $E_1 = \mathrm{diag}(1/2, 0)$,
   and point-mass $p(0) = 0, p(1) = 1$, all Section IV assumptions hold
   ($0 \preceq E_x \preceq I_2$, $\mathrm{Tr}(E_x) \le 1$, and $E_p = E_1 \ne 0$). Yet MMWU runs on
   $\mathrm{supp}(E_p)$ and selects $x_l = 0$ at every step, giving $E_{\mathcal{C}} = E_0$ and
   violating $E_p - E_{\mathcal{C}} \preceq 2\varepsilon E_p$ for every $\varepsilon \in (0, 1/2)$
   when tested against $v = (-1, 2)^T$.
3. **Ambient tensor-space dimension bound in the proof of Theorem 11
   (Section V, line 715 of `arXiv:2601.12230v1`)**:
   For $\dim(\mathcal{H}) = 2$, $n = 3$, maximally mixed state $\rho = \frac{1}{2} I_2$, and
   $\alpha = 4$, Winter's frequency-typical subspace projector $\Pi_{\rho, \alpha}^n$ satisfies
   $\mathrm{rank}(\Pi_{\rho, \alpha}^3) \ge 7 > 6 = 3 \cdot 2 = n \dim(\mathcal{H})$, whereas the
   true upper bound is $\dim(\mathcal{V}) \le \dim(\mathcal{H})^n = 8$.

## Main declarations

- `Papers.arxiv_2601_12230.quantum_hypergraph_soft_covering_without_trace_bound_counterexample`
- `Papers.arxiv_2601_12230.channelOutput_sub_codebookOutput_le_without_support_counterexample`
- `Papers.arxiv_2601_12230.tensor_dim_exceeds_n_mul_dim_counterexample`

## Source correspondence

- Section IV, Theorem 2 (lines 274 and 294; Eq. (20), lines 560–567).
- Section IV-A, Lemma 6 (lines 381–390, 456).
- Section V, proof of Theorem 11 (line 715).
-/

public section

noncomputable section

open Matrix ProbabilityTheory
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_2601_12230

section ErrataCounterexamples

private def counterexampleEdge : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

private def counterexampleDist : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma isProbDist_counterexampleDist : IsProbDist counterexampleDist := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by norm_num [counterexampleDist], ?_⟩
  simp [counterexampleDist]

private lemma counterexampleEdge_zero : counterexampleEdge 0 = 1 := rfl

private lemma counterexampleEdge_one : counterexampleEdge 1 = 0 := rfl

private lemma counterexampleEdge_posSemidef (x : Fin 2) : (counterexampleEdge x).PosSemidef := by
  fin_cases x
  · exact PosSemidef.one
  · exact PosSemidef.zero

private lemma counterexampleEdge_le_one (x : Fin 2) :
    counterexampleEdge x ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases x
  · exact le_rfl
  · rw [Matrix.le_iff, show counterexampleEdge ((fun i ↦ i) ⟨1, by decide⟩) = 0 from rfl,
      sub_zero]
    exact PosSemidef.one

private lemma channelOutput_counterexample_eq :
    channelOutput counterexampleEdge counterexampleDist =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [channelOutput_def, Fin.sum_univ_two, counterexampleDist, counterexampleEdge_zero,
    counterexampleEdge_one]

private lemma highEigenProj_channelOutput_counterexample :
    highEigenProj (channelOutput counterexampleEdge counterexampleDist) (1 / 1000 : ℝ) = 1 := by
  have hEp_pos :
      (channelOutput counterexampleEdge counterexampleDist).PosSemidef :=
    posSemidef_channelOutput counterexampleEdge_posSemidef isProbDist_counterexampleDist.nonneg
  have h1_eq : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      cfc (fun _ : ℝ ↦ (1 : ℝ)) (channelOutput counterexampleEdge counterexampleDist) := by
    rw [← cfc_one ℝ (channelOutput counterexampleEdge counterexampleDist)
      hEp_pos.isHermitian.isSelfAdjoint]
    rfl
  rw [highEigenProj_def, h1_eq]
  refine cfc_congr fun r hr ↦ ?_
  have hr_ge : (1 / 4 : ℝ) ≤ r := by
    have hlow : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤
        channelOutput counterexampleEdge counterexampleDist := by
      rw [Matrix.le_iff, channelOutput_counterexample_eq, ← sub_smul]
      norm_num
      exact PosSemidef.one.smul (by norm_num)
    rw [hEp_pos.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
    rcases hr with ⟨i, rfl⟩
    have hu := (Matrix.le_iff.mp hlow).re_dotProduct_nonneg
      (hEp_pos.isHermitian.eigenvectorBasis i).ofLp
    have h1 : star (hEp_pos.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        (hEp_pos.isHermitian.eigenvectorBasis i).ofLp = 1 := by
      have hn : ⟪hEp_pos.isHermitian.eigenvectorBasis i,
          hEp_pos.isHermitian.eigenvectorBasis i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hEp_pos.isHermitian.eigenvectorBasis.orthonormal.1 i]
        norm_num
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hn
    have heig := hEp_pos.isHermitian.mulVec_eigenvectorBasis i
    have h2 : star (hEp_pos.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        (channelOutput counterexampleEdge counterexampleDist).mulVec
          (hEp_pos.isHermitian.eigenvectorBasis i).ofLp =
        (hEp_pos.isHermitian.eigenvalues i : ℂ) := by
      rw [heig, RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul, h1, smul_eq_mul, mul_one]
      rfl
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
      RCLike.smul_re, h1, h2, RCLike.one_re, mul_one, RCLike.re_to_complex,
      Complex.ofReal_re, sub_nonneg] at hu
    exact hu
  have hthresh : (1 / 1000 : ℝ) / (Fintype.card (Fin 2) : ℝ) < r := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  split_ifs; rfl

private lemma argmaxStrategy_counterexample_eq_zero {F : Matrix (Fin 2) (Fin 2) ℂ}
    (hF : F.IsDensityMatrix) :
    argmaxStrategy
      (softCoveringCost
        (fun x ↦ pinch (highEigenProj (channelOutput counterexampleEdge counterexampleDist)
          (1 / 1000 : ℝ)) (counterexampleEdge x))
        counterexampleDist) F = 0 := by
  have hP₁ : highEigenProj (channelOutput counterexampleEdge counterexampleDist)
      (1 / 1000 : ℝ) = 1 := highEigenProj_channelOutput_counterexample
  have hE'_eq :
      (fun x ↦ pinch (highEigenProj (channelOutput counterexampleEdge counterexampleDist)
        (1 / 1000 : ℝ)) (counterexampleEdge x)) = counterexampleEdge := by
    funext x; rw [hP₁]; simp [pinch_def]
  rw [hE'_eq]
  generalize hEp_def : channelOutput counterexampleEdge counterexampleDist = Ep
  have hEp_eq : Ep = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    hEp_def ▸ channelOutput_counterexample_eq
  have hEp_psd : Ep.PosSemidef :=
    hEp_def ▸ posSemidef_channelOutput counterexampleEdge_posSemidef
      isProbDist_counterexampleDist.nonneg
  let M' := softCoveringCost counterexampleEdge counterexampleDist
  have hM1 : M' 1 = 0 := by
    simp [M', softCoveringCost_def, whitenedEdge_def, counterexampleEdge_one]
  have hM0_eq : M' 0 = Real.exp (-dMax counterexampleEdge counterexampleDist) •
      Ep.hermitianPseudoInverse := by
    simp only [M', softCoveringCost_def, whitenedEdge_def, hEp_def, counterexampleEdge_zero,
      Matrix.mul_one, hermitianInvSqrt_mul_self hEp_psd]
  have hpinv_ge1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ Ep.hermitianPseudoInverse := by
    have hfin := Ep.finite_real_spectrum
    have h1_eq : (1 : Matrix (Fin 2) (Fin 2) ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) Ep := by
      rw [← cfc_one ℝ Ep hEp_psd.isHermitian.isSelfAdjoint]
      rfl
    have hEp_le1 : Ep ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hEp_eq, Matrix.le_iff]
      have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        conv_lhs => arg 1; rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
        rw [← sub_smul]
        norm_num
      rw [hsub]
      exact PosSemidef.one.smul (by norm_num)
    rw [hermitianPseudoInverse_def, h1_eq]
    refine cfc_mono (fun r hr ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    rw [hEp_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
    rcases hr with ⟨i, rfl⟩
    have h1' : star (hEp_psd.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        (hEp_psd.isHermitian.eigenvectorBasis i).ofLp = 1 := by
      have hn : ⟪hEp_psd.isHermitian.eigenvectorBasis i,
          hEp_psd.isHermitian.eigenvectorBasis i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hEp_psd.isHermitian.eigenvectorBasis.orthonormal.1 i]
        norm_num
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hn
    have heig := hEp_psd.isHermitian.mulVec_eigenvectorBasis i
    have h2' : star (hEp_psd.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        Ep.mulVec (hEp_psd.isHermitian.eigenvectorBasis i).ofLp =
        (hEp_psd.isHermitian.eigenvalues i : ℂ) := by
      rw [heig, RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul, h1', smul_eq_mul, mul_one]
      rfl
    have hr_pos : 0 < hEp_psd.isHermitian.eigenvalues i := by
      have hlow : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ Ep := by
        rw [hEp_eq, Matrix.le_iff, ← sub_smul]
        norm_num
        exact PosSemidef.one.smul (by norm_num)
      have hu := (Matrix.le_iff.mp hlow).re_dotProduct_nonneg
        (hEp_psd.isHermitian.eigenvectorBasis i).ofLp
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        map_sub, RCLike.smul_re, h1', h2', RCLike.one_re, mul_one, RCLike.re_to_complex,
        Complex.ofReal_re, sub_nonneg] at hu
      linarith
    have hr_le1 : hEp_psd.isHermitian.eigenvalues i ≤ 1 := by
      have hu := (Matrix.le_iff.mp hEp_le1).re_dotProduct_nonneg
        (hEp_psd.isHermitian.eigenvectorBasis i).ofLp
      simp only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, h1', h2', RCLike.one_re,
        RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg] at hu
      exact hu
    exact (one_le_inv₀ hr_pos).mpr hr_le1
  have hM_ge : (Real.exp (-dMax counterexampleEdge counterexampleDist) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ M' 0 - M' 1 := by
    rw [hM1, sub_zero, hM0_eq, Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hpinv_ge1).smul (Real.exp_pos _).le
  have hF_diff :
      0 ≤ RCLike.re (F * (M' 0 - M' 1 -
        Real.exp (-dMax counterexampleEdge counterexampleDist) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace := by
    have hpsd := Matrix.le_iff.mp hM_ge
    have hsqrt_herm : (CFC.sqrt F).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
    have htr : RCLike.re (F * (M' 0 - M' 1 -
        Real.exp (-dMax counterexampleEdge counterexampleDist) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace =
        RCLike.re (CFC.sqrt F * (M' 0 - M' 1 -
          Real.exp (-dMax counterexampleEdge counterexampleDist) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) * CFC.sqrt F).trace := by
      conv_lhs =>
        rw [← CFC.sqrt_mul_sqrt_self F hF.posSemidef.nonneg,
          Matrix.mul_assoc, trace_mul_comm (CFC.sqrt F)]
    rw [htr]
    have hconj := hpsd.mul_mul_conjTranspose_same (CFC.sqrt F)
    rw [hsqrt_herm.eq] at hconj
    rw [← hconj.traceNorm_eq_re_trace]
    exact traceNorm_nonneg _
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_sub, trace_smul, map_sub, map_sub, RCLike.smul_re, hF.re_trace,
    mul_one] at hF_diff
  have hdiff_pos : 0 < RCLike.re (F * M' 0).trace - RCLike.re (F * M' 1).trace := by
    linarith [Real.exp_pos (-dMax counterexampleEdge counterexampleDist)]
  have hmax := le_re_trace_mul_argmaxStrategy M' F 0
  generalize hx : argmaxStrategy M' F = x at hmax ⊢
  fin_cases x
  · rfl
  · change RCLike.re (F * M' 0).trace ≤ RCLike.re (F * M' 1).trace at hmax
    linarith

/-- **Counterexample to unnormalized Theorem 2 (Section IV,
lines 274 and 294 of `arXiv:2601.12230v1`)**:
Without the trace bound $\mathrm{Tr}(E_x) \le 1$, choosing $E_0 = I_2$ and $E_1 = 0$ on
$\mathcal{V} = \mathbb{C}^2$ with uniform distribution $p(0) = p(1) = 1/2$,
$\varepsilon = \tau = \tau_0 = 1/1000$, and $\eta = 1$ satisfies every hypothesis stated in
Theorem 2 of `arXiv:2601.12230v1` ($0 \preceq E_x \preceq \eta \mathbf{1}$ and exact trace
normalization $\mathrm{Tr}(E_p) = 1 \ge 1 - \tau$), yet for codebook size $L = 10^{10}$ the MMWU
algorithm selects $x_l = 0$ at every step, giving $E_{\mathcal{C}} = I_2$ and
$d_{\mathrm{tr}}(E_p, E_{\mathcal{C}}) = 1/2 >
3\varepsilon + 3\tau + \frac{7}{2}\tau_0 + \sqrt{2\varepsilon + \tau + \tau_0}$. -/
theorem quantum_hypergraph_soft_covering_without_trace_bound_counterexample :
    ∃ (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ) (ε τ τ₀ η : ℝ) (L : ℕ),
      ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      τ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      τ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2 - τ) ∧
      0 < η ∧
      IsProbDist p ∧
      (∀ x, (E x).PosSemidef) ∧
      (∀ x, E x ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ x, E x ≤ η • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      RCLike.re (channelOutput E p).trace = 1 ∧
      1 - τ ≤ RCLike.re (channelOutput E p).trace ∧
      0 < L ∧
      η * (Fintype.card (Fin 2) : ℝ) * Real.log (Fintype.card (Fin 2)) / (ε ^ 2 * τ₀) ≤ L ∧
      3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) <
        Matrix.traceDist (channelOutput E p)
          (codebookOutput E (softCoveringPinchedCodebook ε τ₀ E p L)) := by
  have htr1 : RCLike.re (channelOutput counterexampleEdge counterexampleDist).trace = 1 := by
    rw [channelOutput_counterexample_eq, trace_smul, RCLike.smul_re, trace_one, Fintype.card_fin]
    norm_num
  refine ⟨counterexampleEdge, counterexampleDist, 1 / 1000, 1 / 1000, 1 / 1000, 1, 10 ^ 10,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    zero_lt_one, isProbDist_counterexampleDist, counterexampleEdge_posSemidef,
    counterexampleEdge_le_one,
    fun x ↦ by simpa only [one_smul] using counterexampleEdge_le_one x, htr1, by linarith,
    by norm_num, ?_, ?_⟩
  · have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos zero_lt_two
        _ = 1 := by norm_num
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [one_mul, div_le_iff₀ (by norm_num)]
    have h2log : 2 * Real.log 2 ≤ 2 := by linarith
    refine h2log.trans ?_
    push_cast
    norm_num
  · have hC_all : ∀ l : Fin (10 ^ 10),
        softCoveringPinchedCodebook (1 / 1000 : ℝ) (1 / 1000 : ℝ)
          counterexampleEdge counterexampleDist (10 ^ 10) l = 0 := by
      intro l
      rw [softCoveringPinchedCodebook_def, softCoveringCodebook_def]
      dsimp only
      set E' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
        pinch (highEigenProj (channelOutput counterexampleEdge counterexampleDist)
          (1 / 1000 : ℝ)) (counterexampleEdge x)
      have hP₁ : highEigenProj (channelOutput counterexampleEdge counterexampleDist)
          (1 / 1000 : ℝ) = 1 := highEigenProj_channelOutput_counterexample
      have hEp'_eq : channelOutput E' counterexampleDist =
          channelOutput counterexampleEdge counterexampleDist := by
        dsimp only [E']
        rw [hP₁]
        simp [channelOutput_def, pinch_def]
      have hEp'_ne : channelOutput E' counterexampleDist ≠ 0 := by
        rw [hEp'_eq, channelOutput_counterexample_eq]
        intro h0
        have h00 := congrFun (congrFun h0 0) 0
        simp at h00
      have hEp'_herm : (channelOutput E' counterexampleDist).IsHermitian :=
        (posSemidef_channelOutput
          (fun x ↦ posSemidef_pinch (isStarProjection_highEigenProj _ _).isHermitian
            (counterexampleEdge_posSemidef x))
          isProbDist_counterexampleDist.nonneg).isHermitian
      have hP_proj : IsStarProjection (channelOutput E' counterexampleDist).hermitianRangeProj :=
        isStarProjection_hermitianRangeProj _
      have hP_ne : (channelOutput E' counterexampleDist).hermitianRangeProj ≠ 0 :=
        hermitianRangeProj_ne_zero hEp'_herm hEp'_ne
      have hM_herm : ∀ l' < l.1,
          (softCoveringCost E' counterexampleDist
            (softCoveringSeq (1 / 1000 : ℝ) E' counterexampleDist l')).IsHermitian :=
        fun l' _ ↦ isHermitian_softCoveringCost counterexampleDist
          (posSemidef_pinch (isStarProjection_highEigenProj _ _).isHermitian
            (counterexampleEdge_posSemidef _)).isHermitian
      have hF :
          (mmwuSubspaceState (channelOutput E' counterexampleDist).hermitianRangeProj
            (1 / 1000 : ℝ) (softCoveringCost E' counterexampleDist)
            (softCoveringSeq (1 / 1000 : ℝ) E' counterexampleDist) l.1).IsDensityMatrix :=
        isDensityMatrix_mmwuSubspaceState hP_proj hP_ne (1 / 1000 : ℝ) hM_herm
      rw [softCoveringSeq_apply]
      exact argmaxStrategy_counterexample_eq_zero hF
    have hEc_eq :
        codebookOutput counterexampleEdge
          (softCoveringPinchedCodebook (1 / 1000 : ℝ) (1 / 1000 : ℝ)
            counterexampleEdge counterexampleDist (10 ^ 10)) = 1 := by
      rw [codebookOutput_def]
      simp_rw [hC_all, counterexampleEdge_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      norm_num
    rw [hEc_eq, channelOutput_counterexample_eq, traceDist_eq_half_traceNorm,
      ← neg_sub (1 : Matrix (Fin 2) (Fin 2) ℂ), traceNorm_neg]
    have hdiff_eq : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      conv_lhs => arg 1; rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
      rw [← sub_smul]
      norm_num
    rw [hdiff_eq]
    have hhalf_psd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
      PosSemidef.one.smul (by norm_num)
    rw [hhalf_psd.traceNorm_eq_re_trace, trace_smul, RCLike.smul_re, trace_one, Fintype.card_fin]
    have hsqrt : Real.sqrt (2 * (1 / 1000 : ℝ) + 1 / 1000 + 1 / 1000) ≤ 1 / 10 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      norm_num
    norm_num at *
    linarith

/-- **Counterexample to the intermediate dimension inequality in the proof of Theorem 11
(line 715 of `arXiv:2601.12230v1`)**:
For $\dim(\mathcal{H}) = 2$, $n = 3$, maximally mixed state $\rho = \frac{1}{2} I_2$, and
$\alpha = 4$, Winter's frequency-typical projector $\Pi_{\rho, \alpha}^3$ on
$\mathcal{H}^{\otimes 3}$ has $\mathrm{rank}(\Pi_{\rho, \alpha}^3) \ge 7 > 6 = 3 \dim(\mathcal{H})$,
directly refuting $\dim(\mathcal{V}) \le n \dim(\mathcal{H})$ for the typical subspace
$\mathcal{V} = \mathrm{range}(\Pi_{W_T, \alpha\sqrt{|\mathcal{X}|}}^n)$. -/
theorem tensor_dim_exceeds_n_mul_dim_counterexample :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ),
      ρ.IsDensityMatrix ∧ 0 < α ∧
      3 * Fintype.card (Fin 2) < (typicalProj ρ α 3).rank := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1
  have hρ : ρ.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨PosSemidef.one.smul (by norm_num), ?_⟩
    simp [ρ, Matrix.trace_smul, Fintype.card_fin]
  have hts : tensorState ρ 3 =
      (1 / 8 : ℝ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) := by
    rw [tensorState_def]
    ext i j
    simp only [Matrix.piKronecker_apply, ρ, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    · have hk : ∃ k : Fin 3, i k ≠ j k := by
        by_contra h
        push Not at h
        exact hij (funext h)
      obtain ⟨k, hk⟩ := hk
      simp only [hij, ↓reduceIte, mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have hge := re_trace_typicalProj_mul_tensorState_ge hρ (by norm_num : (0 : ℝ) < 4) 3
  rw [hts, Matrix.mul_smul, Matrix.mul_one, trace_smul, RCLike.smul_re,
    isStarProjection_re_trace_eq_rank (isStarProjection_typicalProj ρ 4 3),
    Fintype.card_fin] at hge
  norm_num at hge
  have hrk : 7 ≤ (typicalProj ρ 4 3).rank := by
    have hrk_real : (7 : ℝ) ≤ ((typicalProj ρ 4 3).rank : ℝ) := by linarith
    exact_mod_cast hrk_real
  exact ⟨ρ, 4, hρ, by norm_num, by simp only [Fintype.card_fin]; omega⟩

private def suppProj0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0])

private def lem6Edge : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => (1 / 6 : ℝ) • Matrix.vecMulVec ![(2 : ℂ), 1] (star ![(2 : ℂ), 1])
  | ⟨1, _⟩ => (1 / 2 : ℝ) • suppProj0

private def lem6Dist : Fin 2 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

private lemma lem6Dist_isProbDist : IsProbDist lem6Dist := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · fin_cases x <;> norm_num [lem6Dist]
  · simp [Fin.sum_univ_two, lem6Dist]

private lemma lem6Edge_zero :
    lem6Edge 0 = (1 / 6 : ℝ) • Matrix.vecMulVec ![(2 : ℂ), 1] (star ![(2 : ℂ), 1]) := rfl

private lemma lem6Edge_one : lem6Edge 1 = (1 / 2 : ℝ) • suppProj0 := rfl

private lemma lem6Edge_posSemidef (x : Fin 2) : (lem6Edge x).PosSemidef := by
  fin_cases x
  · rw [show lem6Edge ((fun i ↦ i) ⟨0, by decide⟩) = lem6Edge 0 from rfl, lem6Edge_zero]
    exact (posSemidef_vecMulVec_self_star _).smul (by norm_num)
  · rw [show lem6Edge ((fun i ↦ i) ⟨1, by decide⟩) = lem6Edge 1 from rfl, lem6Edge_one]
    exact (posSemidef_vecMulVec_self_star _).smul (by norm_num)

private lemma lem6Edge_re_trace_le_one (x : Fin 2) : RCLike.re (lem6Edge x).trace ≤ 1 := by
  fin_cases x
  · rw [show lem6Edge ((fun i ↦ i) ⟨0, by decide⟩) = lem6Edge 0 from rfl, lem6Edge_zero,
      trace_smul, RCLike.smul_re, trace_vecMulVec]
    norm_num [dotProduct, Fin.sum_univ_two]
  · rw [show lem6Edge ((fun i ↦ i) ⟨1, by decide⟩) = lem6Edge 1 from rfl, lem6Edge_one,
      suppProj0, trace_smul, RCLike.smul_re, trace_vecMulVec]
    norm_num [dotProduct, Fin.sum_univ_two]

private lemma lem6Edge_le_one (x : Fin 2) :
    lem6Edge x ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.le_iff]
  fin_cases x
  · have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℂ) - lem6Edge 0 =
        (1 / 6 : ℝ) • (Matrix.vecMulVec ![(1 : ℂ), -2] (star ![(1 : ℂ), -2]) + 1) := by
      ext i j
      simp only [lem6Edge_zero, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
        Complex.real_smul]
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num
    rw [show lem6Edge ((fun i ↦ i) ⟨0, by decide⟩) = lem6Edge 0 from rfl, hdiff]
    exact ((posSemidef_vecMulVec_self_star _).add PosSemidef.one).smul (by norm_num)
  · have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℂ) - lem6Edge 1 =
        (1 / 2 : ℝ) • suppProj0 + Matrix.vecMulVec ![(0 : ℂ), 1] (star ![(0 : ℂ), 1]) := by
      ext i j
      simp only [lem6Edge_one, suppProj0, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
        Complex.real_smul]
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]
      norm_num
    rw [show lem6Edge ((fun i ↦ i) ⟨1, by decide⟩) = lem6Edge 1 from rfl, hdiff]
    exact ((posSemidef_vecMulVec_self_star _).smul (by norm_num)).add
      (posSemidef_vecMulVec_self_star _)

private lemma channelOutput_lem6_eq :
    channelOutput lem6Edge lem6Dist = (1 / 2 : ℝ) • suppProj0 := by
  simp [channelOutput_def, Fin.sum_univ_two, lem6Dist, lem6Edge_one]

private lemma channelOutput_lem6_ne_zero : channelOutput lem6Edge lem6Dist ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  rw [channelOutput_lem6_eq] at h00
  simp only [suppProj0, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.real_smul, Matrix.zero_apply, Matrix.cons_val_zero, star_one, mul_one] at h00
  norm_num at h00

private lemma suppProj0_le_one : suppProj0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.le_iff]
  have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℂ) - suppProj0 =
      Matrix.vecMulVec ![(0 : ℂ), 1] (star ![(0 : ℂ), 1]) := by
    ext i j
    simp only [suppProj0, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def]
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiff]
  exact posSemidef_vecMulVec_self_star _

private lemma suppProj0_mulVec (w : Fin 2 → ℂ) : suppProj0 *ᵥ w = ![w 0, 0] := by
  ext i
  simp only [suppProj0, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma spectrum_channelOutput_lem6 {r : ℝ}
    (hr : r ∈ spectrum ℝ (channelOutput lem6Edge lem6Dist)) : r = 0 ∨ r = 1 / 2 := by
  have hEp_herm : (channelOutput lem6Edge lem6Dist).IsHermitian :=
    (posSemidef_channelOutput lem6Edge_posSemidef lem6Dist_isProbDist.nonneg).isHermitian
  rw [hEp_herm.spectrum_real_eq_range_eigenvalues] at hr
  rcases hr with ⟨i, rfl⟩
  set v : Fin 2 → ℂ := (hEp_herm.eigenvectorBasis i).ofLp
  have hv1 : star v ⬝ᵥ v = 1 := by
    have hn : ⟪hEp_herm.eigenvectorBasis i, hEp_herm.eigenvectorBasis i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hEp_herm.eigenvectorBasis.orthonormal.1 i]
      norm_num
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hn
  have heig : (1 / 2 : ℝ) • (suppProj0 *ᵥ v) = (hEp_herm.eigenvalues i : ℂ) • v := by
    rw [← Matrix.smul_mulVec, ← channelOutput_lem6_eq]
    simpa [v, RCLike.real_smul_eq_coe_smul] using hEp_herm.mulVec_eigenvectorBasis i
  rw [suppProj0_mulVec] at heig
  have heig0 := congrFun heig 0
  have heig1 := congrFun heig 1
  simp only [Pi.smul_apply, Complex.real_smul, Matrix.cons_val_zero, smul_eq_mul] at heig0
  simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_zero,
    smul_eq_mul] at heig1
  by_cases hv0 : v 0 = 0
  · have hv1_ne : v 1 ≠ 0 := by
      intro hv1_z
      simp [dotProduct, Fin.sum_univ_two, v, hv0, hv1_z] at hv1
    exact Or.inl (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp heig1.symm).resolve_right hv1_ne))
  · have hcoe : (hEp_herm.eigenvalues i : ℂ) = ↑(1 / 2 : ℝ) := mul_right_cancel₀ hv0 heig0.symm
    exact Or.inr (Complex.ofReal_inj.mp hcoe)

private lemma hermitianRangeProj_channelOutput_lem6 :
    (channelOutput lem6Edge lem6Dist).hermitianRangeProj = suppProj0 := by
  set Ep := channelOutput lem6Edge lem6Dist
  have hEp_herm : Ep.IsHermitian :=
    (posSemidef_channelOutput lem6Edge_posSemidef lem6Dist_isProbDist.nonneg).isHermitian
  have hfin := Ep.finite_real_spectrum
  rw [hermitianRangeProj_eq_cfc_indicator hEp_herm]
  have hcongr : cfc (({0}ᶜ : Set ℝ).indicator 1) Ep =
      cfc (fun x : ℝ ↦ (2 : ℝ) • x) Ep := by
    refine cfc_congr fun r hr ↦ ?_
    rcases spectrum_channelOutput_lem6 hr with rfl | rfl
    · simp
    · simp
  rw [hcongr, cfc_smul (2 : ℝ) (fun x : ℝ ↦ x) Ep (hfin.continuousOn _),
    cfc_id' ℝ Ep hEp_herm.isSelfAdjoint]
  dsimp only [Ep]
  rw [channelOutput_lem6_eq, smul_smul]
  norm_num

private lemma hermitianInvSqrt_channelOutput_lem6 :
    hermitianInvSqrt (channelOutput lem6Edge lem6Dist) = Real.sqrt 2 • suppProj0 := by
  set Ep := channelOutput lem6Edge lem6Dist
  have hEp_herm : Ep.IsHermitian :=
    (posSemidef_channelOutput lem6Edge_posSemidef lem6Dist_isProbDist.nonneg).isHermitian
  have hfin := Ep.finite_real_spectrum
  rw [hermitianInvSqrt_def]
  have hcongr : cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) Ep =
      cfc (fun x : ℝ ↦ (2 * Real.sqrt 2 : ℝ) • x) Ep := by
    refine cfc_congr fun r hr ↦ ?_
    rcases spectrum_channelOutput_lem6 hr with rfl | rfl
    · simp
    · have hhalf : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
        rw [← Real.sqrt_inv]
        norm_num
      rw [smul_eq_mul, hhalf]
      ring
  rw [hcongr, cfc_smul (2 * Real.sqrt 2 : ℝ) (fun x : ℝ ↦ x) Ep (hfin.continuousOn _),
    cfc_id' ℝ Ep hEp_herm.isSelfAdjoint]
  dsimp only [Ep]
  rw [channelOutput_lem6_eq, smul_smul, show (2 * Real.sqrt 2 : ℝ) * (1 / 2) = Real.sqrt 2 by ring]

private lemma whitenedEdge_lem6_zero :
    whitenedEdge lem6Edge lem6Dist 0 = (4 / 3 : ℝ) • suppProj0 := by
  rw [whitenedEdge_def, hermitianInvSqrt_channelOutput_lem6, lem6Edge_zero]
  have hmat : suppProj0 * Matrix.vecMulVec ![(2 : ℂ), 1] (star ![(2 : ℂ), 1]) * suppProj0 =
      (4 : ℝ) • suppProj0 := by
    ext i j
    simp only [suppProj0, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def, Complex.real_smul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]
    norm_num
  simp only [smul_mul_assoc, mul_smul_comm, hmat, smul_smul]
  have hcoef : Real.sqrt 2 * (1 / 6 * Real.sqrt 2 * 4) = 4 / 3 := by
    calc Real.sqrt 2 * (1 / 6 * Real.sqrt 2 * 4)
        = (Real.sqrt 2 * Real.sqrt 2) * (4 / 6 : ℝ) := by ring
      _ = 2 * (4 / 6 : ℝ) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 4 / 3 := by norm_num
  rw [hcoef]

private lemma whitenedEdge_lem6_one :
    whitenedEdge lem6Edge lem6Dist 1 = suppProj0 := by
  rw [whitenedEdge_def, hermitianInvSqrt_channelOutput_lem6, lem6Edge_one]
  have hmat : suppProj0 * suppProj0 * suppProj0 = suppProj0 := by
    ext i j
    simp only [suppProj0, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  simp only [smul_mul_assoc, mul_smul_comm, hmat, smul_smul]
  have hcoef : Real.sqrt 2 * (1 / 2 * Real.sqrt 2) = 1 := by
    calc Real.sqrt 2 * (1 / 2 * Real.sqrt 2)
        = (Real.sqrt 2 * Real.sqrt 2) * (1 / 2 : ℝ) := by ring
      _ = 2 * (1 / 2 : ℝ) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 1 := by norm_num
  rw [hcoef, one_smul]

private lemma maxLambdaCost_lem6_eq : maxLambdaCost lem6Edge lem6Dist = 4 / 3 := by
  have hle : maxLambdaCost lem6Edge lem6Dist ≤ 4 / 3 := by
    rw [maxLambdaCost_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    split_ifs with hx
    · refine maxEigenvalue_le_of_le_smul_one hx ?_
      fin_cases x
      · rw [show whitenedEdge lem6Edge lem6Dist ((fun i ↦ i) ⟨0, by decide⟩) =
            whitenedEdge lem6Edge lem6Dist 0 from rfl, whitenedEdge_lem6_zero]
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp suppProj0_le_one).smul (by norm_num)
      · rw [show whitenedEdge lem6Edge lem6Dist ((fun i ↦ i) ⟨1, by decide⟩) =
            whitenedEdge lem6Edge lem6Dist 1 from rfl, whitenedEdge_lem6_one]
        refine suppProj0_le_one.trans ?_
        rw [Matrix.le_iff]
        have hsub : (4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = (1 / 3 : ℝ) • 1 := by
          conv_lhs => arg 2; rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
          rw [← sub_smul]
          norm_num
        rw [hsub]
        exact PosSemidef.one.smul (by norm_num)
    · norm_num
  have hge : 4 / 3 ≤ maxLambdaCost lem6Edge lem6Dist := by
    have h0 := whitenedEdge_le_maxLambdaCost_smul_one (E := lem6Edge) lem6Dist
      (lem6Edge_posSemidef 0).isHermitian
    rw [whitenedEdge_lem6_zero, Matrix.le_iff] at h0
    have hdot := h0.re_dotProduct_nonneg ![(1 : ℂ), 0]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
      Complex.real_smul] at hdot
    norm_num [suppProj0, dotProduct, mulVec, vecMulVec_apply, Fin.sum_univ_two] at hdot
    linarith
  exact le_antisymm hle hge

private lemma exp_neg_dMax_lem6_eq : Real.exp (-dMax lem6Edge lem6Dist) = 3 / 4 := by
  rw [dMax_def, maxLambdaCost_lem6_eq, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private lemma softCoveringCost_lem6_zero :
    softCoveringCost lem6Edge lem6Dist 0 = suppProj0 := by
  rw [softCoveringCost_def, exp_neg_dMax_lem6_eq, whitenedEdge_lem6_zero, smul_smul]
  norm_num

private lemma softCoveringCost_lem6_one :
    softCoveringCost lem6Edge lem6Dist 1 = (3 / 4 : ℝ) • suppProj0 := by
  rw [softCoveringCost_def, exp_neg_dMax_lem6_eq, whitenedEdge_lem6_one]

private lemma argmaxStrategy_lem6_eq_zero {F : Matrix (Fin 2) (Fin 2) ℂ}
    (hF : F.IsDensityMatrix) (hFP : F * suppProj0 = F) :
    argmaxStrategy (softCoveringCost lem6Edge lem6Dist) F = 0 := by
  have h0 : RCLike.re (F * softCoveringCost lem6Edge lem6Dist 0).trace = 1 := by
    rw [softCoveringCost_lem6_zero, hFP, hF.re_trace]
  have h1 : RCLike.re (F * softCoveringCost lem6Edge lem6Dist 1).trace = 3 / 4 := by
    rw [softCoveringCost_lem6_one, mul_smul_comm, trace_smul, RCLike.smul_re, hFP, hF.re_trace,
      mul_one]
  have hmax := le_re_trace_mul_argmaxStrategy (softCoveringCost lem6Edge lem6Dist) F 0
  generalize hx : argmaxStrategy (softCoveringCost lem6Edge lem6Dist) F = x at hmax ⊢
  fin_cases x
  · rfl
  · change RCLike.re (F * softCoveringCost lem6Edge lem6Dist 0).trace ≤
      RCLike.re (F * softCoveringCost lem6Edge lem6Dist 1).trace at hmax
    linarith

/-- **Counterexample to Lemma 6 (Section IV-A,
`main.tex:381–390, 456`) without support inclusion**:
even under all standing assumptions of Section IV (`IsProbDist p`, `0 ≤ E x ≤ 1`,
`RCLike.re (E x).trace ≤ 1`, and `channelOutput E p ≠ 0`), omitting the support-inclusion
condition $\mathrm{supp}(E_x) \subseteq \mathrm{supp}(E_p)$ (`hsupp`) falsifies
$E_p - E_{\mathcal{C}} \preceq 2\varepsilon E_p$ for every $\varepsilon \in (0, 1/2)$. -/
theorem channelOutput_sub_codebookOutput_le_without_support_counterexample :
    ∃ (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ),
      IsProbDist p ∧
      (∀ x, (E x).PosSemidef) ∧
      (∀ x, E x ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ x, RCLike.re (E x).trace ≤ 1) ∧
      channelOutput E p ≠ 0 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ L : ℕ,
        0 < L ∧
        Real.exp (dMax E p) * Real.log (Fintype.card (Fin 2)) / ε ^ 2 ≤ L ∧
        ¬ (channelOutput E p - codebookOutput E (softCoveringCodebook ε E p L) ≤
          (2 * ε) • channelOutput E p) := by
  refine ⟨lem6Edge, lem6Dist, lem6Dist_isProbDist, lem6Edge_posSemidef, lem6Edge_le_one,
    lem6Edge_re_trace_le_one, channelOutput_lem6_ne_zero, fun ε hε ↦ ?_⟩
  let L : ℕ := Nat.ceil (Real.exp (dMax lem6Edge lem6Dist) *
    Real.log (Fintype.card (Fin 2)) / ε ^ 2) + 1
  have hL0 : 0 < L := Nat.succ_pos _
  have hL_ge : Real.exp (dMax lem6Edge lem6Dist) * Real.log (Fintype.card (Fin 2)) / ε ^ 2 ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨L, hL0, hL_ge, fun hle ↦ ?_⟩
  have hseq_all : ∀ l : Fin L, softCoveringCodebook ε lem6Edge lem6Dist L l = 0 := fun l ↦ by
    rw [softCoveringCodebook_def]
    dsimp only
    rw [softCoveringSeq_apply]
    set P := (channelOutput lem6Edge lem6Dist).hermitianRangeProj
    have hP_eq : P = suppProj0 := hermitianRangeProj_channelOutput_lem6
    have hP_proj : IsStarProjection P := isStarProjection_hermitianRangeProj _
    have hEp_herm : (channelOutput lem6Edge lem6Dist).IsHermitian :=
      (posSemidef_channelOutput lem6Edge_posSemidef lem6Dist_isProbDist.nonneg).isHermitian
    have hP_ne : P ≠ 0 := hermitianRangeProj_ne_zero hEp_herm channelOutput_lem6_ne_zero
    have hM_herm : ∀ l' < l.1,
        (softCoveringCost lem6Edge lem6Dist (softCoveringSeq ε lem6Edge lem6Dist l')).IsHermitian :=
      fun l' _ ↦ isHermitian_softCoveringCost lem6Dist (lem6Edge_posSemidef _).isHermitian
    have hF : (mmwuSubspaceState P ε (softCoveringCost lem6Edge lem6Dist)
        (softCoveringSeq ε lem6Edge lem6Dist) l.1).IsDensityMatrix :=
      isDensityMatrix_mmwuSubspaceState hP_proj hP_ne ε hM_herm
    have hFP : mmwuSubspaceState P ε (softCoveringCost lem6Edge lem6Dist)
        (softCoveringSeq ε lem6Edge lem6Dist) l.1 * suppProj0 =
        mmwuSubspaceState P ε (softCoveringCost lem6Edge lem6Dist)
        (softCoveringSeq ε lem6Edge lem6Dist) l.1 := by
      simpa only [← hP_eq] using mmwuSubspaceState_mul_proj hP_proj ε
        (softCoveringCost lem6Edge lem6Dist) (softCoveringSeq ε lem6Edge lem6Dist) l.1
    exact argmaxStrategy_lem6_eq_zero hF hFP
  have hEc_eq : codebookOutput lem6Edge (softCoveringCodebook ε lem6Edge lem6Dist L) =
      lem6Edge 0 := by
    have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
    rw [codebookOutput_def]
    simp_rw [hseq_all]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hL', one_smul]
  rw [hEc_eq, Matrix.le_iff] at hle
  have hdiff_eq : (2 * ε) • channelOutput lem6Edge lem6Dist -
      (channelOutput lem6Edge lem6Dist - lem6Edge 0) =
      lem6Edge 0 - (1 - 2 * ε) • channelOutput lem6Edge lem6Dist := by
    rw [sub_smul, one_smul]
    abel
  rw [hdiff_eq] at hle
  have hdot := hle.re_dotProduct_nonneg ![(-1 : ℂ), 2]
  rw [channelOutput_lem6_eq, lem6Edge_zero, smul_smul, sub_mulVec, smul_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, map_sub, RCLike.smul_re, RCLike.smul_re]
    at hdot
  simp only [suppProj0, dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    Fin.sum_univ_two] at hdot
  simp at hdot
  linarith [hε.2]

end ErrataCounterexamples

end Papers.arxiv_2601_12230
