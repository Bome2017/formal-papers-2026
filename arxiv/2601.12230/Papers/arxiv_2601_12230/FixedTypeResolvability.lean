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

public import Papers.arxiv_2601_12230.TypicalProjector

/-!
# Fixed-Type Classical-Quantum Channel Resolvability (Theorem 2)

This module formalizes Section V of `arXiv:2601.12230v1`, culminating in Theorem 2:

1. **Isometric subspace compression (`exists_rangeProjectionIsometry`)**:
   Using `IsStarProjection.exists_orthonormal_sum_vecMulVec`
   (`PaperLib.Analysis.Matrix.HermitianSpectralCount`), every orthogonal projection
   `P : Matrix V V ℂ` factors as `P = U * Uᴴ` for an isometry `U : Matrix V (Fin P.rank) ℂ`
   (`Uᴴ * U = 1`). Conjugation `B ↦ U * B * Uᴴ` preserves trace norm
   (`traceNorm_conj_of_conjTranspose_mul_self`) and trace distance
   (`Matrix.traceDist_conj_of_conjTranspose_mul_self`), compressing the vertex space to the range of
   $\Pi_{W_T, \alpha\sqrt{|\mathcal{X}|}}^n$.
2. **Gentle Measurement approximation of `edgeQ` (`traceNorm_edgeQ_sub_channelTensorState_le`)**:
   For $x^n \in \mathcal{X}_T^n$ and $\alpha = \sqrt{2 \dim(\mathcal{H}) |\mathcal{X}| / \tau}$,
   applying Lemma 8 (Eqs. 26 and 28), Lemma 9 (`re_trace_edgeQ_ge`), and the Gentle Measurement
   lemma yields $\|Q_{x^n} - W_{x^n}\|_1 \le 2\sqrt{\tau} + \sqrt{2\tau}$.
3. **Theorem 2 (`fixedTypeResolvabilityCodebook`,
   `quantum_channel_resolvability_for_fixed_type`)**:
   Compressing the edges $Q_{x^n}$ onto $\mathrm{range}(\Pi_{W_T, \alpha\sqrt{|\mathcal{X}|}}^n)$,
   applying Theorem 1 (`quantum_hypergraph_soft_covering`) with
   $\dim(\mathcal{V}) = \mathrm{rank}(P_2) \le \min\{\dim(\mathcal{H})^n,
   \exp(n H(W_T) + \frac{1}{e}\dim(\mathcal{H})\sqrt{|\mathcal{X}|}\alpha\sqrt{n})\}$
   and $\eta = \exp(-n H(W|T) + \frac{1}{e}\dim(\mathcal{H})|\mathcal{X}|\alpha\sqrt{n})$,
   lifting back to $(\mathbb{C}^d)^{\otimes n}$, and applying the triangle inequality constructs an
   MMWU codebook $\mathcal{C}_n^T$ of size $L_n^T$ satisfying Eqs. (31)–(32).

## Main declarations

- `Papers.arxiv_2601_12230.exists_rangeProjectionIsometry`
- `Papers.arxiv_2601_12230.traceNorm_conj_of_conjTranspose_mul_self`
- `Papers.arxiv_2601_12230.traceNorm_edgeQ_sub_channelTensorState_le`
- `Papers.arxiv_2601_12230.fixedTypeResolvabilityCodebook`
- `Papers.arxiv_2601_12230.quantum_channel_resolvability_for_fixed_type`

## Source correspondence

- Section V, Eqs. (31)–(35) and Theorem 2.

## Formalization Notes

- In `arXiv:2601.12230v1`, line 715 of the proof of Theorem 2 states
  $\dim(\mathcal{V}) \le n \dim(\mathcal{H})$ rather than
  $\dim(\mathcal{V}) \le \dim(\mathcal{H})^n$; the formalization uses the true bound
  $\mathrm{rank}(P_2) \le \dim(\mathcal{H})^n$ so that
  $\ln \dim(\mathcal{V}) \le n \ln \dim(\mathcal{H})$ holds unconditionally. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### 1. Isometric Compression onto the Range of an Orthogonal Projection -/

section SubspaceIsometry

/-- Every orthogonal projection `P : Matrix V V ℂ` admits an isometry `U : Matrix V (Fin P.rank) ℂ`
(`Uᴴ * U = 1`) whose range projection is `U * Uᴴ = P`. -/
theorem exists_rangeProjectionIsometry {V : Type*} [Fintype V]
    {P : Matrix V V ℂ} (hP : IsStarProjection P) :
    ∃ U : Matrix V (Fin P.rank) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = P := by
  classical
  obtain ⟨v, hv, hP_eq⟩ := hP.exists_orthonormal_sum_vecMulVec
  let U : Matrix V (Fin P.rank) ℂ := Matrix.of fun a k ↦ (v k).ofLp a
  refine ⟨U, ?_, ?_⟩
  · ext k l
    simp only [U, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]
    have hkl : ∑ a : V, (starRingEnd ℂ) ((v k).ofLp a) * (v l).ofLp a = ⟪v k, v l⟫_ℂ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply']
    rw [hkl]
    by_cases h : k = l
    · subst h
      have h1 : ⟪v k, v k⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv.1 k]
      rw [h1, one_apply_eq]
    · rw [hv.2 h, one_apply_ne h]
  · have hUU : U * Uᴴ = ∑ k, vecMulVec (v k).ofLp (star (v k).ofLp) := by
      ext a b
      simp only [U, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
        vecMulVec_apply, Pi.star_apply]
    rw [hUU, ← hP_eq]

/-- Conjugating a matrix `B : Matrix m m ℂ` by an isometry `U : Matrix V m ℂ`
(`Uᴴ * U = 1`) preserves the trace norm: `(U * B * Uᴴ).traceNorm = B.traceNorm`. -/
theorem traceNorm_conj_of_conjTranspose_mul_self {V m : Type*} [Fintype V]
    [Fintype m] [DecidableEq m] {U : Matrix V m ℂ} (hU : Uᴴ * U = 1) (B : Matrix m m ℂ) :
    (U * B * Uᴴ).traceNorm = B.traceNorm := by
  classical
  rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm]
  exact Matrix.schattenNorm_one_conj_of_conjTranspose_mul_self hU B

end SubspaceIsometry

/-! ### 2. Gentle Measurement Bound Between `edgeQ` and `channelTensorState` -/

section EdgeQApproximation

private lemma traceNorm_sub_comm {V : Type*} [Fintype V] (A B : Matrix V V ℂ) :
    (A - B).traceNorm = (B - A).traceNorm := by
  rw [← neg_sub B A, traceNorm_neg]

/-- **Gentle Measurement bound for $Q_{x^n}$ (proof of Theorem 2, line 720)**:
for a C-Q channel `W`, `0 < α`, and $x^n \in \mathcal{X}_T^n$,
$$\|Q_{x^n} - W_{x^n}\|_1 \le 2\sqrt{\frac{2\dim(\mathcal{H})|\mathcal{X}|}{\alpha^2}} +
\sqrt{\frac{4\dim(\mathcal{H})|\mathcal{X}|}{\alpha^2}}.$$ -/
theorem traceNorm_edgeQ_sub_channelTensorState_le {X d : Type*} [Fintype X] [DecidableEq X]
    [Fintype d] [DecidableEq d] {W : X → Matrix d d ℂ} (hW : IsCQChannel W) {α : ℝ} (hα : 0 < α)
    {n : ℕ} {T : X → ℝ} {xSeq : Fin n → X} (hx : xSeq ∈ typeClass n T) :
    (edgeQ W α n T xSeq - channelTensorState W xSeq).traceNorm ≤
      2 * Real.sqrt (2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2) +
        2 * Real.sqrt ((Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2) := by
  have hW' := isCQChannel_iff.mp hW
  let P₁ := condTypicalProj W α xSeq
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let Wx := channelTensorState W xSeq
  have hP₁ : IsStarProjection P₁ := isStarProjection_condTypicalProj W α xSeq
  have hP₂ : IsStarProjection P₂ :=
    isStarProjection_typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  have hWx_psd : Wx.PosSemidef := posSemidef_channelTensorState (fun x ↦ (hW' x).posSemidef) xSeq
  have hWx_tr : RCLike.re Wx.trace ≤ 1 := by
    rw [trace_channelTensorState (fun x ↦ (hW' x).trace) xSeq, RCLike.one_re]
  let A := pinch P₁ Wx
  have hA_psd : A.PosSemidef := posSemidef_pinch hP₁.isHermitian hWx_psd
  have hA_tr : RCLike.re A.trace ≤ 1 := by
    have hcomm : P₁ * Wx = Wx * P₁ :=
      commute_condTypicalProj_channelTensorState (fun x ↦ (hW' x).isHermitian) α xSeq
    have h1P : ((1 - P₁) * Wx * (1 - P₁)).PosSemidef := by
      have h := hWx_psd.mul_mul_conjTranspose_same (1 - P₁)
      rwa [hP₁.one_sub.isHermitian] at h
    have hnn : 0 ≤ RCLike.re ((1 - P₁) * Wx * (1 - P₁)).trace := by
      rw [← h1P.traceNorm_eq_re_trace]; exact traceNorm_nonneg _
    have hsum : A.trace + ((1 - P₁) * Wx * (1 - P₁)).trace = Wx.trace := by
      have h1 : A.trace = (P₁ * Wx).trace := by
        dsimp [A]
        rw [pinch_def]
        calc (P₁ * Wx * P₁).trace = (P₁ * (Wx * P₁)).trace := by rw [Matrix.mul_assoc]
          _ = ((Wx * P₁) * P₁).trace := trace_mul_comm P₁ (Wx * P₁)
          _ = (Wx * (P₁ * P₁)).trace := by rw [Matrix.mul_assoc]
          _ = (Wx * P₁).trace := by rw [hP₁.isIdempotentElem.eq]
          _ = (P₁ * Wx).trace := trace_mul_comm Wx P₁
      have h2 : ((1 - P₁) * Wx * (1 - P₁)).trace = ((1 - P₁) * Wx).trace := by
        calc ((1 - P₁) * Wx * (1 - P₁)).trace = ((1 - P₁) * (Wx * (1 - P₁))).trace := by
              rw [Matrix.mul_assoc]
          _ = ((Wx * (1 - P₁)) * (1 - P₁)).trace := trace_mul_comm (1 - P₁) (Wx * (1 - P₁))
          _ = (Wx * ((1 - P₁) * (1 - P₁))).trace := by rw [Matrix.mul_assoc]
          _ = (Wx * (1 - P₁)).trace := by rw [hP₁.one_sub.isIdempotentElem.eq]
          _ = ((1 - P₁) * Wx).trace := trace_mul_comm Wx (1 - P₁)
      rw [h1, h2, ← trace_add, ← add_mul, add_sub_cancel, one_mul]
    have hre := congrArg (RCLike.re (K := ℂ)) hsum
    rw [map_add] at hre
    linarith
  have hstep1 : (edgeQ W α n T xSeq - A).traceNorm ≤
      2 * Real.sqrt (2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2) := by
    have htr1 := re_trace_edgeQ_ge hW hα hx
    have hpinch2 : pinch P₂ A = edgeQ W α n T xSeq := by
      dsimp [A]
      rw [pinch_def, pinch_def, edgeQ_def]
      simp only [P₂, P₁, Wx, Matrix.mul_assoc]
    have hg := gentle_measurement_traceNorm_le hA_psd hA_tr hP₂
      (by rwa [hpinch2])
    rwa [hpinch2, traceNorm_sub_comm] at hg
  have hstep2 : (A - Wx).traceNorm ≤
      2 * Real.sqrt ((Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2) := by
    have htr2 : 1 - (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 ≤
        RCLike.re (pinch P₁ Wx).trace := by
      have h1 : (pinch P₁ Wx).trace = (Wx * P₁).trace := by
        rw [pinch_def]
        calc (P₁ * Wx * P₁).trace = (P₁ * (Wx * P₁)).trace := by rw [Matrix.mul_assoc]
          _ = ((Wx * P₁) * P₁).trace := trace_mul_comm P₁ (Wx * P₁)
          _ = (Wx * (P₁ * P₁)).trace := by rw [Matrix.mul_assoc]
          _ = (Wx * P₁).trace := by rw [hP₁.isIdempotentElem.eq]
      rw [h1]
      exact re_trace_channelTensorState_mul_condTypicalProj_ge hW hα xSeq
    have hg := gentle_measurement_traceNorm_le hWx_psd hWx_tr hP₁ htr2
    rwa [traceNorm_sub_comm] at hg
  have hsplit : edgeQ W α n T xSeq - Wx = (edgeQ W α n T xSeq - A) + (A - Wx) := by abel
  rw [hsplit]
  exact (traceNorm_add_le _ _).trans (add_le_add hstep1 hstep2)

end EdgeQApproximation

/-! ### 3. Fixed-Type C-Q Channel Resolvability (Theorem 2) -/

section Theorem2

/-- Extend a probability distribution `pT : typeClass n T → ℝ` by zero outside `typeClass n T` to a
probability distribution on `Fin n → X`. -/
noncomputable def extendTypeClassDist {X : Type*} [DecidableEq X] {n : ℕ} {T : X → ℝ}
    (pT : typeClass n T → ℝ) (xSeq : Fin n → X) : ℝ :=
  @dite _ (xSeq ∈ typeClass n T) (Classical.propDecidable _)
    (fun hx ↦ pT ⟨xSeq, hx⟩) (fun _ ↦ 0)

theorem extendTypeClassDist_def {X : Type*} [DecidableEq X] {n : ℕ} {T : X → ℝ}
    (pT : typeClass n T → ℝ) (xSeq : Fin n → X) :
    extendTypeClassDist pT xSeq =
      @dite _ (xSeq ∈ typeClass n T) (Classical.propDecidable _)
        (fun hx ↦ pT ⟨xSeq, hx⟩) (fun _ ↦ 0) := by
  rfl

theorem isProbDist_extendTypeClassDist {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} {T : X → ℝ} {pT : typeClass n T → ℝ}
    (hpT : IsProbDist pT) : IsProbDist (extendTypeClassDist pT) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun xSeq ↦ ?_, ?_⟩
  · dsimp [extendTypeClassDist]
    split_ifs with hx
    · exact hpT.nonneg _
    · exact le_rfl
  · calc ∑ xSeq : Fin n → X, extendTypeClassDist pT xSeq
        = ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T),
            extendTypeClassDist pT xSeq := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun xSeq _ hnot ↦ ?_
          have hx : xSeq ∉ typeClass n T := by simpa using hnot
          exact dite_eq_right hx
      _ = ∑ xSeq : typeClass n T, pT xSeq := by
          rw [Finset.sum_subtype (p := fun xSeq ↦ xSeq ∈ typeClass n T)
            (Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T))
            (fun _ ↦ Finset.mem_filter_univ _)
            (fun xSeq ↦ extendTypeClassDist pT xSeq)]
          refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
          exact dite_eq_left xSeq.2
      _ = 1 := hpT.sum_eq_one

theorem channelOutput_extendTypeClassDist {X d : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} {T : X → ℝ} (hT : IsNType n T)
    (W : X → Matrix d d ℂ) (pT : typeClass n T → ℝ) :
    channelOutput (channelTensorState W) (extendTypeClassDist pT) =
      channelOutput (fun xSeq : typeClass n T ↦ channelTensorState W xSeq.1) pT := by
  classical
  let _ : Nonempty (typeClass n T) := typeClass_nonempty_of_isNType hT
  rw [channelOutput_def, channelOutput_def]
  have hsub :
      ∑ xSeq : Fin n → X, extendTypeClassDist pT xSeq • channelTensorState W xSeq =
        ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T),
          extendTypeClassDist pT xSeq • channelTensorState W xSeq := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun xSeq _ hnot ↦ ?_
    have hx : xSeq ∉ typeClass n T := by simpa using hnot
    dsimp only [extendTypeClassDist]
    rw [dite_eq_right hx, zero_smul]
  rw [hsub, Finset.sum_subtype (p := fun xSeq ↦ xSeq ∈ typeClass n T)
    (Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T))
    (fun _ ↦ Finset.mem_filter_univ _)
    (fun xSeq ↦ extendTypeClassDist pT xSeq • channelTensorState W xSeq)]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  dsimp only [extendTypeClassDist]
  rw [dite_eq_left xSeq.2]

/-- The MMWU codebook $\mathcal{C}_n^T : \mathrm{Fin}\,L \to (\mathrm{Fin}\,n \to X)$ for a fixed
type `T`, constructed by compressing the typical edges $Q_{x^n}$ (`edgeQ`) via an isometry
onto the range of $\Pi_{W_T, \alpha\sqrt{|\mathcal{X}|}}^n$ with
$\alpha = \sqrt{2\dim(\mathcal{H})|\mathcal{X}| / \tau}$ and running the pinched MMWU soft-covering
algorithm (`softCoveringPinchedCodebook`). -/
def fixedTypeResolvabilityCodebook {X d : Type*} [Fintype X] [DecidableEq X]
    [Fintype d] [DecidableEq d] (W : X → Matrix d d ℂ) (n : ℕ) {T : X → ℝ} (hT : IsNType n T)
    (pT : typeClass n T → ℝ) (ε τ τ₀ : ℝ) (L : ℕ) : Fin L → (Fin n → X) :=
  let _ : Nonempty (typeClass n T) := typeClass_nonempty_of_isNType hT
  let α : ℝ := Real.sqrt (2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / τ)
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let hP₂ := isStarProjection_typicalProj (typeChannelOutput W T)
    (α * Real.sqrt (Fintype.card X)) n
  let U := (exists_rangeProjectionIsometry hP₂).choose
  let E_sub : typeClass n T → Matrix (Fin P₂.rank) (Fin P₂.rank) ℂ :=
    fun xSeq ↦ Uᴴ * edgeQ W α n T xSeq.1 * U
  if hrk : 0 < P₂.rank then
    let _ : Nonempty (Fin P₂.rank) := ⟨⟨0, hrk⟩⟩
    fun l ↦ (softCoveringPinchedCodebook ε τ₀ E_sub pT L l).1
  else
    fun _ ↦ (typeClass_nonempty_of_isNType hT).some.1

/-- **Theorem 2 (`\label{the:quantum_channel_resolvability_for_fixed_tyoe}`, C-Q channel
resolvability for fixed type)**: for any `n`-type `T`, input distribution `pT` on
$\mathcal{X}_T^n$, stationary memoryless C-Q channel `W`, and constants
$\varepsilon, \tau \in (0, 1/2)$, $\tau_0 \in (0, 1/2 - \tau)$, the MMWU codebook
$\mathcal{C}_n^T := \mathrm{fixedTypeResolvabilityCodebook}\,W\,n\,h_T\,p_T\,\varepsilon\,
\tau\,\tau_0\,L$
satisfies
$$d_{\mathrm{tr}}(W_{p_n^T}, W_{\mathcal{C}_n^T}) \le
3\varepsilon + 3\tau + \frac{7}{2}\tau_0 + \sqrt{2\varepsilon + \tau + \tau_0} +
2\sqrt{\tau} + \sqrt{2\tau}$$
whenever $0 < L$ and
$$L \ge \exp\Bigl(n I(T, W) + \frac{\sqrt{2}}{e\sqrt{\tau}}\dim(\mathcal{H})^{3/2}
(|\mathcal{X}| + |\mathcal{X}|^{3/2})\sqrt{n}\Bigr)
\frac{n \ln \dim(\mathcal{H})}{\varepsilon^2 \tau_0}.$$ -/
theorem quantum_channel_resolvability_for_fixed_type {X d : Type*} [Fintype X] [DecidableEq X]
    [Fintype d] [DecidableEq d]
    {n : ℕ} {T : X → ℝ} (hT : IsNType n T)
    {pT : typeClass n T → ℝ} (hpT : IsProbDist pT)
    {W : X → Matrix d d ℂ} (hW : IsCQChannel W)
    {ε τ τ₀ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hτ : τ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hτ₀ : τ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2 - τ))
    {L : ℕ} (hL0 : 0 < L)
    (hL : Real.exp ((n : ℝ) * holevoInfo T W +
        (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
          ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
          ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt n) *
        ((n : ℝ) * Real.log (Fintype.card d) / (ε ^ 2 * τ₀)) ≤ L) :
    Matrix.traceDist (channelOutput (channelTensorState W) (extendTypeClassDist pT))
        (codebookOutput (channelTensorState W)
          (fixedTypeResolvabilityCodebook W n hT pT ε τ τ₀ L)) ≤
      3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) +
        2 * Real.sqrt τ + Real.sqrt (2 * τ) := by
  rcases hε with ⟨hε0, hε1⟩; rcases hτ with ⟨hτ0, hτ1⟩; rcases hτ₀ with ⟨hτ₀0, hτ₀1⟩
  have hW' := isCQChannel_iff.mp hW
  let C := fixedTypeResolvabilityCodebook W n hT pT ε τ τ₀ L
  let W_sub : typeClass n T → Matrix (Fin n → d) (Fin n → d) ℂ :=
    fun xSeq ↦ channelTensorState W xSeq.1
  let _ : Nonempty (typeClass n T) := typeClass_nonempty_of_isNType hT
  have hWp_eq : channelOutput (channelTensorState W) (extendTypeClassDist pT) =
      channelOutput W_sub pT :=
    channelOutput_extendTypeClassDist hT W pT
  rw [hWp_eq]
  have h_trivial_subsingleton : Subsingleton (Fin n → d) →
      Matrix.traceDist (channelOutput W_sub pT) (codebookOutput (channelTensorState W) C) ≤
        3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) +
          2 * Real.sqrt τ + Real.sqrt (2 * τ) := by
    intro hsub
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    have heq_id : ∀ ρ : Matrix (Fin n → d) (Fin n → d) ℂ, ρ.trace = 1 → ρ = 1 := by
      intro ρ htr
      ext i j
      rw [Subsingleton.elim i j]
      have hsum : ρ.trace = ρ j j := by
        simp only [trace, diag_apply,
          Fintype.sum_eq_single j fun k hk ↦ absurd (Subsingleton.elim k j) hk]
      rw [← hsum, htr, one_apply_eq]
    have hWp_one : channelOutput W_sub pT = 1 := by
      refine heq_id _ ?_
      rw [channelOutput_def, trace_sum]
      calc ∑ xSeq : typeClass n T, (pT xSeq • W_sub xSeq).trace
          = ∑ xSeq : typeClass n T, (pT xSeq : ℂ) := by
            refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
            rw [trace_smul, trace_channelTensorState (fun x ↦ (hW' x).trace) xSeq.1,
              RCLike.real_smul_eq_coe_mul, mul_one]
            rfl
        _ = ((∑ xSeq : typeClass n T, pT xSeq : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
        _ = 1 := by rw [hpT.sum_eq_one, Complex.ofReal_one]
    have hWc_one : codebookOutput (channelTensorState W) C = 1 := by
      refine heq_id _ ?_
      rw [codebookOutput_def, trace_smul, trace_sum]
      have hsum1 : ∑ l : Fin L, (channelTensorState W (C l)).trace = ∑ _l : Fin L, (1 : ℂ) :=
        Finset.sum_congr rfl fun l _ ↦
          trace_channelTensorState (fun x ↦ (hW' x).trace) (C l)
      calc (L : ℝ)⁻¹ • ∑ l : Fin L, (channelTensorState W (C l)).trace
          = ((L : ℝ)⁻¹ : ℂ) * ∑ _l : Fin L, (1 : ℂ) := by
            rw [Complex.real_smul, hsum1]
            push_cast
            rfl
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hL_pos.ne')
    rw [hWp_one, hWc_one, Matrix.traceDist_self]
    have hsq1 : 0 ≤ Real.sqrt (2 * ε + τ + τ₀) := Real.sqrt_nonneg _
    have hsq2 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
    have hsq3 : 0 ≤ Real.sqrt (2 * τ) := Real.sqrt_nonneg _
    linarith
  by_cases hn0 : n = 0
  · subst hn0
    exact h_trivial_subsingleton inferInstance
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases hd1 : Fintype.card d ≤ 1
  · have hsub_d : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp hd1
    exact h_trivial_subsingleton inferInstance
  have hd_ge2 : 2 ≤ Fintype.card d := Nat.lt_of_not_ge hd1
  have hd_pos : (0 : ℝ) < Fintype.card d := by exact_mod_cast (by omega : 0 < Fintype.card d)
  obtain ⟨x₀, hx₀⟩ := hT.nonempty_typeClass
  have hX_ne : Nonempty X := ⟨x₀ ⟨0, hn_pos⟩⟩
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hX_ge1 : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.mpr Fintype.card_pos
  let _ : Nonempty (typeClass n T) := ⟨⟨x₀, hx₀⟩⟩
  let α : ℝ := Real.sqrt (2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / τ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / τ :=
    Real.sq_sqrt (by positivity)
  have hτ_eq : 2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 = τ := by
    rw [hα_sq]
    field_simp [hd_pos.ne', hX_pos.ne', hτ0.ne']
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  have hP₂ := isStarProjection_typicalProj (typeChannelOutput W T)
    (α * Real.sqrt (Fintype.card X)) n
  have hP₂_rank_eq : (P₂.rank : ℝ) = RCLike.re P₂.trace :=
    (isStarProjection_re_trace_eq_rank hP₂).symm
  have hP₂_rank_pos : 0 < P₂.rank := by
    have htr0 := re_trace_channelTensorState_mul_typicalProj_typeChannelOutput_ge hW hα_pos hx₀
    have hle_P₂ : RCLike.re (channelTensorState W x₀ * P₂).trace ≤ RCLike.re P₂.trace := by
      let Wx₀ := channelTensorState W x₀
      have hWx₀_psd : Wx₀.PosSemidef :=
        posSemidef_channelTensorState (fun x ↦ (hW' x).posSemidef) x₀
      have hWx₀_tr : RCLike.re Wx₀.trace = 1 := by
        rw [trace_channelTensorState (fun x ↦ (hW' x).trace) x₀, RCLike.one_re]
      have h1_sub_psd : (1 - Wx₀).PosSemidef := by
        let Uw : Matrix (Fin n → d) (Fin n → d) ℂ := hWx₀_psd.isHermitian.eigenvectorUnitary
        have hUw' : Uw * Uwᴴ = 1 := by
          simpa [Uw, Matrix.star_eq_conjTranspose] using
            Unitary.coe_mul_star_self hWx₀_psd.isHermitian.eigenvectorUnitary
        have hspec : Wx₀ =
            Uw * diagonal (fun i ↦ (hWx₀_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ := by
          simpa [Uw, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Function.comp_def] using hWx₀_psd.isHermitian.spectral_theorem
        have hdiag_psd :
            (diagonal fun i ↦ ((1 - hWx₀_psd.isHermitian.eigenvalues i : ℝ) : ℂ)).PosSemidef := by
          refine PosSemidef.diagonal fun i ↦ ?_
          have hsum := hWx₀_tr
          rw [hWx₀_psd.isHermitian.trace_eq_sum_eigenvalues, map_sum] at hsum
          simp only [RCLike.ofReal_re] at hsum
          have hle_sum : hWx₀_psd.isHermitian.eigenvalues i ≤
              ∑ j, hWx₀_psd.isHermitian.eigenvalues j :=
            Finset.single_le_sum (fun j _ ↦ hWx₀_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
          exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (by linarith))
        have heq : 1 - Wx₀ =
            Uw * diagonal (fun i ↦ ((1 - hWx₀_psd.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uwᴴ := by
          calc 1 - Wx₀ = Uw * 1 * Uwᴴ -
                Uw * diagonal (fun i ↦ (hWx₀_psd.isHermitian.eigenvalues i : ℂ)) * Uwᴴ := by
                rw [Matrix.mul_one, hUw']
                conv_lhs => rw [hspec]
            _ = Uw * diagonal
                  (fun i ↦ ((1 - hWx₀_psd.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uwᴴ := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]
                congr 2
                ext i j
                simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
                split_ifs <;> simp
        rw [heq]
        exact hdiag_psd.mul_mul_conjTranspose_same Uw
      have hdiff_psd : (P₂ * (1 - Wx₀) * P₂).PosSemidef := by
        have h := h1_sub_psd.mul_mul_conjTranspose_same P₂
        rwa [hP₂.isHermitian] at h
      have hdiff_nn : 0 ≤ RCLike.re (P₂ * (1 - Wx₀) * P₂).trace := by
        rw [← hdiff_psd.traceNorm_eq_re_trace]; exact traceNorm_nonneg _
      have hid : (P₂ * (1 - Wx₀) * P₂).trace = P₂.trace - (Wx₀ * P₂).trace := by
        calc (P₂ * (1 - Wx₀) * P₂).trace
            = (P₂ * P₂ - P₂ * Wx₀ * P₂).trace := by rw [mul_sub, mul_one, sub_mul]
          _ = P₂.trace - (P₂ * (Wx₀ * P₂)).trace := by
              rw [trace_sub, hP₂.isIdempotentElem.eq, Matrix.mul_assoc]
          _ = P₂.trace - ((Wx₀ * P₂) * P₂).trace := by rw [trace_mul_comm P₂ (Wx₀ * P₂)]
          _ = P₂.trace - (Wx₀ * P₂).trace := by
              rw [Matrix.mul_assoc, hP₂.isIdempotentElem.eq]
      have hre := congrArg (RCLike.re (K := ℂ)) hid
      rw [map_sub] at hre
      linarith
    have htau_half : (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 = τ / 2 := by
      rw [← hτ_eq]; ring
    have hrk_real : (0 : ℝ) < P₂.rank := by linarith
    exact Nat.cast_pos.mp hrk_real
  have : Nonempty (Fin P₂.rank) := ⟨⟨0, hP₂_rank_pos⟩⟩
  let U := (exists_rangeProjectionIsometry hP₂).choose
  have hU_orth : Uᴴ * U = 1 := (exists_rangeProjectionIsometry hP₂).choose_spec.1
  have hU_proj : U * Uᴴ = P₂ := (exists_rangeProjectionIsometry hP₂).choose_spec.2
  let Q : typeClass n T → Matrix (Fin n → d) (Fin n → d) ℂ :=
    fun xSeq ↦ edgeQ W α n T xSeq.1
  let E_sub : typeClass n T → Matrix (Fin P₂.rank) (Fin P₂.rank) ℂ :=
    fun xSeq ↦ Uᴴ * Q xSeq * U
  have hlift_edge : ∀ xSeq : typeClass n T, U * E_sub xSeq * Uᴴ = Q xSeq := by
    intro xSeq
    have hPQ : P₂ * Q xSeq = Q xSeq := typicalProj_mul_edgeQ W α n T xSeq.1
    have hQP : Q xSeq * P₂ = Q xSeq := by
      have hH := (isHermitian_edgeQ (fun x ↦ (hW' x).isHermitian) α n T xSeq.1).eq
      calc Q xSeq * P₂ = (Q xSeq)ᴴ * P₂ᴴ := by rw [hH, hP₂.isHermitian]
        _ = (P₂ * Q xSeq)ᴴ := (conjTranspose_mul P₂ (Q xSeq)).symm
        _ = (Q xSeq)ᴴ := by rw [hPQ]
        _ = Q xSeq := hH
    calc U * (Uᴴ * Q xSeq * U) * Uᴴ
        = (U * Uᴴ) * Q xSeq * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = P₂ * Q xSeq * P₂ := by rw [hU_proj]
      _ = Q xSeq := by rw [hPQ, hQP]
  let η : ℝ := Real.exp (-(n : ℝ) * condVonNeumannEntropy W T +
    (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n)
  have hη_pos : 0 < η := Real.exp_pos _
  have hE0 : ∀ xSeq : typeClass n T, (E_sub xSeq).PosSemidef := fun xSeq ↦
    (posSemidef_edgeQ (fun x ↦ (hW' x).posSemidef) α n T xSeq.1).conjTranspose_mul_mul_same U
  have hEtr : ∀ xSeq : typeClass n T, RCLike.re (E_sub xSeq).trace ≤ 1 := by
    intro xSeq
    have htr_eq : (E_sub xSeq).trace = (Q xSeq).trace := by
      rw [← hlift_edge xSeq, trace_conj_of_conjTranspose_mul_self hU_orth]
    rw [htr_eq]
    exact re_trace_edgeQ_le_one hW α n T xSeq.1
  have hEη : ∀ xSeq : typeClass n T,
      E_sub xSeq ≤ η • (1 : Matrix (Fin P₂.rank) (Fin P₂.rank) ℂ) := by
    intro xSeq
    have hle := edgeQ_le_smul_typicalProj (fun x ↦ (hW' x).isHermitian) α xSeq.2
    have hconj := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same U
    have hUPU : Uᴴ * P₂ * U = 1 := by
      calc Uᴴ * P₂ * U = Uᴴ * (U * Uᴴ) * U := by rw [hU_proj]
        _ = (Uᴴ * U) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU_orth, one_mul]
    rw [Matrix.le_iff]
    change (η • (1 : Matrix (Fin P₂.rank) (Fin P₂.rank) ℂ) -
      Uᴴ * edgeQ W α n T xSeq.1 * U).PosSemidef
    have hmat : Uᴴ * (η • P₂ - edgeQ W α n T xSeq.1) * U =
        η • (1 : Matrix (Fin P₂.rank) (Fin P₂.rank) ℂ) - Uᴴ * edgeQ W α n T xSeq.1 * U := by
      calc Uᴴ * (η • P₂ - edgeQ W α n T xSeq.1) * U
          = Uᴴ * (η • P₂) * U - Uᴴ * edgeQ W α n T xSeq.1 * U := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = η • (Uᴴ * P₂ * U) - Uᴴ * edgeQ W α n T xSeq.1 * U := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = η • (1 : Matrix (Fin P₂.rank) (Fin P₂.rank) ℂ) - Uᴴ * edgeQ W α n T xSeq.1 * U := by
              rw [hUPU]
    rw [← neg_mul] at hconj
    rwa [hmat] at hconj
  have hEptr : 1 - τ ≤ RCLike.re (channelOutput E_sub pT).trace := by
    have htr_eq : (channelOutput E_sub pT).trace = (channelOutput Q pT).trace := by
      rw [channelOutput_def, channelOutput_def, trace_sum, trace_sum]
      refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      rw [trace_smul, trace_smul, ← hlift_edge xSeq,
        trace_conj_of_conjTranspose_mul_self hU_orth]
    rw [htr_eq, re_trace_channelOutput]
    calc 1 - τ = ∑ xSeq : typeClass n T, pT xSeq * (1 - τ) := by
          rw [← Finset.sum_mul, hpT.sum_eq_one, one_mul]
      _ ≤ ∑ xSeq : typeClass n T, pT xSeq * RCLike.re (Q xSeq).trace := by
          refine Finset.sum_le_sum fun xSeq _ ↦ mul_le_mul_of_nonneg_left ?_ (hpT.nonneg xSeq)
          rw [← hτ_eq]
          exact re_trace_edgeQ_ge hW hα_pos xSeq.2
  have hrank_le_card : P₂.rank ≤ Fintype.card d ^ n := by
    simpa [Fintype.card_fun] using P₂.rank_le_card_height
  have hlog_rank : Real.log (Fintype.card (Fin P₂.rank)) ≤ (n : ℝ) * Real.log (Fintype.card d) := by
    rw [Fintype.card_fin]
    have h1 : Real.log (P₂.rank : ℝ) ≤ Real.log ((Fintype.card d ^ n : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hP₂_rank_pos) (Nat.cast_le.mpr hrank_le_card)
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have hrank_le_exp : (Fintype.card (Fin P₂.rank) : ℝ) ≤
      Real.exp ((n : ℝ) * (typeChannelOutput W T).vonNeumannEntropy +
        (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) *
          (α * Real.sqrt (Fintype.card X)) * Real.sqrt n) := by
    rw [Fintype.card_fin, hP₂_rank_eq]
    have hWT : (typeChannelOutput W T).IsDensityMatrix := by
      rw [typeChannelOutput_def]
      exact isDensityMatrix_channelOutput hW (hT.isProbDist hn_pos)
    exact re_trace_typicalProj_le hWT (α * Real.sqrt (Fintype.card X)) n
  have hexp_ident :
      η * Real.exp ((n : ℝ) * (typeChannelOutput W T).vonNeumannEntropy +
          (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (α * Real.sqrt (Fintype.card X)) * Real.sqrt n) =
        Real.exp ((n : ℝ) * holevoInfo T W +
          (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
            ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
            ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt n) := by
    dsimp only [η]
    rw [← Real.exp_add]
    congr 1
    have hHolevo : (n : ℝ) * holevoInfo T W =
        -(n : ℝ) * condVonNeumannEntropy W T +
          (n : ℝ) * (typeChannelOutput W T).vonNeumannEntropy := by
      rw [holevoInfo_def, typeChannelOutput_def]; ring
    have hd_rpow : (Fintype.card d : ℝ) ^ ((3 : ℝ) / 2) =
        (Fintype.card d : ℝ) * Real.sqrt (Fintype.card d) := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hd_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hX_rpow : (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2) =
        (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X) := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hX_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hα_rw : α = Real.sqrt 2 * Real.sqrt (Fintype.card d) *
        Real.sqrt (Fintype.card X) / Real.sqrt τ := by
      dsimp only [α]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
    have hsqX_sq : Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card X) = Fintype.card X :=
      Real.mul_self_sqrt hX_pos.le
    rw [hHolevo, hd_rpow, hX_rpow, hα_rw]
    calc -(n : ℝ) * condVonNeumannEntropy W T +
          (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) *
            (Real.sqrt 2 * Real.sqrt (Fintype.card d) * Real.sqrt (Fintype.card X) / Real.sqrt τ) *
            Real.sqrt n +
          ((n : ℝ) * (typeChannelOutput W T).vonNeumannEntropy +
            (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) *
              (Real.sqrt 2 * Real.sqrt (Fintype.card d) * Real.sqrt (Fintype.card X) / Real.sqrt τ *
                Real.sqrt (Fintype.card X)) *
              Real.sqrt n)
        = -(n : ℝ) * condVonNeumannEntropy W T +
            (n : ℝ) * (typeChannelOutput W T).vonNeumannEntropy +
            (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
              ((Fintype.card d : ℝ) * Real.sqrt (Fintype.card d)) *
              ((Fintype.card X : ℝ) * Real.sqrt (Fintype.card X) +
                (Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card X))) * Real.sqrt n := by
          ring
      _ = -(n : ℝ) * condVonNeumannEntropy W T +
            (n : ℝ) * (typeChannelOutput W T).vonNeumannEntropy +
            (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
              ((Fintype.card d : ℝ) * Real.sqrt (Fintype.card d)) *
              ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X)) *
              Real.sqrt n := by
          rw [hsqX_sq]; ring
  have hL_sub :
      η * (Fintype.card (Fin P₂.rank) : ℝ) * Real.log (Fintype.card (Fin P₂.rank)) /
          (ε ^ 2 * τ₀) ≤ L := by
    have hlog_nn : 0 ≤ Real.log (Fintype.card (Fin P₂.rank)) := by
      rw [Fintype.card_fin]
      exact Real.log_nonneg (Nat.one_le_cast.mpr hP₂_rank_pos)
    have hden_pos : 0 < ε ^ 2 * τ₀ := by positivity
    have hnum_le :
        η * (Fintype.card (Fin P₂.rank) : ℝ) * Real.log (Fintype.card (Fin P₂.rank)) ≤
          Real.exp ((n : ℝ) * holevoInfo T W +
            (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
              ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
              ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt n) *
            ((n : ℝ) * Real.log (Fintype.card d)) := by
      calc η * (Fintype.card (Fin P₂.rank) : ℝ) * Real.log (Fintype.card (Fin P₂.rank))
          ≤ (η * Real.exp ((n : ℝ) * (typeChannelOutput W T).vonNeumannEntropy +
              (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (α * Real.sqrt (Fintype.card X)) *
                Real.sqrt n)) * ((n : ℝ) * Real.log (Fintype.card d)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrank_le_exp hη_pos.le) hlog_rank hlog_nn
              (mul_nonneg hη_pos.le (Real.exp_pos _).le)
        _ = Real.exp ((n : ℝ) * holevoInfo T W +
              (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
                ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
                ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt n) *
              ((n : ℝ) * Real.log (Fintype.card d)) := by
            rw [hexp_ident]
    calc η * (Fintype.card (Fin P₂.rank) : ℝ) * Real.log (Fintype.card (Fin P₂.rank)) /
            (ε ^ 2 * τ₀)
        ≤ (Real.exp ((n : ℝ) * holevoInfo T W +
            (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
              ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
              ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt n) *
            ((n : ℝ) * Real.log (Fintype.card d))) / (ε ^ 2 * τ₀) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = Real.exp ((n : ℝ) * holevoInfo T W +
            (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
              ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
              ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt n) *
            ((n : ℝ) * Real.log (Fintype.card d) / (ε ^ 2 * τ₀)) := by ring
      _ ≤ L := hL
  let C_sub := softCoveringPinchedCodebook ε τ₀ E_sub pT L
  have hC_eq : ∀ l : Fin L, C l = (C_sub l).1 := fun l ↦ by
    dsimp only [C, fixedTypeResolvabilityCodebook]
    exact congrFun (dite_eq_left hP₂_rank_pos) l
  have hthm1 := quantum_hypergraph_soft_covering ⟨hε0, hε1⟩ ⟨hτ0, hτ1⟩ ⟨hτ₀0, hτ₀1⟩ hη_pos
    hpT hE0 hEtr hEη hEptr hL0 hL_sub
  have hQp_lift : U * channelOutput E_sub pT * Uᴴ = channelOutput Q pT := by
    rw [channelOutput_def, channelOutput_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
    calc U * (pT xSeq • E_sub xSeq) * Uᴴ
        = pT xSeq • (U * E_sub xSeq * Uᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = pT xSeq • Q xSeq := by rw [hlift_edge xSeq]
  have hQc_lift : U * codebookOutput E_sub C_sub * Uᴴ =
      codebookOutput (fun x ↦ edgeQ W α n T x) C := by
    rw [codebookOutput_def, codebookOutput_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hC_eq l]
    exact hlift_edge (C_sub l)
  have htd_Q :
      Matrix.traceDist (channelOutput Q pT) (codebookOutput (fun x ↦ edgeQ W α n T x) C) ≤
        3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) := by
    rw [← hQp_lift, ← hQc_lift, Matrix.traceDist_conj_of_conjTranspose_mul_self hU_orth]
    exact hthm1
  have hQp_sub_Wp :
      Matrix.traceDist (channelOutput W_sub pT) (channelOutput Q pT) ≤
        Real.sqrt τ + Real.sqrt (2 * τ) / 2 := by
    rw [traceDist_eq_half_traceNorm, channelOutput_def, channelOutput_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ xSeq : typeClass n T,
        (pT xSeq • W_sub xSeq - pT xSeq • Q xSeq).traceNorm ≤
          pT xSeq * (2 * Real.sqrt τ + Real.sqrt (2 * τ)) := fun xSeq ↦ by
      rw [← smul_sub, RCLike.real_smul_eq_coe_smul (K := ℂ),
        traceNorm_smul, RCLike.norm_ofReal, abs_of_nonneg (hpT.nonneg xSeq),
        traceNorm_sub_comm]
      have hgm := traceNorm_edgeQ_sub_channelTensorState_le hW hα_pos xSeq.2
      have h2sq : 2 * Real.sqrt ((Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2) =
          Real.sqrt (2 * τ) := by
        have hhalf : (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 = τ / 2 := by
          rw [← hτ_eq]; ring
        rw [hhalf, show (2 : ℝ) * Real.sqrt (τ / 2) = Real.sqrt (2 ^ 2 * (τ / 2)) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]]
        congr 1; ring
      rw [hτ_eq, h2sq] at hgm
      exact mul_le_mul_of_nonneg_left hgm (hpT.nonneg xSeq)
    have hsum1 :
        (∑ xSeq : typeClass n T, (pT xSeq • W_sub xSeq - pT xSeq • Q xSeq)).traceNorm ≤
          ∑ xSeq : typeClass n T, (pT xSeq • W_sub xSeq - pT xSeq • Q xSeq).traceNorm :=
      traceNorm_finset_sum_le Finset.univ _
    calc (1 / 2 : ℝ) * (∑ xSeq : typeClass n T, (pT xSeq • W_sub xSeq - pT xSeq • Q xSeq)).traceNorm
        ≤ (1 / 2 : ℝ) * ∑ xSeq : typeClass n T,
            (pT xSeq • W_sub xSeq - pT xSeq • Q xSeq).traceNorm :=
          mul_le_mul_of_nonneg_left hsum1 (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ xSeq : typeClass n T,
            pT xSeq * (2 * Real.sqrt τ + Real.sqrt (2 * τ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xSeq _ ↦ hterm xSeq) (by norm_num)
      _ = (1 / 2 : ℝ) * ((∑ xSeq : typeClass n T, pT xSeq) *
            (2 * Real.sqrt τ + Real.sqrt (2 * τ))) := by rw [← Finset.sum_mul]
      _ = Real.sqrt τ + Real.sqrt (2 * τ) / 2 := by rw [hpT.sum_eq_one]; ring
  have hQc_sub_Wc :
      Matrix.traceDist (codebookOutput (fun x ↦ edgeQ W α n T x) C)
          (codebookOutput (channelTensorState W) C) ≤
        Real.sqrt τ + Real.sqrt (2 * τ) / 2 := by
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    rw [traceDist_eq_half_traceNorm, codebookOutput_def, codebookOutput_def, ← smul_sub,
      ← Finset.sum_sub_distrib, RCLike.real_smul_eq_coe_smul (K := ℂ),
      traceNorm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    have hterm : ∀ l : Fin L,
        (edgeQ W α n T (C l) - channelTensorState W (C l)).traceNorm ≤
          2 * Real.sqrt τ + Real.sqrt (2 * τ) := fun l ↦ by
      have hgm := traceNorm_edgeQ_sub_channelTensorState_le hW hα_pos (C_sub l).2
      have h2sq : 2 * Real.sqrt ((Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2) =
          Real.sqrt (2 * τ) := by
        have hhalf : (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 = τ / 2 := by
          rw [← hτ_eq]; ring
        rw [hhalf, show (2 : ℝ) * Real.sqrt (τ / 2) = Real.sqrt (2 ^ 2 * (τ / 2)) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]]
        congr 1; ring
      rw [hC_eq l]
      rwa [hτ_eq, h2sq] at hgm
    have hsum2 :
        (∑ l : Fin L, (edgeQ W α n T (C l) - channelTensorState W (C l))).traceNorm ≤
          ∑ l : Fin L, (edgeQ W α n T (C l) - channelTensorState W (C l)).traceNorm :=
      traceNorm_finset_sum_le Finset.univ _
    calc (1 / 2 : ℝ) * ((L : ℝ)⁻¹ * (∑ l : Fin L,
            (edgeQ W α n T (C l) - channelTensorState W (C l))).traceNorm)
        ≤ (1 / 2 : ℝ) * ((L : ℝ)⁻¹ * ∑ l : Fin L,
            (edgeQ W α n T (C l) - channelTensorState W (C l)).traceNorm) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.mpr hL_pos.le))
            (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((L : ℝ)⁻¹ * ∑ _l : Fin L, (2 * Real.sqrt τ + Real.sqrt (2 * τ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hterm l)
              (inv_nonneg.mpr hL_pos.le))
            (by norm_num)
      _ = Real.sqrt τ + Real.sqrt (2 * τ) / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hL_pos.ne']
  have htri1 := Matrix.traceDist_triangle (channelOutput W_sub pT) (channelOutput Q pT)
    (codebookOutput (channelTensorState W) C)
  have htri2 := Matrix.traceDist_triangle (channelOutput Q pT)
    (codebookOutput (fun x ↦ edgeQ W α n T x) C) (codebookOutput (channelTensorState W) C)
  linarith

end Theorem2

end Papers.arxiv_2601_12230
