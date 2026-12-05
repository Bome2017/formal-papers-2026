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

public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Classical-Quantum Channel Resolvability Setup (Section II)

This module formalizes Section II of `arXiv:2601.12230v1`:

- Classical-quantum channels `IsCQChannel` ($W : \mathcal{X} \to \mathcal{S}(\mathcal{H})$)
- Target output mixed states `channelOutput` ($W_p := \sum_{x \in \mathcal{X}} p(x) W_x$)
- Codebook output mixed states `codebookOutput`
  ($W_{\mathcal{C}} := \frac{1}{L} \sum_{l=1}^L W_{x_l}$)
- Bridge identities to canonical `Matrix.traceDist` (`schattenNorm_one_eq_traceNorm`,
  `traceDist_eq_half_traceNorm`, `traceDist_le_one_of_posSemidef`, `traceNorm_finset_sum_le`).

## Main declarations

- `Papers.arxiv_2601_12230.IsCQChannel`,
  `Papers.arxiv_2601_12230.channelOutput`, `Papers.arxiv_2601_12230.codebookOutput`,
  `Papers.arxiv_2601_12230.schattenNorm_one_eq_traceNorm`,
  `Papers.arxiv_2601_12230.traceDist_eq_half_traceNorm`,
  `Papers.arxiv_2601_12230.traceDist_le_one_of_posSemidef`,
  `Papers.arxiv_2601_12230.traceNorm_finset_sum_le`
-/

public section

noncomputable section

open Matrix ProbabilityTheory
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### Section II: Classical-Quantum Channel Resolvability Setup -/

section CQChannel

variable {X d : Type*}

section ChannelDef

variable [Fintype d]

/-- A map `W : X → Matrix d d ℂ` is a classical-quantum (C-Q) channel
($W : \mathcal{X} \to \mathcal{S}(\mathcal{H})$) if every output `W x` is a density matrix. -/
def IsCQChannel (W : X → Matrix d d ℂ) : Prop :=
  ∀ x, (W x).IsDensityMatrix

theorem isCQChannel_def (W : X → Matrix d d ℂ) :
    IsCQChannel W = ∀ x, (W x).IsDensityMatrix := by rfl

@[simp, grind =]
theorem isCQChannel_iff {W : X → Matrix d d ℂ} :
    IsCQChannel W ↔ ∀ x, (W x).IsDensityMatrix := by rfl

end ChannelDef

section ChannelOutput

variable [Fintype X]

/-- The average output matrix $W_p := \sum_{x \in \mathcal{X}} p(x) W_x$ of a matrix-valued map
`W : X → Matrix d d ℂ` under an input weighting `p : X → ℝ` (also used for the hypergraph average
operator $E_p := \sum_{x \in \mathcal{X}} p(x) E_x$). -/
def channelOutput (W : X → Matrix d d ℂ) (p : X → ℝ) : Matrix d d ℂ :=
  ∑ x : X, p x • W x

theorem channelOutput_def (W : X → Matrix d d ℂ) (p : X → ℝ) :
    channelOutput W p = ∑ x : X, p x • W x := by rfl

/-- If every `W x` is Hermitian, then `channelOutput W p` is Hermitian for any real weights `p`. -/
theorem isHermitian_channelOutput {W : X → Matrix d d ℂ} (p : X → ℝ)
    (hW : ∀ x, (W x).IsHermitian) : (channelOutput W p).IsHermitian := by
  rw [channelOutput_def]
  exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero
    fun x _ ↦ (hW x).smul (IsSelfAdjoint.all (p x))

/-- If every `W x` is positive semidefinite and `p` is entrywise nonnegative, then
`channelOutput W p` is positive semidefinite. -/
theorem posSemidef_channelOutput {W : X → Matrix d d ℂ} {p : X → ℝ}
    (hW : ∀ x, (W x).PosSemidef) (hp : ∀ x, 0 ≤ p x) :
    (channelOutput W p).PosSemidef := by
  rw [channelOutput_def]
  exact posSemidef_sum Finset.univ fun x _ ↦ (hW x).smul (hp x)

/-- Real trace of `channelOutput W p` as the `p`-weighted sum of the real traces of `W x`. -/
theorem re_trace_channelOutput [Fintype d] (W : X → Matrix d d ℂ) (p : X → ℝ) :
    RCLike.re (channelOutput W p).trace = ∑ x : X, p x * RCLike.re (W x).trace := by
  simp [channelOutput_def, trace_sum]

/-- For a C-Q channel `W` and an input probability distribution `p`, the output state
`channelOutput W p` ($W_p$) is a density matrix. -/
theorem isDensityMatrix_channelOutput [Fintype d] {W : X → Matrix d d ℂ} {p : X → ℝ}
    (hW : IsCQChannel W) (hp : IsProbDist p) :
    (channelOutput W p).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨posSemidef_channelOutput (fun x ↦ (hW x).posSemidef) hp.nonneg, ?_⟩
  rw [channelOutput_def, trace_sum]
  calc ∑ x : X, (p x • W x).trace
      = ∑ x : X, (p x : ℂ) * 1 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [trace_smul, (hW x).trace, Complex.real_smul]
    _ = ((∑ x : X, p x : ℝ) : ℂ) := by simp
    _ = 1 := by rw [hp.sum_eq_one, Complex.ofReal_one]

end ChannelOutput

section CodebookOutput

/-- The codebook output matrix $W_{\mathcal{C}} := \frac{1}{L} \sum_{l=1}^L W_{x_l}$ induced by
selecting a codeword uniformly at random from a codebook `C : Fin L → X` (also used for the
hypergraph codebook operator $E_{\mathcal{C}} := \frac{1}{L} \sum_{l=1}^L E_{x_l}$). -/
def codebookOutput {L : ℕ} (W : X → Matrix d d ℂ) (C : Fin L → X) : Matrix d d ℂ :=
  (L : ℝ)⁻¹ • ∑ l : Fin L, W (C l)

theorem codebookOutput_def {L : ℕ} (W : X → Matrix d d ℂ) (C : Fin L → X) :
    codebookOutput W C = (L : ℝ)⁻¹ • ∑ l : Fin L, W (C l) := by rfl

/-- Expressing `codebookOutput` for the prefix of length `L` of an infinite sequence `x : ℕ → X` as
an average over `Finset.range L`. -/
theorem codebookOutput_of_nat (W : X → Matrix d d ℂ) (x : ℕ → X) (L : ℕ) :
    codebookOutput W (fun l : Fin L ↦ x l.1) =
      (L : ℝ)⁻¹ • ∑ l ∈ Finset.range L, W (x l) := by
  rw [codebookOutput_def, Fin.sum_univ_eq_sum_range (fun l ↦ W (x l))]

/-- If every codeword matrix `W (C l)` is Hermitian, then `codebookOutput W C` is Hermitian. -/
theorem isHermitian_codebookOutput {L : ℕ} {W : X → Matrix d d ℂ} (C : Fin L → X)
    (hW : ∀ l, (W (C l)).IsHermitian) : (codebookOutput W C).IsHermitian := by
  rw [codebookOutput_def]
  exact (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero
    fun l _ ↦ hW l).smul (IsSelfAdjoint.all (L : ℝ)⁻¹)

/-- If every codeword matrix `W (C l)` is positive semidefinite, then `codebookOutput W C` is
positive semidefinite. -/
theorem posSemidef_codebookOutput {L : ℕ} {W : X → Matrix d d ℂ} (C : Fin L → X)
    (hW : ∀ l, (W (C l)).PosSemidef) : (codebookOutput W C).PosSemidef := by
  rw [codebookOutput_def]
  exact (posSemidef_sum Finset.univ fun l _ ↦ hW l).smul (inv_nonneg.mpr (Nat.cast_nonneg L))

/-- Real trace of `codebookOutput W C` for a C-Q channel `W` and a nonempty codebook (`0 < L`). -/
theorem re_trace_codebookOutput [Fintype d] {L : ℕ} {W : X → Matrix d d ℂ}
    (hW : IsCQChannel W) (C : Fin L → X) (hL : 0 < L) :
    RCLike.re (codebookOutput W C).trace = 1 := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [codebookOutput_def, trace_smul, trace_sum, RCLike.smul_re, map_sum]
  simp only [(hW _).re_trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hL']

/-- For a C-Q channel `W` and any codebook `C : Fin L → X` of positive size `0 < L`, the codebook
output state `codebookOutput W C` ($W_{\mathcal{C}}$) is a density matrix. -/
theorem isDensityMatrix_codebookOutput [Fintype d] {L : ℕ} {W : X → Matrix d d ℂ}
    (hW : IsCQChannel W) (C : Fin L → X) (hL : 0 < L) :
    (codebookOutput W C).IsDensityMatrix := by
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [isDensityMatrix_iff]
  refine ⟨posSemidef_codebookOutput C (fun l ↦ (hW (C l)).posSemidef), ?_⟩
  rw [codebookOutput_def, trace_smul, trace_sum, Complex.real_smul]
  simp only [(hW _).trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hL']

end CodebookOutput

section TraceDist

variable [Fintype d]

/-- For any square matrix `A : Matrix d d ℂ`, the Schatten-1 norm `schattenNorm 1 A` equals the
trace norm `A.traceNorm`. -/
theorem schattenNorm_one_eq_traceNorm [DecidableEq d] (A : Matrix d d ℂ) :
    schattenNorm 1 A = A.traceNorm := by
  rw [Matrix.schattenNorm_one, Matrix.traceNorm_eq_sum_singularValues]

/-- Canonical `Matrix.traceDist` equals half the `Matrix.traceNorm` of the difference:
`Matrix.traceDist A B = (1 / 2 : ℝ) * (A - B).traceNorm`. -/
theorem traceDist_eq_half_traceNorm [DecidableEq d] (A B : Matrix d d ℂ) :
    Matrix.traceDist A B = (1 / 2 : ℝ) * (A - B).traceNorm := by
  rw [Matrix.traceDist_def, schattenNorm_one_eq_traceNorm, div_eq_inv_mul, one_div]

/-- For positive semidefinite matrices `A` and `B` of real trace at most `1` (in particular,
sub-normalized quantum states), `Matrix.traceDist A B ≤ 1`. -/
theorem traceDist_le_one_of_posSemidef [DecidableEq d] {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htrA : RCLike.re A.trace ≤ 1) (htrB : RCLike.re B.trace ≤ 1) :
    Matrix.traceDist A B ≤ 1 := by
  have hsub : schattenNorm 1 (A - B) ≤ 2 := by
    calc schattenNorm 1 (A - B)
        = schattenNorm 1 (A + (-1 : ℂ) • B) := by simp [sub_eq_add_neg]
      _ ≤ schattenNorm 1 A + schattenNorm 1 ((-1 : ℂ) • B) := schattenNorm_add_le le_rfl _ _
      _ = RCLike.re A.trace + RCLike.re B.trace := by
          rw [hA.schattenNorm_one, schattenNorm_smul zero_lt_one, norm_neg, norm_one, one_mul,
            hB.schattenNorm_one]
      _ ≤ 2 := by linarith
  rw [Matrix.traceDist_def]
  linarith

/-- Triangle inequality for finite sums in `Matrix.traceNorm`:
`(∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm`. -/
theorem traceNorm_finset_sum_le {ι V : Type*} [Fintype V] (s : Finset ι)
    (f : ι → Matrix V V ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

end TraceDist

end CQChannel

end Papers.arxiv_2601_12230
