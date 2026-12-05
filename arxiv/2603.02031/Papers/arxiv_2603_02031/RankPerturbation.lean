module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Atreya Vedantam and Radha Krishna Ganti, "Characterization of Blind Code Rate Recovery in Linear
Block Codes", arXiv:2603.02031 (v1), https://arxiv.org/abs/2603.02031. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.EntropyTail
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import TauCeti.InformationTheory.Coding.Systematic.RowReduction

/-!
# Parity-Check Dependency Sets, Rank Perturbation, and Minimum Distance Bounds

This module formalizes the parity-check dependency sets `𝒮_i`, the rank-preservation and
rank-increase analysis for perturbed parity relations, non-asymptotic conditional probabilistic
lower bounds under independent Bernoulli bit-flip noise, and the binary entropy and minimum
distance bounds from Vedantam and Ganti, *Characterization of Blind Code Rate Recovery in Linear
Block Codes* (`arXiv:2603.02031v1`).

## Main declarations

- `Papers.arxiv_2603_02031.hammingNorm_add_le`, `Papers.arxiv_2603_02031.hammingNorm_sum_le`,
  `Papers.arxiv_2603_02031.hammingMinDist_pos_of_linearIndependent`: subadditivity of
  `hammingNorm` and positivity of `Set.hammingMinDist` on spans of linearly independent binary
  vectors.
- `Papers.arxiv_2603_02031.parityCheckCoeffs`, `Papers.arxiv_2603_02031.parityCheckSupport`,
  `Papers.arxiv_2603_02031.noiseless_parityCheck_relation`,
  `Papers.arxiv_2603_02031.singleParityColError_breaks_relation`,
  `Papers.arxiv_2603_02031.singleParityColError_preserves_other_relations`,
  `Papers.arxiv_2603_02031.singleMessageColError_breaks_incident_relations`,
  `Papers.arxiv_2603_02031.rank_singleParityColError_eq_add_one`: parity-check dependency sets
  `𝒮_i`, single-column error disruption laws, and rank-increase law under a single parity-column
  bit error.
- `Papers.arxiv_2603_02031.augmentedWordMatrix`,
  `Papers.arxiv_2603_02031.rank_augmentedWordMatrix_sum`,
  `Papers.arxiv_2603_02031.rank_augmentedWordMatrix_eq_add_one_of_weight_lt`,
  `Papers.arxiv_2603_02031.exists_rank_increase_witness`: algebraic rank-increase
  characterization under additive bit-flip errors below minimum distance without cancellation.
- `Papers.arxiv_2603_02031.errorMatrixLaw`,
  `Papers.arxiv_2603_02031.condRankIncreaseProb`,
  `Papers.arxiv_2603_02031.condRankIncreaseProb_ge_nonneg_weight`,
  `Papers.arxiv_2603_02031.condRankIncreaseProb_ge_single_error`: non-asymptotic conditional
  probabilistic lower bounds on rank increase over product `ProbabilityTheory.bernoulliMeasure`
  noise.
- `Papers.arxiv_2603_02031.qaryEntropyBase_two_le_two_mul_sqrt`,
  `Papers.arxiv_2603_02031.minDistance_ge_repaired`: elementary binary entropy bound
  `H₂(x) ≤ 2 √(x(1 - x))` on `[0, 1]` and repaired minimum-distance bound
  `d_m ≥ (M_s - d)² / (4 M_s)`.

## Source correspondence

- `withappendices.tex`: Section IV (Analysis, lines 165–195,
  parity-check dependency sets `𝒮_i`, Theorem 1 `\eqref{rankincrease}`) and Appendix A (Proof of
  Theorem 1, lines 318–341, minimum distance bound `\eqref{mindist}`).

## Formalization notes

- In Appendix A (`\eqref{mindist}`), squaring `2 √((d_m / M_s)(1 - d_m / M_s)) ≥ 1 - d / M_s`
  and dropping `1 - d_m / M_s ≤ 1` yields `d_m ≥ (M_s - d)² / (4 M_s)` rather than
  `(M_s - k)² / (2 M_s)`.
- In Theorem 1 (`\eqref{rankincrease}`), the proof omits error-cancellation configurations
  `e ⊕ ⨁_{i=1}^d e_i = 0` (such as simultaneous single-bit errors `e₁ = e ≠ 0`) and replaces
  the discrete binomial tail with an unquantified Gaussian CDF approximation. This module proves the
  exact non-asymptotic algebraic and probabilistic bounds; explicit counterexamples to the unamended
  inequalities are provided in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2603_02031

open Matrix Finset Real MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma vec_neg_eq_self {M_s : ℕ} (x : Fin M_s → ZMod 2) : -x = x := by
  ext i
  exact CharTwo.neg_eq (x i)

private lemma vec_add_self {M_s : ℕ} (x : Fin M_s → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

/-! ### Hamming norm subadditivity and minimum distance positivity over `ZMod 2` -/

/-- Subadditivity (triangle inequality) of `hammingNorm` over `ZMod 2`. -/
theorem hammingNorm_add_le {M_s : ℕ} (x y : Fin M_s → ZMod 2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  calc
    hammingNorm (x + y) = hammingNorm (-x + y) := by rw [vec_neg_eq_self]
    _ = hammingDist x y := (hammingDist_eq_hammingNorm x y).symm
    _ ≤ hammingDist x 0 + hammingDist 0 y := hammingDist_triangle x 0 y
    _ = hammingNorm x + hammingNorm y := by rw [hammingDist_zero_right, hammingDist_zero_left]

/-- Subadditivity of `hammingNorm` over finite sums in `ZMod 2`. -/
theorem hammingNorm_sum_le {ι M_s : ℕ} (s : Finset (Fin ι))
    (f : Fin ι → Fin M_s → ZMod 2) :
    hammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The span of `d ≥ 1` linearly independent binary vectors has positive `Set.hammingMinDist`. -/
theorem hammingMinDist_pos_of_linearIndependent {M_s d : ℕ} (hd : 0 < d)
    (m : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m) :
    0 < (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist := by
  rw [Set.hammingMinDist_pos_iff]
  refine ⟨0, Submodule.zero_mem _, m ⟨0, hd⟩,
    Submodule.subset_span (Set.mem_range_self _), ?_⟩
  exact (hm.ne_zero ⟨0, hd⟩).symm

/-! ### Parity-check dependency sets `𝒮_i` -/

/-- Systematic parity-check coefficient matrix `A = (G_s)⁻¹ G_{sᶜ}` giving each parity-check
coordinate `q ∈ sᶜ` as a `ZMod 2`-linear combination of the information coordinates `j ∈ s`. -/
def parityCheckCoeffs {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (s : Set (Fin n)) (hs : TauCeti.IsInformationSet G.generatedBy s) (j : s) (q : ↥sᶜ) :
    ZMod 2 :=
  hs.generatorMatrix j q

/-- Definitional expansion of `Papers.arxiv_2603_02031.parityCheckCoeffs`. -/
theorem parityCheckCoeffs_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (s : Set (Fin n)) (hs : TauCeti.IsInformationSet G.generatedBy s) (j : s) (q : ↥sᶜ) :
    parityCheckCoeffs G s hs j q = hs.generatorMatrix j q := rfl

/-- The dependency set `𝒮_q = {w_j : λ_{q,j} ≠ 0} ∪ {p_q}` associated to parity-check coordinate
`q ∈ sᶜ`. -/
def parityCheckSupport {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (s : Set (Fin n)) [Fintype s] (hs : TauCeti.IsInformationSet G.generatedBy s)
    (q : ↥sᶜ) : Finset (Fin n) := by
  classical
  exact insert q.1 ((Finset.univ.filter fun j : s ↦ parityCheckCoeffs G s hs j q ≠ 0).image
    Subtype.val)

/-- An information coordinate `j : s` belongs to `parityCheckSupport G s hs q` if and only if
`parityCheckCoeffs G s hs j q ≠ 0`. -/
theorem mem_parityCheckSupport_coe_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (s : Set (Fin n)) [Fintype s] (hs : TauCeti.IsInformationSet G.generatedBy s)
    (j : s) (q : ↥sᶜ) :
    j.1 ∈ parityCheckSupport G s hs q ↔ parityCheckCoeffs G s hs j q ≠ 0 := by
  classical
  unfold parityCheckSupport
  rw [Finset.mem_insert, Finset.mem_image]
  have hjq : j.1 ≠ q.1 := fun h ↦ q.2 (h ▸ j.2)
  simp [hjq, Subtype.coe_injective.eq_iff]

/-- Every codeword in `G.generatedBy` satisfies the parity-check linear relation on `q ∈ sᶜ`. -/
theorem codeword_parityCheck_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (s : Set (Fin n)) [Fintype s] (hs : TauCeti.IsInformationSet G.generatedBy s)
    {c : Fin n → ZMod 2} (hc : c ∈ G.generatedBy) (q : ↥sᶜ) :
    c q.1 = ∑ j : s, parityCheckCoeffs G s hs j q * c j.1 := by
  have hgen : hs.generatorMatrix.generatedBy = G.generatedBy := hs.generatedBy_generatorMatrix
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (hgen ▸ hc)
  have ha_eval : ∀ i : Fin n, (a ᵥ* hs.generatorMatrix) i = c i := fun i ↦ congrFun ha i
  have hj_eq : ∀ j : s, a j = c j.1 := fun j ↦ by
    have hj := ha_eval j.1
    simp only [Matrix.vecMul, dotProduct] at hj
    have hsub := congrFun (congrFun hs.generatorMatrix_submatrix j)
    have hsum : ∑ r : s, a r * hs.generatorMatrix r j.1 = a j := by
      have hdiag := congrFun (congrFun hs.generatorMatrix_submatrix j) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq] at hdiag
      rw [@Finset.sum_eq_single s (ZMod 2) _ Finset.univ
        (fun r ↦ a r * hs.generatorMatrix r j.1) j
        (fun r _ hrj ↦ by
          have hr := congrFun (congrFun hs.generatorMatrix_submatrix r) j
          simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, hrj, ↓reduceIte] at hr
          rw [hr, mul_zero])
        (fun hjmem ↦ absurd (Finset.mem_univ j) hjmem), hdiag, mul_one]
    rw [hsum] at hj
    exact hj
  have hq := (ha_eval q.1).symm
  simp only [Matrix.vecMul, dotProduct, parityCheckCoeffs_def] at hq ⊢
  refine hq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hj_eq j, mul_comm]

/-- In a noiseless word matrix `W` whose rows lie in `G.generatedBy`, every parity-check column
`W.col q` is the exact `ZMod 2`-linear combination `∑ j : s, parityCheckCoeffs G s hs j q • W.col j`
of the message columns (equivalently `∑ j : s, λ_{q,j} • W.col j + W.col q = 0`). -/
theorem noiseless_parityCheck_relation {M_s k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (s : Set (Fin n)) [Fintype s]
    (hs : TauCeti.IsInformationSet G.generatedBy s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (hW : ∀ i : Fin M_s, W.row i ∈ G.generatedBy)
    (q : ↥sᶜ) :
    W.col q.1 = ∑ j : s, parityCheckCoeffs G s hs j q • W.col j.1 := by
  ext i
  simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact codeword_parityCheck_eq G s hs (hW i) q

/-- A single nonzero error vector `err ≠ 0` added to parity-check column `q` breaks the parity-check
relation for `q` while preserving all other parity-check relations. -/
theorem singleParityColError_breaks_relation {M_s k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (s : Set (Fin n)) [Fintype s]
    (hs : TauCeti.IsInformationSet G.generatedBy s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (hW : ∀ i : Fin M_s, W.row i ∈ G.generatedBy)
    (q : ↥sᶜ) (err : Fin M_s → ZMod 2) (herr : err ≠ 0) :
    let W' : Matrix (Fin M_s) (Fin n) (ZMod 2) :=
      Matrix.of fun i col ↦ W i col + if col = q.1 then err i else 0
    W'.col q.1 ≠ ∑ j : s, parityCheckCoeffs G s hs j q • W'.col j.1 := by
  intro W' hrel
  have hclean := noiseless_parityCheck_relation G s hs W hW q
  have hcol_q : W'.col q.1 = W.col q.1 + err := by
    ext i
    simp [W']
  have hcol_msg : ∀ j : s, W'.col j.1 = W.col j.1 := fun j ↦ by
    have hjq : j.1 ≠ q.1 := fun h ↦ q.2 (h ▸ j.2)
    ext i
    simp [W', hjq]
  rw [hcol_q] at hrel
  have hsum_eq : ∑ j : s, parityCheckCoeffs G s hs j q • W'.col j.1 =
      ∑ j : s, parityCheckCoeffs G s hs j q • W.col j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hcol_msg j]
  rw [hsum_eq, ← hclean] at hrel
  have h0 : err = 0 := by
    simpa using (congrArg (fun z ↦ z - W.col q.1) hrel)
  exact herr h0

/-- A single error vector `err` added to parity-check column `q` leaves every other parity-check
dependency relation `q' ≠ q` intact. -/
theorem singleParityColError_preserves_other_relations {M_s k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (s : Set (Fin n)) [Fintype s]
    (hs : TauCeti.IsInformationSet G.generatedBy s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (hW : ∀ i : Fin M_s, W.row i ∈ G.generatedBy)
    (q q' : ↥sᶜ) (hqq' : q' ≠ q) (err : Fin M_s → ZMod 2) :
    let W' : Matrix (Fin M_s) (Fin n) (ZMod 2) :=
      Matrix.of fun i col ↦ W i col + if col = q.1 then err i else 0
    W'.col q'.1 = ∑ j : s, parityCheckCoeffs G s hs j q' • W'.col j.1 := by
  intro W'
  have hq'_ne : q'.1 ≠ q.1 := fun h ↦ hqq' (Subtype.ext h)
  have hcol_q' : W'.col q'.1 = W.col q'.1 := by
    ext i
    simp [W', hq'_ne]
  have hcol_msg : ∀ j : s, W'.col j.1 = W.col j.1 := fun j ↦ by
    have hjq : j.1 ≠ q.1 := fun h ↦ q.2 (h ▸ j.2)
    ext i
    simp [W', hjq]
  rw [hcol_q', noiseless_parityCheck_relation G s hs W hW q']
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol_msg j]

/-- A single nonzero error vector `err ≠ 0` added to message column `j₀ : s` breaks every
parity-check dependency relation `𝒮_q` containing `j₀`. -/
theorem singleMessageColError_breaks_incident_relations {M_s k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (s : Set (Fin n)) [Fintype s]
    (hs : TauCeti.IsInformationSet G.generatedBy s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (hW : ∀ i : Fin M_s, W.row i ∈ G.generatedBy)
    (j₀ : s) (err : Fin M_s → ZMod 2) (herr : err ≠ 0)
    (q : ↥sᶜ) (hq : j₀.1 ∈ parityCheckSupport G s hs q) :
    let W' : Matrix (Fin M_s) (Fin n) (ZMod 2) :=
      Matrix.of fun i col ↦ W i col + if col = j₀.1 then err i else 0
    W'.col q.1 ≠ ∑ j : s, parityCheckCoeffs G s hs j q • W'.col j.1 := by
  intro W' hrel
  have hcoeff : parityCheckCoeffs G s hs j₀ q = 1 :=
    (zmod2_eq_zero_or_one _).resolve_left ((mem_parityCheckSupport_coe_iff G s hs j₀ q).mp hq)
  have hclean := noiseless_parityCheck_relation G s hs W hW q
  have hjq : q.1 ≠ j₀.1 := fun h ↦ q.2 (h ▸ j₀.2)
  have hcol_q : W'.col q.1 = W.col q.1 := by
    ext i
    simp [W', hjq]
  have hcol_msg : ∀ j : s, W'.col j.1 = W.col j.1 + if j = j₀ then err else 0 := fun j ↦ by
    ext i
    by_cases hj : j = j₀
    · subst hj; simp [W']
    · have hj_val : j.1 ≠ j₀.1 := fun h ↦ hj (Subtype.ext h)
      simp [W', hj, hj_val]
  rw [hcol_q] at hrel
  have hsum : ∑ j : s, parityCheckCoeffs G s hs j q • W'.col j.1 =
      (∑ j : s, parityCheckCoeffs G s hs j q • W.col j.1) + err := by
    simp_rw [hcol_msg, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
      (fun hj ↦ absurd (Finset.mem_univ j₀) hj)]
    simp [hcoeff]
  rw [hsum, ← hclean] at hrel
  have h0 : err = 0 := by
    simpa using (congrArg (fun z ↦ z - W.col q.1) hrel.symm)
  exact herr h0

/-! ### Toy model and algebraic rank-perturbation theorem -/

/-- `M_s × (d + 1)` matrix formed by `d` message columns `m₁, ..., m_d` and one parity
column `p`. -/
def augmentedWordMatrix {M_s d : ℕ} (m : Fin d → Fin M_s → ZMod 2)
    (p : Fin M_s → ZMod 2) : Matrix (Fin M_s) (Fin (d + 1)) (ZMod 2) :=
  Matrix.of fun r j ↦ Fin.lastCases p m j r

/-- Definitional expansion of `Papers.arxiv_2603_02031.augmentedWordMatrix`. -/
theorem augmentedWordMatrix_def {M_s d : ℕ} (m : Fin d → Fin M_s → ZMod 2)
    (p : Fin M_s → ZMod 2) :
    augmentedWordMatrix m p = Matrix.of fun r j ↦ Fin.lastCases p m j r := rfl

/-- Message columns `0, ..., d - 1` of `augmentedWordMatrix m p`. -/
@[simp]
theorem augmentedWordMatrix_col_castSucc {M_s d : ℕ} (m : Fin d → Fin M_s → ZMod 2)
    (p : Fin M_s → ZMod 2) (i : Fin d) :
    (augmentedWordMatrix m p).col i.castSucc = m i := by
  ext r
  simp [augmentedWordMatrix_def]

/-- Parity column `d` of `augmentedWordMatrix m p`. -/
@[simp]
theorem augmentedWordMatrix_col_last {M_s d : ℕ} (m : Fin d → Fin M_s → ZMod 2)
    (p : Fin M_s → ZMod 2) :
    (augmentedWordMatrix m p).col (Fin.last d) = p := by
  ext r
  simp [augmentedWordMatrix_def]

/-- The rank of an `M_s × (d + 1)` matrix is at most `d + 1`. -/
theorem rank_augmentedWordMatrix_le {M_s d : ℕ} (m : Fin d → Fin M_s → ZMod 2)
    (p : Fin M_s → ZMod 2) :
    (augmentedWordMatrix m p).rank ≤ d + 1 := by
  simpa using (augmentedWordMatrix m p).rank_le_width

/-- When `m₁, ..., m_d` are linearly independent and `p ∈ span(m₁, ..., m_d)`, the noiseless
augmented matrix has rank `d`. -/
theorem rank_augmentedWordMatrix_eq_of_mem_span {M_s d : ℕ}
    (m : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m)
    {p : Fin M_s → ZMod 2} (hp : p ∈ Submodule.span (ZMod 2) (Set.range m)) :
    (augmentedWordMatrix m p).rank = d := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (augmentedWordMatrix m p).col = insert p (Set.range m) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => left; simp
      | cast i => right; exact ⟨i, by simp⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨Fin.last d, by simp⟩
      · exact ⟨i.castSucc, by simp⟩
  rw [hrange, Submodule.span_insert_eq_span hp, finrank_span_eq_card hm, Fintype.card_fin]

/-- In particular, for `p = ∑ i, m i` with linearly independent `m`, the noiseless augmented
matrix has rank `d`. -/
theorem rank_augmentedWordMatrix_sum {M_s d : ℕ}
    (m : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m) :
    (augmentedWordMatrix m (∑ i : Fin d, m i)).rank = d :=
  rank_augmentedWordMatrix_eq_of_mem_span m hm
    (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (Set.mem_range_self i))

/-- Exact algebraic dichotomy for rank preservation under bit-flip errors `(e₁, ..., e_d, e_p)` on
`p = ∑ i, m i`: if the perturbed matrix `[m₁' | ... | m_d' | p']` fails to have rank `d + 1`,
then either the total error weight is at least `(span m : Set _).hammingMinDist`, or
`e_p = ∑ i, e_i`. -/
theorem rank_augmentedWordMatrix_lt_add_one_imp {M_s d : ℕ}
    (m e : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m)
    (ep : Fin M_s → ZMod 2)
    (hrank : (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).rank < d + 1) :
    (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist ≤
        hammingNorm ep + ∑ i : Fin d, hammingNorm (e i) ∨
      ep = ∑ i : Fin d, e i := by
  set S := Submodule.span (ZMod 2) (Set.range m)
  set m' : Fin d → Fin M_s → ZMod 2 := fun i ↦ m i + e i
  set p' : Fin M_s → ZMod 2 := (∑ i, m i) + ep
  have hnot_li : ¬ LinearIndependent (ZMod 2) (augmentedWordMatrix m' p').col := by
    intro hli
    have hcard := finrank_span_eq_card hli
    rw [← Matrix.rank_eq_finrank_span_cols, Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨coeff, hcomb, j₀, hj₀⟩ := hnot_li
  have hcomb' : coeff (Fin.last d) • p' + ∑ i : Fin d, coeff i.castSucc • m' i = 0 := by
    rw [← hcomb, Fin.sum_univ_castSucc, add_comm]
    simp
  rcases zmod2_eq_zero_or_one (coeff (Fin.last d)) with hlast | hlast
  · left
    have hcoeff_msg : ∃ i : Fin d, coeff i.castSucc ≠ 0 := by
      induction j₀ using Fin.lastCases with
      | last => exact absurd hlast hj₀
      | cast i => exact ⟨i, hj₀⟩
    have hsum_m' : ∑ i : Fin d, coeff i.castSucc • (m i + e i) = 0 := by
      simpa [hlast, m'] using hcomb'
    have heq : ∑ i : Fin d, coeff i.castSucc • e i = ∑ i : Fin d, coeff i.castSucc • m i := by
      have hsplit : (∑ i : Fin d, coeff i.castSucc • m i) +
          (∑ i : Fin d, coeff i.castSucc • e i) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum_m'
        rw [smul_add]
      have hneg := eq_neg_of_add_eq_zero_left hsplit
      rw [vec_neg_eq_self] at hneg
      exact hneg.symm
    have hm_mem : (∑ i : Fin d, coeff i.castSucc • m i) ∈ S :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hm_ne : (∑ i : Fin d, coeff i.castSucc • m i) ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := hcoeff_msg
      exact hi ((Fintype.linearIndependent_iff.mp hm) (fun j ↦ coeff j.castSucc) hz i)
    have hdm := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem S) hm_mem hm_ne
    rw [← heq] at hdm
    have hwt := (hammingNorm_sum_le Finset.univ fun i ↦ coeff i.castSucc • e i).trans
      (Finset.sum_le_sum fun i _ ↦ hammingNorm_smul_le_hammingNorm (k := coeff i.castSucc))
    omega
  · let c : Fin d → ZMod 2 := fun i ↦ coeff i.castSucc
    have hp'_eq : p' = ∑ i : Fin d, c i • m' i := by
      rw [hlast, one_smul] at hcomb'
      have hneg := eq_neg_of_add_eq_zero_left hcomb'
      rw [vec_neg_eq_self] at hneg
      exact hneg
    have hid : ep + ∑ i : Fin d, c i • e i = ∑ i : Fin d, (1 - c i) • m i := by
      have hexp : (∑ i : Fin d, m i) + ep =
          (∑ i : Fin d, c i • m i) + ∑ i : Fin d, c i • e i := by
        simpa [p', m', smul_add, Finset.sum_add_distrib] using hp'_eq
      have hsub : (∑ i : Fin d, m i) - (∑ i : Fin d, c i • m i) =
          ∑ i : Fin d, (1 - c i) • m i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_smul, one_smul]
      have hsub_add : (∑ i : Fin d, m i) - (∑ i : Fin d, c i • m i) =
          (∑ i : Fin d, m i) + (∑ i : Fin d, c i • m i) := by
        rw [sub_eq_add_neg, vec_neg_eq_self]
      rw [← hsub, hsub_add]
      calc
        ep + ∑ i : Fin d, c i • e i
            = ((∑ i : Fin d, m i) + (∑ i : Fin d, m i)) +
                (ep + ∑ i : Fin d, c i • e i) := by
              rw [vec_add_self, zero_add]
        _ = (∑ i : Fin d, m i) + (((∑ i : Fin d, m i) + ep) + ∑ i : Fin d, c i • e i) := by abel
        _ = (∑ i : Fin d, m i) + ((((∑ i : Fin d, c i • m i) + ∑ i : Fin d, c i • e i) +
              ∑ i : Fin d, c i • e i)) := by rw [hexp]
        _ = (∑ i : Fin d, m i) + ∑ i : Fin d, c i • m i := by
              rw [add_assoc, vec_add_self, add_zero]
    by_cases hzero : ep + ∑ i : Fin d, c i • e i = 0
    · right
      have hm_zero : ∑ i : Fin d, (1 - c i) • m i = 0 := hid.symm.trans hzero
      have hc_one : ∀ i : Fin d, c i = 1 := fun i ↦ by
        have hci := (Fintype.linearIndependent_iff.mp hm) (fun j ↦ 1 - c j) hm_zero i
        exact (sub_eq_zero.mp hci).symm
      have he_zero : ep + ∑ i : Fin d, e i = 0 := by
        simpa [hc_one] using hzero
      have hneg := eq_neg_of_add_eq_zero_left he_zero
      rwa [vec_neg_eq_self] at hneg
    · left
      have hm_mem : (∑ i : Fin d, (1 - c i) • m i) ∈ S :=
        Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      have hdm := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem S) hm_mem (hid ▸ hzero)
      rw [← hid] at hdm
      have hwt : hammingNorm (ep + ∑ i : Fin d, c i • e i) ≤
          hammingNorm ep + ∑ i : Fin d, hammingNorm (e i) :=
        (hammingNorm_add_le _ _).trans (Nat.add_le_add_left
          ((hammingNorm_sum_le Finset.univ fun i ↦ c i • e i).trans
            (Finset.sum_le_sum fun i _ ↦ hammingNorm_smul_le_hammingNorm (k := c i))) _)
      omega

/-- **Repaired algebraic rank-increase theorem**: for linearly independent `m₁, ..., m_d` with
`p = ∑ i, m i` and `d_m = (span m : Set _).hammingMinDist`, if the total error weight is strictly
less than `d_m` and the parity error does not cancel the sum of message errors
(`e_p ≠ ∑ i, e_i`), then the rank strictly increases from `d` to `d + 1`. -/
theorem rank_augmentedWordMatrix_eq_add_one_of_weight_lt {M_s d : ℕ}
    (m e : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m)
    (ep : Fin M_s → ZMod 2)
    (hwt : hammingNorm ep + ∑ i : Fin d, hammingNorm (e i) <
      (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist)
    (hne : ep ≠ ∑ i : Fin d, e i) :
    (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).rank = d + 1 := by
  refine le_antisymm (rank_augmentedWordMatrix_le _ _) ?_
  by_contra hlt
  push Not at hlt
  rcases rank_augmentedWordMatrix_lt_add_one_imp m e hm ep hlt with hge | heq
  · omega
  · exact hne heq

/-- Corollary when each individual column error has weight `< d_m / (d + 1)` and `e_p ≠ ∑ i, e_i`
(e.g., errors restricted to `p` with `0 < wt(e_p) < d_m`). -/
theorem rank_augmentedWordMatrix_eq_add_one_of_each_weight_mul_lt {M_s d : ℕ}
    (m e : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m)
    (ep : Fin M_s → ZMod 2)
    (hep : (d + 1) * hammingNorm ep <
      (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist)
    (he : ∀ i : Fin d, (d + 1) * hammingNorm (e i) <
      (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist)
    (hne : ep ≠ ∑ i : Fin d, e i) :
    (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).rank = d + 1 := by
  refine rank_augmentedWordMatrix_eq_add_one_of_weight_lt m e hm ep ?_ hne
  set dm := (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist
  have hsum_mul : (d + 1) * (hammingNorm ep + ∑ i : Fin d, hammingNorm (e i)) <
      (d + 1) * dm := by
    rw [mul_add, Finset.mul_sum]
    have hlt_sum : ∑ i : Fin d, (d + 1) * hammingNorm (e i) ≤ ∑ _i : Fin d, (dm - 1) :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (he i)
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hlt_sum
    have hdm_pos : 0 < dm := lt_of_le_of_lt (Nat.zero_le _) hep
    calc
      (d + 1) * hammingNorm ep + ∑ i : Fin d, (d + 1) * hammingNorm (e i)
          ≤ (dm - 1) + d * (dm - 1) := Nat.add_le_add (Nat.le_pred_of_lt hep) hlt_sum
      _ = (d + 1) * (dm - 1) := by ring
      _ < (d + 1) * dm := Nat.mul_lt_mul_of_pos_left (Nat.pred_lt hdm_pos.ne') (Nat.succ_pos d)
  exact Nat.lt_of_mul_lt_mul_left hsum_mul

/-! ### Non-asymptotic probabilistic lower bound over product Bernoulli noise -/

/-- Product `ProbabilityTheory.bernoulliMeasure 1 0 p` law on `(d + 1) × M_s` binary error
matrices. -/
def errorMatrixLaw (d M_s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Measure (Fin (d + 1) × Fin M_s → ZMod 2) :=
  MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) (0 : ZMod 2) p

/-- Definitional expansion of `Papers.arxiv_2603_02031.errorMatrixLaw`. -/
theorem errorMatrixLaw_def (d M_s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    errorMatrixLaw d M_s p =
      MeasureTheory.Measure.pi fun _ ↦
        ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) (0 : ZMod 2) p := rfl

/-- Total Hamming weight of an error matrix `ω : Fin (d + 1) × Fin M_s → ZMod 2`. -/
def errorMatrixWeight {d M_s : ℕ} (ω : Fin (d + 1) × Fin M_s → ZMod 2) : ℕ :=
  hammingNorm (fun r ↦ ω (Fin.last d, r)) +
    ∑ i : Fin d, hammingNorm (fun r ↦ ω (i.castSucc, r))

/-- Definitional expansion of `Papers.arxiv_2603_02031.errorMatrixWeight`. -/
theorem errorMatrixWeight_def {d M_s : ℕ} (ω : Fin (d + 1) × Fin M_s → ZMod 2) :
    errorMatrixWeight ω = hammingNorm (fun r ↦ ω (Fin.last d, r)) +
      ∑ i : Fin d, hammingNorm (fun r ↦ ω (i.castSucc, r)) := rfl

/-- Total Hamming weight of `ω` vanishes if and only if `ω = 0`. -/
@[simp]
theorem errorMatrixWeight_eq_zero_iff {d M_s : ℕ} (ω : Fin (d + 1) × Fin M_s → ZMod 2) :
    errorMatrixWeight ω = 0 ↔ ω = 0 := by
  rw [errorMatrixWeight_def, Nat.add_eq_zero_iff, hammingNorm_eq_zero,
    Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, hammingNorm_eq_zero, funext_iff]
  constructor
  · rintro ⟨hlast, hcast⟩ ⟨j, r⟩
    induction j using Fin.lastCases with
    | last => exact hlast r
    | cast i => exact hcast i r
  · intro hzero
    exact ⟨fun r ↦ hzero _, fun i r ↦ hzero _⟩

/-- Probability of the zero error matrix `ω = 0` is `(1 - p) ^ ((d + 1) * M_s)`. -/
theorem measureReal_errorMatrixLaw_zero (d M_s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (errorMatrixLaw d M_s p).real {(0 : Fin (d + 1) × Fin M_s → ZMod 2)} =
      (1 - (p : ℝ)) ^ ((d + 1) * M_s) := by
  have hzero_mass :
      (ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) (0 : ZMod 2) p).real {(0 : ZMod 2)} =
        1 - (p : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
      (measurableSet_singleton (0 : ZMod 2)) (by decide) (Set.mem_singleton (0 : ZMod 2))
  rw [errorMatrixLaw_def, ← Set.univ_pi_singleton (0 : Fin (d + 1) × Fin M_s → ZMod 2),
    measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, Pi.zero_apply, hzero_mass, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

/-- Probability of having at least one bit error in the `(d + 1) × M_s` error matrix is
`1 - (1 - p) ^ ((d + 1) * M_s)`. -/
theorem measureReal_errorMatrixWeight_pos (d M_s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (errorMatrixLaw d M_s p).real {ω | 0 < errorMatrixWeight ω} =
      1 - (1 - (p : ℝ)) ^ ((d + 1) * M_s) := by
  have hset : {ω : Fin (d + 1) × Fin M_s → ZMod 2 | 0 < errorMatrixWeight ω} =
      {(0 : Fin (d + 1) × Fin M_s → ZMod 2)}ᶜ := by
    ext ω
    simp [Nat.pos_iff_ne_zero]
  rw [hset, errorMatrixLaw_def, measureReal_compl (measurableSet_singleton _), probReal_univ,
    ← errorMatrixLaw_def, measureReal_errorMatrixLaw_zero d M_s p]

/-- Conditional probability `p₁` that the rank increases from `d` to `d + 1` given at least one
bit error in the `(d + 1) × M_s` word matrix. -/
def condRankIncreaseProb {M_s d : ℕ} (m : Fin d → Fin M_s → ZMod 2)
    (p : Fin M_s → ZMod 2) (pe : Set.Icc (0 : ℝ) 1) : ℝ :=
  (errorMatrixLaw d M_s pe).real
      {ω | (augmentedWordMatrix (fun i r ↦ m i r + ω (i.castSucc, r))
        (fun r ↦ p r + ω (Fin.last d, r))).rank = d + 1 ∧ 0 < errorMatrixWeight ω} /
    (errorMatrixLaw d M_s pe).real {ω | 0 < errorMatrixWeight ω}

/-- Definitional expansion of `Papers.arxiv_2603_02031.condRankIncreaseProb`. -/
theorem condRankIncreaseProb_def {M_s d : ℕ} (m : Fin d → Fin M_s → ZMod 2)
    (p : Fin M_s → ZMod 2) (pe : Set.Icc (0 : ℝ) 1) :
    condRankIncreaseProb m p pe =
      (errorMatrixLaw d M_s pe).real
          {ω | (augmentedWordMatrix (fun i r ↦ m i r + ω (i.castSucc, r))
            (fun r ↦ p r + ω (Fin.last d, r))).rank = d + 1 ∧ 0 < errorMatrixWeight ω} /
        (errorMatrixLaw d M_s pe).real {ω | 0 < errorMatrixWeight ω} := rfl

/-- **Non-asymptotic conditional probabilistic lower bound on `p₁`**: for linearly independent
`m₁, ..., m_d` with `p = ∑ i, m i` and `d_m = (span m : Set _).hammingMinDist`, `p₁` is lower
bounded by the conditional probability of having `0 < totalWeight ω < d_m` and no error
cancellation `e_p ≠ ∑ i, e_i`. -/
theorem condRankIncreaseProb_ge_nonneg_weight {M_s d : ℕ}
    (m : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m)
    (pe : Set.Icc (0 : ℝ) 1) :
    (errorMatrixLaw d M_s pe).real
        {ω | 0 < errorMatrixWeight ω ∧
          errorMatrixWeight ω <
            (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist ∧
          (fun r ↦ ω (Fin.last d, r)) ≠ ∑ i : Fin d, fun r ↦ ω (i.castSucc, r)} /
      (1 - (1 - (pe : ℝ)) ^ ((d + 1) * M_s)) ≤
      condRankIncreaseProb m (∑ i, m i) pe := by
  rw [condRankIncreaseProb_def, measureReal_errorMatrixWeight_pos d M_s pe]
  have hden : 0 ≤ 1 - (1 - (pe : ℝ)) ^ ((d + 1) * M_s) := by
    rw [← measureReal_errorMatrixWeight_pos d M_s pe]
    exact measureReal_nonneg
  rw [errorMatrixLaw_def]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_) hden
  rintro ω ⟨hpos, hwt, hne⟩
  refine ⟨?_, hpos⟩
  have hrank := rank_augmentedWordMatrix_eq_add_one_of_weight_lt m
    (fun i r ↦ ω (i.castSucc, r)) hm (fun r ↦ ω (Fin.last d, r))
    (by simpa [errorMatrixWeight_def] using hwt) hne
  simpa [Pi.add_def, Finset.sum_apply] using hrank

/-! ### Binary entropy bound and repaired Appendix A minimum-distance bound -/

private lemma log_one_add_le_two_mul_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (1 + t) ≤ 2 * t / (1 + t) := by
  let f : ℝ → ℝ := fun u ↦ 2 * u / (1 + u) - Real.log (1 + u)
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f ((1 - u) / (1 + u) ^ 2) u := fun u hu ↦ by
    have hu0 : (0 : ℝ) ≤ u := (Set.mem_Icc.mp hu).1
    have hu1 : (1 + u : ℝ) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x))
        ((2 * 1 * (1 + u) - 2 * u * 1) / (1 + u) ^ 2) u :=
      ((hasDerivAt_id u).const_mul 2).div ((hasDerivAt_id u).const_add 1) hu1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
      (hasDerivAt_id u).const_add 1 |>.log hu1
    refine (h1.sub h2).congr_deriv ?_
    have halg : (2 * 1 * (1 + u) - 2 * u * 1) / (1 + u) ^ 2 - 1 / (1 + u) =
        (1 - u) / (1 + u) ^ 2 := by
      field_simp [hu1]
      ring
    exact halg
  have hmono : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u hu ↦ (hf_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
        rw [(hf_deriv u hu_mem).deriv]
        exact div_nonneg (sub_nonneg.mpr (Set.mem_Icc.mp hu_mem).2) (sq_nonneg _))
  have h0 : f 0 ≤ f t := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [f, mul_zero, add_zero, zero_div, Real.log_one, sub_zero] at h0
  linarith

private lemma aux_entropy_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 2 * Real.log 2 * u - (1 + u ^ 2) * Real.log (1 + u ^ 2) + 2 * u ^ 2 * Real.log u := by
  let g : ℝ → ℝ := fun x ↦
    2 * Real.log 2 * x - (1 + x ^ 2) * Real.log (1 + x ^ 2) + 2 * x ^ 2 * Real.log x
  let g' : ℝ → ℝ := fun x ↦ 2 * Real.log 2 - 2 * x * Real.log (1 + x ^ 2) + 4 * x * Real.log x
  have hg_deriv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx
    have hx0 : x ≠ 0 := by linarith
    have h1x2 : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log 2 * y) (2 * Real.log 2 * 1) x :=
      (hasDerivAt_id x).const_mul (2 * Real.log 2)
    have hd_poly : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) * Real.log (1 + y ^ 2))
        (2 * x * Real.log (1 + x ^ 2) + (1 + x ^ 2) * (2 * x / (1 + x ^ 2))) x :=
      hd_poly.mul (hd_poly.log h1x2)
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2 * Real.log y)
        (2 * (↑2 * x ^ (2 - 1)) * Real.log x + 2 * x ^ 2 * x⁻¹) x :=
      ((hasDerivAt_pow 2 x).const_mul 2).mul (Real.hasDerivAt_log hx0)
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_
    dsimp only [g']
    have halg : 2 * Real.log 2 * 1 -
        (2 * x * Real.log (1 + x ^ 2) + (1 + x ^ 2) * (2 * x / (1 + x ^ 2))) +
        (2 * (↑2 * x ^ (2 - 1)) * Real.log x + 2 * x ^ 2 * x⁻¹) =
        2 * Real.log 2 - 2 * x * Real.log (1 + x ^ 2) + 4 * x * Real.log x := by
      field_simp [hx0, h1x2]
      ring
    exact halg
  have hg'_deriv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt g' (4 / (1 + x ^ 2) - 2 * Real.log (1 + x⁻¹ ^ 2)) x := fun x hx ↦ by
    have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx
    have hx0 : x ≠ 0 := by linarith
    have h1x2 : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    have hpoly : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hprod : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.log (1 + y ^ 2))
        ((2 * 1) * Real.log (1 + x ^ 2) + 2 * x * (2 * x / (1 + x ^ 2))) x :=
      ((hasDerivAt_id x).const_mul 2).mul (hpoly.log h1x2)
    have hd_a := (hasDerivAt_const x (2 * Real.log 2)).sub hprod
    have hd_b : HasDerivAt (fun y : ℝ ↦ 4 * y * Real.log y)
        ((4 * 1) * Real.log x + 4 * x * x⁻¹) x :=
      ((hasDerivAt_id x).const_mul 4).mul (Real.hasDerivAt_log hx0)
    refine (hd_a.add hd_b).congr_deriv ?_
    have hlog_eq : Real.log (1 + x⁻¹ ^ 2) = Real.log (1 + x ^ 2) - 2 * Real.log x := by
      have hpos1 : 0 < (1 + x ^ 2 : ℝ) := by positivity
      have hpos2 : 0 < x ^ 2 := sq_pos_of_pos (by linarith)
      rw [show (1 + x⁻¹ ^ 2 : ℝ) = (1 + x ^ 2) / x ^ 2 by field_simp [hx0]; ring,
        Real.log_div hpos1.ne' hpos2.ne', Real.log_pow]
      ring
    rw [hlog_eq]
    have halg : 0 - ((2 * 1) * Real.log (1 + x ^ 2) + 2 * x * (2 * x / (1 + x ^ 2))) +
        ((4 * 1) * Real.log x + 4 * x * x⁻¹) =
        4 / (1 + x ^ 2) - 2 * (Real.log (1 + x ^ 2) - 2 * Real.log x) := by
      field_simp [hx0, h1x2]
      ring
    exact halg
  have hmono_g' : MonotoneOn g' (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx_mem : x ∈ Set.Ici (1 : ℝ) := interior_subset hx
    have hx_ge : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx_mem
    have hx0 : (0 : ℝ) < x := by linarith
    have ht_le : x⁻¹ ^ 2 ≤ 1 := by
      rw [inv_pow]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    rw [(hg'_deriv x hx_mem).deriv]
    have hineq := log_one_add_le_two_mul_div (t := x⁻¹ ^ 2) (by positivity) ht_le
    have heq : 2 * (x⁻¹ ^ 2) / (1 + x⁻¹ ^ 2) = 2 / (1 + x ^ 2) := by
      field_simp [hx0.ne']
      ring
    rw [heq] at hineq
    have h4 : (4 : ℝ) / (1 + x ^ 2) = 2 * (2 / (1 + x ^ 2)) := by ring
    linarith
  have hmono_g : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx_mem : x ∈ Set.Ici (1 : ℝ) := interior_subset hx
    have hx_ge : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx_mem
    rw [(hg_deriv x hx_mem).deriv]
    have hg'1 : g' 1 = 0 := by
      simp only [g', mul_one, one_pow, Real.log_one, mul_zero, add_zero]
      norm_num
    rw [← hg'1]
    exact hmono_g' (Set.mem_Ici.mpr le_rfl) hx_mem hx_ge
  have hg1 : g 1 = 0 := by
    simp only [g, mul_one, one_pow, Real.log_one, mul_zero, add_zero]
    norm_num
  rw [← hg1]
  exact hmono_g (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu

/-- Elementary upper bound on the binary entropy function `H₂(x) ≤ 2 √(x (1 - x))` for all
`x ∈ [0, 1]`. -/
theorem qaryEntropyBase_two_le_two_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.qaryEntropyBase 2 x ≤ 2 * Real.sqrt (x * (1 - x)) := by
  have hsymm : ∀ y : ℝ, Real.qaryEntropyBase 2 (1 - y) = Real.qaryEntropyBase 2 y := fun y ↦ by
    rw [← Real.qaryEntropyReal_natCast, ← Real.qaryEntropyReal_natCast,
      Real.qaryEntropyReal_def, Real.qaryEntropyReal_def]
    simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, zero_add]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]
  suffices hhalf : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
      Real.qaryEntropyBase 2 y ≤ 2 * Real.sqrt (y * (1 - y)) by
    rcases le_total x (1 / 2) with hx | hx
    · exact hhalf x ⟨hx0, hx⟩
    · have h1mx := hhalf (1 - x) ⟨by linarith, by linarith⟩
      rw [hsymm x, show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring] at h1mx
      exact h1mx
  intro y ⟨hy0, hy_half⟩
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp
  let u : ℝ := Real.sqrt ((1 - y) / y)
  have hu_sq : u ^ 2 = (1 - y) / y := Real.sq_sqrt (div_nonneg (by linarith) hy_pos.le)
  have hu_ge : 1 ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hy_pos]; linarith)
  have h1u2 : 1 + u ^ 2 = y⁻¹ := by
    rw [hu_sq]
    field_simp [hy_pos.ne']
    ring
  have hy_eq : y = (1 + u ^ 2)⁻¹ := by
    rw [h1u2, inv_inv]
  have h1my_eq : 1 - y = u ^ 2 / (1 + u ^ 2) := by
    rw [hy_eq]
    field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  have hsqrt_eq : Real.sqrt (y * (1 - y)) = u / (1 + u ^ 2) := by
    have hu_nn : 0 ≤ u := by linarith
    have h1u2_pos : 0 < 1 + u ^ 2 := by positivity
    have hprod : y * (1 - y) = (u / (1 + u ^ 2)) ^ 2 := by
      calc
        y * (1 - y) = (1 + u ^ 2)⁻¹ * (u ^ 2 / (1 + u ^ 2)) := by rw [h1my_eq, hy_eq]
        _ = (u / (1 + u ^ 2)) ^ 2 := by ring
    rw [hprod, Real.sqrt_sq (div_nonneg hu_nn h1u2_pos.le)]
  have hbin : Real.binEntropy y =
      ((1 + u ^ 2) * Real.log (1 + u ^ 2) - 2 * u ^ 2 * Real.log u) / (1 + u ^ 2) := by
    have h1u2_pos : 0 < 1 + u ^ 2 := by positivity
    have hu_pos : 0 < u := by linarith
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [show 1 - y = u ^ 2 / (1 + u ^ 2) from h1my_eq, hy_eq, Real.log_inv,
      Real.log_div (sq_pos_of_pos hu_pos).ne' h1u2_pos.ne', Real.log_pow]
    field_simp [h1u2_pos.ne']
    ring
  rw [← Real.qaryEntropyReal_natCast, Real.qaryEntropyReal_def]
  simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, zero_add]
  rw [hbin, hsqrt_eq, div_le_iff₀ (Real.log_pos one_lt_two)]
  have h1u2_pos : 0 < 1 + u ^ 2 := by positivity
  rw [show 2 * (u / (1 + u ^ 2)) * Real.log 2 = (2 * Real.log 2 * u) / (1 + u ^ 2) by ring,
    div_le_div_iff_of_pos_right h1u2_pos]
  have hpoly := aux_entropy_poly_nonneg hu_ge
  linarith

/-- **Repaired Appendix A minimum-distance bound**: if a binary linear code of length `M_s > 0`,
dimension `d ≤ M_s`, and minimum distance `d_m ≤ M_s` satisfies `H₂(d_m / M_s) ≥ 1 - d / M_s`,
then `d_m ≥ (M_s - d)² / (4 M_s)` (and more tightly `4 d_m (M_s - d_m) ≥ (M_s - d)²`). -/
theorem minDistance_ge_repaired {M_s d d_m : ℕ} (hMs : 0 < M_s) (hd : d ≤ M_s)
    (hdm_le : d_m ≤ M_s)
    (hH : 1 - (d : ℝ) / M_s ≤ Real.qaryEntropyBase 2 ((d_m : ℝ) / M_s)) :
    ((M_s - d : ℝ) ^ 2) / (4 * M_s) ≤ d_m ∧
      ((M_s - d : ℝ) ^ 2) ≤ 4 * (d_m : ℝ) * (M_s - d_m) := by
  have hMs_pos : (0 : ℝ) < M_s := Nat.cast_pos.mpr hMs
  have hx0 : 0 ≤ (d_m : ℝ) / M_s := div_nonneg (Nat.cast_nonneg d_m) hMs_pos.le
  have hx1 : (d_m : ℝ) / M_s ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hdm_le) hMs_pos.le
  have hsqrt := hH.trans (qaryEntropyBase_two_le_two_mul_sqrt hx0 hx1)
  have h1md : 0 ≤ 1 - (d : ℝ) / M_s :=
    sub_nonneg.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr hd) hMs_pos.le)
  have hsq : (1 - (d : ℝ) / M_s) ^ 2 ≤
      4 * ((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s) := by
    have hmul := mul_self_le_mul_self h1md hsqrt
    have hprod_nn : 0 ≤ ((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s) :=
      mul_nonneg hx0 (sub_nonneg.mpr hx1)
    calc
      (1 - (d : ℝ) / M_s) ^ 2 = (1 - (d : ℝ) / M_s) * (1 - (d : ℝ) / M_s) := sq _
      _ ≤ (2 * Real.sqrt (((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s))) *
            (2 * Real.sqrt (((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s))) := hmul
      _ = 4 * (Real.sqrt (((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s)) ^ 2) := by ring
      _ = 4 * (((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s)) := by rw [Real.sq_sqrt hprod_nn]
      _ = 4 * ((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s) := by ring
  have hquad : ((M_s - d : ℝ) ^ 2) ≤ 4 * (d_m : ℝ) * (M_s - d_m) := by
    have hMs2 : (0 : ℝ) < (M_s : ℝ) ^ 2 := sq_pos_of_pos hMs_pos
    have hmul := mul_le_mul_of_nonneg_right hsq hMs2.le
    have hlhs : (1 - (d : ℝ) / M_s) ^ 2 * (M_s : ℝ) ^ 2 = (M_s - d : ℝ) ^ 2 := by
      field_simp [hMs_pos.ne']
    have hrhs : 4 * ((d_m : ℝ) / M_s) * (1 - (d_m : ℝ) / M_s) * (M_s : ℝ) ^ 2 =
        4 * (d_m : ℝ) * (M_s - d_m) := by
      field_simp [hMs_pos.ne']
    linarith
  refine ⟨?_, hquad⟩
  rw [div_le_iff₀ (by positivity)]
  have hle_Ms : (M_s : ℝ) - d_m ≤ M_s := sub_le_self _ (Nat.cast_nonneg d_m)
  have hdm_nn : (0 : ℝ) ≤ 4 * (d_m : ℝ) := by positivity
  calc
    (M_s - d : ℝ) ^ 2 ≤ 4 * (d_m : ℝ) * (M_s - d_m) := hquad
    _ ≤ 4 * (d_m : ℝ) * M_s := mul_le_mul_of_nonneg_left hle_Ms hdm_nn
    _ = (d_m : ℝ) * (4 * M_s) := by ring

/-- Non-degenerate intended-domain witness for algebraic rank increase
(`rank_augmentedWordMatrix_eq_add_one_of_weight_lt`): for `M_s = 5` and `d = 2`, the linearly
independent message columns `m₀ = (1, 1, 1, 0, 0)` and `m₁ = (0, 0, 1, 1, 1)` span a `[5, 2, 3]`
binary linear code (`hammingMinDist = 3`), and adding the single parity-column error
`e_p = (1, 0, 0, 0, 0)` with `e = 0` gives total error weight `1 < 3`, satisfies
`e_p ≠ ∑ i, e i`, and increases the augmented matrix rank to `d + 1 = 3`. -/
theorem exists_rank_increase_witness :
    ∃ (M_s d : ℕ) (m e : Fin d → Fin M_s → ZMod 2) (ep : Fin M_s → ZMod 2),
      0 < d ∧ d < M_s ∧
      LinearIndependent (ZMod 2) m ∧
      0 < hammingNorm ep + ∑ i : Fin d, hammingNorm (e i) ∧
      hammingNorm ep + ∑ i : Fin d, hammingNorm (e i) <
        (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist ∧
      ep ≠ ∑ i : Fin d, e i ∧
      (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).rank = d + 1 := by
  let m : Fin 2 → Fin 5 → ZMod 2 := ![![1, 1, 1, 0, 0], ![0, 0, 1, 1, 1]]
  let e : Fin 2 → Fin 5 → ZMod 2 := 0
  let ep : Fin 5 → ZMod 2 := ![1, 0, 0, 0, 0]
  have hm : LinearIndependent (ZMod 2) m := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have h0 := congrFun hg 0
      simpa [m, Fin.sum_univ_two] using h0
    · have h4 := congrFun hg 4
      simpa [m, Fin.sum_univ_two] using h4
  have hwt_eq : hammingNorm ep + ∑ i : Fin 2, hammingNorm (e i) = 1 := by decide
  have hdm :
      3 ≤ (Submodule.span (ZMod 2) (Set.range m) : Set (Fin 5 → ZMod 2)).hammingMinDist := by
    have hne : (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup ≠ ⊥ := by
      intro hbot
      have hmem : m 0 ∈ (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup :=
        Submodule.subset_span (Set.mem_range_self 0)
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact absurd hmem (by decide)
    refine (Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hxne ↦ ?_
    change x ∈ Submodule.span (ZMod 2) (Set.range m) at hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hc0 := zmod2_eq_zero_or_one (c 0)
    have hc1 := zmod2_eq_zero_or_one (c 1)
    rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
    · exfalso
      apply hxne
      simp [Fin.sum_univ_two, h0, h1]
    · have hx' : ∑ i : Fin 2, c i • m i = m 1 := by simp [Fin.sum_univ_two, h0, h1]
      rw [hx']
      decide
    · have hx' : ∑ i : Fin 2, c i • m i = m 0 := by simp [Fin.sum_univ_two, h0, h1]
      rw [hx']
      decide
    · have hx' : ∑ i : Fin 2, c i • m i = m 0 + m 1 := by simp [Fin.sum_univ_two, h0, h1]
      rw [hx']
      decide
  have hwt_lt : hammingNorm ep + ∑ i : Fin 2, hammingNorm (e i) <
      (Submodule.span (ZMod 2) (Set.range m) : Set (Fin 5 → ZMod 2)).hammingMinDist := by
    omega
  have hne_err : ep ≠ ∑ i : Fin 2, e i := by decide
  refine ⟨5, 2, m, e, ep, by decide, by decide, hm, by omega, hwt_lt, hne_err, ?_⟩
  exact rank_augmentedWordMatrix_eq_add_one_of_weight_lt m e hm ep hwt_lt hne_err

/-- When a noiseless word matrix `W` has rows in `G.generatedBy` and row `i₀` lies in the span of
the remaining rows, flipping a single bit `(i₀, q)` in a parity-check column `q ∈ sᶜ` increases the
rank of `W` by exactly `1`. -/
theorem rank_singleParityColError_eq_add_one {M_s k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (s : Set (Fin n))
    (hs : TauCeti.IsInformationSet G.generatedBy s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (hW : ∀ i : Fin M_s, W.row i ∈ G.generatedBy)
    (i₀ : Fin M_s) (q : ↥sᶜ)
    (hrow_span : W.row i₀ ∈ Submodule.span (ZMod 2) (W.row '' {i : Fin M_s | i ≠ i₀})) :
    let W' : Matrix (Fin M_s) (Fin n) (ZMod 2) :=
      Matrix.of fun i col ↦ W i col + if i = i₀ ∧ col = q.1 then 1 else 0
    W'.rank = W.rank + 1 := by
  intro W'
  rw [← Matrix.rank_transpose W', ← Matrix.rank_transpose W, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  set SW := Submodule.span (ZMod 2) (Set.range W.row)
  set SW' := Submodule.span (ZMod 2) (Set.range W'.row)
  have hrow_ne : ∀ i : Fin M_s, i ≠ i₀ → W'.row i = W.row i := fun i hi ↦ by
    ext col
    simp [W', hi]
  have hspan_eq : SW' = SW ⊔ Submodule.span (ZMod 2) {W'.row i₀} := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      · rw [hrow_ne i hi]
        exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
    · refine sup_le (Submodule.span_le.mpr ?_)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span (Set.mem_range_self i₀))))
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        have hsub : W.row '' {j : Fin M_s | j ≠ i} ⊆ Set.range W'.row := by
          rintro _ ⟨j, hj, rfl⟩
          exact ⟨j, hrow_ne j hj⟩
        exact Submodule.span_mono hsub hrow_span
      · rw [← hrow_ne i hi]
        exact Submodule.subset_span (Set.mem_range_self i)
  have hnot_mem_gen : W'.row i₀ ∉ G.generatedBy := by
    intro hmem
    have : Fintype s := Fintype.ofFinite s
    have hrel' := codeword_parityCheck_eq G s hs hmem q
    have hrel := codeword_parityCheck_eq G s hs (hW i₀) q
    have hq_val : W'.row i₀ q.1 = W.row i₀ q.1 + 1 := by
      simp [W']
    have hj_val : ∀ j : s, W'.row i₀ j.1 = W.row i₀ j.1 := fun j ↦ by
      have hjq : j.1 ≠ q.1 := fun h ↦ q.2 (h ▸ j.2)
      simp [W', hjq]
    rw [hq_val] at hrel'
    have hsum : ∑ j : s, parityCheckCoeffs G s hs j q * W'.row i₀ j.1 =
        ∑ j : s, parityCheckCoeffs G s hs j q * W.row i₀ j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hj_val j]
    rw [hsum, ← hrel] at hrel'
    have h10 : (1 : ZMod 2) = 0 := by
      simpa using congrArg (fun z ↦ z - W.row i₀ q.1) hrel'
    exact absurd h10 (by decide)
  have hSW_le : SW ≤ G.generatedBy := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hW i)
  have hnot_mem : W'.row i₀ ∉ SW := fun h ↦ hnot_mem_gen (hSW_le h)
  have hne_zero : W'.row i₀ ≠ 0 := fun h ↦ hnot_mem (h ▸ Submodule.zero_mem SW)
  have hinf : SW ⊓ Submodule.span (ZMod 2) {W'.row i₀} = ⊥ := by
    refine eq_bot_iff.mpr fun v hv ↦ ?_
    rcases hv with ⟨hvW, hvS⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hvS
    obtain ⟨c, rfl⟩ := hvS
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hvW
      exact absurd hvW hnot_mem
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq SW (Submodule.span (ZMod 2) {W'.row i₀})
  rw [← hspan_eq, hinf, finrank_bot, add_zero, finrank_span_singleton hne_zero] at hdim
  exact hdim

private lemma hammingNorm_pi_single_one {M_s : ℕ} (r₀ : Fin M_s) :
    hammingNorm (Pi.single (M := fun _ : Fin M_s ↦ ZMod 2) r₀ 1) = 1 := by
  rw [hammingNorm]
  have hfilt :
      (Finset.univ.filter fun r : Fin M_s ↦
        (Pi.single (M := fun _ : Fin M_s ↦ ZMod 2) r₀ 1) r ≠ 0) = {r₀} := by
    ext r
    by_cases hr : r = r₀
    · subst hr; simp
    · simp [hr]
  rw [hfilt, Finset.card_singleton]

/-- Explicit closed-form Bernoulli lower bound on `condRankIncreaseProb` obtained by restricting
`condRankIncreaseProb_ge_nonneg_weight` to the `(d + 1) * M_s` single-bit error matrices: when
`m` is linearly independent with minimum distance at least `2` and `0 < p_e < 1`,
`((d + 1) * M_s) * p_e * (1 - p_e) ^ ((d + 1) * M_s - 1) / (1 - (1 - p_e) ^ ((d + 1) * M_s)) ≤
  p₁`. -/
theorem condRankIncreaseProb_ge_single_error {M_s d : ℕ}
    (m : Fin d → Fin M_s → ZMod 2) (hm : LinearIndependent (ZMod 2) m)
    (hdm : 2 ≤ (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist)
    (pe : Set.Icc (0 : ℝ) 1) (hpe0 : 0 < (pe : ℝ)) (hpe1 : (pe : ℝ) < 1) :
    (((d + 1) * M_s : ℕ) : ℝ) * (pe : ℝ) * (1 - (pe : ℝ)) ^ ((d + 1) * M_s - 1) /
        (1 - (1 - (pe : ℝ)) ^ ((d + 1) * M_s)) ≤
      condRankIncreaseProb m (∑ i, m i) pe := by
  refine le_trans ?_ (condRankIncreaseProb_ge_nonneg_weight m hm pe)
  have hMs_pos : 0 < M_s := by
    have hpos :
        0 < (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist := by
      omega
    rw [Set.hammingMinDist_pos_iff] at hpos
    obtain ⟨x, _, y, _, hxy⟩ := hpos
    by_contra hMs0
    have h0 : M_s = 0 := by omega
    subst h0
    exact hxy (Subsingleton.elim x y)
  have hN_pos : 0 < (d + 1) * M_s := Nat.mul_pos (Nat.succ_pos d) hMs_pos
  have hden_pos : 0 < 1 - (1 - (pe : ℝ)) ^ ((d + 1) * M_s) := by
    have hpow_lt : (1 - (pe : ℝ)) ^ ((d + 1) * M_s) < 1 :=
      pow_lt_one₀ (sub_pos.mpr hpe1).le (by linarith) hN_pos.ne'
    linarith
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  set μ := errorMatrixLaw d M_s pe
  let ν := ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) (0 : ZMod 2) pe
  have hμ_fin : IsFiniteMeasure μ := by
    change IsFiniteMeasure (errorMatrixLaw d M_s pe)
    rw [errorMatrixLaw_def]
    infer_instance
  let e1 : Fin (d + 1) × Fin M_s → (Fin (d + 1) × Fin M_s → ZMod 2) :=
    fun x ↦ Pi.single x (1 : ZMod 2)
  have he1_inj : Function.Injective e1 := by
    intro x y hxy
    by_contra hne
    have hx := congrFun hxy x
    simp [e1, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hx
  let S1 : Set (Fin (d + 1) × Fin M_s → ZMod 2) :=
    ⋃ x ∈ (Finset.univ : Finset (Fin (d + 1) × Fin M_s)), {e1 x}
  have hS1_sub : S1 ⊆
      {ω | 0 < errorMatrixWeight ω ∧
        errorMatrixWeight ω <
          (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist ∧
        (fun r ↦ ω (Fin.last d, r)) ≠ ∑ i : Fin d, fun r ↦ ω (i.castSucc, r)} := by
    intro ω hω
    simp only [S1, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
      Set.mem_singleton_iff] at hω
    obtain ⟨⟨j, r₀⟩, rfl⟩ := hω
    induction j using Fin.lastCases with
    | last =>
      have hlast :
          (fun r ↦ e1 (Fin.last d, r₀) (Fin.last d, r)) =
            Pi.single (M := fun _ : Fin M_s ↦ ZMod 2) r₀ 1 := by
        ext r
        by_cases hr : r = r₀ <;> simp [e1, hr]
      have hcast : ∀ i : Fin d, (fun r ↦ e1 (Fin.last d, r₀) (i.castSucc, r)) = 0 := fun i ↦ by
        ext r
        simp [e1, Fin.castSucc_ne_last]
      have hwt : errorMatrixWeight (e1 (Fin.last d, r₀)) = 1 := by
        rw [errorMatrixWeight_def, hlast, hammingNorm_pi_single_one]
        simp [hcast]
      refine ⟨by omega, by omega, ?_⟩
      intro heq
      have hr0 := congrFun heq r₀
      have hlast0 : e1 (Fin.last d, r₀) (Fin.last d, r₀) = 1 := by
        rw [congrFun hlast r₀, Pi.single_eq_same]
      rw [hlast0] at hr0
      simp [hcast] at hr0
    | cast i₀ =>
      have hlast : (fun r ↦ e1 (i₀.castSucc, r₀) (Fin.last d, r)) = 0 := by
        ext r
        simp [e1, (Fin.castSucc_ne_last i₀).symm]
      have hcast_eq :
          (fun r ↦ e1 (i₀.castSucc, r₀) (i₀.castSucc, r)) =
            Pi.single (M := fun _ : Fin M_s ↦ ZMod 2) r₀ 1 := by
        ext r
        by_cases hr : r = r₀ <;> simp [e1, hr]
      have hcast_ne :
          ∀ i : Fin d, i ≠ i₀ → (fun r ↦ e1 (i₀.castSucc, r₀) (i.castSucc, r)) = 0 := fun i hi ↦ by
        ext r
        simp [e1, Fin.castSucc_inj.ne.mpr hi]
      have hwt : errorMatrixWeight (e1 (i₀.castSucc, r₀)) = 1 := by
        rw [errorMatrixWeight_def, hlast, hammingNorm_zero, zero_add]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hcast_ne i hi, hammingNorm_zero])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        rw [hcast_eq, hammingNorm_pi_single_one]
      refine ⟨by omega, by omega, ?_⟩
      intro heq
      have hr0 := congrFun heq r₀
      have hlast0 : e1 (i₀.castSucc, r₀) (Fin.last d, r₀) = 0 := congrFun hlast r₀
      rw [hlast0] at hr0
      simp only [Finset.sum_apply] at hr0
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ by rw [congrFun (hcast_ne i hi) r₀]; rfl)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hr0
      rw [congrFun hcast_eq r₀, Pi.single_eq_same] at hr0
      exact absurd hr0 (by decide)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d + 1) × Fin M_s))
      (fun x ↦ ({e1 x} : Set (Fin (d + 1) × Fin M_s → ZMod 2))) := by
    intro x _ y _ hxy
    change Disjoint ({e1 x} : Set _) {e1 y}
    rw [Set.disjoint_singleton]
    exact he1_inj.ne hxy
  have h0 : ν.real {(0 : ZMod 2)} = 1 - (pe : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem pe
      (measurableSet_singleton (0 : ZMod 2)) (by decide) (Set.mem_singleton (0 : ZMod 2))
  have h1 : ν.real {(1 : ZMod 2)} = (pe : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem pe
      (measurableSet_singleton (1 : ZMod 2)) (Set.mem_singleton (1 : ZMod 2)) (by decide)
  have hsingle : ∀ x : Fin (d + 1) × Fin M_s,
      μ.real {e1 x} = (pe : ℝ) * (1 - (pe : ℝ)) ^ ((d + 1) * M_s - 1) := fun x ↦ by
    change (errorMatrixLaw d M_s pe).real {e1 x} = _
    rw [errorMatrixLaw_def, ← Set.univ_pi_singleton (e1 x), measureReal_def, Measure.pi_pi,
      ENNReal.toReal_prod]
    simp only [← measureReal_def]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    have hprod_rest :
        ∏ y ∈ Finset.univ.erase x, ν.real {e1 x y} = (1 - (pe : ℝ)) ^ ((d + 1) * M_s - 1) := by
      have hcongr :
          ∏ y ∈ Finset.univ.erase x, ν.real {e1 x y} =
            ∏ _y ∈ Finset.univ.erase x, (1 - (pe : ℝ)) :=
        Finset.prod_congr rfl fun y hy ↦ by
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          simp [e1, Pi.single_eq_of_ne hyx, h0]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hself : e1 x x = 1 :=
      Pi.single_eq_same (M := fun _ : Fin (d + 1) × Fin M_s ↦ ZMod 2) x 1
    rw [hprod_rest, hself, h1]
  have hS1_meas :
      μ.real S1 = (((d + 1) * M_s : ℕ) : ℝ) * (pe : ℝ) * (1 - (pe : ℝ)) ^ ((d + 1) * M_s - 1) := by
    rw [measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton _)]
    rw [Finset.sum_congr rfl fun x _ ↦ hsingle x, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hS1_meas]
  exact measureReal_mono hS1_sub

end

end Papers.arxiv_2603_02031

end
