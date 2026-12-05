module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, "Data
   Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
   Profiles", arXiv:2609.10989 (v1), https://arxiv.org/abs/2609.10989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_10989.RedundancyBounds

import Mathlib.FieldTheory.Finite.Basic

/-!
# Two-Step Constructions, Coded Distance Matrices, and Pair-Separation

This module formalizes Section 4 (`\label{sec:construction}`) of Anamika Singh and Abhay Kumar
Singh, *"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and
Protection Profiles"* (`arXiv:2609.10989v1`):

1. **Two-step encoding construction**: `twoStepEnc`, systematic two-step composition
   `twoStepSysEnc`, systematicity preservation `IsSystematicEncoding.twoStepEnc`, distance
   guarantees `twoStepSysEnc_isFCSPCDP`, and the systematic generator matrix corollary
   `twoStepSysEnc_vecMul_isFCSPCDP`.
2. **Coded pair-distance requirement matrices (CPDRM)**: `cpdrm1` ($\boldsymbol{D}_{C,f}^{(1)}$)
   and `cpdrm2` ($\boldsymbol{D}_{C,f}^{(2)}$) with entry and diagonal APIs.
3. **Coded function pair-distance and matrices**: `codedFuncPairDist` ($d_p^C(f_i, f_j)$),
   `codedFuncMatrix1` ($\boldsymbol{E}_{C,f}^{(1)}$), `codedFuncMatrix2`
   ($\boldsymbol{E}_{C,f}^{(2)}$), attainment, entry/diagonal lemmas, and matrix reduction
   lemmas (`minLengthPairMatrix_cpdrm1_le_codedFuncMatrix1`,
   `minLengthPairMatrix_cpdrm2_le_codedFuncMatrix2`, and range-monotonicity reductions).
4. **Two-step redundancy bound and counterexample**: the repaired bound `twoStep_redundancy_bound`
   (together with its linear generator matrix form `twoStep_redundancy_bound_linear`) and the
   compiling binary counterexample `counterexample_cor_two_step_redundancy` showing that
   systematicity of the first-step code is essential.
5. **Pair-separation constant**: `pairSepConstant` ($\delta_p(f)$), `IsPairSeparated`,
   `IsPairSeparated.le_bSymbolDist`, the binary Hamming weight example
   `hammingNorm_pairSeparated` ($\delta_p(w_H) \ge 3$ for $k \ge 3$), redundancy collapse
   `optRedundancyPair_eq_plain_of_pairSep`, and matrix collapse `jpdm1_eq_pdrm1_of_pairSep`,
   `jpdm2_eq_pdrm2_of_pairSep`.
6. **Coded DRM and two-step Hamming bounds**: `minLengthPairMatrix_jpdm1_le_cpdrm2_add`,
   `minLengthPairMatrix_cpdrm2_le`, `minLengthPairConst_succ_le_minLengthHammingConst`,
   `minLengthPairMatrix_cpdrm2_le_hamming`, the repaired Hamming-assisted two-step bound
   `twoStep_hamming_redundancy_bound`, and the compiling binary counterexample
   `counterexample_cor_two_step_hamming`.

## Main declarations

* `Papers.«arxiv-2609.10989».twoStepEnc`, `Papers.«arxiv-2609.10989».twoStepSysEnc`,
  `Papers.«arxiv-2609.10989».IsSystematicEncoding.twoStepEnc`,
  `Papers.«arxiv-2609.10989».twoStepSysEnc_isFCSPCDP`,
  `Papers.«arxiv-2609.10989».twoStepSysEnc_vecMul_isFCSPCDP`.
* `Papers.«arxiv-2609.10989».cpdrm1`, `Papers.«arxiv-2609.10989».cpdrm2`,
  `Papers.«arxiv-2609.10989».cpdrm1_apply`, `Papers.«arxiv-2609.10989».cpdrm2_apply`,
  `Papers.«arxiv-2609.10989».cpdrm1_diag`, `Papers.«arxiv-2609.10989».cpdrm2_diag`.
* `Papers.«arxiv-2609.10989».codedFuncPairDist`, `Papers.«arxiv-2609.10989».codedFuncMatrix1`,
  `Papers.«arxiv-2609.10989».codedFuncMatrix2`,
  `Papers.«arxiv-2609.10989».minLengthPairMatrix_cpdrm1_le_codedFuncMatrix1`,
  `Papers.«arxiv-2609.10989».minLengthPairMatrix_cpdrm2_le_codedFuncMatrix2`.
* `Papers.«arxiv-2609.10989».twoStep_redundancy_bound`,
  `Papers.«arxiv-2609.10989».twoStep_redundancy_bound_linear`,
  `Papers.«arxiv-2609.10989».counterexample_cor_two_step_redundancy`.
* `Papers.«arxiv-2609.10989».pairSepConstant`, `Papers.«arxiv-2609.10989».IsPairSeparated`,
  `Papers.«arxiv-2609.10989».IsPairSeparated.le_bSymbolDist`,
  `Papers.«arxiv-2609.10989».hammingNorm_pairSeparated`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_eq_plain_of_pairSep`,
  `Papers.«arxiv-2609.10989».jpdm1_eq_pdrm1_of_pairSep`,
  `Papers.«arxiv-2609.10989».jpdm2_eq_pdrm2_of_pairSep`.
* `Papers.«arxiv-2609.10989».minLengthPairMatrix_jpdm1_le_cpdrm2_add`,
  `Papers.«arxiv-2609.10989».minLengthPairMatrix_cpdrm2_le`,
  `Papers.«arxiv-2609.10989».minLengthPairConst_succ_le_minLengthHammingConst`,
  `Papers.«arxiv-2609.10989».minLengthPairMatrix_cpdrm2_le_hamming`,
  `Papers.«arxiv-2609.10989».twoStep_hamming_redundancy_bound`,
  `Papers.«arxiv-2609.10989».counterexample_cor_two_step_hamming`.

## Source correspondence

* `\label{construction-2-step}`, `\label{fig:two-step}`: `twoStepEnc`, `twoStepSysEnc`,
  `IsSystematicEncoding.twoStepEnc`, `twoStepSysEnc_isFCSPCDP`,
  `twoStepSysEnc_vecMul_isFCSPCDP`.
* `\label{def:CPDRM}`: `cpdrm1`, `cpdrm2`, `cpdrm1_apply`, `cpdrm2_apply`, `cpdrm1_diag`,
  `cpdrm2_diag`.
* `\label{def:coded-func-pair-dist}`, `\label{def:coded-func-matrices}`: `codedFuncPairDist`,
  `codedFuncMatrix1`, `codedFuncMatrix2`, `minLengthPairMatrix_cpdrm1_le_codedFuncMatrix1`,
  `minLengthPairMatrix_cpdrm2_le_codedFuncMatrix2`.
* `\label{cor:two-step-redundancy}`: `twoStep_redundancy_bound`,
  `twoStep_redundancy_bound_linear`, `counterexample_cor_two_step_redundancy`.
* `\label{def:pair-sep-constant}`: `pairSepConstant`, `IsPairSeparated`,
  `IsPairSeparated.le_bSymbolDist`, `hammingNorm_pairSeparated`.
* `\label{prop:dd-sep-equality}`: `optRedundancyPair_eq_plain_of_pairSep`.
* `\label{prop:pair-jdrm-equals-pdrm}`: `jpdm1_eq_pdrm1_of_pairSep`, `jpdm2_eq_pdrm2_of_pairSep`.
* `\label{thm:pair-matrix-two-step}`: `minLengthPairMatrix_jpdm1_le_cpdrm2_add`.
* `\label{thm:coded-drm-bound}`: `minLengthPairMatrix_cpdrm2_le`.
* `\label{cor:coded-drm-hamming}`: `minLengthPairConst_succ_le_minLengthHammingConst`,
  `minLengthPairMatrix_cpdrm2_le_hamming`.
* `\label{cor:two-step-hamming}`: `twoStep_hamming_redundancy_bound`,
  `counterexample_cor_two_step_hamming`.

## Formalization Notes

* `cor:two-step-redundancy` (`arXiv:2609.10989v1`): The proposition omits the hypothesis that
  the Step 1 linear `[n, k, d_d]_q` code `C` is systematic (stated in the caption of
  `fig:two-step` and `thm:pair-matrix-two-step`), which is required so that `C_f(x) = (c_x, p_x)`
  is a systematic encoding of `x` under `def:FCSPC-DP`. At `q = 2`, `k = 4`, `n = 6`, `d_d = 2`,
  `d_f = 6`, `f(x) = x_0`, and the non-systematic linear code `c(x) = (x_0, x_1, x_0, x_2, x_0,
  x_3)` (`minPairDist (Set.range c) = 2`), `(n - k) + N_p(D_{C,f}^{(2)}(6; u)) ≤ 3` whereas
  `r_p^f(4, 2, 6) ≥ 4` (`counterexample_cor_two_step_redundancy`). Assuming systematicity of
  `c` restores the inequality (`twoStep_redundancy_bound`).
* `cor:two-step-hamming` (`arXiv:2609.10989v1`): The corollary inherits the omitted systematicity
  and domain-covering hypotheses from `cor:two-step-redundancy` and writes the Hamming distance
  parameter as `2(t_f - t_d) - 1` instead of `d_f - d_d = (2t_f + 1) - (2t_d + 1) =
  2(t_f - t_d)`. At `q = 2`, `k = 5`, `n = 6`, `t_d = 1` (`d_d = 3`), `t_f = 2` (`d_f = 5`),
  `M = 3 > 2`, `f = id`, and the systematic `[6, 5, 3]_p` single-parity-check code
  `c(x) = (x_0, ..., x_4, x_0 + ... + x_4)`, `(6 - 5) + N_H(3, 1) = 3` whereas
  `r_p^{id}(5, 3, 5) ≥ 4` (`counterexample_cor_two_step_hamming`). Assuming systematic `c` (with
  surjective `u` and `M > q`, or `M = q^k` for `k ≥ 2`) and replacing `2(t_f - t_d) - 1` by
  `2(t_f - t_d)` restores the bound (`twoStep_hamming_redundancy_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2609_10989

open TauCeti Finset Matrix

/-! ### 1. Two-Step Encoding Construction -/

section TwoStepConstruction

private lemma bSymbolDist_comp_finCongr {m n : ℕ} (h : m = n) {α : Type*} [DecidableEq α]
    (u v : Fin m → α) :
    bSymbolDist 2 (fun i : Fin n ↦ u (finCongr h.symm i))
      (fun i : Fin n ↦ v (finCongr h.symm i)) = bSymbolDist 2 u v := by
  rw [bSymbolDist_def, bSymbolDist_def]
  have hr : ∀ w : Fin m → α,
      bSymbolRead 2 n (fun i : Fin n ↦ w (finCongr h.symm i)) =
        fun i ↦ bSymbolRead 2 m w ((finCongr h).symm i) := by
    intro w
    ext i j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have : NeZero m := ⟨by omega⟩
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val]
      congr 1
      ext
      simp [h]
  rw [hr u, hr v]
  exact Equiv.hammingDist_comp (finCongr h).symm (bSymbolRead 2 m u) (bSymbolRead 2 m v)

/-- Two-step encoding `C_f(x) = C'_f(c_x)` (`construction-2-step`). -/
def twoStepEnc {k n r' : ℕ} {F : Type*}
    (c : (Fin k → F) → (Fin n → F))
    (enc₂ : (Fin n → F) → (Fin (n + r') → F)) :
    (Fin k → F) → (Fin (n + r') → F) :=
  fun x ↦ enc₂ (c x)

/-- Definitional expansion of `twoStepEnc`. -/
theorem twoStepEnc_def {k n r' : ℕ} {F : Type*}
    (c : (Fin k → F) → (Fin n → F))
    (enc₂ : (Fin n → F) → (Fin (n + r') → F)) :
    twoStepEnc c enc₂ = fun x ↦ enc₂ (c x) := rfl

/-- Coordinate evaluation of `twoStepEnc`. -/
@[simp, grind =]
theorem twoStepEnc_apply {k n r' : ℕ} {F : Type*}
    (c : (Fin k → F) → (Fin n → F))
    (enc₂ : (Fin n → F) → (Fin (n + r') → F)) (x : Fin k → F) :
    twoStepEnc c enc₂ x = enc₂ (c x) := rfl

/-- Data-protection distance preservation in the two-step encoding (`construction-2-step`): if
Step 1 separates distinct messages by `d_d` and Step 2 acts systematically on `Set.range c`, then
`twoStepEnc c enc₂` separates distinct messages by `d_d`. -/
theorem twoStepEnc_data_dist {k n r' d_d : ℕ} {F : Type*} [DecidableEq F]
    {c : (Fin k → F) → (Fin n → F)}
    {enc₂ : (Fin n → F) → (Fin (n + r') → F)}
    (henc₂ : ∀ y ∈ Set.range c, ∀ j : Fin n, enc₂ y (Fin.castAdd r' j) = y j)
    (hd : ∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (c x₁) (c x₂))
    {x₁ x₂ : Fin k → F} (hne : x₁ ≠ x₂) :
    d_d ≤ bSymbolDist 2 (twoStepEnc c enc₂ x₁) (twoStepEnc c enc₂ x₂) := by
  rcases Nat.eq_zero_or_pos d_d with rfl | hd_pos
  · exact Nat.zero_le _
  · have hdc : d_d ≤ bSymbolDist 2 (c x₁) (c x₂) := hd x₁ x₂ hne
    have hn : 1 ≤ n := by
      have hle := bSymbolDist_le 2 (c x₁) (c x₂)
      omega
    let p₂ : (Fin n → F) → (Fin r' → F) := fun y j ↦ enc₂ y (Fin.natAdd n j)
    have happ : ∀ x : Fin k → F, enc₂ (c x) = Fin.append (c x) (p₂ (c x)) := by
      intro x
      ext idx
      by_cases hlt : idx.1 < n
      · have hidx : idx = Fin.castAdd r' ⟨idx.1, hlt⟩ := Fin.ext rfl
        rw [hidx, Fin.append_left]
        exact henc₂ (c x) ⟨x, rfl⟩ ⟨idx.1, hlt⟩
      · have hr : idx.1 - n < r' := by have := idx.2; omega
        have hidx : idx = Fin.natAdd n ⟨idx.1 - n, hr⟩ := Fin.ext (by simp; omega)
        rw [hidx, Fin.append_right]
    rw [twoStepEnc_apply, twoStepEnc_apply, happ x₁, happ x₂]
    exact hdc.trans (bSymbolDist_le_bSymbolDist_append hn (c x₁) (c x₂) (p₂ (c x₁)) (p₂ (c x₂)))

/-- Cross-class function-protection separation in the two-step encoding
(`construction-2-step`). -/
theorem twoStepEnc_func_dist {k n r' d_f : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β}
    {c : (Fin k → F) → (Fin n → F)}
    {enc₂ : (Fin n → F) → (Fin (n + r') → F)}
    (hf : ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc₂ (c x₁)) (enc₂ (c x₂)))
    {x₁ x₂ : Fin k → F} (hne : f x₁ ≠ f x₂) :
    d_f ≤ bSymbolDist 2 (twoStepEnc c enc₂ x₁) (twoStepEnc c enc₂ x₂) :=
  hf x₁ x₂ hne

/-- Systematic two-step encoding of total redundancy `r₁ + r₂`, reindexing `twoStepEnc c enc₂`
along `(k + r₁) + r₂ = k + (r₁ + r₂)` (`construction-2-step`, `fig:two-step`). -/
def twoStepSysEnc {k r₁ r₂ : ℕ} {F : Type*}
    (c : (Fin k → F) → (Fin (k + r₁) → F))
    (enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F)) :
    (Fin k → F) → (Fin (k + (r₁ + r₂)) → F) :=
  fun x i ↦ enc₂ (c x) (finCongr (Nat.add_assoc k r₁ r₂).symm i)

/-- Definitional expansion of `twoStepSysEnc`. -/
theorem twoStepSysEnc_def {k r₁ r₂ : ℕ} {F : Type*}
    (c : (Fin k → F) → (Fin (k + r₁) → F))
    (enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F)) :
    twoStepSysEnc c enc₂ =
      fun x i ↦ enc₂ (c x) (finCongr (Nat.add_assoc k r₁ r₂).symm i) := rfl

/-- Coordinate evaluation of `twoStepSysEnc`. -/
@[simp, grind =]
theorem twoStepSysEnc_apply {k r₁ r₂ : ℕ} {F : Type*}
    (c : (Fin k → F) → (Fin (k + r₁) → F))
    (enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F))
    (x : Fin k → F) (i : Fin (k + (r₁ + r₂))) :
    twoStepSysEnc c enc₂ x i = enc₂ (c x) (finCongr (Nat.add_assoc k r₁ r₂).symm i) := rfl

/-- Pairwise symbol-pair distances under `twoStepSysEnc` coincide with those under `twoStepEnc`. -/
@[simp]
theorem bSymbolDist_twoStepSysEnc {k r₁ r₂ : ℕ} {F : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin (k + r₁) → F))
    (enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F))
    (x₁ x₂ : Fin k → F) :
    bSymbolDist 2 (twoStepSysEnc c enc₂ x₁) (twoStepSysEnc c enc₂ x₂) =
      bSymbolDist 2 (twoStepEnc c enc₂ x₁) (twoStepEnc c enc₂ x₂) :=
  bSymbolDist_comp_finCongr (Nat.add_assoc k r₁ r₂) (twoStepEnc c enc₂ x₁) (twoStepEnc c enc₂ x₂)

/-- `twoStepSysEnc c enc₂` is systematic whenever `c` is systematic and `enc₂` acts
systematically on `Set.range c`. -/
theorem isSystematicEncoding_twoStepSysEnc_of_range {k r₁ r₂ : ℕ} {F : Type*}
    {c : (Fin k → F) → (Fin (k + r₁) → F)}
    {enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F)}
    (hc : IsSystematicEncoding c)
    (henc₂ : ∀ y ∈ Set.range c, ∀ j : Fin (k + r₁), enc₂ y (Fin.castAdd r₂ j) = y j) :
    IsSystematicEncoding (twoStepSysEnc c enc₂) := by
  intro x i
  rw [twoStepSysEnc_apply]
  have hidx : finCongr (Nat.add_assoc k r₁ r₂).symm (Fin.castAdd (r₁ + r₂) i) =
      Fin.castAdd r₂ (Fin.castAdd r₁ i) := Fin.ext rfl
  rw [hidx, henc₂ (c x) ⟨x, rfl⟩ (Fin.castAdd r₁ i), hc x i]

/-- Composition of systematic encodings via `twoStepSysEnc` is systematic (`fig:two-step`). -/
theorem IsSystematicEncoding.twoStepEnc {k r₁ r₂ : ℕ} {F : Type*}
    {c : (Fin k → F) → (Fin (k + r₁) → F)}
    {enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F)}
    (hc : IsSystematicEncoding c) (henc₂ : IsSystematicEncoding enc₂) :
    IsSystematicEncoding (twoStepSysEnc c enc₂) :=
  isSystematicEncoding_twoStepSysEnc_of_range hc fun y _ j ↦ henc₂ y j

/-- Two-step construction (`construction-2-step`, `fig:two-step`): combining a systematic Step 1
encoding `c` of minimum symbol-pair distance at least `d_d` with a Step 2 encoding `enc₂` that
acts systematically on `Set.range c` and separates cross-class pairs by `d_f` yields an
`(f : d_d, d_f)_p`-FCSPC-DP of total redundancy `r₁ + r₂`. -/
theorem twoStepSysEnc_isFCSPCDP {k r₁ r₂ d_d d_f : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β}
    {c : (Fin k → F) → (Fin (k + r₁) → F)}
    {enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F)}
    (hc : IsSystematicEncoding c)
    (henc₂ : ∀ y ∈ Set.range c, ∀ j : Fin (k + r₁), enc₂ y (Fin.castAdd r₂ j) = y j)
    (hd : ∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (c x₁) (c x₂))
    (hf : ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc₂ (c x₁)) (enc₂ (c x₂))) :
    IsFCSPCDP f d_d d_f (twoStepSysEnc c enc₂) := by
  refine ⟨isSystematicEncoding_twoStepSysEnc_of_range hc henc₂, fun x₁ x₂ hne ↦ ?_,
    fun x₁ x₂ hne ↦ ?_⟩
  · rw [bSymbolDist_twoStepSysEnc]
    exact twoStepEnc_data_dist henc₂ hd hne
  · rw [bSymbolDist_twoStepSysEnc]
    exact twoStepEnc_func_dist hf hne

section MatrixEncoding

/-- Encoding `x ↦ x ᵥ* G` by a matrix `G : Matrix (Fin k) (Fin (k + r₁)) F` whose left `k × k`
block is the identity is a systematic encoding. -/
theorem isSystematicEncoding_vecMul {k r₁ : ℕ} {F : Type*} [Semiring F]
    {G : Matrix (Fin k) (Fin (k + r₁)) F}
    (hG : G.submatrix id (Fin.castAdd r₁) = 1) :
    IsSystematicEncoding (fun x : Fin k → F ↦ x ᵥ* G) := by
  intro x j
  change ∑ i : Fin k, x i * G i (Fin.castAdd r₁ j) = x j
  have hentry : ∀ i : Fin k, G i (Fin.castAdd r₁ j) = if i = j then 1 else 0 := fun i ↦ by
    have h := congrFun (congrFun hG i) j
    simpa [Matrix.submatrix_apply, Matrix.one_apply] using h
  simp [hentry]

/-- Linear generator matrix form of the two-step construction (`construction-2-step`): if `G` is a
`k × (k + r₁)` systematic generator matrix (`G.submatrix id (Fin.castAdd r₁) = 1`) whose
generated linear code `G.generatedBy` has minimum symbol-pair distance at least `d_d`, and `enc₂`
acts systematically on `G.generatedBy` with cross-class separation `d_f`, then
`twoStepSysEnc (fun x ↦ x ᵥ* G) enc₂` is an `(f : d_d, d_f)_p`-FCSPC-DP of total redundancy
`r₁ + r₂`. -/
theorem twoStepSysEnc_vecMul_isFCSPCDP {k r₁ r₂ d_d d_f : ℕ} {F β : Type*}
    [Field F] [DecidableEq F] {f : (Fin k → F) → β}
    {G : Matrix (Fin k) (Fin (k + r₁)) F}
    (hG : G.submatrix id (Fin.castAdd r₁) = 1)
    (hd : d_d ≤ minPairDist (G.generatedBy : Set (Fin (k + r₁) → F)))
    {enc₂ : (Fin (k + r₁) → F) → (Fin ((k + r₁) + r₂) → F)}
    (henc₂ : ∀ y ∈ G.generatedBy, ∀ j : Fin (k + r₁), enc₂ y (Fin.castAdd r₂ j) = y j)
    (hf : ∀ x₁ x₂, f x₁ ≠ f x₂ →
      d_f ≤ bSymbolDist 2 (enc₂ (x₁ ᵥ* G)) (enc₂ (x₂ ᵥ* G))) :
    IsFCSPCDP f d_d d_f (twoStepSysEnc (fun x ↦ x ᵥ* G) enc₂) := by
  have hc : IsSystematicEncoding (fun x : Fin k → F ↦ x ᵥ* G) :=
    isSystematicEncoding_vecMul hG
  refine twoStepSysEnc_isFCSPCDP hc ?_ (fun x₁ x₂ hne ↦ ?_) hf
  · rintro y ⟨x, rfl⟩ j
    exact henc₂ (x ᵥ* G) (Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩) j
  · have hmem₁ : x₁ ᵥ* G ∈ (G.generatedBy : Set (Fin (k + r₁) → F)) :=
      Matrix.mem_generatedBy_iff.mpr ⟨x₁, rfl⟩
    have hmem₂ : x₂ ᵥ* G ∈ (G.generatedBy : Set (Fin (k + r₁) → F)) :=
      Matrix.mem_generatedBy_iff.mpr ⟨x₂, rfl⟩
    have hne' : x₁ ᵥ* G ≠ x₂ ᵥ* G := hc.injective.ne hne
    rw [minPairDist_eq_bSymbolMinDist (G.generatedBy : Set (Fin (k + r₁) → F))] at hd
    exact hd.trans (bSymbolMinDist_le hmem₁ hmem₂ hne')

end MatrixEncoding

end TwoStepConstruction

/-! ### 2. Coded Pair-Distance Requirement Matrices (CPDRM) -/

section CodedPairDistanceMatrices

/-- The first coded pair-distance requirement matrix `D_{C,f}^{(1)}(d_f; u_0, ..., u_{M-1})` of
Definition (`def:CPDRM`). -/
def cpdrm1 {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) : Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦
    if f (u i) ≠ f (u j) then d_f - 1 - bSymbolDist 2 (c (u i)) (c (u j)) else 0

/-- The second coded pair-distance requirement matrix `D_{C,f}^{(2)}(d_f; u_0, ..., u_{M-1})` of
Definition (`def:CPDRM`). -/
def cpdrm2 {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) : Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦
    if f (u i) ≠ f (u j) then d_f + 1 - bSymbolDist 2 (c (u i)) (c (u j)) else 0

/-- Definitional expansion of `cpdrm1`. -/
theorem cpdrm1_def {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) :
    cpdrm1 c f d_f u = Matrix.of fun i j ↦
      if f (u i) ≠ f (u j) then d_f - 1 - bSymbolDist 2 (c (u i)) (c (u j)) else 0 := rfl

/-- Definitional expansion of `cpdrm2`. -/
theorem cpdrm2_def {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) :
    cpdrm2 c f d_f u = Matrix.of fun i j ↦
      if f (u i) ≠ f (u j) then d_f + 1 - bSymbolDist 2 (c (u i)) (c (u j)) else 0 := rfl

/-- Entry evaluation of `cpdrm1`. -/
@[simp, grind =]
theorem cpdrm1_apply {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) (i j : Fin M) :
    cpdrm1 c f d_f u i j =
      if f (u i) ≠ f (u j) then d_f - 1 - bSymbolDist 2 (c (u i)) (c (u j)) else 0 := rfl

/-- Entry evaluation of `cpdrm2`. -/
@[simp, grind =]
theorem cpdrm2_apply {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) (i j : Fin M) :
    cpdrm2 c f d_f u i j =
      if f (u i) ≠ f (u j) then d_f + 1 - bSymbolDist 2 (c (u i)) (c (u j)) else 0 := rfl

/-- Diagonal entries of `cpdrm1` vanish identically. -/
theorem cpdrm1_diag {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) (i : Fin M) :
    cpdrm1 c f d_f u i i = 0 := by simp

/-- Diagonal entries of `cpdrm2` vanish identically. -/
theorem cpdrm2_diag {k n M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) (i : Fin M) :
    cpdrm2 c f d_f u i i = 0 := by simp

/-- For the trivial identity first-step map `id` and odd distance `2 * t + 1`, `cpdrm1` reduces
to `pdrm1`. -/
@[simp]
theorem cpdrm1_id_odd {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (t : ℕ) (u : Fin M → (Fin k → F)) :
    cpdrm1 id f (2 * t + 1) u = pdrm1 f t u := by
  ext i j; simp

/-- For the trivial identity first-step map `id` and odd distance `2 * t + 1`, `cpdrm2` reduces
to `pdrm2`. -/
@[simp]
theorem cpdrm2_id_odd {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (t : ℕ) (u : Fin M → (Fin k → F)) :
    cpdrm2 id f (2 * t + 1) u = pdrm2 f t u := by
  ext i j; simp

end CodedPairDistanceMatrices

/-! ### 3. Coded Function Pair-Distance and Matrices -/

section CodedFunctionMatrices

/-- The coded function pair-distance `d_p^C(y₁, y₂)` between two function values `y₁, y₂` with
respect to `c : (Fin k → F) → (Fin n → F)` (`def:coded-func-pair-dist`). -/
noncomputable def codedFuncPairDist {k n : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (y₁ y₂ : β) : ℕ :=
  sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, f x₁ = y₁ ∧ f x₂ = y₂ ∧
    bSymbolDist 2 (c x₁) (c x₂) = d}

/-- Definitional expansion of `codedFuncPairDist`. -/
theorem codedFuncPairDist_def {k n : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (y₁ y₂ : β) :
    codedFuncPairDist c f y₁ y₂ =
      sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, f x₁ = y₁ ∧ f x₂ = y₂ ∧
        bSymbolDist 2 (c x₁) (c x₂) = d} := rfl

/-- Upper bound on `codedFuncPairDist` from any pair of preimages. -/
theorem codedFuncPairDist_le {k n : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β)
    {x₁ x₂ : Fin k → F} {y₁ y₂ : β} (h₁ : f x₁ = y₁) (h₂ : f x₂ = y₂) :
    codedFuncPairDist c f y₁ y₂ ≤ bSymbolDist 2 (c x₁) (c x₂) :=
  Nat.sInf_le ⟨x₁, x₂, h₁, h₂, rfl⟩

/-- Attainment of `codedFuncPairDist` for any two values in `Set.range f`. -/
theorem exists_eq_codedFuncPairDist {k n : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β)
    {y₁ y₂ : β} (hy₁ : y₁ ∈ Set.range f) (hy₂ : y₂ ∈ Set.range f) :
    ∃ x₁ x₂ : Fin k → F, f x₁ = y₁ ∧ f x₂ = y₂ ∧
      bSymbolDist 2 (c x₁) (c x₂) = codedFuncPairDist c f y₁ y₂ := by
  obtain ⟨x₁, rfl⟩ := hy₁
  obtain ⟨x₂, rfl⟩ := hy₂
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ u v : Fin k → F, f u = f x₁ ∧ f v = f x₂ ∧
      bSymbolDist 2 (c u) (c v) = d})
    ⟨_, x₁, x₂, rfl, rfl, rfl⟩

/-- `codedFuncPairDist c f y y = 0` for any `y ∈ Set.range f`. -/
@[simp]
theorem codedFuncPairDist_self {k n : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β)
    {y : β} (hy : y ∈ Set.range f) :
    codedFuncPairDist c f y y = 0 := by
  obtain ⟨x, rfl⟩ := hy
  exact Nat.eq_zero_of_le_zero
    (by simpa using codedFuncPairDist_le c f (x₁ := x) (x₂ := x) rfl rfl)

/-- Symmetry of `codedFuncPairDist`. -/
theorem codedFuncPairDist_comm {k n : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (y₁ y₂ : β) :
    codedFuncPairDist c f y₁ y₂ = codedFuncPairDist c f y₂ y₁ := by
  rw [codedFuncPairDist_def, codedFuncPairDist_def]
  congr 1; ext d
  constructor <;> rintro ⟨x₁, x₂, h₁, h₂, rfl⟩ <;> exact ⟨x₂, x₁, h₂, h₁, bSymbolDist_comm 2 _ _⟩

/-- The first coded function pair-distance matrix `E_{C,f}^{(1)}(d_f)` indexed by an enumeration
`v : Fin E → β` of `Im(f)` (`def:coded-func-matrices`). -/
noncomputable def codedFuncMatrix1 {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) : Matrix (Fin E) (Fin E) ℕ :=
  Matrix.of fun i j ↦
    if i ≠ j then d_f - 1 - codedFuncPairDist c f (v i) (v j) else 0

/-- The second coded function pair-distance matrix `E_{C,f}^{(2)}(d_f)` indexed by an enumeration
`v : Fin E → β` of `Im(f)` (`def:coded-func-matrices`). -/
noncomputable def codedFuncMatrix2 {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) : Matrix (Fin E) (Fin E) ℕ :=
  Matrix.of fun i j ↦
    if i ≠ j then d_f + 1 - codedFuncPairDist c f (v i) (v j) else 0

/-- Definitional expansion of `codedFuncMatrix1`. -/
theorem codedFuncMatrix1_def {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) :
    codedFuncMatrix1 c f d_f v = Matrix.of fun i j ↦
      if i ≠ j then d_f - 1 - codedFuncPairDist c f (v i) (v j) else 0 := rfl

/-- Definitional expansion of `codedFuncMatrix2`. -/
theorem codedFuncMatrix2_def {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) :
    codedFuncMatrix2 c f d_f v = Matrix.of fun i j ↦
      if i ≠ j then d_f + 1 - codedFuncPairDist c f (v i) (v j) else 0 := rfl

/-- Entry evaluation of `codedFuncMatrix1`. -/
@[simp, grind =]
theorem codedFuncMatrix1_apply {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) (i j : Fin E) :
    codedFuncMatrix1 c f d_f v i j =
      if i ≠ j then d_f - 1 - codedFuncPairDist c f (v i) (v j) else 0 := rfl

/-- Entry evaluation of `codedFuncMatrix2`. -/
@[simp, grind =]
theorem codedFuncMatrix2_apply {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) (i j : Fin E) :
    codedFuncMatrix2 c f d_f v i j =
      if i ≠ j then d_f + 1 - codedFuncPairDist c f (v i) (v j) else 0 := rfl

/-- Diagonal entries of `codedFuncMatrix1` vanish identically. -/
theorem codedFuncMatrix1_diag {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) (i : Fin E) :
    codedFuncMatrix1 c f d_f v i i = 0 := by simp

/-- Diagonal entries of `codedFuncMatrix2` vanish identically. -/
theorem codedFuncMatrix2_diag {k n E : ℕ} {F β : Type*} [DecidableEq F]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (v : Fin E → β) (i : Fin E) :
    codedFuncMatrix2 c f d_f v i i = 0 := by simp

/-- General pullback monotonicity for `minLengthPairMatrix`: if `D₂` has zero diagonal and
`D₁ i j ≤ D₂ (φ i) (φ j)` for all `i, j`, then
`minLengthPairMatrix F D₁ ≤ minLengthPairMatrix F D₂`. -/
theorem minLengthPairMatrix_pullback_le {F : Type*} [Field F] [DecidableEq F]
    {M₁ M₂ : ℕ} {D₁ : Matrix (Fin M₁) (Fin M₁) ℕ} {D₂ : Matrix (Fin M₂) (Fin M₂) ℕ}
    (hdiag₂ : ∀ b, D₂ b b = 0) (φ : Fin M₁ → Fin M₂)
    (hle : ∀ i j, D₁ i j ≤ D₂ (φ i) (φ j)) :
    minLengthPairMatrix F D₁ ≤ minLengthPairMatrix F D₂ := by
  obtain ⟨p, hp⟩ := exists_isPairMatrixCode_eq (F := F) D₂ hdiag₂
  exact minLengthPairMatrix_le (p := fun i ↦ p (φ i)) fun i j ↦ (hle i j).trans (hp (φ i) (φ j))

/-- Entrywise monotonicity for `minLengthPairMatrix`. -/
theorem minLengthPairMatrix_le_of_entrywise {F : Type*} [Field F] [DecidableEq F]
    {M : ℕ} {D₁ D₂ : Matrix (Fin M) (Fin M) ℕ} (hdiag₂ : ∀ i, D₂ i i = 0)
    (hle : ∀ i j, D₁ i j ≤ D₂ i j) :
    minLengthPairMatrix F D₁ ≤ minLengthPairMatrix F D₂ :=
  minLengthPairMatrix_pullback_le hdiag₂ id hle

/-- Entrywise reduction from `cpdrm1` to `codedFuncMatrix1`: when `f (u i) = v a` and
`f (u j) = v b`, `[cpdrm1 c f d_f u]_{i,j} ≤ [codedFuncMatrix1 c f d_f v]_{a,b}`. -/
theorem cpdrm1_le_codedFuncMatrix1 {k n M E : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) (v : Fin E → β)
    {i j : Fin M} {a b : Fin E} (hi : f (u i) = v a) (hj : f (u j) = v b) :
    cpdrm1 c f d_f u i j ≤ codedFuncMatrix1 c f d_f v a b := by
  rw [cpdrm1_apply, codedFuncMatrix1_apply]
  split_ifs with hf hab
  · have hdist := codedFuncPairDist_le c f hi hj
    omega
  · exact absurd (hi.trans (congrArg v (not_ne_iff.mp hab)) |>.trans hj.symm) hf
  · exact Nat.zero_le _
  · exact le_rfl

/-- Entrywise reduction from `cpdrm2` to `codedFuncMatrix2`: when `f (u i) = v a` and
`f (u j) = v b`, `[cpdrm2 c f d_f u]_{i,j} ≤ [codedFuncMatrix2 c f d_f v]_{a,b}`. -/
theorem cpdrm2_le_codedFuncMatrix2 {k n M E : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) (v : Fin E → β)
    {i j : Fin M} {a b : Fin E} (hi : f (u i) = v a) (hj : f (u j) = v b) :
    cpdrm2 c f d_f u i j ≤ codedFuncMatrix2 c f d_f v a b := by
  rw [cpdrm2_apply, codedFuncMatrix2_apply]
  split_ifs with hf hab
  · have hdist := codedFuncPairDist_le c f hi hj
    omega
  · exact absurd (hi.trans (congrArg v (not_ne_iff.mp hab)) |>.trans hj.symm) hf
  · exact Nat.zero_le _
  · exact le_rfl

/-- Matrix reduction from `cpdrm1` to `codedFuncMatrix1`: whenever `v : Fin E → β` covers all
values `f (u i)`, `N_p(D_{C,f}^{(1)}(d_f; u)) ≤ N_p(E_{C,f}^{(1)}(d_f))`. -/
theorem minLengthPairMatrix_cpdrm1_le_codedFuncMatrix1 {F : Type*} [Field F] [DecidableEq F]
    {k n M E : ℕ} {β : Type*} [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) {v : Fin E → β} (hv : ∀ i, ∃ a, v a = f (u i)) :
    minLengthPairMatrix F (cpdrm1 c f d_f u) ≤
      minLengthPairMatrix F (codedFuncMatrix1 c f d_f v) := by
  classical
  choose φ hφ using hv
  exact minLengthPairMatrix_pullback_le (codedFuncMatrix1_diag c f d_f v) φ
    fun i j ↦ cpdrm1_le_codedFuncMatrix1 c f d_f u v (hφ i).symm (hφ j).symm

/-- Matrix reduction from `cpdrm2` to `codedFuncMatrix2`: whenever `v : Fin E → β` covers all
values `f (u i)`, `N_p(D_{C,f}^{(2)}(d_f; u)) ≤ N_p(E_{C,f}^{(2)}(d_f))`. -/
theorem minLengthPairMatrix_cpdrm2_le_codedFuncMatrix2 {F : Type*} [Field F] [DecidableEq F]
    {k n M E : ℕ} {β : Type*} [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    (u : Fin M → (Fin k → F)) {v : Fin E → β} (hv : ∀ i, ∃ a, v a = f (u i)) :
    minLengthPairMatrix F (cpdrm2 c f d_f u) ≤
      minLengthPairMatrix F (codedFuncMatrix2 c f d_f v) := by
  classical
  choose φ hφ using hv
  exact minLengthPairMatrix_pullback_le (codedFuncMatrix2_diag c f d_f v) φ
    fun i j ↦ cpdrm2_le_codedFuncMatrix2 c f d_f u v (hφ i).symm (hφ j).symm

/-- Range monotonicity of `minLengthPairMatrix (cpdrm2 c f d_f ·)`. -/
theorem minLengthPairMatrix_cpdrm2_le_of_range_subset {F : Type*} [Field F] [DecidableEq F]
    {k n M₁ M₂ : ℕ} {β : Type*} [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    {u₁ : Fin M₁ → (Fin k → F)} {u₂ : Fin M₂ → (Fin k → F)}
    (hsub : Set.range u₁ ⊆ Set.range u₂) :
    minLengthPairMatrix F (cpdrm2 c f d_f u₁) ≤ minLengthPairMatrix F (cpdrm2 c f d_f u₂) := by
  classical
  have hex : ∀ i : Fin M₁, ∃ j : Fin M₂, u₂ j = u₁ i := fun i ↦ hsub ⟨i, rfl⟩
  choose φ hφ using hex
  exact minLengthPairMatrix_pullback_le (cpdrm2_diag c f d_f u₂) φ fun i j ↦ by
    rw [cpdrm2_apply, cpdrm2_apply, hφ i, hφ j]

/-- Range invariance of `minLengthPairMatrix (cpdrm2 c f d_f ·)`: any two enumerations with the
same image yield the same minimal length. -/
theorem minLengthPairMatrix_cpdrm2_congr_range {F : Type*} [Field F] [DecidableEq F]
    {k n M₁ M₂ : ℕ} {β : Type*} [DecidableEq β]
    (c : (Fin k → F) → (Fin n → F)) (f : (Fin k → F) → β) (d_f : ℕ)
    {u₁ : Fin M₁ → (Fin k → F)} {u₂ : Fin M₂ → (Fin k → F)}
    (heq : Set.range u₁ = Set.range u₂) :
    minLengthPairMatrix F (cpdrm2 c f d_f u₁) = minLengthPairMatrix F (cpdrm2 c f d_f u₂) :=
  le_antisymm
    (minLengthPairMatrix_cpdrm2_le_of_range_subset c f d_f heq.le)
    (minLengthPairMatrix_cpdrm2_le_of_range_subset c f d_f heq.symm.le)

end CodedFunctionMatrices

/-! ### 4. Two-Step Redundancy Bound (`cor:two-step-redundancy`) and Counterexample -/

section TwoStepRedundancyBound

/-- **Two-step redundancy bound** (`cor:two-step-redundancy`, repaired): for any systematic
encoding `c : (Fin k → F) → (Fin (k + r') → F)` satisfying
`∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y)` and any surjective enumeration
`u : Fin M → (Fin k → F)` of `Fin k → F`,
`optRedundancyPair F f d_d d_f ≤ r' + minLengthPairMatrix F (cpdrm2 c f d_f u)`. -/
theorem twoStep_redundancy_bound {F : Type*} [Field F] [DecidableEq F]
    {k r' M : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) {d_d d_f : ℕ}
    {c : (Fin k → F) → (Fin (k + r') → F)} (hc : IsSystematicEncoding c)
    (hd : ∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y))
    {u : Fin M → (Fin k → F)} (hu : Function.Surjective u) :
    optRedundancyPair F f d_d d_f ≤ r' + minLengthPairMatrix F (cpdrm2 c f d_f u) := by
  let r'' := minLengthPairMatrix F (cpdrm2 c f d_f u)
  obtain ⟨p, hp⟩ := exists_isPairMatrixCode_eq (F := F) (cpdrm2 c f d_f u) (cpdrm2_diag c f d_f u)
  let idx : (Fin k → F) → Fin M := Function.surjInv hu
  have hidx : ∀ x : Fin k → F, u (idx x) = x := Function.surjInv_eq hu
  let enc₂ : (Fin (k + r') → F) → (Fin ((k + r') + r'') → F) :=
    fun y ↦ Fin.append y (p (idx fun i ↦ y (Fin.castAdd r' i)))
  have henc₂ : IsSystematicEncoding enc₂ := fun y j ↦ Fin.append_left y _ j
  have hsys : IsSystematicEncoding (twoStepSysEnc c enc₂) := hc.twoStepEnc henc₂
  have hc_sys : ∀ x : Fin k → F, (fun i ↦ c x (Fin.castAdd r' i)) = x := fun x ↦ funext (hc x)
  have henc_eq : ∀ x : Fin k → F, twoStepEnc c enc₂ x = Fin.append (c x) (p (idx x)) := by
    intro x
    simp [twoStepEnc, enc₂, hc_sys x]
  refine optRedundancyPair_le ⟨hsys, fun x₁ x₂ hne ↦ ?_, fun x₁ x₂ hne ↦ ?_⟩
  · rw [bSymbolDist_twoStepSysEnc]
    exact twoStepEnc_data_dist (fun y _ j ↦ henc₂ y j) hd hne
  · rw [bSymbolDist_twoStepSysEnc, henc_eq x₁, henc_eq x₂]
    rcases Nat.eq_zero_or_pos d_f with rfl | hdf_pos
    · exact Nat.zero_le _
    · have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg f h)
      have hcne : c x₁ ≠ c x₂ := hc.injective.ne hxne
      have hkr : 1 ≤ k + r' := by
        by_contra hcon
        have hkr0 : k + r' = 0 := by omega
        exact hcne (funext fun i ↦ Fin.elim0 ⟨i.1, by omega⟩)
      have hmat : cpdrm2 c f d_f u (idx x₁) (idx x₂) ≤
          bSymbolDist 2 (p (idx x₁)) (p (idx x₂)) := hp (idx x₁) (idx x₂)
      rw [cpdrm2_apply, hidx x₁, hidx x₂] at hmat
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hmat
      by_cases hbig : d_f + 1 ≤ bSymbolDist 2 (c x₁) (c x₂)
      · have hmono := bSymbolDist_le_bSymbolDist_append hkr (c x₁) (c x₂) (p (idx x₁)) (p (idx x₂))
        omega
      · have hlow := le_bSymbolDist_append_add_one (c x₁) (c x₂) (p (idx x₁)) (p (idx x₂))
        omega

/-- Linear systematic generator matrix form of the two-step redundancy bound
(`cor:two-step-redundancy`). -/
theorem twoStep_redundancy_bound_linear {F : Type*} [Field F] [DecidableEq F]
    {k r' M : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) {d_d d_f : ℕ}
    {G : Matrix (Fin k) (Fin (k + r')) F}
    (hG : G.submatrix id (Fin.castAdd r') = 1)
    (hd : d_d ≤ minPairDist (G.generatedBy : Set (Fin (k + r') → F)))
    {u : Fin M → (Fin k → F)} (hu : Function.Surjective u) :
    optRedundancyPair F f d_d d_f ≤
      r' + minLengthPairMatrix F (cpdrm2 (fun x ↦ x ᵥ* G) f d_f u) := by
  have hc : IsSystematicEncoding (fun x : Fin k → F ↦ x ᵥ* G) := isSystematicEncoding_vecMul hG
  refine twoStep_redundancy_bound f hc (fun x y hne ↦ ?_) hu
  have hx : x ᵥ* G ∈ (G.generatedBy : Set (Fin (k + r') → F)) :=
    Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩
  have hy : y ᵥ* G ∈ (G.generatedBy : Set (Fin (k + r') → F)) :=
    Matrix.mem_generatedBy_iff.mpr ⟨y, rfl⟩
  rw [minPairDist_eq_bSymbolMinDist (G.generatedBy : Set (Fin (k + r') → F))] at hd
  exact hd.trans (bSymbolMinDist_le hx hy (hc.injective.ne hne))

/-- Coded-function-matrix form of the two-step redundancy bound (`cor:two-step-redundancy`): when
`c` is systematic with minimum pair-distance at least `d_d`, `F` is finite, and `v : Fin E → β`
covers `Set.range f`,
`optRedundancyPair F f d_d d_f ≤ r' + minLengthPairMatrix F (codedFuncMatrix2 c f d_f v)`. -/
theorem twoStep_redundancy_bound_codedFuncMatrix {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {k r' E : ℕ} {β : Type*} (f : (Fin k → F) → β) {d_d d_f : ℕ}
    {c : (Fin k → F) → (Fin (k + r') → F)} (hc : IsSystematicEncoding c)
    (hd : ∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y))
    {v : Fin E → β} (hv : ∀ x : Fin k → F, ∃ a : Fin E, v a = f x) :
    optRedundancyPair F f d_d d_f ≤ r' + minLengthPairMatrix F (codedFuncMatrix2 c f d_f v) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let e := (Fintype.equivFin (Fin k → F)).symm
  have h1 := twoStep_redundancy_bound f (d_f := d_f) hc hd e.surjective
  have h2 := minLengthPairMatrix_cpdrm2_le_codedFuncMatrix2 c f d_f e fun i ↦ hv (e i)
  omega

private def nonsysCounterCode (x : Fin 4 → ZMod 2) : Fin 6 → ZMod 2 :=
  ![x 0, x 1, x 0, x 2, x 0, x 3]

private lemma nonsysCounterCode_sub (x y : Fin 4 → ZMod 2) :
    nonsysCounterCode (x - y) = nonsysCounterCode x - nonsysCounterCode y := by
  ext i
  fin_cases i <;> simp [nonsysCounterCode]

private lemma nonsysCounterCode_bSymbolDist_eq (x y : Fin 4 → ZMod 2) :
    bSymbolDist 2 (nonsysCounterCode x) (nonsysCounterCode y) =
      symbolPairWeight (nonsysCounterCode (x - y)) := by
  rw [bSymbolDist_eq_bSymbolWeight_sub, ← nonsysCounterCode_sub, symbolPairWeight_eq_bSymbolWeight]

private lemma nonsysCounterCode_isLinearMap : IsLinearMap (ZMod 2) nonsysCounterCode := by
  refine ⟨fun x y ↦ ?_, fun a x ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [nonsysCounterCode]
  · ext i
    fin_cases i <;> simp [nonsysCounterCode]

private lemma nonsysCounterCode_injective : Function.Injective nonsysCounterCode := by
  intro x y hxy
  ext i
  fin_cases i
  · exact congrFun hxy 0
  · exact congrFun hxy 1
  · exact congrFun hxy 3
  · exact congrFun hxy 5

private lemma nonsysCounterCode_minPairDist :
    minPairDist (Set.range nonsysCounterCode) = 2 := by
  have hinj : Function.Injective
      (nonsysCounterCode : (Fin 4 → ZMod 2) → (Fin (4 + 2) → ZMod 2)) :=
    nonsysCounterCode_injective
  have hcode : codeMinPairDist (k := 4) (r := 2) nonsysCounterCode =
      minPairDist (Set.range nonsysCounterCode) :=
    codeMinPairDist_eq_bSymbolMinDist hinj
  rw [← hcode]
  refine le_antisymm ?_ ?_
  · have hne : (![0, 0, 0, 0] : Fin 4 → ZMod 2) ≠ ![0, 1, 0, 0] := by decide
    have hle := codeMinPairDist_le (k := 4) (r := 2) nonsysCounterCode hne
    have hval : bSymbolDist 2 (nonsysCounterCode ![0, 0, 0, 0])
        (nonsysCounterCode ![0, 1, 0, 0]) = 2 := by decide
    omega
  · have hwt : ∀ z : Fin 4 → ZMod 2, z ≠ 0 → 2 ≤ symbolPairWeight (nonsysCounterCode z) := by
      decide
    refine le_csInf ⟨_, ![0, 0, 0, 0], ![0, 1, 0, 0], by decide, rfl⟩ ?_
    rintro d ⟨x, y, hxy, rfl⟩
    rw [nonsysCounterCode_bSymbolDist_eq]
    exact hwt (x - y) (sub_ne_zero.mpr hxy)

private lemma nonsysCounterCode_cpdrm2_le {M : ℕ} (u : Fin M → (Fin 4 → ZMod 2)) :
    (6 - 4) + minLengthPairMatrix (ZMod 2)
      (cpdrm2 nonsysCounterCode (fun x : Fin 4 → ZMod 2 ↦ x 0) 6 u) ≤ 3 := by
  have hwt : ∀ z : Fin 4 → ZMod 2, z 0 ≠ 0 → symbolPairWeight (nonsysCounterCode z) = 6 := by
    decide
  let p : Fin M → (Fin 1 → ZMod 2) := fun i _ ↦ u i 0
  have hp : IsPairMatrixCode
      (cpdrm2 nonsysCounterCode (fun x : Fin 4 → ZMod 2 ↦ x 0) 6 u) p := by
    intro i j
    rw [cpdrm2_apply]
    split_ifs with hf
    · have h0 : (u i - u j) 0 ≠ 0 := sub_ne_zero.mpr hf
      have hdist : bSymbolDist 2 (nonsysCounterCode (u i)) (nonsysCounterCode (u j)) = 6 := by
        rw [nonsysCounterCode_bSymbolDist_eq, hwt (u i - u j) h0]
      rw [hdist]
      have hp1 : bSymbolDist 2 (p i) (p j) = 1 := by
        rw [bSymbolDist_def, hammingDist]
        have hfilt : (Finset.univ.filter fun t : Fin 1 ↦
            bSymbolRead 2 1 (p i) t ≠ bSymbolRead 2 1 (p j) t) = Finset.univ := by
          refine Finset.filter_eq_self.mpr fun t _ heq ↦ hf ?_
          have h0' := congrFun heq 0
          rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at h0'
          simpa [p] using h0'
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      omega
    · exact Nat.zero_le _
  have hmin := minLengthPairMatrix_le hp
  omega

private lemma optRedundancyPair_proj0_ge_four :
    4 ≤ optRedundancyPair (ZMod 2) (fun x : Fin 4 → ZMod 2 ↦ x 0) 2 6 := by
  let f0 : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ x 0
  let r := optRedundancyPair (ZMod 2) f0 2 6
  obtain ⟨enc, henc⟩ : ∃ enc : (Fin 4 → ZMod 2) → (Fin (4 + r) → ZMod 2),
      IsFCSPCDP f0 2 6 enc := exists_isFCSPCDP_eq (F := ZMod 2) f0 2 6
  change 4 ≤ r
  let x : Fin 4 → ZMod 2 := ![0, 0, 0, 0]
  let y : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  have hf : f0 x ≠ f0 y := by decide
  have hdist : 6 ≤ bSymbolDist 2 (enc x) (enc y) := henc.2.2 x y hf
  let j₁ : Fin (4 + r) := ⟨1, by omega⟩
  let j₂ : Fin (4 + r) := ⟨2, by omega⟩
  have hjne : j₁ ≠ j₂ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [j₁, j₂]; omega)
  have hj1_eq : bSymbolRead 2 (4 + r) (enc x) j₁ = bSymbolRead 2 (4 + r) (enc y) j₁ := by
    ext s
    fin_cases s
    · have hidx : (⟨(j₁.1 + 0) % (4 + r), Nat.mod_lt _ (by omega)⟩ : Fin (4 + r)) =
          Fin.castAdd r 1 := Fin.ext (by simp [j₁, Nat.mod_eq_of_lt (by omega : 1 < 4 + r)])
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val, hidx, henc.1 x 1, henc.1 y 1]
      rfl
    · have hidx : (⟨(j₁.1 + 1) % (4 + r), Nat.mod_lt _ (by omega)⟩ : Fin (4 + r)) =
          Fin.castAdd r 2 := Fin.ext (by simp [j₁, Nat.mod_eq_of_lt (by omega : 2 < 4 + r)])
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val, hidx, henc.1 x 2, henc.1 y 2]
      rfl
  have hj2_eq : bSymbolRead 2 (4 + r) (enc x) j₂ = bSymbolRead 2 (4 + r) (enc y) j₂ := by
    ext s
    fin_cases s
    · have hidx : (⟨(j₂.1 + 0) % (4 + r), Nat.mod_lt _ (by omega)⟩ : Fin (4 + r)) =
          Fin.castAdd r 2 := Fin.ext (by simp [j₂, Nat.mod_eq_of_lt (by omega : 2 < 4 + r)])
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val, hidx, henc.1 x 2, henc.1 y 2]
      rfl
    · have hidx : (⟨(j₂.1 + 1) % (4 + r), Nat.mod_lt _ (by omega)⟩ : Fin (4 + r)) =
          Fin.castAdd r 3 := Fin.ext (by simp [j₂, Nat.mod_eq_of_lt (by omega : 3 < 4 + r)])
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val, hidx, henc.1 x 3, henc.1 y 3]
      rfl
  let diff := Finset.univ.filter fun j : Fin (4 + r) ↦
    bSymbolRead 2 (4 + r) (enc x) j ≠ bSymbolRead 2 (4 + r) (enc y) j
  have hdisj : Disjoint diff ({j₁, j₂} : Finset (Fin (4 + r))) := by
    rw [Finset.disjoint_left]
    intro j hj hmem
    simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact hj hj1_eq
    · rw [Finset.mem_singleton] at hmem'
      subst hmem'
      exact hj hj2_eq
  have hunion : (diff ∪ ({j₁, j₂} : Finset (Fin (4 + r)))).card ≤
      (Finset.univ : Finset (Fin (4 + r))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hjne, Finset.card_univ,
    Fintype.card_fin] at hunion
  have hdiff_eq : diff.card = bSymbolDist 2 (enc x) (enc y) := rfl
  rw [hdiff_eq] at hunion
  omega

/-- Compiling counterexample to the unguarded statement of `cor:two-step-redundancy` in
`arXiv:2609.10989v1` omitting systematicity of `C`: at `F = ZMod 2`, `k = 4`, `n = 6`, `d_d = 2`,
`d_f = 6`, `f x = x 0`, and non-systematic linear code `c x = ![x 0, x 1, x 0, x 2, x 0, x 3]`,
`c` is linear and injective with `minPairDist (Set.range c) = 2` and
`(6 - 4) + minLengthPairMatrix (ZMod 2) (cpdrm2 c f 6 u) ≤ 3`, while
`4 ≤ optRedundancyPair (ZMod 2) f 2 6`. -/
theorem counterexample_cor_two_step_redundancy :
    let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ x 0
    let c : (Fin 4 → ZMod 2) → (Fin 6 → ZMod 2) := fun x ↦ ![x 0, x 1, x 0, x 2, x 0, x 3]
    ∃ u : Fin 16 → (Fin 4 → ZMod 2),
      Function.Bijective u ∧
      IsLinearMap (ZMod 2) c ∧
      Function.Injective c ∧
      minPairDist (Set.range c) = 2 ∧
      (6 - 4) + minLengthPairMatrix (ZMod 2) (cpdrm2 c f 6 u) ≤ 3 ∧
      4 ≤ optRedundancyPair (ZMod 2) f 2 6 ∧
      ¬ (optRedundancyPair (ZMod 2) f 2 6 ≤
        (6 - 4) + minLengthPairMatrix (ZMod 2) (cpdrm2 c f 6 u)) := by
  let e : (Fin 4 → ZMod 2) ≃ Fin 16 :=
    (Fintype.equivFin (Fin 4 → ZMod 2)).trans (finCongr (by decide))
  have h1 : (6 - 4) + minLengthPairMatrix (ZMod 2)
      (cpdrm2 (fun x : Fin 4 → ZMod 2 ↦ ![x 0, x 1, x 0, x 2, x 0, x 3])
        (fun x ↦ x 0) 6 e.symm) ≤ 3 :=
    nonsysCounterCode_cpdrm2_le e.symm
  have h2 : 4 ≤ optRedundancyPair (ZMod 2) (fun x : Fin 4 → ZMod 2 ↦ x 0) 2 6 :=
    optRedundancyPair_proj0_ge_four
  refine ⟨e.symm, e.symm.bijective, nonsysCounterCode_isLinearMap, nonsysCounterCode_injective,
    nonsysCounterCode_minPairDist, h1, h2, ?_⟩
  omega

/-- Universal-enumeration version of `counterexample_cor_two_step_redundancy`: for every `M` and
every `u : Fin M → (Fin 4 → ZMod 2)`, `(6 - 4) + minLengthPairMatrix (ZMod 2) (cpdrm2 c f 6 u) ≤ 3`
while `4 ≤ optRedundancyPair (ZMod 2) f 2 6`. -/
theorem counterexample_cor_two_step_redundancy_forall {M : ℕ} (u : Fin M → (Fin 4 → ZMod 2)) :
    let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ x 0
    let c : (Fin 4 → ZMod 2) → (Fin 6 → ZMod 2) := fun x ↦ ![x 0, x 1, x 0, x 2, x 0, x 3]
    IsLinearMap (ZMod 2) c ∧
      Function.Injective c ∧
      minPairDist (Set.range c) = 2 ∧
      (6 - 4) + minLengthPairMatrix (ZMod 2) (cpdrm2 c f 6 u) ≤ 3 ∧
      4 ≤ optRedundancyPair (ZMod 2) f 2 6 :=
  ⟨nonsysCounterCode_isLinearMap, nonsysCounterCode_injective, nonsysCounterCode_minPairDist,
    nonsysCounterCode_cpdrm2_le u, optRedundancyPair_proj0_ge_four⟩

end TwoStepRedundancyBound

/-! ### 5. Pair-Separation Constant and Redundancy/Matrix Collapse -/

section PairSeparation

/-- The pair-separation constant `δ_p(f)` of `f : (Fin k → F) → β`, defined as the minimum
symbol-pair distance between distinct messages sharing the same function value
(`def:pair-sep-constant`). -/
noncomputable def pairSepConstant {k : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) : ℕ :=
  sInf {d : ℕ | ∃ x y : Fin k → F, x ≠ y ∧ f x = f y ∧ bSymbolDist 2 x y = d}

/-- Definitional expansion of `pairSepConstant`. -/
theorem pairSepConstant_def {k : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) :
    pairSepConstant f =
      sInf {d : ℕ | ∃ x y : Fin k → F, x ≠ y ∧ f x = f y ∧ bSymbolDist 2 x y = d} := rfl

/-- Predicate that a non-injective function `f : (Fin k → F) → β` is `d`-pair-separated, i.e.,
`¬ Function.Injective f` and `d ≤ pairSepConstant f` (`def:pair-sep-constant`). -/
def IsPairSeparated {k : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d : ℕ) : Prop :=
  ¬ Function.Injective f ∧ d ≤ pairSepConstant f

/-- Definitional expansion of `IsPairSeparated`. -/
theorem isPairSeparated_def {k : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d : ℕ) :
    IsPairSeparated f d = (¬ Function.Injective f ∧ d ≤ pairSepConstant f) := rfl

/-- Equivalence characterization of `IsPairSeparated`. -/
@[simp, grind =]
theorem isPairSeparated_iff {k : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {d : ℕ} :
    IsPairSeparated f d ↔ ¬ Function.Injective f ∧ d ≤ pairSepConstant f := Iff.rfl

/-- For a `d`-pair-separated function `f`, any two distinct messages sharing the same function
value have symbol-pair distance at least `d`. -/
theorem IsPairSeparated.le_bSymbolDist {k d : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (h : IsPairSeparated f d)
    {x y : Fin k → F} (hne : x ≠ y) (hf : f x = f y) :
    d ≤ bSymbolDist 2 x y :=
  h.2.trans (Nat.sInf_le ⟨x, y, hne, hf, rfl⟩)

/-- Characterization of `IsPairSeparated` for non-injective functions in terms of pairwise
symbol-pair distances within each fiber. -/
theorem isPairSeparated_iff_forall {k d : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} (hninj : ¬ Function.Injective f) :
    IsPairSeparated f d ↔
      ∀ x y : Fin k → F, x ≠ y → f x = f y → d ≤ bSymbolDist 2 x y := by
  refine ⟨fun h x y hne hf ↦ h.le_bSymbolDist hne hf, fun hall ↦ ⟨hninj, ?_⟩⟩
  have hex : ∃ x y : Fin k → F, x ≠ y ∧ f x = f y := by
    by_contra hcon
    push Not at hcon
    exact hninj fun x y hf ↦ by_contra fun hne ↦ hcon x y hne hf
  obtain ⟨x₀, y₀, hne₀, hf₀⟩ := hex
  refine le_csInf ⟨_, x₀, y₀, hne₀, hf₀, rfl⟩ ?_
  rintro m ⟨x, y, hne, hf, rfl⟩
  exact hall x y hne hf

private lemma hammingNorm_piSingle_one {k : ℕ} (i₀ : Fin k) :
    hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i₀ (1 : ZMod 2)) = 1 := by
  rw [hammingNorm, Finset.card_eq_one]
  refine ⟨i₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j hj ↦ ?_⟩⟩
  · simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj
    by_contra hne
    exact hj (Pi.single_eq_of_ne hne 1)

private lemma zmod2_ne_zero_iff_eq_one : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by
  decide

private lemma two_le_hammingDist_of_hammingNorm_eq {k : ℕ} {x y : Fin k → ZMod 2}
    (hne : x ≠ y) (hwt : hammingNorm x = hammingNorm y) :
    2 ≤ hammingDist x y := by
  by_contra hlt
  have hpos : 0 < hammingDist x y := Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hne)
  have h1 : hammingDist x y = 1 := by omega
  rw [hammingDist, Finset.card_eq_one] at h1
  obtain ⟨i₀, hi₀⟩ := h1
  have hsub : ∀ i : Fin k, i ≠ i₀ → x i = y i := by
    intro i hii₀
    by_contra hne_i
    have hmem : i ∈ Finset.univ.filter fun j : Fin k ↦ x j ≠ y j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hii₀ hmem
  have hi₀_ne : x i₀ ≠ y i₀ := by
    have hmem : i₀ ∈ ({i₀} : Finset (Fin k)) := Finset.mem_singleton_self i₀
    rw [← hi₀, Finset.mem_filter] at hmem
    exact hmem.2
  have hsplit : ∀ z : Fin k → ZMod 2,
      hammingNorm z = (∑ i ∈ Finset.univ.erase i₀, if z i ≠ 0 then 1 else 0) +
        (if z i₀ ≠ 0 then 1 else 0) := fun z ↦ by
    rw [hammingNorm, Finset.card_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    omega
  rw [hsplit x, hsplit y] at hwt
  have hsum : (∑ i ∈ Finset.univ.erase i₀, if x i ≠ 0 then 1 else 0) =
      (∑ i ∈ Finset.univ.erase i₀, if y i ≠ 0 then 1 else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hsub i (Finset.mem_erase.mp hi).1]
  rw [hsum] at hwt
  have hx0 := zmod2_ne_zero_iff_eq_one (x i₀)
  have hy0 := zmod2_ne_zero_iff_eq_one (y i₀)
  by_cases hx : x i₀ = 0 <;> by_cases hy : y i₀ = 0
  · exact hi₀_ne (hx.trans hy.symm)
  · simp [hx, hy] at hwt
  · simp [hx, hy] at hwt
  · exact hi₀_ne ((hx0.mp hx).trans (hy0.mp hy).symm)

/-- Binary Hamming weight separation: for `3 ≤ k`,
`(hammingNorm : (Fin k → ZMod 2) → ℕ)` is non-injective and `3 ≤ pairSepConstant hammingNorm`. -/
theorem hammingNorm_pairSeparated {k : ℕ} (hk : 3 ≤ k) :
    IsPairSeparated (hammingNorm : (Fin k → ZMod 2) → ℕ) 3 := by
  have hninj : ¬ Function.Injective (hammingNorm : (Fin k → ZMod 2) → ℕ) := by
    intro hinj
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    have hwt : hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i₀ (1 : ZMod 2)) =
        hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i₁ (1 : ZMod 2)) := by
      rw [hammingNorm_piSingle_one, hammingNorm_piSingle_one]
    have heq := hinj hwt
    have h0 := congrFun heq i₀
    simp [hi01.symm] at h0
  rw [isPairSeparated_iff_forall hninj]
  intro x y hne hwt
  have hH2 : 2 ≤ hammingDist x y := two_le_hammingDist_of_hammingNorm_eq hne hwt
  rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := x) (y := y)) with heq | hlt
  · simp only [Fintype.card_fin] at heq
    rw [bSymbolDist_eq_of_hammingDist_eq heq]
    exact hk
  · simp only [Fintype.card_fin] at hlt
    have hcb := hammingDist_add_one_le_bSymbolDist (by omega) hlt
    omega

/-- **Proposition (`prop:dd-sep-equality`)**: when `f` is `d_d`-pair-separated and `d_d ≤ d_f`,
data protection incurs zero additional redundancy:
`optRedundancyPair F f d_d d_f = optRedundancyPairPlain F f d_f`. -/
theorem optRedundancyPair_eq_plain_of_pairSep {F : Type*} [DecidableEq F]
    {k : ℕ} {β : Type*} (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hsep : IsPairSeparated f d_d) (hdf : d_d ≤ d_f) :
    optRedundancyPair F f d_d d_f = optRedundancyPairPlain F f d_f := by
  refine le_antisymm ?_ (optRedundancyPairPlain_le_optRedundancyPair f d_d d_f)
  obtain ⟨enc, henc⟩ := exists_isFCSPC_eq f d_f
  refine optRedundancyPair_le ⟨henc.1, fun x₁ x₂ hne ↦ ?_, henc.2⟩
  classical
  by_cases hf : f x₁ = f x₂
  · have hdd : d_d ≤ bSymbolDist 2 x₁ x₂ := hsep.le_bSymbolDist hne hf
    rcases Nat.eq_zero_or_pos d_d with rfl | hpos
    · exact Nat.zero_le _
    · have hk : 1 ≤ k := by
        have := bSymbolDist_le 2 x₁ x₂
        omega
      obtain ⟨p, hp⟩ := (isSystematicEncoding_iff_exists_append enc).mp henc.1
      rw [hp x₁, hp x₂]
      exact hdd.trans (bSymbolDist_le_bSymbolDist_append hk x₁ x₂ (p x₁) (p x₂))
  · exact hdf.trans (henc.2 x₁ x₂ hf)

/-- **Proposition (`prop:pair-jdrm-equals-pdrm`, first matrix)**: when `f` is
`(d_d + 1)`-pair-separated, `jpdm1 f d_d (2 * t + 1) u = pdrm1 f t u` for every `t` and `u`. -/
theorem jpdm1_eq_pdrm1_of_pairSep {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} {d_d : ℕ} (hsep : IsPairSeparated f (d_d + 1))
    (t : ℕ) (u : Fin M → (Fin k → F)) :
    jpdm1 f d_d (2 * t + 1) u = pdrm1 f t u := by
  ext i j
  rw [jpdm1_apply, pdrm1_apply]
  split_ifs with hf huv
  · simp only [Nat.add_sub_cancel]
  · have hdist := hsep.le_bSymbolDist huv (not_ne_iff.mp hf)
    omega
  · rfl

/-- **Proposition (`prop:pair-jdrm-equals-pdrm`, second matrix)**: when `f` is
`(d_d + 1)`-pair-separated, `jpdm2 f d_d (2 * t + 1) u = pdrm2 f t u` for every `t` and `u`. -/
theorem jpdm2_eq_pdrm2_of_pairSep {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} {d_d : ℕ} (hsep : IsPairSeparated f (d_d + 1))
    (t : ℕ) (u : Fin M → (Fin k → F)) :
    jpdm2 f d_d (2 * t + 1) u = pdrm2 f t u := by
  ext i j
  rw [jpdm2_apply, pdrm2_apply]
  split_ifs with hf huv
  · rfl
  · have hdist := hsep.le_bSymbolDist huv (not_ne_iff.mp hf)
    omega
  · rfl

/-- General-distance variant of `jpdm1_eq_pdrm1_of_pairSep`: when `f` is
`(d_d + 1)`-pair-separated, `jpdm1 f d_d d_f u = cpdrm1 id f d_f u` for every `d_f` and `u`. -/
theorem jpdm1_eq_cpdrm1_id_of_pairSep {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} {d_d : ℕ} (hsep : IsPairSeparated f (d_d + 1))
    (d_f : ℕ) (u : Fin M → (Fin k → F)) :
    jpdm1 f d_d d_f u = cpdrm1 id f d_f u := by
  ext i j
  rw [jpdm1_apply, cpdrm1_apply]
  split_ifs with hf huv
  · rfl
  · have hdist := hsep.le_bSymbolDist huv (not_ne_iff.mp hf)
    omega
  · rfl

/-- General-distance variant of `jpdm2_eq_pdrm2_of_pairSep`: when `f` is
`(d_d + 1)`-pair-separated, `jpdm2 f d_d d_f u = cpdrm2 id f d_f u` for every `d_f` and `u`. -/
theorem jpdm2_eq_cpdrm2_id_of_pairSep {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} {d_d : ℕ} (hsep : IsPairSeparated f (d_d + 1))
    (d_f : ℕ) (u : Fin M → (Fin k → F)) :
    jpdm2 f d_d d_f u = cpdrm2 id f d_f u := by
  ext i j
  rw [jpdm2_apply, cpdrm2_apply]
  split_ifs with hf huv
  · rfl
  · have hdist := hsep.le_bSymbolDist huv (not_ne_iff.mp hf)
    omega
  · rfl

end PairSeparation

/-! ### 6. Coded DRM and Two-Step Hamming Bounds -/

section CodedDRMBounds

private lemma bSymbolDist_append_zero_right {k : ℕ} {α : Type*} [DecidableEq α]
    (u₁ v₁ : Fin k → α) (u₂ v₂ : Fin 0 → α) :
    bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) = bSymbolDist 2 u₁ v₁ := by
  have hu : Fin.append u₁ u₂ = fun t : Fin (k + 0) ↦ u₁ (finCongr (Nat.add_zero k) t) := by
    ext t
    have ht : t = Fin.castAdd 0 (finCongr (Nat.add_zero k) t) := Fin.ext rfl
    conv_lhs => rw [ht, Fin.append_left]
  have hv : Fin.append v₁ v₂ = fun t : Fin (k + 0) ↦ v₁ (finCongr (Nat.add_zero k) t) := by
    ext t
    have ht : t = Fin.castAdd 0 (finCongr (Nat.add_zero k) t) := Fin.ext rfl
    conv_lhs => rw [ht, Fin.append_left]
  rw [hu, hv]
  exact bSymbolDist_comp_finCongr (Nat.add_zero k).symm u₁ v₁

/-- **Theorem (`thm:pair-matrix-two-step`)**: for a systematic encoding
`c : (Fin k → F) → (Fin (k + r') → F)` satisfying `∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y)`,
`minLengthPairMatrix F (jpdm1 f d_d d_f u) ≤ minLengthPairMatrix F (cpdrm2 c f d_f u) + r'`. -/
theorem minLengthPairMatrix_jpdm1_le_cpdrm2_add {F : Type*} [Field F] [DecidableEq F]
    {k r' M : ℕ} {β : Type*} [DecidableEq β] (f : (Fin k → F) → β) (d_d d_f : ℕ)
    {c : (Fin k → F) → (Fin (k + r') → F)} (hc : IsSystematicEncoding c)
    (hd : ∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y))
    (u : Fin M → (Fin k → F)) :
    minLengthPairMatrix F (jpdm1 f d_d d_f u) ≤
      minLengthPairMatrix F (cpdrm2 c f d_f u) + r' := by
  obtain ⟨p, hp⟩ := exists_isPairMatrixCode_eq (F := F) (cpdrm2 c f d_f u) (cpdrm2_diag c f d_f u)
  obtain ⟨z, hz⟩ := (isSystematicEncoding_iff_exists_append c).mp hc
  let p₁ : Fin M → (Fin (r' + minLengthPairMatrix F (cpdrm2 c f d_f u)) → F) :=
    fun i ↦ Fin.append (z (u i)) (p i)
  have hp₁ : IsPairMatrixCode (jpdm1 f d_d d_f u) p₁ := by
    intro i j
    rw [jpdm1_apply]
    split_ifs with hf huv
    · have hmat : cpdrm2 c f d_f u i j ≤ bSymbolDist 2 (p i) (p j) := hp i j
      rw [cpdrm2_apply] at hmat
      simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at hmat
      have hc_up := bSymbolDist_append_le (u i) (u j) (z (u i)) (z (u j))
      rw [← hz (u i), ← hz (u j)] at hc_up
      have hp_low := le_bSymbolDist_append_add_one (z (u i)) (z (u j)) (p i) (p j)
      dsimp only [p₁]
      omega
    · have hdc : d_d ≤ bSymbolDist 2 (c (u i)) (c (u j)) := hd (u i) (u j) huv
      rcases Nat.eq_zero_or_pos r' with rfl | hr'
      · have hc_eq : bSymbolDist 2 (c (u i)) (c (u j)) = bSymbolDist 2 (u i) (u j) := by
          rw [hz (u i), hz (u j)]
          exact bSymbolDist_append_zero_right (u i) (u j) (z (u i)) (z (u j))
        omega
      · have hmono := bSymbolDist_le_bSymbolDist_append hr' (z (u i)) (z (u j)) (p i) (p j)
        have hc_up := bSymbolDist_append_le (u i) (u j) (z (u i)) (z (u j))
        rw [← hz (u i), ← hz (u j)] at hc_up
        dsimp only [p₁]
        omega
    · exact Nat.zero_le _
  have hle := minLengthPairMatrix_le hp₁
  omega

/-- **Theorem (`thm:coded-drm-bound`)**: if `c : (Fin k → F) → (Fin n → F)` satisfies
`∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y)` and `d_d ≤ d_f`, then for any
`u : Fin M → (Fin k → F)`,
`minLengthPairMatrix F (cpdrm2 c f d_f u) ≤ minLengthPairConst F M (d_f - d_d + 1)`. -/
theorem minLengthPairMatrix_cpdrm2_le {F : Type*} [Field F] [DecidableEq F]
    {k n M : ℕ} {β : Type*} [DecidableEq β]
    {c : (Fin k → F) → (Fin n → F)} (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hd : ∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y))
    (hdf : d_d ≤ d_f) (u : Fin M → (Fin k → F)) :
    minLengthPairMatrix F (cpdrm2 c f d_f u) ≤ minLengthPairConst F M (d_f - d_d + 1) := by
  obtain ⟨p, hp⟩ := exists_isPairDistCode_eq (F := F) M (d_f - d_d + 1)
  refine minLengthPairMatrix_le (p := p) fun i j ↦ ?_
  rw [cpdrm2_apply]
  split_ifs with hf
  · have hij : i ≠ j := fun h ↦ hf (congrArg (fun idx ↦ f (u idx)) h)
    have huv : u i ≠ u j := fun h ↦ hf (congrArg f h)
    have hdc := hd (u i) (u j) huv
    have hpd := hp.2 i j hij
    omega
  · exact Nat.zero_le _

/-- First step of Corollary (`cor:coded-drm-hamming`): for `Fintype.card F < M` and `1 ≤ D`,
`minLengthPairConst F M (D + 1) ≤ minLengthHammingConst F M D`. -/
theorem minLengthPairConst_succ_le_minLengthHammingConst {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {M D : ℕ} (hM : Fintype.card F < M) (hD : 1 ≤ D) :
    minLengthPairConst F M (D + 1) ≤ minLengthHammingConst F M D := by
  let r := minLengthHammingConst F M D
  obtain ⟨p, hp⟩ := exists_isHammingDistCode_eq (F := F) M D
  refine minLengthPairConst_le (p := p) ⟨hp.1, fun i j hij ↦ ?_⟩
  have hH := hp.2 i j hij
  have hpos : 0 < hammingDist (p i) (p j) := by omega
  rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := p i) (y := p j)) with heq | hlt
  · simp only [Fintype.card_fin] at heq
    rw [bSymbolDist_eq_of_hammingDist_eq heq]
    by_contra hlt_r
    have hrD : r = D := by omega
    have hr_pos : 0 < r := by omega
    have hinj0 : Function.Injective fun m : Fin M ↦ p m ⟨0, hr_pos⟩ := by
      intro m₁ m₂ hm
      dsimp only at hm
      by_contra hm_ne
      have hm_dist := hp.2 m₁ m₂ hm_ne
      have hsub : (Finset.univ.filter fun t : Fin r ↦ p m₁ t ≠ p m₂ t) ⊆
          Finset.univ.erase ⟨0, hr_pos⟩ := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at ht
        exact Finset.mem_erase.mpr ⟨fun ht0 ↦ ht (by rw [ht0, hm]), Finset.mem_univ t⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        at hcard
      rw [← hammingDist] at hcard
      omega
    have hle_card := Fintype.card_le_of_injective _ hinj0
    rw [Fintype.card_fin] at hle_card
    omega
  · simp only [Fintype.card_fin] at hlt
    have hcb := hammingDist_add_one_le_bSymbolDist hpos hlt
    omega

/-- **Corollary (`cor:coded-drm-hamming`)**: for `Fintype.card F < M` and `d_d < d_f`,
`minLengthPairMatrix F (cpdrm2 c f d_f u) ≤ minLengthHammingConst F M (d_f - d_d)`. -/
theorem minLengthPairMatrix_cpdrm2_le_hamming {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n M : ℕ} {β : Type*} [DecidableEq β]
    {c : (Fin k → F) → (Fin n → F)} (f : (Fin k → F) → β) {d_d d_f : ℕ}
    (hd : ∀ x y, x ≠ y → d_d ≤ bSymbolDist 2 (c x) (c y))
    (hdf : d_d < d_f) (hM : Fintype.card F < M) (u : Fin M → (Fin k → F)) :
    minLengthPairMatrix F (cpdrm2 c f d_f u) ≤ minLengthHammingConst F M (d_f - d_d) := by
  have h1 := minLengthPairMatrix_cpdrm2_le (d_d := d_d) (d_f := d_f) f hd (by omega) u
  have h2 := minLengthPairConst_succ_le_minLengthHammingConst (F := F) hM (D := d_f - d_d)
    (by omega)
  have heq : d_f - d_d + 1 = (d_f - d_d) + 1 := rfl
  rw [heq] at h1
  exact h1.trans h2

/-- **Corollary (`cor:two-step-hamming`, repaired)**: for a systematic encoding
`c : (Fin k → F) → (Fin (k + r') → F)` satisfying
`∀ x y, x ≠ y → 2 * t_d + 1 ≤ bSymbolDist 2 (c x) (c y)`, `t_d < t_f`, and a surjective enumeration
`u : Fin M → (Fin k → F)` with `Fintype.card F < M`,
`optRedundancyPair F f (2 * t_d + 1) (2 * t_f + 1) ≤
  r' + minLengthHammingConst F M (2 * (t_f - t_d))`. -/
theorem twoStep_hamming_redundancy_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k r' M : ℕ} {β : Type*} (f : (Fin k → F) → β) {t_d t_f : ℕ}
    (ht : t_d < t_f)
    {c : (Fin k → F) → (Fin (k + r') → F)} (hc : IsSystematicEncoding c)
    (hd : ∀ x y, x ≠ y → 2 * t_d + 1 ≤ bSymbolDist 2 (c x) (c y))
    {u : Fin M → (Fin k → F)} (hu : Function.Surjective u) (hM : Fintype.card F < M) :
    optRedundancyPair F f (2 * t_d + 1) (2 * t_f + 1) ≤
      r' + minLengthHammingConst F M (2 * (t_f - t_d)) := by
  classical
  have h1 := twoStep_redundancy_bound f (d_f := 2 * t_f + 1) hc hd hu
  have h2 := minLengthPairMatrix_cpdrm2_le_hamming f hd (by omega : 2 * t_d + 1 < 2 * t_f + 1)
    hM u
  have hdiff : (2 * t_f + 1) - (2 * t_d + 1) = 2 * (t_f - t_d) := by omega
  rw [hdiff] at h2
  omega

/-- Canonical `M = Fintype.card F ^ k` specialization of `twoStep_hamming_redundancy_bound`
(`cor:two-step-hamming`, repaired) for `2 ≤ k`. -/
theorem twoStep_hamming_redundancy_bound_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k r' : ℕ} {β : Type*} (f : (Fin k → F) → β)
    (hk : 2 ≤ k) {t_d t_f : ℕ} (ht : t_d < t_f)
    {c : (Fin k → F) → (Fin (k + r') → F)} (hc : IsSystematicEncoding c)
    (hd : ∀ x y, x ≠ y → 2 * t_d + 1 ≤ bSymbolDist 2 (c x) (c y)) :
    optRedundancyPair F f (2 * t_d + 1) (2 * t_f + 1) ≤
      r' + minLengthHammingConst F (Fintype.card F ^ k) (2 * (t_f - t_d)) := by
  have hcard : Fintype.card (Fin k → F) = Fintype.card F ^ k := by simp
  let u : Fin (Fintype.card F ^ k) → (Fin k → F) :=
    (Fintype.equivFin (Fin k → F)).symm ∘ ⇑(finCongr hcard.symm)
  have hu : Function.Surjective u :=
    (Fintype.equivFin (Fin k → F)).symm.surjective.comp (finCongr hcard.symm).surjective
  have hlt : Fintype.card F < Fintype.card F ^ k := by
    calc Fintype.card F = Fintype.card F ^ 1 := (pow_one _).symm
      _ < Fintype.card F ^ k := Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
  exact twoStep_hamming_redundancy_bound f ht hc hd hu hlt

private def spcCounterCode (x : Fin 5 → ZMod 2) : Fin (5 + 1) → ZMod 2 :=
  ![x 0, x 1, x 2, x 3, x 4, x 0 + x 1 + x 2 + x 3 + x 4]

private lemma spcCounterCode_sub (x y : Fin 5 → ZMod 2) :
    spcCounterCode (x - y) = spcCounterCode x - spcCounterCode y := by
  ext i
  fin_cases i
  · simp [spcCounterCode]
  · simp [spcCounterCode]
  · simp [spcCounterCode]
  · simp [spcCounterCode]
  · simp [spcCounterCode]
  · simp [spcCounterCode]; ring

private lemma spcCounterCode_bSymbolDist_eq (x y : Fin 5 → ZMod 2) :
    bSymbolDist 2 (spcCounterCode x) (spcCounterCode y) =
      symbolPairWeight (spcCounterCode (x - y)) := by
  rw [bSymbolDist_eq_bSymbolWeight_sub, ← spcCounterCode_sub, symbolPairWeight_eq_bSymbolWeight]

private lemma spcCounterCode_isLinearMap : IsLinearMap (ZMod 2) spcCounterCode := by
  refine ⟨fun x y ↦ ?_, fun a x ↦ ?_⟩
  · ext i
    fin_cases i
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]; ring
  · ext i
    fin_cases i
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]
    · simp [spcCounterCode]; ring

private lemma spcCounterCode_minPairDist :
    minPairDist (Set.range spcCounterCode) = 3 := by
  have hsys : IsSystematicEncoding (spcCounterCode : (Fin 5 → ZMod 2) → (Fin (5 + 1) → ZMod 2)) :=
    fun x i ↦ by fin_cases i <;> rfl
  have hcode : codeMinPairDist (k := 5) (r := 1) spcCounterCode =
      minPairDist (Set.range spcCounterCode) :=
    codeMinPairDist_eq_bSymbolMinDist hsys.injective
  rw [← hcode]
  refine le_antisymm ?_ ?_
  · have hne : (![0, 0, 0, 0, 0] : Fin 5 → ZMod 2) ≠ ![1, 0, 0, 0, 0] := by decide
    have hle := codeMinPairDist_le (k := 5) (r := 1) spcCounterCode hne
    have hval : bSymbolDist 2 (spcCounterCode ![0, 0, 0, 0, 0])
        (spcCounterCode ![1, 0, 0, 0, 0]) = 3 := by decide
    omega
  · have hwt : ∀ z : Fin 5 → ZMod 2, z ≠ 0 → 3 ≤ symbolPairWeight (spcCounterCode z) := by
      decide
    refine le_csInf ⟨_, ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], by decide, rfl⟩ ?_
    rintro d ⟨x, y, hxy, rfl⟩
    rw [spcCounterCode_bSymbolDist_eq]
    exact hwt (x - y) (sub_ne_zero.mpr hxy)

private lemma minLengthHammingConst_zmod2_three_one :
    minLengthHammingConst (ZMod 2) 3 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have hp : IsHammingDistCode 1
        (![![0, 0], ![0, 1], ![1, 0]] : Fin 3 → (Fin 2 → ZMod 2)) := ⟨by decide, by decide⟩
    exact minLengthHammingConst_le hp
  · obtain ⟨p, hp⟩ := exists_isHammingDistCode_eq (F := ZMod 2) 3 1
    have hle := Fintype.card_le_of_injective p hp.1
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card] at hle
    by_contra hlt
    have hr1 : minLengthHammingConst (ZMod 2) 3 1 ≤ 1 := by omega
    have hpow : 2 ^ minLengthHammingConst (ZMod 2) 3 1 ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by omega) hr1
    omega

private lemma card_bSymbolBall_two_le (n : ℕ) (w : Fin n → ZMod 2) :
    1 + n ≤ (bSymbolBall 2 w 2).card := by
  let f : Fin n → (Fin n → ZMod 2) := fun i ↦ w + Pi.single (M := fun _ ↦ ZMod 2) i 1
  have hfinj : Function.Injective f := by
    intro i j hij
    have hsingle : Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) =
        Pi.single (M := fun _ ↦ ZMod 2) j 1 := add_left_cancel hij
    by_contra hne
    have h0 := congrFun hsingle i
    simp [hne] at h0
  have hw_not_mem : w ∉ Finset.univ.image f := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    have hsingle : Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) = 0 := by
      have hadd : w + Pi.single (M := fun _ ↦ ZMod 2) i 1 = w + 0 := hi.trans (add_zero w).symm
      exact add_left_cancel hadd
    have h0 := congrFun hsingle i
    simp at h0
  have hsub : insert w (Finset.univ.image f) ⊆ bSymbolBall 2 w 2 := by
    intro z hz
    rw [mem_bSymbolBall]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simp
    · rcases Finset.mem_image.mp hz' with ⟨i, -, rfl⟩
      have hcb := bSymbolDist_le_two_mul_hammingDist w (f i)
      have hH : hammingDist w (f i) = 1 := by
        rw [TauCeti.hammingDist_eq_hammingNorm_sub]
        have hsub_eq : w - f i = -Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) := by
          dsimp [f]
          abel
        rw [hsub_eq, TauCeti.hammingNorm_neg, hammingNorm_piSingle_one]
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hw_not_mem, Finset.card_image_of_injective _ hfinj,
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

private lemma optRedundancyPair_id5_ge_four :
    4 ≤ optRedundancyPair (ZMod 2) (id : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2)) 3 5 := by
  let f5 : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2) := id
  let r := optRedundancyPair (ZMod 2) f5 3 5
  obtain ⟨enc, henc⟩ : ∃ enc : (Fin 5 → ZMod 2) → (Fin (5 + r) → ZMod 2),
      IsFCSPCDP f5 3 5 enc := exists_isFCSPCDP_eq (F := ZMod 2) f5 3 5
  change 4 ≤ r
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5 → ZMod 2))
      (fun x ↦ bSymbolBall 2 (enc x) 2) := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rw [mem_bSymbolBall] at hzx hzy
    have h5 : 5 ≤ bSymbolDist 2 (enc x) (enc y) := henc.2.2 x y hxy
    have htri := bSymbolDist_triangle 2 (enc x) z (enc y)
    rw [bSymbolDist_comm 2 z (enc y)] at htri
    omega
  have hsub : (Finset.univ : Finset (Fin 5 → ZMod 2)).biUnion (fun x ↦ bSymbolBall 2 (enc x) 2) ⊆
      Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_pi] at hcard
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card] at hcard
  have hsum : 32 * (1 + (5 + r)) ≤
      ∑ x : Fin 5 → ZMod 2, (bSymbolBall 2 (enc x) 2).card := by
    calc 32 * (1 + (5 + r))
        = ∑ _x : Fin 5 → ZMod 2, (1 + (5 + r)) := by simp
      _ ≤ ∑ x : Fin 5 → ZMod 2, (bSymbolBall 2 (enc x) 2).card :=
          Finset.sum_le_sum fun x _ ↦ card_bSymbolBall_two_le (5 + r) (enc x)
  have hpack : 32 * (1 + (5 + r)) ≤ 2 ^ (5 + r) := hsum.trans hcard
  by_contra hlt
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with hr | hr | hr | hr <;> (rw [hr] at hpack; omega)

/-- Compiling counterexample to the unguarded statement of `cor:two-step-hamming` in
`arXiv:2609.10989v1`: at `F = ZMod 2`, `k = 5`, `n = 6`, `t_d = 1` (`d_d = 3`), `t_f = 2`
(`d_f = 5`), `M = 3 > 2`, `f = id`, and the systematic `[6, 5, 3]_p` single-parity-check code
`c x = ![x 0, x 1, x 2, x 3, x 4, x 0 + x 1 + x 2 + x 3 + x 4]`, we have
`(6 - 5) + minLengthHammingConst (ZMod 2) 3 (2 * (2 - 1) - 1) = 3` whereas
`4 ≤ optRedundancyPair (ZMod 2) id 3 5`. -/
theorem counterexample_cor_two_step_hamming :
    let f : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2) := id
    let c : (Fin 5 → ZMod 2) → (Fin (5 + 1) → ZMod 2) :=
      fun x ↦ ![x 0, x 1, x 2, x 3, x 4, x 0 + x 1 + x 2 + x 3 + x 4]
    let u : Fin 3 → (Fin 5 → ZMod 2) :=
      ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]]
    IsSystematicEncoding c ∧
      IsLinearMap (ZMod 2) c ∧
      minPairDist (Set.range c) = 2 * 1 + 1 ∧
      Function.Injective u ∧
      Fintype.card (ZMod 2) < 3 ∧
      (6 - 5) + minLengthHammingConst (ZMod 2) 3 (2 * (2 - 1) - 1) = 3 ∧
      4 ≤ optRedundancyPair (ZMod 2) f (2 * 1 + 1) (2 * 2 + 1) ∧
      ¬ (optRedundancyPair (ZMod 2) f (2 * 1 + 1) (2 * 2 + 1) ≤
        (6 - 5) + minLengthHammingConst (ZMod 2) 3 (2 * (2 - 1) - 1)) := by
  have hsys : IsSystematicEncoding spcCounterCode := fun x i ↦ by fin_cases i <;> rfl
  have hu_inj : Function.Injective
      (![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]] : Fin 3 → (Fin 5 → ZMod 2)) := by
    decide
  have hcard : Fintype.card (ZMod 2) < 3 := by decide
  have hrhs : (6 - 5) + minLengthHammingConst (ZMod 2) 3 (2 * (2 - 1) - 1) = 3 := by
    rw [show 2 * (2 - 1) - 1 = 1 by rfl, minLengthHammingConst_zmod2_three_one]
  have hlhs : 4 ≤ optRedundancyPair (ZMod 2)
      (id : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2)) (2 * 1 + 1) (2 * 2 + 1) :=
    optRedundancyPair_id5_ge_four
  refine ⟨hsys, spcCounterCode_isLinearMap, spcCounterCode_minPairDist, hu_inj, hcard, hrhs,
    hlhs, ?_⟩
  omega

end CodedDRMBounds

end Papers.arxiv_2609_10989
