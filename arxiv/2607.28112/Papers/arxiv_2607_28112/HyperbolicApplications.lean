module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.CounterexampleMatrix
public import Papers.arxiv_2607_28112.HyperbolicSolvability

/-!
# Hyperbolic Local Solvability Applications and Weight-Matrix Criteria

Formalizes the remaining Section 4.3 applications of
`Theorem \ref{Thm12igeneral}` and `Proposition \ref{counterexample}` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- Gevrey local solvability corollary (`Convolvedweights.tex`, Section 4.3, Corollary after
  `Theorem \ref{Thm12igeneral}`),
- `HasMatrixRoumieuConvolveLittleO` (`\eqref{PDOmainrelationgenvarRoum}`),
  `HasMatrixBeurlingConvolveLittleO` (`\eqref{PDOmainrelationgenvarBeur}`), and
  `Theorem \ref{Thm12igeneral1}` `(i)` and `(ii)`,
- `Theorem \ref{Thm12igeneral3}` `(i)` (`\eqref{Thm12igeneral3equ}`) and `(ii)` for pairs of
  BMT weight functions,
- `Theorem \ref{Thm12igeneral2}` (`[W^{(ℓ)}, W^{(8ℓ)}]`-local solvability for a single BMT
  weight `ω`),
- Combination with `Proposition \ref{counterexample}` (`counterexample_local_solvability`) and
  concrete non-vacuous joint domain witnesses (`hyperbolic_joint_witness`,
  `thm12igeneral3_joint_witness`).

## Main declarations

- `Papers.arxiv_2607_28112.gevrey_local_solvability`: Gevrey corollary for `1 < s' < s`.
- `Papers.arxiv_2607_28112.HasMatrixRoumieuConvolveLittleO`,
  `Papers.arxiv_2607_28112.HasMatrixBeurlingConvolveLittleO`,
  `Papers.arxiv_2607_28112.thm12igeneral1_i`,
  `Papers.arxiv_2607_28112.thm12igeneral1_ii`: weight-matrix local solvability.
- `Papers.arxiv_2607_28112.thm12igeneral3_i_mp`, `Papers.arxiv_2607_28112.thm12igeneral3_i`,
  `Papers.arxiv_2607_28112.thm12igeneral3_ii_of_matrixLittleO`,
  `Papers.arxiv_2607_28112.thm12igeneral3_ii`: BMT convolution equivalence & solvability.
- `Papers.arxiv_2607_28112.seqLittleO1D_bmtMatrixWeight_gevrey`,
  `Papers.arxiv_2607_28112.thm12igeneral2`: `[W^{(ℓ)}, W^{(8ℓ)}]`-local solvability.
- `Papers.arxiv_2607_28112.counterexample_local_solvability`,
  `Papers.arxiv_2607_28112.hyperbolic_joint_witness`,
  `Papers.arxiv_2607_28112.thm12igeneral3_joint_witness`: counterexample solvability & witnesses.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.3
  (Corollary after `Theorem \ref{Thm12igeneral}`, `\eqref{PDOmainrelationgenvarRoum}`,
  `\eqref{PDOmainrelationgenvarBeur}`, `Theorem \ref{Thm12igeneral1}`,
  `Theorem \ref{Thm12igeneral3}`, `Theorem \ref{Thm12igeneral2}`, and
  `Proposition \ref{counterexample}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Real Set TopologicalSpace
open scoped Topology

noncomputable section HyperbolicApplicationsImpl

/-! ### Part 1: Gevrey Corollary -/

/-- Gevrey Corollary (`Convolvedweights.tex`, Section 4.3, after `Theorem \ref{Thm12igeneral}`):
`hyperbolicPDO U a b p q k` is `[G^{s'}, G^{s'}]`-locally solvable (both Roumieu and Beurling) at
`(0, 0)` for any `1 < s' < s`. -/
theorem gevrey_local_solvability {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    {s' : ℝ} (hs' : 1 < s')
    (hss' : s' < ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))) :
    IsLocallySolvableRoumieu U 0 (gevreySeq s') (gevreySeq s') (hyperbolicPDO U a b p q k) ∧
      IsLocallySolvableBeurling U 0 (gevreySeq s') (gevreySeq s') (hyperbolicPDO U a b p q k) := by
  let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
  have hs'_pos : 0 < s' := lt_trans zero_lt_one hs'
  have hs : 0 < s := lt_trans hs'_pos hss'
  have hlc' := isLCSeq_iff.mp (isLCSeq_gevreySeq hs'_pos)
  have hgs'_w : IsWeightSeq1D (gevreySeq s') := hlc'.2.2
  have hgs_w : IsWeightSeq1D (gevreySeq s) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hs)).2.2
  have hgs'_pos : IsPosSeq1D (gevreySeq s') := (isWeightSeq1D_iff.mp hgs'_w).1
  have hgs'_nq : IsNonQuasianalytic1D (gevreySeq s') :=
    isNonQuasianalytic1D_gevreySeq_iff.mpr hs'
  have hmg : HasMixedModGrowth1D (gevreySeq s') (gevreySeq s') :=
    hasModGrowth1D_def (gevreySeq s') ▸ hasModGrowth1D_gevreySeq hs'_pos
  have hdc : HasMixedDerivClosed1D (gevreySeq s') (gevreySeq s') :=
    hmg.hasMixedDerivClosed1D hgs'_pos
  have hassoc := pdoAssoc1D_of_hasMixedModGrowth1D hgs'_w hgs'_w hgs_w hmg
    (seqLittleO1D_gevreySeq hss')
  have hgR := (pdoGrowthRoumieu1D_iff_assoc_of_logConvex hlc'.1 hgs'_w hgs'_w hgs_w).mpr hassoc.1
  have hgB := (pdoGrowthBeurling1D_iff_assoc_of_logConvex hlc'.1 hgs'_w hgs'_w hgs_w).mpr hassoc.2
  exact ⟨(thm12igeneral_roumieu hU0 hlc'.1 hgs'_w hgs'_nq hgs'_w hgs'_pos hlc'.1 hgs'_pos hgs'_nq
      hdc hdc ha hb hp hpq hk hfrac hgR).1,
    (thm12igeneral_beurling hU0 hlc'.1 hgs'_w hgs'_nq hgs'_w hgs'_pos hlc'.1 hgs'_pos hgs'_nq
      hdc hdc ha hb hp hpq hk hfrac hgB).1⟩

/-! ### Part 2: Weight-Matrix Solvability (`Theorem \ref{Thm12igeneral1}`) -/

/-- Roumieu matrix-convolution little-o relation `\eqref{PDOmainrelationgenvarRoum}`:
`∀ ι > 0, ∃ ι₁ > 0, M^{(ι)} ◁ N^{(ι₁)} ⋆ L`. -/
def HasMatrixRoumieuConvolveLittleO (M N : ℝ → ℕ → ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ), SeqLittleO1D (M ι) (convolveSeq1D (N ι₁) L)

theorem hasMatrixRoumieuConvolveLittleO_def (M N : ℝ → ℕ → ℝ) (L : ℕ → ℝ) :
    HasMatrixRoumieuConvolveLittleO M N L =
      (∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ), SeqLittleO1D (M ι) (convolveSeq1D (N ι₁) L)) := by rfl

@[simp, grind =]
theorem hasMatrixRoumieuConvolveLittleO_iff {M N : ℝ → ℕ → ℝ} {L : ℕ → ℝ} :
    HasMatrixRoumieuConvolveLittleO M N L ↔
      ∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ), SeqLittleO1D (M ι) (convolveSeq1D (N ι₁) L) := Iff.rfl

/-- Beurling matrix-convolution little-o relation `\eqref{PDOmainrelationgenvarBeur}`:
`∀ ι > 0, ∃ ι₁ > 0, M^{(ι₁)} ◁ N^{(ι)} ⋆ L`. -/
def HasMatrixBeurlingConvolveLittleO (M N : ℝ → ℕ → ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ), SeqLittleO1D (M ι₁) (convolveSeq1D (N ι) L)

theorem hasMatrixBeurlingConvolveLittleO_def (M N : ℝ → ℕ → ℝ) (L : ℕ → ℝ) :
    HasMatrixBeurlingConvolveLittleO M N L =
      (∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ), SeqLittleO1D (M ι₁) (convolveSeq1D (N ι) L)) := by rfl

@[simp, grind =]
theorem hasMatrixBeurlingConvolveLittleO_iff {M N : ℝ → ℕ → ℝ} {L : ℕ → ℝ} :
    HasMatrixBeurlingConvolveLittleO M N L ↔
      ∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ), SeqLittleO1D (M ι₁) (convolveSeq1D (N ι) L) := Iff.rfl

/-- `Theorem \ref{Thm12igeneral1}` `(i)`: under `\eqref{PDOmainrelationgenvarRoum}` with
`L = G^s`, standard log-convex non-quasianalytic matrices `M, L`, standard log-convex matrices
`N, Q`, and the mixed `(·, ·)_{dc}` conditions, for every `ι > 0` there exists `ι₁ > 0` such
that `hyperbolicPDO U a b p q k` is `[M^{(ι)}, L^{(ι₁)}]`-locally solvable at `(0, 0)`. -/
theorem thm12igeneral1_i {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {M N Q L : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hMnq : IsNonQuasianalyticMatrix1D M)
    (hN : IsStdLCMatrix N) (hQ : IsStdLCMatrix Q) (hL : IsStdLCMatrix L)
    (hLnq : IsNonQuasianalyticMatrix1D L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    (hmat : HasMatrixRoumieuConvolveLittleO M N
      (gevreySeq (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1)))))
    (hdc : ∀ ι > (0 : ℝ), ∀ ι₁ > (0 : ℝ), ∃ ι₂ > (0 : ℝ), ∃ ι₃ > (0 : ℝ),
      HasMixedDerivClosed1D (N ι) (Q ι₂) ∧ HasMixedDerivClosed1D (Q ι₁) (L ι₃)) :
    ∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ),
      IsLocallySolvableRoumieu U 0 (M ι) (L ι₁) (hyperbolicPDO U a b p q k) ∧
        IsLocallySolvableBeurling U 0 (M ι) (L ι₁) (hyperbolicPDO U a b p q k) := by
  intro ι hι
  let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
  obtain ⟨ι', hι', hlo⟩ := hasMatrixRoumieuConvolveLittleO_iff.mp hmat ι hι
  obtain ⟨ι₂, hι₂, _, _, hdc1, _⟩ := hdc ι' hι' 1 zero_lt_one
  obtain ⟨_, _, ι₃, hι₃, _, hdc2⟩ := hdc ι' hι' ι₂ hι₂
  have hM_lc := isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hM).2 ι hι)
  have hMnq_i := (isNonQuasianalyticMatrix1D_iff.mp hMnq).2 ι hι
  have hN_lc := isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hN).2 ι' hι')
  have hQ_p := (isWeightSeq1D_iff.mp (hQ.isWeightSeq1D hι₂)).1
  have hL_lc := isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hL).2 ι₃ hι₃)
  have hL_p := (isWeightSeq1D_iff.mp hL_lc.2.2).1
  have hLnq_i := (isNonQuasianalyticMatrix1D_iff.mp hLnq).2 ι₃ hι₃
  have hg := pdoGrowth1D_of_seqLittleO1D hlo (isWeightSeq1D_iff.mp hN_lc.2.2).1
    (isPosSeq1D_iff.mpr (gevreySeq_pos s))
  exact ⟨ι₃, hι₃,
    (thm12igeneral_roumieu hU0 hM_lc.1 hM_lc.2.2 hMnq_i hN_lc.2.2 hQ_p hL_lc.1 hL_p hLnq_i
      hdc1 hdc2 ha hb hp hpq hk hfrac hg.1).1,
    (thm12igeneral_beurling hU0 hM_lc.1 hM_lc.2.2 hMnq_i hN_lc.2.2 hQ_p hL_lc.1 hL_p hLnq_i
      hdc1 hdc2 ha hb hp hpq hk hfrac hg.2).1⟩

/-- `Theorem \ref{Thm12igeneral1}` `(ii)`: under `\eqref{PDOmainrelationgenvarBeur}` with
`L = G^s`, standard log-convex non-quasianalytic matrices `M, L`, standard log-convex matrices
`N, Q`, and the mixed `(·, ·)_{dc}` conditions, for every `ι > 0` there exists `ι₁ > 0` such
that `hyperbolicPDO U a b p q k` is `[M^{(ι₁)}, L^{(ι)}]`-locally solvable at `(0, 0)`. -/
theorem thm12igeneral1_ii {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {M N Q L : ℝ → ℕ → ℝ} (hM : IsStdLCMatrix M) (hMnq : IsNonQuasianalyticMatrix1D M)
    (hN : IsStdLCMatrix N) (hQ : IsStdLCMatrix Q) (hL : IsStdLCMatrix L)
    (hLnq : IsNonQuasianalyticMatrix1D L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    (hmat : HasMatrixBeurlingConvolveLittleO M N
      (gevreySeq (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1)))))
    (hdc : ∀ ι > (0 : ℝ), ∀ ι₁ > (0 : ℝ), ∃ ι₂ > (0 : ℝ), ∃ ι₃ > (0 : ℝ),
      HasMixedDerivClosed1D (N ι₃) (Q ι₁) ∧ HasMixedDerivClosed1D (Q ι₂) (L ι)) :
    ∀ ι > (0 : ℝ), ∃ ι₁ > (0 : ℝ),
      IsLocallySolvableRoumieu U 0 (M ι₁) (L ι) (hyperbolicPDO U a b p q k) ∧
        IsLocallySolvableBeurling U 0 (M ι₁) (L ι) (hyperbolicPDO U a b p q k) := by
  intro ι hι
  let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
  obtain ⟨ι₂, hι₂, _, _, _, hdc2⟩ := hdc ι hι 1 zero_lt_one
  obtain ⟨_, _, ι₃, hι₃, hdc1, _⟩ := hdc ι hι ι₂ hι₂
  obtain ⟨ι₁, hι₁, hlo⟩ := hasMatrixBeurlingConvolveLittleO_iff.mp hmat ι₃ hι₃
  have hM_lc := isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hM).2 ι₁ hι₁)
  have hMnq_i := (isNonQuasianalyticMatrix1D_iff.mp hMnq).2 ι₁ hι₁
  have hN_lc := isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hN).2 ι₃ hι₃)
  have hQ_p := (isWeightSeq1D_iff.mp (hQ.isWeightSeq1D hι₂)).1
  have hL_lc := isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hL).2 ι hι)
  have hL_p := (isWeightSeq1D_iff.mp hL_lc.2.2).1
  have hLnq_i := (isNonQuasianalyticMatrix1D_iff.mp hLnq).2 ι hι
  have hg := pdoGrowth1D_of_seqLittleO1D hlo (isWeightSeq1D_iff.mp hN_lc.2.2).1
    (isPosSeq1D_iff.mpr (gevreySeq_pos s))
  exact ⟨ι₁, hι₁,
    (thm12igeneral_roumieu hU0 hM_lc.1 hM_lc.2.2 hMnq_i hN_lc.2.2 hQ_p hL_lc.1 hL_p hLnq_i
      hdc1 hdc2 ha hb hp hpq hk hfrac hg.1).1,
    (thm12igeneral_beurling hU0 hM_lc.1 hM_lc.2.2 hMnq_i hN_lc.2.2 hQ_p hL_lc.1 hL_p hLnq_i
      hdc1 hdc2 ha hb hp hpq hk hfrac hg.2).1⟩

/-! ### Part 3: BMT Weight Function Equivalence & Solvability (`Theorem \ref{Thm12igeneral3}`) -/

private lemma gevreyWeightFun_nonneg {α t : ℝ} : 0 ≤ gevreyWeightFun α t := by
  by_cases ht : t ≤ 0
  · rw [gevreyWeightFun_of_nonpos ht]
  · push Not at ht
    rw [gevreyWeightFun_of_pos ht]
    exact Real.rpow_nonneg ht.le _

private lemma gevreyWeightFun_monoOn {α : ℝ} (hα : 0 < α) :
    MonotoneOn (gevreyWeightFun α) (Ici 0) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [gevreyWeightFun_of_nonpos le_rfl]
    exact gevreyWeightFun_nonneg
  · rw [gevreyWeightFun_of_pos hx_pos, gevreyWeightFun_of_pos (lt_of_lt_of_le hx_pos hxy)]
    exact Real.rpow_le_rpow hx_pos.le hxy (one_div_pos.mpr hα).le

private lemma hasOmega1_gevreyWeightFun {α : ℝ} (hα : 0 < α) : HasOmega1 (gevreyWeightFun α) := by
  refine hasOmega1_iff.mpr ⟨(2 : ℝ) ^ ((1 : ℝ) / α),
    Real.one_le_rpow (by norm_num) (one_div_pos.mpr hα).le, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | htp
  · rw [mul_zero, gevreyWeightFun_of_nonpos le_rfl]; positivity
  · rw [gevreyWeightFun_of_pos (mul_pos zero_lt_two htp), gevreyWeightFun_of_pos htp,
      Real.mul_rpow zero_le_two htp.le]
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (one_div_pos.mpr hα).le]

private lemma weightFunLittleO_of_le_of_le {σ₁ σ₂ τ₁ τ₂ : ℝ → ℝ}
    (h1 : WeightFunLe σ₂ σ₁) (h2 : WeightFunLe τ₁ τ₂)
    (hσ1 : ∀ᶠ t in atTop, 0 < σ₁ t) (hσ2 : ∀ᶠ t in atTop, 0 < σ₂ t)
    (hτ2 : ∀ᶠ t in atTop, 0 ≤ τ₂ t) (hlo : WeightFunLittleO σ₁ τ₁) :
    WeightFunLittleO σ₂ τ₂ := by
  rcases weightFunLe_iff.mp h1 with ⟨C₁, hC₁, hev₁⟩
  rcases weightFunLe_iff.mp h2 with ⟨C₂, hC₂, hev₂⟩
  have hC₁p : 0 < C₁ := by linarith
  have hC₂p : 0 < C₂ := by linarith
  rw [weightFunLittleO_iff] at hlo ⊢
  refine squeeze_zero' ?_ ?_ (by simpa using hlo.const_mul (C₂ * C₁))
  · filter_upwards [hσ2, hτ2] with t hσt hτt
    exact div_nonneg hτt hσt.le
  · filter_upwards [hσ1, hσ2, hτ2, hev₁, hev₂] with t hσ1t hσ2t hτ2t hs12 ht12
    have hdiv : τ₂ t / σ₂ t ≤ C₂ * τ₁ t / (σ₁ t / C₁) := by
      refine div_le_div₀ (hτ2t.trans ht12) ht12 (div_pos hσ1t hC₁p) ?_
      exact (div_le_iff₀ hC₁p).mpr (by linarith)
    calc τ₂ t / σ₂ t ≤ C₂ * τ₁ t / (σ₁ t / C₁) := hdiv
      _ = C₂ * C₁ * (τ₁ t / σ₁ t) := by field_simp [hσ1t.ne', hC₁p.ne']

/-- Forward implication of `Theorem \ref{Thm12igeneral3}` `(i)` (`\eqref{Thm12igeneral3equ}`),
which holds without assuming `(ω₁)` on either `σ` or `τ`. -/
theorem thm12igeneral3_i_mp {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    {α : ℝ} (hα : 0 < α)
    (hmat : MatrixLittleO1D (bmtMatrixWeight σ)
      (convolveMatrix1DConst (bmtMatrixWeight τ) (gevreySeq α))) :
    WeightFunLittleO σ (τ + gevreyWeightFun α) := by
  have hgs_w : IsWeightSeq1D (gevreySeq α) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hα)).2.2
  have hgs_top : Tendsto (assocFun1D (gevreySeq α)) atTop atTop := assocFun1D_tendsto_atTop hgs_w
  obtain ⟨A, hA, hgev_bd⟩ := (weightFunLe_iff_forall_nonneg
    (fun _ _ ↦ assocFun1D_nonneg _ _) hgs_top (gevreyWeightFun_monoOn hα)).mp
    (weightFunEquiv_iff.mp (weightFunEquiv_assocFun1D_gevreySeq hα)).1
  have hAp : 0 < A := by linarith
  have hσ_lc := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hσ zero_lt_one)
  refine (weightFunLittleO_iff_forall_pos (fun _ ht ↦ hσ.hasOmega0.nonneg ht)
    hσ.hasOmega0.tendsto_atTop
    (fun _ ht ↦ add_nonneg (hτ.hasOmega0.nonneg ht) gevreyWeightFun_nonneg)
    (hτ.hasOmega0.monotoneOn.add (gevreyWeightFun_monoOn hα))).mpr fun c hc ↦ ?_
  let ℓ : ℝ := c / 4
  have hℓ : 0 < ℓ := by positivity
  have hτ_w := isWeightSeq1D_bmtMatrixWeight hτ hℓ
  have hcomp1 := (seqLittleO1D_iff_assocFun1D_comp hσ_lc.1 hσ_lc.2.2
    (isWeightSeq1D_convolveSeq1D hτ_w hgs_w)).mp (by
      simpa [convolveMatrix1DConst_apply] using matrixLittleO1D_iff.mp hmat 1 zero_lt_one ℓ hℓ)
  obtain ⟨C₁, hC₁, hbd1⟩ := weightFunLittleOComp_iff.mp hcomp1 1 zero_lt_one
  obtain ⟨D₁, hD₁, hτ_add⟩ := le_bmtMatrixWeight_assocFun1D_add hτ hℓ
  let h : ℝ := (c / (2 * A)) ^ α
  have hh : 0 < h := Real.rpow_pos_of_pos (by positivity) α
  have hτ1_w := isWeightSeq1D_bmtMatrixWeight hτ zero_lt_one
  have hcomp2 := (seqLittleO1D_iff_assocFun1D_comp hσ_lc.1 hσ_lc.2.2
    (isWeightSeq1D_convolveSeq1D hτ1_w hgs_w)).mp (by
      simpa [convolveMatrix1DConst_apply] using
        matrixLittleO1D_iff.mp hmat 1 zero_lt_one 1 zero_lt_one)
  obtain ⟨C₂, hC₂, hbd2⟩ := weightFunLittleOComp_iff.mp hcomp2 h hh
  let C : ℝ := max 1 (((c / 2) * C₁ + D₁) + (c / 2) * (C₂ + 1))
  refine ⟨C, le_max_left _ _, fun t ht ↦ ?_⟩
  have hstep1 : τ t ≤ (c / 2) * σ t + ((c / 2) * C₁ + D₁) := by
    have ha1 := hbd1 t ht
    rw [assocFun1D_convolveSeq1D hτ_w hgs_w, one_mul] at ha1
    have ha2 : assocFun1D (bmtMatrixWeight τ ℓ) t ≤ σ t + C₁ := by
      have hσ1 := bmtMatrixWeight_assocFun1D_le hσ zero_lt_one ht
      have hgs_nn := assocFun1D_nonneg (gevreySeq α) t
      linarith
    have hm := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ 2 * ℓ)
    have hτt := hτ_add t ht
    have h2ℓ : 2 * ℓ = c / 2 := by dsimp only [ℓ]; ring
    rw [h2ℓ] at hm hτt
    linarith
  have hstep2 : gevreyWeightFun α t ≤ (c / 2) * σ t + (c / 2) * (C₂ + 1) := by
    rcases eq_or_lt_of_le ht with rfl | htp
    · rw [gevreyWeightFun_of_nonpos le_rfl]
      have hnn := mul_nonneg (by positivity : 0 ≤ c / 2) (hσ.hasOmega0.nonneg le_rfl)
      positivity
    · have ha1 := hbd2 (t / h) (div_pos htp hh).le
      rw [assocFun1D_convolveSeq1D hτ1_w hgs_w, mul_div_cancel₀ t hh.ne'] at ha1
      have ha2 : assocFun1D (gevreySeq α) (t / h) ≤ σ t + C₂ := by
        have hσ1 := bmtMatrixWeight_assocFun1D_le hσ zero_lt_one ht
        have hτ_nn := assocFun1D_nonneg (bmtMatrixWeight τ 1) (t / h)
        linarith
      have hgev_th := hgev_bd (t / h) (div_pos htp hh).le
      rw [gevreyWeightFun_of_pos (div_pos htp hh)] at hgev_th
      have hrpow : h ^ ((1 : ℝ) / α) = c / (2 * A) := by
        dsimp only [h]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one]
      have hpow_t : t ^ ((1 : ℝ) / α) = (c / (2 * A)) * (t / h) ^ ((1 : ℝ) / α) := by
        rw [Real.div_rpow htp.le hh.le, hrpow]
        field_simp [hAp.ne']
      have hmul := mul_le_mul_of_nonneg_left hgev_th (by positivity : 0 ≤ c / (2 * A))
      rw [← hpow_t] at hmul
      rw [gevreyWeightFun_of_pos htp]
      have hm2 : (c / (2 * A)) * (A * assocFun1D (gevreySeq α) (t / h) + A) ≤
          (c / 2) * σ t + (c / 2) * (C₂ + 1) := by
        calc (c / (2 * A)) * (A * assocFun1D (gevreySeq α) (t / h) + A)
            = (c / 2) * (assocFun1D (gevreySeq α) (t / h) + 1) := by field_simp [hAp.ne']
          _ ≤ (c / 2) * (σ t + C₂ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (c / 2) * σ t + (c / 2) * (C₂ + 1) := by ring
      exact hmul.trans hm2
  change τ t + gevreyWeightFun α t ≤ c * σ t + C
  linarith [le_max_right (1 : ℝ) (((c / 2) * C₁ + D₁) + (c / 2) * (C₂ + 1))]

/-- `Theorem \ref{Thm12igeneral3}` `(i)` (`\eqref{Thm12igeneral3equ}`):
`M_σ ◁ M_τ ⋆ G^α ↔ τ(t) + t^{1/α} = o(σ(t))` as `t → +∞` (generalizing the paper by dropping
the unused `(ω₁)` hypothesis on `σ`). -/
theorem thm12igeneral3_i {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    (hτ1 : HasOmega1 τ) {α : ℝ} (hα : 0 < α) :
    MatrixLittleO1D (bmtMatrixWeight σ)
        (convolveMatrix1DConst (bmtMatrixWeight τ) (gevreySeq α)) ↔
      WeightFunLittleO σ (τ + gevreyWeightFun α) := by
  refine ⟨thm12igeneral3_i_mp hσ hτ hα, fun hlo ↦ matrixLittleO1D_iff.mpr fun ℓ hℓ ℓ₁ hℓ₁ ↦ ?_⟩
  have hσ_lc := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hσ hℓ)
  have hτ_w := isWeightSeq1D_bmtMatrixWeight hτ hℓ₁
  have hgs_w : IsWeightSeq1D (gevreySeq α) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hα)).2.2
  have hng_w := isWeightSeq1D_convolveSeq1D hτ_w hgs_w
  rw [convolveMatrix1DConst_def]
  refine (seqLittleO1D_iff_assocFun1D_comp hσ_lc.1 hσ_lc.2.2 hng_w).mpr ?_
  have hadd_eq : assocFun1D (convolveSeq1D (bmtMatrixWeight τ ℓ₁) (gevreySeq α)) =
      assocFun1D (bmtMatrixWeight τ ℓ₁) + assocFun1D (gevreySeq α) :=
    funext fun t ↦ assocFun1D_convolveSeq1D hτ_w hgs_w t
  rw [hadd_eq]
  have hweq_σ := weightFunEquiv_bmtMatrixWeight_assocFun1D hσ hℓ
  have hweq_τ := weightFunEquiv_bmtMatrixWeight_assocFun1D hτ hℓ₁
  have hweq_g := weightFunEquiv_assocFun1D_gevreySeq hα
  have hτ_om1 : HasOmega1 (assocFun1D (bmtMatrixWeight τ ℓ₁)) :=
    hweq_τ.hasOmega1 (fun _ _ ↦ assocFun1D_nonneg _ _) (assocFun1D_monoOn_Ici hτ_w)
      hτ.hasOmega0.tendsto_atTop hτ1
  have hg_om1 : HasOmega1 (assocFun1D (gevreySeq α)) :=
    ((weightFunEquiv_normGevreyBMT_gevrey hα).trans hweq_g.symm).hasOmega1
      (fun _ _ ↦ assocFun1D_nonneg _ _) (assocFun1D_monoOn_Ici hgs_w)
      (isBMTWeight_normGevreyBMT hα).hasOmega0.tendsto_atTop (hasOmega1_normGevreyBMT hα)
  have hsum_om1 : HasOmega1 (assocFun1D (bmtMatrixWeight τ ℓ₁) + assocFun1D (gevreySeq α)) :=
    hτ_om1.add hg_om1 (fun _ _ ↦ assocFun1D_nonneg _ _) (fun _ _ ↦ assocFun1D_nonneg _ _)
  have hle_rhs : WeightFunLe (τ + gevreyWeightFun α)
      (assocFun1D (bmtMatrixWeight τ ℓ₁) + assocFun1D (gevreySeq α)) := by
    obtain ⟨C₁, hC₁, hev₁⟩ := weightFunLe_iff.mp (weightFunEquiv_iff.mp hweq_τ).1
    obtain ⟨C₂, hC₂, hev₂⟩ := weightFunLe_iff.mp (weightFunEquiv_iff.mp hweq_g.symm).1
    refine weightFunLe_iff.mpr ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _),
      (hev₁.and (hev₂.and (eventually_ge_atTop (0 : ℝ)))).mono fun t ⟨h1, h2, ht0⟩ ↦ ?_⟩
    simp only [Pi.add_apply]
    nlinarith [le_max_left C₁ C₂, le_max_right C₁ C₂, hτ.hasOmega0.nonneg ht0,
      (gevreyWeightFun_nonneg (α := α) (t := t))]
  have hlo_w : WeightFunLittleO (assocFun1D (bmtMatrixWeight σ ℓ))
      (assocFun1D (bmtMatrixWeight τ ℓ₁) + assocFun1D (gevreySeq α)) :=
    weightFunLittleO_of_le_of_le (weightFunEquiv_iff.mp hweq_σ).2 hle_rhs
      (hσ.hasOmega0.tendsto_atTop.eventually_gt_atTop 0)
      ((assocFun1D_tendsto_atTop hσ_lc.2.2).eventually_gt_atTop 0)
      (Eventually.of_forall fun t ↦ add_nonneg (assocFun1D_nonneg _ t) (assocFun1D_nonneg _ t))
      hlo
  exact weightFunLittleOComp_of_weightFunLittleO (fun _ _ ↦ assocFun1D_nonneg _ _)
    (assocFun1D_tendsto_atTop hσ_lc.2.2)
    ((assocFun1D_monoOn_Ici hτ_w).add (assocFun1D_monoOn_Ici hgs_w)) hsum_om1 hlo_w

/-- `Theorem \ref{Thm12igeneral3}` `(ii)` directly from `M_σ ◁ M_τ ⋆ G^s` for non-quasianalytic
BMT weights `σ, τ ∈ 𝒲₀` (without requiring `(ω₁)`). -/
theorem thm12igeneral3_ii_of_matrixLittleO {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ)
    (hσnq : HasOmegaNQ σ) (hτnq : HasOmegaNQ τ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    (hmat : MatrixLittleO1D (bmtMatrixWeight σ) (convolveMatrix1DConst (bmtMatrixWeight τ)
      (gevreySeq (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))))))
    {ℓ ℓ₁ : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : 0 < ℓ₁) :
    IsLocallySolvableRoumieu U 0 (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ₁)
        (hyperbolicPDO U a b p q k) ∧
      IsLocallySolvableBeurling U 0 (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ₁)
        (hyperbolicPDO U a b p q k) := by
  let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
  have hM_lc := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hσ hℓ)
  have hM_nq := (isNonQuasianalyticMatrix1D_iff.mp
    ((isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff hσ).mpr hσnq)).2 ℓ hℓ
  have hN := isWeightSeq1D_bmtMatrixWeight hτ (by positivity : 0 < ℓ₁ / 4)
  have hN1_p := isPosSeq1D_bmtMatrixWeight τ (ℓ₁ / 2)
  have hL_lc := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hτ hℓ₁)
  have hL_p := isPosSeq1D_bmtMatrixWeight τ ℓ₁
  have hL_nq := (isNonQuasianalyticMatrix1D_iff.mp
    ((isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff hτ).mpr hτnq)).2 ℓ₁ hℓ₁
  have hdc1 : HasMixedDerivClosed1D (bmtMatrixWeight τ (ℓ₁ / 4)) (bmtMatrixWeight τ (ℓ₁ / 2)) := by
    have hmg := hasMixedModGrowth1D_bmtMatrixWeight hτ (by positivity : 0 < ℓ₁ / 4)
    rw [show 2 * (ℓ₁ / 4) = ℓ₁ / 2 by ring] at hmg
    exact hmg.hasMixedDerivClosed1D hN1_p
  have hdc2 : HasMixedDerivClosed1D (bmtMatrixWeight τ (ℓ₁ / 2)) (bmtMatrixWeight τ ℓ₁) := by
    have hmg := hasMixedModGrowth1D_bmtMatrixWeight hτ (half_pos hℓ₁)
    rw [show 2 * (ℓ₁ / 2) = ℓ₁ by ring] at hmg
    exact hmg.hasMixedDerivClosed1D hL_p
  have hlo : SeqLittleO1D (bmtMatrixWeight σ ℓ)
      (convolveSeq1D (bmtMatrixWeight τ (ℓ₁ / 4)) (gevreySeq s)) := by
    simpa [convolveMatrix1DConst_apply] using
      matrixLittleO1D_iff.mp hmat ℓ hℓ (ℓ₁ / 4) (by positivity)
  have hg := pdoGrowth1D_of_seqLittleO1D hlo (isWeightSeq1D_iff.mp hN).1
    (isPosSeq1D_iff.mpr (gevreySeq_pos s))
  exact ⟨(thm12igeneral_roumieu hU0 hM_lc.1 hM_lc.2.2 hM_nq hN hN1_p hL_lc.1 hL_p hL_nq
      hdc1 hdc2 ha hb hp hpq hk hfrac hg.1).1,
    (thm12igeneral_beurling hU0 hM_lc.1 hM_lc.2.2 hM_nq hN hN1_p hL_lc.1 hL_p hL_nq
      hdc1 hdc2 ha hb hp hpq hk hfrac hg.2).1⟩

/-- `Theorem \ref{Thm12igeneral3}` `(ii)`: under `τ(t) + t^{1/s} = o(σ(t))`, `(ω₁)` on `τ`,
and non-quasianalyticity `(ω_nq)` on `σ` and `τ`, `hyperbolicPDO U a b p q k` is
`[S^{(ℓ)}, T^{(ℓ₁)}]`-locally solvable at `(0, 0)` for all `ℓ, ℓ₁ > 0` (generalizing the paper
by dropping unused `(ω₁)` on `σ`). -/
theorem thm12igeneral3_ii {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ)
    (hσnq : HasOmegaNQ σ) (hτnq : HasOmegaNQ τ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    (hlo : WeightFunLittleO σ
      (τ + gevreyWeightFun (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1)))))
    {ℓ ℓ₁ : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : 0 < ℓ₁) :
    IsLocallySolvableRoumieu U 0 (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ₁)
        (hyperbolicPDO U a b p q k) ∧
      IsLocallySolvableBeurling U 0 (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ₁)
        (hyperbolicPDO U a b p q k) := by
  have hs : 0 < ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1)) := by
    have := (oliaroPopivanov_lemma2_1 ha hb hp hpq hk hfrac).1; linarith
  exact thm12igeneral3_ii_of_matrixLittleO hU0 hσ hτ hσnq hτnq ha hb hp hpq hk hfrac
    ((thm12igeneral3_i hσ hτ hτ1 hs).mpr hlo) hℓ hℓ₁

/-! ### Part 4: Single BMT Weight with `(ℓ, 8ℓ)` Loss (`Theorem \ref{Thm12igeneral2}`) -/

/-- Auxiliary implication used in `Theorem \ref{Thm12igeneral2}`: for `ω ∈ 𝒲₀` and `s > 0`,
`t^{1/s} = o(ω(t))` implies `W^{(ℓ)} ◁ G^s` for every `ℓ > 0`. -/
theorem seqLittleO1D_bmtMatrixWeight_gevrey {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {s : ℝ}
    (hs : 0 < s) (hlo : WeightFunLittleO ω (gevreyWeightFun s)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    SeqLittleO1D (bmtMatrixWeight ω ℓ) (gevreySeq s) := by
  have hlc := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hω hℓ)
  have hgs_w : IsWeightSeq1D (gevreySeq s) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hs)).2.2
  have hweq_ω := weightFunEquiv_bmtMatrixWeight_assocFun1D hω hℓ
  have hweq_g := weightFunEquiv_assocFun1D_gevreySeq hs
  have hg_om1 : HasOmega1 (assocFun1D (gevreySeq s)) :=
    ((weightFunEquiv_normGevreyBMT_gevrey hs).trans hweq_g.symm).hasOmega1
      (fun _ _ ↦ assocFun1D_nonneg _ _) (assocFun1D_monoOn_Ici hgs_w)
      (isBMTWeight_normGevreyBMT hs).hasOmega0.tendsto_atTop (hasOmega1_normGevreyBMT hs)
  have hlo_assoc : WeightFunLittleO (assocFun1D (bmtMatrixWeight ω ℓ))
      (assocFun1D (gevreySeq s)) :=
    weightFunLittleO_of_le_of_le (weightFunEquiv_iff.mp hweq_ω).2
      (weightFunEquiv_iff.mp hweq_g.symm).1 (hω.hasOmega0.tendsto_atTop.eventually_gt_atTop 0)
      ((assocFun1D_tendsto_atTop hlc.2.2).eventually_gt_atTop 0)
      (Eventually.of_forall fun t ↦ assocFun1D_nonneg _ t) hlo
  exact (seqLittleO1D_iff_assocFun1D_comp hlc.1 hlc.2.2 hgs_w).mpr
    (weightFunLittleOComp_of_weightFunLittleO (fun _ _ ↦ assocFun1D_nonneg _ _)
      (assocFun1D_tendsto_atTop hlc.2.2) (assocFun1D_monoOn_Ici hgs_w) hg_om1 hlo_assoc)

/-- `Theorem \ref{Thm12igeneral2}`: for `ω ∈ 𝒲₀` satisfying `(ω_nq)` and `t^{1/s} = o(ω(t))` as
`t → +∞` (no `(ω₁)` required) and any `ℓ > 0`, `hyperbolicPDO U a b p q k` is
`[W^{(ℓ)}, W^{(8ℓ)}]`-locally solvable at `(0, 0)`. -/
theorem thm12igeneral2 {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hωnq : HasOmegaNQ ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ))
    (hlo : WeightFunLittleO ω
      (gevreyWeightFun (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1)))))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsLocallySolvableRoumieu U 0 (bmtMatrixWeight ω ℓ) (bmtMatrixWeight ω (8 * ℓ))
        (hyperbolicPDO U a b p q k) ∧
      IsLocallySolvableBeurling U 0 (bmtMatrixWeight ω ℓ) (bmtMatrixWeight ω (8 * ℓ))
        (hyperbolicPDO U a b p q k) := by
  let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
  have hs : 0 < s := by
    have := (oliaroPopivanov_lemma2_1 ha hb hp hpq hk hfrac).1; linarith
  have hM_lc := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hω hℓ)
  have hM_nq := (isNonQuasianalyticMatrix1D_iff.mp
    ((isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff hω).mpr hωnq)).2 ℓ hℓ
  have hN := isWeightSeq1D_bmtMatrixWeight hω (by positivity : 0 < 2 * ℓ)
  have hN1_p := isPosSeq1D_bmtMatrixWeight ω (4 * ℓ)
  have hL_lc := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hω (by positivity : 0 < 8 * ℓ))
  have hL_p := isPosSeq1D_bmtMatrixWeight ω (8 * ℓ)
  have hL_nq := (isNonQuasianalyticMatrix1D_iff.mp
    ((isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff hω).mpr hωnq)).2 (8 * ℓ) (by positivity)
  have hmg : HasMixedModGrowth1D (bmtMatrixWeight ω ℓ) (bmtMatrixWeight ω (2 * ℓ)) :=
    hasMixedModGrowth1D_bmtMatrixWeight hω hℓ
  have hdc1 : HasMixedDerivClosed1D (bmtMatrixWeight ω (2 * ℓ)) (bmtMatrixWeight ω (4 * ℓ)) := by
    have h1 := hasMixedModGrowth1D_bmtMatrixWeight hω (by positivity : 0 < 2 * ℓ)
    rw [show 2 * (2 * ℓ) = 4 * ℓ by ring] at h1
    exact h1.hasMixedDerivClosed1D hN1_p
  have hdc2 : HasMixedDerivClosed1D (bmtMatrixWeight ω (4 * ℓ)) (bmtMatrixWeight ω (8 * ℓ)) := by
    have h2 := hasMixedModGrowth1D_bmtMatrixWeight hω (by positivity : 0 < 4 * ℓ)
    rw [show 2 * (4 * ℓ) = 8 * ℓ by ring] at h2
    exact h2.hasMixedDerivClosed1D hL_p
  have hgs_w : IsWeightSeq1D (gevreySeq s) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hs)).2.2
  have hlo_N := seqLittleO1D_bmtMatrixWeight_gevrey hω hs hlo (by positivity : 0 < 2 * ℓ)
  have hassoc := pdoAssoc1D_of_hasMixedModGrowth1D hM_lc.2.2 hN hgs_w hmg hlo_N
  have hgR := (pdoGrowthRoumieu1D_iff_assoc_of_logConvex hM_lc.1 hM_lc.2.2 hN hgs_w).mpr hassoc.1
  have hgB := (pdoGrowthBeurling1D_iff_assoc_of_logConvex hM_lc.1 hM_lc.2.2 hN hgs_w).mpr hassoc.2
  exact ⟨(thm12igeneral_roumieu hU0 hM_lc.1 hM_lc.2.2 hM_nq hN hN1_p hL_lc.1 hL_p hL_nq
      hdc1 hdc2 ha hb hp hpq hk hfrac hgR).1,
    (thm12igeneral_beurling hU0 hM_lc.1 hM_lc.2.2 hM_nq hN hN1_p hL_lc.1 hL_p hL_nq
      hdc1 hdc2 ha hb hp hpq hk hfrac hgB).1⟩

/-! ### Part 5: `Proposition \ref{counterexample}` Solvability & Joint Non-Vacuity Witnesses -/

/-- Combination of `Proposition \ref{counterexample}` and `Theorem \ref{Thm12igeneral2}`:
for any admissible hyperbolic operator `hyperbolicPDO U a b p q k` with critical index
`s = (p - q) / (k * (p - 2q - 1)) > 1`, `counterMatrix s` (associated to `counterWeight s`) is a
non-constant, non-quasianalytic standard log-convex weight matrix satisfying `(W_{\{mg\}})` and
`(W_{(mg)})`, and `hyperbolicPDO U a b p q k` is `[counterMatrix s ℓ, counterMatrix s (8 * ℓ)]`-
locally solvable at `(0, 0)` for every `ℓ > 0`. -/
theorem counterexample_local_solvability {U : Opens (Fin 2 → ℝ)} (hU0 : (0 : Fin 2 → ℝ) ∈ U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p)
    (hk : 1 ≤ k) (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ)) :
    let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
    1 < s ∧ IsBMTWeight (counterWeight s) ∧ HasOmegaNQ (counterWeight s) ∧
      IsStdLCMatrix (counterMatrix s) ∧ IsNonQuasianalyticMatrix1D (counterMatrix s) ∧
      ¬ IsConstantMatrix1D (counterMatrix s) ∧
      WeightFunLittleO (counterWeight s) (gevreyWeightFun s) ∧
      MatrixLittleO1D (counterMatrix s) (constMatrix1D (gevreySeq s)) ∧
      HasMatrixRoumieuMG1D (counterMatrix s) ∧ HasMatrixBeurlingMG1D (counterMatrix s) ∧
      ∀ ℓ > (0 : ℝ),
        IsLocallySolvableRoumieu U 0 (counterMatrix s ℓ) (counterMatrix s (8 * ℓ))
            (hyperbolicPDO U a b p q k) ∧
          IsLocallySolvableBeurling U 0 (counterMatrix s ℓ) (counterMatrix s (8 * ℓ))
            (hyperbolicPDO U a b p q k) := by
  intro s
  have hs : 1 < s := (oliaroPopivanov_lemma2_1 ha hb hp hpq hk hfrac).1
  obtain ⟨hm_eq, _, hBMT, hnq, hstd, hmat_nq, hnot_const, hlo_w, _, hlo_c, hrmg, hbmg⟩ :=
    proposition_counterexample hs
  refine ⟨hs, hBMT, hnq, hstd, hmat_nq, hnot_const, hlo_w, hlo_c, hrmg, hbmg, fun ℓ hℓ ↦ ?_⟩
  rw [hm_eq]
  exact thm12igeneral2 hU0 hBMT hnq ha hb hp hpq hk hfrac hlo_w hℓ

/-- Intended-domain joint non-vacuity witness for `Proposition \ref{counterexample}` and
`Theorem \ref{Thm12igeneral2}` on `U = ⊤`, `a = 1`, `b = 1`, `p = 4`, `q = 0`, `k = 1`,
giving critical index `s = 4 / 3 > 1`. -/
theorem hyperbolic_joint_witness :
    let s : ℝ := (4 : ℝ) / 3
    IsBMTWeight (counterWeight s) ∧ HasOmegaNQ (counterWeight s) ∧
      IsStdLCMatrix (counterMatrix s) ∧ IsNonQuasianalyticMatrix1D (counterMatrix s) ∧
      ¬ IsConstantMatrix1D (counterMatrix s) ∧
      HasMatrixRoumieuMG1D (counterMatrix s) ∧ HasMatrixBeurlingMG1D (counterMatrix s) ∧
      ∀ ℓ > (0 : ℝ),
        IsLocallySolvableRoumieu (⊤ : Opens (Fin 2 → ℝ)) 0
            (counterMatrix s ℓ) (counterMatrix s (8 * ℓ)) (hyperbolicPDO ⊤ 1 1 4 0 1) ∧
          IsLocallySolvableBeurling (⊤ : Opens (Fin 2 → ℝ)) 0
            (counterMatrix s ℓ) (counterMatrix s (8 * ℓ)) (hyperbolicPDO ⊤ 1 1 4 0 1) := by
  have h := counterexample_local_solvability (U := (⊤ : Opens (Fin 2 → ℝ))) trivial
    zero_lt_one zero_lt_one (⟨2, rfl⟩ : Even 4) (by omega : 2 * 0 + 1 < 4) le_rfl
    (by norm_num : (((4 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) / (((4 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) <
      (1 : ℝ) / ((1 : ℕ) : ℝ))
  have hs_eq : (((4 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) /
      (((1 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1)) = (4 : ℝ) / 3 := by norm_num
  dsimp only at h
  rw [hs_eq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

private lemma normGevreyBMT_weightFunLittleO_rpow {α β : ℝ} (hα : 0 < α)
    (hlt : α < β) : WeightFunLittleO (normGevreyBMT α) (fun t : ℝ ↦ t ^ ((1 : ℝ) / β)) := by
  have hr1 : 0 < (1 : ℝ) / α := one_div_pos.mpr hα
  have hdiff : (1 : ℝ) / β - (1 : ℝ) / α < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt hα hlt)
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / α)) atTop atTop := tendsto_rpow_atTop hr1
  have ht0 : Tendsto (fun t : ℝ ↦ 2 * t ^ ((1 : ℝ) / β - (1 : ℝ) / α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < -((1 : ℝ) / β -
      (1 : ℝ) / α))).congr (fun t ↦ by simp) |>.const_mul 2
  rw [weightFunLittleO_iff]
  refine squeeze_zero' ?_ ?_ ht0
  · filter_upwards [eventually_gt_atTop (1 : ℝ), ht2.eventually_gt_atTop 2] with t ht ht2'
    rw [normGevreyBMT_of_one_lt ht]
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  · filter_upwards [eventually_gt_atTop (1 : ℝ), ht2.eventually_gt_atTop 2] with t ht ht2'
    have htp : 0 < t := lt_trans zero_lt_one ht
    rw [normGevreyBMT_of_one_lt ht]
    have hden : t ^ ((1 : ℝ) / α) / 2 ≤ t ^ ((1 : ℝ) / α) - 1 := by linarith
    have hle : t ^ ((1 : ℝ) / β) / (t ^ ((1 : ℝ) / α) - 1) ≤
        t ^ ((1 : ℝ) / β) / (t ^ ((1 : ℝ) / α) / 2) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg htp.le _) (by positivity) hden
    refine hle.trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc, ← Real.rpow_sub htp]

/-- Intended-domain joint non-vacuity witness for `Theorem \ref{Thm12igeneral3}` on `U = ⊤`,
`a = 1`, `b = 1`, `p = 4`, `q = 0`, `k = 1`, `s = 4 / 3`, with non-quasianalytic BMT weights
`σ = normGevreyBMT (6 / 5)` and `τ = normGevreyBMT (3 / 2)`. -/
theorem thm12igeneral3_joint_witness :
    let σ : ℝ → ℝ := normGevreyBMT ((6 : ℝ) / 5)
    let τ : ℝ → ℝ := normGevreyBMT ((3 : ℝ) / 2)
    IsBMTWeight σ ∧ HasOmega1 σ ∧ HasOmegaNQ σ ∧
      IsBMTWeight τ ∧ HasOmega1 τ ∧ HasOmegaNQ τ ∧
      WeightFunLittleO σ (τ + gevreyWeightFun ((4 : ℝ) / 3)) ∧
      MatrixLittleO1D (bmtMatrixWeight σ)
        (convolveMatrix1DConst (bmtMatrixWeight τ) (gevreySeq ((4 : ℝ) / 3))) ∧
      ∀ ℓ > (0 : ℝ), ∀ ℓ₁ > (0 : ℝ),
        IsLocallySolvableRoumieu (⊤ : Opens (Fin 2 → ℝ)) 0
            (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ₁) (hyperbolicPDO ⊤ 1 1 4 0 1) ∧
          IsLocallySolvableBeurling (⊤ : Opens (Fin 2 → ℝ)) 0
            (bmtMatrixWeight σ ℓ) (bmtMatrixWeight τ ℓ₁) (hyperbolicPDO ⊤ 1 1 4 0 1) := by
  intro σ τ
  have hσ_bmt := isBMTWeight_normGevreyBMT (by norm_num : (0 : ℝ) < 6 / 5)
  have hτ_bmt := isBMTWeight_normGevreyBMT (by norm_num : (0 : ℝ) < 3 / 2)
  have hσ1 := hasOmega1_normGevreyBMT (by norm_num : (0 : ℝ) < 6 / 5)
  have hτ1 := hasOmega1_normGevreyBMT (by norm_num : (0 : ℝ) < 3 / 2)
  have hσnq := (hasOmegaNQ_normGevreyBMT_iff (by norm_num : (0 : ℝ) < 6 / 5)).mpr (by norm_num)
  have hτnq := (hasOmegaNQ_normGevreyBMT_iff (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
  have hlo1 := normGevreyBMT_weightFunLittleO_rpow (by norm_num : (0 : ℝ) < 6 / 5)
    (by norm_num : (6 : ℝ) / 5 < 3 / 2)
  have hlo2 := normGevreyBMT_weightFunLittleO_rpow (by norm_num : (0 : ℝ) < 6 / 5)
    (by norm_num : (6 : ℝ) / 5 < 4 / 3)
  have hlo_sum : WeightFunLittleO σ (τ + gevreyWeightFun ((4 : ℝ) / 3)) := by
    rw [weightFunLittleO_iff] at hlo1 hlo2 ⊢
    refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using hlo1.add hlo2)
    · filter_upwards [hσ_bmt.hasOmega0.tendsto_atTop.eventually_gt_atTop 0,
        eventually_ge_atTop (0 : ℝ)] with t hσp ht0
      exact div_nonneg (add_nonneg (hτ_bmt.hasOmega0.nonneg ht0) gevreyWeightFun_nonneg) hσp.le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hτle : τ t ≤ t ^ ((1 : ℝ) / ((3 : ℝ) / 2)) := by
        dsimp only [τ]; rw [normGevreyBMT_of_one_lt ht]; linarith
      have hgle : gevreyWeightFun ((4 : ℝ) / 3) t = t ^ ((1 : ℝ) / ((4 : ℝ) / 3)) :=
        gevreyWeightFun_of_pos (lt_trans zero_lt_one ht)
      have hσp : 0 < σ t := by
        dsimp only [σ]; rw [normGevreyBMT_of_one_lt ht]
        linarith [Real.one_lt_rpow ht (by norm_num : (0 : ℝ) < 1 / ((6 : ℝ) / 5))]
      simp only [Pi.add_apply, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hσp.le
  have hmat := (thm12igeneral3_i hσ_bmt hτ_bmt hτ1 (by norm_num : (0 : ℝ) < 4 / 3)).mpr hlo_sum
  refine ⟨hσ_bmt, hσ1, hσnq, hτ_bmt, hτ1, hτnq, hlo_sum, hmat, fun ℓ hℓ ℓ₁ hℓ₁ ↦ ?_⟩
  have hs_eq : (((4 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) /
      (((1 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1)) = (4 : ℝ) / 3 := by norm_num
  exact thm12igeneral3_ii (U := (⊤ : Opens (Fin 2 → ℝ))) trivial hσ_bmt hτ_bmt hτ1 hσnq hτnq
    zero_lt_one zero_lt_one (⟨2, rfl⟩ : Even 4) (by omega : 2 * 0 + 1 < 4) le_rfl
    (by norm_num : (((4 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) / (((4 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) <
      (1 : ℝ) / ((1 : ℕ) : ℝ))
    (hs_eq.symm ▸ hlo_sum) hℓ hℓ₁

end HyperbolicApplicationsImpl

end Papers.arxiv_2607_28112
