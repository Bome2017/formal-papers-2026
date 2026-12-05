module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Raj Acharya, "H-integrable solutions
   to 2d dimensional canonical systems", arXiv:2609.13208, https://arxiv.org/abs/2609.13208.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13208.Defs

/-!
# Counterexamples Demonstrating Necessity of Omitted Hypotheses

Formalizes three counterexamples on genuine carriers demonstrating why the omitted hypotheses in
`arXiv:2609.13208` are mathematically necessary:

1. **Non-monotone inhomogeneous term in integral Grönwall (`gronwall_counterexample_nonmonotone`)**:
   on `[0, 1]`, with `u(t) = 1`, `α(t) = 1`, and Lipschitz (hence absolutely continuous)
   decreasing `v(t) = 1 - t`, the inequality `u(t) ≤ v(t) + ∫_0^t α(s) u(s) ds` holds for all
   `t ∈ [0, 1]`, yet `u(1) ≤ v(1) exp(∫_0^1 α(s) ds)` fails since `1 > 0`.
2. **Limit-point dimension bound without boundary-term vanishing
   (`not_isLimitPointAtTop_rankOneDiagH2`)**:
   for `d = 2` and `z = i`, the constant rank-one trace-normed Hamiltonian
   `H(t) = diag(1, 0, 0, 0)` has fundamental matrix `Y(t, i) = I - i t J H(0)`, giving
   `hIntegrableSubspace = {c ∈ ℂ⁴ : c(inl 0) = 0}` of dimension `3 > 2 = d`.
3. **Orthogonal-complement trajectory with zero $H$-energy (`isHIntegrable_solOfVec_cOrth`)**:
   for `d = 1` and `z = i`, the constant rank-one trace-normed Hamiltonian `H(t) = diag(1, 0)` is
   coercive on the rank-`1` subspace `S₁ = span{e_{inl 0}}`, yet the nonzero orthogonal initial
   vector `cOrth = e_{inr 0} ∈ S₁ᗮ` yields a constant trajectory with zero $H$-energy.

## Main declarations

- `Papers.arxiv_2609_13208.gronwall_counterexample_nonmonotone`
- `Papers.arxiv_2609_13208.rankOneDiagH2`,
  `Papers.arxiv_2609_13208.isTraceNormedHamiltonian_rankOneDiagH2`,
  `Papers.arxiv_2609_13208.fundMatrix_rankOneDiagH2`,
  `Papers.arxiv_2609_13208.mem_hIntegrableSubspace_rankOneDiagH2_iff`,
  `Papers.arxiv_2609_13208.three_le_finrank_hIntegrableSubspace_rankOneDiagH2`,
  `Papers.arxiv_2609_13208.not_isLimitPointAtTop_rankOneDiagH2`
- `Papers.arxiv_2609_13208.rankOneDiagH1`, `Papers.arxiv_2609_13208.S1`,
  `Papers.arxiv_2609_13208.cOrth`,
  `Papers.arxiv_2609_13208.isTraceNormedHamiltonian_rankOneDiagH1`,
  `Papers.arxiv_2609_13208.finrank_S1_eq_one`,
  `Papers.arxiv_2609_13208.coercive_rankOneDiagH1_on_S1`,
  `Papers.arxiv_2609_13208.cOrth_mem_orthogonal_S1`, `Papers.arxiv_2609_13208.cOrth_ne_zero`,
  `Papers.arxiv_2609_13208.isHIntegrable_solOfVec_cOrth`,
  `Papers.arxiv_2609_13208.integral_hEnergyDensity_solOfVec_cOrth`

## Source correspondence

- `main.tex` (`arXiv:2609.13208`):
  - Lemma 2.1 (lines 112–122): `gronwall_counterexample_nonmonotone`.
  - Theorem 2.6 (lines 319–320): `rankOneDiagH2`, `isTraceNormedHamiltonian_rankOneDiagH2`,
    `fundMatrix_rankOneDiagH2`, `mem_hIntegrableSubspace_rankOneDiagH2_iff`,
    `three_le_finrank_hIntegrableSubspace_rankOneDiagH2`, `not_isLimitPointAtTop_rankOneDiagH2`.
  - Theorem 2.7 (lines 335–344): `rankOneDiagH1`, `S1`, `cOrth`,
    `isTraceNormedHamiltonian_rankOneDiagH1`, `finrank_S1_eq_one`,
    `coercive_rankOneDiagH1_on_S1`, `cOrth_mem_orthogonal_S1`, `cOrth_ne_zero`,
    `isHIntegrable_solOfVec_cOrth`, `integral_hEnergyDensity_solOfVec_cOrth`.

## Formalization Notes

- Demonstrates the three statement discrepancies documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_13208

open Filter MeasureTheory Set Submodule
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### Counterexample 1: Integral Grönwall Without Monotonicity of `v` -/

section GronwallCounterexample

/-- **Counterexample to unamended integral Grönwall inequality**: on `[0, 1]`, with constant
functions `u(t) = 1` and `α(t) = 1`, and Lipschitz (hence absolutely continuous) non-monotone
inhomogeneous term `v(t) = 1 - t`, the integral inequality `u(t) ≤ v(t) + ∫_0^t α(s) u(s) ds`
holds for all `t ∈ [0, 1]`, whereas `u(1) ≤ v(1) exp(∫_0^1 α(s) ds)` fails (`1 > 0`). -/
theorem gronwall_counterexample_nonmonotone :
    let u : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ → ℝ := fun t ↦ 1 - t
    ContinuousOn u (Icc 0 1) ∧
    IntegrableOn α (Icc 0 1) ∧
    (∀ t ∈ Icc 0 1, 0 ≤ α t) ∧
    LipschitzWith 1 v ∧
    (∀ t ∈ Icc 0 1, u t ≤ v t + ∫ s in (0 : ℝ)..t, α s * u s) ∧
    ¬ (u 1 ≤ v 1 * Real.exp (∫ s in (0 : ℝ)..1, α s)) := by
  dsimp only
  refine ⟨continuousOn_const, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ zero_le_one, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hsub : (1 - x) - (1 - y) = -(x - y) := by ring
    rw [hsub, abs_neg]
  · intro t _
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · norm_num

end GronwallCounterexample

/-! ### Counterexample 2: Rank-1 Trace-Normed Hamiltonian in $d = 2$ -/

section LimitPointCounterexample

/-- Constant rank-one trace-normed Hamiltonian `diag(1, 0, 0, 0)` on `ℂ² ⊕ ℂ²` (`d = 2`). -/
@[expose] def rankOneDiagH2 : ℝ → Mat2d 2 :=
  fun _ ↦ Matrix.diagonal (Sum.elim ![1, 0] ![0, 0])

/-- Unfolding lemma for `rankOneDiagH2`. -/
theorem rankOneDiagH2_def (t : ℝ) :
    rankOneDiagH2 t = Matrix.diagonal (Sum.elim ![1, 0] ![0, 0]) := rfl

private lemma rankOneDiagH2_posSemidef (t : ℝ) : (rankOneDiagH2 t).PosSemidef := by
  rw [rankOneDiagH2_def]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  rcases i with i | i <;> fin_cases i <;> simp

private lemma rankOneDiagH2_trace (t : ℝ) : (rankOneDiagH2 t).trace = 1 := by
  simp [rankOneDiagH2_def, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `rankOneDiagH2` is a trace-normed Hamiltonian on `[0, ∞)`. -/
theorem isTraceNormedHamiltonian_rankOneDiagH2 : IsTraceNormedHamiltonian rankOneDiagH2 where
  aeStronglyMeasurable := aestronglyMeasurable_const
  integrableOn_Icc _ := integrableOn_const (hs := measure_Icc_lt_top.ne)
  ae_posSemidef := ae_of_all _ rankOneDiagH2_posSemidef
  ae_trace_eq_one := ae_of_all _ rankOneDiagH2_trace

private lemma rankOneDiagH2_mul_J_mul :
    rankOneDiagH2 0 * (J 2 * rankOneDiagH2 0) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [rankOneDiagH2_def, J_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks]

private lemma J_mul_rankOneDiagH2_sq :
    (J 2 * rankOneDiagH2 0) * (J 2 * rankOneDiagH2 0) = 0 := by
  rw [Matrix.mul_assoc, rankOneDiagH2_mul_J_mul, Matrix.mul_zero]

private lemma isFundamentalMatrix_rankOneDiagH2 :
    IsFundamentalMatrix rankOneDiagH2 Complex.I
      (fun t ↦ 1 - (Complex.I * (t : ℂ)) • (J 2 * rankOneDiagH2 0)) := by
  refine ⟨?_, by simp, ?_⟩
  · exact continuousOn_const.sub
      ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).continuousOn
  · intro t _
    have h_integrand : ∀ s : ℝ,
        (-Complex.I • (J 2 * rankOneDiagH2 s)) *
          (1 - (Complex.I * (s : ℂ)) • (J 2 * rankOneDiagH2 0)) =
        -Complex.I • (J 2 * rankOneDiagH2 0) := by
      intro s
      have hs : rankOneDiagH2 s = rankOneDiagH2 0 := rfl
      rw [hs, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        J_mul_rankOneDiagH2_sq, smul_zero, smul_zero, sub_zero]
    simp_rw [h_integrand]
    rw [intervalIntegral.integral_const, sub_zero,
      ← IsScalarTower.algebraMap_smul ℂ t (-Complex.I • (J 2 * rankOneDiagH2 0)), smul_smul,
      sub_eq_add_neg, ← neg_smul]
    congr 2
    change -(Complex.I * (t : ℂ)) = (t : ℂ) * -Complex.I
    ring

/-- Explicit fundamental matrix `Y(t, i) = I - i t J H(0)` of `rankOneDiagH2` for `t ≥ 0`. -/
theorem fundMatrix_rankOneDiagH2 {t : ℝ} (ht : 0 ≤ t) :
    fundMatrix isTraceNormedHamiltonian_rankOneDiagH2 Complex.I t =
      1 - (Complex.I * (t : ℂ)) • (J 2 * rankOneDiagH2 0) :=
  (eqOn_fundMatrix isTraceNormedHamiltonian_rankOneDiagH2 Complex.I
    isFundamentalMatrix_rankOneDiagH2 ht).symm

private lemma toEuclideanLin_rankOneDiagH2_apply (t : ℝ) (c : StateSpace 2) :
    Matrix.toEuclideanLin (rankOneDiagH2 t) c =
      EuclideanSpace.single (Sum.inl 0) (c (Sum.inl 0)) := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, rankOneDiagH2_def]

private lemma hEnergyDensity_rankOneDiagH2_eq (c : StateSpace 2) {t : ℝ} (ht : 0 ≤ t) :
    hEnergyDensity rankOneDiagH2
      (solOfVec isTraceNormedHamiltonian_rankOneDiagH2 Complex.I c) t =
    ‖c (Sum.inl 0)‖ ^ 2 := by
  rw [hEnergyDensity_apply, solOfVec_apply, fundMatrix_rankOneDiagH2 ht]
  have hHY : rankOneDiagH2 t * (1 - (Complex.I * (t : ℂ)) • (J 2 * rankOneDiagH2 0)) =
      rankOneDiagH2 0 := by
    have ht0 : rankOneDiagH2 t = rankOneDiagH2 0 := rfl
    rw [ht0, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, rankOneDiagH2_mul_J_mul,
      smul_zero, sub_zero]
  have hlin_eq : Matrix.toEuclideanLin (rankOneDiagH2 t)
      (Matrix.toEuclideanLin (1 - (Complex.I * (t : ℂ)) • (J 2 * rankOneDiagH2 0)) c) =
      Matrix.toEuclideanLin (rankOneDiagH2 0) c := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hHY]
  rw [hlin_eq, toEuclideanLin_rankOneDiagH2_apply 0 c, EuclideanSpace.inner_single_right]
  have h_row0 :
      Matrix.toEuclideanLin (1 - (Complex.I * (t : ℂ)) • (J 2 * rankOneDiagH2 0)) c (Sum.inl 0) =
      c (Sum.inl 0) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      rankOneDiagH2_def, J_def, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks]
  rw [h_row0, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- For `rankOneDiagH2` at `z = i`, an initial vector `c` yields an $H$-integrable solution if
and only if its `Sum.inl 0` coordinate vanishes. -/
theorem mem_hIntegrableSubspace_rankOneDiagH2_iff (c : StateSpace 2) :
    c ∈ hIntegrableSubspace isTraceNormedHamiltonian_rankOneDiagH2 Complex.I ↔
      c (Sum.inl 0) = 0 := by
  rw [mem_hIntegrableSubspace_iff, isHIntegrable_iff]
  have hcongr : EqOn
      (hEnergyDensity rankOneDiagH2
        (solOfVec isTraceNormedHamiltonian_rankOneDiagH2 Complex.I c))
      (fun _ : ℝ ↦ ‖c (Sum.inl 0)‖ ^ 2) (Ioi 0) :=
    fun t ht ↦ hEnergyDensity_rankOneDiagH2_eq c ht.le
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  constructor
  · intro hint
    by_contra hne
    have hpos : ‖c (Sum.inl 0)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rcases integrable_const_iff.mp hint with h0 | hlt
    · exact hpos h0
    · have htop := hlt.measure_univ_lt_top
      rw [Measure.restrict_apply_univ, Real.volume_Ioi] at htop
      exact lt_irrefl _ htop
  · intro h0
    simp [h0]

/-- The $H$-integrable subspace of `rankOneDiagH2` at `z = i` has dimension at least `3`
(containing the three linearly independent coordinate vectors `inl 1`, `inr 0`, `inr 1`). -/
theorem three_le_finrank_hIntegrableSubspace_rankOneDiagH2 :
    3 ≤ Module.finrank ℂ
      (hIntegrableSubspace isTraceNormedHamiltonian_rankOneDiagH2 Complex.I) := by
  let e : Fin 3 → StateSpace 2 :=
    ![EuclideanSpace.single (Sum.inl 1) 1,
      EuclideanSpace.single (Sum.inr 0) 1,
      EuclideanSpace.single (Sum.inr 1) 1]
  have he_mem : ∀ k : Fin 3,
      e k ∈ hIntegrableSubspace isTraceNormedHamiltonian_rankOneDiagH2 Complex.I := by
    intro k
    rw [mem_hIntegrableSubspace_rankOneDiagH2_iff]
    fin_cases k <;> simp [e]
  let v : Fin 3 → hIntegrableSubspace isTraceNormedHamiltonian_rankOneDiagH2 Complex.I :=
    fun k ↦ ⟨e k, he_mem k⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hg' : ∑ i : Fin 3, g i • e i = 0 := congr_arg Subtype.val hg
    fin_cases k
    · have h0 := congr_fun (congr_arg WithLp.ofLp hg') (Sum.inl 1)
      simpa [e, Fin.sum_univ_three] using h0
    · have h1 := congr_fun (congr_arg WithLp.ofLp hg') (Sum.inr 0)
      simpa [e, Fin.sum_univ_three] using h1
    · have h2 := congr_fun (congr_arg WithLp.ofLp hg') (Sum.inr 1)
      simpa [e, Fin.sum_univ_three] using h2
  simpa using hli.fintype_card_le_finrank

/-- `rankOneDiagH2` at `z = i` is not in the limit-point case (`dim S ≥ 3 > 2 = d`). -/
theorem not_isLimitPointAtTop_rankOneDiagH2 :
    ¬ IsLimitPointAtTop isTraceNormedHamiltonian_rankOneDiagH2 Complex.I := by
  rw [isLimitPointAtTop_iff]
  have h := three_le_finrank_hIntegrableSubspace_rankOneDiagH2
  omega

end LimitPointCounterexample

/-! ### Counterexample 3: Coercivity on a Rank-$d$ Subspace Without Definite System ($d = 1$) -/

section CoerciveSubspaceCounterexample

/-- Constant rank-one trace-normed Hamiltonian `diag(1, 0)` on `ℂ¹ ⊕ ℂ¹` (`d = 1`). -/
@[expose] def rankOneDiagH1 : ℝ → Mat2d 1 :=
  fun _ ↦ Matrix.diagonal (Sum.elim ![1] ![0])

/-- Unfolding lemma for `rankOneDiagH1`. -/
theorem rankOneDiagH1_def (t : ℝ) :
    rankOneDiagH1 t = Matrix.diagonal (Sum.elim ![1] ![0]) := rfl

/-- One-dimensional subspace spanned by `EuclideanSpace.single (Sum.inl 0) 1` in `StateSpace 1`. -/
@[expose] noncomputable def S1 : Submodule ℂ (StateSpace 1) :=
  Submodule.span ℂ {EuclideanSpace.single (Sum.inl 0) (1 : ℂ)}

/-- Unfolding lemma for `S1`. -/
theorem S1_def :
    S1 = Submodule.span ℂ {EuclideanSpace.single (Sum.inl 0) (1 : ℂ)} := rfl

/-- Unit vector `EuclideanSpace.single (Sum.inr 0) 1` orthogonal to `S1` in `StateSpace 1`. -/
@[expose] noncomputable def cOrth : StateSpace 1 :=
  EuclideanSpace.single (Sum.inr 0) (1 : ℂ)

/-- Unfolding lemma for `cOrth`. -/
theorem cOrth_def : cOrth = EuclideanSpace.single (Sum.inr 0) (1 : ℂ) := rfl

private lemma rankOneDiagH1_posSemidef (t : ℝ) : (rankOneDiagH1 t).PosSemidef := by
  rw [rankOneDiagH1_def]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  rcases i with i | i <;> fin_cases i <;> simp

private lemma rankOneDiagH1_trace (t : ℝ) : (rankOneDiagH1 t).trace = 1 := by
  simp [rankOneDiagH1_def, Fintype.sum_sum_type]

/-- `rankOneDiagH1` is a trace-normed Hamiltonian on `[0, ∞)`. -/
theorem isTraceNormedHamiltonian_rankOneDiagH1 : IsTraceNormedHamiltonian rankOneDiagH1 where
  aeStronglyMeasurable := aestronglyMeasurable_const
  integrableOn_Icc _ := integrableOn_const (hs := measure_Icc_lt_top.ne)
  ae_posSemidef := ae_of_all _ rankOneDiagH1_posSemidef
  ae_trace_eq_one := ae_of_all _ rankOneDiagH1_trace

/-- The subspace `S1` has complex dimension `1` (`= d`). -/
theorem finrank_S1_eq_one : Module.finrank ℂ S1 = 1 := by
  rw [S1_def]
  refine finrank_span_singleton ?_
  intro h0
  have h1 := congr_fun (congr_arg WithLp.ofLp h0) (Sum.inl 0)
  simp at h1

private lemma toEuclideanLin_rankOneDiagH1_single_inl (t : ℝ) :
    Matrix.toEuclideanLin (rankOneDiagH1 t) (EuclideanSpace.single (Sum.inl 0) (1 : ℂ)) =
      EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, rankOneDiagH1_def]

private lemma toEuclideanLin_rankOneDiagH1_single_inr (t : ℝ) :
    Matrix.toEuclideanLin (rankOneDiagH1 t) (EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) = 0 := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, rankOneDiagH1_def]

/-- `rankOneDiagH1` is uniformly coercive with constant `δ = 1` on `S1` for all `t : ℝ`. -/
theorem coercive_rankOneDiagH1_on_S1 :
    ∀ v ∈ S1, ∀ t : ℝ,
      (1 : ℝ) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Matrix.toEuclideanLin (rankOneDiagH1 t) v⟫_ℂ := by
  intro v hv t
  rw [S1_def, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨a, rfl⟩
  rw [map_smul, toEuclideanLin_rankOneDiagH1_single_inl, inner_self_eq_norm_sq, one_mul]

/-- The vector `cOrth` lies in the orthogonal complement `S1ᗮ`. -/
theorem cOrth_mem_orthogonal_S1 : cOrth ∈ S1ᗮ := by
  rw [S1_def, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [cOrth_def, EuclideanSpace.inner_single_left]

/-- The vector `cOrth` is nonzero. -/
theorem cOrth_ne_zero : cOrth ≠ 0 := by
  intro h0
  have h1 := congr_fun (congr_arg WithLp.ofLp h0) (Sum.inr 0)
  simp [cOrth_def] at h1

private lemma rankOneDiagH1_mul_J_mul :
    rankOneDiagH1 0 * (J 1 * rankOneDiagH1 0) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [rankOneDiagH1_def, J_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]

private lemma J_mul_rankOneDiagH1_sq :
    (J 1 * rankOneDiagH1 0) * (J 1 * rankOneDiagH1 0) = 0 := by
  rw [Matrix.mul_assoc, rankOneDiagH1_mul_J_mul, Matrix.mul_zero]

private lemma isFundamentalMatrix_rankOneDiagH1 :
    IsFundamentalMatrix rankOneDiagH1 Complex.I
      (fun t ↦ 1 - (Complex.I * (t : ℂ)) • (J 1 * rankOneDiagH1 0)) := by
  refine ⟨?_, by simp, ?_⟩
  · exact continuousOn_const.sub
      ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).continuousOn
  · intro t _
    have h_integrand : ∀ s : ℝ,
        (-Complex.I • (J 1 * rankOneDiagH1 s)) *
          (1 - (Complex.I * (s : ℂ)) • (J 1 * rankOneDiagH1 0)) =
        -Complex.I • (J 1 * rankOneDiagH1 0) := by
      intro s
      have hs : rankOneDiagH1 s = rankOneDiagH1 0 := rfl
      rw [hs, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        J_mul_rankOneDiagH1_sq, smul_zero, smul_zero, sub_zero]
    simp_rw [h_integrand]
    rw [intervalIntegral.integral_const, sub_zero,
      ← IsScalarTower.algebraMap_smul ℂ t (-Complex.I • (J 1 * rankOneDiagH1 0)), smul_smul,
      sub_eq_add_neg, ← neg_smul]
    congr 2
    change -(Complex.I * (t : ℂ)) = (t : ℂ) * -Complex.I
    ring

private lemma solOfVec_rankOneDiagH1_cOrth {t : ℝ} (ht : 0 ≤ t) :
    solOfVec isTraceNormedHamiltonian_rankOneDiagH1 Complex.I cOrth t = cOrth := by
  rw [solOfVec_apply,
    (eqOn_fundMatrix isTraceNormedHamiltonian_rankOneDiagH1 Complex.I
      isFundamentalMatrix_rankOneDiagH1 ht).symm]
  have h1 : Matrix.toEuclideanLin (rankOneDiagH1 0) cOrth = 0 := by
    simpa [cOrth_def] using toEuclideanLin_rankOneDiagH1_single_inr 0
  have hvec : rankOneDiagH1 0 *ᵥ cOrth.ofLp = 0 := by
    ext j
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congr_fun (congr_arg WithLp.ofLp h1) j
  ext i
  have hanni : ((J 1 * rankOneDiagH1 0) *ᵥ cOrth.ofLp) i = 0 := by
    rw [← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_zero, Pi.zero_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hanni]

private lemma hEnergyDensity_solOfVec_cOrth_eq {t : ℝ} (ht : 0 ≤ t) :
    hEnergyDensity rankOneDiagH1
      (solOfVec isTraceNormedHamiltonian_rankOneDiagH1 Complex.I cOrth) t = 0 := by
  rw [hEnergyDensity_apply, solOfVec_rankOneDiagH1_cOrth ht]
  have h0 : Matrix.toEuclideanLin (rankOneDiagH1 t) cOrth = 0 := by
    simpa [cOrth_def] using toEuclideanLin_rankOneDiagH1_single_inr t
  simp [h0]

/-- The canonical solution starting at the nonzero orthogonal vector `cOrth ∈ S1ᗮ` is
$H$-integrable on `(0, ∞)`. -/
theorem isHIntegrable_solOfVec_cOrth :
    IsHIntegrable rankOneDiagH1
      (solOfVec isTraceNormedHamiltonian_rankOneDiagH1 Complex.I cOrth) := by
  rw [isHIntegrable_iff]
  refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  exact (hEnergyDensity_solOfVec_cOrth_eq ht.le).symm

/-- The canonical solution starting at `cOrth ∈ S1ᗮ` has total $H$-energy equal to `0`
(rather than `+∞`). -/
theorem integral_hEnergyDensity_solOfVec_cOrth :
    ∫ t in Ioi (0 : ℝ),
      hEnergyDensity rankOneDiagH1
        (solOfVec isTraceNormedHamiltonian_rankOneDiagH1 Complex.I cOrth) t = 0 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hEnergyDensity_solOfVec_cOrth_eq ht.le)]
  simp

end CoerciveSubspaceCounterexample

end Papers.arxiv_2609_13208
