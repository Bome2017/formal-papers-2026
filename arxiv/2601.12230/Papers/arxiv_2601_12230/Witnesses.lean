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
# Joint Non-Vacuity Witnesses for Theorems 1–4 (`arXiv:2601.12230v1`)

This module establishes explicit, genuinely quantum non-vacuity witnesses showing that all
hypotheses of Theorems 1–4 (`quantum_hypergraph_soft_covering`,
`quantum_channel_resolvability_for_fixed_type`, `quantum_channel_resolvability_general`, and
`quantum_channel_resolvability_iid`) are jointly satisfiable on a non-commuting pure-state qubit
classical-quantum channel $W : \{0, 1\} \to \mathbb{C}^{2 \times 2}$ sending
$0 \mapsto |0\rangle\langle 0|$ and $1 \mapsto |+\rangle\langle +|$, with strictly positive
Holevo information $I(p, W) > 0$ (and Holevo capacity $C(W) > 0$) and strictly non-trivial
trace-distance bounds $< 1$.

## Main declarations

- `Papers.arxiv_2601_12230.noncommQubitChannel`
- `Papers.arxiv_2601_12230.isCQChannel_noncommQubitChannel`
- `Papers.arxiv_2601_12230.noncommQubitChannel_not_commute`
- `Papers.arxiv_2601_12230.holevoInfo_noncommQubitChannel_pos`
- `Papers.arxiv_2601_12230.quantum_hypergraph_soft_covering_nonvacuity`
- `Papers.arxiv_2601_12230.quantum_channel_resolvability_for_fixed_type_nonvacuity`
- `Papers.arxiv_2601_12230.quantum_channel_resolvability_general_nonvacuity`
- `Papers.arxiv_2601_12230.quantum_channel_resolvability_iid_nonvacuity`
-/

public section

noncomputable section

open Matrix ProbabilityTheory
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_2601_12230

section QubitChannelWitness

/-- Canonical non-commuting pure-state qubit classical-quantum channel sending `0 ↦ |0⟩⟨0|` and
`1 ↦ |+⟩⟨+|` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def noncommQubitChannel : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of ![![1, 0], ![0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]]

theorem noncommQubitChannel_zero :
    noncommQubitChannel 0 = Matrix.of ![![1, 0], ![0, 0]] := by rfl

theorem noncommQubitChannel_one :
    noncommQubitChannel 1 = Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]] := by rfl

private lemma noncommQubitChannel_zero_eq_vecMulVec :
    noncommQubitChannel 0 = Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [noncommQubitChannel_zero, Matrix.vecMulVec_apply]

private lemma noncommQubitChannel_one_eq_vecMulVec :
    noncommQubitChannel 1 =
      (1 / 2 : ℝ) • Matrix.vecMulVec ![(1 : ℂ), 1] (star ![(1 : ℂ), 1]) := by
  rw [noncommQubitChannel_one]
  ext i j
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

/-- The channel output states `|0⟩⟨0|` and `|+⟩⟨+|` do not commute. -/
theorem noncommQubitChannel_not_commute :
    noncommQubitChannel 0 * noncommQubitChannel 1 ≠
      noncommQubitChannel 1 * noncommQubitChannel 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    noncommQubitChannel_zero, noncommQubitChannel_one] at h01
  norm_num at h01

/-- Both output states `|0⟩⟨0|` and `|+⟩⟨+|` are orthogonal rank-1 projectors. -/
theorem isStarProjection_noncommQubitChannel (x : Fin 2) :
    IsStarProjection (noncommQubitChannel x) := by
  have hpsd : (noncommQubitChannel x).PosSemidef := by
    fin_cases x
    · change (noncommQubitChannel 0).PosSemidef
      rw [noncommQubitChannel_zero_eq_vecMulVec]
      exact Matrix.posSemidef_vecMulVec_self_star _
    · change (noncommQubitChannel 1).PosSemidef
      rw [noncommQubitChannel_one_eq_vecMulVec]
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)
  refine { isIdempotentElem := ?_, isSelfAdjoint := hpsd.isHermitian.eq }
  fin_cases x
  · change noncommQubitChannel 0 * noncommQubitChannel 0 = noncommQubitChannel 0
    rw [noncommQubitChannel_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · change noncommQubitChannel 1 * noncommQubitChannel 1 = noncommQubitChannel 1
    rw [noncommQubitChannel_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `noncommQubitChannel` is a valid C-Q channel of qubit density matrices. -/
theorem isCQChannel_noncommQubitChannel : IsCQChannel noncommQubitChannel := by
  rw [isCQChannel_iff]
  intro x
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_of_isStarProjection (isStarProjection_noncommQubitChannel x), ?_⟩
  fin_cases x
  · change (noncommQubitChannel 0).trace = 1
    rw [noncommQubitChannel_zero]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · change (noncommQubitChannel 1).trace = 1
    rw [noncommQubitChannel_one]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num

private lemma vonNeumannEntropy_eq_zero_of_isStarProjection {d : Type*} [Fintype d] [DecidableEq d]
    {P : Matrix d d ℂ} (hP : IsStarProjection P) : P.vonNeumannEntropy = 0 := by
  have hH : P.IsHermitian := hP.isHermitian
  rw [hH.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have heig : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    let v := (hH.eigenvectorBasis i).ofLp
    have hv1 : star v ⬝ᵥ v = 1 := by
      have hn : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i]
        norm_num
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hn
    have hev : P *ᵥ v = (hH.eigenvalues i : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
    have hsq : P *ᵥ (P *ᵥ v) = P *ᵥ v := by
      rw [Matrix.mulVec_mulVec, hP.isIdempotentElem.eq]
    rw [hev, Matrix.mulVec_smul, hev, smul_smul] at hsq
    have hdot := congrArg (fun w : d → ℂ ↦ star v ⬝ᵥ w) hsq
    simp only [dotProduct_smul, hv1, smul_eq_mul, mul_one] at hdot
    have hreal : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
      exact_mod_cast hdot
    rcases mul_eq_zero.mp (by linarith : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0) with
      h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases heig with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For the uniform input distribution `fun _ : Fin 2 ↦ 1 / 2`, `noncommQubitChannel` has
strictly positive Holevo information `0 < holevoInfo p noncommQubitChannel`. -/
theorem holevoInfo_noncommQubitChannel_pos :
    0 < holevoInfo (fun _ : Fin 2 ↦ 1 / 2) noncommQubitChannel := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num [p], ?_⟩
    simp [p]
  have hcond0 : condVonNeumannEntropy noncommQubitChannel p = 0 := by
    rw [condVonNeumannEntropy_def]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [vonNeumannEntropy_eq_zero_of_isStarProjection (isStarProjection_noncommQubitChannel x),
      mul_zero]
  let ρ := channelOutput noncommQubitChannel p
  have hρ_dm : ρ.IsDensityMatrix := isDensityMatrix_channelOutput isCQChannel_noncommQubitChannel hp
  have hH := hρ_dm.isHermitian
  have hρ_not_idem : ρ * ρ ≠ ρ := by
    intro hid
    have h00 := congrFun (congrFun hid 0) 0
    have hρ00 : ρ 0 0 = 3 / 4 := by
      simp [ρ, channelOutput_def, Fin.sum_univ_two, p, noncommQubitChannel_zero,
        noncommQubitChannel_one, Complex.real_smul]
      norm_num
    have hρ01 : ρ 0 1 = 1 / 4 := by
      simp [ρ, channelOutput_def, Fin.sum_univ_two, p, noncommQubitChannel_zero,
        noncommQubitChannel_one, Complex.real_smul]
      norm_num
    have hρ10 : ρ 1 0 = 1 / 4 := by
      simp [ρ, channelOutput_def, Fin.sum_univ_two, p, noncommQubitChannel_zero,
        noncommQubitChannel_one, Complex.real_smul]
      norm_num
    have hmul00 : (ρ * ρ) 0 0 = 5 / 8 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hρ00, hρ01, hρ10]
      norm_num
    rw [hmul00, hρ00] at h00
    norm_num at h00
  have heig_bounds : ∀ i : Fin 2, 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ 1 := by
    intro i
    refine ⟨hρ_dm.posSemidef.eigenvalues_nonneg i, ?_⟩
    have htr := hρ_dm.re_trace
    rw [hH.trace_eq_sum_eigenvalues, map_sum] at htr
    simp only [RCLike.ofReal_re] at htr
    have hle := Finset.single_le_sum (fun j _ ↦ hρ_dm.posSemidef.eigenvalues_nonneg j)
      (Finset.mem_univ i)
    linarith
  have hex_strict : ∃ i : Fin 2, 0 < hH.eigenvalues i ∧ hH.eigenvalues i < 1 := by
    by_contra hnot
    push Not at hnot
    have h01 : ∀ i : Fin 2, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i ↦ by
      rcases (heig_bounds i).1.eq_or_lt with h0 | hpos
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm (heig_bounds i).2 (hnot i hpos))
    let U : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
    have hspec : ρ = U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    have hU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hsq : ρ * ρ = ρ := by
      conv_lhs => rw [hspec]
      calc (U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ)
          = U *
              (diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
                diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U *
              (diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
                diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one]
        _ = U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
              rcases h01 i with h0 | h1
              · simp [h0]
              · simp [h1]
            · simp [hij]
        _ = ρ := hspec.symm
    exact hρ_not_idem hsq
  obtain ⟨i₀, hi0_pos, hi0_lt1⟩ := hex_strict
  have hterm_pos : 0 < Real.negMulLog (hH.eigenvalues i₀) := by
    rw [Real.negMulLog_def]
    have hlog_neg : Real.log (hH.eigenvalues i₀) < 0 := Real.log_neg hi0_pos hi0_lt1
    nlinarith
  have hterm_nn : ∀ i : Fin 2, 0 ≤ Real.negMulLog (hH.eigenvalues i) := fun i ↦
    Real.negMulLog_nonneg (heig_bounds i).1 (heig_bounds i).2
  have hS_pos : 0 < ρ.vonNeumannEntropy := by
    rw [hH.vonNeumannEntropy_eq_sum_negMulLog]
    exact Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  rw [holevoInfo_def, hcond0, sub_zero]
  exact hS_pos

/-- `noncommQubitChannel` has strictly positive Holevo capacity
`0 < holevoCapacity noncommQubitChannel`. -/
theorem holevoCapacity_noncommQubitChannel_pos : 0 < holevoCapacity noncommQubitChannel := by
  have hp : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num, by simp⟩
  exact lt_of_lt_of_le holevoInfo_noncommQubitChannel_pos
    (holevoInfo_le_holevoCapacity isCQChannel_noncommQubitChannel hp)

end QubitChannelWitness

section JointTheoremNonVacuity

/-- **Joint non-vacuity witness for Theorem 1 (`quantum_hypergraph_soft_covering`)**:
all hypotheses hold simultaneously on the non-commuting pure-state qubit hypergraph
`E = noncommQubitChannel` (`V = Fin 2`, `X = Fin 2`) with uniform `p`, producing a soft-covering
error strictly below `1`. -/
theorem quantum_hypergraph_soft_covering_nonvacuity :
    ∃ (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ) (ε τ τ₀ η : ℝ) (L : ℕ),
      E 0 * E 1 ≠ E 1 * E 0 ∧
      ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      τ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      τ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2 - τ) ∧
      0 < η ∧
      IsProbDist p ∧
      (∀ x, (E x).PosSemidef) ∧
      (∀ x, RCLike.re (E x).trace ≤ 1) ∧
      (∀ x, E x ≤ η • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      1 - τ ≤ RCLike.re (channelOutput E p).trace ∧
      0 < L ∧
      η * (Fintype.card (Fin 2) : ℝ) * Real.log (Fintype.card (Fin 2)) / (ε ^ 2 * τ₀) ≤ L ∧
      Matrix.traceDist (channelOutput E p)
          (codebookOutput E (softCoveringPinchedCodebook ε τ₀ E p L)) ≤
        3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) ∧
      3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) < 1 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : IsProbDist p := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  have hCQ := isCQChannel_noncommQubitChannel
  have hE0 : ∀ x, (noncommQubitChannel x).PosSemidef := fun x ↦
    ((isCQChannel_iff.mp hCQ) x).posSemidef
  have hEtr : ∀ x, RCLike.re (noncommQubitChannel x).trace ≤ 1 := fun x ↦
    (((isCQChannel_iff.mp hCQ) x).re_trace).le
  have hE1 : ∀ x, noncommQubitChannel x ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro x
    rw [one_smul, Matrix.le_iff]
    exact posSemidef_of_isStarProjection (isStarProjection_noncommQubitChannel x).one_sub
  have hEp_tr : 1 - (1 / 100 : ℝ) ≤ RCLike.re (channelOutput noncommQubitChannel p).trace := by
    rw [(isDensityMatrix_channelOutput hCQ hp).re_trace]
    norm_num
  have hL_ge : (1 : ℝ) * (Fintype.card (Fin 2) : ℝ) * Real.log (Fintype.card (Fin 2)) /
      ((1 / 100 : ℝ) ^ 2 * (1 / 100)) ≤ ((2 * 10 ^ 6 : ℕ) : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos zero_lt_two
        _ = 1 := by norm_num
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]
    rw [one_mul, div_le_iff₀ (by norm_num)]
    linarith
  have hbound := quantum_hypergraph_soft_covering
    (ε := 1 / 100) (τ := 1 / 100) (τ₀ := 1 / 100) (η := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    zero_lt_one hp hE0 hEtr hE1 hEp_tr (L := 2 * 10 ^ 6) (by norm_num) hL_ge
  have hsqrt : Real.sqrt (2 * (1 / 100 : ℝ) + 1 / 100 + 1 / 100) = 1 / 5 := by
    rw [show (2 * (1 / 100 : ℝ) + 1 / 100 + 1 / 100) = (1 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨noncommQubitChannel, p, 1 / 100, 1 / 100, 1 / 100, 1, 2 * 10 ^ 6,
    noncommQubitChannel_not_commute, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, zero_lt_one, hp, hE0, hEtr, hE1, hEp_tr, by norm_num,
    hL_ge, hbound, ?_⟩
  rw [hsqrt]
  norm_num

/-- **Joint non-vacuity witness for Theorem 2 (`quantum_channel_resolvability_for_fixed_type`)**:
all hypotheses hold simultaneously for block length `n = 2`, balanced type `T` on `Fin 2`,
non-commuting pure-state channel `noncommQubitChannel`, and strictly non-trivial error `< 1`. -/
theorem quantum_channel_resolvability_for_fixed_type_nonvacuity :
    ∃ (n : ℕ) (T : Fin 2 → ℝ) (hT : IsNType n T) (pT : typeClass n T → ℝ)
      (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ε τ τ₀ : ℝ) (L : ℕ),
      W 0 * W 1 ≠ W 1 * W 0 ∧
      0 < holevoInfo T W ∧
      IsProbDist pT ∧
      IsCQChannel W ∧
      ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      τ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      τ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2 - τ) ∧
      0 < L ∧
      Real.exp ((n : ℝ) * holevoInfo T W +
        (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
          ((Fintype.card (Fin 2) : ℝ) ^ ((3 : ℝ) / 2)) *
          ((Fintype.card (Fin 2) : ℝ) + (Fintype.card (Fin 2) : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.sqrt n) *
        ((n : ℝ) * Real.log (Fintype.card (Fin 2)) / (ε ^ 2 * τ₀)) ≤ L ∧
      Matrix.traceDist (channelOutput (channelTensorState W) (extendTypeClassDist pT))
          (codebookOutput (channelTensorState W)
            (fixedTypeResolvabilityCodebook W n hT pT ε τ τ₀ L)) ≤
        3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) +
          2 * Real.sqrt τ + Real.sqrt (2 * τ) ∧
      3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) +
        2 * Real.sqrt τ + Real.sqrt (2 * τ) < 1 := by
  let x₀ : Fin 2 → Fin 2 := id
  let T : Fin 2 → ℝ := seqType x₀
  have hT : IsNType 2 T := isNType_seqType x₀
  let x₀_mem : typeClass 2 T := ⟨x₀, mem_typeClass_iff.mpr rfl⟩
  let pT : typeClass 2 T → ℝ := fun x ↦ if x = x₀_mem then 1 else 0
  have hpT : IsProbDist pT := isProbDist_ite_eq x₀_mem
  have hT_eq : T = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext x
    fin_cases x <;> simp [T, seqType_def, x₀, Finset.filter_eq']
  have hI_pos : 0 < holevoInfo T noncommQubitChannel := by
    rw [hT_eq]
    exact holevoInfo_noncommQubitChannel_pos
  let rhs_L : ℝ := Real.exp ((2 : ℝ) * holevoInfo T noncommQubitChannel +
    (Real.sqrt 2 / (Real.exp 1 * Real.sqrt (1 / 1000))) *
      ((Fintype.card (Fin 2) : ℝ) ^ ((3 : ℝ) / 2)) *
      ((Fintype.card (Fin 2) : ℝ) + (Fintype.card (Fin 2) : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.sqrt (2 : ℕ)) *
    ((2 : ℝ) * Real.log (Fintype.card (Fin 2)) / ((1 / 1000 : ℝ) ^ 2 * (1 / 1000)))
  let L : ℕ := Nat.ceil rhs_L + 1
  have hL0 : 0 < L := Nat.succ_pos _
  have hL_ge : rhs_L ≤ L := (Nat.le_ceil rhs_L).trans (by exact_mod_cast Nat.le_succ _)
  have hbound := quantum_channel_resolvability_for_fixed_type hT hpT
    isCQChannel_noncommQubitChannel (ε := 1 / 1000) (τ := 1 / 1000) (τ₀ := 1 / 1000)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    hL0 hL_ge
  have hsq1 : Real.sqrt (2 * (1 / 1000 : ℝ) + 1 / 1000 + 1 / 1000) ≤ 1 / 10 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num
  have hsq2 : Real.sqrt (1 / 1000 : ℝ) ≤ 1 / 30 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num
  have hsq3 : Real.sqrt (2 * (1 / 1000 : ℝ)) ≤ 1 / 20 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num
  refine ⟨2, T, hT, pT, noncommQubitChannel, 1 / 1000, 1 / 1000, 1 / 1000, L,
    noncommQubitChannel_not_commute, hI_pos, hpT, isCQChannel_noncommQubitChannel,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hL0, hL_ge, hbound, by linarith⟩

/-- **Joint non-vacuity witness for Theorem 3 (`quantum_channel_resolvability_general`)**:
produces a non-commuting pure-state qubit C-Q channel `W` with `holevoCapacity W > 0`, parameters
`ξ = 1 / 4 < 1` and `κ = 1 / 10 > 0`, threshold `N₀`, concrete `n = max 1 N₀`, uniform `p`,
codebook size `L`, and MMWU codebook `C` achieving `traceDist ≤ 1 / 4`. -/
theorem quantum_channel_resolvability_general_nonvacuity :
    ∃ (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ξ κ : ℝ) (n L : ℕ)
      (p : (Fin n → Fin 2) → ℝ) (C : Fin L → (Fin n → Fin 2)),
      IsCQChannel W ∧
      W 0 * W 1 ≠ W 1 * W 0 ∧
      0 < holevoCapacity W ∧
      0 < ξ ∧ ξ < 1 ∧ 0 < κ ∧
      IsProbDist p ∧
      Real.exp ((n : ℝ) * (holevoCapacity W + κ)) ≤ L ∧
      Matrix.traceDist (channelOutput (channelTensorState W) p)
        (codebookOutput (channelTensorState W) C) ≤ ξ := by
  obtain ⟨N₀, hN₀⟩ := quantum_channel_resolvability_general
    isCQChannel_noncommQubitChannel (ξ := 1 / 4) (κ := 1 / 10) (by norm_num) (by norm_num)
  let n : ℕ := max 1 N₀
  let p : (Fin n → Fin 2) → ℝ := iidDist (fun _ : Fin 2 ↦ 1 / 2) n
  have hp1 : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num, by simp⟩
  have hp : IsProbDist p := isProbDist_iidDist hp1 n
  let L : ℕ := Nat.ceil (Real.exp ((n : ℝ) * (holevoCapacity noncommQubitChannel + 1 / 10))) + 1
  have hL : Real.exp ((n : ℝ) * (holevoCapacity noncommQubitChannel + 1 / 10)) ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  obtain ⟨C, hC⟩ := hN₀ n (le_max_right 1 N₀) hp hL
  exact ⟨noncommQubitChannel, 1 / 4, 1 / 10, n, L, p, C, isCQChannel_noncommQubitChannel,
    noncommQubitChannel_not_commute, holevoCapacity_noncommQubitChannel_pos, by norm_num,
    by norm_num, by norm_num, hp, hL, hC⟩

/-- **Joint non-vacuity witness for Theorem 4 (`quantum_channel_resolvability_iid`)**:
produces a non-commuting pure-state qubit C-Q channel `W`, uniform `p` with `holevoInfo p W > 0`,
parameters `ξ = 1 / 4 < 1` and `κ = 1 / 10 > 0`, threshold `N₀`, concrete `n = max 1 N₀`,
codebook size `L`, and MMWU codebook `C` achieving `traceDist ≤ 1 / 4`. -/
theorem quantum_channel_resolvability_iid_nonvacuity :
    ∃ (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ) (ξ κ : ℝ) (n L : ℕ)
      (C : Fin L → (Fin n → Fin 2)),
      IsCQChannel W ∧
      W 0 * W 1 ≠ W 1 * W 0 ∧
      IsProbDist p ∧
      0 < holevoInfo p W ∧
      0 < ξ ∧ ξ < 1 ∧ 0 < κ ∧
      Real.exp ((n : ℝ) * (holevoInfo p W + κ)) ≤ L ∧
      Matrix.traceDist (channelOutput (channelTensorState W) (iidDist p n))
        (codebookOutput (channelTensorState W) C) ≤ ξ := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : IsProbDist p := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  obtain ⟨N₀, hN₀⟩ := quantum_channel_resolvability_iid
    isCQChannel_noncommQubitChannel hp (ξ := 1 / 4) (κ := 1 / 10) (by norm_num) (by norm_num)
  let n : ℕ := max 1 N₀
  let L : ℕ := Nat.ceil (Real.exp ((n : ℝ) * (holevoInfo p noncommQubitChannel + 1 / 10))) + 1
  have hL : Real.exp ((n : ℝ) * (holevoInfo p noncommQubitChannel + 1 / 10)) ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  obtain ⟨C, hC⟩ := hN₀ n (le_max_right 1 N₀) hL
  exact ⟨noncommQubitChannel, p, 1 / 4, 1 / 10, n, L, C, isCQChannel_noncommQubitChannel,
    noncommQubitChannel_not_commute, hp, holevoInfo_noncommQubitChannel_pos, by norm_num,
    by norm_num, by norm_num, hL, hC⟩

end JointTheoremNonVacuity

end Papers.arxiv_2601_12230
