module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2609_08745.TreePruning
public import Papers.arxiv_2609_08745.Uniqueness
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Papers.arxiv_2609_08745.Marginals
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Variance-Sensitive Moment Generating Function Bounds for Quantum U-Statistics

Formalizes Section V of `arXiv:2609.08745v1` (lines 1370–1769 through Remark `rem:mgf_comparison`):
1. **Centred kernels and U-statistics** (`\eqref{eq:centred_local_operator}`,
   `\eqref{eq:centred_u_stat_definition}`, `\eqref{eq:var_equivalence}`): `centredKernel`,
   `centredKernelLift`, `centredUStat`, zero-expectation identities, and variance equivalence.
2. **Pairwise covariance positivity**: disjoint
   vanishing (`trace_centredKernelLift_mul_of_disjoint`) and nonnegativity
   (`pair_covariance_nonneg`).
3. **Connected moments & variance** (`\eqref{eq:connected_absolute_moment}`): `connectedMoment`,
`totalAbsMoment`,
   `connectedMoment_one_eq_zero`, and `second_moment_variance`.
4. **Norm & spanning-tree bounds**:
   `l2_opNorm_liftSubset_le`, `norm_trace_density_mul_le`, `l2_opNorm_centredKernel_le`,
   and `spanning_tree_connected_moment`.
5. **Component expansion & MGF bound**:
   `totalAbsMoment_le_sum_finpartition`, `mgf_le_exp_tsum_connectedMoment`,
   `var_sensitive_exponential_bound`, and `var_sensitive_exponential_bound_tsum`.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2609.08745v1`, Section V,
lines 1370–1769). Errata in this portion: none.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2609_08745

/-! ### Centred Kernels and Centred Quantum U-Statistics -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The centred `k`-copy kernel `K - f(ρ) I^{⊗ k}`, where `f(ρ) = qExpect ρ^{⊗ k} K`
(`\eqref{eq:centred_local_operator}`). -/
def centredKernel {k : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    Matrix (Fin k → d) (Fin k → d) ℂ :=
  K - (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1

theorem centredKernel_def {k : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    centredKernel K ρ = K - (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1 := rfl

private lemma ofReal_smul_one {α : Type*} [DecidableEq α] (c : ℝ) :
    (c : ℂ) • (1 : Matrix α α ℂ) = c • (1 : Matrix α α ℂ) := by ext; simp [Complex.real_smul]

omit [DecidableEq d] in
private lemma trace_kroneckerPower_eq_one (m : ℕ) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    (ρ.kroneckerPower (Fin m)).trace = 1 := by
  rw [kroneckerPower_eq_piKronecker, Matrix.trace_piKronecker, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hρ, one_pow]

theorem isHermitian_centredKernel {k : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) (ρ : Matrix d d ℂ) : (centredKernel K ρ).IsHermitian := by
  rw [centredKernel_def, ofReal_smul_one]
  exact hK.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))

theorem isPermInvariant_centredKernel {k : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : IsPermInvariant K) (ρ : Matrix d d ℂ) : IsPermInvariant (centredKernel K ρ) :=
  isPermInvariant_sub hK (isPermInvariant_smul _ isPermInvariant_one)

theorem qExpect_centredKernel_eq_zero {k : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    qExpect (ρ.kroneckerPower (Fin k)) (centredKernel K ρ) = 0 := by
  rw [centredKernel_def, ofReal_smul_one, qExpect_sub, qExpect_smul_real,
    qExpect_one (trace_kroneckerPower_eq_one k hρ), mul_one, sub_self]

theorem trace_centredKernel_mul_kroneckerPower_eq_zero {k : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) : (centredKernel K ρ * ρ.kroneckerPower (Fin k)).trace = 0 := by
  have hρk : (ρ.kroneckerPower (Fin k)).IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  rw [trace_mul_eq_ofReal_qExpect hρk.isHermitian (isHermitian_centredKernel hK ρ),
    qExpect_centredKernel_eq_zero K hρ.trace, Complex.ofReal_zero]

/-- The `n`-copy subsystem lift of the centred `k`-copy kernel onto ordered embedding `e`
(`\eqref{eq:centred_local_operator}`). -/
def centredKernelLift {k : ℕ} (n : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) (e : Fin k ↪o Fin n) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  liftSubset e.toEmbedding (centredKernel K ρ)

theorem centredKernelLift_def {k : ℕ} (n : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) (e : Fin k ↪o Fin n) :
    centredKernelLift n K ρ e = liftSubset e.toEmbedding (centredKernel K ρ) := rfl

theorem isHermitian_centredKernelLift {k : ℕ} (n : ℕ) {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) (ρ : Matrix d d ℂ) (e : Fin k ↪o Fin n) :
    (centredKernelLift n K ρ e).IsHermitian :=
  IsHermitian.liftSubset e.toEmbedding (isHermitian_centredKernel hK ρ)

theorem isSupportedOn_centredKernelLift {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) (e : Fin k ↪o Fin n) :
    IsSupportedOn (supportFinset e) (centredKernelLift n K ρ e) := by
  simpa [centredKernelLift_def, supportFinset_def] using
    isSupportedOn_liftSubset e.toEmbedding (centredKernel K ρ)

/-- Equation `\eqref{eq:centred_local_operator}`: each centred local operator has vanishing trace
against `ρ^{⊗ n}`. -/
theorem trace_centredKernelLift_mul_kroneckerPower_eq_zero {k n : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (e : Fin k ↪o Fin n) :
    (centredKernelLift n K ρ e * ρ.kroneckerPower (Fin n)).trace = 0 := by
  rw [centredKernelLift_def, kroneckerPower_eq_piKronecker, trace_liftSubset_mul_piKronecker,
    show Matrix.piKronecker ((fun _ ↦ ρ) ∘ e.toEmbedding) = ρ.kroneckerPower (Fin k) from
      (kroneckerPower_eq_piKronecker ρ).symm,
    trace_centredKernel_mul_kroneckerPower_eq_zero hK hρ, zero_mul]

/-- The centred quantum U-statistic `\widetilde{U}_{n,k}` (`\eqref{eq:centred_u_stat_definition}`).
-/
def centredUStat {k : ℕ} (n : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  uStat n (centredKernel K ρ)

theorem centredUStat_def {k : ℕ} (n : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    centredUStat n K ρ = uStat n (centredKernel K ρ) := rfl

theorem isHermitian_centredUStat {k : ℕ} (n : ℕ) {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) (ρ : Matrix d d ℂ) : (centredUStat n K ρ).IsHermitian :=
  isHermitian_uStat (isHermitian_centredKernel hK ρ)

theorem isPermInvariant_centredUStat {k : ℕ} (n : ℕ) {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : IsPermInvariant K) (ρ : Matrix d d ℂ) : IsPermInvariant (centredUStat n K ρ) :=
  isPermInvariant_uStat (isPermInvariant_centredKernel hK ρ)

omit [Fintype d] in
theorem uStat_one {k n : ℕ} (hkn : k ≤ n) : uStat n (1 : Matrix (Fin k → d) (Fin k → d) ℂ) = 1 := by
  have hne : (Nat.choose n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [uStat_def]; simp_rw [liftSubset_one]
  rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem centredUStat_eq_uStat_sub_smul_one {k n : ℕ} (hkn : k ≤ n)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    centredUStat n K ρ = uStat n K - (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1 := by
  rw [centredUStat_def, centredKernel_def, uStat_sub, uStat_smul, uStat_one hkn]

theorem qExpect_centredUStat_eq_zero {k n : ℕ} (hkn : k ≤ n)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    qExpect (ρ.kroneckerPower (Fin n)) (centredUStat n K ρ) = 0 := by
  rw [centredUStat_def, qExpect_uStat hkn hρ, qExpect_centredKernel_eq_zero K hρ]

/-- Variance equivalence (`\eqref{eq:var_equivalence}`):
`Var_{ρ^{⊗ n}}(U_{n,k}) = Tr[ρ^{⊗ n} \widetilde{U}_{n,k}^2]`. -/
theorem qVar_uStat_eq_qExpect_centredUStat_sq {k n : ℕ} (hkn : k ≤ n)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    qVar (ρ.kroneckerPower (Fin n)) (uStat n K) =
      qExpect (ρ.kroneckerPower (Fin n)) ((centredUStat n K ρ) ^ 2) := by
  rw [qVar_eq_qExpect_sub_sq (kroneckerPower_isDensityMatrix hρ), qExpect_uStat hkn hρ.trace K,
    ← ofReal_smul_one, ← centredUStat_eq_uStat_sub_smul_one hkn]

theorem qVar_centredUStat_eq_qVar_uStat {k n : ℕ} (hkn : k ≤ n)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    qVar (ρ.kroneckerPower (Fin n)) (centredUStat n K ρ) =
      qVar (ρ.kroneckerPower (Fin n)) (uStat n K) := by
  rw [centredUStat_eq_uStat_sub_smul_one hkn, ofReal_smul_one,
    qVar_sub_smul_one (trace_kroneckerPower_eq_one n hρ)]

/-! ### Positivity of Pair Covariances -/

/-- Disjointness part of Lemma `\label{lemma:pair_covariance_positivity}`: if
`supportFinset e₁` and `supportFinset e₂` are disjoint, the pair covariance vanishes. -/
theorem trace_centredKernelLift_mul_of_disjoint {k n : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) {e₁ e₂ : Fin k ↪o Fin n}
    (hdisj : Disjoint (supportFinset e₁) (supportFinset e₂)) :
    (ρ.kroneckerPower (Fin n) *
      (centredKernelLift n K ρ e₁ * centredKernelLift n K ρ e₂)).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_mul_kroneckerPower_of_disjoint hdisj hρ.trace
    (isSupportedOn_centredKernelLift K ρ e₁) (isSupportedOn_centredKernelLift K ρ e₂),
    trace_centredKernelLift_mul_kroneckerPower_eq_zero hK hρ e₁, zero_mul]

omit [Fintype d] in
private lemma liftSubset_trans {a b c : ℕ} (L : Fin a ↪ Fin b) (E : Fin b ↪ Fin c)
    (M : Matrix (Fin a → d) (Fin a → d) ℂ) :
    liftSubset (L.trans E) M = liftSubset E (liftSubset L M) := by
  ext x y; rw [liftSubset_apply, liftSubset_apply, liftSubset_apply]
  simp only [Set.mem_range, not_exists, Function.Embedding.trans_apply, Function.comp_apply]
  have hiff : (∀ z : Fin c, (∀ t : Fin a, ¬ E (L t) = z) → x z = y z) ↔
      (∀ z : Fin c, (∀ i : Fin b, ¬ E i = z) → x z = y z) ∧
        (∀ i : Fin b, (∀ t : Fin a, ¬ L t = i) → x (E i) = y (E i)) := by
    refine ⟨fun h ↦ ⟨fun z hz ↦ h z fun t ht ↦ hz (L t) ht,
        fun i hi ↦ h (E i) fun t ht ↦ hi t (E.injective ht)⟩, fun ⟨h1, h2⟩ z hz ↦ ?_⟩
    by_cases hzE : ∃ i, E i = z
    · obtain ⟨i, rfl⟩ := hzE; exact h2 i fun t ht ↦ hz t (congrArg E ht)
    · exact h1 z fun i hi ↦ hzE ⟨i, hi⟩
  split_ifs with h1 hE hL hE' hL'
  · rfl
  · exact absurd (hiff.mp h1).2 hL
  · exact absurd (hiff.mp h1).1 hE
  · exact absurd (hiff.mpr ⟨hE', hL'⟩) h1
  · rfl
  · rfl

omit [Fintype d] in
private lemma liftSubset_comp_equiv {a b c : ℕ} (e : Fin a ≃ Fin b) (E : Fin b ↪ Fin c)
    (M : Matrix (Fin a → d) (Fin a → d) ℂ) :
    liftSubset (e.toEmbedding.trans E) M = liftSubset E (M.submatrix (· ∘ e) (· ∘ e)) := by
  ext x y
  have hrange : Set.range (e.toEmbedding.trans E) = Set.range E := by
    ext z; simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simp [hi]⟩⟩
  simp only [liftSubset_apply, hrange, Matrix.submatrix_apply]; split_ifs <;> rfl

private lemma pair_covariance_trace_eq_ofReal_nonneg {k n : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (e₁ e₂ : Fin k ↪o Fin n) :
    ∃ r : ℝ, 0 ≤ r ∧ (ρ.kroneckerPower (Fin n) *
      (centredKernelLift n K ρ e₁ * centredKernelLift n K ρ e₂)).trace = (r : ℂ) := by
  classical
  let S := supportFinset e₁ ∩ supportFinset e₂
  let T₁ := supportFinset e₁ \ supportFinset e₂; let T₂ := supportFinset e₂ \ supportFinset e₁
  let j := S.card; let s := k - j
  have hjk : j ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_supportFinset e₁)
  have hjs : j + s = k := Nat.add_sub_of_le hjk
  have hT₁_card : T₁.card = s := by
    have h := Finset.card_sdiff_add_card_inter (supportFinset e₁) (supportFinset e₂)
    rw [card_supportFinset] at h; change T₁.card + j = k at h; omega
  have hT₂_card : T₂.card = s := by
    have h := Finset.card_sdiff_add_card_inter (supportFinset e₂) (supportFinset e₁)
    rw [Finset.inter_comm, card_supportFinset] at h; change T₂.card + j = k at h; omega
  let eS : Fin j ≃ S := S.equivFin.symm
  let eT₁ : Fin s ≃ T₁ := (T₁.equivFin.trans (finCongr hT₁_card)).symm
  let eT₂ : Fin s ≃ T₂ := (T₂.equivFin.trans (finCongr hT₂_card)).symm
  have hdST₁ : Disjoint S T₁ :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdST₂ : Disjoint S T₂ :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdT₁₂ : Disjoint T₁ T₂ :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  let eSum : Fin (j + s + s) ≃ (Fin j ⊕ Fin s) ⊕ Fin s :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let φ₁₂ : (Fin j ⊕ Fin s) ⊕ Fin s → Fin n :=
    Sum.elim (Sum.elim (fun a ↦ (eS a).1) (fun b ↦ (eT₁ b).1)) (fun c ↦ (eT₂ c).1)
  have hφ₁₂ : Function.Injective φ₁₂ := by
    rintro ((a₁ | b₁) | c₁) ((a₂ | b₂) | c₂) h <;> simp only [φ₁₂, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg (Sum.inl ∘ Sum.inl) (eS.injective (Subtype.ext h))
    · exact absurd (h ▸ (eS a₁).2) (Finset.disjoint_right.mp hdST₁ (eT₁ b₂).2)
    · exact absurd (h ▸ (eS a₁).2) (Finset.disjoint_right.mp hdST₂ (eT₂ c₂).2)
    · exact absurd (h ▸ (eT₁ b₁).2) (Finset.disjoint_left.mp hdST₁ (eS a₂).2)
    · exact congrArg (Sum.inl ∘ Sum.inr) (eT₁.injective (Subtype.ext h))
    · exact absurd (h ▸ (eT₁ b₁).2) (Finset.disjoint_right.mp hdT₁₂ (eT₂ c₂).2)
    · exact absurd (h ▸ (eT₂ c₁).2) (Finset.disjoint_left.mp hdST₂ (eS a₂).2)
    · exact absurd (h ▸ (eT₂ c₁).2) (Finset.disjoint_left.mp hdT₁₂ (eT₁ b₂).2)
    · exact congrArg Sum.inr (eT₂.injective (Subtype.ext h))
  let emb₁₂ : Fin (j + s + s) ↪ Fin n := eSum.toEmbedding.trans ⟨φ₁₂, hφ₁₂⟩
  have hemb_S (a : Fin j) : emb₁₂ (Fin.castAdd s (Fin.castAdd s a)) = (eS a).1 := by
    simp [emb₁₂, eSum, φ₁₂]
  have hemb_T₁ (b : Fin s) : emb₁₂ (Fin.castAdd s (Fin.natAdd j b)) = (eT₁ b).1 := by
    simp [emb₁₂, eSum, φ₁₂]
  have hemb_T₂ (c : Fin s) : emb₁₂ (Fin.natAdd (j + s) c) = (eT₂ c).1 := by
    simp [emb₁₂, eSum, φ₁₂]
  let L₁ : Fin (j + s) ↪ Fin (j + s + s) := ⟨Fin.castAdd s, Fin.castAdd_injective _ _⟩
  let L₂ : Fin (j + s) ↪ Fin (j + s + s) :=
    { toFun := Fin.addCases (fun a ↦ Fin.castAdd s (Fin.castAdd s a)) (fun c ↦ Fin.natAdd (j + s) c)
      inj' := fun x₁ x₂ h ↦ by
        induction x₁ using Fin.addCases <;> induction x₂ using Fin.addCases <;> dsimp only at h
        · rw [Fin.addCases_left, Fin.addCases_left] at h
          exact congrArg (Fin.castAdd s) (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h))
        · rw [Fin.addCases_left, Fin.addCases_right] at h
          have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · rw [Fin.addCases_right, Fin.addCases_left] at h
          have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · rw [Fin.addCases_right, Fin.addCases_right] at h
          exact congrArg (Fin.natAdd j) (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; omega)) }
  have hL₂_left (a : Fin j) : L₂ (Fin.castAdd s a) = Fin.castAdd s (Fin.castAdd s a) :=
    Fin.addCases_left (motive := fun _ ↦ Fin (j + s + s))
      (left := fun a ↦ Fin.castAdd s (Fin.castAdd s a))
      (right := fun c ↦ Fin.natAdd (j + s) c) a
  have hL₂_right (c : Fin s) : L₂ (Fin.natAdd j c) = Fin.natAdd (j + s) c :=
    Fin.addCases_right (motive := fun _ ↦ Fin (j + s + s))
      (left := fun a ↦ Fin.castAdd s (Fin.castAdd s a))
      (right := fun c ↦ Fin.natAdd (j + s) c) c
  have hr₁ : Set.range e₁.toEmbedding =
      Set.range ((finCongr hjs.symm).toEmbedding.trans (L₁.trans emb₁₂)) := by
    ext x; simp only [Set.mem_range, RelEmbedding.coe_toEmbedding, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]; constructor
    · rintro ⟨i, rfl⟩
      have hx : e₁ i ∈ supportFinset e₁ := (mem_supportFinset e₁ _).mpr ⟨i, rfl⟩
      by_cases hx2 : e₁ i ∈ supportFinset e₂
      · refine ⟨finCongr hjs (Fin.castAdd s (eS.symm ⟨e₁ i, Finset.mem_inter.mpr ⟨hx, hx2⟩⟩)), ?_⟩
        change emb₁₂ (Fin.castAdd s (Fin.castAdd s _)) = _; rw [hemb_S, eS.apply_symm_apply]
      · refine ⟨finCongr hjs (Fin.natAdd j (eT₁.symm ⟨e₁ i, Finset.mem_sdiff.mpr ⟨hx, hx2⟩⟩)), ?_⟩
        change emb₁₂ (Fin.castAdd s (Fin.natAdd j _)) = _; rw [hemb_T₁, eT₁.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      have hm : emb₁₂ (L₁ (finCongr hjs.symm i)) ∈ supportFinset e₁ := by
        induction finCongr hjs.symm i using Fin.addCases with
        | left a => change emb₁₂ (Fin.castAdd s (Fin.castAdd s a)) ∈ _; rw [hemb_S]
                    exact (Finset.mem_inter.mp (eS a).2).1
        | right b => change emb₁₂ (Fin.castAdd s (Fin.natAdd j b)) ∈ _; rw [hemb_T₁]
                     exact (Finset.mem_sdiff.mp (eT₁ b).2).1
      simpa [mem_supportFinset] using hm
  have hr₂ : Set.range e₂.toEmbedding =
      Set.range ((finCongr hjs.symm).toEmbedding.trans (L₂.trans emb₁₂)) := by
    ext x; simp only [Set.mem_range, RelEmbedding.coe_toEmbedding, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]; constructor
    · rintro ⟨i, rfl⟩
      have hx : e₂ i ∈ supportFinset e₂ := (mem_supportFinset e₂ _).mpr ⟨i, rfl⟩
      by_cases hx1 : e₂ i ∈ supportFinset e₁
      · refine ⟨finCongr hjs (Fin.castAdd s (eS.symm ⟨e₂ i, Finset.mem_inter.mpr ⟨hx1, hx⟩⟩)), ?_⟩
        change emb₁₂ (L₂ (Fin.castAdd s _)) = _; rw [hL₂_left, hemb_S, eS.apply_symm_apply]
      · refine ⟨finCongr hjs (Fin.natAdd j (eT₂.symm ⟨e₂ i, Finset.mem_sdiff.mpr ⟨hx, hx1⟩⟩)), ?_⟩
        change emb₁₂ (L₂ (Fin.natAdd j _)) = _; rw [hL₂_right, hemb_T₂, eT₂.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      have hm : emb₁₂ (L₂ (finCongr hjs.symm i)) ∈ supportFinset e₂ := by
        induction finCongr hjs.symm i using Fin.addCases with
        | left a => rw [hL₂_left, hemb_S]; exact (Finset.mem_inter.mp (eS a).2).2
        | right c => rw [hL₂_right, hemb_T₂]; exact (Finset.mem_sdiff.mp (eT₂ c).2).1
      simpa [mem_supportFinset] using hm
  let C' : Matrix (Fin (j + s) → d) (Fin (j + s) → d) ℂ :=
    (centredKernel K ρ).submatrix (· ∘ finCongr hjs.symm) (· ∘ finCongr hjs.symm)
  have hC'_herm : C'.IsHermitian := by
    ext x y; simp only [C', Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (isHermitian_centredKernel hK ρ).eq _) _
  have hC_perm : IsPermInvariant (centredKernel K ρ) := isPermInvariant_centredKernel hK_perm ρ
  have hL₁ : centredKernelLift n K ρ e₁ = liftSubset emb₁₂ (liftSubset L₁ C') := by
    rw [centredKernelLift_def, liftSubset_congr_range hr₁ hC_perm, liftSubset_comp_equiv,
      liftSubset_trans]
  have hL₂ : centredKernelLift n K ρ e₂ = liftSubset emb₁₂ (liftSubset L₂ C') := by
    rw [centredKernelLift_def, liftSubset_congr_range hr₂ hC_perm, liftSubset_comp_equiv,
      liftSubset_trans]
  have htr_red : (ρ.kroneckerPower (Fin n) *
      (centredKernelLift n K ρ e₁ * centredKernelLift n K ρ e₂)).trace =
      ((liftSubset L₁ C' * liftSubset L₂ C') * ρ.kroneckerPower (Fin (j + s + s))).trace := by
    rw [Matrix.trace_mul_comm, hL₁, hL₂, liftSubset_mul, kroneckerPower_eq_piKronecker,
      trace_liftSubset_mul_piKronecker,
      show Matrix.piKronecker ((fun _ ↦ ρ) ∘ emb₁₂) = ρ.kroneckerPower (Fin (j + s + s)) from
        (kroneckerPower_eq_piKronecker ρ).symm, Finset.prod_eq_one (fun _ _ ↦ hρ.trace), mul_one]
  let P := (Fin j → d) × (Fin s → d) × (Fin s → d)
  let sp₃ : P ≃ (Fin (j + s + s) → d) :=
    { toFun := fun p ↦ Fin.append (Fin.append p.1 p.2.1) p.2.2
      invFun := fun w ↦ (w ∘ Fin.castAdd s ∘ Fin.castAdd s,
        w ∘ Fin.castAdd s ∘ Fin.natAdd j, w ∘ Fin.natAdd (j + s))
      left_inv := fun ⟨_, _, _⟩ ↦ by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w ↦ by
        ext i; refine Fin.addCases (fun p ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) p)
          (fun c ↦ ?_) i <;> simp [Fin.append_left, Fin.append_right] }
  have hL₁_sp (p q : P) : liftSubset L₁ C' (sp₃ p) (sp₃ q) =
      if p.2.2 = q.2.2 then C' (Fin.append p.1 p.2.1) (Fin.append q.1 q.2.1) else 0 := by
    rw [liftSubset_apply]
    have hcomp (r : P) : sp₃ r ∘ L₁ = Fin.append r.1 r.2.1 := by
      ext i; simp [sp₃, L₁, Fin.append_left]
    have hiff : (∀ z : Fin (j + s + s), z ∉ Set.range L₁ → sp₃ p z = sp₃ q z) ↔
        p.2.2 = q.2.2 := by
      refine ⟨fun h ↦ funext fun c ↦ ?_, fun hc z hz ↦ ?_⟩
      · have hn : Fin.natAdd (j + s) c ∉ Set.range L₁ := fun ⟨i, hi⟩ ↦ by
          have hv := congrArg Fin.val hi; simp [L₁] at hv; omega
        simpa [sp₃, Fin.append_right] using h _ hn
      · induction z using Fin.addCases with
        | left a => exact absurd ⟨a, rfl⟩ hz
        | right c => simp [sp₃, Fin.append_right, congrFun hc c]
    rw [hcomp, hcomp]; split_ifs with ha hb hb <;>
      first | rfl | exact absurd (hiff.mp ha) hb | exact absurd (hiff.mpr hb) ha
  have hL₂_sp (p q : P) : liftSubset L₂ C' (sp₃ p) (sp₃ q) =
      if p.2.1 = q.2.1 then C' (Fin.append p.1 p.2.2) (Fin.append q.1 q.2.2) else 0 := by
    rw [liftSubset_apply]
    have hcomp (r : P) : sp₃ r ∘ L₂ = Fin.append r.1 r.2.2 := by
      ext i; induction i using Fin.addCases with
      | left a =>
        change sp₃ r (L₂ (Fin.castAdd s a)) = _; rw [hL₂_left]; simp [sp₃, Fin.append_left]
      | right c =>
        change sp₃ r (L₂ (Fin.natAdd j c)) = _; rw [hL₂_right]; simp [sp₃, Fin.append_right]
    have hiff : (∀ z : Fin (j + s + s), z ∉ Set.range L₂ → sp₃ p z = sp₃ q z) ↔
        p.2.1 = q.2.1 := by
      refine ⟨fun h ↦ funext fun b ↦ ?_, fun hb z hz ↦ ?_⟩
      · have hn : Fin.castAdd s (Fin.natAdd j b) ∉ Set.range L₂ := fun ⟨i, hi⟩ ↦ by
          induction i using Fin.addCases with
          | left a => rw [hL₂_left] at hi; have hv := congrArg Fin.val hi; simp at hv; omega
          | right c => rw [hL₂_right] at hi; have hv := congrArg Fin.val hi; simp at hv; omega
        simpa [sp₃, Fin.append_left, Fin.append_right] using h _ hn
      · induction z using Fin.addCases with
        | left p' => induction p' using Fin.addCases with
          | left a => exact absurd ⟨Fin.castAdd s a, hL₂_left a⟩ hz
          | right b => simp [sp₃, Fin.append_left, Fin.append_right, congrFun hb b]
        | right c => exact absurd ⟨Fin.natAdd j c, hL₂_right c⟩ hz
    rw [hcomp, hcomp]; split_ifs with ha hb hb <;>
      first | rfl | exact absurd (hiff.mp ha) hb | exact absurd (hiff.mpr hb) ha
  have hL₁₂_sp (p q : P) : (liftSubset L₁ C' * liftSubset L₂ C') (sp₃ p) (sp₃ q) =
      ∑ u' : Fin j → d, C' (Fin.append p.1 p.2.1) (Fin.append u' q.2.1) *
        C' (Fin.append u' p.2.2) (Fin.append q.1 q.2.2) := by
    rw [Matrix.mul_apply, ← sp₃.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hrw (v₁' v₂' : Fin s → d) : liftSubset L₁ C' (sp₃ p) (sp₃ (u', v₁', v₂')) *
        liftSubset L₂ C' (sp₃ (u', v₁', v₂')) (sp₃ q) =
        (if p.2.2 = v₂' then C' (Fin.append p.1 p.2.1) (Fin.append u' v₁') else 0) *
          (if v₁' = q.2.1 then C' (Fin.append u' v₂') (Fin.append q.1 q.2.2) else 0) := by
      rw [hL₁_sp, hL₂_sp]
    simp_rw [hrw]
    rw [Finset.sum_eq_single q.2.1 (fun b _ hb ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hb])
      (by simp), Finset.sum_eq_single p.2.2 (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simp
  have hρ_sp (p q : P) : ρ.kroneckerPower (Fin (j + s + s)) (sp₃ p) (sp₃ q) =
      ρ.kroneckerPower (Fin j) p.1 q.1 * ρ.kroneckerPower (Fin s) p.2.1 q.2.1 *
        ρ.kroneckerPower (Fin s) p.2.2 q.2.2 := by
    simp only [kroneckerPower_eq_piKronecker, Matrix.piKronecker_apply]
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type,
      ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    congr 1
    · congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
      · simp [sp₃, Fin.append_left]
      · simp [sp₃, Fin.append_left, Fin.append_right]
    · refine Finset.prod_congr rfl fun c _ ↦ ?_; simp [sp₃, Fin.append_right]
  let M : Matrix (Fin j → d) (Fin j → d) ℂ := marginalKernel j s C' ρ
  have hM_herm : M.IsHermitian := IsHermitian.marginalKernel j s hC'_herm hρ.isHermitian
  have htr_M : ((liftSubset L₁ C' * liftSubset L₂ C') * ρ.kroneckerPower (Fin (j + s + s))).trace =
      (ρ.kroneckerPower (Fin j) * (M * M)).trace := by
    have htr1 : ((liftSubset L₁ C' * liftSubset L₂ C') * ρ.kroneckerPower (Fin (j + s + s))).trace =
        ∑ p : P, ∑ q : P, (liftSubset L₁ C' * liftSubset L₂ C') (sp₃ p) (sp₃ q) *
          ρ.kroneckerPower (Fin (j + s + s)) (sp₃ q) (sp₃ p) := by
      rw [Matrix.trace]; dsimp only [Matrix.diag_apply]; rw [← sp₃.sum_comp]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mul_apply, ← sp₃.sum_comp]
    have htr2 : (ρ.kroneckerPower (Fin j) * (M * M)).trace =
        ∑ u : Fin j → d, ∑ u'' : Fin j → d,
          (∑ u' : Fin j → d, M u u' * M u' u'') * ρ.kroneckerPower (Fin j) u'' u := by
      rw [Matrix.trace_mul_comm, Matrix.trace]; dsimp only [Matrix.diag_apply]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun u'' _ ↦ by rw [Matrix.mul_apply]
    rw [htr1, htr2, Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [hL₁₂_sp, hρ_sp, Finset.sum_mul]]
    simp only [M, marginalKernel_apply, Finset.sum_mul, Finset.mul_sum]
    simp_rw [← Fintype.sum_prod_type']
    let e7 : P × P × (Fin j → d) ≃ (Fin j → d) × (Fin j → d) × (Fin j → d) ×
        (Fin s → d) × (Fin s → d) × (Fin s → d) × (Fin s → d) :=
      { toFun := fun ⟨(u, v₁, v₂), (u'', v₁'', v₂''), u'⟩ ↦ (u, u'', u', v₂, v₂'', v₁, v₁'')
        invFun := fun ⟨u, u'', u', v₂, v₂'', v₁, v₁''⟩ ↦ ⟨(u, v₁, v₂), (u'', v₁'', v₂''), u'⟩
        left_inv := fun ⟨(_, _, _), (_, _, _), _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl }
    refine Fintype.sum_equiv e7 _ _ fun x ↦ ?_
    rcases x with ⟨⟨u, v₁, v₂⟩, ⟨u'', v₁'', v₂''⟩, u'⟩
    rw [show e7 ((u, v₁, v₂), (u'', v₁'', v₂''), u') = (u, u'', u', v₂, v₂'', v₁, v₁'') from rfl]
    ring
  have hρj : (ρ.kroneckerPower (Fin j)).IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  have hM2_herm : (M * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM_herm.eq]
  have hM2_nonneg : 0 ≤ qExpect (ρ.kroneckerPower (Fin j)) (M * M) := by
    simpa [hM_herm.eq] using qExpect_conjTranspose_mul_self_nonneg hρj M
  refine ⟨qExpect (ρ.kroneckerPower (Fin j)) (M * M), hM2_nonneg, ?_⟩
  rw [htr_red, htr_M, Matrix.trace_mul_comm, trace_mul_eq_ofReal_qExpect hρj.isHermitian hM2_herm]

/-- **Lemma**: for all pairs `e₁, e₂ : Fin k ↪o Fin n`
of `k`-subsets, the pair covariance of centred local operators is nonnegative. -/
theorem pair_covariance_nonneg {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) (hK_perm : IsPermInvariant K) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (e₁ e₂ : Fin k ↪o Fin n) :
    0 ≤ RCLike.re (ρ.kroneckerPower (Fin n) *
      (centredKernelLift n K ρ e₁ * centredKernelLift n K ρ e₂)).trace := by
  obtain ⟨r, hr, heq⟩ := pair_covariance_trace_eq_ofReal_nonneg hK hK_perm hρ e₁ e₂
  rw [heq]; simpa using hr

theorem norm_pair_covariance_eq_re {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) (hK_perm : IsPermInvariant K) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (e₁ e₂ : Fin k ↪o Fin n) :
    ‖(ρ.kroneckerPower (Fin n) *
        (centredKernelLift n K ρ e₁ * centredKernelLift n K ρ e₂)).trace‖ =
      RCLike.re (ρ.kroneckerPower (Fin n) *
        (centredKernelLift n K ρ e₁ * centredKernelLift n K ρ e₂)).trace := by
  obtain ⟨r, hr, heq⟩ := pair_covariance_trace_eq_ofReal_nonneg hK hK_perm hρ e₁ e₂
  rw [heq, Complex.norm_real, Real.norm_of_nonneg hr]; simp

/-! ### Connected Absolute Moments and Second-Order Variance -/

/-- Connected `r`-th absolute moment `A_r` of `\widetilde{U}_{n,k}`
(`\eqref{eq:connected_absolute_moment}`). -/
def connectedMoment (n k r : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) : ℝ :=
  by
    classical
    exact (Nat.choose n k : ℝ)⁻¹ ^ r * ∑ Λ : Fin r → (Fin k ↪o Fin n),
      if (intersectionGraph Λ).Connected then
        ‖(ρ.kroneckerPower (Fin n) *
          finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖
      else (0 : ℝ)

theorem connectedMoment_def (n k r : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) [DecidablePred fun Λ : Fin r → (Fin k ↪o Fin n) ↦
      (intersectionGraph Λ).Connected] :
    connectedMoment n k r K ρ = (Nat.choose n k : ℝ)⁻¹ ^ r * ∑ Λ : Fin r → (Fin k ↪o Fin n),
      if (intersectionGraph Λ).Connected then
        ‖(ρ.kroneckerPower (Fin n) *
          finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖
      else (0 : ℝ) := by
  classical
  simp only [connectedMoment]; congr 2; ext Λ; split_ifs <;> rfl

/-- Total unconstrained `r`-th absolute moment `B_r` of `\widetilde{U}_{n,k}`. -/
def totalAbsMoment (n k r : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ ^ r * ∑ Λ : Fin r → (Fin k ↪o Fin n),
    ‖(ρ.kroneckerPower (Fin n) *
      finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖

theorem totalAbsMoment_def (n k r : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    totalAbsMoment n k r K ρ = (Nat.choose n k : ℝ)⁻¹ ^ r * ∑ Λ : Fin r → (Fin k ↪o Fin n),
      ‖(ρ.kroneckerPower (Fin n) *
        finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖ :=
  rfl

theorem connectedMoment_nonneg (n k r : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) : 0 ≤ connectedMoment n k r K ρ := by
  classical
  rw [connectedMoment_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun Λ _ ↦ by split_ifs <;> positivity)

theorem totalAbsMoment_nonneg (n k r : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) : 0 ≤ totalAbsMoment n k r K ρ := by
  rw [totalAbsMoment_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

@[simp]
theorem connectedMoment_zero_eq_zero (n k : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) : connectedMoment n k 0 K ρ = 0 := by
  classical
  rw [connectedMoment_def]
  have hnot : ∀ Λ : Fin 0 → (Fin k ↪o Fin n), ¬ (intersectionGraph Λ).Connected := fun _ h ↦
    Fin.elim0 (Classical.choice h.nonempty)
  simp [hnot]

/-- The first-order connected moment vanishes: `A_1 = 0`. -/
@[simp]
theorem connectedMoment_one_eq_zero (n k : ℕ) {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    connectedMoment n k 1 K ρ = 0 := by
  classical
  rw [connectedMoment_def]
  rw [Finset.sum_eq_zero fun Λ _ ↦ by
    rw [finMatProd_succ, finMatProd_zero, Matrix.mul_one, Matrix.trace_mul_comm,
      trace_centredKernelLift_mul_kroneckerPower_eq_zero hK hρ (Λ 0), norm_zero, ite_self],
    mul_zero]

private lemma connected_intersectionGraph_fin2_iff {k n : ℕ} (Λ : Fin 2 → (Fin k ↪o Fin n)) :
    (intersectionGraph Λ).Connected ↔ ¬ Disjoint (supportFinset (Λ 0)) (supportFinset (Λ 1)) := by
  refine ⟨fun h ↦ ?_, fun hnd ↦ ?_⟩
  · obtain ⟨w⟩ := h.preconnected 0 1
    cases w with
    | @cons _ v _ hadj _ =>
      have hv1 : v = 1 := by fin_cases v <;> [exact absurd hadj.ne (by decide); rfl]
      subst hv1; exact ((intersectionGraph_adj Λ 0 1).mp hadj).2
  · have hadj : (intersectionGraph Λ).Adj 0 1 := (intersectionGraph_adj Λ 0 1).mpr ⟨by decide, hnd⟩
    have hreach : ∀ v : Fin 2, (intersectionGraph Λ).Reachable 0 v := fun v ↦ by
      fin_cases v <;> [exact SimpleGraph.Reachable.refl 0; exact hadj.reachable]
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- **Exact second-order contribution**:
`A_2 = Var_{ρ^{⊗ n}}(U_{n,k})`. -/
theorem second_moment_variance {n k : ℕ} (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    connectedMoment n k 2 K ρ = qVar (ρ.kroneckerPower (Fin n)) (uStat n K) := by
  classical
  rw [connectedMoment_def]
  have hprod (Λ : Fin 2 → (Fin k ↪o Fin n)) :
      finMatProd (fun i : Fin 2 ↦ centredKernelLift n K ρ (Λ i)) =
        centredKernelLift n K ρ (Λ 0) * centredKernelLift n K ρ (Λ 1) := by
    rw [finMatProd_succ, finMatProd_succ, finMatProd_zero, Matrix.mul_one]; rfl
  have hterm (Λ : Fin 2 → (Fin k ↪o Fin n)) : (if (intersectionGraph Λ).Connected then
      ‖(ρ.kroneckerPower (Fin n) *
        finMatProd (fun i : Fin 2 ↦ centredKernelLift n K ρ (Λ i))).trace‖ else 0) =
      RCLike.re (ρ.kroneckerPower (Fin n) *
        (centredKernelLift n K ρ (Λ 0) * centredKernelLift n K ρ (Λ 1))).trace := by
    rw [hprod]; by_cases hconn : (intersectionGraph Λ).Connected
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hconn h)]
      exact norm_pair_covariance_eq_re hK hK_perm hρ (Λ 0) (Λ 1)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hconn)]
      rw [connected_intersectionGraph_fin2_iff, not_not] at hconn
      rw [trace_centredKernelLift_mul_of_disjoint hK hρ hconn, map_zero]
  simp_rw [hterm]
  let eFin2 : (Fin 2 → (Fin k ↪o Fin n)) ≃ (Fin k ↪o Fin n) × (Fin k ↪o Fin n) :=
    ⟨fun Λ ↦ (Λ 0, Λ 1), fun p ↦ Fin.cases p.1 (fun _ ↦ p.2),
      fun Λ ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
  have hsplit := Fintype.sum_equiv eFin2
    (fun Λ : Fin 2 → (Fin k ↪o Fin n) ↦ RCLike.re (ρ.kroneckerPower (Fin n) *
      (centredKernelLift n K ρ (Λ 0) * centredKernelLift n K ρ (Λ 1))).trace)
    (fun p : (Fin k ↪o Fin n) × (Fin k ↪o Fin n) ↦ RCLike.re (ρ.kroneckerPower (Fin n) *
      (centredKernelLift n K ρ p.1 * centredKernelLift n K ρ p.2)).trace) fun _ ↦ rfl
  have hsum_mul : (∑ e : Fin k ↪o Fin n, liftSubset e.toEmbedding (centredKernel K ρ)) ^ 2 =
      ∑ e₁ : Fin k ↪o Fin n, ∑ e₂ : Fin k ↪o Fin n,
        centredKernelLift n K ρ e₁ * centredKernelLift n K ρ e₂ := by
    rw [sq]; simp_rw [Finset.sum_mul, Finset.mul_sum, centredKernelLift_def]
  rw [hsplit, Fintype.sum_prod_type, qVar_uStat_eq_qExpect_centredUStat_sq hkn K hρ, qExpect_def,
    centredUStat_def, uStat_def, smul_pow, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_mul_comm, hsum_mul, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_sum, sq]

/-! ### Spectral Norm Bounds and Spanning-Tree Moment Bound -/

/-- Lifting a `k`-copy operator to `n` copies does not increase its `ℓ²` operator norm. -/
theorem l2_opNorm_liftSubset_le {m n : ℕ} (e : Fin m ↪ Fin n)
    (K : Matrix (Fin m → d) (Fin m → d) ℂ) : ‖liftSubset e K‖ ≤ ‖K‖ := by
  classical
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun x ↦ ?_
  let sp := splitSubsetEquiv (d := d) e
  have hsp (u : Fin m → d) (v : {j : Fin n // j ∉ Set.range e} → d) :
      sp.symm (u, v) ∘ e = u ∧
        (fun j : {j : Fin n // j ∉ Set.range e} ↦ sp.symm (u, v) j.1) = v :=
    ⟨congrArg Prod.fst (sp.apply_symm_apply (u, v)),
      congrArg Prod.snd (sp.apply_symm_apply (u, v))⟩
  have hsplit (u₁ u₂ : Fin m → d) (v₁ v₂ : {j : Fin n // j ∉ Set.range e} → d) :
      liftSubset e K (sp.symm (u₁, v₁)) (sp.symm (u₂, v₂)) = if v₁ = v₂ then K u₁ u₂ else 0 := by
    rw [liftSubset_apply, (hsp u₁ v₁).1, (hsp u₂ v₂).1]
    have hiff : (∀ j : Fin n, j ∉ Set.range e → sp.symm (u₁, v₁) j = sp.symm (u₂, v₂) j) ↔
        v₁ = v₂ :=
      ⟨fun h ↦ funext fun j ↦ by
          rw [← congrFun (hsp u₁ v₁).2 j, ← congrFun (hsp u₂ v₂).2 j]; exact h j.1 j.2,
        fun h j hj ↦ by
          have := congrFun h ⟨j, hj⟩
          rwa [← congrFun (hsp u₁ v₁).2 ⟨j, hj⟩, ← congrFun (hsp u₂ v₂).2 ⟨j, hj⟩] at this⟩
    split_ifs with ha hb hb <;>
      first | rfl | exact absurd (hiff.mp ha) hb | exact absurd (hiff.mpr hb) ha
  let y := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n → d) (liftSubset e K) x
  have hy_val (u : Fin m → d) (v : {j : Fin n // j ∉ Set.range e} → d) :
      y.ofLp (sp.symm (u, v)) = (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m → d) K
        (WithLp.toLp 2 fun u' : Fin m → d ↦ x.ofLp (sp.symm (u', v)))).ofLp u := by
    simp only [y, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [← sp.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_; simp_rw [hsplit]
    rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by simp [hv'.symm]) (by simp)]; simp
  have hsq : ‖y‖ ^ 2 ≤ (‖K‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← sp.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ v : {j : Fin n // j ∉ Set.range e} → d,
          ∑ u : Fin m → d, ‖y.ofLp (sp.symm (u, v))‖ ^ 2
        ≤ ∑ v : {j : Fin n // j ∉ Set.range e} → d,
            ‖K‖ ^ 2 * ∑ u : Fin m → d, ‖x.ofLp (sp.symm (u, v))‖ ^ 2 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          let xv : EuclideanSpace ℂ (Fin m → d) :=
            WithLp.toLp 2 fun u' : Fin m → d ↦ x.ofLp (sp.symm (u', v))
          have h1 : (∑ u : Fin m → d, ‖y.ofLp (sp.symm (u, v))‖ ^ 2) =
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m → d) K xv‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hy_val u v]
          have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m → d) K xv‖ ≤ ‖K‖ * ‖xv‖ := by
            simpa [Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m → d) K).le_opNorm xv
          rw [h1, ← EuclideanSpace.norm_sq_eq xv, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (‖K‖ * ‖x‖) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← Fintype.sum_prod_type'
            (fun u v ↦ ‖x.ofLp (sp.symm (u, v))‖ ^ 2),
            sp.symm.sum_comp (fun z ↦ ‖x.ofLp z‖ ^ 2), ← EuclideanSpace.norm_sq_eq, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (norm_nonneg K) (norm_nonneg x))).mp hsq

/-- Hölder trace inequality `‖Tr[σ A]‖ ≤ ‖A‖` for any density matrix `σ`. -/
theorem norm_trace_density_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.IsDensityMatrix) (A : Matrix α α ℂ) :
    ‖(σ * A).trace‖ ≤ ‖A‖ := by
  let U : Matrix α α ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hspec : σ = U * Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hσ.isHermitian.spectral_theorem
  have htr : (σ * A).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) * (Uᴴ * A * U)).trace := by
    rw [congrArg (· * A) hspec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have hU_le : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, ← Matrix.star_eq_conjTranspose,
        Unitary.coe_star_mul_self hσ.isHermitian.eigenvectorUnitary]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUh_le : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hUAU_le : ‖Uᴴ * A * U‖ ≤ ‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUh_le))
      (norm_nonneg _)).trans (mul_le_of_le_one_right (norm_nonneg _) hU_le))
  have hsum_lam : ∑ i : α, hσ.isHermitian.eigenvalues i = 1 := by
    have h := congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ.trace, Complex.one_re, Complex.re_sum] at h; simpa using h.symm
  rw [htr]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply]
  calc ‖∑ i : α, (hσ.isHermitian.eigenvalues i : ℂ) * (Uᴴ * A * U) i i‖
      ≤ ∑ i : α, ‖(hσ.isHermitian.eigenvalues i : ℂ) * (Uᴴ * A * U) i i‖ := norm_sum_le _ _
    _ = ∑ i : α, hσ.isHermitian.eigenvalues i * ‖(Uᴴ * A * U) i i‖ := Finset.sum_congr rfl
        fun i _ ↦ by rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hσ.posSemidef.eigenvalues_nonneg i)]
    _ ≤ ∑ i : α, hσ.isHermitian.eigenvalues i * ‖A‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hUAU_le)
          (hσ.posSemidef.eigenvalues_nonneg i)
    _ = ‖A‖ := by rw [← Finset.sum_mul, hsum_lam, one_mul]

/-- Centred local kernel norm bound: `‖centredKernel K ρ‖ ≤ 2 * ‖K‖`. -/
theorem l2_opNorm_centredKernel_le {k : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) : ‖centredKernel K ρ‖ ≤ 2 * ‖K‖ := by
  have hq : |qExpect (ρ.kroneckerPower (Fin k)) K| ≤ ‖K‖ := by
    rw [qExpect_def, RCLike.re_eq_complex_re, Matrix.trace_mul_comm]
    exact (Complex.abs_re_le_norm _).trans
      (norm_trace_density_mul_le (kroneckerPower_isDensityMatrix hρ) K)
  have hsmul : ‖(qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) •
      (1 : Matrix (Fin k → d) (Fin k → d) ℂ)‖ ≤ ‖K‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hq Matrix.l2_opNorm_one_le (norm_nonneg _) (norm_nonneg K)).trans_eq
      (mul_one _)
  rw [centredKernel_def]
  exact (norm_sub_le _ _).trans ((add_le_add_right hsmul _).trans_eq (by ring))

private lemma l2_opNorm_finMatProd_le {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {r : ℕ} (B : Fin r → Matrix α α ℂ), ‖finMatProd B‖ ≤ ∏ i : Fin r, ‖B i‖
  | 0, _ => by
    rw [finMatProd_zero, Finset.univ_eq_empty, Finset.prod_empty]; exact Matrix.l2_opNorm_one_le
  | r + 1, B => by
    rw [finMatProd_succ, Fin.prod_univ_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_finMatProd_le (Fin.tail B)) (norm_nonneg _))

/-- **Spanning-tree bound for connected absolute moments**: for `1 ≤ k ≤ n`, `2 ≤ r`, and any
density
matrix `ρ`, `A_r ≤ (2^r r^{r-2} k^{2r-2} ‖K‖^r) / n^{r-1}`. -/
theorem spanning_tree_connected_moment {n k r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 2 ≤ r)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    connectedMoment n k r K ρ ≤
      (2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * ‖K‖ ^ r) / (n : ℝ) ^ (r - 1) := by
  classical
  rw [connectedMoment_def]
  let E := Finset.univ.filter fun Λ : Fin r → (Fin k ↪o Fin n) ↦ (intersectionGraph Λ).Connected
  have hterm (Λ : Fin r → (Fin k ↪o Fin n)) : ‖(ρ.kroneckerPower (Fin n) *
      finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖ ≤ (2 * ‖K‖) ^ r := by
    refine (norm_trace_density_mul_le (kroneckerPower_isDensityMatrix hρ) _).trans
      ((l2_opNorm_finMatProd_le _).trans ?_)
    exact (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦
      (l2_opNorm_liftSubset_le (Λ i).toEmbedding _).trans
        (l2_opNorm_centredKernel_le K hρ)).trans_eq (by simp)
  have hsum : (∑ Λ : Fin r → (Fin k ↪o Fin n), if (intersectionGraph Λ).Connected then
      ‖(ρ.kroneckerPower (Fin n) *
        finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖ else 0) ≤
      (E.card : ℝ) * (2 * ‖K‖) ^ r := by
    rw [← Finset.sum_filter (s := Finset.univ)]
    exact (Finset.sum_le_sum fun Λ _ ↦ hterm Λ).trans_eq (by simp [E, nsmul_eq_mul])
  calc (Nat.choose n k : ℝ)⁻¹ ^ r * (∑ Λ : Fin r → (Fin k ↪o Fin n),
        if (intersectionGraph Λ).Connected then ‖(ρ.kroneckerPower (Fin n) *
          finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖ else 0)
      ≤ (Nat.choose n k : ℝ)⁻¹ ^ r * ((E.card : ℝ) * (2 * ‖K‖) ^ r) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((2 * ‖K‖ / (n.choose k : ℝ)) ^ r) * (E.card : ℝ) := by rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ (2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * ‖K‖ ^ r) / (n : ℝ) ^ (r - 1) :=
          connectedIntersectionGraph_normalized_bound hk hkn hr (norm_nonneg K)

/-! ### Component Expansion and Variance-Sensitive MGF Bound -/

private lemma list_map_finRange_eq_finMatProd {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {r : ℕ} (A : Fin r → Matrix α α ℂ), ((List.finRange r).map A).prod = finMatProd A
  | 0, _ => by simp
  | r + 1, A => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, finMatProd_succ,
      ← list_map_finRange_eq_finMatProd (Fin.tail A)]; rfl

private lemma list_filter_finRange_eq_list_ofFn {r : ℕ} (C : Finset (Fin r)) :
    (List.finRange r).filter (fun i ↦ decide (i ∈ C)) =
      List.ofFn (fun j : Fin C.card ↦ C.orderEmbOfFin rfl j) := by
  have hnodup := (List.nodup_finRange r).filter (fun i ↦ decide (i ∈ C))
  have hpair := ((List.pairwise_lt_finRange r).imp fun h ↦ h.le).filter (fun i ↦ decide (i ∈ C))
  have htoFinset : ((List.finRange r).filter (fun i ↦ decide (i ∈ C))).toFinset = C := by
    ext x; simp
  have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rw [htoFinset] at hsort
  rw [← hsort, ← Finset.listMap_orderEmbOfFin_finRange C rfl, List.ofFn_eq_map]

private lemma list_map_prod_split {r : ℕ} {M : Type*} [Monoid M] (A : Fin r → M)
    (S : Finset (Fin r)) :
    ∀ L : List (Fin r), (∀ i ∈ L, i ∈ S → ∀ j ∈ L, j ∉ S → Commute (A i) (A j)) →
      (L.map A).prod = ((L.filter (fun i ↦ decide (i ∈ S))).map A).prod *
        ((L.filter (fun i ↦ !decide (i ∈ S))).map A).prod
  | [], _ => by simp
  | x :: xs, hcomm => by
    have ih := list_map_prod_split A S xs fun i hi hiS j hj hjS ↦
      hcomm i (List.mem_cons_of_mem _ hi) hiS j (List.mem_cons_of_mem _ hj) hjS
    by_cases hx : x ∈ S
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hx, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ih, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hx, decide_false, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, ih]
      have hcx : Commute (A x) ((xs.filter (fun i ↦ decide (i ∈ S))).map A).prod := by
        refine Commute.list_prod_right _ _ fun y hy ↦ ?_
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
        obtain ⟨i, ⟨hixs, hiS⟩, rfl⟩ := hy
        exact (hcomm i (List.mem_cons_of_mem _ hixs) hiS x List.mem_cons_self hx).symm
      rw [← mul_assoc, hcx.eq, mul_assoc]

private lemma list_filter_commute_of_disjoint_parts {r : ℕ} {M : Type*} [Monoid M]
    (A : Fin r → M) (L : List (Fin r)) (parts : Finset (Finset (Fin r)))
    (hcomm : ∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → ∀ i ∈ C₁, ∀ j ∈ C₂, Commute (A i) (A j)) :
    (parts : Set (Finset (Fin r))).Pairwise
      (Function.onFun Commute fun C ↦ ((L.filter (fun i ↦ decide (i ∈ C))).map A).prod) := by
  intro C₁ h₁ C₂ h₂ hne
  refine Commute.list_prod_left _ _ fun a ha ↦ Commute.list_prod_right _ _ fun b hb ↦ ?_
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ha hb
  obtain ⟨i, ⟨_, hi⟩, rfl⟩ := ha; obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hb
  exact hcomm C₁ h₁ C₂ h₂ hne i hi j hj

private lemma prod_filter_biUnion_eq_noncommProd {r : ℕ} {M : Type*} [Monoid M]
    (A : Fin r → M) (L : List (Fin r)) :
    ∀ (parts : Finset (Finset (Fin r))), (parts : Set (Finset (Fin r))).PairwiseDisjoint id →
      (hcomm : ∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → ∀ i ∈ C₁, ∀ j ∈ C₂, Commute (A i) (A j)) →
      ((L.filter (fun i ↦ decide (i ∈ parts.biUnion id))).map A).prod =
        parts.noncommProd (fun C ↦ ((L.filter (fun i ↦ decide (i ∈ C))).map A).prod)
          (list_filter_commute_of_disjoint_parts A L parts hcomm) := by
  classical
  intro parts hdisj hcomm
  induction parts using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert C₀ parts' hC₀ ih =>
    have hdisj' := hdisj.subset (Finset.subset_insert _ _)
    have hcomm' : ∀ C₁ ∈ parts', ∀ C₂ ∈ parts', C₁ ≠ C₂ →
        ∀ i ∈ C₁, ∀ j ∈ C₂, Commute (A i) (A j) := fun C₁ h₁ C₂ h₂ hne ↦
      hcomm C₁ (Finset.mem_insert_of_mem h₁) C₂ (Finset.mem_insert_of_mem h₂) hne
    have hcomm_L : ∀ i ∈ L.filter (fun i ↦ decide (i ∈ (insert C₀ parts').biUnion id)), i ∈ C₀ →
        ∀ j ∈ L.filter (fun i ↦ decide (i ∈ (insert C₀ parts').biUnion id)),
          j ∉ C₀ → Commute (A i) (A j) := by
      intro i _ hi j hjL hj
      simp only [List.mem_filter, decide_eq_true_eq, Finset.biUnion_insert, Finset.mem_union] at hjL
      rcases hjL.2 with hjC₀ | hjP
      · exact absurd hjC₀ hj
      · obtain ⟨C₂, hC₂, hjC₂⟩ := Finset.mem_biUnion.mp hjP
        exact hcomm C₀ (Finset.mem_insert_self _ _) C₂ (Finset.mem_insert_of_mem hC₂)
          (fun h ↦ hC₀ (h ▸ hC₂)) i hi j hjC₂
    have hf1 : (L.filter (fun i ↦ decide (i ∈ (insert C₀ parts').biUnion id))).filter
        (fun i ↦ decide (i ∈ C₀)) = L.filter (fun i ↦ decide (i ∈ C₀)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun i _ ↦ by by_cases hi : i ∈ C₀ <;> simp [hi, Finset.mem_biUnion]
    have hf2 : (L.filter (fun i ↦ decide (i ∈ (insert C₀ parts').biUnion id))).filter
        (fun i ↦ !decide (i ∈ C₀)) = L.filter (fun i ↦ decide (i ∈ parts'.biUnion id)) := by
      rw [List.filter_filter]; refine List.filter_congr fun i _ ↦ ?_
      by_cases hi0 : i ∈ C₀
      · have hnot : i ∉ parts'.biUnion id := fun hip ↦ by
          obtain ⟨C₂, hC₂, hiC₂⟩ := Finset.mem_biUnion.mp hip
          exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem hC₂) (fun h ↦ hC₀ (h ▸ hC₂))) hi0 hiC₂
        simp [hi0, hnot]
      · simp [hi0]
    rw [list_map_prod_split A C₀ _ hcomm_L, hf1, hf2, ih hdisj' hcomm']
    exact (Finset.noncommProd_insert_of_notMem parts' C₀
      (fun C ↦ ((L.filter (fun i ↦ decide (i ∈ C))).map A).prod)
      (list_filter_commute_of_disjoint_parts A L (insert C₀ parts') hcomm) hC₀).symm

private lemma trace_noncommProd_supported_of_pairwiseDisjoint {n : ℕ} {ρ : Matrix d d ℂ}
    (hρ : ρ.trace = 1) {ι : Type*} (P : ι → Matrix (Fin n → d) (Fin n → d) ℂ)
    (S : ι → Finset (Fin n)) (hsupp : ∀ x, IsSupportedOn (S x) (P x)) (s : Finset ι)
    (hdisj : (s : Set ι).PairwiseDisjoint S)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute P)) :
    IsSupportedOn (s.biUnion S) (s.noncommProd P hcomm) ∧
      (s.noncommProd P hcomm * ρ.kroneckerPower (Fin n)).trace =
        ∏ x ∈ s, (P x * ρ.kroneckerPower (Fin n)).trace := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using isSupportedOn_one (d := d) (n := n) ∅, ?_⟩
    rw [Finset.noncommProd_empty, Finset.prod_empty, Matrix.one_mul,
      trace_kroneckerPower_eq_one n hρ]
  | insert a s ha ih =>
    obtain ⟨ih_supp, ih_tr⟩ := ih (hdisj.subset (Finset.subset_insert _ _))
      (hcomm.mono (Finset.subset_insert _ _))
    have hdisj_a : Disjoint (S a) (s.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun x hx ↦ hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hx)
        (fun h ↦ ha (h ▸ hx))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.biUnion_insert,
      Finset.prod_insert ha]
    exact ⟨isSupportedOn_mul (hsupp a) ih_supp,
      by rw [trace_mul_kroneckerPower_of_disjoint hdisj_a hρ (hsupp a) ih_supp, ih_tr]⟩

private lemma isSupportedOn_finMatProd {n k r : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) (Λ : Fin r → (Fin k ↪o Fin n)) :
    IsSupportedOn (Finset.univ.biUnion fun i ↦ supportFinset (Λ i))
      (finMatProd (fun i ↦ centredKernelLift n K ρ (Λ i))) := by
  induction r with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.biUnion_empty, finMatProd_zero]; exact isSupportedOn_one ∅
  | succ r ih =>
    rw [finMatProd_succ]; refine isSupportedOn_mono ?_
      (isSupportedOn_mul (isSupportedOn_centredKernelLift K ρ (Λ 0)) (ih (fun i ↦ Λ i.succ)))
    intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with hx0 | ⟨i, hi⟩ <;> [exact ⟨0, hx0⟩; exact ⟨i.succ, hi⟩]

private lemma connected_restrict_of_part {k n r : ℕ} (Λ : Fin r → (Fin k ↪o Fin n))
    {C : Finset (Fin r)} (hC_ne : C.Nonempty)
    (hC_comp : ∀ a ∈ C, ∀ b : Fin r, (intersectionGraph Λ).Reachable a b → b ∈ C)
    (hC_reach : ∀ a ∈ C, ∀ b ∈ C, (intersectionGraph Λ).Reachable a b) :
    (intersectionGraph (fun i : Fin C.card ↦ Λ (C.orderEmbOfFin rfl i))).Connected := by
  let ΛC : Fin C.card → (Fin k ↪o Fin n) := fun i ↦ Λ (C.orderEmbOfFin rfl i)
  have : Nonempty (Fin C.card) := Fin.pos_iff_nonempty.mp hC_ne.card_pos
  have hwalk_lift : ∀ {a b : Fin r} (w : (intersectionGraph Λ).Walk a b), a ∈ C →
      ∀ ia ib : Fin C.card, C.orderEmbOfFin rfl ia = a → C.orderEmbOfFin rfl ib = b →
        (intersectionGraph ΛC).Reachable ia ib := by
    intro a b w; induction w with
    | nil =>
      intro _ ia ib ha hb
      rw [(C.orderEmbOfFin rfl).injective (ha.trans hb.symm)]
    | @cons a m b hadj w' ih =>
      intro ha ia ib ha_eq hb_eq
      have hm : m ∈ C := hC_comp a ha m hadj.reachable
      obtain ⟨im, him⟩ : m ∈ Set.range (C.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      have hadjC : (intersectionGraph ΛC).Adj ia im := (intersectionGraph_adj ΛC ia im).mpr
        ⟨fun heq ↦ hadj.ne (by rw [← ha_eq, ← him, heq]),
          by simpa [ΛC, ha_eq, him] using ((intersectionGraph_adj Λ a m).mp hadj).2⟩
      exact hadjC.reachable.trans (ih hm im ib him hb_eq)
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hC_reach _ (C.orderEmbOfFin_mem rfl u) _ (C.orderEmbOfFin_mem rfl v)
  exact hwalk_lift w (C.orderEmbOfFin_mem rfl u) u v rfl rfl

/-- **Partition bound for unconstrained absolute moments** (`\eqref{eq:B_r_upper_bound}`):
`B_r ≤ ∑_{π ∈ P([r])} ∏_{C ∈ π} A_{|C|}`. -/
theorem totalAbsMoment_le_sum_finpartition (n k r : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    totalAbsMoment n k r K ρ ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin r)),
      ∏ C ∈ π.parts, connectedMoment n k C.card K ρ := by
  classical
  let reachSetoid (Λ : Fin r → (Fin k ↪o Fin n)) : Setoid (Fin r) :=
    ⟨(intersectionGraph Λ).Reachable,
      ⟨SimpleGraph.Reachable.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩⟩
  let partOf (Λ : Fin r → (Fin k ↪o Fin n)) : Finpartition (Finset.univ : Finset (Fin r)) :=
    Finpartition.ofSetoid (reachSetoid Λ)
  let blockProd (Λ : Fin r → (Fin k ↪o Fin n)) (C : Finset (Fin r)) :=
    finMatProd (fun j : Fin C.card ↦ centredKernelLift n K ρ (Λ (C.orderEmbOfFin rfl j)))
  have hnorm_factor (Λ : Fin r → (Fin k ↪o Fin n)) : ‖(ρ.kroneckerPower (Fin n) *
      finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖ =
      ∏ C ∈ (partOf Λ).parts, ‖(ρ.kroneckerPower (Fin n) * blockProd Λ C).trace‖ := by
    let A : Fin r → Matrix (Fin n → d) (Fin n → d) ℂ := fun i ↦ centredKernelLift n K ρ (Λ i)
    have hcomm : ∀ C₁ ∈ (partOf Λ).parts, ∀ C₂ ∈ (partOf Λ).parts, C₁ ≠ C₂ →
        ∀ i ∈ C₁, ∀ j ∈ C₂, Commute (A i) (A j) := by
      intro C₁ hC₁ C₂ hC₂ hne i hi j hj
      have hnot_reach : ¬ (intersectionGraph Λ).Reachable i j := fun hr ↦ by
        have hm := (Finpartition.mem_part_ofSetoid_iff_rel (s := reachSetoid Λ)).mpr hr.symm
        rw [(partOf Λ).part_eq_of_mem hC₂ hj] at hm
        exact hne ((partOf Λ).eq_of_mem_parts hC₁ hC₂ hi hm)
      have hdisj : Disjoint (supportFinset (Λ i)) (supportFinset (Λ j)) := by
        by_contra hnd; exact hnot_reach (((intersectionGraph_adj Λ i j).mpr
          ⟨fun heq ↦ hnot_reach (heq ▸ SimpleGraph.Reachable.refl i), hnd⟩).reachable)
      exact isSupportedOn_commute_of_disjoint hdisj
        (isSupportedOn_centredKernelLift K ρ (Λ i)) (isSupportedOn_centredKernelLift K ρ (Λ j))
    have hblock_eq (C : Finset (Fin r)) :
        ((List.finRange r).filter (fun i ↦ decide (i ∈ C)) |>.map A).prod = blockProd Λ C := by
      rw [list_filter_finRange_eq_list_ofFn, List.ofFn_eq_map, List.map_map]
      exact list_map_finRange_eq_finMatProd _
    have hblock_comm : ((partOf Λ).parts : Set (Finset (Fin r))).Pairwise
        (Function.onFun Commute (blockProd Λ)) := by
      intro C₁ h₁ C₂ h₂ hne; change Commute (blockProd Λ C₁) (blockProd Λ C₂)
      rw [← hblock_eq C₁, ← hblock_eq C₂]
      exact list_filter_commute_of_disjoint_parts A (List.finRange r) (partOf Λ).parts hcomm h₁ h₂
        hne
    have hprod_parts : finMatProd A = (partOf Λ).parts.noncommProd (blockProd Λ) hblock_comm := by
      rw [← list_map_finRange_eq_finMatProd]
      have hfilt_univ : ((List.finRange r).filter (fun i ↦
          decide (i ∈ (partOf Λ).parts.biUnion id))).map A = (List.finRange r).map A := by
        rw [(partOf Λ).biUnion_parts]; congr 1; exact List.filter_eq_self.mpr fun i _ ↦ by simp
      rw [← hfilt_univ, prod_filter_biUnion_eq_noncommProd A (List.finRange r) (partOf Λ).parts
        (partOf Λ).disjoint hcomm]
      exact Finset.noncommProd_congr rfl (fun C _ ↦ hblock_eq C) _
    let supp (C : Finset (Fin r)) : Finset (Fin n) := C.biUnion fun i ↦ supportFinset (Λ i)
    have hsupp_block (C : Finset (Fin r)) : IsSupportedOn (supp C) (blockProd Λ C) := by
      refine isSupportedOn_mono ?_ (isSupportedOn_finMatProd K ρ _)
      intro x hx; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨j, hj⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨C.orderEmbOfFin rfl j, C.orderEmbOfFin_mem rfl j, hj⟩
    have hsupp_disj : ((partOf Λ).parts : Set (Finset (Fin r))).PairwiseDisjoint supp := by
      intro C₁ hC₁ C₂ hC₂ hne; rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2; simp only [supp, Finset.mem_biUnion] at hx1 hx2
      obtain ⟨i, hi, hxi⟩ := hx1; obtain ⟨j, hj, hxj⟩ := hx2
      have hadj : (intersectionGraph Λ).Adj i j := (intersectionGraph_adj Λ i j).mpr
        ⟨fun heq ↦ hne ((partOf Λ).eq_of_mem_parts hC₁ hC₂ hi (heq ▸ hj)),
          Finset.not_disjoint_iff.mpr ⟨x, hxi, hxj⟩⟩
      have hmem := (Finpartition.mem_part_ofSetoid_iff_rel (s := reachSetoid Λ)).mpr hadj.reachable
      rw [(partOf Λ).part_eq_of_mem hC₁ hi] at hmem
      exact hne ((partOf Λ).eq_of_mem_parts hC₁ hC₂ hmem hj)
    have htr_prod := (trace_noncommProd_supported_of_pairwiseDisjoint hρ.trace (blockProd Λ) supp
      hsupp_block (partOf Λ).parts hsupp_disj hblock_comm).2
    rw [hprod_parts]; simp_rw [Matrix.trace_mul_comm (ρ.kroneckerPower (Fin n))]
    rw [htr_prod, norm_prod]
  have hpi_bound (π : Finpartition (Finset.univ : Finset (Fin r))) :
      (∑ Λ ∈ Finset.univ.filter (fun Λ : Fin r → (Fin k ↪o Fin n) ↦ partOf Λ = π),
          ∏ C ∈ π.parts, ‖(ρ.kroneckerPower (Fin n) * blockProd Λ C).trace‖) ≤
        ∏ C ∈ π.parts, ∑ ΛC : Fin C.card → (Fin k ↪o Fin n), if (intersectionGraph ΛC).Connected
          then ‖(ρ.kroneckerPower (Fin n) *
            finMatProd (fun j ↦ centredKernelLift n K ρ (ΛC j))).trace‖ else 0 := by
    let F := Π C : π.parts, (Fin C.1.card → (Fin k ↪o Fin n))
    let Φ : (Fin r → (Fin k ↪o Fin n)) → F := fun Λ C j ↦ Λ (C.1.orderEmbOfFin rfl j)
    have hΦ_inj : Function.Injective Φ := by
      intro Λ₁ Λ₂ h; funext i; obtain ⟨C, hC, hi⟩ := π.exists_mem (Finset.mem_univ i)
      obtain ⟨j, rfl⟩ : i ∈ Set.range (C.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      exact congrFun (congrFun h ⟨C, hC⟩) j
    let g (C : π.parts) (ΛC : Fin C.1.card → (Fin k ↪o Fin n)) : ℝ :=
      if (intersectionGraph ΛC).Connected then ‖(ρ.kroneckerPower (Fin n) *
        finMatProd (fun j ↦ centredKernelLift n K ρ (ΛC j))).trace‖ else 0
    have hterm_eq : ∀ Λ ∈ Finset.univ.filter (fun Λ ↦ partOf Λ = π),
        (∏ C ∈ π.parts, ‖(ρ.kroneckerPower (Fin n) * blockProd Λ C).trace‖) =
          ∏ C : π.parts, g C (Φ Λ C) := by
      intro Λ hΛ; have hπ : partOf Λ = π := (Finset.mem_filter.mp hΛ).2
      rw [← Finset.prod_coe_sort π.parts]; refine Finset.prod_congr rfl fun C _ ↦ ?_
      have hC_mem : C.1 ∈ (partOf Λ).parts := hπ.symm ▸ C.2
      have hconn : (intersectionGraph (Φ Λ C)).Connected :=
        connected_restrict_of_part Λ ((partOf Λ).nonempty_of_mem_parts hC_mem)
          (fun a ha b hr ↦ by rw [← (partOf Λ).part_eq_of_mem hC_mem ha]
                              exact (Finpartition.mem_part_ofSetoid_iff_rel
                                (s := reachSetoid Λ)).mpr hr)
          (fun a ha b hb ↦ by rw [← (partOf Λ).part_eq_of_mem hC_mem ha] at hb
                              exact (Finpartition.mem_part_ofSetoid_iff_rel
                                (s := reachSetoid Λ)).mp hb)
      simp only [g, Φ, blockProd]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hconn h)]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image
      (f := fun f : F ↦ ∏ C : π.parts, g C (f C)) (fun a _ b _ h ↦ hΦ_inj h)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun f _ _ ↦ Finset.prod_nonneg fun C _ ↦ by dsimp only [g]; split_ifs <;> positivity))
      |>.trans_eq (by rw [← Finset.prod_coe_sort π.parts]; exact (Fintype.prod_sum g).symm)
  rw [totalAbsMoment_def]
  have hpart_sum : (∑ Λ : Fin r → (Fin k ↪o Fin n), ‖(ρ.kroneckerPower (Fin n) *
      finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))).trace‖) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin r)),
        ∑ Λ ∈ Finset.univ.filter (fun Λ ↦ partOf Λ = π),
          ∏ C ∈ π.parts, ‖(ρ.kroneckerPower (Fin n) * blockProd Λ C).trace‖ := by
    simp_rw [hnorm_factor]; rw [← Finset.sum_fiberwise_of_maps_to (g := partOf)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun Λ hΛ ↦
      by rw [(Finset.mem_filter.mp hΛ).2]
  refine (mul_le_mul_of_nonneg_left (hpart_sum ▸ Finset.sum_le_sum fun π _ ↦ hpi_bound π)
    (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hpow : (Nat.choose n k : ℝ)⁻¹ ^ r = ∏ C ∈ π.parts, (Nat.choose n k : ℝ)⁻¹ ^ C.card := by
    rw [Finset.prod_pow_eq_pow_sum]; congr 1; simpa using π.sum_card_parts.symm
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun C _ ↦ (connectedMoment_def n k C.card K ρ).symm

private def orderedPartSum (a : ℕ → ℝ) (j r : ℕ) : ℝ :=
  ∑ f : Fin r → Fin j, ∏ i : Fin j, a (Finset.univ.filter (fun x : Fin r ↦ f x = i)).card

private lemma orderedPartSum_nonneg {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (j r : ℕ) :
    0 ≤ orderedPartSum a j r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ha _

private lemma orderedPartSum_zero_left (a : ℕ → ℝ) (r : ℕ) :
    orderedPartSum a 0 r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [orderedPartSum]
  | succ r =>
    have : IsEmpty (Fin (r + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
    simp [orderedPartSum]

private lemma orderedPartSum_succ_left (a : ℕ → ℝ) (j r : ℕ) :
    orderedPartSum a (j + 1) r =
      ∑ m ∈ Finset.range (r + 1), (Nat.choose r m : ℝ) * a m * orderedPartSum a j (r - m) := by
  classical
  let lastSet (f : Fin r → Fin (j + 1)) := Finset.univ.filter (fun x ↦ f x = Fin.last j)
  rw [orderedPartSum, ← Finset.sum_fiberwise_of_maps_to (g := lastSet) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hT_sum (T : Finset (Fin r)) :
      (∑ f ∈ Finset.univ.filter (fun f : Fin r → Fin (j + 1) ↦ lastSet f = T),
          ∏ i : Fin (j + 1), a (Finset.univ.filter (fun x : Fin r ↦ f x = i)).card) =
        a T.card * orderedPartSum a j (r - T.card) := by
    let eCard : ↥Tᶜ ≃ Fin (r - T.card) := (Fintype.equivFin ↥Tᶜ).trans
      (finCongr (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]))
    let S_T := Finset.univ.filter fun f : Fin r → Fin (j + 1) ↦ lastSet f = T
    let eT : (Fin (r - T.card) → Fin j) ≃ ↥S_T :=
      { toFun := fun g ↦ ⟨fun x ↦ if hx : x ∈ T then Fin.last j else
            (g (eCard ⟨x, Finset.mem_compl.mpr hx⟩)).castSucc, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              ext x; simp only [lastSet, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs with hx
              · simp [hx]
              · refine ⟨fun h ↦ ?_, fun hxT ↦ absurd hxT hx⟩
                have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv
                exact absurd hv (g (eCard ⟨x, Finset.mem_compl.mpr hx⟩)).isLt.ne⟩⟩
        invFun := fun f y ↦ ⟨(f.1 (eCard.symm y).1).1, by
          have hne : f.1 (eCard.symm y).1 ≠ Fin.last j := fun h ↦ by
            have hxmem : (eCard.symm y).1 ∈ lastSet f.1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [(Finset.mem_filter.mp f.2).2] at hxmem
            exact Finset.mem_compl.mp (eCard.symm y).2 hxmem
          have hlt := (f.1 (eCard.symm y).1).isLt
          have hvn : (f.1 (eCard.symm y).1).1 ≠ j := fun h ↦ hne (Fin.ext h)
          omega⟩
        left_inv := fun g ↦ by ext y; simp [Finset.mem_compl.mp (eCard.symm y).2]
        right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun x ↦ by
          dsimp only; split_ifs with hx
          · rw [← (Finset.mem_filter.mp hf).2, Finset.mem_filter] at hx; exact hx.2.symm
          · simp [eCard.symm_apply_apply] }
    have heT_apply (g : Fin (r - T.card) → Fin j) (x : Fin r) : (eT g).1 x =
        if hx : x ∈ T then Fin.last j else (g (eCard ⟨x, Finset.mem_compl.mpr hx⟩)).castSucc :=
      rfl
    rw [← Finset.sum_coe_sort S_T]
    refine (Fintype.sum_equiv eT.symm _ (fun g ↦ a T.card * ∏ i : Fin j,
        a (Finset.univ.filter (fun y : Fin (r - T.card) ↦ g y = i)).card)
      fun f ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    have hfg : f = eT (eT.symm f) := (eT.apply_symm_apply f).symm
    rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
    · change a (lastSet f.1).card = a T.card; rw [(Finset.mem_filter.mp f.2).2]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1
      refine Finset.card_bij (fun x hx ↦ eCard ⟨x, Finset.mem_compl.mpr fun hxT ↦ by
          have hxT' := hxT; rw [← (Finset.mem_filter.mp f.2).2, Finset.mem_filter] at hxT'
          have hv := congrArg Fin.val (hxT'.2.symm.trans (Finset.mem_filter.mp hx).2)
          simp only [Fin.val_last, Fin.val_castSucc] at hv; exact i.isLt.ne hv.symm⟩)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hf' := congrArg (fun p : ↥S_T ↦ p.1 x) hfg; rw [hf', heT_apply] at hx
          split_ifs at hx with hxT
          · have hv := congrArg Fin.val hx; simp at hv; exact absurd hv.symm i.isLt.ne
          · exact Fin.castSucc_injective j hx)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (eCard.injective h))
        (fun y hy ↦ ⟨(eCard.symm y).1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hf' := congrArg (fun p : ↥S_T ↦ p.1 (eCard.symm y).1) hfg
          rw [hf', heT_apply]
          split_ifs with hx
          · exact absurd hx (Finset.mem_compl.mp (eCard.symm y).2)
          · rw [eCard.apply_symm_apply y, hy]
        , by simp⟩)
  simp_rw [hT_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r + 1))
    (fun T _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin r))))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfilt : (Finset.univ.filter fun T : Finset (Fin r) ↦ T.card = m) =
      (Finset.univ : Finset (Fin r)).powersetCard m := by ext T; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_finpartition_le_orderedPartSum {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (j r : ℕ) :
    (j.factorial : ℝ) * ∑ π ∈ Finset.univ.filter
        (fun π : Finpartition (Finset.univ : Finset (Fin r)) ↦ π.parts.card = j),
        ∏ C ∈ π.parts, a C.card ≤ orderedPartSum a j r := by
  classical
  let S := Finset.univ.filter
    (fun π : Finpartition (Finset.univ : Finset (Fin r)) ↦ π.parts.card = j)
  let P := Σ π : ↥S, (Fin j ≃ π.1.parts)
  let toFun : P → (Fin r → Fin j) := fun p x ↦
    p.2.symm ⟨p.1.1.part x, p.1.1.part_mem.mpr (Finset.mem_univ x)⟩
  have hfiber (p : P) (i : Fin j) :
      Finset.univ.filter (fun x : Fin r ↦ toFun p x = i) = (p.2 i).1 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, toFun, Equiv.symm_apply_eq,
      Subtype.ext_iff]; exact Finpartition.part_eq_iff_mem p.1.1 (p.2 i).2
  have hinj : Function.Injective toFun := by
    rintro ⟨⟨π₁, h₁⟩, σ₁⟩ ⟨⟨π₂, h₂⟩, σ₂⟩ h
    have hpart_eq (i : Fin j) : (σ₁ i).1 = (σ₂ i).1 := by
      rw [← hfiber ⟨⟨π₁, h₁⟩, σ₁⟩ i, ← hfiber ⟨⟨π₂, h₂⟩, σ₂⟩ i, h]
    have hparts : π₁.parts = π₂.parts := by
      ext C; constructor <;> intro hC
      · obtain ⟨i, hi⟩ := σ₁.surjective ⟨C, hC⟩
        rw [show C = (σ₁ i).1 from (congrArg Subtype.val hi).symm, hpart_eq i]; exact (σ₂ i).2
      · obtain ⟨i, hi⟩ := σ₂.surjective ⟨C, hC⟩
        rw [show C = (σ₂ i).1 from (congrArg Subtype.val hi).symm, ← hpart_eq i]; exact (σ₁ i).2
    have hπ : π₁ = π₂ := Finpartition.ext hparts; subst hπ
    exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Equiv.ext fun i ↦ Subtype.ext (hpart_eq i)))
  have hP_sum : (∑ p : P, ∏ i : Fin j, a (Finset.univ.filter (fun x : Fin r ↦
      toFun p x = i)).card) = (j.factorial : ℝ) * ∑ π ∈ S, ∏ C ∈ π.parts, a C.card := by
    have hterm (p : P) : (∏ i : Fin j, a (Finset.univ.filter (fun x : Fin r ↦
        toFun p x = i)).card) = ∏ C ∈ p.1.1.parts, a C.card := by
      simp_rw [hfiber]; rw [← Finset.prod_coe_sort p.1.1.parts]
      exact Fintype.prod_equiv p.2 _ _ fun _ ↦ rfl
    simp_rw [hterm]; dsimp only [P]; rw [Fintype.sum_sigma]
    have hconst (π : ↥S) : (∑ _σ : Fin j ≃ π.1.parts, ∏ C ∈ π.1.parts, a C.card) =
        (j.factorial : ℝ) * ∏ C ∈ π.1.parts, a C.card := by
      let eqp := Equiv.equivCongr (Equiv.refl (Fin j)) ((Fintype.equivFin π.1.parts).trans
        (finCongr (by rw [Fintype.card_coe, (Finset.mem_filter.mp π.2).2])))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr eqp, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum]; congr 1
    exact Finset.sum_coe_sort S (fun π ↦ ∏ C ∈ π.parts, a C.card)
  rw [← hP_sum, orderedPartSum, ← Finset.sum_image (f := fun f : Fin r → Fin j ↦
      ∏ i : Fin j, a (Finset.univ.filter (fun x : Fin r ↦ f x = i)).card) (fun p _ q _ h ↦ hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun f _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ha _)

private lemma sum_range_scaledOrderedPartSum_le {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (ha : ∀ m, 0 ≤ a m) (t : ℝ) (N : ℕ) :
    ∀ j : ℕ, ∑ r ∈ Finset.range (N + 1), (|t| ^ r / (r.factorial : ℝ)) * orderedPartSum a j r ≤
        (∑ m ∈ Finset.Icc 2 N, |t| ^ m * a m / (m.factorial : ℝ)) ^ j
  | 0 => by
    simp_rw [orderedPartSum_zero_left]
    rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
  | j + 1 => by
    let b (m : ℕ) : ℝ := |t| ^ m * a m / (m.factorial : ℝ)
    let c (r' : ℕ) : ℝ := (|t| ^ r' / (r'.factorial : ℝ)) * orderedPartSum a j r'
    have hb_nonneg (m : ℕ) : 0 ≤ b m :=
      div_nonneg (mul_nonneg (by positivity) (ha m)) (by positivity)
    have hsplit (r : ℕ) : (|t| ^ r / (r.factorial : ℝ)) * orderedPartSum a (j + 1) r =
        ∑ m ∈ Finset.range (r + 1), b m * c (r - m) := by
      rw [orderedPartSum_succ_left, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (Nat.choose r m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) =
          (r.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
      dsimp only [b, c]; rw [show |t| ^ r = |t| ^ m * |t| ^ (r - m) by
        rw [← pow_add, Nat.add_sub_of_le hmr], ← hch]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (r - m)).ne',
        Nat.cast_ne_zero.mpr (Nat.choose_pos hmr).ne']
    simp_rw [hsplit]
    let S := (Finset.range (N + 1)).sigma (fun r ↦ Finset.range (r + 1))
    let Φ : (Σ _r : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
    have hΦ_inj : Set.InjOn Φ (S : Set (Σ _r : ℕ, ℕ)) := by
      rintro ⟨r₁, m₁⟩ h1 ⟨r₂, m₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, S] at h1 h2
      simp only [Φ, Prod.mk.injEq] at heq; obtain ⟨rfl, hrm⟩ := heq
      obtain rfl : r₁ = r₂ := (by omega); rfl
    have hΦ_mem : ∀ p ∈ S, Φ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
      rintro ⟨r, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, S] at hp
      simp only [Φ, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]; omega
    have hIcc : ∑ m ∈ Finset.range (N + 1), b m = ∑ m ∈ Finset.Icc 2 N, b m := by
      refine (Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)).symm
      · simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hm hnot
        have hm2 : m < 2 := by by_contra hle; exact absurd (hnot (by omega)) (by omega)
        interval_cases m <;> simp [b, ha0, ha1]
    calc (∑ r ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (r + 1), b m * c (r - m))
        = ∑ q ∈ S.image Φ, b q.1 * c q.2 := by
          rw [Finset.sum_sigma' (Finset.range (N + 1)) (fun r ↦ Finset.range (r + 1))
            (fun r m ↦ b m * c (r - m)),
            ← Finset.sum_image (f := fun q : ℕ × ℕ ↦ b q.1 * c q.2) hΦ_inj]
      _ ≤ ∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), b q.1 * c q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hΦ_mem) fun q _ _ ↦
            mul_nonneg (hb_nonneg q.1) (mul_nonneg (by positivity) (orderedPartSum_nonneg ha j q.2))
      _ = (∑ m ∈ Finset.range (N + 1), b m) * (∑ r' ∈ Finset.range (N + 1), c r') := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (∑ m ∈ Finset.Icc 2 N, b m) * (∑ m ∈ Finset.Icc 2 N, b m) ^ j := by
          rw [hIcc]; exact mul_le_mul_of_nonneg_left
            (sum_range_scaledOrderedPartSum_le ha0 ha1 ha t N j)
            (Finset.sum_nonneg fun m _ ↦ hb_nonneg m)
      _ = (∑ m ∈ Finset.Icc 2 N, b m) ^ (j + 1) := by rw [pow_succ']

private lemma sum_range_finpartition_le_exp {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (ha : ∀ m, 0 ≤ a m) (t : ℝ) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), (|t| ^ r / (r.factorial : ℝ)) *
        ∑ π : Finpartition (Finset.univ : Finset (Fin r)), ∏ C ∈ π.parts, a C.card ≤
      Real.exp (∑ m ∈ Finset.Icc 2 N, |t| ^ m * a m / (m.factorial : ℝ)) := by
  let S := ∑ m ∈ Finset.Icc 2 N, |t| ^ m * a m / (m.factorial : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ by have := ha m; positivity
  have hterm (r : ℕ) (hr : r ≤ N) :
      (∑ π : Finpartition (Finset.univ : Finset (Fin r)), ∏ C ∈ π.parts, a C.card) ≤
        ∑ j ∈ Finset.range (N + 1), (orderedPartSum a j r) / (j.factorial : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun π : Finpartition (Finset.univ : Finset (Fin r)) ↦ π.parts.card)
      (t := Finset.range (N + 1)) (fun π _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (π.card_parts_le_card.trans (by simpa using hr))))]
    exact Finset.sum_le_sum fun j _ ↦ (le_div_iff₀' (Nat.cast_pos.mpr
      (Nat.factorial_pos j))).mpr (sum_finpartition_le_orderedPartSum ha j r)
  calc ∑ r ∈ Finset.range (N + 1), (|t| ^ r / (r.factorial : ℝ)) *
          ∑ π : Finpartition (Finset.univ : Finset (Fin r)), ∏ C ∈ π.parts, a C.card
      ≤ ∑ r ∈ Finset.range (N + 1), (|t| ^ r / (r.factorial : ℝ)) *
          ∑ j ∈ Finset.range (N + 1), (orderedPartSum a j r) / (j.factorial : ℝ) :=
        Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
          (hterm r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (by positivity)
    _ = ∑ j ∈ Finset.range (N + 1), (∑ r ∈ Finset.range (N + 1),
          (|t| ^ r / (r.factorial : ℝ)) * orderedPartSum a j r) / (j.factorial : ℝ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_div]; simp_rw [mul_div_assoc']
    _ ≤ ∑ j ∈ Finset.range (N + 1), S ^ j / (j.factorial : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right
          (sum_range_scaledOrderedPartSum_le ha0 ha1 ha t N j) (by positivity)
    _ ≤ Real.exp S := Real.sum_le_exp_of_nonneg hS (N + 1)

private lemma sum_uStat_pow_eq {n k : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    ∀ r : ℕ, (centredUStat n K ρ) ^ r = ((Nat.choose n k : ℂ)⁻¹ ^ r) •
      ∑ Λ : Fin r → (Fin k ↪o Fin n), finMatProd (fun i : Fin r ↦ centredKernelLift n K ρ (Λ i))
  | 0 => by
    have : Unique (Fin 0 → (Fin k ↪o Fin n)) := Pi.uniqueOfIsEmpty _
    rw [pow_zero, pow_zero, one_smul, Fintype.sum_unique, finMatProd_zero]
  | r + 1 => by
    have ih := sum_uStat_pow_eq (n := n) K ρ r
    let eCons : (Fin k ↪o Fin n) × (Fin r → (Fin k ↪o Fin n)) ≃
        (Fin (r + 1) → (Fin k ↪o Fin n)) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun Λ ↦ (Λ 0, Fin.tail Λ),
        fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp), fun Λ ↦ Fin.cons_self_tail Λ⟩
    rw [pow_succ', ih, centredUStat_def, uStat_def, smul_mul_smul_comm, ← pow_succ']
    congr 1; simp_rw [← centredKernelLift_def]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv eCons _ _ fun ⟨e, Λ⟩ ↦ by rw [finMatProd_succ]; rfl

/-- **Component expansion MGF bound**:
for every `t : ℝ` such that `∑_{r ≥ 2} |t|^r / r! * A_r` is summable,
`Re Tr[ρ^{⊗ n} exp(t \widetilde{U}_{n,k})] ≤ exp(∑_{r ≥ 2} |t|^r / r! * A_r)`. -/
theorem mgf_le_exp_tsum_connectedMoment {n k : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (t : ℝ)
    (hsumm : Summable fun r : ℕ ↦
      if 2 ≤ r then |t| ^ r / (r.factorial : ℝ) * connectedMoment n k r K ρ else 0) :
    RCLike.re (ρ.kroneckerPower (Fin n) * NormedSpace.exp ((t : ℂ) • centredUStat n K ρ)).trace ≤
      Real.exp (∑' r : ℕ,
        if 2 ≤ r then |t| ^ r / (r.factorial : ℝ) * connectedMoment n k r K ρ else 0) := by
  let M : Matrix (Fin n → d) (Fin n → d) ℂ := (t : ℂ) • centredUStat n K ρ
  let trSeries (r : ℕ) : ℂ := ((r.factorial : ℂ)⁻¹) * (ρ.kroneckerPower (Fin n) * M ^ r).trace
  have hhasSum : HasSum trSeries (ρ.kroneckerPower (Fin n) * NormedSpace.exp M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine (hasSum_sum (s := Finset.univ) fun i _ ↦ hasSum_sum (s := Finset.univ) fun j _ ↦
      (Matrix.exp_series_hasSum_exp_apply M j i).mul_left
        (ρ.kroneckerPower (Fin n) i j)).congr_fun fun r ↦ ?_
    simp only [trSeries, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm_term (r : ℕ) :
      ‖trSeries r‖ ≤ (|t| ^ r / (r.factorial : ℝ)) * totalAbsMoment n k r K ρ := by
    rw [show trSeries r = ((t : ℂ) ^ r / (r.factorial : ℂ)) *
        (ρ.kroneckerPower (Fin n) * (centredUStat n K ρ) ^ r).trace by
      dsimp only [trSeries]; rw [show M ^ r = ((t : ℂ) ^ r) • (centredUStat n K ρ) ^ r from
        smul_pow (t : ℂ) _ r, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_uStat_pow_eq K ρ r, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul,
      norm_pow, norm_inv, Complex.norm_natCast, totalAbsMoment_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Matrix.mul_sum, Matrix.trace_sum]; exact norm_sum_le _ _
  have hpartial (N : ℕ) : ‖∑ r ∈ Finset.range (N + 1), trSeries r‖ ≤ Real.exp (∑' r : ℕ,
      if 2 ≤ r then |t| ^ r / (r.factorial : ℝ) * connectedMoment n k r K ρ else 0) := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ hnorm_term r)).trans
      ((Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (totalAbsMoment_le_sum_finpartition n k r K hρ) (by positivity)).trans
        ((sum_range_finpartition_le_exp (connectedMoment_zero_eq_zero n k K ρ)
          (connectedMoment_one_eq_zero n k hK hρ) (connectedMoment_nonneg n k · K ρ) t N).trans
          (Real.exp_le_exp.mpr ?_)))
    rw [show (∑ m ∈ Finset.Icc 2 N, |t| ^ m * connectedMoment n k m K ρ / (m.factorial : ℝ)) =
        ∑ m ∈ Finset.Icc 2 N, if 2 ≤ m then
          |t| ^ m / (m.factorial : ℝ) * connectedMoment n k m K ρ else 0 from
      Finset.sum_congr rfl fun m hm ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp hm).1 h)]; ring]
    exact hsumm.sum_le_tsum (Finset.Icc 2 N) fun r _ ↦ by
      split_ifs
      · exact mul_nonneg (by positivity) (connectedMoment_nonneg n k r K ρ)
      · exact le_rfl
  exact (RCLike.re_le_norm _).trans (le_of_tendsto
    ((hhasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).norm)
    (Filter.Eventually.of_forall hpartial))

private lemma var_sensitive_series_eq_mul_auxPenaltyPsi (k n : ℕ) (normO t : ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hO : 0 ≤ normO)
    (ht : (2 * Real.exp 1 * (k : ℝ) ^ 2 * |t| * normO) / (n : ℝ) < 1) :
    Summable (fun r : ℕ ↦ if 3 ≤ r then (|t| ^ r * 2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2)
      * normO ^ r) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) else 0) ∧
      (∑' r : ℕ, if 3 ≤ r then (|t| ^ r * 2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) *
        normO ^ r) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) else 0) =
      (n : ℝ) * auxPenaltyPsi k normO (|t| / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hrad : |(|t| / (n : ℝ))| * (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO) < 1 := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg t) hn_pos.le)]
    exact (show (|t| / (n : ℝ)) * (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO) =
      (2 * Real.exp 1 * (k : ℝ) ^ 2 * |t| * normO) / (n : ℝ) by ring).trans_lt ht
  let g (r : ℕ) : ℝ := if 3 ≤ r then (|t| ^ r * 2 ^ r * (r : ℝ) ^ (r - 2) *
    (k : ℝ) ^ (2 * r - 2) * normO ^ r) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) else 0
  have hshift (m : ℕ) : g (m + 3) = (n : ℝ) * auxPenaltyTerm k normO (|t| / (n : ℝ)) m := by
    have hm3 : 3 ≤ m + 3 := by omega
    simp only [g, hm3, ↓reduceIte, auxPenaltyTerm_def]
    rw [show 2 * (m + 3) - 2 = 2 * m + 4 by omega, show (m + 3) - 2 = m + 1 by omega,
      show (m + 3) - 1 = m + 2 by omega, div_pow, pow_succ' (n : ℝ) (m + 2)]
    field_simp [hn_pos.ne']
  have hs_g : Summable g := (summable_nat_add_iff 3).mp
    (by simp_rw [hshift]; exact (summable_auxPenaltyTerm hO hrad).mul_left (n : ℝ))
  refine ⟨hs_g, ?_⟩
  have hsum_add := hs_g.sum_add_tsum_nat_add 3
  rw [show ∑ i ∈ Finset.range 3, g i = 0 by simp [Finset.sum_range_succ, g], zero_add] at hsum_add
  rw [← hsum_add]; simp_rw [hshift, tsum_mul_left, auxPenaltyPsi_def]

/-- **Variance-sensitive exponential MGF bound**:
for `1 ≤ k ≤ n`, Hermitian permutation-invariant `K` with `0 < ‖K‖`, density matrix `ρ`, and
`(2 e k^2 |t| ‖K‖) / n < 1`,
`Re Tr[ρ^{⊗ n} exp(t \widetilde{U}_{n,k})] ≤ exp(t^2 Var(U_{n,k}) / 2 + n Ψ(|t|/n))`. -/
theorem var_sensitive_exponential_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hK_pos : 0 < ‖K‖) {t : ℝ}
    (ht : (2 * Real.exp 1 * (k : ℝ) ^ 2 * |t| * ‖K‖) / (n : ℝ) < 1) :
    RCLike.re (ρ.kroneckerPower (Fin n) * NormedSpace.exp ((t : ℂ) • centredUStat n K ρ)).trace ≤
      Real.exp (t ^ 2 * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) / 2 +
        (n : ℝ) * auxPenaltyPsi k ‖K‖ (|t| / (n : ℝ))) := by
  obtain ⟨hs_g, hsum_g⟩ := var_sensitive_series_eq_mul_auxPenaltyPsi k n ‖K‖ t hk hkn hK_pos.le ht
  let g (r : ℕ) : ℝ := if 3 ≤ r then (|t| ^ r * 2 ^ r * (r : ℝ) ^ (r - 2) *
    (k : ℝ) ^ (2 * r - 2) * ‖K‖ ^ r) / ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) else 0
  let u (r : ℕ) : ℝ := if 2 ≤ r then |t| ^ r / (r.factorial : ℝ) * connectedMoment n k r K ρ else 0
  have hu_le (m : ℕ) : u (m + 3) ≤ g (m + 3) := by
    have hm2 : 2 ≤ m + 3 := by omega
    simp only [u, g, hm2, show 3 ≤ m + 3 by omega, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (spanning_tree_connected_moment hk hkn hm2 K hρ)
      (by positivity)).trans_eq (by ring)
  have hu_nonneg (m : ℕ) : 0 ≤ u (m + 3) := by
    simp only [u, show 2 ≤ m + 3 by omega, ↓reduceIte]
    exact mul_nonneg (by positivity) (connectedMoment_nonneg n k _ K ρ)
  have hs_u_shift : Summable (fun m ↦ u (m + 3)) :=
    Summable.of_nonneg_of_le hu_nonneg hu_le ((summable_nat_add_iff 3).mpr hs_g)
  have hs_u : Summable u := (summable_nat_add_iff 3).mp hs_u_shift
  have hu_split := hs_u.sum_add_tsum_nat_add 3
  have hg_split := hs_g.sum_add_tsum_nat_add 3
  rw [show ∑ r ∈ Finset.range 3, u r = u 2 by simp [Finset.sum_range_succ, u]] at hu_split
  rw [show ∑ r ∈ Finset.range 3, g r = 0 by simp [Finset.sum_range_succ, g], zero_add] at hg_split
  have hu2 : u 2 = t ^ 2 * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) / 2 := by
    simp only [u, Nat.reduceLeDiff, ↓reduceIte, Nat.factorial_two, Nat.cast_ofNat, sq_abs,
      second_moment_variance hkn hK hK_perm hρ]; ring
  have htsum_le : (∑' r : ℕ, u r) ≤ t ^ 2 * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) / 2 +
      (n : ℝ) * auxPenaltyPsi k ‖K‖ (|t| / (n : ℝ)) := by
    rw [← hu_split, hu2, ← hsum_g, ← hg_split]
    exact add_le_add le_rfl (hs_u_shift.tsum_le_tsum hu_le ((summable_nat_add_iff 3).mpr hs_g))
  exact (mgf_le_exp_tsum_connectedMoment hK hρ t hs_u).trans (Real.exp_le_exp.mpr htsum_le)

/-- Explicit higher-order series form of Corollary `\label{col:var_sensitive_exponential_bound}`. -/
theorem var_sensitive_exponential_bound_tsum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hK_pos : 0 < ‖K‖) {t : ℝ}
    (ht : (2 * Real.exp 1 * (k : ℝ) ^ 2 * |t| * ‖K‖) / (n : ℝ) < 1) :
    RCLike.re (ρ.kroneckerPower (Fin n) * NormedSpace.exp ((t : ℂ) • centredUStat n K ρ)).trace ≤
      Real.exp (t ^ 2 * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) / 2 + ∑' r : ℕ, if 3 ≤ r then
        (|t| ^ r * 2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * ‖K‖ ^ r) /
          ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) else 0) := by
  obtain ⟨_, hsum_g⟩ := var_sensitive_series_eq_mul_auxPenaltyPsi k n ‖K‖ t hk hkn hK_pos.le ht
  rw [hsum_g]; exact var_sensitive_exponential_bound hk hkn hK hK_perm hρ hK_pos ht

end arxiv_2609_08745

end Papers
