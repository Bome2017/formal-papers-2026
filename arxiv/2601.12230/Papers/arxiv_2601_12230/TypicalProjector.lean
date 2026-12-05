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

public import Papers.arxiv_2601_12230.ProductTypicality

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Typical Projectors, Conditional Typical Projectors, and Hypergraph Edges

This module formalizes Lemmas 7–9, Eq. (29), and Appendix A.2 of `arXiv:2601.12230v1`:

- **Lemma 7**: `typicalProj` ($\Pi_{\rho,\alpha}^n$),
  projection, commutation, trace bounds, and Loewner upper bound.
- **Lemma 8**: `condTypicalProj`
  ($\Pi_{W,\alpha}^n(x^n)$) and Eqs. (26)–(28).
- **Eq. (29) (`\eqref{eq:edge_Q}`) & Lemma 9 (`\label{lem:Tr_Q_bound}`, Appendix A.2)**:
  hypergraph edge operator `edgeQ` ($Q_{x^n}$) with `re_trace_edgeQ_ge`, `re_trace_edgeQ_le_one`,
  and `edgeQ_le_smul_typicalProj`.

## Main declarations

- `Papers.arxiv_2601_12230.typicalProj`,
  `Papers.arxiv_2601_12230.condTypicalProj`,
  `Papers.arxiv_2601_12230.edgeQ`,
  `Papers.arxiv_2601_12230.re_trace_edgeQ_ge`,
  `Papers.arxiv_2601_12230.re_trace_edgeQ_le_one`,
  `Papers.arxiv_2601_12230.edgeQ_le_smul_typicalProj`
-/

public section

noncomputable section

open Matrix ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace MatrixOrder Papers.arxiv_2601_12230

namespace Papers.arxiv_2601_12230

/-! ### 2. Winter's Typical Projector $\Pi_{\rho,\alpha}^n$ (Lemma 7) -/

section Lemma7

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Winter's frequency-typical projector $\Pi_{\rho,\alpha}^n$ for a state `ρ : Matrix d d ℂ`,
deviation parameter `α : ℝ`, and blocklength `n : ℕ` with tolerance
$\delta = \frac{1}{e}\dim(\mathcal{H}) \alpha \sqrt{n}$. -/
def typicalProj (ρ : Matrix d d ℂ) (α : ℝ) (n : ℕ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  productTypicalProj (fun _ : Fin n ↦ ρ)
    ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n)

theorem typicalProj_def (ρ : Matrix d d ℂ) (α : ℝ) (n : ℕ) :
    typicalProj ρ α n =
      productTypicalProj (fun _ : Fin n ↦ ρ)
        ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n) := by rfl

/-- $\Pi_{\rho,\alpha}^n$ is an orthogonal projector. -/
theorem isStarProjection_typicalProj (ρ : Matrix d d ℂ) (α : ℝ) (n : ℕ) :
    IsStarProjection (typicalProj ρ α n) :=
  isStarProjection_productTypicalProj _ _

/-- $\Pi_{\rho,\alpha}^n$ commutes with $\rho^{\otimes n}$ whenever `ρ` is Hermitian. -/
theorem commute_typicalProj_tensorState {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (α : ℝ) (n : ℕ) : Commute (typicalProj ρ α n) (tensorState ρ n) := by
  rw [typicalProj_def, tensorState_def]
  exact commute_productTypicalProj_piKronecker (fun _ ↦ hρ) _

/-- Trace lower bound for $\Pi_{\rho,\alpha}^n$: for any density matrix `ρ` and `0 < α`,
$1 - \frac{\dim(\mathcal{H})}{\alpha^2} \le
\mathrm{Re}\mathrm{Tr}(\Pi_{\rho,\alpha}^n \rho^{\otimes n})$. -/
theorem re_trace_typicalProj_mul_tensorState_ge {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {α : ℝ} (hα : 0 < α) (n : ℕ) :
    1 - (Fintype.card d : ℝ) / α ^ 2 ≤
      RCLike.re (typicalProj ρ α n * tensorState ρ n).trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htr1 : RCLike.re (typicalProj ρ α 0 * tensorState ρ 0).trace = 1 := by
      have hH : ∀ _k : Fin 0, ρ.IsHermitian := fun k ↦ Fin.elim0 k
      rw [typicalProj_def, tensorState_def, re_trace_productTypicalProj_mul_piKronecker hH]
      have hsub : Finset.univ.filter
          (IsTypicalEigenTuple (fun _ : Fin 0 ↦ ρ) hH
            ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt (0 : ℕ))) = Finset.univ := by
        ext σ; simp [isTypicalEigenTuple_iff]
      rw [hsub]
      simp [Finset.prod_empty]
    rw [htr1]
    have hnonneg : 0 ≤ (Fintype.card d : ℝ) / α ^ 2 := by positivity
    linarith
  · have hd : 0 < (Fintype.card d : ℝ) := Nat.cast_pos.mpr (@Fintype.card_pos d _ hρ.nonempty)
    have hδ : 0 < (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n := by
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hexp : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
      positivity
    have hbd := re_trace_productTypicalProj_mul_piKronecker_ge (n := n) (fun _ ↦ hρ) hδ
    have heq :
        (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
            ((Real.exp 1) ^ 2 *
              ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n) ^ 2) =
          (Fintype.card d : ℝ) / α ^ 2 := by
      have hsqrt_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      calc (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Real.exp 1) ^ 2 * ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n) ^ 2)
          = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Real.exp 1 * (Real.exp 1)⁻¹) ^ 2 * (Fintype.card d : ℝ) ^ 2 * α ^ 2 *
                (Real.sqrt n) ^ 2) := by ring
        _ = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Fintype.card d : ℝ) ^ 2 * α ^ 2 * (n : ℝ)) := by
            rw [mul_inv_cancel₀ (Real.exp_ne_zero 1), one_pow, one_mul, hsqrt_sq]
        _ = (Fintype.card d : ℝ) / α ^ 2 := by field_simp [hn', hd.ne', hα.ne']
    rw [heq] at hbd
    simpa only [typicalProj_def, tensorState_def] using hbd

/-- **Lemma 7 (`\label{lem:Typical_projector}`, `\eqref{eq:lem:Typical_projector_2_Tr_Pi}`)**:
for any density matrix `ρ`, `α : ℝ`, and `n : ℕ`,
$\mathrm{Re}\mathrm{Tr}(\Pi_{\rho,\alpha}^n) \le
\exp\bigl(n H(\rho) + \frac{1}{e}\dim(\mathcal{H}) \alpha \sqrt{n}\bigr)$. -/
theorem re_trace_typicalProj_le {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (α : ℝ) (n : ℕ) :
    RCLike.re (typicalProj ρ α n).trace ≤
      Real.exp (n * ρ.vonNeumannEntropy +
        (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n) := by
  simpa [typicalProj_def] using re_trace_productTypicalProj_le (n := n) (fun _ ↦ hρ)
    ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n)

/-- Loewner operator upper bound for Winter's typical projector:
$\Pi_{\rho,\alpha}^n \rho^{\otimes n} \Pi_{\rho,\alpha}^n \preceq
\exp\bigl(-n H(\rho) + \frac{1}{e}\dim(\mathcal{H})\alpha\sqrt{n}\bigr)\Pi_{\rho,\alpha}^n$. -/
theorem typicalProj_mul_tensorState_mul_typicalProj_le {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (α : ℝ) (n : ℕ) :
    typicalProj ρ α n * tensorState ρ n * typicalProj ρ α n ≤
      Real.exp (-(n * ρ.vonNeumannEntropy) +
        (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n) • typicalProj ρ α n := by
  simpa [typicalProj_def, tensorState_def] using
    productTypicalProj_mul_piKronecker_mul_productTypicalProj_le (n := n) (fun _ ↦ hρ)
      ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * α * Real.sqrt n)

end Lemma7

/-! ### 3. Conditional Typical Projector (Lemma 8) and Edge $Q_{x^n}$ (Lemma 9) -/

section Lemma8And9

variable {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]

/-- The conditional typical projector $\Pi_{W,\alpha}^n(x^n)$ of a C-Q channel `W` at input
sequence `xSeq : Fin n → X` with tolerance
$\delta = \frac{1}{e} \dim(\mathcal{H}) |\mathcal{X}| \alpha \sqrt{n}$. -/
def condTypicalProj (W : X → Matrix d d ℂ) (α : ℝ) {n : ℕ} (xSeq : Fin n → X) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  productTypicalProj (fun k : Fin n ↦ W (xSeq k))
    ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n)

theorem condTypicalProj_def (W : X → Matrix d d ℂ) (α : ℝ) {n : ℕ} (xSeq : Fin n → X) :
    condTypicalProj W α xSeq =
      productTypicalProj (fun k : Fin n ↦ W (xSeq k))
        ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n) := by rfl

/-- $\Pi_{W,\alpha}^n(x^n)$ is an orthogonal projector. -/
theorem isStarProjection_condTypicalProj (W : X → Matrix d d ℂ) (α : ℝ) {n : ℕ}
    (xSeq : Fin n → X) : IsStarProjection (condTypicalProj W α xSeq) :=
  isStarProjection_productTypicalProj _ _

/-- $\Pi_{W,\alpha}^n(x^n)$ commutes with $W_{x^n}$ whenever each `W x` is Hermitian. -/
theorem commute_condTypicalProj_channelTensorState {W : X → Matrix d d ℂ}
    (hW : ∀ x, (W x).IsHermitian) (α : ℝ) {n : ℕ} (xSeq : Fin n → X) :
    Commute (condTypicalProj W α xSeq) (channelTensorState W xSeq) := by
  rw [condTypicalProj_def, channelTensorState_def]
  exact commute_productTypicalProj_piKronecker (fun k ↦ hW (xSeq k)) _

/-- **Lemma 8, Eq. (26) (`\eqref{eq:lem:Conditional_Typical_projector_1_Tr_rho_Pi}`)**:
$1 - \frac{\dim(\mathcal{H}) |\mathcal{X}|}{\alpha^2} \le
\mathrm{Re}\mathrm{Tr}(W_{x^n} \Pi_{W,\alpha}^n(x^n))$. -/
theorem re_trace_channelTensorState_mul_condTypicalProj_ge {W : X → Matrix d d ℂ}
    (hW : IsCQChannel W) {α : ℝ} (hα : 0 < α) {n : ℕ} (xSeq : Fin n → X) :
    1 - (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 ≤
      RCLike.re (channelTensorState W xSeq * condTypicalProj W α xSeq).trace := by
  have hW' := isCQChannel_iff.mp hW
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htr1 : RCLike.re (channelTensorState W xSeq * condTypicalProj W α xSeq).trace = 1 := by
      have hH : ∀ k : Fin 0, (W (xSeq k)).IsHermitian := fun k ↦ Fin.elim0 k
      rw [trace_mul_comm, condTypicalProj_def, channelTensorState_def,
        re_trace_productTypicalProj_mul_piKronecker hH]
      have hsub : Finset.univ.filter
          (IsTypicalEigenTuple (fun k : Fin 0 ↦ W (xSeq k)) hH
            ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α *
              Real.sqrt (0 : ℕ))) = Finset.univ := by
        ext σ; simp [isTypicalEigenTuple_iff]
      rw [hsub]
      simp [Finset.prod_empty]
    rw [htr1]
    have hnonneg : 0 ≤ (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 := by positivity
    linarith
  · have hXne : Nonempty X := ⟨xSeq ⟨0, hn⟩⟩
    have hXpos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hXge1 : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.mpr Fintype.card_pos
    have hd : 0 < (Fintype.card d : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos d _ (hW' (xSeq ⟨0, hn⟩)).nonempty)
    have hδ : 0 < (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α *
        Real.sqrt n := by
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hexp : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
      positivity
    have hbd := re_trace_productTypicalProj_mul_piKronecker_ge (n := n) (fun k ↦ hW' (xSeq k)) hδ
    have heq :
        (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
            ((Real.exp 1) ^ 2 *
              ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α *
                Real.sqrt n) ^ 2) =
          (Fintype.card d : ℝ) / ((Fintype.card X : ℝ) ^ 2 * α ^ 2) := by
      have hsqrt_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      calc (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Real.exp 1) ^ 2 *
                ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α *
                  Real.sqrt n) ^ 2)
          = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Real.exp 1 * (Real.exp 1)⁻¹) ^ 2 * (Fintype.card d : ℝ) ^ 2 *
                (Fintype.card X : ℝ) ^ 2 * α ^ 2 * (Real.sqrt n) ^ 2) := by ring
        _ = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Fintype.card d : ℝ) ^ 2 * (Fintype.card X : ℝ) ^ 2 * α ^ 2 * (n : ℝ)) := by
            rw [mul_inv_cancel₀ (Real.exp_ne_zero 1), one_pow, one_mul, hsqrt_sq]
        _ = (Fintype.card d : ℝ) / ((Fintype.card X : ℝ) ^ 2 * α ^ 2) := by
            field_simp [hn', hd.ne', hXpos.ne', hα.ne']
    have hle_err :
        (Fintype.card d : ℝ) / ((Fintype.card X : ℝ) ^ 2 * α ^ 2) ≤
          (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 := by
      have hden_pos : 0 < (Fintype.card X : ℝ) ^ 2 * α ^ 2 :=
        mul_pos (sq_pos_of_pos hXpos) (sq_pos_of_pos hα)
      rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hα)]
      have hX3 : (1 : ℝ) ≤ (Fintype.card X : ℝ) ^ 3 := one_le_pow₀ hXge1
      calc (Fintype.card d : ℝ) * α ^ 2
          = ((Fintype.card d : ℝ) * α ^ 2) * 1 := (mul_one _).symm
        _ ≤ ((Fintype.card d : ℝ) * α ^ 2) * (Fintype.card X : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hX3 (by positivity)
        _ = (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) ^ 2 * α ^ 2) := by
            ring
    rw [heq] at hbd
    rw [trace_mul_comm]
    have hgoal_eq :
        RCLike.re (condTypicalProj W α xSeq * channelTensorState W xSeq).trace =
          RCLike.re (productTypicalProj (fun k : Fin n ↦ W (xSeq k))
              ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n) *
            Matrix.piKronecker fun k : Fin n ↦ W (xSeq k)).trace := by
      rw [condTypicalProj_def, channelTensorState_def]
    rw [hgoal_eq]
    linarith

/-- **Lemma 8, Eq. (27) (`\eqref{eq:lem:Conditional_Typical_projector2_Tr_Pi}`)**:
for `xSeq ∈ typeClass n T` and Hermitian `W x`,
$\Pi_{W,\alpha}^n(x^n) W_{x^n} \Pi_{W,\alpha}^n(x^n) \preceq
\exp\bigl(-n H(W|T) + \frac{1}{e}\dim(\mathcal{H})|\mathcal{X}|\alpha\sqrt{n}\bigr)
\Pi_{W,\alpha}^n(x^n)$. -/
theorem condTypicalProj_mul_channelTensorState_mul_condTypicalProj_le [DecidableEq X]
    {W : X → Matrix d d ℂ} (hW : ∀ x, (W x).IsHermitian) (α : ℝ) {n : ℕ} {T : X → ℝ}
    {xSeq : Fin n → X} (hx : xSeq ∈ typeClass n T) :
    condTypicalProj W α xSeq * channelTensorState W xSeq * condTypicalProj W α xSeq ≤
      Real.exp (-(n * condVonNeumannEntropy W T) +
        (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n) •
          condTypicalProj W α xSeq := by
  have hsum : ∑ k : Fin n, (W (xSeq k)).vonNeumannEntropy =
      (n : ℝ) * condVonNeumannEntropy W T := by
    rw [condVonNeumannEntropy_def]
    exact sum_typeClass_eq_n_mul hx fun x ↦ (W x).vonNeumannEntropy
  have hbd := productTypicalProj_mul_piKronecker_mul_productTypicalProj_le
    (ρ := fun k : Fin n ↦ W (xSeq k)) (fun k ↦ hW (xSeq k))
    ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n)
  rwa [hsum, ← condTypicalProj_def, ← channelTensorState_def] at hbd

/-- **Lemma 8, Eq. (28) (`\eqref{eq:Conditional_Typical_projector_8_weak_law_of_large_number}`)**:
for `xSeq ∈ typeClass n T`, a C-Q channel `W`, and `0 < α`,
$1 - \frac{\dim(\mathcal{H}) |\mathcal{X}|}{\alpha^2} \le
\mathrm{Re}\mathrm{Tr}(W_{x^n} \Pi_{W_T,\alpha\sqrt{|\mathcal{X}|}}^n)$. -/
theorem re_trace_channelTensorState_mul_typicalProj_typeChannelOutput_ge [DecidableEq X]
    {W : X → Matrix d d ℂ} (hW : IsCQChannel W) {α : ℝ} (hα : 0 < α) {n : ℕ} {T : X → ℝ}
    {xSeq : Fin n → X} (hx : xSeq ∈ typeClass n T) :
    1 - (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 ≤
      RCLike.re (channelTensorState W xSeq *
        typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n).trace := by
  classical
  have hW' := isCQChannel_iff.mp hW
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htr1 : RCLike.re (channelTensorState W xSeq *
        typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) 0).trace = 1 := by
      let WT := typeChannelOutput W T
      have hH : ∀ _k : Fin 0, WT.IsHermitian := fun k ↦ Fin.elim0 k
      rw [typicalProj_def, productTypicalProj_of_isHermitian hH]
      have hsub : Finset.univ.filter
          (IsTypicalEigenTuple (fun _ : Fin 0 ↦ WT) hH
            ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (α * Real.sqrt (Fintype.card X)) *
              Real.sqrt (0 : ℕ))) = Finset.univ := by
        ext σ; simp [isTypicalEigenTuple_iff]
      change RCLike.re (channelTensorState W xSeq *
          ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple (fun _ : Fin 0 ↦ WT) hH
            ((Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (α * Real.sqrt (Fintype.card X)) *
              Real.sqrt (0 : ℕ))),
            vecMulVec (prodEigenVec (fun _ ↦ WT) hH σ).ofLp
              (star (prodEigenVec (fun _ ↦ WT) hH σ).ofLp)).trace = 1
      rw [hsub]
      have hu : ∑ σ : Fin 0 → d, vecMulVec (prodEigenVec (fun _ ↦ WT) hH σ).ofLp
          (star (prodEigenVec (fun _ ↦ WT) hH σ).ofLp) = 1 :=
        prodEigenVec_sum_vecMulVec_eq_one _ hH
      rw [hu, mul_one, channelTensorState_def, trace_piKronecker]
      simp [Finset.prod_empty]
    rw [htr1]
    have hnonneg : 0 ≤ (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 := by positivity
    linarith
  · have hT : IsProbDist T := (mem_typeClass_iff.mp hx) ▸ isProbDist_seqType hn xSeq
    let WT := typeChannelOutput W T
    have hWT : WT.IsDensityMatrix := by
      dsimp [WT]
      rw [typeChannelOutput_def]
      exact isDensityMatrix_channelOutput hW hT
    have hWTH := hWT.isHermitian
    let b := hWTH.eigenvectorBasis
    let μ := hWTH.eigenvalues
    let δ : ℝ := (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (α * Real.sqrt (Fintype.card X)) *
      Real.sqrt n
    have hXne : Nonempty X := ⟨xSeq ⟨0, hn⟩⟩
    have hXpos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hXge1 : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.mpr Fintype.card_pos
    have hd : 0 < (Fintype.card d : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos d _ hWT.nonempty)
    have hδ : 0 < δ := by
      have hsqX : 0 < Real.sqrt (Fintype.card X) := Real.sqrt_pos.mpr hXpos
      have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hexp : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
      positivity
    let w : Fin n → d → ℝ := fun k c ↦
      RCLike.re ⟪b c, (W (xSeq k)).toEuclideanLin (b c)⟫_ℂ
    have hre_quad_nonneg : ∀ (A : Matrix d d ℂ), A.PosSemidef → ∀ c : d,
        0 ≤ RCLike.re ⟪b c, A.toEuclideanLin (b c)⟫_ℂ := fun A hA c ↦ by
      have hquad := hA.dotProduct_mulVec_nonneg (b c).ofLp
      have hre : 0 ≤ RCLike.re (star (b c).ofLp ⬝ᵥ A *ᵥ (b c).ofLp) :=
        (RCLike.nonneg_iff.mp hquad).1
      have hinner_eq : ⟪b c, A.toEuclideanLin (b c)⟫_ℂ = star (b c).ofLp ⬝ᵥ A *ᵥ (b c).ofLp := by
        simp only [PiLp.inner_apply, RCLike.inner_apply', toLpLin_apply, dotProduct, Pi.star_apply,
          RCLike.star_def]
      rw [hinner_eq]
      exact hre
    have hw0 : ∀ k c, 0 ≤ w k c := fun k c ↦
      hre_quad_nonneg (W (xSeq k)) (hW' (xSeq k)).posSemidef c
    have hw1 : ∀ k, ∑ c, w k c = 1 := fun k ↦ by
      rw [sum_eigenvectorBasis_re_inner_eq_re_trace hWTH, (hW' (xSeq k)).re_trace]
    have htr_eq :
        RCLike.re (channelTensorState W xSeq *
          typicalProj WT (α * Real.sqrt (Fintype.card X)) n).trace =
            ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple (fun _ : Fin n ↦ WT) (fun _ ↦ hWTH) δ),
              ∏ k : Fin n, w k (σ k) := by
      rw [typicalProj_def, productTypicalProj_of_isHermitian (fun _ ↦ hWTH), channelTensorState_def,
        Finset.mul_sum, trace_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [show (Matrix.piKronecker (fun k ↦ W (xSeq k)) *
          vecMulVec (prodEigenVec (fun _ ↦ WT) (fun _ ↦ hWTH) σ).ofLp
            (star (prodEigenVec (fun _ ↦ WT) (fun _ ↦ hWTH) σ).ofLp)).trace =
          ⟪prodEigenVec (fun _ ↦ WT) (fun _ ↦ hWTH) σ,
            (Matrix.piKronecker (fun k ↦ W (xSeq k))).toEuclideanLin
              (prodEigenVec (fun _ ↦ WT) (fun _ ↦ hWTH) σ)⟫_ℂ by
        rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
        simp only [PiLp.inner_apply, RCLike.inner_apply', toLpLin_apply, dotProduct,
          Pi.star_apply, RCLike.star_def, mul_comm]]
      exact re_inner_piKronecker_prodEigenVec (fun k ↦ W (xSeq k)) (fun _ ↦ WT)
        (fun k ↦ (hW' (xSeq k)).isHermitian) (fun _ ↦ hWTH) σ
    have hT_avg : ∀ c : d,
        ∑ x : X, T x * RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ = μ c := fun c ↦ by
      have hlin :
          (∑ x : X, T x * RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ) =
            RCLike.re ⟪b c, WT.toEuclideanLin (b c)⟫_ℂ := by
        have hWT_eq : WT = ∑ x : X, T x • W x := by
          simp [WT, typeChannelOutput_def, channelOutput_def]
        have hsum_lin : WT.toEuclideanLin (b c) =
            ∑ x : X, (T x : ℂ) • (W x).toEuclideanLin (b c) := by
          rw [hWT_eq, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ext i
          simp [toLpLin_apply, Matrix.smul_mulVec, Complex.real_smul]
        rw [hsum_lin, inner_sum, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [inner_smul_right]
        change T x * Complex.re _ = Complex.re ((T x : ℂ) * _)
        rw [Complex.re_ofReal_mul]
      rw [hlin]
      have heig : WT.toEuclideanLin (b c) = (μ c : ℂ) • b c := by
        ext i
        have hk := congrFun (hWTH.mulVec_eigenvectorBasis c) i
        simpa [toLpLin_apply, RCLike.real_smul_eq_coe_mul] using hk
      have hnorm : RCLike.re ⟪b c, b c⟫_ℂ = 1 := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [heig, inner_smul_right]
      change Complex.re ((μ c : ℂ) * ⟪b c, b c⟫_ℂ) = μ c
      rw [Complex.re_ofReal_mul]
      change μ c * RCLike.re ⟪b c, b c⟫_ℂ = μ c
      rw [hnorm, mul_one]
    have hμ_pos_of_w : ∀ k c, w k c ≠ 0 → 0 < μ c := fun k c hwk ↦ by
      have hμ0 : 0 ≤ μ c := hWT.posSemidef.eigenvalues_nonneg c
      refine lt_of_le_of_ne hμ0 fun hzero ↦ hwk ?_
      have hsum0 := hT_avg c
      rw [← hzero] at hsum0
      have hk0 : T (xSeq k) * w k c = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ?_).mp hsum0 (xSeq k) (Finset.mem_univ _)
        exact mul_nonneg (hT.nonneg x) (hre_quad_nonneg (W x) (hW' x).posSemidef c)
      exact (mul_eq_zero.mp hk0).resolve_left (type_pos_of_mem_typeClass hx k).ne'
    have hsum_all : ∑ σ : Fin n → d, ∏ k, w k (σ k) = 1 := by
      rw [← Fintype.prod_sum w]; simp [hw1]
    have hsum_means :
        ∑ k : Fin n, (∑ c : d, w k c * (-Real.log (μ c))) =
          (n : ℝ) * WT.vonNeumannEntropy := by
      have hfx := sum_typeClass_eq_n_mul hx
        (fun x : X ↦ ∑ c : d, RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ * (-Real.log (μ c)))
      change ∑ k : Fin n, ∑ c : d, w k c * (-Real.log (μ c)) = (n : ℝ) * WT.vonNeumannEntropy
      rw [hfx]
      congr 1
      calc ∑ x : X, T x * ∑ c : d,
              RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ * (-Real.log (μ c))
          = ∑ x : X, ∑ c : d,
              (T x * RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ) * (-Real.log (μ c)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = ∑ c : d,
              (∑ x : X, T x * RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ) *
                (-Real.log (μ c)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
        _ = WT.vonNeumannEntropy := by
            rw [hWTH.vonNeumannEntropy_eq_sum_negMulLog]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hT_avg c, Real.negMulLog_def]; ring
    have hcompl_le :
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → d ↦
            ¬ IsTypicalEigenTuple (fun _ : Fin n ↦ WT) (fun _ ↦ hWTH) δ σ), ∏ k, w k (σ k) ≤
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → d ↦
            δ ≤ |∑ k, (-Real.log (μ (σ k)) - ∑ c, w k c * (-Real.log (μ c)))|),
            ∏ k, w k (σ k) := by
      let s1 := (Finset.univ.filter (fun σ : Fin n → d ↦
          ¬ IsTypicalEigenTuple (fun _ : Fin n ↦ WT) (fun _ ↦ hWTH) δ σ)).filter
        (fun σ ↦ ∏ k, w k (σ k) ≠ 0)
      have hs1_eq :
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → d ↦
              ¬ IsTypicalEigenTuple (fun _ : Fin n ↦ WT) (fun _ ↦ hWTH) δ σ), ∏ k, w k (σ k) =
            ∑ σ ∈ s1, ∏ k, w k (σ k) :=
        (Finset.sum_filter_of_ne fun _ _ h ↦ h).symm
      rw [hs1_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ1 ↦ ?_)
        (fun σ _ _ ↦ Finset.prod_nonneg fun k _ ↦ hw0 k (σ k))
      obtain ⟨hσ1', hnz⟩ := Finset.mem_filter.mp hσ1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpos : ∀ k, 0 < μ (σ k) := fun k ↦
        hμ_pos_of_w k (σ k) fun hk0 ↦ hnz (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
      have hnot := (Finset.mem_filter.mp hσ1').2
      have hgt : δ < |∑ k, (-Real.log (μ (σ k)) - WT.vonNeumannEntropy)| :=
        lt_of_not_ge fun hle ↦ hnot ((isTypicalEigenTuple_iff _ _ _ _).mpr ⟨hpos, hle⟩)
      have hdiff_eq :
          ∑ k : Fin n, (-Real.log (μ (σ k)) - WT.vonNeumannEntropy) =
            ∑ k : Fin n, (-Real.log (μ (σ k)) - ∑ c, w k c * (-Real.log (μ c))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum_means]
      rw [hdiff_eq] at hgt
      exact hgt.le
    have hcheb := sum_piProd_filter_ge_le w hw0 hw1 (fun _ c ↦ -Real.log (μ c)) hδ
    have hvar_bd :
        (∑ k : Fin n, ∑ c, w k c * (-Real.log (μ c) - ∑ a, w k a * (-Real.log (μ a))) ^ 2) /
            δ ^ 2 ≤
          (n : ℝ) * (Fintype.card d : ℝ) ^ 3 / ((Real.exp 1) ^ 2 * δ ^ 2) := by
      have hsum_sq :
          ∑ k : Fin n, ∑ c, w k c * (-Real.log (μ c) - ∑ a, w k a * (-Real.log (μ a))) ^ 2 ≤
            ∑ k : Fin n, ∑ c, w k c * (Real.log (μ c)) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        set ν := ∑ a, w k a * (-Real.log (μ a))
        have hid :
            ∑ c, w k c * (-Real.log (μ c) - ν) ^ 2 =
              (∑ c, w k c * (Real.log (μ c)) ^ 2) - ν ^ 2 := by
          have hexp : ∀ c, w k c * (-Real.log (μ c) - ν) ^ 2 =
              w k c * (Real.log (μ c)) ^ 2 - 2 * ν * (w k c * (-Real.log (μ c))) +
                w k c * ν ^ 2 := fun c ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, show ∑ c, w k c * (-Real.log (μ c)) = ν from rfl, hw1 k, one_mul]
          ring
        rw [hid]
        linarith [sq_nonneg ν]
      have hsum_log_sq :
          ∑ k : Fin n, ∑ c, w k c * (Real.log (μ c)) ^ 2 ≤
            (n : ℝ) * ((Fintype.card d : ℝ) ^ 3 / (Real.exp 1) ^ 2) := by
        have hfx := sum_typeClass_eq_n_mul hx
          (fun x : X ↦
            ∑ c : d, RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ * (Real.log (μ c)) ^ 2)
        have hrew : ∑ k : Fin n, ∑ c, w k c * (Real.log (μ c)) ^ 2 =
            (n : ℝ) * ∑ c : d, μ c * (Real.log (μ c)) ^ 2 := by
          rw [hfx]
          congr 1
          calc ∑ x : X, T x * ∑ c : d,
                  RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ * (Real.log (μ c)) ^ 2
              = ∑ x : X, ∑ c : d,
                  (T x * RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ) * (Real.log (μ c)) ^ 2 := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ by ring
            _ = ∑ c : d,
                  (∑ x : X, T x * RCLike.re ⟪b c, (W x).toEuclideanLin (b c)⟫_ℂ) *
                    (Real.log (μ c)) ^ 2 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
            _ = ∑ c : d, μ c * (Real.log (μ c)) ^ 2 := by
                refine Finset.sum_congr rfl fun c _ ↦ by rw [hT_avg c]
        rw [hrew]
        have hμ0 : ∀ c : d, 0 ≤ μ c := hWT.posSemidef.eigenvalues_nonneg
        have hμ1 : ∑ c : d, μ c = 1 := by
          have htr := hWT.re_trace
          rw [hWTH.trace_eq_sum_eigenvalues, map_sum] at htr
          simpa [μ] using htr
        exact mul_le_mul_of_nonneg_left (sum_mul_log_sq_le_card_cube_div_exp_sq hμ0 hμ1)
          (Nat.cast_nonneg n)
      calc (∑ k : Fin n, ∑ c, w k c * (-Real.log (μ c) - ∑ a, w k a * (-Real.log (μ a))) ^ 2) /
              δ ^ 2
          ≤ ((n : ℝ) * ((Fintype.card d : ℝ) ^ 3 / (Real.exp 1) ^ 2)) / δ ^ 2 :=
            div_le_div_of_nonneg_right (hsum_sq.trans hsum_log_sq) (sq_nonneg δ)
        _ = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 / ((Real.exp 1) ^ 2 * δ ^ 2) := by ring
    have heq_err :
        (n : ℝ) * (Fintype.card d : ℝ) ^ 3 / ((Real.exp 1) ^ 2 * δ ^ 2) =
          (Fintype.card d : ℝ) / ((Fintype.card X : ℝ) * α ^ 2) := by
      have hsqrt_n : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsqrt_X : (Real.sqrt (Fintype.card X)) ^ 2 = (Fintype.card X : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      calc (n : ℝ) * (Fintype.card d : ℝ) ^ 3 / ((Real.exp 1) ^ 2 * δ ^ 2)
          = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Real.exp 1 * (Real.exp 1)⁻¹) ^ 2 * (Fintype.card d : ℝ) ^ 2 *
                α ^ 2 * (Real.sqrt (Fintype.card X)) ^ 2 * (Real.sqrt n) ^ 2) := by
            dsimp [δ]; ring
        _ = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 /
              ((Fintype.card d : ℝ) ^ 2 * α ^ 2 * (Fintype.card X : ℝ) * (n : ℝ)) := by
            rw [mul_inv_cancel₀ (Real.exp_ne_zero 1), one_pow, one_mul, hsqrt_X, hsqrt_n]
        _ = (Fintype.card d : ℝ) / ((Fintype.card X : ℝ) * α ^ 2) := by
            field_simp [hn', hd.ne', hXpos.ne', hα.ne']
    have hle_err :
        (Fintype.card d : ℝ) / ((Fintype.card X : ℝ) * α ^ 2) ≤
          (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 := by
      have hden_pos : 0 < (Fintype.card X : ℝ) * α ^ 2 := mul_pos hXpos (sq_pos_of_pos hα)
      rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hα)]
      have hX2 : (1 : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := one_le_pow₀ hXge1
      calc (Fintype.card d : ℝ) * α ^ 2
          = ((Fintype.card d : ℝ) * α ^ 2) * 1 := (mul_one _).symm
        _ ≤ ((Fintype.card d : ℝ) * α ^ 2) * (Fintype.card X : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hX2 (by positivity)
        _ = (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * α ^ 2) := by
            ring
    have hsplit :
        (∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple (fun _ : Fin n ↦ WT) (fun _ ↦ hWTH) δ),
            ∏ k, w k (σ k)) +
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → d ↦
            ¬ IsTypicalEigenTuple (fun _ : Fin n ↦ WT) (fun _ ↦ hWTH) δ σ),
            ∏ k, w k (σ k) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum_all]
    rw [htr_eq]
    linarith

/-- **Equation (29) (`\eqref{eq:edge_Q}`)**: the quantum hypergraph edge operator
$Q_{x^n} := \Pi_{W_T, \alpha\sqrt{|\mathcal{X}|}}^n \Pi_{W,\alpha}^n(x^n) W_{x^n}
\Pi_{W,\alpha}^n(x^n) \Pi_{W_T, \alpha\sqrt{|\mathcal{X}|}}^n$. -/
def edgeQ (W : X → Matrix d d ℂ) (α : ℝ) (n : ℕ) (T : X → ℝ) (xSeq : Fin n → X) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let P₁ := condTypicalProj W α xSeq
  P₂ * P₁ * channelTensorState W xSeq * P₁ * P₂

theorem edgeQ_def (W : X → Matrix d d ℂ) (α : ℝ) (n : ℕ) (T : X → ℝ) (xSeq : Fin n → X) :
    edgeQ W α n T xSeq =
      typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n *
        condTypicalProj W α xSeq * channelTensorState W xSeq *
        condTypicalProj W α xSeq *
        typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n := by rfl

/-- `edgeQ W α n T xSeq` is positive semidefinite whenever every `W x` is positive semidefinite. -/
theorem posSemidef_edgeQ {W : X → Matrix d d ℂ} (hW : ∀ x, (W x).PosSemidef)
    (α : ℝ) (n : ℕ) (T : X → ℝ) (xSeq : Fin n → X) :
    (edgeQ W α n T xSeq).PosSemidef := by
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let P₁ := condTypicalProj W α xSeq
  have hP₁ := (isStarProjection_condTypicalProj W α xSeq).isHermitian
  have hP₂ := (isStarProjection_typicalProj (typeChannelOutput W T)
    (α * Real.sqrt (Fintype.card X)) n).isHermitian
  have h1 : (P₁ * channelTensorState W xSeq * P₁).PosSemidef := by
    have h := (posSemidef_channelTensorState hW xSeq).mul_mul_conjTranspose_same P₁
    rwa [hP₁.eq] at h
  have h2 := h1.mul_mul_conjTranspose_same P₂
  rw [hP₂.eq] at h2
  simpa only [edgeQ_def, Matrix.mul_assoc] using h2

/-- `edgeQ W α n T xSeq` is Hermitian whenever every `W x` is Hermitian. -/
theorem isHermitian_edgeQ {W : X → Matrix d d ℂ} (hW : ∀ x, (W x).IsHermitian)
    (α : ℝ) (n : ℕ) (T : X → ℝ) (xSeq : Fin n → X) :
    (edgeQ W α n T xSeq).IsHermitian := by
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let P₁ := condTypicalProj W α xSeq
  have hP₁ := (isStarProjection_condTypicalProj W α xSeq).isHermitian
  have hP₂ := (isStarProjection_typicalProj (typeChannelOutput W T)
    (α * Real.sqrt (Fintype.card X)) n).isHermitian
  have hW_chan := isHermitian_channelTensorState hW xSeq
  rw [edgeQ_def, IsHermitian]
  simp only [conjTranspose_mul, hP₁.eq, hP₂.eq, hW_chan.eq, Matrix.mul_assoc]

/-- Left multiplication by $\Pi_{W_T,\alpha\sqrt{|\mathcal{X}|}}^n$ fixes `edgeQ W α n T xSeq`. -/
theorem typicalProj_mul_edgeQ (W : X → Matrix d d ℂ) (α : ℝ) (n : ℕ) (T : X → ℝ)
    (xSeq : Fin n → X) :
    typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n *
        edgeQ W α n T xSeq =
      edgeQ W α n T xSeq := by
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  have hP₂ := (isStarProjection_typicalProj (typeChannelOutput W T)
    (α * Real.sqrt (Fintype.card X)) n).isIdempotentElem.eq
  change P₂ * (P₂ * condTypicalProj W α xSeq * channelTensorState W xSeq *
      condTypicalProj W α xSeq * P₂) =
    P₂ * condTypicalProj W α xSeq * channelTensorState W xSeq * condTypicalProj W α xSeq * P₂
  simp only [← Matrix.mul_assoc]
  rw [hP₂]

/-- **Lemma 9 (`\label{lem:Tr_Q_bound}`, Eq. (30) `\eqref{eq_Tr_Q}`, Appendix A.2
`\label{Proof:Bound_of_Q_Trace}`)**: for `xSeq ∈ typeClass n T`, a C-Q channel `W`, and `0 < α`,
$1 - \frac{2\dim(\mathcal{H})|\mathcal{X}|}{\alpha^2} \le \mathrm{Re}\mathrm{Tr}(Q_{x^n})$. -/
theorem re_trace_edgeQ_ge [DecidableEq X] {W : X → Matrix d d ℂ} (hW : IsCQChannel W)
    {α : ℝ} (hα : 0 < α) {n : ℕ} {T : X → ℝ} {xSeq : Fin n → X} (hx : xSeq ∈ typeClass n T) :
    1 - 2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 ≤
      RCLike.re (edgeQ W α n T xSeq).trace := by
  have hW' := isCQChannel_iff.mp hW
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let P₁ := condTypicalProj W α xSeq
  let Wx := channelTensorState W xSeq
  have hP₁ : IsStarProjection P₁ := isStarProjection_condTypicalProj W α xSeq
  have hP₂ : IsStarProjection P₂ :=
    isStarProjection_typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  have hWx_psd : Wx.PosSemidef := posSemidef_channelTensorState (fun x ↦ (hW' x).posSemidef) xSeq
  have hWx_tr : RCLike.re Wx.trace = 1 := by
    rw [trace_channelTensorState (fun x ↦ (hW' x).trace) xSeq, RCLike.one_re]
  have hcomm : P₁ * Wx = Wx * P₁ :=
    (commute_condTypicalProj_channelTensorState (fun x ↦ (hW' x).isHermitian) α xSeq).eq
  have hcomm1 : (1 - P₁) * Wx = Wx * (1 - P₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hcomm]
  have htr_Q : (edgeQ W α n T xSeq).trace =
      (Wx * P₂).trace - ((1 - P₁) * Wx * (1 - P₁) * P₂).trace := by
    have hQ_eq : edgeQ W α n T xSeq = P₂ * P₁ * Wx * P₁ * P₂ := rfl
    have h1 : (P₂ * P₁ * Wx * P₁ * P₂).trace = (Wx * P₁ * P₂).trace := by
      calc (P₂ * P₁ * Wx * P₁ * P₂).trace
          = (P₂ * (P₁ * Wx * P₁ * P₂)).trace := by simp only [Matrix.mul_assoc]
        _ = ((P₁ * Wx * P₁ * P₂) * P₂).trace := trace_mul_comm _ _
        _ = (P₁ * Wx * P₁ * (P₂ * P₂)).trace := by simp only [Matrix.mul_assoc]
        _ = (P₁ * Wx * P₁ * P₂).trace := by rw [hP₂.isIdempotentElem.eq]
        _ = ((Wx * P₁) * P₁ * P₂).trace := by rw [hcomm]
        _ = (Wx * (P₁ * P₁) * P₂).trace := by simp only [Matrix.mul_assoc]
        _ = (Wx * P₁ * P₂).trace := by rw [hP₁.isIdempotentElem.eq]
    have h2 : Wx * P₁ * P₂ = Wx * P₂ - (1 - P₁) * Wx * (1 - P₁) * P₂ := by
      have hmid : (1 - P₁) * Wx * (1 - P₁) = Wx * (1 - P₁) := by
        rw [hcomm1, Matrix.mul_assoc, hP₁.one_sub.isIdempotentElem.eq]
      rw [hmid, mul_sub, mul_one, sub_mul, sub_sub_cancel]
    rw [hQ_eq, h1, h2, trace_sub]
  have hterm1 := re_trace_channelTensorState_mul_typicalProj_typeChannelOutput_ge hW hα hx
  have h1P_Wx : ((1 - P₁) * Wx * (1 - P₁)).PosSemidef := by
    have h := hWx_psd.mul_mul_conjTranspose_same (1 - P₁)
    rwa [hP₁.one_sub.isHermitian.eq] at h
  have h1P_tr_le : RCLike.re (((1 - P₁) * Wx * (1 - P₁)) * P₂).trace ≤
      RCLike.re ((1 - P₁) * Wx * (1 - P₁)).trace := by
    set A := (1 - P₁) * Wx * (1 - P₁)
    have h1P₂ : ((1 - P₂) * A * (1 - P₂)).PosSemidef := by
      have h := h1P_Wx.mul_mul_conjTranspose_same (1 - P₂)
      rwa [hP₂.one_sub.isHermitian.eq] at h
    have hre : 0 ≤ RCLike.re ((1 - P₂) * A * (1 - P₂)).trace := by
      rw [← h1P₂.traceNorm_eq_re_trace]; exact traceNorm_nonneg _
    have hsub_tr : ((1 - P₂) * A * (1 - P₂)).trace = A.trace - (A * P₂).trace := by
      calc ((1 - P₂) * A * (1 - P₂)).trace
          = ((1 - P₂) * (A * (1 - P₂))).trace := by rw [Matrix.mul_assoc]
        _ = ((A * (1 - P₂)) * (1 - P₂)).trace := trace_mul_comm _ _
        _ = (A * ((1 - P₂) * (1 - P₂))).trace := by rw [Matrix.mul_assoc]
        _ = (A * (1 - P₂)).trace := by rw [hP₂.one_sub.isIdempotentElem.eq]
        _ = A.trace - (A * P₂).trace := by rw [mul_sub, mul_one, trace_sub]
    rw [hsub_tr, map_sub, sub_nonneg] at hre
    exact hre
  have h1P_eq : RCLike.re ((1 - P₁) * Wx * (1 - P₁)).trace = 1 - RCLike.re (Wx * P₁).trace := by
    have hsub_tr : ((1 - P₁) * Wx * (1 - P₁)).trace = Wx.trace - (Wx * P₁).trace := by
      calc ((1 - P₁) * Wx * (1 - P₁)).trace
          = ((Wx * (1 - P₁)) * (1 - P₁)).trace := by rw [hcomm1]
        _ = (Wx * ((1 - P₁) * (1 - P₁))).trace := by rw [Matrix.mul_assoc]
        _ = (Wx * (1 - P₁)).trace := by rw [hP₁.one_sub.isIdempotentElem.eq]
        _ = Wx.trace - (Wx * P₁).trace := by rw [mul_sub, mul_one, trace_sub]
    rw [hsub_tr, map_sub, hWx_tr]
  have hterm2_bd := re_trace_channelTensorState_mul_condTypicalProj_ge hW hα xSeq
  have htr_re : RCLike.re (edgeQ W α n T xSeq).trace =
      RCLike.re (Wx * P₂).trace - RCLike.re ((1 - P₁) * Wx * (1 - P₁) * P₂).trace := by
    rw [htr_Q, map_sub]
  have hterm1' : 1 - (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 ≤
      RCLike.re (Wx * P₂).trace := hterm1
  have hterm2' : 1 - (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 ≤
      RCLike.re (Wx * P₁).trace := hterm2_bd
  have htwo : 1 - 2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 =
      (1 - (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2) -
        (Fintype.card d : ℝ) * (Fintype.card X : ℝ) / α ^ 2 := by ring
  linarith

/-- For any C-Q channel `W`, `RCLike.re (edgeQ W α n T xSeq).trace ≤ 1`. -/
theorem re_trace_edgeQ_le_one {W : X → Matrix d d ℂ} (hW : IsCQChannel W) (α : ℝ) (n : ℕ)
    (T : X → ℝ) (xSeq : Fin n → X) :
    RCLike.re (edgeQ W α n T xSeq).trace ≤ 1 := by
  have hW' := isCQChannel_iff.mp hW
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let P₁ := condTypicalProj W α xSeq
  let Wx := channelTensorState W xSeq
  have hP₁ : IsStarProjection P₁ := isStarProjection_condTypicalProj W α xSeq
  have hP₂ : IsStarProjection P₂ :=
    isStarProjection_typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  have hWx_psd : Wx.PosSemidef := posSemidef_channelTensorState (fun x ↦ (hW' x).posSemidef) xSeq
  have hWx_tr : RCLike.re Wx.trace = 1 := by
    rw [trace_channelTensorState (fun x ↦ (hW' x).trace) xSeq, RCLike.one_re]
  have hP1W_psd : (P₁ * Wx * P₁).PosSemidef := by
    have h := hWx_psd.mul_mul_conjTranspose_same P₁
    rwa [hP₁.isHermitian.eq] at h
  have htr_pinch_le : ∀ {A P : Matrix (Fin n → d) (Fin n → d) ℂ},
      A.PosSemidef → IsStarProjection P → RCLike.re (P * A * P).trace ≤ RCLike.re A.trace := by
    intro A P hA hP
    have h1P : ((1 - P) * A * (1 - P)).PosSemidef := by
      have h := hA.mul_mul_conjTranspose_same (1 - P)
      rwa [hP.one_sub.isHermitian.eq] at h
    have hnn : 0 ≤ RCLike.re ((1 - P) * A * (1 - P)).trace := by
      rw [← h1P.traceNorm_eq_re_trace]; exact traceNorm_nonneg _
    have hid : (P * A * P).trace + ((1 - P) * A * (1 - P)).trace = A.trace := by
      have h1 : (P * A * P).trace = (P * A).trace := by
        calc (P * A * P).trace = (P * (A * P)).trace := by rw [Matrix.mul_assoc]
          _ = ((A * P) * P).trace := trace_mul_comm P (A * P)
          _ = (A * (P * P)).trace := by rw [Matrix.mul_assoc]
          _ = (A * P).trace := by rw [hP.isIdempotentElem.eq]
          _ = (P * A).trace := trace_mul_comm A P
      have h2 : ((1 - P) * A * (1 - P)).trace = ((1 - P) * A).trace := by
        calc ((1 - P) * A * (1 - P)).trace = ((1 - P) * (A * (1 - P))).trace := by
              rw [Matrix.mul_assoc]
          _ = ((A * (1 - P)) * (1 - P)).trace := trace_mul_comm (1 - P) (A * (1 - P))
          _ = (A * ((1 - P) * (1 - P))).trace := by rw [Matrix.mul_assoc]
          _ = (A * (1 - P)).trace := by rw [hP.one_sub.isIdempotentElem.eq]
          _ = ((1 - P) * A).trace := trace_mul_comm A (1 - P)
      rw [h1, h2, ← trace_add, ← add_mul, add_sub_cancel, one_mul]
    have hre := congrArg (RCLike.re (K := ℂ)) hid
    rw [map_add] at hre
    linarith
  have h1 : RCLike.re (edgeQ W α n T xSeq).trace ≤ RCLike.re (P₁ * Wx * P₁).trace := by
    rw [edgeQ_def]
    simpa only [Matrix.mul_assoc] using htr_pinch_le hP1W_psd hP₂
  have h2 : RCLike.re (P₁ * Wx * P₁).trace ≤ RCLike.re Wx.trace := htr_pinch_le hWx_psd hP₁
  linarith

/-- Loewner operator upper bound on `edgeQ W α n T xSeq` relative to
$\Pi_{W_T, \alpha\sqrt{|\mathcal{X}|}}^n$:
$Q_{x^n} \preceq \exp\bigl(-n H(W|T) + \frac{1}{e}\dim(\mathcal{H})|\mathcal{X}|\alpha\sqrt{n}\bigr)
\Pi_{W_T,\alpha\sqrt{|\mathcal{X}|}}^n$. -/
theorem edgeQ_le_smul_typicalProj [DecidableEq X] {W : X → Matrix d d ℂ}
    (hW : ∀ x, (W x).IsHermitian) (α : ℝ) {n : ℕ} {T : X → ℝ} {xSeq : Fin n → X}
    (hx : xSeq ∈ typeClass n T) :
    edgeQ W α n T xSeq ≤
      Real.exp (-(n * condVonNeumannEntropy W T) +
        (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n) •
          typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n := by
  let P₂ := typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let P₁ := condTypicalProj W α xSeq
  have hP₁ : IsStarProjection P₁ := isStarProjection_condTypicalProj W α xSeq
  have hP₂ : IsStarProjection P₂ :=
    isStarProjection_typicalProj (typeChannelOutput W T) (α * Real.sqrt (Fintype.card X)) n
  let c : ℝ := Real.exp (-(n * condVonNeumannEntropy W T) +
    (Real.exp 1)⁻¹ * (Fintype.card d : ℝ) * (Fintype.card X : ℝ) * α * Real.sqrt n)
  have h1 := condTypicalProj_mul_channelTensorState_mul_condTypicalProj_le hW α hx
  have hconj1 := (Matrix.le_iff.mp h1).mul_mul_conjTranspose_same P₂
  rw [hP₂.isHermitian.eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at hconj1
  have hle1 : edgeQ W α n T xSeq ≤ c • (P₂ * P₁ * P₂) := by
    rw [Matrix.le_iff, edgeQ_def]
    simpa only [c, P₂, P₁, Matrix.mul_assoc] using hconj1
  have hconj2 := (Matrix.le_iff.mp hP₁.le_one).mul_mul_conjTranspose_same P₂
  rw [hP₂.isHermitian.eq, mul_sub, sub_mul, mul_one, hP₂.isIdempotentElem.eq] at hconj2
  have hle2 : c • (P₂ * P₁ * P₂) ≤ c • P₂ := by
    rw [Matrix.le_iff, ← smul_sub]
    exact hconj2.smul (Real.exp_pos _).le
  exact hle1.trans hle2

end Lemma8And9

end Papers.arxiv_2601_12230
