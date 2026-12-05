module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.FixedWeightSubspace
public import PaperLib.LinearAlgebra.QuantumInformation.ProductOneHot
public import PaperLib.LinearAlgebra.QuantumInformation.XYMixer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.Hamming

/-!
# Single-Block Complete-Graph XY Amplitudes and Constructive Transfer Weight

This module formalizes the spectral projector decomposition, exact single-block and product
transition amplitudes, trigonometric modulus formulas, and constructive transfer-weight optimization
for the complete-graph block-XY mixer from Sections 3.1 and 4.4 and Appendix A.2 of Onah, Hadfield,
and Michielsen, *Separating Geometry From Interference in Constrained Quantum Optimization*
(`arXiv:2607.13630v4`), under standard Lean axioms:

1. **One-hot uniform projector decomposition**: the rank-one orthogonal projector
   $P_s = |s_{\mathrm{blk}}\rangle\langle s_{\mathrm{blk}}|$ (`oneHotUniformProj`) onto
   `uniformOneHotState n` and its complement $P_s^\perp = I - P_s$ (`oneHotUniformProjPerp`),
   the generator projector identity on $\mathcal{H}_1$
   (`normalizedCompleteXYHamiltonian_eq_proj_decomp`), and the unitary spectral projector
   decomposition $U_M^{(b)}(\beta) = e^{-i\beta} P_s + e^{i\beta/(n-1)} P_s^\perp$ on
   $\mathcal{H}_1$ (`completeXYBlockMixer_eq_proj_decomp`).
2. **Single-block and product transition amplitudes**: one-hot matrix elements of $P_s$ and
   $P_s^\perp$ (`inner_qubitOneHotKet_oneHotUniformProj`,
   `inner_qubitOneHotKet_oneHotUniformProjPerp`),
   the two-class single-block amplitudes $a_0(\beta)$ (`completeXYDiagAmp`) and $a_1(\beta)$
   (`completeXYOffDiagAmp`) derived from the spectral projector decomposition
   (`single_block_xy_amplitudes`), and the multi-register Hamming-distance product formula
   (`product_mixer_amplitude`, `norm_product_mixer_amplitude`).
3. **Trigonometric moduli, one-layer transfer weight, and constructive angle**: closed forms for
   $|a_1(\beta)|$, $|a_0(\beta)|^2$, $|a_0(\beta)|$, and $q_n(\beta)$ (`oneLayerTransferWeight`,
   `oneLayerTransferWeight_eq_closed_form`) in terms of $\theta_n(\beta)$ (`xyPhaseAngle`),
   the universal lower bound $1 \le q_n(\beta)$ (`one_le_oneLayerTransferWeight`) and strict
   amplification criterion (`one_lt_oneLayerTransferWeight_iff_sin_ne_zero`), global maximization
   at $\beta_\star = \pi(n - 1)/n$ (`constructiveXYAngle`,
   `oneLayerTransferWeight_constructiveXYAngle`, `oneLayerTransferWeight_le_constructiveXYAngle`)
   for $n \ge 4$, and a concrete $n = 4$ witness (`witness_completeXYBlockMixer_fin_four`).

## Main declarations

- `Papers.«arxiv-2607.13630».oneHotUniformProj`,
  `Papers.«arxiv-2607.13630».oneHotUniformProjPerp`,
  `Papers.«arxiv-2607.13630».normalizedCompleteXYHamiltonian_eq_proj_decomp`,
  `Papers.«arxiv-2607.13630».completeXYBlockMixer_eq_proj_decomp`.
- `Papers.«arxiv-2607.13630».inner_qubitOneHotKet_oneHotUniformProj`,
  `Papers.«arxiv-2607.13630».inner_qubitOneHotKet_oneHotUniformProjPerp`,
  `Papers.«arxiv-2607.13630».completeXYDiagAmp`,
  `Papers.«arxiv-2607.13630».completeXYOffDiagAmp`,
  `Papers.«arxiv-2607.13630».single_block_xy_amplitudes`,
  `Papers.«arxiv-2607.13630».product_mixer_amplitude`,
  `Papers.«arxiv-2607.13630».norm_product_mixer_amplitude`.
- `Papers.«arxiv-2607.13630».norm_completeXYOffDiagAmp`,
  `Papers.«arxiv-2607.13630».norm_sq_completeXYDiagAmp`,
  `Papers.«arxiv-2607.13630».norm_completeXYDiagAmp`,
  `Papers.«arxiv-2607.13630».xyPhaseAngle`,
  `Papers.«arxiv-2607.13630».oneLayerTransferWeight`,
  `Papers.«arxiv-2607.13630».oneLayerTransferWeight_eq_closed_form`,
  `Papers.«arxiv-2607.13630».one_le_oneLayerTransferWeight`,
  `Papers.«arxiv-2607.13630».constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».oneLayerTransferWeight_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».oneLayerTransferWeight_le_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».witness_completeXYBlockMixer_fin_four`.

## Source correspondence

Formalizes `eq:mixer-unitary`, `eq:block`, `lem:single-block-xy-amplitudes`, `eq:one-hot-space`,
`eq:a0-single-block`, `eq:a1-single-block`, `eq:complete-graph-projector-decomposition`,
`eq:block-mixer-projector-form`, `eq:block-mixer-general-entry`,
`eq:product-kernel-from-single-block`, `eq:one-layer-weight`, `eq:qn-closed-form`, and the
single-block maximization of `prop:constructive-radial-mass-lower-bound`
(`app:proof-constructive-radial-mass`) from `main.tex` and
`app.tex` (`arXiv:2607.13630v4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### 1. Uniform One-Hot Projector and Spectral Decomposition on $\mathcal{H}_1$ -/

section SpectralProjectorDecomposition

/-- Rank-one orthogonal projector $P_s = |s_{\mathrm{blk}}\rangle\langle s_{\mathrm{blk}}|$ onto
the uniform one-hot state `uniformOneHotState n` on `QubitSpace n`. -/
noncomputable def oneHotUniformProj (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := ⟪uniformOneHotState n, ψ⟫_ℂ • uniformOneHotState n
  map_add' ψ φ := by rw [inner_add_right, add_smul]
  map_smul' c ψ := by rw [inner_smul_right, mul_smul]; rfl

/-- Definitional characterization of `oneHotUniformProj`. -/
lemma oneHotUniformProj_def (n : ℕ) :
    oneHotUniformProj n =
      { toFun := fun ψ ↦ ⟪uniformOneHotState n, ψ⟫_ℂ • uniformOneHotState n
        map_add' := fun ψ φ ↦ by rw [inner_add_right, add_smul]
        map_smul' := fun c ψ ↦ by rw [inner_smul_right, mul_smul]; rfl } := by
  rfl

@[simp, grind =]
lemma oneHotUniformProj_apply (n : ℕ) (ψ : QubitSpace n) :
    oneHotUniformProj n ψ = ⟪uniformOneHotState n, ψ⟫_ℂ • uniformOneHotState n := by
  rfl

/-- Complementary linear projector $P_s^\perp = I - P_s$ on `QubitSpace n`. -/
noncomputable def oneHotUniformProjPerp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  LinearMap.id - oneHotUniformProj n

/-- Definitional expansion of `oneHotUniformProjPerp`. -/
lemma oneHotUniformProjPerp_def (n : ℕ) :
    oneHotUniformProjPerp n = LinearMap.id - oneHotUniformProj n := by
  rfl

@[simp, grind =]
lemma oneHotUniformProjPerp_apply (n : ℕ) (ψ : QubitSpace n) :
    oneHotUniformProjPerp n ψ = ψ - ⟪uniformOneHotState n, ψ⟫_ℂ • uniformOneHotState n := by
  rfl

/-- Resolution of the identity $P_s \psi + P_s^\perp \psi = \psi$ on `QubitSpace n`. -/
lemma oneHotUniformProj_add_oneHotUniformProjPerp (n : ℕ) (ψ : QubitSpace n) :
    oneHotUniformProj n ψ + oneHotUniformProjPerp n ψ = ψ := by
  simp

/-- For $n \ge 1$, `oneHotUniformProj n` and `oneHotUniformProjPerp n` are mutually orthogonal
idempotents: $P_s^2 = P_s$ and $P_s P_s^\perp = 0$. -/
lemma oneHotUniformProj_idem_and_orthog {n : ℕ} (hn : 1 ≤ n) :
    oneHotUniformProj n ∘ₗ oneHotUniformProj n = oneHotUniformProj n ∧
      oneHotUniformProj n ∘ₗ oneHotUniformProjPerp n = 0 := by
  have h1 : ‖uniformOneHotState n‖ = 1 :=
    (isNormalizedState_iff _).mp (isNormalizedState_uniformOneHotState hn)
  have hnorm : ⟪uniformOneHotState n, uniformOneHotState n⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp
  refine ⟨LinearMap.ext fun ψ ↦ ?_, LinearMap.ext fun ψ ↦ ?_⟩
  · rw [LinearMap.comp_apply, oneHotUniformProj_apply, oneHotUniformProj_apply,
      inner_smul_right, hnorm, mul_one]
  · rw [LinearMap.comp_apply, LinearMap.zero_apply, oneHotUniformProjPerp_apply,
      oneHotUniformProj_apply, inner_sub_right, inner_smul_right, hnorm, mul_one, sub_self,
      zero_smul]

private lemma inner_uniformOneHotState_qubitOneHotKet (n : ℕ) (q : Fin n) :
    ⟪uniformOneHotState n, qubitOneHotKet q⟫_ℂ = ((1 / Real.sqrt n : ℝ) : ℂ) := by
  rw [← inner_conj_symm (uniformOneHotState n) (qubitOneHotKet q),
    inner_qubitOneHotKet_uniformOneHotState, Complex.conj_ofReal]

private lemma normalizedCompleteXYHamiltonian_proj_apply {n : ℕ} (hn : 2 ≤ n) (ψ : QubitSpace n) :
    normalizedCompleteXYHamiltonian n (oneHotUniformProj n ψ) =
      (2 : ℂ) • oneHotUniformProj n ψ := by
  rw [oneHotUniformProj_apply, map_smul, normalizedCompleteXYHamiltonian_uniformOneHotState hn,
    smul_comm]

private lemma normalizedCompleteXYHamiltonian_perp_apply {n : ℕ} (hn : 2 ≤ n)
    {ψ : QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n 1) :
    normalizedCompleteXYHamiltonian n (oneHotUniformProjPerp n ψ) =
      ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) • oneHotUniformProjPerp n ψ := by
  rw [eq_sum_qubitOneHotKet_of_mem hψ, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, smul_comm]
  congr 1
  rw [oneHotUniformProjPerp_apply, inner_uniformOneHotState_qubitOneHotKet]
  exact normalizedCompleteXYHamiltonian_oneHotDev hn q

/-- Spectral projector decomposition of the normalized complete-graph XY Hamiltonian on the
one-hot subspace $\mathcal{H}_1$: for $n \ge 2$ and $\psi \in \mathcal{H}_1$,
$\widetilde{H}_{XY}^{(b)} \psi = 2 P_s \psi - \frac{2}{n - 1} P_s^\perp \psi$. -/
theorem normalizedCompleteXYHamiltonian_eq_proj_decomp {n : ℕ} (hn : 2 ≤ n)
    {ψ : QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n 1) :
    normalizedCompleteXYHamiltonian n ψ =
      (2 : ℂ) • oneHotUniformProj n ψ -
        ((2 / ((n : ℝ) - 1) : ℝ) : ℂ) • oneHotUniformProjPerp n ψ := by
  conv_lhs => rw [← oneHotUniformProj_add_oneHotUniformProjPerp n ψ]
  rw [map_add, normalizedCompleteXYHamiltonian_proj_apply hn ψ,
    normalizedCompleteXYHamiltonian_perp_apply hn hψ]
  have hneg : ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) = -((2 / ((n : ℝ) - 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hneg, neg_smul, ← sub_eq_add_neg]

/-- Spectral projector decomposition of the single-block complete-graph XY mixer on the one-hot
subspace $\mathcal{H}_1$: for $n \ge 2$ and $\psi \in \mathcal{H}_1$,
$U_M^{(b)}(\beta)\psi = e^{-i\beta} P_s \psi + e^{i\beta / (n - 1)} P_s^\perp \psi$. -/
theorem completeXYBlockMixer_eq_proj_decomp {n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n 1) :
    completeXYBlockMixer n β ψ =
      Complex.exp (-Complex.I * (β : ℂ)) • oneHotUniformProj n ψ +
        Complex.exp (Complex.I * (β : ℂ) / ((n : ℂ) - 1)) • oneHotUniformProjPerp n ψ := by
  have hn1_real : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn1_ne : ((n : ℂ) - 1) ≠ 0 := by exact_mod_cast hn1_real
  have heigP := unitaryEvolutionOp_eigenvector
    (normalizedCompleteXYHamiltonian_proj_apply hn ψ) (β / 2)
  have heigQ := unitaryEvolutionOp_eigenvector
    (normalizedCompleteXYHamiltonian_perp_apply hn hψ) (β / 2)
  have hexpP : -Complex.I * ((β / 2 : ℝ) : ℂ) * (2 : ℂ) = -Complex.I * (β : ℂ) := by
    push_cast; ring
  have hexpQ :
      -Complex.I * ((β / 2 : ℝ) : ℂ) * ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) =
        Complex.I * (β : ℂ) / ((n : ℂ) - 1) := by
    push_cast; field_simp
  rw [hexpP] at heigP
  rw [hexpQ] at heigQ
  rw [completeXYBlockMixer_def]
  conv_lhs => rw [← oneHotUniformProj_add_oneHotUniformProjPerp n ψ]
  rw [map_add, heigP, heigQ]

end SpectralProjectorDecomposition

/-! ### 2. One-Hot Projector Matrix Elements, Single-Block Amplitudes, and Product Kernel -/

section SingleBlockAndProductAmplitudes

/-- One-hot matrix element of the uniform projector: for $n \ge 1$ and $r, q \in \mathrm{Fin}\,n$,
$\langle r \mid P_s \mid q \rangle = \frac{1}{n}$. -/
theorem inner_qubitOneHotKet_oneHotUniformProj {n : ℕ} (hn : 1 ≤ n) (r q : Fin n) :
    ⟪qubitOneHotKet r, oneHotUniformProj n (qubitOneHotKet q)⟫_ℂ = 1 / (n : ℂ) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [oneHotUniformProj_apply, inner_smul_right, inner_uniformOneHotState_qubitOneHotKet,
    inner_qubitOneHotKet_uniformOneHotState, ← Complex.ofReal_mul, one_div_mul_one_div,
    Real.mul_self_sqrt hnpos.le]
  push_cast
  rfl

/-- One-hot matrix element of the complementary projector: for $n \ge 1$ and
$r, q \in \mathrm{Fin}\,n$, $\langle r \mid P_s^\perp \mid q \rangle = \delta_{r, q} - \frac{1}{n}$.
-/
theorem inner_qubitOneHotKet_oneHotUniformProjPerp {n : ℕ} (hn : 1 ≤ n) (r q : Fin n) :
    ⟪qubitOneHotKet r, oneHotUniformProjPerp n (qubitOneHotKet q)⟫_ℂ =
      (if r = q then 1 else 0) - 1 / (n : ℂ) := by
  rw [oneHotUniformProjPerp_def, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right,
    inner_qubitOneHotKet, inner_qubitOneHotKet_oneHotUniformProj hn r q]

/-- Diagonal single-block one-hot transition amplitude
$a_0(\beta) = \frac{1}{n} e^{-i\beta} + \left(1 - \frac{1}{n}\right) e^{i\beta / (n - 1)}$. -/
noncomputable def completeXYDiagAmp (n : ℕ) (β : ℝ) : ℂ :=
  (1 / (n : ℂ)) * Complex.exp (-Complex.I * β) +
    (1 - 1 / (n : ℂ)) * Complex.exp (Complex.I * β / ((n : ℂ) - 1))

/-- Definitional expansion of `completeXYDiagAmp`. -/
lemma completeXYDiagAmp_def (n : ℕ) (β : ℝ) :
    completeXYDiagAmp n β =
      (1 / (n : ℂ)) * Complex.exp (-Complex.I * β) +
        (1 - 1 / (n : ℂ)) * Complex.exp (Complex.I * β / ((n : ℂ) - 1)) := by
  rfl

/-- Off-diagonal single-block one-hot transition amplitude
$a_1(\beta) = \frac{1}{n}\left(e^{-i\beta} - e^{i\beta / (n - 1)}\right)$. -/
noncomputable def completeXYOffDiagAmp (n : ℕ) (β : ℝ) : ℂ :=
  (1 / (n : ℂ)) *
    (Complex.exp (-Complex.I * β) - Complex.exp (Complex.I * β / ((n : ℂ) - 1)))

/-- Definitional expansion of `completeXYOffDiagAmp`. -/
lemma completeXYOffDiagAmp_def (n : ℕ) (β : ℝ) :
    completeXYOffDiagAmp n β =
      (1 / (n : ℂ)) *
        (Complex.exp (-Complex.I * β) - Complex.exp (Complex.I * β / ((n : ℂ) - 1))) := by
  rfl

/-- Single-block transition amplitudes of the complete-graph XY mixer on the one-hot subspace:
for $n \ge 2$ and $r, q \in \mathrm{Fin}\,n$,
$\langle r \mid U_M^{(b)}(\beta) \mid q \rangle$ equals $a_0(\beta)$ when $r = q$ and
$a_1(\beta)$ when $r \ne q$. -/
theorem single_block_xy_amplitudes {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (r q : Fin n) :
    ⟪qubitOneHotKet r, completeXYBlockMixer n β (qubitOneHotKet q)⟫_ℂ =
      if r = q then completeXYDiagAmp n β else completeXYOffDiagAmp n β := by
  have hn1 : 1 ≤ n := by omega
  rw [completeXYBlockMixer_eq_proj_decomp hn β (qubitOneHotKet_mem_fixedWeightSubspace q),
    inner_add_right, inner_smul_right, inner_smul_right,
    inner_qubitOneHotKet_oneHotUniformProj hn1 r q,
    inner_qubitOneHotKet_oneHotUniformProjPerp hn1 r q]
  split_ifs with hrq
  · rw [completeXYDiagAmp_def]; ring
  · rw [completeXYOffDiagAmp_def]; ring

/-- Multi-register product-mixer transition amplitude in terms of Hamming distance: for $n \ge 2$
and $z, x \in \mathrm{Fin}\,m \to \mathrm{Fin}\,n$,
$\langle z \mid U_M(\beta) \mid x \rangle = a_0(\beta)^{m - d(x, z)} a_1(\beta)^{d(x, z)}$. -/
theorem product_mixer_amplitude {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (z x : Fin m → Fin n) :
    ⟪productOneHotKet z, completeXYProductMixer m n β (productOneHotKet x)⟫_ℂ =
      completeXYDiagAmp n β ^ (m - hammingDist x z) *
        completeXYOffDiagAmp n β ^ hammingDist x z := by
  classical
  rw [inner_productOneHotKet_completeXYProductMixer_eq_prod]
  have hterm : ∀ b : Fin m,
      ⟪qubitOneHotKet (z b), completeXYBlockMixer n β (qubitOneHotKet (x b))⟫_ℂ =
        if x b = z b then completeXYDiagAmp n β else completeXYOffDiagAmp n β := by
    intro b
    rw [single_block_xy_amplitudes hn β (z b) (x b)]
    by_cases h : x b = z b
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
  have hcard : (Finset.univ.filter fun b : Fin m ↦ x b = z b).card +
      (Finset.univ.filter fun b : Fin m ↦ ¬ x b = z b).card = m := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun b ↦ x b = z b)
  have hne : (Finset.univ.filter fun b : Fin m ↦ ¬ x b = z b).card = hammingDist x z := rfl
  rw [hne] at hcard ⊢
  have heq : (Finset.univ.filter fun b : Fin m ↦ x b = z b).card = m - hammingDist x z := by
    omega
  rw [heq]

/-- Modulus factorization of the multi-register product-mixer transition amplitude for $n \ge 2$:
$|\langle z \mid U_M(\beta) \mid x \rangle| = |a_0(\beta)|^{m - d(x, z)} |a_1(\beta)|^{d(x, z)}$.
-/
theorem norm_product_mixer_amplitude {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) (z x : Fin m → Fin n) :
    ‖⟪productOneHotKet z, completeXYProductMixer m n β (productOneHotKet x)⟫_ℂ‖ =
      ‖completeXYDiagAmp n β‖ ^ (m - hammingDist x z) *
        ‖completeXYOffDiagAmp n β‖ ^ hammingDist x z := by
  rw [product_mixer_amplitude hn β z x, norm_mul, norm_pow, norm_pow]

end SingleBlockAndProductAmplitudes

/-! ### 3. Trigonometric Moduli, Transfer Weight $q_n(\beta)$, and Constructive Angle -/

section ModuliAndConstructiveAngle

private lemma completeXY_exp_decomp {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    let θ : ℝ := (n : ℝ) * β / (2 * ((n : ℝ) - 1))
    let φ : ℝ := ((n : ℝ) - 2) * β / (2 * ((n : ℝ) - 1))
    Complex.exp (-Complex.I * (β : ℂ)) =
        Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) ∧
      Complex.exp (Complex.I * (β : ℂ) / ((n : ℂ) - 1)) =
        Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
  intro θ φ
  have hn_real2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_real : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn1 : ((n : ℂ) - 1) ≠ 0 := by exact_mod_cast hn1_real
  rw [← Complex.exp_add, ← Complex.exp_add]
  refine ⟨congrArg Complex.exp ?_, congrArg Complex.exp ?_⟩ <;>
    { dsimp only [θ, φ]; push_cast; field_simp; ring }

private lemma norm_exp_neg_I_ofReal (φ : ℝ) :
    ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
  have h : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Exact modulus of the off-diagonal single-block transition amplitude for $n \ge 2$:
$|a_1(\beta)| = \frac{2}{n}\left|\sin\left(\frac{n\beta}{2(n - 1)}\right)\right|$. -/
theorem norm_completeXYOffDiagAmp {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    ‖completeXYOffDiagAmp n β‖ =
      (2 / (n : ℝ)) * |Real.sin ((n : ℝ) * β / (2 * ((n : ℝ) - 1)))| := by
  set θ : ℝ := (n : ℝ) * β / (2 * ((n : ℝ) - 1))
  set φ : ℝ := ((n : ℝ) - 2) * β / (2 * ((n : ℝ) - 1))
  rcases completeXY_exp_decomp hn β with ⟨h1, h2⟩
  have hsin :
      Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
        -(2 * Complex.I) * (Real.sin θ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    ring_nf
    rw [hI2]
    ring
  have hfactor :
      completeXYOffDiagAmp n β =
        ((1 / (n : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
          (-(2 * Complex.I) * (Real.sin θ : ℂ)) := by
    rw [completeXYOffDiagAmp_def, h1, h2, ← mul_sub, hsin,
      show ((1 / (n : ℝ) : ℝ) : ℂ) = 1 / (n : ℂ) by push_cast; rfl]
    exact (mul_assoc _ _ _).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [hfactor]
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, norm_exp_neg_I_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  ring

/-- Exact squared modulus of the diagonal single-block transition amplitude for $n \ge 2$:
$|a_0(\beta)|^2 = 1 - \frac{4(n - 1)}{n^2} \sin^2\left(\frac{n\beta}{2(n - 1)}\right)$. -/
theorem norm_sq_completeXYDiagAmp {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    ‖completeXYDiagAmp n β‖ ^ 2 =
      1 - (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) *
        Real.sin ((n : ℝ) * β / (2 * ((n : ℝ) - 1))) ^ 2 := by
  set θ : ℝ := (n : ℝ) * β / (2 * ((n : ℝ) - 1))
  set φ : ℝ := ((n : ℝ) - 2) * β / (2 * ((n : ℝ) - 1))
  rcases completeXY_exp_decomp hn β with ⟨h1, h2⟩
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hneg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  have hinner :
      (1 / (n : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) +
          (1 - 1 / (n : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (((1 - 2 / (n : ℝ)) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [hexp_neg, hexp_pos]; push_cast; field_simp; ring
  have hfactor :
      completeXYDiagAmp n β =
        Complex.exp (-Complex.I * (φ : ℂ)) *
          ((Real.cos θ : ℂ) + (((1 - 2 / (n : ℝ)) * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    rw [completeXYDiagAmp_def, h1, h2, ← hinner]; ring
  rw [hfactor, norm_mul, norm_exp_neg_I_ofReal, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I, Real.cos_sq']
  field_simp; ring

/-- Exact modulus of the diagonal single-block transition amplitude for $n \ge 2$. -/
theorem norm_completeXYDiagAmp {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    ‖completeXYDiagAmp n β‖ =
      Real.sqrt (1 - (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) *
        Real.sin ((n : ℝ) * β / (2 * ((n : ℝ) - 1))) ^ 2) := by
  rw [← norm_sq_completeXYDiagAmp hn β, Real.sqrt_sq (norm_nonneg _)]

/-- Effective complete-graph XY half-phase difference $\theta_n(\beta) = \frac{n\beta}{2(n - 1)}$.
-/
noncomputable def xyPhaseAngle (n : ℕ) (β : ℝ) : ℝ :=
  (n : ℝ) * β / (2 * ((n : ℝ) - 1))

/-- Definitional expansion of `xyPhaseAngle`. -/
lemma xyPhaseAngle_def (n : ℕ) (β : ℝ) :
    xyPhaseAngle n β = (n : ℝ) * β / (2 * ((n : ℝ) - 1)) := by
  rfl

/-- Total one-layer single-block $\ell^1$ transition weight
$q_n(\beta) = |a_0(\beta)| + (n - 1)|a_1(\beta)|$. -/
noncomputable def oneLayerTransferWeight (n : ℕ) (β : ℝ) : ℝ :=
  ‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖

/-- Definitional expansion of `oneLayerTransferWeight`. -/
lemma oneLayerTransferWeight_def (n : ℕ) (β : ℝ) :
    oneLayerTransferWeight n β =
      ‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ := by
  rfl

/-- Closed trigonometric formula for the one-layer transfer weight $q_n(\beta)$ for $n \ge 2$ in
terms of $\theta_n(\beta) = \frac{n\beta}{2(n - 1)}$. -/
theorem oneLayerTransferWeight_eq_closed_form {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    oneLayerTransferWeight n β =
      Real.sqrt (1 - (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * Real.sin (xyPhaseAngle n β) ^ 2) +
        (2 * ((n : ℝ) - 1) / (n : ℝ)) * |Real.sin (xyPhaseAngle n β)| := by
  rw [oneLayerTransferWeight_def, norm_completeXYDiagAmp hn β, norm_completeXYOffDiagAmp hn β,
    ← xyPhaseAngle_def]
  ring

private lemma norm_sq_diag_add_offDiag {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    ‖completeXYDiagAmp n β‖ ^ 2 + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ ^ 2 = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  rw [norm_sq_completeXYDiagAmp hn β, norm_completeXYOffDiagAmp hn β, mul_pow, sq_abs]
  field_simp; ring

/-- Universal one-layer $\ell^1$ lower bound: for $n \ge 2$ and every $\beta \in \mathbb{R}$,
$1 \le q_n(\beta)$. -/
theorem one_le_oneLayerTransferWeight {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    1 ≤ oneLayerTransferWeight n β := by
  set d : ℝ := ‖completeXYDiagAmp n β‖
  set a : ℝ := ‖completeXYOffDiagAmp n β‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hunit : d ^ 2 + ((n : ℝ) - 1) * a ^ 2 = 1 := norm_sq_diag_add_offDiag hn β
  have hsq : (1 : ℝ) ^ 2 ≤ (d + ((n : ℝ) - 1) * a) ^ 2 := by
    have hid :
        (d + ((n : ℝ) - 1) * a) ^ 2 =
          (d ^ 2 + ((n : ℝ) - 1) * a ^ 2) +
            (2 * ((n : ℝ) - 1) * d * a + ((n : ℝ) - 1) * ((n : ℝ) - 2) * a ^ 2) := by ring
    rw [hid, hunit, one_pow]
    have ht1 : 0 ≤ 2 * ((n : ℝ) - 1) * d * a := by positivity
    have ht2 : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) * a ^ 2 := by positivity
    linarith
  rw [oneLayerTransferWeight_def]
  exact (sq_le_sq₀ zero_le_one (add_nonneg hd0 (mul_nonneg hn1 ha0))).mp hsq

/-- Strict amplification characterization for $n \ge 3$: $1 < q_n(\beta)$ holds if and only if
$\sin\theta_n(\beta) \ne 0$. -/
theorem one_lt_oneLayerTransferWeight_iff_sin_ne_zero {n : ℕ} (hn : 3 ≤ n) (β : ℝ) :
    1 < oneLayerTransferWeight n β ↔ Real.sin (xyPhaseAngle n β) ≠ 0 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun hlt hsin ↦ ?_, fun hsin ↦ ?_⟩
  · rw [oneLayerTransferWeight_eq_closed_form hn2 β, hsin] at hlt
    simp at hlt
  · set d : ℝ := ‖completeXYDiagAmp n β‖
    set a : ℝ := ‖completeXYOffDiagAmp n β‖
    have hd0 : 0 ≤ d := norm_nonneg _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ha_pos : 0 < a := by
      dsimp only [a]
      rw [norm_completeXYOffDiagAmp hn2 β, ← xyPhaseAngle_def]
      exact mul_pos (div_pos two_pos hn_pos) (abs_pos.mpr hsin)
    have hn_real3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn2' : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hunit : d ^ 2 + ((n : ℝ) - 1) * a ^ 2 = 1 := norm_sq_diag_add_offDiag hn2 β
    have hsq : (1 : ℝ) ^ 2 < (d + ((n : ℝ) - 1) * a) ^ 2 := by
      have hid :
          (d + ((n : ℝ) - 1) * a) ^ 2 =
            (d ^ 2 + ((n : ℝ) - 1) * a ^ 2) +
              (2 * ((n : ℝ) - 1) * d * a + ((n : ℝ) - 1) * ((n : ℝ) - 2) * a ^ 2) := by ring
      rw [hid, hunit, one_pow]
      have ht1 : 0 ≤ 2 * ((n : ℝ) - 1) * d * a := by positivity
      have ht2 : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) * a ^ 2 := by positivity
      linarith
    rw [oneLayerTransferWeight_def]
    exact (sq_lt_sq₀ zero_le_one (add_nonneg hd0 (mul_nonneg hn1.le ha_pos.le))).mp hsq

/-- Constructive mixer angle $\beta_\star(n) = \frac{\pi(n - 1)}{n}$ maximizing the one-layer
one-hot transfer weight $q_n(\beta)$ for $n \ge 4$. -/
noncomputable def constructiveXYAngle (n : ℕ) : ℝ :=
  Real.pi * ((n : ℝ) - 1) / n

/-- Definitional expansion of `constructiveXYAngle`. -/
lemma constructiveXYAngle_def (n : ℕ) :
    constructiveXYAngle n = Real.pi * ((n : ℝ) - 1) / n := by
  rfl

private lemma sin_angle_at_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    Real.sin ((n : ℝ) * constructiveXYAngle n / (2 * ((n : ℝ) - 1))) = 1 := by
  have hn_real2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have harg : (n : ℝ) * constructiveXYAngle n / (2 * ((n : ℝ) - 1)) = Real.pi / 2 := by
    rw [constructiveXYAngle_def]; field_simp
  rw [harg, Real.sin_pi_div_two]

/-- At the constructive angle $\beta_\star(n)$, the off-diagonal amplitude modulus equals
$\frac{2}{n}$ for $n \ge 2$. -/
theorem norm_completeXYOffDiagAmp_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    ‖completeXYOffDiagAmp n (constructiveXYAngle n)‖ = 2 / (n : ℝ) := by
  rw [norm_completeXYOffDiagAmp hn, sin_angle_at_constructiveXYAngle hn, abs_one, mul_one]

/-- At the constructive angle $\beta_\star(n)$, the diagonal amplitude modulus equals
$\frac{n - 2}{n}$ for $n \ge 2$. -/
theorem norm_completeXYDiagAmp_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    ‖completeXYDiagAmp n (constructiveXYAngle n)‖ = ((n : ℝ) - 2) / (n : ℝ) := by
  have hn_real2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) ≤ ((n : ℝ) - 2) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
  rw [norm_completeXYDiagAmp hn, sin_angle_at_constructiveXYAngle hn, one_pow, mul_one]
  have hid :
      1 - 4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 = (((n : ℝ) - 2) / (n : ℝ)) ^ 2 := by
    field_simp; ring
  rw [hid, Real.sqrt_sq hn2]

/-- At the constructive angle $\beta_\star(n)$, the one-layer transfer weight equals
$3 - \frac{4}{n}$ for $n \ge 2$. -/
theorem oneLayerTransferWeight_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    oneLayerTransferWeight n (constructiveXYAngle n) = 3 - 4 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  rw [oneLayerTransferWeight_def, norm_completeXYDiagAmp_constructiveXYAngle hn,
    norm_completeXYOffDiagAmp_constructiveXYAngle hn]
  field_simp; ring

/-- Global maximization of the one-layer transfer weight at $\beta_\star(n)$ for $n \ge 4$:
for every $\beta \in \mathbb{R}$, $q_n(\beta) \le q_n(\beta_\star(n)) = 3 - \frac{4}{n}$. -/
theorem oneLayerTransferWeight_le_constructiveXYAngle {n : ℕ} (hn : 4 ≤ n) (β : ℝ) :
    oneLayerTransferWeight n β ≤ oneLayerTransferWeight n (constructiveXYAngle n) := by
  have hn2 : 2 ≤ n := by omega
  have hn_real4 : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set s : ℝ := |Real.sin ((n : ℝ) * β / (2 * ((n : ℝ) - 1)))|
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hu0 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hrhs_nonneg :
      0 ≤ ((n : ℝ) - 2) / (n : ℝ) + (2 * ((n : ℝ) - 1) / (n : ℝ)) * (1 - s) := by
    have h1 : (0 : ℝ) ≤ ((n : ℝ) - 2) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    have h2 : (0 : ℝ) ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    nlinarith
  have hdiag_le :
      ‖completeXYDiagAmp n β‖ ≤
        ((n : ℝ) - 2) / (n : ℝ) + (2 * ((n : ℝ) - 1) / (n : ℝ)) * (1 - s) := by
    rw [norm_completeXYDiagAmp hn2 β]
    refine Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, ?_⟩
    rw [← sq_abs (Real.sin ((n : ℝ) * β / (2 * ((n : ℝ) - 1))))]
    change 1 - (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * s ^ 2 ≤
      (((n : ℝ) - 2) / (n : ℝ) + (2 * ((n : ℝ) - 1) / (n : ℝ)) * (1 - s)) ^ 2
    have hdiff :
        (((n : ℝ) - 2) / (n : ℝ) + (2 * ((n : ℝ) - 1) / (n : ℝ)) * (1 - s)) ^ 2 -
            (1 - (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * s ^ 2) =
          (4 * ((n : ℝ) - 1) * ((n : ℝ) - 4) * (1 - s) +
            4 * (n : ℝ) * ((n : ℝ) - 1) * (1 - s) ^ 2) / (n : ℝ) ^ 2 := by
      field_simp; ring
    have hnum_nonneg :
        0 ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 4) * (1 - s) +
          4 * (n : ℝ) * ((n : ℝ) - 1) * (1 - s) ^ 2 := by
      have h_n1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have h_n4 : (0 : ℝ) ≤ (n : ℝ) - 4 := by linarith
      have ht1 : 0 ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 4) * (1 - s) := by positivity
      have ht2 : 0 ≤ 4 * (n : ℝ) * ((n : ℝ) - 1) * (1 - s) ^ 2 := by positivity
      linarith
    have hdiv_nonneg :
        0 ≤ (4 * ((n : ℝ) - 1) * ((n : ℝ) - 4) * (1 - s) +
          4 * (n : ℝ) * ((n : ℝ) - 1) * (1 - s) ^ 2) / (n : ℝ) ^ 2 :=
      div_nonneg hnum_nonneg (sq_nonneg _)
    linarith
  rw [oneLayerTransferWeight_def, norm_completeXYOffDiagAmp hn2 β,
    oneLayerTransferWeight_constructiveXYAngle hn2]
  have halg :
      ((n : ℝ) - 2) / (n : ℝ) + (2 * ((n : ℝ) - 1) / (n : ℝ)) * (1 - s) +
          ((n : ℝ) - 1) * ((2 / (n : ℝ)) * s) =
        3 - 4 / (n : ℝ) := by
    field_simp; ring
  linarith

/-- Concrete benchmark witness on `QubitSpace 4`: at $\beta_\star(4) = \frac{3\pi}{4}$, the
complete-graph XY block mixer achieves diagonal amplitude modulus $\frac{1}{2}$, off-diagonal
amplitude modulus $\frac{1}{2}$, and maximum one-layer $\ell^1$ transfer weight $2$. -/
theorem witness_completeXYBlockMixer_fin_four :
    ‖completeXYDiagAmp 4 (constructiveXYAngle 4)‖ = 1 / 2 ∧
      ‖completeXYOffDiagAmp 4 (constructiveXYAngle 4)‖ = 1 / 2 ∧
      oneLayerTransferWeight 4 (constructiveXYAngle 4) = 2 ∧
      ∀ β : ℝ, oneLayerTransferWeight 4 β ≤ 2 := by
  have hdiag : ‖completeXYDiagAmp 4 (constructiveXYAngle 4)‖ = 1 / 2 := by
    rw [norm_completeXYDiagAmp_constructiveXYAngle (by decide)]; norm_num
  have hoff : ‖completeXYOffDiagAmp 4 (constructiveXYAngle 4)‖ = 1 / 2 := by
    rw [norm_completeXYOffDiagAmp_constructiveXYAngle (by decide)]; norm_num
  have hw : oneLayerTransferWeight 4 (constructiveXYAngle 4) = 2 := by
    rw [oneLayerTransferWeight_constructiveXYAngle (by decide)]; norm_num
  exact ⟨hdiag, hoff, hw, fun β ↦
    (oneLayerTransferWeight_le_constructiveXYAngle (by decide) β).trans_eq hw⟩

end ModuliAndConstructiveAngle

end Papers.arxiv_2607_13630
