module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21466.MultiwaySweep

/-!
# Additive Mixtures and a $P$-Spectral Multiway Sweep

Formalization of Section 5 (`\label{sec:additive-mixture}`) of `arXiv:2608.21466v1`:

1. **Additive mixture kernel and objective**: `additiveMixture` ($A_{\mathcal O} =
   \frac{1}{2}(P + G_{\mathcal O})$), stochasticity, $\pi$-stationarity, $\pi$-reversibility,
   and `additiveMixtureObj` ($H(\mathcal O) = \|A_{\mathcal O} - \Pi\|_{F,\pi}^2$).
2. **Proposition 2 (`\label{prop:additive-mixture-identity}`) and cut form**: trace identity
   `additiveMixtureObj_eq_trace` (`\label{eq:H-trace}`), partition-independent constant
   `additiveMixtureConst` ($C_{P,k}$, `\label{eq:H-constant}`), reduced objective
   `additiveMixtureObj_eq_reduction` (`\label{eq:H-reduction}`), argmin equivalences, and
   `trace_centeredGibbs_mul_eq_ncut` (`\label{eq:QP-cut}`).
3. **Bottom spectral subspace of $P$ and $\delta_P$**: `additiveEmbedding` ($\Psi$),
   `additiveCentroid` ($\nu_i$), `additiveProj` ($E_{k-1}^P$), `additiveSubspace`,
   `additiveRoundingErr` ($\delta_P(\mathcal O)$), `additiveRoundingErr_identities`
   (`\label{eq:delta-P-identities}`), and `additiveMixtureLowerBound_le_opt`
   (`\label{eq:H-relaxed-lower-bound}`).
4. **Algorithm 3, Theorem 3 (`\label{thm:H-sandwich}`), Corollary 3 (`\label{cor:H-algorithm}`),
   and PSD equivalence**: `additiveSpectralGap` ($g_P$), `additiveSpectralWidth` ($W_P$),
   `hSandwich`, `hAlgorithm_data_bound`, `hAlgorithm_rho_bound`,
   `hAlgorithm_exact_minimizer_bound`, `hAlgorithm_a_posteriori`, `hAlgorithm_exact_subspace`,
   and equivalence with $P^2$ embeddings when $P$ is positive semidefinite on $\ell^2_0(\pi)$.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2608_21466

/-! ### 1. Additive Mixture Kernel, Objective, and Proposition 2 -/

section AdditiveMixtureCore
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Additive mixture kernel `\label{sec:additive-mixture}`
$A_{\mathcal O} := \frac{P + G_{\mathcal O}}{2}$. -/
noncomputable def additiveMixture (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : Matrix X X ℝ :=
  (1 / 2 : ℝ) • (P + gibbsKernelOfPart π O)
lemma additiveMixture_def (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    additiveMixture P π O = (1 / 2 : ℝ) • (P + gibbsKernelOfPart π O) := by rfl
@[simp, grind =] lemma additiveMixture_apply (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) (x y : X) :
    additiveMixture P π O x y = (1 / 2 : ℝ) * (P x y + gibbsKernelOfPart π O x y) := by rfl

lemma isStochasticMatrix_additiveMixture {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) : IsStochasticMatrix (additiveMixture P π O) := by
  have hG := isStochasticMatrix_gibbsKernelOfPart hπ_pos O
  refine ⟨fun x y ↦ mul_nonneg (by norm_num) (add_nonneg (hP.nonneg x y) (hG.nonneg x y)),
    fun x ↦ ?_⟩
  simp only [additiveMixture_apply, ← mul_sum, sum_add_distrib, hP.row_sum x, hG.row_sum x]
  norm_num

lemma isReversibleMeasure_additiveMixture {P : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure P π) (O : Finpartition (Finset.univ : Finset X)) :
    IsReversibleMeasure (additiveMixture P π O) π := fun x y ↦ by
  simp only [additiveMixture_apply]
  linear_combination (1 / 2 : ℝ) * hrev x y +
    (1 / 2 : ℝ) * isReversibleMeasure_gibbsKernelOfPart π O x y

lemma isStationaryMeasure_additiveMixture {P : Matrix X X ℝ} {π : X → ℝ}
    (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    IsStationaryMeasure (additiveMixture P π O) π := by
  rw [isStationaryMeasure_iff]; ext y
  have hP_y := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
  have hG_y := congrFun ((isStationaryMeasure_iff _ π).mp
    (isStationaryMeasure_gibbsKernelOfPart hπ_pos O)) y
  simp only [Matrix.vecMul, dotProduct] at hP_y hG_y ⊢
  calc ∑ x : X, π x * additiveMixture P π O x y
      = (1 / 2 : ℝ) * ((∑ x : X, π x * P x y) + ∑ x : X, π x * gibbsKernelOfPart π O x y) := by
          rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun _ _ ↦ by
            simp only [additiveMixture_apply]; ring
    _ = π y := by rw [hP_y, hG_y]; ring

/-- Squared weighted Frobenius objective `\label{eq:H-definition}`
$H(\mathcal O) := \|A_{\mathcal O} - \Pi\|_{F,\pi}^2$. -/
noncomputable def additiveMixtureObj (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  weightedFrobeniusNormSq π (additiveMixture P π O - stationaryProj π)
lemma additiveMixtureObj_def (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : additiveMixtureObj P π O =
      weightedFrobeniusNormSq π (additiveMixture P π O - stationaryProj π) := by rfl
lemma additiveMixtureObj_nonneg (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) : 0 ≤ additiveMixtureObj P π O :=
  weightedFrobeniusNormSq_nonneg hπ_pos _

/-- Partition-independent constant `\label{eq:H-constant}`
$C_{P,k} := \frac{1}{4}\mathrm{Tr}(P^2) + \frac{k - 2}{4}$. -/
noncomputable def additiveMixtureConst (P : Matrix X X ℝ) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (P ^ 2).trace + ((k : ℝ) - 2) / 4
lemma additiveMixtureConst_def (P : Matrix X X ℝ) (k : ℕ) :
    additiveMixtureConst P k = (1 / 4 : ℝ) * (P ^ 2).trace + ((k : ℝ) - 2) / 4 := by rfl

/-- Proposition 2 (`\label{prop:additive-mixture-identity}`, `\label{eq:H-trace}`):
$H(\mathcal O) = \mathrm{Tr}\!\left(\frac{1}{4} P^2 + \frac{1}{2} G_{\mathcal O} P +
\frac{1}{4} G_{\mathcal O} - \Pi\right)$. -/
theorem additiveMixtureObj_eq_trace {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) : additiveMixtureObj P π O =
      ((1 / 4 : ℝ) • P ^ 2 + (1 / 2 : ℝ) • (gibbsKernelOfPart π O * P) +
        (1 / 4 : ℝ) • gibbsKernelOfPart π O - stationaryProj π).trace := by
  let A := additiveMixture P π O; let G := gibbsKernelOfPart π O; let Pi := stationaryProj π
  have hA_stoch := isStochasticMatrix_additiveMixture hP hπ_pos O
  have hA_rev := isReversibleMeasure_additiveMixture hrev O
  have hadj : weightedAdjoint π (A - Pi) = A - Pi :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos _).mp fun x y ↦ by
      simp only [Matrix.sub_apply, mul_sub, A, Pi, stationaryProj_apply]
      rw [hA_rev x y, mul_comm (π x) (π y)]
  have hPiA : Pi * A = Pi := stationaryProj_mul_of_invariant fun y ↦ by
    simpa [Matrix.vecMul, dotProduct] using
      congrFun ((isStationaryMeasure_iff A π).mp (hA_rev.isStationaryMeasure hA_stoch)) y
  have hH_sq : additiveMixtureObj P π O = (A * A - Pi).trace := by
    rw [additiveMixtureObj_def, weightedFrobeniusNormSq_def,
      weightedFrobeniusInner_eq_trace_weightedAdjoint_mul, hadj, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, mul_stationaryProj_of_row_sum π hA_stoch.row_sum, hPiA,
      stationaryProj_mul_self hπ.sum_eq_one]
    congr 1; abel
  have hA_sq : A * A = (1 / 4 : ℝ) • (P ^ 2 + P * G + G * P + G) := by
    dsimp only [A, G]
    rw [additiveMixture_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, gibbsKernelOfPart_mul_self hπ_pos O,
      show P * P + P * gibbsKernelOfPart π O + (gibbsKernelOfPart π O * P + gibbsKernelOfPart π O) =
        P ^ 2 + P * gibbsKernelOfPart π O + gibbsKernelOfPart π O * P + gibbsKernelOfPart π O by
          rw [sq]; abel]
    norm_num
  rw [hH_sq, hA_sq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_mul_comm P G, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [smul_eq_mul]; ring

/-- Proposition 2 (`\label{prop:additive-mixture-identity}`, `\label{eq:H-reduction}`):
for any $k$-block partition $\mathcal O$,
$H(\mathcal O) = C_{P,k} + \frac{1}{2}\mathrm{Tr}(Q_{\mathcal O} P)$. -/
theorem additiveMixtureObj_eq_reduction {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {k : ℕ} (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    additiveMixtureObj P π O =
      additiveMixtureConst P k + (1 / 2 : ℝ) * (centeredGibbs π O * P).trace := by
  have hPi_P : stationaryProj π * P = stationaryProj π := stationaryProj_mul_of_invariant fun y ↦ by
    simpa [Matrix.vecMul, dotProduct] using
      congrFun ((isStationaryMeasure_iff P π).mp (hrev.isStationaryMeasure hP)) y
  have hGP : (gibbsKernelOfPart π O * P).trace = 1 + (centeredGibbs π O * P).trace := by
    rw [show gibbsKernelOfPart π O * P = stationaryProj π * P + centeredGibbs π O * P by
        rw [centeredGibbs_def, Matrix.sub_mul]; abel,
      Matrix.trace_add, hPi_P, trace_stationaryProj hπ]
  rw [additiveMixtureObj_eq_trace hP hrev hπ hπ_pos O, additiveMixtureConst_def,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hGP,
    trace_gibbsKernelOfPart hπ_pos O, trace_stationaryProj hπ, hO]
  ring

lemma additiveMixtureObj_le_iff_trace_le {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {k : ℕ} {O₁ O₂ : Finpartition (Finset.univ : Finset X)}
    (hO₁ : O₁.parts.card = k) (hO₂ : O₂.parts.card = k) :
    additiveMixtureObj P π O₁ ≤ additiveMixtureObj P π O₂ ↔
      (centeredGibbs π O₁ * P).trace ≤ (centeredGibbs π O₂ * P).trace := by
  rw [additiveMixtureObj_eq_reduction hP hrev hπ hπ_pos O₁ hO₁,
    additiveMixtureObj_eq_reduction hP hrev hπ hπ_pos O₂ hO₂]
  constructor <;> intro h <;> linarith

lemma isMinOn_additiveMixtureObj_iff {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {k : ℕ} {O : Finpartition (Finset.univ : Finset X)}
    (hO : O.parts.card = k) : IsMinOn (additiveMixtureObj P π) {O' | O'.parts.card = k} O ↔
      IsMinOn (fun O' ↦ (centeredGibbs π O' * P).trace) {O' | O'.parts.card = k} O := by
  rw [isMinOn_iff, isMinOn_iff]
  exact ⟨fun h O' hO' ↦ (additiveMixtureObj_le_iff_trace_le hP hrev hπ hπ_pos hO hO').mp (h O' hO'),
    fun h O' hO' ↦ (additiveMixtureObj_le_iff_trace_le hP hrev hπ hπ_pos hO hO').mpr (h O' hO')⟩

/-- Argmin equivalence in Proposition 2 (`\label{prop:additive-mixture-identity}`):
$\mathrm{argmin}_{|\mathcal O|=k} H(\mathcal O) =
\mathrm{argmin}_{|\mathcal O|=k} \mathrm{Tr}(Q_{\mathcal O} P)$. -/
theorem argmin_additiveMixtureObj_eq {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) :
    {O : Finpartition (Finset.univ : Finset X) |
        O.parts.card = k ∧ IsMinOn (additiveMixtureObj P π) {O' | O'.parts.card = k} O} =
      {O : Finpartition (Finset.univ : Finset X) | O.parts.card = k ∧
        IsMinOn (fun O' ↦ (centeredGibbs π O' * P).trace) {O' | O'.parts.card = k} O} := by
  ext O; exact and_congr_right fun hO ↦ isMinOn_additiveMixtureObj_iff hP hrev hπ hπ_pos hO

/-- Cut identity (`\label{eq:QP-cut}`):
$\mathrm{Tr}(Q_{\mathcal O} P) = k - 1 - \mathrm{Ncut}_P(\mathcal O)$. -/
theorem trace_centeredGibbs_mul_eq_ncut {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) :
    (centeredGibbs π O * P).trace = ((O.parts.card : ℝ) - 1) - ncut π P O := by
  rw [trace_centeredGibbs_mul_eq_sub_ncut hπ hπ_pos hP.row_sum O, one_mul]

lemma additiveMixtureObj_eq_ncut {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {k : ℕ} (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    additiveMixtureObj P π O =
      additiveMixtureConst P k + (1 / 2 : ℝ) * (((k : ℝ) - 1) - ncut π P O) := by
  rw [additiveMixtureObj_eq_reduction hP hrev hπ hπ_pos O hO,
    trace_centeredGibbs_mul_eq_ncut hP hπ hπ_pos O, hO]

lemma isMinOn_additiveMixtureObj_iff_isMaxOn_ncut {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {k : ℕ} {O : Finpartition (Finset.univ : Finset X)}
    (hO : O.parts.card = k) : IsMinOn (additiveMixtureObj P π) {O' | O'.parts.card = k} O ↔
      IsMaxOn (ncut π P) {O' | O'.parts.card = k} O := by
  rw [isMinOn_additiveMixtureObj_iff hP hrev hπ hπ_pos hO, isMinOn_iff, isMaxOn_iff]
  refine ⟨fun h O' hO' ↦ ?_, fun h O' hO' ↦ ?_⟩ <;>
    have hO'' : O'.parts.card = k := hO' <;>
    have h1 := trace_centeredGibbs_mul_eq_ncut hP hπ hπ_pos O <;>
    have h2 := trace_centeredGibbs_mul_eq_ncut hP hπ hπ_pos O' <;>
    rw [hO] at h1 <;> rw [hO''] at h2
  · linarith [h O' hO']
  · linarith [h O' hO']

end AdditiveMixtureCore

/-! ### 2. Bottom Spectral Subspace of $P$, $L_H$, and $\delta_P$ -/

section BottomPSubspace
variable {X : Type*} [Fintype X]

/-- Spectral embedding `\label{eq:P-spectral-embedding}`
$\Psi(x) = (\psi_1(x), \dots, \psi_{k-1}(x)) \in \mathbb{R}^{k-1}$. -/
noncomputable def additiveEmbedding (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) (x : X) :
    EuclideanSpace ℝ (Fin (k - 1)) := rawEmbeddingOf (bottomFrame u (k - 1)) x
lemma additiveEmbedding_def (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) (x : X) :
    additiveEmbedding u k x = rawEmbeddingOf (bottomFrame u (k - 1)) x := by rfl
@[simp, grind =] lemma additiveEmbedding_apply (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (x : X) (j : Fin (k - 1)) :
    additiveEmbedding u k x j = bottomFrame u (k - 1) j x := by
  rw [additiveEmbedding_def, rawEmbeddingOf_apply]

/-- Weighted block centroid $\nu_A = \frac{1}{\pi(A)} \sum_{x \in A} \pi(x) \Psi(x)$. -/
noncomputable def additiveCentroid (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (A : Finset X) : EuclideanSpace ℝ (Fin (k - 1)) :=
  blockCentroidOf π (bottomFrame u (k - 1)) A
lemma additiveCentroid_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (A : Finset X) :
    additiveCentroid π u k A = blockCentroidOf π (bottomFrame u (k - 1)) A := by rfl
@[simp, grind =] lemma additiveCentroid_apply (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (A : Finset X) (j : Fin (k - 1)) : additiveCentroid π u k A j =
      (∑ x ∈ A, π x)⁻¹ * ∑ x ∈ A, π x * bottomFrame u (k - 1) j x := by
  rw [additiveCentroid_def, blockCentroidOf_apply]

/-- Spectral projection matrix $E_{k-1}^P = \sum_{j=1}^{k-1} \psi_j \otimes_\pi \psi_j$. -/
def additiveProj (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) : Matrix X X ℝ :=
  bottomProjOf π (bottomFrame u (k - 1))
lemma additiveProj_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) :
    additiveProj π u k = bottomProjOf π (bottomFrame u (k - 1)) := by rfl
@[simp, grind =] lemma additiveProj_apply (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (x y : X) : additiveProj π u k x y =
      ∑ j : Fin (k - 1), bottomFrame u (k - 1) j x * (π y * bottomFrame u (k - 1) j y) := by
  rw [additiveProj_def, bottomProjOf_apply]

/-- Bottom spectral subspace $\mathrm{span}\{\psi_1, \dots, \psi_{k-1}\}$ in Euclidean space. -/
noncomputable def additiveSubspace (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ X) := bottomSubspaceOf π (bottomFrame u (k - 1))
lemma additiveSubspace_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) :
    additiveSubspace π u k = bottomSubspaceOf π (bottomFrame u (k - 1)) := by rfl
lemma additiveSubspace_eq_spectralSubspace (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) : additiveSubspace π u k = spectralSubspace π u k := by
  rw [additiveSubspace_def, spectralSubspace_def]

lemma sum_smul_additiveEmbedding_eq_zero {B : Matrix X X ℝ} {π : X → ℝ}
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {k : ℕ} (hkn : k ≤ Fintype.card X - 1) :
    ∑ x : X, π x • additiveEmbedding u k x = 0 :=
  sum_smul_rawEmbeddingOf_eq_zero (bottomFrame_mem_centeredSubspace hu (by omega))
lemma sum_mul_norm_sq_additiveEmbedding {B : Matrix X X ℝ} {π : X → ℝ}
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {k : ℕ} (hkn : k ≤ Fintype.card X - 1) :
    ∑ x : X, π x * ‖additiveEmbedding u k x‖ ^ 2 = ((k - 1 : ℕ) : ℝ) :=
  sum_mul_norm_sq_rawEmbeddingOf fun j ↦ by simpa using l2Inner_bottomFrame hu (by omega) j j

section WithDecidableEq
variable [DecidableEq X]

/-- Spectral rounding error `\label{eq:delta-P}`
$\delta_P(\mathcal O) := \sum_{j=1}^{k-1} \|(I - G_{\mathcal O})\psi_j\|_\pi^2$. -/
noncomputable def additiveRoundingErr (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  roundingErrOf π (bottomFrame u (k - 1)) O
lemma additiveRoundingErr_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    additiveRoundingErr π u k O = roundingErrOf π (bottomFrame u (k - 1)) O := by rfl
lemma additiveRoundingErr_eq_spectralRoundingErr (π : X → ℝ)
    (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    additiveRoundingErr π u k O = spectralRoundingErr π u k O := by
  rw [additiveRoundingErr_def, spectralRoundingErr_def]
lemma additiveRoundingErr_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ)
    (O : Finpartition (Finset.univ : Finset X)) : 0 ≤ additiveRoundingErr π u k O :=
  roundingErrOf_nonneg hπ _ O

lemma additiveRoundingErr_eq_sub_trace {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ Fintype.card X - 1) (O : Finpartition (Finset.univ : Finset X)) :
    additiveRoundingErr π u k O =
      ((k : ℝ) - 1) - (additiveProj π u k * centeredGibbs π O).trace := by
  rw [additiveRoundingErr_def, additiveProj_def, roundingErrOf_eq_sub_trace hπ hπ_pos
    (bottomFrame_mem_centeredSubspace hu (by omega))
    (fun j ↦ by simpa using l2Inner_bottomFrame hu (by omega) j j) O,
    Nat.cast_sub hk1, Nat.cast_one]

/-- Four-way rounding identity (`\label{eq:delta-P-identities}`): for any `P`-eigenbasis `u`
and any $k$-block partition $\mathcal O$, $\delta_P(\mathcal O)$ equals the weighted $k$-means
distortion, $\frac{1}{2} \|E_{k-1}^P - Q_{\mathcal O}\|_{F,\pi}^2$, the squared Frobenius
sine, and the sum of squared principal sines. -/
theorem additiveRoundingErr_identities {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    additiveRoundingErr π u k O = ∑ A ∈ O.parts, ∑ x ∈ A,
          π x * ‖additiveEmbedding u k x - additiveCentroid π u k A‖ ^ 2 ∧
      additiveRoundingErr π u k O =
        (1 / 2 : ℝ) * weightedFrobeniusNormSq π (additiveProj π u k - centeredGibbs π O) ∧
      additiveRoundingErr π u k O =
        ((additiveSubspace π u k).sinThetaFrobenius (centeredBlockEuclidSubspace π O)) ^ 2 ∧
      additiveRoundingErr π u k O = ∑ j : Fin (k - 1), (Real.sin
        ((additiveSubspace π u k).principalAngles (centeredBlockEuclidSubspace π O) j.1)) ^ 2 := by
  simpa only [additiveRoundingErr_def, additiveEmbedding_def, additiveCentroid_def,
    additiveProj_def, additiveSubspace_def] using frame_kmeans_identity_four_way hπ hπ_pos
    (bottomFrame_mem_centeredSubspace hu (by omega)) (l2Inner_bottomFrame hu (by omega)) O
    (by omega)

lemma additiveRoundingErr_eq_zero_iff_subspace_eq {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    additiveRoundingErr π u k O = 0 ↔ additiveSubspace π u k = centeredBlockEuclidSubspace π O := by
  simpa only [additiveRoundingErr_def, additiveSubspace_def] using
    roundingErrOf_eq_zero_iff_subspace_eq hπ hπ_pos
      (bottomFrame_mem_centeredSubspace hu (by omega)) (l2Inner_bottomFrame hu (by omega)) O
      (by omega)

/-- Relaxed lower bound `\label{eq:H-relaxed-lower-bound}`
$L_H := C_{P,k} + \frac{1}{2}\sum_{j=1}^{k-1} \lambda_j$. -/
noncomputable def additiveMixtureLowerBound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) : ℝ :=
  additiveMixtureConst P k + (1 / 2 : ℝ) * sumBottomEigVals (signedEigVal hP hrev hπ hπ_pos) (k - 1)
lemma additiveMixtureLowerBound_def {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) :
    additiveMixtureLowerBound hP hrev hπ hπ_pos k = additiveMixtureConst P k +
      (1 / 2 : ℝ) * sumBottomEigVals (signedEigVal hP hrev hπ hπ_pos) (k - 1) := by rfl
lemma additiveMixtureLowerBound_eq_sum_fin {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {k : ℕ} (hk : k ≤ Fintype.card X) :
    additiveMixtureLowerBound hP hrev hπ hπ_pos k = additiveMixtureConst P k +
      (1 / 2 : ℝ) * ∑ j : Fin (k - 1), signedEigVal hP hrev hπ hπ_pos ⟨j.1, by omega⟩ := by
  rw [additiveMixtureLowerBound_def, sumBottomEigVals_eq_sum_fin (by omega)]

/-- Optimal $k$-block additive-mixture objective
$H_k^* := \min_{|\mathcal O| = k} H(\mathcal O)$. -/
noncomputable def additiveMixtureOpt (P : Matrix X X ℝ) (π : X → ℝ) (k : ℕ) : ℝ :=
  optPartitionObj (additiveMixtureObj P π) k
lemma additiveMixtureOpt_def (P : Matrix X X ℝ) (π : X → ℝ) (k : ℕ) :
    additiveMixtureOpt P π k = optPartitionObj (additiveMixtureObj P π) k := by rfl

lemma additiveMixtureLowerBound_le_additiveMixtureObj {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) :
    additiveMixtureLowerBound hP hrev hπ hπ_pos O.parts.card ≤ additiveMixtureObj P π O := by
  rw [additiveMixtureLowerBound_def, additiveMixtureObj_eq_reduction hP hrev hπ hπ_pos O rfl]
  linarith [sumBottomEigVals_le_trace_centeredGibbs_mul hπ hπ_pos
    (monotone_signedEigVal hP hrev hπ hπ_pos) (isEigenbasisFor_signedEigFun hP hrev hπ hπ_pos) O]

/-- Spectral relaxation lower bound (`\label{eq:H-relaxed-lower-bound}`): $L_H \le H_k^*$. -/
theorem additiveMixtureLowerBound_le_opt {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {k : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) :
    additiveMixtureLowerBound hP hrev hπ hπ_pos k ≤ additiveMixtureOpt P π k := by
  obtain ⟨O, hO, hmin⟩ := exists_optPartitionObj (additiveMixtureObj P π) hk1 hkX
  rw [additiveMixtureOpt_def, ← hmin, ← hO]
  exact additiveMixtureLowerBound_le_additiveMixtureObj hP hrev hπ hπ_pos O

end WithDecidableEq
end BottomPSubspace

/-! ### 3. Theorem 3, Algorithm 3, and Corollary 3 -/

section AdditiveAlgorithm
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Signed spectral gap `\label{eq:gP-WP}` $g_P := \lambda_k - \lambda_{k-1}$ of $P$
on $\ell^2_0(\pi)$. -/
noncomputable def additiveSpectralGap {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) : ℝ :=
  eigGap (signedEigVal hP hrev hπ hπ_pos) k
lemma additiveSpectralGap_def {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) :
    additiveSpectralGap hP hrev hπ hπ_pos k = eigGap (signedEigVal hP hrev hπ hπ_pos) k := by rfl
lemma additiveSpectralGap_eq {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) : additiveSpectralGap hP hrev hπ hπ_pos k =
      signedEigVal hP hrev hπ hπ_pos ⟨k - 1, by omega⟩ -
        signedEigVal hP hrev hπ hπ_pos ⟨k - 2, by omega⟩ := eigGap_eq _ hk2 hkn
lemma additiveSpectralGap_nonneg {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) : 0 ≤ additiveSpectralGap hP hrev hπ hπ_pos k :=
  eigGap_nonneg (monotone_signedEigVal hP hrev hπ hπ_pos) hk2 hkn

/-- Signed spectral width `\label{eq:gP-WP}` $W_P := \lambda_{n-1} - \lambda_1$ of $P$
on $\ell^2_0(\pi)$. -/
noncomputable def additiveSpectralWidth {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) : ℝ :=
  eigWidth (signedEigVal hP hrev hπ hπ_pos)
lemma additiveSpectralWidth_def {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    additiveSpectralWidth hP hrev hπ hπ_pos = eigWidth (signedEigVal hP hrev hπ hπ_pos) := by rfl
lemma additiveSpectralWidth_eq {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hpos : 0 < Fintype.card X - 1) : additiveSpectralWidth hP hrev hπ hπ_pos =
      signedEigVal hP hrev hπ hπ_pos ⟨Fintype.card X - 2, by omega⟩ -
        signedEigVal hP hrev hπ hπ_pos ⟨0, hpos⟩ := eigWidth_eq _ hpos
lemma additiveSpectralWidth_nonneg {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    0 ≤ additiveSpectralWidth hP hrev hπ hπ_pos :=
  eigWidth_nonneg (monotone_signedEigVal hP hrev hπ hπ_pos)
lemma additiveSpectralGap_le_additiveSpectralWidth {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) :
    additiveSpectralGap hP hrev hπ hπ_pos k ≤ additiveSpectralWidth hP hrev hπ hπ_pos :=
  eigGap_le_eigWidth (monotone_signedEigVal hP hrev hπ hπ_pos) hk2 hkn

/-- Theorem 3 (`\label{thm:H-sandwich}`, `\label{eq:H-sandwich}`):
$L_H + \frac{g_P}{2} \delta_P(\mathcal O) \le H(\mathcal O) \le
L_H + \frac{W_P}{2} \delta_P(\mathcal O)$. -/
theorem hSandwich {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    additiveMixtureLowerBound hP hrev hπ hπ_pos k +
        additiveSpectralGap hP hrev hπ hπ_pos k / 2 * additiveRoundingErr π u k O ≤
      additiveMixtureObj P π O ∧ additiveMixtureObj P π O ≤
      additiveMixtureLowerBound hP hrev hπ hπ_pos k +
        additiveSpectralWidth hP hrev hπ hπ_pos / 2 * additiveRoundingErr π u k O := by
  have htr := trace_centeredGibbs_mul_sandwich hπ hπ_pos (monotone_signedEigVal hP hrev hπ hπ_pos)
    hu hk2 hkn O hO
  rw [additiveMixtureObj_eq_reduction hP hrev hπ hπ_pos O hO, additiveMixtureLowerBound_def,
    additiveSpectralGap_def, additiveSpectralWidth_def,
    additiveRoundingErr_eq_spectralRoundingErr]
  constructor <;> linarith [htr.1, htr.2]

lemma multiwaySweepSelect_additiveMixtureObj_isMin_trace {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) (s : Fin ℓ) :
    (centeredGibbs π (multiwaySweepSelect cands hℓ (additiveMixtureObj P π)) * P).trace ≤
      (centeredGibbs π (cands s) * P).trace :=
  (additiveMixtureObj_le_iff_trace_le hP hrev hπ hπ_pos
    (multiwaySweepSelect_card cands hℓ hcands _) (hcands s)).mp
    (multiwaySweepSelect_le cands hℓ (additiveMixtureObj P π) s)

lemma multiwaySweepSelect_additiveMixtureObj_isMax_ncut {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) (s : Fin ℓ) :
    ncut π P (cands s) ≤ ncut π P (multiwaySweepSelect cands hℓ (additiveMixtureObj P π)) := by
  have htr := multiwaySweepSelect_additiveMixtureObj_isMin_trace hP hrev hπ hπ_pos hℓ cands hcands s
  have h1 := trace_centeredGibbs_mul_eq_ncut hP hπ hπ_pos
    (multiwaySweepSelect cands hℓ (additiveMixtureObj P π))
  have h2 := trace_centeredGibbs_mul_eq_ncut hP hπ hπ_pos (cands s)
  rw [multiwaySweepSelect_card cands hℓ hcands] at h1; rw [hcands s] at h2; linarith

/-- Corollary 3 (`\label{cor:H-algorithm}`, `\label{eq:H-data-bound}`): data-dependent
suboptimality bound for Algorithm 3 (`\label{alg:additive-mixture-sweep}`). -/
theorem hAlgorithm_data_bound {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u)
    {k ℓ : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) :
    0 ≤ additiveMixtureObj P π (multiwaySweepSelect cands hℓ (additiveMixtureObj P π)) -
        additiveMixtureOpt P π k ∧
      additiveMixtureObj P π (multiwaySweepSelect cands hℓ (additiveMixtureObj P π)) -
          additiveMixtureOpt P π k ≤ (1 / 2 : ℝ) * (additiveSpectralWidth hP hrev hπ hπ_pos *
            minCandidateVal cands hℓ (additiveRoundingErr π u k) -
          additiveSpectralGap hP hrev hπ hπ_pos k *
            optPartitionObj (additiveRoundingErr π u k) k) := by
  have hguar := algorithmic_guarantee_of_sandwich (additiveMixtureObj P π)
    (additiveRoundingErr π u k) (by omega) (by omega) hℓ cands hcands
    (div_nonneg (additiveSpectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn) (by norm_num))
    (hSandwich hP hrev hπ hπ_pos hu hk2 hkn)
  rw [additiveMixtureOpt_def]; exact ⟨hguar.1, by linarith [hguar.2]⟩

/-- Corollary 3 (`\label{eq:H-rho-bound}`): $\rho$-approximation bound for weighted
$k$-means candidates on the $P$-embedding $\Psi$. -/
theorem hAlgorithm_rho_bound {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u)
    {k ℓ : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) {ρ : ℝ}
    (hrho : minCandidateVal cands hℓ (additiveRoundingErr π u k) ≤
      ρ * optPartitionObj (additiveRoundingErr π u k) k) :
    additiveMixtureObj P π (multiwaySweepSelect cands hℓ (additiveMixtureObj P π)) -
        additiveMixtureOpt P π k ≤ (1 / 2 : ℝ) * (ρ * additiveSpectralWidth hP hrev hπ hπ_pos -
          additiveSpectralGap hP hrev hπ hπ_pos k) *
        optPartitionObj (additiveRoundingErr π u k) k := by
  have hbound := rho_bound_of_sandwich (additiveMixtureObj P π) (additiveRoundingErr π u k)
    (by omega) (by omega) hℓ cands hcands
    (div_nonneg (additiveSpectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn) (by norm_num))
    (div_nonneg (additiveSpectralWidth_nonneg hP hrev hπ hπ_pos) (by norm_num))
    (hSandwich hP hrev hπ hπ_pos hu hk2 hkn) hrho
  rw [additiveMixtureOpt_def]; linarith

/-- Exact $\delta_P$-minimizer bound: every exact minimizer $\mathcal O$ of $\delta_P$
satisfies $0 \le H(\mathcal O) - H_k^* \le \frac{1}{2}(W_P - g_P)\delta_{P,k}^*$. -/
theorem hAlgorithm_exact_minimizer_bound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k)
    (hmin : additiveRoundingErr π u k O = optPartitionObj (additiveRoundingErr π u k) k) :
    0 ≤ additiveMixtureObj P π O - additiveMixtureOpt P π k ∧
      additiveMixtureObj P π O - additiveMixtureOpt P π k ≤
        (1 / 2 : ℝ) * (additiveSpectralWidth hP hrev hπ hπ_pos -
            additiveSpectralGap hP hrev hπ hπ_pos k) *
          optPartitionObj (additiveRoundingErr π u k) k := by
  have hbound := exact_minimizer_of_sandwich (additiveMixtureObj P π)
    (additiveRoundingErr π u k) (by omega) (by omega)
    (div_nonneg (additiveSpectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn) (by norm_num))
    (hSandwich hP hrev hπ hπ_pos hu hk2 hkn) O hO hmin
  rw [additiveMixtureOpt_def]; exact ⟨hbound.1, by linarith [hbound.2]⟩

/-- Computable a posteriori certificate:
$H(\widehat{\mathcal O}_H) - H_k^* \le H(\widehat{\mathcal O}_H) - L_H$. -/
theorem hAlgorithm_a_posteriori {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {k ℓ : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X)) :
    additiveMixtureObj P π (multiwaySweepSelect cands hℓ (additiveMixtureObj P π)) -
        additiveMixtureOpt P π k ≤
      additiveMixtureObj P π (multiwaySweepSelect cands hℓ (additiveMixtureObj P π)) -
        additiveMixtureLowerBound hP hrev hπ hπ_pos k := by
  rw [additiveMixtureOpt_def]
  exact a_posteriori_of_sandwich (additiveMixtureObj P π)
    (additiveRoundingErr π (signedEigFun hP hrev hπ hπ_pos) k) (by omega) (by omega) hℓ cands
    (div_nonneg (additiveSpectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn) (by norm_num))
    (fun O _ ↦ additiveRoundingErr_nonneg (fun x ↦ (hπ_pos x).le) _ k O)
    (hSandwich hP hrev hπ hπ_pos (isEigenbasisFor_signedEigFun hP hrev hπ hπ_pos) hk2 hkn)

/-- Exactness when $\delta_{P,k}^* = 0$: the bottom $P$-spectral subspace equals
$\mathcal V_{\mathcal O}$ for some $k$-block partition $\mathcal O$, and both attain $L_H$. -/
theorem hAlgorithm_exact_subspace {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (hzero : optPartitionObj (additiveRoundingErr π u k) k = 0) :
    additiveMixtureOpt P π k = additiveMixtureLowerBound hP hrev hπ hπ_pos k ∧
      ∃ O : Finpartition (Finset.univ : Finset X), O.parts.card = k ∧
        additiveRoundingErr π u k O = 0 ∧
        additiveSubspace π u k = centeredBlockEuclidSubspace π O ∧
        additiveMixtureObj P π O = additiveMixtureLowerBound hP hrev hπ hπ_pos k := by
  have ⟨hopt, O, hO, hO0, hO_obj⟩ := exact_subspace_of_sandwich (additiveMixtureObj P π)
    (additiveRoundingErr π u k) (by omega) (by omega)
    (div_nonneg (additiveSpectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn) (by norm_num))
    (hSandwich hP hrev hπ hπ_pos hu hk2 hkn) hzero
  rw [additiveMixtureOpt_def]
  exact ⟨hopt, O, hO, hO0,
    (additiveRoundingErr_eq_zero_iff_subspace_eq hP hrev hπ hπ_pos hu hk2 hkn O hO).mp hO0,
    hO_obj⟩

end AdditiveAlgorithm

/-! ### 4. Equivalence with $P^2$ Embeddings When $P$ is Positive Semidefinite -/

section PSDEquivalence
variable {X : Type*} [Fintype X] [DecidableEq X]

lemma signedEigVal_nonneg_of_l2Inner_nonneg {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (hpsd : ∀ f, f ∈ centeredSubspace π → 0 ≤ l2Inner π f (P *ᵥ f))
    (j : Fin (Fintype.card X - 1)) : 0 ≤ signedEigVal hP hrev hπ hπ_pos j := by
  have h := hpsd _ (signedEigFun_mem_centeredSubspace hP hrev hπ hπ_pos j)
  rw [mulVec_signedEigFun, l2Inner_comm, l2Inner_smul_left, l2Inner_signedEigFun] at h
  simpa using h

lemma sqSortPerm_eq_refl_of_nonneg {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j) :
    sqSortPerm hP hrev hπ hπ_pos = Equiv.refl _ := by
  rw [sqSortPerm_def, Tuple.sort_eq_refl_iff_monotone]
  exact fun i _ hij ↦ pow_le_pow_left₀ (hpsd i) (monotone_signedEigVal hP hrev hπ hπ_pos hij) 2

/-- PSD eigenvalue correspondence (Section 5.4): when all centered eigenvalues of $P$ are
nonnegative, sorting by $\lambda^2$ preserves order and $\eta_j = \lambda_j^2$ for all $j$. -/
theorem sqEigVal_eq_sq_signedEigVal_of_nonneg {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j)
    (j : Fin (Fintype.card X - 1)) :
    sqEigVal hP hrev hπ hπ_pos j = (signedEigVal hP hrev hπ hπ_pos j) ^ 2 := by
  rw [sqEigVal_def, sqSortPerm_eq_refl_of_nonneg hP hrev hπ hπ_pos hpsd, Equiv.refl_apply]

lemma sqEigValSigned_eq_signedEigVal_of_nonneg {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j)
    (j : Fin (Fintype.card X - 1)) :
    sqEigValSigned hP hrev hπ hπ_pos j = signedEigVal hP hrev hπ hπ_pos j := by
  rw [sqEigValSigned_def, sqSortPerm_eq_refl_of_nonneg hP hrev hπ hπ_pos hpsd, Equiv.refl_apply]

lemma sqEigFun_eq_signedEigFun_of_nonneg {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j)
    (j : Fin (Fintype.card X - 1)) :
    sqEigFun hP hrev hπ hπ_pos j = signedEigFun hP hrev hπ hπ_pos j := by
  rw [sqEigFun_def, sqSortPerm_eq_refl_of_nonneg hP hrev hπ hπ_pos hpsd, Equiv.refl_apply]

lemma isEigenbasisFor_sq_of_nonneg {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u) :
    IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u := by
  have hprop := (isEigenbasisFor_def P π (signedEigVal hP hrev hπ hπ_pos) u).mp hu
  rw [isEigenbasisFor_def]; refine ⟨hprop.1, hprop.2.1, fun j ↦ ?_⟩
  rw [sq, ← Matrix.mulVec_mulVec, hprop.2.2 j, Matrix.mulVec_smul, hprop.2.2 j, smul_smul, ← sq,
    sqEigVal_eq_sq_signedEigVal_of_nonneg hP hrev hπ hπ_pos hpsd j]

omit [DecidableEq X] in
lemma bottomSubspaceOf_eq_of_lt_cutoff {B : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure B π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ)
    {u₁ u₂ : Fin (Fintype.card X - 1) → X → ℝ}
    (hu₁ : IsEigenbasisFor B π μ u₁) (hu₂ : IsEigenbasisFor B π μ u₂)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (hgap : μ ⟨k - 2, by omega⟩ < μ ⟨k - 1, by omega⟩) :
    bottomSubspaceOf π (bottomFrame u₁ (k - 1)) = bottomSubspaceOf π (bottomFrame u₂ (k - 1)) := by
  have hk_le : k - 1 ≤ Fintype.card X - 1 := by omega
  have hprop₁ := (isEigenbasisFor_def B π μ u₁).mp hu₁
  have hprop₂ := (isEigenbasisFor_def B π μ u₂).mp hu₂
  have horth_hi (i : Fin (k - 1)) (j : Fin (Fintype.card X - 1)) (hj : k - 1 ≤ j.1) :
      l2Inner π (u₁ ⟨i.1, by omega⟩) (u₂ j) = 0 := by
    let i' : Fin (Fintype.card X - 1) := ⟨i.1, by omega⟩
    have hne : μ i' ≠ μ j := ne_of_lt <| lt_of_le_of_lt (hmono (Fin.mk_le_mk.mpr (by omega)))
      (lt_of_lt_of_le hgap (hmono (Fin.mk_le_mk.mpr hj)))
    have heq : μ i' * l2Inner π (u₁ i') (u₂ j) = μ j * l2Inner π (u₁ i') (u₂ j) := by
      calc μ i' * l2Inner π (u₁ i') (u₂ j) = l2Inner π (B *ᵥ u₁ i') (u₂ j) := by
              rw [hprop₁.2.2 i', l2Inner_smul_left]
        _ = μ j * l2Inner π (u₁ i') (u₂ j) := by
              rw [l2Inner_mulVec_eq hrev, hprop₂.2.2 j, l2Inner_comm, l2Inner_smul_left,
                l2Inner_comm]
    by_contra hnz; exact hne (mul_right_cancel₀ hnz heq)
  have hle : bottomSubspaceOf π (bottomFrame u₁ (k - 1)) ≤
      bottomSubspaceOf π (bottomFrame u₂ (k - 1)) := by
    rw [bottomSubspaceOf_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩; dsimp only
    rw [bottomFrame_apply u₁ hk_le i]
    have hsplit : u₁ ⟨i.1, by omega⟩ = ∑ j : Fin (k - 1),
        l2Inner π (u₁ ⟨i.1, by omega⟩) (u₂ ⟨j.1, by omega⟩) • u₂ ⟨j.1, by omega⟩ := by
      conv_lhs => rw [centeredSubspace_eq_sum_eigenbasis hπ hπ_pos hu₂ (hprop₁.1 ⟨i.1, by omega⟩)]
      rw [show (∑ j : Fin (Fintype.card X - 1),
            l2Inner π (u₁ ⟨i.1, by omega⟩) (u₂ j) • u₂ j) =
          ∑ j : Fin (Fintype.card X - 1), (if j.1 < k - 1 then
            l2Inner π (u₁ ⟨i.1, by omega⟩) (u₂ j) • u₂ j else 0) from
          sum_congr rfl fun j _ ↦ by
            split_ifs <;> [rfl; rw [horth_hi i j (by omega), zero_smul]], ← sum_filter]
      exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩) fun _ _ ↦ rfl
    have hmul : sqrtMul π (u₁ ⟨i.1, by omega⟩) = ∑ j : Fin (k - 1),
        l2Inner π (u₁ ⟨i.1, by omega⟩) (u₂ ⟨j.1, by omega⟩) •
          sqrtMul π (bottomFrame u₂ (k - 1) j) := by
      conv_lhs => rw [← sqrtMulLin_apply π, hsplit]
      rw [map_sum]
      exact sum_congr rfl fun j _ ↦ by
        rw [map_smul, sqrtMulLin_apply, bottomFrame_apply u₂ hk_le]
    rw [hmul, bottomSubspaceOf_def]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_bottomSubspaceOf (fun x ↦ (hπ_pos x).le) (l2Inner_bottomFrame hu₁ hk_le),
    finrank_bottomSubspaceOf (fun x ↦ (hπ_pos x).le) (l2Inner_bottomFrame hu₂ hk_le)]

/-- For the canonical eigenbases `signedEigFun` and `sqEigFun`, PSD implies identical bottom
subspaces. -/
theorem additiveSubspace_eq_spectralSubspace_of_nonneg {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j) (k : ℕ) :
    additiveSubspace π (signedEigFun hP hrev hπ hπ_pos) k =
      spectralSubspace π (sqEigFun hP hrev hπ hπ_pos) k := by
  rw [additiveSubspace_def, spectralSubspace_def]
  congr 1; ext j x; rw [bottomFrame_def, bottomFrame_def]; dsimp only
  split_ifs with hj
  · exact congrFun (sqEigFun_eq_signedEigFun_of_nonneg hP hrev hπ hπ_pos hpsd _).symm x
  · rfl

theorem additiveRoundingErr_canonical_eq_spectralRoundingErr_of_nonneg {P : Matrix X X ℝ}
    {π : X → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j)
    {k : ℕ} (hkn : k ≤ Fintype.card X - 1) (O : Finpartition (Finset.univ : Finset X)) :
    additiveRoundingErr π (signedEigFun hP hrev hπ hπ_pos) k O =
      spectralRoundingErr π (sqEigFun hP hrev hπ hπ_pos) k O := by
  have hsub : bottomSubspaceOf π (bottomFrame (signedEigFun hP hrev hπ hπ_pos) (k - 1)) =
      bottomSubspaceOf π (bottomFrame (sqEigFun hP hrev hπ hπ_pos) (k - 1)) := by
    simpa only [additiveSubspace_def, spectralSubspace_def] using
      additiveSubspace_eq_spectralSubspace_of_nonneg hP hrev hπ hπ_pos hpsd k
  rw [additiveRoundingErr_def, spectralRoundingErr_def]
  exact roundingErrOf_eq_of_bottomSubspaceOf_eq hπ hπ_pos
    (bottomFrame_mem_centeredSubspace (isEigenbasisFor_signedEigFun hP hrev hπ hπ_pos) (by omega))
    (l2Inner_bottomFrame (isEigenbasisFor_signedEigFun hP hrev hπ hπ_pos) (by omega))
    (bottomFrame_mem_centeredSubspace (isEigenbasisFor_sqEigFun hP hrev hπ hπ_pos) (by omega))
    (l2Inner_bottomFrame (isEigenbasisFor_sqEigFun hP hrev hπ hπ_pos) (by omega)) hsub O

/-- For arbitrary eigenbases `u₁` of $P$ and `u₂` of $P^2$, when $P$ is PSD on $\ell^2_0(\pi)$
and $\lambda_{k-1} < \lambda_k$, the bottom spectral subspaces agree. -/
theorem additiveSubspace_eq_spectralSubspace_of_nonneg_of_lt {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j)
    {u₁ u₂ : Fin (Fintype.card X - 1) → X → ℝ}
    (hu₁ : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u₁)
    (hu₂ : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u₂)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (hgap : signedEigVal hP hrev hπ hπ_pos ⟨k - 2, by omega⟩ <
      signedEigVal hP hrev hπ hπ_pos ⟨k - 1, by omega⟩) :
    additiveSubspace π u₁ k = spectralSubspace π u₂ k := by
  have hsq_gap : sqEigVal hP hrev hπ hπ_pos ⟨k - 2, by omega⟩ <
      sqEigVal hP hrev hπ hπ_pos ⟨k - 1, by omega⟩ := by
    rw [sqEigVal_eq_sq_signedEigVal_of_nonneg hP hrev hπ hπ_pos hpsd,
      sqEigVal_eq_sq_signedEigVal_of_nonneg hP hrev hπ hπ_pos hpsd]
    nlinarith [hpsd ⟨k - 2, by omega⟩, hpsd ⟨k - 1, by omega⟩]
  rw [additiveSubspace_def, spectralSubspace_def]
  exact bottomSubspaceOf_eq_of_lt_cutoff (hrev.pow 2) hπ hπ_pos
    (monotone_sqEigVal hP hrev hπ hπ_pos)
    (isEigenbasisFor_sq_of_nonneg hP hrev hπ hπ_pos hpsd hu₁) hu₂ hk2 hkn hsq_gap

theorem additiveRoundingErr_eq_spectralRoundingErr_of_nonneg {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x)
    (hpsd : ∀ j : Fin (Fintype.card X - 1), 0 ≤ signedEigVal hP hrev hπ hπ_pos j)
    {u₁ u₂ : Fin (Fintype.card X - 1) → X → ℝ}
    (hu₁ : IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos) u₁)
    (hu₂ : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u₂)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (hgap : signedEigVal hP hrev hπ hπ_pos ⟨k - 2, by omega⟩ <
      signedEigVal hP hrev hπ hπ_pos ⟨k - 1, by omega⟩)
    (O : Finpartition (Finset.univ : Finset X)) :
    additiveRoundingErr π u₁ k O = spectralRoundingErr π u₂ k O := by
  have hsub : bottomSubspaceOf π (bottomFrame u₁ (k - 1)) =
      bottomSubspaceOf π (bottomFrame u₂ (k - 1)) := by
    simpa only [additiveSubspace_def, spectralSubspace_def] using
      additiveSubspace_eq_spectralSubspace_of_nonneg_of_lt hP hrev hπ hπ_pos hpsd hu₁ hu₂ hk2 hkn
        hgap
  rw [additiveRoundingErr_def, spectralRoundingErr_def]
  exact roundingErrOf_eq_of_bottomSubspaceOf_eq hπ hπ_pos
    (bottomFrame_mem_centeredSubspace hu₁ (by omega)) (l2Inner_bottomFrame hu₁ (by omega))
    (bottomFrame_mem_centeredSubspace hu₂ (by omega)) (l2Inner_bottomFrame hu₂ (by omega)) hsub O

end PSDEquivalence

end Papers.arxiv_2608_21466
