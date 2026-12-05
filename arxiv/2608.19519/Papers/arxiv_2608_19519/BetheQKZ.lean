module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Beyond
   Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
   Time-Dependent Interaction Strengths", arXiv:2608.19519 (v1),
   https://arxiv.org/abs/2608.19519v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.RationalQKZ
public import Papers.arxiv_2608_19519.BeyondRG
public import Papers.arxiv_2608_19519.ChiralJump
public import Papers.arxiv_2608_19519.ImpuritySMatrix

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# N-Particle Generalized Bethe Ansatz, S-Matrices, and qKZ Consistency

Formalization of the $N$-particle piecewise chiral Bethe ansatz expansion, particle-impurity and
particle-particle $S$-matrices, Yang--Baxter equations, generalized quantum
Knizhnik--Zamolodchikov (qKZ) difference equations, consistency conditions, and end-to-end
compatibility with inverse-linear non-Hermitian integrable couplings from Parameshwar R. Pasnoori,
*Beyond Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
Time-Dependent Interaction Strengths*, `arXiv:2608.19519v1` (`main.tex:172-251`), under standard
Lean axioms.

## Source correspondence

Corresponds to `main.tex:172-251` of
`arXiv:2608.19519v1`.

## Formalization Notes

Deriving the generalized qKZ equation `\label{GqKZ}` (`main.tex:224`) directly from
`\label{pbcnp}`, and `\label{eemateqsn}` yields `kondoLeftTransferOp`
(`S^{jk}(z_j - L, z_k)`), whereas `\label{transfermat}` (`main.tex:229`) prints `kondoTransferOp`
(`S^{jk}(z_j, z_k + L)`), which coincides with `kondoLeftTransferOp` only under the shift relation
$g(r \pm L) = g(r) \pm \kappa$. See `kondoTransferOp_ne_kondoLeftTransferOp_witness`,
`kondoLeftTransferOp_comm_imp_shift_eq`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_19519

open Filter
open scoped Topology

/-! ### Section 1: $N$-Particle Piecewise Bethe Expansion and Single-Crossing Jump -/

section BetheExpansion

/-- Particle ordering region $x_{Q(1)} \le \dots \le x_{Q(N)}$ for `Q : Equiv.Perm (Fin N)`
(`main.tex:174-176`). -/
def orderingRegion {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : Prop :=
  Monotone (x ∘ Q)

/-- Definitional expansion of `orderingRegion`. -/
theorem orderingRegion_def {N : ℕ} (Q : Equiv.Perm (Fin N)) :
    orderingRegion Q = fun x : Fin N → ℝ ↦ Monotone (x ∘ Q) := by rfl

/-- Membership characterization of `orderingRegion`. -/
@[simp]
theorem orderingRegion_iff {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    orderingRegion Q x ↔ Monotone (x ∘ Q) := by rfl

/-- Piecewise chiral $N$-particle Bethe ansatz wavefunction
$F(x, t) = \sum_Q \theta(\{x_{Q(j)}\}) f^Q(x - t\mathbf{1})$
(`main.tex:172-176`). -/
noncomputable def betheAnsatzWave {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    (x : Fin N → ℝ) (t : ℝ) : QuantumInformation.QubitSpace (N + 1) :=
  ∑ Q : Equiv.Perm (Fin N),
    @ite _ (orderingRegion Q x) (Classical.propDecidable _) (f Q (movingCoord x t)) 0

/-- Definitional expansion of `betheAnsatzWave`. -/
theorem betheAnsatzWave_def {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    betheAnsatzWave f = fun x t ↦
      ∑ Q : Equiv.Perm (Fin N),
        @ite _ (orderingRegion Q x) (Classical.propDecidable _) (f Q (movingCoord x t)) 0 := by
  rfl

/-- Pointwise evaluation of `betheAnsatzWave`. -/
@[simp]
theorem betheAnsatzWave_apply {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    (x : Fin N → ℝ) (t : ℝ) :
    betheAnsatzWave f x t =
      ∑ Q : Equiv.Perm (Fin N),
        @ite _ (orderingRegion Q x) (Classical.propDecidable _) (f Q (movingCoord x t)) 0 := by
  rfl

private lemma strictMono_perm_eq_one {N : ℕ} {π : Equiv.Perm (Fin N)} (hπ : StrictMono π) :
    π = 1 := by
  have hsymm : StrictMono π.symm := fun i j hij ↦ by
    rcases lt_trichotomy (π.symm i) (π.symm j) with h | h | h
    · exact h
    · exact absurd (by simpa using congrArg π h) hij.ne
    · exact absurd (by simpa using hπ h) (lt_asymm hij)
  ext1 k
  exact le_antisymm (by simpa using hsymm.id_le (π k)) (hπ.id_le k)

/-- On any strict ordering chamber `StrictMono (x ∘ Q)`, `Q` is the unique permutation whose
ordering region contains `x`. -/
theorem orderingRegion_unique_of_strictMono {N : ℕ} {x : Fin N → ℝ} {Q R : Equiv.Perm (Fin N)}
    (hQ : StrictMono (x ∘ Q)) (hR : orderingRegion R x) : R = Q := by
  have hx_inj : Function.Injective x := fun a b hab ↦ by
    simpa using congrArg Q (hQ.injective (show (x ∘ Q) (Q.symm a) = (x ∘ Q) (Q.symm b) by
      simpa using hab))
  have hR_sm : StrictMono (x ∘ R) := fun i j hij ↦
    lt_of_le_of_ne (hR hij.le) ((hx_inj.comp R.injective).ne hij.ne)
  have hπ_sm : StrictMono (Q⁻¹ * R) := fun i j hij ↦ by
    have hlt : (x ∘ Q) ((Q⁻¹ * R) i) < (x ∘ Q) ((Q⁻¹ * R) j) := by
      simpa [Equiv.Perm.mul_apply] using hR_sm hij
    by_contra hle
    exact absurd hlt (not_lt_of_ge (hQ.monotone (not_lt.mp hle)))
  calc
    R = Q * (Q⁻¹ * R) := (mul_inv_cancel_left Q R).symm
    _ = Q := by rw [strictMono_perm_eq_one hπ_sm, mul_one]

/-- On any strict ordering chamber `StrictMono (x ∘ Q)`, `betheAnsatzWave` collapses to the single
amplitude `f Q (movingCoord x t)`. -/
theorem betheAnsatzWave_eq_of_strictMono {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    {x : Fin N → ℝ} {Q : Equiv.Perm (Fin N)} (hQ : StrictMono (x ∘ Q)) (t : ℝ) :
    betheAnsatzWave f x t = f Q (movingCoord x t) := by
  classical
  rw [betheAnsatzWave_apply, Finset.sum_eq_single Q]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (orderingRegion_iff Q x |>.mpr hQ.monotone) h
  · intro R _ hRQ
    exact ite_eq_right_iff.mpr fun hR ↦ absurd (orderingRegion_unique_of_strictMono hQ hR) hRQ
  · intro hmem; exact absurd (Finset.mem_univ Q) hmem

private lemma eventually_strictMono_of_strictMono {N : ℕ} {x : Fin N → ℝ}
    {Q : Equiv.Perm (Fin N)} (hQ : StrictMono (x ∘ Q)) : ∀ᶠ y in 𝓝 x, StrictMono (y ∘ Q) := by
  have hpair : ∀ p : {p : Fin N × Fin N // p.1 < p.2},
      ∀ᶠ y in 𝓝 x, y (Q p.1.1) < y (Q p.1.2) := by
    rintro ⟨⟨i, j⟩, hij⟩
    have hev := (((continuous_apply (Q j)).sub (continuous_apply (Q i))).continuousAt
      (x := x)).tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr (hQ hij)))
    filter_upwards [hev] with y hy
    exact sub_pos.mp hy
  filter_upwards [Filter.eventually_all.mpr hpair] with y hy i j hij
  exact hy ⟨(i, j), hij⟩

/-- On an open strict ordering chamber `StrictMono (x ∘ Q)`, if `f Q` is differentiable at
`movingCoord x t`, then `betheAnsatzWave f` solves the chiral transport PDE
$(\partial_t + \sum_{j=1}^N \partial_{x_j}) F(x, t) = 0$. -/
theorem chiralTransportPDE_betheAnsatzWave {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    {x : Fin N → ℝ} {Q : Equiv.Perm (Fin N)} (hQ : StrictMono (x ∘ Q)) {t : ℝ}
    (hf : DifferentiableAt ℝ (f Q) (movingCoord x t)) :
    deriv (fun s ↦ betheAnsatzWave f x s) t +
      ∑ j : Fin N, deriv (fun r ↦ betheAnsatzWave f (Function.update x j r) t) (x j) = 0 := by
  have heq_t : (fun s ↦ betheAnsatzWave f x s) = fun s ↦ f Q (movingCoord x s) :=
    funext fun s ↦ betheAnsatzWave_eq_of_strictMono f hQ s
  have hderiv_x : ∀ j : Fin N,
      deriv (fun r ↦ betheAnsatzWave f (Function.update x j r) t) (x j) =
        deriv (fun r ↦ f Q (movingCoord (Function.update x j r) t)) (x j) := fun j ↦ by
    have htend : Tendsto (fun r : ℝ ↦ Function.update x j r) (𝓝 (x j)) (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [show (fun r : ℝ ↦ Function.update x k r k) = id from
          funext fun r ↦ Function.update_self k r x]
        exact tendsto_id
      · simp only [Function.update_of_ne hkj]
        exact tendsto_const_nhds
    have hev : (fun r ↦ betheAnsatzWave f (Function.update x j r) t) =ᶠ[𝓝 (x j)]
        fun r ↦ f Q (movingCoord (Function.update x j r) t) := by
      filter_upwards [htend.eventually (eventually_strictMono_of_strictMono hQ)] with r hr
      exact betheAnsatzWave_eq_of_strictMono f hr t
    exact hev.deriv_eq
  rw [heq_t]; simp_rw [hderiv_x]
  exact chiralTransportPDE_of_differentiableAt hf

/-- Left limit at $x = 0^-$ of the one-particle piecewise chiral wavefunction. -/
theorem piecewiseChiralWave_tendsto_left
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : Continuous fL) (t : ℝ) :
    Tendsto (fun x ↦ piecewiseChiralWave fL fR x t) (𝓝[<] 0) (𝓝 (fL (-t))) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ fL (x - t)) 0 :=
    (hfL.comp (continuous_id.sub continuous_const)).continuousAt
  have hlim : Tendsto (fun x : ℝ ↦ fL (x - t)) (𝓝[<] 0) (𝓝 (fL (-t))) := by
    simpa only [zero_sub] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (piecewiseChiralWave_of_neg fL fR hx t).symm

/-- Right limit at $x = 0^+$ of the one-particle piecewise chiral wavefunction. -/
theorem piecewiseChiralWave_tendsto_right
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfR : Continuous fR) (t : ℝ) :
    Tendsto (fun x ↦ piecewiseChiralWave fL fR x t) (𝓝[>] 0) (𝓝 (fR (-t))) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ fR (x - t)) 0 :=
    (hfR.comp (continuous_id.sub continuous_const)).continuousAt
  have hlim : Tendsto (fun x : ℝ ↦ fR (x - t)) (𝓝[>] 0) (𝓝 (fR (-t))) := by
    simpa only [zero_sub] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (piecewiseChiralWave_of_nonneg fL fR hx.le t).symm

/-- **Single-particle crossing jump equivalence** (`main.tex:179-187`): vanishing of the weak
Schrödinger residual for all $C^1$ compactly supported
test functions holds iff $f_R(-t)$ and $f_L(-t)$ are related by `impuritySMatrix 1 0`. -/
theorem single_particle_crossing_jump
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : ContDiff ℝ 1 fL)
    (hfR : ContDiff ℝ 1 fR) {lam : ℝ → ℂ} (hlam : Continuous lam)
    (hlam0 : ∀ t : ℝ, lam t ≠ 0) (h1 : ∀ t : ℝ, 1 + Complex.I * lam t / 2 ≠ 0)
    (hm : ∀ t : ℝ, 1 - Complex.I * lam t / 2 ≠ 0)
    (h3 : ∀ t : ℝ, 1 - 3 * Complex.I * lam t / 2 ≠ 0) :
    (∀ M T : ℝ, 0 < M → 0 < T → ∀ φ : ℝ → ℝ → ℂ,
      ContDiff ℝ 1 (Function.uncurry φ) → (∀ t, φ (-M) t = 0 ∧ φ M t = 0) →
      (∀ x, φ x (-T) = 0 ∧ φ x T = 0) → weakSchrodingerResidual fL fR lam M T φ = 0) ↔
      (∀ t : ℝ, fR (-t) = ((1 - Complex.I * lam t / 2) / (1 + Complex.I * lam t / 2)) •
        impuritySMatrix (1 : Fin 2) 0 (bareCouplingSParam (lam t)) (fL (-t))) := by
  rw [weak_schrodinger_eq_iff_jump hfL hfR hlam]
  exact forall_congr' fun t ↦ kondo_jump_iff_impuritySMatrix (by decide : (1 : Fin 2) ≠ 0)
    (hlam0 t) (h1 t) (hm t) (h3 t) (fR (-t)) (fL (-t))

end BetheExpansion

/-! ### Section 2: Particle-Impurity and Particle-Particle S-Matrices and YBEs -/

section SMatricesAndYBE

private lemma rMatrixParam_neg_I_eq {N : ℕ} (a b : Fin (N + 1)) (u : ℂ) :
    YangRMatrix.rMatrixParam (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) a b u =
      (Complex.I * u + 1)⁻¹ •
        ((Complex.I * u) • LinearMap.id + QuantumInformation.siteSwapOp a b) := by
  rw [YangRMatrix.rMatrixParam_def, RationalQKZ.swapElem_sitePermHom_eq_siteSwapOp]
  have hden : Complex.I * u + 1 = Complex.I * (u + (-Complex.I)) := by
    rw [mul_add, mul_neg, Complex.I_mul_I, neg_neg]
  have hinv : (u + (-Complex.I))⁻¹ = (Complex.I * u + 1)⁻¹ * Complex.I := by
    rw [hden, mul_inv_rev, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
  change (u + (-Complex.I))⁻¹ •
      (u • (LinearMap.id : QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ] _) +
        (-Complex.I) • QuantumInformation.siteSwapOp a b) =
    (Complex.I * u + 1)⁻¹ •
      ((Complex.I * u) • LinearMap.id + QuantumInformation.siteSwapOp a b)
  rw [hinv, mul_smul, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private lemma I_mul_add_one_ne_zero_iff (u : ℂ) :
    Complex.I * u + 1 ≠ 0 ↔ u + (-Complex.I) ≠ 0 := by
  rw [show Complex.I * u + 1 = Complex.I * (u + (-Complex.I)) by
    rw [mul_add, mul_neg, Complex.I_mul_I, neg_neg], mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Complex.I_ne_zero, h⟩⟩

/-- Particle-impurity $S$-matrix $S^{j0}(z_j) = R_{j+1, 0}(g(z_j); -i)$ (`main.tex:186`). -/
noncomputable def particleImpuritySMatrix {N : ℕ} (j : Fin N) (g : ℝ → ℂ) (zj : ℝ) :
    QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (N + 1) :=
  YangRMatrix.rMatrixParam (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ 0 (g zj)

/-- Definitional expansion of `particleImpuritySMatrix`. -/
theorem particleImpuritySMatrix_def {N : ℕ} (j : Fin N) (g : ℝ → ℂ) (zj : ℝ) :
    particleImpuritySMatrix j g zj =
      YangRMatrix.rMatrixParam
        (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ 0 (g zj) := by rfl

/-- Pointwise action of `particleImpuritySMatrix`. -/
@[simp]
theorem particleImpuritySMatrix_apply {N : ℕ} (j : Fin N) (g : ℝ → ℂ) (zj : ℝ)
    (ψ : QuantumInformation.QubitSpace (N + 1)) :
    particleImpuritySMatrix j g zj ψ =
      YangRMatrix.rMatrixParam
        (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ 0 (g zj) ψ := by rfl

/-- Explicit rational formula $(i g(z_j) + 1)^{-1}(i g(z_j) I + P_{j+1, 0})$. -/
theorem particleImpuritySMatrix_eq {N : ℕ} (j : Fin N) (g : ℝ → ℂ) (zj : ℝ) :
    particleImpuritySMatrix j g zj =
      (Complex.I * g zj + 1)⁻¹ •
        ((Complex.I * g zj) • LinearMap.id + QuantumInformation.siteSwapOp j.succ 0) :=
  rMatrixParam_neg_I_eq j.succ 0 (g zj)

/-- Identification of `particleImpuritySMatrix j g zj` with `impuritySMatrix j.succ 0 (g zj)`. -/
theorem particleImpuritySMatrix_eq_impuritySMatrix {N : ℕ} (j : Fin N) (g : ℝ → ℂ) (zj : ℝ) :
    particleImpuritySMatrix j g zj = impuritySMatrix j.succ 0 (g zj) := by
  rw [particleImpuritySMatrix_eq, impuritySMatrix_def]

/-- Single-particle crossing jump in `particleImpuritySMatrix` notation at $N = 1$. -/
theorem single_particle_crossing_jump_particleImpuritySMatrix
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : ContDiff ℝ 1 fL)
    (hfR : ContDiff ℝ 1 fR) {lam : ℝ → ℂ} (hlam : Continuous lam)
    (hlam0 : ∀ t : ℝ, lam t ≠ 0) (h1 : ∀ t : ℝ, 1 + Complex.I * lam t / 2 ≠ 0)
    (hm : ∀ t : ℝ, 1 - Complex.I * lam t / 2 ≠ 0)
    (h3 : ∀ t : ℝ, 1 - 3 * Complex.I * lam t / 2 ≠ 0) :
    (∀ M T : ℝ, 0 < M → 0 < T → ∀ φ : ℝ → ℝ → ℂ,
      ContDiff ℝ 1 (Function.uncurry φ) → (∀ t, φ (-M) t = 0 ∧ φ M t = 0) →
      (∀ x, φ x (-T) = 0 ∧ φ x T = 0) → weakSchrodingerResidual fL fR lam M T φ = 0) ↔
      (∀ z : ℝ, fR z = ((1 - Complex.I * lam (-z) / 2) / (1 + Complex.I * lam (-z) / 2)) •
        particleImpuritySMatrix (N := 1) 0 (fun r ↦ bareCouplingSParam (lam (-r))) z
          (fL z)) := by
  rw [single_particle_crossing_jump hfL hfR hlam hlam0 h1 hm h3]
  have hs0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  constructor
  · intro h z
    rw [particleImpuritySMatrix_eq_impuritySMatrix, hs0]
    simpa only [neg_neg] using h (-z)
  · intro h t
    have ht := h (-t)
    rw [particleImpuritySMatrix_eq_impuritySMatrix, hs0, neg_neg] at ht
    exact ht

/-- Particle-particle $S$-matrix $S^{ij}(z_i, z_j) = R_{i+1, j+1}(g(z_i) - g(z_j); -i)$
(`main.tex:212`). -/
noncomputable def particleParticleSMatrix {N : ℕ} (i j : Fin N) (g : ℝ → ℂ) (zi zj : ℝ) :
    QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (N + 1) :=
  YangRMatrix.rMatrixParam
    (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) i.succ j.succ (g zi - g zj)

/-- Definitional expansion of `particleParticleSMatrix`. -/
theorem particleParticleSMatrix_def {N : ℕ} (i j : Fin N) (g : ℝ → ℂ) (zi zj : ℝ) :
    particleParticleSMatrix i j g zi zj =
      YangRMatrix.rMatrixParam (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) i.succ j.succ
        (g zi - g zj) := by rfl

/-- Pointwise action of `particleParticleSMatrix`. -/
@[simp]
theorem particleParticleSMatrix_apply {N : ℕ} (i j : Fin N) (g : ℝ → ℂ) (zi zj : ℝ)
    (ψ : QuantumInformation.QubitSpace (N + 1)) :
    particleParticleSMatrix i j g zi zj ψ = YangRMatrix.rMatrixParam
      (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) i.succ j.succ (g zi - g zj) ψ := by
  rfl

/-- Explicit rational formula
$(i(g(z_i) - g(z_j)) + 1)^{-1}(i(g(z_i) - g(z_j)) I + P_{i+1, j+1})$. -/
theorem particleParticleSMatrix_eq {N : ℕ} (i j : Fin N) (g : ℝ → ℂ) (zi zj : ℝ) :
    particleParticleSMatrix i j g zi zj =
      (Complex.I * (g zi - g zj) + 1)⁻¹ •
        ((Complex.I * (g zi - g zj)) • LinearMap.id +
          QuantumInformation.siteSwapOp i.succ j.succ) :=
  rMatrixParam_neg_I_eq i.succ j.succ (g zi - g zj)

/-- Unitarity of the particle-particle $S$-matrix away from the poles. -/
theorem particleParticleSMatrix_mul_symm {N : ℕ} (i j : Fin N) (g : ℝ → ℂ) (zi zj : ℝ)
    (hij : Complex.I * (g zi - g zj) + 1 ≠ 0)
    (hji : Complex.I * (g zj - g zi) + 1 ≠ 0) :
    particleParticleSMatrix i j g zi zj * particleParticleSMatrix j i g zj zi = 1 := by
  rw [particleParticleSMatrix_def, particleParticleSMatrix_def,
    YangRMatrix.rMatrixParam_symm _ _ j.succ i.succ, show g zj - g zi = -(g zi - g zj) by ring]
  exact YangRMatrix.rMatrixParam_unitarity (QuantumInformation.sitePermHom (N + 1)) i.succ j.succ
    ((I_mul_add_one_ne_zero_iff (g zi - g zj)).mp hij)
    (by
      rw [show -(g zi - g zj) + (-Complex.I) = (g zj - g zi) + (-Complex.I) by ring]
      exact (I_mul_add_one_ne_zero_iff (g zj - g zi)).mp hji)

/-- **Particle-impurity Yang--Baxter equation** (`main.tex:216`). -/
theorem particleImpurity_ybe {N : ℕ} {i j : Fin N} (hij : i ≠ j) (g : ℝ → ℂ) (z : Fin N → ℝ)
    (hi : Complex.I * g (z i) + 1 ≠ 0) (hj : Complex.I * g (z j) + 1 ≠ 0)
    (hij_s : Complex.I * (g (z i) - g (z j)) + 1 ≠ 0) :
    particleImpuritySMatrix j g (z j) * particleImpuritySMatrix i g (z i) *
        particleParticleSMatrix i j g (z i) (z j) =
      particleParticleSMatrix i j g (z i) (z j) * particleImpuritySMatrix i g (z i) *
        particleImpuritySMatrix j g (z j) := by
  simp only [particleImpuritySMatrix_def, particleParticleSMatrix_def]
  exact YangRMatrix.rMatrixParam_ybe_impurity (QuantumInformation.sitePermHom (N + 1))
    (Fin.succ_inj.ne.mpr hij) (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
    ((I_mul_add_one_ne_zero_iff (g (z i))).mp hi) ((I_mul_add_one_ne_zero_iff (g (z j))).mp hj)
    ((I_mul_add_one_ne_zero_iff (g (z i) - g (z j))).mp hij_s)

/-- **Particle-particle Yang--Baxter equation** (`main.tex:220-222`). -/
theorem particleParticle_ybe {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (g : ℝ → ℂ) (z : Fin N → ℝ)
    (hij_s : Complex.I * (g (z i) - g (z j)) + 1 ≠ 0)
    (hik_s : Complex.I * (g (z i) - g (z k)) + 1 ≠ 0)
    (hjk_s : Complex.I * (g (z j) - g (z k)) + 1 ≠ 0) :
    particleParticleSMatrix i j g (z i) (z j) * particleParticleSMatrix i k g (z i) (z k) *
        particleParticleSMatrix j k g (z j) (z k) =
      particleParticleSMatrix j k g (z j) (z k) * particleParticleSMatrix i k g (z i) (z k) *
        particleParticleSMatrix i j g (z i) (z j) := by
  simp only [particleParticleSMatrix_def]
  exact YangRMatrix.rMatrixParam_ybe_diff (QuantumInformation.sitePermHom (N + 1))
    (Fin.succ_inj.ne.mpr hij) (Fin.succ_inj.ne.mpr hik) (Fin.succ_inj.ne.mpr hjk)
    ((I_mul_add_one_ne_zero_iff (g (z i) - g (z j))).mp hij_s)
    ((I_mul_add_one_ne_zero_iff (g (z i) - g (z k))).mp hik_s)
    ((I_mul_add_one_ne_zero_iff (g (z j) - g (z k))).mp hjk_s)

end SMatricesAndYBE

/-! ### Section 3: Generalized qKZ Equations from Periodic Boundary Conditions -/

section GeneralizedQKZ

/-- Reference amplitude ordering `[N, ..., 1, 0]` ($f^{N \dots 1 0}$ in `main.tex:223-224`). -/
def refOrdering (N : ℕ) : List (Fin (N + 1)) :=
  (List.finRange N).reverse.map Fin.succ ++ [0]

/-- Definitional expansion of `refOrdering`. -/
theorem refOrdering_def (N : ℕ) :
    refOrdering N = (List.finRange N).reverse.map Fin.succ ++ [0] := by rfl

private lemma pairwise_split_eq {α : Type*} [LinearOrder α] {L : List α}
    (hL : L.Pairwise (· < ·)) {j : α} (hj : j ∈ L) :
    L = L.filter (fun k ↦ decide (k < j)) ++ [j] ++ L.filter (fun k ↦ decide (j < k)) := by
  induction L with
  | nil => cases hj
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hL with ⟨hx, hxs⟩
    rcases lt_trichotomy x j with hxj | rfl | hjx
    · have hj_xs : j ∈ xs := (List.mem_cons.mp hj).resolve_left hxj.ne'
      simp only [List.filter_cons, decide_eq_true hxj, decide_eq_false (not_lt.mpr hxj.le),
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (x :: ·) (ih hxs hj_xs)
    · have h1 : xs.filter (fun k ↦ decide (k < x)) = [] :=
        List.filter_eq_nil_iff.mpr fun k hk ↦ by simp [not_lt.mpr (le_of_lt (hx k hk))]
      have h2 : xs.filter (fun k ↦ decide (x < k)) = xs :=
        List.filter_eq_self.mpr fun k hk ↦ decide_eq_true (hx k hk)
      simp [h1, h2]
    · rcases List.mem_cons.mp hj with rfl | hmem
      · exact absurd hjx (lt_irrefl _)
      · exact absurd (hx j hmem) (lt_asymm hjx)

/-- Splitting `List.finRange N` into `loList N j ++ [j] ++ hiList N j`. -/
theorem finRange_eq_loList_append_hiList {N : ℕ} (j : Fin N) :
    List.finRange N = RationalQKZ.loList N j ++ [j] ++ RationalQKZ.hiList N j := by
  have hpair : (List.finRange N).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa using hab
  rw [RationalQKZ.loList_def, RationalQKZ.hiList_def]
  exact pairwise_split_eq hpair (List.mem_finRange j)

/-- Splitting the reference ordering `[N, ..., 1, 0]` around particle `j.succ`. -/
theorem refOrdering_eq_split {N : ℕ} (j : Fin N) :
    refOrdering N =
      (RationalQKZ.hiList N j).reverse.map Fin.succ ++ [j.succ] ++
        (RationalQKZ.loList N j).reverse.map Fin.succ ++ [0] := by
  rw [refOrdering_def, finRange_eq_loList_append_hiList j]
  simp only [List.reverse_append, List.reverse_singleton, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc]

/-- Left-shifted Kondo qKZ transfer operator on `QubitSpace (N + 1)`. -/
noncomputable def kondoLeftTransferOp {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (z : Fin N → ℝ) (j : Fin N) :
    QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (N + 1) :=
  RationalQKZ.leftShiftedMonodromyOp
    (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) g (· - L) z 0 j

/-- Definitional formula for `kondoLeftTransferOp`. -/
theorem kondoLeftTransferOp_def {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (z : Fin N → ℝ) (j : Fin N) :
    kondoLeftTransferOp g L z j =
      RationalQKZ.leftShiftedMonodromyOp
        (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) g (· - L) z 0 j := by rfl

/-- Expanded product formula for `kondoLeftTransferOp`. -/
theorem kondoLeftTransferOp_eq {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (z : Fin N → ℝ) (j : Fin N) :
    kondoLeftTransferOp g L z j =
      RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
          (fun k ↦ g (z j - L) - g (z k)) (RationalQKZ.hiList N j) *
        particleImpuritySMatrix j g (z j) *
        RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
          (fun k ↦ g (z j) - g (z k)) (RationalQKZ.loList N j) := by
  rw [kondoLeftTransferOp_def, RationalQKZ.leftShiftedMonodromyOp_def, sub_zero,
    particleImpuritySMatrix_def]

/-- Kondo qKZ transfer operator $Z_j(z_1, \dots, z_N)$ (`main.tex:229`). -/
noncomputable def kondoTransferOp {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (z : Fin N → ℝ) (j : Fin N) :
    QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (N + 1) :=
  RationalQKZ.shiftedMonodromyOp
    (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) g (· + L) z 0 j

/-- Definitional formula for `kondoTransferOp`. -/
theorem kondoTransferOp_def {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (z : Fin N → ℝ) (j : Fin N) :
    kondoTransferOp g L z j =
      RationalQKZ.shiftedMonodromyOp
        (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) g (· + L) z 0 j := by rfl

/-- Expanded product formula for `kondoTransferOp`. -/
theorem kondoTransferOp_eq {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (z : Fin N → ℝ) (j : Fin N) :
    kondoTransferOp g L z j =
      RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
          (fun k ↦ g (z j) - g (z k + L)) (RationalQKZ.hiList N j) *
        particleImpuritySMatrix j g (z j) *
        RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
          (fun k ↦ g (z j) - g (z k)) (RationalQKZ.loList N j) := by
  rw [kondoTransferOp_def, RationalQKZ.shiftedMonodromyOp_def, sub_zero,
    particleImpuritySMatrix_def]

/-- Equality of `kondoTransferOp` and `kondoLeftTransferOp` under
$g(r \pm L) = g(r) \pm \kappa$. -/
theorem kondoTransferOp_eq_kondoLeftTransferOp {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (κ : ℂ)
    (hshift : ∀ r : ℝ, g (r + L) = g r + κ) (hshift_inv : ∀ r : ℝ, g (r - L) = g r - κ)
    (z : Fin N → ℝ) (j : Fin N) :
    kondoTransferOp g L z j = kondoLeftTransferOp g L z j :=
  RationalQKZ.shiftedMonodromyOp_eq_leftShiftedMonodromyOp
    (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) g (· + L) (· - L) z 0 κ j
    hshift hshift_inv

/-- Explicit counterexample showing that the right-shifted transfer operator `kondoTransferOp`
and the unconditionally derived left-shifted operator `kondoLeftTransferOp`
(`qkz_of_amplitude_relations`) disagree without the shift law $g(r \pm L) = g(r) \pm \kappa$:
at $N = 2$, $g(r) = r^2$, $L = 1$, $z = (0, 0)$, $j = 0$, they already differ on the basis vector
`|100⟩` (and hence as operators on `QubitSpace 3`). -/
theorem kondoTransferOp_ne_kondoLeftTransferOp_witness :
    let g : ℝ → ℂ := fun r ↦ (r ^ 2 : ℂ)
    let z : Fin 2 → ℝ := ![0, 0]
    let ψ : QuantumInformation.QubitSpace 3 := QuantumInformation.ket ![true, false, false]
    kondoTransferOp g 1 z 0 ψ ≠ kondoLeftTransferOp g 1 z 0 ψ ∧
      kondoTransferOp g 1 z 0 ≠ kondoLeftTransferOp g 1 z 0 := by
  intro g z ψ
  have hhi : RationalQKZ.hiList 2 0 = [1] := by rw [RationalQKZ.hiList_def]; decide
  have hlo : RationalQKZ.loList 2 0 = [] := by rw [RationalQKZ.loList_def]; decide
  have hs0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hs1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  have hs10 : (fun k : Fin 3 ↦ ![true, false, false] (Equiv.swap 1 0 k)) =
      ![false, true, false] := by funext k; fin_cases k <;> rfl
  have hs12_b : (fun k : Fin 3 ↦ ![false, true, false] (Equiv.swap 1 2 k)) =
      ![false, false, true] := by funext k; fin_cases k <;> rfl
  have hd2 : (![false, false, true] = ![false, true, false]) = False := by decide
  have hR_eval : ∀ u : ℂ,
      ((YangRMatrix.rMatrixParam (QuantumInformation.sitePermHom 3) (-Complex.I) 1 2 u *
          YangRMatrix.rMatrixParam (QuantumInformation.sitePermHom 3) (-Complex.I) 1 0 0)
        ψ).ofLp ![false, false, true] = (u - Complex.I)⁻¹ * (-Complex.I) := by
    intro u
    simp only [ψ, YangRMatrix.rMatrixParam_def, RationalQKZ.swapElem_sitePermHom_eq_siteSwapOp,
      mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
      QuantumInformation.siteSwapOp_ket, zero_add, zero_smul, hs10, map_smul, hs12_b,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, QuantumInformation.ket_apply,
      hd2, ↓reduceIte, mul_zero, mul_one, zero_add]
    rw [sub_eq_add_neg, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero),
      one_mul]
  have hT : (kondoTransferOp g 1 z 0 ψ).ofLp ![false, false, true] =
      ((-1 : ℂ) - Complex.I)⁻¹ * (-Complex.I) := by
    rw [kondoTransferOp_def, RationalQKZ.shiftedMonodromyOp_def, hhi, hlo,
      RationalQKZ.particleProd_cons, RationalQKZ.particleProd_nil, RationalQKZ.particleProd_nil,
      mul_one, mul_one, hs0, hs1, sub_zero]
    have hg0 : g (z 0) = 0 := by simp [g, z]
    have hg1 : g (z 0) - g (z 1 + 1) = -1 := by simp [g, z]
    rw [hg1, hg0]
    exact hR_eval (-1)
  have hL : (kondoLeftTransferOp g 1 z 0 ψ).ofLp ![false, false, true] =
      ((1 : ℂ) - Complex.I)⁻¹ * (-Complex.I) := by
    rw [kondoLeftTransferOp_def, RationalQKZ.leftShiftedMonodromyOp_def, hhi, hlo,
      RationalQKZ.particleProd_cons, RationalQKZ.particleProd_nil, RationalQKZ.particleProd_nil,
      mul_one, mul_one, hs0, hs1, sub_zero]
    have hg0 : g (z 0) = 0 := by simp [g, z]
    have hg1 : g (z 0 - 1) - g (z 1) = 1 := by simp [g, z]
    rw [hg1, hg0]
    exact hR_eval 1
  have hvec : kondoTransferOp g 1 z 0 ψ ≠ kondoLeftTransferOp g 1 z 0 ψ := by
    intro heq
    have hcoord := congrArg (fun φ : QuantumInformation.QubitSpace 3 ↦ φ.ofLp ![false, false, true])
      heq
    rw [hT, hL] at hcoord
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have hinv : ((-1 : ℂ) - Complex.I)⁻¹ = ((1 : ℂ) - Complex.I)⁻¹ :=
      mul_right_cancel₀ hI hcoord
    have hden : (-1 : ℂ) - Complex.I = 1 - Complex.I := inv_injective hinv
    have hre := congrArg Complex.re hden
    norm_num at hre
  exact ⟨hvec, fun hop ↦ hvec (congrArg (fun T ↦ T ψ) hop)⟩

/-- Inductive transport of particle `j` across a list `L` of distinct particles via the
particle-particle exchange relation `\label{eemateqsn}`. -/
theorem particleProd_apply_amplitude {N : ℕ}
    (amp : List (Fin (N + 1)) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    (g : ℝ → ℂ)
    (hee : ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ (P Q : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp (P ++ [j.succ, i.succ] ++ Q) z =
        particleParticleSMatrix i j g (z i) (z j) (amp (P ++ [i.succ, j.succ] ++ Q) z))
    {j : Fin N} {L : List (Fin N)} (hjL : j ∉ L) (P Q : List (Fin (N + 1))) (z : Fin N → ℝ) :
    RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
        (fun k ↦ g (z j) - g (z k)) L
        (amp (P ++ [j.succ] ++ L.reverse.map Fin.succ ++ Q) z) =
      amp (P ++ L.reverse.map Fin.succ ++ [j.succ] ++ Q) z := by
  induction L generalizing Q with
  | nil => simp [RationalQKZ.particleProd_nil]
  | cons k L ih =>
    have hjk : j ≠ k := fun h ↦ hjL (h ▸ List.mem_cons_self)
    have hjL' : j ∉ L := fun h ↦ hjL (List.mem_cons_of_mem k h)
    rw [RationalQKZ.particleProd_cons, Module.End.mul_eq_comp, LinearMap.comp_apply]
    have harg : P ++ [j.succ] ++ (k :: L).reverse.map Fin.succ ++ Q =
        P ++ [j.succ] ++ L.reverse.map Fin.succ ++ (k.succ :: Q) := by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [harg, ih hjL' (k.succ :: Q)]
    have hswap : P ++ L.reverse.map Fin.succ ++ [j.succ] ++ (k.succ :: Q) =
        (P ++ L.reverse.map Fin.succ) ++ [j.succ, k.succ] ++ Q := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hswap, ← particleParticleSMatrix_def j k g (z j) (z k), ← hee hjk]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]

/-- **Generalized qKZ equation** (`main.tex:223-224`) in left-shifted form from
`\label{pbcnp}`, and `\label{eemateqsn}`. -/
theorem qkz_of_amplitude_relations {N : ℕ}
    (amp : List (Fin (N + 1)) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    (g : ℝ → ℂ) (L : ℝ)
    (hpbc : ∀ (j : Fin N) (mid : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp ([j.succ] ++ mid ++ [0]) z =
        amp (mid ++ [0, j.succ]) (Function.update z j (z j + L)))
    (himp : ∀ (j : Fin N) (P Q : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp (P ++ [0, j.succ] ++ Q) z =
        particleImpuritySMatrix j g (z j) (amp (P ++ [j.succ, 0] ++ Q) z))
    (hee : ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ (P Q : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp (P ++ [j.succ, i.succ] ++ Q) z =
        particleParticleSMatrix i j g (z i) (z j) (amp (P ++ [i.succ, j.succ] ++ Q) z))
    (z : Fin N → ℝ) (j : Fin N) :
    amp (refOrdering N) (Function.update z j (z j - L)) =
      kondoLeftTransferOp g L z j (amp (refOrdering N) z) := by
  let z' : Fin N → ℝ := Function.update z j (z j - L)
  let P : List (Fin (N + 1)) := (RationalQKZ.hiList N j).reverse.map Fin.succ
  let Q : List (Fin (N + 1)) := (RationalQKZ.loList N j).reverse.map Fin.succ
  have hj_lo : j ∉ RationalQKZ.loList N j := by rw [RationalQKZ.mem_loList]; exact lt_irrefl j
  have hj_hi : j ∉ RationalQKZ.hiList N j := by rw [RationalQKZ.mem_hiList]; exact lt_irrefl j
  have hlo : RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
      (fun k ↦ g (z j) - g (z k)) (RationalQKZ.loList N j) (amp (refOrdering N) z) =
      amp (P ++ Q ++ [j.succ, 0]) z := by
    rw [refOrdering_eq_split j]
    simpa only [P, Q, List.append_assoc, List.singleton_append] using
      particleProd_apply_amplitude amp g hee hj_lo P [0] z
  have himp_step : particleImpuritySMatrix j g (z j) (amp (P ++ Q ++ [j.succ, 0]) z) =
      amp (P ++ Q ++ [0, j.succ]) z := by
    simpa only [List.append_assoc, List.append_nil] using (himp j (P ++ Q) [] z).symm
  have hpbc_step : amp (P ++ Q ++ [0, j.succ]) z = amp ([j.succ] ++ (P ++ Q) ++ [0]) z' := by
    have hz' : Function.update z' j (z' j + L) = z := by
      simp only [z', Function.update_self, sub_add_cancel, Function.update_idem,
        Function.update_eq_self]
    have h := (hpbc j (P ++ Q) z').symm
    rwa [hz'] at h
  have hhi_congr :
      RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
          (fun k ↦ g (z j - L) - g (z k)) (RationalQKZ.hiList N j) =
        RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
          (fun k ↦ g (z' j) - g (z' k)) (RationalQKZ.hiList N j) :=
    RationalQKZ.particleProd_congr _ _ _ fun k hk ↦ by
      simp only [z', Function.update_self,
        Function.update_of_ne (ne_of_gt (RationalQKZ.mem_hiList.mp hk))]
  have hhi_step :
      RationalQKZ.particleProd (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) j.succ
          (fun k ↦ g (z' j) - g (z' k)) (RationalQKZ.hiList N j)
          (amp ([j.succ] ++ (P ++ Q) ++ [0]) z') = amp (refOrdering N) z' := by
    have harg : [j.succ] ++ (P ++ Q) ++ [0] = [] ++ [j.succ] ++ P ++ (Q ++ [0]) := by
      simp only [List.nil_append, List.append_assoc]
    rw [harg, particleProd_apply_amplitude amp g hee hj_hi [] (Q ++ [0]) z',
      refOrdering_eq_split j]
    simp only [Q, List.nil_append, List.append_assoc]
  rw [kondoLeftTransferOp_eq, Module.End.mul_eq_comp, LinearMap.comp_apply,
    Module.End.mul_eq_comp, LinearMap.comp_apply, hlo, himp_step, hpbc_step, hhi_congr, hhi_step]

/-- Unconditional commutation of `kondoLeftTransferOp` on the reference Bethe amplitude
`amp (refOrdering N) z` derived directly from `\label{pbcnp}`, and
`\label{eemateqsn}` without any shift assumption on `g`. -/
theorem qkz_leftTransferOp_comm_apply_of_amplitude_relations {N : ℕ}
    (amp : List (Fin (N + 1)) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    (g : ℝ → ℂ) (L : ℝ)
    (hpbc : ∀ (j : Fin N) (mid : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp ([j.succ] ++ mid ++ [0]) z =
        amp (mid ++ [0, j.succ]) (Function.update z j (z j + L)))
    (himp : ∀ (j : Fin N) (P Q : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp (P ++ [0, j.succ] ++ Q) z =
        particleImpuritySMatrix j g (z j) (amp (P ++ [j.succ, 0] ++ Q) z))
    (hee : ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ (P Q : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp (P ++ [j.succ, i.succ] ++ Q) z =
        particleParticleSMatrix i j g (z i) (z j) (amp (P ++ [i.succ, j.succ] ++ Q) z))
    (z : Fin N → ℝ) (i j : Fin N) :
    (kondoLeftTransferOp g L (Function.update z j (z j - L)) i *
        kondoLeftTransferOp g L z j) (amp (refOrdering N) z) =
      (kondoLeftTransferOp g L (Function.update z i (z i - L)) j *
        kondoLeftTransferOp g L z i) (amp (refOrdering N) z) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
      ← qkz_of_amplitude_relations amp g L hpbc himp hee z j,
      ← qkz_of_amplitude_relations amp g L hpbc himp hee (Function.update z j (z j - L)) i,
      ← qkz_of_amplitude_relations amp g L hpbc himp hee z i,
      ← qkz_of_amplitude_relations amp g L hpbc himp hee (Function.update z i (z i - L)) j,
      Function.update_of_ne hij, Function.update_of_ne hij.symm, Function.update_comm hij]

/-- **Generalized qKZ difference equation** (`main.tex:224, 229`) under $g(r \pm L) = g(r) \pm
\kappa$. -/
theorem qkz_shifted_of_amplitude_relations {N : ℕ}
    (amp : List (Fin (N + 1)) → (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1))
    (g : ℝ → ℂ) (L : ℝ) (κ : ℂ)
    (hshift : ∀ r : ℝ, g (r + L) = g r + κ) (hshift_inv : ∀ r : ℝ, g (r - L) = g r - κ)
    (hpbc : ∀ (j : Fin N) (mid : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp ([j.succ] ++ mid ++ [0]) z =
        amp (mid ++ [0, j.succ]) (Function.update z j (z j + L)))
    (himp : ∀ (j : Fin N) (P Q : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp (P ++ [0, j.succ] ++ Q) z =
        particleImpuritySMatrix j g (z j) (amp (P ++ [j.succ, 0] ++ Q) z))
    (hee : ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ (P Q : List (Fin (N + 1))) (z : Fin N → ℝ),
      amp (P ++ [j.succ, i.succ] ++ Q) z =
        particleParticleSMatrix i j g (z i) (z j) (amp (P ++ [i.succ, j.succ] ++ Q) z))
    (z : Fin N → ℝ) (j : Fin N) :
    amp (refOrdering N) (Function.update z j (z j - L)) =
      kondoTransferOp g L z j (amp (refOrdering N) z) := by
  rw [kondoTransferOp_eq_kondoLeftTransferOp g L κ hshift hshift_inv]
  exact qkz_of_amplitude_relations amp g L hpbc himp hee z j

/-- Non-vacuity witness ($N = 1$): nonzero chiral Bethe amplitude family on `QubitSpace 2`
satisfying `\label{pbcnp}`, and
nontrivial `\label{GqKZ}`. -/
theorem exists_nontrivial_qkz_amplitude_witness :
    ∃ (amp : List (Fin 2) → (Fin 1 → ℝ) → QuantumInformation.QubitSpace 2) (g : ℝ → ℂ) (L : ℝ),
      L = 1 ∧ (∀ z : Fin 1 → ℝ, amp (refOrdering 1) z ≠ 0) ∧
      (∀ z : Fin 1 → ℝ, kondoTransferOp g L z 0 (amp (refOrdering 1) z) ≠
        amp (refOrdering 1) z) ∧
      (∀ (j : Fin 1) (mid : List (Fin 2)) (z : Fin 1 → ℝ),
        amp ([j.succ] ++ mid ++ [0]) z =
          amp (mid ++ [0, j.succ]) (Function.update z j (z j + L))) ∧
      (∀ (j : Fin 1) (P Q : List (Fin 2)) (z : Fin 1 → ℝ),
        amp (P ++ [0, j.succ] ++ Q) z =
          particleImpuritySMatrix j g (z j) (amp (P ++ [j.succ, 0] ++ Q) z)) ∧
      (∀ ⦃i j : Fin 1⦄, i ≠ j → ∀ (P Q : List (Fin 2)) (z : Fin 1 → ℝ),
        amp (P ++ [j.succ, i.succ] ++ Q) z =
          particleParticleSMatrix i j g (z i) (z j) (amp (P ++ [i.succ, j.succ] ++ Q) z)) ∧
      (∀ z : Fin 1 → ℝ,
        amp (refOrdering 1) (Function.update z 0 (z 0 - L)) =
          kondoTransferOp g L z 0 (amp (refOrdering 1) z)) := by
  let s₀ : QuantumInformation.QubitSpace 2 := QuantumInformation.twoQubitSingletState
  let amp : List (Fin 2) → (Fin 1 → ℝ) → QuantumInformation.QubitSpace 2 := fun ord z ↦
    if ord = [1, 0] then Complex.exp (Complex.I * Real.pi * (z 0 : ℂ)) • s₀
    else if ord = [0, 1] then Complex.exp (Complex.I * Real.pi * ((z 0 - 1 : ℝ) : ℂ)) • s₀
    else 0
  let g : ℝ → ℂ := fun _ ↦ 0
  have href : refOrdering 1 = [1, 0] := by rw [refOrdering_def]; decide
  have h10 (z : Fin 1 → ℝ) :
      amp [1, 0] z = Complex.exp (Complex.I * Real.pi * (z 0 : ℂ)) • s₀ := by
    simp [amp]
  have h01 (z : Fin 1 → ℝ) :
      amp [0, 1] z = Complex.exp (Complex.I * Real.pi * ((z 0 - 1 : ℝ) : ℂ)) • s₀ := by
    have hne : ([0, 1] : List (Fin 2)) ≠ [1, 0] := by decide
    simp [amp, hne]
  have hzero : ∀ (ord : List (Fin 2)) (z : Fin 1 → ℝ), ord.length ≠ 2 → amp ord z = 0 := by
    intro ord z hlen
    have h1 : ord ≠ [1, 0] := fun h ↦ hlen (by rw [h]; rfl)
    have h2 : ord ≠ [0, 1] := fun h ↦ hlen (by rw [h]; rfl)
    simp [amp, h1, h2]
  have hS : ∀ (r : ℝ) (c : ℂ), particleImpuritySMatrix (N := 1) 0 g r (c • s₀) = (-c) • s₀ := by
    intro r c
    have hs_swap : QuantumInformation.siteSwapOp ((0 : Fin 1).succ) 0 s₀ = -s₀ := by
      change QuantumInformation.siteSwapOp (1 : Fin 2) 0 s₀ = -s₀
      rw [QuantumInformation.siteSwapOp_symm]
      exact QuantumInformation.siteSwapOp_twoQubitSingletState
    rw [particleImpuritySMatrix_eq]
    simp only [g, mul_zero, zero_add, inv_one, one_smul, zero_smul, zero_add, map_smul, hs_swap,
      smul_neg, neg_smul]
  have hexp : ∀ u : ℝ,
      Complex.exp (Complex.I * Real.pi * ((u - 1 : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * Real.pi * (u : ℂ)) := fun u ↦ by
    rw [show Complex.I * Real.pi * ((u - 1 : ℝ) : ℂ) =
      Complex.I * Real.pi * (u : ℂ) - Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hpbc : ∀ (j : Fin 1) (mid : List (Fin 2)) (z : Fin 1 → ℝ),
      amp ([j.succ] ++ mid ++ [0]) z =
        amp (mid ++ [0, j.succ]) (Function.update z j (z j + 1)) := fun j mid z ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    cases mid with
    | nil =>
      rw [show ([Fin.succ (0 : Fin 1)] ++ [] ++ [0] : List (Fin 2)) = [1, 0] from rfl,
        show ([] ++ [0, Fin.succ (0 : Fin 1)] : List (Fin 2)) = [0, 1] from rfl, h10, h01]
      simp [Function.update_self]
    | cons a ms => rw [hzero _ z (by simp), hzero _ _ (by simp)]
  have himp : ∀ (j : Fin 1) (P Q : List (Fin 2)) (z : Fin 1 → ℝ),
      amp (P ++ [0, j.succ] ++ Q) z =
        particleImpuritySMatrix j g (z j) (amp (P ++ [j.succ, 0] ++ Q) z) := fun j P Q z ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    cases P with
    | nil =>
      cases Q with
      | nil =>
        rw [show ([] ++ [0, Fin.succ (0 : Fin 1)] ++ [] : List (Fin 2)) = [0, 1] from rfl,
          show ([] ++ [Fin.succ (0 : Fin 1), 0] ++ [] : List (Fin 2)) = [1, 0] from rfl,
          h01, h10, hS, hexp, neg_smul]
      | cons b bs => rw [hzero _ z (by simp), hzero _ z (by simp), map_zero]
    | cons a as => rw [hzero _ z (by simp; omega), hzero _ z (by simp; omega), map_zero]
  have hee : ∀ ⦃i j : Fin 1⦄, i ≠ j → ∀ (P Q : List (Fin 2)) (z : Fin 1 → ℝ),
      amp (P ++ [j.succ, i.succ] ++ Q) z =
        particleParticleSMatrix i j g (z i) (z j) (amp (P ++ [i.succ, j.succ] ++ Q) z) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hqkz : ∀ z : Fin 1 → ℝ,
      amp (refOrdering 1) (Function.update z 0 (z 0 - 1)) =
        kondoTransferOp g 1 z 0 (amp (refOrdering 1) z) :=
    fun z ↦ qkz_shifted_of_amplitude_relations amp g 1 0 (fun _ ↦ by simp [g])
      (fun _ ↦ by simp [g]) hpbc himp hee z 0
  refine ⟨amp, g, 1, rfl, ?_, ?_, hpbc, himp, hee, hqkz⟩
  · intro z
    rw [href, h10]
    exact smul_ne_zero (Complex.exp_ne_zero _) QuantumInformation.twoQubitSingletState_ne_zero
  · intro z
    rw [← hqkz z, href, h10, h10, Function.update_self, hexp, neg_smul]
    intro heq
    let v : QuantumInformation.QubitSpace 2 :=
      Complex.exp (Complex.I * Real.pi * (z 0 : ℂ)) • s₀
    have h2 : (-2 : ℂ) • v = 0 := by
      rw [show (-2 : ℂ) = (-1 : ℂ) - 1 by norm_num, sub_smul, neg_one_smul, one_smul]
      exact sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp h2 with h0 | hv
    · norm_num at h0
    · exact (smul_ne_zero (Complex.exp_ne_zero _)
        QuantumInformation.twoQubitSingletState_ne_zero) hv

end GeneralizedQKZ

/-! ### Section 4: qKZ Consistency Conditions and Beyond-RG Integration -/

section ConsistencyAndBeyondRG

/-- **General-$N$ qKZ consistency condition** (`main.tex:238-245`). -/
theorem kondoTransferOp_comm_of_shift {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (κ : ℂ) (z : Fin N → ℝ)
    (i j : Fin N) (hshift : ∀ r : ℝ, g (r + L) = g r + κ)
    (hshift_inv : ∀ r : ℝ, g (r - L) = g r - κ)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) - Complex.I ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) - κ - Complex.I ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) + κ - Complex.I ≠ 0)
    (hbdy : ∀ k : Fin N, g (z k) - Complex.I ≠ 0) :
    kondoTransferOp g L (Function.update z j (z j - L)) i * kondoTransferOp g L z j =
      kondoTransferOp g L (Function.update z i (z i - L)) j * kondoTransferOp g L z i := by
  simp only [kondoTransferOp_def]
  exact RationalQKZ.shiftedMonodromyOp_comm
    (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) g (· + L) (· - L) z 0 κ i j
    hshift hshift_inv
    (fun k l hkl ↦ by simpa only [sub_eq_add_neg] using hdiff hkl)
    (fun k l hkl ↦ by simpa only [sub_eq_add_neg] using hdiff_sub hkl)
    (fun k l hkl ↦ by simpa only [sub_eq_add_neg] using hdiff_add hkl)
    (fun k ↦ by rw [sub_zero]; simpa only [sub_eq_add_neg] using hbdy k)

/-- **$N = 2$ algebraic converse to qKZ consistency** (`main.tex:238-245`). -/
theorem kondoTransferOp_comm_imp_shift_eq (g : ℝ → ℂ) (L : ℝ) (z : Fin 2 → ℝ)
    (h01 : g (z 0) - g (z 1) - Complex.I ≠ 0) (h10 : g (z 1) - g (z 0) - Complex.I ≠ 0)
    (h0b : g (z 0) - Complex.I ≠ 0) (h0b' : -g (z 0) - Complex.I ≠ 0)
    (h1b : g (z 1) - Complex.I ≠ 0) (h1b' : -g (z 1) - Complex.I ≠ 0)
    (h10' : g (z 1) - g (z 0 - L) - Complex.I ≠ 0)
    (h01' : g (z 0) - g (z 1 + L) - Complex.I ≠ 0)
    (hcomm :
      kondoTransferOp g L (Function.update z 1 (z 1 - L)) 0 * kondoTransferOp g L z 1 =
        kondoTransferOp g L (Function.update z 0 (z 0 - L)) 1 * kondoTransferOp g L z 0) :
    g (z 1 + L) - g (z 1) = g (z 0) - g (z 0 - L) := by
  refine RationalQKZ.shiftedMonodromyOp_qubitSpace_three_comm_imp g (· + L) (· - L) z 0
    (neg_ne_zero.mpr Complex.I_ne_zero) (by rw [sub_add_cancel]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcomm
  · simpa only [sub_eq_add_neg] using h01
  · simpa only [sub_eq_add_neg] using h10
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h0b
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h0b'
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h1b
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h1b'
  · simpa only [sub_eq_add_neg] using h10'
  · simpa only [sub_eq_add_neg] using h01'

/-- **General-$N$ qKZ consistency on `kondoLeftTransferOp`** (`main.tex:238-245`). -/
theorem kondoLeftTransferOp_comm_of_shift {N : ℕ} (g : ℝ → ℂ) (L : ℝ) (κ : ℂ) (z : Fin N → ℝ)
    (i j : Fin N) (hshift_inv : ∀ r : ℝ, g (r - L) = g r - κ)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) - Complex.I ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) - κ - Complex.I ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) + κ - Complex.I ≠ 0)
    (hbdy : ∀ k : Fin N, g (z k) - Complex.I ≠ 0) :
    kondoLeftTransferOp g L (Function.update z j (z j - L)) i * kondoLeftTransferOp g L z j =
      kondoLeftTransferOp g L (Function.update z i (z i - L)) j * kondoLeftTransferOp g L z i := by
  simp only [kondoLeftTransferOp_def]
  exact RationalQKZ.leftShiftedMonodromyOp_comm
    (QuantumInformation.sitePermHom (N + 1)) (-Complex.I) g (· - L) z 0 κ i j
    hshift_inv
    (fun k l hkl ↦ by simpa only [sub_eq_add_neg] using hdiff hkl)
    (fun k l hkl ↦ by simpa only [sub_eq_add_neg] using hdiff_sub hkl)
    (fun k l hkl ↦ by simpa only [sub_eq_add_neg] using hdiff_add hkl)
    (fun k ↦ by rw [sub_zero]; simpa only [sub_eq_add_neg] using hbdy k)

/-- **Non-circular $N = 2$ algebraic converse to qKZ consistency on `kondoLeftTransferOp`**
(`main.tex:238-245`): commutation of the unconditionally derived transfer
operators `kondoLeftTransferOp` forces $g(z_0) - g(z_0 - L) = g(z_1) - g(z_1 - L)$ without
assuming any prior shift identity on $g$. -/
theorem kondoLeftTransferOp_comm_imp_shift_eq (g : ℝ → ℂ) (L : ℝ) (z : Fin 2 → ℝ)
    (h01 : g (z 0) - g (z 1) - Complex.I ≠ 0) (h10 : g (z 1) - g (z 0) - Complex.I ≠ 0)
    (h0b : g (z 0) - Complex.I ≠ 0) (h0b' : -g (z 0) - Complex.I ≠ 0)
    (h1b : g (z 1) - Complex.I ≠ 0) (h1b' : -g (z 1) - Complex.I ≠ 0)
    (h10' : g (z 1) - g (z 0 - L) - Complex.I ≠ 0)
    (h01' : g (z 0 - L) - g (z 1) - Complex.I ≠ 0)
    (h01_tau : g (z 0 - L) - g (z 1 - L) - Complex.I ≠ 0)
    (hcomm :
      kondoLeftTransferOp g L (Function.update z 1 (z 1 - L)) 0 * kondoLeftTransferOp g L z 1 =
        kondoLeftTransferOp g L (Function.update z 0 (z 0 - L)) 1 * kondoLeftTransferOp g L z 0) :
    g (z 0) - g (z 0 - L) = g (z 1) - g (z 1 - L) := by
  refine RationalQKZ.leftShiftedMonodromyOp_qubitSpace_three_comm_imp g (· - L) z 0
    (neg_ne_zero.mpr Complex.I_ne_zero) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcomm
  · simpa only [sub_eq_add_neg] using h01
  · simpa only [sub_eq_add_neg] using h10
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h0b
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h0b'
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h1b
  · rw [sub_zero]; simpa only [sub_eq_add_neg] using h1b'
  · simpa only [sub_eq_add_neg] using h10'
  · simpa only [sub_eq_add_neg] using h01'
  · simpa only [sub_eq_add_neg] using h01_tau

/-- **End-to-End Integrability Theorem** (`main.tex:244-250`): every nonvanishing inverse-linear
coupling $J(t) = (a t + b)^{-1}$ with
$\mathrm{Im}(a \bar{b}) \neq 0$ lies in `integrableTrajectories`, satisfies
$g(r \pm L) = g(r) \pm (-a L / 2)$ for $g = \mathrm{universalCoupling}(J)$, and satisfies
general-$N$ qKZ consistency. -/
theorem invLinearCoupling_preserves_kondoTransferOp_comm {N : ℕ} {a b : ℂ}
    (hreg : (a * star b).im ≠ 0) (L : ℝ) (z : Fin N → ℝ) (i j : Fin N)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l →
      universalCoupling (invLinearCoupling a b) (z k) -
        universalCoupling (invLinearCoupling a b) (z l) - Complex.I ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l →
      universalCoupling (invLinearCoupling a b) (z k) -
        universalCoupling (invLinearCoupling a b) (z l) - (-a * (L : ℂ) / 2) - Complex.I ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l →
      universalCoupling (invLinearCoupling a b) (z k) -
        universalCoupling (invLinearCoupling a b) (z l) + (-a * (L : ℂ) / 2) - Complex.I ≠ 0)
    (hbdy : ∀ k : Fin N, universalCoupling (invLinearCoupling a b) (z k) - Complex.I ≠ 0) :
    let g := universalCoupling (invLinearCoupling a b)
    let κ := -a * (L : ℂ) / 2
    invLinearCoupling a b ∈ integrableTrajectories ∧
      (∀ r : ℝ, g (r + L) = g r + κ ∧ g (r - L) = g r - κ) ∧
      kondoTransferOp g L (Function.update z j (z j - L)) i * kondoTransferOp g L z j =
        kondoTransferOp g L (Function.update z i (z i - L)) j * kondoTransferOp g L z i := by
  intro g κ
  have hmem : invLinearCoupling a b ∈ integrableTrajectories :=
    (mem_integrableTrajectories_iff _).mpr
      ⟨a, b, (forall_linear_ne_zero_iff a b).mpr (Or.inl hreg), rfl⟩
  have hshifts : ∀ r : ℝ, g (r + L) = g r + κ ∧ g (r - L) = g r - κ :=
    fun r ↦ universalCoupling_invLinearCoupling_shift a b r L
  exact ⟨hmem, hshifts, kondoTransferOp_comm_of_shift g L κ z i j
    (fun r ↦ (hshifts r).1) (fun r ↦ (hshifts r).2) hdiff hdiff_sub hdiff_add hbdy⟩

/-- Concrete $N = 2$ non-Hermitian witness outside the RG protocol (`a = 1 + i, b = i, L = 1,
z = ![3, 7]`): `a.im ≠ 0`, `J ∉ rgProtocolTrajectories`, $Z_0(z) \neq I$, and the qKZ transfer
operators commute. -/
theorem exists_non_rg_kondoTransferOp_comm_witness :
    let a : ℂ := 1 + Complex.I
    let b : ℂ := Complex.I
    let J := invLinearCoupling a b
    let g := universalCoupling J
    let z : Fin 2 → ℝ := ![3, 7]
    (a * star b).im ≠ 0 ∧ a.im ≠ 0 ∧ J ∈ integrableTrajectories ∧ J ∉ rgProtocolTrajectories ∧
      kondoTransferOp g 1 z 0 ≠ 1 ∧
      kondoTransferOp g 1 (Function.update z 1 (z 1 - 1)) 0 * kondoTransferOp g 1 z 1 =
        kondoTransferOp g 1 (Function.update z 0 (z 0 - 1)) 1 * kondoTransferOp g 1 z 0 := by
  intro a b J g z
  have hreg : (a * star b).im ≠ 0 := by
    have him : (a * star b).im = -1 := by simp [a, b]
    rw [him]; norm_num
  have ha_im : a.im ≠ 0 := by simp [a]
  have hnot_rg : J ∉ rgProtocolTrajectories := fun hmem ↦ by
    rcases (mem_rgProtocolTrajectories_iff J).mp hmem with ⟨r, b', _, hJ⟩
    have h0 : a * (0 : ℝ) + b = (r : ℂ) * (0 : ℝ) + b' := by
      simpa [J, inv_invLinearCoupling] using congrArg (·⁻¹) (congrFun hJ 0)
    have h1 : a * (1 : ℝ) + b = (r : ℂ) * (1 : ℝ) + b' := by
      simpa [J, inv_invLinearCoupling] using congrArg (·⁻¹) (congrFun hJ 1)
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, zero_add] at h0 h1
    have har : a = (r : ℂ) := by linear_combination h1 - h0
    have him := congrArg Complex.im har
    simp [a] at him
  have hg_val : ∀ u : ℝ, g u = (Complex.I - (1 + Complex.I) * (u : ℂ)) / 2 := fun u ↦ by
    dsimp [g, J, a, b]
    rw [universalCoupling_apply, invLinearCoupling_apply, mul_inv_rev, inv_inv]
    push_cast; ring
  have hg_re : ∀ u : ℝ, (g u).re = -u / 2 := fun u ↦ by
    rw [hg_val u]
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.I_re, Complex.mul_re,
      Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.add_im, Complex.one_im,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_sub]
    ring
  have hre_nz : ∀ {w : ℂ}, w.re ≠ 0 → w ≠ 0 := fun hw h0 ↦ hw (by rw [h0, Complex.zero_re])
  have hdiff_re : ∀ ⦃k l : Fin 2⦄, k ≠ l →
      (g (z k) - g (z l)).re = 2 ∨ (g (z k) - g (z l)).re = -2 := fun k l hkl ↦ by
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · left; rw [Complex.sub_re]; dsimp [z]; rw [hg_re 3, hg_re 7]; norm_num
    · right; rw [Complex.sub_re]; dsimp [z]; rw [hg_re 7, hg_re 3]; norm_num
    · exact absurd rfl hkl
  have hκ_re : (-a * ((1 : ℝ) : ℂ) / 2).re = -(1 / 2) := by
    simp only [a, Complex.ofReal_one, mul_one, Complex.div_ofNat_re, Complex.neg_re,
      Complex.add_re, Complex.one_re, Complex.I_re, add_zero]
    norm_num
  have hmain := invLinearCoupling_preserves_kondoTransferOp_comm (N := 2) hreg 1 z 0 1
    (fun k l hkl ↦ hre_nz <| by
      rw [Complex.sub_re, Complex.I_re, sub_zero]
      rcases hdiff_re hkl with h | h <;> · change (g (z k) - g (z l)).re ≠ 0; rw [h]; norm_num)
    (fun k l hkl ↦ hre_nz <| by
      rw [Complex.sub_re, Complex.sub_re, Complex.I_re, sub_zero]
      change (g (z k) - g (z l)).re - (-a * ((1 : ℝ) : ℂ) / 2).re ≠ 0
      rcases hdiff_re hkl with h | h <;> rw [h, hκ_re] <;> norm_num)
    (fun k l hkl ↦ hre_nz <| by
      rw [Complex.sub_re, Complex.add_re, Complex.I_re, sub_zero]
      change (g (z k) - g (z l)).re + (-a * ((1 : ℝ) : ℂ) / 2).re ≠ 0
      rcases hdiff_re hkl with h | h <;> rw [h, hκ_re] <;> norm_num)
    (fun k ↦ hre_nz <| by
      rw [Complex.sub_re, Complex.I_re, sub_zero]
      fin_cases k <;> · dsimp [z]; rw [hg_re]; norm_num)
  have hZ0_ne_one : kondoTransferOp g 1 z 0 ≠ 1 := by
    intro h
    have hket := congrArg (fun T : QuantumInformation.QubitSpace 3 →ₗ[ℂ]
        QuantumInformation.QubitSpace 3 ↦
      (T (QuantumInformation.ket ![true, false, false])).ofLp ![false, false, true]) h
    have hhi : RationalQKZ.hiList 2 0 = [1] := by rw [RationalQKZ.hiList_def]; decide
    have hlo : RationalQKZ.loList 2 0 = [] := by rw [RationalQKZ.loList_def]; decide
    have hs0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have hs1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [kondoTransferOp_def, RationalQKZ.shiftedMonodromyOp_def, hhi, hlo,
      RationalQKZ.particleProd_cons, RationalQKZ.particleProd_nil, RationalQKZ.particleProd_nil,
      mul_one, mul_one, hs0, hs1, sub_zero, YangRMatrix.rMatrixParam_def,
      YangRMatrix.rMatrixParam_def, RationalQKZ.swapElem_sitePermHom_eq_siteSwapOp,
      RationalQKZ.swapElem_sitePermHom_eq_siteSwapOp] at hket
    have hs10 : (fun k : Fin 3 ↦ ![true, false, false] (Equiv.swap 1 0 k)) =
        ![false, true, false] := by funext k; fin_cases k <;> rfl
    have hs12_a : (fun k : Fin 3 ↦ ![true, false, false] (Equiv.swap 1 2 k)) =
        ![true, false, false] := by funext k; fin_cases k <;> rfl
    have hs12_b : (fun k : Fin 3 ↦ ![false, true, false] (Equiv.swap 1 2 k)) =
        ![false, false, true] := by funext k; fin_cases k <;> rfl
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
      QuantumInformation.siteSwapOp_ket, hs10, map_smul, map_add, hs12_a, hs12_b,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, QuantumInformation.ket_apply] at hket
    have hd1 : (![false, false, true] = ![true, false, false]) = False := by decide
    have hd2 : (![false, false, true] = ![false, true, false]) = False := by decide
    simp only [hd1, hd2, ↓reduceIte, mul_zero, add_zero, mul_one, zero_add] at hket
    have hinv1 : (g (z 0) - g (z 1 + 1) + -Complex.I) ≠ 0 := hre_nz <| by
      rw [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.I_re, neg_zero, add_zero]
      dsimp [z]; rw [hg_re 3, hg_re (7 + 1)]; norm_num
    have hinv2 : (g (z 0) + -Complex.I) ≠ 0 := hre_nz <| by
      rw [Complex.add_re, Complex.neg_re, Complex.I_re, neg_zero, add_zero]
      dsimp [z]; rw [hg_re 3]; norm_num
    exact mul_ne_zero (inv_ne_zero hinv2)
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (mul_ne_zero (inv_ne_zero hinv1) (neg_ne_zero.mpr Complex.I_ne_zero))) hket
  exact ⟨hreg, ha_im, hmain.1, hnot_rg, hZ0_ne_one, hmain.2.2⟩

end ConsistencyAndBeyondRG

end Papers.arxiv_2608_19519
