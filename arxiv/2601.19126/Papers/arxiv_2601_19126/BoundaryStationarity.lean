module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.UnitaryCayleyCurve

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boundary Stationarity Conditions for Privacy Energies at $\lambda_k = 0$

Boundary optimality analysis for `schmidtEnergyObj` at vanishing Schmidt weights `lam k = 0`
supporting Theorem 3 (`\label{thm:manifold-opt-Jmax}`, Section 3.2, `main.tex:414-430`) of
`arXiv:2601.19126v2`:
- `cross_zero_at_boundary_of_local_max`: vanishing of the cross-term diagonal
  `(K̃_A Λ^{1/2} K̃_B + K̃_B Λ^{1/2} K̃_A)_{kk}.re = 0` at `lam k = 0` via second-order
  plane-skew Cayley perturbations.
- `boundary_xi_zero_of_local_max`: vanishing of the entropy Lagrange multiplier `xi = 0`
  whenever a boundary coordinate `lam k = 0` coexists with two distinct positive weights
  `0 < lam i₀ < lam i₁` at an active-entropy local maximizer.
- `boundary_diag_le_of_local_max`: boundary stationarity inequality
  `(K̃_A k k * K̃_B k k).re ≤ euclidGradLambda KA KB lam UA.1 UB.1 i₀` for `lam k = 0` and
  `0 < lam i₀`.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 3.2 (`main.tex:378-434`) & Theorem 3: boundary stationarity at `lam k = 0`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_19126

/-! ### Boundary Stationarity Conditions at `λ_k = 0` -/

private lemma schmidtEnergyObj_sub_eq {N : ℕ}
    (KA KB UA UB : Matrix (Fin N) (Fin N) ℂ) (lam mu : Fin N → ℝ) :
    let c : Fin N → Fin N → ℝ := fun i j ↦ (rotatedObs UA KA i j * rotatedObs UB KB j i).re
    let u : Fin N → ℝ := fun i ↦ Real.sqrt (lam i)
    let Δu : Fin N → ℝ := fun i ↦ Real.sqrt (mu i) - u i
    schmidtEnergyObj KA KB mu UA UB - schmidtEnergyObj KA KB lam UA UB =
      (∑ i : Fin N, Δu i * ∑ j : Fin N, u j * (c i j + c j i)) +
        ∑ i : Fin N, ∑ j : Fin N, Δu i * Δu j * c i j := by
  intro c u Δu
  rw [schmidtEnergyObj_eq_sum_sqrt, schmidtEnergyObj_eq_sum_sqrt]
  simp only [← Finset.sum_sub_distrib]
  rw [show (∑ i : Fin N, ∑ j : Fin N, (Real.sqrt (mu i) * Real.sqrt (mu j) * c i j -
        u i * u j * c i j)) =
      (∑ i : Fin N, ∑ j : Fin N, Δu i * u j * c i j) +
        (∑ i : Fin N, ∑ j : Fin N, u i * Δu j * c i j) +
        ∑ i : Fin N, ∑ j : Fin N, Δu i * Δu j * c i j by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [Δu]; ring,
    show (∑ i : Fin N, ∑ j : Fin N, u i * Δu j * c i j) =
        ∑ i : Fin N, ∑ j : Fin N, Δu i * u j * c j i by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma tendsto_finset_sum_of_tendsto {ι E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {l : Filter ℝ}
    (f : ι → ℝ → E) (L : ι → E) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (L i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sub_div_of_hasDerivAt {lF : Filter ℝ} {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) {h q : ℝ → ℝ}
    (hh0 : Filter.Tendsto h lF (nhds 0)) (hh_ne : ∀ᶠ ε in lF, h ε ≠ 0)
    {c : ℝ} (hq : Filter.Tendsto (fun ε ↦ h ε / q ε) lF (nhds c)) :
    Filter.Tendsto (fun ε ↦ (f (x + h ε) - f x) / q ε) lF (nhds (f' * c)) := by
  have hx_tend : Filter.Tendsto (fun ε ↦ x + h ε) lF (nhdsWithin x {x}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hh0, ?_⟩
    filter_upwards [hh_ne] with ε hne
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hne
  refine (((hasDerivAt_iff_tendsto_slope.mp hf).comp hx_tend).mul hq).congr' ?_
  filter_upwards [hh_ne] with ε hne
  simp only [Function.comp_def, slope_def_field, add_sub_cancel_left]
  calc (f (x + h ε) - f x) / h ε * (h ε / q ε)
      = ((f (x + h ε) - f x) / h ε * h ε) / q ε := by ring
    _ = (f (x + h ε) - f x) / q ε := by rw [div_mul_cancel₀ _ hne]

private lemma rotatedObs_isHermitian {N : ℕ} {U K : Matrix (Fin N) (Fin N) ℂ}
    (hK : K.IsHermitian) : (rotatedObs U K).IsHermitian := by
  rw [Matrix.IsHermitian, rotatedObs_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]

private lemma conjTranspose_vecMulVec_star {N : ℕ} (a b : Fin N → ℂ) :
    (Matrix.vecMulVec a (star b))ᴴ = Matrix.vecMulVec b (star a) := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private def planeSkew {N : ℕ} (k : Fin N) (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec v (star (Pi.single k 1)) - Matrix.vecMulVec (Pi.single k 1) (star v)

private lemma planeSkew_conjTranspose {N : ℕ} (k : Fin N) (v : Fin N → ℂ) :
    (planeSkew k v)ᴴ = -planeSkew k v := by
  simp only [planeSkew, Matrix.conjTranspose_sub, conjTranspose_vecMulVec_star, neg_sub]

private lemma cayleyMat_mul_eq_of_mulVec_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {k : Fin N} {v : Fin N → ℂ}
    (hMv : M *ᵥ v = 0) (hMk : M *ᵥ Pi.single k 1 = 0) {t : ℝ}
    (hdet : Matrix.det (1 - (t : ℂ) • planeSkew k v) ≠ 0) :
    M * cayleyMat (planeSkew k v) t = M ∧ (cayleyMat (planeSkew k v) t)ᴴ * M = M := by
  have hMX : M * planeSkew k v = 0 := by
    simp only [planeSkew, Matrix.mul_sub, Matrix.mul_vecMulVec, hMv, hMk,
      Matrix.zero_vecMulVec, sub_zero]
  have hMC : M * cayleyMat (planeSkew k v) t = M := mul_cayleyMat_eq_of_mul_zero hMX hdet
  exact ⟨hMC, by rw [← hM.eq, ← Matrix.conjTranspose_mul, hMC]⟩

private lemma sqrtDiag_mulVec_col_eq_zero_of_comm {N : ℕ}
    (KA KB UA UB : Matrix (Fin N) (Fin N) ℂ) {lam : Fin N → ℝ}
    (hlam0 : ∀ j : Fin N, 0 ≤ lam j) {k : Fin N} (hk : lam k = 0)
    (hcomm : (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam) * rotatedObs UA KA =
      rotatedObs UA KA * (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam)) :
    let M : Matrix (Fin N) (Fin N) ℂ := sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam
    let v : Fin N → ℂ := fun i ↦ if 0 < lam i then rotatedObs UA KA i k else 0
    M *ᵥ Pi.single k 1 = 0 ∧ M *ᵥ v = 0 := by
  intro M v
  have hcol0 : ∀ i j : Fin N, lam j = 0 → M i j = 0 := fun i j hj ↦ by
    simp only [M, Matrix.mul_apply, sqrtDiag_def, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hj, Real.sqrt_zero, Complex.ofReal_zero]
  refine ⟨?_, ?_⟩
  · ext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single k]
    · simp [hcol0 i k hk]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  · ext i
    have hprod_ik : (M * rotatedObs UA KA) i k = 0 := by
      have heq := congr_fun (congr_fun hcomm i) k
      change (M * rotatedObs UA KA) i k = (rotatedObs UA KA * M) i k at heq
      rw [heq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hcol0 j k hk, mul_zero]
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hprod_ik, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < lam j
    · simp [v, hj]
    · simp [v, hj, hcol0 i j (le_antisymm (not_lt.mp hj) (hlam0 j))]

private lemma schmidtEnergyObj_conj_sub {N : ℕ}
    (KA KB : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ)
    (UA UB RA RB : Matrix (Fin N) (Fin N) ℂ)
    (hRA1 : (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam) * RA =
      sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam)
    (hRA2 : RAᴴ * (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam) =
      sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam)
    (hRB1 : (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam) * RB =
      sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam)
    (hRB2 : RBᴴ * (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam) =
      sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam) :
    let DA := sqrtDiag lam * (RA * rotatedObs UA KA * RAᴴ - rotatedObs UA KA) * sqrtDiag lam
    let DB := RB * rotatedObs UB KB * RBᴴ - rotatedObs UB KB
    schmidtEnergyObj KA KB lam (RA * UA) (RB * UB) - schmidtEnergyObj KA KB lam UA UB =
      (Matrix.trace (DA * DB)).re := by
  intro DA DB
  set MA := sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam
  set MB := sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam
  have hcyc : ∀ (A B R : Matrix (Fin N) (Fin N) ℂ), A * R = A → Rᴴ * A = A →
      Matrix.trace (A * (R * B * Rᴴ)) = Matrix.trace (A * B) := fun A B R h1 h2 ↦ by
    calc Matrix.trace (A * (R * B * Rᴴ))
        = Matrix.trace ((A * R * B) * Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Rᴴ * (A * R * B)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Rᴴ * A) * R * B) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (A * B) := by rw [h2, h1]
  have hMA_DB : Matrix.trace (MA * DB) = 0 := by
    rw [show MA * DB = MA * (RB * rotatedObs UB KB * RBᴴ) - MA * rotatedObs UB KB by
        simp only [DB, Matrix.mul_sub],
      Matrix.trace_sub, hcyc MA (rotatedObs UB KB) RB hRB1 hRB2, sub_self]
  have hDA_KB : Matrix.trace (DA * rotatedObs UB KB) = 0 := by
    set XA := RA * rotatedObs UA KA * RAᴴ - rotatedObs UA KA
    rw [show DA * rotatedObs UB KB = sqrtDiag lam * XA * sqrtDiag lam * rotatedObs UB KB from rfl,
      trace_sqrtDiag_rotatedObs_mul, show MB * XA = MB * (RA * rotatedObs UA KA * RAᴴ) -
        MB * rotatedObs UA KA by simp only [XA, Matrix.mul_sub],
      Matrix.trace_sub, hcyc MB (rotatedObs UA KA) RA hRA1 hRA2, sub_self]
  have hA : sqrtDiag lam * rotatedObs (RA * UA) KA * sqrtDiag lam = MA + DA := by
    simp only [rotatedObs_def, Matrix.conjTranspose_mul, Matrix.mul_assoc, DA, MA,
      Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
  have hB : rotatedObs (RB * UB) KB = rotatedObs UB KB + DB := by
    simp only [rotatedObs_def, Matrix.conjTranspose_mul, Matrix.mul_assoc, DB, add_sub_cancel]
  rw [schmidtEnergyObj_def, schmidtEnergyObj_def, hA, hB, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hMA_DB, hDA_KB,
    add_zero, zero_add, Complex.add_re, add_sub_cancel_left]

private lemma tendsto_inv_smul_cayley_conj {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : Xᴴ = -X) (K : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    Filter.Tendsto (fun t : ℝ ↦ (((t⁻¹ : ℝ) : ℂ) •
        (cayleyMat X t * K * (cayleyMat X t)ᴴ - K)) i j)
      (nhdsWithin 0 {0}ᶜ) (nhds ((2 : ℂ) * (X * K - K * X) i j)) := by
  obtain ⟨hC0, _, _, _, hCd⟩ := cayleyMat_spec hX
  have hCctd : ∀ a b : Fin N,
      HasDerivAt (fun t ↦ (cayleyMat X t)ᴴ a b) ((-((2 : ℂ) • X)) a b) 0 := fun a b ↦ by
    have hXba : star (X b a) = -X a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX a) b
    have h2 : star ((2 : ℂ) * X b a) = (-((2 : ℂ) • X)) a b := by
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, star_mul, hXba,
        show star (2 : ℂ) = 2 by simp]; ring
    simpa only [Matrix.conjTranspose_apply, h2] using (hCd b a).star
  have hCKd : ∀ a b : Fin N,
      HasDerivAt (fun t ↦ (cayleyMat X t * K) a b) (((2 : ℂ) • (X * K)) a b) 0 := fun a b ↦ by
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using
      HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ (hCd a m).mul_const (K m b)
  have hdiff : HasDerivAt (fun t : ℝ ↦ (cayleyMat X t * K * (cayleyMat X t)ᴴ - K) i j)
      ((2 : ℂ) * (X * K - K * X) i j) 0 := by
    have hmul_d := hasDerivAt_matrix_mul hCKd hCctd i j
    have hval : (((2 : ℂ) • (X * K)) * (cayleyMat X 0)ᴴ +
        (cayleyMat X 0 * K) * (-((2 : ℂ) • X))) i j =
        (2 : ℂ) * (X * K - K * X) i j := by
      simp only [hC0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_neg, Matrix.mul_smul, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    exact (hmul_d.fun_sub (hasDerivAt_const (0 : ℝ) (K i j))).congr_deriv (by
      simpa only [sub_zero] using hval)
  have hz0 : (cayleyMat X 0 * K * (cayleyMat X 0)ᴴ - K) i j = 0 := by simp [hC0]
  refine (hasDerivAt_iff_tendsto_slope.mp hdiff).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [slope_def_module, hz0, sub_zero, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

private lemma planeSkew_comm_entry_pos {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) {lam : Fin N → ℝ}
    {k : Fin N} (hk : lam k = 0) {v : Fin N → ℂ}
    (hv : ∀ m : Fin N, 0 < lam m → v m = K m k)
    {i j : Fin N} (hi : 0 < lam i) (hj : 0 < lam j) :
    (planeSkew k v * K - K * planeSkew k v) i j = (2 : ℂ) * v i * star (v j) := by
  have hik : i ≠ k := fun h ↦ by linarith [h ▸ hk]
  have hjk : j ≠ k := fun h ↦ by linarith [h ▸ hk]
  have h1 : (planeSkew k v * K) i j = v i * star (v j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [planeSkew, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hik, star_one, mul_one, zero_mul, sub_zero]
      have hKkj : K k j = star (K j k) := by
        simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hK.eq k) j).symm
      rw [hKkj, hv j hj]
    · intro m _ hm
      simp [planeSkew, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hik]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  have h2 : (K * planeSkew k v) i j = -(v i * star (v j)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [planeSkew, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hjk, star_zero, mul_zero, one_mul, zero_sub,
        mul_neg, hv i hi]
    · intro m _ hm
      simp [planeSkew, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hjk]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  simp only [Matrix.sub_apply, h1, h2, sub_neg_eq_add]; ring

private lemma cross_zero_cayley_lim_nonpos {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    {s : ℝ} {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j)
    (hlam1 : ∑ j : Fin N, lam j = 1) (hs_le : s ≤ shannonEntropyVec lam)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (hmax : ∀ᶠ p : (Fin N → ℝ) × Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ
      in nhds (lam, UA, UB),
      (∀ j : Fin N, 0 ≤ p.1 j) → ∑ j : Fin N, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
      schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1)
    (k : Fin N)
    (hMBk : (sqrtDiag lam * rotatedObs UB.1 KB * sqrtDiag lam) *ᵥ Pi.single k 1 = 0)
    (hMBv : (sqrtDiag lam * rotatedObs UB.1 KB * sqrtDiag lam) *ᵥ
      (fun i ↦ if 0 < lam i then rotatedObs UA.1 KA i k else 0) = 0)
    (hMAk : (sqrtDiag lam * rotatedObs UA.1 KA * sqrtDiag lam) *ᵥ Pi.single k 1 = 0)
    (hMAv : (sqrtDiag lam * rotatedObs UA.1 KA * sqrtDiag lam) *ᵥ
      (fun i ↦ if 0 < lam i then rotatedObs UB.1 KB i k else 0) = 0) :
  (Matrix.trace ((sqrtDiag lam * ((2 : ℂ) • (planeSkew k (fun i ↦ if 0 < lam i then
      rotatedObs UA.1 KA i k else 0) * rotatedObs UA.1 KA - rotatedObs UA.1 KA *
      planeSkew k (fun i ↦ if 0 < lam i then rotatedObs UA.1 KA i k else 0))) * sqrtDiag lam) *
      ((2 : ℂ) • (planeSkew k (fun i ↦ if 0 < lam i then rotatedObs UB.1 KB i k else 0) *
      rotatedObs UB.1 KB - rotatedObs UB.1 KB * planeSkew k (fun i ↦ if 0 < lam i then
      rotatedObs UB.1 KB i k else 0))))).re ≤ 0 := by
  classical
  set KtA := rotatedObs UA.1 KA; set KtB := rotatedObs UB.1 KB
  set XA := planeSkew k fun i ↦ if 0 < lam i then KtA i k else 0
  set XB := planeSkew k fun i ↦ if 0 < lam i then KtB i k else 0
  have hXA := planeSkew_conjTranspose k fun i ↦ if 0 < lam i then KtA i k else 0
  have hXB := planeSkew_conjTranspose k fun i ↦ if 0 < lam i then KtB i k else 0
  obtain ⟨hCA0, hCA_cont, hCA_det, hCA_u, _⟩ := cayleyMat_spec hXA
  obtain ⟨hCB0, hCB_cont, hCB_det, hCB_u, _⟩ := cayleyMat_spec hXB
  let RA := cayleyMat XA; let RB := cayleyMat XB
  have hlocal_t : ∀ᶠ t : ℝ in nhds 0,
      Matrix.det (1 - (t : ℂ) • XA) ≠ 0 ∧ Matrix.det (1 - (t : ℂ) • XB) ≠ 0 ∧
      schmidtEnergyObj KA KB lam (RA t * UA.1) (RB t * UB.1) ≤
        schmidtEnergyObj KA KB lam UA.1 UB.1 := by
    let cA : ℝ → Matrix.unitaryGroup (Fin N) ℂ := fun t ↦
      if ht : RA t ∈ Matrix.unitaryGroup (Fin N) ℂ then ⟨RA t * UA.1, mul_mem ht UA.2⟩ else UA
    let cB : ℝ → Matrix.unitaryGroup (Fin N) ℂ := fun t ↦
      if ht : RB t ∈ Matrix.unitaryGroup (Fin N) ℂ then ⟨RB t * UB.1, mul_mem ht UB.2⟩ else UB
    have hcA_eq : ∀ᶠ t : ℝ in nhds 0, (cA t).1 = RA t * UA.1 :=
      hCA_u.mono fun t (ht : RA t ∈ Matrix.unitaryGroup (Fin N) ℂ) ↦ by
        dsimp only [cA]; rw [dite_eq_left ht]
    have hcB_eq : ∀ᶠ t : ℝ in nhds 0, (cB t).1 = RB t * UB.1 :=
      hCB_u.mono fun t (ht : RB t ∈ Matrix.unitaryGroup (Fin N) ℂ) ↦ by
        dsimp only [cB]; rw [dite_eq_left ht]
    have hcA : Filter.Tendsto cA (nhds 0) (nhds UA) := tendsto_subtype_rng.mpr (by
      simpa [hCA0] using (hCA_cont.tendsto.mul (tendsto_const_nhds (x := UA.1))).congr'
        (hcA_eq.mono fun _ h ↦ h.symm))
    have hcB : Filter.Tendsto cB (nhds 0) (nhds UB) := tendsto_subtype_rng.mpr (by
      simpa [hCB0] using (hCB_cont.tendsto.mul (tendsto_const_nhds (x := UB.1))).congr'
        (hcB_eq.mono fun _ h ↦ h.symm))
    filter_upwards [hcA_eq, hcB_eq, hCA_det, hCB_det,
      ((tendsto_const_nhds (x := lam)).prodMk_nhds (hcA.prodMk_nhds hcB)).eventually hmax]
      with t h1 h2 hdA hdB hm
    have hm' := hm hlam0 hlam1 hs_le; rw [h1, h2] at hm'; exact ⟨hdA, hdB, hm'⟩
  let DA : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦
    ((t⁻¹ : ℝ) : ℂ) • (sqrtDiag lam * (RA t * KtA * (RA t)ᴴ - KtA) * sqrtDiag lam)
  let DB : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ ((t⁻¹ : ℝ) : ℂ) • (RB t * KtB * (RB t)ᴴ - KtB)
  let LA := sqrtDiag lam * ((2 : ℂ) • (XA * KtA - KtA * XA)) * sqrtDiag lam
  let LB := (2 : ℂ) • (XB * KtB - KtB * XB)
  have hDA_lim : ∀ i j : Fin N,
      Filter.Tendsto (fun t : ℝ ↦ DA t i j) (nhdsWithin 0 {0}ᶜ) (nhds (LA i j)) := fun i j ↦ by
    simp_rw [show ∀ t : ℝ, DA t i j = (Real.sqrt (lam i) : ℂ) *
        (((t⁻¹ : ℝ) : ℂ) • (RA t * KtA * (RA t)ᴴ - KtA)) i j * (Real.sqrt (lam j) : ℂ) from
      fun t ↦ by simp only [DA, Matrix.smul_apply, smul_eq_mul, sqrtDiag_def, Matrix.mul_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring,
      show LA i j = (Real.sqrt (lam i) : ℂ) * ((2 : ℂ) * (XA * KtA - KtA * XA) i j) *
          (Real.sqrt (lam j) : ℂ) by simp only [LA, sqrtDiag_def, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
    exact (tendsto_const_nhds.mul (tendsto_inv_smul_cayley_conj hXA KtA i j)).mul
      tendsto_const_nhds
  have htr_lim : Filter.Tendsto (fun t : ℝ ↦ (Matrix.trace (DA t * DB t)).re)
      (nhdsWithin 0 {0}ᶜ) (nhds ((Matrix.trace (LA * LB)).re)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_finset_sum_of_tendsto Finset.univ _ _ fun i _ ↦
        tendsto_finset_sum_of_tendsto Finset.univ _ _ fun j _ ↦
          (hDA_lim i j).mul (tendsto_inv_smul_cayley_conj hXB KtB j i))
  refine le_of_tendsto htr_lim ?_
  filter_upwards [nhdsWithin_le_nhds hlocal_t, self_mem_nhdsWithin]
    with t ⟨hdA, hdB, hloc⟩ (ht : t ≠ 0)
  obtain ⟨hA1, hA2⟩ := cayleyMat_mul_eq_of_mulVec_zero
    (sqrtDiag_rotatedObs_isHermitian lam hKB) hMBv hMBk hdA
  obtain ⟨hB1, hB2⟩ := cayleyMat_mul_eq_of_mulVec_zero
    (sqrtDiag_rotatedObs_isHermitian lam hKA) hMAv hMAk hdB
  have hmul : DA t * DB t = ((t⁻¹ * t⁻¹ : ℝ) : ℂ) •
      ((sqrtDiag lam * (RA t * KtA * (RA t)ᴴ - KtA) * sqrtDiag lam) *
        (RB t * KtB * (RB t)ᴴ - KtB)) := by
    simp only [DA, DB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
  rw [hmul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ← schmidtEnergyObj_conj_sub KA KB lam UA.1 UB.1 (RA t) (RB t) hA1 hA2 hB1 hB2,
    show (t⁻¹ * t⁻¹) * (schmidtEnergyObj KA KB lam (RA t * UA.1) (RB t * UB.1) -
      schmidtEnergyObj KA KB lam UA.1 UB.1) = (schmidtEnergyObj KA KB lam (RA t * UA.1)
        (RB t * UB.1) - schmidtEnergyObj KA KB lam UA.1 UB.1) / t ^ 2 by field_simp [ht]]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hloc) (sq_nonneg t)

private lemma cross_zero_trace_eq_normSq {N : ℕ}
    {KtA KtB : Matrix (Fin N) (Fin N) ℂ} (hKtA : KtA.IsHermitian) (hKtB : KtB.IsHermitian)
    {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j) {k : Fin N} (hk : lam k = 0) :
    (Matrix.trace ((sqrtDiag lam * ((2 : ℂ) • (planeSkew k (fun i ↦ if 0 < lam i then KtA i k else
      0) * KtA - KtA * planeSkew k (fun i ↦ if 0 < lam i then KtA i k else 0))) * sqrtDiag lam) *
      ((2 : ℂ) • (planeSkew k (fun i ↦ if 0 < lam i then KtB i k else 0) * KtB - KtB *
      planeSkew k (fun i ↦ if 0 < lam i then KtB i k else 0))))).re =
      16 * Complex.normSq ((KtB * sqrtDiag lam * KtA) k k) := by
  let vA : Fin N → ℂ := fun i ↦ if 0 < lam i then KtA i k else 0
  let vB : Fin N → ℂ := fun i ↦ if 0 < lam i then KtB i k else 0
  let LA := sqrtDiag lam * ((2 : ℂ) • (planeSkew k vA * KtA - KtA * planeSkew k vA)) *
    sqrtDiag lam
  let LB := (2 : ℂ) • (planeSkew k vB * KtB - KtB * planeSkew k vB)
  set z : ℂ := (KtB * sqrtDiag lam * KtA) k k
  have hz_eq : z = ∑ i : Fin N, (Real.sqrt (lam i) : ℂ) * vA i * star (vB i) := by
    simp only [z, Matrix.mul_apply, sqrtDiag_def, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < lam i
    · have hBki : KtB k i = star (KtB i k) := by
        simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hKtB.eq k) i).symm
      simp only [vA, vB, hi, ↓reduceIte, hBki]; ring
    · simp [le_antisymm (not_lt.mp hi) (hlam0 i)]
  have htr_sum : Matrix.trace (LA * LB) = (16 : ℂ) * (z * star z) := by
    rw [hz_eq, show star (∑ i : Fin N, (Real.sqrt (lam i) : ℂ) * vA i * star (vB i)) =
        ∑ j : Fin N, (Real.sqrt (lam j) : ℂ) * star (vA j) * vB j by
        simp only [star_sum, star_mul, star_star]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.star_def, Complex.conj_ofReal]; ring,
      Finset.sum_mul]; simp only [Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, LA, LB, sqrtDiag_def,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : 0 < lam i
    · by_cases hj : 0 < lam j
      · rw [planeSkew_comm_entry_pos hKtA hk (fun m hm ↦ by simp [vA, hm]) hi hj,
          planeSkew_comm_entry_pos hKtB hk (fun m hm ↦ by simp [vB, hm]) hj hi]; ring
      · simp [le_antisymm (not_lt.mp hj) (hlam0 j)]
    · simp [le_antisymm (not_lt.mp hi) (hlam0 i)]
  rw [htr_sum, show z * star z = (Complex.normSq z : ℂ) by rw [Complex.star_def, Complex.mul_conj],
    show (16 : ℂ) * (Complex.normSq z : ℂ) = ((16 * Complex.normSq z : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]

/-- Vanishing of the cross-term diagonal `(K̃_A Λ^{1/2} K̃_B + K̃_B Λ^{1/2} K̃_A)_{kk}.re = 0`
at any boundary coordinate `lam k = 0` of a local maximizer `(lam, UA, UB)`. -/
lemma cross_zero_at_boundary_of_local_max {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    {s : ℝ} {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j)
    (hlam1 : ∑ j : Fin N, lam j = 1) (hs_le : s ≤ shannonEntropyVec lam)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (hmax : ∀ᶠ p : (Fin N → ℝ) × Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ
      in nhds (lam, UA, UB),
      (∀ j : Fin N, 0 ≤ p.1 j) → ∑ j : Fin N, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
      schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) :
    ∀ k : Fin N, lam k = 0 →
      ((rotatedObs UA.1 KA * sqrtDiag lam * rotatedObs UB.1 KB +
        rotatedObs UB.1 KB * sqrtDiag lam * rotatedObs UA.1 KA) k k).re = 0 := by
  classical
  intro k hk
  set KtA := rotatedObs UA.1 KA; set KtB := rotatedObs UB.1 KB
  have hKtA := rotatedObs_isHermitian (U := UA.1) hKA
  have hKtB := rotatedObs_isHermitian (U := UB.1) hKB
  have hmax_UA : ∀ᶠ U : Matrix.unitaryGroup (Fin N) ℂ in nhds UA,
      schmidtEnergyObj KA KB lam U.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1 :=
    ((continuous_const.prodMk (continuous_id.prodMk
      continuous_const)).continuousAt.eventually hmax).mono fun _ h ↦ h hlam0 hlam1 hs_le
  have hmax_UB : ∀ᶠ U : Matrix.unitaryGroup (Fin N) ℂ in nhds UB,
      schmidtEnergyObj KA KB lam UA.1 U.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1 :=
    ((continuous_const.prodMk (continuous_const.prodMk
      continuous_id)).continuousAt.eventually hmax).mono fun _ h ↦ h hlam0 hlam1 hs_le
  have hcommA := (riemannianGradUA_eq_zero_iff_comm hKA hKB lam UA UB.1).mp
    (unitary_stationarity_of_local_max hKA hKB lam UA UB hmax_UA)
  have hcommB : (sqrtDiag lam * KtA * sqrtDiag lam) * KtB =
      KtB * (sqrtDiag lam * KtA * sqrtDiag lam) := by
    have hswap : ∀ (mu : Fin N → ℝ) (U1 U2 : Matrix (Fin N) (Fin N) ℂ),
        schmidtEnergyObj KA KB mu U1 U2 = schmidtEnergyObj KB KA mu U2 U1 := fun mu U1 U2 ↦ by
      simp only [schmidtEnergyObj_def, trace_sqrtDiag_rotatedObs_mul]
    exact (riemannianGradUA_eq_zero_iff_comm hKB hKA lam UB UA.1).mp
      (unitary_stationarity_of_local_max hKB hKA lam UB UA (by
        filter_upwards [hmax_UB] with U hU
        rwa [← hswap lam UA.1 U.1, ← hswap lam UA.1 UB.1]))
  obtain ⟨hMBk, hMBv⟩ := sqrtDiag_mulVec_col_eq_zero_of_comm KA KB UA.1 UB.1 hlam0 hk hcommA
  obtain ⟨hMAk, hMAv⟩ := sqrtDiag_mulVec_col_eq_zero_of_comm KB KA UB.1 UA.1 hlam0 hk hcommB
  have hlim_nonpos := cross_zero_cayley_lim_nonpos hKA hKB hlam0 hlam1 hs_le UA UB hmax k
    hMBk hMBv hMAk hMAv
  have htr_val := cross_zero_trace_eq_normSq hKtA hKtB hlam0 hk
  set z : ℂ := (KtB * sqrtDiag lam * KtA) k k
  have hz0 : z = 0 :=
    Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg z, htr_val ▸ hlim_nonpos])
  have hconj_diag : (KtA * sqrtDiag lam * KtB) k k = star z := by
    have hD : (sqrtDiag lam).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun j ↦ by simp)
    have hct : (KtB * sqrtDiag lam * KtA)ᴴ = KtA * sqrtDiag lam * KtB := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, hD.eq]
      dsimp only [KtA, KtB]; rw [hKtA.eq, hKtB.eq]
    simpa only [z, Matrix.conjTranspose_apply] using (congr_fun (congr_fun hct k) k).symm
  rw [Matrix.add_apply, hconj_diag, show (KtB * sqrtDiag lam * KtA) k k = z from rfl, hz0,
    star_zero, add_zero, Complex.zero_re]

private def threePerturb {N : ℕ} (lam : Fin N → ℝ) (k i₁ i₀ : Fin N) (a b c : ℝ)
    (j : Fin N) : ℝ :=
  lam j + (if j = k then a else 0) + (if j = i₁ then b else 0) + (if j = i₀ then c else 0)

private lemma sum_threePerturb_sub {N : ℕ} {lam : Fin N → ℝ}
    {k i₁ i₀ : Fin N} (hki₁ : k ≠ i₁) (hki₀ : k ≠ i₀) (a b c : ℝ)
    (hb_disj : i₁ = i₀ → b = 0)
    (hk : lam k = 0) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ j : Fin N, (f (threePerturb lam k i₁ i₀ a b c j) - f (lam j)) =
      f a + (if i₁ = i₀ then 0 else f (lam i₁ + b) - f (lam i₁)) +
        (f (lam i₀ + c) - f (lam i₀)) := by
  have hterm : ∀ j : Fin N, f (threePerturb lam k i₁ i₀ a b c j) - f (lam j) =
      (if j = k then f a else 0) +
      (if i₁ = i₀ then 0 else if j = i₁ then f (lam i₁ + b) - f (lam i₁) else 0) +
      (if j = i₀ then f (lam i₀ + c) - f (lam i₀) else 0) :=
    fun j ↦ by
      dsimp only [threePerturb]
      by_cases hjk : j = k
      · rw [hjk]; simp [hki₁, hki₀, hk, hf0]
      · by_cases hi10 : i₁ = i₀
        · rw [hi10, hb_disj hi10]
          by_cases hj0 : j = i₀
          · simp [hj0, hki₀.symm]
          · simp [hjk, hj0]
        · by_cases hj1 : j = i₁
          · rw [hj1]; simp [hi10, hki₁.symm]
          · by_cases hj0 : j = i₀
            · rw [hj0]; simp [hi10, hki₀.symm, Ne.symm hi10]
            · simp [hjk, hi10, hj1, hj0]
  simp_rw [hterm]
  by_cases hi10 : i₁ = i₀ <;> simp [hi10, Finset.sum_add_distrib, Finset.sum_ite_eq']

private lemma tendsto_quad_sum_div {N : ℕ} {lF : Filter ℝ} {k : Fin N}
    {Δu : ℝ → Fin N → ℝ} {q : ℝ → ℝ} (cM : Fin N → Fin N → ℝ)
    {dkk : ℝ} (hkk : Filter.Tendsto (fun ε ↦ Δu ε k * Δu ε k / q ε) lF (nhds dkk))
    (hk0 : Filter.Tendsto (fun ε ↦ Δu ε k) lF (nhds 0))
    (hother : ∀ i : Fin N, i ≠ k →
      Filter.Tendsto (fun ε ↦ Δu ε i) lF (nhds 0) ∧
      ∃ L : ℝ, Filter.Tendsto (fun ε ↦ Δu ε i / q ε) lF (nhds L)) :
    Filter.Tendsto
      (fun ε ↦ (∑ i : Fin N, ∑ j : Fin N, Δu ε i * Δu ε j * cM i j) / q ε)
      lF (nhds (dkk * cM k k)) := by
  have hterm : ∀ i j : Fin N,
      Filter.Tendsto (fun ε ↦ (Δu ε i * Δu ε j * cM i j) / q ε) lF
        (nhds (if i = k ∧ j = k then dkk * cM k k else 0)) := fun i j ↦ by
    by_cases hik : i = k
    · by_cases hjk : j = k
      · rw [hik, hjk]; simp only [and_self, ↓reduceIte]
        exact (hkk.mul_const (cM k k)).congr' (Filter.Eventually.of_forall fun ε ↦ by ring)
      · rw [hik]; simp only [hjk, and_false, ↓reduceIte]
        obtain ⟨_, L, hL⟩ := hother j hjk
        simpa only [zero_mul] using
          ((hk0.mul hL).mul_const (cM k j)).congr' (Filter.Eventually.of_forall fun ε ↦ by ring)
    · simp only [hik, false_and, ↓reduceIte]
      obtain ⟨_, L, hL⟩ := hother i hik
      have hj0 : Filter.Tendsto (fun ε ↦ Δu ε j) lF (nhds 0) :=
        if hjk : j = k then hjk ▸ hk0 else (hother j hjk).1
      simpa only [mul_zero, zero_mul] using
        ((hL.mul hj0).mul_const (cM i j)).congr' (Filter.Eventually.of_forall fun ε ↦ by ring)
  have hsum := tendsto_finset_sum_of_tendsto Finset.univ _ _ fun i _ ↦
    tendsto_finset_sum_of_tendsto Finset.univ _ _ fun j _ ↦ hterm i j
  rw [show (∑ i : Fin N, ∑ j : Fin N, if i = k ∧ j = k then dkk * cM k k else 0) =
      dkk * cM k k by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'] at hsum
  refine hsum.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_div _ _ _).symm

private lemma boundary_perturbation_le_zero {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} {s : ℝ} {lam : Fin N → ℝ}
    (hlam1 : ∑ j : Fin N, lam j = 1) (hs_le : s ≤ shannonEntropyVec lam)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    {k i₁ i₀ : Fin N} (hk : lam k = 0) (hki₁ : k ≠ i₁) (hki₀ : k ≠ i₀)
    (hcross : ((rotatedObs UA.1 KA * sqrtDiag lam * rotatedObs UB.1 KB +
      rotatedObs UB.1 KB * sqrtDiag lam * rotatedObs UA.1 KA) k k).re = 0)
    (hmax_lam : ∀ᶠ mu : Fin N → ℝ in nhds lam,
      (∀ j : Fin N, 0 ≤ mu j) → ∑ j : Fin N, mu j = 1 → s ≤ shannonEntropyVec mu →
      schmidtEnergyObj KA KB mu UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1)
    {b c q : ℝ → ℝ} (hb_disj : i₁ = i₀ → ∀ ε : ℝ, b ε = 0)
    (hsum0 : ∀ ε : ℝ, ε + b ε + c ε = 0)
    (hε_pos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε)
    (hq_pos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < q ε)
    (ha0 : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hb0 : Filter.Tendsto b (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hc0 : Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hnn : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ j : Fin N, 0 ≤ threePerturb lam k i₁ i₀ ε (b ε) (c ε) j)
    (hent : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      shannonEntropyVec lam ≤ shannonEntropyVec (threePerturb lam k i₁ i₀ ε (b ε) (c ε)))
    {dkk L₁ L₀ : ℝ} (hL₁_disj : i₁ = i₀ → L₁ = 0)
    (hkk : Filter.Tendsto (fun ε : ℝ ↦ ε / q ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds dkk))
    (hΔ1 : i₁ ≠ i₀ → Filter.Tendsto (fun ε : ℝ ↦
      (Real.sqrt (threePerturb lam k i₁ i₀ ε (b ε) (c ε) i₁) - Real.sqrt (lam i₁)) / q ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L₁))
    (hΔ0 : Filter.Tendsto (fun ε : ℝ ↦
      (Real.sqrt (threePerturb lam k i₁ i₀ ε (b ε) (c ε) i₀) - Real.sqrt (lam i₀)) / q ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L₀)) :
    let cM : Fin N → Fin N → ℝ := fun i j ↦ (rotatedObs UA.1 KA i j * rotatedObs UB.1 KB j i).re
    let R := fun i : Fin N ↦ ∑ j : Fin N, Real.sqrt (lam j) * (cM i j + cM j i)
    L₁ * R i₁ + L₀ * R i₀ + dkk * cM k k ≤ 0 := by
  intro cM R
  let lF := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let lam' : ℝ → Fin N → ℝ := fun ε ↦ threePerturb lam k i₁ i₀ ε (b ε) (c ε)
  have hlam'_t : Filter.Tendsto lam' lF (nhds lam) := by
    rw [tendsto_pi_nhds]; intro j
    have hz : ∀ (p : Fin N) (f : ℝ → ℝ), Filter.Tendsto f lF (nhds 0) →
        Filter.Tendsto (fun ε : ℝ ↦ if j = p then f ε else 0) lF (nhds 0) := fun p f hf ↦ by
      by_cases hp : j = p
      · simpa [hp] using hf
      · simp [hp]
    simpa only [lam', threePerturb, add_zero] using
      (((tendsto_const_nhds (x := lam j)).add (hz k _ ha0)).add (hz i₁ _ hb0)).add (hz i₀ _ hc0)
  have hlam'_sum : ∀ ε : ℝ, ∑ j : Fin N, lam' ε j = 1 := fun ε ↦ by
    simp [lam', threePerturb, Finset.sum_add_distrib, hlam1]
    linarith [hsum0 ε]
  let Δu : ℝ → Fin N → ℝ := fun ε i ↦ Real.sqrt (lam' ε i) - Real.sqrt (lam i)
  have hΔu_zero : ∀ j : Fin N, Filter.Tendsto (fun ε : ℝ ↦ Δu ε j) lF (nhds 0) := fun j ↦ by
    simpa only [Function.comp_def, Δu, sub_self] using
      ((Real.continuous_sqrt.tendsto (lam j)).comp ((tendsto_pi_nhds.mp hlam'_t) j)).sub
        (tendsto_const_nhds (x := Real.sqrt (lam j)))
  have hkk_sq : Filter.Tendsto (fun ε : ℝ ↦ Δu ε k * Δu ε k / q ε) lF (nhds dkk) := by
    refine hkk.congr' ?_
    filter_upwards [hε_pos] with ε hε
    simp only [Δu, lam', threePerturb, hki₁, hki₀, ↓reduceIte, hk, add_zero, zero_add,
      Real.sqrt_zero, sub_zero]
    rw [Real.mul_self_sqrt hε.le]
  have hsq_lim := tendsto_quad_sum_div cM hkk_sq (hΔu_zero k) fun i hik ↦
    ⟨hΔu_zero i, if h0 : i = i₀ then ⟨L₀, h0 ▸ hΔ0⟩
      else if h1 : i = i₁ then ⟨L₁, h1 ▸ hΔ1 (fun h ↦ h0 (h1.trans h))⟩
      else ⟨0, by
        simp_rw [show ∀ ε : ℝ, Δu ε i / q ε = 0 from fun ε ↦ by
          simp [Δu, lam', threePerturb, hik, h1, h0]]
        exact tendsto_const_nhds⟩⟩
  have hRk0 : R k = 0 := by dsimp only [R, cM]; rw [← cross_term_eq_sum_sqrt, hcross]
  have hlin_lim : Filter.Tendsto
      (fun ε : ℝ ↦ (∑ i : Fin N, Δu ε i * R i) / q ε) lF (nhds (L₁ * R i₁ + L₀ * R i₀)) := by
    have hlim' : Filter.Tendsto
        (fun ε : ℝ ↦ (if i₁ = i₀ then 0 else (Δu ε i₁ / q ε) * R i₁) + (Δu ε i₀ / q ε) * R i₀)
        lF (nhds (L₁ * R i₁ + L₀ * R i₀)) := by
      by_cases hi10 : i₁ = i₀
      · simp only [hi10, ↓reduceIte, zero_add, hL₁_disj hi10, zero_mul]
        exact hΔ0.mul_const (R i₀)
      · simp only [hi10, ↓reduceIte]
        exact ((hΔ1 hi10).mul_const (R i₁)).add (hΔ0.mul_const (R i₀))
    refine hlim'.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    have ht : ∀ i : Fin N, Δu ε i * R i =
        (if i₁ = i₀ then 0 else if i = i₁ then Δu ε i₁ * R i₁ else 0) +
        (if i = i₀ then Δu ε i₀ * R i₀ else 0) := fun i ↦ by
      by_cases hik : i = k
      · simp [hik, hki₁, hki₀, hRk0]
      · by_cases hi10 : i₁ = i₀
        · subst hi10; by_cases hi0 : i = i₁
          · simp [hi0]
          · simp [hi0, show Δu ε i = 0 by simp [Δu, lam', threePerturb, hik, hi0, hb_disj rfl]]
        · by_cases hi0 : i = i₀
          · simp [hi0, Ne.symm hi10]
          · by_cases hi1 : i = i₁
            · simp [hi1, hi10]
            · simp [hi10, hi0, hi1, show Δu ε i = 0 by simp [Δu, lam', threePerturb, hik, hi0, hi1]]
    dsimp only
    rw [Finset.sum_congr rfl fun i _ ↦ ht i]
    by_cases hi10 : i₁ = i₀ <;>
      simp [hi10, Finset.sum_add_distrib, Finset.sum_ite_eq'] <;> ring
  have hobj_lim : Filter.Tendsto (fun ε : ℝ ↦ (schmidtEnergyObj KA KB (lam' ε) UA.1 UB.1 -
      schmidtEnergyObj KA KB lam UA.1 UB.1) / q ε) lF (nhds (L₁ * R i₁ + L₀ * R i₀ +
        dkk * cM k k)) :=
    (hlin_lim.add hsq_lim).congr' (Filter.Eventually.of_forall fun ε ↦ by
      dsimp only; rw [schmidtEnergyObj_sub_eq, add_div])
  refine le_of_tendsto hobj_lim ?_
  filter_upwards [hq_pos, hnn, hent, hlam'_t.eventually hmax_lam] with ε hq hnn' hent' hmax
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax hnn' (hlam'_sum ε) (hs_le.trans hent'))) hq.le

private lemma nonneg_sub_of_div_pos {a b q : ℝ} (hq : 0 < q) (hdiv : 0 < (b - a) / q) :
    a ≤ b := by
  have h1 : 0 < b - a := by simpa [div_mul_cancel₀ _ hq.ne'] using mul_pos hdiv hq
  linarith

/-- If a local maximizer `(lam, UA, UB)` saturates the entropy constraint `s = H(lam)`, has a
boundary coordinate `lam k = 0` with vanishing cross-term diagonal, and satisfies `(ST-λ)` at two
distinct positive weights `0 < lam i₀ < lam i₁`, then the entropy multiplier `xi` must vanish. -/
lemma boundary_xi_zero_of_local_max {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} {s : ℝ} {lam : Fin N → ℝ}
    (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (hs_eq : s = shannonEntropyVec lam)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    {k i₀ i₁ : Fin N} (hk : lam k = 0) (hi₀ : 0 < lam i₀) (hi₀₁ : lam i₀ < lam i₁)
    {xi : ℝ} (hxi0 : 0 ≤ xi)
    (hstat_diff : euclidGradLambda KA KB lam UA.1 UB.1 i₁ -
      euclidGradLambda KA KB lam UA.1 UB.1 i₀ = xi * (Real.log (lam i₁) - Real.log (lam i₀)))
    (hcross : ((rotatedObs UA.1 KA * sqrtDiag lam * rotatedObs UB.1 KB +
      rotatedObs UB.1 KB * sqrtDiag lam * rotatedObs UA.1 KA) k k).re = 0)
    (hmax_lam : ∀ᶠ mu : Fin N → ℝ in nhds lam,
      (∀ j : Fin N, 0 ≤ mu j) → ∑ j : Fin N, mu j = 1 → s ≤ shannonEntropyVec mu →
      schmidtEnergyObj KA KB mu UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) :
    xi = 0 := by
  have hi₁ : 0 < lam i₁ := lt_trans hi₀ hi₀₁
  have hki₀ : k ≠ i₀ := fun h ↦ by linarith [h ▸ hk]
  have hki₁ : k ≠ i₁ := fun h ↦ by linarith [h ▸ hk]
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by linarith [h ▸ hi₀₁]
  set dlog : ℝ := Real.log (lam i₁) - Real.log (lam i₀)
  have hdlog_pos : 0 < dlog := sub_pos.mpr (Real.log_lt_log hi₀ hi₀₁)
  let lF := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let L : ℝ → ℝ := fun ε ↦ ε * Real.log (1 / ε)
  let b : ℝ → ℝ := fun ε ↦ L ε / (2 * dlog)
  let c : ℝ → ℝ := fun ε ↦ -(b ε + ε)
  have hLog_top : Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) lF Filter.atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hid0 : Filter.Tendsto (fun ε : ℝ ↦ ε) lF (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL0 : Filter.Tendsto L lF (nhds 0) := by
    simpa only [Real.negMulLog_zero] using
      ((Real.continuous_negMulLog.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
        (Filter.Eventually.of_forall fun ε ↦ by
          simp only [L, Real.negMulLog_def, one_div, Real.log_inv, mul_neg, neg_mul])
  have hε_pos : ∀ᶠ ε : ℝ in lF, 0 < ε := self_mem_nhdsWithin
  have hLog_pos : ∀ᶠ ε : ℝ in lF, 0 < Real.log (1 / ε) := hLog_top.eventually_gt_atTop 0
  have hL_pos : ∀ᶠ ε : ℝ in lF, 0 < L ε := by
    filter_upwards [hε_pos, hLog_pos] with ε hε hlog; exact mul_pos hε hlog
  have hb0 : Filter.Tendsto b lF (nhds 0) := by
    simpa only [b, zero_div] using hL0.div_const (2 * dlog)
  have hb_pos : ∀ᶠ ε : ℝ in lF, 0 < b ε := by
    filter_upwards [hL_pos] with ε hL; exact div_pos hL (by positivity)
  have hc0 : Filter.Tendsto c lF (nhds 0) := by
    simpa only [c, add_zero, neg_zero] using (hb0.add hid0).neg
  have hc_ne : ∀ᶠ ε : ℝ in lF, c ε ≠ 0 := by
    filter_upwards [hε_pos, hb_pos] with ε hε hb; dsimp only [c]; linarith
  have he_div_L : Filter.Tendsto (fun ε : ℝ ↦ ε / L ε) lF (nhds 0) := by
    refine (tendsto_inv_atTop_zero.comp hLog_top).congr' ?_
    filter_upwards [hε_pos, hLog_pos] with ε hε hlog
    dsimp only [Function.comp_def, L]; field_simp [hε.ne', hlog.ne']
  have hb_div_L : Filter.Tendsto (fun ε : ℝ ↦ b ε / L ε) lF (nhds (1 / (2 * dlog))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL_pos] with ε hL; dsimp only [b]; field_simp [hL.ne', hdlog_pos.ne']
  have hc_div_L : Filter.Tendsto (fun ε : ℝ ↦ c ε / L ε) lF (nhds (-(1 / (2 * dlog)))) := by
    simpa only [add_zero] using ((hb_div_L.add he_div_L).neg).congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [c]; ring)
  have hnn : ∀ᶠ ε : ℝ in lF, ∀ j : Fin N, 0 ≤ threePerturb lam k i₁ i₀ ε (b ε) (c ε) j := by
    filter_upwards [hε_pos, hb_pos, hc0.eventually (eventually_gt_nhds (by linarith : -lam i₀ < 0))]
      with ε hε hb hc j
    dsimp only [threePerturb]
    by_cases hjk : j = k
    · subst hjk; simp [hki₁, hki₀, hk, hε.le]
    · by_cases hj1 : j = i₁
      · subst hj1; simp [hi₁₀, hki₁.symm]; linarith
      · by_cases hj0 : j = i₀
        · subst hj0; simp [Ne.symm hi₁₀, hki₀.symm]; linarith
        · simp [hjk, hj1, hj0, hlam0 j]
  have hent : ∀ᶠ ε : ℝ in lF,
      shannonEntropyVec lam ≤ shannonEntropyVec (threePerturb lam k i₁ i₀ ε (b ε) (c ε)) := by
    have hd1 := tendsto_sub_div_of_hasDerivAt (Real.hasDerivAt_negMulLog hi₁.ne') hb0
      (by filter_upwards [hb_pos] with ε hb; exact hb.ne') hb_div_L
    have hd0 := tendsto_sub_div_of_hasDerivAt (Real.hasDerivAt_negMulLog hi₀.ne') hc0 hc_ne hc_div_L
    have hdiv : Filter.Tendsto (fun ε : ℝ ↦ (shannonEntropyVec
        (threePerturb lam k i₁ i₀ ε (b ε) (c ε)) -
          shannonEntropyVec lam) / L ε) lF (nhds (1 / 2)) := by
      have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add (hd1.add hd0)
      have hdne : Real.log (lam i₁) - Real.log (lam i₀) ≠ 0 := hdlog_pos.ne'
      rw [show 1 + ((-Real.log (lam i₁) - 1) * (1 / (2 * dlog)) +
          (-Real.log (lam i₀) - 1) * (-(1 / (2 * dlog)))) = 1 / 2 by
        dsimp only [dlog]; field_simp [hdne]; ring] at hsum
      refine hsum.congr' ?_
      filter_upwards [hL_pos] with ε hL
      have hsub := sum_threePerturb_sub hki₁ hki₀ ε (b ε) (c ε) (fun h ↦ absurd h hi₁₀) hk
        Real.negMulLog Real.negMulLog_zero
      simp only [Finset.sum_sub_distrib, ← shannonEntropyVec_def, hi₁₀, ↓reduceIte] at hsub
      rw [hsub, add_div, add_div, add_assoc, show Real.negMulLog ε / L ε = 1 by
        rw [show Real.negMulLog ε = L ε by
          simp only [L, Real.negMulLog_def, one_div, Real.log_inv]; ring, div_self hL.ne']]
    filter_upwards [hL_pos, hdiv.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with ε hL hpos
    exact nonneg_sub_of_div_pos hL hpos
  have hΔ1 : Filter.Tendsto (fun ε : ℝ ↦
      (Real.sqrt (threePerturb lam k i₁ i₀ ε (b ε) (c ε) i₁) - Real.sqrt (lam i₁)) / L ε)
      lF (nhds ((1 / (2 * Real.sqrt (lam i₁))) * (1 / (2 * dlog)))) :=
    (tendsto_sub_div_of_hasDerivAt (Real.hasDerivAt_sqrt hi₁.ne') hb0
      (by filter_upwards [hb_pos] with ε hb; exact hb.ne') hb_div_L).congr'
      (Filter.Eventually.of_forall fun ε ↦ by simp [threePerturb, hki₁.symm, hi₁₀])
  have hΔ0 : Filter.Tendsto (fun ε : ℝ ↦
      (Real.sqrt (threePerturb lam k i₁ i₀ ε (b ε) (c ε) i₀) - Real.sqrt (lam i₀)) / L ε)
      lF (nhds ((1 / (2 * Real.sqrt (lam i₀))) * (-(1 / (2 * dlog))))) :=
    (tendsto_sub_div_of_hasDerivAt (Real.hasDerivAt_sqrt hi₀.ne') hc0 hc_ne hc_div_L).congr'
      (Filter.Eventually.of_forall fun ε ↦ by simp [threePerturb, hki₀.symm, hi₁₀.symm])
  have hle := boundary_perturbation_le_zero hlam1 hs_eq.le UA UB hk hki₁ hki₀ hcross hmax_lam
    (fun h ↦ absurd h hi₁₀) (fun ε ↦ by dsimp only [c]; ring) hε_pos hL_pos hid0 hb0 hc0 hnn hent
    (fun h ↦ absurd h hi₁₀) he_div_L (fun _ ↦ hΔ1) hΔ0
  dsimp only at hle
  rw [zero_mul, add_zero,
    show (1 / (2 * Real.sqrt (lam i₁))) * (1 / (2 * dlog)) *
      ∑ j, Real.sqrt (lam j) * ((rotatedObs UA.1 KA i₁ j * rotatedObs UB.1 KB j i₁).re +
        (rotatedObs UA.1 KA j i₁ * rotatedObs UB.1 KB i₁ j).re) =
      euclidGradLambda KA KB lam UA.1 UB.1 i₁ / (2 * dlog) by
      rw [euclidGradLambda_eq_sum_sqrt]; ring,
    show (1 / (2 * Real.sqrt (lam i₀))) * (-(1 / (2 * dlog))) *
      ∑ j, Real.sqrt (lam j) * ((rotatedObs UA.1 KA i₀ j * rotatedObs UB.1 KB j i₀).re +
        (rotatedObs UA.1 KA j i₀ * rotatedObs UB.1 KB i₀ j).re) =
      -(euclidGradLambda KA KB lam UA.1 UB.1 i₀ / (2 * dlog)) by
      rw [euclidGradLambda_eq_sum_sqrt]; ring,
    ← sub_eq_add_neg, ← sub_div, hstat_diff,
    show xi * dlog / (2 * dlog) = xi / 2 by field_simp [hdlog_pos.ne']] at hle
  linarith

/-- Boundary stationarity inequality at `lam k = 0`: if `(lam, UA, UB)` is a local maximizer and
the cross-term diagonal vanishes at `k`, then `(K̃_A k k * K̃_B k k).re ≤ euclidGradLambda ... i₀`
for every positive coordinate `0 < lam i₀`. -/
lemma boundary_diag_le_of_local_max {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} {s : ℝ} {lam : Fin N → ℝ}
    (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (hs_le : s ≤ shannonEntropyVec lam)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    {k i₀ : Fin N} (hk : lam k = 0) (hi₀ : 0 < lam i₀)
    (hcross : ((rotatedObs UA.1 KA * sqrtDiag lam * rotatedObs UB.1 KB +
      rotatedObs UB.1 KB * sqrtDiag lam * rotatedObs UA.1 KA) k k).re = 0)
    (hmax_lam : ∀ᶠ mu : Fin N → ℝ in nhds lam,
      (∀ j : Fin N, 0 ≤ mu j) → ∑ j : Fin N, mu j = 1 → s ≤ shannonEntropyVec mu →
      schmidtEnergyObj KA KB mu UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) :
    (rotatedObs UA.1 KA k k * rotatedObs UB.1 KB k k).re ≤
      euclidGradLambda KA KB lam UA.1 UB.1 i₀ := by
  have hki₀ : k ≠ i₀ := fun h ↦ by linarith [h ▸ hk]
  let lF := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hε_pos : ∀ᶠ ε : ℝ in lF, 0 < ε := self_mem_nhdsWithin
  have hid0 : Filter.Tendsto (fun ε : ℝ ↦ ε) lF (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hneg0 : Filter.Tendsto (fun ε : ℝ ↦ -ε) lF (nhds 0) := by
    simpa only [neg_zero] using hid0.neg
  have hneg_ne : ∀ᶠ ε : ℝ in lF, -ε ≠ 0 := hε_pos.mono fun _ h ↦ (neg_lt_zero.mpr h).ne
  have hneg_div : Filter.Tendsto (fun ε : ℝ ↦ -ε / ε) lF (nhds (-1)) :=
    (tendsto_const_nhds (x := (-1 : ℝ))).congr' (hε_pos.mono fun ε h ↦ by field_simp [h.ne'])
  have hnn : ∀ᶠ ε : ℝ in lF, ∀ j : Fin N, 0 ≤ threePerturb lam k i₀ i₀ ε 0 (-ε) j := by
    filter_upwards [hε_pos, hneg0.eventually (eventually_gt_nhds (by linarith : -lam i₀ < 0))]
      with ε hε hc j
    dsimp only [threePerturb]
    by_cases hjk : j = k
    · subst hjk; simp [hki₀, hk, hε.le]
    · by_cases hj0 : j = i₀
      · subst hj0; simp [hjk]; linarith
      · simp [hjk, hj0, hlam0 j]
  have hent : ∀ᶠ ε : ℝ in lF,
      shannonEntropyVec lam ≤ shannonEntropyVec (threePerturb lam k i₀ i₀ ε 0 (-ε)) := by
    have hLog_top : Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) lF Filter.atTop := by
      simpa only [Function.comp_def, one_div] using
        Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    have hd0 := tendsto_sub_div_of_hasDerivAt (Real.hasDerivAt_negMulLog hi₀.ne')
      hneg0 hneg_ne hneg_div
    have hdiv : Filter.Tendsto (fun ε : ℝ ↦ (shannonEntropyVec
        (threePerturb lam k i₀ i₀ ε 0 (-ε)) - shannonEntropyVec lam) / ε) lF Filter.atTop := by
      refine (hLog_top.atTop_add hd0).congr' ?_
      filter_upwards [hε_pos] with ε hε
      have hsub := sum_threePerturb_sub hki₀ hki₀ ε 0 (-ε) (fun _ ↦ rfl) hk Real.negMulLog
        Real.negMulLog_zero
      simp only [Finset.sum_sub_distrib, ← shannonEntropyVec_def, ↓reduceIte, add_zero] at hsub
      rw [hsub, add_div, show Real.negMulLog ε / ε = Real.log (1 / ε) by
        simp only [Real.negMulLog_def, one_div, Real.log_inv]; field_simp [hε.ne']]
    filter_upwards [hε_pos, hdiv.eventually_gt_atTop 0] with ε hε hpos
    exact nonneg_sub_of_div_pos hε hpos
  have hΔ0 : Filter.Tendsto (fun ε : ℝ ↦
      (Real.sqrt (threePerturb lam k i₀ i₀ ε 0 (-ε) i₀) - Real.sqrt (lam i₀)) / ε)
      lF (nhds (-(1 / (2 * Real.sqrt (lam i₀))))) := by
    simpa only [mul_neg_one] using
      (tendsto_sub_div_of_hasDerivAt (Real.hasDerivAt_sqrt hi₀.ne') hneg0 hneg_ne hneg_div).congr'
        (Filter.Eventually.of_forall fun ε ↦ by simp [threePerturb, hki₀.symm])
  have hle := boundary_perturbation_le_zero hlam1 hs_le UA UB hk hki₀ hki₀ hcross hmax_lam
    (fun _ _ ↦ rfl) (fun ε ↦ by ring) hε_pos hε_pos hid0 tendsto_const_nhds hneg0 hnn hent
    (fun _ ↦ rfl) ((tendsto_const_nhds (x := (1 : ℝ))).congr'
      (hε_pos.mono fun _ h ↦ (div_self h.ne').symm)) (fun h ↦ absurd rfl h) hΔ0
  dsimp only at hle
  rw [zero_mul, zero_add, one_mul, show -(1 / (2 * Real.sqrt (lam i₀))) *
      ∑ j, Real.sqrt (lam j) * ((rotatedObs UA.1 KA i₀ j * rotatedObs UB.1 KB j i₀).re +
        (rotatedObs UA.1 KA j i₀ * rotatedObs UB.1 KB i₀ j).re) =
      -euclidGradLambda KA KB lam UA.1 UB.1 i₀ by
    rw [euclidGradLambda_eq_sum_sqrt]; ring] at hle
  linarith

end Papers.arxiv_2601_19126
