module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22670.Algorithm

/-!
# Lyapunov Potential and Repaired Convergence Lemmas 1–4 for RPP

Step-difference sequence `wSeq`, condition ratio `condKappa`, repaired privacy-noise and step-size
coefficients (`coeffD1`, `coeffQ`, `coeffMuE`, `coeffD2`), Lyapunov potential `potentialSeq`,
all-step first-order optimality and dual-difference identities, and repaired forms of Lemmas 1–4
for *Robust Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy
Protection* (`arXiv:2602.22670v1`), formalized under standard Lean axioms.

## Main declarations

* **Coefficients & Lyapunov potential**: `wSeq`, `wSeq_succ`, `condKappa`, `condKappa_nonneg`,
  `coeffD1`, `coeffD1_nonneg`, `coeffQ`, `coeffQ_pos_of_abs_lt`, `coeffMuE`,
  `coeffMuE_nonneg_of_abs_lt`, `coeffD2`, `coeffD2_pos`, `potentialSeq`.
* **First-order optimality & dual difference**: `RppIter.firstOrder_opt_of_init`,
  `RppIter.dual_diff_identity`.
* **Repaired convergence lemmas**: `repaired_lemma1`, `repaired_lemma1_of_hasLipschitzGrad`,
  `augLag_succ_sub_le`, `repaired_lemma2`, `repaired_lemma3`, `repaired_lemma3_nonpos`,
  `repaired_lemma4_ge_optVal`, `repaired_lemma4_init_wNorm_G`, `repaired_lemma4_init_norm_sq`,
  `repaired_lemma4`.

## Source correspondence

Corresponds to `root.tex`, Section 4 and Appendix A–D:
* Second-order increment (19) and Lemma 1 (20): `wSeq`, `condKappa`, `coeffD1`,
  `RppIter.firstOrder_opt_of_init`, `RppIter.dual_diff_identity`, `repaired_lemma1`.
* Augmented Lagrangian one-step descent (Lemma 2): `coeffQ`, `coeffMuE`, `augLag_succ_sub_le`,
  `repaired_lemma2`.
* Potential sequence (21) and monotone descent (Lemma 3, (22)–(24)): `coeffD2`, `potentialSeq`,
  `repaired_lemma3`, `repaired_lemma3_nonpos`.
* Lower boundedness and initial energy bound (Lemma 4): `repaired_lemma4`.

## Formalization Notes

* Lemma 1–3 omit the initialization relation `L d^0 = L (d̂^0 + η x^0)` at `k = 0` and hold for
  `k ≥ 1` rather than `k = 0` (`x^0 - x^{-1}` is uncoupled unless `k ≥ 1` or `η = 0`, `r^0 = 0`,
  `e^0 = 0`). Moreover, the factor `(2 + η)` in `P^{k+1}` fails when `η < 0`, so `potentialSeq`
  uses `(2 + max η 0)` together with exact cancellation `(1 + η/2) - η/2 = 1`.
* Lemma 2 and Lemma 3 misapply Young's inequality to `-⟨ρ L e^k, x^{k+1} - x^k⟩` without keeping a
  strict margin `q = 1/2 - |η| > 0` and `μ_e = σ_e^2 / q` (and mix `σ_r` and `2 σ_r` between (21)
  and (22)). Using `coeffQ` and `coeffMuE` yields repaired bounds valid for all `σ_e, σ_r ≥ 0`.
* Lemma 4's proof assumes `f̃(x) ≥ f^*` for non-consensus vectors `x`; the repaired proof invokes
  `M̄`-smoothness around the consensus mean and `RppAlg1.firstOrder_opt` to cancel `d̂^{m+1}` and
  establish `optVal f ≤ potentialSeq ... k` for all `k ≥ 0`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. Step-Difference Sequence, Parameters, and Lyapunov Potential -/

section Definitions

/-- Second-order primal increment `w^{k+1} = (x^{k+1} - x^k) - (x^k - x^{k-1})`. -/
def wSeq {N d : ℕ} (x : ℕ → AgentVec N d) (k : ℕ) : AgentVec N d :=
  (x (k + 1) - x k) - (x k - x (k - 1))

theorem wSeq_def {N d : ℕ} (x : ℕ → AgentVec N d) (k : ℕ) :
    wSeq x k = (x (k + 1) - x k) - (x k - x (k - 1)) := rfl

@[simp, grind =] theorem wSeq_succ {N d : ℕ} (x : ℕ → AgentVec N d) (k : ℕ) :
    wSeq x (k + 1) = (x (k + 2) - x (k + 1)) - (x (k + 1) - x k) := rfl

/-- Spectral condition ratio `κ = λ_max(B) / (ρ * λ_{N-1}(P))`. -/
noncomputable def condKappa {N : ℕ} [NeZero N] {P Bmat : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hN : 2 ≤ N) (hB : Bmat.IsHermitian) (ρ : ℝ) : ℝ :=
  Matrix.largestEigenvalue hB / (ρ * Matrix.secondSmallestEigenvalue hP (by simpa using hN))

theorem condKappa_def {N : ℕ} [NeZero N] {P Bmat : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hN : 2 ≤ N) (hB : Bmat.IsHermitian) (ρ : ℝ) :
    condKappa hP hN hB ρ =
      Matrix.largestEigenvalue hB /
        (ρ * Matrix.secondSmallestEigenvalue hP (by simpa using hN)) := rfl

theorem condKappa_nonneg {N : ℕ} [NeZero N] {P Bmat : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hN : 2 ≤ N) (hB : Bmat.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ condKappa hP.isHermitian hN hB.isHermitian ρ := by
  have hBmax : 0 ≤ Matrix.largestEigenvalue hB.isHermitian := by
    rw [largestEigenvalue_eq_maxEigenvalue]
    exact (hB.eigenvalues_nonneg 0).trans (hB.isHermitian.eigenvalues_le_maxEigenvalue 0)
  have hP2 : 0 < Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
      (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  exact div_nonneg hBmax (mul_pos hρ hP2).le

/-- Privacy-and-momentum constant `d_1 = Mbar^2 + ρ^2 (η^2 + σ_e^2) + σ_r^2`. -/
def coeffD1 (Mbar ρ η σe σr : ℝ) : ℝ :=
  Mbar ^ 2 + ρ ^ 2 * (η ^ 2 + σe ^ 2) + σr ^ 2

theorem coeffD1_def (Mbar ρ η σe σr : ℝ) :
    coeffD1 Mbar ρ η σe σr = Mbar ^ 2 + ρ ^ 2 * (η ^ 2 + σe ^ 2) + σr ^ 2 := rfl

@[simp] theorem coeffD1_nonneg (Mbar ρ η σe σr : ℝ) :
    0 ≤ coeffD1 Mbar ρ η σe σr := by
  dsimp only [coeffD1]
  positivity

/-- Coercivity margin `q(η) = 1 / 2 - |η|` used in the repaired privacy-noise bound. -/
noncomputable def coeffQ (η : ℝ) : ℝ :=
  1 / 2 - |η|

theorem coeffQ_def (η : ℝ) : coeffQ η = 1 / 2 - |η| := rfl

theorem coeffQ_pos_of_abs_lt {η : ℝ} (hη : |η| < 1 / 2) : 0 < coeffQ η := by
  dsimp only [coeffQ]
  linarith

/-- Repaired privacy-noise multiplier `μ_e = σ_e^2 / q(η)` without dividing by `σ_e`. -/
noncomputable def coeffMuE (η σe : ℝ) : ℝ :=
  σe ^ 2 / coeffQ η

theorem coeffMuE_def (η σe : ℝ) : coeffMuE η σe = σe ^ 2 / coeffQ η := rfl

theorem coeffMuE_nonneg_of_abs_lt {η : ℝ} (hη : |η| < 1 / 2) (σe : ℝ) :
    0 ≤ coeffMuE η σe :=
  div_nonneg (sq_nonneg σe) (coeffQ_pos_of_abs_lt hη).le

/-- Repaired spectral threshold `d_2 = λ_{N-1}(P) / (6 (2 + max η 0))`. -/
noncomputable def coeffD2 {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hN : 2 ≤ N) (η : ℝ) : ℝ :=
  Matrix.secondSmallestEigenvalue hP (by simpa using hN) / (6 * (2 + max η 0))

theorem coeffD2_def {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hN : 2 ≤ N) (η : ℝ) :
    coeffD2 hP hN η =
      Matrix.secondSmallestEigenvalue hP (by simpa using hN) / (6 * (2 + max η 0)) := rfl

theorem coeffD2_pos {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hN : 2 ≤ N) (η : ℝ) :
    0 < coeffD2 hP.isHermitian hN η := by
  have : NeZero N := ⟨by omega⟩
  have hP2 : 0 < Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
      (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hden : 0 < 6 * (2 + max η 0) := by
    have hmax : 0 ≤ max η 0 := le_max_right η 0
    linarith
  exact div_pos hP2 hden

/-- Repaired Lyapunov potential `P^{k+1}` along the RPP iterate sequence. -/
noncomputable def potentialSeq {N d : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hN : 2 ≤ N)
    (hB : Bmat.IsHermitian) (Mbar ρ η σe σr c : ℝ)
    (x dvar : ℕ → AgentVec N d) (k : ℕ) : ℝ :=
  augLag f P ρ (x (k + 1)) (dvar (k + 1)) +
    (5 / 2 * (2 + max η 0) * coeffD1 Mbar ρ η σe σr * condKappa hP hN hB ρ) *
      wNorm Bmat⁻¹ (x (k + 1) - x k) +
    (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖x (k + 1) - x k‖ ^ 2 +
    (c / 2) * (ρ * wNorm P (x (k + 1)) + wNorm Bmat (x (k + 1) - x k) +
      (Mbar + σr + coeffMuE η σe * ρ) * ‖x (k + 1) - x k‖ ^ 2 +
      |η| * ρ * wNorm P (x (k + 1) - x k)) -
    (η * ρ / 2) * wNorm P (x (k + 1))

theorem potentialSeq_def {N d : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hN : 2 ≤ N)
    (hB : Bmat.IsHermitian) (Mbar ρ η σe σr c : ℝ)
    (x dvar : ℕ → AgentVec N d) (k : ℕ) :
    potentialSeq f hP hN hB Mbar ρ η σe σr c x dvar k =
      augLag f P ρ (x (k + 1)) (dvar (k + 1)) +
        (5 / 2 * (2 + max η 0) * coeffD1 Mbar ρ η σe σr * condKappa hP hN hB ρ) *
          wNorm Bmat⁻¹ (x (k + 1) - x k) +
        (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖x (k + 1) - x k‖ ^ 2 +
        (c / 2) * (ρ * wNorm P (x (k + 1)) + wNorm Bmat (x (k + 1) - x k) +
          (Mbar + σr + coeffMuE η σe * ρ) * ‖x (k + 1) - x k‖ ^ 2 +
          |η| * ρ * wNorm P (x (k + 1) - x k)) -
        (η * ρ / 2) * wNorm P (x (k + 1)) := rfl

end Definitions

/-! ### 2. All-Step First-Order Optimality and Dual-Difference Identities -/

section OptimalityIdentities

namespace RppIter

/-- First-order optimality identity for `RppIter` at every `k ≥ 0` under the initialization
relation `L d^0 = L (d̂^0 + η x^0)`. -/
theorem firstOrder_opt_of_init {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} {α β ρ η : ℝ}
    (hG : (matG α β P).PosDef) {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    (k : ℕ) :
    stackedGrad g (x k) + r k + ρ • Matrix.kronIdMap P (dhat (k + 1) + η • x k + e k) +
      Matrix.kronIdMap (matB α β ρ P) (x (k + 1) - x k) = 0 := by
  cases k with
  | zero =>
    set rhs := stackedGrad g (x 0) + r 0 + ρ • Matrix.kronIdMap P (x 0 + dvar 0 + e 0)
    have hinv : Matrix.kronIdMap (matG α β P)⁻¹ (x 1 - x 0) = -rhs := by
      rw [show x 1 - x 0 = -Matrix.kronIdMap (matG α β P) rhs by rw [hRpp.primal 0]; abel,
        map_neg, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG,
        Matrix.kronIdMap_id, LinearMap.id_apply]
    have hsplit : Matrix.kronIdMap (matG α β P)⁻¹ (x 1 - x 0) =
        Matrix.kronIdMap (matB α β ρ P) (x 1 - x 0) + ρ • Matrix.kronIdMap P (x 1 - x 0) := by
      rw [← LinearMap.smul_apply, ← Matrix.kronIdMap_smul, ← LinearMap.add_apply,
        ← Matrix.kronIdMap_add, matB_add_smul_eq_inv_matG]
    have hcomb : ρ • Matrix.kronIdMap P (x 0 + dvar 0 + e 0) +
        ρ • Matrix.kronIdMap P (x 1 - x 0) = ρ • Matrix.kronIdMap P (dhat 1 + η • x 0 + e 0) := by
      rw [← smul_add]; congr 1
      simp only [map_add, map_sub, hd0, hRpp.dualHat 0]; abel
    have h0 : rhs + Matrix.kronIdMap (matG α β P)⁻¹ (x 1 - x 0) = 0 := by
      rw [hinv, add_neg_cancel]
    rw [hsplit] at h0; dsimp only [rhs] at h0
    rw [← h0, ← hcomb]; abel
  | succ m => exact hRpp.firstOrder_opt_succ hG m

/-- Dual-difference identity obtained by subtracting `firstOrder_opt_of_init` at `k` and `k - 1`
for `k ≥ 1`. -/
theorem dual_diff_identity {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} {α β ρ η : ℝ}
    (hG : (matG α β P).PosDef) {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    {k : ℕ} (hk : 1 ≤ k) :
    ρ • Matrix.kronIdMap P (dhat (k + 1) - dhat k) =
      -((stackedGrad g (x k) - stackedGrad g (x (k - 1))) +
        Matrix.kronIdMap (matB α β ρ P) (wSeq x k) +
        ρ • Matrix.kronIdMap P (e k - e (k - 1)) +
        (η * ρ) • Matrix.kronIdMap P (x k - x (k - 1)) +
        (r k - r (k - 1))) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hcur := hRpp.firstOrder_opt_of_init hG hd0 k
  have hprev := hRpp.firstOrder_opt_of_init hG hd0 (k - 1); rw [hk1] at hprev
  have hsub0 : (stackedGrad g (x k) + r k + ρ • Matrix.kronIdMap P (dhat (k + 1) + η • x k + e k) +
        Matrix.kronIdMap (matB α β ρ P) (x (k + 1) - x k)) -
      (stackedGrad g (x (k - 1)) + r (k - 1) +
        ρ • Matrix.kronIdMap P (dhat k + η • x (k - 1) + e (k - 1)) +
        Matrix.kronIdMap (matB α β ρ P) (x k - x (k - 1))) = 0 := by
    rw [hcur, hprev, sub_zero]
  simp only [map_add, map_sub, map_smul, smul_add, smul_smul] at hsub0
  refine eq_neg_of_add_eq_zero_left ?_
  simp only [wSeq_def, map_sub, smul_sub]
  rw [mul_comm η ρ, ← hsub0]; abel

end RppIter

end OptimalityIdentities

/-! ### 3. Repaired Lemma 1: Dual-Increment and Consensus-Error Bound -/

section RepairedLemma1

private lemma norm_add_five_sq_le {E : Type*} [NormedAddCommGroup E] (u₁ u₂ u₃ u₄ u₅ : E) :
    ‖u₁ + u₂ + u₃ + u₄ + u₅‖ ^ 2 ≤
      5 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2) := by
  have hle : ‖u₁ + u₂ + u₃ + u₄ + u₅‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := by
    have := norm_add_le (u₁ + u₂ + u₃ + u₄) u₅; have := norm_add_le (u₁ + u₂ + u₃) u₄
    have := norm_add_le (u₁ + u₂) u₃; have := norm_add_le u₁ u₂; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcs : (‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖) ^ 2 ≤
      5 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), sq_nonneg (‖u₁‖ - ‖u₃‖), sq_nonneg (‖u₁‖ - ‖u₄‖),
      sq_nonneg (‖u₁‖ - ‖u₅‖), sq_nonneg (‖u₂‖ - ‖u₃‖), sq_nonneg (‖u₂‖ - ‖u₄‖),
      sq_nonneg (‖u₂‖ - ‖u₅‖), sq_nonneg (‖u₃‖ - ‖u₄‖), sq_nonneg (‖u₃‖ - ‖u₅‖),
      sq_nonneg (‖u₄‖ - ‖u₅‖)]
  exact hsq.trans hcs

private lemma largestEigenvalue_sq_le_one {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1) :
    Matrix.largestEigenvalue hP.isHermitian ^ 2 ≤ 1 := by
  have hnn : 0 ≤ Matrix.largestEigenvalue hP.isHermitian := by
    rw [largestEigenvalue_eq_maxEigenvalue]
    exact (hP.eigenvalues_nonneg 0).trans (hP.isHermitian.eigenvalues_le_maxEigenvalue 0)
  nlinarith

/-- Consensus-residual and dual-difference bound for all `k ≥ 1` under
`L d^0 = L (d̂^0 + η x^0)`. -/
theorem repaired_lemma1 {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr : ℝ}
    (hLip : ∀ x y, ‖stackedGrad g x - stackedGrad g y‖ ≤ Mbar * ‖x - y‖)
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hNoise : PrivacyNoiseCond σe σr x e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    {k : ℕ} (hk : 1 ≤ k) :
    ρ * wNorm P (x (k + 1)) = ρ * wNorm P (dhat (k + 1) - dhat k) ∧
      ρ * wNorm P (x (k + 1)) ≤
        5 * condKappa hP.isHermitian hN hB.isHermitian ρ *
          (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) +
            wNorm (matB α β ρ P) (wSeq x k)) := by
  have hdx : dhat (k + 1) - dhat k = x (k + 1) := by rw [hRpp.dualHat k, add_sub_cancel_left]
  refine ⟨by rw [hdx], ?_⟩
  let lamP := Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN)
  have hlamP : 0 < lamP := Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
    (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hw_le : ρ * wNorm P (x (k + 1)) ≤
      (ρ * lamP)⁻¹ * ‖ρ • Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2 := by
    have h1 := wNorm_le_inv_secondSmallestEigenvalue_mul_norm_sq_kronIdMap hP hN
      (dhat (k + 1) - dhat k)
    have h2 : ρ * wNorm P (x (k + 1)) ≤
        ρ * (lamP⁻¹ * ‖Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2) := by
      rw [← hdx]; exact mul_le_mul_of_nonneg_left h1 hρ.le
    have hnorm : ‖ρ • Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2 =
        ρ ^ 2 * ‖Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
    have heq : (ρ * lamP)⁻¹ * ‖ρ • Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2 =
        ρ * (lamP⁻¹ * ‖Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2) := by
      rw [hnorm]; field_simp [hρ.ne', hlamP.ne']
    linarith
  have hdd := hRpp.dual_diff_identity hG hd0 hk
  set u₁ : AgentVec N d := stackedGrad g (x k) - stackedGrad g (x (k - 1))
  set u₂ : AgentVec N d := Matrix.kronIdMap (matB α β ρ P) (wSeq x k)
  set u₃ : AgentVec N d := ρ • Matrix.kronIdMap P (e k - e (k - 1))
  set u₄ : AgentVec N d := (η * ρ) • Matrix.kronIdMap P (x k - x (k - 1))
  set u₅ : AgentVec N d := r k - r (k - 1)
  have hnorm5 : ‖ρ • Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2 ≤
      5 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2) := by
    rw [hdd, norm_neg]; exact norm_add_five_sq_le u₁ u₂ u₃ u₄ u₅
  have hu₁ : ‖u₁‖ ^ 2 ≤ Mbar ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
    calc ‖u₁‖ ^ 2 ≤ (Mbar * ‖x k - x (k - 1)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hLip (x k) (x (k - 1))) 2
      _ = Mbar ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by ring
  have hu₂ : ‖u₂‖ ^ 2 ≤
      Matrix.largestEigenvalue hB.isHermitian * wNorm (matB α β ρ P) (wSeq x k) :=
    norm_sq_kronIdMap_le_largestEigenvalue_mul_wNorm hB.posSemidef (wSeq x k)
  have hPsq : Matrix.largestEigenvalue hP.isHermitian ^ 2 ≤ 1 :=
    largestEigenvalue_sq_le_one hP.posSemidef hPmax
  have hu₃ : ‖u₃‖ ^ 2 ≤ ρ ^ 2 * σe ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
    have hL := norm_sq_kronIdMap_le_largestEigenvalue_sq_mul_norm_sq hP.posSemidef (e k - e (k - 1))
    calc ‖u₃‖ ^ 2 = ρ ^ 2 * ‖Matrix.kronIdMap P (e k - e (k - 1))‖ ^ 2 := by
          dsimp only [u₃]; rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
      _ ≤ ρ ^ 2 * (Matrix.largestEigenvalue hP.isHermitian ^ 2 * ‖e k - e (k - 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hL (sq_nonneg ρ)
      _ ≤ ρ ^ 2 * (1 * (σe ^ 2 * ‖x k - x (k - 1)‖ ^ 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hPsq (hNoise.norm_sq_e_sub_le hk) (sq_nonneg _) (by positivity)) (sq_nonneg ρ)
      _ = ρ ^ 2 * σe ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by ring
  have hu₄ : ‖u₄‖ ^ 2 ≤ ρ ^ 2 * η ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
    have hL1 := (norm_sq_kronIdMap_le_largestEigenvalue_sq_mul_norm_sq hP.posSemidef
      (x k - x (k - 1))).trans (mul_le_mul_of_nonneg_right hPsq (sq_nonneg _))
    calc ‖u₄‖ ^ 2 = (η * ρ) ^ 2 * ‖Matrix.kronIdMap P (x k - x (k - 1))‖ ^ 2 := by
          dsimp only [u₄]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ ≤ (η * ρ) ^ 2 * (1 * ‖x k - x (k - 1)‖ ^ 2) := mul_le_mul_of_nonneg_left hL1 (sq_nonneg _)
      _ = ρ ^ 2 * η ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by ring
  have hu₅ : ‖u₅‖ ^ 2 ≤ σr ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := hNoise.norm_sq_r_sub_le hk
  have hsum_u : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2 ≤
      coeffD1 Mbar ρ η σe σr * ‖x k - x (k - 1)‖ ^ 2 +
        Matrix.largestEigenvalue hB.isHermitian * wNorm (matB α β ρ P) (wSeq x k) := by
    rw [coeffD1_def]; linarith
  have hD1 : coeffD1 Mbar ρ η σe σr * ‖x k - x (k - 1)‖ ^ 2 ≤
      Matrix.largestEigenvalue hB.isHermitian *
        (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1))) := by
    calc _ ≤ coeffD1 Mbar ρ η σe σr *
            (Matrix.largestEigenvalue hB.isHermitian *
              wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1))) :=
          mul_le_mul_of_nonneg_left
            (norm_sq_le_largestEigenvalue_mul_wNorm_inv hB (x k - x (k - 1)))
            (coeffD1_nonneg Mbar ρ η σe σr)
      _ = _ := by ring
  have hden : 0 < ρ * lamP := mul_pos hρ hlamP
  calc ρ * wNorm P (x (k + 1))
      ≤ (ρ * lamP)⁻¹ * ‖ρ • Matrix.kronIdMap P (dhat (k + 1) - dhat k)‖ ^ 2 := hw_le
    _ ≤ (ρ * lamP)⁻¹ * (5 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm5 (inv_nonneg.mpr hden.le)
    _ ≤ (ρ * lamP)⁻¹ * (5 * (Matrix.largestEigenvalue hB.isHermitian *
          (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) +
            wNorm (matB α β ρ P) (wSeq x k)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
          (inv_nonneg.mpr hden.le)
    _ = 5 * condKappa hP.isHermitian hN hB.isHermitian ρ *
          (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) +
            wNorm (matB α β ρ P) (wSeq x k)) := by
        rw [condKappa_def]; dsimp only [lamP]; ring

/-- Convenience wrapper for `repaired_lemma1` from `TauCeti.HasLipschitzGrad`. -/
theorem repaired_lemma1_of_hasLipschitzGrad {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hNoise : PrivacyNoiseCond σe σr x e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    {k : ℕ} (hk : 1 ≤ k) :
    ρ * wNorm P (x (k + 1)) = ρ * wNorm P (dhat (k + 1) - dhat k) ∧
      ρ * wNorm P (x (k + 1)) ≤
        5 * condKappa hP.isHermitian hN hB.isHermitian ρ *
          (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) +
            wNorm (matB α β ρ P) (wSeq x k)) :=
  repaired_lemma1 hN hP hPmax hfg.lipschitz hG hB hρ hRpp hNoise hd0 hk

end RepairedLemma1

/-! ### 4. Repaired Lemma 2: Augmented Lagrangian One-Step Descent -/

section RepairedLemma2

private lemma inner_kronIdMap_sqrt_bound {N d : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (u v : AgentVec N d) {s q : ℝ} (hs : 0 ≤ s) (hq : 0 < q)
    (hu : wNorm P u ≤ s ^ 2) :
    -⟪Matrix.kronIdMap P u, v⟫_ℝ ≤ (s ^ 2 / q) / 2 + (q / 2) * wNorm P v := by
  let S : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt P
  have hSh : S.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hinner : ⟪Matrix.kronIdMap P u, v⟫_ℝ =
      ⟪Matrix.kronIdMap S u, Matrix.kronIdMap S v⟫_ℝ := by
    rw [← hSS, Matrix.kronIdMap_mul, LinearMap.comp_apply, Matrix.inner_kronIdMap_left, hSh.isSymm]
  have hnu_sq : ‖Matrix.kronIdMap S u‖ ^ 2 = wNorm P u := by
    rw [norm_sq_kronIdMap_eq_wNorm_mul hSh, hSS]
  have hnv_sq : ‖Matrix.kronIdMap S v‖ ^ 2 = wNorm P v := by
    rw [norm_sq_kronIdMap_eq_wNorm_mul hSh, hSS]
  have hnu : ‖Matrix.kronIdMap S u‖ ≤ s := by
    refine le_of_sq_le_sq ?_ hs
    rw [hnu_sq]
    exact hu
  have hcs : -⟪Matrix.kronIdMap S u, Matrix.kronIdMap S v⟫_ℝ ≤
      ‖Matrix.kronIdMap S u‖ * ‖Matrix.kronIdMap S v‖ := by
    calc -⟪Matrix.kronIdMap S u, Matrix.kronIdMap S v⟫_ℝ
        ≤ |⟪Matrix.kronIdMap S u, Matrix.kronIdMap S v⟫_ℝ| := neg_le_abs _
      _ ≤ ‖Matrix.kronIdMap S u‖ * ‖Matrix.kronIdMap S v‖ := abs_real_inner_le_norm _ _
  have hprod : ‖Matrix.kronIdMap S u‖ * ‖Matrix.kronIdMap S v‖ ≤ s * ‖Matrix.kronIdMap S v‖ :=
    mul_le_mul_of_nonneg_right hnu (norm_nonneg _)
  have hyoung : 2 * q * (s * ‖Matrix.kronIdMap S v‖) ≤ s ^ 2 + q ^ 2 * wNorm P v := by
    rw [← hnv_sq]
    nlinarith [sq_nonneg (q * ‖Matrix.kronIdMap S v‖ - s)]
  have hdiv : s * ‖Matrix.kronIdMap S v‖ ≤ (s ^ 2 / q) / 2 + (q / 2) * wNorm P v := by
    have hq2 : 0 < 2 * q := by positivity
    rw [← mul_le_mul_iff_right₀ hq2]
    calc (2 * q) * (s * ‖Matrix.kronIdMap S v‖) = 2 * q * (s * ‖Matrix.kronIdMap S v‖) := by ring
      _ ≤ s ^ 2 + q ^ 2 * wNorm P v := hyoung
      _ = (2 * q) * ((s ^ 2 / q) / 2 + (q / 2) * wNorm P v) := by field_simp [hq.ne']
  rw [hinner]
  exact hcs.trans (hprod.trans hdiv)

private lemma norm_sub_inner_le_half_sum_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b dx : E) {c : ℝ} (hc : 0 ≤ c) (hnorm : ‖a‖ ≤ c * ‖b‖) :
    -⟪a, dx⟫_ℝ ≤ (c / 2) * (‖b‖ ^ 2 + ‖dx‖ ^ 2) := by
  have hcs : -⟪a, dx⟫_ℝ ≤ ‖a‖ * ‖dx‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hmul : ‖a‖ * ‖dx‖ ≤ c * (‖b‖ * ‖dx‖) := by
    have h := mul_le_mul_of_nonneg_right hnorm (norm_nonneg dx); linarith only [h]
  nlinarith only [hcs, hmul, sq_nonneg (‖b‖ - ‖dx‖), hc]

private lemma five_half_kappa_le {N : ℕ} [NeZero N] {P Bmat : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hN : 2 ≤ N) (hB : Bmat.IsHermitian) {ρ η c : ℝ}
    (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN)) :
    5 / 2 * (2 + max η 0) * condKappa hP.isHermitian hN hB ρ ≤ 5 * c / 12 := by
  have hP2 : 0 < Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
      (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have h2max : 2 ≤ 2 + max η 0 := by linarith only [le_max_right η 0]
  have hD2 : coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) =
      1 / (6 * (2 + max η 0)) := by
    rw [coeffD2_def]; field_simp [hP2.ne', (by linarith only [h2max] : (0 : ℝ) < 2 + max η 0).ne']
  have hκ' : condKappa hP.isHermitian hN hB ρ ≤ c * (1 / (6 * (2 + max η 0))) := by
    simpa [mul_div_assoc, hD2] using hκ
  have hpos : 0 ≤ 5 / 2 * (2 + max η 0) := by linarith only [h2max]
  calc 5 / 2 * (2 + max η 0) * condKappa hP.isHermitian hN hB ρ
      ≤ 5 / 2 * (2 + max η 0) * (c * (1 / (6 * (2 + max η 0)))) :=
        mul_le_mul_of_nonneg_left hκ' hpos
    _ = 5 * c / 12 := by
        field_simp [(by linarith only [h2max] : (0 : ℝ) < 2 + max η 0).ne']; norm_num

private lemma wNorm_P_privacy_bound {N d : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {ρ η σe : ℝ} (hρ : 0 < ρ) (hη : |η| < 1 / 2) (hσe : 0 ≤ σe)
    (u dxp v : AgentVec N d) (hu : ‖u‖ ^ 2 ≤ σe ^ 2 * ‖dxp‖ ^ 2) :
    -ρ * ⟪Matrix.kronIdMap P u, v⟫_ℝ ≤
      (1 / 2) * (coeffMuE η σe * ρ) * ‖dxp‖ ^ 2 + (coeffQ η / 2 * ρ) * wNorm P v := by
  have hq : 0 < coeffQ η := coeffQ_pos_of_abs_lt hη
  have heP : wNorm P u ≤ (σe * ‖dxp‖) ^ 2 := by
    have h1 := wNorm_le_largestEigenvalue_mul_norm_sq hP.isHermitian u
    have h2 : Matrix.largestEigenvalue hP.isHermitian * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hPmax (sq_nonneg _)
    calc wNorm P u ≤ ‖u‖ ^ 2 := by linarith only [h1, h2]
      _ ≤ σe ^ 2 * ‖dxp‖ ^ 2 := hu
      _ = (σe * ‖dxp‖) ^ 2 := by ring
  have hinner := inner_kronIdMap_sqrt_bound hP.posSemidef u v
    (mul_nonneg hσe (norm_nonneg _)) hq heP
  have hmul := mul_le_mul_of_nonneg_left hinner hρ.le
  rw [coeffMuE_def]
  calc -ρ * ⟪Matrix.kronIdMap P u, v⟫_ℝ = ρ * (-⟪Matrix.kronIdMap P u, v⟫_ℝ) := by ring
    _ ≤ ρ * (((σe * ‖dxp‖) ^ 2 / coeffQ η) / 2 + (coeffQ η / 2) * wNorm P v) := hmul
    _ = (1 / 2) * (σe ^ 2 / coeffQ η * ρ) * ‖dxp‖ ^ 2 + (coeffQ η / 2 * ρ) * wNorm P v := by ring

/-- Pre-substitution augmented-Lagrangian descent inequality (before substituting the
`(1 + η / 2) * ρ * wNorm P (x (k + 1))` bound), valid for all `k ≥ 1` and `σ_e, σ_r ≥ 0`. -/
theorem augLag_succ_sub_le {N d : ℕ} [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    (hG : (matG α β P).PosDef) (hρ : 0 < ρ) (hη : |η| < 1 / 2)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hNoise : PrivacyNoiseCond σe σr x e r) {k : ℕ} (hk : 1 ≤ k) :
    augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x k) (dvar k) ≤
      -wNorm (matB α β ρ P + ((1 - η - coeffQ η) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1)
          (x (k + 1) - x k) +
        (1 + η / 2) * ρ * wNorm P (x (k + 1)) -
        (η * ρ / 2) * wNorm P (x k) +
        (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖x k - x (k - 1)‖ ^ 2 := by
  set dx : AgentVec N d := x (k + 1) - x k
  set dxp : AgentVec N d := x k - x (k - 1)
  have hsmooth := hfg.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
  have hPquad : (ρ / 2) * wNorm P (x (k + 1)) - (ρ / 2) * wNorm P (x k) =
      ρ * ⟪Matrix.kronIdMap P (x k), dx⟫_ℝ + (ρ / 2) * wNorm P dx := by
    have htwo := congrArg ((ρ / 2) * ·)
      (two_mul_inner_kronIdMap_sub_eq_right hP.isHermitian (x (k + 1)) (x k))
    have hcomm : ⟪Matrix.kronIdMap P dx, x k⟫_ℝ = ⟪Matrix.kronIdMap P (x k), dx⟫_ℝ := by
      rw [real_inner_comm, inner_kronIdMap_comm hP.isHermitian]
    change (ρ / 2) * (2 * ⟪Matrix.kronIdMap P dx, x k⟫_ℝ) =
      (ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k) - wNorm P dx) at htwo
    rw [hcomm] at htwo; linarith
  have hsub : dx = -Matrix.kronIdMap (matG α β P)
      (stackedGrad g (x k) + r k + ρ • Matrix.kronIdMap P (x k + dvar k + e k)) := by
    dsimp only [dx]; rw [hRpp.primal k]; abel
  have hinv : Matrix.kronIdMap (matG α β P)⁻¹ dx =
      -(stackedGrad g (x k) + r k + ρ • Matrix.kronIdMap P (x k + dvar k + e k)) := by
    rw [hsub, map_neg, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG,
      Matrix.kronIdMap_id, LinearMap.id_apply]
  have hsplit : Matrix.kronIdMap (matG α β P)⁻¹ dx =
      Matrix.kronIdMap (matB α β ρ P) dx + ρ • Matrix.kronIdMap P dx := by
    rw [← LinearMap.smul_apply, ← Matrix.kronIdMap_smul, ← LinearMap.add_apply,
      ← Matrix.kronIdMap_add, matB_add_smul_eq_inv_matG]
  have hgrad_id : stackedGrad g (x k) + ρ • Matrix.kronIdMap P (x k + dvar k) =
      -(Matrix.kronIdMap (matB α β ρ P) dx + ρ • Matrix.kronIdMap P dx +
        r k + ρ • Matrix.kronIdMap P (e k)) := by
    rw [hsplit] at hinv
    have hzero : stackedGrad g (x k) + ρ • Matrix.kronIdMap P (x k + dvar k) +
        (Matrix.kronIdMap (matB α β ρ P) dx + ρ • Matrix.kronIdMap P dx +
          r k + ρ • Matrix.kronIdMap P (e k)) = 0 := by
      have h1 := eq_neg_iff_add_eq_zero.mp hinv
      simp only [map_add, smul_add] at h1 ⊢; rw [← h1]; abel
    exact eq_neg_of_add_eq_zero_left hzero
  have hinner_id : ⟪stackedGrad g (x k), dx⟫_ℝ + ⟪dx, ρ • Matrix.kronIdMap P (dvar k)⟫_ℝ +
      ρ * ⟪Matrix.kronIdMap P (x k), dx⟫_ℝ =
      -wNorm (matB α β ρ P) dx - ρ * wNorm P dx - ⟪r k, dx⟫_ℝ -
        ρ * ⟪Matrix.kronIdMap P (e k), dx⟫_ℝ := by
    have hLHS : ⟪stackedGrad g (x k), dx⟫_ℝ + ⟪dx, ρ • Matrix.kronIdMap P (dvar k)⟫_ℝ +
        ρ * ⟪Matrix.kronIdMap P (x k), dx⟫_ℝ =
        ⟪stackedGrad g (x k) + ρ • Matrix.kronIdMap P (x k + dvar k), dx⟫_ℝ := by
      simp only [map_add, smul_add, inner_add_left, inner_smul_left, inner_smul_right,
        conj_trivial]
      rw [real_inner_comm (Matrix.kronIdMap P (dvar k)) dx]; ring
    have hB_w : ⟪Matrix.kronIdMap (matB α β ρ P) dx, dx⟫_ℝ = wNorm (matB α β ρ P) dx := by
      rw [real_inner_comm, ← wNorm_def]
    have hP_w : ⟪Matrix.kronIdMap P dx, dx⟫_ℝ = wNorm P dx := by
      rw [real_inner_comm, ← wNorm_def]
    rw [hLHS, hgrad_id, inner_neg_left]
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    rw [hB_w, hP_w]; ring
  have hr_bnd : -⟪r k, dx⟫_ℝ ≤ (σr / 2) * (‖dxp‖ ^ 2 + ‖dx‖ ^ 2) := by
    have hrnorm : ‖r k‖ ≤ σr * ‖dxp‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hNoise.nonneg_r (norm_nonneg _))
      rw [mul_pow]; exact hNoise.norm_sq_r_le hk
    exact norm_sub_inner_le_half_sum_sq _ dxp dx hNoise.nonneg_r hrnorm
  have he_bnd := wNorm_P_privacy_bound hP hPmax hρ hη hNoise.nonneg_e
    (e k) dxp dx (hNoise.norm_sq_e_le hk)
  have hAL1 : augLag f P ρ (x (k + 1)) (dvar k) - augLag f P ρ (x k) (dvar k) ≤
      -wNorm (matB α β ρ P) dx - ((1 - coeffQ η) / 2 * ρ) * wNorm P dx +
        ((Mbar + σr) / 2) * ‖dx‖ ^ 2 +
        (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖dxp‖ ^ 2 := by
    have hdiff : augLag f P ρ (x (k + 1)) (dvar k) - augLag f P ρ (x k) (dvar k) =
        (stackedObj f (x (k + 1)) - stackedObj f (x k)) +
          ⟪dx, ρ • Matrix.kronIdMap P (dvar k)⟫_ℝ +
          ((ρ / 2) * wNorm P (x (k + 1)) - (ρ / 2) * wNorm P (x k)) := by
      simp only [augLag_def, inner_sub_left, dx]; ring
    rw [hdiff, hPquad]; linarith
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hd_diff : dvar (k + 1) - dvar k = x (k + 1) + η • dx := by
    have hdk1 := hRpp.dual k; have hdk := hRpp.dual (k - 1)
    have hdhk1 := hRpp.dualHat k; have hdhk := hRpp.dualHat (k - 1)
    rw [hk1] at hdk hdhk
    rw [hdk1, hdk, hdhk1, add_sub_cancel_left, hdhk, add_sub_cancel_left]
    dsimp only [dx]; module
  have hAL2 : augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x (k + 1)) (dvar k) =
      (1 + η / 2) * ρ * wNorm P (x (k + 1)) - (η * ρ / 2) * wNorm P (x k) +
        (η * ρ / 2) * wNorm P dx := by
    have hdiff : augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x (k + 1)) (dvar k) =
        ⟪x (k + 1), ρ • Matrix.kronIdMap P (dvar (k + 1) - dvar k)⟫_ℝ := by
      simp only [augLag_def, map_sub, smul_sub, inner_sub_right]; ring
    rw [hdiff, hd_diff, map_add, map_smul, smul_add, smul_smul, inner_add_right,
      inner_smul_right, inner_smul_right, ← wNorm_def]
    have htwo := congrArg ((η * ρ / 2) * ·)
      (two_mul_inner_kronIdMap_sub_eq hP.isHermitian (x (k + 1)) (x k))
    have hcomm : ⟪x (k + 1), Matrix.kronIdMap P dx⟫_ℝ = ⟪Matrix.kronIdMap P dx, x (k + 1)⟫_ℝ :=
      real_inner_comm _ _
    change (η * ρ / 2) * (2 * ⟪Matrix.kronIdMap P dx, x (k + 1)⟫_ℝ) =
      (η * ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k) + wNorm P dx) at htwo
    rw [hcomm]; linarith
  have hW : wNorm (matB α β ρ P + ((1 - η - coeffQ η) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1) dx =
      wNorm (matB α β ρ P) dx + ((1 - η - coeffQ η) / 2 * ρ) * wNorm P dx -
        ((Mbar + σr) / 2) * ‖dx‖ ^ 2 := by
    rw [wNorm_sub_matrix, wNorm_add_matrix, wNorm_smul_matrix, wNorm_smul_matrix, wNorm_one]
  change augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x k) (dvar k) ≤
    -wNorm (matB α β ρ P + ((1 - η - coeffQ η) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1) dx +
      (1 + η / 2) * ρ * wNorm P (x (k + 1)) - (η * ρ / 2) * wNorm P (x k) +
      (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖dxp‖ ^ 2
  rw [hW]; linarith

/-- One-step augmented-Lagrangian descent bound combining `augLag_succ_sub_le` and
`repaired_lemma1` for `k ≥ 1` and `|η| < 1 / 2`. -/
theorem repaired_lemma2 {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hNoise : PrivacyNoiseCond σe σr x e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    {k : ℕ} (hk : 1 ≤ k) :
    augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x k) (dvar k) ≤
      -wNorm (matB α β ρ P + ((1 - η - coeffQ η) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1)
          (x (k + 1) - x k) +
        5 / 2 * condKappa hP.isHermitian hN hB.isHermitian ρ * (2 + η) *
          (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) +
            wNorm (matB α β ρ P) (wSeq x k)) -
        (η * ρ / 2) * wNorm P (x k) +
        (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖x k - x (k - 1)‖ ^ 2 := by
  have h1 := (repaired_lemma1 hN hP hPmax hfg.lipschitz hG hB hρ hRpp hNoise hd0 hk).2
  have h2 := augLag_succ_sub_le hP hPmax hfg hG hρ hη hRpp hNoise hk
  have hpos : 0 ≤ 1 + η / 2 := by linarith [abs_lt.mp hη]
  have hmul := mul_le_mul_of_nonneg_left h1 hpos
  have hrewrite : (1 + η / 2) * (5 * condKappa hP.isHermitian hN hB.isHermitian ρ *
        (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) +
          wNorm (matB α β ρ P) (wSeq x k))) =
      5 / 2 * condKappa hP.isHermitian hN hB.isHermitian ρ * (2 + η) *
        (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x k - x (k - 1)) +
          wNorm (matB α β ρ P) (wSeq x k)) := by ring
  linarith

end RepairedLemma2

/-! ### 5. Repaired Lemma 3: Monotone Lyapunov Potential Descent -/

section RepairedLemma3

private lemma inner_kronIdMap_smul_neg_le_abs {N d : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (η : ℝ) (u v : AgentVec N d) :
    -η * ⟪Matrix.kronIdMap P u, v⟫_ℝ ≤ (|η| / 2) * (wNorm P u + wNorm P v) := by
  have hplus := two_mul_inner_kronIdMap_le_add hP u v
  have hminus := two_mul_neg_inner_kronIdMap_le_add hP u v
  have hcomm : ⟪Matrix.kronIdMap P u, v⟫_ℝ = ⟪u, Matrix.kronIdMap P v⟫_ℝ := by
    rw [real_inner_comm, inner_kronIdMap_comm hP.isHermitian, real_inner_comm]
  rw [hcomm]
  rcases le_total 0 η with hη | hη
  · rw [abs_of_nonneg hη]
    have hmul := mul_le_mul_of_nonneg_left hminus (div_nonneg hη zero_le_two)
    linarith only [hmul]
  · rw [abs_of_nonpos hη]
    have hmul := mul_le_mul_of_nonneg_left hplus (div_nonneg (neg_nonneg.mpr hη) zero_le_two)
    linarith only [hmul]

/-- Monotone decrease of `potentialSeq` at step `k ≥ 1` under the spectral condition `hκ`, matrix
LMI `hBrange`, `|η| < 1 / 2`, and `L d^0 = L (d̂^0 + η x^0)`. -/
theorem repaired_lemma3 {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr c : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hNoise : PrivacyNoiseCond σe σr x e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    {k : ℕ} (hk : 1 ≤ k) :
    potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k -
        potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar (k - 1) ≤
      -(1 / 4) * wNorm (matB α β ρ P + ρ • P) (x (k + 1) - x k) -
        (c / 12) * wNorm (matB α β ρ P) (wSeq x k) := by
  set dx : AgentVec N d := x (k + 1) - x k
  set dxp : AgentVec N d := x k - x (k - 1)
  set Bmat := matB α β ρ P
  set κ := condKappa hP.isHermitian hN hB.isHermitian ρ
  set d1 := coeffD1 Mbar ρ η σe σr
  set q := coeffQ η
  set μe := coeffMuE η σe
  have hμe : 0 ≤ μe := coeffMuE_nonneg_of_abs_lt hη σe
  have hκ0 : 0 ≤ κ := condKappa_nonneg hP hN hB.posSemidef hρ
  have h2max : 2 ≤ 2 + max η 0 := by linarith only [le_max_right η 0]
  have hκ_mul := five_half_kappa_le hP hN hB.isHermitian hc hκ
  have h1 := (repaired_lemma1 hN hP hPmax hfg.lipschitz hG hB hρ hRpp hNoise hd0 hk).2
  have h2 := augLag_succ_sub_le hP hPmax hfg hG hρ hη hRpp hNoise hk
  have hwB_nn : 0 ≤ wNorm Bmat (wSeq x k) := wNorm_nonneg hB.posSemidef (wSeq x k)
  have hwBinv_dxp : 0 ≤ wNorm Bmat⁻¹ dxp := wNorm_nonneg hB.inv.posSemidef dxp
  have hwBinv_dx : 0 ≤ wNorm Bmat⁻¹ dx := wNorm_nonneg hB.inv.posSemidef dx
  have hwB_dx : 0 ≤ wNorm Bmat dx := wNorm_nonneg hB.posSemidef dx
  have hwP_dx : 0 ≤ wNorm P dx := wNorm_nonneg hP.posSemidef dx
  have h1_scaled : ρ * wNorm P (x (k + 1)) ≤
      (5 / 2 * (2 + max η 0) * d1 * κ) * wNorm Bmat⁻¹ dxp +
        (5 / 2 * (2 + max η 0) * κ) * wNorm Bmat (wSeq x k) := by
    have hnonneg : 0 ≤ 5 * κ * (d1 * wNorm Bmat⁻¹ dxp + wNorm Bmat (wSeq x k)) := by
      refine mul_nonneg (mul_nonneg (by norm_num) hκ0) ?_
      exact add_nonneg (mul_nonneg (coeffD1_nonneg Mbar ρ η σe σr) hwBinv_dxp) hwB_nn
    have hfac : (1 : ℝ) ≤ (2 + max η 0) / 2 := by linarith only [h2max]
    have hstep := h1.trans (le_mul_of_one_le_left hnonneg hfac)
    linarith only [hstep]
  have hAL_pot : augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x k) (dvar k) -
        (η * ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k)) ≤
      -wNorm Bmat dx - ((1 - η - q) / 2 * ρ) * wNorm P dx + ((Mbar + σr) / 2) * ‖dx‖ ^ 2 +
        (1 / 2) * (σr + μe * ρ) * ‖dxp‖ ^ 2 +
        (5 / 2 * (2 + max η 0) * d1 * κ) * wNorm Bmat⁻¹ dxp +
        (5 / 2 * (2 + max η 0) * κ) * wNorm Bmat (wSeq x k) := by
    have hW2 : wNorm (Bmat + ((1 - η - q) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1) dx =
        wNorm Bmat dx + ((1 - η - q) / 2 * ρ) * wNorm P dx - ((Mbar + σr) / 2) * ‖dx‖ ^ 2 := by
      rw [wNorm_sub_matrix, wNorm_add_matrix, wNorm_smul_matrix, wNorm_smul_matrix, wNorm_one]
    change augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x k) (dvar k) ≤
      -wNorm (Bmat + ((1 - η - q) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1) dx +
        (1 + η / 2) * ρ * wNorm P (x (k + 1)) - (η * ρ / 2) * wNorm P (x k) +
        (1 / 2) * (σr + μe * ρ) * ‖dxp‖ ^ 2 at h2
    rw [hW2] at h2; linarith only [h2, h1_scaled]
  have hdd := hRpp.dual_diff_identity hG hd0 hk
  rw [show dhat (k + 1) - dhat k = x (k + 1) by rw [hRpp.dualHat k, add_sub_cancel_left]] at hdd
  have h0_inner : 0 = ⟪ρ • Matrix.kronIdMap P (x (k + 1)), dx⟫_ℝ +
      ⟪Matrix.kronIdMap Bmat (wSeq x k), dx⟫_ℝ +
      ⟪stackedGrad g (x k) - stackedGrad g (x (k - 1)), dx⟫_ℝ +
      ⟪ρ • Matrix.kronIdMap P (e k - e (k - 1)), dx⟫_ℝ +
      ⟪(η * ρ) • Matrix.kronIdMap P dxp, dx⟫_ℝ + ⟪r k - r (k - 1), dx⟫_ℝ := by
    have hsum : ρ • Matrix.kronIdMap P (x (k + 1)) + Matrix.kronIdMap Bmat (wSeq x k) +
        (stackedGrad g (x k) - stackedGrad g (x (k - 1))) +
        ρ • Matrix.kronIdMap P (e k - e (k - 1)) + (η * ρ) • Matrix.kronIdMap P dxp +
        (r k - r (k - 1)) = 0 := by rw [hdd]; abel
    simpa only [inner_zero_left, inner_add_left] using (congrArg (⟪·, dx⟫_ℝ) hsum).symm
  have ht1 : ⟪ρ • Matrix.kronIdMap P (x (k + 1)), dx⟫_ℝ =
      (ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k) + wNorm P dx) := by
    have htwo := congrArg ((ρ / 2) * ·)
      (two_mul_inner_kronIdMap_sub_eq hP.isHermitian (x (k + 1)) (x k))
    change (ρ / 2) * (2 * ⟪Matrix.kronIdMap P dx, x (k + 1)⟫_ℝ) =
      (ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k) + wNorm P dx) at htwo
    have hsym : ⟪Matrix.kronIdMap P (x (k + 1)), dx⟫_ℝ = ⟪Matrix.kronIdMap P dx, x (k + 1)⟫_ℝ := by
      rw [real_inner_comm, inner_kronIdMap_comm hP.isHermitian, real_inner_comm]
    rw [inner_smul_left, conj_trivial, hsym]; linarith only [htwo]
  have ht2 : ⟪Matrix.kronIdMap Bmat (wSeq x k), dx⟫_ℝ =
      (1 / 2) * (wNorm Bmat dx - wNorm Bmat dxp + wNorm Bmat (wSeq x k)) := by
    have hw_eq : wSeq x k = dx - dxp := rfl
    have htwo := two_mul_inner_kronIdMap_sub_eq hB.isHermitian dx dxp
    change 2 * ⟪Matrix.kronIdMap Bmat (dx - dxp), dx⟫_ℝ =
      wNorm Bmat dx - wNorm Bmat dxp + wNorm Bmat (dx - dxp) at htwo
    rw [← hw_eq] at htwo; linarith only [htwo]
  have ht3 : -⟪stackedGrad g (x k) - stackedGrad g (x (k - 1)), dx⟫_ℝ ≤
      (Mbar / 2) * (‖dxp‖ ^ 2 + ‖dx‖ ^ 2) :=
    norm_sub_inner_le_half_sum_sq _ dxp dx hfg.nonneg (hfg.lipschitz (x k) (x (k - 1)))
  have ht4 : -⟪(η * ρ) • Matrix.kronIdMap P dxp, dx⟫_ℝ ≤
      (|η| * ρ / 2) * (wNorm P dxp + wNorm P dx) := by
    have hmul := mul_le_mul_of_nonneg_left (inner_kronIdMap_smul_neg_le_abs hP.posSemidef η dxp dx)
      hρ.le
    rw [inner_smul_left, conj_trivial]; linarith only [hmul]
  have ht5 : -⟪r k - r (k - 1), dx⟫_ℝ ≤ (σr / 2) * (‖dxp‖ ^ 2 + ‖dx‖ ^ 2) := by
    have hrnorm : ‖r k - r (k - 1)‖ ≤ σr * ‖dxp‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hNoise.nonneg_r (norm_nonneg _))
      rw [mul_pow]; exact hNoise.norm_sq_r_sub_le hk
    exact norm_sub_inner_le_half_sum_sq _ dxp dx hNoise.nonneg_r hrnorm
  have ht6' : -⟪ρ • Matrix.kronIdMap P (e k - e (k - 1)), dx⟫_ℝ ≤
      (1 / 2) * (μe * ρ) * ‖dxp‖ ^ 2 + (q / 2 * ρ) * wNorm P dx := by
    have ht6 := wNorm_P_privacy_bound hP hPmax hρ hη hNoise.nonneg_e
      (e k - e (k - 1)) dxp dx (hNoise.norm_sq_e_sub_le hk)
    rw [inner_smul_left, conj_trivial]
    dsimp only [μe, q]; linarith only [ht6]
  have hcomb_inner : (ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k)) +
        (1 / 2) * (wNorm Bmat dx - wNorm Bmat dxp) +
        (1 / 2) * (Mbar + σr + μe * ρ) * (‖dx‖ ^ 2 - ‖dxp‖ ^ 2) +
        (1 / 2) * (|η| * ρ) * (wNorm P dx - wNorm P dxp) ≤
      -(1 / 2) * wNorm Bmat (wSeq x k) - ((1 - 2 * |η| - q) / 2 * ρ) * wNorm P dx +
        (1 / 2) * (2 * Mbar + 2 * σr + μe * ρ) * ‖dx‖ ^ 2 := by
    linarith only [h0_inner, ht1, ht2, ht3, ht4, ht5, ht6']
  have hc_comb : c * ((ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k)) +
        (1 / 2) * (wNorm Bmat dx - wNorm Bmat dxp) +
        (1 / 2) * (Mbar + σr + μe * ρ) * (‖dx‖ ^ 2 - ‖dxp‖ ^ 2) +
        (1 / 2) * (|η| * ρ) * (wNorm P dx - wNorm P dxp)) ≤
      -(c / 2) * wNorm Bmat (wSeq x k) - c * ((1 - 2 * |η| - q) / 2 * ρ) * wNorm P dx +
        c * ((1 / 2) * (2 * Mbar + 2 * σr + μe * ρ) * ‖dx‖ ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_left hcomb_inner hc.le]
  have hBrange_w : 0 ≤ (1 / 2 : ℝ) * wNorm Bmat dx -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * μe * ρ)) * ‖dx‖ ^ 2 -
      (5 * d1 * c / 12) * wNorm Bmat⁻¹ dx := by
    have hw := wNorm_nonneg hBrange dx
    rw [wNorm_sub_matrix, wNorm_sub_matrix, wNorm_smul_matrix, wNorm_smul_matrix,
      wNorm_smul_matrix, wNorm_one] at hw
    exact hw
  have hκ_dx : (5 / 2 * (2 + max η 0) * d1 * κ) * wNorm Bmat⁻¹ dx ≤
      (5 * d1 * c / 12) * wNorm Bmat⁻¹ dx := by
    linarith only [mul_le_mul_of_nonneg_right hκ_mul
      (mul_nonneg (coeffD1_nonneg Mbar ρ η σe σr) hwBinv_dx)]
  have hκ_w : (5 / 2 * (2 + max η 0) * κ) * wNorm Bmat (wSeq x k) ≤
      (5 * c / 12) * wNorm Bmat (wSeq x k) := mul_le_mul_of_nonneg_right hκ_mul hwB_nn
  have hP_coef : -(1 / 4) * ρ * wNorm P dx ≥
      -(((1 - η - q) / 2 * ρ) * wNorm P dx + c * ((1 - 2 * |η| - q) / 2 * ρ) * wNorm P dx) := by
    have h1 : 1 / 4 ≤ (1 - η - q) / 2 := by
      have habs := le_abs_self η; dsimp only [q, coeffQ]; linarith only [habs]
    have h2 : 0 ≤ c * ((1 - 2 * |η| - q) / 2) := by
      have hq' : 1 - 2 * |η| - q = q := by dsimp only [q, coeffQ]; ring
      have hq := coeffQ_pos_of_abs_lt hη; rw [hq']; positivity
    have h3 : (1 / 4) * ρ ≤ ((1 - η - q) / 2 * ρ) + c * ((1 - 2 * |η| - q) / 2 * ρ) := by
      have h1ρ := mul_le_mul_of_nonneg_right h1 hρ.le
      have h2ρ : 0 ≤ c * ((1 - 2 * |η| - q) / 2 * ρ) := by
        calc 0 ≤ c * ((1 - 2 * |η| - q) / 2) * ρ := mul_nonneg h2 hρ.le
          _ = c * ((1 - 2 * |η| - q) / 2 * ρ) := by ring
      linarith only [h1ρ, h2ρ]
    linarith only [mul_le_mul_of_nonneg_right h3 hwP_dx]
  have hnorm_coef : ((Mbar + σr) / 2) * ‖dx‖ ^ 2 + (1 / 2) * (σr + μe * ρ) * ‖dx‖ ^ 2 +
        c * ((1 / 2) * (2 * Mbar + 2 * σr + μe * ρ) * ‖dx‖ ^ 2) ≤
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * μe * ρ)) * ‖dx‖ ^ 2 := by
    have hσr := hNoise.nonneg_r
    have hdiff : ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * μe * ρ)) -
        ((Mbar + σr) / 2 + (1 / 2) * (σr + μe * ρ) +
          c * ((1 / 2) * (2 * Mbar + 2 * σr + μe * ρ))) =
        c * σr + (1 / 2 + (3 / 2) * c) * (μe * ρ) := by ring
    have hpos : 0 ≤ c * σr + (1 / 2 + (3 / 2) * c) * (μe * ρ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right (sub_nonneg.mp (hdiff ▸ hpos)) (sq_nonneg ‖dx‖)]
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hpot_diff : potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k -
        potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar (k - 1) =
      (augLag f P ρ (x (k + 1)) (dvar (k + 1)) - augLag f P ρ (x k) (dvar k) -
          (η * ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k))) +
        (5 / 2 * (2 + max η 0) * d1 * κ) * (wNorm Bmat⁻¹ dx - wNorm Bmat⁻¹ dxp) +
        (1 / 2) * (σr + μe * ρ) * (‖dx‖ ^ 2 - ‖dxp‖ ^ 2) +
        c * ((ρ / 2) * (wNorm P (x (k + 1)) - wNorm P (x k)) +
          (1 / 2) * (wNorm Bmat dx - wNorm Bmat dxp) +
          (1 / 2) * (Mbar + σr + μe * ρ) * (‖dx‖ ^ 2 - ‖dxp‖ ^ 2) +
          (1 / 2) * (|η| * ρ) * (wNorm P dx - wNorm P dxp)) := by
    simp only [potentialSeq_def, hk1]; dsimp only [dx, dxp, Bmat, κ, d1, q, μe]; ring
  have hW_final : wNorm (Bmat + ρ • P) dx = wNorm Bmat dx + ρ * wNorm P dx := by
    rw [wNorm_add_matrix, wNorm_smul_matrix]
  change _ ≤ -(1 / 4) * wNorm (Bmat + ρ • P) dx - (c / 12) * wNorm Bmat (wSeq x k)
  rw [hpot_diff, hW_final]
  linarith only [hAL_pot, hc_comb, hBrange_w, hκ_dx, hκ_w, hP_coef, hnorm_coef, hwB_dx]

/-- Non-increase of the Lyapunov potential: `potentialSeq ... k ≤ potentialSeq ... (k - 1)`. -/
theorem repaired_lemma3_nonpos {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr c : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hRpp : RppIter g P (matG α β P) ρ η x dvar dhat e r)
    (hNoise : PrivacyNoiseCond σe σr x e r)
    (hd0 : Matrix.kronIdMap P (dvar 0) = Matrix.kronIdMap P (dhat 0 + η • x 0))
    {k : ℕ} (hk : 1 ≤ k) :
    potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k ≤
      potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar (k - 1) := by
  have h3 := repaired_lemma3 hN hP hPmax hfg hG hB hρ hη hc hκ hBrange hRpp hNoise hd0 hk
  have hw1 := wNorm_nonneg (hB.posSemidef.add (hP.posSemidef.smul hρ.le)) (x (k + 1) - x k)
  have hw2 := wNorm_nonneg hB.posSemidef (wSeq x k)
  nlinarith only [h3, hw1, hw2, hc]

end RepairedLemma3

/-! ### 6. Repaired Lemma 4: Lower Boundedness and Initial Energy Estimate -/

section RepairedLemma4

private lemma largestEigenvalue_posDef_ge_of_brange {N : ℕ} [NeZero N]
    {Bmat : Matrix (Fin N) (Fin N) ℝ} (hB : Bmat.PosDef) {R K : ℝ} (hK : 0 ≤ K)
    (hBr : ((1 / 2 : ℝ) • Bmat - (R / 2) • 1 - K • Bmat⁻¹).PosSemidef) :
    R ≤ Matrix.largestEigenvalue hB.isHermitian := by
  let e0 : AgentVec N 1 :=
    WithLp.toLp 2 (fun i : Fin N ↦ if i = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) else 0)
  have he0_norm : ‖e0‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hunit : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      simp [PiLp.norm_sq_eq_of_L2]
    simp [e0, apply_ite norm, hunit]
  have hw := wNorm_nonneg hBr e0
  rw [wNorm_sub_matrix, wNorm_sub_matrix, wNorm_smul_matrix, wNorm_smul_matrix,
    wNorm_smul_matrix, wNorm_one, he0_norm, mul_one] at hw
  have hwBinv : 0 ≤ wNorm Bmat⁻¹ e0 := wNorm_nonneg hB.inv.posSemidef e0
  have hBmax := wNorm_le_largestEigenvalue_mul_norm_sq hB.isHermitian e0
  rw [he0_norm, mul_one] at hBmax
  have hKmul : 0 ≤ K * wNorm Bmat⁻¹ e0 := mul_nonneg hK hwBinv
  linarith only [hw, hBmax, hKmul]

private lemma potentialSeq_sub_optVal_step {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr c : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    [IsLowerBoundedObj f]
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) (m : ℕ) :
    (1 / 2) * (σr + coeffMuE η σe * ρ) *
        (‖x (m + 1) - x m‖ ^ 2 - if m = 0 then 0 else ‖x m - x (m - 1)‖ ^ 2) ≤
      potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m -
        optVal f := by
  set dx : AgentVec N d := x (m + 1) - x m
  set Bmat := matB α β ρ P
  set κ := condKappa hP.isHermitian hN hB.isHermitian ρ
  set d1 := coeffD1 Mbar ρ η σe σr
  set q := coeffQ η
  set μe := coeffMuE η σe
  set lamP := Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN)
  set lamB := Matrix.largestEigenvalue hB.isHermitian
  have hμe : 0 ≤ μe := coeffMuE_nonneg_of_abs_lt hη σe
  have hσr : 0 ≤ σr := hAlg.noise.nonneg_r
  have hP2 : 0 < lamP := Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
    (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hlamP_le : lamP ≤ 1 :=
    (Matrix.secondSmallestEigenvalue_le_largestEigenvalue hP.isHermitian
      (by simpa using hN)).trans hPmax
  have hlamB_nn : 0 ≤ lamB := by
    dsimp only [lamB]; rw [largestEigenvalue_eq_maxEigenvalue]
    exact (hB.posSemidef.eigenvalues_nonneg 0).trans (hB.isHermitian.eigenvalues_le_maxEigenvalue 0)
  let z : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ i : Fin N, x (m + 1) i
  let xPerp : AgentVec N d := x (m + 1) - replicateVec z
  have hxPerp_mem : xPerp ∈ consensusOrth N d := by
    rw [mem_consensusOrth_iff]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [xPerp, PiLp.sub_apply, replicateVec_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, z]
    rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ hNne, one_smul, sub_self]
  have hPrep : Matrix.kronIdMap P (replicateVec z) = 0 :=
    (hP.kronIdMap_eq_zero_iff (replicateVec z)).mpr (replicateVec_mem_consensusSubspace z)
  have hwP_perp : wNorm P xPerp = wNorm P (x (m + 1)) := by
    have h0 : ⟪replicateVec z, Matrix.kronIdMap P (x (m + 1))⟫_ℝ = 0 := by
      rw [inner_kronIdMap_comm hP.isHermitian, hPrep, inner_zero_left]
    simp only [wNorm_def, xPerp, map_sub, hPrep, sub_zero, inner_sub_left, h0, sub_zero]
  have hspecP : lamP * ‖xPerp‖ ^ 2 ≤ wNorm P (x (m + 1)) := by
    rw [← hwP_perp]
    exact secondSmallestEigenvalue_mul_norm_sq_le_wNorm_of_mem_consensusOrth hP hN hxPerp_mem
  have hopt_le : optVal f ≤ stackedObj f (replicateVec z) := by
    rw [stackedObj_replicateVec]; exact optVal_le f z
  have hsmooth := hfg.apply_le_add_inner_add_div_norm_sq (x (m + 1)) (replicateVec z)
  rw [show replicateVec z - x (m + 1) = -xPerp by dsimp only [xPerp]; abel, norm_neg,
    inner_neg_right] at hsmooth
  have hf_lb : stackedObj f (x (m + 1)) - optVal f ≥
      ⟪stackedGrad g (x (m + 1)), xPerp⟫_ℝ - (Mbar / 2) * ‖xPerp‖ ^ 2 := by
    linarith only [hopt_le, hsmooth]
  have hgrad_diff : ⟪stackedGrad g (x (m + 1)), xPerp⟫_ℝ - ⟪stackedGrad g (x m), xPerp⟫_ℝ ≥
      -((c / 2) * Mbar * ‖dx‖ ^ 2) - (Mbar / (2 * c)) * ‖xPerp‖ ^ 2 := by
    have hneg : -⟪stackedGrad g (x (m + 1)) - stackedGrad g (x m), xPerp⟫_ℝ ≤
        Mbar * ‖dx‖ * ‖xPerp‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hfg.lipschitz (x (m + 1)) (x m)) (norm_nonneg xPerp)))
    have hy : 2 * c * (Mbar * ‖dx‖ * ‖xPerp‖) ≤ c ^ 2 * Mbar * ‖dx‖ ^ 2 + Mbar * ‖xPerp‖ ^ 2 :=
      by nlinarith only [sq_nonneg (c * ‖dx‖ - ‖xPerp‖), hfg.nonneg]
    have hmul := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 1 / (2 * c))
    have hl : 1 / (2 * c) * (2 * c * (Mbar * ‖dx‖ * ‖xPerp‖)) = Mbar * ‖dx‖ * ‖xPerp‖ := by
      field_simp [hc.ne']
    have hr : 1 / (2 * c) * (c ^ 2 * Mbar * ‖dx‖ ^ 2 + Mbar * ‖xPerp‖ ^ 2) =
        (c / 2) * Mbar * ‖dx‖ ^ 2 + (Mbar / (2 * c)) * ‖xPerp‖ ^ 2 := by field_simp [hc.ne']
    rw [inner_sub_left] at hneg; linarith only [hneg, hmul, hl, hr]
  have hfo := hAlg.firstOrder_opt hG m
  have hB_cross : ⟪Matrix.kronIdMap Bmat dx, xPerp⟫_ℝ ≤
      (c / 2) * wNorm Bmat dx + (lamB / (2 * c)) * ‖xPerp‖ ^ 2 := by
    have hw := wNorm_nonneg hB.posSemidef (c • dx - xPerp)
    rw [wNorm_sub hB.isHermitian, wNorm_smul, inner_smul_left, conj_trivial,
      inner_kronIdMap_comm hB.isHermitian] at hw
    have h2c : 2 * c * ⟪Matrix.kronIdMap Bmat dx, xPerp⟫_ℝ ≤
        c ^ 2 * wNorm Bmat dx + lamB * ‖xPerp‖ ^ 2 := by
      linarith only [hw, wNorm_le_largestEigenvalue_mul_norm_sq hB.isHermitian xPerp]
    have hmul := mul_le_mul_of_nonneg_left h2c (by positivity : (0 : ℝ) ≤ 1 / (2 * c))
    have hl : 1 / (2 * c) * (2 * c * ⟪Matrix.kronIdMap Bmat dx, xPerp⟫_ℝ) =
        ⟪Matrix.kronIdMap Bmat dx, xPerp⟫_ℝ := by field_simp [hc.ne']
    have hr : 1 / (2 * c) * (c ^ 2 * wNorm Bmat dx + lamB * ‖xPerp‖ ^ 2) =
        (c / 2) * wNorm Bmat dx + (lamB / (2 * c)) * ‖xPerp‖ ^ 2 := by field_simp [hc.ne']
    linarith only [hmul, hl, hr]
  have hη_cross : -(η * ρ * ⟪Matrix.kronIdMap P dx, x (m + 1)⟫_ℝ) ≤
      4 * η ^ 2 * ρ * wNorm P dx + (1 / 16) * ρ * wNorm P (x (m + 1)) := by
    have hw := wNorm_nonneg hP.posSemidef ((4 * η) • dx + (1 / 2 : ℝ) • x (m + 1))
    rw [wNorm_add hP.isHermitian, wNorm_smul, wNorm_smul, map_smul, inner_smul_left,
      inner_smul_right, conj_trivial, inner_kronIdMap_comm hP.isHermitian] at hw
    have hmul := mul_le_mul_of_nonneg_left (show -(4 * η * ⟪Matrix.kronIdMap P dx, x (m + 1)⟫_ℝ) ≤
        16 * η ^ 2 * wNorm P dx + (1 / 4) * wNorm P (x (m + 1)) by linarith only [hw])
      (by positivity : (0 : ℝ) ≤ ρ / 4)
    linarith only [hmul]
  have hK5_dom : 4 * η ^ 2 * ρ * wNorm P dx ≤
      (5 / 2 * (2 + max η 0) * d1 * κ) * wNorm Bmat⁻¹ dx := by
    have hPdx : wNorm P dx ≤ ‖dx‖ ^ 2 := by
      linarith only [wNorm_le_largestEigenvalue_mul_norm_sq hP.isHermitian dx,
        mul_le_mul_of_nonneg_right hPmax (sq_nonneg ‖dx‖)]
    have hwBinv_nn : 0 ≤ wNorm Bmat⁻¹ dx := wNorm_nonneg hB.inv.posSemidef dx
    have h4le5 : 4 * η ^ 2 * ρ * wNorm P dx ≤ 5 * η ^ 2 * ρ * (lamB * wNorm Bmat⁻¹ dx) := by
      have h1 := mul_le_mul_of_nonneg_left
        (hPdx.trans (norm_sq_le_largestEigenvalue_mul_wNorm_inv hB dx))
        (by positivity : 0 ≤ 4 * η ^ 2 * ρ)
      have h2 : 0 ≤ η ^ 2 * ρ * (lamB * wNorm Bmat⁻¹ dx) := by positivity
      linarith only [h1, h2]
    have hd1_ge : ρ ^ 2 * η ^ 2 ≤ d1 := by
      dsimp only [d1, coeffD1]
      linarith only [(by positivity : 0 ≤ Mbar ^ 2 + ρ ^ 2 * σe ^ 2 + σr ^ 2)]
    have hκ_ge : lamB / ρ ≤ κ := by
      dsimp only [κ]; rw [condKappa_def]; dsimp only [lamB, lamP]
      rw [div_le_div_iff₀ hρ (mul_pos hρ hP2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hlamP_le, hρ]) hlamB_nn
    have h2max : 2 ≤ 2 + max η 0 := by linarith only [le_max_right η 0]
    have hκ_nn : 0 ≤ κ := condKappa_nonneg hP hN hB.posSemidef hρ
    have h5d1κ : 5 * (ρ ^ 2 * η ^ 2) * (lamB / ρ) ≤ 5 / 2 * (2 + max η 0) * d1 * κ := by
      calc 5 * (ρ ^ 2 * η ^ 2) * (lamB / ρ) ≤ 5 * d1 * (lamB / ρ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1_ge (by norm_num))
              (div_nonneg hlamB_nn hρ.le)
        _ ≤ 5 * d1 * κ := mul_le_mul_of_nonneg_left hκ_ge
            (mul_nonneg (by norm_num) (coeffD1_nonneg _ _ _ _ _))
        _ ≤ 5 / 2 * (2 + max η 0) * d1 * κ := by
            have hnonneg : 0 ≤ 5 * d1 * κ :=
              mul_nonneg (mul_nonneg (by norm_num) (coeffD1_nonneg _ _ _ _ _)) hκ_nn
            have hfac : (1 : ℝ) ≤ (2 + max η 0) / 2 := by linarith only [h2max]
            linarith only [le_mul_of_one_le_left hnonneg hfac]
    rw [show 5 * η ^ 2 * ρ * (lamB * wNorm Bmat⁻¹ dx) =
        (5 * (ρ ^ 2 * η ^ 2) * (lamB / ρ)) * wNorm Bmat⁻¹ dx by field_simp [hρ.ne']] at h4le5
    exact h4le5.trans (mul_le_mul_of_nonneg_right h5d1κ hwBinv_nn)
  have hlamB_ge : (1 + 2 * c) * (Mbar + 2 * σr + 2 * μe * ρ) ≤ lamB := by
    have hBr' : ((1 / 2 : ℝ) • Bmat - (((1 + 2 * c) * (Mbar + 2 * σr + 2 * μe * ρ)) / 2) • 1 -
        (5 * d1 * c / 12) • Bmat⁻¹).PosSemidef := by
      simpa only [mul_div_assoc, div_mul_eq_mul_div] using hBrange
    exact largestEigenvalue_posDef_ge_of_brange hB
      (by have := coeffD1_nonneg Mbar ρ η σe σr; positivity) hBr'
  have hlamP_abs : (Mbar / 2 + Mbar / (2 * c) + σr / 2 + lamB / (2 * c)) * ‖xPerp‖ ^ 2 ≤
      (3 / 16) * ρ * wNorm P (x (m + 1)) := by
    have h1 : Mbar / 2 + σr / 2 ≤ lamB / (4 * c) := by
      have hge' : (1 + 2 * c) * (Mbar + 2 * σr) ≤ lamB := by
        linarith only [hlamB_ge, (by positivity : 0 ≤ (1 + 2 * c) * (2 * μe * ρ))]
      have hmul := mul_le_mul_of_nonneg_left (show 2 * c * Mbar + 2 * c * σr ≤ lamB by
        nlinarith only [hge', hfg.nonneg, hσr, hc]) (by positivity : (0 : ℝ) ≤ 1 / (4 * c))
      have hl : 1 / (4 * c) * (2 * c * Mbar + 2 * c * σr) = Mbar / 2 + σr / 2 := by
        field_simp [hc.ne']; ring
      linarith only [hmul, hl, (by ring : 1 / (4 * c) * lamB = lamB / (4 * c))]
    have h2 : Mbar / (2 * c) ≤ lamB / (2 * c) := by
      have hMbar := hfg.nonneg
      exact div_le_div_of_nonneg_right (by linarith only [hlamB_ge,
        (by positivity : 0 ≤ 2 * c * Mbar + (1 + 2 * c) * (2 * σr + 2 * μe * ρ))]) (by positivity)
    have hκ_12 : 12 * lamB ≤ c * (ρ * lamP) := by
      have h5 := five_half_kappa_le hP hN hB.isHermitian hc hκ
      have h2max : 2 ≤ 2 + max η 0 := by linarith only [le_max_right η 0]
      have hκ_nn : 0 ≤ κ := condKappa_nonneg hP hN hB.posSemidef hρ
      have hκ12 : κ ≤ c / 12 := by nlinarith only [h5, h2max, hκ_nn]
      dsimp only [κ] at hκ12; rw [condKappa_def] at hκ12
      change lamB / (ρ * lamP) ≤ c / 12 at hκ12
      rw [div_le_div_iff₀ (mul_pos hρ hP2) (by norm_num)] at hκ12; linarith only [hκ12]
    have h3 : (5 / (4 * c)) * lamB ≤ (3 / 16) * (ρ * lamP) := by
      have hmul := mul_le_mul_of_nonneg_left (show 20 * lamB ≤ 3 * (c * (ρ * lamP)) by
        linarith only [hκ_12, hlamB_nn]) (by positivity : (0 : ℝ) ≤ 1 / (16 * c))
      have hl : 1 / (16 * c) * (20 * lamB) = (5 / (4 * c)) * lamB := by field_simp [hc.ne']; ring
      have hr : 1 / (16 * c) * (3 * (c * (ρ * lamP))) = (3 / 16) * (ρ * lamP) := by
        field_simp [hc.ne']
      linarith only [hmul, hl, hr]
    have h5eq : (5 / (4 * c)) * lamB = lamB / (4 * c) + lamB / (2 * c) + lamB / (2 * c) := by
      field_simp [hc.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [h1, h2, h3, h5eq] :
        Mbar / 2 + Mbar / (2 * c) + σr / 2 + lamB / (2 * c) ≤ (3 / 16) * (ρ * lamP))
      (sq_nonneg ‖xPerp‖)
    linarith only [hmul, mul_le_mul_of_nonneg_left hspecP (by positivity : (0 : ℝ) ≤ (3 / 16) * ρ)]
  have hAL_eq : augLag f P ρ (x (m + 1)) (dvar (m + 1)) - stackedObj f (x (m + 1)) =
      ρ * ⟪Matrix.kronIdMap P (dhat (m + 1)), x (m + 1)⟫_ℝ +
        (η * ρ + ρ / 2) * wNorm P (x (m + 1)) := by
    have hd : dvar (m + 1) = dhat (m + 1) + η • x (m + 1) := by
      rw [hAlg.iter.dual m, hAlg.iter.dualHat m, add_sub_cancel_left]
    simp only [augLag_def, hd, map_add, map_smul, smul_add, smul_smul, inner_add_right,
      inner_smul_right, ← wNorm_def]
    rw [real_inner_comm (x (m + 1)) (Matrix.kronIdMap P (dhat (m + 1)))]; ring
  have hfo_inner : ⟪stackedGrad g (x m), xPerp⟫_ℝ =
      -⟪r m, xPerp⟫_ℝ - ⟪Matrix.kronIdMap Bmat dx, xPerp⟫_ℝ -
        ρ * ⟪Matrix.kronIdMap P (dhat (m + 1)), x (m + 1)⟫_ℝ -
        η * ρ * ⟪Matrix.kronIdMap P (x m), x (m + 1)⟫_ℝ -
        ρ * ⟪Matrix.kronIdMap P (e m), x (m + 1)⟫_ℝ := by
    have hfo' : stackedGrad g (x m) +
        (r m + ρ • Matrix.kronIdMap P (dhat (m + 1) + η • x m + e m) +
          Matrix.kronIdMap Bmat dx) = 0 := by rw [← hfo]; dsimp only [dx, Bmat]; abel
    have hP_perp (v : AgentVec N d) : ⟪Matrix.kronIdMap P v, xPerp⟫_ℝ =
        ⟪Matrix.kronIdMap P v, x (m + 1)⟫_ℝ := by
      have h0 : ⟪Matrix.kronIdMap P v, replicateVec z⟫_ℝ = 0 := by
        rw [real_inner_comm, Matrix.inner_kronIdMap_right, hP.isSymm, hPrep, inner_zero_left]
      simp only [xPerp, inner_sub_right, h0, sub_zero]
    rw [eq_neg_of_add_eq_zero_left hfo', inner_neg_left, inner_add_left, inner_add_left,
      inner_smul_left, conj_trivial, hP_perp, map_add, map_add, map_smul, inner_add_left,
      inner_add_left, inner_smul_left, conj_trivial]
    ring
  have hη_P_id : (η * ρ + ρ / 2) * wNorm P (x (m + 1)) -
        η * ρ * ⟪Matrix.kronIdMap P (x m), x (m + 1)⟫_ℝ =
      (ρ / 2) * wNorm P (x (m + 1)) + η * ρ * ⟪Matrix.kronIdMap P dx, x (m + 1)⟫_ℝ := by
    have hw : ⟪Matrix.kronIdMap P (x (m + 1)), x (m + 1)⟫_ℝ = wNorm P (x (m + 1)) := by
      rw [real_inner_comm, ← wNorm_def]
    rw [show Matrix.kronIdMap P dx = Matrix.kronIdMap P (x (m + 1)) - Matrix.kronIdMap P (x m) by
      exact map_sub _ _ _, inner_sub_left, hw]; ring
  have hnoise_lb : -⟪r m, xPerp⟫_ℝ - ρ * ⟪Matrix.kronIdMap P (e m), x (m + 1)⟫_ℝ ≥
      -((1 / 2) * (σr + μe * ρ) * (if m = 0 then 0 else ‖x m - x (m - 1)‖ ^ 2)) -
        (σr / 2) * ‖xPerp‖ ^ 2 - (q / 2 * ρ) * wNorm P (x (m + 1)) := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, hAlg.r_zero, hAlg.e_zero, map_zero, inner_zero_left]
      have := wNorm_nonneg hP.posSemidef (x 1); have hq := coeffQ_pos_of_abs_lt hη
      linarith only [(by positivity : 0 ≤ (σr / 2) * ‖xPerp‖ ^ 2 + (q / 2 * ρ) * wNorm P (x 1))]
    · simp only [hm, ↓reduceIte]
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      set dxp := x m - x (m - 1)
      have hrnorm : ‖r m‖ ≤ σr * ‖dxp‖ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg hσr (norm_nonneg _))
        rw [mul_pow]; exact hAlg.noise.norm_sq_r_le hm1
      have hr1 := norm_sub_inner_le_half_sum_sq (-r m) dxp xPerp hσr (by simpa using hrnorm)
      have he1 := wNorm_P_privacy_bound hP hPmax hρ hη hAlg.noise.nonneg_e (-e m) dxp
        (x (m + 1)) (by simpa using hAlg.noise.norm_sq_e_le hm1)
      rw [inner_neg_left, neg_neg] at hr1
      rw [map_neg, inner_neg_left, neg_mul_neg] at he1
      have hsum_le := add_le_add hr1 he1
      have hrhs : (σr / 2) * (‖dxp‖ ^ 2 + ‖xPerp‖ ^ 2) +
            ((1 / 2) * (coeffMuE η σe * ρ) * ‖dxp‖ ^ 2 + (coeffQ η / 2 * ρ) * wNorm P (x (m + 1))) =
          (1 / 2) * (σr + μe * ρ) * ‖dxp‖ ^ 2 + (σr / 2) * ‖xPerp‖ ^ 2 +
            (q / 2 * ρ) * wNorm P (x (m + 1)) := by dsimp only [μe, q]; ring
      rw [hrhs] at hsum_le; linarith only [hsum_le]
  have hP_rem : ((1 - η + c - q) / 2 - 1 / 16 - 3 / 16) * ρ * wNorm P (x (m + 1)) ≥ 0 := by
    have hcoef : 0 ≤ (1 - η + c - q) / 2 - 1 / 16 - 3 / 16 := by
      have habs := le_abs_self η; dsimp only [q, coeffQ]; linarith only [habs, hc]
    have hw_nn := wNorm_nonneg hP.posSemidef (x (m + 1)); positivity
  have hdx_rem : (c / 2) * (σr + μe * ρ) * ‖dx‖ ^ 2 + (c / 2) * |η| * ρ * wNorm P dx ≥ 0 := by
    have hwP_dx := wNorm_nonneg hP.posSemidef dx; positivity
  have hdxp_sub : (1 / 2) * (σr + μe * ρ) *
        (‖dx‖ ^ 2 - if m = 0 then 0 else ‖x m - x (m - 1)‖ ^ 2) =
      (1 / 2) * (σr + μe * ρ) * ‖dx‖ ^ 2 -
        (1 / 2) * (σr + μe * ρ) * (if m = 0 then 0 else ‖x m - x (m - 1)‖ ^ 2) := by ring
  have hlamP_exp : (Mbar / 2 + Mbar / (2 * c) + σr / 2 + lamB / (2 * c)) * ‖xPerp‖ ^ 2 =
      (Mbar / 2) * ‖xPerp‖ ^ 2 + (Mbar / (2 * c)) * ‖xPerp‖ ^ 2 + (σr / 2) * ‖xPerp‖ ^ 2 +
        (lamB / (2 * c)) * ‖xPerp‖ ^ 2 := by ring
  have hP_rem_exp : ((1 - η + c - q) / 2 - 1 / 16 - 3 / 16) * ρ * wNorm P (x (m + 1)) =
      (ρ / 2) * wNorm P (x (m + 1)) + ((c - η) / 2) * ρ * wNorm P (x (m + 1)) -
        (q / 2 * ρ) * wNorm P (x (m + 1)) - (1 / 16) * ρ * wNorm P (x (m + 1)) -
        (3 / 16) * ρ * wNorm P (x (m + 1)) := by ring
  have hpot_eq : potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m -
        optVal f =
      (augLag f P ρ (x (m + 1)) (dvar (m + 1)) - stackedObj f (x (m + 1))) +
        (stackedObj f (x (m + 1)) - optVal f) +
        (5 / 2 * (2 + max η 0) * d1 * κ) * wNorm Bmat⁻¹ dx +
        (1 / 2) * (σr + μe * ρ) * ‖dx‖ ^ 2 +
        (c / 2) * wNorm Bmat dx + (c / 2) * Mbar * ‖dx‖ ^ 2 +
        (c / 2) * (σr + μe * ρ) * ‖dx‖ ^ 2 + (c / 2) * |η| * ρ * wNorm P dx +
        ((c - η) / 2) * ρ * wNorm P (x (m + 1)) := by
    rw [potentialSeq_def]; dsimp only [dx, Bmat, κ, d1, μe]; ring
  rw [hpot_eq, hAL_eq, hdxp_sub]; rw [hlamP_exp] at hlamP_abs; rw [hP_rem_exp] at hP_rem
  linarith only [hf_lb, hgrad_diff, hfo_inner, hη_P_id, hB_cross, hη_cross, hK5_dom,
    hlamP_abs, hnoise_lb, hP_rem, hdx_rem]

/-- Uniform lower bound `optVal f ≤ potentialSeq ... k` for all `k ≥ 0`. -/
theorem repaired_lemma4_ge_optVal {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr c : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    [IsLowerBoundedObj f]
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) (k : ℕ) :
    optVal f ≤
      potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k := by
  have hsum_nonneg : ∀ T : ℕ, 0 ≤ ∑ m ∈ Finset.range (T + 1),
      (potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m - optVal f) := by
    have hstep_tele : ∀ T : ℕ, (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖x (T + 1) - x T‖ ^ 2 ≤
        ∑ m ∈ Finset.range (T + 1),
          (potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m -
            optVal f) := by
      intro T; induction T with
      | zero =>
        simpa using potentialSeq_sub_optVal_step hN hP hPmax hfg hG hB hρ hη hc hκ hBrange hAlg 0
      | succ T ih =>
        have hT := potentialSeq_sub_optVal_step hN hP hPmax hfg hG hB hρ hη hc hκ hBrange
          hAlg (T + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hT
        rw [Finset.sum_range_succ]; linarith only [ih, hT]
    intro T; have hσr := hAlg.noise.nonneg_r; have hμe := coeffMuE_nonneg_of_abs_lt hη σe
    exact (by positivity : 0 ≤ (1 / 2) * (σr + coeffMuE η σe * ρ) * ‖x (T + 1) - x T‖ ^ 2).trans
      (hstep_tele T)
  by_contra hlt; push Not at hlt
  let δ := optVal f - potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hmono : ∀ m, k ≤ m →
      potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m ≤
        potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hd0 := congrArg (Matrix.kronIdMap P) hAlg.d_zero_eq
      have hdec := repaired_lemma3_nonpos hN hP hPmax hfg hG hB hρ hη hc hκ hBrange
        hAlg.iter hAlg.noise hd0 (by omega : 1 ≤ m + 1)
      simpa only [Nat.add_sub_cancel] using hdec.trans ih
  let S := ∑ m ∈ Finset.range k,
    (potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m - optVal f)
  obtain ⟨M, hM⟩ := exists_nat_gt (S / δ)
  have hMδ : S < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
  have hsplit : ∑ m ∈ Finset.range (k + M + 1),
        (potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m - optVal f) =
      S + ∑ m ∈ Finset.Ico k (k + M + 1),
        (potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m - optVal f) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ k + M + 1)]
  have htail : ∑ m ∈ Finset.Ico k (k + M + 1),
        (potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m - optVal f) ≤
      -((M + 1 : ℝ) * δ) := by
    have hle : ∀ m ∈ Finset.Ico k (k + M + 1),
        potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m - optVal f ≤
          -δ := fun m hm ↦ by linarith only [hmono m (Finset.mem_Ico.mp hm).1]
    have hsum := Finset.sum_le_sum hle
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    rw [show ((k + M + 1 - k : ℕ) : ℝ) = (M + 1 : ℝ) by
      rw [show k + M + 1 - k = M + 1 by omega]; push_cast; ring] at hsum
    linarith only [hsum]
  exact (by linarith only [hsplit, htail, hMδ, hδ] : ∑ m ∈ Finset.range (k + M + 1),
      (potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar m -
        optVal f) < 0).not_ge (hsum_nonneg (k + M))

/-- Initial potential bound in `G`-weighted norm for `potentialSeq ... 0`. -/
theorem repaired_lemma4_init_wNorm_G {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    {Mbar α β ρ η σe σr c : ℝ} (hMbar : 0 ≤ Mbar)
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) :
    potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar 0 ≤
      stackedObj f (x 1) + (2 + (3 / 4) * c) * wNorm (matG α β P) (stackedGrad g 0) := by
  set Bmat := matB α β ρ P; set κ := condKappa hP.isHermitian hN hB.isHermitian ρ
  set d1 := coeffD1 Mbar ρ η σe σr; set μe := coeffMuE η σe
  have hμe : 0 ≤ μe := coeffMuE_nonneg_of_abs_lt hη σe
  have hσr : 0 ≤ σr := hAlg.noise.nonneg_r
  have hκ_mul := five_half_kappa_le hP hN hB.isHermitian hc hκ
  have hAL1 : augLag f P ρ (x 1) (dvar 1) =
      stackedObj f (x 1) + (3 / 2 + η) * ρ * wNorm P (x 1) := by
    rw [augLag_def, hAlg.d_one, map_smul, smul_smul, inner_smul_right, ← wNorm_def]; ring
  have hpot0 : potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar 0 =
      stackedObj f (x 1) + (3 / 2 + η / 2 + (c / 2) * (1 + |η|)) * ρ * wNorm P (x 1) +
        (5 / 2 * (2 + max η 0) * d1 * κ) * wNorm Bmat⁻¹ (x 1) +
        ((1 / 2) * (σr + μe * ρ) + (c / 2) * (Mbar + σr + μe * ρ)) * ‖x 1‖ ^ 2 +
        (c / 2) * wNorm Bmat (x 1) := by
    rw [potentialSeq_def, zero_add, hAL1, show x 1 - x 0 = x 1 by rw [hAlg.x_zero, sub_zero]]
    dsimp only [Bmat, κ, d1, μe]; ring
  have hκ_x1 : (5 / 2 * (2 + max η 0) * d1 * κ) * wNorm Bmat⁻¹ (x 1) ≤
      (5 * d1 * c / 12) * wNorm Bmat⁻¹ (x 1) := by
    linarith only [mul_le_mul_of_nonneg_right hκ_mul
      (mul_nonneg (coeffD1_nonneg Mbar ρ η σe σr) (wNorm_nonneg hB.inv.posSemidef (x 1)))]
  have hnorm_x1 : ((1 / 2) * (σr + μe * ρ) + (c / 2) * (Mbar + σr + μe * ρ)) * ‖x 1‖ ^ 2 ≤
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * μe * ρ)) * ‖x 1‖ ^ 2 := by
    have hdiff : (1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * μe * ρ) -
        ((1 / 2) * (σr + μe * ρ) + (c / 2) * (Mbar + σr + μe * ρ)) =
        ((1 + c) / 2) * Mbar + (1 / 2 + (3 / 2) * c) * σr + (1 / 2 + (3 / 2) * c) * (μe * ρ) :=
      by ring
    linarith only [mul_le_mul_of_nonneg_right (sub_nonneg.mp (hdiff ▸
      (by positivity : 0 ≤ ((1 + c) / 2) * Mbar + (1 / 2 + (3 / 2) * c) * σr +
        (1 / 2 + (3 / 2) * c) * (μe * ρ)))) (sq_nonneg ‖x 1‖)]
  have hBrange_x1 : (5 * d1 * c / 12) * wNorm Bmat⁻¹ (x 1) +
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * μe * ρ)) * ‖x 1‖ ^ 2 ≤
      (1 / 2) * wNorm Bmat (x 1) := by
    have hw := wNorm_nonneg hBrange (x 1)
    rw [wNorm_sub_matrix, wNorm_sub_matrix, wNorm_smul_matrix, wNorm_smul_matrix,
      wNorm_smul_matrix, wNorm_one] at hw; linarith only [hw]
  have hcoefP : (3 / 2 + η / 2 + (c / 2) * (1 + |η|)) * ρ * wNorm P (x 1) ≤
      (2 + (3 / 4) * c) * (ρ * wNorm P (x 1)) := by
    have habs := abs_lt.mp hη
    linarith only [mul_le_mul_of_nonneg_right (show 3 / 2 + η / 2 + (c / 2) * (1 + |η|) ≤
        2 + (3 / 4) * c by nlinarith only [hη, habs.1, habs.2, hc])
      (mul_nonneg hρ.le (wNorm_nonneg hP.posSemidef (x 1)))]
  have hcoefB : (1 / 2 + c / 2) * wNorm Bmat (x 1) ≤ (2 + (3 / 4) * c) * wNorm Bmat (x 1) :=
    mul_le_mul_of_nonneg_right (by linarith only [hc]) (wNorm_nonneg hB.posSemidef (x 1))
  have hw_G : (2 + (3 / 4) * c) * (ρ * wNorm P (x 1)) + (2 + (3 / 4) * c) * wNorm Bmat (x 1) =
      (2 + (3 / 4) * c) * wNorm (matG α β P) (stackedGrad g 0) := by
    have hinv : wNorm Bmat (x 1) + ρ * wNorm P (x 1) = wNorm (matG α β P)⁻¹ (x 1) := by
      rw [← wNorm_smul_matrix, ← wNorm_add_matrix, matB_add_smul_eq_inv_matG]
    have hx1 : wNorm (matG α β P)⁻¹ (x 1) = wNorm (matG α β P) (stackedGrad g 0) := by
      rw [hAlg.x_one, wNorm_neg, wNorm_def, wNorm_def, ← LinearMap.comp_apply,
        ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG, Matrix.kronIdMap_id, LinearMap.id_apply,
        real_inner_comm]
    rw [← mul_add, add_comm (ρ * wNorm P (x 1)), hinv, hx1]
  linarith only [hpot0, hκ_x1, hnorm_x1, hBrange_x1, hcoefP, hcoefB, hw_G,
    (by ring : (1 / 2) * wNorm Bmat (x 1) + (c / 2) * wNorm Bmat (x 1) =
      (1 / 2 + c / 2) * wNorm Bmat (x 1))]

/-- Initial potential bound in Euclidean norm squared for `potentialSeq ... 0`. -/
theorem repaired_lemma4_init_norm_sq {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    {Mbar α β ρ η σe σr c : ℝ} (hMbar : 0 < Mbar)
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) :
    potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar 0 ≤
      stackedObj f (x 1) +
        (2 + c) / ((1 + 2 * c) * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) *
          ‖stackedGrad g 0‖ ^ 2 := by
  have hwG := repaired_lemma4_init_wNorm_G (f := f) hN hP hMbar.le hG hB hρ hη hc hκ hBrange hAlg
  set y : AgentVec N d := stackedGrad g 0; set μe := coeffMuE η σe
  set R : ℝ := (1 + 2 * c) * (Mbar + 2 * σr + 2 * μe * ρ)
  have hμe : 0 ≤ μe := coeffMuE_nonneg_of_abs_lt hη σe; have hσr : 0 ≤ σr := hAlg.noise.nonneg_r
  have hR_pos : 0 < R := mul_pos (by linarith only [hc]) (by positivity)
  have hwG_nn : 0 ≤ wNorm (matG α β P) y := wNorm_nonneg hG.posSemidef y
  have hle_2c : (2 + (3 / 4) * c) * wNorm (matG α β P) y ≤ (2 + c) * wNorm (matG α β P) y :=
    mul_le_mul_of_nonneg_right (by linarith only [hc]) hwG_nn
  have hGinv_psd : ((matG α β P)⁻¹ - R • 1).PosSemidef := by
    set K : ℝ := 5 * coeffD1 Mbar ρ η σe σr * c / 12
    have hK_nn : 0 ≤ K := by have := coeffD1_nonneg Mbar ρ η σe σr; positivity
    have hmat_eq : (matG α β P)⁻¹ - R • 1 =
        (2 : ℝ) • (((1 / 2 : ℝ) • matB α β ρ P - (R / 2) • 1 - K • (matB α β ρ P)⁻¹) +
          K • (matB α β ρ P)⁻¹) + ρ • P := by
      rw [← matB_add_smul_eq_inv_matG (ρ := ρ)]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hBhalf_psd :
        ((1 / 2 : ℝ) • matB α β ρ P - (R / 2) • 1 - K • (matB α β ρ P)⁻¹).PosSemidef := by
      rwa [show R / 2 = (1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * μe * ρ) by dsimp only [R]; ring]
    rw [hmat_eq]
    exact ((hBhalf_psd.add (hB.inv.posSemidef.smul hK_nn)).smul (by norm_num)).add
      (hP.posSemidef.smul hρ.le)
  set u : AgentVec N d := Matrix.kronIdMap (matG α β P) y
  have hw_Ginv_u : wNorm (matG α β P)⁻¹ u = wNorm (matG α β P) y := by
    rw [wNorm_def, wNorm_def]; dsimp only [u]
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, inv_matG_mul_matG hG, Matrix.kronIdMap_id,
      LinearMap.id_apply, real_inner_comm]
  have hRu : R * ‖u‖ ^ 2 ≤ wNorm (matG α β P) y := by
    have hw := wNorm_nonneg hGinv_psd u
    rw [wNorm_sub_matrix, wNorm_smul_matrix, wNorm_one, hw_Ginv_u] at hw; linarith only [hw]
  have hcs : wNorm (matG α β P) y ^ 2 ≤ ‖y‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [wNorm_def]
    calc ⟪y, u⟫_ℝ ^ 2 ≤ |⟪y, u⟫_ℝ| ^ 2 := (sq_abs _).symm.le
      _ ≤ (‖y‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y u) 2
      _ = ‖y‖ ^ 2 * ‖u‖ ^ 2 := by ring
  have hwG_bnd : wNorm (matG α β P) y ≤ (1 / R) * ‖y‖ ^ 2 := by
    rcases eq_or_lt_of_le hwG_nn with hw0 | hw_pos
    · rw [← hw0]; positivity
    · have hRsq : R * wNorm (matG α β P) y ^ 2 ≤ ‖y‖ ^ 2 * wNorm (matG α β P) y := by
        calc R * wNorm (matG α β P) y ^ 2 ≤ R * (‖y‖ ^ 2 * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs hR_pos.le
          _ = ‖y‖ ^ 2 * (R * ‖u‖ ^ 2) := by ring
          _ ≤ ‖y‖ ^ 2 * wNorm (matG α β P) y := mul_le_mul_of_nonneg_left hRu (sq_nonneg _)
      have hRw : R * wNorm (matG α β P) y ≤ ‖y‖ ^ 2 := by nlinarith only [hRsq, hw_pos]
      calc wNorm (matG α β P) y = (1 / R) * (R * wNorm (matG α β P) y) := by
            field_simp [hR_pos.ne']
        _ ≤ (1 / R) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hRw (by positivity)
  have hmul_2c : (2 + c) * wNorm (matG α β P) y ≤ ((2 + c) / R) * ‖y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hwG_bnd (by linarith only [hc] : 0 ≤ 2 + c)
    calc (2 + c) * wNorm (matG α β P) y ≤ (2 + c) * ((1 / R) * ‖y‖ ^ 2) := hmul
      _ = ((2 + c) / R) * ‖y‖ ^ 2 := by ring
  linarith only [hwG, hle_2c, hmul_2c]

/-- Uniform lower boundedness of `potentialSeq` by `optVal f` together with initial energy bounds
in both `G`-norm and Euclidean norm. -/
theorem repaired_lemma4 {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian ≤ 1)
    {Mbar α β ρ η σe σr c : ℝ}
    (hfg : TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g))
    [IsLowerBoundedObj f] (hMbar : 0 < Mbar)
    (hG : (matG α β P).PosDef) (hB : (matB α β ρ P).PosDef) (hρ : 0 < ρ)
    (hη : |η| < 1 / 2) (hc : 0 < c)
    (hκ : condKappa hP.isHermitian hN hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian hN η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))
    (hBrange : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) • 1 -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef)
    {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r) :
    (∀ k : ℕ, optVal f ≤
        potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar k) ∧
      potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar 0 ≤
        stackedObj f (x 1) + (2 + (3 / 4) * c) * wNorm (matG α β P) (stackedGrad g 0) ∧
      potentialSeq f hP.isHermitian hN hB.isHermitian Mbar ρ η σe σr c x dvar 0 ≤
        stackedObj f (x 1) +
          (2 + c) / ((1 + 2 * c) * (Mbar + 2 * σr + 2 * coeffMuE η σe * ρ)) *
            ‖stackedGrad g 0‖ ^ 2 :=
  ⟨repaired_lemma4_ge_optVal hN hP hPmax hfg hG hB hρ hη hc hκ hBrange hAlg,
    repaired_lemma4_init_wNorm_G hN hP hMbar.le hG hB hρ hη hc hκ hBrange hAlg,
    repaired_lemma4_init_norm_sq hN hP hMbar hG hB hρ hη hc hκ hBrange hAlg⟩

end RepairedLemma4

end Papers.arxiv_2602_22670
