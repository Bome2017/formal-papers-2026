module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Papers.arxiv_2607_07572.Defs
public import Papers.arxiv_2607_07572.UpperBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Papers.arxiv_2607_07572.LambdaBounds
import Papers.arxiv_2607_07572.LowerBounds
import Papers.arxiv_2607_07572.TheoremLowerBound
import Papers.arxiv_2607_07572.UnambiguousDiscrimination

/-!
# Multi-Copy Quantum Examples: Propositions 8–9 and Concrete Non-Vacuity Witnesses

This module formalizes Section 5 (`main.tex:417-494`) of `arXiv:2607.07572`, covering the
Gershgorin eigenvalue lower bound for tensor-power Gram matrices Eq. (460), multi-copy
learnability of finite domains (Proposition 8), and multi-copy unlearnability of a VC-dimension 1
class on the qubit unit sphere (Proposition 9, Eq. 484), together with concrete non-degenerate
joint non-vacuity witnesses for the paper's headline theorems.

## Main definitions

* `unitSphereQubit`: the unit sphere `S(ℂ²)` of pure qubit states.
* `spherePointClass`: the 2-concept VC-dimension 1 class `{1_{|0⟩}, 1_{S(ℂ²) \ {|0⟩}}}` used in
  Proposition 9 (`main.tex:481`).

## Main results

* `minEigenvalue_tensorPower_gram_ge`: **Eq. (460)** (`main.tex:460`), proving via Gershgorin's
  circle theorem (`PaperLib.LinearAlgebra.Matrix.GershgorinDisc`) that
  `λ_min(G^{(k)}) ≥ 1 - (N - 1) * M^k`.
* `proposition_multicopy_finite_domain`: **Proposition 8** (`main.tex:433-470`), proving that
  every concept class on a finite domain of `N ≥ 1` pairwise non-collinear unit states is
  `k`-copy quantum PAC-learnable with `k = O(ln |X| / (-ln M))` and
  `t(ε, δ) = O((d + ln(1 / δ)) / ε)`.
* `opposite_pair_kCopy_lower_bound`: **Eq. (484)** (`main.tex:484`), the quantitative `k`-copy
  opposite-pair fidelity lower bound.
* `proposition_multicopy_unlearnable`: **Proposition 9** (`main.tex:476-488`), proving that
  `spherePointClass` has `evcDim = 1`, `F = 1`, and is not `k`-copy quantum PAC-learnable for
  any schedule `k : ℝ → ℝ → ℕ`.
* `qubit_two_state_joint_witness`: concrete non-degenerate witness on `X = {|0⟩, |+⟩}` verifying
  joint satisfiability of the hypotheses of Propositions 1, 2, 4, 5, 6, 8, Lemmas 1–2, and
  Theorems 1–2.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset MeasureTheory Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Eq. (460): Gershgorin circle bound for tensor-power Gram matrices -/

/-- **Eq. (460) (`main.tex:460`)**: for `N ≥ 2` unit states `ψ : Fin N → EuclideanSpace ℂ ι`
and any `k : ℕ`, letting `M = max_{i ≠ j} |⟨ψ_i | ψ_j⟩|` and `G^{(k)}_{i, j} = ⟨ψ_i | ψ_j⟩^k`,
Gershgorin's circle theorem yields `1 - (N - 1) * M^k ≤ λ_min(G^{(k)})`. -/
theorem minEigenvalue_tensorPower_gram_ge {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 2 ≤ N) {ψ : Fin N → EuclideanSpace ℂ ι} (hψ : ∀ i, ‖ψ i‖ = 1) (k : ℕ) :
    have : NeZero N := ⟨by omega⟩
    let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hoff : offDiag.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [offDiag, Fin.ext_iff]⟩
    let M : ℝ := offDiag.sup' hoff fun p => ‖inner ℂ (ψ p.1) (ψ p.2)‖
    let ψk : Fin N → EuclideanSpace ℂ (Fin k → ι) := fun i => vecTensorPower k (ψ i)
    1 - ((N : ℝ) - 1) * M ^ k ≤
      minEigenvalue (stateGramMatrix_posSemidef ψk).isHermitian := by
  intro _ offDiag hoff M ψk
  set hGk := (stateGramMatrix_posSemidef ψk).isHermitian
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEigenvalue hGk
  -- Exhibit `minEigenvalue hGk` as an eigenvalue of `Matrix.toLin' (stateGramMatrix ψk)`.
  let v : Fin N → ℂ := (hGk.eigenvectorBasis i₀).ofLp
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm : ‖hGk.eigenvectorBasis i₀‖ = 1 := hGk.eigenvectorBasis.orthonormal.1 i₀
    have h0norm : ‖hGk.eigenvectorBasis i₀‖ = 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, EuclideanSpace.norm_sq_eq]
      simp [v, h0]
    linarith
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (stateGramMatrix ψk))
      ((minEigenvalue hGk : ℝ) : ℂ) := by
    have hmul : Matrix.toLin' (stateGramMatrix ψk) v =
        ((minEigenvalue hGk : ℝ) : ℂ) • v := by
      rw [Matrix.toLin'_apply, ← hi₀]
      simpa [v] using hGk.mulVec_eigenvectorBasis i₀
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hmul, hv_ne⟩
  -- Apply Gershgorin's circle theorem (`PaperLib.LinearAlgebra.Matrix.GershgorinDisc`).
  obtain ⟨i, hi_disc⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue heig
  rw [Matrix.mem_gershgorinDisc_iff, Matrix.offDiagRowSum_def] at hi_disc
  have hdiag : stateGramMatrix ψk i i = 1 := by
    rw [stateGramMatrix_apply, inner_vecTensorPower, inner_self_eq_norm_sq_to_K, hψ i]
    norm_num
  have hnorm_lhs : ‖((minEigenvalue hGk : ℝ) : ℂ) - stateGramMatrix ψk i i‖ =
      |minEigenvalue hGk - 1| := by
    rw [hdiag, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hoff_le : ∑ j ∈ Finset.univ.erase i, ‖stateGramMatrix ψk i j‖ ≤
      ((N : ℝ) - 1) * M ^ k := by
    have hterm : ∀ j ∈ Finset.univ.erase i, ‖stateGramMatrix ψk i j‖ ≤ M ^ k := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [stateGramMatrix_apply, inner_vecTensorPower, norm_pow]
      have hleM : ‖inner ℂ (ψ i) (ψ j)‖ ≤ M :=
        Finset.le_sup' (f := fun p : Fin N × Fin N => ‖inner ℂ (ψ p.1) (ψ p.2)‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
      exact pow_le_pow_left₀ (norm_nonneg _) hleM k
    calc
      ∑ j ∈ Finset.univ.erase i, ‖stateGramMatrix ψk i j‖ ≤
          ∑ _j ∈ Finset.univ.erase i, M ^ k := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * M ^ k := by simp [nsmul_eq_mul]
      _ = ((N : ℝ) - 1) * M ^ k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hnorm_lhs] at hi_disc
  have habs := neg_le_abs (minEigenvalue hGk - 1)
  linarith

/-! ### Proposition 8: Multi-copy PAC learnability of finite domains -/

/-- Helper: positive minimum Gram eigenvalue implies linear independence of the state family. -/
private theorem linearIndependent_of_minEigenvalue_pos {ι : Type*} [Fintype ι]
    {N : ℕ} [NeZero N] {ψ : Fin N → EuclideanSpace ℂ ι}
    (hpos : 0 < minEigenvalue (stateGramMatrix_posSemidef ψ).isHermitian) :
    LinearIndependent ℂ ψ := by
  set hG := (stateGramMatrix_posSemidef ψ).isHermitian
  have hpsd := (le_minEigenvalue_iff_posSemidef hG (minEigenvalue hG)).mp le_rfl
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hq := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg c)).1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul, star_dotProduct_gram_mulVec, hc, norm_zero,
    zero_pow (by norm_num)] at hq
  have hdot : (star c ⬝ᵥ c).re = ∑ i : Fin N, ‖c i‖ ^ 2 := by
    have h1 : star c ⬝ᵥ c = ∑ i : Fin N, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm (starRingEnd ℂ _),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [hdot] at hq
  have hsum_le : ∑ i : Fin N, ‖c i‖ ^ 2 ≤ 0 := by nlinarith
  have hsum0 : ∑ i : Fin N, ‖c i‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  intro i
  have hi0 : ‖c i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)

/-- Transport a `1`-copy learner on `Set.range (vecTensorPower k ∘ ψ)` to a `k`-copy learner on
`Set.range ψ`. -/
private theorem isKCopyQuantumPACLearnerFor_of_tensorPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N k t : ℕ} {ψ : Fin N → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1)
    {C : ConceptClass (Set.range ψ) Bool} {ε δ : ℝ}
    (eK : Set.range ψ ≃ Set.range (fun i => vecTensorPower k (ψ i)))
    (heK : ∀ i : Fin N, eK ⟨ψ i, ⟨i, rfl⟩⟩ = ⟨vecTensorPower k (ψ i), ⟨i, rfl⟩⟩)
    (hlearn : IsQuantumPACLearnerFor
      (hX := by rintro _ ⟨i, rfl⟩; rw [norm_vecTensorPower, hψ i, one_pow])
      t ε δ { fun y => c (eK.symm y) | c ∈ C }) :
    IsKCopyQuantumPACLearnerFor (hX := by rintro _ ⟨i, rfl⟩; exact hψ i) k t ε δ C := by
  classical
  obtain ⟨L, hL⟩ := isQuantumPACLearnerFor_iff.mp hlearn
  let LK : KCopyQuantumLearner (Set.range ψ) k t :=
    { Outcome := L.Outcome
      measurableSpace := L.measurableSpace
      decode := fun ω x => L.decode ω (eK x)
      measurable_eval := fun x => L.measurable_eval (eK x)
      prob := L.prob
      isProb := L.isProb
      effect := L.effect
      effect_posSemidef := L.effect_posSemidef
      effect_compl := L.effect_compl
      prob_eq_trace := L.prob_eq_trace }
  refine isKCopyQuantumPACLearnerFor_iff.mpr ⟨LK, fun D c hc => ?_⟩
  -- Push `D` forward along `eK` to `Dk : FinDist (Set.range ψk)`.
  have hsum_push : ∑ y ∈ D.supp.image eK, D.prob (eK.symm y) = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => eK.injective h)]
    simp only [Equiv.symm_apply_apply]
    exact D.sum_prob
  let Dk : FinDist (Set.range (fun i => vecTensorPower k (ψ i))) :=
    FinDist.ofFinsetWeights (D.supp.image eK) (fun y => D.prob (eK.symm y))
      (fun y _ => D.prob_nonneg _) hsum_push
  have hDk_supp : Dk.supp ⊆ D.supp.image eK := FinDist.ofFinsetWeights_supp_subset _ _
  have hDk_prob : ∀ y ∈ D.supp.image eK, Dk.prob y = D.prob (eK.symm y) := fun y hy => by
    dsimp only [Dk]; rw [FinDist.ofFinsetWeights_prob, ite_eq_left hy]
  have hstate_eq : exampleState Dk (fun y => c (eK.symm y)) = kCopyExampleState k D c := by
    rw [exampleState_eq_sum_of_subset Dk hDk_supp, kCopyExampleState_eq_sum,
      Finset.sum_image (fun _ _ _ _ h => eK.injective h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hy : eK x ∈ D.supp.image eK := Finset.mem_image_of_mem eK hx
    rw [hDk_prob (eK x) hy, Equiv.symm_apply_apply]
    obtain ⟨i, hi⟩ := x.2
    have hx_eq : x = ⟨ψ i, ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
    rw [hx_eq, heK i]
  have hdist_eq : ∀ ω : L.Outcome,
      Dk.conceptDist (L.decode ω) (fun y => c (eK.symm y)) = D.conceptDist (LK.decode ω) c := by
    intro ω
    rw [Dk.conceptDist_eq_sum_of_subset hDk_supp, D.conceptDist_eq_sum_of_subset Subset.rfl,
      Finset.sum_image (fun _ _ _ _ h => eK.injective h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hy : eK x ∈ D.supp.image eK := Finset.mem_image_of_mem eK hx
    rw [hDk_prob (eK x) hy, Equiv.symm_apply_apply]
  have hbound := hL Dk (fun y => c (eK.symm y)) ⟨c, hc, rfl⟩
  have hevent : {ω : L.Outcome | ε < Dk.conceptDist (L.decode ω) (fun y => c (eK.symm y))} =
      {ω : L.Outcome | ε < D.conceptDist (LK.decode ω) c} := by
    ext ω; simp [hdist_eq ω]
  rw [hevent] at hbound
  have hprob_eq : ∀ (ρ₁ ρ₂ : Matrix (Fin t → (Fin k → ι) × Bool) (Fin t → (Fin k → ι) × Bool) ℂ)
      (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂),
      ρ₁ = ρ₂ → L.prob ρ₁ h₁ = L.prob ρ₂ h₂ := by
    rintro _ _ _ _ rfl; rfl
  change (L.prob (matrixTensorPower t (kCopyExampleState k D c)) _
    {ω : L.Outcome | ε < D.conceptDist (LK.decode ω) c}).toReal ≤ δ
  rw [hprob_eq _ _ _ _ (congrArg (matrixTensorPower t) hstate_eq.symm)]
  exact hbound

/-- **Proposition 8 (`main.tex:433-470`)**: for any finite domain `X = Set.range ψ` of `N ≥ 1`
pairwise non-collinear unit states (`|⟨ψ_i | ψ_j⟩| < 1` for `i ≠ j`) and any concept class
`C : ConceptClass X Bool`, there exists a constant copy count `k` (`1 ≤ k`, with
`k ≤ ⌈ln(2 N) / (-ln M)⌉₊` when `M = max_{i ≠ j} |⟨ψ_i | ψ_j⟩| > 0`, and `k = 1` when `M = 0`)
such that `C` is `k`-copy quantum PAC-learnable with finite VC-dimension and sample complexity
`t(ε, δ) ≤ 2 * upperBoundC * (evcDim C + ln(1 / δ)) / ε`. -/
theorem proposition_multicopy_finite_domain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] {ψ : Fin N → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) (hdistinct : ∀ i j : Fin N, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖ < 1)
    (C : ConceptClass (Set.range ψ) Bool) :
    let X : Set (EuclideanSpace ℂ ι) := Set.range ψ
    let hX : ∀ x ∈ X, ‖x‖ = 1 := by rintro _ ⟨i, rfl⟩; exact hψ i
    let M : ℝ :=
      if hN : 2 ≤ N then
        let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 ≠ p.2
        have hoff : offDiag.Nonempty :=
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [offDiag, Fin.ext_iff]⟩
        offDiag.sup' hoff fun p => ‖inner ℂ (ψ p.1) (ψ p.2)‖
      else 0
    let k : ℕ := if 0 < M then max 1 ⌈Real.log (2 * (N : ℝ)) / (-Real.log M)⌉₊ else 1
    (1 ≤ k ∧ (0 < M → (k : ℝ) ≤ Real.log (2 * (N : ℝ)) / (-Real.log M) + 1)) ∧
    IsKCopyQuantumPACLearnable hX (fun _ _ => k) C ∧
    HasFiniteVCDim C ∧
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 →
      ∃ t : ℕ, IsKCopyQuantumPACLearnerFor hX k t ε δ C ∧
        (t : ℝ≥0∞) ≤ ENNReal.ofReal (2 * upperBoundC) *
          (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε) := by
  classical
  intro X hX M k
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    by_contra hne
    have hlt := hdistinct i j hne
    rw [hij, inner_self_eq_norm_sq_to_K, hψ j] at hlt
    norm_num at hlt
  let ψk : Fin N → EuclideanSpace ℂ (Fin k → ι) := fun i => vecTensorPower k (ψ i)
  have hψk_norm : ∀ i, ‖ψk i‖ = 1 := fun i => by
    simp [ψk, norm_vecTensorPower, hψ i]
  set hGk := (stateGramMatrix_posSemidef ψk).isHermitian
  -- Step 1: prove `1 ≤ k`, the `O(ln(2N) / (-ln M))` bound, and `1 / 2 ≤ λ_min(G^{(k)})`.
  have hk_ge1 : 1 ≤ k := by
    dsimp only [k]
    split_ifs <;> omega
  have hM_lt1 : M < 1 := by
    dsimp only [M]
    split_ifs with hN
    · refine (Finset.sup'_lt_iff _).mpr fun p hp => ?_
      exact hdistinct p.1 p.2 (Finset.mem_filter.mp hp).2
    · norm_num
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    split_ifs with hN
    · exact le_trans (norm_nonneg _)
        (Finset.le_sup' (f := fun p : Fin N × Fin N => ‖inner ℂ (ψ p.1) (ψ p.2)‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩, ⟨1, by omega⟩),
            by simp [Fin.ext_iff]⟩))
    · exact le_rfl
  have hk_bound : 0 < M → (k : ℝ) ≤ Real.log (2 * (N : ℝ)) / (-Real.log M) + 1 := by
    intro hMpos
    have hN2 : 2 ≤ N := by
      by_contra hlt
      have hM0 : M = 0 := by dsimp only [M]; rw [dite_eq_right hlt]
      linarith
    have hneglog : 0 < -Real.log M := neg_pos.mpr (Real.log_neg hMpos hM_lt1)
    have hlog2N : 0 < Real.log (2 * (N : ℝ)) := by
      have h2N : (1 : ℝ) < 2 * (N : ℝ) := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      exact Real.log_pos h2N
    have hq_pos : 0 < Real.log (2 * (N : ℝ)) / (-Real.log M) := div_pos hlog2N hneglog
    have hceil_pos : 1 ≤ ⌈Real.log (2 * (N : ℝ)) / (-Real.log M)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    have hk_eq : k = ⌈Real.log (2 * (N : ℝ)) / (-Real.log M)⌉₊ := by
      dsimp only [k]; rw [ite_eq_left hMpos, max_eq_right hceil_pos]
    rw [hk_eq]
    exact (Nat.ceil_lt_add_one hq_pos.le).le
  have hlam_ge_half : (1 / 2 : ℝ) ≤ minEigenvalue hGk := by
    by_cases hN2 : 2 ≤ N
    · have hgersh := minEigenvalue_tensorPower_gram_ge hN2 hψ k
      dsimp only at hgersh
      have hMeq : M = (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).sup'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
          fun p => ‖inner ℂ (ψ p.1) (ψ p.2)‖ := by
        dsimp only [M]; rw [dite_eq_left hN2]
      rw [← hMeq] at hgersh
      have hterm_le : ((N : ℝ) - 1) * M ^ k ≤ 1 / 2 := by
        by_cases hMpos : 0 < M
        · have hneglog : 0 < -Real.log M := neg_pos.mpr (Real.log_neg hMpos hM_lt1)
          have hk_ge : Real.log (2 * (N : ℝ)) / (-Real.log M) ≤ (k : ℝ) := by
            dsimp only [k]; rw [ite_eq_left hMpos]
            exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
          have hmul : Real.log (2 * (N : ℝ)) ≤ (k : ℝ) * (-Real.log M) :=
            (div_le_iff₀ hneglog).mp hk_ge
          have hMk_le : M ^ k ≤ 1 / (2 * (N : ℝ)) := by
            have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by
              have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              positivity
            rw [← Real.exp_log (pow_pos hMpos k), Real.log_pow]
            calc
              Real.exp ((k : ℝ) * Real.log M) ≤ Real.exp (-Real.log (2 * (N : ℝ))) :=
                Real.exp_le_exp.mpr (by linarith)
              _ = 1 / (2 * (N : ℝ)) := by rw [Real.exp_neg, Real.exp_log h2Npos, one_div]
          have hNpos : (0 : ℝ) < (N : ℝ) := by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            linarith
          have hNm1 : ((N : ℝ) - 1) * M ^ k ≤ (N : ℝ) * (1 / (2 * (N : ℝ))) := by
            calc
              ((N : ℝ) - 1) * M ^ k ≤ (N : ℝ) * M ^ k :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hMpos.le k)
              _ ≤ (N : ℝ) * (1 / (2 * (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hMk_le hNpos.le
          have hsimp : (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 := by
            field_simp [hNpos.ne']
          linarith
        · have hM0 : M = 0 := le_antisymm (not_lt.mp hMpos) hM_nn
          rw [hM0, zero_pow (by omega : k ≠ 0), mul_zero]
          norm_num
      linarith
    · -- `N = 1`: `stateGramMatrix ψk = 1`, so `λ_min = 1 ≥ 1 / 2`.
      have hN1 : N = 1 := by
        have hpos := NeZero.pos N
        omega
      have hG1 : stateGramMatrix ψk = 1 := by
        ext i j
        have hij : i = j := Fin.ext (by omega)
        subst hij
        rw [stateGramMatrix_apply, inner_self_eq_norm_sq_to_K, hψk_norm i, Matrix.one_apply_eq]
        norm_num
      have hpsd1 : (stateGramMatrix ψk - (1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
        by
        rw [hG1]
        have heq : (1 : Matrix (Fin N) (Fin N) ℂ) - (1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
            (1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]; norm_num
        rw [heq]
        exact Matrix.PosSemidef.one.smul (by norm_num)
      exact (le_minEigenvalue_iff_posSemidef hGk (1 / 2)).mpr hpsd1
  have hli_k : LinearIndependent ℂ ψk :=
    linearIndependent_of_minEigenvalue_pos (lt_of_lt_of_le (by norm_num) hlam_ge_half)
  have hψk_inj : Function.Injective ψk := hli_k.injective
  -- Bijection `eK : X ≃ Set.range ψk` and pulled-back class `Ck`.
  let eX : Fin N ≃ X := Equiv.ofBijective (fun i => ⟨ψ i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => hψ_inj (congrArg Subtype.val h), fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  let eXk : Fin N ≃ Set.range ψk := Equiv.ofBijective (fun i => ⟨ψk i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => hψk_inj (congrArg Subtype.val h), fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  let eK : X ≃ Set.range ψk := eX.symm.trans eXk
  have heK : ∀ i : Fin N, eK ⟨ψ i, ⟨i, rfl⟩⟩ = ⟨ψk i, ⟨i, rfl⟩⟩ := fun i => by
    change eXk (eX.symm (eX i)) = eXk i
    rw [eX.symm_apply_apply]
  let Ck : ConceptClass (Set.range ψk) Bool := { fun y => c (eK.symm y) | c ∈ C }
  -- Show `evcDim Ck = evcDim C`.
  have hevc_eq : evcDim Ck = evcDim C := by
    apply le_antisymm
    · refine evcDim_le_iff.mpr fun W hW => ?_
      have hsh : SetShatters C ↑(W.image eK.symm) := by
        intro T hT
        obtain ⟨ck, ⟨c, hcC, rfl⟩, hck⟩ := hW (eK '' T) (by
          intro y hy
          obtain ⟨x, hxT, rfl⟩ := hy
          have hxW := hT hxT
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hxW
          obtain ⟨z, hzW, hzx⟩ := hxW
          have : z = eK x := by rw [← hzx, eK.apply_symm_apply]
          rwa [← this])
        refine ⟨c, hcC, Set.ext fun x => ?_⟩
        have h1 := Set.ext_iff.mp hck (eK x)
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Equiv.symm_apply_apply, Finset.mem_coe, Set.mem_image] at h1 ⊢
        constructor
        · rintro ⟨hcx, hxW⟩
          rw [Finset.mem_image] at hxW
          obtain ⟨y, hyW, hyx⟩ := hxW
          have hy : y = eK x := by rw [← hyx, eK.apply_symm_apply]
          obtain ⟨x', hx'T, hx'eq⟩ := h1.mp ⟨hcx, by rwa [← hy]⟩
          rwa [← eK.injective hx'eq]
        · intro hxT
          obtain ⟨hcx, heKxW⟩ := h1.mpr ⟨x, hxT, rfl⟩
          exact ⟨hcx, Finset.mem_image.mpr ⟨eK x, heKxW, eK.symm_apply_apply x⟩⟩
      have hle := SetShatters.card_le_evcDim hsh
      rwa [Finset.card_image_of_injective W eK.symm.injective] at hle
    · refine evcDim_le_iff.mpr fun W hW => ?_
      have hsh : SetShatters Ck ↑(W.image eK) := by
        intro T hT
        obtain ⟨c, hcC, hc⟩ := hW (eK.symm '' T) (by
          intro x hx
          obtain ⟨y, hyT, rfl⟩ := hx
          have hyW := hT hyT
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hyW
          obtain ⟨z, hzW, hzy⟩ := hyW
          have : z = eK.symm y := by rw [← hzy, eK.symm_apply_apply]
          rwa [← this])
        refine ⟨fun y => c (eK.symm y), ⟨c, hcC, rfl⟩, Set.ext fun y => ?_⟩
        have h1 := Set.ext_iff.mp hc (eK.symm y)
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
          Set.mem_image] at h1 ⊢
        constructor
        · rintro ⟨hcy, hyW⟩
          rw [Finset.mem_image] at hyW
          obtain ⟨x, hxW, hxy⟩ := hyW
          have hx : x = eK.symm y := by rw [← hxy, eK.symm_apply_apply]
          obtain ⟨y', hy'T, hy'eq⟩ := h1.mp ⟨hcy, by rwa [← hx]⟩
          rwa [← eK.symm.injective hy'eq]
        · intro hyT
          obtain ⟨hcy, hsymW⟩ := h1.mpr ⟨y, hyT, rfl⟩
          exact ⟨hcy, Finset.mem_image.mpr ⟨eK.symm y, hsymW, eK.apply_symm_apply y⟩⟩
      have hle := SetShatters.card_le_evcDim hsh
      rwa [Finset.card_image_of_injective W eK.injective] at hle
  -- Apply Theorem 2 (`proposition_sufficient`) to `(ψk, Ck)`.
  obtain ⟨hlearn_k, hfin_k, hupper_k⟩ := proposition_sufficient hψk_norm hli_k Ck
  have hfin : HasFiniteVCDim C := by
    by_contra hnot
    have htop := evcDim_eq_top_iff.mpr hnot
    rw [← hevc_eq] at htop
    exact (evcDim_eq_top_iff.mp htop) hfin_k
  have hper_eps : ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 →
      ∃ t : ℕ, IsKCopyQuantumPACLearnerFor hX k t ε δ C ∧
        (t : ℝ≥0∞) ≤ ENNReal.ofReal (2 * upperBoundC) *
          (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε) := by
    intro ε δ hε0 hδ0 hδ1
    have hq_le := hupper_k ε δ hε0 hδ0 hδ1
    -- Extract the achieving sample size `t = quantumSampleComplexity` for `Ck`.
    have hne_t : {t : ℕ | IsQuantumPACLearnerFor
        (hX := by rintro _ ⟨i, rfl⟩; exact hψk_norm i) t ε δ Ck}.Nonempty := by
      by_cases hε1 : ε < 1
      · by_cases hδ_lt1 : δ < 1
        · exact (isQuantumPACLearnable_iff.mp hlearn_k) ε δ hε0 hε1 hδ0 hδ_lt1
        · have hδeq : δ = 1 := le_antisymm hδ1 (not_lt.mp hδ_lt1)
          rw [hδeq]
          let M0 : POVM Unit (Fin 0 → (Fin k → ι) × Bool) :=
            { effect := fun _ => 1
              posSemidef := fun _ => Matrix.PosSemidef.one
              sum_effect := by simp }
          refine ⟨0, isQuantumPACLearnerFor_iff.mpr
            ⟨QuantumLearner.ofPOVM M0 (fun _ _ => false), fun D c _ => ?_⟩⟩
          have hρ0 := isDensityMatrix_matrixTensorPower 0
            (isDensityMatrix_exampleState (by rintro _ ⟨i, rfl⟩; exact hψk_norm i) D c)
          refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal M0 (fun _ _ => false) hρ0
            {ω : Unit | ε < D.conceptDist (fun _ => false) c})).trans ?_
          have hle : ∑ ω ∈ ({ω : Unit | ε < D.conceptDist (fun _ => false) c}).toFinite.toFinset,
              M0.densityProb (matrixTensorPower 0 (exampleState D c)) ω ≤
              ∑ ω : Unit, M0.densityProb (matrixTensorPower 0 (exampleState D c)) ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun ω _ _ => M0.densityProb_nonneg hρ0.posSemidef ω
          rw [M0.sum_densityProb _, hρ0.trace_eq_one, Complex.one_re] at hle
          exact hle
      · let M0 : POVM Unit (Fin 0 → (Fin k → ι) × Bool) :=
          { effect := fun _ => 1
            posSemidef := fun _ => Matrix.PosSemidef.one
            sum_effect := by simp }
        refine ⟨0, isQuantumPACLearnerFor_iff.mpr
          ⟨QuantumLearner.ofPOVM M0 (fun _ _ => false), fun D c _ => ?_⟩⟩
        have hemp : {ω : Unit | ε < D.conceptDist (fun _ => false) c} = ∅ := by
          ext _; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (D.conceptDist_le_one _ _).trans (not_lt.mp hε1)
        have hρ0 := isDensityMatrix_matrixTensorPower 0
          (isDensityMatrix_exampleState (by rintro _ ⟨i, rfl⟩; exact hψk_norm i) D c)
        refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal M0 (fun _ _ => false) hρ0
          {ω : Unit | ε < D.conceptDist (fun _ => false) c})).trans ?_
        rw [hemp]; simp [hδ0.le]
    set t : ℕ := sInf {n : ℕ | IsQuantumPACLearnerFor
      (hX := by rintro _ ⟨i, rfl⟩; exact hψk_norm i) n ε δ Ck}
    have ht_learn_k : IsQuantumPACLearnerFor
        (hX := by rintro _ ⟨i, rfl⟩; exact hψk_norm i) t ε δ Ck := Nat.sInf_mem hne_t
    have ht_eq : (quantumSampleComplexity (by rintro _ ⟨i, rfl⟩; exact hψk_norm i) Ck ε δ : ℝ≥0∞) =
        (t : ℝ≥0∞) := by
      have h1 : quantumSampleComplexity (by rintro _ ⟨i, rfl⟩; exact hψk_norm i) Ck ε δ ≤ t :=
        quantumSampleComplexity_le_of_isLearner ht_learn_k
      have h2 : t ≤ quantumSampleComplexity (by rintro _ ⟨i, rfl⟩; exact hψk_norm i) Ck ε δ := by
        have h2' : (t : ℕ∞) ≤
            quantumSampleComplexity (by rintro _ ⟨i, rfl⟩; exact hψk_norm i) Ck ε δ :=
          le_quantumSampleComplexity fun n hn => Nat.cast_le.mpr (Nat.sInf_le hn)
        exact h2'
      exact congrArg (fun x : ℕ∞ => (x : ℝ≥0∞)) (le_antisymm h1 h2)
    refine ⟨t, isKCopyQuantumPACLearnerFor_of_tensorPower hψ eK heK ht_learn_k, ?_⟩
    rw [← ht_eq]
    refine hq_le.trans ?_
    rw [hevc_eq]
    have hhalf_le : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (minEigenvalue hGk) :=
      ENNReal.ofReal_le_ofReal hlam_ge_half
    have hnum_mono : ((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
          (ENNReal.ofReal ε * ENNReal.ofReal (minEigenvalue hGk)) ≤
        ((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
          (ENNReal.ofReal ε * ENNReal.ofReal (1 / 2)) :=
      ENNReal.div_le_div_left (mul_le_mul_right hhalf_le _) _
    have hrewrite : ENNReal.ofReal upperBoundC *
          (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
            (ENNReal.ofReal ε * ENNReal.ofReal (1 / 2))) =
        ENNReal.ofReal (2 * upperBoundC) *
          (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl ENNReal.ofReal_ne_top), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hinv2 : (ENNReal.ofReal (1 / 2))⁻¹ = ENNReal.ofReal 2 := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
      rw [hinv2]; ring
    calc
      ENNReal.ofReal upperBoundC *
          (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
            (ENNReal.ofReal ε * ENNReal.ofReal (minEigenvalue hGk)))
        ≤ ENNReal.ofReal upperBoundC *
            (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
              (ENNReal.ofReal ε * ENNReal.ofReal (1 / 2))) :=
          mul_le_mul_right hnum_mono _
      _ = ENNReal.ofReal (2 * upperBoundC) *
            (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε) :=
          hrewrite
  refine ⟨⟨hk_ge1, hk_bound⟩, ?_, hfin, hper_eps⟩
  rw [isKCopyQuantumPACLearnable_iff]
  intro ε δ hε0 _ hδ0 hδ1
  obtain ⟨t, ht, -⟩ := hper_eps ε δ hε0 hδ0 hδ1.le
  exact ⟨t, ht⟩

/-! ### Proposition 9 and Eq. (484): Multi-copy unlearnability with finite VC-dimension -/

/-- **Eq. (484) (`main.tex:484`)**: quantitative `k`-copy opposite-pair fidelity lower bound.
If `{ψ₁, ψ₂}` is an opposite pair of `C` and `t` examples of `k` copies suffice for `(ε, δ)`-PAC
learning (`ε < 1 / 2`, `0 < δ < 1 / 2`), then `|⟨ψ₁ | ψ₂⟩|^{2 k t} ≤ 4 δ (1 - δ)` and
`ln(1 / (4 δ (1 - δ))) ≤ k * t * (-ln |⟨ψ₁ | ψ₂⟩|²)`. -/
theorem opposite_pair_kCopy_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} {ψ₁ ψ₂ : X} (hopp : IsOppositePair C ψ₁ ψ₂)
    {k t : ℕ} {ε δ : ℝ} (hε_lt : ε < 1 / 2) (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hlearn : IsKCopyQuantumPACLearnerFor hX k t ε δ C) :
    (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ (k * t) ≤ 4 * δ * (1 - δ) ∧
    negLogENNReal (4 * δ * (1 - δ)) ≤
      (k : ℝ≥0∞) * (t : ℝ≥0∞) * negLogENNReal (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) := by
  classical
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₁, hc₂₂, hc₁₂, hc₂₁⟩ := isOppositePair_iff.mp hopp
  have hne : ψ₁ ≠ ψ₂ := fun h => by rw [h, hc₁₂] at hc₁₁; cases hc₁₁
  obtain ⟨L, hL⟩ := isKCopyQuantumPACLearnerFor_iff.mp hlearn
  have hpow : (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ (k * t) ≤ 4 * δ * (1 - δ) := by
    by_cases heqk : vecTensorPower k ψ₁.1 = vecTensorPower k ψ₂.1
    · -- Identical `k`-copy example states on `D = uniform({ψ₁, ψ₂})` contradict `δ < 1 / 2`.
      exfalso
      let D := FinDist.twoPoint hne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hsupp : D.supp ⊆ {ψ₁, ψ₂} := fun x hx => by
        have := FinDist.twoPoint_supp_subset hne (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        exact this
      have hstate_eq : kCopyExampleState k D c₁ = kCopyExampleState k D c₂ := by
        have h1 : kCopyExampleState k D c₁ =
            (1 / 2 : ℝ) • (pureState (vecTensorPower k ψ₁.1) ⊗ₖ pureState (ketBool true)) +
            (1 / 2 : ℝ) • (pureState (vecTensorPower k ψ₂.1) ⊗ₖ pureState (ketBool false)) := by
          rw [kCopyExampleState_eq_sum]
          have hsub : ∑ x ∈ D.supp,
                D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c₁ x))) =
              ∑ x ∈ ({ψ₁, ψ₂} : Finset X),
                D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c₁ x))) :=
            Finset.sum_subset hsupp fun x _ hx => by
              rw [D.prob_eq_zero_of_notMem_supp hx, zero_smul]
          rw [hsub, Finset.sum_pair hne, FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd,
            hc₁₁, hc₁₂]
          norm_num
        have h2 : kCopyExampleState k D c₂ =
            (1 / 2 : ℝ) • (pureState (vecTensorPower k ψ₁.1) ⊗ₖ pureState (ketBool false)) +
            (1 / 2 : ℝ) • (pureState (vecTensorPower k ψ₂.1) ⊗ₖ pureState (ketBool true)) := by
          rw [kCopyExampleState_eq_sum]
          have hsub : ∑ x ∈ D.supp,
                D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c₂ x))) =
              ∑ x ∈ ({ψ₁, ψ₂} : Finset X),
                D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c₂ x))) :=
            Finset.sum_subset hsupp fun x _ hx => by
              rw [D.prob_eq_zero_of_notMem_supp hx, zero_smul]
          rw [hsub, Finset.sum_pair hne, FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd,
            hc₂₁, hc₂₂]
          norm_num
        rw [h1, h2, heqk, add_comm]
      have hf1 := hL D c₁ hc₁
      have hf2 := hL D c₂ hc₂
      have hdist12 : D.conceptDist c₁ c₂ = 1 := by
        rw [D.conceptDist_eq_sum_of_subset hsupp, Finset.sum_pair hne,
          FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd, hc₁₁, hc₁₂, hc₂₁, hc₂₂]
        norm_num
      have hcov : ({ω | ε < D.conceptDist (L.decode ω) c₁} : Set L.Outcome) ∪
          {ω | ε < D.conceptDist (L.decode ω) c₂} = Set.univ := by
        ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_contra h
        push Not at h
        have htri := D.conceptDist_triangle c₁ (L.decode ω) c₂
        rw [D.conceptDist_comm c₁ (L.decode ω)] at htri
        linarith
      let μ := L.prob (matrixTensorPower t (kCopyExampleState k D c₁))
        (isDensityMatrix_matrixTensorPower t (isDensityMatrix_kCopyExampleState hX k D c₁))
      have hprob_eq : ∀ (ρ₁ ρ₂ : Matrix (Fin t → (Fin k → ι) × Bool)
          (Fin t → (Fin k → ι) × Bool) ℂ) (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂),
          ρ₁ = ρ₂ → L.prob ρ₁ h₁ = L.prob ρ₂ h₂ := by
        rintro _ _ _ _ rfl; rfl
      have hf2' : (μ {ω | ε < D.conceptDist (L.decode ω) c₂}).toReal ≤ δ := by
        dsimp only [μ]
        rw [hprob_eq _ _ _ _ (congrArg (matrixTensorPower t) hstate_eq)]
        exact hf2
      have h1le : (1 : ℝ≥0∞) ≤ μ {ω | ε < D.conceptDist (L.decode ω) c₁} +
          μ {ω | ε < D.conceptDist (L.decode ω) c₂} := by
        calc
          (1 : ℝ≥0∞) = μ Set.univ := (measure_univ (μ := μ)).symm
          _ = μ ({ω | ε < D.conceptDist (L.decode ω) c₁} ∪
                {ω | ε < D.conceptDist (L.decode ω) c₂}) := by rw [hcov]
          _ ≤ _ := measure_union_le _ _
      have h1leR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1le
      rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1leR
      linarith
    · -- Distinct `k`-copy states: reduce to `opposite_pair_fidelity_pow_le` on `{ψ₁^⊗k, ψ₂^⊗k}`.
      let Xk : Set (EuclideanSpace ℂ (Fin k → ι)) :=
        {vecTensorPower k ψ₁.1, vecTensorPower k ψ₂.1}
      have hXk : ∀ φ ∈ Xk, ‖φ‖ = 1 := by
        rintro φ (rfl | rfl)
        · rw [norm_vecTensorPower, hX ψ₁.1 ψ₁.2, one_pow]
        · rw [norm_vecTensorPower, hX ψ₂.1 ψ₂.2, one_pow]
      let φ₁ : Xk := ⟨vecTensorPower k ψ₁.1, Or.inl rfl⟩
      let φ₂ : Xk := ⟨vecTensorPower k ψ₂.1, Or.inr rfl⟩
      have hφne : φ₁ ≠ φ₂ := fun h => heqk (congrArg Subtype.val h)
      let ck₁ : Xk → Bool := fun φ => decide (φ = φ₁)
      let ck₂ : Xk → Bool := fun φ => decide (φ = φ₂)
      let Ck : ConceptClass Xk Bool := {ck₁, ck₂}
      have hopp_k : IsOppositePair Ck φ₁ φ₂ := isOppositePair_iff.mpr
        ⟨ck₁, Or.inl rfl, ck₂, Or.inr rfl, by simp [ck₁], by simp [ck₂],
          by simp [ck₁, hφne.symm], by simp [ck₂, hφne]⟩
      let Lk : QuantumLearner Xk t :=
        { Outcome := L.Outcome
          measurableSpace := L.measurableSpace
          decode := fun ω φ => if φ = φ₁ then L.decode ω ψ₁ else L.decode ω ψ₂
          measurable_eval := fun φ => by
            split_ifs
            · exact L.measurable_eval ψ₁
            · exact L.measurable_eval ψ₂
          prob := L.prob
          isProb := L.isProb
          effect := L.effect
          effect_posSemidef := L.effect_posSemidef
          effect_compl := L.effect_compl
          prob_eq_trace := L.prob_eq_trace }
      have hlearn_k : IsQuantumPACLearnerFor hXk t ε δ Ck := by
        refine isQuantumPACLearnerFor_iff.mpr ⟨Lk, fun Dk ck hck => ?_⟩
        have hsupp_k : Dk.supp ⊆ {φ₁, φ₂} := by
          intro φ _; rcases φ.2 with h | h
          · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
        have hsum_k : Dk.prob φ₁ + Dk.prob φ₂ = 1 := by
          rw [← Finset.sum_pair hφne, ← Dk.sum_prob_of_supp_subset hsupp_k]
        let D : FinDist X := FinDist.twoPoint hne (Dk.prob_nonneg φ₁) (by
          linarith [Dk.prob_nonneg φ₂])
        have hDsupp : D.supp ⊆ {ψ₁, ψ₂} := fun x hx => by
          have := FinDist.twoPoint_supp_subset hne (Dk.prob_nonneg φ₁)
            (by linarith [Dk.prob_nonneg φ₂]) hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this
        have hDprob1 : D.prob ψ₁ = Dk.prob φ₁ := FinDist.twoPoint_prob_fst hne _ _
        have hDprob2 : D.prob ψ₂ = Dk.prob φ₂ := by
          rw [FinDist.twoPoint_prob_snd]; linarith
        have hcase : ∀ (c : X → Bool), c ∈ C → c ψ₁ = ck φ₁ → c ψ₂ = ck φ₂ →
            (Lk.prob (matrixTensorPower t (exampleState Dk ck))
              (isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hXk Dk ck))
              {ω | ε < Dk.conceptDist (Lk.decode ω) ck}).toReal ≤ δ := by
          intro c hc h1 h2
          have hst : exampleState Dk ck = kCopyExampleState k D c := by
            rw [exampleState_eq_sum_of_subset Dk hsupp_k ck, Finset.sum_pair hφne,
              kCopyExampleState_eq_sum]
            have hsub : ∑ x ∈ D.supp,
                  D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c x))) =
                ∑ x ∈ ({ψ₁, ψ₂} : Finset X),
                  D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c x))) :=
              Finset.sum_subset hDsupp fun x _ hx => by
                rw [D.prob_eq_zero_of_notMem_supp hx, zero_smul]
            rw [hsub, Finset.sum_pair hne, hDprob1, hDprob2, h1, h2]
          have hdist : ∀ ω : L.Outcome,
              Dk.conceptDist (Lk.decode ω) ck = D.conceptDist (L.decode ω) c := fun ω => by
            rw [Dk.conceptDist_eq_sum_of_subset hsupp_k, Finset.sum_pair hφne,
              D.conceptDist_eq_sum_of_subset hDsupp, Finset.sum_pair hne,
              hDprob1, hDprob2, h1, h2]
            simp [Lk, hφne.symm]
          have hev : {ω : L.Outcome | ε < Dk.conceptDist (Lk.decode ω) ck} =
              {ω : L.Outcome | ε < D.conceptDist (L.decode ω) c} := by
            ext ω; simp [hdist ω]
          rw [hev]
          have hprob_eq : ∀ (ρ₁ ρ₂ : Matrix (Fin t → (Fin k → ι) × Bool)
              (Fin t → (Fin k → ι) × Bool) ℂ) (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂),
              ρ₁ = ρ₂ → L.prob ρ₁ h₁ = L.prob ρ₂ h₂ := by
            rintro _ _ _ _ rfl; rfl
          change (L.prob (matrixTensorPower t (exampleState Dk ck)) _
            {ω : L.Outcome | ε < D.conceptDist (L.decode ω) c}).toReal ≤ δ
          rw [hprob_eq _ _ _ _ (congrArg (matrixTensorPower t) hst)]
          exact hL D c hc
        rcases hck with rfl | rfl
        · exact hcase c₁ hc₁ (by simp [ck₁, hc₁₁]) (by simp [ck₁, hc₁₂, hφne.symm])
        · exact hcase c₂ hc₂ (by simp [ck₂, hc₂₁, hφne]) (by simp [ck₂, hc₂₂])
      have hres := opposite_pair_fidelity_pow_le hopp_k hε_lt hδ_lt hlearn_k
      have hinner : ‖inner ℂ φ₁.1 φ₂.1‖ ^ 2 = (‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2) ^ k := by
        change ‖inner ℂ (vecTensorPower k ψ₁.1) (vecTensorPower k ψ₂.1)‖ ^ 2 = _
        rw [inner_vecTensorPower, norm_pow, ← pow_mul, mul_comm k 2, pow_mul]
      rw [hinner, ← pow_mul] at hres
      exact hres
  refine ⟨hpow, ?_⟩
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have h4lt1 : 4 * δ * (1 - δ) < 1 := by nlinarith
  have hF_nn : 0 ≤ ‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2 := sq_nonneg _
  have hF_le1 : ‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2 ≤ 1 := by
    have hcs : ‖inner ℂ ψ₁.1 ψ₂.1‖ ≤ 1 := by
      calc
        ‖inner ℂ ψ₁.1 ψ₂.1‖ ≤ ‖ψ₁.1‖ * ‖ψ₂.1‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hX ψ₁.1 ψ₁.2, hX ψ₂.1 ψ₂.2, mul_one]
    nlinarith [norm_nonneg (inner ℂ ψ₁.1 ψ₂.1)]
  rw [negLogENNReal_pos h4pos]
  by_cases hFpos : 0 < ‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2
  · rw [negLogENNReal_pos hFpos,
      show (k : ℝ≥0∞) * (t : ℝ≥0∞) = ENNReal.ofReal ((k * t : ℕ) : ℝ) by simp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hlog := Real.log_le_log (pow_pos hFpos (k * t)) hpow
    rw [Real.log_pow] at hlog
    linarith
  · have hF0 : ‖inner ℂ ψ₁.1 ψ₂.1‖ ^ 2 = 0 := le_antisymm (not_lt.mp hFpos) hF_nn
    have hkt_pos : 1 ≤ k * t := by
      by_contra h0; have hkt0 : k * t = 0 := by omega
      rw [hkt0, pow_zero] at hpow; linarith
    have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; simp [h] at hkt_pos)
    have ht_ne : (t : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; simp [h] at hkt_pos)
    rw [hF0, negLogENNReal_zero, ENNReal.mul_top (mul_ne_zero hk_ne ht_ne)]
    exact le_top

/-- The unit sphere `S(ℂ²)` of pure qubit states (`main.tex:481`). -/
def unitSphereQubit : Set (EuclideanSpace ℂ Bool) :=
  {ψ | ‖ψ‖ = 1}

theorem unitSphereQubit_norm : ∀ ψ ∈ unitSphereQubit, ‖ψ‖ = 1 := by
  intro _ h; exact h

/-- The 2-concept class `{c₁, c₂}` on `unitSphereQubit` (`main.tex:481`): `c₁` accepts only `|0⟩`
and `c₂` is its complement. -/
noncomputable def spherePointClass : ConceptClass unitSphereQubit Bool :=
  {fun x => decide (x.1 = ketBool false), fun x => decide (x.1 ≠ ketBool false)}

/-- **Proposition 9 (`main.tex:476-488`)**: `spherePointClass` on the qubit unit sphere has
VC-dimension `1` (hence finite VC-dimension), maximum opposite-pair fidelity `F = 1`, and is not
`k`-copy quantum PAC-learnable for ANY copy-count function `k : ℝ → ℝ → ℕ`. -/
theorem proposition_multicopy_unlearnable :
    evcDim spherePointClass = 1 ∧
    HasFiniteVCDim spherePointClass ∧
    maxOppositeFidelity spherePointClass = 1 ∧
    ∀ k : ℝ → ℝ → ℕ, ¬ IsKCopyQuantumPACLearnable unitSphereQubit_norm k spherePointClass := by
  classical
  have hX : ∀ ψ ∈ unitSphereQubit, ‖ψ‖ = 1 := unitSphereQubit_norm
  let x0 : unitSphereQubit := ⟨ketBool false, norm_ketBool false⟩
  let c₁ : unitSphereQubit → Bool := fun x => decide (x.1 = ketBool false)
  let c₂ : unitSphereQubit → Bool := fun x => decide (x.1 ≠ ketBool false)
  have hc₁ : c₁ ∈ spherePointClass := Or.inl rfl
  have hc₂ : c₂ ∈ spherePointClass := Or.inr rfl
  -- Step 1: `evcDim spherePointClass = 1`.
  have hevc : evcDim spherePointClass = 1 := by
    apply le_antisymm
    · refine evcDim_le_iff.mpr fun W hW => ?_
      by_contra hgt
      have h2 : 2 ≤ W.card := by
        have hnot1 : ¬ W.card ≤ 1 := fun h => hgt (by exact_mod_cast h)
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
      -- No concept in `spherePointClass` can simultaneously accept `{a, b}` unless `a ≠ x0` and
      -- `b ≠ x0`, in which case neither concept accepts `{a}` alone (`c₂` takes both, `c₁` none).
      by_cases hax0 : a = x0
      · -- Neither `c₁` nor `c₂` accepts both `a` and `b`!
        obtain ⟨c, hc, hcab⟩ := hW {a, b} (fun z hz => by
          rcases hz with rfl | rfl <;> assumption)
        have hca : c a = true := (Set.ext_iff.mp hcab a).mpr (Or.inl rfl) |>.1
        have hcb : c b = true := (Set.ext_iff.mp hcab b).mpr (Or.inr rfl) |>.1
        rcases hc with rfl | rfl
        · have hb0 : b.1 = ketBool false := of_decide_eq_true hcb
          exact hab (hax0.trans (Subtype.ext hb0).symm)
        · exact (of_decide_eq_true hca) (congrArg Subtype.val hax0)
      · by_cases hbx0 : b = x0
        · obtain ⟨c, hc, hcab⟩ := hW {a, b} (fun z hz => by
            rcases hz with rfl | rfl <;> assumption)
          have hca : c a = true := (Set.ext_iff.mp hcab a).mpr (Or.inl rfl) |>.1
          have hcb : c b = true := (Set.ext_iff.mp hcab b).mpr (Or.inr rfl) |>.1
          rcases hc with rfl | rfl
          · have ha0 : a.1 = ketBool false := of_decide_eq_true hca
            exact hab ((Subtype.ext ha0).trans hbx0.symm)
          · exact (of_decide_eq_true hcb) (congrArg Subtype.val hbx0)
        · -- Both `a ≠ x0` and `b ≠ x0`: no concept accepts `{a}` without `b`!
          obtain ⟨c, hc, hca_only⟩ := hW {a} (Set.singleton_subset_iff.mpr ha)
          have hca : c a = true := (Set.ext_iff.mp hca_only a).mpr rfl |>.1
          have hcb : c b = false := by
            by_contra h
            have hbt : c b = true := by cases hc' : c b <;> simp_all
            have hm : b ∈ c ⁻¹' {true} ∩ ↑W := ⟨hbt, hb⟩
            rw [hca_only] at hm
            exact hab hm.symm
          rcases hc with rfl | rfl
          · exact hax0 (Subtype.ext (of_decide_eq_true hca))
          · have : b.1 = ketBool false := by
              by_contra hne
              have : decide (b.1 ≠ ketBool false) = true := decide_eq_true hne
              simp [this] at hcb
            exact hbx0 (Subtype.ext this)
    · have hsh : SetShatters spherePointClass ↑({x0} : Finset unitSphereQubit) := by
        intro T hT
        by_cases hxT : x0 ∈ T
        · refine ⟨c₁, hc₁, Set.ext fun z => ?_⟩
          by_cases hz : z = x0
          · subst hz; simp [c₁, x0, hxT]
          · simp [hz, show z ∉ T from
              fun h => hz (Finset.mem_singleton.mp (Finset.mem_coe.mp (hT h)))]
        · refine ⟨c₂, hc₂, Set.ext fun z => ?_⟩
          by_cases hz : z = x0
          · subst hz; simp [c₂, x0, hxT]
          · simp [hz, show z ∉ T from
              fun h => hz (Finset.mem_singleton.mp (Finset.mem_coe.mp (hT h)))]
      simpa using SetShatters.card_le_evcDim hsh
  have hfin : HasFiniteVCDim spherePointClass := by
    by_contra hnot
    have htop := evcDim_eq_top_iff.mpr hnot
    rw [hevc] at htop
    exact absurd htop (by decide)
  -- Helper family of unit states `ψ_θ = cos θ |0⟩ + sin θ |1⟩` approaching `|0⟩`.
  let ψθ : ℝ → EuclideanSpace ℂ Bool := fun θ =>
    WithLp.toLp 2 fun b => if b then ((Real.sin θ : ℝ) : ℂ) else ((Real.cos θ : ℝ) : ℂ)
  have hψθ_norm : ∀ θ : ℝ, ‖ψθ θ‖ = 1 := fun θ => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ψθ, ite_true, Bool.false_eq_true, ite_false, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, one_pow]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hψθ_ne : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → ψθ θ ≠ ketBool false := fun θ hθ0 hθp h => by
    have h1 := congrArg (fun v : EuclideanSpace ℂ Bool => (v.ofLp true).re) h
    simp only [ψθ, ketBool_apply, ite_true, Bool.true_eq_false, ite_false,
      Complex.ofReal_re, Complex.zero_re] at h1
    linarith [Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])]
  have hψθ_inner : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      ‖inner ℂ (ketBool false) (ψθ θ)‖ ^ 2 = (Real.cos θ) ^ 2 := fun θ hθ0 hθp => by
    have hi : inner ℂ (ketBool false) (ψθ θ) = ((Real.cos θ : ℝ) : ℂ) := by
      rw [PiLp.inner_apply, Fintype.sum_bool]
      simp [ketBool_apply, ψθ, RCLike.inner_apply]
    rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- Step 2: `maxOppositeFidelity spherePointClass = 1`.
  have hF1 : maxOppositeFidelity spherePointClass = 1 := by
    apply le_antisymm
    · refine maxOppositeFidelity_le_of_forall zero_le_one fun a b _ => ?_
      have hcs : ‖inner ℂ a.1 b.1‖ ≤ 1 := by
        calc
          ‖inner ℂ a.1 b.1‖ ≤ ‖a.1‖ * ‖b.1‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [a.2, b.2, mul_one]
      nlinarith [norm_nonneg (inner ℂ a.1 b.1)]
    · by_contra hlt
      push Not at hlt
      set gap : ℝ := 1 - maxOppositeFidelity spherePointClass
      have hgap : 0 < gap := by linarith
      -- Choose `θ = min (1 / 2) (Real.sqrt (gap / 2))` so `cos^2 θ ≥ 1 - θ^2 ≥ 1 - gap / 2 > F`.
      let θ : ℝ := min (1 / 2) (Real.sqrt (gap / 2))
      have hθ0 : 0 < θ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith))
      have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
      have hθp : θ < Real.pi / 2 := lt_of_le_of_lt hθ_le (by linarith [Real.pi_gt_three])
      let xθ : unitSphereQubit := ⟨ψθ θ, hψθ_norm θ⟩
      have hopp : IsOppositePair spherePointClass x0 xθ := isOppositePair_iff.mpr
        ⟨c₁, hc₁, c₂, hc₂, by simp [c₁, x0], by simp [c₂, xθ, hψθ_ne θ hθ0 hθp],
          by simp [c₁, xθ, hψθ_ne θ hθ0 hθp], by simp [c₂, x0]⟩
      have hleF := le_maxOppositeFidelity hX hopp
      rw [hψθ_inner θ hθ0 hθp] at hleF
      have hsin_le : Real.sin θ ≤ θ := (Real.sin_le hθ0.le)
      have hcos_ge : 1 - θ ^ 2 ≤ (Real.cos θ) ^ 2 := by
        have hsq : (Real.sin θ) ^ 2 ≤ θ ^ 2 :=
          pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]))
            hsin_le 2
        linarith [Real.sin_sq_add_cos_sq θ]
      have hθsq : θ ^ 2 ≤ gap / 2 := by
        calc
          θ ^ 2 ≤ (Real.sqrt (gap / 2)) ^ 2 := pow_le_pow_left₀ hθ0.le (min_le_right _ _) 2
          _ = gap / 2 := Real.sq_sqrt (by linarith)
      linarith
  -- Step 3: for every `k : ℝ → ℝ → ℕ`, `spherePointClass` is not `k`-copy PAC-learnable.
  refine ⟨hevc, hfin, hF1, fun k hlearn => ?_⟩
  obtain ⟨t, ht⟩ := (isKCopyQuantumPACLearnable_iff.mp hlearn) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Npow : ℕ := k (1 / 4) (1 / 4) * t
  -- Pick `θ > 0` small enough that `(cos^2 θ)^Npow > 3 / 4 = 4 * (1 / 4) * (1 - 1 / 4)`.
  let θ : ℝ := min (1 / 2) (Real.sqrt (1 / (8 * ((Npow : ℝ) + 1))))
  have hθ0 : 0 < θ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hθp : θ < Real.pi / 2 := lt_of_le_of_lt hθ_le (by linarith [Real.pi_gt_three])
  let xθ : unitSphereQubit := ⟨ψθ θ, hψθ_norm θ⟩
  have hopp : IsOppositePair spherePointClass x0 xθ := isOppositePair_iff.mpr
    ⟨c₁, hc₁, c₂, hc₂, by simp [c₁, x0], by simp [c₂, xθ, hψθ_ne θ hθ0 hθp],
      by simp [c₁, xθ, hψθ_ne θ hθ0 hθp], by simp [c₂, x0]⟩
  have hlb := (opposite_pair_kCopy_lower_bound hopp (by norm_num) (by norm_num)
    (by norm_num) ht).1
  rw [hψθ_inner θ hθ0 hθp] at hlb
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hcos_ge : 1 - θ ^ 2 ≤ (Real.cos θ) ^ 2 := by
    have hsq : (Real.sin θ) ^ 2 ≤ θ ^ 2 :=
      pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]))
        hsin_le 2
    linarith [Real.sin_sq_add_cos_sq θ]
  have hθsq : θ ^ 2 ≤ 1 / (8 * ((Npow : ℝ) + 1)) := by
    calc
      θ ^ 2 ≤ (Real.sqrt (1 / (8 * ((Npow : ℝ) + 1)))) ^ 2 :=
        pow_le_pow_left₀ hθ0.le (min_le_right _ _) 2
      _ = 1 / (8 * ((Npow : ℝ) + 1)) := Real.sq_sqrt (by positivity)
  -- Bernoulli's inequality: `(1 - θ^2)^Npow ≥ 1 - Npow * θ^2 ≥ 7 / 8 > 3 / 4`.
  have hbern : 1 - (Npow : ℝ) * θ ^ 2 ≤ (1 - θ ^ 2) ^ Npow := by
    have h1 : (-2 : ℝ) ≤ -(θ ^ 2) := by nlinarith
    have h2 := one_add_mul_le_pow h1 Npow
    simpa [sub_eq_add_neg, mul_neg] using h2
  have hcos_pow : (1 - θ ^ 2) ^ Npow ≤ ((Real.cos θ) ^ 2) ^ Npow :=
    pow_le_pow_left₀ (by nlinarith) hcos_ge Npow
  have hNθ : (Npow : ℝ) * θ ^ 2 ≤ 1 / 8 := by
    have hpos : (0 : ℝ) < 8 * ((Npow : ℝ) + 1) := by positivity
    calc
      (Npow : ℝ) * θ ^ 2 ≤ (Npow : ℝ) * (1 / (8 * ((Npow : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hθsq (Nat.cast_nonneg _)
      _ = (Npow : ℝ) / (8 * ((Npow : ℝ) + 1)) := by ring
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  linarith

/-! ### Concrete non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate 2-state qubit domain `ψ_0 = |0⟩`, `ψ_1 = |+⟩` with non-zero, non-unit overlap
`|⟨0 | +⟩|^2 = 1 / 2`. -/
noncomputable def qubitWitnessStates : Fin 2 → EuclideanSpace ℂ Bool :=
  ![ketBool false, ketPlus]

/-- Unconditional concrete joint non-vacuity witness on `X = {|0⟩, |+⟩}`, `C = Set.univ`
(`evcDim C = 2`, `IsNontrivial C`, `LinearIndependent ℂ`, `F = 1 / 2`, `IsOppositePair`,
`IsOppositeDensityPair`), instantiating Propositions 1, 2, 4, 5, 6, 8, Lemmas 1–2, Eq. (407),
and Theorems 1–2 simultaneously on a non-degenerate qubit system. -/
theorem qubit_two_state_joint_witness :
    let X : Set (EuclideanSpace ℂ Bool) := Set.range qubitWitnessStates
    let hX : ∀ ψ ∈ X, ‖ψ‖ = 1 := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact norm_ketBool false
      · exact norm_ketPlus
    let C : ConceptClass X Bool := Set.univ
    LinearIndependent ℂ qubitWitnessStates ∧
    (∀ i j : Fin 2, i ≠ j → ‖inner ℂ (qubitWitnessStates i) (qubitWitnessStates j)‖ < 1) ∧
    evcDim C = 2 ∧
    IsNontrivial C ∧
    (∃ ψ ψ' : X, IsOppositePair C ψ ψ') ∧
    maxOppositeFidelity C = 1 / 2 ∧
    (∃ σ σ' : Matrix Bool Bool ℂ, IsOppositeDensityPair C σ σ') ∧
    IsQuantumPACLearnable hX C := by
  classical
  intro X hX C
  have hnorm : ∀ i : Fin 2, ‖qubitWitnessStates i‖ = 1 := by
    intro i; fin_cases i
    · exact norm_ketBool false
    · exact norm_ketPlus
  have hinner01 : inner ℂ (ketBool false) ketPlus = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [ketBool_apply, ketPlus_apply, RCLike.inner_apply]
  have hnorm_inner : ‖inner ℂ (ketBool false) ketPlus‖ ^ 2 = 1 / 2 := by
    rw [hinner01, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  have hnorm_inner_lt1 : ‖inner ℂ (ketBool false) ketPlus‖ < 1 := by
    have hsq : ‖inner ℂ (ketBool false) ketPlus‖ ^ 2 < 1 ^ 2 := by rw [hnorm_inner]; norm_num
    nlinarith [norm_nonneg (inner ℂ (ketBool false) ketPlus)]
  have hdistinct : ∀ i j : Fin 2, i ≠ j →
      ‖inner ℂ (qubitWitnessStates i) (qubitWitnessStates j)‖ < 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [qubitWitnessStates] using hnorm_inner_lt1
    · simpa [qubitWitnessStates, norm_inner_symm] using hnorm_inner_lt1
    · exact absurd rfl hij
  have hli : LinearIndependent ℂ qubitWitnessStates := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp false) hc
    have h1 := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp true) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, qubitWitnessStates,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, ketBool_apply, ketPlus_apply,
      ite_true, Bool.true_eq_false, ite_false, mul_one, mul_zero, zero_add] at h0 h1
    have hrt : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hrt
    have hc0 : c 0 = 0 := by simpa [hc1] using h0
    intro i; fin_cases i <;> assumption
  have hne01 : ketBool false ≠ ketPlus := fun h => by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 := congrArg (fun v : EuclideanSpace ℂ Bool => (v.ofLp true).re) h
    simp [ketBool_apply, ketPlus_apply] at h1
    linarith
  let x0 : X := ⟨ketBool false, ⟨0, rfl⟩⟩
  let x1 : X := ⟨ketPlus, ⟨1, rfl⟩⟩
  have hxne : x0 ≠ x1 := fun h => hne01 (congrArg Subtype.val h)
  have hX_eq : (Finset.univ : Finset X) = {x0, x1} := by
    ext ⟨v, i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      x0, x1, true_iff]
    fin_cases i
    · exact Or.inl (by simpa [qubitWitnessStates] using hi.symm)
    · exact Or.inr (by simpa [qubitWitnessStates] using hi.symm)
  have hevc : evcDim C = 2 := by
    apply le_antisymm
    · refine evcDim_le_iff.mpr fun W _ => ?_
      have hcard : W.card ≤ ({x0, x1} : Finset X).card := by
        rw [← hX_eq]; exact Finset.card_le_univ W
      rw [Finset.card_pair hxne] at hcard
      exact Nat.cast_le.mpr hcard
    · have hsh : SetShatters C ↑({x0, x1} : Finset X) := by
        intro T hT
        refine ⟨fun x => decide (x ∈ T), Set.mem_univ _, Set.ext fun x => ?_⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
          Finset.mem_coe]
        exact ⟨fun h => h.1, fun hx => ⟨hx, hT hx⟩⟩
      have hle := SetShatters.card_le_evcDim hsh
      rwa [Finset.card_pair hxne] at hle
  have hnt : IsNontrivial C := isNontrivial_of_two_le_evcDim (by rw [hevc])
  have hopp : IsOppositePair C x0 x1 := isOppositePair_iff.mpr
    ⟨fun x => decide (x = x0), Set.mem_univ _, fun x => decide (x = x1), Set.mem_univ _,
      by simp, by simp, by simp [hxne.symm], by simp [hxne]⟩
  have hF : maxOppositeFidelity C = 1 / 2 := by
    apply le_antisymm
    · refine maxOppositeFidelity_le_of_forall (by norm_num) fun a b hab => ?_
      obtain ⟨c, -, c', -, hc1, -, hc3, -⟩ := isOppositePair_iff.mp hab
      have hab_ne : a ≠ b := fun h => by rw [h, hc3] at hc1; cases hc1
      obtain ⟨i, hi⟩ := a.2
      obtain ⟨j, hj⟩ := b.2
      have hij : i ≠ j := fun h => hab_ne (Subtype.ext (by rw [← hi, ← hj, h]))
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [← hi, ← hj]; simpa [qubitWitnessStates] using hnorm_inner.le
      · rw [← hi, ← hj, norm_inner_symm]; simpa [qubitWitnessStates] using hnorm_inner.le
      · exact absurd rfl hij
    · have hle := le_maxOppositeFidelity hX hopp
      simpa [x0, x1, hnorm_inner] using hle
  let D0 : FinDist X := FinDist.ofFinsetWeights {x0} (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  let D1 : FinDist X := FinDist.ofFinsetWeights {x1} (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  have hD0_sub : D0.supp ⊆ {x0} := FinDist.ofFinsetWeights_supp_subset _ _
  have hD1_sub : D1.supp ⊆ {x1} := FinDist.ofFinsetWeights_supp_subset _ _
  have hopp_dens : ∃ σ σ' : Matrix Bool Bool ℂ, IsOppositeDensityPair C σ σ' :=
    ⟨pureState x0.1, pureState x1.1, isOppositeDensityPair_iff.mpr
      ⟨D0, D1,
        fun x => decide (x = x0), fun x => decide (x = x1),
        Set.mem_univ _, Set.mem_univ _,
        fun x hx => by
          have : x = x0 := Finset.mem_singleton.mp (hD0_sub hx)
          simp [this, hxne],
        fun x hx => by
          have : x = x1 := Finset.mem_singleton.mp (hD1_sub hx)
          simp [this, hxne.symm],
        by
          rw [Finset.sum_subset hD0_sub (fun x _ hx => by
            rw [D0.prob_eq_zero_of_notMem_supp hx, zero_smul]),
            Finset.sum_singleton]
          dsimp only [D0]
          rw [FinDist.ofFinsetWeights_prob, ite_eq_left (Finset.mem_singleton_self x0), one_smul],
        by
          rw [Finset.sum_subset hD1_sub (fun x _ hx => by
            rw [D1.prob_eq_zero_of_notMem_supp hx, zero_smul]),
            Finset.sum_singleton]
          dsimp only [D1]
          rw [FinDist.ofFinsetWeights_prob, ite_eq_left (Finset.mem_singleton_self x1),
            one_smul]⟩⟩
  have hlearn : IsQuantumPACLearnable hX C := (proposition_sufficient hnorm hli C).1
  exact ⟨hli, hdistinct, hevc, hnt, ⟨x0, x1, hopp⟩, hF, hopp_dens, hlearn⟩

end Papers.arxiv_2607_07572
