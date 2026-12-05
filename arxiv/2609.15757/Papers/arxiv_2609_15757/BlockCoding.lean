module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_15757.BalancedSourceCoding

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Entanglement-Assisted Block Source Coding, Lovász Theta Sandwich, and Clique Bounds

This module formalizes the Lovász $\vartheta$ complement multiplicativity and source-coding
sandwich, the direct clique lower bound, tensor-product strong powers of zero-error protocols,
and block-coding optimality across both parity regimes from Julius A. Zeiss, *"Optimal
entanglement-assisted source coding under a balanced-difference promise"* (`arXiv:2609.15757v1`),
under standard Lean axioms:

1. **Lovász $\vartheta$ complement multiplicativity and spectral-coding sandwich**:
   `(G ⊠ H)ᶜ.lovaszTheta = Gᶜ.lovaszTheta * Hᶜ.lovaszTheta`,
   `(G.strongPow m)ᶜ.lovaszTheta = Gᶜ.lovaszTheta ^ m`, and
   `1 - D / minAdjEigenvalue G ≤ Gᶜ.lovaszTheta ≤ χ*(G)` (`\label{eq:prior-spectral-coding}`).
2. **Direct clique lower bound (`\label{eq:block-clique-bound}`)**:
   any clique `S` requires at least `S.card` messages, so `G.cliqueNum ≤ χ*(G)` and
   `2 ^ m ≤ χ*(G.strongPow m)` whenever `G` has an edge.
3. **Strong products and powers of source protocols**:
   `EntAssistedSourceProtocol.strongProd`, `EntAssistedSourceProtocol.strongPow`, and
   submultiplicativity `χ*(G.strongPow m) ≤ χ*(G) ^ m`.
4. **Block optimality (`\label{cor:source-block-coding}`)**:
   `χ*(Ω^{\boxtimes m}) = n ^ m` in even parity (cost `Nat.clog 2 (n ^ m) = ⌈m * log₂ n⌉` bits
   and asymptotic rate `log₂ n`) and `χ*(Ω^{\boxtimes m}) = 2 ^ m` in odd parity (deterministic
   `1`-dimensional protocol, cost `m` bits, and asymptotic rate `1`), together with the operational
   `m`-tuple-of-pairs protocol `BlockSourceProtocol` and its equivalence with `G.strongPow m`.

## Main declarations

* `lovaszTheta_compl_strongProd`, `lovaszTheta_compl_strongPow`,
  `one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl`, `lovaszTheta_compl_le_of_protocol`,
  `lovaszTheta_compl_le_entAssistedChromaticNumber`,
  `one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl_le_entAssistedChromaticNumber`.
* `clique_card_le_of_protocol`, `cliqueNum_le_entAssistedChromaticNumber`,
  `two_pow_le_entAssistedChromaticNumber_strongPow`.
* `EntAssistedSourceProtocol.strongProd`, `EntAssistedSourceProtocol.castMessages`,
  `EntAssistedSourceProtocol.strongPow`, `entAssistedChromaticNumber_strongPow_le`.
* `lovaszTheta_compl_balancedHadamardGraph_of_even`,
  `lovaszTheta_compl_strongPow_balancedHadamardGraph_of_even`,
  `entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_even`,
  `oddStrongPowColoring`, `oddStrongPowProtocol`,
  `entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_odd`,
  `entAssistedChromaticNumber_strongPow_balancedHadamardGraph`.
* `pairWord`, `BlockSourceProtocol`, `EntAssistedSourceProtocol.toBlockSourceProtocol`,
  `BlockSourceProtocol.toStrongPowProtocol`, `blockEntAssistedChromaticNumber`,
  `blockEntAssistedChromaticNumber_eq_strongPow`, `blockSourceProtocol_optimality_both_parities`.

## Source correspondence

* `\label{eq:prior-spectral-coding}`, `\label{eq:source-theta-tight}`:
  `lovaszTheta_compl_strongProd`, `lovaszTheta_compl_strongPow`,
  `one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl_le_entAssistedChromaticNumber`,
  `lovaszTheta_compl_balancedHadamardGraph_of_even`.
* `\label{eq:block-clique-bound}`: `clique_card_le_of_protocol`,
  `cliqueNum_le_entAssistedChromaticNumber`, `two_pow_le_entAssistedChromaticNumber_strongPow`.
* `\label{cor:source-block-coding}` (`\label{eq:source-block-optimality}`):
  `entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_even`,
  `entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_odd`,
  `entAssistedChromaticNumber_strongPow_balancedHadamardGraph`,
  `BlockSourceProtocol`, `EntAssistedSourceProtocol.toBlockSourceProtocol`,
  `BlockSourceProtocol.toStrongPowProtocol`, `blockSourceProtocol_optimality_both_parities`.
-/

@[expose] public section

namespace Papers.arxiv_2609_15757

open scoped Finset BigOperators Matrix Kronecker ComplexOrder SimpleGraph InnerProductSpace

/-! ### 1. Lovász Theta Complement Multiplicativity and Spectral/Coding Sandwich -/

private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.lovaszTheta = 0 := by
  have hS : G.lovaszThetaSet = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have htr := hB.2.1
    simp [Matrix.trace] at htr
  simp [SimpleGraph.lovaszTheta_def, hS]

private lemma marginalState_hs_pos {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) :
    0 < (P.marginalState * P.marginalState).trace.re := by
  let ρ := P.marginalState
  have hρ := P.isDensityMatrix_marginalState
  have hconj : (ρᴴ * ρ).trace = (ρ * ρ).trace := by rw [hρ.isHermitian.eq]
  have htr := trace_conjTranspose_mul_self_eq_sum_normSq ρ
  rw [hconj] at htr
  have hsq : (ρ * ρ).trace.re = ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (ρ i j) := by
    simpa using congrArg Complex.re htr
  by_contra hc_np
  have hc0 : (ρ * ρ).trace.re = 0 :=
    le_antisymm (not_lt.mp hc_np) (re_trace_mul_nonneg_of_posSemidef hρ.posSemidef hρ.posSemidef)
  rw [hsq] at hc0
  have hρ0 : ρ = 0 := by
    ext i j
    have hi : ∑ j' : Fin P.dB, Complex.normSq (ρ i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hc0 i (Finset.mem_univ i)
    have hij : Complex.normSq (ρ i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hi j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  have htr1 : ρ.trace = 1 := hρ.trace
  rw [hρ0, Matrix.trace_zero] at htr1
  exact zero_ne_one htr1

private lemma sum_re_trace_assemblage_sq_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) (x : V) :
    ∑ a : Fin k, (P.assemblage x a * P.assemblage x a).trace.re ≤
      (P.marginalState * P.marginalState).trace.re := by
  let R := P.assemblage
  let ρ := P.marginalState
  have hc_eq : (ρ * ρ).trace.re = ∑ a : Fin k, ∑ b : Fin k, (R x a * R x b).trace.re := by
    have hexp : ((ρ * ρ).trace : ℂ) = ∑ a : Fin k, ∑ b : Fin k, (R x a * R x b).trace := by
      calc (ρ * ρ).trace
        _ = ((∑ a : Fin k, R x a) * (∑ b : Fin k, R x b)).trace := by rw [P.sum_assemblage x]
        _ = ∑ a : Fin k, ∑ b : Fin k, (R x a * R x b).trace := by
            simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
            exact Finset.sum_comm
    simpa [Complex.re_sum] using congrArg Complex.re hexp
  rw [hc_eq]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦
    re_trace_mul_nonneg_of_posSemidef (P.assemblage_posSemidef x a) (P.assemblage_posSemidef x b))

private lemma sq_re_trace_sum_le_card_mul {k d : ℕ}
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ a, (M a).IsHermitian) :
    ((∑ a : Fin k, M a) * (∑ a : Fin k, M a)).trace.re ≤
      (k : ℝ) * ∑ a : Fin k, (M a * M a).trace.re := by
  let S : Matrix (Fin d) (Fin d) ℂ := ∑ a : Fin k, M a
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (hM a).eq
  have hnormSq_eq : ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian →
      (A * A).trace.re = ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (A i j) := fun A hA ↦ by
    have htr := trace_conjTranspose_mul_self_eq_sum_normSq A
    rw [hA.eq] at htr
    simpa using congrArg Complex.re htr
  have hswap : (∑ a : Fin k, ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (M a i j)) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin k, Complex.normSq (M a i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hnormSq_eq S hS_herm]; simp_rw [hnormSq_eq (M _) (hM _)]; rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun a ↦ ‖M a i j‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsq := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le Finset.univ fun a ↦ M a i j) 2).trans hcs
  simpa only [S, Matrix.sum_apply, Complex.normSq_eq_norm_sq] using hsq

/-- Multiplicativity of the Lovász $\vartheta$-function of the complement under the strong graph
product: `(G ⊠ H)ᶜ.lovaszTheta = Gᶜ.lovaszTheta * Hᶜ.lovaszTheta`. -/
theorem lovaszTheta_compl_strongProd {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H)ᶜ.lovaszTheta = Gᶜ.lovaszTheta * Hᶜ.lovaszTheta := by
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · refine le_antisymm ?_ ?_
      · obtain ⟨C₁, _, hC₁_diag, hC₁_off, hC₁J⟩ := Gᶜ.exists_dual_certificate_eq_lovaszTheta
        obtain ⟨C₂, hC₂_psd, hC₂_diag, hC₂_off, hC₂J⟩ := Hᶜ.exists_dual_certificate_eq_lovaszTheta
        let J₁ : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
        let J₂ : Matrix W W ℝ := Matrix.of (fun _ _ : W ↦ (1 : ℝ))
        have hJ₁_psd : J₁.PosSemidef := by
          have hJ₁_eq : J₁ = Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
            ext; simp [J₁, Matrix.vecMulVec_apply]
          rw [hJ₁_eq]
          simpa only [star_trivial] using
            Matrix.posSemidef_vecMulVec_self_star (fun _ : V ↦ (1 : ℝ))
        have hJ_prod : Matrix.of (fun _ _ : V × W ↦ (1 : ℝ)) = J₁ ⊗ₖ J₂ := by
          ext p q; simp [J₁, J₂]
        have hsub : (C₁ ⊗ₖ C₂ - Matrix.of (fun _ _ : V × W ↦ (1 : ℝ))).PosSemidef := by
          have heq : C₁ ⊗ₖ C₂ - J₁ ⊗ₖ J₂ = (C₁ - J₁) ⊗ₖ C₂ + J₁ ⊗ₖ (C₂ - J₂) := by
            ext p q; simp [Matrix.kroneckerMap_apply]; ring
          rw [hJ_prod, heq]
          exact (hC₁J.kronecker hC₂_psd).add (hJ₁_psd.kronecker hC₂J)
        refine SimpleGraph.lovaszTheta_le_of_dual_certificate (M := C₁ ⊗ₖ C₂) ?_ ?_ hsub
        · intro ⟨u, v⟩; simp [Matrix.kroneckerMap_apply, hC₁_diag u, hC₂_diag v]
        · rintro p q hpq hna
          have hadj : (G ⊠ H).Adj p q := by by_contra hnot; exact hna ⟨hpq, hnot⟩
          rw [SimpleGraph.strongProd_adj_iff_three_cases] at hadj
          rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
          · simp [Matrix.kroneckerMap_apply, hC₂_off p.2 q.2 (H.ne_of_adj h2) (·.2 h2)]
          · simp [Matrix.kroneckerMap_apply, hC₁_off p.1 q.1 (G.ne_of_adj h1) (·.2 h1)]
          · simp [Matrix.kroneckerMap_apply, hC₁_off p.1 q.1 (G.ne_of_adj h1) (·.2 h1)]
      · obtain ⟨B₁, ⟨hB₁_psd, hB₁_tr, hB₁_adj⟩, hB₁_sum⟩ :=
          Gᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta
        obtain ⟨B₂, ⟨hB₂_psd, hB₂_tr, hB₂_adj⟩, hB₂_sum⟩ :=
          Hᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta
        have hmem : B₁ ⊗ₖ B₂ ∈ (G ⊠ H)ᶜ.lovaszThetaSet := by
          refine ⟨hB₁_psd.kronecker hB₂_psd, ?_, ?_⟩
          · rw [Matrix.trace_kronecker, hB₁_tr, hB₂_tr, mul_one]
          · rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ hadj
            rw [SimpleGraph.compl_adj, SimpleGraph.strongProd_adj] at hadj
            rcases hadj with ⟨hpq, hnot⟩
            by_cases h1 : u₁ = v₁ ∨ G.Adj u₁ v₁
            · have h2 : u₂ ≠ v₂ ∧ ¬ H.Adj u₂ v₂ :=
                ⟨fun hEq ↦ hnot ⟨hpq, h1, Or.inl hEq⟩, fun hA ↦ hnot ⟨hpq, h1, Or.inr hA⟩⟩
              simp [Matrix.kroneckerMap_apply, hB₂_adj u₂ v₂ h2]
            · push Not at h1
              simp [Matrix.kroneckerMap_apply, hB₁_adj u₁ v₁ h1]
        have hsum : (∑ p : V × W, ∑ q : V × W, (B₁ ⊗ₖ B₂) p q) =
            Gᶜ.lovaszTheta * Hᶜ.lovaszTheta := by
          rw [← hB₁_sum, ← hB₂_sum]
          simp only [Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
          calc ∑ u₁ : V, ∑ u₂ : W, ∑ v₁ : V, ∑ v₂ : W, B₁ u₁ v₁ * B₂ u₂ v₂
            _ = ∑ u₁ : V, ∑ v₁ : V, ∑ u₂ : W, ∑ v₂ : W, B₁ u₁ v₁ * B₂ u₂ v₂ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = (∑ u₁ : V, ∑ v₁ : V, B₁ u₁ v₁) * ∑ u₂ : W, ∑ v₂ : W, B₂ u₂ v₂ := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        exact hsum ▸ SimpleGraph.sum_le_lovaszTheta hmem
    · have : IsEmpty W := not_nonempty_iff.mp hW
      have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.2⟩
      rw [lovaszTheta_eq_zero_of_isEmpty, lovaszTheta_eq_zero_of_isEmpty Hᶜ, mul_zero]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (V × W) := ⟨fun p ↦ IsEmpty.false p.1⟩
    rw [lovaszTheta_eq_zero_of_isEmpty, lovaszTheta_eq_zero_of_isEmpty Gᶜ, zero_mul]

/-- Power formula for the Lovász $\vartheta$-function of the complement of a strong graph power:
for `1 ≤ m`, `(G.strongPow m)ᶜ.lovaszTheta = Gᶜ.lovaszTheta ^ m`. -/
theorem lovaszTheta_compl_strongPow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 1 ≤ m) :
    (G.strongPow m)ᶜ.lovaszTheta = Gᶜ.lovaszTheta ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [pow_one, SimpleGraph.lovaszTheta_congr (SimpleGraph.Iso.strongPowOne G).compl]
  | succ k _ ih =>
    rw [SimpleGraph.lovaszTheta_congr (SimpleGraph.Iso.strongPowSucc G k).compl,
      lovaszTheta_compl_strongProd, ih, pow_succ']

/-- Spectral lower bound on the Lovász $\vartheta$-number of the complement of a regular graph:
for a nonempty finite `D`-regular graph `G` with `1 ≤ D`,
`1 - D / minAdjEigenvalue G ≤ Gᶜ.lovaszTheta`. -/
theorem one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ Gᶜ.lovaszTheta := by
  classical
  have hAne : G.adjMatrix ℝ ≠ 0 := by
    intro h0
    obtain ⟨v⟩ := ‹Nonempty V›
    have hdeg := G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
    rw [h0, Matrix.zero_mulVec, Pi.zero_apply, mul_one] at hdeg
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    linarith
  have hbound :=
    SimpleGraph.one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl G.adjMatrix_mem_weightedAdjSet
      hAne
  have hτ_lt : minAdjEigenvalue G < 0 := by
    rw [minAdjEigenvalue_def]
    exact SimpleGraph.eigenvalues₀_last_adjMatrix_lt_zero G hreg hD
  have hnegτ_pos : 0 < -minAdjEigenvalue G := neg_pos.mpr hτ_lt
  have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero G.isSymm_adjMatrix (1 : V → ℝ)
  have hA1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (D : ℝ) • (1 : V → ℝ) :=
    adjMatrix_mulVec_ones_of_regular ℝ hreg
  rw [hA1, dotProduct_smul, smul_eq_mul] at hray
  have h11 : (0 : ℝ) < (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) := by
    simp [dotProduct, Nat.cast_pos.mpr Fintype.card_pos]
  have hD_le : (D : ℝ) ≤
      G.isSymm_adjMatrix.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    le_of_mul_le_mul_right hray h11
  have hdiv_le :
      (D : ℝ) / (-minAdjEigenvalue G) ≤
        G.isSymm_adjMatrix.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (-minAdjEigenvalue G) :=
    div_le_div_of_nonneg_right hD_le hnegτ_pos.le
  rw [show 1 - (D : ℝ) / minAdjEigenvalue G = 1 + (D : ℝ) / (-minAdjEigenvalue G) by
    rw [sub_eq_add_neg, ← div_neg]]
  exact (add_le_add_right hdiv_le 1).trans (by rwa [← minAdjEigenvalue_def] at hbound)

/-- For any nonempty finite graph `G` and any perfect entanglement-assisted zero-error source
protocol `P` with `k` messages, `Gᶜ.lovaszTheta ≤ k`. -/
theorem lovaszTheta_compl_le_of_protocol {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (P : EntAssistedSourceProtocol G k) :
    Gᶜ.lovaszTheta ≤ (k : ℝ) := by
  classical
  rw [SimpleGraph.lovaszTheta_le_iff]
  rintro B ⟨hB_psd, hB_tr, hB_adj⟩
  let U : Matrix V V ℝ := (hB_psd.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  let μ : V → ℝ := hB_psd.isHermitian.eigenvalues
  have hB_eq : B = U * Matrix.diagonal μ * Uᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hB_psd.isHermitian.spectral_theorem
  let c : V → V → ℝ := fun u t ↦ Real.sqrt (μ t) * U u t
  have hB_entry : ∀ u v : V, B u v = ∑ t : V, c u t * c v t := fun u v ↦ by
    calc B u v
      _ = (U * Matrix.diagonal μ * Uᴴ) u v := by rw [← hB_eq]
      _ = ∑ t : V, U u t * μ t * U v t := by
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
            star_trivial, mul_assoc]
      _ = ∑ t : V, c u t * c v t := Finset.sum_congr rfl fun t _ ↦ by
          have hsq : Real.sqrt (μ t) * Real.sqrt (μ t) = μ t :=
            Real.mul_self_sqrt (hB_psd.eigenvalues_nonneg t)
          dsimp only [c]; conv_lhs => rw [← hsq]
          ring
  let Z : Fin k → V → Matrix (Fin P.dB) (Fin P.dB) ℂ :=
    fun a t ↦ ∑ u : V, (c u t : ℂ) • P.assemblage u a
  have hZ_herm : ∀ a t, (Z a t).IsHermitian := fun a t ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (P.assemblage_posSemidef u a).isHermitian.eq]
  let ρ : Matrix (Fin P.dB) (Fin P.dB) ℂ := P.marginalState
  let c₀ : ℝ := (ρ * ρ).trace.re
  have hc₀_pos : 0 < c₀ := marginalState_hs_pos P
  have hsumZ_a : ∀ t : V, ∑ a : Fin k, Z a t = ((∑ u : V, c u t : ℝ) : ℂ) • ρ := fun t ↦ by
    calc ∑ a : Fin k, ∑ u : V, (c u t : ℂ) • P.assemblage u a
      _ = ∑ u : V, (c u t : ℂ) • ∑ a : Fin k, P.assemblage u a := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.smul_sum]
      _ = (∑ u : V, (c u t : ℂ)) • ρ := by simp_rw [P.sum_assemblage]; rw [Finset.sum_smul]
      _ = ((∑ u : V, c u t : ℝ) : ℂ) • ρ := by simp [Complex.ofReal_sum]
  have hlower_t : ∀ t : V,
      (∑ u : V, c u t) ^ 2 * c₀ ≤ (k : ℝ) * ∑ a : Fin k, (Z a t * Z a t).trace.re := fun t ↦ by
    have hcs := sq_re_trace_sum_le_card_mul (fun a ↦ Z a t) (fun a ↦ hZ_herm a t)
    have hlhs : ((∑ a : Fin k, Z a t) * (∑ a : Fin k, Z a t)).trace.re =
        (∑ u : V, c u t) ^ 2 * c₀ := by
      rw [hsumZ_a t, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp only [c₀]; ring
    rwa [hlhs] at hcs
  have hlower_sum :
      (∑ u : V, ∑ v : V, B u v) * c₀ ≤
        (k : ℝ) * ∑ t : V, ∑ a : Fin k, (Z a t * Z a t).trace.re := by
    have hsumB : ∑ t : V, (∑ u : V, c u t) ^ 2 = ∑ u : V, ∑ v : V, B u v := by
      calc ∑ t : V, (∑ u : V, c u t) ^ 2
        _ = ∑ u : V, ∑ v : V, ∑ t : V, c u t * c v t := by
            simp_rw [sq, Finset.sum_mul_sum]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u : V, ∑ v : V, B u v :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ (hB_entry u v).symm
    have hle := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hlower_t t
    rwa [← Finset.sum_mul, hsumB, ← Finset.mul_sum] at hle
  have hupper_a : ∀ a : Fin k,
      ∑ t : V, (Z a t * Z a t).trace.re =
        ∑ u : V, B u u * (P.assemblage u a * P.assemblage u a).trace.re := fun a ↦ by
    have htr_eq :
        (∑ t : V, (Z a t * Z a t).trace) =
          ∑ u : V, (B u u : ℂ) * (P.assemblage u a * P.assemblage u a).trace := by
      have hexp : ∀ t : V, (Z a t * Z a t).trace = ∑ u : V, ∑ v : V,
          ((c u t * c v t : ℝ) : ℂ) * (P.assemblage u a * P.assemblage v a).trace := fun t ↦ by
        simp only [Z]; rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
      simp_rw [hexp]; rw [Finset.sum_comm]
      have hswap2 :
          (∑ u : V, ∑ t : V, ∑ v : V,
              ((c u t * c v t : ℝ) : ℂ) * (P.assemblage u a * P.assemblage v a).trace) =
            ∑ u : V, ∑ v : V, (B u v : ℂ) * (P.assemblage u a * P.assemblage v a).trace := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← hB_entry u v]
      rw [hswap2]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (by simp)
      by_cases hadj : G.Adj u v
      · rw [P.assemblage_mul_eq_zero hadj a, Matrix.trace_zero, mul_zero]
      · rw [hB_adj u v ⟨hvu.symm, hadj⟩, Complex.ofReal_zero, zero_mul]
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re htr_eq
  have hupper_sum : ∑ t : V, ∑ a : Fin k, (Z a t * Z a t).trace.re ≤ c₀ := by
    calc ∑ t : V, ∑ a : Fin k, (Z a t * Z a t).trace.re
      _ = ∑ a : Fin k, ∑ u : V, B u u * (P.assemblage u a * P.assemblage u a).trace.re := by
          rw [Finset.sum_comm]; simp_rw [hupper_a]
      _ = ∑ u : V, B u u * ∑ a : Fin k, (P.assemblage u a * P.assemblage u a).trace.re := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u : V, B u u * c₀ := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (sum_re_trace_assemblage_sq_le P u) hB_psd.diag_nonneg
      _ = c₀ := by simpa [Matrix.trace, Finset.sum_mul] using congrArg (· * c₀) hB_tr
  exact le_of_mul_le_mul_right
    (hlower_sum.trans (mul_le_mul_of_nonneg_left hupper_sum (Nat.cast_nonneg k))) hc₀_pos

/-- For any nonempty finite graph `G`, `Gᶜ.lovaszTheta ≤ entAssistedChromaticNumber G`. -/
theorem lovaszTheta_compl_le_entAssistedChromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Gᶜ.lovaszTheta ≤ (entAssistedChromaticNumber G : ℝ) := by
  obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber G
  exact lovaszTheta_compl_le_of_protocol P

/-- Combined spectral and source-coding sandwich (`\label{eq:prior-spectral-coding}`):
for any nonempty finite `D`-regular graph `G` with `1 ≤ D`,
`1 - D / minAdjEigenvalue G ≤ Gᶜ.lovaszTheta ≤ entAssistedChromaticNumber G`. -/
theorem one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl_le_entAssistedChromaticNumber
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ Gᶜ.lovaszTheta ∧
      Gᶜ.lovaszTheta ≤ (entAssistedChromaticNumber G : ℝ) :=
  ⟨one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl hreg hD,
    lovaszTheta_compl_le_entAssistedChromaticNumber G⟩

/-! ### 2. Direct Clique Lower Bound (`eq:block-clique-bound`) -/

/-- Direct clique lower bound (`\label{eq:block-clique-bound}`): any nonempty clique `S` of `G`
requires at least `S.card` messages in any perfect entanglement-assisted zero-error source-coding
protocol for `G`. -/
theorem clique_card_le_of_protocol {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) {S : Finset V} (hS : G.IsClique (S : Set V))
    (hSne : S.Nonempty) :
    S.card ≤ k := by
  let R := P.assemblage
  let ρ := P.marginalState
  let c : ℝ := (ρ * ρ).trace.re
  have hc_pos : 0 < c := marginalState_hs_pos P
  let T : Fin k → Matrix (Fin P.dB) (Fin P.dB) ℂ := fun a ↦ ∑ x ∈ S, R x a
  have hT_herm : ∀ a : Fin k, (T a).IsHermitian := fun a ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (P.assemblage_posSemidef x a).isHermitian.eq
  have hsum_T : ∑ a : Fin k, T a = (S.card : ℂ) • ρ := by
    calc ∑ a : Fin k, ∑ x ∈ S, R x a
      _ = ∑ x ∈ S, ∑ a : Fin k, R x a := Finset.sum_comm
      _ = (S.card : ℂ) • ρ := by
          dsimp only [R]; simp_rw [P.sum_assemblage]
          rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hlhs : ((∑ a : Fin k, T a) * (∑ a : Fin k, T a)).trace.re = (S.card : ℝ) ^ 2 * c := by
    rw [hsum_T, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Nat.cast_mul, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    push_cast; dsimp only [c]; ring
  have hcs := sq_re_trace_sum_le_card_mul T hT_herm
  rw [hlhs] at hcs
  have hT_orth : ∀ a : Fin k,
      (T a * T a).trace.re = ∑ x ∈ S, (R x a * R x a).trace.re := fun a ↦ by
    have htr : (T a * T a).trace = ∑ x ∈ S, (R x a * R x a).trace := by
      simp only [T]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_eq_single x (fun y hy hyx ↦ ?_)
        (fun hxnot ↦ (hxnot hx).elim)
      rw [P.assemblage_mul_eq_zero (hS hx hy hyx.symm) a, Matrix.trace_zero]
    simpa [Complex.re_sum] using congrArg Complex.re htr
  have hsum_R : ∑ a : Fin k, (T a * T a).trace.re ≤ (S.card : ℝ) * c := by
    calc ∑ a : Fin k, (T a * T a).trace.re
      _ = ∑ x ∈ S, ∑ a : Fin k, (R x a * R x a).trace.re := by
          simp_rw [hT_orth]; exact Finset.sum_comm
      _ ≤ ∑ _x ∈ S, c := Finset.sum_le_sum fun x _ ↦ sum_re_trace_assemblage_sq_le P x
      _ = (S.card : ℝ) * c := by simp
  have hchain : (S.card : ℝ) ^ 2 * c ≤ (k : ℝ) * ((S.card : ℝ) * c) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_R (Nat.cast_nonneg k))
  have htc_pos : 0 < (S.card : ℝ) * c := mul_pos (Nat.cast_pos.mpr hSne.card_pos) hc_pos
  exact_mod_cast le_of_mul_le_mul_right
    (by linarith [hchain] : (S.card : ℝ) * ((S.card : ℝ) * c) ≤ (k : ℝ) * ((S.card : ℝ) * c))
    htc_pos

/-- For any finite graph `G`, `G.cliqueNum ≤ entAssistedChromaticNumber G`. -/
theorem cliqueNum_le_entAssistedChromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ entAssistedChromaticNumber G := by
  by_cases hV : Nonempty V
  · have hpos : G.cliqueNum ≠ 0 := G.cliqueNum_ne_zero_of_finite
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    have hSne : S.Nonempty := Finset.card_pos.mp (hS.card_eq.symm ▸ Nat.pos_of_ne_zero hpos)
    obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber G
    simpa [hS.card_eq] using clique_card_le_of_protocol P hS.isClique hSne
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [G.cliqueNum_of_isEmpty]
    exact Nat.zero_le _

/-- Whenever `G` has an edge `G.Adj u v`, the $m$-fold strong power `G.strongPow m` contains a
clique of size `2 ^ m`, so `2 ^ m ≤ entAssistedChromaticNumber (G.strongPow m)`. -/
theorem two_pow_le_entAssistedChromaticNumber_strongPow {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) (m : ℕ) :
    2 ^ m ≤ entAssistedChromaticNumber (G.strongPow m) := by
  classical
  let φ : (Fin m → Bool) → (Fin m → V) := fun b i ↦ if b i then u else v
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ hEq; ext i
    have hi := congrFun hEq i
    cases h1 : b₁ i <;> cases h2 : b₂ i
    · rfl
    · exact absurd
        (by simpa only [φ, h1, h2, Bool.false_eq_true, ↓reduceIte] using hi.symm)
        (G.ne_of_adj huv)
    · exact absurd
        (by simpa only [φ, h1, h2, Bool.false_eq_true, ↓reduceIte] using hi)
        (G.ne_of_adj huv)
    · rfl
  let S : Finset (Fin m → V) := Finset.univ.image φ
  have hS_card : S.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hS_ne : S.Nonempty := ⟨φ (fun _ ↦ true), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hS_clique : (G.strongPow m).IsClique (S : Set (Fin m → V)) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨b₁, rfl⟩; rcases hy with ⟨b₂, rfl⟩
    refine ⟨hxy, fun i ↦ ?_⟩
    dsimp only [φ]
    cases b₁ i <;> cases b₂ i
    · exact Or.inl rfl
    · exact Or.inr huv.symm
    · exact Or.inr huv
    · exact Or.inl rfl
  obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber (G.strongPow m)
  simpa [hS_card] using clique_card_le_of_protocol P hS_clique hS_ne

/-! ### 3. Strong Product and Strong Power of Source Protocols -/

private lemma trace_submatrix_equiv {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (M : Matrix n n R) (e : m ≃ n) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ M i i

private lemma sum_kronecker_sum {α β m n R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (A : α → Matrix m m R) (B : β → Matrix n n R) :
    ∑ p : α × β, A p.1 ⊗ₖ B p.2 = (∑ a : α, A a) ⊗ₖ (∑ b : β, B b) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma trace_kronecker_swap_mul_kronecker
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ m₁ ℂ) (A₂ : Matrix m₂ m₂ ℂ)
    (B₁ : Matrix n₁ n₁ ℂ) (B₂ : Matrix n₂ n₂ ℂ)
    (σ₁ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) (σ₂ : Matrix (m₂ × n₂) (m₂ × n₂) ℂ) :
    (((A₁ ⊗ₖ A₂) ⊗ₖ (B₁ ⊗ₖ B₂)) *
        ((σ₁ ⊗ₖ σ₂).submatrix (Equiv.prodProdProdComm m₁ m₂ n₁ n₂)
          (Equiv.prodProdProdComm m₁ m₂ n₁ n₂))).trace =
      ((A₁ ⊗ₖ B₁) * σ₁).trace * ((A₂ ⊗ₖ B₂) * σ₂).trace := by
  let c := Equiv.prodProdProdComm m₁ m₂ n₁ n₂
  calc (((A₁ ⊗ₖ A₂) ⊗ₖ (B₁ ⊗ₖ B₂)) * ((σ₁ ⊗ₖ σ₂).submatrix c c)).trace
    _ = ∑ p : (m₁ × m₂) × (n₁ × n₂), ∑ q : (m₁ × m₂) × (n₁ × n₂),
          (((A₁ ⊗ₖ A₂) ⊗ₖ (B₁ ⊗ₖ B₂)) p q) * ((σ₁ ⊗ₖ σ₂) (c q) (c p)) := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    _ = ∑ x : (m₁ × n₁) × (m₂ × n₂), ∑ y : (m₁ × n₁) × (m₂ × n₂),
          (((A₁ ⊗ₖ A₂) ⊗ₖ (B₁ ⊗ₖ B₂)) (c.symm x) (c.symm y)) * ((σ₁ ⊗ₖ σ₂) y x) := by
        rw [← Equiv.sum_comp c.symm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Equiv.sum_comp c.symm]; simp
    _ = ∑ x₁ : m₁ × n₁, ∑ x₂ : m₂ × n₂, ∑ y₁ : m₁ × n₁, ∑ y₂ : m₂ × n₂,
          (((A₁ ⊗ₖ B₁) x₁ y₁ * σ₁ y₁ x₁) * ((A₂ ⊗ₖ B₂) x₂ y₂ * σ₂ y₂ x₂)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [c, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
          Matrix.kroneckerMap_apply]
        ring
    _ = ((A₁ ⊗ₖ B₁) * σ₁).trace * ((A₂ ⊗ₖ B₂) * σ₂).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        calc ∑ x₁ : m₁ × n₁, ∑ x₂ : m₂ × n₂, ∑ y₁ : m₁ × n₁, ∑ y₂ : m₂ × n₂,
              ((A₁ ⊗ₖ B₁) x₁ y₁ * σ₁ y₁ x₁) * ((A₂ ⊗ₖ B₂) x₂ y₂ * σ₂ y₂ x₂)
          _ = ∑ x₁ : m₁ × n₁, ∑ x₂ : m₂ × n₂,
                (∑ y₁ : m₁ × n₁, (A₁ ⊗ₖ B₁) x₁ y₁ * σ₁ y₁ x₁) *
                  (∑ y₂ : m₂ × n₂, (A₂ ⊗ₖ B₂) x₂ y₂ * σ₂ y₂ x₂) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                (Finset.sum_mul_sum _ _ _ _).symm
          _ = (∑ x₁ : m₁ × n₁, ∑ y₁ : m₁ × n₁, (A₁ ⊗ₖ B₁) x₁ y₁ * σ₁ y₁ x₁) *
                (∑ x₂ : m₂ × n₂, ∑ y₂ : m₂ × n₂, (A₂ ⊗ₖ B₂) x₂ y₂ * σ₂ y₂ x₂) :=
              (Finset.sum_mul_sum _ _ _ _).symm

private lemma strongProd_bobEffect_cases {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {dB₁ dB₂ k₁ k₂ : ℕ}
    (P_bob : Sym2 V → Fin k₁ → V → Matrix (Fin dB₁) (Fin dB₁) ℂ)
    (Q_bob : Sym2 W → Fin k₂ → W → Matrix (Fin dB₂) (Fin dB₂) ℂ)
    (eB : Fin (dB₁ * dB₂) ≃ Fin dB₁ × Fin dB₂) (eK : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂)
    {u v : V × W} (huv : (G ⊠ H).Adj u v) (a : Fin (k₁ * k₂)) :
    (u.1 = v.1 ∧ H.Adj u.2 v.2 ∧ ∀ x : V × W,
      (if s(u, v).out.1.1 = s(u, v).out.2.1 then
        ((1 : Matrix (Fin dB₁) (Fin dB₁) ℂ) ⊗ₖ
          Q_bob s(s(u, v).out.1.2, s(u, v).out.2.2) (eK a).2 x.2).submatrix eB eB
      else
        (P_bob s(s(u, v).out.1.1, s(u, v).out.2.1) (eK a).1 x.1 ⊗ₖ
          (1 : Matrix (Fin dB₂) (Fin dB₂) ℂ)).submatrix eB eB) =
      ((1 : Matrix (Fin dB₁) (Fin dB₁) ℂ) ⊗ₖ
        Q_bob s(u.2, v.2) (eK a).2 x.2).submatrix eB eB) ∨
    (u.1 ≠ v.1 ∧ G.Adj u.1 v.1 ∧ ∀ x : V × W,
      (if s(u, v).out.1.1 = s(u, v).out.2.1 then
        ((1 : Matrix (Fin dB₁) (Fin dB₁) ℂ) ⊗ₖ
          Q_bob s(s(u, v).out.1.2, s(u, v).out.2.2) (eK a).2 x.2).submatrix eB eB
      else
        (P_bob s(s(u, v).out.1.1, s(u, v).out.2.1) (eK a).1 x.1 ⊗ₖ
          (1 : Matrix (Fin dB₂) (Fin dB₂) ℂ)).submatrix eB eB) =
      (P_bob s(u.1, v.1) (eK a).1 x.1 ⊗ₖ
        (1 : Matrix (Fin dB₂) (Fin dB₂) ℂ)).submatrix eB eB) := by
  have hout : (s(u, v).out.1 = u ∧ s(u, v).out.2 = v) ∨
      (s(u, v).out.1 = v ∧ s(u, v).out.2 = u) :=
    Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v))
  rw [SimpleGraph.strongProd_adj] at huv
  by_cases h1 : u.1 = v.1
  · refine Or.inl ⟨h1, huv.2.2.resolve_left fun hu2 ↦ huv.1 (Prod.ext h1 hu2), fun x ↦ ?_⟩
    rcases hout with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [hp, hq]; simp only [h1, ↓reduceIte]
    · rw [hp, hq]; simp only [h1.symm, ↓reduceIte]; rw [Sym2.eq_swap]
  · refine Or.inr ⟨h1, huv.2.1.resolve_left h1, fun x ↦ ?_⟩
    rcases hout with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [hp, hq]; simp only [h1, ↓reduceIte]
    · rw [hp, hq]; simp only [Ne.symm h1, ↓reduceIte]; rw [Sym2.eq_swap]

/-- Strong product of two entanglement-assisted zero-error source-coding protocols:
given a `k₁`-message protocol for `G` and a `k₂`-message protocol for `H`, their tensor product
yields a `(k₁ * k₂)`-message protocol for `G ⊠ H`. -/
noncomputable def EntAssistedSourceProtocol.strongProd {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k₁ k₂ : ℕ}
    (P : EntAssistedSourceProtocol G k₁) (Q : EntAssistedSourceProtocol H k₂) :
    EntAssistedSourceProtocol (G ⊠ H) (k₁ * k₂) :=
  let _ : DecidableEq V := Classical.decEq V
  let eA : Fin (P.dA * Q.dA) ≃ Fin P.dA × Fin Q.dA := finProdFinEquiv.symm
  let eB : Fin (P.dB * Q.dB) ≃ Fin P.dB × Fin Q.dB := finProdFinEquiv.symm
  let eK : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  let eAB : Fin (P.dA * Q.dA) × Fin (P.dB * Q.dB) ≃
      (Fin P.dA × Fin P.dB) × (Fin Q.dA × Fin Q.dB) :=
    (eA.prodCongr eB).trans (Equiv.prodProdProdComm _ _ _ _)
  { dA := P.dA * Q.dA
    dB := P.dB * Q.dB
    σ := (P.σ ⊗ₖ Q.σ).submatrix eAB eAB
    isDensity_σ := by
      rw [Matrix.isDensityMatrix_iff]
      refine ⟨(P.isDensity_σ.posSemidef.kronecker Q.isDensity_σ.posSemidef).submatrix eAB, ?_⟩
      rw [trace_submatrix_equiv, Matrix.trace_kronecker, P.isDensity_σ.trace,
        Q.isDensity_σ.trace, mul_one]
    alicePOVM := fun x a ↦ (P.alicePOVM x.1 (eK a).1 ⊗ₖ Q.alicePOVM x.2 (eK a).2).submatrix eA eA
    alicePOVM_isPOVM := fun x ↦ by
      refine ⟨fun a ↦ ((P.alicePOVM_isPOVM x.1).1 (eK a).1).kronecker
        ((Q.alicePOVM_isPOVM x.2).1 (eK a).2) |>.submatrix eA, ?_⟩
      have hsum : (∑ a : Fin (k₁ * k₂),
          (P.alicePOVM x.1 (eK a).1 ⊗ₖ Q.alicePOVM x.2 (eK a).2).submatrix eA eA) =
          (∑ p : Fin k₁ × Fin k₂,
            P.alicePOVM x.1 p.1 ⊗ₖ Q.alicePOVM x.2 p.2).submatrix eA eA := by
        ext i j; simp only [Matrix.sum_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp eK fun p ↦ (P.alicePOVM x.1 p.1 ⊗ₖ Q.alicePOVM x.2 p.2) (eA i) (eA j)
      rw [hsum, sum_kronecker_sum, (P.alicePOVM_isPOVM x.1).2, (Q.alicePOVM_isPOVM x.2).2,
        Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    bobEffect := fun L a x ↦
      if L.out.1.1 = L.out.2.1 then
        ((1 : Matrix (Fin P.dB) (Fin P.dB) ℂ) ⊗ₖ
          Q.bobEffect s(L.out.1.2, L.out.2.2) (eK a).2 x.2).submatrix eB eB
      else
        (P.bobEffect s(L.out.1.1, L.out.2.1) (eK a).1 x.1 ⊗ₖ
          (1 : Matrix (Fin Q.dB) (Fin Q.dB) ℂ)).submatrix eB eB
    bobEffect_posSemidef := fun u v huv a ↦ by
      rcases strongProd_bobEffect_cases P.bobEffect Q.bobEffect eB eK huv a with
        ⟨_, h2, hb⟩ | ⟨_, h1, hb⟩
      · rw [hb u]
        exact (Matrix.PosSemidef.one.kronecker
          (Q.bobEffect_posSemidef u.2 v.2 h2 (eK a).2)).submatrix eB
      · rw [hb u]
        exact ((P.bobEffect_posSemidef u.1 v.1 h1 (eK a).1).kronecker
          Matrix.PosSemidef.one).submatrix eB
    bobEffect_add := fun u v huv a ↦ by
      have hadd : ∀ A B : Matrix (Fin P.dB × Fin Q.dB) (Fin P.dB × Fin Q.dB) ℂ,
          A.submatrix eB eB + B.submatrix eB eB = (A + B).submatrix eB eB := fun _ _ ↦ rfl
      rcases strongProd_bobEffect_cases P.bobEffect Q.bobEffect eB eK huv a with
        ⟨_, h2, hb⟩ | ⟨_, h1, hb⟩
      · rw [hb u, hb v, hadd, ← Matrix.kronecker_add, Q.bobEffect_add u.2 v.2 h2 (eK a).2,
          Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
      · rw [hb u, hb v, hadd, ← Matrix.add_kronecker, P.bobEffect_add u.1 v.1 h1 (eK a).1,
          Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    zero_error := fun u v huv a ↦ by
      let eP := eA.prodCongr eB
      let c := Equiv.prodProdProdComm (Fin P.dA) (Fin Q.dA) (Fin P.dB) (Fin Q.dB)
      have hfactor : ∀ (A₁ : Matrix (Fin P.dA) (Fin P.dA) ℂ)
          (A₂ : Matrix (Fin Q.dA) (Fin Q.dA) ℂ)
          (B₁ : Matrix (Fin P.dB) (Fin P.dB) ℂ) (B₂ : Matrix (Fin Q.dB) (Fin Q.dB) ℂ),
          (((A₁ ⊗ₖ A₂).submatrix eA eA ⊗ₖ (B₁ ⊗ₖ B₂).submatrix eB eB) *
              (P.σ ⊗ₖ Q.σ).submatrix eAB eAB).trace =
            ((A₁ ⊗ₖ B₁) * P.σ).trace * ((A₂ ⊗ₖ B₂) * Q.σ).trace := fun A₁ A₂ B₁ B₂ ↦ by
        have hk : (A₁ ⊗ₖ A₂).submatrix eA eA ⊗ₖ (B₁ ⊗ₖ B₂).submatrix eB eB =
            ((A₁ ⊗ₖ A₂) ⊗ₖ (B₁ ⊗ₖ B₂)).submatrix eP eP := rfl
        have hσ : (P.σ ⊗ₖ Q.σ).submatrix eAB eAB = ((P.σ ⊗ₖ Q.σ).submatrix c c).submatrix eP eP :=
          rfl
        rw [hk, hσ, Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
        exact trace_kronecker_swap_mul_kronecker A₁ A₂ B₁ B₂ P.σ Q.σ
      rcases strongProd_bobEffect_cases P.bobEffect Q.bobEffect eB eK huv a with
        ⟨_, h2, hb⟩ | ⟨_, h1, hb⟩
      · rw [hb v, hfactor, Q.zero_error u.2 v.2 h2 (eK a).2, mul_zero]
      · rw [hb v, hfactor, P.zero_error u.1 v.1 h1 (eK a).1, zero_mul] }

/-- Reindex the classical message alphabet of an entanglement-assisted zero-error source-coding
protocol along an equality `k₁ = k₂`. -/
noncomputable def EntAssistedSourceProtocol.castMessages {V : Type*} {G : SimpleGraph V}
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (P : EntAssistedSourceProtocol G k₁) :
    EntAssistedSourceProtocol G k₂ where
  dA := P.dA
  dB := P.dB
  σ := P.σ
  isDensity_σ := P.isDensity_σ
  alicePOVM x a := P.alicePOVM x (finCongr h.symm a)
  alicePOVM_isPOVM x := ⟨fun a ↦ (P.alicePOVM_isPOVM x).1 _, by
    simpa [← Equiv.sum_comp (finCongr h.symm)] using (P.alicePOVM_isPOVM x).2⟩
  bobEffect L a x := P.bobEffect L (finCongr h.symm a) x
  bobEffect_posSemidef u v huv a := P.bobEffect_posSemidef u v huv _
  bobEffect_add u v huv a := P.bobEffect_add u v huv _
  zero_error u v huv a := P.zero_error u v huv _

/-- The $m$-fold strong power of an entanglement-assisted zero-error source-coding protocol:
for `1 ≤ m`, a `k`-message protocol for `G` yields a `k ^ m`-message protocol for
`G.strongPow m`. -/
noncomputable def EntAssistedSourceProtocol.strongPow {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) (m : ℕ) (hm : 1 ≤ m) :
    EntAssistedSourceProtocol (G.strongPow m) (k ^ m) :=
  Nat.leRecOn (motive := fun r ↦ EntAssistedSourceProtocol (G.strongPow r) (k ^ r)) hm
    (fun {r} ih ↦ EntAssistedSourceProtocol.castMessages (pow_succ' k r).symm
      ((P.strongProd ih).pullbackHom (SimpleGraph.Iso.strongPowSucc G r).toHom))
    (EntAssistedSourceProtocol.castMessages (pow_one k).symm
      (P.pullbackHom (SimpleGraph.Iso.strongPowOne G).toHom))

/-- Submultiplicativity of the entanglement-assisted chromatic number under strong graph powers:
for `1 ≤ m`, `entAssistedChromaticNumber (G.strongPow m) ≤ entAssistedChromaticNumber G ^ m`. -/
theorem entAssistedChromaticNumber_strongPow_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (hm : 1 ≤ m) :
    entAssistedChromaticNumber (G.strongPow m) ≤ entAssistedChromaticNumber G ^ m := by
  obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber G
  exact entAssistedChromaticNumber_le_of_protocol (P.strongPow m hm)

/-! ### 4. Block Coding Optimality (`cor:source-block-coding`) -/

/-- Exact evaluation of `((balancedHadamardGraph q ℓ n)ᶜ).lovaszTheta` in the even-parity regime
(`\label{eq:source-theta-tight}`):
`n = 1 - D / τ = (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta`. -/
theorem lovaszTheta_compl_balancedHadamardGraph_of_even {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] :
    (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta = (n : ℝ) := by
  have hsand := one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl_le_entAssistedChromaticNumber
    (isRegularOfDegree_balancedHadamardGraph hq hℓ hn) (balancedDegree_pos hn)
  have hτ := minAdjEigenvalue_balancedHadamardGraph_of_even hq hℓ hn hpar
  have hn3 : 3 ≤ n := three_le_of_even_balanced hq hℓ hn hpar
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) := Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hcalc :
      1 - (balancedDegree q ℓ n : ℝ) / minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
        (n : ℝ) := by
    rw [hτ]; field_simp [hDpos.ne', hn1_pos.ne']; ring
  have hchi := (entAssistedChromaticNumber_balancedHadamardGraph_of_even hq hℓ hn hpar).1
  linarith [hsand.1, hsand.2, hcalc, show (entAssistedChromaticNumber
    (balancedHadamardGraph q ℓ n) : ℝ) = (n : ℝ) from by exact_mod_cast hchi]

/-- Exact evaluation of `((balancedHadamardGraph q ℓ n).strongPow m)ᶜ.lovaszTheta` in the
even-parity regime for `1 ≤ m`. -/
theorem lovaszTheta_compl_strongPow_balancedHadamardGraph_of_even {q ℓ n m : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) (hm : 1 ≤ m) [NeZero q] :
    ((balancedHadamardGraph q ℓ n).strongPow m)ᶜ.lovaszTheta = (n : ℝ) ^ m := by
  rw [lovaszTheta_compl_strongPow _ hm,
    lovaszTheta_compl_balancedHadamardGraph_of_even hq hℓ hn hpar]

private lemma nat_clog_two_pow_bounds {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (Nat.clog 2 (n ^ m) : ℝ) - 1 < (m : ℝ) * Real.logb 2 (n : ℝ) ∧
      (m : ℝ) * Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 (n ^ m) : ℝ) := by
  have hpow_gt : 1 < n ^ m := one_lt_pow₀ (by omega : 1 < n) (by omega : m ≠ 0)
  have hclog_pos : 0 < Nat.clog 2 (n ^ m) := Nat.clog_pos one_lt_two hpow_gt
  have hlow_real : (2 : ℝ) ^ ((Nat.clog 2 (n ^ m) : ℝ) - 1) < (n : ℝ) ^ m := by
    have h1_nat : 2 ^ (Nat.clog 2 (n ^ m) - 1) < n ^ m := by
      by_contra hle
      rw [not_lt, ← Nat.clog_le_iff_le_pow one_lt_two] at hle
      omega
    have h1 : ((2 ^ (Nat.clog 2 (n ^ m) - 1) : ℕ) : ℝ) < ((n ^ m : ℕ) : ℝ) := by
      exact_mod_cast h1_nat
    push_cast [Nat.cast_sub hclog_pos] at h1
    rwa [← Real.rpow_natCast (2 : ℝ) (Nat.clog 2 (n ^ m) - 1),
      Nat.cast_sub hclog_pos, Nat.cast_one] at h1
  have hupp_real : (n : ℝ) ^ m ≤ (2 : ℝ) ^ (Nat.clog 2 (n ^ m) : ℝ) := by
    have h1 : ((n ^ m : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 (n ^ m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pow_clog one_lt_two (n ^ m)
    push_cast at h1; rwa [← Real.rpow_natCast (2 : ℝ) (Nat.clog 2 (n ^ m))] at h1
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (by exact_mod_cast (by omega : 0 < n)) m
  rw [← Real.logb_pow 2 (n : ℝ) m]
  exact ⟨(Real.lt_logb_iff_rpow_lt one_lt_two hnm_pos).mpr hlow_real,
    (Real.logb_le_iff_le_rpow one_lt_two hnm_pos).mpr hupp_real⟩

/-- Even-parity block coding optimality (`\label{cor:source-block-coding}`): for `2 ≤ q`, `1 ≤ ℓ`,
`n = q * ℓ`, `Even ((q - 1) * ℓ)`, and `1 ≤ m`, `χ*(Ω^{\boxtimes m}) = n ^ m`, the optimal
fixed-length bit cost equals `Nat.clog 2 (n ^ m) = ⌈m * log₂ n⌉`, and the amortized bit cost per
instance tends to `Real.logb 2 n` as `m → ∞`. -/
theorem entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_even {q ℓ n m : ℕ}
    (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ))
    (hm : 1 ≤ m) [NeZero q] :
    entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m) = n ^ m ∧
      Nat.clog 2 (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m)) =
        Nat.clog 2 (n ^ m) ∧
      (Nat.clog 2 (n ^ m) : ℤ) = ⌈(m : ℝ) * Real.logb 2 (n : ℝ)⌉ ∧
      Filter.Tendsto
        (fun r : ℕ ↦
          (Nat.clog 2
            (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)) : ℝ) /
            (r : ℝ))
        Filter.atTop (nhds (Real.logb 2 (n : ℝ))) := by
  have hchi_r : ∀ r : ℕ, 1 ≤ r →
      entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r) = n ^ r := by
    intro r hr
    have hle : entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r) ≤ n ^ r := by
      calc entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)
        _ ≤ entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) ^ r :=
            entAssistedChromaticNumber_strongPow_le _ r hr
        _ = n ^ r := by
            rw [(entAssistedChromaticNumber_balancedHadamardGraph_of_even hq hℓ hn hpar).1]
    have hge_real : (n : ℝ) ^ r ≤
        (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r) : ℝ) := by
      rw [← lovaszTheta_compl_strongPow_balancedHadamardGraph_of_even hq hℓ hn hpar hr]
      exact lovaszTheta_compl_le_entAssistedChromaticNumber _
    exact le_antisymm hle (by exact_mod_cast hge_real)
  have hchi_m : entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m) = n ^ m :=
    hchi_r m hm
  have hn3 : 3 ≤ n := three_le_of_even_balanced hq hℓ hn hpar
  have hn2 : 2 ≤ n := by omega
  have hceil : (Nat.clog 2 (n ^ m) : ℤ) = ⌈(m : ℝ) * Real.logb 2 (n : ℝ)⌉ := by
    obtain ⟨h1, h2⟩ := nat_clog_two_pow_bounds hn2 hm
    exact (Int.ceil_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩).symm
  have htend :
      Filter.Tendsto
        (fun r : ℕ ↦
          (Nat.clog 2
            (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)) : ℝ) /
            (r : ℝ))
        Filter.atTop (nhds (Real.logb 2 (n : ℝ))) := by
    have hev_lo : ∀ᶠ r : ℕ in Filter.atTop,
        Real.logb 2 (n : ℝ) ≤
          (Nat.clog 2
            (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)) : ℝ) /
            (r : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
      rw [hchi_r r hr, le_div_iff₀ (Nat.cast_pos.mpr hr), mul_comm]
      exact (nat_clog_two_pow_bounds hn2 hr).2
    have hev_hi : ∀ᶠ r : ℕ in Filter.atTop,
        (Nat.clog 2
          (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)) : ℝ) /
          (r : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 / (r : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      rw [hchi_r r hr, div_le_iff₀ hr_pos]
      have h1 := (nat_clog_two_pow_bounds hn2 hr).1
      have hcalc : (Real.logb 2 (n : ℝ) + 1 / (r : ℝ)) * (r : ℝ) =
          (r : ℝ) * Real.logb 2 (n : ℝ) + 1 := by field_simp [hr_pos.ne']
      linarith
    have hlim_hi : Filter.Tendsto (fun r : ℕ ↦ Real.logb 2 (n : ℝ) + 1 / (r : ℝ))
        Filter.atTop (nhds (Real.logb 2 (n : ℝ))) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hev_lo hev_hi
  exact ⟨hchi_m, by rw [hchi_m], hceil, htend⟩

/-- Explicit proper `(2 ^ m)`-coloring of `(balancedHadamardGraph q ℓ n).strongPow m` in the
odd-parity regime obtained by applying `oddBipartitionLabel` coordinatewise. -/
noncomputable def oddStrongPowColoring {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hodd : Odd ((q - 1) * ℓ)) (m : ℕ) :
    ((balancedHadamardGraph q ℓ n).strongPow m).Coloring (Fin (2 ^ m)) :=
  let e : (Fin m → Fin 2) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq (by simp)
  let lbl : (Fin n → ZMod q) → Fin 2 := fun z ↦ ⟨oddBipartitionLabel z, by
    rcases oddBipartitionLabel_eq_zero_or_one z with h | h <;> omega⟩
  SimpleGraph.Coloring.mk
    (fun x ↦ e fun i ↦ lbl (x i))
    (fun {u v} huv hEq ↦ by
      rcases huv with ⟨hne, hcoord⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have hadj : (balancedHadamardGraph q ℓ n).Adj (u i) (v i) := (hcoord i).resolve_left hi
      have hvec : (fun j : Fin m ↦ lbl (u j)) = fun j : Fin m ↦ lbl (v j) := e.injective hEq
      have hval : oddBipartitionLabel (u i) = oddBipartitionLabel (v i) :=
        congrArg Fin.val (congrFun hvec i)
      have hflip := oddBipartitionLabel_eq_one_sub_of_adj hq hℓ hodd hadj
      rcases oddBipartitionLabel_eq_zero_or_one (u i) with h | h <;> omega)

/-- Deterministic entanglement-free `1 × 1` zero-error source-coding protocol with `2 ^ m`
messages for `(balancedHadamardGraph q ℓ n).strongPow m` in the odd-parity regime. -/
noncomputable def oddStrongPowProtocol {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hodd : Odd ((q - 1) * ℓ)) (m : ℕ) :
    EntAssistedSourceProtocol ((balancedHadamardGraph q ℓ n).strongPow m) (2 ^ m) :=
  EntAssistedSourceProtocol.ofColoring (oddStrongPowColoring hq hℓ hodd m)

/-- Odd-parity block coding optimality (`\label{cor:source-block-coding}`): for `2 ≤ q`, `1 ≤ ℓ`,
`n = q * ℓ`, `Odd ((q - 1) * ℓ)`, and `1 ≤ m`, `χ*(Ω^{\boxtimes m}) = 2 ^ m`, attained by the
deterministic `1`-dimensional protocol `oddStrongPowProtocol` with fixed-length cost `m` bits
(`1` bit per instance) and asymptotic cost `1` bit per instance. -/
theorem entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_odd {q ℓ n m : ℕ}
    (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hodd : Odd ((q - 1) * ℓ))
    (hm : 1 ≤ m) [NeZero q] :
    entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m) = 2 ^ m ∧
      (oddStrongPowProtocol (n := n) hq hℓ hodd m).dA = 1 ∧
      (oddStrongPowProtocol (n := n) hq hℓ hodd m).dB = 1 ∧
      Nat.clog 2 (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m)) = m ∧
      (Nat.clog 2
        (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m)) : ℝ) /
        (m : ℝ) = 1 ∧
      Filter.Tendsto
        (fun r : ℕ ↦
          (Nat.clog 2
            (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)) : ℝ) /
            (r : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
  have hdeg_pos : 0 < ((balancedHadamardGraph q ℓ n).neighborFinset 0).card := by
    rw [← SimpleGraph.degree, isRegularOfDegree_balancedHadamardGraph hq hℓ hn 0]
    exact balancedDegree_pos hn
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdeg_pos
  have hadj0 : (balancedHadamardGraph q ℓ n).Adj 0 v₀ :=
    ((balancedHadamardGraph q ℓ n).mem_neighborFinset 0 v₀).mp hv₀
  have hchi_r : ∀ r : ℕ,
      entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r) = 2 ^ r := fun r ↦
    le_antisymm (entAssistedChromaticNumber_le_of_protocol (oddStrongPowProtocol hq hℓ hodd r))
      (two_pow_le_entAssistedChromaticNumber_strongPow hadj0 r)
  have hbit : ∀ r : ℕ,
      Nat.clog 2 (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)) = r :=
    fun r ↦ by rw [hchi_r r]; exact Nat.clog_pow 2 r one_lt_two
  have hrate :
      (Nat.clog 2
        (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m)) : ℝ) /
        (m : ℝ) = 1 := by
    rw [hbit m, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have htend :
      Filter.Tendsto
        (fun r : ℕ ↦
          (Nat.clog 2
            (entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow r)) : ℝ) /
            (r : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    rw [hbit r, div_self (Nat.cast_ne_zero.mpr (by omega))]
  exact ⟨hchi_r m, rfl, rfl, hbit m, hrate, htend⟩

/-- Combined parity classification (`\label{eq:source-block-optimality}`): for `2 ≤ q`, `1 ≤ ℓ`,
`n = q * ℓ`, and `1 ≤ m`, `χ*(Ω^{\boxtimes m}) = n ^ m` when `(q - 1) * ℓ` is even and `2 ^ m`
when `(q - 1) * ℓ` is odd. -/
theorem entAssistedChromaticNumber_strongPow_balancedHadamardGraph {q ℓ n m : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hm : 1 ≤ m) [NeZero q] :
    (Even ((q - 1) * ℓ) →
      entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m) = n ^ m) ∧
    (Odd ((q - 1) * ℓ) →
      entAssistedChromaticNumber ((balancedHadamardGraph q ℓ n).strongPow m) = 2 ^ m) :=
  ⟨fun h ↦ (entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_even hq hℓ hn h hm).1,
   fun h ↦ (entAssistedChromaticNumber_strongPow_balancedHadamardGraph_of_odd hq hℓ hn h hm).1⟩

/-! ### 5. Operational `m`-Tuple-of-Pairs Block Protocols (`cor:source-block-coding`) -/

/-- Select one candidate word from each pair in `L : Fin m → Sym2 V` according to the bit
vector `b : Fin m → Fin 2`. -/
noncomputable def pairWord {V : Type*} {m : ℕ} (L : Fin m → Sym2 V) (b : Fin m → Fin 2) :
    Fin m → V :=
  fun i ↦ if b i = 0 then (L i).out.1 else (L i).out.2

/-- Definitional expansion of `pairWord`. -/
theorem pairWord_def {V : Type*} {m : ℕ} (L : Fin m → Sym2 V) (b : Fin m → Fin 2) :
    pairWord L b = fun i ↦ if b i = 0 then (L i).out.1 else (L i).out.2 :=
  rfl

/-- Operational `m`-tuple-of-pairs entanglement-assisted zero-error source-coding protocol
(`cor:source-block-coding`): Alice receives `m` words `x : Fin m → V`, Bob receives one allowed
candidate pair `L i` (an edge of `G`) for each word `i : Fin m`, and Bob decodes all `m` words
simultaneously with zero error for every tuple of candidate pairs and every candidate choice. -/
structure BlockSourceProtocol {V : Type*} (G : SimpleGraph V) (m k : ℕ) where
  /-- Dimension of Alice's local Hilbert space. -/
  dA : ℕ
  /-- Dimension of Bob's local Hilbert space. -/
  dB : ℕ
  /-- Shared bipartite quantum density matrix on `Fin dA × Fin dB`. -/
  σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  /-- Proof that `σ` is a valid density matrix. -/
  isDensity_σ : σ.IsDensityMatrix
  /-- Alice's joint measurement POVM indexed by input word tuple `x : Fin m → V` and message
  `a : Fin k`. -/
  alicePOVM : (Fin m → V) → Fin k → Matrix (Fin dA) (Fin dA) ℂ
  /-- Proof that `alicePOVM x` is a valid POVM for every input tuple `x`. -/
  alicePOVM_isPOVM : ∀ x : Fin m → V, IsPOVM (alicePOVM x)
  /-- Bob's joint measurement POVM indexed by candidate-pair tuple `L : Fin m → Sym2 V`,
  received message `a : Fin k`, and candidate choice `b : Fin m → Fin 2`. -/
  bobPOVM : (Fin m → Sym2 V) → Fin k → (Fin m → Fin 2) → Matrix (Fin dB) (Fin dB) ℂ
  /-- Proof that `bobPOVM L a` is a valid POVM for every tuple of edges `L` and message `a`. -/
  bobPOVM_isPOVM : ∀ (L : Fin m → Sym2 V), (∀ i : Fin m, G.Adj (L i).out.1 (L i).out.2) →
    ∀ a : Fin k, IsPOVM (bobPOVM L a)
  /-- Zero-error recovery guarantee: when Bob holds edge tuple `L` and Alice holds candidate
  `pairWord L b`, Bob never outputs any distinct candidate `b' ≠ b`. -/
  zero_error : ∀ (L : Fin m → Sym2 V), (∀ i : Fin m, G.Adj (L i).out.1 (L i).out.2) →
    ∀ (a : Fin k) (b b' : Fin m → Fin 2), b ≠ b' →
      ((alicePOVM (pairWord L b) a ⊗ₖ bobPOVM L a b') * σ).trace = 0

private lemma pairWord_strongPow_adj {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {L : Fin m → Sym2 V} (hL : ∀ i : Fin m, G.Adj (L i).out.1 (L i).out.2)
    {b₁ b₂ : Fin m → Fin 2} (hb : b₁ ≠ b₂) :
    (G.strongPow m).Adj (pairWord L b₁) (pairWord L b₂) := by
  rw [SimpleGraph.strongPow_adj]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  refine ⟨fun hEq ↦ hb (funext fun i ↦ ?_), fun i ↦ ?_⟩
  · have hi := congrFun hEq i
    have hne : (L i).out.1 ≠ (L i).out.2 := G.ne_of_adj (hL i)
    rcases hfin2 (b₁ i) with h1 | h1 <;> rcases hfin2 (b₂ i) with h2 | h2
    · rw [h1, h2]
    · exact (hne (by simpa [pairWord, h1, h2] using hi)).elim
    · exact (hne.symm (by simpa [pairWord, h1, h2] using hi)).elim
    · rw [h1, h2]
  · rcases hfin2 (b₁ i) with h1 | h1 <;> rcases hfin2 (b₂ i) with h2 | h2
    · exact Or.inl (by simp [pairWord, h1, h2])
    · exact Or.inr (by simpa [pairWord, h1, h2] using hL i)
    · exact Or.inr (by simpa [pairWord, h1, h2] using (hL i).symm)
    · exact Or.inl (by simp [pairWord, h1, h2])

private lemma block_isometric_basis_mulVec {d h : ℕ}
    {H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin d))} (b : OrthonormalBasis (Fin h) ℂ H₀)
    (W : Matrix (Fin d) (Fin h) ℂ) (hW : ∀ i r, W i r = (b r : EuclideanSpace ℂ (Fin d)) i)
    (v : EuclideanSpace ℂ (Fin h)) :
    W.toEuclideanLin v = ∑ r : Fin h, v r • (b r : EuclideanSpace ℂ (Fin d)) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hW, mul_comm]

private lemma block_isometric_proj_eq {d h : ℕ}
    {H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin d))} (b : OrthonormalBasis (Fin h) ℂ H₀)
    (W : Matrix (Fin d) (Fin h) ℂ) (hW : ∀ i r, W i r = (b r : EuclideanSpace ℂ (Fin d)) i)
    {x : EuclideanSpace ℂ (Fin d)} (hx : x ∈ H₀) :
    W.toEuclideanLin (Wᴴ.toEuclideanLin x) = x := by
  rw [block_isometric_basis_mulVec b W hW]
  have hcoeff : ∀ r : Fin h, Wᴴ.toEuclideanLin x r = ⟪b r, (⟨x, hx⟩ : H₀)⟫_ℂ := fun r ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hW]
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, mul_comm]
  simp_rw [hcoeff]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using
    congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)

private noncomputable def orthSupportPOVM {d : ℕ} {β : Type*} [Fintype β]
    [DecidableEq β] (b₀ : β) (R : β → Matrix (Fin d) (Fin d) ℂ) :
    β → Matrix (Fin d) (Fin d) ℂ :=
  let K : β → Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    fun b ↦ LinearMap.range (Matrix.toEuclideanLin (R b))
  let e : ∀ b : β, OrthonormalBasis (Fin (Module.finrank ℂ (K b))) ℂ (K b) :=
    fun b ↦ stdOrthonormalBasis ℂ (K b)
  let W : ∀ b : β, Matrix (Fin d) (Fin (Module.finrank ℂ (K b))) ℂ :=
    fun b ↦ Matrix.of fun i r ↦ (e b r : EuclideanSpace ℂ (Fin d)) i
  let P : β → Matrix (Fin d) (Fin d) ℂ := fun b ↦ W b * (W b)ᴴ
  let Psum : Matrix (Fin d) (Fin d) ℂ := ∑ b : β, P b
  fun b ↦ if b = b₀ then P b₀ + (1 - Psum) else P b

private lemma orthSupportPOVM_spec {d : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (b₀ : β) {R : β → Matrix (Fin d) (Fin d) ℂ}
    (hHerm : ∀ b, (R b).IsHermitian) (hOrth : ∀ b₁ b₂, b₁ ≠ b₂ → R b₁ * R b₂ = 0) :
    IsPOVM (orthSupportPOVM b₀ R) ∧
      ∀ b b', b ≠ b' → orthSupportPOVM b₀ R b' * R b = 0 := by
  let K : β → Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    fun b ↦ LinearMap.range (Matrix.toEuclideanLin (R b))
  let e : ∀ b : β, OrthonormalBasis (Fin (Module.finrank ℂ (K b))) ℂ (K b) :=
    fun b ↦ stdOrthonormalBasis ℂ (K b)
  let W : ∀ b : β, Matrix (Fin d) (Fin (Module.finrank ℂ (K b))) ℂ :=
    fun b ↦ Matrix.of fun i r ↦ (e b r : EuclideanSpace ℂ (Fin d)) i
  let P : β → Matrix (Fin d) (Fin d) ℂ := fun b ↦ W b * (W b)ᴴ
  let Psum : Matrix (Fin d) (Fin d) ℂ := ∑ b : β, P b
  let Prem : Matrix (Fin d) (Fin d) ℂ := 1 - Psum
  have hWW : ∀ b : β, (W b)ᴴ * W b = 1 := fun b ↦ by
    ext r₁ r₂
    have hdot : ⟪e b r₁, e b r₂⟫_ℂ = ∑ i : Fin d, star (W b i r₁) * W b i r₂ := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, W, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    change ∑ i : Fin d, star (W b i r₁) * W b i r₂ = _
    rw [← hdot, orthonormal_iff_ite.mp (e b).orthonormal r₁ r₂, Matrix.one_apply]
  have hP_herm : ∀ b : β, (P b).IsHermitian := fun b ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP_psd : ∀ b : β, (P b).PosSemidef := fun b ↦ by
    simpa [P] using Matrix.posSemidef_conjTranspose_mul_self (W b)ᴴ
  have hW_R_zero : ∀ {b₁ b₂ : β}, b₁ ≠ b₂ → (W b₁)ᴴ * R b₂ = 0 := by
    intro b₁ b₂ hb
    ext r₁ j
    obtain ⟨u₁, hu₁⟩ : ∃ u₁ : EuclideanSpace ℂ (Fin d),
        (R b₁).toEuclideanLin u₁ = (e b₁ r₁ : EuclideanSpace ℂ (Fin d)) := (e b₁ r₁).2
    have hW1 : ∀ i : Fin d, (W b₁)ᴴ r₁ i = ∑ k : Fin d, star (u₁.ofLp k) * R b₁ k i := by
      intro i
      have hi := congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v i) hu₁.symm
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hi
      simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, hi, star_sum, star_mul']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hh : star (R b₁ i k) = R b₁ k i := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hHerm b₁).eq k) i
      rw [hh, mul_comm]
    simp only [Matrix.mul_apply, hW1, Finset.sum_mul, Matrix.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hmul0 : (∑ i : Fin d, R b₁ k i * R b₂ i j) = 0 := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun (hOrth b₁ b₂ hb) k) j
    rw [hmul0, mul_zero]
  have hP_R_zero : ∀ {b₁ b₂ : β}, b₁ ≠ b₂ → P b₁ * R b₂ = 0 := fun {b₁ b₂} hb ↦ by
    rw [show P b₁ * R b₂ = W b₁ * ((W b₁)ᴴ * R b₂) from Matrix.mul_assoc _ _ _,
      hW_R_zero hb, Matrix.mul_zero]
  have hW_W_zero : ∀ {b₁ b₂ : β}, b₁ ≠ b₂ → (W b₁)ᴴ * W b₂ = 0 := by
    intro b₁ b₂ hb
    ext r₁ r₂
    obtain ⟨u₂, hu₂⟩ : ∃ u₂ : EuclideanSpace ℂ (Fin d),
        (R b₂).toEuclideanLin u₂ = (e b₂ r₂ : EuclideanSpace ℂ (Fin d)) := (e b₂ r₂).2
    have hW2 : ∀ i : Fin d, W b₂ i r₂ = ∑ j : Fin d, R b₂ i j * u₂.ofLp j := fun i ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v i) hu₂.symm
      simpa [W, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hi
    simp only [Matrix.mul_apply, hW2, Finset.mul_sum, Matrix.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    have hmul0 : (∑ i : Fin d, (W b₁)ᴴ r₁ i * R b₂ i j) = 0 := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun (hW_R_zero hb) r₁) j
    rw [hmul0, zero_mul]
  have hP_mul : ∀ {b₁ b₂ : β}, b₁ ≠ b₂ → P b₁ * P b₂ = 0 := fun {b₁ b₂} hb ↦ by
    rw [show P b₁ * P b₂ = W b₁ * ((W b₁)ᴴ * W b₂) * (W b₂)ᴴ by simp only [P, Matrix.mul_assoc],
      hW_W_zero hb, Matrix.mul_zero, Matrix.zero_mul]
  have hP_R_self : ∀ b : β, P b * R b = R b := fun b ↦ by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    have hproj := block_isometric_proj_eq (e b) (W b) (fun _ _ ↦ rfl)
      (LinearMap.mem_range_self (R b).toEuclideanLin v)
    simpa [P, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hproj
  have hPsum_mul : Psum * Psum = Psum := by
    simp only [Psum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single b₁ (fun b₂ _ h21 ↦ hP_mul h21.symm)
      (fun h1 ↦ (h1 (Finset.mem_univ b₁)).elim)]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W b₁)ᴴ, hWW b₁, Matrix.one_mul]
  have hPrem_herm : Premᴴ = Prem := by
    simp only [Prem, Psum, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ (hP_herm b).eq
  have hPrem_psd : Prem.PosSemidef := by
    have hsq : Premᴴ * Prem = Prem := by
      rw [hPrem_herm]
      simp only [Prem]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPsum_mul]
      abel
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self Prem
  have hPrem_R : ∀ b : β, Prem * R b = 0 := fun b ↦ by
    simp only [Prem, Psum, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul]
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ hP_R_zero hb')
      (fun hb ↦ (hb (Finset.mem_univ b)).elim), hP_R_self b, sub_self]
  refine ⟨⟨fun b ↦ ?_, ?_⟩, fun b b' hb ↦ ?_⟩
  · change (if b = b₀ then P b₀ + Prem else P b).PosSemidef
    split_ifs
    · exact (hP_psd b₀).add hPrem_psd
    · exact hP_psd b
  · change ∑ b : β, (if b = b₀ then P b₀ + Prem else P b) = 1
    have hite : ∀ b : β, (if b = b₀ then P b₀ + Prem else P b) =
        P b + (if b = b₀ then Prem else 0) := fun b ↦ by
      by_cases h : b = b₀ <;> simp [h]
    simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp [Psum, Prem]
  · change (if b' = b₀ then P b₀ + Prem else P b') * R b = 0
    split_ifs with h'
    · subst h'
      rw [Matrix.add_mul, hP_R_zero hb.symm, hPrem_R b, add_zero]
    · exact hP_R_zero hb.symm

/-- Convert any strong-power zero-error protocol for `G.strongPow m` into an operational
`m`-tuple-of-pairs protocol `BlockSourceProtocol G m k` (`cor:source-block-coding`). -/
noncomputable def EntAssistedSourceProtocol.toBlockSourceProtocol {V : Type*} {G : SimpleGraph V}
    {m k : ℕ} (P : EntAssistedSourceProtocol (G.strongPow m) k) :
    BlockSourceProtocol G m k where
  dA := P.dA
  dB := P.dB
  σ := P.σ
  isDensity_σ := P.isDensity_σ
  alicePOVM := P.alicePOVM
  alicePOVM_isPOVM := P.alicePOVM_isPOVM
  bobPOVM L a :=
    let R : (Fin m → Fin 2) → Matrix (Fin P.dB) (Fin P.dB) ℂ :=
      fun b ↦ P.assemblage (pairWord L b) a
    let K : (Fin m → Fin 2) → Submodule ℂ (EuclideanSpace ℂ (Fin P.dB)) :=
      fun b ↦ LinearMap.range (Matrix.toEuclideanLin (R b))
    let e : ∀ b, OrthonormalBasis (Fin (Module.finrank ℂ (K b))) ℂ (K b) :=
      fun b ↦ stdOrthonormalBasis ℂ (K b)
    let W : ∀ b, Matrix (Fin P.dB) (Fin (Module.finrank ℂ (K b))) ℂ :=
      fun b ↦ Matrix.of fun i r ↦ (e b r : EuclideanSpace ℂ (Fin P.dB)) i
    let Pmat : (Fin m → Fin 2) → Matrix (Fin P.dB) (Fin P.dB) ℂ :=
      fun b ↦ W b * (W b)ᴴ
    let Psum : Matrix (Fin P.dB) (Fin P.dB) ℂ := ∑ b, Pmat b
    let b₀ : Fin m → Fin 2 := fun _ ↦ 0
    fun b ↦ if b = b₀ then Pmat b₀ + (1 - Psum) else Pmat b
  bobPOVM_isPOVM L hL a := by
    exact (orthSupportPOVM_spec (fun _ ↦ 0)
      (fun b ↦ (P.assemblage_posSemidef (pairWord L b) a).isHermitian)
      (fun _ _ hb ↦ P.assemblage_mul_eq_zero (pairWord_strongPow_adj hL hb) a)).1
  zero_error L hL a b b' hb := by
    rw [trace_kronecker_mul_eq_trace_mul_condState]
    have horth := (orthSupportPOVM_spec (fun _ ↦ 0)
      (fun c ↦ (P.assemblage_posSemidef (pairWord L c) a).isHermitian)
      (fun _ _ hc ↦ P.assemblage_mul_eq_zero (pairWord_strongPow_adj hL hc) a)).2 b b' hb
    change (orthSupportPOVM (fun _ ↦ 0) (fun c ↦ P.assemblage (pairWord L c) a) b' *
      P.assemblage (pairWord L b) a).trace = 0
    rw [horth, Matrix.trace_zero]

private lemma posSemidef_sum_finset {ι d : Type*} {s : Finset ι} {f : ι → Matrix d d ℂ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def strongPowEdgeTuple {V : Type*} {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) {m : ℕ}
    (E : Sym2 (Fin m → V)) : Fin m → Sym2 V :=
  let _ := Classical.decPred (fun i : Fin m ↦ G.Adj (E.out.1 i) (E.out.2 i))
  fun i ↦
    if G.Adj (E.out.1 i) (E.out.2 i) then s(E.out.1 i, E.out.2 i)
    else s(E.out.1 i, (hnoiso (E.out.1 i)).choose)

private lemma strongPowEdgeTuple_adj {V : Type*} {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) {m : ℕ}
    (E : Sym2 (Fin m → V)) (i : Fin m) :
    G.Adj ((strongPowEdgeTuple hnoiso E i).out.1) ((strongPowEdgeTuple hnoiso E i).out.2) := by
  classical
  dsimp only [strongPowEdgeTuple]
  split_ifs with h
  · rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(E.out.1 i, E.out.2 i)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2]
    · rw [h1, h2]; exact h.symm
  · have hw := (hnoiso (E.out.1 i)).choose_spec
    rcases Sym2.eq_iff.mp
        (Sym2.mk_fst_out_snd_out s(E.out.1 i, (hnoiso (E.out.1 i)).choose)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2]
    · rw [h1, h2]; exact hw.symm

private noncomputable def strongPowEdgeBit {V : Type*} {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) {m : ℕ}
    (E : Sym2 (Fin m → V)) (useSecond : Bool) : Fin m → Fin 2 :=
  let _ := Classical.decEq V
  fun i ↦
    let x := if useSecond then E.out.2 i else E.out.1 i
    if (strongPowEdgeTuple hnoiso E i).out.1 = x then 0 else 1

private lemma pairWord_strongPowEdgeBit {V : Type*} {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) {m : ℕ}
    {E : Sym2 (Fin m → V)} (hE : (G.strongPow m).Adj E.out.1 E.out.2) (useSecond : Bool) :
    pairWord (strongPowEdgeTuple hnoiso E) (strongPowEdgeBit hnoiso E useSecond) =
      if useSecond then E.out.2 else E.out.1 := by
  classical
  ext i
  dsimp only [pairWord, strongPowEdgeBit]
  by_cases hadj : G.Adj (E.out.1 i) (E.out.2 i)
  · have hL : strongPowEdgeTuple hnoiso E i = s(E.out.1 i, E.out.2 i) := by
      simp [strongPowEdgeTuple, hadj]
    simp only [hL]
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(E.out.1 i, E.out.2 i)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases useSecond
      · simp [h1]
      · simp [h1, h2]
    · cases useSecond
      · simp [h1, h2]
      · simp [h1]
  · have heq : E.out.1 i = E.out.2 i := (SimpleGraph.strongPow_adj.mp hE).2 i |>.resolve_right hadj
    let w := (hnoiso (E.out.1 i)).choose
    have hw : E.out.1 i ≠ w := G.ne_of_adj (hnoiso (E.out.1 i)).choose_spec
    have hL : strongPowEdgeTuple hnoiso E i = s(E.out.1 i, w) := by
      simp [strongPowEdgeTuple, hadj, w]
    simp only [hL]
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(E.out.1 i, w)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      cases useSecond <;> simp [heq]
    · rw [h1, h2]
      cases useSecond
      · simp [hw.symm]
      · simp [heq]

/-- Convert any operational `m`-tuple-of-pairs protocol `BlockSourceProtocol G m k` into a
strong-power protocol for `G.strongPow m` whenever `G` has no isolated vertices
(`cor:source-block-coding`). -/
noncomputable def BlockSourceProtocol.toStrongPowProtocol {V : Type*} {G : SimpleGraph V}
    {m k : ℕ} (B : BlockSourceProtocol G m k) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    EntAssistedSourceProtocol (G.strongPow m) k := by
  classical
  exact
    { dA := B.dA
      dB := B.dB
      σ := B.σ
      isDensity_σ := B.isDensity_σ
      alicePOVM := B.alicePOVM
      alicePOVM_isPOVM := B.alicePOVM_isPOVM
      bobEffect := fun E a x ↦
        let _ := Classical.decEq V
        let _ := Classical.decPred (fun i : Fin m ↦ G.Adj (E.out.1 i) (E.out.2 i))
        let L : Fin m → Sym2 V := fun i ↦
          if G.Adj (E.out.1 i) (E.out.2 i) then s(E.out.1 i, E.out.2 i)
          else s(E.out.1 i, (hnoiso (E.out.1 i)).choose)
        let b₁ : Fin m → Fin 2 := fun i ↦ if (L i).out.1 = E.out.1 i then 0 else 1
        if x = E.out.1 then B.bobPOVM L a b₁
        else ∑ b ∈ Finset.univ.erase b₁, B.bobPOVM L a b
      bobEffect_posSemidef := fun u v huv a ↦ by
        have hE : (G.strongPow m).Adj s(u, v).out.1 s(u, v).out.2 := by
          rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [h1, h2]
          · rw [h1, h2]; exact huv.symm
        have hL := strongPowEdgeTuple_adj hnoiso s(u, v)
        change (if u = s(u, v).out.1 then
            B.bobPOVM (strongPowEdgeTuple hnoiso s(u, v)) a (strongPowEdgeBit hnoiso s(u, v) false)
          else ∑ b ∈ Finset.univ.erase (strongPowEdgeBit hnoiso s(u, v) false),
            B.bobPOVM (strongPowEdgeTuple hnoiso s(u, v)) a b).PosSemidef
        split_ifs
        · exact (B.bobPOVM_isPOVM _ hL a).1 _
        · exact posSemidef_sum_finset fun b _ ↦ (B.bobPOVM_isPOVM _ hL a).1 b
      bobEffect_add := fun u v huv a ↦ by
        have hne : u ≠ v := (G.strongPow m).ne_of_adj huv
        have hL := strongPowEdgeTuple_adj hnoiso s(u, v)
        change (if u = s(u, v).out.1 then
            B.bobPOVM (strongPowEdgeTuple hnoiso s(u, v)) a (strongPowEdgeBit hnoiso s(u, v) false)
          else ∑ b ∈ Finset.univ.erase (strongPowEdgeBit hnoiso s(u, v) false),
            B.bobPOVM (strongPowEdgeTuple hnoiso s(u, v)) a b) +
          (if v = s(u, v).out.1 then
            B.bobPOVM (strongPowEdgeTuple hnoiso s(u, v)) a (strongPowEdgeBit hnoiso s(u, v) false)
          else ∑ b ∈ Finset.univ.erase (strongPowEdgeBit hnoiso s(u, v) false),
            B.bobPOVM (strongPowEdgeTuple hnoiso s(u, v)) a b) = 1
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp only [h1, ↓reduceIte, hne.symm]
          rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)]
          exact (B.bobPOVM_isPOVM _ hL a).2
        · simp only [h1, hne, ↓reduceIte]
          rw [add_comm, Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)]
          exact (B.bobPOVM_isPOVM _ hL a).2
      zero_error := fun u v huv a ↦ by
        have hne : u ≠ v := (G.strongPow m).ne_of_adj huv
        have hE : (G.strongPow m).Adj s(u, v).out.1 s(u, v).out.2 := by
          rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [h1, h2]
          · rw [h1, h2]; exact huv.symm
        have hL := strongPowEdgeTuple_adj hnoiso s(u, v)
        let L := strongPowEdgeTuple hnoiso s(u, v)
        let b₁ := strongPowEdgeBit hnoiso s(u, v) false
        let b₂ := strongPowEdgeBit hnoiso s(u, v) true
        have hp1 : pairWord L b₁ = s(u, v).out.1 := by
          simpa [L, b₁] using pairWord_strongPowEdgeBit hnoiso hE false
        have hp2 : pairWord L b₂ = s(u, v).out.2 := by
          simpa [L, b₂] using pairWord_strongPowEdgeBit hnoiso hE true
        change ((B.alicePOVM u a ⊗ₖ
          (if v = s(u, v).out.1 then B.bobPOVM L a b₁
           else ∑ b ∈ Finset.univ.erase b₁, B.bobPOVM L a b)) * B.σ).trace = 0
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, hne.symm, ↓reduceIte]
          have hsum :
              (B.alicePOVM u a ⊗ₖ ∑ b ∈ Finset.univ.erase b₁, B.bobPOVM L a b) =
                ∑ b ∈ Finset.univ.erase b₁, B.alicePOVM u a ⊗ₖ B.bobPOVM L a b := by
            ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
          rw [hsum, Finset.sum_mul, Matrix.trace_sum]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hu_eq : pairWord L b₁ = u := hp1.trans h1
          rw [← hu_eq]
          exact B.zero_error L hL a b₁ b (Finset.ne_of_mem_erase hb).symm
        · simp only [h1, ↓reduceIte]
          have hv_eq : pairWord L b₂ = u := hp2.trans h2
          have hb21 : b₂ ≠ b₁ := fun hEq ↦ hne (hv_eq.symm.trans (by rw [hEq, hp1, h1]))
          rw [← hv_eq]
          exact B.zero_error L hL a b₂ b₁ hb21 }

/-- Existence of an operational `m`-tuple-of-pairs source protocol for any finite graph `G`. -/
theorem exists_blockSourceProtocol {V : Type*} [Finite V] (G : SimpleGraph V) (m : ℕ) :
    ∃ k : ℕ, Nonempty (BlockSourceProtocol G m k) :=
  let ⟨k, ⟨P⟩⟩ := exists_entAssistedSourceProtocol (G.strongPow m)
  ⟨k, ⟨P.toBlockSourceProtocol⟩⟩

/-- Operational block entanglement-assisted chromatic number for `m` simultaneous source
instances (`cor:source-block-coding`): minimum message count `k` over `BlockSourceProtocol G m k`.
-/
noncomputable def blockEntAssistedChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) (m : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_blockSourceProtocol G m)

/-- Definitional expansion of `blockEntAssistedChromaticNumber`. -/
theorem blockEntAssistedChromaticNumber_def {V : Type*} [Finite V]
    (G : SimpleGraph V) (m : ℕ) :
    blockEntAssistedChromaticNumber G m =
      @Nat.find _ (Classical.decPred _) (exists_blockSourceProtocol G m) :=
  rfl

/-- Equivalence between operational `m`-tuple-of-pairs block protocols and strong-power
protocols (`cor:source-block-coding`): when `G` has no isolated vertices,
`blockEntAssistedChromaticNumber G m = entAssistedChromaticNumber (G.strongPow m)`. -/
theorem blockEntAssistedChromaticNumber_eq_strongPow {V : Type*} [Finite V]
    (G : SimpleGraph V) (m : ℕ) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    blockEntAssistedChromaticNumber G m = entAssistedChromaticNumber (G.strongPow m) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber (G.strongPow m)
    exact @Nat.find_min' _ (Classical.decPred _) (exists_blockSourceProtocol G m) _
      ⟨P.toBlockSourceProtocol⟩
  · obtain ⟨B⟩ := @Nat.find_spec _ (Classical.decPred _) (exists_blockSourceProtocol G m)
    exact entAssistedChromaticNumber_le_of_protocol (B.toStrongPowProtocol hnoiso)

/-- Operational `m`-tuple-of-pairs block coding optimality (`\label{cor:source-block-coding}`):
for `2 ≤ q`, `1 ≤ ℓ`, `n = q * ℓ`, and `1 ≤ m`,
`blockEntAssistedChromaticNumber (balancedHadamardGraph q ℓ n) m` equals `n ^ m` in even parity
and `2 ^ m` in odd parity. -/
theorem blockSourceProtocol_optimality_both_parities {q ℓ n m : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hm : 1 ≤ m) [NeZero q] :
    (Even ((q - 1) * ℓ) →
      blockEntAssistedChromaticNumber (balancedHadamardGraph q ℓ n) m = n ^ m) ∧
    (Odd ((q - 1) * ℓ) →
      blockEntAssistedChromaticNumber (balancedHadamardGraph q ℓ n) m = 2 ^ m) := by
  have hnoiso : ∀ v : Fin n → ZMod q, ∃ w : Fin n → ZMod q,
      (balancedHadamardGraph q ℓ n).Adj v w := fun v ↦ by
    have hdeg : ((balancedHadamardGraph q ℓ n).neighborFinset v).card = balancedDegree q ℓ n :=
      isRegularOfDegree_balancedHadamardGraph hq hℓ hn v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg ▸ balancedDegree_pos hn)
    exact ⟨w, ((balancedHadamardGraph q ℓ n).mem_neighborFinset v w).mp hw⟩
  rw [blockEntAssistedChromaticNumber_eq_strongPow _ m hnoiso]
  exact entAssistedChromaticNumber_strongPow_balancedHadamardGraph hq hℓ hn hm

end Papers.arxiv_2609_15757
