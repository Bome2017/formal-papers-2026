module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19248.QuantumProtocol
public import Papers.arxiv_2605_19248.SuperdenseConverse

import all Papers.arxiv_2605_19248.QuantumProtocol
import all Papers.arxiv_2605_19248.StorageCode
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder


/-!
# Entanglement-Assisted Oblivious Update Converse Bounds and Boundary Counterexamples

Formalization of Section 6 (Theorem 4 and Remark 2) and Section 7 (Theorem 5) of Dubey
(`arXiv:2605.19248v2`), together with explicit boundary counterexamples establishing the necessity
of `k ≥ 2` for one-qudit achievability and `α ≤ 2 * t` (or arbitrary updates) for the general
`α ≥ 3` classical and quantum converses (see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2605_19248.helper_card_sq_ge_of_correctBounded`,
  `Papers.arxiv_2605_19248.helper_card_sq_ge_of_correctSingleSymbol`: per-helper bipartite
  reduction to zero-error superdense coding and Holevo-rank bounds when `α ≤ 2 * t`.
- `Papers.arxiv_2605_19248.thm_converse`,
  `Papers.arxiv_2605_19248.rem_distribution_free_converse`: Section 6 converse (Theorem 4) and
  distribution-free refinement (Remark 2).
- `Papers.arxiv_2605_19248.thm_general_converse`,
  `Papers.arxiv_2605_19248.thm_general_converse_correctAll`: Section 7 general converse (Theorem 5)
  under `CorrectBounded t` (`α ≤ 2 * t`) and `CorrectAll`.
- `Papers.arxiv_2605_19248.erratumKOneGenerators`,
  `Papers.arxiv_2605_19248.isMDSGeneratorFamily_erratumKOne`,
  `Papers.arxiv_2605_19248.erratum_k_eq_one_impossibility`: impossibility of `β_q = 1`
  single-symbol quantum updates at `k = 1` (`(n, k) = (2, 1)`, `q = 3`).
- `Papers.arxiv_2605_19248.erratumAlphaThreeGenerators`,
  `Papers.arxiv_2605_19248.isMDSGeneratorFamily_erratumAlphaThree`,
  `Papers.arxiv_2605_19248.erratumCompressionMatrix`,
  `Papers.arxiv_2605_19248.erratumCompressionMatrix_inj_on_weight_le_one`,
  `Papers.arxiv_2605_19248.erratumAlphaThreeProtocol`,
  `Papers.arxiv_2605_19248.erratum_alpha_three_single_symbol_counterexample`,
  `Papers.arxiv_2605_19248.not_correctBounded_two_erratumAlphaThreeProtocol`: explicit
  `α = 3, (n, k) = (3, 2), q = 7` Bell protocol with `β_q = 1` (`2 * log₂ 7 < 3 * log₂ 7`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19248v2`), Section 6 (Theorem 4, Remark 2) and Section 7
(Theorem 5). For discussion of the `k ≥ 2` and `α ≤ 2 * t` regime hypotheses, see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_19248

noncomputable section

open Matrix QuantumInformation

private lemma isBoundedUpdate_iff {B : ℕ} {F : Type*} (t : ℕ) (m m' : Fin B → F) :
    IsBoundedUpdate t m m' ↔ {j : Fin B | m' j ≠ m j}.ncard ≤ t :=
  Iff.rfl

private lemma isSingleSymbolUpdate_iff {B : ℕ} {F : Type*} [AddCommGroup F] (m m' : Fin B → F) :
    IsSingleSymbolUpdate m m' ↔ m' = m ∨ ∃ (j : Fin B) (δ : F), m' = m + Pi.single j δ :=
  Iff.rfl

private lemma receivedState_eq.{u, v} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (m' : Fin (α * k) → F) :
    P.receivedState m' = piChannel (fun i ↦ P.enc i (Γ (h i) *ᵥ m')) P.sharedState :=
  rfl

private lemma correctBounded_iff.{u, v} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (t : ℕ) :
    P.CorrectBounded t ↔ ∀ m m' : Fin (α * k) → F, IsBoundedUpdate t m m' →
      (P.meas (Γ s *ᵥ m)).prob (P.receivedState m') (Γ s *ᵥ m') = 1 :=
  Iff.rfl

private lemma correctSingleSymbol_iff.{u, v} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) :
    P.CorrectSingleSymbol ↔ ∀ m m' : Fin (α * k) → F, IsSingleSymbolUpdate m m' →
      (P.meas (Γ s *ᵥ m)).prob (P.receivedState m') (Γ s *ᵥ m') = 1 :=
  Iff.rfl

private lemma dimensionBandwidth_eq.{u, v} {F : Type*} [Fintype F] [DecidableEq F]
    {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) :
    P.dimensionBandwidth = ∑ i : Fin k, Real.logb 2 (Fintype.card (P.H_out i)) :=
  rfl

/-! ### 1. Per-helper bipartite superdense-coding reduction -/

section BipartiteReduction

/-- **Core bipartite converse reduction** (Steps 1–2 of `\label{thm:converse}` and
`\label{thm:general_converse}`): for any `(n, k)` MDS generator family `Γ` with `1 ≤ k`,
`α ≤ 2 * t`, and stale node `s ∉ Set.range h`, any `t`-bounded zero-error entanglement-assisted
oblivious update protocol `P` satisfies both `|F| ^ α ≤ |P.H_out i| ^ 2` (superdense coding bound)
and `|F| ^ α ≤ |P.H_out i| * ∏_{j ≠ i} |P.H_out j|` (Holevo-rank bound) at every helper `i`. -/
theorem helper_card_sq_ge_of_correctBounded.{u, v}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n α k t : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k) (ht : α ≤ 2 * t)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (hcorr : P.CorrectBounded t)
    (i : Fin k) :
    (Fintype.card F) ^ α ≤ (Fintype.card (P.H_out i)) ^ 2 ∧
      (Fintype.card F) ^ α ≤
        Fintype.card (P.H_out i) * ∏ j : {j : Fin k // j ≠ i}, Fintype.card (P.H_out j.1) := by
  rw [correctBounded_iff] at hcorr
  let d_star : {j : Fin k // j ≠ i} → Fin α → F := fun _ ↦ 0
  let R_in := ∀ j : {j : Fin k // j ≠ i}, P.H_in j.1
  let R_out := ∀ j : {j : Fin k // j ≠ i}, P.H_out j.1
  let Φ_rest : QuantumChannel R_in R_out :=
    piChannel fun j : {j : Fin k // j ≠ i} ↦ P.enc j.1 (d_star j)
  let ρ_AR : CStarMatrix (P.H_in i × R_out) (P.H_in i × R_out) ℂ :=
    ((QuantumChannel.id (P.H_in i)).kronecker Φ_rest)
      (reindexChannel (Equiv.piSplitAt i P.H_in) P.sharedState)
  have hρ_AR : CStarMatrix.IsDensityMatrix ρ_AR :=
    ((QuantumChannel.id (P.H_in i)).kronecker Φ_rest).map_isDensityMatrix
      ((reindexChannel (Equiv.piSplitAt i P.H_in)).map_isDensityMatrix P.isDensity_sharedState)
  let enc_i : (Fin α → F) → QuantumChannel (P.H_in i) (P.H_out i) := P.enc i
  have hstate (x : Fin α → F) :
      reindexChannel (Equiv.piSplitAt i P.H_out)
          (P.receivedState (msgOfHelperShare hMDS h i d_star x)) =
        ((enc_i x).kronecker (QuantumChannel.id R_out)) ρ_AR := by
    rw [receivedState_eq, reindexChannel_piSplitAt_piChannel i]
    have hi : P.enc i (Γ (h i) *ᵥ msgOfHelperShare hMDS h i d_star x) = enc_i x := by
      rw [mulVec_msgOfHelperShare_self]
    have hrest :
        (fun j : {j : Fin k // j ≠ i} ↦
            P.enc j.1 (Γ (h j.1) *ᵥ msgOfHelperShare hMDS h i d_star x)) =
          fun j : {j : Fin k // j ≠ i} ↦ P.enc j.1 (d_star j) := by
      funext ⟨j, hj⟩
      rw [mulVec_msgOfHelperShare_ne hMDS h hj]
    rw [hi, hrest]
  have hbij := bijective_stale_on_affine_slice hMDS hs i d_star
  have hbounds := superdense_coding_card_le_of_pairwise ρ_AR hρ_AR enc_i fun x y hxy ↦ by
    let m_x := msgOfHelperShare hMDS h i d_star x
    let m_y := msgOfHelperShare hMDS h i d_star y
    have hne_out : Γ s *ᵥ m_x ≠ Γ s *ᵥ m_y := hbij.injective.ne hxy
    obtain ⟨m₁, m₂, hb₁, hb₂, hstale⟩ :=
      exists_common_stale_share_of_le_two_mul hMDS hk ht s m_x m_y
    let E : QuantumObservable (P.H_out i × R_out) (Fin α → F) :=
      reindexObservable (Equiv.piSplitAt i P.H_out) (P.meas (Γ s *ᵥ m₁))
    refine ⟨Fin α → F, inferInstance, E, Γ s *ᵥ m_x, Γ s *ᵥ m_y, hne_out, ?_, ?_⟩
    · rw [← hstate x, prob_reindexObservable_reindexChannel]
      exact hcorr m₁ m_x hb₁
    · rw [← hstate y, prob_reindexObservable_reindexChannel, hstale]
      exact hcorr m₂ m_y hb₂
  simpa only [Fintype.card_fun, Fintype.card_fin, R_out, Fintype.card_pi] using hbounds

/-- Single-symbol specialization (`t = 1`, `α ≤ 2`) of `helper_card_sq_ge_of_correctBounded`. -/
theorem helper_card_sq_ge_of_correctSingleSymbol.{u, v}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k) (hα : α ≤ 2)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (hcorr : P.CorrectSingleSymbol)
    (i : Fin k) :
    (Fintype.card F) ^ α ≤ (Fintype.card (P.H_out i)) ^ 2 ∧
      (Fintype.card F) ^ α ≤
        Fintype.card (P.H_out i) * ∏ j : {j : Fin k // j ≠ i}, Fintype.card (P.H_out j.1) := by
  rw [correctSingleSymbol_iff] at hcorr
  have hcorr1 : P.CorrectBounded 1 := (correctBounded_iff P 1).mpr fun m m' hm ↦
    hcorr m m' ((isBoundedUpdate_one_iff_isSingleSymbolUpdate m m').mp hm)
  exact helper_card_sq_ge_of_correctBounded hMDS hk (by omega : α ≤ 2 * 1) hs P hcorr1 i

end BipartiteReduction

/-! ### 2. Section 6 converse (`\label{thm:converse}`) and distribution-free converse -/

section Section6Converse

/-- **Theorem `\label{thm:converse}` (Section 6 Converse)**: for any `(n, k)` MDS storage code over
`ZMod q` (`q` prime) with `α = 2`, `1 ≤ k`, and stale node `s ∉ Set.range h`, any single-symbol
entanglement-assisted oblivious update protocol `P` satisfies `q ≤ |P.H_out i|` per helper,
`1 ≤ β_i i` (and `1 ≤ β_q` for uniform qudit counts) whenever `|P.H_out i| = q ^ β_i i`, and
`quantumUpdateBandwidth k 1 q ≤ P.dimensionBandwidth` (`k * log₂ q ≤ P.dimensionBandwidth`). -/
theorem thm_converse.{u, v} {q n k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin 2) (Fin (2 * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (hcorr : P.CorrectSingleSymbol) :
    (∀ i : Fin k, q ≤ Fintype.card (P.H_out i)) ∧
      (∀ β_i : Fin k → ℕ, (∀ i : Fin k, Fintype.card (P.H_out i) = q ^ β_i i) →
        ∀ i : Fin k, 1 ≤ β_i i) ∧
      (∀ β_q : ℕ, (∀ i : Fin k, Fintype.card (P.H_out i) = q ^ β_q) → 1 ≤ β_q) ∧
      quantumUpdateBandwidth k 1 q ≤ P.dimensionBandwidth := by
  have hq : Nat.Prime q := Fact.out
  have hcard (i : Fin k) : q ≤ Fintype.card (P.H_out i) := by
    have hsq := (helper_card_sq_ge_of_correctSingleSymbol hMDS hk (Nat.le_refl 2) hs P hcorr i).1
    rw [ZMod.card q] at hsq
    by_contra hlt
    push Not at hlt
    have hsq_lt : (Fintype.card (P.H_out i)) ^ 2 < q ^ 2 := by nlinarith
    omega
  have hβ_i (β_i : Fin k → ℕ) (hdim : ∀ i : Fin k, Fintype.card (P.H_out i) = q ^ β_i i)
      (i : Fin k) : 1 ≤ β_i i := by
    have hle : q ^ 1 ≤ q ^ β_i i := by simpa [pow_one, hdim i] using hcard i
    exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
  have hβ_q (β_q : ℕ) (hdim : ∀ i : Fin k, Fintype.card (P.H_out i) = q ^ β_q) : 1 ≤ β_q :=
    hβ_i (fun _ ↦ β_q) hdim ⟨0, hk⟩
  refine ⟨hcard, hβ_i, hβ_q, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  rw [dimensionBandwidth_eq, quantumUpdateBandwidth_def]
  calc (k : ℝ) * ((1 : ℕ) : ℝ) * Real.logb 2 q
      = ∑ _ : Fin k, Real.logb 2 q := by simp
    _ ≤ ∑ i : Fin k, Real.logb 2 (Fintype.card (P.H_out i)) :=
        Finset.sum_le_sum fun i _ ↦
          Real.logb_le_logb_of_le (by norm_num) hq_pos (Nat.cast_le.mpr (hcard i))

/-- **Remark 2 (Distribution-free converse, `main.tex` lines 314–316)**: if `prior` is any strictly
positive probability prior on updated files `m'` (`∀ m', 0 < prior m'`) and `P` recovers `Γ s *ᵥ m'`
with zero error on every single-symbol update supported by `prior`, then the full worst-case lower
bound `quantumUpdateBandwidth k 1 q ≤ P.dimensionBandwidth` still holds. -/
theorem rem_distribution_free_converse.{u, v} {q n k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin 2) (Fin (2 * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hk : 1 ≤ k)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (prior : (Fin (2 * k) → ZMod q) → ℝ) (hprior : ∀ m', 0 < prior m')
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h)
    (hcorr : ∀ m m' : Fin (2 * k) → ZMod q,
      0 < prior m' → IsSingleSymbolUpdate m m' →
        (P.meas (Γ s *ᵥ m)).prob (P.receivedState m') (Γ s *ᵥ m') = 1) :
    (∀ i : Fin k, q ≤ Fintype.card (P.H_out i)) ∧
      quantumUpdateBandwidth k 1 q ≤ P.dimensionBandwidth := by
  have hsingle : P.CorrectSingleSymbol :=
    (correctSingleSymbol_iff P).mpr fun m m' hm ↦ hcorr m m' (hprior m') hm
  obtain ⟨hcard, -, -, hbw⟩ := thm_converse hMDS hk hs P hsingle
  exact ⟨hcard, hbw⟩

end Section6Converse

/-! ### 3. Section 7 general converse (`\label{thm:general_converse}`) -/

section GeneralConverse

/-- **Theorem `\label{thm:general_converse}` (General converse, Section 7)**: for any `(n, k)` MDS
storage code over `ZMod q` (`q` prime) with per-node storage `1 ≤ α`, `1 ≤ k`, update budget
`α ≤ 2 * t`, and stale node `s ∉ Set.range h`, any `t`-bounded entanglement-assisted oblivious
update protocol `P` satisfies:
1. `q ^ α ≤ |P.H_out i| ^ 2` for every helper `i`,
2. `(α / 2) * log₂ q ≤ log₂ |P.H_out i|` for every helper `i`,
3. `(α * k / 2) * log₂ q ≤ P.dimensionBandwidth` (`= (1 / 2) * γ_u^cl`), and
4. for integer-qudit dimensions `|P.H_out i| = q ^ β_i i`, `(α + 1) / 2 ≤ β_i i` (`= ⌈α / 2⌉`) and
   `quantumUpdateBandwidth k ((α + 1) / 2) q ≤ P.dimensionBandwidth`. -/
theorem thm_general_converse.{u, v} {q n α k t : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hα : 1 ≤ α) (hk : 1 ≤ k) (ht : α ≤ 2 * t)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (hcorr : P.CorrectBounded t) :
    (∀ i : Fin k, q ^ α ≤ (Fintype.card (P.H_out i)) ^ 2) ∧
      (∀ i : Fin k, ((α : ℝ) / 2) * Real.logb 2 q ≤ Real.logb 2 (Fintype.card (P.H_out i))) ∧
      ((α : ℝ) * (k : ℝ) / 2) * Real.logb 2 q ≤ P.dimensionBandwidth ∧
      (∀ β_i : Fin k → ℕ, (∀ i : Fin k, Fintype.card (P.H_out i) = q ^ β_i i) →
        (∀ i : Fin k, (α + 1) / 2 ≤ β_i i) ∧
          quantumUpdateBandwidth k ((α + 1) / 2) q ≤ P.dimensionBandwidth) := by
  have hq : Nat.Prime q := Fact.out
  have hsq (i : Fin k) : q ^ α ≤ (Fintype.card (P.H_out i)) ^ 2 := by
    simpa only [ZMod.card q] using
      (helper_card_sq_ge_of_correctBounded hMDS hk ht hs P hcorr i).1
  have hqα_ge_two : 2 ≤ q ^ α :=
    hq.two_le.trans ((pow_one q).symm.le.trans (Nat.pow_le_pow_right hq.pos hα))
  have hpow_pos : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog (i : Fin k) :
      ((α : ℝ) / 2) * Real.logb 2 q ≤ Real.logb 2 (Fintype.card (P.H_out i)) := by
    have hleR : ((q ^ α : ℕ) : ℝ) ≤ ((Fintype.card (P.H_out i) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hsq i)
    have hlog_sq := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos hleR
    rw [Nat.cast_pow, Real.logb_pow, Nat.cast_pow, Real.logb_pow] at hlog_sq
    have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [htwo] at hlog_sq
    linarith
  have hbw : ((α : ℝ) * (k : ℝ) / 2) * Real.logb 2 q ≤ P.dimensionBandwidth := by
    rw [dimensionBandwidth_eq]
    calc ((α : ℝ) * (k : ℝ) / 2) * Real.logb 2 q
        = ∑ _ : Fin k, ((α : ℝ) / 2) * Real.logb 2 q := by simp; ring
      _ ≤ ∑ i : Fin k, Real.logb 2 (Fintype.card (P.H_out i)) :=
            Finset.sum_le_sum fun i _ ↦ hlog i
  refine ⟨hsq, hlog, hbw, fun β_i hdim ↦ ?_⟩
  have hceil (i : Fin k) : (α + 1) / 2 ≤ β_i i := by
    have hpow_le : q ^ α ≤ q ^ (2 * β_i i) := by
      calc q ^ α ≤ (Fintype.card (P.H_out i)) ^ 2 := hsq i
        _ = (q ^ β_i i) ^ 2 := by rw [hdim i]
        _ = q ^ (2 * β_i i) := by rw [← pow_mul, mul_comm]
    have hmul_le : α ≤ 2 * β_i i := (Nat.pow_le_pow_iff_right hq.one_lt).mp hpow_le
    omega
  refine ⟨hceil, ?_⟩
  have hlogq_nonneg : 0 ≤ Real.logb 2 q :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hq.one_lt.le)
  rw [dimensionBandwidth_eq, quantumUpdateBandwidth_def]
  calc (k : ℝ) * (((α + 1) / 2 : ℕ) : ℝ) * Real.logb 2 q
      = ∑ _ : Fin k, (((α + 1) / 2 : ℕ) : ℝ) * Real.logb 2 q := by simp [mul_assoc]
    _ ≤ ∑ i : Fin k, Real.logb 2 (Fintype.card (P.H_out i)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hdim i, Nat.cast_pow, Real.logb_pow]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hceil i)) hlogq_nonneg

/-- Specialization of `thm_general_converse` to protocols satisfying `P.CorrectAll` (no update
weight parameter `t` required). -/
theorem thm_general_converse_correctAll.{u, v} {q n α k : ℕ} [Fact (Nat.Prime q)]
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) (ZMod q)}
    (hMDS : IsMDSGeneratorFamily Γ) (hα : 1 ≤ α) (hk : 1 ≤ k)
    {s : Fin n} {h : Fin k ↪ Fin n} (hs : s ∉ Set.range h)
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (hcorr : P.CorrectAll) :
    (∀ i : Fin k, q ^ α ≤ (Fintype.card (P.H_out i)) ^ 2) ∧
      (∀ i : Fin k, ((α : ℝ) / 2) * Real.logb 2 q ≤ Real.logb 2 (Fintype.card (P.H_out i))) ∧
      ((α : ℝ) * (k : ℝ) / 2) * Real.logb 2 q ≤ P.dimensionBandwidth ∧
      (∀ β_i : Fin k → ℕ, (∀ i : Fin k, Fintype.card (P.H_out i) = q ^ β_i i) →
        (∀ i : Fin k, (α + 1) / 2 ≤ β_i i) ∧
          quantumUpdateBandwidth k ((α + 1) / 2) q ≤ P.dimensionBandwidth) := by
  exact thm_general_converse hMDS hα hk (by omega : α ≤ 2 * α) hs P (hcorr.correctBounded α)

end GeneralConverse

/-! ### 4. Boundary counterexamples for `k = 1` and single-symbol updates at `α = 3` -/

section ErrataCounterexamples

local instance instFactPrimeThreeConverse : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeSevenConverse : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Replication `(n, k) = (2, 1)` MDS generator family over `ZMod 3` with `α = 2` (Erratum 1). -/
def erratumKOneGenerators : Fin 2 → Matrix (Fin 2) (Fin (2 * 1)) (ZMod 3) :=
  fun _ ↦ 1

/-- `erratumKOneGenerators` is a `(2, 1)` MDS generator family over `ZMod 3`. -/
theorem isMDSGeneratorFamily_erratumKOne :
    IsMDSGeneratorFamily erratumKOneGenerators := by
  rw [isMDSGeneratorFamily_iff]
  refine ⟨by decide, fun h ↦ ?_⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y r ↦ y (0, r), ?_, ?_⟩
  · intro m; ext r; simp [erratumKOneGenerators]
  · intro y; ext ⟨u, r⟩; fin_cases u; simp [erratumKOneGenerators]

private def erratumKOneFiveFiles : Fin 5 → (Fin (2 * 1) → ZMod 3)
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![2, 0]
  | 3 => ![0, 1]
  | 4 => ![0, 2]

private lemma injective_erratumKOneFiveFiles :
    Function.Injective erratumKOneFiveFiles := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

private lemma isSingleSymbolUpdate_erratumKOneFiveFiles (t : Fin 5) :
    IsSingleSymbolUpdate 0 (erratumKOneFiveFiles t) := by
  rw [isSingleSymbolUpdate_iff]
  fin_cases t
  · exact Or.inl (by ext j; fin_cases j <;> decide)
  · exact Or.inr ⟨0, 1, by ext j; fin_cases j <;> decide⟩
  · exact Or.inr ⟨0, 2, by ext j; fin_cases j <;> decide⟩
  · exact Or.inr ⟨1, 1, by ext j; fin_cases j <;> decide⟩
  · exact Or.inr ⟨1, 2, by ext j; fin_cases j <;> decide⟩

/-- **Erratum 1 (`k = 1` achievability impossibility)**: for `(n, k) = (2, 1)`, `α = 2`, `q = 3`
(where `q > ⌈α / 2⌉ * k = 1` and `n ≤ q`), no entanglement-assisted protocol with a 1-qutrit
message (`|P.H_out 0| = 3`, `β_q = 1`) achieves single-symbol zero-error updates (`5 ≤ |P.H_out 0|`
by the trivial-ancilla Holevo bound). -/
theorem erratum_k_eq_one_impossibility.{u, v} :
    ¬ ∃ P : QuantumObliviousUpdateProtocol.{u, v}
        erratumKOneGenerators 1 ⟨![0], by decide⟩,
      Fintype.card (P.H_out 0) = 3 ∧ P.CorrectSingleSymbol := by
  rintro ⟨P, hcard, hcorr⟩
  rw [correctSingleSymbol_iff] at hcorr
  let hEmb : Fin 1 ↪ Fin 2 := ⟨![0], by decide⟩
  let R_in := ∀ j : {j : Fin 1 // j ≠ 0}, P.H_in j.1
  let R_out := ∀ j : {j : Fin 1 // j ≠ 0}, P.H_out j.1
  let Φ_rest : QuantumChannel R_in R_out :=
    piChannel fun j : {j : Fin 1 // j ≠ 0} ↦ P.enc j.1 0
  let ρ_AR : CStarMatrix (P.H_in 0 × R_out) (P.H_in 0 × R_out) ℂ :=
    ((QuantumChannel.id (P.H_in 0)).kronecker Φ_rest)
      (reindexChannel (Equiv.piSplitAt 0 P.H_in) P.sharedState)
  have hρ_AR : CStarMatrix.IsDensityMatrix ρ_AR :=
    ((QuantumChannel.id (P.H_in 0)).kronecker Φ_rest).map_isDensityMatrix
      ((reindexChannel (Equiv.piSplitAt 0 P.H_in)).map_isDensityMatrix P.isDensity_sharedState)
  let enc₀ : Fin 5 → QuantumChannel (P.H_in 0) (P.H_out 0) :=
    fun t ↦ P.enc 0 (erratumKOneFiveFiles t)
  have hstate (t : Fin 5) :
      reindexChannel (Equiv.piSplitAt 0 P.H_out) (P.receivedState (erratumKOneFiveFiles t)) =
        ((enc₀ t).kronecker (QuantumChannel.id R_out)) ρ_AR := by
    rw [receivedState_eq, reindexChannel_piSplitAt_piChannel 0]
    have h0 : P.enc 0 (erratumKOneGenerators (hEmb 0) *ᵥ erratumKOneFiveFiles t) = enc₀ t := by
      simp [erratumKOneGenerators, enc₀]
    have hrest :
        (fun j : {j : Fin 1 // j ≠ 0} ↦
            P.enc j.1 (erratumKOneGenerators (hEmb j.1) *ᵥ erratumKOneFiveFiles t)) =
          fun j : {j : Fin 1 // j ≠ 0} ↦ P.enc j.1 0 := by
      funext ⟨j, hj⟩
      exact (hj (Fin.eq_zero j)).elim
    rw [h0, hrest]
  let E : QuantumObservable (P.H_out 0 × R_out) (Fin (2 * 1) → ZMod 3) :=
    reindexObservable (Equiv.piSplitAt 0 P.H_out) (P.meas (erratumKOneGenerators 1 *ᵥ 0))
  have hle := (superdense_coding_card_le_of_pairwise ρ_AR hρ_AR enc₀ fun t₁ t₂ hne ↦ by
    refine ⟨Fin (2 * 1) → ZMod 3, inferInstance, E, erratumKOneFiveFiles t₁,
      erratumKOneFiveFiles t₂, injective_erratumKOneFiveFiles.ne hne, ?_, ?_⟩
    · rw [← hstate t₁, prob_reindexObservable_reindexChannel]
      simpa [erratumKOneGenerators] using
        hcorr 0 (erratumKOneFiveFiles t₁) (isSingleSymbolUpdate_erratumKOneFiveFiles t₁)
    · rw [← hstate t₂, prob_reindexObservable_reindexChannel]
      simpa [erratumKOneGenerators] using
        hcorr 0 (erratumKOneFiveFiles t₂) (isSingleSymbolUpdate_erratumKOneFiveFiles t₂)).2
  have hR_card : Fintype.card R_out = 1 := by
    have hsub : Subsingleton R_out :=
      ⟨fun f g ↦ funext fun ⟨j, hj⟩ ↦ (hj (Fin.eq_zero j)).elim⟩
    exact Fintype.card_eq_one_iff.mpr
      ⟨fun ⟨j, hj⟩ ↦ (hj (Fin.eq_zero j)).elim, fun f ↦ Subsingleton.elim f _⟩
  rw [Fintype.card_fin, hcard, hR_card] at hle
  omega

/-- Systematic `(n, k) = (3, 2)` MDS generator matrices over `ZMod 7` with per-node storage `α = 3`
(Erratum 2). -/
def erratumAlphaThreeGenerators : Fin 3 → Matrix (Fin 3) (Fin (3 * 2)) (ZMod 7)
  | 0 => !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0]
  | 1 => !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]
  | 2 => !![1, 0, 0, 1, 0, 0; 0, 1, 0, 0, 1, 0; 0, 0, 1, 0, 0, 1]

private lemma erratumAlphaThreeGenerators_eval (m : Fin (3 * 2) → ZMod 7) (r : Fin 3) :
    (erratumAlphaThreeGenerators 0 *ᵥ m) r = m ⟨r.1, by omega⟩ ∧
      (erratumAlphaThreeGenerators 1 *ᵥ m) r = m ⟨r.1 + 3, by omega⟩ ∧
      (erratumAlphaThreeGenerators 2 *ᵥ m) r = m ⟨r.1, by omega⟩ + m ⟨r.1 + 3, by omega⟩ := by
  fin_cases r <;>
    simp [erratumAlphaThreeGenerators, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

private lemma erratumAlphaThreeGenerators_two_eq_add (m : Fin (3 * 2) → ZMod 7) :
    erratumAlphaThreeGenerators 2 *ᵥ m =
      erratumAlphaThreeGenerators 0 *ᵥ m + erratumAlphaThreeGenerators 1 *ᵥ m := by
  ext r
  obtain ⟨h0, h1, h2⟩ := erratumAlphaThreeGenerators_eval m r
  rw [Pi.add_apply, h0, h1, h2]

/-- `erratumAlphaThreeGenerators` is a `(3, 2)` MDS generator family over `ZMod 7`. -/
theorem isMDSGeneratorFamily_erratumAlphaThree :
    IsMDSGeneratorFamily erratumAlphaThreeGenerators := by
  rw [isMDSGeneratorFamily_iff]
  refine ⟨by decide, fun h ↦ ?_⟩
  have hfin : Module.finrank (ZMod 7) (Fin (3 * 2) → ZMod 7) =
      Module.finrank (ZMod 7) (Fin 2 × Fin 3 → ZMod 7) := by simp
  have hinj : Function.Injective (stackedGenerator erratumAlphaThreeGenerators h).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hm
    have hne : h 0 ≠ h 1 := h.injective.ne (by decide)
    have hpair (r : Fin 3) : m ⟨r.1, by omega⟩ = 0 ∧ m ⟨r.1 + 3, by omega⟩ = 0 := by
      have hu0 : (erratumAlphaThreeGenerators (h 0) *ᵥ m) r = 0 := by simpa using congrFun hm (0, r)
      have hu1 : (erratumAlphaThreeGenerators (h 1) *ᵥ m) r = 0 := by simpa using congrFun hm (1, r)
      obtain ⟨e0, e1, e2⟩ := erratumAlphaThreeGenerators_eval m r
      have hcases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
      rcases hcases (h 0) with r0 | r0 | r0 <;> rcases hcases (h 1) with r1 | r1 | r1
      · exact (hne (r0.trans r1.symm)).elim
      · rw [r0, e0] at hu0; rw [r1, e1] at hu1; exact ⟨hu0, hu1⟩
      · rw [r0, e0] at hu0; rw [r1, e2, hu0, zero_add] at hu1; exact ⟨hu0, hu1⟩
      · rw [r0, e1] at hu0; rw [r1, e0] at hu1; exact ⟨hu1, hu0⟩
      · exact (hne (r0.trans r1.symm)).elim
      · rw [r0, e1] at hu0; rw [r1, e2, hu0, add_zero] at hu1; exact ⟨hu1, hu0⟩
      · rw [r0, e2] at hu0; rw [r1, e0] at hu1; rw [hu1, zero_add] at hu0; exact ⟨hu1, hu0⟩
      · rw [r0, e2] at hu0; rw [r1, e1] at hu1; rw [hu1, add_zero] at hu0; exact ⟨hu0, hu1⟩
      · exact (hne (r0.trans r1.symm)).elim
    ext j; fin_cases j
    exacts [(hpair 0).1, (hpair 1).1, (hpair 2).1, (hpair 0).2, (hpair 1).2, (hpair 2).2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Parity-check compression matrix `S = [[1, 1, 1], [1, 2, 3]]` of the `[3, 1, 3]_7` Reed--Solomon
code, mapping weight-`≤ 1` vectors in `(ZMod 7)^3` injectively into `(ZMod 7)^2`. -/
def erratumCompressionMatrix : Matrix (Fin 2) (Fin 3) (ZMod 7) := !![1, 1, 1; 1, 2, 3]

/-- Closed-form syndrome decoder recovering any weight-`≤ 1` vector `Δ : Fin 3 → ZMod 7` from
`erratumCompressionMatrix *ᵥ Δ`. -/
def erratumDecodeDelta (u : Fin 2 → ZMod 7) : Fin 3 → ZMod 7 :=
  if u 0 = 0 then 0 else if u 1 = u 0 then Pi.single 0 (u 0)
  else if u 1 = 2 * u 0 then Pi.single 1 (u 0) else Pi.single 2 (u 0)

private lemma erratumDecodeDelta_piSingle (r : Fin 3) (c : ZMod 7) :
    erratumDecodeDelta (erratumCompressionMatrix *ᵥ Pi.single r c) = Pi.single r c := by
  ext j; fin_cases r <;> fin_cases c <;> fin_cases j <;> decide

private lemma erratumDecodeDelta_of_ncard_le_one {v : Fin 3 → ZMod 7}
    (hv : {r : Fin 3 | v r ≠ 0}.ncard ≤ 1) :
    erratumDecodeDelta (erratumCompressionMatrix *ᵥ v) = v := by
  have hsingle := (isBoundedUpdate_one_iff_isSingleSymbolUpdate 0 v).mp
    ((isBoundedUpdate_iff 1 0 v).mpr hv)
  rw [isSingleSymbolUpdate_iff] at hsingle
  rcases hsingle with rfl | ⟨r, c, hr⟩
  · simpa using erratumDecodeDelta_piSingle 0 0
  · rw [zero_add] at hr; subst hr; exact erratumDecodeDelta_piSingle r c

/-- `erratumCompressionMatrix` is injective on vectors `v : Fin 3 → ZMod 7` of Hamming weight `≤ 1`.
-/
theorem erratumCompressionMatrix_inj_on_weight_le_one {v₁ v₂ : Fin 3 → ZMod 7}
    (hv₁ : {r : Fin 3 | v₁ r ≠ 0}.ncard ≤ 1) (hv₂ : {r : Fin 3 | v₂ r ≠ 0}.ncard ≤ 1)
    (heq : erratumCompressionMatrix *ᵥ v₁ = erratumCompressionMatrix *ᵥ v₂) : v₁ = v₂ := by
  rw [← erratumDecodeDelta_of_ncard_le_one hv₁, ← erratumDecodeDelta_of_ncard_le_one hv₂, heq]

/-- Explicit 1-qudit-per-helper (`β_q = 1`) Bell protocol for `α = 3, (n, k) = (3, 2), q = 7`
compressing helper shares via `erratumCompressionMatrix` (Erratum 2). -/
def erratumAlphaThreeProtocol :
    QuantumObliviousUpdateProtocol.{0, 0} erratumAlphaThreeGenerators 2 section4Helpers where
  H_in _ := ZMod 7
  H_out _ := ZMod 7
  instFintypeIn _ := inferInstance
  instDecEqIn _ := inferInstance
  instFintypeOut _ := inferInstance
  instDecEqOut _ := inferInstance
  sharedState := bellState (1 : ZMod 7)
  isDensity_sharedState := isDensityMatrix_bellState (1 : ZMod 7)
  enc i d :=
    let u := erratumCompressionMatrix *ᵥ d
    if i = 0 then singleQuditPauliChannel (u 0) (u 1) else singleQuditPauliChannel (-u 0) (u 1)
  meas y_s :=
    pushforwardObservable
      (fun s ↦ y_s + erratumDecodeDelta (![s.1 0, s.2 0] - erratumCompressionMatrix *ᵥ y_s))
      (cssObservable (isCSSParityPair_bell (1 : ZMod 7) one_ne_zero))

private lemma ncard_support_stale_diff_le_one {m m' : Fin (3 * 2) → ZMod 7}
    (hupd : IsSingleSymbolUpdate m m') :
    {r : Fin 3 |
      (erratumAlphaThreeGenerators 2 *ᵥ m' - erratumAlphaThreeGenerators 2 *ᵥ m) r ≠ 0}.ncard ≤
      1 := by
  rw [isSingleSymbolUpdate_iff] at hupd
  rcases hupd with rfl | ⟨j, δ, rfl⟩
  · simp
  · have hdiff :
        erratumAlphaThreeGenerators 2 *ᵥ (m + Pi.single j δ) - erratumAlphaThreeGenerators 2 *ᵥ m =
          Pi.single ⟨j.1 % 3, by omega⟩ δ := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]; ext r
      fin_cases j <;> fin_cases r <;> simp [erratumAlphaThreeGenerators, Matrix.mulVec_single]
    rw [hdiff]
    exact (isBoundedUpdate_iff 1 0 _).mp ((isBoundedUpdate_one_iff_isSingleSymbolUpdate 0 _).mpr
      ((isSingleSymbolUpdate_iff 0 _).mpr (Or.inr ⟨⟨j.1 % 3, by omega⟩, δ, (zero_add _).symm⟩)))

/-- **Erratum 2 (`α = 3, (n, k) = (3, 2), q = 7` single-symbol compression counterexample)**:
`erratumAlphaThreeProtocol` achieves zero-error single-symbol updates with `1` qudit of dimension
`7` per helper (`β_q = 1 < 2 = ⌈3 / 2⌉`), achieving total bandwidth `2 * log₂ 7 < 3 * log₂ 7`. -/
theorem erratum_alpha_three_single_symbol_counterexample :
    erratumAlphaThreeProtocol.CorrectSingleSymbol ∧
      (∀ i : Fin 2, Fintype.card (erratumAlphaThreeProtocol.H_out i) = 7 ^ 1) ∧
      erratumAlphaThreeProtocol.dimensionBandwidth < ((3 : ℝ) * 2 / 2) * Real.logb 2 7 := by
  have hcorr : erratumAlphaThreeProtocol.CorrectSingleSymbol := by
    rw [correctSingleSymbol_iff]; intro m m' hupd
    let u₀ := erratumCompressionMatrix *ᵥ (erratumAlphaThreeGenerators 0 *ᵥ m')
    let u₁ := erratumCompressionMatrix *ᵥ (erratumAlphaThreeGenerators 1 *ᵥ m')
    have henc : (fun i : Fin 2 ↦ erratumAlphaThreeProtocol.enc i
          (erratumAlphaThreeGenerators (section4Helpers i) *ᵥ m')) =
        fun i ↦ singleQuditPauliChannel (![u₀ 0, -u₁ 0] i) (![u₀ 1, u₁ 1] i) := by
      funext i; fin_cases i <;> rfl
    have hrec : erratumAlphaThreeProtocol.receivedState m' =
        quditPauliChannel ![u₀ 0, -u₁ 0] ![u₀ 1, u₁ 1] (bellState (1 : ZMod 7)) := by
      rw [receivedState_eq, henc]
      exact piChannel_singleQuditPauliChannel _ _ (bellState (1 : ZMod 7))
    have hdens : CStarMatrix.IsDensityMatrix (erratumAlphaThreeProtocol.receivedState m') := by
      rw [hrec]
      exact (quditPauliChannel _ _).map_isDensityMatrix (isDensityMatrix_bellState (1 : ZMod 7))
    have hprob := prob_quditPauliChannel_bellState (q := 7) (a := 1) one_ne_zero
      (u₀ 0) (u₀ 1) (u₁ 0) (u₁ 1)
    simp only [neg_one_mul, inv_one, one_mul, ← hrec] at hprob
    let y_s := erratumAlphaThreeGenerators 2 *ᵥ m
    let post : (Fin 1 → ZMod 7) × (Fin 1 → ZMod 7) → Fin 3 → ZMod 7 :=
      fun s ↦ y_s + erratumDecodeDelta (![s.1 0, s.2 0] - erratumCompressionMatrix *ᵥ y_s)
    have hpush := prob_pushforwardObservable_of_eq_one post
      (cssObservable (isCSSParityPair_bell (1 : ZMod 7) one_ne_zero)) hdens hprob
    have hout : post (fun _ ↦ u₀ 0 + u₁ 0, fun _ ↦ u₀ 1 + u₁ 1) =
        erratumAlphaThreeGenerators 2 *ᵥ m' := by
      have hvec : ![(u₀ 0 + u₁ 0 : ZMod 7), u₀ 1 + u₁ 1] =
          erratumCompressionMatrix *ᵥ (erratumAlphaThreeGenerators 2 *ᵥ m') := by
        rw [erratumAlphaThreeGenerators_two_eq_add m', Matrix.mulVec_add]
        ext i; fin_cases i <;> rfl
      dsimp only [post]
      rw [hvec, ← Matrix.mulVec_sub,
        erratumDecodeDelta_of_ncard_le_one (ncard_support_stale_diff_le_one hupd), add_sub_cancel]
    rwa [hout] at hpush
  have hdim (i : Fin 2) : Fintype.card (erratumAlphaThreeProtocol.H_out i) = 7 ^ 1 := by
    simp [erratumAlphaThreeProtocol, ZMod.card 7]
  refine ⟨hcorr, hdim, ?_⟩
  rw [dimensionBandwidth_eq_quantumUpdateBandwidth erratumAlphaThreeProtocol hdim,
    quantumUpdateBandwidth_def]
  linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 7)]

/-- Sharpness witness for `α ≤ 2 * t` in `thm_general_converse`: `erratumAlphaThreeProtocol` handles
all `1`-symbol updates (`t = 1`), yet cannot handle all `2`-symbol updates (`t = 2`, `3 ≤ 2 * 2`).
-/
theorem not_correctBounded_two_erratumAlphaThreeProtocol :
    ¬ erratumAlphaThreeProtocol.CorrectBounded 2 := by
  intro hcorr2
  have hs2 : (2 : Fin 3) ∉ Set.range section4Helpers := by
    rintro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide)
  obtain ⟨-, -, hbw_ge, -⟩ := thm_general_converse isMDSGeneratorFamily_erratumAlphaThree
    (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 3 ≤ 2 * 2) hs2
    erratumAlphaThreeProtocol hcorr2
  linarith [erratum_alpha_three_single_symbol_counterexample.2.2]

end ErrataCounterexamples

end

end Papers.arxiv_2605_19248
