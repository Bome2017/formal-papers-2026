module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08568.Preliminaries
public import Papers.arxiv_2601_08568.SignedCSS
public import Papers.arxiv_2601_08568.DivisibleCSS
public import Papers.arxiv_2601_08568.CSSTCharacterization
public import Papers.arxiv_2601_08568.DivisibleRepetition
public import Papers.arxiv_2601_08568.CliffordGenerators
public import Papers.arxiv_2601_08568.AsymptoticCSS
public import Papers.arxiv_2601_08568.TransversalClifford
public import PaperLib.InformationTheory.Coding.TypeIIAsymptotic

import TauCeti.InformationTheory.Coding.Binary.TypeII
import Mathlib.Tactic.FinCases

/-!
# Main Asymptotic Transversal Clifford and CSS-T Theorems (`arXiv:2601.08568v2`, §3.3)

This module formalizes the two headline theorems of Section 3.3 of Reddy–Kashyap
(`arXiv:2601.08568v2`) unconditionally under standard Lean axioms:

1. **Theorem 10 (`main_theorem_asymptotic_clifford`)**:
   there exists a family of asymptotically good self-dual CSS codes ($\mathrm{CSS}(C_{1,i},
   C_{2,i})$ with $C_{2,i} = C_{1,i}^{\perp}$) that realize the logical transversal Clifford group
   via transversal physical gates — explicitly realizing transversal $H$, transversal $S^{\dagger}$
   (via physical $S$), transversal $S$ (both via $S = S^{\dagger} Z$ using logical transversal
   $Z$ and via uniform physical $S^{\dagger}$), two-block transversal $\mathrm{CZ}$, every
   single-qubit Clifford gate $U \in \mathcal{C}_1$ within a code block, and every two-qubit
   Clifford gate $U \in \mathcal{C}_2$ across two identical code blocks.
2. **Theorem 11 (`theorem_11`)**:
   there exists a family of asymptotically good CSS-T codes wherein physical transversal $T$
   realizes the logical transversal $S^{\dagger}$ (obtained from Lemma 8 with $l = 2$, i.e., $p =
   1$).
-/

public section

namespace Papers.arxiv_2601_08568

open Filter InformationTheory QuantumInformation TauCeti

/-- **Theorem 10** (§3.3): there exists a family of asymptotically good self-dual CSS codes
$(\mathrm{CSS}(C_{1,i}, C_{2,i}))_{i \in \mathbb{N}}$ ($C_{2,i} = C_{1,i}^{\perp}$) that realize
the logical transversal Clifford group via transversal physical gates (both single-qubit Clifford
gates within one code block and two-qubit Clifford gates across two identical code blocks,
including explicit realizations of $H$, $S = S^{\dagger} Z$, and $\mathrm{CZ}$). -/
theorem main_theorem_asymptotic_clifford :
    ∃ (N K : ℕ → ℕ)
      (C₁ C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)))
      (y : ∀ i : ℕ, Fin (K i) → (Fin (N i) → ZMod 2)),
      (∀ i : ℕ, C₂ i ≤ C₁ i ∧ IsSelfDualCSS (C₁ i) (C₂ i) ∧
        IsCosetBasis (C₁ i) (C₂ i) (y i)) ∧
      IsAsymptoticallyGoodCSSFamily C₁ C₂ ∧
      (∀ i : ℕ, RealizesLogicalUnitary (C₁ i) (C₂ i) 0 0 (y i)
        (transversalU (n := N i) hadamardU) (transversalU (n := K i) hadamardU)) ∧
      (∀ i : ℕ, RealizesLogicalUnitary (C₁ i) (C₂ i) 0 0 (y i)
        (transversalU (n := N i) phaseSU) (transversalU (n := K i) phaseSU)⁻¹) ∧
      (∀ i : ℕ, RealizesLogicalUnitary (C₁ i) (C₂ i) 0 0 (y i)
        (transversalU (n := N i) phaseSU * pauliE 0 (∑ j : Fin (K i), y i j))
        (transversalU (n := K i) phaseSU)) ∧
      (∀ i : ℕ, RealizesLogicalTwoBlockUnitary (C₂ i) 0 0 (y i)
        (blockTransversalTwoQubitGate (N i) czU)
        (blockTransversalTwoQubitGate (K i) czU)) ∧
      (∀ (i : ℕ) {U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ}, U ∈ cliffordGroup 1 →
        ∃ V ∈ cliffordGroup 1,
          RealizesLogicalUnitary (C₁ i) (C₂ i) 0 0 (y i)
            (transversalU (n := N i) V) (transversalU (n := K i) U)) ∧
      (∀ (i : ℕ) {U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ}, U ∈ cliffordGroup 2 →
        ∃ V ∈ cliffordGroup 2,
          RealizesLogicalTwoBlockUnitary (C₂ i) 0 0 (y i)
            (blockTransversalTwoQubitGate (N i) V)
            (blockTransversalTwoQubitGate (K i) U)) := by
  classical
  cases InformationTheory.exists_typeII_code_family_sixteenth with
  | intro C hC =>
  have hsys : ∀ i : ℕ, ∃ (hkn : Module.finrank (ZMod 2) (C i) ≤ 8 * (i + 3))
      (A : Matrix (Fin (Module.finrank (ZMod 2) (C i)))
        (Fin (8 * (i + 3) - Module.finrank (ZMod 2) (C i))) (ZMod 2)),
      (systematicCode hkn A).IsDivisible (2 ^ 2) ∧
      (systematicCode hkn A).IsSelfDual ∧
      (systematicCode hkn A : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        (C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist ∧
      ((systematicCode hkn A).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        ((C i).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
    intro i
    obtain ⟨hkn, _, A, _, hdiv_iff, hsd_iff, hd_eq, hdd_eq⟩ :=
      exists_isPermutationEquivalent_systematic (C i)
    have hdiv4 : (systematicCode hkn A).IsDivisible (2 ^ 2) := by
      rw [← hdiv_iff (2 ^ 2), show (2 ^ 2 : ℕ) = 4 by decide,
        LinearCode.isDivisible_four_iff_isDoublyEven]
      exact (hC i).1.isDoublyEven
    exact ⟨hkn, A, hdiv4, hsd_iff.mp (hC i).1.isSelfDual, hd_eq, hdd_eq⟩
  let hkn : ∀ i : ℕ, Module.finrank (ZMod 2) (C i) ≤ 8 * (i + 3) := fun i ↦ (hsys i).choose
  let A : ∀ i : ℕ, Matrix (Fin (Module.finrank (ZMod 2) (C i)))
      (Fin (8 * (i + 3) - Module.finrank (ZMod 2) (C i))) (ZMod 2) :=
    fun i ↦ (hsys i).choose_spec.choose
  have hA_div : ∀ i : ℕ, (systematicCode (hkn i) (A i)).IsDivisible (2 ^ 2) :=
    fun i ↦ (hsys i).choose_spec.choose_spec.1
  have hA_sd : ∀ i : ℕ, (systematicCode (hkn i) (A i)).IsSelfDual :=
    fun i ↦ (hsys i).choose_spec.choose_spec.2.1
  have hA_d : ∀ i : ℕ,
      (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        (C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ (hsys i).choose_spec.choose_spec.2.2.1
  have hA_dd : ∀ i : ℕ,
      ((systematicCode (hkn i) (A i)).euclideanDual :
        Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        ((C i).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ (hsys i).choose_spec.choose_spec.2.2.2
  let t : ℕ → ℕ := fun i ↦ step1DefaultT (systematicCode (hkn i) (A i))
  have htk : ∀ i : ℕ, t i ≤ Module.finrank (ZMod 2) (C i) := fun i ↦ by
    simpa [t] using step1DefaultT_le_finrank (systematicCode (hkn i) (A i))
  have ht_d : ∀ i : ℕ,
      2 * t i ≤ (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ two_mul_step1DefaultT_le_hammingMinDist (systematicCode (hkn i) (A i))
  have ht_dd : ∀ i : ℕ,
      2 * t i ≤ ((systematicCode (hkn i) (A i)).euclideanDual :
        Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ two_mul_step1DefaultT_le_dual_hammingMinDist (systematicCode (hkn i) (A i))
  let N : ℕ → ℕ := fun i ↦ 8 * (i + 3) - t i
  let K : ℕ → ℕ := t
  let C₁ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)) := fun i ↦
    step1Code₁ (htk i) (hkn i) (A i)
  let C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)) := fun i ↦
    step1Code₂ (htk i) (hkn i) (A i)
  let y : ∀ i : ℕ, Fin (K i) → (Fin (N i) → ZMod 2) := fun i ↦
    step1CosetBasis (htk i) (hkn i) (A i)
  refine ⟨N, K, C₁, C₂, y, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i U hU ↦ ?_, fun i U hU ↦ ?_⟩
  · exact ⟨step1Code₂_le_step1Code₁ (htk i) (hkn i) (A i),
      (isSelfDualCSS_iff (C₁ i) (C₂ i)).mpr
        (lemma_7_selfDual (htk i) (hkn i) le_rfl (hA_div i) (hA_sd i)),
      isCosetBasis_step1 (htk i) (hkn i) le_rfl (hA_div i)⟩
  · have hbounds : ∀ i : ℕ, (i + 3) / 4 ≤ t i ∧ t i ≤ 4 * (i + 3) := by
      intro i
      have hdim_i : Module.finrank (ZMod 2) (C i) = 4 * (i + 3) := (hC i).2.1
      have hdist_ge : (i + 3 : ℝ) / 2 ≤
          ((C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist : ℝ) := by
        have h16 := (hC i).2.2.2
        have hpos : (0 : ℝ) < (8 * (i + 3) : ℕ) := by positivity
        rw [le_div_iff₀ hpos] at h16
        push_cast at h16 ⊢
        linarith
      have hdist_nat : (i + 3) / 2 ≤
          (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
        rw [hA_d i]
        have hcast : (((i + 3) / 2 : ℕ) : ℝ) ≤ (i + 3 : ℝ) / 2 := by
          simpa using
            (Nat.cast_div_le : (((i + 3) / 2 : ℕ) : ℝ) ≤ ((i + 3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
        exact_mod_cast hcast.trans hdist_ge
      have hdd_nat : (i + 3) / 2 ≤
          ((systematicCode (hkn i) (A i)).euclideanDual :
            Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
        rw [hA_dd i, (hC i).1.isSelfDual.euclideanDual_eq, ← hA_d i]
        exact hdist_nat
      have hfin_eq : Module.finrank (ZMod 2) (systematicCode (hkn i) (A i)) = 4 * (i + 3) := by
        rw [finrank_systematicCode, hdim_i]
      refine ⟨?_, ?_⟩
      · dsimp only [t]
        rw [step1DefaultT_def, hfin_eq]
        omega
      · have h1 := htk i
        omega
    have hN_ge : ∀ i : ℕ, 4 * (i + 3) ≤ N i := fun i ↦ by
      have ht_le := (hbounds i).2
      dsimp only [N]
      omega
    have hN_pos : ∀ i : ℕ, 0 < N i := fun i ↦ lt_of_lt_of_le (by positivity) (hN_ge i)
    have hN_le : ∀ i : ℕ, N i ≤ 8 * (i + 3) := fun i ↦ Nat.sub_le _ _
    have hN_tendsto : Tendsto N atTop atTop := by
      refine tendsto_atTop_mono hN_ge ?_
      rw [Filter.tendsto_atTop_atTop]
      exact fun b ↦ ⟨b, fun i hi ↦ by omega⟩
    have hrate_le1 : ∀ i : ℕ,
        codeRate (N i) (Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i)) ≤ 1 := by
      intro i
      obtain ⟨hdim1, hdim2⟩ := lemma_7_dim (htk i) (hkn i) le_rfl (hA_div i)
      have hsub : Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i) = t i := by
        dsimp only [C₁, C₂]
        rw [hdim1, hdim2, Nat.sub_sub_self (htk i)]
      rw [codeRate_def, hsub, div_le_one (Nat.cast_pos.mpr (hN_pos i))]
      have ht_le := (hbounds i).2
      have hN_lo := hN_ge i
      exact_mod_cast (by omega : t i ≤ N i)
    have hdist_le1 : ∀ i : ℕ, codeRelDist (N i) (cssMinDist (C₁ i) (C₂ i)) ≤ 1 := by
      intro i
      rw [codeRelDist_def, div_le_one (Nat.cast_pos.mpr (hN_pos i))]
      have hmin_le : cssMinDist (C₁ i) (C₂ i) ≤ N i := by
        by_cases hsub : C₁ i ≤ C₂ i
        · rw [cssMinDist_def, cssXDist_eq_zero_of_le hsub, min_eq_left (Nat.zero_le _)]
          exact Nat.zero_le (N i)
        · obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp hsub
          have hx_le : hammingNorm x ≤ N i := by
            simpa using (hammingNorm_le_card_fintype : hammingNorm x ≤ Fintype.card (Fin (N i)))
          rw [cssMinDist_def]
          exact (min_le_left _ _).trans ((cssXDist_le_hammingNorm hx1 hx2).trans hx_le)
      exact_mod_cast hmin_le
    have hcob_rate : IsCoboundedUnder (fun x1 x2 : ℝ ↦ x2 ≤ x1) atTop
        (fun i ↦ codeRate (N i) (Module.finrank (ZMod 2) (C₁ i) -
          Module.finrank (ZMod 2) (C₂ i))) :=
      ⟨1, fun a (ha : ∀ᶠ i : ℕ in atTop, a ≤
          codeRate (N i) (Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i))) ↦
        Exists.elim ha.exists fun i hi ↦ hi.trans (hrate_le1 i)⟩
    have hcob_dist : IsCoboundedUnder (fun x1 x2 : ℝ ↦ x2 ≤ x1) atTop
        (fun i ↦ codeRelDist (N i) (cssMinDist (C₁ i) (C₂ i))) :=
      ⟨1, fun a (ha : ∀ᶠ i : ℕ in atTop, a ≤ codeRelDist (N i) (cssMinDist (C₁ i) (C₂ i))) ↦
        Exists.elim ha.exists fun i hi ↦ hi.trans (hdist_le1 i)⟩
    have h64_of_le : ∀ {i u : ℕ}, 1 ≤ i → (i + 3) / 4 ≤ u → 8 * (i + 3) ≤ 64 * u := by
      intro i u hi hu
      have hmod := Nat.div_add_mod (i + 3) 4
      have hlt : (i + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
      omega
    have hrate_ev : ∀ᶠ i in atTop,
        (1 / 64 : ℝ) ≤
          codeRate (N i) (Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i)) := by
      refine eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
      obtain ⟨hdim1, hdim2⟩ := lemma_7_dim (htk i) (hkn i) le_rfl (hA_div i)
      have hsub : Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i) = t i := by
        dsimp only [C₁, C₂]
        rw [hdim1, hdim2, Nat.sub_sub_self (htk i)]
      rw [codeRate_def, hsub, le_div_iff₀ (Nat.cast_pos.mpr (hN_pos i))]
      have h64 : 8 * (i + 3) ≤ 64 * t i := h64_of_le hi (hbounds i).1
      have hN_hi := hN_le i
      have hcast : (N i : ℝ) ≤ 64 * (t i : ℝ) := by
        exact_mod_cast (hN_hi.trans h64 : N i ≤ 64 * t i)
      linarith
    have hdist_ev : ∀ᶠ i in atTop,
        (1 / 64 : ℝ) ≤ codeRelDist (N i) (cssMinDist (C₁ i) (C₂ i)) := by
      refine eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
      have h9 := lemma_9a (htk i) (hkn i) le_rfl (hA_div i) (ht_d i) (ht_dd i)
      have hle_dist : t i ≤ cssMinDist (C₁ i) (C₂ i) := h9.2.2.2.2
      rw [codeRelDist_def, le_div_iff₀ (Nat.cast_pos.mpr (hN_pos i))]
      have h64 : 8 * (i + 3) ≤ 64 * t i := h64_of_le hi (hbounds i).1
      have hN_hi := hN_le i
      have hle_N : N i ≤ 64 * cssMinDist (C₁ i) (C₂ i) :=
        hN_hi.trans (h64.trans (Nat.mul_le_mul_left 64 hle_dist))
      have hcast : (N i : ℝ) ≤ 64 * (cssMinDist (C₁ i) (C₂ i) : ℝ) := by exact_mod_cast hle_N
      linarith
    refine (isAsymptoticallyGoodCSSFamily_iff C₁ C₂).mpr
      ⟨fun i ↦ step1Code₂_le_step1Code₁ (htk i) (hkn i) (A i),
        (isAsymptoticallyGoodParams_iff _ _ _).mpr ⟨hN_tendsto, ?_, ?_⟩⟩
    · exact (by norm_num : (0 : ℝ) < 1 / 64).trans_le (le_liminf_of_le hcob_rate hrate_ev)
    · exact (by norm_num : (0 : ℝ) < 1 / 64).trans_le (le_liminf_of_le hcob_dist hdist_ev)
  · exact step1_selfDualCSS_transversal_hadamard (htk i) (hkn i) le_rfl (hA_div i) (hA_sd i)
  · exact step1_transversal_S_dag (htk i) (hkn i) le_rfl (hA_div i)
  · have hS := step1_selfDualCSS_transversal_S_via_Z (htk i) (hkn i) le_rfl (hA_div i) (hA_sd i)
    rw [← hS.2.1]
    exact hS.2.2
  · exact step1_transversal_cz (htk i) (hkn i) le_rfl (hA_div i)
  · exact step1_selfDualCSS_realizes_oneQubitClifford (htk i) (hkn i) le_rfl (hA_div i) (hA_sd i) hU
  · exact step1_selfDualCSS_realizes_twoQubitClifford (htk i) (hkn i) le_rfl (hA_div i) (hA_sd i) hU

/-- **Theorem 11** (§3.3): there exist asymptotically good CSS-T codes wherein the physical
transversal $T$ gate realizes the logical transversal $S^{\dagger}$. -/
theorem theorem_11 :
    ∃ (N K : ℕ → ℕ)
      (C₁ C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)))
      (y : ∀ i : ℕ, Fin (K i) → (Fin (N i) → ZMod 2)),
      (∀ i : ℕ, C₂ i ≤ C₁ i ∧ IsCosetBasis (C₁ i) (C₂ i) (y i) ∧ IsCSST (C₁ i) (C₂ i) 0 0) ∧
      IsAsymptoticallyGoodCSSFamily C₁ C₂ ∧
      (∀ i : ℕ, RealizesLogicalUnitary (C₁ i) (C₂ i) 0 0 (y i)
        (transversalU (n := N i) tGateU)
        (transversalU (n := K i) phaseSU)⁻¹) := by
  obtain ⟨N, K, C₁, C₂, y, hvalid, hgood, hrot⟩ := lemma_8 2 (by decide)
  refine ⟨N, K, C₁, C₂, y, fun i ↦ ?_, hgood, fun i ↦ ?_⟩
  · have hlogT : IsLogicalOperator (C₁ i) (C₂ i) 0 0 (transversalU (n := N i) tGateU) := by
      rw [tGateU_def]
      exact ((realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp (hrot i)).1
    exact ⟨(hvalid i).1, (hvalid i).2, (isCSST_iff (C₁ i) (C₂ i) 0 0).mpr hlogT⟩
  · simpa [tGateU_def] using hrot i

end Papers.arxiv_2601_08568
