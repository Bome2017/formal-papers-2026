module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, "Generating Dicke State
   Graphs", arXiv:2609.22564 (v1), https://arxiv.org/abs/2609.22564. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22564.GadgetFibers

import Mathlib.Data.Fintype.CardEmbedding

/-!
# General Dicke State Generation, Coincidence Enumeration, and Design Rules

This module formalizes the main Dicke state generation theorems, total coincidence count identities,
spectator design rule, and half-filling mode-optimality results of Section 4 of the paper:
1. Exact fiber multiplicity $\mu(S) = (n / 2)!$ for every weight-$k$ signal pattern $S$
   (`card_gadget_fiber_eq`, `dickeGadgetGraph_multiplicity_append_false`,
   `dickeGadgetGraph_multiplicity_eq_ite`), realization of all $\binom{a}{k}$ weight-$k$
   patterns (`dickeGadgetGraph_forall_weight_pos`, `dickeGadgetGraph_card_support_eq_choose`), and
   projective proportionality to $|D_k^a\rangle \otimes |0\rangle^{\otimes b}$
   (`dickeGadgetGraph_postSelectedState_eq_smul_qubitTensor_dickeState`,
   `dickeGadgetGraph_postSelectedState_areProportional`).
2. Total coincidence count equality
   $M(a, b) = a! / ((a - b) / 2)! = \binom{a}{k}(n / 2)!$ and mode independence
   (`card_gadgetCoincidence_eq_choose_mul_factorial`, `card_gadgetCoincidence_sink_eq_source`,
   `card_gadgetCoincidence_eq_div_and_choose`).
3. The constructive spectator design rule (`designSpectators`, `designMode`, `designRule`) and
   mode-optimality above half filling (`designRule_modeCount_ge_half`,
   `designRule_modeOptimal_ge_half`, `designRule_modeCount_lt_half`).

## Main declarations

- `Papers.arxiv_2609_22564.card_gadget_fiber_eq`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_multiplicity_append_false`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_multiplicity_eq_ite`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_forall_weight_pos`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_card_support_eq_choose`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_postSelectedState_eq_smul_qubitTensor_dickeState`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_postSelectedState_areProportional`: exact uniform
  multiplicity $(n / 2)!$, full weight-$k$ support, and projective generation of
  $|D_k^a\rangle \otimes |0\rangle^{\otimes b}$.
- `Papers.arxiv_2609_22564.card_gadgetCoincidence_eq_choose_mul_factorial`,
  `Papers.arxiv_2609_22564.card_gadgetCoincidence_sink_eq_source`,
  `Papers.arxiv_2609_22564.card_gadgetCoincidence_eq_div_and_choose`: coincidence counting and
  sink/source invariance.
- `Papers.arxiv_2609_22564.designSpectators`, `Papers.arxiv_2609_22564.designMode`,
  `Papers.arxiv_2609_22564.designRule`, `Papers.arxiv_2609_22564.designRule_modeCount_ge_half`,
  `Papers.arxiv_2609_22564.designRule_modeOptimal_ge_half`,
  `Papers.arxiv_2609_22564.designRule_modeCount_lt_half`: design rule for arbitrary $(a, k)$
  with $k \le a$ and mode-optimality for $2k \ge a$.

## Source correspondence

- `main.tex` (`arXiv:2609.22564v1`, Section 4,
  ):
  - : `card_gadget_fiber_eq`,
    `dickeGadgetGraph_multiplicity_append_false`, `dickeGadgetGraph_multiplicity_eq_ite`,
    `dickeGadgetGraph_forall_weight_pos`, `dickeGadgetGraph_card_support_eq_choose`,
    `dickeGadgetGraph_postSelectedState_eq_smul_qubitTensor_dickeState`,
    `dickeGadgetGraph_postSelectedState_areProportional`
  - : `card_gadgetCoincidence_eq_choose_mul_factorial`,
    `card_gadgetCoincidence_sink_eq_source`, `card_gadgetCoincidence_eq_div_and_choose`
  - : `designSpectators`, `designMode`, `designSpectators_le`,
    `designSpectators_modEq`, `targetWeight_design`, `add_designSpectators_eq`,
    `sub_designSpectators_div_two_eq`, `designRule`
  - : `designRule_modeCount_ge_half`, `designRule_modeOptimal_ge_half`,
    `designRule_modeCount_lt_half`

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2609_22564

section MainTheorem

open scoped Nat

/-- Exact fiber multiplicity in `dickeGadgetGraph A B σ`: for `|A| = a`, `|B| = b` with `b ≤ a`
and `a ≡ b [MOD 2]`, every signal subset `S_sig : Finset A` of size `targetWeight a b σ` is
registered by exactly `((a + b) / 2)!` coincidences. -/
theorem card_gadget_fiber_eq (A B : Type*) [Fintype A] [Fintype B]
    (σ : GadgetMode) {a b : ℕ} (hA : Fintype.card A = a) (hB : Fintype.card B = b)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2])
    (S_sig : Finset A) (hS : S_sig.card = targetWeight a b σ) :
    Nat.card {M : (dickeGadgetGraph A B σ).Coincidence //
      RegistersSignalSubset A B σ S_sig M} =
      ((a + b) / 2)! := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hmod : a % 2 = b % 2 := hab
  have hhalf_sub : (a + b) / 2 - b = (a - b) / 2 := by omega
  have hle_half : b ≤ (a + b) / 2 := by omega
  cases σ
  · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun M ↦
        registersSignalSubset_iff A B .sink (S_sig : Set A) M),
      Fintype.card_congr (gadgetSinkFiberEquiv A B S_sig), Fintype.card_sigma]
    have hU : Fintype.card {i : A // i ∉ S_sig} = (a + b) / 2 := by
      rw [Fintype.card_subtype_compl, hA, Fintype.card_coe, hS, targetWeight_sink]
      omega
    have hterm : ∀ ψ : B ↪ {i : A // i ∉ S_sig},
        Fintype.card (S_sig ≃ {x : {i : A // i ∉ S_sig} // x ∉ Set.range ψ}) =
          ((a - b) / 2)! := fun ψ ↦ by
      have hrem : Fintype.card {x : {i : A // i ∉ S_sig} // x ∉ Set.range ψ} =
          (a - b) / 2 := by
        rw [Fintype.card_subtype_compl, hU, Set.card_range_of_injective ψ.injective, hB]
        exact hhalf_sub
      have hcard : Fintype.card S_sig =
          Fintype.card {x : {i : A // i ∉ S_sig} // x ∉ Set.range ψ} := by
        rw [Fintype.card_coe, hS, targetWeight_sink, hrem]
      let e := Fintype.equivOfCardEq hcard
      rw [Fintype.card_congr ((Equiv.refl S_sig).equivCongr e.symm), Fintype.card_perm,
        Fintype.card_coe, hS, targetWeight_sink]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, hU, hB,
      smul_eq_mul]
    rw [mul_comm, ← hhalf_sub]
    exact Nat.factorial_mul_descFactorial hle_half
  · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun M ↦
        registersSignalSubset_iff A B .source (S_sig : Set A) M),
      Fintype.card_congr (gadgetSourceFiberEquiv A B S_sig), Fintype.card_sigma]
    have hS_card : Fintype.card S_sig = (a + b) / 2 := by
      rw [Fintype.card_coe, hS, targetWeight_source]
    have hcompl : Fintype.card {i : A // i ∉ S_sig} = (a - b) / 2 := by
      rw [Fintype.card_subtype_compl, hA, Fintype.card_coe, hS, targetWeight_source]
      omega
    have hterm : ∀ ψ : B ↪ S_sig,
        Fintype.card ({x : S_sig // x ∉ Set.range ψ} ≃ {i : A // i ∉ S_sig}) =
          ((a - b) / 2)! := fun ψ ↦ by
      have hrem : Fintype.card {x : S_sig // x ∉ Set.range ψ} = (a - b) / 2 := by
        rw [Fintype.card_subtype_compl, hS_card, Set.card_range_of_injective ψ.injective, hB]
        exact hhalf_sub
      let e := Fintype.equivOfCardEq (hrem.trans hcompl.symm)
      rw [Fintype.card_congr (e.equivCongr (Equiv.refl {i : A // i ∉ S_sig})), Fintype.card_perm,
        hcompl]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, hS_card, hB,
      smul_eq_mul]
    rw [mul_comm, ← hhalf_sub]
    exact Nat.factorial_mul_descFactorial hle_half

private lemma registeredWord_eq_append_false_iff {a b : ℕ} (σ : GadgetMode)
    (x : Fin a → Bool) (S_sig : Finset (Fin a)) (hS_mem : ∀ i : Fin a, i ∈ S_sig ↔ x i = true)
    (M : (dickeGadgetGraph (Fin a) (Fin b) σ).Coincidence) :
    (dickeGadgetGraph (Fin a) (Fin b) σ).registeredWord (gadgetVertexEquiv a b) M =
        Fin.append x (fun _ : Fin b ↦ false) ↔
      RegistersSignalSubset (Fin a) (Fin b) σ (S_sig : Set (Fin a)) M := by
  rw [registersSignalSubset_iff]
  constructor
  · intro hreg
    ext (i | v)
    · have hi := congr_fun hreg (Fin.castAdd b i)
      rw [ExperimentGraph.registeredWord_apply, gadgetVertexEquiv_symm_castAdd, Fin.append_left,
        Bool.eq_iff_iff, ExperimentGraph.registeredBits_eq_true_iff] at hi
      simp only [Set.mem_image, Finset.mem_coe, Sum.inl.injEq, exists_eq_right]
      exact hi.trans (hS_mem i).symm
    · have hnot := dickeGadgetGraph_spectator_notMem_registeredSet (Fin a) (Fin b) σ M v
      simp [hnot]
  · intro hsub
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left, Bool.eq_iff_iff, ExperimentGraph.registeredWord_eq_true_iff,
        gadgetVertexEquiv_symm_castAdd, hsub]
      simp [hS_mem i]
    · rw [Fin.append_right, ExperimentGraph.registeredWord_apply, gadgetVertexEquiv_symm_natAdd,
        ExperimentGraph.registeredBits_eq_false_iff]
      exact dickeGadgetGraph_spectator_notMem_registeredSet (Fin a) (Fin b) σ M j

/-- For every bitstring `x : Fin a → Bool` of Hamming weight `targetWeight a b σ`, the number of
coincidences of `dickeGadgetGraph (Fin a) (Fin b) σ` registering `Fin.append x 0^b` equals
`((a + b) / 2)!`. -/
theorem dickeGadgetGraph_multiplicity_append_false {a b : ℕ} (σ : GadgetMode)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) (x : Fin a → Bool)
    (hx : QuantumInformation.bitWeight x = targetWeight a b σ) :
    (dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b)
        (Fin.append x (fun _ : Fin b ↦ false)) =
      ((a + b) / 2)! := by
  classical
  let S_sig : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ x i = true
  have hS_mem : ∀ i : Fin a, i ∈ S_sig ↔ x i = true := by
    intro i; simp [S_sig]
  have hS : S_sig.card = targetWeight a b σ := by
    simpa [S_sig, QuantumInformation.bitWeight_def] using hx
  rw [ExperimentGraph.multiplicity_def]
  have h1 : (Finset.univ.filter fun M : (dickeGadgetGraph (Fin a) (Fin b) σ).Coincidence ↦
      (dickeGadgetGraph (Fin a) (Fin b) σ).registeredWord (gadgetVertexEquiv a b) M =
        Fin.append x (fun _ : Fin b ↦ false)).card =
      Nat.card {M : (dickeGadgetGraph (Fin a) (Fin b) σ).Coincidence //
        (dickeGadgetGraph (Fin a) (Fin b) σ).registeredWord (gadgetVertexEquiv a b) M =
          Fin.append x (fun _ : Fin b ↦ false)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : Nat.card {M : (dickeGadgetGraph (Fin a) (Fin b) σ).Coincidence //
        (dickeGadgetGraph (Fin a) (Fin b) σ).registeredWord (gadgetVertexEquiv a b) M =
          Fin.append x (fun _ : Fin b ↦ false)} =
      Nat.card {M : (dickeGadgetGraph (Fin a) (Fin b) σ).Coincidence //
        RegistersSignalSubset (Fin a) (Fin b) σ S_sig M} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun M ↦
      registeredWord_eq_append_false_iff σ x S_sig hS_mem M)
  exact h1.trans (h2.trans (card_gadget_fiber_eq (Fin a) (Fin b) σ (Fintype.card_fin a)
    (Fintype.card_fin b) hb hab S_sig hS))

/-- Full multiplicity formula on `Fin (a + b) → Bool` for `dickeGadgetGraph (Fin a) (Fin b) σ`:
equals `((a + b) / 2)!` on all bitstrings having Hamming weight `targetWeight a b σ` on the `a`
signal bits and `false` on all `b` spectator bits, and `0` elsewhere. -/
theorem dickeGadgetGraph_multiplicity_eq_ite {a b : ℕ} (σ : GadgetMode)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) (z : Fin (a + b) → Bool) :
    (dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b) z =
      if (∀ j : Fin b, z (Fin.natAdd a j) = false) ∧
          QuantumInformation.bitWeight (fun i : Fin a ↦ z (Fin.castAdd b i)) =
            targetWeight a b σ then
        ((a + b) / 2)!
      else 0 := by
  split_ifs with hz
  · have hzeq : z = Fin.append (fun i : Fin a ↦ z (Fin.castAdd b i)) (fun _ : Fin b ↦ false) := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [Fin.append_left]
      · simp [Fin.append_right, hz.1 j]
    rw [hzeq]
    exact dickeGadgetGraph_multiplicity_append_false σ hb hab _ hz.2
  · by_contra hne
    have hsupp := dickeGadgetGraph_postSelectedState_support a b σ hb hab z (by
      rw [ExperimentGraph.postSelectedState_apply, Nat.cast_ne_zero]
      exact hne)
    exact hz ⟨hsupp.2, hsupp.1⟩

/-- Every signal bitstring of Hamming weight `targetWeight a b σ` extended by vacuum on the `b`
spectator modes occurs with strictly positive multiplicity in `dickeGadgetGraph (Fin a) (Fin b) σ`
(establishing the Dicke FORALL-PMVC condition on this family). -/
theorem dickeGadgetGraph_forall_weight_pos {a b : ℕ} (σ : GadgetMode)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) (x : Fin a → Bool)
    (hx : QuantumInformation.bitWeight x = targetWeight a b σ) :
    0 < (dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b)
      (Fin.append x (fun _ : Fin b ↦ false)) := by
  rw [dickeGadgetGraph_multiplicity_append_false σ hb hab x hx]
  exact Nat.factorial_pos _

/-- Exact support cardinality: precisely `Nat.choose a (targetWeight a b σ)` computational-basis
bitstrings occur with positive multiplicity in `dickeGadgetGraph (Fin a) (Fin b) σ`. -/
theorem dickeGadgetGraph_card_support_eq_choose {a b : ℕ} (σ : GadgetMode)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    (Finset.univ.filter fun z : Fin (a + b) → Bool ↦
      0 < (dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b) z).card =
      Nat.choose a (targetWeight a b σ) := by
  classical
  have hbij :
      (Finset.univ.filter fun z : Fin (a + b) → Bool ↦
        0 < (dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b) z).card =
      (Finset.univ.filter fun x : Fin a → Bool ↦
        QuantumInformation.bitWeight x = targetWeight a b σ).card := by
    refine Finset.card_bij (fun z _ i ↦ z (Fin.castAdd b i)) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      have hz' : ((dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState
          (gadgetVertexEquiv a b)).ofLp z ≠ 0 := by
        rw [ExperimentGraph.postSelectedState_apply, Nat.cast_ne_zero]
        exact hz.2.ne'
      exact ⟨Finset.mem_univ _, (dickeGadgetGraph_postSelectedState_support a b σ hb hab z hz').1⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      rw [Finset.mem_filter] at hz₁ hz₂
      have hz₁' : ((dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState
          (gadgetVertexEquiv a b)).ofLp z₁ ≠ 0 := by
        rw [ExperimentGraph.postSelectedState_apply, Nat.cast_ne_zero]
        exact hz₁.2.ne'
      have hz₂' : ((dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState
          (gadgetVertexEquiv a b)).ofLp z₂ ≠ 0 := by
        rw [ExperimentGraph.postSelectedState_apply, Nat.cast_ne_zero]
        exact hz₂.2.ne'
      have hspec₁ := (dickeGadgetGraph_postSelectedState_support a b σ hb hab z₁ hz₁').2
      have hspec₂ := (dickeGadgetGraph_postSelectedState_support a b σ hb hab z₂ hz₂').2
      ext k
      refine Fin.addCases (fun i ↦ congr_fun hEq i) (fun j ↦ (hspec₁ j).trans (hspec₂ j).symm) k
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨Fin.append x (fun _ : Fin b ↦ false), ?_, funext (Fin.append_left x _)⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, dickeGadgetGraph_forall_weight_pos σ hb hab x hx.2⟩
  rw [hbij, QuantumInformation.card_bitWeight_eq]

/-- Exact scalar multiple identity for the post-selected state of
`dickeGadgetGraph (Fin a) (Fin b) σ`: equals
`(((a + b) / 2)! * √(a.choose k)) • (|D_k^a⟩ ⊗ |0⟩^{\otimes b})`. -/
theorem dickeGadgetGraph_postSelectedState_eq_smul_qubitTensor_dickeState
    {a b : ℕ} (σ : GadgetMode) (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    (dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState (gadgetVertexEquiv a b) =
      ((((((a + b) / 2)! : ℝ) *
          Real.sqrt (Nat.choose a (targetWeight a b σ) : ℝ)) : ℝ) : ℂ) •
        QuantumInformation.qubitTensor
          (QuantumInformation.dickeState a (targetWeight a b σ))
          (QuantumInformation.ket (fun _ : Fin b ↦ false)) := by
  ext z
  rw [ExperimentGraph.postSelectedState_apply, dickeGadgetGraph_multiplicity_eq_ite σ hb hab z,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    QuantumInformation.qubitTensor_dickeState_zero_apply]
  have hpos : Real.sqrt (Nat.choose a (targetWeight a b σ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (targetWeight_le hb σ)))).ne'
  split_ifs with hz
  · simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one,
      mul_one]
  · simp

/-- Main Dicke state generation theorem: the post-selected state of
`dickeGadgetGraph (Fin a) (Fin b) σ` is projectively proportional to
`|D_k^a⟩ ⊗ |0⟩^{\otimes b}` for `k = targetWeight a b σ`. -/
theorem dickeGadgetGraph_postSelectedState_areProportional {a b : ℕ} (σ : GadgetMode)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    QuantumInformation.AreProportional
      ((dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState (gadgetVertexEquiv a b))
      (QuantumInformation.qubitTensor
        (QuantumInformation.dickeState a (targetWeight a b σ))
        (QuantumInformation.ket (fun _ : Fin b ↦ false))) := by
  refine QuantumInformation.areProportional_of_pos_real ?_
    (dickeGadgetGraph_postSelectedState_eq_smul_qubitTensor_dickeState σ hb hab)
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (targetWeight_le hb σ))))

end MainTheorem

section CoincidenceCountTheorem

open scoped Nat

/-- Second expression for the coincidence count of `dickeGadgetGraph A B σ`: equals
`Nat.choose a (targetWeight a b σ) * ((a + b) / 2)!`. -/
theorem card_gadgetCoincidence_eq_choose_mul_factorial (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] (σ : GadgetMode) {a b : ℕ} (hA : Fintype.card A = a)
    (hB : Fintype.card B = b) (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    Fintype.card (dickeGadgetGraph A B σ).Coincidence =
      Nat.choose a (targetWeight a b σ) * ((a + b) / 2)! := by
  have hmod : a % 2 = b % 2 := hab
  have hdiv : Nat.choose a (targetWeight a b σ) * ((a + b) / 2)! = a ! / ((a - b) / 2)! := by
    have hch := Nat.choose_mul_factorial_mul_factorial (targetWeight_le hb σ)
    cases σ
    · rw [targetWeight_sink] at hch ⊢
      have hsub : a - (a - b) / 2 = (a + b) / 2 := by omega
      rw [hsub] at hch
      refine Nat.eq_div_of_mul_eq_left (Nat.factorial_pos _).ne' ?_
      calc
        a.choose ((a - b) / 2) * ((a + b) / 2)! * ((a - b) / 2)!
            = a.choose ((a - b) / 2) * ((a - b) / 2)! * ((a + b) / 2)! := by ring
        _ = a ! := hch
    · rw [targetWeight_source] at hch ⊢
      have hsub : a - (a + b) / 2 = (a - b) / 2 := by omega
      rw [hsub] at hch
      exact Nat.eq_div_of_mul_eq_left (Nat.factorial_pos _).ne' hch
  rw [card_gadgetCoincidence_eq_div A B σ hA hB hb hab, hdiv]

/-- The number of coincidences of `dickeGadgetGraph A B σ` is independent of the spectator coupling
mode `σ`. -/
theorem card_gadgetCoincidence_sink_eq_source (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] :
    Fintype.card (dickeGadgetGraph A B .sink).Coincidence =
      Fintype.card (dickeGadgetGraph A B .source).Coincidence :=
  Fintype.card_congr (gadgetCoincidenceModeEquiv A B .sink .source)

/-- Combined coincidence count theorem: for any `|A| = a`, `|B| = b` with `b ≤ a` and
`a ≡ b [MOD 2]`, the coincidence count equals `a ! / ((a - b) / 2)!`, equals
`Nat.choose a (targetWeight a b σ) * ((a + b) / 2)!`, and is independent of the choice of mode
`σ'`. -/
theorem card_gadgetCoincidence_eq_div_and_choose (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] (σ σ' : GadgetMode) {a b : ℕ} (hA : Fintype.card A = a)
    (hB : Fintype.card B = b) (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    Fintype.card (dickeGadgetGraph A B σ).Coincidence = a ! / ((a - b) / 2)! ∧
      Fintype.card (dickeGadgetGraph A B σ).Coincidence =
        Nat.choose a (targetWeight a b σ) * ((a + b) / 2)! ∧
      Fintype.card (dickeGadgetGraph A B σ).Coincidence =
        Fintype.card (dickeGadgetGraph A B σ').Coincidence :=
  ⟨card_gadgetCoincidence_eq_div A B σ hA hB hb hab,
    card_gadgetCoincidence_eq_choose_mul_factorial A B σ hA hB hb hab,
    Fintype.card_congr (gadgetCoincidenceModeEquiv A B σ σ')⟩

end CoincidenceCountTheorem

section DesignRuleAndOptimality

open scoped Nat

/-- Spectator count $b = |a - 2k|$ prescribed by the Dicke-state design rule for `a` signal
modes and excitation weight `k`. -/
@[expose]
def designSpectators (a k : ℕ) : ℕ :=
  if 2 * k ≤ a then a - 2 * k else 2 * k - a

/-- Definitional expansion of `designSpectators`. -/
theorem designSpectators_def (a k : ℕ) :
    designSpectators a k = if 2 * k ≤ a then a - 2 * k else 2 * k - a :=
  rfl

/-- Spectator coupling mode $\sigma$ prescribed by the Dicke-state design rule: `sink` when
`2 * k ≤ a` (including `k = a / 2` with zero spectators) and `source` when `a < 2 * k`. -/
@[expose]
def designMode (a k : ℕ) : GadgetMode :=
  if 2 * k ≤ a then .sink else .source

/-- Definitional expansion of `designMode`. -/
theorem designMode_def (a k : ℕ) :
    designMode a k = if 2 * k ≤ a then .sink else .source :=
  rfl

/-- Whenever `k ≤ a`, the prescribed spectator count `designSpectators a k` is at most `a`. -/
theorem designSpectators_le {a k : ℕ} (hk : k ≤ a) : designSpectators a k ≤ a := by
  dsimp only [designSpectators]
  split_ifs <;> omega

/-- Parity compatibility `a ≡ designSpectators a k [MOD 2]` holds for all `a, k : ℕ`. -/
theorem designSpectators_modEq (a k : ℕ) : a ≡ designSpectators a k [MOD 2] := by
  change a % 2 = designSpectators a k % 2
  dsimp only [designSpectators]
  split_ifs <;> omega

/-- Zero spectators are needed if and only if `2 * k = a`. -/
theorem designSpectators_eq_zero_iff (a k : ℕ) :
    designSpectators a k = 0 ↔ 2 * k = a := by
  dsimp only [designSpectators]
  split_ifs <;> omega

/-- Target excitation weight realized by `designSpectators a k` and `designMode a k` equals `k`
for all `a, k : ℕ`. -/
theorem targetWeight_design (a k : ℕ) :
    targetWeight a (designSpectators a k) (designMode a k) = k := by
  dsimp only [designSpectators, designMode]
  split_ifs <;> simp <;> omega

/-- Total number of optical paths `a + designSpectators a k` equals `2 * max k (a - k)`. -/
theorem add_designSpectators_eq (a k : ℕ) :
    a + designSpectators a k = 2 * max k (a - k) := by
  dsimp only [designSpectators]
  split_ifs <;> omega

/-- Half-difference `(a - designSpectators a k) / 2` equals `min k (a - k)`. -/
theorem sub_designSpectators_div_two_eq (a k : ℕ) :
    (a - designSpectators a k) / 2 = min k (a - k) := by
  dsimp only [designSpectators]
  split_ifs <;> omega

/-- Design rule for generating $|D_k^a\rangle \otimes |0\rangle^{\otimes b}$ for any `k ≤ a`:
setting `b := designSpectators a k` and `σ := designMode a k` produces a single-excitation
experiment graph on `n = 2 * max k (a - k)` paths and `a * (a - 1) + a * b` crystals whose
post-selected state is proportional to $|D_k^a\rangle \otimes |0\rangle^{\otimes b}$, with every
weight-`k` signal pattern appearing `(n / 2)!` times and `a ! / (min k (a - k))!` total
coincidences. -/
theorem designRule {a k : ℕ} (hk : k ≤ a) :
    let b := designSpectators a k
    let σ := designMode a k
    let G := dickeGadgetGraph (Fin a) (Fin b) σ
    b ≤ a ∧
      a ≡ b [MOD 2] ∧
      (b = 0 → σ = .sink) ∧
      (2 * k < a → σ = .sink) ∧
      (a < 2 * k → σ = .source) ∧
      V(G.graph).ncard = 2 * max k (a - k) ∧
      Fintype.card (GadgetEdge (Fin a) (Fin b)) = a * (a - 1) + a * b ∧
      targetWeight a b σ = k ∧
      (∀ x : Fin a → Bool, QuantumInformation.bitWeight x = k →
        G.multiplicity (gadgetVertexEquiv a b) (Fin.append x (fun _ : Fin b ↦ false)) =
          ((a + b) / 2)!) ∧
      QuantumInformation.AreProportional (G.postSelectedState (gadgetVertexEquiv a b))
        (QuantumInformation.qubitTensor (QuantumInformation.dickeState a k)
          (QuantumInformation.ket (fun _ : Fin b ↦ false))) ∧
      Fintype.card G.Coincidence = a ! / (min k (a - k))! := by
  intro b σ G
  have hb : b ≤ a := designSpectators_le hk
  have hab : a ≡ b [MOD 2] := designSpectators_modEq a k
  have hwt : targetWeight a b σ = k := targetWeight_design a k
  have hV : V(G.graph).ncard = 2 * max k (a - k) := by
    rw [card_gadgetVertex, Fintype.card_fin, Fintype.card_fin, add_designSpectators_eq a k]
  have hE : Fintype.card (GadgetEdge (Fin a) (Fin b)) = a * (a - 1) + a * b := by
    rw [card_gadgetEdge, Fintype.card_fin, Fintype.card_fin]
  have hmult : ∀ x : Fin a → Bool, QuantumInformation.bitWeight x = k →
      G.multiplicity (gadgetVertexEquiv a b) (Fin.append x (fun _ : Fin b ↦ false)) =
        ((a + b) / 2)! := fun x hx ↦
    dickeGadgetGraph_multiplicity_append_false σ hb hab x (hwt ▸ hx)
  have hprop : QuantumInformation.AreProportional (G.postSelectedState (gadgetVertexEquiv a b))
      (QuantumInformation.qubitTensor (QuantumInformation.dickeState a k)
        (QuantumInformation.ket (fun _ : Fin b ↦ false))) :=
    hwt ▸ dickeGadgetGraph_postSelectedState_areProportional σ hb hab
  have hcount : Fintype.card G.Coincidence = a ! / (min k (a - k))! := by
    rw [card_gadgetCoincidence_eq_div (Fin a) (Fin b) σ (Fintype.card_fin a) (Fintype.card_fin b)
      hb hab, sub_designSpectators_div_two_eq a k]
  refine ⟨hb, hab, fun hb0 ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_, hV, hE, hwt, hmult, hprop, hcount⟩
  · have heq : 2 * k = a := (designSpectators_eq_zero_iff a k).mp hb0
    simp [σ, designMode, heq]
  · simp [σ, designMode, hlt.le]
  · simp [σ, designMode, not_le.mpr hgt]

/-- Mode count above half filling: whenever `a ≤ 2 * k` and `k ≤ a`, the design rule uses
`n = 2 * k` optical paths (and selects `.source` whenever `a < 2 * k`). -/
theorem designRule_modeCount_ge_half {a k : ℕ} (ha2 : a ≤ 2 * k) (hk : k ≤ a) :
    a + designSpectators a k = 2 * k ∧ (a < 2 * k → designMode a k = .source) := by
  refine ⟨?_, fun hgt ↦ by simp [designMode, not_le.mpr hgt]⟩
  rw [add_designSpectators_eq a k, max_eq_left (by omega)]

/-- Optimality above half filling: whenever `a ≤ 2 * k` and `k ≤ a`, the total path count
`a + designSpectators a k = 2 * k` meets the single-excitation lower bound of any single-excitation
experiment graph admitting a coincidence whose registered bitstrings all have Hamming weight `k`.
-/
theorem designRule_modeOptimal_ge_half {V E : Type*} [Finite V] [Finite E]
    {a k n' : ℕ} (ha2 : a ≤ 2 * k) (hk : k ≤ a)
    {G : ExperimentGraph V E} (hsingle : G.IsSingleExcitation) (hne : Nonempty G.Coincidence)
    (eV : V(G.graph) ≃ Fin n')
    (hwt : ∀ M : G.Coincidence,
      (Finset.univ.filter fun i ↦ G.registeredWord eV M i = true).card = k) :
    a + designSpectators a k ≤ n' := by
  rw [(designRule_modeCount_ge_half ha2 hk).1]
  exact hsingle.two_mul_le_of_wordWeight_eq hne eV hwt

/-- Mode count strictly below half filling: whenever `2 * k < a`, the design rule selects `.sink`
and uses `n = 2 * (a - k)` optical paths, strictly exceeding `2 * k`. -/
theorem designRule_modeCount_lt_half {a k : ℕ} (hlt : 2 * k < a) :
    designMode a k = .sink ∧
      a + designSpectators a k = 2 * (a - k) ∧
      2 * k < a + designSpectators a k := by
  refine ⟨by simp [designMode, hlt.le], ?_, ?_⟩
  · rw [add_designSpectators_eq a k, max_eq_right (by omega)]
  · rw [add_designSpectators_eq a k, max_eq_right (by omega)]
    omega

end DesignRuleAndOptimality

end Papers.arxiv_2609_22564
