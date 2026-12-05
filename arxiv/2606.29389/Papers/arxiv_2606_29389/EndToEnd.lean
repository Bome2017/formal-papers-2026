module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Domunco, Andis Draguns, Philip Torr,
   Isaac Robinson, Christian Schroeder de Witt, "Exploring the Cryptographic Limits of
   Transformer Networks", arXiv:2606.29389, https://arxiv.org/abs/2606.29389. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29389.MerkleTree
public import Papers.arxiv_2606_29389.TransformerMapping

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# End-to-End Cryptographic Transformer Constructions and Joint Non-Vacuity Witnesses

This module connects the three cryptographic threshold-circuit families (Keccak sponge,
Merkle–Damgård, and Merkle Tree) with both Section 5 transformer mappings (No-Attention and
Tokens-as-Gates) and proves concrete, non-degenerate joint non-vacuity witnesses for all headline
theorems of *Exploring the Cryptographic Limits of Transformer Networks* (`arXiv:2606.29389`).

## Main results

- `Papers.arxiv_2606_29389.isUnitSigned_keccakSpongeCircuit`,
  `Papers.arxiv_2606_29389.isUnitSigned_mdKeccakCircuit`,
  `Papers.arxiv_2606_29389.isUnitSigned_mtKeccakCircuit`:
  every gate in all three cryptographic threshold circuits has integer weights in `{-1, 0, 1}`.
- `Papers.arxiv_2606_29389.keccakSponge_noAttention_transformer`,
  `Papers.arxiv_2606_29389.keccakSponge_tokensAsGates_transformer`:
  end-to-end No-Attention and Tokens-as-Gates transformers computing `keccakSponge`.
- `Papers.arxiv_2606_29389.mdKeccak_noAttention_transformer`,
  `Papers.arxiv_2606_29389.mdKeccak_tokensAsGates_transformer`:
  end-to-end No-Attention and Tokens-as-Gates transformers computing `mdIter` with toy Keccak.
- `Papers.arxiv_2606_29389.mtKeccak_noAttention_transformer`,
  `Papers.arxiv_2606_29389.mtKeccak_tokensAsGates_transformer`:
  end-to-end No-Attention and Tokens-as-Gates transformers computing `merkleTreeEval` /
  `merkleIntervalHash` with toy Keccak.
- `Papers.arxiv_2606_29389.md_vs_mt_transformer_tradeoff`:
  Section 6 transformer depth vs. No-Attention embedding dimension trade-off between MD and MT.
- `Papers.arxiv_2606_29389.witness_keccakSponge_endToEnd`,
  `Papers.arxiv_2606_29389.witness_mdKeccak_endToEnd`,
  `Papers.arxiv_2606_29389.witness_mtKeccak_endToEnd`,
  `Papers.arxiv_2606_29389.witness_tokensAsGates_nontrivial`,
  `Papers.arxiv_2606_29389.witness_softmax_saturatedAttention`:
  concrete, non-degenerate joint non-vacuity witnesses across all headline theorems and structures.
-/

public section

namespace Papers.arxiv_2606_29389

open Cslib LayeredThresholdCircuit

/-! ### 1. `IsUnitSigned` Closure Lemmas and Proofs for Keccak, MD, and MT Circuits -/

/-- Rewiring a unit-signed gate along a map that is injective on the gate's nonzero-weight support
preserves `IsUnitSigned`. -/
theorem IntThresholdGate.IsUnitSigned.rewire_of_injOn {m n : ℕ} {g : IntThresholdGate m}
    (hg : g.IsUnitSigned) (f : Fin m → Fin n)
    (hinj : ∀ a b : Fin m, g.weights a ≠ 0 → g.weights b ≠ 0 → f a = f b → a = b) :
    (g.rewire f).IsUnitSigned := by
  intro i
  rw [IntThresholdGate.weights_rewire]
  by_cases hex : ∃ a : Fin m, f a = i ∧ g.weights a ≠ 0
  · obtain ⟨a, hfa, hwa⟩ := hex
    rw [Finset.sum_eq_single a]
    · exact hg a
    · intro x hx hne
      by_contra hwx
      exact hne (hinj x a hwx hwa ((Finset.mem_filter.1 hx).2.trans hfa.symm))
    · intro hmem
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, hfa⟩) hmem
  · rw [Finset.sum_eq_zero]
    · exact Or.inr (Or.inl rfl)
    · intro x hx
      by_contra hwx
      exact hex ⟨x, (Finset.mem_filter.1 hx).2, hwx⟩

/-- Rewiring a unit-signed gate along an injective map preserves `IsUnitSigned`. -/
theorem IntThresholdGate.IsUnitSigned.rewire {m n : ℕ} {g : IntThresholdGate m}
    (hg : g.IsUnitSigned) {f : Fin m → Fin n} (hf : Function.Injective f) :
    (g.rewire f).IsUnitSigned :=
  hg.rewire_of_injOn f fun _ _ _ _ h ↦ hf h

private theorem isUnitSigned_const (m : ℕ) (b : Bool) :
    (IntThresholdGate.const m b).IsUnitSigned := by
  intro i
  exact Or.inr (Or.inl rfl)

private theorem isUnitSigned_copy {m : ℕ} (k : Fin m) :
    (IntThresholdGate.copy k).IsUnitSigned := by
  intro i
  rw [IntThresholdGate.weights_copy]
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

private theorem isUnitSigned_notWire {m : ℕ} (k : Fin m) :
    (IntThresholdGate.notWire k).IsUnitSigned := by
  intro i
  rw [IntThresholdGate.weights_notWire]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private theorem isUnitSigned_xorConst {m : ℕ} (k : Fin m) (c : Bool) :
    (IntThresholdGate.xorConst k c).IsUnitSigned := by
  cases c
  · exact isUnitSigned_copy k
  · exact isUnitSigned_notWire k

private theorem isUnitSigned_inhib {m : ℕ} (k₁ k₂ : Fin m) (hne : k₁ ≠ k₂) :
    (IntThresholdGate.inhib k₁ k₂).IsUnitSigned := by
  intro i
  rw [IntThresholdGate.weights_inhib]
  by_cases h1 : i = k₁
  · subst h1
    simp [hne]
  · by_cases h2 : i = k₂
    · subst h2
      simp [hne.symm]
    · simp [h1, h2]

private theorem isUnitSigned_ofCountThreshold (m k : ℕ) :
    (IntThresholdGate.ofCountThreshold m k).IsUnitSigned := by
  intro i
  exact Or.inr (Or.inr rfl)

private theorem isUnitSigned_idLayer (m : ℕ) :
    (ThresholdLayer.idLayer m).IsUnitSigned :=
  fun i ↦ isUnitSigned_copy i

private theorem isUnitSigned_single {n m : ℕ} {L : ThresholdLayer n m} (hL : L.IsUnitSigned) :
    (LayeredThresholdCircuit.single L).IsUnitSigned :=
  ⟨hL, trivial⟩

private theorem isUnitSigned_rewireInput {n n' m : ℕ} {f : Fin n → Fin n'}
    (hf : Function.Injective f) {c : LayeredThresholdCircuit n m} (hc : c.IsUnitSigned)
    (hd : 0 < c.depth) :
    (c.rewireInput f hd).IsUnitSigned := by
  cases c with
  | nil _ => exact absurd hd (Nat.lt_irrefl 0)
  | cons L rest =>
    exact ⟨fun j ↦ (hc.1 j).rewire hf, hc.2⟩

private theorem isUnitSigned_carry_rewireInput {n k n' m : ℕ}
    {c : LayeredThresholdCircuit n m} (hc : c.IsUnitSigned) (hd : 0 < c.depth)
    {f : Fin (n + k) → Fin n'}
    (hfinj : ∀ a b : Fin (n + k), a.val < n → b.val < n → f a = f b → a = b) :
    ((c.carry k).rewireInput f (by simpa using hd)).IsUnitSigned := by
  cases c with
  | nil _ => exact absurd hd (Nat.lt_irrefl 0)
  | cons L rest =>
    refine ⟨?_, hc.2.carry k⟩
    intro j
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · rw [ThresholdLayer.gates_rewire, ThresholdLayer.gates_carry_left]
      have hga : ((L.gates a).rewire (Fin.castAdd k)).IsUnitSigned :=
        (hc.1 a).rewire fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      refine hga.rewire_of_injOn f fun u v hu hv hfv ↦ ?_
      have hlt : ∀ w : Fin (n + k), ((L.gates a).rewire (Fin.castAdd k)).weights w ≠ 0 →
          w.val < n := by
        intro w hw
        by_contra hge
        apply hw
        rw [IntThresholdGate.weights_rewire]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have heq := congrArg Fin.val (Finset.mem_filter.1 hx).2
        dsimp at heq
        omega
      exact hfinj u v (hlt u hu) (hlt v hv) hfv
    · rw [ThresholdLayer.gates_rewire, ThresholdLayer.gates_carry_right]
      refine (isUnitSigned_copy (Fin.natAdd n b)).rewire_of_injOn f fun u v hu hv _ ↦ ?_
      rw [IntThresholdGate.weights_copy] at hu hv
      have hu' : u = Fin.natAdd n b := by by_contra h; simp [h] at hu
      have hv' : v = Fin.natAdd n b := by by_contra h; simp [h] at hv
      exact hu'.trans hv'.symm

private theorem isUnitSigned_replicateParallel (k : ℕ) {n m : ℕ}
    {c : LayeredThresholdCircuit n m} (hc : c.IsUnitSigned) :
    (c.replicateParallel k).IsUnitSigned := by
  induction c with
  | nil _ => trivial
  | @cons n₀ mid₀ m₀ L rest ih =>
    refine ⟨?_, ih hc.2⟩
    intro idx
    have hmid_pos : 0 < mid₀ := by
      by_contra h0
      have hm0 : mid₀ = 0 := by omega
      have hidx : idx.val < k * mid₀ := idx.isLt
      have hzero : k * mid₀ = 0 := by rw [hm0]; simp
      omega
    obtain ⟨f, hf, hgate⟩ := ThresholdLayer.gates_replicate k L idx hmid_pos
    rw [hgate]
    exact (hc.1 ⟨idx.val % mid₀, Nat.mod_lt _ hmid_pos⟩).rewire hf

private theorem isUnitSigned_truncateOutputLayer {n m m' : ℕ} (f : Fin m' → Fin m)
    {c : LayeredThresholdCircuit n m} (hc : c.IsUnitSigned) (hd : 0 < c.depth) :
    (truncateOutputLayer f c hd).IsUnitSigned := by
  induction c with
  | nil _ => exact absurd hd (Nat.lt_irrefl 0)
  | cons L rest ih =>
    cases rest with
    | nil _ => exact ⟨fun j ↦ hc.1 (f j), trivial⟩
    | cons L' rest' => exact ⟨hc.1, ih f hc.2 (by simp)⟩

private theorem isUnitSigned_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    {c : LayeredThresholdCircuit n₁ m} (hc : c.IsUnitSigned) :
    (h ▸ c).IsUnitSigned := by
  subst h; exact hc

private theorem isUnitSigned_eqRec_out {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    {c : LayeredThresholdCircuit n m₁} (hc : c.IsUnitSigned) :
    (h ▸ c).IsUnitSigned := by
  subst h; exact hc

/-- Every gate in `vecXorCircuit r` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_vecXorCircuit (r : ℕ) : (vecXorCircuit r).IsUnitSigned := by
  refine ⟨?_, ?_, trivial⟩
  · intro idx j
    dsimp only
    split_ifs with h1 h2
    · exfalso
      have hv := congrArg Fin.val (h1.symm.trans h2)
      dsimp at hv
      omega
    · decide
    · decide
    · decide
  · intro i
    exact isUnitSigned_inhib _ _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)

/-- Every gate in `thetaCircuit l` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_thetaCircuit (l : ℕ) : (thetaCircuit l).IsUnitSigned := by
  refine ⟨?_, ?_, trivial⟩
  · intro idx
    exact (isUnitSigned_ofCountThreshold 11 _).rewire (thetaInputs_injective l _ _ _)
  · intro i
    have hg : (⟨fun j : Fin 11 ↦ if j.val % 2 = 0 then (1 : ℤ) else -1, 1⟩ :
        IntThresholdGate 11).IsUnitSigned := by
      intro j
      dsimp only
      split_ifs
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    exact hg.rewire fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

/-- Every gate in `chiCircuit l` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_chiCircuit (l : ℕ) : (chiCircuit l).IsUnitSigned := by
  refine ⟨?_, isUnitSigned_vecXorCircuit _⟩
  intro j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · simp only [Fin.addCases_left]
    exact isUnitSigned_copy a
  · simp only [Fin.addCases_right]
    refine isUnitSigned_inhib _ _ fun heq ↦ ?_
    have hx := (keccakFlatIdx_injective l heq).1
    have hxv := congrArg Fin.val hx
    dsimp at hxv
    omega

/-- Every gate in `iotaCircuit l ir` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_iotaCircuit (l ir : ℕ) : (iotaCircuit l ir).IsUnitSigned :=
  isUnitSigned_single fun i ↦ isUnitSigned_xorConst i (keccakRCBit l ir i)

private theorem keccakRhoSource_injective (l : ℕ) : Function.Injective (keccakRhoSource l) := by
  intro i₁ i₂ h
  obtain ⟨hx, hy, hz⟩ := keccakFlatIdx_injective l h
  have hzv := congrArg Fin.val hz
  dsimp only at hzv
  have hw : 0 < 2 ^ l := Nat.pow_pos (by decide)
  have hoff : keccakRhoOffset (keccakFlatX l i₁) (keccakFlatY l i₁) % 2 ^ l =
      keccakRhoOffset (keccakFlatX l i₂) (keccakFlatY l i₂) % 2 ^ l := by rw [hx, hy]
  set off := keccakRhoOffset (keccakFlatX l i₂) (keccakFlatY l i₂) % 2 ^ l
  have hoff_lt : off < 2 ^ l := Nat.mod_lt _ hw
  rw [hoff] at hzv
  have hz1 : (keccakFlatZ l i₁).val < 2 ^ l := (keccakFlatZ l i₁).isLt
  have hz2 : (keccakFlatZ l i₂).val < 2 ^ l := (keccakFlatZ l i₂).isLt
  have hzeq : (keccakFlatZ l i₁).val = (keccakFlatZ l i₂).val := by
    have h1 : ((keccakFlatZ l i₁).val + 2 ^ l - off) % 2 ^ l =
        if off ≤ (keccakFlatZ l i₁).val then (keccakFlatZ l i₁).val - off
        else (keccakFlatZ l i₁).val + 2 ^ l - off := by
      split_ifs with hle
      · have heq : (keccakFlatZ l i₁).val + 2 ^ l - off =
            ((keccakFlatZ l i₁).val - off) + 2 ^ l := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : ((keccakFlatZ l i₂).val + 2 ^ l - off) % 2 ^ l =
        if off ≤ (keccakFlatZ l i₂).val then (keccakFlatZ l i₂).val - off
        else (keccakFlatZ l i₂).val + 2 ^ l - off := by
      split_ifs with hle
      · have heq : (keccakFlatZ l i₂).val + 2 ^ l - off =
            ((keccakFlatZ l i₂).val - off) + 2 ^ l := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hzv
    split_ifs at hzv <;> omega
  rw [← keccakFlatIdx_flat l i₁, ← keccakFlatIdx_flat l i₂, hx, hy, Fin.ext hzeq]

private theorem keccakPiSource_injective (l : ℕ) : Function.Injective (keccakPiSource l) := by
  intro i₁ i₂ h
  obtain ⟨hx', hy', hz⟩ := keccakFlatIdx_injective l h
  have hx : keccakFlatX l i₁ = keccakFlatX l i₂ := hy'
  have hxv := congrArg Fin.val hx'
  dsimp only at hxv
  rw [hx] at hxv
  have hy1 := (keccakFlatY l i₁).isLt
  have hy2 := (keccakFlatY l i₂).isLt
  have hyeq : (keccakFlatY l i₁).val = (keccakFlatY l i₂).val := by omega
  rw [← keccakFlatIdx_flat l i₁, ← keccakFlatIdx_flat l i₂, hx, Fin.ext hyeq, hz]

private theorem keccakRhoPiSource_injective (l : ℕ) : Function.Injective (keccakRhoPiSource l) :=
  (keccakRhoSource_injective l).comp (keccakPiSource_injective l)

/-- Every gate in `keccakRoundCircuit l ir` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_keccakRoundCircuit (l ir : ℕ) : (keccakRoundCircuit l ir).IsUnitSigned :=
  (isUnitSigned_thetaCircuit l).append
    ((isUnitSigned_rewireInput (keccakRhoPiSource_injective l) (isUnitSigned_chiCircuit l)
      (by simp)).append (isUnitSigned_iotaCircuit l ir))

/-- Every gate in `keccakFCircuit l nRounds` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_keccakFCircuit (l nRounds : ℕ) : (keccakFCircuit l nRounds).IsUnitSigned := by
  induction nRounds with
  | zero => trivial
  | succ n ih => exact ih.append (isUnitSigned_keccakRoundCircuit l n)

private theorem isUnitSigned_keccakInitLayer (l r : ℕ) : (keccakInitLayer l r).IsUnitSigned := by
  intro i
  rw [gates_keccakInitLayer]
  split_ifs
  · exact isUnitSigned_copy _
  · exact isUnitSigned_const _ _

private theorem isUnitSigned_keccakZeroInitLayer (l p : ℕ) :
    (keccakZeroInitLayer l p).IsUnitSigned := by
  intro j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · rw [gates_keccakZeroInitLayer_left]; exact isUnitSigned_const _ _
  · rw [gates_keccakZeroInitLayer_right]; exact isUnitSigned_copy b

private theorem isUnitSigned_keccakOutputLayer (l r : ℕ) (hr : r ≤ keccakStateBits l) :
    (keccakOutputLayer l r hr).IsUnitSigned :=
  fun _ ↦ isUnitSigned_copy _

private theorem isUnitSigned_absorbBlockXorCircuit (l r rem : ℕ) (hr : r ≤ keccakStateBits l) :
    (absorbBlockXorCircuit l r rem hr).IsUnitSigned := by
  rw [absorbBlockXorCircuit_eq]
  exact isUnitSigned_eqRec_out _ (isUnitSigned_rewireInput (absorbBlockInMap_injective l r rem hr)
    ((isUnitSigned_vecXorCircuit r).carry _) (by simp))

private theorem isUnitSigned_keccakAbsorbLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (nBlocks : ℕ) : (keccakAbsorbLoop l r nRounds hr nBlocks).IsUnitSigned := by
  induction nBlocks with
  | zero => rw [keccakAbsorbLoop_zero]; exact isUnitSigned_eqRec_in _ trivial
  | succ k ih =>
    rw [keccakAbsorbLoop_succ]
    exact (isUnitSigned_eqRec_in _ ((isUnitSigned_absorbBlockXorCircuit l r (k * r) hr).append
      ((isUnitSigned_keccakFCircuit l nRounds).carry (k * r)))).append ih

private theorem isUnitSigned_squeezeStepCircuit (l r nRounds t : ℕ)
    (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    (squeezeStepCircuit l r nRounds t hr hn).IsUnitSigned := by
  rw [squeezeStepCircuit_eq]
  exact isUnitSigned_carry_rewireInput (isUnitSigned_keccakFCircuit l nRounds) (by simp; omega)
    (squeezeStepInMap_injOn_state l r t hr)

private theorem isUnitSigned_keccakSqueezeLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) (s : ℕ) : (keccakSqueezeLoop l r nRounds hr hn s).IsUnitSigned := by
  induction s with
  | zero => exact isUnitSigned_eqRec_out _ trivial
  | succ s ih => exact ih.append (isUnitSigned_squeezeStepCircuit l r nRounds s hr hn)

private theorem isUnitSigned_keccakSpongeOutputLayer (l r outSize : ℕ) (hr0 : 0 < r)
    (hr : r ≤ keccakStateBits l) : (keccakSpongeOutputLayer l r outSize hr0 hr).IsUnitSigned := by
  intro idx
  obtain ⟨k, hk⟩ := gates_keccakSpongeOutputLayer l r outSize hr0 hr idx
  rw [hk]
  exact isUnitSigned_copy k

/-- Every gate in `keccakSpongeCircuit` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_keccakSpongeCircuit (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).IsUnitSigned :=
  ⟨isUnitSigned_keccakZeroInitLayer l (nBlocks * r),
    (isUnitSigned_keccakAbsorbLoop l r nRounds hr nBlocks).append
      ((isUnitSigned_keccakSqueezeLoop l r nRounds hr hn (squeezeSteps r outSize)).append
        (isUnitSigned_single (isUnitSigned_keccakSpongeOutputLayer l r outSize hr0 hr)))⟩

/-- Every gate in `mdKeccakCompressionCircuit` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_mdKeccakCompressionCircuit (l nSize nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) :
    (mdKeccakCompressionCircuit l nSize nRounds hnSize).IsUnitSigned :=
  isUnitSigned_truncateOutputLayer _
    ((isUnitSigned_vecXorCircuit nSize).append
      (show (LayeredThresholdCircuit.cons (keccakInitLayer l nSize)
          (keccakFCircuit l nRounds)).IsUnitSigned from
        ⟨isUnitSigned_keccakInitLayer l nSize, isUnitSigned_keccakFCircuit l nRounds⟩))
    (by simp)

/-- Every gate in `mdCircuit comp nBlocks` is unit-signed whenever `comp` is. -/
theorem isUnitSigned_mdCircuit {cSize bSize : ℕ}
    {comp : LayeredThresholdCircuit (cSize + bSize) cSize} (hc : comp.IsUnitSigned)
    (nBlocks : ℕ) : (mdCircuit comp nBlocks).IsUnitSigned := by
  have hloop : ∀ k, (mdLoop comp k).IsUnitSigned := by
    intro k
    induction k with
    | zero => exact isUnitSigned_eqRec_in _ trivial
    | succ k ih => exact (isUnitSigned_eqRec_in _ (hc.carry (k * bSize))).append ih
  refine ⟨?_, (hloop nBlocks).append (isUnitSigned_single (isUnitSigned_idLayer cSize))⟩
  intro j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · rw [gates_mdInitLayer_left]; exact isUnitSigned_const _ _
  · rw [gates_mdInitLayer_right]; exact isUnitSigned_copy b

/-- Every gate in `mdKeccakCircuit` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_mdKeccakCircuit (l nSize nBlocks nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) :
    (mdKeccakCircuit l nSize nBlocks nRounds hnSize).IsUnitSigned :=
  isUnitSigned_mdCircuit (isUnitSigned_mdKeccakCompressionCircuit l nSize nRounds hnSize) nBlocks

/-- Every gate in `mtKeccakLeafCircuit` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_mtKeccakLeafCircuit (l bSize dSize nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) :
    (mtKeccakLeafCircuit l bSize dSize nRounds hdSize).IsUnitSigned :=
  isUnitSigned_truncateOutputLayer _
    (show (LayeredThresholdCircuit.cons (keccakInitLayer l bSize)
        (keccakFCircuit l nRounds)).IsUnitSigned from
      ⟨isUnitSigned_keccakInitLayer l bSize, isUnitSigned_keccakFCircuit l nRounds⟩)
    (by simp)

/-- Every gate in `merkleTreeCircuit` is unit-signed whenever `leafComp` and `nodeComp` are. -/
theorem isUnitSigned_merkleTreeCircuit {bSize dSize : ℕ}
    {leafComp : LayeredThresholdCircuit bSize dSize}
    {nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize}
    (hl : leafComp.IsUnitSigned) (hn : nodeComp.IsUnitSigned) (k : ℕ) :
    (merkleTreeCircuit leafComp nodeComp k).IsUnitSigned := by
  have hred : ∀ j, (merkleReduceCircuit nodeComp j).IsUnitSigned := by
    intro j
    induction j with
    | zero => exact isUnitSigned_eqRec_in _ trivial
    | succ j ih =>
      exact (isUnitSigned_eqRec_in _ (isUnitSigned_replicateParallel (2 ^ j) hn)).append ih
  exact ((isUnitSigned_replicateParallel (2 ^ k) hl).append (hred k)).append
    (isUnitSigned_single (isUnitSigned_idLayer dSize))

/-- Every gate in `mtKeccakCircuit` has weights in `{-1, 0, 1}`. -/
theorem isUnitSigned_mtKeccakCircuit (l bSize dSize k nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) :
    (mtKeccakCircuit l bSize dSize k nRounds hdSize).IsUnitSigned :=
  isUnitSigned_merkleTreeCircuit
    (isUnitSigned_mtKeccakLeafCircuit l bSize dSize nRounds hdSize)
    (isUnitSigned_mdKeccakCompressionCircuit l dSize nRounds hdSize) k

/-! ### 2. End-to-End Transformer Theorems for Keccak, MD, and MT (Sections 5 & 6) -/

/-- **End-to-End Keccak Sponge (No-Attention Transformer, Sections 4.1.4 & 5.1)**:
for any embedding dimension `d` at least the circuit width, a single-token (`T = 1`) no-attention
transformer of exact depth `2 + nBlocks * (2 + 6 * nRounds) + 6 * ⌈(outSize - r) / r⌉ * nRounds`
computes `keccakSponge` identically. -/
theorem keccakSponge_noAttention_transformer (l r nBlocks nRounds outSize d : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds)
    (hd : (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).width ≤ d) :
    ∃ (tr : NoAttentionTransformer d) (hm : outSize ≤ d),
      tr.length = 2 + nBlocks * (2 + 6 * nRounds) + 6 * squeezeSteps r outSize * nRounds ∧
      ∀ blocks : Fin nBlocks → BitString r,
        extractBits hm (NoAttentionTransformer.eval tr (embedBits (flattenBlocks blocks))) =
          keccakSponge l r nBlocks nRounds outSize hr0 hr blocks := by
  let c := keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn
  have hw := width_keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hb hn
  have hpr : r ≤ nBlocks * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ nBlocks * r := Nat.mul_le_mul_right r hb
  have hin : nBlocks * r ≤ c.width := by
    change nBlocks * r ≤ (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).width
    rw [hw]
    split_ifs <;> omega
  have hout : outSize ≤ c.width := by
    change outSize ≤ (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).width
    have hbound := le_mul_squeezeSteps_succ hr0 outSize
    have hmul : r * (squeezeSteps r outSize + 1) = r * squeezeSteps r outSize + r := by ring
    rw [hw]
    split_ifs <;> omega
  refine ⟨noAttentionOfCircuit d c, le_trans hout hd, ?_, ?_⟩
  · rw [length_noAttentionOfCircuit, depth_keccakSpongeCircuit]
  · intro blocks
    rw [extractBits_noAttentionOfCircuit c hin hd (le_trans hout hd)]
    exact eval_keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn blocks

/-- **End-to-End Keccak Sponge (Tokens-as-Gates Transformer, Sections 4.1.4 & 5.2)**:
there exists a constant-FFN-width `Tokens-as-Gates` encoder stack of exact depth
`2 * (2 + nBlocks * (2 + 6 * nRounds) + 6 * ⌈(outSize - r) / r⌉ * nRounds)`
(`≤ 20 * (nBlocks + ⌈(outSize - r) / r⌉) * nRounds`) computing `keccakSponge` identically. -/
theorem keccakSponge_tokensAsGates_transformer (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds) :
    let D := 2 + nBlocks * (2 + 6 * nRounds) + 6 * squeezeSteps r outSize * nRounds
    ∃ (T : ℕ) (C : CountNotLayeredCircuit T) (inIdx : Fin (nBlocks * r) → Fin T)
      (outIdx : Fin outSize → Fin T),
      C.depth = 2 * D ∧
      C.depth ≤ 20 * ((nBlocks + squeezeSteps r outSize) * nRounds) ∧
      Function.Injective inIdx ∧
      (∀ j, C.layer (outIdx j) = 2 * D) ∧
      ∀ (blocks : Fin nBlocks → BitString r),
        let init0 : Fin T → Bool := fun t ↦
          if h : ∃ i, inIdx i = t then flattenBlocks blocks h.choose else false
        ∀ j : Fin outSize,
          ((tokensNotEncoderBlock C.pred)^[2 * D] (initNotTokens C init0) (outIdx j))
            ⟨T, by omega⟩ =
            ((keccakSponge l r nBlocks nRounds outSize hr0 hr blocks j).toNat : ℝ) := by
  let c := keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn
  obtain ⟨T, C, inIdx, outIdx, hdepth, hinj, _, _, hlout, heval⟩ :=
    exists_tokensAsGatesNot_of_unitSigned c
      (isUnitSigned_keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn)
  have hcdepth : c.depth =
      2 + nBlocks * (2 + 6 * nRounds) + 6 * squeezeSteps r outSize * nRounds :=
    depth_keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn
  have hbound : c.depth ≤ 10 * ((nBlocks + squeezeSteps r outSize) * nRounds) :=
    keccakSpongeCircuit_depth_bound_joint l r nBlocks nRounds outSize hr0 hr hb hn
  refine ⟨T, C, inIdx, outIdx, by rw [hdepth, hcdepth], by omega, hinj,
    by rw [← hcdepth]; exact hlout, ?_⟩
  intro blocks init0 j
  rw [← hcdepth, heval (flattenBlocks blocks) j, eval_keccakSpongeCircuit]

/-- **End-to-End Merkle–Damgård (No-Attention Transformer, Sections 4.2 & 5.1)**:
for any embedding dimension `d ≥ 11 * 25 * 2^l + (nBlocks - 1) * nSize`, a single-token (`T = 1`)
no-attention transformer of exact depth `1 + (3 + 6 * nRounds) * nBlocks + 1` computes `mdIter`
with the toy Keccak compression function identically. -/
theorem mdKeccak_noAttention_transformer (l nSize nBlocks nRounds d : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds)
    (hd : 11 * keccakStateBits l + (nBlocks - 1) * nSize ≤ d) :
    ∃ (tr : NoAttentionTransformer d) (hm : nSize ≤ d),
      tr.length = 1 + (3 + 6 * nRounds) * nBlocks + 1 ∧
      ∀ blocks : Fin nBlocks → BitString nSize,
        extractBits hm (NoAttentionTransformer.eval tr (embedBits (flattenBlocks blocks))) =
          mdIter (mdKeccakCompressionCircuit l nSize nRounds hnSize).eval
            (List.ofFn blocks) := by
  let c := mdKeccakCircuit l nSize nBlocks nRounds hnSize
  have hw : c.width = 11 * keccakStateBits l + (nBlocks - 1) * nSize :=
    width_mdKeccakCircuit l nSize nBlocks nRounds hnSize hb hn
  have hblk : nBlocks * nSize = nSize + (nBlocks - 1) * nSize := by
    cases nBlocks with
    | zero => omega
    | succ k => simp [Nat.add_mul, Nat.add_comm]
  have hin : nBlocks * nSize ≤ c.width := by rw [hw, hblk]; omega
  have hout : nSize ≤ d := by omega
  refine ⟨noAttentionOfCircuit d c, hout, ?_, ?_⟩
  · rw [length_noAttentionOfCircuit, depth_mdKeccakCircuit]
  · intro blocks
    rw [extractBits_noAttentionOfCircuit c hin (by rw [hw]; exact hd) hout]
    exact eval_mdCircuit _ nBlocks blocks

/-- **End-to-End Merkle–Damgård (Tokens-as-Gates Transformer, Sections 4.2 & 5.2)**:
there exists a constant-FFN-width `Tokens-as-Gates` encoder stack of exact depth
`2 * (1 + (3 + 6 * nRounds) * nBlocks + 1)` computing `mdIter` with toy Keccak identically. -/
theorem mdKeccak_tokensAsGates_transformer (l nSize nBlocks nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) :
    let D := 1 + (3 + 6 * nRounds) * nBlocks + 1
    ∃ (T : ℕ) (C : CountNotLayeredCircuit T) (inIdx : Fin (nBlocks * nSize) → Fin T)
      (outIdx : Fin nSize → Fin T),
      C.depth = 2 * D ∧
      Function.Injective inIdx ∧
      (∀ j, C.layer (outIdx j) = 2 * D) ∧
      ∀ (blocks : Fin nBlocks → BitString nSize),
        let init0 : Fin T → Bool := fun t ↦
          if h : ∃ i, inIdx i = t then flattenBlocks blocks h.choose else false
        ∀ j : Fin nSize,
          ((tokensNotEncoderBlock C.pred)^[2 * D] (initNotTokens C init0) (outIdx j))
            ⟨T, by omega⟩ =
            ((mdIter (mdKeccakCompressionCircuit l nSize nRounds hnSize).eval
              (List.ofFn blocks) j).toNat : ℝ) := by
  let c := mdKeccakCircuit l nSize nBlocks nRounds hnSize
  obtain ⟨T, C, inIdx, outIdx, hdepth, hinj, _, _, hlout, heval⟩ :=
    exists_tokensAsGatesNot_of_unitSigned c
      (isUnitSigned_mdKeccakCircuit l nSize nBlocks nRounds hnSize)
  have hcdepth : c.depth = 1 + (3 + 6 * nRounds) * nBlocks + 1 :=
    depth_mdKeccakCircuit l nSize nBlocks nRounds hnSize
  refine ⟨T, C, inIdx, outIdx, by rw [hdepth, hcdepth], hinj, by rw [← hcdepth]; exact hlout, ?_⟩
  intro blocks init0 j
  rw [← hcdepth, heval (flattenBlocks blocks) j]
  congr 1; congr 1
  exact congrFun (eval_mdCircuit (mdKeccakCompressionCircuit l nSize nRounds hnSize) nBlocks blocks)
    j

/-- **End-to-End Merkle Tree (No-Attention Transformer, Sections 4.3 & 5.1)**:
for any embedding dimension `d ≥ 2 ^ k * (11 * 25 * 2^l)` (with `bSize ≤ 11 * 25 * 2^l`), a
single-token (`T = 1`) no-attention transformer of exact depth
`k * (3 + 6 * nRounds) + 2 + 6 * nRounds` computes `merkleTreeEval` identically. -/
theorem mtKeccak_noAttention_transformer (l bSize dSize k nRounds d : ℕ)
    (hbSize : bSize ≤ 11 * keccakStateBits l) (hdSize : dSize ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) (hd : 2 ^ k * (11 * keccakStateBits l) ≤ d) :
    ∃ (tr : NoAttentionTransformer d) (hm : dSize ≤ d),
      tr.length = k * (3 + 6 * nRounds) + 2 + 6 * nRounds ∧
      ∀ blocks : Fin (2 ^ k) → BitString bSize,
        extractBits hm (NoAttentionTransformer.eval tr (embedBits (flattenBlocks blocks))) =
          merkleTreeEval
            (mtKeccakLeafCircuit l bSize dSize nRounds hdSize).eval
            (mdKeccakCompressionCircuit l dSize nRounds hdSize).eval
            k blocks := by
  let c := mtKeccakCircuit l bSize dSize k nRounds hdSize
  have hw : c.width = 2 ^ k * (11 * keccakStateBits l) :=
    width_mtKeccakCircuit l bSize dSize k nRounds hdSize hn
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hin : 2 ^ k * bSize ≤ c.width := by
    rw [hw]
    exact Nat.mul_le_mul_left _ hbSize
  have hout : dSize ≤ d :=
    le_trans (le_trans (by omega : dSize ≤ 11 * keccakStateBits l)
      (Nat.le_mul_of_pos_left _ hpow)) hd
  refine ⟨noAttentionOfCircuit d c, hout, ?_, ?_⟩
  · rw [length_noAttentionOfCircuit, depth_mtKeccakCircuit]
  · intro blocks
    rw [extractBits_noAttentionOfCircuit c hin (by rw [hw]; exact hd) hout]
    exact eval_merkleTreeCircuit _ _ k blocks

/-- **End-to-End Merkle Tree (Tokens-as-Gates Transformer, Sections 4.3 & 5.2)**:
there exists a constant-FFN-width `Tokens-as-Gates` encoder stack of exact depth
`2 * (k * (3 + 6 * nRounds) + 2 + 6 * nRounds)` computing `merkleTreeEval` identically. -/
theorem mtKeccak_tokensAsGates_transformer (l bSize dSize k nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) :
    let D := k * (3 + 6 * nRounds) + 2 + 6 * nRounds
    ∃ (T : ℕ) (C : CountNotLayeredCircuit T) (inIdx : Fin (2 ^ k * bSize) → Fin T)
      (outIdx : Fin dSize → Fin T),
      C.depth = 2 * D ∧
      Function.Injective inIdx ∧
      (∀ j, C.layer (outIdx j) = 2 * D) ∧
      ∀ (blocks : Fin (2 ^ k) → BitString bSize),
        let init0 : Fin T → Bool := fun t ↦
          if h : ∃ i, inIdx i = t then flattenBlocks blocks h.choose else false
        ∀ j : Fin dSize,
          ((tokensNotEncoderBlock C.pred)^[2 * D] (initNotTokens C init0) (outIdx j))
            ⟨T, by omega⟩ =
            ((merkleTreeEval
              (mtKeccakLeafCircuit l bSize dSize nRounds hdSize).eval
              (mdKeccakCompressionCircuit l dSize nRounds hdSize).eval
              k blocks j).toNat : ℝ) := by
  let c := mtKeccakCircuit l bSize dSize k nRounds hdSize
  obtain ⟨T, C, inIdx, outIdx, hdepth, hinj, _, _, hlout, heval⟩ :=
    exists_tokensAsGatesNot_of_unitSigned c
      (isUnitSigned_mtKeccakCircuit l bSize dSize k nRounds hdSize)
  have hcdepth : c.depth = k * (3 + 6 * nRounds) + 2 + 6 * nRounds :=
    depth_mtKeccakCircuit l bSize dSize k nRounds hdSize
  refine ⟨T, C, inIdx, outIdx, by rw [hdepth, hcdepth], hinj, by rw [← hcdepth]; exact hlout, ?_⟩
  intro blocks init0 j
  rw [← hcdepth, heval (flattenBlocks blocks) j]
  congr 1; congr 1
  exact congrFun (eval_merkleTreeCircuit (mtKeccakLeafCircuit l bSize dSize nRounds hdSize)
    (mdKeccakCompressionCircuit l dSize nRounds hdSize) k blocks) j

/-- **Section 6 Transformer Trade-off Corollary**: for `N_b = 2 ^ k` blocks (`k ≥ 2`), the
Tokens-as-Gates encoder stack for the Keccak Merkle Tree has strictly smaller depth than that for
Keccak Merkle–Damgård, while the No-Attention embedding dimension needed by Merkle–Damgård is
strictly smaller than that needed by the Merkle Tree. -/
theorem md_vs_mt_transformer_tradeoff (l nSize k nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) (hn : 1 ≤ nRounds) (hk : 2 ≤ k) :
    2 * (mtKeccakCircuit l nSize nSize k nRounds hnSize).depth <
      2 * (mdKeccakCircuit l nSize (2 ^ k) nRounds hnSize).depth ∧
    (mdKeccakCircuit l nSize (2 ^ k) nRounds hnSize).width <
      (mtKeccakCircuit l nSize nSize k nRounds hnSize).width := by
  have h := md_vs_mt_keccak_tradeoff l nSize k nRounds hnSize hn hk
  exact ⟨by omega, h.2⟩

/-! ### 3. Concrete Non-Degenerate Joint Non-Vacuity Witnesses (`docs/CHECKLIST.md`) -/

/-- Joint non-vacuity witness for Keccak sponge end-to-end theorems on non-degenerate parameters
(`l = 2, w = 4, r = 25, nBlocks = 2, nRounds = 2, outSize = 64`): both multi-block absorption
and multi-step squeezing are active (`squeezeSteps 25 64 = 2`), yielding exact circuit depth `54`,
Tokens-as-Gates depth `108`, and No-Attention embedding dimension `1150`. -/
theorem witness_keccakSponge_endToEnd :
    ∃ (tr : NoAttentionTransformer 1150) (T : ℕ) (C : CountNotLayeredCircuit T),
      tr.length = 54 ∧
      C.depth = 108 ∧
      (keccakSpongeCircuit 2 25 2 2 64 (by decide) (by decide) (by decide)).width = 1150 ∧
      ∀ blocks : Fin 2 → BitString 25,
        extractBits (by decide : 64 ≤ 1150)
          (NoAttentionTransformer.eval tr (embedBits (flattenBlocks blocks))) =
          keccakSponge 2 25 2 2 64 (by decide) (by decide) blocks := by
  have hw := width_keccakSpongeCircuit 2 25 2 2 64 (by decide) (by decide) (by decide) (by decide)
  have hw_val : (keccakSpongeCircuit 2 25 2 2 64 (by decide) (by decide) (by decide)).width =
      1150 := by
    rw [hw]; decide
  obtain ⟨tr, hm, hlen, hsem⟩ := keccakSponge_noAttention_transformer 2 25 2 2 64 1150
    (by decide) (by decide) (by decide) (by decide) (by omega)
  obtain ⟨T, C, _, _, hdepth, _, _, _, _⟩ := keccakSponge_tokensAsGates_transformer 2 25 2 2 64
    (by decide) (by decide) (by decide) (by decide)
  have hsq : squeezeSteps 25 64 = 2 := by rw [squeezeSteps_of_gt (by decide) (by decide)]
  exact ⟨tr, T, C, by simpa [hsq] using hlen, by simpa [hsq] using hdepth, hw_val, hsem⟩

/-- Joint non-vacuity witness for Merkle–Damgård end-to-end theorems on non-degenerate parameters
(`l = 1, w = 2, nSize = 8, nBlocks = 4, nRounds = 2`, Table 3 row 16): exact No-Attention depth
`62`, embedding dimension `574`, and Tokens-as-Gates depth `124`. -/
theorem witness_mdKeccak_endToEnd :
    ∃ (tr : NoAttentionTransformer 574) (T : ℕ) (C : CountNotLayeredCircuit T),
      tr.length = 62 ∧
      C.depth = 124 ∧
      ∀ blocks : Fin 4 → BitString 8,
        extractBits (by decide : 8 ≤ 574)
          (NoAttentionTransformer.eval tr (embedBits (flattenBlocks blocks))) =
          mdIter (mdKeccakCompressionCircuit 1 8 2 (by decide)).eval (List.ofFn blocks) := by
  obtain ⟨tr, hm, hlen, hsem⟩ := mdKeccak_noAttention_transformer 1 8 4 2 574
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, C, _, _, hdepth, _, _, _⟩ := mdKeccak_tokensAsGates_transformer 1 8 4 2 (by decide)
  exact ⟨tr, T, C, hlen, hdepth, hsem⟩

/-- Joint non-vacuity witness for Merkle Tree end-to-end theorems and Section 6 trade-off on
non-degenerate parameters (`l = 2, w = 4, bSize = 4, dSize = 4, k = 3` (`8` leaves), `nRounds = 2`,
Table 4 row 16): exact MT No-Attention depth `59` vs. MD depth `122`, MT width `8800` vs. MD width
`1128`, and MT Tokens-as-Gates depth `118` vs. MD depth `244`. -/
theorem witness_mtKeccak_endToEnd :
    ∃ (tr : NoAttentionTransformer 8800) (T : ℕ) (C : CountNotLayeredCircuit T),
      tr.length = 59 ∧
      C.depth = 118 ∧
      2 * (mtKeccakCircuit 2 4 4 3 2 (by decide)).depth <
        2 * (mdKeccakCircuit 2 4 (2 ^ 3) 2 (by decide)).depth ∧
      (mdKeccakCircuit 2 4 (2 ^ 3) 2 (by decide)).width <
        (mtKeccakCircuit 2 4 4 3 2 (by decide)).width ∧
      ∀ blocks : Fin (2 ^ 3) → BitString 4,
        extractBits (by decide : 4 ≤ 8800)
          (NoAttentionTransformer.eval tr (embedBits (flattenBlocks blocks))) =
          merkleTreeEval
            (mtKeccakLeafCircuit 2 4 4 2 (by decide)).eval
            (mdKeccakCompressionCircuit 2 4 2 (by decide)).eval
            3 blocks := by
  obtain ⟨tr, hm, hlen, hsem⟩ := mtKeccak_noAttention_transformer 2 4 4 3 2 8800
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, C, _, _, hdepth, _, _, _⟩ := mtKeccak_tokensAsGates_transformer 2 4 4 3 2 (by decide)
  have htr := md_vs_mt_transformer_tradeoff 2 4 3 2 (by decide) (by decide) (by decide)
  refine ⟨tr, T, C, hlen, hdepth, ?_, ?_, hsem⟩
  · convert htr.1
  · convert htr.2

/-- Joint non-vacuity witness for `CountLayeredCircuit`, `tokensAsGates_value_eq`, and
`tokensAsGates_unmaskedResidual_correct_of_monotone`: a genuine 2-layer, 7-gate monotone circuit
computing `(x₀ ∨ x₁) ∧ (x₂ ∨ x₃)` evaluated on the non-constant input `[true, false, false, true]`
gives output `1` under both the masked skip-connection block and the unmasked additive block. -/
theorem witness_tokensAsGates_nontrivial :
    ∃ (C : CountLayeredCircuit 7) (init0 : Fin 7 → Bool),
      C.depth = 2 ∧
      (∀ i : Fin 7, 0 < C.layer i → 1 ≤ C.thresh i) ∧
      C.evalGate init0 6 = true ∧
      ((tokensEncoderBlock C.pred)^[2] (initTokens C init0) 6) ⟨7, by decide⟩ = 1 ∧
      ((tokensUnmaskedBlock C.pred)^[2] (initTokens C init0) 6) ⟨7, by decide⟩ = 1 := by
  let C : CountLayeredCircuit 7 :=
    { depth := 2
      layer := ![0, 0, 0, 0, 1, 1, 2]
      layer_le_depth := by intro i; fin_cases i <;> decide
      pred := ![∅, ∅, ∅, ∅, {0, 1}, {2, 3}, {4, 5}]
      strictly_layered := by
        intro i j hj
        fin_cases i <;> fin_cases j <;> simp_all
      thresh := ![1, 1, 1, 1, 1, 1, 2] }
  let init0 : Fin 7 → Bool := ![true, false, false, true, false, false, false]
  have hmono : ∀ i : Fin 7, 0 < C.layer i → 1 ≤ C.thresh i := by
    intro i _
    fin_cases i <;> decide
  have hev0 : C.evalGate init0 0 = true := C.evalGate_layer_zero init0 rfl
  have hev1 : C.evalGate init0 1 = false := C.evalGate_layer_zero init0 rfl
  have hev2 : C.evalGate init0 2 = false := C.evalGate_layer_zero init0 rfl
  have hev3 : C.evalGate init0 3 = true := C.evalGate_layer_zero init0 rfl
  have hev4 : C.evalGate init0 4 = true := by
    rw [C.evalGate_layer_pos init0 (by decide)]
    change decide (1 ≤ ∑ j ∈ ({0, 1} : Finset (Fin 7)), ((C.evalGate init0 j).toNat : ℤ)) = true
    rw [Finset.sum_pair (by decide), hev0, hev1]
    decide
  have hev5 : C.evalGate init0 5 = true := by
    rw [C.evalGate_layer_pos init0 (by decide)]
    change decide (1 ≤ ∑ j ∈ ({2, 3} : Finset (Fin 7)), ((C.evalGate init0 j).toNat : ℤ)) = true
    rw [Finset.sum_pair (by decide), hev2, hev3]
    decide
  have hev6 : C.evalGate init0 6 = true := by
    rw [C.evalGate_layer_pos init0 (by decide)]
    change decide (2 ≤ ∑ j ∈ ({4, 5} : Finset (Fin 7)), ((C.evalGate init0 j).toNat : ℤ)) = true
    rw [Finset.sum_pair (by decide), hev4, hev5]
    decide
  have hmask : ((tokensEncoderBlock C.pred)^[2] (initTokens C init0) 6) ⟨7, by decide⟩ = 1 := by
    have h := tokensAsGates_value_eq C init0 6
    change ((tokensEncoderBlock C.pred)^[2] (initTokens C init0) 6) ⟨7, by decide⟩ =
      ((C.evalGate init0 6).toNat : ℝ) at h
    rw [h, hev6]
    simp
  have hunmask : ((tokensUnmaskedBlock C.pred)^[2] (initTokens C init0) 6) ⟨7, by decide⟩ = 1 := by
    obtain ⟨vals, hiter, _, hcorr⟩ :=
      tokensAsGates_unmaskedResidual_correct_of_monotone C hmono init0 2
    rw [hiter, tokenEmbed_value, hcorr 6 rfl, hev6]
    simp
  exact ⟨C, init0, rfl, hmono, hev6, hmask, hunmask⟩

/-- Joint non-vacuity witness for Section 2.1/2.6 `softmaxRow` and `saturatedAttention`:
on the non-constant 3-score vector `a = ![1, 3, 2]`, `softmaxRow a` is strictly inside `(0, 1)`
(cannot attain `{0, 1}` hard-attention weights), while `saturatedAttention a` puts weight `1` on
the unique argmax coordinate `1` and `0` elsewhere. -/
theorem witness_softmax_saturatedAttention :
    let a : Fin 3 → ℝ := ![1, 3, 2]
    (∀ j : Fin 3, 0 < softmaxRow a j ∧ softmaxRow a j ≠ 0 ∧ softmaxRow a j ≠ 1) ∧
    saturatedAttention a 1 = 1 ∧
    saturatedAttention a 0 = 0 ∧
    saturatedAttention a 2 = 0 := by
  intro a
  have huniq : ∀ j : Fin 3, j ≠ 1 → a j < a 1 := by
    intro j hj
    fin_cases j
    · norm_num [a]
    · exact absurd rfl hj
    · norm_num [a]
  have hsat := saturatedAttention_of_unique_max a 1 huniq
  refine ⟨fun j ↦ ⟨softmaxRow_pos a j, (softmaxRow_not_zero_one (by decide) a j).1,
    (softmaxRow_not_zero_one (by decide) a j).2⟩, ?_, ?_, ?_⟩
  · simpa using hsat 1
  · simpa using hsat 0
  · simpa using hsat 2

end Papers.arxiv_2606_29389
