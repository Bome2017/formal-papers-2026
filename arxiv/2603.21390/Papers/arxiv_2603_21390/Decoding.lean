module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris,
"Structural Redundancy in Subspace Network Coding via Atomic Decompositions",
arXiv:2603.21390, https://arxiv.org/abs/2603.21390. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2603_21390/README.md. -/

public import Papers.arxiv_2603_21390.Supermodularity

import Papers.arxiv_2603_21390.SingletonBound

/-!
# Codes, Error Measures, and Minimum-Distance Decoding Under $d_{\mathfrak{N}}$

Formalization of subspace codes under the $\mathfrak{N}$-induced distance $d_{\mathfrak{N}}$,
atomic erasure and insertion error decomposition for the Atomic Operator Channel, existence of
minimum-distance decoders, and the unique-decoding guarantee:

1. **Minimum $\mathfrak{N}$-distance properties (`Section 6.1`)**: nonnegativity
   (`atomicMinDist_nonneg`), attainment of the minimum distance on nontrivial codes
   (`exists_mem_ne_and_atomicDist_eq_atomicMinDist`), universal lower-bound characterization
   (`le_atomicMinDist_iff`), and strict positivity criteria (`atomicMinDist_pos_iff`,
   `atomicMinDist_pos_of_two_le`).
2. **Atomic error measures and distortion decomposition (`Section 6.2`, `Section 7`)**:
   containment reduction $d_{\mathfrak{N}}(S, T) = \mathfrak{N}(S) - \mathfrak{N}(T)$ for $T \le S$
   (`atomicDist_eq_sub_of_le`), additive decomposition of total distortion through the surviving
   subspace $S' = S \cap U$ (`atomicDist_eq_add_surviving_inf`,
   `atomicTotalError_eq_erasure_add_insertion`), and channel-level specializations
   (`AtomicOperatorChannel.atomicDist_received_transmitted`,
   `AtomicOperatorChannel.atomicTotalError_received_transmitted`,
   `AtomicOperatorChannel.atomicDist_eq_erasure_add_insertion`).
3. **Existence of minimum-distance decoders (`Section 7`, `Section 9`)**: existence of classical
   subspace-metric decoders (`exists_isSubspaceMinDistDecoder`) and $\mathfrak{N}$-distance
   decoders (`exists_isAtomicMinDistDecoder`) for nonempty codes.
4. **Minimum-distance unique-decoding guarantee (`Section 7`)**: triangle-inequality distance lower
   bound (`sub_le_atomicDist_of_mem_of_ne`), strict separation of distinct codewords when
   $2\,d_{\mathfrak{N}}(U, S) < D(\mathcal{C})$ (`atomicDist_lt_of_two_mul_lt_atomicMinDist`),
   uniqueness of the distance minimizer (`minimizer_eq_iff_of_two_mul_lt_atomicMinDist`), exact
   recovery by every atomic minimum-distance decoder
   (`IsAtomicMinDistDecoder.eq_of_two_mul_lt_atomicMinDist`), and the combined channel
   error-erasure correction theorem (`AtomicOperatorChannel.error_erasure_correction`).
5. **Concrete intended-domain witnesses**: non-degenerate channel and code witnesses over
   $\mathbb{F}_2^6$ (constant-dimension $3$ code with active erasures and strict recovery margin
   $50 < 54$, `exists_channel_and_code_error_erasure_correction_fin_six_zmod_two`) and over
   $\mathbb{F}_2^5$ (simultaneously positive erasure and insertion costs with strict recovery
   margin $8 < 29$, `exists_channel_and_code_pos_erasure_insertion_fin_five_zmod_two`).

## Main declarations

- `Papers.arxiv_2603_21390.atomicMinDist_nonneg`,
  `Papers.arxiv_2603_21390.exists_mem_ne_and_atomicDist_eq_atomicMinDist`,
  `Papers.arxiv_2603_21390.le_atomicMinDist_iff`,
  `Papers.arxiv_2603_21390.atomicMinDist_pos_iff`,
  `Papers.arxiv_2603_21390.atomicMinDist_pos_of_two_le`: properties of $D(\mathcal{C})$.
- `Papers.arxiv_2603_21390.atomicDist_eq_sub_of_le`,
  `Papers.arxiv_2603_21390.atomicDist_eq_add_surviving_inf`,
  `Papers.arxiv_2603_21390.atomicTotalError_eq_erasure_add_insertion`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.atomicDist_received_transmitted`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.atomicTotalError_received_transmitted`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.atomicDist_eq_erasure_add_insertion`:
  distortion decomposition $\delta(U, S) = \epsilon(S, S') + \iota(U, S')$.
- `Papers.arxiv_2603_21390.exists_isSubspaceMinDistDecoder`,
  `Papers.arxiv_2603_21390.exists_isAtomicMinDistDecoder`: existence of minimum-distance decoders.
- `Papers.arxiv_2603_21390.sub_le_atomicDist_of_mem_of_ne`,
  `Papers.arxiv_2603_21390.atomicDist_lt_of_two_mul_lt_atomicMinDist`,
  `Papers.arxiv_2603_21390.minimizer_eq_iff_of_two_mul_lt_atomicMinDist`,
  `Papers.arxiv_2603_21390.IsAtomicMinDistDecoder.eq_of_two_mul_lt_atomicMinDist`,
  `Papers.arxiv_2603_21390.AtomicOperatorChannel.error_erasure_correction`:
  minimum-distance unique-decoding guarantee for the Atomic Operator Channel.
- `Papers.arxiv_2603_21390.exists_channel_and_code_error_erasure_correction_fin_six_zmod_two`,
  `Papers.arxiv_2603_21390.exists_channel_and_code_pos_erasure_insertion_fin_five_zmod_two`:
  concrete non-vacuity witnesses satisfying all channel and unique-decoding hypotheses.

## Source correspondence

- `arXiv:2603.21390`:
  - Section 6 (`\label{sec:codeundermetric}`, lines 664–735): `atomicMinDist_nonneg`,
    `exists_mem_ne_and_atomicDist_eq_atomicMinDist`, `le_atomicMinDist_iff`,
    `atomicMinDist_pos_iff`, `atomicMinDist_pos_of_two_le`,
    `atomicTotalError_eq_erasure_add_insertion`.
  - Section 7 (`\label{sec:minimum-distance-decoder}`, lines 737–753):
    `exists_isAtomicMinDistDecoder`, `exists_isSubspaceMinDistDecoder`.
  - Section 7, Theorem `\label{thm:error-erasure-correction}` (lines 755–831):
    `atomicDist_eq_sub_of_le`, `atomicDist_eq_add_surviving_inf`,
    `AtomicOperatorChannel.atomicDist_received_transmitted`,
    `AtomicOperatorChannel.atomicTotalError_received_transmitted`,
    `AtomicOperatorChannel.atomicDist_eq_erasure_add_insertion`,
    `sub_le_atomicDist_of_mem_of_ne`, `atomicDist_lt_of_two_mul_lt_atomicMinDist`,
    `minimizer_eq_iff_of_two_mul_lt_atomicMinDist`,
    `IsAtomicMinDistDecoder.eq_of_two_mul_lt_atomicMinDist`,
    `AtomicOperatorChannel.error_erasure_correction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_21390

open SubspaceCode

section MinimumDistance

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- The minimum $\mathfrak{N}$-induced distance $D(\mathcal{C})$ of any subspace code is
nonnegative. -/
theorem atomicMinDist_nonneg (C : Set (Submodule F V)) : 0 ≤ atomicMinDist C := by
  rw [atomicMinDist_def]
  refine Real.sInf_nonneg ?_
  rintro d ⟨X, _, Y, _, _, rfl⟩
  exact atomicDist_nonneg X Y

/-- On any nontrivial subspace code $\mathcal{C}$ in a finite-dimensional space over a finite
division ring, the infimum $D(\mathcal{C})$ is attained by a pair of distinct codewords. -/
theorem exists_mem_ne_and_atomicDist_eq_atomicMinDist {C : Set (Submodule F V)}
    (hC : C.Nontrivial) :
    ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ atomicDist X Y = atomicMinDist C := by
  classical
  have hfin_V : Finite V := Module.finite_of_finite F
  have hfin_Sub : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  have hC_fin : C.Finite := Set.toFinite C
  let pairs : Finset (Submodule F V × Submodule F V) :=
    (hC_fin.toFinset ×ˢ hC_fin.toFinset).filter fun p ↦ p.1 ≠ p.2
  obtain ⟨X₀, hX₀, Y₀, hY₀, hXY₀⟩ := hC
  have hpairs_ne : pairs.Nonempty :=
    ⟨(X₀, Y₀), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hC_fin.mem_toFinset.mpr hX₀, hC_fin.mem_toFinset.mpr hY₀⟩, hXY₀⟩⟩
  obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image pairs (fun q ↦ atomicDist q.1 q.2) hpairs_ne
  obtain ⟨hp_prod, hp_ne⟩ := Finset.mem_filter.mp hp_mem
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
  have hA : p.1 ∈ C := hC_fin.mem_toFinset.mp hp1
  have hB : p.2 ∈ C := hC_fin.mem_toFinset.mp hp2
  refine ⟨p.1, hA, p.2, hB, hp_ne, le_antisymm ?_ (atomicMinDist_le_of_mem_of_ne hA hB hp_ne)⟩
  rw [atomicMinDist_def]
  refine le_csInf ⟨atomicDist p.1 p.2, p.1, hA, p.2, hB, hp_ne, rfl⟩ ?_
  rintro d ⟨A, hAmem, B, hBmem, hAB, rfl⟩
  exact hp_min (A, B) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hC_fin.mem_toFinset.mpr hAmem, hC_fin.mem_toFinset.mpr hBmem⟩, hAB⟩)

/-- For a nontrivial subspace code $\mathcal{C}$, a real bound $b$ satisfies
$b \le D(\mathcal{C})$ if and only if $b \le d_{\mathfrak{N}}(X, Y)$ for all distinct
$X, Y \in \mathcal{C}$. -/
theorem le_atomicMinDist_iff {C : Set (Submodule F V)} (hC : C.Nontrivial) {b : ℝ} :
    b ≤ atomicMinDist C ↔ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → b ≤ atomicDist X Y := by
  constructor
  · exact fun hb X hX Y hY hne ↦ hb.trans (atomicMinDist_le_of_mem_of_ne hX hY hne)
  · intro h
    obtain ⟨X, hX, Y, hY, hne, heq⟩ := exists_mem_ne_and_atomicDist_eq_atomicMinDist hC
    exact heq ▸ h X hX Y hY hne

/-- A nontrivial subspace code $\mathcal{C}$ has strictly positive minimum distance
$D(\mathcal{C}) > 0$ if and only if every pair of distinct codewords contains at least one subspace
of dimension at least `2`. -/
theorem atomicMinDist_pos_iff {C : Set (Submodule F V)} (hC : C.Nontrivial) :
    0 < atomicMinDist C ↔
      ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → 2 ≤ Module.finrank F X ∨ 2 ≤ Module.finrank F Y := by
  constructor
  · intro hpos X hX Y hY hne
    have hd_pos : 0 < atomicDist X Y := hpos.trans_le (atomicMinDist_le_of_mem_of_ne hX hY hne)
    by_contra hnot
    have hle : Module.finrank F X ≤ 1 ∧ Module.finrank F Y ≤ 1 := by omega
    have hd0 : atomicDist X Y = 0 := atomicDist_eq_zero_iff.mpr (Or.inr hle)
    linarith
  · intro hdim
    obtain ⟨X, hX, Y, hY, hne, heq⟩ := exists_mem_ne_and_atomicDist_eq_atomicMinDist hC
    rw [← heq]
    have hne0 : atomicDist X Y ≠ 0 := by
      intro h0
      rcases atomicDist_eq_zero_iff.mp h0 with hXY | ⟨hX1, hY1⟩
      · exact hne hXY
      · rcases hdim X hX Y hY hne with hX2 | hY2 <;> omega
    exact lt_of_le_of_ne (atomicDist_nonneg X Y) hne0.symm

/-- Every nontrivial subspace code whose codewords all have dimension at least `2` has strictly
positive minimum $\mathfrak{N}$-distance $D(\mathcal{C}) > 0$. -/
theorem atomicMinDist_pos_of_two_le {C : Set (Submodule F V)} (hC : C.Nontrivial)
    (hdim : ∀ X ∈ C, 2 ≤ Module.finrank F X) :
    0 < atomicMinDist C :=
  (atomicMinDist_pos_iff hC).mpr fun X hX _ _ _ ↦ Or.inl (hdim X hX)

end MinimumDistance

section ErrorDecomposition

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- When $T \le S$, the $\mathfrak{N}$-induced distance reduces to the difference
$d_{\mathfrak{N}}(S, T) = \mathfrak{N}(S) - \mathfrak{N}(T)$. -/
theorem atomicDist_eq_sub_of_le {S T : Submodule F V} (h : T ≤ S) :
    atomicDist S T = (minAtomicCount S : ℝ) - (minAtomicCount T : ℝ) := by
  rw [atomicDist_def, inf_eq_right.mpr h]
  ring

/-- Additive decomposition of $d_{\mathfrak{N}}(U, S)$ across the intersection $S \cap U$:
$d_{\mathfrak{N}}(U, S) = d_{\mathfrak{N}}(S, S \cap U) + d_{\mathfrak{N}}(U, S \cap U)$. -/
theorem atomicDist_eq_add_surviving_inf (S U : Submodule F V) :
    atomicDist U S = atomicDist S (S ⊓ U) + atomicDist U (S ⊓ U) := by
  rw [atomicDist_def U S, atomicDist_eq_sub_of_le inf_le_left,
    atomicDist_eq_sub_of_le inf_le_right, inf_comm]
  ring

/-- Total atomic error decomposes into the sum of atomic erasure cost and atomic insertion cost
relative to the surviving subspace $S \cap U$:
$\delta(U, S) = \epsilon(S, S \cap U) + \iota(U, S \cap U)$. -/
theorem atomicTotalError_eq_erasure_add_insertion (S U : Submodule F V) :
    atomicTotalError U S = atomicErasureCost S (S ⊓ U) + atomicInsertionCost U (S ⊓ U) := by
  rw [atomicTotalError_def, atomicErasureCost_def, atomicInsertionCost_def]
  exact atomicDist_eq_add_surviving_inf S U

namespace AtomicOperatorChannel

/-- For an `AtomicOperatorChannel` configuration `ch`, the $\mathfrak{N}$-distance between received
and transmitted subspaces equals the sum of the distances from each to `ch.survivingSubspace`. -/
theorem atomicDist_received_transmitted (ch : AtomicOperatorChannel F V) :
    atomicDist ch.received ch.transmitted =
      atomicDist ch.transmitted ch.survivingSubspace +
        atomicDist ch.received ch.survivingSubspace := by
  rw [ch.survivingSubspace_def]
  exact atomicDist_eq_add_surviving_inf ch.transmitted ch.received

/-- For an `AtomicOperatorChannel` configuration `ch`, total atomic error equals atomic erasure
cost plus atomic insertion cost with respect to `ch.survivingSubspace`. -/
theorem atomicTotalError_received_transmitted (ch : AtomicOperatorChannel F V) :
    atomicTotalError ch.received ch.transmitted =
      atomicErasureCost ch.transmitted ch.survivingSubspace +
        atomicInsertionCost ch.received ch.survivingSubspace := by
  rw [ch.survivingSubspace_def]
  exact atomicTotalError_eq_erasure_add_insertion ch.transmitted ch.received

/-- For an `AtomicOperatorChannel` configuration `ch`, $d_{\mathfrak{N}}(U, S)$ equals
$\epsilon(S, S') + \iota(U, S')$ where $S' = S \cap U$ is `ch.survivingSubspace`. -/
theorem atomicDist_eq_erasure_add_insertion (ch : AtomicOperatorChannel F V) :
    atomicDist ch.received ch.transmitted =
      atomicErasureCost ch.transmitted ch.survivingSubspace +
        atomicInsertionCost ch.received ch.survivingSubspace := by
  rw [← atomicTotalError_def]
  exact ch.atomicTotalError_received_transmitted

end AtomicOperatorChannel

end ErrorDecomposition

section SubspaceDecoderExistence

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Every nonempty subspace code admits a minimum-distance decoder with respect to the classical
Grassmann subspace distance `SubspaceCode.subspaceDist`. -/
theorem exists_isSubspaceMinDistDecoder {C : Set (Submodule F V)} (hC : C.Nonempty) :
    ∃ M₁ : Submodule F V → Submodule F V, IsSubspaceMinDistDecoder C M₁ := by
  have hex : ∀ U : Submodule F V, ∃ S ∈ C, ∀ T ∈ C, subspaceDist U S ≤ subspaceDist U T := by
    intro U
    obtain ⟨d, ⟨S, hS, rfl⟩, hmin⟩ :=
      Nat.lt_wfRel.wf.has_min ((subspaceDist U) '' C) (hC.image (subspaceDist U))
    refine ⟨S, hS, fun T hT ↦ ?_⟩
    exact Nat.le_of_not_lt (hmin (subspaceDist U T) ⟨T, hT, rfl⟩)
  exact ⟨fun U ↦ Classical.choose (hex U),
    isSubspaceMinDistDecoder_iff.mpr fun U ↦ Classical.choose_spec (hex U)⟩

end SubspaceDecoderExistence

section AtomicDecoderAndUniqueDecoding

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Every nonempty subspace code in a finite-dimensional ambient space over a finite division ring
admits a minimum-distance decoder with respect to `Papers.arxiv_2603_21390.atomicDist`. -/
theorem exists_isAtomicMinDistDecoder {C : Set (Submodule F V)} (hC : C.Nonempty) :
    ∃ M₂ : Submodule F V → Submodule F V, IsAtomicMinDistDecoder C M₂ := by
  have hfin_V : Finite V := Module.finite_of_finite F
  have hfin_Sub : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  have hC_fin : C.Finite := Set.toFinite C
  have hex : ∀ U : Submodule F V, ∃ S ∈ C, ∀ T ∈ C, atomicDist U S ≤ atomicDist U T := by
    intro U
    obtain ⟨S, hS_mem, hS_min⟩ :=
      Finset.exists_min_image hC_fin.toFinset (atomicDist U) (hC_fin.toFinset_nonempty.mpr hC)
    exact ⟨S, hC_fin.mem_toFinset.mp hS_mem, fun T hT ↦ hS_min T (hC_fin.mem_toFinset.mpr hT)⟩
  exact ⟨fun U ↦ Classical.choose (hex U),
    isAtomicMinDistDecoder_iff.mpr fun U ↦ Classical.choose_spec (hex U)⟩

/-- For distinct codewords `S, T ∈ C` and any subspace `U`, the triangle inequality gives
$D(\mathcal{C}) - d_{\mathfrak{N}}(U, S) \le d_{\mathfrak{N}}(U, T)$. -/
theorem sub_le_atomicDist_of_mem_of_ne {C : Set (Submodule F V)} {S T : Submodule F V}
    (hS : S ∈ C) (hT : T ∈ C) (hne : T ≠ S) (U : Submodule F V) :
    atomicMinDist C - atomicDist U S ≤ atomicDist U T := by
  have hmin : atomicMinDist C ≤ atomicDist S T := atomicMinDist_le_of_mem_of_ne hS hT hne.symm
  have htri : atomicDist S T ≤ atomicDist S U + atomicDist U T := atomicDist_triangle S U T
  rw [atomicDist_comm S U] at htri
  linarith

/-- If $S \in \mathcal{C}$ and $2\,d_{\mathfrak{N}}(U, S) < D(\mathcal{C})$, then $S$ is strictly
closer to $U$ under $d_{\mathfrak{N}}$ than every other codeword $T \in \mathcal{C} \setminus
\{S\}$. -/
theorem atomicDist_lt_of_two_mul_lt_atomicMinDist {C : Set (Submodule F V)}
    {S U : Submodule F V} (hS : S ∈ C) (hlt : 2 * atomicDist U S < atomicMinDist C)
    {T : Submodule F V} (hT : T ∈ C) (hne : T ≠ S) :
    atomicDist U S < atomicDist U T := by
  have hbound := sub_le_atomicDist_of_mem_of_ne hS hT hne U
  linarith

/-- Whenever $S \in \mathcal{C}$ and $2\,d_{\mathfrak{N}}(U, S) < D(\mathcal{C})$, $S$ is the
unique codeword in $\mathcal{C}$ minimizing `atomicDist U ·`. -/
theorem minimizer_eq_iff_of_two_mul_lt_atomicMinDist {C : Set (Submodule F V)}
    {S U T : Submodule F V} (hS : S ∈ C) (hlt : 2 * atomicDist U S < atomicMinDist C) :
    (T ∈ C ∧ ∀ X ∈ C, atomicDist U T ≤ atomicDist U X) ↔ T = S := by
  constructor
  · rintro ⟨hT, hmin⟩
    by_contra hne
    have hstrict := atomicDist_lt_of_two_mul_lt_atomicMinDist hS hlt hT hne
    exact (not_lt_of_ge (hmin S hS)) hstrict
  · rintro hTS
    rw [hTS]
    refine ⟨hS, fun X hX ↦ ?_⟩
    by_cases hXS : X = S
    · rw [hXS]
    · exact (atomicDist_lt_of_two_mul_lt_atomicMinDist hS hlt hX hXS).le

/-- Every minimum-distance decoder `M₂` with respect to `atomicDist` uniquely recovers the
transmitted codeword $S \in \mathcal{C}$ from a received subspace $U$ whenever
$2\,d_{\mathfrak{N}}(U, S) < D(\mathcal{C})$. -/
theorem IsAtomicMinDistDecoder.eq_of_two_mul_lt_atomicMinDist {C : Set (Submodule F V)}
    {M₂ : Submodule F V → Submodule F V} (hdec : IsAtomicMinDistDecoder C M₂)
    {S U : Submodule F V} (hS : S ∈ C) (hlt : 2 * atomicDist U S < atomicMinDist C) :
    M₂ U = S :=
  (minimizer_eq_iff_of_two_mul_lt_atomicMinDist hS hlt).mp (isAtomicMinDistDecoder_iff.mp hdec U)

namespace AtomicOperatorChannel

/-- **Minimum-Distance Error and Erasure Correction**: when a codeword
$S = \mathrm{ch.transmitted} \in \mathcal{C}$ is transmitted over an `AtomicOperatorChannel` over a
finite division ring in a finite-dimensional space, yielding received subspace
$U = \mathrm{ch.received}$ and surviving subspace $S' = \mathrm{ch.survivingSubspace} = S \cap U$:
1. $d_{\mathfrak{N}}(U, S) = d_{\mathfrak{N}}(S, S') + d_{\mathfrak{N}}(U, S') =
   \epsilon(S, S') + \iota(U, S')$; and
2. if $2\,d_{\mathfrak{N}}(U, S) < D(\mathcal{C})$, then $S$ is strictly closer to $U$ than every
   other codeword $T \in \mathcal{C}$ and every minimum-distance decoder `M₂` outputs $S$. -/
theorem error_erasure_correction {C : Set (Submodule F V)} (ch : AtomicOperatorChannel F V)
    (hS : ch.transmitted ∈ C) :
    atomicDist ch.received ch.transmitted =
        atomicDist ch.transmitted ch.survivingSubspace +
          atomicDist ch.received ch.survivingSubspace ∧
      atomicDist ch.received ch.transmitted =
        atomicErasureCost ch.transmitted ch.survivingSubspace +
          atomicInsertionCost ch.received ch.survivingSubspace ∧
      (2 * atomicDist ch.received ch.transmitted < atomicMinDist C →
        (∀ T ∈ C, T ≠ ch.transmitted →
            atomicDist ch.received ch.transmitted < atomicDist ch.received T) ∧
          ∀ M₂ : Submodule F V → Submodule F V,
            IsAtomicMinDistDecoder C M₂ → M₂ ch.received = ch.transmitted) :=
  ⟨ch.atomicDist_received_transmitted, ch.atomicDist_eq_erasure_add_insertion, fun hlt ↦
    ⟨fun _ hT hne ↦ atomicDist_lt_of_two_mul_lt_atomicMinDist hS hlt hT hne,
      fun _ hdec ↦ hdec.eq_of_two_mul_lt_atomicMinDist hS hlt⟩⟩

end AtomicOperatorChannel

end AtomicDecoderAndUniqueDecoding

section ConcreteWitnesses

private def coordSubspace {F : Type*} [Semiring F] {n : ℕ} (I : Finset (Fin n)) :
    Submodule F (Fin n → F) where
  carrier := {v | ∀ i ∉ I, v i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ ha i hi := by simp [ha i hi]

private lemma mem_coordSubspace_iff {F : Type*} [Semiring F] {n : ℕ} {I : Finset (Fin n)}
    {v : Fin n → F} :
    v ∈ coordSubspace (F := F) I ↔ ∀ i ∉ I, v i = 0 := Iff.rfl

private lemma coordSubspace_inf {F : Type*} [Semiring F] {n : ℕ} (I J : Finset (Fin n)) :
    coordSubspace (F := F) I ⊓ coordSubspace (F := F) J = coordSubspace (F := F) (I ∩ J) := by
  ext v
  simp only [Submodule.mem_inf, mem_coordSubspace_iff, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨hI, hJ⟩ i hi ↦ hi.elim (hI i) (hJ i),
    fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hj ↦ h i (Or.inr hj)⟩⟩

private lemma finrank_coordSubspace (F : Type*) [DivisionRing F] {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank F (coordSubspace (F := F) I) = I.card := by
  let e : coordSubspace (F := F) I ≃ₗ[F] (I → F) :=
    { toFun := fun v i ↦ v.1 i.1
      invFun := fun w ↦ ⟨fun j ↦ if hj : j ∈ I then w ⟨j, hj⟩ else 0,
        fun j hj ↦ by simp [hj]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j ∈ I
        · simp [hj]
        · simp [hj, v.2 j hj])
      right_inv := fun w ↦ funext fun i ↦ by simp [i.2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma single_mem_coordSubspace {F : Type*} [Semiring F] {n : ℕ} {I : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ I) :
    (Pi.single i (1 : F) : Fin n → F) ∈ coordSubspace (F := F) I := by
  intro j hj
  have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
  exact Pi.single_eq_of_ne hne 1

private lemma coordSubspace_empty {F : Type*} [Semiring F] {n : ℕ} :
    coordSubspace (F := F) (∅ : Finset (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  ext i
  exact hv i (Finset.notMem_empty i)

private lemma span_single_sup_coordSubspace {F : Type*} [DivisionRing F] {n : ℕ}
    {k : Fin n} {I : Finset (Fin n)} (hk : k ∉ I) :
    Submodule.span F {(Pi.single k (1 : F) : Fin n → F)} ⊔ coordSubspace (F := F) I =
      coordSubspace (F := F) (insert k I) := by
  refine le_antisymm (sup_le ?_ ?_) fun v hv ↦ ?_
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (single_mem_coordSubspace (Finset.mem_insert_self k I)))
  · intro x hx j hj
    exact hx j fun h ↦ hj (Finset.mem_insert_of_mem h)
  · let w : Fin n → F := v - v k • Pi.single k (1 : F)
    have hw : w ∈ coordSubspace (F := F) I := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        simp [w]
      · have hj_not : j ∉ insert k I := fun h ↦ (Finset.mem_insert.mp h).elim hjk hj
        simp [w, hv j hj_not, Pi.single_eq_of_ne hjk]
    refine Submodule.mem_sup.mpr
      ⟨v k • Pi.single k (1 : F), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
        w, hw, ?_⟩
    simp [w]

private lemma span_single_eq_coordSubspace {F : Type*} [DivisionRing F] {n : ℕ} (k : Fin n) :
    Submodule.span F {(Pi.single k (1 : F) : Fin n → F)} = coordSubspace (F := F) {k} := by
  have h := span_single_sup_coordSubspace (F := F) (Finset.notMem_empty k)
  rwa [coordSubspace_empty, sup_bot_eq] at h

private lemma isAtom_span_of_eval_ne_zero {F : Type*} [DivisionRing F] {n : ℕ}
    {v : Fin n → F} {i : Fin n} (hi : v i ≠ 0) :
    IsAtom (Submodule.span F {v}) := by
  have hv : v ≠ 0 := fun h ↦ hi (by simpa using congr_fun h i)
  exact isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton hv)

private lemma ne_span_single_of_eval_ne_zero {F : Type*} [DivisionRing F] {n : ℕ}
    {v : Fin n → F} {i j : Fin n} (hne : i ≠ j) (hi : v i ≠ 0) :
    Submodule.span F {v} ≠ Submodule.span F {(Pi.single j (1 : F) : Fin n → F)} := by
  intro heq
  have hmem : v ∈ Submodule.span F {(Pi.single j (1 : F) : Fin n → F)} := by
    rw [← heq]
    exact Submodule.mem_span_singleton_self v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hval := congr_fun hc i
  simp [Pi.single_eq_of_ne hne] at hval
  exact hi hval.symm

private lemma span_single_ne_of_ne {F : Type*} [DivisionRing F] {n : ℕ} {i j : Fin n}
    (hne : i ≠ j) :
    Submodule.span F {(Pi.single i (1 : F) : Fin n → F)} ≠
      Submodule.span F {(Pi.single j (1 : F) : Fin n → F)} :=
  ne_span_single_of_eval_ne_zero hne (by simp)

private lemma atomicMinDist_pair {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {X Y : Submodule F V} (hne : X ≠ Y) :
    atomicMinDist ({X, Y} : Set (Submodule F V)) = atomicDist X Y := by
  have hset :
      {d : ℝ | ∃ A ∈ ({X, Y} : Set (Submodule F V)),
        ∃ B ∈ ({X, Y} : Set (Submodule F V)), A ≠ B ∧ d = atomicDist A B} =
        {atomicDist X Y} := by
    ext d
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨A, hA | hA, B, hB | hB, hAB, rfl⟩
      · exact (hAB (hA.trans hB.symm)).elim
      · rw [hA, hB]
      · rw [hA, hB, atomicDist_comm]
      · exact (hAB (hA.trans hB.symm)).elim
    · rintro rfl
      exact ⟨X, Or.inl rfl, Y, Or.inr rfl, hne, rfl⟩
  rw [atomicMinDist_def, hset, csInf_singleton]

/-- Non-degenerate constant-dimension intended-domain witness over $\mathbb{F}_2^6$: there exist a
nontrivial constant-dimension `3` code `C` and an `AtomicOperatorChannel` transmitting a codeword
`ch.transmitted ∈ C` with `2` atomic erasures such that `ch.received ≠ ch.transmitted`,
$\epsilon(S, S') = d_{\mathfrak{N}}(U, S) = 25 > 0$, $D(\mathcal{C}) = 54$,
$2\,d_{\mathfrak{N}}(U, S) = 50 < 54 = D(\mathcal{C})$, and every atomic minimum-distance decoder
recovers `ch.transmitted`. -/
theorem exists_channel_and_code_error_erasure_correction_fin_six_zmod_two :
    ∃ (C : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)))
      (ch : AtomicOperatorChannel (ZMod 2) (Fin 6 → ZMod 2)),
      IsConstantDimCode 3 C ∧ C.Nontrivial ∧ ch.transmitted ∈ C ∧
        ch.numErasures = 2 ∧ ch.received ≠ ch.transmitted ∧
        atomicErasureCost ch.transmitted ch.survivingSubspace = 25 ∧
        atomicDist ch.received ch.transmitted = 25 ∧
        atomicMinDist C = 54 ∧
        2 * atomicDist ch.received ch.transmitted < atomicMinDist C ∧
        ∀ M₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2) → Submodule (ZMod 2) (Fin 6 → ZMod 2),
          IsAtomicMinDistDecoder C M₂ → M₂ ch.received = ch.transmitted := by
  classical
  let e : Fin 6 → (Fin 6 → ZMod 2) := fun i ↦ Pi.single i 1
  let e₀₁ : Fin 6 → ZMod 2 := e 0 + e 1
  let S₁ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := coordSubspace {0, 1, 2}
  let S₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := coordSubspace {3, 4, 5}
  let U₀ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := coordSubspace {0, 1}
  let L₀ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := Submodule.span (ZMod 2) {e 0}
  let L₁ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := Submodule.span (ZMod 2) {e 1}
  let L₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := Submodule.span (ZMod 2) {e 2}
  let L₀₁ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := Submodule.span (ZMod 2) {e₀₁}
  have ha₀ : IsAtom L₀ := isAtom_span_of_eval_ne_zero (i := 0) (by simp [e])
  have ha₁ : IsAtom L₁ := isAtom_span_of_eval_ne_zero (i := 1) (by simp [e])
  have ha₂ : IsAtom L₂ := isAtom_span_of_eval_ne_zero (i := 2) (by simp [e])
  have ha₀₁ : IsAtom L₀₁ := isAtom_span_of_eval_ne_zero (i := 0) (by simp [e₀₁, e])
  have hL01_ne : L₀ ≠ L₁ := span_single_ne_of_ne (by decide)
  have hL02_ne : L₀ ≠ L₂ := span_single_ne_of_ne (by decide)
  have hL12_ne : L₁ ≠ L₂ := span_single_ne_of_ne (by decide)
  have hL01_ne_0 : L₀₁ ≠ L₀ :=
    ne_span_single_of_eval_ne_zero (i := 1) (j := 0) (by decide) (by simp [e₀₁, e])
  have hL01_ne_1 : L₀₁ ≠ L₁ :=
    ne_span_single_of_eval_ne_zero (i := 0) (j := 1) (by decide) (by simp [e₀₁, e])
  have hL01_ne_2 : L₀₁ ≠ L₂ :=
    ne_span_single_of_eval_ne_zero (i := 0) (j := 2) (by decide) (by simp [e₀₁, e])
  have hL01_not : L₀₁ ∉ ({L₀, L₁, L₂} : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
    simp [hL01_ne_0, hL01_ne_1, hL01_ne_2]
  have hsup_01 : L₀ ⊔ L₁ = U₀ := by
    change Submodule.span (ZMod 2) {Pi.single 0 1} ⊔
      Submodule.span (ZMod 2) {Pi.single 1 1} = coordSubspace {0, 1}
    rw [span_single_eq_coordSubspace 1, span_single_sup_coordSubspace (by decide)]
  have hsup_012 : L₀ ⊔ (L₁ ⊔ L₂) = S₁ := by
    change Submodule.span (ZMod 2) {Pi.single 0 1} ⊔
      (Submodule.span (ZMod 2) {Pi.single 1 1} ⊔ Submodule.span (ZMod 2) {Pi.single 2 1}) =
      coordSubspace {0, 1, 2}
    rw [span_single_eq_coordSubspace 2, span_single_sup_coordSubspace (by decide),
      span_single_sup_coordSubspace (by decide)]
  have hL01_le_S1 : L₀₁ ≤ S₁ := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem _ (single_mem_coordSubspace (by decide))
      (single_mem_coordSubspace (by decide))
  let inputA : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := insert L₀₁ {L₀, L₁, L₂}
  let survA : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := {L₀, L₁}
  have hcard_012 : ({L₀, L₁, L₂} : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hL12_ne]
    simp [hL01_ne, hL02_ne]
  have hcard_in : inputA.card = 4 := by
    rw [Finset.card_insert_of_notMem hL01_not, hcard_012]
  have hdim_S1 : Module.finrank (ZMod 2) S₁ = 3 := by
    rw [finrank_coordSubspace]
    decide
  have hdim_S2 : Module.finrank (ZMod 2) S₂ = 3 := by
    rw [finrank_coordSubspace]
    decide
  have hdim_U0 : Module.finrank (ZMod 2) U₀ = 2 := by
    rw [finrank_coordSubspace]
    decide
  have hred : IsRedundantAtomicDecomposition inputA S₁ := by
    rw [isRedundantAtomicDecomposition_iff, isAtomicDecomposition_iff]
    refine ⟨⟨fun A hA ↦ ?_, ?_⟩, ?_⟩
    · rcases Finset.mem_insert.mp hA with rfl | hA
      · exact ha₀₁
      · rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ha₀
        · rcases Finset.mem_insert.mp hA with rfl | hA
          · exact ha₁
          · rw [Finset.mem_singleton.mp hA]
            exact ha₂
    · rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
        id_eq, id_eq, id_eq, id_eq, hsup_012, sup_eq_right.mpr hL01_le_S1]
    · rw [hdim_S1, hcard_in]
      decide
  let ch : AtomicOperatorChannel (ZMod 2) (Fin 6 → ZMod 2) :=
    { transmitted := S₁
      inputAtoms := inputA
      survivingAtoms := survA
      insertedAtoms := ∅
      isRedundant := hred
      surviving_subset := fun A hA ↦ Finset.mem_insert_of_mem (by
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Finset.mem_insert_self L₀ {L₁, L₂}
        · rw [Finset.mem_singleton.mp hA]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self L₁ {L₂}))
      inserted_isAtom := fun _ hB ↦ (Finset.notMem_empty _ hB).elim
      inserted_disjoint := fun _ hB ↦ (Finset.notMem_empty _ hB).elim }
  have hrec : ch.received = U₀ := by
    rw [ch.received_def, ch.errorSpace_def]
    change survA.sup id ⊔ (∅ : Finset _).sup id = U₀
    rw [Finset.sup_empty, sup_bot_eq, Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq,
      hsup_01]
  have hsurv : ch.survivingSubspace = U₀ := by
    rw [ch.survivingSubspace_def, hrec]
    change S₁ ⊓ U₀ = U₀
    rw [coordSubspace_inf]
    congr 1
  have hS1_ne_S2 : S₁ ≠ S₂ := by
    intro heq
    have hm : e 0 ∈ S₂ := heq ▸ single_mem_coordSubspace (by decide)
    have h0 := hm 0 (by decide)
    simp [e] at h0
  have hU0_ne_S1 : U₀ ≠ S₁ := by
    intro heq
    rw [heq, hdim_S1] at hdim_U0
    omega
  let C : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := {S₁, S₂}
  have hdim_C : IsConstantDimCode 3 C := by
    rw [isConstantDimCode_iff]
    rintro X (rfl | rfl)
    · exact hdim_S1
    · exact hdim_S2
  have hC_nontriv : C.Nontrivial := ⟨S₁, Or.inl rfl, S₂, Or.inr rfl, hS1_ne_S2⟩
  have hdim_inf_12 : Module.finrank (ZMod 2) ↥(S₁ ⊓ S₂) = 0 := by
    rw [coordSubspace_inf, finrank_coordSubspace]
    decide
  have hdim_inf_U0S1 : Module.finrank (ZMod 2) ↥(U₀ ⊓ S₁) = 2 := by
    rw [coordSubspace_inf, finrank_coordSubspace]
    decide
  have hf0 : atomicDecompCount 2 0 = 1 := atomicDecompCount_zero 2
  have hf2 : atomicDecompCount 2 2 = 3 := by decide
  have hf3 : atomicDecompCount 2 3 = 28 := by decide
  have hdist_U0_S1 : atomicDist U₀ S₁ = 25 := by
    rw [atomicDist_eq_atomicDecompCount, Nat.card_zmod, hdim_U0, hdim_S1, hdim_inf_U0S1, hf2, hf3]
    norm_num
  have hmin_C : atomicMinDist C = 54 := by
    rw [atomicMinDist_pair hS1_ne_S2, atomicDist_eq_atomicDecompCount, Nat.card_zmod,
      hdim_S1, hdim_S2, hdim_inf_12, hf3, hf0]
    norm_num
  have heras : atomicErasureCost ch.transmitted ch.survivingSubspace = 25 := by
    rw [atomicErasureCost_def, hsurv, atomicDist_comm]
    exact hdist_U0_S1
  have hdist_ch : atomicDist ch.received ch.transmitted = 25 := by
    rw [hrec]
    exact hdist_U0_S1
  have hnum_eras : ch.numErasures = 2 := by
    rw [ch.numErasures_def]
    change inputA.card - survA.card = 2
    rw [hcard_in, Finset.card_pair hL01_ne]
  have hlt : 2 * atomicDist ch.received ch.transmitted < atomicMinDist C := by
    rw [hdist_ch, hmin_C]
    norm_num
  have hS1_mem : ch.transmitted ∈ C := Or.inl rfl
  refine ⟨C, ch, hdim_C, hC_nontriv, hS1_mem, hnum_eras, ?_, heras, hdist_ch, hmin_C, hlt,
    (ch.error_erasure_correction hS1_mem).2.2 hlt |>.2⟩
  rw [hrec]
  exact hU0_ne_S1

/-- Simultaneous positive erasure and positive insertion intended-domain witness over
$\mathbb{F}_2^5$: there exist a nontrivial code `C` and an `AtomicOperatorChannel` transmitting
`ch.transmitted ∈ C` with `2` atomic erasures and `1` disjoint atomic insertion such that
$\epsilon(S, S') = 2 > 0$, $\iota(U, S') = 2 > 0$, $\delta(U, S) = 4$, $D(\mathcal{C}) = 29$,
$2\,d_{\mathfrak{N}}(U, S) = 8 < 29 = D(\mathcal{C})$, and every atomic minimum-distance decoder
recovers `ch.transmitted`. -/
theorem exists_channel_and_code_pos_erasure_insertion_fin_five_zmod_two :
    ∃ (C : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)))
      (ch : AtomicOperatorChannel (ZMod 2) (Fin 5 → ZMod 2)),
      C.Nontrivial ∧ ch.transmitted ∈ C ∧
        ch.numErasures = 2 ∧ ch.insertedAtoms.card = 1 ∧
        atomicErasureCost ch.transmitted ch.survivingSubspace = 2 ∧
        atomicInsertionCost ch.received ch.survivingSubspace = 2 ∧
        atomicTotalError ch.received ch.transmitted = 4 ∧
        atomicMinDist C = 29 ∧
        2 * atomicDist ch.received ch.transmitted < atomicMinDist C ∧
        ∀ M₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Submodule (ZMod 2) (Fin 5 → ZMod 2),
          IsAtomicMinDistDecoder C M₂ → M₂ ch.received = ch.transmitted := by
  classical
  let e : Fin 5 → (Fin 5 → ZMod 2) := fun i ↦ Pi.single i 1
  let e₀₁ : Fin 5 → ZMod 2 := e 0 + e 1
  let S₁ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := coordSubspace {0, 1}
  let S₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := coordSubspace {2, 3, 4}
  let U₀ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := coordSubspace {0, 2}
  let L₀ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0}
  let L₁ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 1}
  let L₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 2}
  let L₀₁ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e₀₁}
  have ha₀ : IsAtom L₀ := isAtom_span_of_eval_ne_zero (i := 0) (by simp [e])
  have ha₁ : IsAtom L₁ := isAtom_span_of_eval_ne_zero (i := 1) (by simp [e])
  have ha₂ : IsAtom L₂ := isAtom_span_of_eval_ne_zero (i := 2) (by simp [e])
  have ha₀₁ : IsAtom L₀₁ := isAtom_span_of_eval_ne_zero (i := 0) (by simp [e₀₁, e])
  have hL01_ne : L₀ ≠ L₁ := span_single_ne_of_ne (by decide)
  have hL01_ne_0 : L₀₁ ≠ L₀ :=
    ne_span_single_of_eval_ne_zero (i := 1) (j := 0) (by decide) (by simp [e₀₁, e])
  have hL01_ne_1 : L₀₁ ≠ L₁ :=
    ne_span_single_of_eval_ne_zero (i := 0) (j := 1) (by decide) (by simp [e₀₁, e])
  have hL01_not : L₀₁ ∉ ({L₀, L₁} : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2))) := by
    simp [hL01_ne_0, hL01_ne_1]
  have hsup_01 : L₀ ⊔ L₁ = S₁ := by
    change Submodule.span (ZMod 2) {Pi.single 0 1} ⊔
      Submodule.span (ZMod 2) {Pi.single 1 1} = coordSubspace {0, 1}
    rw [span_single_eq_coordSubspace 1, span_single_sup_coordSubspace (by decide)]
  have hsup_02 : L₀ ⊔ L₂ = U₀ := by
    change Submodule.span (ZMod 2) {Pi.single 0 1} ⊔
      Submodule.span (ZMod 2) {Pi.single 2 1} = coordSubspace {0, 2}
    rw [span_single_eq_coordSubspace 2, span_single_sup_coordSubspace (by decide)]
  have hL01_le_S1 : L₀₁ ≤ S₁ := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem _ (single_mem_coordSubspace (by decide))
      (single_mem_coordSubspace (by decide))
  let inputA : Finset (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := insert L₀₁ {L₀, L₁}
  have hcard_in : inputA.card = 3 := by
    rw [Finset.card_insert_of_notMem hL01_not, Finset.card_pair hL01_ne]
  have hdim_S1 : Module.finrank (ZMod 2) S₁ = 2 := by
    rw [finrank_coordSubspace]
    decide
  have hdim_S2 : Module.finrank (ZMod 2) S₂ = 3 := by
    rw [finrank_coordSubspace]
    decide
  have hdim_U0 : Module.finrank (ZMod 2) U₀ = 2 := by
    rw [finrank_coordSubspace]
    decide
  have hred : IsRedundantAtomicDecomposition inputA S₁ := by
    rw [isRedundantAtomicDecomposition_iff, isAtomicDecomposition_iff]
    refine ⟨⟨fun A hA ↦ ?_, ?_⟩, ?_⟩
    · rcases Finset.mem_insert.mp hA with rfl | hA
      · exact ha₀₁
      · rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ha₀
        · rw [Finset.mem_singleton.mp hA]
          exact ha₁
    · rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq, id_eq,
        hsup_01, sup_eq_right.mpr hL01_le_S1]
    · rw [hdim_S1, hcard_in]
      decide
  have hdisj_L2 : Disjoint L₂ S₁ := by
    rw [Submodule.disjoint_def]
    intro x hx2 hxS
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx2
    have h2 := hxS 2 (by decide)
    have hc0 : c = 0 := by simpa [e] using h2
    simp [hc0]
  let ch : AtomicOperatorChannel (ZMod 2) (Fin 5 → ZMod 2) :=
    { transmitted := S₁
      inputAtoms := inputA
      survivingAtoms := {L₀}
      insertedAtoms := {L₂}
      isRedundant := hred
      surviving_subset := fun A hA ↦ by
        rw [Finset.mem_singleton.mp hA]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self L₀ {L₁})
      inserted_isAtom := fun B hB ↦ by rwa [Finset.mem_singleton.mp hB]
      inserted_disjoint := fun B hB ↦ by rwa [Finset.mem_singleton.mp hB] }
  have hrec : ch.received = U₀ := by
    rw [ch.received_def, ch.errorSpace_def]
    change ({L₀} : Finset _).sup id ⊔ ({L₂} : Finset _).sup id = U₀
    rw [Finset.sup_singleton, Finset.sup_singleton, id_eq, id_eq, hsup_02]
  have hsurv : ch.survivingSubspace = coordSubspace {0} := by
    rw [ch.survivingSubspace_def, hrec]
    change S₁ ⊓ U₀ = coordSubspace {0}
    rw [coordSubspace_inf]
    congr 1
  have hS1_ne_S2 : S₁ ≠ S₂ := by
    intro heq
    have hm : e 0 ∈ S₂ := heq ▸ single_mem_coordSubspace (by decide)
    have h0 := hm 0 (by decide)
    simp [e] at h0
  let C : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := {S₁, S₂}
  have hC_nontriv : C.Nontrivial := ⟨S₁, Or.inl rfl, S₂, Or.inr rfl, hS1_ne_S2⟩
  have hdim_surv : Module.finrank (ZMod 2) (coordSubspace (F := ZMod 2) ({0} : Finset (Fin 5))) =
      1 := by
    rw [finrank_coordSubspace]
    decide
  have hdim_inf_12 : Module.finrank (ZMod 2) ↥(S₁ ⊓ S₂) = 0 := by
    rw [coordSubspace_inf, finrank_coordSubspace]
    decide
  have hdim_inf_S1_surv :
      Module.finrank (ZMod 2) ↥(S₁ ⊓ coordSubspace (F := ZMod 2) ({0} : Finset (Fin 5))) = 1 := by
    rw [coordSubspace_inf, finrank_coordSubspace]
    decide
  have hdim_inf_U0_surv :
      Module.finrank (ZMod 2) ↥(U₀ ⊓ coordSubspace (F := ZMod 2) ({0} : Finset (Fin 5))) = 1 := by
    rw [coordSubspace_inf, finrank_coordSubspace]
    decide
  have hf0 : atomicDecompCount 2 0 = 1 := atomicDecompCount_zero 2
  have hf1 : atomicDecompCount 2 1 = 1 := by decide
  have hf2 : atomicDecompCount 2 2 = 3 := by decide
  have hf3 : atomicDecompCount 2 3 = 28 := by decide
  have heras : atomicErasureCost ch.transmitted ch.survivingSubspace = 2 := by
    rw [atomicErasureCost_def, hsurv, atomicDist_eq_atomicDecompCount, Nat.card_zmod,
      hdim_S1, hdim_surv, hdim_inf_S1_surv, hf2, hf1]
    norm_num
  have hins : atomicInsertionCost ch.received ch.survivingSubspace = 2 := by
    rw [atomicInsertionCost_def, hrec, hsurv, atomicDist_eq_atomicDecompCount, Nat.card_zmod,
      hdim_U0, hdim_surv, hdim_inf_U0_surv, hf2, hf1]
    norm_num
  have htot : atomicTotalError ch.received ch.transmitted = 4 := by
    rw [ch.atomicTotalError_received_transmitted, heras, hins]
    norm_num
  have hdist_ch : atomicDist ch.received ch.transmitted = 4 := by
    rwa [← atomicTotalError_def]
  have hmin_C : atomicMinDist C = 29 := by
    rw [atomicMinDist_pair hS1_ne_S2, atomicDist_eq_atomicDecompCount, Nat.card_zmod,
      hdim_S1, hdim_S2, hdim_inf_12, hf2, hf3, hf0]
    norm_num
  have hnum_eras : ch.numErasures = 2 := by
    rw [ch.numErasures_def]
    change inputA.card - ({L₀} : Finset _).card = 2
    rw [hcard_in, Finset.card_singleton]
  have hlt : 2 * atomicDist ch.received ch.transmitted < atomicMinDist C := by
    rw [hdist_ch, hmin_C]
    norm_num
  have hS1_mem : ch.transmitted ∈ C := Or.inl rfl
  exact ⟨C, ch, hC_nontriv, hS1_mem, hnum_eras, Finset.card_singleton L₂,
    heras, hins, htot, hmin_C, hlt, (ch.error_erasure_correction hS1_mem).2.2 hlt |>.2⟩

end ConcreteWitnesses

end Papers.arxiv_2603_21390
