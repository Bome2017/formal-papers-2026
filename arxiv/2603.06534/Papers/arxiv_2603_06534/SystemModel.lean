module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Asymmetric Stream Allocation and Linear Decodability in MIMO Coded
   Caching", arXiv:2603.06534 (v3), https://arxiv.org/abs/2603.06534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MIMO Coded Caching System Model and Reference Symmetric Scheduling

This module formalizes the system model and baseline symmetric scheduling quantities for a
multi-antenna (MIMO) coded caching broadcast network serving `K` cache-enabled users (each with `G`
receive antennas) from a base station with `L` transmit antennas and coded caching gain `t`.

## Main declarations

- `Papers.«arxiv-2603.06534».cachedSubfileMask`, `card_subfiles_eq_choose`,
  `card_cachedSubfiles_eq_choose`, `card_multicastGroups_eq_choose`,
  `card_userMulticastGroups_eq_choose`: uncoded Maddah-Ali–Niesen placement splitting each file into
  `\binom{K}{t}` subfiles `W_{\mathcal{P}}` cached at every user `k \in \mathcal{P}`, and multicast
  group multiplicity `\beta_{\mathrm{MC}} = \binom{\Omega - 1}{t}`.
- `Papers.«arxiv-2603.06534».xorCodeword`, `cachedComponent`, `recover_subfile_from_xorCodeword`:
  bitwise XOR delivery codeword `X_{\mathcal{T}}` over `ZMod 2` and cache-aided recovery of each
  user's requested subpacket.
- `Papers.«arxiv-2603.06534».txVector`, `rxSignal`, `slotDeliveryTime`, `totalDeliveryTime`,
  `symmetricRate`: complex MIMO linear transmission/reception vectors and symmetric delivery rate.
- `Papers.«arxiv-2603.06534».symBetaHat`, `symBHat`, `symSHat`, `feasibleSymBetaSet`: reference
  symmetric scheduling invariants, exact binomial divisibility identities, and feasible stream set
  `\mathcal{B}_\Omega`.
- `Papers.«arxiv-2603.06534».symEtaTx`, `symEtaRx`, `symEtaTxFloor`, `symSatRxAntennas`,
  `natFloor_symEtaTx_eq`, `natFloor_symEtaRx_ge_iff`, `feasibleSymBetaSet_eq_of_ge_sat`:
  transmit null-space and receive-dimension limits `\eta_{\mathrm{Tx}}, \eta_{\mathrm{Rx}}` and
  saturation point `G_{\mathrm{sat}} = \hat{\beta} \lfloor \eta_{\mathrm{Tx}} \rfloor`.

## Source correspondence

Corresponds to `Revised_and_Submit_1/SystemModel.tex`
(Section II, Eqs. (1)–(4), `arXiv:2603.06534v3`) and
`Revised_and_Submit_1/SimulationResults.tex` (lines 74–76,
saturation point `G_{\mathrm{sat}}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06534

/-! ### Cache placement and bitwise-XOR codeword recovery -/

/-- Predicate indicating that user `k` stores the subfile indexed by user subset `P` in the
coded-caching placement with gain `t`. -/
def cachedSubfileMask {K : ℕ} (k : Fin K) (t : ℕ) (P : Finset (Fin K)) : Prop :=
  P.card = t ∧ k ∈ P

@[simp]
lemma cachedSubfileMask_iff {K : ℕ} (k : Fin K) (t : ℕ) (P : Finset (Fin K)) :
    cachedSubfileMask k t P ↔ P.card = t ∧ k ∈ P := by
  rw [cachedSubfileMask]

/-- Decidability instance for `cachedSubfileMask`. -/
instance instDecidableCachedSubfileMask {K : ℕ} (k : Fin K) (t : ℕ) :
    DecidablePred (cachedSubfileMask k t) :=
  fun P ↦ decidable_of_iff (P.card = t ∧ k ∈ P) (cachedSubfileMask_iff k t P).symm

/-- Every library file is partitioned into `K.choose t` subfiles indexed by `t`-element subsets of
the `K` users. -/
theorem card_subfiles_eq_choose (K t : ℕ) :
    (Finset.univ.filter fun P : Finset (Fin K) ↦ P.card = t).card = Nat.choose K t := by
  have h : (Finset.univ.filter fun P : Finset (Fin K) ↦ P.card = t) =
      Finset.powersetCard t (Finset.univ : Finset (Fin K)) := by
    ext P
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_fin]

/-- For `1 ≤ t`, each user `k` caches `(K - 1).choose (t - 1)` subfiles per library file. -/
theorem card_cachedSubfiles_eq_choose {K t : ℕ} (ht : 1 ≤ t) (k : Fin K) :
    (Finset.univ.filter fun P : Finset (Fin K) ↦ cachedSubfileMask k t P).card =
      Nat.choose (K - 1) (t - 1) := by
  classical
  have h : (Finset.univ.filter fun P : Finset (Fin K) ↦ cachedSubfileMask k t P) =
      (Finset.powersetCard (t - 1) (Finset.univ.erase k)).image (insert k) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, cachedSubfileMask_iff, true_and,
      Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase]
    constructor
    · rintro ⟨hcard, hk⟩
      refine ⟨P.erase k, ⟨⟨Finset.subset_univ _, Finset.notMem_erase k P⟩, ?_⟩,
        Finset.insert_erase hk⟩
      rw [Finset.card_erase_of_mem hk, hcard]
    · rintro ⟨Q, ⟨⟨_, hnk⟩, hQ⟩, rfl⟩
      exact ⟨by rw [Finset.card_insert_of_notMem hnk, hQ, Nat.sub_add_cancel ht],
        Finset.mem_insert_self k Q⟩
  rw [h, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hk₁ : k ∉ Q₁ := fun hk ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ₁).1 hk)).1 rfl
    have hk₂ : k ∉ Q₂ := fun hk ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ₂).1 hk)).1 rfl
    have h1 := congrArg (fun S ↦ S.erase k) heq
    simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using h1

/-- For `1 ≤ t ≤ K`, each user `k` caches a `t / K` fraction of every file's `K.choose t`
subfiles: `K * #(cached subfiles at k) = t * #(total subfiles)`. -/
theorem cachedSubfiles_mul_eq {K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) (k : Fin K) :
    K * (Finset.univ.filter fun P : Finset (Fin K) ↦ cachedSubfileMask k t P).card =
      t * (Finset.univ.filter fun P : Finset (Fin K) ↦ P.card = t).card := by
  rw [card_cachedSubfiles_eq_choose ht k, card_subfiles_eq_choose]
  have hK : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (ht.trans htK)
  have ht0 : 0 < t := ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0.ne'
  simp only [Nat.succ_sub_one]
  rw [Nat.add_one_mul_choose_eq, Nat.mul_comm]

/-- For an `Ω`-user target set `𝒦`, the family `\mathsf{S}^{\mathcal{K}}` of all
`(t + 1)`-subsets has cardinality `Nat.choose Ω (t + 1)`. -/
theorem card_multicastGroups_eq_choose {K t Ω : ℕ} {𝒦 : Finset (Fin K)}
    (hΩ : 𝒦.card = Ω) :
    (𝒦.powersetCard (t + 1)).card = Nat.choose Ω (t + 1) := by
  rw [Finset.card_powersetCard, hΩ]

/-- Each target user `k ∈ 𝒦` appears in `\beta_{\mathrm{MC}} = \binom{\Omega - 1}{t}`
`(t + 1)`-subsets of an `Ω`-element target user set `𝒦` (`SystemModel.tex:96`). -/
theorem card_userMulticastGroups_eq_choose {K t Ω : ℕ} {𝒦 : Finset (Fin K)}
    (hΩ : 𝒦.card = Ω) {k : Fin K} (hk : k ∈ 𝒦) :
    ((𝒦.powersetCard (t + 1)).filter fun T ↦ k ∈ T).card = Nat.choose (Ω - 1) t := by
  classical
  have h : (𝒦.powersetCard (t + 1)).filter (fun T ↦ k ∈ T) =
      ((𝒦.erase k).powersetCard t).image (insert k) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.subset_erase]
    constructor
    · rintro ⟨⟨hTsub, hTcard⟩, hkT⟩
      refine ⟨T.erase k, ⟨⟨Finset.erase_subset_erase k hTsub |>.trans
        (Finset.erase_subset _ _), Finset.notMem_erase k T⟩, ?_⟩, Finset.insert_erase hkT⟩
      rw [Finset.card_erase_of_mem hkT, hTcard, Nat.add_sub_cancel]
    · rintro ⟨Q, ⟨⟨hQsub, hnk⟩, hQcard⟩, rfl⟩
      exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hk, hQsub⟩,
        by rw [Finset.card_insert_of_notMem hnk, hQcard]⟩, Finset.mem_insert_self k Q⟩
  rw [h, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hk, hΩ]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hk₁ : k ∉ Q₁ := fun hk' ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ₁).1 hk')).1 rfl
    have hk₂ : k ∉ Q₂ := fun hk' ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ₂).1 hk')).1 rfl
    have h1 := congrArg (fun S ↦ S.erase k) heq
    simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using h1

/-- Bitwise-XOR coded-caching multicast codeword `X_{\mathcal{T}}` over `Fin F → ZMod 2` formed
from the requested subfiles `W_{\mathcal{T} \setminus \{j\}, j}` for `j ∈ \mathcal{T}`. -/
def xorCodeword {K N F : ℕ} (req : Fin K → Fin N)
    (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2) (T : Finset (Fin K)) :
    Fin F → ZMod 2 :=
  ∑ j ∈ T, subfile (req j) (T.erase j)

lemma xorCodeword_def {K N F : ℕ} (req : Fin K → Fin N)
    (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2) (T : Finset (Fin K)) :
    xorCodeword req subfile T = ∑ j ∈ T, subfile (req j) (T.erase j) := by
  rw [xorCodeword]

@[simp]
lemma xorCodeword_apply {K N F : ℕ} (req : Fin K → Fin N)
    (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2) (T : Finset (Fin K)) (b : Fin F) :
    xorCodeword req subfile T b = ∑ j ∈ T, subfile (req j) (T.erase j) b := by
  simp [xorCodeword]

/-- Cached XOR interference component available locally to user `k` for multicast group `T`. -/
def cachedComponent {K N F : ℕ} (req : Fin K → Fin N)
    (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2) (T : Finset (Fin K)) (k : Fin K) :
    Fin F → ZMod 2 :=
  ∑ j ∈ T.erase k, subfile (req j) (T.erase j)

lemma cachedComponent_def {K N F : ℕ} (req : Fin K → Fin N)
    (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2) (T : Finset (Fin K)) (k : Fin K) :
    cachedComponent req subfile T k = ∑ j ∈ T.erase k, subfile (req j) (T.erase j) := by
  rw [cachedComponent]

@[simp]
lemma cachedComponent_apply {K N F : ℕ} (req : Fin K → Fin N)
    (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2) (T : Finset (Fin K)) (k : Fin K)
    (b : Fin F) :
    cachedComponent req subfile T k b = ∑ j ∈ T.erase k, subfile (req j) (T.erase j) b := by
  simp [cachedComponent]

/-- For a `(t + 1)`-subset `T` containing `k`, every term `T.erase j` (`j ∈ T.erase k`) in
`cachedComponent` belongs to user `k`'s cache. -/
theorem cachedComponent_all_in_cache {K t : ℕ} {T : Finset (Fin K)} (hcard : T.card = t + 1)
    {k j : Fin K} (hk : k ∈ T) (hj : j ∈ T.erase k) :
    cachedSubfileMask k t (T.erase j) := by
  have hjT : j ∈ T := Finset.mem_of_mem_erase hj
  have hjk : j ≠ k := Finset.ne_of_mem_erase hj
  exact ⟨by rw [Finset.card_erase_of_mem hjT, hcard, Nat.add_sub_cancel],
    Finset.mem_erase.mpr ⟨hjk.symm, hk⟩⟩

/-- After linearly decoding `xorCodeword req subfile T`, user `k ∈ T` recovers its desired missing
subfile `W_{T \setminus \{k\}, k}` by XORing with `cachedComponent req subfile T k`. -/
theorem recover_subfile_from_xorCodeword {K N F : ℕ} (req : Fin K → Fin N)
    (subfile : Fin N → Finset (Fin K) → Fin F → ZMod 2)
    {T : Finset (Fin K)} {k : Fin K} (hk : k ∈ T) :
    xorCodeword req subfile T + cachedComponent req subfile T k =
      subfile (req k) (T.erase k) := by
  ext b
  simp only [Pi.add_apply, xorCodeword_apply, cachedComponent_apply]
  have hsplit := Finset.add_sum_erase T (fun j ↦ subfile (req j) (T.erase j) b) hk
  rw [← hsplit, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ### Complex MIMO transmission, reception, and symmetric rate -/

/-- Complex baseband transmit vector `x = \sum_{s} X_s w_s ∈ \mathbb{C}^L` constructed from
modulated multicast streams `x` and transmit beamforming vectors `w`. -/
def txVector {ι : Type*} [Fintype ι] {L : ℕ} (w : ι → Fin L → ℂ) (x : ι → ℂ) : Fin L → ℂ :=
  ∑ idx, x idx • w idx

lemma txVector_def {ι : Type*} [Fintype ι] {L : ℕ} (w : ι → Fin L → ℂ) (x : ι → ℂ) :
    txVector w x = ∑ idx, x idx • w idx := by
  rw [txVector]

@[simp]
lemma txVector_apply {ι : Type*} [Fintype ι] {L : ℕ} (w : ι → Fin L → ℂ) (x : ι → ℂ)
    (l : Fin L) :
    txVector w x l = ∑ idx, x idx * w idx l := by
  simp [txVector, Finset.sum_apply, smul_eq_mul]

/-- Complex received vector `y_k = H_k x + z_k ∈ \mathbb{C}^G` at a `G`-antenna user. -/
def rxSignal {L G : ℕ} (H : Matrix (Fin G) (Fin L) ℂ) (x : Fin L → ℂ) (z : Fin G → ℂ) :
    Fin G → ℂ :=
  H.mulVec x + z

lemma rxSignal_def {L G : ℕ} (H : Matrix (Fin G) (Fin L) ℂ) (x : Fin L → ℂ) (z : Fin G → ℂ) :
    rxSignal H x z = H.mulVec x + z := by
  rw [rxSignal]

@[simp]
lemma rxSignal_apply {L G : ℕ} (H : Matrix (Fin G) (Fin L) ℂ) (x : Fin L → ℂ) (z : Fin G → ℂ)
    (g : Fin G) :
    rxSignal H x z g = (∑ l, H g l * x l) + z g := by
  simp [rxSignal, Matrix.mulVec, dotProduct]

/-- Normalized transmission time `T(i) = 1 / (\Theta R(i))` of a single delivery slot with
subpacketization `\Theta` and max-min multicast rate `R(i)`. -/
noncomputable def slotDeliveryTime (Θ : ℕ) (R : ℝ) : ℝ :=
  1 / ((Θ : ℝ) * R)

lemma slotDeliveryTime_def (Θ : ℕ) (R : ℝ) :
    slotDeliveryTime Θ R = 1 / ((Θ : ℝ) * R) := by
  rw [slotDeliveryTime]

/-- Single-slot delivery time `1 / (\Theta R)` is positive when `\Theta > 0` and `R > 0`. -/
theorem slotDeliveryTime_pos {Θ : ℕ} (hΘ : 0 < Θ) {R : ℝ} (hR : 0 < R) :
    0 < slotDeliveryTime Θ R := by
  rw [slotDeliveryTime]
  positivity

/-- Total delivery time `T_{\mathrm{total}} = \sum_{i \in [I]} T(i)` across `I` intervals. -/
noncomputable def totalDeliveryTime {I : ℕ} (Θ : ℕ) (R : Fin I → ℝ) : ℝ :=
  ∑ i, slotDeliveryTime Θ (R i)

lemma totalDeliveryTime_def {I : ℕ} (Θ : ℕ) (R : Fin I → ℝ) :
    totalDeliveryTime Θ R = ∑ i, slotDeliveryTime Θ (R i) := by
  rw [totalDeliveryTime]

/-- Total delivery time across `I > 0` positive-rate intervals is strictly positive. -/
theorem totalDeliveryTime_pos {I : ℕ} (hI : 0 < I) {Θ : ℕ} (hΘ : 0 < Θ) {R : Fin I → ℝ}
    (hR : ∀ i, 0 < R i) :
    0 < totalDeliveryTime Θ R := by
  rw [totalDeliveryTime]
  have : Nonempty (Fin I) := ⟨⟨0, hI⟩⟩
  exact Finset.sum_pos (fun i _ ↦ slotDeliveryTime_pos hΘ (hR i)) Finset.univ_nonempty

/-- Symmetric delivery rate `R_{\mathrm{sym}} = K / T_{\mathrm{total}}` (files per second). -/
noncomputable def symmetricRate {I : ℕ} (K Θ : ℕ) (R : Fin I → ℝ) : ℝ :=
  (K : ℝ) / totalDeliveryTime Θ R

lemma symmetricRate_def {I : ℕ} (K Θ : ℕ) (R : Fin I → ℝ) :
    symmetricRate K Θ R = (K : ℝ) / totalDeliveryTime Θ R := by
  rw [symmetricRate]

/-- Symmetric delivery rate is strictly positive whenever `I, K, \Theta > 0` and all slot rates
are positive. -/
theorem symmetricRate_pos {I K Θ : ℕ} (hI : 0 < I) (hK : 0 < K) (hΘ : 0 < Θ)
    {R : Fin I → ℝ} (hR : ∀ i, 0 < R i) :
    0 < symmetricRate K Θ R := by
  rw [symmetricRate]
  exact div_pos (Nat.cast_pos.mpr hK) (totalDeliveryTime_pos hI hΘ hR)

/-- Closed-form symmetric delivery rate `K \Theta R₀ / I` when every slot achieves constant
rate `R₀ > 0`. -/
theorem symmetricRate_const {I K Θ : ℕ} (hI : 0 < I) (hΘ : 0 < Θ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    symmetricRate K Θ (fun _ : Fin I ↦ R₀) = ((K : ℝ) * (Θ : ℝ) * R₀) / (I : ℝ) := by
  have hΘR : (Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΘ.ne'
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  have hR0 : R₀ ≠ 0 := hR₀.ne'
  simp only [symmetricRate, totalDeliveryTime, slotDeliveryTime, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  field_simp

/-! ### Reference symmetric scheduling and feasible stream set -/

/-- Base per-user stream count `\hat{\beta} = (t + 1) / \gcd(t + 1, \Omega)` in reference
symmetric scheduling. -/
def symBetaHat (t Ω : ℕ) : ℕ :=
  (t + 1) / Nat.gcd (t + 1) Ω

lemma symBetaHat_def (t Ω : ℕ) : symBetaHat t Ω = (t + 1) / Nat.gcd (t + 1) Ω := by
  rw [symBetaHat]

/-- Base per-interval codeword count `\hat{B} = \Omega / \gcd(t + 1, \Omega)` in reference
symmetric scheduling. -/
def symBHat (t Ω : ℕ) : ℕ :=
  Ω / Nat.gcd (t + 1) Ω

lemma symBHat_def (t Ω : ℕ) : symBHat t Ω = Ω / Nat.gcd (t + 1) Ω := by
  rw [symBHat]

/-- Number of base intervals `\hat{S} = \binom{\Omega}{t + 1} / \hat{B}` partitioning the
`(t + 1)`-subsets of an `\Omega`-user target set. -/
def symSHat (t Ω : ℕ) : ℕ :=
  Nat.choose Ω (t + 1) / symBHat t Ω

lemma symSHat_def (t Ω : ℕ) : symSHat t Ω = Nat.choose Ω (t + 1) / symBHat t Ω := by
  rw [symSHat]

/-- Product `\hat{\beta} \gcd(t + 1, \Omega) = t + 1`. -/
theorem symBetaHat_mul_gcd (t Ω : ℕ) :
    symBetaHat t Ω * Nat.gcd (t + 1) Ω = t + 1 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left (t + 1) Ω)

/-- Product `\hat{B} \gcd(t + 1, \Omega) = \Omega`. -/
theorem symBHat_mul_gcd (t Ω : ℕ) :
    symBHat t Ω * Nat.gcd (t + 1) Ω = Ω :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right (t + 1) Ω)

/-- Base per-user stream count `\hat{\beta}` is always strictly positive. -/
theorem symBetaHat_pos (t Ω : ℕ) : 0 < symBetaHat t Ω := by
  rw [symBetaHat]
  exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos t) (Nat.gcd_dvd_left (t + 1) Ω))
    (Nat.gcd_pos_of_pos_left Ω (Nat.succ_pos t))

/-- Base per-interval codeword count `\hat{B}` is positive whenever `\Omega > 0`. -/
theorem symBHat_pos {t Ω : ℕ} (hΩ : 0 < Ω) : 0 < symBHat t Ω := by
  rw [symBHat]
  exact Nat.div_pos (Nat.le_of_dvd hΩ (Nat.gcd_dvd_right (t + 1) Ω))
    (Nat.gcd_pos_of_pos_left Ω (Nat.succ_pos t))

/-- Reduced symmetric stream and codeword counts `\hat{\beta}` and `\hat{B}` are coprime. -/
theorem coprime_symBetaHat_symBHat {t Ω : ℕ} :
    Nat.Coprime (symBetaHat t Ω) (symBHat t Ω) := by
  have hg : 0 < Nat.gcd (t + 1) Ω := Nat.gcd_pos_of_pos_left Ω (Nat.succ_pos t)
  exact Nat.coprime_div_gcd_div_gcd hg

private lemma symBetaHat_mul_choose_eq {t Ω : ℕ} (hΩ : 0 < Ω) :
    symBetaHat t Ω * Nat.choose Ω (t + 1) = symBHat t Ω * Nat.choose (Ω - 1) t := by
  have h1 : (t + 1) * Nat.choose Ω (t + 1) = Ω * Nat.choose (Ω - 1) t := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hΩ.ne'
    subst hm
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m t).symm
  have hg : 0 < Nat.gcd (t + 1) Ω := Nat.gcd_pos_of_pos_left Ω (Nat.succ_pos t)
  have h2 : Nat.gcd (t + 1) Ω * (symBetaHat t Ω * Nat.choose Ω (t + 1)) =
      Nat.gcd (t + 1) Ω * (symBHat t Ω * Nat.choose (Ω - 1) t) := by
    calc
      Nat.gcd (t + 1) Ω * (symBetaHat t Ω * Nat.choose Ω (t + 1))
          = (symBetaHat t Ω * Nat.gcd (t + 1) Ω) * Nat.choose Ω (t + 1) := by ring
      _ = (t + 1) * Nat.choose Ω (t + 1) := by rw [symBetaHat_mul_gcd]
      _ = Ω * Nat.choose (Ω - 1) t := h1
      _ = (symBHat t Ω * Nat.gcd (t + 1) Ω) * Nat.choose (Ω - 1) t := by rw [symBHat_mul_gcd]
      _ = Nat.gcd (t + 1) Ω * (symBHat t Ω * Nat.choose (Ω - 1) t) := by ring
  exact Nat.eq_of_mul_eq_mul_left hg h2

/-- `\hat{B}` divides `\binom{\Omega}{t+1}`, so `\hat{S}` is an exact integer whenever
`\Omega > 0`. -/
theorem symBHat_dvd_choose {t Ω : ℕ} (hΩ : 0 < Ω) :
    symBHat t Ω ∣ Nat.choose Ω (t + 1) := by
  have hdvd : symBHat t Ω ∣ symBetaHat t Ω * Nat.choose Ω (t + 1) :=
    ⟨Nat.choose (Ω - 1) t, symBetaHat_mul_choose_eq hΩ⟩
  exact (coprime_symBetaHat_symBHat (t := t) (Ω := Ω)).symm.dvd_of_dvd_mul_left hdvd

/-- `\hat{\beta}` divides `\binom{\Omega - 1}{t}` whenever `\Omega > 0`. -/
theorem symBetaHat_dvd_choose {t Ω : ℕ} (hΩ : 0 < Ω) :
    symBetaHat t Ω ∣ Nat.choose (Ω - 1) t := by
  have hdvd : symBetaHat t Ω ∣ symBHat t Ω * Nat.choose (Ω - 1) t :=
    ⟨Nat.choose Ω (t + 1), (symBetaHat_mul_choose_eq hΩ).symm⟩
  exact (coprime_symBetaHat_symBHat (t := t) (Ω := Ω)).dvd_of_dvd_mul_left hdvd

/-- Product identity `\hat{S} \hat{B} = \binom{\Omega}{t + 1}` for `\Omega > 0`. -/
theorem symSHat_mul_symBHat {t Ω : ℕ} (hΩ : 0 < Ω) :
    symSHat t Ω * symBHat t Ω = Nat.choose Ω (t + 1) :=
  Nat.div_mul_cancel (symBHat_dvd_choose hΩ)

/-- Product identity `\hat{S} \hat{\beta} = \binom{\Omega - 1}{t}` for `\Omega > 0`. -/
theorem symSHat_mul_symBetaHat {t Ω : ℕ} (hΩ : 0 < Ω) :
    symSHat t Ω * symBetaHat t Ω = Nat.choose (Ω - 1) t := by
  have hB : 0 < symBHat t Ω := symBHat_pos hΩ
  have h1 : symBHat t Ω * (symSHat t Ω * symBetaHat t Ω) =
      symBHat t Ω * Nat.choose (Ω - 1) t := by
    calc
      symBHat t Ω * (symSHat t Ω * symBetaHat t Ω)
          = (symSHat t Ω * symBHat t Ω) * symBetaHat t Ω := by ring
      _ = Nat.choose Ω (t + 1) * symBetaHat t Ω := by rw [symSHat_mul_symBHat hΩ]
      _ = symBetaHat t Ω * Nat.choose Ω (t + 1) := by ring
      _ = symBHat t Ω * Nat.choose (Ω - 1) t := symBetaHat_mul_choose_eq hΩ
  exact Nat.eq_of_mul_eq_mul_left hB h1

/-- Base interval count `\hat{S}` is strictly positive whenever `t + 1 \le \Omega`. -/
theorem symSHat_pos {t Ω : ℕ} (hΩ : t + 1 ≤ Ω) : 0 < symSHat t Ω := by
  have hpos : 0 < Ω := Nat.lt_of_lt_of_le (Nat.succ_pos t) hΩ
  have hchoose : 0 < Nat.choose Ω (t + 1) := Nat.choose_pos hΩ
  by_contra h0
  have hz : symSHat t Ω = 0 := Nat.eq_zero_of_not_pos h0
  have hmul := symSHat_mul_symBHat (t := t) hpos
  rw [hz, zero_mul] at hmul
  exact hchoose.ne hmul

/-- Regrouped number of symmetric scheduling columns `S = \delta \hat{S} / \eta`. -/
def symRegroupedIntervals (t Ω η δ : ℕ) : ℕ :=
  (δ * symSHat t Ω) / η

lemma symRegroupedIntervals_def (t Ω η δ : ℕ) :
    symRegroupedIntervals t Ω η δ = (δ * symSHat t Ω) / η := by
  rw [symRegroupedIntervals]

/-- Number of parallel streams decoded per user `\beta = \eta \hat{\beta}` in reference symmetric
scheduling. -/
def symStreamsPerUser (t Ω η : ℕ) : ℕ :=
  η * symBetaHat t Ω

lemma symStreamsPerUser_def (t Ω η : ℕ) :
    symStreamsPerUser t Ω η = η * symBetaHat t Ω := by
  rw [symStreamsPerUser]

/-- Number of multicast codewords `B = \eta \hat{B}` transmitted per interval in reference
symmetric scheduling. -/
def symCodewordsPerSlot (t Ω η : ℕ) : ℕ :=
  η * symBHat t Ω

lemma symCodewordsPerSlot_def (t Ω η : ℕ) :
    symCodewordsPerSlot t Ω η = η * symBHat t Ω := by
  rw [symCodewordsPerSlot]

/-- Total codeword conservation `S B = \delta \binom{\Omega}{t + 1}` under symmetric regrouping
whenever `\eta \mid \delta \hat{S}`. -/
theorem symRegrouped_conservation {t Ω η δ : ℕ} (hΩ : 0 < Ω) (hdiv : η ∣ δ * symSHat t Ω) :
    symRegroupedIntervals t Ω η δ * symCodewordsPerSlot t Ω η = δ * Nat.choose Ω (t + 1) := by
  calc
    symRegroupedIntervals t Ω η δ * symCodewordsPerSlot t Ω η
        = ((δ * symSHat t Ω) / η * η) * symBHat t Ω := by
            simp only [symRegroupedIntervals, symCodewordsPerSlot]; ring
    _ = (δ * symSHat t Ω) * symBHat t Ω := by rw [Nat.div_mul_cancel hdiv]
    _ = δ * (symSHat t Ω * symBHat t Ω) := by ring
    _ = δ * Nat.choose Ω (t + 1) := by rw [symSHat_mul_symBHat hΩ]

/-- Per-interval stream-conservation identity `B (t + 1) = \Omega \beta` in symmetric
scheduling. -/
theorem symCodewordsPerSlot_mul_succ (t Ω η : ℕ) :
    symCodewordsPerSlot t Ω η * (t + 1) = Ω * symStreamsPerUser t Ω η := by
  calc
    symCodewordsPerSlot t Ω η * (t + 1)
        = η * symBHat t Ω * (symBetaHat t Ω * Nat.gcd (t + 1) Ω) := by
            rw [symBetaHat_mul_gcd, symCodewordsPerSlot]
    _ = (symBHat t Ω * Nat.gcd (t + 1) Ω) * (η * symBetaHat t Ω) := by ring
    _ = Ω * symStreamsPerUser t Ω η := by rw [symBHat_mul_gcd, symStreamsPerUser]

/-- Feasible set `\mathcal{B}_\Omega` of parallel streams per user achievable by the reference
symmetric MIMO coded-caching scheduler. -/
def feasibleSymBetaSet (L G t Ω : ℕ) : Set ℕ :=
  {b : ℕ | ∃ η δ : ℕ, 0 < η ∧ 0 < δ ∧ b = η * symBetaHat t Ω ∧ η ∣ δ * symSHat t Ω ∧
    (η : ℝ) ≤ min ((L * symSHat t Ω : ℝ) /
        (1 + (((Ω - t - 1) * symSHat t Ω * symBetaHat t Ω : ℕ) : ℝ)))
      ((G : ℝ) / (symBetaHat t Ω : ℝ))}

lemma feasibleSymBetaSet_def (L G t Ω : ℕ) :
    feasibleSymBetaSet L G t Ω =
      {b : ℕ | ∃ η δ : ℕ, 0 < η ∧ 0 < δ ∧ b = η * symBetaHat t Ω ∧ η ∣ δ * symSHat t Ω ∧
        (η : ℝ) ≤ min ((L * symSHat t Ω : ℝ) /
            (1 + (((Ω - t - 1) * symSHat t Ω * symBetaHat t Ω : ℕ) : ℝ)))
          ((G : ℝ) / (symBetaHat t Ω : ℝ))} := by
  rw [feasibleSymBetaSet]

/-- Decidable arithmetic characterization of `\mathcal{B}_\Omega` for any `(L, G, t, \Omega)`. -/
theorem mem_feasibleSymBetaSet_iff {L G t Ω b : ℕ} :
    b ∈ feasibleSymBetaSet L G t Ω ↔
      ∃ η : ℕ, 0 < η ∧ b = η * symBetaHat t Ω ∧
        η * (1 + (Ω - t - 1) * symSHat t Ω * symBetaHat t Ω) ≤ L * symSHat t Ω ∧
        η * symBetaHat t Ω ≤ G := by
  have hβpos : (0 : ℝ) < symBetaHat t Ω := Nat.cast_pos.mpr (symBetaHat_pos t Ω)
  have hdenpos : (0 : ℝ) < 1 + (((Ω - t - 1) * symSHat t Ω * symBetaHat t Ω : ℕ) : ℝ) := by
    positivity
  constructor
  · rintro ⟨η, _, hη, _, hb, _, hmin⟩
    rw [le_min_iff, le_div_iff₀ hdenpos, le_div_iff₀ hβpos] at hmin
    have hL : η * (1 + (Ω - t - 1) * symSHat t Ω * symBetaHat t Ω) ≤ L * symSHat t Ω := by
      exact_mod_cast hmin.1
    have hG : η * symBetaHat t Ω ≤ G := by
      exact_mod_cast hmin.2
    exact ⟨η, hη, hb, hL, hG⟩
  · rintro ⟨η, hη, hb, hL, hG⟩
    refine ⟨η, η, hη, hη, hb, ⟨symSHat t Ω, rfl⟩, le_min ?_ ?_⟩
    · rw [le_div_iff₀ hdenpos]
      exact_mod_cast hL
    · rw [le_div_iff₀ hβpos]
      exact_mod_cast hG

/-- Arithmetic transmit and receive bounds implied by membership in
`feasibleSymBetaSet L G t Ω`. -/
theorem feasibleSymBetaSet_bounds {L G t Ω b : ℕ} (hb : b ∈ feasibleSymBetaSet L G t Ω) :
    ∃ η : ℕ, 0 < η ∧ b = η * symBetaHat t Ω ∧
      (Ω - t - 1) * symSHat t Ω * b + η ≤ L * symSHat t Ω ∧ b ≤ G := by
  rcases mem_feasibleSymBetaSet_iff.mp hb with ⟨η, hη, rfl, hL, hG⟩
  refine ⟨η, hη, rfl, ?_, hG⟩
  calc
    (Ω - t - 1) * symSHat t Ω * (η * symBetaHat t Ω) + η
        = η * (1 + (Ω - t - 1) * symSHat t Ω * symBetaHat t Ω) := by ring
    _ ≤ L * symSHat t Ω := hL

/-- Every `b ∈ feasibleSymBetaSet L G t Ω` with `t + 1 ≤ Ω` admits `η > 0` with
`b = η * symBetaHat t Ω`, `⌈η / symSHat t Ω⌉₊ + (Ω - t - 1) * b ≤ L`, and `b ≤ G`. -/
theorem ceil_div_symSHat_add_le_of_mem_feasibleSymBetaSet {L G t Ω b : ℕ} (hΩ : t + 1 ≤ Ω)
    (hb : b ∈ feasibleSymBetaSet L G t Ω) :
    ∃ η : ℕ, 0 < η ∧ b = η * symBetaHat t Ω ∧
      Nat.ceil ((η : ℚ) / (symSHat t Ω : ℚ)) + (Ω - t - 1) * b ≤ L ∧ b ≤ G := by
  rcases feasibleSymBetaSet_bounds hb with ⟨η, hη, rfl, hL, hG⟩
  refine ⟨η, hη, rfl, ?_, hG⟩
  have hS : 0 < symSHat t Ω := symSHat_pos hΩ
  have hmL : (Ω - t - 1) * (η * symBetaHat t Ω) ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ hS
    calc
      symSHat t Ω * ((Ω - t - 1) * (η * symBetaHat t Ω))
          = (Ω - t - 1) * symSHat t Ω * (η * symBetaHat t Ω) := by ring
      _ ≤ (Ω - t - 1) * symSHat t Ω * (η * symBetaHat t Ω) + η := Nat.le_add_right _ _
      _ ≤ L * symSHat t Ω := hL
      _ = symSHat t Ω * L := Nat.mul_comm L _
  set q := L - (Ω - t - 1) * (η * symBetaHat t Ω)
  have hq : q + (Ω - t - 1) * (η * symBetaHat t Ω) = L := Nat.sub_add_cancel hmL
  have hηq : η ≤ q * symSHat t Ω := by
    refine Nat.le_of_add_le_add_right (b := (Ω - t - 1) * symSHat t Ω * (η * symBetaHat t Ω)) ?_
    calc
      η + (Ω - t - 1) * symSHat t Ω * (η * symBetaHat t Ω)
          = (Ω - t - 1) * symSHat t Ω * (η * symBetaHat t Ω) + η := Nat.add_comm _ _
      _ ≤ L * symSHat t Ω := hL
      _ = (q + (Ω - t - 1) * (η * symBetaHat t Ω)) * symSHat t Ω := by rw [hq]
      _ = q * symSHat t Ω + (Ω - t - 1) * symSHat t Ω * (η * symBetaHat t Ω) := by ring
  have hSrat : (0 : ℚ) < (symSHat t Ω : ℚ) := Nat.cast_pos.mpr hS
  have hdiv : (η : ℚ) / (symSHat t Ω : ℚ) ≤ (q : ℚ) := by
    rw [div_le_iff₀ hSrat]
    exact_mod_cast hηq
  have hceil : Nat.ceil ((η : ℚ) / (symSHat t Ω : ℚ)) ≤ q := Nat.ceil_le.mpr hdiv
  calc
    Nat.ceil ((η : ℚ) / (symSHat t Ω : ℚ)) + (Ω - t - 1) * (η * symBetaHat t Ω)
        ≤ q + (Ω - t - 1) * (η * symBetaHat t Ω) := Nat.add_le_add_right hceil _
    _ = L := hq

/-- Transmit-side null-space regrouping limit `\eta_{\mathrm{Tx}}` in reference symmetric
scheduling (Eq. (3)). -/
noncomputable def symEtaTx (L t Ω : ℕ) : ℝ :=
  (L * symSHat t Ω : ℝ) / (1 + (((Ω - t - 1) * symSHat t Ω * symBetaHat t Ω : ℕ) : ℝ))

lemma symEtaTx_def (L t Ω : ℕ) :
    symEtaTx L t Ω =
      (L * symSHat t Ω : ℝ) /
        (1 + (((Ω - t - 1) * symSHat t Ω * symBetaHat t Ω : ℕ) : ℝ)) := by
  rw [symEtaTx]

/-- Receive-dimension regrouping limit `\eta_{\mathrm{Rx}} = G / \hat{\beta}` in reference
symmetric scheduling (Eq. (3)). -/
noncomputable def symEtaRx (G t Ω : ℕ) : ℝ :=
  (G : ℝ) / (symBetaHat t Ω : ℝ)

lemma symEtaRx_def (G t Ω : ℕ) :
    symEtaRx G t Ω = (G : ℝ) / (symBetaHat t Ω : ℝ) := by
  rw [symEtaRx]

/-- Integer floor `\lfloor \eta_{\mathrm{Tx}} \rfloor` governing the transmit-limited symmetric
scheduling regime. -/
def symEtaTxFloor (L t Ω : ℕ) : ℕ :=
  (L * symSHat t Ω) / (1 + (Ω - t - 1) * symSHat t Ω * symBetaHat t Ω)

lemma symEtaTxFloor_def (L t Ω : ℕ) :
    symEtaTxFloor L t Ω =
      (L * symSHat t Ω) / (1 + (Ω - t - 1) * symSHat t Ω * symBetaHat t Ω) := by
  rw [symEtaTxFloor]

/-- Real floor `Nat.floor (symEtaTx L t Ω)` equals the exact natural division
`symEtaTxFloor L t Ω`. -/
theorem natFloor_symEtaTx_eq (L t Ω : ℕ) :
    Nat.floor (symEtaTx L t Ω) = symEtaTxFloor L t Ω := by
  rw [symEtaTx, symEtaTxFloor]
  have hnum : (L * symSHat t Ω : ℝ) = ((L * symSHat t Ω : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
  have hden : (1 : ℝ) + (((Ω - t - 1) * symSHat t Ω * symBetaHat t Ω : ℕ) : ℝ) =
      ((1 + (Ω - t - 1) * symSHat t Ω * symBetaHat t Ω : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hnum, hden, Nat.floor_div_eq_div]

/-- Receive-antenna saturation threshold
`G_{\mathrm{sat}} = \hat{\beta} \lfloor \eta_{\mathrm{Tx}} \rfloor` beyond which
`\mathcal{B}_\Omega` ceases to expand with `G`. -/
def symSatRxAntennas (L t Ω : ℕ) : ℕ :=
  symBetaHat t Ω * symEtaTxFloor L t Ω

lemma symSatRxAntennas_def (L t Ω : ℕ) :
    symSatRxAntennas L t Ω = symBetaHat t Ω * symEtaTxFloor L t Ω := by
  rw [symSatRxAntennas]

/-- Receive-side regrouping reaches `\lfloor \eta_{\mathrm{Tx}} \rfloor` if and only if
`G \ge G_{\mathrm{sat}}`. -/
theorem natFloor_symEtaRx_ge_iff {L G t Ω : ℕ} :
    symEtaTxFloor L t Ω ≤ Nat.floor (symEtaRx G t Ω) ↔ symSatRxAntennas L t Ω ≤ G := by
  rw [symEtaRx, Nat.floor_div_eq_div, Nat.le_div_iff_mul_le (symBetaHat_pos t Ω),
    symSatRxAntennas, Nat.mul_comm]

/-- Once `G \ge G_{\mathrm{sat}}`, the feasible symmetric stream set `\mathcal{B}_\Omega`
saturates and equals its value at `G = G_{\mathrm{sat}}`. -/
theorem feasibleSymBetaSet_eq_of_ge_sat {L G t Ω : ℕ} (hG : symSatRxAntennas L t Ω ≤ G) :
    feasibleSymBetaSet L G t Ω = feasibleSymBetaSet L (symSatRxAntennas L t Ω) t Ω := by
  ext b
  simp only [mem_feasibleSymBetaSet_iff]
  have hden : 0 < 1 + (Ω - t - 1) * symSHat t Ω * symBetaHat t Ω :=
    Nat.add_pos_left Nat.zero_lt_one _
  constructor
  · rintro ⟨η, hη, hb, hL, _⟩
    have hη_le : η ≤ symEtaTxFloor L t Ω := by
      rw [symEtaTxFloor, Nat.le_div_iff_mul_le hden]
      exact hL
    have hsat : η * symBetaHat t Ω ≤ symSatRxAntennas L t Ω := by
      rw [symSatRxAntennas, Nat.mul_comm (symBetaHat t Ω)]
      exact Nat.mul_le_mul_right (symBetaHat t Ω) hη_le
    exact ⟨η, hη, hb, hL, hsat⟩
  · rintro ⟨η, hη, hb, hL, hsat⟩
    exact ⟨η, hη, hb, hL, hsat.trans hG⟩

end Papers.arxiv_2603_06534
