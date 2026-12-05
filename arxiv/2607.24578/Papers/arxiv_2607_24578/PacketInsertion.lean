module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import PaperLib.InformationTheory.Coding.WeightShell
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# RLNC Packet Encoding, Full-Rank Decoding, and Dummy-Packet Insertion

Formalizes Section II and Section III-A of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed,
*Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`) over
$\mathbb{F}_2 = \mathrm{ZMod}\, 2$ under standard Lean axioms:

1. **Section II — RLNC Encoding and Full-Rank Decoding**: packet blocks
   `Matrix (Fin N) (Fin n) (ZMod 2)`, `rlncPacket` (`a ᵥ* P = ∑ i, a i • P i`), uniform coding
   vectors `PMF.uniformFintype (Fin N → ZMod 2)` with symmetric Bernoulli($1/2$) marginals, square
   (`B⁻¹ * (B * P) = P`) and rectangular (`B.rank = N ↔ ∃ L, L * B = 1`) full-rank recovery via
   `rlncDecode`, and rank-deficiency non-recovery (`B.rank < N → ∃ P' ≠ P, B * P' = B * P`).
2. **Section III-A — Synchronization States and Dummy Insertion**: weight-`D` state shell
   `TauCeti.weightShell (Fin N) (ZMod 2) D` of cardinality `N.choose D`, prefix counters
   `dataIndex` and `dummyIndex`, insertion/extraction maps `insertDummy`, `extractData`,
   `extractDummy`, bijection `insertDummyEquiv`, and the state-combination isolation identity
   `s ᵥ* insertDummy x d s hs = ∑ k : Fin D, d k`.

## Main declarations

* `rlncPacket`, `rlncDecode`, `pi_uniformFintype_bitVec`, `map_coord_uniformFintype`,
  `mul_row_eq_rlncPacket`, `rank_eq_iff_isUnit`, `nonsing_inv_mul_recover`,
  `rank_eq_iff_exists_leftInverse`, `leftInverse_mul_recover`, `rank_eq_iff_mul_right_injective`,
  `exists_ne_and_mul_eq_of_rank_lt`.
* `card_weightShell_zmod_two`, `dataIndex`, `dummyIndex`, `dataIndex_succ_eq_card_le`,
  `dataIndex_lt_of_eq_zero`, `dummyIndex_lt_of_ne_zero`, `dataPosEquiv`, `dummyPosEquiv`,
  `insertDummy`, `extractData`, `extractDummy`, `insertDummyEquiv`, `vecMul_insertDummy`,
  `rlncPacket_insertDummy_self`, `vecMul_eq_sum_extractDummy`.

## Source correspondence

* Section II (`\label{eq:RLNC-packet}`, `\label{eq:RLNC-decoding-Bob}`,
  `\label{eq:RLNC-decoding-Eve}`): `rlncPacket`, `rlncPacket_def`, `rlncPacket_apply`,
  `rlncPacket_eq_sum`, `pi_uniformFintype_bitVec`, `map_coord_uniformFintype`,
  `map_coord_uniformFintype_apply`, `mul_row_eq_rlncPacket`, `snoc_mul_eq_snoc_rlncPacket`,
  `mem_range_vecMulLinear_of_rank_eq`, `rank_snoc_of_rank_eq`, `rank_eq_iff_isUnit`,
  `isUnit_of_rank_eq`, `nonsing_inv_mul_recover`, `rank_eq_iff_exists_leftInverse`,
  `leftInverse_mul_recover`, `rlncDecode`, `rlncDecode_mul_of_rank_eq`,
  `rlncDecode_eq_nonsing_inv_mul`, `rank_eq_iff_mul_right_injective`,
  `exists_ne_and_mul_eq_of_rank_lt`.
* Section III-A (`\label{section:structure}`, `\label{eq:insertion}`):
  `card_weightShell_zmod_two`, `dataIndex`, `dummyIndex`, `dataIndex_add_dummyIndex`,
  `dataIndex_succ_eq_card_le`, `dummyIndex_succ_eq_card_le`, `dataIndex_lt_of_eq_zero`,
  `dummyIndex_lt_of_ne_zero`, `dataPosEquiv`, `dummyPosEquiv`, `insertDummy`, `extractData`,
  `extractDummy`, `insertDummyEquiv`, `vecMul_insertDummy`, `rlncPacket_insertDummy_self`,
  `vecMul_eq_sum_extractDummy`.
-/

public section

namespace Papers.arxiv_2607_24578

open scoped BigOperators ENNReal
open Finset Function Matrix

section Helpers
private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl


private lemma pmf_eq_uniformFintype_of_const {H : Type*} [Fintype H] [Nonempty H]
    (p : PMF H) (hconst : ∀ h₁ h₂ : H, p h₁ = p h₂) : p = PMF.uniformFintype H := by
  obtain ⟨h₀⟩ := ‹Nonempty H›
  have hsum : ∑ h : H, p h = 1 := (tsum_fintype fun h ↦ p h).symm.trans p.tsum_coe
  have hcard : (Fintype.card H : ℝ≥0∞) * p h₀ = 1 := by
    have hcongr : ∑ h : H, p h = ∑ _ : H, p h₀ := Finset.sum_congr rfl fun h _ ↦ hconst h h₀
    rwa [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hp₀ : p h₀ = (Fintype.card H : ℝ≥0∞)⁻¹ := by
    have hne0 : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnetop : (Fintype.card H : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc p h₀ = (Fintype.card H : ℝ≥0∞)⁻¹ * ((Fintype.card H : ℝ≥0∞) * p h₀) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      _ = (Fintype.card H : ℝ≥0∞)⁻¹ := by rw [hcard, mul_one]
  ext h; rw [hconst h h₀, hp₀, PMF.uniformFintype_apply]

private lemma map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b; rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (by rw [h, e.symm_apply_apply])
    simp [hne]


private lemma map_uniformFintype_affine_of_surjective
    {G H : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [AddCommGroup H] [Fintype H] [Nonempty H]
    (f : G →+ H) (hf : Function.Surjective f) (c : H) :
    (PMF.uniformFintype G).map (fun g ↦ f g + c) = PMF.uniformFintype H := by
  classical
  refine pmf_eq_uniformFintype_of_const _ fun h₁ h₂ ↦ ?_
  obtain ⟨g₀, hg₀⟩ := hf (h₁ - h₂)
  have hshift : ((PMF.uniformFintype G).map (Equiv.addRight g₀)).map (fun g ↦ f g + c) =
      (PMF.uniformFintype G).map (fun g ↦ f g + c) := by rw [map_uniformFintype_equiv]
  conv_lhs => rw [← hshift, PMF.map_comp]
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun g ↦ ?_
  have heq : (h₁ = f (g + g₀) + c) ↔ (h₂ = f g + c) := by
    rw [map_add, hg₀]
    refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ by subst h; abel⟩
    have h0 := sub_eq_zero.mpr h; abel_nf at h0 ⊢; exact h0.symm ▸ by abel
  change (if h₁ = f (g + g₀) + c then PMF.uniformFintype G g else 0) =
    if h₂ = f g + c then PMF.uniformFintype G g else 0
  by_cases h₂eq : h₂ = f g + c
  · have h₁eq : h₁ = f (g + g₀) + c := heq.mpr h₂eq; rw [map_add] at h₁eq; simp [h₁eq, h₂eq]
  · have h₁ne : h₁ ≠ f (g + g₀) + c := mt heq.mp h₂eq; rw [map_add] at h₁ne; simp [h₁ne, h₂eq]


end Helpers

/-! ### Section II: RLNC packet encoding, coding vectors, and full-rank decoding -/

section RLNC

/-- An RLNC-encoded packet over $\mathbb{F}_2$: given a block `P : Matrix (Fin N) (Fin n) (ZMod 2)`
and a binary coding vector `a : Fin N → ZMod 2`, forms `a ᵥ* P`. -/
def rlncPacket {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (a : Fin N → ZMod 2) : Fin n → ZMod 2 := a ᵥ* P
/-- Definitional unfolding of `rlncPacket`. -/
theorem rlncPacket_def {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (a : Fin N → ZMod 2) : rlncPacket P a = a ᵥ* P := by rfl
@[simp, grind =]
theorem rlncPacket_apply {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (a : Fin N → ZMod 2) (j : Fin n) : rlncPacket P a j = ∑ i : Fin N, a i * P i j := by rfl

/-- Expansion of `rlncPacket` as the sum $\sum_{i=1}^N a_i p_i$ of scaled rows. -/
theorem rlncPacket_eq_sum {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (a : Fin N → ZMod 2) : rlncPacket P a = ∑ i : Fin N, a i • P i := by
  ext j; simp [rlncPacket_apply, Finset.sum_apply]

@[simp] theorem rlncPacket_zero_right {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2)) :
    rlncPacket P 0 = 0 := Matrix.zero_vecMul P
@[simp] theorem rlncPacket_zero_left {N n : ℕ} (a : Fin N → ZMod 2) :
    rlncPacket (0 : Matrix (Fin N) (Fin n) (ZMod 2)) a = 0 := Matrix.vecMul_zero a

/-- Additivity of `rlncPacket` in the coding vector `a`. -/
theorem rlncPacket_add_right {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (a₁ a₂ : Fin N → ZMod 2) : rlncPacket P (a₁ + a₂) = rlncPacket P a₁ + rlncPacket P a₂ := by
  ext j; simp [rlncPacket_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rlncPacket` in the coding vector `a`. -/
theorem rlncPacket_smul_right {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (c : ZMod 2) (a : Fin N → ZMod 2) : rlncPacket P (c • a) = c • rlncPacket P a :=
  Matrix.smul_vecMul c a P

/-- Additivity of `rlncPacket` in the packet block matrix `P`. -/
theorem rlncPacket_add_left {N n : ℕ} (P₁ P₂ : Matrix (Fin N) (Fin n) (ZMod 2))
    (a : Fin N → ZMod 2) : rlncPacket (P₁ + P₂) a = rlncPacket P₁ a + rlncPacket P₂ a := by
  ext j; simp [rlncPacket_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rlncPacket` in the packet block matrix `P`. -/
theorem rlncPacket_smul_left {N n : ℕ} (c : ZMod 2)
    (P : Matrix (Fin N) (Fin n) (ZMod 2)) (a : Fin N → ZMod 2) :
    rlncPacket (c • P) a = c • rlncPacket P a := by
  ext j; simp [rlncPacket_apply, Finset.mul_sum, mul_left_comm]

@[simp] theorem rlncPacket_single {N n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2)) (i : Fin N) :
    rlncPacket P (Pi.single i 1) = P i := by ext j; simp [rlncPacket_apply, Pi.single_apply]

/-- Independent symmetric Bernoulli($1/2$) coordinates on `Fin N → ZMod 2` induce
`PMF.uniformFintype (Fin N → ZMod 2)`. -/
theorem pi_uniformFintype_bitVec (N : ℕ) :
    PMF.pi (fun _ : Fin N ↦ PMF.uniformFintype (ZMod 2)) =
      PMF.uniformFintype (Fin N → ZMod 2) := by
  ext a
  simp [PMF.pi_apply, PMF.uniformFintype_apply, ZMod.card, ENNReal.inv_pow]

/-- Every coordinate marginal of `PMF.uniformFintype (Fin N → ZMod 2)` is
`PMF.uniformFintype (ZMod 2)`. -/
theorem map_coord_uniformFintype {N : ℕ} (i : Fin N) :
    (PMF.uniformFintype (Fin N → ZMod 2)).map (fun a ↦ a i) = PMF.uniformFintype (ZMod 2) := by
  let proj : (Fin N → ZMod 2) →+ ZMod 2 := Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) i
  simpa [proj] using map_uniformFintype_affine_of_surjective proj
    (fun b ↦ ⟨Pi.single i b, by simp [proj]⟩) 0

/-- Each coordinate `a i` of a uniform binary coding vector takes each bit value with probability
$1/2$. -/
theorem map_coord_uniformFintype_apply {N : ℕ} (i : Fin N) (b : ZMod 2) :
    ((PMF.uniformFintype (Fin N → ZMod 2)).map (fun a ↦ a i)) b = 2⁻¹ := by
  rw [map_coord_uniformFintype i, PMF.uniformFintype_apply, ZMod.card]; norm_num

/-- Row `t` of the accumulated received packet matrix `B * P` equals `rlncPacket P (B t)`. -/
theorem mul_row_eq_rlncPacket {m N n : ℕ} (B : Matrix (Fin m) (Fin N) (ZMod 2))
    (P : Matrix (Fin N) (Fin n) (ZMod 2)) (t : Fin m) : (B * P) t = rlncPacket P (B t) := by
  ext j; simp [rlncPacket_apply, Matrix.mul_apply]

/-- Appending coding vector `a` to `B` appends `rlncPacket P a` to the received packet matrix. -/
theorem snoc_mul_eq_snoc_rlncPacket {m N n : ℕ} (B : Matrix (Fin m) (Fin N) (ZMod 2))
    (P : Matrix (Fin N) (Fin n) (ZMod 2)) (a : Fin N → ZMod 2) :
    Matrix.of (Fin.snoc B a) * P = Matrix.of (Fin.snoc (B * P) (rlncPacket P a)) := by
  ext t j; refine Fin.lastCases ?_ (fun i ↦ ?_) t
  · have hL : ∀ k, Matrix.of (Fin.snoc B a) (Fin.last m) k = a k :=
      fun k ↦ congrFun (Fin.snoc_last (α := fun _ ↦ Fin N → ZMod 2) a B) k
    have hR : Matrix.of (Fin.snoc (B * P) (rlncPacket P a)) (Fin.last m) j = rlncPacket P a j :=
      congrFun (Fin.snoc_last (α := fun _ ↦ Fin n → ZMod 2) (rlncPacket P a) (B * P)) j
    rw [hR, Matrix.mul_apply, rlncPacket_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hL k]
  · have hL : ∀ k, Matrix.of (Fin.snoc B a) i.castSucc k = B i k :=
      fun k ↦ congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin N → ZMod 2) a B i) k
    have hR : Matrix.of (Fin.snoc (B * P) (rlncPacket P a)) i.castSucc j = (B * P) i j :=
      congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin n → ZMod 2) (rlncPacket P a) (B * P) i) j
    rw [hR, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hL k]

/-- Once `B.rank = N`, every coding vector `a : Fin N → ZMod 2` lies in `row(B)`. -/
theorem mem_range_vecMulLinear_of_rank_eq {m N : ℕ}
    {B : Matrix (Fin m) (Fin N) (ZMod 2)} (hB : B.rank = N) (a : Fin N → ZMod 2) :
    a ∈ LinearMap.range B.vecMulLinear :=
  B.vecMul_surjective_iff_rank_eq_card.mpr (hB.trans (Fintype.card_fin N).symm) a

/-- Once `B.rank = N`, appending any additional coding vector `a` preserves `rank = N`. -/
theorem rank_snoc_of_rank_eq {m N : ℕ} {B : Matrix (Fin m) (Fin N) (ZMod 2)}
    (hB : B.rank = N) (a : Fin N → ZMod 2) : (Matrix.of (Fin.snoc B a)).rank = N := by
  refine le_antisymm (Matrix.rank_le_width _) ?_
  have hsub : B = (Matrix.of (Fin.snoc B a)).submatrix Fin.castSucc id := Matrix.ext fun i j ↦
    (congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin N → ZMod 2) a B i) j).symm
  calc N = B.rank := hB.symm
    _ = ((Matrix.of (Fin.snoc B a)).submatrix Fin.castSucc id).rank := congrArg Matrix.rank hsub
    _ ≤ (Matrix.of (Fin.snoc B a)).rank := Matrix.rank_submatrix_le _ _ _

/-- A square binary decoding matrix `B : Matrix (Fin N) (Fin N) (ZMod 2)` has rank `N` iff
`IsUnit B`. -/
theorem rank_eq_iff_isUnit {N : ℕ} (B : Matrix (Fin N) (Fin N) (ZMod 2)) :
    B.rank = N ↔ IsUnit B := by
  rw [← B.vecMul_surjective_iff_isUnit, B.vecMul_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- Full rank `B.rank = N` implies `IsUnit B` for a square binary matrix. -/
theorem isUnit_of_rank_eq {N : ℕ} {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : B.rank = N) :
    IsUnit B := (rank_eq_iff_isUnit B).mp hB

/-- Square full-rank RLNC decoding: when `B.rank = N`, `B⁻¹ * (B * P) = P`. -/
theorem nonsing_inv_mul_recover {N n : ℕ} {B : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hB : B.rank = N) (P : Matrix (Fin N) (Fin n) (ZMod 2)) : B⁻¹ * (B * P) = P :=
  B.nonsing_inv_mul_cancel_left P (B.isUnit_iff_isUnit_det.mp (isUnit_of_rank_eq hB))

/-- Rectangular full-column-rank characterization: `B : Matrix (Fin m) (Fin N) (ZMod 2)` has rank
`N` iff it admits a left inverse `L : Matrix (Fin N) (Fin m) (ZMod 2)` satisfying `L * B = 1`. -/
theorem rank_eq_iff_exists_leftInverse {m N : ℕ} (B : Matrix (Fin m) (Fin N) (ZMod 2)) :
    B.rank = N ↔ ∃ L : Matrix (Fin N) (Fin m) (ZMod 2), L * B = 1 := by
  rw [← B.vecMul_surjective_iff_exists_left_inverse, B.vecMul_surjective_iff_rank_eq_card,
    Fintype.card_fin]

/-- Any left inverse `L` of `B` (`L * B = 1`) recovers `P` from `B * P`. -/
theorem leftInverse_mul_recover {m N n : ℕ} {B : Matrix (Fin m) (Fin N) (ZMod 2)}
    {L : Matrix (Fin N) (Fin m) (ZMod 2)} (hL : L * B = 1)
    (P : Matrix (Fin N) (Fin n) (ZMod 2)) : L * (B * P) = P := by
  rw [← Matrix.mul_assoc, hL, Matrix.one_mul]

/-- Canonical RLNC block decoder applying a left inverse of `B` when one exists (`0` otherwise). -/
noncomputable def rlncDecode {m N n : ℕ} (B : Matrix (Fin m) (Fin N) (ZMod 2))
    (Q : Matrix (Fin m) (Fin n) (ZMod 2)) : Matrix (Fin N) (Fin n) (ZMod 2) := by
  classical exact if h : ∃ L : Matrix (Fin N) (Fin m) (ZMod 2), L * B = 1 then h.choose * Q else 0
/-- Definitional expansion of `rlncDecode`. -/
theorem rlncDecode_def {m N n : ℕ} (B : Matrix (Fin m) (Fin N) (ZMod 2))
    (Q : Matrix (Fin m) (Fin n) (ZMod 2)) :
    rlncDecode B Q = by
      classical
      exact if h : ∃ L : Matrix (Fin N) (Fin m) (ZMod 2), L * B = 1 then h.choose * Q else 0 := by
  rfl

@[simp, grind =]
theorem rlncDecode_mul_of_rank_eq {m N n : ℕ} {B : Matrix (Fin m) (Fin N) (ZMod 2)}
    (hB : B.rank = N) (P : Matrix (Fin N) (Fin n) (ZMod 2)) : rlncDecode B (B * P) = P := by
  classical
  have hex := (rank_eq_iff_exists_leftInverse B).mp hB
  rw [rlncDecode_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact leftInverse_mul_recover hex.choose_spec P

/-- For a square full-rank matrix `B`, `rlncDecode B Q` coincides with `B⁻¹ * Q`. -/
theorem rlncDecode_eq_nonsing_inv_mul {N n : ℕ} {B : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hB : B.rank = N) (Q : Matrix (Fin N) (Fin n) (ZMod 2)) : rlncDecode B Q = B⁻¹ * Q := by
  classical
  have hex := (rank_eq_iff_exists_leftInverse B).mp hB
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp (isUnit_of_rank_eq hB)
  have hL : hex.choose = B⁻¹ := by
    calc hex.choose = hex.choose * B * B⁻¹ := (Matrix.mul_nonsing_inv_cancel_right B _ hdet).symm
      _ = B⁻¹ := by rw [hex.choose_spec, Matrix.one_mul]
  rw [rlncDecode_def, dite_eq_left_of_eq_true (eq_true hex), hL]

/-- Rank-deficiency non-recovery: if `B.rank < N` and `0 < n`, then for every block `P` there
exists `P' ≠ P` producing the identical observation matrix `B * P' = B * P`. -/
theorem exists_ne_and_mul_eq_of_rank_lt {m N n : ℕ}
    {B : Matrix (Fin m) (Fin N) (ZMod 2)} (hB : B.rank < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin n) (ZMod 2)) :
    ∃ P' : Matrix (Fin N) (Fin n) (ZMod 2), P' ≠ P ∧ B * P' = B * P := by
  have hker_dim : B.rank + Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) = N := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      B.mulVecLin.finrank_range_add_finrank_ker
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) := by omega
  obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  let j₀ : Fin n := ⟨0, hn⟩
  let Δ : Matrix (Fin N) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ if j = j₀ then v i else 0
  have hΔ_ne : Δ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact fun h0 ↦ hi (by simpa [Δ] using congrFun (congrFun h0 i) j₀)
  have hBΔ : B * Δ = 0 := by
    ext t j; by_cases hj : j = j₀
    · subst hj; simpa [Δ, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hv_ker t
    · simp [Δ, Matrix.mul_apply, hj]
  exact ⟨P + Δ, fun h ↦ hΔ_ne (add_eq_left.mp h), by rw [Matrix.mul_add, hBΔ, add_zero]⟩

/-- For `0 < n`, `B.rank = N` iff `P ↦ B * P` is injective on `N × n` blocks. -/
theorem rank_eq_iff_mul_right_injective {m N n : ℕ} (hn : 0 < n)
    (B : Matrix (Fin m) (Fin N) (ZMod 2)) :
    B.rank = N ↔ Function.Injective (fun P : Matrix (Fin N) (Fin n) (ZMod 2) ↦ B * P) := by
  refine ⟨fun hB P₁ P₂ hmul ↦ ?_, fun hinj ↦ ?_⟩
  · dsimp only at hmul; obtain ⟨L, hL⟩ := (rank_eq_iff_exists_leftInverse B).mp hB
    rw [← leftInverse_mul_recover hL P₁, ← leftInverse_mul_recover hL P₂, hmul]
  · by_contra hne
    obtain ⟨P', hP'ne, hmul⟩ :=
      exists_ne_and_mul_eq_of_rank_lt (lt_of_le_of_ne (Matrix.rank_le_width B) hne) hn 0
    exact hP'ne (hinj hmul)

end RLNC

/-! ### Section III-A: Synchronization state shell and dummy-packet insertion -/

section Insertion

/-- Binary synchronization states in `Fin N → ZMod 2` of weight `D` have count `N.choose D`. -/
theorem card_weightShell_zmod_two (N D : ℕ) :
    (TauCeti.weightShell (Fin N) (ZMod 2) D).card = N.choose D := by
  simp [TauCeti.card_weightShell, ZMod.card]

/-- Zero-indexed prefix counter of original-packet slots (`s i = 0`) strictly preceding `j`. -/
def dataIndex {N : ℕ} (s : Fin N → ZMod 2) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ i < j ∧ s i = 0).card
/-- Definitional expansion of `dataIndex`. -/
theorem dataIndex_def {N : ℕ} (s : Fin N → ZMod 2) (j : Fin N) :
    dataIndex s j = (Finset.univ.filter fun i : Fin N ↦ i < j ∧ s i = 0).card := by rfl

/-- Zero-indexed prefix counter of dummy-packet slots (`s i ≠ 0`) strictly preceding `j`. -/
def dummyIndex {N : ℕ} (s : Fin N → ZMod 2) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ i < j ∧ s i ≠ 0).card
/-- Definitional expansion of `dummyIndex`. -/
theorem dummyIndex_def {N : ℕ} (s : Fin N → ZMod 2) (j : Fin N) :
    dummyIndex s j = (Finset.univ.filter fun i : Fin N ↦ i < j ∧ s i ≠ 0).card := by rfl

/-- At every slot `j : Fin N`, `dataIndex s j + dummyIndex s j = (j : ℕ)`. -/
theorem dataIndex_add_dummyIndex {N : ℕ} (s : Fin N → ZMod 2) (j : Fin N) :
    dataIndex s j + dummyIndex s j = (j : ℕ) := by
  have heq0 : (Finset.univ.filter fun i : Fin N ↦ i < j ∧ s i = 0) =
      (Finset.Iio j).filter (fun i ↦ s i = 0) := by ext i; simp
  have heq1 : (Finset.univ.filter fun i : Fin N ↦ i < j ∧ s i ≠ 0) =
      (Finset.Iio j).filter (fun i ↦ ¬ s i = 0) := by ext i; simp
  rw [dataIndex_def, dummyIndex_def, heq0, heq1,
    Finset.card_filter_add_card_filter_not, Fin.card_Iio]

private lemma filter_le_eq_insert_lt {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    {j : Fin N} (hj : p j) :
    (Finset.univ.filter fun i : Fin N ↦ i ≤ j ∧ p i) =
      insert j (Finset.univ.filter fun i : Fin N ↦ i < j ∧ p i) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun ⟨hle, hi⟩ ↦ (lt_or_eq_of_le hle).elim (fun hlt ↦ .inr ⟨hlt, hi⟩) .inl,
    fun h ↦ h.elim (fun hEq ↦ ⟨hEq.le, hEq ▸ hj⟩) fun ⟨hlt, hi⟩ ↦ ⟨hlt.le, hi⟩⟩

/-- When `s j = 0`, `dataIndex s j + 1` equals $\iota(j) = |\{i \le j : s_i = 0\}|$. -/
theorem dataIndex_succ_eq_card_le {N : ℕ} (s : Fin N → ZMod 2) {j : Fin N} (hj : s j = 0) :
    dataIndex s j + 1 = (Finset.univ.filter fun i : Fin N ↦ i ≤ j ∧ s i = 0).card := by
  rw [filter_le_eq_insert_lt (fun i ↦ s i = 0) hj, Finset.card_insert_of_notMem (by simp),
    dataIndex_def]

/-- When `s j ≠ 0`, `dummyIndex s j + 1` equals $|\{i \le j : s_i \ne 0\}|$. -/
theorem dummyIndex_succ_eq_card_le {N : ℕ} (s : Fin N → ZMod 2) {j : Fin N} (hj : s j ≠ 0) :
    dummyIndex s j + 1 = (Finset.univ.filter fun i : Fin N ↦ i ≤ j ∧ s i ≠ 0).card := by
  rw [filter_le_eq_insert_lt (fun i ↦ s i ≠ 0) hj, Finset.card_insert_of_notMem (by simp),
    dummyIndex_def]

private lemma prefix_filter_lt_of_lt {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    {i j : Fin N} (hij : i < j) (hi : p i) :
    (Finset.univ.filter fun k : Fin N ↦ k < i ∧ p k).card <
      (Finset.univ.filter fun k : Fin N ↦ k < j ∧ p k).card := by
  have hsub : insert i (Finset.univ.filter fun k : Fin N ↦ k < i ∧ p k) ⊆
      Finset.univ.filter fun k : Fin N ↦ k < j ∧ p k := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.elim (fun hEq ↦ ⟨hEq ▸ hij, hEq ▸ hi⟩) fun ⟨hki, hkp⟩ ↦ ⟨hki.trans hij, hkp⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at hle; omega

/-- Strict monotonicity of `dataIndex s` across slots `i < j` when `s i = 0`. -/
theorem dataIndex_strictMono_of_lt {N : ℕ} {s : Fin N → ZMod 2} {i j : Fin N}
    (hij : i < j) (hi : s i = 0) : dataIndex s i < dataIndex s j :=
  prefix_filter_lt_of_lt (fun k ↦ s k = 0) hij hi

/-- Strict monotonicity of `dummyIndex s` across slots `i < j` when `s i ≠ 0`. -/
theorem dummyIndex_strictMono_of_lt {N : ℕ} {s : Fin N → ZMod 2} {i j : Fin N}
    (hij : i < j) (hi : s i ≠ 0) : dummyIndex s i < dummyIndex s j :=
  prefix_filter_lt_of_lt (fun k ↦ s k ≠ 0) hij hi

private lemma card_filter_eq_zero_of_hammingNorm {N D : ℕ} {s : Fin N → ZMod 2}
    (hs : hammingNorm s = D) : (Finset.univ.filter fun i : Fin N ↦ s i = 0).card = N - D := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun i ↦ s i = 0)
  rw [Finset.card_fin] at hpart
  have hnorm : (Finset.univ.filter fun i : Fin N ↦ ¬ s i = 0).card = D := hs; omega

private lemma prefix_filter_lt_card {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    {j : Fin N} (hj : p j) :
    (Finset.univ.filter fun i : Fin N ↦ i < j ∧ p i).card <
      (Finset.univ.filter p).card := by
  have hsub : insert j (Finset.univ.filter fun i : Fin N ↦ i < j ∧ p i) ⊆
      Finset.univ.filter p := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.elim (fun hEq ↦ hEq ▸ hj) And.right
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at hle; omega

/-- When `hammingNorm s = D` and `s j = 0`, `dataIndex s j < N - D`. -/
theorem dataIndex_lt_of_eq_zero {N D : ℕ} {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    {j : Fin N} (hj : s j = 0) : dataIndex s j < N - D :=
  (prefix_filter_lt_card (fun i ↦ s i = 0) hj).trans_eq (card_filter_eq_zero_of_hammingNorm hs)

/-- When `hammingNorm s = D` and `s j ≠ 0`, `dummyIndex s j < D`. -/
theorem dummyIndex_lt_of_ne_zero {N D : ℕ} {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    {j : Fin N} (hj : s j ≠ 0) : dummyIndex s j < D :=
  (prefix_filter_lt_card (fun i ↦ s i ≠ 0) hj).trans_eq hs

/-- Order-preserving bijection from original-packet slots `{j : Fin N // s j = 0}` to
`Fin (N - D)`. -/
noncomputable def dataPosEquiv {N D : ℕ} (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    {j : Fin N // s j = 0} ≃ Fin (N - D) :=
  Equiv.ofBijective (fun j ↦ ⟨dataIndex s j.1, dataIndex_lt_of_eq_zero hs j.2⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq ↦ ?_, ?_⟩
    · have hval : dataIndex s j₁.1 = dataIndex s j₂.1 := congrArg Fin.val heq
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq' | hgt
      · exact False.elim ((dataIndex_strictMono_of_lt hlt j₁.2).ne hval)
      · exact Subtype.ext heq'
      · exact False.elim ((dataIndex_strictMono_of_lt hgt j₂.2).ne hval.symm)
    · rw [Fintype.card_fin, Fintype.card_subtype, card_filter_eq_zero_of_hammingNorm hs]
@[simp, grind =]
theorem dataPosEquiv_apply {N D : ℕ} (s : Fin N → ZMod 2) (hs : hammingNorm s = D)
    (j : {j : Fin N // s j = 0}) :
    dataPosEquiv s hs j = ⟨dataIndex s j.1, dataIndex_lt_of_eq_zero hs j.2⟩ := by rfl

/-- Order-preserving bijection from dummy-packet slots `{j : Fin N // s j ≠ 0}` to `Fin D`. -/
noncomputable def dummyPosEquiv {N D : ℕ} (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    {j : Fin N // s j ≠ 0} ≃ Fin D :=
  Equiv.ofBijective (fun j ↦ ⟨dummyIndex s j.1, dummyIndex_lt_of_ne_zero hs j.2⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq ↦ ?_, by rw [Fintype.card_fin, Fintype.card_subtype]; exact hs⟩
    have hval : dummyIndex s j₁.1 = dummyIndex s j₂.1 := congrArg Fin.val heq
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq' | hgt
    · exact False.elim ((dummyIndex_strictMono_of_lt hlt j₁.2).ne hval)
    · exact Subtype.ext heq'
    · exact False.elim ((dummyIndex_strictMono_of_lt hgt j₂.2).ne hval.symm)
@[simp, grind =]
theorem dummyPosEquiv_apply {N D : ℕ} (s : Fin N → ZMod 2) (hs : hammingNorm s = D)
    (j : {j : Fin N // s j ≠ 0}) :
    dummyPosEquiv s hs j = ⟨dummyIndex s j.1, dummyIndex_lt_of_ne_zero hs j.2⟩ := by rfl

/-- Inserts `D` dummy packets `d` among `N - D` original data packets `x` at the nonzero slots of
`s`. -/
def insertDummy {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    Matrix (Fin N) (Fin n) (ZMod 2) :=
  Matrix.of fun (j : Fin N) ↦
    if hj : s j = 0 then x ⟨dataIndex s j, dataIndex_lt_of_eq_zero hs hj⟩
    else d ⟨dummyIndex s j, dummyIndex_lt_of_ne_zero hs hj⟩
/-- Definitional expansion of `insertDummy`. -/
theorem insertDummy_def {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    insertDummy x d s hs = Matrix.of fun (j : Fin N) ↦
      if hj : s j = 0 then x ⟨dataIndex s j, dataIndex_lt_of_eq_zero hs hj⟩
      else d ⟨dummyIndex s j, dummyIndex_lt_of_ne_zero hs hj⟩ := by rfl

@[simp, grind =]
theorem insertDummy_apply_of_eq_zero {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    {j : Fin N} (hj : s j = 0) :
    insertDummy x d s hs j = x ⟨dataIndex s j, dataIndex_lt_of_eq_zero hs hj⟩ := by
  ext c; simp [insertDummy_def, hj]

@[simp, grind =]
theorem insertDummy_apply_of_ne_zero {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    {j : Fin N} (hj : s j ≠ 0) :
    insertDummy x d s hs j = d ⟨dummyIndex s j, dummyIndex_lt_of_ne_zero hs hj⟩ := by
  ext c; simp [insertDummy_def, hj]

/-- Evaluation of `insertDummy` at a dummy slot `s j = 1`. -/
theorem insertDummy_apply_of_eq_one {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    {j : Fin N} (hj : s j = 1) :
    insertDummy x d s hs j =
      d ⟨dummyIndex s j, dummyIndex_lt_of_ne_zero hs (by rw [hj]; decide)⟩ :=
  insertDummy_apply_of_ne_zero x d hs (by rw [hj]; decide)

@[simp] theorem insertDummy_zero {N D n : ℕ} (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    insertDummy (0 : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
      (0 : Matrix (Fin D) (Fin n) (ZMod 2)) s hs = 0 := by
  ext j c; by_cases hj : s j = 0 <;> simp [hj]

/-- Additivity of `insertDummy` jointly in the original and dummy packet matrices. -/
theorem insertDummy_add {N D n : ℕ} (x₁ x₂ : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d₁ d₂ : Matrix (Fin D) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    insertDummy (x₁ + x₂) (d₁ + d₂) s hs = insertDummy x₁ d₁ s hs + insertDummy x₂ d₂ s hs := by
  ext j c; by_cases hj : s j = 0 <;> simp [hj]

/-- Extracts the `N - D` original data packets in slot order from `P` along `s`. -/
noncomputable def extractData {N D n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) : Matrix (Fin (N - D)) (Fin n) (ZMod 2) :=
  Matrix.of fun (i : Fin (N - D)) ↦ P ((dataPosEquiv s hs).symm i).1
/-- Definitional expansion of `extractData`. -/
theorem extractData_def {N D n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    extractData P s hs = Matrix.of fun (i : Fin (N - D)) ↦ P ((dataPosEquiv s hs).symm i).1 := by
  rfl

/-- Extracts the `D` dummy packets in slot order from `P` along `s`. -/
noncomputable def extractDummy {N D n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) : Matrix (Fin D) (Fin n) (ZMod 2) :=
  Matrix.of fun (k : Fin D) ↦ P ((dummyPosEquiv s hs).symm k).1
/-- Definitional expansion of `extractDummy`. -/
theorem extractDummy_def {N D n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    extractDummy P s hs = Matrix.of fun (k : Fin D) ↦ P ((dummyPosEquiv s hs).symm k).1 := by rfl

@[simp, grind =]
theorem extractData_insertDummy {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    extractData (insertDummy x d s hs) s hs = x := by
  ext i c; let j := (dataPosEquiv s hs).symm i
  rw [extractData_def, Matrix.of_apply, insertDummy_apply_of_eq_zero x d hs j.2,
    ← dataPosEquiv_apply s hs j, Equiv.apply_symm_apply]

@[simp, grind =]
theorem extractDummy_insertDummy {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    extractDummy (insertDummy x d s hs) s hs = d := by
  ext k c; let j := (dummyPosEquiv s hs).symm k
  rw [extractDummy_def, Matrix.of_apply, insertDummy_apply_of_ne_zero x d hs j.2,
    ← dummyPosEquiv_apply s hs j, Equiv.apply_symm_apply]

@[simp] theorem insertDummy_extractData_extractDummy {N D n : ℕ}
    (P : Matrix (Fin N) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    insertDummy (extractData P s hs) (extractDummy P s hs) s hs = P := by
  ext j c; by_cases hj : s j = 0
  · rw [insertDummy_apply_of_eq_zero _ _ hs hj, ← dataPosEquiv_apply s hs ⟨j, hj⟩,
      extractData_def, Matrix.of_apply, Equiv.symm_apply_apply]
  · rw [insertDummy_apply_of_ne_zero _ _ hs hj, ← dummyPosEquiv_apply s hs ⟨j, hj⟩,
      extractDummy_def, Matrix.of_apply, Equiv.symm_apply_apply]

@[simp] theorem extractData_apply_dataIndex {N D n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    {s : Fin N → ZMod 2} (hs : hammingNorm s = D) {j : Fin N} (hj : s j = 0) :
    extractData P s hs ⟨dataIndex s j, dataIndex_lt_of_eq_zero hs hj⟩ = P j := by
  ext c; rw [← dataPosEquiv_apply s hs ⟨j, hj⟩, extractData_def, Matrix.of_apply,
    Equiv.symm_apply_apply]

@[simp] theorem extractDummy_apply_dummyIndex {N D n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    {s : Fin N → ZMod 2} (hs : hammingNorm s = D) {j : Fin N} (hj : s j ≠ 0) :
    extractDummy P s hs ⟨dummyIndex s j, dummyIndex_lt_of_ne_zero hs hj⟩ = P j := by
  ext c; rw [← dummyPosEquiv_apply s hs ⟨j, hj⟩, extractDummy_def, Matrix.of_apply,
    Equiv.symm_apply_apply]

/-- Bundled equivalence between `(x, d)` packet pairs and `N`-row inserted blocks along `s`. -/
noncomputable def insertDummyEquiv (n : ℕ) {N D : ℕ} (s : Fin N → ZMod 2)
    (hs : hammingNorm s = D) :
    (Matrix (Fin (N - D)) (Fin n) (ZMod 2) × Matrix (Fin D) (Fin n) (ZMod 2)) ≃
      Matrix (Fin N) (Fin n) (ZMod 2) where
  toFun xd := insertDummy xd.1 xd.2 s hs
  invFun P := (extractData P s hs, extractDummy P s hs)
  left_inv xd := Prod.ext (extractData_insertDummy xd.1 xd.2 s hs)
    (extractDummy_insertDummy xd.1 xd.2 s hs)
  right_inv P := insertDummy_extractData_extractDummy P s hs

@[simp, grind =]
theorem insertDummyEquiv_apply (n : ℕ) {N D : ℕ} (s : Fin N → ZMod 2) (hs : hammingNorm s = D)
    (xd : Matrix (Fin (N - D)) (Fin n) (ZMod 2) × Matrix (Fin D) (Fin n) (ZMod 2)) :
    insertDummyEquiv n s hs xd = insertDummy xd.1 xd.2 s hs := by rfl

@[simp, grind =]
theorem insertDummyEquiv_symm_apply (n : ℕ) {N D : ℕ} (s : Fin N → ZMod 2) (hs : hammingNorm s = D)
    (P : Matrix (Fin N) (Fin n) (ZMod 2)) :
    (insertDummyEquiv n s hs).symm P = (extractData P s hs, extractDummy P s hs) := by rfl

/-- **Fundamental state-combination isolation identity**: forming `s ᵥ* insertDummy x d s hs`
cancels all original data packets and sums all `D` dummy packets. -/
@[simp] theorem vecMul_insertDummy {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    s ᵥ* insertDummy x d s hs = ∑ k : Fin D, d k := by
  ext c
  change (∑ j : Fin N, s j * insertDummy x d s hs j c) = (∑ k : Fin D, d k) c
  rw [Finset.sum_apply c Finset.univ (fun k : Fin D ↦ d k),
    ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin N ↦ s j = 0)]
  have hzero : (∑ j : {j : Fin N // s j = 0}, s j.1 * insertDummy x d s hs j.1 c) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [j.2, zero_mul]
  have hone : (∑ j : {j : Fin N // ¬ s j = 0}, s j.1 * insertDummy x d s hs j.1 c) =
      ∑ j : {j : Fin N // s j ≠ 0}, d (dummyPosEquiv s hs j) c :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [zmod_two_eq_one_of_ne_zero j.2, one_mul, insertDummy_apply_of_ne_zero x d hs j.2]; rfl
  rw [hzero, zero_add, hone]
  exact Equiv.sum_comp (dummyPosEquiv s hs) fun k ↦ d k c

/-- `rlncPacket` evaluated at the block's own state vector `s` isolates `∑ k : Fin D, d k`. -/
theorem rlncPacket_insertDummy_self {N D n : ℕ} (x : Matrix (Fin (N - D)) (Fin n) (ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    rlncPacket (insertDummy x d s hs) s = ∑ k : Fin D, d k := vecMul_insertDummy x d s hs

/-- For any `N × n` block `P` and weight-`D` state `s`, `s ᵥ* P = ∑ k, extractDummy P s hs k`. -/
theorem vecMul_eq_sum_extractDummy {N D n : ℕ} (P : Matrix (Fin N) (Fin n) (ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) :
    s ᵥ* P = ∑ k : Fin D, extractDummy P s hs k := by
  conv_lhs => rw [← insertDummy_extractData_extractDummy P s hs]
  exact vecMul_insertDummy (extractData P s hs) (extractDummy P s hs) s hs

end Insertion

end Papers.arxiv_2607_24578
