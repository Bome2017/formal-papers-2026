module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2603_29435.HookStrip
public import Papers.arxiv_2603_29435.PlanePartitions

/-!
# Fermionic and Bosonic Fock Space Interpretation of Hook-to-Strip

Formalization of Section 5 of *On the combinatorics of the refined 1-leg DT/PT correspondence* on
the canonical Maya-state Fock space `LaurentSeries.FermionFock` under standard Lean axioms: the
half-integer dictionary `HalfInt ≃ ℤ`, Hermitian inner product, charge-zero subspace `𝒱_0`,
fermionic operators `ψ_k, ψ_k^*` and normal ordering `:ψ_i ψ_j^*:` (Definition 5.1), operators
`ℱ_r` including charge `ℱ_0` and energy `ℱ_1` (Definition 5.2), free and `q`-twisted bosons
`α_E, α_E^{𝐪}` (Definition 5.3), and Proposition 5.4 (`prop_fock_hook_strip`).

## Source correspondence

* §5, `sec:Fock`: `HalfInt`, `fockBasis`, `partitionKet`, `fockVacuum`, `chargeZeroSubmodule`,
  `fockInner`, `covacuum`, `fockBraKet`.
* §5, Definition 5.1: `psi`, `psiAdj`, `fockInner_psi_left`, `psi_mul_psi_add`,
  `psiAdj_mul_psiAdj_add`, `psi_mul_psiAdj_add`, `normalOrder`, `normalOrder_eq_ite`.
* §5, Definition 5.2: `fermOpF`, `fermOpF_zero_basis`, `fermOpF_one_partitionKet`, `HasCharge`,
  `HasEnergy`, `lie_fermOpF_zero_psi`, `lie_fermOpF_zero_psiAdj`, `hasEnergy_normalOrder`,
  `apply_vacuum_eq_zero_of_hasEnergy_pos`, `covacuum_apply_eq_zero_of_hasEnergy_neg`.
* §5, Definition 5.3: `freeBoson`, `lie_freeBoson`, `absNormalOrder`, `bosonContentInterval`,
  `alphaTwisted`.
* §5, Proposition 5.4: `contentSet_sdiff_eq_bosonContentInterval`,
  `alphaTwisted_neg_partitionKet`, `alphaTwisted_pos_partitionKet`,
  `sum_fockBraKet_alphaTwisted_pos_eq_sum_internalHookPair`,
  `sum_fockBraKet_alphaTwisted_neg_eq_sum_externalHookPair`, `prop_fock_hook_strip`.

## Formalization Notes

* §5, Definition 5.2 (`main.tex:1213-1215`): under `[𝒪, ℱ_0] = c · 𝒪`, since `ℱ_0` counts
  fermion number (`ℱ_0 v_S = charge(S) · v_S`), `[ψ_i, ℱ_0] = -ψ_i` and `[ψ_j^*, ℱ_0] = +ψ_j^*`
  (opposite to `main.tex:1215`), witnessed by `charge_commutator_sign_counterexample` and
  `charge_commutator_sign_counterexample_complex`.
* §5, Definition 5.3 and Proposition 5.4 (`main.tex:1236, 1246-1254`): when `E > 0`, the literal
  ordered product `∏_{j = k + 1/2}^{k - E - 1/2} q_j` is empty (`1`), violating Proposition 5.4
  (`alphaTwistedLit_prop54_counterexample`); the symmetric interval between `k + 1/2` and
  `k - E + 1/2` (`bosonContentInterval`) restores symmetry (`prop_fock_hook_strip`).
-/

public section

namespace Papers.arxiv_2603_29435

open LaurentSeries

private theorem finset_sum_fock_apply {ι : Type*} (R : Type*) [Semiring R] (s : Finset ι)
    (f : ι → FermionFock R) (S : MayaState) : (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
private theorem end_lie_skew {R : Type*} [CommRing R] (a b : Module.End R (FermionFock R)) :
    ⁅a, b⁆ = -⁅b, a⁆ := by simp [Ring.lie_def]

/-! ### 1. Half-Integer Indexing Dictionary (`ℤ + 1/2 ≃ ℤ`) -/

/-- A shifted half-integer `k ∈ ℤ + 1/2`, represented by its rational value `val = n + 1/2`. -/
structure HalfInt : Type where
  /-- The underlying rational value `n + 1/2`. -/
  val : ℚ
  /-- Witness that `val = n + 1/2` for some integer `n`. -/
  exists_int : ∃ n : ℤ, val = (n : ℚ) + 1 / 2
namespace HalfInt
instance instCoeOutRat : CoeOut HalfInt ℚ where coe k := k.val
@[ext] theorem ext {k₁ k₂ : HalfInt} (h : k₁.val = k₂.val) : k₁ = k₂ := by
  cases k₁; cases k₂; cases h; rfl
instance instDecidableEq : DecidableEq HalfInt :=
  fun k₁ k₂ ↦ decidable_of_iff (k₁.val = k₂.val) ⟨ext, fun h ↦ by cases h; rfl⟩
instance instLinearOrder : LinearOrder HalfInt := LinearOrder.lift' HalfInt.val (fun _ _ ↦ ext)
/-- Construct the half-integer `n + 1/2` from `n : ℤ`. -/
def ofInt (n : ℤ) : HalfInt := ⟨(n : ℚ) + 1 / 2, ⟨n, rfl⟩⟩
@[simp] theorem ofInt_val (n : ℤ) : (ofInt n).val = (n : ℚ) + 1 / 2 := by rw [ofInt]
theorem ofInt_injective : Function.Injective ofInt := fun _ _ h ↦
  Int.cast_injective (add_right_cancel (congrArg HalfInt.val h))
/-- The unique integer `n : ℤ` such that `k.val = n + 1/2`. -/
def floor (k : HalfInt) : ℤ := (k.val - 1 / 2).num
theorem coe_floor_add_half (k : HalfInt) : ((floor k : ℤ) : ℚ) + 1 / 2 = k.val := by
  obtain ⟨n, hn⟩ := k.exists_int
  rw [floor, show k.val - 1 / 2 = (n : ℚ) by linarith, Rat.num_intCast, hn]
@[simp] theorem ofInt_floor (k : HalfInt) : ofInt (floor k) = k := ext (coe_floor_add_half k)
@[simp] theorem floor_ofInt (n : ℤ) : floor (ofInt n) = n := ofInt_injective (ofInt_floor _)
/-- Every half-integer `k ∈ ℤ + 1/2` is nonzero. -/
theorem val_ne_zero (k : HalfInt) : k.val ≠ 0 := by
  obtain ⟨n, hn⟩ := k.exists_int; intro h0
  have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast (show (2 * n + 1 : ℚ) = 0 by linarith)
  omega
/-- Every half-integer `k ∈ ℤ + 1/2` is either strictly positive or strictly negative. -/
theorem pos_or_neg (k : HalfInt) : (0 : ℚ) < k.val ∨ k.val < 0 :=
  lt_or_gt_of_ne (val_ne_zero k).symm
theorem not_pos_iff_neg (k : HalfInt) : ¬ (0 : ℚ) < k.val ↔ k.val < 0 :=
  ⟨fun h ↦ (pos_or_neg k).resolve_left h, fun h ↦ not_lt.mpr h.le⟩
/-- Translate a half-integer `k ∈ ℤ + 1/2` by `m : ℤ` to obtain `k + m ∈ ℤ + 1/2`. -/
def shift (k : HalfInt) (m : ℤ) : HalfInt :=
  ⟨k.val + (m : ℚ), by obtain ⟨n, hn⟩ := k.exists_int; refine ⟨n + m, ?_⟩; push_cast; linarith⟩
@[simp] theorem shift_val (k : HalfInt) (m : ℤ) : (k.shift m).val = k.val + (m : ℚ) := by
  rw [shift]
@[simp] theorem shift_zero (k : HalfInt) : k.shift 0 = k := by ext; simp
theorem shift_shift (k : HalfInt) (m₁ m₂ : ℤ) : (k.shift m₁).shift m₂ = k.shift (m₁ + m₂) := by
  ext; simp [add_assoc]
/-- Order-reversing bijection `ℤ + 1/2 ≃ ℤ` sending `n + 1/2 ↦ -n - 1` and `m ↦ -m - 1/2`. -/
def toMayaIdx : HalfInt ≃ ℤ where
  toFun k := -floor k - 1
  invFun m := ofInt (-m - 1)
  left_inv k := by dsimp only; rw [show -(-floor k - 1) - 1 = floor k by omega, ofInt_floor]
  right_inv m := by dsimp only; rw [floor_ofInt]; omega
theorem toMayaIdx_apply (k : HalfInt) : k.toMayaIdx = -floor k - 1 := by rw [toMayaIdx]; rfl
@[simp] theorem toMayaIdx_ofInt (n : ℤ) : (ofInt n).toMayaIdx = -n - 1 := by
  rw [toMayaIdx_apply, floor_ofInt]
@[simp] theorem toMayaIdx_symm_apply (m : ℤ) : toMayaIdx.symm m = ofInt (-m - 1) := by
  rw [toMayaIdx]; rfl
theorem toMayaIdx_symm_val (m : ℤ) : (toMayaIdx.symm m).val = -(m : ℚ) - 1 / 2 := by
  rw [toMayaIdx_symm_apply, ofInt_val]; push_cast; ring
theorem val_eq_neg_toMayaIdx_sub_half (k : HalfInt) : k.val = -(k.toMayaIdx : ℚ) - 1 / 2 := by
  have h := toMayaIdx_symm_val k.toMayaIdx; rwa [toMayaIdx.symm_apply_apply] at h
/-- Positive half-integers correspond to negative Maya sites (`k > 0 ↔ toMayaIdx k < 0`). -/
theorem pos_iff_toMayaIdx_neg (k : HalfInt) : (0 : ℚ) < k.val ↔ k.toMayaIdx < 0 := by
  rw [val_eq_neg_toMayaIdx_sub_half]; refine ⟨fun hk ↦ by_contra fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (0 : ℚ) ≤ k.toMayaIdx := by exact_mod_cast not_lt.mp h
    linarith
  · have : (k.toMayaIdx : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    linarith
/-- Negative half-integers correspond to nonnegative Maya sites (`k < 0 ↔ 0 ≤ toMayaIdx k`). -/
theorem neg_iff_toMayaIdx_nonneg (k : HalfInt) : k.val < 0 ↔ 0 ≤ k.toMayaIdx := by
  rw [← not_pos_iff_neg, pos_iff_toMayaIdx_neg, not_lt]
/-- `toMayaIdx` reverses order: `k' < k ↔ k.toMayaIdx < k'.toMayaIdx`. -/
theorem gt_iff_toMayaIdx_lt (k k' : HalfInt) : k'.val < k.val ↔ k.toMayaIdx < k'.toMayaIdx := by
  rw [val_eq_neg_toMayaIdx_sub_half k, val_eq_neg_toMayaIdx_sub_half k']
  refine ⟨fun h ↦ Int.cast_lt.mp (show (k.toMayaIdx : ℚ) < k'.toMayaIdx by linarith), fun h ↦ ?_⟩
  have : (k.toMayaIdx : ℚ) < k'.toMayaIdx := Int.cast_lt.mpr h; linarith
/-- Subtracting `E` in `ℤ + 1/2` corresponds to adding `E` in Maya coordinates. -/
theorem toMayaIdx_shift_neg (k : HalfInt) (E : ℤ) :
    (k.shift (-E)).toMayaIdx = k.toMayaIdx + E := by
  apply toMayaIdx.symm.injective; ext
  rw [toMayaIdx.symm_apply_apply, shift_val, toMayaIdx_symm_val, val_eq_neg_toMayaIdx_sub_half]
  push_cast; ring
/-- Partition occupancy dictionary: `mayaOfYoungDiagram μ` occupies `k.toMayaIdx` iff
`k = μ_{j+1} - j - 1/2` for some `j : ℕ`. -/
theorem occ_mayaOfYoungDiagram_iff (μ : YoungDiagram) (k : HalfInt) :
    (mayaOfYoungDiagram μ).occ k.toMayaIdx = true ↔
      ∃ j : ℕ, (μ.rowLen j : ℚ) - (j : ℚ) - 1 / 2 = k.val := by
  rw [LaurentSeries.occ_mayaOfYoungDiagram_iff, val_eq_neg_toMayaIdx_sub_half]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, Int.cast_injective
    (show (((j : ℤ) - (μ.rowLen j : ℤ) : ℤ) : ℚ) = k.toMayaIdx by push_cast; linarith)⟩⟩
  have : (j : ℚ) - (μ.rowLen j : ℚ) = k.toMayaIdx := by exact_mod_cast hj
  linarith
end HalfInt

/-- Finite set `S_+ = S \ (ℤ_{≤ 0} - 1/2)` of occupied positive half-integers of `S`. -/
def mayaPosHalfInts (S : MayaState) : Finset HalfInt := S.neg.image HalfInt.toMayaIdx.symm
theorem mem_mayaPosHalfInts_iff (S : MayaState) (k : HalfInt) :
    k ∈ mayaPosHalfInts S ↔ S.occ k.toMayaIdx = true ∧ (0 : ℚ) < k.val := by
  rw [mayaPosHalfInts, Finset.mem_image, HalfInt.pos_iff_toMayaIdx_neg, MayaState.occ_iff]
  refine ⟨fun ⟨n, hn, h⟩ ↦ h ▸ by
      rw [Equiv.apply_symm_apply]; exact ⟨Or.inl ⟨S.neg_lt n hn, hn⟩, S.neg_lt n hn⟩,
    fun ⟨hocc, _⟩ ↦ hocc.elim
      (fun ⟨_, hn⟩ ↦ ⟨k.toMayaIdx, hn, HalfInt.toMayaIdx.symm_apply_apply k⟩) (fun _ ↦ by omega)⟩

/-- Finite set `S_- = (ℤ_{≤ 0} - 1/2) \ S` of unoccupied negative half-integers of `S`. -/
def mayaNegHoles (S : MayaState) : Finset HalfInt := S.holes.image HalfInt.toMayaIdx.symm
theorem mem_mayaNegHoles_iff (S : MayaState) (k : HalfInt) :
    k ∈ mayaNegHoles S ↔ S.occ k.toMayaIdx = false ∧ k.val < 0 := by
  rw [mayaNegHoles, Finset.mem_image, HalfInt.neg_iff_toMayaIdx_nonneg]
  rw [MayaState.occ_eq_false_iff]
  refine ⟨fun ⟨n, hn, h⟩ ↦ h ▸ by
    rw [Equiv.apply_symm_apply]; exact ⟨Or.inr ⟨S.holes_nonneg n hn, hn⟩, S.holes_nonneg n hn⟩,
    fun ⟨hocc, _⟩ ↦ hocc.elim (fun _ ↦ by omega)
      (fun ⟨_, hn⟩ ↦ ⟨k.toMayaIdx, hn, HalfInt.toMayaIdx.symm_apply_apply k⟩)⟩

/-- The charge of a Maya state equals `|S_+| - |S_-|` in half-integer coordinates. -/
theorem charge_eq_card_mayaPosHalfInts_sub (S : MayaState) :
    S.charge = (mayaPosHalfInts S).card - (mayaNegHoles S).card := by
  simp only [MayaState.charge_def, mayaPosHalfInts, mayaNegHoles,
    Finset.card_image_of_injective _ HalfInt.toMayaIdx.symm.injective]

/-- Asymptotic charge relation: for `n ≥ mayaBound S`, the number of occupied sites below `n`
equals `n + S.charge`. -/
theorem countLt_eq_add_charge_of_mayaBound_le (S : MayaState) {n : ℤ}
    (hn : (mayaBound S : ℤ) ≤ n) : (S.countLt n : ℤ) = n + S.charge := by
  have hn0 : 0 ≤ n := le_trans (Int.natCast_nonneg _) hn
  have hsub : S.holes ⊆ Finset.Ico 0 n := fun x hx ↦ Finset.mem_Ico.mpr
    ⟨S.holes_nonneg x hx, lt_of_lt_of_le (holes_lt_mayaBound S hx) hn⟩
  rw [MayaState.countLt_def, MayaState.charge_def,
    Finset.filter_true_of_mem fun x hx ↦ lt_of_lt_of_le (S.neg_lt x hx) hn0,
    Finset.card_sdiff_of_subset hsub]
  by_cases h0 : 0 < n
  · rw [ite_eq_left h0, Nat.cast_add, Nat.cast_sub (Finset.card_le_card hsub), Int.card_Ico,
      Int.toNat_of_nonneg (sub_nonneg.mpr hn0)]; omega
  · obtain rfl : n = 0 := by omega
    simp [Finset.subset_empty.mp hsub]

/-! ### 2. Semi-Infinite Wedge Space, Inner Product, and Charge-Zero Subspace -/

/-- Standard basis vector `v_S` of `FermionFock R` indexed by `S : MayaState`. -/
noncomputable def fockBasis (R : Type*) [Semiring R] (S : MayaState) : FermionFock R :=
  fermBasis R S
theorem fockBasis_def (R : Type*) [Semiring R] (S : MayaState) :
    fockBasis R S = fermBasis R S := by rw [fockBasis]
@[simp] theorem fockBasis_apply (R : Type*) [Semiring R] (S T : MayaState) :
    fockBasis R S T = if S = T then 1 else 0 := by
  rw [fockBasis_def, fermBasis_def, Finsupp.single_apply]
/-- Partition ket `|λ⟩ = v_{mayaOfYoungDiagram λ}` in `FermionFock R`. -/
noncomputable def partitionKet (R : Type*) [Semiring R] (μ : YoungDiagram) : FermionFock R :=
  fockBasis R (mayaOfYoungDiagram μ)
theorem partitionKet_def (R : Type*) [Semiring R] (μ : YoungDiagram) :
    partitionKet R μ = fockBasis R (mayaOfYoungDiagram μ) := by rw [partitionKet]
/-- Vacuum vector `v_∅` in `FermionFock R`. -/
noncomputable def fockVacuum (R : Type*) [Semiring R] : FermionFock R := fermVacuum R
theorem fockVacuum_def (R : Type*) [Semiring R] :
    fockVacuum R = fermVacuum R := by rw [fockVacuum]
theorem fockVacuum_eq_fockBasis (R : Type*) [Semiring R] :
    fockVacuum R = fockBasis R MayaState.vacuum := by
  rw [fockVacuum_def, fermVacuum_def, fockBasis_def, fermBasis_def]
theorem partitionKet_bot (R : Type*) [Semiring R] : partitionKet R ⊥ = fockVacuum R := by
  rw [partitionKet_def, mayaOfYoungDiagram_bot, ← fockVacuum_eq_fockBasis]
private theorem single_eq_smul_fockBasis {R : Type*} [Semiring R] (S : MayaState) (c : R) :
    Finsupp.single S c = c • fockBasis R S := by
  rw [fockBasis_def, fermBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
/-- The charge-zero subspace `𝒱_0 ⊂ 𝒱`, defined as the `R`-span of `{|λ⟩ | λ ∈ 𝒫}`. -/
noncomputable def chargeZeroSubmodule (R : Type*) [CommRing R] : Submodule R (FermionFock R) :=
  Submodule.span R (Set.range (partitionKet R))
theorem partitionKet_mem_chargeZeroSubmodule (R : Type*) [CommRing R] (μ : YoungDiagram) :
    partitionKet R μ ∈ chargeZeroSubmodule R := Submodule.subset_span ⟨μ, rfl⟩
theorem fockVacuum_mem_chargeZeroSubmodule (R : Type*) [CommRing R] :
    fockVacuum R ∈ chargeZeroSubmodule R :=
  partitionKet_bot R ▸ partitionKet_mem_chargeZeroSubmodule R ⊥
/-- Characterization of `𝒱_0`: `v ∈ 𝒱_0` iff every Maya state in `v.support` has charge `0`. -/
theorem mem_chargeZeroSubmodule_iff (R : Type*) [CommRing R] (v : FermionFock R) :
    v ∈ chargeZeroSubmodule R ↔ ∀ S ∈ v.support, S.charge = 0 := by
  refine ⟨fun hv ↦ Submodule.span_induction (fun _ ⟨μ, h⟩ S hS ↦ by
      subst h; rw [partitionKet_def, fockBasis_def, fermBasis_def] at hS
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hS)]
      exact mayaOfYoungDiagram_charge μ) (by simp)
      (fun _ _ _ _ hx hy S hS ↦ (Finset.mem_union.mp (Finsupp.support_add hS)).elim (hx S) (hy S))
      (fun _ _ _ hx S hS ↦ hx S (Finsupp.support_smul hS)) hv, fun hcharge ↦ ?_⟩
  rw [← Finsupp.sum_single v, Finsupp.sum]; refine Submodule.sum_mem _ fun S hS ↦ ?_
  let μ := youngDiagramOfChargeZeroMaya S (hcharge S hS)
  rw [show Finsupp.single S (v S) = v S • partitionKet R μ by rw [single_eq_smul_fockBasis,
    partitionKet_def, mayaOfYoungDiagram_youngDiagramOfChargeZeroMaya S (hcharge S hS)]]
  exact Submodule.smul_mem _ (v S) (partitionKet_mem_chargeZeroSubmodule R μ)
/-- Sesquilinear Hermitian inner product `(u, v) = ∑_S star(u_S) * v_S` on `FermionFock R`. -/
noncomputable def fockInner (R : Type*) [CommRing R] [StarRing R] (u v : FermionFock R) : R :=
  ∑ S ∈ u.support, star (u S) * v S
theorem fockInner_def (R : Type*) [CommRing R] [StarRing R] (u v : FermionFock R) :
    fockInner R u v = ∑ S ∈ u.support, star (u S) * v S := by rw [fockInner]
theorem fockInner_eq_sum_of_subset (R : Type*) [CommRing R] [StarRing R] (u v : FermionFock R)
    {A : Finset MayaState} (hA : u.support ⊆ A) :
    fockInner R u v = ∑ S ∈ A, star (u S) * v S := by
  rw [fockInner_def]; exact Finset.sum_subset hA fun S _ h ↦ by
    simp [Finsupp.notMem_support_iff.mp h]
@[simp] theorem fockInner_zero_left (R : Type*) [CommRing R] [StarRing R] (v : FermionFock R) :
    fockInner R 0 v = 0 := by simp [fockInner_def]
@[simp] theorem fockInner_zero_right (R : Type*) [CommRing R] [StarRing R] (u : FermionFock R) :
    fockInner R u 0 = 0 := by simp [fockInner_def]
theorem fockInner_fockBasis_left (R : Type*) [CommRing R] [StarRing R] (S : MayaState)
    (v : FermionFock R) : fockInner R (fockBasis R S) v = v S := by
  have h : (fockBasis R S).support ⊆ {S} := by
    rw [fockBasis_def, fermBasis_def]; exact Finsupp.support_single_subset
  rw [fockInner_eq_sum_of_subset R _ _ h]; simp
theorem fockInner_fockBasis_right (R : Type*) [CommRing R] [StarRing R] (u : FermionFock R)
    (S : MayaState) : fockInner R u (fockBasis R S) = star (u S) := by
  by_cases hS : S ∈ u.support
  · rw [fockInner_def, Finset.sum_eq_single S (fun _ _ h ↦ by simp [Ne.symm h])
      (fun h ↦ absurd hS h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hS, star_zero, fockInner_def]
    exact Finset.sum_eq_zero fun T hT ↦ by simp [show S ≠ T from fun e ↦ hS (e ▸ hT)]
/-- Orthonormality of the standard basis `{v_S}` under `fockInner`. -/
theorem fockInner_orthonormal (R : Type*) [CommRing R] [StarRing R] (S₁ S₂ : MayaState) :
    fockInner R (fockBasis R S₁) (fockBasis R S₂) = if S₁ = S₂ then 1 else 0 := by
  rw [fockInner_fockBasis_left, fockBasis_apply]; by_cases h : S₁ = S₂ <;> simp [h, eq_comm]
/-- Conjugate symmetry `(v, u) = star (u, v)` of `fockInner`. -/
theorem fockInner_conj_symm (R : Type*) [CommRing R] [StarRing R] (u v : FermionFock R) :
    fockInner R v u = star (fockInner R u v) := by
  rw [fockInner_eq_sum_of_subset R v u (Finset.subset_union_right (s₁ := u.support)),
    fockInner_eq_sum_of_subset R u v (Finset.subset_union_left (s₂ := v.support)), star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star, mul_comm]
theorem fockInner_add_left (R : Type*) [CommRing R] [StarRing R] (u₁ u₂ v : FermionFock R) :
    fockInner R (u₁ + u₂) v = fockInner R u₁ v + fockInner R u₂ v := by
  rw [fockInner_eq_sum_of_subset R (u₁ + u₂) v Finsupp.support_add,
    fockInner_eq_sum_of_subset R u₁ v Finset.subset_union_left,
    fockInner_eq_sum_of_subset R u₂ v Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [star_add, add_mul]
theorem fockInner_add_right (R : Type*) [CommRing R] [StarRing R] (u v₁ v₂ : FermionFock R) :
    fockInner R u (v₁ + v₂) = fockInner R u v₁ + fockInner R u v₂ := by
  simp only [fockInner_def, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
theorem fockInner_smul_left (R : Type*) [CommRing R] [StarRing R] (c : R) (u v : FermionFock R) :
    fockInner R (c • u) v = star c * fockInner R u v := by
  rw [fockInner_eq_sum_of_subset R (c • u) v Finsupp.support_smul, fockInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [star_mul', mul_assoc]
theorem fockInner_smul_right (R : Type*) [CommRing R] [StarRing R] (c : R) (u v : FermionFock R) :
    fockInner R u (c • v) = c * fockInner R u v := by
  rw [fockInner_def, fockInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_left_comm]
theorem fockVacuum_norm_sq_complex : fockInner ℂ (fockVacuum ℂ) (fockVacuum ℂ) = 1 := by
  rw [fockVacuum_eq_fockBasis, fockInner_orthonormal]; simp
/-- The covacuum functional `⟨∅ | - ⟩ : 𝒱 →ₗ[R] R` extracting the vacuum coefficient. -/
noncomputable def covacuum (R : Type*) [CommRing R] : FermionFock R →ₗ[R] R :=
  Finsupp.lapply MayaState.vacuum
theorem covacuum_apply (R : Type*) [CommRing R] (v : FermionFock R) :
    covacuum R v = v MayaState.vacuum := by rw [covacuum]; rfl
theorem covacuum_eq_fockInner (R : Type*) [CommRing R] [StarRing R] (v : FermionFock R) :
    covacuum R v = fockInner R (fockVacuum R) v := by
  rw [fockVacuum_eq_fockBasis, fockInner_fockBasis_left, covacuum_apply]
/-- Matrix element `⟨S₁ | O | S₂⟩` of operator `O` between `v_{S₁}` and `v_{S₂}`. -/
noncomputable def fockBraKet (R : Type*) [CommRing R] (S₁ S₂ : MayaState)
    (op : Module.End R (FermionFock R)) : R := (op (fockBasis R S₂)) S₁
theorem fockBraKet_def (R : Type*) [CommRing R] (S₁ S₂ : MayaState)
    (op : Module.End R (FermionFock R)) :
    fockBraKet R S₁ S₂ op = (op (fockBasis R S₂)) S₁ := by rw [fockBraKet]
theorem fockBraKet_eq_fockInner (R : Type*) [CommRing R] [StarRing R] (S₁ S₂ : MayaState)
    (op : Module.End R (FermionFock R)) :
    fockBraKet R S₁ S₂ op = fockInner R (fockBasis R S₁) (op (fockBasis R S₂)) := by
  rw [fockInner_fockBasis_left, fockBraKet_def]

/-! ### 3. Definition 5.1: Fermionic Operators, Adjointness, CAR, and Normal Ordering -/

/-- Fermionic creation operator `ψ_k` for `k ∈ ℤ + 1/2`. -/
noncomputable def psi (R : Type*) [CommRing R] (k : HalfInt) : Module.End R (FermionFock R) :=
  fermCreate R k.toMayaIdx
theorem psi_def (R : Type*) [CommRing R] (k : HalfInt) : psi R k = fermCreate R k.toMayaIdx := by
  rw [psi]
/-- Fermionic annihilation operator `ψ_k^*` for `k ∈ ℤ + 1/2`. -/
noncomputable def psiAdj (R : Type*) [CommRing R] (k : HalfInt) : Module.End R (FermionFock R) :=
  fermAnnih R k.toMayaIdx
theorem psiAdj_def (R : Type*) [CommRing R] (k : HalfInt) :
    psiAdj R k = fermAnnih R k.toMayaIdx := by rw [psiAdj]
theorem psi_fockBasis (R : Type*) [CommRing R] (k : HalfInt) (S : MayaState) :
    psi R k (fockBasis R S) = if S.occ k.toMayaIdx = false then
        ((-1 : R) ^ S.countLt k.toMayaIdx) • fockBasis R (S.insertSite k.toMayaIdx) else 0 := by
  rw [psi_def, fockBasis_def, fermBasis_def, fermCreate_single, single_eq_smul_fockBasis]; simp
theorem psiAdj_fockBasis (R : Type*) [CommRing R] (k : HalfInt) (S : MayaState) :
    psiAdj R k (fockBasis R S) = if S.occ k.toMayaIdx = true then
        ((-1 : R) ^ S.countLt k.toMayaIdx) • fockBasis R (S.eraseSite k.toMayaIdx) else 0 := by
  rw [psiAdj_def, fockBasis_def, fermBasis_def, fermAnnih_single, single_eq_smul_fockBasis]; simp
private theorem fockInner_psi_fockBasis (R : Type*) [CommRing R] [StarRing R] (k : HalfInt)
    (S₁ S₂ : MayaState) :
    fockInner R (psi R k (fockBasis R S₁)) (fockBasis R S₂) =
      fockInner R (fockBasis R S₁) (psiAdj R k (fockBasis R S₂)) := by
  set n := k.toMayaIdx; rw [psi_fockBasis, psiAdj_fockBasis]
  by_cases h1 : S₁.occ n = false <;> by_cases h2 : S₂.occ n = true
  · rw [ite_eq_left h1, ite_eq_left h2, fockInner_smul_left, fockInner_smul_right,
      fockInner_orthonormal, fockInner_orthonormal]
    simp only [star_pow, star_neg, star_one, mul_ite, mul_one, mul_zero]
    by_cases hins : S₁.insertSite n = S₂
    · rw [ite_eq_left hins, ite_eq_left (by rw [← hins,
        MayaState.eraseSite_insertSite_of_occ_eq_false S₁ h1]),
        ← hins, MayaState.countLt_insertSite_of_le S₁ le_rfl]
    · rw [ite_eq_right hins, ite_eq_right fun (h : S₁ = S₂.eraseSite n) ↦
        hins (h ▸ MayaState.insertSite_eraseSite_of_occ S₂ h2)]
  · rw [ite_eq_left h1, ite_eq_right h2, fockInner_smul_left, fockInner_orthonormal,
      ite_eq_right fun (h : S₁.insertSite n = S₂) ↦ h2 (h ▸ MayaState.occ_insertSite_self S₁ n),
      mul_zero, fockInner_zero_right]
  · rw [ite_eq_right h1, ite_eq_left h2, fockInner_zero_left, fockInner_smul_right,
      fockInner_orthonormal,
      ite_eq_right fun (h : S₁ = S₂.eraseSite n) ↦ h1 (h ▸ MayaState.occ_eraseSite_self S₂ n),
      mul_zero]
  · rw [ite_eq_right h1, ite_eq_right h2, fockInner_zero_left, fockInner_zero_right]
/-- Adjointness `(ψ_k u, v) = (u, ψ_k^* v)` for all `u, v ∈ 𝒱`. -/
theorem fockInner_psi_left (R : Type*) [CommRing R] [StarRing R] (k : HalfInt)
    (u v : FermionFock R) : fockInner R (psi R k u) v = fockInner R u (psiAdj R k v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih1 ih2 => rw [map_add, fockInner_add_left, ih1, ih2, fockInner_add_left]
  | single S₁ c₁ => induction v using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih1 ih2 => rw [fockInner_add_right, map_add, fockInner_add_right, ih1, ih2]
    | single S₂ c₂ => rw [single_eq_smul_fockBasis S₁ c₁, single_eq_smul_fockBasis S₂ c₂,
        map_smul, fockInner_smul_left, fockInner_smul_right, fockInner_smul_left, map_smul,
        fockInner_smul_right, fockInner_psi_fockBasis, mul_left_comm]
theorem fockInner_psiAdj_left (R : Type*) [CommRing R] [StarRing R] (k : HalfInt)
    (u v : FermionFock R) : fockInner R (psiAdj R k u) v = fockInner R u (psi R k v) := by
  have h := congrArg star (fockInner_psi_left R k v u)
  rw [← fockInner_conj_symm, ← fockInner_conj_symm] at h; exact h.symm
/-- Canonical anticommutation relation `ψ_i ψ_j + ψ_j ψ_i = 0`. -/
theorem psi_mul_psi_add (R : Type*) [CommRing R] (i j : HalfInt) :
    psi R i * psi R j + psi R j * psi R i = 0 := by
  rw [psi_def, psi_def]; exact fermCreate_mul_fermCreate_add R i.toMayaIdx j.toMayaIdx
@[simp] theorem psi_sq (R : Type*) [CommRing R] (k : HalfInt) : psi R k ^ 2 = 0 := by
  rw [psi_def]; exact fermCreate_sq R k.toMayaIdx
/-- Canonical anticommutation relation `ψ_i^* ψ_j^* + ψ_j^* ψ_i^* = 0`. -/
theorem psiAdj_mul_psiAdj_add (R : Type*) [CommRing R] (i j : HalfInt) :
    psiAdj R i * psiAdj R j + psiAdj R j * psiAdj R i = 0 := by
  rw [psiAdj_def, psiAdj_def]; exact fermAnnih_mul_fermAnnih_add R i.toMayaIdx j.toMayaIdx
@[simp] theorem psiAdj_sq (R : Type*) [CommRing R] (k : HalfInt) : psiAdj R k ^ 2 = 0 := by
  rw [psiAdj_def]; exact fermAnnih_sq R k.toMayaIdx
/-- Canonical anticommutation relation `ψ_i ψ_j^* + ψ_j^* ψ_i = δ_{i,j} · 1`. -/
theorem psi_mul_psiAdj_add (R : Type*) [CommRing R] (i j : HalfInt) :
    psi R i * psiAdj R j + psiAdj R j * psi R i = if i = j then 1 else 0 := by
  rw [psi_def, psiAdj_def, fermCreate_mul_fermAnnih_add]
  by_cases h : i = j <;> simp [h, HalfInt.toMayaIdx.injective.eq_iff]
/-- Normally ordered product `:ψ_i ψ_j^*:` for `i, j ∈ ℤ + 1/2`. -/
noncomputable def normalOrder (R : Type*) [CommRing R] (i j : HalfInt) :
    Module.End R (FermionFock R) := fermNormalPair R i.toMayaIdx j.toMayaIdx
theorem normalOrder_def (R : Type*) [CommRing R] (i j : HalfInt) :
    normalOrder R i j = fermNormalPair R i.toMayaIdx j.toMayaIdx := by rw [normalOrder]
/-- Exact agreement of `normalOrder` with Definition 5.1: `:ψ_i ψ_j^*:` equals `ψ_i ψ_j^*`
when `j > 0` and `-ψ_j^* ψ_i` when `j < 0`. -/
theorem normalOrder_eq_ite (R : Type*) [CommRing R] (i j : HalfInt) :
    normalOrder R i j =
      if (0 : ℚ) < j.val then psi R i * psiAdj R j else -(psiAdj R j * psi R i) := by
  rw [normalOrder_def, fermNormalPair_def, psi_def, psiAdj_def]
  by_cases hj : (0 : ℚ) < j.val
  · have hneg := (HalfInt.pos_iff_toMayaIdx_neg j).mp hj
    rw [ite_eq_left hj, ite_eq_right (by omega)]
  · have hnn := (HalfInt.neg_iff_toMayaIdx_nonneg j).mp ((HalfInt.not_pos_iff_neg j).mp hj)
    rw [ite_eq_right hj]; by_cases hij : i.toMayaIdx = j.toMayaIdx
    · rw [ite_eq_left ⟨hij, hnn⟩]
    · have hcar := fermCreate_mul_fermAnnih_add R i.toMayaIdx j.toMayaIdx
      rw [ite_eq_right hij] at hcar; rw [ite_eq_right (fun h ↦ hij h.1)]
      exact eq_neg_of_add_eq_zero_left
        (a := fermCreate R i.toMayaIdx * fermAnnih R j.toMayaIdx) hcar
@[simp] theorem normalOrder_diag_vacuum (R : Type*) [CommRing R] (k : HalfInt) :
    normalOrder R k k (fockVacuum R) = 0 := by
  rw [normalOrder_def, fockVacuum_def]; exact fermNormalPair_diag_vacuum R k.toMayaIdx

/-! ### 4. Definition 5.2: Operators `ℱ_r`, Charge, Energy, and Sign Discrepancy -/

private def normalDiagCoeff (S : MayaState) (n : ℤ) : ℤ :=
  if n < 0 then (if S.occ n = true then 1 else 0) else (if S.occ n = false then -1 else 0)
private theorem fermNormalPair_diag_single (R : Type*) [CommRing R] (S : MayaState) (n : ℤ)
    (c : R) : fermNormalPair R n n (Finsupp.single S c) =
      (normalDiagCoeff S n : R) • Finsupp.single S c := by
  rw [fermNormalPair_def, normalDiagCoeff]
  by_cases hn : n < 0
  · rw [ite_eq_right (by omega), ite_eq_left hn, mul_apply_eq_comp, fermAnnih_single]
    by_cases hocc : S.occ n = true
    · rw [ite_eq_left hocc, ite_eq_left hocc, map_smul, fermCreate_single,
        MayaState.occ_eraseSite_self, ite_eq_left rfl, MayaState.countLt_eraseSite_of_le _ le_rfl,
        MayaState.insertSite_eraseSite_of_occ S hocc, smul_smul, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, Int.cast_one]
    · simp [hocc]
  · rw [ite_eq_left ⟨rfl, not_lt.mp hn⟩, ite_eq_right hn, LinearMap.neg_apply, mul_apply_eq_comp,
      fermCreate_single]
    by_cases hocc : S.occ n = false
    · rw [ite_eq_left hocc, ite_eq_left hocc, map_smul, fermAnnih_single,
        MayaState.occ_insertSite_self, ite_eq_left rfl,
        MayaState.countLt_insertSite_of_le _ le_rfl,
        MayaState.eraseSite_insertSite_of_occ_eq_false S hocc, smul_smul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul, Int.cast_neg, Int.cast_one, neg_one_smul]
    · simp [hocc]
private theorem normalDiagCoeff_eq_zero_of_outside (S : MayaState) {n : ℤ}
    (hn : n < -(mayaBound S : ℤ) ∨ (mayaBound S : ℤ) ≤ n) : normalDiagCoeff S n = 0 := by
  rcases hn with hlt | hge
  · rw [normalDiagCoeff, ite_eq_left (by omega), ite_eq_right]
    exact fun ht ↦ Bool.noConfusion (ht.symm.trans (occ_eq_false_of_lt_neg_mayaBound S hlt))
  · rw [normalDiagCoeff, ite_eq_right (by omega), ite_eq_right]
    exact fun hf ↦ Bool.noConfusion (hf.symm.trans (occ_eq_true_of_mayaBound_le S hge))
/-- Eigenvalue of `ℱ_r` on the basis vector `v_S`. -/
def fermOpFEigenval (r : ℕ) (S : MayaState) : ℚ :=
  ∑ n ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
    (((HalfInt.toMayaIdx.symm n).val ^ r) / (r.factorial : ℚ)) * (normalDiagCoeff S n : ℚ)
private theorem fermOpFEigenval_eq_sum_Ico (r : ℕ) (S : MayaState) {a b : ℤ}
    (ha : a ≤ -(mayaBound S : ℤ)) (hb : (mayaBound S : ℤ) ≤ b) :
    fermOpFEigenval r S = ∑ n ∈ Finset.Ico a b,
      (((HalfInt.toMayaIdx.symm n).val ^ r) / (r.factorial : ℚ)) * (normalDiagCoeff S n : ℚ) :=
  Finset.sum_subset (Finset.Ico_subset_Ico ha hb) fun n _ hnot ↦ by
    rw [Finset.mem_Ico] at hnot
    rw [normalDiagCoeff_eq_zero_of_outside S (by omega), Int.cast_zero, mul_zero]
/-- The operator `ℱ_r = ∑_{k ∈ ℤ + 1/2} (k^r / r!) :ψ_k ψ_k^*:` acting diagonally on `v_S`. -/
noncomputable def fermOpF (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    Module.End R (FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦
    (algebraMap ℚ R (fermOpFEigenval r S)) • Finsupp.single S 1
theorem fermOpF_single (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (S : MayaState) (c : R) :
    fermOpF R r (Finsupp.single S c) =
      (algebraMap ℚ R (fermOpFEigenval r S)) • Finsupp.single S c := by
  rw [fermOpF, Finsupp.linearCombination_single, smul_comm, Finsupp.smul_single, smul_eq_mul,
    mul_one]
/-- Diagonal action of `ℱ_r` on basis vectors `v_S`. -/
theorem fermOpF_basis (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (S : MayaState) :
    fermOpF R r (fockBasis R S) = (algebraMap ℚ R (fermOpFEigenval r S)) • fockBasis R S := by
  rw [fockBasis_def, fermBasis_def]; exact fermOpF_single R r S 1
/-- Window-independent expansion of `ℱ_r (single S c)` over `[a, b) ⊇ [-mayaBound S, B)`. -/
theorem fermOpF_single_eq_sum_Ico (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (S : MayaState)
    (c : R) {a b : ℤ} (ha : a ≤ -(mayaBound S : ℤ)) (hb : (mayaBound S : ℤ) ≤ b) :
    fermOpF R r (Finsupp.single S c) = ∑ n ∈ Finset.Ico a b,
      (algebraMap ℚ R (((HalfInt.toMayaIdx.symm n).val ^ r) / (r.factorial : ℚ))) •
        normalOrder R (HalfInt.toMayaIdx.symm n) (HalfInt.toMayaIdx.symm n)
          (Finsupp.single S c) := by
  rw [fermOpF_single, fermOpFEigenval_eq_sum_Ico r S ha hb, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [normalOrder_def, Equiv.apply_symm_apply, fermNormalPair_diag_single, map_mul, map_intCast,
      mul_smul]
private theorem fermOpFEigenval_eq_neg_add_holes (r : ℕ) (S : MayaState) :
    fermOpFEigenval r S =
      (∑ n ∈ S.neg, ((HalfInt.toMayaIdx.symm n).val ^ r) / (r.factorial : ℚ)) -
        (∑ n ∈ S.holes, ((HalfInt.toMayaIdx.symm n).val ^ r) / (r.factorial : ℚ)) := by
  let B : ℤ := mayaBound S; have hB : 0 ≤ B := Int.natCast_nonneg _
  rw [fermOpFEigenval, ← Finset.Ico_union_Ico_eq_Ico (show -B ≤ 0 by omega) hB,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive (-B) 0 B), sub_eq_add_neg]
  congr 1
  · rw [← Finset.sum_subset (fun x hx ↦
        Finset.mem_Ico.mpr ⟨neg_ge_neg_mayaBound S hx, S.neg_lt x hx⟩)]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        simp [normalDiagCoeff, S.neg_lt n hn,
          (MayaState.occ_iff S n).mpr (Or.inl ⟨S.neg_lt n hn, hn⟩)]
    · intro n hn hnot; simp [normalDiagCoeff, (Finset.mem_Ico.mp hn).2,
        (MayaState.occ_eq_false_iff S n).mpr (Or.inl ⟨(Finset.mem_Ico.mp hn).2, hnot⟩)]
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (fun x hx ↦
        Finset.mem_Ico.mpr ⟨S.holes_nonneg x hx, holes_lt_mayaBound S hx⟩)]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        simp [normalDiagCoeff, not_lt.mpr (S.holes_nonneg n hn),
          (MayaState.occ_eq_false_iff S n).mpr (Or.inr ⟨S.holes_nonneg n hn, hn⟩)]
    · intro n hn hnot; simp [normalDiagCoeff, not_lt.mpr (Finset.mem_Ico.mp hn).1,
        (MayaState.occ_iff S n).mpr (Or.inr ⟨(Finset.mem_Ico.mp hn).1, hnot⟩)]
@[simp] theorem fermOpFEigenval_zero (S : MayaState) : fermOpFEigenval 0 S = (S.charge : ℚ) := by
  rw [fermOpFEigenval_eq_neg_add_holes, MayaState.charge_def]; simp
/-- Action of the charge operator `ℱ_0` on basis states: `ℱ_0 v_S = charge(S) · v_S`. -/
theorem fermOpF_zero_basis (R : Type*) [CommRing R] [Algebra ℚ R] (S : MayaState) :
    fermOpF R 0 (fockBasis R S) = (S.charge : R) • fockBasis R S := by
  rw [fermOpF_basis, fermOpFEigenval_zero, map_intCast]
theorem fermOpFEigenval_one_eq (S : MayaState) :
    fermOpFEigenval 1 S =
      (∑ n ∈ S.neg, (-(n : ℚ) - 1 / 2)) + (∑ n ∈ S.holes, ((n : ℚ) + 1 / 2)) := by
  rw [fermOpFEigenval_eq_neg_add_holes, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, HalfInt.toMayaIdx_symm_val]
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, HalfInt.toMayaIdx_symm_val]; ring
/-- Nonnegativity of the energy eigenvalue `ℱ_1` on every Maya state. -/
theorem fermOpF_one_eigenval_nonneg (S : MayaState) : 0 ≤ fermOpFEigenval 1 S := by
  rw [fermOpFEigenval_one_eq]; refine add_nonneg (Finset.sum_nonneg fun n hn ↦ ?_)
    (Finset.sum_nonneg fun n hn ↦ ?_)
  · have : (n : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (S.neg_lt n hn)
    linarith
  · have : (0 : ℚ) ≤ n := by exact_mod_cast S.holes_nonneg n hn
    linarith
/-- Vacuum energy characterization: `ℱ_1 v_S = 0` if and only if `S = vacuum`. -/
theorem fermOpF_one_eigenval_eq_zero_iff (S : MayaState) :
    fermOpFEigenval 1 S = 0 ↔ S = MayaState.vacuum := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by
    rw [h, fermOpFEigenval_one_eq, MayaState.vacuum_neg, MayaState.vacuum_holes]; simp⟩
  rw [fermOpFEigenval_one_eq] at h0
  have hnp : ∀ m ∈ S.neg, (0 : ℚ) < -(m : ℚ) - 1 / 2 := fun m hm ↦ by
    have : (m : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (S.neg_lt m hm)
    linarith
  have hhp : ∀ m ∈ S.holes, (0 : ℚ) < (m : ℚ) + 1 / 2 := fun m hm ↦ by
    have : (0 : ℚ) ≤ m := by exact_mod_cast S.holes_nonneg m hm
    linarith
  ext x <;> simp only [MayaState.vacuum_def, Finset.notMem_empty, iff_false]
  · intro hn; linarith [hnp x hn, Finset.single_le_sum (f := fun m : ℤ ↦ -(m : ℚ) - 1 / 2)
      (fun m hm ↦ (hnp m hm).le) hn, Finset.sum_nonneg (fun m hm ↦ (hhp m hm).le)]
  · intro hn; linarith [hhp x hn, Finset.single_le_sum (f := fun m : ℤ ↦ (m : ℚ) + 1 / 2)
      (fun m hm ↦ (hhp m hm).le) hn, Finset.sum_nonneg (fun m hm ↦ (hnp m hm).le)]
theorem fermOpFEigenval_one_mayaOfYoungDiagram (μ : YoungDiagram) :
    fermOpFEigenval 1 (mayaOfYoungDiagram μ) = (μ.card : ℚ) := by
  let L : ℕ := μ.colLen 0; let g : ℕ → ℤ := fun j ↦ (j : ℤ) - (μ.rowLen j : ℤ)
  let img : Finset ℤ := (Finset.range L).image g
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := μ.rowLen_anti i j hlt.le; dsimp [g] at hij; omega
    · rfl
    · have := μ.rowLen_anti j i hgt.le; dsimp [g] at hij; omega
  have himg_neg : img.filter (· < 0) = (mayaOfYoungDiagram μ).neg := by
    rw [mayaOfYoungDiagram_def]
  have hholes_def : Finset.Ico (0 : ℤ) L \ img = (mayaOfYoungDiagram μ).holes := by
    rw [mayaOfYoungDiagram_def]
  have hsum_img : ∑ n ∈ img, ((n : ℚ) + 1 / 2) =
      (∑ n ∈ (mayaOfYoungDiagram μ).neg, ((n : ℚ) + 1 / 2)) +
        (∑ n ∈ img.filter (fun x ↦ ¬ x < 0), ((n : ℚ) + 1 / 2)) := by
    conv_lhs => rw [← Finset.filter_union_filter_not_eq (p := (· < 0)) img, himg_neg]
    exact Finset.sum_union (himg_neg ▸ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
  have hico : Finset.Ico (0 : ℤ) L =
      (mayaOfYoungDiagram μ).holes ∪ img.filter (fun x ↦ ¬ x < 0) := by
    rw [← hholes_def]; refine (Finset.sdiff_union_inter (Finset.Ico (0 : ℤ) L) img).symm.trans ?_
    congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_filter, not_lt]
    exact ⟨fun ⟨⟨h0, _⟩, hx⟩ ↦ ⟨hx, h0⟩, fun ⟨hx, h0⟩ ↦ ⟨⟨h0, by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_range] at hj
      dsimp [g]; omega⟩, hx⟩⟩
  have hsum_ico : ∑ n ∈ Finset.Ico (0 : ℤ) L, ((n : ℚ) + 1 / 2) =
      (∑ n ∈ (mayaOfYoungDiagram μ).holes, ((n : ℚ) + 1 / 2)) +
        (∑ n ∈ img.filter (fun x ↦ ¬ x < 0), ((n : ℚ) + 1 / 2)) := by
    conv_lhs => rw [hico]; exact Finset.sum_union (hholes_def ▸ Finset.disjoint_left.mpr
      fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1)
  have hsum_g : ∑ n ∈ img, ((n : ℚ) + 1 / 2) =
      (∑ j ∈ Finset.range L, ((j : ℚ) + 1 / 2)) - (μ.card : ℚ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h), show (μ.card : ℚ) =
      ∑ j ∈ Finset.range L, (μ.rowLen j : ℚ) by
        exact_mod_cast YoungDiagram.card_eq_sum_range_rowLen μ (le_rfl : μ.colLen 0 ≤ L),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [g]; push_cast; ring
  have hsum_range : ∑ n ∈ Finset.Ico (0 : ℤ) L, ((n : ℚ) + 1 / 2) =
      ∑ j ∈ Finset.range L, ((j : ℚ) + 1 / 2) :=
    (Finset.sum_nbij (fun j : ℕ ↦ (j : ℤ)) (fun j hj ↦ Finset.mem_Ico.mpr ⟨Int.natCast_nonneg j,
        Int.ofNat_lt.mpr (Finset.mem_range.mp hj)⟩) (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ ⟨z.toNat, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hz; omega),
        Int.toNat_of_nonneg (Finset.mem_Ico.mp hz).1⟩) (fun _ _ ↦ rfl)).symm
  rw [fermOpFEigenval_one_eq, show ∑ n ∈ (mayaOfYoungDiagram μ).neg, (-(n : ℚ) - 1 / 2) =
      -(∑ n ∈ (mayaOfYoungDiagram μ).neg, ((n : ℚ) + 1 / 2)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; linarith
/-- Energy of a partition ket `|λ⟩`: `ℱ_1 |λ⟩ = |λ| · |λ⟩`. -/
theorem fermOpF_one_partitionKet (R : Type*) [CommRing R] [Algebra ℚ R] (μ : YoungDiagram) :
    fermOpF R 1 (partitionKet R μ) = (μ.card : R) • partitionKet R μ := by
  rw [partitionKet_def, fermOpF_basis, fermOpFEigenval_one_mayaOfYoungDiagram, map_natCast]
/-- Operator `𝒪` has charge `c ∈ ℤ` in the convention `[𝒪, ℱ_0] = c · 𝒪`. -/
def HasCharge (R : Type*) [CommRing R] [Algebra ℚ R] (O : Module.End R (FermionFock R)) (c : ℤ) :
    Prop := ⁅O, fermOpF R 0⁆ = (c : R) • O
/-- Operator `𝒪` has energy `E ∈ ℚ` in the convention `[𝒪, ℱ_1] = E · 𝒪`. -/
def HasEnergy (R : Type*) [CommRing R] [Algebra ℚ R] (O : Module.End R (FermionFock R)) (E : ℚ) :
    Prop := ⁅O, fermOpF R 1⁆ = (algebraMap ℚ R E) • O
private theorem fermEnd_ext_basis {R : Type*} [CommRing R] {f g : Module.End R (FermionFock R)}
    (h : ∀ S : MayaState, f (fockBasis R S) = g (fockBasis R S)) : f = g :=
  Finsupp.lhom_ext fun S c ↦ by rw [single_eq_smul_fockBasis, map_smul, map_smul, h S]
/-- `ℱ_r` has charge `0` (`[ℱ_r, ℱ_0] = 0`). -/
theorem hasCharge_fermOpF (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    HasCharge R (fermOpF R r) 0 := by
  rw [HasCharge, Int.cast_zero, zero_smul]; refine fermEnd_ext_basis fun S ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp,
    map_smul, fermOpF_basis, smul_smul, mul_comm, sub_self]
/-- Repaired charge commutator for `ψ_k`: `[ℱ_0, ψ_k] = ψ_k`, i.e. `[ψ_k, ℱ_0] = -ψ_k`. -/
theorem lie_fermOpF_zero_psi (R : Type*) [CommRing R] [Algebra ℚ R] (k : HalfInt) :
    ⁅fermOpF R 0, psi R k⁆ = psi R k := by
  refine fermEnd_ext_basis fun S ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, fermOpF_zero_basis,
    map_smul]
  by_cases hocc : S.occ k.toMayaIdx = false
  · rw [psi_fockBasis, ite_eq_left hocc, map_smul, fermOpF_zero_basis,
      MayaState.charge_insertSite, ite_eq_right (fun h ↦ Bool.noConfusion (hocc.symm.trans h)),
      Int.cast_add, Int.cast_one, add_smul, one_smul, smul_add, smul_smul, smul_smul,
      mul_comm (S.charge : R), add_sub_cancel_left]
  · rw [psi_fockBasis, ite_eq_right hocc]; simp
theorem hasCharge_psi (R : Type*) [CommRing R] [Algebra ℚ R] (k : HalfInt) :
    HasCharge R (psi R k) (-1) := by
  rw [HasCharge, end_lie_skew, lie_fermOpF_zero_psi, Int.cast_neg, Int.cast_one]; simp
/-- Repaired charge commutator for `ψ_k^*`: `[ℱ_0, ψ_k^*] = -ψ_k^*`. -/
theorem lie_fermOpF_zero_psiAdj (R : Type*) [CommRing R] [Algebra ℚ R] (k : HalfInt) :
    ⁅fermOpF R 0, psiAdj R k⁆ = -psiAdj R k := by
  refine fermEnd_ext_basis fun S ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, fermOpF_zero_basis,
    map_smul, LinearMap.neg_apply]
  by_cases hocc : S.occ k.toMayaIdx = true
  · rw [psiAdj_fockBasis, ite_eq_left hocc, map_smul, fermOpF_zero_basis,
      MayaState.charge_eraseSite, ite_eq_left hocc, Int.cast_sub, Int.cast_one, sub_smul,
      one_smul, smul_sub, smul_smul, smul_smul, mul_comm (S.charge : R), sub_sub_cancel_left]
  · rw [psiAdj_fockBasis, ite_eq_right hocc]; simp
theorem hasCharge_psiAdj (R : Type*) [CommRing R] [Algebra ℚ R] (k : HalfInt) :
    HasCharge R (psiAdj R k) 1 := by
  rw [HasCharge, end_lie_skew, lie_fermOpF_zero_psiAdj, Int.cast_one]; simp
/-- Normal-ordered pairs `:ψ_i ψ_j^*:` have charge `0` (`[:ψ_i ψ_j^*:, ℱ_0] = 0`). -/
theorem hasCharge_normalOrder (R : Type*) [CommRing R] [Algebra ℚ R] (i j : HalfInt) :
    HasCharge R (normalOrder R i j) 0 := by
  rw [HasCharge, Int.cast_zero, zero_smul, normalOrder_eq_ite]
  have h1 : fermOpF R 0 * psi R i = psi R i + psi R i * fermOpF R 0 :=
    sub_eq_iff_eq_add.mp (by rw [← Ring.lie_def, lie_fermOpF_zero_psi])
  have h2 : fermOpF R 0 * psiAdj R j = -psiAdj R j + psiAdj R j * fermOpF R 0 :=
    sub_eq_iff_eq_add.mp (by rw [← Ring.lie_def, lie_fermOpF_zero_psiAdj])
  split_ifs with hj
  · rw [Ring.lie_def, ← mul_assoc (fermOpF R 0), h1, add_mul, mul_assoc (psi R i) (fermOpF R 0),
      h2, mul_add, mul_neg, mul_assoc]; abel
  · rw [Ring.lie_def, neg_mul, mul_neg, ← mul_assoc (fermOpF R 0), h2, add_mul, neg_mul,
      mul_assoc (psiAdj R j) (fermOpF R 0), h1, mul_add, mul_assoc]; abel
private theorem charge_commutator_sign_counterexample_field (K : Type*) [Field K] [CharZero K] :
    ⁅psi K (HalfInt.ofInt 0), fermOpF K 0⁆ (fockVacuum K) =
      -(psi K (HalfInt.ofInt 0) (fockVacuum K)) ∧
    psi K (HalfInt.ofInt 0) (fockVacuum K) ≠ 0 ∧
    ⁅psi K (HalfInt.ofInt 0), fermOpF K 0⁆ ≠ (1 : K) • psi K (HalfInt.ofInt 0) := by
  have hlie : ⁅psi K (HalfInt.ofInt 0), fermOpF K 0⁆ = -(psi K (HalfInt.ofInt 0)) := by
    rw [end_lie_skew, lie_fermOpF_zero_psi]
  have hv_ne : psi K (HalfInt.ofInt 0) (fockVacuum K) ≠ 0 := by
    rw [fockVacuum_eq_fockBasis, psi_fockBasis, HalfInt.toMayaIdx_ofInt, show -(0 : ℤ) - 1 = -1 by
      omega, MayaState.vacuum_occ]
    simp only [show ¬ (0 : ℤ) ≤ -1 by omega, decide_false, ↓reduceIte, MayaState.vacuum_countLt]
    intro h0; have hval := DFunLike.congr_fun h0 (MayaState.vacuum.insertSite (-1))
    simp [fockBasis_apply] at hval
  refine ⟨by rw [hlie, LinearMap.neg_apply], hv_ne, fun heq ↦ hv_ne ?_⟩
  have hval := congrArg (· <| fockVacuum K) heq; rw [hlie, LinearMap.neg_apply, one_smul] at hval
  exact (smul_eq_zero.mp (show (2 : K) • psi K (HalfInt.ofInt 0) (fockVacuum K) = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hval.symm)).resolve_left two_ne_zero
/-- Counterexample to the sign in `main.tex:1213-1215`: for `k = 1/2` over `ℚ`,
`[ψ_{1/2}, ℱ_0] v_∅ = -ψ_{1/2} v_∅ ≠ +ψ_{1/2} v_∅`. -/
theorem charge_commutator_sign_counterexample :
    ⁅psi ℚ (HalfInt.ofInt 0), fermOpF ℚ 0⁆ (fockVacuum ℚ) =
      -(psi ℚ (HalfInt.ofInt 0) (fockVacuum ℚ)) ∧
    psi ℚ (HalfInt.ofInt 0) (fockVacuum ℚ) ≠ 0 ∧
    ⁅psi ℚ (HalfInt.ofInt 0), fermOpF ℚ 0⁆ ≠ (1 : ℚ) • psi ℚ (HalfInt.ofInt 0) :=
  charge_commutator_sign_counterexample_field ℚ
/-- Complex-coefficient version of `charge_commutator_sign_counterexample`. -/
theorem charge_commutator_sign_counterexample_complex :
    ⁅psi ℂ (HalfInt.ofInt 0), fermOpF ℂ 0⁆ (fockVacuum ℂ) =
      -(psi ℂ (HalfInt.ofInt 0) (fockVacuum ℂ)) ∧
    psi ℂ (HalfInt.ofInt 0) (fockVacuum ℂ) ≠ 0 ∧
    ⁅psi ℂ (HalfInt.ofInt 0), fermOpF ℂ 0⁆ ≠ (1 : ℂ) • psi ℂ (HalfInt.ofInt 0) :=
  charge_commutator_sign_counterexample_field ℂ

private theorem fermOpFEigenval_one_eraseSite (S : MayaState) {n : ℤ} (hocc : S.occ n = true) :
    fermOpFEigenval 1 (S.eraseSite n) = fermOpFEigenval 1 S - (HalfInt.toMayaIdx.symm n).val := by
  rw [fermOpFEigenval_one_eq, fermOpFEigenval_one_eq, show (S.eraseSite n).neg =
      if n < 0 then S.neg.erase n else S.neg by rw [MayaState.eraseSite_def],
    show (S.eraseSite n).holes = if n < 0 then S.holes else insert n S.holes by
      rw [MayaState.eraseSite_def], HalfInt.toMayaIdx_symm_val]
  by_cases hn : n < 0
  · rw [ite_eq_left hn, ite_eq_left hn, Finset.sum_erase_eq_sub
      (((MayaState.occ_iff S n).mp hocc).resolve_right (fun h ↦ absurd h.1 (not_le.mpr hn))).2]
    ring
  · rw [ite_eq_right hn, ite_eq_right hn, Finset.sum_insert
      (((MayaState.occ_iff S n).mp hocc).resolve_left (fun h ↦ absurd h.1 hn)).2]; ring

private theorem fermOpFEigenval_one_insertSite (S : MayaState) {m : ℤ} (hocc : S.occ m = false) :
    fermOpFEigenval 1 (S.insertSite m) =
      fermOpFEigenval 1 S + (HalfInt.toMayaIdx.symm m).val := by
  have h := fermOpFEigenval_one_eraseSite (S.insertSite m) (MayaState.occ_insertSite_self S m)
  rw [MayaState.eraseSite_insertSite_of_occ_eq_false S hocc] at h; linarith

/-- Energy of normal-ordered pairs: `[:ψ_i ψ_j^*:, ℱ_1] = (j - i) · :ψ_i ψ_j^*:`. -/
theorem hasEnergy_normalOrder (R : Type*) [CommRing R] [Algebra ℚ R] (i j : HalfInt) :
    HasEnergy R (normalOrder R i j) (j.val - i.val) := by
  rw [HasEnergy]; refine fermEnd_ext_basis fun S ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, fermOpF_basis, map_smul, normalOrder_def, fermNormalPair_def,
    fockBasis_def, fermBasis_def]
  set m := i.toMayaIdx; set n := j.toMayaIdx
  by_cases hdiag : m = n ∧ 0 ≤ n
  · obtain rfl := HalfInt.toMayaIdx.injective hdiag.1
    rw [ite_eq_left hdiag, LinearMap.neg_apply, mul_apply_eq_comp, fermCreate_single]
    by_cases hocc : S.occ i.toMayaIdx = false
    · rw [ite_eq_left hocc, map_smul, fermAnnih_single, MayaState.occ_insertSite_self,
        ite_eq_left rfl, MayaState.eraseSite_insertSite_of_occ_eq_false S hocc]
      simp only [map_neg, map_smul, fermOpF_single]; simp
    · rw [ite_eq_right hocc]; simp
  · rw [ite_eq_right hdiag, mul_apply_eq_comp, fermAnnih_single]
    by_cases hocc : S.occ n = true
    · rw [ite_eq_left hocc, map_smul, fermCreate_single]
      by_cases hocc' : (S.eraseSite n).occ m = false
      · rw [ite_eq_left hocc', map_smul, map_smul, fermOpF_single,
          fermOpFEigenval_one_insertSite _ hocc', fermOpFEigenval_one_eraseSite S hocc]
        dsimp only [m, n]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp only [smul_smul, ← sub_smul]; congr 1; rw [map_sub, map_add, map_sub]; ring
      · rw [ite_eq_right hocc']; simp
    · rw [ite_eq_right hocc]; simp

private theorem fermOpF_apply_coeff (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ)
    (w : FermionFock R) (S : MayaState) :
    (fermOpF R r w) S = algebraMap ℚ R (fermOpFEigenval r S) * w S := by
  conv_lhs => rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  simp_rw [fermOpF_single, finset_sum_fock_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single S (fun _ _ hb ↦ by simp [hb])
    (fun hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot])]; simp

private theorem algebraMap_rat_mul_eq_zero_of_pos {R : Type*} [CommRing R] [Algebra ℚ R]
    {q : ℚ} (hq : 0 < q) {x : R} (h : algebraMap ℚ R q * x = 0) : x = 0 := by
  have h1 := congrArg (algebraMap ℚ R q⁻¹ * ·) h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq.ne', map_one, one_mul, mul_zero] at h1

/-- Positive-energy operators annihilate the vacuum (`[𝒪, ℱ_1] = E · 𝒪` with `E > 0` implies
`𝒪 v_∅ = 0`). -/
theorem apply_vacuum_eq_zero_of_hasEnergy_pos (R : Type*) [CommRing R] [Algebra ℚ R]
    {O : Module.End R (FermionFock R)} {E : ℚ} (hO : HasEnergy R O E) (hE : (0 : ℚ) < E) :
    O (fockVacuum R) = 0 := by
  have h0 : ⁅O, fermOpF R 1⁆ (fockVacuum R) = (algebraMap ℚ R E) • O (fockVacuum R) := by
    rw [hO, LinearMap.smul_apply]
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    fockVacuum_eq_fockBasis, fermOpF_basis, (fermOpF_one_eigenval_eq_zero_iff _).mpr rfl,
    map_zero, zero_smul, map_zero, zero_sub] at h0
  ext S; have hS := DFunLike.congr_fun h0 S
  rw [Finsupp.neg_apply, fermOpF_apply_coeff, Finsupp.smul_apply, smul_eq_mul] at hS
  rw [fockVacuum_eq_fockBasis]
  exact algebraMap_rat_mul_eq_zero_of_pos
    (add_pos_of_nonneg_of_pos (fermOpF_one_eigenval_nonneg S) hE)
    (by rw [map_add, add_mul]; linear_combination -hS)

/-- Negative-energy operators are annihilated by the covacuum (`[𝒪, ℱ_1] = E · 𝒪` with `E < 0`
implies `⟨∅ | 𝒪 v⟩ = 0` for all `v ∈ 𝒱`). -/
theorem covacuum_apply_eq_zero_of_hasEnergy_neg (R : Type*) [CommRing R] [Algebra ℚ R]
    {O : Module.End R (FermionFock R)} {E : ℚ} (hO : HasEnergy R O E) (hE : E < (0 : ℚ))
    (v : FermionFock R) : covacuum R (O v) = 0 := by
  have hbasis : ∀ S : MayaState, covacuum R (O (fockBasis R S)) = 0 := fun S ↦ by
    have hS := DFunLike.congr_fun (congrArg (· <| fockBasis R S) hO) MayaState.vacuum
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, fermOpF_basis,
      map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, fermOpF_apply_coeff,
      (fermOpF_one_eigenval_eq_zero_iff _).mpr rfl, map_zero, zero_mul, LinearMap.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, sub_zero] at hS
    rw [covacuum_apply]; exact algebraMap_rat_mul_eq_zero_of_pos
      (sub_pos.mpr (lt_of_lt_of_le hE (fermOpF_one_eigenval_nonneg S)))
      (by rw [map_sub, sub_mul]; linear_combination hS)
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2, add_zero]
  | single S c => rw [single_eq_smul_fockBasis, map_smul, map_smul, hbasis S, smul_zero]

/-! ### 5. Definition 5.3: Free Bosons and `q`-Twisted Free Bosons -/

/-- The free boson operator `α_E = ∑_{k ∈ ℤ + 1/2} :ψ_{k - E} ψ_k^*:` for `E ∈ ℤ`. -/
noncomputable def freeBoson (R : Type*) [CommRing R] (E : ℤ) : Module.End R (FermionFock R) :=
  fermJ R E
theorem freeBoson_def (R : Type*) [CommRing R] (E : ℤ) : freeBoson R E = fermJ R E := by
  rw [freeBoson]
theorem freeBoson_single_eq_sum_normalOrder (R : Type*) [CommRing R] (E : ℤ) (S : MayaState)
    (c : R) {a b : ℤ} (ha : a ≤ -(mayaBound S : ℤ)) (hb1 : (mayaBound S : ℤ) ≤ b)
    (hb2 : (mayaBound S : ℤ) ≤ b + E) :
    freeBoson R E (Finsupp.single S c) = ∑ n ∈ Finset.Ico a b,
      normalOrder R ((HalfInt.toMayaIdx.symm n).shift (-E)) (HalfInt.toMayaIdx.symm n)
        (Finsupp.single S c) := by
  rw [freeBoson_def, fermJ_single_eq_sum_Ico R E S c ha hb1 hb2]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [normalOrder_def, HalfInt.toMayaIdx_shift_neg, Equiv.apply_symm_apply]
/-- Free bosons have charge `0` (`[α_E, ℱ_0] = 0`). -/
theorem hasCharge_freeBoson (R : Type*) [CommRing R] [Algebra ℚ R] (E : ℤ) :
    HasCharge R (freeBoson R E) 0 := by
  rw [HasCharge, Int.cast_zero, zero_smul]; refine fermEnd_ext_basis fun S ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, fermOpF_zero_basis, map_smul, fockBasis_def, fermBasis_def,
    freeBoson_single_eq_sum_normalOrder R E S 1 (a := -((mayaBound S : ℤ) + E.natAbs))
      (b := (mayaBound S : ℤ) + E.natAbs) (by omega) (by omega) (by omega),
    map_sum, Finset.smul_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hc := hasCharge_normalOrder R ((HalfInt.toMayaIdx.symm n).shift (-E))
    (HalfInt.toMayaIdx.symm n)
  rw [HasCharge, Int.cast_zero, zero_smul, Ring.lie_def, sub_eq_zero] at hc
  have hval := congrArg (· <| fockBasis R S) hc
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, fermOpF_zero_basis, map_smul, fockBasis_def,
    fermBasis_def] at hval
/-- Free bosons have energy `E` (`[α_E, ℱ_1] = E · α_E`). -/
theorem hasEnergy_freeBoson (R : Type*) [CommRing R] [Algebra ℚ R] (E : ℤ) :
    HasEnergy R (freeBoson R E) E := by
  rw [HasEnergy]; refine fermEnd_ext_basis fun S ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, fermOpF_basis, map_smul, fockBasis_def, fermBasis_def,
    freeBoson_single_eq_sum_normalOrder R E S 1 (a := -((mayaBound S : ℤ) + E.natAbs))
      (b := (mayaBound S : ℤ) + E.natAbs) (by omega) (by omega) (by omega),
    map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set k := HalfInt.toMayaIdx.symm n; have he := hasEnergy_normalOrder R (k.shift (-E)) k
  rw [HasEnergy, show k.val - (k.shift (-E)).val = (E : ℚ) by
    rw [HalfInt.shift_val]; push_cast; ring, Ring.lie_def] at he
  have hval := congrArg (· <| fockBasis R S) he
  rwa [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    fermOpF_basis, map_smul, fockBasis_def, fermBasis_def] at hval
/-- Heisenberg commutation relation `[α_E, α_F] = E · δ_{E + F, 0}`. -/
theorem lie_freeBoson (R : Type*) [CommRing R] (E F : ℤ) :
    ⁅freeBoson R E, freeBoson R F⁆ = if E + F = 0 then (E : R) • 1 else 0 := by
  rw [freeBoson_def, freeBoson_def]; exact lie_fermJ R E F
private noncomputable def absNormalPairBasis (R : Type*) [CommRing R] (m n : ℤ) (S : MayaState) :
    FermionFock R :=
  if m ≠ n then
    if S.occ n = true ∧ S.occ m = false then fockBasis R ((S.eraseSite n).insertSite m) else 0
  else if (n < 0 ∧ S.occ n = true) ∨ (0 ≤ n ∧ S.occ n = false) then fockBasis R S else 0
/-- Magnitude normal-ordered operator `⋮ ψ_i ψ_j^* ⋮`, replacing the `±1` sign of `:ψ_i ψ_j^*:`
on each Maya state by `+1` while preserving zeros. -/
noncomputable def absNormalOrder (R : Type*) [CommRing R] (i j : HalfInt) :
    Module.End R (FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦ absNormalPairBasis R i.toMayaIdx j.toMayaIdx S
theorem absNormalOrder_single_of_ne (R : Type*) [CommRing R] {i j : HalfInt} (hij : i ≠ j)
    (S : MayaState) (c : R) :
    absNormalOrder R i j (Finsupp.single S c) =
      if S.occ j.toMayaIdx = true ∧ S.occ i.toMayaIdx = false then
        c • fockBasis R ((S.eraseSite j.toMayaIdx).insertSite i.toMayaIdx) else 0 := by
  rw [absNormalOrder, Finsupp.linearCombination_single, absNormalPairBasis,
    ite_eq_left (fun h ↦ hij (HalfInt.toMayaIdx.injective h))]; split_ifs <;> simp
theorem absNormalOrder_single_self (R : Type*) [CommRing R] (k : HalfInt) (S : MayaState)
    (c : R) : absNormalOrder R k k (Finsupp.single S c) =
      if (k.toMayaIdx < 0 ∧ S.occ k.toMayaIdx = true) ∨
          (0 ≤ k.toMayaIdx ∧ S.occ k.toMayaIdx = false) then c • fockBasis R S else 0 := by
  rw [absNormalOrder, Finsupp.linearCombination_single, absNormalPairBasis,
    ite_eq_right (not_not.mpr rfl)]; split_ifs <;> simp
theorem absNormalOrder_fockBasis_of_ne (R : Type*) [CommRing R] {i j : HalfInt} (hij : i ≠ j)
    (S : MayaState) :
    absNormalOrder R i j (fockBasis R S) =
      if S.occ j.toMayaIdx = true ∧ S.occ i.toMayaIdx = false then
        fockBasis R ((S.eraseSite j.toMayaIdx).insertSite i.toMayaIdx) else 0 := by
  rw [fockBasis_def, fermBasis_def, absNormalOrder_single_of_ne R hij]; split_ifs <;> simp
theorem absNormalOrder_fockBasis_self (R : Type*) [CommRing R] (k : HalfInt) (S : MayaState) :
    absNormalOrder R k k (fockBasis R S) =
      if (k.toMayaIdx < 0 ∧ S.occ k.toMayaIdx = true) ∨
          (0 ≤ k.toMayaIdx ∧ S.occ k.toMayaIdx = false) then fockBasis R S else 0 := by
  rw [fockBasis_def, fermBasis_def, absNormalOrder_single_self]
  split_ifs <;> simp [fockBasis_def, fermBasis_def]
/-- Exact Maya-coefficient characterization of `⋮ ψ_i ψ_j^* ⋮` over `ℤ`:
`⟨S₁ | ⋮ ψ_i ψ_j^* ⋮ | S₂⟩ = |⟨S₁ | :ψ_i ψ_j^*: | S₂⟩|`. -/
theorem absNormalOrder_coeff_eq_abs_normalOrder_coeff (i j : HalfInt) (S₁ S₂ : MayaState) :
    (absNormalOrder ℤ i j (fockBasis ℤ S₂)) S₁ = |(normalOrder ℤ i j (fockBasis ℤ S₂)) S₁| := by
  by_cases hij : i = j
  · subst hij; rw [absNormalOrder_fockBasis_self, normalOrder_def]
    conv_rhs => rw [fockBasis_def, fermBasis_def, fermNormalPair_diag_single, normalDiagCoeff,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hn : i.toMayaIdx < 0
    · by_cases hocc : S₂.occ i.toMayaIdx = true <;>
        simp [hn, not_le.mpr hn, hocc, fockBasis_apply]; split_ifs <;> simp
    · by_cases hocc : S₂.occ i.toMayaIdx = false <;>
        simp [hn, not_lt.mp hn, hocc, fockBasis_apply]; split_ifs <;> simp
  · have hne : i.toMayaIdx ≠ j.toMayaIdx := fun h ↦ hij (HalfInt.toMayaIdx.injective h)
    rw [absNormalOrder_fockBasis_of_ne ℤ hij, normalOrder_def]
    conv_rhs => rw [fockBasis_def, fermBasis_def, fermNormalPair_def,
      ite_eq_right (fun h : i.toMayaIdx = j.toMayaIdx ∧ 0 ≤ j.toMayaIdx ↦ hne h.1),
      mul_apply_eq_comp, fermAnnih_single]
    by_cases hj : S₂.occ j.toMayaIdx = true
    · rw [ite_eq_left hj, map_smul, fermCreate_single, MayaState.occ_eraseSite_of_ne _ hne]
      by_cases hi : S₂.occ i.toMayaIdx = false
      · rw [ite_eq_left (⟨hj, hi⟩ : S₂.occ j.toMayaIdx = true ∧ S₂.occ i.toMayaIdx = false),
          ite_eq_left hi, smul_smul, ← pow_add, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul, fockBasis_apply]; split_ifs <;> simp [abs_pow]
      · simp [hj, hi]
    · simp [hj]
private theorem shift_neg_ne_self {n E : ℤ} (hE : E ≠ 0) :
    (HalfInt.toMayaIdx.symm n).shift (-E) ≠ HalfInt.toMayaIdx.symm n := fun heq ↦ by
  have hidx := congrArg HalfInt.toMayaIdx heq; rw [HalfInt.toMayaIdx_shift_neg] at hidx; omega
private theorem absNormalOrder_shift_single_eq_zero_of_outside (R : Type*) [CommRing R]
    (S : MayaState) (E n : ℤ) (c : R)
    (hout : n < -(mayaBound S : ℤ) ∨ ((mayaBound S : ℤ) ≤ n ∧ (mayaBound S : ℤ) ≤ n + E)) :
    absNormalOrder R ((HalfInt.toMayaIdx.symm n).shift (-E)) (HalfInt.toMayaIdx.symm n)
      (Finsupp.single S c) = 0 := by
  by_cases hE : E = 0
  · subst hE; rw [neg_zero, HalfInt.shift_zero, absNormalOrder_single_self,
      Equiv.apply_symm_apply, ite_eq_right]
    rcases hout with hn | ⟨hn, _⟩
    · rintro (⟨_, hocc⟩ | ⟨_, _⟩)
      · exact Bool.noConfusion (hocc.symm.trans (occ_eq_false_of_lt_neg_mayaBound S hn))
      · omega
    · rintro (⟨_, _⟩ | ⟨_, hocc⟩)
      · omega
      · exact Bool.noConfusion (hocc.symm.trans (occ_eq_true_of_mayaBound_le S hn))
  · rw [absNormalOrder_single_of_ne R (shift_neg_ne_self hE), HalfInt.toMayaIdx_shift_neg,
      Equiv.apply_symm_apply, ite_eq_right]
    rcases hout with hn | ⟨_, hnE⟩
    · exact fun ⟨h, _⟩ ↦ Bool.noConfusion (h.symm.trans (occ_eq_false_of_lt_neg_mayaBound S hn))
    · exact fun ⟨_, h⟩ ↦ Bool.noConfusion (h.symm.trans (occ_eq_true_of_mayaBound_le S hnE))
/-- Symmetric integer content interval `[min(-n, -(n + E)), max(-n, -(n + E)) - 1]` for a hop
from half-integer `k = -n - 1/2` to `k - E = -(n + E) - 1/2`. -/
def bosonContentInterval (n E : ℤ) : Finset ℤ :=
  Finset.Icc (min (-n) (-(n + E))) (max (-n) (-(n + E)) - 1)
@[simp] theorem mem_bosonContentInterval (n E j : ℤ) :
    j ∈ bosonContentInterval n E ↔ min (-n) (-(n + E)) ≤ j ∧ j ≤ max (-n) (-(n + E)) - 1 := by
  rw [bosonContentInterval]; exact Finset.mem_Icc
/-- Literal ordered interval `Finset.Icc (-n) (-n - E - 1)` from `k + 1/2` to `k - E - 1/2`. -/
def bosonContentIntervalLit (n E : ℤ) : Finset ℤ := Finset.Icc (-n) (-n - E - 1)
@[simp] theorem mem_bosonContentIntervalLit (n E j : ℤ) :
    j ∈ bosonContentIntervalLit n E ↔ -n ≤ j ∧ j ≤ -n - E - 1 := by
  rw [bosonContentIntervalLit]; exact Finset.mem_Icc
theorem bosonContentInterval_eq_lit_of_nonpos (n : ℤ) {E : ℤ} (hE : E ≤ 0) :
    bosonContentInterval n E = bosonContentIntervalLit n E := by
  ext j; simp only [mem_bosonContentInterval, mem_bosonContentIntervalLit]; omega
theorem bosonContentIntervalLit_eq_empty_of_nonneg (n : ℤ) {E : ℤ} (hE : 0 ≤ E) :
    bosonContentIntervalLit n E = ∅ := by
  ext j; simp only [mem_bosonContentIntervalLit, Finset.notMem_empty, iff_false]; omega
theorem bosonContentInterval_symm (n E : ℤ) :
    bosonContentInterval n E = bosonContentInterval (n + E) (-E) := by
  ext j; simp only [mem_bosonContentInterval]; omega
theorem bosonContentInterval_neg_nat (n : ℤ) (ℓ : ℕ) :
    bosonContentInterval n (-(ℓ : ℤ)) = Finset.Icc (-n) (-n + (ℓ : ℤ) - 1) := by
  ext j; simp only [mem_bosonContentInterval, Finset.mem_Icc]; omega
private noncomputable def alphaTwistedOn (R : Type*) [CommRing R] (I : ℤ → ℤ → Finset ℤ)
    (q : ℤ → R) (E : ℤ) : Module.End R (FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦
    let B : ℤ := mayaBound S + E.natAbs
    ∑ n ∈ Finset.Ico (-B) B, (∏ j ∈ I n E, q j) •
      absNormalOrder R ((HalfInt.toMayaIdx.symm n).shift (-E)) (HalfInt.toMayaIdx.symm n)
        (Finsupp.single S 1)
/-- The `q`-twisted free boson operator `α_E^{𝐪}` with symmetric content interval product. -/
noncomputable def alphaTwisted (R : Type*) [CommRing R] (q : ℤ → R) (E : ℤ) :
    Module.End R (FermionFock R) := alphaTwistedOn R bosonContentInterval q E
/-- Literal `q`-twisted free boson operator using `bosonContentIntervalLit`. -/
noncomputable def alphaTwistedLit (R : Type*) [CommRing R] (q : ℤ → R) (E : ℤ) :
    Module.End R (FermionFock R) := alphaTwistedOn R bosonContentIntervalLit q E
/-- Window-independence of `alphaTwisted` on single basis vectors. -/
theorem alphaTwisted_single_eq_sum_Ico (R : Type*) [CommRing R] (q : ℤ → R) (E : ℤ)
    (S : MayaState) (c : R) {a b : ℤ} (ha : a ≤ -(mayaBound S : ℤ)) (hb1 : (mayaBound S : ℤ) ≤ b)
    (hb2 : (mayaBound S : ℤ) ≤ b + E) :
    alphaTwisted R q E (Finsupp.single S c) = ∑ n ∈ Finset.Ico a b,
      (∏ j ∈ bosonContentInterval n E, q j) •
        absNormalOrder R ((HalfInt.toMayaIdx.symm n).shift (-E)) (HalfInt.toMayaIdx.symm n)
          (Finsupp.single S c) := by
  rw [alphaTwisted, alphaTwistedOn, Finsupp.linearCombination_single, Finset.smul_sum]
  simp_rw [smul_comm c, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let B : ℤ := mayaBound S + E.natAbs
  rw [Finset.sum_subset (Finset.Ico_subset_Ico (min_le_right a (-B)) (le_max_right b B))
      fun n _ hnot ↦ absNormalOrder_shift_single_eq_zero_of_outside R S E n _
        (by rw [Finset.mem_Ico] at hnot; omega),
    Finset.sum_subset (Finset.Ico_subset_Ico (min_le_left a (-B)) (le_max_left b B))
      fun n _ hnot ↦ absNormalOrder_shift_single_eq_zero_of_outside R S E n _
        (by rw [Finset.mem_Ico] at hnot; omega)]
/-- `alphaTwisted` and `alphaTwistedLit` coincide identically whenever `E ≤ 0`. -/
theorem alphaTwisted_eq_alphaTwistedLit_of_nonpos (R : Type*) [CommRing R] (q : ℤ → R)
    {E : ℤ} (hE : E ≤ 0) : alphaTwisted R q E = alphaTwistedLit R q E := by
  refine fermEnd_ext_basis fun S ↦ ?_
  rw [fockBasis_def, fermBasis_def, alphaTwisted, alphaTwistedLit, alphaTwistedOn, alphaTwistedOn,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp_rw [bosonContentInterval_eq_lit_of_nonpos _ hE]
/-- For `E ≥ 0`, `alphaTwistedLit` collapses to the unweighted (`q ≡ 1`) operator. -/
theorem alphaTwistedLit_eq_alphaTwisted_one_of_nonneg (R : Type*) [CommRing R] (q : ℤ → R)
    {E : ℤ} (hE : 0 ≤ E) : alphaTwistedLit R q E = alphaTwisted R (fun _ ↦ 1) E := by
  refine fermEnd_ext_basis fun S ↦ ?_
  rw [fockBasis_def, fermBasis_def, alphaTwistedLit, alphaTwisted, alphaTwistedOn, alphaTwistedOn,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp_rw [bosonContentIntervalLit_eq_empty_of_nonneg _ hE, Finset.prod_empty,
    Finset.prod_const_one]

/-! ### 6. Proposition 5.4: Murnaghan–Nakayama Rule and Fock Hook-to-Strip -/

/-- Content set of a rim-hook strip `μ.cells \ ν.cells` expressed via `bosonContentInterval`
of the Maya hop `rimHookMayaHopEquiv`. -/
theorem contentSet_sdiff_eq_bosonContentInterval {μ ν : YoungDiagram} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (h : μ.IsRimHook ν) (hcard : μ.card = ν.card + ℓ) :
    contentSet (μ.cells \ ν.cells) =
      bosonContentInterval (rimHookMayaHopEquiv ν hℓ ⟨μ, h, hcard⟩).1 (-(ℓ : ℤ)) := by
  let x := YoungDiagram.rimHookTopLeftCell h; have hx : x.1 ∈ μ := x.2
  have hrem : μ.removeRimHook x.1 = ν := YoungDiagram.removeRimHook_rimHookTopLeftCell h
  rw [show μ.cells \ ν.cells = μ.rimHookCells x.1 by
      rw [YoungDiagram.rimHookCells_def, ite_eq_left hx, hrem],
    contentSet_rimHookCells hx, bosonContentInterval_neg_nat]
  have hrows := rimHookRows_eq_Icc_min_max h
  set a := (μ.rimHookRows ν).min' h.rimHookRows_nonempty
  set b := (μ.rimHookRows ν).max' h.rimHookRows_nonempty
  have hx_coe : x.1 = (a, ν.rowLen b) := YoungDiagram.rimHookTopLeftCell_coe h
  have hcol_eq : μ.colLen (ν.rowLen b) - 1 = b := by
    have hrr := YoungDiagram.rimHookRows_removeRimHook hx
    rw [hrem, hrows, hx_coe] at hrr; dsimp only at hrr
    have hab : a ≤ b := h.le_of_rimHookRows_eq_Icc hrows
    have hx_col : a < μ.colLen (ν.rowLen b) := YoungDiagram.mem_iff_lt_colLen.mp (hx_coe ▸ hx)
    have h1 := (Finset.mem_Icc.mp (hrr ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)).2
    have h2 := (Finset.mem_Icc.mp (hrr.symm ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2; omega
  have hfoot : cellContent (intFoot μ x.1) = -(rimHookMayaHopEquiv ν hℓ ⟨μ, h, hcard⟩).1 := by
    rw [show intFoot μ x.1 = (b, ν.rowLen b) from by
        change (μ.colLen x.1.2 - 1, x.1.2) = _; rw [hx_coe]; exact Prod.ext hcol_eq rfl,
      cellContent_mk, rimHookMayaHopEquiv_apply_coe ν hℓ ⟨μ, h, hcard⟩]; ring
  have hhl : (μ.hookLength x.1 : ℤ) = (ℓ : ℤ) := by
    have hc := YoungDiagram.card_removeRimHook_add_hookLength hx; rw [hrem] at hc; omega
  have hd := cellContent_intHand_sub_intFoot hx; rw [hfoot, hhl] at hd
  rw [hfoot, show cellContent (intHand μ x.1) =
    -(rimHookMayaHopEquiv ν hℓ ⟨μ, h, hcard⟩).1 + (ℓ : ℤ) - 1 by omega]

private def mayaHopFinsetPos (S : MayaState) (ℓ : ℕ) : Finset ℤ :=
  (Finset.Ico (-(mayaBound S : ℤ)) ((mayaBound S : ℤ) + ℓ)).filter
    fun src ↦ S.occ src = true ∧ S.occ (src - ℓ) = false

private theorem mem_mayaHopFinsetPos_iff (S : MayaState) (ℓ : ℕ) (src : ℤ) :
    src ∈ mayaHopFinsetPos S ℓ ↔ S.occ src = true ∧ S.occ (src - ℓ) = false := by
  simp only [mayaHopFinsetPos, Finset.mem_filter, Finset.mem_Ico, and_iff_right_iff_imp]
  rintro ⟨hsrc, hdst⟩; refine ⟨by_contra fun h ↦ Bool.noConfusion
    (hsrc.symm.trans (occ_eq_false_of_lt_neg_mayaBound S (not_le.mp h))), by_contra fun h ↦
    Bool.noConfusion (hdst.symm.trans (occ_eq_true_of_mayaBound_le S (by omega)))⟩

/-- Murnaghan–Nakayama rule for `α_{-ℓ}^{𝐪}` (`ℓ > 0`): adding a rim hook of size `ℓ` in all
possible ways weighted by `∏_{□ ∈ μ \ ν} q_{c(□)}`. -/
theorem alphaTwisted_neg_partitionKet (R : Type*) [CommRing R] (q : ℤ → R) (ν : YoungDiagram)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    alphaTwisted R q (-(ℓ : ℤ)) (partitionKet R ν) =
      ∑ μ : {μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + ℓ},
        (∏ j ∈ contentSet (μ.1.cells \ ν.cells), q j) • partitionKet R μ.1 := by
  let S := mayaOfYoungDiagram ν
  rw [partitionKet_def, fockBasis_def, fermBasis_def,
    alphaTwisted_single_eq_sum_Ico R q (-(ℓ : ℤ)) S 1 (a := -(mayaBound S : ℤ))
      (b := (mayaBound S : ℤ) + ℓ) le_rfl (by omega) (by omega)]
  have hterm : ∀ n : ℤ, (∏ j ∈ bosonContentInterval n (-(ℓ : ℤ)), q j) •
      absNormalOrder R ((HalfInt.toMayaIdx.symm n).shift (-(-(ℓ : ℤ))))
        (HalfInt.toMayaIdx.symm n) (Finsupp.single S 1) =
      if S.occ n = true ∧ S.occ (n - ℓ) = false then
        (∏ j ∈ bosonContentInterval n (-(ℓ : ℤ)), q j) •
          fockBasis R ((S.eraseSite n).insertSite (n - ℓ)) else 0 := fun n ↦ by
    rw [absNormalOrder_single_of_ne R (shift_neg_ne_self (by omega)), HalfInt.toMayaIdx_shift_neg,
      Equiv.apply_symm_apply, ← sub_eq_add_neg]; split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]; change ∑ x ∈ mayaHopFinsetPos S ℓ, _ = _
  rw [← Finset.sum_coe_sort (mayaHopFinsetPos S ℓ)]
  let e := (rimHookMayaHopEquiv ν hℓ).trans
    (Equiv.subtypeEquivRight fun src ↦ (mem_mayaHopFinsetPos_iff S ℓ src).symm)
  refine Fintype.sum_equiv e.symm _ _ fun s ↦ ?_
  have hsrc : (rimHookMayaHopEquiv ν hℓ (e.symm s)).1 = s.1 :=
    congrArg Subtype.val (e.apply_symm_apply s)
  have hm := mayaOfYoungDiagram_rimHookMayaHopEquiv ν hℓ (e.symm s)
  rw [hsrc] at hm; dsimp only [S] at hm ⊢
  rw [hm.symm, contentSet_sdiff_eq_bosonContentInterval hℓ (e.symm s).2.1 (e.symm s).2.2, hsrc,
    partitionKet_def]

private theorem alphaTwisted_preserves_chargeZeroSubmodule (R : Type*) [CommRing R] (q : ℤ → R)
    (E : ℤ) {v : FermionFock R} (hv : v ∈ chargeZeroSubmodule R) :
    alphaTwisted R q E v ∈ chargeZeroSubmodule R := by
  refine Submodule.span_induction (fun _ ⟨μ, h⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) hv
  subst h; let S := mayaOfYoungDiagram μ; have hS0 : S.charge = 0 := mayaOfYoungDiagram_charge μ
  rw [partitionKet_def, fockBasis_def, fermBasis_def,
    alphaTwisted_single_eq_sum_Ico R q E S 1 (a := -(mayaBound S : ℤ))
      (b := max (mayaBound S : ℤ) ((mayaBound S : ℤ) - E)) le_rfl (le_max_left _ _)
      (by have := le_max_right (mayaBound S : ℤ) ((mayaBound S : ℤ) - E); omega)]
  refine Submodule.sum_mem _ fun n _ ↦ (mem_chargeZeroSubmodule_iff R _).mpr fun U hU ↦ ?_
  by_cases hE : E = 0
  · subst hE; rw [neg_zero, HalfInt.shift_zero, absNormalOrder_single_self] at hU
    split_ifs at hU with hcond
    · rw [smul_smul, ← single_eq_smul_fockBasis] at hU
      rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hU)]
    · simp at hU
  · rw [absNormalOrder_single_of_ne R (shift_neg_ne_self hE), HalfInt.toMayaIdx_shift_neg,
      Equiv.apply_symm_apply] at hU
    split_ifs at hU with hcond
    · rw [smul_smul, ← single_eq_smul_fockBasis] at hU
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hU), MayaState.charge_insertSite,
        MayaState.occ_eraseSite_of_ne S (by omega : n + E ≠ n),
        ite_eq_right (fun h ↦ Bool.noConfusion (hcond.2.symm.trans h)),
        MayaState.charge_eraseSite, ite_eq_left hcond.1]; omega
    · simp at hU

private theorem hop_state_symm_iff {n m : ℤ} (hnm : n ≠ m) (S₁ S₂ : MayaState) :
    (S₂.occ n = true ∧ S₂.occ m = false ∧ (S₂.eraseSite n).insertSite m = S₁) ↔
      (S₁.occ m = true ∧ S₁.occ n = false ∧ (S₁.eraseSite m).insertSite n = S₂) := by
  have fwd : ∀ {a b : ℤ} (hab : a ≠ b) (A B : MayaState),
      (B.occ a = true ∧ B.occ b = false ∧ (B.eraseSite a).insertSite b = A) →
        (A.occ b = true ∧ A.occ a = false ∧ (A.eraseSite b).insertSite a = B) := by
    rintro a b hab _ B ⟨h1, h2, rfl⟩
    refine ⟨MayaState.occ_insertSite_self _ _,
      by rw [MayaState.occ_insertSite_of_ne _ hab, MayaState.occ_eraseSite_self], ?_⟩
    rw [MayaState.eraseSite_insertSite_of_occ_eq_false _
        (by rw [MayaState.occ_eraseSite_of_ne _ hab.symm]; exact h2),
      MayaState.insertSite_eraseSite_of_occ B h1]
  exact ⟨fwd hnm S₁ S₂, fwd hnm.symm S₂ S₁⟩

private theorem absNormalOrder_shift_coeff (R : Type*) [CommRing R] (E n : ℤ)
    (S₁ S₂ : MayaState) :
    (absNormalOrder R ((HalfInt.toMayaIdx.symm n).shift (-E)) (HalfInt.toMayaIdx.symm n)
      (Finsupp.single S₂ 1)) S₁ =
    (absNormalOrder R ((HalfInt.toMayaIdx.symm (n + E)).shift (-(-E)))
      (HalfInt.toMayaIdx.symm (n + E)) (Finsupp.single S₁ 1)) S₂ := by
  by_cases hE : E = 0
  · subst hE; simp only [neg_zero, add_zero, HalfInt.shift_zero, absNormalOrder_single_self]
    by_cases hS : S₂ = S₁; · subst hS; rfl
    · split_ifs <;> simp [fockBasis_apply, hS, Ne.symm hS]
  · rw [absNormalOrder_single_of_ne R (shift_neg_ne_self hE),
      absNormalOrder_single_of_ne R (shift_neg_ne_self (neg_ne_zero.mpr hE)),
      HalfInt.toMayaIdx_shift_neg, HalfInt.toMayaIdx_shift_neg, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, ← sub_eq_add_neg, add_sub_cancel_right]
    have hiff := hop_state_symm_iff (by omega : n ≠ n + E) S₁ S₂
    by_cases hc1 : S₂.occ n = true ∧ S₂.occ (n + E) = false <;>
      by_cases hc2 : S₁.occ (n + E) = true ∧ S₁.occ n = false
    · rw [ite_eq_left hc1, ite_eq_left hc2, one_smul, one_smul, fockBasis_apply, fockBasis_apply]
      by_cases heq : (S₂.eraseSite n).insertSite (n + E) = S₁
      · rw [ite_eq_left heq, ite_eq_left (hiff.mp ⟨hc1.1, hc1.2, heq⟩).2.2]
      · rw [ite_eq_right heq, ite_eq_right fun h ↦ heq (hiff.mpr ⟨hc2.1, hc2.2, h⟩).2.2]
    · rw [ite_eq_left hc1, ite_eq_right hc2, one_smul, fockBasis_apply, Finsupp.zero_apply]
      exact ite_eq_right fun h ↦ hc2 ⟨(hiff.mp ⟨hc1.1, hc1.2, h⟩).1,
        (hiff.mp ⟨hc1.1, hc1.2, h⟩).2.1⟩
    · rw [ite_eq_right hc1, ite_eq_left hc2, one_smul, fockBasis_apply, Finsupp.zero_apply]
      exact (ite_eq_right fun h ↦ hc1 ⟨(hiff.mpr ⟨hc2.1, hc2.2, h⟩).1,
        (hiff.mpr ⟨hc2.1, hc2.2, h⟩).2.1⟩).symm
    · rw [ite_eq_right hc1, ite_eq_right hc2, Finsupp.zero_apply, Finsupp.zero_apply]

private theorem fockBraKet_alphaTwisted_symm (R : Type*) [CommRing R] (q : ℤ → R) (E : ℤ)
    (S₁ S₂ : MayaState) :
    fockBraKet R S₁ S₂ (alphaTwisted R q E) = fockBraKet R S₂ S₁ (alphaTwisted R q (-E)) := by
  let B : ℤ := max (mayaBound S₁) (mayaBound S₂) + E.natAbs + 1
  rw [fockBraKet_def, fockBasis_def, fermBasis_def,
    alphaTwisted_single_eq_sum_Ico R q E S₂ 1 (a := -B) (b := B)
      (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega),
    fockBraKet_def, fockBasis_def, fermBasis_def,
    alphaTwisted_single_eq_sum_Ico R q (-E) S₁ 1 (a := -B - E.natAbs) (b := B + E.natAbs)
      (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)]
  simp_rw [finset_sum_fock_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n + E)
    (fun n hn _ ↦ by rw [Finset.mem_Ico] at hn ⊢; omega) (fun _ _ _ _ _ _ h ↦ by omega) ?_
    (fun n _ _ ↦ by rw [bosonContentInterval_symm n E, absNormalOrder_shift_coeff R E n S₁ S₂])
  intro m hm hm0; rw [Finset.mem_Ico] at hm
  have hin : m - E ∈ Finset.Ico (-B) B := by
    rw [Finset.mem_Ico]; by_contra hnot
    rw [absNormalOrder_shift_single_eq_zero_of_outside R S₁ (-E) m 1
      (by dsimp [B] at hm hnot; omega), Finsupp.zero_apply, mul_zero] at hm0; exact hm0 rfl
  refine ⟨m - E, hin, fun h0 ↦ hm0 ?_, sub_add_cancel m E⟩
  have hstep := absNormalOrder_shift_coeff R E (m - E) S₁ S₂
  have hbci := bosonContentInterval_symm (m - E) E
  rw [sub_add_cancel] at hstep hbci; rwa [hbci, hstep] at h0

/-- Scoped `Fintype` instance on rim-hook subdiagrams `ν` of `μ` of fixed size difference `ℓ`. -/
noncomputable scoped instance instFintypeRimHookSub (μ : YoungDiagram) (ℓ : ℕ) :
    Fintype {ν : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + ℓ} :=
  @Fintype.ofFinite _ (Finite.of_injective (β := μ.cells)
    (fun ν ↦ YoungDiagram.rimHookTopLeftCell ν.2.1) (fun ν₁ ν₂ h ↦ Subtype.ext
      ((YoungDiagram.removeRimHook_rimHookTopLeftCell ν₁.2.1).symm.trans ((congrArg
        (fun c : μ.cells ↦ μ.removeRimHook c.1) h).trans
        (YoungDiagram.removeRimHook_rimHookTopLeftCell ν₂.2.1)))))

/-- Murnaghan–Nakayama rule for `α_ℓ^{𝐪}` (`ℓ > 0`): removing a rim hook of size `ℓ` in all
possible ways weighted by `∏_{□ ∈ μ \ ν} q_{c(□)}`. -/
theorem alphaTwisted_pos_partitionKet (R : Type*) [CommRing R] (q : ℤ → R) (μ : YoungDiagram)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    alphaTwisted R q (ℓ : ℤ) (partitionKet R μ) =
      ∑ ν : {ν : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + ℓ},
        (∏ j ∈ contentSet (μ.cells \ ν.1.cells), q j) • partitionKet R ν.1 := by
  classical
  ext S₁; by_cases hS₁ : S₁.charge = 0
  · obtain ⟨ν₀, hν₀⟩ := youngDiagramEquivChargeZeroMaya.surjective ⟨S₁, hS₁⟩
    rw [← show mayaOfYoungDiagram ν₀ = S₁ from congrArg Subtype.val hν₀]
    have hsymm := fockBraKet_alphaTwisted_symm R q (ℓ : ℤ) (mayaOfYoungDiagram ν₀)
      (mayaOfYoungDiagram μ)
    rw [fockBraKet_def, ← partitionKet_def, fockBraKet_def, ← partitionKet_def,
      alphaTwisted_neg_partitionKet R q ν₀ hℓ, finset_sum_fock_apply] at hsymm
    rw [hsymm, finset_sum_fock_apply]
    simp only [Finsupp.smul_apply, partitionKet_def, fockBasis_apply,
      mayaOfYoungDiagram_injective.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hrim : μ.IsRimHook ν₀ ∧ μ.card = ν₀.card + ℓ
    · rw [Finset.sum_eq_single ⟨μ, hrim⟩ (fun _ _ ha ↦ ite_eq_right fun h ↦ ha (Subtype.ext h))
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot), Finset.sum_eq_single ⟨ν₀, hrim⟩
        (fun _ _ ha ↦ ite_eq_right fun h ↦ ha (Subtype.ext h))
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]; simp
    · exact (Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun (h : a.1 = μ) ↦ hrim (h ▸ a.2)).trans
        (Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun (h : a.1 = ν₀) ↦ hrim (h ▸ a.2)).symm
  · have hmem := alphaTwisted_preserves_chargeZeroSubmodule R q (ℓ : ℤ)
      (partitionKet_mem_chargeZeroSubmodule R μ)
    rw [show (alphaTwisted R q (ℓ : ℤ) (partitionKet R μ)) S₁ = 0 from by_contra fun hne ↦
      hS₁ ((mem_chargeZeroSubmodule_iff R _).mp hmem S₁ (Finsupp.mem_support_iff.mpr hne)),
      finset_sum_fock_apply]
    exact (Finset.sum_eq_zero fun ν _ ↦ by
      rw [Finsupp.smul_apply, partitionKet_def, fockBasis_apply, ite_eq_right
        (fun h : mayaOfYoungDiagram ν.1 = S₁ ↦ hS₁ (h ▸ mayaOfYoungDiagram_charge ν.1)),
        smul_zero]).symm

private def RimHookPair (d ℓ : ℕ) : Type :=
  Σ ν : YoungDiagramOfSize (d - ℓ), {μ : YoungDiagram // μ.IsRimHook ν.1 ∧ μ.card = ν.1.card + ℓ}
private noncomputable instance instFintypeRimHookPair (d ℓ : ℕ) : Fintype (RimHookPair d ℓ) :=
  Sigma.instFintype
private noncomputable def rimHookPairEquivInternalHookPair {d ℓ : ℕ} (hℓd : ℓ ≤ d) :
    RimHookPair d ℓ ≃ InternalHookPair (d : ℤ) (ℓ : ℤ) where
  toFun ξ := let x := YoungDiagram.rimHookTopLeftCell ξ.2.2.1; ⟨(ξ.2.1, x.1), by
    have hc := YoungDiagram.card_removeRimHook_add_hookLength x.2
    rw [YoungDiagram.removeRimHook_rimHookTopLeftCell ξ.2.2.1] at hc
    have := ξ.1.2; have := ξ.2.2.2; dsimp only; exact ⟨by omega, x.2, by omega⟩⟩
  invFun p := let ν : YoungDiagram := p.1.1.removeRimHook p.1.2
    have hc := YoungDiagram.card_removeRimHook_add_hookLength p.2.2.1
    have := p.2.1; have := p.2.2.2
    ⟨⟨ν, by dsimp [ν]; omega⟩,
      ⟨p.1.1, YoungDiagram.isRimHook_removeRimHook p.2.2.1, by dsimp [ν]; omega⟩⟩
  left_inv ξ := by
    rcases ξ with ⟨⟨ν, hν⟩, ⟨μ, hrim, hcard⟩⟩
    have hrem : μ.removeRimHook (YoungDiagram.rimHookTopLeftCell hrim).1 = ν :=
      YoungDiagram.removeRimHook_rimHookTopLeftCell hrim
    refine Sigma.ext (Subtype.ext hrem) ((Subtype.heq_iff_coe_eq fun x ↦ ?_).mpr rfl)
    change (x.IsRimHook (μ.removeRimHook (YoungDiagram.rimHookTopLeftCell hrim).1) ∧
        x.card = (μ.removeRimHook (YoungDiagram.rimHookTopLeftCell hrim).1).card + ℓ) ↔
      (x.IsRimHook ν ∧ x.card = ν.card + ℓ); rw [hrem]
  right_inv := fun ⟨⟨_, _⟩, hp⟩ ↦
    Subtype.ext (Prod.ext rfl (YoungDiagram.rimHookTopLeftCell_removeRimHook hp.2.1))
private theorem rimHookPairEquivInternalHookPair_contentSet {d ℓ : ℕ} (hℓd : ℓ ≤ d)
    (ξ : RimHookPair d ℓ) :
    contentSet (boxHook (rimHookPairEquivInternalHookPair hℓd ξ).1.1
      (rimHookPairEquivInternalHookPair hℓd ξ).1.2) = contentSet (ξ.2.1.cells \ ξ.1.1.cells) := by
  let x := YoungDiagram.rimHookTopLeftCell ξ.2.2.1; have hx : x.1 ∈ ξ.2.1 := x.2
  change contentSet (boxHook ξ.2.1 x.1) = _
  rw [boxHook_of_mem hx, ← contentSet_rimHookCells_eq_internalHook hx,
    YoungDiagram.rimHookCells_def, ite_eq_left hx,
    YoungDiagram.removeRimHook_rimHookTopLeftCell ξ.2.2.1]
private def externalHookPairSubEquiv {d ℓ : ℕ} (hℓd : ℓ ≤ d) :
    ExternalHookPair ((d : ℤ) - (ℓ : ℤ)) (ℓ : ℤ) ≃
      ExternalHookPair ((d - ℓ : ℕ) : ℤ) (ℓ : ℤ) where
  toFun p := ⟨p.1, ⟨by have := p.2.1; omega, p.2.2⟩⟩
  invFun q := ⟨q.1, ⟨by have := q.2.1; omega, q.2.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
private theorem sum_externalHookPair_sub_eq (R : Type*) [CommRing R] (q : ℤ → R) {d ℓ : ℕ}
    (hℓd : ℓ ≤ d) :
    (∑ p : ExternalHookPair ((d : ℤ) - (ℓ : ℤ)) (ℓ : ℤ),
      ∏ j ∈ contentSet (boxHook p.1.1 p.1.2), q j) =
    ∑ p : ExternalHookPair ((d - ℓ : ℕ) : ℤ) (ℓ : ℤ),
      ∏ j ∈ contentSet (boxHook p.1.1 p.1.2), q j :=
  Fintype.sum_equiv (externalHookPairSubEquiv hℓd) _ _ (fun _ ↦ rfl)
private theorem sum_ket_eval_eq_weight {R : Type*} [CommRing R] {m : ℕ} (w : R)
    (η : YoungDiagram) (hη : η.card = m) :
    (∑ x : YoungDiagramOfSize m, (w • partitionKet R η) (mayaOfYoungDiagram x.1)) = w := by
  rw [Finset.sum_eq_single ⟨η, hη⟩ (fun x _ hne ↦ by
      rw [Finsupp.smul_apply, partitionKet_def, fockBasis_apply, ite_eq_right
        (fun h ↦ hne (Subtype.ext (mayaOfYoungDiagram_injective h.symm))), smul_zero])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
    Finsupp.smul_apply, partitionKet_def, fockBasis_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
/-- Bridge from Fock-space matrix elements of `α_ℓ^{𝐪}` (`ℓ > 0`) to `InternalHookPair d ℓ`. -/
theorem sum_fockBraKet_alphaTwisted_pos_eq_sum_internalHookPair (R : Type*) [CommRing R]
    (q : ℤ → R) {d ℓ : ℕ} (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) :
    (∑ lam : YoungDiagramOfSize d, ∑ μ : YoungDiagramOfSize (d - ℓ),
      fockBraKet R (mayaOfYoungDiagram μ.1) (mayaOfYoungDiagram lam.1)
        (alphaTwisted R q (ℓ : ℤ))) =
    ∑ p : InternalHookPair (d : ℤ) (ℓ : ℤ), ∏ j ∈ contentSet (boxHook p.1.1 p.1.2), q j := by
  have hrow : ∀ lam : YoungDiagramOfSize d, (∑ μ : YoungDiagramOfSize (d - ℓ),
      fockBraKet R (mayaOfYoungDiagram μ.1) (mayaOfYoungDiagram lam.1)
        (alphaTwisted R q (ℓ : ℤ))) =
      ∑ ν : {ν : YoungDiagram // lam.1.IsRimHook ν ∧ lam.1.card = ν.card + ℓ},
        ∏ j ∈ contentSet (lam.1.cells \ ν.1.cells), q j := fun lam ↦ by
    conv_lhs => arg 2; ext μ; rw [fockBraKet_def, ← partitionKet_def,
      alphaTwisted_pos_partitionKet R q lam.1 hℓ, finset_sum_fock_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ ↦
      sum_ket_eval_eq_weight _ ν.1 (by have := lam.2; have := ν.2.2; omega)
  let eFlip : (Σ lam : YoungDiagramOfSize d,
      {ν : YoungDiagram // lam.1.IsRimHook ν ∧ lam.1.card = ν.card + ℓ}) ≃ RimHookPair d ℓ :=
    { toFun := fun p ↦ ⟨⟨p.2.1, by have := p.1.2; have := p.2.2.2; omega⟩,
        ⟨p.1.1, p.2.2.1, by have := p.1.2; have := p.2.2.2; omega⟩⟩
      invFun := fun ξ ↦ ⟨⟨ξ.2.1, by have := ξ.1.2; have := ξ.2.2.2; omega⟩,
        ⟨ξ.1.1, ξ.2.2.1, ξ.2.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  calc
    _ = ∑ ξ : RimHookPair d ℓ, ∏ j ∈ contentSet (ξ.2.1.cells \ ξ.1.1.cells), q j :=
        (Finset.sum_congr rfl fun lam _ ↦ hrow lam).trans
          ((Fintype.sum_sigma (f := fun p : Σ lam : YoungDiagramOfSize d,
            {ν : YoungDiagram // lam.1.IsRimHook ν ∧ lam.1.card = ν.card + ℓ} ↦
            ∏ j ∈ contentSet (p.1.1.cells \ p.2.1.cells), q j)).symm.trans
            (Fintype.sum_equiv eFlip _ _ fun _ ↦ rfl))
    _ = ∑ p : InternalHookPair (d : ℤ) (ℓ : ℤ), ∏ j ∈ contentSet (boxHook p.1.1 p.1.2), q j :=
        Fintype.sum_equiv (rimHookPairEquivInternalHookPair hℓd) _ _
          fun ξ ↦ congrArg (fun s ↦ ∏ j ∈ s, q j)
            (rimHookPairEquivInternalHookPair_contentSet hℓd ξ).symm
/-- Bridge from Fock-space matrix elements of `α_{-ℓ}^{𝐪}` (`ℓ > 0`) to
`ExternalHookPair (d - ℓ) ℓ`. -/
theorem sum_fockBraKet_alphaTwisted_neg_eq_sum_externalHookPair (R : Type*) [CommRing R]
    (q : ℤ → R) {d ℓ : ℕ} (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) :
    (∑ lam : YoungDiagramOfSize d, ∑ μ : YoungDiagramOfSize (d - ℓ),
      fockBraKet R (mayaOfYoungDiagram lam.1) (mayaOfYoungDiagram μ.1)
        (alphaTwisted R q (-(ℓ : ℤ)))) =
    ∑ p : ExternalHookPair ((d - ℓ : ℕ) : ℤ) (ℓ : ℤ),
      ∏ j ∈ contentSet (boxHook p.1.1 p.1.2), q j := by
  have hrow : ∀ μ : YoungDiagramOfSize (d - ℓ), (∑ lam : YoungDiagramOfSize d,
      fockBraKet R (mayaOfYoungDiagram lam.1) (mayaOfYoungDiagram μ.1)
        (alphaTwisted R q (-(ℓ : ℤ)))) =
      ∑ lam : {lam : YoungDiagram // lam.IsRimHook μ.1 ∧ lam.card = μ.1.card + ℓ},
        ∏ j ∈ contentSet (lam.1.cells \ μ.1.cells), q j := fun μ ↦ by
    conv_lhs => arg 2; ext lam; rw [fockBraKet_def, ← partitionKet_def,
      alphaTwisted_neg_partitionKet R q μ.1 hℓ, finset_sum_fock_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun lam _ ↦
      sum_ket_eval_eq_weight _ lam.1 (by have := μ.2; have := lam.2.2; omega)
  rw [Finset.sum_comm]
  let e := (rimHookPairEquivInternalHookPair hℓd).trans
    (hookToStripEquiv (Int.natCast_pos.mpr hℓ) (Int.ofNat_le.mpr hℓd))
  calc
    _ = ∑ p : ExternalHookPair ((d : ℤ) - (ℓ : ℤ)) (ℓ : ℤ),
          ∏ j ∈ contentSet (boxHook p.1.1 p.1.2), q j :=
        (Finset.sum_congr rfl fun μ _ ↦ hrow μ).trans
          ((Fintype.sum_sigma (f := fun ξ : RimHookPair d ℓ ↦
            ∏ j ∈ contentSet (ξ.2.1.cells \ ξ.1.1.cells), q j)).symm.trans
            (Fintype.sum_equiv e _ _ fun ξ ↦ by
              have hcont := hookToStripEquiv_contentSet (Int.natCast_pos.mpr hℓ)
                (Int.ofNat_le.mpr hℓd) (rimHookPairEquivInternalHookPair hℓd ξ)
              rw [rimHookPairEquivInternalHookPair_contentSet hℓd ξ] at hcont
              exact congrArg (fun s ↦ ∏ j ∈ s, q j) hcont.symm))
    _ = _ := sum_externalHookPair_sub_eq R q hℓd
/-- **Proposition 5.4 (`main.tex:1243-1259`)**: for `0 < ℓ ≤ d`, the total matrix element of
`α_ℓ^{𝐪}` from `𝒫_d` to `𝒫_{d - ℓ}` equals the total matrix element of `α_{-ℓ}^{𝐪}` from
`𝒫_{d - ℓ}` to `𝒫_d`. -/
theorem prop_fock_hook_strip (R : Type*) [CommRing R] (q : ℤ → R) {d ℓ : ℕ} (hℓ : 0 < ℓ)
    (hℓd : ℓ ≤ d) :
    (∑ lam : YoungDiagramOfSize d, ∑ μ : YoungDiagramOfSize (d - ℓ),
      fockBraKet R (mayaOfYoungDiagram μ.1) (mayaOfYoungDiagram lam.1)
        (alphaTwisted R q (ℓ : ℤ))) =
    (∑ lam : YoungDiagramOfSize d, ∑ μ : YoungDiagramOfSize (d - ℓ),
      fockBraKet R (mayaOfYoungDiagram lam.1) (mayaOfYoungDiagram μ.1)
        (alphaTwisted R q (-(ℓ : ℤ)))) := by
  rw [sum_fockBraKet_alphaTwisted_pos_eq_sum_internalHookPair R q hℓ hℓd,
    sum_fockBraKet_alphaTwisted_neg_eq_sum_externalHookPair R q hℓ hℓd,
    ← sum_externalHookPair_sub_eq R q hℓd]
  exact Fintype.sum_equiv (hookToStripEquiv (Int.natCast_pos.mpr hℓ) (Int.ofNat_le.mpr hℓd))
    _ _ fun p ↦ congrArg (fun s ↦ ∏ j ∈ s, q j)
      (hookToStripEquiv_contentSet (Int.natCast_pos.mpr hℓ) (Int.ofNat_le.mpr hℓd) p).symm
/-- Counterexample showing that `alphaTwistedLit` violates Proposition 5.4 at `d = ℓ = 1` over
`MvPolynomial ℤ ℤ`: `∑ ⟨μ | α_1^{lit} | λ⟩ = 1 ≠ X_0 = ∑ ⟨λ | α_{-1}^{lit} | μ⟩`. -/
theorem alphaTwistedLit_prop54_counterexample :
    (∑ lam : YoungDiagramOfSize 1, ∑ μ : YoungDiagramOfSize 0,
      fockBraKet (MvPolynomial ℤ ℤ) (mayaOfYoungDiagram μ.1) (mayaOfYoungDiagram lam.1)
        (alphaTwistedLit (MvPolynomial ℤ ℤ) MvPolynomial.X 1)) = 1 ∧
    (∑ lam : YoungDiagramOfSize 1, ∑ μ : YoungDiagramOfSize 0,
      fockBraKet (MvPolynomial ℤ ℤ) (mayaOfYoungDiagram lam.1) (mayaOfYoungDiagram μ.1)
        (alphaTwistedLit (MvPolynomial ℤ ℤ) MvPolynomial.X (-1))) = MvPolynomial.X 0 ∧
    (1 : MvPolynomial ℤ ℤ) ≠ MvPolynomial.X 0 := by
  refine ⟨?_, ?_, fun h10 ↦ by
    have hev := congrArg (MvPolynomial.eval (fun _ : ℤ ↦ (0 : ℤ))) h10; simp at hev⟩
  · rw [alphaTwistedLit_eq_alphaTwisted_one_of_nonneg _ _ (by omega),
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      sum_fockBraKet_alphaTwisted_pos_eq_sum_internalHookPair (MvPolynomial ℤ ℤ) (fun _ ↦ 1)
        (d := 1) (ℓ := 1) (by omega) le_rfl]
    simp_rw [Finset.prod_const_one]; let e := internalHookPairDiagEquivNat 1 (by omega)
    rw [show (Finset.univ : Finset (InternalHookPair (1 : ℤ) (1 : ℤ))) = {e.symm ⟨(0, 0), rfl⟩} by
      ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; apply e.injective
      rw [Equiv.apply_symm_apply]; ext1; have := (e p).2; dsimp
      exact Prod.ext (by omega) (by omega), Finset.sum_singleton]
  · rw [← alphaTwisted_eq_alphaTwistedLit_of_nonpos _ _ (by omega),
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl,
      sum_fockBraKet_alphaTwisted_neg_eq_sum_externalHookPair (MvPolynomial ℤ ℤ) MvPolynomial.X
        (d := 1) (ℓ := 1) (by omega) le_rfl]
    let e := externalHookPairZeroEquiv 1; let q₀ : ExternalHookPair 0 1 := e.symm ⟨(0, 0), rfl⟩
    rw [show (Finset.univ : Finset (ExternalHookPair 0 1)) = {q₀} by
      ext q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; apply e.injective
      rw [Equiv.apply_symm_apply]; ext1; have := (e q).2; dsimp
      exact Prod.ext (by omega) (by omega), Finset.sum_singleton,
      show contentSet (boxHook q₀.1.1 q₀.1.2) = {0} by
        change contentSet (boxHook (⊥ : YoungDiagram) (0, 0)) = {0}
        rw [boxHook_of_notMem (YoungDiagram.notMem_bot _),
          contentSet_externalHook (YoungDiagram.notMem_bot _)]
        change Finset.Icc (cellContent (0, (⊥ : YoungDiagram).rowLen 0))
          (cellContent ((⊥ : YoungDiagram).colLen 0, 0)) = {0}
        rw [YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot, cellContent_mk, Finset.Icc_self]
        decide, Finset.prod_singleton]
/-- Explicit `d = 2, ℓ = 2` verification of Proposition 5.4: both sides equal
`q 0 * q 1 + q (-1) * q 0`. -/
theorem example_fock_hook_strip_d2_l2 (R : Type*) [CommRing R] (q : ℤ → R) :
    (∑ lam : YoungDiagramOfSize 2, ∑ μ : YoungDiagramOfSize 0,
      fockBraKet R (mayaOfYoungDiagram μ.1) (mayaOfYoungDiagram lam.1) (alphaTwisted R q 2)) =
      q 0 * q 1 + q (-1) * q 0 ∧
    (∑ lam : YoungDiagramOfSize 2, ∑ μ : YoungDiagramOfSize 0,
      fockBraKet R (mayaOfYoungDiagram lam.1) (mayaOfYoungDiagram μ.1) (alphaTwisted R q (-2))) =
      q 0 * q 1 + q (-1) * q 0 := by
  have hLHS :
      (∑ lam : YoungDiagramOfSize 2, ∑ μ : YoungDiagramOfSize 0,
        fockBraKet R (mayaOfYoungDiagram μ.1) (mayaOfYoungDiagram lam.1) (alphaTwisted R q 2)) =
      q 0 * q 1 + q (-1) * q 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      sum_fockBraKet_alphaTwisted_pos_eq_sum_internalHookPair R q (d := 2) (ℓ := 2) (by omega)
        le_rfl]
    let e := internalHookPairDiagEquivNat 2 (by omega)
    let p₁ : InternalHookPair (2 : ℤ) (2 : ℤ) := e.symm ⟨(0, 1), rfl⟩
    let p₂ : InternalHookPair (2 : ℤ) (2 : ℤ) := e.symm ⟨(1, 0), rfl⟩
    have hp12 : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg (fun p : InternalHookPair (2 : ℤ) (2 : ℤ) ↦ (e p).1.1) h
      simp [p₁, p₂] at this
    rw [show (Finset.univ : Finset (InternalHookPair (2 : ℤ) (2 : ℤ))) = {p₁, p₂} by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := (e p).2
      rcases eq_or_ne (e p).1.1 0 with h0 | h0
      · exact Or.inl (e.injective (Subtype.ext ((Prod.ext h0 (by omega) : (e p).1 = (0, 1)).trans
          (congrArg Subtype.val (e.apply_symm_apply ⟨(0, 1), rfl⟩)).symm)))
      · exact Or.inr (e.injective (Subtype.ext
          ((Prod.ext (by omega) (by omega) : (e p).1 = (1, 0)).trans
            (congrArg Subtype.val (e.apply_symm_apply ⟨(1, 0), rfl⟩)).symm))),
      Finset.sum_insert (by simp [hp12]), Finset.sum_singleton]
    have hc1 : contentSet (boxHook p₁.1.1 p₁.1.2) = {0, 1} := by
      have hd1 := internalHookPairDiagEquiv_symm_diagram (by omega : (0 : ℤ) < 2) ⟨(0, 1), rfl⟩
      have hc1' := internalHookPairDiagEquiv_symm_cell (by omega : (0 : ℤ) < 2) ⟨(0, 1), rfl⟩
      rw [boxHook_of_mem p₁.2.2.1]; change contentSet (internalHook p₁.1.1 p₁.1.2) = {0, 1}
      rw [show p₁.1.1 = lShape 1 0 from hd1, show p₁.1.2 = (0, 0) from hc1',
        contentSet_internalHook_lShape]; decide
    have hc2 : contentSet (boxHook p₂.1.1 p₂.1.2) = {-1, 0} := by
      have hd2 := internalHookPairDiagEquiv_symm_diagram (by omega : (0 : ℤ) < 2) ⟨(1, 0), rfl⟩
      have hc2' := internalHookPairDiagEquiv_symm_cell (by omega : (0 : ℤ) < 2) ⟨(1, 0), rfl⟩
      rw [boxHook_of_mem p₂.2.2.1]; change contentSet (internalHook p₂.1.1 p₂.1.2) = {-1, 0}
      rw [show p₂.1.1 = lShape 0 1 from hd2, show p₂.1.2 = (0, 0) from hc2',
        contentSet_internalHook_lShape]; decide
    rw [hc1, hc2, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  exact ⟨hLHS, (prop_fock_hook_strip R q (by omega : 0 < 2) le_rfl).symm.trans hLHS⟩

end Papers.arxiv_2603_29435
