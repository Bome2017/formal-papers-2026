module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "A new lower bound for the
   kissing number in 19 dimensions", arXiv:2603.10425, https://arxiv.org/abs/2603.10425.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2603_10425.LowWeightWords

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Quotient Structure of `K / M` and Four-Coset Partition of `D / K`

Establishes coordinate extraction for the twelve displayed generators of `ambientCodeD`, computes
the dimensions and cardinalities of `subcodeM` (`dim M = 6`, `|M| = 64`) and `subcodeK`
(`dim K = 10`, `|K| = 1024`), proves `S ∩ M = ∅`, constructs the linear isomorphism
`K / M ≃ₗ[ZMod 2] F₂⁴` and basis `[s₁], [s₂], [s₃], [s₄]`, characterizes the `M`-cosets meeting
`lowWeightSet` via the five-element connection set `Σ = {e₁, e₂, e₃, e₄, e₁ + e₂ + e₃ + e₄}`, and
proves that `ambientCodeD` partitions into the four disjoint `K`-cosets
`K, K + r₁, K + r₂, K + r₁ + r₂` (`dim(D / K) = 2`, `|D / K| = 4`).

## Main declarations

- `head12`, `coordCoeff`, `coordCoeff_vecMul_genMatG`, `coordCoeff_vecMul_genMatG_self`,
  `mem_ambientCodeD_iff_coordCoeff`: unique generator-coordinate functional on `ambientCodeD`.
- `mem_subcodeM_iff_coordCoeff`, `mem_subcodeK_iff_coordCoeff`, `linearIndependent_mVec`,
  `finrank_subcodeM`, `natCard_subcodeM`, `finrank_subcodeK`, `natCard_subcodeK`,
  `lowWeightSet_disjoint_subcodeM`: coordinate characterizations, dimensions, and disjointness of
  `lowWeightSet` from `subcodeM`.
- `subcodeMInK`, `quotientProj`, `quotientEquivF2Four`, `quotientBasisKM`, `finrank_quotientKM`,
  `natCard_quotientKM`, `sigmaF24`, `coset_meets_lowWeightSet_iff`: quotient `K / M ≃ F₂⁴`, basis
  `[s₁..s₄]`, and characterization of cosets meeting `lowWeightSet`.
- `cosetRepD`, `ambientCodeD_eq_iUnion_cosets`, `pairwise_disjoint_cosets_subcodeK`,
  `subcodeKInD`, `finrank_quotientDK`, `natCard_quotientDK`: four-coset partition and quotient
  dimension of `ambientCodeD` modulo `subcodeK`.

## Source correspondence

- `kissing_v2.tex`: Section 3 (`prop:structure`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_10425

open Matrix TauCeti

/-! ### Generator-coordinate functional on `ambientCodeD` -/

/-- The leading `12 × 12` submatrix of `genMatG`. -/
private def genMatGHead : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦ genMatG i (j.castAdd 7)

private theorem genMatGHead_mul_matT : genMatGHead * matT = 1 := by
  decide

/-- Projection onto the first `12` coordinates of a binary word in `Fin 19 → ZMod 2`. -/
@[expose] def head12 (x : Fin 19 → ZMod 2) : Fin 12 → ZMod 2 :=
  fun i ↦ x (i.castAdd 7)

/-- Evaluation of `head12`. -/
@[simp]
theorem head12_apply (x : Fin 19 → ZMod 2) (i : Fin 12) :
    head12 x i = x (i.castAdd 7) := rfl

/-- Coefficient vector `(head12 x) ᵥ* matT` expressing `x ∈ D` in the twelve rows of `genMatG`. -/
@[expose] def coordCoeff (x : Fin 19 → ZMod 2) : Fin 12 → ZMod 2 :=
  head12 x ᵥ* matT

/-- Definitional unfolding of `coordCoeff`. -/
theorem coordCoeff_def (x : Fin 19 → ZMod 2) : coordCoeff x = head12 x ᵥ* matT := rfl

/-- Extracting generator coefficients from `a ᵥ* genMatG` recovers `a`. -/
@[simp]
theorem coordCoeff_vecMul_genMatG_self (a : Fin 12 → ZMod 2) :
    coordCoeff (a ᵥ* genMatG) = a := by
  have hhead : head12 (a ᵥ* genMatG) = a ᵥ* genMatGHead := by
    ext i
    simp [head12, genMatGHead, Matrix.vecMul, dotProduct]
  rw [coordCoeff, hhead, Matrix.vecMul_vecMul, genMatGHead_mul_matT, Matrix.vecMul_one]

/-- Every codeword `x ∈ ambientCodeD` equals `coordCoeff x ᵥ* genMatG`. -/
theorem coordCoeff_vecMul_genMatG {x : Fin 19 → ZMod 2} (hx : x ∈ ambientCodeD) :
    coordCoeff x ᵥ* genMatG = x := by
  rw [ambientCodeD_def, Matrix.mem_generatedBy_iff] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [coordCoeff_vecMul_genMatG_self]

/-- Membership in `ambientCodeD` is equivalent to `coordCoeff x ᵥ* genMatG = x`. -/
theorem mem_ambientCodeD_iff_coordCoeff {x : Fin 19 → ZMod 2} :
    x ∈ ambientCodeD ↔ coordCoeff x ᵥ* genMatG = x :=
  ⟨coordCoeff_vecMul_genMatG, fun h ↦
    h ▸ ambientCodeD_def ▸ Matrix.mem_generatedBy_iff.mpr ⟨coordCoeff x, rfl⟩⟩

/-- `coordCoeff` packaged as a `ZMod 2`-linear map. -/
private def coordCoeffLin : (Fin 19 → ZMod 2) →ₗ[ZMod 2] (Fin 12 → ZMod 2) where
  toFun := coordCoeff
  map_add' x y := by
    ext i
    simp [coordCoeff, head12, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    fin_cases c
    · change coordCoeff ((0 : ZMod 2) • x) i = ((0 : ZMod 2) • coordCoeff x) i
      simp [coordCoeff, Matrix.vecMul, dotProduct]
    · change coordCoeff ((1 : ZMod 2) • x) i = ((1 : ZMod 2) • coordCoeff x) i
      simp

@[simp]
private theorem coordCoeffLin_apply (x : Fin 19 → ZMod 2) : coordCoeffLin x = coordCoeff x := rfl

@[simp]
private theorem coordCoeff_zero : coordCoeff (0 : Fin 19 → ZMod 2) = 0 :=
  map_zero coordCoeffLin

private theorem coordCoeff_add (u v : Fin 19 → ZMod 2) :
    coordCoeff (u + v) = coordCoeff u + coordCoeff v :=
  map_add coordCoeffLin u v

private theorem coordCoeff_sub (u v : Fin 19 → ZMod 2) :
    coordCoeff (u - v) = coordCoeff u - coordCoeff v :=
  map_sub coordCoeffLin u v

private theorem coordCoeff_smul (c : ZMod 2) (u : Fin 19 → ZMod 2) :
    coordCoeff (c • u) = c • coordCoeff u :=
  map_smul coordCoeffLin c u

private theorem coordCoeff_genMatG (i : Fin 12) :
    coordCoeff (genMatG i) = Pi.single i 1 := by
  have hrow : Pi.single i (1 : ZMod 2) ᵥ* genMatG = genMatG i := by
    rw [Matrix.vecMul_eq_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← hrow, coordCoeff_vecMul_genMatG_self]

private theorem genMatG_mVec (k : Fin 6) : genMatG (k.castAdd 6) = mVec k := by
  fin_cases k <;> rfl

private theorem genMatG_sVec (k : Fin 4) :
    genMatG ((k.addNat 6).castSucc.castSucc) = sVec k := by
  fin_cases k <;> rfl

private theorem genMatG_rVec (k : Fin 2) : genMatG (k.addNat 10) = rVec k := by
  fin_cases k <;> rfl

private theorem coordCoeff_mVec (k : Fin 6) :
    coordCoeff (mVec k) = Pi.single (k.castAdd 6) 1 := by
  rw [← genMatG_mVec, coordCoeff_genMatG]

private theorem coordCoeff_sVec (k : Fin 4) :
    coordCoeff (sVec k) = Pi.single ((k.addNat 6).castSucc.castSucc) 1 := by
  rw [← genMatG_sVec, coordCoeff_genMatG]

/-! ### Subcode characterizations, dimensions, and disjointness of `S` from `M` -/

/-- Coordinate characterization of `subcodeM` inside `ambientCodeD`. -/
theorem mem_subcodeM_iff_coordCoeff {x : Fin 19 → ZMod 2} :
    x ∈ subcodeM ↔ x ∈ ambientCodeD ∧ ∀ i : Fin 12, 6 ≤ i.val → coordCoeff x i = 0 := by
  constructor
  · intro hx
    refine ⟨subcodeM_le_ambientCodeD hx, ?_⟩
    rw [subcodeM_def] at hx
    refine Submodule.span_induction (p := fun y _ ↦ ∀ i : Fin 12, 6 ≤ i.val → coordCoeff y i = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩ i hi
      rw [coordCoeff_mVec]
      have hne : i ≠ k.castAdd 6 := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd] at hv
        omega
      exact Pi.single_eq_of_ne hne 1
    · intro i _
      simp
    · intro u v _ _ hu hv i hi
      rw [coordCoeff_add, Pi.add_apply, hu i hi, hv i hi, add_zero]
    · intro c u _ hu i hi
      rw [coordCoeff_smul, Pi.smul_apply, hu i hi, smul_zero]
  · rintro ⟨hxD, hzero⟩
    rw [← coordCoeff_vecMul_genMatG hxD, Matrix.vecMul_eq_sum]
    refine subcodeM.sum_mem fun i _ ↦ ?_
    by_cases hi : i.val < 6
    · have hi_eq : i = (⟨i.val, hi⟩ : Fin 6).castAdd 6 := Fin.ext rfl
      rw [hi_eq, genMatG_mVec]
      exact subcodeM.smul_mem _ (subcodeM_def ▸ Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
    · rw [hzero i (by omega), zero_smul]
      exact subcodeM.zero_mem

/-- Coordinate characterization of `subcodeK` inside `ambientCodeD`. -/
theorem mem_subcodeK_iff_coordCoeff {x : Fin 19 → ZMod 2} :
    x ∈ subcodeK ↔ x ∈ ambientCodeD ∧ coordCoeff x 10 = 0 ∧ coordCoeff x 11 = 0 := by
  constructor
  · intro hx
    refine ⟨subcodeK_le_ambientCodeD hx, ?_⟩
    rw [subcodeK_eq_sup, subcodeM_def, ← Submodule.span_union] at hx
    refine Submodule.span_induction
      (p := fun y _ ↦ coordCoeff y 10 = 0 ∧ coordCoeff y 11 = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · rw [coordCoeff_mVec]
        refine ⟨Pi.single_eq_of_ne ?_ 1, Pi.single_eq_of_ne ?_ 1⟩ <;>
          (intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd] at hv; omega)
      · rw [coordCoeff_sVec]
        refine ⟨Pi.single_eq_of_ne ?_ 1, Pi.single_eq_of_ne ?_ 1⟩ <;>
          (intro h; have hv := congrArg Fin.val h; simp at hv; omega)
    · simp
    · intro u v _ _ hu hv
      exact ⟨by rw [coordCoeff_add, Pi.add_apply, hu.1, hv.1, add_zero],
        by rw [coordCoeff_add, Pi.add_apply, hu.2, hv.2, add_zero]⟩
    · intro c u _ hu
      exact ⟨by rw [coordCoeff_smul, Pi.smul_apply, hu.1, smul_zero],
        by rw [coordCoeff_smul, Pi.smul_apply, hu.2, smul_zero]⟩
  · rintro ⟨hxD, h10, h11⟩
    rw [← coordCoeff_vecMul_genMatG hxD, Matrix.vecMul_eq_sum]
    refine subcodeK.sum_mem fun i _ ↦ ?_
    by_cases h6 : i.val < 6
    · have hi_eq : i = (⟨i.val, h6⟩ : Fin 6).castAdd 6 := Fin.ext rfl
      rw [hi_eq, genMatG_mVec]
      exact subcodeK.smul_mem _ (mVec_mem_subcodeK ⟨i.val, h6⟩)
    · by_cases h10_lt : i.val < 10
      · have hi_eq : i = ((⟨i.val - 6, by omega⟩ : Fin 4).addNat 6).castSucc.castSucc :=
          Fin.ext (by simp; omega)
        rw [hi_eq, genMatG_sVec]
        exact subcodeK.smul_mem _ (sVec_mem_subcodeK ⟨i.val - 6, by omega⟩)
      · rcases (by omega : i.val = 10 ∨ i.val = 11) with hi10 | hi11
        · have hi : i = 10 := Fin.ext hi10
          rw [hi, h10, zero_smul]
          exact subcodeK.zero_mem
        · have hi : i = 11 := Fin.ext hi11
          rw [hi, h11, zero_smul]
          exact subcodeK.zero_mem

/-- The six generators `m₁, ..., m₆` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_mVec : LinearIndependent (ZMod 2) mVec := by
  have hsub := linearIndependent_genMatG_row.comp (fun k : Fin 6 ↦ k.castAdd 6)
    (@Fin.castAdd_injective 6 6)
  have heq : genMatG.row ∘ (fun k : Fin 6 ↦ k.castAdd 6) = mVec := funext genMatG_mVec
  rwa [heq] at hsub

/-- `subcodeM` has dimension `6` over `ZMod 2`. -/
@[simp]
theorem finrank_subcodeM : Module.finrank (ZMod 2) subcodeM = 6 := by
  rw [subcodeM_def, finrank_span_eq_card linearIndependent_mVec, Fintype.card_fin]

/-- `subcodeM` has `64` codewords. -/
theorem natCard_subcodeM : Nat.card subcodeM = 64 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_subcodeM]
  norm_num [Nat.card_eq_fintype_card]

/-- `subcodeK` has dimension `10` over `ZMod 2`. -/
@[simp]
theorem finrank_subcodeK : Module.finrank (ZMod 2) subcodeK = 10 := by
  let g : Fin 10 → (Fin 19 → ZMod 2) := fun i ↦ genMatG.row (i.castAdd 2)
  have hli : LinearIndependent (ZMod 2) g :=
    linearIndependent_genMatG_row.comp (Fin.castAdd 2) (@Fin.castAdd_injective 10 2)
  have hspan : Submodule.span (ZMod 2) (Set.range g) = subcodeK := by
    rw [subcodeK_eq_sup, subcodeM_def, ← Submodule.span_union]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < 6
      · left
        have hi_eq : (i.castAdd 2 : Fin 12) = (⟨i.val, hi⟩ : Fin 6).castAdd 6 := Fin.ext rfl
        have hg : g i = mVec ⟨i.val, hi⟩ := by
          change genMatG (i.castAdd 2) = _
          rw [hi_eq, genMatG_mVec]
        exact ⟨⟨i.val, hi⟩, hg.symm⟩
      · right
        have hi_eq : (i.castAdd 2 : Fin 12) =
            ((⟨i.val - 6, by omega⟩ : Fin 4).addNat 6).castSucc.castSucc :=
          Fin.ext (by simp; omega)
        have hg : g i = sVec ⟨i.val - 6, by omega⟩ := by
          change genMatG (i.castAdd 2) = _
          rw [hi_eq, genMatG_sVec]
        exact ⟨⟨i.val - 6, by omega⟩, hg.symm⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · refine ⟨k.castAdd 4, ?_⟩
        have hk_eq : ((k.castAdd 4).castAdd 2 : Fin 12) = k.castAdd 6 := Fin.ext rfl
        change genMatG ((k.castAdd 4).castAdd 2) = mVec k
        rw [hk_eq, genMatG_mVec]
      · refine ⟨k.addNat 6, ?_⟩
        have hk_eq : ((k.addNat 6).castAdd 2 : Fin 12) = (k.addNat 6).castSucc.castSucc :=
          Fin.ext rfl
        change genMatG ((k.addNat 6).castAdd 2) = sVec k
        rw [hk_eq, genMatG_sVec]
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- `subcodeK` has `1024` codewords. -/
theorem natCard_subcodeK : Nat.card subcodeK = 1024 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_subcodeK]
  norm_num [Nat.card_eq_fintype_card]

/-- No codeword in `subcodeM` has Hamming weight `3` or `4` (`S ∩ M = ∅`). -/
theorem lowWeightSet_disjoint_subcodeM :
    Disjoint lowWeightSet (subcodeM : Set (Fin 19 → ZMod 2)) := by
  rw [Set.disjoint_left]
  intro x hxS hxM
  rw [lowWeightSet_eq_tableWords, Finset.mem_coe, mem_tableWords_iff] at hxS
  obtain ⟨i, hxi⟩ := hxS
  have hdiff := tableCosetWords_subset_coset i hxi
  have hrep_mem : (if h : i.val < 4 then sVec ⟨i.val, h⟩ else s5Word) ∈ subcodeM := by
    simpa [sub_sub_cancel] using subcodeM.sub_mem hxM hdiff
  obtain ⟨_, h0⟩ := mem_subcodeM_iff_coordCoeff.mp hrep_mem
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceDIte] at h0
    let idx : Fin 12 := (⟨i.val, hi⟩ : Fin 4).addNat 6 |>.castSucc.castSucc
    have h1 : coordCoeff (sVec ⟨i.val, hi⟩) idx = 1 := by
      rw [coordCoeff_sVec]
      simp [idx]
    have h2 : coordCoeff (sVec ⟨i.val, hi⟩) idx = 0 := h0 idx (by simp [idx])
    exact one_ne_zero (h1.symm.trans h2)
  · simp only [hi, ↓reduceDIte] at h0
    have h1 : coordCoeff s5Word 6 = 1 := by
      change coordCoeffLin s5Word 6 = 1
      rw [s5Word_eq_sum]
      simp only [map_add, Pi.add_apply]
      change coordCoeff (sVec 0) 6 + coordCoeff (sVec 1) 6 + coordCoeff (sVec 2) 6 +
        coordCoeff (sVec 3) 6 + coordCoeff (mVec 3) 6 + coordCoeff (mVec 5) 6 = 1
      rw [coordCoeff_sVec, coordCoeff_sVec, coordCoeff_sVec, coordCoeff_sVec,
        coordCoeff_mVec, coordCoeff_mVec]
      decide
    have h2 : coordCoeff s5Word 6 = 0 := h0 6 (by decide)
    exact one_ne_zero (h1.symm.trans h2)

/-! ### Quotient `K / M ≃ F₂⁴`, basis `[s₁..s₄]`, and coset characterization -/

/-- `subcodeM` viewed as a submodule of `subcodeK`. -/
def subcodeMInK : Submodule (ZMod 2) subcodeK :=
  subcodeM.comap subcodeK.subtype

/-- Definitional unfolding of `subcodeMInK`. -/
theorem subcodeMInK_def : subcodeMInK = subcodeM.comap subcodeK.subtype := (rfl)

/-- Membership in `subcodeMInK` coincides with membership of the underlying word in `subcodeM`. -/
@[simp]
theorem mem_subcodeMInK_iff {x : subcodeK} :
    x ∈ subcodeMInK ↔ (x : Fin 19 → ZMod 2) ∈ subcodeM :=
  Iff.rfl

/-- Canonical quotient projection `K →ₗ[ZMod 2] (K ⧸ M)`. -/
def quotientProj : subcodeK →ₗ[ZMod 2] (subcodeK ⧸ subcodeMInK) :=
  subcodeMInK.mkQ

/-- Definitional unfolding of `quotientProj`. -/
theorem quotientProj_def : quotientProj = subcodeMInK.mkQ := (rfl)

/-- `quotientProj` is surjective. -/
theorem quotientProj_surjective : Function.Surjective quotientProj :=
  Submodule.mkQ_surjective subcodeMInK

/-- `quotientProj` sends `x ∈ K` to `0` if and only if `x ∈ M`. -/
@[simp]
theorem quotientProj_eq_zero_iff {x : subcodeK} :
    quotientProj x = 0 ↔ (x : Fin 19 → ZMod 2) ∈ subcodeM := by
  rw [quotientProj_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_subcodeMInK_iff]

/-- Linear map `K →ₗ[ZMod 2] (Fin 4 → ZMod 2)` extracting the `(s₁, ..., s₄)` coordinates. -/
private def projF2Four : subcodeK →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x j := coordCoeffLin (x : Fin 19 → ZMod 2) (j.addNat 6).castSucc.castSucc
  map_add' x y := by
    ext j
    exact congrFun (map_add coordCoeffLin x.1 y.1) _
  map_smul' c x := by
    ext j
    exact congrFun (map_smul coordCoeffLin c x.1) _

private theorem ker_projF2Four : LinearMap.ker projF2Four = subcodeMInK := by
  ext ⟨x, hxK⟩
  rw [LinearMap.mem_ker, mem_subcodeMInK_iff, mem_subcodeM_iff_coordCoeff]
  obtain ⟨hxD, h10, h11⟩ := mem_subcodeK_iff_coordCoeff.mp hxK
  simp only [projF2Four, coordCoeffLin_apply, LinearMap.coe_mk, AddHom.coe_mk,
    funext_iff, Pi.zero_apply]
  constructor
  · intro h
    refine ⟨hxD, fun i hi ↦ ?_⟩
    rcases (by omega : i.val < 10 ∨ i.val = 10 ∨ i.val = 11) with hi10 | hi10 | hi11
    · have hj := h ⟨i.val - 6, by omega⟩
      have heq : ((⟨i.val - 6, by omega⟩ : Fin 4).addNat 6).castSucc.castSucc = i :=
        Fin.ext (by simp; omega)
      rwa [heq] at hj
    · have hi : i = 10 := Fin.ext hi10
      exact hi ▸ h10
    · have hi : i = 11 := Fin.ext hi11
      exact hi ▸ h11
  · rintro ⟨_, h0⟩ j
    exact h0 _ (by simp)

private theorem liftQ_projF2Four_injective :
    Function.Injective (subcodeMInK.liftQ projF2Four (le_of_eq ker_projF2Four.symm)) := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot subcodeMInK projF2Four
    (le_of_eq ker_projF2Four.symm) (le_of_eq ker_projF2Four)

private theorem liftQ_projF2Four_surjective :
    Function.Surjective (subcodeMInK.liftQ projF2Four (le_of_eq ker_projF2Four.symm)) := by
  intro v
  let w : Fin 19 → ZMod 2 := ∑ k : Fin 4, v k • sVec k
  have hwK : w ∈ subcodeK :=
    subcodeK.sum_mem fun k _ ↦ subcodeK.smul_mem _ (sVec_mem_subcodeK k)
  refine ⟨quotientProj ⟨w, hwK⟩, ?_⟩
  change projF2Four ⟨w, hwK⟩ = v
  ext j
  have hw_coord : coordCoeff w = ∑ k : Fin 4, v k • coordCoeff (sVec k) := by
    dsimp [w]
    rw [← coordCoeffLin_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, coordCoeffLin_apply]
  change coordCoeff w (j.addNat 6).castSucc.castSucc = v j
  rw [hw_coord, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, coordCoeff_sVec]
    simp
  · intro k _ hkj
    rw [Pi.smul_apply, coordCoeff_sVec, Pi.single_eq_of_ne]
    · simp
    · intro h
      exact hkj (Fin.ext (by simpa using congrArg Fin.val h.symm))
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Linear equivalence `K / M ≃ₗ[ZMod 2] F₂⁴` sending the coset of `sVec i` to `Pi.single i 1`. -/
noncomputable def quotientEquivF2Four : (subcodeK ⧸ subcodeMInK) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  LinearEquiv.ofBijective
    (subcodeMInK.liftQ projF2Four (le_of_eq ker_projF2Four.symm))
    ⟨liftQ_projF2Four_injective, liftQ_projF2Four_surjective⟩

/-- Coordinate formula for `quotientEquivF2Four` on `quotientProj x`. -/
@[simp]
theorem quotientEquivF2Four_quotientProj (x : subcodeK) (j : Fin 4) :
    quotientEquivF2Four (quotientProj x) j =
      coordCoeff (x : Fin 19 → ZMod 2) (j.addNat 6).castSucc.castSucc := by
  change projF2Four x j = _
  rfl

/-- `quotientEquivF2Four` maps the coset of `sVec i` to the `i`-th standard basis vector. -/
@[simp]
theorem quotientEquivF2Four_sVec (i : Fin 4) :
    quotientEquivF2Four (quotientProj ⟨sVec i, sVec_mem_subcodeK i⟩) = Pi.single i 1 := by
  ext j
  rw [quotientEquivF2Four_quotientProj, coordCoeff_sVec]
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne hji]
    intro h
    exact hji (Fin.ext (by simpa using congrArg Fin.val h))

/-- Basis of `K / M` formed by the cosets of `s₁, s₂, s₃, s₄`. -/
noncomputable def quotientBasisKM : Module.Basis (Fin 4) (ZMod 2) (subcodeK ⧸ subcodeMInK) :=
  Module.Basis.ofEquivFun quotientEquivF2Four

/-- The `i`-th vector of `quotientBasisKM` is `quotientProj ⟨sVec i, _⟩`. -/
@[simp]
theorem quotientBasisKM_apply (i : Fin 4) :
    quotientBasisKM i = quotientProj ⟨sVec i, sVec_mem_subcodeK i⟩ := by
  apply quotientEquivF2Four.injective
  rw [quotientBasisKM, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply,
    quotientEquivF2Four_sVec]

/-- The quotient `K / M` has dimension `4` over `ZMod 2`. -/
@[simp]
theorem finrank_quotientKM : Module.finrank (ZMod 2) (subcodeK ⧸ subcodeMInK) = 4 := by
  rw [quotientEquivF2Four.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The quotient `K / M` has `16` elements. -/
theorem natCard_quotientKM : Nat.card (subcodeK ⧸ subcodeMInK) = 16 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_quotientKM]
  norm_num [Nat.card_eq_fintype_card]

/-- Five-element connection set `Σ = {e₁, e₂, e₃, e₄, e₁ + e₂ + e₃ + e₄}` in `F₂⁴`. -/
@[expose] def sigmaF24 : Finset (Fin 4 → ZMod 2) :=
  {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1,
    Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1}

/-- Definitional unfolding of `sigmaF24`. -/
theorem sigmaF24_def :
    sigmaF24 = {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1,
      Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1} := rfl

/-- Membership characterization for `sigmaF24`. -/
@[simp]
theorem mem_sigmaF24_iff {v : Fin 4 → ZMod 2} :
    v ∈ sigmaF24 ↔ v = Pi.single 0 1 ∨ v = Pi.single 1 1 ∨ v = Pi.single 2 1 ∨
      v = Pi.single 3 1 ∨ v = Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1 := by
  simp [sigmaF24]

/-- `sigmaF24` has cardinality `5`. -/
theorem sigmaF24_card : sigmaF24.card = 5 := by
  decide

/-- The zero vector does not belong to `sigmaF24`. -/
theorem zero_notMem_sigmaF24 : (0 : Fin 4 → ZMod 2) ∉ sigmaF24 := by
  decide

/-- Image of the coset of `s5Word` under `quotientEquivF2Four`. -/
@[simp]
theorem quotientEquivF2Four_s5Word :
    quotientEquivF2Four (quotientProj ⟨s5Word, s5Word_mem_subcodeK⟩) =
      Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1 := by
  have hdiff : s5Word - (sVec 0 + sVec 1 + sVec 2 + sVec 3) ∈ subcodeM := by
    rw [s5Word_eq_sum]
    have hm : ∀ k : Fin 6, mVec k ∈ subcodeM :=
      fun k ↦ subcodeM_def ▸ Submodule.subset_span ⟨k, rfl⟩
    have heq : sVec 0 + sVec 1 + sVec 2 + sVec 3 + mVec 3 + mVec 5 -
        (sVec 0 + sVec 1 + sVec 2 + sVec 3) = mVec 3 + mVec 5 := by abel
    rw [heq]
    exact subcodeM.add_mem (hm 3) (hm 5)
  have hq : quotientProj ⟨s5Word, s5Word_mem_subcodeK⟩ =
      quotientProj ⟨sVec 0, sVec_mem_subcodeK 0⟩ + quotientProj ⟨sVec 1, sVec_mem_subcodeK 1⟩ +
      quotientProj ⟨sVec 2, sVec_mem_subcodeK 2⟩ +
      quotientProj ⟨sVec 3, sVec_mem_subcodeK 3⟩ := by
    rw [← sub_eq_zero, ← map_add, ← map_add, ← map_add, ← map_sub, quotientProj_eq_zero_iff]
    exact hdiff
  rw [hq, map_add, map_add, map_add, quotientEquivF2Four_sVec, quotientEquivF2Four_sVec,
    quotientEquivF2Four_sVec, quotientEquivF2Four_sVec]

/-- A coset of `subcodeM` in `subcodeK` meets `lowWeightSet` if and only if its image under
`quotientEquivF2Four` belongs to `sigmaF24`. -/
theorem coset_meets_lowWeightSet_iff (q : subcodeK ⧸ subcodeMInK) :
    (∃ x : subcodeK, quotientProj x = q ∧ (x : Fin 19 → ZMod 2) ∈ lowWeightSet) ↔
      quotientEquivF2Four q ∈ sigmaF24 := by
  constructor
  · rintro ⟨x, rfl, hxS⟩
    rw [lowWeightSet_eq_tableWords, Finset.mem_coe, mem_tableWords_iff] at hxS
    obtain ⟨i, hxi⟩ := hxS
    have hcos := tableCosetWords_subset_coset i hxi
    by_cases hi : i.val < 4
    · simp only [hi, ↓reduceDIte] at hcos
      have hq_eq : quotientProj x = quotientProj ⟨sVec ⟨i.val, hi⟩, sVec_mem_subcodeK _⟩ := by
        rw [← sub_eq_zero, ← map_sub, quotientProj_eq_zero_iff]
        exact hcos
      rw [hq_eq, quotientEquivF2Four_sVec]
      generalize (⟨i.val, hi⟩ : Fin 4) = k
      fin_cases k <;> simp
    · simp only [hi, ↓reduceDIte] at hcos
      have hq_eq : quotientProj x = quotientProj ⟨s5Word, s5Word_mem_subcodeK⟩ := by
        rw [← sub_eq_zero, ← map_sub, quotientProj_eq_zero_iff]
        exact hcos
      rw [hq_eq, quotientEquivF2Four_s5Word]
      simp
  · intro hmem
    rw [mem_sigmaF24_iff] at hmem
    rcases hmem with h | h | h | h | h
    · refine ⟨⟨sVec 0, sVec_mem_subcodeK 0⟩, quotientEquivF2Four.injective ?_,
        sVec_mem_lowWeightSet 0⟩
      simpa using h.symm
    · refine ⟨⟨sVec 1, sVec_mem_subcodeK 1⟩, quotientEquivF2Four.injective ?_,
        sVec_mem_lowWeightSet 1⟩
      simpa using h.symm
    · refine ⟨⟨sVec 2, sVec_mem_subcodeK 2⟩, quotientEquivF2Four.injective ?_,
        sVec_mem_lowWeightSet 2⟩
      simpa using h.symm
    · refine ⟨⟨sVec 3, sVec_mem_subcodeK 3⟩, quotientEquivF2Four.injective ?_,
        sVec_mem_lowWeightSet 3⟩
      simpa using h.symm
    · refine ⟨⟨s5Word, s5Word_mem_subcodeK⟩, quotientEquivF2Four.injective ?_,
        s5Word_mem_lowWeightSet⟩
      simpa using h.symm

/-! ### Four-coset decomposition `D = K ∪ (K + r₁) ∪ (K + r₂) ∪ (K + r₁ + r₂)` -/

/-- The four coset representatives `0, r₁, r₂, r₁ + r₂` of `subcodeK` in `ambientCodeD`. -/
@[expose] def cosetRepD (k : Fin 4) : Fin 19 → ZMod 2 :=
  match k with
  | 0 => 0
  | 1 => rVec 0
  | 2 => rVec 1
  | 3 => rVec 0 + rVec 1

/-- Value of `cosetRepD` at `0`. -/
@[simp] theorem cosetRepD_zero : cosetRepD 0 = 0 := rfl

/-- Value of `cosetRepD` at `1`. -/
@[simp] theorem cosetRepD_one : cosetRepD 1 = rVec 0 := rfl

/-- Value of `cosetRepD` at `2`. -/
@[simp] theorem cosetRepD_two : cosetRepD 2 = rVec 1 := rfl

/-- Value of `cosetRepD` at `3`. -/
@[simp] theorem cosetRepD_three : cosetRepD 3 = rVec 0 + rVec 1 := rfl

/-- Every coset representative `cosetRepD k` belongs to `ambientCodeD`. -/
theorem cosetRepD_mem_ambientCodeD (k : Fin 4) : cosetRepD k ∈ ambientCodeD := by
  fin_cases k
  · exact ambientCodeD.zero_mem
  · exact rVec_mem_ambientCodeD 0
  · exact rVec_mem_ambientCodeD 1
  · exact ambientCodeD.add_mem (rVec_mem_ambientCodeD 0) (rVec_mem_ambientCodeD 1)

private theorem coordCoeff_rVec (k : Fin 2) :
    coordCoeff (rVec k) = Pi.single (k.addNat 10) 1 := by
  rw [← genMatG_rVec, coordCoeff_genMatG]

@[simp] private theorem coordCoeff_rVec_zero_10 : coordCoeff (rVec 0) 10 = 1 := by
  rw [coordCoeff_rVec]; decide

@[simp] private theorem coordCoeff_rVec_zero_11 : coordCoeff (rVec 0) 11 = 0 := by
  rw [coordCoeff_rVec]; decide

@[simp] private theorem coordCoeff_rVec_one_10 : coordCoeff (rVec 1) 10 = 0 := by
  rw [coordCoeff_rVec]; decide

@[simp] private theorem coordCoeff_rVec_one_11 : coordCoeff (rVec 1) 11 = 1 := by
  rw [coordCoeff_rVec]; decide

/-- `ambientCodeD` equals the union of the four cosets `K, K + r₁, K + r₂, K + r₁ + r₂`. -/
theorem ambientCodeD_eq_iUnion_cosets :
    (ambientCodeD : Set (Fin 19 → ZMod 2)) =
      ⋃ k : Fin 4, (fun y ↦ cosetRepD k + y) '' (subcodeK : Set (Fin 19 → ZMod 2)) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hxD
    have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    let k : Fin 4 :=
      if coordCoeff x 10 = 0 then (if coordCoeff x 11 = 0 then 0 else 2)
      else (if coordCoeff x 11 = 0 then 1 else 3)
    have h10 : coordCoeff x 10 = coordCoeff (cosetRepD k) 10 := by
      rcases hbit (coordCoeff x 10) with h0 | h0 <;>
        rcases hbit (coordCoeff x 11) with h1 | h1 <;>
        simp [k, h0, h1, coordCoeff_add]
    have h11 : coordCoeff x 11 = coordCoeff (cosetRepD k) 11 := by
      rcases hbit (coordCoeff x 10) with h0 | h0 <;>
        rcases hbit (coordCoeff x 11) with h1 | h1 <;>
        simp [k, h0, h1, coordCoeff_add]
    have hyK : x - cosetRepD k ∈ subcodeK := by
      rw [mem_subcodeK_iff_coordCoeff]
      refine ⟨ambientCodeD.sub_mem hxD (cosetRepD_mem_ambientCodeD k), ?_, ?_⟩
      · rw [coordCoeff_sub, Pi.sub_apply, h10, sub_self]
      · rw [coordCoeff_sub, Pi.sub_apply, h11, sub_self]
    exact ⟨k, x - cosetRepD k, hyK, add_sub_cancel _ _⟩
  · rintro ⟨k, y, hyK, rfl⟩
    exact ambientCodeD.add_mem (cosetRepD_mem_ambientCodeD k) (subcodeK_le_ambientCodeD hyK)

/-- The four `subcodeK`-cosets `K, K + r₁, K + r₂, K + r₁ + r₂` are pairwise disjoint. -/
theorem pairwise_disjoint_cosets_subcodeK :
    Pairwise fun j k : Fin 4 ↦
      Disjoint ((fun y ↦ cosetRepD j + y) '' (subcodeK : Set (Fin 19 → ZMod 2)))
        ((fun y ↦ cosetRepD k + y) '' (subcodeK : Set (Fin 19 → ZMod 2))) := by
  intro j k hjk
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h⟩
  obtain ⟨_, hy1_10, hy1_11⟩ := mem_subcodeK_iff_coordCoeff.mp hy₁
  obtain ⟨_, hy2_10, hy2_11⟩ := mem_subcodeK_iff_coordCoeff.mp hy₂
  have h10 := congrArg (fun z ↦ coordCoeff z 10) h
  have h11 := congrArg (fun z ↦ coordCoeff z 11) h
  rw [coordCoeff_add, coordCoeff_add, Pi.add_apply, Pi.add_apply, hy1_10, hy2_10,
    add_zero, add_zero] at h10
  rw [coordCoeff_add, coordCoeff_add, Pi.add_apply, Pi.add_apply, hy1_11, hy2_11,
    add_zero, add_zero] at h11
  fin_cases j <;> fin_cases k <;> simp_all [coordCoeff_add]

/-- `subcodeK` viewed as a submodule of `ambientCodeD`. -/
def subcodeKInD : Submodule (ZMod 2) ambientCodeD :=
  subcodeK.comap ambientCodeD.subtype

/-- Definitional unfolding of `subcodeKInD`. -/
theorem subcodeKInD_def : subcodeKInD = subcodeK.comap ambientCodeD.subtype := (rfl)

/-- Membership in `subcodeKInD` coincides with membership of the underlying word in `subcodeK`. -/
@[simp]
theorem mem_subcodeKInD_iff {x : ambientCodeD} :
    x ∈ subcodeKInD ↔ (x : Fin 19 → ZMod 2) ∈ subcodeK :=
  Iff.rfl

/-- The quotient `D / K` has dimension `2` over `ZMod 2`. -/
@[simp]
theorem finrank_quotientDK : Module.finrank (ZMod 2) (ambientCodeD ⧸ subcodeKInD) = 2 := by
  have hadd := Submodule.finrank_quotient_add_finrank subcodeKInD
  have hequiv : subcodeKInD ≃ₗ[ZMod 2] subcodeK :=
    Submodule.comapSubtypeEquivOfLe subcodeK_le_ambientCodeD
  rw [hequiv.finrank_eq, finrank_subcodeK, finrank_ambientCodeD] at hadd
  omega

/-- The quotient `D / K` has `4` elements. -/
theorem natCard_quotientDK : Nat.card (ambientCodeD ⧸ subcodeKInD) = 4 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_quotientDK]
  norm_num [Nat.card_eq_fintype_card]

end Papers.arxiv_2603_10425
