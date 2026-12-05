module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Hu, Y. Q. Ji, D. H. Liang, "On the
   Power Set of Quasinilpotent Operators in Banach Spaces", arXiv:2607.01614v1,
   https://arxiv.org/abs/2607.01614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01614.Defs
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence

import TauCeti.Analysis.Normed.Lp.Basis
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Unconditional Multipliers, Constant-1 Renorming, and Right-Closed Sequence Selection

Formalizes Section 4 of *On the Power Set of Quasinilpotent Operators in Banach Spaces*
(`arXiv:2607.01614`, Hu--Ji--Liang):
1. **Counterexample to Lemma `\ref{unc}`**: `UncCounterexampleSpace := TwoDimSkew × ℓ^2(ℕ, ℂ)`
   with unconditional basis `uncCounterexampleBasis` has basis and unconditional projection
   constants `1`, yet `ξ = (1, -1, 0, ...)` gives `‖M_ξ‖ ≥ 2 > 1` (`lemma_unc_counterexample`).
2. **Repaired multiplier bounds & constant-1 renorming**: factor-`4` (`nnnormProjBound`),
   factor-`2` (signed), and factor-`1` (unimodular) bounds, plus `UnconditionalRenorm b`
   (`‖ofUncond b x‖ = ⨆ a : {a // ‖a‖ ≤ 1}, ‖b.multiplier a.1 x‖`), yielding multiplier constant
   `1` and preserving basis norms (`exists_unconditional_renorm_constant_one`).
3. **Right-closed selection (`\label{rcl}`)**: countable dense-from-the-left enumeration
   (`exists_seq_rightClosure_eq`, `exists_seq_rightClosure_eq_one_based`) and Section-4 squared
   sequence `r : ℕ → [0, 1]` with `r 0 = 1` and `rightClosure {√(r n)} = σ`
   (`exists_seq_sqrt_rightClosure_eq`).

## Main declarations

* `Papers.«arxiv-2607.01614».TwoDimSkew`, `Papers.«arxiv-2607.01614».UncCounterexampleSpace`,
  `Papers.«arxiv-2607.01614».uncCounterexampleBasis`,
  `Papers.«arxiv-2607.01614».lemma_unc_counterexample`
* `Papers.«arxiv-2607.01614».unconditionalBasis_multiplier_norm_le`,
  `Papers.«arxiv-2607.01614».unconditionalBasis_multiplier_norm_le_of_proj_le`,
  `Papers.«arxiv-2607.01614».unconditionalBasis_multiplier_norm_le_of_sign_bound`,
  `Papers.«arxiv-2607.01614».unconditionalBasis_multiplier_norm_le_of_unimodular_bound`
* `Papers.«arxiv-2607.01614».UnconditionalRenorm`, `Papers.«arxiv-2607.01614».ofUncond`,
  `Papers.«arxiv-2607.01614».UnconditionalRenorm.{equiv,basis,norm_multiplier_le,norm_proj_le}`,
  `Papers.«arxiv-2607.01614».UnconditionalRenorm.{norm_toSchauderBasis_proj_le,norm_basis}`,
  `Papers.«arxiv-2607.01614».exists_unconditional_renorm_constant_one`
* `Papers.«arxiv-2607.01614».exists_seq_rightClosure_eq`,
  `Papers.«arxiv-2607.01614».exists_seq_rightClosure_eq_one_based`,
  `Papers.«arxiv-2607.01614».exists_seq_sqrt_rightClosure_eq`

## Source correspondence

Compiled source: `PowerSet_BanachSpace.tex` (`arXiv:2607.01614`).
* Lemma `\ref{unc}` (`L976-981`) & renorming (`L997`): `lemma_unc_counterexample`,
  `unconditionalBasis_multiplier_norm_le*`, `UnconditionalRenorm`,
  `exists_unconditional_renorm_constant_one`.
* Lemma `\ref{rcl}` (`L983-985`) & `L989-990`: `exists_seq_rightClosure_eq*`,
  `exists_seq_sqrt_rightClosure_eq`.

## Formalization notes

Lemma `\ref{unc}` (`L976-981`) claims `‖M_ξ x‖ ≤ K ‖ξ‖_∞ ‖x‖` for the basis constant `K`, and
`L997` invokes monotone renorming to `K = 1` for `‖A_0‖ ≤ 1`. `lemma_unc_counterexample` refutes
this even when both basis and unconditional projection constants equal `1`. Replacing `K` by `4 K`
(or `2 K_{\mathrm{sign}}`, or `K_{\mathrm{unimod}}`) and renorming via `UnconditionalRenorm b`
repairs both steps.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_01614

open Filter Set Topology
open scoped ENNReal NNReal lp

section Counterexample

/-- Two-dimensional complex vector space `ℂ × ℂ` equipped with the skewed norm
`max (max ‖z.fst‖ ‖z.snd‖) ‖z.fst + z.snd‖`. -/
@[ext]
structure TwoDimSkew where
  /-- First complex coordinate. -/
  fst : ℂ
  /-- Second complex coordinate. -/
  snd : ℂ

namespace TwoDimSkew

/-- Forget the skewed norm to obtain the underlying pair in `ℂ × ℂ`. -/
def toProd (z : TwoDimSkew) : ℂ × ℂ := (z.fst, z.snd)

theorem toProd_injective : Function.Injective toProd :=
  fun _ _ h ↦ TwoDimSkew.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance instZero : Zero TwoDimSkew := ⟨⟨0, 0⟩⟩
instance instAdd : Add TwoDimSkew := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg TwoDimSkew := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub TwoDimSkew := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instNSMul : SMul ℕ TwoDimSkew := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instZSMul : SMul ℤ TwoDimSkew := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instSMulComplex : SMul ℂ TwoDimSkew := ⟨fun c x ↦ ⟨c * x.fst, c * x.snd⟩⟩

@[simp] theorem zero_fst : (0 : TwoDimSkew).fst = 0 := (rfl)
@[simp] theorem zero_snd : (0 : TwoDimSkew).snd = 0 := (rfl)
@[simp] theorem add_fst (x y : TwoDimSkew) : (x + y).fst = x.fst + y.fst := (rfl)
@[simp] theorem add_snd (x y : TwoDimSkew) : (x + y).snd = x.snd + y.snd := (rfl)
@[simp] theorem neg_fst (x : TwoDimSkew) : (-x).fst = -x.fst := (rfl)
@[simp] theorem neg_snd (x : TwoDimSkew) : (-x).snd = -x.snd := (rfl)
@[simp] theorem sub_fst (x y : TwoDimSkew) : (x - y).fst = x.fst - y.fst := (rfl)
@[simp] theorem sub_snd (x y : TwoDimSkew) : (x - y).snd = x.snd - y.snd := (rfl)
@[simp] theorem smul_fst (c : ℂ) (x : TwoDimSkew) : (c • x).fst = c * x.fst := (rfl)
@[simp] theorem smul_snd (c : ℂ) (x : TwoDimSkew) : (c • x).snd = c * x.snd := (rfl)

@[simp] theorem toProd_zero : toProd 0 = 0 := (rfl)
@[simp] theorem toProd_add (x y : TwoDimSkew) : toProd (x + y) = toProd x + toProd y := (rfl)
@[simp] theorem toProd_neg (x : TwoDimSkew) : toProd (-x) = -toProd x := (rfl)
@[simp] theorem toProd_sub (x y : TwoDimSkew) : toProd (x - y) = toProd x - toProd y := (rfl)
@[simp] theorem toProd_nsmul (x : TwoDimSkew) (n : ℕ) : toProd (n • x) = n • toProd x := (rfl)
@[simp] theorem toProd_zsmul (x : TwoDimSkew) (n : ℤ) : toProd (n • x) = n • toProd x := (rfl)
@[simp] theorem toProd_smul (c : ℂ) (x : TwoDimSkew) : toProd (c • x) = c • toProd x := (rfl)

instance instAddCommGroup : AddCommGroup TwoDimSkew :=
  Function.Injective.addCommGroup toProd toProd_injective
    toProd_zero toProd_add toProd_neg toProd_sub
    (fun x n ↦ toProd_nsmul x n) (fun x n ↦ toProd_zsmul x n)

instance instModuleComplex : Module ℂ TwoDimSkew :=
  Function.Injective.module ℂ
    ({ toFun := toProd
       map_zero' := toProd_zero
       map_add' := toProd_add } : TwoDimSkew →+ ℂ × ℂ)
    toProd_injective toProd_smul

instance instNorm : Norm TwoDimSkew where
  norm z := max (max ‖z.fst‖ ‖z.snd‖) ‖z.fst + z.snd‖

theorem norm_def (z : TwoDimSkew) :
    ‖z‖ = max (max ‖z.fst‖ ‖z.snd‖) ‖z.fst + z.snd‖ := (rfl)

theorem norm_smul_eq (c : ℂ) (z : TwoDimSkew) : ‖c • z‖ = ‖c‖ * ‖z‖ := by
  simp only [norm_def, smul_fst, smul_snd, ← mul_add, norm_mul]
  rw [← mul_max_of_nonneg _ _ (norm_nonneg c), ← mul_max_of_nonneg _ _ (norm_nonneg c)]

instance instNormedAddCommGroup : NormedAddCommGroup TwoDimSkew :=
  let core : NormedSpace.Core ℂ TwoDimSkew :=
    { norm_nonneg := fun _ ↦ le_max_of_le_right (norm_nonneg _)
      norm_smul := norm_smul_eq
      norm_triangle := fun x y ↦ by
        simp only [norm_def, max_le_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact (norm_add_le _ _).trans (add_le_add ((le_max_left _ _).trans (le_max_left _ _))
            ((le_max_left _ _).trans (le_max_left _ _)))
        · exact (norm_add_le _ _).trans (add_le_add ((le_max_right _ _).trans (le_max_left _ _))
            ((le_max_right _ _).trans (le_max_left _ _)))
        · have hadd : (x + y).fst + (x + y).snd = (x.fst + x.snd) + (y.fst + y.snd) := by
            simp [add_fst, add_snd]; ring
          exact hadd ▸ (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
      norm_eq_zero_iff := fun z ↦ ⟨fun hz ↦ by
        have h1 : ‖z.fst‖ ≤ 0 := hz ▸ (le_max_left _ _).trans (le_max_left _ _)
        have h2 : ‖z.snd‖ ≤ 0 := hz ▸ (le_max_right _ _).trans (le_max_left _ _)
        exact TwoDimSkew.ext (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
          (norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _))),
        by rintro rfl; simp [norm_def]⟩ }
  NormedAddCommGroup.ofCore core

instance instNormedSpaceComplex : NormedSpace ℂ TwoDimSkew :=
  { toModule := inferInstance
    norm_smul_le := fun c z ↦ (norm_smul_eq c z).le }

private def linearEquivProd : TwoDimSkew ≃ₗ[ℂ] ℂ × ℂ where
  toFun := toProd; invFun p := ⟨p.1, p.2⟩
  left_inv _ := (rfl); right_inv _ := (rfl)
  map_add' _ _ := Prod.ext (rfl) (rfl); map_smul' _ _ := Prod.ext (rfl) (rfl)

/-- Continuous linear isomorphism between `TwoDimSkew` and `ℂ × ℂ`. -/
def equivProd : TwoDimSkew ≃L[ℂ] ℂ × ℂ :=
  linearEquivProd.toContinuousLinearEquivOfBounds 1 2
    (fun z ↦ by rw [one_mul, Prod.norm_def, norm_def]; exact le_max_left _ _)
    (fun p ↦ by
      change max (max ‖p.1‖ ‖p.2‖) ‖p.1 + p.2‖ ≤ 2 * max ‖p.1‖ ‖p.2‖
      refine max_le (max_le (by linarith [le_max_left ‖p.1‖ ‖p.2‖, norm_nonneg p.1])
        (by linarith [le_max_right ‖p.1‖ ‖p.2‖, norm_nonneg p.2])) ?_
      calc ‖p.1 + p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_add_le _ _
        _ ≤ 2 * max ‖p.1‖ ‖p.2‖ := by
            linarith [le_max_left ‖p.1‖ ‖p.2‖, le_max_right ‖p.1‖ ‖p.2‖])

instance instCompleteSpace : CompleteSpace TwoDimSkew := by
  let e : (ℂ × ℂ) ≃ᵤ TwoDimSkew :=
    { equivProd.symm.toEquiv with
      uniformContinuous_toFun := equivProd.symm.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := equivProd.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mp inferInstance

/-- Coordinate projection `z ↦ z.fst` as a continuous linear functional. -/
def fstCLM : StrongDual ℂ TwoDimSkew :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp equivProd.toContinuousLinearMap

/-- Coordinate projection `z ↦ z.snd` as a continuous linear functional. -/
def sndCLM : StrongDual ℂ TwoDimSkew :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp equivProd.toContinuousLinearMap

@[simp] theorem fstCLM_apply (z : TwoDimSkew) : fstCLM z = z.fst := (rfl)
@[simp] theorem sndCLM_apply (z : TwoDimSkew) : sndCLM z = z.snd := (rfl)

end TwoDimSkew

private def twoDimSkewBasis : UnconditionalSchauderBasis (Fin 2) ℂ TwoDimSkew where
  basis i := if i = 0 then ⟨1, 0⟩ else ⟨0, 1⟩
  coord i := if i = 0 then TwoDimSkew.fstCLM else TwoDimSkew.sndCLM
  ortho i j := by fin_cases i <;> fin_cases j <;> simp
  expansion z := by
    have hs : ∑ i : Fin 2, (if i = 0 then TwoDimSkew.fstCLM else TwoDimSkew.sndCLM) z •
        (if i = 0 then (⟨1, 0⟩ : TwoDimSkew) else ⟨0, 1⟩) = z := by
      rw [Fin.sum_univ_two]; ext <;> simp
    have hexp := hasSum_fintype (fun i : Fin 2 ↦
      (if i = 0 then TwoDimSkew.fstCLM else TwoDimSkew.sndCLM) z •
        (if i = 0 then (⟨1, 0⟩ : TwoDimSkew) else ⟨0, 1⟩))
    rwa [hs] at hexp

/-- Counterexample Banach space `TwoDimSkew × ℓ^2(ℕ, ℂ)` for Lemma `\ref{unc}`. -/
abbrev UncCounterexampleSpace : Type := TwoDimSkew × ℓ^2(ℕ, ℂ)

/-- `UncCounterexampleSpace` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_uncCounterexampleSpace :
    ¬ FiniteDimensional ℂ UncCounterexampleSpace := by
  intro _
  have hfin2 : FiniteDimensional ℂ ℓ^2(ℕ, ℂ) :=
    Module.Finite.of_surjective (LinearMap.snd ℂ TwoDimSkew ℓ^2(ℕ, ℂ)) Prod.snd_surjective
  set n := Module.finrank ℂ ℓ^2(ℕ, ℂ) + 1
  have hli := (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2)
    ENNReal.ofNat_ne_top).linearIndependent.comp (Fin.val : Fin n → ℕ) Fin.val_injective
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

private def finTwoSumNatEquivNat : Fin 2 ⊕ ℕ ≃ ℕ where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr n => n + 2
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | n + 2 => Sum.inr n
  left_inv | Sum.inl 0 => rfl | Sum.inl 1 => rfl | Sum.inr _ => rfl
  right_inv | 0 => rfl | 1 => rfl | _ + 2 => rfl

/-- Unconditional Schauder basis of `UncCounterexampleSpace` with basis constant `1` and
multiplier norm at least `2`. -/
def uncCounterexampleBasis : UnconditionalSchauderBasis ℕ ℂ UncCounterexampleSpace :=
  (twoDimSkewBasis.prod
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top)).reindex
      finTwoSumNatEquivNat

@[simp] theorem uncCounterexampleBasis_zero :
    uncCounterexampleBasis 0 = ((⟨1, 0⟩ : TwoDimSkew), (0 : ℓ^2(ℕ, ℂ))) := by
  simp [uncCounterexampleBasis, finTwoSumNatEquivNat, twoDimSkewBasis]

@[simp] theorem uncCounterexampleBasis_one :
    uncCounterexampleBasis 1 = ((⟨0, 1⟩ : TwoDimSkew), (0 : ℓ^2(ℕ, ℂ))) := by
  simp [uncCounterexampleBasis, finTwoSumNatEquivNat, twoDimSkewBasis]

@[simp] theorem uncCounterexampleBasis_add_two (n : ℕ) :
    uncCounterexampleBasis (n + 2) = ((0 : TwoDimSkew), lp.single 2 n (1 : ℂ)) := by
  simp [uncCounterexampleBasis, finTwoSumNatEquivNat]

@[simp] theorem uncCounterexampleBasis_coord_zero (z : UncCounterexampleSpace) :
    uncCounterexampleBasis.coord 0 z = z.1.fst := by
  simp [uncCounterexampleBasis, finTwoSumNatEquivNat, twoDimSkewBasis]

@[simp] theorem uncCounterexampleBasis_coord_one (z : UncCounterexampleSpace) :
    uncCounterexampleBasis.coord 1 z = z.1.snd := by
  simp [uncCounterexampleBasis, finTwoSumNatEquivNat, twoDimSkewBasis]

@[simp] theorem uncCounterexampleBasis_coord_add_two (n : ℕ) (z : UncCounterexampleSpace) :
    uncCounterexampleBasis.coord (n + 2) z = z.2 n := by
  simp [uncCounterexampleBasis, finTwoSumNatEquivNat]

private theorem norm_uncCounterexampleBasis_proj_le (A : Finset ℕ) :
    ‖uncCounterexampleBasis.proj A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  let b₂ := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top
  let B : Finset ℕ := (A.filter (2 ≤ ·)).image (· - 2)
  have hsplit : uncCounterexampleBasis.proj A z =
      ((if 0 ∈ A then z.1.fst • (⟨1, 0⟩ : TwoDimSkew) else 0) +
        (if 1 ∈ A then z.1.snd • (⟨0, 1⟩ : TwoDimSkew) else 0),
        b₂.proj B z.2) := by
    rw [GeneralSchauderBasis.proj_apply]
    have hlow : (∑ i ∈ A.filter (· < 2),
        uncCounterexampleBasis.coord i z • uncCounterexampleBasis i) =
        ((if 0 ∈ A then z.1.fst • (⟨1, 0⟩ : TwoDimSkew) else 0) +
          (if 1 ∈ A then z.1.snd • (⟨0, 1⟩ : TwoDimSkew) else 0), (0 : ℓ^2(ℕ, ℂ))) := by
      have h01 : A.filter (· < 2) = ({0, 1} : Finset ℕ).filter (· ∈ A) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        by_cases hk : k ∈ A <;> simp [hk]; omega
      rw [h01, Finset.sum_filter, Finset.sum_pair (by decide)]
      simp only [uncCounterexampleBasis_coord_zero, uncCounterexampleBasis_zero,
        uncCounterexampleBasis_coord_one, uncCounterexampleBasis_one]
      split_ifs <;> ext <;> simp
    have hhigh : (∑ i ∈ A.filter (2 ≤ ·),
        uncCounterexampleBasis.coord i z • uncCounterexampleBasis i) =
        ((0 : TwoDimSkew), b₂.proj B z.2) := by
      have hbij : (∑ i ∈ A.filter (2 ≤ ·),
          uncCounterexampleBasis.coord i z • uncCounterexampleBasis i) =
          ∑ j ∈ B, ((0 : TwoDimSkew), b₂.coord j z.2 • b₂ j) := by
        refine Finset.sum_bij (fun i _ ↦ i - 2) (fun _ hi ↦ Finset.mem_image_of_mem _ hi)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_filter] at hi₁ hi₂; omega)
          (fun m hm ↦ by rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
          (fun i hi ↦ ?_)
        simp only [Finset.mem_filter] at hi
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi.2
        rw [hk, Nat.add_sub_cancel]
        simp [b₂, lp.unconditionalBasis_apply, lp.unconditionalBasis_coord]
      rw [hbij, GeneralSchauderBasis.proj_apply]
      apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not A (· < 2)]
    simp only [not_lt]
    rw [hlow, hhigh]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit, Prod.norm_def, max_le_iff]
  constructor
  · have hfst : ‖z.1.fst‖ ≤ ‖z.1‖ := by
      rw [TwoDimSkew.norm_def]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hsnd : ‖z.1.snd‖ ≤ ‖z.1‖ := by
      rw [TwoDimSkew.norm_def]; exact (le_max_right _ _).trans (le_max_left _ _)
    have h1 : ‖(if 0 ∈ A then z.1.fst • (⟨1, 0⟩ : TwoDimSkew) else 0) +
        (if 1 ∈ A then z.1.snd • (⟨0, 1⟩ : TwoDimSkew) else 0)‖ ≤ ‖z.1‖ := by
      by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A
      · have heq : z.1.fst • (⟨1, 0⟩ : TwoDimSkew) + z.1.snd • (⟨0, 1⟩ : TwoDimSkew) = z.1 := by
          ext <;> simp
        simp only [h0, ↓reduceIte, h1, heq, le_refl]
      · have hu : z.1.fst • (⟨1, 0⟩ : TwoDimSkew) + 0 = ⟨z.1.fst, 0⟩ := by ext <;> simp
        simp only [h0, ↓reduceIte, h1, hu, TwoDimSkew.norm_def, norm_zero, add_zero]
        exact max_le (max_le hfst (norm_nonneg z.1)) hfst
      · have hu : 0 + z.1.snd • (⟨0, 1⟩ : TwoDimSkew) = ⟨0, z.1.snd⟩ := by ext <;> simp
        simp only [h0, ↓reduceIte, h1, hu, TwoDimSkew.norm_def, norm_zero, zero_add]
        exact max_le (max_le (norm_nonneg z.1) hsnd) hsnd
      · simp [h0, h1]
    exact h1.trans (le_max_left _ _)
  · have h2 : ‖b₂.proj B z.2‖ ≤ ‖z.2‖ := by
      simpa using (b₂.proj B).le_of_opNorm_le
        (lp.norm_unconditionalBasis_proj_le (ι := ℕ) (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top B) z.2
    exact h2.trans (le_max_right _ _)

/-- **Disproof of Lemma `\ref{unc}` (`L976-981`) as stated**: `uncCounterexampleBasis` is an
unconditional Schauder basis of the infinite-dimensional complex Banach space
`UncCounterexampleSpace` whose Schauder basis constant and unconditional projection constant both
equal `1`, yet `ξ = (1, -1, 0, ...)` and `x = ((1, -1), 0)` satisfy `‖ξ‖ = 1`, `‖x‖ = 1`, and
`‖M_ξ x‖ = 2 > 1 * ‖ξ‖ * ‖x‖`. -/
theorem lemma_unc_counterexample :
    ∃ (b : UnconditionalSchauderBasis ℕ ℂ UncCounterexampleSpace)
      (ξ : ℓ^∞(ℕ, ℂ)) (x : UncCounterexampleSpace),
      ¬ FiniteDimensional ℂ UncCounterexampleSpace ∧
      (∀ n : ℕ, ‖b.toSchauderBasis.proj n‖ ≤ 1) ∧
      (∀ A : Finset ℕ, ‖b.proj A‖ ≤ 1) ∧
      (b.toSchauderBasis.nnNormProjBound : ℝ) = 1 ∧
      (b.nnNormProjBound : ℝ) = 1 ∧
      ‖ξ‖ = 1 ∧ ‖x‖ = 1 ∧ ‖b.multiplier ξ x‖ = 2 ∧
      1 * ‖ξ‖ * ‖x‖ < ‖b.multiplier ξ x‖ := by
  let ξ : ℓ^∞(ℕ, ℂ) := ⟨fun n : ℕ ↦ if n = 0 then (1 : ℂ) else if n = 1 then -1 else 0,
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩
  let x : UncCounterexampleSpace := (⟨1, -1⟩, 0)
  have hprojA : ∀ A : Finset ℕ, ‖uncCounterexampleBasis.proj A‖ ≤ 1 :=
    norm_uncCounterexampleBasis_proj_le
  have hprojn : ∀ n : ℕ, ‖uncCounterexampleBasis.toSchauderBasis.proj n‖ ≤ 1 := fun n ↦ by
    rw [UnconditionalSchauderBasis.toSchauderBasis_proj]; exact hprojA (Finset.range n)
  have hxb01 : x = uncCounterexampleBasis 0 - uncCounterexampleBasis 1 := by ext <;> simp [x]
  have hb0_norm : ‖uncCounterexampleBasis 0‖ = 1 := by simp [Prod.norm_def, TwoDimSkew.norm_def]
  have hp1_ge : 1 ≤ ‖uncCounterexampleBasis.proj {0}‖ := by
    have hact : uncCounterexampleBasis.proj {0} (uncCounterexampleBasis 0) =
        uncCounterexampleBasis 0 := by rw [GeneralSchauderBasis.proj_apply_basis_mem]; simp
    have hle := (uncCounterexampleBasis.proj {0}).le_opNorm (uncCounterexampleBasis 0)
    rwa [hact, hb0_norm, mul_one] at hle
  have hsb_ge : 1 ≤ ‖uncCounterexampleBasis.toSchauderBasis.proj 1‖ := by
    simpa [UnconditionalSchauderBasis.toSchauderBasis_proj] using hp1_ge
  have hbd_unc : (uncCounterexampleBasis.nnNormProjBound : ℝ) = 1 := le_antisymm
    (by
      rw [← NNReal.coe_one, NNReal.coe_le_coe]
      exact ciSup_le fun A ↦ by exact_mod_cast hprojA A)
    (hp1_ge.trans (uncCounterexampleBasis.norm_proj_le_nnNormProjBound {0}))
  have hbd_sch : (uncCounterexampleBasis.toSchauderBasis.nnNormProjBound : ℝ) = 1 := le_antisymm
    (by
      rw [← NNReal.coe_one, NNReal.coe_le_coe]
      exact ciSup_le fun n ↦ by exact_mod_cast hprojn n)
    (hsb_ge.trans (uncCounterexampleBasis.toSchauderBasis.norm_proj_le_nnNormProjBound 1))
  have hξ_norm : ‖ξ‖ = 1 := le_antisymm
    (lp.norm_le_of_forall_le zero_le_one fun n ↦ by
      change ‖if n = 0 then (1 : ℂ) else if n = 1 then -1 else 0‖ ≤ 1; split_ifs <;> norm_num)
    (by simpa [ξ] using lp.norm_apply_le_norm ENNReal.top_ne_zero ξ 0)
  have hx_norm : ‖x‖ = 1 := by simp [x, Prod.norm_def, TwoDimSkew.norm_def]
  have hmult : uncCounterexampleBasis.multiplier ξ x = ((⟨1, 1⟩ : TwoDimSkew), 0) := by
    rw [hxb01, map_sub, UnconditionalSchauderBasis.multiplier_apply_basis,
      UnconditionalSchauderBasis.multiplier_apply_basis]
    have hξ0 : ξ 0 = 1 := rfl
    have hξ1 : ξ 1 = -1 := rfl
    rw [hξ0, hξ1]; ext <;> simp
  have hmult_norm : ‖uncCounterexampleBasis.multiplier ξ x‖ = 2 := by
    rw [hmult]
    have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    simp [Prod.norm_def, TwoDimSkew.norm_def, h2]
  refine ⟨uncCounterexampleBasis, ξ, x, not_finiteDimensional_uncCounterexampleSpace,
    hprojn, hprojA, hbd_sch, hbd_unc, hξ_norm, hx_norm, hmult_norm, ?_⟩
  rw [hξ_norm, hx_norm, hmult_norm]; norm_num

end Counterexample

section MultiplierBounds

variable {β X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Repaired Lemma `\ref{unc}` (`L976-981`)**: For any unconditional Schauder basis `b` of a
complex Banach space `X` and `a ∈ ℓ^∞(β, ℂ)`, the multiplier operator `b.multiplier a` satisfies
`‖b.multiplier a‖ ≤ 4 * b.nnnormProjBound * ‖a‖`. -/
theorem unconditionalBasis_multiplier_norm_le (b : UnconditionalSchauderBasis β ℂ X)
    (a : ℓ^∞(β, ℂ)) : ‖b.multiplier a‖ ≤ 4 * (b.nnNormProjBound : ℝ) * ‖a‖ :=
  b.norm_multiplier_le a

/-- Repaired multiplier bound from a uniform finite-projection bound `C`: if `‖b.proj A‖ ≤ C`
for all `A : Finset β`, then `‖b.multiplier a‖ ≤ 4 * C * ‖a‖`. -/
theorem unconditionalBasis_multiplier_norm_le_of_proj_le (b : UnconditionalSchauderBasis β ℂ X)
    {C : ℝ} (hC : ∀ A : Finset β, ‖b.proj A‖ ≤ C) (a : ℓ^∞(β, ℂ)) :
    ‖b.multiplier a‖ ≤ 4 * C * ‖a‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ∅)
  refine (b.multiplier a).opNorm_le_bound (by positivity) fun x ↦
    le_of_tendsto' (b.hasSum_multiplier a x).norm fun A ↦ ?_
  calc ‖∑ i ∈ A, a i • b.coord i x • b i‖ ≤ 4 * ‖a‖ * C * ‖x‖ :=
        b.norm_sum_smul_coord_smul_le hC A (norm_nonneg a)
          (fun i _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a i) x
    _ = 4 * C * ‖a‖ * ‖x‖ := by ring

private lemma norm_sum_convex_le {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (P Q : ℂ → Prop)
    (hconv : ∀ z, Q z → ∃ ω₁ ω₂ : ℂ, ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ = 1 ∧
      P ω₁ ∧ P ω₂ ∧ (c₁ : ℂ) * ω₁ + (c₂ : ℂ) * ω₂ = z)
    (v : ι → Y) (S : Finset ι) {M : ℝ}
    (hM : ∀ ω : ι → ℂ, (∀ i, P (ω i)) → ‖∑ i ∈ S, ω i • v i‖ ≤ M)
    (hP_ne : ∃ ω₀ : ℂ, P ω₀) :
    ∀ (A : Finset ι), A ⊆ S → ∀ (t : ι → ℂ),
      (∀ i ∈ A, Q (t i)) → (∀ i ∈ S, i ∉ A → P (t i)) → ‖∑ i ∈ S, t i • v i‖ ≤ M := by
  classical
  obtain ⟨ω₀, hω₀⟩ := hP_ne
  intro A
  induction A using Finset.induction with
  | empty =>
    intro _ t _ ht_out
    let ω : ι → ℂ := fun i ↦ if i ∈ S then t i else ω₀
    have hω : ∀ i, P (ω i) := fun i ↦ by
      by_cases hi : i ∈ S
      · simpa [ω, hi] using ht_out i hi (Finset.notMem_empty i)
      · simpa [ω, hi] using hω₀
    have hsum : ∑ i ∈ S, t i • v i = ∑ i ∈ S, ω i • v i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [ω, hi]
    rw [hsum]
    exact hM ω hω
  | @insert j B hjB ih =>
    intro hsub t ht_in ht_out
    have hB_sub : B ⊆ S := (Finset.subset_insert j B).trans hsub
    obtain ⟨ω₁, ω₂, c₁, c₂, hc₁, hc₂, hc_sum, hω₁, hω₂, hcomb⟩ :=
      hconv (t j) (ht_in j (Finset.mem_insert_self j B))
    have step : ∀ ω : ℂ, P ω → ‖∑ i ∈ S, Function.update t j ω i • v i‖ ≤ M := fun ω hω ↦
      ih hB_sub (Function.update t j ω)
        (fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ hjB (h ▸ hi)
          simpa [hij] using ht_in i (by simp [hi]))
        (fun i hiS hiB ↦ by
          rcases eq_or_ne i j with rfl | hij
          · simpa using hω
          · simpa [hij] using ht_out i hiS (by simp [Finset.mem_insert, hij, hiB]))
    have hdecomp : ∑ i ∈ S, t i • v i =
        (c₁ : ℂ) • (∑ i ∈ S, Function.update t j ω₁ i • v i) +
        (c₂ : ℂ) • (∑ i ∈ S, Function.update t j ω₂ i • v i) := by
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      rcases eq_or_ne i j with rfl | hij
      · simpa using hcomb.symm
      · simp only [Function.update_of_ne hij, ← add_mul]
        have h1 : (c₁ : ℂ) + (c₂ : ℂ) = 1 := by exact_mod_cast hc_sum
        rw [h1, one_mul]
    rw [hdecomp]
    calc ‖(c₁ : ℂ) • (∑ i ∈ S, Function.update t j ω₁ i • v i) +
            (c₂ : ℂ) • (∑ i ∈ S, Function.update t j ω₂ i • v i)‖
        ≤ c₁ * ‖∑ i ∈ S, Function.update t j ω₁ i • v i‖ +
            c₂ * ‖∑ i ∈ S, Function.update t j ω₂ i • v i‖ := by
          refine (norm_add_le _ _).trans ?_
          simp [norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
      _ ≤ c₁ * M + c₂ * M := add_le_add
          (mul_le_mul_of_nonneg_left (step ω₁ hω₁) hc₁)
          (mul_le_mul_of_nonneg_left (step ω₂ hω₂) hc₂)
      _ = M := by rw [← add_mul, hc_sum, one_mul]

/-- Sharp multiplier bound from the real signed unconditional constant `K_unc`: if every signed
finite sum has norm at most `K_unc * ‖x‖`, then `‖b.multiplier a‖ ≤ 2 * K_unc * ‖a‖`. -/
theorem unconditionalBasis_multiplier_norm_le_of_sign_bound [Nonempty β]
    (b : UnconditionalSchauderBasis β ℂ X) {K_unc : ℝ}
    (hK : ∀ (A : Finset β) (ε : β → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
      ∀ x, ‖∑ i ∈ A, (ε i : ℂ) • b.coord i x • b i‖ ≤ K_unc * ‖x‖)
    (a : ℓ^∞(β, ℂ)) :
    ‖b.multiplier a‖ ≤ 2 * K_unc * ‖a‖ := by
  have : Nontrivial X := b.nontrivial_of_nonempty
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hK0 : 0 ≤ K_unc := nonneg_of_mul_nonneg_left
    (by simpa using hK ∅ (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) x₀) (norm_pos_iff.mpr hx₀)
  refine (b.multiplier a).opNorm_le_bound (by positivity) fun x ↦ ?_
  by_cases ha0 : ‖a‖ = 0
  · simp [norm_eq_zero.mp ha0]
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
  refine le_of_tendsto' (b.hasSum_multiplier a x).norm fun S ↦ ?_
  have hconv : ∀ z, (∃ r : ℝ, |r| ≤ 1 ∧ z = (r : ℂ)) →
      ∃ ω₁ ω₂ : ℂ, ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ = 1 ∧
        (ω₁ = 1 ∨ ω₁ = -1) ∧ (ω₂ = 1 ∨ ω₂ = -1) ∧ (c₁ : ℂ) * ω₁ + (c₂ : ℂ) * ω₂ = z := by
    rintro z ⟨r, hr, rfl⟩; have hrb := abs_le.mp hr
    refine ⟨1, -1, (1 + r) / 2, (1 - r) / 2, by linarith, by linarith, by ring,
      Or.inl rfl, Or.inr rfl, ?_⟩
    push_cast; ring
  have hsign : ∀ ω : β → ℂ, (∀ i, ω i = 1 ∨ ω i = -1) →
      ‖∑ i ∈ S, ω i • b.coord i x • b i‖ ≤ K_unc * ‖x‖ := fun ω hω ↦ by
    let ε : β → ℝ := fun i ↦ if ω i = 1 then 1 else -1
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by dsimp [ε]; split_ifs <;> simp
    have hωε : ∀ i, ω i = (ε i : ℂ) := fun i ↦ by
      rcases hω i with h | h
      · simp [ε, h]
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp [ε, h, hne]
    simpa [hωε] using hK S ε hε x
  have hreal_bd : ∀ f : β → ℝ, (∀ i ∈ S, |f i| ≤ 1) →
      ‖∑ i ∈ S, (f i : ℂ) • b.coord i x • b i‖ ≤ K_unc * ‖x‖ := fun f hf ↦
    norm_sum_convex_le (fun z ↦ z = 1 ∨ z = -1) (fun z ↦ ∃ r : ℝ, |r| ≤ 1 ∧ z = (r : ℂ))
      hconv (fun i ↦ b.coord i x • b i) S hsign ⟨1, Or.inl rfl⟩ S subset_rfl
      (fun i ↦ (f i : ℂ)) (fun i hi ↦ ⟨f i, hf i hi, rfl⟩) (fun _ hi hnot ↦ absurd hi hnot)
  let tre : β → ℝ := fun i ↦ (a i).re / ‖a‖
  let tim : β → ℝ := fun i ↦ (a i).im / ‖a‖
  have hre := hreal_bd tre fun i _ ↦ by
    rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
    exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
  have him := hreal_bd tim fun i _ ↦ by
    rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
    exact (Complex.abs_im_le_norm _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
  have hsplit : ∑ i ∈ S, a i • b.coord i x • b i =
      (‖a‖ : ℂ) • (∑ i ∈ S, (tre i : ℂ) • b.coord i x • b i) +
      ((‖a‖ : ℂ) * Complex.I) • (∑ i ∈ S, (tim i : ℂ) • b.coord i x • b i) := by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hc : a i = (‖a‖ : ℂ) * (tre i : ℂ) + ((‖a‖ : ℂ) * Complex.I) * (tim i : ℂ) := by
      dsimp [tre, tim]; push_cast
      calc a i = (a i).re + (a i).im * Complex.I := (Complex.re_add_im (a i)).symm
        _ = _ := by field_simp
    rw [hc, add_smul, mul_smul, mul_smul]
  rw [hsplit]
  calc ‖(‖a‖ : ℂ) • (∑ i ∈ S, (tre i : ℂ) • b.coord i x • b i) +
          ((‖a‖ : ℂ) * Complex.I) • (∑ i ∈ S, (tim i : ℂ) • b.coord i x • b i)‖
      ≤ ‖a‖ * ‖∑ i ∈ S, (tre i : ℂ) • b.coord i x • b i‖ +
          ‖a‖ * ‖∑ i ∈ S, (tim i : ℂ) • b.coord i x • b i‖ := by
        refine (norm_add_le _ _).trans ?_; simp [norm_smul]
    _ ≤ ‖a‖ * (K_unc * ‖x‖) + ‖a‖ * (K_unc * ‖x‖) := add_le_add
        (mul_le_mul_of_nonneg_left hre ha_pos.le) (mul_le_mul_of_nonneg_left him ha_pos.le)
    _ = 2 * K_unc * ‖a‖ * ‖x‖ := by ring

private lemma complex_eq_midpoint_unimodular {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ ω₁ ω₂ : ℂ, ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧ (1 / 2 : ℂ) * ω₁ + (1 / 2 : ℂ) * ω₂ = z := by
  by_cases hz0 : z = 0
  · refine ⟨1, -1, norm_one, by norm_num, ?_⟩; rw [hz0]; ring
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
    let t : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
    have ht_sq : ‖z‖ ^ 2 + t ^ 2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [norm_nonneg z]))]; ring
    refine ⟨((‖z‖ : ℂ) + (t : ℂ) * Complex.I) * u,
      ((‖z‖ : ℂ) - (t : ℂ) * Complex.I) * u, ?_, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_eq_sqrt_sq_add_sq]; simp [ht_sq, hu]
    · rw [norm_mul, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg,
        Complex.norm_eq_sqrt_sq_add_sq]; simp [ht_sq, hu]
    · have hzu : (‖z‖ : ℂ) * u = z :=
        mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hz_pos.ne')
      calc (1 / 2 : ℂ) * (((‖z‖ : ℂ) + (t : ℂ) * Complex.I) * u) +
            (1 / 2 : ℂ) * (((‖z‖ : ℂ) - (t : ℂ) * Complex.I) * u) = (‖z‖ : ℂ) * u := by ring
        _ = z := hzu

/-- Exact constant-1 multiplier bound from the complex unimodular unconditional constant `K_unc`:
if every unimodular finite sum (`‖ω i‖ = 1`) has norm at most `K_unc * ‖x‖`, then
`‖b.multiplier a‖ ≤ K_unc * ‖a‖`. -/
theorem unconditionalBasis_multiplier_norm_le_of_unimodular_bound [Nonempty β]
    (b : UnconditionalSchauderBasis β ℂ X) {K_unc : ℝ}
    (hK : ∀ (A : Finset β) (ω : β → ℂ), (∀ i, ‖ω i‖ = 1) →
      ∀ x, ‖∑ i ∈ A, ω i • b.coord i x • b i‖ ≤ K_unc * ‖x‖)
    (a : ℓ^∞(β, ℂ)) :
    ‖b.multiplier a‖ ≤ K_unc * ‖a‖ := by
  have : Nontrivial X := b.nontrivial_of_nonempty
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hK0 : 0 ≤ K_unc := nonneg_of_mul_nonneg_left
    (by simpa using hK ∅ (fun _ ↦ 1) (fun _ ↦ norm_one) x₀) (norm_pos_iff.mpr hx₀)
  refine (b.multiplier a).opNorm_le_bound (by positivity) fun x ↦ ?_
  by_cases ha0 : ‖a‖ = 0
  · simp [norm_eq_zero.mp ha0]
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
  refine le_of_tendsto' (b.hasSum_multiplier a x).norm fun S ↦ ?_
  let t : β → ℂ := fun i ↦ a i / (‖a‖ : ℂ)
  have ht_bd : ∀ i ∈ S, ‖t i‖ ≤ 1 := fun i _ ↦ by
    dsimp [t]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_le_one ha_pos]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero a i
  have hconv : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ ω₁ ω₂ : ℂ, ∃ c₁ c₂ : ℝ,
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ = 1 ∧ ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧
        (c₁ : ℂ) * ω₁ + (c₂ : ℂ) * ω₂ = z := fun z hz ↦ by
    obtain ⟨ω₁, ω₂, hω₁, hω₂, hmid⟩ := complex_eq_midpoint_unimodular hz
    exact ⟨ω₁, ω₂, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hω₁, hω₂,
      by push_cast; exact hmid⟩
  have hunit : ‖∑ i ∈ S, t i • b.coord i x • b i‖ ≤ K_unc * ‖x‖ :=
    norm_sum_convex_le (fun ω ↦ ‖ω‖ = 1) (fun z ↦ ‖z‖ ≤ 1) hconv
      (fun i ↦ b.coord i x • b i) S (fun ω hω ↦ hK S ω hω x) ⟨1, norm_one⟩
      S subset_rfl t ht_bd (fun _ hi hnot ↦ absurd hi hnot)
  have hscale : ∑ i ∈ S, a i • b.coord i x • b i =
      (‖a‖ : ℂ) • ∑ i ∈ S, t i • b.coord i x • b i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : a i = (‖a‖ : ℂ) * t i :=
      (mul_div_cancel₀ (a i) (Complex.ofReal_ne_zero.mpr ha_pos.ne')).symm
    rw [hmul, mul_smul]
  rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
  calc ‖a‖ * ‖∑ i ∈ S, t i • b.coord i x • b i‖ ≤ ‖a‖ * (K_unc * ‖x‖) :=
        mul_le_mul_of_nonneg_left hunit ha_pos.le
    _ = K_unc * ‖a‖ * ‖x‖ := by ring

end MultiplierBounds

/-- Wrapper type carrying the equivalent constant-1 unconditional norm
`‖ofUncond b x‖ = ⨆ a : {a : ℓ^∞(β, ℂ) // ‖a‖ ≤ 1}, ‖b.multiplier a.1 x‖` associated with an
unconditional Schauder basis `b` of a complex Banach space `X`. -/
@[ext]
structure UnconditionalRenorm {β X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (b : UnconditionalSchauderBasis β ℂ X) where
  /-- Underlying vector in `X`. -/
  toVec : X

/-- Canonical coercion map from `X` into `UnconditionalRenorm b`. -/
def ofUncond {β X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis β ℂ X) (x : X) : UnconditionalRenorm b :=
  ⟨x⟩

namespace UnconditionalRenorm

section RenormGeneral

variable {β X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (b : UnconditionalSchauderBasis β ℂ X)

@[simp] theorem toVec_ofUncond (x : X) : (ofUncond b x).toVec = x := (rfl)
@[simp] theorem ofUncond_toVec (u : UnconditionalRenorm b) : ofUncond b u.toVec = u := (rfl)

theorem toVec_injective : Function.Injective (toVec : UnconditionalRenorm b → X) :=
  fun _ _ h ↦ UnconditionalRenorm.ext h

instance instZero : Zero (UnconditionalRenorm b) := ⟨⟨0⟩⟩
instance instAdd : Add (UnconditionalRenorm b) := ⟨fun u v ↦ ⟨u.toVec + v.toVec⟩⟩
instance instNeg : Neg (UnconditionalRenorm b) := ⟨fun u ↦ ⟨-u.toVec⟩⟩
instance instSub : Sub (UnconditionalRenorm b) := ⟨fun u v ↦ ⟨u.toVec - v.toVec⟩⟩
instance instNSMul : SMul ℕ (UnconditionalRenorm b) := ⟨fun n u ↦ ⟨n • u.toVec⟩⟩
instance instZSMul : SMul ℤ (UnconditionalRenorm b) := ⟨fun n u ↦ ⟨n • u.toVec⟩⟩
instance instSMulComplex : SMul ℂ (UnconditionalRenorm b) := ⟨fun c u ↦ ⟨c • u.toVec⟩⟩

@[simp] theorem toVec_zero : (0 : UnconditionalRenorm b).toVec = 0 := (rfl)
@[simp] theorem toVec_add (u v : UnconditionalRenorm b) :
    (u + v).toVec = u.toVec + v.toVec := (rfl)
@[simp] theorem toVec_neg (u : UnconditionalRenorm b) : (-u).toVec = -u.toVec := (rfl)
@[simp] theorem toVec_sub (u v : UnconditionalRenorm b) :
    (u - v).toVec = u.toVec - v.toVec := (rfl)
@[simp] theorem toVec_smul (c : ℂ) (u : UnconditionalRenorm b) :
    (c • u).toVec = c • u.toVec := (rfl)
@[simp] theorem toVec_nsmul (u : UnconditionalRenorm b) (n : ℕ) :
    (n • u).toVec = n • u.toVec := (rfl)
@[simp] theorem toVec_zsmul (u : UnconditionalRenorm b) (n : ℤ) :
    (n • u).toVec = n • u.toVec := (rfl)

instance instAddCommGroup : AddCommGroup (UnconditionalRenorm b) :=
  Function.Injective.addCommGroup toVec (toVec_injective b) (toVec_zero b) (toVec_add b)
    (toVec_neg b) (toVec_sub b) (toVec_nsmul b) (toVec_zsmul b)

instance instModuleComplex : Module ℂ (UnconditionalRenorm b) :=
  Function.Injective.module ℂ
    ({ toFun := toVec, map_zero' := toVec_zero b, map_add' := toVec_add b } :
      UnconditionalRenorm b →+ X) (toVec_injective b) (toVec_smul b)

private theorem norm_one_le_one : ‖(1 : ℓ^∞(β, ℂ))‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp [lp.infty_coeFn_one]

private instance instNonemptyUnitBall : Nonempty {a : ℓ^∞(β, ℂ) // ‖a‖ ≤ 1} :=
  ⟨⟨1, norm_one_le_one⟩⟩

private theorem norm_multiplier_unitBall_le (a : {a : ℓ^∞(β, ℂ) // ‖a‖ ≤ 1}) (x : X) :
    ‖b.multiplier a.1 x‖ ≤ 4 * max 1 (b.nnNormProjBound : ℝ) * ‖x‖ := by
  calc ‖b.multiplier a.1 x‖ ≤ ‖b.multiplier a.1‖ * ‖x‖ := (b.multiplier a.1).le_opNorm x
    _ ≤ (4 * (b.nnNormProjBound : ℝ) * ‖a.1‖) * ‖x‖ := by gcongr; exact b.norm_multiplier_le a.1
    _ ≤ (4 * max 1 (b.nnNormProjBound : ℝ) * 1) * ‖x‖ := by gcongr; exacts [le_max_right 1 _, a.2]
    _ = 4 * max 1 (b.nnNormProjBound : ℝ) * ‖x‖ := by ring

private theorem bddAbove_multiplier_norm (x : X) :
    BddAbove (Set.range fun a : {a : ℓ^∞(β, ℂ) // ‖a‖ ≤ 1} ↦ ‖b.multiplier a.1 x‖) :=
  ⟨4 * max 1 (b.nnNormProjBound : ℝ) * ‖x‖,
    by rintro _ ⟨a, rfl⟩; exact norm_multiplier_unitBall_le b a x⟩

instance instNorm : Norm (UnconditionalRenorm b) where
  norm u := ⨆ a : {a : ℓ^∞(β, ℂ) // ‖a‖ ≤ 1}, ‖b.multiplier a.1 u.toVec‖

theorem norm_def (u : UnconditionalRenorm b) :
    ‖u‖ = ⨆ a : {a : ℓ^∞(β, ℂ) // ‖a‖ ≤ 1}, ‖b.multiplier a.1 u.toVec‖ := (rfl)

theorem norm_ofUncond_def (x : X) :
    ‖ofUncond b x‖ = ⨆ a : {a : ℓ^∞(β, ℂ) // ‖a‖ ≤ 1}, ‖b.multiplier a.1 x‖ := (rfl)

/-- The unconditional renorming dominates the original norm: `‖x‖ ≤ ‖ofUncond b x‖`. -/
theorem norm_le_norm_ofUncond (x : X) : ‖x‖ ≤ ‖ofUncond b x‖ := by
  rw [norm_ofUncond_def]
  calc ‖x‖ = ‖b.multiplier (1 : ℓ^∞(β, ℂ)) x‖ := by simp
    _ ≤ _ := le_ciSup (bddAbove_multiplier_norm b x) ⟨1, norm_one_le_one⟩

/-- The unconditional renorming is dominated by `4 * max 1 b.nnnormProjBound` times the
original norm. -/
theorem norm_ofUncond_le (x : X) :
    ‖ofUncond b x‖ ≤ 4 * max 1 (b.nnNormProjBound : ℝ) * ‖x‖ :=
  ciSup_le fun a ↦ norm_multiplier_unitBall_le b a x

theorem norm_smul_eq (c : ℂ) (u : UnconditionalRenorm b) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  simp only [norm_def, toVec_smul, map_smul, norm_smul]
  by_cases hc : c = 0
  · simp [hc]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm (ciSup_le fun a ↦ mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_multiplier_norm b u.toVec) a) hc_pos.le) ?_
    rw [← le_div_iff₀' hc_pos]
    refine ciSup_le fun a ↦ (le_div_iff₀' hc_pos).mpr (le_ciSup (by
      obtain ⟨M, hM⟩ := bddAbove_multiplier_norm b u.toVec
      exact ⟨‖c‖ * M, by
        rintro _ ⟨d, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨d, rfl⟩) hc_pos.le⟩) a)

instance instNormedAddCommGroup : NormedAddCommGroup (UnconditionalRenorm b) :=
  let core : NormedSpace.Core ℂ (UnconditionalRenorm b) :=
    { norm_nonneg := fun u ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
      norm_smul := norm_smul_eq b
      norm_triangle := fun u v ↦ by
        simp only [norm_def, toVec_add]
        refine ciSup_le fun a ↦ ?_
        rw [map_add]
        exact (norm_add_le _ _).trans (add_le_add
          (le_ciSup (bddAbove_multiplier_norm b u.toVec) a)
          (le_ciSup (bddAbove_multiplier_norm b v.toVec) a))
      norm_eq_zero_iff := fun u ↦ ⟨fun hu ↦ by
        have hle : ‖u.toVec‖ ≤ 0 := (norm_le_norm_ofUncond b u.toVec).trans_eq hu
        exact UnconditionalRenorm.ext (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))),
        by rintro rfl; simp [norm_def]⟩ }
  NormedAddCommGroup.ofCore core

instance instNormedSpaceComplex : NormedSpace ℂ (UnconditionalRenorm b) :=
  { toModule := inferInstance
    norm_smul_le := fun c u ↦ (norm_smul_eq b c u).le }

private def linearEquiv : X ≃ₗ[ℂ] UnconditionalRenorm b where
  toFun := ofUncond b
  invFun := toVec
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

/-- Topological linear equivalence identifying `X` with `UnconditionalRenorm b`. -/
def equiv : X ≃L[ℂ] UnconditionalRenorm b :=
  (linearEquiv b).toContinuousLinearEquivOfBounds (4 * max 1 (b.nnNormProjBound : ℝ)) 1
    (norm_ofUncond_le b) (fun u ↦ by rw [one_mul]; exact norm_le_norm_ofUncond b u.toVec)

@[simp] theorem equiv_apply (x : X) : equiv b x = ofUncond b x := (rfl)
@[simp] theorem equiv_symm_apply (u : UnconditionalRenorm b) : (equiv b).symm u = u.toVec := (rfl)

instance instCompleteSpace : CompleteSpace (UnconditionalRenorm b) := by
  let e : X ≃ᵤ UnconditionalRenorm b :=
    { (equiv b).toEquiv with
      uniformContinuous_toFun := (equiv b).toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := (equiv b).symm.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mp inferInstance

/-- The original unconditional basis `b` transported to `UnconditionalRenorm b`. -/
def basis : UnconditionalSchauderBasis β ℂ (UnconditionalRenorm b) := b.map (equiv b)

theorem basis_def : basis b = b.map (equiv b) := (rfl)

@[simp] theorem basis_apply (i : β) : basis b i = ofUncond b (b i) := b.map_apply (equiv b) i

@[simp] theorem basis_coord_apply (i : β) (u : UnconditionalRenorm b) :
    (basis b).coord i u = b.coord i u.toVec := b.map_coord_apply (equiv b) i u

/-- Coordinate multipliers on `UnconditionalRenorm b` act via `b.multiplier a` on the underlying
vector. -/
theorem multiplier_basis_apply (a : ℓ^∞(β, ℂ)) (u : UnconditionalRenorm b) :
    (basis b).multiplier a u = ofUncond b (b.multiplier a u.toVec) := by
  have heq : (basis b).multiplier a = ((equiv b : X →L[ℂ] UnconditionalRenorm b).comp
      ((b.multiplier a).comp ((equiv b).symm : UnconditionalRenorm b →L[ℂ] X))) := by
    rw [UnconditionalSchauderBasis.multiplier_eq_iff]; intro i; simp [basis_apply]
  exact DFunLike.congr_fun heq u

/-- **Constant-1 multiplier bound in `UnconditionalRenorm b`**:
`‖(basis b).multiplier a‖ ≤ ‖a‖` for all `a ∈ ℓ^∞(β, ℂ)`. -/
theorem norm_multiplier_le (a : ℓ^∞(β, ℂ)) : ‖(basis b).multiplier a‖ ≤ ‖a‖ := by
  refine ((basis b).multiplier a).opNorm_le_bound (norm_nonneg a) fun u ↦ ?_
  rw [multiplier_basis_apply, norm_ofUncond_def]
  by_cases ha0 : a = 0
  · subst ha0; simp
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  refine ciSup_le fun c ↦ ?_
  let d : ℓ^∞(β, ℂ) := ((‖a‖ : ℂ)⁻¹) • (c.1 * a)
  have hd_norm : ‖d‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun i ↦ by
    change ‖((‖a‖ : ℂ)⁻¹) * (c.1 i * a i)‖ ≤ 1
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    calc ‖a‖⁻¹ * (‖c.1 i‖ * ‖a i‖)
        ≤ ‖a‖⁻¹ * (‖c.1‖ * ‖a‖) := by
          gcongr <;> exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ i
      _ ≤ ‖a‖⁻¹ * (1 * ‖a‖) := by gcongr; exact c.2
      _ = 1 := by rw [one_mul, inv_mul_cancel₀ ha_pos.ne']
  have hca : c.1 * a = (‖a‖ : ℂ) • d := by ext i; simp [d, ha_pos.ne']
  have hmul_comp := congrArg (fun f : X →L[ℂ] X ↦ f u.toVec) (b.multiplier_mul c.1 a)
  rw [ContinuousLinearMap.comp_apply] at hmul_comp
  rw [← hmul_comp, hca, map_smul, smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ha_pos.le]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (bddAbove_multiplier_norm b u.toVec) ⟨d, hd_norm⟩) ha_pos.le

/-- **Constant-1 unconditional projection bound in `UnconditionalRenorm b`**:
`‖(basis b).proj A‖ ≤ 1` for every finite subset `A : Finset β`. -/
theorem norm_proj_le (A : Finset β) : ‖(basis b).proj A‖ ≤ 1 := by
  classical
  let χ : ℓ^∞(β, ℂ) := ⟨fun i : β ↦ if i ∈ A then (1 : ℂ) else 0,
    memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩
  have hχ_norm : ‖χ‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun i ↦ by
    change ‖if i ∈ A then (1 : ℂ) else 0‖ ≤ 1; split_ifs <;> norm_num
  have hproj_eq : (basis b).proj A = (basis b).multiplier χ := by
    symm; rw [UnconditionalSchauderBasis.multiplier_eq_iff]; intro i
    change (basis b).proj A ((basis b) i) = χ i • (basis b) i
    rw [GeneralSchauderBasis.proj_apply_basis_mem]; dsimp [χ]; split_ifs <;> simp
  rw [hproj_eq]
  exact (norm_multiplier_le b χ).trans hχ_norm

/-- Every transported basis vector retains its exact original norm: `‖basis b i‖ = ‖b i‖`. -/
theorem norm_basis (i : β) : ‖basis b i‖ = ‖b i‖ := by
  rw [basis_apply]
  refine le_antisymm ?_ (norm_le_norm_ofUncond b (b i))
  rw [norm_ofUncond_def]
  refine ciSup_le fun c ↦ ?_
  rw [b.multiplier_apply_basis, norm_smul]
  calc ‖c.1 i‖ * ‖b i‖ ≤ ‖c.1‖ * ‖b i‖ :=
        mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c.1 i)
          (norm_nonneg _)
    _ ≤ 1 * ‖b i‖ := mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
    _ = ‖b i‖ := one_mul _

/-- Normalization is preserved under `UnconditionalRenorm`: if `b.IsNormalized`, then
`(basis b).IsNormalized`. -/
theorem isNormalized (hb : b.IsNormalized) : (basis b).IsNormalized := by
  rw [GeneralSchauderBasis.isNormalized_iff] at hb ⊢; intro i; rw [norm_basis, hb i]

end RenormGeneral

/-- **Constant-1 classical Schauder basis bound in `UnconditionalRenorm b`**:
`‖(basis b).toSchauderBasis.proj n‖ ≤ 1` for every `n : ℕ`. -/
theorem norm_toSchauderBasis_proj_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ ℂ X) (n : ℕ) :
    ‖(basis b).toSchauderBasis.proj n‖ ≤ 1 := by
  rw [UnconditionalSchauderBasis.toSchauderBasis_proj]; exact norm_proj_le b (Finset.range n)

end UnconditionalRenorm

universe u

/-- **Constant-1 unconditional renorming existence (`L997` repair)**: Every complex Banach space
`X` with an unconditional Schauder basis `b : UnconditionalSchauderBasis ℕ ℂ X` admits an
equivalent complex Banach space `(Y, equiv : X ≃L[ℂ] Y)` under which the transported basis
`b' := b.map equiv` has multiplier constant `1`, unconditional projection constant `1`, Schauder
basis constant `1`, and identical basis vector norms. -/
theorem exists_unconditional_renorm_constant_one {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ ℂ X) :
    ∃ (Y : Type u) (_instN : NormedAddCommGroup Y) (_instS : NormedSpace ℂ Y)
      (_instC : CompleteSpace Y) (e : X ≃L[ℂ] Y),
      let b' : UnconditionalSchauderBasis ℕ ℂ Y := b.map e
      (∀ a : ℓ^∞(ℕ, ℂ), ‖b'.multiplier a‖ ≤ ‖a‖) ∧ (∀ A : Finset ℕ, ‖b'.proj A‖ ≤ 1) ∧
      (∀ n : ℕ, ‖b'.toSchauderBasis.proj n‖ ≤ 1) ∧ (∀ n : ℕ, ‖b' n‖ = ‖b n‖) :=
  ⟨UnconditionalRenorm b, inferInstance, inferInstance, inferInstance,
    UnconditionalRenorm.equiv b, UnconditionalRenorm.norm_multiplier_le b,
    UnconditionalRenorm.norm_proj_le b, UnconditionalRenorm.norm_toSchauderBasis_proj_le b,
    UnconditionalRenorm.norm_basis b⟩

section RightClosedSelection

private theorem rightClosure_mono {K₁ K₂ : Set ℝ} (h : K₁ ⊆ K₂) :
    rightClosure K₁ ⊆ rightClosure K₂ := by
  rintro x hx; rw [mem_rightClosure_iff] at hx ⊢
  rcases hx with ⟨E, hE_ne, hE_bdd, hEK, rfl⟩; exact ⟨E, hE_ne, hE_bdd, hEK.trans h, rfl⟩

/-- **Lemma `\ref{rcl}` (`L983-985`, `[JiZhang, Lemma 3.7]`)**: Every nonempty right-closed subset
`σ ⊆ ℝ` is the right closure of the range of a sequence `r : ℕ → ℝ` lying inside `σ`. -/
theorem exists_seq_rightClosure_eq {σ : Set ℝ} (hσ_ne : σ.Nonempty) (hσ_rc : IsRightClosed σ) :
    ∃ r : ℕ → ℝ, Set.range r ⊆ σ ∧ rightClosure (Set.range r) = σ := by
  let L : Set ℝ := {x ∈ σ | ∃ p : ℚ, (p : ℝ) < x ∧ (Set.Ioo (p : ℝ) x ∩ σ) = ∅}
  have hL_count : L.Countable := by
    have hL_choose : ∀ x : L, ∃ q : ℚ, ∃ p : ℚ,
        (p : ℝ) < x.1 ∧ (Set.Ioo (p : ℝ) x.1 ∩ σ) = ∅ ∧ (p : ℝ) < q ∧ (q : ℝ) < x.1 := by
      rintro ⟨x, _, p, hpx, hdisj⟩
      obtain ⟨q, hpq, hqx⟩ := exists_rat_btwn hpx; exact ⟨q, p, hpx, hdisj, hpq, hqx⟩
    let f : L → ℚ := fun x ↦ Classical.choose (hL_choose x)
    have hf_inj : Function.Injective f := by
      intro x y hxy; by_contra hne
      have hne_val : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      wlog hlt : x.1 < y.1 generalizing x y
      · exact this hxy.symm (Ne.symm hne) (Ne.symm hne_val)
          ((lt_or_gt_of_ne hne_val).resolve_left hlt)
      obtain ⟨_, _, _, _, hqx⟩ := Classical.choose_spec (hL_choose x)
      obtain ⟨py, _, hdy, hpyq, _⟩ := Classical.choose_spec (hL_choose y)
      have hle : x.1 ≤ (py : ℝ) := not_lt.mp fun hlt' ↦ by
        have hmem : x.1 ∈ Set.Ioo (py : ℝ) y.1 ∩ σ := ⟨⟨hlt', hlt⟩, x.2.1⟩
        rw [hdy] at hmem; exact hmem
      have hlt_q : (f x : ℝ) < (f y : ℝ) := hqx.trans (hle.trans_lt hpyq)
      rw [hxy] at hlt_q; exact lt_irrefl _ hlt_q
    have : Countable L := Function.Injective.countable hf_inj
    exact Set.to_countable L
  let S_int : Set (ℚ × ℚ) := {pq : ℚ × ℚ | (Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ∩ σ).Nonempty}
  let g : S_int → ℝ := fun pq ↦ Classical.choose pq.2
  have hg_mem : ∀ pq : S_int, g pq ∈ Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ∩ σ :=
    fun pq ↦ Classical.choose_spec pq.2
  let W : Set ℝ := Set.range g
  let A : Set ℝ := L ∪ W
  have hA_sub : A ⊆ σ :=
    Set.union_subset (fun _ hx ↦ hx.1) (by rintro _ ⟨pq, rfl⟩; exact (hg_mem pq).2)
  have hleft : ∀ {x}, x ∈ σ → x ∉ L → ∀ {a : ℝ}, a < x → ∃ z ∈ W, a < z ∧ z < x := by
    intro x hxσ hxL a hax
    obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hax
    have hne_Ioo : (Set.Ioo (p : ℝ) x ∩ σ).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; exact hxL ⟨hxσ, p, hpx, hemp⟩
    obtain ⟨y, ⟨hpy, hyx⟩, hyσ⟩ := hne_Ioo
    obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hyx
    have hpq : (p, q) ∈ S_int := ⟨y, ⟨hpy, hyq⟩, hyσ⟩
    have hz_Ioo := (hg_mem ⟨(p, q), hpq⟩).1
    exact ⟨g ⟨(p, q), hpq⟩, ⟨⟨(p, q), hpq⟩, rfl⟩, hap.trans hz_Ioo.1, hz_Ioo.2.trans hqx⟩
  have hA_ne : A.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hσ_ne
    by_cases hx₀L : x₀ ∈ L
    · exact ⟨x₀, Or.inl hx₀L⟩
    · obtain ⟨z, hzW, _⟩ := hleft hx₀ hx₀L (sub_one_lt x₀); exact ⟨z, Or.inr hzW⟩
  obtain ⟨r, hr_eq⟩ := (hL_count.union (Set.countable_range g)).exists_eq_range hA_ne
  refine ⟨r, hr_eq ▸ hA_sub, ?_⟩
  rw [← hr_eq]
  refine le_antisymm (rightClosure_subset_of_isRightClosed hA_sub hσ_rc) fun x hxσ ↦ ?_
  by_cases hxL : x ∈ L
  · exact subset_rightClosure A (Or.inl hxL)
  · let E : Set ℝ := A ∩ Set.Iio x
    have happrox : ∀ ε > 0, ∃ z ∈ E, x - ε < z := fun ε hε ↦ by
      obtain ⟨z, hzW, hxz, hzx⟩ := hleft hxσ hxL (sub_lt_self x hε)
      exact ⟨z, ⟨Or.inr hzW, hzx⟩, hxz⟩
    obtain ⟨z₀, hz₀, _⟩ := happrox 1 zero_lt_one
    have hE_ne : E.Nonempty := ⟨z₀, hz₀⟩
    have hE_bdd : BddAbove E := ⟨x, fun _ hy ↦ hy.2.le⟩
    rw [mem_rightClosure_iff]
    refine ⟨E, hE_ne, hE_bdd, Set.inter_subset_left, le_antisymm
      (csSup_le hE_ne fun _ hy ↦ hy.2.le) (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩
    obtain ⟨z, hzE, hxz⟩ := happrox ε hε; linarith [le_csSup hE_bdd hzE]

/-- 1-indexed variant of Lemma `\ref{rcl}` (`L983-985`): there exists `r : ℕ → ℝ` with
`r n ∈ σ` for all `n ≥ 1` whose image `{r n | n ≥ 1}` has right closure `σ`. -/
theorem exists_seq_rightClosure_eq_one_based {σ : Set ℝ} (hσ_ne : σ.Nonempty)
    (hσ_rc : IsRightClosed σ) :
    ∃ r : ℕ → ℝ, (∀ n ≥ 1, r n ∈ σ) ∧ rightClosure {x : ℝ | ∃ n ≥ 1, r n = x} = σ := by
  obtain ⟨q, hq_sub, hq_rc⟩ := exists_seq_rightClosure_eq hσ_ne hσ_rc
  refine ⟨fun n ↦ q (n - 1), fun n _ ↦ hq_sub ⟨n - 1, rfl⟩, ?_⟩
  have hset : {x : ℝ | ∃ n ≥ 1, q (n - 1) = x} = Set.range q := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨n, _, h⟩ ↦ ⟨n - 1, h⟩, fun ⟨k, h⟩ ↦ ⟨k + 1, Nat.le_add_left 1 k, by simpa⟩⟩
  rwa [hset]

/-- Section-4 sequence selection (`L990`): for a right-closed subset `σ ⊆ [0, 1]` containing `1`,
there exists a sequence `r : ℕ → [0, 1]` with `r 0 = 1` such that `rightClosure {√(r n)} = σ`. -/
theorem exists_seq_sqrt_rightClosure_eq {σ : Set ℝ} (hσ_sub : σ ⊆ Set.Icc 0 1)
    (hσ_rc : IsRightClosed σ) (h1 : (1 : ℝ) ∈ σ) :
    ∃ r : ℕ → ℝ, r 0 = 1 ∧ (∀ n : ℕ, r n ∈ Set.Icc 0 1) ∧
      rightClosure (Set.range fun n : ℕ ↦ Real.sqrt (r n)) = σ := by
  obtain ⟨q₀, hq₀_sub, hq₀_rc⟩ := exists_seq_rightClosure_eq ⟨1, h1⟩ hσ_rc
  let q : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | k + 1 => q₀ k
  have hq_mem : ∀ n : ℕ, q n ∈ σ := by rintro (_ | k); exacts [h1, hq₀_sub ⟨k, rfl⟩]
  have hq_rc : rightClosure (Set.range q) = σ := by
    refine le_antisymm (rightClosure_subset_of_isRightClosed
      (by rintro _ ⟨n, rfl⟩; exact hq_mem n) hσ_rc) ?_
    rw [← hq₀_rc]; exact rightClosure_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩)
  let r : ℕ → ℝ := fun n ↦ (q n) ^ 2
  have hr_sqrt : (fun n : ℕ ↦ Real.sqrt (r n)) = q :=
    funext fun n ↦ Real.sqrt_sq (hσ_sub (hq_mem n)).1
  refine ⟨r, by simp [r, q], fun n ↦ ?_, by simpa [hr_sqrt] using hq_rc⟩
  obtain ⟨h0, h1'⟩ := hσ_sub (hq_mem n); exact ⟨sq_nonneg (q n), by nlinarith⟩

end RightClosedSelection

end Papers.arxiv_2607_01614
