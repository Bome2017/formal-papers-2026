module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Hung Le, "Breaking ACDGV MinRank
   Gabidulin encryption schemes over matrix codes", arXiv:2608.03328 (v2),
   https://arxiv.org/abs/2608.03328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03328.HybridExtraction
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Orbit Probability, Macaulay Dimension Bounds, and Random-Subspace Analysis

Formalizes Section 6 (`article_asiacrypt.tex:1242-1479`) of *Breaking ACDGV MinRank Gabidulin
encryption schemes over matrix codes* (`arXiv:2608.03328v2`), plus the counterexample and sharp
repair for `prop:dimA_upper`:
* Orbit subfield containment, period divisibility, and rank bounds
  (`orbit_subfield_mem_frobeniusPow`, `orbit_period_dvd_finrank`,
  `rank_rowCompOfVec_le_of_mem_frobeniusPow`).
* Hidden orbit full rank and Macaulay dimension lower bounds (`prop_frobenius_orbit_full_rank`,
  `prop_dimA_lower_rank`, `prop_dimA_lower_finrank`, `prop_dimA_lower_exists_finrank`).
* Prime-degree orbit decomposition (`prime_orbit_decomposition`,
  `projectiveRankOneSolutions_prime_card_eq`), fixed-point bijection
  (`fixedPoints_projectiveRankOneSolutions_equiv`), Segre count (`natCard_rankOneLines_eq`),
  and deterministic `prop:dimA_upper` reduction bridges
  (`card_projectiveRankOneSolutions_gt_iff_rationalRankOneCount_pos`,
  `finrank_quotient_gt_of_rationalRankOneCount_pos`,
  `finrank_quotient_gt_iff_rationalRankOneCount_pos`).
* Random-subspace expectation, Markov bound, sharp repair, and `𝔽_2` counterexample
  (`expected_rationalRankOne_eq`, `markov_prob_rationalRankOne_pos`,
  `expected_rationalRankOne_le_sharp`, `prob_dimA_gt_of_randomSubspace_le_sharp`,
  `prop_dimA_upper_counterexample`, `not_prop_dimA_upper_unadjusted`).

## Source correspondence
* `article_asiacrypt.tex`: Section 6 (`\label{sec:prob_rank_def_U}`,
  lines 1242–1479), `\label{prop:dimA_upper}`.

## Formalization notes
* `prop:dimA_upper` (`article_asiacrypt.tex:1374-1381, 1439-1478`): omits `(q / (q - 1)) ^ 2` when
  passing from `((q^a - 1)(q^b - 1)) / (q - 1)^2` to `q^(a + b - 2)`, failing at `q = 2, k = 2,
  m = 3, ℓ₁ = 0` (`k < m`, `𝔼[a₁] = 49 / 73 > 1 / 4` and `Pr[a₁ ≥ 1] ≥ 379603 / 788035 > 1 / 4`).
-/

open scoped Matrix Finset
public section
namespace Papers.arxiv_2608_03328
section OrbitSubfieldAndRankBound
section FrobeniusMatrixAndSubfields
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
/-- Zeroth Frobenius matrix power is the identity (`article_asiacrypt.tex:160-161`). -/
@[simp] theorem frobPowMat_zero {μ ν : Type*} (M : Matrix μ ν E) : frobPowMat F 0 M = M := by
  ext r c; simp
/-- Composition law for Frobenius matrix powers (`article_asiacrypt.tex:160-161`). -/
@[simp] theorem frobPowMat_add {μ ν : Type*} (i j : ℕ) (M : Matrix μ ν E) :
    frobPowMat F (i + j) M = frobPowMat F i (frobPowMat F j M) := by
  ext r c; simp only [frobPowMat_apply, ← pow_mul, ← pow_add, add_comm]
/-- Scalar multiplication law for Frobenius matrix powers. -/
@[simp] theorem frobPowMat_smul {μ ν : Type*} (i : ℕ) (c : E) (M : Matrix μ ν E) :
    frobPowMat F i (c • M) = (c ^ Fintype.card F ^ i) • frobPowMat F i M := by
  ext r s; simp [mul_pow]
/-- Frobenius matrix power distributes over outer products `vecMulVec h u`. -/
@[simp] theorem frobPowMat_vecMulVec {μ ν : Type*} (i : ℕ) (h : μ → E) (u : ν → E) :
    frobPowMat F i (Matrix.vecMulVec h u) =
      Matrix.vecMulVec (frobPowVec F i h) (frobPowVec F i u) := by
  ext r c; simp [Matrix.vecMulVec_apply, mul_pow]
/-- Entrywise Frobenius preserves matrix rank (`article_asiacrypt.tex:1268-1273`). -/
theorem rank_frobPowMat {μ ν : Type*} [Finite μ] [Fintype ν] (i : ℕ) (M : Matrix μ ν E) :
    (frobPowMat F i M).rank = M.rank := by
  rw [frobPowMat_def]
  exact RankMetric.rank_map_ringHom (FiniteField.frobeniusAlgHom F E ^ i : E →ₐ[F] E).toRingHom M
private lemma frobPowMat_finrank_eq_self [Finite E] {μ ν : Type*} (M : Matrix μ ν E) :
    frobPowMat F (Module.finrank F E) M = M := by
  let _ := Fintype.ofFinite E; ext r c
  rw [frobPowMat_apply, ← show Fintype.card E = Fintype.card F ^ Module.finrank F E by
    simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := E),
    FiniteField.pow_card]
/-- If `W = h uᵀ` (`h ≠ 0`, `u s₀ ≠ 0`) satisfies `σ^d(W) = λ W`, then all entry ratios
`u s / u s₀` lie in `IntermediateField.frobeniusPow F E (Nat.gcd d m)`
(`lem:orbit_subfield`, `article_asiacrypt.tex:1286-1296`). -/
theorem orbit_subfield_mem_frobeniusPow [Finite E] {μ ν : Type*} {h : μ → E} {u : ν → E}
    {W : Matrix μ ν E} (hW : W = Matrix.vecMulVec h u) (hh : h ≠ 0) {s₀ : ν} (hs₀ : u s₀ ≠ 0)
    {d m : ℕ} (hm : Module.finrank F E = m) {lam : Eˣ} (hfrob : frobPowMat F d W = lam.1 • W) :
    ∀ s : ν, u s / u s₀ ∈ IntermediateField.frobeniusPow F E (Nat.gcd d m) := by
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hh
  have he s : h r₀ ^ Fintype.card F ^ d * u s ^ Fintype.card F ^ d = lam.1 * h r₀ * u s := by
    simpa [hW, frobPowMat_apply, Matrix.vecMulVec_apply, mul_pow, mul_assoc] using
      congr_fun (congr_fun hfrob r₀) s
  intro s
  rw [← hm, ← IntermediateField.frobeniusPow_eq_gcd d, IntermediateField.mem_frobeniusPow,
    Nat.card_eq_fintype_card, div_pow, div_eq_iff (pow_ne_zero _ hs₀), div_mul_eq_mul_div,
    eq_div_iff hs₀]
  exact mul_left_cancel₀ (pow_ne_zero _ hr₀) (by
    calc h r₀ ^ Fintype.card F ^ d * (u s ^ Fintype.card F ^ d * u s₀)
        = lam.1 * h r₀ * u s * u s₀ := by rw [← mul_assoc, he s]
      _ = h r₀ ^ Fintype.card F ^ d * (u s * u s₀ ^ Fintype.card F ^ d) := by
          rw [mul_right_comm _ (u s), ← he s₀]; ring)
/-- Minimal positive `d` with `σ^d(W) = λ W` divides `[E : F]`
(`lem:orbit_subfield`, `article_asiacrypt.tex:1294-1296`). -/
theorem orbit_period_dvd_finrank [Finite E] {μ ν : Type*} (W : Matrix μ ν E) {d : ℕ}
    (hd_pos : 0 < d) (hd_sat : ∃ lam : Eˣ, frobPowMat F d W = lam.1 • W)
    (hd_min : ∀ d' : ℕ, 0 < d' → d' < d → ¬ ∃ lam : Eˣ, frobPowMat F d' W = lam.1 • W) :
    d ∣ Module.finrank F E := by
  obtain ⟨lam, hlam⟩ := hd_sat; let q := Module.finrank F E / d; let r := Module.finrank F E % d
  have hmul k : ∃ μk : Eˣ, frobPowMat F (d * k) W = μk.1 • W := by
    induction k with | zero => exact ⟨1, by simp⟩ | succ k ih =>
      obtain ⟨μk, hμk⟩ := ih; refine ⟨μk ^ Fintype.card F ^ d * lam, ?_⟩
      rw [mul_add, mul_one, add_comm, frobPowMat_add, hμk, frobPowMat_smul, hlam, smul_smul]; rfl
  obtain ⟨μq, hμq⟩ := hmul q
  have hW_rem : W = (μq.1 ^ Fintype.card F ^ r) • frobPowMat F r W := by
    conv_lhs => rw [← frobPowMat_finrank_eq_self W (F := F), ← show r + d * q = Module.finrank F E
      by simpa [add_comm] using Nat.div_add_mod (Module.finrank F E) d,
      frobPowMat_add, hμq, frobPowMat_smul]
  exact Nat.dvd_of_mod_eq_zero <| by_contra fun hr0 ↦ hd_min r (Nat.pos_of_ne_zero hr0)
    (Nat.mod_lt _ hd_pos) ⟨(μq ^ Fintype.card F ^ r)⁻¹, by
      conv_rhs => rw [hW_rem, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul]⟩
end FrobeniusMatrixAndSubfields
private lemma rowCompOfVec_eq {F E : Type*} [Field F] [Field E] [Algebra F E] {m b : ℕ}
    (γ : Module.Basis (Fin m) F E) (u : Fin b → E) :
    rowCompOfVec γ u = RankMetric.basisCoordMatrix γ u :=
  Matrix.ext fun _ _ ↦ by rw [rowCompOfVec_apply, RankMetric.basisCoordMatrix_apply]
/-- **Subfield Rank Bound** (`Lemma lem:rankU_le_d`,
`article_asiacrypt.tex:1314-1319`): if every entry of `u` lies in `frobeniusPow F E d`
(`d ∣ [E : F]`), then `(rowCompOfVec γ u).rank ≤ d`. -/
theorem rank_rowCompOfVec_le_of_mem_frobeniusPow {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] {m b d : ℕ} (γ : Module.Basis (Fin m) F E) (u : Fin b → E)
    (hd : d ∣ Module.finrank F E) (hu : ∀ s : Fin b, u s ∈ IntermediateField.frobeniusPow F E d) :
    (rowCompOfVec γ u).rank ≤ d := by
  have _ : Module.Finite F E := .of_basis γ; have _ : Finite E := Module.finite_of_finite F
  rw [rowCompOfVec_eq, RankMetric.rank_basisCoordMatrix, RankMetric.vectorRankWeight_def]
  exact (Submodule.finrank_mono
      (t := (IntermediateField.frobeniusPow F E d).toSubalgebra.toSubmodule)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu))).trans_eq
    (IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := E) hd)
/-- Scaling by nonzero `c : E` and entrywise Frobenius preserve `rank(rowCompOfVec γ u)`. -/
theorem rank_rowCompOfVec_smul_frobPowVec {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m b : ℕ} (γ : Module.Basis (Fin m) F E) [Finite E] (i : ℕ) {c : E}
    (hc : c ≠ 0) (u : Fin b → E) :
    (rowCompOfVec γ (c • frobPowVec F i u)).rank = (rowCompOfVec γ u).rank := by
  let σ := FiniteField.frobeniusAlgHom F E ^ i
  let φ : E ≃ₗ[F] E := (LinearEquiv.ofBijective σ.toLinearMap
    (Finite.injective_iff_bijective.mp σ.injective)).trans
    ((LinearEquiv.smulOfNeZero E E c hc).restrictScalars F)
  have hrange : Set.range (c • frobPowVec F i u) = (φ : E →ₗ[F] E) '' Set.range u := by
    ext x; simp only [Set.mem_range, Set.mem_image, Pi.smul_apply, smul_eq_mul, frobPowVec_def]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨u s, ⟨s, rfl⟩, hs⟩, fun ⟨y, ⟨s, hy⟩, hxy⟩ ↦ ⟨s, hy ▸ hxy⟩⟩
  rw [rowCompOfVec_eq, rowCompOfVec_eq, RankMetric.rank_basisCoordMatrix,
    RankMetric.rank_basisCoordMatrix, RankMetric.vectorRankWeight_def,
    RankMetric.vectorRankWeight_def, hrange, ← Submodule.map_span (φ : E →ₗ[F] E)]
  exact LinearEquiv.finrank_map_eq φ _
/-- Entrywise Frobenius preserves the `F`-rank of `rowCompOfVec γ u`. -/
theorem rank_rowCompOfVec_frobPowVec {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m b : ℕ} (γ : Module.Basis (Fin m) F E) [Finite E] (i : ℕ) (u : Fin b → E) :
    (rowCompOfVec γ (frobPowVec F i u)).rank = (rowCompOfVec γ u).rank := by
  simpa using rank_rowCompOfVec_smul_frobPowVec γ i (one_ne_zero (α := E)) u
private lemma exists_chartEmb_eq {ρ : ℕ} {t₀ t : Fin ρ} (ht : t ≠ t₀) :
    ∃ i : Fin (ρ - 1), chartEmb t₀ i = t :=
  let ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card (fun i : Fin (ρ - 1) ↦
    (⟨chartEmb t₀ i, chartEmb_ne t₀ i⟩ : {s : Fin ρ // s ≠ t₀}))).mpr
    ⟨fun _ _ h ↦ (chartEmb t₀).injective (congrArg Subtype.val h),
      by rw [Fintype.card_fin, Fintype.card_subtype_compl]; simp [Fintype.card_fin]⟩).2 ⟨t, ht⟩
  ⟨i, congrArg Subtype.val hi⟩
private lemma insertChart_inv_smul {E : Type*} [Field E] {ρ : ℕ} {t₀ : Fin ρ} {α : Fin ρ → E}
    (ht₀ : α t₀ ≠ 0) :
    insertChart t₀ (1 : E) (fun i ↦ (α t₀)⁻¹ * α (chartEmb t₀ i)) = (α t₀)⁻¹ • α := by
  ext t; by_cases h : t = t₀; · subst h; simp [inv_mul_cancel₀ ht₀]
  · obtain ⟨i, rfl⟩ := exists_chartEmb_eq h; simp
private lemma frobPowVec_insertChart_one {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {ρ : ℕ} (t₀ : Fin ρ) (i : ℕ) (p : Fin (ρ - 1) → E) :
    frobPowVec F i (insertChart t₀ (1 : E) p) = insertChart t₀ (1 : E) (frobPowVec F i p) := by
  ext t; by_cases h : t = t₀; · subst h; simp
  · obtain ⟨j, rfl⟩ := exists_chartEmb_eq h; simp
private lemma kernelMatrixCombo_smul {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a b ρ : ℕ} (K : Fin ρ → Matrix (Fin a) (Fin b) F) (c : E) (α : Fin ρ → E) :
    kernelMatrixCombo K (c • α) = c • kernelMatrixCombo K α := by
  ext r s; simp [kernelMatrixCombo_apply, Finset.mul_sum, mul_assoc]
private lemma rank_smul_of_ne_zero {K : Type*} [Field K] {a b : ℕ} {c : K} (hc : c ≠ 0)
    (W : Matrix (Fin a) (Fin b) K) : (c • W).rank = W.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)
private lemma pstar_zeroLocus_of_vecMulVec {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a b0 ρ : ℕ} {K : Fin ρ → Matrix (Fin a) (Fin b0) F} {t₀ : Fin ρ}
    {hstar : Fin a → E} {ustar : Fin b0 → E} {αstar : Fin ρ → E} (ht₀ : αstar t₀ ≠ 0)
    (hW : kernelMatrixCombo K αstar = Matrix.vecMulVec hstar ustar) :
    (fun i ↦ (αstar t₀)⁻¹ * αstar (chartEmb t₀ i)) ∈
      MvPolynomial.zeroLocus E (affineMinorIdeal K t₀) := by
  rw [mem_zeroLocus_affineMinorIdeal_iff, insertChart_inv_smul ht₀, kernelMatrixCombo_smul, hW,
    rank_smul_of_ne_zero (inv_ne_zero ht₀)]; exact Matrix.rank_vecMulVec_le hstar ustar
private lemma exists_colExpand_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m b : ℕ} (γ : Module.Basis (Fin m) F E) {U : Matrix (Fin m) (Fin b) F} (hU : U.rank = m) :
    ∃ s₀, colExpand γ U s₀ ≠ 0 := by
  have _ := Module.Finite.of_basis γ; have hm : 0 < m := (show Module.finrank F E = m by
    rw [Module.finrank_eq_card_basis γ, Fintype.card_fin]) ▸ Module.finrank_pos
  refine Function.ne_iff.mp fun h0 ↦ ?_
  have hUzero : U = 0 := (show RankMetric.basisCoordMatrix γ (fun _ ↦ (0 : E)) = U by
    simpa [h0] using basisCoordMatrix_colExpand γ U).symm.trans (Matrix.ext fun i s ↦ by
      rw [RankMetric.basisCoordMatrix_apply, map_zero, Finsupp.zero_apply, Matrix.zero_apply])
  rw [hUzero, Matrix.rank_zero] at hU; omega
private lemma inj_frobPowVec_of_rank_eq {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {a b0 ρ m : ℕ} (γ : Module.Basis (Fin m) F E)
    {K : Fin ρ → Matrix (Fin a) (Fin b0) F} {t₀ : Fin ρ}
    {Ustar : Matrix (Fin m) (Fin b0) F} (hUstar : Ustar.rank = m)
    {hstar : Fin a → E} (hhstar : hstar ≠ 0) {αstar : Fin ρ → E} (ht₀ : αstar t₀ ≠ 0)
    (hW : kernelMatrixCombo K αstar = Matrix.vecMulVec hstar (colExpand γ Ustar)) :
    Function.Injective (fun i : Fin m ↦
      frobPowVec F i.1 (fun j ↦ (αstar t₀)⁻¹ * αstar (chartEmb t₀ j))) := by
  have _ : Module.Finite F E := .of_basis γ; have _ : Finite E := Module.finite_of_finite F
  have hm_eq : Module.finrank F E = m := by rw [Module.finrank_eq_card_basis γ, Fintype.card_fin]
  let ustar := colExpand γ Ustar; let Wstar := Matrix.vecMulVec hstar ustar
  obtain ⟨s₀, hs₀⟩ := exists_colExpand_ne_zero γ hUstar
  let pstar : Fin (ρ - 1) → E := fun i ↦ (αstar t₀)⁻¹ * αstar (chartEmb t₀ i)
  have hstep (a' b' : Fin m) (hab : a'.1 < b'.1)
      (heq : frobPowVec F a'.1 pstar = frobPowVec F b'.1 pstar) : False := by
    let d := b'.1 - a'.1; have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
    have hfrob_p : frobPowVec F d pstar = pstar := by
      have hadd : frobPowVec F a'.1 (frobPowVec F d pstar) = frobPowVec F a'.1 pstar := by
        rw [← frobPowVec_add, show a'.1 + d = b'.1 by omega, ← heq]
      ext s; exact (FiniteField.frobeniusAlgHom F E ^ a'.1).injective <| by
        simpa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card,
          frobPowVec_apply] using congrFun hadd s
    have hfrob_W : frobPowMat F d ((αstar t₀)⁻¹ • Wstar) = (αstar t₀)⁻¹ • Wstar := by
      dsimp only [Wstar, ustar]; rw [← hW, ← kernelMatrixCombo_smul, ← insertChart_inv_smul ht₀,
        kernelMatrixCombo_frobPowVec, frobPowVec_insertChart_one, hfrob_p]
    rw [frobPowMat_smul] at hfrob_W
    have hfrob_W' := congrArg (fun M ↦ (αstar t₀ ^ Fintype.card F ^ d) • M) hfrob_W
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ ht₀, one_pow, one_smul, smul_smul] at hfrob_W'
    let lam : Eˣ := Units.mk0 (αstar t₀ ^ Fintype.card F ^ d * (αstar t₀)⁻¹)
      (mul_ne_zero (pow_ne_zero _ ht₀) (inv_ne_zero ht₀))
    have hmem := orbit_subfield_mem_frobeniusPow (W := Wstar) rfl hhstar hs₀ hm_eq hfrob_W'
      (d := d) (lam := lam)
    have hle := rank_rowCompOfVec_le_of_mem_frobeniusPow γ ((ustar s₀)⁻¹ • ustar)
      ((Nat.gcd_dvd_right d m).trans (dvd_of_eq hm_eq.symm)) fun s ↦ by
        simpa [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hmem s
    have h2 : (rowCompOfVec γ ((ustar s₀)⁻¹ • ustar)).rank = m := by
      have h3 := rank_rowCompOfVec_smul_frobPowVec γ 0 (inv_ne_zero hs₀) ustar
      rwa [frobPowVec_zero, rowCompOfVec_eq γ ustar, basisCoordMatrix_colExpand, hUstar] at h3
    rw [h2] at hle; have := Nat.gcd_le_left m hd_pos; have := b'.isLt; omega
  exact fun i j hij ↦ Fin.ext <| by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    exacts [(hstep i j h hij).elim, h, (hstep j i h hij.symm).elim]
/-- Unconditional Cardinal-rank lower bound from `m` distinct zeros of `I`: guards Mathlib's
totalized `Module.finrank = 0` on infinite-dimensional quotients
(`article_asiacrypt.tex:1356-1357`). -/
theorem rank_quotient_ge_of_inj_zeroLocus {F K σ : Type*} [Field F] [Field K] [Algebra F K]
    (I : Ideal (MvPolynomial σ F)) {m : ℕ} {x : Fin m → (σ → K)}
    (hinj : Function.Injective x) (hmem : ∀ i : Fin m, x i ∈ MvPolynomial.zeroLocus K I) :
    (m : Cardinal) ≤ Module.rank F (MvPolynomial σ F ⧸ I) := by
  by_cases hfin : Module.Finite F (MvPolynomial σ F ⧸ I)
  · rw [← Module.finrank_eq_rank]
    exact_mod_cast MvPolynomial.finrank_quotient_ge_of_inj_zeroLocus I hinj hmem
  · exact Cardinal.natCast_lt_aleph0.le.trans <| by
      by_contra hlt; push Not at hlt; exact hfin (Module.rank_lt_aleph0_iff.mp hlt)
/-- **Hidden Frobenius Orbit and Full-Rank Preservation** (`prop:frobenius_orbit_full_rank`,
`article_asiacrypt.tex:1331-1369`): for valid `V`, spanning basis `c`, and kernel basis `b`, the
hidden rank-1 matrix `W*` generates an orbit of size `m = Module.finrank F E` giving `m` distinct
zeros of `affineMinorIdeal K t₀` and `m` projectively distinct matrices, every nonzero orbit
multiple giving full rank `m` in `U`. -/
theorem prop_frobenius_orbit_full_rank {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ ρ : ℕ} (γ : Module.Basis (Fin m) F E)
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    (hc : Submodule.span F (Set.range c) = C)
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} (hV : IsValidColComp F E k m n ℓ₁ ℓ₂ C V)
    (b : Module.Basis (Fin ρ) F (kerSystemF c V)) :
    let K := kernelBasisMat (fun t ↦ (b t).1)
    ∃ (Ustar : Matrix (Fin m) (Fin (m + ℓ₁)) F) (hstar : Fin (k + 1) → E)
      (αstar : Fin ρ → E) (t₀ : Fin ρ) (pstar : Fin (ρ - 1) → E),
      Ustar.rank = m ∧ hstar ≠ 0 ∧ αstar ≠ 0 ∧ αstar t₀ ≠ 0 ∧
      kernelMatrixCombo K αstar = Matrix.vecMulVec hstar (colExpand γ Ustar) ∧
      vecMat (k + 1) (m + ℓ₁) (kernelMatrixCombo K αstar) ∈ kerSystemE (E := E) c V ∧
      insertChart t₀ (1 : E) pstar = (αstar t₀)⁻¹ • αstar ∧
      (∀ i : ℕ, frobPowVec F i pstar ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀)) ∧
      Function.Injective (fun i : Fin m ↦ frobPowVec F i.1 pstar) ∧
      (∀ i j : Fin m, ∀ lam : Eˣ, frobPowMat F i.1 (kernelMatrixCombo K αstar) =
        lam.1 • frobPowMat F j.1 (kernelMatrixCombo K αstar) → i = j) ∧
      (∀ (i : Fin m) (s : E), s ≠ 0 → s • frobPowMat F i.1 (kernelMatrixCombo K αstar) =
        Matrix.vecMulVec (s • frobPowVec F i.1 hstar) (frobPowVec F i.1 (colExpand γ Ustar)) ∧
        (rowCompOfVec γ (frobPowVec F i.1 (colExpand γ Ustar))).rank = m ∧
        (rowCompOfVec γ (s • frobPowVec F i.1 (colExpand γ Ustar))).rank = m) := by
  have _ : Module.Finite F E := .of_basis γ; have _ : Finite E := Module.finite_of_finite F
  let K := kernelBasisMat (fun t ↦ (b t).1)
  obtain ⟨Ustar, hstar, hUstar_rk, hhstar_ne, hhyp⟩ :
      ∃ (Ustar : Matrix (Fin m) (Fin (m + ℓ₁)) F) (hstar : Fin (k + 1) → E),
        Ustar.rank = m ∧ hstar ≠ 0 ∧ ∀ M ∈ C, hstar ⬝ᵥ colExpand γ (Ustar * M * V) = 0 := by
    rw [isValidColComp_def] at hV; rcases hV with ⟨_, U₀, γ₀, g₀, hU₀_rk, hg₀_li, heq₀⟩
    obtain ⟨Lγ, hLγ⟩ := leftEquiv_matrixGabidulinCode γ γ₀ g₀ k
    obtain ⟨L, -, hstar, hhstar_ne, hset, -⟩ := prop_main_prop_quotient C U₀ V γ hg₀_li
      (isMatrixCodeEquiv_trans heq₀ (isMatrixCodeEquiv_symm
        (by rw [isMatrixCodeEquiv_def]; exact ⟨Lγ, 1, by simpa using hLγ⟩)))
    have hLU_rk : (L.val * U₀).rank = m := le_antisymm ((Matrix.rank_mul_le_right _ _).trans_eq
      hU₀_rk) (by have h1 := Matrix.rank_mul_le_right L⁻¹.val (L.val * U₀)
                  rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
                    Units.val_one, Matrix.one_mul, hU₀_rk] at h1)
    exact ⟨L.val * U₀, hstar, hLU_rk, hhstar_ne, fun M hM ↦ (Set.ext_iff.mp hset _).mp
      ⟨L.val * U₀ * M * V, mem_compressedCode_iff.mpr ⟨M, hM, rfl⟩, rfl⟩⟩
  let ustar := colExpand γ Ustar; let Wstar := Matrix.vecMulVec hstar ustar
  have hW_ker : vecMat (k + 1) (m + ℓ₁) Wstar ∈ kerSystemE (E := E) c V :=
    (mem_kerSystemE_iff).mpr ((hyperplane_eq_systemMatrix_iff γ c Ustar V hstar).mp
      fun i ↦ hhyp (c i) (hc ▸ Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨αstar, hαstar, -⟩ := (mem_kerSystemE_iff_existsUnique_kernelMatrixCombo b
    (vecMat (k + 1) (m + ℓ₁) Wstar)).mp hW_ker; rw [matVec_vecMat] at hαstar
  obtain ⟨s₀, hs₀⟩ := exists_colExpand_ne_zero γ hUstar_rk
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hhstar_ne
  have hαstar_ne : αstar ≠ 0 := fun h0 ↦ mul_ne_zero hr₀ hs₀ (by
    have hW0 : Wstar = 0 := by rw [hαstar, h0]; ext r c; simp [kernelMatrixCombo_apply]
    simpa [Wstar, ustar, Matrix.vecMulVec_apply] using congr_fun (congr_fun hW0 r₀) s₀)
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hαstar_ne
  let pstar : Fin (ρ - 1) → E := fun i ↦ (αstar t₀)⁻¹ * αstar (chartEmb t₀ i)
  have hp_inj := inj_frobPowVec_of_rank_eq γ hUstar_rk hhstar_ne ht₀ hαstar.symm
  have hmat_proj (i j : Fin m) (lam : Eˣ) (hij : frobPowMat F i.1 (kernelMatrixCombo K αstar) =
      lam.1 • frobPowMat F j.1 (kernelMatrixCombo K αstar)) : i = j := by
    have hK_E : LinearIndependent E
        (fun t ↦ vecMat (k + 1) (m + ℓ₁) ((K t).map (algebraMap F E))) := by
      have hv : (fun t ↦ vecMat (k + 1) (m + ℓ₁) (K t)) = fun t ↦ (b t).1 := funext fun t ↦
        funext fun idx ↦ by
          dsimp [K]; rw [vecMat_def, kernelBasisMat_apply, finProdFinEquiv.apply_symm_apply]
      convert (linearIndependent_algebraMap_comp_iff (R := F) (S := E)
        (v := fun t ↦ vecMat (k + 1) (m + ℓ₁) (K t))).mpr
        (hv ▸ b.linearIndependent.map' (kerSystemF c V).subtype (Submodule.ker_subtype _)) using 1
      ext t idx; simp [vecMat_def]
    have hfc r : frobPowMat F r (kernelMatrixCombo K αstar) = (αstar t₀ ^ Fintype.card F ^ r) •
        kernelMatrixCombo K (insertChart t₀ (1 : E) (frobPowVec F r pstar)) := by
      have hα : αstar = αstar t₀ • insertChart t₀ (1 : E) pstar := by
        rw [insertChart_inv_smul ht₀, smul_smul, mul_inv_cancel₀ ht₀, one_smul]
      conv_lhs => rw [hα, kernelMatrixCombo_smul, frobPowMat_smul, kernelMatrixCombo_frobPowVec,
        frobPowVec_insertChart_one]
    rw [hfc i.1, hfc j.1, smul_smul] at hij
    let μ := (αstar t₀ ^ Fintype.card F ^ i.1)⁻¹ * (lam.1 * αstar t₀ ^ Fintype.card F ^ j.1)
    have hin_combo : kernelMatrixCombo K (insertChart t₀ (1 : E) (frobPowVec F i.1 pstar)) =
        kernelMatrixCombo K (μ • insertChart t₀ (1 : E) (frobPowVec F j.1 pstar)) := by
      rw [kernelMatrixCombo_smul]; simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht₀),
        one_smul] using congrArg (fun M ↦ (αstar t₀ ^ Fintype.card F ^ i.1)⁻¹ • M) hij
    have hin_vec : insertChart t₀ (1 : E) (frobPowVec F i.1 pstar) =
        μ • insertChart t₀ (1 : E) (frobPowVec F j.1 pstar) := funext fun t ↦ sub_eq_zero.mp <|
      Fintype.linearIndependent_iff.mp hK_E _ (by
        have hv α : vecMat (k + 1) (m + ℓ₁) (kernelMatrixCombo K α) =
            ∑ s, α s • vecMat (k + 1) (m + ℓ₁) ((K s).map (algebraMap F E)) := by
          ext idx; simp [vecMat_def, kernelMatrixCombo_apply]
        have h1 := congrArg (vecMat (k + 1) (m + ℓ₁)) hin_combo
        rw [hv, hv, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
        simpa only [Pi.sub_apply, ← sub_smul] using h1) t
    exact hp_inj (funext fun s ↦ by simpa [show μ = 1 from by simpa using
      (congr_fun hin_vec t₀).symm] using congr_fun hin_vec (chartEmb t₀ s))
  refine ⟨Ustar, hstar, αstar, t₀, pstar, hUstar_rk, hhstar_ne, hαstar_ne, ht₀, hαstar.symm,
    hαstar ▸ hW_ker, insertChart_inv_smul ht₀, fun i ↦ zeroLocus_affineMinorIdeal_frobPow K t₀ i
      (pstar_zeroLocus_of_vecMulVec ht₀ hαstar.symm), hp_inj, hmat_proj, fun i s hs ↦
    ⟨by rw [← hαstar]; ext r c; simp [Wstar, ustar, Matrix.vecMulVec_apply, mul_assoc],
     by rw [rank_rowCompOfVec_frobPowVec, rowCompOfVec_eq, basisCoordMatrix_colExpand, hUstar_rk],
     by rw [rank_rowCompOfVec_smul_frobPowVec γ i.1 hs, rowCompOfVec_eq,
       basisCoordMatrix_colExpand, hUstar_rk]⟩⟩
/-- **Unconditional Macaulay Quotient Rank Lower Bound** (`prop:dimA_lower`,
`article_asiacrypt.tex:1331-1357`): for any valid guess `V`, there exists a chart `t₀` on which
`(m : Cardinal) ≤ Module.rank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀)`. -/
theorem prop_dimA_lower_rank {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ ρ : ℕ} (γ : Module.Basis (Fin m) F E)
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    (hc : Submodule.span F (Set.range c) = C)
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} (hV : IsValidColComp F E k m n ℓ₁ ℓ₂ C V)
    (b : Module.Basis (Fin ρ) F (kerSystemF c V)) :
    ∃ t₀ : Fin ρ, (m : Cardinal) ≤ Module.rank F (MvPolynomial (Fin (ρ - 1)) F ⧸
      affineMinorIdeal (kernelBasisMat (fun t ↦ (b t).1)) t₀) := by
  obtain ⟨_, _, _, t₀, pstar, -, -, -, -, -, -, -, horb, hinj, -⟩ :=
    prop_frobenius_orbit_full_rank γ hc hV b
  exact ⟨t₀, rank_quotient_ge_of_inj_zeroLocus _ hinj fun i ↦ horb i.1⟩
/-- **Macaulay Quotient Finrank Lower Bound on a Valid Chart** (`prop:dimA_lower`,
`article_asiacrypt.tex:1331-1357`): when `t₀` is a chart with nonzero `α* t₀` and
finite-dimensional quotient,
`m ≤ Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀)`. -/
theorem prop_dimA_lower_finrank {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {a b0 ρ m : ℕ} (γ : Module.Basis (Fin m) F E) {K : Fin ρ → Matrix (Fin a) (Fin b0) F}
    {t₀ : Fin ρ} [FiniteDimensional F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀)]
    {Ustar : Matrix (Fin m) (Fin b0) F} (hUstar : Ustar.rank = m)
    {hstar : Fin a → E} (hhstar : hstar ≠ 0) {αstar : Fin ρ → E} (ht₀ : αstar t₀ ≠ 0)
    (hW : kernelMatrixCombo K αstar = Matrix.vecMulVec hstar (colExpand γ Ustar)) :
    m ≤ Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) := by
  let _ := Fintype.ofFinite F; have _ : Module.Finite F E := .of_basis γ
  have _ : Finite E := Module.finite_of_finite F
  exact MvPolynomial.finrank_quotient_ge_of_inj_zeroLocus (affineMinorIdeal K t₀)
    (inj_frobPowVec_of_rank_eq γ hUstar hhstar ht₀ hW)
    fun i ↦ zeroLocus_affineMinorIdeal_frobPow K t₀ i.1 (pstar_zeroLocus_of_vecMulVec ht₀ hW)
/-- Existential finite-dimensional version of `prop:dimA_lower`
(`article_asiacrypt.tex:1331-1357`). -/
theorem prop_dimA_lower_exists_finrank {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ ρ : ℕ} (γ : Module.Basis (Fin m) F E)
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    (hc : Submodule.span F (Set.range c) = C)
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} (hV : IsValidColComp F E k m n ℓ₁ ℓ₂ C V)
    (b : Module.Basis (Fin ρ) F (kerSystemF c V)) :
    ∃ t₀ : Fin ρ, FiniteDimensional F (MvPolynomial (Fin (ρ - 1)) F ⧸
        affineMinorIdeal (kernelBasisMat (fun t ↦ (b t).1)) t₀) →
      m ≤ Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸
        affineMinorIdeal (kernelBasisMat (fun t ↦ (b t).1)) t₀) := by
  obtain ⟨Ustar, hstar, αstar, t₀, _, hUstar_rk, hhstar_ne, _, ht₀, hW, -⟩ :=
    prop_frobenius_orbit_full_rank γ hc hV b
  exact ⟨t₀, fun _ ↦ prop_dimA_lower_finrank γ hUstar_rk hhstar_ne ht₀ hW⟩
end OrbitSubfieldAndRankBound
section PrimeOrbitDecompositionAndSegre
@[instance_reducible]
private def zmodMulAction {α : Type*} (m : ℕ) [NeZero m] (e : Equiv.Perm α) (he : e ^ m = 1) :
    MulAction (Multiplicative (ZMod m)) α where
  smul g x := (e ^ ZMod.val (Multiplicative.toAdd g)) x
  one_smul x := by change (e ^ ZMod.val 0) x = x; simp
  mul_smul g₁ g₂ x := by
    change (e ^ ZMod.val (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)) x =
      (e ^ ZMod.val (Multiplicative.toAdd g₁)) ((e ^ ZMod.val (Multiplicative.toAdd g₂)) x)
    have hpow : e ^ (ZMod.val (Multiplicative.toAdd g₁) + ZMod.val (Multiplicative.toAdd g₂)) =
        e ^ ((ZMod.val (Multiplicative.toAdd g₁) + ZMod.val (Multiplicative.toAdd g₂)) % m) := by
      conv_lhs => rw [← Nat.div_add_mod (_ + _) m, pow_add, pow_mul, he, one_pow, one_mul]
    rw [ZMod.val_add, ← hpow, pow_add, Equiv.Perm.mul_apply]
private def orbitFiberEquiv {G α : Type*} [Group G] [MulAction G α] (x₀ : α) :
    {x : α // (Quotient.mk'' x : MulAction.orbitRel.Quotient G α) = Quotient.mk'' x₀} ≃
      MulAction.orbit G x₀ :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, (MulAction.orbitRel_apply).mp (Quotient.exact hx)⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Quotient.sound ((MulAction.orbitRel_apply).mpr hx)⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- **Prime-order orbit decomposition** (`eq:count_prime`, `article_asiacrypt.tex:1402-1407`): for
a finite type `α` acted on by `Multiplicative (ZMod m)` with `Nat.Prime m`, every orbit has size
`1` or `m`, yielding `Fintype.card α = m * a_m + a_1`. -/
theorem prime_orbit_decomposition {α : Type*} [Fintype α] {m : ℕ} (hm : Nat.Prime m)
    [MulAction (Multiplicative (ZMod m)) α] :
    Fintype.card α = m * Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) α //
          Nat.card {x : α // (Quotient.mk'' x :
            MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) α) = ω} = m} +
        Nat.card (MulAction.fixedPoints (Multiplicative (ZMod m)) α) := by
  classical
  have _ : NeZero m := ⟨hm.ne_zero⟩
  let G := Multiplicative (ZMod m); let Ω := MulAction.orbitRel.Quotient G α
  let _ := Fintype.ofFinite Ω; let fib (ω : Ω) := Nat.card {x : α // (Quotient.mk'' x : Ω) = ω}
  have hdvd (ω : Ω) : fib ω = 1 ∨ fib ω = m := (Nat.dvd_prime hm).mp <|
    Quotient.inductionOn' ω fun x₀ ↦ by
      have hc : Fintype.card G = m := by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      dsimp [fib]; rw [Nat.card_congr (orbitFiberEquiv x₀), Nat.card_eq_fintype_card]
      exact ⟨_, hc ▸ (MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) x₀).symm⟩
  let hfix : {ω : Ω // fib ω = 1} ≃ MulAction.fixedPoints G α :=
    ⟨fun ⟨ω, _⟩ ↦ ⟨Quotient.out ω, (MulAction.mem_fixedPoints_iff_card_orbit_eq_one).mpr <| by
        rwa [← Nat.card_eq_fintype_card, ← Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by
          rw [Quotient.out_eq']).trans (orbitFiberEquiv (G := G) (Quotient.out ω)))]⟩,
      fun ⟨x, hx⟩ ↦ ⟨Quotient.mk'' x, by
        dsimp [fib]; rw [Nat.card_congr (orbitFiberEquiv x), Nat.card_eq_fintype_card]
        exact (MulAction.mem_fixedPoints_iff_card_orbit_eq_one).mp hx⟩,
      fun ⟨ω, _⟩ ↦ Subtype.ext (Quotient.out_eq' ω), fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply).mp
          (Quotient.exact (Quotient.out_eq' (Quotient.mk'' x : Ω)))
        exact hg.symm.trans (MulAction.mem_fixedPoints.mp hx g)⟩
  have hpart : Fintype.card α = ∑ ω : Ω, fib ω := by
    rw [Fintype.card_congr (⟨fun x ↦ ⟨Quotient.mk'' x, ⟨x, rfl⟩⟩, (·.2.1), fun _ ↦ rfl,
      fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl⟩ : α ≃ Σ ω : Ω, {x : α // (Quotient.mk'' x : Ω) = ω}),
      Fintype.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm
  rw [hpart, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω ↦ fib ω = m),
    show Finset.univ.filter (fun ω : Ω ↦ ¬ fib ω = m) = Finset.univ.filter (fun ω : Ω ↦ fib ω = 1)
      from Finset.ext fun ω ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hdvd ω with h | h <;> simp [h, hm.ne_one, hm.ne_one.symm],
    Finset.sum_congr rfl fun _ hω ↦ (Finset.mem_filter.mp hω).2,
    Finset.sum_congr rfl fun _ hω ↦ (Finset.mem_filter.mp hω).2, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm _ m, mul_one, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr hfix]
private lemma exists_mem_ne_zero_of_finrank_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {L : Submodule K V} (hL : Module.finrank K L = 1) : ∃ v ∈ L, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by
    rw [h, finrank_bot] at hL; exact zero_ne_one hL
private lemma eq_span_singleton_of_finrank_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {L : Submodule K V} (hL : Module.finrank K L = 1) {v : V} (hv : v ∈ L)
    (hv_ne : v ≠ 0) : L = K ∙ v := by
  have _ := Module.finite_of_finrank_eq_succ hL
  exact (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    (by rw [finrank_span_singleton hv_ne, hL])).symm
/-- Projective rank-1 matrix lines `Σ₀ = {[W] ∈ ℙ(M_{a × b}(K)) : rank(W) = 1}`
(`article_asiacrypt.tex:1419-1422`). -/
@[expose] def rankOneLines (K : Type*) [Field K] (a b : ℕ) : Type _ :=
  {L : Submodule K (Matrix (Fin a) (Fin b) K) //
    Module.finrank K L = 1 ∧ ∀ W ∈ L, W ≠ 0 → W.rank = 1}
/-- Unfolding identity for `rankOneLines`. -/
theorem rankOneLines_def (K : Type*) [Field K] (a b : ℕ) :
    rankOneLines K a b = {L : Submodule K (Matrix (Fin a) (Fin b) K) //
      Module.finrank K L = 1 ∧ ∀ W ∈ L, W ≠ 0 → W.rank = 1} := rfl
/-- Membership characterization for `rankOneLines`. -/
@[simp] theorem mem_rankOneLines_iff {K : Type*} [Field K] {a b : ℕ}
    {L : Submodule K (Matrix (Fin a) (Fin b) K)} :
    (Module.finrank K L = 1 ∧ ∀ W ∈ L, W ≠ 0 → W.rank = 1) ↔
      ∃ L₁ : rankOneLines K a b, L₁.1 = L :=
  ⟨fun h ↦ ⟨⟨L, h⟩, rfl⟩, fun ⟨L₁, hL₁⟩ ↦ hL₁ ▸ L₁.2⟩
/-- Finiteness of `rankOneLines K a b` over any finite field `K`. -/
scoped instance instFiniteRankOneLines {K : Type*} [Field K] [Finite K] {a b : ℕ} :
    Finite (rankOneLines K a b) := by rw [rankOneLines_def]; exact Subtype.finite
private lemma vecMulVec_ne_zero {K : Type*} [Field K] {a b : ℕ} {x : Fin a → K} {y : Fin b → K}
    (hx : x ≠ 0) (hy : y ≠ 0) : Matrix.vecMulVec x y ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hx; obtain ⟨c, hc⟩ := Function.ne_iff.mp hy
  exact fun h0 ↦ mul_ne_zero hr hc
    (by simpa [Matrix.vecMulVec_apply] using congr_fun (congr_fun h0 r) c)
private lemma range_mulVecLin_vecMulVec {K : Type*} [Field K] {a b : ℕ}
    {x : Fin a → K} {y : Fin b → K} (hy : y ≠ 0) :
    LinearMap.range (Matrix.vecMulVec x y).mulVecLin = K ∙ x := by
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨y ⬝ᵥ w, by rw [← hw]; ext r; simp [Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, mul_comm, mul_left_comm, ← Finset.mul_sum]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hy; refine ⟨Pi.single c₀ (c / y c₀), ?_⟩
  rw [← hc]; ext r; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul]; rw [Finset.sum_eq_single c₀ (fun i _ hi ↦ by simp [hi]) (by simp),
    Pi.single_eq_same, mul_assoc, mul_div_cancel₀ _ hc₀, mul_comm]
private lemma span_vecMulVec_eq {K : Type*} [Field K] {a b : ℕ}
    {lx : Submodule K (Fin a → K)} (hlx : Module.finrank K lx = 1)
    {ly : Submodule K (Fin b → K)} (hly : Module.finrank K ly = 1)
    {x : Fin a → K} (hx : x ∈ lx) (hx_ne : x ≠ 0) {y : Fin b → K} (hy : y ∈ ly) (hy_ne : y ≠ 0) :
    Submodule.span K {W | ∃ x' ∈ lx, ∃ y' ∈ ly, W = Matrix.vecMulVec x' y'} =
      K ∙ Matrix.vecMulVec x y := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)))
  rintro _ ⟨x', hx', y', hy', rfl⟩
  rw [eq_span_singleton_of_finrank_one hlx hx hx_ne, Submodule.mem_span_singleton] at hx'
  rw [eq_span_singleton_of_finrank_one hly hy hy_ne, Submodule.mem_span_singleton] at hy'
  obtain ⟨cx, rfl⟩ := hx'; obtain ⟨cy, rfl⟩ := hy'
  exact SetLike.mem_coe.mpr (Submodule.mem_span_singleton.mpr
    ⟨cx * cy, by ext r c; simp [Matrix.vecMulVec_apply]; ring⟩)
private lemma iSup_range_mulVecLin_eq {K : Type*} [Field K] {a b : ℕ}
    {L : Submodule K (Matrix (Fin a) (Fin b) K)} (hL : Module.finrank K L = 1)
    {x₀ : Fin a → K} {y₀ : Fin b → K} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0)
    (hmem : Matrix.vecMulVec x₀ y₀ ∈ L) :
    (⨆ (W) (_ : W ∈ L), LinearMap.range (Matrix.mulVecLin W)) = K ∙ x₀ ∧
      (⨆ (W) (_ : W ∈ L), LinearMap.range (Matrix.mulVecLin Wᵀ)) = K ∙ y₀ := by
  have hL_eq := eq_span_singleton_of_finrank_one hL hmem (vecMulVec_ne_zero hx₀ hy₀)
  have ht : (Matrix.vecMulVec x₀ y₀)ᵀ = Matrix.vecMulVec y₀ x₀ := by
    ext c r; simp [Matrix.vecMulVec_apply, mul_comm]
  have hsmul {m n : ℕ} {c : K} (hc : c ≠ 0) (W : Matrix (Fin m) (Fin n) K) :
      LinearMap.range (Matrix.mulVecLin (c • W)) = LinearMap.range (Matrix.mulVecLin W) := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨c • u, by rwa [Matrix.mulVec_smul, ← Matrix.smul_mulVec]⟩,
      fun ⟨u, hu⟩ ↦ ⟨c⁻¹ • u, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
        mul_inv_cancel₀ hc, one_smul, hu]⟩⟩
  constructor <;> refine le_antisymm (iSup₂_le fun W hW ↦ ?_) ?_
  · rw [hL_eq, Submodule.mem_span_singleton] at hW; obtain ⟨c, rfl⟩ := hW
    rcases eq_or_ne c 0 with rfl | hc; · simp
    · rw [hsmul hc, range_mulVecLin_vecMulVec hy₀]
  · exact (range_mulVecLin_vecMulVec hy₀).symm.trans_le (le_iSup₂
      (f := fun W (_ : W ∈ L) ↦ LinearMap.range (Matrix.mulVecLin W)) _ hmem)
  · rw [hL_eq, Submodule.mem_span_singleton] at hW; obtain ⟨c, rfl⟩ := hW
    rcases eq_or_ne c 0 with rfl | hc; · simp
    · rw [Matrix.transpose_smul, hsmul hc, ht, range_mulVecLin_vecMulVec hx₀]
  · exact (range_mulVecLin_vecMulVec hx₀).symm.trans_le <| ht ▸ le_iSup₂
      (f := fun W (_ : W ∈ L) ↦ LinearMap.range (Matrix.mulVecLin Wᵀ)) _ hmem
/-- **Segre Bijection** (`article_asiacrypt.tex:1428-1431`): projective rank-1 `a × b` matrices
correspond bijectively to pairs of lines `(lx, ly) ∈ ℙ(F^a) × ℙ(F^b)`. -/
noncomputable def rankOneLinesEquivProd (K : Type*) [Field K] (a b : ℕ) :
    rankOneLines K a b ≃ {lx : Submodule K (Fin a → K) // Module.finrank K lx = 1} ×
        {ly : Submodule K (Fin b → K) // Module.finrank K ly = 1} where
  toFun L :=
    let lx := ⨆ (W) (_ : W ∈ L.1), LinearMap.range (Matrix.mulVecLin W)
    let ly := ⨆ (W) (_ : W ∈ L.1), LinearMap.range (Matrix.mulVecLin Wᵀ)
    have hs : Module.finrank K lx = 1 ∧ Module.finrank K ly = 1 := by
      obtain ⟨W₀, hW₀, hne⟩ := exists_mem_ne_zero_of_finrank_one L.2.1
      obtain ⟨x₀, y₀, hx₀, hy₀, hW₀_eq⟩ := (rank_eq_one_iff_vecMulVec W₀).mp (L.2.2 W₀ hW₀ hne)
      obtain ⟨hlx, hly⟩ := iSup_range_mulVecLin_eq L.2.1 hx₀ hy₀ (hW₀_eq ▸ hW₀)
      exact ⟨(congrArg (fun S : Submodule K _ ↦ Module.finrank K S) hlx).trans
          (finrank_span_singleton hx₀), (congrArg (fun S : Submodule K _ ↦
          Module.finrank K S) hly).trans (finrank_span_singleton hy₀)⟩
    (⟨lx, hs.1⟩, ⟨ly, hs.2⟩)
  invFun p :=
    ⟨Submodule.span K {W | ∃ x ∈ p.1.1, ∃ y ∈ p.2.1, W = Matrix.vecMulVec x y}, by
      classical
      obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_mem_ne_zero_of_finrank_one p.1.2
      obtain ⟨y₀, hy₀, hy₀_ne⟩ := exists_mem_ne_zero_of_finrank_one p.2.2
      have hL_eq := span_vecMulVec_eq p.1.2 p.2.2 hx₀ hx₀_ne hy₀ hy₀_ne
      refine ⟨by rw [hL_eq, finrank_span_singleton (vecMulVec_ne_zero hx₀_ne hy₀_ne)],
        fun W hW hW_ne ↦ ?_⟩
      rw [hL_eq, Submodule.mem_span_singleton] at hW; obtain ⟨c, rfl⟩ := hW
      rw [rank_smul_of_ne_zero fun h0 ↦ hW_ne (by simp [h0])]
      exact (rank_eq_one_iff_vecMulVec _).mpr ⟨x₀, y₀, hx₀_ne, hy₀_ne, rfl⟩⟩
  left_inv L := by
    apply Subtype.ext; obtain ⟨W₀, hW₀, hne⟩ := exists_mem_ne_zero_of_finrank_one L.2.1
    obtain ⟨x₀, y₀, hx₀, hy₀, hW₀_eq⟩ := (rank_eq_one_iff_vecMulVec W₀).mp (L.2.2 W₀ hW₀ hne)
    obtain ⟨hlx, hly⟩ := iSup_range_mulVecLin_eq L.2.1 hx₀ hy₀ (hW₀_eq ▸ hW₀)
    dsimp only; rw [hlx, hly, span_vecMulVec_eq (finrank_span_singleton hx₀)
      (finrank_span_singleton hy₀) (Submodule.subset_span (Set.mem_singleton x₀)) hx₀
      (Submodule.subset_span (Set.mem_singleton y₀)) hy₀, ← hW₀_eq,
      ← eq_span_singleton_of_finrank_one L.2.1 hW₀ hne]
  right_inv := fun ⟨⟨lx, hlx⟩, ⟨ly, hly⟩⟩ ↦ by
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_mem_ne_zero_of_finrank_one hlx
    obtain ⟨y₀, hy₀, hy₀_ne⟩ := exists_mem_ne_zero_of_finrank_one hly
    have hdim : Module.finrank K
        (Submodule.span K {W | ∃ x ∈ lx, ∃ y ∈ ly, W = Matrix.vecMulVec x y}) = 1 := by
      rw [span_vecMulVec_eq hlx hly hx₀ hx₀_ne hy₀ hy₀_ne,
        finrank_span_singleton (vecMulVec_ne_zero hx₀_ne hy₀_ne)]
    obtain ⟨hx, hy⟩ := iSup_range_mulVecLin_eq hdim hx₀_ne hy₀_ne
      (Submodule.subset_span ⟨x₀, hx₀, y₀, hy₀, rfl⟩)
    ext1 <;> apply Subtype.ext <;> dsimp only
    · exact hx.trans (eq_span_singleton_of_finrank_one hlx hx₀ hx₀_ne).symm
    · exact hy.trans (eq_span_singleton_of_finrank_one hly hy₀ hy₀_ne).symm
/-- **Segre Rank-1 Line Count** (`article_asiacrypt.tex:1430-1431`):
`Nat.card (rankOneLines F a b) = qBinom (Fintype.card F) a 1 * qBinom (Fintype.card F) b 1`. -/
theorem natCard_rankOneLines_eq (F : Type*) [Field F] [Fintype F] (a b : ℕ) :
    Nat.card (rankOneLines F a b) =
      qBinom (Fintype.card F) a 1 * qBinom (Fintype.card F) b 1 := by
  rw [Nat.card_congr (rankOneLinesEquivProd F a b), Nat.card_prod,
    card_grassmannian, card_grassmannian, Nat.card_eq_fintype_card]
/-- Real-valued Segre rank-1 count `((q ^ a - 1) / (q - 1)) * ((q ^ b - 1) / (q - 1))`
(`article_asiacrypt.tex:1431`). -/
theorem natCard_rankOneLines_real_eq (F : Type*) [Field F] [Fintype F] (a b : ℕ) :
    (Nat.card (rankOneLines F a b) : ℝ) =
      (((Fintype.card F : ℝ) ^ a - 1) / ((Fintype.card F : ℝ) - 1)) *
        (((Fintype.card F : ℝ) ^ b - 1) / ((Fintype.card F : ℝ) - 1)) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card : 1 < _)
  have hbin n : ((qBinom (Fintype.card F) n 1 : ℕ) : ℝ) =
      ((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (qBinom_one_right_mul_sub_one (Fintype.card F) n)
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub (Nat.one_le_pow n _ hq1),
      Nat.cast_pow, Nat.cast_one] at hnat; exact eq_div_of_mul_eq (sub_ne_zero.mpr hq.ne') hnat
  rw [natCard_rankOneLines_eq, Nat.cast_mul, hbin a, hbin b]
section ProjectiveSolutionOrbits
/-- Extension-field kernel matrix space `L(V) ≤ M_{(k+1) × (m+ℓ₁)}(E)`
(`article_asiacrypt.tex:1409-1413`). -/
@[expose] noncomputable def kernelMatSpace (F E : Type*) [Field F] [Field E] [Algebra F E]
    {m n k ℓ₁ ℓ₂ : ℕ} (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    Submodule E (Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) E) :=
  (kerSystemE (E := E) c V).map (matVec (k + 1) (m + ℓ₁)).toLinearMap
/-- Unfolding identity for `kernelMatSpace`. -/
theorem kernelMatSpace_def (F E : Type*) [Field F] [Field E] [Algebra F E] {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : kernelMatSpace F E c V =
      (kerSystemE (E := E) c V).map (matVec (k + 1) (m + ℓ₁)).toLinearMap := rfl
/-- Membership characterization for `kernelMatSpace`. -/
@[simp] theorem mem_kernelMatSpace_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n k ℓ₁ ℓ₂ : ℕ} {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} {W : Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) E} :
    W ∈ kernelMatSpace F E c V ↔ vecMat (k + 1) (m + ℓ₁) W ∈ kerSystemE (E := E) c V := by
  rw [kernelMatSpace_def, Submodule.mem_map]
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ (by simpa [vecMat_matVec] using hw),
    fun hw ↦ ⟨vecMat (k + 1) (m + ℓ₁) W, hw, matVec_vecMat _ _ W⟩⟩
/-- Base-field kernel matrix space `L₀(V) = L(V) ∩ M_{(k+1) × (m+ℓ₁)}(F)`
(`article_asiacrypt.tex:1414-1417`). -/
@[expose] noncomputable def kernelMatSpaceF (F : Type*) [Field F] {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    Submodule F (Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F) :=
  (kerSystemF c V).map (matVec (k + 1) (m + ℓ₁)).toLinearMap
/-- Unfolding identity for `kernelMatSpaceF`. -/
theorem kernelMatSpaceF_def (F : Type*) [Field F] {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : kernelMatSpaceF F c V =
      (kerSystemF c V).map (matVec (k + 1) (m + ℓ₁)).toLinearMap := rfl
/-- Membership characterization for `kernelMatSpaceF`. -/
@[simp] theorem mem_kernelMatSpaceF_iff {F : Type*} [Field F] {m n k ℓ₁ ℓ₂ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} {W : Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F} :
    W ∈ kernelMatSpaceF F c V ↔ vecMat (k + 1) (m + ℓ₁) W ∈ kerSystemF c V := by
  rw [kernelMatSpaceF_def, Submodule.mem_map]
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ (by simpa [vecMat_matVec] using hw),
    fun hw ↦ ⟨vecMat (k + 1) (m + ℓ₁) W, hw, matVec_vecMat _ _ W⟩⟩
/-- Dimension of `L₀(V)` over `F` equals dimension of `L(V)` over `E`
(`article_asiacrypt.tex:1454-1457`). -/
theorem finrank_kernelMatSpaceF_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n k ℓ₁ ℓ₂ : ℕ} (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    Module.finrank F (kernelMatSpaceF F c V) = Module.finrank E (kernelMatSpace F E c V) := by
  rw [kernelMatSpaceF_def, kernelMatSpace_def, LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq, finrank_kerSystemE_eq]
/-- Dimension `m + (k + 1) * ℓ₁` of `L₀(V)` when `A(V)` has full row rank `m * k`. -/
theorem finrank_kernelMatSpaceF_of_fullRowRank {F : Type*} [Field F] {m n k ℓ₁ ℓ₂ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} (hrank : (systemMatrix c V).rank = m * k) :
    Module.finrank F (kernelMatSpaceF F c V) = m + (k + 1) * ℓ₁ := by
  rw [finrank_kernelMatSpaceF_eq (E := F), kernelMatSpace_def, LinearEquiv.finrank_map_eq]
  exact finrank_kerSystemE_of_fullRowRank (E := F) hrank
/-- Projective rank-1 solution set `𝒮(V) = {[W] ∈ ℙ(L(V)) : rank(W) = 1}`
(`article_asiacrypt.tex:1262-1266`). -/
@[expose] def projectiveRankOneSolutions (F E : Type*) [Field F] [Field E] [Algebra F E]
    {m n k ℓ₁ ℓ₂ : ℕ} (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : Type _ :=
  {L : rankOneLines E (k + 1) (m + ℓ₁) // L.1 ≤ kernelMatSpace F E c V}
/-- Unfolding identity for `projectiveRankOneSolutions`. -/
theorem projectiveRankOneSolutions_def (F E : Type*) [Field F] [Field E] [Algebra F E]
    {m n k ℓ₁ ℓ₂ : ℕ} (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : projectiveRankOneSolutions F E c V =
      {L : rankOneLines E (k + 1) (m + ℓ₁) // L.1 ≤ kernelMatSpace F E c V} := rfl
/-- Finiteness of `projectiveRankOneSolutions F E c V` over finite fields. -/
scoped instance instFiniteProjectiveRankOneSolutions {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {m n k ℓ₁ ℓ₂ : ℕ} {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} :
    Finite (projectiveRankOneSolutions F E c V) := by
  rw [projectiveRankOneSolutions_def]; exact Subtype.finite
/-- Entrywise Frobenius image of an `E`-submodule of matrices
(`article_asiacrypt.tex:1268-1280`). -/
noncomputable def frobPowMatSubmodule (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {a b : ℕ} (i : ℕ)
    (L : Submodule E (Matrix (Fin a) (Fin b) E)) :
    Submodule E (Matrix (Fin a) (Fin b) E) where
  carrier := frobPowMat F i '' (L : Set (Matrix (Fin a) (Fin b) E))
  zero_mem' := ⟨0, L.zero_mem, by ext r c; simp⟩
  add_mem' := by
    rintro _ _ ⟨W₁, h₁, rfl⟩ ⟨W₂, h₂, rfl⟩
    refine ⟨W₁ + W₂, L.add_mem h₁ h₂, Matrix.ext fun r c ↦ ?_⟩
    simp only [Matrix.add_apply, frobPowMat_apply, ← Nat.card_eq_fintype_card,
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E i, map_add]
  smul_mem' := by
    rintro c _ ⟨W, hW, rfl⟩
    obtain ⟨d, rfl⟩ := (Finite.injective_iff_bijective.mp
      (FiniteField.frobeniusAlgHom F E ^ i).injective).2 c
    refine ⟨d • W, L.smul_mem d hW, ?_⟩; rw [frobPowMat_smul]; congr 1
    simpa [Nat.card_eq_fintype_card] using
      (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E i d).symm
/-- Set-level characterization of `frobPowMatSubmodule`. -/
theorem frobPowMatSubmodule_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {a b : ℕ} (i : ℕ)
    (L : Submodule E (Matrix (Fin a) (Fin b) E)) :
    (frobPowMatSubmodule F i L : Set (Matrix (Fin a) (Fin b) E)) =
      frobPowMat F i '' (L : Set (Matrix (Fin a) (Fin b) E)) := by rw [frobPowMatSubmodule]; rfl
/-- Membership characterization for `frobPowMatSubmodule`. -/
@[simp] theorem mem_frobPowMatSubmodule_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {a b : ℕ} (i : ℕ)
    (L : Submodule E (Matrix (Fin a) (Fin b) E)) (W : Matrix (Fin a) (Fin b) E) :
    W ∈ frobPowMatSubmodule F i L ↔ ∃ W₀ ∈ L, frobPowMat F i W₀ = W := by
  rw [← SetLike.mem_coe, frobPowMatSubmodule_def]; simp only [Set.mem_image, SetLike.mem_coe]
/-- Zeroth Frobenius submodule image is the identity. -/
@[simp] theorem frobPowMatSubmodule_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {a b : ℕ}
    (L : Submodule E (Matrix (Fin a) (Fin b) E)) : frobPowMatSubmodule F 0 L = L := by ext W; simp
/-- Composition law for Frobenius submodule images. -/
@[simp] theorem frobPowMatSubmodule_add {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {a b : ℕ} (i j : ℕ)
    (L : Submodule E (Matrix (Fin a) (Fin b) E)) :
    frobPowMatSubmodule F (i + j) L = frobPowMatSubmodule F i (frobPowMatSubmodule F j L) := by
  ext W; simp only [mem_frobPowMatSubmodule_iff]
  exact ⟨fun ⟨W₀, hW₀, h⟩ ↦ ⟨frobPowMat F j W₀, ⟨W₀, hW₀, rfl⟩, h ▸ (frobPowMat_add i j W₀).symm⟩,
    fun ⟨_, ⟨W₀, hW₀, rfl⟩, h⟩ ↦ ⟨W₀, hW₀, h ▸ frobPowMat_add i j W₀⟩⟩
/-- Full-extension Frobenius submodule image is the identity. -/
theorem frobPowMatSubmodule_finrank_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {a b : ℕ}
    (L : Submodule E (Matrix (Fin a) (Fin b) E)) :
    frobPowMatSubmodule F (Module.finrank F E) L = L := by
  ext W; simp only [mem_frobPowMatSubmodule_iff, frobPowMat_finrank_eq_self, exists_eq_right]
section FrobStepHelpers
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E] {m n k ℓ₁ ℓ₂ : ℕ}
private lemma frobPowMatSubmodule_span_singleton {a b : ℕ} (i : ℕ)
    (W : Matrix (Fin a) (Fin b) E) : frobPowMatSubmodule F i (E ∙ W) = E ∙ frobPowMat F i W := by
  ext Y; simp only [mem_frobPowMatSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨_, (frobPowMat_smul i c W).symm⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Finite.injective_iff_bijective.mp
    (FiniteField.frobeniusAlgHom F E ^ i).injective).2 d
  refine ⟨c • W, ⟨c, rfl⟩, hd ▸ ?_⟩; rw [frobPowMat_smul]; congr 1
  simpa [Nat.card_eq_fintype_card] using
    (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E i c).symm
private noncomputable def frobStepFun (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    projectiveRankOneSolutions F E c V → projectiveRankOneSolutions F E c V := fun L ↦
  ⟨⟨frobPowMatSubmodule F 1 L.1.1, by
      obtain ⟨W₀, hW₀_mem, hW₀_ne⟩ := exists_mem_ne_zero_of_finrank_one L.1.2.1
      have hW_ne : frobPowMat F 1 W₀ ≠ 0 := fun h0 ↦ hW₀_ne (Matrix.ext fun r s ↦
        (FiniteField.frobeniusAlgHom F E ^ 1).injective <| by
          simpa [frobPowMat_def] using congr_fun (congr_fun h0 r) s)
      rw [eq_span_singleton_of_finrank_one L.1.2.1 hW₀_mem hW₀_ne,
        frobPowMatSubmodule_span_singleton, finrank_span_singleton hW_ne],
    by rintro _ ⟨W₀, hW₀, rfl⟩ hne; rw [rank_frobPowMat]
       exact L.1.2.2 W₀ hW₀ fun h0 ↦ hne (by rw [h0]; ext r c; simp)⟩, by
    rintro _ ⟨W₀, hW₀, rfl⟩
    rw [mem_kernelMatSpace_iff, show vecMat (k + 1) (m + ℓ₁) (frobPowMat F 1 W₀) =
        frobPowVec F 1 (vecMat (k + 1) (m + ℓ₁) W₀) by ext idx; simp [vecMat_def]]
    exact kerSystemE_frobPow_mem ((mem_kernelMatSpace_iff).mp (L.2 hW₀))⟩
private lemma frobStepFun_iterate_coe (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (i : ℕ) (L : projectiveRankOneSolutions F E c V) :
    ((frobStepFun c V)^[i] L).1.1 = frobPowMatSubmodule F i L.1.1 := by
  induction i with | zero => simp | succ i ih =>
    rw [Function.iterate_succ_apply']; change frobPowMatSubmodule F 1 _ = _
    rw [ih, ← frobPowMatSubmodule_add, Nat.add_comm 1 i]
private noncomputable def frobStepPerm (hm : Module.finrank F E = m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    Equiv.Perm (projectiveRankOneSolutions F E c V) :=
  let hm_pos : 0 < m := hm ▸ Module.finrank_pos
  have hf_m (L : projectiveRankOneSolutions F E c V) : (frobStepFun c V)^[m] L = L :=
    Subtype.ext (Subtype.ext (by rw [frobStepFun_iterate_coe,
      congrArg (fun d ↦ frobPowMatSubmodule F d L.1.1) hm.symm, frobPowMatSubmodule_finrank_eq]))
  { toFun := frobStepFun c V, invFun := (frobStepFun c V)^[m - 1]
    left_inv := fun L ↦ by rw [← Function.iterate_succ_apply (frobStepFun c V) (m - 1) L,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos, hf_m]
    right_inv := fun L ↦ by rw [← Function.iterate_succ_apply' (frobStepFun c V) (m - 1) L,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos, hf_m] }
private lemma frobStepPerm_pow_eq_one (hm : Module.finrank F E = m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : (frobStepPerm hm c V) ^ m = 1 := by
  have hpow (i : ℕ) (L : projectiveRankOneSolutions F E c V) :
      ((frobStepPerm hm c V) ^ i) L = (frobStepFun c V)^[i] L := by
    induction i with | zero => simp | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']; rfl
  refine Equiv.ext fun L ↦ Subtype.ext (Subtype.ext ?_)
  rw [hpow m L, frobStepFun_iterate_coe, congrArg (fun d ↦ frobPowMatSubmodule F d L.1.1) hm.symm,
    frobPowMatSubmodule_finrank_eq]; rfl
end FrobStepHelpers
/-- Cyclic `ZMod m`-action of entrywise Frobenius on `projectiveRankOneSolutions F E c V`
(`article_asiacrypt.tex:1268-1280, 1402-1407`). -/
@[instance_reducible]
noncomputable def frobMulAction {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] {m n k ℓ₁ ℓ₂ : ℕ} (hm : Module.finrank F E = m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    MulAction (Multiplicative (ZMod m)) (projectiveRankOneSolutions F E c V) :=
  let _ : NeZero m := ⟨(hm ▸ Module.finrank_pos : 0 < m).ne'⟩
  zmodMulAction m (frobStepPerm hm c V) (frobStepPerm_pow_eq_one hm c V)
/-- Prime-degree decomposition of the projective rank-1 solution set `𝒮(V)` into size-`m` orbits
and size-`1` orbits (`eq:count_prime`, `article_asiacrypt.tex:1402-1407`). -/
theorem projectiveRankOneSolutions_prime_card_eq {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Finite E] {m n k ℓ₁ ℓ₂ : ℕ} (hm_prime : Nat.Prime m)
    (hm : Module.finrank F E = m) (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    let _ := frobMulAction hm c V
    Nat.card (projectiveRankOneSolutions F E c V) =
      m * Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod m))
          (projectiveRankOneSolutions F E c V) //
        Nat.card {x : projectiveRankOneSolutions F E c V //
          (Quotient.mk'' x : MulAction.orbitRel.Quotient (Multiplicative (ZMod m))
            (projectiveRankOneSolutions F E c V)) = ω} = m} +
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod m))
        (projectiveRankOneSolutions F E c V)) := by
  let _ := frobMulAction hm c V; let _ := Fintype.ofFinite (projectiveRankOneSolutions F E c V)
  rw [Nat.card_eq_fintype_card]; exact prime_orbit_decomposition hm_prime
private lemma frobStepPerm_fixed_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] {m n k ℓ₁ ℓ₂ : ℕ} (hm_gt : 1 < m) (hm : Module.finrank F E = m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (L : projectiveRankOneSolutions F E c V) :
    let _ := frobMulAction hm c V
    L ∈ MulAction.fixedPoints (Multiplicative (ZMod m)) (projectiveRankOneSolutions F E c V) ↔
      frobPowMatSubmodule F 1 L.1.1 = L.1.1 := by
  let _ := frobMulAction hm c V; let _ : NeZero m := ⟨by omega⟩; let _ : Fact (1 < m) := ⟨hm_gt⟩
  have hstep : (Multiplicative.ofAdd (1 : ZMod m)) • L = frobStepPerm hm c V L := by
    change ((frobStepPerm hm c V) ^ ZMod.val (1 : ZMod m)) L = _; rw [ZMod.val_one m, pow_one]
  refine ⟨fun hfix ↦ congrArg (fun x : projectiveRankOneSolutions F E c V ↦ x.1.1)
    (hstep.symm.trans (MulAction.mem_fixedPoints.mp hfix _)), fun h1 ↦ ?_⟩
  rw [MulAction.mem_fixedPoints]; intro g
  have hpow i : ((frobStepPerm hm c V) ^ i) L = L := by
    induction i with | zero => simp | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact Subtype.ext (Subtype.ext h1)
  exact hpow (ZMod.val (Multiplicative.toAdd g))
section FixedPointEquivHelpers
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {a b : ℕ}
private lemma map_algebraMap_ne_zero {M : Matrix (Fin a) (Fin b) F} (hM : M ≠ 0) :
    M.map (algebraMap F E) ≠ 0 := fun h0 ↦ hM (Matrix.ext fun r s ↦
  (algebraMap F E).injective (by simpa using congr_fun (congr_fun h0 r) s))
private lemma exists_baseMat_of_frobFixed [Fintype F] [Finite E]
    {L : Submodule E (Matrix (Fin a) (Fin b) E)} (hdim : Module.finrank E L = 1)
    (hfix : frobPowMatSubmodule F 1 L = L) : ∃ M₀ : Matrix (Fin a) (Fin b) F,
      M₀ ≠ 0 ∧ M₀.map (algebraMap F E) ∈ L ∧ L = E ∙ M₀.map (algebraMap F E) := by
  obtain ⟨W, hW_mem, hW_ne⟩ := exists_mem_ne_zero_of_finrank_one hdim
  obtain ⟨r₀, c₀, hr₀c₀⟩ : ∃ r₀ c₀, W r₀ c₀ ≠ 0 := by
    by_contra h; push Not at h; exact hW_ne (Matrix.ext h)
  let W' := (W r₀ c₀)⁻¹ • W; have hW'_mem : W' ∈ L := L.smul_mem _ hW_mem
  have hW'_rc : W' r₀ c₀ = 1 := by simp [W', inv_mul_cancel₀ hr₀c₀]
  have hW'_ne : W' ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [h0, Matrix.zero_apply] at hW'_rc; exact hW'_rc.symm)
  have hL_eq := eq_span_singleton_of_finrank_one hdim hW'_mem hW'_ne
  have hf_mem : frobPowMat F 1 W' ∈ L := hfix ▸ ⟨W', hW'_mem, rfl⟩
  rw [hL_eq, Submodule.mem_span_singleton] at hf_mem; obtain ⟨lam, hlam⟩ := hf_mem
  have hlam1 : lam = 1 := by
    have h0 := congr_fun (congr_fun hlam r₀) c₀; simpa [hW'_rc, frobPowMat_apply] using h0
  rw [hlam1, one_smul] at hlam
  have hmem_range r s : W' r s ∈ Set.range (algebraMap F E) := by
    rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap,
      Nat.card_eq_fintype_card]
    simpa [frobPowMat_apply] using (congr_fun (congr_fun hlam r) s).symm
  choose f hf using hmem_range; let M₀ : Matrix (Fin a) (Fin b) F := Matrix.of f
  have hM₀_eq : M₀.map (algebraMap F E) = W' := Matrix.ext hf
  have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h0' : (M₀.map (algebraMap F E)) r₀ c₀ = 0 := by simp [h0]
    rwa [hM₀_eq, hW'_rc] at h0')
  exact ⟨M₀, hM₀_ne, hM₀_eq ▸ hW'_mem, hM₀_eq ▸ hL_eq⟩
private lemma span_baseMat_eq {L : Submodule E (Matrix (Fin a) (Fin b) E)}
    (hdim : Module.finrank E L = 1) {M₀ : Matrix (Fin a) (Fin b) F} (hM₀_ne : M₀ ≠ 0)
    (hM₀_mem : M₀.map (algebraMap F E) ∈ L) :
    Submodule.span F {M : Matrix (Fin a) (Fin b) F | M.map (algebraMap F E) ∈ L} = F ∙ M₀ := by
  have hemb_inj : Function.Injective
      (fun M : Matrix (Fin a) (Fin b) F ↦ M.map (algebraMap F E)) :=
    fun _ _ h ↦ Matrix.ext fun r s ↦ (algebraMap F E).injective (congr_fun (congr_fun h r) s)
  have hL_eq := eq_span_singleton_of_finrank_one hdim hM₀_mem (map_algebraMap_ne_zero hM₀_ne)
  refine le_antisymm (Submodule.span_le.mpr fun M hM ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hM₀_mem)))
  rw [Set.mem_ofPred_eq, hL_eq, Submodule.mem_span_singleton] at hM; obtain ⟨lam, hlam⟩ := hM
  obtain ⟨r₀, c₀, hr₀c₀⟩ : ∃ r₀ c₀, M₀ r₀ c₀ ≠ 0 := by
    by_contra h; push Not at h; exact hM₀_ne (Matrix.ext h)
  have hlam_eq : algebraMap F E (M r₀ c₀ / M₀ r₀ c₀) = lam := by
    have h0 := congr_fun (congr_fun hlam r₀) c₀
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h0
    rw [map_div₀]; exact (eq_div_of_mul_eq ((map_ne_zero (algebraMap F E)).mpr hr₀c₀) h0).symm
  have ha_eq : M = (M r₀ c₀ / M₀ r₀ c₀) • M₀ := hemb_inj (Matrix.ext fun r s ↦ by
    have h1 := congr_fun (congr_fun hlam r) s
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
    rw [map_mul, hlam_eq, h1])
  exact SetLike.mem_coe.mpr (Submodule.mem_span_singleton.mpr ⟨_, ha_eq.symm⟩)
private lemma span_emb_eq_of_rankOne {L₁ : Submodule F (Matrix (Fin a) (Fin b) F)}
    {M₀ : Matrix (Fin a) (Fin b) F} (hL₁ : L₁ = F ∙ M₀) :
    Submodule.span E ((fun M : Matrix (Fin a) (Fin b) F ↦ M.map (algebraMap F E)) ''
      (L₁ : Set _)) = E ∙ M₀.map (algebraMap F E) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨M₀, hL₁ ▸ Submodule.subset_span (Set.mem_singleton M₀), rfl⟩)))
  rintro _ ⟨M, hM, rfl⟩
  rw [SetLike.mem_coe, hL₁, Submodule.mem_span_singleton] at hM; obtain ⟨c, rfl⟩ := hM
  exact SetLike.mem_coe.mpr
    (Submodule.mem_span_singleton.mpr ⟨algebraMap F E c, by ext r s; simp⟩)
end FixedPointEquivHelpers
/-- Bijection between size-1 Frobenius orbits of `𝒮(V)` and `F`-rational projective rank-1
lines in `L₀(V)` (`article_asiacrypt.tex:1423-1426`). -/
noncomputable def fixedPoints_projectiveRankOneSolutions_equiv {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {m n k ℓ₁ ℓ₂ : ℕ} (hm_gt : 1 < m)
    (hm : Module.finrank F E = m) (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    let _ := frobMulAction hm c V
    MulAction.fixedPoints (Multiplicative (ZMod m)) (projectiveRankOneSolutions F E c V) ≃
      {L₁ : rankOneLines F (k + 1) (m + ℓ₁) // L₁.1 ≤ kernelMatSpaceF F c V} where
  toFun := fun ⟨L, hL⟩ ↦
    let L₁ := Submodule.span F {M : Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F |
      M.map (algebraMap F E) ∈ L.1.1}
    have hspec : (Module.finrank F L₁ = 1 ∧ ∀ M ∈ L₁, M ≠ 0 → M.rank = 1) ∧
        L₁ ≤ kernelMatSpaceF F c V := by
      let _ := frobMulAction hm c V
      obtain ⟨W₀, hW₀_ne, hW₀_mem, _⟩ :=
        exists_baseMat_of_frobFixed L.1.2.1 ((frobStepPerm_fixed_iff hm_gt hm c V L).mp hL)
      have hL₁_eq : L₁ = F ∙ W₀ := span_baseMat_eq L.1.2.1 hW₀_ne hW₀_mem
      refine ⟨⟨by rw [hL₁_eq, finrank_span_singleton hW₀_ne], fun M hM hM_ne ↦ ?_⟩, fun M hM ↦ ?_⟩
      · rw [hL₁_eq, Submodule.mem_span_singleton] at hM; obtain ⟨a, rfl⟩ := hM
        rw [rank_smul_of_ne_zero fun ha0 ↦ hM_ne (by simp [ha0])]
        simpa [RankMetric.rank_map_ringHom] using
          L.1.2.2 _ hW₀_mem (map_algebraMap_ne_zero hW₀_ne)
      · rw [hL₁_eq, Submodule.mem_span_singleton] at hM; obtain ⟨a, rfl⟩ := hM
        apply Submodule.smul_mem
        have hmem_E := (mem_kerSystemE_iff).mp ((mem_kernelMatSpace_iff).mp (L.2 hW₀_mem))
        rw [mem_kernelMatSpaceF_iff, mem_kerSystemF_iff]; ext i
        apply (algebraMap F E).injective; rw [Pi.zero_apply, map_zero]
        simpa [Matrix.mulVec, dotProduct, vecMat_def, map_sum, map_mul] using congr_fun hmem_E i
    ⟨⟨L₁, hspec.1⟩, hspec.2⟩
  invFun := fun ⟨L₁, hL₁⟩ ↦
    let L := Submodule.span E ((fun M : Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F ↦
      M.map (algebraMap F E)) '' (L₁.1 : Set _))
    have hspec : (Module.finrank E L = 1 ∧ ∀ W ∈ L, W ≠ 0 → W.rank = 1) ∧
        L ≤ kernelMatSpace F E c V ∧ frobPowMatSubmodule F 1 L = L := by
      obtain ⟨M₀, hM₀_mem, hM₀_ne⟩ := exists_mem_ne_zero_of_finrank_one L₁.2.1
      have hL_eq : L = E ∙ M₀.map (algebraMap F E) :=
        span_emb_eq_of_rankOne (eq_span_singleton_of_finrank_one L₁.2.1 hM₀_mem hM₀_ne)
      refine ⟨⟨by rw [hL_eq, finrank_span_singleton (map_algebraMap_ne_zero hM₀_ne)],
          fun W hW hW_ne ↦ ?_⟩, ?_, ?_⟩
      · rw [hL_eq, Submodule.mem_span_singleton] at hW; obtain ⟨lam, rfl⟩ := hW
        rw [rank_smul_of_ne_zero fun h0 ↦ hW_ne (by simp [h0])]
        simpa [RankMetric.rank_map_ringHom] using L₁.2.2 M₀ hM₀_mem hM₀_ne
      · rw [hL_eq, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
          mem_kernelMatSpace_iff, mem_kerSystemE_iff]
        have hM₀_F := (mem_kerSystemF_iff).mp ((mem_kernelMatSpaceF_iff).mp (hL₁ hM₀_mem))
        ext i; simpa [Matrix.mulVec, dotProduct, vecMat_def, map_sum, map_mul] using
          congr_arg (algebraMap F E) (congr_fun hM₀_F i)
      · have hfix_M : frobPowMat F 1 (M₀.map (algebraMap F E)) = M₀.map (algebraMap F E) :=
          Matrix.ext fun r s ↦ by rw [frobPowMat_apply, pow_one, ← Nat.card_eq_fintype_card,
            TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]; exact ⟨M₀ r s, rfl⟩
        rw [hL_eq, frobPowMatSubmodule_span_singleton, hfix_M]
    ⟨⟨⟨L, hspec.1⟩, hspec.2.1⟩,
      (frobStepPerm_fixed_iff hm_gt hm c V ⟨⟨L, hspec.1⟩, hspec.2.1⟩).mpr hspec.2.2⟩
  left_inv := fun ⟨L, hL⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; let _ := frobMulAction hm c V
    obtain ⟨W₀, hW₀_ne, hW₀_mem, hL_eq⟩ :=
      exists_baseMat_of_frobFixed L.1.2.1 ((frobStepPerm_fixed_iff hm_gt hm c V L).mp hL)
    exact (span_emb_eq_of_rankOne (span_baseMat_eq L.1.2.1 hW₀_ne hW₀_mem)).trans hL_eq.symm
  right_inv := fun ⟨L₁, hL₁⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨M₀, hM₀_mem, hM₀_ne⟩ := exists_mem_ne_zero_of_finrank_one L₁.2.1
    have hL₁_eq := eq_span_singleton_of_finrank_one L₁.2.1 hM₀_mem hM₀_ne
    have hdim_span : Module.finrank E (Submodule.span E
        ((fun M : Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F ↦ M.map (algebraMap F E)) ''
          (L₁.1 : Set _))) = 1 := by
      rw [span_emb_eq_of_rankOne hL₁_eq, finrank_span_singleton (map_algebraMap_ne_zero hM₀_ne)]
    exact (span_baseMat_eq hdim_span hM₀_ne (Submodule.subset_span ⟨M₀, hM₀_mem, rfl⟩)).trans
      hL₁_eq.symm
/-- Cardinality of the size-1 Frobenius orbits of `𝒮(V)` equals the number of `F`-rational
rank-1 lines in `L₀(V)` (`article_asiacrypt.tex:1423-1426`). -/
theorem natCard_fixedPoints_projectiveRankOneSolutions_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {m n k ℓ₁ ℓ₂ : ℕ} (hm_gt : 1 < m)
    (hm : Module.finrank F E = m) (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    let _ := frobMulAction hm c V
    Nat.card (MulAction.fixedPoints (Multiplicative (ZMod m))
        (projectiveRankOneSolutions F E c V)) =
      Nat.card {L₁ : rankOneLines F (k + 1) (m + ℓ₁) // L₁.1 ≤ kernelMatSpaceF F c V} :=
  Nat.card_congr (fixedPoints_projectiveRankOneSolutions_equiv hm_gt hm c V)
end ProjectiveSolutionOrbits
end PrimeOrbitDecompositionAndSegre
section RandomSubspaceModel
private lemma sum_fintype_subsingleton {α β : Type*} [AddCommMonoid β] (i₁ i₂ : Fintype α)
    (f : α → β) : @Finset.sum α β _ (@Finset.univ α i₁) f =
      @Finset.sum α β _ (@Finset.univ α i₂) f := by cases Subsingleton.elim i₁ i₂; rfl
/-- Number of `F`-rational projective rank-1 lines contained in an `F`-subspace
`L₀ ≤ M_{a × b}(F)` over a finite field `F` (`article_asiacrypt.tex:1425`). -/
noncomputable def rationalRankOneCount {F : Type*} [Field F] [Finite F] {a b : ℕ}
    (L₀ : Submodule F (Matrix (Fin a) (Fin b) F)) : ℕ :=
  let _ := Fintype.ofFinite {L₁ : rankOneLines F a b // L₁.1 ≤ L₀}
  Fintype.card {L₁ : rankOneLines F a b // L₁.1 ≤ L₀}
/-- Unfolding identity for `rationalRankOneCount`. -/
theorem rationalRankOneCount_def {F : Type*} [Field F] [Finite F] {a b : ℕ}
    (L₀ : Submodule F (Matrix (Fin a) (Fin b) F)) :
    rationalRankOneCount L₀ = Nat.card {L₁ : rankOneLines F a b // L₁.1 ≤ L₀} := by
  let _ := Fintype.ofFinite {L₁ : rankOneLines F a b // L₁.1 ≤ L₀}
  exact Nat.card_eq_fintype_card.symm
private lemma sum_rationalRankOneCount_eq_mul (F : Type*) [Field F] [Fintype F] {a b r₀ : ℕ}
    [Fintype {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀}]
    (hr₀ : 1 ≤ r₀) : ∑ L₀ : {L : Submodule F (Matrix (Fin a) (Fin b) F) //
        Module.finrank F L = r₀}, rationalRankOneCount L₀.1 =
      Nat.card (rankOneLines F a b) * qBinom (Fintype.card F) (a * b - 1) (r₀ - 1) := by
  classical
  let _ := Fintype.ofFinite (rankOneLines F a b)
  let Gr := {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀}
  let Inc := {p : Gr × rankOneLines F a b // p.1.1 ≥ p.2.1}
  let e₁ : Inc ≃ Σ L₀ : Gr, {L₁ : rankOneLines F a b // L₁.1 ≤ L₀.1} :=
    ⟨fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : Inc ≃ Σ L₁ : rankOneLines F a b, {L₀ : Gr // L₁.1 ≤ L₀.1} :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun p ↦ ⟨⟨p.2.1, p.1⟩, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hconst (L₁ : rankOneLines F a b) : Fintype.card {L₀ : Gr // L₁.1 ≤ L₀.1} =
      qBinom (Fintype.card F) (a * b - 1) (r₀ - 1) := by
    let esub : {L₀ : Gr // L₁.1 ≤ L₀.1} ≃ {L₀ : Submodule F (Matrix (Fin a) (Fin b) F) //
        L₁.1 ≤ L₀ ∧ L₀ ≤ ⊤ ∧ Module.finrank F L₀ = Module.finrank F L₁.1 + (r₀ - 1)} :=
      ⟨fun ⟨⟨L₀, _⟩, hle⟩ ↦ ⟨L₀, hle, le_top, by rw [L₁.2.1]; omega⟩,
        fun ⟨L₀, hle, _, hdim⟩ ↦ ⟨⟨L₀, by rw [L₁.2.1] at hdim; omega⟩, hle⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr esub, ← Nat.card_eq_fintype_card,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : L₁.1 ≤ ⊤) (r₀ - 1),
      Nat.card_eq_fintype_card, L₁.2.1, finrank_top, Module.finrank_matrix, Fintype.card_fin,
      Fintype.card_fin, Module.finrank_self F, mul_one]
  calc ∑ L₀ : Gr, rationalRankOneCount L₀.1
      = Fintype.card Inc := by
        rw [Fintype.card_congr e₁, Fintype.card_sigma]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [rationalRankOneCount_def, Nat.card_eq_fintype_card]
    _ = Nat.card (rankOneLines F a b) * qBinom (Fintype.card F) (a * b - 1) (r₀ - 1) := by
        rw [Fintype.card_congr e₂, Fintype.card_sigma]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [Nat.card_eq_fintype_card]
private lemma qBinom_sub_one_div_qBinom_eq {q : ℝ} (hq : 1 < q) {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) :
    qBinom q (n - 1) (r - 1) / qBinom q n r = (q ^ r - 1) / (q ^ n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_sub_one, qBinom_eq_prod_div_prod hq (by omega : s ≤ m),
    qBinom_eq_prod_div_prod hq hrn, Finset.prod_range_succ' (f := fun j ↦ q ^ (m + 1 - j) - 1),
    Nat.sub_zero, Finset.prod_range_succ (f := fun j ↦ q ^ (j + 1) - 1)]
  simp only [Nat.add_sub_add_right]
  have hp1 : (∏ j ∈ Finset.range s, (q ^ (m - j) - 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun j hj ↦ (sub_pos.mpr (one_lt_pow₀ hq (by have := Finset.mem_range.mp hj; omega))).ne'
  have hp2 : (∏ j ∈ Finset.range s, (q ^ (j + 1) - 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun j _ ↦ (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero j))).ne'
  field_simp [hp1, hp2, (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero m))).ne',
    (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero s))).ne']
/-- **Exact Expected Number of Rational Rank-1 Lines** (`eq:Ea1_asymp_general`,
`article_asiacrypt.tex:1439-1449`): under the uniform distribution on `Gr(r₀, M_{a × b}(F_q))`
(`1 ≤ r₀ ≤ a * b`), the expected value of `a₁(L₀)` equals
`((q^r₀ - 1)(q^a - 1)(q^b - 1)) / ((q - 1)^2 (q^(a*b) - 1))`. -/
theorem expected_rationalRankOne_eq (F : Type*) [Field F] [Fintype F] {a b r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) (hr₀_le : r₀ ≤ a * b) :
    let _ : Fintype {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀} :=
      Fintype.ofFinite _
    let q : ℝ := Fintype.card F
    (∑ L₀ : {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀},
        (rationalRankOneCount L₀.1 : ℝ)) /
      (qBinom (Fintype.card F) (a * b) r₀ : ℝ) =
      ((q ^ r₀ - 1) * (q ^ a - 1) * (q ^ b - 1)) / ((q - 1) ^ 2 * (q ^ (a * b) - 1)) := by
  intro instGr q
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hsum : (∑ L₀ : {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀},
        (rationalRankOneCount L₀.1 : ℝ)) = (Nat.card (rankOneLines F a b) : ℝ) *
        ((qBinom (Fintype.card F) (a * b - 1) (r₀ - 1) : ℕ) : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using
      congrArg (Nat.cast (R := ℝ)) (@sum_rationalRankOneCount_eq_mul F _ _ a b r₀ instGr hr₀)
  rw [hsum, mul_div_assoc, natCard_rankOneLines_real_eq, qBinom_natCast,
    qBinom_sub_one_div_qBinom_eq hq hr₀ hr₀_le]
  dsimp [q]; field_simp [sub_ne_zero.mpr hq.ne',
    (sub_pos.mpr (one_lt_pow₀ hq (lt_of_lt_of_le hr₀ hr₀_le).ne')).ne']
/-- **Markov Bound for Rational Rank-1 Solutions** (`eq:Markov_bound`,
`article_asiacrypt.tex:1463-1467`): the uniform Grassmannian probability `Pr[1 ≤ a₁(L₀)]` is
bounded above by the expectation `𝔼[a₁(L₀)]`. -/
theorem markov_prob_rationalRankOne_pos (F : Type*) [Field F] [Fintype F] {a b r₀ : ℕ}
    (hr₀_le : r₀ ≤ a * b) :
    let _ : Fintype {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀} :=
      Fintype.ofFinite _
    (Nat.card {L₀ : {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀} //
        1 ≤ rationalRankOneCount L₀.1} : ℝ) /
      (qBinom (Fintype.card F) (a * b) r₀ : ℝ) ≤
      (∑ L₀ : {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀},
          (rationalRankOneCount L₀.1 : ℝ)) /
        (qBinom (Fintype.card F) (a * b) r₀ : ℝ) := by
  intro instGr; classical
  have hden : (0 : ℝ) < qBinom (Fintype.card F : ℝ) (a * b) r₀ := by
    rw [← qBinom_natCast]; exact_mod_cast (Nat.qBinom_pos (Fintype.card F) hr₀_le : 0 < _)
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_le_sum fun L₀ _ ↦ by split_ifs with h <;> simp_all
end RandomSubspaceModel
section DimAUpperSharpRepairAndCounterexample
/-- Number `a_m(V)` of size-`m` Frobenius orbits in `𝒮(V)` (`eq:count_prime`,
`article_asiacrypt.tex:1402-1407`). -/
noncomputable def fullOrbitCount {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] {m n k ℓ₁ ℓ₂ : ℕ} (hm : Module.finrank F E = m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : ℕ :=
  let _ := frobMulAction hm c V
  Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod m))
      (projectiveRankOneSolutions F E c V) //
    Nat.card {x : projectiveRankOneSolutions F E c V //
      (Quotient.mk'' x : MulAction.orbitRel.Quotient (Multiplicative (ZMod m))
        (projectiveRankOneSolutions F E c V)) = ω} = m}
/-- Unfolding identity for `fullOrbitCount`. -/
theorem fullOrbitCount_def {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    {m n k ℓ₁ ℓ₂ : ℕ} (hm : Module.finrank F E = m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    let _ := frobMulAction hm c V
    fullOrbitCount hm c V =
      Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod m))
          (projectiveRankOneSolutions F E c V) //
        Nat.card {x : projectiveRankOneSolutions F E c V //
          (Quotient.mk'' x : MulAction.orbitRel.Quotient (Multiplicative (ZMod m))
            (projectiveRankOneSolutions F E c V)) = ω} = m} := by rfl
/-- **Deterministic Orbit-Count Reduction** (`prop:dimA_upper`, `eq:count_prime`,
`article_asiacrypt.tex:1402-1407, 1468-1476`): for prime `m = [E : F]`, under the empirical EGMC
assumption that there is a unique size-`m` Frobenius orbit (`a_m(V) = 1`), the projective rank-1
solution set satisfies `#𝒮(V) > m` if and only if `1 ≤ a₁(V)`. -/
theorem card_projectiveRankOneSolutions_gt_iff_rationalRankOneCount_pos {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] [Finite E] {m n k ℓ₁ ℓ₂ : ℕ} (hm_prime : Nat.Prime m)
    (hm : Module.finrank F E = m) (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (ha_m : fullOrbitCount hm c V = 1) :
    m < Nat.card (projectiveRankOneSolutions F E c V) ↔
      1 ≤ rationalRankOneCount (kernelMatSpaceF F c V) := by
  have hdecomp := projectiveRankOneSolutions_prime_card_eq hm_prime hm c V
  have hfix := natCard_fixedPoints_projectiveRankOneSolutions_eq hm_prime.one_lt hm c V
  dsimp only [fullOrbitCount] at ha_m
  dsimp only at hdecomp hfix
  rw [hdecomp, ha_m, mul_one, hfix, rationalRankOneCount_def]
  omega
/-- **Macaulay Dimension Lower Bridge from Rational Rank-1 Solutions** (`prop:dimA_upper`,
`article_asiacrypt.tex:1374-1478`): for prime `m = [E : F]`, under `a_m(V) = 1`, if every
projective rank-1 solution in `𝒮(V)` injects into `zeroLocus E (affineMinorIdeal K t₀)` on a
finite-dimensional affine chart `t₀`, then `1 ≤ a₁(V)` implies `m < dim_F A`. -/
theorem finrank_quotient_gt_of_rationalRankOneCount_pos {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {m n k ℓ₁ ℓ₂ ρ : ℕ} (hm_prime : Nat.Prime m)
    (hm : Module.finrank F E = m) (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F)
    {K : Fin ρ → Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F} {t₀ : Fin ρ}
    [FiniteDimensional F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀)]
    {ι : projectiveRankOneSolutions F E c V → (Fin (ρ - 1) → E)}
    (hι_inj : Function.Injective ι)
    (hι_mem : ∀ x, ι x ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀))
    (ha_m : fullOrbitCount hm c V = 1)
    (ha₁ : 1 ≤ rationalRankOneCount (kernelMatSpaceF F c V)) :
    m < Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) := by
  have hgt : m < Nat.card (projectiveRankOneSolutions F E c V) :=
    (card_projectiveRankOneSolutions_gt_iff_rationalRankOneCount_pos hm_prime hm c V ha_m).mpr ha₁
  let _ := Fintype.ofFinite (projectiveRankOneSolutions F E c V)
  let e := Fintype.equivFin (projectiveRankOneSolutions F E c V)
  have hle : Fintype.card (projectiveRankOneSolutions F E c V) ≤
      Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) :=
    MvPolynomial.finrank_quotient_ge_of_inj_zeroLocus (affineMinorIdeal K t₀)
      (hι_inj.comp e.symm.injective) (fun i ↦ hι_mem (e.symm i))
  rw [Nat.card_eq_fintype_card] at hgt
  exact lt_of_lt_of_le hgt hle
/-- **Macaulay Dimension Equivalence under Radical Chart Completeness** (`prop:dimA_upper`,
`article_asiacrypt.tex:1374-1478`): for prime `m = [E : F]`, under `a_m(V) = 1` and the
radical/chart-completeness identification `dim_F A = #𝒮(V)`, `m < dim_F A` holds if and only if
`1 ≤ a₁(V)`. -/
theorem finrank_quotient_gt_iff_rationalRankOneCount_pos {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite E] {m n k ℓ₁ ℓ₂ ρ : ℕ} (hm_prime : Nat.Prime m)
    (hm : Module.finrank F E = m) (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F)
    {K : Fin ρ → Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F} {t₀ : Fin ρ}
    (hdim_eq : Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) =
      Nat.card (projectiveRankOneSolutions F E c V))
    (ha_m : fullOrbitCount hm c V = 1) :
    m < Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) ↔
      1 ≤ rationalRankOneCount (kernelMatSpaceF F c V) := by
  rw [hdim_eq]
  exact card_projectiveRankOneSolutions_gt_iff_rationalRankOneCount_pos hm_prime hm c V ha_m
/-- Sharp repaired upper bound on the exact random-subspace expectation formula for all real
`q > 1` (`eq:Ea1_asymp_general`, `eq:Ea1_special`, `article_asiacrypt.tex:1439-1462`). -/
theorem expected_rationalRankOne_formula_le_sharp {q : ℝ} (hq : 1 < q) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (ℓ₁ : ℕ) :
    let a := k + 1; let b := m + ℓ₁; let r₀ := m + (k + 1) * ℓ₁
    ((q ^ r₀ - 1) * (q ^ a - 1) * (q ^ b - 1)) / ((q - 1) ^ 2 * (q ^ (a * b) - 1)) ≤
      (q / (q - 1)) ^ 2 * q ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ)) := by
  intro a b r₀
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hr₀_le : r₀ ≤ a * b := by dsimp [a, b, r₀]; nlinarith
  have hden : 0 < q ^ (a * b) - 1 := sub_pos.mpr (one_lt_pow₀ hq (by positivity))
  have ha0 : 0 ≤ q ^ a - 1 := (sub_pos.mpr (one_lt_pow₀ hq (by omega))).le
  have hb0 : 0 ≤ q ^ b - 1 := (sub_pos.mpr (one_lt_pow₀ hq (by omega))).le
  have hrat : (q ^ r₀ - 1) / (q ^ (a * b) - 1) ≤ q ^ r₀ / q ^ (a * b) := by
    rw [div_le_div_iff₀ hden (pow_pos hq0 _)]; nlinarith [pow_le_pow_right₀ hq.le hr₀_le]
  have hz : q ^ (r₀ : ℤ) * q ^ (a : ℤ) * q ^ (b : ℤ) / q ^ ((a * b : ℕ) : ℤ) =
      q ^ (2 : ℤ) * q ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ)) := by
    simp only [← zpow_add₀ hq0.ne', ← zpow_sub₀ hq0.ne']; congr 1; dsimp [r₀, a, b]; ring
  calc ((q ^ r₀ - 1) * (q ^ a - 1) * (q ^ b - 1)) / ((q - 1) ^ 2 * (q ^ (a * b) - 1))
      = ((q ^ r₀ - 1) / (q ^ (a * b) - 1)) * (((q ^ a - 1) * (q ^ b - 1)) / (q - 1) ^ 2) := by
        field_simp [hqm1.ne', hden.ne']
    _ ≤ (q ^ r₀ / q ^ (a * b)) * ((q ^ a * q ^ b) / (q - 1) ^ 2) := mul_le_mul hrat
        (div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hb0
          (pow_nonneg hq0.le _)) (sq_nonneg _)) (div_nonneg (mul_nonneg ha0 hb0) (sq_nonneg _))
        (by positivity)
    _ = (q ^ (r₀ : ℤ) * q ^ (a : ℤ) * q ^ (b : ℤ) / q ^ ((a * b : ℕ) : ℤ)) / (q - 1) ^ 2 := by
        simp only [zpow_natCast]; ring
    _ = (q / (q - 1)) ^ 2 * q ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ)) := by
        rw [hz, zpow_two]; field_simp [hqm1.ne']
/-- **Sharp Repaired `prop:dimA_upper` Real Bound** (`prop:dimA_upper`,
`article_asiacrypt.tex:1374-1381, 1439-1478`): for all `2 ≤ q`, `1 ≤ k`, `1 ≤ m`, and `ℓ₁ : ℕ`,
the exact expectation formula is bounded by `(q / (q - 1)) ^ 2 * q ^ ((1 - k)(m - 1) + ℓ₁)` and
by `4 * q ^ ((1 - k)(m - 1) + ℓ₁)`. -/
theorem expected_rationalRankOne_le_sharp {q : ℝ} (hq : 2 ≤ q) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (ℓ₁ : ℕ) :
    let a := k + 1; let b := m + ℓ₁; let r₀ := m + (k + 1) * ℓ₁
    ((q ^ r₀ - 1) * (q ^ a - 1) * (q ^ b - 1)) / ((q - 1) ^ 2 * (q ^ (a * b) - 1)) ≤
        (q / (q - 1)) ^ 2 * q ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ)) ∧
      ((q ^ r₀ - 1) * (q ^ a - 1) * (q ^ b - 1)) / ((q - 1) ^ 2 * (q ^ (a * b) - 1)) ≤
        4 * q ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ)) := by
  have h1 := expected_rationalRankOne_formula_le_sharp (by linarith : 1 < q) hk hm ℓ₁
  have hratio : q / (q - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [div_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ q - 1)])
    (zpow_nonneg (by linarith) _))⟩
/-- **Sharp Repaired Random-Subspace Probability Bound** (`prop:dimA_upper`,
`article_asiacrypt.tex:1374-1381, 1439-1478`): over any finite field `F` of cardinality `q` and
parameters `1 ≤ k`, `1 ≤ m`, `ℓ₁ : ℕ`, this theorem bounds `Pr[1 ≤ a₁(L₀)]` in the random-subspace
model by `(q / (q - 1)) ^ 2 * q ^ ((1 - k)(m - 1) + ℓ₁)` and by `4 * q ^ ((1 - k)(m - 1) + ℓ₁)`.
The deterministic reduction between `1 ≤ a₁(V)`, `#𝒮(V) > m`, and `dim_{F_q} A > m` under
`Nat.Prime m`, `a_m(V) = 1`, and `dim A = #𝒮(V)` is formalized by
`card_projectiveRankOneSolutions_gt_iff_rationalRankOneCount_pos`,
`finrank_quotient_gt_of_rationalRankOneCount_pos`, and
`finrank_quotient_gt_iff_rationalRankOneCount_pos`. -/
theorem prob_dimA_gt_of_randomSubspace_le_sharp (F : Type*) [Field F] [Fintype F] {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (ℓ₁ : ℕ) :
    let _ : Fintype {L : Submodule F (Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F) //
        Module.finrank F L = m + (k + 1) * ℓ₁} := Fintype.ofFinite _
    let q : ℝ := Fintype.card F
    let p : ℝ := (Nat.card {L₀ : {L : Submodule F (Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F) //
          Module.finrank F L = m + (k + 1) * ℓ₁} // 1 ≤ rationalRankOneCount L₀.1} : ℝ) /
        (qBinom (Fintype.card F) ((k + 1) * (m + ℓ₁)) (m + (k + 1) * ℓ₁) : ℝ)
    p ≤ (q / (q - 1)) ^ 2 * q ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ)) ∧
      p ≤ 4 * q ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ)) := by
  intro instGr q p; let a := k + 1; let b := m + ℓ₁; let r₀ := m + (k + 1) * ℓ₁
  have hr₀_le : r₀ ≤ a * b := by dsimp [a, b, r₀]; nlinarith
  have hmarkov := markov_prob_rationalRankOne_pos F (a := a) (b := b) (r₀ := r₀) hr₀_le
  have hexp := expected_rationalRankOne_eq F (by dsimp [r₀]; omega) hr₀_le
  dsimp only at hmarkov hexp; rw [sum_fintype_subsingleton _ instGr] at hmarkov hexp
  have hsharp := expected_rationalRankOne_le_sharp
    (by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F) : (2 : ℝ) ≤ Fintype.card F)
    hk hm ℓ₁
  exact ⟨hmarkov.trans (hexp ▸ hsharp.1), hmarkov.trans (hexp ▸ hsharp.2)⟩
section CounterexampleF2
private lemma natCard_distinct_pairs_eq (α : Type*) [Finite α] :
    Nat.card {p : α × α // p.1 ≠ p.2} = Nat.card α * (Nat.card α - 1) := by
  classical
  have h1 : Nat.card {p : α × α // p.1 ≠ p.2} + Nat.card α = Nat.card α * Nat.card α := by
    rw [← Nat.card_sum, Nat.card_congr (⟨Sum.elim (·.1) (fun x ↦ (x, x)),
      fun p ↦ if h : p.1 = p.2 then Sum.inr p.1 else Sum.inl ⟨p, h⟩,
      by rintro (⟨⟨x, y⟩, hne⟩ | x) <;> simp [*],
      fun ⟨x, y⟩ ↦ by by_cases h : x = y <;> simp [h]⟩ :
      {p : α × α // p.1 ≠ p.2} ⊕ α ≃ α × α), Nat.card_prod]
  rw [Nat.mul_sub_left_distrib, mul_one]; omega
private lemma sum_rationalRankOnePairCount_eq_mul (F : Type*) [Field F] [Fintype F]
    {a b r₀ : ℕ}
    [Fintype {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀}]
    (hr₀ : 2 ≤ r₀) :
    ∑ L₀ : {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀},
        rationalRankOneCount L₀.1 * (rationalRankOneCount L₀.1 - 1) =
      Nat.card (rankOneLines F a b) * (Nat.card (rankOneLines F a b) - 1) *
        qBinom (Fintype.card F) (a * b - 2) (r₀ - 2) := by
  classical
  let S₀ := rankOneLines F a b
  let _ := Fintype.ofFinite S₀
  let Gr := {L : Submodule F (Matrix (Fin a) (Fin b) F) // Module.finrank F L = r₀}
  have hsup_dim (L₁ L₂ : S₀) (hne : L₁ ≠ L₂) :
      Module.finrank F ↥(L₁.1 ⊔ L₂.1) = 2 := by
    have hinf0 : Module.finrank F ↥(L₁.1 ⊓ L₂.1) = 0 := by
      have hle := (Submodule.finrank_mono (inf_le_left : L₁.1 ⊓ L₂.1 ≤ L₁.1)).trans_eq L₁.2.1
      by_contra h0
      have h1 : Module.finrank F ↥(L₁.1 ⊓ L₂.1) = 1 := by omega
      exact hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans L₁.2.1.symm)) ▸ inf_le_right)
        (L₁.2.1.trans L₂.2.1.symm)))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L₁.1 L₂.1
    rw [L₁.2.1, L₂.2.1, hinf0] at hsup; omega
  let Pairs := {q : S₀ × S₀ // q.1 ≠ q.2}
  let Inc := {p : Gr × Pairs // p.2.1.1.1 ⊔ p.2.1.2.1 ≤ p.1.1}
  let e₁ : Inc ≃ Σ L₀ : Gr,
      {q : {L₁ : S₀ // L₁.1 ≤ L₀.1} × {L₁ : S₀ // L₁.1 ≤ L₀.1} // q.1 ≠ q.2} :=
    ⟨fun ⟨⟨L₀, ⟨⟨L₁, L₂⟩, hne⟩⟩, hle⟩ ↦
        ⟨L₀, ⟨(⟨L₁, le_sup_left.trans hle⟩, ⟨L₂, le_sup_right.trans hle⟩),
          fun h ↦ hne (Subtype.ext (congr_arg (·.1.1) h))⟩⟩,
      fun ⟨L₀, ⟨⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩, hne⟩⟩ ↦
        ⟨⟨L₀, ⟨(L₁, L₂), fun h ↦ hne (Subtype.ext h)⟩⟩, sup_le h₁ h₂⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : Inc ≃ Σ q : Pairs, {L₀ : Gr // q.1.1.1 ⊔ q.1.2.1 ≤ L₀.1} :=
    ⟨fun ⟨⟨L₀, q⟩, hle⟩ ↦ ⟨q, ⟨L₀, hle⟩⟩,
      fun ⟨q, ⟨L₀, hle⟩⟩ ↦ ⟨⟨L₀, q⟩, hle⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hconst (q : Pairs) : Nat.card {L₀ : Gr // q.1.1.1 ⊔ q.1.2.1 ≤ L₀.1} =
      qBinom (Fintype.card F) (a * b - 2) (r₀ - 2) := by
    let W := q.1.1.1 ⊔ q.1.2.1
    have hW : Module.finrank F W = 2 := hsup_dim q.1.1 q.1.2 q.2
    let esub : {L₀ : Gr // W ≤ L₀.1} ≃ {L₀ : Submodule F (Matrix (Fin a) (Fin b) F) //
        W ≤ L₀ ∧ L₀ ≤ ⊤ ∧ Module.finrank F L₀ = Module.finrank F W + (r₀ - 2)} :=
      ⟨fun ⟨⟨L₀, _⟩, hle⟩ ↦ ⟨L₀, hle, le_top, by rw [hW]; omega⟩,
        fun ⟨L₀, hle, _, hdim⟩ ↦ ⟨⟨L₀, by rw [hW] at hdim; omega⟩, hle⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr esub,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : W ≤ ⊤) (r₀ - 2),
      Nat.card_eq_fintype_card, hW, finrank_top, Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one]
  have hL : ∑ L₀ : Gr, rationalRankOneCount L₀.1 * (rationalRankOneCount L₀.1 - 1) =
      Fintype.card Inc := by
    rw [Fintype.card_congr e₁, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun L₀ _ ↦ by
      rw [← Nat.card_eq_fintype_card, natCard_distinct_pairs_eq, rationalRankOneCount_def]
  rw [hL, Fintype.card_congr e₂, Fintype.card_sigma,
    Finset.sum_congr rfl fun q _ ↦ Nat.card_eq_fintype_card.symm.trans (hconst q),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    natCard_distinct_pairs_eq]
private lemma two_mul_le_ite_add_mul_sub_one (n : ℕ) :
    2 * n ≤ (if 1 ≤ n then 2 else 0) + n * (n - 1) := by
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · simp only [Nat.le_add_left, ite_true, Nat.add_one_sub_one]; nlinarith
private lemma prop_dimA_upper_counterexample_of_card_eq_two (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) :
    let _ : Fintype {L : Submodule F (Matrix (Fin 3) (Fin 3) F) // Module.finrank F L = 3} :=
      Fintype.ofFinite _
    let Gr := {L : Submodule F (Matrix (Fin 3) (Fin 3) F) // Module.finrank F L = 3}
    let expVal : ℝ := (∑ L₀ : Gr, (rationalRankOneCount L₀.1 : ℝ)) /
        (qBinom (Fintype.card F) (3 * 3) 3 : ℝ)
    let probVal : ℝ := (Nat.card {L₀ : Gr // 1 ≤ rationalRankOneCount L₀.1} : ℝ) /
        (qBinom (Fintype.card F) (3 * 3) 3 : ℝ)
    Nat.Prime 3 ∧ 2 ≤ (2 : ℕ) ∧ (2 : ℕ) < 3 ∧
      Nat.card (rankOneLines F 3 3) = 49 ∧ Nat.card Gr = 788035 ∧
      expVal = 49 / 73 ∧ (2 : ℝ) ^ ((1 - (2 : ℤ)) * ((3 : ℤ) - 1) + (0 : ℤ)) < expVal ∧
      379603 ≤ Nat.card {L₀ : Gr // 1 ≤ rationalRankOneCount L₀.1} ∧
      (379603 : ℝ) / 788035 ≤ probVal ∧
      (2 : ℝ) ^ ((1 - (2 : ℤ)) * ((3 : ℤ) - 1) + (0 : ℤ)) < probVal := by
  classical
  intro instGr Gr expVal probVal
  have hS₀ : Nat.card (rankOneLines F 3 3) = 49 := by
    rw [natCard_rankOneLines_eq, hF]; decide
  have hq82 : qBinom (Fintype.card F) (3 * 3 - 1) (3 - 1) = 10795 := by
    rw [hF, show 3 * 3 - 1 = 8 from rfl, show 3 - 1 = 2 from rfl]
    have h : ((qBinom (2 : ℕ) 8 2 : ℕ) : ℝ) = (10795 : ℕ) := by
      rw [qBinom_natCast, Nat.cast_ofNat,
        qBinom_eq_prod_div_prod (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 8)]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]
      norm_num
    exact_mod_cast h
  have hq93 : qBinom (Fintype.card F) (3 * 3) 3 = 788035 := by
    rw [hF, show 3 * 3 = 9 from rfl]
    have h : ((qBinom (2 : ℕ) 9 3 : ℕ) : ℝ) = (788035 : ℕ) := by
      rw [qBinom_natCast, Nat.cast_ofNat,
        qBinom_eq_prod_div_prod (by norm_num : (1 : ℝ) < 2) (by decide : 3 ≤ 9)]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]
      norm_num
    exact_mod_cast h
  have hq71 : qBinom (Fintype.card F) (3 * 3 - 2) (3 - 2) = 127 := by
    rw [hF, show 3 * 3 - 2 = 7 from rfl, show 3 - 2 = 1 from rfl, qBinom_one_right]
    norm_num [Finset.sum_range_succ]
  have hGr : Nat.card Gr = 788035 := by
    rw [Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one, hq93]
  have hexp : expVal = 49 / 73 := by
    have h := expected_rationalRankOne_eq F (a := 3) (b := 3) (r₀ := 3) (by decide) (by decide)
    dsimp only at h; dsimp only [expVal]; rw [sum_fintype_subsingleton instGr _, h, hF]
    norm_num
  have hsum_nat : ∑ L₀ : Gr, rationalRankOneCount L₀.1 = 528955 := by
    rw [sum_rationalRankOneCount_eq_mul F (a := 3) (b := 3) (r₀ := 3) (by decide), hS₀, hq82]
  have hpair_nat : ∑ L₀ : Gr, rationalRankOneCount L₀.1 * (rationalRankOneCount L₀.1 - 1) =
      298704 := by
    rw [sum_rationalRankOnePairCount_eq_mul F (a := 3) (b := 3) (r₀ := 3) (by decide), hS₀, hq71]
  have hfilter : ∑ L₀ : Gr, (if 1 ≤ rationalRankOneCount L₀.1 then 2 else 0) =
      2 * Nat.card {L₀ : Gr // 1 ≤ rationalRankOneCount L₀.1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L₀ _ ↦ by split_ifs <;> simp
  have hbonf : 2 * ∑ L₀ : Gr, rationalRankOneCount L₀.1 ≤
      2 * Nat.card {L₀ : Gr // 1 ≤ rationalRankOneCount L₀.1} +
        ∑ L₀ : Gr, rationalRankOneCount L₀.1 * (rationalRankOneCount L₀.1 - 1) := by
    rw [← hfilter, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun L₀ _ ↦ two_mul_le_ite_add_mul_sub_one (rationalRankOneCount L₀.1)
  have hpos_ge : 379603 ≤ Nat.card {L₀ : Gr // 1 ≤ rationalRankOneCount L₀.1} := by omega
  have hprob_ge : (379603 : ℝ) / 788035 ≤ probVal := by
    dsimp only [probVal]
    rw [← qBinom_natCast, hq93, show ((788035 : ℕ) : ℝ) = 788035 by norm_num]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hpos_ge) (by norm_num)
  exact ⟨by decide, le_rfl, by decide, hS₀, hGr, hexp, by rw [hexp]; norm_num, hpos_ge,
    hprob_ge, lt_of_lt_of_le (by norm_num) hprob_ge⟩
/-- **Counterexample to Unadjusted `prop:dimA_upper`**
(`article_asiacrypt.tex:1374-1381, 1439-1478`): at `F = ZMod 2, k = 2, m = 3, ℓ₁ = 0`
(`Nat.Prime 3`, `2 ≤ k`, `k < m`, `a = 3`, `b = 3`, `r₀ = 3`), the unadjusted bound
`q ^ ((1 - k)(m - 1) + ℓ₁) = 1 / 4` fails strictly for both expectation and probability:
`𝔼[a₁] = 49 / 73 > 1 / 4` and `Pr[a₁ ≥ 1] ≥ 379603 / 788035 > 1 / 4`. -/
theorem prop_dimA_upper_counterexample :
    let _ : Fintype {L : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) //
        Module.finrank (ZMod 2) L = 3} := Fintype.ofFinite _
    let Gr := {L : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) //
        Module.finrank (ZMod 2) L = 3}
    let expVal : ℝ := (∑ L₀ : Gr, (rationalRankOneCount L₀.1 : ℝ)) /
        (qBinom (Fintype.card (ZMod 2)) (3 * 3) 3 : ℝ)
    let probVal : ℝ := (Nat.card {L₀ : Gr // 1 ≤ rationalRankOneCount L₀.1} : ℝ) /
        (qBinom (Fintype.card (ZMod 2)) (3 * 3) 3 : ℝ)
    Nat.Prime 3 ∧ 2 ≤ (2 : ℕ) ∧ (2 : ℕ) < 3 ∧
      Nat.card (rankOneLines (ZMod 2) 3 3) = 49 ∧ Nat.card Gr = 788035 ∧
      expVal = 49 / 73 ∧ (2 : ℝ) ^ ((1 - (2 : ℤ)) * ((3 : ℤ) - 1) + (0 : ℤ)) < expVal ∧
      379603 ≤ Nat.card {L₀ : Gr // 1 ≤ rationalRankOneCount L₀.1} ∧
      (379603 : ℝ) / 788035 ≤ probVal ∧
      (2 : ℝ) ^ ((1 - (2 : ℤ)) * ((3 : ℤ) - 1) + (0 : ℤ)) < probVal :=
  prop_dimA_upper_counterexample_of_card_eq_two (ZMod 2) (ZMod.card 2)
/-- Explicit universal refutation of the unadjusted `prop:dimA_upper` bound across all universes
(`article_asiacrypt.tex:1374-1381, 1472-1478`). -/
theorem not_prop_dimA_upper_unadjusted :
    ¬ (∀ (F : Type*) [Field F] [Fintype F] (k m ℓ₁ : ℕ),
        Nat.Prime m → 2 ≤ k → k < m →
        (Nat.card {L₀ : {L : Submodule F (Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F) //
              Module.finrank F L = m + (k + 1) * ℓ₁} //
            1 ≤ rationalRankOneCount L₀.1} : ℝ) /
          (qBinom (Fintype.card F) ((k + 1) * (m + ℓ₁)) (m + (k + 1) * ℓ₁) : ℝ) ≤
            (Fintype.card F : ℝ) ^ ((1 - (k : ℤ)) * ((m : ℤ) - 1) + (ℓ₁ : ℤ))) := by
  intro h
  let F := ULift (ZMod 2)
  have hinst := h F 2 3 0 (by decide) le_rfl (by decide)
  obtain ⟨-, -, -, -, -, -, -, -, -, hgt⟩ :=
    prop_dimA_upper_counterexample_of_card_eq_two F (Fintype.card_ulift (ZMod 2))
  rw [Fintype.card_ulift, ZMod.card] at hinst hgt
  norm_num at hinst hgt
  linarith
end CounterexampleF2
end DimAUpperSharpRepairAndCounterexample
end Papers.arxiv_2608_03328
