module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.LpBasics

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.PrincipalIdealDomain
import Papers.arxiv_2607_19946.LpRatPoly

/-!
# Unit-Distance Freeness of `sphereTupleInterLp` for Rational `q > 1`

Completes the rational `ℓ_q` unit-distance freeness argument supporting Claim 6 (`main.tex:480-493`)
of Didin and Voronov (2026), *"The chromatic number of Euclidean space with dense color classes"*
(`arXiv:2607.19946`) for rational `q > 1`:

1. **Single-sphere coordinate algebraicity (`isAlgebraic_coord_of_piLp_dist_one`)**: if `p` lies
   at `ℓ_q`-distance `1` from `y` and all coordinates of `y` and all coordinates of `p` except `i₀`
   lie in `K = ℚ(T)`, then `p i₀` is algebraic over `K`.
2. **Two-sphere coordinate algebraicity (`isAlgebraic_two_coords_of_two_piLp_dist_one`)**: if
   `y₁ i₁ ≠ y₂ i₁` and `p` lies at `ℓ_q`-distance `1` from both `y₁` and `y₂`, then both `p i₀`
   and `p i₁` are algebraic over `ℚ(T)` via Bezout coprimality of the irreducible monic resultants
   `shiftedPairPoly` in `(RatFunc L)[Z]` (`LpRatPoly`).
3. **Unit-distance freeness (`unitDistFreeLp_sphereTupleInter_gt_one`)**: for any rational `q > 1`,
   `sphereTupleInterLp (ENNReal.ofReal q) X₀` is unit-distance-free whenever `X₀` has indexed
   algebraically independent coordinates over `ℚ`.

## Main declarations

- `Papers.arxiv_2607_19946.unitDistFreeLp_sphereTupleInter_gt_one`

## Source correspondence

- `main.tex:480-493` (Claim 6, `p ∈ ℚ`, `p > 1` case):
  `unitDistFreeLp_sphereTupleInter_gt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph
open scoped ENNReal Polynomial nonZeroDivisors

section LpRatFreeness

private def realToComplexHom : ℝ →+* ℂ where
  toFun := Complex.ofReal
  map_one' := Complex.ofReal_one
  map_mul' := Complex.ofReal_mul
  map_zero' := Complex.ofReal_zero
  map_add' := Complex.ofReal_add

private lemma realToComplexHom_injective : Function.Injective realToComplexHom :=
  Complex.ofReal_injective

private lemma isAlgebraic_coord_of_piLp_dist_one {q : ℚ} (hq : 1 < q) {n : ℕ}
    (T : Finset ℝ) (y p : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) (i₀ : Fin n)
    (hy : ∀ i : Fin n, y i ∈ T) (hp : ∀ i : Fin n, i ≠ i₀ → p i ∈ T)
    (hd : Dist.dist p y = 1) :
    IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) (p i₀) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  rw [piLp_dist_eq_one_iff_rpow hqR] at hd
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have ha_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_eq : (a : ℤ) = q.num := Int.natAbs_of_nonneg ha_pos.le
  have ha : 0 < a := Int.natAbs_pos.mpr ha_pos.ne'
  have hb : 0 < b := q.den_nz.bot_lt
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [← Rat.num_div_den q]
    push_cast [← ha_eq]
    rfl
  have hd' : ∑ i : Fin n, |p i - y i| ^ ((a : ℝ) / (b : ℝ)) = 1 := by
    simpa only [hq_eq] using hd
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (T : Set ℝ)
  have hyK : ∀ i : Fin n, y i ∈ K := fun i ↦ IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hy i)
  have hpK : ∀ i : Fin n, i ≠ i₀ → p i ∈ K := fun i hi ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hp i hi)
  let t : Fin n → ℝ := fun i ↦ |p i - y i| ^ ((a : ℝ) / (b : ℝ))
  have ht_alg : ∀ i : Fin n, i ≠ i₀ → IsAlgebraic K (t i) := by
    intro i hi
    obtain ⟨σ, _, hσ⟩ := abs_rpow_pow_denom (a := a) hb (p i - y i)
    have hrhsK : ((σ : ℝ) * (p i - y i)) ^ a ∈ K :=
      K.pow_mem (K.mul_mem (K.algebraMap_mem σ) (K.sub_mem (hpK i hi) (hyK i))) a
    let rK : K := ⟨((σ : ℝ) * (p i - y i)) ^ a, hrhsK⟩
    refine ⟨Polynomial.X ^ b - Polynomial.C rK, ?_, ?_⟩
    · intro h0
      have hd0 := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hd0
      omega
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change t i ^ b - ((σ : ℝ) * (p i - y i)) ^ a = 0
      dsimp only [t]
      rw [hσ, sub_self]
  let L : IntermediateField K ℝ :=
    IntermediateField.adjoin K (Set.image t (Finset.univ.erase i₀ : Finset (Fin n)))
  have hfin : FiniteDimensional K L := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz ↦ ?_
    rcases hz with ⟨i, hi, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp (ht_alg i (Finset.ne_of_mem_erase (Finset.mem_coe.mp hi)))
  have halg_KL : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have hti₀_mem : t i₀ ∈ L := by
    have heq : t i₀ = 1 - ∑ i ∈ Finset.univ.erase i₀, t i := by
      have hsum := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i₀)
      dsimp only [t] at hsum ⊢
      linarith [hd']
    rw [heq]
    refine L.sub_mem L.one_mem (L.sum_mem fun i hi ↦ ?_)
    exact IntermediateField.subset_adjoin K _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  have hpi₀_algL : IsAlgebraic L (p i₀) := by
    obtain ⟨σ, hσ1, hσ⟩ := abs_rpow_pow_denom (a := a) hb (p i₀ - y i₀)
    have hσ_ne : σ ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
    have hlhsL : t i₀ ^ b ∈ L := L.pow_mem hti₀_mem b
    let lhsL : L := ⟨t i₀ ^ b, hlhsL⟩
    let σL : L := ⟨(σ : ℝ), (IntermediateField.algebraMap_mem L) ⟨(σ : ℝ), K.algebraMap_mem σ⟩⟩
    let y₀L : L := ⟨y i₀, (IntermediateField.algebraMap_mem L) ⟨y i₀, hyK i₀⟩⟩
    let f : Polynomial L :=
      (Polynomial.C σL * (Polynomial.X - Polynomial.C y₀L)) ^ a - Polynomial.C lhsL
    have hne0 : σL ≠ 0 := by
      intro h
      exact hσ_ne (Rat.cast_eq_zero.mp (congrArg Subtype.val h))
    have hf_lead : f.coeff a = σL ^ a := by
      let lin : Polynomial L := Polynomial.C σL * Polynomial.X - Polynomial.C (σL * y₀L)
      have hsub : f = lin ^ a - Polynomial.C lhsL := by
        simp only [f, lin, mul_sub, map_mul]
      rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero ha.ne', sub_zero]
      have hlin_deg : lin.natDegree = 1 := by
        rw [Polynomial.natDegree_sub_C]
        exact Polynomial.natDegree_C_mul_X _ hne0
      have hc1 : lin.coeff 1 = σL := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_eq_left rfl,
          Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero]
      have hlin_lead : lin.leadingCoeff = σL := by
        rw [Polynomial.leadingCoeff, hlin_deg, hc1]
      have hpow_deg : (lin ^ a).natDegree = a := by
        rw [Polynomial.natDegree_pow' (by rw [hlin_lead]; exact pow_ne_zero _ hne0),
          hlin_deg, mul_one]
      have hlead_pow : (lin ^ a).leadingCoeff = σL ^ a := by
        rw [Polynomial.leadingCoeff_pow, hlin_lead]
      rwa [Polynomial.leadingCoeff, hpow_deg] at hlead_pow
    have hf_ne : f ≠ 0 := by
      intro h0
      have hc := congrArg (fun q' : Polynomial L ↦ q'.coeff a) h0
      rw [hf_lead, Polynomial.coeff_zero] at hc
      have hr0 : (σ : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hσ_ne)
      exact hr0 (congrArg Subtype.val hc)
    refine ⟨f, hf_ne, ?_⟩
    simp only [f, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    change ((σ : ℝ) * (p i₀ - y i₀)) ^ a - t i₀ ^ b = 0
    dsimp only [t]
    rw [hσ, sub_self]
  have : Algebra.IsAlgebraic K L := halg_KL
  exact hpi₀_algL.restrictScalars K

private lemma isAlgebraic_two_coords_of_two_piLp_dist_one {q : ℚ} (hq : 1 < q) {n : ℕ}
    (T : Finset ℝ) (y₁ y₂ p : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ))
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hdiff : y₁ i₁ ≠ y₂ i₁)
    (hy₁ : ∀ i : Fin n, y₁ i ∈ T) (hy₂ : ∀ i : Fin n, y₂ i ∈ T)
    (hp : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → p i ∈ T)
    (hd₁ : Dist.dist p y₁ = 1) (hd₂ : Dist.dist p y₂ = 1) :
    IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) (p i₀) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) (p i₁) := by
  classical
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  rw [piLp_dist_eq_one_iff_rpow hqR] at hd₁ hd₂
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have ha_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_eq : (a : ℤ) = q.num := Int.natAbs_of_nonneg ha_pos.le
  have hb : 1 ≤ b := q.den_nz.bot_lt
  have hcop : Nat.Coprime a b := q.reduced
  have ha2 : 2 ≤ a := by
    have hq_rat : (1 : ℚ) < (a : ℚ) / (b : ℚ) := by
      calc (1 : ℚ) < q := hq
        _ = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = (a : ℚ) / (b : ℚ) := by rw [← ha_eq]; push_cast; rfl
    have hlt_q : (b : ℚ) < (a : ℚ) := (one_lt_div (by exact_mod_cast hb)).mp hq_rat
    have hlt : b < a := by exact_mod_cast hlt_q
    omega
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [← Rat.num_div_den q]
    push_cast [← ha_eq]
    rfl
  have hd₁' : ∑ i : Fin n, |p i - y₁ i| ^ ((a : ℝ) / (b : ℝ)) = 1 := by
    simpa only [hq_eq] using hd₁
  have hd₂' : ∑ i : Fin n, |p i - y₂ i| ^ ((a : ℝ) / (b : ℝ)) = 1 := by
    simpa only [hq_eq] using hd₂
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (T : Set ℝ)
  have hy₁K : ∀ i : Fin n, y₁ i ∈ K := fun i ↦ IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hy₁ i)
  have hy₂K : ∀ i : Fin n, y₂ i ∈ K := fun i ↦ IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hy₂ i)
  have hpK : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → p i ∈ K := fun i h0 h1 ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hp i h0 h1)
  let S_rest : Finset (Fin n) := Finset.univ \ {i₀, i₁}
  have hsplit_sum : ∀ g : Fin n → ℝ,
      ∑ i : Fin n, g i = g i₀ + g i₁ + ∑ i ∈ S_rest, g i := fun g ↦ by
    have hmem0 : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
    have hmem1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
    have hS : S_rest = (Finset.univ.erase i₀).erase i₁ := by
      ext i
      simp [S_rest, Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [← Finset.add_sum_erase _ g hmem0, ← Finset.add_sum_erase _ g hmem1, hS]
    ring
  let t₁ : Fin n → ℝ := fun i ↦ |p i - y₁ i| ^ ((a : ℝ) / (b : ℝ))
  let t₂ : Fin n → ℝ := fun i ↦ |p i - y₂ i| ^ ((a : ℝ) / (b : ℝ))
  let c₁ : ℝ := 1 - ∑ i ∈ S_rest, t₁ i
  let c₂ : ℝ := 1 - ∑ i ∈ S_rest, t₂ i
  have ht₁_sum : t₁ i₀ + t₁ i₁ = c₁ := by
    have h1 := hsplit_sum t₁
    dsimp only [t₁] at h1 ⊢
    linarith [hd₁']
  have ht₂_sum : t₂ i₀ + t₂ i₁ = c₂ := by
    have h2 := hsplit_sum t₂
    dsimp only [t₂] at h2 ⊢
    linarith [hd₂']
  have hrpow_eq_zero : ∀ {u v : ℝ}, |u - v| ^ ((a : ℝ) / (b : ℝ)) = 0 → u = v := by
    intro u v h0
    have hexp_ne : (a : ℝ) / (b : ℝ) ≠ 0 := by positivity
    have habs : |u - v| = 0 := (Real.rpow_eq_zero (abs_nonneg _) hexp_ne).mp h0
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  by_cases hc₁ : c₁ = 0
  · have ht₁_nn0 : 0 ≤ t₁ i₀ := Real.rpow_nonneg (abs_nonneg _) _
    have ht₁_nn1 : 0 ≤ t₁ i₁ := Real.rpow_nonneg (abs_nonneg _) _
    have hp0 : p i₀ = y₁ i₀ := hrpow_eq_zero (by linarith)
    have hp1 : p i₁ = y₁ i₁ := hrpow_eq_zero (by linarith)
    rw [hp0, hp1]
    exact ⟨(isIntegral_algebraMap (R := K) (x := ⟨y₁ i₀, hy₁K i₀⟩)).isAlgebraic,
      (isIntegral_algebraMap (R := K) (x := ⟨y₁ i₁, hy₁K i₁⟩)).isAlgebraic⟩
  by_cases hc₂ : c₂ = 0
  · have ht₂_nn0 : 0 ≤ t₂ i₀ := Real.rpow_nonneg (abs_nonneg _) _
    have ht₂_nn1 : 0 ≤ t₂ i₁ := Real.rpow_nonneg (abs_nonneg _) _
    have hp0 : p i₀ = y₂ i₀ := hrpow_eq_zero (by linarith)
    have hp1 : p i₁ = y₂ i₁ := hrpow_eq_zero (by linarith)
    rw [hp0, hp1]
    exact ⟨(isIntegral_algebraMap (R := K) (x := ⟨y₂ i₀, hy₂K i₀⟩)).isAlgebraic,
      (isIntegral_algebraMap (R := K) (x := ⟨y₂ i₁, hy₂K i₁⟩)).isAlgebraic⟩
  let S_t : Finset ℝ := (S_rest.image t₁) ∪ (S_rest.image t₂)
  let L : IntermediateField K ℝ := IntermediateField.adjoin K (S_t : Set ℝ)
  have ht_alg_mem : ∀ i ∈ S_rest, IsAlgebraic K (t₁ i) ∧ IsAlgebraic K (t₂ i) := by
    intro i hi
    have hi01 : i ≠ i₀ ∧ i ≠ i₁ := by simpa [S_rest] using hi
    constructor
    · obtain ⟨σ, _, hσ⟩ := abs_rpow_pow_denom (a := a) hb (p i - y₁ i)
      let rK : K := ⟨((σ : ℝ) * (p i - y₁ i)) ^ a,
        K.pow_mem (K.mul_mem (K.algebraMap_mem σ) (K.sub_mem (hpK i hi01.1 hi01.2) (hy₁K i))) a⟩
      refine ⟨Polynomial.X ^ b - Polynomial.C rK, ?_, ?_⟩
      · intro h0
        have hd0 := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero]
          at hd0
        omega
      · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change t₁ i ^ b - ((σ : ℝ) * (p i - y₁ i)) ^ a = 0
        dsimp only [t₁]; rw [hσ, sub_self]
    · obtain ⟨σ, _, hσ⟩ := abs_rpow_pow_denom (a := a) hb (p i - y₂ i)
      let rK : K := ⟨((σ : ℝ) * (p i - y₂ i)) ^ a,
        K.pow_mem (K.mul_mem (K.algebraMap_mem σ) (K.sub_mem (hpK i hi01.1 hi01.2) (hy₂K i))) a⟩
      refine ⟨Polynomial.X ^ b - Polynomial.C rK, ?_, ?_⟩
      · intro h0
        have hd0 := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero]
          at hd0
        omega
      · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change t₂ i ^ b - ((σ : ℝ) * (p i - y₂ i)) ^ a = 0
        dsimp only [t₂]; rw [hσ, sub_self]
  have hfin_KL : FiniteDimensional K L := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz ↦ ?_
    rw [Finset.mem_coe] at hz
    rcases Finset.mem_union.mp hz with hz₁ | hz₂
    · rcases Finset.mem_image.mp hz₁ with ⟨i, hi, rfl⟩
      exact isAlgebraic_iff_isIntegral.mp (ht_alg_mem i hi).1
    · rcases Finset.mem_image.mp hz₂ with ⟨i, hi, rfl⟩
      exact isAlgebraic_iff_isIntegral.mp (ht_alg_mem i hi).2
  have halg_KL : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have hc₁L_mem : c₁ ∈ L := by
    refine L.sub_mem L.one_mem (L.sum_mem fun i hi ↦ ?_)
    exact IntermediateField.subset_adjoin K (S_t : Set ℝ)
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
  have hc₂L_mem : c₂ ∈ L := by
    refine L.sub_mem L.one_mem (L.sum_mem fun i hi ↦ ?_)
    exact IntermediateField.subset_adjoin K (S_t : Set ℝ)
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  let c₁L : L := ⟨c₁, hc₁L_mem⟩
  let c₂L : L := ⟨c₂, hc₂L_mem⟩
  have hc₁L_ne : c₁L ≠ 0 := fun h ↦ hc₁ (congrArg Subtype.val h)
  have hc₂L_ne : c₂L ≠ 0 := fun h ↦ hc₂ (congrArg Subtype.val h)
  let y₁₀L : L := ⟨y₁ i₀, IntermediateField.algebraMap_mem L ⟨y₁ i₀, hy₁K i₀⟩⟩
  let y₁₁L : L := ⟨y₁ i₁, IntermediateField.algebraMap_mem L ⟨y₁ i₁, hy₁K i₁⟩⟩
  let y₂₀L : L := ⟨y₂ i₀, IntermediateField.algebraMap_mem L ⟨y₂ i₀, hy₂K i₀⟩⟩
  let y₂₁L : L := ⟨y₂ i₁, IntermediateField.algebraMap_mem L ⟨y₂ i₁, hy₂K i₁⟩⟩
  obtain ⟨σ₁₀, hσ₁₀_s, hσ₁₀⟩ := abs_rpow_pow_denom (a := a) hb (p i₀ - y₁ i₀)
  obtain ⟨σ₁₁, hσ₁₁_s, hσ₁₁⟩ := abs_rpow_pow_denom (a := a) hb (p i₁ - y₁ i₁)
  obtain ⟨σ₂₀, hσ₂₀_s, hσ₂₀⟩ := abs_rpow_pow_denom (a := a) hb (p i₀ - y₂ i₀)
  obtain ⟨σ₂₁, hσ₂₁_s, hσ₂₁⟩ := abs_rpow_pow_denom (a := a) hb (p i₁ - y₂ i₁)
  have hσ_L : ∀ σ : ℚ, σ = 1 ∨ σ = -1 → (σ : L) = 1 ∨ (σ : L) = -1 := fun σ h ↦ by
    rcases h with rfl | rfl <;> simp
  let u₁ : L := (-1) ^ b * (σ₁₁ : L) ^ (a * b)
  let u₂ : L := (-1) ^ b * (σ₂₁ : L) ^ (a * b)
  let P₁ : (L[X])[X] :=
    Polynomial.C (Polynomial.C u₁) *
      shiftedPairPoly c₁L y₁₀L y₁₁L (σ₁₀ : L) (σ₁₁ : L) a b
  let P₂ : (L[X])[X] :=
    Polynomial.C (Polynomial.C u₂) *
      shiftedPairPoly c₂L y₂₀L y₂₁L (σ₂₀ : L) (σ₂₁ : L) a b
  let fR : L →+* ℝ := L.val
  let evP : (L[X])[X] →+* ℝ := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom fR (p i₀)) (p i₁)
  have hevP₁ : evP P₁ = 0 := by
    have hs := shiftedPairPoly_eval_eq_zero fR (c := c₁L) (y₀ := y₁₀L) (y₁ := y₁₁L)
      (σ₀ := (σ₁₀ : L)) (σ₁ := (σ₁₁ : L)) (p₀ := p i₀) (p₁ := p i₁) (t₁ := t₁ i₀) (t₂ := t₁ i₁)
      hb (by simpa [fR, t₁] using hσ₁₀) (by simpa [fR, t₁] using hσ₁₁) ht₁_sum
    simp only [evP, P₁, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [hs, mul_zero]
  have hevP₂ : evP P₂ = 0 := by
    have hs := shiftedPairPoly_eval_eq_zero fR (c := c₂L) (y₀ := y₂₀L) (y₁ := y₂₁L)
      (σ₀ := (σ₂₀ : L)) (σ₁ := (σ₂₁ : L)) (p₀ := p i₀) (p₁ := p i₁) (t₁ := t₂ i₀) (t₂ := t₂ i₁)
      hb (by simpa [fR, t₂] using hσ₂₀) (by simpa [fR, t₂] using hσ₂₁) ht₂_sum
    simp only [evP, P₂, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [hs, mul_zero]
  have hP₁_prop := shiftedPairPoly_monic_natDegree_nextCoeff c₁L y₁₀L y₁₁L (σ₁₀ : L) (σ₁₁ : L)
    ha2 hb (hσ_L σ₁₁ hσ₁₁_s)
  have hP₂_prop := shiftedPairPoly_monic_natDegree_nextCoeff c₂L y₂₀L y₂₁L (σ₂₀ : L) (σ₂₁ : L)
    ha2 hb (hσ_L σ₂₁ hσ₂₁_s)
  have hP₁_mon : P₁.Monic := hP₁_prop.2.1
  have hP₂_mon : P₂.Monic := hP₂_prop.2.1
  let fℂ : L →+* ℂ := realToComplexHom.comp L.val
  have halg_p0L : IsAlgebraic L (p i₀) := by
    by_contra hnot_alg
    let algRF := algebraMap L[X] (RatFunc L)
    let Q₁ : (RatFunc L)[X] := P₁.map algRF
    let Q₂ : (RatFunc L)[X] := P₂.map algRF
    have hQ₁_irr : Irreducible Q₁ :=
      shiftedPairPoly_irreducible_ratFunc fℂ hc₁L_ne ha2 hb hcop
        (hσ_L σ₁₀ hσ₁₀_s) (hσ_L σ₁₁ hσ₁₁_s)
    have hQ₂_irr : Irreducible Q₂ :=
      shiftedPairPoly_irreducible_ratFunc fℂ hc₂L_ne ha2 hb hcop
        (hσ_L σ₂₀ hσ₂₀_s) (hσ_L σ₂₁ hσ₂₁_s)
    have hQ₁_mon : Q₁.Monic := hP₁_mon.map algRF
    have hQ₂_mon : Q₂.Monic := hP₂_mon.map algRF
    have hQ_ne : Q₁ ≠ Q₂ := by
      intro heq
      have hc := congrArg (fun q' : (RatFunc L)[X] ↦ q'.coeff (a * b - 1)) heq
      simp only [Q₁, Q₂, Polynomial.coeff_map] at hc
      have hc_poly := RatFunc.algebraMap_injective L hc
      rw [hP₁_prop.2.2.2, hP₂_prop.2.2.2] at hc_poly
      have hcL' : (a * b : L) * y₁₁L = (a * b : L) * y₂₁L :=
        Polynomial.C_injective (neg_inj.mp hc_poly)
      have hab_ne : (a * b : L) ≠ 0 := by
        have hpos : 0 < a * b := Nat.mul_pos (by omega) hb
        exact_mod_cast hpos.ne'
      have hy_eqL : y₁₁L = y₂₁L := mul_left_cancel₀ hab_ne hcL'
      exact hdiff (congrArg Subtype.val hy_eqL)
    have hQ_not_dvd : ¬ Q₁ ∣ Q₂ := by
      intro hdvd
      have hass : Associated Q₁ Q₂ :=
        (((hQ₂_irr.dvd_iff).mp hdvd).resolve_left hQ₁_irr.not_isUnit).symm
      exact hQ_ne (Polynomial.eq_of_monic_of_associated hQ₁_mon hQ₂_mon hass)
    have hcopQ : IsCoprime Q₁ Q₂ := hQ₁_irr.coprime_iff_not_dvd.mpr hQ_not_dvd
    rcases hcopQ with ⟨U, V, hUV⟩
    let φ : L[X] →+* ℝ := Polynomial.eval₂RingHom fR (p i₀)
    have hφ_nz : L[X]⁰ ≤ ℝ⁰.comap φ := by
      intro g hg
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      exact hnot_alg ⟨g, nonZeroDivisors.ne_zero hg, h0⟩
    let ψ : RatFunc L →+* ℝ := RatFunc.liftRingHom φ hφ_nz
    let evQ : (RatFunc L)[X] →+* ℝ := Polynomial.eval₂RingHom ψ (p i₁)
    have hev_Q : ∀ P : (L[X])[X], evQ (P.map algRF) = evP P := by
      intro P
      dsimp only [evQ, evP]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
      have hcomp : ψ.comp algRF = φ := RatFunc.liftRingHom_comp_algebraMap φ hφ_nz
      change Polynomial.eval₂ (ψ.comp algRF) (p i₁) P = _
      rw [hcomp]
    have hev_one := congrArg evQ hUV
    rw [map_add, map_mul, map_mul, map_one, hev_Q P₁, hev_Q P₂, hevP₁, hevP₂, mul_zero, mul_zero,
      add_zero] at hev_one
    exact zero_ne_one hev_one
  let M : IntermediateField (↥L) ℝ := IntermediateField.adjoin (↥L) {p i₀}
  have : FiniteDimensional (↥L) M :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg_p0L)
  have halg_LM : Algebra.IsAlgebraic (↥L) M := Algebra.IsAlgebraic.of_finite (↥L) M
  let p₀M : M := IntermediateField.AdjoinSimple.gen (↥L) (p i₀)
  let φ₀ : L[X] →+* M := Polynomial.eval₂RingHom (algebraMap (↥L) M) p₀M
  let P₁M : M[X] := P₁.map φ₀
  have hP₁M_mon : P₁M.Monic := hP₁_mon.map φ₀
  have halg_p1M : IsAlgebraic M (p i₁) := by
    refine ⟨P₁M, hP₁M_mon.ne_zero, ?_⟩
    have hcomp : (algebraMap M ℝ).comp φ₀ = Polynomial.eval₂RingHom fR (p i₀) := by
      refine Polynomial.ringHom_ext ?_ ?_
      · intro r
        simp [φ₀, fR]
      · simp [φ₀, p₀M]
    change Polynomial.eval₂ (algebraMap M ℝ) (p i₁) (P₁.map φ₀) = 0
    rw [Polynomial.eval₂_map, hcomp]
    exact hevP₁
  have halg_p1L : IsAlgebraic L (p i₁) := by
    have : Algebra.IsAlgebraic (↥L) M := halg_LM
    exact halg_p1M.restrictScalars (↥L)
  have : Algebra.IsAlgebraic K L := halg_KL
  exact ⟨halg_p0L.restrictScalars K, halg_p1L.restrictScalars K⟩

private lemma trdeg_adjoin_two_step_lp (T S₁ S₂ : Finset ℝ)
    (hS₁ : ∀ x ∈ S₁, IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) x)
    (hS₂ : ∀ x ∈ S₂, IsAlgebraic (IntermediateField.adjoin ℚ ((T ∪ S₁ : Finset ℝ) : Set ℝ)) x) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((T ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ)) ≤
      (T.card : Cardinal) := by
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (T : Set ℝ)
  let K₁ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ((T ∪ S₁ : Finset ℝ) : Set ℝ)
  let K₂ : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ ((T ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ)
  have hK₁_eq : K₁ = (IntermediateField.adjoin K₀ (S₁ : Set ℝ)).restrictScalars ℚ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← IntermediateField.adjoin_union]
    simp [K₁, Finset.coe_union]
  have hK₂_eq : K₂ = (IntermediateField.adjoin K₁ (S₂ : Set ℝ)).restrictScalars ℚ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← IntermediateField.adjoin_union]
    simp only [K₂, Finset.coe_union, ← Set.union_assoc]
  have halg₁ : Algebra.IsAlgebraic K₀ (IntermediateField.adjoin K₀ (S₁ : Set ℝ)) :=
    IntermediateField.isAlgebraic_adjoin fun x hx ↦
      isAlgebraic_iff_isIntegral.mp (hS₁ x (Finset.mem_coe.mp hx))
  have halg₂ : Algebra.IsAlgebraic K₁ (IntermediateField.adjoin K₁ (S₂ : Set ℝ)) :=
    IntermediateField.isAlgebraic_adjoin fun x hx ↦
      isAlgebraic_iff_isIntegral.mp (hS₂ x (Finset.mem_coe.mp hx))
  have htr₁ : Algebra.trdeg ℚ K₁ = Algebra.trdeg ℚ K₀ := by
    have h0 : Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (S₁ : Set ℝ)) = 0 :=
      trdeg_eq_zero
    have hadd := trdeg_add_eq ℚ K₀ (A := IntermediateField.adjoin K₀ (S₁ : Set ℝ))
    have htrK₁ : Algebra.trdeg ℚ K₁ =
        Algebra.trdeg ℚ (IntermediateField.adjoin K₀ (S₁ : Set ℝ)) := by
      rw [hK₁_eq]; rfl
    rw [htrK₁, ← hadd, h0, add_zero]
  have htr₂ : Algebra.trdeg ℚ K₂ = Algebra.trdeg ℚ K₁ := by
    have h0 : Algebra.trdeg K₁ (IntermediateField.adjoin K₁ (S₂ : Set ℝ)) = 0 :=
      trdeg_eq_zero
    have hadd := trdeg_add_eq ℚ K₁ (A := IntermediateField.adjoin K₁ (S₂ : Set ℝ))
    have htrK₂ : Algebra.trdeg ℚ K₂ =
        Algebra.trdeg ℚ (IntermediateField.adjoin K₁ (S₂ : Set ℝ)) := by
      rw [hK₂_eq]; rfl
    rw [htrK₂, ← hadd, h0, add_zero]
  rw [htr₂, htr₁]
  have hK₀_eq : K₀ = IntermediateField.adjoin ℚ ((T ∪ (∅ : Finset ℝ) : Finset ℝ) : Set ℝ) := by
    simp [K₀]
  rw [hK₀_eq]
  exact trdeg_intermediateField_adjoin_union_le T ∅ (fun x hx ↦ absurd hx (Finset.notMem_empty x))

private lemma unitDistFreeLp_sphereTupleInter_gt_one_dim1 {q : ℚ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal (q : ℝ))]
    {X₀ : Set (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin 1 ↦ ℝ))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin 1 ↦ ℝ)⦄,
      y₁ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ →
      y₂ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  intro y₁ y₂ hy₁ hy₂ hd
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hdist1 : ∀ u v : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin 1 ↦ ℝ),
      Dist.dist u v = 1 → |u 0 - v 0| = 1 := by
    intro u v h
    rw [piLp_dist_eq_one_iff_rpow hqR, Fin.sum_univ_one] at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.rpow_lt_one (abs_nonneg _) hlt hq_pos
      linarith
    · have := Real.one_lt_rpow hgt hq_pos
      linarith
  rw [mem_sphereTupleInterLp_iff] at hy₁ hy₂
  rcases hy₁ with ⟨x₁, _, hx₁mem, hx₁d⟩
  rcases hy₂ with ⟨x₂, _, hx₂mem, hx₂d⟩
  have hd1 : |x₁ 0 0 - y₁ 0| = 1 := hdist1 _ _ (hx₁d 0)
  have hd2 : |x₂ 0 0 - y₂ 0| = 1 := hdist1 _ _ (hx₂d 0)
  have hd12 : |y₁ 0 - y₂ 0| = 1 := hdist1 _ _ hd
  have hq_diff : ∃ c : ℚ, c ≠ 0 ∧ x₁ 0 0 - x₂ 0 0 = (c : ℝ) := by
    rw [abs_eq (by positivity)] at hd1 hd2 hd12
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd12 with h12 | h12
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
    · exact ⟨3, by norm_num, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-3, by norm_num, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  obtain ⟨c, hc0, hceq⟩ := hq_diff
  have hx₁' : WithLp.ofLp (x₁ 0) ∈ WithLp.ofLp '' X₀ := ⟨x₁ 0, hx₁mem 0, rfl⟩
  have hx₂' : WithLp.ofLp (x₂ 0) ∈ WithLp.ofLp '' X₀ := ⟨x₂ 0, hx₂mem 0, rfl⟩
  let a₁ : (WithLp.ofLp '' X₀) × Fin 1 := (⟨WithLp.ofLp (x₁ 0), hx₁'⟩, (0 : Fin 1))
  let a₂ : (WithLp.ofLp '' X₀) × Fin 1 := (⟨WithLp.ofLp (x₂ 0), hx₂'⟩, (0 : Fin 1))
  let p : MvPolynomial ((WithLp.ofLp '' X₀) × Fin 1) ℚ :=
    MvPolynomial.X a₁ - MvPolynomial.X a₂ - MvPolynomial.C c
  have hp0 : MvPolynomial.aeval
      (fun q' : (WithLp.ofLp '' X₀) × Fin 1 ↦ (q'.1 : Fin 1 → ℝ) q'.2) p = 0 := by
    simp [p, a₁, a₂, hceq]
  have hp_eq := algebraicIndependent_iff.mp hXi p hp0
  have hev : MvPolynomial.eval 0 p = 0 := by rw [hp_eq, map_zero]
  simp only [p, map_sub, MvPolynomial.eval_X, Pi.zero_apply, sub_zero, MvPolynomial.eval_C,
    zero_sub, neg_eq_zero] at hev
  exact hc0 hev

private lemma unitDistFreeLp_sphereTupleInter_gt_one_ge_two {q : ℚ} (hq : 1 < q) {n : ℕ}
    (hn2 : 2 ≤ n) [Fact (1 ≤ ENNReal.ofReal (q : ℝ))]
    {X₀ : Set (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)⦄,
      y₁ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ →
      y₂ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  classical
  intro y₁ y₂ hy₁ hy₂ hd12
  rw [mem_sphereTupleInterLp_iff] at hy₁ hy₂
  rcases hy₁ with ⟨x₁, hx₁inj, hx₁mem, hx₁d⟩
  rcases hy₂ with ⟨x₂, hx₂inj, hx₂mem, hx₂d⟩
  have hy_ne : y₁ ≠ y₂ := fun h ↦ by simp [h] at hd12
  have hex_i1 : ∃ i₁ : Fin n, y₁ i₁ ≠ y₂ i₁ := by
    by_contra h
    push Not at h
    exact hy_ne (PiLp.ext h)
  obtain ⟨i₁, hi₁_diff⟩ := hex_i1
  have herase_ne : (Finset.univ.erase i₁ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
    omega
  obtain ⟨i₀, hi₀_mem⟩ := herase_ne
  have hne : i₀ ≠ i₁ := Finset.ne_of_mem_erase hi₀_mem
  let P₁ : Finset (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) := Finset.univ.image x₁
  let P₂ : Finset (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) := Finset.univ.image x₂
  let A : Finset (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) := P₁ ∩ P₂
  let P : Finset (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) := P₁ ∪ P₂
  let B : Finset (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) := P \ A
  have hP₁_card : P₁.card = n := by
    rw [Finset.card_image_of_injective _ hx₁inj, Finset.card_fin]
  have hP₂_card : P₂.card = n := by
    rw [Finset.card_image_of_injective _ hx₂inj, Finset.card_fin]
  have hPA : A ⊆ P := Finset.inter_subset_left.trans Finset.subset_union_left
  have hP_card : P.card + A.card = 2 * n := by
    have h := Finset.card_union_add_card_inter P₁ P₂
    rw [hP₁_card, hP₂_card] at h
    exact by dsimp only [P, A]; omega
  have hB_card : B.card + A.card = P.card := Finset.card_sdiff_add_card_eq_card hPA
  have hlin_card : 2 * A.card + B.card = 2 * n := by omega
  let T_y : Finset ℝ := (Finset.univ.image y₁) ∪ ((Finset.univ.erase i₀).image y₂)
  let T_A : Finset ℝ := A.biUnion fun p ↦ ((Finset.univ.erase i₀).erase i₁).image p
  let T_B : Finset ℝ := B.biUnion fun p ↦ (Finset.univ.erase i₀).image p
  let T_base : Finset ℝ := T_y ∪ (T_A ∪ T_B)
  have hT_y_card : T_y.card ≤ 2 * n - 1 := by
    have h1 : (Finset.univ.image y₁ : Finset ℝ).card ≤ n := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := fun i : Fin n ↦ y₁ i)
    have h2 : ((Finset.univ.erase i₀).image y₂ : Finset ℝ).card ≤ n - 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have h3 := Finset.card_union_le (Finset.univ.image y₁) ((Finset.univ.erase i₀).image y₂)
    dsimp only [T_y]
    omega
  have hT_A_card : T_A.card ≤ A.card * (n - 2) := by
    have hcard_e : ((Finset.univ.erase i₀).erase i₁ : Finset (Fin n)).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      omega
    calc T_A.card ≤ ∑ p ∈ A, (((Finset.univ.erase i₀).erase i₁).image p).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ A, (n - 2) := Finset.sum_le_sum fun p _ ↦
          Finset.card_image_le.trans (le_of_eq hcard_e)
      _ = A.card * (n - 2) := by simp
  have hT_B_card : T_B.card ≤ B.card * (n - 1) := by
    have hcard_e : (Finset.univ.erase i₀ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    calc T_B.card ≤ ∑ p ∈ B, ((Finset.univ.erase i₀).image p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ B, (n - 1) := Finset.sum_le_sum fun p _ ↦
          Finset.card_image_le.trans (le_of_eq hcard_e)
      _ = B.card * (n - 1) := by simp
  have hT_base_lt : T_base.card < P.card * n := by
    have hu1 : T_base.card ≤ T_y.card + (T_A.card + T_B.card) :=
      (Finset.card_union_le T_y (T_A ∪ T_B)).trans
        (Nat.add_le_add_left (Finset.card_union_le T_A T_B) _)
    have hA_mul : A.card * (n - 2) + 2 * A.card = A.card * n := by
      rw [mul_comm 2 A.card, ← mul_add, Nat.sub_add_cancel hn2]
    have hB_mul : B.card * (n - 1) + B.card = B.card * n := by
      conv_lhs => rhs; rw [← mul_one B.card]
      rw [← mul_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hP_mul : A.card * n + B.card * n = P.card * n := by
      rw [← add_mul, add_comm A.card B.card, hB_card]
    omega
  let S₁ : Finset ℝ := {y₂ i₀}
  let S₂ : Finset ℝ := (A.biUnion fun p ↦ {p i₀, p i₁}) ∪ (B.biUnion fun p ↦ {p i₀})
  have hS₁_alg : ∀ x ∈ S₁, IsAlgebraic (IntermediateField.adjoin ℚ (T_base : Set ℝ)) x := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine isAlgebraic_coord_of_piLp_dist_one hq T_base y₁ y₂ i₀ ?_ ?_ (by rwa [_root_.dist_comm])
    · intro i
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i)))
    · intro i hi
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))
  have hy₁_T₁ : ∀ i : Fin n, y₁ i ∈ T_base ∪ S₁ := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hy₂_T₁ : ∀ i : Fin n, y₂ i ∈ T_base ∪ S₁ := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))))
  have hS₂_alg : ∀ x ∈ S₂,
      IsAlgebraic (IntermediateField.adjoin ℚ ((T_base ∪ S₁ : Finset ℝ) : Set ℝ)) x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · rcases Finset.mem_biUnion.mp hxA with ⟨p, hpA, hxp⟩
      have hp1 : p ∈ P₁ := (Finset.mem_inter.mp hpA).1
      have hp2 : p ∈ P₂ := (Finset.mem_inter.mp hpA).2
      rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j₂, _, hj₂⟩
      have hd₁ : Dist.dist (x₁ j₁) y₁ = 1 := hx₁d j₁
      have hd₂ : Dist.dist (x₁ j₁) y₂ = 1 := by rw [← hj₂]; exact hx₂d j₂
      have hpair := isAlgebraic_two_coords_of_two_piLp_dist_one hq (T_base ∪ S₁) y₁ y₂ (x₁ j₁)
        hne hi₁_diff hy₁_T₁ hy₂_T₁ ?_ hd₁ hd₂
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with rfl | rfl
        · exact hpair.1
        · exact hpair.2
      · intro i hi0 hi1
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_biUnion.mpr ⟨x₁ j₁, hpA, Finset.mem_image_of_mem _ ?_⟩
        exact Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩
    · rcases Finset.mem_biUnion.mp hxB with ⟨p, hpB, hxp⟩
      rw [Finset.mem_singleton] at hxp
      subst hxp
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hpB).1
      have hp_rest : ∀ i : Fin n, i ≠ i₀ → p i ∈ T_base ∪ S₁ := fun i hi0 ↦
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)⟩)))
      rcases Finset.mem_union.mp hpP with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
        exact isAlgebraic_coord_of_piLp_dist_one hq (T_base ∪ S₁) y₁ (x₁ j) i₀ hy₁_T₁ hp_rest
          (hx₁d j)
      · rcases Finset.mem_image.mp hp2 with ⟨j, _, rfl⟩
        exact isAlgebraic_coord_of_piLp_dist_one hq (T_base ∪ S₁) y₂ (x₂ j) i₀ hy₂_T₁ hp_rest
          (hx₂d j)
  have htr_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ ((T_base ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ)) ≤
      (T_base.card : Cardinal) :=
    trdeg_adjoin_two_step_lp T_base S₁ S₂ hS₁_alg hS₂_alg
  have hPX : ∀ p ∈ P, p ∈ X₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
      exact hx₁mem j
    · rcases Finset.mem_image.mp hp2 with ⟨j, _, rfl⟩
      exact hx₂mem j
  let incl : ↥P × Fin n → ↥(WithLp.ofLp '' X₀) × Fin n :=
    fun r ↦ (⟨WithLp.ofLp r.1.1, ⟨r.1.1, hPX r.1.1 r.1.2, rfl⟩⟩, r.2)
  have hincl_inj : Function.Injective incl := by
    rintro ⟨⟨p₁, hp₁⟩, k₁⟩ ⟨⟨p₂, hp₂⟩, k₂⟩ h
    simp only [incl, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext (WithLp.ofLp_injective _ (congrArg Subtype.val h.1))) h.2
  have hP_indep : AlgebraicIndependent ℚ (fun r : ↥P × Fin n ↦ r.1.1 r.2) :=
    hXi.comp incl hincl_inj
  have hP_mem : ∀ r : ↥P × Fin n, r.1.1 r.2 ∈
      IntermediateField.adjoin ℚ ((T_base ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ) := by
    rintro ⟨⟨p, hp⟩, i⟩
    refine IntermediateField.subset_adjoin ℚ _ ?_
    rw [Finset.mem_coe]
    by_cases hpA : p ∈ A
    · by_cases hi0 : i = i₀
      · subst hi0
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        exact Finset.mem_biUnion.mpr ⟨p, hpA, Finset.mem_insert_self _ _⟩
      · by_cases hi1 : i = i₁
        · subst hi1
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          exact Finset.mem_biUnion.mpr ⟨p, hpA,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          exact Finset.mem_biUnion.mpr ⟨p, hpA, Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩)⟩
    · have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨hp, hpA⟩
      by_cases hi0 : i = i₀
      · subst hi0
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_singleton_self _⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)⟩
  have hcard_le := natCard_le_trdeg_of_mem_intermediateField hP_indep hP_mem
  have hnc : Nat.card (↥P × Fin n) = P.card * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  rw [hnc] at hcard_le
  have hlt : (T_base.card : Cardinal) < ((P.card * n : ℕ) : Cardinal) := by
    exact_mod_cast hT_base_lt
  exact absurd (hcard_le.trans htr_le) (not_le_of_gt hlt)

/-- If `q : ℚ` satisfies `1 < q` and `X₀ ⊆ PiLp (ENNReal.ofReal q) (Fin n → ℝ)` has indexed
algebraically independent coordinates over `ℚ`, then `sphereTupleInterLp (ENNReal.ofReal q) X₀` is
unit-distance-free in the `ℓ_q`-metric. -/
theorem unitDistFreeLp_sphereTupleInter_gt_one {q : ℚ} (hq : 1 < q) {n : ℕ}
    [Fact (1 ≤ ENNReal.ofReal (q : ℝ))]
    {X₀ : Set (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)⦄,
      y₁ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ →
      y₂ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    intro y₁ y₂ _ _ hd
    obtain rfl : y₁ = y₂ := Subsingleton.elim y₁ y₂
    simp at hd
  · exact unitDistFreeLp_sphereTupleInter_gt_one_dim1 hq hXi
  · exact unitDistFreeLp_sphereTupleInter_gt_one_ge_two hq hn2 hXi

end LpRatFreeness

end Papers.arxiv_2607_19946
