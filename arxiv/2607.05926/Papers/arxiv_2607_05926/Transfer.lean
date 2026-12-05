module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Quang Ham, Dung The Tran,
   "Erdős--Falconer distance conjecture from an analytic perspective", arXiv:2607.05926,
   https://arxiv.org/abs/2607.05926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05926.Preliminaries
public import PaperLib.Optimization.Minimax.SionMinimax

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Semidefinite Transfer Principle and Conditional $q^m$ Threshold

Sections 1 and 3 of `arXiv:2607.05926` (Le Quang Ham and Dung The Tran,
*Erdős--Falconer distance conjecture from an analytic perspective*):

- `kloosterman_separation_of_lowerBound`, `claim_kloosterman_separation`: minimax separation via
  Sion's minimax theorem producing
  a uniform coefficient system `σ_s ∈ [-1, 1]` with negative signed Kloosterman average on `T`.
- `quantitative_transfer_balanced`, `quantitative_transfer`:
  quantitative dictionary converting a `q^{-θ}`-scale Kloosterman `L¹` lower bound into the
  two-set distance threshold `q^{m + θ}` for `0 < α < 1`, `0 ≤ θ < 1`, `m ≥ 1`.
- `kloosterman_L1_distance`, `kloosterman_L1_distance_balanced_iff`: conditional `q^m`-scale
  Erdős--Falconer distance
  theorem assuming `KloostermanL1Conjecture α` (`0 < α < 1/2`), together with the equivalence
  between the balanced and unbalanced formulations.

## Main declarations

- `Papers.arxiv_2607_05926.kloosterman_separation_of_lowerBound`
- `Papers.arxiv_2607_05926.claim_kloosterman_separation`
- `Papers.arxiv_2607_05926.quantitative_transfer_balanced`
- `Papers.arxiv_2607_05926.quantitative_transfer`
- `Papers.arxiv_2607_05926.kloosterman_L1_distance`
- `Papers.arxiv_2607_05926.kloosterman_L1_distance_balanced_iff`

## Source correspondence

- `Erdos--Falconer_distance_conjecture_from_an_analytic_perspective.tex` (`arXiv:2607.05926`):
  - Section 3: `claim_kloosterman_separation`.
  - Section 1 & Section 3:
    `quantitative_transfer_balanced`, `quantitative_transfer`.
  - Section 1 & Section 3:
    `kloosterman_L1_distance`, `kloosterman_L1_distance_balanced_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05926

open Filter PaperLib.FiniteFieldDistance Matrix

/-! ### Minimax separation for Kloosterman columns -/

section MinimaxSeparation

private noncomputable def kloostermanBilin {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (T : Finset K) (lam : ↥T → ℝ) (tau : K → ℝ) : ℝ :=
  ((Fintype.card K : ℝ) - 1)⁻¹ *
    ∑ s ∈ Finset.univ.erase (0 : K),
      tau s * ∑ t : ↥T, lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re

private lemma kloostermanBilin_convexOn {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (T : Finset K) (tau : K → ℝ) :
    ConvexOn ℝ {lam : ↥T → ℝ | PaperLib.Convex.IsSimplexWeight lam}
      (fun lam ↦ kloostermanBilin e T lam tau) := by
  let φ : (↥T → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun lam ↦ kloostermanBilin e T lam tau
      map_add' := fun lam₁ lam₂ ↦ by
        simp only [kloostermanBilin, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r lam ↦ by
        simp only [kloostermanBilin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 (s : K) :
            tau s * ∑ t : ↥T, r * lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re =
              r * (tau s * ∑ t : ↥T, lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; ring
        simp_rw [h1, ← Finset.mul_sum]; ring }
  exact φ.convexOn PaperLib.Convex.convex_setOf_isSimplexWeight

private lemma kloostermanBilin_concaveOn {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (T : Finset K) (lam : ↥T → ℝ) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ : K ↦ Set.Icc (-1 : ℝ) 1)
      (fun tau ↦ kloostermanBilin e T lam tau) := by
  let ψ : (K → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun tau ↦ kloostermanBilin e T lam tau
      map_add' := fun tau₁ tau₂ ↦ by
        simp only [kloostermanBilin, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r tau ↦ by
        simp only [kloostermanBilin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 (s : K) :
            r * tau s * ∑ t : ↥T, lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re =
              r * (tau s * ∑ t : ↥T, lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re) := by
          ring
        simp_rw [h1, ← Finset.mul_sum]; ring }
  exact ψ.concaveOn (convex_pi fun _ _ ↦ convex_Icc (-1) 1)

/-- General minimax separation lemma: any uniform `L¹` lower bound `c ≤ Φ_T(λ)` over `λ ∈ P(T)`
yields a uniform coefficient vector `σ : K → [-1, 1]` such that
`ε_m * (q - 1)⁻¹ * ∑_{s ∈ K^×} σ_s K(s t) ≤ -c` for every `t ∈ T`. -/
theorem kloosterman_separation_of_lowerBound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (m : ℕ) (e : AddChar K ℂ) {T : Finset K} {c : ℝ}
    (hlower : ∀ lam : K → ℝ, IsProbOn T lam → c ≤ kloostermanL1Avg e T lam) :
    ∃ sigma : K → ℝ, (∀ s : K, sigma s ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ t ∈ T, epsSign K m *
        (((Fintype.card K : ℝ) - 1)⁻¹ *
          ∑ s ∈ Finset.univ.erase (0 : K),
            sigma s * (AddChar.kloostermanSum e 1 (s * t)).re) ≤ -c := by
  have hodd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hq3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (by omega : 3 ≤ Fintype.card K)
  let X : Set (↥T → ℝ) := {lam | PaperLib.Convex.IsSimplexWeight lam}
  let Y : Set (K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hY_ne : Y.Nonempty := ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hY_conv : Convex ℝ Y := convex_pi fun _ _ ↦ convex_Icc (-1) 1
  have hY_comp : IsCompact Y := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_x : ∀ tau ∈ Y, ContinuousOn (fun lam ↦ kloostermanBilin e T lam tau) X := fun tau _ ↦
    Continuous.continuousOn (by dsimp only [kloostermanBilin]; fun_prop)
  have hcont_y : ∀ lam ∈ X, ContinuousOn (fun tau ↦ kloostermanBilin e T lam tau) Y := fun lam _ ↦
    Continuous.continuousOn (by dsimp only [kloostermanBilin]; fun_prop)
  have hforall : ∀ lam ∈ X, ∃ tau ∈ Y, c ≤ kloostermanBilin e T lam tau := by
    intro lam hlam
    let lamExt : K → ℝ := fun t ↦ if ht : t ∈ T then lam ⟨t, ht⟩ else 0
    have hsupp : ∀ t : K, t ∉ T → lamExt t = 0 := fun t ht ↦ by simp [lamExt, ht]
    have hprob : IsProbOn T lamExt := by
      refine (isProbOn_iff_isSimplexWeight_subtype hsupp).mpr ?_
      have hsub : (fun t : ↥T ↦ lamExt t.1) = lam := funext fun t ↦ by simp [lamExt, t.2]
      exact hsub ▸ hlam
    let tau : K → ℝ := fun s ↦
      if 0 ≤ ∑ t : ↥T, lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re then 1 else -1
    have htauY : tau ∈ Y := fun s _ ↦ by
      dsimp only [tau]; split_ifs <;> constructor <;> norm_num
    refine ⟨tau, htauY, ?_⟩
    have hsum_eq (s : K) :
        ∑ t : ↥T, lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re =
          ∑ t ∈ T, lamExt t * (AddChar.kloostermanSum e 1 (s * t)).re := by
      rw [Finset.univ_eq_attach]
      calc ∑ t ∈ T.attach, lam t * (AddChar.kloostermanSum e 1 (s * t.1)).re
          = ∑ t ∈ T.attach, lamExt t.1 * (AddChar.kloostermanSum e 1 (s * t.1)).re :=
              Finset.sum_congr rfl fun t _ ↦ by simp [lamExt, t.2]
        _ = ∑ t ∈ T, lamExt t * (AddChar.kloostermanSum e 1 (s * t)).re :=
              Finset.sum_attach T (fun t ↦ lamExt t * (AddChar.kloostermanSum e 1 (s * t)).re)
    have hL_eq : kloostermanBilin e T lam tau = kloostermanL1Avg e T lamExt := by
      rw [kloostermanL1Avg_eq_abs_re]
      dsimp only [kloostermanBilin]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hsum_eq s]
      dsimp only [tau]
      split_ifs with hs
      · rw [one_mul, abs_of_nonneg hs]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hs)]
    exact hL_eq ▸ hlower lamExt hprob
  obtain ⟨tau, htauY, htau⟩ :=
    (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn hY_ne hY_conv hY_comp
      hcont_x (fun tau _ ↦ kloostermanBilin_convexOn e T tau) hcont_y
      (fun lam _ ↦ kloostermanBilin_concaveOn e T lam)).mp hforall
  refine ⟨fun s ↦ -(epsSign K m) * tau s, fun s ↦ ?_, fun t ht ↦ ?_⟩
  · have hmem : tau s ∈ Set.Icc (-1 : ℝ) 1 := htauY s (Set.mem_univ s)
    rcases epsSign_eq_one_or_neg_one K m with heps | heps <;>
      · rw [heps]; constructor <;> linarith [hmem.1, hmem.2]
  · let delta : ↥T → ℝ := Pi.single ⟨t, ht⟩ 1
    have hdeltaX : delta ∈ X := by
      rw [Set.mem_ofPred_eq, PaperLib.Convex.isSimplexWeight_iff]
      exact ⟨fun i ↦ by dsimp only [delta]; by_cases hi : i = ⟨t, ht⟩ <;> simp [hi],
        by simp [delta]⟩
    have hL_delta : kloostermanBilin e T delta tau = ((Fintype.card K : ℝ) - 1)⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : K), tau s * (AddChar.kloostermanSum e 1 (s * t)).re := by
      dsimp only [kloostermanBilin]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      rw [Fintype.sum_eq_single ⟨t, ht⟩]
      · simp [delta]
      · intro i hi; simp [delta, hi]
    have htau_t := hL_delta ▸ htau delta hdeltaX
    have heps_sq : epsSign K m * epsSign K m = 1 := by simpa [sq] using epsSign_sq K m
    have hrew :
        epsSign K m * (((Fintype.card K : ℝ) - 1)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
            (-(epsSign K m) * tau s) * (AddChar.kloostermanSum e 1 (s * t)).re) =
          -(((Fintype.card K : ℝ) - 1)⁻¹ *
            ∑ s ∈ Finset.univ.erase (0 : K), tau s * (AddChar.kloostermanSum e 1 (s * t)).re) := by
      calc epsSign K m * (((Fintype.card K : ℝ) - 1)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
              (-(epsSign K m) * tau s) * (AddChar.kloostermanSum e 1 (s * t)).re)
          = -((epsSign K m * epsSign K m) * (((Fintype.card K : ℝ) - 1)⁻¹ *
              ∑ s ∈ Finset.univ.erase (0 : K),
                tau s * (AddChar.kloostermanSum e 1 (s * t)).re)) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]; ring
        _ = -(((Fintype.card K : ℝ) - 1)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
              tau s * (AddChar.kloostermanSum e 1 (s * t)).re) := by rw [heps_sq, one_mul]
    rw [hrew]; linarith

/-- Minimax separation for Kloosterman columns: assuming `KloostermanL1Conjecture α`, there
exists `c > 0` such that for any odd-characteristic finite field `K`, `e ≠ 1`, `m : ℕ`, and
nonempty `T ⊆ K^×` with `|T| ≤ α(|K| - 1)`, there exist `σ_s ∈ [-1, 1]` satisfying the uniform
negative-average bound with `-c`. -/
theorem claim_kloosterman_separation {α : ℝ} (hconj : KloostermanL1Conjecture α) :
    ∃ c > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (m : ℕ) (e : AddChar K ℂ), e ≠ 1 →
      ∀ (T : Finset K), T.Nonempty → (0 : K) ∉ T →
      (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) →
      ∃ sigma : K → ℝ, (∀ s : K, sigma s ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ t ∈ T, epsSign K m *
          (((Fintype.card K : ℝ) - 1)⁻¹ *
            ∑ s ∈ Finset.univ.erase (0 : K),
              sigma s * (AddChar.kloostermanSum e 1 (s * t)).re) ≤ -c := by
  obtain ⟨c, hc_pos, hc⟩ := hconj
  refine ⟨c, hc_pos, fun K _ _ _ hK m e he T hT h0 hcard ↦ ?_⟩
  exact kloosterman_separation_of_lowerBound hK m e
    (fun lam hlam ↦ hc K hK e he T hT h0 hcard lam hlam)

end MinimaxSeparation

/-! ### Semidefinite transfer and conditional threshold -/

section SemidefiniteTransfer

open scoped ComplexOrder

private lemma psd_combo_re_nonneg {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m : ℕ) (e : AddChar K ℂ) {E F : Finset (Fin (2 * m) → K)}
    (hcard : E.card = F.card) (s : K) {σ : ℝ} (hσ : σ ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re +
      2 * σ * (gramCrossEntry m e E F s).re := by
  have hpsd := freqGramMatrix_posSemidef m e hcard s
  let u₁ : Fin 2 → ℂ := ![1, 1]
  let u₂ : Fin 2 → ℂ := ![1, -1]
  have hu₁ : (0 : ℂ) ≤ star u₁ ⬝ᵥ (freqGramMatrix m e E F s).mulVec u₁ :=
    hpsd.dotProduct_mulVec_nonneg u₁
  have hu₂ : (0 : ℂ) ≤ star u₂ ⬝ᵥ (freqGramMatrix m e E F s).mulVec u₂ :=
    hpsd.dotProduct_mulVec_nonneg u₂
  have hre₁ : 0 ≤ (star u₁ ⬝ᵥ (freqGramMatrix m e E F s).mulVec u₁).re :=
    (Complex.le_def.mp hu₁).1
  have hre₂ : 0 ≤ (star u₂ ⬝ᵥ (freqGramMatrix m e E F s).mulVec u₂).re :=
    (Complex.le_def.mp hu₂).1
  have hval₁ : (star u₁ ⬝ᵥ (freqGramMatrix m e E F s).mulVec u₁).re =
      (gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re +
        2 * (gramCrossEntry m e E F s).re := by
    simp [u₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, freqGramMatrix_apply,
      Complex.add_re, Complex.conj_re]
    ring
  have hval₂ : (star u₂ ⬝ᵥ (freqGramMatrix m e E F s).mulVec u₂).re =
      (gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re -
        2 * (gramCrossEntry m e E F s).re := by
    simp [u₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two, freqGramMatrix_apply,
      Complex.add_re, Complex.neg_re, Complex.conj_re]
    ring
  rw [hval₁] at hre₁
  rw [hval₂] at hre₂
  have hw₁ : 0 ≤ (1 + σ) / 2 := by linarith [hσ.1]
  have hw₂ : 0 ≤ (1 - σ) / 2 := by linarith [hσ.2]
  have hcomb :
      (1 + σ) / 2 * ((gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re +
          2 * (gramCrossEntry m e E F s).re) +
        (1 - σ) / 2 * ((gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re -
          2 * (gramCrossEntry m e E F s).re) =
        (gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re +
          2 * σ * (gramCrossEntry m e E F s).re := by
    ring
  rw [← hcomb]
  exact add_nonneg (mul_nonneg hw₁ hre₁) (mul_nonneg hw₂ hre₂)

private lemma sum_erase_zero_kloosterman_re {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {u : K} (hu0 : u ≠ 0) :
    ∑ s ∈ Finset.univ.erase (0 : K), (AddChar.kloostermanSum e 1 (s * u)).re = 1 := by
  have hkC : ∑ s ∈ Finset.univ.erase (0 : K), AddChar.kloostermanSum e 1 (s * u) = 1 := by
    have hbi :
        ∑ s ∈ Finset.univ.erase (0 : K), AddChar.kloostermanSum e 1 (s * u) =
          ∑ x : Kˣ, AddChar.kloostermanSum e 1 (x : K) := by
      refine Finset.sum_bij
        (fun s hs ↦ Units.mk0 (s * u) (mul_ne_zero (Finset.mem_erase.mp hs).1 hu0))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have h1 : s₁ * u = s₂ * u := Units.ext_iff.mp h
          exact mul_right_cancel₀ hu0 h1)
        (fun x _ ↦ ⟨(x : K) * u⁻¹, Finset.mem_erase.mpr
          ⟨mul_ne_zero x.ne_zero (inv_ne_zero hu0), Finset.mem_univ _⟩,
          by ext; simp [mul_assoc, inv_mul_cancel₀ hu0]⟩)
        (fun _ _ ↦ rfl)
    rw [hbi, AddChar.sum_unit_kloostermanSum_right he one_ne_zero]
  have hre := congrArg Complex.re hkC
  simpa only [Complex.re_sum, Complex.one_re] using hre

private lemma zero_dist_normalized_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (m : ℕ) {A B : Finset (Fin (2 * m) → K)}
    (hcard : A.card = B.card) (hpos : 0 < A.card) :
    (A.card : ℝ)⁻¹ * (distCount (0 : K) A B : ℝ) ≤
      (A.card : ℝ) / (Fintype.card K : ℝ) + (Fintype.card K : ℝ) ^ m := by
  have hzi := zero_incidence_bound_one hK m A B
  rw [← hcard, Real.sqrt_mul_self (Nat.cast_nonneg _)] at hzi
  have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hq_ne : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv := mul_le_mul_of_nonneg_left hzi (inv_nonneg.mpr (Nat.cast_nonneg A.card))
  have hright : (A.card : ℝ)⁻¹ * ((A.card : ℝ) * (A.card : ℝ) / (Fintype.card K : ℝ) +
      (Fintype.card K : ℝ) ^ m * (A.card : ℝ)) =
      (A.card : ℝ) / (Fintype.card K : ℝ) + (Fintype.card K : ℝ) ^ m := by
    field_simp [hA_ne, hq_ne]
  exact hdiv.trans_eq hright

private lemma gramSelfEntry_re_avg_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) {e : AddChar K ℂ} (he : e ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    {E S : Finset (Fin (2 * m) → K)} (hS : S.card = E.card) (hpos : 0 < E.card) :
    ((Fintype.card K : ℝ) - 1)⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : K), (gramSelfEntry m e S s).re ≤
      2 * (Fintype.card K : ℝ) ^ m + (E.card : ℝ) / (Fintype.card K : ℝ) +
        (E.card : ℝ) / ((Fintype.card K : ℝ) - 1) := by
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hodd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hq3 : 3 ≤ Fintype.card K := by omega
  have hN_pos : 0 < N := by
    have hq_ge : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq3
    linarith
  have hS_pos : 0 < S.card := hS ▸ hpos
  have hzero_S : 1 + selfDistVar (2 * m) S 0 ≤ (E.card : ℝ) / q + q ^ m := by
    have hzd := zero_dist_normalized_le hK m rfl hS_pos
    have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
    have hleft : (S.card : ℝ)⁻¹ * (distCount (0 : K) S S : ℝ) = 1 + selfDistVar (2 * m) S 0 := by
      rw [selfDistVar_zero_eq]; field_simp [hS_ne]; ring
    rw [← hleft, ← hS]; exact hzd
  have hcard_erase : ((Finset.univ.erase (0 : K)).card : ℝ) = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
  have hqm_re : ((Fintype.card K : ℂ) ^ m).re = q ^ m := by
    change ((q : ℂ) ^ m).re = q ^ m; norm_cast
  have hself_re (s : K) (hs : s ≠ 0) :
      (gramSelfEntry m e S s).re =
        q ^ m + epsSign K m * (-1 - selfDistVar (2 * m) S 0 +
          ∑ u ∈ Finset.univ.erase (0 : K),
            (AddChar.kloostermanSum e 1 (s * u)).re * selfDistVar (2 * m) S u) := by
    have h := congrArg Complex.re (gramSelfEntry_eq hK he hm hs hS_pos)
    simpa [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_sum, hqm_re] using h
  have hrew :
      ∑ s ∈ Finset.univ.erase (0 : K), (gramSelfEntry m e S s).re =
        N * (q ^ m + epsSign K m * (-1 - selfDistVar (2 * m) S 0)) +
          epsSign K m * ∑ u ∈ Finset.univ.erase (0 : K), selfDistVar (2 * m) S u := by
    have hcongr :
        ∑ s ∈ Finset.univ.erase (0 : K), (gramSelfEntry m e S s).re =
          ∑ s ∈ Finset.univ.erase (0 : K),
            ((q ^ m + epsSign K m * (-1 - selfDistVar (2 * m) S 0)) +
              epsSign K m * ∑ u ∈ Finset.univ.erase (0 : K),
                (AddChar.kloostermanSum e 1 (s * u)).re * selfDistVar (2 * m) S u) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hself_re s (Finset.mem_erase.mp hs).1]; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase,
      ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_mul, sum_erase_zero_kloosterman_re he (Finset.mem_erase.mp hu).1, one_mul]
  change N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K), (gramSelfEntry m e S s).re ≤ _
  rw [hrew, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have heps_le : epsSign K m * (-1 - selfDistVar (2 * m) S 0) ≤ 1 + selfDistVar (2 * m) S 0 := by
    rcases epsSign_eq_one_or_neg_one K m with h1 | h1
    · rw [h1]; linarith [selfDistVar_nonneg (2 * m) S 0]
    · rw [h1]; linarith
  have hsum_le : epsSign K m * ∑ u ∈ Finset.univ.erase (0 : K), selfDistVar (2 * m) S u ≤
      (E.card : ℝ) := by
    have hnn : 0 ≤ ∑ u ∈ Finset.univ.erase (0 : K), selfDistVar (2 * m) S u :=
      Finset.sum_nonneg fun u _ ↦ selfDistVar_nonneg _ _ _
    have hle := hS ▸ sum_selfDistVar_le S
    rcases epsSign_eq_one_or_neg_one K m with h1 | h1
    · rw [h1, one_mul]; exact hle
    · rw [h1]; linarith
  have hdiv_le : N⁻¹ * (epsSign K m *
      ∑ u ∈ Finset.univ.erase (0 : K), selfDistVar (2 * m) S u) ≤ (E.card : ℝ) / N := by
    rw [div_eq_mul_inv, mul_comm (E.card : ℝ) N⁻¹]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  linarith only [hzero_S, heps_le, hdiv_le]

private lemma gramCrossEntry_re_avg_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) {e : AddChar K ℂ} (he : e ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    {E F : Finset (Fin (2 * m) → K)} (hcard : E.card = F.card) (hpos : 0 < E.card)
    {T : Finset K} (hsub : nonzeroDistanceSet (2 * m) E F ⊆ T) (h0 : (0 : K) ∉ T)
    {θ c : ℝ} {σ : K → ℝ} (hσ : ∀ s : K, σ s ∈ Set.Icc (-1 : ℝ) 1)
    (hsep : ∀ t ∈ T, epsSign K m * (((Fintype.card K : ℝ) - 1)⁻¹ *
      ∑ s ∈ Finset.univ.erase (0 : K), σ s * (AddChar.kloostermanSum e 1 (s * t)).re) ≤
      -(c * (Fintype.card K : ℝ) ^ (-θ))) (hc : 0 ≤ c) :
    ((Fintype.card K : ℝ) - 1)⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : K), 2 * σ s * (gramCrossEntry m e E F s).re ≤
      4 * (Fintype.card K : ℝ) ^ m + 2 * ((E.card : ℝ) / (Fintype.card K : ℝ)) -
        2 * c * (Fintype.card K : ℝ) ^ (-θ) *
          ((E.card : ℝ) - (E.card : ℝ) / (Fintype.card K : ℝ) - (Fintype.card K : ℝ) ^ m) := by
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hodd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hq3 : 3 ≤ Fintype.card K := by omega
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hqm_pos : 0 < q ^ m := pow_pos hq_pos m
  have hN_pos : 0 < N := by
    have hq_ge : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq3
    linarith
  have hcard_erase : ((Finset.univ.erase (0 : K)).card : ℝ) = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
  have hzero_EF : overlapRatio E F + zeroCrossDistVar E F ≤ (E.card : ℝ) / q + q ^ m := by
    rw [overlapRatio_add_zeroCrossDistVar_eq]
    exact zero_dist_normalized_le hK m hcard hpos
  have hqm_re : ((Fintype.card K : ℂ) ^ m).re = q ^ m := by
    change ((q : ℂ) ^ m).re = q ^ m; norm_cast
  have hcross_re (s : K) (hs : s ≠ 0) :
      (gramCrossEntry m e E F s).re =
        overlapRatio E F * q ^ m + epsSign K m *
          (-overlapRatio E F - zeroCrossDistVar E F +
            ∑ t ∈ T, (AddChar.kloostermanSum e 1 (s * t)).re * crossDistVar E F t) := by
    have h := congrArg Complex.re (gramCrossEntry_eq hK he hm hs hpos hsub h0)
    simpa [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_sum, hqm_re] using h
  have hterm (s : K) (hs : s ∈ Finset.univ.erase (0 : K)) :
      2 * σ s * (gramCrossEntry m e E F s).re ≤
        2 * (q ^ m + (overlapRatio E F + zeroCrossDistVar E F)) +
          2 * σ s * epsSign K m *
            ∑ t ∈ T, (AddChar.kloostermanSum e 1 (s * t)).re * crossDistVar E F t := by
    rw [hcross_re s (Finset.mem_erase.mp hs).1]
    have hσ_abs : |σ s| ≤ 1 := abs_le.mpr (hσ s)
    have hσ_e_abs : |σ s * epsSign K m| ≤ 1 := by
      rw [abs_mul, epsSign_abs, mul_one]; exact hσ_abs
    have h1 : 2 * σ s * (overlapRatio E F * q ^ m) ≤ 2 * q ^ m := by
      have hle : σ s * overlapRatio E F ≤ 1 :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (overlapRatio_nonneg E F)]
          exact (mul_le_of_le_one_left (overlapRatio_nonneg E F) hσ_abs).trans
            (overlapRatio_le_one E F))
      have hmul : 2 * (σ s * overlapRatio E F) * q ^ m ≤ 2 * 1 * q ^ m :=
        mul_le_mul_of_nonneg_right (by linarith only [hle]) hqm_pos.le
      linarith only [hmul]
    have h2 : 2 * σ s * (epsSign K m * (-overlapRatio E F - zeroCrossDistVar E F)) ≤
        2 * (overlapRatio E F + zeroCrossDistVar E F) := by
      have hnn : 0 ≤ overlapRatio E F + zeroCrossDistVar E F :=
        add_nonneg (overlapRatio_nonneg E F) (zeroCrossDistVar_nonneg E F)
      have hse : -(σ s * epsSign K m) ≤ 1 := neg_le.mp (abs_le.mp hσ_e_abs).1
      linarith only [mul_le_mul_of_nonneg_right hse hnn]
    linarith only [h1, h2]
  have hsum_le :
      N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K), 2 * σ s * (gramCrossEntry m e E F s).re ≤
        2 * (q ^ m + (overlapRatio E F + zeroCrossDistVar E F)) +
          2 * ∑ t ∈ T, crossDistVar E F t * (epsSign K m * (N⁻¹ *
            ∑ s ∈ Finset.univ.erase (0 : K), σ s * (AddChar.kloostermanSum e 1 (s * t)).re)) := by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hN_pos.le)
    have hrew :
        N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
            (2 * (q ^ m + (overlapRatio E F + zeroCrossDistVar E F)) +
              2 * σ s * epsSign K m *
                ∑ t ∈ T, (AddChar.kloostermanSum e 1 (s * t)).re * crossDistVar E F t) =
          2 * (q ^ m + (overlapRatio E F + zeroCrossDistVar E F)) +
            2 * ∑ t ∈ T, crossDistVar E F t * (epsSign K m * (N⁻¹ *
              ∑ s ∈ Finset.univ.erase (0 : K),
                σ s * (AddChar.kloostermanSum e 1 (s * t)).re)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase, mul_add,
        ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      congr 1
      have hswap :
          ∑ s ∈ Finset.univ.erase (0 : K), 2 * σ s * epsSign K m *
              ∑ t ∈ T, (AddChar.kloostermanSum e 1 (s * t)).re * crossDistVar E F t =
            2 * ∑ t ∈ T, crossDistVar E F t * (epsSign K m *
              ∑ s ∈ Finset.univ.erase (0 : K), σ s * (AddChar.kloostermanSum e 1 (s * t)).re) := by
        have hinner (s : K) :
            2 * σ s * epsSign K m *
                ∑ t ∈ T, (AddChar.kloostermanSum e 1 (s * t)).re * crossDistVar E F t =
              ∑ t ∈ T, 2 * crossDistVar E F t * (epsSign K m *
                (σ s * (AddChar.kloostermanSum e 1 (s * t)).re)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
        simp_rw [hinner]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hswap, Finset.mul_sum, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    exact h1.trans_eq hrew
  have hsep_sum :
      2 * ∑ t ∈ T, crossDistVar E F t * (epsSign K m * (N⁻¹ *
          ∑ s ∈ Finset.univ.erase (0 : K), σ s * (AddChar.kloostermanSum e 1 (s * t)).re)) ≤
        -(2 * c * q ^ (-θ)) * ∑ t ∈ T, crossDistVar E F t := by
    have hterm_t : ∀ t ∈ T,
        crossDistVar E F t * (epsSign K m * (N⁻¹ *
            ∑ s ∈ Finset.univ.erase (0 : K), σ s * (AddChar.kloostermanSum e 1 (s * t)).re)) ≤
          crossDistVar E F t * (-(c * q ^ (-θ))) :=
      fun t ht ↦ mul_le_mul_of_nonneg_left (hsep t ht) (crossDistVar_nonneg E F t)
    have hs_le :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_t) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Finset.sum_mul] at hs_le
    linarith only [hs_le]
  have hcross_sum : (E.card : ℝ) - (E.card : ℝ) / q - q ^ m ≤ ∑ t ∈ T, crossDistVar E F t := by
    rw [sum_crossDistVar_eq hcard hpos hsub h0]; linarith only [hzero_EF]
  have hneg_mul : -(2 * c * q ^ (-θ)) * ∑ t ∈ T, crossDistVar E F t ≤
      -(2 * c * q ^ (-θ)) * ((E.card : ℝ) - (E.card : ℝ) / q - q ^ m) := by
    have hcq : 0 ≤ 2 * c * q ^ (-θ) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hcross_sum hcq]
  change N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K), 2 * σ s * (gramCrossEntry m e E F s).re ≤ _
  linarith only [hsum_le, hsep_sum, hneg_mul, hzero_EF]

private lemma quantitative_transfer_large_q {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) {m : ℕ} (hm : 1 ≤ m) {E F : Finset (Fin (2 * m) → K)}
    (hcard : E.card = F.card) (hpos : 0 < E.card) {T : Finset K}
    (h0 : (0 : K) ∉ T) (hsub : nonzeroDistanceSet (2 * m) E F ⊆ T) {θ c : ℝ}
    (hθ0 : 0 ≤ θ) (hc : 0 < c)
    (hq_pow : (7 + 2 * c) / c ≤ (Fintype.card K : ℝ) ^ (1 - θ))
    (hlower : ∀ lam : K → ℝ, IsProbOn T lam →
      c * (Fintype.card K : ℝ) ^ (-θ) ≤
        kloostermanL1Avg (AddChar.FiniteField.stdAddChar K) T lam) :
    (E.card : ℝ) ≤ ((8 + 2 * c) / c) * (Fintype.card K : ℝ) ^ ((m : ℝ) + θ) := by
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hodd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (by omega : 3 ≤ Fintype.card K)
  have hq_pos : 0 < q := by linarith
  have hN_pos : 0 < N := by linarith
  have hL_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hpos
  let e : AddChar K ℂ := AddChar.FiniteField.stdAddChar K
  have he : e ≠ 1 := AddChar.FiniteField.stdAddChar_ne_one K
  obtain ⟨σ, hσ, hsep⟩ := kloosterman_separation_of_lowerBound hK m e hlower
  have hsum_psd :
      0 ≤ N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
        ((gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re +
          2 * σ s * (gramCrossEntry m e E F s).re) :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun s _ ↦ psd_combo_re_nonneg m e hcard s (hσ s))
  have hsplit_psd :
      N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
          ((gramSelfEntry m e E s).re + (gramSelfEntry m e F s).re +
            2 * σ s * (gramCrossEntry m e E F s).re) =
        N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K), (gramSelfEntry m e E s).re +
          N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K), (gramSelfEntry m e F s).re +
          N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K), 2 * σ s * (gramCrossEntry m e E F s).re := by
    simp only [Finset.sum_add_distrib, mul_add]
  rw [hsplit_psd] at hsum_psd
  have havg_E := gramSelfEntry_re_avg_le hK he hm rfl hpos
  have havg_F := gramSelfEntry_re_avg_le hK he hm hcard.symm hpos
  have havg_cross := gramCrossEntry_re_avg_le hK he hm hcard hpos hsub h0 hσ hsep hc.le
  have hmain :
      0 ≤ 8 * q ^ m + 4 * ((E.card : ℝ) / q) + 2 * ((E.card : ℝ) / N) -
        2 * c * q ^ (-θ) * ((E.card : ℝ) - (E.card : ℝ) / q - q ^ m) := by
    linarith only [hsum_psd, havg_E, havg_F, havg_cross]
  have hq_negθ_le : q ^ (-θ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hq3]) (by linarith only [hθ0])
  have hq_negθ_pos : 0 < q ^ (-θ) := Real.rpow_pos_of_pos hq_pos (-θ)
  have hN_bound : 2 * ((E.card : ℝ) / N) ≤ 3 * ((E.card : ℝ) / q) := by
    have h23 : 2 * q ≤ 3 * N := by dsimp only [N]; linarith only [hq3]
    have hinv : 2 / N ≤ 3 / q := by rw [div_le_div_iff₀ hN_pos hq_pos]; linarith only [h23]
    have hmul := mul_le_mul_of_nonneg_right hinv hL_pos.le
    linarith only [hmul, show (2 / N) * (E.card : ℝ) = 2 * ((E.card : ℝ) / N) by ring,
      show (3 / q) * (E.card : ℝ) = 3 * ((E.card : ℝ) / q) by ring]
  have habsorb : (7 + 2 * c) * ((E.card : ℝ) / q) ≤ c * q ^ (-θ) * (E.card : ℝ) := by
    have hq1m : q ^ (1 - θ) = q * q ^ (-θ) := by
      rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_one]
    have hmul : 7 + 2 * c ≤ c * (q * q ^ (-θ)) := by
      rw [← hq1m, mul_comm c]; exact (div_le_iff₀ hc).mp hq_pow
    have hdiv : (7 + 2 * c) / q ≤ c * q ^ (-θ) := (div_le_iff₀ hq_pos).mpr (by linarith only [hmul])
    have hmulL := mul_le_mul_of_nonneg_right hdiv hL_pos.le
    linarith only [hmulL,
      show (7 + 2 * c) / q * (E.card : ℝ) = (7 + 2 * c) * ((E.card : ℝ) / q) by ring]
  have hcq_m : 2 * c * q ^ (-θ) * q ^ m ≤ 2 * c * q ^ m := by
    calc 2 * c * q ^ (-θ) * q ^ m = (2 * c * q ^ m) * q ^ (-θ) := by ring
      _ ≤ (2 * c * q ^ m) * 1 := mul_le_mul_of_nonneg_left hq_negθ_le (by positivity)
      _ = 2 * c * q ^ m := mul_one _
  have hcross_bnd : 2 * c * q ^ (-θ) * ((E.card : ℝ) / q) ≤ 2 * c * ((E.card : ℝ) / q) := by
    calc 2 * c * q ^ (-θ) * ((E.card : ℝ) / q) = (2 * c * ((E.card : ℝ) / q)) * q ^ (-θ) := by ring
      _ ≤ (2 * c * ((E.card : ℝ) / q)) * 1 := mul_le_mul_of_nonneg_left hq_negθ_le (by positivity)
      _ = 2 * c * ((E.card : ℝ) / q) := mul_one _
  have hc_theta_L : c * q ^ (-θ) * (E.card : ℝ) ≤ (8 + 2 * c) * q ^ m := by
    linarith only [hmain, hN_bound, habsorb, hcq_m, hcross_bnd]
  have hdiv := (le_div_iff₀' (mul_pos hc hq_negθ_pos)).mpr hc_theta_L
  have hpow_sum : q ^ m / q ^ (-θ) = q ^ ((m : ℝ) + θ) := by
    rw [← Real.rpow_natCast q m, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le, neg_neg,
      ← Real.rpow_add hq_pos]
  have hrew : ((8 + 2 * c) * q ^ m) / (c * q ^ (-θ)) = ((8 + 2 * c) / c) * q ^ ((m : ℝ) + θ) := by
    rw [← hpow_sum]; ring
  exact hdiv.trans_eq hrew

/-- Balanced quantitative semidefinite transfer: for `m ≥ 1`, `α : ℝ`, `0 ≤ θ < 1`, and `c > 0`,
if every nonempty `T ⊆ K^×` with `|T| ≤ α(q - 1)` in odd characteristic satisfies
`Φ_T(λ) ≥ c q^{-θ}`, then there exists `C > 0` such that any balanced pair `E, F ⊂ K^{2m}`
with `|E| = |F| = L` and `Δ_Q^×(E, F) ⊆ T` satisfies `L ≤ C q^{m + θ}`. -/
theorem quantitative_transfer_balanced {m : ℕ} (hm : 1 ≤ m) {α θ c : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hc : 0 < c)
    (hbound : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (e : AddChar K ℂ), e ≠ 1 →
      ∀ (T : Finset K), T.Nonempty → (0 : K) ∉ T →
      (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) →
      ∀ lam : K → ℝ, IsProbOn T lam →
      c * (Fintype.card K : ℝ) ^ (-θ) ≤ kloostermanL1Avg e T lam) :
    ∃ C > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (E F : Finset (Fin (2 * m) → K)) (T : Finset K),
      E.card = F.card → (0 : K) ∉ T →
      (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) →
      nonzeroDistanceSet (2 * m) E F ⊆ T →
      (E.card : ℝ) ≤ C * (Fintype.card K : ℝ) ^ ((m : ℝ) + θ) := by
  let k : ℕ := Nat.ceil ((1 - θ)⁻¹) + 1
  let M : ℕ := Nat.ceil ((7 + 2 * c) / c) + 1
  let Q₀ : ℕ := M ^ k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le : (k : ℝ)⁻¹ ≤ 1 - θ :=
    (inv_le_comm₀ hk_pos (sub_pos.mpr hθ1)).mpr
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hQ₀ : ∀ q : ℕ, Q₀ ≤ q → (7 + 2 * c) / c ≤ (q : ℝ) ^ (1 - θ) := by
    intro q hq
    have hM_ge : (7 + 2 * c) / c ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hQ₀_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k M (by omega)
    have hpow_le : (Q₀ : ℝ) ^ (k : ℝ)⁻¹ ≤ (q : ℝ) ^ (k : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) (by positivity)
    have hQ₀_val : (Q₀ : ℝ) ^ (k : ℝ)⁻¹ = (M : ℝ) := by
      rw [show (Q₀ : ℝ) = (M : ℝ) ^ (k : ℝ) by push_cast [Q₀]; rw [Real.rpow_natCast],
        ← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
    have hq_exp : (q : ℝ) ^ (k : ℝ)⁻¹ ≤ (q : ℝ) ^ (1 - θ) :=
      Real.rpow_le_rpow_of_exponent_le (hQ₀_ge1.trans (by exact_mod_cast hq)) hk_le
    linarith [hM_ge, hpow_le, hQ₀_val, hq_exp]
  let Q₁ : ℕ := max 3 Q₀
  let C : ℝ := max ((8 + 2 * c) / c) (max (3 / 2 : ℝ) ((Q₁ : ℝ) ^ m))
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun K _ _ _ hK E F T hcard h0 hTcard hsub ↦ ?_⟩
  let q : ℕ := Fintype.card K
  have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  have hq1_nat : 1 < q := Fintype.one_lt_card
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
  have hq_rpow : (q : ℝ) ^ (m : ℝ) ≤ (q : ℝ) ^ ((m : ℝ) + θ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hq_nat_rpow : (q : ℝ) ^ m = (q : ℝ) ^ (m : ℝ) := (Real.rpow_natCast (q : ℝ) m).symm
  by_cases hE0 : E.card = 0
  · rw [hE0, Nat.cast_zero]; exact mul_nonneg hC_pos.le (Real.rpow_nonneg hq_pos.le _)
  have hpos : 0 < E.card := Nat.pos_of_ne_zero hE0
  have hL_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hpos
  by_cases hTne : T.Nonempty
  · by_cases hq_big : Q₁ ≤ q
    · have hL_bound := quantitative_transfer_large_q hK hm hcard hpos h0 hsub hθ0 hc
        (hQ₀ q (le_trans (le_max_right 3 Q₀) hq_big))
        (fun lam hlam ↦ hbound K hK (AddChar.FiniteField.stdAddChar K)
          (AddChar.FiniteField.stdAddChar_ne_one K) T hTne h0 hTcard lam hlam)
      exact hL_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hq_pos.le _))
    · have hq_lt : q ≤ Q₁ := le_of_not_ge hq_big
      have hcard_le : (E.card : ℝ) ≤ (q : ℝ) ^ (2 * m) := by
        have hfin : E.card ≤ Fintype.card (Fin (2 * m) → K) := Finset.card_le_univ E
        rw [Fintype.card_fun, Fintype.card_fin] at hfin
        exact_mod_cast hfin
      have hq_le_Q1 : (q : ℝ) ^ m ≤ (Q₁ : ℝ) ^ m :=
        pow_le_pow_left₀ hq_pos.le (by exact_mod_cast hq_lt) m
      have hQ1_le_C : (Q₁ : ℝ) ^ m ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      calc (E.card : ℝ) ≤ (q : ℝ) ^ (2 * m) := hcard_le
        _ = (q : ℝ) ^ m * (q : ℝ) ^ m := by rw [two_mul, pow_add]
        _ ≤ (Q₁ : ℝ) ^ m * (q : ℝ) ^ m := mul_le_mul_of_nonneg_right hq_le_Q1 hqm_pos.le
        _ ≤ C * (q : ℝ) ^ m := mul_le_mul_of_nonneg_right hQ1_le_C hqm_pos.le
        _ = C * (q : ℝ) ^ (m : ℝ) := by rw [hq_nat_rpow]
        _ ≤ C * (q : ℝ) ^ ((m : ℝ) + θ) := mul_le_mul_of_nonneg_left hq_rpow hC_pos.le
  · have hT_empty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
    have hzi := zero_incidence_bound_one hK m E F
    have hcount_eq : distCount (0 : K) E F = E.card * F.card := by
      rw [distCount_def, distPairs_def, ← Finset.card_product]
      congr 1; rw [Finset.filter_eq_self]
      intro p hp
      have hmem := Finset.mem_product.mp hp
      by_contra hne
      have hmemT : quadNormSq (p.1 - p.2) ∈ T :=
        hsub (mem_nonzeroDistanceSet_iff.mpr ⟨hne, mem_distanceSet_iff.mpr
          ⟨p.1, hmem.1, p.2, hmem.2, rfl⟩⟩)
      exact Finset.notMem_empty _ (hT_empty ▸ hmemT)
    rw [hcount_eq, ← hcard, Real.sqrt_mul_self (Nat.cast_nonneg _), Nat.cast_mul] at hzi
    change (E.card : ℝ) * (E.card : ℝ) ≤
        (E.card : ℝ) * (E.card : ℝ) / (q : ℝ) + (q : ℝ) ^ m * (E.card : ℝ) at hzi
    have hq_23 : (2 / 3 : ℝ) * ((E.card : ℝ) * (E.card : ℝ)) ≤
        (E.card : ℝ) * (E.card : ℝ) - (E.card : ℝ) * (E.card : ℝ) / (q : ℝ) := by
      have hinv : (q : ℝ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq3
      have hdiv : (E.card : ℝ) * (E.card : ℝ) / (q : ℝ) ≤
          (1 / 3 : ℝ) * ((E.card : ℝ) * (E.card : ℝ)) := by
        rw [div_eq_mul_inv, mul_comm ((E.card : ℝ) * (E.card : ℝ)) (q : ℝ)⁻¹]
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
      linarith only [hdiv]
    have hL_le : (E.card : ℝ) ≤ (3 / 2 : ℝ) * (q : ℝ) ^ m := by
      have h1 : (2 / 3 : ℝ) * ((E.card : ℝ) * (E.card : ℝ)) ≤ (q : ℝ) ^ m * (E.card : ℝ) := by
        linarith only [hzi, hq_23]
      nlinarith [hL_pos]
    have h32_le_C : (3 / 2 : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    calc (E.card : ℝ) ≤ (3 / 2 : ℝ) * (q : ℝ) ^ m := hL_le
      _ ≤ C * (q : ℝ) ^ m := mul_le_mul_of_nonneg_right h32_le_C hqm_pos.le
      _ = C * (q : ℝ) ^ (m : ℝ) := by rw [hq_nat_rpow]
      _ ≤ C * (q : ℝ) ^ ((m : ℝ) + θ) := mul_le_mul_of_nonneg_left hq_rpow hC_pos.le

/-- Quantitative semidefinite transfer: fix `m ≥ 1`, `α : ℝ`, and `0 ≤ θ < 1`. If
`Φ_T(λ) ≥ c q^{-θ}` holds uniformly for odd-characteristic finite fields `K`, nonempty
`T ⊆ K^×` with `|T| ≤ α(q - 1)`, and `λ ∈ P(T)`, then there exists `C > 0` such that
`min |E| |F| ≥ C q^{m + θ} ⟹ |Δ_Q^×(E, F)| > α(q - 1)`. -/
theorem quantitative_transfer {m : ℕ} (hm : 1 ≤ m) {α θ c : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hc : 0 < c)
    (hbound : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (e : AddChar K ℂ), e ≠ 1 →
      ∀ (T : Finset K), T.Nonempty → (0 : K) ∉ T →
      (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) →
      ∀ lam : K → ℝ, IsProbOn T lam →
      c * (Fintype.card K : ℝ) ^ (-θ) ≤ kloostermanL1Avg e T lam) :
    ∃ C > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (E F : Finset (Fin (2 * m) → K)),
      C * (Fintype.card K : ℝ) ^ ((m : ℝ) + θ) ≤ min (E.card : ℝ) (F.card : ℝ) →
      α * ((Fintype.card K : ℝ) - 1) < ((nonzeroDistanceSet (2 * m) E F).card : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hbal⟩ := quantitative_transfer_balanced hm hθ0 hθ1 hc hbound
  refine ⟨C₀ + 1, by positivity, fun K _ _ _ hK E F hmin ↦ ?_⟩
  by_contra hle
  push Not at hle
  let L : ℕ := min E.card F.card
  obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left E.card F.card)
  obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right E.card F.card)
  have hL_le := hbal K hK E' F' (nonzeroDistanceSet (2 * m) E F)
    (hE'card.trans hF'card.symm) (zero_notMem_nonzeroDistanceSet (2 * m) E F) hle
    (nonzeroDistanceSet_mono hE'sub hF'sub)
  rw [hE'card] at hL_le
  have hL_cast : (L : ℝ) = min (E.card : ℝ) (F.card : ℝ) := by
    simp only [L, Nat.cast_min]
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ ((m : ℝ) + θ) := Real.rpow_pos_of_pos hq_pos _
  linarith

/-- Equivalence between the unbalanced `q^{m + θ}` threshold formulation and the balanced
fixed-size formulation for `m : ℕ` and `α θ : ℝ`. -/
theorem kloosterman_L1_distance_balanced_iff (m : ℕ) (α θ : ℝ) :
    (∃ C > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (E F : Finset (Fin (2 * m) → K)),
      C * (Fintype.card K : ℝ) ^ ((m : ℝ) + θ) ≤ min (E.card : ℝ) (F.card : ℝ) →
      α * ((Fintype.card K : ℝ) - 1) < ((nonzeroDistanceSet (2 * m) E F).card : ℝ)) ↔
    (∃ C > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (E F : Finset (Fin (2 * m) → K)) (T : Finset K),
      E.card = F.card → (0 : K) ∉ T →
      (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) →
      nonzeroDistanceSet (2 * m) E F ⊆ T →
      (E.card : ℝ) ≤ C * (Fintype.card K : ℝ) ^ ((m : ℝ) + θ)) := by
  constructor
  · rintro ⟨C, hC_pos, h⟩
    refine ⟨C, hC_pos, fun K _ _ _ hK E F T hcard _ hTcard hsub ↦ ?_⟩
    by_contra! hgt
    have hmin : C * (Fintype.card K : ℝ) ^ ((m : ℝ) + θ) ≤ min (E.card : ℝ) (F.card : ℝ) := by
      rw [← hcard, min_self]; exact hgt.le
    have hlt := h K hK E F hmin
    have hcard_le : ((nonzeroDistanceSet (2 * m) E F).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  · rintro ⟨C₀, hC₀_pos, hbal⟩
    refine ⟨C₀ + 1, by positivity, fun K _ _ _ hK E F hmin ↦ ?_⟩
    by_contra! hle
    obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left E.card F.card)
    obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right E.card F.card)
    have hL_le := hbal K hK E' F' (nonzeroDistanceSet (2 * m) E F)
      (hE'card.trans hF'card.symm) (zero_notMem_nonzeroDistanceSet (2 * m) E F) hle
      (nonzeroDistanceSet_mono hE'sub hF'sub)
    rw [hE'card] at hL_le
    have hL_cast : ((min E.card F.card : ℕ) : ℝ) = min (E.card : ℝ) (F.card : ℝ) := by
      simp only [Nat.cast_min]
    have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ ((m : ℝ) + θ) := Real.rpow_pos_of_pos hq_pos _
    linarith

/-- Conditional `q^m` two-set distance threshold: assuming `KloostermanL1Conjecture α`, for
every `m ≥ 1` there exists `C > 0` such that
`min |E| |F| ≥ C q^m ⟹ |Δ_Q^×(E, F)| > α(q - 1)` for all `E, F ⊂ K^{2m}`. -/
theorem kloosterman_L1_distance {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hconj : KloostermanL1Conjecture α) :
    ∃ C > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (E F : Finset (Fin (2 * m) → K)),
      C * (Fintype.card K : ℝ) ^ m ≤ min (E.card : ℝ) (F.card : ℝ) →
      α * ((Fintype.card K : ℝ) - 1) < ((nonzeroDistanceSet (2 * m) E F).card : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := hconj
  obtain ⟨C, hC_pos, htrans⟩ := quantitative_transfer hm le_rfl one_pos hc_pos
    (fun K _ _ _ hK e he T hT h0 hTcard lam hlam ↦ by
      simpa using hc K hK e he T hT h0 hTcard lam hlam)
  refine ⟨C, hC_pos, fun K _ _ _ hK E F hmin ↦ ?_⟩
  refine htrans K hK E F ?_
  simpa [add_zero, Real.rpow_natCast] using hmin

end SemidefiniteTransfer

end Papers.arxiv_2607_05926
