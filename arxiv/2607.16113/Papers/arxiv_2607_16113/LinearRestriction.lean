module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16113.Defs
public import Papers.arxiv_2607_16113.Classification

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2607_16113.BilinearCM
import Papers.arxiv_2607_16113.BilinearDR1
import Papers.arxiv_2607_16113.Invariance
import Papers.arxiv_2607_16113.Whitney

/-!
# Linear `L^4` Restriction Estimates for `(CM)` and `(D) + (R₁)` Quadratic Surfaces

Formalization of Section 3 (`\label{CMt}`, Theorem `\ref{linearCM}`) and Section 4
(`\label{DR1}`, Theorem `\ref{linearDR1}`) of Jennifer Duncan and Ana Vargas,
*Sharp $L^4$ restriction estimates for surfaces of codimension two in $\mathbb{R}^5$*
(`arXiv:2607.16113v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.16113».holdsQuadRestriction_indicator_of_bilinear_dyadic`: bilinear-to-linear
  reduction on indicators `Ω.indicator 1` (`Ω ⊆ [0, 1]³`) via the 3D Whitney decomposition,
  Minkowski's inequality, and Plancherel sumset orthogonality.
* `Papers.«arxiv-2607.16113».holdsQuadRestriction_unitCube_of_restricted_strong_type`: dyadic
  layer-cake and binary-expansion Marcinkiewicz interpolation on `[0, 1]³`.
* `Papers.«arxiv-2607.16113».holdsQuadRestriction_of_bilinear_dyadic`: full `L^p(K) → L^4(ℝ⁵)`
  restriction estimate for all `p > 2 / (1 - α)` and every compact `K ⊂ ℝ³`.
* `Papers.«arxiv-2607.16113».linearCM`: sharp `L^4` restriction estimate `R^*(p → 4)` for all
  `p > 12 / 5` on every symmetric `(CM)` surface (`\ref{linearCM}`).
* `Papers.«arxiv-2607.16113».linearDR1_part1`, `Papers.«arxiv-2607.16113».linearDR1_part2`,
  `Papers.«arxiv-2607.16113».linearDR1`: sharp `L^4` restriction estimates `R^*(p → 4)` for
  `p > 3` and `p > 8 / 3` on the two `(D) + (R₁)` equivalence classes (`\ref{linearDR1}`).

## Source correspondence

From `L4-estimates_archiv_submission.tex` (`arXiv:2607.16113v1`):
* Section 3 (`\label{CMt}`, `L692–724`, Theorem `\ref{linearCM}` at `L300–302`):
  `holdsQuadRestriction_indicator_of_bilinear_dyadic`,
  `holdsQuadRestriction_unitCube_of_restricted_strong_type`,
  `holdsQuadRestriction_of_bilinear_dyadic`, `linearCM`.
* Section 4 (`\label{DR1}`, `L823–825`, Theorem `\ref{linearDR1}` at `L305–312`):
  `linearDR1_part1`, `linearDR1_part2`, `linearDR1`.

-/

public section

namespace Papers.arxiv_2607_16113

open MeasureTheory
open scoped ENNReal Matrix Real

noncomputable section

section BilinearToIndicator

private lemma eLpNorm_four_eq_eLpNorm_sq_two_rpow (F : EuclideanSpace ℝ (Fin 5) → ℂ)
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm F 4 volume = eLpNorm (fun x ↦ F x ^ 2) 2 volume ^ (1 / 2 : ℝ) := by
  have hF2 : AEStronglyMeasurable (fun x ↦ F x ^ 2) volume := hF.pow 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF2]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (2 : ℝ) = 4 by norm_num]

private lemma whitney_diag_sum_le (j k ℓ : ℕ)
    (a : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ) → ℝ≥0∞) :
    ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 * a p.2 ≤
      128 * ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ), a m ^ 2 := by
  have hmul (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
    rcases le_total x y with hxy | hyx
    · calc x * y ≤ y * y := mul_le_mul' hxy le_rfl
        _ = y ^ 2 := (sq y).symm
        _ ≤ x ^ 2 + y ^ 2 := le_add_self
    · calc x * y ≤ x * x := mul_le_mul' le_rfl hyx
        _ = x ^ 2 := (sq x).symm
        _ ≤ x ^ 2 + y ^ 2 := le_self_add
  have hsum_add : ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 * a p.2 ≤
      (∑ p ∈ whitneyPairs3D j k ℓ, a p.1 ^ 2) + (∑ p ∈ whitneyPairs3D j k ℓ, a p.2 ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ hmul (a p.1) (a p.2)
  have hswap : ∑ p ∈ whitneyPairs3D j k ℓ, a p.2 ^ 2 =
      ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_whitneyPairs3D] at hp ⊢
      exact hp.symm
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      rw [mem_whitneyPairs3D] at hp ⊢
      exact hp.symm
    · intro p _; rfl
  have hfirst : ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 ^ 2 ≤
      64 * ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ), a m ^ 2 := by
    have hpart : ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 ^ 2 =
        ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
          ((Finset.univ.filter fun n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ) ↦
            WhitneyPair3D j k ℓ m n).card : ℝ≥0∞) * a m ^ 2 := by
      calc ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 ^ 2
          = ∑ p ∈ (Finset.univ : Finset (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))) ×ˢ
              Finset.univ, if WhitneyPair3D j k ℓ p.1 p.2 then a p.1 ^ 2 else 0 := by
            rw [whitneyPairs3D_def, Finset.sum_filter, Finset.univ_product_univ]
        _ = ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
              ∑ n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
                if WhitneyPair3D j k ℓ m n then a m ^ 2 else 0 :=
            Finset.sum_product _ _ _
        _ = ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
              ((Finset.univ.filter fun n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ) ↦
                WhitneyPair3D j k ℓ m n).card : ℝ≥0∞) * a m ^ 2 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul' ?_ le_rfl
    exact_mod_cast whitneyPair3D_fiber_card j k ℓ m
  rw [hswap, ← two_mul] at hsum_add
  calc ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 * a p.2
      ≤ 2 * ∑ p ∈ whitneyPairs3D j k ℓ, a p.1 ^ 2 := hsum_add
    _ ≤ 2 * (64 * ∑ m, a m ^ 2) := mul_le_mul' le_rfl hfirst
    _ = 128 * ∑ m, a m ^ 2 := by ring

private lemma sum_dyadicBox_inter_sq_le {j k ℓ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : NullMeasurableSet Ω volume) :
    ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
      volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) ^ 2 ≤
        min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + ℓ))) * volume Ω := by
  have hbox_le (m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) :
      volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) ≤
        min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + ℓ))) := by
    refine le_min (measure_mono Set.inter_subset_left) ?_
    calc volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2)
        ≤ volume (dyadicBox j k ℓ m.1 m.2.1 m.2.2) := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + ℓ)) := volume_dyadicBox j k ℓ m.1 m.2.1 m.2.2
  have hsum_le : ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
      volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) ≤ volume Ω := by
    let Ω₀ := toMeasurable volume Ω
    have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_toMeasurable volume Ω
    have hΩ₀_ae : Ω =ᵐ[volume] Ω₀ := hΩ.toMeasurable_ae_eq.symm
    have hdisj : Pairwise (Function.onFun Disjoint fun m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ) ↦
        Ω₀ ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) := by
      intro m n hmn
      refine (disjoint_dyadicBox ?_).mono Set.inter_subset_right Set.inter_subset_right
      intro h; apply hmn
      rcases m with ⟨m₁, m₂, m₃⟩; rcases n with ⟨n₁, n₂, n₃⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
    calc ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
          volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2)
        = ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
            volume (Ω₀ ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) :=
          Finset.sum_congr rfl fun m _ ↦ measure_congr (ae_eq_set.2
            ⟨measure_mono_null (t := Ω \ Ω₀)
              (fun _ hx ↦ And.intro hx.1.1 fun h ↦ hx.2 ⟨h, hx.1.2⟩)
              (ae_eq_set.1 hΩ₀_ae).1,
             measure_mono_null (t := Ω₀ \ Ω)
              (fun _ hx ↦ And.intro hx.1.1 fun h ↦ hx.2 ⟨h, hx.1.2⟩)
              (ae_eq_set.1 hΩ₀_ae).2⟩)
      _ = volume (⋃ m ∈ (Finset.univ : Finset (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))),
            Ω₀ ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) :=
          (measure_biUnion_finset (fun m _ n _ hmn ↦ hdisj hmn)
            (fun m _ ↦ hΩ₀_meas.inter (measurableSet_dyadicBox _ _ _ _ _ _))).symm
      _ ≤ volume Ω₀ := measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
      _ = volume Ω := (measure_congr hΩ₀_ae).symm
  calc ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
        volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) ^ 2
      = ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
          volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) *
            volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) :=
        Finset.sum_congr rfl fun m _ ↦ sq _
    _ ≤ ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
          min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + ℓ))) *
            volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul' (hbox_le m) le_rfl
    _ = min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + ℓ))) *
          ∑ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
            volume (Ω ∩ dyadicBox j k ℓ m.1 m.2.1 m.2.2) := by rw [Finset.mul_sum]
    _ ≤ min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + ℓ))) * volume Ω :=
        mul_le_mul' le_rfl hsum_le

private lemma min_rpow_le_rpow_mul_rpow (a b : ℝ≥0∞) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by
  have h1 : (min a b) ^ (1 - θ) ≤ a ^ (1 - θ) :=
    ENNReal.rpow_le_rpow (min_le_left a b) (sub_nonneg.2 hθ1)
  have h2 : (min a b) ^ θ ≤ b ^ θ := ENNReal.rpow_le_rpow (min_le_right a b) hθ0
  calc min a b = (min a b) ^ ((1 - θ) + θ) := by simp
    _ = (min a b) ^ (1 - θ) * (min a b) ^ θ :=
        ENNReal.rpow_add_of_nonneg (1 - θ) θ (sub_nonneg.2 hθ1) hθ0
    _ ≤ a ^ (1 - θ) * b ^ θ := mul_le_mul' h1 h2

private lemma tsum_triple_geom_ennreal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' t : ℕ × ℕ × ℕ, ENNReal.ofReal (r ^ (t.1 + t.2.1 + t.2.2)) =
      ENNReal.ofReal ((1 - r)⁻¹ ^ 3) := by
  have h1d : ∑' n : ℕ, ENNReal.ofReal (r ^ n) = ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hr0 n)
      (summable_geometric_of_lt_one hr0 hr1), tsum_geometric_of_lt_one hr0 hr1]
  have hsplit (t : ℕ × ℕ × ℕ) : ENNReal.ofReal (r ^ (t.1 + t.2.1 + t.2.2)) =
      ENNReal.ofReal (r ^ t.1) * (ENNReal.ofReal (r ^ t.2.1) * ENNReal.ofReal (r ^ t.2.2)) := by
    rw [pow_add, pow_add, mul_assoc, ENNReal.ofReal_mul (pow_nonneg hr0 _),
      ENNReal.ofReal_mul (pow_nonneg hr0 _)]
  simp_rw [hsplit]
  rw [tsum_prod' (f := fun p : ℕ × (ℕ × ℕ) ↦
    ENNReal.ofReal (r ^ p.1) * (ENNReal.ofReal (r ^ p.2.1) * ENNReal.ofReal (r ^ p.2.2)))]
  simp_rw [ENNReal.tsum_mul_left, tsum_prod' (f := fun q : ℕ × ℕ ↦
    ENNReal.ofReal (r ^ q.1) * ENNReal.ofReal (r ^ q.2)), ENNReal.tsum_mul_left, h1d,
    ENNReal.tsum_mul_right, h1d]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- **Bilinear-to-indicator reduction**: if `(A, B)` satisfies a dyadic bilinear `L²` restriction
bound on `[0, 1]³` with scale factor `2^{α (j + k + ℓ)}` (`0 < α < 1 / 2`), then `E_S` satisfies
the restricted strong-type `(p, 4)` bound on indicator functions `Ω.indicator 1` for every
`2 / (1 - α) < p < 4`. -/
theorem holdsQuadRestriction_indicator_of_bilinear_dyadic
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C_bi : ℝ} (hC_bi : 0 < C_bi)
    (hbi : ∀ (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)),
      WhitneyPair3D j k ℓ m n →
      ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ},
        MemLp f 2 volume → MemLp g 2 volume →
        Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2 →
        Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2 →
        eLpNorm (fun x ↦ quadExtensionOp A B unitCube f x *
          quadExtensionOp A B unitCube g x) 2 volume ≤
          ENNReal.ofReal (C_bi * (2 : ℝ) ^ (α * ((j + k + ℓ : ℕ) : ℝ))) *
            eLpNorm f 2 volume * eLpNorm g 2 volume)
    {p : ℝ} (hp_lo : 2 / (1 - α) < p) (hp_hi : p < 4) :
    ∃ C_ind : ℝ, 0 < C_ind ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
      NullMeasurableSet Ω volume → Ω ⊆ unitCube →
      eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
        ENNReal.ofReal C_ind * (volume Ω) ^ (1 / p) := by
  have h1α : 0 < 1 - α := by linarith
  have hp_pos : 0 < p := by
    have h2pos : 0 < 2 / (1 - α) := by positivity
    linarith
  have h2p_lt : 2 / p < 1 - α := by
    rw [div_lt_iff₀ hp_pos]; have h2 : 2 < p * (1 - α) := (div_lt_iff₀ h1α).mp hp_lo; linarith
  have h4p_eq : 4 / p = 2 * (2 / p) := by ring
  let θ : ℝ := 4 / p - 1
  have hθ0 : 0 < θ := by
    change 0 < 4 / p - 1; have : 1 < 4 / p := (one_lt_div hp_pos).2 hp_hi; linarith
  have hθ1 : θ < 1 := by change 4 / p - 1 < 1; linarith
  have hα_lt : α < (1 - θ) / 2 := by change α < (1 - (4 / p - 1)) / 2; linarith
  let δ : ℝ := (1 - θ) / 2 - α
  have hδ : 0 < δ := sub_pos.2 hα_lt
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ)
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  let C_sq : ℝ := 8 * (C_bi * Real.sqrt 128) * (1 - r)⁻¹ ^ 3
  have hC_sq_pos : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.2 hC_sq_pos, fun {Ω} hΩ _ ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun ξ ↦ (quadForm A ξ, quadForm B ξ)
  have hψ : AEMeasurable ψ volume :=
    ((continuous_quadForm A).prodMk (continuous_quadForm B)).aemeasurable
  let F : EuclideanSpace ℝ (Fin 5) → ℂ :=
    quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))
  have hF_int : IntegrableOn (Ω.indicator (fun _ ↦ (1 : ℂ))) unitCube volume := by
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      ((aestronglyMeasurable_const).indicator₀ hΩ).restrict (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Ω <;> simp [hξ]
  have hF_meas : AEStronglyMeasurable F volume :=
    (continuous_quadExtensionOp A B unitCube hF_int).aestronglyMeasurable
  have hbox_memLp (t : ℕ × ℕ × ℕ) (m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)) :
      MemLp ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2).indicator
        (fun _ ↦ (1 : ℂ))) 2 volume := by
    rw [memLp_indicator_iff_restrict
      (hΩ.inter (measurableSet_dyadicBox _ _ _ _ _ _).nullMeasurableSet)]
    have : IsFiniteMeasure (volume.restrict (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2)) :=
      isFiniteMeasure_restrict.2 ((measure_mono Set.inter_subset_right).trans_lt
        (by rw [volume_dyadicBox]; exact ENNReal.ofReal_lt_top)).ne
    exact memLp_const (1 : ℂ)
  have hbox_norm (t : ℕ × ℕ × ℕ) (m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)) :
      eLpNorm ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2).indicator
        (fun _ ↦ (1 : ℂ))) 2 volume =
        volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_indicator_const
      (hΩ.inter (measurableSet_dyadicBox _ _ _ _ _ _).nullMeasurableSet)
      (by norm_num) (by norm_num)]
    simp [ENNReal.toReal_ofNat]
  have hterm (t : ℕ × ℕ × ℕ) :
      (∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
        eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
          phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
            (fun _ ↦ (1 : ℂ))) x *
          phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator
            (fun _ ↦ (1 : ℂ))) x) 2 volume ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C_bi * Real.sqrt 128) * ENNReal.ofReal (r ^ (t.1 + t.2.1 + t.2.2)) *
        (volume Ω) ^ (2 / p) := by
    set N : ℕ := t.1 + t.2.1 + t.2.2
    let B_t : ℝ≥0∞ := ENNReal.ofReal (C_bi * (2 : ℝ) ^ (α * (N : ℝ)))
    have hp_le (p : (Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)) ×
        (Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)))
        (hp : p ∈ whitneyPairs3D t.1 t.2.1 t.2.2) :
        eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
          phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
            (fun _ ↦ (1 : ℂ))) x *
          phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator
            (fun _ ↦ (1 : ℂ))) x) 2 volume ^ 2 ≤
        B_t ^ 2 * (volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) *
          volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2)) := by
      have hbi' := hbi t.1 t.2.1 t.2.2 p.1 p.2 (mem_whitneyPairs3D.1 hp)
        (hbox_memLp t p.1) (hbox_memLp t p.2)
        (Set.support_indicator_subset.trans Set.inter_subset_right)
        (Set.support_indicator_subset.trans Set.inter_subset_right)
      simp_rw [quadExtensionOp_eq_phaseExtOp A B unitCube] at hbi'
      rw [hbox_norm t p.1, hbox_norm t p.2] at hbi'
      have hsq := pow_le_pow_left' hbi' 2
      have h1 : (volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) ^ (1 / 2 : ℝ)) ^ 2 =
          volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      have h2 : (volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2) ^ (1 / 2 : ℝ)) ^ 2 =
          volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      calc eLpNorm _ 2 volume ^ 2
          ≤ (B_t * volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) ^ (1 / 2 : ℝ) *
              volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2) ^ (1 / 2 : ℝ)) ^ 2 := hsq
        _ = B_t ^ 2 *
              ((volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) ^ (1 / 2 : ℝ)) ^ 2 *
              (volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2) ^
                (1 / 2 : ℝ)) ^ 2) := by ring
        _ = B_t ^ 2 * (volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) *
              volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2)) := by
            rw [h1, h2]
    have hsum1 : ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
        eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
          phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
            (fun _ ↦ (1 : ℂ))) x *
          phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator
            (fun _ ↦ (1 : ℂ))) x) 2 volume ^ 2 ≤
        B_t ^ 2 * (ENNReal.ofReal 128 *
          (min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) * volume Ω)) := by
      calc ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2, _
          ≤ ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
              B_t ^ 2 * (volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) *
                volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2)) :=
            Finset.sum_le_sum fun p hp ↦ hp_le p hp
        _ = B_t ^ 2 * ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
              volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2) *
                volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
            rw [Finset.mul_sum]
        _ ≤ B_t ^ 2 * (128 * ∑ m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2),
              volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2) ^ 2) :=
            mul_le_mul' le_rfl (whitney_diag_sum_le t.1 t.2.1 t.2.2
              (fun m ↦ volume (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2)))
        _ ≤ B_t ^ 2 * (ENNReal.ofReal 128 *
              (min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) * volume Ω)) := by
            rw [show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by norm_num]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (sum_dyadicBox_inter_sq_le hΩ))
    have hmin_le : min (volume Ω) (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) * volume Ω ≤
        (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ) * (volume Ω) ^ (1 + θ) := by
      rw [min_comm]
      calc min (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) (volume Ω) * volume Ω
          ≤ ((ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ) * (volume Ω) ^ θ) * volume Ω :=
            mul_le_mul' (min_rpow_le_rpow_mul_rpow _ _ hθ0.le hθ1.le) le_rfl
        _ = (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ) * ((volume Ω) ^ θ * volume Ω) := by ring
        _ = (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ) * (volume Ω) ^ (1 + θ) := by
            congr 1; conv_lhs => rhs; rw [← ENNReal.rpow_one (volume Ω)]
            rw [← ENNReal.rpow_add_of_nonneg θ 1 hθ0.le zero_le_one, add_comm]
    have hscale_eq : B_t * ENNReal.ofReal (Real.sqrt 128) *
        ((ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (C_bi * Real.sqrt 128) * ENNReal.ofReal (r ^ N) := by
      rw [← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by nlinarith [hθ1])]
      dsimp only [B_t]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow1 : (2 : ℝ)⁻¹ ^ N = (2 : ℝ) ^ (-(N : ℝ)) := by
        rw [inv_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have hpow2 : r ^ N = (2 : ℝ) ^ (-δ * (N : ℝ)) := by
        dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [hpow1, hpow2, ← Real.rpow_mul (by norm_num)]
      have hexp : α * (N : ℝ) + (-(N : ℝ)) * ((1 - θ) * (1 / 2)) = -δ * (N : ℝ) := by
        dsimp [δ]; ring
      calc C_bi * (2 : ℝ) ^ (α * (N : ℝ)) * Real.sqrt 128 *
            (2 : ℝ) ^ (-(N : ℝ) * ((1 - θ) * (1 / 2)))
          = (C_bi * Real.sqrt 128) *
              ((2 : ℝ) ^ (α * (N : ℝ)) * (2 : ℝ) ^ (-(N : ℝ) * ((1 - θ) * (1 / 2)))) := by ring
        _ = (C_bi * Real.sqrt 128) * (2 : ℝ) ^ (-δ * (N : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), hexp]
    have h128 : (ENNReal.ofReal 128) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 128) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    have hBsq : (B_t ^ 2) ^ (1 / 2 : ℝ) = B_t := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hvol_exp : ((volume Ω) ^ (1 + θ)) ^ (1 / 2 : ℝ) = (volume Ω) ^ (2 / p) := by
      rw [← ENNReal.rpow_mul]; congr 1; dsimp [θ]; ring
    calc (∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2, _) ^ (1 / 2 : ℝ)
        ≤ (B_t ^ 2 * (ENNReal.ofReal 128 *
            ((ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ) * (volume Ω) ^ (1 + θ)))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow
            (hsum1.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmin_le)))
            (by positivity)
      _ = (B_t ^ 2) ^ (1 / 2 : ℝ) * ((ENNReal.ofReal 128) ^ (1 / 2 : ℝ) *
            (((ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ)) ^ (1 / 2 : ℝ) *
              ((volume Ω) ^ (1 + θ)) ^ (1 / 2 : ℝ))) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      _ = (B_t * ENNReal.ofReal (Real.sqrt 128) *
            ((ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) ^ (1 - θ)) ^ (1 / 2 : ℝ)) *
            (volume Ω) ^ (2 / p) := by rw [hBsq, h128, hvol_exp]; ring
      _ = ENNReal.ofReal (C_bi * Real.sqrt 128) * ENNReal.ofReal (r ^ (t.1 + t.2.1 + t.2.2)) *
            (volume Ω) ^ (2 / p) := by rw [hscale_eq]
  have hsq_bound : eLpNorm (fun x ↦ F x ^ 2) 2 volume ≤
      ENNReal.ofReal C_sq * (volume Ω) ^ (2 / p) := by
    have hF_eq : (fun x ↦ F x ^ 2) = fun x ↦
        phaseExtOp ψ unitCube (Ω.indicator (fun _ ↦ (1 : ℂ))) x ^ 2 := by
      ext x; simp [F, ψ, quadExtensionOp_eq_phaseExtOp]
    rw [hF_eq]
    calc eLpNorm (fun x ↦ phaseExtOp ψ unitCube (Ω.indicator (fun _ ↦ (1 : ℂ))) x ^ 2) 2 volume
        ≤ 8 * ∑' t : ℕ × ℕ × ℕ,
            (∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2, _) ^ (1 / 2 : ℝ) :=
          eLpNorm_phaseExtOp_indicator_sq_le hψ hΩ
      _ ≤ 8 * ∑' t : ℕ × ℕ × ℕ,
            (ENNReal.ofReal (C_bi * Real.sqrt 128) * ENNReal.ofReal (r ^ (t.1 + t.2.1 + t.2.2)) *
              (volume Ω) ^ (2 / p)) :=
          mul_le_mul' le_rfl (tsum_le_tsum hterm)
      _ = (8 * ENNReal.ofReal (C_bi * Real.sqrt 128) *
            ∑' t : ℕ × ℕ × ℕ, ENNReal.ofReal (r ^ (t.1 + t.2.1 + t.2.2))) *
            (volume Ω) ^ (2 / p) := by
          simp_rw [mul_assoc]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal C_sq * (volume Ω) ^ (2 / p) := by
          rw [tsum_triple_geom_ennreal hr0 hr1, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  rw [eLpNorm_four_eq_eLpNorm_sq_two_rpow F hF_meas]
  calc eLpNorm (fun x ↦ F x ^ 2) 2 volume ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal C_sq * (volume Ω) ^ (2 / p)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_bound (by positivity)
    _ = (ENNReal.ofReal C_sq) ^ (1 / 2 : ℝ) * ((volume Ω) ^ (2 / p)) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt C_sq) * (volume Ω) ^ (1 / p) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC_sq_pos.le (by norm_num),
          ← ENNReal.rpow_mul, show (2 / p) * (1 / 2 : ℝ) = 1 / p by ring]

end BilinearToIndicator

section DyadicInterpolation

private def dyadicBitSet (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (r : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ ∈ Ω | (2 : ℝ)⁻¹ ^ (n + 1) ≤ r ξ}

private def dyadicRem (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => φ
  | n + 1 => fun ξ ↦ dyadicRem Ω φ n ξ - (2 : ℝ)⁻¹ ^ (n + 1) *
      (dyadicBitSet Ω (dyadicRem Ω φ n) n).indicator (fun _ ↦ (1 : ℝ)) ξ

private lemma dyadicBitSet_subset (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (r : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) : dyadicBitSet Ω r n ⊆ Ω :=
  fun _ hξ ↦ hξ.1

private lemma dyadicRem_props {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφm : Measurable φ)
    (hφ : ∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ) (n : ℕ) :
    Measurable (dyadicRem Ω φ n) ∧ MeasurableSet (dyadicBitSet Ω (dyadicRem Ω φ n) n) ∧
      (∀ ξ ∉ Ω, dyadicRem Ω φ n ξ = 0) ∧
      (∀ ξ ∈ Ω, 0 ≤ dyadicRem Ω φ n ξ ∧ dyadicRem Ω φ n ξ ≤ (2 : ℝ)⁻¹ ^ n) := by
  induction n with
  | zero =>
    have hA : MeasurableSet (dyadicBitSet Ω (dyadicRem Ω φ 0) 0) :=
      hΩ.inter (measurableSet_le measurable_const hφm)
    refine ⟨hφm, hA, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have h1 := hφ ξ
      simp only [Set.indicator_of_notMem hξ] at h1
      change 0 ≤ φ ξ ∧ φ ξ ≤ 0 at h1; change φ ξ = 0
      linarith [h1.1, h1.2]
    · have h1 := hφ ξ
      simp only [Set.indicator_of_mem hξ] at h1
      simpa [dyadicRem] using h1
  | succ n ih =>
    rcases ih with ⟨hrm, hAm, hrout, hrin⟩
    have hrm' : Measurable (dyadicRem Ω φ (n + 1)) :=
      hrm.sub (measurable_const.mul (measurable_const.indicator hAm))
    have hAm' : MeasurableSet (dyadicBitSet Ω (dyadicRem Ω φ (n + 1)) (n + 1)) :=
      hΩ.inter (measurableSet_le measurable_const hrm')
    refine ⟨hrm', hAm', fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have hnot : ξ ∉ dyadicBitSet Ω (dyadicRem Ω φ n) n := fun h ↦ hξ h.1
      change dyadicRem Ω φ n ξ - (2 : ℝ)⁻¹ ^ (n + 1) *
        (dyadicBitSet Ω (dyadicRem Ω φ n) n).indicator (fun _ ↦ (1 : ℝ)) ξ = 0
      rw [Set.indicator_of_notMem hnot, hrout ξ hξ]; ring
    · obtain ⟨h0, hle⟩ := hrin ξ hξ
      have hpow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [pow_succ']; ring
      change 0 ≤ dyadicRem Ω φ n ξ - (2 : ℝ)⁻¹ ^ (n + 1) *
          (dyadicBitSet Ω (dyadicRem Ω φ n) n).indicator (fun _ ↦ (1 : ℝ)) ξ ∧
        dyadicRem Ω φ n ξ - (2 : ℝ)⁻¹ ^ (n + 1) *
          (dyadicBitSet Ω (dyadicRem Ω φ n) n).indicator (fun _ ↦ (1 : ℝ)) ξ ≤ (2 : ℝ)⁻¹ ^ (n + 1)
      by_cases hbit : (2 : ℝ)⁻¹ ^ (n + 1) ≤ dyadicRem Ω φ n ξ
      · have hmem : ξ ∈ dyadicBitSet Ω (dyadicRem Ω φ n) n := ⟨hξ, hbit⟩
        rw [Set.indicator_of_mem hmem, mul_one]
        exact ⟨sub_nonneg.2 hbit, by linarith⟩
      · have hnot : ξ ∉ dyadicBitSet Ω (dyadicRem Ω φ n) n := fun h ↦ hbit h.2
        rw [Set.indicator_of_notMem hnot, mul_zero, sub_zero]
        exact ⟨h0, le_of_not_ge hbit⟩

private lemma dyadicRem_expansion (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (N : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (φ ξ : ℂ) = (dyadicRem Ω φ N ξ : ℂ) +
      ∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) *
        (dyadicBitSet Ω (dyadicRem Ω φ n) n).indicator (fun _ ↦ (1 : ℂ)) ξ := by
  induction N with
  | zero => simp [dyadicRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, add_right_comm, ih]
    congr 1
    change (dyadicRem Ω φ N ξ : ℂ) =
      ((dyadicRem Ω φ N ξ - (2 : ℝ)⁻¹ ^ (N + 1) *
        (dyadicBitSet Ω (dyadicRem Ω φ N) N).indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ) +
      ((2 : ℝ)⁻¹ ^ (N + 1) : ℂ) *
        (dyadicBitSet Ω (dyadicRem Ω φ N) N).indicator (fun _ ↦ (1 : ℂ)) ξ
    by_cases hmem : ξ ∈ dyadicBitSet Ω (dyadicRem Ω φ N) N
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; push_cast; ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; push_cast; ring

private lemma eLpNorm_quadExtensionOp_nonneg_le_of_indicator
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {r C : ℝ} (hr : 0 < r) (_hC : 0 < C)
    (hbd : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
      NullMeasurableSet Ω volume → Ω ⊆ unitCube →
      eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
        ENNReal.ofReal C * (volume Ω) ^ (1 / r))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hΩsub : Ω ⊆ unitCube)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφm : Measurable φ)
    (hφ : ∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ) :
    eLpNorm (quadExtensionOp A B unitCube (fun ξ ↦ (φ ξ : ℂ))) 4 volume ≤
      ENNReal.ofReal C * (volume Ω) ^ (1 / r) := by
  let bit (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
    dyadicBitSet Ω (dyadicRem Ω φ n) n
  let S (N : ℕ) (x : EuclideanSpace ℝ (Fin 5)) : ℂ :=
    ∑ n ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) *
      quadExtensionOp A B unitCube ((bit n).indicator (fun _ ↦ (1 : ℂ))) x
  have hbit_int (n : ℕ) :
      IntegrableOn ((bit n).indicator (fun _ ↦ (1 : ℂ))) unitCube volume := by
    have hAm := (dyadicRem_props hΩ hφm hφ n).2.1
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      ((aestronglyMeasurable_const).indicator hAm).restrict (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ bit n <;> simp [hξ]
  have hrem_int (N : ℕ) :
      IntegrableOn (fun ξ ↦ (dyadicRem Ω φ N ξ : ℂ)) unitCube volume := by
    obtain ⟨hrm, _, hrout, hrin⟩ := dyadicRem_props hΩ hφm hφ N
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      (Complex.continuous_ofReal.measurable.comp hrm).aestronglyMeasurable.restrict
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hξ : ξ ∈ Ω
    · obtain ⟨h0, hle⟩ := hrin ξ hξ
      rw [abs_of_nonneg h0]; exact hle.trans (pow_le_one₀ (by norm_num) (by norm_num))
    · simp [hrout ξ hξ]
  have hφ_int : IntegrableOn (fun ξ ↦ (φ ξ : ℂ)) unitCube volume := hrem_int 0
  have hpart_int (N : ℕ) : IntegrableOn (fun ξ ↦ ∑ n ∈ Finset.range N,
      ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) * (bit n).indicator (fun _ ↦ (1 : ℂ)) ξ)
      unitCube volume := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hfun_eq : (fun ξ ↦ ∑ n ∈ Finset.range (N + 1),
          ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) * (bit n).indicator (fun _ ↦ (1 : ℂ)) ξ) =
          (fun ξ ↦ ∑ n ∈ Finset.range N,
            ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) * (bit n).indicator (fun _ ↦ (1 : ℂ)) ξ) +
          (fun ξ ↦ ((2 : ℝ)⁻¹ ^ (N + 1) : ℂ) * (bit N).indicator (fun _ ↦ (1 : ℂ)) ξ) := by
        ext ξ; simp [Finset.sum_range_succ]
      rw [hfun_eq]; exact ih.add ((hbit_int N).const_mul _)
  have hdiff (N : ℕ) (x : EuclideanSpace ℝ (Fin 5)) :
      quadExtensionOp A B unitCube (fun ξ ↦ (φ ξ : ℂ)) x - S N x =
        quadExtensionOp A B unitCube (fun ξ ↦ (dyadicRem Ω φ N ξ : ℂ)) x := by
    have hsum_op : quadExtensionOp A B unitCube (fun ξ ↦ ∑ n ∈ Finset.range N,
        ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) * (bit n).indicator (fun _ ↦ (1 : ℂ)) ξ) x =
        S N x := by
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, S]
        exact quadExtensionOp_zero A B unitCube x
      | succ N ih =>
        have hfun_eq : (fun ξ ↦ ∑ n ∈ Finset.range (N + 1),
            ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) * (bit n).indicator (fun _ ↦ (1 : ℂ)) ξ) =
            (fun ξ ↦ ∑ n ∈ Finset.range N,
              ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) * (bit n).indicator (fun _ ↦ (1 : ℂ)) ξ) +
            (fun ξ ↦ ((2 : ℝ)⁻¹ ^ (N + 1) : ℂ) * (bit N).indicator (fun _ ↦ (1 : ℂ)) ξ) := by
          ext ξ; simp [Finset.sum_range_succ]
        rw [hfun_eq, quadExtensionOp_add A B unitCube (hpart_int N) ((hbit_int N).const_mul _),
          quadExtensionOp_const_mul, ih]
        simp [S, Finset.sum_range_succ]
    have hexp : (fun ξ ↦ (φ ξ : ℂ)) = (fun ξ ↦ (dyadicRem Ω φ N ξ : ℂ)) +
        (fun ξ ↦ ∑ n ∈ Finset.range N,
          ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) * (bit n).indicator (fun _ ↦ (1 : ℂ)) ξ) :=
      funext (dyadicRem_expansion Ω φ N)
    rw [hexp, quadExtensionOp_add A B unitCube (hrem_int N) (hpart_int N), hsum_op,
      add_sub_cancel_right]
  have htends (x : EuclideanSpace ℝ (Fin 5)) :
      Filter.Tendsto (fun N ↦ S N x) Filter.atTop
        (nhds (quadExtensionOp A B unitCube (fun ξ ↦ (φ ξ : ℂ)) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    rw [norm_sub_rev, hdiff N x]
    calc ‖quadExtensionOp A B unitCube (fun ξ ↦ (dyadicRem Ω φ N ξ : ℂ)) x‖
        ≤ ∫ ξ in unitCube, ‖(dyadicRem Ω φ N ξ : ℂ)‖ := norm_quadExtensionOp_le _ _ _ _ _
      _ ≤ ∫ _ξ in unitCube, (2 : ℝ)⁻¹ ^ N := by
          refine setIntegral_mono_on (hrem_int N).norm
            (integrableOn_const (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
            measurableSet_unitCube fun ξ _ ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          obtain ⟨_, _, hrout, hrin⟩ := dyadicRem_props hΩ hφm hφ N
          by_cases hξ : ξ ∈ Ω
          · rw [abs_of_nonneg (hrin ξ hξ).1]; exact (hrin ξ hξ).2
          · simp [hrout ξ hξ]
      _ = (2 : ℝ)⁻¹ ^ N := by simp [Measure.real, volume_unitCube]
  have hS_meas (N : ℕ) : AEStronglyMeasurable (S N) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      ((continuous_quadExtensionOp A B unitCube (hbit_int n)).aestronglyMeasurable.const_mul _)
  have hgeom (N : ℕ) : ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (n + 1) = 1 - (2 : ℝ)⁻¹ ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  have hS_bound (N : ℕ) : eLpNorm (S N) 4 volume ≤ ENNReal.ofReal C * (volume Ω) ^ (1 / r) := by
    have hS_fun : S N = ∑ n ∈ Finset.range N, fun x ↦ ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) *
        quadExtensionOp A B unitCube ((bit n).indicator (fun _ ↦ (1 : ℂ))) x := by
      ext x; simp [S]
    calc eLpNorm (S N) 4 volume
        ≤ ∑ n ∈ Finset.range N, eLpNorm (fun x ↦ ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) *
            quadExtensionOp A B unitCube ((bit n).indicator (fun _ ↦ (1 : ℂ))) x) 4 volume := by
          rw [hS_fun]; exact eLpNorm_sum_le (p := 4) (by norm_num)
      _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) *
            (ENNReal.ofReal C * (volume Ω) ^ (1 / r)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hsmul : (fun x ↦ ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) *
              quadExtensionOp A B unitCube ((bit n).indicator (fun _ ↦ (1 : ℂ))) x) =
              ((2 : ℝ)⁻¹ ^ (n + 1)) • quadExtensionOp A B unitCube
                ((bit n).indicator (fun _ ↦ (1 : ℂ))) := by
            ext x; simp [Complex.real_smul]
          rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity)]
          refine mul_le_mul' le_rfl
            ((hbd (dyadicRem_props hΩ hφm hφ n).2.1.nullMeasurableSet
              ((dyadicBitSet_subset Ω _ n).trans hΩsub)).trans ?_)
          exact mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (measure_mono (dyadicBitSet_subset Ω _ n)) (by positivity))
      _ = ENNReal.ofReal (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (n + 1)) *
            (ENNReal.ofReal C * (volume Ω) ^ (1 / r)) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal 1 * (ENNReal.ofReal C * (volume Ω) ^ (1 / r)) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          rw [hgeom N]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N by positivity]
      _ = ENNReal.ofReal C * (volume Ω) ^ (1 / r) := by simp
  calc eLpNorm (quadExtensionOp A B unitCube (fun ξ ↦ (φ ξ : ℂ))) 4 volume
      ≤ Filter.liminf (fun N ↦ eLpNorm (S N) 4 volume) Filter.atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hS_meas _
          (continuous_quadExtensionOp A B unitCube hφ_int).aestronglyMeasurable
          (ae_of_all _ htends)
    _ ≤ Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal C * (volume Ω) ^ (1 / r)) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hS_bound)
          (by isBoundedDefault) (by isBoundedDefault)
    _ = ENNReal.ofReal C * (volume Ω) ^ (1 / r) := Filter.liminf_const _

private lemma eLpNorm_quadExtensionOp_bounded_le_of_indicator
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hbd : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
      NullMeasurableSet Ω volume → Ω ⊆ unitCube →
      eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
        ENNReal.ofReal C * (volume Ω) ^ (1 / r))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hΩsub : Ω ⊆ unitCube)
    {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hgm : Measurable g)
    (hgsupp : ∀ ξ ∉ Ω, g ξ = 0) (hgbd : ∀ ξ ∈ Ω, ‖g ξ‖ ≤ 1) :
    eLpNorm (quadExtensionOp A B unitCube g) 4 volume ≤
      ENNReal.ofReal (4 * C) * (volume Ω) ^ (1 / r) := by
  let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦ max (g ξ).re 0
  let φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦ max (-(g ξ).re) 0
  let φ₃ : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦ max (g ξ).im 0
  let φ₄ : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦ max (-(g ξ).im) 0
  have hpart_bd (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφm : Measurable φ)
      (hφ : ∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ) :
      eLpNorm (quadExtensionOp A B unitCube (fun ξ ↦ (φ ξ : ℂ))) 4 volume ≤
        ENNReal.ofReal C * (volume Ω) ^ (1 / r) :=
    eLpNorm_quadExtensionOp_nonneg_le_of_indicator hr hC hbd hΩ hΩsub hφm hφ
  have hφ₁_prop (ξ : EuclideanSpace ℝ (Fin 3)) :
      0 ≤ φ₁ ξ ∧ φ₁ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ := by
    by_cases hξ : ξ ∈ Ω
    · simp only [φ₁, Set.indicator_of_mem hξ, le_max_iff, le_refl, or_true, true_and, max_le_iff,
        zero_le_one, and_true]
      exact (Complex.re_le_norm (g ξ)).trans (hgbd ξ hξ)
    · simp [φ₁, hgsupp ξ hξ, hξ]
  have hφ₂_prop (ξ : EuclideanSpace ℝ (Fin 3)) :
      0 ≤ φ₂ ξ ∧ φ₂ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ := by
    by_cases hξ : ξ ∈ Ω
    · simp only [φ₂, Set.indicator_of_mem hξ, le_max_iff, le_refl, or_true, true_and, max_le_iff,
        zero_le_one, and_true]
      exact (neg_le.2 (abs_le.mp (Complex.abs_re_le_norm (g ξ))).1).trans (hgbd ξ hξ)
    · simp [φ₂, hgsupp ξ hξ, hξ]
  have hφ₃_prop (ξ : EuclideanSpace ℝ (Fin 3)) :
      0 ≤ φ₃ ξ ∧ φ₃ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ := by
    by_cases hξ : ξ ∈ Ω
    · simp only [φ₃, Set.indicator_of_mem hξ, le_max_iff, le_refl, or_true, true_and, max_le_iff,
        zero_le_one, and_true]
      exact (Complex.im_le_norm (g ξ)).trans (hgbd ξ hξ)
    · simp [φ₃, hgsupp ξ hξ, hξ]
  have hφ₄_prop (ξ : EuclideanSpace ℝ (Fin 3)) :
      0 ≤ φ₄ ξ ∧ φ₄ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ := by
    by_cases hξ : ξ ∈ Ω
    · simp only [φ₄, Set.indicator_of_mem hξ, le_max_iff, le_refl, or_true, true_and, max_le_iff,
        zero_le_one, and_true]
      exact (neg_le.2 (abs_le.mp (Complex.abs_im_le_norm (g ξ))).1).trans (hgbd ξ hξ)
    · simp [φ₄, hgsupp ξ hξ, hξ]
  have h1 := hpart_bd φ₁ ((Complex.continuous_re.measurable.comp hgm).max measurable_const) hφ₁_prop
  have h2 := hpart_bd φ₂
    (((Complex.continuous_re.measurable.comp hgm).neg).max measurable_const) hφ₂_prop
  have h3 := hpart_bd φ₃ ((Complex.continuous_im.measurable.comp hgm).max measurable_const) hφ₃_prop
  have h4 := hpart_bd φ₄
    (((Complex.continuous_im.measurable.comp hgm).neg).max measurable_const) hφ₄_prop
  have hint_part (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφm : Measurable φ)
      (hφ : ∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ Ω.indicator (fun _ ↦ (1 : ℝ)) ξ) :
      IntegrableOn (fun ξ ↦ (φ ξ : ℂ)) unitCube volume := by
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      (Complex.continuous_ofReal.measurable.comp hφm).aestronglyMeasurable.restrict
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ ξ).1]
    by_cases hξ : ξ ∈ Ω
    · simpa [hξ] using (hφ ξ).2
    · have h0 := (hφ ξ).1; have hle := (hφ ξ).2
      simp only [Set.indicator_of_notMem hξ] at hle; linarith
  have hi1 := hint_part φ₁
    ((Complex.continuous_re.measurable.comp hgm).max measurable_const) hφ₁_prop
  have hi2 := hint_part φ₂
    (((Complex.continuous_re.measurable.comp hgm).neg).max measurable_const) hφ₂_prop
  have hi3 := hint_part φ₃
    ((Complex.continuous_im.measurable.comp hgm).max measurable_const) hφ₃_prop
  have hi4 := hint_part φ₄
    (((Complex.continuous_im.measurable.comp hgm).neg).max measurable_const) hφ₄_prop
  have hg_decomp : g = fun ξ ↦
      ((φ₁ ξ : ℂ) + (-1 : ℂ) * (φ₂ ξ : ℂ)) +
        Complex.I * ((φ₃ ξ : ℂ) + (-1 : ℂ) * (φ₄ ξ : ℂ)) := by
    ext ξ
    apply Complex.ext
    · simp only [φ₁, φ₂, neg_mul, one_mul, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.add_im, Complex.ofReal_im,
        Complex.neg_im, neg_zero, add_zero, mul_zero, sub_self]
      rcases le_total 0 (g ξ).re with hre | hre
      · rw [max_eq_left hre, max_eq_right (neg_nonpos.2 hre)]; ring
      · rw [max_eq_right hre, max_eq_left (neg_nonneg.2 hre)]; ring
    · simp only [φ₃, φ₄, neg_mul, one_mul, Complex.add_im, Complex.ofReal_im, Complex.neg_im,
        neg_zero, add_zero, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, Complex.add_re,
        Complex.ofReal_re, Complex.neg_re, zero_add]
      rcases le_total 0 (g ξ).im with him | him
      · rw [max_eq_left him, max_eq_right (neg_nonpos.2 him)]; ring
      · rw [max_eq_right him, max_eq_left (neg_nonneg.2 him)]; ring
  have hop_eq : quadExtensionOp A B unitCube g =
      (quadExtensionOp A B unitCube (fun ξ ↦ (φ₁ ξ : ℂ)) +
        fun x ↦ (-1 : ℂ) * quadExtensionOp A B unitCube (fun ξ ↦ (φ₂ ξ : ℂ)) x) +
      fun x ↦ Complex.I * (quadExtensionOp A B unitCube (fun ξ ↦ (φ₃ ξ : ℂ)) x +
        (-1 : ℂ) * quadExtensionOp A B unitCube (fun ξ ↦ (φ₄ ξ : ℂ)) x) := by
    ext x
    calc quadExtensionOp A B unitCube g x
        = quadExtensionOp A B unitCube ((fun ξ ↦ (φ₁ ξ : ℂ) + (-1 : ℂ) * (φ₂ ξ : ℂ)) +
            (fun ξ ↦ Complex.I * ((φ₃ ξ : ℂ) + (-1 : ℂ) * (φ₄ ξ : ℂ)))) x := by
          rw [hg_decomp]; rfl
      _ = quadExtensionOp A B unitCube (fun ξ ↦ (φ₁ ξ : ℂ) + (-1 : ℂ) * (φ₂ ξ : ℂ)) x +
            quadExtensionOp A B unitCube
              (fun ξ ↦ Complex.I * ((φ₃ ξ : ℂ) + (-1 : ℂ) * (φ₄ ξ : ℂ))) x :=
          quadExtensionOp_add A B unitCube (hi1.add (hi2.const_mul _))
            ((hi3.add (hi4.const_mul _)).const_mul _) x
      _ = (quadExtensionOp A B unitCube (fun ξ ↦ (φ₁ ξ : ℂ)) x +
            (-1 : ℂ) * quadExtensionOp A B unitCube (fun ξ ↦ (φ₂ ξ : ℂ)) x) +
          Complex.I * (quadExtensionOp A B unitCube (fun ξ ↦ (φ₃ ξ : ℂ)) x +
            (-1 : ℂ) * quadExtensionOp A B unitCube (fun ξ ↦ (φ₄ ξ : ℂ)) x) := by
          have h12 : (fun ξ ↦ (φ₁ ξ : ℂ) + (-1 : ℂ) * (φ₂ ξ : ℂ)) =
              (fun ξ ↦ (φ₁ ξ : ℂ)) + fun ξ ↦ (-1 : ℂ) * (φ₂ ξ : ℂ) := rfl
          have h34 : (fun ξ ↦ (φ₃ ξ : ℂ) + (-1 : ℂ) * (φ₄ ξ : ℂ)) =
              (fun ξ ↦ (φ₃ ξ : ℂ)) + fun ξ ↦ (-1 : ℂ) * (φ₄ ξ : ℂ) := rfl
          rw [h12, quadExtensionOp_add A B unitCube hi1 (hi2.const_mul _) x,
            quadExtensionOp_const_mul, quadExtensionOp_const_mul, h34,
            quadExtensionOp_add A B unitCube hi3 (hi4.const_mul _) x, quadExtensionOp_const_mul]
  have hneg_norm (H : EuclideanSpace ℝ (Fin 5) → ℂ) :
      eLpNorm (fun x ↦ (-1 : ℂ) * H x) 4 volume = eLpNorm H 4 volume := by
    have : (fun x ↦ (-1 : ℂ) * H x) = (-1 : ℝ) • H := funext fun x ↦ by simp
    rw [this, eLpNorm_const_smul]; simp
  have hI_norm (H : EuclideanSpace ℝ (Fin 5) → ℂ) :
      eLpNorm (fun x ↦ Complex.I * H x) 4 volume = eLpNorm H 4 volume := by
    have : (fun x ↦ Complex.I * H x) = Complex.I • H := rfl
    rw [this, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  rw [hop_eq]
  calc eLpNorm _ 4 volume
      ≤ eLpNorm (quadExtensionOp A B unitCube (fun ξ ↦ (φ₁ ξ : ℂ)) +
          fun x ↦ (-1 : ℂ) * quadExtensionOp A B unitCube (fun ξ ↦ (φ₂ ξ : ℂ)) x) 4 volume +
          eLpNorm (fun x ↦ Complex.I * (quadExtensionOp A B unitCube (fun ξ ↦ (φ₃ ξ : ℂ)) x +
            (-1 : ℂ) * quadExtensionOp A B unitCube (fun ξ ↦ (φ₄ ξ : ℂ)) x)) 4 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ (eLpNorm (quadExtensionOp A B unitCube (fun ξ ↦ (φ₁ ξ : ℂ))) 4 volume +
          eLpNorm (fun x ↦ (-1 : ℂ) *
            quadExtensionOp A B unitCube (fun ξ ↦ (φ₂ ξ : ℂ)) x) 4 volume) +
          (eLpNorm (quadExtensionOp A B unitCube (fun ξ ↦ (φ₃ ξ : ℂ))) 4 volume +
          eLpNorm (fun x ↦ (-1 : ℂ) *
            quadExtensionOp A B unitCube (fun ξ ↦ (φ₄ ξ : ℂ)) x) 4 volume) := by
        rw [hI_norm]
        exact add_le_add (eLpNorm_add_le (by norm_num)) (eLpNorm_add_le (by norm_num))
    _ ≤ (ENNReal.ofReal C * (volume Ω) ^ (1 / r) + ENNReal.ofReal C * (volume Ω) ^ (1 / r)) +
          (ENNReal.ofReal C * (volume Ω) ^ (1 / r) + ENNReal.ofReal C * (volume Ω) ^ (1 / r)) := by
        rw [hneg_norm, hneg_norm]
        exact add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = ENNReal.ofReal (4 * C) * (volume Ω) ^ (1 / r) := by
        rw [show (4 : ℝ) * C = (C + C) + (C + C) by ring,
          ENNReal.ofReal_add (add_nonneg hC.le hC.le) (add_nonneg hC.le hC.le),
          ENNReal.ofReal_add hC.le hC.le]
        ring

private def dyadicLevelSet (f : EuclideanSpace ℝ (Fin 3) → ℂ) (k : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ ∈ unitCube | (2 : ℝ) ^ k < ‖f ξ‖ ∧ ‖f ξ‖ ≤ (2 : ℝ) ^ (k + 1)}

private def dyadicLevelPiece (f : EuclideanSpace ℝ (Fin 3) → ℂ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ := by
  classical
  exact if ξ ∈ dyadicLevelSet f k then ((2 : ℝ) ^ (-(k + 1)) : ℂ) * f ξ else 0

private lemma exists_unique_mem_dyadicLevelSet {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ unitCube) (hf : f ξ ≠ 0) :
    ∃! k : ℤ, ξ ∈ dyadicLevelSet f k := by
  have hpos : 0 < ‖f ξ‖ := norm_pos_iff.2 hf
  let k₀ : ℤ := Int.ceil (Real.logb 2 ‖f ξ‖) - 1
  have hlt : (k₀ : ℝ) < Real.logb 2 ‖f ξ‖ := by
    change ((Int.ceil (Real.logb 2 ‖f ξ‖) - 1 : ℤ) : ℝ) < Real.logb 2 ‖f ξ‖
    push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 ‖f ξ‖)]
  have hle : Real.logb 2 ‖f ξ‖ ≤ ((k₀ + 1 : ℤ) : ℝ) := by
    change Real.logb 2 ‖f ξ‖ ≤ ((Int.ceil (Real.logb 2 ‖f ξ‖) - 1 + 1 : ℤ) : ℝ)
    push_cast; linarith [Int.le_ceil (Real.logb 2 ‖f ξ‖)]
  have hk₀_mem : ξ ∈ dyadicLevelSet f k₀ := by
    rw [Real.logb] at hlt hle
    refine ⟨hξ, ?_, ?_⟩
    · rw [← Real.rpow_intCast, Real.rpow_lt_iff_lt_log (by norm_num) hpos]
      exact (lt_div_iff₀ (Real.log_pos one_lt_two)).mp hlt
    · rw [← Real.rpow_intCast, ← Real.exp_log hpos,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      simpa [mul_comm] using (div_le_iff₀ (Real.log_pos one_lt_two)).mp hle
  refine ⟨k₀, hk₀_mem, fun k hk ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hkg
  · have h1 : k + 1 ≤ k₀ := by omega
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k₀ := zpow_le_zpow_right₀ one_le_two h1
    linarith [hk.2.2, hk₀_mem.2.1]
  · have h1 : k₀ + 1 ≤ k := by omega
    have hp : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two h1
    linarith [hk₀_mem.2.2, hk.2.1]

private lemma sum_dyadicLevelPiece_eq {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ unitCube) (S : Finset ℤ)
    [Decidable (∃ k ∈ S, ξ ∈ dyadicLevelSet f k)] :
    (∑ k ∈ S, ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ) =
      if ∃ k ∈ S, ξ ∈ dyadicLevelSet f k then f ξ else 0 := by
  classical
  by_cases hf : f ξ = 0
  · have hnot : ¬ ∃ k ∈ S, ξ ∈ dyadicLevelSet f k := by
      rintro ⟨k, _, hk⟩
      have := hk.2.1; simp [hf] at this
      linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [dyadicLevelPiece, hf]
  · obtain ⟨k₀, hk₀, huniq⟩ := exists_unique_mem_dyadicLevelSet hξ hf
    by_cases hk₀S : k₀ ∈ S
    · have hex : ∃ k ∈ S, ξ ∈ dyadicLevelSet f k := ⟨k₀, hk₀S, hk₀⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h, Finset.sum_eq_single k₀]
      · dsimp only [dyadicLevelPiece]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
        have hnz : ((2 : ℝ) ^ (k₀ + 1) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (2 : ℝ) ^ (k₀ + 1) ≠ 0)
        have hinv : ((2 : ℝ) ^ (-(k₀ + 1)) : ℂ) = ((2 : ℝ) ^ (k₀ + 1) : ℂ)⁻¹ := by
          norm_cast; exact zpow_neg (2 : ℝ) (k₀ + 1)
        rw [hinv, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
      · intro k _ hkne
        have hnot : ξ ∉ dyadicLevelSet f k := fun hk ↦ hkne (huniq k hk)
        dsimp only [dyadicLevelPiece]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
      · intro hnot; exact absurd hk₀S hnot
    · have hnot : ¬ ∃ k ∈ S, ξ ∈ dyadicLevelSet f k := by
        rintro ⟨k, hkS, hk⟩
        rw [huniq k hk] at hkS
        exact hk₀S hkS
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      refine Finset.sum_eq_zero fun k hkS ↦ ?_
      have hnotk : ξ ∉ dyadicLevelSet f k := fun hk ↦ hnot ⟨k, hkS, hk⟩
      dsimp only [dyadicLevelPiece]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotk, mul_zero]

private lemma holdsQuadRestriction_unitCube_of_restricted_strong_type_unitNorm
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {p₀ p p₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hbd₀ : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
      NullMeasurableSet Ω volume → Ω ⊆ unitCube →
      eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
        ENNReal.ofReal C₀ * (volume Ω) ^ (1 / p₀))
    (hbd₁ : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
      NullMeasurableSet Ω volume → Ω ⊆ unitCube →
      eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
        ENNReal.ofReal C₁ * (volume Ω) ^ (1 / p₁))
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hfm : Measurable f)
    (hfnorm : eLpNorm f (ENNReal.ofReal p) (volume.restrict unitCube) = 1) :
    eLpNorm (quadExtensionOp A B unitCube f) 4 volume ≤
      ENNReal.ofReal (8 * C₀ * (1 - (2 : ℝ) ^ (1 - p / p₀))⁻¹ +
        4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - (2 : ℝ) ^ (p / p₁ - 1))⁻¹) := by
  classical
  have hp₀_pos : 0 < p₀ := by linarith
  have hp_pos : 0 < p := by linarith
  have hp₁_pos : 0 < p₁ := by linarith
  have hmem_p : MemLp f (ENNReal.ofReal p) (volume.restrict unitCube) := by
    rw [memLp_iff, hfnorm]; exact ENNReal.one_lt_top
  have hf_int : IntegrableOn f unitCube volume := by
    have : IsFiniteMeasure (volume.restrict unitCube) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
    exact hmem_p.integrable (by simpa using ENNReal.ofReal_le_ofReal (hp₀.trans hp₀p.le))
  have hlint : ∫⁻ ξ in unitCube, ‖f ξ‖ₑ ^ p ∂volume = 1 := by
    have h1 := hfnorm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
      ENNReal.ofReal_ne_top hfm.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le] at h1
    have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ p) h1
    change ((∫⁻ ξ in unitCube, ‖f ξ‖ₑ ^ p) ^ (1 / p)) ^ p = (1 : ℝ≥0∞) ^ p at hpow
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
  have hE_meas (k : ℤ) : MeasurableSet (dyadicLevelSet f k) :=
    measurableSet_unitCube.inter
      ((measurableSet_lt measurable_const hfm.norm).inter
        (measurableSet_le hfm.norm measurable_const))
  have hE_sub (k : ℤ) : dyadicLevelSet f k ⊆ unitCube := fun _ hξ ↦ hξ.1
  have hE_vol (k : ℤ) :
      volume (dyadicLevelSet f k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-p * (k : ℝ))) := by
    have hmul : ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * volume (dyadicLevelSet f k) ≤ 1 := by
      rw [← setLIntegral_const, ← hlint]
      refine (setLIntegral_mono' (hE_meas k) fun ξ hξ ↦ ?_).trans
        (lintegral_mono_set (hE_sub k))
      have h1 : ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ‖f ξ‖ₑ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hξ.2.1.le
      calc ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ)))
          = (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ p := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
              ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) p]
        _ ≤ ‖f ξ‖ₑ ^ p := ENNReal.rpow_le_rpow h1 hp_pos.le
    calc volume (dyadicLevelSet f k)
        = ENNReal.ofReal ((2 : ℝ) ^ (-p * (k : ℝ))) *
            (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * volume (dyadicLevelSet f k)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
          have : -p * (k : ℝ) + p * (k : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-p * (k : ℝ))) * 1 := mul_le_mul' le_rfl hmul
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-p * (k : ℝ))) := mul_one _
  have hg_meas (k : ℤ) : Measurable (dyadicLevelPiece f k) := by
    change Measurable
      (fun ξ ↦ if ξ ∈ dyadicLevelSet f k then ((2 : ℝ) ^ (-(k + 1)) : ℂ) * f ξ else 0)
    exact Measurable.ite (hE_meas k) (measurable_const.mul hfm) measurable_const
  have hg_supp (k : ℤ) : ∀ ξ ∉ dyadicLevelSet f k, dyadicLevelPiece f k ξ = 0 := by
    intro ξ hξ
    change (if ξ ∈ dyadicLevelSet f k then ((2 : ℝ) ^ (-(k + 1)) : ℂ) * f ξ else 0) = 0
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hξ
  have hg_norm_le (k : ℤ) : ∀ ξ ∈ dyadicLevelSet f k, ‖dyadicLevelPiece f k ξ‖ ≤ 1 := by
    intro ξ hξ
    have hval : dyadicLevelPiece f k ξ = ((2 : ℝ) ^ (-(k + 1)) : ℂ) * f ξ := by
      change (if ξ ∈ dyadicLevelSet f k then ((2 : ℝ) ^ (-(k + 1)) : ℂ) * f ξ else 0) = _
      exact ite_eq_left_iff.mpr fun h ↦ absurd hξ h
    rw [hval, norm_mul]
    have hc_norm : ‖((2 : ℝ) ^ (-(k + 1)) : ℂ)‖ = (2 : ℝ) ^ (-(k + 1)) := by
      rw [norm_zpow]; norm_num
    rw [hc_norm]
    calc (2 : ℝ) ^ (-(k + 1)) * ‖f ξ‖
        ≤ (2 : ℝ) ^ (-(k + 1)) * (2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hξ.2.2 (by positivity)
      _ = 1 := by rw [← zpow_add₀ two_ne_zero]; simp
  have hg_bd {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
      (hbd : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
        NullMeasurableSet Ω volume → Ω ⊆ unitCube →
        eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
          ENNReal.ofReal C * (volume Ω) ^ (1 / r))
      (k : ℤ) :
      eLpNorm (quadExtensionOp A B unitCube (dyadicLevelPiece f k)) 4 volume ≤
        ENNReal.ofReal (4 * C) * (volume (dyadicLevelSet f k)) ^ (1 / r) :=
    eLpNorm_quadExtensionOp_bounded_le_of_indicator hr hC hbd (hE_meas k) (hE_sub k)
      (hg_meas k) (hg_supp k) (hg_norm_le k)
  let S (N : ℕ) (x : EuclideanSpace ℝ (Fin 5)) : ℂ :=
    ∑ k ∈ Finset.Icc (-N : ℤ) N, ((2 : ℝ) ^ (k + 1) : ℂ) *
      quadExtensionOp A B unitCube (dyadicLevelPiece f k) x
  have hg_int (k : ℤ) : IntegrableOn (dyadicLevelPiece f k) unitCube volume := by
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      (hg_meas k).aestronglyMeasurable.restrict (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ dyadicLevelSet f k
    · exact hg_norm_le k ξ hξ
    · simp [hg_supp k ξ hξ]
  have hsum_int_and_op (s : Finset ℤ) (x : EuclideanSpace ℝ (Fin 5)) :
      IntegrableOn (fun ξ ↦ ∑ k ∈ s,
        ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ) unitCube volume ∧
      quadExtensionOp A B unitCube (fun ξ ↦ ∑ k ∈ s,
        ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ) x =
        ∑ k ∈ s, ((2 : ℝ) ^ (k + 1) : ℂ) *
          quadExtensionOp A B unitCube (dyadicLevelPiece f k) x := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      simp only [Finset.sum_empty]; exact quadExtensionOp_zero A B unitCube x
    | @insert a s ha ih =>
      have hfun_eq : (fun ξ ↦ ∑ k ∈ insert a s,
          ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ) =
          (fun ξ ↦ ((2 : ℝ) ^ (a + 1) : ℂ) * dyadicLevelPiece f a ξ) +
          (fun ξ ↦ ∑ k ∈ s, ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ) := by
        ext ξ; simp [Finset.sum_insert ha]
      refine ⟨?_, ?_⟩
      · rw [hfun_eq]; exact ((hg_int a).const_mul _).add ih.1
      · rw [hfun_eq, quadExtensionOp_add A B unitCube ((hg_int a).const_mul _) ih.1,
          quadExtensionOp_const_mul, ih.2, Finset.sum_insert ha]
  have htends (x : EuclideanSpace ℝ (Fin 5)) :
      Filter.Tendsto (fun N ↦ S N x) Filter.atTop
        (nhds (quadExtensionOp A B unitCube f x)) := by
    let φ (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
      Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ))
    let F_N (N : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
      φ ξ * ∑ k ∈ Finset.Icc (-N : ℤ) N, ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ
    have hS_eq (N : ℕ) : S N x = ∫ ξ in unitCube, F_N N ξ := by
      dsimp only [S]
      rw [← (hsum_int_and_op (Finset.Icc (-N : ℤ) N) x).2, quadExtensionOp_def]
    simp_rw [hS_eq]
    rw [quadExtensionOp_def]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖f ξ‖) (fun N ↦ ?_) hf_int.norm
      (fun N ↦ ?_) ?_
    · have hmeas : Measurable (F_N N) :=
        ((Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (continuous_const.inner (continuous_quadSurfaceMap A B)).measurable))).mul
          (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hg_meas k)))
      exact hmeas.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_unitCube] with ξ hξ
      simp only [F_N, norm_mul, φ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        sum_dyadicLevelPiece_eq hξ]
      split_ifs <;> simp
    · filter_upwards [ae_restrict_mem measurableSet_unitCube] with ξ hξ
      have hconv : Filter.Tendsto (fun N : ℕ ↦
          ∑ k ∈ Finset.Icc (-N : ℤ) N, ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ)
          Filter.atTop (nhds (f ξ)) := by
        by_cases hf0 : f ξ = 0
        · have hzero (N : ℕ) : (∑ k ∈ Finset.Icc (-N : ℤ) N,
              ((2 : ℝ) ^ (k + 1) : ℂ) * dyadicLevelPiece f k ξ) = 0 := by
            rw [sum_dyadicLevelPiece_eq hξ]; split_ifs <;> simp [hf0]
          simp_rw [hzero, hf0]; exact tendsto_const_nhds
        · obtain ⟨k₀, hk₀, _⟩ := exists_unique_mem_dyadicLevelSet hξ hf0
          refine tendsto_atTop_of_eventually_const (i₀ := k₀.natAbs) fun N hN ↦ ?_
          rw [sum_dyadicLevelPiece_eq hξ]
          have hex : ∃ k ∈ Finset.Icc (-N : ℤ) N, ξ ∈ dyadicLevelSet f k := by
            refine ⟨k₀, Finset.mem_Icc.2 ⟨?_, ?_⟩, hk₀⟩
            · rcases le_total 0 k₀ with hk0 | hk0 <;> omega
            · rcases le_total 0 k₀ with hk0 | hk0 <;> omega
          exact ite_eq_left_iff.mpr fun h ↦ absurd hex h
      simpa [F_N, φ] using tendsto_const_nhds.mul hconv
  let r₀ : ℝ := (2 : ℝ) ^ (1 - p / p₀)
  let r₁ : ℝ := (2 : ℝ) ^ (p / p₁ - 1)
  have h1r₀ : 0 < 1 - r₀ := by
    have hgt1 : 1 < p / p₀ := (one_lt_div hp₀_pos).2 hp₀p
    have hexp : 1 - p / p₀ < 0 := sub_lt_zero.2 hgt1
    have hrlt : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp
    dsimp only [r₀] at hrlt ⊢; linarith
  have h1r₁ : 0 < 1 - r₁ := by
    have hlt1 : p / p₁ < 1 := (div_lt_one hp₁_pos).2 hpp₁
    have hexp : p / p₁ - 1 < 0 := sub_lt_zero.2 hlt1
    have hrlt : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp
    dsimp only [r₁] at hrlt ⊢; linarith
  have hr₀0 : 0 ≤ r₀ := by positivity
  have hr₀1 : r₀ < 1 := by linarith
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hr₁1 : r₁ < 1 := by linarith
  have hpiece_norm {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
      (hbd : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
        NullMeasurableSet Ω volume → Ω ⊆ unitCube →
        eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
          ENNReal.ofReal C * (volume Ω) ^ (1 / r))
      (k : ℤ) :
      eLpNorm (fun x ↦ ((2 : ℝ) ^ (k + 1) : ℂ) *
        quadExtensionOp A B unitCube (dyadicLevelPiece f k) x) 4 volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * (4 * C) * ((2 : ℝ) ^ (-p * (k : ℝ))) ^ (1 / r)) := by
    have hsmul : (fun x ↦ ((2 : ℝ) ^ (k + 1) : ℂ) *
        quadExtensionOp A B unitCube (dyadicLevelPiece f k) x) =
        ((2 : ℝ) ^ (k + 1)) • quadExtensionOp A B unitCube (dyadicLevelPiece f k) := by
      ext x; simp [Complex.real_smul]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity)]
    calc ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
          eLpNorm (quadExtensionOp A B unitCube (dyadicLevelPiece f k)) 4 volume
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            (ENNReal.ofReal (4 * C) * (volume (dyadicLevelSet f k)) ^ (1 / r)) :=
          mul_le_mul' le_rfl (hg_bd hr hC hbd k)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            (ENNReal.ofReal (4 * C) * (ENNReal.ofReal ((2 : ℝ) ^ (-p * (k : ℝ)))) ^ (1 / r)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hE_vol k) (by positivity)))
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hS_bound (N : ℕ) : eLpNorm (S N) 4 volume ≤
      ENNReal.ofReal (8 * C₀ * (1 - r₀)⁻¹ + 4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - r₁)⁻¹) := by
    have hsplit_sum : Finset.Icc (-N : ℤ) N =
        Finset.Ico (-N : ℤ) 0 ∪ Finset.Icc (0 : ℤ) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_sum : Disjoint (Finset.Ico (-N : ℤ) 0) (Finset.Icc (0 : ℤ) N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk1 hk2; omega
    have hnonneg_sum : ∑ k ∈ Finset.Icc (0 : ℤ) N,
        eLpNorm (fun x ↦ ((2 : ℝ) ^ (k + 1) : ℂ) *
          quadExtensionOp A B unitCube (dyadicLevelPiece f k) x) 4 volume ≤
        ENNReal.ofReal (8 * C₀ * (1 - r₀)⁻¹) := by
      calc ∑ k ∈ Finset.Icc (0 : ℤ) N, _
          ≤ ∑ k ∈ Finset.Icc (0 : ℤ) N,
              ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * (4 * C₀) *
                ((2 : ℝ) ^ (-p * (k : ℝ))) ^ (1 / p₀)) :=
            Finset.sum_le_sum fun k _ ↦ hpiece_norm hp₀_pos hC₀ hbd₀ k
        _ = ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), (8 * C₀) * r₀ ^ n) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
            have hbij : ∑ k ∈ Finset.Icc (0 : ℤ) N,
                ((2 : ℝ) ^ (k + 1) * (4 * C₀) * ((2 : ℝ) ^ (-p * (k : ℝ))) ^ (1 / p₀)) =
                ∑ n ∈ Finset.range (N + 1), (8 * C₀) * r₀ ^ n := by
              refine Finset.sum_bij (fun k _ ↦ Int.toNat k)
                (fun k hk ↦ by
                  have hk' := Finset.mem_Icc.mp hk
                  exact Finset.mem_range.mpr (by omega))
                (fun k₁ hk₁ k₂ hk₂ h ↦ by
                  have h1 := Finset.mem_Icc.mp hk₁
                  have h2 := Finset.mem_Icc.mp hk₂
                  omega)
                (fun n hn ↦ by
                  have hn' := Finset.mem_range.mp hn
                  exact ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast n⟩)
                (fun k hk ↦ by
                  have hk' := Finset.mem_Icc.mp hk
                  let n : ℕ := Int.toNat k
                  have hk_eq : (n : ℤ) = k := Int.toNat_of_nonneg hk'.1
                  have hk_real : (k : ℝ) = (n : ℝ) := by exact_mod_cast hk_eq.symm
                  rw [← Real.rpow_mul (by norm_num)]
                  have hpow_z : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ (n : ℝ) := by
                    rw [← hk_eq, add_comm, zpow_add₀ two_ne_zero, zpow_one, zpow_natCast,
                      Real.rpow_natCast]
                  have hr_pow : r₀ ^ n = (2 : ℝ) ^ ((1 - p / p₀) * (n : ℝ)) := by
                    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  rw [hk_real, hpow_z, hr_pow]
                  calc 2 * (2 : ℝ) ^ (n : ℝ) * (4 * C₀) *
                        (2 : ℝ) ^ (-p * (n : ℝ) * (1 / p₀))
                      = (8 * C₀) * ((2 : ℝ) ^ (n : ℝ) *
                          (2 : ℝ) ^ (-p * (n : ℝ) * (1 / p₀))) := by ring
                    _ = (8 * C₀) * (2 : ℝ) ^ ((1 - p / p₀) * (n : ℝ)) := by
                        rw [← Real.rpow_add (by norm_num)]; congr 2; ring)
            exact congrArg ENNReal.ofReal hbij
        _ ≤ ENNReal.ofReal (8 * C₀ * (1 - r₀)⁻¹) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ((summable_geometric_of_lt_one hr₀0 hr₀1).sum_le_tsum
              (Finset.range (N + 1)) (fun _ _ ↦ pow_nonneg hr₀0 _)).trans_eq
              (tsum_geometric_of_lt_one hr₀0 hr₀1)
    have hneg_sum : ∑ k ∈ Finset.Ico (-N : ℤ) 0,
        eLpNorm (fun x ↦ ((2 : ℝ) ^ (k + 1) : ℂ) *
          quadExtensionOp A B unitCube (dyadicLevelPiece f k) x) 4 volume ≤
        ENNReal.ofReal (4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - r₁)⁻¹) := by
      calc ∑ k ∈ Finset.Ico (-N : ℤ) 0, _
          ≤ ∑ k ∈ Finset.Ico (-N : ℤ) 0,
              ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * (4 * C₁) *
                ((2 : ℝ) ^ (-p * (k : ℝ))) ^ (1 / p₁)) :=
            Finset.sum_le_sum fun k _ ↦ hpiece_norm hp₁_pos hC₁ hbd₁ k
        _ = ENNReal.ofReal (∑ n ∈ Finset.range N, (4 * C₁ * (2 : ℝ) ^ (p / p₁)) * r₁ ^ n) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
            have hbij : ∑ k ∈ Finset.Ico (-N : ℤ) 0,
                ((2 : ℝ) ^ (k + 1) * (4 * C₁) * ((2 : ℝ) ^ (-p * (k : ℝ))) ^ (1 / p₁)) =
                ∑ n ∈ Finset.range N, (4 * C₁ * (2 : ℝ) ^ (p / p₁)) * r₁ ^ n := by
              refine Finset.sum_bij (fun k _ ↦ Int.toNat (-k - 1))
                (fun k hk ↦ by
                  have hk' := Finset.mem_Ico.mp hk
                  exact Finset.mem_range.mpr (by omega))
                (fun k₁ hk₁ k₂ hk₂ h ↦ by
                  have h1 := Finset.mem_Ico.mp hk₁
                  have h2 := Finset.mem_Ico.mp hk₂
                  omega)
                (fun n hn ↦ by
                  have hn' := Finset.mem_range.mp hn
                  refine ⟨-(n : ℤ) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
                  have harg : -(-(n : ℤ) - 1) - 1 = (n : ℤ) := by ring
                  rw [harg, Int.toNat_natCast])
                (fun k hk ↦ by
                  have hk' := Finset.mem_Ico.mp hk
                  let n : ℕ := Int.toNat (-k - 1)
                  have hk_eq : k = -(n : ℤ) - 1 := by dsimp [n]; omega
                  have hk_real : (k : ℝ) = -(n : ℝ) - 1 := by exact_mod_cast hk_eq
                  have hk1_eq : (k + 1 : ℤ) = -(n : ℤ) := by omega
                  have hpow_z : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-(n : ℝ)) := by
                    rw [hk1_eq, zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num),
                      Real.rpow_natCast]
                  have hr_pow : r₁ ^ n = (2 : ℝ) ^ ((p / p₁ - 1) * (n : ℝ)) := by
                    dsimp [r₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  rw [hk_real, hpow_z, hr_pow, ← Real.rpow_mul (by norm_num)]
                  calc (2 : ℝ) ^ (-(n : ℝ)) * (4 * C₁) *
                        (2 : ℝ) ^ (-p * (-(n : ℝ) - 1) * (1 / p₁))
                      = (4 * C₁) * ((2 : ℝ) ^ (-(n : ℝ)) *
                          (2 : ℝ) ^ (-p * (-(n : ℝ) - 1) * (1 / p₁))) := by ring
                    _ = (4 * C₁) * (2 : ℝ) ^ (p / p₁ + (p / p₁ - 1) * (n : ℝ)) := by
                        rw [← Real.rpow_add (by norm_num)]; congr 2; ring
                    _ = (4 * C₁ * (2 : ℝ) ^ (p / p₁)) * (2 : ℝ) ^ ((p / p₁ - 1) * (n : ℝ)) := by
                        rw [Real.rpow_add (by norm_num)]; ring)
            exact congrArg ENNReal.ofReal hbij
        _ ≤ ENNReal.ofReal (4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - r₁)⁻¹) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ((summable_geometric_of_lt_one hr₁0 hr₁1).sum_le_tsum
              (Finset.range N) (fun _ _ ↦ pow_nonneg hr₁0 _)).trans_eq
              (tsum_geometric_of_lt_one hr₁0 hr₁1)
    have hS_fun : S N = ∑ k ∈ Finset.Icc (-N : ℤ) N, fun x ↦ ((2 : ℝ) ^ (k + 1) : ℂ) *
        quadExtensionOp A B unitCube (dyadicLevelPiece f k) x := by
      ext x; simp [S]
    calc eLpNorm (S N) 4 volume
        ≤ ∑ k ∈ Finset.Icc (-N : ℤ) N, eLpNorm (fun x ↦ ((2 : ℝ) ^ (k + 1) : ℂ) *
            quadExtensionOp A B unitCube (dyadicLevelPiece f k) x) 4 volume := by
          rw [hS_fun]; exact eLpNorm_sum_le (p := 4) (by norm_num)
      _ = (∑ k ∈ Finset.Ico (-N : ℤ) 0, _) + (∑ k ∈ Finset.Icc (0 : ℤ) N, _) := by
          rw [hsplit_sum, Finset.sum_union hdisj_sum]
      _ ≤ ENNReal.ofReal (4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - r₁)⁻¹) +
            ENNReal.ofReal (8 * C₀ * (1 - r₀)⁻¹) :=
          add_le_add hneg_sum hnonneg_sum
      _ = ENNReal.ofReal (8 * C₀ * (1 - r₀)⁻¹ +
            4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - r₁)⁻¹) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  have hS_meas (N : ℕ) : AEStronglyMeasurable (S N) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((continuous_quadExtensionOp A B unitCube (hg_int k)).aestronglyMeasurable.const_mul _)
  calc eLpNorm (quadExtensionOp A B unitCube f) 4 volume
      ≤ Filter.liminf (fun N ↦ eLpNorm (S N) 4 volume) Filter.atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hS_meas _
          (continuous_quadExtensionOp A B unitCube hf_int).aestronglyMeasurable
          (ae_of_all _ htends)
    _ ≤ Filter.liminf (fun _ : ℕ ↦
          ENNReal.ofReal (8 * C₀ * (1 - r₀)⁻¹ +
            4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - r₁)⁻¹)) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hS_bound)
          (by isBoundedDefault) (by isBoundedDefault)
    _ = ENNReal.ofReal (8 * C₀ * (1 - r₀)⁻¹ +
          4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - r₁)⁻¹) := Filter.liminf_const _

/-- **Dyadic Marcinkiewicz interpolation on `[0, 1]³`**: restricted strong-type `(p₀, 4)` and
`(p₁, 4)` bounds on indicator functions `Ω.indicator 1` (`Ω ⊆ [0, 1]³`) with `1 ≤ p₀ < p < p₁`
imply the strong-type estimate `HoldsQuadRestriction A B unitCube (ENNReal.ofReal p) 4`. -/
theorem holdsQuadRestriction_unitCube_of_restricted_strong_type
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {p₀ p p₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hbd₀ : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
      NullMeasurableSet Ω volume → Ω ⊆ unitCube →
      eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
        ENNReal.ofReal C₀ * (volume Ω) ^ (1 / p₀))
    (hbd₁ : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))},
      NullMeasurableSet Ω volume → Ω ⊆ unitCube →
      eLpNorm (quadExtensionOp A B unitCube (Ω.indicator (fun _ ↦ (1 : ℂ)))) 4 volume ≤
        ENNReal.ofReal C₁ * (volume Ω) ^ (1 / p₁)) :
    HoldsQuadRestriction A B unitCube (ENNReal.ofReal p) 4 := by
  have hp₀_pos : 0 < p₀ := by linarith
  have hp_pos : 0 < p := by linarith
  have hp₁_pos : 0 < p₁ := by linarith
  have h1r₀ : 0 < 1 - (2 : ℝ) ^ (1 - p / p₀) := by
    have hgt1 : 1 < p / p₀ := (one_lt_div hp₀_pos).2 hp₀p
    have hexp : 1 - p / p₀ < 0 := sub_lt_zero.2 hgt1
    have hrlt : (2 : ℝ) ^ (1 - p / p₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp
    linarith
  have h1r₁ : 0 < 1 - (2 : ℝ) ^ (p / p₁ - 1) := by
    have hlt1 : p / p₁ < 1 := (div_lt_one hp₁_pos).2 hpp₁
    have hexp : p / p₁ - 1 < 0 := sub_lt_zero.2 hlt1
    have hrlt : (2 : ℝ) ^ (p / p₁ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp
    linarith
  let C : ℝ := 8 * C₀ * (1 - (2 : ℝ) ^ (1 - p / p₀))⁻¹ +
    4 * C₁ * (2 : ℝ) ^ (p / p₁) * (1 - (2 : ℝ) ^ (p / p₁ - 1))⁻¹
  have hC_pos : 0 < C := by positivity
  refine (holdsQuadRestriction_def A B unitCube (ENNReal.ofReal p) 4).mpr ⟨C, hC_pos, fun f hf ↦ ?_⟩
  let f₀ : EuclideanSpace ℝ (Fin 3) → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀m : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : f =ᵐ[volume.restrict unitCube] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hop_ae : quadExtensionOp A B unitCube f = quadExtensionOp A B unitCube f₀ :=
    funext fun x ↦ quadExtensionOp_congr_ae A B unitCube hae x
  have hnorm_ae : eLpNorm f (ENNReal.ofReal p) (volume.restrict unitCube) =
      eLpNorm f₀ (ENNReal.ofReal p) (volume.restrict unitCube) :=
    eLpNorm_congr_ae hae
  rw [hop_ae, hnorm_ae]
  set N : ℝ≥0∞ := eLpNorm f₀ (ENNReal.ofReal p) (volume.restrict unitCube)
  by_cases hN0 : N = 0
  · rw [hN0, mul_zero]
    have hf₀_zero : f₀ =ᵐ[volume.restrict unitCube] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp_pos).ne').1 hN0
    have hop0 : quadExtensionOp A B unitCube f₀ = 0 :=
      funext fun x ↦ (quadExtensionOp_congr_ae A B unitCube hf₀_zero x).trans
        (quadExtensionOp_zero A B unitCube x)
    rw [hop0, eLpNorm_zero]
  · have hNtop : N ≠ ⊤ := by
      have : MemLp f₀ (ENNReal.ofReal p) (volume.restrict unitCube) := hf.ae_eq hae
      exact this.eLpNorm_lt_top.ne
    let M : ℝ := N.toReal
    have hM_pos : 0 < M := ENNReal.toReal_pos hN0 hNtop
    have hN_eq : N = ENNReal.ofReal M := (ENNReal.ofReal_toReal hNtop).symm
    let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦ (M⁻¹ : ℂ) * f₀ ξ
    have hgm : Measurable g := measurable_const.mul hf₀m
    have hgnorm : eLpNorm g (ENNReal.ofReal p) (volume.restrict unitCube) = 1 := by
      have hg_smul : g = M⁻¹ • f₀ := funext fun ξ ↦ by simp [g, Complex.real_smul]
      rw [hg_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (inv_pos.2 hM_pos)]
      change ENNReal.ofReal M⁻¹ * N = 1
      rw [hN_eq, ← ENNReal.ofReal_mul (inv_nonneg.2 hM_pos.le), inv_mul_cancel₀ hM_pos.ne',
        ENNReal.ofReal_one]
    have hf₀_eq : f₀ = fun ξ ↦ (M : ℂ) * g ξ := by
      ext ξ
      have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      simp [g, ← mul_assoc, mul_inv_cancel₀ hM_ne]
    have hop_scale : eLpNorm (quadExtensionOp A B unitCube f₀) 4 volume =
        ENNReal.ofReal M * eLpNorm (quadExtensionOp A B unitCube g) 4 volume := by
      have h1 : quadExtensionOp A B unitCube f₀ = M • quadExtensionOp A B unitCube g := by
        ext x; conv_lhs => rw [hf₀_eq]
        rw [quadExtensionOp_const_mul]; simp [Complex.real_smul]
      rw [h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hM_pos]
    rw [hop_scale, hN_eq, mul_comm (ENNReal.ofReal C) (ENNReal.ofReal M)]
    exact mul_le_mul' le_rfl
      (holdsQuadRestriction_unitCube_of_restricted_strong_type_unitNorm
        hp₀ hp₀p hpp₁ hC₀ hC₁ hbd₀ hbd₁ hgm hgnorm)

end DyadicInterpolation

section FullLinearEstimate

/-- **Full bilinear-to-linear restriction theorem**: a dyadic bilinear `L²` restriction bound on
`[0, 1]³` with exponent `α (j + k + ℓ)` (`0 < α < 1 / 2`) implies `HoldsQuadRestriction A B K
(ENNReal.ofReal p) 4` for all `p > 2 / (1 - α)` and every compact `K ⊂ ℝ³`. -/
theorem holdsQuadRestriction_of_bilinear_dyadic
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C_bi : ℝ} (hC_bi : 0 < C_bi)
    (hbi : ∀ (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)),
      WhitneyPair3D j k ℓ m n →
      ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ},
        MemLp f 2 volume → MemLp g 2 volume →
        Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2 →
        Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2 →
        eLpNorm (fun x ↦ quadExtensionOp A B unitCube f x *
          quadExtensionOp A B unitCube g x) 2 volume ≤
          ENNReal.ofReal (C_bi * (2 : ℝ) ^ (α * ((j + k + ℓ : ℕ) : ℝ))) *
            eLpNorm f 2 volume * eLpNorm g 2 volume)
    {p : ℝ} (hp : 2 / (1 - α) < p)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    HoldsQuadRestriction A B K (ENNReal.ofReal p) 4 := by
  have h1α : 0 < 1 - α := by linarith
  have hcrit_gt2 : 2 < 2 / (1 - α) := by rw [lt_div_iff₀ h1α]; linarith
  have hcrit_lt4 : 2 / (1 - α) < 4 := by rw [div_lt_iff₀ h1α]; linarith
  have hsub4 {r : ℝ} (hr_lo : 2 / (1 - α) < r) (hr_hi : r < 4) :
      HoldsQuadRestriction A B unitCube (ENNReal.ofReal r) 4 := by
    let r₀ : ℝ := (2 / (1 - α) + r) / 2
    let r₁ : ℝ := (r + 4) / 2
    have hr₀_lo : 2 / (1 - α) < r₀ := by change 2 / (1 - α) < (2 / (1 - α) + r) / 2; linarith
    have hr₀_hi : r₀ < r := by change (2 / (1 - α) + r) / 2 < r; linarith
    have hr₁_lo : r < r₁ := by change r < (r + 4) / 2; linarith
    have hr₁_hi : r₁ < 4 := by change (r + 4) / 2 < 4; linarith
    obtain ⟨C₀, hC₀, hbd₀⟩ :=
      holdsQuadRestriction_indicator_of_bilinear_dyadic hα0 hα1 hC_bi hbi hr₀_lo (by linarith)
    obtain ⟨C₁, hC₁, hbd₁⟩ :=
      holdsQuadRestriction_indicator_of_bilinear_dyadic hα0 hα1 hC_bi hbi (by linarith) hr₁_hi
    exact holdsQuadRestriction_unitCube_of_restricted_strong_type
      (by linarith) hr₀_hi hr₁_lo hC₀ hC₁ hbd₀ hbd₁
  have hcube : HoldsQuadRestriction A B unitCube (ENNReal.ofReal p) 4 := by
    by_cases hp4 : p < 4
    · exact hsub4 hp hp4
    · let r_star : ℝ := (2 / (1 - α) + 4) / 2
      have hrs_lo : 2 / (1 - α) < r_star := by
        change 2 / (1 - α) < (2 / (1 - α) + 4) / 2; linarith
      have hrs_hi : r_star < 4 := by
        change (2 / (1 - α) + 4) / 2 < 4; linarith
      obtain ⟨C, hC, hbd⟩ := (holdsQuadRestriction_def A B unitCube (ENNReal.ofReal r_star) 4).mp
        (hsub4 hrs_lo hrs_hi)
      have : IsProbabilityMeasure (volume.restrict unitCube) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
      have hle_exp : ENNReal.ofReal r_star ≤ ENNReal.ofReal p :=
        ENNReal.ofReal_le_ofReal (by linarith)
      refine (holdsQuadRestriction_def A B unitCube (ENNReal.ofReal p) 4).mpr ⟨C, hC, fun f hf ↦ ?_⟩
      exact (hbd f (hf.mono_exponent hle_exp)).trans
        (mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_of_exponent_le hle_exp))
  exact holdsQuadRestriction_of_unitCube hcube K hK

/-- **Theorem `\ref{linearCM}`**: for every symmetric pair `(A, B)` of `3 × 3` real matrices
satisfying the Christ–Mockenhaupt `(CM)` condition and every `p > 12 / 5`, the adjoint
restriction estimate `R_S^*(p → 4)` holds on every compact subset `K ⊂ ℝ³`. -/
theorem linearCM {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hCM : SatisfiesCM A B)
    {p : ℝ} (hp : 12 / 5 < p)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    HoldsQuadRestriction A B K (ENNReal.ofReal p) 4 := by
  obtain ⟨C_bi, hC_bi, hbi⟩ := bilinearCM
  have hp' : 2 / (1 - (1 / 6 : ℝ)) < p := by norm_num; exact hp
  rcases classification hA hB (satisfiesCM_isIrreducibleQuadPair hCM) hCM with
    ⟨s₁, hs₁, s₂, hs₂, heq⟩ | heq
  · have hnorm : ∀ K' : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K' →
        HoldsQuadRestriction (cmDiagMatA s₁) (cmDiagMatB s₂) K' (ENNReal.ofReal p) 4 := by
      intro K' hK'
      refine holdsQuadRestriction_of_bilinear_dyadic (α := 1 / 6) (by norm_num) (by norm_num)
        hC_bi (fun j k ℓ m n hmn f g hf hg hfs hgs ↦ ?_) hp' hK'
      convert hbi (cmDiagMatA s₁) (cmDiagMatB s₂)
        (Or.inl ⟨s₁, hs₁, s₂, hs₂, rfl, rfl⟩) j k ℓ m n hmn hf hg hfs hgs using 2; ring
    exact holdsQuadRestriction_forall_compact_of_areEquivQuadPairs
      (areEquivQuadPairs_symm heq) hnorm K hK
  · have hnorm : ∀ K' : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K' →
        HoldsQuadRestriction cmCrossMatA cmCrossMatB K' (ENNReal.ofReal p) 4 := by
      intro K' hK'
      refine holdsQuadRestriction_of_bilinear_dyadic (α := 1 / 6) (by norm_num) (by norm_num)
        hC_bi (fun j k ℓ m n hmn f g hf hg hfs hgs ↦ ?_) hp' hK'
      convert hbi cmCrossMatA cmCrossMatB (Or.inr ⟨rfl, rfl⟩) j k ℓ m n hmn hf hg hfs hgs using 2
      ring
    exact holdsQuadRestriction_forall_compact_of_areEquivQuadPairs
      (areEquivQuadPairs_symm heq) hnorm K hK

/-- **Theorem `\ref{linearDR1}`, part 1**: if `(A, B)` is equivalent to the `(D) + (R₁)` cubic
normal form `(ξ₁ ξ₂, ξ₁ ξ₃ + ξ₂²)`, then `R_S^*(p → 4)` holds for every `p > 3` and every
compact `K ⊂ ℝ³`. -/
theorem linearDR1_part1 {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (heq : AreEquivQuadPairs A B dr1CubicMatA dr1CubicMatB)
    {p : ℝ} (hp : 3 < p)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    HoldsQuadRestriction A B K (ENNReal.ofReal p) 4 := by
  obtain ⟨C_bi, hC_bi, hbi⟩ := bilinearDR1_part2
  have hp' : 2 / (1 - (1 / 3 : ℝ)) < p := by norm_num; exact hp
  have hnorm : ∀ K' : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K' →
      HoldsQuadRestriction dr1CubicMatA dr1CubicMatB K' (ENNReal.ofReal p) 4 := by
    intro K' hK'
    refine holdsQuadRestriction_of_bilinear_dyadic (α := 1 / 3) (by norm_num) (by norm_num)
      hC_bi (fun j k ℓ m n hmn f g hf hg hfs hgs ↦ ?_) hp' hK'
    convert hbi j k ℓ m n hmn hf hg hfs hgs using 2; ring
  exact holdsQuadRestriction_forall_compact_of_areEquivQuadPairs
    (areEquivQuadPairs_symm heq) hnorm K hK

/-- **Theorem `\ref{linearDR1}`, part 2**: if `(A, B)` is equivalent to the `(D) + (R₁)` diagonal
normal form `(ξ₁ ξ₂, ξ₁² ± ξ₃²)`, then `R_S^*(p → 4)` holds for every `p > 8 / 3` and every
compact `K ⊂ ℝ³`. -/
theorem linearDR1_part2 {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (heq : ∃ s ∈ ({-1, 1} : Set ℝ), AreEquivQuadPairs A B dr1DiagMatA (dr1DiagMatB s))
    {p : ℝ} (hp : 8 / 3 < p)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    HoldsQuadRestriction A B K (ENNReal.ofReal p) 4 := by
  obtain ⟨s, hs, heqs⟩ := heq
  obtain ⟨C_bi, hC_bi, hbi⟩ := bilinearDR1_part1 hs
  have hp' : 2 / (1 - (1 / 4 : ℝ)) < p := by norm_num; exact hp
  have hnorm : ∀ K' : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K' →
      HoldsQuadRestriction dr1DiagMatA (dr1DiagMatB s) K' (ENNReal.ofReal p) 4 := by
    intro K' hK'
    refine holdsQuadRestriction_of_bilinear_dyadic (α := 1 / 4) (by norm_num) (by norm_num)
      hC_bi (fun j k ℓ m n hmn f g hf hg hfs hgs ↦ ?_) hp' hK'
    convert hbi j k ℓ m n hmn hf hg hfs hgs using 2; ring
  exact holdsQuadRestriction_forall_compact_of_areEquivQuadPairs
    (areEquivQuadPairs_symm heqs) hnorm K hK

/-- **Theorem `\ref{linearDR1}`**: sharp `L^4` adjoint restriction estimates for the two
equivalence classes of `(D) + (R₁)` quadratic surfaces in `ℝ⁵`: `p > 3` for the cubic normal
form `(ξ₁ ξ₂, ξ₁ ξ₃ + ξ₂²)` and `p > 8 / 3` for the diagonal normal form
`(ξ₁ ξ₂, ξ₁² ± ξ₃²)`. -/
theorem linearDR1 (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (AreEquivQuadPairs A B dr1CubicMatA dr1CubicMatB →
      ∀ {p : ℝ}, 3 < p → ∀ {K : Set (EuclideanSpace ℝ (Fin 3))}, IsCompact K →
        HoldsQuadRestriction A B K (ENNReal.ofReal p) 4) ∧
    ((∃ s ∈ ({-1, 1} : Set ℝ), AreEquivQuadPairs A B dr1DiagMatA (dr1DiagMatB s)) →
      ∀ {p : ℝ}, 8 / 3 < p → ∀ {K : Set (EuclideanSpace ℝ (Fin 3))}, IsCompact K →
        HoldsQuadRestriction A B K (ENNReal.ofReal p) 4) :=
  ⟨fun heq _ hp ↦ linearDR1_part1 heq hp, fun heq _ hp ↦ linearDR1_part2 heq hp⟩

end FullLinearEstimate

end

end Papers.arxiv_2607_16113
