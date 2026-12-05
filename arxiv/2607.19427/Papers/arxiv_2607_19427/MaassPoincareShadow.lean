module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19427.MaassPoincareSeries
public import Papers.arxiv_2607_19427.WeilVanishing

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Sqrt

/-!
# Asymptotics at $i\infty$ and Vanishing of the Harmonic Maass–Poincaré Shadow

Section 4 (Part 3a) of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM theta
lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), proved under standard Lean
axioms:

1. Principal-part asymptotics at $i\infty$ of $P_{-3/2, 8, 0}$
   (`isBoundedAtImInfty_maassPoincare0Vec_sub`) and $P_{-3/2, 4, 2}$
   (`isBoundedAtImInfty_maassPoincare2Vec_sub`).
2. Dual weight-$7/2$ slash operator (`weilSevenHalvesSlash`), shadow series (`shadowSeries`),
   holomorphy, $\mathrm{SL}_2(\mathbb{Z})$ transformation, and vanishing at $i\infty$.
3. Vanishing of the shadow series `shadowSeries 8 0 = 0` and `shadowSeries 4 2 = 0` via
   $S_{7/2}(\rho_2^*) = 0$ (`eq_zero_of_isDualWeilCuspFormSevenHalves`).

## Main declarations
- `isBoundedAtImInfty_maassPoincare0Vec_sub`, `isBoundedAtImInfty_maassPoincare2Vec_sub`:
  principal-part asymptotics of $P_{-3/2, 8, 0}$ and $P_{-3/2, 4, 2}$ at $i\infty$.
- `shadowSummand`, `shadowSeries`: weight-$7/2$ holomorphic shadow series of
  $P_{-3/2, m, \beta}$.
- `shadowSeries_zero_or_two`: vanishing of the shadows for $(m, \beta) \in \{(8, 0), (4, 2)\}$.

## Source correspondence
- `arXiv:2607.19427v1`: `\label{eq:principal-parts}`, `\label{eq:shadow-zero}`,
  `\label{prop:Pexplicit}`.

## Formalization notes
None.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset Real Set Topology UpperHalfPlane
open ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm

public noncomputable section

private lemma sqrt_mul_self_complex (w : ℂ) : Complex.sqrt w * Complex.sqrt w = w := by
  simpa [sq] using Complex.sq_sqrt w

private lemma denom_neg_one_uhp (τ : ℍ) : denom (-1 : SL(2, ℤ)) τ = -1 := by
  rw [ModularGroup.denom_apply]; simp

private abbrev TailRow : Type := {p : CoprimeBottomRow // p.1 ≠ (0, 1)}

private lemma tsum_coprimeBottomRow_split {f : CoprimeBottomRow → ℂ} (hf : Summable f) :
    ∑' p : CoprimeBottomRow, f p = f p0Base + ∑' p : TailRow, f p.1 := by
  have h1 := (hf.sum_add_tsum_subtype_compl ({p0Base} : Finset CoprimeBottomRow)).symm
  rw [Finset.sum_singleton] at h1
  let e : {x : CoprimeBottomRow // x ∉ ({p0Base} : Finset CoprimeBottomRow)} ≃ TailRow :=
    Equiv.subtypeEquivRight fun p ↦ by
      rw [Finset.mem_singleton, not_iff_not]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h⟩
  have h2 : ∑' x : {x : CoprimeBottomRow // x ∉ ({p0Base} : Finset CoprimeBottomRow)}, f x.1 =
      ∑' p : TailRow, f p.1 :=
    e.tsum_eq (fun p : TailRow ↦ f p.1)
  rwa [h2] at h1

private lemma tsum_nat_add_rpow_le {a A : ℝ} (ha : a < -1) (hA : 1 ≤ A) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + A) ^ a) ∧
      ∑' n : ℕ, ((n : ℝ) + A) ^ a ≤ (1 + (-(a + 1))⁻¹) * A ^ (a + 1) := by
  have hA0 : 0 < A := by linarith
  let f : ℝ → ℝ := fun t ↦ (t + A) ^ a
  have hanti : AntitoneOn f (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp ht₁]) (by linarith) (by linarith)
  have hint : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by linarith)
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t :=
    fun t ht ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) a
  have hsum := hanti.summable_of_integrableOn_Ioi_zero hint hnn
  have hle := hanti.tsum_le_integral hint hnn
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ (t + A) ^ (a + 1) / (a + 1))
      (f x) x := by
    intro x hx
    convert! (((hasDerivAt_id x).add_const A).rpow_const
      (Or.inl (by dsimp; linarith [Set.mem_Ici.mp hx]))).div_const (a + 1) using 1
    simp [show a + 1 ≠ 0 by linarith, f]
  have ht : Tendsto (fun t : ℝ ↦ (t + A) ^ (a + 1) / (a + 1)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ (t + A) ^ (-(-(a + 1))) / (a + 1)) atTop
        (𝓝 (0 / (a + 1))) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a + 1))).comp
        (tendsto_atTop_add_const_right atTop A tendsto_id)).div_const (a + 1)
    simpa [neg_neg, zero_div] using ht0
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), f t = (-(a + 1))⁻¹ * A ^ (a + 1) := by
    have hi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
    simp only [zero_sub, zero_add] at hi
    rw [hi, inv_neg, div_eq_inv_mul]; ring
  have hpow : A ^ a ≤ A ^ (a + 1) := Real.rpow_le_rpow_of_exponent_le hA (by linarith)
  refine ⟨hsum, hle.trans ?_⟩
  simp only [f, zero_add, hint_eq]
  nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ -(a + 1))]

private lemma tsum_tail_denom_rpow_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      Summable (fun p : TailRow ↦ ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ)) ∧
        ∑' p : TailRow, ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ) ≤
          C * τ.im ^ (-5 / 2 : ℝ) := by
  refine ⟨4 ^ (7 / 2 : ℝ) * (14 / 3), by positivity, fun τ hτ ↦ ?_⟩
  set y : ℝ := τ.im
  have hy1 : 1 ≤ y := hτ
  have hy0 : 0 < y := by linarith
  let g : ℕ → ℤ → ℝ := fun n m ↦ ((|m| : ℝ) + ((n + 1 : ℕ) : ℝ) * y) ^ (-7 / 2 : ℝ)
  have hg_nn : ∀ n m, 0 ≤ g n m := fun n m ↦ Real.rpow_nonneg (by positivity) _
  have hinner : ∀ n : ℕ, Summable (g n) ∧
      ∑' m : ℤ, g n m ≤ (14 / 5) * y ^ (-5 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-5 / 2 : ℝ) := by
    intro n
    set A : ℝ := ((n + 1 : ℕ) : ℝ) * y
    have hA1 : 1 ≤ A := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    obtain ⟨hsumN, hleN⟩ := tsum_nat_add_rpow_le (a := -7 / 2) (by norm_num) hA1
    have hsum1 : Summable (fun k : ℕ ↦ g n k) :=
      hsumN.congr fun k ↦ by simp [g, A, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    have hsum2 : Summable (fun k : ℕ ↦ g n (-k)) :=
      hsumN.congr fun k ↦ by simp [g, A, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    refine ⟨hsum1.of_nat_of_neg hsum2, ?_⟩
    rw [hsum1.tsum_of_nat_of_neg hsum2]
    have hts1 : ∑' k : ℕ, g n k = ∑' k : ℕ, ((k : ℝ) + A) ^ (-7 / 2 : ℝ) :=
      tsum_congr fun k ↦ by simp [g, A, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    have hts2 : ∑' k : ℕ, g n (-k) = ∑' k : ℕ, ((k : ℝ) + A) ^ (-7 / 2 : ℝ) :=
      tsum_congr fun k ↦ by simp [g, A, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    have hA_pow : A ^ ((-7 / 2 : ℝ) + 1) = y ^ (-5 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-5 / 2 : ℝ) := by
      rw [show (-7 / 2 : ℝ) + 1 = -5 / 2 by norm_num,
        show A = ((n : ℝ) + 1) * y by dsimp [A]; push_cast; ring,
        Real.mul_rpow (by positivity) hy0.le]; ring
    have hg0 : 0 ≤ g n 0 := hg_nn n 0
    have hconst : (1 + (-((-7 / 2 : ℝ) + 1))⁻¹) = 7 / 5 := by norm_num
    rw [hts1, hts2]; rw [hA_pow, hconst] at hleN; linarith
  obtain ⟨hsum_outer, hle_outer⟩ := tsum_nat_add_rpow_le (a := -5 / 2) (A := 1)
    (by norm_num) le_rfl
  have hsum_prod : Summable (Function.uncurry g) := by
    rw [summable_prod_of_nonneg (f := Function.uncurry g) (fun q ↦ hg_nn q.1 q.2)]
    refine ⟨fun n ↦ (hinner n).1, ?_⟩
    exact .of_nonneg_of_le (fun n ↦ tsum_nonneg (hg_nn n)) (fun n ↦ (hinner n).2)
      (hsum_outer.mul_left _)
  have hle_prod : ∑' q : ℕ × ℤ, Function.uncurry g q ≤ (14 / 3) * y ^ (-5 / 2 : ℝ) := by
    rw [hsum_prod.tsum_prod' (fun n ↦ (hinner n).1)]
    calc ∑' n : ℕ, ∑' m : ℤ, g n m
        ≤ ∑' n : ℕ, ((14 / 5) * y ^ (-5 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-5 / 2 : ℝ)) :=
          Summable.tsum_le_tsum (fun n ↦ (hinner n).2)
            (.of_nonneg_of_le (fun n ↦ tsum_nonneg (hg_nn n)) (fun n ↦ (hinner n).2)
              (hsum_outer.mul_left _)) (hsum_outer.mul_left _)
      _ = (14 / 5) * y ^ (-5 / 2 : ℝ) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-5 / 2 : ℝ) := tsum_mul_left
      _ ≤ (14 / 5) * y ^ (-5 / 2 : ℝ) *
            ((1 + (-((-5 / 2 : ℝ) + 1))⁻¹) * (1 : ℝ) ^ ((-5 / 2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hle_outer (by positivity)
      _ = (14 / 3) * y ^ (-5 / 2 : ℝ) := by rw [Real.one_rpow]; norm_num; ring
  let φ : TailRow → ℕ × ℤ := fun p ↦
    ((p.1.1.1 - 1).toNat, p.1.1.2 + ⌊(p.1.1.1 : ℝ) * τ.re⌋)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ h
    have hc1 : 0 < p₁.1.1.1 := by
      have := pos_c_of_ne_base p₁.2; rwa [(bottomRowLift_row p₁.1).1] at this
    have hc2 : 0 < p₂.1.1.1 := by
      have := pos_c_of_ne_base p₂.2; rwa [(bottomRowLift_row p₂.1).1] at this
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    dsimp [φ] at hfst hsnd
    have hc_eq : p₁.1.1.1 = p₂.1.1.1 := by
      have h1 := Int.toNat_of_nonneg (by omega : 0 ≤ p₁.1.1.1 - 1)
      have h2 := Int.toNat_of_nonneg (by omega : 0 ≤ p₂.1.1.1 - 1)
      omega
    have hd_eq : p₁.1.1.2 = p₂.1.1.2 := by rw [hc_eq] at hsnd; omega
    exact Subtype.ext (Subtype.ext (Prod.ext hc_eq hd_eq))
  have hpt : ∀ p : TailRow, ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ) ≤
      4 ^ (7 / 2 : ℝ) * Function.uncurry g (φ p) := by
    intro p
    obtain ⟨hc_row, hd_row⟩ := bottomRowLift_row p.1
    have hc_pos : 0 < p.1.1.1 := by have := pos_c_of_ne_base p.2; rwa [hc_row] at this
    have hc_nat : (((p.1.1.1 - 1).toNat + 1 : ℕ) : ℝ) = (p.1.1.1 : ℝ) := by
      have h1 := Int.toNat_of_nonneg (by omega : 0 ≤ p.1.1.1 - 1)
      exact_mod_cast (by omega : ((p.1.1.1 - 1).toNat : ℤ) + 1 = p.1.1.1)
    have hc1 : (1 : ℝ) ≤ (p.1.1.1 : ℝ) := by exact_mod_cast hc_pos
    set k : ℤ := ⌊(p.1.1.1 : ℝ) * τ.re⌋
    set m : ℤ := p.1.1.2 + k
    set θ : ℝ := (p.1.1.1 : ℝ) * τ.re - (k : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
    have hθ1 : θ ≤ 1 := by linarith [Int.lt_floor_add_one ((p.1.1.1 : ℝ) * τ.re)]
    set z : ℂ := denom (bottomRowLift p.1) τ
    have hz_re : z.re = θ + (m : ℝ) := by
      dsimp only [z]; rw [ModularGroup.denom_apply]; simp [hc_row, hd_row, θ, m]
    have hz_im : z.im = (p.1.1.1 : ℝ) * y := by
      dsimp only [z]; rw [ModularGroup.denom_apply]; simp [hc_row, y]
    have hnorm2 : |θ + (m : ℝ)| + (p.1.1.1 : ℝ) * y ≤ 2 * ‖z‖ := by
      have hre := Complex.abs_re_le_norm z; have him := Complex.abs_im_le_norm z
      rw [hz_re] at hre; rw [hz_im, abs_of_pos (by positivity)] at him; linarith
    have hm_bound : (|m| : ℝ) + (p.1.1.1 : ℝ) * y ≤ 2 * (|θ + (m : ℝ)| + (p.1.1.1 : ℝ) * y) := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0]; simp; nlinarith [abs_nonneg θ]
      · have hm1 : (1 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast Int.one_le_abs hm0
        have habs : |(m : ℝ)| ≤ |θ + (m : ℝ)| + 1 :=
          calc |(m : ℝ)| = |(θ + (m : ℝ)) + (-θ)| := by congr 1; ring
            _ ≤ |θ + (m : ℝ)| + |-θ| := abs_add_le _ _
            _ = |θ + (m : ℝ)| + θ := by rw [abs_neg, abs_of_nonneg hθ0]
            _ ≤ |θ + (m : ℝ)| + 1 := by linarith
        nlinarith
    have hpos_rhs : 0 < (1 / 4 : ℝ) * ((|m| : ℝ) + (p.1.1.1 : ℝ) * y) := by positivity
    have hbase : (1 / 4 : ℝ) * ((|m| : ℝ) + (p.1.1.1 : ℝ) * y) ≤ ‖z‖ := by linarith
    have hrpow := Real.rpow_le_rpow_of_nonpos hpos_rhs hbase (by norm_num : (-7 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by positivity), one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)] at hrpow
    have h4pow : (4 : ℝ) ^ (-(-7 / 2 : ℝ)) = 4 ^ (7 / 2 : ℝ) := by norm_num
    have hφ_eq : Function.uncurry g (φ p) = ((|m| : ℝ) + (p.1.1.1 : ℝ) * y) ^ (-7 / 2 : ℝ) := by
      dsimp only [Function.uncurry, g, φ]; rw [hc_nat]
    rw [h4pow, ← hφ_eq] at hrpow
    exact hrpow
  have hsum_tail : Summable (fun p : TailRow ↦ ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ)) :=
    .of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpt
      ((hsum_prod.comp_injective hφ_inj).mul_left _)
  refine ⟨hsum_tail, ?_⟩
  calc ∑' p : TailRow, ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ)
      ≤ ∑' p : TailRow, (4 ^ (7 / 2 : ℝ) * Function.uncurry g (φ p)) :=
        Summable.tsum_le_tsum hpt hsum_tail ((hsum_prod.comp_injective hφ_inj).mul_left _)
    _ = 4 ^ (7 / 2 : ℝ) * ∑' p : TailRow, (Function.uncurry g ∘ φ) p := tsum_mul_left
    _ ≤ 4 ^ (7 / 2 : ℝ) * ∑' q : ℕ × ℤ, Function.uncurry g q :=
        mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_inj hsum_prod (fun q ↦ hg_nn q.1 q.2) hφ_inj) (by positivity)
    _ ≤ 4 ^ (7 / 2 : ℝ) * ((14 / 3) * y ^ (-5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_prod (by positivity)
    _ = _ := by ring

private lemma one_sub_whittakerSeed_mul_exp_le {μ y : ℝ} (hμ : 0 < μ) (hy : 1 ≤ y) :
    |(1 - whittakerSeed μ y) * Real.exp (2 * Real.pi * μ * y)| ≤ 16 * (Real.Gamma (5 / 2))⁻¹ := by
  have hy0 : 0 < y := by linarith
  set X : ℝ := 4 * Real.pi * μ * y
  have hX0 : 0 < X := by positivity
  have hreg : 1 - whittakerSeed μ y = Real.upperIncompleteGamma (5 / 2) X / Real.Gamma (5 / 2) := by
    rw [whittakerSeed_eq_regularizedGamma hμ.le hy0.le,
      ← Real.regularizedUpperGamma_eq_one_sub (by norm_num : (0 : ℝ) < 5 / 2),
      Real.regularizedUpperGamma_of_pos_left (by norm_num : (0 : ℝ) < 5 / 2)]
  have hΓ_pos : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hint_eq : Real.upperIncompleteGamma (5 / 2) X =
      ∫ t in Set.Ioi X, t ^ (3 / 2 : ℝ) * Real.exp (-t) := by
    rw [Real.upperIncompleteGamma_eq_integral hX0.le, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
  have hint_nn : 0 ≤ Real.upperIncompleteGamma (5 / 2) X := by
    rw [hint_eq]; exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have := (hX0.trans (Set.mem_Ioi.mp ht)).le; positivity
  have hpt : ∀ t ∈ Set.Ioi X, t ^ (3 / 2 : ℝ) * Real.exp (-t) ≤
      8 * (t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * t))) := by
    intro t ht
    have ht0 : 0 < t := hX0.trans (Set.mem_Ioi.mp ht)
    have hpow_le : t ^ (3 / 2 : ℝ) ≤ 8 * Real.exp (t / 2) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · calc t ^ (3 / 2 : ℝ) ≤ 1 ^ (3 / 2 : ℝ) := Real.rpow_le_rpow ht0.le ht1 (by norm_num)
          _ = 1 := Real.one_rpow _
          _ ≤ 8 * Real.exp (t / 2) := by linarith [Real.one_le_exp (by positivity : 0 ≤ t / 2)]
      · have hfact := Real.pow_div_factorial_le_exp (t / 2) (by positivity) 2
        norm_num [Nat.factorial] at hfact
        calc t ^ (3 / 2 : ℝ) ≤ t ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
          _ = t ^ (2 : ℕ) := Real.rpow_natCast t 2
          _ ≤ 8 * Real.exp (t / 2) := by linarith
    simp only [sub_self, Real.rpow_zero, one_mul]
    calc t ^ (3 / 2 : ℝ) * Real.exp (-t) ≤ (8 * Real.exp (t / 2)) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = 8 * (Real.exp (t / 2) * Real.exp (-t)) := by ring
      _ = 8 * Real.exp (-((1 / 2 : ℝ) * t)) := by
          rw [← Real.exp_add, show t / 2 + -t = -((1 / 2 : ℝ) * t) by ring]
  have hint_dom : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ 8 * (t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * t)))) (Set.Ioi X) :=
    MeasureTheory.IntegrableOn.congr_fun
      (MeasureTheory.Integrable.const_mul
        (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) X) 8)
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have hint_ub : Real.upperIncompleteGamma (5 / 2) X ≤ 16 * Real.exp (-(X / 2)) := by
    rw [hint_eq]
    calc ∫ t in Set.Ioi X, t ^ (3 / 2 : ℝ) * Real.exp (-t)
        ≤ ∫ t in Set.Ioi X, 8 * (t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * t))) :=
          MeasureTheory.setIntegral_mono_on
            ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
              (by norm_num : (0 : ℝ) < 5 / 2) (by norm_num : (0 : ℝ) < 1) hX0.le).congr_fun
              (fun t _ ↦ by simp [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]) measurableSet_Ioi)
            hint_dom measurableSet_Ioi hpt
      _ = 8 * ∫ t in Set.Ioi X, t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * t)) :=
          MeasureTheory.integral_const_mul _ _
      _ = 8 * ((1 / 2 : ℝ) ^ (-(1 : ℝ)) * Real.upperIncompleteGamma 1 ((1 / 2) * X)) := by
          rw [Real.integral_Ioi_rpow_mul_exp_neg_mul 1 (by norm_num : (0 : ℝ) < 1 / 2) hX0.le]
      _ = 16 * Real.exp (-(X / 2)) := by
          rw [Real.upperIncompleteGamma_one_left (by positivity), Real.rpow_neg (by norm_num),
            Real.rpow_one, show (1 / 2 : ℝ) * X = X / 2 by ring]; ring
  have hnn_prod : 0 ≤ (1 - whittakerSeed μ y) * Real.exp (2 * Real.pi * μ * y) := by
    rw [hreg]; positivity
  rw [abs_of_nonneg hnn_prod, hreg, div_mul_eq_mul_div]
  calc Real.upperIncompleteGamma (5 / 2) X * Real.exp (2 * Real.pi * μ * y) / Real.Gamma (5 / 2)
      ≤ (16 * Real.exp (-(X / 2))) * Real.exp (2 * Real.pi * μ * y) / Real.Gamma (5 / 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hint_ub (Real.exp_pos _).le) hΓ_pos.le
    _ = 16 * (Real.Gamma (5 / 2))⁻¹ := by
        rw [mul_assoc, ← Real.exp_add, show -(X / 2) + 2 * Real.pi * μ * y = 0 by dsimp [X]; ring,
          Real.exp_zero, mul_one, div_eq_mul_inv]

private lemma isBoundedAtImInfty_maassPoincareVec_sub_aux {m : ℕ} {β : ZMod 4} (hm : 0 < m)
    (r : ZMod 4) :
    IsBoundedAtImInfty (fun τ ↦ maassPoincareVec m β r τ -
      if r = β then 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ))
      else 0) := by
  obtain ⟨C_tail, hC_tail, htail_le⟩ := tsum_tail_denom_rpow_le
  set μ : ℝ := (m : ℝ) / 8
  have hμ : 0 < μ := by positivity
  set M_base : ℝ := 32 * (Real.Gamma (5 / 2))⁻¹
  set M_tail : ℝ := poincareConst m * Real.exp (2 * Real.pi * μ) * C_tail
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨M_base + M_tail, 1, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ.im := zero_lt_one.trans_le hτ
  rw [maassPoincareVec_eq_tsum, tsum_coprimeBottomRow_split (summable_poincareSummand m β r τ)]
  set P₀ : ℂ := if r = β then
    2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ)) else 0
  have hsplit : poincareSummand m β (bottomRowLift p0Base) τ r +
      (∑' p : TailRow, poincareSummand m β (bottomRowLift p.1) τ r) - P₀ =
      (poincareSummand m β (bottomRowLift p0Base) τ r - P₀) +
        ∑' p : TailRow, poincareSummand m β (bottomRowLift p.1) τ r := by ring
  rw [hsplit]
  have hbase_le : ‖poincareSummand m β (bottomRowLift p0Base) τ r - P₀‖ ≤ M_base := by
    have hden1 : denom (1 : SL(2, ℤ)) τ = 1 := by rw [ModularGroup.denom_apply]; simp
    have hw1 : weilMatrix 1 β r = if β = r then 1 else 0 := by rw [weilMatrix_def]; simp
    have hbase_lift : bottomRowLift p0Base = 1 := bottomRowLift_base
    have h1 : poincareSummand m β (bottomRowLift p0Base) τ r =
        starRingEnd ℂ (weilMatrix 1 β r) * poincareSeed m β β τ := by
      rw [hbase_lift, poincareSummand_eq, hden1, one_zpow, Complex.sqrt_one, inv_one,
        mul_one, one_mul, one_smul]
    rw [h1, hw1]
    by_cases hr : r = β
    · subst hr
      simp only [↓reduceIte, map_one, one_mul, poincareSeed_apply, P₀]
      have hfactor : 2 * (whittakerSeed μ τ.im : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ)) -
          2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ)) =
          (-2 : ℂ) * (((1 - whittakerSeed μ τ.im : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * (τ : ℂ))) := by
        simp only [μ]; push_cast; ring
      rw [hfactor, Complex.norm_mul, Complex.norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, norm_exp_seed μ τ,
        ← abs_of_pos (Real.exp_pos (2 * Real.pi * μ * τ.im)), ← abs_mul]
      calc 2 * |(1 - whittakerSeed μ τ.im) * Real.exp (2 * Real.pi * μ * τ.im)|
          ≤ 2 * (16 * (Real.Gamma (5 / 2))⁻¹) :=
            mul_le_mul_of_nonneg_left (one_sub_whittakerSeed_mul_exp_le hμ hτ) zero_le_two
        _ = M_base := by dsimp [M_base]; ring
    · simp only [Ne.symm hr, hr, ↓reduceIte, map_zero, zero_mul, sub_zero, norm_zero, P₀]
      have hG : 0 < (Real.Gamma (5 / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
      dsimp [M_base]; positivity
  have htail_bound : ‖∑' p : TailRow, poincareSummand m β (bottomRowLift p.1) τ r‖ ≤ M_tail := by
    obtain ⟨hsum_tail, hle_tail⟩ := htail_le τ hτ
    set K : ℝ := poincareConst m * τ.im ^ (5 / 2 : ℝ) * Real.exp (2 * Real.pi * μ)
    have hK : 0 ≤ K := by have := poincareConst_pos m; positivity
    have hpt : ∀ p : TailRow, ‖poincareSummand m β (bottomRowLift p.1) τ r‖ ≤
        K * ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ) := fun p ↦ by
      have h1 := norm_poincareSummand_le_of_pos_c m β r (pos_c_of_ne_base p.2) τ
      have hexp : Real.exp (2 * Real.pi * μ / τ.im) ≤ Real.exp (2 * Real.pi * μ) :=
        Real.exp_le_exp.mpr (div_le_self (by positivity) hτ)
      calc ‖poincareSummand m β (bottomRowLift p.1) τ r‖
          ≤ poincareConst m * τ.im ^ (5 / 2 : ℝ) * Real.exp (2 * Real.pi * μ / τ.im) *
              ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ) := h1
        _ ≤ K * ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
              (mul_nonneg (poincareConst_pos m).le (Real.rpow_nonneg hτ_pos.le _)))
              (Real.rpow_nonneg (norm_nonneg _) _)
    have hsum_norm : Summable (fun p : TailRow ↦ ‖poincareSummand m β (bottomRowLift p.1) τ r‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsum_tail.mul_left K)
    calc ‖∑' p : TailRow, poincareSummand m β (bottomRowLift p.1) τ r‖
        ≤ ∑' p : TailRow, ‖poincareSummand m β (bottomRowLift p.1) τ r‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' p : TailRow, K * ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ) :=
          Summable.tsum_le_tsum hpt hsum_norm (hsum_tail.mul_left K)
      _ = K * ∑' p : TailRow, ‖denom (bottomRowLift p.1) τ‖ ^ (-7 / 2 : ℝ) := tsum_mul_left
      _ ≤ K * (C_tail * τ.im ^ (-5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hle_tail hK
      _ = M_tail * (τ.im ^ (5 / 2 : ℝ) * τ.im ^ (-5 / 2 : ℝ)) := by dsimp [K, M_tail]; ring
      _ = M_tail := by
          rw [← Real.rpow_add hτ_pos, show (5 / 2 : ℝ) + -5 / 2 = 0 by norm_num, Real.rpow_zero,
            mul_one]
  exact (norm_add_le _ _).trans (add_le_add hbase_le htail_bound)

/-- Boundedness of $P_{-3/2, 8, 0, r} - 2 \delta_{r, 0} q^{-1}$ at $i\infty$
(`eq:principal-parts`). -/
theorem isBoundedAtImInfty_maassPoincare0Vec_sub (r : ZMod 4) :
    IsBoundedAtImInfty (fun τ ↦ maassPoincare0Vec r τ -
      if r = 0 then 2 * (Function.Periodic.qParam 1 τ)⁻¹ else 0) := by
  refine (isBoundedAtImInfty_maassPoincareVec_sub_aux (m := 8) (β := 0) (by decide) r).congr_left
    fun τ ↦ ?_
  by_cases hr : r = 0
  · subst hr; simp only [maassPoincare0Vec_apply, ↓reduceIte, Function.Periodic.qParam]
    congr 2; rw [← Complex.exp_neg]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; push_cast; ring
  · simp [maassPoincare0Vec_apply, hr]

/-- Boundedness of $P_{-3/2, 4, 2, r} - 2 \delta_{r, 2} q^{-1/2}$ at $i\infty$
(`eq:principal-parts`). -/
theorem isBoundedAtImInfty_maassPoincare2Vec_sub (r : ZMod 4) :
    IsBoundedAtImInfty (fun τ ↦ maassPoincare2Vec r τ -
      if r = 2 then 2 * (q8 τ ^ 4)⁻¹ else 0) := by
  refine (isBoundedAtImInfty_maassPoincareVec_sub_aux (m := 4) (β := 2) (by decide) r).congr_left
    fun τ ↦ ?_
  by_cases hr : r = 2
  · subst hr; simp only [maassPoincare2Vec_apply, ↓reduceIte, q8_def, Function.Periodic.qParam]
    congr 2; rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; push_cast; ring
  · simp [maassPoincare2Vec_apply, hr]

private def weilSevenHalvesSlash (γ : SL(2, ℤ)) (τ : ℍ) (w : ZMod 4 → ℂ) (r : ZMod 4) : ℂ :=
  slDenom γ τ ^ (-3 : ℤ) * (Complex.sqrt (slDenom γ τ))⁻¹ *
    ∑ s : ZMod 4, weilMatrix γ s r * w s

private lemma weilSevenHalvesSlash_eq_star_weilDualSlash (γ : SL(2, ℤ)) (τ : ℍ)
    (w : ZMod 4 → ℂ) (r : ZMod 4) :
    weilSevenHalvesSlash γ τ w r =
      ((‖slDenom γ τ‖ : ℂ) ^ (-3 : ℤ) * slDenom γ τ ^ (-2 : ℤ)) *
        starRingEnd ℂ (weilDualSlash γ τ (fun s ↦ starRingEnd ℂ (w s)) r) := by
  set z : ℂ := slDenom γ τ
  have hz0 : z ≠ 0 := slDenom_ne_zero γ τ
  have hnorm0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz0).ne'
  have hsq : Complex.sqrt z * Complex.sqrt z = z := sqrt_mul_self_complex z
  have hsq0 : Complex.sqrt z ≠ 0 := fun h ↦ hz0 (by rw [← hsq, h, mul_zero])
  have hconj_z : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hconj_sq : starRingEnd ℂ (Complex.sqrt z) * Complex.sqrt z = (‖z‖ : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_inj, Complex.normSq_eq_norm_sq,
      norm_sqrt_complex, Real.sq_sqrt (norm_nonneg z)]
  have hcsq0 : starRingEnd ℂ (Complex.sqrt z) ≠ 0 :=
    fun h ↦ hnorm0 (by rw [← hconj_sq, h, zero_mul])
  dsimp only [weilSevenHalvesSlash]; rw [weilDualSlash_def]
  change z ^ (-3 : ℤ) * (Complex.sqrt z)⁻¹ * ∑ s, weilMatrix γ s r * w s =
    ((‖z‖ : ℂ) ^ (-3 : ℤ) * z ^ (-2 : ℤ)) *
      starRingEnd ℂ (z ^ (2 : ℤ) * (Complex.sqrt z)⁻¹ *
        ∑ s, starRingEnd ℂ (weilMatrix γ s r) * starRingEnd ℂ (w s))
  simp only [map_mul, map_zpow₀, map_inv₀, map_sum, starRingEnd_self_apply]
  rw [← mul_assoc]
  congr 1
  simp only [zpow_neg, zpow_ofNat]
  field_simp [hz0, hnorm0, hsq0, hcsq0]
  calc (‖z‖ : ℂ) ^ 3 * starRingEnd ℂ (Complex.sqrt z)
      = (‖z‖ : ℂ) ^ 2 * ((‖z‖ : ℂ) * starRingEnd ℂ (Complex.sqrt z)) := by ring
    _ = (starRingEnd ℂ z * z) *
          ((starRingEnd ℂ (Complex.sqrt z) * Complex.sqrt z) *
            starRingEnd ℂ (Complex.sqrt z)) := by rw [hconj_z, hconj_sq]
    _ = starRingEnd ℂ z * (starRingEnd ℂ (Complex.sqrt z) * starRingEnd ℂ (Complex.sqrt z)) *
          z * Complex.sqrt z := by ring
    _ = z * Complex.sqrt z * starRingEnd ℂ z ^ 2 := by rw [← map_mul, hsq]; ring

private lemma weilSevenHalvesSlash_mul_left (δ γ : SL(2, ℤ)) (τ : ℍ) {w : ZMod 4 → ℂ}
    (hw : ∀ s, w (-s) = w s) :
    weilSevenHalvesSlash (δ * γ) τ w =
      weilSevenHalvesSlash γ τ (weilSevenHalvesSlash δ (γ • τ) w) := by
  ext r
  have h1 := weilSevenHalvesSlash_eq_star_weilDualSlash (δ * γ) τ w r
  have h2 := weilSevenHalvesSlash_eq_star_weilDualSlash γ τ (weilSevenHalvesSlash δ (γ • τ) w) r
  have hinner : (fun s ↦ starRingEnd ℂ (weilSevenHalvesSlash δ (γ • τ) w s)) =
      fun s ↦ ((‖slDenom δ (γ • τ)‖ : ℂ) ^ (-3 : ℤ) *
        (starRingEnd ℂ (slDenom δ (γ • τ))) ^ (-2 : ℤ)) *
        weilDualSlash δ (γ • τ) (fun t ↦ starRingEnd ℂ (w t)) s := by
    ext s; rw [weilSevenHalvesSlash_eq_star_weilDualSlash]
    simp only [map_mul, map_zpow₀, Complex.conj_ofReal, starRingEnd_self_apply]
  have hdual_smul : ∀ (c : ℂ) (u : ZMod 4 → ℂ),
      weilDualSlash γ τ (fun s ↦ c * u s) r = c * weilDualSlash γ τ u r := fun c u ↦ by
    rw [weilDualSlash_def, weilDualSlash_def]
    rw [show ∑ s, starRingEnd ℂ (weilMatrix γ s r) * (c * u s) =
      c * ∑ s, starRingEnd ℂ (weilMatrix γ s r) * u s by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring]; ring
  have hw_bar : ∀ s, starRingEnd ℂ (w (-s)) = starRingEnd ℂ (w s) := fun s ↦ by rw [hw s]
  rw [h1, h2, hinner, hdual_smul, map_mul, map_mul, map_zpow₀, map_zpow₀, Complex.conj_ofReal,
    starRingEnd_self_apply,
    ← weilDualSlash_mul_left δ γ τ (w := fun t ↦ starRingEnd ℂ (w t)) hw_bar]
  have hcoc := slDenom_mul δ γ τ
  have hd0 := slDenom_ne_zero δ (γ • τ); have hg0 := slDenom_ne_zero γ τ
  have hnd0 : (‖slDenom δ (γ • τ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hd0).ne'
  have hng0 : (‖slDenom γ τ‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hg0).ne'
  rw [hcoc, norm_mul, Complex.ofReal_mul, mul_zpow, mul_zpow]; ring

private lemma weilSevenHalvesSlash_mul_inv_right (γ g : SL(2, ℤ)) (τ : ℍ) {w : ZMod 4 → ℂ}
    (hw : ∀ s, w (-s) = w s) (r : ZMod 4) :
    weilSevenHalvesSlash (γ * g⁻¹) (g • τ) w r =
      slDenom g τ ^ (3 : ℤ) * Complex.sqrt (slDenom g τ) *
        ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix g r s) * weilSevenHalvesSlash γ τ w s := by
  have hw_bar : ∀ s, starRingEnd ℂ (w (-s)) = starRingEnd ℂ (w s) := fun s ↦ by rw [hw s]
  have h1 := weilSevenHalvesSlash_eq_star_weilDualSlash (γ * g⁻¹) (g • τ) w r
  have hdual := weilDualSlash_mul_inv_right γ g τ (w := fun t ↦ starRingEnd ℂ (w t)) hw_bar r
  rw [h1, hdual, map_mul, map_mul, map_zpow₀, map_sum]
  have hs_rel : ∀ s, starRingEnd ℂ (weilDualSlash γ τ (fun t ↦ starRingEnd ℂ (w t)) s) =
      ((‖slDenom γ τ‖ : ℂ) ^ (3 : ℤ) * slDenom γ τ ^ (2 : ℤ)) *
        weilSevenHalvesSlash γ τ w s := fun s ↦ by
    rw [weilSevenHalvesSlash_eq_star_weilDualSlash]
    have h0 : (‖slDenom γ τ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (slDenom_ne_zero γ τ)).ne'
    have h1' : slDenom γ τ ≠ 0 := slDenom_ne_zero γ τ
    simp only [zpow_neg, zpow_ofNat]; field_simp [h0, h1']
  simp_rw [map_mul, hs_rel]
  have hcoc : slDenom γ τ = slDenom (γ * g⁻¹) (g • τ) * slDenom g τ := by
    have hc := slDenom_mul (γ * g⁻¹) g τ; rwa [inv_mul_cancel_right] at hc
  set u : ℂ := slDenom g τ
  have hu0 : u ≠ 0 := slDenom_ne_zero g τ
  have hun0 : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hu0).ne'
  have hsq : Complex.sqrt u * Complex.sqrt u = u := sqrt_mul_self_complex u
  have hsq0 : Complex.sqrt u ≠ 0 := fun h ↦ hu0 (by rw [← hsq, h, mul_zero])
  have hconj_u : starRingEnd ℂ u * u = (‖u‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hconj_sq : starRingEnd ℂ (Complex.sqrt u) * Complex.sqrt u = (‖u‖ : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_inj, Complex.normSq_eq_norm_sq,
      norm_sqrt_complex, Real.sq_sqrt (norm_nonneg u)]
  have hcu0 : starRingEnd ℂ u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu0
  have hcsq0 : starRingEnd ℂ (Complex.sqrt u) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hsq0
  have hpref : ((‖slDenom (γ * g⁻¹) (g • τ)‖ : ℂ) ^ (-3 : ℤ) *
      slDenom (γ * g⁻¹) (g • τ) ^ (-2 : ℤ)) *
      (starRingEnd ℂ u ^ (-2 : ℤ) * starRingEnd ℂ (Complex.sqrt u)) *
      ((‖slDenom γ τ‖ : ℂ) ^ (3 : ℤ) * slDenom γ τ ^ (2 : ℤ)) =
      u ^ (3 : ℤ) * Complex.sqrt u := by
    have hn0 : (‖slDenom (γ * g⁻¹) (g • τ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (slDenom_ne_zero (γ * g⁻¹) (g • τ))).ne'
    have hd0 := slDenom_ne_zero (γ * g⁻¹) (g • τ)
    rw [hcoc, norm_mul, Complex.ofReal_mul, mul_zpow, mul_zpow]
    simp only [zpow_neg, zpow_ofNat]
    field_simp [hn0, hd0, hu0, hun0, hsq0, hcu0, hcsq0]
    calc starRingEnd ℂ (Complex.sqrt u) * (‖u‖ : ℂ) ^ 3
        = starRingEnd ℂ (Complex.sqrt u) * (‖u‖ : ℂ) * (‖u‖ : ℂ) ^ 2 := by ring
      _ = (starRingEnd ℂ (Complex.sqrt u) * (starRingEnd ℂ (Complex.sqrt u) * Complex.sqrt u)) *
            (starRingEnd ℂ u * u) := by nth_rw 1 [← hconj_sq]; rw [← hconj_u]
      _ = starRingEnd ℂ (Complex.sqrt u * Complex.sqrt u) * starRingEnd ℂ u *
            Complex.sqrt u * u := by rw [map_mul]; ring
      _ = starRingEnd ℂ u ^ 2 * u * Complex.sqrt u := by rw [hsq]; ring
  have hsum_eq : ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix g r s) *
      (((‖slDenom γ τ‖ : ℂ) ^ (3 : ℤ) * slDenom γ τ ^ (2 : ℤ)) *
        weilSevenHalvesSlash γ τ w s) =
      ((‖slDenom γ τ‖ : ℂ) ^ (3 : ℤ) * slDenom γ τ ^ (2 : ℤ)) *
        ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix g r s) * weilSevenHalvesSlash γ τ w s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum_eq]
  rw [show (‖slDenom (γ * g⁻¹) (g • τ)‖ : ℂ) ^ (-3 : ℤ) *
        slDenom (γ * g⁻¹) (g • τ) ^ (-2 : ℤ) *
        (starRingEnd ℂ u ^ (-2 : ℤ) * starRingEnd ℂ (Complex.sqrt u) *
          ((‖slDenom γ τ‖ : ℂ) ^ (3 : ℤ) * slDenom γ τ ^ (2 : ℤ) *
            ∑ s, starRingEnd ℂ (weilMatrix g r s) * weilSevenHalvesSlash γ τ w s)) =
      (((‖slDenom (γ * g⁻¹) (g • τ)‖ : ℂ) ^ (-3 : ℤ) *
          slDenom (γ * g⁻¹) (g • τ) ^ (-2 : ℤ)) *
        (starRingEnd ℂ u ^ (-2 : ℤ) * starRingEnd ℂ (Complex.sqrt u)) *
        ((‖slDenom γ τ‖ : ℂ) ^ (3 : ℤ) * slDenom γ τ ^ (2 : ℤ))) *
        ∑ s, starRingEnd ℂ (weilMatrix g r s) * weilSevenHalvesSlash γ τ w s by ring,
    hpref]

private def shadowSeed (m : ℕ) (β s : ZMod 4) (z : ℍ) : ℂ :=
  if s = β then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (z : ℂ)) else 0

/-- Weight-$7/2$ shadow summand associated with `(m, β)` and $\gamma \in \mathrm{SL}_2(\mathbb{Z})$.
-/
def shadowSummand (m : ℕ) (β : ZMod 4) (γ : SL(2, ℤ)) (τ : ℍ) (r : ZMod 4) : ℂ :=
  weilSevenHalvesSlash γ τ (fun s ↦ shadowSeed m β s (γ • τ)) r

/-- Closed-form expression for `shadowSummand m β γ τ r`. -/
theorem shadowSummand_eq (m : ℕ) (β : ZMod 4) (γ : SL(2, ℤ)) (τ : ℍ) (r : ZMod 4) :
    shadowSummand m β γ τ r = slDenom γ τ ^ (-3 : ℤ) * (Complex.sqrt (slDenom γ τ))⁻¹ *
      weilMatrix γ β r *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * ((γ • τ : ℍ) : ℂ)) := by
  dsimp only [shadowSummand, weilSevenHalvesSlash]
  rw [Finset.sum_eq_single β (fun s _ hs ↦ by simp [shadowSeed, hs]) (by simp)]
  simp only [shadowSeed, ↓reduceIte]; ring

private lemma shadowSeed_even {m : ℕ} {β : ZMod 4} (hβ : -β = β) (z : ℍ) (s : ZMod 4) :
    shadowSeed m β (-s) z = shadowSeed m β s z := by
  have hiff : (-s = β) ↔ (s = β) := ⟨fun h ↦ by rw [← neg_neg s, h, hβ], fun h ↦ by rw [h, hβ]⟩
  simp [shadowSeed, hiff]

private lemma weilSevenHalvesSlash_T_seed {m : ℕ} {β : ZMod 4}
    (hmod : 8 ∣ (m + β.val ^ 2)) (z : ℍ) :
    weilSevenHalvesSlash ModularGroup.T z (fun s ↦ shadowSeed m β s (ModularGroup.T • z)) =
      fun s ↦ shadowSeed m β s z := by
  ext r; dsimp only [weilSevenHalvesSlash]
  have hden : slDenom ModularGroup.T z = 1 := by
    rw [slDenom_eq, ModularGroup.denom_apply]; simp [ModularGroup.T]
  have hcoe : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul]; simp [add_comm]
  rw [hden, show (1 : ℂ) ^ (-3 : ℤ) = 1 by norm_num, Complex.sqrt_one, inv_one, mul_one, one_mul,
    Finset.sum_eq_single β (fun s _ hs ↦ by simp [shadowSeed, hs]) (by simp)]
  simp only [weilMatrix_T, shadowSeed, ↓reduceIte, hcoe]
  by_cases hr : r = β
  · subst hr; simp only [↓reduceIte]
    obtain ⟨k, hk⟩ := hmod
    have hkC : (m : ℂ) + (r.val : ℂ) ^ 2 = 8 * (k : ℂ) := by exact_mod_cast hk
    have hexp : (Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4 +
        2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * ((z : ℂ) + 1) =
        2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (z : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      linear_combination (Real.pi : ℂ) * Complex.I / 4 * hkC
    rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [Ne.symm hr, hr]

private lemma weilSevenHalvesSlash_neg_one_seed {m : ℕ} {β : ZMod 4} (hβ : -β = β) (z : ℍ) :
    weilSevenHalvesSlash (-1) z (fun s ↦ shadowSeed m β s ((-1 : SL(2, ℤ)) • z)) =
      fun s ↦ shadowSeed m β s z := by
  ext r; dsimp only [weilSevenHalvesSlash]
  rw [slDenom_eq, denom_neg_one_uhp, neg_one_smul_uhp, show (-1 : ℂ) ^ (-3 : ℤ) = -1 by norm_num,
    Complex.sqrt_neg_one, inv_I,
    Finset.sum_eq_single β (fun s _ hs ↦ by simp [shadowSeed, hs]) (by simp)]
  simp only [weilMatrix_neg_one, shadowSeed, ↓reduceIte]
  have hiff : (β = -r) ↔ (r = β) :=
    ⟨fun h ↦ by rw [← neg_neg r, ← h, hβ], fun h ↦ by rw [h, hβ]⟩
  rw [if_congr hiff rfl rfl]
  by_cases hr : r = β
  · simp only [hr, ↓reduceIte]
    have hI : (-1 : ℂ) * -Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
    linear_combination Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (z : ℂ)) * hI
  · simp [hr]

private lemma shadowSummand_left_T_zpow {m : ℕ} {β : ZMod 4} (hβ : -β = β)
    (hmod : 8 ∣ (m + β.val ^ 2)) (k : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    shadowSummand m β (ModularGroup.T ^ k * γ) τ = shadowSummand m β γ τ := by
  have hT1 : ∀ g : SL(2, ℤ), shadowSummand m β (ModularGroup.T * g) τ =
      shadowSummand m β g τ := fun g ↦ by
    unfold shadowSummand
    rw [mul_smul, weilSevenHalvesSlash_mul_left ModularGroup.T g τ (shadowSeed_even hβ _),
      weilSevenHalvesSlash_T_seed hmod (g • τ)]
  have hnat : ∀ (n : ℕ) (g : SL(2, ℤ)),
      shadowSummand m β (ModularGroup.T ^ n * g) τ = shadowSummand m β g τ := by
    intro n; induction n with
    | zero => intro g; simp
    | succ n ih => intro g; rw [pow_succ', mul_assoc, hT1, ih]
  cases k with
  | ofNat n => simpa using hnat n γ
  | negSucc n =>
    have hinv := hnat (n + 1) (ModularGroup.T ^ (Int.negSucc n) * γ)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add,
      show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, one_mul] at hinv
    exact hinv.symm

private lemma shadowSummand_eq_lift {m : ℕ} {β : ZMod 4} (hβ : -β = β)
    (hmod : 8 ∣ (m + β.val ^ 2)) (γ : SL(2, ℤ)) (τ : ℍ) :
    shadowSummand m β γ τ = shadowSummand m β (bottomRowLift (toCoprimeBottomRow γ)) τ := by
  set q := toCoprimeBottomRow γ
  have hrow := bottomRowLift_row q
  rcases toCoprimeBottomRow_cases γ with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · obtain ⟨k, hk⟩ := eq_T_zpow_mul_of_same_bottom_row (hc.trans hrow.1.symm) (hd.trans hrow.2.symm)
    change shadowSummand m β γ τ = shadowSummand m β (bottomRowLift q) τ
    rw [hk, shadowSummand_left_T_zpow hβ hmod]
  · obtain ⟨k, hk⟩ := eq_T_zpow_mul_of_same_bottom_row (hc.trans hrow.1.symm) (hd.trans hrow.2.symm)
    have hneg : shadowSummand m β (-γ) τ = shadowSummand m β γ τ := by
      unfold shadowSummand
      rw [show (-γ : SL(2, ℤ)) = (-1 : SL(2, ℤ)) * γ by simp, mul_smul,
        weilSevenHalvesSlash_mul_left (-1) γ τ (shadowSeed_even hβ _),
        weilSevenHalvesSlash_neg_one_seed hβ (γ • τ)]
    change shadowSummand m β γ τ = shadowSummand m β (bottomRowLift q) τ
    rw [← hneg, hk, shadowSummand_left_T_zpow hβ hmod]

/-- Weight-$7/2$ shadow series associated with the Maass–Poincaré series `maassPoincareVec m β`. -/
def shadowSeries (m : ℕ) (β r : ZMod 4) (τ : ℍ) : ℂ :=
  ∑' p : CoprimeBottomRow, shadowSummand m β (bottomRowLift p) τ r

/-- Definitional unfolding of `shadowSeries`. -/
theorem shadowSeries_def (m : ℕ) (β r : ZMod 4) (τ : ℍ) :
    shadowSeries m β r τ =
      ∑' p : CoprimeBottomRow, shadowSummand m β (bottomRowLift p) τ r := by
  unfold shadowSeries; rfl

private lemma norm_shadowSummand_le (m : ℕ) (β r : ZMod 4) (γ : SL(2, ℤ)) (τ : ℍ) :
    ‖shadowSummand m β γ τ r‖ ≤ ‖denom γ τ‖ ^ (-7 / 2 : ℝ) := by
  set D : ℝ := ‖denom γ τ‖
  have hD_pos : 0 < D := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
  have hden_norm : ‖slDenom γ τ ^ (-3 : ℤ) * (Complex.sqrt (slDenom γ τ))⁻¹‖ =
      D ^ (-7 / 2 : ℝ) := by
    rw [Complex.norm_mul, norm_zpow, norm_inv, norm_sqrt_complex, slDenom_eq,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hD_pos.le,
      show D ^ (-3 : ℤ) = D ^ (-3 : ℝ) by norm_cast, ← Real.rpow_add hD_pos]; norm_num
  have hexp_le : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) *
      ((γ • τ : ℍ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * ((γ • τ : ℍ) : ℂ)).re =
        -(2 * Real.pi * ((m : ℝ) / 8) * (γ • τ).im) := by
      conv_lhs => rw [← Complex.re_add_im ((γ • τ : ℍ) : ℂ)]
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := (γ • τ).im_pos; positivity))
  rw [shadowSummand_eq, Complex.norm_mul, Complex.norm_mul, hden_norm]
  calc D ^ (-7 / 2 : ℝ) * ‖weilMatrix γ β r‖ *
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * ((γ • τ : ℍ) : ℂ))‖
      ≤ D ^ (-7 / 2 : ℝ) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_weilMatrix_le_one γ β r)
          (Real.rpow_nonneg hD_pos.le _)) hexp_le (norm_nonneg _) (by positivity)
    _ = D ^ (-7 / 2 : ℝ) := by ring

/-- Pointwise summability of `shadowSummand`. -/
theorem summable_shadowSummand (m : ℕ) (β r : ZMod 4) (τ : ℍ) :
    Summable fun p : CoprimeBottomRow ↦ shadowSummand m β (bottomRowLift p) τ r := by
  obtain ⟨u, hu, hle⟩ := summable_denom_rpow_box (A := |τ.re|) τ.im_pos
  exact hu.of_norm_bounded fun p ↦ (norm_shadowSummand_le m β r _ τ).trans (hle p τ le_rfl le_rfl)

private lemma shadowSeries_transform {m : ℕ} {β : ZMod 4} (hβ : -β = β)
    (hmod : 8 ∣ (m + β.val ^ 2)) (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    shadowSeries m β r (γ • τ) = denom γ τ ^ (3 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix γ r s) * shadowSeries m β s τ := by
  dsimp only [shadowSeries]
  have hsum : ∀ s : ZMod 4,
      Summable fun p : CoprimeBottomRow ↦ shadowSummand m β (bottomRowLift p) τ s :=
    fun s ↦ summable_shadowSummand m β s τ
  have hterm : ∀ p : CoprimeBottomRow,
      shadowSummand m β (bottomRowLift ((coprimeBottomRowMulEquiv γ).symm p)) (γ • τ) r =
        denom γ τ ^ (3 : ℤ) * Complex.sqrt (denom γ τ) *
          ∑ s : ZMod 4,
            starRingEnd ℂ (weilMatrix γ r s) * shadowSummand m β (bottomRowLift p) τ s := by
    intro p
    have heq := shadowSummand_eq_lift hβ hmod (bottomRowLift p * γ⁻¹) (γ • τ)
    have hmul : (bottomRowLift p * γ⁻¹) • (γ • τ) = bottomRowLift p • τ := by
      rw [← mul_smul, inv_mul_cancel_right]
    have hact := congrFun heq r
    rw [coprimeBottomRowMulEquiv_symm_apply]
    change shadowSummand m β (bottomRowLift p * γ⁻¹) (γ • τ) r =
      shadowSummand m β (bottomRowLift (toCoprimeBottomRow (bottomRowLift p * γ⁻¹)))
        (γ • τ) r at hact
    rw [← hact]
    unfold shadowSummand
    rw [hmul, weilSevenHalvesSlash_mul_inv_right (bottomRowLift p) γ τ (shadowSeed_even hβ _) r,
      slDenom_eq]
  rw [← (coprimeBottomRowMulEquiv γ).symm.tsum_eq]
  simp_rw [hterm]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun s _ ↦ (hsum s).mul_left _]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ tsum_mul_left)

private lemma isZeroAtImInfty_shadowSeries {m : ℕ} (hm : 0 < m) (β r : ZMod 4) :
    IsZeroAtImInfty (shadowSeries m β r) := by
  obtain ⟨C_tail, hC_tail, htail_le⟩ := tsum_tail_denom_rpow_le
  set μ : ℝ := (m : ℝ) / 8
  have hμ : 0 < μ := by positivity
  have hlim_base : Tendsto (fun y : ℝ ↦ Real.exp (-2 * Real.pi * μ * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos] : -2 * Real.pi * μ < 0))
  have hlim_tail : Tendsto (fun y : ℝ ↦ C_tail * y ^ (-5 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).const_mul C_tail
  have hlim_sum : Tendsto (fun y : ℝ ↦ Real.exp (-2 * Real.pi * μ * y) +
      C_tail * y ^ (-5 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa using hlim_base.add hlim_tail
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_sum).2 ε hε)
  refine ⟨max Y₁ 1, fun τ hτ ↦ ?_⟩
  have hτ1 : 1 ≤ τ.im := (le_max_right Y₁ 1).trans hτ
  have hτ_pos : 0 < τ.im := zero_lt_one.trans_le hτ1
  dsimp only [shadowSeries]
  rw [tsum_coprimeBottomRow_split (summable_shadowSummand m β r τ)]
  have hbase_le : ‖shadowSummand m β (bottomRowLift p0Base) τ r‖ ≤
      Real.exp (-2 * Real.pi * μ * τ.im) := by
    have hden1 : slDenom 1 τ = 1 := by rw [slDenom_eq, ModularGroup.denom_apply]; simp
    have hbase_lift : bottomRowLift p0Base = 1 := bottomRowLift_base
    rw [hbase_lift, shadowSummand_eq, hden1, show (1 : ℂ) ^ (-3 : ℤ) = 1 by norm_num,
      Complex.sqrt_one, inv_one, mul_one, one_mul, one_smul, Complex.norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) * (τ : ℂ)).re =
        -2 * Real.pi * μ * τ.im := by
      conv_lhs => rw [← Complex.re_add_im (τ : ℂ)]
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, μ]
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    calc ‖weilMatrix 1 β r‖ * Real.exp (-2 * Real.pi * μ * τ.im)
        ≤ 1 * Real.exp (-2 * Real.pi * μ * τ.im) :=
          mul_le_mul_of_nonneg_right (norm_weilMatrix_le_one 1 β r) (Real.exp_pos _).le
      _ = Real.exp (-2 * Real.pi * μ * τ.im) := one_mul _
  obtain ⟨hsum_tail, hle_tail⟩ := htail_le τ hτ1
  have hsum_norm : Summable (fun p : TailRow ↦ ‖shadowSummand m β (bottomRowLift p.1) τ r‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_shadowSummand_le m β r _ τ) hsum_tail
  have htail_bd : ‖∑' p : TailRow, shadowSummand m β (bottomRowLift p.1) τ r‖ ≤
      C_tail * τ.im ^ (-5 / 2 : ℝ) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans
      ((Summable.tsum_le_tsum (fun p ↦ norm_shadowSummand_le m β r _ τ) hsum_norm
        hsum_tail).trans hle_tail)
  exact ((norm_add_le _ _).trans (add_le_add hbase_le htail_bd)).trans
    (hY₁ τ.im ((le_max_left Y₁ 1).trans hτ)).le

private lemma mdifferentiable_shadowSeries (m : ℕ) (β r : ZMod 4) :
    MDiff (shadowSeries m β r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w₀ hw₀
  set A : ℝ := |w₀.re| + 1; set B : ℝ := w₀.im / 2
  have hB : 0 < B := half_pos hw₀
  let box : Set ℂ := {w : ℂ | |w.re| < A ∧ B < w.im}
  have hbox_open : IsOpen box :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hw₀_box : w₀ ∈ box :=
    ⟨by dsimp [A]; linarith, by dsimp [B]; linarith [show 0 < w₀.im from hw₀]⟩
  obtain ⟨u, hu, hle⟩ := summable_denom_rpow_box (A := A) hB
  let F : CoprimeBottomRow → ℂ → ℂ := fun p w ↦
    if hw : 0 < w.im then shadowSummand m β (bottomRowLift p) ⟨w, hw⟩ r else 0
  have hF_diff : ∀ p : CoprimeBottomRow, DifferentiableOn ℂ (F p) box := fun p ↦ by
    let γ := bottomRowLift p
    let g_hol : ℂ → ℂ := fun w ↦
      ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) ^ (-3 : ℤ) *
        (Complex.sqrt ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)))⁻¹ * weilMatrix γ β r *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / 8) *
          (((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))))
    have hden_ne : ∀ w ∈ box, (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ) ≠ 0 := fun w hw ↦ by
      have hw_im : 0 < w.im := hB.trans hw.2
      exact fun h0 ↦ UpperHalfPlane.denom_ne_zero γ ⟨w, hw_im⟩
        (by rw [ModularGroup.denom_apply]; exact h0)
    have hg_diff : DifferentiableOn ℂ g_hol box := fun w hw ↦ by
      have hw_im : 0 < w.im := hB.trans hw.2
      have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) w :=
        ((differentiableAt_id.const_mul _).add_const _)
      have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) w :=
        ((differentiableAt_id.const_mul _).add_const _)
      have hsqrt_at : DifferentiableAt ℂ
          (fun z : ℂ ↦ Complex.sqrt ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) w := by
        by_cases hc0 : γ 1 0 = 0
        · have heq : (fun z : ℂ ↦ Complex.sqrt ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) =
              fun _ ↦ Complex.sqrt (γ 1 1 : ℂ) := by ext z; simp [hc0]
          rw [heq]; exact differentiableAt_const _
        · have him : ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)).im ≠ 0 := by
            simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im,
              Complex.intCast_re, zero_mul, add_zero]
            exact mul_ne_zero (Int.cast_ne_zero.mpr hc0) hw_im.ne'
          exact (Complex.hasDerivAt_sqrt
            (Complex.mem_slitPlane_iff.mpr (Or.inr him))).differentiableAt.comp w hlin
      have hsqrt_ne : Complex.sqrt ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) ≠ 0 := fun h0 ↦
        hden_ne w hw (by
          rw [← sqrt_mul_self_complex ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)), h0, mul_zero])
      exact ((((hlin.zpow (m := (-3 : ℤ)) (Or.inl (hden_ne w hw))).mul
        (hsqrt_at.inv hsqrt_ne)).mul_const _).mul
        ((hnum.div hlin (hden_ne w hw)).const_mul _ |>.cexp)).differentiableWithinAt
    refine hg_diff.congr fun w hw ↦ ?_
    have hw_im : 0 < w.im := hB.trans hw.2
    have hmain : shadowSummand m β (bottomRowLift p) ⟨w, hw_im⟩ r = g_hol w := by
      rw [shadowSummand_eq, slDenom_eq, ModularGroup.denom_apply,
        UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [g_hol, γ]
    simp only [F, hw_im, ↓reduceDIte, hmain]
  have hF_le : ∀ (p : CoprimeBottomRow) (w : ℂ), w ∈ box → ‖F p w‖ ≤ u p := fun p w hw ↦ by
    have hw_im : 0 < w.im := hB.trans hw.2
    simp only [F, hw_im, ↓reduceDIte]
    exact (norm_shadowSummand_le m β r _ ⟨w, hw_im⟩).trans (hle p ⟨w, hw_im⟩ hw.1.le hw.2.le)
  have hsum_diff := Complex.differentiableOn_tsum_of_summable_norm hu hF_diff hbox_open hF_le
  have heq : (shadowSeries m β r ∘ ofComplex) =ᶠ[𝓝 w₀]
      fun w : ℂ ↦ ∑' p : CoprimeBottomRow, F p w := by
    filter_upwards [hbox_open.mem_nhds hw₀_box] with w hw
    have hw_im : 0 < w.im := hB.trans hw.2
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw_im, shadowSeries]
    exact tsum_congr fun p ↦ by simp [F, hw_im]
  exact ((hsum_diff.differentiableAt (hbox_open.mem_nhds hw₀_box)).congr_of_eventuallyEq
    heq).differentiableWithinAt

/-- Vanishing of the weight-$7/2$ shadow series for $(m, \beta) \in \{(8, 0), (4, 2)\}$
(`eq:shadow-zero`). -/
theorem shadowSeries_zero_or_two {m : ℕ} {β : ZMod 4} (hm : 0 < m) (hβ : -β = β)
    (hmod : 8 ∣ (m + β.val ^ 2)) : shadowSeries m β = 0 :=
  eq_zero_of_isDualWeilCuspFormSevenHalves <| by
    rw [isDualWeilCuspFormSevenHalves_iff]
    exact ⟨mdifferentiable_shadowSeries m β, shadowSeries_transform hβ hmod,
      isZeroAtImInfty_shadowSeries hm β⟩

end

end Papers.arxiv_2607_19427
