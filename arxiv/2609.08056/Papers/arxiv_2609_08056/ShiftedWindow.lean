module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_08056.Applications
public import Papers.arxiv_2609_08056.CentralWindow
public import Papers.arxiv_2609_08056.Defs
public import Papers.arxiv_2609_08056.EnergyEstimate
public import Papers.arxiv_2609_08056.LowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype

/-!
# Shifted-Window Energy Optimality and Mersenne-Prime Pointwise Bounds

Formalizes the shifted-window generalization of Theorem 4 (`intro.tex`, lines 147--156) for
arbitrary `n / 2 + a √n ≤ w ≤ n / 2 + b √n` (`0 < a < b`),
together with the Mersenne-prime pointwise Parseval and Chang bounds (`intro.tex`, lines 211--215)
for every nonzero frequency `t ≠ 0` when `modulus n = 2 ^ n - 1` is prime, plus a joint
non-vacuity witness at `n = 5`, `w = 4`, `a = 1 / 2`, `b = 1`.

## Main declarations

* `nonzero_fourth_moment_shiftedWindow_asymp`, `excess_addEnergy_shiftedWindow_asymp`,
  `excess_addEnergy_shiftedWindow_large_n`: shifted-window two-sided fourth-moment and
  excess-energy asymptotics `≍_{a,b} n^{-3}` and `≍_{a,b} N^3 n^{-3}`.
* `norm_sliceFourier_le_sqrt_sliceDensity_div_of_prime`,
  `norm_sliceFourier_le_centralWindow_parseval_of_prime`, `norm_sliceFourier_le_chang_of_prime`,
  `norm_sliceFourier_le_centralWindow_chang_of_prime`: Mersenne-prime pointwise Parseval and
  Chang bounds for every `t ≠ 0`.
* `nonvacuity_shiftedWindow`: joint non-vacuity witness (`n = 5`, `w = 4`, `a = 1 / 2`, `b = 1`).

## Source correspondence

* `intro.tex` (lines 147--156, 211--215).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

open scoped Nat

/-! ### 1. Shifted-window MSB truncation, coupling, and Euler product bounds -/

private lemma sqrt_rpow_neg_half {n : ℕ} : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma msbBit_eq_div_mod {n j : ℕ} (x : ResidueRing n) :
    msbBit n x j = (x.val / 2 ^ (n - j)) % 2 := by
  have htb : x.val.testBit (n - j) = decide ((x.val / 2 ^ (n - j)) % 2 = 1) := by
    rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, zero_add]
  rw [msbBit_def, htb]; have := Nat.mod_lt (x.val / 2 ^ (n - j)) (by omega : 0 < 2)
  by_cases h : (x.val / 2 ^ (n - j)) % 2 = 1 <;> [simp [h]; (simp [h]; omega)]

private lemma truncatedFrac_eq_div {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (x : ResidueRing n) :
    truncatedFrac n u x = ((x.val / 2 ^ (n - u) : ℕ) : ℝ) / (2 : ℝ) ^ u := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  induction u, hu1 using Nat.le_induction with
  | base =>
    have hlt : x.val / 2 ^ (n - 1) < 2 := Nat.div_lt_of_lt_mul (by
      simpa [← pow_succ, Nat.sub_add_cancel hn] using lt_trans (ZMod.val_lt x)
        (modulus_lt_two_pow n))
    rw [truncatedFrac_def, Finset.Icc_self, Finset.sum_singleton, msbBit_eq_div_mod x,
      Nat.mod_eq_of_lt hlt, pow_one]; norm_num; ring
  | succ u hu1 ih =>
    have hins : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [truncatedFrac_def, hins, Finset.sum_insert (by simp), ← truncatedFrac_def, ih (by omega)]
    set q := x.val / 2 ^ (n - (u + 1))
    have hq_div : x.val / 2 ^ (n - u) = q / 2 := by
      rw [show 2 ^ (n - u) = 2 ^ (n - (u + 1)) * 2 by
        rw [← pow_succ, show n - (u + 1) + 1 = n - u by omega], ← Nat.div_div_eq_div_mul]
    have hq_eq : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) + (msbBit n x (u + 1) : ℝ) := by
      exact_mod_cast (msbBit_eq_div_mod x ▸ (Nat.div_add_mod q 2).symm)
    rw [hq_div, hq_eq, zpow_neg, zpow_natCast, pow_succ]
    field_simp [pow_ne_zero u (by norm_num : (2 : ℝ) ≠ 0)]; ring

private lemma val_div_modulus_sub_truncatedFrac_bounds {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hun : u ≤ n) (x : ResidueRing n) :
    0 ≤ (x.val : ℝ) / (modulus n : ℝ) - truncatedFrac n u x ∧
      (x.val : ℝ) / (modulus n : ℝ) - truncatedFrac n u x ≤ (2 : ℝ) ^ (-(u : ℤ)) := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hN : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn
  have h2u : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  set A := x.val / 2 ^ (n - u); set B := x.val % 2 ^ (n - u)
  have hx_decomp : x.val = A * 2 ^ (n - u) + B := (Nat.div_add_mod' x.val (2 ^ (n - u))).symm
  have hpow_split : 2 ^ (n - u) * 2 ^ u = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hun]
  have hA_lt : A < 2 ^ u := Nat.div_lt_of_lt_mul
    (hpow_split.symm ▸ lt_trans (ZMod.val_lt x) (modulus_lt_two_pow n))
  have hB_lt : B < 2 ^ (n - u) := Nat.mod_lt _ (Nat.two_pow_pos (n - u))
  have hlow_nat : A * modulus n ≤ x.val * 2 ^ u :=
    (Nat.mul_le_mul_left A (modulus_lt_two_pow n).le).trans
      (by rw [← hpow_split, ← Nat.mul_assoc]; exact hx_decomp ▸
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hhigh_nat : x.val * 2 ^ u ≤ (A + 1) * modulus n := by
    have h2 : (B + 1) * 2 ^ u ≤ 2 ^ n := hpow_split ▸ Nat.mul_le_mul_right (2 ^ u) hB_lt
    have h1pow := Nat.one_le_pow n 2 (by omega)
    have hBA : B * 2 ^ u + A ≤ modulus n := by rw [Nat.add_one_mul] at h2; rw [modulus_def]; omega
    calc x.val * 2 ^ u = A * (modulus n + 1) + B * 2 ^ u := by
          rw [hx_decomp, add_mul, mul_assoc, hpow_split, modulus_def, Nat.sub_add_cancel h1pow]
      _ ≤ (A + 1) * modulus n := by linarith
  rw [truncatedFrac_eq_div hn hu1 hun x, zpow_neg, zpow_natCast]
  refine ⟨sub_nonneg.mpr ((div_le_div_iff₀ h2u hN).mpr (by exact_mod_cast hlow_nat)), ?_⟩
  have hcast : (x.val : ℝ) / (modulus n : ℝ) ≤ ((A : ℝ) + 1) / (2 : ℝ) ^ u :=
    (div_le_div_iff₀ hN h2u).mpr (by exact_mod_cast hhigh_nat)
  rw [add_div, one_div] at hcast; linarith

private lemma norm_exp_two_pi_I_sub_le (a b : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))‖ ≤ 2 * Real.pi * |a - b| := by
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) =
      Complex.exp (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1 <;> congr 1 <;> (push_cast; ring)
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])

private lemma first_u_approx_general {n w u : ℕ} (hw : w ∈ weightRange n) (hu1 : 1 ≤ u)
    (hun : u ≤ n) :
    ‖sliceExpectationChar n w - sliceExpectationTruncated n w u‖ ≤
      2 * Real.pi * (2 : ℝ) ^ (-(u : ℤ)) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  have hc_pos : (0 : ℝ) < ((hammingSlice n w).card : ℝ) :=
    Nat.cast_pos.mpr (hammingSlice_nonempty hw).card_pos
  rw [sliceExpectationChar_def, sliceExpectationTruncated_def, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ x ∈ hammingSlice n w,
      ‖addCharN x - Complex.exp (2 * Real.pi * Complex.I * (truncatedFrac n u x : ℂ))‖ ≤
        2 * Real.pi * (2 : ℝ) ^ (-(u : ℤ)) := fun x _ ↦ by
    have hb := val_div_modulus_sub_truncatedFrac_bounds hn1 hu1 hun x
    rw [addCharN_def, show 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (modulus n : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℝ) / (modulus n : ℝ) : ℝ) : ℂ) by
        push_cast; rw [mul_div_assoc]]
    exact (norm_exp_two_pi_I_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hb.1]; exact hb.2) (by positivity))
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
    (by positivity)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hc_pos.ne'])

private noncomputable def biasProbW (n w : ℕ) : ℝ := (w : ℝ) / (n : ℝ)

private noncomputable def iidTruncatedExpectationW (n w u : ℕ) : ℂ :=
  ((n ^ u : ℕ) : ℂ)⁻¹ * ∑ f : Fin u → Fin n, Complex.exp (2 * Real.pi * Complex.I *
    (∑ j : Fin u, (if (f j).val < w then (1 : ℝ) else 0) *
      (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ))

private noncomputable def idealProductW (n w u : ℕ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 u, (((1 - biasProbW n w : ℝ) : ℂ) +
    (biasProbW n w : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j))

private lemma card_fin_ltW {n w : ℕ} (hw : w ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ k.val < w)).card = w := by
  conv_rhs => rw [← Finset.card_range w]
  exact Finset.card_bij (fun k _ ↦ k.val)
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

private lemma iidTruncatedExpectationW_eq_idealProductW {n w u : ℕ} (hn : 1 ≤ n) (hw : w ≤ n) :
    iidTruncatedExpectationW n w u = idealProductW n w u := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iidTruncatedExpectationW]; simp_rw [Finset.mul_sum, Complex.exp_sum]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin u) (k : Fin n) ↦
    Complex.exp (2 * Real.pi * Complex.I * (Complex.ofReal (if k.val < w then (1 : ℝ) else 0) *
        Complex.ofReal 2 ^ (-((j.val + 1 : ℕ) : ℤ))))),
    show ((n ^ u : ℕ) : ℂ)⁻¹ = ∏ _j : Fin u, (n : ℂ)⁻¹ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, Nat.cast_pow],
    ← Finset.prod_mul_distrib, idealProductW]
  refine Finset.prod_bij (fun (j : Fin u) _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun m hm ↦ ⟨⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩, Finset.mem_univ _,
      by dsimp; rw [Finset.mem_Icc] at hm; omega⟩) (fun j _ ↦ ?_)
  set S₁ := Finset.univ.filter (fun k : Fin n ↦ k.val < w)
  set S₀ := Finset.univ.filter (fun k : Fin n ↦ ¬ k.val < w)
  have hc1 : S₁.card = w := card_fin_ltW hw
  have hc0 : S₀.card = n - w := by
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun k : Fin n ↦ k.val < w)
    rw [Finset.card_univ, Fintype.card_fin] at hp; dsimp [S₁, S₀] at hc1 ⊢; omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : Fin n ↦ k.val < w)]
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ (j.val + 1))
  have hs1 : ∑ k ∈ S₁, Complex.exp (2 * Real.pi * Complex.I *
      ((if k.val < w then (1 : ℝ) else 0) *
        (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ)) = (w : ℂ) * q := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ q) (fun k hk ↦ by
      simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte, Complex.ofReal_one, one_mul,
        Complex.ofReal_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv, q]),
      Finset.sum_const, hc1, nsmul_eq_mul]
  have hs0 : ∑ k ∈ S₀, Complex.exp (2 * Real.pi * Complex.I *
      ((if k.val < w then (1 : ℝ) else 0) *
        (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ)) = ((n - w : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℂ))
      (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]), Finset.sum_const, hc0, nsmul_eq_mul,
      mul_one]
  rw [hs1, hs0, Nat.cast_sub hw, biasProbW]; push_cast; field_simp [hn_c]; ring

private noncomputable def bitSeqPhaseW (u : ℕ) (b : Fin u → Bool) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j : Fin u, (if b j then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℝ) : ℂ))

private lemma norm_bitSeqPhaseW (u : ℕ) (b : Fin u → Bool) : ‖bitSeqPhaseW u b‖ = 1 := by
  set r : ℝ := ∑ j : Fin u, (if b j then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ))
  rw [bitSeqPhaseW, show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
    ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * r)

private noncomputable def embImageEquivW {n u : ℕ} (g : Fin u ↪ Fin n) :
    Fin u ≃ {x : Fin n // x ∈ Finset.univ.map g} where
  toFun j := ⟨g j, Finset.mem_map_of_mem g (Finset.mem_univ j)⟩
  invFun x := (Finset.mem_map.mp x.2).choose
  left_inv j := g.injective
    (Finset.mem_map.mp (Finset.mem_map_of_mem g (Finset.mem_univ j))).choose_spec.2
  right_inv x := Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2

private lemma sum_slice_truncated_eq_sum_powersetCardW {n u w : ℕ} (hw : w ∈ weightRange n)
    (hun : u ≤ n) :
    ∑ x ∈ hammingSlice n w, Complex.exp (2 * Real.pi * Complex.I * (truncatedFrac n u x : ℂ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        bitSeqPhaseW u (fun j : Fin u ↦ decide (Fin.castLE hun j ∈ S)) := by
  have hwn : w < n := mem_weightRange.mp hw; have hn1 : 1 ≤ n := by omega
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn1⟩
  let bitPos : Fin n ↪ ℕ := ⟨fun k ↦ n - 1 - k.val,
    fun a b h ↦ Fin.ext (by have := a.isLt; have := b.isLt; dsimp at h; omega)⟩
  have hsum_lt : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
      Finset.equivBitIndices.symm (S.map bitPos) < modulus n := fun S hS ↦ by
    have hcard : (S.map bitPos).card = w := by simp [(Finset.mem_powersetCard.mp hS).2]
    have hsub : S.map bitPos ⊆ Finset.range n := fun m hm ↦ by
      rcases Finset.mem_map.mp hm with ⟨k, _, rfl⟩
      rw [Finset.mem_range]; change n - 1 - k.val < n; omega
    obtain ⟨i, hi_m, hi_nm⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ by have hc := congrArg Finset.card heq; simp [hcard] at hc; omega⟩)
    have hfull : ∑ j ∈ Finset.range n, 2 ^ j = modulus n := by
      change Finset.equivBitIndices.symm (Finset.range n) = modulus n
      rw [← Finset.equivBitIndices_two_pow_sub_one n,
        Finset.equivBitIndices.symm_apply_apply, modulus_def]
    simpa [hfull] using Finset.sum_lt_sum_of_subset hsub hi_m hi_nm (Nat.two_pow_pos i)
      (fun _ _ _ ↦ Nat.zero_le _)
  let toSlice (S : Finset (Fin n)) : ResidueRing n :=
    ((Finset.equivBitIndices.symm (S.map bitPos) : ℕ) : ResidueRing n)
  have hinj : Set.InjOn toSlice ((Finset.univ : Finset (Fin n)).powersetCard w) :=
    fun S₁ hS₁ S₂ hS₂ heq ↦ Finset.map_injective bitPos (Finset.equivBitIndices.symm.injective
      (by have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (hsum_lt S₁ hS₁),
            ZMod.val_natCast_of_lt (hsum_lt S₂ hS₂)] at hv))
  have himg :
      ((Finset.univ : Finset (Fin n)).powersetCard w).image toSlice = hammingSlice n w := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨S, hS, rfl⟩
      rw [mem_hammingSlice_iff hn1, hammingWeight_def, ZMod.val_natCast_of_lt (hsum_lt S hS),
        Nat.popcount_def, Finset.equivBitIndices.apply_symm_apply, Finset.card_map]
      exact (Finset.mem_powersetCard.mp hS).2
    · rw [Finset.card_image_of_injOn hinj, card_hammingSlice hw, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
  rw [← himg, Finset.sum_image hinj]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [bitSeqPhaseW]; congr 3; rw [truncatedFrac_def]
  refine Finset.sum_bij (fun m hm ↦ (⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin u))
    (fun _ _ ↦ Finset.mem_univ _) (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have h1 : m₁ - 1 = m₂ - 1 := congrArg Fin.val h; rw [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun (j : Fin u) _ ↦ ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
    (fun m hm ↦ ?_)
  rw [Finset.mem_Icc] at hm; rw [show m - 1 + 1 = m by omega]; congr 1
  rw [msbBit_def, ZMod.val_natCast_of_lt (hsum_lt S hS), show n - m =
    bitPos (Fin.castLE hun ⟨m - 1, by omega⟩) by
      change n - m = n - 1 - (Fin.castLE hun ⟨m - 1, by omega⟩).val
      rw [Fin.val_castLE]; dsimp; omega]
  change ((if (∑ i ∈ S.map bitPos, 2 ^ i).testBit (bitPos (Fin.castLE hun ⟨m - 1, by omega⟩))
    then 1 else 0 : ℕ) : ℝ) = _
  simp only [Nat.testBit_sum_two_pow, Finset.mem_map', decide_eq_true_eq]; split_ifs <;> norm_num

private lemma pow_le_descFactorial_add_choose_twoW {n u : ℕ} (hu1 : 1 ≤ u) (hun : u ≤ n) :
    n ^ u ≤ n.descFactorial u + u.choose 2 * n ^ (u - 1) := by
  induction u, hu1 using Nat.le_induction with
  | base => simp
  | succ u hu1 ih =>
    have hu_le : u ≤ n := by omega
    have hmul := Nat.mul_le_mul_right n (ih hu_le)
    rw [Nat.add_mul, ← pow_succ, Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel hu1,
      show n.descFactorial u * n = n.descFactorial (u + 1) + u * n.descFactorial u by
        rw [Nat.descFactorial_succ, ← Nat.add_mul, Nat.sub_add_cancel hu_le, mul_comm]] at hmul
    have hdesc_le := Nat.mul_le_mul_left u (Nat.descFactorial_le_pow n u)
    have hch : (u + 1).choose 2 = u.choose 2 + u := by
      have := Nat.choose_succ_succ u 1; simp at this; omega
    calc n ^ (u + 1) ≤ n.descFactorial (u + 1) + u * n ^ u + u.choose 2 * n ^ u := by omega
      _ = n.descFactorial (u + 1) + (u + 1).choose 2 * n ^ u := by rw [hch]; ring

private lemma iid_u_approx_general {n w u : ℕ} (hw : w ∈ weightRange n) (hu1 : 1 ≤ u)
    (hun : u ≤ n) :
    ‖sliceExpectationTruncated n w u - iidTruncatedExpectationW n w u‖ ≤
      (u : ℝ) ^ 2 * (n : ℝ)⁻¹ := by
  classical
  have hwn : w ≤ n := (mem_weightRange.mp hw).le
  set P := (Finset.univ : Finset (Fin n)).powersetCard w
  set S₀ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < w)
  set Inj := Finset.univ.filter (fun f : Fin u → Fin n ↦ Function.Injective f)
  set NonInj := Finset.univ.filter (fun f : Fin u → Fin n ↦ ¬ Function.Injective f)
  let embToFn : (Fin u ↪ Fin n) ↪ (Fin u → Fin n) := ⟨fun f ↦ f, DFunLike.coe_injective⟩
  have hInj_map : Finset.univ.map embToFn = Inj := by
    ext f; simp only [Inj, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
      embToFn, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.injective, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  have hemb_card : Fintype.card (Fin u ↪ Fin n) = n.descFactorial u := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hInj_card : Inj.card = n.descFactorial u := by
    rw [← hInj_map, Finset.card_map, Finset.card_univ, hemb_card]
  have hpart_card : Inj.card + NonInj.card = n ^ u := by
    simpa [Inj, NonInj, Fintype.card_pi] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin u → Fin n))) (p := Function.Injective)
  have hNonInj_le : NonInj.card ≤ u.choose 2 * n ^ (u - 1) := by
    have := pow_le_descFactorial_add_choose_twoW hu1 hun; rw [hInj_card] at hpart_card; omega
  have hrow : ∀ f : Fin u ↪ Fin n, ∑ S ∈ P, bitSeqPhaseW u (fun j ↦ decide (f j ∈ S)) =
      ∑ S ∈ P, bitSeqPhaseW u (fun j ↦ decide (Fin.castLE hun j ∈ S)) := fun f ↦ by
    let e₀ := Fin.castLEEmb hun
    let τ : Equiv.Perm (Fin n) := ((embImageEquivW e₀).symm.trans (embImageEquivW f)).extendSubtype
    have hτ : ∀ j : Fin u, τ (Fin.castLE hun j) = f j := fun j ↦ by
      change ((embImageEquivW e₀).symm.trans (embImageEquivW f)).extendSubtype
        (embImageEquivW e₀ j).1 = f j
      rw [Equiv.extendSubtype_apply_of_mem _ _ (embImageEquivW e₀ j).2]
      change ((embImageEquivW f) ((embImageEquivW e₀).symm (embImageEquivW e₀ j))).1 = f j
      rw [Equiv.symm_apply_apply]; rfl
    symm; refine Finset.sum_bij (fun S _ ↦ S.map τ.toEmbedding)
      (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.card_map _).trans (Finset.mem_powersetCard.mp hS).2⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective τ.toEmbedding h)
      (fun T hT ↦ ⟨T.map τ.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.card_map _).trans (Finset.mem_powersetCard.mp hT).2⟩, by
        ext x; simp [Equiv.toEmbedding]⟩)
      (fun S _ ↦ by congr 1; ext j; simp [← hτ j])
  have hcol : ∀ S ∈ P, ∑ f : Fin u ↪ Fin n, bitSeqPhaseW u (fun j ↦ decide (f j ∈ S)) =
      ∑ f : Fin u ↪ Fin n, bitSeqPhaseW u (fun j ↦ decide ((f j).val < w)) := fun S hS ↦ by
    let e := Finset.equivOfCardEq ((Finset.mem_powersetCard.mp hS).2.trans (card_fin_ltW hwn).symm)
    let σ : Equiv.Perm (Fin n) := e.extendSubtype
    have hσ : ∀ y : Fin n, σ.symm y ∈ S ↔ y.val < w := fun y ↦ by
      have hm : ∀ x, σ x ∈ S₀ ↔ x ∈ S := fun x ↦
        ⟨fun h ↦ by_contra fun hx ↦ e.extendSubtype_not_mem x hx h, e.extendSubtype_mem x⟩
      rw [← hm, σ.apply_symm_apply]; simp [S₀]
    symm; refine Fintype.sum_equiv
      { toFun := fun f ↦ f.trans σ.symm.toEmbedding, invFun := fun f ↦ f.trans σ.toEmbedding
        left_inv := fun f ↦ by ext j; simp, right_inv := fun f ↦ by ext j; simp } _ _ fun f ↦ ?_
    congr 1; ext j; simp [hσ]
  have hdbl := Finset.sum_comm (s := (Finset.univ : Finset (Fin u ↪ Fin n))) (t := P)
    (f := fun f S ↦ bitSeqPhaseW u (fun j ↦ decide (f j ∈ S)))
  rw [Finset.sum_congr rfl (fun f _ ↦ hrow f), Finset.sum_const, Finset.card_univ, hemb_card,
    nsmul_eq_mul, Finset.sum_congr rfl hcol, Finset.sum_const,
    show P.card = n.choose w by simp [P], nsmul_eq_mul] at hdbl
  have hchoose_ne : ((n.choose w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hwn).ne'
  have hInj_eq : ∑ f ∈ Inj, bitSeqPhaseW u (fun j ↦ decide ((f j).val < w)) =
      (n.descFactorial u : ℂ) * sliceExpectationTruncated n w u := by
    rw [← hInj_map, Finset.sum_map, sliceExpectationTruncated_def, card_hammingSlice hw,
      sum_slice_truncated_eq_sum_powersetCardW hw hun]
    apply mul_left_cancel₀ hchoose_ne; dsimp [P, embToFn] at hdbl ⊢; rw [← hdbl]; field_simp
  have hnu_c : ((n ^ u : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero u (by omega))
  have hiid_eq : iidTruncatedExpectationW n w u = ((n ^ u : ℕ) : ℂ)⁻¹ *
      ((n.descFactorial u : ℂ) * sliceExpectationTruncated n w u +
        ∑ f ∈ NonInj, bitSeqPhaseW u (fun j ↦ decide ((f j).val < w))) := by
    rw [iidTruncatedExpectationW, ← hInj_eq]; congr 1
    have hterm : ∀ f : Fin u → Fin n, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin u, (if (f j).val < w then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ)) =
        bitSeqPhaseW u (fun j ↦ decide ((f j).val < w)) := fun f ↦ by
      rw [bitSeqPhaseW]; congr 2; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [decide_eq_true_eq]
    simp_rw [hterm]; exact (Finset.sum_filter_add_sum_filter_not _ Function.Injective _).symm
  have hdiff : sliceExpectationTruncated n w u - iidTruncatedExpectationW n w u =
      ((n ^ u : ℕ) : ℂ)⁻¹ * ((NonInj.card : ℂ) * sliceExpectationTruncated n w u -
        ∑ f ∈ NonInj, bitSeqPhaseW u (fun j ↦ decide ((f j).val < w))) := by
    have hc_part : (n.descFactorial u : ℂ) + (NonInj.card : ℂ) = ((n ^ u : ℕ) : ℂ) := by
      exact_mod_cast (hInj_card ▸ hpart_card)
    apply mul_left_cancel₀ hnu_c
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hnu_c, one_mul, hiid_eq, ← mul_assoc,
      mul_inv_cancel₀ hnu_c, one_mul, ← hc_part]; ring
  have hslice_norm : ‖sliceExpectationTruncated n w u‖ ≤ 1 := by
    have hc_pos : (0 : ℝ) < ((hammingSlice n w).card : ℝ) :=
      Nat.cast_pos.mpr (hammingSlice_nonempty hw).card_pos
    rw [sliceExpectationTruncated_def, sum_slice_truncated_eq_sum_powersetCardW hw hun,
      norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)).trans
      (inv_mul_cancel₀ hc_pos.ne').le
    simp_rw [norm_bitSeqPhaseW]; rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, card_hammingSlice hw, nsmul_eq_mul, mul_one]
  have htri : ‖(NonInj.card : ℂ) * sliceExpectationTruncated n w u -
      ∑ f ∈ NonInj, bitSeqPhaseW u (fun j ↦ decide ((f j).val < w))‖ ≤ 2 * (NonInj.card : ℝ) := by
    have hN_norm : ‖∑ f ∈ NonInj, bitSeqPhaseW u (fun j ↦ decide ((f j).val < w))‖ ≤ NonInj.card :=
      (norm_sum_le _ _).trans (by simp_rw [norm_bitSeqPhaseW]; simp)
    refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg NonInj.card) hslice_norm]
  have h2card : 2 * (NonInj.card : ℝ) ≤ (u : ℝ) ^ 2 * (n : ℝ) ^ (u - 1) := by
    have hch2 : 2 * u.choose 2 ≤ u ^ 2 := by
      rw [Nat.choose_two_right, pow_two]
      exact (Nat.mul_div_le (u * (u - 1)) 2).trans (Nat.mul_le_mul_left u (Nat.sub_le u 1))
    exact_mod_cast (Nat.mul_le_mul_left 2 hNonInj_le).trans
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hch2)
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (htri.trans h2card) (by positivity)).trans_eq ?_
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_pow, show (n : ℝ) ^ u = (n : ℝ) ^ (u - 1) * (n : ℝ) by
    rw [← pow_succ, Nat.sub_add_cancel hu1]]
  field_simp [hn_r, pow_ne_zero (u - 1) hn_r]

private lemma euler_cos_prodW {u : ℕ} (hu1 : 1 ≤ u) :
    (2 : ℝ) ^ (u - 1) * Real.sin (Real.pi / (2 : ℝ) ^ u) *
      ∏ j ∈ Finset.Icc 2 u, Real.cos (Real.pi / (2 : ℝ) ^ j) = 1 := by
  induction u, hu1 using Nat.le_induction with
  | base => simp [Real.sin_pi_div_two]
  | succ u hu1 ih =>
    have hins : Finset.Icc 2 (u + 1) = insert (u + 1) (Finset.Icc 2 u) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsin : Real.sin (Real.pi / (2 : ℝ) ^ u) =
        2 * Real.sin (Real.pi / (2 : ℝ) ^ (u + 1)) * Real.cos (Real.pi / (2 : ℝ) ^ (u + 1)) := by
      rw [← Real.sin_two_mul]; congr 1; rw [pow_succ]; ring
    rw [hins, Finset.prod_insert (by simp), Nat.add_sub_cancel,
      show (2 : ℝ) ^ u = (2 : ℝ) ^ (u - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hu1]]
    linear_combination ih - (2 : ℝ) ^ (u - 1) * (∏ j ∈ Finset.Icc 2 u,
      Real.cos (Real.pi / (2 : ℝ) ^ j)) * hsin

private lemma idealProductW_lower_bound {n w u : ℕ} {a : ℝ} (hn : 1 ≤ n)
    (hu1 : 1 ≤ u) (hwin : (n : ℝ) / 2 + a * Real.sqrt n ≤ (w : ℝ)) :
    (2 / Real.pi) * |1 - 2 * biasProbW n w| ≤ ‖idealProductW n w u‖ ∧
      2 * a * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |1 - 2 * biasProbW n w| := by
  set p := biasProbW n w; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcos_nn : ∀ j ∈ Finset.Icc 2 u, 0 ≤ Real.cos (Real.pi / (2 : ℝ) ^ j) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := (pow_one (2 : ℝ)).symm.le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hpos : 0 ≤ Real.pi / (2 : ℝ) ^ j := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2j⟩
  constructor
  · have hins : Finset.Icc 1 u = insert 1 (Finset.Icc 2 u) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [idealProductW, hins, Finset.prod_insert (by simp), norm_mul, norm_prod]
    have hj1 : ‖((1 - p : ℝ) : ℂ) +
        (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ 1)‖ = |1 - 2 * p| := by
      rw [pow_one, show 2 * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I, show ((1 - p : ℝ) : ℂ) + (p : ℂ) * (-1) = ((1 - 2 * p : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    have hj_ge2 : ∀ j ∈ Finset.Icc 2 u, Real.cos (Real.pi / (2 : ℝ) ^ j) ≤
        ‖((1 - p : ℝ) : ℂ) +
          (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j)‖ := fun j hj ↦ by
      set α : ℝ := Real.pi / (2 : ℝ) ^ j
      set z : ℂ :=
        ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j)
      have hz_nsq : Complex.normSq z =
          (1 - p + p * Real.cos (2 * α)) ^ 2 + (p * Real.sin (2 * α)) ^ 2 := by
        have hexp : Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j) =
            (Real.cos (2 * α) : ℂ) + (Real.sin (2 * α) : ℂ) * Complex.I := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ j = ((2 * α : ℝ) : ℂ) * Complex.I by
            dsimp [α]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rw [show z = ((1 - p + p * Real.cos (2 * α) : ℝ) : ℂ) +
          ((p * Real.sin (2 * α) : ℝ) : ℂ) * Complex.I by dsimp [z]; rw [hexp]; push_cast; ring,
          Complex.normSq_add_mul_I]
      rw [Complex.norm_def, ← Real.sqrt_sq (show 0 ≤ Real.cos α from hcos_nn j hj)]
      apply Real.sqrt_le_sqrt; rw [hz_nsq, mul_pow, Real.sin_sq, Real.cos_two_mul]
      have hid : (1 - p + p * (2 * Real.cos α ^ 2 - 1)) ^ 2 +
          p ^ 2 * (1 - (2 * Real.cos α ^ 2 - 1) ^ 2) - Real.cos α ^ 2 =
          ((2 * p - 1) * Real.sin α) ^ 2 := by
        linear_combination -((2 * p - 1) ^ 2) * (Real.sin_sq_add_cos_sq α)
      linarith [sq_nonneg ((2 * p - 1) * Real.sin α)]
    have hsin_le : (2 : ℝ) ^ (u - 1) * Real.sin (Real.pi / (2 : ℝ) ^ u) ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)).trans_eq (by
        rw [show (2 : ℝ) ^ u = (2 : ℝ) ^ (u - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hu1]]
        field_simp [pow_ne_zero (u - 1) (by norm_num : (2 : ℝ) ≠ 0)])
    have hprod_pi : 2 / Real.pi ≤ ∏ j ∈ Finset.Icc 2 u, Real.cos (Real.pi / (2 : ℝ) ^ j) := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith [euler_cos_prodW hu1, mul_le_mul_of_nonneg_left hsin_le (Finset.prod_nonneg hcos_nn)]
    rw [hj1, mul_comm (2 / Real.pi)]
    exact mul_le_mul_of_nonneg_left
      (hprod_pi.trans (Finset.prod_le_prod₀ hcos_nn hj_ge2)) (abs_nonneg _)
  · have hnum : 2 * a * Real.sqrt n ≤ 2 * (w : ℝ) - n := by linarith
    have hrpow : Real.sqrt n / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← sqrt_rpow_neg_half, div_eq_mul_inv]; field_simp [hn_pos.ne']
      linarith [Real.mul_self_sqrt hn_pos.le]
    have hd := div_le_div_of_nonneg_right hnum hn_pos.le
    have hrew : (2 * (w : ℝ) - n) / (n : ℝ) = 2 * p - 1 := by
      dsimp [p]; rw [biasProbW]; field_simp [hn_pos.ne']
    exact ((show 2 * a * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 2 * a * Real.sqrt n / (n : ℝ) by
      rw [← hrpow, mul_div_assoc]).trans_le (hd.trans_eq hrew)).trans
      ((le_abs_self (2 * p - 1)).trans (by rw [abs_sub_comm]))

private lemma pow_six_le_two_powW {k : ℕ} (hk : 32 ≤ k) : k ^ 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_int : (32 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := by
      exact_mod_cast (show ((k : ℤ) + 1) ^ 6 ≤ 2 * (k : ℤ) ^ 6 by
        linarith [show (0 : ℤ) ≤ ((k : ℤ) - 32) * ((k : ℤ) ^ 5 + 26 * (k : ℤ) ^ 4 +
          817 * (k : ℤ) ^ 3 + 26124 * (k : ℤ) ^ 2 + 835953 * (k : ℤ) + 26750490) + 856015679
          by positivity])
    exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 k).symm)

private lemma hypergeom_expectation_shiftedWindow_lower (a : ℝ) (ha : 0 < a) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ w ∈ weightRange n,
      (n : ℝ) / 2 + a * Real.sqrt n ≤ (w : ℝ) →
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖sliceExpectationChar n w‖ := by
  let K₀ : ℕ := max 56 (Nat.ceil (16 / a) + 1)
  let N₀ : ℕ := max (2 ^ (K₀ + 1)) (Nat.ceil ((32 / a) ^ 2) + 1)
  refine ⟨a / 2, by positivity, N₀, fun n hn w hw hwin ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr
    (lt_of_lt_of_le (Nat.two_pow_pos (K₀ + 1)) ((le_max_left _ _).trans hn))
  set u := Nat.clog 2 n; have hpow_u : n ≤ 2 ^ u := Nat.le_pow_clog (by omega) n
  have hu_ge : K₀ + 1 ≤ u := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp
    (((le_max_left _ _).trans hn).trans hpow_u)
  have hu1 : 1 ≤ u := by omega
  set k := u - 1
  have h32_k : 32 ≤ k := le_trans (by omega : 32 ≤ 56) ((le_max_left _ _).trans (by omega : K₀ ≤ k))
  have h2k_lt : 2 ^ k < n := by
    by_contra! hle; have := (Nat.clog_le_iff_le_pow (by omega)).mpr hle; omega
  have hu_le_2k : u ≤ 2 * k := by omega
  have ha16 : 16 / a ≤ (k : ℝ) := (Nat.le_ceil (16 / a)).trans
    (by exact_mod_cast (by omega : Nat.ceil (16 / a) ≤ k))
  have ha4_lt : (4 / a) ^ 2 * (u : ℝ) ^ 4 < (n : ℝ) := by
    have h16sq : (16 / a) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ha16 2
    have hk6 : (k : ℝ) ^ 6 ≤ (2 : ℝ) ^ k := by exact_mod_cast pow_six_le_two_powW h32_k
    calc (4 / a) ^ 2 * (u : ℝ) ^ 4
        ≤ (4 / a) ^ 2 * (2 * (k : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg u) (by exact_mod_cast hu_le_2k) 4) (by positivity)
      _ = (16 / a) ^ 2 * (k : ℝ) ^ 4 := by ring
      _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h16sq (by positivity)
      _ = (k : ℝ) ^ 6 := by ring
      _ < (n : ℝ) := hk6.trans_lt (by exact_mod_cast h2k_lt)
  have hun : u ≤ n := by
    have h2k_r : u ≤ k ^ 6 := calc u ≤ 2 * k := hu_le_2k
      _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
      _ ≤ k ^ 6 := by
          rw [show k ^ 6 =
            k * k * k ^ 4 by ring]; exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) 4)
    exact h2k_r.trans ((pow_six_le_two_powW h32_k).trans h2k_lt.le)
  have herr1 : 2 * Real.pi * (2 : ℝ) ^ (-(u : ℤ)) ≤ (a / 4) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [zpow_neg, zpow_natCast, ← sqrt_rpow_neg_half]
    have hsq : (32 / a) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((32 / a) ^ 2) ≤ n))
    have h32_sq := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    refine (mul_le_mul (by linarith [Real.pi_le_four] : 2 * Real.pi ≤ 8)
      (inv_anti₀ hn_pos (by exact_mod_cast hpow_u)) (by positivity) (by positivity)).trans ?_
    rw [← div_eq_mul_inv, mul_comm (a / 4), ← div_eq_inv_mul,
      div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    have hmul := mul_le_mul_of_nonneg_left h32_sq (by positivity : 0 ≤ a / 4)
    have h32a : (a / 4) * (32 / a) = 8 := by field_simp [ha.ne']; ring
    have h8 : 8 * Real.sqrt n ≤ (a / 4) * (Real.sqrt n * Real.sqrt n) := by
      nlinarith [Real.sqrt_nonneg n]
    rwa [Real.mul_self_sqrt hn_pos.le] at h8
  have herr2 : (u : ℝ) ^ 2 * (n : ℝ)⁻¹ ≤ (a / 4) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← sqrt_rpow_neg_half, ← div_eq_mul_inv, mul_comm (a / 4), ← div_eq_inv_mul,
      div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    have hsq : ((4 / a) * (u : ℝ) ^ 2) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; linarith [show ((4 / a) * (u : ℝ) ^ 2) ^ 2 =
        (4 / a) ^ 2 * (u : ℝ) ^ 4 by ring]
    have h4u := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have h4mul := mul_le_mul_of_nonneg_left h4u (by positivity : 0 ≤ a / 4)
    have h4a : (a / 4) * ((4 / a) * (u : ℝ) ^ 2) = (u : ℝ) ^ 2 := by field_simp [ha.ne']
    nlinarith [Real.mul_self_sqrt hn_pos.le, Real.sqrt_nonneg n]
  have hid_lb := idealProductW_lower_bound (by omega : 1 ≤ n) hu1 hwin
  have hmain : a * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖idealProductW n w u‖ := by
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    calc a * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (1 / 2 : ℝ) * (2 * a * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (2 / Real.pi) * |1 - 2 * biasProbW n w| :=
          mul_le_mul h2pi hid_lb.2 (by positivity) (by positivity)
      _ ≤ ‖idealProductW n w u‖ := hid_lb.1
  have hf1 := first_u_approx_general hw hu1 hun; have hf2 := iid_u_approx_general hw hu1 hun
  rw [iidTruncatedExpectationW_eq_idealProductW (by omega) (mem_weightRange.mp hw).le] at hf2
  have h1 := norm_sub_le (sliceExpectationChar n w)
    (sliceExpectationChar n w - sliceExpectationTruncated n w u)
  have h2 := norm_sub_le (sliceExpectationTruncated n w u)
    (sliceExpectationTruncated n w u - idealProductW n w u)
  rw [sub_sub_cancel] at h1 h2; linarith

/-! ### 2. Shifted-window energy and fourth-moment optimality (`intro.tex:147--156`) -/

private lemma sum_nonzero_sliceFourier_pow_four_pos_of_mem {n w : ℕ} (hn : 3 ≤ n) (hw1 : 1 ≤ w)
    (hw : w ∈ weightRange n) :
    0 < ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 4 := by
  have hn1 : 1 ≤ n := by omega
  have hwn : w < n := mem_weightRange.mp hw
  have hN : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn1
  have hcard_pos : 0 < (hammingSlice n w).card := (hammingSlice_nonempty hw).card_pos
  have hcard_lt : (hammingSlice n w).card < modulus n := by
    rw [card_hammingSlice hw, modulus_def]
    have hsub : ({0, w, n} : Finset ℕ) ⊆ Finset.range (n + 1) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
    have hsum := Finset.sum_le_sum_of_subset hsub (f := fun k ↦ n.choose k)
    rw [Nat.sum_range_choose, Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton, Nat.choose_zero_right,
      Nat.choose_self] at hsum; omega
  have hδ0 : 0 < sliceDensity n w := by
    rw [sliceDensity_def, setDensity_def]; exact div_pos (Nat.cast_pos.mpr hcard_pos) hN
  have hδ1 : sliceDensity n w < 1 := by
    rw [sliceDensity_def, setDensity_def, div_lt_one hN]; exact_mod_cast hcard_lt
  have hp := sum_norm_setFourier_sq hn1 (hammingSlice n w)
  rw [sum_residueUniv_eq_add_sum_nonzeroResidues hn1, ← sliceDensity_def,
    ← sliceFourier_apply, sliceFourier_zero hn1 w, Complex.norm_of_nonneg hδ0.le] at hp
  have hsq_pos : 0 < ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 2 := by
    simp_rw [sliceFourier_apply]; nlinarith
  obtain ⟨t, ht, htnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsq_pos.ne'
  exact lt_of_lt_of_le
    (pow_pos (norm_pos_iff.mpr fun h0 ↦ htnz (by rw [h0, norm_zero]; norm_num)) 4)
    (Finset.single_le_sum (f := fun y ↦ ‖sliceFourier n w y‖ ^ 4) (fun _ _ ↦ by positivity) ht)

/-- Shifted-window two-sided fourth-moment optimality (`intro.tex`, lines 147--156):
for any fixed `0 < a < b`, uniformly over `n ≥ 3` and `w ∈ W` with
`n / 2 + a √n ≤ w ≤ n / 2 + b √n`, `∑_{t ≠ 0} ‖Ŝ_w(t)‖^4 ≍_{a,b} n^{-3}`. -/
theorem nonzero_fourth_moment_shiftedWindow_asymp (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      (n : ℝ) / 2 + a * Real.sqrt n ≤ (w : ℝ) → (w : ℝ) ≤ (n : ℝ) / 2 + b * Real.sqrt n →
      c₁ * (n : ℝ) ^ (-3 : ℝ) ≤ ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 4 ∧
      ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 4 ≤ c₂ * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨ce, hce, N₀, hN₀⟩ := hypergeom_expectation_shiftedWindow_lower a ha
  obtain ⟨cb, hcb, _, _, hdens⟩ := sliceDensity_centralWindow_asymp b
  obtain ⟨c₂, hc₂, hup⟩ := nonzero_fourth_moment_upper
  set M := max 4 N₀
  let S_fin : Finset ((_ : ℕ) × ℕ) := (Finset.Ico 3 M).sigma fun n ↦ Finset.Ico 1 n
  have hS_ne : S_fin.Nonempty := ⟨⟨3, 2⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le (by norm_num) (le_max_left 4 N₀)⟩,
      Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  let ratio (p : (_ : ℕ) × ℕ) : ℝ :=
    (∑ t ∈ nonzeroResidues p.1, ‖sliceFourier p.1 p.2 t‖ ^ 4) / (p.1 : ℝ) ^ (-3 : ℝ)
  let c_fin : ℝ := S_fin.inf' hS_ne ratio
  have hc_fin : 0 < c_fin := (Finset.lt_inf'_iff hS_ne).mpr fun p hp_mem ↦ by
    rcases Finset.mem_sigma.mp hp_mem with ⟨hp1, hp2⟩
    rcases Finset.mem_Ico.mp hp1 with ⟨hp3, _⟩; rcases Finset.mem_Ico.mp hp2 with ⟨hpw1, hpwn⟩
    exact div_pos
      (sum_nonzero_sliceFourier_pow_four_pos_of_mem hp3 hpw1 (mem_weightRange.mpr hpwn))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  let c₁ : ℝ := min ((cb * ce) ^ 4) c_fin
  refine ⟨c₁, lt_min (by positivity) hc_fin, c₂, hc₂, fun n hn3 w hw hlow_w hup_w ↦ ?_⟩
  refine ⟨?_, hup n hn3 w hw⟩
  by_cases hnM : n < M
  · have hw1 : 1 ≤ w := by
      have h1 : (1 : ℝ) < (w : ℝ) := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have : 0 ≤ a * Real.sqrt n := mul_nonneg ha.le (Real.sqrt_nonneg n); linarith
      exact_mod_cast h1.le
    have hmem : (⟨n, w⟩ : (_ : ℕ) × ℕ) ∈ S_fin := Finset.mem_sigma.mpr
      ⟨Finset.mem_Ico.mpr ⟨hn3, hnM⟩, Finset.mem_Ico.mpr ⟨hw1, mem_weightRange.mp hw⟩⟩
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)).mp
      ((min_le_right _ _).trans (Finset.inf'_le ratio hmem))
  · push Not at hnM
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hwin : |(w : ℝ) - (n : ℝ) / 2| ≤ b * Real.sqrt n := by
      have h1 : 0 ≤ a * Real.sqrt n := mul_nonneg ha.le (Real.sqrt_nonneg n)
      have h2 : 0 ≤ b * Real.sqrt n := mul_nonneg (ha.trans hab).le (Real.sqrt_nonneg n)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd_lb : cb * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n.choose w : ℝ) / (modulus n : ℝ) := by
      have hsd := (hdens n hn3 w hw hwin).1
      rwa [sliceDensity_def, setDensity_def, card_hammingSlice hw] at hsd
    have hneg1 : cb * ce * (n : ℝ) ^ (-1 : ℝ) ≤ ‖sliceFourier n w (-1)‖ := by
      rw [sliceFourier_neg_one_eq hw, norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_natCast]
      have hrpow_mul : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
          (n : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      exact ((by rw [← hrpow_mul]; ring : cb * ce * (n : ℝ) ^ (-1 : ℝ) =
        (cb * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (ce * (n : ℝ) ^ (-(1 / 2 : ℝ))))).trans_le
        (mul_le_mul hd_lb (hN₀ n (by omega) w hw hlow_w) (by positivity) (by positivity))
    have hrpow4 : (n : ℝ) * ((n : ℝ) ^ (-1 : ℝ)) ^ 4 = (n : ℝ) ^ (-3 : ℝ) := by
      rw [Real.rpow_neg_one, inv_pow, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hn_pos.le, Real.rpow_natCast]; field_simp [hn_pos.ne']
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
      (by rw [← hrpow4]; ring : (cb * ce) ^ 4 * (n : ℝ) ^ (-3 : ℝ) =
        (n : ℝ) * (cb * ce * (n : ℝ) ^ (-1 : ℝ)) ^ 4)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hneg1 4) hn_pos.le).trans
        (mul_norm_sliceFourier_neg_one_pow_four_le (by omega) hw))

/-- Shifted-window two-sided additive-energy optimality (`intro.tex`, lines 147--156):
for `0 < a < b`, uniformly over `n ≥ 3` and `w ∈ W` with `n / 2 + a √n ≤ w ≤ n / 2 + b √n`,
`E(S_w) - |S_w|^4 / N ≍_{a,b} N^3 n^{-3}`. -/
theorem excess_addEnergy_shiftedWindow_asymp (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      (n : ℝ) / 2 + a * Real.sqrt n ≤ (w : ℝ) → (w : ℝ) ≤ (n : ℝ) / 2 + b * Real.sqrt n →
      c₁ * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) ≤
        (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
          ((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ) ∧
      (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
        ((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ) ≤
        c₂ * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hmom⟩ := nonzero_fourth_moment_shiftedWindow_asymp a b ha hab
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn3 w hw hlow hup ↦ ?_⟩
  have hid := addEnergy_eq_baseline_add_nonzero_fourth_moment (by omega : 1 ≤ n) (hammingSlice n w)
  simp_rw [← sliceFourier_apply] at hid; rw [hid, add_sub_cancel_left]
  obtain ⟨hm_low, hm_up⟩ := hmom n hn3 w hw hlow hup
  exact ⟨((by ring : c₁ * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) =
      (modulus n : ℝ) ^ 3 * (c₁ * (n : ℝ) ^ (-3 : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hm_low (by positivity)),
    (mul_le_mul_of_nonneg_left hm_up (by positivity)).trans_eq (by ring)⟩

/-- Large-`n` shifted-window two-sided additive-energy optimality (`intro.tex`, lines 147--156):
for `4 b^2 < n`, `n / 2 + a √n ≤ w ≤ n / 2 + b √n` automatically places `w ∈ weightRange n`
and `3 ≤ n`, yielding `E(S_w) - |S_w|^4 / N ≍_{a,b} N^3 n^{-3}`. -/
theorem excess_addEnergy_shiftedWindow_large_n (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n w : ℕ, 4 * b ^ 2 < (n : ℝ) →
      (n : ℝ) / 2 + a * Real.sqrt n ≤ (w : ℝ) → (w : ℝ) ≤ (n : ℝ) / 2 + b * Real.sqrt n →
      w ∈ weightRange n ∧
      c₁ * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) ≤
        (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
          ((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ) ∧
      (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
        ((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ) ≤
        c₂ * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hasymp⟩ := excess_addEnergy_shiftedWindow_asymp a b ha hab
  refine ⟨c₁, hc₁, c₂, hc₂, fun n w hnb hlow hup ↦ ?_⟩
  have hb_pos : 0 < b := ha.trans hab
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hnb
  have h2b_lt : 2 * b < Real.sqrt n := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg n)
    (by rw [Real.sq_sqrt hn_pos.le]; linarith)
  have hbn : b * Real.sqrt n < (n : ℝ) / 2 := by
    have hmul := mul_lt_mul_of_pos_right h2b_lt (Real.sqrt_pos.mpr hn_pos)
    rw [mul_assoc, Real.mul_self_sqrt hn_pos.le] at hmul; linarith
  have hw : w ∈ weightRange n := mem_weightRange.mpr (by exact_mod_cast (by linarith : (w : ℝ) < n))
  have hn3 : 3 ≤ n := by
    by_contra! hn2
    interval_cases n
    · norm_num at hn_pos
    · norm_num at hnb
      have hb_half : b < 1 / 2 := by nlinarith
      have hs1 : Real.sqrt 1 = 1 := by norm_num
      have h1 : (0 : ℝ) < (w : ℝ) := by
        have : 0 < a * Real.sqrt 1 := mul_pos ha (by norm_num); linarith
      have h2 : (w : ℝ) < 1 := by linarith
      have h1w : 1 ≤ w := by exact_mod_cast h1
      have hw1 : w < 1 := by exact_mod_cast h2
      omega
    · norm_num at hnb
      have hb_sq : 2 * b ^ 2 < 1 := by linarith
      have hbsqrt : b * Real.sqrt 2 < 1 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
      have h1 : (1 : ℝ) < (w : ℝ) := by
        have : 0 < a * Real.sqrt 2 := mul_pos ha (Real.sqrt_pos.mpr (by norm_num)); linarith
      have h2 : (w : ℝ) < 2 := by linarith
      have h2w : 1 < w := by exact_mod_cast h1
      have hw2 : w < 2 := by exact_mod_cast h2
      omega
  exact ⟨hw, hasymp n hn3 w hw hlow hup⟩

/-! ### 3. Mersenne-prime pointwise Parseval and Chang bounds (`intro.tex:211--215`) -/

private lemma two_le_of_prime_modulus {n : ℕ} (hp : Nat.Prime (modulus n)) : 2 ≤ n := by
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · interval_cases n <;> rw [modulus_def] at hp <;> exact absurd hp (by decide)
  · exact le_rfl
  · exact hn2.le

private noncomputable def unitOfPrimeNeZero {n : ℕ} (hp : Nat.Prime (modulus n))
    (t : ResidueRing n) (ht : t ≠ 0) : (ResidueRing n)ˣ :=
  ZMod.unitOfCoprime t.val (by
    have : NeZero (modulus n) := ⟨hp.ne_zero⟩
    exact (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.mpr ht) (ZMod.val_lt t))).symm)

private lemma coe_unitOfPrimeNeZero {n : ℕ} (hp : Nat.Prime (modulus n))
    (t : ResidueRing n) (ht : t ≠ 0) :
    ((unitOfPrimeNeZero hp t ht : (ResidueRing n)ˣ) : ResidueRing n) = t := by
  have : NeZero (modulus n) := ⟨hp.ne_zero⟩
  rw [unitOfPrimeNeZero, ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

/-- Mersenne-prime pointwise Parseval bound (`intro.tex`, lines 197, 212): when `modulus n`
is prime, `‖Ŝ_w(t)‖ ≤ √(δ_w / n)` holds for every nonzero frequency `t ≠ 0`. -/
theorem norm_sliceFourier_le_sqrt_sliceDensity_div_of_prime {n w : ℕ}
    (hp : Nat.Prime (modulus n)) (hw : w ∈ weightRange n) {t : ResidueRing n} (ht : t ≠ 0) :
    ‖sliceFourier n w t‖ ≤ Real.sqrt (sliceDensity n w / n) := by
  simpa [coe_unitOfPrimeNeZero hp t ht] using
    norm_sliceFourier_le_sqrt_sliceDensity_div hw (unitOfPrimeNeZero hp t ht)

/-- Mersenne-prime central-window Parseval bound (`intro.tex`, lines 211--212): when `modulus n`
is prime, `‖Ŝ_w(t)‖ ≤ c * n^{-3/4}` holds for every `w ∈ W` in the central window and every
`t ≠ 0` (including `n = 2`, where `modulus 2 = 3` is prime). -/
theorem norm_sliceFourier_le_centralWindow_parseval_of_prime (C : ℝ) :
    ∃ c > 0, ∀ n : ℕ, Nat.Prime (modulus n) → ∀ w ∈ weightRange n,
      |(w : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n → ∀ t : ResidueRing n, t ≠ 0 →
      ‖sliceFourier n w t‖ ≤ c * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨c₀, hc₀, hparseval⟩ := norm_sliceFourier_le_centralWindow_parseval C
  refine ⟨max c₀ 2, by positivity, fun n hp w hw hwin t ht ↦ ?_⟩
  have hn2 := two_le_of_prime_modulus hp
  by_cases hn3 : 3 ≤ n
  · simpa [coe_unitOfPrimeNeZero hp t ht] using
      (hparseval n hn3 w hw hwin (unitOfPrimeNeZero hp t ht)).trans
        (mul_le_mul_of_nonneg_right (le_max_left c₀ 2) (by positivity))
  · have hn_eq : n = 2 := by omega
    subst hn_eq
    have hdens_le : sliceDensity 2 w ≤ 1 := by
      rw [sliceDensity_def, setDensity_def, div_le_one (modulus_cast_pos (by omega))]
      exact_mod_cast (Finset.card_le_card fun _ _ ↦ mem_residueUniv (by omega) _).trans_eq
        (card_residueUniv (by omega))
    have hnorm_le : ‖sliceFourier 2 w t‖ ≤ 1 :=
      (norm_sliceFourier_le_sqrt_sliceDensity_div_of_prime hp hw ht).trans
        (Real.sqrt_le_one.mpr (by linarith))
    have hrpow_ge : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num
      rw [h1]; exact Real.one_le_rpow (by norm_num) (by norm_num)
    exact hnorm_le.trans (hrpow_ge.trans (mul_le_mul_of_nonneg_right (le_max_right c₀ 2)
      (by positivity)))

/-- Mersenne-prime pointwise Chang bound (`intro.tex`, lines 207--208, 212): when `modulus n`
is prime, `‖Ŝ_w(t)‖ ≤ δ_w * √(2 * log(1 / δ_w) / (n - 1))` holds for every `t ≠ 0`. -/
theorem norm_sliceFourier_le_chang_of_prime {n w : ℕ} (hp : Nat.Prime (modulus n))
    (hw : w ∈ weightRange n) {t : ResidueRing n} (ht : t ≠ 0) :
    ‖sliceFourier n w t‖ ≤
      sliceDensity n w * Real.sqrt (2 * Real.log (1 / sliceDensity n w) / ((n - 1 : ℕ) : ℝ)) := by
  simpa [coe_unitOfPrimeNeZero hp t ht] using
    norm_sliceFourier_le_chang (two_le_of_prime_modulus hp) hw (unitOfPrimeNeZero hp t ht)

/-- Mersenne-prime central-window Chang bound (`intro.tex`, lines 211--212): when `modulus n`
is prime, `‖Ŝ_w(t)‖ ≤ c * n^{-1} * √(log n)` holds for every `w ∈ W` in the central window and
every `t ≠ 0` (including `n = 2`, where `modulus 2 = 3` is prime). -/
theorem norm_sliceFourier_le_centralWindow_chang_of_prime (C : ℝ) :
    ∃ c > 0, ∀ n : ℕ, Nat.Prime (modulus n) → ∀ w ∈ weightRange n,
      |(w : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n → ∀ t : ResidueRing n, t ≠ 0 →
      ‖sliceFourier n w t‖ ≤ c * (n : ℝ) ^ (-1 : ℝ) * Real.sqrt (Real.log n) := by
  obtain ⟨c₀, hc₀, hchang⟩ := norm_sliceFourier_le_centralWindow_chang C
  refine ⟨max c₀ 4, by positivity, fun n hp w hw hwin t ht ↦ ?_⟩
  have hn2 := two_le_of_prime_modulus hp
  by_cases hn3 : 3 ≤ n
  · simpa [coe_unitOfPrimeNeZero hp t ht] using
      (hchang n hn3 w hw hwin (unitOfPrimeNeZero hp t ht)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 4) (by positivity))
          (Real.sqrt_nonneg _))
  · have hn_eq : n = 2 := by omega
    subst hn_eq
    have hdens_le : sliceDensity 2 w ≤ 1 := by
      rw [sliceDensity_def, setDensity_def, div_le_one (modulus_cast_pos (by omega))]
      exact_mod_cast (Finset.card_le_card fun _ _ ↦ mem_residueUniv (by omega) _).trans_eq
        (card_residueUniv (by omega))
    have hnorm_le : ‖sliceFourier 2 w t‖ ≤ 1 :=
      (norm_sliceFourier_le_sqrt_sliceDensity_div_of_prime hp hw ht).trans
        (Real.sqrt_le_one.mpr (by linarith))
    have hlog2 : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (2 : ℕ)) :=
      Real.le_sqrt_of_sq_le (by norm_num; linarith [Real.log_two_gt_d9])
    have hrpow_ge : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ (-1 : ℝ) * Real.sqrt (Real.log (2 : ℕ)) := by
      rw [Real.rpow_neg_one]; nlinarith
    exact hnorm_le.trans (hrpow_ge.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right c₀ 4) (by positivity)) (Real.sqrt_nonneg _)))

/-! ### 4. Joint Non-Vacuity Witness (`n = 5`, `w = 4`, `a = 1 / 2`, `b = 1`) -/

/-- Joint non-vacuity witness for shifted-window optimality and Mersenne-prime bounds at `n = 5`,
`w = 4`, `a = 1 / 2`, `b = 1`: verifies `modulus 5 = 31` is prime, `4 ∈ weightRange 5`,
`5 / 2 + (1 / 2) √5 ≤ 4 ≤ 5 / 2 + 1 √5`, and `0 < |S_4| < 31`. -/
theorem nonvacuity_shiftedWindow :
    3 ≤ (5 : ℕ) ∧ Nat.Prime (modulus 5) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    4 ∈ weightRange 5 ∧
    (5 : ℝ) / 2 + (1 / 2 : ℝ) * Real.sqrt 5 ≤ (4 : ℝ) ∧
    (4 : ℝ) ≤ (5 : ℝ) / 2 + (1 : ℝ) * Real.sqrt 5 ∧
    0 < (hammingSlice 5 4).card ∧ (hammingSlice 5 4).card < modulus 5 := by
  have hp : Nat.Prime (modulus 5) := by rw [modulus_def]; decide
  have hw : 4 ∈ weightRange 5 := by simp
  have hcard : (hammingSlice 5 4).card = 5 := by rw [card_hammingSlice hw]; decide
  have hmod : modulus 5 = 31 := by rw [modulus_def]; norm_num
  have hsqrt_le : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_ge : (3 / 2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨by omega, hp, by norm_num, by norm_num, hw, by linarith, by linarith,
    by omega, by omega⟩

end Papers.arxiv_2609_08056
