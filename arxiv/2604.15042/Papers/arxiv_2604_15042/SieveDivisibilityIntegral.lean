module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveMeasure
public import Papers.arxiv_2604_15042.SieveOneDim

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Papers.arxiv_2604_15042.CRTExpansion
import Papers.arxiv_2604_15042.LocalEulerProduct
import Papers.arxiv_2604_15042.SieveIntegral
import Papers.arxiv_2604_15042.ZetaLocalFactor

/-!
# Divisibility Measure Bound via Truncated Local Euler Integrals

Proves `\eqref{eq:sieve-divisibility-integral}` of Lemma `\label{lem:sieve-integral}` (`v3`).

## Main declarations
- `Papers.arxiv_2604_15042.eventually_sieveMeasure_dvd_integral_le`

## Formalization Notes
None.
-/

public section

open Filter Finset Gevrey MeasureTheory Real
open Set (indicator_of_mem indicator_of_notMem indicator_nonneg)
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

local notation "KP" => KParam
local notation "wP" => wParam
local notation "RP" => RParam
local notation "tB" => truncBox
local notation "cS" => complexShift
local notation "pF" => Nat.primeFactors
local notation "G₁" => oneDimEulerProduct
local notation "φ" => gevreyAutoconvFourier
local notation "φTilt" => gevreyAutoconvBumpTilted
local notation "N₁" => oneDimSieveIntegral
local notation "sLI" => sieveLocalIntegral
local notation "mP" => matchingPrimes

private abbrev PrimeGt (w : ℝ) := {p : ℕ // p.Prime ∧ w < (p : ℝ)}
private noncomputable abbrev Idx (x : ℝ) := Fin (KP x)
private noncomputable abbrev BoxDom (x : ℝ) := Idx x → ℝ × ℝ
private noncomputable abbrev logRPos (x A : ℝ) : Prop := ∀ k ∈ Icc 1 (KP x), 0 < log (RP x A k)
private noncomputable abbrev dGtW (x : ℝ) (d : ℕ) : Prop := ∀ p ∈ pF d, wP x < (p : ℝ)
private noncomputable abbrev sqPSum (w : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ w < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0
private noncomputable abbrev s1 (x A : ℝ) (tt : BoxDom x) (i : Idx x) : ℂ :=
  cS x A (i.1 + 1) (tt i).1
private noncomputable abbrev s2 (x A : ℝ) (tt : BoxDom x) (i : Idx x) : ℂ :=
  cS x A (i.1 + 1) (tt i).2
private noncomputable abbrev eLF (x A : ℝ) (kStar dStar p : ℕ) (tt : BoxDom x) : ℂ :=
  eulerLocalFactor (KP x) kStar dStar p (s1 x A tt) (s2 x A tt)
private noncomputable abbrev δ7 (x : ℝ) : ℝ := (log x) ^ (-(7 / 10 : ℝ))
private noncomputable abbrev lPr (x A : ℝ) (kStar dStar : ℕ) : ℝ :=
  ∏ k ∈ (Icc 1 (KP x)).filter (fun k ↦ (mP kStar dStar k).Nonempty), sLI x A kStar dStar k
private noncomputable abbrev GoodX (x A : ℝ) : Prop := logRPos x A ∧ 1 ≤ KP x ∧ 12 ≤ wP x ∧
  (KP x : ℝ) < wP x ∧ exp 1 ≤ x ∧ 0 ≤ A ∧ ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RP x A k
private noncomputable abbrev GoodD (x : ℝ) (dStar : ℕ) : Prop :=
  1 ≤ dStar ∧ Squarefree dStar ∧ dGtW x dStar
private lemma φ_nn (t : ℝ) : 0 ≤ φ t := gevreyAutoconvFourier_nonneg t
private lemma φ_cont : Continuous φ := continuous_gevreyAutoconvFourier
private lemma φ_int : Integrable φ := integrable_gevreyAutoconvFourier
private lemma sLI_nn {x A : ℝ} {k d m : ℕ} : 0 ≤ sLI x A k d m := sieveLocalIntegral_nonneg ..
private lemma rnn {r : ℝ} (h : 0 ≤ r) : ‖r‖ = r := by rw [Real.norm_eq_abs, abs_of_nonneg h]
private lemma cnr {r : ℝ} (h : 0 ≤ r) : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, rnn h]
private lemma mTB (x : ℝ) : MeasurableSet (tB x) := truncBox_def x ▸ measurableSet_Icc
private lemma cTB (x : ℝ) : IsCompact (tB x) := truncBox_def x ▸ isCompact_Icc
private lemma Icc_of_fin {K : ℕ} (i : Fin K) : i.1 + 1 ∈ Icc 1 K := mem_Icc.mpr ⟨by omega, i.2⟩
private lemma shift_re_nn {x A : ℝ} {k : ℕ} (hl : 0 < log (RP x A k)) (t : ℝ) :
    0 ≤ (cS x A k t).re := by rw [complexShift_re]; exact (one_div_pos.mpr hl).le
private lemma gx1 {x A : ℝ} (hx : GoodX x A) : 1 < x :=
  (one_lt_exp_iff.mpr zero_lt_one).trans_le hx.2.2.2.2.1
private lemma gL1 {x A : ℝ} (hx : GoodX x A) : 1 ≤ log x :=
  (le_log_iff_exp_le (zero_lt_one.trans (gx1 hx))).mpr hx.2.2.2.2.1
private lemma ml {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a := by positivity) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private lemma mr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c := by positivity) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private lemma norm_prod_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ} {g : ι → ℝ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ g i) : ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, g i :=
  (norm_prod s f).trans_le (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h)

/-! ### 1. Interaction Polynomial, Matching-Prime Partition, and Binomial Bound -/
section EulerAlgebra
private def qPoly {K : ℕ} (v : Fin K → ℂ) : ℂ :=
  ∑ T : Finset (Fin K), (1 - (T.card : ℂ)) * ∏ i ∈ T, v i
private lemma sum_card_mul_prod {K : ℕ} {R : Type*} [CommRing R] (v : Fin K → R) :
    (∑ T : Finset (Fin K), (T.card : R) * ∏ i ∈ T, v i) =
      ∑ i : Fin K, v i * ∏ j ∈ univ.erase i, (1 + v j) := by
  have h (i : Fin K) : v i * ∏ j ∈ univ.erase i, (1 + v j) =
      ∑ T : Finset (Fin K), if i ∈ T then ∏ j ∈ T, v j else 0 := by
    rw [prod_one_add, mul_sum, ← sum_filter]; exact sum_nbij' (insert i) (·.erase i)
      (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self ..⟩)
      (fun _ _ ↦ mem_powerset.mpr (erase_subset_erase _ (subset_univ _)))
      (fun _ hU ↦ erase_insert fun h ↦ notMem_erase i univ (mem_powerset.mp hU h))
      (fun _ hT ↦ insert_erase (mem_filter.mp hT).2)
      (fun _ hU ↦ (prod_insert fun h ↦ notMem_erase i univ (mem_powerset.mp hU h)).symm)
  rw [sum_congr rfl fun i _ ↦ h i, sum_comm]; refine sum_congr rfl fun T _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
private lemma prod_one_sub_mul_qPoly {K : ℕ} {u v : Fin K → ℂ} (hu : ∀ i, 1 - u i ≠ 0)
    (hv : ∀ i, v i = u i / (1 - u i)) : (∏ i, (1 - u i)) * qPoly v = 1 - ∑ i, u i := by
  have h1v (i) : (1 - u i) * (1 + v i) = 1 := by rw [hv i]; field_simp [hu i]; ring
  have hq : qPoly v = (∏ i, (1 + v i)) - ∑ i, v i * ∏ j ∈ univ.erase i, (1 + v j) := by
    simp_rw [qPoly, sub_mul, one_mul, sum_sub_distrib, sum_card_mul_prod]
    rw [show ∑ T : Finset (Fin K), ∏ i ∈ T, v i = ∏ i, (1 + v i) by
      simpa using (prod_one_add univ).symm]
  rw [hq, mul_sub, ← prod_mul_distrib, prod_eq_one fun i _ ↦ h1v i, mul_sum]
  exact congrArg (1 - ·) (sum_congr rfl fun i _ ↦ by
    rw [← mul_prod_erase univ (fun j ↦ 1 - u j) (mem_univ i), mul_mul_mul_comm,
      show (1 - u i) * v i = u i by rw [hv i]; field_simp [hu i], ← prod_mul_distrib,
      prod_eq_one fun j _ ↦ h1v j, mul_one])
private lemma matchingPrimes_partition_prod {K kStar dStar : ℕ} {w : ℝ} (hKw : (K : ℝ) < w)
    (hd : ∀ p ∈ pF dStar, w < (p : ℝ)) (f : Fin K → ℕ → ℂ) :
    (∏ i : Fin K, ∏ p ∈ mP kStar dStar (i.1 + 1), f i p) =
      ∏ p ∈ pF dStar, Option.elim (matchFin K kStar p) 1 (fun i ↦ f i p) := by
  have h1 : (∏ i : Fin K, ∏ p ∈ mP kStar dStar (i.1 + 1), f i p) =
      ∏ i : Fin K, ∏ p ∈ pF dStar, if matchFin K kStar p = some i then f i p else 1 := by
    refine prod_congr rfl fun i _ ↦ ?_
    rw [matchingPrimes_def, prod_filter]
    refine prod_congr rfl fun p hp ↦ ?_
    have hm := matchFin_eq_some_iff (kStar := kStar) (by exact_mod_cast hKw.trans (hd p hp)) i
    push_cast at hm ⊢
    simp only [hm]
  rw [h1, Finset.prod_comm]
  exact prod_congr rfl fun p _ ↦ by cases matchFin K kStar p <;> simp
private lemma prod_eulerLocalFactor_eq_factorized {x A : ℝ} {kStar dStar : ℕ} (hx : GoodX x A)
    (hd : GoodD x dStar) {S_Y : Finset ℕ} (hS_pr : ∀ p ∈ S_Y, p.Prime ∧ wP x < (p : ℝ))
    (hdS : pF dStar ⊆ S_Y) (tt : BoxDom x) : let w := s1 x A tt; let w' := s2 x A tt
    (∏ p ∈ S_Y, eLF x A kStar dStar p tt) = (dStar : ℂ)⁻¹ *
      (∏ i : Idx x, (∏ p ∈ S_Y, (1 - oneDimU p (w i) (w' i))) *
        ∏ p ∈ mP kStar dStar (i.1 + 1), (1 - (p : ℂ) ^ (-w i)) * (1 - (p : ℂ) ^ (-w' i))) *
      (∏ p ∈ S_Y \ pF dStar, qPoly (fun i ↦ oneDimV p (w i) (w' i))) *
      (∏ p ∈ pF dStar, ∏ i : Idx x, (1 + oneDimV p (w i) (w' i))) := by
  intro w w'; have hw4 : 4 ≤ wP x := by linarith [hx.2.2.1]
  have hne p (hp : p ∈ S_Y) (i : Idx x) : 1 - oneDimU p (w i) (w' i) ≠ 0 :=
    one_sub_oneDimU_ne_zero (hS_pr p hp).1 (by exact_mod_cast (hw4.trans_lt (hS_pr p hp).2).le)
      (shift_re_nn (hx.1 _ (Icc_of_fin i)) _) (shift_re_nn (hx.1 _ (Icc_of_fin i)) _)
  have hnd p (hp : p ∈ S_Y \ pF dStar) : eLF x A kStar dStar p tt =
      (∏ i, (1 - oneDimU p (w i) (w' i))) * qPoly (fun i ↦ oneDimV p (w i) (w' i)) := by
    dsimp only [eLF]
    rw [eulerLocalFactor_of_not_dvd fun h ↦ (mem_sdiff.mp hp).2
      (Nat.mem_primeFactors.mpr ⟨(hS_pr p (mem_sdiff.mp hp).1).1, h, (by omega : dStar ≠ 0)⟩)]
    simp_rw [← oneDimU_def]
    exact (prod_one_sub_mul_qPoly (hne p (mem_sdiff.mp hp).1) fun i ↦ oneDimV_def ..).symm
  have hd_fac p (hp : p ∈ pF dStar) : eLF x A kStar dStar p tt = (p : ℂ)⁻¹ *
      (∏ i, (1 - oneDimU p (w i) (w' i))) * Option.elim (matchFin (KP x) kStar p) 1
        (fun i ↦ (1 - (p : ℂ) ^ (-w i)) * (1 - (p : ℂ) ^ (-w' i))) *
      (∏ i, (1 + oneDimV p (w i) (w' i))) := by
    have hdvd := (Nat.mem_primeFactors.mp hp).2.1
    have h1v : (∏ i, (1 - oneDimU p (w i) (w' i))) * ∏ i, (1 + oneDimV p (w i) (w' i)) = 1 :=
      prod_mul_distrib.symm.trans (prod_eq_one fun i _ ↦ by
        rw [oneDimV_def]; field_simp [hne p (hdS hp) i]; ring)
    dsimp only [eLF]
    cases hm : matchFin (KP x) kStar p with
    | none =>
      rw [eulerLocalFactor_of_dvd_of_none hdvd hm]
      dsimp only [Option.elim]
      rw [mul_one, mul_assoc (p : ℂ)⁻¹, h1v, mul_one]
    | some i =>
      rw [eulerLocalFactor_of_dvd_of_some hdvd hm]
      dsimp only [Option.elim, w, w']
      have hre : (p : ℂ)⁻¹ * ((1 - (p : ℂ) ^ (-s1 x A tt i)) * (1 - (p : ℂ) ^ (-s2 x A tt i))) *
          ((∏ j, (1 - oneDimU p (s1 x A tt j) (s2 x A tt j))) *
            ∏ j, (1 + oneDimV p (s1 x A tt j) (s2 x A tt j))) =
          (p : ℂ)⁻¹ * (∏ j, (1 - oneDimU p (s1 x A tt j) (s2 x A tt j))) *
            ((1 - (p : ℂ) ^ (-s1 x A tt i)) * (1 - (p : ℂ) ^ (-s2 x A tt i))) *
            (∏ j, (1 + oneDimV p (s1 x A tt j) (s2 x A tt j))) := by ring
      rw [← hre, h1v, mul_one]
      ring
  rw [← prod_sdiff hdS, prod_congr rfl hnd, prod_congr rfl hd_fac]
  simp only [prod_mul_distrib, prod_inv_distrib]
  rw [show (∏ p ∈ pF dStar, (p : ℂ)) = (dStar : ℂ) from by
    have hpf := Nat.prod_primeFactors_of_squarefree hd.2.1
    calc (∏ p ∈ pF dStar, (p : ℂ)) = ((∏ p ∈ pF dStar, p : ℕ) : ℂ) := by push_cast; rfl
      _ = (dStar : ℂ) := by rw [hpf]]
  rw [show ∀ a b c d e f : ℂ, a * d * (b * c * e * f) = b * (a * c * e) * d * f from
    fun _ _ _ _ _ _ ↦ by ring, prod_sdiff hdS, Finset.prod_comm]; dsimp only [w, w']
  rw [← matchingPrimes_partition_prod (kStar := kStar) hx.2.2.2.1 hd.2.2]
  simp_rw [← prod_mul_distrib]
private lemma qPoly_abs_sum_le_one_add {K : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hKb : (K : ℝ) * b ≤ 1) :
    (∑ T : Finset (Fin K), ‖1 - (T.card : ℂ)‖ * b ^ T.card) ≤ 1 + 3 * (K : ℝ) ^ 2 * b ^ 2 := by
  cases K with
  | zero => rw [show (univ : Finset (Finset (Fin 0))) = {∅} by decide]; norm_num
  | succ m =>
    have hdiff : (∑ T : Finset (Fin (m + 1)), ‖1 - (T.card : ℂ)‖ * b ^ T.card) =
        2 + ∑ T : Finset (Fin (m + 1)), ((T.card : ℝ) - 1) * b ^ T.card := by
      rw [← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase _ (fun T : Finset (Fin (m + 1)) ↦
        ((T.card : ℝ) - 1) * b ^ T.card) (mem_univ ∅)]
      have hsub : ∑ T ∈ univ.erase (∅ : Finset (Fin (m + 1))), ‖1 - (T.card : ℂ)‖ * b ^ T.card =
          ∑ T ∈ univ.erase (∅ : Finset (Fin (m + 1))), ((T.card : ℝ) - 1) * b ^ T.card := by
        refine sum_congr rfl fun T hT ↦ ?_
        have hc : (1 : ℝ) ≤ T.card := by
          exact_mod_cast (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hT)).card_pos
        rw [show (1 : ℂ) - T.card = ((1 - (T.card : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
      rw [hsub]
      simp only [card_empty, Nat.cast_zero, sub_zero, pow_zero, mul_one, norm_one]
      ring
    have hgeom : (1 + b) ^ m - 1 ≤ (m : ℝ) * b * (1 + b) ^ m := by
      have hs : ∑ i ∈ range m, (1 + b) ^ i ≤ (m : ℝ) * (1 + b) ^ m :=
        (sum_le_sum fun i hi ↦ pow_le_pow_right₀ (by linarith) (mem_range.mp hi).le).trans_eq
          (by rw [sum_const, card_range, nsmul_eq_mul])
      have := geom_sum_mul (1 + b) m; rw [add_sub_cancel_left] at this; nlinarith [mr hs hb0]
    have hpow3 : (1 + b) ^ m ≤ 3 := ((pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp b]) m).trans_eq (exp_nat_mul b m).symm).trans
      ((exp_le_exp.mpr (by push_cast at hKb; nlinarith)).trans
        (by linarith [exp_one_lt_d9] : exp 1 ≤ 3))
    have hid : ∑ T : Finset (Fin (m + 1)), ((T.card : ℝ) - 1) * b ^ T.card =
        ((m + 1 : ℕ) : ℝ) * b * (1 + b) ^ m - (1 + b) ^ (m + 1) := by
      have hsc := sum_card_mul_prod (fun _ : Fin (m + 1) ↦ b)
      simp_rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hsc
      simp_rw [sub_mul, sum_sub_distrib, one_mul, show ∑ T : Finset (Fin (m + 1)), b ^ T.card =
        (1 + b) ^ (m + 1) by simpa [prod_const] using (prod_one_add (f := fun _ : Fin (m + 1) ↦ b)
          univ).symm, hsc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.add_sub_cancel, mul_assoc]
    have hbern := one_add_mul_le_pow (by linarith : -2 ≤ b) m
    have hmb_nn : 0 ≤ (1 + b) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast m.le_succ
    have h2 : (1 + b) ^ m - 1 ≤ ((m + 1 : ℕ) : ℝ) * b * 3 := hgeom.trans (by gcongr)
    have h3 : (m : ℝ) * b * ((1 + b) ^ m - 1) ≤
        ((m + 1 : ℕ) : ℝ) * b * (((m + 1 : ℕ) : ℝ) * b * 3) := by gcongr
    have h1 : 1 + (1 - (1 + b) ^ m) + (m : ℝ) * b * (1 + b) ^ m ≤
        1 + (m : ℝ) * b * ((1 + b) ^ m - 1) := by linarith
    have hlhs : ∑ T : Finset (Fin (m + 1)), ‖1 - (T.card : ℂ)‖ * b ^ T.card =
        1 + (1 - (1 + b) ^ m) + (m : ℝ) * b * (1 + b) ^ m := by
      rw [hdiff, hid, pow_succ]; push_cast; ring
    rw [hlhs]; push_cast at h3 ⊢; linarith
end EulerAlgebra

/-! ### 2. Euler-Product Integral Representation and Fourier Truncation Tail -/
section EulerTruncation
private lemma vp : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
private lemma RParam_le_self {x A : ℝ} (hA : 0 ≤ A) (hx1 : 1 < x) {k : ℕ} (hk1 : 1 ≤ k)
    (hkK : k ≤ KP x) : RP x A k ≤ x := (RParam_of_le hkK).symm ▸ (rpow_le_rpow_of_exponent_le hx1.le
  (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by
    exact_mod_cast hk1))) (by positivity))).trans_eq (rpow_one x)
private noncomputable def fwP (x : ℝ) (tt : BoxDom x) : ℂ :=
  ∏ i : Idx x, (φ (tt i).1 : ℂ) * (φ (tt i).2 : ℂ)
private noncomputable abbrev fwR (x : ℝ) (tt : BoxDom x) : ℝ := ∏ i : Idx x, φ (tt i).1 * φ (tt i).2
private lemma fwR_nn (x : ℝ) (tt : BoxDom x) : 0 ≤ fwR x tt :=
  prod_nonneg fun _ _ ↦ mul_nonneg (φ_nn _) (φ_nn _)
private lemma norm_fwP (x : ℝ) (tt : BoxDom x) : ‖fwP x tt‖ = fwR x tt := by
  rw [fwP, norm_prod]; exact prod_congr rfl fun _ _ ↦ by rw [norm_mul, cnr (φ_nn _), cnr (φ_nn _)]
private lemma integrable_fwR (x : ℝ) : Integrable (fwR x) := by
  have h1 : Integrable (fun q : ℝ × ℝ ↦ φ q.1 * φ q.2) := by
    rw [vp]; exact φ_int.mul_prod φ_int
  exact Integrable.fintype_prod fun _ ↦ h1
private noncomputable def eInt (x A : ℝ) (kStar dStar : ℕ) (tt : BoxDom x) : ℂ :=
  ∏' p : PrimeGt (wP x), eLF x A kStar dStar p.1 tt
private noncomputable abbrev iKer (x A : ℝ) (kStar dStar : ℕ) (tt : BoxDom x) : ℂ :=
  eInt x A kStar dStar tt * fwP x tt
private lemma exists_sieveMin_re {x A : ℝ} (hK1 : 1 ≤ KP x) (hlog : logRPos x A) (tt : BoxDom x) :
    ∃ sMin > 0, ∀ i : Idx x, sMin ≤ (s1 x A tt i).re ∧ sMin ≤ (s2 x A tt i).re := by
  obtain ⟨i₀, -, hi₀⟩ := (univ : Finset (Idx x)).exists_min_image
    (fun i ↦ 1 / log (RP x A (i.1 + 1))) ⟨⟨0, hK1⟩, mem_univ _⟩
  refine ⟨1 / log (RP x A (i₀.1 + 1)), one_div_pos.mpr (hlog _ (Icc_of_fin i₀)), fun i ↦ ?_⟩
  rw [complexShift_re, complexShift_re]; exact ⟨hi₀ i (mem_univ i), hi₀ i (mem_univ i)⟩
private lemma summable_primeGt_rpow {w sMin : ℝ} (hs : 0 < sMin) :
    Summable (fun p : PrimeGt w ↦ (p.1 : ℝ) ^ (-(1 + sMin))) :=
  ((summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + sMin)).congr fun n ↦
    (rpow_neg (Nat.cast_nonneg n) (1 + sMin)).symm).comp_injective Subtype.val_injective
private lemma norm_prime_cpow_le {w : ℝ} {p : PrimeGt w} {sMin : ℝ} {z : ℂ} (hz : sMin ≤ z.re) :
    ‖(p.1 : ℂ) ^ (-(1 + z))‖ ≤ (p.1 : ℝ) ^ (-(1 + sMin)) := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.2.1.pos)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.1.one_le)
    (by rw [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith)
private lemma multipliable_eulerLocalFactor {x A : ℝ} {kStar dStar : ℕ} (hx : GoodX x A)
    (hd : GoodD x dStar) (tt : BoxDom x) :
    Multipliable (fun p : PrimeGt (wP x) ↦ eLF x A kStar dStar p.1 tt) := by
  obtain ⟨sMin, hsMin, hw_re⟩ := exists_sieveMin_re hx.2.1 hx.1 tt
  let S_d := (pF dStar).subtype (fun p : ℕ ↦ p.Prime ∧ wP x < (p : ℝ))
  let g (p : PrimeGt (wP x)) := if p ∈ S_d then ‖eLF x A kStar dStar p.1 tt - 1‖ else 0
  rw [show (fun p : PrimeGt (wP x) ↦ eLF x A kStar dStar p.1 tt) =
    fun p ↦ 1 + (eLF x A kStar dStar p.1 tt - 1) by ext; ring]
  refine multipliable_one_add_of_summable ((((summable_primeGt_rpow hsMin).mul_left
    (3 * (KP x : ℝ))).add (summable_of_ne_finset_zero (f := g) (s := S_d) fun _ hp ↦
      ite_eq_right_iff.mpr (absurd · hp))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
  by_cases hpd : p.1 ∣ dStar
  · rw [← show g p = _ from ite_eq_left_iff.mpr fun h ↦ absurd (mem_subtype.mpr
      (Nat.mem_primeFactors.mpr ⟨p.2.1, hpd, (by omega : dStar ≠ 0)⟩)) h]
    exact le_add_of_nonneg_left (by positivity)
  · dsimp only [eLF]; rw [eulerLocalFactor_of_not_dvd hpd, sub_sub_cancel_left, norm_neg]
    refine (((norm_sum_le _ _).trans (sum_le_sum (g := fun _ ↦ 3 * (p.1 : ℝ) ^ (-(1 + sMin)))
      fun i _ ↦ ?_)).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        )).trans (le_add_of_nonneg_right (by dsimp [g]; split_ifs <;> positivity))
    have h1 := norm_prime_cpow_le (w := wP x) (p := p) (hw_re i).1
    have h2 := norm_prime_cpow_le (w := wP x) (p := p) (hw_re i).2
    have h3 : ‖(p.1 : ℂ) ^ (-(1 + s1 x A tt i + s2 x A tt i))‖ ≤
        (p.1 : ℝ) ^ (-(1 + sMin)) := by
      rw [add_assoc 1 (s1 x A tt i) (s2 x A tt i)]
      exact norm_prime_cpow_le (w := wP x) (p := p)
        (by rw [Complex.add_re]; linarith [hsMin, (hw_re i).1, (hw_re i).2])
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans (by linarith)
private lemma sieveMainTerm_eq_integral_eulerInt (x A : ℝ) (hx : GoodX x A)
    (h8Kw : 8 * (KP x : ℝ) ≤ wP x) (kStar dStar : ℕ) (hd : GoodD x dStar)
    (hdP : Nat.Coprime dStar (primorialW x)) :
    (sieveMainTerm φTilt x A kStar dStar : ℂ) = ∫ tt : BoxDom x, iKer x A kStar dStar tt := by
  rw [sieveMainTerm_eq_integral_normEuler x A hx.2.1 hx.2.2.2.1 (by linarith [hx.2.2.1]) h8Kw
    hx.2.2.2.2.2.2 hx.1 kStar dStar hd.1 hd.2.1 hdP]
  refine integral_congr_ae (Eventually.of_forall fun tt ↦ ?_); dsimp only [iKer, eInt, eLF]
  obtain ⟨sMin, hsMin, hw_re⟩ := exists_sieveMin_re hx.2.1 hx.1 tt
  let w := s1 x A tt; let w' := s2 x A tt
  let f i (p : PrimeGt (wP x)) : ℂ := (1 - (p.1 : ℂ) ^ (-(1 + w i + w' i))) /
    ((1 - (p.1 : ℂ) ^ (-(1 + w i))) * (1 - (p.1 : ℂ) ^ (-(1 + w' i))))
  have hfac (i : Idx x) : Multipliable (f i) := by
    rw [show f i = fun p ↦ 1 + (f i p - 1) by ext p; ring]
    refine multipliable_one_add_of_summable (((summable_primeGt_rpow hsMin).mul_left
      16).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    set a := (p.1 : ℂ) ^ (-(1 + w i)); set b := (p.1 : ℂ) ^ (-(1 + w' i))
    set c := (p.1 : ℂ) ^ (-(1 + w i + w' i))
    have hr : (p.1 : ℝ) ^ (-(1 + sMin)) ≤ 1 / 2 := (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast p.2.1.one_le) (by linarith)).trans <| (rpow_neg_one (p.1 : ℝ)).symm ▸
        (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast p.2.1.two_le)).trans_eq
          (by norm_num)
    have ha := norm_prime_cpow_le (w := wP x) (p := p) (hw_re i).1
    have hb := norm_prime_cpow_le (w := wP x) (p := p) (hw_re i).2
    have hc : ‖c‖ ≤ (p.1 : ℝ) ^ (-(1 + sMin)) := by
      dsimp only [c]; rw [add_assoc 1 (w i) (w' i)]
      exact norm_prime_cpow_le (w := wP x) (p := p)
        (by rw [Complex.add_re]; linarith [hsMin, (hw_re i).1, (hw_re i).2])
    have h1a : 1 / 2 ≤ ‖1 - a‖ := by linarith [norm_sub_norm_le (1 : ℂ) a, norm_one (α := ℂ)]
    have h1b : 1 / 2 ≤ ‖1 - b‖ := by linarith [norm_sub_norm_le (1 : ℂ) b, norm_one (α := ℂ)]
    have hnum : ‖a + b - a * b - c‖ ≤ 4 * (p.1 : ℝ) ^ (-(1 + sMin)) := by
      have := (norm_mul a b).symm ▸ (mul_le_of_le_one_left (norm_nonneg b) (by linarith)).trans hb
      linarith [norm_sub_le (a + b - a * b) c, norm_sub_le (a + b) (a * b), norm_add_le a b]
    have hab : (1 - a) * (1 - b) ≠ 0 := mul_ne_zero
      (norm_ne_zero_iff.mp (by linarith)) (norm_ne_zero_iff.mp (by linarith))
    rw [show f i p - 1 = (a + b - a * b - c) / ((1 - a) * (1 - b)) by
      dsimp only [f]; change (1 - c) / ((1 - a) * (1 - b)) - 1 = _; rw [div_sub_one hab]; ring,
      norm_div, norm_mul]
    exact (div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 4)
      (by nlinarith)).trans_eq (by ring)
  have hm_z : Multipliable (fun p : PrimeGt (wP x) ↦ zetaLocalMultiplier p.1 w w') := by
    suffices ∀ s : Finset (Idx x), Multipliable (fun p : PrimeGt (wP x) ↦ ∏ i ∈ s, f i p) from
      by simpa only [zetaLocalMultiplier_def, f] using this univ
    intro s; induction s using Finset.induction with
    | empty => simpa only [prod_empty] using
        (hasProd_one (L := SummationFilter.unconditional _)).multipliable
    | insert a s ha ih =>
      simp_rw [prod_insert ha]; exact ((hfac a).hasProd.mul ih.hasProd).multipliable
  have hm_n : Multipliable (fun p : PrimeGt (wP x) ↦
      normEulerLocalFactor (KP x) kStar dStar p.1 w w') := by
    simp_rw [normEulerLocalFactor_def]
    exact ((multipliable_eulerLocalFactor hx hd tt).hasProd.mul hm_z.hasProd).multipliable
  have heuler := tprod_eulerLocalFactor_eq_zeta_mul_normEulerLocalFactor (kStar := kStar)
    (by linarith [hx.2.2.1]) (fun i ↦ ⟨(one_div_pos.mpr (hx.1 _ (Icc_of_fin i))).trans_eq
      (complexShift_re ..).symm, (one_div_pos.mpr (hx.1 _ (Icc_of_fin i))).trans_eq
      (complexShift_re ..).symm⟩) hm_n
  let Pw := (Icc 1 ⌊wP x⌋₊).filter Nat.Prime
  have htiny : ∏ p ∈ Pw, zetaLocalMultiplier p w w' =
      ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) ^ KP x *
        ∏ i : Idx x, tinyPrimeFactor x A (i.1 + 1) (tt i).1 (tt i).2 := by
    have hr := congrArg Complex.ofReal (nat_totient_modulusW_ratio x); push_cast at hr
    have hpow_prod (p : ℕ) :
        ((1 : ℂ) - (p : ℂ)⁻¹)⁻¹ ^ KP x = ∏ _i : Idx x, ((1 : ℂ) - (p : ℂ)⁻¹)⁻¹ := by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [hr, ← prod_pow, prod_congr rfl fun p _ ↦ hpow_prod p, Finset.prod_comm]
    simp_rw [tinyPrimeFactor_def, zetaLocalMultiplier_def, ← prod_mul_distrib]
    rw [Finset.prod_comm]
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun p hp ↦ ?_
    have h1mp : (1 : ℂ) - (p : ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr fun h0 ↦
      (mem_filter.mp hp).2.ne_one (by simpa using congrArg Complex.re h0.symm)
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h1mp, one_mul]
  rw [heuler]; simp_rw [coordKernel_def, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [fwP, prod_mul_distrib]; simp_rw [localZetaRatio_def]; rw [htiny]; ring
private lemma norm_eulerInt_le {x A : ℝ} (hx : GoodX x A) {kStar dStar : ℕ}
    (hd : GoodD x dStar) (tt : BoxDom x) : ‖eInt x A kStar dStar tt‖ ≤
      ((4 : ℝ) ^ (pF dStar).card / (dStar : ℝ)) * exp (3 * (KP x : ℝ) * log (1 + log x)) := by
  have hx1 := gx1 hx; let s := 1 / log x
  have hs0 := one_div_pos.mpr (zero_lt_one.trans_le (gL1 hx))
  have hs_le (i : Idx x) : s ≤ (s1 x A tt i).re ∧ s ≤ (s2 x A tt i).re := by
    have h := one_div_le_one_div_of_le (hx.1 (i.1 + 1) (Icc_of_fin i))
      (log_le_log (RParam_pos hx1 _) (RParam_le_self hx.2.2.2.2.2.1 hx1 (by omega) i.2))
    rw [complexShift_re, complexShift_re]; exact ⟨h, h⟩
  have htsum_log : (∑' p : PrimeGt (wP x), (p.1 : ℝ) ^ (-(1 + s))) ≤ log (1 + log x) := by
    have hζ := norm_riemannZeta_le_of_one_lt_re (s := ((1 + s : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; linarith)
    rw [Complex.ofReal_re, add_sub_cancel_left] at hζ
    refine le_of_tendsto (summable_primeGt_rpow hs0).hasSum (Eventually.of_forall fun t ↦ ?_)
    let u (p : ℕ) := (p : ℝ) ^ (-(1 + s))
    have hfac (p : ℕ) (hp : p.Prime) : exp (u p) ≤ (1 - u p)⁻¹ ∧ 0 < 1 - u p :=
      have hpos : 0 < 1 - u p := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast hp.two_le.trans_lt' one_lt_two) (by linarith))
      ⟨(inv_inv _).symm.trans_le (inv_anti₀ hpos (by
        linarith [add_one_le_exp (-u p), exp_neg (u p)])), hpos⟩
    refine (log_le_log (exp_pos (∑ p ∈ t, u p.1)) ((ge_of_tendsto
      (continuous_norm.continuousAt.tendsto.comp (riemannZeta_eulerProduct (s := ((1 + s : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; linarith)))
      (eventually_atTop.mpr ⟨t.sup Subtype.val + 1, fun n hn ↦ ?_⟩)).trans
      (by simpa [s, one_div] using hζ))).trans_eq' (log_exp (∑ p ∈ t, u p.1))
    dsimp only [Function.comp_def]
    have hcast : ‖∏ p ∈ n.primesBelow, (1 - (p : ℂ) ^ (-((1 + s : ℝ) : ℂ)))⁻¹‖ =
        ∏ p ∈ n.primesBelow, (1 - u p)⁻¹ := by
      rw [norm_prod]; refine prod_congr rfl fun p hp ↦ ?_
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesBelow.mp hp).2.pos
      rw [norm_inv, show (1 : ℂ) - (p : ℂ) ^ (-((1 + s : ℝ) : ℂ)) = ((1 - u p : ℝ) : ℂ) by
        dsimp [u]; simp only [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hp0.le, ← Complex.ofReal_one, ← Complex.ofReal_sub],
        cnr (hfac p (Nat.mem_primesBelow.mp hp).2).2.le]
    rw [hcast]; exact (exp_le_exp.mpr ((sum_image (f := u) (g := Subtype.val)
      fun _ _ _ _ h ↦ Subtype.ext h).symm.trans_le (sum_le_sum_of_subset_of_nonneg (fun _ hq ↦ by
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩
        exact Nat.mem_primesBelow.mpr ⟨(le_sup hp).trans_lt (by omega), p.2.1⟩)
      fun _ _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) _))).trans ((exp_sum _ _).le.trans
      (prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun p hp ↦
        (hfac p (Nat.mem_primesBelow.mp hp).2).1))
  let S_d := (pF dStar).subtype (fun p : ℕ ↦ p.Prime ∧ wP x < (p : ℝ))
  have hS_d : ∏ p ∈ S_d, (4 / (p.1 : ℝ)) = (4 : ℝ) ^ (pF dStar).card / (dStar : ℝ) := by
    rw [prod_subtype_eq_prod_filter (s := pF dStar) (fun p : ℕ ↦ 4 / (p : ℝ)),
      filter_true_of_mem fun p hp ↦ ⟨(Nat.mem_primeFactors.mp hp).1, hd.2.2 p hp⟩,
      prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd.2.1]
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    (multipliable_eulerLocalFactor hx hd tt).hasProd) (eventually_atTop.mpr ⟨S_d, fun sf hsf ↦ ?_⟩)
  dsimp only [Function.comp_def, eLF]; rw [norm_prod, ← prod_sdiff hsf, mul_comm]
  refine mul_le_mul (hS_d ▸ prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
    norm_eulerLocalFactor_of_dvd p.2.1 (Nat.mem_primeFactors.mp (mem_subtype.mp hp)).2.1
      (fun i ↦ hs0.le.trans (hs_le i).1) (fun i ↦ hs0.le.trans (hs_le i).2))
    (((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
      (norm_eulerLocalFactor_of_not_dvd p.2.1 (fun h ↦ (mem_sdiff.mp hp).2 (mem_subtype.mpr
        (Nat.mem_primeFactors.mpr ⟨p.2.1, h, (by omega : dStar ≠ 0)⟩))) hs0.le
        (fun i ↦ (hs_le i).1) (fun i ↦ (hs_le i).2)).trans_eq (by ring)).trans
        (prod_one_add_le_exp_sum (sf \ S_d)
          (f := fun p ↦ 3 * (KP x : ℝ) * (p.1 : ℝ) ^ (-(1 + s))) fun _ ↦ by positivity)).trans
      (exp_le_exp.mpr <| by
        rw [← mul_sum]; exact (ml ((summable_primeGt_rpow hs0).sum_le_tsum (sf \ S_d) fun _ _ ↦
          by positivity)).trans ((ml htsum_log).trans_eq (by ring))))
    (prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
private lemma exists_gevrey_tail_decay' :
    ∃ C_t > 0, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ B : ℝ, 0 ≤ B →
      ∫ t in {u : ℝ | B < |u|}, φ t ≤ C_t * exp (-(c / 2) * sqrt B) := by
  obtain ⟨C, hC, c, hc0, hc1, hdecay⟩ := exists_gevreyAutoconvFourier_decay
  have hJ : Integrable fun t : ℝ ↦ exp (-(c / 2) * sqrt |t|) :=
    (integrable_inv_one_add_sq.const_mul (1 + 24 / (c / 2) ^ 4)).mono' (by fun_prop) <|
      Eventually.of_forall fun t ↦ by
        set a := (c / 2) * sqrt |t|
        have h4 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp (by
          simpa [Nat.factorial] using pow_div_factorial_le_exp a (by positivity) 4)
        have ha4 : a ^ 4 = (c / 2) ^ 4 * t ^ 2 := by
          rw [mul_pow, show (sqrt |t|) ^ 4 = (sqrt |t| ^ 2) ^ 2 by ring, sq_sqrt (abs_nonneg t),
            sq_abs]
        rw [rnn (exp_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2),
          show -(c / 2) * sqrt |t| = -a by ring, exp_neg]
        have : t ^ 2 * (exp a)⁻¹ ≤ 24 / (c / 2) ^ 4 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]; linarith
        nlinarith [exp_pos a, inv_le_one_of_one_le₀ (one_le_exp (by positivity : 0 ≤ a))]
  refine ⟨C * ((∫ t : ℝ, exp (-(c / 2) * sqrt |t|)) + 1), by positivity, c, hc0, hc1, fun B _ ↦ ?_⟩
  have hpt t (ht : B < |t|) : φ t ≤ (C * exp (-(c / 2) * sqrt B)) * exp (-(c / 2) * sqrt |t|) := by
    have ht1 : φ t ≤ C * exp (-c * sqrt |t|) := (abs_of_nonneg (φ_nn t)).symm ▸ hdecay t
    have h1 : exp (-c * sqrt |t|) = exp (-(c / 2) * sqrt |t|) * exp (-(c / 2) * sqrt |t|) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(c / 2) * sqrt |t|) ≤ exp (-(c / 2) * sqrt B) :=
      exp_le_exp.mpr (by nlinarith [sqrt_le_sqrt ht.le, hc0])
    calc φ t ≤ C * exp (-c * sqrt |t|) := ht1
      _ = C * exp (-(c / 2) * sqrt |t|) * exp (-(c / 2) * sqrt |t|) := by rw [h1, mul_assoc]
      _ ≤ C * exp (-(c / 2) * sqrt B) * exp (-(c / 2) * sqrt |t|) := by gcongr
  have hle := ((setIntegral_mono_on φ_int.integrableOn (hJ.const_mul _).integrableOn
    (measurableSet_lt measurable_const continuous_abs.measurable) hpt).trans_eq
    (integral_const_mul _ _)).trans (ml (setIntegral_le_integral hJ (Eventually.of_forall fun _ ↦
      (exp_pos _).le)))
  linarith [hle, show 0 ≤ C * exp (-(c / 2) * sqrt B) by positivity]
private noncomputable def bK (x : ℝ) : Set (BoxDom x) := Set.pi Set.univ fun _ ↦ tB x ×ˢ tB x
private lemma measurableSet_bK (x : ℝ) : MeasurableSet (bK x) :=
  MeasurableSet.univ_pi fun _ ↦ (mTB x).prod (mTB x)
private lemma isCompact_bK (x : ℝ) : IsCompact (bK x) :=
  isCompact_univ_pi fun _ ↦ (cTB x).prod (cTB x)
private lemma integral_compl_boxK_fwReal_le {x C_t c : ℝ}
    (htail : ∫ t in {u : ℝ | (log x) ^ (1 / 5 : ℝ) < |u|}, φ t ≤
      C_t * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ))) : let I₀ := ∫ t : ℝ, φ t
    ∫ tt in (bK x)ᶜ, fwR x tt ≤ (KP x : ℝ) * (max I₀ 1) ^ (2 * KP x) *
      (2 * I₀ * C_t) * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) := by
  intro I₀; let Q₁ := tB x ×ˢ tB x; let f₁ (q : ℝ × ℝ) := φ q.1 * φ q.2
  let T : Set ℝ := {u : ℝ | (log x) ^ (1 / 5 : ℝ) < |u|}
  have hQ₁_m := (mTB x).prod (mTB x); have hf_int := vp.symm ▸ φ_int.mul_prod φ_int
  have hT_m : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have hR1 := vp.symm ▸ (φ_int.indicator hT_m).mul_prod φ_int
  have hR2 := vp.symm ▸ φ_int.mul_prod (φ_int.indicator hT_m)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun t ↦ φ_nn t
  have hQ₁_compl : ∫ q in Q₁ᶜ, f₁ q ≤ 2 * I₀ * C_t * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) := by
    calc ∫ q in Q₁ᶜ, f₁ q
        = ∫ q : ℝ × ℝ, Q₁ᶜ.indicator f₁ q := (integral_indicator hQ₁_m.compl).symm
      _ ≤ ∫ q : ℝ × ℝ, T.indicator φ q.1 * φ q.2 + φ q.1 * T.indicator φ q.2 :=
          integral_mono (hf_int.indicator hQ₁_m.compl) (hR1.add hR2) fun q ↦ by
            have ind_nn (u : ℝ) : 0 ≤ T.indicator φ u :=
              indicator_nonneg (fun t _ ↦ φ_nn t) u
            dsimp only [Pi.add_apply]; by_cases hq : q ∈ Q₁ᶜ
            · rw [indicator_of_mem hq]; rcases not_and_or.mp hq with h | h
              · rw [indicator_of_mem (s := T) (a := q.1) (lt_of_not_ge fun m ↦
                  h ((mem_truncBox_iff ..).mpr m))]
                linarith [mul_nonneg (φ_nn q.1) (ind_nn q.2)]
              · rw [indicator_of_mem (s := T) (a := q.2) (lt_of_not_ge fun m ↦
                  h ((mem_truncBox_iff ..).mpr m))]
                linarith [mul_nonneg (ind_nn q.1) (φ_nn q.2)]
            · rw [indicator_of_notMem hq]
              exact add_nonneg (mul_nonneg (ind_nn q.1) (φ_nn q.2))
                (mul_nonneg (φ_nn q.1) (ind_nn q.2))
      _ = (∫ q : ℝ × ℝ, T.indicator φ q.1 * φ q.2) + ∫ q : ℝ × ℝ, φ q.1 * T.indicator φ q.2 :=
          integral_add hR1 hR2
      _ = 2 * I₀ * ∫ t in T, φ t := by
          rw [vp, integral_prod_mul, integral_prod_mul, integral_indicator hT_m]
          dsimp only [I₀]; ring
      _ ≤ 2 * I₀ * (C_t * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ))) :=
          ml htail (mul_nonneg zero_le_two hI₀)
      _ = 2 * I₀ * C_t * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) := by ring
  let h (i j : Idx x) (q : ℝ × ℝ) := if j = i then Q₁ᶜ.indicator f₁ q else f₁ q
  have hg_int (i : Idx x) : Integrable (fun tt : BoxDom x ↦ ∏ j, h i j (tt j)) :=
    Integrable.fintype_prod fun j ↦ by
      dsimp [h]; split_ifs
      · exact hf_int.indicator hQ₁_m.compl
      · exact hf_int
  let B := (max I₀ 1) ^ (2 * KP x) * (2 * I₀ * C_t) * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ))
  have hterm (i : Idx x) : (∫ tt : BoxDom x, ∏ j, h i j (tt j)) ≤ B := by
    rw [integral_fintype_prod_volume_eq_prod (h i), ← mul_prod_erase univ _ (mem_univ i),
      show (∫ q, h i i q) = ∫ q in Q₁ᶜ, f₁ q by
        simp only [h, ↓reduceIte]; exact integral_indicator hQ₁_m.compl,
      prod_congr rfl fun j hj ↦ (by simp only [h, ne_of_mem_erase hj, ↓reduceIte, vp,
        integral_prod_mul, f₁, sq]; rfl : (∫ q, h i j q) = I₀ ^ 2),
      prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hpow : (I₀ ^ 2) ^ (KP x - 1) ≤ (max I₀ 1) ^ (2 * KP x) :=
      ((pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hI₀
        (le_max_left I₀ 1) 2) _).trans_eq (pow_mul _ _ _).symm).trans
        (pow_le_pow_right₀ (le_max_right I₀ 1) (Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)))
    exact (mul_le_mul hQ₁_compl hpow (by positivity) ((setIntegral_nonneg hQ₁_m.compl fun q _ ↦
      mul_nonneg (φ_nn q.1) (φ_nn q.2)).trans hQ₁_compl)).trans_eq (by dsimp [B]; ring)
  have hpt (tt : BoxDom x) : (bK x)ᶜ.indicator (fwR x) tt ≤ ∑ i, ∏ j, h i j (tt j) := by
    have hnn (i) : 0 ≤ ∏ j, h i j (tt j) := prod_nonneg fun j _ ↦ by
      dsimp [h]; split_ifs; exacts [indicator_nonneg (fun _ _ ↦
        mul_nonneg (φ_nn _) (φ_nn _)) _, mul_nonneg (φ_nn _) (φ_nn _)]
    by_cases htt : tt ∈ (bK x)ᶜ
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hm ↦ htt fun i _ ↦ hm i
      rw [indicator_of_mem htt, show fwR x tt = ∏ j, h i₀ j (tt j) from
        prod_congr rfl fun j _ ↦ by dsimp [h, f₁]; split_ifs with hj; exacts
          [(indicator_of_mem (hj ▸ hi₀) f₁).symm, rfl]]
      exact single_le_sum (fun i _ ↦ hnn i) (mem_univ i₀)
    · rw [indicator_of_notMem htt]; exact sum_nonneg fun i _ ↦ hnn i
  rw [← integral_indicator (measurableSet_bK x).compl]
  exact ((integral_mono ((integrable_fwR x).indicator (measurableSet_bK x).compl)
    (integrable_finsetSum _ fun i _ ↦ hg_int i) hpt).trans_eq
    (integral_finsetSum _ fun i _ ↦ hg_int i)).trans ((sum_le_sum fun i _ ↦ hterm i).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [B]; ring))
end EulerTruncation

/-! ### 3. Truncated Box Integral Bound via `F_Y`, Fubini, and Dominated Convergence -/
section BoxIntegralBound
private lemma continuous_fsum {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma c_cpow {p : ℕ} (hp : (p : ℂ) ≠ 0) {α : Type*} [TopologicalSpace α] {g : α → ℂ}
    (hg : Continuous g) : Continuous fun a ↦ (p : ℂ) ^ (-g a) := hg.neg.const_cpow (Or.inl hp)
private noncomputable abbrev tPF (x : ℝ) (Y : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter (fun p : ℕ ↦ p.Prime ∧ wP x < (p : ℝ))
private noncomputable def eBlk (x A : ℝ) (kStar dStar k : ℕ) (t t' : ℝ) : ℂ :=
  G₁ x A k t t' * ∏ p ∈ mP kStar dStar k,
    (1 - (p : ℂ) ^ (-cS x A k t)) * (1 - (p : ℂ) ^ (-cS x A k t'))
private abbrev SubY (x : ℝ) (Y : ℕ) := {p : ℕ // p ∈ tPF x Y}
private noncomputable abbrev MapS (x : ℝ) (Y : ℕ) := SubY x Y → Finset (Idx x)
private noncomputable abbrev tB2 (x : ℝ) := tB x ×ˢ tB x
private noncomputable abbrev vTerm (x A : ℝ) (p : ℕ) (tt : BoxDom x) (i : Idx x) : ℂ :=
  oneDimV p (s1 x A tt i) (s2 x A tt i)
private noncomputable abbrev cPF {K : ℕ} (dF : Finset ℕ) (p : ℕ) (T : Finset (Fin K)) : ℂ :=
  if p ∈ dF then 1 else 1 - (T.card : ℂ)
private noncomputable abbrev occP {x : ℝ} {Y : ℕ} (S : MapS x Y) (i : Idx x) :=
  univ.filter (fun p : SubY x Y ↦ i ∈ S p)
private noncomputable abbrev MBd (x A C_η : ℝ) (kStar dStar : ℕ) : Prop :=
  ∀ k ∈ Icc 1 (KP x), ∫ t in tB x, ∫ t' in tB x, ‖eBlk x A kStar dStar k t t'‖ *
    φ t * φ t' ≤ (1 + C_η * δ7 x) * N₁ x A k * sLI x A kStar dStar k
private noncomputable abbrev ABd (x A B_η : ℝ) : Prop := ∀ k ∈ Icc 1 (KP x),
  ∫ t in tB x, ∫ t' in tB x, ‖G₁ x A k t t'‖ * φ t * φ t' ≤ B_η * N₁ x A k
private noncomputable abbrev GoodB (x A C_η B_η : ℝ) (kStar dStar : ℕ) : Prop :=
  1 ≤ B_η ∧ 0 ≤ C_η ∧ 4 * B_η * (KP x : ℝ) ≤ wP x ∧
    (∀ k ∈ Icc 1 (KP x), 0 < N₁ x A k) ∧ MBd x A C_η kStar dStar ∧ ABd x A B_η
private lemma primeFactors_sub_trunc {x : ℝ} {dStar Y : ℕ} (hd : GoodD x dStar) (hdY : dStar ≤ Y) :
    pF dStar ⊆ tPF x Y := fun _ hp ↦ let m := Nat.mem_primeFactors.mp hp
  mem_filter.mpr ⟨mem_Icc.mpr ⟨m.1.one_le, (Nat.le_of_dvd hd.1 m.2.1).trans hdY⟩, m.1, hd.2.2 _ hp⟩
private lemma continuous_oneDimU {x A : ℝ} {k p : ℕ} (hp : p ≠ 0) :
    Continuous fun q : ℝ × ℝ ↦ oneDimU p (cS x A k q.1) (cS x A k q.2) := by
  have h0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp; simp_rw [oneDimU_def]
  have h1 := (continuous_complexShift x A k).comp (continuous_fst : Continuous fun q : ℝ × ℝ ↦ q.1)
  have h2 := (continuous_complexShift x A k).comp (continuous_snd : Continuous fun q : ℝ × ℝ ↦ q.2)
  exact ((c_cpow h0 (continuous_const.add h1)).add (c_cpow h0 (continuous_const.add h2))).sub
    (c_cpow h0 ((continuous_const.add h1).add h2))
private lemma continuous_eBlk {x A : ℝ} {kStar dStar k : ℕ} (hl : 0 < log (RP x A k)) :
    Continuous (Function.uncurry (eBlk x A kStar dStar k)) :=
  (continuous_oneDimEulerProduct hl).mul (continuous_finsetProd _ fun p hp ↦
    have h0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.mem_primeFactors.mp ((mem_matchingPrimes_iff ..).mp hp).1).1.ne_zero
    (continuous_const.sub (c_cpow h0 ((continuous_complexShift x A k).comp continuous_fst))).mul
      (continuous_const.sub (c_cpow h0 ((continuous_complexShift x A k).comp continuous_snd))))
private lemma continuous_oneDimV {x A : ℝ} {k p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    (hl : 0 < log (RP x A k)) : Continuous fun q : ℝ × ℝ ↦
      oneDimV p (cS x A k q.1) (cS x A k q.2) := by
  simp_rw [oneDimV_def]; exact (continuous_oneDimU hp.ne_zero).div (continuous_const.sub
    (continuous_oneDimU hp.ne_zero)) fun _ ↦
      one_sub_oneDimU_ne_zero hp hp4 (shift_re_nn hl _) (shift_re_nn hl _)
private lemma continuous_fwP (x : ℝ) : Continuous (fwP x) := continuous_finsetProd _ fun i _ ↦
  (Complex.continuous_ofReal.comp ((φ_cont.comp continuous_fst).comp (continuous_apply i))).mul
    (Complex.continuous_ofReal.comp ((φ_cont.comp continuous_snd).comp (continuous_apply i)))
private lemma sum_prime_sdiff_inv_sq_le (x : ℝ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ wP x < (p : ℝ)) : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ sqPSum (wP x) :=
  (sum_congr rfl fun p hp ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hS p hp) h).symm).trans_le
    ((EulerProduct.summable_prime_gt_one_div_sq _).sum_le_tsum S fun _ _ ↦ by
      split_ifs <;> positivity)
private noncomputable def aEu (x A : ℝ) (kStar dStar Y : ℕ) (tt : BoxDom x) : ℂ :=
  (dStar : ℂ)⁻¹ * (∏ i : Idx x, eBlk x A kStar dStar (i.1 + 1) (tt i).1 (tt i).2) *
    (∏ p ∈ tPF x Y \ pF dStar, qPoly (vTerm x A p tt)) *
    (∏ p ∈ pF dStar, ∏ i : Idx x, (1 + vTerm x A p tt i))
private lemma prod_qPoly_mul_prod_one_add_eq {K : ℕ} {S_Y dF : Finset ℕ} (hdS : dF ⊆ S_Y)
    (v : ℕ → Fin K → ℂ) : (∏ p ∈ S_Y \ dF, qPoly (v p)) * (∏ p ∈ dF, ∏ i : Fin K, (1 + v p i)) =
      ∑ S : {p : ℕ // p ∈ S_Y} → Finset (Fin K), (∏ p, cPF dF p.1 (S p)) *
        ∏ i : Fin K, ∏ p ∈ univ.filter (fun p ↦ i ∈ S p), v p.1 i := by
  classical
  have h1 : (∏ p ∈ S_Y \ dF, qPoly (v p)) * (∏ p ∈ dF, ∏ i : Fin K, (1 + v p i)) =
      ∏ p : {p : ℕ // p ∈ S_Y}, ∑ T : Finset (Fin K), cPF dF p.1 T * ∏ i ∈ T, v p.1 i := by
    rw [prod_coe_sort S_Y (fun p ↦ ∑ T : Finset (Fin K), cPF dF p T * ∏ i ∈ T, v p i),
      ← prod_sdiff hdS]
    refine congrArg₂ (· * ·) (prod_congr rfl fun p hp ↦ ?_) (prod_congr rfl fun p hp ↦ ?_)
    · simp only [cPF, ite_eq_right_iff.mpr (absurd · (mem_sdiff.mp hp).2), qPoly]
    · simp only [cPF, ite_eq_left_iff.mpr (absurd hp ·), one_mul]
      rw [prod_one_add (f := v p) univ, powerset_univ]
  rw [h1, Fintype.prod_sum]; refine sum_congr rfl fun S _ ↦ ?_; rw [prod_mul_distrib]; congr 1
  exact (prod_congr rfl fun p _ ↦ by rw [← univ_inter (S p), ← prod_ite_mem univ (S p)]).trans
    (by rw [Finset.prod_comm]; exact prod_congr rfl fun i _ ↦ (prod_filter _ _).symm)
private lemma sum_coeffP_mul_pow_le {x : ℝ} {K : ℕ} {S_Y dF : Finset ℕ} (hdS : dF ⊆ S_Y)
    (hS_pr : ∀ p ∈ S_Y, p.Prime ∧ wP x < (p : ℝ)) (hd_gt : ∀ p ∈ dF, wP x < (p : ℝ))
    {B_η : ℝ} (hB_η : 0 ≤ B_η) (hw0 : 0 < wP x) (hBK : 4 * B_η * (K : ℝ) ≤ wP x) :
    (∑ S : {p : ℕ // p ∈ S_Y} → Finset (Fin K), (∏ p, ‖cPF dF p.1 (S p)‖) *
        ∏ p, (4 * B_η / (p.1 : ℝ)) ^ (S p).card) ≤ exp (48 * B_η ^ 2 * (K : ℝ) ^ 2 *
          sqPSum (wP x) + 4 * B_η * (K : ℝ) * (dF.card : ℝ) / wP x) := by
  classical
  let row p := ∑ T : Finset (Fin K), ‖cPF dF p T‖ * (4 * B_η / (p : ℝ)) ^ T.card
  have hrow_eq : (∑ S : {p : ℕ // p ∈ S_Y} → Finset (Fin K),
      (∏ p, ‖cPF dF p.1 (S p)‖) * ∏ p, (4 * B_η / (p.1 : ℝ)) ^ (S p).card) =
      ∏ p ∈ S_Y, row p := by
    rw [← prod_coe_sort S_Y, Fintype.prod_sum]
    exact sum_congr rfl fun _ _ ↦ prod_mul_distrib.symm
  rw [hrow_eq, ← prod_sdiff hdS, exp_add]
  refine mul_le_mul (((prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ by
    have hpr := hS_pr p (mem_sdiff.mp hp).1
    rw [show row p = ∑ T : Finset (Fin K), ‖1 - (T.card : ℂ)‖ * (4 * B_η / (p : ℝ)) ^ T.card from
      sum_congr rfl fun _ _ ↦ by dsimp [cPF]; rw [ite_eq_right_iff.mpr (absurd ·
        (mem_sdiff.mp hp).2)]]
    exact qPoly_abs_sum_le_one_add (b := 4 * B_η / (p : ℝ)) (by positivity) (by
      rw [← mul_div_assoc, div_le_one (Nat.cast_pos.mpr hpr.1.pos)]
      linarith [mul_comm (K : ℝ) (4 * B_η), hBK, hpr.2])).trans (prod_one_add_le_exp_sum _
      (f := fun p : ℕ ↦ 3 * (K : ℝ) ^ 2 * (4 * B_η / (p : ℝ)) ^ 2) fun _ ↦ by positivity)).trans
    (exp_le_exp.mpr <| by
      have hsq : ∑ p ∈ S_Y \ dF, 3 * (K : ℝ) ^ 2 * (4 * B_η / (p : ℝ)) ^ 2 =
          48 * B_η ^ 2 * (K : ℝ) ^ 2 * ∑ p ∈ S_Y \ dF, (1 / (p : ℝ) ^ 2) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsq]; exact mul_le_mul_of_nonneg_left (sum_prime_sdiff_inv_sq_le x fun p hp ↦
        hS_pr p (Finset.mem_sdiff.mp hp).1) (by positivity))) ?_ (prod_nonneg fun _ _ ↦
          sum_nonneg fun _ _ ↦ by positivity) (exp_pos _).le
  have hrow p (hp : p ∈ dF) : row p = (1 + 4 * B_η / (p : ℝ)) ^ K := by
    simp_rw [row, show ∀ T : Finset (Fin K), ‖cPF dF p T‖ * (4 * B_η / (p : ℝ)) ^ T.card =
      ∏ _i ∈ T, (4 * B_η / (p : ℝ)) from fun _ ↦ by
        simp only [cPF, ite_eq_left_iff.mpr (absurd hp ·), norm_one, one_mul, prod_const]]
    simpa using (prod_one_add (f := fun _ : Fin K ↦ 4 * B_η / (p : ℝ)) univ).symm
  rw [prod_congr rfl hrow, prod_pow]
  exact ((pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by positivity) (prod_one_add_le_exp_sum _ fun _ ↦
    by positivity) _).trans_eq (exp_nat_mul _ _).symm).trans (exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_left ((sum_le_sum fun p hp ↦ div_le_div_of_nonneg_left (by positivity)
        hw0 (hd_gt p hp).le).trans_eq (by rw [sum_const, nsmul_eq_mul]))
        (Nat.cast_nonneg _)).trans_eq (by ring))
private lemma prod_fin_filter_eq_Icc {M : Type*} [CommMonoid M] {K : ℕ}
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → M) :
    (∏ i : Fin K, if P (i.1 + 1) then f (i.1 + 1) else 1) = ∏ k ∈ (Icc 1 K).filter P, f k := by
  rw [← prod_filter]; exact prod_bij (fun i _ ↦ i.1 + 1) (fun i hi ↦ mem_filter.mpr ⟨Icc_of_fin i,
    (mem_filter.mp hi).2⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun k hk ↦ by
    have m := mem_Icc.mp (mem_filter.mp hk).1; exact ⟨⟨k - 1, by omega⟩, mem_filter.mpr
      ⟨mem_univ _, by simpa [show k - 1 + 1 = k by omega] using (mem_filter.mp hk).2⟩,
      by dsimp; omega⟩) (fun _ _ ↦ rfl)
private lemma tendsto_truncPrimeSub (x : ℝ) (Y₀ : ℕ) :
    Tendsto (fun n ↦ (Icc 1 (Y₀ + n)).subtype (fun p : ℕ ↦ p.Prime ∧ wP x < (p : ℝ))) atTop
      atTop := tendsto_atTop.mpr fun s₀ ↦ eventually_atTop.mpr ⟨s₀.sup Subtype.val, fun n hn p hp ↦
  mem_subtype.mpr (mem_Icc.mpr ⟨p.2.1.one_le, le_trans (le_sup hp) (by omega)⟩)⟩
private lemma tendsto_finset_eulerLocalFactor {x A : ℝ} {kStar dStar Y₀ : ℕ} (hx : GoodX x A)
    (hd : GoodD x dStar) (tt : BoxDom x) : Tendsto (fun n ↦ ∏ p ∈ tPF x (Y₀ + n),
      eLF x A kStar dStar p tt) atTop (𝓝 (eInt x A kStar dStar tt)) := by
  simp_rw [show ∀ n, (∏ p ∈ tPF x (Y₀ + n), eLF x A kStar dStar p tt) = ∏ p ∈ (Icc 1
    (Y₀ + n)).subtype (fun p : ℕ ↦ p.Prime ∧ wP x < (p : ℝ)), eLF x A kStar dStar p.1 tt from
    fun n ↦ (prod_subtype_eq_prod_filter _).symm]
  exact (multipliable_eulerLocalFactor hx hd tt).hasProd.comp (tendsto_truncPrimeSub x Y₀)
private noncomputable def bRHS (x A C_η B_η : ℝ) (kStar dStar : ℕ) : ℝ :=
  ((1 : ℝ) / (dStar : ℝ)) * (1 + C_η * δ7 x) ^ KP x * (∏ k ∈ Icc 1 (KP x), N₁ x A k) *
    lPr x A kStar dStar * exp (48 * B_η ^ 2 * (KP x : ℝ) ^ 2 * sqPSum (wP x) +
      4 * B_η * (KP x : ℝ) * ((pF dStar).card : ℝ) / wP x)
private noncomputable def aF1 (x A : ℝ) (kStar dStar Y : ℕ) (S : MapS x Y) (i : Idx x)
    (q : ℝ × ℝ) : ℂ := eBlk x A kStar dStar (i.1 + 1) q.1 q.2 *
  (∏ p ∈ occP S i, oneDimV p.1 (cS x A (i.1 + 1) q.1) (cS x A (i.1 + 1) q.2)) *
  (φ q.1 : ℂ) * (φ q.2 : ℂ)
private lemma continuous_aF1 {x A : ℝ} (hw4 : 4 ≤ wP x) (hlog : logRPos x A) {kStar dStar Y : ℕ}
    (S : MapS x Y) (i : Idx x) : Continuous (aF1 x A kStar dStar Y S i) :=
  let hl := hlog _ (Icc_of_fin i)
  (((continuous_eBlk hl).mul (continuous_finsetProd _ fun p _ ↦
    let hp := (mem_filter.mp p.2).2
    continuous_oneDimV hp.1 (by exact_mod_cast (hw4.trans_lt hp.2).le) hl)).mul
    (Complex.continuous_ofReal.comp (φ_cont.comp continuous_fst))).mul
    (Complex.continuous_ofReal.comp (φ_cont.comp continuous_snd))
private lemma aEu_eq_sum_prod {x A : ℝ} (hx : GoodX x A) {kStar dStar Y : ℕ}
    (hdS : pF dStar ⊆ tPF x Y) :
    ∫ tt in bK x, aEu x A kStar dStar Y tt * fwP x tt = (dStar : ℂ)⁻¹ *
      ∑ S : MapS x Y, (∏ p, cPF (pF dStar) p.1 (S p)) *
        ∏ i : Idx x, ∫ q in tB2 x, aF1 x A kStar dStar Y S i q := by
  classical
  let F := aF1 x A kStar dStar Y
  have hsum (tt : BoxDom x) : aEu x A kStar dStar Y tt * fwP x tt = (dStar : ℂ)⁻¹ *
      ∑ S : MapS x Y, (∏ p, cPF (pF dStar) p.1 (S p)) * ∏ i, F S i (tt i) := by
    rw [show aEu x A kStar dStar Y tt * fwP x tt = (dStar : ℂ)⁻¹ * ((∏ p ∈ tPF x Y \ pF dStar,
      qPoly (vTerm x A p tt)) * (∏ p ∈ pF dStar, ∏ i, (1 + vTerm x A p tt i))) *
      ((∏ i, eBlk x A kStar dStar (i.1 + 1) (tt i).1 (tt i).2) * fwP x tt) from by
        dsimp only [aEu]; ring, prod_qPoly_mul_prod_one_add_eq hdS (fun p i ↦ vTerm x A p tt i),
      mul_assoc, sum_mul]
    exact congrArg ((dStar : ℂ)⁻¹ * ·) (sum_congr rfl fun S _ ↦ by
      simp_rw [F, aF1, occP, fwP, prod_mul_distrib]; ring)
  have hint (S : MapS x Y) : IntegrableOn (fun tt : BoxDom x ↦ (∏ p, cPF (pF dStar) p.1 (S p)) *
      ∏ i, F S i (tt i)) (bK x) := (continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    (continuous_aF1 (by linarith [hx.2.2.1]) hx.1 S i).comp
      (continuous_apply i))).continuousOn.integrableOn_compact (isCompact_bK x)
  simp_rw [hsum, integral_const_mul, integral_finsetSum univ fun S _ ↦ hint S]
  refine congrArg ((dStar : ℂ)⁻¹ * ·) (sum_congr rfl fun S _ ↦ ?_)
  rw [integral_const_mul, ← integral_indicator (measurableSet_bK x)]
  simp_rw [show ∀ tt, (bK x).indicator (fun tt ↦ ∏ i, F S i (tt i)) tt =
    ∏ i, (tB2 x).indicator (F S i) (tt i) from fun tt ↦ by
      by_cases htt : tt ∈ bK x
      · exact (indicator_of_mem htt _).trans (prod_congr rfl fun i _ ↦
          (indicator_of_mem (htt i (Set.mem_univ _)) _).symm)
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun h ↦ htt fun i _ ↦ h i
        exact (indicator_of_notMem htt _).trans
          (prod_eq_zero (mem_univ i₀) (indicator_of_notMem hi₀ _)).symm,
    integral_fintype_prod_volume_eq_prod, integral_indicator ((mTB x).prod (mTB x))]; rfl
private lemma norm_approxBlock_le {x A C_η B_η : ℝ} {kStar dStar Y : ℕ} (hx : GoodX x A)
    (hb : GoodB x A C_η B_η kStar dStar) (S : MapS x Y) (i : Idx x) :
    ‖∫ q in tB2 x, aF1 x A kStar dStar Y S i q‖ ≤ N₁ x A (i.1 + 1) * (∏ p ∈ occP S i, (4 * B_η /
      (p.1 : ℝ))) * (if (mP kStar dStar (i.1 + 1)).Nonempty then (1 + C_η * δ7 x) *
        sLI x A kStar dStar (i.1 + 1) else 1) := by
  let occ := occP S i; let f := aF1 x A kStar dStar Y S i
  let eb := eBlk x A kStar dStar (i.1 + 1)
  have hk := Icc_of_fin i; have hl := hx.1 (i.1 + 1) hk; have hNk_nn := (hb.2.2.2.1 _ hk).le
  have hL0 := zero_le_one.trans (gL1 hx)
  have hV_nn : 0 ≤ ∏ p ∈ occ, (4 / (p.1 : ℝ)) := prod_nonneg fun _ _ ↦ by positivity
  have hint_f : IntegrableOn f (tB2 x) :=
    (continuous_aF1 (by linarith [hx.2.2.1]) hx.1 S i).continuousOn.integrableOn_compact
      ((cTB x).prod (cTB x))
  have hJ_core : ‖∫ q in tB2 x, f q‖ ≤ (∏ p ∈ occ, (4 / (p.1 : ℝ))) *
      ∫ t in tB x, ∫ t' in tB x, ‖eb t t'‖ * φ t * φ t' := by
    have hdom : IntegrableOn (fun q : ℝ × ℝ ↦ ‖eb q.1 q.2‖ * φ q.1 * φ q.2) (tB2 x) :=
      (((continuous_eBlk hl).norm.mul (φ_cont.comp continuous_fst)).mul
        (φ_cont.comp continuous_snd)).continuousOn.integrableOn_compact ((cTB x).prod (cTB x))
    rw [← setIntegral_prod (fun q : ℝ × ℝ ↦ ‖eb q.1 q.2‖ * φ q.1 * φ q.2) (vp.symm ▸ hdom), ← vp,
      ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_f.norm
      (hdom.const_mul _) ((mTB x).prod (mTB x)) fun q _ ↦ ?_)
    have hocc : ‖∏ p ∈ occ, oneDimV p.1 (cS x A (i.1 + 1) q.1) (cS x A (i.1 + 1) q.2)‖ ≤
        ∏ p ∈ occ, (4 / (p.1 : ℝ)) := (norm_prod _ _).trans_le (prod_le_prod₀
      (fun _ _ ↦ norm_nonneg _) fun p _ ↦ let r := (mem_filter.mp p.2).2
      norm_oneDimV_le r.1 (by exact_mod_cast (hx.2.2.1.trans_lt r.2).le)
        (shift_re_nn hl _) (shift_re_nn hl _))
    simp only [f, aF1, eb, norm_mul, cnr (φ_nn _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hocc
      (norm_nonneg _)) (φ_nn _)) (φ_nn _)).trans_eq (by ring)
  by_cases hne : (mP kStar dStar (i.1 + 1)).Nonempty
  · rw [ite_eq_left_iff.mpr (absurd hne ·)]
    exact ((hJ_core.trans (mul_le_mul_of_nonneg_left (hb.2.2.2.2.1 _ hk) hV_nn)).trans
      (mul_le_mul_of_nonneg_right (prod_le_prod₀ (s := occ) (fun _ _ ↦ by positivity) fun _ _ ↦
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hb.1) (by positivity))
        (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hb.2.1 (rpow_nonneg hL0 _)))
          hNk_nn) sLI_nn))).trans_eq (by ring)
  · rw [ite_eq_right_iff.mpr (absurd · hne)]; have hemp := not_nonempty_iff_eq_empty.mp hne
    by_cases hocc : occ = ∅
    · have hocc' : occP S i = ∅ := hocc
      have hJ : (∫ q in tB2 x, f q) = (N₁ x A (i.1 + 1) : ℂ) := by
        rw [vp, setIntegral_prod _ (vp.symm ▸ hint_f), ← oneDimSieveIntegral_eq_complex]
        exact setIntegral_congr_ae (mTB x) (Eventually.of_forall fun _ _ ↦ setIntegral_congr_ae
          (mTB x) (Eventually.of_forall fun _ _ ↦ by
            simp only [f, aF1, eBlk, hemp, prod_empty, mul_one]; rw [hocc', prod_empty, mul_one]))
      rw [hocc', prod_empty, mul_one, mul_one, hJ, cnr hNk_nn]
    · simp_rw [eb, eBlk, hemp, prod_empty, mul_one] at hJ_core
      have hB_pow : B_η * (∏ p ∈ occ, (4 / (p.1 : ℝ))) ≤ ∏ p ∈ occ, (4 * B_η / (p.1 : ℝ)) := by
        rw [show (fun p : SubY x Y ↦ 4 * B_η / (p.1 : ℝ)) = fun p ↦ B_η * (4 / (p.1 : ℝ)) by
          ext; ring, prod_mul_distrib, prod_const]
        exact mul_le_mul_of_nonneg_right ((pow_one B_η).symm.trans_le (pow_le_pow_right₀ hb.1
          (nonempty_iff_ne_empty.mpr hocc).card_pos)) hV_nn
      exact ((hJ_core.trans (mul_le_mul_of_nonneg_left (hb.2.2.2.2.2 _ hk) hV_nn)).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_right hB_pow hNk_nn).trans_eq (by ring))
private lemma norm_integral_boxK_approxEuler_le {x A C_η B_η : ℝ} {kStar dStar Y : ℕ}
    (hx : GoodX x A) (hd : GoodD x dStar) (hb : GoodB x A C_η B_η kStar dStar) (hdY : dStar ≤ Y) :
    ‖∫ tt in bK x, aEu x A kStar dStar Y tt * fwP x tt‖ ≤ bRHS x A C_η B_η kStar dStar := by
  classical
  have hB_η : 0 ≤ B_η := by linarith [hb.1]
  have hC_η := hb.2.1; have hL0 := zero_lt_one.trans_le (gL1 hx)
  have hdS := primeFactors_sub_trunc hd hdY; have hδ_nn : 0 ≤ δ7 x := rpow_nonneg hL0.le _
  have hloc_fin : (∏ i : Idx x, if (mP kStar dStar (i.1 + 1)).Nonempty then (1 + C_η * δ7 x) *
      sLI x A kStar dStar (i.1 + 1) else 1) ≤ (1 + C_η * δ7 x) ^ KP x * lPr x A kStar dStar := by
    dsimp only [lPr]; rw [← prod_fin_filter_eq_Icc (fun k ↦ (mP kStar dStar k).Nonempty)
      (sLI x A kStar dStar), show (1 + C_η * δ7 x) ^ KP x = ∏ _i : Idx x, (1 + C_η * δ7 x) by
        rw [prod_const, card_univ, Fintype.card_fin], ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ ↦ by
      split_ifs; exacts [mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC_η hδ_nn)) sLI_nn,
        zero_le_one]) fun i _ ↦ by split_ifs <;> [exact le_rfl; linarith [mul_nonneg hC_η hδ_nn]]
  rw [aEu_eq_sum_prod hx hdS, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_bd : ‖∑ S : MapS x Y, (∏ p, cPF (pF dStar) p.1 (S p)) * ∏ i,
      ∫ q in tB2 x, aF1 x A kStar dStar Y S i q‖ ≤ (∑ S : MapS x Y, (∏ p, ‖cPF (pF dStar) p.1
    (S p)‖) * ∏ p, (4 * B_η / (p.1 : ℝ)) ^ (S p).card) * ((∏ k ∈ Icc 1 (KP x), N₁ x A k) *
    (1 + C_η * δ7 x) ^ KP x * lPr x A kStar dStar) := by
    rw [sum_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun S _ ↦ ?_)
    rw [norm_mul, norm_prod, norm_prod]
    have h1 := prod_le_prod₀ (s := (univ : Finset (Idx x))) (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ norm_approxBlock_le hx hb S i
    have h_nk : (∏ i : Idx x, N₁ x A (i.1 + 1)) = ∏ k ∈ Icc 1 (KP x), N₁ x A k := by
      simpa [filter_true_of_mem] using prod_fin_filter_eq_Icc (K := KP x) (fun _ ↦ True) (N₁ x A)
    have h_occ : (∏ i : Idx x, ∏ p ∈ occP S i, (4 * B_η / (p.1 : ℝ))) = ∏ p : SubY x Y,
        (4 * B_η / (p.1 : ℝ)) ^ (S p).card := by
      rw [prod_congr rfl fun i _ ↦ prod_filter _ _, Finset.prod_comm]
      exact prod_congr rfl fun p _ ↦ by rw [prod_ite_mem, univ_inter, prod_const]
    simp only [prod_mul_distrib, h_nk, h_occ] at h1
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hloc_fin (mul_nonneg
      (prod_nonneg fun k hk ↦ (hb.2.2.2.1 k hk).le) (prod_nonneg fun _ _ ↦ by positivity))))
      (prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)
  have hP_nn : 0 ≤ (∏ k ∈ Icc 1 (KP x), N₁ x A k) * (1 + C_η * δ7 x) ^ KP x *
      lPr x A kStar dStar := mul_nonneg (mul_nonneg (prod_nonneg fun k hk ↦ (hb.2.2.2.1 k hk).le)
    (by positivity)) (prod_nonneg fun _ _ ↦ sLI_nn)
  rw [← one_div, bRHS]
  exact (mul_le_mul_of_nonneg_left (hsum_bd.trans (mul_le_mul_of_nonneg_right
    (sum_coeffP_mul_pow_le hdS (fun p hp ↦ (mem_filter.mp hp).2) hd.2.2
      (by positivity) (by linarith [hx.2.2.1]) hb.2.2.1) hP_nn)) (by positivity)).trans_eq
    (by ring)
private lemma norm_approxEuler_le_dom {x A B_η M₀ : ℝ} {kStar dStar Y : ℕ} (hx : GoodX x A)
    (hd : GoodD x dStar) (hB_η : 1 ≤ B_η) (hBK : 4 * B_η * (KP x : ℝ) ≤ wP x)
    (hM₀ : ∀ tt ∈ bK x, ‖∏ i : Idx x, eBlk x A kStar dStar (i.1 + 1) (tt i).1 (tt i).2‖ ≤ M₀)
    {tt : BoxDom x} (htt : tt ∈ bK x) : ‖aEu x A kStar dStar Y tt‖ ≤ ((1 : ℝ) / (dStar : ℝ)) *
      max M₀ 0 * exp (48 * (KP x : ℝ) ^ 2 * sqPSum (wP x)) * ∏ p ∈ pF dStar,
        (1 + 4 / (p : ℝ)) ^ KP x := by
  have hlogi (i : Idx x) := hx.1 _ (Icc_of_fin i)
  dsimp only [aEu]; rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, ← one_div]
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ((hM₀ tt htt).trans (le_max_left _ _))
    (by positivity)) ?_ (norm_nonneg _) (by positivity)) ?_ (norm_nonneg _) (by positivity)
  · classical
    refine ((norm_prod _ _).trans_le (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
      ?_)).trans ((prod_one_add_le_exp_sum _ (f := fun p : ℕ ↦ 3 * (KP x : ℝ) ^ 2 *
      (4 / (p : ℝ)) ^ 2) fun _ ↦ by positivity).trans (exp_le_exp.mpr <| by
        have hsq : ∑ p ∈ tPF x Y \ pF dStar, 3 * (KP x : ℝ) ^ 2 * (4 / (p : ℝ)) ^ 2 =
            (48 * (KP x : ℝ) ^ 2) * ∑ p ∈ tPF x Y \ pF dStar, (1 / (p : ℝ) ^ 2) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [hsq]; exact mul_le_mul_of_nonneg_left (sum_prime_sdiff_inv_sq_le x fun p hp ↦
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2) (by positivity)))
    have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hKa : (KP x : ℝ) * (4 / (p : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (Nat.cast_pos.mpr hpr.1.pos)]
      nlinarith [mul_le_mul_of_nonneg_left hB_η (by positivity : 0 ≤ 4 * (KP x : ℝ)), hpr.2]
    refine ((norm_sum_le _ _).trans (sum_le_sum fun T _ ↦ by
      rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_left ((prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        norm_oneDimV_le hpr.1 (by exact_mod_cast (hx.2.2.1.trans_lt hpr.2).le)
          (shift_re_nn (hlogi i) _) (shift_re_nn (hlogi i) _)).trans_eq
        (by rw [prod_const])) (norm_nonneg _))).trans
      (qPoly_abs_sum_le_one_add (b := 4 / (p : ℝ)) (by positivity) hKa)
  · rw [norm_prod]; refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_; rw [norm_prod]
    exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (norm_add_le _ _).trans (add_le_add
      (by rw [norm_one]) (norm_oneDimV_le (Nat.mem_primeFactors.mp hp).1 (by exact_mod_cast
        (hx.2.2.1.trans_lt (hd.2.2 p hp)).le) (shift_re_nn (hlogi i) _)
        (shift_re_nn (hlogi i) _)))).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin])
private lemma tendsto_approxEuler_pointwise {x A : ℝ} (hx : GoodX x A) {kStar dStar Y₀ : ℕ}
    (hd : GoodD x dStar) (hdY : dStar ≤ Y₀) (tt : BoxDom x) :
    Tendsto (fun n ↦ aEu x A kStar dStar (Y₀ + n) tt) atTop (𝓝 (eInt x A kStar dStar tt)) := by
  have hlogi (i : Idx x) := hx.1 _ (Icc_of_fin i); have hw4 : 4 ≤ wP x := by linarith [hx.2.2.1]
  let G (i : Idx x) := G₁ x A (i.1 + 1) (tt i).1 (tt i).2
  let Pn (n : ℕ) (i : Idx x) := ∏ p ∈ tPF x (Y₀ + n), (1 - oneDimU p (s1 x A tt i) (s2 x A tt i))
  have hratio : Tendsto (fun n ↦ ∏ i : Idx x, G i / Pn n i) atTop (𝓝 (1 : ℂ)) := by
    rw [← (prod_const_one : (∏ _i : Idx x, (1 : ℂ)) = 1)]
    refine tendsto_finsetProd univ fun i _ ↦ ?_
    have hne0 := oneDimEulerProduct_ne_zero hw4 (hlogi i) (tt i).1 (tt i).2
    have hPn : Tendsto (fun n ↦ Pn n i) atTop (𝓝 (G i)) := by
      simp_rw [show ∀ n, Pn n i = ∏ p ∈ (Icc 1 (Y₀ + n)).subtype
        (fun p : ℕ ↦ p.Prime ∧ wP x < (p : ℝ)), (1 - oneDimU p.1 (s1 x A tt i) (s2 x A tt i))
        from fun n ↦ (prod_subtype_eq_prod_filter _).symm,
        show G i = _ from oneDimEulerProduct_def x A (i.1 + 1) (tt i).1 (tt i).2]
      exact (multipliable_one_sub_oneDimU (hlogi i) (tt i).1 (tt i).2).hasProd.comp
        (tendsto_truncPrimeSub x Y₀)
    rw [← div_self hne0]; exact tendsto_const_nhds.div hPn hne0
  have h_eq (n : ℕ) : aEu x A kStar dStar (Y₀ + n) tt =
      (∏ p ∈ tPF x (Y₀ + n), eLF x A kStar dStar p tt) * ∏ i : Idx x, G i / Pn n i := by
    have hne_u (i : Idx x) : Pn n i ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦
      let hpr := (mem_filter.mp hp).2
      one_sub_oneDimU_ne_zero hpr.1 (by exact_mod_cast (hw4.trans_lt hpr.2).le)
        (shift_re_nn (hlogi i) _) (shift_re_nn (hlogi i) _)
    dsimp only [eLF]; rw [prod_eulerLocalFactor_eq_factorized (kStar := kStar)
      (S_Y := tPF x (Y₀ + n)) hx hd (fun p hp ↦ (mem_filter.mp hp).2)
      (primeFactors_sub_trunc hd (by omega)) tt]
    have hblk : (∏ i : Idx x, Pn n i * ∏ p ∈ mP kStar dStar (i.1 + 1),
          (1 - (p : ℂ) ^ (-s1 x A tt i)) * (1 - (p : ℂ) ^ (-s2 x A tt i))) *
        (∏ i : Idx x, G i / Pn n i) = ∏ i : Idx x, eBlk x A kStar dStar (i.1 + 1)
          (tt i).1 (tt i).2 := by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
      dsimp only [eBlk, G]; field_simp [hne_u i]
    dsimp only [aEu]; rw [← hblk]; ring
  simp_rw [h_eq]; simpa [mul_one] using (tendsto_finset_eulerLocalFactor hx hd tt).mul hratio
private lemma continuous_aEu {x A : ℝ} (hx : GoodX x A) {dStar : ℕ} (hd : GoodD x dStar)
    (kStar Y : ℕ) : Continuous (aEu x A kStar dStar Y) := by
  classical
  have hw4 : 4 ≤ wP x := by linarith [hx.2.2.1]
  have ca (i : Idx x) : Continuous fun tt : BoxDom x ↦ tt i := continuous_apply i
  let cv (i : Idx x) (p : ℕ) (hp : p.Prime) (hpw : wP x < (p : ℝ)) :=
    (continuous_oneDimV hp (by exact_mod_cast (hw4.trans_lt hpw).le)
      (hx.1 _ (Icc_of_fin i))).comp (ca i)
  refine ((continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    (continuous_eBlk (kStar := kStar) (dStar := dStar)
      (hx.1 _ (Icc_of_fin i))).comp (ca i))).mul (continuous_finsetProd _
    fun p hp ↦ continuous_fsum _ fun T _ ↦ continuous_const.mul (continuous_finsetProd _
      fun i _ ↦ cv i p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2))).mul
    (continuous_finsetProd _ fun p hp ↦
      continuous_finsetProd _ fun i _ ↦ continuous_const.add (cv i p
        (Nat.mem_primeFactors.mp hp).1 (hd.2.2 p hp)))
private lemma norm_integral_boxK_euler_le {x A C_η B_η : ℝ} {kStar dStar : ℕ} (hx : GoodX x A)
    (hd : GoodD x dStar) (hb : GoodB x A C_η B_η kStar dStar) :
    ‖∫ tt in bK x, iKer x A kStar dStar tt‖ ≤ bRHS x A C_η B_η kStar dStar := by
  let Y₀ := max 12 dStar
  have ca (i : Idx x) : Continuous fun tt : BoxDom x ↦ tt i := continuous_apply i
  have hc_blk : Continuous fun tt : BoxDom x ↦
      ‖∏ i : Idx x, eBlk x A kStar dStar (i.1 + 1) (tt i).1 (tt i).2‖ :=
    (continuous_finsetProd univ fun i _ ↦ (continuous_eBlk (kStar := kStar) (dStar := dStar)
      (hx.1 _ (Icc_of_fin i))).comp (ca i)).norm
  have hbdd := ((isCompact_bK x).image_of_continuousOn hc_blk.continuousOn).bddAbove
  let M₀ := sSup ((fun tt : BoxDom x ↦
    ‖∏ i : Idx x, eBlk x A kStar dStar (i.1 + 1) (tt i).1 (tt i).2‖) '' bK x)
  let C_dom := ((1 : ℝ) / (dStar : ℝ)) * max M₀ 0 * exp (48 * (KP x : ℝ) ^ 2 * sqPSum (wP x)) *
    ∏ p ∈ pF dStar, (1 + 4 / (p : ℝ)) ^ KP x
  have h_int_tend : Tendsto (fun n ↦ ∫ tt, (bK x).indicator (fun tt ↦
      aEu x A kStar dStar (Y₀ + n) tt * fwP x tt) tt) atTop
      (𝓝 (∫ tt, (bK x).indicator (iKer x A kStar dStar) tt)) :=
    tendsto_integral_of_dominated_convergence (fun tt ↦ C_dom * fwR x tt) (fun n ↦
      ((continuous_aEu hx hd kStar (Y₀ + n)).mul
        (continuous_fwP x)).aestronglyMeasurable.indicator (measurableSet_bK x))
      ((integrable_fwR x).const_mul C_dom) (fun n ↦ Eventually.of_forall fun tt ↦ by
        by_cases htt : tt ∈ bK x
        · simp only [indicator_of_mem htt, norm_mul, norm_fwP]
          exact mul_le_mul_of_nonneg_right (norm_approxEuler_le_dom hx hd hb.1 hb.2.2.1
            (fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩) htt) (fwR_nn x tt)
        · rw [indicator_of_notMem htt, norm_zero]
          exact mul_nonneg (by dsimp [C_dom]; positivity) (fwR_nn x tt))
      (Eventually.of_forall fun tt ↦ by
        by_cases htt : tt ∈ bK x
        · simp only [indicator_of_mem htt]
          exact (tendsto_approxEuler_pointwise hx hd (le_max_right _ _) tt).mul tendsto_const_nhds
        · simp only [indicator_of_notMem htt]; exact tendsto_const_nhds)
  refine le_of_tendsto (by simpa only [integral_indicator (measurableSet_bK x), Function.comp_def]
    using continuous_norm.continuousAt.tendsto.comp h_int_tend) (Eventually.of_forall fun n ↦
    norm_integral_boxK_approxEuler_le hx hd hb (by omega))
private lemma integrable_eulerInt_mul_fwProd {x A : ℝ} (hx : GoodX x A) {kStar dStar : ℕ}
    (hd : GoodD x dStar) : Integrable (iKer x A kStar dStar) := by
  have hc_eLF (p : PrimeGt (wP x)) :
      Continuous (fun tt : BoxDom x ↦ eLF x A kStar dStar p.1 tt) := by
    have hp0 : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.1.ne_zero; dsimp only [eLF]
    by_cases hpd : p.1 ∣ dStar
    · cases hm : matchFin (KP x) kStar p.1 with
      | none => simp_rw [eulerLocalFactor_of_dvd_of_none hpd hm]; exact continuous_const
      | some i => simp_rw [eulerLocalFactor_of_dvd_of_some hpd hm]; exact (continuous_const.mul
        (continuous_const.sub (c_cpow hp0 ((continuous_complexShift x A (i.1 + 1)).comp
          (continuous_fst.comp (continuous_apply i)))))).mul (continuous_const.sub
          (c_cpow hp0 ((continuous_complexShift x A (i.1 + 1)).comp
            (continuous_snd.comp (continuous_apply i)))))
    · simp_rw [eulerLocalFactor_of_not_dvd hpd, ← oneDimU_def]
      exact continuous_const.sub (continuous_fsum _ fun i _ ↦
        (continuous_oneDimU p.2.1.ne_zero).comp (continuous_apply i))
  refine ((integrable_fwR x).const_mul (((4 : ℝ) ^ (pF dStar).card / (dStar : ℝ)) *
      exp (3 * (KP x : ℝ) * log (1 + log x)))).mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ ((continuous_finsetProd (tPF x n) (f := fun p tt ↦ eLF x A kStar dStar p tt)
      fun p hp ↦ hc_eLF ⟨p, (mem_filter.mp hp).2⟩).mul (continuous_fwP x)).aestronglyMeasurable)
    (Eventually.of_forall fun tt ↦ by
      simpa only [zero_add, Pi.mul_apply] using
        (tendsto_finset_eulerLocalFactor (kStar := kStar) (Y₀ := 0) hx hd tt).mul
          (tendsto_const_nhds (x := fwP x tt)))) (Eventually.of_forall fun tt ↦ by
    dsimp only [iKer]; rw [norm_mul, norm_fwP]
    exact mul_le_mul_of_nonneg_right (norm_eulerInt_le hx hd tt) (fwR_nn x tt))
end BoxIntegralBound

/-! ### 4. Main Sieve Divisibility Integral Bound -/
section MainTheorem
private lemma eventually_log_rpow_mul_le {C s : ℝ} (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * (log x) ^ (-s) ≤ ε := by
  have ht := ((tendsto_rpow_neg_atTop hs).comp tendsto_log_atTop).const_mul C
  rw [mul_zero] at ht; exact (ht.eventually (Iio_mem_nhds hε)).mono fun _ h ↦ h.le
private lemma eK_le_one {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (s : ℝ) (hs : (k : ℝ) / 1000 < s) :
    ∀ᶠ x : ℝ in atTop, C * (KP x : ℝ) ^ k * (log x) ^ (-s) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (exp 1),
    eventually_log_rpow_mul_le (C := C) (sub_pos.mpr hs) 1 zero_lt_one] with x hx_exp hx_bd
  have hL0 : 0 < log x :=
    zero_lt_one.trans_le ((le_log_iff_exp_le (by linarith [exp_pos (1 : ℝ)])).mpr hx_exp)
  have hKk : (KP x : ℝ) ^ k ≤ (log x) ^ ((k : ℝ) / 1000) := (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (KParam_cast_le ((one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp).le) k).trans_eq
      (by rw [← rpow_natCast, ← rpow_mul hL0.le]; congr 1; ring)
  exact ((mr (ml hKk hC) (rpow_nonneg hL0.le _)).trans_eq
    (by rw [mul_assoc, ← rpow_add hL0]; congr 2; ring)).trans hx_bd
private lemma one_add_pow_KParam_le_exp_one {C δ : ℝ} {K : ℕ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hK : (K : ℝ) * (C * δ) ≤ 1) : (1 + C * δ) ^ K ≤ exp 1 :=
  (pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (C * δ)]) K).trans
    ((exp_nat_mul (C * δ) K).symm.le.trans (exp_le_exp.mpr hK))
private lemma inv_sieveMainProd_le {x A : ℝ} (hx : GoodX x A) :
    (sieveMainProd x A)⁻¹ ≤ exp ((KP x : ℝ) * log (log x)) := by
  have hx1 := gx1 hx; have hL0 := zero_lt_one.trans_le (gL1 hx)
  have hmp_ge : ((log x)⁻¹) ^ KP x ≤ sieveMainProd x A := by
    rw [sieveMainProd_def, show ((log x)⁻¹) ^ KP x = ∏ _k ∈ Icc 1 (KP x), (log x)⁻¹ by
      rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
    have hW : (1 : ℝ) ≤ (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) :=
      (one_le_div (by exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x))).mpr
        (by exact_mod_cast Nat.totient_le (modulusW x))
    have hi := inv_anti₀ (hx.1 k hk) (log_le_log (RParam_pos hx1 k)
      (RParam_le_self hx.2.2.2.2.2.1 hx1 (mem_Icc.mp hk).1 (mem_Icc.mp hk).2))
    exact (((one_mul _).symm.trans_le (mul_le_mul hW hi (inv_nonneg.mpr hL0.le)
      (by positivity))).trans (le_mul_of_one_le_right (mul_nonneg (by positivity)
        (inv_nonneg.mpr (hx.1 k hk).le)) one_le_gevreySieveConst)).trans_eq (by ring)
  exact (inv_anti₀ (pow_pos (inv_pos.mpr hL0) _) hmp_ge).trans_eq
    (by rw [inv_pow, inv_inv, ← exp_log hL0, ← exp_nat_mul, exp_log hL0])
private noncomputable def tailFac (I₀ c x : ℝ) : ℝ :=
  (KP x : ℝ) * (max I₀ 1) ^ (2 * KP x) * exp (3 * (KP x : ℝ) * log (1 + log x)) *
    exp ((KP x : ℝ) * log (log x)) * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ))
private lemma eventually_tail_absorb {c : ℝ} (hc0 : 0 < c) :
    let I₀ := ∫ t : ℝ, φ t; let c₁ := c / 4
    ∀ᶠ x : ℝ in atTop, tailFac I₀ c x ≤ exp (-c₁ * (log x) ^ (1 / 10 : ℝ)) ∧
      x ^ (-(15 / 100 : ℝ)) ≤ exp (-c₁ * (log x) ^ (1 / 10 : ℝ)) := by
  intro I₀ c₁
  have hc₁ : 0 < c₁ := by positivity
  let Mt := 1 + 2 * log (max I₀ 1)
  have hll : ∀ᶠ x : ℝ in atTop, log (log x) ≤ (log x) ^ (1 / 100 : ℝ) :=
    (tendsto_log_atTop.eventually (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) <
      1 / 100)).bound zero_lt_one).and (eventually_ge_atTop 1))).mono fun x ⟨hx, hL1⟩ ↦ by
      rwa [rnn (log_nonneg hL1), rnn (rpow_nonneg (zero_le_one.trans hL1) _), one_mul] at hx
  filter_upwards [eventually_ge_atTop (exp 1), hll, eventually_log_rpow_mul_le (C := Mt + 8)
    (s := (89 / 1000 : ℝ)) (by norm_num) c₁ hc₁, eventually_log_rpow_mul_le (C := c₁)
    (s := (9 / 10 : ℝ)) (by norm_num) (15 / 100 : ℝ) (by norm_num)] with x hx_exp hll htl hx15
  have hx1 := (one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp
  have hL1 := (le_log_iff_exp_le (by linarith)).mpr hx_exp; have hL0 := zero_lt_one.trans_le hL1
  have hL100 : 1 ≤ (log x) ^ (1 / 100 : ℝ) :=
    one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hlog_1p : log (1 + log x) ≤ 2 * (log x) ^ (1 / 100 : ℝ) := by
    have h2 := log_le_log (by linarith) (by linarith : 1 + log x ≤ 2 * log x)
    rw [log_mul (by norm_num) hL0.ne'] at h2; linarith [log_two_lt_d9, hL100]
  have h1 : 1 + 2 * log (max I₀ 1) + 3 * log (1 + log x) + log (log x) ≤
      (Mt + 8) * (log x) ^ (1 / 100 : ℝ) := by
    have := le_mul_of_one_le_right (by linarith [log_nonneg (le_max_right I₀ 1)] : 0 ≤ Mt) hL100
    dsimp only [Mt] at this ⊢; linarith [hL100]
  have hexp_le : (KP x : ℝ) * (1 + 2 * log (max I₀ 1) + 3 * log (1 + log x) + log (log x)) ≤
      c₁ * (log x) ^ (1 / 10 : ℝ) := by
    have hm := mr htl (rpow_nonneg hL0.le (1 / 10 : ℝ))
    rw [mul_assoc, ← rpow_add hL0, show -(89 / 1000 : ℝ) + 1 / 10 = 11 / 1000 by norm_num] at hm
    have h1p_nn : 0 ≤ 1 + 2 * log (max I₀ 1) + 3 * log (1 + log x) + log (log x) := by
      linarith [log_nonneg (le_max_right I₀ 1),
        log_nonneg (by linarith : (1 : ℝ) ≤ 1 + log x), log_nonneg hL1]
    refine (mul_le_mul (KParam_cast_le hx1.le) h1 h1p_nn (by positivity)).trans ?_
    rwa [← mul_assoc, mul_comm ((log x) ^ (1 / 1000 : ℝ)), mul_assoc, ← rpow_add hL0,
      show (1 / 1000 : ℝ) + 1 / 100 = 11 / 1000 by norm_num]
  refine ⟨?_, ?_⟩
  · have hK : (KP x : ℝ) ≤ exp (KP x) := by linarith [add_one_le_exp (KP x : ℝ)]
    have hI : (max I₀ 1) ^ (2 * KP x) = exp ((KP x : ℝ) * (2 * log (max I₀ 1))) := by
      rw [← exp_log (by positivity : 0 < max I₀ 1), ← exp_nat_mul, exp_log (by positivity)]
      congr 1; push_cast; ring
    calc tailFac I₀ c x
        ≤ exp (KP x) * exp ((KP x : ℝ) * (2 * log (max I₀ 1))) *
            exp (3 * (KP x : ℝ) * log (1 + log x)) * exp ((KP x : ℝ) * log (log x)) *
            exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) := by
          dsimp only [tailFac]; rw [hI]; gcongr
      _ = exp ((KP x : ℝ) * (1 + 2 * log (max I₀ 1) + 3 * log (1 + log x) + log (log x)) -
            (c / 2) * (log x) ^ (1 / 10 : ℝ)) := by
          simp only [← exp_add]; congr 1; ring
      _ ≤ exp (-c₁ * (log x) ^ (1 / 10 : ℝ)) := by
          refine exp_le_exp.mpr ?_; dsimp [c₁] at hexp_le ⊢; linarith
  · have hc_log : c₁ * (log x) ^ (1 / 10 : ℝ) ≤ (15 / 100 : ℝ) * log x := by
      have hm := mr hx15 hL0.le
      rwa [mul_assoc, ← rpow_add_one hL0.ne',
        show -(9 / 10 : ℝ) + 1 = 1 / 10 by norm_num] at hm
    rw [rpow_def_of_pos (by linarith : 0 < x), mul_comm (log x)]
    exact exp_le_exp.mpr (by linarith)

/-- Equation `\eqref{eq:sieve-divisibility-integral}` of Lemma `\label{lem:sieve-integral}`
(`v3`): for `2 ≤ kStar ≤ K₊(x)` and squarefree `1 ≤ dStar ≤ x^(1/5)` with prime factors
`> w(x)`, bounds `(sieveMeasure σ x A).real {n | dStar ∣ signedShift σ n kStar}` by local
integrals. -/
theorem eventually_sieveMeasure_dvd_integral_le :
    ∃ C_I > 0, ∃ c₁ > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (σ : Bool) (kStar dStar : ℕ), 2 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
        1 ≤ dStar → (dStar : ℝ) ≤ x ^ (1 / 5 : ℝ) → Squarefree dStar →
        (∀ p ∈ dStar.primeFactors, wParam x < (p : ℝ)) →
        (sieveMeasure σ x A).real {n : ℕ | dStar ∣ signedShift σ n kStar} ≤
          C_I * ((2 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) *
              (∏ k ∈ (Finset.Icc 1 (KParam x)).filter
                  (fun k ↦ (matchingPrimes kStar dStar k).Nonempty),
                sieveLocalIntegral x A kStar dStar k) +
            C_I * ((4 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) *
              Real.exp (-c₁ * (Real.log x) ^ (1 / 10 : ℝ)) := by
  obtain ⟨C_η, hC_η, hmatched⟩ := eventually_oneDimMatchedAbsIntegral_le
  obtain ⟨B_η, hB_η, habs⟩ := eventually_oneDimAbsIntegral_le
  obtain ⟨C_N, hC_N, hNk⟩ := eventually_oneDimSieveIntegral_approx
  obtain ⟨C_t, hC_t, c, hc0, _, htail_fn⟩ := exists_gevrey_tail_decay'
  let I₀ := ∫ t : ℝ, φ t; let c₁ := c / 4; let C_I := max (2 * exp 3) (4 * I₀ * C_t + 4)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun t ↦ φ_nn t
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨C_I, by positivity, c₁, by positivity, fun {A} hA ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (exp 1), eventually_one_le_KParam,
    eventually_KParam_lt_wParam, eventually_log_RParam_ge hA, eventually_wParam_le_RParam hA,
    eventually_sieveMass_asymp hA, eventually_sieveSum_crt_approx hA, hmatched hA, habs hA,
    hNk hA, (tendsto_log_atTop.eventually (eventually_gt_atTop ((20 / 3 : ℝ) *
      max 12 (exp 1)))).mono (fun x h ↦ show max 12 (exp 1) < wP x by rw [wParam_def]; linarith),
    eK_le_one (C := max (4 * B_η / log 2) 8 * (20 / 3)) (by positivity) 1 1 (by norm_num),
    eK_le_one hC_η.le 1 (7 / 10) (by norm_num), eK_le_one hC_N.le 1 (7 / 10) (by norm_num),
    eK_le_one (C := 48 * B_η ^ 2 * (4 * log 4) * (20 / 3)) (by positivity) 2 1 (by norm_num),
    eventually_tail_absorb hc0] with x hx_exp hK1 hKw hRlog hwR ⟨_, hmass⟩ hcrt
    hm_x ha_x hNk_x hwb hBKl hηl hNl hsql ⟨ht_abs, hx15⟩
  have hx1 := (one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp; have hx0 := zero_lt_one.trans hx1
  have hL1 := (le_log_iff_exp_le hx0).mpr hx_exp; have hL0 := zero_lt_one.trans_le hL1
  have hw12 := (le_max_left 12 (exp 1)).trans hwb.le
  have hw_exp := (le_max_right 12 (exp 1)).trans_lt hwb; have hw0 : 0 < wP x := by linarith
  have hlog : logRPos x A := fun k hk ↦ lt_of_lt_of_le (by positivity) (hRlog k hk)
  have hxG : GoodX x A :=
    ⟨hlog, hK1, hw12, hKw, hx_exp, hA, fun k hk ↦ by linarith [hwR k hk, hw12]⟩
  have hmp := sieveMainProd_pos hlog; have hδ : 0 ≤ δ7 x := rpow_nonneg hL0.le _
  have hBKm : max (4 * B_η / log 2) 8 * (KP x : ℝ) ≤ wP x := by
    have hm := mr hBKl hL0.le
    rw [pow_one, rpow_neg_one, mul_assoc, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one] at hm
    rw [wParam_def]; linarith
  have h8Kw := (mr (le_max_right _ _) (Nat.cast_nonneg _)).trans hBKm
  have hBKl2 : 4 * B_η * (KP x : ℝ) ≤ log 2 * wP x := by
    have h2 := ml ((mr (le_max_left _ _) (Nat.cast_nonneg _)).trans hBKm) hlog2.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hlog2.ne'] at h2
  have hBK := hBKl2.trans (mul_le_of_le_one_left hw0.le (by linarith [log_two_lt_d9]))
  have hηp := one_add_pow_KParam_le_exp_one hC_η.le hδ
    (by simpa [pow_one, mul_assoc, mul_comm C_η] using hηl)
  have hNp := one_add_pow_KParam_le_exp_one hC_N.le hδ
    (by simpa [pow_one, mul_assoc, mul_comm C_N] using hNl)
  have hsq : 48 * B_η ^ 2 * (KP x : ℝ) ^ 2 * sqPSum (wP x) ≤ 1 :=
    (ml ((EulerProduct.tsum_prime_gt_one_div_sq_le (wParam_def x ▸ hw_exp)).trans
      ((div_le_div_of_nonneg_left (by positivity) (mul_pos hw0 zero_lt_one)
        (ml ((le_log_iff_exp_le hw0).mpr hw_exp.le) hw0.le)).trans_eq (by rw [mul_one])))).trans
      (by rw [wParam_def]; simpa [div_eq_mul_inv, rpow_neg_one, mul_assoc, mul_comm,
        mul_left_comm] using hsql)
  have hNk_p : ∀ k ∈ Icc 1 (KP x), 0 < N₁ x A k := fun k hk ↦ (hNk_x k hk).2
  have hNkp : ∏ k ∈ Icc 1 (KP x), N₁ x A k ≤ exp 1 * sieveMainProd x A := by
    have hNk_le : ∀ k ∈ Icc 1 (KP x), N₁ x A k ≤ (1 + C_N * δ7 x) *
        (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RP x A k))) *
          gevreySieveConst) := by
      intro k hk
      have h1 := (abs_le.mp (hNk_x k hk).1).2
      have hW : 0 ≤ (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RP x A k)) :=
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hlog k hk).le)
      linarith [ml (le_mul_of_one_le_right hW one_le_gevreySieveConst) (mul_nonneg hC_N.le hδ)]
    calc ∏ k ∈ Icc 1 (KP x), N₁ x A k
        ≤ ∏ k ∈ Icc 1 (KP x), (1 + C_N * δ7 x) *
            (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RP x A k))) *
              gevreySieveConst) :=
          prod_le_prod₀ (fun k hk ↦ (hNk_p k hk).le) hNk_le
      _ = (1 + C_N * δ7 x) ^ KP x * sieveMainProd x A := by
          rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← sieveMainProd_def]
      _ ≤ exp 1 * sieveMainProd x A := mr hNp hmp.le
  intro σ kStar dStar hk2 hkPlus hd1 hd_le hdsq hd_gt
  have hdG : GoodD x dStar := ⟨hd1, hdsq, hd_gt⟩
  have hdp : (0 : ℝ) < dStar := Nat.cast_pos.mpr hd1
  let j := (pF dStar).card; let P := lPr x A kStar dStar; let M := sieveMainProd x A
  let E := exp (-c₁ * (log x) ^ (1 / 10 : ℝ))
  let T := ‖∫ tt in (bK x)ᶜ, iKer x A kStar dStar tt‖
  have hdP : Nat.Coprime dStar (primorialW x) := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne; have hp := Nat.minFac_prime hne
    exact hp.not_dvd_one (((prime_coprime_primorialW_iff hw0.le hp).mpr (hd_gt _
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _),
        by omega⟩))) ▸ Nat.dvd_gcd (dvd_refl _) (dvd_trans (Nat.minFac_dvd _)
        (Nat.gcd_dvd_right _ _)))
  have ⟨_, hlo, _, hx38, _⟩ := hmass σ; have hP_nn : 0 ≤ P := prod_nonneg fun _ _ ↦ sLI_nn
  have heu := integrable_eulerInt_mul_fwProd (kStar := kStar) hxG hdG
  have hmt : |sieveMainTerm φTilt x A kStar dStar| ≤
      ‖∫ tt in bK x, iKer x A kStar dStar tt‖ + T := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, sieveMainTerm_eq_integral_eulerInt x A hxG h8Kw
      kStar dStar hdG hdP, ← integral_add_compl (measurableSet_bK x) heu]
    exact norm_add_le _ _
  have hbx := norm_integral_boxK_euler_le hxG hdG ⟨hB_η, hC_η.le, hBK, hNk_p,
    fun k hk ↦ by simpa only [eBlk, norm_mul, norm_prod] using hm_x k hk kStar dStar,
    fun k hk ↦ ha_x k hk⟩
  have hbx_d : bRHS x A C_η B_η kStar dStar / M ≤ exp 3 * ((2 : ℝ) ^ j / dStar) * P := by
    refine (div_le_iff₀ hmp).mpr ?_; rw [bRHS]; have h1 := exp_le_exp.mpr hsq
    have h2 : 0 ≤ ∏ k ∈ Icc 1 (KP x), N₁ x A k := prod_nonneg fun k hk ↦ (hNk_p k hk).le
    have h2j : exp (4 * B_η * (KP x : ℝ) * j / wP x) ≤ (2 : ℝ) ^ j := (exp_le_exp.mpr
      ((div_le_iff₀ hw0).mpr ((mr hBKl2 (Nat.cast_nonneg j)).trans_eq (by ring)))).trans_eq
        ((exp_nat_mul (log 2) j).trans (by rw [exp_log (by norm_num)]))
    have he3 : (exp 1 * exp 1 * exp 1 : ℝ) = exp 3 := by rw [← exp_add, ← exp_add]; norm_num
    calc _ ≤ ((1 : ℝ) / dStar) * exp 1 * (exp 1 * M) * P * (exp 1 * (2 : ℝ) ^ j) := by
          rw [exp_add]; gcongr
      _ = exp 3 * ((2 : ℝ) ^ j / dStar) * P * M := by rw [← he3]; ring
  have ht_d : T / M ≤ (2 * I₀ * C_t) * ((4 : ℝ) ^ j / dStar) * E := by
    have htb := htail_fn ((log x) ^ (1 / 5 : ℝ)) (rpow_nonneg hL0.le _)
    rw [sqrt_eq_rpow, ← rpow_mul hL0.le, show (1 / 5 : ℝ) * (1 / 2 : ℝ) = 1 / 10 by norm_num]
      at htb
    have h1 := ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on heu.integrableOn.norm
      ((integrable_fwR x).integrableOn.const_mul _) (measurableSet_bK x).compl fun tt _ ↦ by
        dsimp only [iKer]; rw [norm_mul, norm_fwP]
        exact mr (norm_eulerInt_le hxG hdG tt) (fwR_nn x tt))).trans_eq (integral_const_mul _ _)
    exact (div_eq_mul_inv T M).trans_le ((mul_le_mul (h1.trans (ml (integral_compl_boxK_fwReal_le
      htb))) (inv_sieveMainProd_le hxG) (by positivity) (by positivity)).trans
      ((le_of_eq (by dsimp only [tailFac]; ring)).trans (ml ht_abs)))
  have hct : 4 * x ^ (-(35 / 100 : ℝ)) ≤ 4 * ((4 : ℝ) ^ j / dStar) * E := by
    have hinv : (x ^ (1 / 5 : ℝ))⁻¹ ≤ (4 : ℝ) ^ j / dStar :=
      ((inv_anti₀ hdp hd_le).trans_eq (one_div (dStar : ℝ)).symm).trans
        (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) hdp.le)
    rw [show x ^ (-(35 / 100 : ℝ)) = (x ^ (1 / 5 : ℝ))⁻¹ * x ^ (-(15 / 100 : ℝ)) by
      rw [← rpow_neg hx0.le, ← rpow_add hx0]; congr 2; norm_num]
    exact (ml (mul_le_mul hinv hx15 (by positivity) (by positivity)) (by norm_num)).trans_eq
      (by ring)
  have hmd : |sieveMainTerm φTilt x A kStar dStar| / M ≤ exp 3 * ((2 : ℝ) ^ j / dStar) * P +
      (2 * I₀ * C_t) * ((4 : ℝ) ^ j / dStar) * E := ((div_le_div_of_nonneg_right (hmt.trans
    (add_le_add hbx le_rfl)) hmp.le).trans_eq (add_div _ _ _)).trans (add_le_add hbx_d ht_d)
  calc (sieveMeasure σ x A).real {n : ℕ | dStar ∣ signedShift σ n kStar}
      ≤ 2 * (|sieveMainTerm φTilt x A kStar dStar| / M) + 4 * x ^ (-(35 / 100 : ℝ)) :=
        sieveMeasure_real_dvd_le_of_crt hx38 hlo hmp
          (hcrt σ kStar (by omega) hkPlus dStar hd1 hdsq hdP) hx0
    _ ≤ (2 * exp 3) * ((2 : ℝ) ^ j / dStar) * P +
          (4 * I₀ * C_t + 4) * ((4 : ℝ) ^ j / dStar) * E := by linarith [ml hmd zero_le_two, hct]
    _ ≤ C_I * ((2 : ℝ) ^ j / dStar) * P + C_I * ((4 : ℝ) ^ j / dStar) * E := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]

end MainTheorem

end Papers.arxiv_2604_15042
