module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2605_26482.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2605_26482.Finiteness
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Finiteness of connected components over the rationals for complex characters

This module proves that the closure of the range of `\sigma_{r,\Q,\chi}` in `ℂ` has finitely many
connected components for every `r > 1` and every complex Dirichlet character `\chi` of modulus
`m`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_26482.connectedComponentCount_lt_top_of_rat`: finiteness of
  `C_{r,\Q,\chi}` for every `r > 1` and every complex Dirichlet character `\chi`.

## Source correspondence

* Section 3 (`arXiv:2605.26482`, finiteness of `C_{r,\Q,\chi}` for complex characters and
  `r > 1`): `connectedComponentCount_lt_top_of_rat`.
-/

public section

open Filter IsDedekindDomain MeasureTheory Topology
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Character reduction, basis equivalence, and topological helpers -/

private lemma isRealCharacter_of_mod_zero (χ : DirichletCharacter ℂ 0) :
    IsRealCharacter χ := fun n ↦ by
  by_cases hn : IsUnit n
  · rcases Int.isUnit_iff.mp hn with rfl | rfl
    · exact Or.inr (Or.inr (map_one χ))
    · have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
      have hfac : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
      · exact Or.inl (eq_neg_of_add_eq_zero_left h2)
  · exact Or.inr (Or.inl (χ.map_nonunit hn))

private lemma exists_unit_im_ne_zero {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : ¬ IsRealCharacter χ) : ∃ u : (ZMod m)ˣ, (χ u).im ≠ 0 := by
  by_contra hall; push Not at hall
  refine hχ fun n ↦ ?_
  by_cases hn : IsUnit n
  · obtain ⟨u, rfl⟩ := hn; have him : (χ u).im = 0 := hall u
    have hsq : (χ u).re ^ 2 = 1 := by
      have hnsq := congrArg (· ^ 2) (χ.unit_norm_eq_one u)
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), him] at hnsq; nlinarith
    rcases mul_eq_zero.mp (by linear_combination hsq : ((χ u).re - 1) * ((χ u).re + 1) = 0) with
        h1 | h2
    · exact Or.inr (Or.inr (Complex.ext (sub_eq_zero.mp h1) (by simp [him])))
    · exact Or.inl (Complex.ext (eq_neg_of_add_eq_zero_left h2) (by simp [him]))
  · exact Or.inr (Or.inl (χ.map_nonunit hn))

private noncomputable def basisC (θ₀ : ℂ) : ℝ := 1 + (|θ₀.re| + 1) / |θ₀.im|

private lemma one_le_basisC {θ₀ : ℂ} (hθ₀ : θ₀.im ≠ 0) : 1 ≤ basisC θ₀ := by
  rw [basisC]; linarith [div_nonneg (by positivity : 0 ≤ |θ₀.re| + 1) (abs_pos.mpr hθ₀).le]

private noncomputable def basisPhi (θ₀ : ℂ) (hθ₀ : θ₀.im ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * θ₀
  map_add' p q := by simp only [Prod.fst_add, Complex.ofReal_add, Prod.snd_add]; ring
  map_smul' c p := by
    change ((c * p.1 : ℝ) : ℂ) + ((c * p.2 : ℝ) : ℂ) * θ₀ = c • ((p.1 : ℂ) + (p.2 : ℂ) * θ₀)
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  invFun z := (z.re - z.im * (θ₀.re / θ₀.im), z.im / θ₀.im)
  left_inv p := by
    ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_add, add_zero]
    · field_simp [hθ₀]; ring
    · field_simp [hθ₀]
  right_inv z := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_add, add_zero]
    · field_simp [hθ₀]; ring
    · field_simp [hθ₀]
  continuous_toFun := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  continuous_invFun := (Complex.continuous_re.sub
    (Complex.continuous_im.mul continuous_const)).prodMk (Complex.continuous_im.div_const _)

private lemma basisPhi_apply_fst_zero (θ₀ : ℂ) (hθ₀ : θ₀.im ≠ 0) (x : ℝ) :
    basisPhi θ₀ hθ₀ (x, 0) = (x : ℂ) := by simp [basisPhi]

private lemma basisPhi_symm_ofReal (θ₀ : ℂ) (hθ₀ : θ₀.im ≠ 0) (x : ℝ) :
    (basisPhi θ₀ hθ₀).symm (x : ℂ) = (x, 0) := by
  change ((x : ℂ).re - (x : ℂ).im * (θ₀.re / θ₀.im), (x : ℂ).im / θ₀.im) = (x, 0); simp

private lemma basisPhi_symm_mul (θ₀ : ℂ) (hθ₀ : θ₀.im ≠ 0) (y : ℝ) :
    (basisPhi θ₀ hθ₀).symm ((y : ℂ) * θ₀) = (0, y) := by
  have h : (y : ℂ) * θ₀ = basisPhi θ₀ hθ₀ (0, y) := by simp [basisPhi]
  rw [h, (basisPhi θ₀ hθ₀).symm_apply_apply]

private lemma abs_basisPhi_symm_fst_le {θ₀ : ℂ} (hθ₀ : θ₀.im ≠ 0) (z : ℂ) :
    |((basisPhi θ₀ hθ₀).symm z).1| ≤ basisC θ₀ * ‖z‖ := by
  change |z.re - z.im * (θ₀.re / θ₀.im)| ≤ (1 + (|θ₀.re| + 1) / |θ₀.im|) * ‖z‖
  have hre := Complex.abs_re_le_norm z; have him := Complex.abs_im_le_norm z
  have hθim : 0 < |θ₀.im| := abs_pos.mpr hθ₀
  calc |z.re - z.im * (θ₀.re / θ₀.im)|
      ≤ |z.re| + |z.im| * (|θ₀.re| / |θ₀.im|) := by
        simpa only [abs_mul, abs_div] using abs_sub z.re (z.im * (θ₀.re / θ₀.im))
    _ ≤ ‖z‖ + ‖z‖ * (|θ₀.re| / |θ₀.im|) := by gcongr
    _ = (1 + |θ₀.re| / |θ₀.im|) * ‖z‖ := by ring
    _ ≤ (1 + (|θ₀.re| + 1) / |θ₀.im|) * ‖z‖ := by gcongr; linarith

private lemma abs_basisPhi_symm_snd_le {θ₀ : ℂ} (hθ₀ : θ₀.im ≠ 0) (z : ℂ) :
    |((basisPhi θ₀ hθ₀).symm z).2| ≤ basisC θ₀ * ‖z‖ := by
  change |z.im / θ₀.im| ≤ (1 + (|θ₀.re| + 1) / |θ₀.im|) * ‖z‖
  have him := Complex.abs_im_le_norm z; have hθim : 0 < |θ₀.im| := abs_pos.mpr hθ₀
  have hle : 1 / |θ₀.im| ≤ 1 + (|θ₀.re| + 1) / |θ₀.im| := by
    have h1 : 1 / |θ₀.im| ≤ (|θ₀.re| + 1) / |θ₀.im| := by gcongr; linarith [abs_nonneg θ₀.re]
    linarith
  calc |z.im / θ₀.im| = (1 / |θ₀.im|) * |z.im| := by rw [abs_div, div_eq_mul_inv, one_div, mul_comm]
    _ ≤ (1 + (|θ₀.re| + 1) / |θ₀.im|) * ‖z‖ := by gcongr

private lemma isClosed_connectedComponentIn {α : Type*} [TopologicalSpace α] {F : Set α}
    (hF : IsClosed F) (x : α) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact closure_subset_iff_isClosed.mp <|
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (hF.closure_subset_iff.mpr (connectedComponentIn_subset F x))
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

private lemma enatCard_connectedComponents_le_of_finite_connected_cover {X : Type*}
    [TopologicalSpace X] {S : Set X} {N : ℕ} {E : Fin N → Set X}
    (hcov : S = ⋃ i : Fin N, E i) (hconn : ∀ i : Fin N, IsConnected (E i)) :
    ENat.card (ConnectedComponents S) ≤ N := by
  classical
  have hE_sub : ∀ i : Fin N, E i ⊆ S := fun i ↦ hcov ▸ Set.subset_iUnion E i
  let x : Fin N → X := fun i ↦ (hconn i).nonempty.some
  have hxE : ∀ i : Fin N, x i ∈ E i := fun i ↦ (hconn i).nonempty.some_mem
  have hf_surj : Function.Surjective
      (fun i : Fin N ↦ ConnectedComponents.mk (⟨x i, hE_sub i (hxE i)⟩ : S)) := by
    intro c; obtain ⟨⟨y, hyS⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hyE⟩ := Set.mem_iUnion.mp (hcov ▸ hyS)
    refine ⟨i, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
    have hpre : IsPreconnected (((↑) : S → X) ⁻¹' E i) := by
      refine IsInducing.subtypeVal.isPreconnected_image.mp ?_
      rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hE_sub i)]
      exact (hconn i).isPreconnected
    exact hpre.subset_connectedComponent hyE (hxE i)
  simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
    ENat.card_le_card_of_injective (Function.injective_surjInv hf_surj)

/-! ### 1D greedy closure lemma -/

private lemma closure_finsetSum_eq_Icc (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sum : Summable a) (ha_greedy : ∀ k, a k ≤ ∑' j : ℕ, a (k + 1 + j)) :
    closure (Set.range (fun F : Finset ℕ ↦ ∑ k ∈ F, a k)) = Set.Icc 0 (∑' k, a k) := by
  refine subset_antisymm (closure_minimal ?_ isClosed_Icc) ?_
  · rintro _ ⟨F, rfl⟩
    exact ⟨Finset.sum_nonneg fun k _ ↦ ha_nn k, ha_sum.sum_le_tsum F fun k _ ↦ ha_nn k⟩
  · intro x hx
    let step : ℕ → ℝ × Finset ℕ → ℝ × Finset ℕ := fun k st ↦
      if st.1 + a k ≤ x then (st.1 + a k, insert k st.2) else st
    let seq : ℕ → ℝ × Finset ℕ := Nat.rec (0, ∅) step
    have hseq_sum : ∀ N : ℕ, (seq N).1 = ∑ k ∈ (seq N).2, a k ∧ ∀ k ∈ (seq N).2, k < N := by
      intro N; induction N with
      | zero => simp [seq]
      | succ N ih =>
          dsimp only [seq, step]; split_ifs with hle
          · have hN : N ∉ (seq N).2 := fun hmem ↦ (ih.2 N hmem).false
            refine ⟨by rw [Finset.sum_insert hN, add_comm, ih.1], fun k hk ↦ ?_⟩
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact Nat.lt_succ_self _
            · exact (ih.2 k hk').trans (Nat.lt_succ_self _)
          · exact ⟨ih.1, fun k hk ↦ (ih.2 k hk).trans (Nat.lt_succ_self _)⟩
    have hseq_inv : ∀ N : ℕ, (seq N).1 ≤ x ∧ x ≤ (seq N).1 + ∑' j : ℕ, a (j + N) := by
      intro N; induction N with
      | zero =>
          rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
          change (0 : ℝ) ≤ x ∧ x ≤ 0 + ∑' j : ℕ, a (j + 0)
          exact ⟨hx0, by simpa only [zero_add, add_zero] using hx1⟩
      | succ N ih =>
          have htail : ∑' j : ℕ, a (j + N) = a N + ∑' j : ℕ, a (j + (N + 1)) := by
            simpa only [Function.comp_apply, zero_add, add_assoc, add_comm 1 N] using
              (ha_sum.comp_injective (add_left_injective N)).tsum_eq_zero_add
          dsimp only [seq, step]; split_ifs with hle
          · exact ⟨hle, by linarith [ih.2, htail]⟩
          · have hgr : a N ≤ ∑' j : ℕ, a (j + (N + 1)) :=
              (ha_greedy N).trans_eq (tsum_congr fun j ↦ by rw [add_comm j (N + 1)])
            exact ⟨ih.1, by linarith [not_le.mp hle]⟩
    have hlim : Tendsto (fun N : ℕ ↦ (seq N).1) atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_sum_nat_add a))
        tendsto_const_nhds (fun N ↦ by linarith [(hseq_inv N).2]) (fun N ↦ (hseq_inv N).1)
    exact mem_closure_of_tendsto hlim
      (Eventually.of_forall fun N ↦ ⟨(seq N).2, (hseq_sum N).1.symm⟩)

/-! ### Primes in arithmetic progressions on dyadic intervals -/

private lemma primeCount_primesCongruent_eq_card {m a : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.primeCount ℚ
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % m = a % m} x =
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = (a : ZMod m))).card :
        ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card]; congr 1
  refine Finset.card_bij (fun 𝔭 _ ↦ Ideal.absNorm 𝔭.asIdeal) ?_ ?_ ?_
  · intro 𝔭 h𝔭
    rw [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_ofPred_eq] at h𝔭
    have hp : Nat.Prime (Ideal.absNorm 𝔭.asIdeal) := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]; exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, (Nat.le_floor_iff hx).mpr h𝔭.1⟩,
      hp, (ZMod.natCast_eq_natCast_iff' _ _ m).mpr h𝔭.2⟩
  · intro 𝔭₁ _ 𝔭₂ _ heq
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at heq
    exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext heq)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨𝔭, h𝔭⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2.1
    refine ⟨𝔭, Finset.mem_filter.mpr ⟨?_, ?_⟩, h𝔭⟩
    · rw [TauCeti.mem_normLE, h𝔭]; exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx)
    · rw [Set.mem_ofPred_eq, h𝔭]; exact (ZMod.natCast_eq_natCast_iff' p a m).mp hp.2.2

private lemma eventually_card_primes_Ioc_ge {m : ℕ} (hm : 0 < m) {a : ℕ}
    (ha : IsUnit (a : ZMod m)) (K : ℕ) :
    ∀ᶠ x : ℝ in atTop, K ≤ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = (a : ZMod m))).card := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal % m = a % m}
  let δ : ℝ := 1 / (Nat.totient m : ℝ)
  have hδ_pos : 0 < δ := div_pos one_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm))
  have hlim : Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ S x / (x / Real.log x)) atTop (𝓝 δ) :=
    NumberField.Chebotarev.tendsto_primeCount_primesCongruent m a ha
  have hlog_ratio : Tendsto (fun x : ℝ ↦ 2 * Real.log x / Real.log (2 * x)) atTop (𝓝 2) := by
    have hden : Tendsto (fun x : ℝ ↦ 1 + Real.log 2 / Real.log x) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hinv : Tendsto (fun x : ℝ ↦ 2 / (1 + Real.log 2 / Real.log x)) atTop (𝓝 2) := by
      convert (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero using 1; norm_num
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [Real.log_mul two_ne_zero (zero_lt_one.trans hx).ne']; field_simp [hlogx]; ring
  have h2x_lim : Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ S (2 * x) / (x / Real.log x))
      atTop (𝓝 (2 * δ)) := by
    have hmul := (hlim.comp (tendsto_id.const_mul_atTop zero_lt_two)).mul hlog_ratio
    rw [mul_comm δ 2] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hlog2x : Real.log (2 * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp only [Function.comp_apply, id_eq]; field_simp [(zero_lt_one.trans hx).ne', hlogx, hlog2x]
  have hdiff_lim : Tendsto
      (fun x : ℝ ↦ (TauCeti.primeCount ℚ S (2 * x) - TauCeti.primeCount ℚ S x) / (x / Real.log x))
      atTop (𝓝 δ) := by
    simpa only [show 2 * δ - δ = δ by ring] using
      (h2x_lim.sub hlim).congr fun x ↦ (sub_div _ _ _).symm
  have hscale := TauCeti.Real.tendsto_div_log_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hdiff_lim (Ioi_mem_nhds (by linarith : δ / 2 < δ)),
    hscale.eventually_gt_atTop 0,
    hscale.eventually_ge_atTop ((K : ℝ) / (δ / 2))] with x hx1 hratio hpos hbig
  have hK_le : (K : ℝ) ≤ TauCeti.primeCount ℚ S (2 * x) - TauCeti.primeCount ℚ S x :=
    ((div_le_iff₀' (half_pos hδ_pos)).mp hbig).trans ((lt_div_iff₀ hpos).mp hratio).le
  let P : ℕ → Prop := fun p ↦ Nat.Prime p ∧ (p : ZMod m) = (a : ZMod m)
  classical
  have hcard1 := primeCount_primesCongruent_eq_card (m := m) (a := a) (by linarith : 0 ≤ x)
  have hcard2 := primeCount_primesCongruent_eq_card (m := m) (a := a) (by linarith : 0 ≤ 2 * x)
  have h1_le : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  have hfl : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  have hpart : (Finset.Icc 1 ⌊2 * x⌋₊).filter P =
      (Finset.Icc 1 ⌊x⌋₊).filter P ∪ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter P := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hp : P p <;> simp [hp]; omega
  have hdisj : Disjoint ((Finset.Icc 1 ⌊x⌋₊).filter P) ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter P) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp1; rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
      omega
  have hcard_eq : TauCeti.primeCount ℚ S (2 * x) - TauCeti.primeCount ℚ S x =
      (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter P).card : ℝ) := by
    rw [hcard2, hcard1, hpart, Finset.card_union_of_disjoint hdisj, Nat.cast_add]; ring
  rw [hcard_eq] at hK_le
  exact Nat.cast_le.mp hK_le

/-! ### Divisor sum multiplicativity and prime-power estimates -/

private noncomputable def pnatOf (n : ℕ) : ℕ+ :=
  ⟨max n 1, Nat.lt_of_lt_of_le zero_lt_one (le_max_right n 1)⟩

private lemma pnatOf_coe_of_pos {n : ℕ} (hn : 0 < n) : (pnatOf n : ℕ) = n := max_eq_left hn

private lemma natDivisorSum_mul_of_coprime (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    {a b : ℕ+} (hcop : Nat.Coprime (a : ℕ) (b : ℕ)) :
    natDivisorSum r χ (a * b) = natDivisorSum r χ a * natDivisorSum r χ b := by
  have hisCop : IsCoprime ((ratIdealsEquivPNat.symm a : (Ideal (𝓞 ℚ))⁰) : Ideal (𝓞 ℚ))
      ((ratIdealsEquivPNat.symm b : (Ideal (𝓞 ℚ))⁰) : Ideal (𝓞 ℚ)) := by
    rw [ratIdealsEquivPNat_symm_coe, ratIdealsEquivPNat_symm_coe,
      Ideal.isCoprime_span_singleton_iff]
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    exact ⟨(u : 𝓞 ℚ), (v : 𝓞 ℚ), by exact_mod_cast huv⟩
  have hbridge : ∀ x : ℕ+,
      natDivisorSum r χ x = idealDivisorSum r ℚ χ (ratIdealsEquivPNat.symm x) := fun x ↦ by
    rw [idealDivisorSum_rat_eq, MulEquiv.apply_symm_apply]
  rw [hbridge (a * b), hbridge a, hbridge b, map_mul,
    idealDivisorSum_mul_of_isCoprime r ℚ χ hisCop]

private lemma natDivisorSum_prime_pow (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    natDivisorSum (r : ℂ) χ (pnatOf (p ^ a)) =
      ∑ k ∈ Finset.range (a + 1), (((p : ℝ) ^ (-r) : ℝ) : ℂ) ^ k * (χ p) ^ k := by
  rw [natDivisorSum_def, pnatOf_coe_of_pos (pow_pos hp.pos a),
    Nat.sum_divisors_prime_pow hp (f := fun d ↦ ((d : ℝ) : ℂ) ^ (-(r : ℂ)) * χ d)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : ((p ^ k : ℕ) : ℝ) ^ (-r) = ((p : ℝ) ^ (-r)) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hc : (((p ^ k : ℕ) : ℝ) : ℂ) ^ (-(r : ℂ)) = ((((p ^ k : ℕ) : ℝ) ^ (-r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [hc, hcast, Complex.ofReal_pow, Nat.cast_pow, map_pow]

private lemma natDivisorSum_eq_prod_primeFactors (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (n : ℕ+) :
    natDivisorSum r χ n =
      ∏ p ∈ (n : ℕ).primeFactors, natDivisorSum r χ (pnatOf (p ^ (n : ℕ).factorization p)) := by
  suffices h : ∀ k : ℕ, ∀ n : ℕ+, (n : ℕ).primeFactors.card = k →
      natDivisorSum r χ n = ∏ p ∈ (n : ℕ).primeFactors,
        natDivisorSum r χ (pnatOf (p ^ (n : ℕ).factorization p)) from
    h (n : ℕ).primeFactors.card n rfl
  intro k; induction k with
  | zero =>
      intro n hcard; have hpf := Finset.card_eq_zero.mp hcard
      have hnp : n = 1 :=
        PNat.coe_injective ((Nat.primeFactors_eq_empty.mp hpf).resolve_left n.ne_zero)
      rw [hpf, hnp, Finset.prod_empty, natDivisorSum_def]; simp
  | succ k ih =>
      intro n hcard
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < (n : ℕ).primeFactors.card)
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      let a : ℕ := (n : ℕ).factorization p; let n' : ℕ := (n : ℕ) / p ^ a
      have hn_mul : p ^ a * n' = (n : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) p
      have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hn_mul; exact n.ne_zero hn_mul.symm
      let n'_p : ℕ+ := ⟨n', hn'_pos⟩; have hn'_val : (n'_p : ℕ) = n' := rfl
      have hndvd : ¬ p ∣ n' := Nat.not_dvd_ordCompl hp n.ne_zero
      have hmul_pnat : pnatOf (p ^ a) * n'_p = n := PNat.coe_injective
        (by change (pnatOf (p ^ a) : ℕ) * n' = (n : ℕ)
            rw [pnatOf_coe_of_pos (pow_pos hp.pos a)]; exact hn_mul)
      have hpf_erase : n'.primeFactors = (n : ℕ).primeFactors.erase p := by
        ext q; simp only [Finset.mem_erase, Nat.mem_primeFactors, ne_eq, n.ne_zero, hn'_pos.ne',
          not_false_eq_true, and_true]
        refine ⟨fun ⟨hq, hq_dvd⟩ ↦ ⟨fun hqp ↦ hndvd (hqp ▸ hq_dvd), hq, hn_mul ▸ hq_dvd.mul_left _⟩,
          fun ⟨hqp, hq, hq_dvd⟩ ↦ ⟨hq, (hq.dvd_mul.mp (hn_mul ▸ hq_dvd)).resolve_left fun hpow ↦
            hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hpow))⟩⟩
      have hfac_eq : ∀ q ∈ n'.primeFactors, (n : ℕ).factorization q = n'.factorization q := by
        intro q hq; rw [hpf_erase, Finset.mem_erase] at hq
        rw [← hn_mul, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hn'_pos.ne',
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply,
          ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hq.1, zero_add]
      have hcop' : Nat.Coprime (pnatOf (p ^ a) : ℕ) (n'_p : ℕ) := by
        rw [hn'_val, pnatOf_coe_of_pos (pow_pos hp.pos a)]
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
      have hn'_card : (n'_p : ℕ).primeFactors.card = k := by
        rw [hn'_val, hpf_erase, Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel]
      conv_lhs => rw [← hmul_pnat, natDivisorSum_mul_of_coprime r χ hcop', ih n'_p hn'_card,
        hn'_val]
      rw [← Finset.insert_erase hp_mem, Finset.prod_insert (Finset.notMem_erase p _), ← hpf_erase]
      exact congrArg (natDivisorSum r χ (pnatOf (p ^ a)) * ·)
        (Finset.prod_congr rfl fun q hq ↦ by rw [hfac_eq q hq])

private lemma natDivisorSum_prod_prime_pow (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (F : Finset ℕ) (a : ℕ → ℕ) (hF : ∀ p ∈ F, Nat.Prime p) :
    natDivisorSum r χ (pnatOf (∏ p ∈ F, p ^ a p)) =
      ∏ p ∈ F, natDivisorSum r χ (pnatOf (p ^ a p)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty,
        show pnatOf 1 = 1 from PNat.coe_injective (pnatOf_coe_of_pos zero_lt_one),
        natDivisorSum_def]; simp
  | @insert p F hp_nmem ih =>
      have hp := hF p (Finset.mem_insert_self p F)
      have hF' : ∀ q ∈ F, Nat.Prime q := fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)
      have hprod_pos : 0 < ∏ q ∈ F, q ^ a q := Finset.prod_pos fun q hq ↦ pow_pos (hF' q hq).pos _
      have hins_pos : 0 < ∏ q ∈ insert p F, q ^ a q :=
        Finset.prod_pos fun q hq ↦ pow_pos (hF q hq).pos _
      have hcop : Nat.Coprime (pnatOf (p ^ a p) : ℕ) (pnatOf (∏ q ∈ F, q ^ a q) : ℕ) := by
        rw [pnatOf_coe_of_pos (pow_pos hp.pos _), pnatOf_coe_of_pos hprod_pos]
        exact Nat.Coprime.prod_right fun q hq ↦ ((hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hp_nmem ((Nat.prime_dvd_prime_iff_eq hp (hF' q hq)).mp hdvd ▸ hq)).pow_left _).pow_right _
      have hmul : pnatOf (∏ q ∈ insert p F, q ^ a q) =
          pnatOf (p ^ a p) * pnatOf (∏ q ∈ F, q ^ a q) := PNat.coe_injective (by
        change (pnatOf (∏ q ∈ insert p F, q ^ a q) : ℕ) =
          (pnatOf (p ^ a p) : ℕ) * (pnatOf (∏ q ∈ F, q ^ a q) : ℕ)
        rw [pnatOf_coe_of_pos hins_pos, pnatOf_coe_of_pos (pow_pos hp.pos _),
          pnatOf_coe_of_pos hprod_pos, Finset.prod_insert hp_nmem])
      rw [hmul, natDivisorSum_mul_of_coprime r χ hcop, ih hF', Finset.prod_insert hp_nmem]

private noncomputable def logTerm (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (p a : ℕ) : ℂ :=
  Complex.log (natDivisorSum (r : ℂ) χ (pnatOf (p ^ a)))

private lemma norm_natDivisorSum_prime_pow_sub_one_le {r : ℝ} (hr : 0 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {p : ℕ} (hp : p.Prime) {X : ℝ} (hXr : X ^ (-r) ≤ 1 / 4)
    (hpX : X < (p : ℝ)) (hX0 : 0 < X) (a : ℕ) :
    ‖natDivisorSum (r : ℂ) χ (pnatOf (p ^ a)) - 1‖ ≤ (4 / 3) * (p : ℝ) ^ (-r) ∧
      (4 / 3) * (p : ℝ) ^ (-r) ≤ 1 / 3 := by
  let t : ℝ := (p : ℝ) ^ (-r)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) (-r)
  have ht_le_quarter : t ≤ 1 / 4 :=
    (Real.rpow_le_rpow_of_nonpos hX0 hpX.le (neg_nonpos.mpr hr.le)).trans hXr
  rw [natDivisorSum_prime_pow r χ hp a, Finset.sum_range_succ', pow_zero, pow_zero, mul_one,
    add_sub_cancel_right]
  have hnorm_le : ‖∑ k ∈ Finset.range a, (((t : ℝ) : ℂ)) ^ (k + 1) * (χ p) ^ (k + 1)‖ ≤
      ∑ k ∈ Finset.range a, t ^ (k + 1) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg ht_pos.le]
      calc t ^ (k + 1) * ‖χ p‖ ^ (k + 1) ≤ t ^ (k + 1) * 1 ^ (k + 1) := by
            gcongr; exact DirichletCharacter.norm_le_one χ p
        _ = t ^ (k + 1) := by simp)
  have hgeom : ∑ k ∈ Finset.range a, t ^ (k + 1) ≤ (4 / 3) * t := by
    have hpull : ∑ k ∈ Finset.range a, t ^ (k + 1) = t * ∑ k ∈ Finset.range a, t ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_le : ∑ k ∈ Finset.range a, t ^ k ≤ 4 / 3 := by
      rw [geom_sum_eq (by linarith : t ≠ 1), ← neg_div_neg_eq, neg_sub, neg_sub]
      exact (div_le_div_of_nonneg_right (by linarith [pow_nonneg ht_pos.le a])
        (by linarith : (0 : ℝ) ≤ 1 - t)).trans
        ((one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4)
          (by linarith : (3 / 4 : ℝ) ≤ 1 - t)).trans (by norm_num : (1 : ℝ) / (3 / 4) ≤ 4 / 3))
    rw [hpull]; nlinarith
  exact ⟨hnorm_le.trans hgeom, by linarith⟩

private lemma exp_logTerm_eq {r : ℝ} (hr : 0 < r) {m : ℕ} (χ : DirichletCharacter ℂ m)
    {p : ℕ} (hp : p.Prime) {X : ℝ} (hX0 : 0 < X) (hXr : X ^ (-r) ≤ 1 / 4)
    (hpX : X < (p : ℝ)) (a : ℕ) :
    Complex.exp (logTerm r χ p a) = natDivisorSum (r : ℂ) χ (pnatOf (p ^ a)) ∧
      ‖logTerm r χ p a‖ ≤ 2 * (p : ℝ) ^ (-r) := by
  have hsub := norm_natDivisorSum_prime_pow_sub_one_le hr χ hp hXr hpX hX0 a
  let s := natDivisorSum (r : ℂ) χ (pnatOf (p ^ a))
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have h1 : ‖s - 1‖ = 1 := by rw [hs0, zero_sub, norm_neg, norm_one]
    linarith [hsub.1, hsub.2]
  have hnorm_log : ‖logTerm r χ p a‖ ≤ 2 * (p : ℝ) ^ (-r) := by
    rw [show logTerm r χ p a = Complex.log (1 + (s - 1)) by rw [logTerm, add_sub_cancel]]
    exact (Complex.norm_log_one_add_half_le_self (hsub.1.trans (hsub.2.trans (by norm_num)))).trans
      (by linarith [hsub.1])
  exact ⟨Complex.exp_log hs_ne, hnorm_log⟩

private lemma tail_rpow_two_mul_le {r : ℝ} (hr : 1 < r) {y : ℝ} (hy4 : 4 ≤ y) :
    ∑' k : ℕ, ((⌊y⌋₊ + 1 + k : ℕ) : ℝ) ^ (-2 * r) ≤
      (2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * y ^ (1 - 2 * r) := by
  let n₀ : ℕ := ⌊y⌋₊
  have hy_half_lt : y / 2 < (n₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one y; change y < (n₀ : ℝ) + 1 at hlt; linarith
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith
  let f : ℝ → ℝ := fun t ↦ t ^ (-2 * r)
  have hanti : AntitoneOn f (Set.Ici (n₀ : ℝ)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (hn₀_pos.trans_le hx) hxy (by linarith)
  have htail := hanti.tsum_comp_add_le_integral n₀
    (by dsimp only [f]; exact integrableOn_Ioi_rpow_of_lt (by linarith) hn₀_pos)
    (fun t ht ↦ Real.rpow_nonneg (hn₀_pos.trans ht).le _)
  have htsum_eq : ∑' k : ℕ, ((n₀ + 1 + k : ℕ) : ℝ) ^ (-2 * r) =
      ∑' k : ℕ, f ((k + n₀ + 1 : ℕ) : ℝ) := tsum_congr fun k ↦ by dsimp only [f]; congr 2; omega
  have hint_eq : ∫ t in Set.Ioi (n₀ : ℝ), f t = (n₀ : ℝ) ^ (1 - 2 * r) / (2 * r - 1) := by
    rw [show ∫ t in Set.Ioi (n₀ : ℝ), f t = -((n₀ : ℝ) ^ (-2 * r + 1)) / (-2 * r + 1) from
      integral_Ioi_rpow_of_lt (by linarith) hn₀_pos, show (-2 * r + 1 : ℝ) = -(2 * r - 1) by ring,
      show (1 - 2 * r : ℝ) = -(2 * r - 1) by ring, div_neg, neg_div, neg_neg]
  have hrpow_le : (n₀ : ℝ) ^ (1 - 2 * r) ≤ (2 : ℝ) ^ (2 * r - 1) * y ^ (1 - 2 * r) := by
    refine (Real.rpow_le_rpow_of_nonpos (by linarith) hy_half_lt.le (by linarith)).trans_eq ?_
    rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by linarith), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(1 - 2 * r) = 2 * r - 1 by ring]
  have h2r1_pos : 0 < 2 * r - 1 := by linarith
  calc ∑' k : ℕ, ((n₀ + 1 + k : ℕ) : ℝ) ^ (-2 * r)
      ≤ (n₀ : ℝ) ^ (1 - 2 * r) / (2 * r - 1) := by linarith [htsum_eq, htail, hint_eq]
    _ ≤ (2 : ℝ) ^ (2 * r - 1) * y ^ (1 - 2 * r) / (2 * r - 1) := by gcongr
    _ = (2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * y ^ (1 - 2 * r) := by ring

/-! ### Squarefree tail geometry via 1D greedy lemma and Bolzano-Weierstrass -/

private lemma real_log_one_add_bounds {t : ℝ} (ht0 : 0 < t) (ht14 : t ≤ 1 / 4) :
    (3 / 4) * t ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  have hup : Real.log (1 + t) ≤ t := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
  have hlog_err := Complex.norm_log_one_add_sub_self_le
    (show ‖(t : ℂ)‖ < 1 by rw [Complex.norm_of_nonneg ht0.le]; linarith)
  have hcomplex_eq : Complex.log (1 + (t : ℂ)) - (t : ℂ) = (((Real.log (1 + t) - t : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by linarith),
      ← Complex.ofReal_sub]
  rw [hcomplex_eq, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg ht0.le] at hlog_err
  have hden : (1 - t)⁻¹ ≤ 4 / 3 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hden_nn : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (by linarith)
  have hsq_le : t ^ 2 ≤ t * (1 / 4) := by nlinarith
  have herr_le : |Real.log (1 + t) - t| ≤ t / 6 :=
    hlog_err.trans (by calc t ^ 2 * (1 - t)⁻¹ / 2 ≤ (t * (1 / 4)) * (4 / 3) / 2 := by gcongr
      _ = t / 6 := by ring)
  exact ⟨by linarith [(abs_le.mp herr_le).1], hup⟩

private lemma log_one_add_mul_bounds {θ₀ : ℂ} (hθ₀_norm : ‖θ₀‖ = 1) (hθ₀_im : θ₀.im ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht14 : t ≤ 1 / 4) (hCt : basisC θ₀ * t ≤ 1 / 4) :
    let z := Complex.log (1 + θ₀ * (t : ℂ))
    let p := (basisPhi θ₀ hθ₀_im).symm z
    |p.1| ≤ basisC θ₀ * t ^ 2 ∧ (3 / 4) * t ≤ p.2 ∧ p.2 ≤ (5 / 4) * t := by
  dsimp only; let w : ℂ := θ₀ * (t : ℂ)
  have hw_norm : ‖w‖ = t := by rw [norm_mul, hθ₀_norm, one_mul, Complex.norm_of_nonneg ht0.le]
  have herr := Complex.norm_log_one_add_sub_self_le (by linarith : ‖w‖ < 1); rw [hw_norm] at herr
  have hden : (1 - t)⁻¹ ≤ 4 / 3 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have herr_le : ‖Complex.log (1 + w) - w‖ ≤ t ^ 2 :=
    herr.trans (by calc t ^ 2 * (1 - t)⁻¹ / 2 ≤ t ^ 2 * (4 / 3) / 2 := by gcongr
      _ ≤ t ^ 2 := by nlinarith [sq_nonneg t])
  have hlin : (basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + w)) =
      (basisPhi θ₀ hθ₀_im).symm w + (basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + w) - w) := by
    rw [← map_add, add_sub_cancel]
  have hw_symm : (basisPhi θ₀ hθ₀_im).symm w = (0, t) := by
    simpa only [w, mul_comm θ₀ (t : ℂ)] using basisPhi_symm_mul θ₀ hθ₀_im t
  have h1 : |((basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + w))).1| ≤ basisC θ₀ * t ^ 2 := by
    rw [hlin, Prod.fst_add, hw_symm, zero_add]
    exact (abs_basisPhi_symm_fst_le hθ₀_im _).trans
      (mul_le_mul_of_nonneg_left herr_le (by linarith [one_le_basisC hθ₀_im]))
  have h2_err : |((basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + w) - w)).2| ≤ (1 / 4) * t := by
    calc |((basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + w) - w)).2|
        ≤ basisC θ₀ * ‖Complex.log (1 + w) - w‖ := abs_basisPhi_symm_snd_le hθ₀_im _
      _ ≤ basisC θ₀ * t ^ 2 := by gcongr; linarith [one_le_basisC hθ₀_im]
      _ = (basisC θ₀ * t) * t := by ring
      _ ≤ (1 / 4) * t := by gcongr
  have h2 : |((basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + w))).2 - t| ≤ (1 / 4) * t := by
    rw [hlin, Prod.snd_add, hw_symm, add_sub_cancel_left]; exact h2_err
  exact ⟨h1, by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩

private lemma dyadic_residue_greedy {r : ℝ} (hr : 1 < r) {m : ℕ} (u_res : ZMod m) (K_big : ℕ)
    (hK_pos : 0 < K_big) {X y C_up : ℝ} (hy_pos : 0 < y) (hyX : X ≤ y)
    (hK_up : C_up ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big)
    (hcnt : ∀ x : ℝ, X ≤ x → K_big ≤ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = u_res)).card)
    (w : ℕ → ℝ)
    (hw_bds : ∀ {q : ℕ}, Nat.Prime q → (q : ZMod m) = u_res → y < (q : ℝ) →
      (3 / 4) * (q : ℝ) ^ (-r) ≤ w q ∧ w q ≤ C_up * (q : ℝ) ^ (-r)) :
    let P : ℕ → Prop := fun p ↦ Nat.Prime p ∧ (p : ZMod m) = u_res ∧ y < (p : ℝ)
    let p_seq : ℕ → ℕ := Nat.nth P
    (Set.ofPred P).Infinite ∧ StrictMono p_seq ∧ (∀ k, P (p_seq k)) ∧
      Summable (fun k ↦ w (p_seq k)) ∧
      (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big * y ^ (-r) ≤ ∑' k, w (p_seq k) ∧
      closure (Set.range (fun F : Finset ℕ ↦ ∑ k ∈ F, w (p_seq k))) =
        Set.Icc 0 (∑' k, w (p_seq k)) := by
  classical
  let P : ℕ → Prop := fun p ↦ Nat.Prime p ∧ (p : ZMod m) = u_res ∧ y < (p : ℝ)
  have hP_inf : (Set.ofPred P).Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro b
    obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le hK_pos (hcnt (max y (b : ℝ)) (hyX.trans (le_max_left _ _))))
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpx : max y (b : ℝ) < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp.1.1)
    exact ⟨p, ⟨hp.2.1, hp.2.2, (le_max_left y b).trans_lt hpx⟩,
      by exact_mod_cast (le_max_right y b).trans_lt hpx⟩
  let p_seq : ℕ → ℕ := Nat.nth P
  have hp_mem : ∀ k, P (p_seq k) := Nat.nth_mem_of_infinite hP_inf
  have hp_mono : StrictMono p_seq := Nat.nth_strictMono hP_inf
  have hdyadic : ∀ {x : ℝ}, y ≤ x →
      (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big * x ^ (-r) ≤
        ∑' q : {q : ℕ // P q ∧ x < (q : ℝ)}, w q.1 := by
    intro x hyx; have hx_pos : 0 < x := by linarith
    let J : Finset ℕ :=
      (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun q ↦ Nat.Prime q ∧ (q : ZMod m) = u_res)
    let Jsub : Finset {q : ℕ // P q ∧ x < (q : ℝ)} := J.subtype (fun q ↦ P q ∧ x < (q : ℝ))
    have hJ_filt : J.filter (fun q ↦ P q ∧ x < (q : ℝ)) = J :=
      Finset.filter_true_of_mem fun q hq ↦ by
        have hq' := Finset.mem_filter.mp hq
        have hqx : x < (q : ℝ) :=
          (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hq'.1).1)
        exact ⟨⟨hq'.2.1, hq'.2.2, hyx.trans_lt hqx⟩, hqx⟩
    have hJsub_card : K_big ≤ Jsub.card := by
      rw [Finset.card_subtype, hJ_filt]; exact hcnt x (hyX.trans hyx)
    have hsum_sub : Summable (fun q : {q : ℕ // P q ∧ x < (q : ℝ)} ↦ w q.1) :=
      Summable.of_nonneg_of_le
        (fun q ↦ le_trans (by positivity) (hw_bds q.2.1.1 q.2.1.2.1 q.2.1.2.2).1)
        (fun q ↦ (hw_bds q.2.1.1 q.2.1.2.1 q.2.1.2.2).2)
        (((Real.summable_nat_rpow.mpr (by linarith)).comp_injective Subtype.coe_injective).mul_left
          C_up)
    have hterm_ge : ∀ q ∈ Jsub, (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * x ^ (-r) ≤ w q.1 := by
      intro q hq; rw [Finset.mem_subtype, Finset.mem_filter, Finset.mem_Ioc] at hq
      have hq2x : (q.1 : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le (by linarith))
      have hrpow_ge : (2 : ℝ) ^ (-r) * x ^ (-r) ≤ (q.1 : ℝ) ^ (-r) := by
        rw [← Real.mul_rpow two_pos.le hx_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hq.2.1.pos) hq2x
          (neg_nonpos.mpr (by linarith))
      exact ((mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)).trans
        (hw_bds q.2.1.1 q.2.1.2.1 q.2.1.2.2).1).trans_eq' (by ring)
    have hfin_ge : (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big * x ^ (-r) ≤ ∑ q ∈ Jsub, w q.1 :=
      calc (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big * x ^ (-r)
          = (K_big : ℝ) * ((3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * x ^ (-r)) := by ring
        _ ≤ (Jsub.card : ℝ) * ((3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * x ^ (-r)) := by gcongr
        _ = ∑ _ ∈ Jsub, ((3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * x ^ (-r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Jsub, w q.1 := Finset.sum_le_sum hterm_ge
    exact hfin_ge.trans (hsum_sub.sum_le_tsum Jsub fun q _ ↦
      le_trans (by positivity) (hw_bds q.2.1.1 q.2.1.2.1 q.2.1.2.2).1)
  have hsum : Summable (fun k ↦ w (p_seq k)) := Summable.of_nonneg_of_le
    (fun k ↦ le_trans (by positivity) (hw_bds (hp_mem k).1 (hp_mem k).2.1 (hp_mem k).2.2).1)
    (fun k ↦ (hw_bds (hp_mem k).1 (hp_mem k).2.1 (hp_mem k).2.2).2)
    (((Real.summable_nat_rpow.mpr (by linarith)).comp_injective hp_mono.injective).mul_left C_up)
  have hgreedy : ∀ k, w (p_seq k) ≤ ∑' j : ℕ, w (p_seq (k + 1 + j)) := fun k ↦ by
    let e : ℕ ≃ {q : ℕ // P q ∧ (p_seq k : ℝ) < (q : ℝ)} :=
      { toFun := fun j ↦ ⟨p_seq (k + 1 + j), hp_mem _,
          by exact_mod_cast hp_mono (by omega : k < k + 1 + j)⟩
        invFun := fun q ↦ Nat.count P q.1 - (k + 1)
        left_inv := fun j ↦ by dsimp only; rw [Nat.count_nth_of_infinite hP_inf]; omega
        right_inv := fun q ↦ Subtype.ext (by
          have hk_lt : k < Nat.count P q.1 := hp_mono.lt_iff_lt.mp (by
            dsimp only [p_seq]; rw [Nat.nth_count q.2.1]; exact_mod_cast q.2.2)
          dsimp only [p_seq]
          rw [show k + 1 + (Nat.count P q.1 - (k + 1)) = Nat.count P q.1 by omega]
          exact Nat.nth_count q.2.1) }
    have hts : ∑' j : ℕ, w (p_seq (k + 1 + j)) =
        ∑' q : {q : ℕ // P q ∧ (p_seq k : ℝ) < (q : ℝ)}, w q.1 := e.tsum_eq (fun q ↦ w q.1)
    rw [hts]
    exact (hw_bds (hp_mem k).1 (hp_mem k).2.1 (hp_mem k).2.2).2.trans
      ((mul_le_mul_of_nonneg_right hK_up (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
        (hdyadic (hp_mem k).2.2.le))
  have htot : (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big * y ^ (-r) ≤ ∑' k, w (p_seq k) := by
    let e : ℕ ≃ {q : ℕ // P q ∧ y < (q : ℝ)} :=
      { toFun := fun k ↦ ⟨p_seq k, hp_mem k, (hp_mem k).2.2⟩
        invFun := fun q ↦ Nat.count P q.1
        left_inv := fun k ↦ Nat.count_nth_of_infinite hP_inf k
        right_inv := fun q ↦ Subtype.ext (Nat.nth_count q.2.1) }
    have hts : ∑' k, w (p_seq k) = ∑' q : {q : ℕ // P q ∧ y < (q : ℝ)}, w q.1 :=
      e.tsum_eq (fun q ↦ w q.1)
    rw [hts]; exact hdyadic le_rfl
  exact ⟨hP_inf, hp_mono, hp_mem, hsum, htot,
    closure_finsetSum_eq_Icc (fun k ↦ w (p_seq k))
      (fun k ↦ le_trans (by positivity) (hw_bds (hp_mem k).1 (hp_mem k).2.1 (hp_mem k).2.2).1)
      hsum hgreedy⟩

private noncomputable def logTailSet (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (y : ℝ) : Set ℂ :=
  {z : ℂ | ∃ (F : Finset ℕ) (a : ℕ → ℕ),
    (∀ p ∈ F, Nat.Prime p ∧ y < (p : ℝ) ∧ 1 ≤ a p) ∧ z = ∑ p ∈ F, logTerm r χ p (a p)}

private lemma exists_connected_open_in_closure_logTailSet {r : ℝ} (hr : 1 < r)
    {m : ℕ} (χ : DirichletCharacter ℂ m) {u : (ZMod m)ˣ} (hθ₀_im : (χ u).im ≠ 0)
    (K_big : ℕ) (hK_pos : 0 < K_big)
    (hK_big : (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) * K_big ≥ max (6 * basisC (χ u)) (5 / 4) ∧
      (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big ≥ 5 / 4)
    {X : ℝ} (hX4 : 4 ≤ X) (hXr : X ^ (-r) ≤ 1 / 4) (hCXr : basisC (χ u) * X ^ (-r) ≤ 1 / 4)
    (hX_err : basisC (χ u) * (2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * X ^ (1 - r) <
      ((1 / 2 : ℝ) * (2 : ℝ) ^ (-r) * K_big) / 3)
    (hcnt1 : ∀ x : ℝ, X ≤ x → K_big ≤ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = 1)).card)
    (hcnt2 : ∀ x : ℝ, X ≤ x → K_big ≤ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = (u : ZMod m))).card) :
    ∀ y : ℝ, X ≤ y →
      ∃ L₁ L₂ : ℝ,
        (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big * y ^ (-r) ≤ L₁ ∧
        (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big * y ^ (-r) ≤ L₂ ∧
        let S := basisPhi (χ u) hθ₀_im ''
          ((Set.Icc 0 L₁ ×ˢ {(0 : ℝ)}) ∪ (Set.Icc (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Icc 0 L₂))
        IsConnected S ∧ (0 : ℂ) ∈ S ∧ S ⊆ closure (logTailSet r χ y) := by
  classical
  intro y hyX
  let θ₀ := χ u
  have hθ₀_norm : ‖θ₀‖ = 1 := χ.unit_norm_eq_one u
  have hu_ne1 : (u : ZMod m) ≠ 1 := fun h1 ↦ hθ₀_im (by simp [h1])
  have hy_pos : 0 < y := by linarith
  let w₁_of : ℕ → ℝ := fun q ↦ Real.log (1 + (q : ℝ) ^ (-r))
  have hw₁_bds : ∀ {q : ℕ}, Nat.Prime q → (q : ZMod m) = 1 → y < (q : ℝ) →
      (3 / 4) * (q : ℝ) ^ (-r) ≤ w₁_of q ∧ w₁_of q ≤ 1 * (q : ℝ) ^ (-r) := by
    intro q hq _ hqy
    have h := real_log_one_add_bounds (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq.pos) (-r))
      ((Real.rpow_le_rpow_of_nonpos (by linarith) (hyX.trans hqy.le)
        (neg_nonpos.mpr (by linarith))).trans hXr)
    exact ⟨h.1, by linarith [h.2]⟩
  obtain ⟨_, hp₁_mono, hp₁_mem, _, hL₁_ge, hIcc₁_eq⟩ :=
    dyadic_residue_greedy hr 1 K_big hK_pos hy_pos hyX (by linarith [hK_big.2]) hcnt1 w₁_of hw₁_bds
  let p₁ : ℕ → ℕ := Nat.nth (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = 1 ∧ y < (p : ℝ))
  let a₁ : ℕ → ℝ := fun k ↦ w₁_of (p₁ k); let L₁ : ℝ := ∑' k, a₁ k
  let y₂_of : ℕ → ℝ := fun q ↦
    ((basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + θ₀ * ((q : ℝ) ^ (-r) : ℝ)))).2
  let x₂_of : ℕ → ℝ := fun q ↦
    ((basisPhi θ₀ hθ₀_im).symm (Complex.log (1 + θ₀ * ((q : ℝ) ^ (-r) : ℝ)))).1
  have hw₂_of_bds : ∀ {q : ℕ}, Nat.Prime q → (q : ZMod m) = (u : ZMod m) → y < (q : ℝ) →
      |x₂_of q| ≤ basisC θ₀ * (q : ℝ) ^ (-2 * r) ∧
      (3 / 4) * (q : ℝ) ^ (-r) ≤ y₂_of q ∧ y₂_of q ≤ (5 / 4) * (q : ℝ) ^ (-r) := by
    intro q hq _ hqy
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
    have ht_le : (q : ℝ) ^ (-r) ≤ X ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (hyX.trans hqy.le) (neg_nonpos.mpr (by linarith))
    have hbd := log_one_add_mul_bounds hθ₀_norm hθ₀_im (Real.rpow_pos_of_pos hq_pos (-r))
      (ht_le.trans hXr)
      ((mul_le_mul_of_nonneg_left ht_le (by linarith [one_le_basisC hθ₀_im])).trans hCXr)
    have hsq : ((q : ℝ) ^ (-r)) ^ 2 = (q : ℝ) ^ (-2 * r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
    rwa [hsq] at hbd
  obtain ⟨_, hp₂_mono, hp₂_mem, _, hL₂_ge, hIcc₂_eq⟩ :=
    dyadic_residue_greedy hr (u : ZMod m) K_big hK_pos hy_pos hyX hK_big.2 hcnt2 y₂_of
      (fun hq hqu hqy ↦ ⟨(hw₂_of_bds hq hqu hqy).2.1, (hw₂_of_bds hq hqu hqy).2.2⟩)
  let p₂ : ℕ → ℕ := Nat.nth (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = (u : ZMod m) ∧ y < (p : ℝ))
  let w₂ : ℕ → ℂ := fun k ↦ Complex.log (1 + θ₀ * ((p₂ k : ℝ) ^ (-r) : ℝ))
  let x₂ : ℕ → ℝ := fun k ↦ x₂_of (p₂ k); let y₂ : ℕ → ℝ := fun k ↦ y₂_of (p₂ k)
  let L₂ : ℝ := ∑' k, y₂ k
  have hIcc₁ : Set.Icc 0 L₁ = closure (Set.range (fun F : Finset ℕ ↦ ∑ k ∈ F, a₁ k)) :=
    hIcc₁_eq.symm
  have hIcc₂ : Set.Icc 0 L₂ = closure (Set.range (fun G : Finset ℕ ↦ ∑ k ∈ G, y₂ k)) :=
    hIcc₂_eq.symm
  let x_max : ℝ := basisC θ₀ * ((2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * y ^ (1 - 2 * r))
  have hx_max_lt : x_max < L₁ / 3 := by
    have hX_mon : y ^ (1 - r) ≤ X ^ (1 - r) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hyX (by linarith)
    have hsplit : y ^ (1 - 2 * r) = y ^ (1 - r) * y ^ (-r) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    have hC0 : 0 ≤ basisC θ₀ := by linarith [one_le_basisC hθ₀_im]
    have hL₁_div : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-r) * K_big) / 3 * y ^ (-r) ≤ L₁ / 3 := by
      have h34_ge :
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-r) * K_big ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
          (Real.rpow_nonneg two_pos.le _)) (Nat.cast_nonneg _)
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h34_ge
        (Real.rpow_nonneg hy_pos.le _)) (by norm_num)).trans
        (div_le_div_of_nonneg_right hL₁_ge (by norm_num))
    calc x_max = (basisC θ₀ * (2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * y ^ (1 - r)) * y ^ (-r) := by
          dsimp only [x_max]; rw [hsplit]; ring
      _ ≤ (basisC θ₀ * (2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * X ^ (1 - r)) * y ^ (-r) := by
          gcongr; exact div_nonneg (mul_nonneg hC0 (by positivity)) (by linarith)
      _ < ((1 / 2 : ℝ) * (2 : ℝ) ^ (-r) * K_big) / 3 * y ^ (-r) :=
          mul_lt_mul_of_pos_right hX_err (Real.rpow_pos_of_pos hy_pos (-r))
      _ ≤ L₁ / 3 := hL₁_div
  have hx₂_sum_bound : ∀ G : Finset ℕ, |∑ k ∈ G, x₂ k| ≤ x_max := fun G ↦ by
    have hshift_inj : ∀ a ∈ G, ∀ b ∈ G, p₂ a - (⌊y⌋₊ + 1) = p₂ b - (⌊y⌋₊ + 1) → a = b := by
      intro a _ b _ hab
      have ha_ge := Nat.succ_le_of_lt ((Nat.floor_lt hy_pos.le).mpr (hp₂_mem a).2.2)
      have hb_ge := Nat.succ_le_of_lt ((Nat.floor_lt hy_pos.le).mpr (hp₂_mem b).2.2)
      dsimp only [p₂] at ha_ge hb_ge hab ⊢; exact hp₂_mono.injective (by omega)
    have h2r_sum : Summable (fun j : ℕ ↦ ((⌊y⌋₊ + 1 + j : ℕ) : ℝ) ^ (-2 * r)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).comp_injective
        (fun a b (hab : ⌊y⌋₊ + 1 + a = ⌊y⌋₊ + 1 + b) ↦ by omega)
    have hG_eq : ∑ k ∈ G, (p₂ k : ℝ) ^ (-2 * r) =
        ∑ j ∈ G.image (fun k ↦ p₂ k - (⌊y⌋₊ + 1)), ((⌊y⌋₊ + 1 + j : ℕ) : ℝ) ^ (-2 * r) := by
      rw [Finset.sum_image hshift_inj]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_ge := Nat.succ_le_of_lt ((Nat.floor_lt hy_pos.le).mpr (hp₂_mem k).2.2)
      dsimp only [p₂] at hk_ge ⊢; congr 2; omega
    have hC0 : 0 ≤ basisC θ₀ := by linarith [one_le_basisC hθ₀_im]
    calc |∑ k ∈ G, x₂ k| ≤ ∑ k ∈ G, |x₂ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ G, basisC θ₀ * (p₂ k : ℝ) ^ (-2 * r) := Finset.sum_le_sum fun k _ ↦
          (hw₂_of_bds (hp₂_mem k).1 (hp₂_mem k).2.1 (hp₂_mem k).2.2).1
      _ = basisC θ₀ * ∑ k ∈ G, (p₂ k : ℝ) ^ (-2 * r) := (Finset.mul_sum _ _ _).symm
      _ ≤ basisC θ₀ * ∑' j : ℕ, ((⌊y⌋₊ + 1 + j : ℕ) : ℝ) ^ (-2 * r) := by
          gcongr; rw [hG_eq]
          exact h2r_sum.sum_le_tsum _ fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ basisC θ₀ * ((2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * y ^ (1 - 2 * r)) := by
          gcongr; exact tail_rpow_two_mul_le hr (by linarith)
  have hlog_in_tail : ∀ (F G : Finset ℕ),
      (∑ k ∈ F, (a₁ k : ℂ)) + (∑ k ∈ G, w₂ k) ∈ logTailSet r χ y := by
    intro F G
    have hdisj : Disjoint (F.image p₁) (G.image p₂) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨k₁, _, rfl⟩ := hp1; obtain ⟨k₂, _, heq⟩ := hp2
      have hp2 := (hp₂_mem k₂).2.1; dsimp only [p₁, p₂] at heq; rw [heq] at hp2
      exact hu_ne1 (hp2.symm.trans (hp₁_mem k₁).2.1)
    refine ⟨F.image p₁ ∪ G.image p₂, fun _ ↦ 1, fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
      rcases hp with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · exact ⟨(hp₁_mem k).1, (hp₁_mem k).2.2, le_rfl⟩
      · exact ⟨(hp₂_mem k).1, (hp₂_mem k).2.2, le_rfl⟩
    · have ha₁_eq : ∀ k : ℕ, (a₁ k : ℂ) = logTerm r χ (p₁ k) 1 := fun k ↦ by
        dsimp only [a₁, w₁_of]
        rw [Complex.ofReal_log (by positivity), logTerm,
          natDivisorSum_prime_pow r χ (hp₁_mem k).1 1]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          mul_one, (hp₁_mem k).2.1, map_one]; push_cast; rfl
      have hw₂_eq : ∀ k : ℕ, w₂ k = logTerm r χ (p₂ k) 1 := fun k ↦ by
        rw [logTerm, natDivisorSum_prime_pow r χ (hp₂_mem k).1 1]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          mul_one, (hp₂_mem k).2.1]
        dsimp only [w₂]; rw [mul_comm θ₀]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ hp₁_mono.injective h),
        Finset.sum_image (fun a _ b _ h ↦ hp₂_mono.injective h)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ha₁_eq k)
        (Finset.sum_congr rfl fun k _ ↦ hw₂_eq k)
  have hL₁_nonneg : 0 ≤ L₁ := tsum_nonneg fun k ↦
    le_trans (by positivity) (hw₁_bds (hp₁_mem k).1 (hp₁_mem k).2.1 (hp₁_mem k).2.2).1
  have hL₂_nonneg : 0 ≤ L₂ := tsum_nonneg fun k ↦
    le_trans (by positivity) (hw₂_of_bds (hp₂_mem k).1 (hp₂_mem k).2.1 (hp₂_mem k).2.2).2.1
  have hS_sub : basisPhi θ₀ hθ₀_im ''
      ((Set.Icc 0 L₁ ×ˢ {(0 : ℝ)}) ∪ (Set.Icc (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Icc 0 L₂)) ⊆
      closure (logTailSet r χ y) := by
    rintro _ ⟨⟨p1, p2⟩, hp, rfl⟩
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [Set.mem_singleton_iff] at hp2; subst hp2; rw [hIcc₁, Metric.mem_closure_iff] at hp1
      rw [basisPhi_apply_fst_zero, Metric.mem_closure_iff]; intro ε hε
      obtain ⟨t, ⟨F, rfl⟩, ht_dist⟩ := hp1 ε hε
      refine ⟨∑ k ∈ F, (a₁ k : ℂ),
        by simpa only [Finset.sum_empty, add_zero] using hlog_in_tail F ∅, ?_⟩
      simpa only [Complex.dist_eq, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq] using ht_dist
    · have hu2 : p2 ∈ closure (Set.range (fun G : Finset ℕ ↦ ∑ k ∈ G, y₂ k)) := hIcc₂ ▸ hp2
      rw [Metric.mem_closure_iff] at hu2
      have hGseq : ∀ n : ℕ, ∃ G : Finset ℕ, dist (∑ k ∈ G, y₂ k) p2 < 1 / ((n : ℝ) + 1) :=
        fun n ↦ by obtain ⟨_, ⟨G, rfl⟩, hs⟩ := hu2 (1 / ((n : ℝ) + 1)) (by positivity)
                   exact ⟨G, dist_comm p2 _ ▸ hs⟩
      choose G hG_dist using hGseq
      have hGy_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ G n, y₂ k) atTop (𝓝 p2) :=
        tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ (hG_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
      obtain ⟨x_star, hx_star_mem, φ, hφ_mono, hGx_lim⟩ :=
        isCompact_Icc.tendsto_subseq (fun n ↦ abs_le.mp (hx₂_sum_bound (G n)))
      have ht1_mem : p1 - x_star ∈ closure (Set.range (fun F : Finset ℕ ↦ ∑ k ∈ F, a₁ k)) := by
        rw [← hIcc₁, Set.mem_Icc]; rw [Set.mem_Icc] at hp1 hx_star_mem
        exact ⟨by linarith, by linarith⟩
      rw [Metric.mem_closure_iff] at ht1_mem
      have hFseq : ∀ n : ℕ, ∃ F : Finset ℕ,
          dist (∑ k ∈ F, a₁ k) (p1 - x_star) < 1 / ((n : ℝ) + 1) :=
        fun n ↦ by obtain ⟨_, ⟨F, rfl⟩, hs⟩ := ht1_mem (1 / ((n : ℝ) + 1)) (by positivity)
                   exact ⟨F, dist_comm (p1 - x_star) _ ▸ hs⟩
      choose F hF_dist using hFseq
      have hFx_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ F n, a₁ k) atTop (𝓝 (p1 - x_star)) :=
        tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ (hF_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
      have hGx_sub : Tendsto (fun n : ℕ ↦ ∑ k ∈ G (φ n), x₂ k) atTop (𝓝 x_star) := hGx_lim
      have hGy_sub : Tendsto (fun n : ℕ ↦ ∑ k ∈ G (φ n), y₂ k) atTop (𝓝 p2) :=
        hGy_lim.comp hφ_mono.tendsto_atTop
      let zSeq : ℕ → ℂ := fun n ↦ (∑ k ∈ F n, (a₁ k : ℂ)) + (∑ k ∈ G (φ n), w₂ k)
      have hz_symm : ∀ n : ℕ, (basisPhi θ₀ hθ₀_im).symm (zSeq n) =
          ((∑ k ∈ F n, a₁ k) + (∑ k ∈ G (φ n), x₂ k), ∑ k ∈ G (φ n), y₂ k) := fun n ↦ by
        dsimp only [zSeq]; rw [map_add, ← Complex.ofReal_sum, basisPhi_symm_ofReal, map_sum]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, zero_add, Prod.fst_sum, Prod.snd_sum,
          x₂, y₂, w₂, x₂_of, y₂_of]
      have hz_symm_lim : Tendsto (fun n : ℕ ↦ (basisPhi θ₀ hθ₀_im).symm (zSeq n))
          atTop (𝓝 (p1, p2)) := by
        have hfst : Tendsto (fun n : ℕ ↦ (∑ k ∈ F n, a₁ k) + (∑ k ∈ G (φ n), x₂ k))
            atTop (𝓝 p1) := by simpa only [sub_add_cancel] using hFx_lim.add hGx_sub
        exact (hfst.prodMk_nhds hGy_sub).congr fun n ↦ (hz_symm n).symm
      have hz_lim : Tendsto zSeq atTop (𝓝 (basisPhi θ₀ hθ₀_im (p1, p2))) :=
        (((basisPhi θ₀ hθ₀_im).continuous.tendsto (p1, p2)).comp hz_symm_lim).congr fun n ↦ by
          simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact mem_closure_of_tendsto hz_lim
        (Eventually.of_forall fun n ↦ hlog_in_tail (F n) (G (φ n)))
  refine ⟨L₁, L₂, hL₁_ge, hL₂_ge, ?_, ⟨(0, 0), Or.inl ⟨⟨le_rfl, hL₁_nonneg⟩, rfl⟩,
    by simp [basisPhi]⟩, hS_sub⟩
  have hC1 := (isConnected_Icc hL₁_nonneg).prod (isConnected_singleton (x := (0 : ℝ)))
  have hC2 := (isConnected_Icc (by linarith : L₁ / 3 ≤ 2 * L₁ / 3)).prod
    (isConnected_Icc hL₂_nonneg)
  have hinter : ((Set.Icc 0 L₁ ×ˢ {(0 : ℝ)}) ∩
      (Set.Icc (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Icc 0 L₂)).Nonempty :=
    ⟨(L₁ / 3, 0), ⟨⟨by linarith, by linarith⟩, rfl⟩, ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, hL₂_nonneg⟩⟩⟩
  exact (hC1.union hinter hC2).image _ (basisPhi θ₀ hθ₀_im).continuous.continuousOn

/-! ### Connectedness of the tail log-sum closure and exponential image -/

private lemma add_logTailSet_subset_explicit {r : ℝ} {m : ℕ} (χ : DirichletCharacter ℂ m)
    {X : ℝ} (F₀ : Finset ℕ) (a : ℕ → ℕ) {q₁ : ℕ} (hq₁X : X < (q₁ : ℝ))
    (hF₀ : ∀ p ∈ F₀, Nat.Prime p ∧ X < (p : ℝ) ∧ 1 ≤ a p ∧ p ≤ q₁) :
    (fun z ↦ (∑ p ∈ F₀, logTerm r χ p (a p)) + z) '' logTailSet r χ (q₁ : ℝ) ⊆
      logTailSet r χ X := by
  rintro _ ⟨z, ⟨G, b, hGb, rfl⟩, rfl⟩
  have hdisj : Disjoint F₀ G := Finset.disjoint_left.mpr fun p hpF₀ hpG ↦ by
    linarith [show (p : ℝ) ≤ (q₁ : ℝ) from Nat.cast_le.mpr (hF₀ p hpF₀).2.2.2, (hGb p hpG).2.1]
  refine ⟨F₀ ∪ G, fun p ↦ if p ∈ F₀ then a p else b p, fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hp with hpF₀ | hpG
    · dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpF₀ h]
      exact ⟨(hF₀ p hpF₀).1, (hF₀ p hpF₀).2.1, (hF₀ p hpF₀).2.2.1⟩
    · have hp_nmem : p ∉ F₀ := fun hpF₀ ↦ Finset.disjoint_left.mp hdisj hpF₀ hpG
      dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_nmem]
      exact ⟨(hGb p hpG).1, hq₁X.trans (hGb p hpG).2.1, (hGb p hpG).2.2⟩
  · rw [Finset.sum_union hdisj]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun p hpF₀ ↦ by
        dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpF₀ h])
      (Finset.sum_congr rfl fun p hpG ↦ by
        have hp_nmem : p ∉ F₀ := fun hpF₀ ↦ Finset.disjoint_left.mp hdisj hpF₀ hpG
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_nmem])

private lemma rect_translate_inter_nonempty {θ₀ : ℂ} (hθ₀_im : θ₀.im ≠ 0)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {w' δ : ℂ}
    (hδ1 : |((basisPhi θ₀ hθ₀_im).symm δ).1| ≤ L₁ / 3)
    (hδ2 : |((basisPhi θ₀ hθ₀_im).symm δ).2| ≤ L₂) :
    let R := basisPhi θ₀ hθ₀_im ''
      ((Set.Icc 0 L₁ ×ˢ {(0 : ℝ)}) ∪ (Set.Icc (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Icc 0 L₂))
    (((fun z ↦ w' + z) '' R) ∩ ((fun z ↦ (w' + δ) + z) '' R)).Nonempty := by
  let δp := (basisPhi θ₀ hθ₀_im).symm δ
  let u₁ : ℝ := if 0 ≤ δp.1 then L₁ / 3 else 2 * L₁ / 3
  let u₂ : ℝ := if 0 ≤ δp.2 then 0 else L₂
  have hb1 := abs_le.mp hδ1; have hb2 := abs_le.mp hδ2
  have hu_mem : (u₁, u₂) ∈ Set.Icc (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Icc 0 L₂ :=
    ⟨by dsimp only [u₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
     by dsimp only [u₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩⟩
  have huδ_mem : (u₁ + δp.1, u₂ + δp.2) ∈ Set.Icc (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Icc 0 L₂ :=
    ⟨by dsimp only [u₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
     by dsimp only [u₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩⟩
  refine ⟨w' + basisPhi θ₀ hθ₀_im (u₁ + δp.1, u₂ + δp.2),
    ⟨basisPhi θ₀ hθ₀_im (u₁ + δp.1, u₂ + δp.2), ⟨_, Or.inr huδ_mem, rfl⟩, rfl⟩,
    ⟨basisPhi θ₀ hθ₀_im (u₁, u₂), ⟨_, Or.inr hu_mem, rfl⟩, ?_⟩⟩
  have hadd : basisPhi θ₀ hθ₀_im (u₁ + δp.1, u₂ + δp.2) = basisPhi θ₀ hθ₀_im (u₁, u₂) + δ := by
    change basisPhi θ₀ hθ₀_im ((u₁, u₂) + δp) = _
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only; rw [hadd]; ring

private lemma isConnected_and_contains_ball_logTailSet {r : ℝ} (hr : 1 < r)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) {u : (ZMod m)ˣ}
    (hθ₀_im : (χ u).im ≠ 0) :
    ∃ X : ℝ, 4 ≤ X ∧ X ^ (-r) ≤ 1 / 4 ∧
      IsConnected (closure (logTailSet r χ X)) ∧
      (0 : ℂ) ∈ closure (logTailSet r χ X) ∧
      ∃ c : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball c ρ ⊆ closure (logTailSet r χ X) := by
  let θ₀ := χ u; let C := basisC θ₀; have hC1 : 1 ≤ C := one_le_basisC hθ₀_im
  let c₂ : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-r); have hc₂_pos : 0 < c₂ := by positivity
  let K_big : ℕ := ⌈max (6 * C) (5 / 4) / c₂⌉₊ + 1
  have hK_ge1 : max (6 * C) (5 / 4) ≤ c₂ * K_big :=
    (div_le_iff₀' hc₂_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hK_ge2 : (5 / 4 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big :=
    (le_max_right (6 * C) (5 / 4)).trans (hK_ge1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg two_pos.le _))
      (Nat.cast_nonneg _)))
  have hr_neg : Tendsto (fun x : ℝ ↦ x ^ (-r)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hr_sub1 : Tendsto (fun x : ℝ ↦ x ^ (1 - r)) atTop (𝓝 0) := by
    simpa only [show -(r - 1) = 1 - r by ring] using
      tendsto_rpow_neg_atTop (by linarith : 0 < r - 1)
  have hCr_lim : Tendsto (fun x : ℝ ↦ C * x ^ (-r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hr_neg
  have herr_lim : Tendsto (fun x : ℝ ↦ C * (2 : ℝ) ^ (2 * r - 1) / (2 * r - 1) * x ^ (1 - r))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C * (2 : ℝ) ^ (2 * r - 1) / (2 * r - 1))).mul hr_sub1
  have h1_unit : IsUnit ((1 : ℕ) : ZMod m) := by
    simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod m))
  have hu_val_eq : ((u : ZMod m).val : ZMod m) = (u : ZMod m) := by
    let _ : NeZero m := ⟨hm.ne'⟩; exact ZMod.natCast_zmod_val _
  have hu_unit : IsUnit (((u : ZMod m).val : ℕ) : ZMod m) := by rw [hu_val_eq]; exact u.isUnit
  obtain ⟨X, hX_spec⟩ := eventually_atTop.mp ((eventually_ge_atTop (4 : ℝ)).and
    (((hr_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ hx ↦ hx.le).and
    (((hCr_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ hx ↦ hx.le).and
    ((herr_lim.eventually (Iio_mem_nhds (by
      linarith [le_max_right (6 * C) (5 / 4), hK_ge1] : (0 : ℝ) < (c₂ * K_big) / 3))).and
    ((eventually_card_primes_Ioc_ge hm h1_unit K_big).and
      (eventually_card_primes_Ioc_ge hm hu_unit K_big))))))
  obtain ⟨hX4, hXr, hCXr, hX_err, _, _⟩ := hX_spec X le_rfl
  have hcnt1 : ∀ x : ℝ, X ≤ x → K_big ≤ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = 1)).card := fun x hx ↦ by
    simpa only [Nat.cast_one] using (hX_spec x hx).2.2.2.2.1
  have hcnt2 : ∀ x : ℝ, X ≤ x → K_big ≤ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun p ↦ Nat.Prime p ∧ (p : ZMod m) = (u : ZMod m))).card := fun x hx ↦ by
    simpa only [hu_val_eq] using (hX_spec x hx).2.2.2.2.2
  have htail_geom := exists_connected_open_in_closure_logTailSet hr χ hθ₀_im K_big
    (Nat.succ_pos _) ⟨hK_ge1, hK_ge2⟩ hX4 hXr hCXr hX_err hcnt1 hcnt2
  have h0_mem : (0 : ℂ) ∈ closure (logTailSet r χ X) :=
    subset_closure ⟨∅, fun _ ↦ 1, by simp, by simp⟩
  have hpeel : ∀ n : ℕ, ∀ (F : Finset ℕ) (a : ℕ → ℕ), F.card = n →
      (∀ p ∈ F, Nat.Prime p ∧ X < (p : ℝ) ∧ 1 ≤ a p) →
      (∑ p ∈ F, logTerm r χ p (a p)) ∈ connectedComponentIn (closure (logTailSet r χ X)) 0 := by
    intro n; induction n with
    | zero =>
        intro F a hcard _; rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
        exact mem_connectedComponentIn h0_mem
    | succ n ih =>
        intro F a hcard hFa
        have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
        let q₁ : ℕ := F.max' hFne; have hq₁_mem : q₁ ∈ F := Finset.max'_mem F hFne
        let F' : Finset ℕ := F.erase q₁
        let w' : ℂ := ∑ p ∈ F', logTerm r χ p (a p)
        let δ : ℂ := logTerm r χ q₁ (a q₁); let w : ℂ := ∑ p ∈ F, logTerm r χ p (a p)
        have hw_eq : w = w' + δ :=
          (Finset.add_sum_erase F (fun p ↦ logTerm r χ p (a p)) hq₁_mem).symm.trans (add_comm _ _)
        have hw'_in : w' ∈ connectedComponentIn (closure (logTailSet r χ X)) 0 :=
          ih F' a (by rw [Finset.card_erase_of_mem hq₁_mem, hcard, Nat.add_sub_cancel])
            fun p hp ↦ hFa p (Finset.erase_subset _ _ hp)
        have hq₁_props := hFa q₁ hq₁_mem
        obtain ⟨L₁, L₂, hL₁_ge, hL₂_ge, hS_conn, h0_S, hS_sub⟩ :=
          htail_geom (q₁ : ℝ) hq₁_props.2.1.le
        let R := basisPhi θ₀ hθ₀_im ''
          ((Set.Icc 0 L₁ ×ˢ {(0 : ℝ)}) ∪ (Set.Icc (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Icc 0 L₂))
        have htrans : ∀ F₀ : Finset ℕ,
            (∀ p ∈ F₀, Nat.Prime p ∧ X < (p : ℝ) ∧ 1 ≤ a p ∧ p ≤ q₁) →
            (fun z ↦ (∑ p ∈ F₀, logTerm r χ p (a p)) + z) '' R ⊆
              closure (logTailSet r χ X) := fun F₀ hF₀ ↦
          (Set.image_mono hS_sub).trans
            ((image_closure_subset_closure_image (continuous_const.add continuous_id :
              Continuous fun z : ℂ ↦ (∑ p ∈ F₀, logTerm r χ p (a p)) + z)).trans
              (closure_mono (add_logTailSet_subset_explicit χ F₀ a hq₁_props.2.1 hF₀)))
        have hw'_trans := htrans F' fun p hp ↦ by
          have hpF := Finset.erase_subset _ _ hp
          exact ⟨(hFa p hpF).1, (hFa p hpF).2.1, (hFa p hpF).2.2, Finset.le_max' F p hpF⟩
        have hw_trans := htrans F fun p hp ↦
          ⟨(hFa p hp).1, (hFa p hp).2.1, (hFa p hp).2.2, Finset.le_max' F p hp⟩
        have hδ_norm : ‖δ‖ ≤ 2 * (q₁ : ℝ) ^ (-r) :=
          (exp_logTerm_eq (by linarith) χ hq₁_props.1 (by linarith) hXr hq₁_props.2.1 (a q₁)).2
        have hq_nn : 0 ≤ (q₁ : ℝ) ^ (-r) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have h34_ge : 9 * C ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big := by
          have h6 := (le_max_left (6 * C) (5 / 4)).trans hK_ge1
          have hcalc : (3 / 4 : ℝ) * (2 : ℝ) ^ (-r) * K_big = (3 / 2 : ℝ) * (c₂ * K_big) := by
            dsimp only [c₂]; ring
          linarith
        have hL₁_3 : 3 * C * (q₁ : ℝ) ^ (-r) ≤ L₁ / 3 := by
          linarith [mul_le_mul_of_nonneg_right h34_ge hq_nn, hL₁_ge]
        have hL₂_9 : 9 * C * (q₁ : ℝ) ^ (-r) ≤ L₂ :=
          (mul_le_mul_of_nonneg_right h34_ge hq_nn).trans hL₂_ge
        have hC_nn : 0 ≤ C * (q₁ : ℝ) ^ (-r) := mul_nonneg (by linarith) hq_nn
        have hCδ : C * ‖δ‖ ≤ 2 * (C * (q₁ : ℝ) ^ (-r)) := by nlinarith
        have hδ1 : |((basisPhi θ₀ hθ₀_im).symm δ).1| ≤ L₁ / 3 :=
          (abs_basisPhi_symm_fst_le hθ₀_im δ).trans (by change C * ‖δ‖ ≤ L₁ / 3; linarith)
        have hδ2 : |((basisPhi θ₀ hθ₀_im).symm δ).2| ≤ L₂ :=
          (abs_basisPhi_symm_snd_le hθ₀_im δ).trans (by change C * ‖δ‖ ≤ L₂; linarith)
        have hinter_ne : (((fun z ↦ w' + z) '' R) ∩ ((fun z ↦ w + z) '' R)).Nonempty := by
          rw [hw_eq]; exact rect_translate_inter_nonempty hθ₀_im (by linarith) (by linarith) hδ1 hδ2
        have hU_conn := (hS_conn.image _ (continuous_const.add continuous_id).continuousOn).union
          hinter_ne (hS_conn.image _ (continuous_const.add continuous_id).continuousOn)
        have hsub_cc := hU_conn.isPreconnected.subset_connectedComponentIn
          (Or.inl ⟨0, h0_S, add_zero w'⟩) (Set.union_subset hw'_trans hw_trans)
        rw [← connectedComponentIn_eq hw'_in] at hsub_cc
        exact hsub_cc (Or.inr ⟨0, h0_S, add_zero w⟩)
  have hcl_eq_cc : closure (logTailSet r χ X) =
      connectedComponentIn (closure (logTailSet r χ X)) 0 :=
    subset_antisymm
      (closure_minimal (fun z ⟨F, a, hFa, hEq⟩ ↦ hEq ▸ hpeel F.card F a rfl hFa)
        (isClosed_connectedComponentIn isClosed_closure 0))
      (connectedComponentIn_subset _ _)
  have hconn_cl : IsConnected (closure (logTailSet r χ X)) :=
    hcl_eq_cc ▸ isConnected_connectedComponentIn_iff.mpr h0_mem
  obtain ⟨L₁, L₂, hL₁_ge, hL₂_ge, _, _, hS_sub⟩ := htail_geom X le_rfl
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le
    (mul_pos (by linarith [hK_ge2]) (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < X) (-r))) hL₁_ge
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le
    (mul_pos (by linarith [hK_ge2]) (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < X) (-r))) hL₂_ge
  have hpt : (L₁ / 2, L₂ / 2) ∈ Set.Ioo (L₁ / 3) (2 * L₁ / 3) ×ˢ Set.Ioo 0 L₂ :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp
    ((basisPhi θ₀ hθ₀_im).toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
    (basisPhi θ₀ hθ₀_im (L₁ / 2, L₂ / 2)) ⟨_, hpt, rfl⟩
  exact ⟨X, hX4, hXr, hconn_cl, h0_mem, basisPhi θ₀ hθ₀_im (L₁ / 2, L₂ / 2), ρ, hρ_pos,
    hball.trans ((Set.image_mono ((Set.prod_mono Set.Ioo_subset_Icc_self
      Set.Ioo_subset_Icc_self).trans Set.subset_union_right)).trans hS_sub)⟩

/-! ### Prime-factor decomposition and downward induction on `M_j` -/

private noncomputable def coprimeNatFrom (j : ℕ) : Set ℕ+ :=
  {n : ℕ+ | ∀ i < j, ¬ Nat.nth Nat.Prime i ∣ (n : ℕ)}

private lemma coprimeNatFrom_zero : coprimeNatFrom 0 = Set.univ := by ext n; simp [coprimeNatFrom]

private noncomputable def primeFactorSum (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (p a : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (a + 1), (((p : ℝ) ^ (-r) : ℝ) : ℂ) ^ k * (χ p) ^ k

private noncomputable def primeFactorLimit (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (p : ℕ) : ℂ := (1 - (((p : ℝ) ^ (-r) : ℝ) : ℂ) * χ p)⁻¹

private noncomputable def primeFactorVal (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (p : ℕ) (a : ℕ∞) : ℂ :=
  if a = ⊤ then primeFactorLimit r χ p else primeFactorSum r χ p a.toNat

private lemma primeFactorVal_coe (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (p a : ℕ) :
    primeFactorVal r χ p (a : ℕ∞) = primeFactorSum r χ p a := by simp [primeFactorVal]

private lemma primeFactorVal_top (r : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (p : ℕ) :
    primeFactorVal r χ p ⊤ = primeFactorLimit r χ p := by simp [primeFactorVal]

private lemma norm_primeFactorBase_lt_one {r : ℝ} (hr : 1 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {p : ℕ} (hp : p.Prime) :
    ‖(((p : ℝ) ^ (-r) : ℝ) : ℂ) * χ p‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hrpow := Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < p) (by linarith : -r < 0)
  have hrpow_nn : 0 ≤ (p : ℝ) ^ (-r) := Real.rpow_nonneg (by linarith) _
  rw [norm_mul, Complex.norm_of_nonneg hrpow_nn]
  calc (p : ℝ) ^ (-r) * ‖χ p‖
      ≤ (p : ℝ) ^ (-r) * 1 :=
        mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ p) hrpow_nn
    _ < 1 := by linarith

private lemma primeFactorSum_eq_geom {r : ℝ} (hr : 1 < r) {m : ℕ} (χ : DirichletCharacter ℂ m)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    primeFactorSum r χ p a =
      (1 - ((((p : ℝ) ^ (-r) : ℝ) : ℂ) * χ p) ^ (a + 1)) /
        (1 - (((p : ℝ) ^ (-r) : ℝ) : ℂ) * χ p) := by
  let z : ℂ := (((p : ℝ) ^ (-r) : ℝ) : ℂ) * χ p
  have hz_norm : ‖z‖ < 1 := norm_primeFactorBase_lt_one hr χ hp
  have hz_ne : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz_norm; exact lt_irrefl 1 hz_norm
  have hsum : primeFactorSum r χ p a = ∑ k ∈ Finset.range (a + 1), z ^ k := by
    rw [primeFactorSum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [z, mul_pow]
  rw [hsum, geom_sum_eq hz_ne, ← neg_div_neg_eq, neg_sub, neg_sub]

private lemma primeFactorVal_ne_zero {r : ℝ} (hr : 1 < r) {m : ℕ} (χ : DirichletCharacter ℂ m)
    {p : ℕ} (hp : p.Prime) (a : ℕ∞) : primeFactorVal r χ p a ≠ 0 := by
  let z : ℂ := (((p : ℝ) ^ (-r) : ℝ) : ℂ) * χ p
  have hz_norm : ‖z‖ < 1 := norm_primeFactorBase_lt_one hr χ hp
  have hz_ne1 : 1 - z ≠ 0 := fun h ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1, norm_one] at hz_norm; exact lt_irrefl 1 hz_norm
  rcases eq_or_ne a ⊤ with rfl | hne
  · rw [primeFactorVal_top, primeFactorLimit]; exact inv_ne_zero hz_ne1
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hne
    rw [primeFactorVal_coe, primeFactorSum_eq_geom hr χ hp]
    have hpow_norm : ‖z ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_norm (Nat.succ_ne_zero k)
    exact div_ne_zero (fun h ↦ by
      have hz1 : z ^ (k + 1) = 1 := (sub_eq_zero.mp h).symm
      rw [hz1, norm_one] at hpow_norm; exact lt_irrefl 1 hpow_norm) hz_ne1

private lemma tendsto_primeFactorSum_atTop {r : ℝ} (hr : 1 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {p : ℕ} (hp : p.Prime) :
    Tendsto (primeFactorSum r χ p) atTop (𝓝 (primeFactorLimit r χ p)) := by
  let z : ℂ := (((p : ℝ) ^ (-r) : ℝ) : ℂ) * χ p
  have hpow : Tendsto (fun a : ℕ ↦ z ^ (a + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z)
      (norm_primeFactorBase_lt_one hr χ hp)).comp (tendsto_add_atTop_nat 1)).congr fun a ↦ ?_
    simp [norm_pow]
  have hlim : Tendsto (fun a : ℕ ↦ (1 - z ^ (a + 1)) / (1 - z)) atTop
      (𝓝 ((1 - 0) / (1 - z))) := (tendsto_const_nhds.sub hpow).div_const (1 - z)
  rw [sub_zero, one_div] at hlim
  exact hlim.congr fun a ↦ (primeFactorSum_eq_geom hr χ hp a).symm

private lemma closure_coprimeNatFrom_pred {r : ℝ} (hr : 1 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (j : ℕ) :
    closure (natDivisorSum (r : ℂ) χ '' coprimeNatFrom j) =
      ⋃ a : ℕ∞, (fun y ↦ primeFactorVal r χ (Nat.nth Nat.Prime j) a * y) ''
        closure (natDivisorSum (r : ℂ) χ '' coprimeNatFrom (j + 1)) := by
  classical
  let p := Nat.nth Nat.Prime j
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hsplit_elem : ∀ n ∈ coprimeNatFrom j, ∃ (a : ℕ) (n' : ℕ+),
      n' ∈ coprimeNatFrom (j + 1) ∧ n = pnatOf (p ^ a) * n' ∧
        natDivisorSum (r : ℂ) χ n = primeFactorSum r χ p a * natDivisorSum (r : ℂ) χ n' := by
    intro n hn
    let a : ℕ := (n : ℕ).factorization p; let n' : ℕ := (n : ℕ) / p ^ a
    have hn_mul : p ^ a * n' = (n : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) p
    have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hn_mul; exact n.ne_zero hn_mul.symm
    let n'_p : ℕ+ := ⟨n', hn'_pos⟩; have hn'_val : (n'_p : ℕ) = n' := rfl
    have hndvd : ¬ p ∣ n' := Nat.not_dvd_ordCompl hp n.ne_zero
    have hn'_mem : n'_p ∈ coprimeNatFrom (j + 1) := fun i hi hdvd ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
      · exact hn i hi_lt (hn_mul ▸ hdvd.mul_left _)
      · exact hndvd hdvd
    have hmul_pnat : n = pnatOf (p ^ a) * n'_p := PNat.coe_injective (by
      change (n : ℕ) = (pnatOf (p ^ a) : ℕ) * n'
      rw [pnatOf_coe_of_pos (pow_pos hp.pos a)]; exact hn_mul.symm)
    have hcop' : Nat.Coprime (pnatOf (p ^ a) : ℕ) (n'_p : ℕ) := by
      rw [hn'_val, pnatOf_coe_of_pos (pow_pos hp.pos a)]
      exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
    refine ⟨a, n'_p, hn'_mem, hmul_pnat, ?_⟩
    rw [hmul_pnat, natDivisorSum_mul_of_coprime (r : ℂ) χ hcop', natDivisorSum_prime_pow r χ hp a]
    rfl
  have hmul_mem : ∀ (a : ℕ) {n' : ℕ+}, n' ∈ coprimeNatFrom (j + 1) →
      pnatOf (p ^ a) * n' ∈ coprimeNatFrom j ∧
      natDivisorSum (r : ℂ) χ (pnatOf (p ^ a) * n') =
        primeFactorSum r χ p a * natDivisorSum (r : ℂ) χ n' := by
    intro a n' hn'
    have hcop' : Nat.Coprime (pnatOf (p ^ a) : ℕ) (n' : ℕ) := by
      rw [pnatOf_coe_of_pos (pow_pos hp.pos a)]
      exact (hp.coprime_iff_not_dvd.mpr (hn' j (Nat.lt_succ_self j))).pow_left a
    refine ⟨fun i hi hdvd ↦ ?_, ?_⟩
    · change Nat.nth Nat.Prime i ∣ (pnatOf (p ^ a) : ℕ) * (n' : ℕ) at hdvd
      rw [pnatOf_coe_of_pos (pow_pos hp.pos a)] at hdvd
      have hq := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
      rcases hq.dvd_mul.mp hdvd with hpow | hn'_dvd
      · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime hi).ne
          ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hpow))
      · exact hn' i (hi.trans (Nat.lt_succ_self j)) hn'_dvd
    · rw [natDivisorSum_mul_of_coprime (r : ℂ) χ hcop', natDivisorSum_prime_pow r χ hp a]; rfl
  refine subset_antisymm ?_ (Set.iUnion_subset fun a ↦ ?_)
  · intro x hx
    rw [Metric.mem_closure_iff] at hx
    have hseq : ∀ i : ℕ, ∃ n ∈ coprimeNatFrom j,
        dist (natDivisorSum (r : ℂ) χ n) x < 1 / ((i : ℝ) + 1) := fun i ↦
      let ⟨_, ⟨n, hn, rfl⟩, hy⟩ := hx (1 / ((i : ℝ) + 1)) (by positivity);
        ⟨n, hn, dist_comm x _ ▸ hy⟩
    choose n hn_mem hn_dist using hseq
    have hn_lim : Tendsto (fun i : ℕ ↦ natDivisorSum (r : ℂ) χ (n i)) atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun i ↦ (hn_dist i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    choose a n' hn'_mem _ hn'_eq using fun i ↦ hsplit_elem (n i) (hn_mem i)
    by_cases hbdd : BddAbove (Set.range a)
    · obtain ⟨M, hM⟩ := hbdd
      obtain ⟨a₀, ha₀_inf⟩ := Finite.exists_infinite_fiber
        (fun i : ℕ ↦ (⟨a i, Nat.lt_succ_of_le (hM (Set.mem_range_self i))⟩ : Fin (M + 1)))
      let S : Set ℕ := {i : ℕ | a i = a₀.1}
      have hS_inf : S.Infinite := fun hfin ↦ (Set.infinite_coe_iff.mp ha₀_inf) (hfin.subset
        fun i hi ↦ by
          simpa only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff] using
            congrArg Fin.val hi)
      let sub : ℕ → ℕ := Nat.nth (· ∈ S)
      have hsub_mem : ∀ k : ℕ, a (sub k) = a₀.1 := fun k ↦ Nat.nth_mem_of_infinite hS_inf k
      have hc_ne : primeFactorSum r χ p a₀.1 ≠ 0 := by
        simpa only [primeFactorVal_coe] using primeFactorVal_ne_zero hr χ hp (a₀.1 : ℕ∞)
      have h_sub_eq : ∀ k : ℕ,
          (primeFactorSum r χ p a₀.1)⁻¹ * natDivisorSum (r : ℂ) χ (n (sub k)) =
            natDivisorSum (r : ℂ) χ (n' (sub k)) := fun k ↦ by
        rw [hn'_eq (sub k), hsub_mem k, inv_mul_cancel_left₀ hc_ne]
      have hn'_lim : Tendsto (fun k : ℕ ↦ natDivisorSum (r : ℂ) χ (n' (sub k))) atTop
          (𝓝 ((primeFactorSum r χ p a₀.1)⁻¹ * x)) :=
        ((tendsto_const_nhds (x := (primeFactorSum r χ p a₀.1)⁻¹)).mul
          (hn_lim.comp (Nat.nth_strictMono hS_inf).tendsto_atTop)).congr h_sub_eq
      refine Set.mem_iUnion.mpr ⟨(a₀.1 : ℕ∞), _, mem_closure_of_tendsto hn'_lim
        (Eventually.of_forall fun k ↦ ⟨n' (sub k), hn'_mem (sub k), rfl⟩), ?_⟩
      dsimp only; rw [primeFactorVal_coe, mul_inv_cancel_left₀ hc_ne]
    · have hstep : ∀ m₀ k : ℕ, ∃ i, m₀ < i ∧ k ≤ a i := fun m₀ k ↦ by
        by_contra hnot; push Not at hnot
        refine hbdd ⟨max (Finset.sup (Finset.range (m₀ + 1)) a) k, ?_⟩
        rintro _ ⟨i, rfl⟩
        by_cases hi : i ≤ m₀
        · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
            (le_max_left _ _)
        · exact (hnot i (not_le.mp hi)).le.trans (le_max_right _ _)
      let sub : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun k prev ↦
        Classical.choose (hstep prev (k + 1))
      have hsub_mono : StrictMono sub :=
        strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (sub k) (k + 1))).1
      have ha_lim : Tendsto (fun k ↦ a (sub k)) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ match k with
          | 0 => Nat.zero_le _
          | k + 1 => (Classical.choose_spec (hstep (sub k) (k + 1))).2) tendsto_id
      have hL_ne : primeFactorLimit r χ p ≠ 0 := by
        simpa only [primeFactorVal_top] using primeFactorVal_ne_zero hr χ hp ⊤
      have hn'_lim : Tendsto (fun k : ℕ ↦ natDivisorSum (r : ℂ) χ (n' (sub k))) atTop
          (𝓝 ((primeFactorLimit r χ p)⁻¹ * x)) := by
        have hdiv : Tendsto (fun k : ℕ ↦ natDivisorSum (r : ℂ) χ (n' (sub k))) atTop
            (𝓝 (x / primeFactorLimit r χ p)) :=
          ((hn_lim.comp hsub_mono.tendsto_atTop).div
            ((tendsto_primeFactorSum_atTop hr χ hp).comp ha_lim) hL_ne).congr fun k ↦ by
            dsimp only [Pi.div_apply, Function.comp_apply]
            have hne : primeFactorSum r χ p (a (sub k)) ≠ 0 := by
              simpa only [primeFactorVal_coe] using
                primeFactorVal_ne_zero hr χ hp (a (sub k) : ℕ∞)
            rw [hn'_eq (sub k), mul_div_cancel_left₀ _ hne]
        rwa [div_eq_inv_mul] at hdiv
      refine Set.mem_iUnion.mpr ⟨⊤, _, mem_closure_of_tendsto hn'_lim
        (Eventually.of_forall fun k ↦ ⟨n' (sub k), hn'_mem (sub k), rfl⟩), ?_⟩
      dsimp only; rw [primeFactorVal_top, mul_inv_cancel_left₀ hL_ne]
  · rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_ne a ⊤ with rfl | ha_ne
    · rw [primeFactorVal_top, Metric.mem_closure_iff]; intro ε hε
      obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp (tendsto_primeFactorSum_atTop hr χ hp)
        (ε / (2 * (‖y‖ + 1))) (by positivity)
      have hA_dist := hA A le_rfl
      have hsA_pos : 0 < ‖primeFactorSum r χ p A‖ := norm_pos_iff.mpr (by
        simpa only [primeFactorVal_coe] using primeFactorVal_ne_zero hr χ hp (A : ℕ∞))
      obtain ⟨z, ⟨n', hn', rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hy
        (ε / (2 * ‖primeFactorSum r χ p A‖)) (by positivity)
      obtain ⟨hn_mem, hmul_eq⟩ := hmul_mem A hn'
      refine ⟨natDivisorSum (r : ℂ) χ (pnatOf (p ^ A) * n'), ⟨_, hn_mem, rfl⟩, ?_⟩
      rw [hmul_eq, Complex.dist_eq]
      have h1 : ‖primeFactorLimit r χ p * y - primeFactorSum r χ p A * y‖ < ε / 2 := by
        rw [Complex.dist_eq] at hA_dist; rw [← sub_mul, norm_mul]
        calc ‖primeFactorLimit r χ p - primeFactorSum r χ p A‖ * ‖y‖
            ≤ ‖primeFactorSum r χ p A - primeFactorLimit r χ p‖ * (‖y‖ + 1) := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          _ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := by gcongr
          _ = ε / 2 := by have hnz : ‖y‖ + 1 ≠ 0 := by positivity
                          field_simp [hnz]
      have h2 : ‖primeFactorSum r χ p A * y -
          primeFactorSum r χ p A * natDivisorSum (r : ℂ) χ n'‖ < ε / 2 := by
        rw [← mul_sub, norm_mul]; rw [Complex.dist_eq] at hz
        calc ‖primeFactorSum r χ p A‖ * ‖y - natDivisorSum (r : ℂ) χ n'‖
            < ‖primeFactorSum r χ p A‖ * (ε / (2 * ‖primeFactorSum r χ p A‖)) :=
              mul_lt_mul_of_pos_left hz hsA_pos
          _ = ε / 2 := by field_simp [hsA_pos.ne']
      exact (norm_sub_le_norm_sub_add_norm_sub _ (primeFactorSum r χ p A * y) _).trans_lt
        (by linarith)
    · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp ha_ne
      rw [primeFactorVal_coe]
      have hcont : Continuous (fun z : ℂ ↦ primeFactorSum r χ p k * z) :=
        continuous_const.mul continuous_id
      refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨y, hy, rfl⟩)
      rintro _ ⟨_, ⟨n', hn', rfl⟩, rfl⟩
      obtain ⟨hn_mem, hmul_eq⟩ := hmul_mem k hn'
      exact ⟨pnatOf (p ^ k) * n', hn_mem, hmul_eq⟩

private lemma ball_subset_mul_image {v c : ℂ} (hv : v ≠ 0) {ρ : ℝ} {E : Set ℂ}
    (hball : Metric.ball c ρ ⊆ E) :
    Metric.ball (v * c) (‖v‖ * ρ) ⊆ (fun y ↦ v * y) '' E := by
  intro w hw; rw [Metric.mem_ball, Complex.dist_eq] at hw
  refine ⟨w / v, hball ?_, mul_div_cancel₀ w hv⟩; rw [Metric.mem_ball, Complex.dist_eq]
  have hnorm : ‖v‖ * ‖w / v - c‖ < ‖v‖ * ρ := by
    rw [← norm_mul, mul_sub, mul_div_cancel₀ w hv]; exact hw
  exact lt_of_mul_lt_mul_left hnorm (norm_pos_iff.mpr hv).le

private lemma connected_ball_cover_step {r : ℝ} (hr : 1 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (j : ℕ) {E : Set ℂ} (hE_conn : IsConnected E)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hE_ball : Metric.ball c ρ ⊆ E) :
    ∃ (N : ℕ) (F : Fin N → Set ℂ),
      (∀ k : Fin N, IsConnected (F k) ∧ ∃ c' : ℂ, ∃ ρ' : ℝ, 0 < ρ' ∧ Metric.ball c' ρ' ⊆ F k) ∧
      (⋃ a : ℕ∞, (fun y ↦ primeFactorVal r χ (Nat.nth Nat.Prime j) a * y) '' E) =
        ⋃ k : Fin N, F k := by
  let p := Nat.nth Nat.Prime j; have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  let v : ℕ∞ → ℂ := primeFactorVal r χ p
  have hv_ne : ∀ a : ℕ∞, v a ≠ 0 := fun a ↦ primeFactorVal_ne_zero hr χ hp a
  have h1 : Tendsto (fun n : ℕ ↦ v (n : ℕ∞)) atTop (𝓝 (v ⊤)) := by
    simpa only [v, primeFactorVal_coe, primeFactorVal_top] using
      tendsto_primeFactorSum_atTop hr χ hp
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((h1.mul_const c) (Metric.ball_mem_nhds _
    (mul_pos (norm_pos_iff.mpr (hv_ne ⊤)) hρ)))
  let T₀ : Set ℂ := (fun y ↦ v ⊤ * y) '' E
  have hT₀_conn : IsConnected T₀ :=
    hE_conn.image _ (continuous_const.mul continuous_id).continuousOn
  have hT₀_ball : Metric.ball (v ⊤ * c) (‖v ⊤‖ * ρ) ⊆ T₀ := ball_subset_mul_image (hv_ne ⊤) hE_ball
  let tailSet : Set ℂ := T₀ ∪ ⋃ (n : ℕ) (_ : A ≤ n), (fun y ↦ v (n : ℕ∞) * y) '' E
  have htail_conn : IsConnected tailSet := by
    obtain ⟨y₀, hy₀⟩ := hT₀_conn.nonempty
    let S_fam : Set (Set ℂ) :=
      insert T₀ {U : Set ℂ | ∃ n : ℕ, A ≤ n ∧ U = T₀ ∪ (fun y ↦ v (n : ℕ∞) * y) '' E}
    have hU_mem : ∀ U ∈ S_fam, y₀ ∈ U ∧ IsPreconnected U := fun U hU ↦ by
      rcases Set.mem_insert_iff.mp hU with rfl | ⟨n, hn, rfl⟩
      · exact ⟨hy₀, hT₀_conn.isPreconnected⟩
      · have hinter : (T₀ ∩ (fun y ↦ v (n : ℕ∞) * y) '' E).Nonempty :=
          ⟨v (n : ℕ∞) * c, hT₀_ball (hA n hn), ⟨c, hE_ball (Metric.mem_ball_self hρ), rfl⟩⟩
        exact ⟨Or.inl hy₀, (hT₀_conn.union hinter
          (hE_conn.image _ (continuous_const.mul continuous_id).continuousOn)).isPreconnected⟩
    have hsUnion_eq : ⋃₀ S_fam = tailSet := by
      ext z; simp only [Set.mem_sUnion, tailSet, Set.mem_union, Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨U, hU, hz⟩ ↦ ?_, ?_⟩
      · rcases Set.mem_insert_iff.mp hU with rfl | ⟨n, hn, rfl⟩
        · exact Or.inl hz
        · exact hz.imp id fun hzn ↦ ⟨n, hn, hzn⟩
      · rintro (hz0 | ⟨n, hn, hzn⟩)
        · exact ⟨T₀, Set.mem_insert _ _, hz0⟩
        · exact ⟨T₀ ∪ (fun y ↦ v (n : ℕ∞) * y) '' E,
            Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩, Or.inr hzn⟩
    rw [← hsUnion_eq]
    exact ⟨⟨y₀, Set.mem_sUnion.mpr ⟨T₀, Set.mem_insert _ _, hy₀⟩⟩,
      isPreconnected_sUnion y₀ S_fam (fun U hU ↦ (hU_mem U hU).1) (fun U hU ↦ (hU_mem U hU).2)⟩
  let F : Fin (A + 1) → Set ℂ := fun k ↦
    if h : k.1 < A then (fun y ↦ v (k.1 : ℕ∞) * y) '' E else tailSet
  refine ⟨A + 1, F, fun k ↦ ?_, ?_⟩
  · dsimp only [F]; split_ifs with hk
    · exact ⟨hE_conn.image _ (continuous_const.mul continuous_id).continuousOn,
        v (k.1 : ℕ∞) * c, ‖v (k.1 : ℕ∞)‖ * ρ,
        mul_pos (norm_pos_iff.mpr (hv_ne _)) hρ, ball_subset_mul_image (hv_ne _) hE_ball⟩
    · exact ⟨htail_conn, v ⊤ * c, ‖v ⊤‖ * ρ,
        mul_pos (norm_pos_iff.mpr (hv_ne ⊤)) hρ, hT₀_ball.trans Set.subset_union_left⟩
  · ext z; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨a, ha⟩; rcases eq_or_ne a ⊤ with rfl | hne
      · exact ⟨⟨A, Nat.lt_succ_self A⟩,
          by dsimp only [F]; rw [dite_eq_right (lt_irrefl A)]; exact Or.inl ha⟩
      · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hne
        by_cases hnA : n < A
        · exact ⟨⟨n, Nat.lt_succ_of_lt hnA⟩, by dsimp only [F]; rw [dite_eq_left hnA]; exact ha⟩
        · exact ⟨⟨A, Nat.lt_succ_self A⟩, by
            dsimp only [F]; rw [dite_eq_right (lt_irrefl A)]
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨n, not_lt.mp hnA, ha⟩)⟩
    · rintro ⟨k, hk⟩; dsimp only [F] at hk; split_ifs at hk with hkA
      · exact ⟨(k.1 : ℕ∞), hk⟩
      · rcases hk with h0 | htail
        · exact ⟨⊤, h0⟩
        · obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp htail; exact ⟨(n : ℕ∞), hn⟩

/-! ### Main theorem -/

/-- For every real `r > 1` and every complex Dirichlet character `\chi`, the closure of the range
of `\sigma_{r,\Q,\chi}` in `ℂ` has finitely many connected components. -/
theorem connectedComponentCount_lt_top_of_rat {r : ℝ} (hr : 1 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) :
    connectedComponentCount (r : ℂ) ℚ χ < ⊤ := by
  by_cases hχ : IsRealCharacter χ
  · exact connectedComponentCount_lt_top_of_isRealCharacter hr ℚ hχ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact connectedComponentCount_lt_top_of_isRealCharacter hr ℚ (isRealCharacter_of_mod_zero χ)
  obtain ⟨u, hθ₀_im⟩ := exists_unit_im_ne_zero hχ
  obtain ⟨X, hX4, hXr, hconn_log, _, c₀, ρ₀, hρ₀, hball_log⟩ :=
    isConnected_and_contains_ball_logTailSet hr hm χ hθ₀_im
  let K : ℕ := Nat.count Nat.Prime (⌊X⌋₊ + 1)
  have hX_le_iff : ∀ i : ℕ, i < K ↔ (Nat.nth Nat.Prime i : ℝ) ≤ X := fun i ↦ by
    rw [Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, Nat.lt_succ_iff,
      Nat.le_floor_iff (by linarith)]
  have himg_eq : natDivisorSum (r : ℂ) χ '' coprimeNatFrom K =
      Complex.exp '' logTailSet r χ X := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨n, hn, rfl⟩
      let F : Finset ℕ := (n : ℕ).primeFactors; let a : ℕ → ℕ := fun p ↦ (n : ℕ).factorization p
      have hFa : ∀ p ∈ F, Nat.Prime p ∧ X < (p : ℝ) ∧ 1 ≤ a p := fun p hpF ↦ by
        have hp := Nat.prime_of_mem_primeFactors hpF; have hpdvd := Nat.dvd_of_mem_primeFactors hpF
        have hp_gt : X < (p : ℝ) := by
          by_contra hle
          have hnot := hn (Nat.count Nat.Prime p)
            ((hX_le_iff _).mpr ((Nat.nth_count hp).symm ▸ not_lt.mp hle))
          rw [Nat.nth_count hp] at hnot; exact hnot hpdvd
        exact ⟨hp, hp_gt, hp.factorization_pos_of_dvd n.ne_zero hpdvd⟩
      refine ⟨∑ p ∈ F, logTerm r χ p (a p), ⟨F, a, hFa, rfl⟩, ?_⟩
      rw [Complex.exp_sum, natDivisorSum_eq_prod_primeFactors (r : ℂ) χ n]
      exact Finset.prod_congr rfl fun p hpF ↦
        (exp_logTerm_eq (by linarith) χ (hFa p hpF).1 (by linarith) hXr (hFa p hpF).2.1 (a p)).1
    · rintro ⟨w, ⟨F, a, hFa, rfl⟩, rfl⟩
      let n : ℕ+ := pnatOf (∏ p ∈ F, p ^ a p)
      have hn_mem : n ∈ coprimeNatFrom K := fun i hi hdvd ↦ by
        have hq := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
        have hpos : 0 < ∏ p ∈ F, p ^ a p := Finset.prod_pos fun p hp ↦ pow_pos (hFa p hp).1.pos _
        change Nat.nth Nat.Prime i ∣ (pnatOf (∏ p ∈ F, p ^ a p) : ℕ) at hdvd
        rw [pnatOf_coe_of_pos hpos] at hdvd
        obtain ⟨p, hpF, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
        have hle := (hX_le_iff i).mp hi
        rw [(Nat.prime_dvd_prime_iff_eq hq (hFa p hpF).1).mp (hq.dvd_of_dvd_pow hqp)] at hle
        linarith [(hFa p hpF).2.1]
      refine ⟨n, hn_mem, ?_⟩
      rw [Complex.exp_sum, natDivisorSum_prod_prime_pow (r : ℂ) χ F a (fun p hp ↦ (hFa p hp).1)]
      exact Finset.prod_congr rfl fun p hp ↦
        (exp_logTerm_eq (by linarith) χ (hFa p hp).1 (by linarith) hXr (hFa p hp).2.1 (a p)).1.symm
  have hrsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := Real.summable_nat_rpow.mpr (by linarith)
  have hB : logTailSet r χ X ⊆ Metric.closedBall 0 (2 * ∑' n : ℕ, (n : ℝ) ^ (-r)) := by
    rintro z ⟨F, a, hFa, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖∑ p ∈ F, logTerm r χ p (a p)‖ ≤ ∑ p ∈ F, ‖logTerm r χ p (a p)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ F, 2 * (p : ℝ) ^ (-r) := Finset.sum_le_sum fun p hp ↦
          (exp_logTerm_eq (by linarith) χ (hFa p hp).1 (by linarith) hXr (hFa p hp).2.1 (a p)).2
      _ = 2 * ∑ p ∈ F, (p : ℝ) ^ (-r) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑' n : ℕ, (n : ℝ) ^ (-r) := by
          gcongr; exact hrsum.sum_le_tsum F fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hcl_compact : IsCompact (closure (logTailSet r χ X)) :=
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset isClosed_closure
      (closure_minimal hB Metric.isClosed_closedBall)
  have hcl_exp_eq : closure (natDivisorSum (r : ℂ) χ '' coprimeNatFrom K) =
      Complex.exp '' closure (logTailSet r χ X) := by
    rw [himg_eq]
    exact subset_antisymm (closure_minimal (Set.image_mono subset_closure)
      (hcl_compact.image Complex.continuous_exp).isClosed)
      (image_closure_subset_closure_image Complex.continuous_exp)
  have hbase_conn : IsConnected (closure (natDivisorSum (r : ℂ) χ '' coprimeNatFrom K)) :=
    hcl_exp_eq ▸ hconn_log.image _ Complex.continuous_exp.continuousOn
  have hbase_ball : ∃ c : ℂ, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball c ρ ⊆ closure (natDivisorSum (r : ℂ) χ '' coprimeNatFrom K) := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (Complex.isOpenMap_exp _ Metric.isOpen_ball)
      (Complex.exp c₀) ⟨c₀, Metric.mem_ball_self hρ₀, rfl⟩
    exact ⟨Complex.exp c₀, ρ, hρ, hball.trans (hcl_exp_eq ▸ Set.image_mono hball_log)⟩
  have hstep : ∀ d : ℕ, d ≤ K →
      ∃ (N : ℕ) (E : Fin N → Set ℂ),
        (∀ i : Fin N, IsConnected (E i) ∧ ∃ c : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball c ρ ⊆ E i) ∧
        closure (natDivisorSum (r : ℂ) χ '' coprimeNatFrom (K - d)) = ⋃ i : Fin N, E i := by
    intro d; induction d with
    | zero =>
        intro _; rw [Nat.sub_zero]; obtain ⟨c, ρ, hρ, hball⟩ := hbase_ball
        exact ⟨1, fun _ ↦ closure (natDivisorSum (r : ℂ) χ '' coprimeNatFrom K),
          fun _ ↦ ⟨hbase_conn, c, ρ, hρ, hball⟩, by ext z; simp⟩
    | succ d ih =>
        intro hd; obtain ⟨N, E, hE, heq⟩ := ih (Nat.le_of_succ_le hd)
        rw [show K - d = (K - (d + 1)) + 1 by omega] at heq
        rw [closure_coprimeNatFrom_pred hr χ (K - (d + 1)), heq]
        choose M F hF hFeq using fun i : Fin N ↦ connected_ball_cover_step hr χ (K - (d + 1))
          (hE i).1 (hE i).2.choose_spec.choose_spec.1 (hE i).2.choose_spec.choose_spec.2
        have hswap : (⋃ a : ℕ∞,
              (fun y ↦ primeFactorVal r χ (Nat.nth Nat.Prime (K - (d + 1))) a * y) ''
                ⋃ i : Fin N, E i) = ⋃ i : Fin N, ⋃ k : Fin (M i), F i k := by
          ext z; simp only [Set.mem_iUnion, Set.mem_image]; constructor
          · rintro ⟨a, y, ⟨i, hy⟩, rfl⟩
            exact ⟨i, Set.mem_iUnion.mp (hFeq i ▸ Set.mem_iUnion.mpr ⟨a, y, hy, rfl⟩)⟩
          · rintro ⟨i, k, hzk⟩
            obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.mp (hFeq i ▸ Set.mem_iUnion.mpr ⟨k, hzk⟩)
            exact ⟨a, y, ⟨i, hy⟩, rfl⟩
        rw [hswap]
        let N' := ∑ i : Fin N, M i; let e : (Σ i : Fin N, Fin (M i)) ≃ Fin N' := finSigmaFinEquiv
        refine ⟨N', fun t ↦ F (e.symm t).1 (e.symm t).2, fun t ↦ hF (e.symm t).1 (e.symm t).2,
          by ext z; simp only [Set.mem_iUnion]; exact ⟨fun ⟨i, k, hz⟩ ↦ ⟨e ⟨i, k⟩, by
            rw [Equiv.symm_apply_apply]; exact hz⟩,
            fun ⟨t, hz⟩ ↦ ⟨(e.symm t).1, (e.symm t).2, hz⟩⟩⟩
  obtain ⟨N₀, E₀, hE₀, heq₀⟩ := hstep K le_rfl
  rw [Nat.sub_self, coprimeNatFrom_zero, Set.image_univ] at heq₀
  rw [connectedComponentCount_rat, heq₀]
  exact (enatCard_connectedComponents_le_of_finite_connected_cover rfl
    (fun i ↦ (hE₀ i).1)).trans_lt (ENat.natCast_lt_top N₀)

end Papers.arxiv_2605_26482
