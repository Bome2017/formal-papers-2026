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

public import Papers.arxiv_2607_01614.BasisMultiplicity
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.ProjIcc

/-!
# Section 3 of arXiv:2607.01614: Classical Banach Spaces of Uniform Multiplicity Infinity

Formalization of the four classical Banach-space results in Section 3 of *On the Power Set of
Quasinilpotent Operators in Banach Spaces* (`arXiv:2607.01614`, Hu--Ji--Liang;
`PowerSet_BanachSpace.tex`) under standard Lean axioms.

## Main declarations & source correspondence
* Proposition `\ref{B:lp}` (`L790-820`):
  `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfInfiniteIndex_lp_nat`
* Corollary for $c_0$ (`L822-829`):
  `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfInfiniteIndex_c0`
* Proposition for $L^p[0, 1]$ (`L831-865`):
  `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfInfiniteIndex_Lp_Icc`
* Proposition `\ref{S3:cuni}` (`L867-870`, proof `L931-969`):
  `Papers.«arxiv-2607.01614».hasUniformMultiplicityInfinityOfInfiniteIndex_continuousMap_circle`
-/

public section

noncomputable section

namespace Papers.arxiv_2607_01614

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Function NNReal lp ZeroAtInfty

-- ## Infinite-dimensional constant direct-sum helpers

private lemma not_finiteDimensional_of_linearIndependent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (v : ℕ → X) (hv : LinearIndependent ℂ v) :
    ¬ FiniteDimensional ℂ X := by
  intro _
  have hle := (hv.comp (Fin.val : Fin (Module.finrank ℂ X + 1) → ℕ)
    Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

private lemma hasUniformMultiplicityInfinityOfInfiniteIndex_lp_const (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hinf : ¬ FiniteDimensional ℂ E)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    HasUniformMultiplicityInfinityOfInfiniteIndex (lp (fun _ : ℕ ↦ E) p) :=
  let hid : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  hasUniformMultiplicityInfinityOfInfiniteIndex_lp (fun _ ↦ hinf)
    (fun _ _ ↦ ContinuousLinearEquiv.refl ℂ E) ⟨1, fun _ _ ↦ ⟨hid, hid⟩⟩ hp_top

private lemma hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum_const (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hinf : ¬ FiniteDimensional ℂ E) :
    HasUniformMultiplicityInfinityOfInfiniteIndex (C0DirectSum ℂ (fun _ : ℕ ↦ E)) :=
  let hid : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum (fun _ ↦ hinf)
    (fun _ _ ↦ ContinuousLinearEquiv.refl ℂ E) ⟨1, fun _ _ ↦ ⟨hid, hid⟩⟩

-- ## Proposition `B:lp`: `ℓ^p(ℕ, ℂ)`

private def dyadicPairFn (q : ℕ × ℕ) : ℕ := 2 ^ q.1 * (2 * q.2 + 1) - 1

private lemma dyadicPairFn_add_one (q : ℕ × ℕ) :
    dyadicPairFn q + 1 = 2 ^ q.1 * (2 * q.2 + 1) := by
  have : 1 ≤ 2 ^ q.1 * (2 * q.2 + 1) := Nat.mul_pos (pow_pos (by decide) _) (by omega)
  dsimp [dyadicPairFn]; omega

private lemma eq_of_two_pow_mul_odd {k₁ k₂ m₁ m₂ : ℕ}
    (h : 2 ^ k₁ * (2 * m₁ + 1) = 2 ^ k₂ * (2 * m₂ + 1)) (hlt : k₁ < k₂) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
  rw [pow_add, mul_assoc] at h; have hodd := Nat.mul_left_cancel (pow_pos (by decide) k₁) h
  rw [pow_succ', mul_assoc] at hodd; omega

private lemma dyadicPairFn_injective : Function.Injective dyadicPairFn := by
  rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h
  have h1 : 2 ^ k₁ * (2 * m₁ + 1) = 2 ^ k₂ * (2 * m₂ + 1) := by
    have := congrArg (· + 1) h; simpa [dyadicPairFn_add_one] using this
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (eq_of_two_pow_mul_odd h1 hlt).elim
  · have := Nat.mul_left_cancel (pow_pos (by decide) k₁) h1; ext <;> omega
  · exact (eq_of_two_pow_mul_odd h1.symm hgt).elim

private lemma exists_two_pow_mul_odd (M : ℕ) : 0 < M → ∃ k m : ℕ, 2 ^ k * (2 * m + 1) = M := by
  refine Nat.strong_induction_on M fun M ih hM ↦ ?_
  rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨k, m, hkm⟩ := ih r (by omega) (by omega)
    exact ⟨k + 1, m, by rw [pow_succ', mul_assoc, hkm]; omega⟩
  · exact ⟨0, r, by rw [pow_zero, one_mul]; omega⟩

private lemma dyadicPairFn_surjective : Function.Surjective dyadicPairFn := fun n ↦ by
  obtain ⟨k, m, hkm⟩ := exists_two_pow_mul_odd (n + 1) (Nat.succ_pos n)
  exact ⟨(k, m), by have := (dyadicPairFn_add_one (k, m)).trans hkm; omega⟩

private def dyadicPairEquiv : ℕ × ℕ ≃ ℕ :=
  Equiv.ofBijective dyadicPairFn ⟨dyadicPairFn_injective, dyadicPairFn_surjective⟩

private def lpNatSlice {p : ℝ≥0∞} (hp_pos : 0 < p.toReal) (x : ℓ^p(ℕ, ℂ)) (k : ℕ) :
    ℓ^p(ℕ, ℂ) :=
  ⟨fun m ↦ x (dyadicPairEquiv (k, m)), (memℓp_gen_iff hp_pos).2 <|
    ((summable_prod_of_nonneg (f := fun q : ℕ × ℕ ↦ ‖x (dyadicPairEquiv q)‖ ^ p.toReal)
      (fun _ ↦ by positivity)).1
      (((lp.memℓp x).summable hp_pos).comp_injective dyadicPairEquiv.injective)).1 k⟩

private lemma lpNatSlice_apply {p : ℝ≥0∞} (hp_pos : 0 < p.toReal) (x : ℓ^p(ℕ, ℂ)) (k m : ℕ) :
    lpNatSlice hp_pos x k m = x (dyadicPairEquiv (k, m)) := by dsimp [lpNatSlice]

private lemma lpNatSlice_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_pos : 0 < p.toReal)
    (x : ℓ^p(ℕ, ℂ)) : Memℓp (lpNatSlice hp_pos x) p := by
  refine (memℓp_gen_iff hp_pos).2 ?_
  have hx : Summable (fun q : ℕ × ℕ ↦ ‖x (dyadicPairEquiv q)‖ ^ p.toReal) :=
    ((lp.memℓp x).summable hp_pos).comp_injective dyadicPairEquiv.injective
  have hprod := ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hx).2
  simpa only [lp.norm_rpow_eq_tsum hp_pos (lpNatSlice hp_pos x _), lpNatSlice_apply] using hprod

private def lpNatEquivLpProd (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ℓ^p(ℕ, ℂ) ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℓ^p(ℕ, ℂ)) p :=
  let hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  { toFun := fun x ↦ ⟨lpNatSlice hp_pos x, lpNatSlice_memℓp hp_pos x⟩
    invFun := fun y ↦ ⟨fun n ↦ y (dyadicPairEquiv.symm n).1 (dyadicPairEquiv.symm n).2, by
      refine (memℓp_gen_iff hp_pos).2 ?_
      have hy_row (k : ℕ) := (lp.memℓp (y k)).summable hp_pos
      have hy_col : Summable (fun k : ℕ ↦ ∑' m : ℕ, ‖y k m‖ ^ p.toReal) := by
        simpa only [← lp.norm_rpow_eq_tsum hp_pos (y _)] using (lp.memℓp y).summable hp_pos
      have hprod : Summable (fun q : ℕ × ℕ ↦ ‖y q.1 q.2‖ ^ p.toReal) :=
        (summable_prod_of_nonneg (fun _ ↦ by positivity)).2 ⟨hy_row, hy_col⟩
      exact hprod.comp_injective dyadicPairEquiv.symm.injective⟩
    left_inv := fun x ↦ lp.ext <| funext fun n ↦ by
      change x (dyadicPairEquiv (dyadicPairEquiv.symm n)) = x n
      rw [dyadicPairEquiv.apply_symm_apply]
    right_inv := fun y ↦ by
      ext k m; change y (dyadicPairEquiv.symm (dyadicPairEquiv (k, m))).1
        (dyadicPairEquiv.symm (dyadicPairEquiv (k, m))).2 = y k m
      rw [dyadicPairEquiv.symm_apply_apply]
    map_add' := fun _ _ ↦ by ext k m; rfl
    map_smul' := fun _ _ ↦ by ext k m; rfl
    norm_map' := fun x ↦ by
      have hx : Summable (fun q : ℕ × ℕ ↦ ‖x (dyadicPairEquiv q)‖ ^ p.toReal) :=
        ((lp.memℓp x).summable hp_pos).comp_injective dyadicPairEquiv.injective
      have hprod := (summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hx
      have hrpow :
          ‖(⟨lpNatSlice hp_pos x, lpNatSlice_memℓp hp_pos x⟩ :
            lp (fun _ : ℕ ↦ ℓ^p(ℕ, ℂ)) p)‖ ^ p.toReal = ‖x‖ ^ p.toReal := by
        rw [lp.norm_rpow_eq_tsum hp_pos, lp.norm_rpow_eq_tsum hp_pos]
        simp_rw [lp.norm_rpow_eq_tsum hp_pos (lpNatSlice hp_pos x _), lpNatSlice_apply]
        rw [← hx.tsum_prod' hprod.1, Equiv.tsum_eq dyadicPairEquiv (fun n ↦ ‖x n‖ ^ p.toReal)]
      exact Real.rpow_left_injOn hp_pos.ne' (lp.norm_nonneg' _) (lp.norm_nonneg' _) hrpow }

private lemma not_finiteDimensional_lp_nat (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ FiniteDimensional ℂ (ℓ^p(ℕ, ℂ)) := by
  refine not_finiteDimensional_of_linearIndependent (fun n ↦ lp.single p n (1 : ℂ)) ?_
  rw [linearIndependent_iff']; intro s g hg i hi
  have heval := congrArg (fun x : ℓ^p(ℕ, ℂ) ↦ x i) hg
  simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
    lp.single_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne (Ne.symm hji)])
    (fun his ↦ absurd hi his)] at heval
  simpa using heval

/-- Proposition `\ref{B:lp}`: for $1 \le p < \infty$, $\ell^p(\mathbb{N}, \mathbb{C})$ has
uniform multiplicity infinity of infinite index. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_lp_nat (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) :
    HasUniformMultiplicityInfinityOfInfiniteIndex (ℓ^p(ℕ, ℂ)) :=
  (hasUniformMultiplicityInfinityOfInfiniteIndex_lp_const (ℓ^p(ℕ, ℂ))
    (not_finiteDimensional_lp_nat p) hp_top).of_equiv
      (lpNatEquivLpProd p hp_top).symm.toContinuousLinearEquiv

-- ## Corollary for `c₀`

private lemma not_finiteDimensional_c0DirectSum :
    ¬ FiniteDimensional ℂ (C0DirectSum ℂ (fun _ : ℕ ↦ ℂ)) := by
  refine not_finiteDimensional_of_linearIndependent
    (fun n ↦ C0DirectSum.single (𝕜 := ℂ) n (1 : ℂ)) ?_
  rw [linearIndependent_iff']; intro s g hg i hi
  have heval := congrArg (fun x : C0DirectSum ℂ (fun _ : ℕ ↦ ℂ) ↦ x i) hg
  rw [C0DirectSum.sum_apply, C0DirectSum.zero_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [C0DirectSum.smul_apply, C0DirectSum.single_eq_of_ne (Ne.symm hji), smul_zero])
    (fun his ↦ absurd hi his)] at heval
  simpa [C0DirectSum.smul_apply, C0DirectSum.single_eq_same] using heval

/-- Corollary for $c_0$: $C_0(\mathbb{N}, \mathbb{C})$ has uniform multiplicity infinity of
infinite index. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_c0 :
    HasUniformMultiplicityInfinityOfInfiniteIndex C₀(ℕ, ℂ) :=
  (hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum_const
    (C0DirectSum ℂ (fun _ : ℕ ↦ ℂ)) not_finiteDimensional_c0DirectSum).of_equiv
      ((C0DirectSum.natStabilizeEquiv (𝕜 := ℂ) ℂ).trans
        (C0DirectSum.equivZeroAtInftyNat ℂ)).toContinuousLinearEquiv

-- ## Proposition for `L^p[0, 1]`

private def dyadicInterval (n : ℕ) : Set ℝ :=
  Set.Ico (1 - (2 : ℝ)⁻¹ ^ n) (1 - (2 : ℝ)⁻¹ ^ (n + 1))

private lemma dyadicInterval_measurableSet (n : ℕ) : MeasurableSet (dyadicInterval n) :=
  measurableSet_Ico

private lemma dyadicInterval_subset_Ico (n : ℕ) : dyadicInterval n ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hx ↦ ⟨by
    linarith [hx.1, pow_le_one₀ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n)],
    by linarith [hx.2, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) by positivity]⟩

private lemma dyadicInterval_pairwise_disjoint : Pairwise (Disjoint on dyadicInterval) := by
  have hdisj {a b : ℕ} (hab : a < b) : Disjoint (dyadicInterval a) (dyadicInterval b) :=
    have hpow : (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ (a + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hab
    Set.disjoint_left.mpr fun x hxa hxb ↦ by linarith [hxa.2, hxb.1]
  intro m n hne; rcases lt_or_gt_of_ne hne with h | h; exacts [hdisj h, (hdisj h).symm]

private lemma iUnion_dyadicInterval : ⋃ n : ℕ, dyadicInterval n = Set.Ico (0 : ℝ) 1 := by
  classical
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩; exact dyadicInterval_subset_Ico n hxn
  · have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n < 1 - x :=
      (htend.eventually (eventually_lt_nhds (sub_pos.mpr hx.2))).exists
    let N := Nat.find hex
    have hN : (2 : ℝ)⁻¹ ^ N < 1 - x := Nat.find_spec hex
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (fun h0 ↦ by rw [h0, pow_zero] at hN; linarith [hx.1] : N ≠ 0)
    have hm_not : ¬ (2 : ℝ)⁻¹ ^ m < 1 - x := Nat.find_min hex (by omega)
    rw [hm, Nat.succ_eq_add_one] at hN; exact Set.mem_iUnion.mpr ⟨m, by linarith, by linarith⟩

private lemma lp_norm_rpow_eq_lintegral {μ : Measure ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp_top : p ≠ ⊤) (g : Lp ℂ p μ) :
    ‖g‖ ^ p.toReal = (∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ).toReal := by
  rw [Lp.norm_def, ENNReal.toReal_rpow,
    eLpNorm_eq_eLpNorm' hp0 hp_top (Lp.aestronglyMeasurable g),
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp_top)]

private def lpIcoSlice {p : ℝ≥0∞} (f : Lp ℂ p (volume.restrict (Set.Ico (0 : ℝ) 1))) (n : ℕ) :
    Lp ℂ p (volume.restrict (dyadicInterval n)) :=
  ((Lp.memLp f).mono_measure
    (Measure.restrict_mono (dyadicInterval_subset_Ico n) le_rfl)).toLp f

private lemma lpIcoSlice_ae_eq {p : ℝ≥0∞}
    (f : Lp ℂ p (volume.restrict (Set.Ico (0 : ℝ) 1))) (n : ℕ) :
    lpIcoSlice f n =ᵐ[volume.restrict (dyadicInterval n)] f := MemLp.coeFn_toLp _

private lemma lpIcoSlice_norm_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (f : Lp ℂ p (volume.restrict (Set.Ico (0 : ℝ) 1))) (n : ℕ) :
    ‖lpIcoSlice f n‖ ^ p.toReal =
      (∫⁻ x in dyadicInterval n, ‖f x‖ₑ ^ p.toReal ∂volume).toReal := by
  rw [lp_norm_rpow_eq_lintegral hp0 hp_top]
  exact congrArg ENNReal.toReal <| lintegral_congr_ae <|
    (lpIcoSlice_ae_eq f n).mono fun x hx ↦ by simp only [hx]

private def lpIcoLinearIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    Lp ℂ p (volume.restrict (Set.Ico (0 : ℝ) 1)) →ₗᵢ[ℂ]
      lp (fun n : ℕ ↦ Lp ℂ p (volume.restrict (dyadicInterval n))) p :=
  let hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let hsum_lt : ∀ f : Lp ℂ p (volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∑' n : ℕ, ∫⁻ x in dyadicInterval n, ‖f x‖ₑ ^ p.toReal ∂volume < ⊤ := fun f ↦ by
    rw [← lintegral_iUnion dyadicInterval_measurableSet dyadicInterval_pairwise_disjoint,
      iUnion_dyadicInterval]
    exact lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top (Lp.eLpNorm_lt_top f)
  { toFun := fun f ↦ ⟨lpIcoSlice f, by
      refine (memℓp_gen_iff hp_pos).2 ?_; simp_rw [lpIcoSlice_norm_rpow hp0 hp_top f]
      exact ENNReal.summable_toReal (hsum_lt f).ne⟩
    map_add' := fun f g ↦ lp.ext <| funext fun n ↦ Lp.ext <| by
      filter_upwards [lpIcoSlice_ae_eq (f + g) n, Lp.coeFn_add (lpIcoSlice f n) (lpIcoSlice g n),
        lpIcoSlice_ae_eq f n, lpIcoSlice_ae_eq g n,
        ae_mono (Measure.restrict_mono (dyadicInterval_subset_Ico n) le_rfl) (Lp.coeFn_add f g)]
        with x h1 h2 h3 h4 h5
      simp only [lp.coeFn_add, Pi.add_apply] at h2 h5 ⊢; rw [h1, h2, h3, h4, h5]
    map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ Lp.ext <| by
      filter_upwards [lpIcoSlice_ae_eq (c • f) n, Lp.coeFn_smul c (lpIcoSlice f n),
        lpIcoSlice_ae_eq f n,
        ae_mono (Measure.restrict_mono (dyadicInterval_subset_Ico n) le_rfl) (Lp.coeFn_smul c f)]
        with x h1 h2 h3 h4
      simp only [lp.coeFn_smul, RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢; rw [h1, h2, h3, h4]
    norm_map' := fun f ↦ by
      have hne := (hsum_lt f).ne
      have hterm (n : ℕ) := (ENNReal.lt_top_of_tsum_ne_top hne n).ne
      have hmem : Memℓp (lpIcoSlice f) p := by
        rw [memℓp_gen_iff hp_pos]; simp_rw [lpIcoSlice_norm_rpow hp0 hp_top f]
        exact ENNReal.summable_toReal hne
      have hrpow :
          ‖(⟨lpIcoSlice f, hmem⟩ :
            lp (fun n : ℕ ↦ Lp ℂ p (volume.restrict (dyadicInterval n))) p)‖ ^ p.toReal =
            ‖f‖ ^ p.toReal := by
        rw [lp.norm_rpow_eq_tsum hp_pos, lp_norm_rpow_eq_lintegral hp0 hp_top f]
        simp_rw [lpIcoSlice_norm_rpow hp0 hp_top f]
        rw [← ENNReal.tsum_toReal_eq hterm,
          ← lintegral_iUnion dyadicInterval_measurableSet dyadicInterval_pairwise_disjoint,
          iUnion_dyadicInterval]
      change ‖(⟨lpIcoSlice f, hmem⟩ :
        lp (fun n : ℕ ↦ Lp ℂ p (volume.restrict (dyadicInterval n))) p)‖ = ‖f‖
      exact Real.rpow_left_injOn hp_pos.ne' (lp.norm_nonneg' _) (norm_nonneg f) hrpow }

private lemma lpIcoLinearIsometry_surjective (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    Function.Surjective (lpIcoLinearIsometry p hp_top) := by
  classical
  intro y
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let rep (n : ℕ) : ℝ → ℂ := (Lp.aestronglyMeasurable (y n)).mk (y n)
  have hrep_sm (n : ℕ) : StronglyMeasurable (rep n) :=
    (Lp.aestronglyMeasurable (y n)).stronglyMeasurable_mk
  have hrep_ae (n : ℕ) : y n =ᵐ[volume.restrict (dyadicInterval n)] rep n :=
    (Lp.aestronglyMeasurable (y n)).ae_eq_mk
  let F (x : ℝ) : ℂ := ∑' n : ℕ, (dyadicInterval n).indicator (rep n) x
  have hF_on : ∀ (n : ℕ) {x : ℝ}, x ∈ dyadicInterval n → F x = rep n x := fun n {x} hx ↦ by
    dsimp [F]; rw [tsum_eq_single n (fun m hm ↦ Set.indicator_of_notMem
      (Set.disjoint_right.mp (dyadicInterval_pairwise_disjoint hm) hx) _),
      Set.indicator_of_mem hx _]
  have hF_sm : StronglyMeasurable F := by
    refine stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
      (fun N ↦ Finset.stronglyMeasurable_sum (Finset.range N) fun n _ ↦
        (hrep_sm n).indicator (dyadicInterval_measurableSet n)) ?_
    rw [tendsto_pi_nhds]; intro x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (iUnion_dyadicInterval.symm ▸ hx)
      rw [hF_on n hxn]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n + 1, fun N hN ↦ ?_⟩)
      dsimp only
      rw [Finset.sum_apply, Finset.sum_eq_single n (fun m _ hm ↦ Set.indicator_of_notMem
        (Set.disjoint_right.mp (dyadicInterval_pairwise_disjoint hm) hxn) _)
        (fun hnN ↦ absurd (Finset.mem_range.mpr (by omega)) hnN), Set.indicator_of_mem hxn]
    · have hzero (n : ℕ) : (dyadicInterval n).indicator (rep n) x = 0 :=
        Set.indicator_of_notMem (fun hxn ↦ hx (dyadicInterval_subset_Ico n hxn)) _
      rw [show F x = 0 from by dsimp [F]; simp only [hzero, tsum_zero]]
      refine tendsto_const_nhds.congr fun N ↦ by
        rw [Finset.sum_apply]; exact (Finset.sum_eq_zero fun n _ ↦ hzero n).symm
  have hF_mem : MemLp F p (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hF_sm.aestronglyMeasurable,
      ← iUnion_dyadicInterval,
      lintegral_iUnion dyadicInterval_measurableSet dyadicInterval_pairwise_disjoint]
    have hterm (n : ℕ) : ∫⁻ x in dyadicInterval n, ‖F x‖ₑ ^ p.toReal ∂volume =
        ENNReal.ofReal (‖y n‖ ^ p.toReal) := by
      have h1 : ∫⁻ x in dyadicInterval n, ‖F x‖ₑ ^ p.toReal ∂volume =
          ∫⁻ x in dyadicInterval n, ‖y n x‖ₑ ^ p.toReal ∂volume := lintegral_congr_ae <| by
        filter_upwards [ae_restrict_mem (dyadicInterval_measurableSet n), hrep_ae n]
          with x hxn hx; rw [hF_on n hxn, ← hx]
      have hlt :=
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top (Lp.eLpNorm_lt_top (y n))
      rw [h1, lp_norm_rpow_eq_lintegral hp0 hp_top (y n), ENNReal.ofReal_toReal hlt.ne]
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((lp.memℓp y).summable hp_pos)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hF_mem.toLp F, lp.ext <| funext fun n ↦ Lp.ext ?_⟩
  filter_upwards [lpIcoSlice_ae_eq (hF_mem.toLp F) n,
    ae_mono (Measure.restrict_mono (dyadicInterval_subset_Ico n) le_rfl) hF_mem.coeFn_toLp,
    ae_restrict_mem (dyadicInterval_measurableSet n), hrep_ae n] with x h1 h2 hxn h3
  change (lpIcoSlice (hF_mem.toLp F) n : ℝ → ℂ) x = (y n : ℝ → ℂ) x
  rw [h1, h2, hF_on n hxn, ← h3]

private def lpIcoEquivlp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    Lp ℂ p (volume.restrict (Set.Ico (0 : ℝ) 1)) ≃ₗᵢ[ℂ]
      lp (fun n : ℕ ↦ Lp ℂ p (volume.restrict (dyadicInterval n))) p :=
  LinearIsometryEquiv.ofSurjective (lpIcoLinearIsometry p hp_top)
    (lpIcoLinearIsometry_surjective p hp_top)

private def dyadicScale (i j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℤ) - (i : ℤ))

private lemma dyadicScale_pos (i j : ℕ) : 0 < dyadicScale i j := by
  dsimp [dyadicScale]; positivity

private lemma dyadicScale_symm (i j : ℕ) : dyadicScale j i = (dyadicScale i j)⁻¹ := by
  dsimp [dyadicScale]; rw [← zpow_neg]; congr 1; omega

private def dyadicAffine (i j : ℕ) (x : ℝ) : ℝ := dyadicScale i j * x + (1 - dyadicScale i j)

private lemma dyadicAffine_cancel (i j : ℕ) (x : ℝ) :
    dyadicAffine i j (dyadicAffine j i x) = x := by
  have := (dyadicScale_pos i j).ne'
  dsimp [dyadicAffine]; rw [dyadicScale_symm i j]; field_simp; ring

private def dyadicAffineHomeo (i j : ℕ) : ℝ ≃ₜ ℝ where
  toEquiv := ⟨dyadicAffine i j, dyadicAffine j i,
    dyadicAffine_cancel j i, dyadicAffine_cancel i j⟩
  continuous_toFun := by unfold dyadicAffine; fun_prop
  continuous_invFun := by unfold dyadicAffine; fun_prop

private lemma dyadicScale_mul_inv_two_pow (i j k : ℕ) :
    dyadicScale i j * (2 : ℝ)⁻¹ ^ (j + k) = (2 : ℝ)⁻¹ ^ (i + k) := by
  dsimp [dyadicScale]
  have hpow (n : ℕ) : (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [inv_pow, zpow_neg, zpow_natCast]
  rw [hpow (j + k), hpow (i + k), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega

private lemma dyadicAffine_preimage (i j : ℕ) :
    dyadicAffine i j ⁻¹' dyadicInterval i = dyadicInterval j := by
  ext x
  have hsub : 1 - dyadicAffine i j x = dyadicScale i j * (1 - x) := by dsimp [dyadicAffine]; ring
  have hs0 := dyadicScale_pos i j
  have hpow0 := dyadicScale_mul_inv_two_pow i j 0; simp only [add_zero] at hpow0
  have hpow1 := dyadicScale_mul_inv_two_pow i j 1
  simp only [Set.mem_preimage, dyadicInterval, Set.mem_Ico]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · linarith [(mul_le_mul_iff_of_pos_left hs0).mp (by linarith :
      dyadicScale i j * (1 - x) ≤ dyadicScale i j * (2 : ℝ)⁻¹ ^ j)]
  · linarith [(mul_lt_mul_iff_of_pos_left hs0).mp (by linarith :
      dyadicScale i j * (2 : ℝ)⁻¹ ^ (j + 1) < dyadicScale i j * (1 - x))]
  · linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - x ≤ (2 : ℝ)⁻¹ ^ j) hs0.le]
  · linarith [mul_lt_mul_of_pos_left (by linarith : (2 : ℝ)⁻¹ ^ (j + 1) < 1 - x) hs0]

private lemma map_dyadicAffine_volume (i j : ℕ) :
    Measure.map (dyadicAffine i j) volume = ENNReal.ofReal (dyadicScale j i) • volume := by
  have hm1 : Measurable (fun u : ℝ ↦ u + (1 - dyadicScale i j)) := by fun_prop
  have hm2 : Measurable (fun x : ℝ ↦ dyadicScale i j * x) := by fun_prop
  change Measure.map ((fun u ↦ u + (1 - dyadicScale i j)) ∘ (fun x ↦ dyadicScale i j * x))
    volume = _
  rw [← Measure.map_map hm1 hm2, Real.map_volume_mul_left (dyadicScale_pos i j).ne',
    Measure.map_smul _ hm1.aemeasurable,
    (measurePreserving_add_right volume (1 - dyadicScale i j)).map_eq,
    ← dyadicScale_symm, abs_of_pos (dyadicScale_pos j i)]

private lemma map_dyadicAffine_restrict (i j : ℕ) :
    Measure.map (dyadicAffine j i) (volume.restrict (dyadicInterval i)) =
      ENNReal.ofReal (dyadicScale i j) • volume.restrict (dyadicInterval j) := by
  nth_rw 1 [(dyadicAffine_preimage j i).symm]
  change Measure.map ⇑(dyadicAffineHomeo j i)
    (volume.restrict (⇑(dyadicAffineHomeo j i) ⁻¹' dyadicInterval j)) = _
  rw [← (dyadicAffineHomeo j i).measurableEmbedding.restrict_map]
  exact (congrArg (·.restrict (dyadicInterval j)) (map_dyadicAffine_volume j i)).trans
    (Measure.restrict_smul _ _ _)

private lemma quasiMeasurePreserving_dyadicAffine (i j : ℕ) :
    QuasiMeasurePreserving (dyadicAffine j i) (volume.restrict (dyadicInterval i))
      (volume.restrict (dyadicInterval j)) :=
  ⟨(dyadicAffineHomeo j i).continuous.measurable.aemeasurable, by
    rw [map_dyadicAffine_restrict]; exact Measure.absolutelyContinuous_of_le_smul le_rfl⟩

private lemma eLpNorm_dyadicAffine_scaled (p : ℝ≥0∞) (i j : ℕ)
    (f : Lp ℂ p (volume.restrict (dyadicInterval j))) :
    eLpNorm (fun y ↦ ((dyadicScale i j ^ (-(1 / p.toReal)) : ℝ) : ℂ) * f (dyadicAffine j i y)) p
        (volume.restrict (dyadicInterval i)) =
      eLpNorm f p (volume.restrict (dyadicInterval j)) := by
  let c : ℝ := dyadicScale i j ^ (-(1 / p.toReal))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (dyadicScale_pos i j) _
  have hcomp : eLpNorm (f ∘ dyadicAffine j i) p (volume.restrict (dyadicInterval i)) =
      ENNReal.ofReal (dyadicScale i j) ^ (1 / p.toReal) *
        eLpNorm f p (volume.restrict (dyadicInterval j)) := by
    change eLpNorm (f ∘ ⇑(dyadicAffineHomeo j i)) p (volume.restrict (dyadicInterval i)) = _
    rw [← (dyadicAffineHomeo j i).measurableEmbedding.eLpNorm_map_measure,
      show ⇑(dyadicAffineHomeo j i) = dyadicAffine j i from rfl, map_dyadicAffine_restrict,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (dyadicScale_pos i j)).ne',
      smul_eq_mul, one_div p, ENNReal.toReal_inv, ← one_div]
  calc eLpNorm (fun y ↦ (c : ℂ) * f (dyadicAffine j i y)) p
        (volume.restrict (dyadicInterval i))
      = ‖(c : ℂ)‖ₑ * eLpNorm (f ∘ dyadicAffine j i) p (volume.restrict (dyadicInterval i)) :=
        eLpNorm_const_smul (c : ℂ) (f ∘ dyadicAffine j i) p _
    _ = (ENNReal.ofReal c * ENNReal.ofReal (dyadicScale i j ^ (1 / p.toReal))) *
          eLpNorm f p (volume.restrict (dyadicInterval j)) := by
        rw [hcomp, ← ofReal_norm, Complex.norm_of_nonneg hc_pos.le,
          mul_assoc, ENNReal.ofReal_rpow_of_pos (dyadicScale_pos i j)]
    _ = eLpNorm f p (volume.restrict (dyadicInterval j)) := by
        rw [← ENNReal.ofReal_mul hc_pos.le, ← Real.rpow_add (dyadicScale_pos i j),
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

private lemma dyadicIntervalScale_memLp (p : ℝ≥0∞) (i j : ℕ)
    (f : Lp ℂ p (volume.restrict (dyadicInterval j))) :
    MemLp (fun y ↦ ((dyadicScale i j ^ (-(1 / p.toReal)) : ℝ) : ℂ) * f (dyadicAffine j i y)) p
      (volume.restrict (dyadicInterval i)) := by
  rw [memLp_iff, eLpNorm_dyadicAffine_scaled p i j f]; exact Lp.eLpNorm_lt_top f

private def dyadicIntervalLinearIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ) :
    Lp ℂ p (volume.restrict (dyadicInterval j)) →ₗᵢ[ℂ]
      Lp ℂ p (volume.restrict (dyadicInterval i)) :=
  let hqmp := quasiMeasurePreserving_dyadicAffine i j
  let S := dyadicIntervalScale_memLp p i j
  { toFun := fun f ↦ (S f).toLp _
    map_add' := fun f g ↦ Lp.ext <| by
      filter_upwards [(S (f + g)).coeFn_toLp, Lp.coeFn_add ((S f).toLp _) ((S g).toLp _),
        (S f).coeFn_toLp, (S g).coeFn_toLp,
        hqmp.ae_eq_comp (Lp.coeFn_add f g)] with y h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Function.comp_apply] at h2 h5 ⊢; rw [h1, h2, h3, h4, h5, mul_add]
    map_smul' := fun k f ↦ Lp.ext <| by
      filter_upwards [(S (k • f)).coeFn_toLp, Lp.coeFn_smul k ((S f).toLp _),
        (S f).coeFn_toLp, hqmp.ae_eq_comp (Lp.coeFn_smul k f)] with y h1 h2 h3 h4
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h2 h4 ⊢
      rw [h1, h2, h3, h4]; ring
    norm_map' := fun f ↦ by
      change ‖(S f).toLp _‖ = ‖f‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (S f).coeFn_toLp,
        eLpNorm_dyadicAffine_scaled p i j f] }

private lemma dyadicIntervalLinearIsometry_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ) :
    (dyadicIntervalLinearIsometry p i j).toLinearMap.comp
      (dyadicIntervalLinearIsometry p j i).toLinearMap = LinearMap.id :=
  LinearMap.ext fun g ↦ Lp.ext <| by
    filter_upwards [(dyadicIntervalScale_memLp p i j _).coeFn_toLp,
      (quasiMeasurePreserving_dyadicAffine i j).ae_eq_comp
        (dyadicIntervalScale_memLp p j i g).coeFn_toLp] with y h1 h2
    have hcoef :
        dyadicScale i j ^ (-(1 / p.toReal)) * dyadicScale j i ^ (-(1 / p.toReal)) = 1 := by
      rw [dyadicScale_symm i j, Real.inv_rpow (dyadicScale_pos i j).le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (dyadicScale_pos i j) _).ne']
    dsimp only [dyadicIntervalLinearIsometry, LinearIsometry.coe_mk,
      LinearIsometry.coe_toLinearMap, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.id_apply, Function.comp_apply] at h1 h2 ⊢
    rw [h1, h2, dyadicAffine_cancel, ← mul_assoc, ← Complex.ofReal_mul, hcoef,
      Complex.ofReal_one, one_mul]

private def dyadicIntervalEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ) :
    Lp ℂ p (volume.restrict (dyadicInterval j)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume.restrict (dyadicInterval i)) :=
  LinearIsometryEquiv.ofLinearIsometry (dyadicIntervalLinearIsometry p i j)
    (dyadicIntervalLinearIsometry p j i).toLinearMap
    (dyadicIntervalLinearIsometry_comp p i j) (dyadicIntervalLinearIsometry_comp p j i)

private lemma not_finiteDimensional_Lp_dyadicInterval0 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ FiniteDimensional ℂ (Lp ℂ p (volume.restrict (dyadicInterval 0))) := by
  let K (k : ℕ) : Set ℝ := Set.Ico ((2 : ℝ)⁻¹ ^ (k + 2)) ((2 : ℝ)⁻¹ ^ (k + 1))
  have hK_sub (k : ℕ) : K k ⊆ dyadicInterval 0 := fun x hx ↦ by
    have hp1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 / 2 := (pow_le_pow_of_le_one (M₀ := ℝ)
      (by positivity) (by norm_num) (by omega : 1 ≤ k + 1)).trans_eq (by norm_num)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
    dsimp [dyadicInterval]; norm_num; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK_vol (k : ℕ) : (volume.restrict (dyadicInterval 0)) (K k) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) - (2 : ℝ)⁻¹ ^ (k + 2)) := by rw [Measure.restrict_apply
        measurableSet_Ico, Set.inter_eq_left.mpr (hK_sub k), Real.volume_Ico]
  have hK_pos (k : ℕ) : (volume.restrict (dyadicInterval 0)) (K k) ≠ 0 := by
    rw [hK_vol]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr <| pow_lt_pow_right_of_lt_one₀
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (by omega : k + 1 < k + 2))).ne'
  have hK_ne_top (k : ℕ) : (volume.restrict (dyadicInterval 0)) (K k) ≠ ⊤ := by
    rw [hK_vol]; exact ENNReal.ofReal_ne_top
  have hK_disj : Pairwise (Disjoint on K) := by
    have hdisj {a b : ℕ} (hab : a < b) : Disjoint (K a) (K b) :=
      have hpow : (2 : ℝ)⁻¹ ^ (b + 1) ≤ (2 : ℝ)⁻¹ ^ (a + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      Set.disjoint_left.mpr fun x hxa hxb ↦ by linarith [hxa.1, hxb.2]
    intro j k hne; rcases lt_or_gt_of_ne hne with h | h; exacts [hdisj h, (hdisj h).symm]
  let v (k : ℕ) : Lp ℂ p (volume.restrict (dyadicInterval 0)) :=
    indicatorConstLp p measurableSet_Ico (hK_ne_top k) (1 : ℂ)
  refine not_finiteDimensional_of_linearIndependent v ?_
  rw [linearIndependent_iff']; intro s g hg j hj
  let P (x : ℝ) : Prop :=
    (∀ k ∈ s, v k x = (K k).indicator (fun _ ↦ (1 : ℂ)) x) ∧ (∑ k ∈ s, g k * v k x) = 0
  have hae : ∀ᵐ x ∂volume.restrict (dyadicInterval 0), P x := by
    have hsm : ∀ k ∈ s, (⇑(g k • v k) : ℝ → ℂ) =ᵐ[volume.restrict (dyadicInterval 0)]
        fun x ↦ g k * v k x := fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (g k) (v k)] with x hx; simpa [smul_eq_mul] using hx
    have hzero : (⇑(∑ k ∈ s, g k • v k) : ℝ → ℂ) =ᵐ[volume.restrict (dyadicInterval 0)] 0 := by
      rw [hg]; exact Lp.coeFn_zero ℂ p (volume.restrict (dyadicInterval 0))
    have hind : ∀ k ∈ s, (v k : ℝ → ℂ) =ᵐ[volume.restrict (dyadicInterval 0)]
        (K k).indicator (fun _ ↦ (1 : ℂ)) := fun k _ ↦ indicatorConstLp_coeFn
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hind, hzero,
      Lp.coeFn_fun_finsetSum s (fun k ↦ g k • v k),
      (ae_ball_iff s.countable_toSet).mpr hsm] with x h1 h2 h3 h4
    exact ⟨h1, by rw [← Finset.sum_congr rfl fun k hk ↦ h4 k hk, ← h3, h2, Pi.zero_apply]⟩
  have hex : ∃ x ∈ K j, P x := by_contra fun hno ↦
    hK_pos j (measure_mono_null (s := K j) (t := {x | ¬ P x})
      (fun x hxj hxP ↦ hno ⟨x, hxj, hxP⟩) (ae_iff.mp hae))
  obtain ⟨x, hxj, h1, heq⟩ := hex
  rw [Finset.sum_eq_single j (fun k hk hkj ↦ by
    rw [h1 k hk, Set.indicator_of_notMem (Set.disjoint_right.mp (hK_disj hkj) hxj), mul_zero])
    (fun hjs ↦ absurd hj hjs), h1 j hj, Set.indicator_of_mem hxj, mul_one] at heq
  exact heq

/-- Proposition for $L^p[0, 1]$: for $1 \le p < \infty$, $L^p([0, 1], \mathbb{C})$ has uniform
multiplicity infinity of infinite index. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_Lp_Icc (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) :
    HasUniformMultiplicityInfinityOfInfiniteIndex
      (MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hinf0 := not_finiteDimensional_Lp_dyadicInterval0 p
  have hinf (i : ℕ) : ¬ FiniteDimensional ℂ (Lp ℂ p (volume.restrict (dyadicInterval i))) :=
    fun _ ↦ hinf0 (dyadicIntervalEquiv p i 0).symm.toLinearEquiv.finiteDimensional
  let T (i j : ℕ) := (dyadicIntervalEquiv p i j).toContinuousLinearEquiv
  have hT : ∃ C : ℝ, ∀ i j : ℕ, ‖(T i j).toContinuousLinearMap‖ ≤ C ∧
      ‖(T i j).symm.toContinuousLinearMap‖ ≤ C :=
    ⟨1, fun i j ↦ ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [T],
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [T]⟩⟩
  have hIcc_Ico : Lp ℂ p (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    TauCeti.castLpₗᵢ (Measure.restrict_congr_set Ico_ae_eq_Icc.symm)
  exact (hasUniformMultiplicityInfinityOfInfiniteIndex_lp hinf T hT hp_top).of_equiv
    ((lpIcoEquivlp p hp_top).symm.trans hIcc_Ico.symm).toContinuousLinearEquiv

-- ## Proposition `S3:cuni`: `C(Circle, ℂ)`

private def c0CircleSubmodule : Submodule ℂ C(Circle, ℂ) where
  carrier := {f | f 1 = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by change f 1 + g 1 = 0; rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by change c * f 1 = 0; rw [hf, mul_zero]

private def c0UnitSubmodule : Submodule ℂ C(Set.Icc (0 : ℝ) 1, ℂ) where
  carrier := {f | f ⟨0, by norm_num⟩ = 0 ∧ f ⟨1, by norm_num⟩ = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {f g} hf hg :=
    ⟨by change f _ + g _ = 0; rw [hf.1, hg.1, add_zero],
     by change f _ + g _ = 0; rw [hf.2, hg.2, add_zero]⟩
  smul_mem' c {f} hf :=
    ⟨by change c * f _ = 0; rw [hf.1, mul_zero], by change c * f _ = 0; rw [hf.2, mul_zero]⟩

private def circleContinuousEquivProd : C(Circle, ℂ) ≃L[ℂ] c0CircleSubmodule × ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := fun f ↦
          (⟨f - ContinuousMap.const Circle (f 1), by
            change (f - ContinuousMap.const Circle (f 1)) 1 = 0; simp⟩, f 1)
        map_add' := fun f g ↦ Prod.ext (Subtype.ext <| by ext z; simp; ring) (by simp)
        map_smul' := fun c f ↦ Prod.ext (Subtype.ext <| by ext z; simp; ring) (by simp) }
      2 fun f ↦ by
        have hc : ‖ContinuousMap.const Circle (f 1)‖ ≤ ‖f 1‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ ↦ le_rfl
        refine max_le ?_ ((f.norm_coe_le_norm 1).trans (by linarith [norm_nonneg f]))
        change ‖f - ContinuousMap.const Circle (f 1)‖ ≤ 2 * ‖f‖
        linarith [norm_sub_le f (ContinuousMap.const Circle (f 1)), f.norm_coe_le_norm 1])
    (LinearMap.mkContinuous
      { toFun := fun p ↦ p.1.1 + ContinuousMap.const Circle p.2
        map_add' := fun p q ↦ by ext z; simp; ring
        map_smul' := fun c p ↦ by ext z; simp }
      2 fun p ↦ by
        have hc : ‖ContinuousMap.const Circle p.2‖ ≤ ‖p.2‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ ↦ le_rfl
        have h1 : ‖p.1.1‖ ≤ ‖p‖ := (Submodule.norm_coe p.1).symm ▸ le_max_left _ _
        have h2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
        change ‖p.1.1 + ContinuousMap.const Circle p.2‖ ≤ 2 * ‖p‖
        linarith [norm_add_le p.1.1 (ContinuousMap.const Circle p.2)])
    (fun f ↦ by ext z; simp)
    (fun p ↦ by
      have hp : p.1.1 1 = 0 := p.1.2
      exact Prod.ext (Subtype.ext <| ContinuousMap.ext fun z ↦ by simp [hp]) (by simp [hp]))

private def circleTime (n : ℕ) : ℝ := 1 - (2 : ℝ)⁻¹ ^ n

private lemma circleTime_zero : circleTime 0 = 0 := by simp [circleTime]

private lemma circleTime_nonneg (n : ℕ) : 0 ≤ circleTime n := by
  dsimp [circleTime]
  linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n)]

private lemma circleTime_lt_one (n : ℕ) : circleTime n < 1 := by
  dsimp [circleTime]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]

private lemma circleTime_succ_sub (n : ℕ) :
    circleTime (n + 1) - circleTime n = (2 : ℝ)⁻¹ ^ (n + 1) := by
  dsimp [circleTime]; rw [pow_succ]; ring

private lemma circleTime_le_succ (n : ℕ) : circleTime n ≤ circleTime (n + 1) := by
  linarith [circleTime_succ_sub n, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) by positivity]

private def circlePt (n : ℕ) : Circle := Circle.exp (2 * Real.pi * circleTime n)

private lemma circlePt_zero : circlePt 0 = 1 := by simp [circlePt, circleTime_zero]

private lemma tendsto_circleTime : Tendsto circleTime atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ n) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

private lemma tendsto_circlePt : Tendsto circlePt atTop (𝓝 1) := by
  have h : ContinuousAt (fun x : ℝ ↦ Circle.exp (2 * Real.pi * x)) 1 := by fun_prop
  have ht := h.tendsto.comp tendsto_circleTime; rw [mul_one, Circle.exp_two_pi] at ht; exact ht

private def arcParam (n : ℕ) (s : ℝ) : ℝ := (1 - s) * circleTime n + s * circleTime (n + 1)

private lemma arcParam_eq (n : ℕ) (s : ℝ) :
    arcParam n s = circleTime n + s * (2 : ℝ)⁻¹ ^ (n + 1) := by
  dsimp [arcParam]; rw [← circleTime_succ_sub n]; ring

private lemma arcParam_mem_Icc (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    arcParam n s ∈ Set.Icc (circleTime n) (circleTime (n + 1)) := by
  rw [arcParam_eq]; have hp : 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  exact ⟨by nlinarith [hs.1], by nlinarith [hs.2, circleTime_succ_sub n]⟩

private lemma arcParam_inv (n : ℕ) (t : ℝ) :
    arcParam n ((t - circleTime n) * (2 : ℝ) ^ (n + 1)) = t := by
  rw [arcParam_eq, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]; ring

private lemma arcParam_left_inv (n : ℕ) (s : ℝ) :
    (arcParam n s - circleTime n) * (2 : ℝ) ^ (n + 1) = s := by
  rw [arcParam_eq, add_sub_cancel_left, mul_assoc, ← mul_pow]; simp

private lemma dyadicInterval_scale_mem_Icc {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (circleTime n) (circleTime (n + 1))) :
    (t - circleTime n) * (2 : ℝ) ^ (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr ht.1) (by positivity),
   (mul_le_mul_of_nonneg_right (by linarith [ht.2, circleTime_succ_sub n] :
     t - circleTime n ≤ (2 : ℝ)⁻¹ ^ (n + 1)) (by positivity)).trans_eq
     (by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow])⟩

private lemma norm_convexComb_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : ℂ) :
    ‖((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b‖ ≤ max ‖a‖ ‖b‖ := by
  have h01 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1 := (norm_add_le (((1 - s : ℝ) : ℂ) * a) ((s : ℂ) * b)).trans_eq (by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg h01, Complex.norm_of_nonneg hs.1])
  nlinarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖, h01, hs.1]

private def bumpPiece (n : ℕ) (g : c0CircleSubmodule) : c0UnitSubmodule :=
  ⟨⟨fun s ↦ g.1 (Circle.exp (2 * Real.pi * arcParam n s.1)) -
      (((1 - s.1 : ℝ) : ℂ) * g.1 (circlePt n) + (s.1 : ℂ) * g.1 (circlePt (n + 1))),
    by dsimp [arcParam]; fun_prop⟩,
   ⟨by simp [arcParam, circlePt], by simp [arcParam, circlePt]⟩⟩

private lemma bumpPiece_apply (n : ℕ) (g : c0CircleSubmodule) (s : Set.Icc (0 : ℝ) 1) :
    (bumpPiece n g).1 s = g.1 (Circle.exp (2 * Real.pi * arcParam n s.1)) -
      (((1 - s.1 : ℝ) : ℂ) * g.1 (circlePt n) + (s.1 : ℂ) * g.1 (circlePt (n + 1))) := by
  dsimp [bumpPiece]

private lemma norm_bumpPiece_le (n : ℕ) (g : c0CircleSubmodule) : ‖bumpPiece n g‖ ≤ 2 * ‖g‖ := by
  rw [← Submodule.norm_coe, ContinuousMap.norm_le _ (by positivity)]
  intro s; rw [bumpPiece_apply, ← Submodule.norm_coe g]
  have h1 := g.1.norm_coe_le_norm (Circle.exp (2 * Real.pi * arcParam n s.1))
  have h2 := (norm_convexComb_le s.2 (g.1 (circlePt n)) (g.1 (circlePt (n + 1)))).trans
    (max_le (g.1.norm_coe_le_norm _) (g.1.norm_coe_le_norm _))
  exact (norm_sub_le _ _).trans (by linarith)

private lemma tendsto_bumpPiece (g : c0CircleSubmodule) :
    Tendsto (fun n : ℕ ↦ ‖bumpPiece n g‖) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]; intro ε hε
  have hcont : ContinuousAt (fun t : ℝ ↦ g.1 (Circle.exp (2 * Real.pi * t))) 1 :=
    (g.1.continuous.comp (Circle.exp.continuous.comp (continuous_const_mul _))).continuousAt
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by positivity)
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_lt : (2 : ℝ)⁻¹ ^ n < δ := by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)] using hN n hn
  have hpt : ∀ {t : ℝ}, circleTime n ≤ t → t ≤ 1 →
      ‖g.1 (Circle.exp (2 * Real.pi * t))‖ < ε / 3 := fun {t} hlo hhi ↦ by
    have hd : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhi)]; dsimp [circleTime] at hlo; linarith
    have hb := hδ_b hd; rw [mul_one, Circle.exp_two_pi, g.2, dist_zero_right] at hb; exact hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← Submodule.norm_coe]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_)
    (show 2 * (ε / 3) < ε by linarith)
  rw [bumpPiece_apply]
  have harc := arcParam_mem_Icc n s.2
  have harc_n := hpt harc.1 (harc.2.trans (circleTime_lt_one (n + 1)).le)
  have hlin := (norm_convexComb_le s.2 (g.1 (circlePt n)) (g.1 (circlePt (n + 1)))).trans_lt
    (max_lt (hpt le_rfl (circleTime_lt_one n).le)
      (hpt (circleTime_le_succ n) (circleTime_lt_one (n + 1)).le))
  exact (norm_sub_le _ _).trans (by linarith)

private def circleKnots (g : c0CircleSubmodule) : C₀(ℕ, ℂ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ g.1 (circlePt (n + 1))) <| by
    rw [Nat.cofinite_eq_atTop, ← g.2]
    exact g.1.continuous.continuousAt.tendsto.comp
      (tendsto_circlePt.comp (tendsto_add_atTop_nat 1))

private lemma circleKnots_apply (g : c0CircleSubmodule) (n : ℕ) :
    circleKnots g n = g.1 (circlePt (n + 1)) := by
  dsimp [circleKnots]; rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

private def c0CircleToProd :
    c0CircleSubmodule →L[ℂ] C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule) × C₀(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (C0DirectSum.mk (fun n ↦ bumpPiece n g) (tendsto_bumpPiece g), circleKnots g)
      map_add' := fun g₁ g₂ ↦ Prod.ext
        (C0DirectSum.ext <| funext fun n ↦ Subtype.ext <| ContinuousMap.ext fun s ↦ by
          change (bumpPiece n (g₁ + g₂)).1 s = (bumpPiece n g₁).1 s + (bumpPiece n g₂).1 s
          simp only [bumpPiece_apply, Submodule.coe_add, ContinuousMap.add_apply]; ring)
        (ZeroAtInftyContinuousMap.ext fun n ↦ by
          change circleKnots (g₁ + g₂) n = circleKnots g₁ n + circleKnots g₂ n
          simp only [circleKnots_apply, Submodule.coe_add, ContinuousMap.add_apply])
      map_smul' := fun c g ↦ Prod.ext
        (C0DirectSum.ext <| funext fun n ↦ Subtype.ext <| ContinuousMap.ext fun s ↦ by
          change (bumpPiece n (c • g)).1 s = c * (bumpPiece n g).1 s
          simp only [bumpPiece_apply, Submodule.coe_smul, ContinuousMap.smul_apply, smul_eq_mul]
          ring)
        (ZeroAtInftyContinuousMap.ext fun n ↦ by
          change circleKnots (c • g) n = c * circleKnots g n
          simp only [circleKnots_apply, Submodule.coe_smul, ContinuousMap.smul_apply,
            smul_eq_mul]) }
    2 fun g ↦ max_le ((C0DirectSum.norm_le_iff (by positivity)).2 fun n ↦ norm_bumpPiece_le n g)
      ((ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun n ↦ by
        change ‖circleKnots g n‖ ≤ 2 * ‖g‖; rw [circleKnots_apply, ← Submodule.norm_coe g]
        exact (g.1.norm_coe_le_norm _).trans (by linarith [norm_nonneg g.1]))

private def knotVal (u : C₀(ℕ, ℂ)) (n : ℕ) : ℂ := Nat.rec 0 (fun m _ ↦ u m) n

private lemma norm_knotVal_le (u : C₀(ℕ, ℂ)) (n : ℕ) : ‖knotVal u n‖ ≤ ‖u‖ := by
  cases n with | zero => simp [knotVal] | succ m => exact u.norm_coe_le_norm m

private def pieceEval (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ))
    (n : ℕ) (t : ℝ) : ℂ :=
  let s := (t - circleTime n) * (2 : ℝ) ^ (n + 1)
  (h n).1 (Set.projIcc 0 1 zero_le_one s) +
    (((1 - s : ℝ) : ℂ) * knotVal u n + (s : ℂ) * knotVal u (n + 1))

private lemma continuous_pieceEval (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule))
    (u : C₀(ℕ, ℂ)) (n : ℕ) : Continuous (pieceEval h u n) := by unfold pieceEval; fun_prop

private lemma pieceEval_left (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ))
    (n : ℕ) : pieceEval h u n (circleTime n) = knotVal u n := by
  dsimp [pieceEval]
  rw [show (circleTime n - circleTime n) * (2 : ℝ) ^ (n + 1) = 0 by ring,
    Set.projIcc_left, (h n).2.1]; simp

private lemma pieceEval_right (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ))
    (n : ℕ) : pieceEval h u n (circleTime (n + 1)) = knotVal u (n + 1) := by
  dsimp [pieceEval]
  rw [show (circleTime (n + 1) - circleTime n) * (2 : ℝ) ^ (n + 1) = 1 by
    rw [circleTime_succ_sub, ← mul_pow]; simp, Set.projIcc_right, (h n).2.2]; simp

private lemma norm_pieceEval_le (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ))
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (circleTime n) (circleTime (n + 1))) :
    ‖pieceEval h u n t‖ ≤ ‖h n‖ + max ‖knotVal u n‖ ‖knotVal u (n + 1)‖ :=
  (norm_add_le _ _).trans <| add_le_add
    (((h n).1.norm_coe_le_norm _).trans_eq (Submodule.norm_coe (h n)))
    (norm_convexComb_le (dyadicInterval_scale_mem_Icc ht) _ _)

private def dyadicIndex (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ℕ :=
  (Set.mem_iUnion.mp (iUnion_dyadicInterval.symm ▸ ht)).choose

private lemma dyadicIndex_spec (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    t ∈ dyadicInterval (dyadicIndex t ht) :=
  (Set.mem_iUnion.mp (iUnion_dyadicInterval.symm ▸ ht)).choose_spec

private lemma dyadicIndex_eq_of_mem {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) {n : ℕ}
    (hn : t ∈ dyadicInterval n) : dyadicIndex t ht = n := by_contra fun hne ↦
  Set.disjoint_left.mp (dyadicInterval_pairwise_disjoint hne) (dyadicIndex_spec t ht) hn

private def glueUnit (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ))
    (t : ℝ) : ℂ :=
  if ht : t ∈ Set.Ico (0 : ℝ) 1 then pieceEval h u (dyadicIndex t ht) t else 0

private lemma glueUnit_of_mem (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ))
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    glueUnit h u t = pieceEval h u (dyadicIndex t ht) t := by dsimp [glueUnit]; split_ifs; rfl

private lemma glueUnit_one (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ)) :
    glueUnit h u 1 = 0 := by simp [glueUnit]

private lemma glueUnit_eq_pieceEval_of_mem_Icc
    (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ)) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (circleTime n) (circleTime (n + 1))) :
    glueUnit h u t = pieceEval h u n t := by
  have ht01 : t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(circleTime_nonneg n).trans ht.1, ht.2.trans_lt (circleTime_lt_one (n + 1))⟩
  rw [glueUnit_of_mem h u ht01]
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [dyadicIndex_eq_of_mem ht01 ⟨ht.1, hlt⟩]
  · have hmem : circleTime (n + 1) ∈ dyadicInterval (n + 1) := by
      dsimp [dyadicInterval, circleTime]; exact ⟨le_rfl,
        sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)) 1⟩
    rw [dyadicIndex_eq_of_mem ht01 hmem, pieceEval_left, pieceEval_right]

private lemma glueUnit_zero (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ)) :
    glueUnit h u 0 = 0 := by
  rw [← circleTime_zero, glueUnit_eq_pieceEval_of_mem_Icc h u ⟨le_rfl, circleTime_le_succ 0⟩,
    pieceEval_left]; rfl

private lemma continuousOn_glueUnit_Icc
    (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule)) (u : C₀(ℕ, ℂ)) :
    ContinuousOn (glueUnit h u) (Set.Icc (0 : ℝ) 1) := by
  have hprefix : ∀ N : ℕ, ContinuousOn (glueUnit h u) (Set.Icc (0 : ℝ) (circleTime N)) := by
    intro N; induction N with
    | zero =>
      rw [circleTime_zero, Set.Icc_self]
      exact continuousOn_singleton (f := glueUnit h u) (a := (0 : ℝ))
    | succ k ih =>
      rw [← Set.Icc_union_Icc_eq_Icc (circleTime_nonneg k) (circleTime_le_succ k)]
      refine ih.union_of_isClosed ((continuous_pieceEval h u k).continuousOn.congr fun t ht ↦
        glueUnit_eq_pieceEval_of_mem_Icc h u ht) isClosed_Icc isClosed_Icc
  intro t ht; rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨N, hN⟩ := (tendsto_circleTime.eventually (eventually_gt_nhds hlt)).exists
    refine (hprefix N t ⟨ht.1, hN.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hN)]
      with s hs1 hs2; exact ⟨hs1.1, hs2.le⟩
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hh : ∀ᶠ n : ℕ in atTop, ‖h n‖ < ε / 3 := by simpa [Nat.cofinite_eq_atTop] using
      (NormedAddGroup.tendsto_nhds_zero.1 h.tendsto_norm_cofinite) (ε / 3) (by positivity)
    have hu : ∀ᶠ n : ℕ in atTop, ‖u n‖ < ε / 3 := by simpa [Nat.cofinite_eq_atTop] using
      (NormedAddGroup.tendsto_nhds_zero.1 u.tendsto_cofinite) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := (hh.and hu).exists_forall_of_atTop
    refine ⟨1 - circleTime (N + 1), sub_pos.mpr (circleTime_lt_one (N + 1)), fun s hs hd ↦ ?_⟩
    rw [glueUnit_one, dist_zero_right]
    have hs_ge : circleTime (N + 1) ≤ s := by
      have := abs_lt.mp (by simpa [Real.dist_eq] using hd); linarith
    rcases lt_or_eq_of_le hs.2 with hslt | rfl
    · have hs01 : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1, hslt⟩
      let n := dyadicIndex s hs01; have hsn := dyadicIndex_spec s hs01
      have hnN : N + 1 ≤ n := by
        by_contra hltN
        have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
          (by omega : n + 1 ≤ N + 1)
        dsimp [dyadicInterval] at hsn; dsimp [circleTime] at hs_ge; linarith [hsn.2]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hsn' : s ∈ dyadicInterval (m + 1) := by
        change s ∈ dyadicInterval n at hsn; rwa [hm] at hsn
      have h1 := norm_pieceEval_le h u ⟨hsn'.1, hsn'.2.le⟩
      have hn_v : max ‖knotVal u (m + 1)‖ ‖knotVal u (m + 1 + 1)‖ < ε / 3 :=
        max_lt (hN m (by omega)).2 (hN (m + 1) (by omega)).2
      rw [glueUnit_of_mem h u hs01]; change ‖pieceEval h u n s‖ < ε; rw [hm]
      exact h1.trans_lt (by linarith [(hN (m + 1) (by omega)).1, hn_v])
    · simpa [glueUnit_one] using hε

private def circleUnitHomeo : AddCircle (1 : ℝ) ≃ₜ Circle :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)

private lemma circleUnitHomeo_coe (t : ℝ) :
    circleUnitHomeo (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  change AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (t : AddCircle (1 : ℝ)) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

private def glueCircleMap (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule))
    (u : C₀(ℕ, ℂ)) : c0CircleSubmodule :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  ⟨⟨AddCircle.liftIco (1 : ℝ) 0 (glueUnit h u) ∘ circleUnitHomeo.symm,
    (AddCircle.liftIco_zero_continuous (by rw [glueUnit_zero, glueUnit_one])
      (continuousOn_glueUnit_Icc h u)).comp circleUnitHomeo.symm.continuous⟩, by
    have he1 : circleUnitHomeo.symm (1 : Circle) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [Homeomorph.symm_apply_eq, circleUnitHomeo_coe, mul_zero, Circle.exp_zero]
    change AddCircle.liftIco (1 : ℝ) 0 (glueUnit h u) (circleUnitHomeo.symm 1) = 0
    rw [he1, AddCircle.liftIco_zero_coe_apply (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico 0 1),
      glueUnit_zero]⟩

private lemma glueCircleMap_exp (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule))
    (u : C₀(ℕ, ℂ)) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (glueCircleMap h u).1 (Circle.exp (2 * Real.pi * t)) = glueUnit h u t := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  change AddCircle.liftIco (1 : ℝ) 0 (glueUnit h u)
    (circleUnitHomeo.symm (Circle.exp (2 * Real.pi * t))) = _
  rw [← circleUnitHomeo_coe t, circleUnitHomeo.symm_apply_apply,
    AddCircle.liftIco_zero_coe_apply ht]

private lemma glueCircleMap_circlePt (h : C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule))
    (u : C₀(ℕ, ℂ)) (k : ℕ) : (glueCircleMap h u).1 (circlePt k) = knotVal u k := by
  rw [circlePt, glueCircleMap_exp h u ⟨circleTime_nonneg k, circleTime_lt_one k⟩,
    glueUnit_eq_pieceEval_of_mem_Icc h u ⟨le_rfl, circleTime_le_succ k⟩, pieceEval_left]

private lemma circle_exists_param (z : Circle) :
    ∃ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∧ Circle.exp (2 * Real.pi * t) = z := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let r := AddCircle.equivIco (1 : ℝ) 0 (circleUnitHomeo.symm z)
  exact ⟨r.1, by simpa using r.2,
    by rw [← circleUnitHomeo_coe, AddCircle.coe_equivIco, circleUnitHomeo.apply_symm_apply]⟩

private def prodToC0Circle :
    (C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule) × C₀(ℕ, ℂ)) →L[ℂ] c0CircleSubmodule :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ glueCircleMap p.1 p.2
      map_add' := fun p q ↦ by
        ext z; obtain ⟨t, ht, rfl⟩ := circle_exists_param z
        change (glueCircleMap (p.1 + q.1) (p.2 + q.2)).1 _ =
          (glueCircleMap p.1 p.2).1 _ + (glueCircleMap q.1 q.2).1 _
        rw [glueCircleMap_exp _ _ ht, glueCircleMap_exp _ _ ht, glueCircleMap_exp _ _ ht,
          glueUnit_of_mem _ _ ht, glueUnit_of_mem _ _ ht, glueUnit_of_mem _ _ ht]
        simp only [pieceEval, C0DirectSum.add_apply, Submodule.coe_add, ContinuousMap.add_apply]
        cases dyadicIndex t ht <;> simp [knotVal] <;> ring
      map_smul' := fun c p ↦ by
        ext z; obtain ⟨t, ht, rfl⟩ := circle_exists_param z
        change (glueCircleMap (c • p.1) (c • p.2)).1 _ = c * (glueCircleMap p.1 p.2).1 _
        rw [glueCircleMap_exp _ _ ht, glueCircleMap_exp _ _ ht,
          glueUnit_of_mem _ _ ht, glueUnit_of_mem _ _ ht]
        simp only [pieceEval, C0DirectSum.smul_apply, Submodule.coe_smul,
          ContinuousMap.smul_apply, smul_eq_mul]
        cases dyadicIndex t ht <;> simp [knotVal] <;> ring }
    2 fun p ↦ by
      rw [← Submodule.norm_coe, ContinuousMap.norm_le _ (by positivity)]
      intro z; obtain ⟨t, ht, rfl⟩ := circle_exists_param z
      change ‖(glueCircleMap p.1 p.2).1 (Circle.exp (2 * Real.pi * t))‖ ≤ 2 * ‖p‖
      rw [glueCircleMap_exp p.1 p.2 ht, glueUnit_of_mem p.1 p.2 ht]
      have htn := dyadicIndex_spec t ht
      have hle := norm_pieceEval_le p.1 p.2 ⟨htn.1, htn.2.le⟩
      have hp1 : ‖p.1 (dyadicIndex t ht)‖ ≤ ‖p‖ :=
        (C0DirectSum.norm_apply_le_norm p.1 _).trans (le_max_left _ _)
      have hp2 : max ‖knotVal p.2 (dyadicIndex t ht)‖ ‖knotVal p.2 (dyadicIndex t ht + 1)‖ ≤
          ‖p‖ := (max_le (norm_knotVal_le _ _) (norm_knotVal_le _ _)).trans (le_max_right _ _)
      linarith

private lemma knotVal_circleKnots (g : c0CircleSubmodule) (k : ℕ) :
    knotVal (circleKnots g) k = g.1 (circlePt k) := by
  cases k with
  | zero => dsimp [knotVal]; rw [circlePt_zero, g.2]
  | succ m => exact circleKnots_apply g m

private def c0CircleEquivProd :
    c0CircleSubmodule ≃L[ℂ] (C0DirectSum ℂ (fun _ : ℕ ↦ c0UnitSubmodule) × C₀(ℕ, ℂ)) :=
  ContinuousLinearEquiv.equivOfInverse c0CircleToProd prodToC0Circle
    (fun g ↦ by
      ext z; obtain ⟨t, ht, rfl⟩ := circle_exists_param z
      change (glueCircleMap (c0CircleToProd g).1 (c0CircleToProd g).2).1
        (Circle.exp (2 * Real.pi * t)) = g.1 (Circle.exp (2 * Real.pi * t))
      rw [glueCircleMap_exp _ _ ht, glueUnit_of_mem _ _ ht]
      let n := dyadicIndex t ht; have htn := dyadicIndex_spec t ht
      have hs := dyadicInterval_scale_mem_Icc ⟨htn.1, htn.2.le⟩
      dsimp only [pieceEval]; rw [Set.projIcc_of_mem zero_le_one hs]
      change (bumpPiece n g).1 ⟨_, hs⟩ + (((1 - _ : ℝ) : ℂ) * knotVal (circleKnots g) n +
        (_ : ℂ) * knotVal (circleKnots g) (n + 1)) = g.1 (Circle.exp (2 * Real.pi * t))
      rw [bumpPiece_apply, arcParam_inv, knotVal_circleKnots, knotVal_circleKnots]; ring)
    (fun p ↦ Prod.ext
      (C0DirectSum.ext <| funext fun n ↦ Subtype.ext <| ContinuousMap.ext fun s ↦ by
        have hm := arcParam_mem_Icc n s.2
        have harc : arcParam n s.1 ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨(circleTime_nonneg n).trans hm.1, hm.2.trans_lt (circleTime_lt_one (n + 1))⟩
        change (bumpPiece n (glueCircleMap p.1 p.2)).1 s = (p.1 n).1 s
        rw [bumpPiece_apply, glueCircleMap_exp p.1 p.2 harc, glueCircleMap_circlePt,
          glueCircleMap_circlePt, glueUnit_eq_pieceEval_of_mem_Icc p.1 p.2 hm]
        dsimp only [pieceEval]; rw [arcParam_left_inv, Set.projIcc_val]; ring)
      (ZeroAtInftyContinuousMap.ext fun n ↦ by
        change circleKnots (glueCircleMap p.1 p.2) n = p.2 n
        rw [circleKnots_apply, glueCircleMap_circlePt]; rfl))

private def tentPt (k : ℕ) : ℝ := 3 * (2 : ℝ)⁻¹ ^ (k + 3)

private lemma tentPt_mem_Icc (k : ℕ) : tentPt k ∈ Set.Icc (0 : ℝ) 1 := by
  have : (2 : ℝ)⁻¹ ^ (k + 3) ≤ 1 / 8 := (pow_le_pow_of_le_one (by positivity) (by norm_num)
    (by omega : 3 ≤ k + 3)).trans_eq (by norm_num)
  dsimp [tentPt]
  exact ⟨by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 3) by positivity], by linarith⟩

private lemma tentVec_eval_far {k : ℕ} {x : ℝ} (hsep : (2 : ℝ)⁻¹ ^ (k + 3) ≤ |x - tentPt k|) :
    ((max (0 : ℝ) (1 - |x - tentPt k| / (2 : ℝ)⁻¹ ^ (k + 3)) : ℝ) : ℂ) = 0 := by
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 3) := by positivity
  rw [max_eq_left (sub_nonpos.mpr ((one_le_div hr).2 hsep)), Complex.ofReal_zero]

private def tentVec (k : ℕ) : c0UnitSubmodule :=
  let r : ℝ := (2 : ℝ)⁻¹ ^ (k + 3)
  have hr : (0 : ℝ) < r := by positivity
  ⟨⟨fun x ↦ ((max (0 : ℝ) (1 - |x.1 - tentPt k| / r) : ℝ) : ℂ), by fun_prop⟩,
   ⟨tentVec_eval_far (by
      dsimp [tentPt, r] at hr ⊢; rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith),
    tentVec_eval_far (by
      have hr_le : r ≤ 1 / 8 := (pow_le_pow_of_le_one (by positivity) (by norm_num)
        (by omega : 3 ≤ k + 3)).trans_eq (by norm_num)
      dsimp [tentPt, r] at hr hr_le ⊢; rw [abs_of_nonneg (by linarith)]; linarith)⟩⟩

private lemma tentVec_apply_ne {j k : ℕ} (hjk : j ≠ k) :
    (tentVec k).1 ⟨tentPt j, tentPt_mem_Icc j⟩ = 0 := by
  refine tentVec_eval_far ?_
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 3) := by positivity
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have h1 := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (by omega : j + 3 ≤ k + 2)
    have h2 : 2 * (2 : ℝ)⁻¹ ^ (k + 3) = (2 : ℝ)⁻¹ ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
    dsimp [tentPt]; rw [abs_of_pos (by linarith)]; linarith
  · have h1 := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (by omega : k + 4 ≤ j + 3)
    have h2 : (2 : ℝ)⁻¹ ^ (k + 4) = 2⁻¹ * (2 : ℝ)⁻¹ ^ (k + 3) := by
      rw [show k + 4 = (k + 3) + 1 by omega, pow_succ]; ring
    dsimp [tentPt]; rw [abs_of_neg (by linarith)]; linarith

private lemma not_finiteDimensional_c0UnitSubmodule : ¬ FiniteDimensional ℂ c0UnitSubmodule := by
  refine not_finiteDimensional_of_linearIndependent tentVec ?_
  rw [linearIndependent_iff']; intro s g hg j hj
  have heval := congrArg (fun f : c0UnitSubmodule ↦ f.1 ⟨tentPt j, tentPt_mem_Icc j⟩) hg
  simp only [Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.coe_sum,
    ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
    ContinuousMap.zero_apply] at heval
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [tentVec_apply_ne hkj.symm, mul_zero])
    (fun hjs ↦ absurd hj hjs)] at heval
  simpa [tentVec] using heval

private def c0ProdComplexEquiv : (C₀(ℕ, ℂ) × ℂ) ≃L[ℂ] C₀(ℕ, ℂ) :=
  ((ContinuousLinearEquiv.prodComm ℂ C₀(ℕ, ℂ) ℂ).trans
    ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr
      (C0DirectSum.equivZeroAtInftyNat ℂ).symm.toContinuousLinearEquiv)).trans
    (((C0DirectSum.pelczynskiHeadSplitEquiv (𝕜 := ℂ) ℂ).symm.toContinuousLinearEquiv).trans
      (C0DirectSum.equivZeroAtInftyNat ℂ).toContinuousLinearEquiv)

/-- Proposition `\ref{S3:cuni}`: $C(\mathbb{T}, \mathbb{C})$ has uniform multiplicity infinity of
infinite index. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_continuousMap_circle :
    HasUniformMultiplicityInfinityOfInfiniteIndex C(Circle, ℂ) :=
  (hasUniformMultiplicityInfinityOfInfiniteIndex_prod
    (hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum_const c0UnitSubmodule
      not_finiteDimensional_c0UnitSubmodule)
    hasUniformMultiplicityInfinityOfInfiniteIndex_c0).of_equiv
    (((ContinuousLinearEquiv.refl ℂ _).prodCongr c0ProdComplexEquiv.symm).trans
      ((ContinuousLinearEquiv.prodAssoc ℂ _ C₀(ℕ, ℂ) ℂ).symm.trans
        ((c0CircleEquivProd.symm.prodCongr (ContinuousLinearEquiv.refl ℂ ℂ)).trans
          circleContinuousEquivProd.symm)))

end Papers.arxiv_2607_01614
