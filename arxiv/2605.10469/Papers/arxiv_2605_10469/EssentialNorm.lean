module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, Adrián Llinares,
   "The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$", arXiv:2605.10469,
   https://arxiv.org/abs/2605.10469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10469.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Fredholm.CalkinAlgebra

import Papers.arxiv_2605_10469.Embeddings
import PaperLib.Analysis.Complex.DiskSpace.QuasiHardy
import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Essential Norm of the Backward Shift on $H^p(\mathbb{D})$

Formalization of Shargorodsky's theorem (Theorem 5.1 of *J. Funct. Anal.* 280 (2021), MR4169308)
showing that the essential norm of the backward shift operator `backwardShiftCLM p` on
`Complex.DiskHardySpace p` ($1 \le p < \infty$) equals its operator norm.

## Main declarations

* `Papers.«arxiv-2605.10469».compPow`: isometric composition operator `f ↦ (z ↦ f (z ^ n))`
  on `DiskHardySpace p` for `1 ≤ p` and `1 ≤ n`, with `compPow_apply_of_mem`,
  `compPow_apply_of_notMem`, `compPow_apply`, `compPow_monomial`, and `norm_compPow`.
* `Papers.«arxiv-2605.10469».tendsto_norm_comp_monomial_zero`: for any compact operator `K` on
  `DiskHardySpace p`, `‖K (monomial p n)‖ → 0` as `n → ∞`.
* `Papers.«arxiv-2605.10469».essentialNorm_backwardShiftCLM`: Shargorodsky's equality
  `(backwardShiftCLM p).essentialNorm = ‖backwardShiftCLM p‖` for all `1 ≤ p`.

## Source correspondence

* §4 (p. 7, `Arxiv_NormBH4.tex:322`): `essentialNorm_backwardShiftCLM`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2605_10469

private lemma hp_pos {p : ℝ} [Fact (1 ≤ p)] : (0 : ℝ) < p :=
  lt_of_lt_of_le zero_lt_one Fact.out

private lemma continuous_finset_sum' {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_finset_sum_of_mem_span_monomial {p : ℝ} [Fact (1 ≤ p)]
    {P : DiskHardySpace p} (hP : P ∈ Submodule.span ℂ (Set.range (DiskHardySpace.monomial p))) :
    ∃ (s : Finset ℕ) (c : ℕ → ℂ), P = ∑ k ∈ s, c k • DiskHardySpace.monomial p k := by
  classical
  induction hP using Submodule.span_induction with
  | mem _ hx => obtain ⟨k, rfl⟩ := hx; exact ⟨{k}, fun _ ↦ 1, by simp⟩
  | zero => exact ⟨∅, fun _ ↦ 0, by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨sx, cx, rfl⟩ := ihx; obtain ⟨sy, cy, rfl⟩ := ihy
    refine ⟨sx ∪ sy, fun k ↦ (if k ∈ sx then cx k else 0) + (if k ∈ sy then cy k else 0), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]; refine congrArg₂ (· + ·) ?_ ?_ <;>
      [rw [← Finset.sum_subset Finset.subset_union_left (fun k _ hk ↦ by simp [hk])];
       rw [← Finset.sum_subset Finset.subset_union_right (fun k _ hk ↦ by simp [hk])]] <;>
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  | smul a _ _ ihx =>
    obtain ⟨sx, cx, rfl⟩ := ihx; exact ⟨sx, fun k ↦ a * cx k, by simp [Finset.smul_sum, smul_smul]⟩

/-! ### Power Composition Operator `f ↦ f (z ^ n)` -/

section CompPow

private lemma pow_mem_ball_zero_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ^ n ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (Nat.ne_of_gt hn)

private lemma not_pow_mem_ball_zero_one {n : ℕ} {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    z ^ n ∉ ball (0 : ℂ) 1 := fun hmem ↦ hz <| by
  rw [mem_ball_zero_iff, norm_pow] at hmem; rw [mem_ball_zero_iff]
  by_contra! hge; linarith [one_le_pow₀ hge (n := n)]

private lemma exp_I_mul_periodic (r q : ℝ) (f : ℂ → ℂ) : Function.Periodic
    (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q) (2 * Real.pi) :=
  fun θ ↦ by
    dsimp only; rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) +
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I,
      mul_one]

private lemma radialMean_comp_pow (q : ℝ) (f : ℂ → ℂ) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    DiskHardySpace.radialMean q (fun z ↦ f (z ^ n)) r = DiskHardySpace.radialMean q f (r ^ n) := by
  rw [DiskHardySpace.radialMean_eq_intervalIntegral, DiskHardySpace.radialMean_eq_intervalIntegral]
  congr 1
  let g : ℝ → ℝ := fun θ ↦ ‖f (((r ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hrew : ∀ θ : ℝ,
      ‖f (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n)‖ ^ q = g ((n : ℝ) * θ) := fun θ ↦ by
    dsimp [g]; rw [show ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n =
        ((r ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) by
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring]
  simp_rw [hrew]
  by_cases hgi : IntervalIntegrable g volume 0 (2 * Real.pi)
  · have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 2 * Real.pi) hn_ne
    have hadd := (exp_I_mul_periodic (r ^ n) q f).intervalIntegral_add_zsmul_eq (n : ℤ) 0
      ((exp_I_mul_periodic (r ^ n) q f).intervalIntegrable₀ Real.two_pi_pos.ne' hgi)
    simp_rw [zero_add, zsmul_eq_mul, Int.cast_natCast] at hadd
    rw [mul_zero] at hcomp; rw [hcomp, hadd, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_ne,
      one_mul]
  · have hnot : ¬ IntervalIntegrable (fun θ ↦ g ((n : ℝ) * θ)) volume 0 (2 * Real.pi) := fun hc ↦ by
      have hiff := (IntervalIntegrable.comp_mul_left_iff (f := g)
        (a := (0 : ℝ)) (b := (n : ℝ) * (2 * Real.pi)) (c := (n : ℝ)) hn_ne).mp
        (by simpa [zero_div, mul_div_cancel_left₀ _ hn_ne] using hc)
      refine hgi (hiff.mono_set ?_)
      rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc_right
        (le_mul_of_one_le_left Real.two_pi_pos.le (by exact_mod_cast hn))
    rw [intervalIntegral.integral_undef hnot, intervalIntegral.integral_undef hgi]

private lemma satisfiesHardyBound_comp_pow {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {n : ℕ} (hn : 1 ≤ n) : DiskHardySpace.SatisfiesHardyBound p (fun z ↦ f (z ^ n)) := by
  refine (DiskHardySpace.satisfiesHardyBound_iff p _).mpr ⟨‖f‖ ^ p, fun r hr ↦ ?_⟩
  rw [radialMean_comp_pow p f r hn]; exact DiskHardySpace.radialMean_le_norm_rpow f
    ⟨pow_nonneg hr.1 n, pow_lt_one₀ hr.1 hr.2 (Nat.ne_of_gt hn)⟩

private noncomputable def compPowFn {p : ℝ} [Fact (1 ≤ p)] (n : ℕ) (hn : 1 ≤ n)
    (f : DiskHardySpace p) : DiskHardySpace p :=
  DiskHardySpace.mkOfDifferentiableOn (fun z : ℂ ↦ f (z ^ n))
    (f.differentiableOn.comp (differentiable_id.pow n).differentiableOn
      fun _ hz ↦ pow_mem_ball_zero_one hn hz) (satisfiesHardyBound_comp_pow f hn)

/-- Power composition operator `f ↦ (z ↦ f (z ^ n))` on `DiskHardySpace p` for `1 ≤ p` and
`1 ≤ n`. -/
noncomputable def compPow (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (hn : 1 ≤ n) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := compPowFn n hn
      map_add' := fun _ _ ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp [compPowFn, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
      map_smul' := fun _ _ ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp [compPowFn, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz] }
    1 fun f ↦ by
      rw [one_mul]; refine DiskHardySpace.norm_le_of_forall_radialMean_le _ (norm_nonneg f)
        fun r hr ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcongr : DiskHardySpace.radialMean p (compPowFn n hn f) r =
          DiskHardySpace.radialMean p (fun z : ℂ ↦ f (z ^ n)) r := by
        simp only [DiskHardySpace.radialMean_def]
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]; exact hr.2
        dsimp only; rw [compPowFn, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hm]
      rw [hcongr, radialMean_comp_pow p f r hn]; exact DiskHardySpace.radialMean_le_norm_rpow f
        ⟨pow_nonneg hr.1 n, pow_lt_one₀ hr.1 hr.2 (Nat.ne_of_gt hn)⟩

/-- On the open unit disk, `compPow p n hn f z = f (z ^ n)`. -/
@[simp]
theorem compPow_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (hn : 1 ≤ n)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : compPow p n hn f z = f (z ^ n) :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside the open unit disk, `compPow p n hn f` vanishes. -/
@[simp]
theorem compPow_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (hn : 1 ≤ n)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : compPow p n hn f z = 0 :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Global evaluation identity `(compPow p n hn f) z = f (z ^ n)`. -/
theorem compPow_apply (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (hn : 1 ≤ n)
    (f : DiskHardySpace p) (z : ℂ) : compPow p n hn f z = f (z ^ n) := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact compPow_apply_of_mem p n hn f hz
  · rw [compPow_apply_of_notMem p n hn f hz, f.eq_zero_of_notMem (not_pow_mem_ball_zero_one hz)]

/-- `compPow p n hn` maps `monomial p m` to `monomial p (m * n)`. -/
@[simp]
theorem compPow_monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    compPow p n hn (DiskHardySpace.monomial p m) = DiskHardySpace.monomial p (m * n) := by
  ext z hz; rw [compPow_apply_of_mem p n hn _ hz,
    DiskHardySpace.monomial_apply_of_mem m (pow_mem_ball_zero_one hn hz),
    DiskHardySpace.monomial_apply_of_mem (m * n) hz, ← pow_mul, mul_comm]

/-- `compPow p n hn` is a linear isometry on `DiskHardySpace p`. -/
@[simp]
theorem norm_compPow (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (hn : 1 ≤ n) (f : DiskHardySpace p) :
    ‖compPow p n hn f‖ = ‖f‖ := by
  refine le_antisymm (((compPow p n hn).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg f)).trans_eq (one_mul _))) ?_
  refine DiskHardySpace.norm_le_of_forall_radialMean_le f (norm_nonneg _) fun s hs ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t : ℝ := s ^ (1 / (n : ℝ))
  have ht1 : t < 1 := by
    dsimp [t]; have h := Real.rpow_lt_rpow hs.1 hs.2 (one_div_pos.mpr hn_pos)
    rwa [Real.one_rpow] at h
  have htn : t ^ n = s := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one]
  have hcongr : DiskHardySpace.radialMean p (compPow p n hn f) t =
      DiskHardySpace.radialMean p (fun z ↦ f (z ^ n)) t := by
    simp only [DiskHardySpace.radialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by dsimp only; rw [compPow_apply])
  rw [← htn, ← radialMean_comp_pow p f t hn, ← hcongr]
  exact DiskHardySpace.radialMean_le_norm_rpow (compPow p n hn f) ⟨Real.rpow_nonneg hs.1 _, ht1⟩

end CompPow

/-! ### Weak Nullity of Monomials Against Compact Operators -/

section WeakNullity

private lemma lt_sum_mul_of_lt {q : ℕ} {a : ℕ → ℕ} (ha : ∀ j, q * a j < a (j + 1))
    (ha_mono : Monotone a) {c₁ c₂ : ℕ → ℕ} (m : ℕ) (hc1 : ∑ j ∈ Finset.range (m + 1), c₁ j ≤ q)
    (heq : ∑ j ∈ Finset.range (m + 1), c₁ j = ∑ j ∈ Finset.range (m + 1), c₂ j)
    (hlt : c₁ m < c₂ m) :
    ∑ j ∈ Finset.range (m + 1), c₁ j * a j < ∑ j ∈ Finset.range (m + 1), c₂ j * a j := by
  rcases m with _ | m'
  · rw [Finset.sum_range_one, Finset.sum_range_one] at heq; omega
  · have hsum_lt : ∑ j ∈ Finset.range (m' + 1), c₁ j * a j < a (m' + 1) := by
      have h1 : ∑ j ∈ Finset.range (m' + 1), c₁ j * a j ≤
          (∑ j ∈ Finset.range (m' + 1), c₁ j) * a m' := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦
          Nat.mul_le_mul_left _ (ha_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      exact h1.trans_lt ((Nat.mul_le_mul_right (a m') ((Finset.sum_le_sum_of_subset
        (Finset.range_mono (Nat.le_succ (m' + 1)))).trans hc1)).trans_lt (ha m'))
    have hrhs_ge : (c₁ (m' + 1) + 1) * a (m' + 1) ≤ ∑ j ∈ Finset.range (m' + 2), c₂ j * a j := by
      rw [Finset.sum_range_succ]; exact (Nat.mul_le_mul_right (a (m' + 1)) hlt).trans
        (Nat.le_add_left _ _)
    rw [Finset.sum_range_succ (fun j ↦ c₁ j * a j) (m' + 1)]
    exact (Nat.add_lt_add_right hsum_lt _).trans_le ((by ring :
      a (m' + 1) + c₁ (m' + 1) * a (m' + 1) = (c₁ (m' + 1) + 1) * a (m' + 1)) ▸ hrhs_ge)

private lemma eq_of_sum_mul_eq {q : ℕ} (hq : 1 ≤ q) {a : ℕ → ℕ}
    (ha : ∀ j, q * a j < a (j + 1)) : ∀ N : ℕ, ∀ c₁ c₂ : ℕ → ℕ,
      ∑ j ∈ Finset.range N, c₁ j = ∑ j ∈ Finset.range N, c₂ j →
      ∑ j ∈ Finset.range N, c₁ j ≤ q → ∑ j ∈ Finset.range N, c₂ j ≤ q →
      ∑ j ∈ Finset.range N, c₁ j * a j = ∑ j ∈ Finset.range N, c₂ j * a j →
      ∀ j < N, c₁ j = c₂ j := by
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun j ↦
    (Nat.le_mul_of_pos_left (a j) hq).trans (ha j).le
  intro N; induction N with
  | zero => intro _ _ _ _ _ _ j hj; omega
  | succ m ih =>
    intro c₁ c₂ hcnt hc1 hc2 hsum j hj
    have hcm : c₁ m = c₂ m := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (lt_sum_mul_of_lt ha ha_mono m hc1 hcnt hlt).ne hsum
      · exact (lt_sum_mul_of_lt ha ha_mono m hc2 hcnt.symm hlt).ne hsum.symm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · refine ih c₁ c₂ ?_
        ((Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ m))).trans hc1)
        ((Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ m))).trans hc2) ?_ j hj'
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcm] at hcnt; omega
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcm] at hsum; omega
    · exact hcm

private lemma card_filter_sum_eq_le_factorial {q M : ℕ} (hq : 1 ≤ q) {a : ℕ → ℕ}
    (ha : ∀ j, q * a j < a (j + 1)) (k : ℕ) :
    (Finset.univ.filter (fun σ : Fin q → Fin M ↦ ∑ i : Fin q, a (σ i) = k)).card ≤
      Nat.factorial q := by
  classical
  set S := Finset.univ.filter (fun σ : Fin q → Fin M ↦ ∑ i : Fin q, a (σ i) = k)
  rcases S.eq_empty_or_nonempty with hS | ⟨σ₀, hσ₀⟩
  · rw [hS, Finset.card_empty]; exact Nat.zero_le _
  · let mult : (Fin q → Fin M) → ℕ → ℕ := fun σ j ↦
      (Finset.univ.filter (fun i : Fin q ↦ (σ i : ℕ) = j)).card
    have hmult_sum : ∀ σ : Fin q → Fin M, ∑ j ∈ Finset.range M, mult σ j = q := fun σ ↦ by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [show ∀ j : Fin M, mult σ j = (Finset.univ.filter (fun i : Fin q ↦ σ i = j)).card
        from fun j ↦ by simp [mult, Fin.ext_iff]]
      rw [← Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _]; simp
    have hmult_val : ∀ σ : Fin q → Fin M,
        ∑ j ∈ Finset.range M, mult σ j * a j = ∑ i : Fin q, a (σ i) := fun σ ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ mult σ j * a j),
        show ∑ j : Fin M, mult σ j * a j = ∑ j : Fin M, ∑ _i ∈ Finset.univ.filter
          (fun i : Fin q ↦ σ i = j), a j from Finset.sum_congr rfl fun j _ ↦ by
          simp [mult, Fin.ext_iff, Finset.sum_const, smul_eq_mul],
        ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := σ)
          (f := fun i : Fin q ↦ a (σ i)) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
    have hfib_eq : ∀ σ ∈ S, ∀ j : Fin M,
        Fintype.card {i : Fin q // σ i = j} = Fintype.card {i : Fin q // σ₀ i = j} :=
      fun σ hσ j ↦ by
        simpa only [mult, Fin.ext_iff, Fintype.card_subtype] using eq_of_sum_mul_eq hq ha M
          (mult σ) (mult σ₀) ((hmult_sum σ).trans (hmult_sum σ₀).symm) (hmult_sum σ).le
          (hmult_sum σ₀).le (((hmult_val σ).trans ((Finset.mem_filter.mp hσ).2.trans
            (Finset.mem_filter.mp hσ₀).2.symm)).trans (hmult_val σ₀).symm) j j.isLt
    have hsub : S ⊆ Finset.univ.image (fun (perm : Equiv.Perm (Fin q)) i ↦ σ₀ (perm i)) := by
      intro σ hσ; rw [Finset.mem_image]
      let e := fun j ↦ Fintype.equivOfCardEq (hfib_eq σ hσ j)
      let perm : Equiv.Perm (Fin q) := (Equiv.sigmaFiberEquiv σ).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv σ₀))
      refine ⟨perm, Finset.mem_univ perm, funext fun i ↦ ?_⟩
      dsimp only [perm, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
      simpa [Equiv.sigmaFiberEquiv] using (e (σ i) ⟨i, rfl⟩).2
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]))

private lemma boundaryLp_monomial_ae_eq (p : ℝ) [Fact (1 ≤ p)] (m : ℕ) :
    (DiskHardySpace.boundaryLp p (DiskHardySpace.monomial p m) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun θ ↦ circleChar θ ^ m := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp p (DiskHardySpace.monomial p m)]
    with θ hθ
  rw [← hθ, DiskHardySpace.radialLimit_eq_of_tendsto (L := circleChar θ ^ m)]
  have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ m * circleChar θ ^ m) (𝓝[<] (1 : ℝ))
      (𝓝 (circleChar θ ^ m)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (r : ℂ) ^ m * circleChar θ ^ m) 1 :=
      ((Complex.continuous_ofReal.pow m).mul_const (circleChar θ ^ m)).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]; exact hr.2
  rw [DiskHardySpace.monomial_apply_of_mem m hm, mul_pow]

private lemma coeFn_boundaryLp_sum {p : ℝ} [Fact (1 ≤ p)] {ι : Type*} (s : Finset ι)
    (g : ι → DiskHardySpace p) :
    (DiskHardySpace.boundaryLp p (∑ i ∈ s, g i) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ ∑ i ∈ s, (DiskHardySpace.boundaryLp p (g i) : AddCircle (1 : ℝ) → ℂ) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero (ℂ) (ENNReal.ofReal p) unitCircleMeasure] with θ hθ
    rw [hθ, Finset.sum_empty, Pi.zero_apply]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, map_add]; filter_upwards [Lp.coeFn_add
      (DiskHardySpace.boundaryLp p (g a)) (DiskHardySpace.boundaryLp p (∑ i ∈ s, g i)), ih]
      with θ hadd hrest; rw [hadd, Pi.add_apply, hrest, Finset.sum_insert has]

private lemma coeFn_boundaryLp_smul {p : ℝ} [Fact (1 ≤ p)] (c : ℂ) (g : DiskHardySpace p) :
    (DiskHardySpace.boundaryLp p (c • g) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ c * (DiskHardySpace.boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ := by
  rw [map_smul]; filter_upwards [Lp.coeFn_smul c (DiskHardySpace.boundaryLp p g)] with θ hθ
  simpa [smul_eq_mul] using hθ

private lemma boundaryLp_smul_monomial_ae_eq (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (m : ℕ) :
    (DiskHardySpace.boundaryLp p (c • DiskHardySpace.monomial p m) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun θ ↦ c * circleChar θ ^ m := by
  filter_upwards [coeFn_boundaryLp_smul c (DiskHardySpace.monomial p m),
    boundaryLp_monomial_ae_eq p m] with θ hs hm; rw [hs, hm]

private lemma norm_sum_monomial_le_of_lacunary {p : ℝ} [Fact (1 ≤ p)] {q M : ℕ}
    (hq : 1 ≤ q) (hpq : p ≤ 2 * (q : ℝ)) (_hM : 1 ≤ M) {a : ℕ → ℕ}
    (ha : ∀ j, q * a j < a (j + 1)) :
    ‖∑ j : Fin M, DiskHardySpace.monomial p (a j)‖ ≤
      (Nat.factorial q : ℝ) ^ (1 / (2 * (q : ℝ))) * Real.sqrt M := by
  set P : DiskHardySpace p := ∑ j : Fin M, DiskHardySpace.monomial p (a j)
  set Q₂ : DiskHardySpace 2 := ∑ σ : Fin q → Fin M, DiskHardySpace.monomial 2 (∑ i : Fin q, a (σ i))
  let cnt : ℕ → ℕ := fun n ↦
    (Finset.univ.filter (fun σ : Fin q → Fin M ↦ ∑ i : Fin q, a (σ i) = n)).card
  set S : Finset ℕ := (Finset.univ : Finset (Fin q → Fin M)).image (fun σ ↦ ∑ i : Fin q, a (σ i))
  have hQ₂_coeff : ∀ n : ℕ, DiskHardySpace.taylorCoeffCLM 2 n Q₂ = (cnt n : ℂ) := fun n ↦ by
    dsimp [Q₂, cnt]; rw [map_sum]
    simp only [DiskHardySpace.taylorCoeffCLM_monomial, Finset.sum_boole, eq_comm]
  have hQ₂_norm_sq : ‖Q₂‖ ^ 2 ≤ (Nat.factorial q : ℝ) * (M : ℝ) ^ q := by
    have hparseval := DiskHardySpace.parseval_diskHardySpace_two Q₂
    have hterm : ∀ n : ℕ, ‖DiskHardySpace.taylorCoeffCLM 2 n Q₂‖ ^ 2 = (cnt n : ℝ) ^ 2 :=
      fun n ↦ by rw [hQ₂_coeff n, Complex.norm_natCast]
    simp_rw [hterm] at hparseval
    have hsum_eq : ‖Q₂‖ ^ 2 = ∑ n ∈ S, (cnt n : ℝ) ^ 2 :=
      ((hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [show cnt n = 0 from Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun σ _ hσ ↦ hn (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)),
          Nat.cast_zero, sq, mul_zero]).unique hparseval).symm
    have hsum_cnt : ∑ n ∈ S, cnt n = M ^ q := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun σ : Fin q → Fin M ↦ ∑ i, a (σ i))
        (s := Finset.univ) (t := S) fun σ _ ↦ Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩
      rw [← hfib, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hsum_eq]; simp_rw [sq]; refine (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α := ℝ)).mpr (card_filter_sum_eq_le_factorial hq ha n))
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [← Finset.mul_sum]; exact_mod_cast congrArg (Nat.factorial q * ·) hsum_cnt
  let fM : AddCircle (1 : ℝ) → ℂ := fun θ ↦ ∑ j : Fin M, circleChar θ ^ a j
  have hfM_cont : Continuous fM := continuous_finset_sum' (Finset.univ : Finset (Fin M))
    (fun (j : Fin M) θ ↦ circleChar θ ^ a j) fun j _ ↦ continuous_circleChar.pow (a j)
  have hfM_ae : (DiskHardySpace.boundaryLp p P : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fM := by
    filter_upwards [coeFn_boundaryLp_sum Finset.univ
        (fun j : Fin M ↦ DiskHardySpace.monomial p (a j)),
      ae_all_iff.mpr fun j : Fin M ↦ boundaryLp_monomial_ae_eq p (a j)] with θ hsum hj
    rw [hsum]; exact Finset.sum_congr rfl fun j _ ↦ hj j
  have hfM_pow_ae : (DiskHardySpace.boundaryLp 2 Q₂ : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun θ ↦ fM θ ^ q := by
    filter_upwards [coeFn_boundaryLp_sum Finset.univ (fun σ : Fin q → Fin M ↦
        DiskHardySpace.monomial 2 (∑ i : Fin q, a (σ i))),
      ae_all_iff.mpr fun σ : Fin q → Fin M ↦ boundaryLp_monomial_ae_eq 2 (∑ i : Fin q, a (σ i))]
      with θ hsum hσ
    rw [hsum]; exact (Finset.sum_congr rfl fun σ _ ↦
      (hσ σ).trans (Finset.prod_pow_eq_pow_sum _ _ _).symm).trans
      (Fintype.sum_pow (fun j : Fin M ↦ circleChar θ ^ a j) q).symm
  set α : ℝ := 2 * (q : ℝ)
  have hα_pos : 0 < α := by positivity
  have hfM_mem : MemLp fM (ENNReal.ofReal α) unitCircleMeasure := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hfM_cont.continuousOn
    exact MemLp.of_bound hfM_cont.aestronglyMeasurable C
      (Eventually.of_forall fun θ ↦ hC θ (mem_univ _))
  have hP_le_eLp : ‖P‖ ≤ (eLpNorm fM (ENNReal.ofReal α) unitCircleMeasure).toReal := by
    rw [← (DiskHardySpace.boundaryLp p).norm_map P, Lp.norm_def, eLpNorm_congr_ae hfM_ae]
    exact ENNReal.toReal_mono hfM_mem.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))
  have heLp_eq : (eLpNorm fM (ENNReal.ofReal α) unitCircleMeasure).toReal ^ α = ‖Q₂‖ ^ 2 := by
    have h2_ne : ENNReal.ofReal (2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pos).ne'
    have hfq_aesm : AEStronglyMeasurable (fun θ ↦ fM θ ^ q) unitCircleMeasure :=
      (hfM_cont.pow q : Continuous (fun θ ↦ fM θ ^ q)).aestronglyMeasurable
    have hL : eLpNorm fM (ENNReal.ofReal α) unitCircleMeasure ^ α =
        ∫⁻ θ, ‖fM θ‖ₑ ^ α ∂unitCircleMeasure := by
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hα_pos).ne' ENNReal.ofReal_ne_top
          hfM_cont.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hα_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hα_pos.ne', ENNReal.rpow_one]
    have hR : eLpNorm (fun θ ↦ fM θ ^ q) (ENNReal.ofReal 2) unitCircleMeasure ^ (2 : ℝ) =
        ∫⁻ θ, ‖fM θ ^ q‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure := by
      rw [eLpNorm_eq_eLpNorm' h2_ne ENNReal.ofReal_ne_top hfq_aesm, eLpNorm',
        ENNReal.toReal_ofReal zero_le_two, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
        ENNReal.rpow_one]
    have hlint : ∫⁻ θ, ‖fM θ‖ₑ ^ α ∂unitCircleMeasure =
        ∫⁻ θ, ‖fM θ ^ q‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure := lintegral_congr fun θ ↦ by
      rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (q : ℝ) 2]
    have hQ₂_eLp : (eLpNorm (fun θ ↦ fM θ ^ q) (ENNReal.ofReal 2) unitCircleMeasure).toReal =
        ‖Q₂‖ := by
      rw [← (DiskHardySpace.boundaryLp 2).norm_map Q₂, Lp.norm_def, eLpNorm_congr_ae hfM_pow_ae]
    rw [ENNReal.toReal_rpow, hL, hlint, ← hR, ← ENNReal.toReal_rpow, hQ₂_eLp, Real.rpow_two]
  have hP_rpow : ‖P‖ ^ α ≤ (Nat.factorial q : ℝ) * (M : ℝ) ^ q :=
    (Real.rpow_le_rpow (norm_nonneg P) hP_le_eLp hα_pos.le).trans (heLp_eq.trans_le hQ₂_norm_sq)
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  calc ‖P‖ = (‖P‖ ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul (norm_nonneg P), mul_one_div_cancel hα_pos.ne', Real.rpow_one]
    _ ≤ ((Nat.factorial q : ℝ) * (M : ℝ) ^ (q : ℝ)) ^ (1 / α) := by
        simpa [Real.rpow_natCast] using
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg P) α) hP_rpow (by positivity)
    _ = (Nat.factorial q : ℝ) ^ (1 / (2 * (q : ℝ))) * Real.sqrt M := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_nn,
          show (q : ℝ) * (1 / α) = 1 / 2 by dsimp [α]; field_simp, Real.sqrt_eq_rpow]

/-- Any compact operator on `DiskHardySpace p` (`1 ≤ p`) sends `monomial p n` to `0` in norm
as `n → ∞`. -/
theorem tendsto_norm_comp_monomial_zero {p : ℝ} [Fact (1 ≤ p)]
    (K : DiskHardySpace p →L[ℂ] DiskHardySpace p) (hK : IsCompactOperator K) :
    Tendsto (fun n : ℕ ↦ ‖K (DiskHardySpace.monomial p n)‖) atTop (𝓝 0) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hδ⟩ := hnot
  choose nxt hnxt_ge hnxt_norm using hδ
  let m : ℕ → ℕ := Nat.rec (nxt 0) (fun _ prev ↦ nxt (prev + 1))
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hnxt_ge (m k + 1))
  have hm_norm : ∀ k : ℕ, δ ≤ ‖K (DiskHardySpace.monomial p (m k))‖ := fun k ↦ by
    cases k <;> simpa [m, dist_zero_right] using hnxt_norm _
  obtain ⟨y, ψ, hψ_strict, hψ_lim⟩ :=
    hK.exists_subseq_tendsto (u := fun k ↦ DiskHardySpace.monomial p (m k)) (R := 1)
      fun k ↦ (DiskHardySpace.norm_monomial p (m k)).le
  have hy_norm : δ ≤ ‖y‖ := ge_of_tendsto ((continuous_norm.tendsto y).comp hψ_lim)
    (Eventually.of_forall fun k ↦ hm_norm (ψ k))
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt p; let q : ℕ := max q₀ 1
  have hq : 1 ≤ q := le_max_right q₀ 1
  have hpq : p ≤ 2 * (q : ℝ) := by
    have : (q₀ : ℝ) ≤ q := by exact_mod_cast le_max_left q₀ 1
    linarith [hq₀.le]
  let s : ℕ → ℕ := fun k ↦ m (ψ k)
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ max (prev + 1) (q * s prev + 1))
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (le_max_left _ _)
  let d : ℕ → ℕ := fun j ↦ s (idx j)
  have hd_lac : ∀ j : ℕ, q * d j < d (j + 1) := fun j ↦ by
    have h1 : q * s (idx j) + 1 ≤ idx (j + 1) := le_max_right _ _
    have h2 : idx (j + 1) ≤ s (idx (j + 1)) := (hm_strict.comp hψ_strict).id_le (idx (j + 1))
    dsimp [d]; omega
  obtain ⟨ℓ, _, hℓy⟩ := exists_dual_vector ℂ y (lt_of_lt_of_le hδ_pos hy_norm).ne'
  have hre_lim : Tendsto (fun j ↦ (ℓ (K (DiskHardySpace.monomial p (d j)))).re) atTop (𝓝 ‖y‖) := by
    simpa [Function.comp_def, hℓy] using (Complex.continuous_re.comp ℓ.continuous).tendsto y |>.comp
      (hψ_lim.comp hidx_strict.tendsto_atTop)
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hre_lim).1 (δ / 2) (by linarith))
  let a : ℕ → ℕ := fun j ↦ d (J₀ + j)
  have ha_lac : ∀ j : ℕ, q * a j < a (j + 1) := fun j ↦ by
    dsimp [a]; rw [← add_assoc]; exact hd_lac (J₀ + j)
  have h_lower : ∀ M : ℕ, 1 ≤ M →
      δ / 2 ≤ ‖ℓ.comp K‖ * ‖((M : ℂ)⁻¹) • ∑ j : Fin M, DiskHardySpace.monomial p (a j)‖ := by
    intro M hM; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    set avg : DiskHardySpace p := ((M : ℂ)⁻¹) • ∑ j : Fin M, DiskHardySpace.monomial p (a j)
    have hre : ((ℓ.comp K) avg).re =
        (M : ℝ)⁻¹ * ∑ j : Fin M, (ℓ (K (DiskHardySpace.monomial p (a j)))).re := by
      have hsum_re : ∀ (u : Finset (Fin M)) (g : Fin M → ℂ),
          (∑ j ∈ u, g j).re = ∑ j ∈ u, (g j).re := fun u g ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | @insert x s hxs ih =>
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Complex.add_re, ih]
      rw [show (ℓ.comp K) avg = (((M : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin M, ℓ (K (DiskHardySpace.monomial p (a j))) by simp [avg],
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsum_re]
    have havg_re : δ / 2 ≤ ((ℓ.comp K) avg).re := by
      rw [hre]; exact (by field_simp [hM_pos.ne'] :
        δ / 2 = (M : ℝ)⁻¹ * ((M : ℝ) * (δ / 2))).trans_le <| mul_le_mul_of_nonneg_left
        ((by simp : (M : ℝ) * (δ / 2) = ∑ _j : Fin M, (δ / 2)).trans_le <|
          Finset.sum_le_sum fun j _ ↦ (hJ₀ (J₀ + j) (Nat.le_add_right J₀ j)).le) (by positivity)
    exact (havg_re.trans (Complex.re_le_norm _)).trans ((ℓ.comp K).le_opNorm avg)
  have h_upper : ∀ M : ℕ, 1 ≤ M →
      ‖((M : ℂ)⁻¹) • ∑ j : Fin M, DiskHardySpace.monomial p (a j)‖ ≤
        (Nat.factorial q : ℝ) ^ (1 / (2 * (q : ℝ))) / Real.sqrt M := fun M hM ↦ by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_sum_monomial_le_of_lacunary hq hpq hM ha_lac)
      (by positivity)).trans_eq (by field_simp; rw [Real.sq_sqrt hM_pos.le])
  have hlim_zero : Tendsto (fun M : ℕ ↦
      ‖ℓ.comp K‖ * ((Nat.factorial q : ℝ) ^ (1 / (2 * (q : ℝ))) / Real.sqrt M)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul ((Nat.factorial q : ℝ) ^ (1 / (2 * (q : ℝ))))
      ).const_mul ‖ℓ.comp K‖
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hlim_zero.eventually (gt_mem_nhds (by linarith : 0 < δ / 2))))
  linarith [h_lower M (hM M le_rfl).1, (hM M le_rfl).2,
    mul_le_mul_of_nonneg_left (h_upper M (hM M le_rfl).1) (norm_nonneg (ℓ.comp K))]

end WeakNullity

/-! ### Rotation-Average Subharmonicity Lower Bound -/

section RotationSubharmonicity

private lemma norm_rpow_eq_integral_boundaryLp {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    ‖f‖ ^ p = ∫ θ, ‖(DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p
      ∂unitCircleMeasure := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  rw [DiskHardySpace.norm_rpow_eq_integral_radialLimit]
  exact integral_congr_ae
    ((DiskHardySpace.radialLimit_ae_eq_boundaryLp p f).mono fun θ hθ ↦ by dsimp only; rw [hθ])

private lemma circleChar_nsmul (k : ℕ) (t : AddCircle (1 : ℝ)) :
    circleChar (k • t) = circleChar t ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, circleChar_add, ih, pow_succ]

private noncomputable def rotCLM (p : ℝ) [Fact (1 ≤ p)] (θ : AddCircle (1 : ℝ)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  LinearMap.mkContinuous
    { toFun := DiskHardySpace.compUnitCircle p (circleChar θ) (norm_circleChar θ)
      map_add' := fun _ _ ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp [DiskHardySpace.compUnitCircle_apply_of_mem _ _ _ _ hz]
      map_smul' := fun _ _ ↦ DiskHardySpace.ext fun _ hz ↦ by
        simp [DiskHardySpace.compUnitCircle_apply_of_mem _ _ _ _ hz] }
    1 fun f ↦ (one_mul ‖f‖).symm ▸
      (DiskHardySpace.norm_compUnitCircle p (circleChar θ) (norm_circleChar θ) f).le

private lemma rotCLM_monomial {p : ℝ} [Fact (1 ≤ p)] (θ : AddCircle (1 : ℝ)) (k : ℕ) :
    rotCLM p θ (DiskHardySpace.monomial p k) =
      (circleChar θ ^ k) • DiskHardySpace.monomial p k := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  refine DiskHardySpace.ext fun z hz ↦ ?_
  change DiskHardySpace.compUnitCircle p (circleChar θ) (norm_circleChar θ)
    (DiskHardySpace.monomial p k) z = _
  rw [DiskHardySpace.compUnitCircle_apply_of_mem _ _ _ _ hz, DiskHardySpace.smul_apply,
    DiskHardySpace.monomial_apply_of_mem k (by
      rw [mem_ball_zero_iff, norm_mul, norm_circleChar, one_mul]
      exact mem_ball_zero_iff.mp hz),
    DiskHardySpace.monomial_apply_of_mem k hz, mul_pow]

private lemma norm_rotCLM {p : ℝ} [Fact (1 ≤ p)] (θ : AddCircle (1 : ℝ)) (f : DiskHardySpace p) :
    ‖rotCLM p θ f‖ = ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  exact DiskHardySpace.norm_compUnitCircle p (circleChar θ) (norm_circleChar θ) f

private lemma continuous_rotCLM_apply {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ rotCLM p θ f) := by
  have hpoly : ∀ P ∈ Submodule.span ℂ (Set.range (DiskHardySpace.monomial p)),
      Continuous (fun θ : AddCircle (1 : ℝ) ↦ rotCLM p θ P) := fun P hP ↦ by
    induction hP using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨k, rfl⟩ := hx; simp_rw [rotCLM_monomial]
      exact (continuous_circleChar.pow k).smul continuous_const
    | zero => simpa using continuous_const
    | add _ _ _ _ hx hy => simp_rw [map_add]; exact hx.add hy
    | smul c _ _ hx => simp_rw [map_smul]; exact (continuous_const (y := c)).smul hx
  rw [Metric.continuous_iff]; intro θ₀ ε hε
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp
    (DiskHardySpace.dense_span_monomial p f) (ε / 3) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (hpoly P hP_mem) θ₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
  have h1 : dist (rotCLM p θ f) (rotCLM p θ P) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, norm_rotCLM, ← dist_eq_norm]; exact hP_dist
  have h3 : dist (rotCLM p θ₀ P) (rotCLM p θ₀ f) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, norm_rotCLM, ← dist_eq_norm, dist_comm]; exact hP_dist
  exact ((dist_triangle _ (rotCLM p θ P) _).trans (add_le_add le_rfl (dist_triangle _
    (rotCLM p θ₀ P) _))).trans_lt (by linarith [hδ θ hθ])

private lemma norm_add_rpow_le_two_rpow_mul {p : ℝ} (hp : 0 < p) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left (by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
        · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p))
        (by positivity)

private lemma integrable_prod_sub_rpow {p : ℝ} [Fact (1 ≤ p)] (y : DiskHardySpace p)
    {Φ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℂ} (hΦ : Continuous Φ)
    {ψ : AddCircle (1 : ℝ) → ℂ} (hψ : Continuous ψ) :
    Integrable (fun x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      ‖Φ x - ψ x.2 * (DiskHardySpace.boundaryLp p y : AddCircle (1 : ℝ) → ℂ) x.2‖ ^ p)
      (unitCircleMeasure.prod unitCircleMeasure) := by
  have hp : 0 < p := hp_pos
  set yb : AddCircle (1 : ℝ) → ℂ := (DiskHardySpace.boundaryLp p y : AddCircle (1 : ℝ) → ℂ)
  have hyb_int : Integrable (fun t ↦ ‖yb t‖ ^ p) unitCircleMeasure := by
    have h := (Lp.memLp (DiskHardySpace.boundaryLp p y)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at h
  obtain ⟨MΦ, hMΦ⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  obtain ⟨Mψ, hMψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  have hMΦ_nn : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0 (mem_univ _))
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0 (mem_univ _))
  have hdom : Integrable (fun x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      (2 : ℝ) ^ p * (MΦ ^ p + Mψ ^ p * ‖yb x.2‖ ^ p)) (unitCircleMeasure.prod unitCircleMeasure) :=
    ((integrable_const (MΦ ^ p)).add
      ((hyb_int.comp_snd unitCircleMeasure).const_mul (Mψ ^ p))).const_mul ((2 : ℝ) ^ p)
  have haesm : AEStronglyMeasurable (fun x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      ‖Φ x - ψ x.2 * yb x.2‖ ^ p) (unitCircleMeasure.prod unitCircleMeasure) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
      ((hΦ.aestronglyMeasurable.sub ((hψ.comp continuous_snd).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))).norm)
  refine Integrable.mono' hdom haesm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hle : ‖Φ x - ψ x.2 * yb x.2‖ ≤ MΦ + Mψ * ‖yb x.2‖ := (norm_sub_le _ _).trans <| by
    rw [norm_mul]; exact add_le_add (hMΦ x (mem_univ x))
      (mul_le_mul_of_nonneg_right (hMψ x.2 (mem_univ x.2)) (norm_nonneg _))
  exact (Real.rpow_le_rpow (norm_nonneg _) hle hp.le).trans <|
    (norm_add_rpow_le_two_rpow_mul hp MΦ (Mψ * ‖yb x.2‖) hMΦ_nn
      (mul_nonneg hMψ_nn (norm_nonneg _))).trans_eq (by rw [Real.mul_rpow hMψ_nn (norm_nonneg _)])

private lemma norm_backwardShiftCLM_rpow_le_integral_rot {p : ℝ} [Fact (1 ≤ p)]
    {P : DiskHardySpace p} (hP : P ∈ Submodule.span ℂ (Set.range (DiskHardySpace.monomial p)))
    (y : DiskHardySpace p) {N : ℕ} (hN : 1 ≤ N) :
    ‖backwardShiftCLM p P‖ ^ p ≤
      ∫ θ, ‖backwardShiftCLM p (compPow p N hN (rotCLM p θ P)) - y‖ ^ p ∂unitCircleMeasure := by
  have hp : 0 < p := hp_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  obtain ⟨s, c, hP_eq⟩ := exists_finset_sum_of_mem_span_monomial hP
  let B := backwardShiftCLM p
  let Q : ℂ → ℂ := fun w ↦ ∑ k ∈ s, c k * (if k = 0 then 0 else w ^ (k - 1))
  have hQ_cont : Continuous Q := continuous_finset_sum' s _ fun k _ ↦ by
    by_cases hk : k = 0
    · simp [hk, continuous_const]
    · simp only [hk, ↓reduceIte]; exact continuous_const.mul (continuous_pow (k - 1))
  have hBP_ae : (DiskHardySpace.boundaryLp p (B P) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun t ↦ Q (circleChar t) := by
    rw [hP_eq, map_sum]
    have hall : ∀ k : ℕ, (DiskHardySpace.boundaryLp p (B (c k • DiskHardySpace.monomial p k)) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun t ↦ c k * (if k = 0 then 0 else circleChar t ^ (k - 1)) := by
      rintro (_ | k')
      · rw [map_smul]; dsimp only [B]; rw [backwardShiftCLM_monomial_zero, smul_zero, map_zero]
        filter_upwards [Lp.coeFn_zero (ℂ) (ENNReal.ofReal p) unitCircleMeasure] with t _; simp
      · rw [map_smul]; dsimp only [B]; rw [backwardShiftCLM_monomial_succ]
        filter_upwards [boundaryLp_smul_monomial_ae_eq p (c (k' + 1)) k'] with t ht; rw [ht]; simp
    filter_upwards [coeFn_boundaryLp_sum s (fun k ↦ B (c k • DiskHardySpace.monomial p k)),
      (ae_ball_iff s.finite_toSet.countable).mpr fun k _ ↦ hall k] with t hsum hk
    rw [hsum]; exact Finset.sum_congr rfl fun k hks ↦ hk k hks
  have hBrot_ae : ∀ θ : AddCircle (1 : ℝ),
      (DiskHardySpace.boundaryLp p (B (compPow p (m + 1) hN (rotCLM p θ P))) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun t ↦ circleChar (θ + m • t) * Q (circleChar (θ + (m + 1) • t)) := fun θ ↦ by
    rw [hP_eq, map_sum, map_sum, map_sum]
    have hall : ∀ k : ℕ, (DiskHardySpace.boundaryLp p
        (B (compPow p (m + 1) hN (rotCLM p θ (c k • DiskHardySpace.monomial p k)))) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] fun t ↦ circleChar (θ + m • t) * (c k *
          (if k = 0 then 0 else circleChar (θ + (m + 1) • t) ^ (k - 1))) := by
      rintro (_ | k')
      · rw [map_smul, rotCLM_monomial, smul_smul, map_smul, compPow_monomial, zero_mul, map_smul]
        dsimp only [B]; rw [backwardShiftCLM_monomial_zero, smul_zero, map_zero]
        filter_upwards [Lp.coeFn_zero (ℂ) (ENNReal.ofReal p) unitCircleMeasure] with t _; simp
      · rw [map_smul, rotCLM_monomial, smul_smul, map_smul, compPow_monomial,
          show (k' + 1) * (m + 1) = (k' * (m + 1) + m) + 1 by ring, map_smul]
        dsimp only [B]; rw [backwardShiftCLM_monomial_succ]
        filter_upwards [boundaryLp_smul_monomial_ae_eq p (c (k' + 1) * circleChar θ ^ (k' + 1))
            (k' * (m + 1) + m)] with t ht
        rw [ht]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, circleChar_add, circleChar_nsmul, mul_pow, ← pow_mul, pow_add,
          pow_succ, mul_comm k' (m + 1)]; ring
    filter_upwards [coeFn_boundaryLp_sum s (fun k ↦ B
        (compPow p (m + 1) hN (rotCLM p θ (c k • DiskHardySpace.monomial p k)))),
      (ae_ball_iff s.finite_toSet.countable).mpr fun k _ ↦ hall k] with t hsum hk
    rw [hsum]; simp only [Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun k hks ↦ hk k hks
  let yb : AddCircle (1 : ℝ) → ℂ := (DiskHardySpace.boundaryLp p y : AddCircle (1 : ℝ) → ℂ)
  let G : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → ℝ := fun s₀ t ↦
    ‖circleChar s₀ * Q (circleChar s₀) - circleChar t * yb t‖ ^ p
  let F : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → ℝ := fun θ t ↦
    ‖circleChar (θ + m • t) * Q (circleChar (θ + (m + 1) • t)) - yb t‖ ^ p
  have hG_int : Integrable (Function.uncurry G) (unitCircleMeasure.prod unitCircleMeasure) :=
    integrable_prod_sub_rpow y ((continuous_circleChar.comp continuous_fst).mul
      (hQ_cont.comp (continuous_circleChar.comp continuous_fst))) continuous_circleChar
  have hF_int : Integrable (Function.uncurry F) (unitCircleMeasure.prod unitCircleMeasure) := by
    have hΦ : Continuous (fun x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        circleChar (x.1 + m • x.2) * Q (circleChar (x.1 + (m + 1) • x.2))) :=
      (continuous_circleChar.comp (continuous_fst.add (continuous_snd.nsmul m))).mul
        (hQ_cont.comp (continuous_circleChar.comp
          (continuous_fst.add (continuous_snd.nsmul (m + 1)))))
    change Integrable (fun x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      ‖circleChar (x.1 + m • x.2) * Q (circleChar (x.1 + (m + 1) • x.2)) - yb x.2‖ ^ p) _
    simpa using integrable_prod_sub_rpow y hΦ (continuous_const (y := (1 : ℂ)))
  have hpt_bound : ∀ s₀ : AddCircle (1 : ℝ),
      ‖Q (circleChar s₀)‖ ^ p ≤ ∫ t, G s₀ t ∂unitCircleMeasure := fun s₀ ↦ by
    let Fs : DiskHardySpace p :=
      (circleChar s₀ * Q (circleChar s₀)) • DiskHardySpace.monomial p 0 - forwardShiftCLM p y
    have hle_norm : ‖Q (circleChar s₀)‖ ≤ ‖Fs‖ := by
      have hFs0 : Fs 0 = circleChar s₀ * Q (circleChar s₀) := by
        rw [DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
          DiskHardySpace.monomial_apply_of_mem 0 (mem_ball_self zero_lt_one), pow_zero, mul_one,
          forwardShiftCLM_apply_of_mem y (mem_ball_self zero_lt_one), zero_mul, sub_zero]
      have h1 := DiskHardySpace.norm_apply_le Fs (mem_ball_self zero_lt_one)
      rwa [hFs0, norm_mul, norm_circleChar, one_mul, norm_zero, add_zero, sub_zero, div_one,
        Real.one_rpow, one_mul] at h1
    have hFs_ae : (DiskHardySpace.boundaryLp p Fs : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun t ↦ circleChar s₀ * Q (circleChar s₀) - circleChar t * yb t := by
      filter_upwards [show (DiskHardySpace.boundaryLp p Fs : AddCircle (1 : ℝ) → ℂ)
          =ᵐ[unitCircleMeasure] (DiskHardySpace.boundaryLp p ((circleChar s₀ * Q (circleChar s₀)) •
          DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) -
          (DiskHardySpace.boundaryLp p (forwardShiftCLM p y) : AddCircle (1 : ℝ) → ℂ) from by
          dsimp [Fs]; rw [map_sub]; exact Lp.coeFn_sub _ _,
        boundaryLp_smul_monomial_ae_eq p (circleChar s₀ * Q (circleChar s₀)) 0,
        boundaryLp_forwardShiftCLM_ae_eq p y] with t hs1 hs2 hf
      rw [hs1, Pi.sub_apply, hs2, pow_zero, mul_one, hf]
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hle_norm hp.le
    rw [norm_rpow_eq_integral_boundaryLp Fs] at hrpow
    exact hrpow.trans_eq (integral_congr_ae (hFs_ae.mono fun t ht ↦ by dsimp only [G]; rw [ht]))
  have hQ_int : Integrable (fun s₀ : AddCircle (1 : ℝ) ↦ ‖Q (circleChar s₀)‖ ^ p)
      unitCircleMeasure := ((hQ_cont.comp continuous_circleChar).norm.rpow_const fun _ ↦
        Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG_shift : ∀ θ t : AddCircle (1 : ℝ), G (θ + (m + 1) • t) t = F θ t := fun θ t ↦ by
    dsimp only [G, F]
    have hmul : ‖circleChar (-t) * (circleChar (θ + (m + 1) • t) *
        Q (circleChar (θ + (m + 1) • t)) - circleChar t * yb t)‖ =
        ‖circleChar (θ + m • t) * Q (circleChar (θ + (m + 1) • t)) - yb t‖ := by
      rw [mul_sub, ← mul_assoc, ← circleChar_add, show -t + (θ + (m + 1) • t) = θ + m • t by
        rw [succ_nsmul]; abel, ← mul_assoc, ← circleChar_add, neg_add_cancel, circleChar_zero,
        one_mul]
    rw [← hmul, norm_mul, norm_circleChar, one_mul]
  have hF_norm : ∀ θ : AddCircle (1 : ℝ),
      ∫ t, F θ t ∂unitCircleMeasure = ‖B (compPow p (m + 1) hN (rotCLM p θ P)) - y‖ ^ p := by
    intro θ; rw [norm_rpow_eq_integral_boundaryLp]; refine integral_congr_ae ?_
    have hsub : (DiskHardySpace.boundaryLp p (B (compPow p (m + 1) hN (rotCLM p θ P)) - y) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] (DiskHardySpace.boundaryLp p
        (B (compPow p (m + 1) hN (rotCLM p θ P))) : AddCircle (1 : ℝ) → ℂ) - yb := by
      rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hsub, hBrot_ae θ] with t ht hrot; dsimp only [F]; rw [ht, Pi.sub_apply, hrot]
  calc ‖B P‖ ^ p = ∫ s₀, ‖Q (circleChar s₀)‖ ^ p ∂unitCircleMeasure := by
        rw [norm_rpow_eq_integral_boundaryLp]
        exact integral_congr_ae (hBP_ae.mono fun t ht ↦ by dsimp only; rw [ht])
    _ ≤ ∫ s₀, (∫ t, G s₀ t ∂unitCircleMeasure) ∂unitCircleMeasure :=
        integral_mono hQ_int hG_int.integral_prod_left hpt_bound
    _ = ∫ t, (∫ s₀, G s₀ t ∂unitCircleMeasure) ∂unitCircleMeasure := integral_integral_swap hG_int
    _ = ∫ t, (∫ θ, F θ t ∂unitCircleMeasure) ∂unitCircleMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        have htrans : ∫ θ, G (θ + (m + 1) • t) t ∂unitCircleMeasure =
            ∫ s₀, G s₀ t ∂unitCircleMeasure := by
          rw [unitCircleMeasure_def]
          exact integral_add_right_eq_self (fun s₀ ↦ G s₀ t) ((m + 1) • t)
        dsimp only; rw [← htrans]
        exact integral_congr_ae (Eventually.of_forall fun θ ↦ hG_shift θ t)
    _ = ∫ θ, (∫ t, F θ t ∂unitCircleMeasure) ∂unitCircleMeasure :=
        (integral_integral_swap hF_int).symm
    _ = ∫ θ, ‖B (compPow p (m + 1) hN (rotCLM p θ P)) - y‖ ^ p ∂unitCircleMeasure :=
        integral_congr_ae (Eventually.of_forall hF_norm)

private lemma exists_rot_norm_backwardShiftCLM_le_sub {p : ℝ} [Fact (1 ≤ p)]
    {P : DiskHardySpace p} (hP : P ∈ Submodule.span ℂ (Set.range (DiskHardySpace.monomial p)))
    (y : DiskHardySpace p) {N : ℕ} (hN : 1 ≤ N) :
    ∃ θ : AddCircle (1 : ℝ),
      ‖backwardShiftCLM p P‖ ≤ ‖backwardShiftCLM p (compPow p N hN (rotCLM p θ P)) - y‖ := by
  have hp : 0 < p := hp_pos; by_contra! hlt
  let g : AddCircle (1 : ℝ) → ℝ := fun θ ↦
    ‖backwardShiftCLM p (compPow p N hN (rotCLM p θ P)) - y‖ ^ p
  let h : AddCircle (1 : ℝ) → ℝ := fun θ ↦ ‖backwardShiftCLM p P‖ ^ p - g θ
  have hg_cont : Continuous g := ((((backwardShiftCLM p).continuous.comp
    (compPow p N hN).continuous).comp (continuous_rotCLM_apply P)).sub
      continuous_const).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hcont : Continuous h := continuous_const.sub hg_cont
  obtain ⟨θ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hint_pos : 0 < ∫ θ, h θ ∂unitCircleMeasure :=
    (sub_pos.mpr (Real.rpow_lt_rpow (norm_nonneg _) (hlt θ₀) hp)).trans_le <|
      (by simp : h θ₀ = ∫ _ : AddCircle (1 : ℝ), h θ₀ ∂unitCircleMeasure).trans_le <|
        integral_mono (integrable_const _) (hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun θ ↦ hmin (mem_univ θ)
  have hint_eq : ∫ θ, h θ ∂unitCircleMeasure =
      ‖backwardShiftCLM p P‖ ^ p - ∫ θ, g θ ∂unitCircleMeasure := by
    rw [integral_sub (integrable_const _)
      (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]; simp
  linarith [norm_backwardShiftCLM_rpow_le_integral_rot hP y hN]

end RotationSubharmonicity

/-! ### Shargorodsky's Theorem for the Backward Shift -/

section Shargorodsky

/-- **Shargorodsky's theorem**: on `DiskHardySpace p` (`1 ≤ p < ∞`), the essential norm of the
backward shift operator equals its operator norm (`Arxiv_NormBH4.tex:322`). -/
theorem essentialNorm_backwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] :
    (backwardShiftCLM p).essentialNorm = ‖backwardShiftCLM p‖ := by
  refine le_antisymm (ContinuousLinearMap.essentialNorm_le_opNorm (backwardShiftCLM p)) ?_
  rw [ContinuousLinearMap.le_essentialNorm_iff]; intro K hK
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  let B := backwardShiftCLM p
  have hpoly : ∀ P ∈ (Submodule.span ℂ (Set.range (DiskHardySpace.monomial p)) :
      Set (DiskHardySpace p)), ‖B P‖ ≤ ‖B - K‖ * ‖P‖ := by
    intro P hP; obtain ⟨s, c, hP_eq⟩ := exists_finset_sum_of_mem_span_monomial hP
    set y : DiskHardySpace p := K (P 0 • DiskHardySpace.monomial p 0)
    set P₀ : DiskHardySpace p := P - P 0 • DiskHardySpace.monomial p 0
    have hP0_val : P 0 = ∑ k ∈ s, c k * (if k = 0 then 1 else 0) := by
      have hev : ∀ u : Finset ℕ, (∑ k ∈ u, c k • DiskHardySpace.monomial p k) 0 =
          ∑ k ∈ u, c k * (if k = 0 then 1 else 0) := fun u ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | @insert a u hau ih =>
          rw [Finset.sum_insert hau, Finset.sum_insert hau, DiskHardySpace.add_apply,
            DiskHardySpace.smul_apply, DiskHardySpace.monomial_apply_of_mem a
            (mem_ball_self zero_lt_one), ih]; cases a <;> simp
      rw [hP_eq]; exact hev s
    have hP₀_eq : P₀ = ∑ k ∈ s, (if k = 0 then (0 : ℂ) else c k) • DiskHardySpace.monomial p k := by
      dsimp [P₀]; rw [hP0_val, hP_eq, Finset.sum_smul,
        show ∑ k ∈ s, (c k * (if k = 0 then 1 else 0)) • DiskHardySpace.monomial p 0 =
          ∑ k ∈ s, (if k = 0 then c k else 0) • DiskHardySpace.monomial p k from
          Finset.sum_congr rfl fun k _ ↦ by cases k <;> simp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by cases k <;> simp
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ s, ‖if k = 0 then (0 : ℂ) else c k‖ *
        ‖K (DiskHardySpace.monomial p (k * N))‖) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero s _ fun k _ ↦ ?_
      by_cases hk : k = 0; · simp [hk]
      · simpa using ((tendsto_norm_comp_monomial_zero K hK).comp (tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun N hN ↦ hN.trans (Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hk))⟩)).const_mul
          ‖if k = 0 then (0 : ℂ) else c k‖
    refine ge_of_tendsto (by simpa using tendsto_const_nhds.add htail_lim) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨θ, hθ⟩ := exists_rot_norm_backwardShiftCLM_le_sub hP y hN
    have hsplit : B (compPow p N hN (rotCLM p θ P)) - y =
        (B - K) (compPow p N hN (rotCLM p θ P)) + K (compPow p N hN (rotCLM p θ P₀)) := by
      have hK_eq : K (compPow p N hN (rotCLM p θ P)) = K (compPow p N hN (rotCLM p θ P₀)) + y := by
        rw [show P = P₀ + P 0 • DiskHardySpace.monomial p 0 by dsimp [P₀]; abel, map_add,
          map_add, map_add, map_smul (rotCLM p θ), rotCLM_monomial, pow_zero, one_smul,
          map_smul (compPow p N hN), compPow_monomial, zero_mul]
      rw [FunLike.coe_sub, Pi.sub_apply, hK_eq]; abel
    have h2 : ‖K (compPow p N hN (rotCLM p θ P₀))‖ ≤ ∑ k ∈ s,
        ‖if k = 0 then (0 : ℂ) else c k‖ * ‖K (DiskHardySpace.monomial p (k * N))‖ := by
      rw [hP₀_eq, map_sum, map_sum, map_sum]
      refine (norm_sum_le s _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [map_smul, rotCLM_monomial, smul_smul, map_smul, compPow_monomial, map_smul, norm_smul,
        norm_mul, norm_pow, norm_circleChar, one_pow, mul_one]
    calc ‖B P‖ ≤ ‖B (compPow p N hN (rotCLM p θ P)) - y‖ := hθ
      _ ≤ ‖(B - K) (compPow p N hN (rotCLM p θ P))‖ +
            ‖K (compPow p N hN (rotCLM p θ P₀))‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖B - K‖ * ‖P‖ + ∑ k ∈ s, ‖if k = 0 then (0 : ℂ) else c k‖ *
            ‖K (DiskHardySpace.monomial p (k * N))‖ :=
          add_le_add (((B - K).le_opNorm _).trans_eq (by rw [norm_compPow, norm_rotCLM])) h2
  exact (isClosed_le B.continuous.norm
    (continuous_const.mul continuous_norm)).closure_subset_iff.mpr hpoly
    (by rw [(DiskHardySpace.dense_span_monomial p).closure_eq]; exact mem_univ f)

end Shargorodsky

end Papers.arxiv_2605_10469
