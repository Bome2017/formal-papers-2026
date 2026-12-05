module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Papers.arxiv_2604_24037.Defs
public import Papers.arxiv_2604_24037.LipschitzDual

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Fixed-Point Preliminaries and Single-Operator Limit Architectures

Appendix B.1 (`\label{lemma1}`, `\label{th12}`, `\label{eqnonexpansive}`, `\label{lm1}`),
Section 5.1 (`\label{th1a}`), and Appendix B.3.1 (`\label{thlip}`, `\label{th11}`) of
`arXiv:2604.24037v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.24037».exists_fixedPt_of_nonexpansive_hilbert`,
  `Papers.«arxiv-2604.24037».exists_fixedPt_of_lubLip_le_one_hilbert`,
  `Papers.«arxiv-2604.24037».exists_nonexpansive_no_fixedPt_of_ray_hilbert`,
  `Papers.«arxiv-2604.24037».fixedPointProperty_nonexpansive_iff_isBounded_finiteDimensional`:
  Lemma B.1 (Browder–Göhde–Kirk theorem via Halpern–Browder strong resolvent convergence and Ray's
  converse).
- `Papers.«arxiv-2604.24037».IsAsymptoticallyNonexpansive`,
  `Papers.«arxiv-2604.24037».demiclosed_asymptoticallyNonexpansive_hilbert`: Theorem B.2 (Xu's
  demiclosedness principle for asymptotically nonexpansive self-maps on Hilbert domains).
- `Papers.«arxiv-2604.24037».exists_tendsto_inner_archIterate_of_nonexpansive`,
  `Papers.«arxiv-2604.24037».inner_sub_eq_zero_of_weak_subseq_archIterate`: Lemma B.3 (Reich's
  weak-limit orthogonality lemma).
- `Papers.«arxiv-2604.24037».tan_xu_quasi_fejer`: Lemma B.4 (Tan–Xu quasi-Fejér scalar lemma).
- `Papers.«arxiv-2604.24037».existsUnique_hasLimitArchitecture_const_of_lipNumber_lt_one`,
  `Papers.«arxiv-2604.24037».hasLimitOperator_const_uniform_of_lipNumber_lt_one`,
  `Papers.«arxiv-2604.24037».IsStronglyQuasiNonexpansiveOn`,
  `Papers.«arxiv-2604.24037».isStronglyQuasiNonexpansiveOn_of_averagedOn`,
  `Papers.«arxiv-2604.24037».tendsto_sub_iterate_zero_of_sqne_hilbert`,
  `Papers.«arxiv-2604.24037».existsUnique_weak_limit_iterate_of_sqne_hilbert`,
  `Papers.«arxiv-2604.24037».hasLimitOperator_const_of_sqne_isCompact`,
  `Papers.«arxiv-2604.24037».hasLimitOperator_const_of_sqne_finiteDimensional`,
  `Papers.«arxiv-2604.24037».hasLimitOperator_const_of_averaged_finiteDimensional`: Section 5.1
  contractive and strongly quasi-nonexpansive single-operator limit architectures.
- `Papers.«arxiv-2604.24037».hasLimitOperator_linear_of_semisimple_projection`,
  `Papers.«arxiv-2604.24037».opSpectralRadius_le_one_of_forall_hasLimitArchitecture`: exact linear
  spectral characterization and Banach–Steinhaus necessity.
- `Papers.«arxiv-2604.24037».counterexample_thm1_sufficiency_reflection`,
  `Papers.«arxiv-2604.24037».counterexample_thm1_necessity_nonlinear`: source discrepancy
  counterexamples for Theorem 1, Theorem B.6, and Theorem B.7.

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`):
- Appendix B.1 (`\label{lemma1}`, `\label{th12}`, `\label{eqnonexpansive}`, `\label{lm1}`).
- Section 5.1 (`\label{th1a}`) and Appendix B.3.1 (`\label{thlip}`, `\label{th11}`).

## Formalization notes

In `arXiv:2604.24037v1`, Theorem 1 (`\label{th1a}`), Theorem B.6 (`\label{thlip}`), and
Theorem B.7 (`\label{th11}`) state that `Lip_D(T) ≤ 1` is necessary and sufficient for convergence
of `T^[L] f₀` on a bounded closed convex self-mapping domain `D`:
1. At `Lip_D(T) = 1`, `T(x) = -x` on `D = [-1, 1]` satisfies `Lip_D(T) = 1` and `T(0) = 0`, yet
   diverges at `f₀ = 1` (`counterexample_thm1_sufficiency_reflection`). Convergence holds under
   strong quasi-nonexpansiveness (`γ > 0`) or semisimple peripheral spectrum `{1}`.
2. For nonlinear maps, `T(x) = x^2` on `D = [0, 1]` converges pointwise everywhere on `D` while
   `L_D(T^[n]) = 2^n` and `Lip_D(T) = 2 > 1` (`counterexample_thm1_necessity_nonlinear`).
   Necessity holds for continuous linear operators on Banach spaces
   (`opSpectralRadius_le_one_of_forall_hasLimitArchitecture`).
-/

@[expose] public section
noncomputable section

open Filter Metric Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2604_24037

/-! ### 1. Appendix B.1: Browder–Göhde–Kirk, Ray Converse, Xu Demiclosedness, Reich, and Tan–Xu -/

section AppendixB1

private lemma sub_monotone_on_of_lipschitzOnWith_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {T : H → H} (hT : LipschitzOnWith 1 T K)
    {x y : H} (hx : x ∈ K) (hy : y ∈ K) :
    0 ≤ ⟪(x - T x) - (y - T y), x - y⟫_ℝ := by
  have hrew : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
  have hlip : ‖T x - T y‖ ≤ ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hT.dist_le_mul x hx y hy
  have hcs : ⟪T x - T y, x - y⟫_ℝ ≤ ‖x - y‖ ^ 2 :=
    (real_inner_le_norm (T x - T y) (x - y)).trans
      ((mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq (sq _).symm)
  rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq]; linarith

private lemma halpern_residual_eq {H : Type*} [AddCommGroup H] [Module ℝ H] {T : H → H}
    {x₀ u : H} {r : ℝ} (hr : r ≠ 0) (hfix : (1 - r) • x₀ + r • T u = u) :
    u - T u = -(((1 - r) / r) • (u - x₀)) := by
  have hrt : r • T u = u - (1 - r) • x₀ := eq_sub_of_add_eq' hfix
  have h1 : r • (u - T u) = -((1 - r) • (u - x₀)) := by
    rw [smul_sub, hrt, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  rw [← inv_smul_smul₀ hr (u - T u), h1, smul_neg, smul_smul, ← div_eq_inv_mul]

private lemma exists_halpern_fixedPt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {T : H → H} (hmaps : MapsTo T K K) (hT : LipschitzOnWith 1 T K)
    {x₀ : H} (hx₀ : x₀ ∈ K) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ x ∈ K, (1 - t) • x₀ + t • T x = x := by
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : Nonempty K := ⟨⟨x₀, hx₀⟩⟩
  let F : H → H := fun x ↦ (1 - t) • x₀ + t • T x
  have hF_maps : MapsTo F K K := fun x hx ↦
    hK_conv hx₀ (hmaps hx) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  let fK : K → K := hF_maps.restrict F K K
  have hcontr : ContractingWith ⟨t, ht.1.le⟩ fK := by
    refine ⟨show (⟨t, ht.1.le⟩ : ℝ≥0) < 1 from Subtype.mk_lt_mk.mpr ht.2,
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (F x.1) (F y.1) ≤ t * dist x.1 y.1
    have hsub : F x.1 - F y.1 = t • (T x.1 - T y.1) := by dsimp [F]; rw [smul_sub]; abel
    have hlip : ‖T x.1 - T y.1‖ ≤ ‖x.1 - y.1‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hT.dist_le_mul x.1 x.2 y.1 y.2
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left hlip ht.1.le
  let xstar : K := hcontr.fixedPoint fK
  exact ⟨xstar.1, xstar.2, congrArg Subtype.val hcontr.fixedPoint_isFixedPt⟩

private lemma halpern_norm_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {T : H → H} (hT : LipschitzOnWith 1 T K) {x₀ x_s x_t : H}
    (hx_s : x_s ∈ K) (hx_t : x_t ∈ K) {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hfix_s : (1 - s) • x₀ + s • T x_s = x_s) (hfix_t : (1 - t) • x₀ + t • T x_t = x_t) :
    ‖x_s - x₀‖ ^ 2 + ‖x_t - x_s‖ ^ 2 ≤ ‖x_t - x₀‖ ^ 2 := by
  have ht0 : 0 < t := hs0.trans_le hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · have hsub : x_t - x_s = s • (T x_t - T x_s) := by
      calc x_t - x_s = ((1 - s) • x₀ + s • T x_t) - ((1 - s) • x₀ + s • T x_s) := by
            rw [hfix_t, hfix_s]
        _ = s • (T x_t - T x_s) := by rw [smul_sub]; abel
    have hlip : ‖T x_t - T x_s‖ ≤ ‖x_t - x_s‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hT.dist_le_mul x_t hx_t x_s hx_s
    have hn : ‖x_t - x_s‖ ≤ s * ‖x_t - x_s‖ := by
      calc ‖x_t - x_s‖ = ‖s • (T x_t - T x_s)‖ := congrArg norm hsub
        _ = s * ‖T x_t - T x_s‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
        _ ≤ s * ‖x_t - x_s‖ := mul_le_mul_of_nonneg_left hlip hs0.le
    have hzero : ‖x_t - x_s‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (x_t - x_s)]) (norm_nonneg _)
    simp [sub_eq_zero.mp (norm_eq_zero.mp hzero)]
  · let μs : ℝ := (1 - s) / s
    let μt : ℝ := (1 - t) / t
    have hμt_pos : 0 < μt := div_pos (sub_pos.mpr ht1) ht0
    have hμ_diff : 0 < μs - μt := by
      have heq : μs - μt = (t - s) / (s * t) := by
        dsimp [μs, μt]; field_simp [hs0.ne', ht0.ne']; ring
      rw [heq]; exact div_pos (sub_pos.mpr hlt) (mul_pos hs0 ht0)
    have hmono := sub_monotone_on_of_lipschitzOnWith_one hT hx_t hx_s
    have hdecomp : (x_t - T x_t) - (x_s - T x_s) =
        -(μt • (x_t - x_s)) + (μs - μt) • (x_s - x₀) := by
      rw [halpern_residual_eq ht0.ne' hfix_t, halpern_residual_eq hs0.ne' hfix_s]
      have hx_split : x_t - x₀ = (x_t - x_s) + (x_s - x₀) := by abel
      rw [hx_split, smul_add, sub_smul]; abel
    rw [hdecomp, inner_add_left, inner_neg_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq] at hmono
    simp only [conj_trivial] at hmono
    have hinner_nn : 0 ≤ ⟪x_s - x₀, x_t - x_s⟫_ℝ :=
      nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hμt_pos.le (sq_nonneg ‖x_t - x_s‖)])
        hμ_diff
    have hid : x_t - x₀ = (x_s - x₀) + (x_t - x_s) := by abel
    rw [hid, norm_add_sq_real]; linarith

/-- **Lemma B.1 (Sufficiency — Browder–Göhde–Kirk Fixed-Point Theorem on Real Hilbert Spaces)**:
if `K` is a nonempty, closed, convex, and bounded subset of a complete real inner product space
`H`, and `T : H → H` maps `K` into `K` with `LipschitzOnWith 1 T K`, then `T` has a fixed point
in `K`. -/
theorem exists_fixedPt_of_nonexpansive_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_bdd : Bornology.IsBounded K)
    {T : H → H} (hmaps : MapsTo T K K) (hT : LipschitzOnWith 1 T K) :
    ∃ x ∈ K, T x = x := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have ht_mem : ∀ n : ℕ, t n ∈ Ioo 0 1 := fun n ↦ by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩
  have ht_mono : Monotone t := fun n m hnm ↦ by
    have hn_le : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  choose y hy_mem hy_fix using fun n : ℕ ↦
    exists_halpern_fixedPt hK_closed hK_conv hmaps hT hx₀ (ht_mem n)
  have hstep : ∀ {n m : ℕ}, n ≤ m → ‖y n - x₀‖ ^ 2 + ‖y m - y n‖ ^ 2 ≤ ‖y m - x₀‖ ^ 2 :=
    fun {_ _} hnm ↦ halpern_norm_sub_sq_le hT (hy_mem _) (hy_mem _) (ht_mem _).1
      (ht_mono hnm) (ht_mem _).2 (hy_fix _) (hy_fix _)
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall x₀
  let M : ℝ := max R 0
  have hy_bound : ∀ n : ℕ, ‖y n - x₀‖ ≤ M := fun n ↦ by
    have hb : dist (y n) x₀ ≤ R := mem_closedBall.mp (hR (hy_mem n))
    rw [dist_eq_norm] at hb; exact hb.trans (le_max_left R 0)
  let q : ℕ → ℝ := fun n ↦ ‖y n - x₀‖ ^ 2
  have hq_mono : Monotone q := fun n m hnm ↦ by
    have := hstep hnm; dsimp [q]; linarith [sq_nonneg ‖y m - y n‖]
  have hq_bdd : BddAbove (range q) :=
    ⟨M ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (hy_bound n) 2⟩
  have hq_cauchy : CauchySeq q := (tendsto_atTop_ciSup hq_mono hq_bdd).cauchySeq
  have hy_cauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hq_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsq_lt : ‖y m - y n‖ ^ 2 < ε ^ 2 := by
      rcases le_total n m with hnm | hmn
      · have h1 := hstep hnm; have h2 := hN m hm n hn
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hq_mono hnm))] at h2
        dsimp [q] at h2; linarith
      · have h1 := hstep hmn; have h2 := hN n hn m hm
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hq_mono hmn))] at h2
        dsimp [q] at h2; rw [norm_sub_rev (y m) (y n)]; linarith
    rw [dist_eq_norm]; nlinarith [norm_nonneg (y m - y n)]
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hx_mem : x_star ∈ K := hK_closed.mem_of_tendsto hx_lim (Eventually.of_forall hy_mem)
  have hres_bound : ∀ n : ℕ, ‖y n - T (y n)‖ ≤ ((n : ℝ) + 1)⁻¹ * M := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hratio : (1 - t n) / t n = ((n : ℝ) + 1)⁻¹ := by
      dsimp [t]; field_simp [hn1.ne', hn2.ne']; ring
    have heq := halpern_residual_eq (ht_mem n).1.ne' (hy_fix n)
    rw [heq, norm_neg, norm_smul, hratio, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le)]
    exact mul_le_mul_of_nonneg_left (hy_bound n) (inv_nonneg.mpr hn1.le)
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * M) atTop (𝓝 0) := by
    have hinv := (tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hm := hinv.mul_const M
    rw [zero_mul] at hm
    exact hm.congr fun _ ↦ rfl
  have hres_zero : Tendsto (fun n ↦ y n - T (y n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hres_bound hinv_zero)
  have hTy_lim₁ : Tendsto (fun n ↦ T (y n)) atTop (𝓝 x_star) := by
    simpa only [sub_zero, sub_sub_cancel] using hx_lim.sub hres_zero
  have hTy_lim₂ : Tendsto (fun n ↦ T (y n)) atTop (𝓝 (T x_star)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hx_lim)
    simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul (y n) (hy_mem n) x_star hx_mem
  exact ⟨x_star, hx_mem, tendsto_nhds_unique hTy_lim₂ hTy_lim₁⟩

/-- `lubLip` formulation of the Browder–Göhde–Kirk theorem: a Lipschitz self-map `T` of a
nonempty bounded closed convex subset `K` of a complete real Hilbert space with `lubLip K T ≤ 1`
admits a fixed point in `K`. -/
theorem exists_fixedPt_of_lubLip_le_one_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_bdd : Bornology.IsBounded K)
    {T : H → H} (hT : IsLipschitzSelfMap K T) (hlub : lubLip K T ≤ 1) :
    ∃ x ∈ K, T x = x := by
  refine exists_fixedPt_of_nonexpansive_hilbert hK_ne hK_closed hK_conv hK_bdd hT.1 ?_
  rw [lipschitzOnWith_iff_dist_le_mul, NNReal.coe_one]
  exact (lubLip_le_iff hT.2 zero_le_one).mp hlub

/-- **Lemma B.1 (Ray Converse on Ray-Containing Sets)**: if `K ⊆ H` contains a ray
`{x₀ + t • v | t ≥ 0}` with `‖v‖ = 1` in a real inner product space `H`, then there exists a
`1`-Lipschitz map `T : H → H` mapping `K` into `K` with no fixed point in `H`. -/
theorem exists_nonexpansive_no_fixedPt_of_ray_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {x₀ v : H} (hv : ‖v‖ = 1)
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ K) :
    ∃ T : H → H, MapsTo T K K ∧ LipschitzOnWith 1 T K ∧ ∀ x : H, T x ≠ x := by
  let T : H → H := fun x ↦ x₀ + (relu ⟪x - x₀, v⟫_ℝ + 1) • v
  have hmaps : MapsTo T K K := fun x _ ↦ hray _ (by linarith [relu_nonneg ⟪x - x₀, v⟫_ℝ])
  have hlip : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hsub : T x - T y = (relu ⟪x - x₀, v⟫_ℝ - relu ⟪y - x₀, v⟫_ℝ) • v := by
      dsimp [T]; rw [add_smul, add_smul, sub_smul]; abel
    have hrelu : |relu ⟪x - x₀, v⟫_ℝ - relu ⟪y - x₀, v⟫_ℝ| ≤
        |⟪x - x₀, v⟫_ℝ - ⟪y - x₀, v⟫_ℝ| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        lipschitzWith_one_relu.dist_le_mul ⟪x - x₀, v⟫_ℝ ⟪y - x₀, v⟫_ℝ
    have hin : |⟪x - x₀, v⟫_ℝ - ⟪y - x₀, v⟫_ℝ| ≤ ‖x - y‖ := by
      have hid : ⟪x - x₀, v⟫_ℝ - ⟪y - x₀, v⟫_ℝ = ⟪x - y, v⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [hid, ← Real.norm_eq_abs]
      simpa only [hv, mul_one] using norm_inner_le_norm (x - y) v
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hsub, norm_smul, hv, mul_one,
      Real.norm_eq_abs]
    exact hrelu.trans hin
  refine ⟨T, hmaps, hlip.lipschitzOnWith, fun x hfx ↦ ?_⟩
  have h1 : x - x₀ = (relu ⟪x - x₀, v⟫_ℝ + 1) • v := by
    calc x - x₀ = T x - x₀ := by rw [hfx]
      _ = (relu ⟪x - x₀, v⟫_ℝ + 1) • v := add_sub_cancel_left _ _
  have h2 : ⟪x - x₀, v⟫_ℝ = relu ⟪x - x₀, v⟫_ℝ + 1 := by
    calc ⟪x - x₀, v⟫_ℝ = ⟪(relu ⟪x - x₀, v⟫_ℝ + 1) • v, v⟫_ℝ := by conv_lhs => rw [h1]
      _ = (relu ⟪x - x₀, v⟫_ℝ + 1) * ⟪v, v⟫_ℝ := real_inner_smul_left _ _ _
      _ = relu ⟪x - x₀, v⟫_ℝ + 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  rw [relu_def] at h2
  linarith [le_max_right 0 ⟪x - x₀, v⟫_ℝ]

private lemma exists_ray_of_unbounded_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hunbdd : ¬ Bornology.IsBounded K) :
    ∃ x₀ ∈ K, ∃ v : H, ‖v‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ K := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hex : ∀ n : ℕ, ∃ y ∈ K, (n : ℝ) + 1 < ‖y - x₀‖ := fun n ↦ by
    by_contra! hle
    exact hunbdd ((isBounded_iff_subset_closedBall x₀).mpr ⟨(n : ℝ) + 1, fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hle y hy⟩)
  choose y hy_mem hy_norm using hex
  have hy_pos : ∀ n : ℕ, 0 < ‖y n - x₀‖ := fun n ↦
    lt_trans (by positivity : (0 : ℝ) < (n : ℝ) + 1) (hy_norm n)
  let u : ℕ → H := fun n ↦ (‖y n - x₀‖⁻¹) • (y n - x₀)
  have hu_sphere : ∀ n : ℕ, u n ∈ sphere (0 : H) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hy_pos n), inv_mul_cancel₀ (hy_pos n).ne']
  obtain ⟨v, hv_sphere, φ, hφ, hu_lim⟩ :=
    (isCompact_sphere (0 : H) 1).isSeqCompact hu_sphere
  refine ⟨x₀, hx₀, v, mem_sphere_zero_iff_norm.mp hv_sphere, fun t ht ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hev_mem : ∀ᶠ k : ℕ in atTop, x₀ + t • u (φ k) ∈ K := by
    filter_upwards [eventually_ge_atTop N] with k hk
    have hφk : (N : ℝ) ≤ φ k := Nat.cast_le.mpr (hk.trans (hφ.id_le k))
    have ht_lt : t < ‖y (φ k) - x₀‖ := by linarith [hy_norm (φ k)]
    let θ : ℝ := t / ‖y (φ k) - x₀‖
    have hθ0 : 0 ≤ θ := div_nonneg ht (hy_pos (φ k)).le
    have hθ1 : θ ≤ 1 := (div_le_one (hy_pos (φ k))).mpr ht_lt.le
    have hcomb : (1 - θ) • x₀ + θ • y (φ k) ∈ K :=
      hK_conv hx₀ (hy_mem (φ k)) (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
    have heq : (1 - θ) • x₀ + θ • y (φ k) = x₀ + t • u (φ k) := by
      dsimp [u, θ]
      rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
      abel
    exact heq ▸ hcomb
  have hlim_ray : Tendsto (fun k ↦ x₀ + t • u (φ k)) atTop (𝓝 (x₀ + t • v)) :=
    (tendsto_const_nhds.add (hu_lim.const_smul t)).congr fun _ ↦ rfl
  exact hK_closed.mem_of_tendsto hlim_ray hev_mem

/-- **Lemma B.1 (Full Fixed-Point Property Characterization on Finite-Dimensional Hilbert Spaces)**:
for a nonempty closed convex subset `K` of a finite-dimensional real inner product space `H`,
every `1`-Lipschitz self-map of `K` has a fixed point in `K` if and only if `K` is bounded. -/
theorem fixedPointProperty_nonexpansive_iff_isBounded_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    (∀ T : H → H, MapsTo T K K → LipschitzOnWith 1 T K → ∃ x ∈ K, T x = x) ↔
      Bornology.IsBounded K := by
  constructor
  · intro hfpp
    by_contra hunbdd
    obtain ⟨x₀, -, v, hv, hray⟩ :=
      exists_ray_of_unbounded_finiteDimensional hK_ne hK_closed hK_conv hunbdd
    obtain ⟨T, hmaps, hlip, hnofix⟩ := exists_nonexpansive_no_fixedPt_of_ray_hilbert hv hray
    obtain ⟨x, -, hfx⟩ := hfpp T hmaps hlip
    exact hnofix x hfx
  · intro hbdd T hmaps hlip
    exact exists_fixedPt_of_nonexpansive_hilbert hK_ne hK_closed hK_conv hbdd hmaps hlip

/-- **Asymptotically nonexpansive self-map predicate (Theorem B.2)**: `T : X → X` is
asymptotically nonexpansive on `D : Set X` if there exists `k : ℕ → ℝ` converging to `1` such
that `dist (T^[n] x) (T^[n] y) ≤ k n * dist x y` for all `n ≥ 1` and `x, y ∈ D`. -/
def IsAsymptoticallyNonexpansive {X : Type*} [PseudoMetricSpace X] (D : Set X) (T : X → X) :
    Prop :=
  ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝 1) ∧
    ∀ n ≥ 1, ∀ x ∈ D, ∀ y ∈ D, dist (T^[n] x) (T^[n] y) ≤ k n * dist x y

lemma isAsymptoticallyNonexpansive_def {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (T : X → X) :
    IsAsymptoticallyNonexpansive D T =
      (∃ k : ℕ → ℝ, Tendsto k atTop (𝓝 1) ∧
        ∀ n ≥ 1, ∀ x ∈ D, ∀ y ∈ D, dist (T^[n] x) (T^[n] y) ≤ k n * dist x y) := rfl

@[simp, grind =]
theorem isAsymptoticallyNonexpansive_iff {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {T : X → X} :
    IsAsymptoticallyNonexpansive D T ↔
      ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝 1) ∧
        ∀ n ≥ 1, ∀ x ∈ D, ∀ y ∈ D, dist (T^[n] x) (T^[n] y) ≤ k n * dist x y := Iff.rfl

/-- Every `1`-Lipschitz self-map of `D` is asymptotically nonexpansive on `D` (with `k n = 1`). -/
theorem IsAsymptoticallyNonexpansive.of_lipschitzOnWith_one {X : Type*} [PseudoMetricSpace X]
    {D : Set X} {T : X → X} (hmaps : MapsTo T D D) (hT : LipschitzOnWith 1 T D) :
    IsAsymptoticallyNonexpansive D T := by
  refine ⟨fun _ ↦ 1, tendsto_const_nhds, fun n _ x hx y hy ↦ ?_⟩
  rw [one_mul]
  suffices ∀ m : ℕ, dist (T^[m] x) (T^[m] y) ≤ dist x y from this n
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep := hT.dist_le_mul _ (hmaps.iterate m hx) _ (hmaps.iterate m hy)
    rw [NNReal.coe_one, one_mul] at hstep
    exact hstep.trans ih

private lemma mem_of_tendsto_toWeakSpace_convex_closed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {x : ℕ → E} {x_star : E} (hx : ∀ m, x m ∈ D)
    (hweak : Tendsto (fun m ↦ toWeakSpace ℝ E (x m)) atTop (𝓝 (toWeakSpace ℝ E x_star))) :
    x_star ∈ D := by
  have hclosed_img : IsClosed (toWeakSpace ℝ E '' D) := by
    rw [← hD_closed.closure_eq, hD_conv.toWeakSpace_closure ℝ]; exact isClosed_closure
  obtain ⟨y, hy, heq⟩ :=
    hclosed_img.mem_of_tendsto hweak (Eventually.of_forall fun m ↦ mem_image_of_mem _ (hx m))
  exact (toWeakSpace ℝ E).injective heq ▸ hy

private lemma tendsto_sub_iterate_zero_of_tendsto_sub_zero {H : Type*} [NormedAddCommGroup H]
    {D : Set H} {T : H → H} (hmaps : MapsTo T D D) {K : ℝ}
    (hlip : ∀ u ∈ D, ∀ v ∈ D, ‖T u - T v‖ ≤ K * ‖u - v‖)
    {x : ℕ → H} (hx : ∀ m, x m ∈ D) (hres : Tendsto (fun m ↦ x m - T (x m)) atTop (𝓝 0))
    (n : ℕ) :
    Tendsto (fun m ↦ x m - T^[n] (x m)) atTop (𝓝 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hres_n := tendsto_zero_iff_norm_tendsto_zero.mp hres
    have hih_n := tendsto_zero_iff_norm_tendsto_zero.mp ih
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa using hres_n.add (hih_n.const_mul K)))
    calc ‖x m - T^[n + 1] (x m)‖
        = ‖(x m - T (x m)) + (T (x m) - T (T^[n] (x m)))‖ := by
          rw [Function.iterate_succ_apply']; congr 1; abel
      _ ≤ ‖x m - T (x m)‖ + ‖T (x m) - T (T^[n] (x m))‖ := norm_add_le _ _
      _ ≤ ‖x m - T (x m)‖ + K * ‖x m - T^[n] (x m)‖ :=
          add_le_add le_rfl (hlip (x m) (hx m) (T^[n] (x m)) (hmaps.iterate n (hx m)))

/-- **Theorem B.2 (Xu's Demiclosedness Principle for Asymptotically Nonexpansive Self-Maps)**:
let `D` be a bounded closed convex subset of a real inner product space `H`, and let `T : H → H`
map `D` into `D` with `IsAsymptoticallyNonexpansive D T`. For any sequence `x : ℕ → H` in `D`
converging weakly to `x_star` with `x m - T (x m) → 0` strongly, `x_star ∈ D` and
`T x_star = x_star`. -/
theorem demiclosed_asymptoticallyNonexpansive_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {T : H → H} (hmaps : MapsTo T D D)
    (hT : IsAsymptoticallyNonexpansive D T) {x : ℕ → H} {x_star : H} (hx : ∀ m, x m ∈ D)
    (hweak : Tendsto (fun m ↦ toWeakSpace ℝ H (x m)) atTop (𝓝 (toWeakSpace ℝ H x_star)))
    (hres : Tendsto (fun m ↦ x m - T (x m)) atTop (𝓝 0)) :
    x_star ∈ D ∧ T x_star = x_star := by
  have hx_star : x_star ∈ D := mem_of_tendsto_toWeakSpace_convex_closed hD_closed hD_conv hx hweak
  obtain ⟨k, hk_lim, hk_lip⟩ := hT
  let K : ℕ → ℝ := fun n ↦ max (k n) 0
  have hK_nn : ∀ n, 0 ≤ K n := fun n ↦ le_max_right _ _
  have hK_lip : ∀ n ≥ 1, ∀ u ∈ D, ∀ v ∈ D, ‖T^[n] u - T^[n] v‖ ≤ K n * ‖u - v‖ :=
    fun n hn u hu v hv ↦ by
      have h1 := hk_lip n hn u hu v hv
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hres_n : ∀ n : ℕ, Tendsto (fun m ↦ ‖x m - T^[n] (x m)‖) atTop (𝓝 0) := fun n ↦
    tendsto_zero_iff_norm_tendsto_zero.mp <|
      tendsto_sub_iterate_zero_of_tendsto_sub_zero hmaps
        (fun u hu v hv ↦ by simpa using hK_lip 1 le_rfl u hu v hv) hx hres n
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall x_star
  let M : ℝ := max R 0
  have hM_nn : 0 ≤ M := le_max_right R 0
  have hx_bound : ∀ m : ℕ, ‖x m - x_star‖ ≤ M := fun m ↦ by
    have hb : dist (x m) x_star ≤ R := mem_closedBall.mp (hR (hx m))
    rw [dist_eq_norm] at hb; exact hb.trans (le_max_left R 0)
  have hiter_sq_le : ∀ n ≥ 1, ‖x_star - T^[n] x_star‖ ^ 2 ≤ max (K n ^ 2 - 1) 0 * M ^ 2 := by
    intro n hn
    let y : H := T^[n] x_star
    have hinner_zero : Tendsto (fun m ↦ ⟪x m - x_star, x_star - y⟫_ℝ) atTop (𝓝 0) := by
      have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
        (innerSL ℝ (x_star - y))
      simp only [innerSL_apply_apply] at hev
      have hsub := hev.sub_const ⟪x_star - y, x_star⟫_ℝ
      rw [sub_self] at hsub
      exact hsub.congr fun m ↦ by rw [← inner_sub_right, real_inner_comm]
    have hlhs : Tendsto (fun m ↦ ‖x_star - y‖ ^ 2 + 2 * ⟪x m - x_star, x_star - y⟫_ℝ)
        atTop (𝓝 (‖x_star - y‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add (hinner_zero.const_mul 2)
    let r : ℕ → ℝ := fun m ↦ ‖x m - T^[n] (x m)‖
    have hrhs : Tendsto
        (fun m ↦ r m ^ 2 + 2 * K n * M * r m + max (K n ^ 2 - 1) 0 * M ^ 2)
        atTop (𝓝 (max (K n ^ 2 - 1) 0 * M ^ 2)) := by
      have hr0 : Tendsto r atTop (𝓝 0) := hres_n n
      simpa using ((hr0.pow 2).add (hr0.const_mul (2 * K n * M))).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦ ?_)
    have hid := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add (x m) x_star y
    have htri : ‖x m - y‖ ≤ r m + K n * ‖x m - x_star‖ := by
      calc ‖x m - y‖ = ‖(x m - T^[n] (x m)) + (T^[n] (x m) - y)‖ := by congr 1; abel
        _ ≤ ‖x m - T^[n] (x m)‖ + ‖T^[n] (x m) - T^[n] x_star‖ := norm_add_le _ _
        _ ≤ r m + K n * ‖x m - x_star‖ :=
            add_le_add le_rfl (hK_lip n hn (x m) (hx m) x_star hx_star)
    have hsq_tri : ‖x m - y‖ ^ 2 ≤
        r m ^ 2 + 2 * r m * (K n * ‖x m - x_star‖) + K n ^ 2 * ‖x m - x_star‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith [show (r m + K n * ‖x m - x_star‖) ^ 2 =
        r m ^ 2 + 2 * r m * (K n * ‖x m - x_star‖) + K n ^ 2 * ‖x m - x_star‖ ^ 2 by ring]
    have hmid : 2 * r m * (K n * ‖x m - x_star‖) ≤ 2 * K n * M * r m := by
      have hr_nn : 0 ≤ r m := norm_nonneg _
      have hKn_nn : 0 ≤ K n := hK_nn n
      calc 2 * r m * (K n * ‖x m - x_star‖) = (2 * K n * r m) * ‖x m - x_star‖ := by ring
        _ ≤ (2 * K n * r m) * M := mul_le_mul_of_nonneg_left (hx_bound m) (by positivity)
        _ = 2 * K n * M * r m := by ring
    have htail : (K n ^ 2 - 1) * ‖x m - x_star‖ ^ 2 ≤ max (K n ^ 2 - 1) 0 * M ^ 2 := by
      calc (K n ^ 2 - 1) * ‖x m - x_star‖ ^ 2
          ≤ max (K n ^ 2 - 1) 0 * ‖x m - x_star‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max (K n ^ 2 - 1) 0 * M ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx_bound m) 2)
              (le_max_right _ _)
    linarith
  have hK_tend : Tendsto K atTop (𝓝 1) := by
    simpa [K] using hk_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hupper_zero : Tendsto (fun n ↦ max (K n ^ 2 - 1) 0 * M ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ K n ^ 2 - 1) atTop (𝓝 (1 ^ 2 - 1)) :=
      (hK_tend.pow 2).sub tendsto_const_nhds
    rw [one_pow, sub_self] at h1
    simpa using (h1.max (tendsto_const_nhds (x := (0 : ℝ)))).mul_const (M ^ 2)
  have hsq_zero : Tendsto (fun n ↦ ‖x_star - T^[n] x_star‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop 1).mono hiter_sq_le) hupper_zero
  have hnorm_zero : Tendsto (fun n ↦ ‖T^[n] x_star - x_star‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [norm_sub_rev, Real.sqrt_sq (norm_nonneg _)]
  have hiter_lim : Tendsto (fun n ↦ T^[n] x_star) atTop (𝓝 x_star) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  have hT_iter_lim₁ : Tendsto (fun n ↦ T (T^[n] x_star)) atTop (𝓝 x_star) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hiter_lim).congr fun n ↦
      Function.iterate_succ_apply' T n x_star
  have hT_iter_lim₂ : Tendsto (fun n ↦ T (T^[n] x_star)) atTop (𝓝 (T x_star)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hnorm_zero.const_mul (K 1)))
    simpa using hK_lip 1 le_rfl (T^[n] x_star) (hmaps.iterate n hx_star) x_star hx_star
  exact ⟨hx_star, tendsto_nhds_unique hT_iter_lim₂ hT_iter_lim₁⟩

/-- **Lemma B.3 (Part 1 — Reich's Inner-Product Limit Lemma)**: for a sequence `S : ℕ → H → H`
of `1`-Lipschitz self-maps of `D ⊆ H` with common fixed points `f₁, f₂ ∈ D` and `x₀ ∈ D`, the
inner products `⟪archIterate S n x₀, f₁ - f₂⟫_ℝ` converge as `n → ∞`. -/
theorem exists_tendsto_inner_archIterate_of_nonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {S : ℕ → H → H} (hmaps : ∀ n, MapsTo (S n) D D)
    (hlip : ∀ n, LipschitzOnWith 1 (S n) D) {x₀ f₁ f₂ : H} (hx₀ : x₀ ∈ D)
    (hf₁ : f₁ ∈ D) (hf₂ : f₂ ∈ D) (hfix₁ : ∀ n, S n f₁ = f₁) (hfix₂ : ∀ n, S n f₂ = f₂) :
    ∃ c : ℝ, Tendsto (fun n ↦ ⟪archIterate S n x₀, f₁ - f₂⟫_ℝ) atTop (𝓝 c) := by
  have hmem : ∀ n, archIterate S n x₀ ∈ D := archIterate_mem_of_mapsTo hmaps hx₀
  have hconv_dist : ∀ {f : H}, f ∈ D → (∀ n, S n f = f) →
      ∃ l : ℝ, Tendsto (fun n ↦ ‖archIterate S n x₀ - f‖ ^ 2) atTop (𝓝 l) := by
    intro f hf hfix
    have hanti : Antitone (fun n ↦ ‖archIterate S n x₀ - f‖) :=
      antitone_nat_of_succ_le fun n ↦ by
        calc ‖archIterate S (n + 1) x₀ - f‖
            = ‖S n (archIterate S n x₀) - S n f‖ := by rw [archIterate_succ, hfix n]
          _ ≤ ‖archIterate S n x₀ - f‖ := by
              simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
                (hlip n).dist_le_mul _ (hmem n) f hf
    have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
    exact ⟨(⨅ n, ‖archIterate S n x₀ - f‖) ^ 2, hlim.pow 2⟩
  obtain ⟨l₁, hl₁⟩ := hconv_dist hf₁ hfix₁
  obtain ⟨l₂, hl₂⟩ := hconv_dist hf₂ hfix₂
  refine ⟨((l₂ - l₁) - (‖f₂‖ ^ 2 - ‖f₁‖ ^ 2)) / 2, ?_⟩
  have hcomb := ((hl₂.sub hl₁).sub_const (‖f₂‖ ^ 2 - ‖f₁‖ ^ 2)).div_const 2
  refine hcomb.congr fun n ↦ ?_
  rw [norm_sub_sq_real (archIterate S n x₀) f₂, norm_sub_sq_real (archIterate S n x₀) f₁,
    inner_sub_right]
  linarith

/-- **Lemma B.3 (Part 2 — Reich's Weak-Limit Orthogonality Lemma)**: under the hypotheses of
`exists_tendsto_inner_archIterate_of_nonexpansive`, any two weak subsequential limits `q₁, q₂`
of `archIterate S · x₀` satisfy `⟪q₁ - q₂, f₁ - f₂⟫_ℝ = 0`. -/
theorem inner_sub_eq_zero_of_weak_subseq_archIterate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {S : ℕ → H → H} (hmaps : ∀ n, MapsTo (S n) D D)
    (hlip : ∀ n, LipschitzOnWith 1 (S n) D) {x₀ f₁ f₂ : H} (hx₀ : x₀ ∈ D)
    (hf₁ : f₁ ∈ D) (hf₂ : f₂ ∈ D) (hfix₁ : ∀ n, S n f₁ = f₁) (hfix₂ : ∀ n, S n f₂ = f₂)
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {q₁ q₂ : H}
    (hq₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (archIterate S (φ k) x₀))
      atTop (𝓝 (toWeakSpace ℝ H q₁)))
    (hq₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (archIterate S (ψ k) x₀))
      atTop (𝓝 (toWeakSpace ℝ H q₂))) :
    ⟪q₁ - q₂, f₁ - f₂⟫_ℝ = 0 := by
  obtain ⟨c, hc⟩ :=
    exists_tendsto_inner_archIterate_of_nonexpansive hmaps hlip hx₀ hf₁ hf₂ hfix₁ hfix₂
  have heval₁ : Tendsto (fun k ↦ ⟪archIterate S (φ k) x₀, f₁ - f₂⟫_ℝ)
      atTop (𝓝 ⟪q₁, f₁ - f₂⟫_ℝ) := by
    have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq₁) (innerSL ℝ (f₁ - f₂))
    simpa only [innerSL_apply_apply, real_inner_comm (f₁ - f₂)] using h
  have heval₂ : Tendsto (fun k ↦ ⟪archIterate S (ψ k) x₀, f₁ - f₂⟫_ℝ)
      atTop (𝓝 ⟪q₂, f₁ - f₂⟫_ℝ) := by
    have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq₂) (innerSL ℝ (f₁ - f₂))
    simpa only [innerSL_apply_apply, real_inner_comm (f₁ - f₂)] using h
  have hc₁ : ⟪q₁, f₁ - f₂⟫_ℝ = c := tendsto_nhds_unique heval₁ (hc.comp hφ.tendsto_atTop)
  have hc₂ : ⟪q₂, f₁ - f₂⟫_ℝ = c := tendsto_nhds_unique heval₂ (hc.comp hψ.tendsto_atTop)
  rw [inner_sub_left, hc₁, hc₂, sub_self]

/-- **Lemma B.4 (Tan–Xu Quasi-Fejér Scalar Inequality)**: if `a, b, c : ℕ → ℝ` are nonnegative
sequences satisfying `a (n + 1) ≤ (1 + b n) * a n + c n` with `Summable b` and `Summable c`,
then `a` converges to a nonnegative limit `L`, and if `liminf a atTop = 0`, then `a → 0`. -/
theorem tan_xu_quasi_fejer {a b c : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (hrec : ∀ n, a (n + 1) ≤ (1 + b n) * a n + c n)
    (hb_sum : Summable b) (hc_sum : Summable c) :
    (∃ L ≥ 0, Tendsto a atTop (𝓝 L)) ∧ (liminf a atTop = 0 → Tendsto a atTop (𝓝 0)) := by
  have hrec0 : ∀ n, a (n + 1) ≤ (1 + b n) * a n - (0 : ℕ → ℝ) n + c n := fun n ↦ by
    simpa using hrec n
  obtain ⟨L, hL_nn, hL_lim⟩ :=
    robbins_siegmund_exists_tendsto ha hb (fun _ ↦ le_rfl) hc hrec0 hb_sum hc_sum
  refine ⟨⟨L, hL_nn, hL_lim⟩, fun hliminf ↦ ?_⟩
  have hL_eq : L = 0 := by rw [← hL_lim.liminf_eq, hliminf]
  exact hL_eq ▸ hL_lim

end AppendixB1

/-! ### 2. Section 5.1 & Appendix B.3.1: Single-Operator Limit Architecture -/

section SingleOperatorLimitArchitecture

/-- **Strict contraction single-operator limit architecture (`lipNumber D T < 1`)**:
for a Lipschitz self-map `T` of a nonempty closed subset `D` of a complete metric space `M` with
`lipNumber D T < 1`, there exists a unique fixed point `f_star ∈ D` such that
`HasLimitOperator D (fun _ ↦ T) (fun _ ↦ f_star)` holds. -/
theorem existsUnique_hasLimitArchitecture_const_of_lipNumber_lt_one
    {M : Type*} [MetricSpace M] [CompleteSpace M] {D : Set M}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) {T : M → M}
    (hT : IsLipschitzSelfMap D T) (hlip : lipNumber D T < 1) :
    ∃! f_star : M, f_star ∈ D ∧ T f_star = f_star ∧
      HasLimitOperator D (fun _ ↦ T) (fun _ ↦ f_star) := by
  obtain ⟨f_star, ⟨hf_mem, hf_fix, hf_lim⟩, hf_uniq⟩ :=
    existsUnique_fixedPt_of_lipNumber_lt_one hD_ne hD_closed hT hlip
  refine ⟨f_star, ⟨hf_mem, hf_fix, fun x hx ↦ ?_⟩, fun y ⟨hy_mem, hy_fix, hy_op⟩ ↦ ?_⟩
  · rw [hasLimitArchitecture_iff]; simpa only [archIterate_const] using hf_lim x hx
  · refine hf_uniq y ⟨hy_mem, hy_fix, fun x hx ↦ ?_⟩
    simpa only [hasLimitArchitecture_iff, archIterate_const] using hy_op x hx

/-- Uniform convergence of `archIterate (fun _ ↦ T) L` on bounded closed `D` when
`lipNumber D T < 1`. -/
theorem hasLimitOperator_const_uniform_of_lipNumber_lt_one
    {M : Type*} [MetricSpace M] [CompleteSpace M] {D : Set M}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_bdd : Bornology.IsBounded D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) (hlip : lipNumber D T < 1) :
    ∃ f_star ∈ D, T f_star = f_star ∧
      HasLimitOperator D (fun _ ↦ T) (fun _ ↦ f_star) ∧
      TendstoUniformlyOn (fun L x ↦ archIterate (fun _ ↦ T) L x) (fun _ ↦ f_star) atTop D := by
  obtain ⟨f_star, hf_mem, hf_fix, hunif⟩ :=
    tendstoUniformlyOn_iterate_of_lipNumber_lt_one hD_ne hD_closed hD_bdd hT hlip
  have hunif' : TendstoUniformlyOn (fun L x ↦ archIterate (fun _ ↦ T) L x)
      (fun _ ↦ f_star) atTop D := by simpa only [archIterate_const] using hunif
  exact ⟨f_star, hf_mem, hf_fix, fun _ hx ↦ hunif'.tendsto_at hx, hunif'⟩

/-- Domain-restricted `γ`-strong quasi-nonexpansiveness of `T : H → H` on `D : Set H`:
for every `x ∈ D` and every fixed point `y ∈ D` (`T y = y`),
`‖T x - y‖ ^ 2 + γ * ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
def IsStronglyQuasiNonexpansiveOn {H : Type*} [SeminormedAddCommGroup H]
    (γ : ℝ) (D : Set H) (T : H → H) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, T y = y → ‖T x - y‖ ^ 2 + γ * ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2

lemma isStronglyQuasiNonexpansiveOn_def {H : Type*} [SeminormedAddCommGroup H]
    (γ : ℝ) (D : Set H) (T : H → H) :
    IsStronglyQuasiNonexpansiveOn γ D T =
      (∀ x ∈ D, ∀ y ∈ D, T y = y → ‖T x - y‖ ^ 2 + γ * ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2) := rfl

@[simp, grind =]
theorem isStronglyQuasiNonexpansiveOn_iff {H : Type*} [SeminormedAddCommGroup H]
    {γ : ℝ} {D : Set H} {T : H → H} :
    IsStronglyQuasiNonexpansiveOn γ D T ↔
      ∀ x ∈ D, ∀ y ∈ D, T y = y → ‖T x - y‖ ^ 2 + γ * ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := Iff.rfl

/-- Any globally `γ`-strongly quasi-nonexpansive operator satisfies
`IsStronglyQuasiNonexpansiveOn γ D T` on every subset `D`. -/
theorem IsStronglyQuasiNonexpansiveOn.of_global {H : Type*} [SeminormedAddCommGroup H]
    {γ : ℝ} {T : H → H} (hT : MonotoneOperator.IsStronglyQuasiNonexpansive γ T) (D : Set H) :
    IsStronglyQuasiNonexpansiveOn γ D T :=
  fun x _ y _ hy ↦ hT x y hy

/-- Every `α`-averaged self-map `T x = (1 - α) • x + α • S x` (`α ∈ (0, 1)`) of a convex subset
`D` of a real inner product space with `LipschitzOnWith 1 S D` maps `D` into `D`, is `1`-Lipschitz
on `D`, shares the same fixed points on `D` as `S`, and satisfies
`IsStronglyQuasiNonexpansiveOn ((1 - α) / α) D T` with `(1 - α) / α > 0`. -/
theorem isStronglyQuasiNonexpansiveOn_of_averagedOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} (hD_conv : Convex ℝ D) {α : ℝ} (hα : α ∈ Ioo 0 1)
    {S T : H → H} (hS_maps : MapsTo S D D) (hS_lip : LipschitzOnWith 1 S D)
    (hT_eq : ∀ x ∈ D, T x = (1 - α) • x + α • S x) :
    0 < (1 - α) / α ∧ MapsTo T D D ∧ LipschitzOnWith 1 T D ∧
      (∀ y ∈ D, T y = y ↔ S y = y) ∧
      IsStronglyQuasiNonexpansiveOn ((1 - α) / α) D T := by
  have hγ_pos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα.2) hα.1
  have hT_maps : MapsTo T D D := fun x hx ↦ by
    rw [hT_eq x hx]
    exact hD_conv hx (hS_maps hx) (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
  have hT_lip : LipschitzOnWith 1 T D := by
    rw [lipschitzOnWith_iff_dist_le_mul, NNReal.coe_one]
    intro x hx y hy
    rw [one_mul, dist_eq_norm, dist_eq_norm, hT_eq x hx, hT_eq y hy]
    have hrew : ((1 - α) • x + α • S x) - ((1 - α) • y + α • S y) =
        (1 - α) • (x - y) + α • (S x - S y) := by rw [smul_sub, smul_sub]; abel
    have hS_xy : ‖S x - S y‖ ≤ ‖x - y‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hS_lip.dist_le_mul x hx y hy
    rw [hrew]
    calc ‖(1 - α) • (x - y) + α • (S x - S y)‖
        ≤ ‖(1 - α) • (x - y)‖ + ‖α • (S x - S y)‖ := norm_add_le _ _
      _ = (1 - α) * ‖x - y‖ + α * ‖S x - S y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα.2.le),
            Real.norm_of_nonneg hα.1.le]
      _ ≤ (1 - α) * ‖x - y‖ + α * ‖x - y‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_xy hα.1.le)
      _ = ‖x - y‖ := by ring
  have hfix_iff : ∀ y ∈ D, T y = y ↔ S y = y := fun y hy ↦ by
    rw [hT_eq y hy]; constructor
    · intro h
      have h1 : α • (S y - y) = 0 := by
        calc α • (S y - y) = ((1 - α) • y + α • S y) - y := by
              rw [smul_sub, sub_smul, one_smul]; abel
          _ = 0 := sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hα.1.ne')
    · intro h; rw [h, sub_smul, one_smul, sub_add_cancel]
  refine ⟨hγ_pos, hT_maps, hT_lip, hfix_iff, fun x hx y hy hTy ↦ ?_⟩
  have hSy : S y = y := (hfix_iff y hy).mp hTy
  have hsub : T x - y = (1 - α) • (x - y) + α • (S x - S y) := by
    rw [hT_eq x hx, hSy, smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hdiff_S : (x - y) - (S x - S y) = α⁻¹ • (x - T x) := by
    have h1 : x - T x = α • (x - S x) := by
      rw [hT_eq x hx, sub_smul, one_smul, smul_sub]; abel
    rw [hSy, show (x - y) - (S x - y) = x - S x by abel, h1, inv_smul_smul₀ hα.1.ne']
  have hS_xy : ‖S x - S y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hS_lip.dist_le_mul x hx y hy
  have hnorm_inv : ‖α⁻¹ • (x - T x)‖ ^ 2 = α⁻¹ ^ 2 * ‖x - T x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hα.1]
  have hcoeff : α * (1 - α) * α⁻¹ ^ 2 = (1 - α) / α := by field_simp [hα.1.ne']
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff_S, hnorm_inv]
  linarith [mul_le_mul_of_nonneg_left hS_xy hα.1.le,
    show α * (1 - α) * (α⁻¹ ^ 2 * ‖x - T x‖ ^ 2) = ((1 - α) / α) * ‖x - T x‖ ^ 2 by
      rw [← mul_assoc, hcoeff]]

/-- Fejér monotonicity and asymptotic regularity (`T^[L] x - T (T^[L] x) → 0`) for a
`1`-Lipschitz, `γ`-strongly quasi-nonexpansive (`γ > 0`) self-map `T` of a nonempty bounded
closed convex Hilbert subset `D`. -/
theorem tendsto_sub_iterate_zero_of_sqne_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {T : H → H} (hmaps : MapsTo T D D) (hT_lip : LipschitzOnWith 1 T D)
    {γ : ℝ} (hγ : 0 < γ) (hsqne : IsStronglyQuasiNonexpansiveOn γ D T) :
    {z ∈ D | T z = z}.Nonempty ∧
      ∀ x ∈ D, Metric.IsFejerMonotone {z ∈ D | T z = z} (fun L ↦ T^[L] x) ∧
        Tendsto (fun L ↦ T^[L] x - T (T^[L] x)) atTop (𝓝 0) := by
  have hfix_ne : {z ∈ D | T z = z}.Nonempty := by
    obtain ⟨z, hzD, hzfix⟩ :=
      exists_fixedPt_of_nonexpansive_hilbert hD_ne hD_closed hD_conv hD_bdd hmaps hT_lip
    exact ⟨z, hzD, hzfix⟩
  refine ⟨hfix_ne, fun x hx ↦ ?_⟩
  have hx_mem : ∀ L : ℕ, T^[L] x ∈ D := fun L ↦ hmaps.iterate L hx
  have hfejer : Metric.IsFejerMonotone {z ∈ D | T z = z} (fun L ↦ T^[L] x) := by
    rw [Metric.isFejerMonotone_iff]
    rintro z ⟨hzD, hzfix⟩ L
    rw [Function.iterate_succ_apply', dist_eq_norm, dist_eq_norm]
    calc ‖T (T^[L] x) - z‖ = ‖T (T^[L] x) - T z‖ := by rw [hzfix]
      _ ≤ ‖T^[L] x - z‖ := by
          simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
            hT_lip.dist_le_mul (T^[L] x) (hx_mem L) z hzD
  obtain ⟨z₀, hz₀D, hz₀fix⟩ := hfix_ne
  have hsum_le : ∀ K : ℕ,
      ∑ L ∈ Finset.range K, γ * ‖T^[L] x - T (T^[L] x)‖ ^ 2 ≤ ‖x - z₀‖ ^ 2 := fun K ↦ by
    calc ∑ L ∈ Finset.range K, γ * ‖T^[L] x - T (T^[L] x)‖ ^ 2
        ≤ ∑ L ∈ Finset.range K, (‖T^[L] x - z₀‖ ^ 2 - ‖T^[L + 1] x - z₀‖ ^ 2) := by
          refine Finset.sum_le_sum fun L _ ↦ ?_
          rw [Function.iterate_succ_apply']
          linarith [hsqne (T^[L] x) (hx_mem L) z₀ hz₀D hz₀fix]
      _ = ‖T^[0] x - z₀‖ ^ 2 - ‖T^[K] x - z₀‖ ^ 2 :=
          Finset.sum_range_sub' (fun L ↦ ‖T^[L] x - z₀‖ ^ 2) K
      _ ≤ ‖x - z₀‖ ^ 2 := by
          rw [Function.iterate_zero_apply]; linarith [sq_nonneg ‖T^[K] x - z₀‖]
  have hsummable : Summable (fun L ↦ γ * ‖T^[L] x - T (T^[L] x)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ mul_nonneg hγ.le (sq_nonneg _)) hsum_le
  have hsq_zero : Tendsto (fun L ↦ ‖T^[L] x - T (T^[L] x)‖ ^ 2) atTop (𝓝 0) := by
    have hm := hsummable.tendsto_atTop_zero.const_mul γ⁻¹
    rw [mul_zero] at hm; exact hm.congr fun _ ↦ inv_mul_cancel_left₀ hγ.ne' _
  have hnorm_zero : Tendsto (fun L ↦ ‖T^[L] x - T (T^[L] x)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hfejer, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero⟩

/-- **Weak single-operator limit architecture on general real Hilbert spaces**:
if `D` is a nonempty bounded closed convex subset of a complete real inner product space `H`,
`T : H → H` maps `D` into `D` with `LipschitzOnWith 1 T D`, and
`IsStronglyQuasiNonexpansiveOn γ D T` with `γ > 0`, then for every `x ∈ D` the orbit
`archIterate (fun _ ↦ T) L x = T^[L] x` converges weakly to a unique fixed point
`z ∈ D ∩ Fix(T)`. -/
theorem existsUnique_weak_limit_iterate_of_sqne_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {T : H → H} (hmaps : MapsTo T D D) (hT_lip : LipschitzOnWith 1 T D)
    {γ : ℝ} (hγ : 0 < γ) (hsqne : IsStronglyQuasiNonexpansiveOn γ D T)
    {x : H} (hx : x ∈ D) :
    ∃! z : H, (z ∈ D ∧ T z = z) ∧
      Tendsto (fun L ↦ toWeakSpace ℝ H (archIterate (fun _ ↦ T) L x))
        atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨hfix_ne, hprops⟩ :=
    tendsto_sub_iterate_zero_of_sqne_hilbert hD_ne hD_closed hD_conv hD_bdd hmaps hT_lip hγ hsqne
  obtain ⟨hfejer, hres⟩ := hprops x hx
  have han : IsAsymptoticallyNonexpansive D T :=
    IsAsymptoticallyNonexpansive.of_lipschitzOnWith_one hmaps hT_lip
  have hopial := hfejer.existsUnique_mem_and_tendsto_toWeakSpace hfix_ne fun φ hφ z hz_weak ↦
    demiclosed_asymptoticallyNonexpansive_hilbert hD_closed hD_conv hD_bdd hmaps han
      (fun k ↦ hmaps.iterate (φ k) hx) hz_weak (hres.comp hφ.tendsto_atTop)
  simpa only [archIterate_const, Set.mem_ofPred_eq] using hopial

/-- **Strong single-operator limit architecture on compact convex Hilbert domains**:
when `D` is nonempty, compact, and convex in a complete real inner product space `H`, any
`1`-Lipschitz, `γ`-strongly quasi-nonexpansive (`γ > 0`) self-map `T` of `D` admits a strong
limit operator `T_star : H → H` mapping `D` into `D ∩ Fix(T)` such that
`HasLimitOperator D (fun _ ↦ T) T_star`. -/
theorem hasLimitOperator_const_of_sqne_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} (hD_ne : D.Nonempty)
    (hD_compact : IsCompact D) (hD_conv : Convex ℝ D)
    {T : H → H} (hmaps : MapsTo T D D) (hT_lip : LipschitzOnWith 1 T D)
    {γ : ℝ} (hγ : 0 < γ) (hsqne : IsStronglyQuasiNonexpansiveOn γ D T) :
    ∃ T_star : H → H, (∀ x ∈ D, T_star x ∈ D ∧ T (T_star x) = T_star x) ∧
      HasLimitOperator D (fun _ ↦ T) T_star := by
  have hstrong : ∀ x ∈ D, ∃ z : H, (z ∈ D ∧ T z = z) ∧
      HasLimitArchitecture (fun _ ↦ T) x z := fun x hx ↦ by
    obtain ⟨z, ⟨hz_fix, hz_weak⟩, -⟩ :=
      existsUnique_weak_limit_iterate_of_sqne_hilbert hD_ne hD_compact.isClosed hD_conv
        hD_compact.isBounded hmaps hT_lip hγ hsqne hx
    have hmem : ∀ᶠ L : ℕ in atTop, archIterate (fun _ ↦ T) L x ∈ D :=
      Eventually.of_forall fun L ↦ by rw [archIterate_const]; exact hmaps.iterate L hx
    exact ⟨z, hz_fix, TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hD_compact hmem hz_weak⟩
  classical
  let T_star : H → H := fun x ↦ if hx : x ∈ D then (hstrong x hx).choose else x
  refine ⟨T_star, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [T_star, hx, ↓reduceDIte]; exact (hstrong x hx).choose_spec.1
  · simp only [T_star, hx, ↓reduceDIte]; exact (hstrong x hx).choose_spec.2

/-- **Sharp Theorem 1 / Theorem B.6 on finite-dimensional real Hilbert spaces**:
for a nonempty bounded closed convex subset `D` of a finite-dimensional real Hilbert space `H`
and a Lipschitz self-map `T` of `D` with `lubLip D T ≤ 1` and `IsStronglyQuasiNonexpansiveOn γ D T`
(`γ > 0`), `archIterate (fun _ ↦ T) L` converges pointwise in norm on `D` to a fixed-point
limit operator `T_star`. -/
theorem hasLimitOperator_const_of_sqne_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {D : Set H} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {T : H → H} (hT : IsLipschitzSelfMap D T) (hlub : lubLip D T ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) (hsqne : IsStronglyQuasiNonexpansiveOn γ D T) :
    ∃ T_star : H → H, (∀ x ∈ D, T_star x ∈ D ∧ T (T_star x) = T_star x) ∧
      HasLimitOperator D (fun _ ↦ T) T_star := by
  have hlip1 : LipschitzOnWith 1 T D := by
    rw [lipschitzOnWith_iff_dist_le_mul, NNReal.coe_one]
    exact (lubLip_le_iff hT.2 zero_le_one).mp hlub
  exact hasLimitOperator_const_of_sqne_isCompact hD_ne
    (Metric.isCompact_of_isClosed_isBounded hD_closed hD_bdd) hD_conv hT.1 hlip1 hγ hsqne

/-- Specialization of `hasLimitOperator_const_of_sqne_finiteDimensional` to `α`-averaged
nonexpansive self-maps `T x = (1 - α) • x + α • S x` (`α ∈ (0, 1)`, `lubLip D S ≤ 1`). -/
theorem hasLimitOperator_const_of_averaged_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {D : Set H} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {α : ℝ} (hα : α ∈ Ioo 0 1) {S T : H → H} (hS : IsLipschitzSelfMap D S)
    (hlub_S : lubLip D S ≤ 1) (hT_eq : ∀ x ∈ D, T x = (1 - α) • x + α • S x) :
    ∃ T_star : H → H,
      (∀ x ∈ D, T_star x ∈ D ∧ T (T_star x) = T_star x ∧ S (T_star x) = T_star x) ∧
      HasLimitOperator D (fun _ ↦ T) T_star := by
  have hS_lip1 : LipschitzOnWith 1 S D := by
    rw [lipschitzOnWith_iff_dist_le_mul, NNReal.coe_one]
    exact (lubLip_le_iff hS.2 zero_le_one).mp hlub_S
  obtain ⟨hγ_pos, hT_maps, hT_lip1, hfix_iff, hsqne⟩ :=
    isStronglyQuasiNonexpansiveOn_of_averagedOn hD_conv hα hS.1 hS_lip1 hT_eq
  obtain ⟨T_star, hT_star_fix, hlim⟩ :=
    hasLimitOperator_const_of_sqne_isCompact hD_ne
      (Metric.isCompact_of_isClosed_isBounded hD_closed hD_bdd) hD_conv hT_maps hT_lip1 hγ_pos hsqne
  refine ⟨T_star, fun x hx ↦ ?_, hlim⟩
  obtain ⟨hmem, hfixT⟩ := hT_star_fix x hx
  exact ⟨hmem, hfixT, (hfix_iff (T_star x) hmem).mp hfixT⟩

/-- Invariance of `ker P` under a commuting real continuous linear endomorphism `A`. -/
theorem mem_ker_of_comm_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A P : E →L[ℝ] E} (hcomm : A * P = P * A) {x : E} (hx : x ∈ LinearMap.ker P.toLinearMap) :
    A x ∈ LinearMap.ker P.toLinearMap := by
  rw [LinearMap.mem_ker] at hx ⊢
  change (P * A) x = 0
  rw [← hcomm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  change A (P.toLinearMap x) = 0
  rw [hx, map_zero]

/-- **Linear spectral limit-architecture theorem (sufficiency)**: for continuous linear operators
`A, P : E →L[ℝ] E` on a real normed space `E` where `P` is a bounded projection (`P * P = P`)
commuting with `A` (`A * P = P * A`), `A * P = P` (semisimple eigenvalue `1`), and `A|_ker P` has
spectral radius `< 1`, `A ^ L → P` in operator norm and
`HasLimitOperator Set.univ (fun _ ↦ (A : E → E)) P` holds. -/
theorem hasLimitOperator_linear_of_semisimple_projection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A P : E →L[ℝ] E) (hP : P * P = P) (hcomm : A * P = P * A)
    (hAP : A * P = P)
    (hN_rho : opSpectralRadius
      ((A.comp (LinearMap.ker P.toLinearMap).subtypeL).codRestrict
        (LinearMap.ker P.toLinearMap)
        (fun x ↦ mem_ker_of_comm_mul_real hcomm x.2)) < 1) :
    Tendsto (fun L : ℕ ↦ A ^ L) atTop (𝓝 P) ∧
      HasLimitOperator Set.univ (fun _ ↦ (A : E → E)) P := by
  let N := LinearMap.ker P.toLinearMap
  let A_N : N →L[ℝ] N :=
    (A.comp N.subtypeL).codRestrict N fun x ↦ mem_ker_of_comm_mul_real hcomm x.2
  let Q_N : E →L[ℝ] N := (1 - P).codRestrict N fun x ↦ by
    have hPx : P (P x) = P x := by
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun hP x
    change P (x - P x) = 0
    rw [P.map_sub, hPx, sub_self]
  have hpow_ker : ∀ L : ℕ, ∀ x : E, (A ^ L * (1 - P)) x = (A_N ^ L) (Q_N x) := by
    intro L x; induction L with
    | zero => rfl
    | succ L ih =>
      rw [pow_succ', mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; rfl
  have hpow_P : ∀ L : ℕ, 1 ≤ L → A ^ L * P = P := by
    intro L hL; induction L with
    | zero => omega
    | succ L ih =>
      rcases eq_or_ne L 0 with rfl | hL0
      · simpa using hAP
      · rw [pow_succ', mul_assoc, ih (Nat.pos_of_ne_zero hL0), hAP]
  have hnorm_le : ∀ L : ℕ, 1 ≤ L → ‖A ^ L - P‖ ≤ ‖A_N ^ L‖ * ‖1 - P‖ := fun L hL ↦ by
    have heq : A ^ L - P = A ^ L * (1 - P) := by rw [mul_sub, mul_one, hpow_P L hL]
    rw [heq]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun x ↦ ?_
    rw [hpow_ker L x]
    calc ‖((A_N ^ L) (Q_N x) : E)‖
        ≤ ‖A_N ^ L‖ * ‖Q_N x‖ := (A_N ^ L).le_opNorm _
      _ = ‖A_N ^ L‖ * ‖(1 - P) x‖ := rfl
      _ ≤ ‖A_N ^ L‖ * (‖1 - P‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((1 - P).le_opNorm x) (norm_nonneg _)
      _ = (‖A_N ^ L‖ * ‖1 - P‖) * ‖x‖ := (mul_assoc _ _ _).symm
  have htend_rhs : Tendsto (fun L : ℕ ↦ ‖A_N ^ L‖ * ‖1 - P‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_norm_pow_zero_of_opSpectralRadius_lt_one A_N hN_rho).mul_const ‖1 - P‖
  have hop_tend : Tendsto (fun L : ℕ ↦ A ^ L) atTop (𝓝 P) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop 1).mono hnorm_le) htend_rhs
  refine ⟨hop_tend, fun x _ ↦ ?_⟩
  rw [hasLimitArchitecture_iff]
  have heval : Tendsto (fun L : ℕ ↦ (A ^ L) x) atTop (𝓝 (P x)) :=
    ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto P).comp hop_tend
  refine heval.congr fun L ↦ ?_
  rw [archIterate_const]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      Function.iterate_succ_apply']

/-- **Linear spectral limit-architecture necessity (Banach–Steinhaus)**: if `A : E →L[ℝ] E` is a
continuous linear operator on a real Banach space `E` such that every `x : E` admits a limit
architecture `A^[L] x → y`, then `opSpectralRadius A ≤ 1` and `lipNumber Set.univ A ≤ 1`. -/
theorem opSpectralRadius_le_one_of_forall_hasLimitArchitecture
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (hlim : ∀ x : E, ∃ y : E, HasLimitArchitecture (fun _ ↦ (A : E → E)) x y) :
    opSpectralRadius A ≤ 1 ∧ lipNumber Set.univ (A : E → E) ≤ 1 := by
  have hiter_eq : ∀ (L : ℕ) (x : E), (A ^ L) x = archIterate (fun _ ↦ (A : E → E)) L x := by
    intro L x; rw [archIterate_const]
    induction L with
    | zero => simp
    | succ L ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        Function.iterate_succ_apply']
  have hpt_bdd : ∀ x : E, ∃ C : ℝ, ∀ L : ℕ, ‖(A ^ L) x‖ ≤ C := fun x ↦ by
    obtain ⟨y, hy⟩ := hlim x
    have htend : Tendsto (fun L : ℕ ↦ (A ^ L) x) atTop (𝓝 y) :=
      hy.congr fun L ↦ (hiter_eq L x).symm
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ htend)
    exact ⟨C, fun L ↦ hC _ (mem_range_self L)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun L : ℕ ↦ A ^ L) hpt_bdd
  have hT : IsLipschitzSelfMap Set.univ (A : E → E) := ⟨mapsTo_univ _ _, isLipschitzOn_clm _ A⟩
  have hlip_le : lipNumber Set.univ (A : E → E) ≤ 1 := by
    refine lipNumber_le_of_bound (C := C) hT zero_le_one fun n _ ↦ ?_
    have hpow : ((A : E → E)^[n]) = ((A ^ n : E →L[ℝ] E) : E → E) := by
      ext x; rw [hiter_eq n x, archIterate_const]
    rw [hpow, lubLip_univ_clm, one_pow, mul_one]; exact hC n
  exact ⟨(opSpectralRadius_eq_lipNumber_univ A).trans_le hlip_le, hlip_le⟩

/-! ### 3. Source Discrepancy Counterexamples for Theorem 1 / Theorem B.6 / Theorem B.7 -/

/-- **Counterexample to sufficiency at `lipNumber D T = 1` without damping / peripheral spectrum
control (`\label{th1a}`, `\label{thlip}`)**: on `D = [-1, 1]`, `T(x) = -x` satisfies
`IsLipschitzSelfMap D T`, `T 0 = 0`, `lubLip D T = 1`, and `lipNumber D T = 1`, yet at
`f₀ = 1 ∈ D` the iterates `(-1)^L` diverge. -/
theorem counterexample_thm1_sufficiency_reflection :
    let D : Set ℝ := Icc (-1) 1
    let T : ℝ → ℝ := fun x ↦ -x
    D.Nonempty ∧ IsCompact D ∧ IsClosed D ∧ Convex ℝ D ∧
      IsLipschitzSelfMap D T ∧ (0 : ℝ) ∈ D ∧ T 0 = 0 ∧
      lubLip D T = 1 ∧ lipNumber D T = 1 ∧
      (1 : ℝ) ∈ D ∧ ¬ ∃ y : ℝ, HasLimitArchitecture (fun _ ↦ T) 1 y := by
  dsimp only
  let D : Set ℝ := Icc (-1) 1
  let T : ℝ → ℝ := fun x ↦ -x
  have h0_mem : (0 : ℝ) ∈ D := mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have h1_mem : (1 : ℝ) ∈ D := mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have hD_nt : D.Nontrivial := ⟨-1, mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 1, h1_mem, by norm_num⟩
  have hmaps : MapsTo T D D := fun x hx ↦
    mem_Icc.mpr ⟨by linarith [(mem_Icc.mp hx).2], by linarith [(mem_Icc.mp hx).1]⟩
  have hT_lip : IsLipschitzSelfMap D T := ⟨hmaps, ⟨1, LipschitzWith.id.neg.lipschitzOnWith⟩⟩
  have hlub : lubLip D T = 1 := by
    have hneg : T = -(id : ℝ → ℝ) := rfl
    rw [hneg, lubLip_neg, lubLip_id hD_nt]
  have hiter_eq : ∀ n : ℕ, (T^[n]) = ((-1 : ℝ) ^ n) • (id : ℝ → ℝ) := fun n ↦ by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x
      rw [Function.iterate_succ_apply', ih, Pi.smul_apply, id_eq, smul_eq_mul, Pi.smul_apply,
        id_eq, smul_eq_mul, pow_succ']
      dsimp [T]; ring
  have hlub_n : ∀ n : ℕ, lubLip D (T^[n]) = 1 := fun n ↦ by
    rw [hiter_eq n, lubLip_smul, lubLip_id hD_nt, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hlip_num : lipNumber D T = 1 := by
    rw [lipNumber_def]
    have hconst : (fun n : ℕ+ ↦ (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ))) = fun _ ↦ 1 := by
      ext n; rw [hlub_n, Real.one_rpow]
    rw [hconst, ciInf_const]
  refine ⟨⟨0, h0_mem⟩, isCompact_Icc, isClosed_Icc, convex_Icc (-1) 1, hT_lip, h0_mem, neg_zero,
    hlub, hlip_num, h1_mem, ?_⟩
  rintro ⟨y, hy⟩
  rw [hasLimitArchitecture_iff] at hy
  have hy' : Tendsto (fun L : ℕ ↦ (-1 : ℝ) ^ L) atTop (𝓝 y) :=
    hy.congr fun L ↦ by rw [archIterate_const, hiter_eq L]; simp
  have heven : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) atTop (𝓝 y) :=
    hy'.comp (show StrictMono fun k : ℕ ↦ 2 * k from fun _ _ h ↦ by dsimp only; omega).tendsto_atTop
  have hodd : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 y) :=
    hy'.comp
      (show StrictMono fun k : ℕ ↦ 2 * k + 1 from fun _ _ h ↦ by dsimp only; omega).tendsto_atTop
  have heven1 : (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) = fun _ ↦ 1 := by ext k; rw [pow_mul]; norm_num
  have hodd1 : (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) = fun _ ↦ -1 := by
    ext k; rw [pow_add, pow_mul]; norm_num
  rw [heven1] at heven; rw [hodd1] at hodd
  have hy1 : y = 1 := tendsto_nhds_unique heven tendsto_const_nhds
  have hy_neg1 : y = -1 := tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

private lemma lubLip_Icc_zero_one_pow (m : ℕ) :
    lubLip (Icc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ m) = (m : ℝ) := by
  let D : Set ℝ := Icc 0 1
  have hlip_bound : ∀ x ∈ D, ∀ y ∈ D, dist (x ^ m) (y ^ m) ≤ (m : ℝ) * dist x y := by
    intro x hx y hy
    rw [mem_Icc] at hx hy
    rw [Real.dist_eq, Real.dist_eq, ← geom_sum₂_mul x y m, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (x - y))
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg hy.1 _)
    rw [abs_of_nonneg hsum_nn]
    calc ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)
        ≤ ∑ _ ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [pow_nonneg hx.1 i, pow_le_one₀ hx.1 hx.2 (n := i),
              pow_nonneg hy.1 (m - 1 - i), pow_le_one₀ hy.1 hy.2 (n := m - 1 - i)]
      _ = (m : ℝ) := by simp
  have hupper : lubLip D (fun t : ℝ ↦ t ^ m) ≤ (m : ℝ) :=
    lubLip_le_of_forall (Nat.cast_nonneg m) hlip_bound
  have hisLip : IsLipschitzOn D (fun t : ℝ ↦ t ^ m) :=
    (isLipschitzOn_iff_exists_real D _).mpr ⟨(m : ℝ), Nat.cast_nonneg m, hlip_bound⟩
  let u : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hu_mem : ∀ k : ℕ, u k ∈ D ∧ u k < 1 := fun k ↦ by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk2
    exact ⟨mem_Icc.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  have hlow_k : ∀ k : ℕ, (m : ℝ) * (u k) ^ (m - 1) ≤ lubLip D (fun t : ℝ ↦ t ^ m) := fun k ↦ by
    obtain ⟨huD, hult⟩ := hu_mem k
    have hu0 : 0 ≤ u k := (mem_Icc.mp huD).1
    have hd_pos : 0 < dist (1 : ℝ) (u k) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hult)]; linarith
    refine le_lubLip_of_mul_dist_le hisLip (mem_Icc.mpr ⟨(zero_le_one : (0 : ℝ) ≤ 1), le_rfl⟩)
      huD hd_pos ?_
    rw [Real.dist_eq, Real.dist_eq, one_pow, abs_of_pos (sub_pos.mpr hult),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hu0 hult.le))]
    have hgeom := (geom_sum₂_mul (1 : ℝ) (u k) m).symm
    simp only [one_pow, one_mul] at hgeom
    rw [hgeom]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hult.le)
    calc (m : ℝ) * (u k) ^ (m - 1)
        = ∑ _ ∈ Finset.range m, (u k) ^ (m - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range m, (u k) ^ (m - 1 - i) :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_of_le_one hu0 hult.le (Nat.sub_le (m - 1) i)
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    have hinv := (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [u] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlhs_tend : Tendsto (fun k ↦ (m : ℝ) * (u k) ^ (m - 1)) atTop (𝓝 (m : ℝ)) := by
    simpa using (hu_tend.pow (m - 1)).const_mul (m : ℝ)
  exact le_antisymm hupper (le_of_tendsto' hlhs_tend hlow_k)

/-- **Counterexample to necessity of `lipNumber D T ≤ 1` for nonlinear maps
(`\label{th1a}`, `\label{th11}`)**: on `D = [0, 1]`, `T(x) = x ^ 2` fixes `0`, converges
pointwise at every `x ∈ D` to a fixed point in `D` (and at `1/2 ∈ interior D` to `0`), yet
`lubLip D (T^[n]) = 2 ^ n` for all `n ≥ 1` and `lipNumber D T = 2 > 1`. -/
theorem counterexample_thm1_necessity_nonlinear :
    let D : Set ℝ := Icc 0 1
    let T : ℝ → ℝ := fun x ↦ x ^ 2
    D.Nonempty ∧ IsCompact D ∧ IsClosed D ∧ Convex ℝ D ∧
      IsLipschitzSelfMap D T ∧ (0 : ℝ) ∈ D ∧ T 0 = 0 ∧
      (∀ x ∈ D, ∃ y ∈ D, T y = y ∧ HasLimitArchitecture (fun _ ↦ T) x y) ∧
      (1 / 2 : ℝ) ∈ interior D ∧ HasLimitArchitecture (fun _ ↦ T) (1 / 2) 0 ∧
      (∀ n : ℕ, 1 ≤ n → lubLip D (T^[n]) = (2 : ℝ) ^ n) ∧
      lipNumber D T = 2 := by
  dsimp only
  let D : Set ℝ := Icc 0 1
  let T : ℝ → ℝ := fun x ↦ x ^ 2
  have h0_mem : (0 : ℝ) ∈ D := mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ D := mem_Icc.mpr ⟨zero_le_one, le_rfl⟩
  have hmaps : MapsTo T D D := fun x hx ↦
    mem_Icc.mpr ⟨sq_nonneg x, pow_le_one₀ (mem_Icc.mp hx).1 (mem_Icc.mp hx).2⟩
  have hiter_pow : ∀ n : ℕ, (T^[n]) = fun x : ℝ ↦ x ^ (2 ^ n) := fun n ↦ by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x; rw [Function.iterate_succ_apply', ih]; dsimp [T]; rw [← pow_mul, ← pow_succ]
  have hlub_n : ∀ n : ℕ, 1 ≤ n → lubLip D (T^[n]) = (2 : ℝ) ^ n := fun n _ ↦ by
    rw [hiter_pow n, lubLip_Icc_zero_one_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hT_lip : IsLipschitzSelfMap D T := by
    refine ⟨hmaps, (isLipschitzOn_iff_exists_real D T).mpr ⟨2, by norm_num, fun x hx y hy ↦ ?_⟩⟩
    rw [mem_Icc] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    calc |T x - T y| = |x + y| * |x - y| := by
          dsimp [T]; rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
      _ ≤ 2 * |x - y| := mul_le_mul_of_nonneg_right
          (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _)
  have hconv_lt : ∀ {x : ℝ}, 0 ≤ x → x < 1 → HasLimitArchitecture (fun _ ↦ T) x 0 := by
    intro x hx0 hx1
    rw [hasLimitArchitecture_iff]
    have hpow0 : Tendsto (fun L : ℕ ↦ x ^ (2 ^ L)) atTop (𝓝 0) :=
      squeeze_zero (fun L ↦ pow_nonneg hx0 (2 ^ L))
        (fun L ↦ pow_le_pow_of_le_one hx0 hx1.le Nat.lt_two_pow_self.le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1)
    exact hpow0.congr fun L ↦ by rw [archIterate_const, hiter_pow L]
  have hconv_all : ∀ x ∈ D, ∃ y ∈ D, T y = y ∧ HasLimitArchitecture (fun _ ↦ T) x y := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := mem_Icc.mp hx
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · refine ⟨1, h1_mem, by norm_num [T], ?_⟩
      rw [hasLimitArchitecture_iff]
      exact tendsto_const_nhds.congr fun L ↦ by rw [archIterate_const, hiter_pow L]; simp
    · exact ⟨0, h0_mem, by norm_num [T], hconv_lt hx0 hlt⟩
  have hhalf_int : (1 / 2 : ℝ) ∈ interior D := by
    rw [interior_Icc]; exact mem_Ioo.mpr ⟨by norm_num, by norm_num⟩
  have hlip_num : lipNumber D T = 2 := by
    rw [lipNumber_def]
    have hconst : (fun n : ℕ+ ↦ (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ))) = fun _ ↦ 2 := by
      ext n; rw [hlub_n (n : ℕ) n.pos, one_div, Real.pow_rpow_inv_natCast zero_le_two n.ne_zero]
    rw [hconst, ciInf_const]
  exact ⟨⟨0, h0_mem⟩, isCompact_Icc, isClosed_Icc, convex_Icc 0 1, hT_lip, h0_mem,
    by norm_num [T], hconv_all, hhalf_int, hconv_lt (by norm_num) (by norm_num), hlub_n, hlip_num⟩

end SingleOperatorLimitArchitecture

end Papers.arxiv_2604_24037
