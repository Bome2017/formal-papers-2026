module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.NonstationaryConeC1
public import Papers.arxiv_2605_05839.NonstationaryConeSmooth
public import Papers.arxiv_2605_05839.StationaryCover

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dyadic Cone Partition of Unity and Ray Asymptotics

Formalization of Section 7 (`\label{partition}`..`\label{J-est}`) of `arXiv:2605.05839`:
compactness of $\mathcal{C} \cap \mathrm{supp}\,\chi$, a finite $C_c^\infty$ partition of unity
adapted to Section 6, the $\ell^1$ dyadic cutoff bound
$\sum_{j \in \mathbb{Z}} |\tilde{\chi}(2^{-j}\rho)| \le M_\chi$, quantitative ray asymptotics,
and locally uniform absolute summability on rays and compact subsets of $\{x_0 + y_0 \ne 0\}$.

## Main declarations

- `Papers.arxiv_2605_05839.zero_notMem_tsupport_coneCutoff`,
  `Papers.arxiv_2605_05839.isCompact_coneC_inter_tsupport_coneCutoff`
- `Papers.arxiv_2605_05839.exists_tsum_abs_isDyadicCutoff_le`
- `Papers.arxiv_2605_05839.exists_conePartition_of_unity`
- `Papers.arxiv_2605_05839.dyadicConeIntegral_ray_asymptotic`,
  `Papers.arxiv_2605_05839.dyadicConeIntegral_ray_summable_bound`,
  `Papers.arxiv_2605_05839.dyadicConeIntegral_series_uniform_bound_on_compact`

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`), Section 7
  (`\label{partition}`, lines 1068–1197).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Compactness of $\mathcal{C} \cap \mathrm{supp}\,\chi$ and Dyadic Cutoff $\ell^1$ Bound -/

/-- The origin $0 \in \mathbb{R}^{N+2}$ lies outside `tsupport (coneCutoff χTil)` when
`IsDyadicCutoff χTil`. -/
theorem zero_notMem_tsupport_coneCutoff {d n : ℕ} {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    (0 : Spacetime d n) ∉ tsupport (coneCutoff (d := d) (n := n) χTil) := by
  obtain ⟨δ, _, hδ⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  have hdisj : Disjoint (ball (0 : Spacetime d n) (Real.sqrt 2 * δ))
      (Function.support (coneCutoff (d := d) (n := n) χTil)) := by
    rw [Set.disjoint_left]; intro z hz hsupp
    have hnorm : ‖z‖ < Real.sqrt 2 * δ := by simpa [mem_ball, dist_zero_right] using hz
    have hsqrt_lt : Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2) < δ := by
      rw [← norm_sq_spacetime_eq, Real.sqrt_div (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z),
        div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)]; linarith
    rw [Function.mem_support, coneCutoff_def] at hsupp
    exact hsqrt_lt.not_gt (hδ _ (subset_tsupport χTil (Function.mem_support.mpr hsupp)))
  exact (hdisj.closure_right isOpen_ball).notMem_of_mem_left (mem_ball_self (by positivity))

/-- Compactness of $\mathcal{K} = \mathcal{C} \cap \mathrm{supp}\,\chi$ for
`IsDyadicCutoff χTil`. -/
theorem isCompact_coneC_inter_tsupport_coneCutoff {d n : ℕ} {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) :
    IsCompact (coneC d n ∩ tsupport (coneCutoff (d := d) (n := n) χTil)) := by
  rw [show coneC d n ∩ tsupport (coneCutoff (d := d) (n := n) χTil) =
      {z : Spacetime d n | upsilon z = 0} ∩ tsupport (coneCutoff (d := d) (n := n) χTil) from
    Set.ext fun z ↦ ⟨fun ⟨hzC, hzt⟩ ↦ ⟨(mem_coneC_iff.mp hzC).2, hzt⟩, fun ⟨hups, hzt⟩ ↦
      ⟨mem_coneC_iff.mpr ⟨fun h0 ↦ zero_notMem_tsupport_coneCutoff hχ (h0 ▸ hzt), hups⟩, hzt⟩⟩]
  exact (hasCompactSupport_coneCutoff hχ).isCompact.inter_left
    (isClosed_eq contDiff_upsilon.continuous continuous_const)

/-- Uniform $\ell^1$ bound $\sum_{j \in \mathbb{Z}} |\tilde{\chi}(2^{-j}\rho)| \le M_\chi$ for
$\rho > 0$, without assuming nonnegativity of $\tilde{\chi}$. -/
theorem exists_tsum_abs_isDyadicCutoff_le {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ ⦃ρ : ℝ⦄, 0 < ρ →
      Summable (fun j : ℤ ↦ |χTil ((2 : ℝ) ^ (-j) * ρ)|) ∧
      ∑' j : ℤ, |χTil ((2 : ℝ) ^ (-j) * ρ)| ≤ Mχ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  obtain ⟨R₀, hR₀⟩ := hχ.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨B₀, hB₀⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  let R₁ : ℝ := max δ R₀ + 1; let B : ℝ := max 0 B₀
  have hB_le : ∀ r : ℝ, |χTil r| ≤ B := fun r ↦
    (by simpa [Real.norm_eq_abs] using hB₀ r : |χTil r| ≤ B₀).trans (le_max_right 0 B₀)
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (R₁ / δ) one_lt_two
  refine ⟨(K₀ : ℝ) * B, by positivity, fun ρ hρ ↦ ?_⟩
  have hIoo : ∀ j : ℤ, χTil ((2 : ℝ) ^ (-j) * ρ) ≠ 0 →
      δ < (2 : ℝ) ^ (-j) * ρ ∧ (2 : ℝ) ^ (-j) * ρ < R₁ := fun j hj ↦ by
    have hm := subset_tsupport χTil hj
    have hle : |(2 : ℝ) ^ (-j) * ρ| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ hm
    exact ⟨hδ _ hm,
      (le_abs_self _).trans_lt (hle.trans_lt (by dsimp [R₁]; linarith [le_max_right δ R₀]))⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max (R₁ / ρ) (ρ / δ)) one_lt_two
  let S : Finset ℤ :=
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun j ↦ χTil ((2 : ℝ) ^ (-j) * ρ) ≠ 0)
  have hmem_S : ∀ j : ℤ, χTil ((2 : ℝ) ^ (-j) * ρ) ≠ 0 → j ∈ S := fun j hj ↦ by
    obtain ⟨hgt, hlt⟩ := hIoo j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hj⟩
    · have h1 : (2 : ℝ) ^ (-j) * ρ < (2 : ℝ) ^ (N : ℤ) * ρ := by
        rw [zpow_natCast]; exact hlt.trans ((div_lt_iff₀ hρ).mp ((le_max_left _ _).trans_lt hN))
      have h2 := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (lt_of_mul_lt_mul_right h1 hρ.le)
      omega
    · have h1 : (2 : ℝ) ^ (-(N : ℤ)) * ρ < (2 : ℝ) ^ (-j) * ρ := by
        refine lt_trans ?_ hgt
        rw [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity)]
        exact (div_lt_iff₀ hδ_pos).mp ((le_max_right _ _).trans_lt hN)
      have h2 := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (lt_of_mul_lt_mul_right h1 hρ.le)
      omega
  have hzero : ∀ j ∉ S, |χTil ((2 : ℝ) ^ (-j) * ρ)| = 0 :=
    fun j hj ↦ abs_eq_zero.mpr (by_contra fun hne ↦ hj (hmem_S j hne))
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩; rw [tsum_eq_sum hzero]
  have hcard : S.card ≤ K₀ := by
    by_cases hSne : S.Nonempty
    · let j₁ := S.min' hSne
      have hS_sub : S ⊆ Finset.Ico j₁ (j₁ + K₀) := fun j hj ↦ by
        have h1 := mul_lt_mul_of_pos_left (hIoo j (Finset.mem_filter.mp hj).2).1
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j - j₁))
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero, show j - j₁ + -j = -j₁ by ring] at h1
        have h2 := h1.trans (hIoo j₁ (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2).2
        have hlt : (2 : ℝ) ^ (j - j₁) < (2 : ℝ) ^ (K₀ : ℤ) := by
          rw [zpow_natCast]; exact ((lt_div_iff₀ hδ_pos).mpr h2).trans hK₀
        exact Finset.mem_Ico.mpr ⟨Finset.min'_le S j hj, by
          have := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt; omega⟩
      have h := Finset.card_le_card hS_sub; rw [Int.card_Ico] at h; omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]
  exact (Finset.sum_le_sum fun j _ ↦ hB_le _).trans <| by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_max_left 0 B₀)

/-! ### 2. Smooth Partition of Unity on $\mathcal{K}$ and Cone Integral Splitting -/

private lemma sum_telescopic_prod {m : ℕ} (b : Fin m → ℝ) :
    ∑ j : Fin m, b j * ∏ k ∈ Finset.Iio j, (1 - b k) = 1 - ∏ j : Fin m, (1 - b j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 (j : Fin m) : ∏ k ∈ Finset.Iio j.castSucc, (1 - b k) =
        ∏ k ∈ Finset.Iio j, (1 - b k.castSucc) := by
      rw [show Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb by
        ext k; simp [Fin.lt_def], Finset.prod_map]; rfl
    have h2 : ∏ k ∈ Finset.Iio (Fin.last m), (1 - b k) = ∏ k : Fin m, (1 - b k.castSucc) := by
      rw [show Finset.Iio (Fin.last m) = Finset.univ.map Fin.castSuccEmb by
        ext k; simp [Fin.exists_castSucc_eq], Finset.prod_map]; rfl
    simp_rw [h1]; rw [ih fun j ↦ b j.castSucc, h2]; ring

private lemma exists_smooth_partition_of_unity_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {ι : Type*} {U : ι → Set E} (hU_open : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ (m : ℕ) (idx : Fin m → ι) (ψ : Fin m → E → ℝ),
      (∀ j, ContDiff ℝ ∞ (ψ j)) ∧ (∀ j, HasCompactSupport (ψ j)) ∧
      (∀ j, tsupport (ψ j) ⊆ U (idx j)) ∧ (∀ x ∈ K, ∑ j : Fin m, ψ j x = 1) := by
  classical
  have hloc : ∀ x : K, ∃ i : ι, ∃ r : ℝ, 0 < r ∧ closedBall x.1 r ⊆ U i := fun x ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover x.2)
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp (hU_open i) x.1 hi
    exact ⟨i, R / 2, half_pos hR, (closedBall_subset_ball (half_lt_self hR)).trans hRsub⟩
  choose pickI pickR hpickR hsub using hloc
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (pickR x / 2))
    (fun _ ↦ isOpen_ball) fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hpickR ⟨x, hx⟩))⟩
  let e := t.equivFin; let pts : Fin t.card → K := fun j ↦ (e.symm j).1
  let bump : ∀ j : Fin t.card, ContDiffBump (pts j).1 := fun j ↦
    ⟨pickR (pts j) / 2, pickR (pts j), half_pos (hpickR (pts j)), half_lt_self (hpickR (pts j))⟩
  let ψ : Fin t.card → E → ℝ := fun j x ↦
    (bump j : E → ℝ) x * ∏ k ∈ Finset.Iio j, (1 - (bump k : E → ℝ) x)
  refine ⟨t.card, fun j ↦ pickI (pts j), ψ,
    fun j ↦ (bump j).contDiff.mul (contDiff_prod fun k _ ↦ contDiff_const.sub (bump k).contDiff),
    fun j ↦ (bump j).hasCompactSupport.mul_right,
    fun j ↦ (tsupport_mul_subset_left (f := (bump j : E → ℝ))
      (g := fun x ↦ ∏ k ∈ Finset.Iio j, (1 - (bump k : E → ℝ) x))).trans
      ((bump j).tsupport_eq.symm ▸ hsub (pts j)),
    fun x hx ↦ ?_⟩
  rw [sum_telescopic_prod (fun j ↦ (bump j : E → ℝ) x)]
  obtain ⟨y, hy_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cover hx)
  let j₀ : Fin t.card := e ⟨y, hy_t⟩
  have hj₀ : x ∈ closedBall (pts j₀).1 (pickR (pts j₀) / 2) :=
    ball_subset_closedBall (by simpa [pts, j₀] using hy_ball)
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
    (by rw [(bump j₀).one_of_mem_closedBall hj₀, sub_self]), sub_zero]

private lemma isSmoothConeCutoff_of_contDiff_hasCompactSupport {d n : ℕ}
    {U : Set (Spacetime d n)} {κ : Spacetime d n → ℂ} (hκ_smooth : ContDiff ℝ ∞ κ)
    (hκ_cpt : HasCompactSupport κ) (hκ_supp : tsupport κ ⊆ U \ {0}) :
    IsSmoothConeCutoff (coneC d n ∩ U) κ where
  smooth_on_cone z _ := ⟨univ, isOpen_univ, trivial, κ, hκ_smooth.contDiffOn, fun _ _ ↦ rfl⟩
  hasCompactSupport_on_cone := by
    have hK₀_sub : {z : Spacetime d n | upsilon z = 0} ∩ tsupport κ ⊆
        Set.range (Subtype.val : coneC d n → Spacetime d n) := fun z hz ↦
      ⟨⟨z, mem_coneC_iff.mpr ⟨(hκ_supp hz.2).2, hz.1⟩⟩, rfl⟩
    refine HasCompactSupport.intro ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      hK₀_sub).mpr (hκ_cpt.isCompact.inter_left
        (isClosed_eq contDiff_upsilon.continuous continuous_const)))
      fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz ⟨(mem_coneC_iff.mp z.2).2, hm⟩
  tsupport_subset := by
    rintro z ⟨w, hw, rfl⟩
    have hsub : tsupport (fun y : coneC d n ↦ κ y.1) ⊆
        (Subtype.val : coneC d n → Spacetime d n) ⁻¹' tsupport κ :=
      closure_minimal (fun y hy ↦ subset_tsupport κ hy)
        ((isClosed_tsupport κ).preimage continuous_subtype_val)
    exact ⟨w.2, (hκ_supp (hsub hw)).1⟩

private def leadCoeff (d n : ℕ) (j : ℤ) (τ sgn : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((sgn * Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
    ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ)

private def cutoffLeadBranch {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (θ : SphereX d) (om : SphereY n) (κ : Spacetime d n → ℂ) (j : ℤ) (τ sgn : ℝ) : ℂ :=
  leadCoeff d n j τ sgn * (∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    (κ (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) *
      shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))))

private lemma cutoffLeadBranch_sum_eq {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (θ : SphereX d) (om : SphereY n) (κ : Spacetime d n → ℂ) (j : ℤ) (τ : ℝ) :
    cutoffLeadBranch v₀ χTil β X Y θ om κ j τ 1 +
      cutoffLeadBranch v₀ χTil β X Y θ om κ j τ (-1) =
    ((((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
        ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
      ∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        (κ (mkXY (r • θ.1) (r • om.1)) *
          shiftedDyadicAmp v₀ χTil β X Y j (mkXY (r • θ.1) (r • om.1)))) +
    ((((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
        ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
      ∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        (κ (mkXY ((-r) • θ.1) ((-r) • om.1)) *
          shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((-r) • θ.1) ((-r) • om.1)))) := by
  simp only [cutoffLeadBranch, leadCoeff, one_mul, neg_one_mul]
  rw [show Complex.I * ((-Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ) =
    -Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ) by push_cast; ring]

/-- Ambient $C_c^\infty$ finite partition of unity $\{\kappa_i\}_{i \in I}$ on
$\mathcal{K} = \mathcal{C} \cap \mathrm{supp}\,\chi$ splitting into stationary indices $I'$
(from Lemma 7) and non-stationary indices $I''$ (from Lemmas 4–6), with every
$\kappa_i \in C_0^\infty(\mathcal{C} \cap U_i)$. -/
theorem exists_conePartition_of_unity {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ (m : ℕ) (U : Fin m → Set (Spacetime d n)) (κ : Fin m → Spacetime d n → ℂ)
      (I' I'' : Finset (Fin m)),
      Disjoint I' I'' ∧ I' ∪ I'' = Finset.univ ∧
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiff ℝ ∞ (κ i)) ∧
      (∀ i, HasCompactSupport (κ i)) ∧ (∀ i, tsupport (κ i) ⊆ U i) ∧
      (∀ i, IsSmoothConeCutoff (coneC d n ∩ U i) (κ i)) ∧
      (∀ z ∈ coneC d n ∩ tsupport (coneCutoff (d := d) (n := n) χTil),
        ∑ i : Fin m, κ i z = 1) ∧
      (∀ i ∈ I'', Disjoint (coneC d n ∩ U i) (stationaryRays θ om) ∧
        ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n),
          headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R → ∀ τ : ℝ, τ₀ ≤ τ → ∀ j : ℤ,
            ‖cutoffRayIntegral v₀ χTil β X Y θ om (κ i) j τ‖ ≤
              C / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree))) ∧
      (∀ i ∈ I', ∀ M : ℕ, ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n),
        ‖X‖ + ‖Y‖ ≤ R → ∀ {τ : ℝ}, 0 < τ → ∀ j : ℤ,
          let leadPos :=
            (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
              ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
            ∫ r in Ioi (0 : ℝ),
              ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                (κ i (mkXY (r • θ.1) (r • om.1)) *
                  shiftedDyadicAmp v₀ χTil β X Y j (mkXY (r • θ.1) (r • om.1)))
          let leadNeg :=
            (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
              ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
            ∫ r in Ioi (0 : ℝ),
              ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                (κ i (mkXY ((-r) • θ.1) ((-r) • om.1)) *
                  shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((-r) • θ.1) ((-r) • om.1)))
          ‖cutoffRayIntegral v₀ χTil β X Y θ om (κ i) j τ - (leadPos + leadNeg)‖ ≤
            C * (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
              (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M)) := by
  classical
  let K : Set (Spacetime d n) := coneC d n ∩ tsupport (coneCutoff (d := d) (n := n) χTil)
  have hpt : ∀ zStar : K, ∃ (isStat : Bool) (U₀ : Set (Spacetime d n)),
      IsOpen U₀ ∧ zStar.1 ∈ U₀ ∧
      (isStat = false → Disjoint (coneC d n ∩ U₀) (stationaryRays θ om) ∧
        ∀ κ₀ : Spacetime d n → ℂ, IsSmoothConeCutoff (coneC d n ∩ U₀) κ₀ →
          ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n), headCoord X + headCoord Y = 0 →
            ‖X‖ + ‖Y‖ ≤ R → ∀ τ : ℝ, τ₀ ≤ τ → ∀ j : ℤ,
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ₀ j τ‖ ≤
                C / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree))) ∧
      (isStat = true → ∀ κ₀ : Spacetime d n → ℂ, IsSmoothConeCutoff (coneC d n ∩ U₀) κ₀ →
        ∀ M : ℕ, ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
          ∀ {τ : ℝ}, 0 < τ → ∀ j : ℤ, ‖cutoffRayIntegral v₀ χTil β X Y θ om κ₀ j τ -
            (cutoffLeadBranch v₀ χTil β X Y θ om κ₀ j τ 1 +
              cutoffLeadBranch v₀ χTil β X Y θ om κ₀ j τ (-1))‖ ≤
            C * (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
              (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M)) := fun ⟨zStar, hzK⟩ ↦ by
    by_cases hz1 : zStar ∈ coneC1 d n
    · obtain ⟨U₀, hU₀, hzU₀, -, hdisj, hbd⟩ :=
        lemma4_coneC1_nonstationary_cover hd hn v₀ hχ β hnt hR hτ₀ hz1
      exact ⟨false, U₀, hU₀, hzU₀, fun _ ↦ ⟨hdisj, hbd⟩, by simp⟩
    · by_cases hz0 : zStar ∈ coneC0 d n
      · obtain ⟨U₀, hU₀, hzU₀, -, hdisj, hbd⟩ :=
          lemma5_coneC0_nonstationary_cover hd hn v₀ hχ β hnt hR hτ₀ hz0
        exact ⟨false, U₀, hU₀, hzU₀, fun _ ↦ ⟨hdisj, fun κ₀ hκ₀ ↦
          let ⟨C, hCnn, hC⟩ := hbd hκ₀; ⟨C, hCnn, fun X Y _ hXY τ hτ j ↦ hC X Y hXY τ hτ j⟩⟩,
          by simp⟩
      · by_cases hzst : zStar ∈ stationaryRays θ om
        · obtain ⟨U₀, hU₀, hzU₀, -, -, hstat⟩ :=
            lemma7_stationary_cover hd hn v₀ hχ β hnt hR hzst
          exact ⟨true, U₀, hU₀, hzU₀, by simp, fun _ κ₀ hκ₀ M ↦
            let ⟨C, hCnn, hC⟩ := hstat hκ₀ M
            ⟨C, hCnn, fun X Y hXY {τ} hτ j ↦ by
              rw [cutoffLeadBranch_sum_eq]; exact hC X Y hXY hτ j⟩⟩
        · obtain ⟨U₀, hU₀, hzU₀, -, hdisj, hbd⟩ := lemma6_coneSmooth_nonstationary_cover hd hn v₀
            hχ β hnt hR hτ₀ ⟨hzK.1, by rintro ((h0 | h1) | hst) <;> contradiction⟩
          exact ⟨false, U₀, hU₀, hzU₀, fun _ ↦ ⟨hdisj, fun κ₀ hκ₀ ↦
            let ⟨C, hCnn, hC⟩ := hbd hκ₀; ⟨C, hCnn, fun X Y _ hXY τ hτ j ↦ hC X Y hXY τ hτ j⟩⟩,
            by simp⟩
  choose isStat U₀ hU₀_open hzU₀ hNS hS using hpt
  obtain ⟨m, idx, ψ, hψ_cd, hψ_cpt, hψ_supp, hψ_sum⟩ := exists_smooth_partition_of_unity_compact
    (isCompact_coneC_inter_tsupport_coneCutoff hχ)
    (fun x : K ↦ (hU₀_open x).sdiff isClosed_singleton)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzU₀ ⟨z, hz⟩, (mem_coneC_iff.mp hz.1).1⟩
  let κ : Fin m → Spacetime d n → ℂ := fun i z ↦ (ψ i z : ℂ)
  let I' : Finset (Fin m) := Finset.univ.filter fun i ↦ isStat (idx i) = true
  let I'' : Finset (Fin m) := Finset.univ.filter fun i ↦ isStat (idx i) = false
  have hκ_smooth : ∀ i, ContDiff ℝ ∞ (κ i) := fun i ↦ Complex.ofRealCLM.contDiff.comp (hψ_cd i)
  have hκ_cpt : ∀ i, HasCompactSupport (κ i) :=
    fun i ↦ HasCompactSupport.comp_left (hψ_cpt i) Complex.ofReal_zero
  have hκ_supp_diff : ∀ i, tsupport (κ i) ⊆ U₀ (idx i) \ {0} := fun i ↦ by
    rw [tsupport, show Function.support (κ i) = Function.support (ψ i) from
      Set.ext fun z ↦ by simp [κ, Function.mem_support]]; exact hψ_supp i
  have hκ_cone : ∀ i, IsSmoothConeCutoff (coneC d n ∩ U₀ (idx i)) (κ i) := fun i ↦
    isSmoothConeCutoff_of_contDiff_hasCompactSupport (hκ_smooth i) (hκ_cpt i) (hκ_supp_diff i)
  refine ⟨m, fun i ↦ U₀ (idx i), κ, I', I'',
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ Bool.false_ne_true (h2.symm.trans h1),
    by ext i; cases isStat (idx i) <;> simp [I', I''],
    fun i ↦ hU₀_open (idx i), hκ_smooth, hκ_cpt,
    fun i ↦ (hκ_supp_diff i).trans Set.sdiff_subset, hκ_cone,
    fun z hz ↦ by dsimp [κ]; rw [← Complex.ofReal_sum, hψ_sum z hz, Complex.ofReal_one],
    fun i hi ↦ let hns := hNS (idx i) (Finset.mem_filter.mp hi).2; ⟨hns.1, hns.2 (κ i) (hκ_cone i)⟩,
    fun i hi M ↦ let ⟨C, hCnn, hC⟩ := hS (idx i) (Finset.mem_filter.mp hi).2 (κ i) (hκ_cone i) M
      ⟨C, hCnn, fun X Y hXY {τ} hτ j ↦ by
        dsimp only; rw [← cutoffLeadBranch_sum_eq]; exact hC X Y hXY hτ j⟩⟩

private lemma integrable_coneMeasure_of_continuous_hasCompactSupport {d n : ℕ}
    {F : Spacetime d n → ℂ} (hcont : Continuous F) (hcpt : HasCompactSupport F) :
    Integrable F (coneMeasure d n) := by
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcpt
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
  exact integrable_coneMeasure_of_continuousOn_bounded_support hcont.continuousOn
    (B := max B 0) (R := max R 0) (le_max_right _ _) (le_max_right _ _)
    (fun z _ ↦ (hB z).trans (le_max_left _ _)) fun z _ hz ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ hz.not_ge ((mem_closedBall_zero_iff.mp (hR hm)).trans (le_max_left _ _))

private lemma dyadicConeIntegral_eq_sum_cutoffRayIntegral {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (θ : SphereX d) (om : SphereY n) {m : ℕ} {κ : Fin m → Spacetime d n → ℂ}
    (hκ_smooth : ∀ i, ContDiff ℝ ∞ (κ i))
    (hκ_sum : ∀ z ∈ coneC d n ∩ tsupport (coneCutoff (d := d) (n := n) χTil),
      ∑ i : Fin m, κ i z = 1)
    {I' I'' : Finset (Fin m)} (hdisj : Disjoint I' I'') (huniv : I' ∪ I'' = Finset.univ)
    (j : ℤ) (τ : ℝ) :
    dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ) =
      (∑ i ∈ I', cutoffRayIntegral v₀ χTil β X Y θ om (κ i) j τ) +
        (∑ i ∈ I'', cutoffRayIntegral v₀ χTil β X Y θ om (κ i) j τ) := by
  let z := charRay X Y θ om τ
  let E : Spacetime d n → ℂ := fun w ↦ Complex.exp (Complex.I *
    (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))
  have hfst : Continuous (fstX (d := d) (n := n)) :=
    (show fstX (d := d) (n := n) = fstXCLM d n from funext fun w ↦ (fstXCLM_apply w).symm) ▸
      (fstXCLM d n).continuous
  have hsnd : Continuous (sndY (d := d) (n := n)) :=
    (show sndY (d := d) (n := n) = sndYCLM d n from funext fun w ↦ (sndYCLM_apply w).symm) ▸
      (sndYCLM d n).continuous
  have hE_cont : Continuous E := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_const.inner hfst).sub (continuous_const.inner hsnd)))))
  have hint_i : ∀ i : Fin m, Integrable
      (fun w : Spacetime d n ↦ κ i w * dyadicAmp v₀ χTil β j w * E w) (coneMeasure d n) :=
    fun i ↦ integrable_coneMeasure_of_continuous_hasCompactSupport
      (((hκ_smooth i).continuous.mul (continuous_dyadicAmp v₀ hχ β j)).mul hE_cont)
      (((hasCompactSupport_dyadicAmp v₀ hχ β j).mul_left).mul_right)
  have hae : (fun w : Spacetime d n ↦ dyadicAmp v₀ χTil β j w * E w) =ᵐ[coneMeasure d n]
      fun w ↦ ∑ i : Fin m, (κ i w * dyadicAmp v₀ χTil β j w * E w) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) (coneMeasure_compl_coneC_eq_zero d n)
    intro hwC; apply hw; rw [← Finset.sum_mul, ← Finset.sum_mul]
    by_cases hwt : w ∈ tsupport (coneCutoff (d := d) (n := n) χTil)
    · rw [hκ_sum w ⟨hwC, hwt⟩, one_mul]
    · simp [dyadicAmp_def, image_eq_zero_of_notMem_tsupport hwt]
  rw [dyadicConeIntegral_def, integral_congr_ae hae,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_i i,
    ← huniv, Finset.sum_union hdisj]
  simp only [cutoffRayIntegral_def, cutoffConeIntegral_def]; rfl

/-! ### 3. Remainder Bounds and Evaluation of the Leading Stationary Series -/

private lemma summable_zpow_neg_abs : Summable (fun j : ℤ ↦ (2 : ℝ) ^ (-|j|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact ⟨(show (fun k : ℕ ↦ (2 : ℝ) ^ (-|(k : ℤ)|)) = fun k ↦ (1 / 2 : ℝ) ^ k from
      funext fun k ↦ by simp [abs_of_nonneg, zpow_neg, one_div]) ▸ h,
    (show (fun k : ℕ ↦ (2 : ℝ) ^ (-|-(k : ℤ)|)) = fun k ↦ (1 / 2 : ℝ) ^ k from
      funext fun k ↦ by simp [abs_neg, abs_of_nonneg, zpow_neg, one_div]) ▸ h⟩

private lemma stationary_zpow_bound {d n deg : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (j : ℤ) :
    (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) *
        (2 : ℝ) ^ ((1 + (deg : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
        (1 + (2 : ℝ) ^ j) ^ (d + n + deg + 2) ≤ (2 : ℝ) ^ (-|j|) := by
  let M : ℕ := d + n + deg + 2; let e : ℝ := 1 + (deg : ℝ) + ((d + n : ℝ) - 1) / 2
  have hnum : (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) *
      (2 : ℝ) ^ ((1 + (deg : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) =
      (2 : ℝ) ^ (e * (j : ℝ)) := by
    rw [← Real.rpow_intCast 2 (((d + n : ℕ) : ℤ) * j), ← Real.rpow_add two_pos]
    congr 1; dsimp [e]; push_cast; ring
  rw [hnum, ← Real.rpow_intCast 2 (-|j|)]
  have hdn : (2 : ℝ) ≤ (d + n : ℝ) := by exact_mod_cast Nat.add_le_add hd hn
  rcases le_or_gt 0 j with hj | hj
  · have h1 : ((2 : ℝ) ^ j) ^ M ≤ (1 + (2 : ℝ) ^ j) ^ M :=
      pow_le_pow_left₀ (by positivity) (by linarith) M
    have h2 : (2 : ℝ) ^ ((M : ℝ) * (j : ℝ)) = ((2 : ℝ) ^ j) ^ M := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ j) M, ← Real.rpow_intCast 2 j,
        ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hdiv : (2 : ℝ) ^ (e * (j : ℝ)) / (1 + (2 : ℝ) ^ j) ^ M ≤
        (2 : ℝ) ^ ((e - (M : ℝ)) * (j : ℝ)) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (h2 ▸ h1)).trans_eq ?_
      rw [← Real.rpow_sub two_pos]; congr 1; ring
    refine hdiv.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [abs_of_nonneg hj]; have : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have : e - (M : ℝ) ≤ -1 := by dsimp [e, M]; push_cast; linarith
    push_cast; nlinarith
  · refine (div_le_self (by positivity) (one_le_pow₀
      (by linarith [zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) j]))).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [abs_of_neg hj]; have : (j : ℝ) ≤ 0 := by exact_mod_cast hj.le
    have : 1 ≤ e := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) deg]
    push_cast; nlinarith

private lemma nonstationary_tau_bound {d n deg : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) :
    (τ ^ (d + n + deg))⁻¹ ≤
      τ₀ ^ (-(((d + n : ℝ) - 1) / 2 + (deg : ℝ))) * τ ^ (-(((d + n + 1 : ℝ) / 2))) := by
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  rw [show (τ ^ (d + n + deg))⁻¹ =
      τ ^ (-(((d + n : ℝ) - 1) / 2 + (deg : ℝ))) * τ ^ (-(((d + n + 1 : ℝ) / 2))) by
    rw [← Real.rpow_natCast τ (d + n + deg), ← Real.rpow_neg hτ_pos.le, ← Real.rpow_add hτ_pos]
    congr 1; push_cast; ring]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hτ_pos.le _)
  rw [Real.rpow_neg hτ_pos.le, Real.rpow_neg hτ₀.le]
  have hdn : (2 : ℝ) ≤ (d + n : ℝ) := by exact_mod_cast Nat.add_le_add hd hn
  exact inv_anti₀ (Real.rpow_pos_of_pos hτ₀ _)
    (Real.rpow_le_rpow hτ₀.le hτ (by linarith [Nat.cast_nonneg (α := ℝ) deg]))

private lemma rayBranch_integrableOn_Ioi {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    (X : SpaceX d) (Y : SpaceY n) (θ : SphereX d) (om : SphereY n)
    {κ : Spacetime d n → ℂ} (hκ_cont : Continuous κ) (j : ℤ) {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    IntegrableOn (fun r : ℝ ↦ ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
      (κ (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) *
        shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))))
      (Ioi (0 : ℝ)) := by
  obtain ⟨rMin, hrMin_pos, hrMin⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  obtain ⟨R₀, hR₀⟩ := hχ.hasCompactSupport.isBounded.subset_closedBall 0
  let rMax : ℝ := max rMin R₀ + 1
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let f : ℝ → ℂ := fun r ↦ ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    (κ (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) *
      shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)))
  have hmk_cont : Continuous (fun r : ℝ ↦ mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) :=
    (show (fun r : ℝ ↦ mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) =
      fun r ↦ (sgn * r) • mkXY θ.1 om.1 from funext fun r ↦ mkXY_smul _ _ _) ▸
      (continuous_const.mul continuous_id).smul continuous_const
  have hf_cont : ContinuousOn f (Icc rMin rMax) :=
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id :
        ContinuousOn id (Icc rMin rMax)).rpow_const
      fun r hr ↦ Or.inl (hrMin_pos.trans_le hr.1).ne')).mul
      ((hκ_cont.comp hmk_cont).continuousOn.mul
        ((continuous_shiftedDyadicAmp v₀ hχ β X Y j).comp hmk_cont).continuousOn)
  have hf_van : ∀ r ∈ Ioi (0 : ℝ), r ∉ Icc rMin rMax → f r = 0 := fun r hr_pos hr_not ↦ by
    have hχ0 : χTil r = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hr_not ⟨(hrMin r hm).le, by
      have hle : |r| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ hm
      rw [abs_of_pos hr_pos] at hle; dsimp [rMax]; linarith [le_max_right rMin R₀]⟩
    have hsq : (‖fstX (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))‖ ^ 2 +
        ‖sndY (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))‖ ^ 2) / 2 = r ^ 2 := by
      simp [norm_smul, norm_eq_of_mem_sphere, hsgn_abs, abs_of_pos hr_pos]
    have hcut0 : coneCutoff χTil (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) = 0 := by
      rw [coneCutoff_def, hsq, Real.sqrt_sq hr_pos.le, hχ0]
    simp [f, shiftedDyadicAmp_def, dyadicAmp_def, hcut0]
  have heq_ind : (Ioi (0 : ℝ)).indicator f = (Icc rMin rMax).indicator f := by
    ext r; by_cases hr_cc : r ∈ Icc rMin rMax
    · simp [hr_cc, hrMin_pos.trans_le hr_cc.1]
    · by_cases hr_oi : r ∈ Ioi (0 : ℝ) <;> simp [hr_cc, hr_oi, hf_van r]
  exact (integrable_indicator_iff measurableSet_Ioi).mp
    (heq_ind ▸ (integrable_indicator_iff measurableSet_Icc).mpr hf_cont.integrableOn_Icc)

private lemma sum_stationary_rayBranch_eq {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    (X : SpaceX d) (Y : SpaceY n) (θ : SphereX d) (om : SphereY n)
    {m : ℕ} {U : Fin m → Set (Spacetime d n)} {κ : Fin m → Spacetime d n → ℂ}
    (hκ_smooth : ∀ i, ContDiff ℝ ∞ (κ i)) (hκ_supp : ∀ i, tsupport (κ i) ⊆ U i)
    (hκ_sum : ∀ z ∈ coneC d n ∩ tsupport (coneCutoff (d := d) (n := n) χTil),
      ∑ i : Fin m, κ i z = 1)
    {I' I'' : Finset (Fin m)} (hdisj : Disjoint I' I'') (huniv : I' ∪ I'' = Finset.univ)
    (hI''_disj : ∀ i ∈ I'', Disjoint (coneC d n ∩ U i) (stationaryRays θ om))
    (j : ℤ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ∑ i ∈ I', ∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        (κ i (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) *
          shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))) =
      ∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) := by
  rw [← MeasureTheory.integral_finsetSum I' fun i _ ↦
    rayBranch_integrableOn_Ioi v₀ hχ β X Y θ om (hκ_smooth i).continuous j hsgn]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr_pos ↦ ?_
  let z : Spacetime d n := mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)
  rw [Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ (κ i z) _, ← Finset.sum_mul]
  by_cases hcut0 : coneCutoff χTil z = 0
  · rw [shiftedDyadicAmp_def, dyadicAmp_def, hcut0]; simp
  · have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    have hzC : z ∈ coneC d n := mem_coneC_iff.mpr ⟨fun h0 ↦ by
      simpa [z, norm_smul, norm_eq_of_mem_sphere, hsgn_ne, hr_pos.ne'] using congrArg (‖fstX ·‖) h0,
      by simp [z, norm_smul, norm_eq_of_mem_sphere]⟩
    have hz_stat : z ∈ stationaryRays θ om := mem_stationaryRays_iff.mpr ⟨r, hr_pos, by
      rcases hsgn with rfl | rfl <;> [left; right] <;> simp [z]⟩
    have hI''_zero : ∀ i ∈ I'', κ i z = 0 := fun i hi ↦ by_contra fun hne ↦
      (Set.disjoint_left.mp (hI''_disj i hi) ⟨hzC, hκ_supp i (subset_tsupport _ hne)⟩) hz_stat
    have htot := hκ_sum z ⟨hzC, subset_tsupport _ hcut0⟩
    rw [← huniv, Finset.sum_union hdisj, Finset.sum_eq_zero hI''_zero, add_zero] at htot
    rw [htot, one_mul]

private def rayProfileIntegrand {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n) (p r : ℝ) : ℂ :=
  symbolPoly β θ.1 om.1 * ((|headCoord θ.1 + headCoord om.1| : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((r * p : ℝ) : ℂ)) * asymptoticKernel d n β r *
      initFourier v₀ (r * (headCoord θ.1 + headCoord om.1))
        (r • tailCoords θ.1) (r • tailCoords om.1))

private lemma asymptoticProfile_eq_integral {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n) (p : ℝ) :
    asymptoticProfile (v₀ : InitSpace d n → ℂ) β θ om p =
      ∫ r : ℝ, rayProfileIntegrand v₀ β θ om p r := by
  rw [asymptoticProfile_def, ← integral_const_mul]; rfl

private lemma rayProfileIntegrand_norm_le {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p r : ℝ), ‖rayProfileIntegrand v₀ β θ om p r‖ ≤ C * (1 + r ^ 2)⁻¹ := by
  let φ := initFourierSchwartz v₀
  let w₀ : InitSpace d n :=
    mkInit (headCoord θ.1 + headCoord om.1) (tailCoords θ.1) (tailCoords om.1)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 ↦ hnt (by
    have hs0 : initS w₀ = 0 := by rw [h0, initS_def]; rfl
    simpa [w₀, initS_mkInit] using hs0)
  let k : ℕ := d + n + β.degree + 2
  obtain ⟨D₀, _, hD₀⟩ := φ.decay 0 0; obtain ⟨Dk, _, hDk⟩ := φ.decay k 0
  let D : ℝ := D₀ + Dk / ‖w₀‖ ^ k
  have hφ_le : ∀ r : ℝ, (1 + |r| ^ k) * ‖φ (r • w₀)‖ ≤ D := fun r ↦ by
    have h0 : ‖φ (r • w₀)‖ ≤ D₀ := by simpa [norm_iteratedFDeriv_zero] using hD₀ (r • w₀)
    have hdk : |r| ^ k * ‖φ (r • w₀)‖ ≤ Dk / ‖w₀‖ ^ k := (le_div_iff₀ (pow_pos hw₀_pos k)).mpr <| by
      simpa [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, mul_pow, mul_right_comm]
        using hDk (r • w₀)
    linarith
  let cDen : ℝ := 2 * (2 * Real.pi) ^ (((d + n : ℝ) / 2) + 1)
  have hcDen_pos : 0 < cDen := by positivity
  let C₀ : ℝ := ‖symbolPoly β θ.1 om.1‖ * |headCoord θ.1 + headCoord om.1|
  refine ⟨(C₀ / cDen) * (2 ^ k : ℝ) * D, by positivity, fun p r ↦ ?_⟩
  rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + r ^ 2)]
  have hs1 : |(SignType.sign r : ℝ)| ≤ 1 := by
    rcases lt_trichotomy r 0 with hr | rfl | hr <;> [simp [sign_neg hr]; simp; simp [sign_pos hr]]
  have hkernel : ‖asymptoticKernel d n β r‖ ≤
      |r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ)) / cDen := by
    rw [asymptoticKernel_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcDen_pos]
    refine div_le_div_of_nonneg_right ?_ hcDen_pos.le
    rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg r) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg r) _) (pow_le_one₀ (abs_nonneg _) hs1)
  have hnorm_ray : ‖rayProfileIntegrand v₀ β θ om p r‖ ≤
      (C₀ / cDen) * (|r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ)) * ‖φ (r • w₀)‖) := by
    dsimp [rayProfileIntegrand]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_abs, initFourier_eq_initFourierSchwartz, mkInit_smul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkernel (norm_nonneg _))
      (by positivity)).trans_eq (by ring)
  have hrpow_le : |r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ)) ≤ (1 + |r|) ^ (d + n + β.degree) :=
    (Real.rpow_le_rpow (abs_nonneg r) (by linarith [abs_nonneg r]) (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg r])
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) n])).trans_eq
        (Real.rpow_natCast _ _))
  have hpow_le : (1 + r ^ 2) * |r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ)) ≤
      (2 ^ k : ℝ) * (1 + |r| ^ k) := by
    have hsq_le : 1 + r ^ 2 ≤ (1 + |r|) ^ 2 := by rw [← sq_abs r]; nlinarith [abs_nonneg r]
    have h1 : (1 + r ^ 2) * |r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ)) ≤ (1 + |r|) ^ k :=
      (mul_le_mul hsq_le hrpow_le (Real.rpow_nonneg (abs_nonneg r) _) (by positivity)).trans_eq
        (by dsimp [k]; ring)
    refine h1.trans ?_
    rcases le_or_gt |r| 1 with hr1 | hr1
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg r) k]))
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans_eq (mul_pow 2 |r| k) |>.trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc ‖rayProfileIntegrand v₀ β θ om p r‖ * (1 + r ^ 2)
      ≤ (C₀ / cDen) * (((1 + r ^ 2) * |r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ))) *
          ‖φ (r • w₀)‖) := (mul_le_mul_of_nonneg_right hnorm_ray (by positivity)).trans_eq (by ring)
    _ ≤ (C₀ / cDen) * (2 ^ k : ℝ) * ((1 + |r| ^ k) * ‖φ (r • w₀)‖) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
          (by positivity)).trans_eq (by ring)
    _ ≤ (C₀ / cDen) * (2 ^ k : ℝ) * D := mul_le_mul_of_nonneg_left (hφ_le r) (by positivity)

private lemma measurable_rayProfileIntegrand {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) (β : MultiIndex ((d + 1) + (n + 1)))
    (θ : SphereX d) (om : SphereY n) (p : ℝ) :
    Measurable (rayProfileIntegrand v₀ β θ om p) := by
  let w₀ : InitSpace d n :=
    mkInit (headCoord θ.1 + headCoord om.1) (tailCoords θ.1) (tailCoords om.1)
  have hsign_eq : (fun r : ℝ ↦ (SignType.sign r : ℝ)) =
      fun r ↦ if 0 < r then 1 else if r < 0 then -1 else 0 := funext fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simp [sign_neg hr, hr.not_gt, hr]
    · simp
    · simp [sign_pos hr, hr]
  have hsign_meas : Measurable (fun r : ℝ ↦ (SignType.sign r : ℝ)) :=
    hsign_eq ▸ Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hker : Measurable (fun r : ℝ ↦ asymptoticKernel d n β r) := by
    simp only [asymptoticKernel_def]
    refine (((Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (((hsign_meas.mul measurable_const).mul measurable_const).div_const 4)))).mul
      ((Complex.continuous_ofReal.measurable.comp hsign_meas).pow_const _)).mul
      (Complex.continuous_ofReal.measurable.comp
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable)).div_const _
  have hinit : Continuous (fun r : ℝ ↦ initFourier v₀ (r * (headCoord θ.1 + headCoord om.1))
      (r • tailCoords θ.1) (r • tailCoords om.1)) :=
    (show (fun r : ℝ ↦ initFourier v₀ (r * (headCoord θ.1 + headCoord om.1))
        (r • tailCoords θ.1) (r • tailCoords om.1)) = fun r ↦ initFourierSchwartz v₀ (r • w₀) from
      funext fun r ↦ by rw [initFourier_eq_initFourierSchwartz, mkInit_smul]) ▸
      (initFourierSchwartz v₀).smooth'.continuous.comp (continuous_id.smul continuous_const)
  have hexp : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * ((r * p : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  exact measurable_const.mul ((hexp.measurable.mul hker).mul hinit.measurable)

private lemma integrable_rayProfileIntegrand {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) (β : MultiIndex ((d + 1) + (n + 1)))
    {θ : SphereX d} {om : SphereY n} (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) (p : ℝ) :
    Integrable (rayProfileIntegrand v₀ β θ om p) := by
  obtain ⟨C, hCnn, hC⟩ := rayProfileIntegrand_norm_le v₀ β hnt
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (measurable_rayProfileIntegrand v₀ β θ om p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_nonneg (show 0 ≤ 1 + r ^ 2 by positivity), abs_of_nonneg hCnn] using hC p r

private lemma dyadicLeadBranch_eq {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n) (θ : SphereX d)
    (om : SphereY n) (j : ℤ) {τ : ℝ} (hτ : 0 < τ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
      (leadCoeff d n j τ sgn * ∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))) =
    ((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) *
      ∫ s in Ioi (0 : ℝ), (χTil ((2 : ℝ) ^ (-j) * s) : ℂ) *
        rayProfileIntegrand v₀ β θ om (⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ) (sgn * s) := by
  let N : ℝ := (d + n : ℝ); let p : ℝ := ⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ
  let g : ℝ → ℂ := fun r ↦ ((r ^ (N / 2 - 1) : ℝ) : ℂ) *
    shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
  have hchg : ∫ r in Ioi (0 : ℝ), g r =
      ((2 : ℝ) ^ (-j) : ℝ) • ∫ s in Ioi (0 : ℝ), g ((2 : ℝ) ^ (-j) * s) := by
    have hc := Measure.integral_comp_mul_left ((Ioi (0 : ℝ)).indicator g) ((2 : ℝ) ^ (-j))
    rw [show (fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator g ((2 : ℝ) ^ (-j) * s)) =
        (Ioi (0 : ℝ)).indicator (fun s ↦ g ((2 : ℝ) ^ (-j) * s)) from funext fun s ↦ by
          simp only [Set.indicator_apply, mem_Ioi, mul_pos_iff_of_pos_left hpow_pos],
      show |((2 : ℝ) ^ (-j))⁻¹| = (2 : ℝ) ^ j by
        rw [← zpow_neg, neg_neg, abs_of_pos (by positivity)],
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at hc
    rw [← one_smul ℝ (∫ r in Ioi (0 : ℝ), g r), ← zpow_zero (2 : ℝ), ← neg_add_cancel j,
      zpow_add₀ two_ne_zero, mul_smul, ← hc]
  let cDen : ℝ := 2 * (2 * Real.pi) ^ (N / 2 + 1)
  let cPref : ℂ :=
    ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)
  let expPre : ℂ := Complex.exp (Complex.I * ((sgn * Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))
  have hpref_eq : cPref * leadCoeff d n j τ sgn * (((2 : ℝ) ^ (-j) : ℝ) : ℂ) *
      ((((2 : ℝ) ^ (-j)) ^ (N / 2 - 1) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) / (cDen : ℂ)) * expPre := by
    have h2 : (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) * (2 : ℝ) ^ (-j) *
        ((2 : ℝ) ^ (-j)) ^ (N / 2 - 1) / ((2 : ℝ) ^ j) ^ (N / 2) = 1 := by
      rw [← Real.rpow_intCast 2 (((d + n : ℕ) : ℤ) * j), ← Real.rpow_intCast 2 (-j),
        ← Real.rpow_intCast 2 j, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
      convert Real.rpow_zero (2 : ℝ) using 2; dsimp [N]; push_cast; ring
    have hpi : (2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * (2 * Real.pi) ^ (N / 2) *
        (2 * Real.pi) = ((2 * Real.pi) ^ (N / 2 + 1))⁻¹ := by
      rw [← Real.rpow_intCast (2 * Real.pi) (-(d + n + 2 : ℤ)),
        ← Real.rpow_neg Real.two_pi_pos.le, ← Real.rpow_add Real.two_pi_pos]
      conv_lhs => arg 2; rw [← Real.rpow_one (2 * Real.pi)]
      rw [← Real.rpow_add Real.two_pi_pos]; congr 1; dsimp [N]; push_cast; ring
    let A : ℝ := (2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) *
      ((2 * Real.pi) ^ (N / 2) / (2 * ((2 : ℝ) ^ j * τ) ^ (N / 2))) *
      (2 * Real.pi) * (2 : ℝ) ^ (-j) * ((2 : ℝ) ^ (-j)) ^ (N / 2 - 1)
    have hreal : A = τ ^ (-(N / 2)) / cDen := by
      rw [show A = ((2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * (2 * Real.pi) ^ (N / 2) * (2 * Real.pi)) *
            ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) * (2 : ℝ) ^ (-j) *
              ((2 : ℝ) ^ (-j)) ^ (N / 2 - 1) / ((2 : ℝ) ^ j) ^ (N / 2)) *
            (2 * τ ^ (N / 2))⁻¹ by dsimp [A]; rw [Real.mul_rpow (by positivity) hτ.le]; ring,
        hpi, h2, Real.rpow_neg hτ.le]; dsimp [cDen]; ring
    have hprod : cPref * leadCoeff d n j τ sgn * (((2 : ℝ) ^ (-j) : ℝ) : ℂ) *
        ((((2 : ℝ) ^ (-j)) ^ (N / 2 - 1) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (A : ℂ) * expPre := by
      rw [show cPref = (((2 * Real.pi) ^ (-(d + n + 2 : ℤ)) *
          (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℝ) : ℂ) by dsimp [cPref]; push_cast; rfl]
      dsimp [A, leadCoeff, N, expPre]; push_cast; ring
    rw [hprod, hreal, Complex.ofReal_div, Complex.ofReal_cpow hτ.le]
  rw [show cPref * (leadCoeff d n j τ sgn * ∫ r in Ioi (0 : ℝ), g r) =
      ∫ s in Ioi (0 : ℝ), (cPref * leadCoeff d n j τ sgn * (((2 : ℝ) ^ (-j) : ℝ) : ℂ)) *
        g ((2 : ℝ) ^ (-j) * s) by rw [hchg, Complex.real_smul, integral_const_mul]; ring,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs_pos ↦ ?_
  let r : ℝ := (2 : ℝ) ^ (-j) * s; have hr_pos : 0 < r := mul_pos (by positivity) hs_pos
  have h2jr : (2 : ℝ) ^ j * r = s := by
    dsimp [r]; rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  let θ' : SphereX d := if sgn = 1 then θ else -θ
  let om' : SphereY n := if sgn = 1 then om else -om
  have ⟨hθ', hom', habs_sgn⟩ : θ'.1 = sgn • θ.1 ∧ om'.1 = sgn • om.1 ∧ |sgn| = 1 := by
    rcases hsgn with rfl | rfl <;>
      [simp [θ', om']; simp [θ', om', (by norm_num : (-1 : ℝ) ≠ 1), coe_neg_sphere]]
  have hdyad : dyadicAmp v₀ χTil β j (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1)) =
      ((2 * Real.pi : ℝ) : ℂ) * (s : ℂ) ^ (1 + β.degree) *
        (((sgn : ℝ) : ℂ) ^ β.degree * symbolPoly β θ.1 om.1) *
        (χTil r : ℂ) * ((|headCoord θ.1 + headCoord om.1| : ℝ) : ℂ) *
        initFourier v₀ ((sgn * s) * (headCoord θ.1 + headCoord om.1))
          ((sgn * s) • tailCoords θ.1) ((sgn * s) • tailCoords om.1) := by
    rw [show mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1) = coneParam θ' om' r by
        simp [coneParam_def, hθ', hom', smul_smul, mul_comm],
      dyadicAmp_coneParam v₀ χTil β j θ' om' hr_pos, h2jr, hθ', hom',
      symbolPoly_smul β sgn θ.1 om.1, headCoord_smul, headCoord_smul, ← mul_add, abs_mul,
      habs_sgn, one_mul, tailCoords_smul, tailCoords_smul, mkInit_smul, smul_smul,
      initFourier_eq_initFourierSchwartz, mkInit_smul, mul_comm s sgn]
  have hexp_shift : (2 : ℝ) ^ j * (⟪X, fstX (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))⟫_ℝ -
      ⟪Y, sndY (mkXY ((sgn * r) • θ.1) ((sgn * r) • om.1))⟫_ℝ) = (sgn * s) * p := by
    rw [fstX_mkXY, sndY_mkXY, inner_smul_right, inner_smul_right]; dsimp [p]; rw [← h2jr]; ring
  have hs_pow : ((s ^ (N / 2 - 1) : ℝ) : ℂ) * (s : ℂ) ^ (1 + β.degree) =
      ((s ^ (N / 2 + (β.degree : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast s (1 + β.degree),
      ← Real.rpow_add hs_pos]; congr 2; push_cast; ring
  have ⟨hsign_val, habs_val⟩ : (SignType.sign (sgn * s) : ℝ) = sgn ∧ |sgn * s| = s := by
    rcases hsgn with rfl | rfl <;>
      [simp [sign_pos hs_pos, abs_of_pos hs_pos];
       simp [sign_neg (neg_lt_zero.mpr hs_pos), abs_of_pos hs_pos]]
  dsimp [g, rayProfileIntegrand]
  rw [shiftedDyadicAmp_def, hdyad, hexp_shift, Real.mul_rpow (by positivity) hs_pos.le,
    asymptoticKernel_def, hsign_val, habs_val]
  calc (cPref * leadCoeff d n j τ sgn * (((2 : ℝ) ^ (-j) : ℝ) : ℂ)) *
        (((((2 : ℝ) ^ (-j)) ^ (N / 2 - 1) * s ^ (N / 2 - 1) : ℝ) : ℂ) * _)
      = (cPref * leadCoeff d n j τ sgn * (((2 : ℝ) ^ (-j) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (-j)) ^ (N / 2 - 1) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) *
        (((s ^ (N / 2 - 1) : ℝ) : ℂ) * (s : ℂ) ^ (1 + β.degree)) *
        (((sgn : ℝ) : ℂ) ^ β.degree * symbolPoly β θ.1 om.1 *
          (χTil r : ℂ) * ((|headCoord θ.1 + headCoord om.1| : ℝ) : ℂ) *
          initFourier v₀ ((sgn * s) * (headCoord θ.1 + headCoord om.1))
            ((sgn * s) • tailCoords θ.1) ((sgn * s) • tailCoords om.1) *
          Complex.exp (Complex.I * (((sgn * s) * p : ℝ) : ℂ))) := by push_cast; ring
    _ = _ := by rw [hpref_eq, hs_pow]; ring

private lemma dyadicLead_eq_tau_rpow_mul_integral {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    (X : SpaceX d) (Y : SpaceY n) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) (j : ℤ) {τ : ℝ} (hτ : 0 < τ) :
    ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
      (leadCoeff d n j τ 1 * (∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
          shiftedDyadicAmp v₀ χTil β X Y j (mkXY (r • θ.1) (r • om.1))) +
        leadCoeff d n j τ (-1) * (∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
          shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((-r) • θ.1) ((-r) • om.1)))) =
      ((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) *
        ∫ r : ℝ, (χTil ((2 : ℝ) ^ (-j) * |r|) : ℂ) *
          rayProfileIntegrand v₀ β θ om (⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ) r := by
  let p : ℝ := ⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ
  let F : ℝ → ℂ := fun r ↦ (χTil ((2 : ℝ) ^ (-j) * |r|) : ℂ) * rayProfileIntegrand v₀ β θ om p r
  have hpos := dyadicLeadBranch_eq v₀ χTil β X Y θ om j hτ (Or.inl rfl)
  have hneg := dyadicLeadBranch_eq v₀ χTil β X Y θ om j hτ (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hpos hneg
  have hpos_eq : ∫ s in Ioi (0 : ℝ), (χTil ((2 : ℝ) ^ (-j) * s) : ℂ) *
      rayProfileIntegrand v₀ β θ om p s = ∫ s in Ioi (0 : ℝ), F s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by dsimp [F]; rw [abs_of_pos hs]
  have hneg_eq : ∫ s in Ioi (0 : ℝ), (χTil ((2 : ℝ) ^ (-j) * s) : ℂ) *
      rayProfileIntegrand v₀ β θ om p (-s) = ∫ u in Iio (0 : ℝ), F u := by
    have hcomp := Measure.integral_comp_mul_left ((Iio (0 : ℝ)).indicator F) (-1)
    rw [show (fun s : ℝ ↦ (Iio (0 : ℝ)).indicator F ((-1) * s)) =
        (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ F (-s)) from funext fun s ↦ by
          simp [Set.indicator_apply],
      show |(-1 : ℝ)⁻¹| = 1 by norm_num, one_smul, integral_indicator measurableSet_Ioi,
      integral_indicator measurableSet_Iio] at hcomp
    rw [← hcomp]; exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      dsimp [F]; rw [abs_neg, abs_of_pos hs]
  obtain ⟨B₀, hB₀⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  have hF_int : Integrable F :=
    ((integrable_rayProfileIntegrand v₀ β hnt p).norm.const_mul (max 0 B₀)).mono'
      ((Complex.continuous_ofReal.comp (hχ.contDiff.continuous.comp
        (continuous_const.mul continuous_abs))).measurable.mul
        (measurable_rayProfileIntegrand v₀ β θ om p)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ by
        have hχ_le : |χTil ((2 : ℝ) ^ (-j) * |r|)| ≤ max 0 B₀ :=
          (by simpa [Real.norm_eq_abs] using hB₀ _ : |χTil _| ≤ B₀).trans (le_max_right 0 B₀)
        dsimp [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _))
  have hsplit : (∫ u in Ioi (0 : ℝ), F u) + ∫ u in Iio (0 : ℝ), F u = ∫ r : ℝ, F r := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_add (hF_int.indicator measurableSet_Ioi) (hF_int.indicator measurableSet_Iio)]
    refine integral_congr_ae (ae_iff.mpr (measure_mono_null (fun r hr ↦ ?_) (measure_singleton 0)))
    by_contra hr0; rcases lt_or_gt_of_ne hr0 with hlt | hgt
    · simp [Set.indicator_apply, hlt, hlt.not_gt] at hr
    · simp [Set.indicator_apply, hgt, not_lt_of_gt hgt] at hr
  rw [mul_add, hpos, hneg, hpos_eq, hneg_eq, ← mul_add, hsplit]

private lemma tsum_lintegral_cutoff_dom {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    {C_dom : ℝ} (hC_dom_nn : 0 ≤ C_dom) :
    let hDom : ℝ → ℝ := fun r ↦ C_dom * (1 + r ^ 2)⁻¹
    let fAbs : ℤ → ℝ → ℝ := fun j r ↦ |χTil ((2 : ℝ) ^ (-j) * |r|)| * hDom r
    (∀ j : ℤ, Integrable (fAbs j)) ∧
    (∑' j : ℤ, ∫⁻ r : ℝ, ENNReal.ofReal (fAbs j r) ≠ ⊤) ∧
    Summable (fun j : ℤ ↦ ∫ r : ℝ, fAbs j r) := by
  intro hDom fAbs
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := exists_tsum_abs_isDyadicCutoff_le hχ
  obtain ⟨B₀, hB₀⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  have hhDom_nn : ∀ r : ℝ, 0 ≤ hDom r := fun r ↦ by dsimp [hDom]; positivity
  have hhDom_int : Integrable hDom := integrable_inv_one_add_sq.const_mul C_dom
  have hen {a : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal a = ‖a‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ha]
  have hfAbs_meas : ∀ j : ℤ, Measurable (fAbs j) := fun j ↦
    (hχ.contDiff.continuous.comp (continuous_const.mul continuous_abs)).abs.measurable.mul
      (measurable_const.mul (measurable_const.add (measurable_id.pow_const 2)).inv)
  have hfAbs_int : ∀ j : ℤ, Integrable (fAbs j) := fun j ↦
    (hhDom_int.const_mul (max 0 B₀)).mono' (hfAbs_meas j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ by
        have hB : |χTil ((2 : ℝ) ^ (-j) * |r|)| ≤ max 0 B₀ :=
          (by simpa [Real.norm_eq_abs] using hB₀ _ : |χTil _| ≤ B₀).trans (le_max_right 0 B₀)
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hhDom_nn r))]
        exact mul_le_mul_of_nonneg_right hB (hhDom_nn r))
  have hsum_ne_top : ∑' j : ℤ, ∫⁻ r : ℝ, ENNReal.ofReal (fAbs j r) ≠ ⊤ := by
    rw [← lintegral_tsum fun j ↦ (hfAbs_meas j).ennreal_ofReal.aemeasurable]
    have hpt : ∀ r : ℝ, ∑' j : ℤ, ENNReal.ofReal (fAbs j r) ≤ ENNReal.ofReal (Mχ * hDom r) := by
      intro r; by_cases hr0 : r = 0
      · subst hr0; simp [fAbs, image_eq_zero_of_notMem_tsupport
          fun hm ↦ (hχ.tsupport_subset_Ioi hm).false]
      · obtain ⟨hsum_χ, _⟩ := hMχ (abs_pos.mpr hr0)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (abs_nonneg _) (hhDom_nn r))
          (hsum_χ.mul_right (hDom r))]
        exact ENNReal.ofReal_le_ofReal (by rw [tsum_mul_right]; gcongr)
    have hdom_lt : ∫⁻ r : ℝ, ENNReal.ofReal (Mχ * hDom r) < ⊤ := by
      rw [show (fun r ↦ ENNReal.ofReal (Mχ * hDom r)) = (fun r ↦ ‖Mχ * hDom r‖ₑ) from
          funext fun r ↦ hen (mul_nonneg hMχ_nn (hhDom_nn r)),
        ← ofReal_integral_norm_eq_lintegral_eNorm (hhDom_int.const_mul Mχ)]
      exact ENNReal.ofReal_lt_top
    exact ((lintegral_mono hpt).trans_lt hdom_lt).ne
  refine ⟨hfAbs_int, hsum_ne_top, (ENNReal.summable_toReal hsum_ne_top).congr fun j ↦ ?_⟩
  rw [show (fun r ↦ ENNReal.ofReal (fAbs j r)) = (fun r ↦ ‖fAbs j r‖ₑ) from
      funext fun r ↦ hen (mul_nonneg (abs_nonneg _) (hhDom_nn r)),
    ← ofReal_integral_norm_eq_lintegral_eNorm (hfAbs_int j),
    show ∫ r : ℝ, ‖fAbs j r‖ = ∫ r : ℝ, fAbs j r from integral_congr_ae
      (Filter.Eventually.of_forall fun r ↦
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hhDom_nn r))),
    ENNReal.toReal_ofReal (integral_nonneg fun r ↦ mul_nonneg (abs_nonneg _) (hhDom_nn r))]

private lemma exists_dyadicConeIntegral_ray_decomp {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ (C : ℝ) (w : ℤ → ℝ), 0 ≤ C ∧ Summable w ∧ (∀ j : ℤ, 0 ≤ w j) ∧
      ∀ (X : SpaceX d) (Y : SpaceY n), headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R →
        ∀ {τ : ℝ}, τ₀ ≤ τ →
          (∀ j : ℤ, ‖((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
              ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
              dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ)‖ ≤ w j) ∧
          ‖(∑' j : ℤ, ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
              ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
              dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ)) -
            ((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) *
              asymptoticProfile (v₀ : InitSpace d n → ℂ) β θ om (⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ)‖ ≤
            C * τ ^ (-(((d + n + 1 : ℝ) / 2))) := by
  classical
  obtain ⟨m, U, κ, I', I'', hdisj, huniv, _, hκ_smooth, _, hκ_supp, _, hκ_sum, hI'', hI'⟩ :=
    exists_conePartition_of_unity hd hn v₀ hχ β hnt hR hτ₀
  let M : ℕ := d + n + β.degree + 2
  let cI : Fin m → ℝ := fun i ↦
    if hi : i ∈ I' then (hI' i hi M).choose
    else if hi2 : i ∈ I'' then (hI'' i hi2).2.choose else 0
  have hcI_nn : ∀ i, 0 ≤ cI i := fun i ↦ by
    dsimp [cI]; split_ifs with hi hi2
    exacts [(hI' i hi M).choose_spec.1, (hI'' i hi2).2.choose_spec.1, le_rfl]
  let B_τ : ℝ := τ₀ ^ (-(((d + n : ℝ) - 1) / 2 + (β.degree : ℝ)))
  let A_τ : ℝ := max 1 B_τ
  let C_rem : ℝ := (2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * A_τ * ∑ i : Fin m, cI i
  have hC_rem_nn : 0 ≤ C_rem := mul_nonneg (mul_nonneg (zpow_nonneg Real.two_pi_pos.le _)
    (by positivity)) (Finset.sum_nonneg fun i _ ↦ hcI_nn i)
  obtain ⟨C_dom, hC_dom_nn, hC_dom⟩ := rayProfileIntegrand_norm_le v₀ β hnt
  let hDom : ℝ → ℝ := fun r ↦ C_dom * (1 + r ^ 2)⁻¹
  let fAbs : ℤ → ℝ → ℝ := fun j r ↦ |χTil ((2 : ℝ) ^ (-j) * |r|)| * hDom r
  obtain ⟨hfAbs_int, hsum_fAbs_ne_top, hsum_int_fAbs⟩ := tsum_lintegral_cutoff_dom hχ hC_dom_nn
  let w : ℤ → ℝ := fun j ↦ τ₀ ^ (-((d + n : ℝ) / 2)) * (∫ r : ℝ, fAbs j r) +
    (C_rem * τ₀ ^ (-(((d + n + 1 : ℝ) / 2)))) * (2 : ℝ) ^ (-|j|)
  have hw_sum : Summable w := (hsum_int_fAbs.mul_left _).add (summable_zpow_neg_abs.mul_left _)
  let C_asymp : ℝ := C_rem * ∑' j : ℤ, (2 : ℝ) ^ (-|j|)
  refine ⟨C_asymp, w, mul_nonneg hC_rem_nn (tsum_nonneg fun _ ↦ zpow_nonneg zero_le_two _),
    hw_sum, fun j ↦ add_nonneg (mul_nonneg (Real.rpow_nonneg hτ₀.le _) (integral_nonneg fun r ↦
      mul_nonneg (abs_nonneg _) (by dsimp [hDom]; positivity))) (by positivity),
    fun X Y hXY hXY_R {τ} hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  have hrpow_anti : ∀ c : ℝ, 0 ≤ c → τ ^ (-c) ≤ τ₀ ^ (-c) := fun c hc ↦ by
    rw [Real.rpow_neg hτ_pos.le, Real.rpow_neg hτ₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hτ₀ _) (Real.rpow_le_rpow hτ₀.le hτ hc)
  let p : ℝ := ⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ; let E_rem : ℝ := τ ^ (-(((d + n + 1 : ℝ) / 2)))
  let leadTerm : ℤ → ℂ := fun j ↦ ((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) *
    ∫ r : ℝ, (χTil ((2 : ℝ) ^ (-j) * |r|) : ℂ) * rayProfileIntegrand v₀ β θ om p r
  have hrem : ∀ j : ℤ, ‖((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
        ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
        dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ) - leadTerm j‖ ≤
      C_rem * (2 : ℝ) ^ (-|j|) * E_rem := fun j ↦ by
    have hsum_b : ∑ i ∈ I', (cutoffLeadBranch v₀ χTil β X Y θ om (κ i) j τ 1 +
          cutoffLeadBranch v₀ χTil β X Y θ om (κ i) j τ (-1)) =
        leadCoeff d n j τ 1 * (∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
          shiftedDyadicAmp v₀ χTil β X Y j (mkXY (r • θ.1) (r • om.1))) +
        leadCoeff d n j τ (-1) * (∫ r in Ioi (0 : ℝ), ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
          shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((-r) • θ.1) ((-r) • om.1))) := by
      have hp1 := sum_stationary_rayBranch_eq v₀ hχ β X Y θ om hκ_smooth hκ_supp hκ_sum
        hdisj huniv (fun i hi ↦ (hI'' i hi).1) j (Or.inl rfl)
      have hp2 := sum_stationary_rayBranch_eq v₀ hχ β X Y θ om hκ_smooth hκ_supp hκ_sum
        hdisj huniv (fun i hi ↦ (hI'' i hi).1) j (Or.inr rfl)
      simp only [one_mul, neg_one_mul] at hp1 hp2
      simp only [cutoffLeadBranch, one_mul, neg_one_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hp1, hp2]
    let pNorm : ℝ := (2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j)
    let pref : ℂ := ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)
    have hpref_norm : ‖pref‖ = pNorm := by
      rw [show pref = (pNorm : ℂ) by dsimp [pref, pNorm]; push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    let f₁ : Fin m → ℂ := fun i ↦ cutoffRayIntegral v₀ χTil β X Y θ om (κ i) j τ -
      (cutoffLeadBranch v₀ χTil β X Y θ om (κ i) j τ 1 +
        cutoffLeadBranch v₀ χTil β X Y θ om (κ i) j τ (-1))
    let f₂ : Fin m → ℂ := fun i ↦ cutoffRayIntegral v₀ χTil β X Y θ om (κ i) j τ
    have hdiff : pref * dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ) - leadTerm j =
        pref * (∑ i ∈ I', f₁ i + ∑ i ∈ I'', f₂ i) := by
      dsimp only [leadTerm, p, pref, f₁, f₂]
      rw [dyadicConeIntegral_eq_sum_cutoffRayIntegral v₀ hχ β X Y θ om
          hκ_smooth hκ_sum hdisj huniv j τ,
        ← dyadicLead_eq_tau_rpow_mul_integral v₀ hχ β X Y hnt j hτ_pos, ← hsum_b]
      simp only [Finset.sum_sub_distrib]; ring
    let pRem : ℝ := (2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * (2 : ℝ) ^ (-|j|) * E_rem
    have hpRem_nn : 0 ≤ pRem := by positivity
    let q := (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ))
    let sden := τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M
    have hbd_I' : ∀ i ∈ I', ‖pref‖ * ‖f₁ i‖ ≤ (A_τ * cI i) * pRem := fun i hi ↦ by
      have hi_bd := (hI' i hi M).choose_spec.2 X Y hXY_R hτ_pos j
      dsimp only at hi_bd
      rw [show (hI' i hi M).choose = cI i from by dsimp [cI]; split_ifs; rfl,
        ← cutoffLeadBranch_sum_eq] at hi_bd
      have hstat := stationary_zpow_bound (deg := β.degree) hd hn j
      have hle : ‖pref‖ * ‖f₁ i‖ ≤ cI i * pRem := by
        rw [hpref_norm]
        refine (mul_le_mul_of_nonneg_left hi_bd (by positivity)).trans ?_
        rw [show pNorm * (cI i * q / sden) = cI i * ((2 * Real.pi) ^ (-(d + n + 2 : ℤ)) *
            ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) * q / (1 + (2 : ℝ) ^ j) ^ M) * E_rem) by
          dsimp [pNorm, q, sden, E_rem]; rw [Real.rpow_neg hτ_pos.le, div_eq_mul_inv, mul_inv]
          ring]
        dsimp [pRem, M, q]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by push_cast at hstat ⊢; exact hstat) (by positivity)) (by positivity)) (hcI_nn i)
      exact hle.trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hcI_nn i) (le_max_left _ _)) hpRem_nn)
    have hbd_I'' : ∀ i ∈ I'', ‖pref‖ * ‖f₂ i‖ ≤ (A_τ * cI i) * pRem := fun i hi ↦ by
      have h1 := (hI'' i hi).2.choose_spec.2 X Y hXY hXY_R τ hτ j
      rw [show (hI'' i hi).2.choose = cI i from by
        dsimp [cI]; split_ifs with h1
        exacts [False.elim (Finset.disjoint_left.mp hdisj h1 hi), rfl]] at h1
      have hτ_bd := nonstationary_tau_bound (deg := β.degree) hd hn hτ₀ hτ
      have h2_eq : (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) /
          (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) = (2 : ℝ) ^ (-|j|) := by
        rw [zpow_add₀ two_ne_zero, zpow_neg]; field_simp
      have hle : ‖pref‖ * ‖f₂ i‖ ≤ (B_τ * cI i) * pRem := by
        rw [hpref_norm]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
        rw [show pNorm * (cI i / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) *
              τ ^ (d + n + β.degree))) =
            cI i * ((2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) /
              (2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|)) * (τ ^ (d + n + β.degree))⁻¹) by
          dsimp [pNorm]; ring, h2_eq,
          show (B_τ * cI i) * pRem =
            cI i * ((2 * Real.pi) ^ (-(d + n + 2 : ℤ)) * (2 : ℝ) ^ (-|j|) * (B_τ * E_rem)) by
          dsimp [pRem]; ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_bd (by positivity))
          (hcI_nn i)
      exact hle.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hcI_nn i)) hpRem_nn)
    change ‖pref * dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ) - leadTerm j‖ ≤ _
    rw [hdiff, norm_mul]
    calc ‖pref‖ * ‖∑ i ∈ I', f₁ i + ∑ i ∈ I'', f₂ i‖
        ≤ ∑ i ∈ I', ‖pref‖ * ‖f₁ i‖ + ∑ i ∈ I'', ‖pref‖ * ‖f₂ i‖ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)))
            (norm_nonneg _)
      _ ≤ ∑ i ∈ I', (A_τ * cI i) * pRem + ∑ i ∈ I'', (A_τ * cI i) * pRem :=
          add_le_add (Finset.sum_le_sum hbd_I') (Finset.sum_le_sum hbd_I'')
      _ = C_rem * (2 : ℝ) ^ (-|j|) * E_rem := by
          rw [← Finset.sum_union hdisj, huniv, ← Finset.sum_mul, ← Finset.mul_sum]
          dsimp [C_rem, pRem]; ring
  have hlead_norm : ∀ j : ℤ, ‖leadTerm j‖ ≤ τ₀ ^ (-((d + n : ℝ) / 2)) * ∫ r : ℝ, fAbs j r :=
    fun j ↦ by
      have hτ_norm : ‖(τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)‖ = τ ^ (-((d + n : ℝ) / 2)) := by
        rw [← Complex.ofReal_cpow hτ_pos.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hτ_pos.le _)]
      have hint_le : ‖∫ r : ℝ, (χTil ((2 : ℝ) ^ (-j) * |r|) : ℂ) *
            rayProfileIntegrand v₀ β θ om p r‖ ≤ ∫ r : ℝ, fAbs j r :=
        (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hfAbs_int j)
          (Filter.Eventually.of_forall fun r ↦ by
            dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hC_dom p r) (abs_nonneg _)))
      dsimp [leadTerm]; rw [norm_mul, hτ_norm]
      exact mul_le_mul (hrpow_anti _ (by positivity)) hint_le (norm_nonneg _)
        (Real.rpow_nonneg hτ₀.le _)
  have hT_le : ∀ j : ℤ,
      ‖((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ)‖ ≤ w j := fun j ↦
    (norm_le_insert' _ (leadTerm j)).trans ((add_le_add (hlead_norm j) (hrem j)).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hrpow_anti _ (by positivity))
        (mul_nonneg hC_rem_nn (zpow_nonneg zero_le_two (-|j|)))).trans_eq (by ring))))
  have hlead_tsum : ∑' j : ℤ, leadTerm j = ((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) *
      asymptoticProfile (v₀ : InitSpace d n → ℂ) β θ om p := by
    let F_j : ℤ → ℝ → ℂ := fun j r ↦
      (χTil ((2 : ℝ) ^ (-j) * |r|) : ℂ) * rayProfileIntegrand v₀ β θ om p r
    have hF_meas : ∀ j : ℤ, AEStronglyMeasurable (F_j j) volume := fun j ↦
      ((Complex.continuous_ofReal.comp
        (hχ.contDiff.continuous.comp (continuous_const.mul continuous_abs))).measurable.mul
        (measurable_rayProfileIntegrand v₀ β θ om p)).aestronglyMeasurable
    have hF_enorm : ∑' j : ℤ, ∫⁻ r : ℝ, ‖F_j j r‖ₑ ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_fAbs_ne_top (tsum_le_tsum fun j ↦ lintegral_mono fun r ↦ by
        rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hC_dom p r) (abs_nonneg _)))
    have hsum_pt : (fun r : ℝ ↦ ∑' j : ℤ, F_j j r) =ᵐ[volume]
        rayProfileIntegrand v₀ β θ om p := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton (0 : ℝ))
      by_contra hr0; apply hr
      simpa [F_j] using ((Complex.ofRealCLM.hasSum (hχ.hasSum_dyadic (abs_pos.mpr hr0))).mul_right
        (rayProfileIntegrand v₀ β θ om p r)).tsum_eq
    dsimp [leadTerm]
    rw [tsum_mul_left, ← integral_tsum hF_meas hF_enorm, integral_congr_ae hsum_pt,
      asymptoticProfile_eq_integral]
  have hlead_sum : Summable leadTerm :=
    Summable.of_norm_bounded (hsum_int_fAbs.mul_left _) hlead_norm
  have hT_sum : Summable (fun j : ℤ ↦ ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
      dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ)) :=
    Summable.of_norm_bounded hw_sum hT_le
  refine ⟨hT_le, ?_⟩
  rw [← hlead_tsum, ← (hT_sum.hasSum.sub hlead_sum.hasSum).tsum_eq]
  have hmaj := (summable_zpow_neg_abs.mul_left C_rem).mul_right E_rem
  calc ‖∑' j : ℤ, (((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
          ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ) - leadTerm j)‖
      ≤ ∑' j : ℤ, C_rem * (2 : ℝ) ^ (-|j|) * E_rem := tsum_of_norm_bounded hmaj.hasSum hrem
    _ = C_asymp * E_rem := by dsimp [C_asymp]; rw [tsum_mul_right, tsum_mul_left]

/-- Quantitative ray asymptotic for the
rescaled dyadic cone integral series along characteristic rays $(X + \tau\theta, Y + \tau\omega)$
with $X_0 + Y_0 = 0$, $\|X\| + \|Y\| \le R$, $\theta_0 + \omega_0 \ne 0$, and $\tau \ge \tau_0$. -/
theorem dyadicConeIntegral_ray_asymptotic {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X : SpaceX d) (Y : SpaceY n), headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R →
        ∀ {τ : ℝ}, τ₀ ≤ τ →
          Summable (fun j : ℤ ↦ ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
            ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
            dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ)) ∧
          ‖(∑' j : ℤ, ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
              ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
              dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ)) -
            ((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) *
              asymptoticProfile (v₀ : InitSpace d n → ℂ) β θ om (⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ)‖ ≤
            C * τ ^ (-(((d + n + 1 : ℝ) / 2))) := by
  obtain ⟨C, _, hC_nn, hw_sum, _, h⟩ :=
    exists_dyadicConeIntegral_ray_decomp hd hn v₀ hχ β hnt hR hτ₀
  exact ⟨C, hC_nn, fun X Y hXY hR' {τ} hτ ↦
    ⟨Summable.of_norm_bounded hw_sum (h X Y hXY hR' hτ).1, (h X Y hXY hR' hτ).2⟩⟩

/-- Uniformly summable majorant for the rescaled dyadic cone
integral series along characteristic rays $(X + \tau\theta, Y + \tau\omega)$ for
$X_0 + Y_0 = 0$, $\|X\| + \|Y\| \le R$, and $\tau \ge \tau_0$. -/
theorem dyadicConeIntegral_ray_summable_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ w : ℤ → ℝ, Summable w ∧ (∀ j : ℤ, 0 ≤ w j) ∧
      ∀ (X : SpaceX d) (Y : SpaceY n), headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R →
        ∀ {τ : ℝ}, τ₀ ≤ τ → ∀ j : ℤ,
          ‖((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
              ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
              dyadicConeIntegral v₀ χTil β j (charRay X Y θ om τ)‖ ≤ w j := by
  obtain ⟨_, w, _, hw_sum, hw_nn, h⟩ :=
    exists_dyadicConeIntegral_ray_decomp hd hn v₀ hχ β hnt hR hτ₀
  exact ⟨w, hw_sum, hw_nn, fun X Y hXY hR' {τ} hτ j ↦ (h X Y hXY hR' hτ).1 j⟩

/-! ### 4. Locally Uniform Summability on Compact Subsets Off $\{x_0 + y_0 = 0\}$ -/

private lemma uniform_bound_on_signed_compact {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {K : Set (Spacetime d n)} (hK : IsCompact K)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hK_pos : ∀ z ∈ K, 0 < sgn * upsilon0 z) :
    ∃ w : ℤ → ℝ, Summable w ∧ (∀ j : ℤ, 0 ≤ w j) ∧ ∀ z ∈ K, ∀ j : ℤ,
      ‖((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          dyadicConeIntegral v₀ χTil β j z‖ ≤ w j := by
  by_cases hKne : K.Nonempty
  · let e₀X : SphereX d := ⟨EuclideanSpace.single 0 (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single, norm_one])⟩
    let e₀Y : SphereY n := ⟨EuclideanSpace.single 0 (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single, norm_one])⟩
    let θ : SphereX d := if sgn = 1 then e₀X else -e₀X
    let om : SphereY n := if sgn = 1 then e₀Y else -e₀Y
    have hθ_head : headCoord θ.1 = sgn := by
      rcases hsgn with rfl | rfl <;>
        [simp [θ, e₀X, headCoord_def];
         simp [θ, (by norm_num : (-1 : ℝ) ≠ 1), coe_neg_sphere, e₀X, headCoord_def]]
    have hom_head : headCoord om.1 = sgn := by
      rcases hsgn with rfl | rfl <;>
        [simp [om, e₀Y, headCoord_def];
         simp [om, (by norm_num : (-1 : ℝ) ≠ 1), coe_neg_sphere, e₀Y, headCoord_def]]
    have hnt : headCoord θ.1 + headCoord om.1 ≠ 0 := by
      rw [hθ_head, hom_head]; rcases hsgn with rfl | rfl <;> norm_num
    obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall 0
    have hcont_u : Continuous (fun z : Spacetime d n ↦ sgn * upsilon0 z) :=
      continuous_const.mul contDiff_upsilon0.continuous
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK.exists_isMinOn hKne hcont_u.continuousOn
    obtain ⟨w, hw_sum, hw_nn, hw_bd⟩ := dyadicConeIntegral_ray_summable_bound hd hn v₀ hχ β hnt
      (R := 4 * max R_K 0) (by positivity) (half_pos (hK_pos z₀ hz₀_mem))
    refine ⟨w, hw_sum, hw_nn, fun z hz j ↦ ?_⟩
    let τ : ℝ := (sgn * upsilon0 z) / 2
    let X : SpaceX d := fstX z - τ • θ.1; let Y : SpaceY n := sndY z - τ • om.1
    have hXY_head : headCoord X + headCoord Y = 0 := by
      have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hτ_sgn : τ * sgn = upsilon0 z / 2 := by
        dsimp [τ]; rw [div_mul_eq_mul_div, mul_comm sgn (upsilon0 z), mul_assoc, hsgn_sq, mul_one]
      dsimp [X, Y]
      rw [headCoord_sub, headCoord_sub, headCoord_smul, headCoord_smul, hθ_head, hom_head, hτ_sgn]
      linarith [upsilon0_def z]
    have hfst : ‖fstX z‖ ≤ ‖z‖ := by
      nlinarith [norm_sq_spacetime_eq z, norm_nonneg (fstX z), norm_nonneg (sndY z), norm_nonneg z]
    have hsnd : ‖sndY z‖ ≤ ‖z‖ := by
      nlinarith [norm_sq_spacetime_eq z, norm_nonneg (fstX z), norm_nonneg (sndY z), norm_nonneg z]
    have hτ_abs : |τ| ≤ ‖z‖ := by
      have h1 : |headCoord (fstX z)| ≤ ‖fstX z‖ :=
        (headCoord_def (fstX z)).symm ▸ Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (fstX z) 0
      have h2 : |headCoord (sndY z)| ≤ ‖sndY z‖ :=
        (headCoord_def (sndY z)).symm ▸ Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (sndY z) 0
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      dsimp [τ]; rw [abs_div, abs_two, abs_mul, hsgn_abs, one_mul, upsilon0_def]
      exact div_le_of_le_mul₀ (by positivity) (norm_nonneg z) ((abs_add_le _ _).trans (by linarith))
    have hXY_norm : ‖X‖ + ‖Y‖ ≤ 4 * max R_K 0 := by
      have hz_R := (mem_closedBall_zero_iff.mp (hR_K hz)).trans (le_max_left R_K 0)
      have hX_le : ‖X‖ ≤ 2 * ‖z‖ := (norm_sub_le _ _).trans
        (by rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere θ, mul_one]; linarith)
      have hY_le : ‖Y‖ ≤ 2 * ‖z‖ := (norm_sub_le _ _).trans
        (by rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere om, mul_one]; linarith)
      linarith
    rw [show z = charRay X Y θ om τ by simp [charRay_def, X, Y]]
    exact hw_bd X Y hXY_head hXY_norm (div_le_div_of_nonneg_right (hz₀_min hz) two_pos.le) j
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨fun _ ↦ 0, summable_zero, fun _ ↦ le_rfl, fun z hz ↦ False.elim (by simp [hKne] at hz)⟩

/-- Locally uniform absolute summability of the rescaled dyadic cone integral series on any
compact subset $K \subseteq \mathbb{R}^{N+2} \setminus \{x_0 + y_0 = 0\}$ off the characteristic
hyperplane. -/
theorem dyadicConeIntegral_series_uniform_bound_on_compact {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {K : Set (Spacetime d n)} (hK : IsCompact K)
    (hK_sub : K ⊆ (charHyperplane d n)ᶜ) :
    ∃ w : ℤ → ℝ, Summable w ∧ (∀ j : ℤ, 0 ≤ w j) ∧ ∀ z ∈ K, ∀ j : ℤ,
      ‖((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          dyadicConeIntegral v₀ χTil β j z‖ ≤ w j := by
  have hups_ne : ∀ z ∈ K, upsilon0 z ≠ 0 := fun z hz ↦ by
    have hz' := hK_sub hz; rwa [mem_compl_iff, mem_charHyperplane_iff, ← upsilon0_def] at hz'
  obtain ⟨wp, hwp_sum, hwp_nn, hwp_bd⟩ := uniform_bound_on_signed_compact hd hn v₀ hχ β
    (hK.inter_right (isClosed_le continuous_const contDiff_upsilon0.continuous))
    (Or.inl rfl) fun z hz ↦ by rw [one_mul]; exact lt_of_le_of_ne hz.2 (hups_ne z hz.1).symm
  obtain ⟨wn, hwn_sum, hwn_nn, hwn_bd⟩ := uniform_bound_on_signed_compact hd hn v₀ hχ β
    (hK.inter_right (isClosed_le contDiff_upsilon0.continuous continuous_const))
    (Or.inr rfl) fun z hz ↦ by
      rw [neg_one_mul]; exact neg_pos.mpr (lt_of_le_of_ne hz.2 (hups_ne z hz.1))
  refine ⟨fun j ↦ wp j + wn j, hwp_sum.add hwn_sum, fun j ↦ add_nonneg (hwp_nn j) (hwn_nn j),
    fun z hz j ↦ ?_⟩
  rcases le_total 0 (upsilon0 z) with hge | hle
  · exact (hwp_bd z ⟨hz, hge⟩ j).trans (le_add_of_nonneg_right (hwn_nn j))
  · exact (hwn_bd z ⟨hz, hle⟩ j).trans (le_add_of_nonneg_left (hwp_nn j))

end Papers.arxiv_2605_05839

end
