module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.EnergyOperators

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Localized and Weighted Variational Eigenvalue Problems

Variational characterization, compactness-based attainment on the finite-dimensional energy sphere,
and discrete Euler–Lagrange equations for the general weighted Dirichlet $p$-Laplacian eigenvalue
`weightedEigenvalue` and the localized variational eigenvalue `localizedEigenvalue`
(`arXiv:2607.08405`), proved under standard Lean axioms.

## Main declarations

- **Energy-sphere compactness**: `isCompact_energySphere`.
- **General weighted variational eigenvalue**: `weightedEigenvalue`, `weightedEigenvalue_nonneg`,
  `weightedEigenvalue_le_div`, `weightedEigenvalue_attained`, `weightedEigenvalue_pos`.
- **Localized variational eigenvalue**: `localizedEigenvalue`,
  `localizedEigenvalue_eq_weightedEigenvalue`, `localizedEigenvalue_nonneg`,
  `localizedEigenvalue_le_div`, `localizedEigenvalue_attained`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 2.4: `localizedEigenvalue`,
  `localizedEigenvalue_eq_weightedEigenvalue`, `localizedEigenvalue_nonneg`,
  `localizedEigenvalue_le_div`, `localizedEigenvalue_attained`.
- Section 4 (first weighted Dirichlet eigenvalue attainment and Euler–Lagrange equation):
  `weightedEigenvalue`, `weightedEigenvalue_nonneg`, `weightedEigenvalue_le_div`,
  `weightedEigenvalue_attained`, `weightedEigenvalue_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

open WeightedGraph

/-! ### Calculus, Scaling, and Energy-Sphere Helpers -/

section Helpers

variable {V : Type*}

private lemma signedPow_mul_of_nonneg {β : ℝ} (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    signedPow β (c * t) = c ^ β * signedPow β t := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_mul, signedPow_zero, Real.zero_rpow hβ.ne', zero_mul]
  · rcases eq_or_ne t 0 with rfl | ht
    · rw [mul_zero, signedPow_zero, mul_zero]
    · rw [signedPow_def, signedPow_def, abs_mul, abs_of_pos hcpos,
        Real.mul_rpow hcpos.le (abs_nonneg _),
        show c ^ (β - 1) * |t| ^ (β - 1) * (c * t) =
          (c ^ (β - 1) * c) * (|t| ^ (β - 1) * t) by ring,
        ← Real.rpow_add_one hcpos.ne', sub_add_cancel]

private lemma pLaplacian_smul_of_nonneg {G : SimpleGraph V} [G.LocallyFinite]
    (ω : V → V → ℝ) (μ : V → ℝ) {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c)
    (u : V → ℝ) (x : V) :
    G.pLaplacian ω μ p (c • u) x = c ^ (p - 1) * G.pLaplacian ω μ p u x := by
  rw [pLaplacian_eq_signedPow_sum, pLaplacian_eq_signedPow_sum]
  have hsum : (∑ y ∈ G.neighborFinset x, ω x y * signedPow (p - 1) ((c • u) y - (c • u) x)) =
      c ^ (p - 1) * ∑ y ∈ G.neighborFinset x, ω x y * signedPow (p - 1) (u y - u x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, signedPow_mul_of_nonneg (sub_pos.mpr hp) hc]
    ring
  rw [hsum]; ring

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * signedPow (p - 1) x) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[nhds x] fun s ↦ (-s) ^ p :=
      Filter.Eventually.mono (Iio_mem_nhds hx_neg) fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
    refine (((hasDerivAt_neg' x).rpow_const
      (Or.inl (neg_pos.mpr hx_neg).ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    conv_rhs => rw [show x = -(-x) by ring, signedPow_neg,
      signedPow_of_nonneg (sub_pos.mpr hp) (neg_pos.mpr hx_neg).le]
    ring
  · rw [hasDerivAt_iff_tendsto, signedPow_zero, mul_zero]
    have hEq : (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ * ‖|x'| ^ p - |0| ^ p - (x' - 0) • (0 : ℝ)‖) =
        fun x' : ℝ ↦ |x'| ^ (p - 1) := funext fun x' ↦ by
      rcases eq_or_ne x' 0 with rfl | hx'
      · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have hpos : 0 < |x'| := abs_pos.mpr hx'
        simp only [sub_zero, smul_zero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
          Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le p)]
        rw [← Real.rpow_neg_one |x'|, ← Real.rpow_add hpos, neg_add_eq_sub]
    rw [hEq]; simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using ((continuous_abs.rpow_const
      fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1)).continuousAt (x := 0)).tendsto
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[nhds x] fun s ↦ s ^ p :=
      Filter.Eventually.mono (Ioi_mem_nhds hx_pos) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    refine ((Real.hasDerivAt_rpow_const
      (Or.inl hx_pos.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedPow_of_nonneg (sub_pos.mpr hp) hx_pos.le]

private lemma hasDerivAt_abs_add_mul_rpow {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |a + t * b| ^ p) (p * signedPow (p - 1) a * b) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hcomp := (hasDerivAt_abs_rpow hp (a + 0 * b)).comp 0 hlin
  change HasDerivAt (fun t : ℝ ↦ |a + t * b| ^ p)
    (p * signedPow (p - 1) (a + 0 * b) * b) 0 at hcomp
  rwa [zero_mul, add_zero] at hcomp

/-- The unit $p$-energy sphere in `Ω → ℝ` (identified with `dirichletSpace V Ω`) is compact on an
infinite connected locally finite weighted graph. -/
theorem isCompact_energySphere [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 1 ≤ p)
    {Ω : Finset V} (hΩ : Ω.Nonempty) :
    IsCompact {v : Ω → ℝ | pEnergy ω p ((dirichletSpaceEquiv Ω).symm v : V → ℝ) = 1} := by
  have hclosed : IsClosed {v : Ω → ℝ |
      pEnergy ω p ((dirichletSpaceEquiv Ω).symm v : V → ℝ) = 1} :=
    isClosed_eq (continuous_pEnergy_on_dirichletSpace hω (zero_lt_one.trans_le hp) Ω)
      continuous_const
  obtain ⟨C, hC_pos, hC⟩ := exists_linftyNorm_le_mul_pEnergy hG hω hp hΩ
  refine (isCompact_closedBall (0 : Ω → ℝ) C).of_isClosed_subset hclosed fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC_pos.le]
  intro x
  have hu := hC ((dirichletSpaceEquiv Ω).symm v : V → ℝ) ((dirichletSpaceEquiv Ω).symm v).2
  rw [Set.mem_ofPred_eq] at hv; rw [hv, Real.one_rpow, mul_one] at hu
  rw [Real.norm_eq_abs, ← dirichletSpaceEquiv_symm_apply_coe Ω v x]
  exact (abs_le_linftyNorm x.2).trans hu

private lemma dirichletSpaceEquiv_symm_smul (Ω : Finset V) (c : ℝ) (v : Ω → ℝ) :
    ((dirichletSpaceEquiv Ω).symm (c • v) : V → ℝ) =
      c • ((dirichletSpaceEquiv Ω).symm v : V → ℝ) := by rw [LinearEquiv.map_smul]; rfl

private lemma rpow_neg_inv_mul_p {a p : ℝ} (ha : 0 < a) (hp : p ≠ 0) :
    (a ^ (-1 / p)) ^ p = a⁻¹ := by
  rw [← Real.rpow_mul ha.le, show (-1 / p) * p = -1 by field_simp [hp], Real.rpow_neg_one]

private lemma pEnergy_pos_of_ne_zero [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p)
    {Ω : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) (hu_ne : u ≠ 0) :
    0 < pEnergy ω p u :=
  lt_of_le_of_ne (pEnergy_nonneg hω.nonneg p u)
    fun h0 ↦ hu_ne ((pEnergy_eq_zero_iff hG hω hp hu).mp h0.symm)

private lemma energyNormalize_mem_sphere {ω : V → V → ℝ} {p : ℝ} (hp : 0 < p) {Ω : Finset V}
    {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) (hEu : 0 < pEnergy ω p u) :
    ((dirichletSpaceEquiv Ω).symm
        ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) : V → ℝ) =
      (pEnergy ω p u) ^ (-1 / p) • u ∧
    pEnergy ω p ((dirichletSpaceEquiv Ω).symm
        ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) : V → ℝ) = 1 := by
  have hcoe : ((dirichletSpaceEquiv Ω).symm
      ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) : V → ℝ) =
      (pEnergy ω p u) ^ (-1 / p) • u := by rw [dirichletSpaceEquiv_symm_smul]; simp
  refine ⟨hcoe, ?_⟩
  rw [hcoe, pEnergy_smul ω hp.ne', abs_of_pos (Real.rpow_pos_of_pos hEu _),
    rpow_neg_inv_mul_p hEu hp.ne', inv_mul_cancel₀ hEu.ne']

private lemma sum_weighted_rpow_smul (μ w : V → ℝ) (Ω : Finset V) {p c : ℝ} (hc : 0 ≤ c)
    (u : V → ℝ) :
    ∑ x ∈ Ω, μ x * w x * |(c • u) x| ^ p = c ^ p * ∑ x ∈ Ω, μ x * w x * |u x| ^ p := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]; ring

private lemma sum_mul_single_eq [DecidableEq V] {Ω : Finset V} {ξ : V} (hξ : ξ ∈ Ω)
    (f : V → ℝ) : ∑ x ∈ Ω, f x * (Pi.single ξ (1 : ℝ) : V → ℝ) x = f ξ := by
  rw [Finset.sum_eq_single ξ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ absurd hξ h)]
  simp

end Helpers

/-! ### General Weighted Variational Eigenvalue -/

section WeightedEigenvalue

variable {V : Type*}

/-- The first weighted Dirichlet variational eigenvalue
`λ_{1,p}(Ω, w) = inf {E_p(u) / ∑_{x ∈ Ω} μ(x) w(x) |u(x)|^p | u ∈ X_V(Ω), denom > 0}`. -/
noncomputable def weightedEigenvalue (ω : V → V → ℝ) (μ : V → ℝ) (p : ℝ)
    (Ω : Finset V) (w : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ dirichletSpace V Ω,
    (0 < ∑ x ∈ Ω, μ x * w x * |u x| ^ p) ∧
    r = pEnergy ω p u / (∑ x ∈ Ω, μ x * w x * |u x| ^ p)}

lemma weightedEigenvalue_def (ω : V → V → ℝ) (μ : V → ℝ) (p : ℝ) (Ω : Finset V)
    (w : V → ℝ) :
    weightedEigenvalue ω μ p Ω w =
      sInf {r : ℝ | ∃ u ∈ dirichletSpace V Ω,
        (0 < ∑ x ∈ Ω, μ x * w x * |u x| ^ p) ∧
        r = pEnergy ω p u / (∑ x ∈ Ω, μ x * w x * |u x| ^ p)} := by rfl

/-- `weightedEigenvalue` is nonnegative whenever the edge weights `ω` are nonnegative. -/
theorem weightedEigenvalue_nonneg {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) (μ : V → ℝ)
    (p : ℝ) (Ω : Finset V) (w : V → ℝ) : 0 ≤ weightedEigenvalue ω μ p Ω w := by
  rw [weightedEigenvalue_def]
  exact Real.sInf_nonneg fun r ⟨u, _, hden, hr⟩ ↦
    hr ▸ div_nonneg (pEnergy_nonneg hω p u) hden.le

/-- Any admissible function `u ∈ dirichletSpace V Ω` with positive weighted denominator yields an
upper bound on `weightedEigenvalue`. -/
theorem weightedEigenvalue_le_div {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) {μ : V → ℝ}
    {p : ℝ} {Ω : Finset V} {w u : V → ℝ} (hu : u ∈ dirichletSpace V Ω)
    (hden : 0 < ∑ x ∈ Ω, μ x * w x * |u x| ^ p) :
    weightedEigenvalue ω μ p Ω w ≤ pEnergy ω p u / (∑ x ∈ Ω, μ x * w x * |u x| ^ p) := by
  rw [weightedEigenvalue_def]
  exact csInf_le ⟨0, fun r ⟨v, _, hvden, hr⟩ ↦
    hr ▸ div_nonneg (pEnergy_nonneg hω p v) hvden.le⟩ ⟨u, hu, hden, rfl⟩

private lemma ibp_sum_finset_eq [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ}
    (hp : 1 < p) {Ω : Finset V} {u φ : V → ℝ} (hu : u ∈ dirichletSpace V Ω)
    (hφ : φ ∈ dirichletSpace V Ω) :
    (1 / 2 : ℝ) * ∑ x ∈ Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v),
        ∑ y ∈ Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v),
          ω x y * signedPow (p - 1) (u y - u x) * (φ y - φ x) =
      -∑ x ∈ Ω, μ x * G.pLaplacian ω μ p u x * φ x := by
  let T : Finset V := Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)
  have hterm : ∀ e : V × V, e ∉ T ×ˢ T →
      ω e.1 e.2 * signedPow (p - 1) (u e.2 - u e.1) * (φ e.2 - φ e.1) = 0 := by
    rintro ⟨x, y⟩ he; by_contra hne
    have hω0 : ω x y ≠ 0 := fun h ↦ hne (by rw [h, zero_mul, zero_mul])
    have hadj : G.Adj x y := (hω.adj_iff x y).mpr (lt_of_le_of_ne (hω.nonneg x y) (Ne.symm hω0))
    have hmem : x ∈ Ω ∨ y ∈ Ω := by
      by_contra hboth; push Not at hboth
      exact hne (by rw [hφ y hboth.2, hφ x hboth.1, sub_zero, mul_zero])
    apply he; rw [Finset.mem_product]
    rcases hmem with hx | hy
    · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hadj⟩)⟩
    · exact ⟨Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨y, hy, (G.mem_neighborFinset y x).mpr hadj.symm⟩),
        Finset.mem_union_left _ hy⟩
  have hts : (∑' e : V × V,
      ω e.1 e.2 * (|u e.2 - u e.1| ^ (p - 2) * (u e.2 - u e.1)) * (φ e.2 - φ e.1)) =
      ∑ x ∈ T, ∑ y ∈ T, ω x y * signedPow (p - 1) (u y - u x) * (φ y - φ x) := by
    have hcongr : (fun e : V × V ↦
        ω e.1 e.2 * (|u e.2 - u e.1| ^ (p - 2) * (u e.2 - u e.1)) * (φ e.2 - φ e.1)) =
        fun e ↦ ω e.1 e.2 * signedPow (p - 1) (u e.2 - u e.1) * (φ e.2 - φ e.1) :=
      funext fun e ↦ by rw [signedPow_sub_one_eq]
    rw [hcongr, tsum_eq_sum (s := T ×ˢ T) hterm, Finset.sum_product]
  rw [← hts, ← pLaplacian_integration_by_parts hω hμ hp hu hφ]

private lemma weightedEigenvalue_euler_lagrange {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {p : ℝ} (hp : 1 < p) {Ω : Finset V} {w u : V → ℝ} (hu : u ∈ dirichletSpace V Ω)
    (hEu : pEnergy ω p u = 1) (hDu : 0 < ∑ x ∈ Ω, μ x * w x * |u x| ^ p)
    (hmin : weightedEigenvalue ω μ p Ω w = (∑ x ∈ Ω, μ x * w x * |u x| ^ p)⁻¹)
    (ξ : V) (hξ : ξ ∈ Ω) :
    -G.pLaplacian ω μ p u ξ =
      weightedEigenvalue ω μ p Ω w * w ξ * signedPow (p - 1) (u ξ) := by
  classical
  let φ : V → ℝ := Pi.single ξ 1
  have hφ : φ ∈ dirichletSpace V Ω := single_mem_dirichletSpace hξ 1
  let T : Finset V := Ω ∪ Ω.biUnion (fun v ↦ G.neighborFinset v)
  let N : ℝ → ℝ := fun t ↦ pEnergy ω p (u + t • φ)
  let D : ℝ → ℝ := fun t ↦ ∑ x ∈ Ω, μ x * w x * |(u + t • φ) x| ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hD_cont : Continuous D := continuous_finset_sum_real Ω fun x _ ↦ continuous_const.mul
    ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
      fun _ ↦ Or.inr hp0.le)
  have hD0 : D 0 = ∑ x ∈ Ω, μ x * w x * |u x| ^ p := by simp [D]
  have hloc : IsLocalMin (fun t ↦ N t / D t) 0 :=
    (hD_cont.continuousAt.eventually (lt_mem_nhds (by rwa [hD0]))).mono fun t ht ↦ by
      dsimp only
      rw [show N 0 / D 0 = weightedEigenvalue ω μ p Ω w by simp [N, hEu, hD0, hmin, one_div]]
      exact weightedEigenvalue_le_div hω.nonneg
        ((dirichletSpace V Ω).add_mem hu ((dirichletSpace V Ω).smul_mem t hφ)) ht
  have hN_eq : N = fun t : ℝ ↦
      (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ T, ω x y * |(u y - u x) + t * (φ y - φ x)| ^ p := by
    funext t
    rw [show N t = pEnergy ω p (u + t • φ) from rfl, pEnergy_eq_sum_finset_double hω hp0
      ((dirichletSpace V Ω).add_mem hu ((dirichletSpace V Ω).smul_mem t hφ))]
    refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show u y + t * φ y - (u x + t * φ x) = (u y - u x) + t * (φ y - φ x) by ring]
  let N' : ℝ := p * (-∑ x ∈ Ω, μ x * G.pLaplacian ω μ p u x * φ x)
  have hN_deriv : HasDerivAt N N' 0 := by
    rw [hN_eq]
    have hsum := (HasDerivAt.fun_sum fun x (_ : x ∈ T) ↦ HasDerivAt.fun_sum fun y (_ : y ∈ T) ↦
      (hasDerivAt_abs_add_mul_rpow hp (u y - u x) (φ y - φ x)).const_mul (ω x y)).const_mul
      (1 / 2 : ℝ)
    convert hsum using 1
    have hpull : (∑ x ∈ T, ∑ y ∈ T,
          ω x y * (p * signedPow (p - 1) (u y - u x) * (φ y - φ x))) =
        p * ∑ x ∈ T, ∑ y ∈ T, ω x y * signedPow (p - 1) (u y - u x) * (φ y - φ x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    dsimp only [N']
    rw [hpull, ← mul_assoc, mul_comm (1 / 2 : ℝ) p, mul_assoc p (1 / 2 : ℝ),
      ibp_sum_finset_eq hω hμ hp hu hφ]
  let D' : ℝ := p * ∑ x ∈ Ω, μ x * w x * signedPow (p - 1) (u x) * φ x
  have hD_deriv : HasDerivAt D D' 0 := by
    have hsum := HasDerivAt.fun_sum fun x (_ : x ∈ Ω) ↦
      (hasDerivAt_abs_add_mul_rpow hp (u x) (φ x)).const_mul (μ x * w x)
    convert hsum using 1
    dsimp only [D']; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hquot := hloc.hasDerivAt_eq_zero (hN_deriv.div hD_deriv (by rw [hD0]; exact hDu.ne'))
  rw [show N 0 = 1 by simp [N, hEu], hD0, one_mul, div_eq_zero_iff] at hquot
  have hnum := hquot.resolve_right (pow_ne_zero 2 hDu.ne')
  have hlin : N' = weightedEigenvalue ω μ p Ω w * D' := by
    rw [hmin]; exact (eq_inv_mul_iff_mul_eq₀ hDu.ne').mpr (by linarith)
  have hcancel : -∑ x ∈ Ω, μ x * G.pLaplacian ω μ p u x * φ x =
      weightedEigenvalue ω μ p Ω w * ∑ x ∈ Ω, μ x * w x * signedPow (p - 1) (u x) * φ x := by
    dsimp only [N', D'] at hlin; exact mul_left_cancel₀ hp0.ne' (by linarith)
  rw [sum_mul_single_eq hξ (fun x ↦ μ x * G.pLaplacian ω μ p u x),
    sum_mul_single_eq hξ (fun x ↦ μ x * w x * signedPow (p - 1) (u x))] at hcancel
  exact mul_left_cancel₀ (hμ ξ).ne' (by linarith)

/-- Attainment and Euler–Lagrange equation for the first weighted Dirichlet eigenvalue
`weightedEigenvalue`. -/
theorem weightedEigenvalue_attained [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 1 < p) {Ω : Finset V} (hΩ : Ω.Nonempty)
    {w : V → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    ∃ u ∈ dirichletSpace V Ω,
      u ≠ 0 ∧
      (∑ x ∈ Ω, μ x * w x * |u x| ^ p = 1) ∧
      pEnergy ω p u = weightedEigenvalue ω μ p Ω w ∧
      ∀ x ∈ Ω, -G.pLaplacian ω μ p u x =
        weightedEigenvalue ω μ p Ω w * w x * (|u x| ^ (p - 2) * u x) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨x₀, hx₀, hw₀_ne⟩ := hw_ne
  have hw₀ : 0 < w x₀ := lt_of_le_of_ne (hw_nn x₀ hx₀) (Ne.symm hw₀_ne)
  let D_sph : (Ω → ℝ) → ℝ := fun v ↦
    ∑ x ∈ Ω, μ x * w x * |((dirichletSpaceEquiv Ω).symm v : V → ℝ) x| ^ p
  have hD_eq : D_sph = fun v ↦ ∑ x : Ω, μ x.1 * w x.1 * |v x| ^ p := funext fun v ↦ by
    dsimp only [D_sph]
    rw [← Finset.sum_coe_sort Ω
      (fun x ↦ μ x * w x * |((dirichletSpaceEquiv Ω).symm v : V → ℝ) x| ^ p)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [dirichletSpaceEquiv_symm_apply_coe]
  have hD_cont : Continuous D_sph := hD_eq ▸ continuous_finset_sum_real Finset.univ fun x _ ↦
    continuous_const.mul ((continuous_apply x).abs.rpow_const fun _ ↦ Or.inr hp0.le)
  let v₀ : Ω → ℝ := Pi.single ⟨x₀, hx₀⟩ 1
  let u₀ : V → ℝ := ((dirichletSpaceEquiv Ω).symm v₀ : V → ℝ)
  have hu₀_x₀ : u₀ x₀ = 1 := by
    dsimp only [u₀, v₀]; rw [dirichletSpaceEquiv_symm_apply_of_mem Ω _ hx₀, Pi.single_eq_same]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by have hx := congrFun h x₀; rwa [hu₀_x₀, Pi.zero_apply] at hx)
  have hE₀_pos : 0 < pEnergy ω p u₀ :=
    pEnergy_pos_of_ne_zero hG hω hp0 ((dirichletSpaceEquiv Ω).symm v₀).2 hu₀_ne
  let c₀ : ℝ := (pEnergy ω p u₀) ^ (-1 / p)
  have hv₁_mem : (c₀ • v₀) ∈
      {v : Ω → ℝ | pEnergy ω p ((dirichletSpaceEquiv Ω).symm v : V → ℝ) = 1} := by
    simpa [c₀, u₀] using
      (energyNormalize_mem_sphere hp0 ((dirichletSpaceEquiv Ω).symm v₀).2 hE₀_pos).2
  have hv₁_D : 0 < D_sph (c₀ • v₀) := by
    dsimp only [D_sph]; rw [dirichletSpaceEquiv_symm_smul]
    have hval : (c₀ • ((dirichletSpaceEquiv Ω).symm v₀ : V → ℝ)) x₀ = c₀ * u₀ x₀ := rfl
    have hterm : 0 < μ x₀ * w x₀ *
        |(c₀ • ((dirichletSpaceEquiv Ω).symm v₀ : V → ℝ)) x₀| ^ p := by
      rw [hval, hu₀_x₀, mul_one]
      exact mul_pos (mul_pos (hμ x₀) hw₀)
        (Real.rpow_pos_of_pos (abs_pos.mpr (Real.rpow_pos_of_pos hE₀_pos _).ne') p)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun x ↦ μ x * w x * |(c₀ • ((dirichletSpaceEquiv Ω).symm v₀ : V → ℝ)) x| ^ p)
      (fun x hx ↦ mul_nonneg (mul_nonneg (hμ x).le (hw_nn x hx))
        (Real.rpow_nonneg (abs_nonneg _) _)) hx₀)
  obtain ⟨v_star, hv_star_mem, hv_star_max⟩ :=
    (isCompact_energySphere hG hω hp.le hΩ).exists_isMaxOn ⟨_, hv₁_mem⟩ hD_cont.continuousOn
  let u_star : V → ℝ := ((dirichletSpaceEquiv Ω).symm v_star : V → ℝ)
  have hu_star_mem : u_star ∈ dirichletSpace V Ω := ((dirichletSpaceEquiv Ω).symm v_star).2
  have hE_star : pEnergy ω p u_star = 1 := hv_star_mem
  let M : ℝ := D_sph v_star
  have hM_pos : 0 < M := lt_of_lt_of_le hv₁_D (hv_star_max hv₁_mem)
  have hlam_eq : weightedEigenvalue ω μ p Ω w = M⁻¹ := by
    refine le_antisymm ?_ ?_
    · have hle := weightedEigenvalue_le_div hω.nonneg hu_star_mem
        (show 0 < D_sph v_star from hM_pos)
      rwa [hE_star, one_div] at hle
    · rw [weightedEigenvalue_def]
      refine le_csInf ⟨1 / M, u_star, hu_star_mem, hM_pos, by rw [hE_star]⟩ ?_
      rintro r ⟨u, hu, hden, rfl⟩
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0, Real.zero_rpow hp0.ne'] at hden
      have hEu_pos : 0 < pEnergy ω p u := pEnergy_pos_of_ne_zero hG hω hp0 hu hu_ne
      obtain ⟨hv_coe, hv_mem⟩ := energyNormalize_mem_sphere hp0 hu hEu_pos
      have hDv_le : (pEnergy ω p u)⁻¹ * ∑ x ∈ Ω, μ x * w x * |u x| ^ p ≤ M := by
        have hle : D_sph ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) ≤ M :=
          hv_star_max hv_mem
        dsimp only [D_sph] at hle
        rwa [hv_coe, sum_weighted_rpow_smul μ w Ω (Real.rpow_pos_of_pos hEu_pos _).le u,
          rpow_neg_inv_mul_p hEu_pos hp0.ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hDv_le (inv_pos.mpr hM_pos).le
      rw [inv_mul_cancel₀ hM_pos.ne'] at hmul
      refine (le_div_iff₀ hden).mpr (le_trans ?_ (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul hEu_pos.le))
      field_simp [hEu_pos.ne', hM_pos.ne']; rfl
  let c : ℝ := M ^ (-1 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hM_pos _
  let u₁ : V → ℝ := c • u_star
  have hcp_eq : c ^ p = M⁻¹ := rpow_neg_inv_mul_p hM_pos hp0.ne'
  have hu₁_den : ∑ x ∈ Ω, μ x * w x * |u₁ x| ^ p = 1 := by
    dsimp only [u₁]; rw [sum_weighted_rpow_smul μ w Ω hc_pos.le u_star, hcp_eq]
    exact inv_mul_cancel₀ hM_pos.ne'
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by simp [h0, Real.zero_rpow hp0.ne'] at hu₁_den
  refine ⟨u₁, (dirichletSpace V Ω).smul_mem c hu_star_mem, hu₁_ne, hu₁_den, ?_, fun x hx ↦ ?_⟩
  · rw [show u₁ = c • u_star from rfl, pEnergy_smul ω hp0.ne', abs_of_pos hc_pos, hcp_eq, hE_star,
      mul_one, hlam_eq]
  · have hel := weightedEigenvalue_euler_lagrange hω hμ hp hu_star_mem hE_star hM_pos hlam_eq x hx
    rw [← signedPow_sub_one_eq]
    dsimp only [u₁]
    rw [pLaplacian_smul_of_nonneg ω μ hp hc_pos.le u_star x, neg_mul_eq_mul_neg, hel,
      Pi.smul_apply, smul_eq_mul, signedPow_mul_of_nonneg (sub_pos.mpr hp) hc_pos.le]; ring

/-- `weightedEigenvalue` is strictly positive on an infinite connected locally finite graph. -/
theorem weightedEigenvalue_pos [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 1 < p) {Ω : Finset V} (hΩ : Ω.Nonempty)
    {w : V → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    0 < weightedEigenvalue ω μ p Ω w := by
  obtain ⟨u, hu, hu_ne, _, hE, _⟩ := weightedEigenvalue_attained hG hω hμ hp hΩ hw_nn hw_ne
  rw [← hE]
  exact pEnergy_pos_of_ne_zero hG hω (zero_lt_one.trans hp) hu hu_ne

end WeightedEigenvalue

/-! ### Localized Variational Eigenvalue -/

section LocalizedEigenvalue

variable {V : Type*}

/-- The localized variational eigenvalue
`λ_A = inf {E_p(u) / ‖u‖_{ℓ^p(A, μ)}^p | u ∈ X_V(Ω), ‖u‖_{ℓ^p(A, μ)} > 0}`. -/
noncomputable def localizedEigenvalue (ω : V → V → ℝ) (μ : V → ℝ) (p : ℝ)
    (Ω A : Finset V) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ dirichletSpace V Ω,
    0 < lpNorm μ A p u ∧ r = pEnergy ω p u / (lpNorm μ A p u) ^ p}

lemma localizedEigenvalue_def (ω : V → V → ℝ) (μ : V → ℝ) (p : ℝ) (Ω A : Finset V) :
    localizedEigenvalue ω μ p Ω A =
      sInf {r : ℝ | ∃ u ∈ dirichletSpace V Ω,
        0 < lpNorm μ A p u ∧ r = pEnergy ω p u / (lpNorm μ A p u) ^ p} := by rfl

private lemma lpNorm_rpow_eq_sum_indicator {μ : V → ℝ} {Ω A : Finset V}
    (hμ : ∀ x ∈ A, 0 ≤ μ x) {p : ℝ} (hp : 0 < p) (hAΩ : A ⊆ Ω) (u : V → ℝ) :
    (lpNorm μ A p u) ^ p = ∑ x ∈ Ω, μ x * (A : Set V).indicator 1 x * |u x| ^ p := by
  classical
  rw [lpNorm_rpow hp hμ u, ← Finset.sum_subset hAΩ]
  · exact Finset.sum_congr rfl fun x hx ↦ by simp [Set.indicator_of_mem hx]
  · intro x _ hxA; simp [Set.indicator_of_notMem hxA]

/-- When `A ⊆ Ω`, `localizedEigenvalue ω μ p Ω A` equals `weightedEigenvalue` with indicator
weight `(A : Set V).indicator 1`. -/
theorem localizedEigenvalue_eq_weightedEigenvalue {μ : V → ℝ} {Ω A : Finset V}
    (hμ : ∀ x ∈ A, 0 ≤ μ x) {p : ℝ} (hp : 0 < p) (hAΩ : A ⊆ Ω) (ω : V → V → ℝ) :
    localizedEigenvalue ω μ p Ω A =
      weightedEigenvalue ω μ p Ω ((A : Set V).indicator 1) := by
  rw [localizedEigenvalue_def, weightedEigenvalue_def]
  congr 1; ext r
  constructor <;> rintro ⟨u, hu, hden, rfl⟩
  · have hsum_eq := lpNorm_rpow_eq_sum_indicator hμ hp hAΩ u
    exact ⟨u, hu, hsum_eq ▸ Real.rpow_pos_of_pos hden p, by rw [hsum_eq]⟩
  · have hsum_eq := lpNorm_rpow_eq_sum_indicator hμ hp hAΩ u
    have hpos : 0 < lpNorm μ A p u :=
      lt_of_le_of_ne (lpNorm_nonneg hμ p u) fun h0 ↦ by
        rw [← h0, Real.zero_rpow hp.ne'] at hsum_eq; linarith
    exact ⟨u, hu, hpos, by rw [hsum_eq]⟩

/-- `localizedEigenvalue` is nonnegative whenever the edge weights `ω` are nonnegative. -/
theorem localizedEigenvalue_nonneg {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) (μ : V → ℝ)
    (p : ℝ) (Ω A : Finset V) : 0 ≤ localizedEigenvalue ω μ p Ω A := by
  rw [localizedEigenvalue_def]
  exact Real.sInf_nonneg fun r ⟨u, _, hden, hr⟩ ↦
    hr ▸ div_nonneg (pEnergy_nonneg hω p u) (Real.rpow_pos_of_pos hden p).le

/-- Any admissible function `u ∈ dirichletSpace V Ω` with `0 < lpNorm μ A p u` gives an upper
bound on `localizedEigenvalue`. -/
theorem localizedEigenvalue_le_div {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) {μ : V → ℝ}
    {p : ℝ} {Ω A : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω)
    (hden : 0 < lpNorm μ A p u) :
    localizedEigenvalue ω μ p Ω A ≤ pEnergy ω p u / (lpNorm μ A p u) ^ p := by
  rw [localizedEigenvalue_def]
  exact csInf_le ⟨0, fun r ⟨v, _, hvden, hr⟩ ↦
    hr ▸ div_nonneg (pEnergy_nonneg hω p v) (Real.rpow_pos_of_pos hvden p).le⟩ ⟨u, hu, hden, rfl⟩

/-- Attainment and Euler–Lagrange equation for the localized variational eigenvalue
`localizedEigenvalue`. -/
theorem localizedEigenvalue_attained [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 1 < p) {Ω A : Finset V}
    (hA : A.Nonempty) (hAΩ : A ⊆ Ω) :
    ∃ u ∈ dirichletSpace V Ω,
      u ≠ 0 ∧
      lpNorm μ A p u = 1 ∧
      pEnergy ω p u = localizedEigenvalue ω μ p Ω A ∧
      ∀ x ∈ Ω, -G.pLaplacian ω μ p u x =
        localizedEigenvalue ω μ p Ω A * (A : Set V).indicator 1 x *
          (|u x| ^ (p - 2) * u x) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let w : V → ℝ := (A : Set V).indicator 1
  have ⟨x₀, hx₀⟩ := hA
  obtain ⟨u, hu, hu_ne, hu_den, hu_E, hu_pde⟩ := weightedEigenvalue_attained (w := w) hG hω hμ hp
    (hA.mono hAΩ)
    (fun x _ ↦ by classical simp only [w, Set.indicator_apply]; split_ifs <;> norm_num)
    ⟨x₀, hAΩ hx₀, by simp [w, Set.indicator_of_mem hx₀]⟩
  have heq : localizedEigenvalue ω μ p Ω A = weightedEigenvalue ω μ p Ω w :=
    localizedEigenvalue_eq_weightedEigenvalue (fun x _ ↦ (hμ x).le) hp0 hAΩ ω
  rw [← heq] at hu_E hu_pde
  have hrpow : (lpNorm μ A p u) ^ p = 1 := by
    rw [lpNorm_rpow_eq_sum_indicator (fun x _ ↦ (hμ x).le) hp0 hAΩ u, hu_den]
  refine ⟨u, hu, hu_ne, ?_, hu_E, hu_pde⟩
  simpa [← Real.rpow_mul (lpNorm_nonneg (fun x _ ↦ (hμ x).le) p u),
    mul_inv_cancel₀ hp0.ne', Real.rpow_one] using congrArg (fun t : ℝ ↦ t ^ (1 / p)) hrpow

end LocalizedEigenvalue

end Papers.arxiv_2607_08405
