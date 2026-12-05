module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2608_08377.DecisionProblem
public import Papers.arxiv_2608_08377.PhysicalAsset
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Sub-Gaussian Price Laws, Conditional Mutual Information, and the Euros-per-Nat Bound

This module formalizes Section IV.A, Section VI.H (the first two falsification clauses), and
Appendix A of Brieuc Le Roux-Tardif, *Price Information Is Not Enough: Ordering and Decision Rules
in Storage Bidding* (`arXiv:2608.08377v1`), under standard Lean axioms, natively on a probability
space $(\Omega, \mathcal{F}, P)$ with context $C$, signal $S$, and settlement price vector $\Pi$.

## Main declarations

* `Papers.arxiv_2608_08377.IsSubgaussianPriceLaw`,
  `Papers.arxiv_2608_08377.isSubgaussianPriceLaw_iff_mgf_le`,
  `Papers.arxiv_2608_08377.isSubgaussianPriceLaw_of_hasCondDistrib`: centered sub-Gaussian
  moment-generating function condition with parameter $s > 0$ on $1$-Lipschitz observables of
  `ProbabilityTheory.condDistrib π C P` (Assumption 2, ) and `HasCondDistrib`
  bridges.
* `Papers.arxiv_2608_08377.isSubgaussianPriceLaw_of_bounded`,
  `Papers.arxiv_2608_08377.isSubgaussianPriceLaw_of_mem_interval`: Hoeffding's lemma showing
  that bounded conditional price laws of diameter or interval width $\Omega > 0$ satisfy
  `IsSubgaussianPriceLaw` with $s = \Omega / 2$.
* `Papers.arxiv_2608_08377.bobkovGotze_wassersteinEDist_sq_le`,
  `Papers.arxiv_2608_08377.wassersteinEDist_condDistrib_sq_le`,
  `Papers.arxiv_2608_08377.abs_integral_sub_le_wasserstein`,
  `Papers.arxiv_2608_08377.norm_integral_sub_le_wasserstein`: Bobkov–Götze transport–entropy
  $T_1(s^2)$ inequalities for `condDistrib π C P` and Kantorovich–Rubinstein Wasserstein-1 mean
  bounds.
* `Papers.arxiv_2608_08377.condMutualInfoRV_eq_integral_klDiv`: exact KL disintegration linking
  `InformationTheory.condMutualInfoRV S π C P` to the expected posterior-to-prior KL divergence.
* `Papers.arxiv_2608_08377.euros_per_nat_bound_ennreal`,
  `Papers.arxiv_2608_08377.euros_per_nat_bound`: unconditional `ℝ≥0∞` and finite-information
  real Euros-per-nat theorem (Theorem 1, , Equation 5, ).
* `Papers.arxiv_2608_08377.information_requirement`: minimum conditional mutual information
  required to capture uplift share $\gamma \in [0, 1]$ (Corollary 2, ,
  Equation 6, ).
* `Papers.arxiv_2608_08377.expectedRevenue_sub_baselineValue_le`,
  `Papers.arxiv_2608_08377.expectedRevenue_le_clairvoyantValue`: Section VI.H model-implied
  policy falsification bounds.
* `Papers.arxiv_2608_08377.exists_joint_informationBound_witness`: joint non-vacuity witness on
  `physicalStorageSetWithExclusion` for `n = 2`.

## Source correspondence

* Assumption 2 (, Section IV.A): `IsSubgaussianPriceLaw`,
  `isSubgaussianPriceLaw_iff_mgf_le`, `isSubgaussianPriceLaw_of_forall`,
  `isSubgaussianPriceLaw_of_hasCondDistrib`.
* Bounded-price Hoeffding remark (Section IV.A): `isSubgaussianPriceLaw_of_bounded`,
  `isSubgaussianPriceLaw_of_mem_interval`.
* Appendix A transport–entropy, Kantorovich duality, and KL disintegration:
  `bobkovGotze_wassersteinEDist_sq_le`, `wassersteinEDist_condDistrib_sq_le`,
  `abs_integral_sub_le_wasserstein`, `norm_integral_sub_le_wasserstein`,
  `condMutualInfoRV_eq_integral_klDiv`.
* Theorem 1: `euros_per_nat_bound_ennreal`,
  `euros_per_nat_bound`.
* Corollary 2: `information_requirement`,
  `information_requirement_of_revenue_gain`.
* Section VI.H: `expectedRevenue_sub_baselineValue_le`,
  `expectedRevenue_le_clairvoyantValue`, and Borel-rule variants.
-/

public section

namespace Papers.arxiv_2608_08377

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Sub-Gaussian conditional price laws and Hoeffding's bounded-price criterion -/

section SubgaussianPriceLaw

variable {n : ℕ} {Ω Ctx : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]

/-- A joint model `(P, C, π)` satisfies the $s$-sub-Gaussian conditional price law assumption if
$s > 0$ and, for $C_\# P$-almost every calendar context $c$, every $1$-Lipschitz real function
$f$ on $(\mathrm{Fin}\,n \to \mathbb{R}, \|\cdot\|_\infty)$ has $s^2$-sub-Gaussian centered
moment-generating function under `condDistrib π C P c` (Assumption 2, ). -/
def IsSubgaussianPriceLaw (P : Measure Ω) [IsFiniteMeasure P] (C : Ω → Ctx)
    (π : Ω → Fin n → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ᵐ c ∂(P.map C), ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
    HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(condDistrib π C P c))
      (Real.toNNReal (s ^ 2)) (condDistrib π C P c)

/-- Definitional unfolding of `IsSubgaussianPriceLaw`. -/
theorem isSubgaussianPriceLaw_def (P : Measure Ω) [IsFiniteMeasure P] (C : Ω → Ctx)
    (π : Ω → Fin n → ℝ) (s : ℝ) :
    IsSubgaussianPriceLaw P C π s =
      (0 < s ∧ ∀ᵐ c ∂(P.map C), ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
        HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(condDistrib π C P c))
          (Real.toNNReal (s ^ 2)) (condDistrib π C P c)) := by rfl

/-- Logical characterization of `IsSubgaussianPriceLaw`. -/
@[simp, grind =]
theorem isSubgaussianPriceLaw_iff {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {s : ℝ} :
    IsSubgaussianPriceLaw P C π s ↔
      0 < s ∧ ∀ᵐ c ∂(P.map C), ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
        HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(condDistrib π C P c))
          (Real.toNNReal (s ^ 2)) (condDistrib π C P c) := by rfl

/-- Positivity of the sub-Gaussian scale parameter $s > 0$. -/
theorem IsSubgaussianPriceLaw.pos {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {s : ℝ} (h : IsSubgaussianPriceLaw P C π s) : 0 < s := h.1

/-- Almost-everywhere centered sub-Gaussian moment-generating function property under
`condDistrib π C P`. -/
theorem IsSubgaussianPriceLaw.ae_hasSubgaussianMGF {P : Measure Ω} [IsFiniteMeasure P]
    {C : Ω → Ctx} {π : Ω → Fin n → ℝ} {s : ℝ} (h : IsSubgaussianPriceLaw P C π s) :
    ∀ᵐ c ∂(P.map C), ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(condDistrib π C P c))
        (Real.toNNReal (s ^ 2)) (condDistrib π C P c) := h.2

/-- Pointwise-for-every-context sub-Gaussian MGF implies `IsSubgaussianPriceLaw`. -/
theorem isSubgaussianPriceLaw_of_forall {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (h : ∀ (c : Ctx) (f : (Fin n → ℝ) → ℝ), LipschitzWith 1 f →
      HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(condDistrib π C P c))
        (Real.toNNReal (s ^ 2)) (condDistrib π C P c)) :
    IsSubgaussianPriceLaw P C π s :=
  ⟨hs, Eventually.of_forall h⟩

/-- Explicit Laplace-transform characterization of `IsSubgaussianPriceLaw` matching Assumption 2. -/
theorem isSubgaussianPriceLaw_iff_mgf_le {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {s : ℝ} :
    IsSubgaussianPriceLaw P C π s ↔
      0 < s ∧ ∀ᵐ c ∂(P.map C), ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f → ∀ lam : ℝ,
        Integrable (fun p ↦ Real.exp (lam * (f p - ∫ q, f q ∂(condDistrib π C P c))))
          (condDistrib π C P c) ∧
        ∫ p, Real.exp (lam * (f p - ∫ q, f q ∂(condDistrib π C P c))) ∂(condDistrib π C P c) ≤
          Real.exp (lam ^ 2 * s ^ 2 / 2) := by
  have hcoe : (Real.toNNReal (s ^ 2) : ℝ) = s ^ 2 := Real.coe_toNNReal (s ^ 2) (sq_nonneg s)
  rw [isSubgaussianPriceLaw_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with c hc f hf lam
    refine ⟨(hc f hf).integrable_exp_mul lam, ?_⟩
    have hmgf := (hc f hf).mgf_le lam
    rwa [mgf, hcoe, mul_comm (s ^ 2) (lam ^ 2)] at hmgf
  · filter_upwards [h] with c hc f hf
    refine ⟨fun lam ↦ (hc f hf lam).1, fun lam ↦ ?_⟩
    rw [mgf, hcoe, mul_comm (s ^ 2) (lam ^ 2)]
    exact (hc f hf lam).2

/-- Pointwise-for-every-context Laplace-transform bound implies `IsSubgaussianPriceLaw`. -/
theorem isSubgaussianPriceLaw_of_forall_mgf_le {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (h : ∀ (c : Ctx) (f : (Fin n → ℝ) → ℝ), LipschitzWith 1 f → ∀ lam : ℝ,
      Integrable (fun p ↦ Real.exp (lam * (f p - ∫ q, f q ∂(condDistrib π C P c))))
        (condDistrib π C P c) ∧
      ∫ p, Real.exp (lam * (f p - ∫ q, f q ∂(condDistrib π C P c))) ∂(condDistrib π C P c) ≤
        Real.exp (lam ^ 2 * s ^ 2 / 2)) :
    IsSubgaussianPriceLaw P C π s :=
  isSubgaussianPriceLaw_iff_mgf_le.mpr ⟨hs, Eventually.of_forall h⟩

/-- Bridge from an explicit regular conditional kernel `HasCondDistrib π C κ P` to
`IsSubgaussianPriceLaw`. -/
theorem isSubgaussianPriceLaw_of_hasCondDistrib {P : Measure Ω} [IsFiniteMeasure P]
    {C : Ω → Ctx} {π : Ω → Fin n → ℝ} {κ : Kernel Ctx (Fin n → ℝ)} [IsFiniteKernel κ]
    (hκ : HasCondDistrib π C κ P) {s : ℝ} (hs : 0 < s)
    (hsub : ∀ᵐ c ∂(P.map C), ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(κ c)) (Real.toNNReal (s ^ 2)) (κ c)) :
    IsSubgaussianPriceLaw P C π s := by
  refine ⟨hs, ?_⟩
  filter_upwards [condDistrib_ae_eq_of_hasCondDistrib hκ, hsub] with c hc hsubc f hf
  simpa [hc] using hsubc f hf

/-- Bridge from composite conditional kernels `S | C ~ κSC` and `π | (C, S) ~ κπ` to
`IsSubgaussianPriceLaw`. -/
theorem isSubgaussianPriceLaw_of_hasCondDistrib_pair {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx} {S : Ω → α} {π : Ω → Fin n → ℝ}
    {κSC : Kernel Ctx α} {κπ : Kernel (Ctx × α) (Fin n → ℝ)}
    [IsFiniteKernel κSC] [IsFiniteKernel κπ]
    (hS : HasCondDistrib S C κSC P) (hπ : HasCondDistrib π (fun ω ↦ (C ω, S ω)) κπ P)
    {s : ℝ} (hs : 0 < s)
    (hsub : ∀ᵐ c ∂(P.map C), ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF
        (fun p ↦ f p - ∫ q, f q ∂(Kernel.snd (κSC ⊗ₖ κπ) c))
        (Real.toNNReal (s ^ 2)) (Kernel.snd (κSC ⊗ₖ κπ) c)) :
    IsSubgaussianPriceLaw P C π s :=
  isSubgaussianPriceLaw_of_hasCondDistrib
    (hasCondDistrib_pair_of_hasCondDistrib hS hπ).2 hs hsub

/-- **Hoeffding's lemma for bounded conditional price laws**: if $\Omega > 0$ and for
$C_\# P$-almost every context $c$ the conditional prior `condDistrib π C P c` concentrates on a
set $S_c$ of $\|\cdot\|_\infty$-diameter at most $\Omega$, then `IsSubgaussianPriceLaw P C π
(Ω / 2)` holds. -/
theorem isSubgaussianPriceLaw_of_bounded {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {Ω' : ℝ} (hΩ : 0 < Ω') {Sc : Ctx → Set (Fin n → ℝ)}
    (hSc_null : ∀ᵐ c ∂(P.map C), condDistrib π C P c (univ \ Sc c) = 0)
    (hSc_diam : ∀ᵐ c ∂(P.map C), ∀ p ∈ Sc c, ∀ q ∈ Sc c, dist p q ≤ Ω') :
    IsSubgaussianPriceLaw P C π (Ω' / 2) := by
  refine ⟨half_pos hΩ, ?_⟩
  filter_upwards [hSc_null, hSc_diam] with c hnull hdiam f hf
  rcases (Sc c).eq_empty_or_nonempty with hSc_empty | hSc_ne
  · rw [hSc_empty, sdiff_empty, measure_univ] at hnull
    exact absurd hnull one_ne_zero
  · obtain ⟨x₀, hx₀⟩ := hSc_ne
    have hLip_bound : ∀ x ∈ Sc c, ∀ y ∈ Sc c, |f x - f y| ≤ Ω' := fun x hx y hy ↦ by
      have h1 := hf.dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      exact h1.trans (hdiam x hx y hy)
    have hbdd : BddBelow (f '' Sc c) := ⟨f x₀ - Ω', by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (abs_le.mp (hLip_bound x₀ hx₀ x hx)).2
      linarith⟩
    let a : ℝ := sInf (f '' Sc c)
    have hmem_Icc : ∀ x ∈ Sc c, f x ∈ Icc a (a + Ω') := fun x hx ↦ by
      refine ⟨csInf_le hbdd ⟨x, hx, rfl⟩, ?_⟩
      have hsub_le : f x - Ω' ≤ a := by
        refine le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        have h1 := (le_abs_self (f x - f y)).trans (hLip_bound x hx y hy)
        linarith
      linarith
    have hIcc : ∀ᵐ p ∂(condDistrib π C P c), f p ∈ Icc a (a + Ω') := by
      rw [ae_iff]
      refine measure_mono_null (fun p hp ↦ ?_) hnull
      exact ⟨mem_univ p, fun hmem ↦ hp (hmem_Icc p hmem)⟩
    have hsub : HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(condDistrib π C P c))
        (Real.toNNReal Ω' ^ 2 / 4) (condDistrib π C P c) := by
      have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hf.continuous.aemeasurable hIcc
      have h2 : (2 : ℝ≥0) ^ 2 = 4 := NNReal.eq (by norm_num)
      have hparam0 : (‖(a + Ω') - a‖₊ / 2) ^ 2 = Real.toNNReal Ω' ^ 2 / 4 := by
        rw [add_sub_cancel_left, ← Real.toNNReal_eq_nnNorm_of_nonneg hΩ.le, div_pow, h2]
      rwa [hparam0] at hhoeff
    have hparam : Real.toNNReal Ω' ^ 2 / 4 = Real.toNNReal ((Ω' / 2) ^ 2) := by
      ext
      push_cast
      rw [Real.coe_toNNReal Ω' hΩ.le, Real.coe_toNNReal ((Ω' / 2) ^ 2) (sq_nonneg _)]
      ring
    rwa [hparam] at hsub

/-- Coordinate-interval Hoeffding lemma at the `condDistrib` level: if for $C_\# P$-almost every
context $c$, almost every price vector $p$ under `condDistrib π C P c` satisfies
$p_t \in [a_{c,t}, a_{c,t} + \Omega']$ with $\Omega' > 0$, then `IsSubgaussianPriceLaw P C π
(\Omega' / 2)`. -/
theorem isSubgaussianPriceLaw_of_condDistrib_mem_Icc {P : Measure Ω} [IsFiniteMeasure P]
    {C : Ω → Ctx} {π : Ω → Fin n → ℝ} {Ω' : ℝ} (hΩ : 0 < Ω') (a : Ctx → Fin n → ℝ)
    (hIcc : ∀ᵐ c ∂(P.map C),
      ∀ᵐ p ∂(condDistrib π C P c), ∀ t : Fin n, p t ∈ Icc (a c t) (a c t + Ω')) :
    IsSubgaussianPriceLaw P C π (Ω' / 2) := by
  let Sc : Ctx → Set (Fin n → ℝ) := fun c ↦ {p | ∀ t : Fin n, p t ∈ Icc (a c t) (a c t + Ω')}
  refine isSubgaussianPriceLaw_of_bounded hΩ (Sc := Sc) ?_
    (Eventually.of_forall fun c p hp q hq ↦ ?_)
  · filter_upwards [hIcc] with c hc
    have hset : univ \ Sc c = {p | ¬ p ∈ Sc c} := by ext; simp
    rw [hset, ← ae_iff]
    exact hc
  · rw [dist_pi_le_iff hΩ.le]
    intro t
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hp t).1, (hq t).2], by linarith [(hp t).2, (hq t).1]⟩

/-- Context-dependent interval specialization of Hoeffding's lemma on `(Ω, P)`: if $\Omega' > 0$
and $P$-almost surely $\Pi_t(\omega) \in [a(C(\omega), t), a(C(\omega), t) + \Omega']$ for a
measurable lower-endpoint map `a`, then `IsSubgaussianPriceLaw P C π (Ω' / 2)`. -/
theorem isSubgaussianPriceLaw_of_mem_interval_context {P : Measure Ω} [IsFiniteMeasure P]
    {C : Ω → Ctx} {π : Ω → Fin n → ℝ} (hC : AEMeasurable C P) (hπ : AEMeasurable π P)
    {a : Ctx → Fin n → ℝ} (ha : Measurable a) {Ω' : ℝ} (hΩ : 0 < Ω')
    (hmem : ∀ᵐ ω ∂P, ∀ t : Fin n, π ω t ∈ Icc (a (C ω) t) (a (C ω) t + Ω')) :
    IsSubgaussianPriceLaw P C π (Ω' / 2) := by
  let E : Set (Ctx × (Fin n → ℝ)) :=
    {q | ¬ ∀ t : Fin n, q.2 t ∈ Icc (a q.1 t) (a q.1 t + Ω')}
  have hEc_meas : MeasurableSet Eᶜ := by
    have hEq : Eᶜ = ⋂ t : Fin n,
        {q : Ctx × (Fin n → ℝ) | a q.1 t ≤ q.2 t} ∩
          {q : Ctx × (Fin n → ℝ) | q.2 t ≤ a q.1 t + Ω'} := by
      ext q
      simp [E, mem_Icc]
    rw [hEq]
    refine MeasurableSet.iInter fun t ↦ ?_
    have ha_meas : Measurable fun q : Ctx × (Fin n → ℝ) ↦ a q.1 t :=
      (measurable_pi_apply t).comp (ha.comp measurable_fst)
    have hq_meas : Measurable fun q : Ctx × (Fin n → ℝ) ↦ q.2 t :=
      (measurable_pi_apply t).comp measurable_snd
    exact (measurableSet_le ha_meas hq_meas).inter
      (measurableSet_le hq_meas (ha_meas.add measurable_const))
  have hE_meas : MeasurableSet E := MeasurableSet.of_compl hEc_meas
  have hmap_null : (P.map fun ω ↦ (C ω, π ω)) E = 0 := by
    rw [Measure.map_apply_of_aemeasurable (hC.prodMk hπ) hE_meas]
    exact ae_iff.mp hmem
  rw [← compProd_map_condDistrib hC hπ, Measure.compProd_apply hE_meas] at hmap_null
  have hae_null : ∀ᵐ c ∂(P.map C), condDistrib π C P c (Prod.mk c ⁻¹' E) = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE_meas)).mp hmap_null
  refine isSubgaussianPriceLaw_of_condDistrib_mem_Icc hΩ a ?_
  filter_upwards [hae_null] with c hc
  exact ae_iff.mpr hc

/-- **Hoeffding's lemma on `(Ω, P)`**: if every settlement price coordinate lies $P$-almost surely
in a common interval $[a, a + \Omega']$ of width $\Omega' > 0$, then `IsSubgaussianPriceLaw P C π
(\Omega' / 2)` holds. -/
theorem isSubgaussianPriceLaw_of_mem_interval {P : Measure Ω} [IsFiniteMeasure P]
    {C : Ω → Ctx} {π : Ω → Fin n → ℝ} (hC : AEMeasurable C P) (hπ : AEMeasurable π P)
    {a Ω' : ℝ} (hΩ : 0 < Ω')
    (hmem : ∀ᵐ ω ∂P, ∀ t : Fin n, π ω t ∈ Icc a (a + Ω')) :
    IsSubgaussianPriceLaw P C π (Ω' / 2) :=
  isSubgaussianPriceLaw_of_mem_interval_context hC hπ (a := fun _ _ ↦ a) measurable_const hΩ hmem

end SubgaussianPriceLaw

/-! ### Moments, Bobkov–Götze transport–entropy, and Kantorovich–Rubinstein mean bounds -/

section TransportAndWasserstein

variable {n : ℕ} {Ω Ctx : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]

private lemma lipschitzWith_eval (t : Fin n) : LipschitzWith 1 (fun p : Fin n → ℝ ↦ p t) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist p q t

private lemma lipschitzWith_neg_eval (t : Fin n) : LipschitzWith 1 (fun p : Fin n → ℝ ↦ -p t) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [NNReal.coe_one, one_mul, dist_neg_neg]
    exact dist_le_pi_dist p q t

private lemma hasFiniteMoment_one_of_forall_lipschitzWith {Q : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure Q] {s : ℝ}
    (hsub : ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂Q) (Real.toNNReal (s ^ 2)) Q) :
    TauCeti.HasFiniteMoment 1 Q := by
  let g : (Fin n → ℝ) → ℝ := fun p ↦ dist 0 p
  have hg_sub : Integrable (fun p ↦ g p - ∫ q, g q ∂Q) Q :=
    (hsub g (LipschitzWith.dist_right (0 : Fin n → ℝ))).integrable
  have hg_int : Integrable g Q :=
    (hg_sub.add (integrable_const (∫ q, g q ∂Q))).congr
      (.of_forall fun p ↦ sub_add_cancel (g p) _)
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0 Q]
  have hfin : ∫⁻ p, ‖g p‖ₑ ∂Q ≠ ∞ := hg_int.hasFiniteIntegral.ne
  have heq : (∫⁻ p, edist 0 p ^ (1 : ℝ≥0∞).toReal ∂Q) = ∫⁻ p, ‖g p‖ₑ ∂Q :=
    lintegral_congr fun p ↦ by
      simp only [g, ENNReal.toReal_one, ENNReal.rpow_one, edist_dist,
        Real.eNorm_eq_ofReal dist_nonneg]
  rwa [heq]

private lemma hasFiniteMoment_one_of_integrable_id {Q : Measure (Fin n → ℝ)} [IsFiniteMeasure Q]
    (h : Integrable id Q) : TauCeti.HasFiniteMoment 1 Q := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0 Q]
  have hfin : ∫⁻ p : Fin n → ℝ, ‖p‖ₑ ∂Q ≠ ∞ := h.hasFiniteIntegral.ne
  have heq : (∫⁻ p : Fin n → ℝ, edist 0 p ^ (1 : ℝ≥0∞).toReal ∂Q) = ∫⁻ p, ‖p‖ₑ ∂Q :=
    lintegral_congr fun p ↦ by
      simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_comm (0 : Fin n → ℝ),
        eDist_eq_eNorm_sub, sub_zero]
  rwa [heq]

/-- Under `IsSubgaussianPriceLaw P C π s`, `condDistrib π C P c` has finite first Wasserstein
moment for $C_\# P$-almost every context $c$. -/
theorem ae_hasFiniteMoment_one_condDistrib {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s) :
    ∀ᵐ c ∂(P.map C), TauCeti.HasFiniteMoment 1 (condDistrib π C P c) := by
  filter_upwards [hsub.ae_hasSubgaussianMGF] with c hc
  exact hasFiniteMoment_one_of_forall_lipschitzWith hc

/-- **Bobkov–Götze transportation–entropy inequality** ($T_1(c)$): on a second-countable
standard Borel metric space, if every $1$-Lipschitz observable has centered $c$-sub-Gaussian
moment-generating function under `ν`, then `W₁(μ, ν) ^ 2 ≤ 2 * c * klDiv μ ν`. -/
theorem bobkovGotze_wassersteinEDist_sq_le {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {c : ℝ≥0} (hsub : ∀ f : X → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) c ν)
    (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν := by
  have hW_le : TauCeti.wassersteinEDist 1 μ ν ≤
      ENNReal.ofReal (Real.sqrt (2 * (c : ℝ) * (klDiv μ ν).toReal)) := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν]
    refine iSup₂_le fun f hf ↦ ?_
    have hf_sub := hsub f hf
    have hf_μ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
    set d : ℝ := ∫ x, f x ∂μ - ∫ y, f y ∂ν
    have hquad : ∀ lam : ℝ, lam * d - (c : ℝ) * lam ^ 2 / 2 ≤ (klDiv μ ν).toReal := fun lam ↦ by
      let g : X → ℝ := fun x ↦ lam * (f x - ∫ y, f y ∂ν)
      have hg_μ : Integrable g μ := (hf_μ.sub (integrable_const _)).const_mul lam
      have hg_exp : Integrable (fun x ↦ Real.exp (g x)) ν := hf_sub.integrable_exp_mul lam
      have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
        (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hg_μ hg_exp)
      have hg_int : ∫ x, g x ∂μ = lam * d := by
        simp only [g, integral_const_mul, integral_sub hf_μ (integrable_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul, d]
      have hcgf : Real.log (∫ x, Real.exp (g x) ∂ν) ≤ (c : ℝ) * lam ^ 2 / 2 := by
        have h := hf_sub.cgf_le lam
        rw [cgf, mgf] at h
        exact h
      linarith
    rcases eq_or_ne c 0 with rfl | hc0
    · have hd_le : d ≤ 0 := by
        by_contra hd_pos
        push Not at hd_pos
        have h1 := hquad (((klDiv μ ν).toReal + 1) / d)
        rw [NNReal.coe_zero, zero_mul, zero_div, sub_zero, div_mul_cancel₀ _ hd_pos.ne'] at h1
        linarith
      exact ENNReal.ofReal_le_ofReal (hd_le.trans (Real.sqrt_nonneg _))
    · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
      have hopt := hquad (d / c)
      have hd_sq : d ^ 2 ≤ 2 * (c : ℝ) * (klDiv μ ν).toReal := by
        have hmul := mul_le_mul_of_nonneg_left hopt (by positivity : (0 : ℝ) ≤ 2 * (c : ℝ))
        have hlhs : 2 * (c : ℝ) * ((d / (c : ℝ)) * d - (c : ℝ) * (d / (c : ℝ)) ^ 2 / 2) =
            d ^ 2 := by
          have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'
          calc 2 * (c : ℝ) * ((d / (c : ℝ)) * d - (c : ℝ) * (d / (c : ℝ)) ^ 2 / 2)
              = 2 * ((c : ℝ) * (d / (c : ℝ))) * d - ((c : ℝ) * (d / (c : ℝ))) ^ 2 := by ring
            _ = 2 * d * d - d ^ 2 := by rw [mul_div_cancel₀ _ hc_ne]
            _ = d ^ 2 := by ring
        linarith
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hd_sq)
  calc TauCeti.wassersteinEDist 1 μ ν ^ 2
      ≤ ENNReal.ofReal (Real.sqrt (2 * (c : ℝ) * (klDiv μ ν).toReal)) ^ 2 :=
        pow_le_pow_left' hW_le 2
    _ = ENNReal.ofReal (Real.sqrt (2 * (c : ℝ) * (klDiv μ ν).toReal) ^ 2) :=
        (ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2).symm
    _ = ENNReal.ofReal (2 * (c : ℝ) * (klDiv μ ν).toReal) := by
        rw [Real.sq_sqrt (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
    _ = 2 * (c : ℝ≥0∞) * klDiv μ ν := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hkl]

/-- **Bobkov–Götze transport–entropy deduction**: under `IsSubgaussianPriceLaw P C π s`,
`condDistrib π C P c` satisfies Marton's transportation–entropy inequality $T_1(s^2)$ for the
supremum metric on `Fin n → ℝ`, for $C_\# P$-almost every context $c$. -/
theorem wassersteinEDist_condDistrib_sq_le {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx}
    {π : Ω → Fin n → ℝ} {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s) :
    ∀ᵐ c ∂(P.map C), ∀ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ →
      TauCeti.HasFiniteMoment 1 μ → klDiv μ (condDistrib π C P c) ≠ ∞ →
      TauCeti.wassersteinEDist 1 μ (condDistrib π C P c) ^ 2 ≤
        2 * (Real.toNNReal (s ^ 2) : ℝ≥0∞) * klDiv μ (condDistrib π C P c) := by
  filter_upwards [hsub.ae_hasSubgaussianMGF] with c hc μ _ hμ hkl
  exact bobkovGotze_wassersteinEDist_sq_le hμ
    (hasFiniteMoment_one_of_forall_lipschitzWith hc) hc hkl

/-- **Kantorovich–Rubinstein scalar mean gap bound**: for any $K$-Lipschitz integrable observable
`f` on an extended pseudometric space, `|∫ f ∂μ - ∫ f ∂ν| ≤ K * (W₁(μ, ν)).toReal` whenever
`W₁(μ, ν) ≠ ∞`. -/
theorem abs_integral_sub_le_wasserstein {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]
    {μ ν : Measure E} {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hw : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    |∫ p, f p ∂μ - ∫ p, f p ∂ν| ≤ (K : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  rcases eq_or_ne K 0 with rfl | hK0
  · simp only [NNReal.coe_zero, zero_mul]
    obtain ⟨ρ, hρ, _⟩ := TauCeti.wassersteinEDist_lt_iff.mp hw.lt_top
    rcases isEmpty_or_nonempty E with hE | hE
    · have hμ0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
      have hν0 : ν = 0 := Measure.eq_zero_of_isEmpty ν
      simp [hμ0, hν0]
    · obtain ⟨x₀⟩ := hE
      have hconst : ∀ x : E, f x = f x₀ := fun x ↦ by
        have hed := hf.edist_le_mul x x₀
        simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hed
        exact edist_eq_zero.mp hed
      have hmass : μ.real univ = ν.real univ := by
        simp only [Measure.real, ← hρ.fst_eq, ← hρ.snd_eq, Measure.fst_univ, Measure.snd_univ]
      have h1 : ∫ p, f p ∂μ = μ.real univ * f x₀ := by
        simp [hconst, smul_eq_mul]
      have h2 : ∫ p, f p ∂ν = ν.real univ * f x₀ := by
        simp [hconst, smul_eq_mul]
      rw [h1, h2, hmass, sub_self, abs_zero]
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    let g : E → ℝ := fun p ↦ (K : ℝ)⁻¹ * f p
    have hg_lip : LipschitzWith 1 g := by
      refine LipschitzWith.of_edist_le fun x y ↦ ?_
      change edist ((K : ℝ)⁻¹ * f x) ((K : ℝ)⁻¹ * f y) ≤ edist x y
      rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_inv,
        abs_of_nonneg K.coe_nonneg, ENNReal.ofReal_mul (inv_nonneg.mpr K.coe_nonneg),
        ← Real.dist_eq, ← edist_dist]
      calc ENNReal.ofReal (K : ℝ)⁻¹ * edist (f x) (f y)
          ≤ ENNReal.ofReal (K : ℝ)⁻¹ * ((K : ℝ≥0∞) * edist x y) :=
            mul_le_mul_right (hf.edist_le_mul x y) _
        _ = (ENNReal.ofReal (K : ℝ)⁻¹ * ENNReal.ofReal (K : ℝ)) * edist x y := by
            rw [ENNReal.ofReal_coe_nnreal, mul_assoc]
        _ = 1 * edist x y := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr K.coe_nonneg), inv_mul_cancel₀ hK_ne,
              ENNReal.ofReal_one]
        _ = edist x y := one_mul _
    have hgμ : Integrable g μ := hμ.const_mul (K : ℝ)⁻¹
    have hgν : Integrable g ν := hν.const_mul (K : ℝ)⁻¹
    have hpos : ENNReal.ofReal (∫ p, g p ∂μ - ∫ p, g p ∂ν) ≤ TauCeti.wassersteinEDist 1 μ ν :=
      TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip hgμ hgν
    have hneg : ENNReal.ofReal (∫ p, g p ∂ν - ∫ p, g p ∂μ) ≤ TauCeti.wassersteinEDist 1 μ ν := by
      have h := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        hg_lip.neg hgμ.neg hgν.neg
      simp only [Pi.neg_apply, integral_neg] at h
      rwa [neg_sub_neg] at h
    have habs_enn :
        ENNReal.ofReal |∫ p, g p ∂μ - ∫ p, g p ∂ν| ≤ TauCeti.wassersteinEDist 1 μ ν := by
      rcases abs_cases (∫ p, g p ∂μ - ∫ p, g p ∂ν) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rwa [heq]
      · rw [heq, neg_sub]
        exact hneg
    have habs_real : |∫ p, g p ∂μ - ∫ p, g p ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
      exact ENNReal.toReal_mono hw habs_enn
    have hscale : |∫ p, f p ∂μ - ∫ p, f p ∂ν| = (K : ℝ) * |∫ p, g p ∂μ - ∫ p, g p ∂ν| := by
      have hgμ_eq : ∫ p, g p ∂μ = (K : ℝ)⁻¹ * ∫ p, f p ∂μ := integral_const_mul _ _
      have hgν_eq : ∫ p, g p ∂ν = (K : ℝ)⁻¹ * ∫ p, f p ∂ν := integral_const_mul _ _
      rw [hgμ_eq, hgν_eq, ← mul_sub, abs_mul, abs_inv, abs_of_nonneg K.coe_nonneg,
        ← mul_assoc, mul_inv_cancel₀ hK_ne, one_mul]
    rw [hscale]
    exact mul_le_mul_of_nonneg_left habs_real K.coe_nonneg

/-- Unconditional `ℝ≥0∞` Kantorovich–Rubinstein bound on the supremum-norm mean gap of two
price laws on `Fin n → ℝ`. -/
theorem ofReal_norm_integral_sub_le_wasserstein {μ ν : Measure (Fin n → ℝ)}
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ENNReal.ofReal ‖∫ p, p ∂μ - ∫ p, p ∂ν‖ ≤ TauCeti.wassersteinEDist 1 μ ν := by
  by_cases hw : TauCeti.wassersteinEDist 1 μ ν = ∞
  · rw [hw]
    exact le_top
  · have hμc : ∀ t : Fin n, Integrable (fun p : Fin n → ℝ ↦ p t) μ :=
      integrable_pi_iff.mp hμ
    have hνc : ∀ t : Fin n, Integrable (fun p : Fin n → ℝ ↦ p t) ν :=
      integrable_pi_iff.mp hν
    have hnorm : ‖∫ p, p ∂μ - ∫ p, p ∂ν‖ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      refine (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr fun t ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs, eval_integral hμc t, eval_integral hνc t]
      simpa only [NNReal.coe_one, one_mul] using
        abs_integral_sub_le_wasserstein (lipschitzWith_eval t) (hμc t) (hνc t) hw
    calc ENNReal.ofReal ‖∫ p, p ∂μ - ∫ p, p ∂ν‖
        ≤ ENNReal.ofReal (TauCeti.wassersteinEDist 1 μ ν).toReal := ENNReal.ofReal_le_ofReal hnorm
      _ = TauCeti.wassersteinEDist 1 μ ν := ENNReal.ofReal_toReal hw

/-- **Kantorovich–Rubinstein vector mean gap bound**: for integrable price laws `μ, ν` on
$(\mathrm{Fin}\,n \to \mathbb{R}, \|\cdot\|_\infty)$ at finite $W_1$-distance,
`‖∫ p, p ∂μ - ∫ p, p ∂ν‖ ≤ (W₁(μ, ν)).toReal`. -/
theorem norm_integral_sub_le_wasserstein {μ ν : Measure (Fin n → ℝ)}
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hw : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    ‖∫ p, p ∂μ - ∫ p, p ∂ν‖ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  rw [← ENNReal.toReal_ofReal (norm_nonneg _)]
  exact ENNReal.toReal_mono hw (ofReal_norm_integral_sub_le_wasserstein hμ hν)

/-- Coordinate-integrability convenience version of `norm_integral_sub_le_wasserstein`. -/
theorem norm_integral_sub_le_wasserstein_of_coord {μ ν : Measure (Fin n → ℝ)}
    (hμ : ∀ t : Fin n, Integrable (fun p : Fin n → ℝ ↦ p t) μ)
    (hν : ∀ t : Fin n, Integrable (fun p : Fin n → ℝ ↦ p t) ν)
    (hw : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    ‖∫ p, p ∂μ - ∫ p, p ∂ν‖ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
  norm_integral_sub_le_wasserstein (integrable_pi_iff.mpr hμ) (integrable_pi_iff.mpr hν) hw

/-- Pointwise KL-Wasserstein mean gap bound (Appendix A): if `condDistrib π C P c` satisfies
the centered $s^2$-sub-Gaussian MGF condition for all $1$-Lipschitz observables with `0 < s`,
both posterior and prior laws have integrable identity, and
`klDiv (condDistrib π (C, S) P (c, ς)) (condDistrib π C P c) ≠ ∞`, then
`‖E[Π | C = c, S = ς] - E[Π | C = c]‖_∞ ≤ s * √(2 * KL)`. -/
theorem norm_condDistrib_mean_sub_le {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx} {S : Ω → α}
    {π : Ω → Fin n → ℝ} {s : ℝ} (hs : 0 < s) (c : Ctx) (ς : α)
    (hsub_c : ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂(condDistrib π C P c))
        (Real.toNNReal (s ^ 2)) (condDistrib π C P c))
    (hpost : Integrable id (condDistrib π (fun ω ↦ (C ω, S ω)) P (c, ς)))
    (hprior : Integrable id (condDistrib π C P c))
    (hkl : klDiv (condDistrib π (fun ω ↦ (C ω, S ω)) P (c, ς)) (condDistrib π C P c) ≠ ∞) :
    ‖∫ y, y ∂(condDistrib π (fun ω ↦ (C ω, S ω)) P (c, ς)) -
        ∫ y, y ∂(condDistrib π C P c)‖ ≤
      s * Real.sqrt
        (2 * (klDiv (condDistrib π (fun ω ↦ (C ω, S ω)) P (c, ς))
          (condDistrib π C P c)).toReal) := by
  let Pcs := condDistrib π (fun ω ↦ (C ω, S ω)) P (c, ς)
  let Qc := condDistrib π C P c
  have hPcs_mom : TauCeti.HasFiniteMoment 1 Pcs := hasFiniteMoment_one_of_integrable_id hpost
  have hQc_mom : TauCeti.HasFiniteMoment 1 Qc :=
    hasFiniteMoment_one_of_forall_lipschitzWith hsub_c
  have hW_sq := bobkovGotze_wassersteinEDist_sq_le hPcs_mom hQc_mom hsub_c hkl
  have hrhs_top : 2 * (Real.toNNReal (s ^ 2) : ℝ≥0∞) * klDiv Pcs Qc ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hkl
  have hw_sq_top : TauCeti.wassersteinEDist 1 Pcs Qc ^ 2 ≠ ∞ := ne_top_of_le_ne_top hrhs_top hW_sq
  have hw_top : TauCeti.wassersteinEDist 1 Pcs Qc ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_pow two_ne_zero] at hw_sq_top
    exact hw_sq_top rfl
  have hkr := norm_integral_sub_le_wasserstein hpost hprior hw_top
  have hsq_real := ENNReal.toReal_mono hrhs_top hW_sq
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.coe_toReal, Real.coe_toNNReal (s ^ 2) (sq_nonneg s)] at hsq_real
  have htarget_sq : 2 * s ^ 2 * (klDiv Pcs Qc).toReal =
      (s * Real.sqrt (2 * (klDiv Pcs Qc).toReal)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [htarget_sq] at hsq_real
  have hpos : 0 ≤ s * Real.sqrt (2 * (klDiv Pcs Qc).toReal) := by positivity
  have hw_le : (TauCeti.wassersteinEDist 1 Pcs Qc).toReal ≤
      s * Real.sqrt (2 * (klDiv Pcs Qc).toReal) := by
    nlinarith [hpos, ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 Pcs Qc)]
  exact hkr.trans hw_le

end TransportAndWasserstein

/-! ### Disintegration of conditional mutual information $I(S; \Pi \mid C)$ -/

section ConditionalMutualInfoBridge

variable {n : ℕ} {Ω Ctx α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]
  [MeasurableSpace α]

/-- Joint measurability of `(c, ς) ↦ klDiv (condDistrib π (C, S) P (c, ς)) (condDistrib π C P c)`.
-/
theorem measurable_klDiv_condDistrib (P : Measure Ω) [IsFiniteMeasure P] (C : Ω → Ctx)
    (S : Ω → α) (π : Ω → Fin n → ℝ) :
    Measurable fun p : Ctx × α ↦
      klDiv (condDistrib π (fun ω ↦ (C ω, S ω)) P p) (condDistrib π C P p.1) := by
  let κpost : Kernel (Ctx × α) (Fin n → ℝ) := condDistrib π (fun ω ↦ (C ω, S ω)) P
  let κprior : Kernel (Ctx × α) (Fin n → ℝ) := (condDistrib π C P).comap Prod.fst measurable_fst
  change Measurable fun p : Ctx × α ↦ klDiv (κpost p) (κprior p)
  exact Kernel.measurable_klDiv κpost κprior

/-- Iterated relative-entropy disintegration of `InformationTheory.condMutualInfoRV S π C P` along
`P.map C` and `condDistrib S C P`. -/
theorem condMutualInfoRV_eq_lintegral_lintegral_klDiv [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx} {S : Ω → α} {π : Ω → Fin n → ℝ}
    (hC : AEMeasurable C P) (hS : AEMeasurable S P) (hπ : AEMeasurable π P) :
    InformationTheory.condMutualInfoRV S π C P =
      ∫⁻ c, ∫⁻ ς,
        klDiv (condDistrib π (fun ω ↦ (C ω, S ω)) P (c, ς)) (condDistrib π C P c)
        ∂(condDistrib S C P c) ∂(P.map C) := by
  rw [InformationTheory.condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hS hπ hC]
  refine lintegral_congr_ae ?_
  filter_upwards [InformationTheory.sampleCondMutualInfo_eq_klDiv_ae hS hπ hC,
    condDistrib_pair_ae_eq_compProd hC hS hπ] with c hsample hpair
  rw [hsample, hpair, Kernel.prod_apply, Kernel.compProd_apply_eq_compProd_sectR,
    ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  refine lintegral_congr fun ς ↦ ?_
  rw [Kernel.sectR_apply, Kernel.const_apply]

/-- **Joint KL disintegration of conditional mutual information**:
`I_P(S; Π | C) = ∫⁻ (c, ς), KL(P_{Π | C=c, S=ς} ‖ P_{Π | C=c}) d(C, S)_# P` (Appendix A). -/
theorem condMutualInfoRV_eq_integral_klDiv [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → Ctx} {S : Ω → α} {π : Ω → Fin n → ℝ}
    (hC : AEMeasurable C P) (hS : AEMeasurable S P) (hπ : AEMeasurable π P) :
    InformationTheory.condMutualInfoRV S π C P =
      ∫⁻ p, klDiv (condDistrib π (fun ω ↦ (C ω, S ω)) P p) (condDistrib π C P p.1)
        ∂(P.map fun ω ↦ (C ω, S ω)) := by
  rw [condMutualInfoRV_eq_lintegral_lintegral_klDiv hC hS hπ,
    ← compProd_map_condDistrib hC hS]
  exact (Measure.lintegral_compProd (measurable_klDiv_condDistrib P C S π)).symm

end ConditionalMutualInfoBridge

/-! ### Euros-per-nat upper bound, information requirement, and falsification clauses -/

section EurosPerNat

variable {n : ℕ} {Ω Ctx α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

private lemma sqrt_le_one_add_abs (y : ℝ) : Real.sqrt y ≤ 1 + |y| := by
  by_cases hy1 : y ≤ 1
  · exact (Real.sqrt_le_sqrt hy1).trans
      (by rw [Real.sqrt_one]; exact le_add_of_nonneg_right (abs_nonneg y))
  · push Not at hy1
    have hy0 : 0 ≤ y := by linarith
    have hsq : Real.sqrt y ≤ y := Real.sqrt_le_iff.mpr ⟨hy0, by nlinarith⟩
    linarith [abs_of_nonneg hy0]

private lemma integrable_sqrt_and_integral_sqrt_le {β : Type*} [MeasurableSpace β]
    {μ : Measure β} [IsProbabilityMeasure μ] {f : β → ℝ} (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfi : Integrable f μ) :
    Integrable (fun x ↦ Real.sqrt (f x)) μ ∧
      ∫ x, Real.sqrt (f x) ∂μ ≤ Real.sqrt (∫ x, f x ∂μ) := by
  have hgi : Integrable (Real.sqrt ∘ f) μ := by
    refine ((integrable_const (1 : ℝ)).add hfi.norm).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hfi.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg (f x))]
    exact sqrt_le_one_add_abs (f x)
  exact ⟨hgi, Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici hf_nn hfi hgi⟩

private lemma bayesValue_sub_baselineValue_le_real {X : Set (Fin n → ℝ)}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P) {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    (hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞) :
    bayesValue X P C S π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal) := by
  let μCS : Measure (Ctx × α) := P.map fun ω ↦ (C ω, S ω)
  have hCS_meas : Measurable (fun ω ↦ (C ω, S ω)) := hC.prodMk hS
  have hμCS_prob : IsProbabilityMeasure μCS := inferInstance
  have hfst_map : μCS.map Prod.fst = P.map C := by
    dsimp only [μCS]
    rw [Measure.map_map measurable_fst hCS_meas]
    rfl
  let postMean : Ctx × α → Fin n → ℝ :=
    fun p ↦ ∫ y, y ∂(condDistrib π (fun ω ↦ (C ω, S ω)) P p)
  let priorMean : Ctx → Fin n → ℝ := fun c ↦ ∫ y, y ∂(condDistrib π C P c)
  have hpost_int : Integrable postMean μCS := by
    have hint_snd : Integrable (fun x : (Ctx × α) × (Fin n → ℝ) ↦ x.2)
        (P.map fun ω ↦ ((C ω, S ω), π ω)) :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable
        (hCS_meas.aemeasurable.prodMk hInt.1.aemeasurable)).mpr hInt
    exact hint_snd.integral_condDistrib_map hCS_meas.aemeasurable hInt.1.aemeasurable
  have hprior_int : Integrable priorMean (P.map C) := by
    have hint_snd : Integrable (fun x : Ctx × (Fin n → ℝ) ↦ x.2)
        (P.map fun ω ↦ (C ω, π ω)) :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable
        (hC.aemeasurable.prodMk hInt.1.aemeasurable)).mpr hInt
    exact hint_snd.integral_condDistrib_map hC.aemeasurable hInt.1.aemeasurable
  have hsup_post_int : Integrable (fun p ↦ supportFun X (postMean p)) μCS :=
    integrable_supportFun_of_integrable hX_comp hX_ne hpost_int
  have hsup_prior_C_int : Integrable (fun c ↦ supportFun X (priorMean c)) (P.map C) :=
    integrable_supportFun_of_integrable hX_comp hX_ne hprior_int
  have hsup_prior_fst :
      Integrable (fun c ↦ supportFun X (priorMean c)) (μCS.map Prod.fst) :=
    hfst_map.symm ▸ hsup_prior_C_int
  have hsup_prior_int : Integrable (fun p : Ctx × α ↦ supportFun X (priorMean p.1)) μCS :=
    hsup_prior_fst.comp_measurable measurable_fst
  have hV0_eq : baselineValue X P C π = ∫ p, supportFun X (priorMean p.1) ∂μCS := by
    rw [baselineValue_eq_integral_condDistrib hX_comp hX_ne hC hInt, ← hfst_map,
      integral_map measurable_fst.aemeasurable hsup_prior_fst.1]
  have hVS_eq : bayesValue X P C S π = ∫ p, supportFun X (postMean p) ∂μCS :=
    bayesValue_eq_integral_condDistrib hX_comp hX_ne hC hS hInt
  let klFn : Ctx × α → ℝ≥0∞ :=
    fun p ↦ klDiv (condDistrib π (fun ω ↦ (C ω, S ω)) P p) (condDistrib π C P p.1)
  have hkl_meas : Measurable klFn := measurable_klDiv_condDistrib P C S π
  have hI_eq : InformationTheory.condMutualInfoRV S π C P = ∫⁻ p, klFn p ∂μCS :=
    condMutualInfoRV_eq_integral_klDiv hC.aemeasurable hS.aemeasurable hInt.1.aemeasurable
  have hkl_lint_fin : ∫⁻ p, klFn p ∂μCS ≠ ∞ := hI_eq ▸ hI_fin
  have hae_kl_fin : ∀ᵐ p ∂μCS, klFn p ≠ ∞ := by
    filter_upwards [ae_lt_top hkl_meas hkl_lint_fin] with p hp
    exact hp.ne
  have hkl_int : Integrable (fun p ↦ (klFn p).toReal) μCS :=
    integrable_toReal_of_lintegral_ne_top hkl_meas.aemeasurable hkl_lint_fin
  have hkl_integral : ∫ p, (klFn p).toReal ∂μCS =
      (InformationTheory.condMutualInfoRV S π C P).toReal := by
    rw [hI_eq]
    exact integral_toReal hkl_meas.aemeasurable (ae_lt_top hkl_meas hkl_lint_fin)
  obtain ⟨hsqrt_int, hsqrt_le⟩ := integrable_sqrt_and_integral_sqrt_le
    (.of_forall fun _ ↦ mul_nonneg zero_le_two ENNReal.toReal_nonneg) (hkl_int.const_mul 2)
  have hae_sub : ∀ᵐ p ∂μCS, ∀ f : (Fin n → ℝ) → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun q ↦ f q - ∫ r, f r ∂(condDistrib π C P p.1))
        (Real.toNNReal (s ^ 2)) (condDistrib π C P p.1) :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst_map ▸ hsub.ae_hasSubgaussianMGF)
  have hae_prior_mom : ∀ᵐ p ∂μCS, TauCeti.HasFiniteMoment 1 (condDistrib π C P p.1) :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hfst_map ▸ ae_hasFiniteMoment_one_condDistrib hsub)
  have hae_post_int :
      ∀ᵐ p ∂μCS, Integrable id (condDistrib π (fun ω ↦ (C ω, S ω)) P p) := by
    have hmap_id : Integrable (fun x : (Ctx × α) × (Fin n → ℝ) ↦ x.2)
        (P.map fun ω ↦ ((C ω, S ω), π ω)) :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable
        (hCS_meas.aemeasurable.prodMk hInt.1.aemeasurable)).mpr hInt
    exact (MeasureTheory.AEStronglyMeasurable.ae_integrable_condDistrib_map_iff
      hCS_meas.aemeasurable hInt.1.aemeasurable hmap_id.aestronglyMeasurable).mpr hmap_id |>.1
  have hL_nn : 0 ≤ throughput X := throughput_nonneg hX_comp hX_ne
  have hLs_nn : 0 ≤ throughput X * s := mul_nonneg hL_nn hsub.pos.le
  have hpt : ∀ᵐ p ∂μCS,
      supportFun X (postMean p) - supportFun X (priorMean p.1) ≤
        throughput X * s * Real.sqrt (2 * (klFn p).toReal) := by
    filter_upwards [hae_kl_fin, hae_sub, hae_prior_mom, hae_post_int] with p hklp hsubp hmp hpostp
    have hmean_gap : ‖postMean p - priorMean p.1‖ ≤ s * Real.sqrt (2 * (klFn p).toReal) :=
      norm_condDistrib_mean_sub_le hsub.pos p.1 p.2 hsubp hpostp (hmp.memLp_id.integrable le_rfl)
        hklp
    calc supportFun X (postMean p) - supportFun X (priorMean p.1)
        ≤ |supportFun X (postMean p) - supportFun X (priorMean p.1)| := le_abs_self _
      _ ≤ throughput X * ‖postMean p - priorMean p.1‖ :=
          abs_supportFun_sub_le hX_comp hX_ne _ _
      _ ≤ throughput X * (s * Real.sqrt (2 * (klFn p).toReal)) :=
          mul_le_mul_of_nonneg_left hmean_gap hL_nn
      _ = throughput X * s * Real.sqrt (2 * (klFn p).toReal) := by ring
  rw [hVS_eq, hV0_eq, ← integral_sub hsup_post_int hsup_prior_int]
  calc ∫ p, (supportFun X (postMean p) - supportFun X (priorMean p.1)) ∂μCS
      ≤ ∫ p, throughput X * s * Real.sqrt (2 * (klFn p).toReal) ∂μCS :=
        integral_mono_ae (hsup_post_int.sub hsup_prior_int)
          (hsqrt_int.const_mul (throughput X * s)) hpt
    _ = throughput X * s * ∫ p, Real.sqrt (2 * (klFn p).toReal) ∂μCS :=
        integral_const_mul _ _
    _ ≤ throughput X * s * Real.sqrt (∫ p, 2 * (klFn p).toReal ∂μCS) :=
        mul_le_mul_of_nonneg_left hsqrt_le hLs_nn
    _ = throughput X * s *
          Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal) := by
        rw [integral_const_mul, hkl_integral]

/-- **Unconditional `ℝ≥0∞` Euros-per-nat theorem**: on any nonempty compact feasible set $X$ and
under `IsSubgaussianPriceLaw P C π s`,
$0 \le V(S \mid C) - V_0$ and
$\mathrm{ofReal}(V(S \mid C) - V_0) \le \min\{\mathrm{ofReal}(V_\star - V_0),\,
\mathrm{ofReal}(L(X)) \, \mathrm{ofReal}(s) \, (2 I(S; \Pi \mid C))^{1/2}\}$,
holding unconditionally even when $I(S; \Pi \mid C) = \infty$ or $L(X) = 0$. -/
theorem euros_per_nat_bound_ennreal {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P) {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s) :
    0 ≤ bayesValue X P C S π - baselineValue X P C π ∧
      ENNReal.ofReal (bayesValue X P C S π - baselineValue X P C π) ≤
        min (ENNReal.ofReal (clairvoyantValue X P π - baselineValue X P C π))
          (ENNReal.ofReal (throughput X) * ENNReal.ofReal s *
            (2 * InformationTheory.condMutualInfoRV S π C P) ^ (1 / 2 : ℝ)) := by
  have hlow : 0 ≤ bayesValue X P C S π - baselineValue X P C π :=
    sub_nonneg.mpr (baselineValue_le_bayesValue hX_comp hX_ne hC hS π)
  have hup1 : ENNReal.ofReal (bayesValue X P C S π - baselineValue X P C π) ≤
      ENNReal.ofReal (clairvoyantValue X P π - baselineValue X P C π) :=
    ENNReal.ofReal_le_ofReal (sub_le_sub_right
      (bayesValue_le_clairvoyantValue hX_comp hX_ne hC hS hInt) _)
  refine ⟨hlow, le_min hup1 ?_⟩
  by_cases hIfin : InformationTheory.condMutualInfoRV S π C P = ∞
  · rcases (throughput_nonneg hX_comp hX_ne).eq_or_lt with hL0 | hLpos
    · have hsup0 : ∀ p : Fin n → ℝ, supportFun X p = 0 :=
        fun p ↦ by
          have h := abs_supportFun_le_throughput_mul_norm hX_comp hX_ne p
          rw [← hL0, zero_mul, abs_nonpos_iff] at h
          exact h
      have hVS0 : bayesValue X P C S π = 0 := by simp [bayesValue_def, hsup0]
      have hV00 : baselineValue X P C π = 0 := by simp [baselineValue_def, hsup0]
      simp [hVS0, hV00]
    · have hL_ne : ENNReal.ofReal (throughput X) ≠ 0 := ENNReal.ofReal_pos.mpr hLpos |>.ne'
      have hs_ne : ENNReal.ofReal s ≠ 0 := ENNReal.ofReal_pos.mpr hsub.pos |>.ne'
      have htop_rpow : (2 * InformationTheory.condMutualInfoRV S π C P) ^ (1 / 2 : ℝ) = ∞ := by
        rw [hIfin, ENNReal.mul_top two_ne_zero, ENNReal.top_rpow_of_pos (by norm_num)]
      rw [htop_rpow, ENNReal.mul_top (mul_ne_zero hL_ne hs_ne)]
      exact le_top
  · have hreal := bayesValue_sub_baselineValue_le_real hX_comp hX_ne hC hS hInt hsub hIfin
    have hL_nn : 0 ≤ throughput X := throughput_nonneg hX_comp hX_ne
    have hs_nn : 0 ≤ s := hsub.pos.le
    have hI_nn : 0 ≤ (InformationTheory.condMutualInfoRV S π C P).toReal := ENNReal.toReal_nonneg
    have hsqrt_eq :
        ENNReal.ofReal (Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal)) =
          (2 * InformationTheory.condMutualInfoRV S π C P) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hIfin]
    calc ENNReal.ofReal (bayesValue X P C S π - baselineValue X P C π)
        ≤ ENNReal.ofReal (throughput X * s *
            Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (throughput X) * ENNReal.ofReal s *
            (2 * InformationTheory.condMutualInfoRV S π C P) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hL_nn hs_nn), ENNReal.ofReal_mul hL_nn, hsqrt_eq]

/-- **Euros per nat** (Theorem 1, , Equation 5, ): on any
nonempty compact feasible set $X \subset \mathbb{R}^n$ and under `IsSubgaussianPriceLaw P C π s`
with $I(S; \Pi \mid C) < \infty$,
$0 \le V(S \mid C) - V_0 \le \min\{V_\star - V_0,\, L(X)\,s\,\sqrt{2\,I(S; \Pi \mid C)}\}$. -/
theorem euros_per_nat_bound {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Ω → Ctx} {S : Ω → α}
    (hC : Measurable C) (hS : Measurable S) {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    (hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞) :
    0 ≤ bayesValue X P C S π - baselineValue X P C π ∧
      bayesValue X P C S π - baselineValue X P C π ≤
        min (clairvoyantValue X P π - baselineValue X P C π)
          (throughput X * s *
            Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal)) :=
  ⟨sub_nonneg.mpr (baselineValue_le_bayesValue hX_comp hX_ne hC hS π),
    le_min
      (sub_le_sub_right (bayesValue_le_clairvoyantValue hX_comp hX_ne hC hS hInt) _)
      (bayesValue_sub_baselineValue_le_real hX_comp hX_ne hC hS hInt hsub hI_fin)⟩

/-- **Implied information requirement from a revenue gain**: if a signal achieves a gain
$\Delta V \ge 0$ above climatology ($V(S \mid C) - V_0 \ge \Delta V$) on an asset with positive
throughput $L(X) > 0$, then $I(S; \Pi \mid C) \ge \Delta V^2 / (2 L(X)^2 s^2)$. -/
theorem information_requirement_of_revenue_gain {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (hL : 0 < throughput X) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P) {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    (hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞)
    {ΔV : ℝ} (hΔV : 0 ≤ ΔV) (hgain : ΔV ≤ bayesValue X P C S π - baselineValue X P C π) :
    ΔV ^ 2 / (2 * throughput X ^ 2 * s ^ 2) ≤
      (InformationTheory.condMutualInfoRV S π C P).toReal := by
  have hs : 0 < s := hsub.pos
  have hI_nn : 0 ≤ (InformationTheory.condMutualInfoRV S π C P).toReal := ENNReal.toReal_nonneg
  have hbound : ΔV ≤ throughput X * s *
      Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal) :=
    hgain.trans (bayesValue_sub_baselineValue_le_real hX_comp hX_ne hC hS hInt hsub hI_fin)
  have hsq : ΔV ^ 2 ≤ (throughput X * s *
      Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal)) ^ 2 :=
    pow_le_pow_left₀ hΔV hbound 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hI_nn)] at hsq
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- **Information requirement for uplift share** (Corollary 2, , Equation 6,
): to capture a share $\gamma \in [0, 1]$ of the uplift $V_\star - V_0$,
the signal must carry at least $(\gamma (V_\star - V_0))^2 / (2 L(X)^2 s^2)$ nats. -/
theorem information_requirement {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hL : 0 < throughput X) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P) {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    (hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hcap : γ * (clairvoyantValue X P π - baselineValue X P C π) ≤
      bayesValue X P C S π - baselineValue X P C π) :
    (γ * (clairvoyantValue X P π - baselineValue X P C π)) ^ 2 /
        (2 * throughput X ^ 2 * s ^ 2) ≤
      (InformationTheory.condMutualInfoRV S π C P).toReal := by
  have huplift_nn : 0 ≤ clairvoyantValue X P π - baselineValue X P C π := by
    simpa only [uplift_def] using uplift_nonneg hX_comp hX_ne hC hInt
  exact information_requirement_of_revenue_gain hX_comp hX_ne hL hC hS hInt hsub hI_fin
    (mul_nonneg hγ.1 huplift_nn) hcap

/-- **Section VI.H first falsification bound** (, $\sigma(C, S)$-measurable
policy form): every achieved gain $J(g, S) - V_0$ of a feasible measurable policy lies below the
information ceiling $L(X) s \sqrt{2 I(S; \Pi \mid C)}$. -/
theorem expectedRevenue_sub_baselineValue_le {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {g : Ω → Fin n → ℝ} (hg_meas : AEStronglyMeasurable[sigmaSignalContext C S] g P)
    (hg_mem : ∀ ω, g ω ∈ X) {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    (hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞) :
    expectedRevenue P g π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal) :=
  (sub_le_sub_right (expectedRevenue_le_bayesValue hX_comp hC hS hg_meas hg_mem hInt) _).trans
    (bayesValue_sub_baselineValue_le_real hX_comp hX_ne hC hS hInt hsub hI_fin)

/-- **Section VI.H first falsification bound** (, Borel decision-rule form):
every achieved gain $J(g(C, S), S) - V_0$ lies below $L(X) s \sqrt{2 I(S; \Pi \mid C)}$. -/
theorem expectedRevenue_rule_sub_baselineValue_le {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {g : Ctx × α → Fin n → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ p, g p ∈ X)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P) {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    (hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞) :
    expectedRevenue P (fun ω ↦ g (C ω, S ω)) π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * (InformationTheory.condMutualInfoRV S π C P).toReal) :=
  expectedRevenue_sub_baselineValue_le hX_comp hX_ne hC hS
    (measurable_comp_sigmaSignalContext hg_meas).aestronglyMeasurable
    (fun ω ↦ hg_mem (C ω, S ω)) hInt hsub hI_fin

end EurosPerNat

section ClairvoyantFalsification

variable {n : ℕ} {Ω Ctx α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]
  [MeasurableSpace α]

/-- **Section VI.H second falsification bound** (, $\sigma(C, S)$-measurable
policy form): no feasible policy beats perfect foresight ($J(g, S) \le V_\star$). -/
theorem expectedRevenue_le_clairvoyantValue {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {g : Ω → Fin n → ℝ} (hg_meas : AEStronglyMeasurable[sigmaSignalContext C S] g P)
    (hg_mem : ∀ ω, g ω ∈ X) {π : Ω → Fin n → ℝ} (hInt : Integrable π P) :
    expectedRevenue P g π ≤ clairvoyantValue X P π :=
  (expectedRevenue_le_bayesValue hX_comp hC hS hg_meas hg_mem hInt).trans
    (bayesValue_le_clairvoyantValue hX_comp hX_ne hC hS hInt)

/-- **Section VI.H second falsification bound** (, Borel decision-rule form):
no feasible Borel decision rule beats perfect foresight ($J(g(C, S), S) \le V_\star$). -/
theorem expectedRevenue_rule_le_clairvoyantValue {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {g : Ctx × α → Fin n → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ p, g p ∈ X)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P) :
    expectedRevenue P (fun ω ↦ g (C ω, S ω)) π ≤ clairvoyantValue X P π :=
  expectedRevenue_le_clairvoyantValue hX_comp hX_ne hC hS
    (measurable_comp_sigmaSignalContext hg_meas).aestronglyMeasurable
    (fun ω ↦ hg_mem (C ω, S ω)) hInt

end ClairvoyantFalsification

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuity

private lemma supportFun_witnessAsset_diag {a : ℝ} (ha : 0 ≤ a) :
    supportFun (physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1) ![a, a] = 0 := by
  let X := physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1
  have hX_comp : IsCompact X := isCompact_physicalStorageSetWithExclusion _ _ _ _ _ _
  have hX_ne : X.Nonempty :=
    physicalStorageSetWithExclusion_nonempty
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0_mem : (0 : Fin 2 → ℝ) ∈ X :=
    zero_mem_physicalStorageSetWithExclusion
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_antisymm ?_ (supportFun_nonneg_of_zero_mem hX_comp h0_mem _)
  rw [supportFun_le_iff hX_comp hX_ne]
  intro x hx
  rw [mem_physicalStorageSetWithExclusion_iff] at hx
  rcases hx with ⟨c, d, rfl, _, hd, _, _, _, hbal⟩
  rw [socTrajectory_last_eq_init_iff] at hbal
  simp only [Fin.sum_univ_two] at hbal
  have hsum : c 0 + c 1 = 4 * (d 0 + d 1) := by linarith
  have hrev : revenue (d - c) ![a, a] = -3 * (d 0 + d 1) * a := by
    simp only [revenue_eq_sum, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc
      (d 0 - c 0) * a + (d 1 - c 1) * a = ((d 0 + d 1) - (c 0 + c 1)) * a := by ring
      _ = -3 * (d 0 + d 1) * a := by rw [hsum]; ring
  rw [hrev]
  have hd_nn : 0 ≤ d 0 + d 1 := add_nonneg (hd 0).1 (hd 1).1
  nlinarith

private lemma supportFun_witnessAsset_skew_le :
    supportFun (physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1) ![1, 7] ≤ 3 / 2 ∧
    supportFun (physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1) ![7, 1] ≤ 3 / 2 := by
  let X := physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1
  have hX_comp : IsCompact X := isCompact_physicalStorageSetWithExclusion _ _ _ _ _ _
  have hX_ne : X.Nonempty :=
    physicalStorageSetWithExclusion_nonempty
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [supportFun_le_iff hX_comp hX_ne, supportFun_le_iff hX_comp hX_ne]
  refine ⟨?_, ?_⟩ <;>
  · intro x hx
    rw [mem_physicalStorageSetWithExclusion_iff] at hx
    rcases hx with ⟨c, d, rfl, hc, hd, _, _, _, hbal⟩
    rw [socTrajectory_last_eq_init_iff] at hbal
    simp only [Fin.sum_univ_two] at hbal
    have hsum : c 0 + c 1 = 4 * (d 0 + d 1) := by linarith
    have hc_le : c 0 + c 1 ≤ 2 := by linarith [(hc 0).2, (hc 1).2]
    have hd_le : d 0 + d 1 ≤ 1 / 2 := by linarith
    simp only [revenue_eq_sum, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [(hd 0).1, (hd 1).1, (hc 0).1, (hc 1).1]

private lemma mem_witnessAsset_x1_and_x2 :
    (![-1, 1 / 4] : Fin 2 → ℝ) ∈
      physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 ∧
    (![1 / 4, -1] : Fin 2 → ℝ) ∈
      physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 := by
  rw [mem_physicalStorageSetWithExclusion_iff, mem_physicalStorageSetWithExclusion_iff]
  refine ⟨⟨![1, 0], ![0, 1 / 4], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨![0, 1], ![1 / 4, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> simp
  · intro k; fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_two] <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · rw [socTrajectory_last, Fin.sum_univ_two]; norm_num
  · ext t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> simp
  · intro k; fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_two] <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · rw [socTrajectory_last, Fin.sum_univ_two]; norm_num

/-- **Joint intended-domain non-vacuity witness**: constructs a concrete finite probability space
$\Omega = \mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Bool}$, non-constant calendar context
$C$, noisy forecast signal $S$, bounded price law $\Pi$ with Hoeffding parameter $s = 4$, and the
non-convex two-interval physical storage asset `physicalStorageSetWithExclusion (n := 2) 1 1 2 1
(1 / 2) 1`, simultaneously satisfying all standing hypotheses together with $L(X) > 0$,
$0 < V(S \mid C) - V_0 < V_\star - V_0$, $0 < I(S; \Pi \mid C) < \infty$, and a positive
captured uplift share $\gamma \in (0, 1)$. -/
theorem exists_joint_informationBound_witness :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P)
      (C : Bool × Bool × Bool → Bool) (S : Bool × Bool × Bool → Bool)
      (π : Bool × Bool × Bool → Fin 2 → ℝ) (X : Set (Fin 2 → ℝ)) (s γ : ℝ),
      X = physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 ∧
        IsCompact X ∧ X.Nonempty ∧ 0 < throughput X ∧
        (∃ ω₁ ω₂, C ω₁ ≠ C ω₂) ∧ (∃ ω₁ ω₂, S ω₁ ≠ S ω₂) ∧
        Measurable C ∧ Measurable S ∧ Integrable π P ∧
        IsSubgaussianPriceLaw P C π s ∧
        0 < bayesValue X P C S π - baselineValue X P C π ∧
        bayesValue X P C S π - baselineValue X P C π <
          clairvoyantValue X P π - baselineValue X P C π ∧
        0 < InformationTheory.condMutualInfoRV S π C P ∧
        InformationTheory.condMutualInfoRV S π C P ≠ ∞ ∧
        0 < γ ∧ γ < 1 ∧
        γ * (clairvoyantValue X P π - baselineValue X P C π) ≤
          bayesValue X P C S π - baselineValue X P C π := by
  classical
  let Ω := Bool × Bool × Bool
  let w : Ω → ℝ≥0 := fun ω ↦
    if !ω.1 then (1 / 8 : ℝ≥0) else if ω.2.1 = ω.2.2 then (7 / 32 : ℝ≥0) else (1 / 32 : ℝ≥0)
  let P : Measure Ω := ∑ ω : Ω, (w ω : ℝ≥0∞) • Measure.dirac ω
  have hP_singleton : ∀ ω : Ω, P {ω} = (w ω : ℝ≥0∞) := fun ω ↦ by
    simp only [P, sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton ω), Set.indicator_apply,
      Set.mem_singleton_iff]
    rw [Finset.sum_eq_single ω]
    · simp
    · intro ω' _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ ω))
  have hcoe_sum : ∀ s : Finset Ω,
      (∑ ω ∈ s, (w ω : ℝ≥0∞)) = ((∑ ω ∈ s, w ω : ℝ≥0) : ℝ≥0∞) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp only [Finset.sum_cons, ENNReal.coe_add, ih]
  have hP_finset : ∀ s : Finset Ω, P (s : Set Ω) = ((∑ ω ∈ s, w ω : ℝ≥0) : ℝ≥0∞) := fun s ↦ by
    rw [← sum_measure_singleton]
    simp_rw [hP_singleton]
    exact hcoe_sum s
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    dsimp only [Ω]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    norm_num
  have hP_univ : P Set.univ = 1 := by
    rw [← Finset.coe_univ, hP_finset, hw_sum, ENNReal.coe_one]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let C : Ω → Bool := fun ω ↦ ω.1
  let S : Ω → Bool := fun ω ↦ ω.2.1
  let π : Ω → Fin 2 → ℝ := fun ω ↦
    if ω.1 then (if ω.2.2 then ![0, 8] else ![8, 0]) else ![0, 0]
  let X : Set (Fin 2 → ℝ) := physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1
  have hX_comp : IsCompact X := isCompact_physicalStorageSetWithExclusion _ _ _ _ _ _
  have hX_ne : X.Nonempty :=
    physicalStorageSetWithExclusion_nonempty
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_pos : 0 < throughput X :=
    throughput_physicalStorageSetWithExclusion_pos (n := 2) (le_refl 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC_meas : Measurable C := Measurable.of_discrete
  have hS_meas : Measurable S := Measurable.of_discrete
  have hπ_meas : Measurable π := Measurable.of_discrete
  have hπ_int : Integrable π P := Integrable.of_finite
  have hsub : IsSubgaussianPriceLaw P C π 4 := by
    rw [show (4 : ℝ) = 8 / 2 by norm_num]
    refine isSubgaussianPriceLaw_of_mem_interval hC_meas.aemeasurable hπ_meas.aemeasurable
      (a := (0 : ℝ)) (Ω' := 8) (by norm_num) (Eventually.of_forall fun ω t ↦ ?_)
    rcases ω with ⟨c, s₀, z⟩
    cases c <;> cases z <;> fin_cases t <;> simp [π]
  have hmap_C_singleton : ∀ c : Bool, P.map C {c} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := fun c ↦ by
    rw [Measure.map_apply hC_meas (measurableSet_singleton c),
      show C ⁻¹' {c} = ↑(Finset.univ.filter fun ω : Ω ↦ C ω = c) by ext ω; simp [C],
      hP_finset]
    have hw_c : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ C ω = c), w ω = (1 / 2 : ℝ≥0) := by
      rw [Finset.sum_filter]
      dsimp only [Ω]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      cases c <;> simp [C, w] <;> norm_num
    rw [hw_c]
  have hmap_CS_singleton :
      ∀ p : Bool × Bool, P.map (fun ω ↦ (C ω, S ω)) {p} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := fun p ↦ by
    rw [Measure.map_apply (hC_meas.prodMk hS_meas) (measurableSet_singleton p),
      show (fun ω ↦ (C ω, S ω)) ⁻¹' {p} =
        ↑(Finset.univ.filter fun ω : Ω ↦ (C ω, S ω) = p) by ext ω; simp [C, S],
      hP_finset]
    have hw_p : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ (C ω, S ω) = p), w ω = (1 / 4 : ℝ≥0) := by
      rw [Finset.sum_filter]
      dsimp only [Ω]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rcases p with ⟨c, s₀⟩
      cases c <;> cases s₀ <;> simp [C, S, w] <;> norm_num
    rw [hw_p]
  have hinv2 : ∀ x : ℝ≥0,
      ((1 / 2 : ℝ≥0) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) = ((2 * x : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul, ENNReal.coe_inj]
    norm_num
  have hinv4 : ∀ x : ℝ≥0,
      ((1 / 4 : ℝ≥0) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) = ((4 * x : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul, ENNReal.coe_inj]
    norm_num
  have hcd_C_false : condDistrib π C P false = Measure.dirac ![0, 0] := by
    ext A hA
    rw [condDistrib_apply_of_ne_zero hC_meas hπ_meas false
        (by rw [hmap_C_singleton]; simp) A,
      hmap_C_singleton, Measure.map_apply (hC_meas.prodMk hπ_meas)
        ((measurableSet_singleton false).prod hA)]
    by_cases hm : (![0, 0] : Fin 2 → ℝ) ∈ A
    · have hpre : (fun ω : Ω ↦ (C ω, π ω)) ⁻¹' ({false} ×ˢ A) =
          ↑(Finset.univ.filter fun ω : Ω ↦ C ω = false) := by
        ext ⟨c, s₀, z⟩
        cases c <;> simp [C, π, hm]
      have hw_f : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ C ω = false), w ω = (1 / 2 : ℝ≥0) := by
        rw [Finset.sum_filter]
        dsimp only [Ω]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp [C, w]
        norm_num
      rw [hpre, hP_finset, hw_f, Measure.dirac_apply_of_mem hm,
        ENNReal.inv_mul_cancel (by simp) (by simp)]
    · have hpre : (fun ω : Ω ↦ (C ω, π ω)) ⁻¹' ({false} ×ˢ A) = ∅ := by
        ext ⟨c, s₀, z⟩
        cases c <;> simp [C, π, hm]
      rw [hpre, measure_empty, mul_zero, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hm]
  have hcd_C_true : condDistrib π C P true =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ![0, 8] +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ![8, 0] := by
    ext A hA
    rw [condDistrib_apply_of_ne_zero hC_meas hπ_meas true
        (by rw [hmap_C_singleton]; simp) A,
      hmap_C_singleton, Measure.map_apply (hC_meas.prodMk hπ_meas)
        ((measurableSet_singleton true).prod hA),
      add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hA,
      Measure.dirac_apply' _ hA, smul_eq_mul, smul_eq_mul]
    let Ft : Finset Ω := Finset.univ.filter (fun ω : Ω ↦ ω.1 = true ∧ ω.2.2 = true)
    let Ff : Finset Ω := Finset.univ.filter (fun ω : Ω ↦ ω.1 = true ∧ ω.2.2 = false)
    have hFt_sum : P (Ft : Set Ω) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      have hdec : ∑ ω ∈ Ft, w ω = (1 / 4 : ℝ≥0) := by
        rw [Finset.sum_filter]
        dsimp only [Ω]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp [w]
        norm_num
      rw [hP_finset, hdec]
    have hFf_sum : P (Ff : Set Ω) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      have hdec : ∑ ω ∈ Ff, w ω = (1 / 4 : ℝ≥0) := by
        rw [Finset.sum_filter]
        dsimp only [Ω]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp [w]
        norm_num
      rw [hP_finset, hdec]
    have hdisj : Disjoint (Ft : Set Ω) (Ff : Set Ω) := by
      rw [Set.disjoint_iff]
      intro ω ⟨h1, h2⟩
      simp only [Ft, Ff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact absurd (h1.2.symm.trans h2.2) (by decide)
    by_cases h1 : (![0, 8] : Fin 2 → ℝ) ∈ A <;> by_cases h2 : (![8, 0] : Fin 2 → ℝ) ∈ A
    · have hpre : (fun ω : Ω ↦ (C ω, π ω)) ⁻¹' ({true} ×ˢ A) = (Ft : Set Ω) ∪ (Ff : Set Ω) := by
        ext ⟨c, s₀, z⟩
        cases c <;> cases z <;> simp [C, π, Ft, Ff, h1, h2]
      rw [hpre, measure_union hdisj (Finset.measurableSet Ff), hFt_sum, hFf_sum,
        ← ENNReal.coe_add, hinv2]
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
      rw [← ENNReal.coe_add, ENNReal.coe_inj]
      norm_num
    · have hpre : (fun ω : Ω ↦ (C ω, π ω)) ⁻¹' ({true} ×ˢ A) = (Ft : Set Ω) := by
        ext ⟨c, s₀, z⟩
        cases c <;> cases z <;> simp [C, π, Ft, h1, h2]
      rw [hpre, hFt_sum, hinv2]
      simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply, mul_one,
        mul_zero, add_zero]
      rw [ENNReal.coe_inj]
      norm_num
    · have hpre : (fun ω : Ω ↦ (C ω, π ω)) ⁻¹' ({true} ×ˢ A) = (Ff : Set Ω) := by
        ext ⟨c, s₀, z⟩
        cases c <;> cases z <;> simp [C, π, Ff, h1, h2]
      rw [hpre, hFf_sum, hinv2]
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one,
        mul_zero, zero_add]
      rw [ENNReal.coe_inj]
      norm_num
    · have hpre : (fun ω : Ω ↦ (C ω, π ω)) ⁻¹' ({true} ×ˢ A) = ∅ := by
        ext ⟨c, s₀, z⟩
        cases c <;> cases z <;> simp [C, π, h1, h2]
      rw [hpre, measure_empty, mul_zero]
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, add_zero]
  have hcd_CS : ∀ (c s₀ : Bool), condDistrib π (fun ω ↦ (C ω, S ω)) P (c, s₀) =
      if !c then Measure.dirac ![0, 0]
      else if s₀ then
        ((7 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ![0, 8] +
          ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ![8, 0]
      else
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ![0, 8] +
          ((7 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ![8, 0] := by
    intro c s₀
    ext A hA
    rw [condDistrib_apply_of_ne_zero (hC_meas.prodMk hS_meas) hπ_meas (c, s₀)
        (by rw [hmap_CS_singleton]; simp) A,
      hmap_CS_singleton, Measure.map_apply ((hC_meas.prodMk hS_meas).prodMk hπ_meas)
        ((measurableSet_singleton (c, s₀)).prod hA)]
    cases c
    · simp only [Bool.not_false, ↓reduceIte]
      by_cases hm : (![0, 0] : Fin 2 → ℝ) ∈ A
      · have hpre : (fun ω : Ω ↦ ((C ω, S ω), π ω)) ⁻¹' ({(false, s₀)} ×ˢ A) =
            ↑(Finset.univ.filter fun ω : Ω ↦ (C ω, S ω) = (false, s₀)) := by
          ext ⟨c', s', z'⟩
          cases c' <;> simp [C, S, π, hm]
        have hw_f : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ (C ω, S ω) = (false, s₀)), w ω =
            (1 / 4 : ℝ≥0) := by
          rw [Finset.sum_filter]
          dsimp only [Ω]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          cases s₀ <;> simp [C, S, w] <;> norm_num
        rw [hpre, hP_finset, hw_f, Measure.dirac_apply_of_mem hm,
          ENNReal.inv_mul_cancel (by simp) (by simp)]
      · have hpre : (fun ω : Ω ↦ ((C ω, S ω), π ω)) ⁻¹' ({(false, s₀)} ×ˢ A) = ∅ := by
          ext ⟨c', s', z'⟩
          cases c' <;> simp [C, S, π, hm]
        rw [hpre, measure_empty, mul_zero, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hdisj : Disjoint ({(true, s₀, true)} : Set Ω) {(true, s₀, false)} := by simp
      have hw_ttt : w (true, true, true) = 7 / 32 := by simp [w]
      have hw_ttf : w (true, true, false) = 1 / 32 := by simp [w]
      have hw_tft : w (true, false, true) = 1 / 32 := by simp [w]
      have hw_tff : w (true, false, false) = 7 / 32 := by simp [w]
      by_cases h1 : (![0, 8] : Fin 2 → ℝ) ∈ A <;> by_cases h2 : (![8, 0] : Fin 2 → ℝ) ∈ A
      · have hpre : (fun ω : Ω ↦ ((C ω, S ω), π ω)) ⁻¹' ({(true, s₀)} ×ˢ A) =
            {(true, s₀, true)} ∪ {(true, s₀, false)} := by
          ext ⟨c', s', z'⟩
          dsimp only [Ω]
          cases c' <;> cases z' <;> simp [C, S, π, h1, h2]
        rw [hpre, measure_union hdisj (measurableSet_singleton _), hP_singleton, hP_singleton,
          ← ENNReal.coe_add, hinv4]
        cases s₀
        · rw [hw_tft, hw_tff]
          simp only [Bool.false_eq_true, ↓reduceIte, add_apply, smul_apply,
            Measure.dirac_apply' _ hA, smul_eq_mul, Set.indicator_of_mem h1,
            Set.indicator_of_mem h2, Pi.one_apply, mul_one]
          rw [← ENNReal.coe_add, ENNReal.coe_inj]
          norm_num
        · rw [hw_ttt, hw_ttf]
          simp only [↓reduceIte, add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul,
            Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
          rw [← ENNReal.coe_add, ENNReal.coe_inj]
          norm_num
      · have hpre : (fun ω : Ω ↦ ((C ω, S ω), π ω)) ⁻¹' ({(true, s₀)} ×ˢ A) =
            {(true, s₀, true)} := by
          ext ⟨c', s', z'⟩
          dsimp only [Ω]
          cases c' <;> cases z' <;> simp [C, S, π, h1, h2]
        rw [hpre, hP_singleton, hinv4]
        cases s₀
        · rw [hw_tft]
          simp only [Bool.false_eq_true, ↓reduceIte, add_apply, smul_apply,
            Measure.dirac_apply' _ hA, smul_eq_mul, Set.indicator_of_mem h1,
            Set.indicator_of_notMem h2, Pi.one_apply, mul_one, mul_zero, add_zero]
          rw [ENNReal.coe_inj]
          norm_num
        · rw [hw_ttt]
          simp only [↓reduceIte, add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul,
            Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply, mul_one, mul_zero,
            add_zero]
          rw [ENNReal.coe_inj]
          norm_num
      · have hpre : (fun ω : Ω ↦ ((C ω, S ω), π ω)) ⁻¹' ({(true, s₀)} ×ˢ A) =
            {(true, s₀, false)} := by
          ext ⟨c', s', z'⟩
          dsimp only [Ω]
          cases c' <;> cases z' <;> simp [C, S, π, h1, h2]
        rw [hpre, hP_singleton, hinv4]
        cases s₀
        · rw [hw_tff]
          simp only [Bool.false_eq_true, ↓reduceIte, add_apply, smul_apply,
            Measure.dirac_apply' _ hA, smul_eq_mul, Set.indicator_of_notMem h1,
            Set.indicator_of_mem h2, Pi.one_apply, mul_one, mul_zero, zero_add]
          rw [ENNReal.coe_inj]
          norm_num
        · rw [hw_ttf]
          simp only [↓reduceIte, add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul,
            Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one, mul_zero,
            zero_add]
          rw [ENNReal.coe_inj]
          norm_num
      · have hpre : (fun ω : Ω ↦ ((C ω, S ω), π ω)) ⁻¹' ({(true, s₀)} ×ˢ A) = ∅ := by
          ext ⟨c', s', z'⟩
          dsimp only [Ω]
          cases c' <;> cases z' <;> simp [C, S, π, h1, h2]
        rw [hpre, measure_empty, mul_zero]
        cases s₀
        · simp only [Bool.false_eq_true, ↓reduceIte, add_apply, smul_apply,
            Measure.dirac_apply' _ hA, smul_eq_mul, Set.indicator_of_notMem h1,
            Set.indicator_of_notMem h2, mul_zero, add_zero]
        · simp only [↓reduceIte, add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul,
            Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, add_zero]
  have hint_dirac (v : Fin 2 → ℝ) (r : ℝ≥0) :
      Integrable (fun y : Fin 2 → ℝ ↦ y) ((r : ℝ≥0∞) • Measure.dirac v) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hprior_false : ∫ y : Fin 2 → ℝ, y ∂(condDistrib π C P false) = ![0, 0] := by
    rw [hcd_C_false, integral_dirac]
  have hprior_true : ∫ y : Fin 2 → ℝ, y ∂(condDistrib π C P true) = ![4, 4] := by
    rw [hcd_C_true, integral_add_measure (hint_dirac _ _) (hint_dirac _ _),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    ext t
    fin_cases t <;> simp <;> norm_num
  have hsup_00 : supportFun X ![0, 0] = 0 :=
    supportFun_witnessAsset_diag le_rfl
  have hsup_44 : supportFun X ![4, 4] = 0 :=
    supportFun_witnessAsset_diag (by norm_num)
  have hV0_eq : baselineValue X P C π = 0 := by
    rw [baselineValue_eq_integral_condDistrib hX_comp hX_ne hC_meas hπ_int,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hm_t : (P.map C).real {true} = 1 / 2 := by
      simp [Measure.real, hmap_C_singleton]
    have hm_f : (P.map C).real {false} = 1 / 2 := by
      simp [Measure.real, hmap_C_singleton]
    rw [hm_t, hm_f, hprior_true, hprior_false, hsup_44, hsup_00]
    simp
  have hpost_mean : ∀ (c s₀ : Bool),
      ∫ y : Fin 2 → ℝ, y ∂(condDistrib π (fun ω ↦ (C ω, S ω)) P (c, s₀)) =
        if !c then ![0, 0] else if s₀ then ![1, 7] else ![7, 1] := by
    intro c s₀
    rw [hcd_CS c s₀]
    cases c
    · simp [integral_dirac]
    · cases s₀ <;>
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [integral_add_measure (hint_dirac _ _) (hint_dirac _ _),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        ext t
        fin_cases t <;> simp
  obtain ⟨hx1_mem, hx2_mem⟩ := mem_witnessAsset_x1_and_x2
  have hsup_17_lo : (3 / 4 : ℝ) ≤ supportFun X ![1, 7] := by
    have hrev : (3 / 4 : ℝ) = revenue ![-1, 1 / 4] ![1, 7] := by
      simp [revenue_eq_sum, Fin.sum_univ_two]; norm_num
    exact hrev.trans_le (revenue_le_supportFun hX_comp hx1_mem _)
  have hsup_71_lo : (3 / 4 : ℝ) ≤ supportFun X ![7, 1] := by
    have hrev : (3 / 4 : ℝ) = revenue ![1 / 4, -1] ![7, 1] := by
      simp [revenue_eq_sum, Fin.sum_univ_two]; norm_num
    exact hrev.trans_le (revenue_le_supportFun hX_comp hx2_mem _)
  obtain ⟨hsup_17_hi, hsup_71_hi⟩ := supportFun_witnessAsset_skew_le
  have hVS_bounds : (3 / 8 : ℝ) ≤ bayesValue X P C S π ∧ bayesValue X P C S π ≤ 3 / 4 := by
    rw [bayesValue_eq_integral_condDistrib hX_comp hX_ne hC_meas hS_meas hπ_int,
      integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    have hm : ∀ p : Bool × Bool, (P.map (fun ω ↦ (C ω, S ω))).real {p} = 1 / 4 := fun p ↦ by
      simp [Measure.real, hmap_CS_singleton]
    simp only [hm, hpost_mean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      hsup_00, smul_eq_mul, mul_zero, add_zero]
    constructor <;> linarith
  have hsup_08_lo : (2 : ℝ) ≤ supportFun X ![0, 8] := by
    have hrev : (2 : ℝ) = revenue ![-1, 1 / 4] ![0, 8] := by
      simp [revenue_eq_sum, Fin.sum_univ_two]; norm_num
    exact hrev.trans_le (revenue_le_supportFun hX_comp hx1_mem _)
  have hsup_80_lo : (2 : ℝ) ≤ supportFun X ![8, 0] := by
    have hrev : (2 : ℝ) = revenue ![1 / 4, -1] ![8, 0] := by
      simp [revenue_eq_sum, Fin.sum_univ_two]; norm_num
    exact hrev.trans_le (revenue_le_supportFun hX_comp hx2_mem _)
  have hL_le : throughput X ≤ 5 := by
    have hle := throughput_physicalStorageSetWithExclusion_le (n := 2)
      (Pmax := 1) (Δt := 1) (Emax := 2) (e₀ := 1) (η := 1 / 2) (B := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hVstar_bounds : (1 : ℝ) ≤ clairvoyantValue X P π ∧ clairvoyantValue X P π ≤ 20 := by
    rw [clairvoyantValue_def, integral_fintype Integrable.of_finite]
    have hsum_eq : ∑ ω : Ω, P.real {ω} • supportFun X (π ω) =
        (1 / 4 : ℝ) * supportFun X ![0, 8] +
          (1 / 4 : ℝ) * supportFun X ![8, 0] := by
      dsimp only [Ω]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Measure.real, hP_singleton, smul_eq_mul, w, π,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hsup_00, mul_zero,
        add_zero]
      norm_num
      ring
    have hup_08 : supportFun X ![0, 8] ≤ 40 := by
      have h1 := (le_abs_self _).trans
        (abs_supportFun_le_throughput_mul_norm hX_comp hX_ne ![0, 8])
      have hnorm : ‖(![0, 8] : Fin 2 → ℝ)‖ ≤ 8 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun t ↦ by fin_cases t <;> norm_num
      have hmul : throughput X * ‖(![0, 8] : Fin 2 → ℝ)‖ ≤ 5 * 8 :=
        mul_le_mul hL_le hnorm (norm_nonneg _) (by norm_num)
      linarith
    have hup_80 : supportFun X ![8, 0] ≤ 40 := by
      have h1 := (le_abs_self _).trans
        (abs_supportFun_le_throughput_mul_norm hX_comp hX_ne ![8, 0])
      have hnorm : ‖(![8, 0] : Fin 2 → ℝ)‖ ≤ 8 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun t ↦ by fin_cases t <;> norm_num
      have hmul : throughput X * ‖(![8, 0] : Fin 2 → ℝ)‖ ≤ 5 * 8 :=
        mul_le_mul hL_le hnorm (norm_nonneg _) (by norm_num)
      linarith
    rw [hsum_eq]
    constructor <;> linarith
  have hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞ := by
    rw [InformationTheory.condMutualInfoRV_comm hS_meas.aemeasurable hπ_meas.aemeasurable
      hC_meas.aemeasurable]
    exact InformationTheory.condMutualInfoRV_ne_top_of_finite_right π S C P
  have hbound := euros_per_nat_bound hX_comp hX_ne hC_meas hS_meas hπ_int hsub hI_fin
  have hI_pos : 0 < InformationTheory.condMutualInfoRV S π C P := by
    by_contra hle
    push Not at hle
    have hI0 : InformationTheory.condMutualInfoRV S π C P = 0 := le_antisymm hle bot_le
    have hceil := hbound.2.trans (min_le_right _ _)
    rw [hI0] at hceil
    simp only [ENNReal.toReal_zero, mul_zero, Real.sqrt_zero] at hceil
    linarith [hVS_bounds.1, hV0_eq]
  refine ⟨P, hP_prob, C, S, π, X, 4, 1 / 64, rfl, hX_comp, hX_ne, hL_pos,
    ⟨(false, false, false), (true, false, false), by decide⟩,
    ⟨(false, false, false), (false, true, false), by decide⟩,
    hC_meas, hS_meas, hπ_int, hsub, ?_, ?_, hI_pos, hI_fin, by norm_num, by norm_num, ?_⟩
  · linarith [hVS_bounds.1, hV0_eq]
  · linarith [hVS_bounds.2, hVstar_bounds.1]
  · linarith [hVS_bounds.1, hVstar_bounds.2, hV0_eq]

end NonVacuity

end Papers.arxiv_2608_08377
