module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.ModelAndR2
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Linear Allocation Constraints, Prox-R2 Prior, and Experimental DGPs

Formalizes Sections 2.4--2.5 and Section 5.1 (DGPs and metrics) of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`):

- Domain expertise ordering and ratio constraints (`eq:domain-ordering`, `eq:domain-ratio`);
- Interaction regression index type `MainOrInter p` (`d = p + p(p - 1)/2`) and strong heredity
  constraint set (`eq:interaction-model`, `eq:latent-heredity`);
- Generalized additive model index type `GamTerm p L` and individual/average linear-over-nonlinear
  hierarchies (`eq:gam-individual-hierarchy`--`eq:gam-geometric-hierarchy`);
- Smooth proximal Gaussian prior, induced smoothed logistic-normal prior, and hierarchical
  marginal `Prox-R2` prior (`eq:proposed-prior`);
- Synthetic interaction DGPs `(H1)` and `(H2)` and evaluation metrics (`rmse`, `relRmse`,
  `deltaElpd`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_38879

section MotivatingConstraints

/-- Domain-ordering constraint set `\{\eta : \eta_j \le \eta_k\}` (`eq:domain-ordering`). -/
def domainOrderingSet {ι : Type*} (j k : ι) : Set (EuclideanSpace ℝ ι) :=
  {η | η j ≤ η k}

/-- Ordering on the latent scale is equivalent to ordering of softmax shares. -/
theorem mem_domainOrderingSet_iff_softmax {ι : Type*} [Fintype ι] {j k : ι}
    {η : EuclideanSpace ℝ ι} :
    η ∈ domainOrderingSet j k ↔ softmax η j ≤ softmax η k := by
  have hden : 0 < ∑ r, Real.exp (η r) :=
    Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  simp only [domainOrderingSet, Set.mem_ofPred_eq, softmax_apply, div_le_div_iff_of_pos_right hden,
    Real.exp_le_exp]

/-- `domainOrderingSet j k` is convex and closed. -/
theorem convex_and_isClosed_domainOrderingSet {ι : Type*} (j k : ι) :
    Convex ℝ (domainOrderingSet j k) ∧ IsClosed (domainOrderingSet j k) := by
  refine ⟨fun x hx y hy a b ha hb _ ↦ ?_, ?_⟩
  · simp only [domainOrderingSet, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hx hy ⊢
    nlinarith
  · exact isClosed_le (PiLp.continuous_apply 2 _ j) (PiLp.continuous_apply 2 _ k)

/-- Bounded-ratio constraint set `\{\eta : \eta_j - \eta_k \le \log c\}` (`eq:domain-ratio`). -/
def domainRatioSet {ι : Type*} (j k : ι) (c : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {η | η j - η k ≤ Real.log c}

/-- Ratio bound on the latent scale equals `\phi_j \le c \phi_k` for `0 < c`. -/
theorem mem_domainRatioSet_iff_softmax {ι : Type*} [Fintype ι] {j k : ι} {c : ℝ} (hc : 0 < c)
    {η : EuclideanSpace ℝ ι} :
    η ∈ domainRatioSet j k c ↔ softmax η j ≤ c * softmax η k := by
  have hden : 0 < ∑ r, Real.exp (η r) :=
    Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  simp only [domainRatioSet, Set.mem_ofPred_eq, softmax_apply, mul_div_assoc',
    div_le_div_iff_of_pos_right hden]
  calc η j - η k ≤ Real.log c
      ↔ η j ≤ η k + Real.log c := sub_le_iff_le_add'
    _ ↔ Real.exp (η j) ≤ Real.exp (η k + Real.log c) := Real.exp_le_exp.symm
    _ ↔ Real.exp (η j) ≤ c * Real.exp (η k) := by
      rw [Real.exp_add, Real.exp_log hc, mul_comm]

/-- `domainRatioSet j k c` is convex and closed. -/
theorem convex_and_isClosed_domainRatioSet {ι : Type*} (j k : ι) (c : ℝ) :
    Convex ℝ (domainRatioSet j k c) ∧ IsClosed (domainRatioSet j k c) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, ?_⟩
  · simp only [domainRatioSet, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hx hy ⊢
    have hl : (a * x j + b * y j) - (a * x k + b * y k) =
        a * (x j - x k) + b * (y j - y k) := by ring
    rw [hl]
    nlinarith [show a * Real.log c + b * Real.log c = Real.log c by rw [← add_mul, hab, one_mul]]
  · exact isClosed_le ((PiLp.continuous_apply 2 _ j).sub (PiLp.continuous_apply 2 _ k))
      continuous_const

/-- Index type for all `p` main effects and `p(p - 1)/2` pairwise interactions
(`eq:interaction-model`). -/
abbrev MainOrInter (p : ℕ) : Type := Fin p ⊕ {jk : Fin p × Fin p // jk.1 < jk.2}

/-- Total dimension `d = p + p(p - 1) / 2` of the pairwise interaction model. -/
theorem card_mainOrInter (p : ℕ) :
    Fintype.card (MainOrInter p) = p + p * (p - 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  congr 1
  have hcard : Finset.card (Finset.univ.filter (fun jk : Fin p × Fin p ↦ jk.1 < jk.2)) =
      Nat.choose p 2 := by
    have hbi : Finset.card (Finset.univ.filter (fun jk : Fin p × Fin p ↦ jk.1 < jk.2)) =
        Finset.card (Finset.powersetCard 2 (Finset.univ : Finset (Fin p))) := by
      refine Finset.card_bij (fun jk _ ↦ {jk.1, jk.2}) ?_ ?_ ?_
      · intro ⟨j, k⟩ hjk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk
        simp [Finset.mem_powersetCard, Finset.card_pair hjk.ne]
      · intro ⟨j₁, k₁⟩ hm₁ ⟨j₂, k₂⟩ hm₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
        have hmem1 : j₁ ∈ ({j₂, k₂} : Finset (Fin p)) := heq ▸ by simp
        have hmem2 : k₁ ∈ ({j₂, k₂} : Finset (Fin p)) := heq ▸ by simp
        have hmem3 : j₂ ∈ ({j₁, k₁} : Finset (Fin p)) := heq.symm ▸ by simp
        have hmem4 : k₂ ∈ ({j₁, k₁} : Finset (Fin p)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3 hmem4
        have hj : j₁ = j₂ := by omega
        have hk : k₁ = k₂ := by omega
        exact Prod.ext hj hk
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_trichotomy a b with h | rfl | h
        · exact ⟨(a, b), by simp [h], rfl⟩
        · exact absurd rfl hab
        · exact ⟨(b, a), by simp [h], by rw [Finset.pair_comm]⟩
    rw [hbi, Finset.card_powersetCard, Finset.card_fin]
  rw [show Fintype.card {jk : Fin p × Fin p // jk.1 < jk.2} =
      Finset.card (Finset.univ.filter (fun jk : Fin p × Fin p ↦ jk.1 < jk.2)) from by
    simp [Fintype.card_subtype], hcard, Nat.choose_two_right]

/-- Constructed covariate row `z = (x₁, ..., x_p, (x_j x_k)_{j < k})` (`eq:interaction-model`). -/
def mainOrInterDesignRow {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (MainOrInter p) :=
  WithLp.toLp 2 fun t ↦ match t with
    | Sum.inl j => x j
    | Sum.inr jk => x jk.1.1 * x jk.1.2

/-- Linear predictor of the interaction design vector recovers `eq:interaction-model`. -/
theorem inner_mainOrInterDesignRow {p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (MainOrInter p)) :
    ⟪mainOrInterDesignRow x, β⟫ =
      (∑ j : Fin p, x j * β (Sum.inl j)) +
        ∑ jk : {jk : Fin p × Fin p // jk.1 < jk.2}, x jk.1.1 * x jk.1.2 * β (Sum.inr jk) := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, mainOrInterDesignRow, mul_comm]

/-- Strong heredity constraint set `\{\eta : \eta_{jk} \le (\eta_j + \eta_k)/2\}`
(`eq:latent-heredity`). -/
def heredityConstraintSet (p : ℕ) : Set (EuclideanSpace ℝ (MainOrInter p)) :=
  {η | ∀ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
    η (Sum.inr jk) ≤ (1 / 2 : ℝ) * (η (Sum.inl jk.1.1) + η (Sum.inl jk.1.2))}

/-- Strong heredity equivalence on the variance-allocation scale:
`\phi_{jk} \le \sqrt{\phi_j \phi_k}`. -/
theorem mem_heredityConstraintSet_iff_softmax {p : ℕ}
    {η : EuclideanSpace ℝ (MainOrInter p)} :
    η ∈ heredityConstraintSet p ↔
      ∀ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
        softmax η (Sum.inr jk) ≤
          Real.sqrt (softmax η (Sum.inl jk.1.1) * softmax η (Sum.inl jk.1.2)) := by
  refine forall_congr' fun jk ↦ ?_
  have hden : 0 < ∑ r : MainOrInter p, Real.exp (η r) :=
    Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨Sum.inr jk, Finset.mem_univ _⟩
  simp only [softmax_apply]
  have hsqrt :
      Real.sqrt ((Real.exp (η (Sum.inl jk.1.1)) / ∑ r, Real.exp (η r)) *
        (Real.exp (η (Sum.inl jk.1.2)) / ∑ r, Real.exp (η r))) =
        Real.exp ((1 / 2 : ℝ) * (η (Sum.inl jk.1.1) + η (Sum.inl jk.1.2))) /
          ∑ r, Real.exp (η r) := by
    rw [div_mul_div_comm, ← sq, Real.sqrt_div (by positivity), Real.sqrt_sq hden.le,
      ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 2
    ring
  rw [hsqrt, div_le_div_iff_of_pos_right hden, Real.exp_le_exp]

/-- `heredityConstraintSet p` is convex, closed, and contains `0`. -/
theorem heredityConstraintSet_geometry (p : ℕ) :
    Convex ℝ (heredityConstraintSet p) ∧ IsClosed (heredityConstraintSet p) ∧
      (0 : EuclideanSpace ℝ (MainOrInter p)) ∈ heredityConstraintSet p := by
  refine ⟨fun x hx y hy a b ha hb _ ↦ fun jk ↦ ?_, ?_, fun _ ↦ by simp⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hxj := hx jk
    have hyj := hy jk
    nlinarith
  · have heq : heredityConstraintSet p =
        ⋂ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
          {η : EuclideanSpace ℝ (MainOrInter p) |
            η (Sum.inr jk) ≤ (1 / 2 : ℝ) * (η (Sum.inl jk.1.1) + η (Sum.inl jk.1.2))} := by
      ext η
      simp [heredityConstraintSet]
    rw [heq]
    exact isClosed_iInter fun jk ↦ isClosed_le (PiLp.continuous_apply 2 _ (Sum.inr jk))
      (continuous_const.mul ((PiLp.continuous_apply 2 _ (Sum.inl jk.1.1)).add
        (PiLp.continuous_apply 2 _ (Sum.inl jk.1.2))))

/-- Index type for GAM terms with linear terms `Fin p` and spline terms `Fin (L j)`
(`eq:gam-model`). -/
abbrev GamTerm (p : ℕ) (L : Fin p → ℕ) : Type := Fin p ⊕ Σ j : Fin p, Fin (L j)

/-- Individual GAM linear-over-nonlinear constraint set `\{\eta_{j\ell} \le \eta_j\}`
(`eq:gam-individual-hierarchy`). -/
def gamIndividualSet (p : ℕ) (L : Fin p → ℕ) : Set (EuclideanSpace ℝ (GamTerm p L)) :=
  {η | ∀ j ℓ, η (Sum.inr ⟨j, ℓ⟩) ≤ η (Sum.inl j)}

/-- Individual GAM constraint equivalence on softmax allocations. -/
theorem mem_gamIndividualSet_iff_softmax {p : ℕ} {L : Fin p → ℕ}
    {η : EuclideanSpace ℝ (GamTerm p L)} :
    η ∈ gamIndividualSet p L ↔ ∀ j ℓ, softmax η (Sum.inr ⟨j, ℓ⟩) ≤ softmax η (Sum.inl j) := by
  refine forall₂_congr fun j ℓ ↦ ?_
  have hden : 0 < ∑ r : GamTerm p L, Real.exp (η r) :=
    Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨Sum.inl j, Finset.mem_univ _⟩
  simp only [softmax_apply, div_le_div_iff_of_pos_right hden, Real.exp_le_exp]

/-- Group-average GAM constraint set `\{\frac{1}{L_j}\sum_\ell \eta_{j\ell} \le \eta_j\}`
(`eq:gam-average-hierarchy`). -/
def gamAverageSet (p : ℕ) (L : Fin p → ℕ) : Set (EuclideanSpace ℝ (GamTerm p L)) :=
  {η | ∀ j, 0 < L j → (1 / (L j : ℝ)) * ∑ ℓ : Fin (L j), η (Sum.inr ⟨j, ℓ⟩) ≤ η (Sum.inl j)}

/-- `gamIndividualSet p L` is contained in `gamAverageSet p L`. -/
theorem gamIndividualSet_subset_gamAverageSet (p : ℕ) (L : Fin p → ℕ) :
    gamIndividualSet p L ⊆ gamAverageSet p L := by
  intro η hη j hLj
  have hsum : ∑ ℓ : Fin (L j), η (Sum.inr ⟨j, ℓ⟩) ≤ (L j : ℝ) * η (Sum.inl j) := by
    calc ∑ ℓ : Fin (L j), η (Sum.inr ⟨j, ℓ⟩)
        ≤ ∑ _ℓ : Fin (L j), η (Sum.inl j) := Finset.sum_le_sum fun ℓ _ ↦ hη j ℓ
      _ = (L j : ℝ) * η (Sum.inl j) := by simp
  have hLpos : (0 : ℝ) < L j := Nat.cast_pos.mpr hLj
  rw [one_div, inv_mul_le_iff₀ hLpos]
  exact hsum

/-- `gamAverageSet p L` implies the geometric-mean allocation bound
(`eq:gam-geometric-hierarchy`). -/
theorem geomMean_le_of_mem_gamAverageSet {p : ℕ} {L : Fin p → ℕ}
    {η : EuclideanSpace ℝ (GamTerm p L)} (hη : η ∈ gamAverageSet p L) {j : Fin p}
    (hLj : 0 < L j) :
    (∏ ℓ : Fin (L j), softmax η (Sum.inr ⟨j, ℓ⟩)) ^ ((1 : ℝ) / L j) ≤
      softmax η (Sum.inl j) := by
  have hden : 0 < ∑ r : GamTerm p L, Real.exp (η r) :=
    Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨Sum.inl j, Finset.mem_univ _⟩
  have hprod : ∏ ℓ : Fin (L j), softmax η (Sum.inr ⟨j, ℓ⟩) =
      Real.exp (∑ ℓ : Fin (L j), η (Sum.inr ⟨j, ℓ⟩)) / (∑ r, Real.exp (η r)) ^ L j := by
    simp_rw [softmax_apply, Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const,
      Finset.card_fin]
  rw [hprod, Real.div_rpow (Real.exp_pos _).le (pow_nonneg hden.le _),
    ← Real.rpow_natCast (∑ r, Real.exp (η r)) (L j),
    ← Real.rpow_mul hden.le, mul_one_div_cancel (Nat.cast_pos.mpr hLj).ne', Real.rpow_one,
    ← Real.exp_mul, mul_comm, softmax_apply, div_le_div_iff_of_pos_right hden, Real.exp_le_exp]
  exact hη j hLj

end MotivatingConstraints

section ProximalConstrainedPrior

/-- Proximal Gaussian weight `\exp(-\mathrm{dist}(\eta, \mathcal{E})^2 / (2\lambda))`. -/
def proxWeight {H : Type*} [PseudoMetricSpace H] (E : Set H) (lam : ℝ) (η : H) : ℝ :=
  Real.exp (-(Metric.infDist η E) ^ 2 / (2 * lam))

/-- `proxWeight` is everywhere strictly positive and bounded above by `1`. -/
theorem proxWeight_pos_and_le_one {H : Type*} [PseudoMetricSpace H] (E : Set H)
    {lam : ℝ} (hlam : 0 < lam) (η : H) :
    0 < proxWeight E lam η ∧ proxWeight E lam η ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))

/-- `proxWeight` is continuous and measurable. -/
@[fun_prop]
theorem continuous_proxWeight {H : Type*} [PseudoMetricSpace H] (E : Set H) (lam : ℝ) :
    Continuous (proxWeight E lam) := by
  unfold proxWeight
  exact Real.continuous_exp.comp (((Metric.continuous_infDist_pt E).pow 2).neg.div_const _)

/-- Normalizing constant
`Z_\lambda = \int \exp(-\mathrm{dist}(\eta, \mathcal{E})^2 / (2\lambda))\, d\mu`. -/
def proxNormConst {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    (μ : Measure H) (E : Set H) (lam : ℝ) : ℝ :=
  ∫ η, proxWeight E lam η ∂μ

/-- For a probability measure `μ` and `0 < lam`, `0 < proxNormConst μ E lam ≤ 1`. -/
theorem proxNormConst_pos_and_le_one {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ] (E : Set H)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < proxNormConst μ E lam ∧ proxNormConst μ E lam ≤ 1 := by
  have hint : Integrable (proxWeight E lam) μ :=
    Integrable.of_bound (continuous_proxWeight E lam).aestronglyMeasurable 1
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (proxWeight_pos_and_le_one E hlam η).1.le]
        exact (proxWeight_pos_and_le_one E hlam η).2)
  refine ⟨?_, ?_⟩
  · rw [proxNormConst, integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun η ↦ (proxWeight_pos_and_le_one E hlam η).1.le) hint]
    have hsupp : Function.support (proxWeight E lam) = Set.univ := by
      ext η
      simp [(proxWeight_pos_and_le_one E hlam η).1.ne']
    simp [hsupp]
  · calc proxNormConst μ E lam
        ≤ ∫ _η : H, (1 : ℝ) ∂μ :=
          integral_mono hint (integrable_const 1) fun η ↦ (proxWeight_pos_and_le_one E hlam η).2
      _ = 1 := by simp

/-- Softly constrained measure `\mu_{\mathcal E}^\lambda(A) = Z_\lambda^{-1} \int_A w_\lambda d\mu`.
-/
def proxConstrainedMeasure {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    (μ : Measure H) (E : Set H) (lam : ℝ) : Measure H :=
  ((ENNReal.ofReal (proxNormConst μ E lam))⁻¹ •
    μ.withDensity (fun η ↦ ENNReal.ofReal (proxWeight E lam η)))

/-- `proxConstrainedMeasure μ E lam` is a probability measure whenever `0 < lam` and `μ` is a
probability measure. -/
theorem isProbabilityMeasure_proxConstrainedMeasure {H : Type*} [PseudoMetricSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ] (E : Set H)
    {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (proxConstrainedMeasure μ E lam) := by
  refine ⟨?_⟩
  have hZ := proxNormConst_pos_and_le_one μ E hlam
  have hint : Integrable (proxWeight E lam) μ :=
    Integrable.of_bound (continuous_proxWeight E lam).aestronglyMeasurable 1
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (proxWeight_pos_and_le_one E hlam η).1.le]
        exact (proxWeight_pos_and_le_one E hlam η).2)
  have hlin : (μ.withDensity fun η ↦ ENNReal.ofReal (proxWeight E lam η)) Set.univ =
      ENNReal.ofReal (proxNormConst μ E lam) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun η ↦ (proxWeight_pos_and_le_one E hlam η).1.le)]
    rfl
  rw [proxConstrainedMeasure, smul_apply, smul_eq_mul, hlin,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ.1).ne' ENNReal.ofReal_ne_top]

/-- Smooth constrained Gaussian prior `\mathsf{Normal}_{\mathcal E}^\lambda(\mu_\eta, \Sigma_\eta)`.
-/
def smoothedGaussianPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  proxConstrainedMeasure (multivariateGaussian μ S) E lam

/-- Smooth constrained logistic-normal prior
`\mathsf{LN}_{\mathcal E}^\lambda(\mu_\eta, \Sigma_\eta)` induced via `softmax`
(`sec:proposed-prior`). -/
def smoothedLogisticNormalPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (smoothedGaussianPrior μ S E lam).map softmax

/-- Probability-measure instance for `smoothedGaussianPrior`. -/
theorem isProbabilityMeasure_smoothedGaussianPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (E : Set (EuclideanSpace ℝ ι)) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (smoothedGaussianPrior μ S E lam) :=
  isProbabilityMeasure_proxConstrainedMeasure _ E hlam

/-- Probability-measure instance for `smoothedLogisticNormalPrior`. -/
theorem isProbabilityMeasure_smoothedLogisticNormalPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (E : Set (EuclideanSpace ℝ ι)) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (smoothedLogisticNormalPrior μ S E lam) := by
  let _ := isProbabilityMeasure_smoothedGaussianPrior μ S E hlam
  rw [smoothedLogisticNormalPrior]
  exact ⟨by rw [Measure.map_apply measurable_softmax MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- `smoothedLogisticNormalPrior` is almost surely supported on the open simplex. -/
theorem ae_mem_simplex_smoothedLogisticNormalPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ) :
    ∀ᵐ φ ∂smoothedLogisticNormalPrior μ S E lam, (∀ i, 0 < φ i) ∧ ∑ i, φ i = 1 := by
  rw [smoothedLogisticNormalPrior, ae_map_iff measurable_softmax.aemeasurable]
  · exact ae_of_all _ fun η ↦ ⟨softmax_pos η, sum_softmax η⟩
  · have hpos : MeasurableSet {φ : EuclideanSpace ℝ ι | ∀ i, 0 < φ i} := by
      rw [show {φ : EuclideanSpace ℝ ι | ∀ i, 0 < φ i} =
          ⋂ i : ι, {φ : EuclideanSpace ℝ ι | 0 < φ i} by ext φ; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    have hsum : MeasurableSet {φ : EuclideanSpace ℝ ι | ∑ i, φ i = 1} :=
      measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable) measurable_const
    exact hpos.inter hsum

/-- Empirical second moment `\widehat{\rho}_j = \frac{1}{n} \sum_{i=1}^n z_{ij}^2`
(`eq:proposed-prior`). -/
def empSecondMoment {n : ℕ} {ι : Type*} (Z : Matrix (Fin n) ι ℝ) (j : ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Z i j ^ 2

/-- Conditional coefficient prior kernel
`\beta \mid \phi, \omega^2 \sim`
`\mathsf{Normal}(0, \sigma^2 \mathrm{diag}(\phi_j \omega^2 / \rho_j))`. -/
def proxR2BetaKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (σSq : ℝ) (ρ : ι → ℝ)
    (p : EuclideanSpace ℝ ι × ℝ) : Measure (EuclideanSpace ℝ ι) :=
  normalScaleMixtureMeasure σSq (fun j ↦ p.1 j * p.2 / ρ j)

/-- Measurability of `proxR2BetaKernel`. -/
@[fun_prop]
theorem measurable_proxR2BetaKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ρ : ι → ℝ) : Measurable (proxR2BetaKernel σSq ρ) := by
  unfold proxR2BetaKernel
  simp_rw [normalScaleMixtureMeasure_def, normalScaleMixtureCov_def]
  refine ProbabilityTheory.measurable_multivariateGaussian.comp
    (measurable_const.prodMk ?_)
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ ?_
  dsimp only [Matrix.diagonal, Matrix.of_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    exact measurable_const.mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_fst).mul
        measurable_snd).div_const _)
  · simp [hjk]

/-- Marginal Prox-R2 prior on `\beta` (`eq:proposed-prior`, `eq:beta-marginal-prior`). -/
def proxR2BetaPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ)
    (a b σSq : ℝ) (ρ : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ((smoothedLogisticNormalPrior μ S E lam).prod
    (TauCeti.Probability.betaPrimeMeasure a b)).bind (proxR2BetaKernel σSq ρ)

end ProximalConstrainedPrior

section SimulationDGPsAndMetrics

/-- Coefficient-heredity bound `\bar{\beta}_{jk} = \frac{1}{2}(|\beta_j| + |\beta_k|)` (`(H1)`).
-/
def betaBar {p : ℕ} (βmain : Fin p → ℝ) (jk : {jk : Fin p × Fin p // jk.1 < jk.2}) : ℝ :=
  (1 / 2 : ℝ) * (|βmain jk.1.1| + |βmain jk.1.2|)

/-- Interaction prior law under DGP `(H1)` (`sec:experiment_exp1`). -/
def h1InteractionCoordMeasure {p : ℕ} (βmain : Fin p → ℝ) (σIntSq : ℝ≥0)
    (jk : {jk : Fin p × Fin p // jk.1 < jk.2}) : Measure ℝ :=
  if betaBar βmain jk = 0 then Measure.dirac 0
  else TauCeti.Probability.truncatedNormalMeasure 0 σIntSq
    (Set.Icc (-betaBar βmain jk) (betaBar βmain jk))

/-- Joint interaction prior measure under DGP `(H1)`. -/
def h1InteractionMeasure {p : ℕ} (βmain : Fin p → ℝ) (σIntSq : ℝ≥0) :
    Measure ({jk : Fin p × Fin p // jk.1 < jk.2} → ℝ) :=
  Measure.pi fun jk ↦ h1InteractionCoordMeasure βmain σIntSq jk

/-- Deterministic interaction assignment under DGP `(H2)` (`sec:experiment_exp1`). -/
def h2InteractionCoef {p : ℕ} (βmain : Fin p → ℝ)
    (jk : {jk : Fin p × Fin p // jk.1 < jk.2}) : ℝ :=
  let b₁ := βmain jk.1.1
  let b₂ := βmain jk.1.2
  if b₁ = 0 ∧ b₂ = 0 then 0
  else if b₁ ≠ 0 ∧ b₂ = 0 then b₁
  else if b₁ = 0 ∧ b₂ ≠ 0 then b₂
  else (1 / 2 : ℝ) * (|b₁| + |b₂|)

/-- Group-wise root-mean-squared error (`sec:experiment_exp1`). -/
def groupRmse {ι : Type*} (S : Finset ι) (βHat βTrue : ι → ℝ) : ℝ :=
  Real.sqrt ((S.card : ℝ)⁻¹ * ∑ j ∈ S, (βHat j - βTrue j) ^ 2)

/-- Average relative RMSE against a baseline over replicates (`sec:experiment_exp1`). -/
def relRmse {S_sim : ℕ} (rmseModel rmseBaseline : Fin S_sim → ℝ) : ℝ :=
  (S_sim : ℝ)⁻¹ * ∑ s : Fin S_sim, rmseModel s / rmseBaseline s

/-- ELPD difference `\Delta \mathrm{ELPD}_m^{(s)} = \mathrm{ELPD}_m^{(s)} - \mathrm{ELPD}_0^{(s)}`
(`sec:experiment_exp1`). -/
def deltaElpd (elpdModel elpdBaseline : ℝ) : ℝ := elpdModel - elpdBaseline

end SimulationDGPsAndMetrics

end Papers.arxiv_2610_38879
