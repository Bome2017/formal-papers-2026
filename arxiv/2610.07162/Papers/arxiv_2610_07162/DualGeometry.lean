module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2610_07162.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Anisotropic Path Dual Geometry, Path-Space Couplings, and Weighted Empirical Couplings

This module develops the primal/dual norm geometry on `WeightedTrajectory κ lam p`, the
coordinate gradient representation of Fréchet derivatives, and the path-space and coupling
foundations for `arXiv:2610.07162v1` under standard Lean axioms:

1. **Conjugate exponents (`conjugateExp`)**: Hölder conjugacy $1/p + 1/q = 1$, $q > 1$, and
   $(q - 1) p = q$ for $q = p / (p - 1)$.
2. **Anisotropic primal/dual path geometry**: norm properties of `compSupNorm` and `pathNorm`,
   Hölder duality under `pathInner`, Borel measurability and unit-sphere attainment of
   `pathDualMaximizer`, operator-norm identification of `pathPairingCLM`, and first-order Taylor
   expansion via `pathGrad`.
3. **Path spaces and couplings**: Borel measurability and diameter bounds for `IsPathSpace`,
   compactness sufficiency, outer-measure support preservation `isProbOn_prod_of_isCoupling`
   without measurability of $\Xi$, almost-sure $W_\infty$ couplings, and diagonal empirical
   coupling bounds (`weighted_coupling_bound`).

## Main declarations

* `Papers.arxiv_2610_07162.conjugateExp_gt_one`,
  `Papers.arxiv_2610_07162.inv_add_inv_conjugateExp`,
  `Papers.arxiv_2610_07162.holderConjugate_conjugateExp`,
  `Papers.arxiv_2610_07162.sub_one_mul_eq_conjugateExp`
* `Papers.arxiv_2610_07162.pathInner_le_mul_pathDualNorm`,
  `Papers.arxiv_2610_07162.measurable_pathDualMaximizer`,
  `Papers.arxiv_2610_07162.norm_pathDualMaximizer`,
  `Papers.arxiv_2610_07162.pathInner_pathDualMaximizer`,
  `Papers.arxiv_2610_07162.isGreatest_pathInner_closedBall`,
  `Papers.arxiv_2610_07162.sSup_pathInner_unitBall_eq_pathDualNorm`,
  `Papers.arxiv_2610_07162.pathPairingCLM`, `Papers.arxiv_2610_07162.norm_pathPairingCLM`,
  `Papers.arxiv_2610_07162.weighted_path_dual_geometry`
* `Papers.arxiv_2610_07162.fderiv_eq_pathInner_pathGrad`,
  `Papers.arxiv_2610_07162.isLittleO_sub_pathInner_pathGrad`
* `Papers.arxiv_2610_07162.IsPathSpace.measurableSet`,
  `Papers.arxiv_2610_07162.IsPathSpace.ediam_lt_top`,
  `Papers.arxiv_2610_07162.isPathSpace_of_isCompact`,
  `Papers.arxiv_2610_07162.isProbOn_prod_of_isCoupling`,
  `Papers.arxiv_2610_07162.isProbOn_finiteProbMeasure`,
  `Papers.arxiv_2610_07162.wassersteinEDist_top_le_iff_exists_isCoupling_ae_dist_le`,
  `Papers.arxiv_2610_07162.weighted_coupling_bound_ennreal`,
  `Papers.arxiv_2610_07162.weighted_coupling_bound`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  equations `\label{eq:kappa-lambda-metric}`; assumptions
  `\label{ass:path-space}`;
  propositions `\label{prop:dual-geometry-main}`; and remarks
  in `\label{subsec:drift-aware-dro}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_07162

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Conjugate Exponent Identities -/

section ConjugateExp

variable {p : ℝ}

/-- For $p > 1$, $(p, q)$ with $q = p / (p - 1)$ is a Hölder conjugate pair. -/
theorem holderConjugate_conjugateExp (hp : 1 < p) : p.HolderConjugate (conjugateExp p) := by
  rw [conjugateExp_def]; exact Real.HolderConjugate.conjExponent hp

/-- For $p > 1$, the conjugate exponent $q = p / (p - 1)$ strictly exceeds $1$. -/
theorem conjugateExp_gt_one (hp : 1 < p) : 1 < conjugateExp p :=
  (holderConjugate_conjugateExp hp).symm.lt

/-- Reciprocal identity $1/p + 1/q = 1$ for $q = \mathrm{conjugateExp}(p)$ when $p > 1$. -/
theorem inv_add_inv_conjugateExp (hp : 1 < p) : 1 / p + 1 / conjugateExp p = 1 := by
  simpa [one_div] using (holderConjugate_conjugateExp hp).inv_add_inv_eq_one

/-- Scaling identity $(q - 1) p = q$ for $q = \mathrm{conjugateExp}(p)$ when $p > 1$. -/
theorem sub_one_mul_eq_conjugateExp (hp : 1 < p) :
    (conjugateExp p - 1) * p = conjugateExp p :=
  (holderConjugate_conjugateExp hp).symm.sub_one_mul_conj

/-- Additive cancellation $(1 - q) + q = 1$ for $q = \mathrm{conjugateExp}(p)$. -/
theorem one_sub_conjugateExp_add_conjugateExp (p : ℝ) :
    (1 - conjugateExp p) + conjugateExp p = 1 :=
  sub_add_cancel 1 (conjugateExp p)

end ConjugateExp

/-! ### 2. Primal Norm, Dual Norm, Explicit Maximizer, and Gradient Representation -/

section PrimalNorm

variable {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

/-- Each weighted coordinate displacement $\kappa_t |x_t|$ is bounded by `compSupNorm κ x`. -/
theorem mul_abs_le_compSupNorm (κ : Fin (T + 1) → ℝ) (x : Fin (T + 1) → ℝ) (t : Fin (T + 1)) :
    κ t * |x t| ≤ compSupNorm κ x := by
  rw [compSupNorm_def]; exact Finset.le_sup' (fun s ↦ κ s * |x s|) (Finset.mem_univ t)

/-- Nonnegativity of `compSupNorm κ x` under positive time weights $\kappa_t > 0$. -/
theorem compSupNorm_nonneg (hκ : ∀ t, 0 < κ t) (x : Fin (T + 1) → ℝ) : 0 ≤ compSupNorm κ x :=
  (mul_nonneg (hκ 0).le (abs_nonneg (x 0))).trans (mul_abs_le_compSupNorm κ x 0)

/-- Definiteness of `compSupNorm κ` under positive time weights $\kappa_t > 0$. -/
theorem compSupNorm_eq_zero_iff (hκ : ∀ t, 0 < κ t) (x : Fin (T + 1) → ℝ) :
    compSupNorm κ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ funext fun t ↦ ?_, fun h ↦ by subst h; simp [compSupNorm_def]⟩
  have habs : |x t| ≤ 0 := nonpos_of_mul_nonpos_right (h0 ▸ mul_abs_le_compSupNorm κ x t) (hκ t)
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

/-- Absolute homogeneity of `compSupNorm κ`. -/
theorem compSupNorm_smul (κ : Fin (T + 1) → ℝ) (c : ℝ) (x : Fin (T + 1) → ℝ) :
    compSupNorm κ (c • x) = |c| * compSupNorm κ x := by
  refine le_antisymm ?_ ?_
  · rw [compSupNorm_def]; refine Finset.sup'_le _ _ fun t _ ↦ ?_
    exact (by rw [abs_mul]; ring : κ t * |c * x t| = |c| * (κ t * |x t|)).trans_le
      (mul_le_mul_of_nonneg_left (mul_abs_le_compSupNorm κ x t) (abs_nonneg c))
  · obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ κ s * |x s|)
    rw [← compSupNorm_def] at ht
    exact (by rw [ht, Pi.smul_apply, smul_eq_mul, abs_mul]; ring :
      |c| * compSupNorm κ x = κ t * |(c • x) t|).trans_le (mul_abs_le_compSupNorm κ (c • x) t)

/-- Subadditivity of `compSupNorm κ` under positive time weights $\kappa_t > 0$. -/
theorem compSupNorm_add_le (hκ : ∀ t, 0 < κ t) (x y : Fin (T + 1) → ℝ) :
    compSupNorm κ (x + y) ≤ compSupNorm κ x + compSupNorm κ y := by
  rw [compSupNorm_def]; refine Finset.sup'_le _ _ fun t _ ↦ ?_
  exact ((mul_le_mul_of_nonneg_left (abs_add_le (x t) (y t)) (hκ t).le).trans_eq
    (mul_add _ _ _)).trans
    (add_le_add (mul_abs_le_compSupNorm κ x t) (mul_abs_le_compSupNorm κ y t))

/-- Nonnegativity of the anisotropic mixed $\ell_p(\ell_\infty)$ norm `pathNorm κ lam p`. -/
theorem pathNorm_nonneg (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) (p : ℝ)
    (Δ : Fin d → Fin (T + 1) → ℝ) : 0 ≤ pathNorm κ lam p Δ := by
  rw [pathNorm_def]; exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (mul_nonneg (hlam i).le (compSupNorm_nonneg hκ (Δ i))) p) (1 / p)

/-- Definiteness of `pathNorm κ lam p` when $p \ge 1$ and $\kappa_t, \lambda_i > 0$. -/
theorem pathNorm_eq_zero_iff (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (Δ : Fin d → Fin (T + 1) → ℝ) : pathNorm κ lam p Δ = 0 ↔ Δ = 0 := by
  rw [← coe_ofRaw (κ := κ) (lam := lam) (p := p) Δ, ← norm_eq_pathNorm hp hκ hlam, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WeightedTrajectory.toRaw h, fun h ↦ WeightedTrajectory.ext h⟩

/-- Absolute homogeneity of `pathNorm κ lam p` when $p \ge 1$ and $\kappa_t, \lambda_i > 0$. -/
theorem pathNorm_smul (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) (c : ℝ)
    (Δ : Fin d → Fin (T + 1) → ℝ) : pathNorm κ lam p (c • Δ) = |c| * pathNorm κ lam p Δ := by
  have h1 := norm_eq_pathNorm hp hκ hlam (c • WeightedTrajectory.ofRaw Δ)
  have h2 := norm_eq_pathNorm hp hκ hlam (WeightedTrajectory.ofRaw Δ)
  rw [toRaw_smul, coe_ofRaw] at h1; rw [coe_ofRaw] at h2
  rw [← h1, norm_smul, Real.norm_eq_abs, h2]

/-- Triangle inequality for `pathNorm κ lam p` when $p \ge 1$ and $\kappa_t, \lambda_i > 0$. -/
theorem pathNorm_add_le (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (Δ₁ Δ₂ : Fin d → Fin (T + 1) → ℝ) :
    pathNorm κ lam p (Δ₁ + Δ₂) ≤ pathNorm κ lam p Δ₁ + pathNorm κ lam p Δ₂ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let u : Fin d → ℝ := fun i ↦ lam i * compSupNorm κ (Δ₁ i)
  let v : Fin d → ℝ := fun i ↦ lam i * compSupNorm κ (Δ₂ i)
  have hu : ∀ i, 0 ≤ u i := fun i ↦ mul_nonneg (hlam i).le (compSupNorm_nonneg hκ (Δ₁ i))
  have hv : ∀ i, 0 ≤ v i := fun i ↦ mul_nonneg (hlam i).le (compSupNorm_nonneg hκ (Δ₂ i))
  have hsum_le : ∑ i : Fin d, (lam i * compSupNorm κ ((Δ₁ + Δ₂) i)) ^ p ≤
      ∑ i : Fin d, |u i + v i| ^ p := Finset.sum_le_sum fun i _ ↦ by
    rw [abs_of_nonneg (add_nonneg (hu i) (hv i))]
    exact Real.rpow_le_rpow (mul_nonneg (hlam i).le (compSupNorm_nonneg hκ _))
      (by simpa [u, v, mul_add] using
        mul_le_mul_of_nonneg_left (compSupNorm_add_le hκ (Δ₁ i) (Δ₂ i)) (hlam i).le) hp0
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (mul_nonneg (hlam i).le (compSupNorm_nonneg hκ _)) p) hsum_le
      (one_div_nonneg.mpr hp0)).trans ((Real.Lp_add_le Finset.univ u v hp).trans_eq ?_)
  simp_rw [abs_of_nonneg (hu _), abs_of_nonneg (hv _)]; rw [← pathNorm_def, ← pathNorm_def]

end PrimalNorm

section DualGeometry

variable {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

private lemma mul_sign_eq_abs (x : ℝ) : x * Real.sign x = |x| := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma abs_sign_eq_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private lemma measurable_real_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma pathDualMaximizer_eq (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) :
    pathDualMaximizer κ lam p G =
      (let _ := Classical.decEq (WeightedTrajectory κ lam p)
       if G = 0 then 0
       else WeightedTrajectory.ofRaw fun i t ↦
         (((∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)) ^ (conjugateExp p - 1) /
             (pathDualNorm κ lam p G) ^ (conjugateExp p - 1)) / (lam i * κ t)) *
           Real.sign (G.toRaw i t)) := rfl

@[simp, grind =]
theorem pathInner_zero_right (G : WeightedTrajectory κ lam p) : pathInner G 0 = 0 := by
  simp [pathInner_def]

/-- Additivity of `pathInner` in its second argument. -/
theorem pathInner_add_right (G Δ₁ Δ₂ : WeightedTrajectory κ lam p) :
    pathInner G (Δ₁ + Δ₂) = pathInner G Δ₁ + pathInner G Δ₂ := by
  simp only [pathInner_def, toRaw_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pathInner` in its second argument. -/
theorem pathInner_smul_right (G : WeightedTrajectory κ lam p) (c : ℝ)
    (Δ : WeightedTrajectory κ lam p) : pathInner G (c • Δ) = c * pathInner G Δ := by
  simp only [pathInner_def, toRaw_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- Negation in the second argument of `pathInner`. -/
theorem pathInner_neg_right (G Δ : WeightedTrajectory κ lam p) :
    pathInner G (-Δ) = -pathInner G Δ := by simpa using pathInner_smul_right G (-1) Δ

/-- Nonnegativity of `pathDualNorm κ lam p G` under positive weights $\kappa_t, \lambda_i > 0$. -/
theorem pathDualNorm_nonneg (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) (p : ℝ)
    (G : WeightedTrajectory κ lam p) : 0 ≤ pathDualNorm κ lam p G := by
  rw [pathDualNorm_def]
  refine Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg ?_ _) _
  exact Finset.sum_nonneg fun t _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ t)).le

/-- For $p > 1$, the dual norm of the zero trajectory vanishes. -/
theorem pathDualNorm_zero (hp : 1 < p) (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) :
    pathDualNorm κ lam p (0 : WeightedTrajectory κ lam p) = 0 := by
  have hq : conjugateExp p ≠ 0 := (zero_lt_one.trans (conjugateExp_gt_one hp)).ne'
  rw [pathDualNorm_def]; simp [Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]

/-- Under positive weights $\kappa_t, \lambda_i > 0$, any nonzero $G$ has positive dual norm. -/
theorem pathDualNorm_pos_of_ne_zero (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {G : WeightedTrajectory κ lam p} (hG : G ≠ 0) : 0 < pathDualNorm κ lam p G := by
  obtain ⟨i₀, t₀, hGt₀⟩ : ∃ (i : Fin d) (t : Fin (T + 1)), G.toRaw i t ≠ 0 := by
    by_contra! h; exact hG (WeightedTrajectory.ext (funext fun i ↦ funext fun t ↦ h i t))
  have ha_nonneg : ∀ i : Fin d, 0 ≤ ∑ t : Fin (T + 1), |G.toRaw i t| / (lam i * κ t) := fun i ↦
    Finset.sum_nonneg fun t _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ t)).le
  have ha_pos : 0 < ∑ t : Fin (T + 1), |G.toRaw i₀ t| / (lam i₀ * κ t) :=
    lt_of_lt_of_le (div_pos (abs_pos.mpr hGt₀) (mul_pos (hlam i₀) (hκ t₀)))
      (Finset.single_le_sum (fun t _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i₀) (hκ t)).le)
        (Finset.mem_univ t₀))
  rw [pathDualNorm_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos ha_pos _)
    (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (ha_nonneg i) _) (Finset.mem_univ i₀))) _

/-- Definiteness of `pathDualNorm` for $p > 1$ and $\kappa_t, \lambda_i > 0$. -/
theorem pathDualNorm_eq_zero_iff (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (G : WeightedTrajectory κ lam p) : pathDualNorm κ lam p G = 0 ↔ G = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (pathDualNorm_pos_of_ne_zero hκ hlam hne).ne' h0,
   fun h ↦ h ▸ pathDualNorm_zero hp κ lam⟩

/-- **Anisotropic Hölder inequality (`pathInner_le_mul_pathDualNorm`).** For $p > 1$ and positive
weights $\kappa_t, \lambda_i > 0$, $\langle G, \Delta \rangle \le \|\Delta\| \cdot \|G\|^\ast$. -/
theorem pathInner_le_mul_pathDualNorm (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (G Δ : WeightedTrajectory κ lam p) : pathInner G Δ ≤ ‖Δ‖ * pathDualNorm κ lam p G := by
  let u : Fin d → ℝ := fun i ↦ lam i * compSupNorm κ (Δ.toRaw i)
  let a : Fin d → ℝ := fun i ↦ ∑ t : Fin (T + 1), |G.toRaw i t| / (lam i * κ t)
  have hu : ∀ i, 0 ≤ u i := fun i ↦ mul_nonneg (hlam i).le (compSupNorm_nonneg hκ (Δ.toRaw i))
  have ha : ∀ i, 0 ≤ a i := fun i ↦
    Finset.sum_nonneg fun t _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ t)).le
  have hcomp : ∀ i : Fin d, ∑ t : Fin (T + 1), G.toRaw i t * Δ.toRaw i t ≤ u i * a i := fun i ↦ by
    refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, mul_comm])
    have hli : lam i ≠ 0 := (hlam i).ne'; have hkt : κ t ≠ 0 := (hκ t).ne'
    calc
      G.toRaw i t * Δ.toRaw i t ≤ |G.toRaw i t * Δ.toRaw i t| := le_abs_self _
      _ = (|G.toRaw i t| / (lam i * κ t)) * (lam i * (κ t * |Δ.toRaw i t|)) := by
            rw [abs_mul]; field_simp [hli, hkt]
      _ ≤ (|G.toRaw i t| / (lam i * κ t)) * u i :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_abs_le_compSupNorm κ (Δ.toRaw i) t) (hlam i).le)
              (div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ t)).le)
  refine (Finset.sum_le_sum fun i _ ↦ hcomp i).trans
    ((Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (holderConjugate_conjugateExp hp)
      (fun i _ ↦ hu i) (fun i _ ↦ ha i)).trans_eq ?_)
  rw [norm_eq_pathNorm hp.le hκ hlam, pathNorm_def, pathDualNorm_def]

/-- Absolute pairing bound $|\langle G, \Delta \rangle| \le \|\Delta\| \cdot \|G\|^\ast$. -/
theorem abs_pathInner_le_mul_pathDualNorm (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (G Δ : WeightedTrajectory κ lam p) : |pathInner G Δ| ≤ ‖Δ‖ * pathDualNorm κ lam p G := by
  refine abs_le.mpr ⟨?_, pathInner_le_mul_pathDualNorm hp hκ hlam G Δ⟩
  have hneg := pathInner_le_mul_pathDualNorm hp hκ hlam G (-Δ)
  rw [pathInner_neg_right, norm_neg] at hneg; linarith

/-- Explicit coordinate formula for `pathDualMaximizer` away from $G = 0$. -/
theorem pathDualMaximizer_of_ne_zero {G : WeightedTrajectory κ lam p} (hG : G ≠ 0)
    (i : Fin d) (t : Fin (T + 1)) :
    (pathDualMaximizer κ lam p G).toRaw i t =
      (((∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)) ^ (conjugateExp p - 1) /
          (pathDualNorm κ lam p G) ^ (conjugateExp p - 1)) / (lam i * κ t)) *
        Real.sign (G.toRaw i t) := by
  classical
  simpa [hG] using congrArg (fun X ↦ X.toRaw i t) (pathDualMaximizer_eq κ lam p G)

/-- Borel measurability of the explicit dual maximizer map `pathDualMaximizer κ lam p`. -/
theorem measurable_pathDualMaximizer (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ) :
    Measurable (pathDualMaximizer κ lam p) := by
  classical
  let e := toRawLinearEquiv (κ := κ) (lam := lam) (p := p)
  have htoRaw : Continuous (WeightedTrajectory.toRaw (κ := κ) (lam := lam) (p := p)) :=
    e.toLinearMap.continuous_of_finiteDimensional
  have hofRaw : Continuous (WeightedTrajectory.ofRaw (κ := κ) (lam := lam) (p := p)) :=
    e.symm.toLinearMap.continuous_of_finiteDimensional
  have hcoord : ∀ (i : Fin d) (t : Fin (T + 1)),
      Measurable (fun G : WeightedTrajectory κ lam p ↦ G.toRaw i t) := fun i t ↦
    ((continuous_apply t).comp ((continuous_apply i).comp htoRaw)).measurable
  have ha : ∀ i : Fin d, Measurable (fun G : WeightedTrajectory κ lam p ↦
      ∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)) := fun i ↦
    Finset.measurable_sum Finset.univ fun s _ ↦
      (continuous_abs.measurable.comp (hcoord i s)).div measurable_const
  have hA : Measurable (pathDualNorm κ lam p) := by
    rw [funext (pathDualNorm_def κ lam p)]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (ha i).pow_const _).pow_const _
  let rawMax : WeightedTrajectory κ lam p → WeightedTrajectory κ lam p := fun G ↦
    WeightedTrajectory.ofRaw (κ := κ) (lam := lam) (p := p) fun i t ↦
      (((∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)) ^ (conjugateExp p - 1) /
          (pathDualNorm κ lam p G) ^ (conjugateExp p - 1)) / (lam i * κ t)) *
        Real.sign (G.toRaw i t)
  have hbranch : Measurable rawMax := hofRaw.measurable.comp (.of_eval fun i ↦ .of_eval fun t ↦
    ((((ha i).pow_const _).div (hA.pow_const _)).div measurable_const).mul
      (measurable_real_sign.comp (hcoord i t)))
  have heq : pathDualMaximizer κ lam p = fun G ↦ if G = 0 then 0 else rawMax G := by
    ext G i t; by_cases hG : G = 0
    · subst hG; simp [pathDualMaximizer_zero]
    · simp [rawMax, pathDualMaximizer_of_ne_zero hG, hG]
  rw [heq]; exact Measurable.ite (measurableSet_singleton 0) measurable_const hbranch

private lemma sum_rpow_eq_pathDualNorm_rpow (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (G : WeightedTrajectory κ lam p) :
    (∑ i : Fin d, (∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)) ^ conjugateExp p) =
      (pathDualNorm κ lam p G) ^ conjugateExp p := by
  have hq_pos : 0 < conjugateExp p := zero_lt_one.trans (conjugateExp_gt_one hp)
  have hsum : 0 ≤ ∑ i : Fin d,
      (∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)) ^ conjugateExp p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun s _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ s)).le) _
  rw [pathDualNorm_def, ← Real.rpow_mul hsum, one_div_mul_cancel hq_pos.ne', Real.rpow_one]

/-- For $p > 1$, $\kappa_t, \lambda_i > 0$, and $G \ne 0$, the explicit maximizer $h(G)$ has unit
`pathNorm`. -/
theorem pathNorm_pathDualMaximizer (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {G : WeightedTrajectory κ lam p} (hG : G ≠ 0) :
    pathNorm κ lam p (pathDualMaximizer κ lam p G).toRaw = 1 := by
  let q := conjugateExp p
  have hq1 : 0 < q - 1 := sub_pos.mpr (conjugateExp_gt_one hp)
  let A := pathDualNorm κ lam p G
  have hA_pos : 0 < A := pathDualNorm_pos_of_ne_zero hκ hlam hG
  let a : Fin d → ℝ := fun i ↦ ∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦
    Finset.sum_nonneg fun s _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ s)).le
  let r : Fin d → ℝ := fun i ↦ a i ^ (q - 1) / A ^ (q - 1)
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦
    div_nonneg (Real.rpow_nonneg (ha_nonneg i) _) (Real.rpow_pos_of_pos hA_pos _).le
  have hcomp : ∀ i : Fin d,
      lam i * compSupNorm κ ((pathDualMaximizer κ lam p G).toRaw i) = r i := fun i ↦ by
    have hpt : ∀ t : Fin (T + 1), κ t * |(pathDualMaximizer κ lam p G).toRaw i t| =
        (r i / lam i) * |Real.sign (G.toRaw i t)| := fun t ↦ by
      rw [pathDualMaximizer_of_ne_zero hG i t, abs_mul,
        abs_of_nonneg (div_nonneg (hr_nonneg i) (mul_pos (hlam i) (hκ t)).le)]
      have hkt : κ t ≠ 0 := (hκ t).ne'; have hli : lam i ≠ 0 := (hlam i).ne'
      field_simp [hkt, hli]
    refine le_antisymm ?_ ?_
    · have hsup : compSupNorm κ ((pathDualMaximizer κ lam p G).toRaw i) ≤ r i / lam i := by
        rw [compSupNorm_def]; refine Finset.sup'_le _ _ fun t _ ↦ ?_
        rw [hpt t]
        exact mul_le_of_le_one_right (div_nonneg (hr_nonneg i) (hlam i).le) (abs_sign_le_one _)
      exact (mul_le_mul_of_nonneg_left hsup (hlam i).le).trans_eq (mul_div_cancel₀ _ (hlam i).ne')
    · by_cases hai : a i = 0
      · simp [r, hai, Real.zero_rpow hq1.ne', mul_nonneg (hlam i).le (compSupNorm_nonneg hκ _)]
      · obtain ⟨t₀, hGt₀⟩ : ∃ t₀ : Fin (T + 1), G.toRaw i t₀ ≠ 0 := by
          by_contra! hall; exact hai (by simp [a, hall])
        have hle_sup := mul_abs_le_compSupNorm κ ((pathDualMaximizer κ lam p G).toRaw i) t₀
        rw [hpt t₀, abs_sign_eq_one_of_ne_zero hGt₀, mul_one] at hle_sup
        exact (mul_div_cancel₀ (r i) (hlam i).ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hle_sup (hlam i).le)
  have hsum_r : ∑ i : Fin d, r i ^ p = 1 := by
    have hterm : ∀ i : Fin d, r i ^ p = a i ^ q / A ^ q := fun i ↦ by
      rw [Real.div_rpow (Real.rpow_nonneg (ha_nonneg i) _) (Real.rpow_nonneg hA_pos.le _) p,
        ← Real.rpow_mul (ha_nonneg i), ← Real.rpow_mul hA_pos.le, sub_one_mul_eq_conjugateExp hp]
    simp_rw [hterm, ← Finset.sum_div]; rw [sum_rpow_eq_pathDualNorm_rpow hp hκ hlam G]
    exact div_self (Real.rpow_pos_of_pos hA_pos q).ne'
  rw [pathNorm_def]; simp_rw [hcomp]; rw [hsum_r, Real.one_rpow]

/-- For $p > 1$, $\kappa_t, \lambda_i > 0$, and $G \ne 0$, `pathDualMaximizer κ lam p G` has unit
norm in `WeightedTrajectory κ lam p`. -/
theorem norm_pathDualMaximizer (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {G : WeightedTrajectory κ lam p} (hG : G ≠ 0) : ‖pathDualMaximizer κ lam p G‖ = 1 := by
  rw [norm_eq_pathNorm hp.le hκ hlam]; exact pathNorm_pathDualMaximizer hp hκ hlam hG

/-- For $p > 1$, $\kappa_t, \lambda_i > 0$, and every $G$, `pathDualMaximizer κ lam p G` attains
$\langle G, h(G) \rangle = \|G\|_{\kappa,\lambda,p}^\ast$. -/
theorem pathInner_pathDualMaximizer (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (G : WeightedTrajectory κ lam p) :
    pathInner G (pathDualMaximizer κ lam p G) = pathDualNorm κ lam p G := by
  by_cases hG : G = 0
  · subst hG; rw [pathDualMaximizer_zero, pathInner_zero_right, pathDualNorm_zero hp]
  · let q := conjugateExp p
    have hq_pos : 0 < q := zero_lt_one.trans (conjugateExp_gt_one hp)
    let A := pathDualNorm κ lam p G
    have hA_pos : 0 < A := pathDualNorm_pos_of_ne_zero hκ hlam hG
    let a : Fin d → ℝ := fun i ↦ ∑ s : Fin (T + 1), |G.toRaw i s| / (lam i * κ s)
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦
      Finset.sum_nonneg fun s _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ s)).le
    let r : Fin d → ℝ := fun i ↦ a i ^ (q - 1) / A ^ (q - 1)
    have hrow : ∀ i : Fin d,
        ∑ t : Fin (T + 1), G.toRaw i t * (pathDualMaximizer κ lam p G).toRaw i t =
          a i ^ q / A ^ (q - 1) := fun i ↦ by
      have hpt : ∀ t : Fin (T + 1), G.toRaw i t * (pathDualMaximizer κ lam p G).toRaw i t =
          r i * (|G.toRaw i t| / (lam i * κ t)) := fun t ↦ by
        rw [pathDualMaximizer_of_ne_zero hG i t]
        have hc : G.toRaw i t * ((r i / (lam i * κ t)) * Real.sign (G.toRaw i t)) =
            (r i / (lam i * κ t)) * (G.toRaw i t * Real.sign (G.toRaw i t)) := by ring
        rw [hc, mul_sign_eq_abs]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      change (a i ^ (q - 1) / A ^ (q - 1)) * a i = a i ^ q / A ^ (q - 1)
      rw [div_mul_eq_mul_div]; congr 1
      rcases eq_or_lt_of_le (ha_nonneg i) with hai | hai
      · rw [← hai, mul_zero, Real.zero_rpow hq_pos.ne']
      · rw [← Real.rpow_add_one hai.ne', sub_add_cancel]
    rw [pathInner_def]; simp_rw [hrow, ← Finset.sum_div]
    rw [sum_rpow_eq_pathDualNorm_rpow hp hκ hlam G, ← Real.rpow_sub hA_pos q (q - 1)]
    ring_nf; exact Real.rpow_one A

/-- `pathDualNorm κ lam p G` is the greatest value of $\langle G, \Delta \rangle$ on the closed unit
ball of `WeightedTrajectory κ lam p`. -/
theorem isGreatest_pathInner_closedBall (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (G : WeightedTrajectory κ lam p) :
    IsGreatest ((fun Δ : WeightedTrajectory κ lam p ↦ pathInner G Δ) '' Metric.closedBall 0 1)
      (pathDualNorm κ lam p G) := by
  refine ⟨⟨pathDualMaximizer κ lam p G, ?_, pathInner_pathDualMaximizer hp hκ hlam G⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hG : G = 0
    · subst hG; simp [pathDualMaximizer_zero]
    · exact (norm_pathDualMaximizer hp hκ hlam hG).le
  · rintro _ ⟨Δ, hΔ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hΔ
    exact (pathInner_le_mul_pathDualNorm hp hκ hlam G Δ).trans
      ((mul_le_mul_of_nonneg_right hΔ (pathDualNorm_nonneg hκ hlam p G)).trans_eq (one_mul _))

/-- Supremum characterization $\sup_{\|\Delta\| \le 1} \langle G, \Delta \rangle =
\|G\|_{\kappa,\lambda,p}^\ast$ for $p > 1$ and $\kappa_t, \lambda_i > 0$. -/
theorem sSup_pathInner_unitBall_eq_pathDualNorm (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (G : WeightedTrajectory κ lam p) :
    sSup ((fun Δ : WeightedTrajectory κ lam p ↦ pathInner G Δ) '' {Δ | ‖Δ‖ ≤ 1}) =
      pathDualNorm κ lam p G := by
  have hball : ({Δ : WeightedTrajectory κ lam p | ‖Δ‖ ≤ 1} : Set _) = Metric.closedBall 0 1 := by
    ext Δ; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hball]; exact (isGreatest_pathInner_closedBall hp hκ hlam G).csSup_eq

/-- Continuous linear functional $\Delta \mapsto \langle G, \Delta \rangle$ in the strong dual of
`WeightedTrajectory κ lam p`. -/
def pathPairingCLM (G : WeightedTrajectory κ lam p) : StrongDual ℝ (WeightedTrajectory κ lam p) :=
  LinearMap.toContinuousLinearMap
    { toFun := pathInner G, map_add' := pathInner_add_right G,
      map_smul' := fun c Δ ↦ by simp [pathInner_smul_right] }

@[simp, grind =]
theorem pathPairingCLM_apply (G Δ : WeightedTrajectory κ lam p) :
    pathPairingCLM G Δ = pathInner G Δ := rfl

/-- The operator norm of `pathPairingCLM G` equals `pathDualNorm κ lam p G` for $p > 1$ and
$\kappa_t, \lambda_i > 0$. -/
theorem norm_pathPairingCLM (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (G : WeightedTrajectory κ lam p) : ‖pathPairingCLM G‖ = pathDualNorm κ lam p G := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (pathDualNorm_nonneg hκ hlam p G) fun Δ ↦ ?_
    rw [pathPairingCLM_apply, Real.norm_eq_abs, mul_comm]
    exact abs_pathInner_le_mul_pathDualNorm hp hκ hlam G Δ
  · by_cases hG : G = 0
    · subst hG; rw [pathDualNorm_zero hp]; exact norm_nonneg _
    · calc
        pathDualNorm κ lam p G = ‖pathPairingCLM G (pathDualMaximizer κ lam p G)‖ := by
          rw [pathPairingCLM_apply, pathInner_pathDualMaximizer hp hκ hlam G, Real.norm_eq_abs,
            abs_of_nonneg (pathDualNorm_nonneg hκ hlam p G)]
        _ ≤ ‖pathPairingCLM G‖ * ‖pathDualMaximizer κ lam p G‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖pathPairingCLM G‖ := by rw [norm_pathDualMaximizer hp hκ hlam hG, mul_one]

/-- **Dual geometry of the weighted path metric.** For $p \in (1, \infty)$ and $\kappa_t, \lambda_i
> 0$, `WeightedTrajectory κ lam p` has norm `pathNorm` inducing `pathDist`, dual norm `pathDualNorm`
under `pathInner`, and Borel measurable unit-norm maximizer `pathDualMaximizer`. -/
theorem weighted_path_dual_geometry (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) :
    (∀ Δ : WeightedTrajectory κ lam p, ‖Δ‖ = pathNorm κ lam p Δ.toRaw) ∧
      (∀ X Y : WeightedTrajectory κ lam p, dist X Y = pathDist κ lam p X.toRaw Y.toRaw) ∧
      (∀ G : WeightedTrajectory κ lam p,
        ‖pathPairingCLM G‖ = pathDualNorm κ lam p G ∧
          sSup ((fun Δ : WeightedTrajectory κ lam p ↦ pathInner G Δ) '' {Δ | ‖Δ‖ ≤ 1}) =
            pathDualNorm κ lam p G) ∧
      (Measurable (pathDualMaximizer κ lam p) ∧ pathDualMaximizer κ lam p 0 = 0 ∧
        ∀ G : WeightedTrajectory κ lam p, G ≠ 0 →
          ‖pathDualMaximizer κ lam p G‖ = 1 ∧
            pathInner G (pathDualMaximizer κ lam p G) = pathDualNorm κ lam p G) :=
  ⟨norm_eq_pathNorm hp.le hκ hlam, dist_eq_pathDist hp.le hκ hlam,
   fun G ↦ ⟨norm_pathPairingCLM hp hκ hlam G, sSup_pathInner_unitBall_eq_pathDualNorm hp hκ hlam G⟩,
   measurable_pathDualMaximizer κ lam p, pathDualMaximizer_zero κ lam p,
   fun G hG ↦ ⟨norm_pathDualMaximizer hp hκ hlam hG, pathInner_pathDualMaximizer hp hκ hlam G⟩⟩

end DualGeometry

section GradientRepresentation

variable {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

@[simp, grind =]
theorem basisTrajectory_toRaw (i i' : Fin d) (t t' : Fin (T + 1)) :
    (basisTrajectory (κ := κ) (lam := lam) (p := p) i t).toRaw i' t' =
      if i' = i ∧ t' = t then 1 else 0 := rfl

/-- Coordinate basis expansion $\Delta = \sum_{i,t} \Delta_t^i e_{i,t}$ in
`WeightedTrajectory κ lam p`. -/
theorem eq_sum_basisTrajectory (Δ : WeightedTrajectory κ lam p) :
    Δ = ∑ i : Fin d, ∑ t : Fin (T + 1), Δ.toRaw i t • basisTrajectory i t := by
  ext i' t'
  let φ := (toRawLinearEquiv (κ := κ) (lam := lam) (p := p)).toLinearMap
  change Δ.toRaw i' t' = φ (∑ i : Fin d, ∑ t : Fin (T + 1), Δ.toRaw i t • basisTrajectory i t) i' t'
  simp only [φ, map_sum, map_smul, LinearEquiv.coe_coe, toRawLinearEquiv_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, basisTrajectory_toRaw, mul_ite, mul_one, mul_zero, ite_and]
  simp

/-- When $f$ is Fréchet differentiable at $X$, `fderiv ℝ f X` is represented under `pathInner` by
the Euclidean coordinate gradient `pathGrad f X`. -/
theorem fderiv_eq_pathInner_pathGrad {f : WeightedTrajectory κ lam p → ℝ}
    {X : WeightedTrajectory κ lam p} (hf : DifferentiableAt ℝ f X)
    (Δ : WeightedTrajectory κ lam p) : fderiv ℝ f X Δ = pathInner (pathGrad f X) Δ := by
  have _ := hf; conv_lhs => rw [eq_sum_basisTrajectory Δ]
  simp only [map_sum, map_smul, smul_eq_mul, pathInner_def, pathGrad_def, mul_comm]

/-- Equality of continuous linear functionals `fderiv ℝ f X = pathPairingCLM (pathGrad f X)`. -/
theorem fderiv_eq_pathPairingCLM_pathGrad {f : WeightedTrajectory κ lam p → ℝ}
    {X : WeightedTrajectory κ lam p} (hf : DifferentiableAt ℝ f X) :
    fderiv ℝ f X = pathPairingCLM (pathGrad f X) := by
  ext Δ; exact fderiv_eq_pathInner_pathGrad hf Δ

/-- `HasFDerivAt` representation via `pathPairingCLM (pathGrad f X)`. -/
theorem hasFDerivAt_pathPairingCLM_pathGrad {f : WeightedTrajectory κ lam p → ℝ}
    {X : WeightedTrajectory κ lam p} (hf : DifferentiableAt ℝ f X) :
    HasFDerivAt f (pathPairingCLM (pathGrad f X)) X := by
  rw [← fderiv_eq_pathPairingCLM_pathGrad hf]; exact hf.hasFDerivAt

/-- First-order Taylor expansion $f(X + \Delta) - f(X) - \langle \nabla_X f(X), \Delta \rangle =
o(\|\Delta\|)$ as $\Delta \to 0$ on `WeightedTrajectory κ lam p`. -/
theorem isLittleO_sub_pathInner_pathGrad {f : WeightedTrajectory κ lam p → ℝ}
    {X : WeightedTrajectory κ lam p} (hf : DifferentiableAt ℝ f X) :
    (fun Δ : WeightedTrajectory κ lam p ↦
      f (X + Δ) - f X - pathInner (pathGrad f X) Δ) =o[𝓝 0] (fun Δ ↦ ‖Δ‖) := by
  have htend : Tendsto (fun Δ : WeightedTrajectory κ lam p ↦ X + Δ) (𝓝 0) (𝓝 X) := by
    simpa using (tendsto_const_nhds (x := X)).add
      (tendsto_id (x := 𝓝 (0 : WeightedTrajectory κ lam p)))
  simpa [Function.comp_def, add_sub_cancel_left, pathPairingCLM_apply] using
    ((hasFDerivAt_pathPairingCLM_pathGrad hf).isLittleO.comp_tendsto htend).norm_right

end GradientRepresentation

/-! ### 3. Path Spaces, Couplings, $W_\infty$ Couplings, and Weighted Empirical Couplings -/

section PathSpaceAndCouplings

section GeneralCouplings

/-- Any measure satisfying `IsProbOn Ξ μ` is concentrated almost everywhere on $\Xi$. -/
theorem IsProbOn.ae_mem {E : Type*} [MeasurableSpace E] {Ξ : Set E} {μ : Measure E}
    (hμ : IsProbOn Ξ μ) : ∀ᵐ x ∂μ, x ∈ Ξ := mem_ae_iff.mpr hμ.2

/-- **Coupling support invariance (`isProbOn_prod_of_isCoupling`).** Any coupling $\pi$ of
$\mu \in \mathcal{P}(\Xi_1)$ and $\nu \in \mathcal{P}(\Xi_2)$ satisfies
$\pi \in \mathcal{P}(\Xi_1 \times \Xi_2)$, without requiring measurability of $\Xi_1$ or $\Xi_2$. -/
theorem isProbOn_prod_of_isCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Ξ₁ : Set X} {Ξ₂ : Set Y} {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    (hμ : IsProbOn Ξ₁ μ) (hν : IsProbOn Ξ₂ ν) (hπ : TauCeti.IsCoupling π μ ν) :
    IsProbOn (Ξ₁ ×ˢ Ξ₂) π := by
  have _ : IsProbabilityMeasure μ := hμ.1
  refine ⟨hπ.isProbabilityMeasure, nonpos_iff_eq_zero.mp ?_⟩
  let A : Set X := toMeasurable μ Ξ₁ᶜ; let B : Set Y := toMeasurable ν Ξ₂ᶜ
  have hsub : (Ξ₁ ×ˢ Ξ₂)ᶜ ⊆ (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B) := fun ⟨x, y⟩ hxy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hxy
    exact hxy.imp (fun hx ↦ ⟨subset_toMeasurable μ Ξ₁ᶜ hx, Set.mem_univ y⟩)
      (fun hy ↦ ⟨Set.mem_univ x, subset_toMeasurable ν Ξ₂ᶜ hy⟩)
  calc
    π (Ξ₁ ×ˢ Ξ₂)ᶜ ≤ π ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B)) := measure_mono hsub
    _ ≤ π (A ×ˢ Set.univ) + π (Set.univ ×ˢ B) := measure_union_le _ _
    _ = μ A + ν B := by
          rw [hπ.measure_prod_univ (measurableSet_toMeasurable μ Ξ₁ᶜ),
            hπ.measure_univ_prod (measurableSet_toMeasurable ν Ξ₂ᶜ)]
    _ = 0 := by rw [measure_toMeasurable, measure_toMeasurable, hμ.2, hν.2, add_zero]

/-- Weighted empirical measures `finiteProbMeasure X w` satisfy `IsProbOn Ξ` whenever
`IsWeightVec w` and every positive-weight atom $X_n$ ($w_n \ne 0$) belongs to $\Xi$. -/
theorem isProbOn_finiteProbMeasure_of_ne_zero {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] {Ξ : Set E} {X : ι → E} {w : ι → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, w n ≠ 0 → X n ∈ Ξ) :
    IsProbOn Ξ (MeasureTheory.finiteProbMeasure X w) := by
  refine ⟨MeasureTheory.isProbabilityMeasure_finiteProbMeasure X hw, ?_⟩
  rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  by_cases hwn : w n = 0
  · simp [hwn]
  · simp [hX n hwn]

/-- Weighted empirical measures `finiteProbMeasure X w` satisfy `IsProbOn Ξ` whenever
`IsWeightVec w` and all atoms $X_n$ belong to $\Xi$. -/
theorem isProbOn_finiteProbMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] {Ξ : Set E} {X : ι → E} {w : ι → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) :
    IsProbOn Ξ (MeasureTheory.finiteProbMeasure X w) :=
  isProbOn_finiteProbMeasure_of_ne_zero hw fun n _ ↦ hX n

/-- **Coupling characterization of $W_\infty$ bounds.** On a Polish Borel pseudometric space, for
probability measures $P, Q$ and $\varrho \ge 0$, $W_\infty(P, Q) \le \varrho$ holds if and only if
there exists a coupling $\pi \in \Pi(P, Q)$ with $d(z_1, z_2) \le \varrho$ $\pi$-a.e. -/
theorem wassersteinEDist_top_le_iff_exists_isCoupling_ae_dist_le
    {E : Type*} [PseudoMetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    TauCeti.wassersteinEDist ∞ P Q ≤ ENNReal.ofReal ϱ ↔
      ∃ π, TauCeti.IsCoupling π P Q ∧ ∀ᵐ z ∂π, dist z.1 z.2 ≤ ϱ := by
  rw [TauCeti.wassersteinEDist_top_le_iff P Q ⟨P.prod Q, TauCeti.isCoupling_prod P Q⟩]
  refine exists_congr fun π ↦ and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall ?_)
  intro z; rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hϱ]

end GeneralCouplings

section TrajectoryPathSpace

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

/-- Every admissible path space $\Xi$ (`IsPathSpace Ξ`) is a Borel measurable subset of
`WeightedTrajectory κ lam p`. -/
theorem IsPathSpace.measurableSet {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : IsPathSpace Ξ) :
    MeasurableSet Ξ := by
  let _ : PolishSpace ↥Ξ := hΞ.polish
  rw [← Subtype.range_coe (s := Ξ)]
  exact MeasureTheory.measurableSet_range_of_continuous_injective
    continuous_subtype_val Subtype.val_injective

/-- Every admissible path space $\Xi$ has finite extended metric diameter. -/
theorem IsPathSpace.ediam_lt_top {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : IsPathSpace Ξ) :
    Metric.ediam Ξ < ⊤ := hΞ.bounded.ediam_ne_top.lt_top

/-- Pairwise distances on an admissible path space $\Xi$ are bounded by `Metric.diam Ξ`. -/
theorem IsPathSpace.dist_le_diam {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : IsPathSpace Ξ)
    {x y : WeightedTrajectory κ lam p} (hx : x ∈ Ξ) (hy : y ∈ Ξ) : dist x y ≤ Metric.diam Ξ :=
  Metric.dist_le_diam_of_mem hΞ.bounded hx hy

/-- Every compact subset $\Xi \subseteq \mathrm{WeightedTrajectory}\,\kappa\,\lambda\,p$ satisfies
`IsPathSpace Ξ`. -/
theorem isPathSpace_of_isCompact {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : IsCompact Ξ) :
    IsPathSpace Ξ := ⟨hΞ.isClosed.polishSpace, hΞ.isBounded⟩

private lemma wassersteinEDist_finiteProbMeasure_rpow_le_ofReal (hp : 1 < p)
    {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (X XHat : Fin N → WeightedTrajectory κ lam p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure X w) (MeasureTheory.finiteProbMeasure XHat w) ^ p ≤
      ENNReal.ofReal (∑ n : Fin N, w n * dist (X n) (XHat n) ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le measurable_edist hp0
    ENNReal.ofReal_ne_top Finset.univ (a := fun n : Fin N ↦ ENNReal.ofReal (w n))
    (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (fun n : Fin N ↦ Measure.dirac (X n)) (fun n : Fin N ↦ Measure.dirac (XHat n))
  rw [ENNReal.toReal_ofReal hp_pos.le, ← MeasureTheory.finiteProbMeasure_def,
    ← MeasureTheory.finiteProbMeasure_def] at hmix
  refine hmix.trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun n _ ↦ mul_nonneg (hw.nonneg n) (Real.rpow_nonneg dist_nonneg p))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le, ← ENNReal.ofReal_mul (hw.nonneg n)]

/-- **Weighted empirical coupling bound in `ℝ≥0∞`.** Pairing empirical laws $\mu_w$ and
$\widehat\mu_w$ along identical sample indices bounds $W_p(\mu_w, \widehat\mu_w)^p$ by
$\sum_{n=1}^N w_n d_{\kappa,\lambda}(X_n, \widehat X_n)^p$. -/
theorem weighted_coupling_bound_ennreal (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (X XHat : Fin N → WeightedTrajectory κ lam p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure X w) (MeasureTheory.finiteProbMeasure XHat w) ^ p ≤
      ENNReal.ofReal (∑ n : Fin N, w n * pathDist κ lam p (X n).toRaw (XHat n).toRaw ^ p) := by
  simp_rw [← dist_eq_pathDist hp.le hκ hlam]
  exact wassersteinEDist_finiteProbMeasure_rpow_le_ofReal hp hw X XHat

/-- **Weighted empirical coupling bound (`.toReal` form).** For $p > 1$ and $w \in \Delta_N$,
$(W_p(\mu_w, \widehat\mu_w).\mathrm{toReal})^p \le
\sum_{n=1}^N w_n\,\mathrm{dist}(X_n, \widehat X_n)^p$. -/
theorem weighted_coupling_bound (hp : 1 < p) {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (X XHat : Fin N → WeightedTrajectory κ lam p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure X w)
        (MeasureTheory.finiteProbMeasure XHat w)).toReal ^ p ≤
      ∑ n : Fin N, w n * dist (X n) (XHat n) ^ p := by
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_finiteProbMeasure_rpow_le_ofReal hp hw X XHat)
  rw [← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hw.nonneg n) (Real.rpow_nonneg dist_nonneg p))] at hreal
  exact hreal

/-- Rooted `.toReal` corollary $W_p(\mu_w, \widehat\mu_w).\mathrm{toReal} \le
(\sum_{n=1}^N w_n\,\mathrm{dist}(X_n, \widehat X_n)^p)^{1/p}$ for $p > 1$ and $w \in \Delta_N$. -/
theorem weighted_coupling_bound_toReal (hp : 1 < p) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (X XHat : Fin N → WeightedTrajectory κ lam p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure X w)
        (MeasureTheory.finiteProbMeasure XHat w)).toReal ≤
      (∑ n : Fin N, w n * dist (X n) (XHat n) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let dW := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (MeasureTheory.finiteProbMeasure X w) (MeasureTheory.finiteProbMeasure XHat w)).toReal
  have hdW : dW = (dW ^ p) ^ (1 / p) := by
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  exact hdW.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p)
    (weighted_coupling_bound hp hw X XHat) (by positivity))

end TrajectoryPathSpace

end PathSpaceAndCouplings

end Papers.arxiv_2610_07162
