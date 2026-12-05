module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Discrepancy
   and Fisher information", arXiv:2605.13107, https://arxiv.org/abs/2605.13107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13107.MetropolisOnline

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Information Capacity of Convex Bodies

Formalization of Section 1.4 of Smirnov and Vershynin (*Discrepancy and Fisher information*) under
standard Lean axioms: the information capacity $I(K)$, existence of smooth admissible
densities supported in $\mathrm{int}(K)$, and the optimal causal online discard bound in terms
of $I(K)$.

## Main declarations

* `informationCapacity`: infimum of $\|\mathcal{I}_\pi\|^{1/2}$ over $C^\infty$ probability
  densities supported in $\mathrm{int}(K)$ with finite total Fisher information
  (`informationCapacity_def`, `informationCapacity_nonneg`).
* `exists_smooth_density_supported_in`: every set with nonempty interior supports a $C^\infty$
  probability density of finite Fisher information.
* `exists_online_discard_le_informationCapacity`: Section 1.4 optimal causal online discrepancy
  bound $\mathbb{E}\,\#\{\mathrm{discarded}\} \le \frac{1}{2}\,I(K)\sum_j \|v_j\|_2$.

## Source correspondence

* Section 1.4: `informationCapacity`, `exists_smooth_density_supported_in`,
  `exists_online_discard_le_informationCapacity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2605_13107

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private lemma continuous_gradient_of_contDiff {π : Euc d → ℝ} (hπ_cd : ContDiff ℝ 1 π) :
    Continuous (gradient π) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hπ_cd.continuous_fderiv one_ne_zero)

private lemma zero_mem_two_smul_of_symm_convex {K : Set (Euc d)} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_ne : K.Nonempty) : (0 : Euc d) ∈ (2 : ℝ) • K := by
  obtain ⟨x, hx⟩ := hK_ne
  have h0 : (0 : Euc d) ∈ K := by
    simpa [smul_neg, add_neg_cancel] using hK_conv hx (hK_symm x hx)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact ⟨0, h0, by simp⟩

/-- Information capacity $I(K)$: infimum of $\sqrt{\|\mathcal{I}_\pi\|}$ over all $C^\infty$
probability densities $\pi \ge 0$ supported in $\mathrm{int}(K)$ with finite Fisher information.
-/
def informationCapacity (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { r : ℝ | ∃ π : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) π ∧
    (∀ x, 0 ≤ π x) ∧ (∫ x, π x = 1) ∧ Function.support π ⊆ interior K ∧
    Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x) ∧ r = Real.sqrt (fisherInfoOpNorm π) }

/-- Definitional unfolding of `Papers.arxiv_2605_13107.informationCapacity`. -/
theorem informationCapacity_def (K : Set (EuclideanSpace ℝ (Fin d))) :
    informationCapacity K = sInf { r : ℝ | ∃ π : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) π ∧ (∀ x, 0 ≤ π x) ∧ (∫ x, π x = 1) ∧
      Function.support π ⊆ interior K ∧ Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x) ∧
      r = Real.sqrt (fisherInfoOpNorm π) } := rfl

/-- Nonnegativity of `Papers.arxiv_2605_13107.informationCapacity`. -/
theorem informationCapacity_nonneg (K : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ informationCapacity K :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _

/-- Whenever $\mathrm{int}(K)$ is nonempty, there exists a $C^\infty$ probability density supported
in $\mathrm{int}(K)$ with finite total Fisher information. -/
theorem exists_smooth_density_supported_in {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_int : (interior K).Nonempty) :
    ∃ π : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) π ∧ (∀ x, 0 ≤ π x) ∧
      (∫ x, π x = 1) ∧ Function.support π ⊆ interior K ∧
      Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x) := by
  obtain ⟨c, hc⟩ := hK_int; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ : Euc d → ℝ := fun x ↦ (b x) ^ 2
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : Euc d → ℝ) := b.contDiff
  have hψ_supp : Function.support ψ = Metric.ball c r := by
    rw [Function.support_pow (b : Euc d → ℝ) (by norm_num), b.support_eq]
  have hZ_pos : 0 < ∫ x, ψ x := (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
    ((hb_cd.pow 2).continuous.integrable_of_hasCompactSupport (.of_support_subset_isCompact
      (isCompact_closedBall c r) (hψ_supp ▸ Metric.ball_subset_closedBall)))).mpr
    (hψ_supp ▸ Metric.measure_ball_pos volume c hr)
  let Z := ∫ x, ψ x; let π : Euc d → ℝ := fun x ↦ Z⁻¹ * ψ x
  refine ⟨π, contDiff_const.mul (hb_cd.pow 2), fun x ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le)
    (sq_nonneg _), by rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne'], ?_, ?_⟩
  · rw [show Function.support π = Function.support ψ by
      ext x; simp only [π, Function.mem_support, ne_eq, mul_eq_zero, inv_eq_zero]
      exact not_or.trans (and_iff_right hZ_pos.ne'), hψ_supp]
    exact hball
  · have hb_diff := hb_cd.differentiable (by simp)
    have hgrad_eq : ∀ x, gradient π x = (2 * Z⁻¹ * b x) • gradient (b : Euc d → ℝ) x := fun x ↦ by
      have hf : HasFDerivAt π ((2 * Z⁻¹ * b x) • fderiv ℝ (b : Euc d → ℝ) x) x := by
        rw [show π = fun y ↦ Z⁻¹ * (b y * b y) from funext fun y ↦ by simp [π, ψ, sq]]
        convert ((hb_diff x).hasFDerivAt.mul (hb_diff x).hasFDerivAt).const_mul Z⁻¹ using 1
        ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring
      rw [gradient, hf.fderiv, map_smul, ← gradient]
    have hpt : ∀ x, ‖gradient π x‖ ^ 2 / π x = (4 * Z⁻¹) * ‖gradient (b : Euc d → ℝ) x‖ ^ 2 := by
      intro x; rw [hgrad_eq x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      by_cases hbx : b x = 0
      · have hmin : IsLocalMin (b : Euc d → ℝ) x := .of_forall fun y ↦ by
          simpa [hbx] using b.nonneg' y
        simp [π, ψ, hbx, show gradient (b : Euc d → ℝ) x = 0 by
          rw [gradient, hmin.fderiv_eq_zero, map_zero]]
      · dsimp [π, ψ]; field_simp [hZ_pos.ne', hbx]; ring
    simp_rw [hpt]; refine (continuous_const.mul ((continuous_gradient_of_contDiff (hb_cd.of_le
      (by simp))).norm.pow 2)).integrable_of_hasCompactSupport (.of_support_subset_isCompact
      (isCompact_closedBall c r) fun x hx ↦ ?_)
    by_contra hnot
    have hev : (b : Euc d → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with y hy
      by_contra hy0; exact hy (Metric.ball_subset_closedBall
        (by simpa [b.support_eq, b] using Function.mem_support.mpr hy0))
    simp [Function.mem_support, show gradient (b : Euc d → ℝ) x = 0 by
      rw [gradient, hev.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]] at hx

private lemma admissible_nonempty_of_interior_nonempty {K : Set (Euc d)}
    (hK_int : (interior K).Nonempty) :
    { r : ℝ | ∃ π : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) π ∧ (∀ x, 0 ≤ π x) ∧ (∫ x, π x = 1) ∧
      Function.support π ⊆ interior K ∧ Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x) ∧
      r = Real.sqrt (fisherInfoOpNorm π) }.Nonempty :=
  let ⟨π, h1, h2, h3, h4, h5⟩ := exists_smooth_density_supported_in hK_int
  ⟨_, π, h1, h2, h3, h4, h5, rfl⟩

private def evalSignAlg {n : ℕ} (b : (k : Fin n) → (Fin (k.1 + 1) → Bool) → Bool)
    (k : Fin n) (pε : Fin (k.1 + 1) → ℝ) : Bool :=
  if ∀ i, pε i = 1 ∨ pε i = -1 then b k (fun i ↦ decide (0 ≤ pε i)) else false

private lemma measurable_evalSignAlg {n : ℕ} (b : (k : Fin n) → (Fin (k.1 + 1) → Bool) → Bool)
    (k : Fin n) : Measurable (evalSignAlg b k) := by
  have hs : MeasurableSet { pε : Fin (k.1 + 1) → ℝ | ∀ i, pε i = 1 ∨ pε i = -1 } := by
    rw [show { pε : Fin (k.1 + 1) → ℝ | ∀ i, pε i = 1 ∨ pε i = -1 } =
        ⋂ i : Fin (k.1 + 1),
          (fun pε : Fin (k.1 + 1) → ℝ ↦ pε i) ⁻¹' ({(1 : ℝ)} ∪ {(-1 : ℝ)}) by
      ext pε; simp [or_comm]]
    exact MeasurableSet.iInter fun i ↦
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).preimage
        (measurable_pi_apply i)
  have hsign : Measurable (fun pε : Fin (k.1 + 1) → ℝ ↦ fun i ↦ decide (0 ≤ pε i)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have heq : (fun pε : Fin (k.1 + 1) → ℝ ↦ decide (0 ≤ pε i)) =
        fun pε ↦ if 0 ≤ pε i then true else false := funext fun pε ↦ by
      by_cases h : 0 ≤ pε i <;> simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  exact Measurable.ite hs ((measurable_of_finite (b k)).comp hsign) measurable_const

private lemma evalSignAlg_acceptedSum_mem {n : ℕ} {K : Set (Euc d)} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty) (v : Fin n → Euc d)
    (b : (k : Fin n) → (Fin (k.1 + 1) → Bool) → Bool) (hb : ∀ (s : Fin n → Bool) (k : Fin n),
      metroAcceptedSignSum (fun j pε ↦ b j (fun i ↦ decide (0 ≤ pε i))) v
        (fun j ↦ if s j then 1 else -1) k ∈ (2 : ℝ) • K) (ε : Fin n → ℝ) :
    ∀ (t : ℕ) (ht : t < n), metroAcceptedSignSum (evalSignAlg b) v ε ⟨t, ht⟩ ∈ (2 : ℝ) • K
  | t, ht => by
    let k : Fin n := ⟨t, ht⟩; let s : Fin n → Bool := fun j ↦ decide (0 ≤ ε j)
    by_cases hall : ∀ j : Fin n, j ≤ k → (ε j = 1 ∨ ε j = -1)
    · rw [show metroAcceptedSignSum (evalSignAlg b) v ε k =
          metroAcceptedSignSum (fun j pε ↦ b j (fun i ↦ decide (0 ≤ pε i))) v
            (fun j ↦ if s j then 1 else -1) k by
        simp only [metroAcceptedSignSum_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k := (Finset.mem_filter.mp hj).2
        have hpref : ∀ i : Fin (j.1 + 1), ε (i.castLE j.isLt) = 1 ∨ ε (i.castLE j.isLt) = -1 :=
          fun i ↦ hall _ (Fin.le_iff_val_le_val.mpr
            (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hj_le))
        simp [evalSignAlg, hpref, show ε j = if s j then 1 else -1 by rcases hall j hj_le with
            h1 | h1 <;> simp [s, h1],
          show (fun i : Fin (j.1 + 1) ↦ decide (0 ≤ ε (i.castLE j.isLt))) = fun i ↦ decide
            (0 ≤ if s (i.castLE j.isLt) then (1 : ℝ) else -1) by funext i; rcases hpref i with
            h1 | h1 <;> [simp [s, h1]; (simp [s, h1]; norm_num)]]]
      exact hb s k
    · have hbad_k : evalSignAlg b k (fun i ↦ ε (i.castLE k.isLt)) = false := by
        push Not at hall; obtain ⟨j, hjk, hj1, hj2⟩ := hall
        simp [evalSignAlg, show ¬∀ i : Fin (k.1 + 1), ε (i.castLE k.isLt) = 1 ∨
          ε (i.castLE k.isLt) = -1 from fun h ↦ (h ⟨j.1, Nat.lt_succ_of_le hjk⟩).elim hj1 hj2]
      cases t with
      | zero =>
        rw [metroAcceptedSignSum_def, show Finset.univ.filter (· ≤ k) = {k} by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_iff_val_le_val, k]; omega, Finset.sum_singleton, hbad_k]
        simpa using zero_mem_two_smul_of_symm_convex hK_conv hK_symm (hK_int.mono interior_subset)
      | succ t' =>
        let k' : Fin n := ⟨t', Nat.lt_of_succ_lt ht⟩
        rw [metroAcceptedSignSum_def, show Finset.univ.filter (· ≤ k) =
            insert k (Finset.univ.filter (· ≤ k')) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.le_iff_val_le_val, k, k']; omega,
          Finset.sum_insert (by simp [Fin.le_iff_val_le_val, k, k']), hbad_k]
        simpa [metroAcceptedSignSum_def] using
          evalSignAlg_acceptedSum_mem hK_conv hK_symm hK_int v b hb ε t' (Nat.lt_of_succ_lt ht)

/-- Optimal discard bound via information capacity: there exists a measurable deterministic causal
online algorithm keeping all accepted partial sums in $2K$ whose expected number of discards is at
most $\frac{1}{2}\,I(K) \sum_j \|v_j\|_2$. -/
theorem exists_online_discard_le_informationCapacity {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty)
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Fin n → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → ℝ) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ)) P ∧
      (∀ ω (k : Fin n), metroAcceptedSignSum accept v (fun j ↦ ε j ω) k ∈ (2 : ℝ) • K) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ) ∂P ≤
        (1 / 2 : ℝ) * informationCapacity K * ∑ j : Fin n, ‖v j‖ := by
  classical
  let OnlineAlg := (k : Fin n) → (Fin (k.1 + 1) → Bool) → Bool
  let S_valid : Finset OnlineAlg := Finset.univ.filter fun b ↦ ∀ (s : Fin n → Bool) (k : Fin n),
    metroAcceptedSignSum (fun j pε ↦ b j (fun i ↦ decide (0 ≤ pε i))) v
      (fun j ↦ if s j then 1 else -1) k ∈ (2 : ℝ) • K
  have hS_ne : S_valid.Nonempty := ⟨fun _ _ ↦ false, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun s k ↦ by simpa [metroAcceptedSignSum_def] using
      zero_mem_two_smul_of_symm_convex hK_conv hK_symm (hK_int.mono interior_subset)⟩⟩
  let cost : OnlineAlg → ℝ := fun b ↦
    ∫ ω, (metroDiscardedCount (evalSignAlg b) (fun j ↦ ε j ω) : ℝ) ∂P
  obtain ⟨b_opt, hb_opt, hb_min⟩ := Finset.exists_min_image S_valid cost hS_ne
  have hae_pm : ∀ᵐ ω ∂P, ∀ j : Fin n, ε j ω = 1 ∨ ε j ω = -1 := ae_all_iff.mpr fun j ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε_law j).map_eq
  have hcost_le : ∀ r ∈ { r : ℝ | ∃ π : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) π ∧ (∀ x, 0 ≤ π x) ∧
      (∫ x, π x = 1) ∧ Function.support π ⊆ interior K ∧ Integrable (fun x ↦
      ‖gradient π x‖ ^ 2 / π x) ∧ r = Real.sqrt (fisherInfoOpNorm π) },
      cost b_opt ≤ (1 / 2 : ℝ) * r * ∑ j : Fin n, ‖v j‖ := by
    rintro r ⟨π, hπ_cd, hπ_nonneg, hπ_int, hπ_supp, hπ_fi, rfl⟩
    obtain ⟨accept_π, _, _, hacc_mem, hacc_bd⟩ := theorem_main_deterministic_online hK_conv
      hK_symm hK_int v hε_indep hε_law (hπ_cd.of_le (by simp)) hπ_nonneg hπ_int hπ_supp hπ_fi
    let b_π : OnlineAlg := fun k pbool ↦ accept_π k (fun i ↦ if pbool i then 1 else -1)
    have hbπ_valid : b_π ∈ S_valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s k ↦ by
      let target : Fin n → ℝ := fun j ↦ if s j then 1 else -1
      have hpos : 0 < P {ω : Ω | ∀ j, ε j ω = target j} := by
        rw [show {ω : Ω | ∀ j, ε j ω = target j} = (fun ω j ↦ ε j ω) ⁻¹' {target} by
            ext ω; simp [funext_iff], ← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.mpr
            fun j ↦ (hε_law j).aemeasurable) (measurableSet_singleton target),
          hε_indep.map_fun_eq_pi_map fun j ↦ (hε_law j).aemeasurable, show (Measure.pi fun j ↦
            P.map (ε j)) = Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure from
            congrArg Measure.pi (funext fun j ↦ (hε_law j).map_eq), show ({target} :
            Set (Fin n → ℝ)) = Set.univ.pi (fun j ↦ {target j}) by ext x; simp [Set.mem_pi,
            funext_iff], Measure.pi_pi]
        simp_rw [show ∀ j : Fin n, TauCeti.Probability.rademacherMeasure {target j} =
          (1 / 2 : ℝ≥0∞) from fun j ↦ by by_cases hs : s j <;> simp [target, hs],
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact ENNReal.pow_pos (by norm_num) _
      obtain ⟨ω, hω⟩ : {ω : Ω | ∀ j, ε j ω = target j}.Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty] at hpos
        exact hpos.false
      rw [show metroAcceptedSignSum (fun j pε ↦ b_π j (fun i ↦ decide (0 ≤ pε i))) v target k =
          metroAcceptedSignSum accept_π v (fun j ↦ ε j ω) k by
        simp only [metroAcceptedSignSum_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [b_π, hω j, show (fun i : Fin (j.1 + 1) ↦ if decide (0 ≤ target (i.castLE j.isLt))
            then (1 : ℝ) else -1) = fun i ↦ ε (i.castLE j.isLt) ω from funext fun i ↦ by
          rw [hω (i.castLE j.isLt)]; by_cases hs : s (i.castLE j.isLt) <;> simp [target, hs]]]
      exact hacc_mem ω k⟩
    have hae_cnt : (fun ω ↦ (metroDiscardedCount (evalSignAlg b_π) (fun j ↦ ε j ω) : ℝ)) =ᵐ[P]
        fun ω ↦ (metroDiscardedCount accept_π (fun j ↦ ε j ω) : ℝ) := by
      filter_upwards [hae_pm] with ω hω
      simp only [metroDiscardedCount_def]; congr 2; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show evalSignAlg b_π j (fun i ↦ ε (i.castLE j.isLt) ω) =
        accept_π j (fun i ↦ ε (i.castLE j.isLt) ω) by
        dsimp [evalSignAlg, b_π]; rw [ite_eq_left_iff.mpr fun h ↦ (h fun i ↦ hω _).elim]
        congr 1; funext i; rcases hω (i.castLE j.isLt) with h1 | h1 <;> simp [h1]]
    calc cost b_opt ≤ cost b_π := hb_min b_π hbπ_valid
      _ = ∫ ω, (metroDiscardedCount accept_π (fun j ↦ ε j ω) : ℝ) ∂P := integral_congr_ae hae_cnt
      _ ≤ (1 / 2 : ℝ) * ∑ j : Fin n, Real.sqrt (fisherQuad π (v j)) := hacc_bd
      _ ≤ (1 / 2 : ℝ) * ∑ j : Fin n, (Real.sqrt (fisherInfoOpNorm π) * ‖v j‖) := by
          gcongr with j; exact (Real.sqrt_le_sqrt
            (fisherQuad_le_fisherInfoOpNorm_mul_norm_sq π (v j))).trans_eq
            (by rw [Real.sqrt_mul (fisherInfoOpNorm_nonneg π), Real.sqrt_sq (norm_nonneg _)])
      _ = (1 / 2 : ℝ) * Real.sqrt (fisherInfoOpNorm π) * ∑ j : Fin n, ‖v j‖ := by
          rw [← Finset.mul_sum]; ring
  refine ⟨evalSignAlg b_opt, fun k ↦ measurable_evalSignAlg b_opt k,
    integrable_metroDiscardedCount_of_measurable (fun k ↦ measurable_evalSignAlg b_opt k)
      fun j ↦ (hε_law j).aemeasurable,
    fun ω k ↦ evalSignAlg_acceptedSum_mem hK_conv hK_symm hK_int v b_opt
      (Finset.mem_filter.mp hb_opt).2 (fun j ↦ ε j ω) k.1 k.isLt, ?_⟩
  let V := ∑ j : Fin n, ‖v j‖
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ norm_nonneg (v j)) with hV0 | hVpos
  · obtain ⟨r, hr⟩ := admissible_nonempty_of_interior_nonempty hK_int
    have hle0 := hcost_le r hr; rw [← hV0] at hle0; exact hle0.trans_eq (by rw [← hV0]; ring)
  · have hdiv_le : cost b_opt / ((1 / 2 : ℝ) * V) ≤ informationCapacity K := by
      rw [informationCapacity_def]
      refine le_csInf (admissible_nonempty_of_interior_nonempty hK_int) fun r hr ↦ ?_
      rw [div_le_iff₀ (by positivity)]; linarith [hcost_le r hr]
    calc cost b_opt = (cost b_opt / ((1 / 2 : ℝ) * V)) * ((1 / 2 : ℝ) * V) :=
          (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ informationCapacity K * ((1 / 2 : ℝ) * V) := by gcongr
      _ = (1 / 2 : ℝ) * informationCapacity K * V := by ring

end Papers.arxiv_2605_13107
