module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.QLearningTabular

/-!
# Counterexample and Non-Markov Witness for Discretized Tabular Q-Learning (Section 3.2)

Formalizes the unbounded-cost divergence counterexample for Theorem 2
(`exists_not_tendsto_tabularQIter_unbounded_cost`) and the non-degenerate 6-cycle non-Markov
quantized Q-learning witness (`exists_nonMarkov_tabularQIter_witness`) from Section 3.2 of
`arXiv:2601.00151v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00151.exists_not_tendsto_tabularQIter_unbounded_cost`: concrete
  counterexample on `Fin 2 × Fin 2` violating convergence when costs are unbounded under the
  bounded-$f$ Cesàro hypothesis of Theorem 2.
- `Papers.arxiv_2601_00151.exists_nonMarkov_tabularQIter_witness`: concrete non-Markov quantized
  6-cycle witness instantiating the full pipeline and converging to `(33/8, 3/2, 3, 19/4)`.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 3.2
  (`\label{disc_sec}`).

## Formalization notes

Theorem 2 states Cesàro averaging only for bounded test functions without requiring uniform
boundedness (or uniform integrability) of $C_t$; see
`exists_not_tendsto_tabularQIter_unbounded_cost` and
`Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

section ConcreteCounterexampleAndWitness

private def visitCount {S_hat U_hat : Type*} [DecidableEq S_hat] [DecidableEq U_hat]
    (sPath : ℕ → S_hat) (uPath : ℕ → U_hat) (s : S_hat) (u : U_hat) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if (sPath k, uPath k) = (s, u) then 1 else 0

private lemma visitStepSize_path_eq {Ω S_hat U_hat : Type*} [DecidableEq S_hat] [DecidableEq U_hat]
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (ω : Ω) (t : ℕ) (s : S_hat) (u : U_hat) :
    visitStepSize sHat uHat t (s, u) ω =
      if (sHat t ω, uHat t ω) = (s, u) then
        (1 + (visitCount (fun k ↦ sHat k ω) (fun k ↦ uHat k ω) s u (t + 1) : ℝ))⁻¹
      else 0 := by
  rw [visitStepSize_def]; congr 1; congr 1; congr 1; simp [visitCount]

private lemma sInf_range_eq_finset_inf'_w {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    sInf (Set.range f) = Finset.univ.inf' Finset.univ_nonempty f := by
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty f) ?_)
  · exact (Finset.le_inf'_iff _ _).mpr fun v _ ↦
      csInf_le (Set.Finite.bddBelow (Set.finite_range f)) ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩; exact Finset.inf'_le f (Finset.mem_univ v)

private lemma tendsto_cesaro_periodic {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ)
    (hper : ∀ t, g (t + K) = g t) {M : ℝ} (hbdd : ∀ t, |g t| ≤ M) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, g t) atTop
      (𝓝 ((K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, g j)) := by
  have hshift : ∀ q j, g (K * q + j) = g j := fun q j ↦ by
    induction q with | zero => simp | succ q ih => rw [Nat.mul_succ, add_right_comm, hper, ih]
  let S : ℝ := ∑ j ∈ Finset.range K, g j
  have hblock : ∀ q, ∑ t ∈ Finset.range (K * q), g t = (q : ℝ) * S := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp_rw [hshift q]; change (q : ℝ) * S + S = ((q + 1 : ℕ) : ℝ) * S; push_cast; ring
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd 0)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, g t - (K : ℝ)⁻¹ * S| ≤
        (N : ℝ)⁻¹ * (|S| + (K : ℝ) * M) := fun N hN1 ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hdecomp : ∑ t ∈ Finset.range N, g t =
        (N / K : ℕ) * S + ∑ j ∈ Finset.range (N % K), g (K * (N / K) + j) := by
      conv_lhs => rw [← Nat.div_add_mod N K]; rw [Finset.sum_range_add, hblock]
    have hN_eq : (N : ℝ) = (K : ℝ) * (N / K : ℕ) + ((N % K : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N K).symm
    have hdiv_err : |(N : ℝ)⁻¹ * (N / K : ℕ) - (K : ℝ)⁻¹| ≤ (N : ℝ)⁻¹ := by
      have heq : (N : ℝ)⁻¹ * (N / K : ℕ) - (K : ℝ)⁻¹ =
          -(((N % K : ℕ) : ℝ) / ((N : ℝ) * (K : ℝ))) := by
        field_simp [hNpos.ne', hKpos.ne']; linarith
      rw [heq, abs_neg, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (mul_nonneg hNpos.le hKpos.le), div_le_iff₀ (mul_pos hNpos hKpos)]
      have hmod : ((N % K : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.mod_lt N hK).le
      nlinarith [inv_mul_cancel₀ hNpos.ne']
    have hrem_err : |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % K), g (K * (N / K) + j)| ≤
        (N : ℝ)⁻¹ * ((K : ℝ) * M) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun _ _ ↦ hbdd _).trans ?_)) (by positivity)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt N hK).le) hM
    rw [hdecomp, mul_add, ← mul_assoc, show (N : ℝ)⁻¹ * (N / K : ℕ) * S +
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % K), g (K * (N / K) + j) - (K : ℝ)⁻¹ * S =
        ((N : ℝ)⁻¹ * (N / K : ℕ) - (K : ℝ)⁻¹) * S +
          (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % K), g (K * (N / K) + j) from by ring]
    calc |((N : ℝ)⁻¹ * (N / K : ℕ) - (K : ℝ)⁻¹) * S +
            (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % K), g (K * (N / K) + j)|
        ≤ |((N : ℝ)⁻¹ * (N / K : ℕ) - (K : ℝ)⁻¹) * S| +
            |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % K), g (K * (N / K) + j)| := abs_add_le _ _
      _ = |(N : ℝ)⁻¹ * (N / K : ℕ) - (K : ℝ)⁻¹| * |S| +
            |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % K), g (K * (N / K) + j)| := by rw [abs_mul]
      _ ≤ (N : ℝ)⁻¹ * (|S| + (K : ℝ) * M) := by
          linarith [mul_le_mul_of_nonneg_right hdiv_err (abs_nonneg S), hrem_err]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (by simpa using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (|S| + (K : ℝ) * M) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (|S| + (K : ℝ) * M)) atTop (𝓝 0)) ε hε
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have h2 := hN₀ N ((le_max_left _ _).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  exact (hbound N ((le_max_right _ _).trans hN)).trans_lt h2 |>.trans_eq' (Real.dist_eq _ _).symm

private lemma sqrt_four_mul_sq (k : ℕ) : (Nat.sqrt ((4 * k ^ 2) / 4)) ^ 2 * 4 = 4 * k ^ 2 := by
  rw [show (4 * k ^ 2) / 4 = k * k from by rw [Nat.mul_div_right _ (by decide), sq],
    Nat.sqrt_eq, mul_comm]

private lemma visitCount_zero_zero_le (k : ℕ) :
    ∑ m ∈ Finset.range (4 * k ^ 2 + 1),
      (if ((⟨(m / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2),
          (⟨m % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = (0, 0) then 1 else 0) ≤
      k ^ 2 + 1 := by
  rw [← Finset.card_filter]
  refine (Finset.card_le_card_of_injOn (fun m ↦ m / 4) (s := (Finset.range (4 * k ^ 2 + 1)).filter
      fun m ↦ ((⟨(m / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2),
        (⟨m % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = (0, 0))
    (t := Finset.range (k ^ 2 + 1)) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)).trans (by simp)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    dsimp only; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
    have h1a := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) hm₁.2
    have h1b := congrArg (fun p : Fin 2 × Fin 2 ↦ p.2.val) hm₁.2
    have h2a := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) hm₂.2
    have h2b := congrArg (fun p : Fin 2 × Fin 2 ↦ p.2.val) hm₂.2
    dsimp at h1a h1b h2a h2b heq; omega

/-- **Section 3.2 Unbounded-Cost Counterexample**: There exist finite discretized spaces
$\hat{\mathbb{S}} = \mathrm{Fin}\,2$, $\hat{\mathbb{U}} = \mathrm{Fin}\,2$, stationary probability
measure $\pi$ with positive marginal on every $(s, u)$, discount $\beta = 1/2$, and processes
$(\hat{S}_t, \hat{U}_t, C_t)$ satisfying the bounded-$f$ Cesàro hypothesis of Theorem 2 while
$C_t$ is unbounded and `tabularQIter` fails to converge. -/
theorem exists_not_tendsto_tabularQIter_unbounded_cost :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (π : Measure (Fin 2 × Fin 2 × Fin 2 × ℝ)) (_ : IsProbabilityMeasure π)
      (Q₀ : Unit → Fin 2 → Fin 2 → ℝ)
      (sHat : ℕ → Unit → Fin 2) (uHat : ℕ → Unit → Fin 2) (cProc : ℕ → Unit → ℝ)
      (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1),
      (∀ s u : Fin 2, 0 < π (Set.univ ×ˢ ({s} : Set (Fin 2)) ×ˢ ({u} : Set (Fin 2)) ×ˢ Set.univ)) ∧
      (∀ f : Fin 2 × Fin 2 × Fin 2 × ℝ → ℝ, Measurable f → (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) →
        ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          f (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω)) atTop (𝓝 (∫ z, f z ∂π))) ∧
      (∀ M : ℝ, ∃ t ω, M < |cProc t ω|) ∧
      (∀ L : ℝ, ¬ Tendsto (fun t ↦
        tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t () 0 0) atTop (𝓝 L)) ∧
      ¬ (∀ᵐ ω ∂P, ∀ s u,
        Tendsto (fun t ↦ tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u)
          atTop (𝓝 (optQValue (statStageCost (π.map discJointSwap))
            (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ s u))) := by
  let P : Measure Unit := Measure.dirac ()
  let sHat : ℕ → Unit → Fin 2 := fun t _ ↦ ⟨(t / 2) % 2, Nat.mod_lt _ (by decide)⟩
  let uHat : ℕ → Unit → Fin 2 := fun t _ ↦ ⟨t % 2, Nat.mod_lt _ (by decide)⟩
  let cProc : ℕ → Unit → ℝ := fun t _ ↦ if (Nat.sqrt (t / 4)) ^ 2 * 4 = t then (t : ℝ) else 0
  let Q₀ : Unit → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
  let β : ℝ := 1 / 2
  have hβ₀ : 0 ≤ β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  let a₀ : Fin 2 × Fin 2 × Fin 2 × ℝ := (0, 0, 0, 0)
  let a₁ : Fin 2 × Fin 2 × Fin 2 × ℝ := (1, 0, 1, 0)
  let a₂ : Fin 2 × Fin 2 × Fin 2 × ℝ := (1, 1, 0, 0)
  let a₃ : Fin 2 × Fin 2 × Fin 2 × ℝ := (0, 1, 1, 0)
  let π : Measure (Fin 2 × Fin 2 × Fin 2 × ℝ) :=
    (4 : ℝ≥0∞)⁻¹ • (Measure.dirac a₀ + Measure.dirac a₁ + Measure.dirac a₂ + Measure.dirac a₃)
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply,
      measure_univ]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hπ_pos : ∀ s u : Fin 2,
      0 < π (Set.univ ×ˢ ({s} : Set (Fin 2)) ×ˢ ({u} : Set (Fin 2)) ×ˢ Set.univ) := fun s u ↦ by
    fin_cases s <;> fin_cases u <;> simp [π, a₀, a₁, a₂, a₃, Set.mem_prod]
  have hπ_int : ∀ f : Fin 2 × Fin 2 × Fin 2 × ℝ → ℝ, Measurable f →
      (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) →
      ∫ z, f z ∂π = (4 : ℝ)⁻¹ * (f a₀ + f a₁ + f a₂ + f a₃) := by
    intro f hf ⟨M_f, hM⟩
    have hdir : ∀ a, Integrable f (Measure.dirac a) := fun a ↦
      Integrable.of_bound hf.aestronglyMeasurable (max M_f 0)
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact (hM z).trans (le_max_left _ _))
    rw [integral_smul_measure, integral_add_measure ((hdir a₀).add_measure (hdir a₁)
        |>.add_measure (hdir a₂)) (hdir a₃),
      integral_add_measure ((hdir a₀).add_measure (hdir a₁)) (hdir a₂),
      integral_add_measure (hdir a₀) (hdir a₁),
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    simp
  have hcesaro : ∀ f : Fin 2 × Fin 2 × Fin 2 × ℝ → ℝ, Measurable f →
      (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) → ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ t ∈ Finset.range N, f (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω))
        atTop (𝓝 (∫ z, f z ∂π)) := by
    intro f hf ⟨M_f, hM⟩; refine ae_of_all P fun ω ↦ ?_
    obtain rfl : ω = () := Subsingleton.elim ω ()
    let g : ℕ → ℝ := fun t ↦ f (sHat (t + 1) (), sHat t (), uHat t (), 0)
    have hg_per : ∀ t, g (t + 4) = g t := fun t ↦ by
      have hs : sHat (t + 4) () = sHat t () := Fin.ext (by dsimp [sHat]; omega)
      have hs1 : sHat (t + 4 + 1) () = sHat (t + 1) () := Fin.ext (by dsimp [sHat]; omega)
      have hu : uHat (t + 4) () = uHat t () := Fin.ext (by dsimp [uHat]; omega)
      simp [g, hs, hs1, hu]
    have hg_sum : ∑ j ∈ Finset.range 4, g j = f a₀ + f a₁ + f a₂ + f a₃ := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, g]; rfl
    have hg_lim := tendsto_cesaro_periodic (by decide : 0 < 4) g hg_per (M := M_f) fun t ↦ hM _
    rw [hg_sum, show ((4 : ℕ) : ℝ)⁻¹ * (f a₀ + f a₁ + f a₂ + f a₃) = ∫ z, f z ∂π by
      rw [Nat.cast_ofNat, ← hπ_int f hf ⟨M_f, hM⟩]] at hg_lim
    let M' : ℝ := max M_f 0
    have hsqrt_zero : Tendsto (fun N : ℕ ↦ ((Nat.sqrt N : ℝ) + 1) / N) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
      refine ⟨max ((K + 1) ^ 2) 1, fun N hN ↦ ?_⟩
      have hsqK : K + 1 ≤ Nat.sqrt N :=
        Nat.le_sqrt.mpr (by simpa [sq] using (le_max_left _ _).trans hN)
      have hsqN : (Nat.sqrt N : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
      have hsq_pos : (0 : ℝ) < Nat.sqrt N := Nat.cast_pos.mpr (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc ((Nat.sqrt N : ℝ) + 1) / N
          ≤ (2 * (Nat.sqrt N : ℝ)) / (Nat.sqrt N : ℝ) ^ 2 := div_le_div₀ (by positivity)
            (by linarith [(by exact_mod_cast (by omega : 1 ≤ Nat.sqrt N) : (1 : ℝ) ≤ Nat.sqrt N)])
            (by positivity) hsqN
        _ = 2 / (Nat.sqrt N : ℝ) := by field_simp [hsq_pos.ne']
        _ ≤ 2 * (1 / ((K : ℝ) + 1)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hsqK)
        _ < ε := by linarith
    have hdiff_zero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        (f (sHat (t + 1) (), sHat t (), uHat t (), cProc t ()) - g t)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
        (by simpa using hsqrt_zero.mul_const (2 * M')) ε hε
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      let bad := (Finset.range N).filter fun t ↦ (Nat.sqrt (t / 4)) ^ 2 * 4 = t
      have hcard : bad.card ≤ Nat.sqrt N + 1 := (Finset.card_le_card_of_injOn
        (fun t ↦ Nat.sqrt (t / 4)) (s := bad) (t := Finset.range (Nat.sqrt N + 1))
        (fun t ht ↦ by
          simp only [bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Nat.sqrt_le_sqrt ((Nat.div_le_self t 4).trans ht.1.le)))))
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          simp only [bad, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
          dsimp only at heq; rw [← ht₁.2, ← ht₂.2, heq])).trans (by simp)
      have hsum_le : |∑ t ∈ Finset.range N,
          (f (sHat (t + 1) (), sHat t (), uHat t (), cProc t ()) - g t)| ≤
          ((Nat.sqrt N : ℝ) + 1) * (2 * M') := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun t ↦ if t ∈ bad then 2 * M' else 0) fun t ht ↦ ?_).trans ?_)
        · by_cases hc : (Nat.sqrt (t / 4)) ^ 2 * 4 = t
          · have hmem : t ∈ bad := Finset.mem_filter.mpr ⟨ht, hc⟩
            simp only [hmem, ↓reduceIte]
            have h1 : |f (sHat (t + 1) (), sHat t (), uHat t (), cProc t ())| ≤ M' :=
              (hM _).trans (le_max_left _ _)
            have h2 : |g t| ≤ M' := (hM _).trans (le_max_left _ _)
            exact (abs_sub _ _).trans (by linarith)
          · have hnmem : t ∉ bad := fun hm ↦ hc (Finset.mem_filter.mp hm).2
            have hc0 : cProc t () = 0 := by simp [cProc, hc]
            simp [hnmem, g, hc0]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      have h2 := hN₀ N ((le_max_left _ _).trans hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity)]
      calc (N : ℝ)⁻¹ * |∑ t ∈ Finset.range N,
              (f (sHat (t + 1) (), sHat t (), uHat t (), cProc t ()) - g t)|
          ≤ (N : ℝ)⁻¹ * (((Nat.sqrt N : ℝ) + 1) * (2 * M')) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (((Nat.sqrt N : ℝ) + 1) / N) * (2 * M') := by ring
        _ < ε := h2
    exact ((hdiff_zero.add hg_lim).congr fun N ↦ by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by ring).trans_eq (by rw [zero_add])
  have hc_unbdd : ∀ M : ℝ, ∃ t ω, M < |cProc t ω| := fun M ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
    refine ⟨4 * k ^ 2, (), ?_⟩
    simp only [cProc, sqrt_four_mul_sq k, ↓reduceIte]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h4 : (k : ℝ) ≤ (4 * k ^ 2 : ℕ) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        push_cast; nlinarith
    exact ((le_max_left M 0).trans_lt hk).trans_le h4
  let q := tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc
  have hq_nn : ∀ t s u, 0 ≤ q t () s u := fun t ↦ by
    induction t with
    | zero => intro s u; simp [q, Q₀]
    | succ t ih =>
      intro s u; dsimp only [q]; rw [tabularQIter_succ, visitStepSize_path_eq]; dsimp only
      by_cases hhit : (sHat t (), uHat t ()) = (s, u)
      · obtain ⟨hs, hu⟩ := Prod.ext_iff.mp hhit; dsimp at hs hu
        simp only [hhit, ↓reduceIte]
        let α : ℝ :=
          (1 + (visitCount (fun m ↦ sHat m ()) (fun m ↦ uHat m ()) s u (t + 1) : ℝ))⁻¹
        have hα₁ : α ≤ 1 := inv_le_one_of_one_le₀ <| by
          linarith [(Nat.cast_nonneg _ :
            (0 : ℝ) ≤ visitCount (fun m ↦ sHat m ()) (fun m ↦ uHat m ()) s u (t + 1))]
        have hc0 : 0 ≤ cProc t () := by dsimp only [cProc]; split_ifs <;> positivity
        have hV : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun v ↦ q t () (sHat (t + 1) ()) v :=
          (Finset.le_inf'_iff _ _).mpr fun v _ ↦ ih (sHat (t + 1) ()) v
        have hrew : q t () s u - α * (q t () (sHat t ()) (uHat t ()) - cProc t () -
            β * Finset.univ.inf' Finset.univ_nonempty fun v ↦ q t () (sHat (t + 1) ()) v) =
            (1 - α) * q t () s u + α * (cProc t () +
              β * Finset.univ.inf' Finset.univ_nonempty fun v ↦ q t () (sHat (t + 1) ()) v) := by
          rw [hs, hu]; ring
        change 0 ≤ q t () s u - α * (q t () (sHat t ()) (uHat t ()) - cProc t () -
            β * Finset.univ.inf' Finset.univ_nonempty fun v ↦ q t () (sHat (t + 1) ()) v)
        rw [hrew]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) (ih s u))
          (mul_nonneg (by positivity) (add_nonneg hc0 (mul_nonneg hβ₀ hV)))
      · simp only [hhit, ↓reduceIte, zero_mul, sub_zero]; exact ih s u
  have hno_lim : ∀ L : ℝ, ¬ Tendsto (fun t ↦ q t () 0 0) atTop (𝓝 L) := fun L hL ↦ by
    have hsub : Tendsto (fun k : ℕ ↦ 4 * k ^ 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
    have hsub1 : Tendsto (fun k : ℕ ↦ 4 * k ^ 2 + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
    have hdiff_lim : Tendsto (fun k : ℕ ↦ q (4 * k ^ 2 + 1) () 0 0 - q (4 * k ^ 2) () 0 0)
        atTop (𝓝 0) := by simpa using (hL.comp hsub1).sub (hL.comp hsub)
    have hrhs_lim : Tendsto (fun k : ℕ ↦ ((4 * k ^ 2 : ℕ) - q (4 * k ^ 2) () 0 0) /
        ((k : ℝ) ^ 2 + 2)) atTop (𝓝 4) := by
      have h2k : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 2 / ((k : ℝ) ^ 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
            ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
      have hrat : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 2)) atTop (𝓝 1) := by
        have hinv := h2k.inv₀ (by norm_num); rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]
      have hdiv0 : Tendsto (fun k : ℕ ↦ q (4 * k ^ 2) () 0 0 / ((k : ℝ) ^ 2 + 2))
          atTop (𝓝 0) :=
        (hL.comp hsub).div_atTop
          (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
            tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      have hcomb : Tendsto (fun k : ℕ ↦
          4 * ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 2)) - q (4 * k ^ 2) () 0 0 / ((k : ℝ) ^ 2 + 2))
          atTop (𝓝 4) := by
        simpa only [mul_one, sub_zero] using (hrat.const_mul 4).sub hdiv0
      exact hcomb.congr fun k ↦ by push_cast; ring
    have hle_ev : ∀ᶠ k : ℕ in atTop,
        ((4 * k ^ 2 : ℕ) - q (4 * k ^ 2) () 0 0) / ((k : ℝ) ^ 2 + 2) ≤
          q (4 * k ^ 2 + 1) () 0 0 - q (4 * k ^ 2) () 0 0 := by
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hL.comp hsub) 1 zero_lt_one
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max L 0 + 1)
      filter_upwards [eventually_ge_atTop (max (max N₁ k₀) 1)] with k hk
      have hdist := hN₁ k (((le_max_left _ _).trans (le_max_left _ _)).trans hk)
      dsimp only [Function.comp_apply] at hdist; rw [Real.dist_eq] at hdist
      have hq_lt : q (4 * k ^ 2) () 0 0 < L + 1 := by linarith [(abs_lt.mp hdist).2]
      have hk_ge : (k₀ : ℝ) ≤ k := by
        exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
      have h4k_ge : q (4 * k ^ 2) () 0 0 ≤ (4 * k ^ 2 : ℕ) := by
        have hkk : (k : ℝ) ≤ (4 * k ^ 2 : ℕ) := by push_cast; nlinarith
        linarith [add_le_add_right (le_max_left L 0) 1]
      have hhit0 : (sHat (4 * k ^ 2) (), uHat (4 * k ^ 2) ()) = (0, 0) := by
        ext <;> dsimp [sHat, uHat] <;> omega
      have hc_val : cProc (4 * k ^ 2) () = (4 * k ^ 2 : ℕ) := by
        simp only [cProc, sqrt_four_mul_sq k, ↓reduceIte]
      have hcnt_le : visitCount (fun m ↦ sHat m ()) (fun m ↦ uHat m ()) 0 0 (4 * k ^ 2 + 1) ≤
          k ^ 2 + 1 := visitCount_zero_zero_le k
      let α : ℝ :=
        (1 + (visitCount (fun m ↦ sHat m ()) (fun m ↦ uHat m ()) 0 0 (4 * k ^ 2 + 1) : ℝ))⁻¹
      have hα_ge : ((k : ℝ) ^ 2 + 2)⁻¹ ≤ α := by
        dsimp only [α]; rw [inv_le_inv₀ (by positivity) (by positivity)]
        have hcnt_r : (visitCount (fun m ↦ sHat m ()) (fun m ↦ uHat m ()) 0 0
            (4 * k ^ 2 + 1) : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by exact_mod_cast hcnt_le
        linarith
      have hV_nn : 0 ≤ β * Finset.univ.inf' Finset.univ_nonempty
          fun v ↦ q (4 * k ^ 2) () (sHat (4 * k ^ 2 + 1) ()) v :=
        mul_nonneg hβ₀ ((Finset.le_inf'_iff _ _).mpr fun v _ ↦ hq_nn _ _ _)
      have hstep : q (4 * k ^ 2 + 1) () 0 0 - q (4 * k ^ 2) () 0 0 =
          (((4 * k ^ 2 : ℕ) - q (4 * k ^ 2) () 0 0) +
            β * Finset.univ.inf' Finset.univ_nonempty
              fun v ↦ q (4 * k ^ 2) () (sHat (4 * k ^ 2 + 1) ()) v) * α := by
        obtain ⟨hs0, hu0⟩ := Prod.ext_iff.mp hhit0
        dsimp only at hs0 hu0
        dsimp only [q]
        rw [tabularQIter_succ, visitStepSize_path_eq]
        dsimp only
        simp only [hhit0, ↓reduceIte]
        rw [hs0, hu0, hc_val]
        dsimp only [α]; ring
      rw [hstep, div_eq_mul_inv]
      exact mul_le_mul (le_add_of_nonneg_right hV_nn) hα_ge (by positivity) (by positivity)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hrhs_lim 1 zero_lt_one
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hdiff_lim 1 zero_lt_one
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp hle_ev
    let K := max K₁ (max K₂ K₃)
    have hK₁' := hK₁ K (le_max_left _ _)
    have hK₂' := hK₂ K ((le_max_left _ _).trans (le_max_right _ _))
    rw [Real.dist_eq] at hK₁' hK₂'
    have hr := (abs_lt.mp hK₁').1
    have hd := (abs_lt.mp hK₂').2
    have hle := hK₃ K ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  use P, inferInstance, π, hπ_prob, Q₀, sHat, uHat, cProc, β, hβ₀, hβ₁
  refine ⟨hπ_pos, hcesaro, hc_unbdd, hno_lim, fun hae ↦ ?_⟩
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨⟨⟩, h⟩ := hae.exists
  exact hno_lim _ (h 0 0)

private def witnessShatCycle (k : Fin 6) : Fin 2 :=
  match k.1 with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | _ => 1

private def witnessUCycle (k : Fin 6) : Fin 2 :=
  match k.1 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 1

private noncomputable def witnessCCycle (k : Fin 6) : ℝ :=
  match k.1 with | 0 => 2 | 1 => 4 | 2 => 3 / 2 | 3 => 4 | 4 => 0 | _ => 4

private noncomputable def witnessZCycle (k : Fin 6) : Fin 2 × Fin 2 × Fin 2 × ℝ :=
  (witnessShatCycle (k + 1), witnessShatCycle k, witnessUCycle k, witnessCCycle k)

private lemma witness_zCycle_sum_cost_eval (s u : Fin 2) :
    ∑ k : Fin 6, (if (witnessZCycle k).2.1 = s ∧ (witnessZCycle k).2.2.1 = u
        then max (-(4 : ℝ)) (min 4 (witnessZCycle k).2.2.2) else 0) =
      match s, u with | 0, 0 => 6 | 0, 1 => 0 | 1, 0 => 3 / 2 | 1, 1 => 8 := by
  fin_cases s <;> fin_cases u <;> simp only [Fin.sum_univ_six, witnessZCycle,
    witnessShatCycle, witnessUCycle, witnessCCycle] <;> norm_num

private lemma witness_zCycle_card_pair (s u : Fin 2) :
    ∑ k : Fin 6, ((Set.univ : Set (Fin 2)) ×ˢ ({s} : Set (Fin 2)) ×ˢ
        ({u} : Set (Fin 2)) ×ˢ (Set.univ : Set ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) (witnessZCycle k) =
      match s, u with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 := by
  fin_cases s <;> fin_cases u <;> simp only [Fin.sum_univ_six, Set.indicator_apply, Set.mem_prod,
    Set.mem_univ, Set.mem_singleton_iff, true_and, and_true, witnessZCycle, witnessShatCycle,
    witnessUCycle] <;> norm_num

private lemma witness_zCycle_card_triple (s₁ s u : Fin 2) :
    ∑ k : Fin 6, (({s₁} : Set (Fin 2)) ×ˢ ({s} : Set (Fin 2)) ×ˢ
        ({u} : Set (Fin 2)) ×ˢ (Set.univ : Set ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) (witnessZCycle k) =
      match s₁, s, u with
      | 0, 0, 0 => 1 | 1, 0, 0 => 1
      | 0, 0, 1 => 0 | 1, 0, 1 => 1
      | 0, 1, 0 => 0 | 1, 1, 0 => 1
      | 0, 1, 1 => 2 | 1, 1, 1 => 0 := by
  fin_cases s₁ <;> fin_cases s <;> fin_cases u <;> simp only [Fin.sum_univ_six,
    Set.indicator_apply, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, and_true,
    witnessZCycle, witnessShatCycle, witnessUCycle] <;> norm_num

/-- **Section 3.2 Non-Markov Quantized Witness**: On genuine Borel spaces `S = Fin 3`,
`U = Fin 2` with partition `M_s = 2`, `M_u = 2` (`Bs 0 = {0, 1}`, `Bs 1 = {2}`, `Bu j = {j}`)
over `Ω = Fin 6`, the quantized processes `(sHat, uHat)` violate the Markov property while
`qLearningLinearIter (discBasis A)` equals `tabularQIter (visitStepSize ...)` and converges
almost surely to the exact stationary optimal Q-values `optQValue` (`33/8, 3/2, 3, 19/4`). -/
theorem exists_nonMarkov_tabularQIter_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Bs : Fin 2 → Set (Fin 3)) (Bu : Fin 2 → Set (Fin 2)) (A : Fin (2 * 2) → Set (Fin 3 × Fin 2))
      (hBs : IsMeasurablePartition Bs) (hBu : IsMeasurablePartition Bu)
      (_ : ∀ i j, A (finProdFinEquiv (i, j)) = Bs i ×ˢ Bu j)
      (sProc : ℕ → Ω → Fin 3) (uProc : ℕ → Ω → Fin 2) (cProc : ℕ → Ω → ℝ)
      (π : Measure (Fin 2 × Fin 2 × Fin 2 × ℝ)) (_ : IsProbabilityMeasure π)
      (θ₀ : Ω → EuclideanSpace ℝ (Fin (2 * 2))) (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1),
      let hcovS := (isMeasurablePartition_iff.mp hBs).2.2
      let hcovU := (isMeasurablePartition_iff.mp hBu).2.2
      let sHat : ℕ → Ω → Fin 2 := fun t ω ↦ quantizeIndex Bs hcovS (sProc t ω)
      let uHat : ℕ → Ω → Fin 2 := fun t ω ↦ quantizeIndex Bu hcovU (uProc t ω)
      let Q₀ : Ω → Fin 2 → Fin 2 → ℝ := fun ω i j ↦ (θ₀ ω).ofLp (finProdFinEquiv (i, j))
      let αSeq : Ω → ℕ → ℝ := fun ω k ↦ visitStepSize sHat uHat k (sHat k ω, uHat k ω) ω
      (P {ω | sHat 2 ω = 1 ∧ sHat 1 ω = 0 ∧ uHat 1 ω = 0 ∧ sHat 0 ω = 0} *
          P {ω | sHat 1 ω = 0 ∧ uHat 1 ω = 0} ≠
        P {ω | sHat 2 ω = 1 ∧ sHat 1 ω = 0 ∧ uHat 1 ω = 0} *
          P {ω | sHat 1 ω = 0 ∧ uHat 1 ω = 0 ∧ sHat 0 ω = 0}) ∧
      (∀ t ω i j,
        (qLearningLinearIter (discBasis A) β (αSeq ω) θ₀ sProc uProc cProc t ω).ofLp
          (finProdFinEquiv (i, j)) =
          tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω i j) ∧
      (∀ᵐ ω ∂P, ∀ i j,
        Tendsto (fun t ↦
          (qLearningLinearIter (discBasis A) β (αSeq ω) θ₀ sProc uProc cProc t ω).ofLp
            (finProdFinEquiv (i, j)))
          atTop (𝓝 (optQValue (statStageCost (π.map discJointSwap))
            (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ i j))) ∧
      optQValue (statStageCost (π.map discJointSwap))
          (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ 0 0 = 33 / 8 ∧
      optQValue (statStageCost (π.map discJointSwap))
          (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ 0 1 = 3 / 2 ∧
      optQValue (statStageCost (π.map discJointSwap))
          (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ 1 0 = 3 ∧
      optQValue (statStageCost (π.map discJointSwap))
          (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ 1 1 = 19 / 4 := by
  classical
  let P : Measure (Fin 6) := (6 : ℝ≥0∞)⁻¹ • Measure.sum fun k : Fin 6 ↦ Measure.dirac k
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.sum_apply _ .univ,
      measure_univ, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let Bs : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {2}
  let Bu : Fin 2 → Set (Fin 2) := fun j ↦ {j}
  let A : Fin (2 * 2) → Set (Fin 3 × Fin 2) := fun k ↦
    let ij := finProdFinEquiv.symm k; Bs ij.1 ×ˢ Bu ij.2
  have hBs : IsMeasurablePartition Bs := by
    refine isMeasurablePartition_iff.mpr ⟨fun _ ↦ .of_discrete,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Set.disjoint_iff, Bs],
      by ext s; fin_cases s <;> simp [Set.mem_iUnion, Bs]⟩
  have hBu : IsMeasurablePartition Bu := by
    refine isMeasurablePartition_iff.mpr ⟨fun _ ↦ .of_discrete,
      fun i j hij ↦ by simp [Bu, hij], by ext u; simp [Set.mem_iUnion, Bu]⟩
  have hBu_ne : ∀ j : Fin 2, (Bu j).Nonempty := fun j ↦ ⟨j, Set.mem_singleton j⟩
  have hA : ∀ i j, A (finProdFinEquiv (i, j)) = Bs i ×ˢ Bu j := fun i j ↦ by simp [A]
  let ph : ℕ → Fin 6 → Fin 6 := fun t ω ↦ ⟨(t + ω.1) % 6, Nat.mod_lt _ (by decide)⟩
  let sCycle : Fin 6 → Fin 3 := fun k ↦
    match k.1 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 0 | _ => 2
  let sProc : ℕ → Fin 6 → Fin 3 := fun t ω ↦ sCycle (ph t ω)
  let uProc : ℕ → Fin 6 → Fin 2 := fun t ω ↦ witnessUCycle (ph t ω)
  let cProc : ℕ → Fin 6 → ℝ := fun t ω ↦ witnessCCycle (ph t ω)
  let π : Measure (Fin 2 × Fin 2 × Fin 2 × ℝ) :=
    (6 : ℝ≥0∞)⁻¹ • Measure.sum fun k : Fin 6 ↦ Measure.dirac (witnessZCycle k)
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.sum_apply _ .univ,
      measure_univ, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let θ₀ : Fin 6 → EuclideanSpace ℝ (Fin (2 * 2)) := fun _ ↦ 0
  let β : ℝ := 1 / 2
  have hβ₀ : 0 ≤ β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  let hcovS := (isMeasurablePartition_iff.mp hBs).2.2
  let hcovU := (isMeasurablePartition_iff.mp hBu).2.2
  let sHat : ℕ → Fin 6 → Fin 2 := fun t ω ↦ quantizeIndex Bs hcovS (sProc t ω)
  let uHat : ℕ → Fin 6 → Fin 2 := fun t ω ↦ quantizeIndex Bu hcovU (uProc t ω)
  have hsHat_eq : ∀ t ω, sHat t ω = witnessShatCycle (ph t ω) := fun t ω ↦ by
    dsimp only [sHat, sProc]
    rw [quantizeIndex_eq_iff (isMeasurablePartition_iff.mp hBs).2.1 hcovS]
    generalize ph t ω = k; fin_cases k <;> simp [sCycle, witnessShatCycle, Bs]
  have huHat_eq : ∀ t ω, uHat t ω = witnessUCycle (ph t ω) := fun t ω ↦ by
    dsimp only [uHat, uProc]
    rw [quantizeIndex_eq_iff (isMeasurablePartition_iff.mp hBu).2.1 hcovU]
    simp [Bu]
  have hsHat_succ : ∀ t ω, sHat (t + 1) ω = witnessShatCycle (ph t ω + 1) := fun t ω ↦ by
    rw [hsHat_eq]; congr 1; apply Fin.ext; dsimp [ph]
    simp only [Fin.val_add, Fin.val_one, Nat.mod_add_mod]
    congr 1; omega
  have hP_eval : ∀ S : Set (Fin 6),
      P S = (6 : ℝ≥0∞)⁻¹ * ∑ k : Fin 6, if k ∈ S then (1 : ℝ≥0∞) else 0 := fun S ↦ by
    simp only [P, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.sum_apply _ (.of_discrete), tsum_fintype]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Measure.dirac_apply' _ (.of_discrete)]; simp [Set.indicator_apply]
  have hnm : P {ω | sHat 2 ω = 1 ∧ sHat 1 ω = 0 ∧ uHat 1 ω = 0 ∧ sHat 0 ω = 0} *
      P {ω | sHat 1 ω = 0 ∧ uHat 1 ω = 0} ≠
      P {ω | sHat 2 ω = 1 ∧ sHat 1 ω = 0 ∧ uHat 1 ω = 0} *
        P {ω | sHat 1 ω = 0 ∧ uHat 1 ω = 0 ∧ sHat 0 ω = 0} := by
    intro h; have htr := congrArg ENNReal.toReal h
    simp only [hP_eval, Set.mem_ofPred_eq, hsHat_eq, huHat_eq, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at htr
    rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp),
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp),
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp),
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)] at htr
    simp only [Fin.sum_univ_six, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
      Fin.isValue] at htr
    norm_num [ph, witnessShatCycle, witnessUCycle] at htr
  have hπ_eval : ∀ S : Set (Fin 2 × Fin 2 × Fin 2 × ℝ), MeasurableSet S →
      π S = (6 : ℝ≥0∞)⁻¹ * ∑ k : Fin 6, if witnessZCycle k ∈ S then (1 : ℝ≥0∞) else 0 :=
    fun S hS ↦ by
      simp only [π, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.sum_apply _ hS,
        tsum_fintype]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Measure.dirac_apply' _ hS]; simp [Set.indicator_apply]
  have hπ_pos : ∀ s u : Fin 2,
      0 < π (Set.univ ×ˢ ({s} : Set (Fin 2)) ×ˢ ({u} : Set (Fin 2)) ×ˢ Set.univ) := fun s u ↦ by
    rw [hπ_eval _ (by measurability)]
    refine ENNReal.mul_pos (by norm_num) ?_
    have hk : ∃ k₀ : Fin 6, witnessZCycle k₀ ∈
        (Set.univ : Set (Fin 2)) ×ˢ ({s} : Set (Fin 2)) ×ˢ ({u} : Set (Fin 2)) ×ˢ Set.univ := by
      fin_cases s <;> fin_cases u
      · exact ⟨0, by simp [witnessZCycle, witnessShatCycle, witnessUCycle]⟩
      · exact ⟨4, by simp [witnessZCycle, witnessShatCycle, witnessUCycle]⟩
      · exact ⟨2, by simp [witnessZCycle, witnessShatCycle, witnessUCycle]⟩
      · exact ⟨3, by simp [witnessZCycle, witnessShatCycle, witnessUCycle]⟩
    obtain ⟨k₀, hk₀⟩ := hk
    intro h0
    have hzero := Finset.sum_eq_zero_iff.mp h0 k₀ (Finset.mem_univ k₀)
    simp [hk₀] at hzero
  have hπ_int : ∀ f : Fin 2 × Fin 2 × Fin 2 × ℝ → ℝ, Measurable f →
      (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) →
      ∫ z, f z ∂π = (6 : ℝ)⁻¹ * ∑ k : Fin 6, f (witnessZCycle k) := by
    intro f hf ⟨M_f, hM⟩
    have hsum_fin : IsFiniteMeasure (Measure.sum fun k : Fin 6 ↦ Measure.dirac (witnessZCycle k)) :=
      ⟨by simp⟩
    have hint : Integrable f (Measure.sum fun k : Fin 6 ↦ Measure.dirac (witnessZCycle k)) :=
      Integrable.of_bound hf.aestronglyMeasurable (max M_f 0)
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact (hM z).trans (le_max_left _ _))
    rw [integral_smul_measure, integral_sum_measure hint]
    simp [tsum_fintype, integral_dirac]
  have hcesaro : ∀ f : Fin 2 × Fin 2 × Fin 2 × ℝ → ℝ, Measurable f →
      (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) → ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ t ∈ Finset.range N, f (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω))
        atTop (𝓝 (∫ z, f z ∂π)) := by
    intro f hf ⟨M_f, hM⟩; refine ae_of_all P fun ω ↦ ?_
    let g : ℕ → ℝ := fun t ↦ f (witnessZCycle (ph t ω))
    have hper : ∀ t, g (t + 6) = g t := fun t ↦ by
      have hph : ph (t + 6) ω = ph t ω := Fin.ext (by dsimp [ph]; omega); simp [g, hph]
    have hsum_eq : ∑ j ∈ Finset.range 6, g j = ∑ k : Fin 6, f (witnessZCycle k) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Fin.sum_univ_six, g, ph]; fin_cases ω <;> dsimp <;> ring
    have hlim := tendsto_cesaro_periodic (by decide : 0 < 6) g hper (M := M_f) fun t ↦ hM _
    rw [hsum_eq, show ((6 : ℕ) : ℝ)⁻¹ * ∑ k : Fin 6, f (witnessZCycle k) = ∫ z, f z ∂π by
      rw [Nat.cast_ofNat, ← hπ_int f hf ⟨M_f, hM⟩]] at hlim
    refine hlim.congr fun N ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
      simp [g, hsHat_succ, hsHat_eq, huHat_eq, cProc, witnessZCycle]
  have hc_bdd : ∀ t ω, |cProc t ω| ≤ 4 := fun t ω ↦ by
    dsimp only [cProc]; generalize ph t ω = k; fin_cases k <;> norm_num [witnessCCycle]
  have hc_ae : ∀ᵐ z ∂π, |z.2.2.2| ≤ 4 := tabularQ_ae_abs_cost_le_of_cesaro hc_bdd hcesaro
  let QStar : Fin 2 → Fin 2 → ℝ := fun s u ↦
    match s, u with | 0, 0 => 33 / 8 | 0, 1 => 3 / 2 | 1, 0 => 3 | 1, 1 => 19 / 4
  have hπ_real_eval : ∀ S : Set (Fin 2 × Fin 2 × Fin 2 × ℝ), MeasurableSet S →
      π.real S = (6 : ℝ)⁻¹ * ∑ k : Fin 6, S.indicator (fun _ ↦ (1 : ℝ)) (witnessZCycle k) :=
    fun S hS ↦ by
      rw [Measure.real, hπ_eval S hS, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : witnessZCycle k ∈ S <;> simp [hk]
  have hQStar_eq : optQValue (statStageCost (π.map discJointSwap))
      (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ = QStar := by
    symm; refine optQValue_unique _ _ hβ₀ hβ₁ ?_; ext ⟨s, u⟩
    rw [optQBellmanFun_apply, Function.uncurry_apply_pair]
    simp_rw [sInf_range_eq_finset_inf'_w]
    rw [integral_fintype Integrable.of_finite]
    have hinf_fin2 : ∀ f : Fin 2 → ℝ,
        Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := fun f ↦
      le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
        (Finset.inf'_le _ (Finset.mem_univ 1)))
        ((Finset.le_inf'_iff _ _).mpr fun v _ ↦ by fin_cases v <;> simp)
    simp only [smul_eq_mul, Fin.sum_univ_two, hinf_fin2]
    have hms_pair : MeasurableSet
        ((Set.univ : Set (Fin 2)) ×ˢ ({s} : Set (Fin 2)) ×ˢ ({u} : Set (Fin 2)) ×ˢ
          (Set.univ : Set ℝ)) :=
      MeasurableSet.univ.prod ((measurableSet_singleton s).prod
        ((measurableSet_singleton u).prod MeasurableSet.univ))
    have hms_triple : ∀ s₁ : Fin 2, MeasurableSet
        (({s₁} : Set (Fin 2)) ×ˢ ({s} : Set (Fin 2)) ×ˢ ({u} : Set (Fin 2)) ×ˢ
          (Set.univ : Set ℝ)) := fun s₁ ↦
      (measurableSet_singleton s₁).prod ((measurableSet_singleton s).prod
        ((measurableSet_singleton u).prod MeasurableSet.univ))
    let fCost : Fin 2 × Fin 2 × Fin 2 × ℝ → ℝ :=
      fun z ↦ if z.2.1 = s ∧ z.2.2.1 = u then max (-(4 : ℝ)) (min 4 z.2.2.2) else 0
    have hfCost_m : Measurable fCost :=
      Measurable.ite (((measurableSet_singleton s).preimage (by fun_prop)).inter
          ((measurableSet_singleton u).preimage (by fun_prop)))
        (measurable_const.max (measurable_const.min (by fun_prop))) measurable_const
    have hfCost_b : ∃ M_f : ℝ, ∀ z, |fCost z| ≤ M_f := ⟨4, fun z ↦ by
      dsimp only [fCost]; split_ifs
      · exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      · norm_num⟩
    have hcost_mul := statStateActionMarginal_discJointSwap_real_mul_statStageCost hc_ae s u
    change _ = ∫ z, fCost z ∂π at hcost_mul
    rw [hπ_real_eval _ hms_pair, hπ_int fCost hfCost_m hfCost_b,
      witness_zCycle_card_pair s u] at hcost_mul
    have hsum_cost := witness_zCycle_sum_cost_eval s u
    change ∑ k : Fin 6, fCost (witnessZCycle k) = _ at hsum_cost
    rw [hsum_cost] at hcost_mul
    rw [statTransKernel_discJointSwap_real_singleton (hπ_pos s u),
      statTransKernel_discJointSwap_real_singleton (hπ_pos s u),
      hπ_real_eval _ (hms_triple 0), hπ_real_eval _ (hms_triple 1),
      hπ_real_eval _ hms_pair, witness_zCycle_card_triple 0 s u,
      witness_zCycle_card_triple 1 s u, witness_zCycle_card_pair s u]
    fin_cases s <;> fin_cases u <;> simp only [QStar, β] at hcost_mul ⊢ <;>
      norm_num at hcost_mul ⊢ <;> linarith
  have hequiv : ∀ t ω i j,
      (qLearningLinearIter (discBasis A) β
        (fun k ↦ visitStepSize sHat uHat k (sHat k ω, uHat k ω) ω) θ₀ sProc uProc cProc t ω).ofLp
          (finProdFinEquiv (i, j)) =
        tabularQIter (visitStepSize sHat uHat) β
          (fun ω i' j' ↦ (θ₀ ω).ofLp (finProdFinEquiv (i', j'))) sHat uHat cProc t ω i j :=
    fun t ω i j ↦ qLearningLinearIter_discBasis_visitStepSize_eq_tabularQIter hBs hBu hBu_ne hA
      β θ₀ sProc uProc cProc t ω i j
  have hconv : ∀ᵐ ω ∂P, ∀ i j, Tendsto (fun t ↦
      (qLearningLinearIter (discBasis A) β
        (fun k ↦ visitStepSize sHat uHat k (sHat k ω, uHat k ω) ω) θ₀ sProc uProc cProc t ω).ofLp
          (finProdFinEquiv (i, j)))
      atTop (𝓝 (optQValue (statStageCost (π.map discJointSwap))
        (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ i j)) := by
    filter_upwards [tabularQIter_ae_tendsto hβ₀ hβ₁
      (fun ω i' j' ↦ (θ₀ ω).ofLp (finProdFinEquiv (i', j')))
      sHat uHat cProc hc_bdd hπ_pos hcesaro] with ω hω i j
    simpa [hequiv _ ω i j] using hω i j
  refine ⟨Fin 6, inferInstance, P, hP_prob, Bs, Bu, A, hBs, hBu, hA, sProc, uProc, cProc,
    π, hπ_prob, θ₀, β, hβ₀, hβ₁, hnm, hequiv, hconv, ?_, ?_, ?_, ?_⟩ <;>
    simp [hQStar_eq, QStar]

end ConcreteCounterexampleAndWitness

end Papers.arxiv_2601_00151
