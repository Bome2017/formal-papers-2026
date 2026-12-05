module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Jannis Krüger,
   "Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Lojasiewicz
   constraint qualification for Constrained Composite Optimization", arXiv:2606.25567v1,
   https://arxiv.org/abs/2606.25567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25567.PLCQConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Necessity of Local Lipschitz Continuity: Non-Lipschitz Counterexample

Formalization of Section 4 and Section 4.1 of Kanzow and Krüger (`arXiv:2606.25567v1`):
- The counting function `‖x‖_0 = ∑ i, |x_i|_0` (`l0Pseudonorm`): failure of positive homogeneity
  (`not_norm_l0Pseudonorm`), failure of continuity and local Lipschitz continuity at `0`
  (`not_continuousAt_l0Pseudonorm_zero`, `not_locallyLipschitzAt_l0Pseudonorm_zero`), lower
  semicontinuity (`lowerSemicontinuous_l0Pseudonorm`, `lowerSemicontinuous_l0Pseudonorm_ereal`),
  and properness (`isProper_l0Pseudonorm_ereal`).
- The 1D constrained composite counterexample (`counterexPhi`, `counterexProgram`) with proper lsc
  `φ`, `C^1` constraints `h(x) = (x, x^2)`, full Mordukhovich subdifferentials `∂φ(1/(n+1)) = ℝ`
  (`counterexPhi_limitingSubdiff_eq_univ`, `counterexProgram_φ_limitingSubdiff_eq_univ`), and
  validity of PŁCQ at the unique feasible point `x* = 0` (`counterexProgram_hasPLCQ`).
- Construction of an explicit SALM sequence (`counterexSALM_isSALMSequence`) whose iterates
  converge `φ`-attentively to `x* = 0` (`counterexSALM_tendstoAttentive`) while the associated
  Lagrange multipliers diverge to infinity (`counterexSALM_mu_unbounded`).

## Main declarations

- `Papers.arxiv_2606_25567.l0Pseudonorm`,
  `Papers.arxiv_2606_25567.not_norm_l0Pseudonorm`,
  `Papers.arxiv_2606_25567.not_locallyLipschitzAt_l0Pseudonorm_zero`,
  `Papers.arxiv_2606_25567.lowerSemicontinuous_l0Pseudonorm`,
  `Papers.arxiv_2606_25567.isProper_l0Pseudonorm_ereal`: analytic properties of `‖·‖_0`.
- `Papers.arxiv_2606_25567.counterexPhi`,
  `Papers.arxiv_2606_25567.counterexProgram`,
  `Papers.arxiv_2606_25567.counterexPhi_limitingSubdiff_eq_univ`,
  `Papers.arxiv_2606_25567.counterexProgram_hasPLCQ`: Lemma 4.1 (`lemma:counterex`).
- `Papers.arxiv_2606_25567.counterexSALM_isSALMSequence`,
  `Papers.arxiv_2606_25567.counterexSALM_tendstoAttentive`,
  `Papers.arxiv_2606_25567.counterexSALM_mu_unbounded`: SALM divergence of multipliers under PŁCQ
  without local Lipschitzness of `φ`.

## Source correspondence

Anchored to `SALM_PLCQ.tex` (`arXiv:2606.25567v1`, Section 4):
- Section 4 `\eqref{countingTerm}` and `‖·‖_0`: `l0Pseudonorm` and associated lemmas.
- Section 4.1 `\eqref{eq:counterexProblem}` and Lemma `\ref{lemma:counterex}`: `counterexPhi`,
  `counterexProgram`, `counterexPhi_limitingSubdiff_eq_univ`, `counterexProgram_hasPLCQ`.
- Section 4.1 `\eqref{eq:counterexMultUpdate}` and unbounded multiplier construction:
  `counterexSALM_isSALMSequence`, `counterexSALM_tendstoAttentive`, `counterexSALM_mu_unbounded`.
-/

@[expose] public section

open Filter Set InnerProductSpace VariationalAnalysis
open scoped Topology Gradient

namespace Papers.arxiv_2606_25567

private noncomputable def coordCLM (n : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

private noncomputable def basisVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private lemma ite_true_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

private lemma lowerSemicontinuous_finset_sum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (lowerSemicontinuous_const : LowerSemicontinuous (fun _ : X ↦ (0 : ℝ)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### The Counting Function (l0-Pseudonorm) -/

/-- The `ℓ_0`-pseudonorm `‖x‖_0 = ∑ i, |x_i|_0` on `ℝ^n`, counting nonzero coordinates. -/
noncomputable def l0Pseudonorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, l0Scalar (x i)

/-- Definitional unfolding of `l0Pseudonorm`. -/
theorem l0Pseudonorm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Pseudonorm x = ∑ i : Fin n, l0Scalar (x i) := rfl

/-- Evaluation formula for `l0Pseudonorm`. -/
@[simp, grind =]
theorem l0Pseudonorm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Pseudonorm x = ∑ i : Fin n, l0Scalar (x i) := rfl

theorem l0Pseudonorm_zero (n : ℕ) :
    l0Pseudonorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l0Pseudonorm]

theorem l0Pseudonorm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l0Pseudonorm x :=
  Finset.sum_nonneg fun i _ ↦ by
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · simp [l0Scalar_of_ne_zero h]

/-- Scaling invariance `‖c • x‖_0 = ‖x‖_0` for `c ≠ 0`. -/
theorem l0Pseudonorm_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    l0Pseudonorm (c • x) = l0Pseudonorm x := by
  simp only [l0Pseudonorm_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne (x i) 0 with h | h
  · simp [h]
  · simp [l0Scalar_of_ne_zero (mul_ne_zero hc h), l0Scalar_of_ne_zero h]

/-- For `n ≥ 1`, `‖·‖_0` fails positive homogeneity and therefore does not define a norm. -/
theorem not_norm_l0Pseudonorm {n : ℕ} (hn : 0 < n) :
    ¬ (∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin n)), l0Pseudonorm (c • x) = |c| * l0Pseudonorm x) := by
  intro hhom
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hx_val : l0Pseudonorm x = (n : ℝ) := by
    simp [x, l0Scalar_of_ne_zero one_ne_zero]
  have h2 := hhom 2 x
  rw [l0Pseudonorm_smul_of_ne_zero (by norm_num) x, hx_val,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  linarith

/-- For `n ≥ 1`, `‖·‖_0` is discontinuous at `0`. -/
theorem not_continuousAt_l0Pseudonorm_zero {n : ℕ} (hn : 0 < n) :
    ¬ ContinuousAt (l0Pseudonorm (n := n)) 0 := by
  intro hcont
  let i₀ : Fin n := ⟨0, hn⟩
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    WithLp.toLp 2 fun i ↦ if i = i₀ then 1 / ((k : ℝ) + 1) else 0
  have hu_lim : Tendsto u atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
    have hpi : Tendsto (fun (k : ℕ) (i : Fin n) ↦ if i = i₀ then 1 / ((k : ℝ) + 1) else 0)
        atTop (𝓝 (0 : Fin n → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      by_cases hi : i = i₀
      · subst hi
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
      · simp [hi]
    exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto 0).comp hpi
  have hu_val : ∀ k : ℕ, (l0Pseudonorm ∘ u) k = 1 := by
    intro k
    have hne : ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    simp only [Function.comp_def, l0Pseudonorm_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [u, l0Scalar_of_ne_zero hne]
    · intro j _ hj
      simp [u, hj]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₀))
  have hlim1 : Tendsto (l0Pseudonorm ∘ u) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ (hu_val k).symm
  have hlim0 : Tendsto (l0Pseudonorm ∘ u) atTop (𝓝 0) := by
    simpa [l0Pseudonorm_zero] using hcont.tendsto.comp hu_lim
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

/-- For `n ≥ 1`, `‖·‖_0` is not locally Lipschitz continuous at `0`. -/
theorem not_locallyLipschitzAt_l0Pseudonorm_zero {n : ℕ} (hn : 0 < n) :
    ¬ IsLocallyLipschitzAt (l0Pseudonorm (n := n)) 0 :=
  fun hlip ↦ not_continuousAt_l0Pseudonorm_zero hn hlip.continuousAt

/-- Lower semicontinuity of the scalar counting function `|·|_0`. -/
theorem lowerSemicontinuous_l0Scalar : LowerSemicontinuous l0Scalar := by
  intro x y hy
  by_cases hy0 : y < 0
  · refine Filter.Eventually.of_forall fun z ↦ hy0.trans_le ?_
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [l0Scalar_of_ne_zero hz]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hy
      linarith
    have hy1 : y < 1 := by rwa [l0Scalar_of_ne_zero hx0] at hy
    filter_upwards [Metric.ball_mem_nhds x (abs_pos.2 hx0)] with z hz
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have hz0 : z ≠ 0 := by
      intro hz_eq
      rw [hz_eq, zero_sub, abs_neg] at hz
      exact lt_irrefl _ hz
    rwa [l0Scalar_of_ne_zero hz0]

/-- Lower semicontinuity of `l0Pseudonorm : ℝ^n → ℝ`. -/
theorem lowerSemicontinuous_l0Pseudonorm (n : ℕ) :
    LowerSemicontinuous (l0Pseudonorm (n := n)) :=
  lowerSemicontinuous_finset_sum Finset.univ fun i _ ↦
    lowerSemicontinuous_l0Scalar.comp (coordCLM n i).continuous

/-- Extended-real lower semicontinuity of `l0Pseudonorm`. -/
theorem lowerSemicontinuous_l0Pseudonorm_ereal (n : ℕ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (l0Pseudonorm x : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  cases a using EReal.rec with
  | bot =>
    have hempty : (fun x : EuclideanSpace ℝ (Fin n) ↦ (l0Pseudonorm x : EReal)) ⁻¹' Set.Iic ⊥ =
        ∅ := by
      ext x
      simp [EReal.coe_ne_bot]
    rw [hempty]
    exact isClosed_empty
  | top =>
    have huniv : (fun x : EuclideanSpace ℝ (Fin n) ↦ (l0Pseudonorm x : EReal)) ⁻¹' Set.Iic ⊤ =
        Set.univ := by
      ext x
      simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    have hcoe : (fun x : EuclideanSpace ℝ (Fin n) ↦ (l0Pseudonorm x : EReal)) ⁻¹'
        Set.Iic (r : EReal) =
        l0Pseudonorm ⁻¹' Set.Iic r := by
      ext x
      simp [EReal.coe_le_coe_iff]
    rw [hcoe]
    exact (lowerSemicontinuous_l0Pseudonorm n).isClosed_preimage r

/-- Properness of the extended-real `ℓ_0`-pseudonorm. -/
theorem isProper_l0Pseudonorm_ereal (n : ℕ) :
    IsProper (fun x : EuclideanSpace ℝ (Fin n) ↦ (l0Pseudonorm x : EReal)) :=
  ⟨⟨0, mem_effectiveDom_iff.2 (EReal.coe_lt_top _)⟩, fun _ ↦ EReal.coe_ne_bot _⟩

/-! ### Non-Lipschitz Counterexample Function and Constrained Program -/

/-- The nonsmooth objective `φ : ℝ → ℝ` from Section 4.1: `0` on `{0} ∪ {1 / (n + 1) | n : ℕ}`
and `1` everywhere else. -/
noncomputable def counterexPhi (t : ℝ) : ℝ := by
  classical
  exact if t = 0 ∨ ∃ n : ℕ, t = 1 / ((n : ℝ) + 1) then 0 else 1

/-- Definitional unfolding of `counterexPhi`. -/
theorem counterexPhi_def (t : ℝ) :
    counterexPhi t =
      @ite ℝ (t = 0 ∨ ∃ n : ℕ, t = 1 / ((n : ℝ) + 1))
        (@instDecidableOr _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 0 1 := rfl

@[simp]
theorem counterexPhi_zero : counterexPhi 0 = 0 := by
  classical
  simp [counterexPhi]

theorem counterexPhi_one_div_succ (n : ℕ) :
    counterexPhi (1 / ((n : ℝ) + 1)) = 0 := by
  classical
  exact ite_true_val (Or.inr ⟨n, rfl⟩)

theorem counterexPhi_one_div_nat {k : ℕ} (hk : k ≠ 0) :
    counterexPhi (1 / (k : ℝ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simpa [Nat.cast_succ] using counterexPhi_one_div_succ m

theorem counterexPhi_nonneg (t : ℝ) : 0 ≤ counterexPhi t := by
  classical
  unfold counterexPhi
  split_ifs <;> norm_num

private lemma counterexPhi_eq_one_of_mem_Ioo_zero {t : ℝ}
    (ht : t ∈ Set.Ioo (1 / 2 : ℝ) 2) (hne : t ≠ 1) : counterexPhi t = 1 := by
  classical
  unfold counterexPhi
  refine ite_false_val ?_
  rintro (rfl | ⟨k, hk⟩)
  · linarith [ht.1]
  · cases k with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_add, div_one] at hk
      exact hne hk
    | succ m =>
      have hge : (2 : ℝ) ≤ (m.succ : ℝ) + 1 := by
        rw [Nat.cast_succ]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hle : (1 : ℝ) / ((m.succ : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hge
      linarith [ht.1, hk]

private lemma counterexPhi_eq_one_of_mem_Ioo_succ (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 1)))
    (hne : t ≠ 1 / ((m : ℝ) + 2)) : counterexPhi t = 1 := by
  classical
  unfold counterexPhi
  refine ite_false_val ?_
  rintro (rfl | ⟨k, hk⟩)
  · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 3) := by positivity
    linarith [ht.1]
  · rw [hk] at ht
    have hlt1 : (k : ℝ) + 1 < (m : ℝ) + 3 :=
      (one_div_lt_one_div (by positivity) (by positivity)).1 ht.1
    have hlt2 : (m : ℝ) + 1 < (k : ℝ) + 1 :=
      (one_div_lt_one_div (by positivity) (by positivity)).1 ht.2
    have hk1 : k + 1 < m + 3 := by exact_mod_cast hlt1
    have hk2 : m + 1 < k + 1 := by exact_mod_cast hlt2
    have hkeq : k + 1 = m + 2 := by omega
    apply hne
    rw [hk]
    congr 1
    exact_mod_cast hkeq

/-- Lower semicontinuity of `counterexPhi : ℝ → ℝ`. -/
theorem lowerSemicontinuous_counterexPhi : LowerSemicontinuous counterexPhi := by
  classical
  intro t y hy
  by_cases h0 : t = 0 ∨ ∃ n : ℕ, t = 1 / ((n : ℝ) + 1)
  · have ht0 : counterexPhi t = 0 := ite_true_val h0
    rw [ht0] at hy
    exact Filter.Eventually.of_forall fun s ↦ hy.trans_le (counterexPhi_nonneg s)
  · have ht1 : counterexPhi t = 1 := ite_false_val h0
    rw [ht1] at hy
    push Not at h0
    rcases h0 with ⟨ht_ne0, ht_nen⟩
    rcases lt_or_gt_of_ne ht_ne0 with ht_neg | ht_pos
    · filter_upwards [IsOpen.mem_nhds isOpen_Iio ht_neg] with s hs
      have hs_eq : counterexPhi s = 1 := by
        refine ite_false_val ?_
        rintro (rfl | ⟨n, rfl⟩)
        · exact lt_irrefl _ hs
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact lt_irrefl _ (hs.trans hpos)
      rwa [hs_eq]
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos ht_pos)
      let F : Finset ℝ := Finset.image (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (Finset.range N)
      let S : Set ℝ := Set.Ioi (t / 2) \ (F : Set ℝ)
      have hS_open : IsOpen S := isOpen_Ioi.sdiff (Finset.finite_toSet F).isClosed
      have ht_mem : t ∈ S := by
        refine ⟨half_lt_self ht_pos, ?_⟩
        simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
          not_exists, not_and]
        intro n _ hn_eq
        exact ht_nen n hn_eq.symm
      filter_upwards [hS_open.mem_nhds ht_mem] with s hs
      have hs_eq : counterexPhi s = 1 := by
        refine ite_false_val ?_
        rintro (rfl | ⟨n, rfl⟩)
        · have hs1 : t / 2 < 0 := hs.1
          linarith
        · rcases lt_or_ge n N with hn | hn
          · apply hs.2
            rw [Finset.mem_coe, Finset.mem_image]
            exact ⟨n, Finset.mem_range.2 hn, rfl⟩
          · have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
              linarith
            have hs1 : t / 2 < 1 / ((n : ℝ) + 1) := hs.1
            linarith
      rwa [hs_eq]

/-- Extended-real lower semicontinuity of `counterexPhi`. -/
theorem lowerSemicontinuous_counterexPhi_ereal :
    LowerSemicontinuous (fun t : ℝ ↦ (counterexPhi t : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  cases a using EReal.rec with
  | bot =>
    have hempty : (fun t : ℝ ↦ (counterexPhi t : EReal)) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext t
      simp [EReal.coe_ne_bot]
    rw [hempty]
    exact isClosed_empty
  | top =>
    have huniv : (fun t : ℝ ↦ (counterexPhi t : EReal)) ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext t
      simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    have hcoe : (fun t : ℝ ↦ (counterexPhi t : EReal)) ⁻¹' Set.Iic (r : EReal) =
        counterexPhi ⁻¹' Set.Iic r := by
      ext t
      simp [EReal.coe_le_coe_iff]
    rw [hcoe]
    exact lowerSemicontinuous_counterexPhi.isClosed_preimage r

/-- Properness of the extended-real counterexample objective `counterexPhi`. -/
theorem isProper_counterexPhi_ereal :
    IsProper (fun t : ℝ ↦ (counterexPhi t : EReal)) :=
  ⟨⟨0, mem_effectiveDom_iff.2 (EReal.coe_lt_top _)⟩, fun _ ↦ EReal.coe_ne_bot _⟩

private lemma isolated_ball_counterexPhi (n : ℕ) :
    ∃ r > 0, ∀ y : ℝ, |y - 1 / ((n : ℝ) + 1)| < r →
      y ≠ 1 / ((n : ℝ) + 1) → counterexPhi y = 1 := by
  cases n with
  | zero =>
    refine ⟨1 / 2, by norm_num, fun y hy hne ↦ ?_⟩
    simp only [CharP.cast_eq_zero, zero_add, div_one] at hy hne
    rw [abs_sub_lt_iff] at hy
    exact counterexPhi_eq_one_of_mem_Ioo_zero ⟨by linarith, by linarith⟩ hne
  | succ m =>
    refine ⟨1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)), by positivity, fun y hy hne ↦ ?_⟩
    have hx_eq : (1 : ℝ) / (((m.succ : ℝ) + 1)) = 1 / ((m : ℝ) + 2) := by
      rw [Nat.cast_succ]
      ring
    rw [hx_eq] at hy hne
    rw [abs_sub_lt_iff] at hy
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlo : 1 / ((m : ℝ) + 3) < y := by
      have h1 : 1 / ((m : ℝ) + 3) =
          1 / ((m : ℝ) + 2) - 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
        field_simp
        ring
      linarith
    have hhi : y < 1 / ((m : ℝ) + 1) := by
      have h1 : 1 / ((m : ℝ) + 2) + 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) <
          1 / ((m : ℝ) + 1) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
    exact counterexPhi_eq_one_of_mem_Ioo_succ m ⟨hlo, hhi⟩ hne

/-- **Lemma 4.1 (a)** (`lemma:counterex`): for every `n ∈ ℕ`, the Fréchet subdifferential of
`counterexPhi` at `1 / (n + 1)` is all of `ℝ`. -/
theorem counterexPhi_frechetSubdiff_eq_univ (n : ℕ) :
    innerFrechetSubdiff (fun y : ℝ ↦ (counterexPhi y : EReal)) (1 / ((n : ℝ) + 1)) = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hiso⟩ := isolated_ball_counterexPhi n
  refine ⟨min r (1 / (|a| + 1)), lt_min hr (by positivity), fun y hy ↦ ?_⟩
  simp only [EReal.toReal_coe, Real.norm_eq_abs, EReal.coe_le_coe_iff]
  rw [Real.norm_eq_abs] at hy
  rcases eq_or_ne y (1 / ((n : ℝ) + 1)) with rfl | hne
  · simp
  · have hyr : |y - 1 / ((n : ℝ) + 1)| < r := lt_of_lt_of_le hy (min_le_left _ _)
    have hyd : |y - 1 / ((n : ℝ) + 1)| < 1 / (|a| + 1) := lt_of_lt_of_le hy (min_le_right _ _)
    rw [counterexPhi_one_div_succ n, hiso y hyr hne, zero_add]
    have hinner : ⟪a, y - 1 / ((n : ℝ) + 1)⟫_ℝ = (y - 1 / ((n : ℝ) + 1)) * a := rfl
    have hprod1 : (y - 1 / ((n : ℝ) + 1)) * a ≤ |a| * |y - 1 / ((n : ℝ) + 1)| := by
      rw [mul_comm]
      exact le_trans (le_abs_self _) (by rw [abs_mul])
    have hprod2 : |a| * |y - 1 / ((n : ℝ) + 1)| ≤ 1 := by
      have ha1 : (0 : ℝ) < |a| + 1 := by positivity
      calc |a| * |y - 1 / ((n : ℝ) + 1)|
          ≤ |a| * (1 / (|a| + 1)) := mul_le_mul_of_nonneg_left hyd.le (abs_nonneg a)
        _ = |a| / (|a| + 1) := by ring
        _ ≤ (|a| + 1) / (|a| + 1) := div_le_div_of_nonneg_right (by linarith) ha1.le
        _ = 1 := div_self ha1.ne'
    have heps_nn : 0 ≤ ε * |y - 1 / ((n : ℝ) + 1)| := mul_nonneg hε.le (abs_nonneg _)
    rw [hinner]
    linarith

/-- **Lemma 4.1 (a)** (`lemma:counterex`): for every `n ∈ ℕ`, the Mordukhovich limiting
subdifferential of `counterexPhi` at `1 / (n + 1)` is all of `ℝ`. -/
theorem counterexPhi_limitingSubdiff_eq_univ (n : ℕ) :
    innerLimitingSubdiff (fun y : ℝ ↦ (counterexPhi y : EReal)) (1 / ((n : ℝ) + 1)) = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  exact innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
    (by rw [counterexPhi_frechetSubdiff_eq_univ n]; trivial)

/-- The 1D constrained composite counterexample program `\eqref{eq:counterexProblem}`:
`min_{x ∈ ℝ} φ(x)` subject to `h_1(x) = x = 0`, `h_2(x) = x^2 = 0`. -/
noncomputable def counterexProgram : CompositeProgram 1 0 2 where
  f := fun _ ↦ 0
  φ := fun x ↦ counterexPhi (x 0)
  g := fun _ ↦ 0
  h := fun x ↦ WithLp.toLp 2 ![x 0, (x 0) ^ 2]

theorem contDiff_f_counterexProgram : ContDiff ℝ 1 counterexProgram.f :=
  contDiff_const

theorem contDiff_g_counterexProgram : ContDiff ℝ 1 counterexProgram.g :=
  contDiff_const

theorem contDiff_h_counterexProgram : ContDiff ℝ 1 counterexProgram.h := by
  rw [contDiff_euclideanSpace_iff]
  intro j
  fin_cases j
  · exact (coordCLM 1 0).contDiff
  · exact (coordCLM 1 0).contDiff.pow 2

private lemma hasGradientAt_counterex_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (basisVec 1 0) x := by
  have heq : toDual ℝ (EuclideanSpace ℝ (Fin 1)) (basisVec 1 0) = coordCLM 1 0 := by
    ext v
    simp [basisVec, coordCLM, PiLp.inner_apply]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact (coordCLM 1 0).hasFDerivAt

private lemma norm_basisVec_zero : ‖basisVec 1 0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  simp [basisVec]

/-- Full Mordukhovich limiting subdifferential of `counterexProgram.φ` at `x = (1 / (n + 1))`. -/
theorem counterexProgram_φ_limitingSubdiff_eq_univ (n : ℕ) :
    innerLimitingSubdiff (fun y : EuclideanSpace ℝ (Fin 1) ↦ (counterexProgram.φ y : EReal))
      (WithLp.toLp 2 ![1 / ((n : ℝ) + 1)]) = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ ?_
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hiso⟩ := isolated_ball_counterexPhi n
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / ((n : ℝ) + 1)]
  refine ⟨min r (1 / (‖v‖ + 1)), lt_min hr (by positivity), fun y hy ↦ ?_⟩
  simp only [EReal.toReal_coe, EReal.coe_le_coe_iff]
  change counterexPhi (y 0) ≥ counterexPhi (x₀ 0) + ⟪v, y - x₀⟫_ℝ - ε * ‖y - x₀‖
  have hx0_val : x₀ 0 = 1 / ((n : ℝ) + 1) := rfl
  rcases eq_or_ne (y 0) (1 / ((n : ℝ) + 1)) with hy0 | hy0
  · have hyx : y = x₀ := by
      ext i
      fin_cases i
      exact hy0.trans hx0_val.symm
    subst hyx
    simp
  · have hcoord_le : |y 0 - 1 / ((n : ℝ) + 1)| ≤ ‖y - x₀‖ := by
      simpa [x₀, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 0
    have hyr : |y 0 - 1 / ((n : ℝ) + 1)| < r :=
      lt_of_le_of_lt hcoord_le (lt_of_lt_of_le hy (min_le_left _ _))
    have hyd : ‖y - x₀‖ < 1 / (‖v‖ + 1) := lt_of_lt_of_le hy (min_le_right _ _)
    rw [hx0_val, counterexPhi_one_div_succ n, hiso (y 0) hyr hy0, zero_add]
    have hcs : ⟪v, y - x₀⟫_ℝ ≤ ‖v‖ * ‖y - x₀‖ := real_inner_le_norm v (y - x₀)
    have hprod2 : ‖v‖ * ‖y - x₀‖ ≤ 1 := by
      have hv1 : (0 : ℝ) < ‖v‖ + 1 := by positivity
      calc ‖v‖ * ‖y - x₀‖
          ≤ ‖v‖ * (1 / (‖v‖ + 1)) := mul_le_mul_of_nonneg_left hyd.le (norm_nonneg v)
        _ = ‖v‖ / (‖v‖ + 1) := by ring
        _ ≤ (‖v‖ + 1) / (‖v‖ + 1) := div_le_div_of_nonneg_right (by linarith) hv1.le
        _ = 1 := div_self hv1.ne'
    have heps_nn : 0 ≤ ε * ‖y - x₀‖ := mul_nonneg hε.le (norm_nonneg _)
    linarith

/-- The unique feasible point of `counterexProgram` is `x* = 0`. -/
theorem counterexProgram_isFeasible_iff {x : EuclideanSpace ℝ (Fin 1)} :
    counterexProgram.IsFeasible x ↔ x = 0 := by
  rw [CompositeProgram.isFeasible_iff]
  constructor
  · rintro ⟨_, hh⟩
    have h0 : counterexProgram.h x 0 = 0 := by rw [hh]; rfl
    change x 0 = 0 at h0
    ext i
    fin_cases i
    exact h0
  · rintro rfl
    refine ⟨fun i ↦ i.elim0, ?_⟩
    ext j
    fin_cases j <;> simp [counterexProgram]

/-- **Lemma 4.1 (b)** (`lemma:counterex`): PŁCQ holds at `x* = 0` for `counterexProgram` with
constant `ν = 1 / √2` and radius `δ = 1`. -/
theorem counterexProgram_hasPLCQ : counterexProgram.HasPLCQ 0 := by
  rw [CompositeProgram.hasPLCQ_iff]
  refine ⟨counterexProgram_isFeasible_iff.2 rfl, 1 / Real.sqrt 2, by positivity, 1, zero_lt_one,
    fun x _ ↦ ?_⟩
  obtain ⟨_, hgrad_phi⟩ := CompositeProgram.contDiff_and_hasGradientAt_infeasMeasure
    contDiff_g_counterexProgram contDiff_h_counterexProgram x
  have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ counterexProgram.h y 0)
      (basisVec 1 0) x :=
    hasGradientAt_counterex_coord0 x
  have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ counterexProgram.h y 1)
      ((2 * x 0) • basisVec 1 0) x := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    exact hasGradientAt_comp_real (k := fun s : ℝ ↦ s ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hp (hasGradientAt_counterex_coord0 x)
  have hphi_val : counterexProgram.infeasMeasure x =
      (1 / 2 : ℝ) * (x 0 ^ 2 + x 0 ^ 4) := by
    rw [CompositeProgram.infeasMeasure_apply]
    have hg0 : posPart (counterexProgram.g x) = 0 := by ext i; exact i.elim0
    have hh_sq : ‖counterexProgram.h x‖ ^ 2 = x 0 ^ 2 + x 0 ^ 4 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [counterexProgram, Fin.sum_univ_two]
      ring
    rw [hg0, norm_zero, zero_pow two_ne_zero, zero_add, hh_sq]
  have hgrad_val : gradient counterexProgram.infeasMeasure x =
      (x 0 + 2 * x 0 ^ 3) • basisVec 1 0 := by
    rw [hgrad_phi.gradient]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_two]
    rw [h0.gradient, h1.gradient]
    change x 0 • basisVec 1 0 + (x 0) ^ 2 • ((2 * x 0) • basisVec 1 0) =
      (x 0 + 2 * x 0 ^ 3) • basisVec 1 0
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hgrad_norm : ‖gradient counterexProgram.infeasMeasure x‖ = |x 0 + 2 * x 0 ^ 3| := by
    rw [hgrad_val, norm_smul, norm_basisVec_zero, mul_one, Real.norm_eq_abs]
  have hrhs_nn : 0 ≤ (1 / Real.sqrt 2) * ‖gradient counterexProgram.infeasMeasure x‖ := by
    positivity
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [hphi_val, hgrad_norm, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), sq_abs]
  have hineq : (1 / 2 : ℝ) * (x 0 ^ 2 + x 0 ^ 4) ≤ (1 / 2 : ℝ) * (x 0 + 2 * x 0 ^ 3) ^ 2 := by
    have hdiff : (1 / 2 : ℝ) * (x 0 + 2 * x 0 ^ 3) ^ 2 - (1 / 2 : ℝ) * (x 0 ^ 2 + x 0 ^ 4) =
        (3 / 2 : ℝ) * x 0 ^ 4 + 2 * x 0 ^ 6 := by ring
    have hnn : 0 ≤ (3 / 2 : ℝ) * x 0 ^ 4 + 2 * x 0 ^ 6 := by positivity
    linarith
  linarith

/-! ### Explicit SALM Sequence with Unbounded Multipliers -/

/-- Primal iterate sequence `x^k = 1 / k` for `k ≥ 1` (and `x^0 = 0`) in `ℝ^1`. -/
noncomputable def counterexPrimalSeq (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if k = 0 then 0 else WithLp.toLp 2 ![1 / (k : ℝ)]

/-- Penalty parameter sequence `ρ_k` generated by SALM on `counterexProgram` with `ρ_0 = 1`,
`τ = 1 / 2`, `γ = 2`, and `u^k ≡ 0`, `v^k ≡ 0`. -/
noncomputable def counterexRhoSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let r := counterexRhoSeq k
    if k = 0 ∨
      (‖counterexProgram.h (counterexPrimalSeq (k + 1))‖ ≤
          (1 / 2 : ℝ) * ‖counterexProgram.h (counterexPrimalSeq k)‖ ∧
        ‖vecMin (-counterexProgram.g (counterexPrimalSeq (k + 1))) ((r)⁻¹ • 0)‖ ≤
          (1 / 2 : ℝ) * ‖vecMin (-counterexProgram.g (counterexPrimalSeq k))
            ((counterexRhoSeq (k - 1))⁻¹ • 0)‖)
    then r else 2 * r

private lemma counterexRhoSeq_succ (k : ℕ) :
    counterexRhoSeq (k + 1) =
      if k = 0 ∨
        (‖counterexProgram.h (counterexPrimalSeq (k + 1))‖ ≤
            (1 / 2 : ℝ) * ‖counterexProgram.h (counterexPrimalSeq k)‖ ∧
          ‖vecMin (-counterexProgram.g (counterexPrimalSeq (k + 1)))
              ((counterexRhoSeq k)⁻¹ • 0)‖ ≤
            (1 / 2 : ℝ) * ‖vecMin (-counterexProgram.g (counterexPrimalSeq k))
              ((counterexRhoSeq (k - 1))⁻¹ • 0)‖)
      then counterexRhoSeq k else 2 * counterexRhoSeq k := by
  rw [counterexRhoSeq.eq_2]

/-- Equality multiplier sequence `μ^k` generated by SALM on `counterexProgram`. -/
noncomputable def counterexMuSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then 0 else counterexRhoSeq (k - 1) • counterexProgram.h (counterexPrimalSeq k)

private lemma norm_fin_zero_eq_zero (w : EuclideanSpace ℝ (Fin 0)) : ‖w‖ = 0 := by
  rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]
  simp

private lemma norm_sq_h_counterexPrimalSeq {k : ℕ} (hk : k ≠ 0) :
    ‖counterexProgram.h (counterexPrimalSeq k)‖ ^ 2 =
      (1 / (k : ℝ)) ^ 2 + (1 / (k : ℝ)) ^ 4 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [counterexProgram, counterexPrimalSeq, hk, Fin.sum_univ_two]
  ring

private lemma counterexRhoSeq_eq_one_of_le_two {k : ℕ} (hk : k ≤ 2) :
    counterexRhoSeq k = 1 := by
  rcases Nat.le_succ_iff.1 hk with hk1 | rfl
  · rcases Nat.le_succ_iff.1 hk1 with hk0 | rfl
    · obtain rfl := Nat.le_zero.1 hk0
      exact counterexRhoSeq.eq_1
    · rw [counterexRhoSeq.eq_2, counterexRhoSeq.eq_1]
      exact ite_true_val (Or.inl rfl)
  · have h1 : counterexRhoSeq 1 = 1 := by
      rw [counterexRhoSeq.eq_2, counterexRhoSeq.eq_1]
      exact ite_true_val (Or.inl rfl)
    have hnorm_h : ‖counterexProgram.h (counterexPrimalSeq 2)‖ ≤
        (1 / 2 : ℝ) * ‖counterexProgram.h (counterexPrimalSeq 1)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        norm_sq_h_counterexPrimalSeq (by norm_num), norm_sq_h_counterexPrimalSeq (by norm_num)]
      norm_num
    have hnorm_g : ‖vecMin (-counterexProgram.g (counterexPrimalSeq 2))
        ((counterexRhoSeq 1)⁻¹ • (0 : EuclideanSpace ℝ (Fin 0)))‖ ≤
        (1 / 2 : ℝ) * ‖vecMin (-counterexProgram.g (counterexPrimalSeq 1))
          ((counterexRhoSeq 0)⁻¹ • (0 : EuclideanSpace ℝ (Fin 0)))‖ := by
      rw [norm_fin_zero_eq_zero, norm_fin_zero_eq_zero, mul_zero]
    rw [counterexRhoSeq_succ 1, ite_true_val (Or.inr ⟨hnorm_h, hnorm_g⟩), h1]

private lemma counterexRhoSeq_succ_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    counterexRhoSeq (k + 1) = 2 * counterexRhoSeq k := by
  rw [counterexRhoSeq_succ k]
  refine ite_false_val ?_
  rintro (rfl | ⟨hnorm_h, _⟩)
  · omega
  · have hsq : ‖counterexProgram.h (counterexPrimalSeq (k + 1))‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖counterexProgram.h (counterexPrimalSeq k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_h 2
    rw [mul_pow, norm_sq_h_counterexPrimalSeq (Nat.add_one_ne_zero k),
      norm_sq_h_counterexPrimalSeq (by omega)] at hsq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    have hk1_cast : ((2 + m + 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
    have hk_cast : ((2 + m : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [hk1_cast, hk_cast] at hsq
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hdrop : 1 / ((m : ℝ) + 3) ^ 2 ≤
        (((m : ℝ) + 2) ^ 2 + 1) / (4 * ((m : ℝ) + 2) ^ 4) := by
      have hnonneg : 0 ≤ (1 / ((m : ℝ) + 3)) ^ 4 := by positivity
      have hrhs_eq : (1 / 2 : ℝ) ^ 2 * ((1 / ((m : ℝ) + 2)) ^ 2 + (1 / ((m : ℝ) + 2)) ^ 4) =
          (((m : ℝ) + 2) ^ 2 + 1) / (4 * ((m : ℝ) + 2) ^ 4) := by
        field_simp
        ring
      have hlhs_eq : (1 / ((m : ℝ) + 3)) ^ 2 = 1 / ((m : ℝ) + 3) ^ 2 := by field_simp
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hdrop
    have hpoly : 0 < 3 * (m : ℝ) ^ 4 + 22 * (m : ℝ) ^ 3 + 58 * (m : ℝ) ^ 2 +
        62 * (m : ℝ) + 19 := by positivity
    linarith

private lemma counterexRhoSeq_eq_pow {k : ℕ} (hk : 2 ≤ k) :
    counterexRhoSeq k = (2 : ℝ) ^ (k - 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction t with
  | zero => simp [counterexRhoSeq_eq_one_of_le_two]
  | succ t ih =>
    rw [← add_assoc, counterexRhoSeq_succ_of_two_le (by omega), ih, pow_succ']

/-- The explicit sequence `(counterexPrimalSeq, 0, counterexMuSeq, counterexRhoSeq)` is a valid
SALM iterate sequence for `counterexProgram`. -/
theorem counterexSALM_isSALMSequence :
    counterexProgram.IsSALMSequence 1 (-1) 1 (1 / 2) 2
      (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ 1 / ((k : ℝ) + 1))
      counterexPrimalSeq (fun _ ↦ 0) counterexMuSeq counterexRhoSeq := by
  rw [CompositeProgram.isSALMSequence_def]
  refine ⟨zero_lt_one, by norm_num, fun _ i ↦ i.elim0, fun _ j ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, fun i ↦ i.elim0,
    by rw [counterexRhoSeq.eq_1]; exact zero_lt_one, ⟨by norm_num, by norm_num⟩, by norm_num, ?_,
    fun _ i ↦ i.elim0, ?_, counterexRhoSeq_succ⟩
  · intro k
    rw [isEpsStationaryReal_iff]
    have hrho_pos : ∀ m : ℕ, 0 < counterexRhoSeq m := by
      intro m
      induction m with
      | zero => rw [counterexRhoSeq.eq_1]; exact zero_lt_one
      | succ m ih =>
        rw [counterexRhoSeq_succ]
        split_ifs
        · exact ih
        · exact mul_pos (by norm_num) ih
    refine ⟨0, ?_, by simp only [norm_zero, one_div, inv_nonneg]; positivity⟩
    rw [CompositeProgram.innerLimitingSubdiff_augLagrangian_eq
      contDiff_f_counterexProgram contDiff_g_counterexProgram contDiff_h_counterexProgram
      (hrho_pos k)]
    let w : EuclideanSpace ℝ (Fin 1) :=
      -(gradient counterexProgram.f (counterexPrimalSeq (k + 1)) +
        (∑ i : Fin 0, max 0 ((0 : EuclideanSpace ℝ (Fin 0)) i +
          counterexRhoSeq k * counterexProgram.g (counterexPrimalSeq (k + 1)) i) •
          gradient (fun y ↦ counterexProgram.g y i) (counterexPrimalSeq (k + 1))) +
        (∑ j : Fin 2, ((0 : EuclideanSpace ℝ (Fin 2)) j +
          counterexRhoSeq k * counterexProgram.h (counterexPrimalSeq (k + 1)) j) •
          gradient (fun y ↦ counterexProgram.h y j) (counterexPrimalSeq (k + 1))))
    refine ⟨w, ?_, by dsimp only [w]; abel⟩
    have hx_eq : counterexPrimalSeq (k + 1) = WithLp.toLp 2 ![1 / ((k : ℝ) + 1)] := by
      simp [counterexPrimalSeq, Nat.cast_succ]
    rw [hx_eq, counterexProgram_φ_limitingSubdiff_eq_univ k]
    trivial
  · intro k j
    simp [counterexMuSeq]

/-- The primal SALM iterates `counterexPrimalSeq` converge `φ`-attentively to `x* = 0`. -/
theorem counterexSALM_tendstoAttentive :
    TendstoAttentive (fun y : EuclideanSpace ℝ (Fin 1) ↦ (counterexProgram.φ y : EReal))
      counterexPrimalSeq 0 := by
  rw [tendstoAttentive_coe_iff]
  refine ⟨?_, ?_⟩
  · have hpi : Tendsto (fun (k : ℕ) (i : Fin 1) ↦ counterexPrimalSeq k i)
        atTop (𝓝 (0 : Fin 1 → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      have hev : (fun k : ℕ ↦ counterexPrimalSeq k 0) =ᶠ[atTop]
          fun k : ℕ ↦ 1 / ((k : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : k ≠ 0 := by omega
        simp [counterexPrimalSeq, hk0]
      exact tendsto_one_div_atTop_nhds_zero_nat.congr' hev.symm
    exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto 0).comp hpi
  · have hphi_zero : ∀ k : ℕ, counterexProgram.φ (counterexPrimalSeq k) = 0 := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [counterexProgram, counterexPrimalSeq]
      · simp only [counterexProgram, counterexPrimalSeq, hk, ↓reduceIte]
        exact counterexPhi_one_div_nat hk
    have hx0 : counterexProgram.φ 0 = 0 := by simp [counterexProgram]
    rw [hx0]
    exact tendsto_const_nhds.congr fun k ↦ (hphi_zero k).symm

private lemma two_pow_add_four_ge (t : ℕ) :
    ((t : ℝ) + 2) * ((t : ℝ) + 7) ≤ (2 : ℝ) ^ (t + 4) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.cast_succ, show t + 1 + 4 = (t + 4) + 1 by omega, pow_succ']
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith

/-- Despite PŁCQ holding at `x* = 0` and `φ`-attentive convergence `x^k →^φ 0`, the SALM
Lagrange multipliers diverge to infinity (`‖μ^k‖ → ∞`). -/
theorem counterexSALM_mu_unbounded :
    Tendsto (fun k : ℕ ↦ ‖counterexMuSeq k‖) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨T, hT⟩ := exists_nat_ge M
  refine ⟨T + 7, fun k hk ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have hk_eq : (T + 7) + t = (t + T) + 7 := by omega
  rw [hk_eq]
  have hne0 : (t + T) + 7 ≠ 0 := by omega
  have hsub1 : (t + T) + 7 - 1 = (t + T) + 6 := by omega
  have hmu_eq : counterexMuSeq ((t + T) + 7) =
      (2 : ℝ) ^ ((t + T) + 4) • counterexProgram.h (counterexPrimalSeq ((t + T) + 7)) := by
    simp only [counterexMuSeq, hne0, ↓reduceIte, hsub1]
    rw [counterexRhoSeq_eq_pow (by omega)]
    congr 2
  have hh_ge : (1 : ℝ) / (((t + T : ℕ) : ℝ) + 7) ≤
      ‖counterexProgram.h (counterexPrimalSeq ((t + T) + 7))‖ := by
    have hcoord := PiLp.norm_apply_le (counterexProgram.h (counterexPrimalSeq ((t + T) + 7))) 0
    have hval : counterexProgram.h (counterexPrimalSeq ((t + T) + 7)) 0 =
        1 / (((t + T : ℕ) : ℝ) + 7) := by
      simp [counterexProgram, counterexPrimalSeq, Nat.cast_add]
    rwa [hval, Real.norm_eq_abs, abs_of_pos (by positivity)] at hcoord
  rw [hmu_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow_ge := two_pow_add_four_ge (t + T)
  have hden_pos : (0 : ℝ) < ((t + T : ℕ) : ℝ) + 7 := by positivity
  have hdiv : ((t + T : ℕ) : ℝ) + 2 ≤
      (2 : ℝ) ^ (t + T + 4) * (1 / (((t + T : ℕ) : ℝ) + 7)) := by
    rw [mul_one_div, le_div_iff₀ hden_pos]
    exact hpow_ge
  have hmul : (2 : ℝ) ^ (t + T + 4) * (1 / (((t + T : ℕ) : ℝ) + 7)) ≤
      (2 : ℝ) ^ (t + T + 4) * ‖counterexProgram.h (counterexPrimalSeq ((t + T) + 7))‖ :=
    mul_le_mul_of_nonneg_left hh_ge (by positivity)
  have hT_real : (T : ℝ) ≤ ((t + T : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left T t
  linarith

end Papers.arxiv_2606_25567
