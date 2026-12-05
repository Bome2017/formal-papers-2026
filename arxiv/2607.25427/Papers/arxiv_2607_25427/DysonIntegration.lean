module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25427.VolterraInsertion

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Decoupled Simplex Integrals, Fubini Exchange, and Left Derivative for Linear NMQSD

Formalization of the decoupled Dyson double-simplex integral `dysonDecoupled`, pointwise norm and
Lipschitz estimates, continuity/measurability on off-diagonal simplex loci, Fubini-Tonelli exchange
(`dyson_fubini_eq`), the `insertNth`/`removeNth` integral partition identity
(`sum_orderedSimplexIntegral_removeNth_of_integrableOn`), and the left-variable derivative
(`tendsto_dysonDecoupled_left`) supporting `\eqref{eq:component_evolution}` in Appendix A of
Zhenning Cai and Quanhui Zhu, *A General First- and Second-Order Numerical Solver for
Non-Markovian Quantum State Diffusion* (`arXiv:2607.25427v1`).

## Main declarations

* `dysonIntegrand`, `dysonIntegrand_def`, `dysonDecoupled`, `dysonDecoupled_def`,
  `dysonDecoupled_diag_eq`, `dysonDecoupled_zero_right`, `dysonDecoupled_fubini_eq`.
* `continuousWithinAt_dysonIntegrand`, `aestronglyMeasurable_dyson_tau`,
  `aestronglyMeasurable_dyson_integral`.
* `tendsto_dysonDecoupled_left`, `dysonIntegrand_snoc_pairing_eq`,
  `sum_orderedSimplexIntegral_removeNth_of_integrableOn`,
  `orderedSimplexIntegral_succ_eq_iterated_of_integrableOn`, `dyson_fubini_eq`.

## Source correspondence & errata

Section 2.1 and Appendix A of `arXiv:2607.25427v1`. Source discrepancies: None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology VolterraCalculus intervalIntegral
open scoped BigOperators ComplexConjugate ENNReal Nat

namespace Papers.arxiv_2607_25427

section DysonIntegration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Joint time-ordered Dyson integrand pairing `stochOpList L r`, `stochOpList L τ`, and
`pairingOpList L P s'` with the conjugate noise product and bath correlation factor. -/
def dysonIntegrand [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m)
    (τ : Fin n → ℝ) (s' : Fin (2 * m) → ℝ) : H :=
  ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
    (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀

/-- Definitional unfolding of `dysonIntegrand`. -/
theorem dysonIntegrand_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m)
    (τ : Fin n → ℝ) (s' : Fin (2 * m) → ℝ) :
    dysonIntegrand L α z ψ₀ r P τ s' =
      ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
        (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀ := by
  unfold dysonIntegrand; rfl

/-- Decoupled double-simplex integral `D(u, v)` separating the stochastic simplex `Δ_n(u)` from
the pairing simplex `Δ_{2m}(v)`. -/
def dysonDecoupled [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n m : ℕ) (u v : ℝ) : H :=
  ∑ P : Pairing m, orderedSimplexIntegral n u fun τ ↦
    (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k σ n m P v τ

/-- Definitional unfolding of `dysonDecoupled`. -/
theorem dysonDecoupled_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n m : ℕ) (u v : ℝ) :
    dysonDecoupled L α z ψ₀ k σ n m u v =
      ∑ P : Pairing m, orderedSimplexIntegral n u fun τ ↦
        (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k σ n m P v τ := by
  unfold dysonDecoupled; rfl

/-- On the diagonal `u = v = t`, `dysonDecoupled` coincides with `dysonInsertedComponent`. -/
theorem dysonDecoupled_diag_eq [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n m : ℕ) (t : ℝ) :
    dysonDecoupled L α z ψ₀ k σ n m t t = dysonInsertedComponent L α z ψ₀ k σ n m t :=
  (dysonDecoupled_def L α z ψ₀ k σ n m t t).trans
    (dysonInsertedComponent_eq_kernel L α z ψ₀ k σ n m t).symm

/-- For `m = 0`, `dysonDecoupled` is independent of its second time argument `v`. -/
theorem dysonDecoupled_zero_right [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n : ℕ) (u v : ℝ) :
    dysonDecoupled L α z ψ₀ k σ n 0 u v = dysonDecoupled L α z ψ₀ k σ n 0 u u := by
  simp [dysonDecoupled_def, dysonKernel_def]

/-- Finiteness of Lebesgue measure restricted to `orderedSimplex d t`. -/
theorem isFiniteMeasure_orderedSimplex (d : ℕ) (t : ℝ) :
    IsFiniteMeasure (volume.restrict (orderedSimplex d t)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (orderedSimplex_subset_Icc d t)).trans_lt
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩

/-- Coordinates of any point in `orderedSimplex d t` lie in `[0, T]` when `t ≤ T`. -/
theorem mem_Icc_of_simplex {d : ℕ} {t T : ℝ} {x : Fin d → ℝ}
    (htT : t ≤ T) (hx : x ∈ orderedSimplex d t) (i : Fin d) : x i ∈ Icc 0 T :=
  ⟨(hx.1 i).le, (hx.2.1 i).le.trans htT⟩

/-- Continuity of the pair map `(x, u) ↦ Fin.snoc x u`. -/
theorem continuous_snoc_pair {d : ℕ} :
    Continuous (fun p : (Fin d → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (d + 1) → ℝ)) :=
  continuous_pi fun i ↦ by
    rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
    · simp_rw [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
    · simp_rw [Fin.snoc_last]; exact continuous_snd

private lemma aestronglyMeasurable_of_sdiff_null {α E : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {S bad : Set α} {f : α → E} (hS : MeasurableSet S)
    (hbad : MeasurableSet bad) (hnull : (μ.restrict S) bad = 0) (hc : ContinuousOn f (S \ bad)) :
    AEStronglyMeasurable f (μ.restrict S) := by
  have hSae : (S \ bad : Set α) =ᵐ[μ.restrict S] S := ae_eq_set.2
    ⟨by rw [sdiff_eq_empty.2 sdiff_subset, measure_empty],
      measure_mono_null (fun _ hx ↦ by by_contra hn; exact hx.2 ⟨hx.1, hn⟩) hnull⟩
  have hm := (by
      rw [Measure.restrict_restrict (hS.diff hbad), inter_eq_left.2 sdiff_subset] :
      μ.restrict (S \ bad) = (μ.restrict S).restrict (S \ bad)) ▸
    hc.aestronglyMeasurable (hS.diff hbad)
  rwa [Measure.restrict_congr_set hSae, Measure.restrict_restrict hS, inter_self] at hm

/-- The diagonal hyperplane `{(τ, x) | τ = x j}` has zero product Lebesgue measure. -/
theorem volume_prod_fst_eq_snd {d : ℕ} (j : Fin d) :
    (volume.prod volume) {p : ℝ × (Fin d → ℝ) | p.1 = p.2 j} = 0 := by
  have hm : MeasurableSet {p : ℝ × (Fin d → ℝ) | p.1 = p.2 j} :=
    (isClosed_eq (continuous_fst : Continuous fun p : ℝ × (Fin d → ℝ) ↦ p.1)
      ((continuous_apply j).comp continuous_snd)).measurableSet
  rw [Measure.measure_prod_null hm]; refine Eventually.of_forall fun τ ↦ ?_
  change volume {x : Fin d → ℝ | τ = x j} = 0
  simpa only [eq_comm] using volume_coord_eq_zero' j τ

private lemma norm_prod_conj_le {n : ℕ} {z : ℝ → ℂ} {τ : Fin n → ℝ} {T C_z : ℝ}
    (hCz : ∀ x ∈ Icc 0 T, ‖z x‖ ≤ C_z) (hτ : ∀ j, τ j ∈ Icc 0 T) :
    ‖∏ j : Fin n, starRingEnd ℂ (z (τ j))‖ ≤ C_z ^ n := by
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (g := fun _ ↦ C_z) (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
    rw [Complex.norm_conj]; exact hCz _ (hτ j)).trans_eq (by simp)

private lemma norm_dysonTimeOrder_le [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (τ : Fin n → ℝ)
    (P : Pairing m) (s' : Fin (2 * m) → ℝ) (c : ℂ) {T C_L C_α : ℝ}
    (hCL_nn : 0 ≤ C_L) (hCα_nn : 0 ≤ C_α) (hr : ∀ a, r a ∈ Icc 0 T) (hτ : ∀ j, τ j ∈ Icc 0 T)
    (hs' : ∀ i, s' i ∈ Icc 0 T) (hs'ord : ∀ i, i < P i → s' i ≤ s' (P i))
    (hCL : ∀ x ∈ Icc 0 T, ‖L x‖ ≤ C_L) (hCα : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α) :
    ‖((-1 : ℂ) ^ m * c * pairingBathFactor α P s') •
        (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀‖ ≤
      ‖c‖ * C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖ := by
  rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hbath := norm_pairingBathFactor_le α P s' fun i hiP ↦
    hCα (s' (P i)) (s' i) (hs' i).1 (hs'ord i hiP) (hs' (P i)).2
  have hnn : ∀ {xs : List (ℝ × (H →L[ℂ] H))}, 0 ≤ (xs.map fun q ↦ ‖q.2‖).prod :=
    fun {xs} ↦ List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
  have htime : ‖(timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀‖ ≤
      C_L ^ (k + n + 2 * m) * ‖ψ₀‖ := by
    refine (ContinuousLinearMap.le_opNorm _ ψ₀).trans
      (mul_le_mul_of_nonneg_right ((norm_timeOrder_clm_le _).trans ?_) (norm_nonneg ψ₀))
    simp only [List.map_append, List.prod_append]
    exact (mul_le_mul (mul_le_mul (norm_stochOpList_prod_le L r fun a ↦ hCL _ (hr a))
      (norm_stochOpList_prod_le L τ fun j ↦ hCL _ (hτ j)) hnn (pow_nonneg hCL_nn k))
      (norm_pairingOpList_prod_le L P s' fun i ↦ hCL _ (hs' i)) hnn
      (mul_nonneg (pow_nonneg hCL_nn k) (pow_nonneg hCL_nn n))).trans_eq (by ring)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hbath (norm_nonneg c)) htime (norm_nonneg _)
    (mul_nonneg (norm_nonneg c) (pow_nonneg hCα_nn m))).trans_eq (by ring)

/-- Continuity of `x ↦ dysonIntegrand L α z ψ₀ (r x) P (τ x) (s' x)` within `S` at `x₀` when the
pairing coordinates `s' x₀` are injective and disjoint from `r x₀` and `τ x₀`. -/
theorem continuousWithinAt_dysonIntegrand [CompleteSpace H] {X : Type*}
    [TopologicalSpace X] {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H)
    {k n m : ℕ} (P : Pairing m) (S : Set X) {T : ℝ}
    (r : X → Fin k → ℝ) (τ : X → Fin n → ℝ) (s' : X → Fin (2 * m) → ℝ) (x₀ : X) (hx₀ : x₀ ∈ S)
    (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) (hr_c : ∀ a, ContinuousWithinAt (fun x ↦ r x a) S x₀)
    (hτ_c : ∀ j, ContinuousWithinAt (fun x ↦ τ x j) S x₀)
    (hs'_c : ∀ i, ContinuousWithinAt (fun x ↦ s' x i) S x₀)
    (hr_m : ∀ x ∈ S, ∀ a, r x a ∈ Icc 0 T) (hτ_m : ∀ x ∈ S, ∀ j, τ x j ∈ Icc 0 T)
    (hs'_m : ∀ x ∈ S, ∀ i, s' x i ∈ Icc 0 T)
    (hs'_ord : ∀ x ∈ S, ∀ i, i < P i → s' x i ≤ s' x (P i)) (hinj : Function.Injective (s' x₀))
    (hne_r : ∀ a i, r x₀ a ≠ s' x₀ i) (hne_τ : ∀ j i, τ x₀ j ≠ s' x₀ i) :
    ContinuousWithinAt (fun x ↦ dysonIntegrand L α z ψ₀ (r x) P (τ x) (s' x)) S x₀ := by
  have hcoeff : ContinuousWithinAt (fun x ↦ (-1 : ℂ) ^ m *
      (∏ j : Fin n, starRingEnd ℂ (z (τ x j))) * pairingBathFactor α P (s' x)) S x₀ := by
    refine (continuousWithinAt_const.mul (tendsto_finsetProd Finset.univ fun j _ ↦
      Complex.continuous_conj.continuousWithinAt.comp
        ((hz (τ x₀ j) (hτ_m x₀ hx₀ j)).comp (f := fun x ↦ τ x j) (hτ_c j)
          fun x hx ↦ hτ_m x hx j) fun _ _ ↦ mem_univ _)).mul ?_
    simp_rw [pairingBathFactor_def]; refine tendsto_finsetProd _ fun i hi ↦ ?_
    have hiP := (Finset.mem_filter.1 hi).2
    exact (hα (s' x₀ (P i), s' x₀ i) ⟨(hs'_m x₀ hx₀ i).1, hs'_ord x₀ hx₀ i hiP⟩).comp
      (f := fun x ↦ (s' x (P i), s' x i)) ((hs'_c (P i)).prodMk (hs'_c i))
      fun x hx ↦ ⟨(hs'_m x hx i).1, hs'_ord x hx i hiP⟩
  let t₁ : Fin (k + n) → X → ℝ := fun u x ↦ Fin.append (r x) (τ x) u
  let t₂ : Fin (2 * m) → X → ℝ := fun i x ↦ s' x (Fin.rev i)
  let op₂ : Fin (2 * m) → ℝ → (H →L[ℂ] H) :=
    fun i u ↦ if Fin.rev i < P (Fin.rev i) then L u else ContinuousLinearMap.adjoint (L u)
  have hperm : ∀ x, (stochOpList L (r x) ++ stochOpList L (τ x) ++ pairingOpList L P (s' x)).Perm
      ((List.ofFn fun u ↦ (t₁ u x, L (t₁ u x))) ++
        (List.ofFn fun i ↦ (t₂ i x, op₂ i (t₂ i x)))) := fun x ↦ by
    rw [stochOpList_def, stochOpList_def, pairingOpList_def, list_ofFn_finRange_reverse,
      list_ofFn_finRange_reverse, list_ofFn_finRange_reverse]
    refine ((((Fin.revPerm (n := k)).ofFn_comp_perm (fun a ↦ (r x a, L (r x a)))).append
      ((Fin.revPerm (n := n)).ofFn_comp_perm (fun j ↦ (τ x j, L (τ x j))))).trans
      (List.Perm.of_eq ?_)).append (List.Perm.refl _)
    rw [← List.ofFn_fin_append]; congr 1; funext u
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) u <;> simp [t₁, Fin.append_left, Fin.append_right]
  refine hcoeff.smul ((continuousWithinAt_timeOrder_mixed L _ t₁ t₂ op₂ S (Icc 0 T) x₀ hx₀ hperm
    (Fin.addCases (fun a ↦ by simpa [t₁, Fin.append_left] using hr_c a)
      (fun j ↦ by simpa [t₁, Fin.append_right] using hτ_c j)) (fun i ↦ hs'_c (Fin.rev i))
    (fun x hx ↦ Fin.addCases (fun a ↦ by simpa [t₁, Fin.append_left] using hr_m x hx a)
      (fun j ↦ by simpa [t₁, Fin.append_right] using hτ_m x hx j))
    (fun x hx i ↦ hs'_m x hx _) hL (fun i ↦ by dsimp only [op₂]; split_ifs; exacts [hL,
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn hL]) (hinj.comp Fin.rev_injective)
    (Fin.addCases (fun a i h ↦ by simp only [t₁, t₂, Fin.append_left] at h; exact hne_r a _ h)
      (fun j i h ↦ by simp only [t₁, t₂, Fin.append_right] at h; exact hne_τ j _ h))).clm_apply
    continuousWithinAt_const)

private lemma norm_dysonKernel_sub_le [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m)
    {v₁ v₂ T C_L C_α : ℝ} (hv₁ : v₁ ∈ Icc 0 T) (hv₂ : v₂ ∈ Icc 0 T)
    {τ : Fin n → ℝ} (hτ : ∀ j : Fin n, τ j ∈ Icc 0 T) (hr : ∀ a, r a ∈ Icc 0 T)
    (hCL_nn : 0 ≤ C_L) (hCα_nn : 0 ≤ C_α) (hL_c : ContinuousOn L (Icc 0 T))
    (hα_c : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hCL : ∀ x ∈ Icc 0 T, ‖L x‖ ≤ C_L) (hCα : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α) :
    ‖dysonKernel L α ψ₀ k r n m P v₁ τ - dysonKernel L α ψ₀ k r n m P v₂ τ‖ ≤
      (C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖) *
        |v₁ ^ (2 * m) - v₂ ^ (2 * m)| / ((2 * m)! : ℝ) := by
  have hm_mem : max v₁ v₂ ∈ Icc 0 T := ⟨le_max_of_le_left hv₁.1, max_le hv₁.2 hv₂.2⟩
  have hint := integrableOn_dysonKernel_integrand L α ψ₀ r P hm_mem.1
    (hL_c.mono (Icc_subset_Icc_right hm_mem.2)) hα_c τ
  have haux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → max v₁ v₂ = b →
      ‖dysonKernel L α ψ₀ k r n m P b τ - dysonKernel L α ψ₀ k r n m P a τ‖ ≤
        (C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖) * (b ^ (2 * m) - a ^ (2 * m)) / ((2 * m)! : ℝ) :=
    fun {a b} ha hab hmx ↦ by
      have hsub : orderedSimplex (2 * m) a ⊆ orderedSimplex (2 * m) b :=
        fun _ hx ↦ ⟨hx.1, fun i ↦ (hx.2.1 i).trans_le hab, hx.2.2⟩
      let _ := isFiniteMeasure_orderedSimplex (2 * m) b
      have hvol : volume (orderedSimplex (2 * m) b) < ∞ := by
        rw [← Measure.restrict_apply_univ]; exact measure_lt_top _ _
      rw [dysonKernel_def, dysonKernel_def, orderedSimplexIntegral_def, orderedSimplexIntegral_def,
        ← setIntegral_sdiff (measurableSet_orderedSimplex (2 * m) a) (hmx ▸ hint) hsub]
      refine (norm_setIntegral_le_of_norm_le_const (C := C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖)
        ((measure_mono sdiff_subset).trans_lt hvol) fun s' hs' ↦ by
          simpa only [norm_one, one_mul, mul_one] using norm_dysonTimeOrder_le ψ₀ r τ P s' (1 : ℂ)
            hCL_nn hCα_nn hr hτ (fun i ↦ mem_Icc_of_simplex (hmx ▸ hm_mem.2) hs'.1 i)
            (fun _ hi ↦ (hs'.1.2.2 hi).le) hCL hCα).trans_eq ?_
      rw [Measure.real_def, measure_sdiff hsub
          (measurableSet_orderedSimplex _ a).nullMeasurableSet
          ((measure_mono hsub).trans_lt hvol).ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub) hvol.ne,
        volume_orderedSimplex_toReal _ (ha.trans hab), volume_orderedSimplex_toReal _ ha]; ring
  rcases le_total v₁ v₂ with hle | hge
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hv₁.1 hle _))]
    exact haux hv₁.1 hle (max_eq_right hle)
  · rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hv₂.1 hge _))]
    exact haux hv₂.1 hge (max_eq_left hge)

/-- Almost-everywhere strong measurability of `τ ↦ dysonIntegrand L α z ψ₀ r P τ s'` on
`orderedSimplex n t`. -/
theorem aestronglyMeasurable_dyson_tau [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (P : Pairing m) {t T : ℝ} (htT : t ≤ T)
    (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) (r : Fin k → ℝ) (hr : ∀ a, r a ∈ Icc 0 T)
    (s' : Fin (2 * m) → ℝ) (hs' : ∀ i, s' i ∈ Icc 0 T) (hs'_inj : Function.Injective s')
    (hs'_ord : ∀ i, i < P i → s' i ≤ s' (P i)) (hne : ∀ a i, r a ≠ s' i) :
    AEStronglyMeasurable (fun τ : Fin n → ℝ ↦ dysonIntegrand L α z ψ₀ r P τ s')
      (volume.restrict (orderedSimplex n t)) :=
  aestronglyMeasurable_of_sdiff_null (measurableSet_orderedSimplex n t)
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun i ↦
      (isClosed_eq (continuous_apply j) (continuous_const (y := s' i))).measurableSet)
    (nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans (measure_iUnion_null fun j ↦
      measure_iUnion_null fun i ↦ volume_coord_eq_zero' j (s' i)).le)) fun τ₀ hτ₀ ↦
    continuousWithinAt_dysonIntegrand ψ₀ P _ (fun _ ↦ r) id (fun _ ↦ s') τ₀ hτ₀ hL hα hz
      (fun _ ↦ continuousWithinAt_const) (fun j ↦ (continuous_apply j).continuousWithinAt)
      (fun _ ↦ continuousWithinAt_const) (fun _ _ ↦ hr) (fun _ hτ j ↦ mem_Icc_of_simplex htT hτ.1 j)
      (fun _ _ ↦ hs') (fun _ _ ↦ hs'_ord) hs'_inj hne
      fun j i h ↦ hτ₀.2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, h⟩⟩)

/-- Almost-everywhere strong measurability of the parametric simplex integral
`x ↦ orderedSimplexIntegral n t (fun τ ↦ dysonIntegrand L α z ψ₀ (r x) P τ (s' x))` on `S`. -/
theorem aestronglyMeasurable_dyson_integral [CompleteSpace H] {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [SFinite μ] {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H)
    {k n m : ℕ} (P : Pairing m) {t T : ℝ} (htT : t ≤ T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) {S : Set X} (hSm : MeasurableSet S)
    (r : X → Fin k → ℝ) (s' : X → Fin (2 * m) → ℝ) (hr_c : Continuous r) (hs'_c : Continuous s')
    (hr_m : ∀ x ∈ S, ∀ a, r x a ∈ Icc 0 T) (hs'_m : ∀ x ∈ S, ∀ i, s' x i ∈ Icc 0 T)
    (hs'_mono : ∀ x ∈ S, StrictMono (s' x)) (hnull_rs : ∀ a i, μ (S ∩ {x | r x a = s' x i}) = 0) :
    AEStronglyMeasurable (fun x : X ↦ orderedSimplexIntegral n t fun τ ↦
      dysonIntegrand L α z ψ₀ (r x) P τ (s' x)) (μ.restrict S) := by
  let S_p := S ×ˢ orderedSimplex n t
  let bad : Set (X × (Fin n → ℝ)) :=
    (⋃ (a : Fin k) (i : Fin (2 * m)), {q | r q.1 a = s' q.1 i}) ∪
      (⋃ (j : Fin n) (i : Fin (2 * m)), {q | q.2 j = s' q.1 i})
  have hbad_m : MeasurableSet bad :=
    (MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun i ↦ (isClosed_eq
      ((continuous_apply a).comp (hr_c.comp continuous_fst))
      ((continuous_apply i).comp (hs'_c.comp continuous_fst))).measurableSet).union
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun i ↦ (isClosed_eq
      ((continuous_apply j).comp continuous_snd)
      ((continuous_apply i).comp (hs'_c.comp continuous_fst))).measurableSet)
  have hbad_null : ((μ.prod volume).restrict S_p) bad = 0 := by
    rw [← Measure.prod_restrict]
    refine measure_union_null (measure_iUnion_null fun a ↦ measure_iUnion_null fun i ↦ ?_)
        (measure_iUnion_null fun j ↦ measure_iUnion_null fun i ↦ ?_)
    · have hm0 : MeasurableSet {x : X | r x a = s' x i} :=
        (isClosed_eq ((continuous_apply a).comp hr_c)
          ((continuous_apply i).comp hs'_c)).measurableSet
      rw [show {q : X × (Fin n → ℝ) | r q.1 a = s' q.1 i} = {x | r x a = s' x i} ×ˢ univ
        from ext fun _ ↦ by simp, Measure.prod_prod, Measure.restrict_apply hm0, inter_comm,
        hnull_rs a i, zero_mul]
    · have hm0 : MeasurableSet {q : X × (Fin n → ℝ) | q.2 j = s' q.1 i} := (isClosed_eq
        ((continuous_apply j).comp continuous_snd)
        ((continuous_apply i).comp (hs'_c.comp continuous_fst))).measurableSet
      rw [Measure.measure_prod_null hm0]; exact Eventually.of_forall fun x ↦ nonpos_iff_eq_zero.1
        ((Measure.restrict_le_self _).trans (volume_coord_eq_zero' j (s' x i)).le)
  have hmeas_prod := aestronglyMeasurable_of_sdiff_null
    (hSm.prod (measurableSet_orderedSimplex n t)) hbad_m hbad_null fun q₀ hq₀ ↦
      continuousWithinAt_dysonIntegrand ψ₀ P (S_p \ bad) (r ∘ Prod.fst) Prod.snd (s' ∘ Prod.fst)
      q₀ hq₀ hL hα hz
      (fun a ↦ ((continuous_apply a).comp (hr_c.comp continuous_fst)).continuousWithinAt)
      (fun j ↦ ((continuous_apply j).comp continuous_snd).continuousWithinAt)
      (fun i ↦ ((continuous_apply i).comp (hs'_c.comp continuous_fst)).continuousWithinAt)
      (fun q hq a ↦ hr_m q.1 hq.1.1 a) (fun q hq j ↦ mem_Icc_of_simplex htT hq.1.2 j)
      (fun q hq i ↦ hs'_m q.1 hq.1.1 i) (fun q hq i hiP ↦ (hs'_mono q.1 hq.1.1 hiP).le)
      (hs'_mono q₀.1 hq₀.1.1).injective
      (fun a i h ↦ hq₀.2 (Or.inl (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨i, h⟩⟩)))
      (fun j i h ↦ hq₀.2 (Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, h⟩⟩)))
  simp_rw [orderedSimplexIntegral_def]; rw [← Measure.prod_restrict] at hmeas_prod
  exact hmeas_prod.integral_prod_right'

private lemma orderedSimplexIntegral_succ_sub {n : ℕ} {u₁ u₂ T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hT : 0 ≤ T) (hu₁ : u₁ ∈ Icc 0 T) (hu₂ : u₂ ∈ Icc 0 T) {f : (Fin (n + 1) → ℝ) → E}
    (hf : ContinuousOn f (pi univ fun _ : Fin (n + 1) ↦ Icc 0 T)) :
    orderedSimplexIntegral (n + 1) u₂ f - orderedSimplexIntegral (n + 1) u₁ f =
      ∫ w in u₁..u₂, orderedSimplexIntegral n w (fun y ↦ f (Fin.snoc y w)) := by
  have hiter : ∀ u ∈ Icc 0 T, orderedSimplexIntegral (n + 1) u f =
      ∫ w in (0 : ℝ)..u, orderedSimplexIntegral n w (fun y ↦ f (Fin.snoc y w)) := fun u hu ↦
    orderedSimplexIntegral_succ_eq_iterated hu.1
      (hf.mono (pi_mono fun _ _ ↦ Icc_subset_Icc_right hu.2))
  have hsc := continuousOn_orderedSimplexIntegral_snoc hf
  rw [hiter u₂ hu₂, hiter u₁ hu₁, ← integral_add_adjacent_intervals
    (hsc.mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ hu₁)).intervalIntegrable
    (hsc.mono (uIcc_subset_Icc hu₁ hu₂)).intervalIntegrable, add_sub_cancel_left]

/-- Lifting a coordinatewise predicate `P` through `Fin.snoc x u`. -/
theorem forall_snoc {d : ℕ} {P : ℝ → Prop} {x : Fin d → ℝ} {u : ℝ}
    (hx : ∀ i, P (x i)) (hu : P u) (i : Fin (d + 1)) :
    P ((Fin.snoc x u : Fin (d + 1) → ℝ) i) := by
  rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl <;> simp [hx, hu]

private lemma integrableOn_dysonDecoupled_snoc [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k n' m : ℕ} (σ : Fin k → ℝ) (P : Pairing m)
    {v w T : ℝ} (hv : v ∈ Icc 0 T) (hw : w ∈ Icc 0 T)
    (hσT : ∀ a : Fin k, σ a ∈ Icc 0 T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    IntegrableOn (fun τ' : Fin n' → ℝ ↦
      (∏ j : Fin (n' + 1), starRingEnd ℂ (z ((Fin.snoc τ' w : Fin (n' + 1) → ℝ) j))) •
        dysonKernel L α ψ₀ k σ (n' + 1) m P v (Fin.snoc τ' w)) (orderedSimplex n' w) volume :=
  (((continuousOn_prod_dysonKernel ψ₀ σ P hv hσT hL hα hz (n := n' + 1)).comp
    (continuous_snoc_pair.comp (Continuous.prodMk_left w)).continuousOn fun _ hτ' j _ ↦
      forall_snoc (fun i ↦ ⟨(hτ' i (mem_univ i)).1, (hτ' i (mem_univ i)).2.trans hw.2⟩)
        hw j).integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set (orderedSimplex_subset_Icc n' w)

/-- Left-argument difference-quotient limit of `dysonDecoupled L α z ψ₀ k σ n m (t + h) (t + h) -
dysonDecoupled L α z ψ₀ k σ n m t (t + h)` as `h → 0` (`\eqref{eq:component_evolution}`). -/
theorem tendsto_dysonDecoupled_left [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k : ℕ} (σ : Fin k → ℝ) (n m : ℕ)
    {t T : ℝ} (ht : t ∈ Ioo 0 T) (hσ : ∀ a : Fin k, 0 ≤ σ a ∧ σ a ≤ t)
    (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (dysonDecoupled L α z ψ₀ k σ n m (t + h) (t + h) -
        dysonDecoupled L α z ψ₀ k σ n m t (t + h))) (𝓝[≠] 0)
      (𝓝 ((starRingEnd ℂ (z t)) •
        L t (dysonInsertedComponentInt L α z ψ₀ k σ ((n : ℤ) - 1) (m : ℤ) t))) := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  have hσT : ∀ a : Fin k, σ a ∈ Icc 0 T := fun a ↦ ⟨(hσ a).1, (hσ a).2.trans ht.2.le⟩
  cases n with
  | zero =>
    simp only [dysonInsertedComponentInt_of_neg_left _ _ _ _ _ _ _ _
      (by omega : ((0 : ℕ) : ℤ) - 1 < 0), map_zero, smul_zero]
    exact tendsto_const_nhds.congr fun _ ↦ by simp [dysonDecoupled_def]
  | succ n' =>
    rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by omega, dysonInsertedComponentInt_natCast]
    let fPv : ℝ → Pairing m → (Fin (n' + 1) → ℝ) → H := fun v P τ ↦
      (∏ j : Fin (n' + 1), starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k σ (n' + 1) m P v τ
    have hcont_v : ∀ {v : ℝ}, v ∈ Icc 0 T → ∀ P : Pairing m,
        ContinuousOn (fPv v P) (pi univ fun _ : Fin (n' + 1) ↦ Icc 0 T) :=
      fun hv P ↦ continuousOn_prod_dysonKernel ψ₀ σ P hv hσT hL hα hz
    let D := dysonDecoupled L α z ψ₀ k σ (n' + 1) m
    have hd_fixed : HasDerivAt (fun u ↦ D u t)
        ((starRingEnd ℂ (z t)) • L t (dysonInsertedComponent L α z ψ₀ k σ n' m t)) t := by
      refine (HasDerivAt.fun_sum fun P _ ↦ hasDerivAt_orderedSimplexIntegral ht.1 ht.2
        (hcont_v ⟨ht.1.le, ht.2.le⟩ P)).congr_deriv ?_
      rw [← dysonInsertedComponent_snoc_self L α z ψ₀ k σ n' m ht.1.le hσ
        (hL.mono (Icc_subset_Icc_right ht.2.le)) hα (hz.mono (Icc_subset_Icc_right ht.2.le)),
        dysonInsertedComponent_eq_kernel, Finset.smul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [orderedSimplexIntegral_def, orderedSimplexIntegral_def, ← MeasureTheory.integral_smul]
      refine setIntegral_congr_fun (measurableSet_orderedSimplex n' t) fun τ' _ ↦ ?_
      simp only [fPv, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, dysonKernel_snoc_eq,
        smul_smul]; rw [mul_comm (∏ j : Fin n', _), mul_comm]
    obtain ⟨C_L, C_α, C_z, hCL_nn, hCα_nn, hCz_nn, hCL, hCα, hCz⟩ := exists_dyson_bounds hT hL hα hz
    let C_K := C_α ^ m * C_L ^ (k + (n' + 1) + 2 * m) * ‖ψ₀‖
    let B_step : ℝ → ℝ := fun h ↦ (C_z ^ (n' + 1) *
      (C_K * |(t + h) ^ (2 * m) - t ^ (2 * m)| / ((2 * m)! : ℝ))) * T ^ n' / (n' ! : ℝ)
    let E : ℝ → ℝ := fun h ↦ (Fintype.card (Pairing m) : ℝ) * B_step h
    have hrem : Tendsto (fun h : ℝ ↦ h⁻¹ •
        ((D (t + h) (t + h) - D t (t + h)) - (D (t + h) t - D t t))) (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hE_lim : Tendsto E (𝓝[≠] 0) (𝓝 0) := ((show E 0 = 0 by simp [E, B_step]) ▸
        ((by fun_prop : Continuous E).continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, t + h ∈ Icc 0 T ∧ h ≠ 0 :=
        (((continuous_const.add continuous_id).continuousAt.eventually
          (show Icc 0 T ∈ 𝓝 (t + 0) by simpa using Icc_mem_nhds ht.1 ht.2)).filter_mono
          nhdsWithin_le_nhds).and self_mem_nhdsWithin
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hev.mono fun h ⟨hth, hne⟩ ↦ ?_) hE_lim
      have htIcc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hdiff_eq : (D (t + h) (t + h) - D t (t + h)) - (D (t + h) t - D t t) =
          ∑ P : Pairing m, ∫ w in t..(t + h),
            (orderedSimplexIntegral n' w (fun τ' ↦ fPv (t + h) P (Fin.snoc τ' w)) -
              orderedSimplexIntegral n' w (fun τ' ↦ fPv t P (Fin.snoc τ' w))) := by
        simp only [D, dysonDecoupled_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [orderedSimplexIntegral_succ_sub hT htIcc hth (hcont_v hth P),
          orderedSimplexIntegral_succ_sub hT htIcc hth (hcont_v htIcc P)]
        exact (intervalIntegral.integral_sub
          ((continuousOn_orderedSimplexIntegral_snoc (hcont_v hth P)).mono
            (uIcc_subset_Icc htIcc hth)).intervalIntegrable
          ((continuousOn_orderedSimplexIntegral_snoc (hcont_v htIcc P)).mono
            (uIcc_subset_Icc htIcc hth)).intervalIntegrable).symm
      have hP_le : ∀ P : Pairing m, ‖∫ w in t..(t + h),
          (orderedSimplexIntegral n' w (fun τ' ↦ fPv (t + h) P (Fin.snoc τ' w)) -
            orderedSimplexIntegral n' w (fun τ' ↦ fPv t P (Fin.snoc τ' w)))‖ ≤ B_step h * |h| :=
        fun P ↦ by
          refine (norm_integral_le_of_norm_le_const fun w hw ↦ ?_).trans_eq
            (by rw [show |(t + h) - t| = |h| by ring_nf])
          have hwI : w ∈ Icc 0 T := uIcc_subset_Icc htIcc hth (uIoc_subset_uIcc hw)
          rw [orderedSimplexIntegral_def, orderedSimplexIntegral_def, ← MeasureTheory.integral_sub
            (integrableOn_dysonDecoupled_snoc ψ₀ σ P hth hwI hσT hL hα hz).integrable
            (integrableOn_dysonDecoupled_snoc ψ₀ σ P htIcc hwI hσT hL hα hz).integrable,
            ← orderedSimplexIntegral_def]
          refine (norm_orderedSimplexIntegral_le (k := n')
            (C := C_z ^ (n' + 1) * (C_K * |(t + h) ^ (2 * m) - t ^ (2 * m)| / ((2 * m)! : ℝ)))
            hwI.1 fun τ' hτ' ↦ ?_).trans ?_
          · rw [← smul_sub, norm_smul]
            have hs := forall_snoc (fun i ↦ mem_Icc_of_simplex hwI.2 hτ' i) hwI
            exact mul_le_mul (norm_prod_conj_le hCz hs) (norm_dysonKernel_sub_le ψ₀ σ P hth htIcc hs
              hσT hCL_nn hCα_nn hL hα hCL hCα) (norm_nonneg _) (pow_nonneg hCz_nn (n' + 1))
          · dsimp only [B_step]; rw [mul_div_assoc, mul_div_assoc _ (T ^ n') _, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ hwI.1 hwI.2 n') (Nat.cast_nonneg _))
              (by positivity)
      have habs : 0 < |h| := abs_pos.2 hne
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv]
      calc |h|⁻¹ * ‖∑ P : Pairing m, _‖
          ≤ |h|⁻¹ * ((Fintype.card (Pairing m) : ℝ) * (B_step h * |h|)) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans
              ((Finset.sum_le_sum fun P _ ↦ hP_le P).trans_eq (by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))) (inv_nonneg.2 habs.le)
        _ = E h := by dsimp only [E]; field_simp [habs.ne']
    have hsum := ((hasDerivAt_iff_tendsto_slope_zero (𝕜 := ℝ)).1 hd_fixed).add hrem
    rw [add_zero] at hsum; exact hsum.congr fun h ↦ by rw [← smul_add]; congr 1; abel

/-- Pulling out the latest paired factor `-(L w)^† (α w (s'' l))` from a successor-level pairing
on `Fin.snoc s'' w` transfers `s'' l` into the coupling insertion tuple `Fin.snoc σ (s'' l)`. -/
theorem dysonIntegrand_snoc_pairing_eq [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} (ψ₀ : H) {k n m' : ℕ} (σ : Fin k → ℝ)
    (l : Fin (2 * m' + 1)) (Q : Pairing m') {τ : Fin n → ℝ} {s'' : Fin (2 * m' + 1) → ℝ}
    {w : ℝ} (hs''_mono : StrictMono s'') (hs''_w : ∀ i, s'' i < w)
    (hτ_w : ∀ j, τ j < w) (hσ_w : ∀ a, σ a < w)
    (hne_σ : ∀ i a, s'' i ≠ σ a) (hne_τ : ∀ i j, s'' i ≠ τ j) :
    ((-1 : ℂ) ^ (m' + 1) *
        pairingBathFactor α ((pairingSuccEquiv m').symm (l, Q)) (Fin.snoc s'' w)) •
      (timeOrder (stochOpList L σ ++ stochOpList L τ ++
        pairingOpList L ((pairingSuccEquiv m').symm (l, Q)) (Fin.snoc s'' w))) ψ₀ =
    -(ContinuousLinearMap.adjoint (L w)) ((α w (s'' l)) •
      ((-1 : ℂ) ^ m' * pairingBathFactor α Q (Fin.removeNth l s'')) •
        (timeOrder (stochOpList L (Fin.snoc σ (s'' l)) ++ stochOpList L τ ++
          pairingOpList L Q (Fin.removeNth l s''))) ψ₀) := by
  set P := (pairingSuccEquiv m').symm (l, Q); let rest := pairingOpList L Q (Fin.removeNth l s'')
  have hperm1 : (stochOpList L σ ++ stochOpList L τ ++ pairingOpList L P (Fin.snoc s'' w)).Perm
      ((w, ContinuousLinearMap.adjoint (L w)) ::
        (stochOpList L (Fin.snoc σ (s'' l)) ++ stochOpList L τ ++ rest)) := by
    have h1 := (List.Perm.refl (stochOpList L σ ++ stochOpList L τ)).append
      (pairingOpList_succ_perm L l Q s'' w)
    rw [stochOpList_snoc, List.cons_append, List.cons_append]
    exact h1.trans (by simpa only [List.append_assoc] using
      (List.perm_middle.trans (List.Perm.cons _ List.perm_middle) :
        ((stochOpList L σ ++ stochOpList L τ) ++
          ((w, ContinuousLinearMap.adjoint (L w)) :: (s'' l, L (s'' l)) :: rest)).Perm
          ((w, ContinuousLinearMap.adjoint (L w)) :: ((s'' l, L (s'' l)) ::
            ((stochOpList L σ ++ stochOpList L τ) ++ rest)))))
  have hmem : ∀ p ∈ stochOpList L (Fin.snoc σ (s'' l)) ++ stochOpList L τ ++ rest, p.1 < w := by
    intro p hp; rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · rw [stochOpList_snoc] at hp; rcases List.mem_cons.1 hp with rfl | hp'
        · exact hs''_w l
        · obtain ⟨a, rfl⟩ := mem_stochOpList L σ hp'; exact hσ_w a
      · obtain ⟨j, rfl⟩ := mem_stochOpList L τ hp; exact hτ_w j
    · obtain ⟨u, rfl⟩ := mem_pairingOpList L Q (Fin.removeNth l s'') hp
      exact hs''_w (l.succAbove u)
  have heq : ∀ p ∈ (w, ContinuousLinearMap.adjoint (L w)) ::
        (stochOpList L (Fin.snoc σ (s'' l)) ++ stochOpList L τ ++ rest),
      ∀ q ∈ (w, ContinuousLinearMap.adjoint (L w)) ::
        (stochOpList L (Fin.snoc σ (s'' l)) ++ stochOpList L τ ++ rest),
        p.1 = q.1 → p.2 = q.2 := fun p hp q hq hpq ↦ by
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd hpq.symm (hmem q hq').ne
    · exact absurd hpq (hmem p hp').ne
    · exact eq_snd_stochOpList_pairing L (Fin.snoc σ (s'' l)) τ Q (Fin.removeNth l s'')
        (hs''_mono.injective.comp Fin.succAbove_right_injective)
        (Fin.lastCases (fun i h ↦ hs''_mono.injective.ne (Fin.succAbove_ne l i).symm
          (by rw [Fin.snoc_last] at h; exact h))
          (fun a i h ↦ hne_σ (l.succAbove i) a (by rw [Fin.snoc_castSucc] at h; exact h.symm)))
        (fun j i h ↦ hne_τ (l.succAbove i) j h.symm) p hp' q hq' hpq
  rw [pairingBathFactor_succ, ← timeOrder_perm_of_eq_snd hperm1.symm heq,
    timeOrder_cons_of_le w _ _ fun p hp ↦ (hmem p hp).le]
  change ((-1 : ℂ) ^ (m' + 1) * (α w (s'' l) * pairingBathFactor α Q (Fin.removeNth l s''))) •
      ContinuousLinearMap.adjoint (L w) _ = -(ContinuousLinearMap.adjoint (L w)) _
  rw [pow_succ, (ContinuousLinearMap.adjoint (L w)).map_smul,
    (ContinuousLinearMap.adjoint (L w)).map_smul, ← neg_smul, smul_smul]; congr 1; ring

private lemma strictMono_insertNth_iff' {d : ℕ} (l : Fin (d + 1)) (τ : ℝ) (s : Fin d → ℝ) :
    StrictMono (l.insertNth τ s) ↔ StrictMono s ∧ (∀ j : Fin d, j.castSucc < l → s j < τ) ∧
      (∀ j : Fin d, l ≤ j.castSucc → τ < s j) := by
  refine ⟨fun h ↦ ⟨fun _ _ hab ↦ by simpa using h ((Fin.strictMono_succAbove l) hab),
    fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hs, hlt, hgt⟩ a b hab ↦ ?_⟩
  · have h' := h ((Fin.succAbove_of_castSucc_lt l j hj).symm ▸ hj)
    rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h'
  · have h' := h ((Fin.succAbove_of_le_castSucc l j hj).symm ▸ Fin.le_castSucc_iff.1 hj)
    rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h'
  · rcases eq_or_ne l a with rfl | ha <;> rcases eq_or_ne l b with rfl | hb
    · exact (lt_irrefl l hab).elim
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb.symm
      simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hgt j <|
        not_lt.1 fun h ↦ lt_asymm (by rwa [Fin.succAbove_of_castSucc_lt l j h] at hab) h
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha.symm
      simpa only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using hlt j <|
        not_le.1 fun h ↦ lt_asymm (by rwa [Fin.succAbove_of_le_castSucc l j h] at hab)
          (Fin.le_castSucc_iff.1 h)
    · obtain ⟨_, rfl⟩ := Fin.exists_succAbove_eq ha.symm
      obtain ⟨_, rfl⟩ := Fin.exists_succAbove_eq hb.symm
      simpa only [Fin.insertNth_apply_succAbove] using
        hs ((Fin.strictMono_succAbove l).lt_iff_lt.1 hab)

private lemma exists_insertNth_mem_orderedSimplex' {d : ℕ} {t τ : ℝ} {s : Fin d → ℝ}
    (hτ : τ ∈ Ioo 0 t) (hs : s ∈ orderedSimplex d t) (hne : ∀ j : Fin d, τ ≠ s j) :
    ∃ l : Fin (d + 1), l.insertNth τ s ∈ orderedSimplex (d + 1) t := by
  classical
  let F : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ s j < τ
  let l : Fin (d + 1) := ⟨F.card, Nat.lt_succ_of_le
    ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin d))⟩
  refine ⟨l, fun i ↦ ?_, fun i ↦ ?_, (strictMono_insertNth_iff' l τ s).2 ⟨hs.2.2, ?_, ?_⟩⟩
  · rcases eq_or_ne l i with rfl | hi; exacts [by simpa using hτ.1,
      by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi.symm; simpa using hs.1 j]
  · rcases eq_or_ne l i with rfl | hi; exacts [by simpa using hτ.2,
      by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi.symm; simpa using hs.2.1 j]
  · intro j hj; by_contra hnot
    exact (Nat.not_le_of_gt hj) ((Finset.card_le_card fun i hi ↦ Finset.mem_Iio.2
      (hs.2.2.lt_iff_lt.1 ((Finset.mem_filter.1 (show i ∈ F from hi)).2.trans_le
        (le_of_not_gt hnot)))).trans_eq (Fin.card_Iio j))
  · intro j hj; by_contra hnot
    have hle : Finset.Iic j ⊆ F := fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i,
      (hs.2.2.monotone (Finset.mem_Iic.1 hi)).trans_lt
        (lt_of_le_of_ne (le_of_not_gt hnot) (hne j).symm)⟩
    have hcard : (j : ℕ) + 1 ≤ F.card := (Fin.card_Iic j) ▸ Finset.card_le_card hle
    exact absurd (Nat.lt_of_succ_le hcard) (Nat.not_lt_of_ge (Fin.le_def.1 hj))

/-- Partitioning `orderedSimplex (d + 1) t` by the position of an extracted coordinate
transforms the `removeNth`-sum into the interval-simplex double integral over `(0, t) × Δ_d(t)`. -/
theorem sum_orderedSimplexIntegral_removeNth_of_integrableOn {d : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ht : 0 ≤ t) {G : (Fin d → ℝ) → ℝ → E}
    (hG : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ G p.2 p.1)
      (Ioo 0 t ×ˢ orderedSimplex d t) (volume.prod volume)) :
    ∑ l : Fin (d + 1),
        orderedSimplexIntegral (d + 1) t (fun r ↦ G (Fin.removeNth l r) (r l)) =
      ∫ τ in (0 : ℝ)..t, orderedSimplexIntegral d t (fun s ↦ G s τ) := by
  let e : Fin (d + 1) → ℝ × (Fin d → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) :=
    fun l ↦ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) l).symm
  have he_apply : ∀ (l : Fin (d + 1)) (p : ℝ × (Fin d → ℝ)), e l p = l.insertNth p.1 p.2 :=
    fun l ⟨τ, s⟩ ↦ by ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  let A : Fin (d + 1) → Set (ℝ × (Fin d → ℝ)) :=
    fun l ↦ {p : ℝ × (Fin d → ℝ) | l.insertNth p.1 p.2 ∈ orderedSimplex (d + 1) t}
  have hA_pre : ∀ l, A l = e l ⁻¹' orderedSimplex (d + 1) t := fun l ↦ by ext p; simp [A, he_apply]
  have hA_meas : ∀ l, MeasurableSet (A l) := fun l ↦
    (hA_pre l) ▸ (measurableSet_orderedSimplex (d + 1) t).preimage (e l).measurable
  have hA_disj : Pairwise (fun l₁ l₂ ↦ Disjoint (A l₁) (A l₂)) := by
    intro l₁ l₂ hne; wlog hl : l₁ < l₂ generalizing l₁ l₂
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hl) hne.symm)).symm
    rw [disjoint_left]; rintro ⟨τ, s⟩ h1 h2; let j : Fin d := l₂.pred (Fin.ne_zero_of_lt hl)
    exact lt_asymm (((strictMono_insertNth_iff' l₁ τ s).1 h1.2.2).2.2 j (Fin.le_castSucc_iff.2
      ((Fin.succ_pred l₂ _).symm ▸ hl))) (((strictMono_insertNth_iff' l₂ τ s).1 h2.2.2).2.1 j
      ((Fin.succ_pred l₂ _) ▸ j.castSucc_lt_succ))
  have hA_sub : ∀ l, A l ⊆ Ioo 0 t ×ˢ orderedSimplex d t := fun l ⟨τ, s⟩ hp ↦
    ⟨⟨by simpa using hp.1 l, by simpa using hp.2.1 l⟩, fun j ↦ by simpa using hp.1 (l.succAbove j),
      fun j ↦ by simpa using hp.2.1 (l.succAbove j), ((strictMono_insertNth_iff' l τ s).1 hp.2.2).1⟩
  have hae : (⋃ l : Fin (d + 1), A l) =ᵐ[volume.prod volume] Ioo 0 t ×ˢ orderedSimplex d t :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (iUnion_subset hA_sub), measure_empty],
      measure_mono_null (fun ⟨τ, s⟩ ⟨hpB, hpU⟩ ↦ by_contra fun hnot ↦
        let ⟨l, hl⟩ := exists_insertNth_mem_orderedSimplex' hpB.1 hpB.2 fun j hj ↦
          hnot (mem_iUnion.2 ⟨j, hj⟩)
        hpU (mem_iUnion.2 ⟨l, hl⟩)) (measure_iUnion_null fun j ↦ volume_prod_fst_eq_snd j)⟩
  have hterm : ∀ l : Fin (d + 1), orderedSimplexIntegral (d + 1) t
      (fun r ↦ G (Fin.removeNth l r) (r l)) = ∫ p in A l, G p.2 p.1 ∂(volume.prod volume) :=
    fun l ↦ by
      rw [orderedSimplexIntegral_def,
        ← (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ)
          l).symm.setIntegral_preimage_emb (e l).measurableEmbedding _ (orderedSimplex (d + 1) t),
        ← hA_pre l]
      exact setIntegral_congr_fun (hA_meas l) fun ⟨τ, s⟩ _ ↦ by
        rw [he_apply l (τ, s), Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  simp_rw [hterm]
  rw [← integral_iUnion_fintype hA_meas hA_disj fun l ↦ hG.mono_set (hA_sub l),
    setIntegral_congr_set hae, setIntegral_prod (fun p ↦ G p.2 p.1) hG,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le ht]; rfl

/-- Iterated interval-integral decomposition of `orderedSimplexIntegral (d + 1) v f` for any
Bochner-integrable `f` on `orderedSimplex (d + 1) v`. -/
theorem orderedSimplexIntegral_succ_eq_iterated_of_integrableOn {d : ℕ} {v : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hv : 0 ≤ v)
    {f : (Fin (d + 1) → ℝ) → E} (hf : IntegrableOn f (orderedSimplex (d + 1) v) volume) :
    IntervalIntegrable (fun w ↦ orderedSimplexIntegral d w (fun y ↦ f (Fin.snoc y w))) volume 0 v
      ∧ orderedSimplexIntegral (d + 1) v f =
        ∫ w in (0 : ℝ)..v, orderedSimplexIntegral d w (fun y ↦ f (Fin.snoc y w)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  have he_eq : ∀ p : ℝ × (Fin d → ℝ), e p = (Fin.snoc p.2 p.1 : Fin (d + 1) → ℝ) := fun ⟨w, y⟩ ↦ by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  let S : Set (ℝ × (Fin d → ℝ)) := e ⁻¹' orderedSimplex (d + 1) v
  have hSm : MeasurableSet S := (measurableSet_orderedSimplex (d + 1) v).preimage e.measurable
  have hf_ind : Integrable (S.indicator (fun p ↦ f (e p))) (volume.prod volume) :=
    (integrable_indicator_iff hSm).2 ((he_mp.integrableOn_comp_preimage e.measurableEmbedding).2 hf)
  have hinner : (fun w ↦ ∫ y, S.indicator (fun p ↦ f (e p)) (w, y)) =
      (Ioo 0 v).indicator (fun w ↦ orderedSimplexIntegral d w (fun y ↦ f (Fin.snoc y w))) := by
    ext w; by_cases hw : w ∈ Ioo 0 v
    · rw [indicator_of_mem hw, orderedSimplexIntegral_def,
        ← MeasureTheory.integral_indicator (measurableSet_orderedSimplex d w)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hmem : (w, y) ∈ S ↔ y ∈ orderedSimplex d w := by
        change e (w, y) ∈ orderedSimplex (d + 1) v ↔ _
        rw [he_eq]; exact (orderedSimplex_succ_snoc_iff (k := d)).trans (and_iff_left hw)
      by_cases hy : y ∈ orderedSimplex d w
      · simp only [indicator_of_mem (hmem.2 hy), indicator_of_mem hy, he_eq]
      · simp only [indicator_of_notMem (mt hmem.1 hy), indicator_of_notMem hy]
    · rw [indicator_of_notMem hw]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ indicator_of_notMem (fun hm ↦
        hw ((orderedSimplex_succ_snoc_iff (k := d)).1 (by simpa [S, he_eq] using hm)).2) _)
  refine ⟨?_, ?_⟩
  · have h1 := hf_ind.integral_prod_left
    rw [hinner, integrable_indicator_iff measurableSet_Ioo] at h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).2 (h1.congr_set_ae Ioo_ae_eq_Ioc.symm)
  · rw [orderedSimplexIntegral_def, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding f
      (orderedSimplex (d + 1) v), ← MeasureTheory.integral_indicator hSm, integral_prod _ hf_ind,
      hinner, MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hv]

/-- Coordinate hyperplane `{(x, s) | s i = c}` has zero `μ × volume` measure. -/
theorem volume_prod_snd_coord_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} (i : Fin d) (c : ℝ) :
    (μ.prod volume) {p : X × (Fin d → ℝ) | p.2 i = c} = 0 := by
  have hm : MeasurableSet {p : X × (Fin d → ℝ) | p.2 i = c} :=
    (measurableSet_singleton c).preimage ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.measure_prod_null hm]; refine Eventually.of_forall fun _ ↦ ?_
  change volume {s : Fin d → ℝ | s i = c} = 0; exact volume_coord_eq_zero' i c

/-- Pointwise norm bound on `dysonIntegrand` under uniform bounds `C_L, C_α, C_z`. -/
theorem norm_dysonIntegrand_le [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m)
    (τ : Fin n → ℝ) (s' : Fin (2 * m) → ℝ) {T C_L C_α C_z : ℝ} (hCL_nn : 0 ≤ C_L)
    (hCα_nn : 0 ≤ C_α) (hr : ∀ a, r a ∈ Icc 0 T) (hτ : ∀ j, τ j ∈ Icc 0 T)
    (hs' : ∀ i, s' i ∈ Icc 0 T) (hs'ord : ∀ i, i < P i → s' i ≤ s' (P i))
    (hCL : ∀ x ∈ Icc 0 T, ‖L x‖ ≤ C_L) (hCα : ∀ u v, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α)
    (hCz : ∀ x ∈ Icc 0 T, ‖z x‖ ≤ C_z) :
    ‖dysonIntegrand L α z ψ₀ r P τ s'‖ ≤ C_z ^ n * C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖ :=
  (norm_dysonTimeOrder_le ψ₀ r τ P s' _ hCL_nn hCα_nn hr hτ hs' hs'ord hCL hCα).trans <|
    by have hz_le := norm_prod_conj_le hCz hτ; gcongr

/-- Norm bound on the `τ`-simplex integral of `dysonIntegrand`. -/
theorem norm_orderedSimplex_dysonIntegrand_le [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m)
    (s' : Fin (2 * m) → ℝ) {t T C_L C_α C_z : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hCL_nn : 0 ≤ C_L)
    (hCα_nn : 0 ≤ C_α) (hCz_nn : 0 ≤ C_z) (hr : ∀ a, r a ∈ Icc 0 T)
    (hs' : ∀ i, s' i ∈ Icc 0 T) (hs'ord : ∀ i, i < P i → s' i ≤ s' (P i))
    (hCL : ∀ x ∈ Icc 0 T, ‖L x‖ ≤ C_L) (hCα : ∀ u v, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α)
    (hCz : ∀ x ∈ Icc 0 T, ‖z x‖ ≤ C_z) :
    ‖orderedSimplexIntegral n t fun τ ↦ dysonIntegrand L α z ψ₀ r P τ s'‖ ≤
      (C_z ^ n * C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖) * (T ^ n / (n ! : ℝ)) := by
  have hle := norm_orderedSimplexIntegral_le (k := n)
    (C := C_z ^ n * C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖) ht fun τ hτ ↦
      norm_dysonIntegrand_le ψ₀ r P τ s' hCL_nn hCα_nn hr (fun j ↦ mem_Icc_of_simplex htT hτ j)
        hs' hs'ord hCL hCα hCz
  rw [mul_div_assoc] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht htT n) (Nat.cast_nonneg _)) (by positivity))

/-- Joint product-measure integrability of `dysonIntegrand` on `Δ_n(u) × Δ_{2m}(v)`. -/
theorem integrableOn_dysonIntegrand_prod [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m)
    {u v T : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    Integrable (fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦ dysonIntegrand L α z ψ₀ r P q.1 q.2)
      ((volume.restrict (orderedSimplex n u)).prod
        (volume.restrict (orderedSimplex (2 * m) v))) := by
  rw [Measure.prod_restrict, ← IntegrableOn]
  exact (integrableOn_dysonIntegrand L α z ψ₀ k r n m P (le_max_of_le_left hu.1)
    (hL.mono (Icc_subset_Icc_right (max_le hu.2 hv.2))) hα
    (hz.mono (Icc_subset_Icc_right (max_le hu.2 hv.2)))).mono_set
    (prod_mono (fun _ hτ ↦ ⟨hτ.1, fun j ↦ (hτ.2.1 j).trans_le (le_max_left u v), hτ.2.2⟩)
      (fun _ hs' ↦ ⟨hs'.1, fun i ↦ (hs'.2.1 i).trans_le (le_max_right u v), hs'.2.2⟩))

/-- Fubini exchange swapping the `Δ_n(u)` and `Δ_{2m}(v)` simplex integrals of `dysonIntegrand`. -/
theorem dyson_fubini_eq [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m)
    {u v T : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    orderedSimplexIntegral n u (fun τ ↦
        (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k r n m P v τ) =
      orderedSimplexIntegral (2 * m) v fun s' ↦
        orderedSimplexIntegral n u fun τ ↦ dysonIntegrand L α z ψ₀ r P τ s' := by
  have hint := integrableOn_dysonIntegrand_prod ψ₀ r P hu hv hL hα hz (n := n)
  have hlhs : orderedSimplexIntegral n u (fun τ ↦ (∏ j : Fin n, starRingEnd ℂ (z (τ j))) •
        dysonKernel L α ψ₀ k r n m P v τ) =
      ∫ τ in orderedSimplex n u, ∫ s' in orderedSimplex (2 * m) v,
        dysonIntegrand L α z ψ₀ r P τ s' := by
    rw [orderedSimplexIntegral_def]; refine setIntegral_congr_fun (measurableSet_orderedSimplex n u)
      fun τ _ ↦ ?_
    rw [dysonKernel_def, orderedSimplexIntegral_def, ← MeasureTheory.integral_smul]
    refine setIntegral_congr_fun (measurableSet_orderedSimplex (2 * m) v) fun s' _ ↦ ?_
    dsimp only [dysonIntegrand]; rw [smul_smul]; congr 1; ring
  rw [hlhs, ← integral_prod _ hint, integral_prod_symm _ hint, orderedSimplexIntegral_def]; rfl

/-- Fubini-swapped representation of `dysonDecoupled L α z ψ₀ k σ n m u v`. -/
theorem dysonDecoupled_fubini_eq [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k : ℕ} (σ : Fin k → ℝ) (n m : ℕ)
    {u v T : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    dysonDecoupled L α z ψ₀ k σ n m u v =
      ∑ P : Pairing m, orderedSimplexIntegral (2 * m) v fun s' ↦
        orderedSimplexIntegral n u fun τ ↦ dysonIntegrand L α z ψ₀ σ P τ s' :=
  (dysonDecoupled_def L α z ψ₀ k σ n m u v).trans
    (Finset.sum_congr rfl fun P _ ↦ dyson_fubini_eq ψ₀ σ P hu hv hL hα hz)

end DysonIntegration

end Papers.arxiv_2607_25427
