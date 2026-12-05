module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14712.ClassicalMetrics
public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition

import Mathlib.Basic.Real.Basic

/-!
# Invariances, Equivariances, and Subcompositional Dominance

Formalizes `prop:invariances` (parts (i)–(v)) and the invariance-scope remark
(`rem:invariance-scope`) for softmax attention rows on the compositional simplex.

## Main declarations

* `softmaxLogits`, `softmaxLogits_add`, `softmaxLogits_inv_smul`: softmax parameterization
  $\mathcal{C}(e^\ell)$ mapping shared finite logit biases to perturbation and positive
  temperatures $\tau > 0$ to powering by $\tau^{-1}$.
* `dA_perturb_right`, `dAc_perturb_right`, `CAc_perturb_dim_three_value`,
  `CAc_eq_zero_of_dim_two`, `exists_CAc_perturb_ne`, `tendsto_perturb_softmax_single`,
  `not_forall_euclidDist_perturb_eq`, `not_forall_jsDiv_perturb_eq`,
  `not_forall_cosineSim_perturb_eq`, `exists_rhoA_perturb_ne`: shared-bias invariances and
  non-invariance counterexamples (`prop:invariances` (i)).
* `dA_temp_smul`, `dAc_temp_smul`, `CAc_temp_smul`, `dA_temp_le_iff`, `dA_temp_lt_iff`,
  `dA_temp_eq_iff`, `dAc_temp_le_iff`, `dAc_temp_lt_iff`, `dAc_temp_eq_iff`, `CAc_temp_le_iff`,
  `CAc_temp_lt_iff`, `CAc_temp_eq_iff`, `aitchisonTotalVar_temp_smul`, `rhoA_powering`,
  `rhoA_temp_smul`, `rhoA_aitchisonCenter_powering`, `exists_row_temp_rhoA_flip`: temperature
  equivariances, ranking and tie preservation, per-head cancellation in $\rho_A$, and row-dependent
  temperature counterexample (`prop:invariances` (ii)).
* `sink_coherence_dAc_CAc`, `exists_dA_sinkEmbed_ne`: sink coherence of $d_A^\perp$ and
  $C_A^\perp$ vs. non-invariance of full $d_A$ (`prop:invariances` (iii)).
* `subcompSubspace`, `subcompLift`, `subcompLift_clr_eq_starProjection`, `dA_subcomp_le`,
  `commonPosSupport`, `commonSupportSubcomp`, `dA_commonSupportSubcomp_le_of_subcomp_eq`:
  subcomposition CLR orthogonal projection, subcompositional dominance of $d_A$, and common
  positive-support hard-mask re-closure (`prop:invariances` (iv), `rem:invariance-scope`).
* `exists_subcomp_non_dominant`, `card_eq_two_eq_univ_of_dim_two`: simultaneous failure of
  subcompositional dominance for Euclidean distance, Jensen–Shannon divergence, and cosine
  dissimilarity in every dimension $D \ge 3$, and absence of proper two-part subcompositions at
  $D = 2$ (`prop:invariances` (v)).

## Source correspondence

Formalizes `prop:invariances` (`main.tex:177-185`, `appendix.tex:855-1325`) and
`rem:invariance-scope` (`appendix.tex:1327-1345`) in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open Filter Topology
open scoped InnerProductSpace

/-! ### Softmax parameterization -/

/-- Softmax map $\mathcal{C}(e^\ell) \in \mathcal{S}^D$ sending a finite logit vector
$\ell : \mathrm{Fin}\,D \to \mathbb{R}$ to its closed exponential composition. -/
noncomputable def softmaxLogits {D : ℕ} (hD : 1 ≤ D) (ℓ : Fin D → ℝ) : OpenSimplex D :=
  openClosure hD (fun i ↦ Real.exp (ℓ i)) (fun _ ↦ Real.exp_pos _)

/-- Definition of `softmaxLogits`. -/
theorem softmaxLogits_def {D : ℕ} (hD : 1 ≤ D) (ℓ : Fin D → ℝ) :
    softmaxLogits hD ℓ = openClosure hD (fun i ↦ Real.exp (ℓ i)) (fun _ ↦ Real.exp_pos _) := by
  rw [softmaxLogits]

/-- Coordinate formula for `softmaxLogits`. -/
@[simp]
theorem softmaxLogits_apply {D : ℕ} (hD : 1 ≤ D) (ℓ : Fin D → ℝ) (i : Fin D) :
    (softmaxLogits hD ℓ).1 i = Real.exp (ℓ i) / ∑ j, Real.exp (ℓ j) := by
  rw [softmaxLogits_def, openClosure_apply]

/-- `clr` of `softmaxLogits` centers the logit vector. -/
theorem clr_softmaxLogits_apply {D : ℕ} (hD : 1 ≤ D) (ℓ : Fin D → ℝ) (i : Fin D) :
    (clr (softmaxLogits hD ℓ)).1 i = ℓ i - (D : ℝ)⁻¹ * ∑ j, ℓ j := by
  rw [softmaxLogits_def, clr_openClosure]
  simp [Real.log_exp]

/-! ### Part (i): Shared finite logit bias and perturbation -/

/-- Shared finite logit bias acts as compositional perturbation (`prop:invariances` (i)):
$\mathcal{C}(e^{\ell + u}) = \mathcal{C}(e^\ell) \oplus \mathcal{C}(e^u)$. -/
theorem softmaxLogits_add {D : ℕ} (hD : 1 ≤ D) (ℓ u : Fin D → ℝ) :
    softmaxLogits hD (ℓ + u) = perturb (softmaxLogits hD ℓ) (softmaxLogits hD u) := by
  apply clr_injective
  rw [clr_perturb]
  ext i
  rw [Submodule.coe_add, PiLp.add_apply]
  simp only [clr_softmaxLogits_apply, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Right-perturbation invariance of $d_A$: $d_A(p \oplus c, q \oplus c) = d_A(p, q)$. -/
@[simp]
theorem dA_perturb_right {D : ℕ} (p q c : OpenSimplex D) :
    dA (perturb p c) (perturb q c) = dA p q := by
  rw [perturb_comm p c, perturb_comm q c, dA_perturb_left]

/-- Right-perturbation invariance of $d_A^\perp$:
$d_A^\perp(p \oplus c, q \oplus c) = d_A^\perp(p, q)$. -/
@[simp]
theorem dAc_perturb_right {D : ℕ} (hD : 2 ≤ D) (p q c : OpenSimplex D) :
    dAc hD (perturb p c) (perturb q c) = dAc hD p q := by
  rw [perturb_comm p c, perturb_comm q c, dAc_perturb]

/-- When $D = 2$, the content simplex has one part and $C_A^\perp$ vanishes identically
(`prop:invariances` (i)). -/
theorem CAc_eq_zero_of_dim_two (p : OpenSimplex 2) :
    CAc (by omega : 2 ≤ 2) p = 0 := by
  rw [CAc_eq_dA_uniform]
  exact dA_eq_zero_of_dim_one

/-- Exact witness value at $D = 3$ (`appendix.tex:1014-1025`): at $p = e_3$ and
$c = \mathcal{C}(1, 2, 1)$, $C_A^\perp(p) = 0$ while
$C_A^\perp(p \oplus c) = (\log 2) / \sqrt{2}$. -/
theorem CAc_perturb_dim_three_value :
    let p : OpenSimplex 3 := uniformComp 3 (by omega)
    let c : OpenSimplex 3 := openClosure (by omega) ![1, 2, 1] (by
      intro i; fin_cases i <;> norm_num)
    CAc (by omega) p = 0 ∧
      CAc (by omega) (perturb p c) = Real.log 2 / Real.sqrt 2 := by
  intro p c
  refine ⟨CAc_uniformComp (by omega), ?_⟩
  have hpc : perturb p c = c := uniform_perturb (by omega) c
  rw [hpc, CAc_def]
  have hc0 : contentIdx (by omega : 2 ≤ 3) 0 = 1 := Fin.ext (by simp)
  have hc1 : contentIdx (by omega : 2 ≤ 3) 1 = 2 := Fin.ext (by simp)
  have hc_drop : sinkDrop (by omega) c =
      openClosure (by omega) ![2, 1] (by intro j; fin_cases j <;> norm_num) := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, sinkDrop_apply, hc0, c, openClosure_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
        Matrix.head_cons]
      norm_num
    · simp only [Fin.mk_one, sinkDrop_apply, hc1, c, openClosure_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
        Matrix.head_cons]
      norm_num
  rw [hc_drop]
  have hsq : ‖(clr (openClosure (by omega : 1 ≤ 2) ![2, 1]
      (by intro j; fin_cases j <;> norm_num))).1‖ ^ 2 = (Real.log 2 / Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, clr_openClosure, clr_openClosure]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Real.log_one, add_zero, zero_sub]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hnn : 0 ≤ Real.log 2 / Real.sqrt 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (clr (openClosure (by omega : 1 ≤ 2) ![2, 1]
    (by intro j; fin_cases j <;> norm_num))).1]

/-- Non-invariance of $C_A^\perp$ under shared perturbations for every $D \ge 3$
(`prop:invariances` (i)). -/
theorem exists_CAc_perturb_ne {D : ℕ} (hD : 3 ≤ D) :
    ∃ p c : OpenSimplex D, CAc (by omega) (perturb p c) ≠ CAc (by omega) p := by
  let p : OpenSimplex D := uniformComp D (by omega)
  let cFun : Fin D → ℝ := fun i ↦ if i.1 = 1 then 2 else 1
  have hcPos : ∀ i : Fin D, 0 < cFun i := by
    intro i; dsimp [cFun]; split_ifs <;> norm_num
  let c : OpenSimplex D := openClosure (by omega) cFun hcPos
  refine ⟨p, c, ?_⟩
  rw [uniform_perturb (by omega) c, CAc_uniformComp (by omega)]
  intro h0
  rw [CAc_eq_zero_iff] at h0
  have h0_at_0 := congrArg (fun x : OpenSimplex (D - 1) ↦ x.1 ⟨0, by omega⟩) h0
  have h0_at_1 := congrArg (fun x : OpenSimplex (D - 1) ↦ x.1 ⟨1, by omega⟩) h0
  simp only [sinkDrop_apply, uniformComp_apply] at h0_at_0 h0_at_1
  have heq : c.1 (contentIdx (by omega) ⟨0, by omega⟩) / (1 - c.1 ⟨0, by omega⟩) =
      c.1 (contentIdx (by omega) ⟨1, by omega⟩) / (1 - c.1 ⟨0, by omega⟩) :=
    h0_at_0.trans h0_at_1.symm
  have hden : 1 - c.1 ⟨0, by omega⟩ ≠ 0 := (sub_pos.mpr (c.lt_one (by omega) _)).ne'
  have hc_eq : c.1 (contentIdx (by omega) ⟨0, by omega⟩) =
      c.1 (contentIdx (by omega) ⟨1, by omega⟩) :=
    (div_left_inj₀ hden).mp heq
  have hsum_pos : 0 < ∑ k : Fin D, cFun k :=
    Finset.sum_pos (fun k _ ↦ hcPos k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp only [c, openClosure_apply, cFun, val_contentIdx] at hc_eq
  have hc_num : (2 : ℝ) = 1 := (div_left_inj₀ hsum_pos.ne').mp (by simpa using hc_eq)
  norm_num at hc_num

/-- Standard basis vertex $\mathbf{e}_j \in \overline{\mathcal{S}}^D$. -/
noncomputable def basisClosedSimplex {D : ℕ} (j : Fin D) : ClosedSimplex D :=
  ⟨EuclideanSpace.single j 1,
    ⟨fun i ↦ by
      rw [PiLp.single_apply]
      split_ifs <;> norm_num,
     by simp [PiLp.single_apply]⟩⟩

/-- Coordinate formula for `basisClosedSimplex`. -/
@[simp]
theorem basisClosedSimplex_apply {D : ℕ} (j i : Fin D) :
    (basisClosedSimplex j).1 i = if i = j then 1 else 0 := by
  rw [basisClosedSimplex, PiLp.single_apply]

/-- Asymptotic concentration under spike bias $c_t = \mathcal{C}(e^{t \mathbf{e}_j})$
(`appendix.tex:1027-1036`): $p \oplus c_t \to \mathbf{e}_j$ in $\overline{\mathcal{S}}^D$ as
$t \to \infty$. -/
theorem tendsto_perturb_softmax_single {D : ℕ} (p : OpenSimplex D) (j : Fin D) :
    Tendsto
      (fun t : ℝ ↦ (perturb p (softmaxLogits p.one_le_dim (t • Pi.single j 1))).toClosedSimplex)
      atTop (𝓝 (basisClosedSimplex j)) := by
  rw [tendsto_subtype_rng]
  simp only [OpenSimplex.coe_toClosedSimplex]
  have hexp_neg : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hden_lim : Tendsto (fun t : ℝ ↦ p.1 j + (1 - p.1 j) * Real.exp (-t)) atTop (𝓝 (p.1 j)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp_neg)
  have hpi : Tendsto
      (fun t : ℝ ↦ fun i : Fin D ↦
        (perturb p (softmaxLogits p.one_le_dim (t • Pi.single j 1))).1 i)
      atTop (𝓝 (fun i : Fin D ↦ (basisClosedSimplex j).1 i)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hcoord : ∀ t : ℝ,
        (perturb p (softmaxLogits p.one_le_dim (t • Pi.single j 1))).1 i =
          (if i = j then p.1 j else p.1 i * Real.exp (-t)) /
            (p.1 j + (1 - p.1 j) * Real.exp (-t)) := by
      intro t
      have hZ : 0 < ∑ k : Fin D, Real.exp ((t • Pi.single j (1 : ℝ)) k) :=
        Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      have hterm : ∀ k : Fin D,
          p.1 k * Real.exp ((t • Pi.single j (1 : ℝ)) k) =
            Real.exp t * (if k = j then p.1 j else p.1 k * Real.exp (-t)) := by
        intro k
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hkj : k = j
        · subst hkj
          simp [mul_comm]
        · simp only [hkj, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
          have h1 : Real.exp t * Real.exp (-t) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linear_combination -p.1 k * h1
      have hsum_rest :
          (∑ k : Fin D, if k = j then p.1 j else p.1 k * Real.exp (-t)) =
            p.1 j + (1 - p.1 j) * Real.exp (-t) := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun k ↦ if k = j then p.1 j else p.1 k * Real.exp (-t)) (Finset.mem_univ j)
        rw [← hsplit]
        simp only [↓reduceIte]
        have herase : (∑ k ∈ Finset.univ.erase j,
            (if k = j then p.1 j else p.1 k * Real.exp (-t))) =
            (∑ k ∈ Finset.univ.erase j, p.1 k) * Real.exp (-t) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [(Finset.mem_erase.mp hk).1]
        have htot := Finset.add_sum_erase Finset.univ (fun k ↦ p.1 k) (Finset.mem_univ j)
        have h1sub : ∑ k ∈ Finset.univ.erase j, p.1 k = 1 - p.1 j := by
          linarith [p.sum_eq_one, htot]
        rw [herase, h1sub]
      rw [perturb_apply]
      simp_rw [softmaxLogits_apply, mul_div_assoc', ← Finset.sum_div]
      rw [div_div_div_cancel_right₀ hZ.ne', hterm i]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hsum_rest, mul_div_mul_left _ _ (Real.exp_pos t).ne']
    simp_rw [hcoord, basisClosedSimplex_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hlim := Tendsto.div (tendsto_const_nhds (x := p.1 i)) hden_lim (p.pos i).ne'
      rw [div_self (p.pos i).ne'] at hlim
      exact hlim
    · simp only [hij, ↓reduceIte]
      have hnum_lim : Tendsto (fun t : ℝ ↦ p.1 i * Real.exp (-t)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := p.1 i)).mul hexp_neg
      have hlim := Tendsto.div hnum_lim hden_lim (p.pos j).ne'
      rw [zero_div] at hlim
      exact hlim
  exact ((EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.continuousAt.tendsto.comp hpi).congr
    fun _ ↦ rfl

/-- Asymptotic collapse of Euclidean distance, Jensen–Shannon divergence, and cosine similarity
under the spike bias family $c_t = \mathcal{C}(e^{t \mathbf{e}_j})$ (`appendix.tex:1037-1044`). -/
theorem tendsto_classical_perturb_softmax_single {D : ℕ} (p q : OpenSimplex D) (j : Fin D) :
    let ct := fun t : ℝ ↦ softmaxLogits p.one_le_dim (t • Pi.single j 1)
    Tendsto (fun t ↦ euclidDist (perturb p (ct t)).1 (perturb q (ct t)).1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ jsDiv (perturb p (ct t)).toClosedSimplex
        (perturb q (ct t)).toClosedSimplex) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ cosineSim (perturb p (ct t)).1 (perturb q (ct t)).1) atTop (𝓝 1) := by
  intro ct
  have hp : Tendsto (fun t ↦ (perturb p (ct t)).toClosedSimplex) atTop
      (𝓝 (basisClosedSimplex j)) :=
    tendsto_perturb_softmax_single p j
  have hq : Tendsto (fun t ↦ (perturb q (ct t)).toClosedSimplex) atTop
      (𝓝 (basisClosedSimplex j)) := by
    have h1 : p.one_le_dim = q.one_le_dim := Subsingleton.elim _ _
    simpa [ct, h1] using tendsto_perturb_softmax_single q j
  have hpq : Tendsto (fun t ↦ ((perturb p (ct t)).toClosedSimplex,
      (perturb q (ct t)).toClosedSimplex)) atTop
      (𝓝 (basisClosedSimplex j, basisClosedSimplex j)) :=
    hp.prodMk_nhds hq
  have hp_val : Tendsto (fun t ↦ (perturb p (ct t)).1) atTop (𝓝 (basisClosedSimplex j).1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hp).congr
      fun t ↦ OpenSimplex.coe_toClosedSimplex _
  have hq_val : Tendsto (fun t ↦ (perturb q (ct t)).1) atTop (𝓝 (basisClosedSimplex j).1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hq).congr
      fun t ↦ OpenSimplex.coe_toClosedSimplex _
  refine ⟨?_, ?_, ?_⟩
  · have heuc : Tendsto (fun t ↦ euclidDist (perturb p (ct t)).1 (perturb q (ct t)).1) atTop
        (𝓝 (euclidDist (basisClosedSimplex j).1 (basisClosedSimplex j).1)) :=
      (continuous_euclidDist.continuousAt.tendsto.comp (hp_val.prodMk_nhds hq_val)).congr
        fun _ ↦ rfl
    rw [euclidDist_def, sub_self, norm_zero] at heuc
    exact heuc
  · have hjs : Tendsto (fun t ↦ jsDiv (perturb p (ct t)).toClosedSimplex
        (perturb q (ct t)).toClosedSimplex) atTop
        (𝓝 (jsDiv (basisClosedSimplex j) (basisClosedSimplex j))) :=
      (continuous_jsDiv.continuousAt.tendsto.comp hpq).congr fun _ ↦ rfl
    rw [jsDiv_self] at hjs
    exact hjs
  · have hcos : Tendsto (fun t ↦ cosineSim (perturb p (ct t)).1 (perturb q (ct t)).1) atTop
        (𝓝 (cosineSim (basisClosedSimplex j).1 (basisClosedSimplex j).1)) :=
      (continuous_cosineSim_closed.continuousAt.tendsto.comp hpq).congr fun t ↦ by
        simp only [Function.comp_apply, OpenSimplex.coe_toClosedSimplex]
    rw [cosineSim_self (basisClosedSimplex j).val_ne_zero] at hcos
    exact hcos

private lemma exists_distinct_openSimplex {D : ℕ} (hD : 2 ≤ D) :
    ∃ p q : OpenSimplex D, p ≠ q := by
  let v : Fin D → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  let p : OpenSimplex D := softmaxLogits (by omega) v
  let q : OpenSimplex D := uniformComp D (by omega)
  refine ⟨p, q, fun h ↦ ?_⟩
  have hclr := congrArg (fun x : OpenSimplex D ↦ (clr x).1 ⟨0, by omega⟩) h
  rw [clr_uniformComp, Submodule.coe_zero, PiLp.zero_apply] at hclr
  rw [clr_softmaxLogits_apply] at hclr
  have hsum : ∑ j : Fin D, v j = 1 := by
    rw [sum_fin_eq_zero_add_content hD]
    simp [v]
  simp only [v, ↓reduceIte, hsum, mul_one] at hclr
  have hDgt : (1 : ℝ) < D := by exact_mod_cast hD
  have hinv_lt : (D : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hDgt
  linarith

/-- Non-invariance of Euclidean distance under shared perturbations for every $D \ge 2$
(`prop:invariances` (i), `appendix.tex:1027-1048`). -/
theorem not_forall_euclidDist_perturb_eq {D : ℕ} (hD : 2 ≤ D) :
    ∃ p q c : OpenSimplex D, euclidDist (perturb p c).1 (perturb q c).1 ≠ euclidDist p.1 q.1 := by
  rcases exists_distinct_openSimplex hD with ⟨p, q, hpq⟩
  by_contra h_all
  push Not at h_all
  have hlim := (tendsto_classical_perturb_softmax_single p q ⟨0, by omega⟩).1
  have hconst : (fun t : ℝ ↦
      euclidDist (perturb p (softmaxLogits p.one_le_dim (t • Pi.single ⟨0, by omega⟩ 1))).1
        (perturb q (softmaxLogits p.one_le_dim (t • Pi.single ⟨0, by omega⟩ 1))).1) =
      fun _ ↦ euclidDist p.1 q.1 := by
    ext t; exact h_all p q _
  rw [hconst] at hlim
  have h0 : euclidDist p.1 q.1 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [euclidDist_def, norm_eq_zero, sub_eq_zero] at h0
  exact hpq (Subtype.ext h0)

/-- Non-invariance of Jensen–Shannon divergence under shared perturbations for every $D \ge 2$
(`prop:invariances` (i), `appendix.tex:1027-1048`). -/
theorem not_forall_jsDiv_perturb_eq {D : ℕ} (hD : 2 ≤ D) :
    ∃ p q c : OpenSimplex D,
      jsDiv (perturb p c).toClosedSimplex (perturb q c).toClosedSimplex ≠
        jsDiv p.toClosedSimplex q.toClosedSimplex := by
  rcases exists_distinct_openSimplex hD with ⟨p, q, hpq⟩
  by_contra h_all
  push Not at h_all
  have hlim := (tendsto_classical_perturb_softmax_single p q ⟨0, by omega⟩).2.1
  have hconst : (fun t : ℝ ↦
      jsDiv (perturb p (softmaxLogits p.one_le_dim (t • Pi.single ⟨0, by omega⟩ 1))).toClosedSimplex
        (perturb q (softmaxLogits p.one_le_dim (t • Pi.single ⟨0, by omega⟩ 1))).toClosedSimplex) =
      fun _ ↦ jsDiv p.toClosedSimplex q.toClosedSimplex := by
    ext t; exact h_all p q _
  rw [hconst] at hlim
  have h0 : jsDiv p.toClosedSimplex q.toClosedSimplex = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  exact hpq (OpenSimplex.toClosedSimplex_injective ((jsDiv_eq_zero_iff _ _).mp h0))

/-- Non-invariance of cosine similarity under shared perturbations for every $D \ge 2$
(`prop:invariances` (i), `appendix.tex:1027-1048`). -/
theorem not_forall_cosineSim_perturb_eq {D : ℕ} (hD : 2 ≤ D) :
    ∃ p q c : OpenSimplex D, cosineSim (perturb p c).1 (perturb q c).1 ≠ cosineSim p.1 q.1 := by
  rcases exists_distinct_openSimplex hD with ⟨p, q, hpq⟩
  by_contra h_all
  push Not at h_all
  have hlim := (tendsto_classical_perturb_softmax_single p q ⟨0, by omega⟩).2.2
  have hconst : (fun t : ℝ ↦
      cosineSim (perturb p (softmaxLogits p.one_le_dim (t • Pi.single ⟨0, by omega⟩ 1))).1
        (perturb q (softmaxLogits p.one_le_dim (t • Pi.single ⟨0, by omega⟩ 1))).1) =
      fun _ ↦ cosineSim p.1 q.1 := by
    ext t; exact h_all p q _
  rw [hconst] at hlim
  have h1 : cosineSim p.1 q.1 = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hcd : cosineDist p.toClosedSimplex.1 q.toClosedSimplex.1 = 0 := by
    simp [cosineDist_def, h1]
  exact hpq (OpenSimplex.toClosedSimplex_injective
    ((cosineDist_eq_zero_iff_closedSimplex _ _).mp hcd))

/-- Helper: nonzero vector in `sumZeroHyperplane D` for every `2 ≤ D`. -/
private noncomputable def witnessHyperplaneVec {D : ℕ} (hD : 2 ≤ D) : sumZeroHyperplane D :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1 - EuclideanSpace.single ⟨1, by omega⟩ 1, by
    rw [mem_sumZeroHyperplane_iff]
    simp [PiLp.sub_apply, Finset.sum_sub_distrib, PiLp.single_apply]⟩

private lemma witnessHyperplaneVec_ne_zero {D : ℕ} (hD : 2 ≤ D) :
    (witnessHyperplaneVec hD).1 ≠ 0 := by
  intro h0
  have hval := congrArg (fun x : EuclideanSpace ℝ (Fin D) ↦ x ⟨0, by omega⟩) h0
  simp [witnessHyperplaneVec, PiLp.sub_apply] at hval

private lemma rhoA_smul_witness {D : ℕ} {v : sumZeroHyperplane D} (hv : v.1 ≠ 0)
    {p q : OpenSimplex D} {a b : ℝ} (hp : clr p = a • v) (hq : clr q = b • v) :
    rhoA p q = (a * b) / (|a| * |b|) := by
  have hvn : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [rhoA_def, hp, hq]
  simp only [Submodule.coe_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq]
  have h1 : b * (a * ‖v.1‖ ^ 2) = (a * b) * (‖v.1‖ * ‖v.1‖) := by ring
  have h2 : |a| * ‖v.1‖ * (|b| * ‖v.1‖) = (|a| * |b|) * (‖v.1‖ * ‖v.1‖) := by ring
  rw [h1, h2, mul_div_mul_right _ _ (mul_ne_zero hvn hvn)]

private lemma ne_uniform_of_clr_smul {D : ℕ} {v : sumZeroHyperplane D} (hv : v.1 ≠ 0)
    {p : OpenSimplex D} {a : ℝ} (ha : a ≠ 0) (hp : clr p = a • v) :
    p ≠ uniformComp D p.one_le_dim := by
  intro hu
  have hc : (clr p).1 = 0 := by rw [hu, clr_uniformComp]; rfl
  rw [hp, Submodule.coe_smul, smul_eq_zero] at hc
  exact hv (hc.resolve_left ha)

/-- Non-invariance of $\rho_A$ under shared perturbations for every $D \ge 2$, with $\rho_A$
well-defined (all four compositions nonuniform) both before and after perturbation
(`prop:invariances` (i), `appendix.tex:1050-1064`). -/
theorem exists_rhoA_perturb_ne {D : ℕ} (hD : 2 ≤ D) :
    ∃ p q c : OpenSimplex D,
      p ≠ uniformComp D p.one_le_dim ∧
      q ≠ uniformComp D q.one_le_dim ∧
      perturb p c ≠ uniformComp D p.one_le_dim ∧
      perturb q c ≠ uniformComp D q.one_le_dim ∧
      rhoA (perturb p c) (perturb q c) ≠ rhoA p q ∧
      rhoA p q = -1 ∧
      rhoA (perturb p c) (perturb q c) = 1 := by
  have h1D : 1 ≤ D := by omega
  let v := witnessHyperplaneVec hD
  have hv : v.1 ≠ 0 := witnessHyperplaneVec_ne_zero hD
  let p : OpenSimplex D := (clrEquiv D h1D).symm ((1 : ℝ) • v)
  let q : OpenSimplex D := (clrEquiv D h1D).symm ((-1 : ℝ) • v)
  let c : OpenSimplex D := (clrEquiv D h1D).symm ((2 : ℝ) • v)
  have hp_clr : clr p = (1 : ℝ) • v := by
    rw [← clrEquiv_apply h1D]; exact (clrEquiv D h1D).apply_symm_apply _
  have hq_clr : clr q = (-1 : ℝ) • v := by
    rw [← clrEquiv_apply h1D]; exact (clrEquiv D h1D).apply_symm_apply _
  have hc_clr : clr c = (2 : ℝ) • v := by
    rw [← clrEquiv_apply h1D]; exact (clrEquiv D h1D).apply_symm_apply _
  have hpc_clr : clr (perturb p c) = (3 : ℝ) • v := by
    rw [clr_perturb, hp_clr, hc_clr, ← add_smul]
    norm_num
  have hqc_clr : clr (perturb q c) = (1 : ℝ) • v := by
    rw [clr_perturb, hq_clr, hc_clr, ← add_smul]
    norm_num
  have hr1 : rhoA p q = -1 := by
    rw [rhoA_smul_witness hv hp_clr hq_clr]
    norm_num
  have hr2 : rhoA (perturb p c) (perturb q c) = 1 := by
    rw [rhoA_smul_witness hv hpc_clr hqc_clr]
    norm_num
  refine ⟨p, q, c,
    ne_uniform_of_clr_smul hv (by norm_num) hp_clr,
    ne_uniform_of_clr_smul hv (by norm_num) hq_clr,
    ne_uniform_of_clr_smul hv (by norm_num) hpc_clr,
    ne_uniform_of_clr_smul hv (by norm_num) hqc_clr,
    by linarith, hr1, hr2⟩

/-! ### Part (ii): Temperature scaling, equivariance, and per-head invariance of $\rho_A$ -/

/-- Temperature $\tau > 0$ acts as compositional powering by $\tau^{-1}$ (`prop:invariances` (ii)):
$\mathcal{C}(e^{\ell / \tau}) = \tau^{-1} \odot \mathcal{C}(e^\ell)$. -/
theorem softmaxLogits_inv_smul {D : ℕ} (hD : 1 ≤ D) (τ : ℝ) (ℓ : Fin D → ℝ) :
    softmaxLogits hD (τ⁻¹ • ℓ) = powering τ⁻¹ (softmaxLogits hD ℓ) := by
  apply clr_injective
  rw [clr_powering]
  ext i
  rw [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
  simp only [clr_softmaxLogits_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Temperature equivariance of $d_A$ (`prop:invariances` (ii)). -/
theorem dA_temp_smul {D : ℕ} {τ : ℝ} (hτ : 0 < τ) (p q : OpenSimplex D) :
    dA (powering τ⁻¹ p) (powering τ⁻¹ q) = τ⁻¹ * dA p q := by
  rw [dA_powering, abs_of_pos (inv_pos.mpr hτ)]

/-- Temperature equivariance of $d_A^\perp$ (`prop:invariances` (ii)). -/
theorem dAc_temp_smul {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p q : OpenSimplex D) :
    dAc hD (powering τ⁻¹ p) (powering τ⁻¹ q) = τ⁻¹ * dAc hD p q := by
  rw [dAc_powering, abs_of_pos (inv_pos.mpr hτ)]

/-- Temperature equivariance of $C_A^\perp$ (`prop:invariances` (ii)). -/
theorem CAc_temp_smul {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p : OpenSimplex D) :
    CAc hD (powering τ⁻¹ p) = τ⁻¹ * CAc hD p := by
  rw [CAc_powering, abs_of_pos (inv_pos.mpr hτ)]

/-- Common positive temperature preserves weak $d_A$ rankings (`prop:invariances` (ii)). -/
theorem dA_temp_le_iff {D : ℕ} {τ : ℝ} (hτ : 0 < τ) (p₁ q₁ p₂ q₂ : OpenSimplex D) :
    dA (powering τ⁻¹ p₁) (powering τ⁻¹ q₁) ≤ dA (powering τ⁻¹ p₂) (powering τ⁻¹ q₂) ↔
      dA p₁ q₁ ≤ dA p₂ q₂ := by
  rw [dA_temp_smul hτ, dA_temp_smul hτ, mul_le_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves strict $d_A$ rankings (`prop:invariances` (ii)). -/
theorem dA_temp_lt_iff {D : ℕ} {τ : ℝ} (hτ : 0 < τ) (p₁ q₁ p₂ q₂ : OpenSimplex D) :
    dA (powering τ⁻¹ p₁) (powering τ⁻¹ q₁) < dA (powering τ⁻¹ p₂) (powering τ⁻¹ q₂) ↔
      dA p₁ q₁ < dA p₂ q₂ := by
  rw [dA_temp_smul hτ, dA_temp_smul hτ, mul_lt_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves $d_A$ ties (`prop:invariances` (ii)). -/
theorem dA_temp_eq_iff {D : ℕ} {τ : ℝ} (hτ : 0 < τ) (p₁ q₁ p₂ q₂ : OpenSimplex D) :
    dA (powering τ⁻¹ p₁) (powering τ⁻¹ q₁) = dA (powering τ⁻¹ p₂) (powering τ⁻¹ q₂) ↔
      dA p₁ q₁ = dA p₂ q₂ := by
  rw [dA_temp_smul hτ, dA_temp_smul hτ, mul_right_inj' (inv_pos.mpr hτ).ne']

/-- Common positive temperature preserves weak $d_A^\perp$ rankings (`prop:invariances` (ii)). -/
theorem dAc_temp_le_iff {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p₁ q₁ p₂ q₂ : OpenSimplex D) :
    dAc hD (powering τ⁻¹ p₁) (powering τ⁻¹ q₁) ≤ dAc hD (powering τ⁻¹ p₂) (powering τ⁻¹ q₂) ↔
      dAc hD p₁ q₁ ≤ dAc hD p₂ q₂ := by
  rw [dAc_temp_smul hD hτ, dAc_temp_smul hD hτ, mul_le_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves strict $d_A^\perp$ rankings (`prop:invariances` (ii)). -/
theorem dAc_temp_lt_iff {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p₁ q₁ p₂ q₂ : OpenSimplex D) :
    dAc hD (powering τ⁻¹ p₁) (powering τ⁻¹ q₁) < dAc hD (powering τ⁻¹ p₂) (powering τ⁻¹ q₂) ↔
      dAc hD p₁ q₁ < dAc hD p₂ q₂ := by
  rw [dAc_temp_smul hD hτ, dAc_temp_smul hD hτ, mul_lt_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves $d_A^\perp$ ties (`prop:invariances` (ii)). -/
theorem dAc_temp_eq_iff {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p₁ q₁ p₂ q₂ : OpenSimplex D) :
    dAc hD (powering τ⁻¹ p₁) (powering τ⁻¹ q₁) = dAc hD (powering τ⁻¹ p₂) (powering τ⁻¹ q₂) ↔
      dAc hD p₁ q₁ = dAc hD p₂ q₂ := by
  rw [dAc_temp_smul hD hτ, dAc_temp_smul hD hτ, mul_right_inj' (inv_pos.mpr hτ).ne']

/-- Common positive temperature preserves weak $C_A^\perp$ rankings (`prop:invariances` (ii)). -/
theorem CAc_temp_le_iff {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p q : OpenSimplex D) :
    CAc hD (powering τ⁻¹ p) ≤ CAc hD (powering τ⁻¹ q) ↔ CAc hD p ≤ CAc hD q := by
  rw [CAc_temp_smul hD hτ, CAc_temp_smul hD hτ, mul_le_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves strict $C_A^\perp$ rankings (`prop:invariances` (ii)). -/
theorem CAc_temp_lt_iff {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p q : OpenSimplex D) :
    CAc hD (powering τ⁻¹ p) < CAc hD (powering τ⁻¹ q) ↔ CAc hD p < CAc hD q := by
  rw [CAc_temp_smul hD hτ, CAc_temp_smul hD hτ, mul_lt_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves $C_A^\perp$ ties (`prop:invariances` (ii)). -/
theorem CAc_temp_eq_iff {D : ℕ} (hD : 2 ≤ D) {τ : ℝ} (hτ : 0 < τ) (p q : OpenSimplex D) :
    CAc hD (powering τ⁻¹ p) = CAc hD (powering τ⁻¹ q) ↔ CAc hD p = CAc hD q := by
  rw [CAc_temp_smul hD hτ, CAc_temp_smul hD hτ, mul_right_inj' (inv_pos.mpr hτ).ne']

/-- Total Aitchison variance scales by $\tau^{-2}$ under a common temperature $\tau$, with the
center recomputed after powering (`prop:invariances` (ii)). -/
theorem aitchisonTotalVar_temp_smul {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℝ) (P : ι → OpenSimplex D) :
    aitchisonTotalVar (fun t ↦ powering τ⁻¹ (P t)) = (τ ^ 2)⁻¹ * aitchisonTotalVar P := by
  rw [aitchisonTotalVar_powering, inv_pow]

/-- Separate positive temperatures cancel in $\rho_A$ (`prop:invariances` (ii),
`appendix.tex:904-909`). -/
theorem rhoA_powering {D : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p q : OpenSimplex D) :
    rhoA (powering α p) (powering β q) = rhoA p q := by
  rw [rhoA_def, rhoA_def, clr_powering, clr_powering]
  simp only [Submodule.coe_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_smul, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ]
  have hnum : β * (α * ⟪(clr p).1, (clr q).1⟫_ℝ) = (α * β) * ⟪(clr p).1, (clr q).1⟫_ℝ := by ring
  have hden : α * ‖(clr p).1‖ * (β * ‖(clr q).1‖) = (α * β) * (‖(clr p).1‖ * ‖(clr q).1‖) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_pos hα hβ).ne']

/-- Separate positive temperatures $\tau_1, \tau_2 > 0$ preserve non-uniformity and cancel in
$\rho_A$ (`prop:invariances` (ii), `appendix.tex:904-909`). -/
theorem rhoA_temp_smul {D : ℕ} {p q : OpenSimplex D}
    (hp : p ≠ uniformComp D p.one_le_dim) (hq : q ≠ uniformComp D q.one_le_dim)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    powering τ₁⁻¹ p ≠ uniformComp D p.one_le_dim ∧
      powering τ₂⁻¹ q ≠ uniformComp D q.one_le_dim ∧
      rhoA (powering τ₁⁻¹ p) (powering τ₂⁻¹ q) = rhoA p q := by
  have hp' : powering τ₁⁻¹ p ≠ uniformComp D p.one_le_dim := fun hu ↦
    hp (clr_injective (by
      have hc := congrArg clr hu
      rw [clr_powering, clr_uniformComp, smul_eq_zero] at hc
      rw [clr_uniformComp]; exact hc.resolve_left (inv_ne_zero hτ₁.ne')))
  have hq' : powering τ₂⁻¹ q ≠ uniformComp D q.one_le_dim := fun hu ↦
    hq (clr_injective (by
      have hc := congrArg clr hu
      rw [clr_powering, clr_uniformComp, smul_eq_zero] at hc
      rw [clr_uniformComp]; exact hc.resolve_left (inv_ne_zero hτ₂.ne')))
  exact ⟨hp', hq', rhoA_powering (inv_pos.mpr hτ₁) (inv_pos.mpr hτ₂) p q⟩

/-- Separate positive per-head exponents preserve nonuniformity and cancel in $\rho_A$ on
Aitchison-center head signatures (`prop:invariances` (ii), `appendix.tex:910-922`). -/
theorem rhoA_aitchisonCenter_powering {D : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (P₁ : ι₁ → OpenSimplex D) (P₂ : ι₂ → OpenSimplex D)
    (h₁ : aitchisonCenter P₁ ≠ uniformComp D (aitchisonCenter P₁).one_le_dim)
    (h₂ : aitchisonCenter P₂ ≠ uniformComp D (aitchisonCenter P₂).one_le_dim)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    let s₁' := aitchisonCenter (fun t ↦ powering α₁ (P₁ t))
    let s₂' := aitchisonCenter (fun t ↦ powering α₂ (P₂ t))
    s₁' = powering α₁ (aitchisonCenter P₁) ∧
      s₂' = powering α₂ (aitchisonCenter P₂) ∧
      s₁' ≠ uniformComp D s₁'.one_le_dim ∧
      s₂' ≠ uniformComp D s₂'.one_le_dim ∧
      rhoA s₁' s₂' = rhoA (aitchisonCenter P₁) (aitchisonCenter P₂) := by
  intro s₁' s₂'
  have hs₁ : s₁' = powering α₁ (aitchisonCenter P₁) := aitchisonCenter_powering α₁ P₁
  have hs₂ : s₂' = powering α₂ (aitchisonCenter P₂) := aitchisonCenter_powering α₂ P₂
  have hne₁ : s₁' ≠ uniformComp D s₁'.one_le_dim := by
    intro hu
    apply h₁
    apply clr_injective
    have hc := congrArg clr hu
    rw [hs₁, clr_powering, clr_uniformComp, smul_eq_zero] at hc
    rw [clr_uniformComp]
    exact hc.resolve_left hα₁.ne'
  have hne₂ : s₂' ≠ uniformComp D s₂'.one_le_dim := by
    intro hu
    apply h₂
    apply clr_injective
    have hc := congrArg clr hu
    rw [hs₂, clr_powering, clr_uniformComp, smul_eq_zero] at hc
    rw [clr_uniformComp]
    exact hc.resolve_left hα₂.ne'
  refine ⟨hs₁, hs₂, hne₁, hne₂, ?_⟩
  rw [hs₁, hs₂, rhoA_powering hα₁ hα₂]

/-- Row-dependent positive temperatures within a head can flip $\rho_A$ from $+1$ to $-1$ in
every dimension $D \ge 2$ (`prop:invariances` (ii), `appendix.tex:1113-1142`). -/
theorem exists_row_temp_rhoA_flip {D : ℕ} (hD : 2 ≤ D) :
    ∃ (P₁ : Fin 2 → OpenSimplex D) (P₂ : Fin 1 → OpenSimplex D) (α : Fin 2 → ℝ),
      (∀ t, 0 < α t) ∧
      aitchisonCenter P₁ ≠ uniformComp D (by omega) ∧
      aitchisonCenter P₂ ≠ uniformComp D (by omega) ∧
      aitchisonCenter (fun t ↦ powering (α t) (P₁ t)) ≠ uniformComp D (by omega) ∧
      rhoA (aitchisonCenter P₁) (aitchisonCenter P₂) = 1 ∧
      rhoA (aitchisonCenter (fun t ↦ powering (α t) (P₁ t))) (aitchisonCenter P₂) = -1 := by
  have h1D : 1 ≤ D := by omega
  let v := witnessHyperplaneVec hD
  have hv : v.1 ≠ 0 := witnessHyperplaneVec_ne_zero hD
  let p₁₁ : OpenSimplex D := (clrEquiv D h1D).symm ((2 : ℝ) • v)
  let p₁₂ : OpenSimplex D := (clrEquiv D h1D).symm ((-1 : ℝ) • v)
  let p₂₁ : OpenSimplex D := (clrEquiv D h1D).symm ((1 : ℝ) • v)
  let P₁ : Fin 2 → OpenSimplex D := ![p₁₁, p₁₂]
  let P₂ : Fin 1 → OpenSimplex D := fun _ ↦ p₂₁
  let α : Fin 2 → ℝ := ![1 / 4, 1]
  have hp₁₁ : clr p₁₁ = (2 : ℝ) • v := by
    rw [← clrEquiv_apply h1D]; exact (clrEquiv D h1D).apply_symm_apply _
  have hp₁₂ : clr p₁₂ = (-1 : ℝ) • v := by
    rw [← clrEquiv_apply h1D]; exact (clrEquiv D h1D).apply_symm_apply _
  have hp₂₁ : clr p₂₁ = (1 : ℝ) • v := by
    rw [← clrEquiv_apply h1D]; exact (clrEquiv D h1D).apply_symm_apply _
  have hs₁ : clr (aitchisonCenter P₁) = (1 / 2 : ℝ) • v := by
    rw [clr_aitchisonCenter]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, P₁, hp₁₁, hp₁₂,
      ← add_smul, smul_smul]
    norm_num
  have hs₂ : clr (aitchisonCenter P₂) = (1 : ℝ) • v := by
    rw [aitchisonCenter_const, hp₂₁]
  have hs₁_tilde :
      clr (aitchisonCenter (fun t ↦ powering (α t) (P₁ t))) = (-1 / 4 : ℝ) • v := by
    rw [clr_aitchisonCenter]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, clr_powering,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, P₁, α, hp₁₁, hp₁₂,
      smul_smul, ← add_smul]
    norm_num
  have hr_before : rhoA (aitchisonCenter P₁) (aitchisonCenter P₂) = 1 := by
    rw [rhoA_smul_witness hv hs₁ hs₂]
    norm_num
  have hr_after :
      rhoA (aitchisonCenter (fun t ↦ powering (α t) (P₁ t))) (aitchisonCenter P₂) = -1 := by
    rw [rhoA_smul_witness hv hs₁_tilde hs₂]
    norm_num
  refine ⟨P₁, P₂, α, ?_,
    ne_uniform_of_clr_smul hv (by norm_num) hs₁,
    ne_uniform_of_clr_smul hv (by norm_num) hs₂,
    ne_uniform_of_clr_smul hv (by norm_num) hs₁_tilde,
    hr_before, hr_after⟩
  intro t
  fin_cases t <;> simp [α]

/-! ### Part (iii): Sink coherence -/

/-- Sink coherence (`prop:invariances` (iii), `appendix.tex:930-940`): for
$p = (s, (1 - s)\pi)$ and $q = (t, (1 - t)\eta)$, both $d_A^\perp(p, q) = d_A(\pi, \eta)$ and
$C_A^\perp(p) = \|\mathrm{clr}_{D-1}(\pi)\|_2$ are independent of the sink masses $s, t \in (0, 1)$,
and agree identically with the balance-orthogonal CLR projection norms. -/
theorem sink_coherence_dAc_CAc {D : ℕ} (hD : 2 ≤ D) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (π η : OpenSimplex (D - 1)) :
    let p := sinkEmbed hD hs0 hs1 π
    let q := sinkEmbed hD ht0 ht1 η
    dAc hD p q = dA π η ∧
      dAc hD p q = ‖projContent hD (clr p - clr q)‖ ∧
      CAc hD p = ‖(clr π).1‖ ∧
      CAc hD p = ‖projContent hD (clr p)‖ := by
  intro p q
  exact ⟨dAc_sinkEmbed hD hs0 hs1 ht0 ht1 π η,
    dAc_eq_projContent hD p q,
    CAc_sinkEmbed hD hs0 hs1 π,
    CAc_eq_projContent hD p⟩

/-- Full $d_A$ is not sink-invariant (`prop:invariances` (iii), `rem:invariance-scope`): varying
the sink mass while holding the content compositions fixed changes $d_A$. -/
theorem exists_dA_sinkEmbed_ne {D : ℕ} (hD : 2 ≤ D) (π : OpenSimplex (D - 1)) :
    dA (sinkEmbed hD (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π)
      (sinkEmbed hD (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π) = 0 ∧
    0 < dA (sinkEmbed hD (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) π)
      (sinkEmbed hD (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π) := by
  refine ⟨dA_self _, dA_pos_of_ne fun h ↦ ?_⟩
  have h0 := congrArg (fun x : OpenSimplex D ↦ x.1 ⟨0, by omega⟩) h
  simp only [sinkEmbed_zero] at h0
  norm_num at h0

/-! ### Part (iv) and `rem:invariance-scope`: Subcomposition projection, dominance, and masking -/

/-- The subcomposition subspace
$W_S = \{w \in \mathcal{H}_D : \forall i \notin S,\, w_i = 0\} \le \mathcal{H}_D$
(`appendix.tex:1154-1158`). -/
def subcompSubspace {D : ℕ} (S : Finset (Fin D)) : Submodule ℝ (sumZeroHyperplane D) where
  carrier := { w | ∀ i ∉ S, w.1 i = 0 }
  zero_mem' _ _ := by simp
  add_mem' hx hy i hi := by
    simp only [Submodule.coe_add, PiLp.add_apply]
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' c x hx i hi := by
    simp only [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
    rw [hx i hi, mul_zero]

/-- Membership in `subcompSubspace S`. -/
@[simp]
theorem mem_subcompSubspace_iff {D : ℕ} {S : Finset (Fin D)} (w : sumZeroHyperplane D) :
    w ∈ subcompSubspace S ↔ ∀ i ∉ S, w.1 i = 0 :=
  Iff.rfl

/-- Sum over `S` vanishes for every element of `subcompSubspace S`. -/
theorem sum_mem_subcompSubspace_eq_zero {D : ℕ} {S : Finset (Fin D)} {w : sumZeroHyperplane D}
    (hw : w ∈ subcompSubspace S) : ∑ i ∈ S, w.1 i = 0 := by
  have htot := w.2
  rw [mem_sumZeroHyperplane_iff] at htot
  have hsub : ∑ i ∈ S, w.1 i = ∑ i : Fin D, w.1 i :=
    Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hw i hi
  rw [hsub, htot]

private noncomputable def subcompLiftFun {D : ℕ} (S : Finset (Fin D))
    (z : sumZeroHyperplane S.card) (i : Fin D) : ℝ :=
  if hi : i ∈ S then z.1 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

private lemma subcompLiftFun_of_notMem {D : ℕ} (S : Finset (Fin D))
    (z : sumZeroHyperplane S.card) {i : Fin D} (hi : i ∉ S) :
    subcompLiftFun S z i = 0 := by
  rw [subcompLiftFun, dite_eq_right_iff]
  intro h
  exact False.elim (hi h)

private lemma subcompLiftFun_orderEmb {D : ℕ} (S : Finset (Fin D))
    (z : sumZeroHyperplane S.card) (k : Fin S.card) :
    subcompLiftFun S z (S.orderEmbOfFin rfl k) = z.1 k := by
  have hmem : S.orderEmbOfFin rfl k ∈ S := Finset.orderEmbOfFin_mem S rfl k
  rw [subcompLiftFun]
  split_ifs
  have hiso : (⟨S.orderEmbOfFin rfl k, hmem⟩ : S) = S.orderIsoOfFin rfl k := rfl
  rw [hiso, OrderIso.symm_apply_apply]

private lemma sum_fin_card_orderEmb {D : ℕ} (S : Finset (Fin D)) (f : Fin D → ℝ) :
    ∑ k : Fin S.card, f (S.orderEmbOfFin rfl k) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_coe_sort S]
  exact Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv fun x : S ↦ f x.1

private noncomputable def subcompLiftVec {D : ℕ} (S : Finset (Fin D))
    (z : sumZeroHyperplane S.card) : sumZeroHyperplane D :=
  ⟨WithLp.toLp 2 (subcompLiftFun S z), by
    rw [mem_sumZeroHyperplane_iff]
    have hcoord : (∑ i : Fin D, (WithLp.toLp 2 (subcompLiftFun S z) :
        EuclideanSpace ℝ (Fin D)) i) = ∑ i : Fin D, subcompLiftFun S z i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
    rw [hcoord, ← Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi ↦ subcompLiftFun_of_notMem S z hi),
      ← sum_fin_card_orderEmb S]
    simp_rw [subcompLiftFun_orderEmb]
    exact (mem_sumZeroHyperplane_iff z.1).mp z.2⟩

private noncomputable def subcompLiftLinear {D : ℕ} (S : Finset (Fin D)) :
    sumZeroHyperplane S.card →ₗ[ℝ] sumZeroHyperplane D where
  toFun := subcompLiftVec S
  map_add' x y := by
    ext i
    rw [Submodule.coe_add, PiLp.add_apply, subcompLiftVec, subcompLiftVec, subcompLiftVec,
      PiLp.toLp_apply, PiLp.toLp_apply, PiLp.toLp_apply, subcompLiftFun, subcompLiftFun,
      subcompLiftFun]
    split_ifs with hi
    · rw [Submodule.coe_add, PiLp.add_apply]
    · simp
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul,
      subcompLiftVec, PiLp.toLp_apply, subcompLiftFun]
    split_ifs with hi
    · rfl
    · simp

/-- Zero-extension linear isometry $I_S : \mathcal{H}_{|S|} \to_{\mathrm{iso}} \mathcal{H}_D$
embedding the subcomposition CLR hyperplane into $\mathcal{H}_D$ using the inherited coordinate
order on $S$ (`appendix.tex:1159-1160`). -/
noncomputable def subcompLift {D : ℕ} (S : Finset (Fin D)) :
    sumZeroHyperplane S.card →ₗᵢ[ℝ] sumZeroHyperplane D where
  toLinearMap := subcompLiftLinear S
  norm_map' z := by
    have hsq : ‖subcompLiftLinear S z‖ ^ 2 = ‖z‖ ^ 2 := by
      change ‖(subcompLiftVec S z).1‖ ^ 2 = ‖z.1‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hcoord : (∑ i : Fin D, ((subcompLiftVec S z).1 i) ^ 2) =
          ∑ i : Fin D, (subcompLiftFun S z i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [subcompLiftVec, PiLp.toLp_apply]
      rw [hcoord, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
        rw [subcompLiftFun_of_notMem S z hi, zero_pow two_ne_zero]),
        ← sum_fin_card_orderEmb S]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [subcompLiftFun_orderEmb]
    nlinarith [norm_nonneg (subcompLiftLinear S z), norm_nonneg z]

/-- Coordinate of `subcompLift S z` outside `S` is `0`. -/
@[simp]
theorem subcompLift_apply_of_notMem {D : ℕ} (S : Finset (Fin D))
    (z : sumZeroHyperplane S.card) {i : Fin D} (hi : i ∉ S) :
    (subcompLift S z).1 i = 0 := by
  change (subcompLiftVec S z).1 i = 0
  rw [subcompLiftVec, PiLp.toLp_apply, subcompLiftFun_of_notMem S z hi]

/-- Coordinate of `subcompLift S z` at `S.orderEmbOfFin rfl k` equals `z.1 k`. -/
@[simp]
theorem subcompLift_apply_orderEmb {D : ℕ} (S : Finset (Fin D))
    (z : sumZeroHyperplane S.card) (k : Fin S.card) :
    (subcompLift S z).1 (S.orderEmbOfFin rfl k) = z.1 k := by
  change (subcompLiftVec S z).1 (S.orderEmbOfFin rfl k) = z.1 k
  rw [subcompLiftVec, PiLp.toLp_apply, subcompLiftFun_orderEmb]

/-- `subcompLift S z` lands inside `subcompSubspace S`. -/
theorem subcompLift_mem_subcompSubspace {D : ℕ} (S : Finset (Fin D))
    (z : sumZeroHyperplane S.card) :
    subcompLift S z ∈ subcompSubspace S :=
  fun _ hi ↦ subcompLift_apply_of_notMem S z hi

private noncomputable def subcompProjVec {D : ℕ} (S : Finset (Fin D)) (hS : S.Nonempty)
    (x : sumZeroHyperplane D) : sumZeroHyperplane D :=
  ⟨WithLp.toLp 2 (fun i ↦ if i ∈ S then x.1 i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, x.1 j else 0), by
    rw [mem_sumZeroHyperplane_iff]
    have hcoord : (∑ i : Fin D, (WithLp.toLp 2
        (fun i ↦ if i ∈ S then x.1 i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, x.1 j else 0) :
        EuclideanSpace ℝ (Fin D)) i) =
        ∑ i : Fin D, (if i ∈ S then x.1 i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, x.1 j else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
    rw [hcoord, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi])]
    have hmem : ∀ i ∈ S,
        (if i ∈ S then x.1 i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, x.1 j else 0) =
          x.1 i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, x.1 j := fun i hi ↦ by simp [hi]
    rw [Finset.sum_congr rfl hmem, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hSne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    field_simp
    ring⟩

/-- Explicit coordinate formula for orthogonal projection onto `subcompSubspace S`
(`appendix.tex:1161-1169`). -/
theorem starProjection_subcompSubspace_apply {D : ℕ} (S : Finset (Fin D)) (hS : S.Nonempty)
    (x : sumZeroHyperplane D) (i : Fin D) :
    ((subcompSubspace S).starProjection x).1 i =
      if i ∈ S then x.1 i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, x.1 j else 0 := by
  have hmem : subcompProjVec S hS x ∈ subcompSubspace S := by
    intro k hk
    rw [subcompProjVec, PiLp.toLp_apply]
    simp [hk]
  have horth : x - subcompProjVec S hS x ∈ (subcompSubspace S)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    change ⟪w.1, (x - subcompProjVec S hS x).1⟫_ℝ = 0
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦ by
      simp [hw k hk])]
    have hterm : ∀ k ∈ S,
        ⟪w.1 k, (x - subcompProjVec S hS x).1 k⟫_ℝ =
          w.1 k * ((S.card : ℝ)⁻¹ * ∑ j ∈ S, x.1 j) := by
      intro k hk
      rw [RCLike.inner_apply, conj_trivial, Submodule.coe_sub, PiLp.sub_apply, subcompProjVec,
        PiLp.toLp_apply]
      simp only [hk, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_mem_subcompSubspace_eq_zero hw, zero_mul]
  have heq := Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  rw [heq, subcompProjVec, PiLp.toLp_apply]

/-- Subcomposition is an orthogonal projection in CLR space (`prop:invariances` (iv),
`appendix.tex:1171-1176`): $I_S \mathrm{clr}_{|S|}(p^{(S)}) = P_{W_S} \mathrm{clr}_D(p)$. -/
theorem subcompLift_clr_eq_starProjection {D : ℕ} (p : OpenSimplex D) (S : Finset (Fin D))
    (hS : S.Nonempty) :
    subcompLift S (clr (subcomp p S hS)) = (subcompSubspace S).starProjection (clr p) := by
  ext i
  rw [starProjection_subcompSubspace_apply S hS (clr p) i]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    let k : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
    have hk : S.orderEmbOfFin rfl k = i := by
      change (S.orderIsoOfFin rfl k).1 = i
      simp [k]
    rw [← hk, subcompLift_apply_orderEmb, clr_apply]
    have hsum_pos : 0 < ∑ j : Fin S.card, p.1 (S.orderEmbOfFin rfl j) :=
      Finset.sum_pos (fun j _ ↦ p.pos _) ⟨⟨0, hS.card_pos⟩, Finset.mem_univ _⟩
    have hlog_sub : ∀ j : Fin S.card,
        Real.log ((subcomp p S hS).1 j) =
          Real.log (p.1 (S.orderEmbOfFin rfl j)) -
            Real.log (∑ l : Fin S.card, p.1 (S.orderEmbOfFin rfl l)) := fun j ↦ by
      rw [subcomp_apply, Real.log_div (p.pos _).ne' hsum_pos.ne']
    rw [hlog_sub k]
    simp_rw [hlog_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_fin_card_orderEmb S (fun m ↦ Real.log (p.1 m))]
    simp only [clr_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hSne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    field_simp
    ring
  · simp only [hi, ↓reduceIte, subcompLift_apply_of_notMem S _ hi]

private lemma norm_starProjection_le_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] (u : E) :
    ‖K.starProjection u‖ ≤ ‖u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖K.starProjection u‖ ^ 2 + ‖Kᗮ.starProjection u‖ ^ 2 := by
    conv_lhs => rw [← K.starProjection_add_starProjection_orthogonal u]
    have horth : ⟪K.starProjection u, Kᗮ.starProjection u⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal K _).mp (Submodule.starProjection_apply_mem _ u) _
        (Submodule.starProjection_apply_mem K u)
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖Kᗮ.starProjection u‖, norm_nonneg (K.starProjection u), norm_nonneg u]

/-- **Subcompositional dominance of $d_A$** (`prop:invariances` (iv), `appendix.tex:947-949`):
$d_A(p^{(S)}, q^{(S)}) \le d_A(p, q)$ for every nonempty subset $S$ (in particular when
$2 \le |S|$). -/
theorem dA_subcomp_le {D : ℕ} (p q : OpenSimplex D) (S : Finset (Fin D)) (hS : S.Nonempty) :
    dA (subcomp p S hS) (subcomp q S hS) ≤ dA p q := by
  have lhs_eq : dA (subcomp p S hS) (subcomp q S hS) =
      ‖(subcompSubspace S).starProjection (clr p - clr q)‖ := by
    rw [map_sub, ← subcompLift_clr_eq_starProjection p S hS,
      ← subcompLift_clr_eq_starProjection q S hS, ← map_sub, (subcompLift S).norm_map, dA_def]
    rfl
  rw [lhs_eq, dA_def]
  exact norm_starProjection_le_self (subcompSubspace S) (clr p - clr q)

/-- Positive support $T_{\widetilde{p}} = \{i : \widetilde{p}_i > 0\}$ of a closed-simplex row,
implemented with `Classical.decPred` inside a noncomputable definition (`prop:invariances` (iv)). -/
noncomputable def posSupport {D : ℕ} (p : ClosedSimplex D) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun i ↦ 0 < p.1 i

/-- Membership characterization for `posSupport`. -/
@[simp]
theorem mem_posSupport_iff {D : ℕ} (p : ClosedSimplex D) (i : Fin D) :
    i ∈ posSupport p ↔ 0 < p.1 i := by
  rw [posSupport]
  classical
  simp

/-- Common positive support $S = T_{\widetilde{p}} \cap T_{\widetilde{q}}$ of two hard-masked
closed-simplex probability rows (`prop:invariances` (iv), `rem:invariance-scope`). -/
noncomputable def commonPosSupport {D : ℕ} (p q : ClosedSimplex D) : Finset (Fin D) :=
  posSupport p ∩ posSupport q

/-- Membership characterization for `commonPosSupport`. -/
@[simp]
theorem mem_commonPosSupport_iff {D : ℕ} (p q : ClosedSimplex D) (i : Fin D) :
    i ∈ commonPosSupport p q ↔ 0 < p.1 i ∧ 0 < q.1 i := by
  simp [commonPosSupport]

/-- Re-closed common-support subcomposition $\widetilde{p}^{(S)} \in \mathcal{S}^{|S|}$ for the
first row on $S = T_{\widetilde{p}} \cap T_{\widetilde{q}}$ (`prop:invariances` (iv)). -/
noncomputable def commonSupportSubcompLeft {D : ℕ} (p q : ClosedSimplex D)
    (hS : (commonPosSupport p q).Nonempty) : OpenSimplex (commonPosSupport p q).card :=
  closedSubcompOpen p (commonPosSupport p q) hS fun i hi ↦
    ((mem_commonPosSupport_iff p q i).mp hi).1

/-- Re-closed common-support subcomposition $\widetilde{q}^{(S)} \in \mathcal{S}^{|S|}$ for the
second row on $S = T_{\widetilde{p}} \cap T_{\widetilde{q}}$ (`prop:invariances` (iv)). -/
noncomputable def commonSupportSubcompRight {D : ℕ} (p q : ClosedSimplex D)
    (hS : (commonPosSupport p q).Nonempty) : OpenSimplex (commonPosSupport p q).card :=
  closedSubcompOpen q (commonPosSupport p q) hS fun i hi ↦
    ((mem_commonPosSupport_iff p q i).mp hi).2

/-- Within-common-support Aitchison comparison $d_A(\widetilde{p}^{(S)}, \widetilde{q}^{(S)})$ on
$S = T_{\widetilde{p}} \cap T_{\widetilde{q}}$ (`prop:invariances` (iv), `rem:invariance-scope`). -/
noncomputable def commonSupportSubcomp {D : ℕ} (p q : ClosedSimplex D)
    (hS : (commonPosSupport p q).Nonempty) : ℝ :=
  dA (commonSupportSubcompLeft p q hS) (commonSupportSubcompRight p q hS)

/-- Definition of `commonSupportSubcomp`. -/
theorem commonSupportSubcomp_def {D : ℕ} (p q : ClosedSimplex D)
    (hS : (commonPosSupport p q).Nonempty) :
    commonSupportSubcomp p q hS =
      dA (commonSupportSubcompLeft p q hS) (commonSupportSubcompRight p q hS) := by
  rw [commonSupportSubcomp]

/-- Within-common-support perturbation invariance (`rem:invariance-scope`,
`appendix.tex:1333-1334`): finite shared offsets on the reduced simplex
$\mathcal{S}^{|S|}$ act as perturbations leaving $d_A$ invariant. -/
theorem dA_commonSupportSubcomp_perturb {D : ℕ} (p q : ClosedSimplex D)
    (hS : (commonPosSupport p q).Nonempty) (c : OpenSimplex (commonPosSupport p q).card) :
    dA (perturb (commonSupportSubcompLeft p q hS) c)
      (perturb (commonSupportSubcompRight p q hS) c) =
      commonSupportSubcomp p q hS := by
  rw [dA_perturb_right, commonSupportSubcomp_def]

/-- When positive pre-mask rows $p, q \in \mathcal{S}^D$ are masked by retaining a common positive
support $S = T_{\widetilde{p}} \cap T_{\widetilde{q}}$ (with $|S| \ge 2$) so that their re-closed
restrictions match $\widetilde{p}^{(S)}$ and $\widetilde{q}^{(S)}$, the within-common-support
distance contracts relative to the full pre-mask Aitchison distance (`prop:invariances` (iv),
`rem:invariance-scope`, `appendix.tex:962-965, 1334-1336`). -/
theorem dA_commonSupportSubcomp_le_of_subcomp_eq {D : ℕ} (p q : OpenSimplex D)
    (pMask qMask : ClosedSimplex D) (hS2 : 2 ≤ (commonPosSupport pMask qMask).card)
    (hp : commonSupportSubcompLeft pMask qMask (Finset.card_pos.mp (by omega)) =
      subcomp p (commonPosSupport pMask qMask) (Finset.card_pos.mp (by omega)))
    (hq : commonSupportSubcompRight pMask qMask (Finset.card_pos.mp (by omega)) =
      subcomp q (commonPosSupport pMask qMask) (Finset.card_pos.mp (by omega))) :
    commonSupportSubcomp pMask qMask (Finset.card_pos.mp (by omega)) ≤ dA p q := by
  rw [commonSupportSubcomp_def, hp, hq]
  exact dA_subcomp_le p q (commonPosSupport pMask qMask) (Finset.card_pos.mp (by omega))

/-! ### Part (v): Non-dominance of Euclidean distance, JS divergence, and cosine dissimilarity -/

/-- For $D = 2$, every subcomposition on at least two parts is the entire simplex (`Finset.univ`),
so there is no nontrivial proper two-part subcomposition (`prop:invariances` (v),
`appendix.tex:971-972`). -/
theorem card_eq_two_eq_univ_of_dim_two {S : Finset (Fin 2)} (hS : 2 ≤ S.card) :
    S = Finset.univ :=
  Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simpa using hS)

private def subcompWitnessSet {D : ℕ} (hD : 3 ≤ D) : Finset (Fin D) :=
  {⟨1, by omega⟩, ⟨2, by omega⟩}

private lemma card_subcompWitnessSet {D : ℕ} (hD : 3 ≤ D) :
    (subcompWitnessSet hD).card = 2 := by
  rw [subcompWitnessSet, Finset.card_pair]
  simp [Fin.ext_iff]

private lemma nonempty_subcompWitnessSet {D : ℕ} (hD : 3 ≤ D) :
    (subcompWitnessSet hD).Nonempty := by
  rw [← Finset.card_pos, card_subcompWitnessSet hD]
  omega

private lemma orderEmb_subcompWitnessSet_apply {D : ℕ} (hD : 3 ≤ D) :
    let e : Fin 2 ≃ Fin (subcompWitnessSet hD).card :=
      (finCongr (card_subcompWitnessSet hD)).symm
    (subcompWitnessSet hD).orderEmbOfFin rfl (e 0) = ⟨1, by omega⟩ ∧
      (subcompWitnessSet hD).orderEmbOfFin rfl (e 1) = ⟨2, by omega⟩ := by
  intro e
  have h0_mem : (subcompWitnessSet hD).orderEmbOfFin rfl (e 0) ∈ subcompWitnessSet hD :=
    Finset.orderEmbOfFin_mem (subcompWitnessSet hD) rfl (e 0)
  have h1_mem : (subcompWitnessSet hD).orderEmbOfFin rfl (e 1) ∈ subcompWitnessSet hD :=
    Finset.orderEmbOfFin_mem (subcompWitnessSet hD) rfl (e 1)
  have he_lt : e 0 < e 1 := by
    rw [Fin.lt_def]
    simp [e]
  have hlt :
      (subcompWitnessSet hD).orderEmbOfFin rfl (e 0) <
        (subcompWitnessSet hD).orderEmbOfFin rfl (e 1) :=
    ((subcompWitnessSet hD).orderEmbOfFin rfl).strictMono he_lt
  change _ ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin D)) at h0_mem h1_mem
  rw [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
  rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
  · rw [h0, h1] at hlt; exact False.elim (lt_irrefl _ hlt)
  · exact ⟨h0, h1⟩
  · rw [h0, h1, Fin.lt_def] at hlt; simp at hlt
  · rw [h0, h1] at hlt; exact False.elim (lt_irrefl _ hlt)

private noncomputable def witnessWeight (D : ℕ) : ℝ :=
  if 3 < D then 1 / 2 else 1

private lemma witnessWeight_pos (D : ℕ) : 0 < witnessWeight D := by
  rw [witnessWeight]; split_ifs <;> norm_num

private lemma witnessWeight_le_one (D : ℕ) : witnessWeight D ≤ 1 := by
  rw [witnessWeight]; split_ifs <;> norm_num

private noncomputable def witnessTail (D : ℕ) : ℝ :=
  if 3 < D then (2 * ((D - 3 : ℕ) : ℝ))⁻¹ else 0

private noncomputable def witnessPFun (D : ℕ) (i : Fin D) : ℝ :=
  if i.1 = 0 then witnessWeight D * (9 / 10)
  else if i.1 = 1 then witnessWeight D * (2 / 25)
  else if i.1 = 2 then witnessWeight D * (1 / 50)
  else witnessTail D

private noncomputable def witnessRFun (D : ℕ) (i : Fin D) : ℝ :=
  if i.1 = 0 then witnessWeight D * (9 / 10)
  else if i.1 = 1 then witnessWeight D * (1 / 50)
  else if i.1 = 2 then witnessWeight D * (2 / 25)
  else witnessTail D

private lemma witnessPFun_tail {D : ℕ} (hD : 3 ≤ D) (k : Fin (D - 3)) :
    witnessPFun D ⟨k.1 + 3, by omega⟩ = witnessTail D := by
  have h0 : ¬(k.1 + 3 = 0) := by omega
  have h1 : ¬(k.1 + 3 = 1) := by omega
  have h2 : ¬(k.1 + 3 = 2) := by omega
  simp only [witnessPFun, h0, h1, h2, ↓reduceIte]

private lemma witnessRFun_tail {D : ℕ} (hD : 3 ≤ D) (k : Fin (D - 3)) :
    witnessRFun D ⟨k.1 + 3, by omega⟩ = witnessTail D := by
  have h0 : ¬(k.1 + 3 = 0) := by omega
  have h1 : ¬(k.1 + 3 = 1) := by omega
  have h2 : ¬(k.1 + 3 = 2) := by omega
  simp only [witnessRFun, h0, h1, h2, ↓reduceIte]

private lemma sum_fin_split_three {D : ℕ} (hD : 3 ≤ D) (f : Fin D → ℝ) :
    ∑ i : Fin D, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
        ∑ k : Fin (D - 3), f ⟨k.1 + 3, by omega⟩ := by
  have heq : D = (D - 3) + 3 := by omega
  let e : Fin ((D - 3) + 3) ≃ Fin D := finCongr heq.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have h1 : e (Fin.succ 0) = ⟨1, by omega⟩ := Fin.ext rfl
  have h2 : e (Fin.succ 0).succ = ⟨2, by omega⟩ := Fin.ext rfl
  have hk : ∀ k : Fin (D - 3), e k.succ.succ.succ = ⟨k.1 + 3, by omega⟩ := fun k ↦ by
    ext
    simp [e]
  rw [h0, h1, h2]
  simp_rw [hk]
  ring

private noncomputable def witnessP {D : ℕ} (hD : 3 ≤ D) : OpenSimplex D :=
  ⟨WithLp.toLp 2 (witnessPFun D),
    ⟨fun i ↦ by
      rw [PiLp.toLp_apply, witnessPFun]
      have hw := witnessWeight_pos D
      split_ifs with h0 h1 h2
      · positivity
      · positivity
      · positivity
      · have hgt : 3 < D := by omega
        rw [witnessTail]
        simp only [hgt, ↓reduceIte]
        have hpos : (0 : ℝ) < ((D - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity,
     by
      have hcoord : (∑ i : Fin D, (WithLp.toLp 2 (witnessPFun D) : EuclideanSpace ℝ (Fin D)) i) =
          ∑ i : Fin D, witnessPFun D i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
      rw [hcoord, sum_fin_split_three hD]
      simp_rw [witnessPFun_tail hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [witnessPFun, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one]
      by_cases hgt : 3 < D
      · have hkpos : (0 : ℝ) < ((D - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        simp only [witnessWeight, witnessTail, hgt, ↓reduceIte]
        field_simp [hkpos.ne']
        ring
      · have hd3 : D = 3 := by omega
        subst hd3
        simp [witnessWeight, witnessTail]
        norm_num⟩⟩

private noncomputable def witnessR {D : ℕ} (hD : 3 ≤ D) : OpenSimplex D :=
  ⟨WithLp.toLp 2 (witnessRFun D),
    ⟨fun i ↦ by
      rw [PiLp.toLp_apply, witnessRFun]
      have hw := witnessWeight_pos D
      split_ifs with h0 h1 h2
      · positivity
      · positivity
      · positivity
      · have hgt : 3 < D := by omega
        rw [witnessTail]
        simp only [hgt, ↓reduceIte]
        have hpos : (0 : ℝ) < ((D - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity,
     by
      have hcoord : (∑ i : Fin D, (WithLp.toLp 2 (witnessRFun D) : EuclideanSpace ℝ (Fin D)) i) =
          ∑ i : Fin D, witnessRFun D i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
      rw [hcoord, sum_fin_split_three hD]
      simp_rw [witnessRFun_tail hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [witnessRFun, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one]
      by_cases hgt : 3 < D
      · have hkpos : (0 : ℝ) < ((D - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        simp only [witnessWeight, witnessTail, hgt, ↓reduceIte]
        field_simp [hkpos.ne']
        ring
      · have hd3 : D = 3 := by omega
        subst hd3
        simp [witnessWeight, witnessTail]
        norm_num⟩⟩

private lemma witnessP_coords {D : ℕ} (hD : 3 ≤ D) :
    (witnessP hD).1 ⟨0, by omega⟩ = witnessWeight D * (9 / 10) ∧
    (witnessP hD).1 ⟨1, by omega⟩ = witnessWeight D * (2 / 25) ∧
    (witnessP hD).1 ⟨2, by omega⟩ = witnessWeight D * (1 / 50) ∧
    ∀ k : Fin (D - 3), (witnessP hD).1 ⟨k.1 + 3, by omega⟩ = witnessTail D :=
  ⟨by simp [witnessP, witnessPFun],
   by simp [witnessP, witnessPFun],
   by simp [witnessP, witnessPFun],
   fun k ↦ by rw [witnessP, PiLp.toLp_apply, witnessPFun_tail hD]⟩

private lemma witnessR_coords {D : ℕ} (hD : 3 ≤ D) :
    (witnessR hD).1 ⟨0, by omega⟩ = witnessWeight D * (9 / 10) ∧
    (witnessR hD).1 ⟨1, by omega⟩ = witnessWeight D * (1 / 50) ∧
    (witnessR hD).1 ⟨2, by omega⟩ = witnessWeight D * (2 / 25) ∧
    ∀ k : Fin (D - 3), (witnessR hD).1 ⟨k.1 + 3, by omega⟩ = witnessTail D :=
  ⟨by simp [witnessR, witnessRFun],
   by simp [witnessR, witnessRFun],
   by simp [witnessR, witnessRFun],
   fun k ↦ by rw [witnessR, PiLp.toLp_apply, witnessRFun_tail hD]⟩

private lemma subcomp_witnessP_values {D : ℕ} (hD : 3 ≤ D) :
    let hS := nonempty_subcompWitnessSet hD
    let e : Fin 2 ≃ Fin (subcompWitnessSet hD).card :=
      (finCongr (card_subcompWitnessSet hD)).symm
    (subcomp (witnessP hD) (subcompWitnessSet hD) hS).1 (e 0) = 4 / 5 ∧
      (subcomp (witnessP hD) (subcompWitnessSet hD) hS).1 (e 1) = 1 / 5 := by
  intro hS e
  obtain ⟨he0, he1⟩ := orderEmb_subcompWitnessSet_apply hD
  obtain ⟨_, hp1, hp2, _⟩ := witnessP_coords hD
  have hsum : (∑ j : Fin (subcompWitnessSet hD).card,
      (witnessP hD).1 ((subcompWitnessSet hD).orderEmbOfFin rfl j)) =
      witnessWeight D * (1 / 10) := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_two, he0, he1, hp1, hp2]
    ring
  have hwne : witnessWeight D ≠ 0 := (witnessWeight_pos D).ne'
  refine ⟨?_, ?_⟩
  · rw [subcomp_apply, hsum, he0, hp1]
    field_simp [hwne]
    ring
  · rw [subcomp_apply, hsum, he1, hp2]
    field_simp [hwne]
    ring

private lemma subcomp_witnessR_values {D : ℕ} (hD : 3 ≤ D) :
    let hS := nonempty_subcompWitnessSet hD
    let e : Fin 2 ≃ Fin (subcompWitnessSet hD).card :=
      (finCongr (card_subcompWitnessSet hD)).symm
    (subcomp (witnessR hD) (subcompWitnessSet hD) hS).1 (e 0) = 1 / 5 ∧
      (subcomp (witnessR hD) (subcompWitnessSet hD) hS).1 (e 1) = 4 / 5 := by
  intro hS e
  obtain ⟨he0, he1⟩ := orderEmb_subcompWitnessSet_apply hD
  obtain ⟨_, hr1, hr2, _⟩ := witnessR_coords hD
  have hsum : (∑ j : Fin (subcompWitnessSet hD).card,
      (witnessR hD).1 ((subcompWitnessSet hD).orderEmbOfFin rfl j)) =
      witnessWeight D * (1 / 10) := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_two, he0, he1, hr1, hr2]
    ring
  have hwne : witnessWeight D ≠ 0 := (witnessWeight_pos D).ne'
  refine ⟨?_, ?_⟩
  · rw [subcomp_apply, hsum, he0, hr1]
    field_simp [hwne]
    ring
  · rw [subcomp_apply, hsum, he1, hr2]
    field_simp [hwne]
    ring

/-- **Failure of subcompositional dominance for classical metrics** (`prop:invariances` (v),
`appendix.tex:967-972, 1192-1325`): for every $D \ge 3$, on $S = \{1, 2\}$ ($|S| = 2$), there
exist $p, r \in \mathcal{S}^D$ on which Euclidean distance, Jensen–Shannon divergence, and cosine
dissimilarity all strictly increase upon taking the $S$-subcomposition, whereas Aitchison distance
contracts ($d_A(p^{(S)}, r^{(S)}) \le d_A(p, r)$). -/
theorem exists_subcomp_non_dominant {D : ℕ} (hD : 3 ≤ D) :
    ∃ (p r : OpenSimplex D) (S : Finset (Fin D)) (hS : S.Nonempty),
      S.card = 2 ∧
      euclidDist p.1 r.1 < euclidDist (subcomp p S hS).1 (subcomp r S hS).1 ∧
      jsDiv p.toClosedSimplex r.toClosedSimplex <
        jsDiv (subcomp p S hS).toClosedSimplex (subcomp r S hS).toClosedSimplex ∧
      cosineDist p.1 r.1 < cosineDist (subcomp p S hS).1 (subcomp r S hS).1 ∧
      dA (subcomp p S hS) (subcomp r S hS) ≤ dA p r := by
  let S := subcompWitnessSet hD
  let hS := nonempty_subcompWitnessSet hD
  let e : Fin 2 ≃ Fin S.card := (finCongr (card_subcompWitnessSet hD)).symm
  obtain ⟨hp0, hp1, hp2, hpt⟩ := witnessP_coords hD
  obtain ⟨hr0, hr1, hr2, hrt⟩ := witnessR_coords hD
  obtain ⟨hpS0, hpS1⟩ := subcomp_witnessP_values hD
  obtain ⟨hrS0, hrS1⟩ := subcomp_witnessR_values hD
  have hw_pos : 0 < witnessWeight D := witnessWeight_pos D
  have hw_le : witnessWeight D ≤ 1 := witnessWeight_le_one D
  refine ⟨witnessP hD, witnessR hD, S, hS, card_subcompWitnessSet hD, ?_, ?_, ?_,
    dA_subcomp_le (witnessP hD) (witnessR hD) S hS⟩
  · -- 1. Euclidean distance strictly increases
    have heuc_full :
        euclidDist (witnessP hD).1 (witnessR hD).1 ^ 2 =
          (witnessWeight D) ^ 2 * (18 / 2500) := by
      rw [euclidDist_sq, sum_fin_split_three hD]
      have htail : ∀ k : Fin (D - 3),
          (((witnessP hD).1 ⟨k.1 + 3, by omega⟩ -
              (witnessR hD).1 ⟨k.1 + 3, by omega⟩) ^ 2) = 0 := fun k ↦ by
        rw [hpt k, hrt k]; ring
      simp_rw [htail, Finset.sum_const_zero, add_zero]
      rw [hp0, hp1, hp2, hr0, hr1, hr2]
      ring
    have heuc_sub :
        euclidDist (subcomp (witnessP hD) S hS).1 (subcomp (witnessR hD) S hS).1 ^ 2 =
          18 / 25 := by
      rw [euclidDist_sq, ← Equiv.sum_comp e, Fin.sum_univ_two, hpS0, hpS1, hrS0, hrS1]
      norm_num
    have hsq_lt :
        euclidDist (witnessP hD).1 (witnessR hD).1 ^ 2 <
          euclidDist (subcomp (witnessP hD) S hS).1 (subcomp (witnessR hD) S hS).1 ^ 2 := by
      rw [heuc_full, heuc_sub]
      have hw2 : (witnessWeight D) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hnn : 0 ≤ euclidDist (subcomp (witnessP hD) S hS).1 (subcomp (witnessR hD) S hS).1 := by
      rw [euclidDist_def]; exact norm_nonneg _
    nlinarith [norm_nonneg ((witnessP hD).1 - (witnessR hD).1)]
  · -- 2. Jensen-Shannon divergence strictly increases
    let Jπ : ℝ := (4 / 5 : ℝ) * Real.log (8 / 5) + (1 / 5 : ℝ) * Real.log (2 / 5)
    have hJ_sub :
        jsDiv (subcomp (witnessP hD) S hS).toClosedSimplex
          (subcomp (witnessR hD) S hS).toClosedSimplex = Jπ := by
      rw [jsDiv_eq_half_sum_kl_open, ← Equiv.sum_comp e, Fin.sum_univ_two, hpS0, hpS1, hrS0, hrS1]
      dsimp only [Jπ]
      norm_num
      ring
    have hJ_pos : 0 < Jπ := by
      rw [← hJ_sub]
      have hne :
          (subcomp (witnessP hD) S hS).toClosedSimplex ≠
            (subcomp (witnessR hD) S hS).toClosedSimplex := by
        intro heq
        have h0 := congrArg (fun x : ClosedSimplex S.card ↦ x.1 (e 0)) heq
        rw [OpenSimplex.coe_toClosedSimplex, OpenSimplex.coe_toClosedSimplex, hpS0, hrS0] at h0
        norm_num at h0
      exact lt_of_le_of_ne (jsDiv_nonneg _ _) fun h0 ↦ hne ((jsDiv_eq_zero_iff _ _).mp h0.symm)
    have hJ_full :
        jsDiv (witnessP hD).toClosedSimplex (witnessR hD).toClosedSimplex =
          (witnessWeight D / 10) * Jπ := by
      rw [jsDiv_eq_half_sum_kl_open, sum_fin_split_three hD]
      have htail : ∀ k : Fin (D - 3),
          ((witnessP hD).1 ⟨k.1 + 3, by omega⟩ *
              Real.log (2 * (witnessP hD).1 ⟨k.1 + 3, by omega⟩ /
                ((witnessP hD).1 ⟨k.1 + 3, by omega⟩ +
                  (witnessR hD).1 ⟨k.1 + 3, by omega⟩)) +
            (witnessR hD).1 ⟨k.1 + 3, by omega⟩ *
              Real.log (2 * (witnessR hD).1 ⟨k.1 + 3, by omega⟩ /
                ((witnessP hD).1 ⟨k.1 + 3, by omega⟩ +
                  (witnessR hD).1 ⟨k.1 + 3, by omega⟩))) = 0 := by
        intro k
        have hr_pos : 0 < (witnessR hD).1 ⟨k.1 + 3, by omega⟩ := (witnessR hD).pos _
        have hp_eq : (witnessP hD).1 ⟨k.1 + 3, by omega⟩ =
            (witnessR hD).1 ⟨k.1 + 3, by omega⟩ := (hpt k).trans (hrt k).symm
        rw [hp_eq]
        have h2r : 2 * (witnessR hD).1 ⟨k.1 + 3, by omega⟩ /
            ((witnessR hD).1 ⟨k.1 + 3, by omega⟩ +
              (witnessR hD).1 ⟨k.1 + 3, by omega⟩) = 1 := by
          field_simp [hr_pos.ne']
          ring
        rw [h2r, Real.log_one]
        ring
      simp_rw [htail, Finset.sum_const_zero, add_zero]
      rw [hp0, hr0, hp1, hr1, hp2, hr2]
      have hwne : witnessWeight D ≠ 0 := hw_pos.ne'
      have hlog0 : 2 * (witnessWeight D * (9 / 10)) /
          (witnessWeight D * (9 / 10) + witnessWeight D * (9 / 10)) = 1 := by
        field_simp [hwne]; ring
      have hlog1p : 2 * (witnessWeight D * (2 / 25)) /
          (witnessWeight D * (2 / 25) + witnessWeight D * (1 / 50)) = 8 / 5 := by
        field_simp [hwne]; ring
      have hlog1r : 2 * (witnessWeight D * (1 / 50)) /
          (witnessWeight D * (2 / 25) + witnessWeight D * (1 / 50)) = 2 / 5 := by
        field_simp [hwne]; ring
      have hlog2p : 2 * (witnessWeight D * (1 / 50)) /
          (witnessWeight D * (1 / 50) + witnessWeight D * (2 / 25)) = 2 / 5 := by
        field_simp [hwne]; ring
      have hlog2r : 2 * (witnessWeight D * (2 / 25)) /
          (witnessWeight D * (1 / 50) + witnessWeight D * (2 / 25)) = 8 / 5 := by
        field_simp [hwne]; ring
      rw [hlog0, hlog1p, hlog1r, hlog2p, hlog2r, Real.log_one]
      dsimp only [Jπ]
      ring
    rw [hJ_full, hJ_sub]
    nlinarith
  · -- 3. Cosine dissimilarity strictly increases
    have hcos_sub :
        cosineDist (subcomp (witnessP hD) S hS).1 (subcomp (witnessR hD) S hS).1 = 9 / 17 := by
      have hnp_sq : ‖(subcomp (witnessP hD) S hS).1‖ ^ 2 = (17 / 25 : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp e, Fin.sum_univ_two, hpS0, hpS1]
        norm_num
      have hnr_sq : ‖(subcomp (witnessR hD) S hS).1‖ ^ 2 = (17 / 25 : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp e, Fin.sum_univ_two, hrS0, hrS1]
        norm_num
      have hinner_sub :
          ⟪(subcomp (witnessP hD) S hS).1, (subcomp (witnessR hD) S hS).1⟫_ℝ = 8 / 25 := by
        rw [PiLp.inner_apply, ← Equiv.sum_comp e, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hpS0, hpS1, hrS0, hrS1]
        norm_num
      have hnp_eq :
          ‖(subcomp (witnessP hD) S hS).1‖ = ‖(subcomp (witnessR hD) S hS).1‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnp_sq.trans hnr_sq.symm)
      rw [cosineDist_def, cosineSim_def, ← hnp_eq, ← sq, hnp_sq, hinner_sub]
      norm_num
    let tailSq : ℝ := ((D - 3 : ℕ) : ℝ) * (witnessTail D) ^ 2
    have htailSq_nonneg : 0 ≤ tailSq := by positivity
    have hnp_full :
        ‖(witnessP hD).1‖ ^ 2 = (witnessWeight D) ^ 2 * (2042 / 2500) + tailSq := by
      rw [EuclideanSpace.real_norm_sq_eq, sum_fin_split_three hD, hp0, hp1, hp2]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [tailSq]
      ring
    have hnr_full :
        ‖(witnessR hD).1‖ ^ 2 = (witnessWeight D) ^ 2 * (2042 / 2500) + tailSq := by
      rw [EuclideanSpace.real_norm_sq_eq, sum_fin_split_three hD, hr0, hr1, hr2]
      simp_rw [hrt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [tailSq]
      ring
    have hinner_full :
        ⟪(witnessP hD).1, (witnessR hD).1⟫_ℝ =
          (witnessWeight D) ^ 2 * (2033 / 2500) + tailSq := by
      rw [PiLp.inner_apply, sum_fin_split_three hD]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hp0, hp1, hp2, hr0, hr1, hr2]
      have ht : ∀ k : Fin (D - 3),
          (witnessR hD).1 ⟨k.1 + 3, by omega⟩ * (witnessP hD).1 ⟨k.1 + 3, by omega⟩ =
            (witnessTail D) ^ 2 := fun k ↦ by
        rw [hpt k, hrt k]; ring
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [tailSq]
      ring
    have hnorm_eq : ‖(witnessP hD).1‖ = ‖(witnessR hD).1‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnp_full.trans hnr_full.symm)
    have hw_sq_pos : 0 < (witnessWeight D) ^ 2 := sq_pos_of_pos hw_pos
    have hden_pos : 0 < (witnessWeight D) ^ 2 * (2042 / 2500) + tailSq := by positivity
    have hcos_full :
        cosineDist (witnessP hD).1 (witnessR hD).1 =
          ((witnessWeight D) ^ 2 * (9 / 2500)) /
            ((witnessWeight D) ^ 2 * (2042 / 2500) + tailSq) := by
      rw [cosineDist_def, cosineSim_def, ← hnorm_eq, ← sq, hnp_full, hinner_full]
      field_simp [hden_pos.ne']
      ring
    rw [hcos_full, hcos_sub, div_lt_iff₀ hden_pos]
    nlinarith

end Papers.arxiv_2608_14712

end
