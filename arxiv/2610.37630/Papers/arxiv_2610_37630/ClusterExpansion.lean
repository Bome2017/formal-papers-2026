module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.Threshold
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cluster Expansion, Disorder Orthogonality, and Second-Moment Tail Bounds

Formalization under standard Lean axioms of Section 2.1–2.2 (`subsec:expansion`,
`subsec:expansion-mass`) and the local spin average expansion of Section 3.2
(`subsec:pure-evaluation`) of Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak
External Fields via Cluster Expansion"* (`arXiv:2610.37630v1`):

- **Tilted spin expectation and cluster expansion**: `tiltedSpinExpect` ($\mathbb E_h$),
  change-of-measure to `BooleanFunction.cubeExpect` ($\mathbb E_0$), single-spin mean
  $\mathbb E_h[\sigma_i] = \tanh h$, character moment $\mathbb E_h[\prod_{e \in \Gamma} \sigma_e] =
  (\tanh h)^{|\partial \Gamma|}$, and cluster expansions of `normPartitionFn`
  (`\eqref{eq:algorithm-expansion}`) and `localSpinAvg` (`\eqref{eq:local-spin-average}`).
- **Disorder orthogonality and truncation isometry (Lemma 2.1)**: centered edge weights
  $\mathbb E[\omega_e] = 0$, second-moment bounds (`\eqref{eq:edge-second-moment}`), cluster
  product orthogonality (`\eqref{eq:orthogonality}`), random-coefficient second-moment identity
  (`\eqref{eq:random-orthogonality}`) with product-measure specialization, and deterministic
  truncation isometry (`\eqref{eq:truncation-isometry}`).
- **Uniform total mass and exponential edge-tail bounds (Proposition 2.2)**: tilted field
  $\widetilde h = \mathrm{arctanh}((\tanh h)^2)$, diagonal remainder bound on $S_N^p$,
  Hölder's inequality and Rademacher Chernoff–layercake MGF estimate on the hypercube, total
  comparison mass bound $\le C_+$ (`\eqref{eq:total-mass}`), exponential edge-count tail
  (`\eqref{eq:edge-tail}`), and uniform second-moment bound $\mathbb E[\widehat Z_N^2] \le C_+$.

## Main declarations

- `Papers.arxiv_2610_37630.tiltedSpinExpect`,
  `Papers.arxiv_2610_37630.tiltedSpinExpect_walshChar_prod`,
  `Papers.arxiv_2610_37630.normPartitionFn_eq_tiltedSpinExpect`,
  `Papers.arxiv_2610_37630.normPartitionFn_eq_sum_clusterWeight`,
  `Papers.arxiv_2610_37630.localSpinAvg_eq_sum_clusterWeight`.
- `Papers.arxiv_2610_37630.integral_edgeWeight_eq_zero`,
  `Papers.arxiv_2610_37630.edgeSecondMoment_le_sq`,
  `Papers.arxiv_2610_37630.integral_clusterEdgeProd_mul`,
  `Papers.arxiv_2610_37630.integral_sum_random_clusterWeight_sq`,
  `Papers.arxiv_2610_37630.integral_prod_sum_random_clusterWeight_sq`,
  `Papers.arxiv_2610_37630.truncation_isometry`.
- `Papers.arxiv_2610_37630.tiltedField`, `Papers.arxiv_2610_37630.rademacher_chernoff_le`,
  `Papers.arxiv_2610_37630.sum_compEdgeMass_le_massBoundConst`,
  `Papers.arxiv_2610_37630.sum_edgeSecondMoment_card_gt_le`,
  `Papers.arxiv_2610_37630.integral_normPartitionFn_sq_le`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`): Section 2.1 (L275–328),
  Section 2.2 (L330–462), and Section 3.2 (L585–595).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory ProbabilityTheory BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_sq
  abs_boolSign)
open scoped BigOperators BooleanFunction

/-! ### Section 2.1 & 3.2: Tilted Spin Expectation and High-Temperature Cluster Expansion -/

section Expansion

/-- Tilted product-spin expectation $\mathbb E_h[f(\sigma)]$ under independent spins with marginal
$\mathbb P_h(\sigma_i = \pm 1) = \frac{e^{\pm h}}{2 \cosh h}$. -/
noncomputable def tiltedSpinExpect (N : ℕ) (h : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  (1 / (2 * Real.cosh h) ^ N) *
    ∑ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, boolSign (σ i)) * f σ

lemma tiltedSpinExpect_def (N : ℕ) (h : ℝ) (f : (Fin N → Bool) → ℝ) :
    tiltedSpinExpect N h f = (1 / (2 * Real.cosh h) ^ N) *
      ∑ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, boolSign (σ i)) * f σ := by
  unfold tiltedSpinExpect; rfl

private lemma sum_boolCube_congr_inst {ι : Type*} {i1 i2 : Fintype (ι → Bool)}
    (g : (ι → Bool) → ℝ) :
    (@Finset.sum (ι → Bool) ℝ _ (@Finset.univ _ i1) g) =
      (@Finset.sum (ι → Bool) ℝ _ (@Finset.univ _ i2) g) := by
  congr 1; ext x; simp

/-- At zero external field, `tiltedSpinExpect` coincides with `cubeExpect` ($\mathbb E_0$). -/
@[simp]
lemma tiltedSpinExpect_zero_eq_cubeExpect (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    tiltedSpinExpect N 0 f = cubeExpect f := by
  rw [tiltedSpinExpect_def, cubeExpect_def, Fintype.card_fin]
  simp only [Real.cosh_zero, mul_one, zero_mul, Real.exp_zero, one_mul, one_div]
  rw [sum_boolCube_congr_inst (i1 := Pi.instFintype) (i2 := BooleanFunction.instFintypeBoolCube)]
  ring

/-- Change-of-measure identity between $\mathbb E_h$ and uniform expectation $\mathbb E_0$. -/
lemma tiltedSpinExpect_eq_cubeExpect_div (N : ℕ) (h : ℝ) (f : (Fin N → Bool) → ℝ) :
    tiltedSpinExpect N h f =
      cubeExpect (fun σ ↦ Real.exp (h * ∑ i : Fin N, boolSign (σ i)) * f σ) /
        (Real.cosh h) ^ N := by
  rw [tiltedSpinExpect_def, cubeExpect_def, Fintype.card_fin,
    sum_boolCube_congr_inst (i1 := Pi.instFintype) (i2 := BooleanFunction.instFintypeBoolCube),
    div_div, ← mul_pow, one_div_mul_eq_div]

lemma tiltedSpinExpect_mono {N : ℕ} {h : ℝ} {f g : (Fin N → Bool) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) :
    tiltedSpinExpect N h f ≤ tiltedSpinExpect N h g := by
  rw [tiltedSpinExpect_def, tiltedSpinExpect_def]
  have hch : 0 ≤ 1 / (2 * Real.cosh h) ^ N := by have := Real.cosh_pos h; positivity
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hfg σ) (Real.exp_pos _).le) hch

lemma tiltedSpinExpect_const_mul (N : ℕ) (h c : ℝ) (f : (Fin N → Bool) → ℝ) :
    tiltedSpinExpect N h (fun σ ↦ c * f σ) = c * tiltedSpinExpect N h f := by
  rw [tiltedSpinExpect_def, tiltedSpinExpect_def]
  have hsum : (∑ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, boolSign (σ i)) * (c * f σ)) =
      c * ∑ σ : Fin N → Bool, Real.exp (h * ∑ i : Fin N, boolSign (σ i)) * f σ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

lemma tiltedSpinExpect_sum {α : Type*} (N : ℕ) (h : ℝ) (s : Finset α)
    (g : α → (Fin N → Bool) → ℝ) :
    tiltedSpinExpect N h (fun σ ↦ ∑ a ∈ s, g a σ) = ∑ a ∈ s, tiltedSpinExpect N h (g a) := by
  simp only [tiltedSpinExpect_def, Finset.mul_sum]; rw [Finset.sum_comm]

lemma oddVertices_subset_usedVertices {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) : oddVertices Γ ⊆ usedVertices Γ := by
  intro i hi
  rw [mem_oddVertices_iff] at hi; rw [← hyperDegree_pos_iff]
  obtain ⟨k, hk⟩ := hi; omega

private lemma boolSign_pow_eq_ite (b : Bool) (d : ℕ) :
    boolSign b ^ d = if Odd d then boolSign b else 1 := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [← two_mul, pow_mul, boolSign_sq]
  · simp [pow_add, pow_mul, boolSign_sq]

private lemma hyperDegree_insert {M : MixedSpinOrders} {N : ℕ} {e₀ : Interaction M N}
    {Γ : Finset (Interaction M N)} (he₀ : e₀ ∉ Γ) (i : Fin N) :
    hyperDegree (insert e₀ Γ) i = (if i ∈ e₀.1 then 1 else 0) + hyperDegree Γ i := by
  rw [hyperDegree_def, hyperDegree_def, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [he₀]), add_comm]
  · simp

private lemma prod_attach_filter_eq_prod_oddVertices {M : MixedSpinOrders} {N : ℕ}
    (S : Finset (Fin N)) (Γ : Finset (Interaction M N)) (σ : S → Bool) :
    (∏ e ∈ Γ, ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ e.1), boolSign (σ i)) =
      ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ oddVertices Γ), boolSign (σ i) := by
  suffices hdeg : (∏ e ∈ Γ, ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ e.1), boolSign (σ i)) =
      ∏ i ∈ S.attach, boolSign (σ i) ^ hyperDegree Γ i.1 by
    rw [hdeg, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [boolSign_pow_eq_ite, mem_oddVertices_iff]
  induction Γ using Finset.induction_on with
  | empty => simp
  | @insert e₀ Γ he₀ ih =>
    rw [Finset.prod_insert he₀, ih, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hyperDegree_insert he₀ i.1, pow_add]; congr 1; split_ifs <;> simp

private lemma single_spin_sum_eq (h : ℝ) (p : Prop) [Decidable p] :
    (∑ b : Bool, (Real.exp (h * boolSign b) * if p then boolSign b else 1)) =
      (2 * Real.cosh h) * (if p then Real.tanh h else 1) := by
  have hch_ne : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  rw [Fintype.sum_bool, boolSign_true, boolSign_false]
  split_ifs
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]; field_simp [hch_ne]; ring_nf
  · rw [Real.cosh_eq]; ring_nf

/-- Single-site magnetization under $\mathbb P_h$: $\mathbb E_h[\sigma_i] = \tanh h$. -/
@[simp]
lemma tiltedSpinExpect_boolSign (N : ℕ) (h : ℝ) (i : Fin N) :
    tiltedSpinExpect N h (fun σ ↦ boolSign (σ i)) = Real.tanh h := by
  rw [tiltedSpinExpect_def]
  have hterm : ∀ σ : Fin N → Bool,
      Real.exp (h * ∑ j : Fin N, boolSign (σ j)) * boolSign (σ i) =
        ∏ j : Fin N, (Real.exp (h * boolSign (σ j)) * if j = i then boolSign (σ j) else 1) := by
    intro σ
    have hi : boolSign (σ i) = ∏ j : Fin N, if j = i then boolSign (σ j) else 1 := by simp
    rw [Finset.mul_sum, Real.exp_sum, hi, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin N) (b : Bool) ↦
    Real.exp (h * boolSign b) * if j = i then boolSign b else 1)]
  simp_rw [single_spin_sum_eq h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have h2c : (2 * Real.cosh h) ^ N ≠ 0 := by have := Real.cosh_pos h; positivity
  field_simp [h2c]

private lemma local_spin_sum_odd_eq (N : ℕ) (h : ℝ) (S T : Finset (Fin N)) (hTS : T ⊆ S) :
    (1 / (2 * Real.cosh h) ^ S.card) *
      ∑ σ : S → Bool, Real.exp (h * ∑ i : S, boolSign (σ i)) *
        ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ T), boolSign (σ i) =
      Real.tanh h ^ T.card := by
  have hattach : S.attach = (Finset.univ : Finset S) := by ext j; simp
  have hterm : ∀ σ : S → Bool,
      Real.exp (h * ∑ i : S, boolSign (σ i)) *
          (∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ T), boolSign (σ i)) =
        ∏ i : S, (Real.exp (h * boolSign (σ i)) * if i.1 ∈ T then boolSign (σ i) else 1) := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum, hattach, Finset.prod_filter, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : S) (b : Bool) ↦
    Real.exp (h * boolSign b) * if i.1 ∈ T then boolSign b else 1)]
  simp_rw [single_spin_sum_eq h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← Finset.prod_filter, Finset.prod_const]
  have hcard : ((Finset.univ : Finset S).filter (fun i : S ↦ i.1 ∈ T)).card = T.card :=
    Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h12 ↦ Subtype.ext h12)
      fun t ht ↦ ⟨⟨t, hTS ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  rw [hcard]
  have h2c : (2 * Real.cosh h) ^ S.card ≠ 0 := by have := Real.cosh_pos h; positivity
  field_simp [h2c]

/-- Spin-product expectation identity under the tilted product measure $\mathbb P_h$:
$\mathbb E_h[\prod_{e \in \Gamma} \sigma_e] = (\tanh h)^{|\partial \Gamma|}$. -/
theorem tiltedSpinExpect_walshChar_prod {M : MixedSpinOrders} (N : ℕ) (h : ℝ)
    (Γ : Finset (Interaction M N)) :
    tiltedSpinExpect N h (fun σ ↦ ∏ e ∈ Γ, walshChar e.1 σ) =
      Real.tanh h ^ (oddVertices Γ).card := by
  have hwalsh : ∀ σ : Fin N → Bool, (∏ e ∈ Γ, walshChar e.1 σ) =
      ∏ i : Fin N, if i ∈ oddVertices Γ then boolSign (σ i) else 1 := by
    intro σ
    suffices hdeg : (∏ e ∈ Γ, walshChar e.1 σ) = ∏ i : Fin N, boolSign (σ i) ^ hyperDegree Γ i by
      rw [hdeg]
      exact Finset.prod_congr rfl fun i _ ↦ by simp only [boolSign_pow_eq_ite, mem_oddVertices_iff]
    induction Γ using Finset.induction_on with
    | empty => simp
    | @insert e₀ Γ he₀ ih =>
      rw [Finset.prod_insert he₀, ih, walshChar_def]
      have he0 : (∏ i ∈ e₀.1, boolSign (σ i)) =
          ∏ i : Fin N, if i ∈ e₀.1 then boolSign (σ i) else 1 := by
        rw [← Finset.prod_filter]; congr 1; ext i; simp
      rw [he0, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hyperDegree_insert he₀ i, pow_add]; congr 1; split_ifs <;> simp
  rw [tiltedSpinExpect_def]
  have hterm : ∀ σ : Fin N → Bool,
      Real.exp (h * ∑ i : Fin N, boolSign (σ i)) * (∏ e ∈ Γ, walshChar e.1 σ) =
        ∏ i : Fin N,
          (Real.exp (h * boolSign (σ i)) * if i ∈ oddVertices Γ then boolSign (σ i) else 1) := by
    intro σ; rw [hwalsh σ, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin N) (b : Bool) ↦
    Real.exp (h * boolSign b) * if i ∈ oddVertices Γ then boolSign b else 1)]
  simp_rw [single_spin_sum_eq h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.prod_filter, Finset.prod_const]
  have hfilt : (Finset.univ : Finset (Fin N)).filter (fun i ↦ i ∈ oddVertices Γ) = oddVertices Γ :=
    by ext i; simp
  rw [hfilt]
  have h2c : (2 * Real.cosh h) ^ N ≠ 0 := by have := Real.cosh_pos h; positivity
  field_simp [h2c]

/-- General high-temperature cluster expansion for any edge-weight array $\omega$:
$\mathbb E_h[\prod_{e \in \mathcal E_N} (1 + \omega_e \sigma_e)] =
\sum_{\Gamma \subseteq \mathcal E_N} W_h(\Gamma)$. -/
theorem tiltedSpinExpect_prod_one_add_eq_sum_clusterWeight {M : MixedSpinOrders} (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) :
    tiltedSpinExpect N h (fun σ ↦ ∏ e : Interaction M N, (1 + ω e * walshChar e.1 σ)) =
      ∑ Γ : Finset (Interaction M N), clusterWeight h ω Γ := by
  have hexpand : (fun σ : Fin N → Bool ↦ ∏ e : Interaction M N, (1 + ω e * walshChar e.1 σ)) =
      fun σ ↦ ∑ Γ : Finset (Interaction M N),
        clusterEdgeProd ω Γ * ∏ e ∈ Γ, walshChar e.1 σ := by
    ext σ; rw [Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun Γ _ ↦ by rw [Finset.prod_mul_distrib, clusterEdgeProd_def]
  rw [hexpand, tiltedSpinExpect_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [tiltedSpinExpect_const_mul, tiltedSpinExpect_walshChar_prod, clusterWeight_def, mul_comm]

private lemma exp_mul_eq_cosh_mul_one_add_tanh (x : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    Real.exp (x * s) = Real.cosh x * (1 + Real.tanh x * s) := by
  have hch_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · field_simp [hch_ne]; rw [Real.cosh_eq, Real.sinh_eq]; ring
  · rw [mul_neg_one, mul_neg_one]; field_simp [hch_ne]; rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- Representation of $\widehat Z_N$ as a tilted spin expectation
(`\eqref{eq:algorithm-expansion}`, first equality). -/
theorem normPartitionFn_eq_tiltedSpinExpect (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) :
    normPartitionFn M N β h J =
      tiltedSpinExpect N h
        (fun σ ↦ ∏ e : Interaction M N, (1 + edgeWeight M N β J e * walshChar e.1 σ)) := by
  rw [normPartitionFn_def, partitionFn_def, tiltedSpinExpect_def]
  have hpart : ∀ σ : Fin N → Bool,
      Real.exp (β * hamiltonian M N σ J + h * ∑ i : Fin N, boolSign (σ i)) =
        baseNormFactor M N β J * (Real.exp (h * ∑ i : Fin N, boolSign (σ i)) *
          ∏ e : Interaction M N, (1 + edgeWeight M N β J e * walshChar e.1 σ)) := by
    intro σ; rw [Real.exp_add, hamiltonian_eq_sum_univ, Finset.mul_sum, Real.exp_sum]
    have hprod : (∏ e : Interaction M N, Real.exp (β * ((M.coeff e.1.card * J e /
          (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) * walshChar e.1 σ))) =
        baseNormFactor M N β J *
          ∏ e : Interaction M N, (1 + edgeWeight M N β J e * walshChar e.1 σ) := by
      rw [baseNormFactor_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have harg : β * ((M.coeff e.1.card * J e /
          (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) * walshChar e.1 σ) =
          scaledCoupling M N β J e * walshChar e.1 σ := by rw [scaledCoupling_apply]; ring
      rw [harg, exp_mul_eq_cosh_mul_one_add_tanh _ (walshChar_sq e.1 σ), edgeWeight_apply]
    rw [hprod]; ring
  simp_rw [hpart]; rw [← Finset.mul_sum]
  have hbase_ne : baseNormFactor M N β J ≠ 0 := (baseNormFactor_pos M N β J).ne'
  have hch_ne : (2 * Real.cosh h) ^ N ≠ 0 := by have := Real.cosh_pos h; positivity
  field_simp [hbase_ne, hch_ne]

/-- Exact cluster expansion $\widehat Z_N = \sum_{\Gamma \subseteq \mathcal E_N} W_h(\Gamma)$
(`\eqref{eq:algorithm-expansion}`, second equality). -/
theorem normPartitionFn_eq_sum_clusterWeight (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) :
    normPartitionFn M N β h J =
      ∑ Γ : Finset (Interaction M N), clusterWeight h (edgeWeight M N β J) Γ := by
  rw [normPartitionFn_eq_tiltedSpinExpect, tiltedSpinExpect_prod_one_add_eq_sum_clusterWeight]

/-- Strict positivity $\sum_{\Gamma \subseteq \mathcal E_N} W_h(\Gamma) > 0$
(`\eqref{eq:algorithm-expansion}`). -/
theorem sum_clusterWeight_edgeWeight_pos (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) :
    0 < ∑ Γ : Finset (Interaction M N), clusterWeight h (edgeWeight M N β J) Γ := by
  rw [← normPartitionFn_eq_sum_clusterWeight]; exact normPartitionFn_pos M N β h J

/-- Cluster expansion of the local spin average $G(S)$ on $S \subseteq [N]$ (Section 3.2):
$G(S) = \sum_{\Gamma \subseteq \mathcal E_N,\, V(\Gamma) \subseteq S} W_h(\Gamma)$. -/
theorem localSpinAvg_eq_sum_clusterWeight (M : MixedSpinOrders) (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (S : Finset (Fin N)) :
    localSpinAvg M N h ω S =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ ⊆ S),
        clusterWeight h ω Γ := by
  rw [localSpinAvg_def]
  set E_S : Finset (Interaction M N) := Finset.univ.filter (fun e ↦ e.1 ⊆ S)
  have hpow : E_S.powerset =
      (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ ⊆ S) := by
    ext Γ
    rw [Finset.mem_powerset, Finset.mem_filter, usedVertices_def, Finset.biUnion_subset]
    simp [E_S, Finset.subset_iff]
  have hexp_prod : ∀ σ : S → Bool,
      Real.exp (h * ∑ i : S, boolSign (σ i)) *
          (∏ e ∈ E_S, (1 + ω e * ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ e.1), boolSign (σ i))) =
        ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ usedVertices Γ ⊆ S),
          Real.exp (h * ∑ i : S, boolSign (σ i)) * (clusterEdgeProd ω Γ *
            ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ oddVertices Γ), boolSign (σ i)) := by
    intro σ; rw [Finset.prod_one_add, hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.prod_mul_distrib, clusterEdgeProd_def, prod_attach_filter_eq_prod_oddVertices]
  simp_rw [hexp_prod]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  have hsub : oddVertices Γ ⊆ S :=
    (oddVertices_subset_usedVertices Γ).trans (Finset.mem_filter.mp hΓ).2
  have hpull : (∑ x : S → Bool, Real.exp (h * ∑ i : S, boolSign (x i)) *
        (clusterEdgeProd ω Γ *
          ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ oddVertices Γ), boolSign (x i))) =
      clusterEdgeProd ω Γ * ∑ x : S → Bool, Real.exp (h * ∑ i : S, boolSign (x i)) *
        ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ oddVertices Γ), boolSign (x i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, ← mul_assoc, mul_comm (1 / (2 * Real.cosh h) ^ S.card) (clusterEdgeProd ω Γ),
    mul_assoc, local_spin_sum_odd_eq N h S (oddVertices Γ) hsub, clusterWeight_def, mul_comm]

/-- Local spin average on the empty vertex set equals $1$: $G(\varnothing) = 1$. -/
@[simp]
lemma localSpinAvg_empty (M : MixedSpinOrders) (N : ℕ) (h : ℝ) (ω : Interaction M N → ℝ) :
    localSpinAvg M N h ω ∅ = 1 := by
  rw [localSpinAvg_eq_sum_clusterWeight]
  have hfilt : (Finset.univ : Finset (Finset (Interaction M N))).filter
      (fun Γ ↦ usedVertices Γ ⊆ ∅) = {∅} := by
    ext Γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_empty,
      Finset.mem_singleton]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; simp⟩
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hcard : 2 ≤ e.1.card := M.two_le_order e.1.card e.2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < e.1.card)
    exact Finset.notMem_empty i (h0 ▸ (mem_usedVertices_iff Γ i).mpr ⟨e, he, hi⟩)
  rw [hfilt, Finset.sum_singleton, clusterWeight_empty]

/-- Local spin average on the full vertex set $[N]$ equals the full cluster weight sum. -/
lemma localSpinAvg_univ (M : MixedSpinOrders) (N : ℕ) (h : ℝ) (ω : Interaction M N → ℝ) :
    localSpinAvg M N h ω Finset.univ = ∑ Γ : Finset (Interaction M N), clusterWeight h ω Γ := by
  rw [localSpinAvg_eq_sum_clusterWeight]
  have hfilt : (Finset.univ : Finset (Finset (Interaction M N))).filter
      (fun Γ ↦ usedVertices Γ ⊆ Finset.univ) = Finset.univ := by ext Γ; simp
  rw [hfilt]

/-- For disorder weights $\omega_e = \tanh x_e$, $G([N]) = \widehat Z_N$. -/
lemma localSpinAvg_univ_edgeWeight (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) :
    localSpinAvg M N h (edgeWeight M N β J) Finset.univ = normPartitionFn M N β h J := by
  rw [localSpinAvg_univ, normPartitionFn_eq_sum_clusterWeight]

end Expansion

/-! ### Section 2.1: Edge Moments, Disorder Orthogonality, and Truncation Isometry (Lemma 2.1) -/

section Orthogonality

private lemma continuous_tanh_real : Continuous Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma aemeasurable_pi_of_forall {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {c : Ω → ι → ℝ} (hc : ∀ i, AEMeasurable (fun ω ↦ c ω i) P) :
    AEMeasurable (fun ω i ↦ c ω i) P :=
  ⟨fun ω i ↦ (hc i).mk (fun ω ↦ c ω i) ω,
    measurable_pi_iff.mpr fun i ↦ (hc i).measurable_mk,
    (Filter.eventually_all.mpr fun i ↦ (hc i).ae_eq_mk).mono fun _ h ↦ funext h⟩

/-- Under symmetric unit-variance i.i.d. disorder, every interaction weight $\omega_e$ is centered:
$\mathbb E[\omega_e] = 0$. -/
theorem integral_edgeWeight_eq_zero (M : MixedSpinOrders) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β : ℝ) (e : Interaction M N) :
    ∫ ω, edgeWeight M N β (J ω) e ∂P = 0 := by
  set c : ℝ := β * M.coeff e.1.card / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)
  let g : ℝ → ℝ := fun x ↦ Real.tanh (c * x)
  have hg_cont : Continuous g := continuous_tanh_real.comp (continuous_const.mul continuous_id)
  have heq : (fun ω ↦ edgeWeight M N β (J ω) e) = fun ω ↦ g (J ω e) := by
    ext ω; simp [g, c, mul_div_right_comm]
  rw [heq, ← integral_map (hJ.measurable_entry e).aemeasurable hg_cont.aestronglyMeasurable,
    hJ.marginal e]
  have hsymm : ∫ x, g x ∂μ = ∫ x, g (-x) ∂μ := by
    conv_lhs => rw [← hJ.law_symm_unit.symm]
    exact integral_map measurable_neg.aemeasurable hg_cont.aestronglyMeasurable
  have hodd : (fun x : ℝ ↦ g (-x)) = fun x ↦ -g x := by ext x; simp [g, mul_neg, Real.tanh_neg]
  rw [hodd, integral_neg] at hsymm; linarith

/-- Under i.i.d. disorder, $\mathbb E[\omega_e^2] = r_{N, |e|}$. -/
theorem integral_edgeWeight_sq_eq (M : MixedSpinOrders) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β : ℝ) (e : Interaction M N) :
    ∫ ω, (edgeWeight M N β (J ω) e) ^ 2 ∂P = edgeSecondMoment M μ N β e.1.card := by
  let g : ℝ → ℝ :=
    fun x ↦ Real.tanh (β * M.coeff e.1.card * x / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) ^ 2
  have hg_cont : Continuous g :=
    (continuous_tanh_real.comp ((continuous_const.mul continuous_id).div_const _)).pow 2
  have heq : (fun ω ↦ (edgeWeight M N β (J ω) e) ^ 2) = fun ω ↦ g (J ω e) := by ext ω; simp [g]
  rw [heq, ← integral_map (hJ.measurable_entry e).aemeasurable hg_cont.aestronglyMeasurable,
    hJ.marginal e, edgeSecondMoment_def]

/-- Nonnegativity of the edge second moment $r_{N, p} \ge 0$. -/
lemma edgeSecondMoment_nonneg (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ) (β : ℝ) (p : ℕ) :
    0 ≤ edgeSecondMoment M μ N β p := by
  rw [edgeSecondMoment_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound on the edge second moment (`\eqref{eq:edge-second-moment}`):
$r_{N, p} \le \beta_0^2 a_p^2 / N^{p - 1}$. -/
theorem edgeSecondMoment_le_sq (M : MixedSpinOrders) {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {N : ℕ} (hN : 1 ≤ N) {β β₀ : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {p : ℕ} (hp : 2 ≤ p) :
    edgeSecondMoment M μ N β p ≤ β₀ ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1) := by
  have _ := hμ.isProb
  rw [edgeSecondMoment_def]
  set s : ℝ := (N : ℝ) ^ (((p : ℝ) - 1) / 2)
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hs_sq : s ^ 2 = (N : ℝ) ^ (p - 1) := by
    dsimp [s]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
    have hexp : ((p : ℝ) - 1) / 2 * (2 : ℕ) = ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hNp_pos : 0 < (N : ℝ) ^ (p - 1) := pow_pos hN_pos _
  set C : ℝ := β₀ ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1)
  have hint_lhs : Integrable (fun x : ℝ ↦ Real.tanh (β * M.coeff p * x / s) ^ 2) μ := by
    have hcont : Continuous (fun x : ℝ ↦ Real.tanh (β * M.coeff p * x / s) ^ 2) :=
      (continuous_tanh_real.comp ((continuous_const.mul continuous_id).div_const s)).pow 2
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hlt := (abs_tanh_le_abs_and_lt_one (β * M.coeff p * x / s)).2
    nlinarith [abs_nonneg (Real.tanh (β * M.coeff p * x / s))]
  have hpt : ∀ x : ℝ, Real.tanh (β * M.coeff p * x / s) ^ 2 ≤ C * x ^ 2 := by
    intro x
    have h1 : Real.tanh (β * M.coeff p * x / s) ^ 2 ≤ (β * M.coeff p * x / s) ^ 2 := by
      rw [← sq_abs (Real.tanh _), ← sq_abs (β * M.coeff p * x / s)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_tanh_le_abs_and_lt_one (β * M.coeff p * x / s)).1 2
    have h2 : (β * M.coeff p * x / s) ^ 2 =
        (β ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1)) * x ^ 2 := by rw [div_pow, hs_sq]; ring
    have hcoef : β ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1) ≤ C :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ0 hβ 2) (sq_nonneg _)) hNp_pos.le
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)))
  calc ∫ x : ℝ, Real.tanh (β * M.coeff p * x / s) ^ 2 ∂μ
      ≤ ∫ x : ℝ, C * x ^ 2 ∂μ := integral_mono hint_lhs (hμ.sq_integrable.const_mul C) hpt
    _ = C * ∫ x : ℝ, x ^ 2 ∂μ := integral_const_mul C _
    _ = C := by rw [hμ.second_moment, mul_one]

/-- Comparison edge weight bound $r_{N, p} \le \theta^2 \bar r_{N, p}$ (Section 2.2, L340). -/
theorem edgeSecondMoment_le_tempRatio_sq_mul_compEdgeMass (M : MixedSpinOrders) {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {N : ℕ} (hN : 1 ≤ N) {β β₀ : ℝ}
    (hβ₀ : 0 < β₀) (hβ0 : 0 ≤ β) (hβ : β ≤ β₀) {p : ℕ} (hp : 2 ≤ p) :
    edgeSecondMoment M μ N β p ≤ (tempRatio M β₀) ^ 2 * compEdgeMass M β₀ N p := by
  have hc_pos : 0 < compBeta M β₀ := by rw [compBeta_def]; positivity
  have heq : (tempRatio M β₀) ^ 2 * compEdgeMass M β₀ N p =
      β₀ ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1) := by
    rw [tempRatio_def, compEdgeMass_def]; field_simp [hc_pos.ne']
  rw [heq]; exact edgeSecondMoment_le_sq M hμ hN hβ0 hβ hp

/-- Orthogonality of cluster edge products (Lemma 2.1, `\eqref{eq:orthogonality}`):
$\mathbb E[\omega(\Gamma)\omega(\Gamma')] = \mathbf 1_{\{\Gamma = \Gamma'\}}
\prod_{e \in \Gamma} r_{N, |e|}$. -/
theorem integral_clusterEdgeProd_mul (M : MixedSpinOrders) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β : ℝ) (Γ Γ' : Finset (Interaction M N)) :
    ∫ ω, clusterEdgeProd (edgeWeight M N β (J ω)) Γ *
        clusterEdgeProd (edgeWeight M N β (J ω)) Γ' ∂P =
      if Γ = Γ' then ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card else 0 := by
  have _ := hJ.isProb
  let f : Interaction M N → ℝ → ℝ := fun e x ↦
    (if e ∈ Γ then
        Real.tanh (β * M.coeff e.1.card * x / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) else 1) *
      (if e ∈ Γ' then
        Real.tanh (β * M.coeff e.1.card * x / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) else 1)
  have hf_cont : ∀ e : Interaction M N, Continuous (f e) := fun e ↦ by
    have ht : Continuous (fun x : ℝ ↦
        Real.tanh (β * M.coeff e.1.card * x / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2))) :=
      continuous_tanh_real.comp ((continuous_const.mul continuous_id).div_const _)
    dsimp [f]; refine Continuous.mul ?_ ?_ <;> (split_ifs; exacts [ht, continuous_const])
  have hprod_eq : ∀ ω, clusterEdgeProd (edgeWeight M N β (J ω)) Γ *
      clusterEdgeProd (edgeWeight M N β (J ω)) Γ' = ∏ e : Interaction M N, f e (J ω e) := by
    intro ω
    have h1 : ∀ Δ : Finset (Interaction M N), clusterEdgeProd (edgeWeight M N β (J ω)) Δ =
        ∏ e : Interaction M N, if e ∈ Δ then edgeWeight M N β (J ω) e else 1 := fun Δ ↦ by
      rw [clusterEdgeProd_def, ← Finset.prod_filter]; congr 1; ext e; simp
    rw [h1 Γ, h1 Γ', ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ by simp [f]
  simp_rw [hprod_eq]
  rw [hJ.indep.integral_fun_prod_comp (f := f) (fun e ↦ (hJ.measurable_entry e).aemeasurable)
    (fun e ↦ (hf_cont e).aestronglyMeasurable)]
  by_cases hΓ : Γ = Γ'
  · subst hΓ; simp only [↓reduceIte]
    have hfac : ∀ e : Interaction M N,
        (∫ ω, f e (J ω e) ∂P) = if e ∈ Γ then edgeSecondMoment M μ N β e.1.card else 1 := by
      intro e; dsimp [f]
      by_cases he : e ∈ Γ
      · simp only [he, ↓reduceIte, ← sq]
        simpa [edgeWeight_apply] using integral_edgeWeight_sq_eq M N hJ β e
      · simp [he]
    simp_rw [hfac, ← Finset.prod_filter]; congr 1; ext e; simp
  · simp only [hΓ, ↓reduceIte]
    have hdiff : ∃ e₀, (e₀ ∈ Γ ∧ e₀ ∉ Γ') ∨ (e₀ ∉ Γ ∧ e₀ ∈ Γ') := by
      by_contra! hall
      exact hΓ (Finset.ext fun e ↦ ⟨fun h1 ↦ (hall e).1 h1, fun h2 ↦ by
        by_contra h1; exact (hall e).2 h1 h2⟩)
    obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hdiff
    · refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp only [f, h1, h2, ↓reduceIte, mul_one]
      simpa [edgeWeight_apply] using integral_edgeWeight_eq_zero M N hJ β e₀
    · refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp only [f, h1, h2, ↓reduceIte, one_mul]
      simpa [edgeWeight_apply] using integral_edgeWeight_eq_zero M N hJ β e₀

private lemma abs_clusterWeight_edgeWeight_le_one (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) (Γ : Finset (Interaction M N)) :
    |clusterWeight h (edgeWeight M N β J) Γ| ≤ 1 := by
  rw [clusterWeight_def, clusterEdgeProd_def, abs_mul, abs_pow, Finset.abs_prod]
  have h1 : |Real.tanh h| ^ (oddVertices Γ).card ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (abs_tanh_le_abs_and_lt_one h).2.le
  have h2 : ∏ e ∈ Γ, |edgeWeight M N β J e| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
      rw [edgeWeight_apply]; exact (abs_tanh_le_abs_and_lt_one _).2.le
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) h2).trans h1

/-- Second-moment orthogonality with square-integrable random coefficients independent of the
disorder $J$ (Lemma 2.1, `\eqref{eq:random-orthogonality}`). -/
theorem integral_sum_random_clusterWeight_sq (M : MixedSpinOrders) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β h : ℝ) {c : Ω → Finset (Interaction M N) → ℝ}
    (hc_lp : ∀ Γ : Finset (Interaction M N), MemLp (fun ω ↦ c ω Γ) 2 P)
    (hcJ : IndepFun (fun ω Γ ↦ c ω Γ) (fun ω e ↦ J ω e) P) :
    ∫ ω, (∑ Γ : Finset (Interaction M N),
        c ω Γ * clusterWeight h (edgeWeight M N β (J ω)) Γ) ^ 2 ∂P =
      ∑ Γ : Finset (Interaction M N),
        (∫ ω, (c ω Γ) ^ 2 ∂P) * Real.tanh h ^ (2 * (oddVertices Γ).card) *
          ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card := by
  have _ := hJ.isProb
  have hc_aem : AEMeasurable (fun ω Γ ↦ c ω Γ) P :=
    aemeasurable_pi_of_forall fun Γ ↦ (hc_lp Γ).aestronglyMeasurable.aemeasurable
  have hJ_meas : Measurable (fun ω e ↦ J ω e) := measurable_pi_iff.mpr hJ.measurable_entry
  have hW_meas : ∀ Γ : Finset (Interaction M N),
      Measurable (fun y : Interaction M N → ℝ ↦ clusterWeight h (edgeWeight M N β y) Γ) := by
    intro Γ
    simp only [clusterWeight_def, clusterEdgeProd_def, edgeWeight_apply, scaledCoupling_apply]
    refine measurable_const.mul (Finset.measurable_prod Γ fun e _ ↦ ?_)
    exact (continuous_tanh_real.comp
      ((continuous_const.mul continuous_id).div_const _)).measurable.comp (measurable_pi_apply e)
  let term : Finset (Interaction M N) → Finset (Interaction M N) → Ω → ℝ :=
    fun Γ Γ' ω ↦ (c ω Γ * c ω Γ') * (clusterWeight h (edgeWeight M N β (J ω)) Γ *
      clusterWeight h (edgeWeight M N β (J ω)) Γ')
  have hterm_int : ∀ Γ Γ', Integrable (term Γ Γ') P := by
    intro Γ Γ'
    have hdom : Integrable (fun ω ↦ (c ω Γ) ^ 2 + (c ω Γ') ^ 2) P :=
      (hc_lp Γ).integrable_sq.add (hc_lp Γ').integrable_sq
    have hasm : AEStronglyMeasurable (term Γ Γ') P :=
      ((hc_lp Γ).aestronglyMeasurable.mul (hc_lp Γ').aestronglyMeasurable).mul
        (((hW_meas Γ).mul (hW_meas Γ')).comp hJ_meas).aestronglyMeasurable
    refine hdom.mono' hasm (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [term, Real.norm_eq_abs, abs_mul]
    have hw : |clusterWeight h (edgeWeight M N β (J ω)) Γ| *
        |clusterWeight h (edgeWeight M N β (J ω)) Γ'| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _)
        (abs_clusterWeight_edgeWeight_le_one M N β h (J ω) Γ')).trans
        (abs_clusterWeight_edgeWeight_le_one M N β h (J ω) Γ)
    have hcc : |c ω Γ| * |c ω Γ'| ≤ (c ω Γ) ^ 2 + (c ω Γ') ^ 2 := by
      nlinarith [sq_abs (c ω Γ), sq_abs (c ω Γ'), sq_nonneg (|c ω Γ| - |c ω Γ'|)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hw).trans hcc
  have hexpand : ∀ ω, (∑ Γ : Finset (Interaction M N),
      c ω Γ * clusterWeight h (edgeWeight M N β (J ω)) Γ) ^ 2 =
      ∑ Γ : Finset (Interaction M N), ∑ Γ' : Finset (Interaction M N), term Γ Γ' ω := by
    intro ω; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [term]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun Γ _ ↦ integrable_finsetSum _ fun Γ' _ ↦ hterm_int Γ Γ']
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [integral_finsetSum _ fun Γ' _ ↦ hterm_int Γ Γ']
  have heval : ∀ Γ' : Finset (Interaction M N), ∫ ω, term Γ Γ' ω ∂P =
      if Γ = Γ' then (∫ ω, (c ω Γ) ^ 2 ∂P) * Real.tanh h ^ (2 * (oddVertices Γ).card) *
        ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card else 0 := by
    intro Γ'
    let fc : (Finset (Interaction M N) → ℝ) → ℝ := fun u ↦ u Γ * u Γ'
    let fW : (Interaction M N → ℝ) → ℝ :=
      fun y ↦ clusterWeight h (edgeWeight M N β y) Γ * clusterWeight h (edgeWeight M N β y) Γ'
    have hfc_meas : Measurable fc := (measurable_pi_apply Γ).mul (measurable_pi_apply Γ')
    have hfW_meas : Measurable fW := (hW_meas Γ).mul (hW_meas Γ')
    have hfac : ∫ ω, term Γ Γ' ω ∂P = (∫ ω, fc (c ω) ∂P) * (∫ ω, fW (J ω) ∂P) :=
      hcJ.integral_fun_comp_mul_comp hc_aem hJ_meas.aemeasurable
        hfc_meas.aestronglyMeasurable hfW_meas.aestronglyMeasurable
    have hfW_int : ∫ ω, fW (J ω) ∂P =
        (Real.tanh h ^ (oddVertices Γ).card * Real.tanh h ^ (oddVertices Γ').card) *
          (if Γ = Γ' then ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card else 0) := by
      have hrw : (fun ω ↦ fW (J ω)) = fun ω ↦
          (Real.tanh h ^ (oddVertices Γ).card * Real.tanh h ^ (oddVertices Γ').card) *
            (clusterEdgeProd (edgeWeight M N β (J ω)) Γ *
              clusterEdgeProd (edgeWeight M N β (J ω)) Γ') := by
        ext ω; simp only [fW, clusterWeight_def]; ring
      rw [hrw, integral_const_mul, integral_clusterEdgeProd_mul M N hJ β Γ Γ']
    rw [hfac, hfW_int]
    by_cases hΓ : Γ = Γ'
    · subst hΓ; simp only [↓reduceIte, fc, ← sq]; rw [← pow_mul, mul_comm _ 2]; ring
    · simp [hΓ]
  simp_rw [heval]; simp

/-- Product-measure specialization of Lemma 2.1 (`\eqref{eq:random-orthogonality}`) for disorder
$J$ on $(\Omega, P)$ and random coefficients $c$ on $(\Xi, Q)$. -/
theorem integral_prod_sum_random_clusterWeight_sq (M : MixedSpinOrders) (N : ℕ)
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure Q] {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J) (β h : ℝ)
    {c : Ξ → Finset (Interaction M N) → ℝ}
    (hc_lp : ∀ Γ : Finset (Interaction M N), MemLp (fun ξ ↦ c ξ Γ) 2 Q) :
    ∫ z : Ω × Ξ, (∑ Γ : Finset (Interaction M N),
        c z.2 Γ * clusterWeight h (edgeWeight M N β (J z.1)) Γ) ^ 2 ∂(P.prod Q) =
      ∑ Γ : Finset (Interaction M N),
        (∫ ξ, (c ξ Γ) ^ 2 ∂Q) * Real.tanh h ^ (2 * (oddVertices Γ).card) *
          ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card := by
  have _ := hJ.isProb
  have hJ_prod : IsIIDDisorder M N (P.prod Q) μ (fun z : Ω × Ξ ↦ J z.1) := by
    refine ⟨inferInstance, hJ.law_symm_unit,
      fun e ↦ (hJ.measurable_entry e).comp measurable_fst, ?_, fun e ↦ ?_⟩
    · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      have hinter : (⋂ i ∈ S, (fun z : Ω × Ξ ↦ J z.1 i) ⁻¹' sets i) =
          (⋂ i ∈ S, (fun ω : Ω ↦ J ω i) ⁻¹' sets i) ×ˢ (Set.univ : Set Ξ) := by ext ⟨ω, ξ⟩; simp
      have hsingle : ∀ i : Interaction M N,
          (P.prod Q) ((fun z : Ω × Ξ ↦ J z.1 i) ⁻¹' sets i) =
            P ((fun ω : Ω ↦ J ω i) ⁻¹' sets i) := fun i ↦ by
        rw [show (fun z : Ω × Ξ ↦ J z.1 i) ⁻¹' sets i =
          ((fun ω : Ω ↦ J ω i) ⁻¹' sets i) ×ˢ (Set.univ : Set Ξ) by ext ⟨ω, ξ⟩; simp,
          Measure.prod_prod, measure_univ, mul_one]
      rw [hinter, Measure.prod_prod, measure_univ, mul_one,
        (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hJ.indep) S hsets]
      exact Finset.prod_congr rfl fun i _ ↦ (hsingle i).symm
    · rw [show (fun z : Ω × Ξ ↦ J z.1 e) = (fun ω : Ω ↦ J ω e) ∘ Prod.fst from rfl,
        ← Measure.map_map (hJ.measurable_entry e) measurable_fst,
        MeasureTheory.measurePreserving_fst.map_eq, hJ.marginal e]
  have hc_prod : ∀ Γ, MemLp (fun z : Ω × Ξ ↦ c z.2 Γ) 2 (P.prod Q) := fun Γ ↦ (hc_lp Γ).comp_snd P
  have hc_aem : AEMeasurable (fun ξ Γ ↦ c ξ Γ) Q :=
    aemeasurable_pi_of_forall fun Γ ↦ (hc_lp Γ).aestronglyMeasurable.aemeasurable
  have hJ_meas : Measurable (fun ω e ↦ J ω e) := measurable_pi_iff.mpr hJ.measurable_entry
  rw [integral_sum_random_clusterWeight_sq M N hJ_prod β h hc_prod
    (ProbabilityTheory.indepFun_prod₀ hJ_meas.aemeasurable hc_aem).symm]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [show (∫ z : Ω × Ξ, (c z.2 Γ) ^ 2 ∂(P.prod Q)) = ∫ ξ, (c ξ Γ) ^ 2 ∂Q by
    simpa using MeasureTheory.integral_fun_snd (μ := P) (ν := Q) (fun ξ ↦ (c ξ Γ) ^ 2)]

/-- Deterministic truncation isometry (`\eqref{eq:truncation-isometry}`) for any retained family
$\mathcal R \subseteq 2^{\mathcal E_N}$. -/
theorem truncation_isometry (M : MixedSpinOrders) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β h : ℝ) (R : Finset (Finset (Interaction M N))) :
    ∫ ω, (normPartitionFn M N β h (J ω) -
        ∑ Γ ∈ R, clusterWeight h (edgeWeight M N β (J ω)) Γ) ^ 2 ∂P =
      ∑ Γ ∈ Finset.univ \ R,
        Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card := by
  have _ := hJ.isProb
  let c0 : Finset (Interaction M N) → ℝ := fun Γ ↦ if Γ ∈ Finset.univ \ R then 1 else 0
  have hsub : ∀ ω, normPartitionFn M N β h (J ω) -
      ∑ Γ ∈ R, clusterWeight h (edgeWeight M N β (J ω)) Γ =
      ∑ Γ : Finset (Interaction M N), c0 Γ * clusterWeight h (edgeWeight M N β (J ω)) Γ := by
    intro ω; rw [normPartitionFn_eq_sum_clusterWeight, ← Finset.sum_sdiff (Finset.subset_univ R)
      (f := fun Γ ↦ clusterWeight h (edgeWeight M N β (J ω)) Γ), add_sub_cancel_right]
    simp only [c0, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]; congr 1; ext Γ; simp
  simp_rw [hsub]
  rw [integral_sum_random_clusterWeight_sq M N hJ β h (fun Γ ↦ memLp_const (c0 Γ))
    (ProbabilityTheory.indepFun_const_left c0 (fun ω e ↦ J ω e))]
  have hc0_int : ∀ Γ : Finset (Interaction M N),
      (∫ _ : Ω, (c0 Γ) ^ 2 ∂P) * Real.tanh h ^ (2 * (oddVertices Γ).card) *
        (∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) =
      if Γ ∈ Finset.univ \ R then Real.tanh h ^ (2 * (oddVertices Γ).card) *
        ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card else 0 := by
    intro Γ; rw [integral_const, probReal_univ, one_smul]
    split_ifs with hmem
    · simp only [c0, hmem, ↓reduceIte, one_pow, one_mul]
    · simp only [c0, hmem, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
  simp_rw [hc0_int]; rw [← Finset.sum_filter]; congr 1; ext Γ; simp

end Orthogonality

/-! ### Section 2.2: Second Moments and Exponential Edge-Tail Bounds (Proposition 2.2) -/

section SecondMomentAndTail

private lemma one_le_cosh_real (y : ℝ) : 1 ≤ Real.cosh y := by
  rw [Real.cosh_eq]
  have hexp : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp y - Real.exp (-y)), hexp, Real.exp_pos y, Real.exp_pos (-y)]

/-- Tilted external field $\widetilde h = \mathrm{arctanh}((\tanh h)^2)$. -/
noncomputable def tiltedField (h : ℝ) : ℝ := realArctanh (Real.tanh h ^ 2)

lemma tiltedField_def (h : ℝ) : tiltedField h = realArctanh (Real.tanh h ^ 2) := by
  unfold tiltedField; rfl

/-- Hyperbolic tangent of the tilted field: $\tanh \widetilde h = (\tanh h)^2$. -/
@[simp]
lemma tanh_tiltedField (h : ℝ) : Real.tanh (tiltedField h) = Real.tanh h ^ 2 := by
  rw [tiltedField_def]
  have hlt1 : |Real.tanh h| < 1 := (abs_tanh_le_abs_and_lt_one h).2
  exact tanh_realArctanh (by linarith [sq_nonneg (Real.tanh h)])
    (by rw [← sq_abs]; nlinarith [abs_nonneg (Real.tanh h)])

/-- Exact log-cosh formula $\widetilde h = \frac{1}{2} \log \cosh(2h)$ and bounds
$0 \le \widetilde h \le h^2$. -/
lemma tiltedField_eq_and_bounds (h : ℝ) :
    tiltedField h = Real.log (Real.cosh (2 * h)) / 2 ∧
      0 ≤ tiltedField h ∧ tiltedField h ≤ h ^ 2 := by
  have hch_ne : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have hratio : (1 + Real.tanh h ^ 2) / (1 - Real.tanh h ^ 2) = Real.cosh (2 * h) := by
    have hdiff : Real.cosh h ^ 2 - Real.sinh h ^ 2 = 1 := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have hexp : Real.exp h * Real.exp (-h) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination hexp
    have hsum : Real.cosh h ^ 2 + Real.sinh h ^ 2 = Real.cosh (2 * h) := by
      rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, show 2 * h = h + h by ring,
        show -(h + h) = -h + -h by ring, Real.exp_add, Real.exp_add]; ring
    rw [Real.tanh_eq_sinh_div_cosh, div_pow,
      show 1 + Real.sinh h ^ 2 / Real.cosh h ^ 2 = Real.cosh (2 * h) / Real.cosh h ^ 2 by
        field_simp [hch_ne]; linarith,
      show 1 - Real.sinh h ^ 2 / Real.cosh h ^ 2 = 1 / Real.cosh h ^ 2 by
        field_simp [hch_ne]; linarith,
      div_div_div_cancel_right₀ (pow_ne_zero 2 hch_ne), div_one]
  have heq : tiltedField h = Real.log (Real.cosh (2 * h)) / 2 := by
    rw [tiltedField_def, realArctanh_def, hratio]
  exact ⟨heq, heq ▸ div_nonneg (Real.log_nonneg (one_le_cosh_real (2 * h))) zero_le_two,
    by rw [heq]; linarith [log_cosh_le_sq_div_two (2 * h)]⟩

private lemma factorial_le_pow_sub_one {p : ℕ} (hp : 2 ≤ p) : p.factorial ≤ p ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hp with h2 | hgt
    · obtain rfl : k = 1 := by omega
      decide
    · calc (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        _ ≤ (k + 1) * k ^ (k - 1) := Nat.mul_le_mul_left (k + 1) (ih (by omega))
        _ ≤ (k + 1) * (k + 1) ^ (k - 1) :=
            Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ k) (k - 1))
        _ = (k + 1) ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

private lemma compEdgeMass_lt_one {M : MixedSpinOrders} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) {N : ℕ} (hN : M.maxOrder ≤ N)
    {p : ℕ} (hp : p ∈ M.orders) :
    0 ≤ compEdgeMass M β₀ N p ∧ compEdgeMass M β₀ N p < 1 := by
  have hp2 : 2 ≤ p := M.two_le_order p hp
  have hpN : p ≤ N := (M.le_maxOrder hp).trans hN
  have hNp_pos : 0 < (N : ℝ) ^ (p - 1) := pow_pos (by exact_mod_cast (by omega : 0 < N)) _
  refine ⟨by rw [compEdgeMass_def]; positivity, ?_⟩
  obtain ⟨_, _, hc_sq⟩ := compBeta_bounds hβ₀ hsq
  have hc_xi : (compBeta M β₀) ^ 2 * structureFun M 1 < Real.log 2 :=
    (lt_div_iff₀ (structureFun_pos M zero_lt_one)).mp
      (hc_sq.trans_le (secondMomentThresholdSq_le_log_two_div M))
  have hlog2_lt_one : Real.log 2 < 1 :=
    (Real.log_exp 1) ▸ Real.log_lt_log two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hsingle : (M.coeff p) ^ 2 / (p.factorial : ℝ) ≤ structureFun M 1 := by
    rw [structureFun_def, show (M.coeff p) ^ 2 / (p.factorial : ℝ) =
      (M.coeff p) ^ 2 * (1 : ℝ) ^ p / (p.factorial : ℝ) by ring]
    exact Finset.single_le_sum
      (f := fun q ↦ (M.coeff q) ^ 2 * (1 : ℝ) ^ q / (q.factorial : ℝ)) (fun q _ ↦ by positivity) hp
  have hprod_lt : (compBeta M β₀) ^ 2 * ((M.coeff p) ^ 2 / (p.factorial : ℝ)) < 1 :=
    (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)).trans_lt (hc_xi.trans hlog2_lt_one)
  have hpf : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hnum_lt_fac : (compBeta M β₀) ^ 2 * (M.coeff p) ^ 2 < (p.factorial : ℝ) :=
    (div_lt_one hpf).mp (by simpa [mul_div_assoc] using hprod_lt)
  have hfac_le_N : (p.factorial : ℝ) ≤ (N : ℝ) ^ (p - 1) := by
    exact_mod_cast (factorial_le_pow_sub_one hp2).trans (Nat.pow_le_pow_left hpN (p - 1))
  rw [compEdgeMass_def, div_lt_one hNp_pos]; exact hnum_lt_fac.trans_le hfac_le_N

private lemma card_nonInjective_tuples_le (N : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ((Finset.univ : Finset (Fin p → Fin N)).filter (fun f ↦ ¬ Function.Injective f)).card ≤
      Nat.choose p 2 * N ^ (p - 1) := by
  let OrdPairs : Finset (Fin p × Fin p) := Finset.univ.filter (fun ab ↦ ab.1 < ab.2)
  have hcard_pairs : OrdPairs.card = Nat.choose p 2 := by
    let UpperPairs : Finset (Fin p × Fin p) := Finset.univ.filter (fun ab ↦ ab.2 < ab.1)
    have hunion : OrdPairs ∪ UpperPairs = (Finset.univ : Finset (Fin p)).offDiag := by
      ext ⟨a, b⟩; simp only [OrdPairs, UpperPairs, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_offDiag]
      exact ⟨fun h ↦ h.elim ne_of_lt (fun hba ↦ (ne_of_lt hba).symm), lt_or_gt_of_ne⟩
    have hdisj : Disjoint OrdPairs UpperPairs := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hswap : UpperPairs = OrdPairs.image Prod.swap := by
      ext ⟨a, b⟩; simp only [UpperPairs, OrdPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun hba ↦ ⟨b, a, hba, rfl, rfl⟩, fun ⟨_, _, hcd, hc, hd⟩ ↦ hc ▸ hd ▸ hcd⟩
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, hswap,
      Finset.card_image_of_injective _ Prod.swap_injective] at h1
    have hchoose : 2 * Nat.choose p 2 = p * (p - 1) := by
      have hdiv : 2 ∣ p * (p - 1) := by
        rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp; ring⟩
      simpa [Nat.choose_two_right] using Nat.mul_div_cancel' hdiv
    have hp_sub : p * p - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hsub : (Finset.univ : Finset (Fin p → Fin N)).filter (fun f ↦ ¬ Function.Injective f) ⊆
      OrdPairs.biUnion (fun ab ↦ Finset.univ.filter (fun f : Fin p → Fin N ↦ f ab.1 = f ab.2)) := by
    intro f hf
    obtain ⟨_, j₁, j₂, hfeq, hjne⟩ : f ∈ Finset.univ ∧ ∃ j₁ j₂, f j₁ = f j₂ ∧ j₁ ≠ j₂ := by
      simpa [Function.Injective] using Finset.mem_filter.mp hf
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · exact ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq⟩⟩
    · exact ⟨(j₂, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq.symm⟩⟩
  have hfiber : ∀ ab ∈ OrdPairs,
      (Finset.univ.filter (fun f : Fin p → Fin N ↦ f ab.1 = f ab.2)).card ≤ N ^ (p - 1) := by
    intro ⟨a, b⟩ hab
    have hab_ne : a ≠ b := ne_of_lt (Finset.mem_filter.mp hab).2
    let dom : Finset (Fin p) := Finset.univ.erase b
    let res : (Fin p → Fin N) → (dom → Fin N) := fun f j ↦ f j.1
    have hinj : Set.InjOn res
        (Finset.univ.filter (fun f : Fin p → Fin N ↦ f a = f b) : Set (Fin p → Fin N)) := by
      intro f₁ hf₁ f₂ hf₂ heq; refine funext fun j ↦ ?_
      by_cases hjb : j = b
      · subst hjb
        rw [← (Finset.mem_filter.mp hf₁).2, ← (Finset.mem_filter.mp hf₂).2]
        exact congr_fun heq ⟨a, Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩⟩
      · exact congr_fun heq ⟨j, Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ j⟩⟩
    have hle := Finset.card_le_card_of_injOn res (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin] at hle
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hfiber).trans_eq (by rw [Finset.sum_const, hcard_pairs, smul_eq_mul])))

private lemma sum_injective_tuples_eq_factorial_mul (M : MixedSpinOrders) (N : ℕ)
    {p : ℕ} (hp : p ∈ M.orders) (σ : Fin N → Bool) :
    (∑ f ∈ (Finset.univ : Finset (Fin p → Fin N)).filter (fun f ↦ Function.Injective f),
        ∏ j : Fin p, boolSign (σ (f j))) =
      (p.factorial : ℝ) * ∑ e ∈ interactionsOfOrder M N p, walshChar e.1 σ := by
  let Inj : Finset (Fin p → Fin N) := Finset.univ.filter (fun f ↦ Function.Injective f)
  let PowP : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard p
  have hmaps : ∀ f ∈ Inj, Finset.univ.image f ∈ PowP := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ,
        Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_sum : ∀ s ∈ PowP,
      (∑ f ∈ Inj.filter (fun f ↦ Finset.univ.image f = s), ∏ j : Fin p, boolSign (σ (f j))) =
        (p.factorial : ℝ) * walshChar s σ := by
    intro s hs
    have hs_card : s.card = p := (Finset.mem_powersetCard.mp hs).2
    have hval : ∀ f ∈ Inj.filter (fun f ↦ Finset.univ.image f = s),
        (∏ j : Fin p, boolSign (σ (f j))) = walshChar s σ := fun f hf ↦ by
      obtain ⟨hf_inj, hf_img⟩ := Finset.mem_filter.mp hf
      rw [walshChar_def, ← hf_img,
        Finset.prod_image fun _ _ _ _ h ↦ (Finset.mem_filter.mp hf_inj).2 h]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]; congr 1
    let es : Fin p ≃ s :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hs_card])
    have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin p))).card = p.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hcard_perm : (Inj.filter (fun f ↦ Finset.univ.image f = s)).card = p.factorial := by
      rw [← hperm_card]
      refine (Finset.card_bij (fun (g : Equiv.Perm (Fin p)) _ ↦ fun j ↦ (es (g j)).1)
        (fun g _ ↦ ?_) (fun g₁ _ g₂ _ heq ↦ ?_) (fun f hf ↦ ?_)).symm
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Subtype.val_injective.comp (es.injective.comp g.injective)⟩, ?_⟩
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (es (g j)).2, fun hx ↦ ⟨g.symm (es.symm ⟨x, hx⟩), by simp⟩⟩
      · exact Equiv.ext fun j ↦ es.injective (Subtype.ext (congr_fun heq j))
      · obtain ⟨hf_inj, hf_img⟩ := Finset.mem_filter.mp hf
        have hinj : Function.Injective f := (Finset.mem_filter.mp hf_inj).2
        have hmem_s : ∀ j : Fin p, f j ∈ s := fun j ↦
          hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
        let u : Fin p → Fin p := fun j ↦ es.symm ⟨f j, hmem_s j⟩
        have hu_inj : Function.Injective u := fun _ _ hu ↦ by
          have h1 := congr_arg es hu
          simp only [u, Equiv.apply_symm_apply, Subtype.mk.injEq] at h1; exact hinj h1
        refine ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu_inj),
          Finset.mem_univ _, funext fun j ↦ ?_⟩
        change (es (es.symm ⟨f j, hmem_s j⟩)).1 = f j; simp
    exact_mod_cast hcard_perm
  rw [Finset.sum_congr rfl hfiber_sum, ← Finset.mul_sum]; congr 1
  rw [← Finset.sum_coe_sort PowP, ← (interactionsOfOrderEquiv M N hp).sum_comp,
    ← Finset.sum_coe_sort (interactionsOfOrder M N p)]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

private lemma sum_compEdgeMass_walshChar_le (M : MixedSpinOrders) (β₀ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (σ : Fin N → Bool) :
    (∑ e : Interaction M N, compEdgeMass M β₀ N e.1.card * walshChar e.1 σ) ≤
      (compBeta M β₀) ^ 2 * (N : ℝ) *
        structureFun M ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ)) +
        (compBeta M β₀) ^ 2 * diagRemainder M := by
  set SN : ℝ := ∑ i : Fin N, boolSign (σ i)
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsplit_e : (∑ e : Interaction M N, compEdgeMass M β₀ N e.1.card * walshChar e.1 σ) =
      ∑ p ∈ M.orders, compEdgeMass M β₀ N p * ∑ e ∈ interactionsOfOrder M N p, walshChar e.1 σ := by
    rw [univ_interactions_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_interactionsOfOrder M N)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [(mem_interactionsOfOrder_iff M N p e).mp he]
  rw [hsplit_e, structureFun_def, diagRemainder_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp2 : 2 ≤ p := M.two_le_order p hp
  set Rp : ℝ := ∑ f ∈ (Finset.univ : Finset (Fin p → Fin N)).filter
    (fun f ↦ ¬ Function.Injective f), ∏ j : Fin p, boolSign (σ (f j))
  have hpow : SN ^ p =
      (p.factorial : ℝ) * (∑ e ∈ interactionsOfOrder M N p, walshChar e.1 σ) + Rp := by
    dsimp [Rp]
    rw [← sum_injective_tuples_eq_factorial_mul M N hp σ, Finset.sum_filter_add_sum_filter_not]
    exact Fintype.sum_pow (fun i : Fin N ↦ boolSign (σ i)) p
  have hRp_abs : |Rp| ≤ (Nat.choose p 2 : ℝ) * (N : ℝ) ^ (p - 1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((by simp [Finset.abs_prod, abs_boolSign] :
      (∑ f ∈ (Finset.univ : Finset (Fin p → Fin N)).filter (fun f ↦ ¬ Function.Injective f),
        |∏ j : Fin p, boolSign (σ (f j))|) =
      (((Finset.univ : Finset (Fin p → Fin N)).filter
        (fun f ↦ ¬ Function.Injective f)).card : ℝ)).trans_le
      (by exact_mod_cast card_nonInjective_tuples_le N hp2))
  have hpf_pos : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hchoose_div : (Nat.choose p 2 : ℝ) / (p.factorial : ℝ) =
      1 / (2 * ((p - 2).factorial : ℝ)) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    have hch : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := by
      have hdiv : 2 ∣ (k + 2) * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + 1) * (m + m + 1), by ring⟩
        · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
      simpa [Nat.choose_two_right] using Nat.mul_div_cancel' hdiv
    have hch_r : (2 : ℝ) * (Nat.choose (k + 2) 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
      exact_mod_cast hch
    have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hk_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    have hk12 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; rw [hfac]; field_simp [hk_ne, hk12]; linarith [hch_r]
  have hsum_le : (∑ e ∈ interactionsOfOrder M N p, walshChar e.1 σ) ≤
      SN ^ p / (p.factorial : ℝ) + (N : ℝ) ^ (p - 1) / (2 * ((p - 2).factorial : ℝ)) := by
    rw [show (∑ e ∈ interactionsOfOrder M N p, walshChar e.1 σ) =
      (SN ^ p - Rp) / (p.factorial : ℝ) by rw [eq_div_iff hpf_pos.ne']; linarith [hpow],
      sub_eq_add_neg, add_div]
    exact add_le_add le_rfl ((div_le_div_of_nonneg_right ((neg_le_abs Rp).trans hRp_abs)
      hpf_pos.le).trans_eq (by rw [mul_div_right_comm, hchoose_div]; ring))
  have hmass_nn : 0 ≤ compEdgeMass M β₀ N p := by rw [compEdgeMass_def]; positivity
  refine (mul_le_mul_of_nonneg_left hsum_le hmass_nn).trans_eq ?_
  rw [compEdgeMass_def, div_pow, show (N : ℝ) ^ p = (N : ℝ) * (N : ℝ) ^ (p - 1) by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']]
  have hNp1_ne : (N : ℝ) ^ (p - 1) ≠ 0 := (pow_pos hN_pos _).ne'
  field_simp [hNp1_ne, hN_pos.ne', hpf_pos.ne']

private lemma cubeExpect_exp_mul_spinSum (N : ℕ) (u : ℝ) :
    cubeExpect (fun σ : Fin N → Bool ↦ Real.exp (u * ∑ i : Fin N, boolSign (σ i))) =
      (Real.cosh u) ^ N := by
  have h1 := tiltedSpinExpect_walshChar_prod (M := skOrders) N u ∅
  simp only [Finset.prod_empty, oddVertices_empty, Finset.card_empty, pow_zero,
    tiltedSpinExpect_eq_cubeExpect_div, mul_one] at h1
  exact (div_eq_one_iff_eq (pow_ne_zero N (Real.cosh_pos u).ne')).mp h1

/-- Rademacher Chernoff bound on the uniform hypercube: for every $x \in [0, 1]$,
$\mathbb P_0(\sum_{i=1}^N \sigma_i \ge N x) \le e^{-N I(x)}$. -/
theorem rademacher_chernoff_le (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (((Finset.univ : Finset (Fin N → Bool)).filter
        (fun σ ↦ (N : ℝ) * x ≤ ∑ i : Fin N, boolSign (σ i))).card : ℝ) / (2 : ℝ) ^ N ≤
      Real.exp (-(N : ℝ) * signEntropy x) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
  · have hsub : (Finset.univ : Finset (Fin N → Bool)).filter
        (fun σ ↦ (N : ℝ) * 1 ≤ ∑ i : Fin N, boolSign (σ i)) ⊆ {fun _ ↦ false} := by
      intro σ hσ; rw [Finset.mem_filter] at hσ; rw [Finset.mem_singleton]
      by_contra hne
      have hex : ∃ i : Fin N, σ i = true := by
        by_contra! hall; exact hne (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
      obtain ⟨i₀, hi₀⟩ := hex
      have hlt : (∑ i : Fin N, boolSign (σ i)) < ∑ _ : Fin N, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ ↦ by cases σ i <;> simp [boolSign_false, boolSign_true])
          ⟨i₀, Finset.mem_univ i₀, by simp [hi₀, boolSign_true]⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
      linarith [hσ.2]
    have hcard_le : (((Finset.univ : Finset (Fin N → Bool)).filter
        (fun σ ↦ (N : ℝ) * 1 ≤ ∑ i : Fin N, boolSign (σ i))).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    rw [signEntropy_one, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
    simpa [one_div] using div_le_div_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ 2 ^ N)
  · set t : ℝ := (Real.log (1 + x) - Real.log (1 - x)) / 2
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have ht_nn : 0 ≤ t := by dsimp [t]; linarith [Real.log_le_log h1m (by linarith : 1 - x ≤ 1 + x)]
    set F := (Finset.univ : Finset (Fin N → Bool)).filter
      (fun σ ↦ (N : ℝ) * x ≤ ∑ i : Fin N, boolSign (σ i))
    have hmarkov_sum : (F.card : ℝ) * Real.exp (t * ((N : ℝ) * x)) ≤
        ∑ σ : Fin N → Bool, Real.exp (t * ∑ i : Fin N, boolSign (σ i)) :=
      (by simp : (F.card : ℝ) * Real.exp (t * ((N : ℝ) * x)) =
        ∑ _ ∈ F, Real.exp (t * ((N : ℝ) * x))).trans_le
        ((Finset.sum_le_sum fun σ hσ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 ht_nn)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le))
    have hmarkov : ((F.card : ℝ) / (2 : ℝ) ^ N) * Real.exp (t * ((N : ℝ) * x)) ≤
        (Real.cosh t) ^ N := by
      rw [← cubeExpect_exp_mul_spinSum N t, cubeExpect_def, Fintype.card_fin,
        sum_boolCube_congr_inst (i1 := BooleanFunction.instFintypeBoolCube) (i2 := Pi.instFintype),
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hmarkov_sum (by positivity)
    have hlegendre : t * x - Real.log (Real.cosh t) = signEntropy x := by
      have hrat : 0 < (1 + x) / (1 - x) := div_pos h1p h1m
      set u : ℝ := Real.sqrt ((1 + x) / (1 - x))
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hrat
      have ht_u : t = Real.log u := by
        dsimp [t, u]; rw [Real.log_sqrt hrat.le, Real.log_div h1p.ne' h1m.ne']
      have hu_sq : u ^ 2 * (1 - x) = 1 + x := by
        dsimp [u]; rw [Real.sq_sqrt hrat.le, div_mul_cancel₀ _ h1m.ne']
      have hcosh : Real.cosh t = 1 / ((1 - x) * u) := by
        rw [ht_u, Real.cosh_eq, Real.exp_neg, Real.exp_log hu_pos]
        field_simp [hu_pos.ne', h1m.ne']; nlinarith [hu_sq]
      rw [hcosh, one_div, Real.log_inv, Real.log_mul h1m.ne' hu_pos.ne', ← ht_u, signEntropy_def]
      dsimp [t]; ring
    rw [show (Real.cosh t) ^ N = Real.exp ((N : ℝ) * Real.log (Real.cosh t)) by
      rw [Real.exp_nat_mul, Real.exp_log (Real.cosh_pos t)]] at hmarkov
    have hdiv := (le_div_iff₀ (Real.exp_pos (t * ((N : ℝ) * x)))).mpr hmarkov
    rwa [← Real.exp_sub, show (N : ℝ) * Real.log (Real.cosh t) - t * ((N : ℝ) * x) =
      -(N : ℝ) * signEntropy x by rw [← hlegendre]; ring] at hdiv

private lemma spin_entropy_tail_le (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ (N : ℝ) * Real.log 2) :
    (((Finset.univ : Finset (Fin N → Bool)).filter
        (fun σ ↦ t < (N : ℝ) *
          signEntropy ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ)))).card : ℝ) / (2 : ℝ) ^ N ≤
      2 * Real.exp (-t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hempty : (Finset.univ : Finset (Fin 0 → Bool)).filter
        (fun σ ↦ t < ((0 : ℕ) : ℝ) *
          signEntropy ((∑ i : Fin 0, boolSign (σ i)) / ((0 : ℕ) : ℝ))) = ∅ := by
      ext σ; simp [not_lt.mpr ht0]
    rw [hempty]; simp only [Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  · have hNr_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hy0 : signEntropy 0 ≤ t / (N : ℝ) := by simp [div_nonneg ht0 hNr_pos.le]
    have hy1 : t / (N : ℝ) ≤ signEntropy 1 := by
      rw [signEntropy_one, div_le_iff₀ hNr_pos, mul_comm]; exact ht1
    obtain ⟨x, ⟨hx0, hx1⟩, hx_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (continuousOn_signEntropy.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)) ⟨hy0, hy1⟩
    have hNx : (N : ℝ) * signEntropy x = t := by rw [hx_eq, mul_div_cancel₀ _ hNr_pos.ne']
    let Fpos := (Finset.univ : Finset (Fin N → Bool)).filter
      (fun σ ↦ (N : ℝ) * x ≤ ∑ i : Fin N, boolSign (σ i))
    let Fneg := (Finset.univ : Finset (Fin N → Bool)).filter
      (fun σ ↦ (N : ℝ) * x ≤ -(∑ i : Fin N, boolSign (σ i)))
    have hFneg_card : Fneg.card = Fpos.card := by
      refine Finset.card_bij (fun σ _ i ↦ !(σ i)) (fun σ hσ ↦ ?_)
        (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congr_arg Bool.not (congr_fun h i))
        (fun σ hσ ↦ ⟨fun i ↦ !(σ i), ?_, funext fun i ↦ by simp⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [boolSign_not, Finset.sum_neg_distrib]; exact (Finset.mem_filter.mp hσ).2
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [boolSign_not, Finset.sum_neg_distrib, neg_neg]
        exact (Finset.mem_filter.mp hσ).2
    have hsub : (Finset.univ : Finset (Fin N → Bool)).filter
        (fun σ ↦ t < (N : ℝ) *
          signEntropy ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ))) ⊆ Fpos ∪ Fneg := by
      intro σ hσ
      have hgt : t < (N : ℝ) * signEntropy ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ)) :=
        (Finset.mem_filter.mp hσ).2
      set m : ℝ := |(∑ i : Fin N, boolSign (σ i)) / (N : ℝ)|
      have hm1 : m ≤ 1 := by
        dsimp [m]; rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_boolSign])
      have hIm : signEntropy ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ)) = signEntropy m := by
        dsimp [m]; rcases le_total 0 ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ)) with hnn | hnp
        · rw [abs_of_nonneg hnn]
        · rw [abs_of_nonpos hnp, signEntropy_neg]
      rw [← hNx, hIm] at hgt
      have hIx_lt : signEntropy x < signEntropy m := lt_of_mul_lt_mul_left hgt hNr_pos.le
      have hxm : x < m := by
        by_contra! hmx
        exact not_le_of_gt hIx_lt
          (strictMonoOn_signEntropy.monotoneOn ⟨abs_nonneg _, hm1⟩ ⟨hx0, hx1⟩ hmx)
      have habs_gt : (N : ℝ) * x < |∑ i : Fin N, boolSign (σ i)| := by
        dsimp [m] at hxm; rwa [abs_div, abs_of_pos hNr_pos, lt_div_iff₀ hNr_pos, mul_comm] at hxm
      rw [Finset.mem_union]
      rcases le_total 0 (∑ i : Fin N, boolSign (σ i)) with hs | hs
      · rw [abs_of_nonneg hs] at habs_gt
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, habs_gt.le⟩)
      · rw [abs_of_nonpos hs] at habs_gt
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, habs_gt.le⟩)
    have hcard : (((Finset.univ : Finset (Fin N → Bool)).filter
        (fun σ ↦ t < (N : ℝ) *
          signEntropy ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ)))).card : ℝ) ≤
        2 * (Fpos.card : ℝ) := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le Fpos Fneg)
      rw [hFneg_card, ← two_mul] at h1; exact_mod_cast h1
    exact (div_le_div_of_nonneg_right hcard (by positivity)).trans
      ((mul_div_assoc _ _ _).trans_le
        ((mul_le_mul_of_nonneg_left (rademacher_chernoff_le N hx0 hx1) zero_le_two).trans_eq
          (by rw [neg_mul, hNx])))

private lemma cubeExpect_exp_mul_spinEntropy_le (N : ℕ) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    cubeExpect (fun σ : Fin N → Bool ↦
      Real.exp (v * ((N : ℝ) * signEntropy ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ))))) ≤
      1 + 2 * v / (1 - v) := by
  let X : (Fin N → Bool) → ℝ :=
    fun σ ↦ (N : ℝ) * signEntropy ((∑ i : Fin N, boolSign (σ i)) / (N : ℝ))
  set B : ℝ := (N : ℝ) * Real.log 2
  have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num))
  have hX_bounds : ∀ σ : Fin N → Bool, 0 ≤ X σ ∧ X σ ≤ B := fun σ ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp [X, B]
    · have hNr_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have habs : |(∑ i : Fin N, boolSign (σ i)) / (N : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_boolSign])
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      exact ⟨mul_nonneg hNr_pos.le (signEntropy_nonneg hlo hhi),
        mul_le_mul_of_nonneg_left (signEntropy_le_log_two hlo hhi) hNr_pos.le⟩
  let g : (Fin N → Bool) → ℝ → ℝ := fun σ t ↦ if t < X σ then v * Real.exp (v * t) else 0
  have hind_int : ∀ (a c d : ℝ),
      IntervalIntegrable (fun t : ℝ ↦ if t < a then v * Real.exp (v * t) else 0) volume c d := by
    intro a c d
    have hcont : Continuous (fun t : ℝ ↦ v * Real.exp (v * t)) := by fun_prop
    rw [IntervalIntegrable, show (fun t : ℝ ↦ if t < a then v * Real.exp (v * t) else 0) =
      Set.indicator (Set.Iio a) (fun t : ℝ ↦ v * Real.exp (v * t)) by ext t; simp [Set.indicator]]
    exact ⟨hcont.integrableOn_Ioc.indicator measurableSet_Iio,
      hcont.integrableOn_Ioc.indicator measurableSet_Iio⟩
  have hg_int_B : ∀ σ : Fin N → Bool, Integrable (g σ) (volume.restrict (Set.Ioc 0 B)) :=
    fun σ ↦ (hind_int (X σ) 0 B).1
  have hlayer : ∀ σ : Fin N → Bool, Real.exp (v * X σ) - 1 = ∫ t in Set.Ioc 0 B, g σ t := by
    intro σ; obtain ⟨ha0, haB⟩ := hX_bounds σ
    rw [← intervalIntegral.integral_of_le hB_nn,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hind_int (X σ) 0 (X σ)) (hind_int (X σ) (X σ) B)]
    have hleft : (∫ t in (0 : ℝ)..(X σ), g σ t) = Real.exp (v * X σ) - 1 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun t ↦ v * Real.exp (v * t)) ha0
        (fun t ht ↦ by simp [g, ht.2])]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (X σ),
          HasDerivAt (fun s ↦ Real.exp (v * s)) (v * Real.exp (v * t)) t := fun t _ ↦ by
        have h1 := ((hasDerivAt_id' t).const_mul v).exp
        rw [show Real.exp (v * t) * (v * 1) = v * Real.exp (v * t) by ring] at h1
        exact h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun _ ↦ rfl))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t ↦ v * Real.exp (v * t)).intervalIntegrable 0 (X σ)),
        mul_zero, Real.exp_zero]
    have hright : (∫ t in (X σ)..B, g σ t) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (0 : ℝ)) haB
        (fun t ht ↦ by simp [g, not_lt.mpr ht.1.le]), intervalIntegral.integral_zero]
    rw [hleft, hright, add_zero]
  have h1mv_pos : 0 < 1 - v := by linarith
  have hdom_int : IntervalIntegrable (fun t : ℝ ↦ 2 * v * Real.exp (-(1 - v) * t)) volume 0 B :=
    (by fun_prop : Continuous fun t : ℝ ↦ 2 * v * Real.exp (-(1 - v) * t)).intervalIntegrable 0 B
  have hexpect_sub : cubeExpect (fun σ : Fin N → Bool ↦ Real.exp (v * X σ)) - 1 ≤
      ∫ t in (0 : ℝ)..B, 2 * v * Real.exp (-(1 - v) * t) := by
    have hexp_lhs : cubeExpect (fun σ : Fin N → Bool ↦ Real.exp (v * X σ)) - 1 =
        cubeExpect (fun σ : Fin N → Bool ↦ Real.exp (v * X σ) - 1) := by
      rw [cubeExpect_sub, cubeExpect_const]
    rw [hexp_lhs, cubeExpect_def, Fintype.card_fin,
      sum_boolCube_congr_inst (i1 := BooleanFunction.instFintypeBoolCube) (i2 := Pi.instFintype)]
    simp_rw [hlayer]
    rw [← integral_finsetSum Finset.univ (fun σ _ ↦ hg_int_B σ), ← integral_div,
      intervalIntegral.integral_of_le hB_nn]
    refine integral_mono_ae ((integrable_finsetSum Finset.univ fun σ _ ↦ hg_int_B σ).div_const _)
      hdom_int.1 ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    dsimp only
    rw [show (∑ σ : Fin N → Bool, g σ t) / (2 : ℝ) ^ N =
      (((Finset.univ : Finset (Fin N → Bool)).filter (fun σ ↦ t < X σ)).card : ℝ) /
        (2 : ℝ) ^ N * (v * Real.exp (v * t)) by
      simp only [g, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]]
    calc (((Finset.univ : Finset (Fin N → Bool)).filter (fun σ ↦ t < X σ)).card : ℝ) /
            (2 : ℝ) ^ N * (v * Real.exp (v * t))
        ≤ (2 * Real.exp (-t)) * (v * Real.exp (v * t)) :=
          mul_le_mul_of_nonneg_right (spin_entropy_tail_le N ht.1.le ht.2) (by positivity)
      _ = 2 * v * (Real.exp (-t) * Real.exp (v * t)) := by ring
      _ = 2 * v * Real.exp (-(1 - v) * t) := by rw [← Real.exp_add]; congr 2; ring
  have heval_dom : (∫ t in (0 : ℝ)..B, 2 * v * Real.exp (-(1 - v) * t)) ≤ 2 * v / (1 - v) := by
    let F : ℝ → ℝ := fun t ↦ -(2 * v / (1 - v)) * Real.exp (-(1 - v) * t)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) B, HasDerivAt F (2 * v * Real.exp (-(1 - v) * t)) t := by
      intro t _
      have h1 := (((hasDerivAt_id' t).const_mul (-(1 - v))).exp).const_mul (-(2 * v / (1 - v)))
      rw [show -(2 * v / (1 - v)) * (Real.exp (-(1 - v) * t) * (-(1 - v) * 1)) =
        2 * v * Real.exp (-(1 - v) * t) by field_simp [h1mv_pos.ne']] at h1
      exact h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun _ ↦ rfl))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hdom_int]; dsimp [F]
    rw [mul_zero, Real.exp_zero, mul_one]
    have hpos : 0 < (2 * v / (1 - v)) * Real.exp (-(1 - v) * B) := by positivity
    linarith
  linarith [hexpect_sub, heval_dom]

/-- Uniform comparison cluster-mass bound (Proposition 2.2, `\eqref{eq:total-mass}`): for every
$N \ge P$ and $|h| \le \rho_0 N^{-1/4}$,
$\sum_{\Gamma \subseteq \mathcal E_N} (\tanh h)^{2|\partial \Gamma|}
\prod_{e \in \Gamma} \bar r_{N, |e|} \le C_+$. -/
theorem sum_compEdgeMass_le_massBoundConst (M : MixedSpinOrders) {β₀ ρ₀ : ℝ}
    (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    {N : ℕ} (hN : M.maxOrder ≤ N) {h : ℝ}
    (hh : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) :
    (∑ Γ : Finset (Interaction M N),
        Real.tanh h ^ (2 * (oddVertices Γ).card) *
          ∏ e ∈ Γ, compEdgeMass M β₀ N e.1.card) ≤
      massBoundConst M β₀ ρ₀ := by
  have hN1 : 1 ≤ N := by have := M.two_le_maxOrder.trans hN; omega
  have hNr_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set th : ℝ := tiltedField h
  have hth := tiltedField_eq_and_bounds h
  have hsum_eq_expect : (∑ Γ : Finset (Interaction M N),
        Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, compEdgeMass M β₀ N e.1.card) =
      tiltedSpinExpect N th
        (fun σ ↦ ∏ e : Interaction M N, (1 + compEdgeMass M β₀ N e.1.card * walshChar e.1 σ)) := by
    rw [tiltedSpinExpect_prod_one_add_eq_sum_clusterWeight]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [clusterWeight_def, tanh_tiltedField, ← pow_mul, clusterEdgeProd_def]
  rw [hsum_eq_expect]
  let SN : (Fin N → Bool) → ℝ := fun σ ↦ ∑ i : Fin N, boolSign (σ i)
  let XN : (Fin N → Bool) → ℝ := fun σ ↦ (N : ℝ) * signEntropy (SN σ / (N : ℝ))
  obtain ⟨hlam0, hlam1⟩ := thresholdRatio_mem_Ioo hβ₀ hsq
  set lam : ℝ := thresholdRatio M β₀
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have h1mlam : 0 < 1 - lam := by linarith
  have hprod_le : ∀ σ : Fin N → Bool,
      (∏ e : Interaction M N, (1 + compEdgeMass M β₀ N e.1.card * walshChar e.1 σ)) ≤
        Real.exp ((compBeta M β₀) ^ 2 * diagRemainder M) * Real.exp (lam * XN σ) := by
    intro σ
    have hfac_nn : ∀ e ∈ (Finset.univ : Finset (Interaction M N)),
        0 ≤ 1 + compEdgeMass M β₀ N e.1.card * walshChar e.1 σ := fun e _ ↦ by
      obtain ⟨hr0, hr1⟩ := compEdgeMass_lt_one hβ₀ hsq hN e.2
      rcases walshChar_eq_one_or_neg_one e.1 σ with hw | hw <;> rw [hw] <;> linarith
    have hp1 : (∏ e : Interaction M N, (1 + compEdgeMass M β₀ N e.1.card * walshChar e.1 σ)) ≤
        Real.exp (∑ e : Interaction M N, compEdgeMass M β₀ N e.1.card * walshChar e.1 σ) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ hfac_nn fun e _ ↦ by
        linarith [Real.add_one_le_exp (compEdgeMass M β₀ N e.1.card * walshChar e.1 σ)]
    have habs_sn : |SN σ / (N : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_boolSign])
    obtain ⟨hsn_lo, hsn_hi⟩ := abs_le.mp habs_sn
    have hxi_I : (compBeta M β₀) ^ 2 * structureFun M (SN σ / (N : ℝ)) ≤
        lam * signEntropy (SN σ / (N : ℝ)) := by
      simpa [lam, thresholdRatio_def] using
        sq_mul_structureFun_le_ratio_mul_signEntropy M (compBeta M β₀) hsn_lo hsn_hi
    have hsum_le := sum_compEdgeMass_walshChar_le M β₀ hN1 σ
    have hexp_bound : (∑ e : Interaction M N, compEdgeMass M β₀ N e.1.card * walshChar e.1 σ) ≤
        (compBeta M β₀) ^ 2 * diagRemainder M + lam * XN σ := by
      have hm := mul_le_mul_of_nonneg_left hxi_I hNr_pos.le
      dsimp [XN, SN] at hm hsum_le ⊢; linarith
    exact hp1.trans ((Real.exp_le_exp.mpr hexp_bound).trans_eq (Real.exp_add _ _))
  have hstep1 : tiltedSpinExpect N th
      (fun σ ↦ ∏ e : Interaction M N, (1 + compEdgeMass M β₀ N e.1.card * walshChar e.1 σ)) ≤
      Real.exp ((compBeta M β₀) ^ 2 * diagRemainder M) *
        tiltedSpinExpect N th (fun σ ↦ Real.exp (lam * XN σ)) :=
    (tiltedSpinExpect_mono hprod_le).trans_eq (tiltedSpinExpect_const_mul _ _ _ _)
  set q₁ : ℝ := (1 + lam) / (2 * lam)
  set q₂ : ℝ := (1 + lam) / (1 - lam)
  set v : ℝ := (1 + lam) / 2
  have hq₁_gt1 : 1 < q₁ := by dsimp [q₁]; rw [one_lt_div (by positivity)]; linarith
  have hq₂_gt1 : 1 < q₂ := by dsimp [q₂]; rw [one_lt_div h1mlam]; linarith
  have hconj : 1 / q₁ + 1 / q₂ = 1 := by
    dsimp [q₁, q₂]; field_simp [hlam_ne, h1mlam.ne', (by linarith : 1 + lam ≠ 0)]; ring
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hv1 : v < 1 := by dsimp [v]; linarith
  have hholder : tiltedSpinExpect N th (fun σ ↦ Real.exp (lam * XN σ)) ≤
      (cubeExpect (fun σ ↦ Real.exp (v * XN σ))) ^ (1 / q₁) *
        ((Real.cosh (q₂ * th)) ^ N) ^ (1 / q₂) := by
    rw [tiltedSpinExpect_eq_cubeExpect_div]
    have hdiv_le : cubeExpect (fun σ ↦ Real.exp (th * SN σ) * Real.exp (lam * XN σ)) /
        (Real.cosh th) ^ N ≤
        cubeExpect (fun σ ↦ Real.exp (th * SN σ) * Real.exp (lam * XN σ)) :=
      div_le_self (cubeExpect_nonneg fun _ ↦ by positivity) (one_le_pow₀ (one_le_cosh_real th))
    have hinner := abs_cubeInner_le_cubeLpNorm_mul hq₁_gt1 hq₂_gt1 hconj
      (fun σ : Fin N → Bool ↦ Real.exp (lam * XN σ))
      (fun σ : Fin N → Bool ↦ Real.exp (th * SN σ))
    rw [cubeInner_def, abs_of_nonneg (cubeExpect_nonneg fun _ ↦ by positivity)] at hinner
    have hcomm : cubeExpect (fun σ ↦ Real.exp (th * SN σ) * Real.exp (lam * XN σ)) =
        cubeExpect (fun σ ↦ Real.exp (lam * XN σ) * Real.exp (th * SN σ)) := by simp only [mul_comm]
    have hlp1 : cubeLpNorm q₁ (fun σ : Fin N → Bool ↦ Real.exp (lam * XN σ)) =
        (cubeExpect (fun σ ↦ Real.exp (v * XN σ))) ^ (1 / q₁) := by
      rw [cubeLpNorm_def]; congr 2; ext σ
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1
      dsimp [q₁, v]; field_simp [hlam_ne]
    have hlp2 : cubeLpNorm q₂ (fun σ : Fin N → Bool ↦ Real.exp (th * SN σ)) =
        ((Real.cosh (q₂ * th)) ^ N) ^ (1 / q₂) := by
      rw [cubeLpNorm_def, ← cubeExpect_exp_mul_spinSum N (q₂ * th)]; congr 2; ext σ
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring
    rw [hlp1, hlp2] at hinner; exact hdiv_le.trans (hcomm ▸ hinner)
  have hv_frac : 1 + 2 * v / (1 - v) = (3 + lam) / (1 - lam) := by
    rw [show 1 - v = (1 - lam) / 2 by dsimp [v]; ring]
    dsimp [v]; field_simp [h1mlam.ne']; ring
  have hfac1 : (cubeExpect (fun σ ↦ Real.exp (v * XN σ))) ^ (1 / q₁) ≤
      (3 + lam) / (1 - lam) := by
    have hmgf : cubeExpect (fun σ ↦ Real.exp (v * XN σ)) ≤ (3 + lam) / (1 - lam) :=
      hv_frac ▸ cubeExpect_exp_mul_spinEntropy_le N hv0 hv1
    have h1_le_frac : 1 ≤ (3 + lam) / (1 - lam) := by rw [one_le_div h1mlam]; linarith
    exact (Real.rpow_le_rpow (cubeExpect_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf
      (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le h1_le_frac
        (div_le_one_of_le₀ hq₁_gt1.le (by positivity))).trans_eq (Real.rpow_one _))
  have hNh4 : (N : ℝ) * h ^ 4 ≤ ρ₀ ^ 4 := by
    have h4 : |h| ^ 4 ≤ (ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 := pow_le_pow_left₀ (abs_nonneg h) hh 4
    have habs4 : |h| ^ 4 = h ^ 4 := by
      rw [show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hrpow4 : ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = (N : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hNr_pos.le]
      norm_num; exact Real.rpow_neg_one (N : ℝ)
    rw [habs4, mul_pow, hrpow4] at h4
    exact (mul_le_mul_of_nonneg_left h4 hNr_pos.le).trans_eq (by field_simp [hNr_pos.ne'])
  have hfac2 : ((Real.cosh (q₂ * th)) ^ N) ^ (1 / q₂) ≤
      Real.exp (((1 + lam) / (2 * (1 - lam))) * ρ₀ ^ 4) := by
    have hexp_rw : ((Real.cosh (q₂ * th)) ^ N) ^ (1 / q₂) =
        Real.exp ((N : ℝ) * Real.log (Real.cosh (q₂ * th)) * (1 / q₂)) := by
      conv_lhs => rw [← Real.exp_log (Real.cosh_pos (q₂ * th)), ← Real.exp_nat_mul, ← Real.exp_mul]
    rw [hexp_rw]; refine Real.exp_le_exp.mpr ?_
    have hq2_pos : 0 < q₂ := zero_lt_one.trans hq₂_gt1
    have hth_sq : th ^ 2 ≤ h ^ 4 :=
      (pow_le_pow_left₀ hth.2.1 hth.2.2 2).trans_eq (by ring)
    calc (N : ℝ) * Real.log (Real.cosh (q₂ * th)) * (1 / q₂)
        ≤ (N : ℝ) * ((q₂ * th) ^ 2 / 2) * (1 / q₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_cosh_le_sq_div_two (q₂ * th)) hNr_pos.le)
            (by positivity)
      _ = (q₂ / 2) * ((N : ℝ) * th ^ 2) := by field_simp [hq2_pos.ne']
      _ ≤ (q₂ / 2) * ((N : ℝ) * h ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hth_sq hNr_pos.le) (by positivity)
      _ ≤ (q₂ / 2) * ρ₀ ^ 4 := mul_le_mul_of_nonneg_left hNh4 (by positivity)
      _ = ((1 + lam) / (2 * (1 - lam))) * ρ₀ ^ 4 := by dsimp [q₂]; field_simp [h1mlam.ne']
  calc tiltedSpinExpect N th
        (fun σ ↦ ∏ e : Interaction M N, (1 + compEdgeMass M β₀ N e.1.card * walshChar e.1 σ))
      ≤ Real.exp ((compBeta M β₀) ^ 2 * diagRemainder M) *
          ((cubeExpect (fun σ ↦ Real.exp (v * XN σ))) ^ (1 / q₁) *
            ((Real.cosh (q₂ * th)) ^ N) ^ (1 / q₂)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hholder (Real.exp_pos _).le)
    _ ≤ Real.exp ((compBeta M β₀) ^ 2 * diagRemainder M) *
          (((3 + lam) / (1 - lam)) * Real.exp (((1 + lam) / (2 * (1 - lam))) * ρ₀ ^ 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)) (Real.exp_pos _).le
    _ = massBoundConst M β₀ ρ₀ := by rw [massBoundConst_def, Real.exp_add]; dsimp [lam]; ring

/-- Exponential edge-count tail bound (Proposition 2.2, `\eqref{eq:edge-tail}`): for every real
$t \ge 0$, $\sum_{|\Gamma| > t} (\tanh h)^{2|\partial \Gamma|} \prod_{e \in \Gamma} r_{N, |e|}
\le C_+ \theta^{2(\lfloor t \rfloor + 1)} \le C_+ \theta^{2t}$. -/
theorem sum_edgeSecondMoment_card_gt_le (M : MixedSpinOrders) {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ : ℝ} {N : ℕ} (hN : M.maxOrder ≤ N)
    {β h : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) {t : ℝ} (ht : 0 ≤ t) :
    (∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ t < (Γ.card : ℝ)),
      Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
      massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * (⌊t⌋₊ + 1)) ∧
    massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * (⌊t⌋₊ + 1)) ≤
      massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * t) := by
  obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hr.beta0_pos hr.beta0_sq_lt
  have hN1 : 1 ≤ N := by have := M.two_le_maxOrder.trans hN; omega
  refine ⟨?_, ?_⟩
  · have hterm_le : ∀ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ t < (Γ.card : ℝ)),
        Real.tanh h ^ (2 * (oddVertices Γ).card) * (∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
          (tempRatio M β₀) ^ (2 * (⌊t⌋₊ + 1)) * (Real.tanh h ^ (2 * (oddVertices Γ).card) *
            ∏ e ∈ Γ, compEdgeMass M β₀ N e.1.card) := by
      intro Γ hΓ
      have ht_lt : t < (Γ.card : ℝ) := (Finset.mem_filter.mp hΓ).2
      have hcard_ge : ⌊t⌋₊ + 1 ≤ Γ.card := by
        by_contra! hlt
        have h1 : (Γ.card : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)
        linarith [Nat.floor_le ht]
      have hprod_le : (∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
          (tempRatio M β₀) ^ (2 * Γ.card) * ∏ e ∈ Γ, compEdgeMass M β₀ N e.1.card :=
        (Finset.prod_le_prod₀ (fun e _ ↦ edgeSecondMoment_nonneg M μ N β e.1.card) fun e _ ↦
          edgeSecondMoment_le_tempRatio_sq_mul_compEdgeMass M hμ hN1 hr.beta0_pos hr.beta_nonneg
            hr.beta_le (M.two_le_order e.1.card e.2)).trans_eq
          (by rw [Finset.prod_mul_distrib, Finset.prod_const, pow_mul])
      have hθ_pow : (tempRatio M β₀) ^ (2 * Γ.card) ≤ (tempRatio M β₀) ^ (2 * (⌊t⌋₊ + 1)) :=
        pow_le_pow_of_le_one hθ0.le hθ1.le (by omega)
      have htanh_nn : 0 ≤ Real.tanh h ^ (2 * (oddVertices Γ).card) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hcomp_nn : 0 ≤ ∏ e ∈ Γ, compEdgeMass M β₀ N e.1.card :=
        Finset.prod_nonneg fun e _ ↦ by rw [compEdgeMass_def]; positivity
      exact (mul_le_mul_of_nonneg_left hprod_le htanh_nn).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ_pow hcomp_nn)
          htanh_nn).trans_eq (by ring))
    exact (Finset.sum_le_sum hterm_le).trans ((Finset.mul_sum _ _ _).symm.trans_le
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun Γ ↦
        mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
          (Finset.prod_nonneg fun e _ ↦ by rw [compEdgeMass_def]; positivity))
        (pow_nonneg hθ0.le _)).trans
        ((mul_le_mul_of_nonneg_left
          (sum_compEdgeMass_le_massBoundConst M hr.beta0_pos hr.beta0_sq_lt hN hr.abs_h_le)
          (pow_nonneg hθ0.le _)).trans_eq (mul_comm _ _))))
  · have hC_pos : 0 < massBoundConst M β₀ ρ₀ :=
      (by norm_num : (0 : ℝ) < 3).trans (three_lt_massBoundConst hr.beta0_pos hr.beta0_sq_lt)
    rw [← Real.rpow_natCast (tempRatio M β₀) (2 * (⌊t⌋₊ + 1))]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le ?_) hC_pos.le
    push_cast; linarith [Nat.lt_floor_add_one t]

/-- Direct real-exponent edge-tail bound $\le C_+ \theta^{2t}$ (`\eqref{eq:edge-tail}`). -/
lemma sum_edgeSecondMoment_card_gt_le_rpow (M : MixedSpinOrders) {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ : ℝ} {N : ℕ} (hN : M.maxOrder ≤ N)
    {β h : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) {t : ℝ} (ht : 0 ≤ t) :
    (∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ t < (Γ.card : ℝ)),
      Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
      massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * t) :=
  (sum_edgeSecondMoment_card_gt_le M hμ hN hr ht).1.trans
    (sum_edgeSecondMoment_card_gt_le M hμ hN hr ht).2

/-- Exact cluster second-moment decomposition of $\widehat Z_N$. -/
theorem integral_normPartitionFn_sq_eq (M : MixedSpinOrders) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β h : ℝ) :
    ∫ ω, (normPartitionFn M N β h (J ω)) ^ 2 ∂P =
      ∑ Γ : Finset (Interaction M N),
        Real.tanh h ^ (2 * (oddVertices Γ).card) *
          ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card := by
  simpa using truncation_isometry M N hJ β h ∅

/-- Uniform second-moment upper bound $\mathbb E[\widehat Z_N^2] \le C_+$ in the weak-field
subcritical regime (Section 2.2, L460). -/
theorem integral_normPartitionFn_sq_le (M : MixedSpinOrders) {N : ℕ} (hN : M.maxOrder ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J)
    {β₀ ρ₀ β h : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) :
    ∫ ω, (normPartitionFn M N β h (J ω)) ^ 2 ∂P ≤ massBoundConst M β₀ ρ₀ := by
  rw [integral_normPartitionFn_sq_eq M N hJ β h]
  obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hr.beta0_pos hr.beta0_sq_lt
  have hN1 : 1 ≤ N := by have := M.two_le_maxOrder.trans hN; omega
  have hθ_sq_le : (tempRatio M β₀) ^ 2 ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  refine (Finset.sum_le_sum fun Γ _ ↦ ?_).trans
    (sum_compEdgeMass_le_massBoundConst M hr.beta0_pos hr.beta0_sq_lt hN hr.abs_h_le)
  have htanh_nn : 0 ≤ Real.tanh h ^ (2 * (oddVertices Γ).card) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun e _ ↦ edgeSecondMoment_nonneg M μ N β e.1.card) fun e _ ↦ ?_)
    htanh_nn
  exact (edgeSecondMoment_le_tempRatio_sq_mul_compEdgeMass M hJ.law_symm_unit hN1
    hr.beta0_pos hr.beta_nonneg hr.beta_le (M.two_le_order e.1.card e.2)).trans
    (mul_le_of_le_one_left (by rw [compEdgeMass_def]; positivity) hθ_sq_le)

end SecondMomentAndTail

end Papers.arxiv_2610_37630
