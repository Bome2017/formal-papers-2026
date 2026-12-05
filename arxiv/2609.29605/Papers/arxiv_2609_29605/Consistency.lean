module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29605.ConsistencyBase

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Structural Impossibility Results (`arXiv:2609.29605v1`, Section 9.1–9.3)

Formalization of Subsections 9.1–9.3 of Section 9 (`\label{sec:optimality}`) of Puyu Zeng,
*"A summation rule for the four-coupling beta function of four-dimensional nonplanar Euclidean
scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on which the summed
beta function is well defined"* (`arXiv:2609.29605v1`), building on
`Papers.«arxiv-2609.29605».ConsistencyBase`, under standard Lean axioms:

- **Everywhere divergence of the extremal series (Section 9.1)**:
  - Theorem `thm:divergence` (`extremalBeta_diverges_everywhere`): everywhere divergence of the
    extremal series $\beta^\star$ on $\mathbb{R}^4 \setminus \{0\}$ via `Finset.completeHomog`.
- **Lacunary natural boundary and absence of Borel continuation (Section 9.2)**:
  - Theorem `thm:natural` and Corollary `cor:noborel`: natural boundary of `lacunarySeries` on the
    unit circle, explicit lacunary admissible family `lacunaryBeta` obstructing analytic
    continuation beyond $|\tau| = 1 / (C \|\mathbf{c}\|_\infty)$ in any direction, and logarithmic
    divergence of the Borel integral at a positive real simple pole for `singleAxisPoleBeta`.
- **No canonical linear rule (Section 9.3)**:
  - Theorem `thm:nocanonical` (`no_canonical_linear_rule` and `no_canonical_linear_rule_forall`):
    non-existence of any linear rule on the span $V$ of $\mathcal{A}_C$ that is exact on
    polynomials and either bounded with respect to `admissibleNorm` ($\|\cdot\|_C$) or
    sequentially continuous along coefficientwise convergent sequences in $\mathcal{A}_C$.
-/

public section

open Filter Finset MeasureTheory Metric Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2609_29605

/-! ### Section 9.1: Everywhere Divergence of the Extremal Series -/

section Divergence

/-- Homogeneous part of `extremalBeta C` in terms of `Finset.completeHomog Finset.univ`. -/
theorem homogPartReal_extremalBeta (C : ℝ) (p : ℕ) (c : Fin 4 → ℝ) :
    homogPartReal (extremalBeta C) p c =
      ((p - 1).factorial : ℝ) * C ^ (p - 1) *
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) c p := by
  rw [homogPartReal_def, completeHomog_univ_eq_sum_multiIndexDegFinset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [extremalBeta_def, mem_multiIndexDegFinset_iff.mp hm]

/-- Rational generating function identity $\sum_{p \ge 0} h_p(\mathbf{c}) s^p =
\prod_{i=0}^{3} (1 - c_i s)^{-1}$ for $\|\mathbf{c}\|_\infty |s| < 1$. -/
theorem hasSum_completeHomog_mul_pow_abs {c : Fin 4 → ℝ} {s : ℝ} (hcs : ‖c‖ * |s| < 1) :
    HasSum (fun p : ℕ ↦ Finset.completeHomog (Finset.univ : Finset (Fin 4)) c p * s ^ p)
      (∏ i : Fin 4, (1 - c i * s)⁻¹) := by
  have hcoord (i : Fin 4) : ‖c i * s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (abs_nonneg s)).trans_lt hcs
  let F₀ : (Fin 4 → ℕ) → ℝ := fun α ↦ ∏ i : Fin 4, (c i * s) ^ α i
  have hprod : HasSum F₀ (∏ i : Fin 4, (1 - c i * s)⁻¹) :=
    TauCeti.hasSum_prod_geometric_of_norm_lt_one hcoord
  let e : (Fin 4 → ℕ) ≃ (Σ p : ℕ, multiIndexDegFinset p) :=
    (Nat.sigmaAntidiagonalTupleEquivTuple 4).symm
  have hprod' : HasSum (fun x : Σ p : ℕ, multiIndexDegFinset p ↦
      ∏ i : Fin 4, (c i * s) ^ x.2.1 i) (∏ i : Fin 4, (1 - c i * s)⁻¹) :=
    ((e.symm.hasSum_iff (f := F₀)).mpr hprod).congr_fun fun _ ↦ rfl
  refine (hprod'.sigma fun p ↦ hasSum_fintype _).congr_fun fun p ↦ ?_
  rw [Finset.sum_coe_sort (multiIndexDegFinset p) (fun m : MultiIndex 4 ↦
    ∏ i : Fin 4, (c i * s) ^ m i), completeHomog_univ_eq_sum_multiIndexDegFinset, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MultiIndex.monomial_def, ← mem_multiIndexDegFinset_iff.mp hm, MultiIndex.degree_def,
    ← Finset.prod_pow_eq_pow_sum Finset.univ m s, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_pow (c i) s (m i)).symm

/-- For every $\mathbf{c} \neq 0$ and $0 < \varepsilon < \|\mathbf{c}\|_\infty$, there exist
arbitrarily large degrees $p$ with $|h_p(\mathbf{c})| \ge
(\|\mathbf{c}\|_\infty - \varepsilon)^p$. -/
theorem exists_ge_abs_completeHomog {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {ε : ℝ} (_hε₀ : 0 < ε) (hε₁ : ε < ‖c‖) (N : ℕ) :
    ∃ p ≥ N, (‖c‖ - ε) ^ p ≤ |Finset.completeHomog (Finset.univ : Finset (Fin 4)) c p| := by
  by_contra! h_lt
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 4 ↦ ‖c i‖₊)
  have hci₀ : |c i₀| = ‖c‖ := by
    rw [Pi.norm_def, congrArg NNReal.toReal hi₀, coe_nnNorm, Real.norm_eq_abs]
  have hci₀_ne : c i₀ ≠ 0 := fun h ↦ by rw [h, abs_zero] at hci₀; linarith
  let r : ℝ := (‖c‖ - ε) / ‖c‖
  have hr₀ : 0 < r := div_pos (sub_pos.mpr hε₁) hc_pos
  have hr₁ : r < 1 := (div_lt_one hc_pos).mpr (by linarith [‹0 < ε›])
  let B : ℝ :=
    (∑ p ∈ Finset.range N,
      |Finset.completeHomog (Finset.univ : Finset (Fin 4)) c p| * (1 / ‖c‖) ^ p) + (1 - r)⁻¹
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun p _ ↦ by positivity) (inv_pos.mpr (sub_pos.mpr hr₁))
  let t : ℝ := max (1 / 2) (1 - 1 / (8 * (B + 1)))
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht₁ : t < 1 := max_lt (by norm_num) (by
    have : 0 < 1 / (8 * (B + 1)) := by positivity
    linarith)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  have h1t_le : 1 - t ≤ 1 / (8 * (B + 1)) := by
    have := le_max_right (1 / 2 : ℝ) (1 - 1 / (8 * (B + 1))); linarith
  let s : ℝ := t / c i₀
  have hs_abs : |s| = t / ‖c‖ := by dsimp [s]; rw [abs_div, abs_of_pos ht₀, hci₀]
  have hcs : ‖c‖ * |s| < 1 := by rw [hs_abs, mul_div_cancel₀ _ hc_pos.ne']; exact ht₁
  have hhas := hasSum_completeHomog_mul_pow_abs hcs
  have hprod_ge : B + 1 ≤ ∏ i : Fin 4, (1 - c i * s)⁻¹ := by
    have hfac_i₀ : (1 - c i₀ * s)⁻¹ = (1 - t)⁻¹ := by dsimp [s]; rw [mul_div_cancel₀ _ hci₀_ne]
    have hfac_ge : ∀ i : Fin 4, (1 / 2 : ℝ) ≤ (1 - c i * s)⁻¹ := fun i ↦ by
      have habs : |c i * s| ≤ t := by
        rw [abs_mul, hs_abs]
        exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (by positivity)).trans_eq
          (mul_div_cancel₀ _ hc_pos.ne')
      rw [one_div]; exact inv_anti₀ (by linarith [(abs_le.mp habs).2])
        (by linarith [(abs_le.mp habs).1, ht₁])
    have herase_ge : (1 / 8 : ℝ) ≤ ∏ i ∈ Finset.univ.erase i₀, (1 - c i * s)⁻¹ := by
      have hcard : (Finset.univ.erase i₀).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀)]; decide
      calc
        (1 / 8 : ℝ) = ∏ _ ∈ Finset.univ.erase i₀, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, hcard]; norm_num
        _ ≤ ∏ i ∈ Finset.univ.erase i₀, (1 - c i * s)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ hfac_ge i
    have h1t_inv : 8 * (B + 1) ≤ (1 - t)⁻¹ := by
      calc
        8 * (B + 1) = (1 / (8 * (B + 1)))⁻¹ := by field_simp
        _ ≤ (1 - t)⁻¹ := inv_anti₀ h1t_pos h1t_le
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin 4 ↦ (1 - c i * s)⁻¹)
      (Finset.mem_univ i₀), hfac_i₀]
    nlinarith
  have hsum_le : (∏ i : Fin 4, (1 - c i * s)⁻¹) ≤ B := by
    have hs_le : |s| ≤ 1 / ‖c‖ := by rw [hs_abs]; exact div_le_div_of_nonneg_right ht₁.le hc_pos.le
    have hsplit := hhas.summable.sum_add_tsum_nat_add N
    rw [hhas.tsum_eq] at hsplit
    have hhead : (∑ p ∈ Finset.range N,
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) c p * s ^ p) ≤
        ∑ p ∈ Finset.range N,
          |Finset.completeHomog (Finset.univ : Finset (Fin 4)) c p| * (1 / ‖c‖) ^ p := by
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun p _ ↦ ?_))
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_le p) (abs_nonneg _)
    have htail : (∑' q : ℕ,
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) c (q + N) * s ^ (q + N)) ≤
        (1 - r)⁻¹ := by
      have hgeom := hasSum_geometric_of_lt_one hr₀.le hr₁
      have hterm : ∀ q : ℕ,
          |Finset.completeHomog (Finset.univ : Finset (Fin 4)) c (q + N) * s ^ (q + N)| ≤
            r ^ q := fun q ↦ by
        rw [abs_mul, abs_pow]
        calc
          |Finset.completeHomog (Finset.univ : Finset (Fin 4)) c (q + N)| * |s| ^ (q + N)
              ≤ (‖c‖ - ε) ^ (q + N) * (1 / ‖c‖) ^ (q + N) :=
                mul_le_mul (h_lt (q + N) (Nat.le_add_left N q)).le
                  (pow_le_pow_left₀ (abs_nonneg s) hs_le _) (by positivity) (by positivity)
          _ = r ^ (q + N) := by dsimp [r]; rw [← mul_pow]; congr 1; ring
          _ ≤ r ^ q := pow_le_pow_of_le_one hr₀.le hr₁.le (Nat.le_add_right q N)
      have habs_tail := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hgeom.summable
      exact ((Summable.tsum_le_tsum (fun q ↦ le_abs_self _) habs_tail.of_abs habs_tail).trans
        (Summable.tsum_le_tsum hterm habs_tail hgeom.summable)).trans_eq hgeom.tsum_eq
    linarith
  linarith

private lemma tendsto_factorial_mul_pow_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) * r ^ n) atTop atTop := by
  have hzero := (Real.summable_pow_div_factorial r⁻¹).tendsto_atTop_zero
  have hpos : ∀ n : ℕ, (r⁻¹) ^ n / (n.factorial : ℝ) ∈ Set.Ioi (0 : ℝ) := fun n ↦
    div_pos (pow_pos (inv_pos.mpr hr) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hgt : Tendsto (fun n : ℕ ↦ (r⁻¹) ^ n / (n.factorial : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, Filter.Eventually.of_forall hpos⟩
  refine hgt.inv_tendsto_nhdsGT_zero.congr fun n ↦ ?_
  dsimp; rw [inv_div, inv_pow, div_inv_eq_mul]

/-- Theorem `thm:divergence`: `extremalBeta C` achieves equality in Hypothesis 1.1 on all
$|\mathbf{m}| \ge 2$, and for every $\mathbf{c} \in \mathbb{R}^4 \setminus \{0\}$ the sequence
$|b^\star_p(\mathbf{c})|$ is unbounded and the formal series $\sum_{p \ge 2} b^\star_p(\mathbf{c})$
diverges. -/
theorem extremalBeta_diverges_everywhere {C : ℝ} (hC : 0 < C) :
    IsAdmissibleCoeff C (extremalBeta C) ∧
      (∀ m : MultiIndex 4, 2 ≤ m.degree →
        |extremalBeta C m| = ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)) ∧
      ∀ c : Fin 4 → ℝ, c ≠ 0 →
        (∀ M : ℝ, ∃ p ≥ 2, M ≤ |homogPartReal (extremalBeta C) p c|) ∧
          ¬ Summable (fun p : {p : ℕ // 2 ≤ p} ↦ homogPartReal (extremalBeta C) p.1 c) := by
  refine ⟨isAdmissibleCoeff_extremalBeta hC.le, fun m _ ↦ ?_, fun c hc ↦ ?_⟩
  · rw [extremalBeta_def, abs_of_nonneg (by positivity)]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hunb : ∀ M : ℝ, ∃ p ≥ 2, M ≤ |homogPartReal (extremalBeta C) p c| := by
      intro M
      let r : ℝ := C * (‖c‖ / 2)
      obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp
        (tendsto_factorial_mul_pow_atTop (by positivity : 0 < r))
        (M / (‖c‖ / 2))).exists_forall_of_atTop
      obtain ⟨p, hp_ge, hp_homog⟩ := exists_ge_abs_completeHomog hc (half_pos hc_pos)
        (half_lt_self hc_pos) (max 2 (N₀ + 1))
      have hp2 : 2 ≤ p := (le_max_left _ _).trans hp_ge
      have hpN₀ : N₀ ≤ p - 1 := by have := (le_max_right 2 (N₀ + 1)).trans hp_ge; omega
      refine ⟨p, hp2, ?_⟩
      rw [homogPartReal_extremalBeta, abs_mul, abs_of_nonneg (by positivity)]
      have hpow : (‖c‖ - ‖c‖ / 2) ^ p = (‖c‖ / 2) ^ (p - 1) * (‖c‖ / 2) := by
        rw [show ‖c‖ - ‖c‖ / 2 = ‖c‖ / 2 by ring]
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      calc
        M = (M / (‖c‖ / 2)) * (‖c‖ / 2) := by field_simp [hc_pos.ne']
        _ ≤ (((p - 1).factorial : ℝ) * r ^ (p - 1)) * (‖c‖ / 2) :=
              mul_le_mul_of_nonneg_right (hN₀ (p - 1) hpN₀) (by positivity)
        _ = ((p - 1).factorial : ℝ) * C ^ (p - 1) * ((‖c‖ - ‖c‖ / 2) ^ p) := by
              dsimp [r]; rw [hpow, mul_pow]; ring
        _ ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) *
              |Finset.completeHomog (Finset.univ : Finset (Fin 4)) c p| :=
              mul_le_mul_of_nonneg_left hp_homog (by positivity)
    refine ⟨hunb, fun hsum ↦ ?_⟩
    let e2 : ℕ ≃ {p : ℕ // 2 ≤ p} :=
      { toFun := fun q ↦ ⟨q + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
        left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
    have hzero : Tendsto (fun q : ℕ ↦ homogPartReal (extremalBeta C) (q + 2) c) atTop (𝓝 0) :=
      ((e2.summable_iff (f := fun p : {p : ℕ // 2 ≤ p} ↦
        homogPartReal (extremalBeta C) p.1 c)).mpr hsum).tendsto_atTop_zero
    obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hzero 1 zero_lt_one
    let M₀ : ℝ := 1 + ∑ q ∈ Finset.range Q, |homogPartReal (extremalBeta C) (q + 2) c|
    obtain ⟨p, hp2, hpM⟩ := hunb M₀
    by_cases hpQ : Q ≤ p - 2
    · have hlt1 := hQ (p - 2) hpQ
      rw [Real.dist_eq, sub_zero, show p - 2 + 2 = p by omega] at hlt1
      have := Finset.sum_nonneg fun q (_ : q ∈ Finset.range Q) ↦
        abs_nonneg (homogPartReal (extremalBeta C) (q + 2) c)
      dsimp [M₀] at hpM; linarith
    · have hmem : p - 2 ∈ Finset.range Q := Finset.mem_range.mpr (by omega)
      have hle_sum : |homogPartReal (extremalBeta C) p c| ≤
          ∑ q ∈ Finset.range Q, |homogPartReal (extremalBeta C) (q + 2) c| := by
        simpa [show p - 2 + 2 = p by omega] using
          Finset.single_le_sum (f := fun q ↦ |homogPartReal (extremalBeta C) (q + 2) c|)
            (fun _ _ ↦ abs_nonneg _) hmem
      dsimp [M₀] at hpM; linarith

end Divergence

/-! ### Section 9.2: Lacunary Natural Boundary and Absence of Borel Continuation -/

section NaturalBoundary

/-- Lacunary power series $g(w) = \sum_{j \ge 0} w^{2^j}$ on the unit disc. -/
noncomputable def lacunarySeries (w : ℂ) : ℂ := ∑' j : ℕ, w ^ (2 ^ j)

/-- Definitional unfolding of `lacunarySeries`. -/
theorem lacunarySeries_def (w : ℂ) : lacunarySeries w = ∑' j : ℕ, w ^ (2 ^ j) := by rfl

/-- Evaluation `lacunarySeries 0 = 0`. -/
@[simp, grind =]
theorem lacunarySeries_zero : lacunarySeries 0 = 0 := by
  rw [lacunarySeries_def]
  have hz : (fun j : ℕ ↦ (0 : ℂ) ^ (2 ^ j)) = fun _ ↦ 0 :=
    funext fun j ↦ zero_pow (pow_ne_zero j two_ne_zero)
  rw [hz, tsum_zero]

/-- Absolute summability of `lacunarySeries w` for $\|w\| < 1$. -/
theorem summable_lacunarySeries {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun j : ℕ ↦ w ^ (2 ^ j)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw) fun j ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg w) hw.le Nat.lt_two_pow_self.le

/-- Holomorphy of `lacunarySeries` on the open unit disc `Metric.ball 0 1`. -/
theorem differentiableOn_lacunarySeries :
    DifferentiableOn ℂ lacunarySeries (Metric.ball 0 1) := by
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let r : ℝ := (‖z₀‖ + 1) / 2
  have hr₀ : 0 ≤ r := by have := norm_nonneg z₀; dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hball := Complex.differentiableOn_tsum_of_summable_norm
    (summable_geometric_of_lt_one hr₀ hr₁)
    (F := fun (j : ℕ) (w : ℂ) ↦ w ^ (2 ^ j))
    (fun j ↦ (differentiable_id.pow (2 ^ j)).differentiableOn)
    Metric.isOpen_ball
    (fun j w hw ↦ by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _).trans
        (pow_le_pow_of_le_one hr₀ hr₁.le Nat.lt_two_pow_self.le))
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]; dsimp [r]; linarith
  exact ((hball.congr fun w _ ↦ (lacunarySeries_def w).symm).differentiableAt
    (Metric.isOpen_ball.mem_nhds hz₀_r)).differentiableWithinAt

private noncomputable def dyadicRoot (a : ℤ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_dyadicRoot (a : ℤ) (n : ℕ) : ‖dyadicRoot a n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma dyadicRoot_pow_two_pow_add (a : ℤ) (n d : ℕ) :
    (dyadicRoot a n) ^ (2 ^ (n + d)) = 1 := by
  dsimp [dyadicRoot]
  rw [← Complex.exp_nat_mul]
  have hpow_ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hexp : ((2 ^ (n + d) : ℕ) : ℂ) *
      (((2 * Real.pi * (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((a * (2 ^ d : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [pow_add]; push_cast; field_simp [hpow_ne]
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I (a * (2 ^ d : ℤ))

private lemma tendsto_norm_lacunarySeries_dyadic {a : ℤ} {n : ℕ} {r : ℕ → ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr₁ : ∀ k, r k < 1) (hr_lim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun k : ℕ ↦ ‖lacunarySeries ((r k : ℂ) * dyadicRoot a n)‖) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨K, hK⟩ := exists_nat_ge (M + (n : ℝ) + 1)
  have hlim_sum : ∀ K' : ℕ, Tendsto (fun k : ℕ ↦ ∑ d ∈ Finset.range K', (r k) ^ (2 ^ (n + d)))
      atTop (𝓝 (K' : ℝ)) := fun K' ↦ by
    induction K' with
    | zero => simp
    | succ K' ih =>
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      simpa using ih.add (hr_lim.pow (2 ^ (n + K')))
  filter_upwards [(tendsto_order.mp (hlim_sum K)).1 ((K : ℝ) - 1) (by linarith)] with k hk_gt
  let w : ℂ := (r k : ℂ) * dyadicRoot a n
  have hw_norm : ‖w‖ = r k := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀ k).le,
      norm_dyadicRoot, mul_one]
  have hw_lt : ‖w‖ < 1 := hw_norm.trans_lt (hr₁ k)
  have hsplit := (summable_lacunarySeries hw_lt).sum_add_tsum_nat_add n
  rw [← lacunarySeries_def w] at hsplit
  have htail_real : Summable (fun d : ℕ ↦ (r k) ^ (2 ^ (n + d))) :=
    Summable.of_nonneg_of_le (fun d ↦ pow_nonneg (hr₀ k).le _)
      (fun d ↦ pow_le_pow_of_le_one (hr₀ k).le (hr₁ k).le
        ((Nat.le_add_left d n).trans Nat.lt_two_pow_self.le))
      (summable_geometric_of_lt_one (hr₀ k).le (hr₁ k))
  have htail_eq : (∑' d : ℕ, w ^ (2 ^ (d + n))) =
      ((∑' d : ℕ, (r k) ^ (2 ^ (n + d)) : ℝ) : ℂ) := by
    have hterm : (fun d : ℕ ↦ w ^ (2 ^ (d + n))) =
        fun d : ℕ ↦ (((r k) ^ (2 ^ (n + d)) : ℝ) : ℂ) := funext fun d ↦ by
      dsimp [w]
      rw [Nat.add_comm d n, mul_pow, dyadicRoot_pow_two_pow_add, mul_one, Complex.ofReal_pow]
    rw [hterm]
    exact (Complex.ofRealCLM.hasSum htail_real.hasSum).tsum_eq
  have hhead_le : ‖∑ j ∈ Finset.range n, w ^ (2 ^ j)‖ ≤ (n : ℝ) := by
    calc
      ‖∑ j ∈ Finset.range n, w ^ (2 ^ j)‖
          ≤ ∑ j ∈ Finset.range n, ‖w ^ (2 ^ j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_pow, hw_norm]; exact pow_le_one₀ (hr₀ k).le (hr₁ k).le
      _ = (n : ℝ) := by simp
  have htail_ge : (∑ d ∈ Finset.range K, (r k) ^ (2 ^ (n + d))) ≤
      ∑' d : ℕ, (r k) ^ (2 ^ (n + d)) :=
    htail_real.sum_le_tsum (Finset.range K) fun _ _ ↦ pow_nonneg (hr₀ k).le _
  have hnorm_tail : ‖(∑' d : ℕ, w ^ (2 ^ (d + n)))‖ = ∑' d : ℕ, (r k) ^ (2 ^ (n + d)) := by
    rw [htail_eq, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ pow_nonneg (hr₀ k).le _)]
  have htri : ‖∑' d : ℕ, w ^ (2 ^ (d + n))‖ ≤
      ‖lacunarySeries w‖ + ‖∑ j ∈ Finset.range n, w ^ (2 ^ j)‖ := by
    have heq : (∑' d : ℕ, w ^ (2 ^ (d + n))) =
        lacunarySeries w - ∑ j ∈ Finset.range n, w ^ (2 ^ j) := by
      rw [← hsplit]; ring
    rw [heq]; exact norm_sub_le _ _
  linarith

private lemma exists_dyadicRoot_dist_lt {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℤ) (n : ℕ), ‖dyadicRoot a n - ζ₀‖ < ε := by
  let θ₀ : ℝ := Complex.arg ζ₀
  have hζ₀_eq : Complex.exp ((θ₀ : ℂ) * Complex.I) = ζ₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ₀
    rwa [hζ₀, Complex.ofReal_one, one_mul] at h
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / ε)
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hn_lt_pow : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have hstep_lt : 2 * Real.pi / (2 ^ n : ℝ) < ε := by
    rw [div_lt_iff₀ h2n_pos]
    have h1 : 2 * Real.pi < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    nlinarith
  let a : ℤ := Int.floor ((2 ^ n : ℝ) * (θ₀ / (2 * Real.pi)))
  let θ₁ : ℝ := 2 * Real.pi * (a : ℝ) / (2 ^ n : ℝ)
  have hfl_le : (a : ℝ) ≤ (2 ^ n : ℝ) * (θ₀ / (2 * Real.pi)) := Int.floor_le _
  have hlt_fl : (2 ^ n : ℝ) * (θ₀ / (2 * Real.pi)) < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hθ₁_le : θ₁ ≤ θ₀ := by
    have hmul := mul_le_mul_of_nonneg_left hfl_le
      (div_nonneg (by positivity : 0 ≤ 2 * Real.pi) h2n_pos.le)
    have hrhs : (2 * Real.pi / (2 ^ n : ℝ)) * ((2 ^ n : ℝ) * (θ₀ / (2 * Real.pi))) = θ₀ := by
      field_simp [h2n_pos.ne', Real.pi_ne_zero]
    have hlhs : (2 * Real.pi / (2 ^ n : ℝ)) * (a : ℝ) = θ₁ := by dsimp [θ₁]; ring
    linarith
  have hθ₀_lt : θ₀ < θ₁ + 2 * Real.pi / (2 ^ n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlt_fl (div_pos (mul_pos two_pos Real.pi_pos) h2n_pos)
    have hlhs : (2 * Real.pi / (2 ^ n : ℝ)) * ((2 ^ n : ℝ) * (θ₀ / (2 * Real.pi))) = θ₀ := by
      field_simp [h2n_pos.ne', Real.pi_ne_zero]
    have hrhs : (2 * Real.pi / (2 ^ n : ℝ)) * ((a : ℝ) + 1) =
        θ₁ + 2 * Real.pi / (2 ^ n : ℝ) := by dsimp [θ₁]; ring
    linarith
  have habs_lt : |θ₁ - θ₀| < ε := by
    rw [abs_lt]; constructor <;> linarith
  refine ⟨a, n, ?_⟩
  have hdiff : dyadicRoot a n - ζ₀ =
      Complex.exp ((θ₀ : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) - 1) := by
    dsimp [dyadicRoot]
    rw [← hζ₀_eq, mul_sub, mul_one, ← Complex.exp_add]
    congr 1; dsimp [θ₁]; push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_lt (by rwa [Real.norm_eq_abs])

/-- Theorem `thm:natural` (natural boundary of `lacunarySeries`): `lacunarySeries` admits no
continuous (hence no holomorphic) extension from the open unit disc to any open set
$U \subseteq \mathbb{C}$ meeting the unit circle $\{|w| = 1\}$. -/
theorem lacunarySeries_natural_boundary {U : Set ℂ} (hU : IsOpen U)
    (hinter : (U ∩ Metric.sphere 0 1).Nonempty) {G : ℂ → ℂ} (hG : ContinuousOn G U) :
    ¬ Set.EqOn G lacunarySeries (U ∩ Metric.ball 0 1) := by
  intro heq
  obtain ⟨ζ₀, hζ₀U, hζ₀S⟩ := hinter
  have hζ₀_norm : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀S
  obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU ζ₀ hζ₀U
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  obtain ⟨a, n, hdist⟩ := exists_dyadicRoot_dist_lt hζ₀_norm hε_pos
  let ω : ℂ := dyadicRoot a n
  have hω_norm : ‖ω‖ = 1 := norm_dyadicRoot a n
  have hω_U : ω ∈ U := hball_U (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist.trans_le ((min_le_left _ _).trans (by linarith)))
  have hG_at : ContinuousAt G ω := hG.continuousAt (hU.mem_nhds hω_U)
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr₀ : ∀ k : ℕ, 0 < r k := fun k ↦ by
    dsimp [r]; have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hr₁ : ∀ k : ℕ, r k < 1 := fun k ↦ by
    dsimp [r]; have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub hdiv
  have hG_lim : Tendsto (fun k : ℕ ↦ ‖G ((r k : ℂ) * ω)‖) atTop (𝓝 ‖G ω‖) := by
    have hw_lim : Tendsto (fun k : ℕ ↦ (r k : ℂ) * ω) atTop (𝓝 ω) := by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const ω
    exact continuous_norm.continuousAt.tendsto.comp (hG_at.tendsto.comp hw_lim)
  have hblow := @tendsto_norm_lacunarySeries_dyadic a n r hr₀ hr₁ hr_lim
  have hev_eq : (fun k : ℕ ↦ ‖lacunarySeries ((r k : ℂ) * ω)‖) =ᶠ[atTop]
      fun k : ℕ ↦ ‖G ((r k : ℂ) * ω)‖ := by
    filter_upwards [(tendsto_order.mp hr_lim).1 (1 - ε) (by linarith)] with k hk_gt
    have hrk_ball : (r k : ℂ) * ω ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀ k).le,
        hω_norm, mul_one]
      exact hr₁ k
    have hrk_U : (r k : ℂ) * ω ∈ U := hball_U (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdecomp : (r k : ℂ) * ω - ζ₀ = (((r k - 1 : ℝ) : ℂ) * ω) + (ω - ζ₀) := by
        push_cast; ring
      rw [hdecomp]
      calc
        ‖(((r k - 1 : ℝ) : ℂ) * ω) + (ω - ζ₀)‖
            ≤ ‖((r k - 1 : ℝ) : ℂ) * ω‖ + ‖ω - ζ₀‖ := norm_add_le _ _
        _ = (1 - r k) + ‖ω - ζ₀‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hω_norm, mul_one,
                abs_of_neg (by linarith [hr₁ k])]
              ring
        _ < ε + ε := add_lt_add (by linarith) hdist
        _ ≤ δ := by linarith [min_le_left (δ / 2) (1 / 2)])
    dsimp [ω] at hrk_U hrk_ball ⊢
    rw [heq ⟨hrk_U, hrk_ball⟩]
  exact not_tendsto_atTop_of_tendsto_nhds hG_lim (hblow.congr' hev_eq)

/-- Lacunary admissible coefficient family $\beta^{\mathrm{lac}}_{C, i}(\mathbf{m}) =
(p - 1)! \, C^{p - 1}$ when $\mathbf{m} = p e_i$ with $p = 2^j + 1$ ($j \ge 0$), and $0$
otherwise. -/
noncomputable def lacunaryBeta (C : ℝ) (i : Fin 4) (m : MultiIndex 4) : ℝ :=
  if m = Pi.single i m.degree ∧ ∃ j ≤ m.degree, m.degree = 2 ^ j + 1 then
    ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)
  else 0

/-- Definitional unfolding of `lacunaryBeta`. -/
theorem lacunaryBeta_def (C : ℝ) (i : Fin 4) (m : MultiIndex 4) :
    lacunaryBeta C i m =
      if m = Pi.single i m.degree ∧ ∃ j ≤ m.degree, m.degree = 2 ^ j + 1 then
        ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)
      else 0 := by rfl

/-- `lacunaryBeta C i` is admissible (`IsAdmissibleCoeff C`) for $C \ge 0$. -/
theorem isAdmissibleCoeff_lacunaryBeta {C : ℝ} (hC : 0 ≤ C) (i : Fin 4) :
    IsAdmissibleCoeff C (lacunaryBeta C i) := fun m _ ↦ by
  rw [lacunaryBeta_def]; split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · simp only [abs_zero]; positivity

private lemma homogPart_lacunaryBeta (C : ℝ) (i : Fin 4) (p : ℕ) (z : Fin 4 → ℂ) :
    homogPart (lacunaryBeta C i) p z =
      if ∃ j ≤ p, p = 2 ^ j + 1 then
        ((((p - 1).factorial : ℝ) * C ^ (p - 1) : ℝ) : ℂ) * z i ^ p
      else 0 := by
  rw [homogPart_def]
  split_ifs with hp
  · rw [Finset.sum_eq_single (Pi.single i p : MultiIndex 4)]
    · have hdeg : MultiIndex.degree (Pi.single i p : MultiIndex 4) = p :=
        MultiIndex.degree_single i p
      have hcond : (Pi.single i p : MultiIndex 4) =
          Pi.single i (MultiIndex.degree (Pi.single i p : MultiIndex 4)) ∧
          ∃ j ≤ MultiIndex.degree (Pi.single i p : MultiIndex 4),
            MultiIndex.degree (Pi.single i p : MultiIndex 4) = 2 ^ j + 1 :=
        ⟨by rw [hdeg], by rw [hdeg]; exact hp⟩
      rw [lacunaryBeta_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot, hdeg,
        MultiIndex.monomial_single]
    · intro m hm hne
      have hm_deg : MultiIndex.degree m = p := mem_multiIndexDegFinset_iff.mp hm
      have hnot : ¬ (m = Pi.single i (MultiIndex.degree m) ∧
          ∃ j ≤ MultiIndex.degree m, MultiIndex.degree m = 2 ^ j + 1) := by
        rintro ⟨h1, _⟩; exact hne (hm_deg ▸ h1)
      rw [lacunaryBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp
    · intro hmem
      exact absurd (mem_multiIndexDegFinset_iff.mpr
        (MultiIndex.degree_single i p)) hmem
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_deg : MultiIndex.degree m = p := mem_multiIndexDegFinset_iff.mp hm
    have hnot : ¬ (m = Pi.single i (MultiIndex.degree m) ∧
        ∃ j ≤ MultiIndex.degree m, MultiIndex.degree m = 2 ^ j + 1) := by
      rintro ⟨_, h2⟩; exact hp (hm_deg ▸ h2)
    rw [lacunaryBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp

/-- Exact formula for `borelTransform (lacunaryBeta C i) (τ • ofRealPi c)`:
$\widehat{B}(\tau \mathbf{c}) = \frac{w \, g(w)}{C}$ with $w = C c_i \tau$. -/
theorem borelTransform_lacunaryBeta {C : ℝ} (hC : 0 < C) (i : Fin 4) {c : Fin 4 → ℝ}
    {τ : ℂ} :
    borelTransform (lacunaryBeta C i) (τ • ofRealPi c) =
      ((C : ℂ) * (c i : ℂ) * τ) * lacunarySeries ((C : ℂ) * (c i : ℂ) * τ) / (C : ℂ) := by
  let w : ℂ := (C : ℂ) * (c i : ℂ) * τ
  let f : {p : ℕ // 2 ≤ p} → ℂ := fun p ↦
    homogPart (lacunaryBeta C i) p.1 (τ • ofRealPi c) / ((p.1 - 1).factorial : ℂ)
  let ι : ℕ → {p : ℕ // 2 ≤ p} := fun j ↦
    ⟨2 ^ j + 1, by have := Nat.one_le_two_pow (n := j); omega⟩
  have hι : Function.Injective ι := fun j₁ j₂ h ↦ by
    have heq : 2 ^ j₁ + 1 = 2 ^ j₂ + 1 := Subtype.mk.inj h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ j₁ = 2 ^ j₂)
  have hsupp : Function.support f ⊆ Set.range ι := by
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hnot
    have hno_j : ¬ ∃ j ≤ p.1, p.1 = 2 ^ j + 1 := by
      rintro ⟨j, _, hj⟩; exact hnot ⟨j, Subtype.ext hj.symm⟩
    apply hp
    dsimp [f]
    rw [homogPart_lacunaryBeta, ite_eq_right_iff.mpr fun h ↦ absurd h hno_j, zero_div]
  rw [borelTransform_def, ← hι.tsum_eq hsupp]
  have hcomp : (fun j : ℕ ↦ f (ι j)) = fun j : ℕ ↦ (w / (C : ℂ)) * w ^ (2 ^ j) :=
    funext fun j ↦ by
      dsimp [f, ι]
      have hex : ∃ k ≤ 2 ^ j + 1, 2 ^ j + 1 = 2 ^ k + 1 :=
        ⟨j, Nat.le_succ_of_le Nat.lt_two_pow_self.le, rfl⟩
      rw [homogPart_lacunaryBeta, ite_eq_left_iff.mpr fun hnot ↦ absurd hex hnot]
      have hzi : (τ • ofRealPi c) i = τ * (c i : ℂ) := by simp [ofRealPi_apply]
      have hfac_ne : ((2 ^ j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
      rw [Nat.add_sub_cancel, hzi, pow_succ]; dsimp [w]; push_cast
      field_simp [hfac_ne, hC_ne]; ring
  rw [hcomp, tsum_mul_left, ← lacunarySeries_def w]; ring

/-- Holomorphy and natural boundary of $\tau \mapsto \widehat{B}(\tau \mathbf{c})$ for
`lacunaryBeta C i` on $|\tau| < 1 / (C |c_i|)$ ($c_i \neq 0$). -/
theorem lacunaryBeta_natural_boundary_coord {C : ℝ} (hC : 0 < C) (i : Fin 4)
    {c : Fin 4 → ℝ} (hci : c i ≠ 0) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ borelTransform (lacunaryBeta C i) (τ • ofRealPi c))
        (Metric.ball 0 (1 / (C * |c i|))) ∧
      ∀ {U : Set ℂ}, IsOpen U → (U ∩ Metric.sphere 0 (1 / (C * |c i|))).Nonempty →
        ∀ {H : ℂ → ℂ}, ContinuousOn H U →
          ¬ Set.EqOn H (fun τ : ℂ ↦ borelTransform (lacunaryBeta C i) (τ • ofRealPi c))
              (U ∩ Metric.ball 0 (1 / (C * |c i|))) := by
  let α : ℂ := (C : ℂ) * (c i : ℂ)
  have hα_norm : ‖α‖ = C * |c i| := by
    dsimp [α]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le,
      Complex.norm_real, Real.norm_eq_abs]
  have hα_pos : 0 < C * |c i| := mul_pos hC (abs_pos.mpr hci)
  have hα_ne : α ≠ 0 := fun h ↦ by have := congrArg norm h; simp [hα_norm, hα_pos.ne'] at this
  refine ⟨?_, ?_⟩
  · have hmaps : Set.MapsTo (fun τ : ℂ ↦ α * τ)
        (Metric.ball 0 (1 / (C * |c i|))) (Metric.ball 0 1) := fun τ hτ ↦ by
      rw [mem_ball_zero_iff] at hτ ⊢
      rw [norm_mul, hα_norm]; exact (lt_div_iff₀' hα_pos).mp hτ
    have hd1 : DifferentiableOn ℂ (fun τ : ℂ ↦ α * τ) (Metric.ball 0 (1 / (C * |c i|))) :=
      (differentiable_id.const_mul α).differentiableOn
    have hd2 : DifferentiableOn ℂ (fun τ : ℂ ↦ lacunarySeries (α * τ))
        (Metric.ball 0 (1 / (C * |c i|))) :=
      differentiableOn_lacunarySeries.comp hd1 hmaps
    exact ((hd1.mul hd2).div_const (C : ℂ)).congr fun τ _ ↦
      borelTransform_lacunaryBeta hC i
  · intro U hU hinter H hH heq
    let φ : ℂ → ℂ := fun w ↦ w / α
    let U' : Set ℂ := (φ ⁻¹' U) \ {0}
    have hU'_open : IsOpen U' :=
      ((continuous_id.div_const α).isOpen_preimage _ hU).sdiff isClosed_singleton
    obtain ⟨τ₀, hτ₀U, hτ₀S⟩ := hinter
    have hτ₀_norm : ‖τ₀‖ = 1 / (C * |c i|) := mem_sphere_zero_iff_norm.mp hτ₀S
    let w₀ : ℂ := α * τ₀
    have hw₀_norm : ‖w₀‖ = 1 := by
      dsimp [w₀]; rw [norm_mul, hα_norm, hτ₀_norm, mul_one_div_cancel hα_pos.ne']
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀_norm
    have hinter' : (U' ∩ Metric.sphere 0 1).Nonempty :=
      ⟨w₀, ⟨by dsimp [φ, w₀]; rwa [Set.mem_preimage, mul_div_cancel_left₀ _ hα_ne], hw₀_ne⟩,
        mem_sphere_zero_iff_norm.mpr hw₀_norm⟩
    let G : ℂ → ℂ := fun w ↦ (C : ℂ) * H (φ w) / w
    have hG_cont : ContinuousOn G U' :=
      (continuousOn_const.mul
        (hH.comp (continuous_id.div_const α).continuousOn fun w (hw : w ∈ U') ↦ hw.1)).div
        continuousOn_id fun w (hw : w ∈ U') ↦ hw.2
    refine lacunarySeries_natural_boundary hU'_open hinter' hG_cont fun w hw ↦ ?_
    have hwU : φ w ∈ U := hw.1.1
    have hw_ne : w ≠ 0 := hw.1.2
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.2
    have hφ_ball : φ w ∈ Metric.ball (0 : ℂ) (1 / (C * |c i|)) := by
      rw [mem_ball_zero_iff]; dsimp [φ]; rw [norm_div, hα_norm]
      exact div_lt_div_of_pos_right hw_lt hα_pos
    have hHφ := heq ⟨hwU, hφ_ball⟩
    dsimp only at hHφ
    rw [borelTransform_lacunaryBeta hC i] at hHφ
    have hαφ : (C : ℂ) * (c i : ℂ) * φ w = w := mul_div_cancel₀ w hα_ne
    rw [hαφ] at hHφ
    have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
    dsimp [G]; rw [hHφ]; field_simp [hC_ne, hw_ne]

/-- Theorem `thm:natural` (main conclusion): for every $\mathbf{c} \in \mathbb{R}^4 \setminus
\{0\}$, there exists an admissible coefficient family $\beta \in \mathcal{A}_C$ for which
$\tau \mapsto \widehat{B}(\tau \mathbf{c})$ is holomorphic on
$|\tau| < 1 / (C \|\mathbf{c}\|_\infty)$ and admits no continuous (hence no holomorphic)
continuation to any open set meeting the circle $|\tau| = 1 / (C \|\mathbf{c}\|_\infty)$. -/
theorem exists_admissible_natural_boundary {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    ∃ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β ∧
      DifferentiableOn ℂ (fun τ : ℂ ↦ borelTransform β (τ • ofRealPi c))
        (Metric.ball 0 (1 / (C * ‖c‖))) ∧
      ∀ U : Set ℂ, IsOpen U → (U ∩ Metric.sphere 0 (1 / (C * ‖c‖))).Nonempty →
        ∀ H : ℂ → ℂ, ContinuousOn H U →
          ¬ Set.EqOn H (fun τ : ℂ ↦ borelTransform β (τ • ofRealPi c))
              (U ∩ Metric.ball 0 (1 / (C * ‖c‖))) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 4 ↦ ‖c i‖₊)
  have hci₀ : |c i₀| = ‖c‖ := by
    rw [Pi.norm_def, congrArg NNReal.toReal hi₀, coe_nnNorm, Real.norm_eq_abs]
  have hci₀_ne : c i₀ ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at hci₀; exact (norm_pos_iff.mpr hc).ne hci₀
  obtain ⟨hd, hnat⟩ := lacunaryBeta_natural_boundary_coord hC i₀ hci₀_ne
  rw [hci₀] at hd hnat
  exact ⟨lacunaryBeta C i₀, isAdmissibleCoeff_lacunaryBeta hC.le i₀, hd,
    fun U hU hinter H hH ↦ hnat hU hinter hH⟩

/-- Corollary `cor:noborel` (Part 1, ray continuation obstruction): for every $\mathbf{c} \neq 0$,
there exists $\beta \in \mathcal{A}_C$ such that along every ray $\{r e^{i \varphi} : r \ge 0\}$
($\varphi \in \mathbb{R}$, covering both classical Borel summation $\varphi = 0$ and lateral Borel
sums $\varphi \neq 0$), no open neighborhood $U$ of that ray carries a holomorphic (or even
continuous) continuation of $\tau \mapsto \widehat{B}(\tau \mathbf{c})$. -/
theorem no_borel_or_lateral_continuation {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    ∃ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β ∧
      ∀ (φ : ℝ) (U : Set ℂ), IsOpen U →
        (∀ r : ℝ, 0 ≤ r → (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ U) →
        ∀ H : ℂ → ℂ, ContinuousOn H U →
          ¬ Set.EqOn H (fun τ : ℂ ↦ borelTransform β (τ • ofRealPi c))
              (U ∩ Metric.ball 0 (1 / (C * ‖c‖))) := by
  obtain ⟨β, hβ, _, hnat⟩ := exists_admissible_natural_boundary hC hc
  refine ⟨β, hβ, fun φ U hU hray H hH ↦ ?_⟩
  let r₀ : ℝ := 1 / (C * ‖c‖)
  have hr₀ : 0 ≤ r₀ := div_nonneg zero_le_one (mul_nonneg hC.le (norm_nonneg c))
  let τ₀ : ℂ := (r₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hτ₀_S : τ₀ ∈ Metric.sphere (0 : ℂ) r₀ := by
    rw [mem_sphere_zero_iff_norm]; dsimp [τ₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  exact hnat U hU ⟨τ₀, hray r₀ hr₀, hτ₀_S⟩ H hH

/-- Analytically continued Borel integrand
$\tau \mapsto e^{-\tau} \frac{C c_0^2 \tau^2}{1 - C c_0 \tau} \cdot \frac{1}{\tau}$ of
`singleAxisPoleBeta C`. -/
noncomputable def singleAxisPoleIntegrand (C : ℝ) (c : Fin 4 → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (-τ) * (C * c 0 ^ 2 * τ ^ 2 / (1 - C * c 0 * τ)) / τ

/-- Definitional unfolding of `singleAxisPoleIntegrand`. -/
theorem singleAxisPoleIntegrand_def (C : ℝ) (c : Fin 4 → ℝ) (τ : ℝ) :
    singleAxisPoleIntegrand C c τ =
      Real.exp (-τ) * (C * c 0 ^ 2 * τ ^ 2 / (1 - C * c 0 * τ)) / τ := by rfl

/-- Inside the polydisc ($0 < \tau$ and $C \|\mathbf{c}\|_\infty \tau < 1$), `borelIntegrand` of
`singleAxisPoleBeta C` agrees with `singleAxisPoleIntegrand C c`. -/
theorem borelIntegrand_singleAxisPoleBeta_eq {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ}
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : C * ‖c‖ * τ < 1) :
    borelIntegrand (singleAxisPoleBeta C) c τ = singleAxisPoleIntegrand C c τ := by
  have hz : ofRealPi (τ • c) ∈ polydisc C := by
    rw [mem_polydisc_iff, norm_ofRealPi, norm_smul, Real.norm_of_nonneg hτ₀, lt_div_iff₀' hC]
    linarith
  rw [borelIntegrand_def, singleAxisPoleIntegrand_def, borelTransform_singleAxisPoleBeta hC hz]
  have h0 : (ofRealPi (τ • c)) 0 = ((τ * c 0 : ℝ) : ℂ) := by simp [ofRealPi_apply]
  rw [h0]
  have hre : ((C : ℂ) * ((τ * c 0 : ℝ) : ℂ) ^ 2 / (1 - (C : ℂ) * ((τ * c 0 : ℝ) : ℂ))).re =
      C * c 0 ^ 2 * τ ^ 2 / (1 - C * c 0 * τ) := by
    have hcast : (C : ℂ) * ((τ * c 0 : ℝ) : ℂ) ^ 2 / (1 - (C : ℂ) * ((τ * c 0 : ℝ) : ℂ)) =
        ((C * c 0 ^ 2 * τ ^ 2 / (1 - C * c 0 * τ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hre]

/-- Corollary `cor:noborel` (Part 2, simple-pole divergence): for $C > 0$ and any $\mathbf{c}$
with $c_0 > 0$, the truncated Borel integral $\int_0^{1/(C c_0) - \varepsilon}$ of
`singleAxisPoleIntegrand C c` diverges logarithmically to $+\infty$ as $\varepsilon \downarrow 0$,
and `singleAxisPoleIntegrand C c` is not integrable on $(0, 1 / (C c_0))$ (nor on $(0, \infty)$). -/
theorem singleAxisPoleBeta_borel_diverges {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ}
    (hc0 : 0 < c 0) :
    Tendsto (fun ε : ℝ ↦
        ∫ τ in (0 : ℝ)..(1 / (C * c 0) - ε), singleAxisPoleIntegrand C c τ)
      (𝓝[>] 0) atTop ∧
      ¬ IntegrableOn (singleAxisPoleIntegrand C c) (Set.Ioo 0 (1 / (C * c 0))) volume ∧
      ¬ IntegrableOn (singleAxisPoleIntegrand C c) (Set.Ioi 0) volume := by
  let a : ℝ := 1 / (C * c 0)
  have ha_pos : 0 < a := div_pos one_pos (mul_pos hC hc0)
  have hsimp_val : ∀ τ : ℝ, 0 < τ → τ < a →
      singleAxisPoleIntegrand C c τ = Real.exp (-τ) * (c 0 * τ / (a - τ)) := by
    intro τ hτ_pos hτ_lt
    rw [singleAxisPoleIntegrand_def]
    have ha_mul : C * c 0 * a = 1 := by dsimp [a]; field_simp [hC.ne', hc0.ne']
    have hden1 : 1 - C * c 0 * τ ≠ 0 := by
      have hlt : C * c 0 * τ < C * c 0 * a := mul_lt_mul_of_pos_left hτ_lt (mul_pos hC hc0)
      linarith
    have hden2 : a - τ ≠ 0 := sub_ne_zero.mpr hτ_lt.ne'
    field_simp [hτ_pos.ne', hden1, hden2]
    rw [div_eq_one_iff_eq (by convert hden1 using 1; ring),
      show C * c 0 * (a - τ) = C * c 0 * a - τ * C * c 0 by ring, ha_mul]
  have htrunc_ge : ∀ ε : ℝ, 0 < ε → ε < a / 2 →
      c 0 * (a / 2) * Real.exp (-a) * (Real.log (a / 2) - Real.log ε) ≤
        ∫ τ in (0 : ℝ)..(a - ε), singleAxisPoleIntegrand C c τ := by
    intro ε hε_pos hε_lt
    have ha2_nn : 0 ≤ a / 2 := (half_pos ha_pos).le
    have ha2_le : a / 2 ≤ a - ε := by linarith
    have haε_nn : 0 ≤ a - ε := ha2_nn.trans ha2_le
    let g : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * (c 0 * τ / (a - τ))
    have hg_cont : ContinuousOn g (Set.Icc 0 (a - ε)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul
        ((continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          fun τ hτ ↦ sub_ne_zero.mpr (by linarith [hτ.2]))
    have hcongr : Set.EqOn (singleAxisPoleIntegrand C c) g (Set.Ioc 0 (a - ε)) :=
      fun τ hτ ↦ hsimp_val τ hτ.1 (by linarith [hτ.2])
    have hg_int_0_a2 : IntervalIntegrable g volume 0 (a / 2) :=
      (hg_cont.mono (Set.Icc_subset_Icc_right ha2_le)).intervalIntegrable_of_Icc ha2_nn
    have hg_int_a2_eps : IntervalIntegrable g volume (a / 2) (a - ε) :=
      (hg_cont.mono (Set.Icc_subset_Icc_left ha2_nn)).intervalIntegrable_of_Icc ha2_le
    have hg_nonneg_0_a2 : 0 ≤ ∫ τ in (0 : ℝ)..(a / 2), g τ :=
      intervalIntegral.integral_nonneg ha2_nn fun τ hτ ↦ by
        dsimp [g]
        exact mul_nonneg (Real.exp_pos _).le
          (div_nonneg (mul_nonneg hc0.le hτ.1) (by linarith [hτ.2]))
    have hinv_cont : ContinuousOn (fun τ : ℝ ↦ (a - τ)⁻¹) (Set.Icc (a / 2) (a - ε)) :=
      (continuousOn_const.sub continuousOn_id).inv₀ fun τ hτ ↦ by
        dsimp; exact sub_ne_zero.mpr (by linarith [hτ.2])
    have hinv_int : IntervalIntegrable (fun τ : ℝ ↦ (a - τ)⁻¹) volume (a / 2) (a - ε) :=
      hinv_cont.intervalIntegrable_of_Icc ha2_le
    have hlog_int :
        (∫ τ in (a / 2)..(a - ε), (a - τ)⁻¹) = Real.log (a / 2) - Real.log ε := by
      have hderiv : ∀ τ ∈ Set.uIcc (a / 2) (a - ε),
          HasDerivAt (fun s : ℝ ↦ -Real.log (a - s)) ((a - τ)⁻¹) τ := fun τ hτ ↦ by
        rw [Set.uIcc_of_le ha2_le] at hτ
        have hd := (((hasDerivAt_id τ).const_sub a).log (by linarith [hτ.2] : a - τ ≠ 0)).neg
        exact (by ring : -((-1 : ℝ) / (a - τ)) = (a - τ)⁻¹) ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_int, sub_sub_cancel,
        show a - a / 2 = a / 2 by ring]; ring
    have hg_mono : c 0 * (a / 2) * Real.exp (-a) * (Real.log (a / 2) - Real.log ε) ≤
        ∫ τ in (a / 2)..(a - ε), g τ := by
      rw [← hlog_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ha2_le (hinv_int.const_mul _) hg_int_a2_eps
        fun τ hτ ↦ ?_
      dsimp [g]
      have hexp_le : Real.exp (-a) ≤ Real.exp (-τ) := Real.exp_le_exp.mpr (by linarith [hτ.2])
      have hpos_inv : 0 < (a - τ)⁻¹ := inv_pos.mpr (by linarith [hτ.2])
      have hτ_ge : a / 2 ≤ τ := hτ.1
      have hτ_nn : 0 ≤ τ := ha2_nn.trans hτ_ge
      calc
        c 0 * (a / 2) * Real.exp (-a) * (a - τ)⁻¹
            ≤ c 0 * τ * Real.exp (-τ) * (a - τ)⁻¹ := by gcongr
        _ = Real.exp (-τ) * (c 0 * τ / (a - τ)) := by ring
    rw [intervalIntegral.integral_of_le haε_nn, setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le haε_nn,
      ← intervalIntegral.integral_add_adjacent_intervals hg_int_0_a2 hg_int_a2_eps]
    linarith [hg_nonneg_0_a2, hg_mono]
  have htend : Tendsto (fun ε : ℝ ↦ ∫ τ in (0 : ℝ)..(a - ε), singleAxisPoleIntegrand C c τ)
      (𝓝[>] 0) atTop := by
    have hlog_top : Tendsto (fun ε : ℝ ↦ Real.log (a / 2) - Real.log ε) (𝓝[>] 0) atTop := by
      simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_left (𝓝[>] 0)
        (Real.log (a / 2)) (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have hmul_top :=
      hlog_top.const_mul_atTop (mul_pos (mul_pos hc0 (half_pos ha_pos)) (Real.exp_pos (-a)))
    exact tendsto_atTop_mono' (𝓝[>] 0)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos ha_pos))
        fun ε hε ↦ htrunc_ge ε hε.1 hε.2)
      hmul_top
  have hnot_Ioo : ¬ IntegrableOn (singleAxisPoleIntegrand C c) (Set.Ioo 0 a) volume := by
    intro hint
    have hub : ∀ ε ∈ Set.Ioo (0 : ℝ) a,
        (∫ τ in (0 : ℝ)..(a - ε), singleAxisPoleIntegrand C c τ) ≤
          ∫ τ in Set.Ioo 0 a, singleAxisPoleIntegrand C c τ := by
      intro ε hε
      have haε_nn : 0 ≤ a - ε := by linarith [hε.2]
      rw [intervalIntegral.integral_of_le haε_nn, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hint
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun τ hτ ↦ by
          rw [hsimp_val τ hτ.1 hτ.2]
          exact mul_nonneg (Real.exp_pos _).le
            (div_nonneg (mul_nonneg hc0.le hτ.1.le) (by linarith [hτ.2]))))
        (Filter.Eventually.of_forall fun τ hτ ↦ ⟨hτ.1, by linarith [hτ.2, hε.1]⟩)
    have hev_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 a := Ioo_mem_nhdsGT ha_pos
    obtain ⟨ε, hε_mem, hε_gt⟩ :=
      (hev_mem.and
        (htend.eventually_gt_atTop (∫ τ in Set.Ioo 0 a, singleAxisPoleIntegrand C c τ))).exists
    linarith [hub ε hε_mem]
  exact ⟨htend, hnot_Ioo, fun hint_Ioi ↦ hnot_Ioo (hint_Ioi.mono_set Set.Ioo_subset_Ioi_self)⟩

end NaturalBoundary

/-! ### Section 9.3: No Exact, Coefficient-Continuous Linear Rule Exists -/

section NoCanonical

/-- The linear span $V$ of the admissible class $\mathcal{A}_C$ coincides with
`admissibleCoeffSubmodule C` for $C \ge 0$. -/
theorem span_isAdmissibleCoeff_eq {C : ℝ} (hC : 0 ≤ C) :
    Submodule.span ℝ {β : MultiIndex 4 → ℝ | IsAdmissibleCoeff C β} =
      admissibleCoeffSubmodule C := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun β hβ ↦ hβ.isPolydiscAdmissible
  · rintro β ⟨M, hM, hβM⟩
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · refine Submodule.subset_span fun m hm ↦ ?_
      have h0 := hβM m hm; simp only [zero_mul] at h0; exact h0.trans (by positivity)
    · have hadm : IsAdmissibleCoeff C (M⁻¹ • β) := fun m hm ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        exact (inv_mul_le_iff₀ hM_pos).mpr ((hβM m hm).trans_eq (mul_assoc M _ _))
      have hsmul : M • (M⁻¹ • β) = β := by ext m; simp [mul_inv_cancel_left₀ hM_pos.ne']
      exact hsmul ▸ Submodule.smul_mem _ M (Submodule.subset_span hadm)

/-- The weighted supremum seminorm
$\|\beta\|_C := \sup_{|\mathbf{m}| \ge 2}
\frac{|\beta(\mathbf{m})|}{(|\mathbf{m}| - 1)! \, C^{|\mathbf{m}| - 1}}$
on `admissibleCoeffSubmodule C`. -/
noncomputable def admissibleNorm (C : ℝ) (β : MultiIndex 4 → ℝ) : ℝ :=
  ⨆ m : {m : MultiIndex 4 // 2 ≤ m.degree},
    |β m.1| / (((m.1.degree - 1).factorial : ℝ) * C ^ (m.1.degree - 1))

/-- Definitional unfolding of `admissibleNorm`. -/
theorem admissibleNorm_def (C : ℝ) (β : MultiIndex 4 → ℝ) :
    admissibleNorm C β =
      ⨆ m : {m : MultiIndex 4 // 2 ≤ m.degree},
        |β m.1| / (((m.1.degree - 1).factorial : ℝ) * C ^ (m.1.degree - 1)) := by rfl

/-- Evaluation `admissibleNorm C 0 = 0`. -/
@[simp, grind =]
theorem admissibleNorm_zero (C : ℝ) : admissibleNorm C 0 = 0 := by simp [admissibleNorm_def]

/-- Nonnegativity of `admissibleNorm` for $C \ge 0$. -/
theorem admissibleNorm_nonneg {C : ℝ} (hC : 0 ≤ C) (β : MultiIndex 4 → ℝ) :
    0 ≤ admissibleNorm C β := by
  rw [admissibleNorm_def]
  exact Real.iSup_nonneg fun m ↦ div_nonneg (abs_nonneg _) (by positivity)

/-- Boundedness of the defining ratios of `admissibleNorm` for every
$\beta \in \text{`admissibleCoeffSubmodule C`}$ ($C > 0$). -/
theorem bddAbove_admissibleNorm_range {C : ℝ} (hC : 0 < C) {β : MultiIndex 4 → ℝ}
    (hβ : β ∈ admissibleCoeffSubmodule C) :
    BddAbove (Set.range fun m : {m : MultiIndex 4 // 2 ≤ m.degree} ↦
      |β m.1| / (((m.1.degree - 1).factorial : ℝ) * C ^ (m.1.degree - 1))) := by
  obtain ⟨M, _, hM⟩ := hβ
  refine ⟨M, ?_⟩
  rintro _ ⟨m, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  exact (hM m.1 m.2).trans_eq (mul_assoc _ _ _)

/-- Characterization $\mathcal{A}_C = \{\beta \in V : \|\beta\|_C \le 1\}$ for $C > 0$. -/
theorem isAdmissibleCoeff_iff_mem_and_admissibleNorm_le {C : ℝ} (hC : 0 < C)
    (β : MultiIndex 4 → ℝ) :
    IsAdmissibleCoeff C β ↔ β ∈ admissibleCoeffSubmodule C ∧ admissibleNorm C β ≤ 1 := by
  have : Nonempty {m : MultiIndex 4 // 2 ≤ m.degree} :=
    ⟨⟨Pi.single 0 2, by rw [MultiIndex.degree_single]⟩⟩
  constructor
  · intro hβ
    refine ⟨hβ.isPolydiscAdmissible, ?_⟩
    rw [admissibleNorm_def]
    exact ciSup_le fun m ↦ (div_le_one (by positivity)).mpr (hβ m.1 m.2)
  · rintro ⟨hmem, hle⟩ m hm
    rw [← div_le_one (by positivity)]
    exact (le_ciSup (bddAbove_admissibleNorm_range hC hmem) ⟨m, hm⟩).trans
      (by simpa [admissibleNorm_def] using hle)

/-- Every finitely supported coefficient family belongs to `admissibleCoeffSubmodule C` for
$C > 0$. -/
theorem mem_admissibleCoeffSubmodule_of_finite_support {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hfin : (Function.support β).Finite) :
    β ∈ admissibleCoeffSubmodule C := by
  let s : Finset (MultiIndex 4) := hfin.toFinset
  let f : MultiIndex 4 → ℝ := fun m ↦
    |β m| / (((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1))
  let M : ℝ := ∑ m ∈ s, f m
  refine ⟨M, Finset.sum_nonneg fun m _ ↦ div_nonneg (abs_nonneg _) (by positivity), fun m _ ↦ ?_⟩
  by_cases hm0 : β m = 0
  · simp only [hm0, abs_zero]; positivity
  · have hden : 0 < ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := f) (fun x _ ↦ div_nonneg (abs_nonneg _) (by positivity))
        (hfin.mem_toFinset.mpr hm0)) hden.le
    dsimp [f] at hmul
    rwa [div_mul_cancel₀ _ hden.ne', ← mul_assoc] at hmul

/-- Theorem `thm:nocanonical`: for any $\Omega \subseteq \mathbb{R}^4 \setminus \{0\}$, there is
no $\mathbb{R}$-linear map $S : V \to \mathbb{R}^\Omega$ on
$V = \text{`admissibleCoeffSubmodule C`}$ that is exact on finitely supported coefficient families
and for some $\mathbf{c} \in \Omega$ is either bounded with respect to $\|\cdot\|_C$ or
sequentially continuous along coefficientwise convergent sequences in $\mathcal{A}_C$. -/
theorem no_canonical_linear_rule {C : ℝ} (hC : 0 < C) {Ω : Set (Fin 4 → ℝ)}
    (hΩ₀ : ∀ c ∈ Ω, c ≠ 0)
    (S : admissibleCoeffSubmodule C →ₗ[ℝ] (Ω → ℝ))
    (hexact : ∀ β : admissibleCoeffSubmodule C, (Function.support β.1).Finite →
      ∀ c : Ω, S β c = formalBetaSum β.1 c.1) :
    ¬ ∃ c : Ω,
      (∃ K : ℝ, ∀ β : admissibleCoeffSubmodule C, |S β c| ≤ K * admissibleNorm C β.1) ∨
      (∀ (βseq : ℕ → admissibleCoeffSubmodule C) (βlim : admissibleCoeffSubmodule C),
        (∀ k, IsAdmissibleCoeff C (βseq k).1) → IsAdmissibleCoeff C βlim.1 →
        (∀ m, Tendsto (fun k ↦ (βseq k).1 m) atTop (𝓝 (βlim.1 m))) →
        Tendsto (fun k ↦ S (βseq k) c) atTop (𝓝 (S βlim c))) := by
  rintro ⟨c, hcont⟩
  have hc0 : c.1 ≠ 0 := hΩ₀ c.1 c.2
  have hc_pos : 0 < ‖c.1‖ := norm_pos_iff.mpr hc0
  let sgn : MultiIndex 4 → ℝ := fun m ↦ if 0 ≤ MultiIndex.monomial c.1 m then 1 else -1
  have hsgn_abs : ∀ m : MultiIndex 4, |sgn m| = 1 := fun m ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ m : MultiIndex 4,
      sgn m * MultiIndex.monomial c.1 m = MultiIndex.monomial (fun i ↦ |c.1 i|) m := fun m ↦ by
    have hmon : |MultiIndex.monomial c.1 m| = MultiIndex.monomial (fun i ↦ |c.1 i|) m := by
      simp [MultiIndex.monomial_def, Finset.abs_prod, abs_pow]
    rw [← hmon]; dsimp [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  let βsharp : MultiIndex 4 → ℝ := fun m ↦
    if 2 ≤ m.degree then ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) * sgn m else 0
  have hsharp_adm : IsAdmissibleCoeff C βsharp := fun m hm ↦ by
    have hval : βsharp m = ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) * sgn m :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot
    rw [hval, abs_mul, hsgn_abs m, mul_one, abs_of_nonneg (by positivity)]
  let βtrunc : ℕ → MultiIndex 4 → ℝ := fun k m ↦ if m.degree ≤ k then βsharp m else 0
  have htrunc_adm : ∀ k : ℕ, IsAdmissibleCoeff C (βtrunc k) := fun k m hm ↦ by
    dsimp [βtrunc]; split_ifs
    · exact hsharp_adm m hm
    · simp only [abs_zero]; positivity
  have htrunc_fin : ∀ k : ℕ, (Function.support (βtrunc k)).Finite := fun k ↦ by
    let F : Finset (MultiIndex 4) := (Finset.range (k + 1)).biUnion multiIndexDegFinset
    refine F.finite_toSet.subset fun m hm ↦ ?_
    rw [Function.mem_support] at hm
    have hmk : m.degree ≤ k := by by_contra hnot; exact hm (by simp [βtrunc, hnot])
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨m.degree, Finset.mem_range.mpr (by omega), mem_multiIndexDegFinset_iff.mpr rfl⟩)
  let βseq : ℕ → admissibleCoeffSubmodule C := fun k ↦
    ⟨βtrunc k, (htrunc_adm k).isPolydiscAdmissible⟩
  let βlim : admissibleCoeffSubmodule C := ⟨βsharp, hsharp_adm.isPolydiscAdmissible⟩
  have hval_ge : ∀ k : ℕ, 2 ≤ k →
      ‖c.1‖ * (((k - 1).factorial : ℝ) * (C * ‖c.1‖) ^ (k - 1)) ≤ S (βseq k) c := by
    intro k hk2
    let sk : Finset {p : ℕ // 2 ≤ p} :=
      (Finset.Icc 2 k).attach.map
        ⟨fun p ↦ ⟨p.1, (Finset.mem_Icc.mp p.2).1⟩,
         fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hvanish : ∀ p : {p : ℕ // 2 ≤ p}, p ∉ sk → homogPartReal (βtrunc k) p.1 c.1 = 0 := by
      intro p hp_not
      have hpk : k < p.1 := by
        by_contra hle
        exact hp_not (Finset.mem_map.mpr
          ⟨⟨p.1, Finset.mem_Icc.mpr ⟨p.2, Nat.le_of_not_lt hle⟩⟩, Finset.mem_attach _ _, rfl⟩)
      rw [homogPartReal_def]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_deg : m.degree = p.1 := mem_multiIndexDegFinset_iff.mp hm
      simp [βtrunc, show ¬ m.degree ≤ k by omega]
    have hpk_mem : (⟨k, hk2⟩ : {p : ℕ // 2 ≤ p}) ∈ sk :=
      Finset.mem_map.mpr ⟨⟨k, Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hnn : ∀ p ∈ sk, 0 ≤ homogPartReal (βtrunc k) p.1 c.1 := by
      intro p hp_in
      obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_map.mp hp_in
      rw [homogPartReal_def]
      refine Finset.sum_nonneg fun m hm ↦ ?_
      have hm_deg : m.degree = q := mem_multiIndexDegFinset_iff.mp hm
      have hmk : m.degree ≤ k := hm_deg ▸ (Finset.mem_Icc.mp hq).2
      have hm2 : 2 ≤ m.degree := hm_deg ▸ (Finset.mem_Icc.mp hq).1
      have hbt : βtrunc k m = ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) * sgn m := by
        dsimp [βtrunc, βsharp]; simp [hmk, hm2]
      rw [hbt, mul_assoc, hsgn_mul m]
      exact mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) _)
    have hterm_k : homogPartReal (βtrunc k) k c.1 =
        ((k - 1).factorial : ℝ) * C ^ (k - 1) *
          Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ |c.1 i|) k := by
      rw [homogPartReal_def, completeHomog_univ_eq_sum_multiIndexDegFinset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_deg : m.degree = k := mem_multiIndexDegFinset_iff.mp hm
      have hmk : m.degree ≤ k := hm_deg.le
      have hm2 : 2 ≤ m.degree := hm_deg ▸ hk2
      have hbt : βtrunc k m = ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) * sgn m := by
        dsimp [βtrunc, βsharp]; simp [hmk, hm2]
      rw [hbt, hm_deg, mul_assoc, hsgn_mul m]
    have hnorm_abs : ‖fun i : Fin 4 ↦ |c.1 i|‖ = ‖c.1‖ := by simp [Pi.norm_def]
    have hch_ge : ‖c.1‖ ^ k ≤
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ |c.1 i|) k := by
      simpa [hnorm_abs] using norm_pow_le_completeHomog (fun i ↦ abs_nonneg (c.1 i)) k
    have hsingle := Finset.single_le_sum hnn hpk_mem
    dsimp at hsingle; rw [hterm_k] at hsingle
    have hpowk : ‖c.1‖ ^ k = ‖c.1‖ * ‖c.1‖ ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    calc
      ‖c.1‖ * (((k - 1).factorial : ℝ) * (C * ‖c.1‖) ^ (k - 1))
          = ((k - 1).factorial : ℝ) * C ^ (k - 1) * ‖c.1‖ ^ k := by rw [hpowk, mul_pow]; ring
      _ ≤ ((k - 1).factorial : ℝ) * C ^ (k - 1) *
            Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ |c.1 i|) k :=
            mul_le_mul_of_nonneg_left hch_ge (by positivity)
      _ ≤ S (βseq k) c := by
            rw [hexact (βseq k) (htrunc_fin k) c, formalBetaSum_def, tsum_eq_sum hvanish]
            exact hsingle
  have htend_atTop : Tendsto (fun k : ℕ ↦ S (βseq k) c) atTop atTop := by
    have hbase := (tendsto_factorial_mul_pow_atTop (mul_pos hC hc_pos)).const_mul_atTop hc_pos
    have hshift : Tendsto (fun k : ℕ ↦
        ‖c.1‖ * (((k - 1).factorial : ℝ) * (C * ‖c.1‖) ^ (k - 1))) atTop atTop := by
      rw [← tendsto_add_atTop_iff_nat 1]; simpa using hbase
    exact tendsto_atTop_mono' atTop
      (Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ hval_ge k hk⟩) hshift
  rcases hcont with ⟨K, hK⟩ | hseq_cont
  · have hnorm_le1 : ∀ k : ℕ, admissibleNorm C (βseq k).1 ≤ 1 := fun k ↦
      ((isAdmissibleCoeff_iff_mem_and_admissibleNorm_le hC (βtrunc k)).mp (htrunc_adm k)).2
    have hnorm_eq1 : ∀ k : ℕ, 2 ≤ k → admissibleNorm C (βseq k).1 = 1 := fun k hk2 ↦ by
      apply le_antisymm (hnorm_le1 k)
      let m₀ : {m : MultiIndex 4 // 2 ≤ m.degree} :=
        ⟨Pi.single 0 2, by rw [MultiIndex.degree_single]⟩
      have hdeg0 : m₀.1.degree = 2 := MultiIndex.degree_single 0 2
      have hmk0 : m₀.1.degree ≤ k := by rw [hdeg0]; exact hk2
      have hbt0 : (βseq k).1 m₀.1 =
          ((m₀.1.degree - 1).factorial : ℝ) * C ^ (m₀.1.degree - 1) * sgn m₀.1 := by
        dsimp [βseq, βtrunc, βsharp]; simp [hmk0, m₀.2]
      have hval0 : |(βseq k).1 m₀.1| /
          (((m₀.1.degree - 1).factorial : ℝ) * C ^ (m₀.1.degree - 1)) = 1 := by
        rw [hbt0, abs_mul, hsgn_abs m₀.1, mul_one, abs_of_nonneg (by positivity),
          div_self (by positivity)]
      rw [admissibleNorm_def, ← hval0]
      exact le_ciSup (bddAbove_admissibleNorm_range hC (βseq k).2) m₀
    obtain ⟨k, hk_prop⟩ :=
      Filter.eventually_atTop.mp
        ((Filter.eventually_ge_atTop 2).and (htend_atTop.eventually_gt_atTop K))
    obtain ⟨hk2, hkK⟩ := hk_prop k le_rfl
    have hbound_k := hK (βseq k)
    rw [hnorm_eq1 k hk2, mul_one] at hbound_k
    linarith [le_abs_self (S (βseq k) c)]
  · have hptwise : ∀ m : MultiIndex 4, Tendsto (fun k ↦ (βseq k).1 m) atTop (𝓝 (βlim.1 m)) :=
      fun m ↦ tendsto_atTop_of_eventually_const (i₀ := m.degree) fun k hk ↦ by
        dsimp [βseq, βlim, βtrunc]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
    exact not_tendsto_atTop_of_tendsto_nhds
      (hseq_cont βseq βlim htrunc_adm hsharp_adm hptwise) htend_atTop

/-- Corollary of Theorem `thm:nocanonical` for nonempty $\Omega \subseteq \mathbb{R}^4 \setminus
\{0\}$: no $\mathbb{R}$-linear map $S : V \to \mathbb{R}^\Omega$ can be exact on polynomials and
pointwise bounded or sequentially continuous on $\Omega$. -/
theorem no_canonical_linear_rule_forall {C : ℝ} (hC : 0 < C) {Ω : Set (Fin 4 → ℝ)}
    (hΩ_ne : Ω.Nonempty) (hΩ₀ : ∀ c ∈ Ω, c ≠ 0) :
    ¬ ∃ S : admissibleCoeffSubmodule C →ₗ[ℝ] (Ω → ℝ),
      (∀ β : admissibleCoeffSubmodule C, (Function.support β.1).Finite →
        ∀ c : Ω, S β c = formalBetaSum β.1 c.1) ∧
      ∀ c : Ω,
        (∃ K : ℝ, ∀ β : admissibleCoeffSubmodule C, |S β c| ≤ K * admissibleNorm C β.1) ∨
        (∀ (βseq : ℕ → admissibleCoeffSubmodule C) (βlim : admissibleCoeffSubmodule C),
          (∀ k, IsAdmissibleCoeff C (βseq k).1) → IsAdmissibleCoeff C βlim.1 →
          (∀ m, Tendsto (fun k ↦ (βseq k).1 m) atTop (𝓝 (βlim.1 m))) →
          Tendsto (fun k ↦ S (βseq k) c) atTop (𝓝 (S βlim c))) := by
  rintro ⟨S, hexact, hall⟩
  obtain ⟨c₀, hc₀⟩ := hΩ_ne
  exact no_canonical_linear_rule hC hΩ₀ S hexact ⟨⟨c₀, hc₀⟩, hall ⟨c₀, hc₀⟩⟩

end NoCanonical

end Papers.arxiv_2609_29605
