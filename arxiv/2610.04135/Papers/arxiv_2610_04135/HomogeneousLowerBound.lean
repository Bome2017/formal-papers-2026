module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04135.Perturbation
public import Papers.arxiv_2610_04135.Setup

/-!
# Homogeneous-Trial Intermediate-$t$ Minimax Lower Bound

Formalizes Section 3.2 and its proofs from Lee and Kennedy (`arXiv:2610.04135`), together
with reusable normalized tapered Legendre sum and symmetric two-hypothesis density helpers:

1. **Admissible constants and degree blocks** (`IsAdmissibleHomoConstants`,
   `exists_admissibleHomoConstants`, `admissibleDegreesHomo`, `intBlockHomo`, `smallBlockHomo`):
   formalizes Assumption 1, the admissible degree set
   $\mathcal{M}_t = \{m \in \mathbb{N} : m_0 \le m \le \lfloor \rho t \rfloor\}$, and the
   consecutive Legendre blocks $J_{\mathrm{int}} = \{2R+1, \dots, m\}$ and
   $J_{\mathrm{small}} = \{t+2R+1, \dots, t+2R+W_0\}$.
2. **Localized block comparison and variational optimality** (`localizedBlockSum`,
   `localized_block_comparison`, `min_quadraticForm_localized_block`): proves Lemma 3 that
   $K_{J_{\mathrm{int}}}(u, u) = \sum_{k \in J_{\mathrm{int}}} \lambda_{t,k}^{-1}\phi_k(u)^2$
   is comparable to $S_m(u)$ uniformly over $t \ge t_0$, $m \in \mathcal{M}_t$, and
   $u \in [\delta, 1 - \delta]$.
3. **Tapered perturbation and quadratic-form bound** (`perturbationHomoInt`,
   `operator_bound_homo`): proves Lemma 4 that
   $\langle g_{J_{\mathrm{int}}}, \mathtt{BD}_t g_{J_{\mathrm{int}}} \rangle_{L^2([0, 1])}
   \le C S_m(u)^{-1}$ via bandedness of
   $\beta_{\ell k} = \langle w_R \phi_k, \phi_\ell \rangle_{L^2}$ and Lemma 10.
4. **Hölder norm bound and intermediate-$t$ lower bound** (`holder_bound_homo`,
   `statLowerBoundAmplitude`, `statLowerBoundPlus`, `statLowerBoundMinus`, `stat_lower_bound`):
   proves Lemma 5 and Theorem 2.

## Main declarations

* `IsAdmissibleHomoConstants`, `exists_admissibleHomoConstants`, `admissibleDegreesHomo`,
  `admissibleDegreesHomo_def`, `mem_admissibleDegreesHomo_iff`, `le_of_mem_admissibleDegreesHomo`,
  `cast_le_mul_of_mem_admissibleDegreesHomo`, `add_two_mul_le_of_mem_admissibleDegreesHomo`,
  `le_sub_two_mul_of_mem_admissibleDegreesHomo`, `nonempty_admissibleDegreesHomo`,
  `one_le_of_mem_admissibleDegreesHomo`, `one_le_of_ge_t₀`,
  `intBlockHomo`, `intBlockHomo_def`, `mem_intBlockHomo_iff`, `card_intBlockHomo`,
  `smallBlockHomo`, `smallBlockHomo_def`, `mem_smallBlockHomo_iff`, `card_smallBlockHomo`
* `localizedBlockSum`, `localizedBlockSum_def`, `localizedBlockSum_nonneg`,
  `localizedBlockSum_le_invEigenSum`, `localizedBlockSum_ge_block`, `localizedBlockSum_pos`,
  `localized_block_comparison`, `min_quadraticForm_localized_block`
* `perturbationHomoInt`, `perturbationHomoInt_def`, `perturbationHomoInt_self`,
  `integral_perturbationHomoInt`, `operator_bound_homo`
* `normalizedTaperedLegendreSum`, `normalizedTaperedLegendreSum_def`,
  `contDiff_normalizedTaperedLegendreSum`, `abs_iteratedDeriv_normalizedTaperedLegendreSum_le`,
  `holder_bound_homo`, `symmetric_perturbation_two_hypotheses`,
  `statLowerBoundAmplitude`, `statLowerBoundAmplitude_def`,
  `statLowerBoundPlus`, `statLowerBoundPlus_def`, `statLowerBoundPlus_apply`,
  `statLowerBoundMinus`, `statLowerBoundMinus_def`, `statLowerBoundMinus_apply`,
  `stat_lower_bound`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{assm:constants_homo}`: `IsAdmissibleHomoConstants`, `admissibleDegreesHomo`,
    `intBlockHomo`, `smallBlockHomo`.
  - `\label{lem:localized_block_comparison}`: `localizedBlockSum`,
    `localized_block_comparison`, `min_quadraticForm_localized_block`.
  - `\label{eq:pert_stat}`, `\label{lem:operator_bound}`: `perturbationHomoInt`,
    `operator_bound_homo`.
  - `\label{lem:holder_bound}`,
    `\label{thm:stat_lower_bound}`: `holder_bound_homo`, `statLowerBoundAmplitude`,
    `statLowerBoundPlus`, `statLowerBoundMinus`, `stat_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Real Set
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Admissible Constants and Degree Blocks (Assumption 1) -/

section AdmissibleConstants

/-- **Assumption 1**: admissible parameter tuple
`(δ, r, R, W₀, c_blk, C_blk, ρ, m₀, t₀)` for the homogeneous-trial intermediate lower bound. -/
structure IsAdmissibleHomoConstants (δ : ℝ) (r R W₀ : ℕ) (c_blk C_blk ρ : ℝ)
    (m₀ t₀ : ℕ) : Prop where
  /-- Interior margin $\delta \in (0, 1/2)$. -/
  hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)
  /-- Tapering exponent $R \ge r + 2$. -/
  hR : r + 2 ≤ R
  /-- Minimum block width $W_0 \ge 1$ from Lemma 2. -/
  hW₀ : 1 ≤ W₀
  /-- Lower block constant $c_{\mathrm{blk}} > 0$ from Lemma 2. -/
  hc_blk : 0 < c_blk
  /-- Upper block constant $C_{\mathrm{blk}} > 0$ from Lemma 2. -/
  hC_blk : 0 < C_blk
  /-- Uniform consecutive Legendre block bounds on $[\delta, 1 - \delta]$ for widths $w \ge W_0$. -/
  hblock : ∀ u ∈ Set.Icc δ (1 - δ), ∀ a w : ℕ, W₀ ≤ w →
    c_blk * (w : ℝ) ≤ ∑ k ∈ indexBlock a w, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ∧
    ∑ k ∈ indexBlock a w, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤ C_blk * (w : ℝ)
  /-- Upper degree fraction $\rho \in (0, 1)$. -/
  hρ : ρ ∈ Set.Ioo (0 : ℝ) 1
  /-- Minimum admissible degree $m_0 \ge \max\{2W_0 + 2, 4R\}$. -/
  hm₀ : max (2 * W₀ + 2) (4 * R) ≤ m₀
  /-- Minimum trial threshold $t_0 \ge \lceil \max\{m_0 / \rho, 2R / (1 - \rho)\} \rceil$. -/
  ht₀ : Nat.ceil (max ((m₀ : ℝ) / ρ) ((2 * (R : ℝ)) / (1 - ρ))) ≤ t₀

/-- Existence of admissible constants satisfying `IsAdmissibleHomoConstants` for every
$\delta \in (0, 1/2)$, $r \in \mathbb{N}$, and $\rho \in (0, 1)$. -/
theorem exists_admissibleHomoConstants {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (r : ℕ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (R W₀ : ℕ) (c_blk C_blk : ℝ) (m₀ t₀ : ℕ),
      IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀ := by
  obtain ⟨W₀, c_blk, C_blk, hW₀, hc_blk, hC_blk, hblock⟩ := exists_legendre_block_bounds hδ
  let R : ℕ := r + 2
  let m₀ : ℕ := max (2 * W₀ + 2) (4 * R)
  exact ⟨R, W₀, c_blk, C_blk, m₀,
    Nat.ceil (max ((m₀ : ℝ) / ρ) ((2 * (R : ℝ)) / (1 - ρ))),
    ⟨hδ, le_rfl, hW₀, hc_blk, hC_blk, hblock, hρ, le_rfl, le_rfl⟩⟩

/-- Admissible polynomial degree set
$\mathcal{M}_t = \{m \in \mathbb{N} : m_0 \le m \le \lfloor \rho t \rfloor\}$. -/
@[expose] def admissibleDegreesHomo (ρ : ℝ) (m₀ t : ℕ) : Finset ℕ :=
  Finset.Icc m₀ (Nat.floor (ρ * (t : ℝ)))

/-- Definitional unfolding of `admissibleDegreesHomo`. -/
lemma admissibleDegreesHomo_def (ρ : ℝ) (m₀ t : ℕ) :
    admissibleDegreesHomo ρ m₀ t = Finset.Icc m₀ (Nat.floor (ρ * (t : ℝ))) := rfl

/-- Membership characterization for `admissibleDegreesHomo`. -/
@[simp, grind =]
theorem mem_admissibleDegreesHomo_iff (ρ : ℝ) (m₀ t m : ℕ) :
    m ∈ admissibleDegreesHomo ρ m₀ t ↔ m₀ ≤ m ∧ m ≤ Nat.floor (ρ * (t : ℝ)) :=
  Finset.mem_Icc

/-- Every $m \in \mathcal{M}_t$ satisfies $m_0 \le m$. -/
theorem le_of_mem_admissibleDegreesHomo {ρ : ℝ} {m₀ t m : ℕ}
    (hm : m ∈ admissibleDegreesHomo ρ m₀ t) : m₀ ≤ m :=
  ((mem_admissibleDegreesHomo_iff ρ m₀ t m).mp hm).1

/-- Every $m \in \mathcal{M}_t$ satisfies $(m : \mathbb{R}) \le \rho t$ when $0 \le \rho$. -/
theorem cast_le_mul_of_mem_admissibleDegreesHomo {ρ : ℝ} (hρ : 0 ≤ ρ) {m₀ t m : ℕ}
    (hm : m ∈ admissibleDegreesHomo ρ m₀ t) : (m : ℝ) ≤ ρ * (t : ℝ) :=
  (Nat.cast_le.mpr ((mem_admissibleDegreesHomo_iff ρ m₀ t m).mp hm).2).trans
    (Nat.floor_le (mul_nonneg hρ (Nat.cast_nonneg t)))

/-- Under Assumption 1, every $m \in \mathcal{M}_t$ satisfies $m + 2R \le t$ when $t_0 \le t$. -/
theorem add_two_mul_le_of_mem_admissibleDegreesHomo {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ t m : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) (ht : t₀ ≤ t)
    (hm : m ∈ admissibleDegreesHomo ρ m₀ t) : m + 2 * R ≤ t := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h.hρ.2
  have hceil : max ((m₀ : ℝ) / ρ) ((2 * (R : ℝ)) / (1 - ρ)) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h.ht₀.trans ht)
  have h2R : 2 * (R : ℝ) ≤ (t : ℝ) * (1 - ρ) :=
    (div_le_iff₀ h1ρ).mp ((le_max_right _ _).trans hceil)
  have hm_le := cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm
  exact_mod_cast (show ((m + 2 * R : ℕ) : ℝ) ≤ (t : ℝ) by push_cast; linarith)

/-- Under Assumption 1, every $m \in \mathcal{M}_t$ satisfies $W_0 \le m - 2R$. -/
theorem le_sub_two_mul_of_mem_admissibleDegreesHomo {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ t m : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀)
    (hm : m ∈ admissibleDegreesHomo ρ m₀ t) : W₀ ≤ m - 2 * R := by
  have hm_ge := le_of_mem_admissibleDegreesHomo hm
  have hW := (le_max_left _ _).trans (h.hm₀.trans hm_ge)
  have hR := (le_max_right _ _).trans (h.hm₀.trans hm_ge)
  omega

/-- Under Assumption 1, $\mathcal{M}_t$ is nonempty whenever $t_0 \le t$. -/
theorem nonempty_admissibleDegreesHomo {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ t : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) (ht : t₀ ≤ t) :
    (admissibleDegreesHomo ρ m₀ t).Nonempty := by
  refine ⟨m₀, (mem_admissibleDegreesHomo_iff ρ m₀ t m₀).mpr ⟨le_rfl, ?_⟩⟩
  have hceil : max ((m₀ : ℝ) / ρ) ((2 * (R : ℝ)) / (1 - ρ)) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h.ht₀.trans ht)
  exact Nat.le_floor
    (((div_le_iff₀ h.hρ.1).mp ((le_max_left _ _).trans hceil)).trans_eq (mul_comm _ _))

/-- Every $m \in \mathcal{M}_t$ satisfies $1 \le m$ under Assumption 1. -/
theorem one_le_of_mem_admissibleDegreesHomo {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ t m : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀)
    (hm : m ∈ admissibleDegreesHomo ρ m₀ t) : 1 ≤ m := by
  have := h.hW₀; have := (le_max_left _ _).trans h.hm₀
  have := le_of_mem_admissibleDegreesHomo hm; omega

/-- Under Assumption 1, $1 \le t$ whenever $t_0 \le t$. -/
theorem one_le_of_ge_t₀ {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ t : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) (ht : t₀ ≤ t) : 1 ≤ t := by
  obtain ⟨m, hm⟩ := nonempty_admissibleDegreesHomo h ht
  exact (one_le_of_mem_admissibleDegreesHomo h hm).trans
    ((Nat.le_add_right m (2 * R)).trans (add_two_mul_le_of_mem_admissibleDegreesHomo h ht hm))

/-- Intermediate-$t$ active index block
$J_{\mathrm{int}} = J(2R, m - 2R) = \{2R + 1, \dots, m\}$. -/
@[expose] def intBlockHomo (R m : ℕ) : Finset ℕ := indexBlock (2 * R) (m - 2 * R)

/-- Definitional unfolding of `intBlockHomo`. -/
lemma intBlockHomo_def (R m : ℕ) : intBlockHomo R m = indexBlock (2 * R) (m - 2 * R) := rfl

/-- Membership characterization for `intBlockHomo` when $2R \le m$. -/
@[simp, grind =]
theorem mem_intBlockHomo_iff {R m k : ℕ} (hRm : 2 * R ≤ m) :
    k ∈ intBlockHomo R m ↔ 2 * R + 1 ≤ k ∧ k ≤ m := by
  rw [intBlockHomo_def, mem_indexBlock_iff]; omega

/-- Cardinality `(intBlockHomo R m).card = m - 2 * R`. -/
@[simp, grind =]
theorem card_intBlockHomo (R m : ℕ) : (intBlockHomo R m).card = m - 2 * R :=
  card_indexBlock (2 * R) (m - 2 * R)

/-- Small-$t$ unobservable index block
$J_{\mathrm{small}} = J(t + 2R, W_0) = \{t + 2R + 1, \dots, t + 2R + W_0\}$. -/
@[expose] def smallBlockHomo (t R W₀ : ℕ) : Finset ℕ := indexBlock (t + 2 * R) W₀

/-- Definitional unfolding of `smallBlockHomo`. -/
lemma smallBlockHomo_def (t R W₀ : ℕ) : smallBlockHomo t R W₀ = indexBlock (t + 2 * R) W₀ := rfl

/-- Membership characterization for `smallBlockHomo`. -/
@[simp, grind =]
theorem mem_smallBlockHomo_iff (t R W₀ k : ℕ) :
    k ∈ smallBlockHomo t R W₀ ↔ t + 2 * R + 1 ≤ k ∧ k ≤ t + 2 * R + W₀ :=
  mem_indexBlock_iff (t + 2 * R) W₀ k

/-- Cardinality `(smallBlockHomo t R W₀).card = W₀`. -/
@[simp, grind =]
theorem card_smallBlockHomo (t R W₀ : ℕ) : (smallBlockHomo t R W₀).card = W₀ :=
  card_indexBlock (t + 2 * R) W₀

end AdmissibleConstants

/-! ### Section 2: Localized Block Comparison and Variational Optimality (Lemma 3) -/

section LocalizedBlockComparison

/-- Localized inverse-eigenvalue sum
$K_{J_{\mathrm{int}}}(u, u) = \sum_{k \in J_{\mathrm{int}}} \lambda_{t,k}^{-1}\phi_k(u)^2$. -/
@[expose] def localizedBlockSum (t R m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ intBlockHomo R m,
    (bernsteinDurrmeyerEigenval t k)⁻¹ * (Polynomial.shiftedLegendreOrthonormal k u) ^ 2

/-- Definitional unfolding of `localizedBlockSum`. -/
lemma localizedBlockSum_def (t R m : ℕ) (u : ℝ) :
    localizedBlockSum t R m u =
      ∑ k ∈ intBlockHomo R m,
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := rfl

/-- Nonnegativity of `localizedBlockSum t R m u`. -/
theorem localizedBlockSum_nonneg (t R m : ℕ) (u : ℝ) : 0 ≤ localizedBlockSum t R m u :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)) (sq_nonneg _)

/-- Upper bound `localizedBlockSum t R m u ≤ invEigenSum t m u` when $2R \le m$. -/
theorem localizedBlockSum_le_invEigenSum {t R m : ℕ} (hRm : 2 * R ≤ m) (u : ℝ) :
    localizedBlockSum t R m u ≤ invEigenSum t m u := by
  rw [localizedBlockSum_def, invEigenSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_intBlockHomo_iff hRm).mp hk).2)) fun k _ _ ↦ ?_
  exact mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)) (sq_nonneg _)

/-- Lower bound $c_{\mathrm{blk}} (m - 2R) \le K_{J_{\mathrm{int}}}(u, u)$ under Assumption 1. -/
theorem localizedBlockSum_ge_block {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ t m : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) (ht : t₀ ≤ t)
    (hm : m ∈ admissibleDegreesHomo ρ m₀ t) {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ)) :
    c_blk * ((m - 2 * R : ℕ) : ℝ) ≤ localizedBlockSum t R m u := by
  have hRm : 2 * R ≤ m := by
    have := (le_max_right _ _).trans (h.hm₀.trans (le_of_mem_admissibleDegreesHomo hm)); omega
  have hmt : m ≤ t := (Nat.le_add_right m (2 * R)).trans
    (add_two_mul_le_of_mem_admissibleDegreesHomo h ht hm)
  calc c_blk * ((m - 2 * R : ℕ) : ℝ)
      ≤ ∑ k ∈ intBlockHomo R m, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
        (h.hblock u hu (2 * R) (m - 2 * R)
          (le_sub_two_mul_of_mem_admissibleDegreesHomo h hm)).1
    _ ≤ localizedBlockSum t R m u := by
        rw [localizedBlockSum_def]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkt : k ≤ t := ((mem_intBlockHomo_iff hRm).mp hk).2.trans hmt
        exact le_mul_of_one_le_left (sq_nonneg _)
          ((one_le_inv₀ (bernsteinDurrmeyerEigenval_pos hkt)).mpr
            (bernsteinDurrmeyerEigenval_le_one t k))

/-- Strict positivity `0 < localizedBlockSum t R m u` under Assumption 1. -/
theorem localizedBlockSum_pos {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ t m : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) (ht : t₀ ≤ t)
    (hm : m ∈ admissibleDegreesHomo ρ m₀ t) {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ)) :
    0 < localizedBlockSum t R m u := by
  have hpos : 0 < c_blk * (W₀ : ℝ) :=
    mul_pos h.hc_blk (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one h.hW₀))
  have hle : c_blk * (W₀ : ℝ) ≤ c_blk * ((m - 2 * R : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_sub_two_mul_of_mem_admissibleDegreesHomo h hm)) h.hc_blk.le
  exact lt_of_lt_of_le (lt_of_lt_of_le hpos hle) (localizedBlockSum_ge_block h ht hm hu)

/-- **Lemma 3 (`\label{lem:localized_block_comparison}`, comparability part)**: under Assumption 1,
there exists $c_1 > 0$ such that $c_1 S_m(u) \le K_{J_{\mathrm{int}}}(u, u) \le S_m(u)$ uniformly
over $t \ge t_0$, $m \in \mathcal{M}_t$, and $u \in [\delta, 1 - \delta]$. -/
theorem localized_block_comparison {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) :
    ∃ c₁ > 0, ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      ∀ u ∈ Set.Icc δ (1 - δ),
        c₁ * invEigenSum t m u ≤ localizedBlockSum t R m u ∧
        localizedBlockSum t R m u ≤ invEigenSum t m u := by
  obtain ⟨C_φ, _, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound h.hδ
  let C_head : ℝ := ∑ k ∈ Finset.range (2 * R + 1),
    (bernsteinDurrmeyerEigenval t₀ k)⁻¹ * C_φ ^ 2
  have hC_head_nn : 0 ≤ C_head := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t₀ k)) (sq_nonneg _)
  have hW₀_pos : 0 < c_blk * (W₀ : ℝ) :=
    mul_pos h.hc_blk (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one h.hW₀))
  let c₁ : ℝ := (1 + C_head / (c_blk * (W₀ : ℝ)))⁻¹
  refine ⟨c₁, inv_pos.mpr (by positivity), fun t ht m hm u hu ↦ ?_⟩
  have hRm : 2 * R ≤ m := by
    have := (le_max_right _ _).trans (h.hm₀.trans (le_of_mem_admissibleDegreesHomo hm)); omega
  have h2R_t₀ : 2 * R ≤ t₀ := by
    obtain ⟨m', hm'⟩ := nonempty_admissibleDegreesHomo h le_rfl
    have := (le_max_right _ _).trans (h.hm₀.trans (le_of_mem_admissibleDegreesHomo hm'))
    have := (Nat.le_add_right m' (2 * R)).trans
      (add_two_mul_le_of_mem_admissibleDegreesHomo h le_rfl hm')
    omega
  have hsplit :
      invEigenSum t m u =
        (∑ k ∈ Finset.range (2 * R + 1),
          (bernsteinDurrmeyerEigenval t k)⁻¹ *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) +
          localizedBlockSum t R m u := by
    rw [invEigenSum_def, localizedBlockSum_def, intBlockHomo_def, indexBlock_def,
      ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      show 2 * R + (m - 2 * R) + 1 = m + 1 by omega,
      Finset.sum_range_add_sum_Ico _ (by omega : 2 * R + 1 ≤ m + 1)]
  have hhead_le :
      (∑ k ∈ Finset.range (2 * R + 1),
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) ≤ C_head := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hpos₀ := bernsteinDurrmeyerEigenval_pos
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans h2R_t₀)
    have hphi_sq : (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤ C_φ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC_φ k u hu) 2
    exact mul_le_mul (inv_anti₀ hpos₀ (bernsteinDurrmeyerEigenval_mono_left ht k))
      hphi_sq (sq_nonneg _) (inv_nonneg.mpr hpos₀.le)
  have hK_ge : c_blk * (W₀ : ℝ) ≤ localizedBlockSum t R m u :=
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_sub_two_mul_of_mem_admissibleDegreesHomo h hm)) h.hc_blk.le).trans
      (localizedBlockSum_ge_block h ht hm hu)
  have hhead_le_K : C_head ≤ (C_head / (c_blk * (W₀ : ℝ))) * localizedBlockSum t R m u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hW₀_pos]; exact mul_le_mul_of_nonneg_left hK_ge hC_head_nn
  refine ⟨?_, localizedBlockSum_le_invEigenSum hRm u⟩
  dsimp only [c₁]; rw [inv_mul_le_iff₀ (by positivity)]; linarith

private lemma sum_mul_self_div_sq {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hpos : 0 < ∑ k ∈ s, w k * (f k) ^ 2) :
    (∑ k ∈ s, w k * f k * f k) / (∑ k ∈ s, w k * (f k) ^ 2) = 1 := by
  rw [show (∑ k ∈ s, w k * f k * f k) = ∑ k ∈ s, w k * (f k) ^ 2 from
    Finset.sum_congr rfl fun k _ ↦ by ring, div_self hpos.ne']

private lemma integral_mul_bernsteinDurrmeyerOp_legendreSum_subset (t : ℕ) {m : ℕ} {J : Finset ℕ}
    (hsub : ∀ k ∈ J, k ∈ Finset.range (m + 1)) (a : ℕ → ℝ) :
    (∫ q in (0 : ℝ)..1,
      (∑ k ∈ J, a k * Polynomial.shiftedLegendreOrthonormal k q) *
        bernsteinDurrmeyerOp t
          (fun x ↦ ∑ k ∈ J, a k * Polynomial.shiftedLegendreOrthonormal k x) q) =
      ∑ k ∈ J, bernsteinDurrmeyerEigenval t k * (a k) ^ 2 := by
  let aExt : ℕ → ℝ := fun k ↦ if k ∈ J then a k else 0
  have hfn_pt :
      ∀ q, (∑ k ∈ J, a k * Polynomial.shiftedLegendreOrthonormal k q) =
        ∑ k ∈ Finset.range (m + 1),
          aExt k * Polynomial.shiftedLegendreOrthonormal k q := by
    intro q; rw [← Finset.sum_subset hsub (fun k _ hk ↦ by simp [aExt, hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [aExt, hk]
  simp_rw [hfn_pt]
  refine (integral_mul_bernsteinDurrmeyerOp_legendreSum t m aExt).trans ?_
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ by simp [aExt, hk])]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [aExt, hk]

/-- **Lemma 3 (`\label{lem:localized_block_comparison}`, variational optimality part)**:
over $\mathrm{span}\{\phi_{2R+1}, \dots, \phi_m\}$ with $g(u) = 1$, the quadratic form
$\langle g, \mathtt{BD}_t g \rangle_{L^2([0, 1])}$ is minimized at value
$(K_{J_{\mathrm{int}}}(u, u))^{-1}$ by the normalized localized kernel. -/
theorem min_quadraticForm_localized_block {t R m : ℕ} (hRm : 2 * R ≤ m) (hmt : m ≤ t)
    {u : ℝ} (hu_pos : 0 < localizedBlockSum t R m u) :
    let gStar : ℝ → ℝ := fun q ↦
      (∑ k ∈ intBlockHomo R m,
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          Polynomial.shiftedLegendreOrthonormal k u *
          Polynomial.shiftedLegendreOrthonormal k q) / localizedBlockSum t R m u
    (gStar u = 1 ∧
      (∫ q in (0 : ℝ)..1, gStar q * bernsteinDurrmeyerOp t gStar q) =
        (localizedBlockSum t R m u)⁻¹) ∧
    ∀ (a : ℕ → ℝ) (g : ℝ → ℝ),
      (∀ q, g q = ∑ k ∈ intBlockHomo R m, a k * Polynomial.shiftedLegendreOrthonormal k q) →
      g u = 1 →
      (localizedBlockSum t R m u)⁻¹ ≤
        ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t g q := by
  dsimp only
  have hsub : ∀ k ∈ intBlockHomo R m, k ∈ Finset.range (m + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_intBlockHomo_iff hRm).mp hk).2)
  refine ⟨⟨sum_mul_self_div_sq _ _ _ hu_pos, ?_⟩, fun a g hg hgu ↦ ?_⟩
  · let aStar : ℕ → ℝ := fun k ↦ (bernsteinDurrmeyerEigenval t k)⁻¹ *
      Polynomial.shiftedLegendreOrthonormal k u / localizedBlockSum t R m u
    have hgStar :
        ∀ q, (∑ k ∈ intBlockHomo R m,
          (bernsteinDurrmeyerEigenval t k)⁻¹ *
            Polynomial.shiftedLegendreOrthonormal k u *
            Polynomial.shiftedLegendreOrthonormal k q) / localizedBlockSum t R m u =
          ∑ k ∈ intBlockHomo R m,
            aStar k * Polynomial.shiftedLegendreOrthonormal k q := by
      intro q; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [aStar]; ring
    simp_rw [hgStar]
    refine (integral_mul_bernsteinDurrmeyerOp_legendreSum_subset t hsub aStar).trans ?_
    have hsum : (∑ k ∈ intBlockHomo R m,
        bernsteinDurrmeyerEigenval t k * (aStar k) ^ 2) =
        localizedBlockSum t R m u / (localizedBlockSum t R m u) ^ 2 := by
      rw [localizedBlockSum_def, Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlam_ne := (bernsteinDurrmeyerEigenval_pos
        (((mem_intBlockHomo_iff hRm).mp hk).2.trans hmt)).ne'
      dsimp only [aStar]
      rw [← localizedBlockSum_def, div_pow, mul_pow, inv_pow,
        sq (bernsteinDurrmeyerEigenval t k), mul_inv,
        ← mul_div_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
    rw [hsum, sq, div_self_mul_self']
  · rw [funext hg]; dsimp only
    refine le_trans ?_
      (le_of_eq (integral_mul_bernsteinDurrmeyerOp_legendreSum_subset t hsub a).symm)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (intBlockHomo R m)
      (fun k ↦ Real.sqrt (bernsteinDurrmeyerEigenval t k) * a k)
      (fun k ↦ (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
        Polynomial.shiftedLegendreOrthonormal k u)
    have hprod : ∀ k ∈ intBlockHomo R m,
        (Real.sqrt (bernsteinDurrmeyerEigenval t k) * a k) *
          ((Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
            Polynomial.shiftedLegendreOrthonormal k u) =
          a k * Polynomial.shiftedLegendreOrthonormal k u := fun k hk ↦ by
      have hsqrt_ne := (Real.sqrt_pos.mpr (bernsteinDurrmeyerEigenval_pos
        (((mem_intBlockHomo_iff hRm).mp hk).2.trans hmt))).ne'
      field_simp [hsqrt_ne]
    have hsq1 : ∀ k ∈ intBlockHomo R m,
        (Real.sqrt (bernsteinDurrmeyerEigenval t k) * a k) ^ 2 =
          bernsteinDurrmeyerEigenval t k * (a k) ^ 2 := fun k _ ↦ by
      rw [mul_pow, Real.sq_sqrt (bernsteinDurrmeyerEigenval_nonneg t k)]
    have hsq2 : ∀ k ∈ intBlockHomo R m,
        ((Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
          Polynomial.shiftedLegendreOrthonormal k u) ^ 2 =
          (bernsteinDurrmeyerEigenval t k)⁻¹ *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := fun k _ ↦ by
      rw [mul_pow, inv_pow, Real.sq_sqrt (bernsteinDurrmeyerEigenval_nonneg t k)]
    rw [Finset.sum_congr rfl hprod, ← hg u, hgu, one_pow,
      Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2, ← localizedBlockSum_def] at hcs
    have hquad_pos :
        0 < ∑ k ∈ intBlockHomo R m, bernsteinDurrmeyerEigenval t k * a k ^ 2 := by
      refine lt_of_not_ge fun hle ↦ ?_
      have hmul_le :
          (∑ x ∈ intBlockHomo R m, bernsteinDurrmeyerEigenval t x * a x ^ 2) *
            localizedBlockSum t R m u ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hu_pos.le
      linarith
    exact (inv_le_iff_one_le_mul₀ hu_pos).mpr hcs

end LocalizedBlockComparison

/-! ### Section 3: Tapered Intermediate Perturbation and Operator Bound (Lemma 4) -/

section OperatorBoundHomo

/-- Tapered intermediate-$t$ perturbation `\eqref{eq:pert_stat}`:
$g_{J_{\mathrm{int}}}(q) = w_R(q) K_{J_{\mathrm{int}}}(u, q) / K_{J_{\mathrm{int}}}(u, u)$. -/
@[expose] def perturbationHomoInt (t R m : ℕ) (u q : ℝ) : ℝ :=
  taperPoly R u q *
    (∑ k ∈ intBlockHomo R m,
      (bernsteinDurrmeyerEigenval t k)⁻¹ *
        Polynomial.shiftedLegendreOrthonormal k u *
        Polynomial.shiftedLegendreOrthonormal k q) /
    localizedBlockSum t R m u

/-- Definitional unfolding of `perturbationHomoInt`. -/
lemma perturbationHomoInt_def (t R m : ℕ) (u q : ℝ) :
    perturbationHomoInt t R m u q =
      taperPoly R u q *
        (∑ k ∈ intBlockHomo R m,
          (bernsteinDurrmeyerEigenval t k)⁻¹ *
            Polynomial.shiftedLegendreOrthonormal k u *
            Polynomial.shiftedLegendreOrthonormal k q) /
        localizedBlockSum t R m u := rfl

/-- Normalization `perturbationHomoInt t R m u u = 1` when $u \in (0, 1)$ and
$K_{J_{\mathrm{int}}}(u, u) > 0$. -/
theorem perturbationHomoInt_self {t R m : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hu_pos : 0 < localizedBlockSum t R m u) :
    perturbationHomoInt t R m u u = 1 := by
  rw [perturbationHomoInt_def, taperPoly_self hu0 hu1 R, one_mul, localizedBlockSum_def]
  exact sum_mul_self_div_sq _ _ _ hu_pos

private lemma integral_taperPoly_weighted_legendreSum_eq_zero {J : Finset ℕ} {R : ℕ}
    (hJ : ∀ k ∈ J, 2 * R < k) (c : ℕ → ℝ) (u : ℝ) :
    ∫ q in (0 : ℝ)..1,
      taperPoly R u q * (∑ k ∈ J, c k * Polynomial.shiftedLegendreOrthonormal k q) = 0 := by
  have hrew :
      (fun q ↦ taperPoly R u q * ∑ k ∈ J, c k * Polynomial.shiftedLegendreOrthonormal k q) =
        fun q ↦ ∑ k ∈ J, c k * (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) := by
    ext q; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, intervalIntegral.integral_finsetSum
    (f := fun k q ↦ c k * (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q))
    fun k _ ↦ (continuous_const.mul ((continuous_taperPoly R u).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero (hJ k hk) u, mul_zero]

/-- Zero mean $\int_0^1 g_{J_{\mathrm{int}}}(q)\,dq = 0$ when $2R \le m$. -/
theorem integral_perturbationHomoInt {t R m : ℕ} (hRm : 2 * R ≤ m) (u : ℝ) :
    ∫ q in (0 : ℝ)..1, perturbationHomoInt t R m u q = 0 := by
  have hrew : perturbationHomoInt t R m u =
      fun q ↦ (localizedBlockSum t R m u)⁻¹ *
        (taperPoly R u q * ∑ k ∈ intBlockHomo R m,
          ((bernsteinDurrmeyerEigenval t k)⁻¹ *
            Polynomial.shiftedLegendreOrthonormal k u) *
            Polynomial.shiftedLegendreOrthonormal k q) := by
    ext q; rw [perturbationHomoInt_def, div_eq_inv_mul]
  rw [hrew, intervalIntegral.integral_const_mul,
    integral_taperPoly_weighted_legendreSum_eq_zero
      (fun k hk ↦ Nat.lt_of_succ_le ((mem_intBlockHomo_iff hRm).mp hk).1), mul_zero]

private noncomputable def taperedLegendrePoly (R k : ℕ) (u : ℝ) : ℝ[X] :=
  C ((u * (1 - u))⁻¹ ^ R * Real.sqrt (2 * (k : ℝ) + 1)) *
    ((X * (1 - X)) ^ R * (Polynomial.legendre k).comp (2 * X - 1))

private lemma eval_taperedLegendrePoly (R k : ℕ) (u q : ℝ) :
    (taperedLegendrePoly R k u).eval q =
      taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q := by
  simp only [taperedLegendrePoly, taperPoly_def, Polynomial.shiftedLegendreOrthonormal_apply,
    eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, eval_comp, eval_ofNat]
  rw [div_eq_mul_inv]
  calc (u * (1 - u))⁻¹ ^ R * Real.sqrt (2 * (k : ℝ) + 1) *
          ((q * (1 - q)) ^ R * (Polynomial.legendre k).eval (2 * q - 1))
      = ((q * (1 - q)) * (u * (1 - u))⁻¹) ^ R *
          (Real.sqrt (2 * (k : ℝ) + 1) * (Polynomial.legendre k).eval (2 * q - 1)) := by
        rw [show ((q * (1 - q)) * (u * (1 - u))⁻¹) ^ R =
          (q * (1 - q)) ^ R * (u * (1 - u))⁻¹ ^ R by rw [mul_pow]]; ring

private lemma degree_taperedLegendrePoly_le (R k : ℕ) (u : ℝ) :
    (taperedLegendrePoly R k u).degree ≤ ((2 * R + k : ℕ) : WithBot ℕ) := by
  rw [taperedLegendrePoly]
  refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_mul_le _ _)).trans ?_)
  rw [zero_add]
  have hquad : (X * (1 - X) : ℝ[X]).degree ≤ (2 : WithBot ℕ) :=
    (degree_mul_le _ _).trans
      ((add_le_add degree_X_le ((degree_sub_le (1 : ℝ[X]) X).trans
        (max_le (degree_one_le.trans (by norm_num)) degree_X_le))).trans (by norm_num))
  have hpow : ((X * (1 - X) : ℝ[X]) ^ R).degree ≤ ((2 * R : ℕ) : WithBot ℕ) :=
    (degree_pow_le _ R).trans ((nsmul_le_nsmul_right hquad R).trans_eq (by
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm]))
  have hlin : (2 * X - 1 : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le (p := 2) (q := X)).trans
      (by simp)) (by simp))
  have hcomp : ((Polynomial.legendre k).comp (2 * X - 1)).degree ≤ (k : WithBot ℕ) :=
    Polynomial.degree_le_of_natDegree_le ((natDegree_comp_le).trans
      ((Nat.mul_le_mul (Polynomial.natDegree_legendre k).le hlin).trans_eq (mul_one k)))
  exact (add_le_add hpow hcomp).trans_eq (by norm_cast)

private lemma taperPoly_mul_shiftedLegendreOrthonormal_eq_sum {t R k : ℕ}
    (hk : k + 2 * R ≤ t) (u q : ℝ) :
    taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q =
      ∑ ℓ ∈ Finset.range (t + 1),
        (∫ x in (0 : ℝ)..1,
          (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
            Polynomial.shiftedLegendreOrthonormal ℓ x) *
          Polynomial.shiftedLegendreOrthonormal ℓ q := by
  have hlt : ((2 * R + k : ℕ) : WithBot ℕ) < ((t + 1 : ℕ) : WithBot ℕ) :=
    Nat.cast_lt.mpr (by omega)
  have hproj := Polynomial.legendreProj_eval_eq_of_degree_lt
    ((degree_taperedLegendrePoly_le R k u).trans_lt hlt) q
  simp_rw [eval_taperedLegendrePoly] at hproj
  rw [← hproj, Polynomial.legendreProj_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Polynomial.legendreCoeff_def]

private lemma integral_taperPoly_mul_legendre_mul_eq_zero_of_abs_gt {R k ℓ : ℕ}
    (habs : k + 2 * R < ℓ ∨ ℓ + 2 * R < k) (u : ℝ) :
    ∫ x in (0 : ℝ)..1,
      (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
        Polynomial.shiftedLegendreOrthonormal ℓ x = 0 := by
  suffices hgt : ∀ a b : ℕ, a + 2 * R < b →
      ∫ x in (0 : ℝ)..1, (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal a x) *
        Polynomial.shiftedLegendreOrthonormal b x = 0 by
    rcases habs with h1 | h2
    · exact hgt k ℓ h1
    · have hswap :
          (fun x ↦ (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
            Polynomial.shiftedLegendreOrthonormal ℓ x) =
          fun x ↦ (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal ℓ x) *
            Polynomial.shiftedLegendreOrthonormal k x := by ext x; ring
      rw [hswap]; exact hgt ℓ k h2
  intro a b hgt
  have hlt : ((2 * R + a : ℕ) : WithBot ℕ) < (b : WithBot ℕ) :=
    Nat.cast_lt.mpr (by omega)
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal
    ((degree_taperedLegendrePoly_le R a u).trans_lt hlt)
  have hfn :
      (fun x ↦ (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal a x) *
        Polynomial.shiftedLegendreOrthonormal b x) =
      fun x ↦ ∑ j ∈ Finset.range b,
        c j * (Polynomial.shiftedLegendreOrthonormal j x *
          Polynomial.shiftedLegendreOrthonormal b x) := by
    ext x; rw [← eval_taperedLegendrePoly, hc x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn, intervalIntegral.integral_finsetSum
    (f := fun j x ↦ c j * (Polynomial.shiftedLegendreOrthonormal j x *
      Polynomial.shiftedLegendreOrthonormal b x))
    fun j _ ↦ (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal j).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal b))).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hj).ne), mul_zero]

private lemma inv_bernsteinDurrmeyerEigenval_le_exp_mul {t k m : ℕ} {ρ B : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 1 ≤ t) (hmt : m ≤ t) (hkm : k ≤ m)
    (hm_ρt : (m : ℝ) ≤ ρ * (t : ℝ)) (hmk_B : ((m - k : ℕ) : ℝ) ≤ B) :
    (bernsteinDurrmeyerEigenval t m)⁻¹ ≤
      Real.exp (2 * ρ * B / (1 - ρ)) * (bernsteinDurrmeyerEigenval t k)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  let d : ℕ := m - k
  have hratio := (inv_bernsteinDurrmeyerEigenval_ratio_bounds
    hρ0 hρ1 (Nat.sub_le m k) hm_ρt).1
  rw [show m - d = k by omega,
    le_div_iff₀ (inv_pos.mpr (bernsteinDurrmeyerEigenval_pos hmt))] at hratio
  have harg : (2 / (1 - ρ)) * ((d : ℝ) * (m : ℝ) / (t : ℝ)) ≤ 2 * ρ * B / (1 - ρ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1ρ]
    have hdm : (d : ℝ) * (m : ℝ) ≤ B * (ρ * (t : ℝ)) :=
      mul_le_mul hmk_B hm_ρt (Nat.cast_nonneg m) ((Nat.cast_nonneg d).trans hmk_B)
    have hdiv_t : (d : ℝ) * (m : ℝ) / (t : ℝ) ≤ B * ρ := by rw [div_le_iff₀ ht_pos]; linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hratio
    (Real.exp_pos ((2 / (1 - ρ)) * ((d : ℝ) * (m : ℝ) / (t : ℝ)))).le
  rw [← mul_assoc, ← Real.exp_add, show (2 / (1 - ρ)) * ((d : ℝ) * (m : ℝ) / (t : ℝ)) +
    -(2 / (1 - ρ)) * ((d : ℝ) * (m : ℝ) / (t : ℝ)) = 0 by ring, Real.exp_zero, one_mul] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg)
    (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)))

/-- **Lemma 4**: under Assumption 1, there exists $C > 0$ such
that $\langle g_{J_{\mathrm{int}}}, \mathtt{BD}_t g_{J_{\mathrm{int}}} \rangle_{L^2([0, 1])}
\le C (S_m(u))^{-1}$ uniformly over $t \ge t_0$, $m \in \mathcal{M}_t$, and
$u \in [\delta, 1 - \delta]$. -/
theorem operator_bound_homo {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) :
    ∃ C > 0, ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      ∀ u ∈ Set.Icc δ (1 - δ),
        (∫ q in (0 : ℝ)..1,
          perturbationHomoInt t R m u q *
            bernsteinDurrmeyerOp t (perturbationHomoInt t R m u) q) ≤
          C * (invEigenSum t m u)⁻¹ := by
  obtain ⟨c₁, hc₁_pos, hcomp⟩ := localized_block_comparison h
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h.hρ.2
  have hδ0 : 0 < δ := h.hδ.1
  have hδ1 : 0 < 1 - δ := by linarith [h.hδ.2]
  let M_w : ℝ := (4 * δ * (1 - δ))⁻¹ ^ R
  have hM_w_pos : 0 < M_w := pow_pos (inv_pos.mpr (by positivity)) R
  let C_eig : ℝ := Real.exp (2 * ρ * (2 * (R : ℝ)) / (1 - ρ))
  have hC_eig_pos : 0 < C_eig := Real.exp_pos _
  let C : ℝ := ((4 * (R : ℝ) + 1) * C_eig * M_w ^ 2) / c₁
  refine ⟨C, by positivity, fun t ht m hm u hu ↦ ?_⟩
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  have hRm : 2 * R ≤ m := by
    have := (le_max_right _ _).trans (h.hm₀.trans (le_of_mem_admissibleDegreesHomo hm)); omega
  have hm2R_t : m + 2 * R ≤ t := add_two_mul_le_of_mem_admissibleDegreesHomo h ht hm
  have hm_le_ρt : (m : ℝ) ≤ ρ * (t : ℝ) :=
    cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm
  have hK_pos : 0 < localizedBlockSum t R m u := localizedBlockSum_pos h ht hm hu
  let w_k : ℕ → ℝ := fun k ↦
    (bernsteinDurrmeyerEigenval t k)⁻¹ * Polynomial.shiftedLegendreOrthonormal k u
  let K_fun : ℝ → ℝ := fun q ↦
    taperPoly R u q * ∑ k ∈ intBlockHomo R m, w_k k * Polynomial.shiftedLegendreOrthonormal k q
  have hquad_scale :
      (∫ q in (0 : ℝ)..1,
        perturbationHomoInt t R m u q *
          bernsteinDurrmeyerOp t (perturbationHomoInt t R m u) q) =
        (localizedBlockSum t R m u)⁻¹ ^ 2 *
          ∫ q in (0 : ℝ)..1, K_fun q * bernsteinDurrmeyerOp t K_fun q := by
    have hsmul : perturbationHomoInt t R m u = (localizedBlockSum t R m u)⁻¹ • K_fun := by
      ext q; rw [perturbationHomoInt_def, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hsmul, show (fun q ↦ ((localizedBlockSum t R m u)⁻¹ • K_fun) q *
        bernsteinDurrmeyerOp t ((localizedBlockSum t R m u)⁻¹ • K_fun) q) =
      fun q ↦ (localizedBlockSum t R m u)⁻¹ ^ 2 *
        (K_fun q * bernsteinDurrmeyerOp t K_fun q) by
      ext q; rw [Pi.smul_apply, smul_eq_mul, bernsteinDurrmeyerOp_smul]; ring,
      intervalIntegral.integral_const_mul]
  let β : ℕ → ℕ → ℝ := fun ℓ k ↦
    ∫ x in (0 : ℝ)..1,
      (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) *
        Polynomial.shiftedLegendreOrthonormal ℓ x
  let c_coeff : ℕ → ℝ := fun ℓ ↦ ∑ k ∈ intBlockHomo R m, w_k k * β ℓ k
  have hK_exp :
      K_fun = fun q ↦ ∑ ℓ ∈ Finset.range (t + 1),
        c_coeff ℓ * Polynomial.shiftedLegendreOrthonormal ℓ q := by
    ext q; dsimp only [K_fun, c_coeff, β]; rw [Finset.mul_sum]
    have hterm : ∀ k ∈ intBlockHomo R m,
        taperPoly R u q * (w_k k * Polynomial.shiftedLegendreOrthonormal k q) =
        ∑ ℓ ∈ Finset.range (t + 1),
          (w_k k * β ℓ k) * Polynomial.shiftedLegendreOrthonormal ℓ q := fun k hk ↦ by
      have hk2R_t : k + 2 * R ≤ t :=
        (Nat.add_le_add_right ((mem_intBlockHomo_iff hRm).mp hk).2 (2 * R)).trans hm2R_t
      rw [mul_left_comm, taperPoly_mul_shiftedLegendreOrthonormal_eq_sum hk2R_t u q,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp only [β]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Finset.sum_mul]
  let band : ℕ → Finset ℕ := fun ℓ ↦
    (intBlockHomo R m).filter (fun k ↦ k ≤ ℓ + 2 * R ∧ ℓ ≤ k + 2 * R)
  have hc_sq : ∀ ℓ ∈ Finset.range (t + 1),
      (c_coeff ℓ) ^ 2 ≤ (4 * (R : ℝ) + 1) * ∑ k ∈ band ℓ, (w_k k) ^ 2 * (β ℓ k) ^ 2 := fun ℓ _ ↦ by
    have hc_band : c_coeff ℓ = ∑ k ∈ band ℓ, w_k k * β ℓ k := by
      dsimp only [c_coeff, band]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk_not ↦ ?_
      simp only [Finset.mem_filter, not_and] at hk_not
      have hnot := hk_not hk
      dsimp only [β]
      rw [integral_taperPoly_mul_legendre_mul_eq_zero_of_abs_gt (by omega) u, mul_zero]
    have hcard_le : ((band ℓ).card : ℝ) ≤ 4 * (R : ℝ) + 1 := by
      have hsub : band ℓ ⊆ Finset.Icc (ℓ - 2 * R) (ℓ + 2 * R) := fun k hk ↦
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega,
          (Finset.mem_filter.mp hk).2.1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (band ℓ) (fun _ ↦ (1 : ℝ)) (fun k ↦ w_k k * β ℓ k)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    rw [hc_band]
    exact hcs.trans (mul_le_mul hcard_le (Finset.sum_le_sum fun k _ ↦ by rw [mul_pow])
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have heig_bd : ∀ ℓ ∈ Finset.range (t + 1), ∀ k ∈ band ℓ,
      bernsteinDurrmeyerEigenval t ℓ ≤
        C_eig * bernsteinDurrmeyerEigenval t k := by
    intro ℓ hℓ k hk
    have hℓt : ℓ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    rcases (Finset.mem_filter.mp hk).2 with ⟨hk_b1, _⟩
    have hkm : k ≤ m := ((mem_intBlockHomo_iff hRm).mp (Finset.mem_filter.mp hk).1).2
    have hkt : k ≤ t := hkm.trans (hm2R_t.trans' (Nat.le_add_right m (2 * R)))
    by_cases hkl : k ≤ ℓ
    · have hρ_nn : 0 ≤ ρ := h.hρ.1.le
      exact (bernsteinDurrmeyerEigenval_antitone t hkl).trans
        (le_mul_of_one_le_left (bernsteinDurrmeyerEigenval_nonneg t k)
          (Real.one_le_exp (by positivity)))
    · have hlk : ℓ < k := Nat.lt_of_not_ge hkl
      have hinv := inv_bernsteinDurrmeyerEigenval_le_exp_mul h.hρ.1 h.hρ.2 ht1 hkt hlk.le
        ((Nat.cast_le.mpr hkm).trans hm_le_ρt)
        ((Nat.cast_le (α := ℝ)).mpr (show k - ℓ ≤ 2 * R by omega))
      have hpos_ℓ := bernsteinDurrmeyerEigenval_pos hℓt
      have hpos_k := bernsteinDurrmeyerEigenval_pos hkt
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hinv hpos_ℓ.le) hpos_k.le
      rw [mul_inv_cancel_left₀ hpos_k.ne', mul_assoc (Real.exp _),
        inv_mul_cancel₀ hpos_ℓ.ne', mul_one, mul_comm] at hmul
      dsimp only [C_eig]; push_cast at hmul; exact hmul
  have hβ_sum : ∀ k ∈ intBlockHomo R m, ∑ ℓ ∈ Finset.range (t + 1), (β ℓ k) ^ 2 ≤ M_w ^ 2 := by
    intro k _
    let f_k : ℝ → ℝ := fun x ↦ taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x
    have hf_cont : Continuous f_k :=
      (continuous_taperPoly R u).mul (Polynomial.continuous_shiftedLegendreOrthonormal k)
    have hbessel := Polynomial.sum_legendreCoeff_sq_le_integral_sq
      (hf_cont.intervalIntegrable 0 1) ((hf_cont.pow 2).intervalIntegrable 0 1) (t + 1)
    have hint_le : (∫ x in (0 : ℝ)..1, (f_k x) ^ 2) ≤
        ∫ x in (0 : ℝ)..1, M_w ^ 2 * (Polynomial.shiftedLegendreOrthonormal k x) ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one ((hf_cont.pow 2).intervalIntegrable 0 1)
        ((continuous_const.mul
          ((Polynomial.continuous_shiftedLegendreOrthonormal k).pow 2)).intervalIntegrable 0 1)
        fun x hx ↦ ?_
      have hw_nn := taperPoly_nonneg ⟨(lt_of_lt_of_le hδ0 hu.1).le, by linarith [hu.2]⟩ hx R
      have hw_le : taperPoly R u x ≤ M_w := by
        simpa only [M_w] using taperPoly_le_of_mem_Icc h.hδ hu hx R
      dsimp only [f_k]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw_nn hw_le 2) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul,
      show (fun x ↦ (Polynomial.shiftedLegendreOrthonormal k x) ^ 2) =
        fun x ↦ Polynomial.shiftedLegendreOrthonormal k x *
          Polynomial.shiftedLegendreOrthonormal k x by ext x; ring,
      Polynomial.integral_shiftedLegendreOrthonormal_mul] at hint_le
    simp only [↓reduceIte, mul_one] at hint_le
    exact hbessel.trans hint_le
  have hterm_nn : ∀ k, 0 ≤ (bernsteinDurrmeyerEigenval t k)⁻¹ *
      (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := fun k ↦
    mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)) (sq_nonneg _)
  have h4R_pos : 0 < (4 * (R : ℝ) + 1) * C_eig := by positivity
  have hK_ub :
      (∫ q in (0 : ℝ)..1, K_fun q * bernsteinDurrmeyerOp t K_fun q) ≤
        (4 * (R : ℝ) + 1) * C_eig * M_w ^ 2 * localizedBlockSum t R m u := by
    rw [hK_exp, integral_mul_bernsteinDurrmeyerOp_legendreSum]
    calc (∑ ℓ ∈ Finset.range (t + 1),
            bernsteinDurrmeyerEigenval t ℓ * (c_coeff ℓ) ^ 2)
        ≤ ∑ ℓ ∈ Finset.range (t + 1), (4 * (R : ℝ) + 1) * C_eig * ∑ k ∈ band ℓ,
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 * (β ℓ k) ^ 2 := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ (mul_le_mul_of_nonneg_left (hc_sq ℓ hℓ)
            (bernsteinDurrmeyerEigenval_nonneg t ℓ)).trans ?_
          rw [mul_left_comm, ← mul_assoc ((4 * (R : ℝ) + 1)), Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkt : k ≤ t := ((mem_intBlockHomo_iff hRm).mp (Finset.mem_filter.mp hk).1).2.trans
            (hm2R_t.trans' (Nat.le_add_right m (2 * R)))
          have hlam_ne := (bernsteinDurrmeyerEigenval_pos hkt).ne'
          calc (4 * (R : ℝ) + 1) * bernsteinDurrmeyerEigenval t ℓ *
                  (w_k k ^ 2 * β ℓ k ^ 2)
              ≤ (4 * (R : ℝ) + 1) * (C_eig * bernsteinDurrmeyerEigenval t k) *
                  (w_k k ^ 2 * β ℓ k ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (heig_bd ℓ hℓ k hk) (by positivity))
                  (by positivity)
            _ = (4 * (R : ℝ) + 1) * C_eig *
                  ((bernsteinDurrmeyerEigenval t k)⁻¹ *
                    Polynomial.shiftedLegendreOrthonormal k u ^ 2 * β ℓ k ^ 2) := by
                dsimp only [w_k]; field_simp [hlam_ne]
      _ = (4 * (R : ℝ) + 1) * C_eig * ∑ k ∈ intBlockHomo R m, ∑ ℓ ∈ Finset.range (t + 1),
            (if k ≤ ℓ + 2 * R ∧ ℓ ≤ k + 2 * R then
              (bernsteinDurrmeyerEigenval t k)⁻¹ *
                (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 * (β ℓ k) ^ 2
            else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun ℓ _ ↦ by dsimp only [band]; rw [← Finset.sum_filter]
      _ ≤ (4 * (R : ℝ) + 1) * C_eig * ∑ k ∈ intBlockHomo R m,
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 *
              ∑ ℓ ∈ Finset.range (t + 1), (β ℓ k) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) h4R_pos.le
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hterm_nn k) (sq_nonneg _)
      _ ≤ (4 * (R : ℝ) + 1) * C_eig * M_w ^ 2 * localizedBlockSum t R m u := by
          have hsum3 : (∑ k ∈ intBlockHomo R m,
              (bernsteinDurrmeyerEigenval t k)⁻¹ *
                (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 *
                ∑ ℓ ∈ Finset.range (t + 1), (β ℓ k) ^ 2) ≤
              localizedBlockSum t R m u * M_w ^ 2 := by
            rw [localizedBlockSum_def, Finset.sum_mul]
            exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hβ_sum k hk) (hterm_nn k)
          exact (mul_le_mul_of_nonneg_left hsum3 (by positivity)).trans_eq (by ring)
  calc (∫ q in (0 : ℝ)..1,
          perturbationHomoInt t R m u q *
            bernsteinDurrmeyerOp t (perturbationHomoInt t R m u) q)
      ≤ (localizedBlockSum t R m u)⁻¹ ^ 2 *
          ((4 * (R : ℝ) + 1) * C_eig * M_w ^ 2 * localizedBlockSum t R m u) := by
        rw [hquad_scale]; exact mul_le_mul_of_nonneg_left hK_ub (sq_nonneg _)
    _ ≤ ((4 * (R : ℝ) + 1) * C_eig * M_w ^ 2) * (c₁ * invEigenSum t m u)⁻¹ := by
        rw [show (localizedBlockSum t R m u)⁻¹ ^ 2 *
            ((4 * (R : ℝ) + 1) * C_eig * M_w ^ 2 * localizedBlockSum t R m u) =
          ((4 * (R : ℝ) + 1) * C_eig * M_w ^ 2) * (localizedBlockSum t R m u)⁻¹ by
          field_simp [hK_pos.ne']]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (mul_pos hc₁_pos (invEigenSum_pos t m u)) (hcomp t ht m hm u hu).1)
          (by positivity)
    _ = C * (invEigenSum t m u)⁻¹ := by dsimp only [C]; rw [mul_inv, div_eq_mul_inv]; ring

end OperatorBoundHomo

/-! ### Section 4: Hölder Norm Bound and Intermediate-$t$ Lower Bound (Lemma 5 & Theorem 2) -/

section StatLowerBound

private lemma contDiff_shiftedLegendreOrthonormal_local (k : ℕ) (n : ℕ∞) :
    ContDiff ℝ n (Polynomial.shiftedLegendreOrthonormal k) := by
  have heval :
      Polynomial.shiftedLegendreOrthonormal k =
        fun x : ℝ ↦ Real.sqrt (2 * (k : ℝ) + 1) *
          ∑ i ∈ Finset.range ((Polynomial.legendre k).natDegree + 1),
            (Polynomial.legendre k).coeff i * (2 * x - 1) ^ i := by
    ext x; rw [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.eval_eq_sum_range]
  rw [heval]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦
    contDiff_const.mul (((contDiff_const.mul contDiff_id).sub contDiff_const).pow i))

private lemma iteratedDeriv_zero_fun (j : ℕ) (q : ℝ) :
    iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) q = 0 := by
  cases j with
  | zero => rfl
  | succ k => simp

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (j : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ j (f i)) (q : ℝ) :
    iteratedDeriv j (fun x ↦ ∑ i ∈ s, f i x) q = ∑ i ∈ s, iteratedDeriv j (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s := ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add hf_a.contDiffAt hf_s.contDiffAt, Finset.sum_insert ha, ih]
    exact fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Normalized tapered Legendre linear combination
$\mathrm{norm}^{-1} w_R(q) \sum_{k \in J} w_k \phi_k(u) \phi_k(q)$. -/
@[expose] def normalizedTaperedLegendreSum (J : Finset ℕ) (w : ℕ → ℝ) (norm : ℝ) (R : ℕ)
    (u q : ℝ) : ℝ :=
  norm⁻¹ * (taperPoly R u q * ∑ k ∈ J,
    w k * Polynomial.shiftedLegendreOrthonormal k u * Polynomial.shiftedLegendreOrthonormal k q)

/-- Definitional unfolding of `normalizedTaperedLegendreSum`. -/
lemma normalizedTaperedLegendreSum_def (J : Finset ℕ) (w : ℕ → ℝ) (norm : ℝ) (R : ℕ)
    (u q : ℝ) :
    normalizedTaperedLegendreSum J w norm R u q =
      norm⁻¹ * (taperPoly R u q * ∑ k ∈ J,
        w k * Polynomial.shiftedLegendreOrthonormal k u *
          Polynomial.shiftedLegendreOrthonormal k q) := rfl

private lemma perturbationHomoInt_eq_normalized (t R m : ℕ) (u : ℝ) :
    perturbationHomoInt t R m u = normalizedTaperedLegendreSum (intBlockHomo R m)
      (fun k ↦ (bernsteinDurrmeyerEigenval t k)⁻¹) (localizedBlockSum t R m u) R u := by
  ext q; rw [perturbationHomoInt_def, normalizedTaperedLegendreSum_def, div_eq_inv_mul]

/-- Smoothness of `normalizedTaperedLegendreSum J w norm R u` of any order `n : ℕ∞`. -/
theorem contDiff_normalizedTaperedLegendreSum (J : Finset ℕ) (w : ℕ → ℝ) (norm : ℝ)
    (R : ℕ) (u : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (normalizedTaperedLegendreSum J w norm R u) :=
  contDiff_const.mul ((contDiff_taperPoly R u n).mul (ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_shiftedLegendreOrthonormal_local k n)))

/-- Iterated derivative bound on $[0, 1]$ for `normalizedTaperedLegendreSum`. -/
theorem abs_iteratedDeriv_normalizedTaperedLegendreSum_le (J : Finset ℕ) (w : ℕ → ℝ)
    {norm δ u q : ℝ} (hnorm : 0 < norm) (hw_nn : ∀ k ∈ J, 0 ≤ w k)
    (hu : u ∈ Set.Icc δ (1 - δ))
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {r R j : ℕ} (hj : j ≤ r + 1)
    (hJ1 : ∀ k ∈ J, 1 ≤ k) {C_φ C_td : ℝ}
    (hC_φ : ∀ k : ℕ, ∀ u' ∈ Set.Icc δ (1 - δ), |Polynomial.shiftedLegendreOrthonormal k u'| ≤ C_φ)
    (hC_td : ∀ j' ≤ r + 1, ∀ k : ℕ, 1 ≤ k → ∀ u' ∈ Set.Icc δ (1 - δ), ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j' (fun x ↦ taperPoly R u' x * Polynomial.shiftedLegendreOrthonormal k x) q'| ≤
        C_td * (k : ℝ) ^ j') :
    |iteratedDeriv j (normalizedTaperedLegendreSum J w norm R u) q| ≤
      C_td * C_φ * (norm⁻¹ * ∑ k ∈ J, w k * (k : ℝ) ^ j) := by
  have hdef : normalizedTaperedLegendreSum J w norm R u =
      fun x ↦ norm⁻¹ * (taperPoly R u x * ∑ k ∈ J,
        w k * Polynomial.shiftedLegendreOrthonormal k u *
          Polynomial.shiftedLegendreOrthonormal k x) := rfl
  have hfun :
      (fun x ↦ taperPoly R u x * ∑ k ∈ J,
        w k * Polynomial.shiftedLegendreOrthonormal k u *
          Polynomial.shiftedLegendreOrthonormal k x) =
        fun x ↦ ∑ k ∈ J, (w k * Polynomial.shiftedLegendreOrthonormal k u) *
          (taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) := by
    ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdef, iteratedDeriv_const_mul_field, abs_mul,
    abs_of_pos (inv_pos.mpr hnorm), hfun, iteratedDeriv_finset_sum _ _ _ fun k _ ↦
      contDiff_const.mul ((contDiff_taperPoly R u j).mul
        (contDiff_shiftedLegendreOrthonormal_local k j))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_pos.mpr hnorm).le).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_mul, abs_of_nonneg (hw_nn k hk)]
  have h1 := mul_le_mul_of_nonneg_left (hC_φ k u hu) (hw_nn k hk)
  have h2 := mul_le_mul h1 (hC_td j hj k (hJ1 k hk) u hu q hq) (abs_nonneg _)
    (mul_nonneg (hw_nn k hk) ((abs_nonneg _).trans (hC_φ k u hu)))
  exact (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hnorm).le).trans_eq (by ring)

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s.biUnion t, f a) ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter_nn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

private lemma exists_perturbationHomoInt_iteratedDeriv_bound {δ : ℝ} {r R W₀ : ℕ}
    {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) :
    ∃ C > 0, ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      ∀ u ∈ Set.Icc δ (1 - δ), ∀ j ≤ r + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (perturbationHomoInt t R m u) q| ≤ C * (m : ℝ) ^ j := by
  obtain ⟨C_td, hC_td_pos, hC_td⟩ := exists_tapered_legendre_iteratedDeriv_bound h.hδ R r h.hR
  obtain ⟨C_φ, hC_φ_pos, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound h.hδ
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h.hρ.2
  let C_inv : ℝ := 2 * Real.exp (2 * ρ * (W₀ : ℝ) / (1 - ρ)) / c_blk
  have hC_inv_pos : 0 < C_inv := div_pos (by positivity) h.hc_blk
  refine ⟨C_td * C_φ * C_inv, by positivity, fun t ht m hm u hu j hj q hq ↦ ?_⟩
  have hRm : 2 * R ≤ m := by
    have := (le_max_right _ _).trans (h.hm₀.trans (le_of_mem_admissibleDegreesHomo hm)); omega
  have hW₀_sub : W₀ ≤ m - 2 * R := le_sub_two_mul_of_mem_admissibleDegreesHomo h hm
  have hm_le_ρt : (m : ℝ) ≤ ρ * (t : ℝ) :=
    cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm
  have hK_pos : 0 < localizedBlockSum t R m u := localizedBlockSum_pos h ht hm hu
  let Q : ℕ := (m - 2 * R) / W₀
  let N : ℕ := Q + 1
  have hQ_pos : 1 ≤ Q := Nat.div_pos hW₀_sub h.hW₀
  have hN_pos : 1 ≤ N := by omega
  have hQ_mul_le : Q * W₀ ≤ m - 2 * R := Nat.div_mul_le_self (m - 2 * R) W₀
  have hlt_succ_Q : m - 2 * R < W₀ * (Q + 1) := Nat.lt_mul_div_succ (m - 2 * R) h.hW₀
  have hW₀_Q : W₀ * (Q + 1) = Q * W₀ + W₀ := by ring
  have hlt_sub : m - 2 * R < Q * W₀ + W₀ := by linarith [hlt_succ_Q, hW₀_Q]
  let start : ℕ → ℕ := fun ν ↦ if ν + 1 = N then m - W₀ else 2 * R + ν * W₀
  let blk : ℕ → Finset ℕ := fun ν ↦ indexBlock (start ν) W₀
  have hblk_sub : ∀ ν ∈ Finset.range N, blk ν ⊆ intBlockHomo R m := by
    intro ν hν k hk
    have hν_lt := Finset.mem_range.mp hν
    obtain ⟨hk_lo, hk_hi⟩ := (mem_indexBlock_iff _ _ k).mp hk
    rw [mem_intBlockHomo_iff hRm]; dsimp only [start] at hk_lo hk_hi
    by_cases hlast : ν + 1 = N
    · simp only [hlast, ↓reduceIte] at hk_lo hk_hi; omega
    · simp only [hlast, ↓reduceIte] at hk_lo hk_hi
      have hνW : (ν + 1) * W₀ ≤ Q * W₀ := Nat.mul_le_mul_right W₀ (by omega)
      have hνW_exp : (ν + 1) * W₀ = ν * W₀ + W₀ := by ring
      omega
  have hcover : intBlockHomo R m ⊆ (Finset.range N).biUnion blk := by
    intro k hk; obtain ⟨hk_lo, hk_hi⟩ := (mem_intBlockHomo_iff hRm).mp hk
    rw [Finset.mem_biUnion]; let d : ℕ := k - (2 * R + 1)
    have hd_eq : d + (2 * R + 1) = k := Nat.sub_add_cancel hk_lo
    let ν : ℕ := min (d / W₀) Q
    have hν_le_Q : ν ≤ Q := Nat.min_le_right _ _
    refine ⟨ν, Finset.mem_range.mpr (by omega), (mem_indexBlock_iff _ _ k).mpr ?_⟩
    dsimp only [start]
    by_cases hlast : ν + 1 = N
    · simp only [hlast, ↓reduceIte]
      have hge_Q : Q ≤ d / W₀ := by
        have : ν = Q := by omega
        exact this ▸ Nat.min_le_left (d / W₀) Q
      have hmul_le : Q * W₀ ≤ d :=
        (Nat.mul_le_mul_right W₀ hge_Q).trans (Nat.div_mul_le_self d W₀)
      have hW₀_m : W₀ ≤ m := by omega
      omega
    · simp only [hlast, ↓reduceIte]
      have hν_eq : ν = d / W₀ := by
        have hlt_Q : ν < Q := by omega
        by_contra hne
        have hle_Q : Q ≤ d / W₀ := by
          by_contra hlt2
          have : ν = d / W₀ := Nat.min_eq_left (by omega)
          exact hne this
        have : ν = Q := Nat.min_eq_right hle_Q
        omega
      rw [hν_eq]
      have hd_lo : (d / W₀) * W₀ ≤ d := Nat.div_mul_le_self d W₀
      have hd_hi : d < W₀ * (d / W₀ + 1) := Nat.lt_mul_div_succ d h.hW₀
      have hd_hi_exp : W₀ * (d / W₀ + 1) = (d / W₀) * W₀ + W₀ := by ring
      omega
  let C_inv1 : ℝ := Real.exp (2 * ρ * (W₀ : ℝ) / (1 - ρ)) / c_blk
  have hC_inv1_pos : 0 < C_inv1 := div_pos (Real.exp_pos _) h.hc_blk
  have hblk_bd :
      ∀ ν ∈ Finset.range N,
        (∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹) ≤
          C_inv1 * ∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹ *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
    intro ν hν; let k_top : ℕ := start ν + W₀
    have hk_top_in : k_top ∈ intBlockHomo R m :=
      hblk_sub ν hν ((mem_indexBlock_iff _ _ k_top).mpr ⟨by have := h.hW₀; omega, le_rfl⟩)
    have hk_top_le : k_top ≤ m := ((mem_intBlockHomo_iff hRm).mp hk_top_in).2
    have hk_top_le_ρt : (k_top : ℝ) ≤ ρ * (t : ℝ) :=
      (Nat.cast_le.mpr hk_top_le).trans hm_le_ρt
    have hkt_top : k_top ≤ t := by
      have := add_two_mul_le_of_mem_admissibleDegreesHomo h ht hm; omega
    have hblk_sum : (∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹) ≤
        (W₀ : ℝ) * (bernsteinDurrmeyerEigenval t k_top)⁻¹ :=
      (Finset.sum_le_sum fun k hk ↦ inv_anti₀ (bernsteinDurrmeyerEigenval_pos hkt_top)
        (bernsteinDurrmeyerEigenval_antitone t
          ((mem_indexBlock_iff _ _ k).mp hk).2)).trans_eq (by simp)
    calc ∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹
        ≤ (c_blk⁻¹ * ∑ k ∈ blk ν, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) *
            (bernsteinDurrmeyerEigenval t k_top)⁻¹ :=
          hblk_sum.trans (mul_le_mul_of_nonneg_right
            ((le_inv_mul_iff₀ h.hc_blk).mpr (h.hblock u hu (start ν) W₀ le_rfl).1)
            (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k_top)))
      _ ≤ C_inv1 * ∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹ *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
          dsimp only [C_inv1]
          rw [div_eq_inv_mul, mul_assoc (c_blk⁻¹), mul_assoc (c_blk⁻¹)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h.hc_blk.le)
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨_, hk_hi⟩ := (mem_indexBlock_iff _ _ k).mp hk
          have hstep := inv_bernsteinDurrmeyerEigenval_le_exp_mul h.hρ.1 h.hρ.2
            (one_le_of_ge_t₀ h ht) hkt_top hk_hi hk_top_le_ρt
            ((Nat.cast_le (α := ℝ)).mpr (show k_top - k ≤ W₀ by omega))
          exact (mul_le_mul_of_nonneg_left hstep (sq_nonneg _)).trans_eq (by ring)
  have hdisj_lt : ∀ a b : ℕ, a ∈ Finset.range (N - 1) → b ∈ Finset.range (N - 1) →
      a < b → Disjoint (blk a) (blk b) := by
    intro a b ha hb hab; rw [Finset.disjoint_left]; intro k hka hkb
    obtain ⟨_, hka_hi⟩ := (mem_indexBlock_iff _ _ k).mp hka
    obtain ⟨hkb_lo, _⟩ := (mem_indexBlock_iff _ _ k).mp hkb
    have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
    have hnla : ¬ (a + 1 = N) := by omega
    have hnlb : ¬ (b + 1 = N) := by omega
    have hka_hi' : k ≤ (2 * R + a * W₀) + W₀ := by
      simpa only [start, hnla, ↓reduceIte] using hka_hi
    have hkb_lo' : (2 * R + b * W₀) + 1 ≤ k := by
      simpa only [start, hnlb, ↓reduceIte] using hkb_lo
    have hle : a * W₀ + W₀ ≤ b * W₀ := by
      simpa only [add_mul, one_mul] using Nat.mul_le_mul_right W₀ (by omega : a + 1 ≤ b)
    exact Nat.not_succ_le_self (2 * R + b * W₀) (hkb_lo'.trans (hka_hi'.trans (by omega)))
  have hdisj_init : Set.PairwiseDisjoint (Finset.range (N - 1) : Set ℕ) blk := by
    intro ν₁ hν₁ ν₂ hν₂ hne; dsimp only [Function.onFun]
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hdisj_lt ν₁ ν₂ hν₁ hν₂ h12
    · exact (hdisj_lt ν₂ ν₁ hν₂ hν₁ h21).symm
  have hsum_twice :
      (∑ ν ∈ Finset.range N, ∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹ *
        (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) ≤ 2 * localizedBlockSum t R m u := by
    have hnn : ∀ k, 0 ≤ (bernsteinDurrmeyerEigenval t k)⁻¹ *
        (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := fun k ↦
      mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)) (sq_nonneg _)
    have hsub_init : (Finset.range (N - 1)).biUnion blk ⊆ intBlockHomo R m :=
      Finset.biUnion_subset.mpr fun ν hν ↦
        hblk_sub ν ((Finset.mem_range (n := N)).mpr (by have := Finset.mem_range.mp hν; omega))
    have hsub_last : blk (N - 1) ⊆ intBlockHomo R m :=
      hblk_sub (N - 1) ((Finset.mem_range (n := N)).mpr (by omega))
    rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ, ← Finset.sum_biUnion hdisj_init,
      localizedBlockSum_def]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub_init (fun k _ _ ↦ hnn k),
      Finset.sum_le_sum_of_subset_of_nonneg hsub_last (fun k _ _ ↦ hnn k)]
  have hinv_le_K :
      (∑ k ∈ intBlockHomo R m, (bernsteinDurrmeyerEigenval t k)⁻¹) ≤
        C_inv * localizedBlockSum t R m u := by
    calc ∑ k ∈ intBlockHomo R m, (bernsteinDurrmeyerEigenval t k)⁻¹
        ≤ ∑ ν ∈ Finset.range N, ∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcover fun k _ _ ↦
            inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)).trans
            (sum_biUnion_le_of_nonneg _ _ _ fun k ↦
              inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
      _ ≤ C_inv1 * (2 * localizedBlockSum t R m u) := by
          calc (∑ ν ∈ Finset.range N,
                  ∑ k ∈ blk ν, (bernsteinDurrmeyerEigenval t k)⁻¹)
              ≤ ∑ ν ∈ Finset.range N, C_inv1 * ∑ k ∈ blk ν,
                  (bernsteinDurrmeyerEigenval t k)⁻¹ *
                    (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := Finset.sum_le_sum hblk_bd
            _ = C_inv1 * ∑ ν ∈ Finset.range N, ∑ k ∈ blk ν,
                  (bernsteinDurrmeyerEigenval t k)⁻¹ *
                    (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by rw [Finset.mul_sum]
            _ ≤ C_inv1 * (2 * localizedBlockSum t R m u) :=
                  mul_le_mul_of_nonneg_left hsum_twice hC_inv1_pos.le
      _ = C_inv * localizedBlockSum t R m u := by dsimp only [C_inv, C_inv1]; ring
  rw [perturbationHomoInt_eq_normalized]
  refine (abs_iteratedDeriv_normalizedTaperedLegendreSum_le (intBlockHomo R m)
    (fun k ↦ (bernsteinDurrmeyerEigenval t k)⁻¹) hK_pos
    (fun k _ ↦ inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
    hu hq hj
    (fun k hk ↦ by have := ((mem_intBlockHomo_iff hRm).mp hk).1; omega) hC_φ hC_td).trans ?_
  have hsum_m :
      (∑ k ∈ intBlockHomo R m, (bernsteinDurrmeyerEigenval t k)⁻¹ * (k : ℝ) ^ j) ≤
        (∑ k ∈ intBlockHomo R m, (bernsteinDurrmeyerEigenval t k)⁻¹) * (m : ℝ) ^ j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg k)
        (Nat.cast_le.mpr ((mem_intBlockHomo_iff hRm).mp hk).2) j)
      (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
  calc C_td * C_φ * ((localizedBlockSum t R m u)⁻¹ *
          ∑ k ∈ intBlockHomo R m, (bernsteinDurrmeyerEigenval t k)⁻¹ * (k : ℝ) ^ j)
      ≤ C_td * C_φ * ((localizedBlockSum t R m u)⁻¹ *
          (C_inv * localizedBlockSum t R m u * (m : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hsum_m.trans (mul_le_mul_of_nonneg_right hinv_le_K (pow_nonneg (Nat.cast_nonneg m) j)))
          (inv_pos.mpr hK_pos).le) (by positivity)
    _ = C_td * C_φ * C_inv * (m : ℝ) ^ j := by field_simp [hK_pos.ne']

/-- **Lemma 5**: under Assumption 1 with $r = \lfloor s \rfloor^*$,
there exists $C > 0$ such that $\|g_{J_{\mathrm{int}}}\|_{C^s([0, 1])} \le C m^s$ uniformly over
$t \ge t_0$, $m \in \mathcal{M}_t$, and $u \in [\delta, 1 - \delta]$. -/
theorem holder_bound_homo {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀) :
    ∃ C > 0, ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      ∀ u ∈ Set.Icc δ (1 - δ),
        Real.holderNormIcc s (perturbationHomoInt t R m u) ≤ C * (m : ℝ) ^ s := by
  obtain ⟨C_d, hC_d_pos, hderiv⟩ := exists_perturbationHomoInt_iteratedDeriv_bound h
  refine ⟨((Real.holderIntPart s : ℝ) + 3) * C_d, by positivity, fun t ht m hm u hu ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast one_le_of_mem_admissibleDegreesHomo h hm
  rw [perturbationHomoInt_eq_normalized]
  exact holderNormIcc_le_of_iteratedDeriv_bounds hs hC_d_pos.le hm1
    (contDiff_normalizedTaperedLegendreSum _ _ _ R u _)
    (fun j hj q hq ↦ by
      rw [← perturbationHomoInt_eq_normalized]; exact hderiv t ht m hm u hu j hj q hq)

/-- Symmetric two-point hypothesis certificate: from derivative and Hölder bounds on a zero-mean
perturbation $g$ satisfying $g(u) = 1$, $p_\pm = 1 \pm \Delta g$ belong to
`holderDensityClass s L pMax`, satisfy $p_- \ge 1/2$ on $[0, 1]$, and separate at $u$ by
$2\Delta$. -/
theorem symmetric_perturbation_two_hypotheses {s L pMax C_d C_H B Δ u : ℝ} {g : ℝ → ℝ}
    (hs : 0 < s) (hL : 1 < L) (hpMax : 1 < pMax) (hC_d_pos : 0 < C_d) (hC_H_pos : 0 < C_H)
    (hB_pos : 0 < B) (hB1 : 1 ≤ B) (hΔ_nn : 0 ≤ Δ)
    (hΔ_le : Δ ≤ min ((min (L - 1) (pMax - 1)) / C_H) ((1 / 2) / C_H) * B ^ (-s))
    (hcd_full : ContDiff ℝ (Real.holderIntPart s + 1) g)
    (hderiv : ∀ j ≤ Real.holderIntPart s + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j g q| ≤ C_d * B ^ j)
    (hholder : Real.holderNormIcc s g ≤ C_H * B ^ s)
    (hg_int : ∫ q in (0 : ℝ)..1, g q = 0) (hgu : g u = 1) :
    ContDiffOn ℝ (Real.holderIntPart s) g (Set.Icc (0 : ℝ) 1) ∧
    (fun q ↦ 1 + Δ * g q) ∈ holderDensityClass s L pMax ∧
    (fun q ↦ 1 - Δ * g q) ∈ holderDensityClass s L pMax ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ 1 - Δ * g q) ∧
    2 * Δ ≤ |(1 + Δ * g u) - (1 - Δ * g u)| := by
  have hmargin : 0 < min (L - 1) (pMax - 1) := lt_min (sub_pos.mpr hL) (sub_pos.mpr hpMax)
  let c : ℝ := min ((min (L - 1) (pMax - 1)) / C_H) ((1 / 2) / C_H)
  have hc_pos : 0 < c := lt_min (div_pos hmargin hC_H_pos) (div_pos (by norm_num) hC_H_pos)
  have hc_H1 : c * C_H ≤ min (L - 1) (pMax - 1) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hC_H_pos.le).trans_eq
      (div_mul_cancel₀ _ hC_H_pos.ne')
  have hc_H2 : c * C_H ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_H_pos.le).trans_eq
      (div_mul_cancel₀ _ hC_H_pos.ne')
  obtain ⟨hg_cd, hg_holder⟩ :=
    contDiffOn_and_holder_of_iteratedDeriv_bounds hs hC_d_pos.le hB1 hcd_full hderiv
  have hΔ_norm : Δ * Real.holderNormIcc s g ≤ c * C_H :=
    (mul_le_mul hΔ_le hholder (Real.holderNormIcc_nonneg s g) (by positivity)).trans_eq (by
      rw [mul_mul_mul_comm, ← Real.rpow_add hB_pos, neg_add_cancel, Real.rpow_zero, mul_one])
  have hsup_le : Real.supNormIcc g ≤ Real.holderNormIcc s g := by
    simpa only [iteratedDerivWithin_zero] using
      Real.supNormIcc_iteratedDerivWithin_le_holderNormIcc (Nat.zero_le (Real.holderIntPart s)) g
  have hΔ_sup : Δ * Real.supNormIcc g ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hsup_le hΔ_nn).trans (hΔ_norm.trans hc_H2)
  have hplus := (one_add_smul_mem_holderDensityClass hg_cd hg_holder hg_int
    (by rw [abs_of_nonneg hΔ_nn]; exact hΔ_norm.trans hc_H1)
    (by rw [abs_of_nonneg hΔ_nn]; exact hΔ_sup)).1
  have hminus := one_add_smul_mem_holderDensityClass (c := -Δ) hg_cd hg_holder hg_int
    (by rw [abs_neg, abs_of_nonneg hΔ_nn]; exact hΔ_norm.trans hc_H1)
    (by rw [abs_neg, abs_of_nonneg hΔ_nn]; exact hΔ_sup)
  have hfun_neg : (fun q ↦ 1 + (-Δ) * g q) = fun q ↦ 1 - Δ * g q := by ext q; ring
  rw [hfun_neg] at hminus
  refine ⟨hg_cd, hplus, hminus.1, ?_, ?_⟩
  · intro q hq; have := hminus.2 q hq; linarith
  · rw [show (1 + Δ * g u) - (1 - Δ * g u) = 2 * Δ by rw [hgu]; ring,
      abs_of_nonneg (mul_nonneg zero_le_two hΔ_nn)]

/-- Perturbation amplitude `\eqref{def:statistical_lower_bound_densities}`:
$\Delta_m = c \min\{m^{-s}, \sqrt{S_m(u) / n}\}$. -/
@[expose] def statLowerBoundAmplitude (c s : ℝ) (n t m : ℕ) (u : ℝ) : ℝ :=
  c * min ((m : ℝ) ^ (-s)) (Real.sqrt (invEigenSum t m u / (n : ℝ)))

/-- Definitional unfolding of `statLowerBoundAmplitude`. -/
lemma statLowerBoundAmplitude_def (c s : ℝ) (n t m : ℕ) (u : ℝ) :
    statLowerBoundAmplitude c s n t m u =
      c * min ((m : ℝ) ^ (-s)) (Real.sqrt (invEigenSum t m u / (n : ℝ))) := rfl

/-- Upper hypothesis density $p_{+, \Delta_m}(q) = 1 + \Delta_m g_{J_{\mathrm{int}}}(q)$
from Definition 1. -/
@[expose] def statLowerBoundPlus (c s : ℝ) (n t R m : ℕ) (u q : ℝ) : ℝ :=
  1 + statLowerBoundAmplitude c s n t m u * perturbationHomoInt t R m u q

/-- Definitional unfolding of `statLowerBoundPlus`. -/
lemma statLowerBoundPlus_def (c s : ℝ) (n t R m : ℕ) (u : ℝ) :
    statLowerBoundPlus c s n t R m u =
      fun q ↦ 1 + statLowerBoundAmplitude c s n t m u * perturbationHomoInt t R m u q := rfl

/-- Pointwise evaluation of `statLowerBoundPlus`. -/
@[simp, grind =]
theorem statLowerBoundPlus_apply (c s : ℝ) (n t R m : ℕ) (u q : ℝ) :
    statLowerBoundPlus c s n t R m u q =
      1 + statLowerBoundAmplitude c s n t m u * perturbationHomoInt t R m u q := rfl

/-- Lower hypothesis density $p_{-, \Delta_m}(q) = 1 - \Delta_m g_{J_{\mathrm{int}}}(q)$
from Definition 1. -/
@[expose] def statLowerBoundMinus (c s : ℝ) (n t R m : ℕ) (u q : ℝ) : ℝ :=
  1 - statLowerBoundAmplitude c s n t m u * perturbationHomoInt t R m u q

/-- Definitional unfolding of `statLowerBoundMinus`. -/
lemma statLowerBoundMinus_def (c s : ℝ) (n t R m : ℕ) (u : ℝ) :
    statLowerBoundMinus c s n t R m u =
      fun q ↦ 1 - statLowerBoundAmplitude c s n t m u * perturbationHomoInt t R m u q := rfl

/-- Pointwise evaluation of `statLowerBoundMinus`. -/
@[simp, grind =]
theorem statLowerBoundMinus_apply (c s : ℝ) (n t R m : ℕ) (u q : ℝ) :
    statLowerBoundMinus c s n t R m u q =
      1 - statLowerBoundAmplitude c s n t m u * perturbationHomoInt t R m u q := rfl

/-- **Theorem 2 (`\label{thm:stat_lower_bound}`, intermediate-$t$ lower bound)**:
for $u \in [\delta, 1 - \delta]$, $L, p_{\max} > 1$, and Assumption 1, there exists
$c_{\mathrm{lb}} > 0$ such that for all $n \ge 1$, $t \ge t_0$, and $m \in \mathcal{M}_t$,
$c_{\mathrm{lb}} \min\{m^{-s}, \sqrt{S_m(u)/n}\} \le \mathcal{R}_{n,t}$. -/
theorem stat_lower_bound {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ c_lb > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, t₀ ≤ t →
      ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
        c_lb * min ((m : ℝ) ^ (-s))
          (Real.sqrt (invEigenSum t m u / (n : ℝ))) ≤
          minimaxRisk n t s L pMax u := by
  obtain ⟨C_d, hC_d_pos, hderiv⟩ := exists_perturbationHomoInt_iteratedDeriv_bound h
  obtain ⟨C_H, hC_H_pos, hholder⟩ := holder_bound_homo hs h
  obtain ⟨C_op, _, hop⟩ := operator_bound_homo h
  have hmargin : 0 < min (L - 1) (pMax - 1) := lt_min (sub_pos.mpr hL) (sub_pos.mpr hpMax)
  let c : ℝ := min ((min (L - 1) (pMax - 1)) / C_H) ((1 / 2) / C_H)
  have hc_pos : 0 < c := lt_min (div_pos hmargin hC_H_pos) (div_pos (by norm_num) hC_H_pos)
  let α₀ : ℝ := 8 * C_op * c ^ 2
  let c_lb : ℝ := (1 / 4 : ℝ) * c * Real.exp (-α₀)
  refine ⟨c_lb, by positivity, fun n hn t ht m hm ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hRm : 2 * R ≤ m := by
    have := (le_max_right _ _).trans (h.hm₀.trans (le_of_mem_admissibleDegreesHomo hm)); omega
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_of_mem_admissibleDegreesHomo h hm))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast one_le_of_mem_admissibleDegreesHomo h hm
  have hu0 : 0 < u := lt_of_lt_of_le h.hδ.1 hu.1
  have hu1 : u < 1 := by linarith [h.hδ.1, hu.2]
  let g : ℝ → ℝ := perturbationHomoInt t R m u
  let Δ : ℝ := statLowerBoundAmplitude c s n t m u
  have hΔ_nn : 0 ≤ Δ :=
    mul_nonneg hc_pos.le (le_min (Real.rpow_nonneg hm_pos.le _) (Real.sqrt_nonneg _))
  obtain ⟨hg_cd, hpPlus_mem, hpMinus_mem, hpMinus_ge, hsep⟩ :=
    symmetric_perturbation_two_hypotheses hs hL hpMax hC_d_pos hC_H_pos hm_pos hm1 hΔ_nn
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hc_pos.le)
      (by
        rw [perturbationHomoInt_eq_normalized]
        exact contDiff_normalizedTaperedLegendreSum _ _ _ R u _)
      (hderiv t ht m hm u hu) (hholder t ht m hm u hu)
      (integral_perturbationHomoInt hRm u)
      (perturbationHomoInt_self hu0 hu1 (localizedBlockSum_pos h ht hm hu))
  have hchi1 := chiSqDiv_binomialMixtureMeasure_le t hpPlus_mem hpMinus_mem
    (fun _ _ ↦ ⟨rfl, rfl⟩) (by norm_num : (0 : ℝ) < 1 / 2) hpMinus_ge hg_cd.continuousOn
  have hS_pos := invEigenSum_pos t m u
  have hΔ_sq : Δ ^ 2 ≤ c ^ 2 * (invEigenSum t m u / (n : ℝ)) :=
    (pow_le_pow_left₀ hΔ_nn (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le) 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hS_pos.le hn_pos.le)])
  have hchi_real_le :
      (4 * Δ ^ 2 / (1 / 2)) * (∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t g q) ≤
        α₀ / (n : ℝ) := by
    have hquad_nn : 0 ≤ ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t g q := by
      rw [integral_mul_bernsteinDurrmeyerOp t g
        (hg_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one)]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (s := Finset.range (t + 1)) fun x _ ↦ mul_self_nonneg _)
    have h4Δ : 4 * Δ ^ 2 / (1 / 2) ≤ 8 * c ^ 2 * (invEigenSum t m u / (n : ℝ)) := by linarith
    calc (4 * Δ ^ 2 / (1 / 2)) *
            (∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t g q)
        ≤ (8 * c ^ 2 * (invEigenSum t m u / (n : ℝ))) * (C_op * (invEigenSum t m u)⁻¹) :=
          mul_le_mul h4Δ (hop t ht m hm u hu) hquad_nn (by positivity)
      _ = α₀ / (n : ℝ) := by
          dsimp only [α₀]; field_simp [hS_pos.ne', hn_pos.ne']
  have hchi_n :
      (n : ℝ≥0∞) *
        InformationTheory.chiSqDiv (binomialMixtureMeasure t (statLowerBoundPlus c s n t R m u))
          (binomialMixtureMeasure t (statLowerBoundMinus c s n t R m u)) ≤
        ENNReal.ofReal α₀ := by
    rw [← ENNReal.ofReal_natCast,
      show ENNReal.ofReal α₀ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (α₀ / (n : ℝ)) by
        rw [← ENNReal.ofReal_mul hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']]
    exact mul_le_mul_of_nonneg_left (hchi1.trans (ENNReal.ofReal_le_ofReal hchi_real_le)) bot_le
  calc c_lb * min ((m : ℝ) ^ (-s)) (Real.sqrt (invEigenSum t m u / (n : ℝ)))
      = (1 / 4 : ℝ) * Δ * Real.exp (-α₀) := by dsimp only [c_lb, Δ, statLowerBoundAmplitude]; ring
    _ ≤ minimaxRisk n t s L pMax u :=
        minimaxRisk_ge_of_two_hypotheses_chiSq n t hpPlus_mem hpMinus_mem
          ⟨hu0.le, hu1.le⟩ hΔ_nn hsep (by positivity) hchi_n

end StatLowerBound

end Papers.arxiv_2610_04135
