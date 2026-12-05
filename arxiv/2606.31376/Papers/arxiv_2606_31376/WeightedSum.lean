module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31376.NonEndpoint

/-!
# Synthesis of the Weighted Permutation Sum

Formalization of Section 5.5 (Synthesis of the Permutation Sum) and the decoupled weighted
permutation sum estimate in Section 3 of *The sharp threshold for rainbow stackings of random
edge-colourings* by Hong Liu, Guorui Ma, Yangrui Xiang, and Zhifei Yan
(`rainbow_stacking.tex`, lines 323–336 and 937–953), proved under
standard Lean axioms.

## Main declarations

- **Full tree-defect & high-weight vanishing**: `tendsto_admissibleTreeDefects_sum_zero`,
  `tendsto_mul_admissibleTreeDefects_sum_zero`, `tendsto_highWeightPart_rhoEndpoint_zero`,
  `highWeightPart_antitone_on`, `tendsto_highWeightPart_zero`.
- **Endpoint synthesis at $\rho_0(n)$**: `tendsto_normalizedPermSum_rhoEndpoint_one`,
  `tendsto_lowWeightPart_rhoEndpoint_one`, `tendsto_lowWeightPart_one`.
- **Supercritical weighted permutation sum**: `tendsto_normalizedPermSum_one`,
  `tendsto_sum_exp_totalWeight_div_pow_factorial_one`,
  `tendsto_normalizedPermSum_sub_thresholdConst_one`,
  `tendsto_sum_exp_totalWeight_sub_thresholdConst_div_pow_factorial_one`.
- **Strict positivity, concrete evaluations, and witnesses**: `one_lt_normalizedPermSum`,
  `totalWeight_two`, `normalizedPermSum_two`, `fixedPairCount_perm_fin_two`,
  `totalWeight_two_two`, `normalizedPermSum_two_two`, `one_lt_normalizedPermSum_two_two`,
  `one_lt_normalizedPermSum_two_two_one`, `normalizedPermSum_two_three`,
  `exists_supercritical_rho_tendsto_normalizedPermSum_one`.

## Source correspondence

- Section 3 (`\label{sec:second_moment}`, lines 323–336):
  - `\label{prop:weighted_permutation_sum}` and `\label{eq:target_sum}`:
    `tendsto_normalizedPermSum_one`, `tendsto_sum_exp_totalWeight_div_pow_factorial_one`,
    `tendsto_normalizedPermSum_sub_thresholdConst_one`,
    `tendsto_sum_exp_totalWeight_sub_thresholdConst_div_pow_factorial_one`.
- Section 5.5 (`\label{subsec:synthesis}`, lines 937–953):
  - Full admissible tree-defect vanishing combining near-endpoint and non-endpoint regimes:
    `tendsto_admissibleTreeDefects_sum_zero`, `tendsto_mul_admissibleTreeDefects_sum_zero`,
    `tendsto_highWeightPart_rhoEndpoint_zero`.
  - Endpoint synthesis $S_n(\rho_0(n)) = 1 + o(1)$ combining $S_n \ge 1$, the low-weight bound
    $S_n^{\le K_0} \le 1 + o(1)$, and the high-weight bound $S_n^{> K_0} = o(1)$:
    `tendsto_normalizedPermSum_rhoEndpoint_one`, `tendsto_lowWeightPart_rhoEndpoint_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31376

open Filter Topology

/-! ### 1. Full Admissible Tree-Defect Sum and High-Weight Regime Vanishing -/

section HighWeightVanishing

/-- Combining the near-endpoint and non-endpoint estimates, the full decoupled tree-defect sum
$\sum_{(f_j, t_j) \in \mathcal{A}_{m-1, n}} \prod_j \frac{\exp((j+1)K_j/\rho_0)}{f_j!\,2^{t_j}t_j!}$
converges to $0$ as $n \to \infty$ whenever $m \ge 2$ and $\omega(n) \to \infty$. -/
theorem tendsto_admissibleTreeDefects_sum_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun n ↦
          (∑ ft ∈ nearEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft) +
            ∑ ft ∈ nonEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
        atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_nearEndpoint_treeDefectSum_zero hm hω).add
        (tendsto_nonEndpoint_treeDefectSum_zero hm hω)
  refine hsum.congr fun n ↦ ?_
  exact (sum_admissibleTreeDefects_eq_nearEndpoint_add_nonEndpoint
    (treeDefectTerm (rhoEndpoint m n ω))).symm

/-- Overcount-multiplied full tree-defect vanishing: for $m \ge 2$ and $\omega(n) \to \infty$,
`treeOvercountConst m` times the sum over `admissibleTreeDefects (m - 1) n` converges to $0$. -/
theorem tendsto_mul_admissibleTreeDefects_sum_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ (treeOvercountConst m : ℝ) *
        ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun n ↦
          (treeOvercountConst m : ℝ) *
              (∑ ft ∈ nearEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft) +
            (treeOvercountConst m : ℝ) *
              ∑ ft ∈ nonEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
        atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_mul_nearEndpoint_treeDefectSum_zero hm hω).add
        (tendsto_mul_nonEndpoint_treeDefectSum_zero hm hω)
  refine hsum.congr fun n ↦ ?_
  rw [sum_admissibleTreeDefects_eq_nearEndpoint_add_nonEndpoint, mul_add]

/-- **High-Weight Regime Vanishing at $\rho_0(n)$**: for $m \ge 2$ and $\omega(n) \to \infty$,
the high-weight contribution $S_n^{> K_0}(\rho_0(n))$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_highWeightPart_rhoEndpoint_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n ↦ highWeightPart m n (rhoEndpoint m n ω)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_admissibleTreeDefects_sum_zero hm hω) ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ highWeightPart_nonneg m n (rhoEndpoint m n ω)
  · filter_upwards [eventually_rhoEndpoint_pos m hω] with n hρ
    exact highWeightPart_le_treeDefectSum hm n hρ

/-- Because $\mathrm{wt}(\pi) \ge 0$, $\rho \mapsto S_n^{> K_0}(\rho)$ is antitone on
$(0, \infty)$. -/
theorem highWeightPart_antitone_on {m n : ℕ} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    highWeightPart m n ρ₂ ≤ highWeightPart m n ρ₁ := by
  rw [highWeightPart_def, highWeightPart_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ ?_) (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hρ₁ hρ)

/-- High-weight vanishing for any supercritical scale $\rho(n) \ge R_n + \omega(n) / (\log n)^2$
with $m \ge 2$ and $\omega(n) \to \infty$. -/
theorem tendsto_highWeightPart_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n in atTop, entropyThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ ρ n) :
    Tendsto (fun n ↦ highWeightPart m n (ρ n)) atTop (𝓝 0) := by
  have hle_ρ : ∀ᶠ n in atTop, rhoEndpoint m n ω ≤ ρ n := by
    filter_upwards [hρ] with n hn
    rw [rhoEndpoint_def]
    linarith [div_le_div_of_nonneg_right (min_le_left (ω n) (Real.log (n : ℝ)))
      (sq_nonneg (Real.log (n : ℝ)))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_highWeightPart_rhoEndpoint_zero hm hω)
    (Filter.Eventually.of_forall fun n ↦ highWeightPart_nonneg m n (ρ n)) ?_
  filter_upwards [eventually_rhoEndpoint_pos m hω, hle_ρ] with n hpos hle
  exact highWeightPart_antitone_on hpos hle

end HighWeightVanishing

/-! ### 2. Endpoint Synthesis at $\rho_0(n)$ and Proposition 3.3 -/

section SynthesisAndMainProposition

/-- **Endpoint Weighted Permutation Sum Synthesis**: for $m \ge 2$ and $\omega(n) \to \infty$,
the normalized weighted permutation sum $S_n(\rho_0(n))$ at the truncated supercritical endpoint
$\rho_0(n) = R_n + \min(\omega(n), \log n) / (\log n)^2$ converges to $1$. -/
theorem tendsto_normalizedPermSum_rhoEndpoint_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n ↦ normalizedPermSum m n (rhoEndpoint m n ω)) atTop (𝓝 1) := by
  have hupper :
      Tendsto
        (fun n ↦
          Real.exp ((m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / rhoEndpoint m n ω) +
            highWeightPart m n (rhoEndpoint m n ω))
        atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_exp_smallWeightK0_one hm hω).add (tendsto_highWeightPart_rhoEndpoint_zero hm hω)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_rhoEndpoint_pos m hω] with n hρ
    exact one_le_normalizedPermSum hρ
  · filter_upwards [eventually_rhoEndpoint_pos m hω] with n hρ
    rw [normalizedPermSum_eq_lowWeightPart_add_highWeightPart]
    exact add_le_add (lowWeightPart_le_exp hρ) le_rfl

/-- At the truncated endpoint $\rho_0(n)$, the low-weight contribution $S_n^{\le K_0}(\rho_0(n))$
concentrates at $1 + o(1)$. -/
theorem tendsto_lowWeightPart_rhoEndpoint_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n ↦ lowWeightPart m n (rhoEndpoint m n ω)) atTop (𝓝 1) := by
  have hsub :
      Tendsto
        (fun n ↦ normalizedPermSum m n (rhoEndpoint m n ω) -
          highWeightPart m n (rhoEndpoint m n ω))
        atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_normalizedPermSum_rhoEndpoint_one hm hω).sub
        (tendsto_highWeightPart_rhoEndpoint_zero hm hω)
  refine hsub.congr fun n ↦ ?_
  rw [normalizedPermSum_eq_lowWeightPart_add_highWeightPart, add_sub_cancel_right]

/-- **Decoupled Weighted Permutation Sum (Normalized Form)**: for fixed $m \ge 2$, any function
$\omega : \mathbb{N} \to \mathbb{R}$ with $\omega(n) \to \infty$, and any scale sequence
$\rho : \mathbb{N} \to \mathbb{R}$ eventually satisfying
$\rho(n) \ge R_n + \omega(n) / (\log n)^2$, the normalized weighted permutation sum $S_n(\rho(n))$
converges to $1$. -/
theorem tendsto_normalizedPermSum_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n in atTop, entropyThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ ρ n) :
    Tendsto (fun n ↦ normalizedPermSum m n (ρ n)) atTop (𝓝 1) :=
  tendsto_normalizedPermSum_of_rhoEndpoint hω
    (tendsto_normalizedPermSum_rhoEndpoint_one hm hω) hρ

/-- For any supercritical scale $\rho(n) \ge R_n + \omega(n) / (\log n)^2$ with $m \ge 2$ and
$\omega(n) \to \infty$, the low-weight contribution $S_n^{\le K_0}(\rho(n))$ converges to $1$. -/
theorem tendsto_lowWeightPart_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n in atTop, entropyThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ ρ n) :
    Tendsto (fun n ↦ lowWeightPart m n (ρ n)) atTop (𝓝 1) := by
  have hsub :
      Tendsto (fun n ↦ normalizedPermSum m n (ρ n) - highWeightPart m n (ρ n)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_normalizedPermSum_one hm hω hρ).sub (tendsto_highWeightPart_zero hm hω hρ)
  refine hsub.congr fun n ↦ ?_
  rw [normalizedPermSum_eq_lowWeightPart_add_highWeightPart, add_sub_cancel_right]

/-- **Decoupled Weighted Permutation Sum (Unnormalized Ratio Form)**: for fixed $m \ge 2$,
$\omega(n) \to \infty$, and $\rho(n) \ge R_n + \omega(n) / (\log n)^2$ eventually,
$$\frac{1}{(n!)^m} \sum_{\pi \in \mathfrak{S}_n^m}
  \exp\!\left(\frac{\mathrm{wt}(\pi)}{\rho(n)}\right) \longrightarrow 1 \quad (n \to \infty),$$
i.e. $\sum_{\pi \in \mathfrak{S}_n^m} \exp(\mathrm{wt}(\pi)/\rho(n)) = (n!)^m (1 + o(1))$. -/
theorem tendsto_sum_exp_totalWeight_div_pow_factorial_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n in atTop, entropyThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ ρ n) :
    Tendsto
      (fun n ↦
        (∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ n)) /
          ((n.factorial : ℝ) ^ m))
      atTop (𝓝 1) := by
  simpa only [normalizedPermSum_eq_sum_div] using tendsto_normalizedPermSum_one hm hω hρ

/-- Shifted-palette specialization $S_n(r(n) - c_m) \to 1$ whenever $m \ge 2$,
$\omega(n) \to \infty$, and $r(n) \ge R_n + c_m + \omega(n) / (\log n)^2$ eventually. -/
theorem tendsto_normalizedPermSum_sub_thresholdConst_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ r n) :
    Tendsto (fun n ↦ normalizedPermSum m n (r n - thresholdConst m)) atTop (𝓝 1) := by
  refine tendsto_normalizedPermSum_one hm hω ?_
  filter_upwards [hr] with n hn
  rw [criticalThreshold_def] at hn
  linarith

/-- Unnormalized shifted-palette ratio specialization
$\left(\sum_{\pi \in \mathfrak{S}_n^m} \exp(\mathrm{wt}(\pi) / (r(n) - c_m))\right) / (n!)^m \to 1$
whenever $m \ge 2$, $\omega(n) \to \infty$, and $r(n) \ge r_0(n) + \omega(n) / (\log n)^2$
eventually. -/
theorem tendsto_sum_exp_totalWeight_sub_thresholdConst_div_pow_factorial_one {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ r n) :
    Tendsto
      (fun n ↦
        (∑ π : Fin m → Equiv.Perm (Fin n),
          Real.exp ((totalWeight π : ℝ) / (r n - thresholdConst m))) /
          ((n.factorial : ℝ) ^ m))
      atTop (𝓝 1) := by
  simpa only [normalizedPermSum_eq_sum_div] using
    tendsto_normalizedPermSum_sub_thresholdConst_one hm hω hr

end SynthesisAndMainProposition

/-! ### 3. Strict Positivity, Concrete Small-$(m, n)$ Formulas, and Non-Vacuity Witnesses -/

section ConcreteEvaluations

/-- For every $m \ge 2$, $n \ge 2$, and $\rho > 0$, the identity stacking has strictly positive
collision weight $\binom{m}{2}\binom{n}{2} > 0$, so `1 < normalizedPermSum m n ρ`. -/
theorem one_lt_normalizedPermSum {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    1 < normalizedPermSum m n ρ := by
  have hpow_pos : (0 : ℝ) < (n.factorial : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) m
  have hwt_pos : 0 < totalWeight (idStacking m n) := by
    rw [totalWeight_idStacking]
    exact Nat.mul_pos (Nat.choose_pos hm) (edgeCount_pos hn)
  have hid_gt : 1 < Real.exp ((totalWeight (idStacking m n) : ℝ) / ρ) :=
    Real.one_lt_exp_iff.mpr (div_pos (Nat.cast_pos.mpr hwt_pos) hρ)
  have hsum_gt :
      (∑ _π : Fin m → Equiv.Perm (Fin n), (1 : ℝ)) <
        ∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ) := by
    refine Finset.sum_lt_sum
      (fun π _ ↦ Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hρ.le))
      ⟨idStacking m n, Finset.mem_univ _, hid_gt⟩
  rw [Finset.sum_const, Finset.card_univ, card_stacking, nsmul_eq_mul, mul_one,
    Nat.cast_pow] at hsum_gt
  rw [normalizedPermSum_def]
  calc
    (1 : ℝ) = ((n.factorial : ℝ) ^ m)⁻¹ * ((n.factorial : ℝ) ^ m) :=
      (inv_mul_cancel₀ hpow_pos.ne').symm
    _ < ((n.factorial : ℝ) ^ m)⁻¹ *
          ∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ) :=
      mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hpow_pos)

/-- For $m = 2$ layers, `totalWeight π` reduces to the single pairwise overlap
`pairWeight π 0 1`. -/
theorem totalWeight_two {n : ℕ} (π : Fin 2 → Equiv.Perm (Fin n)) :
    totalWeight π = pairWeight π 0 1 := by
  rw [totalWeight_eq_sum_lt, Fin.sum_univ_two]
  have h0 : (Finset.univ.filter ((0 : Fin 2) < ·)) = {1} := by decide
  have h1 : (Finset.univ.filter ((1 : Fin 2) < ·)) = ∅ := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]

/-- For $m = 2$ layers, group translation invariance reduces `normalizedPermSum 2 n ρ` to the
single-permutation average $\frac{1}{n!} \sum_{\tau \in \mathfrak{S}_n} \exp(q(\tau) / \rho)$. -/
theorem normalizedPermSum_two (n : ℕ) (ρ : ℝ) :
    normalizedPermSum 2 n ρ =
      (n.factorial : ℝ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin n), Real.exp ((τ.fixedPairCount : ℝ) / ρ) := by
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let e : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ≃ (Fin 2 → Equiv.Perm (Fin n)) :=
    { toFun := fun p ↦ ![p.1, p.1 * p.2]
      invFun := fun π ↦ (π 0, (π 0)⁻¹ * π 1)
      left_inv := fun p ↦ by simp
      right_inv := fun π ↦ by
        ext i
        fin_cases i <;> simp }
  have hwt : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      totalWeight (e p) = p.2.fixedPairCount := fun p ↦ by
    rw [totalWeight_two, pairWeight_def, relPerm_def]
    simp [e]
  rw [normalizedPermSum_def, ← Equiv.sum_comp e]
  simp_rw [hwt]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    sq, mul_inv, mul_assoc, inv_mul_cancel_left₀ hfact_ne]

/-- Every permutation of `Fin 2` fixes the unique unordered vertex pair `{0, 1}` setwise. -/
theorem fixedPairCount_perm_fin_two (τ : Equiv.Perm (Fin 2)) : τ.fixedPairCount = 1 := by
  revert τ
  decide

/-- Every $2$-layer stacking on $2$ vertices has total collision weight identically equal to $1$. -/
theorem totalWeight_two_two (π : Fin 2 → Equiv.Perm (Fin 2)) : totalWeight π = 1 := by
  rw [totalWeight_two, pairWeight_def]
  exact fixedPairCount_perm_fin_two _

/-- Exact closed-form evaluation $S_2(\rho)\big|_{m=2} = \exp(1 / \rho)$ for $(m, n) = (2, 2)$ and
all $\rho \in \mathbb{R}$. -/
theorem normalizedPermSum_two_two (ρ : ℝ) :
    normalizedPermSum 2 2 ρ = Real.exp (1 / ρ) := by
  rw [normalizedPermSum_two]
  simp_rw [fixedPairCount_perm_fin_two, Nat.cast_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by norm_num)]

/-- Strict non-degeneracy `1 < normalizedPermSum 2 2 ρ` for every $\rho > 0$. -/
theorem one_lt_normalizedPermSum_two_two {ρ : ℝ} (hρ : 0 < ρ) :
    1 < normalizedPermSum 2 2 ρ := by
  rw [normalizedPermSum_two_two]
  exact Real.one_lt_exp_iff.mpr (one_div_pos.mpr hρ)

/-- Explicit numerical check `1 < normalizedPermSum 2 2 1` at $(m, n, \rho) = (2, 2, 1)$. -/
theorem one_lt_normalizedPermSum_two_two_one : 1 < normalizedPermSum 2 2 1 :=
  one_lt_normalizedPermSum_two_two zero_lt_one

/-- Exact closed-form evaluation
$S_3(\rho)\big|_{m=2} = \frac{2 + 3 \exp(1 / \rho) + \exp(3 / \rho)}{6}$ on $\mathfrak{S}_3$
(reflecting $2$ three-cycles with $q = 0$, $3$ transpositions with $q = 1$, and $1$ identity with
$q = 3$). -/
theorem normalizedPermSum_two_three (ρ : ℝ) :
    normalizedPermSum 2 3 ρ = (2 + 3 * Real.exp (1 / ρ) + Real.exp (3 / ρ)) / 6 := by
  rw [normalizedPermSum_two]
  let S : Finset ℕ := {0, 1, 3}
  have hmaps : Set.MapsTo Equiv.Perm.fixedPairCount
      ((Finset.univ : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) (S : Set ℕ) := by
    intro τ _
    refine Finset.mem_coe.mpr ?_
    change τ.fixedPairCount ∈ ({0, 1, 3} : Finset ℕ)
    revert τ
    decide
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hconst : ∀ q ∈ S,
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.fixedPairCount = q),
          Real.exp ((τ.fixedPairCount : ℝ) / ρ)) =
        ((Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.fixedPairCount = q)).card : ℝ) *
          Real.exp ((q : ℝ) / ρ) := fun q _ ↦ by
    have hq : ∀ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.fixedPairCount = q),
        Real.exp ((τ.fixedPairCount : ℝ) / ρ) = Real.exp ((q : ℝ) / ρ) :=
      fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hconst]
  have hc0 :
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.fixedPairCount = 0)).card = 2 := by
    decide
  have hc1 :
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.fixedPairCount = 1)).card = 3 := by
    decide
  have hc3 :
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.fixedPairCount = 3)).card = 1 := by
    decide
  have hexpand : S = insert 0 (insert 1 {3}) := rfl
  rw [hexpand, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hc0, hc1, hc3, show (3 : ℕ).factorial = 6 by decide]
  push_cast
  rw [zero_div, Real.exp_zero]
  ring

/-- Joint hypothesis and conclusion witness for the supercritical weighted permutation sum: for
every $m \ge 2$, the explicit choices $\omega(n) = n$ and
$\rho(n) = R_n + n / (\log n)^2$ satisfy $\omega(n) \to \infty$,
$\rho(n) \ge R_n + \omega(n) / (\log n)^2$, and $S_n(\rho(n)) \to 1$. -/
theorem exists_supercritical_rho_tendsto_normalizedPermSum_one {m : ℕ} (hm : 2 ≤ m) :
    ∃ ω ρ : ℕ → ℝ,
      Tendsto ω atTop atTop ∧
        (∀ᶠ n in atTop, entropyThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ ρ n) ∧
        Tendsto (fun n ↦ normalizedPermSum m n (ρ n)) atTop (𝓝 1) := by
  refine ⟨fun n : ℕ ↦ (n : ℝ),
    fun n : ℕ ↦ entropyThreshold m n + (n : ℝ) / (Real.log (n : ℝ)) ^ 2,
    tendsto_natCast_atTop_atTop, Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
  exact tendsto_normalizedPermSum_one hm tendsto_natCast_atTop_atTop
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)

end ConcreteEvaluations

end Papers.arxiv_2606_31376

end
