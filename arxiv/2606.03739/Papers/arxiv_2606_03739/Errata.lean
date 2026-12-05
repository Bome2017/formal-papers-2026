module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justice Owusu Agyemang, Jerry John Kponyo,
   Kwame Opuni-Boachie Obour Agyekum, Francisca Adoma Acheampong, Kwame Agyeman-Prempeh Agyekum,
   James Dzisi Gadze, "Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in
   LLM Pipelines", arXiv:2606.03739 (v1), https://arxiv.org/abs/2606.03739v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03739.Energy
public import Papers.arxiv_2606_03739.Bounds

/-!
# Compiling Counterexamples for Statement Discrepancies in arXiv:2606.03739v1

Formal counterexamples on genuine mathematical objects satisfying all standing assumptions of
Agyemang, Kponyo, Obour Agyekum, Acheampong, Agyekum, and Gadze, *Entropy Gate: Entropy
Quenching for Near-Lossless Token Compression in LLM Pipelines* (`arXiv:2606.03739v1`),
documenting eight statement discrepancies in the compiled source preprint.

## Main declarations

- `Papers.arxiv_2606_03739.erratum_termination_unbounded_counterexample`: unbounded step
  index in the Termination Guarantee when $\theta \le \max_i E_i / \sum_i E_i$.
- `Papers.arxiv_2606_03739.erratum_compression_bound_tokenCount_counterexample`: correlated-token
  counterexample to reading the Compression Ratio Bound as a token-count ratio $1 - k / n$.
- `Papers.arxiv_2606_03739.erratum_optimal_alpha_counterexample` and
  `Papers.arxiv_2606_03739.erratum_optimal_alpha_tie_counterexample`: counterexamples to the
  Optimal Quenching Rate upper bound for strictly separated and tied adjacent token energies.
- `Papers.arxiv_2606_03739.erratum_boltzmann_convergence_counterexample`: counterexample to the
  unnormalized Boltzmann-Deterministic Convergence claim and the inverted ratio limit sign.
- `Papers.arxiv_2606_03739.erratum_combined_bound_counterexample`: algebraic identity and
  lower-endpoint range discrepancies in the Combined Memory-Compression Bound.
- `Papers.arxiv_2606_03739.erratum_agentic_fidelity_counterexample`: numerical evaluation
  discrepancy in the Agentic Fidelity Requirement at $M = 30$ and $\varepsilon = 0.05$.
- `Papers.arxiv_2606_03739.literalTurnInitialTemp`,
  `Papers.arxiv_2606_03739.literalTurnInitialTemp_def`, and
  `Papers.arxiv_2606_03739.erratum_structural_multi_turn_counterexample`: inverted turn-decay
  exponent sign in the Structural Multi-Turn Compression formula.
- `Papers.arxiv_2606_03739.erratum_min_threshold_counterexample`: reversed inequality direction
  and ceiling value ($29$ vs.\ $28$) in the Minimum Compression Threshold.

## Source correspondence

In `arXiv:2606.03739v1`:
- Termination Guarantee (`\mathrm{cor:termination}`):
  `erratum_termination_unbounded_counterexample`.
- Compression Ratio Bound (`\mathrm{thm:compression-bound}`):
  `erratum_compression_bound_tokenCount_counterexample`.
- Optimal Quenching Rate (`\mathrm{thm:optimal-alpha}`):
  `erratum_optimal_alpha_counterexample`, `erratum_optimal_alpha_tie_counterexample`.
- Boltzmann-Deterministic Convergence (`\mathrm{thm:boltzmann-convergence}` and Appendix proof):
  `erratum_boltzmann_convergence_counterexample`.
- Combined Memory-Compression Bound (`\mathrm{thm:combined-bound}`):
  `erratum_combined_bound_counterexample`.
- Agentic Fidelity Requirement (`\mathrm{thm:agentic-fidelity}`):
  `erratum_agentic_fidelity_counterexample`.
- Structural Multi-Turn Compression (`\mathrm{thm:structural-multi-turn}`):
  `literalTurnInitialTemp`, `literalTurnInitialTemp_def`,
  `erratum_structural_multi_turn_counterexample`.
- Minimum Compression Threshold (`\mathrm{thm:min-threshold}`) and Empirical Threshold Values
  (`\mathrm{cor:threshold-values}`):
  `erratum_min_threshold_counterexample`.

## Formalization Notes

1. Unbounded Termination Guarantee (`\mathrm{cor:termination}`): because
   $k(\tau) = \lceil n \cdot T(\tau) / T_0 \rceil \ge 1$ for every $\tau \in \mathbb{N}$ when
   $n \ge 1$ and $T(\tau) > 0$, the similarity $S_E$ never drops below
   $\max_i E_i / \sum_i E_i$; hence no largest $\tau \in \mathbb{N}$ exists when
   $\theta \le \max_i E_i / \sum_i E_i$ (verified on $E = [9, 1]$, $T_0 = 1$, $\alpha = 0.3$,
   $\theta = 0.85$ in `erratum_termination_unbounded_counterexample`).
2. Compression Ratio Bound (`\mathrm{thm:compression-bound}`) read as token count: for correlated
   tokens, projecting onto a subset of coordinates can preserve full task mutual information
   $I(T; X_\iota) = I(T; X) = H(X) > 0$ so $1 - I(T; X)/H(X) = 0$ while token-count compression
   is $1 - 1/2 = 1/2 > 0$ (verified on `diagonalBoolMeasure` in
   `erratum_compression_bound_tokenCount_counterexample`).
3. Optimal Quenching Rate (`\mathrm{thm:optimal-alpha}`): the bound
   $\alpha^* \le T_0(1 - \theta)/(\theta \Delta E_{\min})$ fails both when $\Delta E_{\min} > 0$
   (on $E = [0.1, 0.4, 0.9]$, $\theta = 0.85$, where the bound is $10/17 < 1$ yet $\alpha = 1$
   attains similarity $13/14 \ge 0.85$ in $2$ tokens while any $\le 1$-token subset attains at
   most $9/14 < 0.85$) and when adjacent energies tie or nearly tie
   ($E_\varepsilon = [0.2, 0.2 + \varepsilon, 0.9]$), verified in
   `erratum_optimal_alpha_counterexample` and `erratum_optimal_alpha_tie_counterexample`.
4. Boltzmann-Deterministic Convergence (`\mathrm{thm:boltzmann-convergence}` and Appendix):
   for $E_1 > E_2 > 0$ and $k_B > 0$, $p_1(T)/p_2(T) = \exp(-(E_1 - E_2)/(k_B T)) \to 0$ (not
   $\infty$) as $T \to 0^+$, and unnormalized $p_i(T) = \exp(-E_i / (k_B T)) \to 0$ concentrates
   mass on the empty surviving set (verified in `erratum_boltzmann_convergence_counterexample`).
5. Combined Memory-Compression Bound (`\mathrm{thm:combined-bound}`):
   $1 - (1 - p(1 - r))(1 - \mathrm{CR}) = p(1 - r) + (1 - p(1 - r))\mathrm{CR}$ differs from
   $p(1 - r) + (1 - p)\mathrm{CR}$ by $p r\,\mathrm{CR}$ (e.g.\ $0.625 \ne 0.5$ at
   $p = r = \mathrm{CR} = 0.5$), and at the lower range endpoint $(p, r, \mathrm{CR}) =
   (0.7, 0.01, 0.4)$ both expressions equal $0.813 < 0.88$ and $0.8158 < 0.88$
   (`erratum_combined_bound_counterexample`).
6. Agentic Fidelity Requirement (`\mathrm{thm:agentic-fidelity}`): at $M = 30$ and
   $\varepsilon = 0.05$, $1 - 0.05 / \log 30 \approx 0.9853 > 0.88$
   (`erratum_agentic_fidelity_counterexample`).
7. Structural Multi-Turn Compression (`\mathrm{thm:structural-multi-turn}`): the exponent
   $\max(0, i - (T - P))$ vanishes for older turns $i < T - P$ (giving full temperature $T_0$)
   and grows for recent turns $i \ge T - P$ (giving decayed temperature $0.7 T_0$ at $i = 6$,
   $T = 7$, $P = 2$, $\gamma = 0.7$), verified in `erratum_structural_multi_turn_counterexample`.
8. Minimum Compression Threshold (`\mathrm{thm:min-threshold}`, `\mathrm{cor:threshold-values}`):
   at $c = 0.8$ and $\theta = 0.85$, $\lceil c^2/(1-\theta)^2 \rceil = 29 \ne 28$, and
   $c / \sqrt{n}$ decreases with $n$ so at $n = 1 < 28 < 29$ one has
   $0.8 / \sqrt{1} = 0.8 > 0.15 = 1 - 0.85$ (`erratum_min_threshold_counterexample`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2606_03739

/-! ### Helper Lemmas for Finite Top-K Selection and Boltzmann Limits -/

private lemma zero_mem_topKIndices_fin2 {E : Fin 2 → ℝ} (h01 : E 1 < E 0)
    {k : ℕ} (hk : 1 ≤ k) : (0 : Fin 2) ∈ topKIndices E k := by
  have hsub : ({0} : Finset (Fin 2)) ⊆ topKIndices E k := by
    refine topKIndices_preserves_frozen E {0} (fun i hi j hj ↦ ?_) (by simpa using hk)
    rw [Finset.mem_singleton] at hi hj
    subst hi
    fin_cases j
    · exact absurd rfl hj
    · exact h01
  exact hsub (Finset.mem_singleton_self 0)

private lemma topKIndices_eq_of_strict_gt {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (hkn : k ≤ n) (hgt : ∀ i ∈ S, ∀ j ∉ S, E j < E i) :
    topKIndices E k = S := by
  have hsub : S ⊆ topKIndices E k := topKIndices_preserves_frozen E S hgt hk.le
  have hcard : (topKIndices E k).card ≤ S.card := by
    rw [topKIndices_card, min_eq_left hkn, hk]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma tendsto_boltzmannWeight_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℝ ↦ boltzmannWeight 1 T c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp : (fun T : ℝ ↦ boltzmannWeight 1 T c) = fun T : ℝ ↦ Real.exp (-c * T⁻¹) := by
    ext T
    rw [boltzmannWeight_def]
    congr 1
    ring
  rw [hexp]
  exact Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc) tendsto_inv_nhdsGT_zero)

/-! ### 1. Unbounded Termination Guarantee -/

/-- **Counterexample to Unbounded Termination Guarantee**: on `E = ![9, 1]` with `T₀ = 1`,
`α = 0.3`, and `θ = 0.85`, every quenching step `τ : ℕ` selects `k ≥ 1` tokens and achieves
energy-weighted similarity at least `0.9 ≥ θ`, so no largest `τ : ℕ` exists. -/
theorem erratum_termination_unbounded_counterexample :
    let E : Fin 2 → ℝ := ![9, 1]
    let T₀ : ℝ := 1
    let α : ℝ := 0.3
    let θ : ℝ := 0.85
    (∀ τ : ℕ,
      let k := Nat.ceil ((2 : ℝ) * ((T₀ / (1 + α * (τ : ℝ))) / T₀))
      1 ≤ k ∧
        (0.9 : ℝ) ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 2, E i) ∧
        θ ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 2, E i)) ∧
      ¬ ∃ τ_max : ℕ, ∀ τ : ℕ,
        let k := Nat.ceil ((2 : ℝ) * ((T₀ / (1 + α * (τ : ℝ))) / T₀))
        θ ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 2, E i) → τ ≤ τ_max := by
  intro E T₀ α θ
  have hE_nonneg : ∀ i : Fin 2, 0 ≤ E i := fun i ↦ by fin_cases i <;> norm_num [E]
  have hE_sum : ∑ i : Fin 2, E i = 10 := by
    simp only [Fin.sum_univ_two, E, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hstep : ∀ τ : ℕ,
      let k := Nat.ceil ((2 : ℝ) * ((T₀ / (1 + α * (τ : ℝ))) / T₀))
      1 ≤ k ∧
        (0.9 : ℝ) ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 2, E i) ∧
        θ ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 2, E i) := by
    intro τ k
    have harg_pos : (0 : ℝ) < (2 : ℝ) * ((T₀ / (1 + α * (τ : ℝ))) / T₀) := by positivity
    have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr harg_pos
    have h0_mem : (0 : Fin 2) ∈ topKIndices E k :=
      zero_mem_topKIndices_fin2 (by norm_num [E]) hk_pos
    have hsum_ge : (9 : ℝ) ≤ ∑ i ∈ topKIndices E k, E i := by
      have hsingle := Finset.single_le_sum (fun i _ ↦ hE_nonneg i) h0_mem
      have hE0 : E 0 = 9 := by norm_num [E]
      linarith
    have hratio_ge : (0.9 : ℝ) ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 2, E i) := by
      rw [hE_sum, le_div_iff₀ (by norm_num)]
      linarith
    exact ⟨hk_pos, hratio_ge, by linarith⟩
  refine ⟨hstep, ?_⟩
  rintro ⟨τ_max, hmax⟩
  have hle : τ_max + 1 ≤ τ_max := hmax (τ_max + 1) (hstep (τ_max + 1)).2.2
  omega

/-! ### 2. Compression Ratio Bound Read as Token Count -/

/-- **Counterexample to Token-Count Compression Bound for Correlated Tokens**: on `Bool × Bool`
with `diagonalBoolMeasure`, a duplicated-bit prompt `X z = ![z.1, z.1]` and task `T z = z.1`
have positive prompt entropy `H(X) > 0`, projecting to coordinate `0` preserves full task
mutual information `I(T; X_ι) = I(T; X) = H(X)`, so `1 - I(T; X) / H(X) = 0`, whereas the
token-count compression ratio is `tokenCompressionRatio 2 1 = 1 / 2 > 0`. -/
theorem erratum_compression_bound_tokenCount_counterexample :
    let P : Measure (Bool × Bool) := InformationTheory.diagonalBoolMeasure
    let X : Bool × Bool → Fin 2 → Bool := fun z _ ↦ z.1
    let T : Bool × Bool → Bool := Prod.fst
    let ι : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    0 < InformationTheory.shannonEntropyRVReal X P ∧
      (InformationTheory.mutualInfoRV T (fun ω (j : Fin 1) ↦ X ω (ι j)) P).toReal =
        (InformationTheory.mutualInfoRV T X P).toReal ∧
      1 - (InformationTheory.mutualInfoRV T X P).toReal /
        InformationTheory.shannonEntropyRVReal X P = 0 ∧
      tokenCompressionRatio 2 1 = 1 / 2 ∧
      (0 : ℝ) < tokenCompressionRatio 2 1 := by
  intro P X T ι
  let Y : Bool × Bool → Fin 1 → Bool := fun ω (j : Fin 1) ↦ X ω (ι j)
  have hX : AEMeasurable X P := Measurable.of_discrete.aemeasurable
  have hT : AEMeasurable T P := measurable_fst.aemeasurable
  have hY : AEMeasurable Y P := Measurable.of_discrete.aemeasurable
  have hHT : InformationTheory.shannonEntropyRVReal T P = Real.log 2 := by
    rw [InformationTheory.shannonEntropyRVReal_def]
    change InformationTheory.shannonEntropyReal P.fst = Real.log 2
    rw [InformationTheory.fst_diagonalBoolMeasure, InformationTheory.shannonEntropyReal_def,
      Fintype.sum_bool]
    have hhalf : ∀ b : Bool, InformationTheory.uniformBoolMeasure.real {b} = 1 / 2 := by
      intro b
      rw [Measure.real, InformationTheory.uniformBoolMeasure_singleton]
      norm_num
    rw [hhalf false, hhalf true, Real.negMulLog, one_div, Real.log_inv]
    ring
  have hHT_le_HX : InformationTheory.shannonEntropyRVReal T P ≤
      InformationTheory.shannonEntropyRVReal X P := by
    change InformationTheory.shannonEntropyRVReal ((fun x : Fin 2 → Bool ↦ x 0) ∘ X) P ≤
      InformationTheory.shannonEntropyRVReal X P
    exact InformationTheory.shannonEntropyRVReal_comp_le hX (measurable_pi_apply 0)
  have hHX_pos : 0 < InformationTheory.shannonEntropyRVReal X P := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  have hmi_eq : (InformationTheory.mutualInfoRV T Y P).toReal =
      (InformationTheory.mutualInfoRV T X P).toReal := by
    refine le_antisymm ?_ ?_
    · change (InformationTheory.mutualInfoRV T
        ((fun (x : Fin 2 → Bool) (j : Fin 1) ↦ x (ι j)) ∘ X) P).toReal ≤
        (InformationTheory.mutualInfoRV T X P).toReal
      exact mutualInfoRV_comp_le hX hT Measurable.of_discrete
    · change (InformationTheory.mutualInfoRV T
        ((fun (y : Fin 1 → Bool) (_ : Fin 2) ↦ y 0) ∘ Y) P).toReal ≤
        (InformationTheory.mutualInfoRV T Y P).toReal
      exact mutualInfoRV_comp_le hY hT Measurable.of_discrete
  have hmi_full : (InformationTheory.mutualInfoRV T X P).toReal =
      InformationTheory.shannonEntropyRVReal X P := by
    rw [InformationTheory.mutualInfoRV_comm hT hX,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hT]
    have hcond : InformationTheory.condEntropyRVReal X T P = 0 := by
      change InformationTheory.condEntropyRVReal
        ((fun (b : Bool) (_ : Fin 2) ↦ b) ∘ T) T P = 0
      exact InformationTheory.condEntropyRVReal_comp_self Measurable.of_discrete hT
    linarith
  have hcr_zero : 1 - (InformationTheory.mutualInfoRV T X P).toReal /
      InformationTheory.shannonEntropyRVReal X P = 0 := by
    rw [hmi_full, div_self hHX_pos.ne', sub_self]
  have htok : tokenCompressionRatio 2 1 = 1 / 2 := by
    rw [tokenCompressionRatio_def]
    norm_num
  exact ⟨hHX_pos, hmi_eq, hcr_zero, htok, by linarith⟩

/-! ### 3. Optimal Quenching Rate Counterexamples -/

/-- **Counterexample to Optimal Quenching Rate (Distinct Energies)**: on `E = ![0.1, 0.4, 0.9]`
(`ΔE_min = 0.3`), `T₀ = 1`, and `θ = 0.85`, the claimed bound gives `10 / 17 < 1`, whereas
`α = 1 ∈ Set.Ioc 0 1` at step `τ = 1` selects `k = 2` tokens with similarity `13 / 14 ≥ 0.85`
while any subset of cardinality at most `1` attains similarity at most `9 / 14 < 0.85`. -/
theorem erratum_optimal_alpha_counterexample :
    let E : Fin 3 → ℝ := ![0.1, 0.4, 0.9]
    let T₀ : ℝ := 1
    let θ : ℝ := 0.85
    let α : ℝ := 1
    let k := Nat.ceil ((3 : ℝ) * ((T₀ / (1 + α * (1 : ℕ))) / T₀))
    (T₀ * (1 - θ)) / (θ * 0.3) = 10 / 17 ∧
      (10 / 17 : ℝ) < 1 ∧
      α ∈ Set.Ioc (0 : ℝ) 1 ∧
      k = 2 ∧
      (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 3, E i) = 13 / 14 ∧
      θ ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 3, E i) ∧
      ∀ S : Finset (Fin 3), S.card ≤ 1 →
        (∑ i ∈ S, E i) / (∑ i : Fin 3, E i) ≤ 9 / 14 ∧ (9 / 14 : ℝ) < θ := by
  intro E T₀ θ α k
  have hk_eq : k = 2 := by
    dsimp [k, T₀, α]
    rw [Nat.ceil_eq_iff (R := ℝ) (by norm_num)]
    norm_num
  have htop2 : topKIndices E 2 = {1, 2} := by
    refine topKIndices_eq_of_strict_gt E {1, 2} 2 (by decide) (by omega) fun i hi j hj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> norm_num [E]
  have htop1 : topKIndices E 1 = {2} := by
    refine topKIndices_eq_of_strict_gt E {2} 1 (by decide) (by omega) fun i hi j hj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> norm_num [E]
  have hE_sum : ∑ i : Fin 3, E i = 1.4 := by
    simp only [Fin.sum_univ_three, E, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hsum2 : ∑ i ∈ topKIndices E k, E i = 1.3 := by
    rw [hk_eq, htop2, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [E]
  have hsum1 : ∑ i ∈ topKIndices E 1, E i = 0.9 := by
    rw [htop1, Finset.sum_singleton]
    norm_num [E]
  have hratio2 : (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 3, E i) = 13 / 14 := by
    rw [hsum2, hE_sum]
    norm_num
  have hE_nn : ∀ i : Fin 3, 0 ≤ E i := fun i ↦ by fin_cases i <;> norm_num [E]
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hk_eq, hratio2,
    by rw [hratio2]; norm_num, fun S hS ↦ ?_⟩
  have hS_le : ∑ i ∈ S, E i ≤ 0.9 :=
    (topKIndices_maximizes_sum_of_nonneg E hE_nn 1 S hS).trans_eq hsum1
  have hS_div : (∑ i ∈ S, E i) / (∑ i : Fin 3, E i) ≤ 9 / 14 := by
    rw [hE_sum, div_le_iff₀ (by norm_num)]
    linarith
  exact ⟨hS_div, by norm_num⟩

private lemma topKIndices_tie3_sums {E : Fin 3 → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h0 : E 0 = a) (h1 : E 1 = a) (h2 : E 2 = b) :
    ∑ i : Fin 3, E i = 2 * a + b ∧
      ∑ i ∈ topKIndices E 2, E i = a + b ∧
      ∀ S : Finset (Fin 3), S.card ≤ 1 → ∑ i ∈ S, E i ≤ b := by
  have hE_nn : ∀ i : Fin 3, 0 ≤ E i := fun i ↦ by
    fin_cases i <;> simp [h0, h1, h2] <;> linarith
  have hE_ge_a : ∀ i : Fin 3, a ≤ E i := fun i ↦ by
    fin_cases i <;> simp [h0, h1, h2]; linarith
  have hE_sum : ∑ i : Fin 3, E i = 2 * a + b := by
    rw [Fin.sum_univ_three, h0, h1, h2]
    ring
  have htop1 : topKIndices E 1 = {2} := by
    refine topKIndices_eq_of_strict_gt E {2} 1 (by decide) (by omega) fun i hi j hj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2] at hi hj ⊢ <;> linarith
  have hsum1 : ∑ i ∈ topKIndices E 1, E i = b := by
    rw [htop1, Finset.sum_singleton, h2]
  have hsum2_ge : a + b ≤ ∑ i ∈ topKIndices E 2, E i := by
    have hle := topKIndices_maximizes_sum E 2 ({1, 2} : Finset (Fin 3)) (by decide)
    have h12 : ∑ i ∈ ({1, 2} : Finset (Fin 3)), E i = a + b := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2]
    linarith
  have hsum2_le : ∑ i ∈ topKIndices E 2, E i ≤ a + b := by
    have hcard_lt : (topKIndices E 2).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [topKIndices_card]
      simp
    have hex : ∃ j : Fin 3, j ∉ topKIndices E 2 := by
      by_contra hall
      push Not at hall
      exact lt_irrefl _ ((Finset.eq_univ_of_forall hall) ▸ hcard_lt)
    obtain ⟨j, hj_not⟩ := hex
    have hsub_sum : ∑ i ∈ insert j (topKIndices E 2), E i ≤ ∑ i : Fin 3, E i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hE_nn i
    rw [Finset.sum_insert hj_not, hE_sum] at hsub_sum
    linarith [hE_ge_a j]
  refine ⟨hE_sum, le_antisymm hsum2_le hsum2_ge, fun S hS ↦ ?_⟩
  exact (topKIndices_maximizes_sum_of_nonneg E hE_nn 1 S hS).trans_eq hsum1

/-- **Counterexample to Optimal Quenching Rate (Tied and Near-Tied Energies)**:
(1) on `E = ![0.2, 0.2, 0.9]` with `θ = 0.80`, adjacent tokens `0` and `1` tie (`E 0 = E 1`,
zero energy gap), yet `α = 1` selects `k = 2` tokens achieving similarity `11 / 13 ≥ 0.80` while
`S.card ≤ 1` gives at most `9 / 13 < 0.80`;
(2) for every small gap `ε ∈ Set.Ioo (0 : ℝ) 0.02` on `E_ε = ![0.2, 0.2 + ε, 0.9]`, the minimum
adjacent gap is `ΔE_min = ε > 0`, the stated formula `(T₀ * (1 - θ)) / (θ * ε)` exceeds
`12 > 1` (growing unboundedly as `ε → 0⁺`), and the Appendix derivation bound
`ε / ((∑ i, E_ε i) / 3)` is less than `0.05` (vanishing as `ε → 0⁺`), whereas `α = 1` selects
`k = 2` tokens `{1, 2}` with similarity `≥ 0.80` while `S.card ≤ 1` gives `< 0.80`. -/
theorem erratum_optimal_alpha_tie_counterexample :
    let T₀ : ℝ := 1
    let α : ℝ := 1
    let k := Nat.ceil ((3 : ℝ) * ((T₀ / (1 + α * (1 : ℕ))) / T₀))
    k = 2 ∧
      α ∈ Set.Ioc (0 : ℝ) 1 ∧
      (let E : Fin 3 → ℝ := ![0.2, 0.2, 0.9]
       let θ : ℝ := 0.80
       E 0 = E 1 ∧
         (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 3, E i) = 11 / 13 ∧
         θ ≤ (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 3, E i) ∧
         ∀ S : Finset (Fin 3), S.card ≤ 1 →
           (∑ i ∈ S, E i) / (∑ i : Fin 3, E i) ≤ 9 / 13 ∧ (9 / 13 : ℝ) < θ) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 0.02,
       let E_ε : Fin 3 → ℝ := ![0.2, 0.2 + ε, 0.9]
       let θ : ℝ := 0.80
       E_ε 1 - E_ε 0 = ε ∧
         ε < E_ε 2 - E_ε 1 ∧
         (12 : ℝ) < (T₀ * (1 - θ)) / (θ * ε) ∧
         ε / ((∑ i : Fin 3, E_ε i) / 3) < 0.05 ∧
         θ ≤ (∑ i ∈ topKIndices E_ε k, E_ε i) / (∑ i : Fin 3, E_ε i) ∧
         ∀ S : Finset (Fin 3), S.card ≤ 1 →
           (∑ i ∈ S, E_ε i) / (∑ i : Fin 3, E_ε i) < θ) := by
  intro T₀ α k
  have hk_eq : k = 2 := by
    dsimp [k, T₀, α]
    rw [Nat.ceil_eq_iff (R := ℝ) (by norm_num)]
    norm_num
  refine ⟨hk_eq, ⟨by norm_num, by norm_num⟩, ?_, fun ε ⟨hε0, hε2⟩ ↦ ?_⟩
  · intro E θ
    obtain ⟨hsum, htop2, hsub1⟩ := topKIndices_tie3_sums (E := E) (a := 0.2) (b := 0.9)
      (by norm_num) (by norm_num) (by norm_num [E]) (by norm_num [E]) (by norm_num [E])
    have hratio : (∑ i ∈ topKIndices E k, E i) / (∑ i : Fin 3, E i) = 11 / 13 := by
      rw [hk_eq, htop2, hsum]
      norm_num
    refine ⟨by norm_num [E], hratio, by rw [hratio]; norm_num, fun S hS ↦ ?_⟩
    have hle : (∑ i ∈ S, E i) / (∑ i : Fin 3, E i) ≤ 9 / 13 := by
      rw [hsum, div_le_iff₀ (by norm_num)]
      linarith [hsub1 S hS]
    exact ⟨hle, by norm_num⟩
  · intro E_ε θ
    have hsum : ∑ i : Fin 3, E_ε i = 1.3 + ε := by
      rw [Fin.sum_univ_three]
      norm_num [E_ε]
      ring
    have htop2 : topKIndices E_ε 2 = {1, 2} := by
      refine topKIndices_eq_of_strict_gt E_ε {1, 2} 2 (by decide) (by omega) fun i hi j hj ↦ ?_
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> norm_num [E_ε]; linarith
    have htop1 : topKIndices E_ε 1 = {2} := by
      refine topKIndices_eq_of_strict_gt E_ε {2} 1 (by decide) (by omega) fun i hi j hj ↦ ?_
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> norm_num [E_ε]; linarith
    have hsum2 : ∑ i ∈ topKIndices E_ε k, E_ε i = 1.1 + ε := by
      rw [hk_eq, htop2, Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [E_ε]
      ring
    have hE_nn : ∀ i : Fin 3, 0 ≤ E_ε i := fun i ↦ by
      fin_cases i <;> norm_num [E_ε]; linarith
    have hgap1 : E_ε 1 - E_ε 0 = ε := by norm_num [E_ε]
    have hgap2 : ε < E_ε 2 - E_ε 1 := by norm_num [E_ε]; linarith
    have hupper : (12 : ℝ) < (T₀ * (1 - θ)) / (θ * ε) := by
      rw [lt_div_iff₀ (by positivity)]
      dsimp [T₀, θ]
      linarith
    have hlower : ε / ((∑ i : Fin 3, E_ε i) / 3) < 0.05 := by
      rw [hsum, div_lt_iff₀ (by positivity)]
      linarith
    have hsim2 : θ ≤ (∑ i ∈ topKIndices E_ε k, E_ε i) / (∑ i : Fin 3, E_ε i) := by
      rw [hsum2, hsum, le_div_iff₀ (by linarith)]
      dsimp [θ]
      linarith
    refine ⟨hgap1, hgap2, hupper, hlower, hsim2, fun S hS ↦ ?_⟩
    have hS_le : ∑ i ∈ S, E_ε i ≤ 0.9 := by
      have h1 : ∑ i ∈ topKIndices E_ε 1, E_ε i = 0.9 := by
        rw [htop1, Finset.sum_singleton]
        norm_num [E_ε]
      exact (topKIndices_maximizes_sum_of_nonneg E_ε hE_nn 1 S hS).trans_eq h1
    rw [hsum, div_lt_iff₀ (by linarith)]
    dsimp [θ]
    linarith

/-! ### 4. Boltzmann-Deterministic Convergence Counterexample -/

/-- **Counterexample to Boltzmann-Deterministic Convergence & Appendix Ratio Sign**:
(1) for `E₁ = 2 > 1 = E₂` and `kB = 1`, `boltzmannWeight 1 T 2 / boltzmannWeight 1 T 1 =
Real.exp (-1 / T) < 1` for all `T > 0` and converges to `0` (not `∞`) as `T → 0⁺`;
(2) for `n = 2`, `E = ![2, 1]`, `T₀ = 1`, `kB = 1`, and `ε = 0.4`, every `T ∈ (0, 1/2)` gives
deterministic cutoff `k = 1`, at `T = 1/10` the empty-survival probability
`(1 - Real.exp (-20)) * (1 - Real.exp (-10))` exceeds `0.4` (and converges to `1` as `T → 0⁺`),
while `∅` has symmetric difference cardinality `1 > 0.4 * 2` against every `1`-element set. -/
theorem erratum_boltzmann_convergence_counterexample :
    (∀ T : ℝ, 0 < T →
      boltzmannWeight 1 T 2 / boltzmannWeight 1 T 1 = Real.exp (-1 / T) ∧
        Real.exp (-1 / T) < 1) ∧
      Filter.Tendsto
        (fun T : ℝ ↦ boltzmannWeight 1 T 2 / boltzmannWeight 1 T 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (let E : Fin 2 → ℝ := ![2, 1]
       (∀ T ∈ Set.Ioo (0 : ℝ) (1 / 2), Nat.ceil ((2 : ℝ) * (T / 1)) = 1) ∧
         (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
         (1 - boltzmannWeight 1 (1 / 10) 2) * (1 - boltzmannWeight 1 (1 / 10) 1) =
           (1 - Real.exp (-20)) * (1 - Real.exp (-10)) ∧
         (0.4 : ℝ) < (1 - Real.exp (-20)) * (1 - Real.exp (-10)) ∧
         Filter.Tendsto
           (fun T : ℝ ↦ (1 - boltzmannWeight 1 T 2) * (1 - boltzmannWeight 1 T 1))
           (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
         (∀ S_det : Finset (Fin 2), S_det.card = 1 →
           (symmDiff (∅ : Finset (Fin 2)) S_det).card = 1 ∧
             (0.4 : ℝ) * 2 < ((symmDiff (∅ : Finset (Fin 2)) S_det).card : ℝ)) ∧
         (∀ T ∈ Set.Ioo (0 : ℝ) (1 / 2),
           let S_det := topKIndices E (Nat.ceil ((2 : ℝ) * (T / 1)))
           (symmDiff (∅ : Finset (Fin 2)) S_det).card = 1 ∧
             (0.4 : ℝ) * 2 < ((symmDiff (∅ : Finset (Fin 2)) S_det).card : ℝ))) := by
  refine ⟨fun T hT ↦ ⟨?_, ?_⟩, tendsto_boltzmannWeight_ratio_zero (by norm_num) (by norm_num), ?_⟩
  · rw [boltzmannWeight_def, boltzmannWeight_def, ← Real.exp_sub]
    congr 1
    ring
  · exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hT)
  · intro E
    have hceil : ∀ T ∈ Set.Ioo (0 : ℝ) (1 / 2), Nat.ceil ((2 : ℝ) * (T / 1)) = 1 := by
      intro T ⟨hT0, hT1⟩
      rw [Nat.ceil_eq_iff (R := ℝ) (by norm_num)]
      norm_num
      constructor <;> linarith
    have hemp_eq : (1 - boltzmannWeight 1 (1 / 10) 2) * (1 - boltzmannWeight 1 (1 / 10) 1) =
        (1 - Real.exp (-20)) * (1 - Real.exp (-10)) := by
      rw [boltzmannWeight_def, boltzmannWeight_def]
      norm_num
    have hemp_gt : (0.4 : ℝ) < (1 - Real.exp (-20)) * (1 - Real.exp (-10)) := by
      have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      have h20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
      have he10 : Real.exp (-10) ≤ 1 / 11 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h10
      have he20 : Real.exp (-20) ≤ 1 / 21 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h20
      have hm1 : (10 : ℝ) / 11 ≤ 1 - Real.exp (-10) := by linarith
      have hm2 : (20 : ℝ) / 21 ≤ 1 - Real.exp (-20) := by linarith
      nlinarith
    have hlim : Filter.Tendsto
        (fun T : ℝ ↦ (1 - boltzmannWeight 1 T 2) * (1 - boltzmannWeight 1 T 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_boltzmannWeight_zero (c := 2) (by norm_num))
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_boltzmannWeight_zero (c := 1) (by norm_num))
      simpa using h1.mul h2
    have hsymm_gen : ∀ S_det : Finset (Fin 2), S_det.card = 1 →
        (symmDiff (∅ : Finset (Fin 2)) S_det).card = 1 ∧
          (0.4 : ℝ) * 2 < ((symmDiff (∅ : Finset (Fin 2)) S_det).card : ℝ) := by
      intro S_det hcard
      simp [symmDiff_def, hcard]
      norm_num
    refine ⟨hceil, by norm_num, hemp_eq, hemp_gt, hlim, hsymm_gen, fun T hT ↦ ?_⟩
    have hcard : (topKIndices E (Nat.ceil ((2 : ℝ) * (T / 1)))).card = 1 := by
      rw [hceil T hT, topKIndices_card]
      norm_num
    exact hsymm_gen _ hcard

/-! ### 5. Combined Memory-Compression Bound Counterexample -/

/-- **Counterexample to Combined Memory-Compression Bound**: at `p = 0.5, r = 0.5, cr = 0.5`,
the multiplicative formula gives `0.625 ≠ 0.5` (the additive formula), and at the lower range
endpoint `p = 0.7, r = 0.01, cr = 0.4`, both formulas yield `0.813 < 0.88` and `0.8158 < 0.88`. -/
theorem erratum_combined_bound_counterexample :
    (let p : ℝ := 0.5
     let r : ℝ := 0.5
     let cr : ℝ := 0.5
     1 - (1 - p * (1 - r)) * (1 - cr) = 0.625 ∧
       p * (1 - r) + (1 - p) * cr = 0.5 ∧
       1 - (1 - p * (1 - r)) * (1 - cr) ≠ p * (1 - r) + (1 - p) * cr) ∧
      (let p : ℝ := 0.7
       let r : ℝ := 0.01
       let cr : ℝ := 0.4
       p * (1 - r) + (1 - p) * cr = 0.813 ∧
         p * (1 - r) + (1 - p) * cr < 0.88 ∧
         1 - (1 - p * (1 - r)) * (1 - cr) = 0.8158 ∧
         1 - (1 - p * (1 - r)) * (1 - cr) < 0.88) := by
  norm_num

/-! ### 6. Agentic Fidelity Requirement Counterexample -/

/-- **Counterexample to Agentic Fidelity Numerical Example**: at `M = 30` tools and
`ε = 0.05`, `1 - 0.05 / Real.log 30` strictly exceeds `0.88` (lying strictly between `0.95` and
`0.9875`). -/
theorem erratum_agentic_fidelity_counterexample :
    let M : ℝ := 30
    let ε : ℝ := 0.05
    (0.88 : ℝ) < 1 - ε / Real.log M ∧
      (0.95 : ℝ) < 1 - ε / Real.log M ∧
      1 - ε / Real.log M < 0.9875 := by
  intro M ε
  have hexp_lt : Real.exp 1 < 30 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog_gt : 1 < Real.log 30 := by
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlog_pos : 0 < Real.log 30 := zero_lt_one.trans hlog_gt
  have hdiv_lt : (0.05 : ℝ) / Real.log 30 < 0.05 := by
    simpa using div_lt_div_of_pos_left (by norm_num) zero_lt_one hlog_gt
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow_gt : (30 : ℝ) < Real.exp 4 := by
    calc
      (30 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog_lt : Real.log 30 < 4 := by
    simpa using Real.log_lt_log (by norm_num) hpow_gt
  have hdiv_gt : (0.05 : ℝ) / 4 < 0.05 / Real.log 30 :=
    div_lt_div_of_pos_left (by norm_num) hlog_pos hlog_lt
  dsimp [M, ε]
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### 7. Structural Multi-Turn Compression Counterexample -/

/-- Literal turn-decayed initial temperature `T₀ * max 0.05 (γ ^ (i - (T - P)))` with truncated
natural-number exponent `i - (T - P)`. -/
def literalTurnInitialTemp (T₀ γ : ℝ) (T P i : ℕ) : ℝ :=
  T₀ * max 0.05 (γ ^ (i - (T - P)))

/-- Definitional unfolding of `literalTurnInitialTemp`. -/
theorem literalTurnInitialTemp_def (T₀ γ : ℝ) (T P i : ℕ) :
    literalTurnInitialTemp T₀ γ T P i = T₀ * max 0.05 (γ ^ (i - (T - P))) :=
  rfl

/-- **Counterexample to Structural Multi-Turn Exponent Sign**: for `T = 7`, `P = 2`, `γ = 0.7`,
and `T₀ = 1`, older turn `i = 0 < 7 - 2` receives `literalTurnInitialTemp 1 0.7 7 2 0 = 1`,
whereas recent turn `i = 6 ≥ 7 - 2` receives `literalTurnInitialTemp 1 0.7 7 2 6 = 0.7 < 1`. -/
theorem erratum_structural_multi_turn_counterexample :
    let T : ℕ := 7
    let P : ℕ := 2
    let γ : ℝ := 0.7
    let T₀ : ℝ := 1
    (0 : ℕ) < T - P ∧
      literalTurnInitialTemp T₀ γ T P 0 = 1 ∧
      T - P ≤ (6 : ℕ) ∧
      literalTurnInitialTemp T₀ γ T P 6 = 0.7 ∧
      literalTurnInitialTemp T₀ γ T P 6 < literalTurnInitialTemp T₀ γ T P 0 := by
  dsimp only
  rw [literalTurnInitialTemp_def, literalTurnInitialTemp_def]
  norm_num

/-! ### 8. Minimum Compression Threshold Counterexample -/

/-- **Counterexample to Minimum Compression Threshold Direction and Ceiling**: at `c = 0.8` and
`θ = 0.85`, `minThresholdTokens 0.8 0.85 = 29` (not `28`), and at `n = 1 < 28 < 29`,
`0.8 / Real.sqrt 1 = 0.8 > 0.15 = 1 - 0.85`. -/
theorem erratum_min_threshold_counterexample :
    let c : ℝ := 0.8
    let θ : ℝ := 0.85
    minThresholdTokens c θ = 29 ∧
      minThresholdTokens c θ ≠ 28 ∧
      (1 : ℕ) < 28 ∧
      (28 : ℕ) < minThresholdTokens c θ ∧
      c / Real.sqrt (1 : ℕ) = 0.8 ∧
      1 - θ < c / Real.sqrt (1 : ℕ) := by
  intro c θ
  have hmin : minThresholdTokens c θ = 29 := threshold_values_corollary.1
  have hne : minThresholdTokens c θ ≠ 28 := by rw [hmin]; decide
  have hlt28 : (28 : ℕ) < minThresholdTokens c θ := by rw [hmin]; omega
  have hdiv : c / Real.sqrt (1 : ℕ) = 0.8 := by
    dsimp [c]
    simp
  refine ⟨hmin, hne, by omega, hlt28, hdiv, ?_⟩
  rw [hdiv]
  norm_num [θ]

end Papers.arxiv_2606_03739

end
