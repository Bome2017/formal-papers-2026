module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16233.AtomicMemoryBound
public import Papers.arxiv_2610_16233.Generalization
public import Papers.arxiv_2610_16233.RulesAndFacts

/-!
# Joint Information-Budget Bounds, Sparse Atomic Limit, Fano Counterexample, and Tightness Witness

This module combines the rules-and-facts three-term mutual-information decomposition, the uniform
Fano rule-recovery lower bound, the inverted global evaluated-CMI generalization lower bound, and
the combinatorial atomic-fact memory lower bound to establish the non-asymptotic finite-density and
sparse atomic-fact limit joint information-budget theorems (with the all-atomic-observed training
variant, a genuine-carrier Fano monotonicity counterexample above random guessing, and a tightness
witness attaining exact equality) for *Learning Rules, Memorizing Facts: An Information-Theoretic
View of Hallucination* (`arXiv:2610.16233v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.genInfoBound`, `Papers.arxiv_2610_16233.genInfoBound_def`,
  `Papers.arxiv_2610_16233.genInfoBound_zero`, `Papers.arxiv_2610_16233.genInfoBound_abs`,
  `Papers.arxiv_2610_16233.genInfoBound_nonneg`,
  `Papers.arxiv_2610_16233.genInfoBound_le_globalEvaluatedCMIReal`,
  `Papers.arxiv_2610_16233.genInfoBound_le_condMutualInfoRVReal`:
  generalization information commitment $C_{\mathrm{gen}}(N, n, \mathcal{E})$ and CMI lower bounds.
* `Papers.arxiv_2610_16233.jointInformationBudget_finiteDensity`,
  `Papers.arxiv_2610_16233.jointInformationBudget_finiteDensity_deterministic`,
  `Papers.arxiv_2610_16233.jointInformationBudget_finiteDensity_exactError`,
  `Papers.arxiv_2610_16233.jointInformationBudget_allAtomicObserved_finiteDensity`,
  `Papers.arxiv_2610_16233.jointInformationBudget_allAtomicObserved_finiteDensity_exactError`:
  non-asymptotic finite-density joint information-budget bounds at perfect atomic recall.
* `Papers.arxiv_2610_16233.jointInformationBudget_liminf`,
  `Papers.arxiv_2610_16233.jointInformationBudget_liminf_exactError`,
  `Papers.arxiv_2610_16233.jointInformationBudget`,
  `Papers.arxiv_2610_16233.jointInformationBudget_exactError`,
  `Papers.arxiv_2610_16233.jointInformationBudget_allAtomicObserved`,
  `Papers.arxiv_2610_16233.jointInformationBudget_allAtomicObserved_exactError`:
  sparse atomic-fact limit ($\rho_1 = n_1 / N_1 \to 0$) joint information-budget lower bounds.
* `Papers.arxiv_2610_16233.exists_jointInformationBudget_counterexample`,
  `Papers.arxiv_2610_16233.exists_nontrivial_jointInformationBudget_witness`:
  explicit Fano monotonicity counterexample (`N_Θ = 2`, `ε_Θ = 3 / 4 > 1 / 2`) and tightness
  witness (`N_Θ = 2`, `ε_Θ = 0`, `C = 2 * log 2`) attaining exact equality $\beta_0 \to 1 / 2$.

## Source correspondence

* `rules-and-facts.tex` (Remark 4.1 & Theorem 4.1, Lines 36–106) and
  `Appendix.tex` (Eqs. (13)–(22), Lines 480–761) in `arXiv:2610.16233v1`.

## Formalization Notes

* In Theorem 4.1 (`rules-and-facts.tex:71-97`) and Eq. (13) (`Appendix.tex:485`), when
  $\mathbb{P}(\widehat{\Theta}(W) \neq \Theta) \le \varepsilon_\Theta$ is an inequality rather than
  an equality, monotonicity of Fano's bound requires $\varepsilon_\Theta \le 1 - 1 / N_\Theta$, as
  shown on genuine carriers by `exists_jointInformationBudget_counterexample` (whereas
  `jointInformationBudget_finiteDensity_exactError`,
  `jointInformationBudget_allAtomicObserved_finiteDensity_exactError`,
  `jointInformationBudget_liminf_exactError`, `jointInformationBudget_exactError`, and
  `jointInformationBudget_allAtomicObserved_exactError` hold unconditionally at the exact error
  rate).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Generalization information commitment (`genInfoBound`) -/

section GenInfoBound

/-- Generalization information commitment
$C_{\mathrm{gen}}(N, n, \mathrm{err}) = \frac{2 n (N - n) \max\{n, N - n\}}{N^2} \mathrm{err}^2$
certified by expected generalization error $\mathrm{err}$ on an $N$-point supersample. -/
@[nolint defsWithUnderscore]
noncomputable def genInfoBound (N n : ℕ) (err : ℝ) : ℝ :=
  (2 * (n : ℝ) * ((N - n : ℕ) : ℝ) * max (n : ℝ) ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 * err ^ 2

/-- Definitional unfolding of `genInfoBound`. -/
theorem genInfoBound_def (N n : ℕ) (err : ℝ) :
    genInfoBound N n err =
      (2 * (n : ℝ) * ((N - n : ℕ) : ℝ) * max (n : ℝ) ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
        err ^ 2 := by rfl

@[simp, grind =]
theorem genInfoBound_zero (N n : ℕ) : genInfoBound N n 0 = 0 := by simp [genInfoBound_def]

@[simp, grind =]
theorem genInfoBound_abs (N n : ℕ) (err : ℝ) :
    genInfoBound N n |err| = genInfoBound N n err := by
  rw [genInfoBound_def, genInfoBound_def, sq_abs]

/-- Nonnegativity $0 \le C_{\mathrm{gen}}(N, n, \mathrm{err})$ for all $N, n \in \mathbb{N}$. -/
theorem genInfoBound_nonneg (N n : ℕ) (err : ℝ) : 0 ≤ genInfoBound N n err := by
  rw [genInfoBound_def]; positivity

/-- Lower bound on the global evaluated selector CMI $\mathrm{eCMI}^\ell_\rho(\mathcal{A})$ in terms
of `genInfoBound` for any bounded loss $\ell : W \to Z \to [0, 1]$ and uniform selector $K$. -/
theorem genInfoBound_le_globalEvaluatedCMIReal {Ω W Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z] {N n : ℕ} [Nonempty (Selector N n)]
    (hn : 1 ≤ n) (hnN : n < N) {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) {W_rv : Ω → W} {K : Ω → Selector N n}
    {Z_tilde : Ω → (Fin N → Z)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hK : AEMeasurable K P) (hZ : AEMeasurable Z_tilde P)
    (hind : K ⟂ᵢ[P] Z_tilde) (hlawK : P.map K = uniformSelectorMeasure N n) :
    genInfoBound N n (expectedGenErrorRV ℓ W_rv K Z_tilde P) ≤
      globalEvaluatedCMIReal ℓ W_rv K Z_tilde P := by
  rw [genInfoBound_def]
  exact mul_sq_expectedGenErrorRV_le_globalEvaluatedCMIReal hn hnN hℓm hℓ hW hK hZ hind hlawK

/-- Lower bound on the selector conditional mutual information $I_P(W; K \mid \widetilde{Z})$ in
terms of `genInfoBound` for any bounded loss $\ell : W \to Z \to [0, 1]$ and uniform $K$. -/
theorem genInfoBound_le_condMutualInfoRVReal {Ω W Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] [MeasurableSpace Z]
    {N n : ℕ} [Nonempty (Selector N n)] (hn : 1 ≤ n) (hnN : n < N) {ℓ : W → Z → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {K : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : AEMeasurable W_rv P) (hK : AEMeasurable K P)
    (hZ : AEMeasurable Z_tilde P) (hind : K ⟂ᵢ[P] Z_tilde)
    (hlawK : P.map K = uniformSelectorMeasure N n) :
    genInfoBound N n (expectedGenErrorRV ℓ W_rv K Z_tilde P) ≤
      condMutualInfoRVReal W_rv K Z_tilde P := by
  have hle := mul_sq_expectedGenErrorRV_le_selectorCMIReal hn hnN hℓm hℓ hW hK hZ hind hlawK
  dsimp only at hle
  rwa [← genInfoBound_def, selectorCMIReal_def, selectorCMI_def, ← condMutualInfoRVReal_def] at hle

end GenInfoBound

/-! ### 2. Non-asymptotic finite-density joint information-budget bounds -/

section FiniteDensityBudget

variable {Ω Z_ato Z W : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Z_ato] [StandardBorelSpace Z_ato] [Nonempty Z_ato]
  [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
  {N₁ n₁ N n N_Θ : ℕ} [Nonempty (Selector N n)] {P : Measure Ω} [IsProbabilityMeasure P]
  {b_pool : Fin N₁ → Z_ato} {K₁ : Ω → Selector N₁ n₁} {Θ : Ω → Fin N_Θ}
  {K : Ω → Selector N n} {W_rv : Ω → W} {J₁ : Ω → Fin N₁}
  {Γ : (Fin n₁ → Z_ato) × Fin N_Θ → (Fin N → Z)} {Θ_hat : W → Fin N_Θ}
  {ℓ : W → Z → ℝ} {q_ato : W → Z_ato → ℝ}

private lemma jointInformationBudget_core
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : n₁ < N₁) (hn : 1 ≤ n) (hnN : n < N) (hb_inj : Function.Injective b_pool)
    (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hK : Measurable K) (hW : Measurable W_rv)
    (hJ₁ : Measurable J₁) (hΓ : Measurable Γ) (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁) (hind_K₁Θ : K₁ ⟂ᵢ[P] Θ)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hind_K : K ⟂ᵢ[P] (fun ω ↦ (selectSubtuple b_pool (K₁ ω), Θ ω)))
    {C C_rule : ℝ} (hrule : C_rule ≤ (mutualInfoRV W_rv Θ P).toReal)
    (hsum_le : (mutualInfoRV W_rv Θ P).toReal +
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P +
      condMutualInfoRVReal W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P ≤ C)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J₁ : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    C_rule ≤ (mutualInfoRV W_rv Θ P).toReal ∧
      genInfoBound N n (expectedGenErrorRV ℓ W_rv K
        (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ≤
          condMutualInfoRVReal W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P ∧
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
        C - C_rule - genInfoBound N n (expectedGenErrorRV ℓ W_rv K
          (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ∧
      max 0 ((Real.exp (-(C - C_rule - genInfoBound N n (expectedGenErrorRV ℓ W_rv K
          (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P)) / (n₁ : ℝ)) -
            selectorDensity N₁ n₁) / (1 - selectorDensity N₁ n₁)) ≤
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  have : Nonempty (Selector N₁ n₁) := Selector.nonempty_of_le hn₁N₁.le
  have hB : Measurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) :=
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp hK₁
  have hZ : Measurable (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) := hΓ.comp (hB.prodMk hΘ)
  have hgen := genInfoBound_le_condMutualInfoRVReal hn hnN hℓm hℓ hW.aemeasurable hK.aemeasurable
    hZ.aemeasurable (hind_K.comp measurable_id hΓ) hK_law
  have hres : condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
      C - C_rule - genInfoBound N n (expectedGenErrorRV ℓ W_rv K
        (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) := by linarith
  exact ⟨hrule, hgen, hres, atomicFalsePositiveRate_ge_of_selectSubtuple_condMutualInfo_le hn₁
    hn₁N₁ hb_inj hW hK₁ hΘ hJ₁ hq hK₁_law hJ₁_law hind_K₁Θ hind_J₁ τ _ hrec hres⟩

/-- **Non-asymptotic finite-density joint information-budget bound** (Markov-kernel learner): under
uniform $\Theta$, rule decoding error at most $\varepsilon_\Theta \le 1 - 1 / N_\Theta$, bounded
loss $\ell \in [0, 1]$, sample budget $I_P(W; S) \le \mathrm{ofReal}(C)$, and perfect atomic recall
$\alpha_\tau = 1$, rule recovery, selector CMI, residual atomic-fact memory, and false-positive
hallucination rate $\beta_\tau$ satisfy the joint finite-density bounds. -/
theorem jointInformationBudget_finiteDensity
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : n₁ < N₁) (hn : 1 ≤ n) (hnN : n < N) (hN_Θ : 2 ≤ N_Θ)
    (hb_inj : Function.Injective b_pool) {κ : Kernel (Fin n → Z) W} [IsMarkovKernel κ]
    (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hK : Measurable K) (hW : Measurable W_rv)
    (hJ₁ : Measurable J₁) (hΓ : Measurable Γ) (hΘ_hat : Measurable Θ_hat)
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hΘ_law : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ))) (hind_K₁Θ : K₁ ⟂ᵢ[P] Θ)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hind_K : K ⟂ᵢ[P] (fun ω ↦ (selectSubtuple b_pool (K₁ ω), Θ ω)))
    (hlaw : P.map (fun ω ↦ (((selectSubtuple b_pool (K₁ ω), Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((selectSubtuple b_pool (K₁ ω), Θ ω), K ω)) ⊗ₘ
        κ.comap (fun p ↦ selectSubtuple (Γ p.1) p.2)
          (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id)))
    {ε_Θ C : ℝ} (herr : P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω} ≤ ε_Θ)
    (hε_Θ : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) (hC : 0 ≤ C)
    (hbudget : mutualInfoRV W_rv
      (fun ω ↦ selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)) P ≤ ENNReal.ofReal C)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J₁ : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV W_rv Θ P).toReal ∧
      genInfoBound N n (expectedGenErrorRV ℓ W_rv K
        (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ≤
          condMutualInfoRVReal W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P ∧
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
        C - ruleInfoBound N_Θ ε_Θ - genInfoBound N n (expectedGenErrorRV ℓ W_rv K
          (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ∧
      max 0 ((Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - genInfoBound N n
          (expectedGenErrorRV ℓ W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P)) /
            (n₁ : ℝ)) - selectorDensity N₁ n₁) / (1 - selectorDensity N₁ n₁)) ≤
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  have hB : Measurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) :=
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp hK₁
  have htot :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget).trans_eq (ENNReal.toReal_ofReal hC)
  have hdecomp := threeMI_decompositionReal hΓ hB.aemeasurable hΘ.aemeasurable hK.aemeasurable
    hW.aemeasurable hind_K hlaw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  exact jointInformationBudget_core hn₁ hn₁N₁ hn hnN hb_inj hK₁ hΘ hK hW hJ₁ hΓ hℓm hℓ hq
    hK₁_law hind_K₁Θ hK_law hind_K
    (ruleInfoBound_le_mutualInfoRV hN_Θ hW.aemeasurable hΘ.aemeasurable hΘ_hat hΘ_law herr hε_Θ)
    (by linarith) hJ₁_law hind_J₁ τ hrec

/-- **Non-asymptotic finite-density joint information-budget bound for a deterministic learner**
$W = \mathcal{A}(\widetilde{Z}_K)$. -/
theorem jointInformationBudget_finiteDensity_deterministic
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : n₁ < N₁) (hn : 1 ≤ n) (hnN : n < N) (hN_Θ : 2 ≤ N_Θ)
    (hb_inj : Function.Injective b_pool) {A : (Fin n → Z) → W}
    (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hK : Measurable K) (hJ₁ : Measurable J₁)
    (hΓ : Measurable Γ) (hA : Measurable A) (hΘ_hat : Measurable Θ_hat)
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hΘ_law : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ))) (hind_K₁Θ : K₁ ⟂ᵢ[P] Θ)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hind_K : K ⟂ᵢ[P] (fun ω ↦ (selectSubtuple b_pool (K₁ ω), Θ ω))) {ε_Θ C : ℝ}
    (herr : P.real {ω |
      Θ_hat (A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) ≠ Θ ω} ≤ ε_Θ)
    (hε_Θ : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) (hC : 0 ≤ C)
    (hbudget : mutualInfoRV
      (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)))
      (fun ω ↦ selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)) P ≤ ENNReal.ofReal C)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J₁ : J₁ ⟂ᵢ[P] (fun ω ↦
      (K₁ ω, A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)))
        (b_pool (J₁ ω))) P τ = 1) :
    ruleInfoBound N_Θ ε_Θ ≤
        (mutualInfoRV (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)))
          Θ P).toReal ∧
      genInfoBound N n (expectedGenErrorRV ℓ
        (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) K
        (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ≤
          condMutualInfoRVReal
            (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) K
            (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P ∧
      condMutualInfoRVReal
        (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)))
        (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
          C - ruleInfoBound N_Θ ε_Θ - genInfoBound N n (expectedGenErrorRV ℓ
            (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) K
            (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ∧
      max 0 ((Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - genInfoBound N n (expectedGenErrorRV ℓ
          (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) K
          (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P)) / (n₁ : ℝ)) -
            selectorDensity N₁ n₁) / (1 - selectorDensity N₁ n₁)) ≤
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)))
            (b_pool (J₁ ω))) P τ := by
  have hB : Measurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) :=
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp hK₁
  have hW : Measurable (fun ω ↦ A (selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) :=
    hA.comp (measurable_selectSubtuple.comp ((hΓ.comp (hB.prodMk hΘ)).prodMk hK))
  have htot :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget).trans_eq (ENNReal.toReal_ofReal hC)
  have hdecomp := threeMI_decompositionReal_deterministic hΓ hA hB.aemeasurable hΘ.aemeasurable
    hK.aemeasurable hind_K (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  dsimp only at hdecomp
  exact jointInformationBudget_core hn₁ hn₁N₁ hn hnN hb_inj hK₁ hΘ hK hW hJ₁ hΓ hℓm hℓ hq
    hK₁_law hind_K₁Θ hK_law hind_K
    (ruleInfoBound_le_mutualInfoRV hN_Θ hW.aemeasurable hΘ.aemeasurable hΘ_hat hΘ_law herr hε_Θ)
    (by linarith) hJ₁_law hind_J₁ τ hrec

/-- **Exact-error finite-density joint information-budget bound**: evaluating `ruleInfoBound` at the
exact rule decoding error probability $p_e = \mathbb{P}(\widehat{\Theta}(W) \neq \Theta)$ requires
no upper bound $p_e \le 1 - 1 / N_\Theta$. -/
theorem jointInformationBudget_finiteDensity_exactError
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : n₁ < N₁) (hn : 1 ≤ n) (hnN : n < N) (hN_Θ : 2 ≤ N_Θ)
    (hb_inj : Function.Injective b_pool) {κ : Kernel (Fin n → Z) W} [IsMarkovKernel κ]
    (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hK : Measurable K) (hW : Measurable W_rv)
    (hJ₁ : Measurable J₁) (hΓ : Measurable Γ) (hΘ_hat : Measurable Θ_hat)
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hΘ_law : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ))) (hind_K₁Θ : K₁ ⟂ᵢ[P] Θ)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hind_K : K ⟂ᵢ[P] (fun ω ↦ (selectSubtuple b_pool (K₁ ω), Θ ω)))
    (hlaw : P.map (fun ω ↦ (((selectSubtuple b_pool (K₁ ω), Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((selectSubtuple b_pool (K₁ ω), Θ ω), K ω)) ⊗ₘ
        κ.comap (fun p ↦ selectSubtuple (Γ p.1) p.2)
          (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbudget : mutualInfoRV W_rv
      (fun ω ↦ selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω)) P ≤ ENNReal.ofReal C)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J₁ : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) ≤ (mutualInfoRV W_rv Θ P).toReal ∧
      genInfoBound N n (expectedGenErrorRV ℓ W_rv K
        (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ≤
          condMutualInfoRVReal W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P ∧
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
        C - ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) -
          genInfoBound N n (expectedGenErrorRV ℓ W_rv K
            (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ∧
      max 0 ((Real.exp (-(C - ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) -
          genInfoBound N n (expectedGenErrorRV ℓ W_rv K
            (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P)) / (n₁ : ℝ)) -
              selectorDensity N₁ n₁) / (1 - selectorDensity N₁ n₁)) ≤
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  have hB : Measurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) :=
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp hK₁
  have htot :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget).trans_eq (ENNReal.toReal_ofReal hC)
  have hdecomp := threeMI_decompositionReal hΓ hB.aemeasurable hΘ.aemeasurable hK.aemeasurable
    hW.aemeasurable hind_K hlaw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  exact jointInformationBudget_core hn₁ hn₁N₁ hn hnN hb_inj hK₁ hΘ hK hW hJ₁ hΓ hℓm hℓ hq
    hK₁_law hind_K₁Θ hK_law hind_K
    (ruleInfoBound_errorProb_le_mutualInfoRV hN_Θ hW.aemeasurable hΘ.aemeasurable hΘ_hat hΘ_law)
    (by linarith) hJ₁_law hind_J₁ τ hrec

/-- **Non-asymptotic finite-density joint information-budget bound for the all-atomic-observed
training variant** $S_{\mathrm{full}} = (B, \widetilde{Z}_K)$ (Markov-kernel learner). -/
theorem jointInformationBudget_allAtomicObserved_finiteDensity
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : n₁ < N₁) (hn : 1 ≤ n) (hnN : n < N) (hN_Θ : 2 ≤ N_Θ)
    (hb_inj : Function.Injective b_pool)
    {κ : Kernel ((Fin n₁ → Z_ato) × (Fin n → Z)) W} [IsMarkovKernel κ]
    (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hK : Measurable K) (hW : Measurable W_rv)
    (hJ₁ : Measurable J₁) (hΓ : Measurable Γ) (hΘ_hat : Measurable Θ_hat)
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hΘ_law : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ))) (hind_K₁Θ : K₁ ⟂ᵢ[P] Θ)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hind_K : K ⟂ᵢ[P] (fun ω ↦ (selectSubtuple b_pool (K₁ ω), Θ ω)))
    (hlaw : P.map (fun ω ↦ (((selectSubtuple b_pool (K₁ ω), Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((selectSubtuple b_pool (K₁ ω), Θ ω), K ω)) ⊗ₘ
        κ.comap (fun p ↦ (p.1.1, selectSubtuple (Γ p.1) p.2))
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))))
    {ε_Θ C : ℝ} (herr : P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω} ≤ ε_Θ)
    (hε_Θ : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) (hC : 0 ≤ C)
    (hbudget : mutualInfoRV W_rv
      (fun ω ↦ (selectSubtuple b_pool (K₁ ω),
        selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) P ≤ ENNReal.ofReal C)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J₁ : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV W_rv Θ P).toReal ∧
      genInfoBound N n (expectedGenErrorRV ℓ W_rv K
        (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ≤
          condMutualInfoRVReal W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P ∧
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
        C - ruleInfoBound N_Θ ε_Θ - genInfoBound N n (expectedGenErrorRV ℓ W_rv K
          (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ∧
      max 0 ((Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - genInfoBound N n
          (expectedGenErrorRV ℓ W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P)) /
            (n₁ : ℝ)) - selectorDensity N₁ n₁) / (1 - selectorDensity N₁ n₁)) ≤
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  have : Nonempty (Fin N_Θ) := Fin.pos_iff_nonempty.mp (by omega)
  have hB : Measurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) :=
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp hK₁
  have htot :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget).trans_eq (ENNReal.toReal_ofReal hC)
  have hge := allAtomicObserved_ge_threeMIReal hΓ hB.aemeasurable hΘ.aemeasurable hK.aemeasurable
    hW.aemeasurable hind_K hlaw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  exact jointInformationBudget_core hn₁ hn₁N₁ hn hnN hb_inj hK₁ hΘ hK hW hJ₁ hΓ hℓm hℓ hq
    hK₁_law hind_K₁Θ hK_law hind_K
    (ruleInfoBound_le_mutualInfoRV hN_Θ hW.aemeasurable hΘ.aemeasurable hΘ_hat hΘ_law herr hε_Θ)
    (hge.trans htot) hJ₁_law hind_J₁ τ hrec

/-- **Exact-error finite-density joint information-budget bound for the all-atomic-observed
training variant** $S_{\mathrm{full}} = (B, \widetilde{Z}_K)$: evaluating `ruleInfoBound` at the
exact rule decoding error probability $p_e = \mathbb{P}(\widehat{\Theta}(W) \neq \Theta)$ requires
no upper bound $p_e \le 1 - 1 / N_\Theta$. -/
theorem jointInformationBudget_allAtomicObserved_finiteDensity_exactError
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : n₁ < N₁) (hn : 1 ≤ n) (hnN : n < N) (hN_Θ : 2 ≤ N_Θ)
    (hb_inj : Function.Injective b_pool)
    {κ : Kernel ((Fin n₁ → Z_ato) × (Fin n → Z)) W} [IsMarkovKernel κ]
    (hK₁ : Measurable K₁) (hΘ : Measurable Θ) (hK : Measurable K) (hW : Measurable W_rv)
    (hJ₁ : Measurable J₁) (hΓ : Measurable Γ) (hΘ_hat : Measurable Θ_hat)
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ n₁)
    (hΘ_law : P.map Θ = uniformOn (Set.univ : Set (Fin N_Θ))) (hind_K₁Θ : K₁ ⟂ᵢ[P] Θ)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hind_K : K ⟂ᵢ[P] (fun ω ↦ (selectSubtuple b_pool (K₁ ω), Θ ω)))
    (hlaw : P.map (fun ω ↦ (((selectSubtuple b_pool (K₁ ω), Θ ω), K ω), W_rv ω)) =
      (P.map fun ω ↦ ((selectSubtuple b_pool (K₁ ω), Θ ω), K ω)) ⊗ₘ
        κ.comap (fun p ↦ (p.1.1, selectSubtuple (Γ p.1) p.2))
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))))
    {C : ℝ} (hC : 0 ≤ C)
    (hbudget : mutualInfoRV W_rv
      (fun ω ↦ (selectSubtuple b_pool (K₁ ω),
        selectSubtuple (Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) (K ω))) P ≤ ENNReal.ofReal C)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J₁ : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ = 1) :
    ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) ≤ (mutualInfoRV W_rv Θ P).toReal ∧
      genInfoBound N n (expectedGenErrorRV ℓ W_rv K
        (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ≤
          condMutualInfoRVReal W_rv K (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P ∧
      condMutualInfoRVReal W_rv (fun ω ↦ selectSubtuple b_pool (K₁ ω)) Θ P ≤
        C - ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) -
          genInfoBound N n (expectedGenErrorRV ℓ W_rv K
            (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P) ∧
      max 0 ((Real.exp (-(C - ruleInfoBound N_Θ (P.real {ω | Θ_hat (W_rv ω) ≠ Θ ω}) -
          genInfoBound N n (expectedGenErrorRV ℓ W_rv K
            (fun ω ↦ Γ (selectSubtuple b_pool (K₁ ω), Θ ω)) P)) / (n₁ : ℝ)) -
              selectorDensity N₁ n₁) / (1 - selectorDensity N₁ n₁)) ≤
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
          (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P τ := by
  have : Nonempty (Fin N_Θ) := Fin.pos_iff_nonempty.mp (by omega)
  have hB : Measurable (fun ω ↦ selectSubtuple b_pool (K₁ ω)) :=
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp hK₁
  have htot :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget).trans_eq (ENNReal.toReal_ofReal hC)
  have hge := allAtomicObserved_ge_threeMIReal hΓ hB.aemeasurable hΘ.aemeasurable hK.aemeasurable
    hW.aemeasurable hind_K hlaw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  exact jointInformationBudget_core hn₁ hn₁N₁ hn hnN hb_inj hK₁ hΘ hK hW hJ₁ hΓ hℓm hℓ hq
    hK₁_law hind_K₁Θ hK_law hind_K
    (ruleInfoBound_errorProb_le_mutualInfoRV hN_Θ hW.aemeasurable hΘ.aemeasurable hΘ_hat hΘ_law)
    (hge.trans htot) hJ₁_law hind_J₁ τ hrec

end FiniteDensityBudget

/-! ### 3. Sparse atomic-fact limit theorems (`selectorDensity → 0`) -/

private lemma sparse_fpr_liminf_of_finiteDensity {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    {Z_ato W : Type*} {N₁ : ℕ → ℕ} {n₁ : ℕ} {P : ∀ t, Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (P t)] {J₁ : ∀ t, Ω t → Fin (N₁ t)}
    {K₁ : ∀ t, Ω t → Selector (N₁ t) n₁} {W_rv : ∀ t, Ω t → W} {q_ato : ℕ → W → Z_ato → ℝ}
    {b_pool : ∀ t, Fin (N₁ t) → Z_ato} {τ : ℕ → ℝ} {C C_rule C_gen : ℝ} {C_gens : ℕ → ℝ}
    (hρ₁_lim : Tendsto (fun t ↦ selectorDensity (N₁ t) n₁) atTop (𝓝 0))
    (hC_gen_lim : Tendsto C_gens atTop (𝓝 C_gen))
    (hfpr_step : ∀ t, max 0 ((Real.exp (-(C - C_rule - C_gens t) / (n₁ : ℝ)) -
        selectorDensity (N₁ t) n₁) / (1 - selectorDensity (N₁ t) n₁)) ≤
      falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
        (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) :
    Real.exp (-(C - C_rule - C_gen) / (n₁ : ℝ)) ≤
      Filter.liminf (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
        (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) atTop := by
  have hR_lim : Tendsto (fun t ↦ (C - C_rule - C_gens t) / (n₁ : ℝ)) atTop
      (𝓝 ((C - C_rule - C_gen) / (n₁ : ℝ))) :=
    (tendsto_const_nhds.sub hC_gen_lim).div_const (n₁ : ℝ)
  rw [neg_div]
  refine liminf_ge_exp_of_finiteDensityFPR
    (Eventually.of_forall fun t ↦ falsePositiveRate_mem_Icc (τ t)) hρ₁_lim hR_lim
    (Eventually.of_forall fun t ↦ ?_)
  simpa only [neg_div] using hfpr_step t

section SparseLimitBudget

variable {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
  {Z_ato Z W : Type*} [MeasurableSpace Z_ato] [StandardBorelSpace Z_ato] [Nonempty Z_ato]
  [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
  {N₁ N n : ℕ → ℕ} {n₁ N_Θ : ℕ} [∀ t, Nonempty (Selector (N t) (n t))]
  {P : ∀ t, Measure (Ω t)} [∀ t, IsProbabilityMeasure (P t)]
  {b_pool : ∀ t, Fin (N₁ t) → Z_ato} {K₁ : ∀ t, Ω t → Selector (N₁ t) n₁}
  {Θ : ∀ t, Ω t → Fin N_Θ} {K : ∀ t, Ω t → Selector (N t) (n t)}
  {W_rv : ∀ t, Ω t → W} {J₁ : ∀ t, Ω t → Fin (N₁ t)}
  {Γ : ∀ t, (Fin n₁ → Z_ato) × Fin N_Θ → (Fin (N t) → Z)}
  {Θ_hat : ℕ → W → Fin N_Θ} {ℓ : ℕ → W → Z → ℝ} {q_ato : ℕ → W → Z_ato → ℝ}

/-- **Sparse atomic-fact limit joint information-budget theorem** (`liminf` form) along a sequence
with $\rho_1(t) = n_1 / N_1(t) \to 0$, $I_{P_t}(W_t; S_t) \le \mathrm{ofReal}(C)$, rule decoding
error at most $\varepsilon_\Theta \le 1 - 1 / N_\Theta$, generalization commitment converging to
$C_{\mathrm{gen}}$, and perfect atomic recall $\alpha_{\tau_t} = 1$. -/
theorem jointInformationBudget_liminf
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : ∀ t, n₁ < N₁ t) (hn : ∀ t, 1 ≤ n t) (hnN : ∀ t, n t < N t)
    (hN_Θ : 2 ≤ N_Θ) (hb_inj : ∀ t, Function.Injective (b_pool t))
    {κ : ∀ t, Kernel (Fin (n t) → Z) W} [∀ t, IsMarkovKernel (κ t)]
    (hK₁ : ∀ t, Measurable (K₁ t)) (hΘ : ∀ t, Measurable (Θ t)) (hK : ∀ t, Measurable (K t))
    (hW : ∀ t, Measurable (W_rv t)) (hJ₁ : ∀ t, Measurable (J₁ t)) (hΓ : ∀ t, Measurable (Γ t))
    (hΘ_hat : ∀ t, Measurable (Θ_hat t)) (hℓm : ∀ t, Measurable (Function.uncurry (ℓ t)))
    (hℓ : ∀ t w z, ℓ t w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t (j : Fin (N₁ t)), Measurable fun w ↦ q_ato t w (b_pool t j))
    (hK₁_law : ∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (N₁ t) n₁)
    (hΘ_law : ∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin N_Θ)))
    (hind_K₁Θ : ∀ t, K₁ t ⟂ᵢ[P t] Θ t)
    (hK_law : ∀ t, (P t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hind_K : ∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)))
    (hlaw : ∀ t, (P t).map (fun ω ↦
        (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
      ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
        (κ t).comap (fun p ↦ selectSubtuple (Γ t p.1) p.2)
          (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id)))
    {ε_Θ C C_gen : ℝ} (herr : ∀ t, (P t).real {ω | Θ_hat t (W_rv t ω) ≠ Θ t ω} ≤ ε_Θ)
    (hε_Θ : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) (hC : 0 ≤ C)
    (hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
        ENNReal.ofReal C)
    (hJ₁_law : ∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (N₁ t))))
    (hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) (τ : ℕ → ℝ)
    (hrec : ∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t) = 1)
    (hρ₁_lim : Tendsto (fun t ↦ selectorDensity (N₁ t) n₁) atTop (𝓝 0))
    (hC_gen_lim : Tendsto (fun t ↦ genInfoBound (N t) (n t)
      (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
        (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 C_gen)) :
    (∀ t, ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) ∧
      (∀ t, genInfoBound (N t) (n t) (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ≤
        condMutualInfoRVReal (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ∧
      Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - C_gen) / (n₁ : ℝ)) ≤
        Filter.liminf (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
          (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) atTop := by
  have hstep := fun t ↦ jointInformationBudget_finiteDensity hn₁ (hn₁N₁ t) (hn t) (hnN t) hN_Θ
    (hb_inj t) (hK₁ t) (hΘ t) (hK t) (hW t) (hJ₁ t) (hΓ t) (hΘ_hat t) (hℓm t) (hℓ t) (hq t)
    (hK₁_law t) (hΘ_law t) (hind_K₁Θ t) (hK_law t) (hind_K t) (hlaw t) (herr t) hε_Θ hC
    (hbudget t) (hJ₁_law t) (hind_J₁ t) (τ t) (hrec t)
  exact ⟨fun t ↦ (hstep t).1, fun t ↦ (hstep t).2.1,
    sparse_fpr_liminf_of_finiteDensity hρ₁_lim hC_gen_lim fun t ↦ (hstep t).2.2.2⟩

/-- **Joint information-budget theorem in the sparse atomic-fact limit** (converging false-positive
rate $\beta_{\tau_t} \to \beta_\tau$): $\exp(-(C - C_{\mathrm{rule}} - C_{\mathrm{gen}}) / n_1) \le
\beta_\tau$ alongside the pointwise rule and generalization information lower bounds. -/
theorem jointInformationBudget
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : ∀ t, n₁ < N₁ t) (hn : ∀ t, 1 ≤ n t) (hnN : ∀ t, n t < N t)
    (hN_Θ : 2 ≤ N_Θ) (hb_inj : ∀ t, Function.Injective (b_pool t))
    {κ : ∀ t, Kernel (Fin (n t) → Z) W} [∀ t, IsMarkovKernel (κ t)]
    (hK₁ : ∀ t, Measurable (K₁ t)) (hΘ : ∀ t, Measurable (Θ t)) (hK : ∀ t, Measurable (K t))
    (hW : ∀ t, Measurable (W_rv t)) (hJ₁ : ∀ t, Measurable (J₁ t)) (hΓ : ∀ t, Measurable (Γ t))
    (hΘ_hat : ∀ t, Measurable (Θ_hat t)) (hℓm : ∀ t, Measurable (Function.uncurry (ℓ t)))
    (hℓ : ∀ t w z, ℓ t w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t (j : Fin (N₁ t)), Measurable fun w ↦ q_ato t w (b_pool t j))
    (hK₁_law : ∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (N₁ t) n₁)
    (hΘ_law : ∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin N_Θ)))
    (hind_K₁Θ : ∀ t, K₁ t ⟂ᵢ[P t] Θ t)
    (hK_law : ∀ t, (P t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hind_K : ∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)))
    (hlaw : ∀ t, (P t).map (fun ω ↦
        (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
      ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
        (κ t).comap (fun p ↦ selectSubtuple (Γ t p.1) p.2)
          (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id)))
    {ε_Θ C C_gen β_τ : ℝ} (herr : ∀ t, (P t).real {ω | Θ_hat t (W_rv t ω) ≠ Θ t ω} ≤ ε_Θ)
    (hε_Θ : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) (hC : 0 ≤ C)
    (hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
        ENNReal.ofReal C)
    (hJ₁_law : ∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (N₁ t))))
    (hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) (τ : ℕ → ℝ)
    (hrec : ∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t) = 1)
    (hρ₁_lim : Tendsto (fun t ↦ selectorDensity (N₁ t) n₁) atTop (𝓝 0))
    (hC_gen_lim : Tendsto (fun t ↦ genInfoBound (N t) (n t)
      (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
        (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 C_gen))
    (hβ_lim : Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) atTop (𝓝 β_τ)) :
    (∀ t, ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) ∧
      (∀ t, genInfoBound (N t) (n t) (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ≤
        condMutualInfoRVReal (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ∧
      Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - C_gen) / (n₁ : ℝ)) ≤ β_τ := by
  have hlim := jointInformationBudget_liminf hn₁ hn₁N₁ hn hnN hN_Θ hb_inj hK₁ hΘ hK hW hJ₁ hΓ
    hΘ_hat hℓm hℓ hq hK₁_law hΘ_law hind_K₁Θ hK_law hind_K hlaw herr hε_Θ hC hbudget hJ₁_law
    hind_J₁ τ hrec hρ₁_lim hC_gen_lim
  exact ⟨hlim.1, hlim.2.1, hlim.2.2.trans_eq hβ_lim.liminf_eq⟩

/-- **Joint information-budget theorem in the sparse atomic-fact limit for the all-atomic-observed
training variant** $S_{\mathrm{full}, t} = (B_t, \widetilde{Z}_{t, K_t})$. -/
theorem jointInformationBudget_allAtomicObserved
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : ∀ t, n₁ < N₁ t) (hn : ∀ t, 1 ≤ n t) (hnN : ∀ t, n t < N t)
    (hN_Θ : 2 ≤ N_Θ) (hb_inj : ∀ t, Function.Injective (b_pool t))
    {κ : ∀ t, Kernel ((Fin n₁ → Z_ato) × (Fin (n t) → Z)) W} [∀ t, IsMarkovKernel (κ t)]
    (hK₁ : ∀ t, Measurable (K₁ t)) (hΘ : ∀ t, Measurable (Θ t)) (hK : ∀ t, Measurable (K t))
    (hW : ∀ t, Measurable (W_rv t)) (hJ₁ : ∀ t, Measurable (J₁ t)) (hΓ : ∀ t, Measurable (Γ t))
    (hΘ_hat : ∀ t, Measurable (Θ_hat t)) (hℓm : ∀ t, Measurable (Function.uncurry (ℓ t)))
    (hℓ : ∀ t w z, ℓ t w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t (j : Fin (N₁ t)), Measurable fun w ↦ q_ato t w (b_pool t j))
    (hK₁_law : ∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (N₁ t) n₁)
    (hΘ_law : ∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin N_Θ)))
    (hind_K₁Θ : ∀ t, K₁ t ⟂ᵢ[P t] Θ t)
    (hK_law : ∀ t, (P t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hind_K : ∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)))
    (hlaw : ∀ t, (P t).map (fun ω ↦
        (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
      ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
        (κ t).comap (fun p ↦ (p.1.1, selectSubtuple (Γ t p.1) p.2))
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id))))
    {ε_Θ C C_gen β_τ : ℝ} (herr : ∀ t, (P t).real {ω | Θ_hat t (W_rv t ω) ≠ Θ t ω} ≤ ε_Θ)
    (hε_Θ : ε_Θ ≤ 1 - 1 / (N_Θ : ℝ)) (hC : 0 ≤ C)
    (hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω),
        selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω))) (P t) ≤
        ENNReal.ofReal C)
    (hJ₁_law : ∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (N₁ t))))
    (hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) (τ : ℕ → ℝ)
    (hrec : ∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t) = 1)
    (hρ₁_lim : Tendsto (fun t ↦ selectorDensity (N₁ t) n₁) atTop (𝓝 0))
    (hC_gen_lim : Tendsto (fun t ↦ genInfoBound (N t) (n t)
      (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
        (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 C_gen))
    (hβ_lim : Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) atTop (𝓝 β_τ)) :
    (∀ t, ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) ∧
      (∀ t, genInfoBound (N t) (n t) (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ≤
        condMutualInfoRVReal (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ∧
      Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - C_gen) / (n₁ : ℝ)) ≤ β_τ := by
  have hstep := fun t ↦ jointInformationBudget_allAtomicObserved_finiteDensity hn₁ (hn₁N₁ t)
    (hn t) (hnN t) hN_Θ (hb_inj t) (hK₁ t) (hΘ t) (hK t) (hW t) (hJ₁ t) (hΓ t) (hΘ_hat t)
    (hℓm t) (hℓ t) (hq t) (hK₁_law t) (hΘ_law t) (hind_K₁Θ t) (hK_law t) (hind_K t) (hlaw t)
    (herr t) hε_Θ hC (hbudget t) (hJ₁_law t) (hind_J₁ t) (τ t) (hrec t)
  exact ⟨fun t ↦ (hstep t).1, fun t ↦ (hstep t).2.1,
    (sparse_fpr_liminf_of_finiteDensity hρ₁_lim hC_gen_lim fun t ↦ (hstep t).2.2.2).trans_eq
      hβ_lim.liminf_eq⟩

/-- **Exact-error sparse atomic-fact limit joint information-budget theorem** (`liminf` form):
when the rule decoding error probability equals $\varepsilon_\Theta$ along the sequence, no
restriction $\varepsilon_\Theta \le 1 - 1 / N_\Theta$ is required. -/
theorem jointInformationBudget_liminf_exactError
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : ∀ t, n₁ < N₁ t) (hn : ∀ t, 1 ≤ n t) (hnN : ∀ t, n t < N t)
    (hN_Θ : 2 ≤ N_Θ) (hb_inj : ∀ t, Function.Injective (b_pool t))
    {κ : ∀ t, Kernel (Fin (n t) → Z) W} [∀ t, IsMarkovKernel (κ t)]
    (hK₁ : ∀ t, Measurable (K₁ t)) (hΘ : ∀ t, Measurable (Θ t)) (hK : ∀ t, Measurable (K t))
    (hW : ∀ t, Measurable (W_rv t)) (hJ₁ : ∀ t, Measurable (J₁ t)) (hΓ : ∀ t, Measurable (Γ t))
    (hΘ_hat : ∀ t, Measurable (Θ_hat t)) (hℓm : ∀ t, Measurable (Function.uncurry (ℓ t)))
    (hℓ : ∀ t w z, ℓ t w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t (j : Fin (N₁ t)), Measurable fun w ↦ q_ato t w (b_pool t j))
    (hK₁_law : ∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (N₁ t) n₁)
    (hΘ_law : ∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin N_Θ)))
    (hind_K₁Θ : ∀ t, K₁ t ⟂ᵢ[P t] Θ t)
    (hK_law : ∀ t, (P t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hind_K : ∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)))
    (hlaw : ∀ t, (P t).map (fun ω ↦
        (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
      ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
        (κ t).comap (fun p ↦ selectSubtuple (Γ t p.1) p.2)
          (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id)))
    {ε_Θ C C_gen : ℝ} (herr : ∀ t, (P t).real {ω | Θ_hat t (W_rv t ω) ≠ Θ t ω} = ε_Θ)
    (hC : 0 ≤ C)
    (hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
        ENNReal.ofReal C)
    (hJ₁_law : ∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (N₁ t))))
    (hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) (τ : ℕ → ℝ)
    (hrec : ∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t) = 1)
    (hρ₁_lim : Tendsto (fun t ↦ selectorDensity (N₁ t) n₁) atTop (𝓝 0))
    (hC_gen_lim : Tendsto (fun t ↦ genInfoBound (N t) (n t)
      (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
        (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 C_gen)) :
    (∀ t, ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) ∧
      (∀ t, genInfoBound (N t) (n t) (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ≤
        condMutualInfoRVReal (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ∧
      Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - C_gen) / (n₁ : ℝ)) ≤
        Filter.liminf (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
          (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) atTop := by
  have hstep := fun t ↦ jointInformationBudget_finiteDensity_exactError hn₁ (hn₁N₁ t) (hn t)
    (hnN t) hN_Θ (hb_inj t) (hK₁ t) (hΘ t) (hK t) (hW t) (hJ₁ t) (hΓ t) (hΘ_hat t) (hℓm t)
    (hℓ t) (hq t) (hK₁_law t) (hΘ_law t) (hind_K₁Θ t) (hK_law t) (hind_K t) (hlaw t) hC
    (hbudget t) (hJ₁_law t) (hind_J₁ t) (τ t) (hrec t)
  exact ⟨fun t ↦ by simpa [herr t] using (hstep t).1, fun t ↦ (hstep t).2.1,
    sparse_fpr_liminf_of_finiteDensity hρ₁_lim hC_gen_lim
      fun t ↦ by simpa [herr t] using (hstep t).2.2.2⟩

/-- **Exact-error joint information-budget theorem in the sparse atomic-fact limit** (converging
false-positive rate $\beta_{\tau_t} \to \beta_\tau$): when the rule decoding error probability
equals $\varepsilon_\Theta$, no restriction $\varepsilon_\Theta \le 1 - 1 / N_\Theta$ is
required. -/
theorem jointInformationBudget_exactError
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : ∀ t, n₁ < N₁ t) (hn : ∀ t, 1 ≤ n t) (hnN : ∀ t, n t < N t)
    (hN_Θ : 2 ≤ N_Θ) (hb_inj : ∀ t, Function.Injective (b_pool t))
    {κ : ∀ t, Kernel (Fin (n t) → Z) W} [∀ t, IsMarkovKernel (κ t)]
    (hK₁ : ∀ t, Measurable (K₁ t)) (hΘ : ∀ t, Measurable (Θ t)) (hK : ∀ t, Measurable (K t))
    (hW : ∀ t, Measurable (W_rv t)) (hJ₁ : ∀ t, Measurable (J₁ t)) (hΓ : ∀ t, Measurable (Γ t))
    (hΘ_hat : ∀ t, Measurable (Θ_hat t)) (hℓm : ∀ t, Measurable (Function.uncurry (ℓ t)))
    (hℓ : ∀ t w z, ℓ t w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t (j : Fin (N₁ t)), Measurable fun w ↦ q_ato t w (b_pool t j))
    (hK₁_law : ∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (N₁ t) n₁)
    (hΘ_law : ∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin N_Θ)))
    (hind_K₁Θ : ∀ t, K₁ t ⟂ᵢ[P t] Θ t)
    (hK_law : ∀ t, (P t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hind_K : ∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)))
    (hlaw : ∀ t, (P t).map (fun ω ↦
        (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
      ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
        (κ t).comap (fun p ↦ selectSubtuple (Γ t p.1) p.2)
          (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id)))
    {ε_Θ C C_gen β_τ : ℝ} (herr : ∀ t, (P t).real {ω | Θ_hat t (W_rv t ω) ≠ Θ t ω} = ε_Θ)
    (hC : 0 ≤ C)
    (hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
        ENNReal.ofReal C)
    (hJ₁_law : ∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (N₁ t))))
    (hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) (τ : ℕ → ℝ)
    (hrec : ∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t) = 1)
    (hρ₁_lim : Tendsto (fun t ↦ selectorDensity (N₁ t) n₁) atTop (𝓝 0))
    (hC_gen_lim : Tendsto (fun t ↦ genInfoBound (N t) (n t)
      (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
        (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 C_gen))
    (hβ_lim : Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) atTop (𝓝 β_τ)) :
    (∀ t, ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) ∧
      (∀ t, genInfoBound (N t) (n t) (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ≤
        condMutualInfoRVReal (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ∧
      Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - C_gen) / (n₁ : ℝ)) ≤ β_τ := by
  have hlim := jointInformationBudget_liminf_exactError hn₁ hn₁N₁ hn hnN hN_Θ hb_inj hK₁ hΘ hK
    hW hJ₁ hΓ hΘ_hat hℓm hℓ hq hK₁_law hΘ_law hind_K₁Θ hK_law hind_K hlaw herr hC hbudget
    hJ₁_law hind_J₁ τ hrec hρ₁_lim hC_gen_lim
  exact ⟨hlim.1, hlim.2.1, hlim.2.2.trans_eq hβ_lim.liminf_eq⟩

/-- **Exact-error joint information-budget theorem in the sparse atomic-fact limit for the
all-atomic-observed training variant** $S_{\mathrm{full}, t} = (B_t, \widetilde{Z}_{t, K_t})$:
when the rule decoding error probability equals $\varepsilon_\Theta$, no restriction
$\varepsilon_\Theta \le 1 - 1 / N_\Theta$ is required. -/
theorem jointInformationBudget_allAtomicObserved_exactError
    (hn₁ : 1 ≤ n₁) (hn₁N₁ : ∀ t, n₁ < N₁ t) (hn : ∀ t, 1 ≤ n t) (hnN : ∀ t, n t < N t)
    (hN_Θ : 2 ≤ N_Θ) (hb_inj : ∀ t, Function.Injective (b_pool t))
    {κ : ∀ t, Kernel ((Fin n₁ → Z_ato) × (Fin (n t) → Z)) W} [∀ t, IsMarkovKernel (κ t)]
    (hK₁ : ∀ t, Measurable (K₁ t)) (hΘ : ∀ t, Measurable (Θ t)) (hK : ∀ t, Measurable (K t))
    (hW : ∀ t, Measurable (W_rv t)) (hJ₁ : ∀ t, Measurable (J₁ t)) (hΓ : ∀ t, Measurable (Γ t))
    (hΘ_hat : ∀ t, Measurable (Θ_hat t)) (hℓm : ∀ t, Measurable (Function.uncurry (ℓ t)))
    (hℓ : ∀ t w z, ℓ t w z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t (j : Fin (N₁ t)), Measurable fun w ↦ q_ato t w (b_pool t j))
    (hK₁_law : ∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (N₁ t) n₁)
    (hΘ_law : ∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin N_Θ)))
    (hind_K₁Θ : ∀ t, K₁ t ⟂ᵢ[P t] Θ t)
    (hK_law : ∀ t, (P t).map (K t) = uniformSelectorMeasure (N t) (n t))
    (hind_K : ∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)))
    (hlaw : ∀ t, (P t).map (fun ω ↦
        (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
      ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
        (κ t).comap (fun p ↦ (p.1.1, selectSubtuple (Γ t p.1) p.2))
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id))))
    {ε_Θ C C_gen β_τ : ℝ} (herr : ∀ t, (P t).real {ω | Θ_hat t (W_rv t ω) ≠ Θ t ω} = ε_Θ)
    (hC : 0 ≤ C)
    (hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω),
        selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω))) (P t) ≤
        ENNReal.ofReal C)
    (hJ₁_law : ∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (N₁ t))))
    (hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) (τ : ℕ → ℝ)
    (hrec : ∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t) = 1)
    (hρ₁_lim : Tendsto (fun t ↦ selectorDensity (N₁ t) n₁) atTop (𝓝 0))
    (hC_gen_lim : Tendsto (fun t ↦ genInfoBound (N t) (n t)
      (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
        (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 C_gen))
    (hβ_lim : Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) (τ t)) atTop (𝓝 β_τ)) :
    (∀ t, ruleInfoBound N_Θ ε_Θ ≤ (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) ∧
      (∀ t, genInfoBound (N t) (n t) (expectedGenErrorRV (ℓ t) (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ≤
        condMutualInfoRVReal (W_rv t) (K t)
          (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t)) ∧
      Real.exp (-(C - ruleInfoBound N_Θ ε_Θ - C_gen) / (n₁ : ℝ)) ≤ β_τ := by
  have hstep := fun t ↦ jointInformationBudget_allAtomicObserved_finiteDensity_exactError hn₁
    (hn₁N₁ t) (hn t) (hnN t) hN_Θ (hb_inj t) (hK₁ t) (hΘ t) (hK t) (hW t) (hJ₁ t) (hΓ t)
    (hΘ_hat t) (hℓm t) (hℓ t) (hq t) (hK₁_law t) (hΘ_law t) (hind_K₁Θ t) (hK_law t) (hind_K t)
    (hlaw t) hC (hbudget t) (hJ₁_law t) (hind_J₁ t) (τ t) (hrec t)
  exact ⟨fun t ↦ by simpa [herr t] using (hstep t).1, fun t ↦ (hstep t).2.1,
    (sparse_fpr_liminf_of_finiteDensity hρ₁_lim hC_gen_lim
      fun t ↦ by simpa [herr t] using (hstep t).2.2.2).trans_eq hβ_lim.liminf_eq⟩

end SparseLimitBudget

/-! ### 4. Genuine-carrier Fano counterexample and non-degenerate tightness witness -/

section CounterexampleAndWitness

private abbrev witnessCore (N₁ : ℕ) : Type := (Selector N₁ 1 × Fin 2) × Selector 2 1
private abbrev witnessSpace (N₁ : ℕ) : Type := witnessCore N₁ × Fin N₁

private noncomputable def witnessCoreMeasure (N₁ : ℕ) : Measure (witnessCore N₁) :=
  ((uniformSelectorMeasure N₁ 1).prod (uniformOn (Set.univ : Set (Fin 2)))).prod
    (uniformSelectorMeasure 2 1)

private noncomputable def witnessMeasure (N₁ : ℕ) : Measure (witnessSpace N₁) :=
  (witnessCoreMeasure N₁).prod (uniformOn (Set.univ : Set (Fin N₁)))

private lemma isProbabilityMeasure_witnessCoreMeasure {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    IsProbabilityMeasure (witnessCoreMeasure N₁) := by
  have : IsProbabilityMeasure (uniformSelectorMeasure N₁ 1) :=
    isProbabilityMeasure_uniformSelectorMeasure hN₁
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2))) :=
    instIsProbabilityMeasure_uniformOn_univ
  have : IsProbabilityMeasure (uniformSelectorMeasure 2 1) :=
    isProbabilityMeasure_uniformSelectorMeasure (by decide)
  rw [witnessCoreMeasure]; infer_instance

private lemma isProbabilityMeasure_witnessMeasure {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    IsProbabilityMeasure (witnessMeasure N₁) := by
  have : IsProbabilityMeasure (witnessCoreMeasure N₁) := isProbabilityMeasure_witnessCoreMeasure hN₁
  have : Nonempty (Fin N₁) := Fin.pos_iff_nonempty.mp hN₁
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N₁))) :=
    instIsProbabilityMeasure_uniformOn_univ
  rw [witnessMeasure]; infer_instance

private lemma map_and_indep_of_map_eq_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g)
    (hfg : P.map (fun ω ↦ (f ω, g ω)) = μ.prod ν) :
    P.map f = μ ∧ P.map g = ν ∧ f ⟂ᵢ[P] g := by
  have h1 : P.map f = μ := by
    rw [show f = Prod.fst ∘ fun ω ↦ (f ω, g ω) from rfl,
      ← Measure.map_map measurable_fst (hf.prodMk hg), hfg]; simp [Measure.map_fst_prod]
  have h2 : P.map g = ν := by
    rw [show g = Prod.snd ∘ fun ω ↦ (f ω, g ω) from rfl,
      ← Measure.map_map measurable_snd (hf.prodMk hg), hfg]; simp [Measure.map_snd_prod]
  exact ⟨h1, h2, (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mpr
    (by rw [hfg, h1, h2])⟩

private lemma witnessMeasure_meas_and_laws {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    let P := witnessMeasure N₁
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_witnessMeasure hN₁
    Measurable (fun ω : witnessSpace N₁ ↦ ω.1.1.1) ∧
      Measurable (fun ω : witnessSpace N₁ ↦ ω.1.1.2) ∧
      Measurable (fun ω : witnessSpace N₁ ↦ ω.1.2) ∧
      Measurable (fun ω : witnessSpace N₁ ↦ ω.2) ∧
      Measurable (fun ω : witnessSpace N₁ ↦ selectSubtuple (fun j : Fin N₁ ↦ j.val) ω.1.1.1) ∧
      P.map (fun ω : witnessSpace N₁ ↦ ω.1.1.1) = uniformSelectorMeasure N₁ 1 ∧
      P.map (fun ω : witnessSpace N₁ ↦ ω.1.1.2) = uniformOn (Set.univ : Set (Fin 2)) ∧
      (fun ω : witnessSpace N₁ ↦ ω.1.1.1) ⟂ᵢ[P] (fun ω ↦ ω.1.1.2) ∧
      P.map (fun ω : witnessSpace N₁ ↦ ω.1.2) = uniformSelectorMeasure 2 1 ∧
      (fun ω : witnessSpace N₁ ↦ ω.1.2) ⟂ᵢ[P]
        (fun ω ↦ (selectSubtuple (fun j : Fin N₁ ↦ j.val) ω.1.1.1, ω.1.1.2)) ∧
      P.map (fun ω : witnessSpace N₁ ↦ ω.2) = uniformOn (Set.univ : Set (Fin N₁)) ∧
      ((fun ω : witnessSpace N₁ ↦ ω.1) ⟂ᵢ[P] (fun ω ↦ ω.2)) := by
  have : IsProbabilityMeasure (witnessCoreMeasure N₁) := isProbabilityMeasure_witnessCoreMeasure hN₁
  have : IsProbabilityMeasure (uniformSelectorMeasure N₁ 1) :=
    isProbabilityMeasure_uniformSelectorMeasure hN₁
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2))) :=
    instIsProbabilityMeasure_uniformOn_univ
  have : IsProbabilityMeasure (uniformSelectorMeasure 2 1) :=
    isProbabilityMeasure_uniformSelectorMeasure (by decide)
  have : Nonempty (Fin N₁) := Fin.pos_iff_nonempty.mp hN₁
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N₁))) :=
    instIsProbabilityMeasure_uniformOn_univ
  let P := witnessMeasure N₁
  have : IsProbabilityMeasure P := isProbabilityMeasure_witnessMeasure hN₁
  have hm11 : Measurable (fun ω : witnessSpace N₁ ↦ ω.1.1) := measurable_fst.comp measurable_fst
  have hmK₁ : Measurable (fun ω : witnessSpace N₁ ↦ ω.1.1.1) := measurable_fst.comp hm11
  have hmΘ : Measurable (fun ω : witnessSpace N₁ ↦ ω.1.1.2) := measurable_snd.comp hm11
  have hmK : Measurable (fun ω : witnessSpace N₁ ↦ ω.1.2) := measurable_snd.comp measurable_fst
  obtain ⟨hc, hJ, hiJ⟩ := map_and_indep_of_map_eq_prod (P := P) measurable_fst measurable_snd
    (by simp [P, witnessMeasure]; rfl)
  obtain ⟨h11, hK, hiK⟩ := map_and_indep_of_map_eq_prod hm11 hmK hc
  obtain ⟨hK₁, hΘ, hiK₁Θ⟩ := map_and_indep_of_map_eq_prod hmK₁ hmΘ h11
  exact ⟨hmK₁, hmΘ, hmK, measurable_snd,
    (measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).comp hmK₁,
    hK₁, hΘ, hiK₁Θ, hK, hiK.symm.comp measurable_id
      ((measurable_selectSubtuple.comp (measurable_const.prodMk measurable_id)).prodMap
        measurable_id), hJ, hiJ⟩

private lemma deterministic_channel_law {Ω βU γS W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace βU] [MeasurableSpace γS] [MeasurableSpace W]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → βU} (hU : Measurable U)
    {g : βU → γS} (hg : Measurable g) {A : γS → W} (hA : Measurable A) :
    P.map (fun ω ↦ (U ω, A (g (U ω)))) =
      (P.map U) ⊗ₘ (Kernel.deterministic A hA).comap g hg := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hfn : Measurable (fun u : βU ↦ (u, A (g u))) := measurable_id.prodMk (hA.comp hg)
  rw [show P.map (fun ω ↦ (U ω, A (g (U ω)))) = (P.map U).map (fun u ↦ (u, A (g u))) from
    (Measure.map_map hfn hU).symm]
  ext s hs; rw [Measure.map_apply hfn hs, Measure.compProd_apply hs]
  have hind : (fun u : βU ↦ ((Kernel.deterministic A hA).comap g hg) u (Prod.mk u ⁻¹' s)) =
      ((fun u : βU ↦ (u, A (g u))) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext u
    rw [Kernel.comap_apply, Kernel.deterministic_apply' hA (g u) (measurable_prodMk_left hs)]; rfl
  rw [hind, lintegral_indicator (hfn hs), lintegral_const, Measure.restrict_apply_univ, one_mul]

private lemma tendsto_genInfoBound_const_half {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    {W Z : Type*} (W_rv : ∀ t, Ω t → W) (K : ∀ t, Ω t → Selector 2 1)
    (Z_tilde : ∀ t, Ω t → (Fin 2 → Z)) (P : ∀ t, Measure (Ω t)) :
    Tendsto (fun t ↦ genInfoBound 2 1
      (expectedGenErrorRV (fun _ _ ↦ (1 / 2 : ℝ)) (W_rv t) (K t) (Z_tilde t) (P t)))
      atTop (𝓝 0) := by
  have h0 (t : ℕ) :
      expectedGenErrorRV (fun _ _ ↦ (1 / 2 : ℝ)) (W_rv t) (K t) (Z_tilde t) (P t) = 0 := by
    rw [expectedGenErrorRV_def]
    have hfn : (fun ω ↦ heldOutRisk (fun _ _ ↦ (1 / 2 : ℝ)) (W_rv t ω) (Z_tilde t ω) (K t ω) -
        empiricalRisk (fun _ _ ↦ (1 / 2 : ℝ)) (W_rv t ω) (Z_tilde t ω) (K t ω)) = fun _ ↦ 0 := by
      ext ω; rw [heldOutRisk_def, empiricalRisk_def, Finset.sum_const, Finset.sum_const,
        Finset.card_compl, Fintype.card_fin, (K t ω).card_val]; norm_num
    rw [hfn, integral_zero]
  simp only [h0, genInfoBound_zero]; exact tendsto_const_nhds

private lemma tendsto_selectorDensity_one {N₁ : ℕ → ℕ} (hN₁ : ∀ t, t + 1 ≤ N₁ t) :
    Tendsto (fun t ↦ selectorDensity (N₁ t) 1) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by rw [selectorDensity_def]; positivity)
    fun t ↦ by
      rw [selectorDensity_def, Nat.cast_one]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN₁ t)

private lemma recall_one_and_fpr_of_const_card {Ω W Z_ato : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W] {N₁ c : ℕ} (hN₁ : 1 < N₁)
    {P : Measure Ω} [IsProbabilityMeasure P] {W_rv : Ω → W} {K₁ : Ω → Selector N₁ 1}
    {J₁ : Ω → Fin N₁} {q_ato : W → Z_ato → ℝ} {b_pool : Fin N₁ → Z_ato}
    (hW : Measurable W_rv) (hK₁ : Measurable K₁) (hJ₁ : Measurable J₁)
    (hq : ∀ j : Fin N₁, Measurable fun w ↦ q_ato w (b_pool j))
    (hK₁_law : P.map K₁ = uniformSelectorMeasure N₁ 1)
    (hJ₁_law : P.map J₁ = uniformOn (Set.univ : Set (Fin N₁)))
    (hind_J₁ : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, W_rv ω)))
    (hsub : ∀ ω, (K₁ ω : Finset (Fin N₁)) ⊆ acceptedSet 0 (fun j ↦ q_ato (W_rv ω) (b_pool j)))
    (hcard : ∀ ω, (acceptedSet 0 (fun j ↦ q_ato (W_rv ω) (b_pool j))).card = c) :
    factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
        (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 = 1 ∧
      falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
        (fun ω ↦ q_ato (W_rv ω) (b_pool (J₁ ω))) P 0 = ((c - 1 : ℕ) : ℝ) / ((N₁ - 1 : ℕ) : ℝ) := by
  let T_vec : Ω → (Fin N₁ → ℝ) := fun ω j ↦ q_ato (W_rv ω) (b_pool j)
  have hT : Measurable T_vec := measurable_pi_iff.mpr fun j ↦ (hq j).comp hW
  have hind_JT : J₁ ⟂ᵢ[P] (fun ω ↦ (K₁ ω, T_vec ω)) :=
    hind_J₁.comp measurable_id (measurable_id.prodMap (measurable_pi_iff.mpr hq))
  refine ⟨?_, ?_⟩
  · change factRecall (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω)) (fun ω ↦ T_vec ω (J₁ ω)) P 0 = 1
    rw [factRecall_randomFact_eq_integral_card_inter le_rfl hN₁.le hK₁ hT hJ₁ hK₁_law hJ₁_law
      hind_JT 0]
    have hinter (ω : Ω) : ((K₁ ω : Finset (Fin N₁)) ∩ acceptedSet 0 (T_vec ω)).card = 1 := by
      rw [Finset.inter_eq_left.mpr (hsub ω), (K₁ ω).card_val]
    simp [hinter]
  · change falsePositiveRate (fun ω ↦ membershipIndicator (J₁ ω) (K₁ ω))
      (fun ω ↦ T_vec ω (J₁ ω)) P 0 = _
    rw [falsePositiveRate_randomFact_eq_integral_card_sdiff hN₁ hK₁ hT hJ₁ hK₁_law hJ₁_law
      hind_JT 0]
    have hsdiff (ω : Ω) : (acceptedSet 0 (T_vec ω) \ (K₁ ω : Finset (Fin N₁))).card = c - 1 := by
      have hc := card_acceptedSet_eq_add_card_sdiff_of_subset (hsub ω)
      rw [hcard ω] at hc; exact Nat.eq_sub_of_add_eq' hc.symm
    simp [hsdiff]

private lemma mutualInfoRV_const_left {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : α) {Y : Ω → β} (hY : Measurable Y) :
    mutualInfoRV (fun _ ↦ c) Y P = 0 := by
  refine (mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const hY.aemeasurable).mpr ?_
  rw [indepFun_iff_map_prod_eq_prod_map_map aemeasurable_const hY.aemeasurable,
    Measure.map_const, measure_univ, one_smul]
  ext s hs; rw [Measure.map_apply (measurable_const.prodMk hY) hs, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    Measure.map_apply hY (measurable_prodMk_left hs)]; rfl

private lemma card_filter_lt_half (M : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * M) ↦ j.val < M).card = M := by
  symm
  simpa using Finset.card_bij (s := (Finset.univ : Finset (Fin M)))
    (fun (i : Fin M) _ ↦ (⟨i.val, by omega⟩ : Fin (2 * M)))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma card_filter_not_lt_half (M : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * M) ↦ ¬ j.val < M).card = M := by
  rw [show (Finset.univ.filter fun j : Fin (2 * M) ↦ ¬ j.val < M) =
      (Finset.univ.filter fun j : Fin (2 * M) ↦ j.val < M)ᶜ by ext j; simp,
    Finset.card_compl, Fintype.card_fin, card_filter_lt_half M]; omega

/-- **Genuine-carrier Fano monotonicity counterexample above random guessing**: an explicit
sequence of rules-and-facts systems (`N_Θ = 2`, `ε_Θ = 3 / 4 ∈ (1 / 2, 1)`, `n₁ = 1`,
`N₁ t = t + 2`, `N = 2`, `n = 1`, `C = 0`) satisfying all standing hypotheses of the joint
information-budget theorem except $\varepsilon_\Theta \le 1 - 1 / N_\Theta$, on which both
unamended conclusions fail strictly: $(I_{P_t}(W_t; \Theta_t)).\mathrm{toReal} < C_{\mathrm{rule}}$
and $\lim_{t \to \infty} \beta_{0, t} = 1 < \exp(-(0 - C_{\mathrm{rule}} - 0) / 1)$. -/
theorem exists_jointInformationBudget_counterexample :
    ∃ (Ω : ℕ → Type) (_ : ∀ t, MeasurableSpace (Ω t)) (P : ∀ t, Measure (Ω t))
      (instP : ∀ t, IsProbabilityMeasure (P t)) (b_pool : ∀ t, Fin (t + 2) → ℕ)
      (K₁ : ∀ t, Ω t → Selector (t + 2) 1) (Θ : ∀ t, Ω t → Fin 2) (K : ∀ t, Ω t → Selector 2 1)
      (W_rv : ∀ t, Ω t → Bool) (J₁ : ∀ t, Ω t → Fin (t + 2))
      (Γ : (Fin 1 → ℕ) × Fin 2 → (Fin 2 → Bool)) (hΓ : Measurable Γ) (A : (Fin 1 → Bool) → Bool)
      (κ : Kernel (Fin 1 → Bool) Bool) (_ : IsMarkovKernel κ) (Θ_hat : Bool → Fin 2)
      (ℓ : Bool → Bool → ℝ) (q_ato : Bool → ℕ → ℝ),
      (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 - 1 / (2 : ℝ) < 3 / 4 ∧
      (∀ t, Function.Injective (b_pool t)) ∧ (∀ t, Measurable (K₁ t)) ∧ (∀ t, Measurable (Θ t)) ∧
      (∀ t, Measurable (K t)) ∧ (∀ t, Measurable (W_rv t)) ∧ (∀ t, Measurable (J₁ t)) ∧
      Measurable A ∧ Measurable Θ_hat ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t (j : Fin (t + 2)), Measurable fun w ↦ q_ato w (b_pool t j)) ∧
      (∀ t, W_rv t = fun ω ↦
        A (selectSubtuple (Γ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω))) ∧
      (∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (t + 2) 1) ∧
      (∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin 2))) ∧ (∀ t, K₁ t ⟂ᵢ[P t] Θ t) ∧
      (∀ t, (P t).map (K t) = uniformSelectorMeasure 2 1) ∧
      (∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω))) ∧
      (∀ t, (P t).map (fun ω ↦
          (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
        ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
          κ.comap (fun p ↦ selectSubtuple (Γ p.1) p.2)
            (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))) ∧
      (∀ t, (P t).real {ω | Θ_hat (W_rv t ω) ≠ Θ t ω} ≤ 3 / 4) ∧
      (∀ t, mutualInfoRV (W_rv t)
        (fun ω ↦ selectSubtuple (Γ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
          ENNReal.ofReal 0) ∧
      (∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (t + 2)))) ∧
      (∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) ∧
      (∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
        (fun ω ↦ q_ato (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0 = 1) ∧
      (∀ t, falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
        (fun ω ↦ q_ato (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0 = 1) ∧
      Tendsto (fun t ↦ selectorDensity (t + 2) 1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ genInfoBound 2 1 (expectedGenErrorRV ℓ (W_rv t) (K t)
        (fun ω ↦ Γ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
        (fun ω ↦ q_ato (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0) atTop (𝓝 1) ∧
      (∀ t, (have := instP t; (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) <
        ruleInfoBound 2 (3 / 4)) ∧
      1 < Real.exp (-(0 - ruleInfoBound 2 (3 / 4) - 0) / (1 : ℝ)) := by
  let Ω : ℕ → Type := fun t ↦ witnessSpace (t + 2)
  let P : ∀ t, Measure (Ω t) := fun t ↦ witnessMeasure (t + 2)
  have instP : ∀ t, IsProbabilityMeasure (P t) :=
    fun t ↦ isProbabilityMeasure_witnessMeasure (by omega)
  let b_pool : ∀ t, Fin (t + 2) → ℕ := fun _ j ↦ j.val
  let K₁ : ∀ t, Ω t → Selector (t + 2) 1 := fun _ ω ↦ ω.1.1.1
  let Θ : ∀ t, Ω t → Fin 2 := fun _ ω ↦ ω.1.1.2
  let K : ∀ t, Ω t → Selector 2 1 := fun _ ω ↦ ω.1.2
  let J₁ : ∀ t, Ω t → Fin (t + 2) := fun _ ω ↦ ω.2
  let Γ : (Fin 1 → ℕ) × Fin 2 → (Fin 2 → Bool) := fun p _ ↦ decide (p.2.val = 1)
  let A : (Fin 1 → Bool) → Bool := fun _ ↦ false
  have hΓ : Measurable Γ := measurable_of_countable Γ
  let κ : Kernel (Fin 1 → Bool) Bool := Kernel.deterministic A measurable_const
  let W_rv : ∀ t, Ω t → Bool := fun t ω ↦
    A (selectSubtuple (Γ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω))
  let Θ_hat : Bool → Fin 2 := fun _ ↦ 0
  let ℓ : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let q_ato : Bool → ℕ → ℝ := fun _ _ ↦ 1
  have hw := fun t ↦ witnessMeasure_meas_and_laws (N₁ := t + 2) (by omega)
  have hW : ∀ t, Measurable (W_rv t) := fun _ ↦ measurable_const
  have hq : ∀ t (j : Fin (t + 2)), Measurable fun w ↦ q_ato w (b_pool t j) :=
    fun _ _ ↦ measurable_const
  have hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω)) := fun t ↦
    (hw t).2.2.2.2.2.2.2.2.2.2.2.symm.comp measurable_id
      ((measurable_fst.comp measurable_fst).prodMk measurable_const)
  have hlaw := fun t ↦ by
    have := instP t
    exact deterministic_channel_law (P := P t) (((hw t).2.2.2.2.1.prodMk (hw t).2.1).prodMk
      (hw t).2.2.1) (measurable_selectSubtuple.comp (hΓ.prodMap measurable_id))
      (A := A) measurable_const
  have herr : ∀ t, (P t).real {ω | Θ_hat (W_rv t ω) ≠ Θ t ω} ≤ 3 / 4 := fun t ↦ by
    have := instP t
    have hpre : {ω : Ω t | Θ_hat (W_rv t ω) ≠ Θ t ω} = Θ t ⁻¹' {(1 : Fin 2)} := by
      ext ω; simp only [Θ_hat, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      rcases Θ t ω with ⟨_ | _ | _, hlt⟩
      · simp
      · simp
      · omega
    rw [hpre, ← map_measureReal_apply (hw t).2.1 (measurableSet_singleton (1 : Fin 2)),
      (hw t).2.2.2.2.2.2.1, Measure.real, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    norm_num
  have hmi_zero : ∀ {t : ℕ} {β : Type} [MeasurableSpace β] (Y : Ω t → β)
      (_ : Measurable Y), mutualInfoRV (W_rv t) Y (P t) = 0 := fun {t _ _} _ hY ↦ by
    have := instP t; exact mutualInfoRV_const_left (P := P t) false hY
  have hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ selectSubtuple (Γ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
        ENNReal.ofReal 0 := fun t ↦ by
    have hS : Measurable (fun ω : Ω t ↦
        selectSubtuple (Γ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) :=
      measurable_selectSubtuple.comp ((hΓ.comp ((hw t).2.2.2.2.1.prodMk (hw t).2.1)).prodMk
        (hw t).2.2.1)
    rw [hmi_zero _ hS, ENNReal.ofReal_zero]
  have hrec_fpr : ∀ t,
      factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
          (fun ω ↦ q_ato (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0 = 1 ∧
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
          (fun ω ↦ q_ato (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0 = 1 := fun t ↦ by
    have := instP t
    have hacc (ω : Ω t) : acceptedSet 0 (fun j ↦ q_ato (W_rv t ω) (b_pool t j)) = Finset.univ := by
      ext j; simp [q_ato]
    have hpair := recall_one_and_fpr_of_const_card (P := P t) (c := t + 2) (by omega) (hW t)
      (hw t).1 (hw t).2.2.2.1 (hq t) (hw t).2.2.2.2.2.1 (hw t).2.2.2.2.2.2.2.2.2.2.1 (hind_J₁ t)
      (fun ω ↦ by rw [hacc ω]; exact Finset.subset_univ _)
      (fun ω ↦ by rw [hacc ω, Finset.card_univ, Fintype.card_fin])
    exact ⟨hpair.1, hpair.2.trans (div_self (Nat.cast_ne_zero.mpr (by omega)))⟩
  have hpos_rule : 0 < ruleInfoBound 2 (3 / 4) :=
    ruleInfoBound_pos_of_gt (by decide) (by norm_num) (by norm_num)
  have hfail_fpr : 1 < Real.exp (-(0 - ruleInfoBound 2 (3 / 4) - 0) / (1 : ℝ)) := by
    rw [show -(0 - ruleInfoBound 2 (3 / 4) - 0) / (1 : ℝ) = ruleInfoBound 2 (3 / 4) by ring,
      Real.one_lt_exp_iff]; exact hpos_rule
  have hβ_lim : Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0) atTop (𝓝 1) := by
    simp only [fun t ↦ (hrec_fpr t).2]; exact tendsto_const_nhds
  exact ⟨Ω, inferInstance, P, instP, b_pool, K₁, Θ, K, W_rv, J₁, Γ, hΓ, A, κ, inferInstance,
    Θ_hat, ℓ, q_ato, ⟨by norm_num, by norm_num⟩, by norm_num, fun _ ↦ Fin.val_injective,
    fun t ↦ (hw t).1, fun t ↦ (hw t).2.1, fun t ↦ (hw t).2.2.1, hW, fun t ↦ (hw t).2.2.2.1,
    measurable_const, measurable_const, measurable_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    hq, fun _ ↦ rfl, fun t ↦ (hw t).2.2.2.2.2.1, fun t ↦ (hw t).2.2.2.2.2.2.1,
    fun t ↦ (hw t).2.2.2.2.2.2.2.1, fun t ↦ (hw t).2.2.2.2.2.2.2.2.1,
    fun t ↦ (hw t).2.2.2.2.2.2.2.2.2.1, hlaw, herr, hbudget,
    fun t ↦ (hw t).2.2.2.2.2.2.2.2.2.2.1, hind_J₁, fun t ↦ (hrec_fpr t).1, fun t ↦ (hrec_fpr t).2,
    tendsto_selectorDensity_one (fun _ ↦ by omega),
    tendsto_genInfoBound_const_half W_rv K
      (fun t ω ↦ Γ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) P, hβ_lim,
    fun t ↦ by dsimp only; rw [hmi_zero (Θ t) (hw t).2.1, ENNReal.toReal_zero]; exact hpos_rule,
    hfail_fpr⟩

/-- **Concrete non-degenerate tightness witness for the joint information-budget theorem**: an
explicit sequence (`N_Θ = 2`, `ε_Θ = 0`, `n₁ = 1`, `N₁ t = 2 * (t + 2)`, `N = 2`, `n = 1`,
`C = 2 * log 2`, hypothesis space `Fin 2 × Bool`) satisfying all hypotheses of
`jointInformationBudget` simultaneously, with $0 < C_{\mathrm{rule}}(2, 0)$,
$0 < (I_{P_t}(W_t; \Theta_t)).\mathrm{toReal}$, $0 < I_{P_t}(W_t; B_t \mid \Theta_t)$,
$\alpha_{0, t} = 1$, and $\beta_{0, t} = (t + 1) / (2 t + 3) \to 1 / 2 = \exp(-(2 \log 2 -
C_{\mathrm{rule}}(2, 0) - 0) / 1)$. -/
theorem exists_nontrivial_jointInformationBudget_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ t, MeasurableSpace (Ω t)) (P : ∀ t, Measure (Ω t))
      (instP : ∀ t, IsProbabilityMeasure (P t)) (b_pool : ∀ t, Fin (2 * (t + 2)) → ℕ)
      (K₁ : ∀ t, Ω t → Selector (2 * (t + 2)) 1) (Θ : ∀ t, Ω t → Fin 2)
      (K : ∀ t, Ω t → Selector 2 1) (W_rv : ∀ t, Ω t → Fin 2 × Bool)
      (J₁ : ∀ t, Ω t → Fin (2 * (t + 2)))
      (Γ : ℕ → (Fin 1 → ℕ) × Fin 2 → (Fin 2 → Fin 2 × Bool × Fin 2)) (hΓ : ∀ t, Measurable (Γ t))
      (A : (Fin 1 → Fin 2 × Bool × Fin 2) → Fin 2 × Bool)
      (κ : Kernel (Fin 1 → Fin 2 × Bool × Fin 2) (Fin 2 × Bool)) (_ : IsMarkovKernel κ)
      (Θ_hat : Fin 2 × Bool → Fin 2) (ℓ : (Fin 2 × Bool) → (Fin 2 × Bool × Fin 2) → ℝ)
      (q_ato : ℕ → (Fin 2 × Bool) → ℕ → ℝ),
      (∀ t, Function.Injective (b_pool t)) ∧ (∀ t, Measurable (K₁ t)) ∧ (∀ t, Measurable (Θ t)) ∧
      (∀ t, Measurable (K t)) ∧ (∀ t, Measurable (W_rv t)) ∧ (∀ t, Measurable (J₁ t)) ∧
      Measurable A ∧ Measurable Θ_hat ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t (j : Fin (2 * (t + 2))), Measurable fun w ↦ q_ato t w (b_pool t j)) ∧
      (∀ t, W_rv t = fun ω ↦
        A (selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω))) ∧
      (∀ t, (P t).map (K₁ t) = uniformSelectorMeasure (2 * (t + 2)) 1) ∧
      (∀ t, (P t).map (Θ t) = uniformOn (Set.univ : Set (Fin 2))) ∧ (∀ t, K₁ t ⟂ᵢ[P t] Θ t) ∧
      (∀ t, (P t).map (K t) = uniformSelectorMeasure 2 1) ∧
      (∀ t, K t ⟂ᵢ[P t] (fun ω ↦ (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω))) ∧
      (∀ t, (P t).map (fun ω ↦
          (((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω), W_rv t ω)) =
        ((P t).map fun ω ↦ ((selectSubtuple (b_pool t) (K₁ t ω), Θ t ω), K t ω)) ⊗ₘ
          κ.comap (fun p ↦ selectSubtuple (Γ t p.1) p.2)
            (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id))) ∧
      (∀ t, (P t).real {ω | Θ_hat (W_rv t ω) ≠ Θ t ω} = 0) ∧
      (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ∧ 0 ≤ 2 * Real.log 2 ∧
      (∀ t, mutualInfoRV (W_rv t)
        (fun ω ↦ selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
          ENNReal.ofReal (2 * Real.log 2)) ∧
      (∀ t, (P t).map (J₁ t) = uniformOn (Set.univ : Set (Fin (2 * (t + 2))))) ∧
      (∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω))) ∧ 0 < ruleInfoBound 2 0 ∧
      (∀ t, 0 < (have := instP t; (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal)) ∧
      (∀ t, 0 < (have := instP t
        condMutualInfoRVReal (W_rv t) (fun ω ↦ selectSubtuple (b_pool t) (K₁ t ω)) (Θ t) (P t))) ∧
      (∀ t, factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
        (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0 = 1) ∧
      Tendsto (fun t ↦ selectorDensity (2 * (t + 2)) 1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ genInfoBound 2 1 (expectedGenErrorRV ℓ (W_rv t) (K t)
        (fun ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (P t))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
        (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0) atTop (𝓝 (1 / 2)) ∧
      Real.exp (-(2 * Real.log 2 - ruleInfoBound 2 0 - 0) / (1 : ℝ)) = 1 / 2 := by
  let Z := Fin 2 × Bool × Fin 2
  let W := Fin 2 × Bool
  let Ω : ℕ → Type := fun t ↦ witnessSpace (2 * (t + 2))
  let P : ∀ t, Measure (Ω t) := fun t ↦ witnessMeasure (2 * (t + 2))
  have instP : ∀ t, IsProbabilityMeasure (P t) :=
    fun t ↦ isProbabilityMeasure_witnessMeasure (by omega)
  let b_pool : ∀ t, Fin (2 * (t + 2)) → ℕ := fun _ j ↦ j.val
  let K₁ : ∀ t, Ω t → Selector (2 * (t + 2)) 1 := fun _ ω ↦ ω.1.1.1
  let Θ : ∀ t, Ω t → Fin 2 := fun _ ω ↦ ω.1.1.2
  let K : ∀ t, Ω t → Selector 2 1 := fun _ ω ↦ ω.1.2
  let J₁ : ∀ t, Ω t → Fin (2 * (t + 2)) := fun _ ω ↦ ω.2
  let Γ : ℕ → (Fin 1 → ℕ) × Fin 2 → (Fin 2 → Z) := fun t p i ↦ (p.2, decide (p.1 0 < t + 2), i)
  let A : (Fin 1 → Z) → W := fun s ↦ ((s 0).1, (s 0).2.1)
  have hΓ : ∀ t, Measurable (Γ t) := fun t ↦ measurable_of_countable (Γ t)
  have hA : Measurable A := measurable_of_countable A
  let κ : Kernel (Fin 1 → Z) W := Kernel.deterministic A hA
  let W_rv : ∀ t, Ω t → W := fun t ω ↦
    A (selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω))
  let Θ_hat : W → Fin 2 := Prod.fst
  let ℓ : W → Z → ℝ := fun _ _ ↦ 1 / 2
  let q_ato : ℕ → W → ℕ → ℝ := fun t w b ↦
    if (w.2 && decide (b < t + 2)) || (!w.2 && decide (t + 2 ≤ b)) then 1 else -1
  have hw := fun t ↦ witnessMeasure_meas_and_laws (N₁ := 2 * (t + 2)) (by omega)
  have hS : ∀ t, Measurable (fun ω : Ω t ↦
      selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) := fun t ↦
    measurable_selectSubtuple.comp (((hΓ t).comp ((hw t).2.2.2.2.1.prodMk (hw t).2.1)).prodMk
      (hw t).2.2.1)
  have hW : ∀ t, Measurable (W_rv t) := fun t ↦ hA.comp (hS t)
  have hq : ∀ t (j : Fin (2 * (t + 2))), Measurable fun w ↦ q_ato t w (b_pool t j) :=
    fun _ _ ↦ measurable_of_countable _
  have hW_eq (t : ℕ) (ω : Ω t) :
      W_rv t ω = (Θ t ω, decide (selectSubtuple (b_pool t) (K₁ t ω) 0 < t + 2)) := by
    simp only [W_rv, A, selectSubtuple_def, Γ]
  have hind_J₁ : ∀ t, J₁ t ⟂ᵢ[P t] (fun ω ↦ (K₁ t ω, W_rv t ω)) := fun t ↦ by
    let g_core : witnessCore (2 * (t + 2)) → W := fun c ↦
      (c.1.2, decide (selectSubtuple (b_pool t) c.1.1 0 < t + 2))
    have hg_core : Measurable g_core := (measurable_snd.comp measurable_fst).prodMk
      ((measurable_of_countable fun u : Selector (2 * (t + 2)) 1 ↦
        decide (selectSubtuple (b_pool t) u 0 < t + 2)).comp (measurable_fst.comp measurable_fst))
    have heq : (fun ω : Ω t ↦ (K₁ t ω, W_rv t ω)) = fun ω ↦ (ω.1.1.1, g_core ω.1) := by
      ext ω <;> simp [K₁, g_core, hW_eq, Θ]
    rw [heq]; exact (hw t).2.2.2.2.2.2.2.2.2.2.2.symm.comp measurable_id
      ((measurable_fst.comp measurable_fst).prodMk hg_core)
  have hlaw := fun t ↦ by
    have := instP t
    exact deterministic_channel_law (P := P t) (((hw t).2.2.2.2.1.prodMk (hw t).2.1).prodMk
      (hw t).2.2.1) (measurable_selectSubtuple.comp ((hΓ t).prodMap measurable_id)) hA
  have herr_zero : ∀ t, (P t).real {ω | Θ_hat (W_rv t ω) ≠ Θ t ω} = 0 := fun t ↦ by
    rw [show {ω : Ω t | Θ_hat (W_rv t ω) ≠ Θ t ω} = ∅ by ext ω; simp [Θ_hat, hW_eq],
      measureReal_empty]
  have hbudget : ∀ t, mutualInfoRV (W_rv t)
      (fun ω ↦ selectSubtuple (Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) (K t ω)) (P t) ≤
        ENNReal.ofReal (2 * Real.log 2) := fun t ↦ by
    have := instP t
    have hcard : (Fintype.card W : ℝ) = (2 : ℝ) ^ 2 := by
      change (Fintype.card (Fin 2 × Bool) : ℝ) = _; norm_num
    have hle := mutualInfoRV_fintype_le_log_card (P := P t) (hW t).aemeasurable (hS t).aemeasurable
    rwa [hcard, Real.log_pow, Nat.cast_ofNat] at hle
  have hrule_pos : 0 < ruleInfoBound 2 0 := by
    rw [ruleInfoBound_zero]; exact Real.log_pos one_lt_two
  have hmi_pos : ∀ t, 0 < (have := instP t; (mutualInfoRV (W_rv t) (Θ t) (P t)).toReal) :=
    fun t ↦ by
      have := instP t
      exact hrule_pos.trans_le (ruleInfoBound_le_mutualInfoRV (P := P t) (by decide)
        (hW t).aemeasurable (hw t).2.1.aemeasurable measurable_fst (hw t).2.2.2.2.2.2.1
        (herr_zero t).le (by norm_num))
  have hq_iff (t : ℕ) (w : W) (b : ℕ) : 0 ≤ q_ato t w b ↔ w.2 = decide (b < t + 2) := by
    dsimp only [q_ato]; cases w.2 <;> by_cases h : b < t + 2
    · simp [h, show ¬ t + 2 ≤ b by omega]
    · simp [h, show t + 2 ≤ b by omega]
    · simp [h]
    · simp [h]
  have hacc_props (t : ℕ) (ω : Ω t) :
      let T_vec : Fin (2 * (t + 2)) → ℝ := fun j ↦ q_ato t (W_rv t ω) (b_pool t j)
      (K₁ t ω : Finset (Fin (2 * (t + 2)))) ⊆ acceptedSet 0 T_vec ∧
        (acceptedSet 0 T_vec).card = t + 2 := by
    intro T_vec
    let i₀ : Fin (2 * (t + 2)) :=
      (K₁ t ω : Finset (Fin (2 * (t + 2)))).orderEmbOfFin (K₁ t ω).card_val 0
    have hi₀_mem : i₀ ∈ (K₁ t ω : Finset (Fin (2 * (t + 2)))) := Finset.orderEmbOfFin_mem _ _ 0
    have hacc_mem (j : Fin (2 * (t + 2))) :
        j ∈ acceptedSet 0 T_vec ↔ decide (i₀.val < t + 2) = decide (j.val < t + 2) := by
      rw [mem_acceptedSet]; dsimp only [T_vec, b_pool]; rw [hq_iff, hW_eq, selectSubtuple_def]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (K₁ t ω).card_val
      rw [ha] at hj hi₀_mem
      rw [(Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hi₀_mem).symm, hacc_mem]
    · by_cases hi₀ : i₀.val < t + 2
      · rw [show acceptedSet 0 T_vec = Finset.univ.filter fun j ↦ j.val < t + 2 by
          ext j; rw [hacc_mem, Finset.mem_filter]; simp [hi₀], card_filter_lt_half]
      · rw [show acceptedSet 0 T_vec = Finset.univ.filter fun j ↦ ¬ j.val < t + 2 by
          ext j; rw [hacc_mem, Finset.mem_filter]; simp [hi₀], card_filter_not_lt_half]
  have hrec_fpr : ∀ t,
      factRecall (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
          (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0 = 1 ∧
        falsePositiveRate (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
          (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0 =
            ((t : ℝ) + 1) / (2 * (t : ℝ) + 3) := fun t ↦ by
    have := instP t
    have hpair := recall_one_and_fpr_of_const_card (P := P t) (c := t + 2) (by omega) (hW t)
      (hw t).1 (hw t).2.2.2.1 (hq t) (hw t).2.2.2.2.2.1 (hw t).2.2.2.2.2.2.2.2.2.2.1 (hind_J₁ t)
      (fun ω ↦ (hacc_props t ω).1) (fun ω ↦ (hacc_props t ω).2)
    refine ⟨hpair.1, hpair.2.trans ?_⟩
    rw [show t + 2 - 1 = t + 1 by omega, show 2 * (t + 2) - 1 = 2 * t + 3 by omega]
    push_cast; rfl
  have hcmi_pos : ∀ t, 0 < (have := instP t
      condMutualInfoRVReal (W_rv t) (fun ω ↦ selectSubtuple (b_pool t) (K₁ t ω)) (Θ t) (P t)) :=
    fun t ↦ by
      have := instP t
      have : Nonempty (Selector (2 * (t + 2)) 1) := Selector.nonempty_of_le (by omega)
      refine lt_of_lt_of_le ?_ (atomicFactInfo_lower_bound_selectSubtuple (P := P t) (by omega)
        (by omega) Fin.val_injective (hW t) (hw t).1 (hw t).2.1 (hw t).2.2.2.1 (hq t)
        (hw t).2.2.2.2.2.1 (hw t).2.2.2.2.2.2.2.2.2.2.1 (hw t).2.2.2.2.2.2.2.1 (hind_J₁ t) 0
        (hrec_fpr t).1)
      rw [(hrec_fpr t).2, selectorDensity_def]
      have h1 : (2 * (t : ℝ) + 3) ≠ 0 := by positivity
      have h2 : (2 * ((t : ℝ) + 2)) ≠ 0 := by positivity
      have hval : ((1 : ℕ) : ℝ) / ((2 * (t + 2) : ℕ) : ℝ) +
          (1 - ((1 : ℕ) : ℝ) / ((2 * (t + 2) : ℕ) : ℝ)) *
            (((t : ℝ) + 1) / (2 * (t : ℝ) + 3)) = 1 / 2 := by
        push_cast; field_simp [h1, h2]; ring
      rw [hval, one_div_one_div]; simpa using Real.log_pos one_lt_two
  have hβ_lim : Tendsto (fun t ↦ falsePositiveRate
      (fun ω ↦ membershipIndicator (J₁ t ω) (K₁ t ω))
      (fun ω ↦ q_ato t (W_rv t ω) (b_pool t (J₁ t ω))) (P t) 0) atTop (𝓝 (1 / 2)) := by
    simp_rw [fun t ↦ (hrec_fpr t).2]
    have hrew : (fun t : ℕ ↦ ((t : ℝ) + 1) / (2 * (t : ℝ) + 3)) =
        fun t : ℕ ↦ (1 / 2 : ℝ) - (1 / 2) * (1 / (2 * (t : ℝ) + 3)) := by
      ext t; have hpos : (2 * (t : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hpos]; ring
    rw [hrew]
    have hinv : Tendsto (fun t : ℕ ↦ 1 / (2 * (t : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by positivity)
        (fun t ↦ one_div_le_one_div_of_le (by positivity) (by linarith))
    simpa using tendsto_const_nhds.sub (hinv.const_mul (1 / 2 : ℝ))
  have hgen_lim := tendsto_genInfoBound_const_half W_rv K
    (fun t ω ↦ Γ t (selectSubtuple (b_pool t) (K₁ t ω), Θ t ω)) P
  have hexp_tight : Real.exp (-(2 * Real.log 2 - ruleInfoBound 2 0 - 0) / (1 : ℝ)) = 1 / 2 := by
    rw [ruleInfoBound_zero]; push_cast
    rw [show -(2 * Real.log 2 - Real.log 2 - 0) / (1 : ℝ) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  have : Nonempty (Selector 2 1) := Selector.nonempty_of_le (by decide)
  have _ := jointInformationBudget (N₁ := fun t ↦ 2 * (t + 2)) (N := fun _ ↦ 2) (n := fun _ ↦ 1)
    (n₁ := 1) (N_Θ := 2) (P := P) (by decide) (fun _ ↦ by omega) (fun _ ↦ by decide)
    (fun _ ↦ by decide) (by decide) (fun _ ↦ Fin.val_injective) (fun t ↦ (hw t).1)
    (fun t ↦ (hw t).2.1) (fun t ↦ (hw t).2.2.1) hW (fun t ↦ (hw t).2.2.2.1) hΓ
    (fun _ ↦ measurable_fst) (fun _ ↦ measurable_const) (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
    hq (fun t ↦ (hw t).2.2.2.2.2.1) (fun t ↦ (hw t).2.2.2.2.2.2.1)
    (fun t ↦ (hw t).2.2.2.2.2.2.2.1) (fun t ↦ (hw t).2.2.2.2.2.2.2.2.1)
    (fun t ↦ (hw t).2.2.2.2.2.2.2.2.2.1) hlaw (ε_Θ := 0) (C := 2 * Real.log 2) (C_gen := 0)
    (β_τ := 1 / 2) (fun t ↦ (herr_zero t).le) (by norm_num)
    (mul_nonneg zero_le_two (Real.log_nonneg one_le_two)) hbudget
    (fun t ↦ (hw t).2.2.2.2.2.2.2.2.2.2.1) hind_J₁ (fun _ ↦ 0) (fun t ↦ (hrec_fpr t).1)
    (tendsto_selectorDensity_one fun _ ↦ by omega) hgen_lim hβ_lim
  exact ⟨Ω, inferInstance, P, instP, b_pool, K₁, Θ, K, W_rv, J₁, Γ, hΓ, A, κ, inferInstance,
    Θ_hat, ℓ, q_ato, fun _ ↦ Fin.val_injective, fun t ↦ (hw t).1, fun t ↦ (hw t).2.1,
    fun t ↦ (hw t).2.2.1, hW, fun t ↦ (hw t).2.2.2.1, hA, measurable_fst, measurable_const,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, hq, fun _ ↦ rfl, fun t ↦ (hw t).2.2.2.2.2.1,
    fun t ↦ (hw t).2.2.2.2.2.2.1, fun t ↦ (hw t).2.2.2.2.2.2.2.1,
    fun t ↦ (hw t).2.2.2.2.2.2.2.2.1, fun t ↦ (hw t).2.2.2.2.2.2.2.2.2.1, hlaw, herr_zero,
    by norm_num, mul_nonneg zero_le_two (Real.log_nonneg one_le_two), hbudget,
    fun t ↦ (hw t).2.2.2.2.2.2.2.2.2.2.1, hind_J₁, hrule_pos, hmi_pos, hcmi_pos,
    fun t ↦ (hrec_fpr t).1, tendsto_selectorDensity_one (fun _ ↦ by omega), hgen_lim, hβ_lim,
    hexp_tight⟩

end CounterexampleAndWitness

end Papers.arxiv_2610_16233
