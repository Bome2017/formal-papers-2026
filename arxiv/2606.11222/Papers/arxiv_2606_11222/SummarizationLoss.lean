module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitriy Kompaneets,
"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a
Trade-Off Triangle for Scalar Summaries", arXiv:2606.11222 (v1),
https://arxiv.org/abs/2606.11222.
Original paper copyright (c) 2026 Dmitriy Kompaneets, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_11222.SemanticProfile

/-!
# Summarization Information Loss Diagnostics (`arXiv:2606.11222`, App. D)

Formalization of **Appendix D** ("Summarization Information Loss: Additional Analysis") of
Dmitriy Kompaneets, *"A Geometric
Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a Trade-Off Triangle for
Scalar Summaries"* (`arXiv:2606.11222v1`), proved under standard Lean axioms.

Within a fixed reference frame, summarization information loss between a source text $T$ and
summary $T'$ is measured by coordinate and scalar attrition diagnostics $\Delta N$, $\Delta B$,
$\Delta I$, $\Delta S$, $\Delta S_{\mathrm{rel}}$, directional fidelity
$\cos_{\mathrm{dir}} = \cos(\mu_T, \mu_{T'})$, Mahalanobis drift
$M_{\mathrm{drift}} = \|\mu_T - \mu_{T'}\|_{\Sigma_0^{-1}}$, and quantum count change
$\Delta Q = m(T) - m(T')$.

Includes telescoping, self-vanishing, symmetry, regime separation (`IsFaithfulSummaryRegime`,
`IsPartialSummaryRegime`, `IsLossySummaryRegime`, `IsOffTopicSummaryRegime`,
`not_isOffTopic_of_isFaithful`, `not_isOffTopic_of_isPartial`, `not_isOffTopic_of_isLossy`), and a
concrete non-vacuity witness (`exists_summary_regimes_nonvacuous`) inhabiting all four regimes on
unit vectors in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_11222

/-! ### Appendix D: Coordinate, Scalar, Directional, and Quantum Count Attrition Diagnostics -/

/-- Novelty attrition $\Delta N = N(T) - N(T')$ between source profile $P$ and summary profile
$P'$. -/
def deltaNovelty (P P' : SemanticProfileCoord) : ℝ :=
  P.novelty - P'.novelty

/-- Definitional expansion of `deltaNovelty`. -/
theorem deltaNovelty_def (P P' : SemanticProfileCoord) :
    deltaNovelty P P' = P.novelty - P'.novelty := by rfl

/-- Breadth attrition $\Delta B = B(T) - B(T')$ between source profile $P$ and summary profile
$P'$. -/
def deltaBreadth (P P' : SemanticProfileCoord) : ℝ :=
  P.breadth - P'.breadth

/-- Definitional expansion of `deltaBreadth`. -/
theorem deltaBreadth_def (P P' : SemanticProfileCoord) :
    deltaBreadth P P' = P.breadth - P'.breadth := by rfl

/-- Integration attrition $\Delta I = I(T) - I(T')$ between source profile $P$ and summary profile
$P'$. -/
def deltaIntegration (P P' : SemanticProfileCoord) : ℝ :=
  P.integration - P'.integration

/-- Definitional expansion of `deltaIntegration`. -/
theorem deltaIntegration_def (P P' : SemanticProfileCoord) :
    deltaIntegration P P' = P.integration - P'.integration := by rfl

/-- Scalar summary attrition $\Delta S = S(T) - S(T')$ within a fixed normalization reference. -/
def deltaScalar (S S' : ℝ) : ℝ :=
  S - S'

/-- Definitional expansion of `deltaScalar`. -/
theorem deltaScalar_def (S S' : ℝ) : deltaScalar S S' = S - S' := by rfl

/-- Relative scalar summary attrition $\Delta S_{\mathrm{rel}} = (S(T) - S(T')) / S(T)$. -/
def deltaScalarRel (S S' : ℝ) : ℝ :=
  (S - S') / S

/-- Definitional expansion of `deltaScalarRel`. -/
theorem deltaScalarRel_def (S S' : ℝ) : deltaScalarRel S S' = (S - S') / S := by rfl

/-- Directional fidelity $\cos_{\mathrm{dir}} = \cos(\mu_T, \mu_{T'})$ between the mean embedding
$\mu$ of source text $T$ and $\mu'$ of summary $T'$. -/
def directionalCosine {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cosineSim μ μ'

/-- Definitional expansion of `directionalCosine`. -/
theorem directionalCosine_def {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n)) :
    directionalCosine μ μ' = cosineSim μ μ' := by rfl

/-- Mahalanobis mean drift $M_{\mathrm{drift}} = \|\mu_T - \mu_{T'}\|_{\Sigma_0^{-1}}$ between the
source mean embedding $\mu$ and summary mean embedding $\mu'$ under baseline precision matrix $P$.
-/
def mahalanobisDrift {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  mahalanobisShift μ μ' P

/-- Definitional expansion of `mahalanobisDrift`. -/
theorem mahalanobisDrift_def {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    mahalanobisDrift μ μ' P = mahalanobisShift μ μ' P := by rfl

/-- Quantum count attrition $\Delta Q = m(T) - m(T') \in \mathbb{Z}$ between a source text with $m$
semantic quanta and a summary with $m'$ semantic quanta. -/
def deltaQuantumCount (m m' : ℕ) : ℤ :=
  (m : ℤ) - (m' : ℤ)

/-- Definitional expansion of `deltaQuantumCount`. -/
theorem deltaQuantumCount_def (m m' : ℕ) : deltaQuantumCount m m' = (m : ℤ) - (m' : ℤ) := by rfl

@[simp, grind =]
theorem deltaNovelty_self (P : SemanticProfileCoord) : deltaNovelty P P = 0 :=
  sub_self P.novelty

@[simp, grind =]
theorem deltaBreadth_self (P : SemanticProfileCoord) : deltaBreadth P P = 0 :=
  sub_self P.breadth

@[simp, grind =]
theorem deltaIntegration_self (P : SemanticProfileCoord) : deltaIntegration P P = 0 :=
  sub_self P.integration

@[simp, grind =]
theorem deltaScalar_self (S : ℝ) : deltaScalar S S = 0 :=
  sub_self S

@[simp, grind =]
theorem deltaScalarRel_self (S : ℝ) : deltaScalarRel S S = 0 := by
  simp [deltaScalarRel_def]

@[simp, grind =]
theorem mahalanobisDrift_self {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : mahalanobisDrift μ μ P = 0 :=
  mahalanobisShift_self μ P

@[simp, grind =]
theorem deltaQuantumCount_self (m : ℕ) : deltaQuantumCount m m = 0 :=
  sub_self (m : ℤ)

/-- For a nonzero source mean embedding $\mu \neq 0$, the directional fidelity of a text with
itself is $\cos_{\mathrm{dir}}(\mu, \mu) = 1$. -/
theorem directionalCosine_self {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ≠ 0) :
    directionalCosine μ μ = 1 :=
  cosineSim_self hμ

/-- Directional fidelity is symmetric:
$\cos_{\mathrm{dir}}(\mu, \mu') = \cos_{\mathrm{dir}}(\mu', \mu)$. -/
theorem directionalCosine_comm {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n)) :
    directionalCosine μ μ' = directionalCosine μ' μ :=
  cosineSim_comm μ μ'

/-- Directional fidelity satisfies $|\cos_{\mathrm{dir}}(\mu, \mu')| \le 1$. -/
theorem abs_directionalCosine_le_one {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n)) :
    |directionalCosine μ μ'| ≤ 1 :=
  abs_cosineSim_le_one μ μ'

/-- Mahalanobis drift is symmetric:
$M_{\mathrm{drift}}(\mu, \mu') = M_{\mathrm{drift}}(\mu', \mu)$. -/
theorem mahalanobisDrift_comm {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : mahalanobisDrift μ μ' P = mahalanobisDrift μ' μ P :=
  mahalanobisShift_comm μ μ' P

/-- Mahalanobis drift is always nonnegative. -/
theorem mahalanobisDrift_nonneg {n : ℕ} (μ μ' : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mahalanobisDrift μ μ' P :=
  mahalanobisShift_nonneg μ μ' P

/-- When $S(T) \neq 0$, relative scalar attrition satisfies
$\Delta S_{\mathrm{rel}} = 1 - S(T') / S(T)$. -/
theorem deltaScalarRel_eq_one_sub_div {S S' : ℝ} (hS : S ≠ 0) :
    deltaScalarRel S S' = 1 - S' / S := by
  rw [deltaScalarRel_def, sub_div, div_self hS]

/-- Novelty attrition telescopes across two-stage summarization $T \to T' \to T''$. -/
@[simp, grind =]
theorem deltaNovelty_add_deltaNovelty (P P' P'' : SemanticProfileCoord) :
    deltaNovelty P P' + deltaNovelty P' P'' = deltaNovelty P P'' :=
  sub_add_sub_cancel P.novelty P'.novelty P''.novelty

/-- Breadth attrition telescopes across two-stage summarization $T \to T' \to T''$. -/
@[simp, grind =]
theorem deltaBreadth_add_deltaBreadth (P P' P'' : SemanticProfileCoord) :
    deltaBreadth P P' + deltaBreadth P' P'' = deltaBreadth P P'' :=
  sub_add_sub_cancel P.breadth P'.breadth P''.breadth

/-- Integration attrition telescopes across two-stage summarization $T \to T' \to T''$. -/
@[simp, grind =]
theorem deltaIntegration_add_deltaIntegration (P P' P'' : SemanticProfileCoord) :
    deltaIntegration P P' + deltaIntegration P' P'' = deltaIntegration P P'' :=
  sub_add_sub_cancel P.integration P'.integration P''.integration

/-- Scalar summary attrition telescopes across two-stage summarization $T \to T' \to T''$. -/
@[simp, grind =]
theorem deltaScalar_add_deltaScalar (S S' S'' : ℝ) :
    deltaScalar S S' + deltaScalar S' S'' = deltaScalar S S'' :=
  sub_add_sub_cancel S S' S''

/-- Quantum count attrition telescopes across two-stage summarization $T \to T' \to T''$. -/
@[simp, grind =]
theorem deltaQuantumCount_add_deltaQuantumCount (m m' m'' : ℕ) :
    deltaQuantumCount m m' + deltaQuantumCount m' m'' = deltaQuantumCount m m'' :=
  sub_add_sub_cancel (m : ℤ) (m' : ℤ) (m'' : ℤ)

/-! ### Synthetic Summarization Regimes, Separation, and Non-Vacuity -/

/-- Synthetic **faithful** summary regime ($\Delta S \approx 0$ within tolerance $\varepsilon$ and
$\cos_{\mathrm{dir}} > 0.9$). -/
def IsFaithfulSummaryRegime {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) : Prop :=
  |deltaScalar S S'| ≤ ε ∧ (9 / 10 : ℝ) < directionalCosine μ μ'

/-- Definitional expansion of `IsFaithfulSummaryRegime`. -/
theorem isFaithfulSummaryRegime_def {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) :
    IsFaithfulSummaryRegime S S' ε μ μ' ↔
      |deltaScalar S S'| ≤ ε ∧ (9 / 10 : ℝ) < directionalCosine μ μ' := by rfl

/-- Synthetic **partial** summary regime ($\Delta S \approx 0.5$ within tolerance $\varepsilon$ and
$\cos_{\mathrm{dir}} > 0.8$). -/
def IsPartialSummaryRegime {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) : Prop :=
  |deltaScalar S S' - (1 / 2 : ℝ)| ≤ ε ∧ (4 / 5 : ℝ) < directionalCosine μ μ'

/-- Definitional expansion of `IsPartialSummaryRegime`. -/
theorem isPartialSummaryRegime_def {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) :
    IsPartialSummaryRegime S S' ε μ μ' ↔
      |deltaScalar S S' - (1 / 2 : ℝ)| ≤ ε ∧ (4 / 5 : ℝ) < directionalCosine μ μ' := by rfl

/-- Synthetic **lossy** summary regime ($\Delta S \approx 1$ within tolerance $\varepsilon$ and
$\cos_{\mathrm{dir}} > 0.4$). -/
def IsLossySummaryRegime {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) : Prop :=
  |deltaScalar S S' - 1| ≤ ε ∧ (2 / 5 : ℝ) < directionalCosine μ μ'

/-- Definitional expansion of `IsLossySummaryRegime`. -/
theorem isLossySummaryRegime_def {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) :
    IsLossySummaryRegime S S' ε μ μ' ↔
      |deltaScalar S S' - 1| ≤ ε ∧ (2 / 5 : ℝ) < directionalCosine μ μ' := by rfl

/-- Synthetic **off-topic** summary regime ($\Delta S \approx 1$ within tolerance $\varepsilon$ and
$\cos_{\mathrm{dir}} < 0$). -/
def IsOffTopicSummaryRegime {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) : Prop :=
  |deltaScalar S S' - 1| ≤ ε ∧ directionalCosine μ μ' < 0

/-- Definitional expansion of `IsOffTopicSummaryRegime`. -/
theorem isOffTopicSummaryRegime_def {n : ℕ} (S S' ε : ℝ) (μ μ' : EuclideanSpace ℝ (Fin n)) :
    IsOffTopicSummaryRegime S S' ε μ μ' ↔
      |deltaScalar S S' - 1| ≤ ε ∧ directionalCosine μ μ' < 0 := by rfl

/-- Any text summarized by itself (with nonzero mean embedding $\mu \neq 0$) lies in the faithful
summary regime for every tolerance $\varepsilon \ge 0$. -/
theorem isFaithfulSummaryRegime_self {n : ℕ} (S : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ≠ 0) :
    IsFaithfulSummaryRegime S S ε μ μ := by
  refine ⟨?_, ?_⟩
  · simpa using hε
  · rw [directionalCosine_self hμ]; norm_num

/-- A faithful summary ($\cos_{\mathrm{dir}} > 0.9$) cannot lie in the off-topic summary regime
($\cos_{\mathrm{dir}} < 0$). -/
theorem not_isOffTopic_of_isFaithful {n : ℕ} {S S' ε₁ ε₂ : ℝ}
    {μ μ' : EuclideanSpace ℝ (Fin n)} (h : IsFaithfulSummaryRegime S S' ε₁ μ μ') :
    ¬IsOffTopicSummaryRegime S S' ε₂ μ μ' :=
  fun hoff ↦ by linarith [h.2, hoff.2]

/-- A partial summary ($\cos_{\mathrm{dir}} > 0.8$) cannot lie in the off-topic summary regime
($\cos_{\mathrm{dir}} < 0$). -/
theorem not_isOffTopic_of_isPartial {n : ℕ} {S S' ε₁ ε₂ : ℝ}
    {μ μ' : EuclideanSpace ℝ (Fin n)} (h : IsPartialSummaryRegime S S' ε₁ μ μ') :
    ¬IsOffTopicSummaryRegime S S' ε₂ μ μ' :=
  fun hoff ↦ by linarith [h.2, hoff.2]

/-- A lossy summary ($\cos_{\mathrm{dir}} > 0.4$) cannot lie in the off-topic summary regime
($\cos_{\mathrm{dir}} < 0$), separating lossy from off-topic summaries even when both have
$\Delta S \approx 1$. -/
theorem not_isOffTopic_of_isLossy {n : ℕ} {S S' ε₁ ε₂ : ℝ}
    {μ μ' : EuclideanSpace ℝ (Fin n)} (h : IsLossySummaryRegime S S' ε₁ μ μ') :
    ¬IsOffTopicSummaryRegime S S' ε₂ μ μ' :=
  fun hoff ↦ by linarith [h.2, hoff.2]

private lemma norm_toLp_fin2 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_one]

private lemma directionalCosine_e0_toLp_fin2 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    directionalCosine (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = a := by
  have h1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_toLp_fin2 1 0 (by norm_num)
  have h2 : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_toLp_fin2 a b h
  rw [directionalCosine_def, cosineSim_of_norm_eq_one h1 h2,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp

/-- Concrete non-vacuity witness: all four summarization regimes (faithful, partial, lossy, and
off-topic) are simultaneously inhabited by unit-norm Euclidean embeddings in $\mathbb{R}^2$ with
positive tolerance $\varepsilon > 0$. -/
theorem exists_summary_regimes_nonvacuous :
    ∃ (S S_f S_p S_l S_o ε : ℝ)
      (μ μ_f μ_p μ_l μ_o : EuclideanSpace ℝ (Fin 2)),
      0 < ε ∧
        IsFaithfulSummaryRegime S S_f ε μ μ_f ∧
        IsPartialSummaryRegime S S_p ε μ μ_p ∧
        IsLossySummaryRegime S S_l ε μ μ_l ∧
        IsOffTopicSummaryRegime S S_o ε μ μ_o := by
  refine ⟨2, 2, 3 / 2, 1, 1, 1 / 10,
    WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![15 / 17, 8 / 17],
    WithLp.toLp 2 ![3 / 5, 4 / 5], WithLp.toLp 2 ![-1, 0], by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp, ?_⟩
    rw [directionalCosine_e0_toLp_fin2 1 0 (by norm_num)]; norm_num
  · refine ⟨by rw [deltaScalar_def]; norm_num, ?_⟩
    rw [directionalCosine_e0_toLp_fin2 (15 / 17) (8 / 17) (by norm_num)]; norm_num
  · refine ⟨by rw [deltaScalar_def]; norm_num, ?_⟩
    rw [directionalCosine_e0_toLp_fin2 (3 / 5) (4 / 5) (by norm_num)]; norm_num
  · refine ⟨by rw [deltaScalar_def]; norm_num, ?_⟩
    rw [directionalCosine_e0_toLp_fin2 (-1) 0 (by norm_num)]; norm_num

end Papers.arxiv_2606_11222

end
