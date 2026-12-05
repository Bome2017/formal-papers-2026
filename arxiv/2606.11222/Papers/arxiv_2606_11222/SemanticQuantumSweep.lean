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

public import Papers.arxiv_2606_11222.SemanticQuantum

/-!
# Quantum Concatenation Composition and Resolution Sweep (`arXiv:2606.11222`, App. B.3–B.4)

Formalization of **Appendix B.3** ("Composition behavior", lines 481–488) and **Appendix B.4**
("Resolution sweep behavior", lines 489–498) of Dmitriy Kompaneets, *"A Geometric Profile of
Semantic Information in Text: Frame-Conditional Uniqueness and a Trade-Off Triangle for Scalar
Summaries"* (`arXiv:2606.11222v1`), proved under standard Lean axioms.

- **Appendix B.3 (Complete-linkage clique-cover composition)**: defines the genuine geometric
  complete-linkage quantum count `cliqueCoverQuantumCount` ($\kappa_\tau(X)$, minimum size of a
  partition of $X$ into cliques of pairwise cosine distance $< 1 - \tau$) and proves the
  concatenation bounds $\max(\kappa_\tau(X_1), \kappa_\tau(X_2)) \le \kappa_\tau(X_1 \oplus X_2)
  \le \kappa_\tau(X_1) + \kappa_\tau(X_2)$, disjoint additivity, exact-containment lower-bound
  attainment, and shared semantic unit identities.
- **Appendix B.4 (Resolution sweep and Case-1 erratum)**: formalizes sequential threshold
  deduplication `tauQuantumCount` ($m_\tau(X)$), proves that both `cliqueCoverQuantumCount` and
  `tauQuantumCount` are **monotone non-decreasing** in the cosine similarity threshold $\tau$ and
  **antitone** in the cosine-distance threshold $\delta = 1 - \tau$ (reversing the prose direction
  on lines 491 and 495), and exhibits `sweepCounterexampleCloud` on $(0, 1]$.
- **Bridging counterexample**: exhibits `bridgingLeftCloud` and `bridgingRightCloud` at
  $\tau = 7/10$, where sequential/chain merging violates the lower bound
  ($m_{7/10}(X_1 \oplus X_2) = 1 < 2 = \max(m_{7/10}(X_1), m_{7/10}(X_2))$) while complete-linkage
  clique cover attains equality ($\kappa_{7/10}(X_1 \oplus X_2) = 2$).
-/

public section

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_11222

/-! ### Cloud Concatenation and Shared Semantic Units (Appendix B.3) -/

/-- Concatenation $X_1 \oplus X_2 : \mathrm{Fin}(k_1 + k_2) \to \mathbb{R}^n$ of two segment
clouds $X_1$ and $X_2$. -/
def concatCloud {k₁ k₂ n : ℕ} (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n))
    (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)) : Fin (k₁ + k₂) → EuclideanSpace ℝ (Fin n) :=
  Fin.addCases X₁ X₂

theorem concatCloud_def {k₁ k₂ n : ℕ} (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n))
    (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)) : concatCloud X₁ X₂ = Fin.addCases X₁ X₂ := by rfl

@[simp, grind =]
theorem concatCloud_castAdd {k₁ k₂ n : ℕ} (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n))
    (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)) (i : Fin k₁) :
    concatCloud X₁ X₂ (Fin.castAdd k₂ i) = X₁ i := by
  rw [concatCloud_def]; exact Fin.addCases_left i

@[simp, grind =]
theorem concatCloud_natAdd {k₁ k₂ n : ℕ} (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n))
    (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)) (i : Fin k₂) :
    concatCloud X₁ X₂ (Fin.natAdd k₁ i) = X₂ i := by
  rw [concatCloud_def]; exact Fin.addCases_right i

/-- Shared semantic unit gap $m_1 + m_2 - m_{12}$ measuring redundancy absorbed upon concatenating
two texts. -/
def sharedSemanticUnits (m₁ m₂ m₁₂ : ℕ) : ℕ := m₁ + m₂ - m₁₂

theorem sharedSemanticUnits_def (m₁ m₂ m₁₂ : ℕ) :
    sharedSemanticUnits m₁ m₂ m₁₂ = m₁ + m₂ - m₁₂ := by rfl

/-- When $m_{12} \le m_1 + m_2$, `sharedSemanticUnits m₁ m₂ m₁₂ + m₁₂ = m₁ + m₂`. -/
theorem sharedSemanticUnits_add_eq {m₁ m₂ m₁₂ : ℕ} (hle : m₁₂ ≤ m₁ + m₂) :
    sharedSemanticUnits m₁ m₂ m₁₂ + m₁₂ = m₁ + m₂ := by rw [sharedSemanticUnits_def]; omega

/-- When $m_{12} \le m_1 + m_2$, zero shared units holds iff $m_{12} = m_1 + m_2$. -/
theorem sharedSemanticUnits_eq_zero_iff {m₁ m₂ m₁₂ : ℕ} (hle : m₁₂ ≤ m₁ + m₂) :
    sharedSemanticUnits m₁ m₂ m₁₂ = 0 ↔ m₁₂ = m₁ + m₂ := by rw [sharedSemanticUnits_def]; omega

/-- Whenever $\max(m_1, m_2) \le m_{12}$, `sharedSemanticUnits m₁ m₂ m₁₂ ≤ min m₁ m₂`. -/
theorem sharedSemanticUnits_le_min {m₁ m₂ m₁₂ : ℕ} (hmax : max m₁ m₂ ≤ m₁₂) :
    sharedSemanticUnits m₁ m₂ m₁₂ ≤ min m₁ m₂ := by rw [sharedSemanticUnits_def]; omega

/-! ### Complete-Linkage Clique-Cover Quantum Count (Appendix B.3) -/

/-- A cloud $X$ admits a $\tau$-clique cover of size $m$ if segments can be assigned to $m$
clusters such that any two segments in the same cluster have cosine distance $< 1 - \tau$. -/
def IsTauCliqueCover (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) (m : ℕ) : Prop :=
  ∃ assign : Fin k → Fin m,
    ∀ i j : Fin k, assign i = assign j → cosineDist (X i) (X j) < 1 - τ

theorem isTauCliqueCover_def (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    IsTauCliqueCover τ X m ↔
      ∃ assign : Fin k → Fin m,
        ∀ i j : Fin k, assign i = assign j → cosineDist (X i) (X j) < 1 - τ := by rfl

/-- Complete-linkage (clique-cover) quantum count $\kappa_\tau(X)$: minimum number of clusters of
pairwise cosine distance $< 1 - \tau$ covering $X$, falling back to $k$ if no cover exists. -/
def cliqueCoverQuantumCount (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical exact if h : ∃ m, IsTauCliqueCover τ X m then Nat.find h else k

/-- For $\tau < 1$ and nonzero segments, the singleton partition (`id`) is a $\tau$-clique cover of
size $k$. -/
theorem exists_isTauCliqueCover_self {τ : ℝ} (hτ : τ < 1) {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hX : ∀ i : Fin k, X i ≠ 0) :
    IsTauCliqueCover τ X k := by
  refine ⟨id, fun i j hij ↦ ?_⟩
  have heq : i = j := hij
  subst heq; rw [cosineDist_self (hX i)]; linarith

/-- The clique-cover quantum count never exceeds the number of segments: $\kappa_\tau(X) \le k$. -/
theorem cliqueCoverQuantumCount_le_segments (τ : ℝ) {k n : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : cliqueCoverQuantumCount τ X ≤ k := by
  classical
  change (if h : ∃ m, IsTauCliqueCover τ X m then Nat.find h else k) ≤ k
  split_ifs with h
  · rcases h with ⟨m, assign, hassign⟩
    refine Nat.find_min' ⟨m, assign, hassign⟩ ⟨id, fun i j hij ↦ ?_⟩
    have heq : i = j := hij
    subst heq; exact hassign i i rfl
  · exact le_rfl

/-- Any nonempty cloud ($0 < k$) has at least one clique-cover quantum:
$1 \le \kappa_\tau(X)$. -/
theorem one_le_cliqueCoverQuantumCount (τ : ℝ) {k n : ℕ} (hk : 0 < k)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : 1 ≤ cliqueCoverQuantumCount τ X := by
  classical
  change 1 ≤ if h : ∃ m, IsTauCliqueCover τ X m then Nat.find h else k
  split_ifs with h
  · rcases Nat.find_spec h with ⟨assign, _⟩
    exact Fin.pos (assign ⟨0, hk⟩)
  · exact hk

/-- Whenever some $\tau$-clique cover exists, `cliqueCoverQuantumCount τ X` realizes one. -/
theorem cliqueCoverQuantumCount_spec_of_exists {τ : ℝ} {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hex : ∃ m, IsTauCliqueCover τ X m) :
    IsTauCliqueCover τ X (cliqueCoverQuantumCount τ X) := by
  classical
  change IsTauCliqueCover τ X (if h : ∃ m, IsTauCliqueCover τ X m then Nat.find h else k)
  split_ifs
  exact Nat.find_spec hex

/-- Whenever no $\tau$-clique cover exists, `cliqueCoverQuantumCount τ X` falls back to $k$. -/
theorem cliqueCoverQuantumCount_of_not_exists {τ : ℝ} {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hnot : ¬∃ m, IsTauCliqueCover τ X m) :
    cliqueCoverQuantumCount τ X = k := by
  classical
  change (if h : ∃ m, IsTauCliqueCover τ X m then Nat.find h else k) = k
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)

/-- For $\tau < 1$ and nonzero segments, `cliqueCoverQuantumCount τ X` realizes a valid
$\tau$-clique cover of $X$. -/
theorem cliqueCoverQuantumCount_spec {τ : ℝ} (hτ : τ < 1) {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hX : ∀ i : Fin k, X i ≠ 0) :
    IsTauCliqueCover τ X (cliqueCoverQuantumCount τ X) :=
  cliqueCoverQuantumCount_spec_of_exists ⟨k, exists_isTauCliqueCover_self hτ hX⟩

/-- Minimality: any $\tau$-clique cover of size $m$ bounds `cliqueCoverQuantumCount τ X ≤ m`. -/
theorem cliqueCoverQuantumCount_le_of_cover {τ : ℝ} {k n m : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hm : IsTauCliqueCover τ X m) :
    cliqueCoverQuantumCount τ X ≤ m := by
  classical
  have hex : ∃ m', IsTauCliqueCover τ X m' := ⟨m, hm⟩
  change (if h : ∃ m', IsTauCliqueCover τ X m' then Nat.find h else k) ≤ m
  split_ifs
  exact Nat.find_min' hex hm

private lemma concatCloud_ne_zero {k₁ k₂ n : ℕ} {X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)}
    {X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)} (hX₁ : ∀ i, X₁ i ≠ 0) (hX₂ : ∀ j, X₂ j ≠ 0)
    (r : Fin (k₁ + k₂)) : concatCloud X₁ X₂ r ≠ 0 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · rw [concatCloud_castAdd]; exact hX₁ i
  · rw [concatCloud_natAdd]; exact hX₂ j

/-- Concatenation lower bound for complete-linkage clique covers:
$\max(\kappa_\tau(X_1), \kappa_\tau(X_2)) \le \kappa_\tau(X_1 \oplus X_2)$. -/
theorem max_le_cliqueCoverQuantumCount_concatCloud {τ : ℝ} (hτ : τ < 1) {k₁ k₂ n : ℕ}
    {X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)} {X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)}
    (hX₁ : ∀ i, X₁ i ≠ 0) (hX₂ : ∀ j, X₂ j ≠ 0) :
    max (cliqueCoverQuantumCount τ X₁) (cliqueCoverQuantumCount τ X₂) ≤
      cliqueCoverQuantumCount τ (concatCloud X₁ X₂) := by
  rcases cliqueCoverQuantumCount_spec hτ (concatCloud_ne_zero hX₁ hX₂) with ⟨assign, hassign⟩
  refine max_le (cliqueCoverQuantumCount_le_of_cover ⟨fun i ↦ assign (Fin.castAdd k₂ i),
      fun i₁ i₂ h ↦ ?_⟩)
    (cliqueCoverQuantumCount_le_of_cover ⟨fun j ↦ assign (Fin.natAdd k₁ j), fun j₁ j₂ h ↦ ?_⟩)
  · simpa using hassign (Fin.castAdd k₂ i₁) (Fin.castAdd k₂ i₂) h
  · simpa using hassign (Fin.natAdd k₁ j₁) (Fin.natAdd k₁ j₂) h

/-- Concatenation upper bound (subadditivity) for complete-linkage clique covers:
$\kappa_\tau(X_1 \oplus X_2) \le \kappa_\tau(X_1) + \kappa_\tau(X_2)$. -/
theorem cliqueCoverQuantumCount_concatCloud_le_add {τ : ℝ} (hτ : τ < 1) {k₁ k₂ n : ℕ}
    {X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)} {X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)}
    (hX₁ : ∀ i, X₁ i ≠ 0) (hX₂ : ∀ j, X₂ j ≠ 0) :
    cliqueCoverQuantumCount τ (concatCloud X₁ X₂) ≤
      cliqueCoverQuantumCount τ X₁ + cliqueCoverQuantumCount τ X₂ := by
  rcases cliqueCoverQuantumCount_spec hτ hX₁ with ⟨a₁, ha₁⟩
  rcases cliqueCoverQuantumCount_spec hτ hX₂ with ⟨a₂, ha₂⟩
  refine cliqueCoverQuantumCount_le_of_cover
    ⟨Fin.addCases (fun i ↦ Fin.castAdd _ (a₁ i)) (fun j ↦ Fin.natAdd _ (a₂ j)), fun r₁ r₂ ↦ ?_⟩
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) r₁ <;>
    refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) r₂ <;>
    simp only [Fin.addCases_left, Fin.addCases_right, concatCloud_castAdd, concatCloud_natAdd]
  · intro h; exact ha₁ i₁ i₂ (Fin.castAdd_injective _ _ h)
  · intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · intro h; exact ha₂ j₁ j₂ (Fin.natAdd_injective _ _ h)

/-- Disjoint additivity for complete-linkage clique covers: when every cross-pair satisfies
$1 - \tau \le d(X_1(i), X_2(j))$, $\kappa_\tau(X_1 \oplus X_2) = \kappa_\tau(X_1) +
\kappa_\tau(X_2)$. -/
theorem cliqueCoverQuantumCount_concatCloud_eq_add_of_disjoint {τ : ℝ} (hτ : τ < 1) {k₁ k₂ n : ℕ}
    {X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)} {X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)}
    (hX₁ : ∀ i, X₁ i ≠ 0) (hX₂ : ∀ j, X₂ j ≠ 0)
    (hdisj : ∀ i : Fin k₁, ∀ j : Fin k₂, 1 - τ ≤ cosineDist (X₁ i) (X₂ j)) :
    cliqueCoverQuantumCount τ (concatCloud X₁ X₂) =
      cliqueCoverQuantumCount τ X₁ + cliqueCoverQuantumCount τ X₂ := by
  refine le_antisymm (cliqueCoverQuantumCount_concatCloud_le_add hτ hX₁ hX₂) ?_
  set m₁₂ := cliqueCoverQuantumCount τ (concatCloud X₁ X₂)
  rcases cliqueCoverQuantumCount_spec hτ (concatCloud_ne_zero hX₁ hX₂) with ⟨assign, hassign⟩
  let S₁ : Finset (Fin m₁₂) := Finset.univ.image fun i : Fin k₁ ↦ assign (Fin.castAdd k₂ i)
  let S₂ : Finset (Fin m₁₂) := Finset.univ.image fun j : Fin k₂ ↦ assign (Fin.natAdd k₁ j)
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨j, _, hj⟩
    have hlt := hassign (Fin.castAdd k₂ i) (Fin.natAdd k₁ j) hj.symm
    rw [concatCloud_castAdd, concatCloud_natAdd] at hlt
    linarith [hdisj i j]
  have hm₁ : cliqueCoverQuantumCount τ X₁ ≤ S₁.card := by
    refine cliqueCoverQuantumCount_le_of_cover
      ⟨fun i ↦ (S₁.orderIsoOfFin rfl).symm
          ⟨assign (Fin.castAdd k₂ i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
        fun i₁ i₂ heq ↦ ?_⟩
    have hsub := congrArg (S₁.orderIsoOfFin rfl) heq
    simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at hsub
    simpa using hassign (Fin.castAdd k₂ i₁) (Fin.castAdd k₂ i₂) hsub
  have hm₂ : cliqueCoverQuantumCount τ X₂ ≤ S₂.card := by
    refine cliqueCoverQuantumCount_le_of_cover
      ⟨fun j ↦ (S₂.orderIsoOfFin rfl).symm
          ⟨assign (Fin.natAdd k₁ j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
        fun j₁ j₂ heq ↦ ?_⟩
    have hsub := congrArg (S₂.orderIsoOfFin rfl) heq
    simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at hsub
    simpa using hassign (Fin.natAdd k₁ j₁) (Fin.natAdd k₁ j₂) hsub
  have hcard : S₁.card + S₂.card ≤ m₁₂ := by
    rw [← Finset.card_union_of_disjoint hSdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m₁₂)
  omega

/-- Lower-bound attainment under exact containment: if every segment of $X_2$ occurs in $X_1$,
then $\kappa_\tau(X_1 \oplus X_2) = \kappa_\tau(X_1)$. -/
theorem cliqueCoverQuantumCount_concatCloud_eq_left_of_exactContained {τ : ℝ} (hτ : τ < 1)
    {k₁ k₂ n : ℕ} {X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)}
    {X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)} (hX₁ : ∀ i, X₁ i ≠ 0)
    (hcont : ∀ j : Fin k₂, ∃ i : Fin k₁, X₂ j = X₁ i) :
    cliqueCoverQuantumCount τ (concatCloud X₁ X₂) = cliqueCoverQuantumCount τ X₁ := by
  have hX₂ : ∀ j : Fin k₂, X₂ j ≠ 0 := fun j ↦ by
    obtain ⟨i, hi⟩ := hcont j; rw [hi]; exact hX₁ i
  refine le_antisymm ?_
    (le_trans (le_max_left _ _) (max_le_cliqueCoverQuantumCount_concatCloud hτ hX₁ hX₂))
  rcases cliqueCoverQuantumCount_spec hτ hX₁ with ⟨a₁, ha₁⟩
  let φ : Fin k₂ → Fin k₁ := fun j ↦ Classical.choose (hcont j)
  have hφ : ∀ j : Fin k₂, X₂ j = X₁ (φ j) := fun j ↦ Classical.choose_spec (hcont j)
  refine cliqueCoverQuantumCount_le_of_cover
    ⟨Fin.addCases a₁ (fun j ↦ a₁ (φ j)), fun r₁ r₂ ↦ ?_⟩
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) r₁ <;>
    refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) r₂ <;>
    simp only [Fin.addCases_left, Fin.addCases_right, concatCloud_castAdd, concatCloud_natAdd]
  · intro h; exact ha₁ i₁ i₂ h
  · intro h; rw [hφ j₂]; exact ha₁ i₁ (φ j₂) h
  · intro h; rw [hφ j₁]; exact ha₁ (φ j₁) i₂ h
  · intro h; rw [hφ j₁, hφ j₂]; exact ha₁ (φ j₁) (φ j₂) h

/-- Monotonicity of `cliqueCoverQuantumCount`: $\tau \mapsto \kappa_\tau(X)$ is monotone
non-decreasing in the cosine similarity threshold $\tau$. -/
theorem cliqueCoverQuantumCount_mono {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    Monotone (fun τ ↦ cliqueCoverQuantumCount τ X) := by
  intro τ₁ τ₂ hτ
  dsimp only
  by_cases h₂ : ∃ m, IsTauCliqueCover τ₂ X m
  · rcases cliqueCoverQuantumCount_spec_of_exists h₂ with ⟨assign, hassign⟩
    exact cliqueCoverQuantumCount_le_of_cover
      ⟨assign, fun i j hij ↦ lt_of_lt_of_le (hassign i j hij) (by linarith)⟩
  · rw [cliqueCoverQuantumCount_of_not_exists h₂]
    exact cliqueCoverQuantumCount_le_segments τ₁ X

/-- As a function of the cosine-distance threshold $\delta = 1 - \tau$,
$\delta \mapsto \kappa_{1 - \delta}(X)$ is antitone (monotone non-increasing). -/
theorem cliqueCoverQuantumCount_antitone_distThreshold {k n : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    Antitone (fun δ ↦ cliqueCoverQuantumCount (1 - δ) X) :=
  fun _ _ hδ ↦ cliqueCoverQuantumCount_mono X (sub_le_sub_left hδ 1)

/-- If every pair of segments in a nonempty cloud lies within cosine distance $< 1 - \tau$,
then `cliqueCoverQuantumCount τ X = 1`. -/
theorem cliqueCoverQuantumCount_eq_one_of_forall_cosineDist_lt {τ : ℝ} {k n : ℕ} (hk : 0 < k)
    {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (hlt : ∀ i j : Fin k, cosineDist (X i) (X j) < 1 - τ) :
    cliqueCoverQuantumCount τ X = 1 :=
  le_antisymm
    (cliqueCoverQuantumCount_le_of_cover ⟨fun _ ↦ 0, fun i j _ ↦ hlt i j⟩)
    (one_le_cliqueCoverQuantumCount τ hk X)

/-- If a nonzero cloud $X$ is $\tau$-deduplicated ($\tau < 1$), then
`cliqueCoverQuantumCount τ X = k`. -/
theorem cliqueCoverQuantumCount_eq_card_of_isTauDeduplicated {τ : ℝ} (hτ : τ < 1) {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)} (hX : ∀ i : Fin k, X i ≠ 0)
    (hdedup : IsTauDeduplicated τ X) : cliqueCoverQuantumCount τ X = k := by
  refine le_antisymm (cliqueCoverQuantumCount_le_segments τ X) ?_
  rcases cliqueCoverQuantumCount_spec hτ hX with ⟨assign, hassign⟩
  have hded := (isTauDeduplicated_def τ X).mp hdedup
  have hinj : Function.Injective assign := by
    intro i j hij
    by_contra hne
    linarith [hassign i j hij, hded i j hne]
  simpa using Fintype.card_le_of_injective assign hinj

/-! ### Appendix B.4: Sequential Deduplication, $\tau$-Curve, and Sweep Erratum -/

/-- Canonical sequential $\tau$-deduplicated representative index finset: segment $i$ is retained
iff its cosine distance to every preceding segment $j < i$ is at least $1 - \tau$. -/
def tauRepFinset (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ ∀ j : Fin k, j < i → 1 - τ ≤ cosineDist (X i) (X j)

theorem tauRepFinset_def (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    tauRepFinset τ X =
      Finset.univ.filter fun i : Fin k ↦
        ∀ j : Fin k, j < i → 1 - τ ≤ cosineDist (X i) (X j) := by rfl

@[simp, grind =]
theorem mem_tauRepFinset {τ : ℝ} {k n : ℕ} {X : Fin k → EuclideanSpace ℝ (Fin n)} {i : Fin k} :
    i ∈ tauRepFinset τ X ↔ ∀ j : Fin k, j < i → 1 - τ ≤ cosineDist (X i) (X j) := by
  rw [tauRepFinset_def, Finset.mem_filter]; simp

/-- Sequential $\tau$-curve quantum count $m_\tau(X) = |\mathrm{tauRepFinset}\,\tau\, X|$. -/
def tauQuantumCount (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) : ℕ :=
  (tauRepFinset τ X).card

theorem tauQuantumCount_def (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    tauQuantumCount τ X = (tauRepFinset τ X).card := by rfl

/-- For any nonempty segment cloud ($0 < k$), index `0` belongs to `tauRepFinset τ X`. -/
theorem zero_mem_tauRepFinset (τ : ℝ) {k n : ℕ} (hk : 0 < k)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : ⟨0, hk⟩ ∈ tauRepFinset τ X :=
  mem_tauRepFinset.mpr fun j hj ↦ False.elim (Nat.not_lt_zero j.val hj)

/-- For any nonempty segment cloud ($0 < k$), `1 ≤ tauQuantumCount τ X`. -/
theorem one_le_tauQuantumCount (τ : ℝ) {k n : ℕ} (hk : 0 < k)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : 1 ≤ tauQuantumCount τ X := by
  rw [tauQuantumCount_def]; exact Finset.card_pos.mpr ⟨⟨0, hk⟩, zero_mem_tauRepFinset τ hk X⟩

/-- The sequential quantum count never exceeds the number of segments:
`tauQuantumCount τ X ≤ k`. -/
theorem tauQuantumCount_le_segments (τ : ℝ) {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    tauQuantumCount τ X ≤ k := by
  rw [tauQuantumCount_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)

/-- Any two distinct indices in `tauRepFinset τ X` have cosine distance at least $1 - \tau$. -/
theorem tauRepFinset_pairwise_dedup {τ : ℝ} {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    {i j : Fin k} (hi : i ∈ tauRepFinset τ X) (hj : j ∈ tauRepFinset τ X) (hij : i ≠ j) :
    1 - τ ≤ cosineDist (X i) (X j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [cosineDist_comm]; exact (mem_tauRepFinset.mp hj) i hlt
  · exact (mem_tauRepFinset.mp hi) j hgt

/-- Lower boundary behavior: if every segment $i \neq 0$ lies within cosine distance $< 1 - \tau$
of segment $0$, then `tauQuantumCount τ X = 1`. -/
theorem tauQuantumCount_eq_one_of_forall_cosineDist_lt {τ : ℝ} {k n : ℕ} (hk : 0 < k)
    {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (hlt : ∀ i : Fin k, i ≠ ⟨0, hk⟩ → cosineDist (X i) (X ⟨0, hk⟩) < 1 - τ) :
    tauQuantumCount τ X = 1 := by
  have hsub : tauRepFinset τ X = {⟨0, hk⟩} := by
    ext i; rw [Finset.mem_singleton]; constructor
    · intro hi; by_contra hne
      have hpos : (⟨0, hk⟩ : Fin k) < i := Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz)
      linarith [(mem_tauRepFinset.mp hi) ⟨0, hk⟩ hpos, hlt i hne]
    · rintro rfl; exact zero_mem_tauRepFinset τ hk X
  rw [tauQuantumCount_def, hsub, Finset.card_singleton]

/-- Whenever $\tau < -1$, every nonempty cloud collapses to `tauQuantumCount τ X = 1`. -/
theorem tauQuantumCount_eq_one_of_lt_neg_one {τ : ℝ} (hτ : τ < -1) {k n : ℕ} (hk : 0 < k)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : tauQuantumCount τ X = 1 :=
  tauQuantumCount_eq_one_of_forall_cosineDist_lt hk fun i _ ↦
    by linarith [cosineDist_le_two (X i) (X ⟨0, hk⟩)]

/-- Upper boundary behavior: if every pair $j < i$ satisfies
$1 - \tau < \mathrm{cosineDist}(X_i, X_j)$, then `tauQuantumCount τ X = k`. -/
theorem tauQuantumCount_eq_card_of_forall_lt_cosineDist {τ : ℝ} {k n : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin n)}
    (hlt : ∀ i j : Fin k, j < i → 1 - τ < cosineDist (X i) (X j)) :
    tauQuantumCount τ X = k := by
  have huniv : tauRepFinset τ X = Finset.univ := by
    ext i; simp only [mem_tauRepFinset, Finset.mem_univ, iff_true]
    exact fun j hj ↦ (hlt i j hj).le
  rw [tauQuantumCount_def, huniv, Finset.card_univ, Fintype.card_fin]

/-- Whenever $\tau > 1$, `tauQuantumCount τ X = k`. -/
theorem tauQuantumCount_eq_card_of_one_lt {τ : ℝ} (hτ : 1 < τ) {k n : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : tauQuantumCount τ X = k :=
  tauQuantumCount_eq_card_of_forall_lt_cosineDist fun i j _ ↦
    by linarith [cosineDist_nonneg (X i) (X j)]

/-- For a nonempty cloud ($0 < k$), `tauQuantumCount τ X` is $\tau$-saturated iff
`IsTauDeduplicated τ X`. -/
theorem isTauSaturated_tauQuantumCount_iff {τ : ℝ} {k n : ℕ} (hk : 0 < k)
    (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsTauSaturated (tauQuantumCount τ X) k ↔ IsTauDeduplicated τ X := by
  rw [isTauSaturated_iff_eq hk, tauQuantumCount_def, isTauDeduplicated_def]; constructor
  · intro hcard
    have huniv : tauRepFinset τ X = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    exact fun i j hij ↦
      tauRepFinset_pairwise_dedup X (huniv ▸ Finset.mem_univ i) (huniv ▸ Finset.mem_univ j) hij
  · intro hdedup
    have huniv : tauRepFinset τ X = Finset.univ := by
      ext i; simp only [mem_tauRepFinset, Finset.mem_univ, iff_true]
      exact fun j hj ↦ hdedup i j hj.ne'
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of `tauRepFinset` in the similarity threshold $\tau$. -/
theorem tauRepFinset_mono {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {k n : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : tauRepFinset τ₁ X ⊆ tauRepFinset τ₂ X :=
  fun _ hi ↦ mem_tauRepFinset.mpr fun j hj ↦ by linarith [mem_tauRepFinset.mp hi j hj]

/-- The sequential $\tau$-curve $\tau \mapsto m_\tau(X)$ is monotone non-decreasing in $\tau$. -/
theorem tauQuantumCount_mono {k n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n)) :
    Monotone (fun τ ↦ tauQuantumCount τ X) := by
  intro τ₁ τ₂ hτ
  dsimp only
  rw [tauQuantumCount_def, tauQuantumCount_def]
  exact Finset.card_le_card (tauRepFinset_mono hτ X)

/-- As a function of the cosine-distance merge threshold $\delta = 1 - \tau$,
$\delta \mapsto m_{1 - \delta}(X)$ is antitone (monotone non-increasing). -/
theorem tauQuantumCount_antitone_distThreshold {k n : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin n)) : Antitone (fun δ ↦ tauQuantumCount (1 - δ) X) :=
  fun _ _ hδ ↦ tauQuantumCount_mono X (sub_le_sub_left hδ 1)

private lemma castAdd_mem_tauRepFinset_concatCloud {τ : ℝ} {k₁ k₂ n : ℕ}
    (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)) (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n))
    (i : Fin k₁) :
    Fin.castAdd k₂ i ∈ tauRepFinset τ (concatCloud X₁ X₂) ↔ i ∈ tauRepFinset τ X₁ := by
  rw [mem_tauRepFinset, mem_tauRepFinset]; constructor
  · intro h j hj; simpa using h (Fin.castAdd k₂ j) (Fin.strictMono_castAdd k₂ hj)
  · intro h r hr
    have hr_lt : r.val < k₁ := lt_trans hr i.isLt
    have hr_eq : Fin.castAdd k₂ ⟨r.val, hr_lt⟩ = r := Fin.ext rfl
    rw [← hr_eq, concatCloud_castAdd, concatCloud_castAdd]; exact h ⟨r.val, hr_lt⟩ hr

private lemma natAdd_mem_tauRepFinset_concatCloud {τ : ℝ} {k₁ k₂ n : ℕ}
    (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)) (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n))
    (i : Fin k₂) :
    Fin.natAdd k₁ i ∈ tauRepFinset τ (concatCloud X₁ X₂) ↔
      (∀ j₁ : Fin k₁, 1 - τ ≤ cosineDist (X₂ i) (X₁ j₁)) ∧ i ∈ tauRepFinset τ X₂ := by
  rw [mem_tauRepFinset, mem_tauRepFinset]; constructor
  · intro h; refine ⟨fun j₁ ↦ ?_, fun j₂ hj₂ ↦ ?_⟩
    · simpa using h (Fin.castAdd k₂ j₁) (by change j₁.val < k₁ + i.val; omega)
    · simpa using h (Fin.natAdd k₁ j₂) (by change k₁ + j₂.val < k₁ + i.val; omega)
  · rintro ⟨hleft, hright⟩ r hr
    by_cases hr1 : r.val < k₁
    · have hr_eq : Fin.castAdd k₂ ⟨r.val, hr1⟩ = r := Fin.ext rfl
      rw [← hr_eq, concatCloud_natAdd, concatCloud_castAdd]; exact hleft ⟨r.val, hr1⟩
    · have hr2 : r.val - k₁ < k₂ := by have hr_lt : r.val < k₁ + i.val := hr; omega
      have hr_eq : Fin.natAdd k₁ ⟨r.val - k₁, hr2⟩ = r := Fin.ext (by simp; omega)
      rw [← hr_eq, concatCloud_natAdd, concatCloud_natAdd]
      exact hright ⟨r.val - k₁, hr2⟩
        (by change r.val - k₁ < i.val; have : r.val < k₁ + i.val := hr; omega)

private lemma mem_tauRepFinset_concatCloud_subset {τ : ℝ} {k₁ k₂ n : ℕ}
    (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)) (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n))
    {r : Fin (k₁ + k₂)} (hr : r ∈ tauRepFinset τ (concatCloud X₁ X₂)) :
    (∃ i ∈ tauRepFinset τ X₁, Fin.castAdd k₂ i = r) ∨
      (∃ j ∈ tauRepFinset τ X₂,
        (∀ j₁ : Fin k₁, 1 - τ ≤ cosineDist (X₂ j) (X₁ j₁)) ∧ Fin.natAdd k₁ j = r) := by
  by_cases hr1 : r.val < k₁
  · have hr_eq : Fin.castAdd k₂ ⟨r.val, hr1⟩ = r := Fin.ext rfl; rw [← hr_eq] at hr
    exact Or.inl ⟨⟨r.val, hr1⟩, (castAdd_mem_tauRepFinset_concatCloud X₁ X₂ _).mp hr, hr_eq⟩
  · have hr2 : r.val - k₁ < k₂ := by have := r.isLt; omega
    have hr_eq : Fin.natAdd k₁ ⟨r.val - k₁, hr2⟩ = r := Fin.ext (by simp; omega)
    rw [← hr_eq] at hr; have hmem := (natAdd_mem_tauRepFinset_concatCloud X₁ X₂ _).mp hr
    exact Or.inr ⟨⟨r.val - k₁, hr2⟩, hmem.2, hmem.1, hr_eq⟩

/-- For sequential deduplication under cloud concatenation,
`tauQuantumCount τ X₁ ≤ tauQuantumCount τ (concatCloud X₁ X₂)`. -/
theorem tauQuantumCount_left_le_concatCloud (τ : ℝ) {k₁ k₂ n : ℕ}
    (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)) (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)) :
    tauQuantumCount τ X₁ ≤ tauQuantumCount τ (concatCloud X₁ X₂) := by
  rw [tauQuantumCount_def, tauQuantumCount_def]
  have hsub : (tauRepFinset τ X₁).image (Fin.castAdd k₂) ⊆ tauRepFinset τ (concatCloud X₁ X₂) :=
    fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact (castAdd_mem_tauRepFinset_concatCloud X₁ X₂ i).mpr hi
  calc (tauRepFinset τ X₁).card
      = ((tauRepFinset τ X₁).image (Fin.castAdd k₂)).card :=
        (Finset.card_image_of_injective _ (Fin.castAdd_injective k₁ k₂)).symm
    _ ≤ (tauRepFinset τ (concatCloud X₁ X₂)).card := Finset.card_le_card hsub

/-- Subadditivity of `tauQuantumCount` under cloud concatenation:
`tauQuantumCount τ (concatCloud X₁ X₂) ≤ tauQuantumCount τ X₁ + tauQuantumCount τ X₂`. -/
theorem tauQuantumCount_concatCloud_le_add (τ : ℝ) {k₁ k₂ n : ℕ}
    (X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)) (X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)) :
    tauQuantumCount τ (concatCloud X₁ X₂) ≤ tauQuantumCount τ X₁ + tauQuantumCount τ X₂ := by
  rw [tauQuantumCount_def, tauQuantumCount_def, tauQuantumCount_def]
  have hsub : tauRepFinset τ (concatCloud X₁ X₂) ⊆
      (tauRepFinset τ X₁).image (Fin.castAdd k₂) ∪
        (tauRepFinset τ X₂).image (Fin.natAdd k₁) := fun r hr ↦ by
    rcases mem_tauRepFinset_concatCloud_subset X₁ X₂ hr with ⟨i, hi, rfl⟩ | ⟨j, hj, _, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  calc (tauRepFinset τ (concatCloud X₁ X₂)).card
      ≤ ((tauRepFinset τ X₁).image (Fin.castAdd k₂) ∪
          (tauRepFinset τ X₂).image (Fin.natAdd k₁)).card := Finset.card_le_card hsub
    _ ≤ ((tauRepFinset τ X₁).image (Fin.castAdd k₂)).card +
          ((tauRepFinset τ X₂).image (Fin.natAdd k₁)).card := Finset.card_union_le _ _
    _ = (tauRepFinset τ X₁).card + (tauRepFinset τ X₂).card := by
        rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k₁ k₂),
          Finset.card_image_of_injective _ (Fin.natAdd_injective k₂ k₁)]

/-- If every segment of $X_2$ lies within cosine distance $< 1 - \tau$ of some segment of $X_1$,
then `tauQuantumCount τ (concatCloud X₁ X₂) = tauQuantumCount τ X₁`. -/
theorem tauQuantumCount_concatCloud_eq_left_of_contained {τ : ℝ} {k₁ k₂ n : ℕ}
    {X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)} {X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)}
    (hcont : ∀ i : Fin k₂, ∃ j : Fin k₁, cosineDist (X₂ i) (X₁ j) < 1 - τ) :
    tauQuantumCount τ (concatCloud X₁ X₂) = tauQuantumCount τ X₁ := by
  rw [tauQuantumCount_def, tauQuantumCount_def]
  have heq : tauRepFinset τ (concatCloud X₁ X₂) = (tauRepFinset τ X₁).image (Fin.castAdd k₂) := by
    ext r; constructor
    · intro hr
      rcases mem_tauRepFinset_concatCloud_subset X₁ X₂ hr with ⟨i, hi, rfl⟩ | ⟨j, _, hleft, _⟩
      · exact Finset.mem_image_of_mem _ hi
      · obtain ⟨j₁, hj₁⟩ := hcont j; linarith [hleft j₁]
    · intro hr; rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact (castAdd_mem_tauRepFinset_concatCloud X₁ X₂ i).mpr hi
  rw [heq, Finset.card_image_of_injective _ (Fin.castAdd_injective k₁ k₂)]

/-- If every cross-pair between $X_1$ and $X_2$ has cosine distance $\ge 1 - \tau$, then
`tauQuantumCount τ (concatCloud X₁ X₂) = tauQuantumCount τ X₁ + tauQuantumCount τ X₂`. -/
theorem tauQuantumCount_concatCloud_eq_add_of_disjoint {τ : ℝ} {k₁ k₂ n : ℕ}
    {X₁ : Fin k₁ → EuclideanSpace ℝ (Fin n)} {X₂ : Fin k₂ → EuclideanSpace ℝ (Fin n)}
    (hdisj : ∀ j : Fin k₁, ∀ i : Fin k₂, 1 - τ ≤ cosineDist (X₂ i) (X₁ j)) :
    tauQuantumCount τ (concatCloud X₁ X₂) = tauQuantumCount τ X₁ + tauQuantumCount τ X₂ := by
  rw [tauQuantumCount_def, tauQuantumCount_def, tauQuantumCount_def]
  have heq : tauRepFinset τ (concatCloud X₁ X₂) =
      (tauRepFinset τ X₁).image (Fin.castAdd k₂) ∪
        (tauRepFinset τ X₂).image (Fin.natAdd k₁) := by
    ext r; constructor
    · intro hr
      rcases mem_tauRepFinset_concatCloud_subset X₁ X₂ hr with ⟨i, hi, rfl⟩ | ⟨j, hj, _, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
    · intro hr
      rcases Finset.mem_union.mp hr with hrL | hrR
      · rcases Finset.mem_image.mp hrL with ⟨i, hi, rfl⟩
        exact (castAdd_mem_tauRepFinset_concatCloud X₁ X₂ i).mpr hi
      · rcases Finset.mem_image.mp hrR with ⟨i, hi, rfl⟩
        exact (natAdd_mem_tauRepFinset_concatCloud X₁ X₂ i).mpr ⟨fun j ↦ hdisj j i, hi⟩
  have hdisj_img : Disjoint ((tauRepFinset τ X₁).image (Fin.castAdd k₂))
      ((tauRepFinset τ X₂).image (Fin.natAdd k₁)) := by
    rw [Finset.disjoint_left]; intro r hrL hrR
    rcases Finset.mem_image.mp hrL with ⟨i₁, _, rfl⟩; rcases Finset.mem_image.mp hrR with ⟨i₂, _, h⟩
    have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  rw [heq, Finset.card_union_of_disjoint hdisj_img,
    Finset.card_image_of_injective _ (Fin.castAdd_injective k₁ k₂),
    Finset.card_image_of_injective _ (Fin.natAdd_injective k₂ k₁)]

/-! ### Concrete Sweep and Bridging Counterexamples -/

private lemma norm_toLp2 {x y : ℝ} (hsq : x ^ 2 + y ^ 2 = 1) :
    ‖WithLp.toLp 2 ![x, y]‖ = 1 := by
  have h : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simpa using hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y])]

private lemma ne_zero_toLp2 {x y : ℝ} (hsq : x ^ 2 + y ^ 2 = 1) :
    WithLp.toLp 2 ![x, y] ≠ 0 := by
  intro h; have hn := norm_toLp2 hsq; rw [h, norm_zero] at hn; norm_num at hn

private lemma cosineDist_toLp2 {x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 = 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 = 1) :
    cosineDist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) =
      1 - (x₁ * x₂ + y₁ * y₂) := by
  rw [cosineDist_of_norm_eq_one (norm_toLp2 h₁) (norm_toLp2 h₂), EuclideanSpace.inner_toLp_toLp,
    dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma norm_toLp3 {x y z : ℝ} (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖WithLp.toLp 2 ![x, y, z]‖ = 1 := by
  have h : ‖WithLp.toLp 2 ![x, y, z]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simpa using hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z])]

private lemma cosineDist_toLp3 {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    cosineDist (WithLp.toLp 2 ![x₁, y₁, z₁]) (WithLp.toLp 2 ![x₂, y₂, z₂]) =
      1 - (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) := by
  rw [cosineDist_of_norm_eq_one (norm_toLp3 h₁) (norm_toLp3 h₂), EuclideanSpace.inner_toLp_toLp,
    dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- On `redundantMergeCloud`, sequential deduplication at $\tau = 7/10$ yields $3$ quanta. -/
theorem tauQuantumCount_redundantMergeCloud :
    tauQuantumCount (7 / 10) redundantMergeCloud = 3 := by
  have hrep : tauRepFinset (7 / 10) redundantMergeCloud = {0, 2, 3} := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, iff_false]
      intro hmem; have hle := (mem_tauRepFinset.mp hmem) 0 (by decide)
      rw [redundantMergeCloud_def] at hle
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      rw [cosineDist_toLp3 (by norm_num) (by norm_num)] at hle; norm_num at hle
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, iff_true, true_or,
        or_true, mem_tauRepFinset]
      intro j hj
      have hjl : j = 0 ∨ j = 1 := by have : j.val < 2 := hj; fin_cases j <;> simp_all
      rw [redundantMergeCloud_def]
      rcases hjl with rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      all_goals rw [cosineDist_toLp3 (by norm_num) (by norm_num)]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, iff_true, or_true,
        mem_tauRepFinset]
      intro j hj
      have hjl : j = 0 ∨ j = 1 ∨ j = 2 := by have : j.val < 3 := hj; fin_cases j <;> simp_all
      rw [redundantMergeCloud_def]
      rcases hjl with rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      all_goals rw [cosineDist_toLp3 (by norm_num) (by norm_num)]; norm_num
  rw [tauQuantumCount_def, hrep]; decide

/-- Explicit 2-segment cloud in $\mathbb{R}^2$ with $v_0 = (1, 0)$ and $v_1 = (3/5, 4/5)$, so
$\cos(v_0, v_1) = 3/5$ and $\mathrm{cosineDist}(v_0, v_1) = 2/5$. -/
def sweepCounterexampleCloud : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ)]]

theorem sweepCounterexampleCloud_def :
    sweepCounterexampleCloud =
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ)]] := by rfl

/-- Cosine similarity between the two segments of `sweepCounterexampleCloud` equals $3/5$. -/
theorem cosineSim_sweepCounterexampleCloud :
    cosineSim (sweepCounterexampleCloud 0) (sweepCounterexampleCloud 1) = 3 / 5 := by
  rw [sweepCounterexampleCloud_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [cosineSim_of_norm_eq_one (norm_toLp2 (by norm_num)) (norm_toLp2 (by norm_num)),
    EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]; norm_num

/-- Cosine distance between the two segments of `sweepCounterexampleCloud` equals $2/5$. -/
theorem cosineDist_sweepCounterexampleCloud :
    cosineDist (sweepCounterexampleCloud 0) (sweepCounterexampleCloud 1) = 2 / 5 := by
  rw [cosineDist_def, cosineSim_sweepCounterexampleCloud]; norm_num

/-- At $\tau = 1/2$, `tauQuantumCount (1 / 2) sweepCounterexampleCloud = 1`. -/
theorem tauQuantumCount_sweepCounterexampleCloud_half :
    tauQuantumCount (1 / 2) sweepCounterexampleCloud = 1 := by
  refine tauQuantumCount_eq_one_of_forall_cosineDist_lt (by decide) fun i hi ↦ ?_
  have hcases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hcases with rfl | rfl
  · exact False.elim (hi rfl)
  · change cosineDist (sweepCounterexampleCloud 1) (sweepCounterexampleCloud 0) < 1 - 1 / 2
    rw [cosineDist_comm, cosineDist_sweepCounterexampleCloud]; norm_num

/-- At $\tau = 7/10$, `tauQuantumCount (7 / 10) sweepCounterexampleCloud = 2`. -/
theorem tauQuantumCount_sweepCounterexampleCloud_seven_tenths :
    tauQuantumCount (7 / 10) sweepCounterexampleCloud = 2 := by
  refine tauQuantumCount_eq_card_of_forall_lt_cosineDist fun i j hj ↦ ?_
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj' : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact False.elim (lt_irrefl _ hj)
  · exact False.elim (Nat.not_lt_zero _ hj)
  · change 1 - 7 / 10 < cosineDist (sweepCounterexampleCloud 1) (sweepCounterexampleCloud 0)
    rw [cosineDist_comm, cosineDist_sweepCounterexampleCloud]; norm_num
  · exact False.elim (lt_irrefl _ hj)

/-- Counterexample to monotone non-increasing $\tau$-sweep prose: `tauQuantumCount` is not
antitone on $\tau \in (0, 1]$, since $m_{1/2} = 1 < 2 = m_{7/10}$. -/
theorem tauQuantumCount_not_antitone_on_Ioc :
    ¬ ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Set.Ioc 0 1 → τ₂ ∈ Set.Ioc 0 1 → τ₁ ≤ τ₂ →
      tauQuantumCount τ₂ sweepCounterexampleCloud ≤
        tauQuantumCount τ₁ sweepCounterexampleCloud := by
  intro hanti
  have hle := hanti (1 / 2) (7 / 10) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)
  rw [tauQuantumCount_sweepCounterexampleCloud_half,
    tauQuantumCount_sweepCounterexampleCloud_seven_tenths] at hle; omega

private lemma sweepCounterexampleCloud_ne_zero (i : Fin 2) : sweepCounterexampleCloud i ≠ 0 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rw [sweepCounterexampleCloud_def]
  rcases hi with rfl | rfl <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact ne_zero_toLp2 (by norm_num)
  · exact ne_zero_toLp2 (by norm_num)

/-- At $\tau = 1/2$, `cliqueCoverQuantumCount (1 / 2) sweepCounterexampleCloud = 1`. -/
theorem cliqueCoverQuantumCount_sweepCounterexampleCloud_half :
    cliqueCoverQuantumCount (1 / 2) sweepCounterexampleCloud = 1 := by
  refine cliqueCoverQuantumCount_eq_one_of_forall_cosineDist_lt (by decide) fun i j ↦ ?_
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rw [cosineDist_self (sweepCounterexampleCloud_ne_zero 0)]; norm_num
  · rw [cosineDist_sweepCounterexampleCloud]; norm_num
  · rw [cosineDist_comm, cosineDist_sweepCounterexampleCloud]; norm_num
  · rw [cosineDist_self (sweepCounterexampleCloud_ne_zero 1)]; norm_num

/-- At $\tau = 7/10$, `cliqueCoverQuantumCount (7 / 10) sweepCounterexampleCloud = 2`. -/
theorem cliqueCoverQuantumCount_sweepCounterexampleCloud_seven_tenths :
    cliqueCoverQuantumCount (7 / 10) sweepCounterexampleCloud = 2 := by
  refine cliqueCoverQuantumCount_eq_card_of_isTauDeduplicated (by norm_num)
    sweepCounterexampleCloud_ne_zero ((isTauDeduplicated_def _ _).mpr fun i j hij ↦ ?_)
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact False.elim (hij rfl)
  · rw [cosineDist_sweepCounterexampleCloud]; norm_num
  · rw [cosineDist_comm, cosineDist_sweepCounterexampleCloud]; norm_num
  · exact False.elim (hij rfl)

/-- Complete-linkage `cliqueCoverQuantumCount` is likewise not antitone on $\tau \in (0, 1]$,
since $\kappa_{1/2} = 1 < 2 = \kappa_{7/10}$ on `sweepCounterexampleCloud`. -/
theorem cliqueCoverQuantumCount_not_antitone_on_Ioc :
    ¬ ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Set.Ioc 0 1 → τ₂ ∈ Set.Ioc 0 1 → τ₁ ≤ τ₂ →
      cliqueCoverQuantumCount τ₂ sweepCounterexampleCloud ≤
        cliqueCoverQuantumCount τ₁ sweepCounterexampleCloud := by
  intro hanti
  have hle := hanti (1 / 2) (7 / 10) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)
  rw [cliqueCoverQuantumCount_sweepCounterexampleCloud_half,
    cliqueCoverQuantumCount_sweepCounterexampleCloud_seven_tenths] at hle; omega

/-- Single-segment bridging cloud $X_1 = [(1, 0)]$ in $\mathbb{R}^2$. -/
def bridgingLeftCloud : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(1 : ℝ), 0]]

theorem bridgingLeftCloud_def :
    bridgingLeftCloud = ![WithLp.toLp 2 ![(1 : ℝ), 0]] := by rfl

/-- Two-segment cloud $X_2 = [(4/5, 3/5), (4/5, -3/5)]$ in $\mathbb{R}^2$ at mutual cosine
distance $18/25 > 3/10$, each within cosine distance $1/5 < 3/10$ of $(1, 0)$. -/
def bridgingRightCloud : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(4 / 5 : ℝ), (3 / 5 : ℝ)], WithLp.toLp 2 ![(4 / 5 : ℝ), -(3 / 5 : ℝ)]]

theorem bridgingRightCloud_def :
    bridgingRightCloud =
      ![WithLp.toLp 2 ![(4 / 5 : ℝ), (3 / 5 : ℝ)],
        WithLp.toLp 2 ![(4 / 5 : ℝ), -(3 / 5 : ℝ)]] := by rfl

private lemma bridgingLeftCloud_ne_zero (i : Fin 1) : bridgingLeftCloud i ≠ 0 := by
  fin_cases i; rw [bridgingLeftCloud_def]; exact ne_zero_toLp2 (by norm_num)

private lemma bridgingRightCloud_ne_zero (i : Fin 2) : bridgingRightCloud i ≠ 0 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rw [bridgingRightCloud_def]
  rcases hi with rfl | rfl <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact ne_zero_toLp2 (by norm_num)
  · exact ne_zero_toLp2 (by norm_num)

/-- Bridging counterexample for sequential/chain merging at $\tau = 7/10$: `bridgingRightCloud`
has $2$ quanta, yet prepending the bridging segment $(1, 0)$ collapses the sequential count to
$1 < \max(1, 2)$. -/
theorem tauQuantumCount_bridging_lower_bound_fails :
    tauQuantumCount (7 / 10) bridgingRightCloud = 2 ∧
      tauQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) = 1 ∧
      tauQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) <
        max (tauQuantumCount (7 / 10) bridgingLeftCloud)
          (tauQuantumCount (7 / 10) bridgingRightCloud) := by
  have hR : tauQuantumCount (7 / 10) bridgingRightCloud = 2 := by
    refine tauQuantumCount_eq_card_of_forall_lt_cosineDist fun i j hj ↦ ?_
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj' : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact False.elim (lt_irrefl _ hj)
    · exact False.elim (Nat.not_lt_zero _ hj)
    · rw [bridgingRightCloud_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
    · exact False.elim (lt_irrefl _ hj)
  have hC : tauQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) = 1 := by
    refine tauQuantumCount_eq_one_of_forall_cosineDist_lt (by decide) fun i hi ↦ ?_
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have h0 : concatCloud bridgingLeftCloud bridgingRightCloud ⟨0, by decide⟩ =
        WithLp.toLp 2 ![(1 : ℝ), 0] := by
      change concatCloud bridgingLeftCloud bridgingRightCloud (Fin.castAdd 2 0) = _
      rw [concatCloud_castAdd, bridgingLeftCloud_def]; rfl
    rcases hi' with rfl | rfl | rfl
    · exact False.elim (hi rfl)
    · have h1 : concatCloud bridgingLeftCloud bridgingRightCloud 1 =
          WithLp.toLp 2 ![(4 / 5 : ℝ), (3 / 5 : ℝ)] := by
        change concatCloud bridgingLeftCloud bridgingRightCloud (Fin.natAdd 1 0) = _
        rw [concatCloud_natAdd, bridgingRightCloud_def]; rfl
      rw [h1, h0, cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
    · have h2 : concatCloud bridgingLeftCloud bridgingRightCloud 2 =
          WithLp.toLp 2 ![(4 / 5 : ℝ), -(3 / 5 : ℝ)] := by
        change concatCloud bridgingLeftCloud bridgingRightCloud (Fin.natAdd 1 1) = _
        rw [concatCloud_natAdd, bridgingRightCloud_def]; rfl
      rw [h2, h0, cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
  refine ⟨hR, hC, ?_⟩
  rw [hR, hC]; omega

/-- Complete-linkage `cliqueCoverQuantumCount` satisfies the concatenation lower bound on the same
bridging cloud, attaining equality $\kappa_{7/10}(X_1 \oplus X_2) = 2 = \max(1, 2)$. -/
theorem cliqueCoverQuantumCount_bridging_satisfies_bound :
    cliqueCoverQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) = 2 ∧
      cliqueCoverQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) =
        max (cliqueCoverQuantumCount (7 / 10) bridgingLeftCloud)
          (cliqueCoverQuantumCount (7 / 10) bridgingRightCloud) := by
  have hL : cliqueCoverQuantumCount (7 / 10) bridgingLeftCloud = 1 :=
    le_antisymm (cliqueCoverQuantumCount_le_segments _ _)
      (one_le_cliqueCoverQuantumCount _ (by decide) _)
  have hR : cliqueCoverQuantumCount (7 / 10) bridgingRightCloud = 2 := by
    refine cliqueCoverQuantumCount_eq_card_of_isTauDeduplicated (by norm_num)
      bridgingRightCloud_ne_zero ((isTauDeduplicated_def _ _).mpr fun i j hij ↦ ?_)
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rw [bridgingRightCloud_def]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | exact False.elim (hij rfl) | simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals rw [cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
  have hge : 2 ≤
      cliqueCoverQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) := by
    have hmax := max_le_cliqueCoverQuantumCount_concatCloud (τ := 7 / 10) (by norm_num)
      bridgingLeftCloud_ne_zero bridgingRightCloud_ne_zero
    rw [hL, hR] at hmax; simpa using hmax
  have hle :
      cliqueCoverQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) ≤ 2 := by
    refine cliqueCoverQuantumCount_le_of_cover ⟨(![0, 0, 1] : Fin 3 → Fin 2), fun i j hij ↦ ?_⟩
    have h0 : concatCloud bridgingLeftCloud bridgingRightCloud 0 =
        WithLp.toLp 2 ![(1 : ℝ), 0] := by
      change concatCloud bridgingLeftCloud bridgingRightCloud (Fin.castAdd 2 0) = _
      rw [concatCloud_castAdd, bridgingLeftCloud_def]; rfl
    have h1 : concatCloud bridgingLeftCloud bridgingRightCloud 1 =
        WithLp.toLp 2 ![(4 / 5 : ℝ), (3 / 5 : ℝ)] := by
      change concatCloud bridgingLeftCloud bridgingRightCloud (Fin.natAdd 1 0) = _
      rw [concatCloud_natAdd, bridgingRightCloud_def]; rfl
    have h2 : concatCloud bridgingLeftCloud bridgingRightCloud 2 =
        WithLp.toLp 2 ![(4 / 5 : ℝ), -(3 / 5 : ℝ)] := by
      change concatCloud bridgingLeftCloud bridgingRightCloud (Fin.natAdd 1 1) = _
      rw [concatCloud_natAdd, bridgingRightCloud_def]; rfl
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · rw [h0, cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
    · rw [h0, h1, cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
    · simp at hij
    · rw [h1, h0, cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
    · rw [h1, cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
    · simp at hij
    · simp at hij
    · simp at hij
    · rw [h2, cosineDist_toLp2 (by norm_num) (by norm_num)]; norm_num
  have hC :
      cliqueCoverQuantumCount (7 / 10) (concatCloud bridgingLeftCloud bridgingRightCloud) = 2 :=
    le_antisymm hle hge
  exact ⟨hC, by rw [hC, hL, hR]; decide⟩

end Papers.arxiv_2606_11222

end
