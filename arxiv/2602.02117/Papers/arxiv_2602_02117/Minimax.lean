module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youqi Wu, Farzan Farnia, "The Maximum von
   Neumann Entropy Principle: Theory and Applications in Machine Learning", arXiv:2602.02117
   (v1), https://arxiv.org/abs/2602.02117. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02117.Defs
public import PaperLib.Optimization.GameTheory.Kakutani
public import PaperLib.Optimization.GameTheory.ZeroSum

/-!
# Linear-in-State Minimax Theorem and Saddle-Point Existence

This module formalizes Section 4.2 (`4-MAXVNE-Principle.tex`, ,
) and Appendix A (`9-proofs.tex`, ) of
Wu and Farnia (`arXiv:2602.02117v1`) under standard Lean axioms:

1. **Affineness on a subset** (`IsAffineOn`): definition, concavity/convexity/quasiconcavity
   consequences on convex domains, and verification (`isAffineOn_expectedLoss`) that the expected
   loss $L(\rho, q) = \langle \rho, \ell(q) \rangle + c(q)$ is affine in $\rho$.
2. **Best-response correspondences** (`natureBestResponse`, `dmBestResponse`, `bestResponseMap`):
   Nature's maximizer correspondence $\mathrm{BR}_\Gamma(q)$, the decision maker's minimizer
   correspondence $\mathrm{BR}_{\mathcal{Q}}(\rho)$, and the product correspondence
   $T(\rho, q) = \mathrm{BR}_\Gamma(q) \times \mathrm{BR}_{\mathcal{Q}}(\rho)$, together with
   nonemptiness, compactness, convexity, and closed-graph regularity.
3. **Existence of a saddle point** (`exists_bestResponse_fixedPoint`, Appendix A Lemma 1):
   existence of a fixed point $(\rho^\star, q^\star) \in T(\rho^\star, q^\star)$ via Kakutani's
   fixed-point theorem (`GameTheory.kakutani_fixed_point`).
4. **Linear-in-State Minimax Theorem** (`linearInState_minimax`, ):
   minimax equality $V_\Gamma = \sup_{\rho \in \Gamma} H(\rho)$, existence of a saddle point
   $(\rho^\star, q^\star)$, and identification of $\rho^\star$ as a maximum generalized entropy
   state and $q^\star$ as a minimax-robust action with
   $H(\rho^\star) = \sup_{\rho \in \Gamma} H(\rho) = V_\Gamma = L(\rho^\star, q^\star)$.
5. **Non-vacuity witness** (`exists_nontrivial_linearInState_minimax`): a concrete non-constant,
   strictly convex-in-$q$ game on $[-1, 1] \times [-1, 1]$ satisfying all hypotheses of
   `linearInState_minimax`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_02117

open scoped InnerProductSpace

/-! ### Affineness on a subset -/

section Affineness

/-- A real-valued function $f : E \to \mathbb{R}$ is affine on a subset $s \subseteq E$ if it
preserves all two-point convex combinations in $s$. -/
def IsAffineOn {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) = a * f x + b * f y

/-- Definitional unfolding of `IsAffineOn`. -/
theorem isAffineOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : Set E) (f : E → ℝ) :
    IsAffineOn s f =
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) = a * f x + b * f y) := by rfl

/-- Characterization of `IsAffineOn`. -/
theorem isAffineOn_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {f : E → ℝ} :
    IsAffineOn s f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) = a * f x + b * f y := by rfl

/-- An affine function on a convex set is concave on that set. -/
theorem IsAffineOn.concaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : IsAffineOn s f) : ConcaveOn ℝ s f :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ (hf hx hy ha hb hab).ge⟩

/-- An affine function on a convex set is convex on that set. -/
theorem IsAffineOn.convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {f : E → ℝ}
    (hs : Convex ℝ s) (hf : IsAffineOn s f) : ConvexOn ℝ s f :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ (hf hx hy ha hb hab).le⟩

/-- An affine function on a convex set is quasiconcave on that set. -/
theorem IsAffineOn.quasiconcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    {f : E → ℝ} (hs : Convex ℝ s) (hf : IsAffineOn s f) : QuasiconcaveOn ℝ s f :=
  (hf.concaveOn hs).quasiconcaveOn

/-- The expected-loss model $\rho \mapsto \langle \rho, \ell(q) \rangle + c(q)$ is affine in
$\rho$ on every subset $\Gamma$ of a real inner product space. -/
theorem isAffineOn_expectedLoss {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : F → E) (c : F → ℝ) (Γ : Set E) (q : F) :
    IsAffineOn Γ (fun ρ ↦ expectedLoss ℓ c ρ q) := by
  intro x _ y _ a b _ _ hab
  simp only [expectedLoss_apply, inner_add_left, real_inner_smul_left]
  calc a * ⟪x, ℓ q⟫_ℝ + b * ⟪y, ℓ q⟫_ℝ + c q
      = a * ⟪x, ℓ q⟫_ℝ + b * ⟪y, ℓ q⟫_ℝ + (a + b) * c q := by rw [hab, one_mul]
    _ = a * (⟪x, ℓ q⟫_ℝ + c q) + b * (⟪y, ℓ q⟫_ℝ + c q) := by ring

end Affineness

/-! ### Best-response correspondences (Appendix A) -/

section BestResponse

private theorem continuousOn_swap_uncurry {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) :
    ContinuousOn (Function.uncurry (fun q ρ ↦ L ρ q)) (Q ×ˢ Γ) :=
  hcont.comp continuous_swap.continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)

private theorem continuousOn_slice_left {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) {q : F} (hq : q ∈ Q) :
    ContinuousOn (fun ρ ↦ L ρ q) Γ :=
  hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hρ ↦ ⟨hρ, hq⟩)

private theorem continuousOn_slice_right {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) {ρ : E} (hρ : ρ ∈ Γ) :
    ContinuousOn (L ρ) Q :=
  hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq ↦ ⟨hρ, hq⟩)

/-- Nature's best-response set $\mathrm{BR}_\Gamma(q) := \arg\max_{\rho \in \Gamma} L(\rho, q)$
for a given decision maker action $q$. -/
def natureBestResponse {E F : Type*} (Γ : Set E) (L : E → F → ℝ) (q : F) : Set E :=
  GameTheory.argmaxOn Γ (fun q ρ ↦ L ρ q) q

/-- Definitional unfolding of `natureBestResponse`. -/
theorem natureBestResponse_def {E F : Type*} (Γ : Set E) (L : E → F → ℝ) (q : F) :
    natureBestResponse Γ L q = GameTheory.argmaxOn Γ (fun q ρ ↦ L ρ q) q := by rfl

/-- Membership characterization for `natureBestResponse`. -/
@[simp]
theorem mem_natureBestResponse_iff {E F : Type*} {Γ : Set E} {L : E → F → ℝ} {q : F} {ρ : E} :
    ρ ∈ natureBestResponse Γ L q ↔ ρ ∈ Γ ∧ ∀ ρ' ∈ Γ, L ρ' q ≤ L ρ q := by rfl

/-- Nature's best-response set is contained in $\Gamma$. -/
theorem natureBestResponse_subset {E F : Type*} (Γ : Set E) (L : E → F → ℝ) (q : F) :
    natureBestResponse Γ L q ⊆ Γ :=
  GameTheory.argmaxOn_subset

/-- Nature's best-response set is nonempty when $\Gamma$ is nonempty and compact and
$\rho \mapsto L(\rho, q)$ is continuous on $\Gamma$. -/
theorem nonempty_natureBestResponse {E F : Type*} [TopologicalSpace E]
    {Γ : Set E} {L : E → F → ℝ} {q : F}
    (hΓ_ne : Γ.Nonempty) (hΓ_comp : IsCompact Γ) (hcont : ContinuousOn (fun ρ ↦ L ρ q) Γ) :
    (natureBestResponse Γ L q).Nonempty :=
  GameTheory.nonempty_argmaxOn hΓ_ne hΓ_comp hcont

/-- Nature's best-response set is compact when $\Gamma$ is compact and
$\rho \mapsto L(\rho, q)$ is continuous on $\Gamma$. -/
theorem isCompact_natureBestResponse {E F : Type*} [TopologicalSpace E]
    {Γ : Set E} {L : E → F → ℝ} {q : F}
    (hΓ_comp : IsCompact Γ) (hcont : ContinuousOn (fun ρ ↦ L ρ q) Γ) :
    IsCompact (natureBestResponse Γ L q) :=
  GameTheory.isCompact_argmaxOn hΓ_comp hcont

/-- Nature's best-response set is convex when $\Gamma$ is convex and $\rho \mapsto L(\rho, q)$
is affine on $\Gamma$. -/
theorem convex_natureBestResponse {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    {Γ : Set E} {L : E → F → ℝ} {q : F}
    (hΓ_conv : Convex ℝ Γ) (haff : IsAffineOn Γ (fun ρ ↦ L ρ q)) :
    Convex ℝ (natureBestResponse Γ L q) :=
  GameTheory.convex_argmaxOn (haff.quasiconcaveOn hΓ_conv)

/-- Nature's best-response correspondence has a closed graph on $\mathcal{Q} \times \Gamma$ when
$L$ is jointly continuous on $\Gamma \times \mathcal{Q}$. -/
theorem hasClosedGraphOn_natureBestResponse {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) :
    GameTheory.HasClosedGraphOn Q Γ (natureBestResponse Γ L) :=
  GameTheory.hasClosedGraphOn_argmaxOn (continuousOn_swap_uncurry hcont)

/-- The decision maker's best-response set
$\mathrm{BR}_{\mathcal{Q}}(\rho) := \arg\min_{q \in \mathcal{Q}} L(\rho, q)$ for a given state
$\rho$. -/
def dmBestResponse {E F : Type*} (Q : Set F) (L : E → F → ℝ) (ρ : E) : Set F :=
  {q ∈ Q | ∀ q' ∈ Q, L ρ q ≤ L ρ q'}

/-- Definitional unfolding of `dmBestResponse`. -/
theorem dmBestResponse_def {E F : Type*} (Q : Set F) (L : E → F → ℝ) (ρ : E) :
    dmBestResponse Q L ρ = {q ∈ Q | ∀ q' ∈ Q, L ρ q ≤ L ρ q'} := by rfl

/-- Membership characterization for `dmBestResponse`. -/
@[simp]
theorem mem_dmBestResponse_iff {E F : Type*} {Q : Set F} {L : E → F → ℝ} {ρ : E} {q : F} :
    q ∈ dmBestResponse Q L ρ ↔ q ∈ Q ∧ ∀ q' ∈ Q, L ρ q ≤ L ρ q' := by rfl

/-- Minimizers of $L(\rho, \cdot)$ on $\mathcal{Q}$ coincide with maximizers of $-L(\rho, \cdot)$
on $\mathcal{Q}$. -/
theorem dmBestResponse_eq_argmaxOn_neg {E F : Type*} (Q : Set F) (L : E → F → ℝ) (ρ : E) :
    dmBestResponse Q L ρ = GameTheory.argmaxOn Q (fun ρ q ↦ -L ρ q) ρ := by
  ext q
  simp only [mem_dmBestResponse_iff, GameTheory.mem_argmaxOn_iff, neg_le_neg_iff]

/-- The decision maker's best-response set is contained in $\mathcal{Q}$. -/
theorem dmBestResponse_subset {E F : Type*} (Q : Set F) (L : E → F → ℝ) (ρ : E) :
    dmBestResponse Q L ρ ⊆ Q := by
  intro q hq
  exact hq.1

/-- The decision maker's best-response set is nonempty when $\mathcal{Q}$ is nonempty and compact
and $q \mapsto L(\rho, q)$ is continuous on $\mathcal{Q}$. -/
theorem nonempty_dmBestResponse {E F : Type*} [TopologicalSpace F]
    {Q : Set F} {L : E → F → ℝ} {ρ : E}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hcont : ContinuousOn (L ρ) Q) :
    (dmBestResponse Q L ρ).Nonempty := by
  rw [dmBestResponse_eq_argmaxOn_neg]
  exact GameTheory.nonempty_argmaxOn hQ_ne hQ_comp hcont.neg

/-- The decision maker's best-response set is compact when $\mathcal{Q}$ is compact and
$q \mapsto L(\rho, q)$ is continuous on $\mathcal{Q}$. -/
theorem isCompact_dmBestResponse {E F : Type*} [TopologicalSpace F]
    {Q : Set F} {L : E → F → ℝ} {ρ : E}
    (hQ_comp : IsCompact Q) (hcont : ContinuousOn (L ρ) Q) :
    IsCompact (dmBestResponse Q L ρ) := by
  rw [dmBestResponse_eq_argmaxOn_neg]
  exact GameTheory.isCompact_argmaxOn hQ_comp hcont.neg

/-- The decision maker's best-response set is convex when $q \mapsto L(\rho, q)$ is convex on
$\mathcal{Q}$. -/
theorem convex_dmBestResponse {E F : Type*} [AddCommMonoid F] [Module ℝ F]
    {Q : Set F} {L : E → F → ℝ} {ρ : E} (hconv : ConvexOn ℝ Q (L ρ)) :
    Convex ℝ (dmBestResponse Q L ρ) := by
  rw [dmBestResponse_eq_argmaxOn_neg]
  exact GameTheory.convex_argmaxOn hconv.neg.quasiconcaveOn

/-- The decision maker's best-response correspondence has a closed graph on
$\Gamma \times \mathcal{Q}$ when $L$ is jointly continuous on $\Gamma \times \mathcal{Q}$. -/
theorem hasClosedGraphOn_dmBestResponse {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) :
    GameTheory.HasClosedGraphOn Γ Q (dmBestResponse Q L) := by
  have heq : dmBestResponse Q L = GameTheory.argmaxOn Q (fun ρ q ↦ -L ρ q) := by
    funext ρ
    exact dmBestResponse_eq_argmaxOn_neg Q L ρ
  rw [heq]
  exact GameTheory.hasClosedGraphOn_argmaxOn hcont.neg

/-- The product best-response correspondence
$T(\rho, q) := \mathrm{BR}_\Gamma(q) \times \mathrm{BR}_{\mathcal{Q}}(\rho)$ on
$\Gamma \times \mathcal{Q}$. -/
def bestResponseMap {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ) (p : E × F) :
    Set (E × F) :=
  natureBestResponse Γ L p.2 ×ˢ dmBestResponse Q L p.1

/-- Definitional unfolding of `bestResponseMap`. -/
theorem bestResponseMap_def {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ) (p : E × F) :
    bestResponseMap Γ Q L p = natureBestResponse Γ L p.2 ×ˢ dmBestResponse Q L p.1 := by rfl

/-- Membership characterization for `bestResponseMap`. -/
theorem mem_bestResponseMap_iff {E F : Type*} {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    {p r : E × F} :
    r ∈ bestResponseMap Γ Q L p ↔
      r.1 ∈ natureBestResponse Γ L p.2 ∧ r.2 ∈ dmBestResponse Q L p.1 := by rfl

/-- The product best-response correspondence maps into $\Gamma \times \mathcal{Q}$. -/
theorem bestResponseMap_subset {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ) (p : E × F) :
    bestResponseMap Γ Q L p ⊆ Γ ×ˢ Q :=
  Set.prod_mono (natureBestResponse_subset Γ L p.2) (dmBestResponse_subset Q L p.1)

/-- The product best-response set $T(p)$ is nonempty for every $p \in \Gamma \times \mathcal{Q}$
under compactness and joint continuity. -/
theorem nonempty_bestResponseMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ} {p : E × F}
    (hΓ_ne : Γ.Nonempty) (hΓ_comp : IsCompact Γ)
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) (hp : p ∈ Γ ×ˢ Q) :
    (bestResponseMap Γ Q L p).Nonempty :=
  (nonempty_natureBestResponse hΓ_ne hΓ_comp (continuousOn_slice_left hcont hp.2)).prod
    (nonempty_dmBestResponse hQ_ne hQ_comp (continuousOn_slice_right hcont hp.1))

/-- The product best-response set $T(p)$ is compact for every $p \in \Gamma \times \mathcal{Q}$
under compactness and joint continuity. -/
theorem isCompact_bestResponseMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ} {p : E × F}
    (hΓ_comp : IsCompact Γ) (hQ_comp : IsCompact Q)
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) (hp : p ∈ Γ ×ˢ Q) :
    IsCompact (bestResponseMap Γ Q L p) :=
  (isCompact_natureBestResponse hΓ_comp (continuousOn_slice_left hcont hp.2)).prod
    (isCompact_dmBestResponse hQ_comp (continuousOn_slice_right hcont hp.1))

/-- The product best-response set $T(p)$ is convex when $\Gamma$ is convex,
$\rho \mapsto L(\rho, p_2)$ is affine on $\Gamma$, and $q \mapsto L(p_1, q)$ is convex on
$\mathcal{Q}$. -/
theorem convex_bestResponseMap {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ} {p : E × F}
    (hΓ_conv : Convex ℝ Γ) (haff : IsAffineOn Γ (fun ρ ↦ L ρ p.2))
    (hconv : ConvexOn ℝ Q (L p.1)) :
    Convex ℝ (bestResponseMap Γ Q L p) :=
  (convex_natureBestResponse hΓ_conv haff).prod (convex_dmBestResponse hconv)

/-- The product best-response correspondence $T$ has a closed graph on
$(\Gamma \times \mathcal{Q}) \times (\Gamma \times \mathcal{Q})$ when $L$ is jointly continuous
on $\Gamma \times \mathcal{Q}$. -/
theorem hasClosedGraphOn_bestResponseMap {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q)) :
    GameTheory.HasClosedGraphOn (Γ ×ˢ Q) (Γ ×ˢ Q) (bestResponseMap Γ Q L) := by
  have h1 : GameTheory.HasClosedGraphOn (Γ ×ˢ Q) Γ (fun p : E × F ↦ natureBestResponse Γ L p.2) :=
    (hasClosedGraphOn_natureBestResponse hcont).comp_continuousOn
      continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have h2 : GameTheory.HasClosedGraphOn (Γ ×ˢ Q) Q (fun p : E × F ↦ dmBestResponse Q L p.1) :=
    (hasClosedGraphOn_dmBestResponse hcont).comp_continuousOn
      continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  exact h1.prod h2

end BestResponse

/-! ### Saddle-point existence and the Linear-in-State Minimax Theorem -/

section MinimaxTheorem

/-- **Existence of a saddle point** (`9-proofs.tex`, Appendix A Lemma): on nonempty, convex,
compact subsets $\Gamma \subseteq \mathsf{E}$ and $\mathcal{Q} \subseteq \mathsf{F}$ of
finite-dimensional real normed spaces, any continuous payoff $L : \mathsf{E} \to \mathsf{F} \to
\mathbb{R}$ that is affine in $\rho$ on $\Gamma$ and convex in $q$ on $\mathcal{Q}$ admits a
mutual best response $(\rho^\star, q^\star) \in \Gamma \times \mathcal{Q}$ via Kakutani's
fixed-point theorem. -/
theorem exists_bestResponse_fixedPoint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hΓ_ne : Γ.Nonempty) (hΓ_conv : Convex ℝ Γ) (hΓ_comp : IsCompact Γ)
    (hQ_ne : Q.Nonempty) (hQ_conv : Convex ℝ Q) (hQ_comp : IsCompact Q)
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q))
    (haff : ∀ q ∈ Q, IsAffineOn Γ (fun ρ ↦ L ρ q))
    (hconv : ∀ ρ ∈ Γ, ConvexOn ℝ Q (L ρ)) :
    ∃ ρStar ∈ Γ, ∃ qStar ∈ Q,
      ρStar ∈ natureBestResponse Γ L qStar ∧ qStar ∈ dmBestResponse Q L ρStar := by
  obtain ⟨⟨ρStar, qStar⟩, ⟨hρ, hq⟩, hfix⟩ := GameTheory.kakutani_fixed_point
    (hΓ_ne.prod hQ_ne) (hΓ_comp.prod hQ_comp) (hΓ_conv.prod hQ_conv)
    (fun p _ ↦ bestResponseMap_subset Γ Q L p)
    (fun p hp ↦ nonempty_bestResponseMap hΓ_ne hΓ_comp hQ_ne hQ_comp hcont hp)
    (fun p hp ↦ convex_bestResponseMap hΓ_conv (haff p.2 hp.2) (hconv p.1 hp.1))
    (hasClosedGraphOn_bestResponseMap hcont)
  exact ⟨ρStar, hρ, qStar, hq, (mem_bestResponseMap_iff.mp hfix).1,
    (mem_bestResponseMap_iff.mp hfix).2⟩

/-- Equivalence between a mutual best response $(\rho^\star, q^\star)$ and a feasible saddle
point of $(q, \rho) \mapsto L(\rho, q)$ on $\mathcal{Q} \times \Gamma$. -/
theorem linearInState_minimax_saddle_iff {E F : Type*}
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ} {ρStar : E} {qStar : F} :
    (ρStar ∈ natureBestResponse Γ L qStar ∧ qStar ∈ dmBestResponse Q L ρStar) ↔
      ρStar ∈ Γ ∧ qStar ∈ Q ∧ IsSaddlePointOn Q Γ (fun q ρ ↦ L ρ q) qStar ρStar := by
  constructor
  · rintro ⟨⟨hρ, hmax⟩, ⟨hq, hmin⟩⟩
    refine ⟨hρ, hq, fun q hq' ρ hρ' ↦ ?_⟩
    exact (hmax ρ hρ').trans (hmin q hq')
  · rintro ⟨hρ, hq, hsaddle⟩
    exact ⟨⟨hρ, fun ρ' hρ' ↦ hsaddle qStar hq ρ' hρ'⟩,
      ⟨hq, fun q' hq' ↦ hsaddle q' hq' ρStar hρ⟩⟩

/-- Consequences of a feasible saddle point on compact domains with jointly continuous loss:
minimax equality, maximum generalized entropy optimality of $\rho^\star$, minimax-robustness of
$q^\star$, and the value chain
$H(\rho^\star) = \sup_{\rho \in \Gamma} H(\rho) = V_\Gamma = L(\rho^\star, q^\star)$. -/
theorem linearInState_minimax_of_saddle {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ} {ρStar : E} {qStar : F}
    (hΓ_comp : IsCompact Γ) (hQ_comp : IsCompact Q)
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q))
    (hρStar : ρStar ∈ Γ) (hqStar : qStar ∈ Q)
    (hsaddle : IsSaddlePointOn Q Γ (fun q ρ ↦ L ρ q) qStar ρStar) :
    gameMinimaxValue Γ Q L = gameMaximinValue Γ Q L ∧
      IsMaxGeneralizedEntropy Γ Q L ρStar ∧
      IsMinimaxRobustAction Γ Q L qStar ∧
      generalizedEntropy Q L ρStar = sSup (generalizedEntropy Q L '' Γ) ∧
      sSup (generalizedEntropy Q L '' Γ) = gameMinimaxValue Γ Q L ∧
      gameMinimaxValue Γ Q L = L ρStar qStar := by
  have hval := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    hQ_comp hΓ_comp (continuousOn_swap_uncurry hcont) hqStar hρStar hsaddle
  have hmaximin : gameMaximinValue Γ Q L = L ρStar qStar := by
    rw [gameMaximinValue_def, ← GameTheory.maximinValue_def]
    exact hval.1
  have hminimax : gameMinimaxValue Γ Q L = L ρStar qStar := by
    rw [gameMinimaxValue_def, ← GameTheory.minimaxValue_def]
    exact hval.2.symm
  have hbdd_below : ∀ ρ ∈ Γ, BddBelow ((fun q ↦ L ρ q) '' Q) := fun ρ hρ ↦
    (hQ_comp.image_of_continuousOn (continuousOn_slice_right hcont hρ)).bddBelow
  have hbdd_above : BddAbove ((fun ρ ↦ L ρ qStar) '' Γ) :=
    (hΓ_comp.image_of_continuousOn (continuousOn_slice_left hcont hqStar)).bddAbove
  have hH_star : generalizedEntropy Q L ρStar = L ρStar qStar := by
    rw [generalizedEntropy_apply]
    refine le_antisymm (csInf_le (hbdd_below ρStar hρStar) ⟨qStar, hqStar, rfl⟩) ?_
    refine le_csInf ⟨L ρStar qStar, qStar, hqStar, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hsaddle q hq ρStar hρStar
  have hmax_ent : IsMaxGeneralizedEntropy Γ Q L ρStar := by
    rw [isMaxGeneralizedEntropy_iff]
    refine ⟨hρStar, fun ρ hρ ↦ ?_⟩
    calc generalizedEntropy Q L ρ
        = sInf ((fun q ↦ L ρ q) '' Q) := generalizedEntropy_apply Q L ρ
      _ ≤ L ρ qStar := csInf_le (hbdd_below ρ hρ) ⟨qStar, hqStar, rfl⟩
      _ ≤ L ρStar qStar := hsaddle qStar hqStar ρ hρ
      _ = generalizedEntropy Q L ρStar := hH_star.symm
  have hrobust : IsMinimaxRobustAction Γ Q L qStar := by
    rw [isMinimaxRobustAction_iff]
    refine ⟨hqStar, ?_⟩
    have hsup : sSup ((fun ρ ↦ L ρ qStar) '' Γ) = L ρStar qStar := by
      refine le_antisymm ?_ (le_csSup hbdd_above ⟨ρStar, hρStar, rfl⟩)
      refine csSup_le ⟨L ρStar qStar, ρStar, hρStar, rfl⟩ ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hsaddle qStar hqStar ρ hρ
    exact hsup.trans hminimax.symm
  have hsSup_eq : sSup (generalizedEntropy Q L '' Γ) = L ρStar qStar := by
    rw [← gameMaximinValue_eq_sSup_generalizedEntropy]
    exact hmaximin
  exact ⟨hminimax.trans hmaximin.symm, hmax_ent, hrobust,
    hH_star.trans hsSup_eq.symm, hsSup_eq.trans hminimax.symm, hminimax⟩

/-- **Linear-in-State Minimax Theorem** (`4-MAXVNE-Principle.tex`, ):
let $\Gamma \subseteq \mathsf{E}$ and $\mathcal{Q} \subseteq \mathsf{F}$ be nonempty, convex, and
compact subsets of finite-dimensional real normed spaces, and let
$L : \mathsf{E} \to \mathsf{F} \to \mathbb{R}$ be jointly continuous on $\Gamma \times \mathcal{Q}$,
affine in $\rho$ on $\Gamma$, and convex in $q$ on $\mathcal{Q}$. Then:
1. The minimax equality $V_\Gamma = \sup_{\rho \in \Gamma} H(\rho)$ holds.
2. There exists a saddle point $(\rho^\star, q^\star) \in \Gamma \times \mathcal{Q}$ satisfying
   $L(\rho, q^\star) \le L(\rho^\star, q^\star) \le L(\rho^\star, q)$ for all
   $\rho \in \Gamma$ and $q \in \mathcal{Q}$.
3. The saddle-point state $\rho^\star$ maximizes generalized entropy, $q^\star$ is
   minimax-robust, and
   $H(\rho^\star) = \sup_{\rho \in \Gamma} H(\rho) = V_\Gamma = L(\rho^\star, q^\star)$. -/
theorem linearInState_minimax {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    (hΓ_ne : Γ.Nonempty) (hΓ_conv : Convex ℝ Γ) (hΓ_comp : IsCompact Γ)
    (hQ_ne : Q.Nonempty) (hQ_conv : Convex ℝ Q) (hQ_comp : IsCompact Q)
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q))
    (haff : ∀ q ∈ Q, IsAffineOn Γ (fun ρ ↦ L ρ q))
    (hconv : ∀ ρ ∈ Γ, ConvexOn ℝ Q (L ρ)) :
    gameMinimaxValue Γ Q L = gameMaximinValue Γ Q L ∧
      ∃ ρStar ∈ Γ, ∃ qStar ∈ Q,
        (∀ ρ ∈ Γ, ∀ q ∈ Q, L ρ qStar ≤ L ρStar qStar ∧ L ρStar qStar ≤ L ρStar q) ∧
        IsMaxGeneralizedEntropy Γ Q L ρStar ∧
        IsMinimaxRobustAction Γ Q L qStar ∧
        generalizedEntropy Q L ρStar = sSup (generalizedEntropy Q L '' Γ) ∧
        sSup (generalizedEntropy Q L '' Γ) = gameMinimaxValue Γ Q L ∧
        gameMinimaxValue Γ Q L = L ρStar qStar := by
  obtain ⟨ρStar, hρStar, qStar, hqStar, hbr⟩ :=
    exists_bestResponse_fixedPoint hΓ_ne hΓ_conv hΓ_comp hQ_ne hQ_conv hQ_comp hcont haff hconv
  have hsaddle : IsSaddlePointOn Q Γ (fun q ρ ↦ L ρ q) qStar ρStar :=
    (linearInState_minimax_saddle_iff.mp hbr).2.2
  obtain ⟨heq, hmax_ent, hrobust, hH_eq, hsSup_eq, hV_eq⟩ :=
    linearInState_minimax_of_saddle hΓ_comp hQ_comp hcont hρStar hqStar hsaddle
  exact ⟨heq, ρStar, hρStar, qStar, hqStar,
    fun ρ hρ q hq ↦ ⟨hbr.1.2 ρ hρ, hbr.2.2 q hq⟩,
    hmax_ent, hrobust, hH_eq, hsSup_eq, hV_eq⟩

end MinimaxTheorem

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness for `linearInState_minimax`: on $\Gamma = \mathcal{Q} = [-1, 1] \subset
\mathbb{R}$, the payoff $L(\rho, q) = \rho q + q^2 / 2$ is non-constant, non-affine in $q$,
jointly continuous, affine in $\rho$, and convex in $q$, with saddle point $(0, 0)$ and minimax
value $0$. -/
theorem exists_nontrivial_linearInState_minimax :
    ∃ (Γ Q : Set ℝ) (L : ℝ → ℝ → ℝ),
      Γ.Nonempty ∧ Convex ℝ Γ ∧ IsCompact Γ ∧
      Q.Nonempty ∧ Convex ℝ Q ∧ IsCompact Q ∧
      ContinuousOn (Function.uncurry L) (Γ ×ˢ Q) ∧
      (∀ q ∈ Q, IsAffineOn Γ (fun ρ ↦ L ρ q)) ∧
      (∀ ρ ∈ Γ, ConvexOn ℝ Q (L ρ)) ∧
      L 1 1 ≠ L 0 0 ∧
      ¬ IsAffineOn Q (L 0) ∧
      (0 : ℝ) ∈ Γ ∧ (0 : ℝ) ∈ Q ∧
      (∀ ρ ∈ Γ, ∀ q ∈ Q, L ρ 0 ≤ L 0 0 ∧ L 0 0 ≤ L 0 q) ∧
      IsMaxGeneralizedEntropy Γ Q L 0 ∧
      IsMinimaxRobustAction Γ Q L 0 ∧
      gameMinimaxValue Γ Q L = 0 ∧
      gameMaximinValue Γ Q L = 0 ∧
      L 0 0 = 0 := by
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  let L : ℝ → ℝ → ℝ := fun ρ q ↦ ρ * q + q ^ 2 / 2
  have hI_ne : I.Nonempty := ⟨0, by norm_num [I]⟩
  have hI_conv : Convex ℝ I := convex_Icc (-1 : ℝ) 1
  have hI_comp : IsCompact I := isCompact_Icc
  have hcont : ContinuousOn (Function.uncurry L) (I ×ˢ I) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.2 ^ 2 / 2) (I ×ˢ I)
    fun_prop
  have haff : ∀ q ∈ I, IsAffineOn I (fun ρ ↦ L ρ q) := by
    intro q _ x _ y _ a b _ _ hab
    change (a * x + b * y) * q + q ^ 2 / 2 = a * (x * q + q ^ 2 / 2) + b * (y * q + q ^ 2 / 2)
    calc (a * x + b * y) * q + q ^ 2 / 2
        = (a * x + b * y) * q + (a + b) * (q ^ 2 / 2) := by rw [hab, one_mul]
      _ = a * (x * q + q ^ 2 / 2) + b * (y * q + q ^ 2 / 2) := by ring
  have hconv : ∀ ρ ∈ I, ConvexOn ℝ I (L ρ) := by
    intro ρ _
    refine ⟨hI_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change ρ * (a * x + b * y) + (a * x + b * y) ^ 2 / 2 ≤
      a * (ρ * x + x ^ 2 / 2) + b * (ρ * y + y ^ 2 / 2)
    have hdiff :
        a * (ρ * x + x ^ 2 / 2) + b * (ρ * y + y ^ 2 / 2) -
          (ρ * (a * x + b * y) + (a * x + b * y) ^ 2 / 2) =
        a * b * (x - y) ^ 2 / 2 := by
      have ha1 : a - a ^ 2 = a * b := by nlinarith
      have hb1 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 / 2 := by positivity
    linarith
  have h0 : (0 : ℝ) ∈ I := by norm_num [I]
  have hsaddle : IsSaddlePointOn I I (fun q ρ ↦ L ρ q) 0 0 := by
    intro q _ ρ _
    change ρ * 0 + (0 : ℝ) ^ 2 / 2 ≤ 0 * q + q ^ 2 / 2
    nlinarith [sq_nonneg q]
  obtain ⟨heq, hmax_ent, hrobust, _, _, hV⟩ :=
    linearInState_minimax_of_saddle hI_comp hI_comp hcont h0 h0 hsaddle
  have hL00 : L 0 0 = 0 := by norm_num [L]
  have hV0 : gameMinimaxValue I I L = 0 := hV.trans hL00
  have hM0 : gameMaximinValue I I L = 0 := heq.symm.trans hV0
  have hnonconst : L 1 1 ≠ L 0 0 := by norm_num [L]
  have hnonaff : ¬ IsAffineOn I (L 0) := by
    intro h
    have h1 : (1 : ℝ) ∈ I := by norm_num [I]
    have hspec := h h0 h1 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num [L] at hspec
  exact ⟨I, I, L, hI_ne, hI_conv, hI_comp, hI_ne, hI_conv, hI_comp, hcont, haff, hconv,
    hnonconst, hnonaff, h0, h0, fun ρ hρ q hq ↦ ⟨hsaddle 0 h0 ρ hρ, hsaddle q hq 0 h0⟩,
    hmax_ent, hrobust, hV0, hM0, hL00⟩

end Witness

end Papers.arxiv_2602_02117
