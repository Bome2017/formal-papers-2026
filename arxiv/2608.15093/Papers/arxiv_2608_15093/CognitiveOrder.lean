module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Ahmad Edalatpanah, "The Awareness
   Logic of Ambiguity (ALA): Triadic Interpretive States and Their Structure-Preserving
   Operational Core", arXiv:2608.15093 (v1), https://arxiv.org/abs/2608.15093v1, DOI:
   https://doi.org/10.22105/jfea.2026.582827.2294. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15093.StateSpace

/-!
# The Cognitive Order, Lattice Structure, and Interpretive Complement

This module formalizes Section 4 of Edalatpanah's *The Awareness Logic of Ambiguity (ALA)*
(`arXiv:2608.15093v1`), developing the cognitive order $\preceq_{\mathcal{A}}$ on the normalized
ALA state space $\mathcal{A} = [0, 1]^3$, the order-alignment isomorphism
$\Psi(A) = (\theta_A, \sigma_A, 1 - \gamma_A)$, extremal bounds $\bot_{\mathcal{A}} = (0, 0, 1)$
and $\top_{\mathcal{A}} = (1, 1, 0)$, join and meet as least upper bound and greatest lower bound,
the bounded distributive lattice structure on $\mathcal{A}$, and the role-preserving interpretive
complement $A^c = (1 - \theta_A, \sigma_A, \gamma_A)$.

## Main declarations

- `ALAState.rho`, `orderAlign`, `orderAlignOrderIso`, `orderAlignHomeomorph`: order-aligned
  permissiveness coordinate $\rho_A = 1 - \gamma_A$ and order/topological isomorphism
  $\Psi : \mathcal{A} \to [0, 1]^3$.
- `orderAlign_le_iff`: equivalence $A \preceq_{\mathcal{A}} B \iff \Psi(A) \le_{\mathrm{cw}}
  \Psi(B)$.
- `ala_bot_eq`, `ala_top_eq`, `ala_bounds`: bottom $(0, 0, 1)$, top $(1, 1, 0)$, and global
  bounds $\bot_{\mathcal{A}} \preceq_{\mathcal{A}} A \preceq_{\mathcal{A}} \top_{\mathcal{A}}$.
- `ala_sup_eq`, `ala_inf_eq`, `ala_isLUB_sup`, `ala_isGLB_inf`, `ala_bounded_distrib_lattice`:
  explicit join/meet coordinate formulas, LUB/GLB properties, and bounded distributive lattice
  structure on $\mathcal{A}$.
- `ALAState.icompl`, `ALAState.icompl_icompl`, `not_monotone_icompl`, `not_antitone_icompl`,
  `exists_sup_icompl_ne_top`, `exists_inf_icompl_ne_bot`: the involutive interpretive complement
  and its comparability-breaking and non-Boolean properties.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`):

- Definition (Cognitive order): `ala_le_iff`, `ala_lt_iff`,
  `ala_lt_iff_coords`.
- `\label{eq:psi-map-section4}` and `\label{prop:order-alignment}`: `ALAState.rho`, `orderAlign`,
  `orderAlign_le_iff`, `orderAlign_lt_iff`, `orderAlignOrderIso`, `orderAlignHomeomorph`.
- Definition (Bottom and top states) and Proposition (Bounds):
  `ala_bot_eq`, `ala_top_eq`, `ala_bounds`.
- Definition (Join and meet), Figure
  `\label{fig:meet-join-incomparability}`, Proposition (Least upper bound and greatest lower
  bound), and Theorem (Bounded distributive lattice): `ala_sup_eq`, `ala_inf_eq`,
  `meet_join_incomparability_example`, `ala_isLUB_sup`, `ala_isGLB_inf`,
  `ala_bounded_distrib_lattice`.
- Definition (Interpretive complement), Proposition (Basic
  properties of the interpretive complement), and Remark (breaking comparability / non-Boolean):
  `ALAState.icompl`, `ALAState.icompl_icompl`, `ALAState.icompl_involutive`,
  `ALAState.icompl_sigma`, `ALAState.icompl_gamma`, `icompl_breaks_comparability_example`,
  `not_monotone_icompl`, `not_antitone_icompl`, `exists_sup_icompl_ne_top`,
  `exists_inf_icompl_ne_bot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Cognitive Order and Order Alignment -/

/-- Coordinatewise characterization of the cognitive order $A \preceq_{\mathcal{A}} B$:
$\theta_A \le \theta_B$, $\sigma_A \le \sigma_B$, and $\gamma_A \ge \gamma_B$. -/
lemma ala_le_iff {A B : ALAState} :
    A ≤ B ↔ A.theta ≤ B.theta ∧ A.sigma ≤ B.sigma ∧ B.gamma ≤ A.gamma :=
  TypedALAState.le_iff

/-- Strict cognitive order $A \prec_{\mathcal{A}} B$ holds iff $A \preceq_{\mathcal{A}} B$ and
$A \ne B$. -/
lemma ala_lt_iff {A B : ALAState} : A < B ↔ A ≤ B ∧ A ≠ B :=
  lt_iff_le_and_ne

/-- Coordinatewise characterization of strict cognitive dominance $A \prec_{\mathcal{A}} B$:
weak dominance in all three coordinates with at least one strict inequality. -/
lemma ala_lt_iff_coords {A B : ALAState} :
    A < B ↔
      (A.theta ≤ B.theta ∧ A.sigma ≤ B.sigma ∧ B.gamma ≤ A.gamma) ∧
      (A.theta < B.theta ∨ A.sigma < B.sigma ∨ B.gamma < A.gamma) := by
  rw [ala_lt_iff, ala_le_iff]
  constructor
  · rintro ⟨⟨hθ, hσ, hγ⟩, hne⟩
    refine ⟨⟨hθ, hσ, hγ⟩, ?_⟩
    by_contra h
    push Not at h
    apply hne
    ext
    · exact congrArg Subtype.val (le_antisymm hθ h.1)
    · exact congrArg Subtype.val (le_antisymm hσ h.2.1)
    · exact congrArg Subtype.val (le_antisymm h.2.2 hγ)
  · rintro ⟨⟨hθ, hσ, hγ⟩, hstrict⟩
    refine ⟨⟨hθ, hσ, hγ⟩, fun heq ↦ ?_⟩
    subst heq
    rcases hstrict with h | h | h <;> exact lt_irrefl _ h

namespace ALAState

/-- The order-aligned permissiveness coordinate $\rho_A = 1 - \gamma_A \in [0, 1]$ associated with
epistemic restraint $\gamma_A$. -/
def rho (A : ALAState) : unitInterval :=
  unitInterval.symm A.gamma

@[simp]
lemma coe_rho (A : ALAState) : (A.rho : ℝ) = 1 - (A.gamma : ℝ) :=
  unitInterval.coe_symm_eq A.gamma

@[simp]
lemma rho_le_rho_iff {A B : ALAState} : A.rho ≤ B.rho ↔ B.gamma ≤ A.gamma :=
  unitInterval.symm_le_symm

@[simp]
lemma rho_lt_rho_iff {A B : ALAState} : A.rho < B.rho ↔ B.gamma < A.gamma :=
  unitInterval.symm_lt_symm

lemma continuous_rho : Continuous ALAState.rho :=
  unitInterval.continuous_symm.comp TypedALAState.continuous_gamma

end ALAState

/-- The order-alignment map $\Psi(A) = (\theta_A, \sigma_A, 1 - \gamma_A) \in [0, 1]^3$ sending
the ALA state space with reversed restraint polarity to the unit cube with the ordinary
coordinatewise order. -/
def orderAlign (A : ALAState) : unitInterval × unitInterval × unitInterval :=
  (A.theta, A.sigma, A.rho)

/-- Inverse of the order-alignment map $\Psi^{-1}(\theta, \sigma, \rho) = (\theta, \sigma,
1 - \rho)$. -/
def orderAlignInv (p : unitInterval × unitInterval × unitInterval) : ALAState :=
  ⟨p.1, p.2.1, unitInterval.symm p.2.2⟩

lemma orderAlign_apply (A : ALAState) : orderAlign A = (A.theta, A.sigma, A.rho) := rfl

lemma orderAlignInv_apply (p : unitInterval × unitInterval × unitInterval) :
    orderAlignInv p = ⟨p.1, p.2.1, unitInterval.symm p.2.2⟩ := rfl

@[simp]
lemma orderAlign_orderAlignInv (p : unitInterval × unitInterval × unitInterval) :
    orderAlign (orderAlignInv p) = p := by
  rcases p with ⟨θ, σ, ρ⟩
  simp [orderAlign, orderAlignInv, ALAState.rho]

@[simp]
lemma orderAlignInv_orderAlign (A : ALAState) :
    orderAlignInv (orderAlign A) = A := by
  cases A
  simp [orderAlign, orderAlignInv, ALAState.rho]

/-- **Order alignment**: for all $A, B \in \mathcal{A}$, $A \preceq_{\mathcal{A}} B$ holds if and
only if $\Psi(A) \le_{\mathrm{cw}} \Psi(B)$ in the coordinatewise order on $[0, 1]^3$. -/
theorem orderAlign_le_iff {A B : ALAState} :
    A ≤ B ↔ orderAlign A ≤ orderAlign B := by
  simp [orderAlign, Prod.le_def]

/-- Strict version of order alignment: $A \prec_{\mathcal{A}} B \iff \Psi(A) <_{\mathrm{cw}}
\Psi(B)$. -/
theorem orderAlign_lt_iff {A B : ALAState} :
    A < B ↔ orderAlign A < orderAlign B := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, orderAlign_le_iff, orderAlign_le_iff]

/-- The order-alignment map $\Psi$ as an order isomorphism $\mathcal{A} \simeq_o [0, 1]^3$. -/
def orderAlignOrderIso : ALAState ≃o unitInterval × unitInterval × unitInterval where
  toFun := orderAlign
  invFun := orderAlignInv
  left_inv := orderAlignInv_orderAlign
  right_inv := orderAlign_orderAlignInv
  map_rel_iff' := orderAlign_le_iff.symm

@[simp]
lemma orderAlignOrderIso_apply (A : ALAState) : orderAlignOrderIso A = orderAlign A := rfl

@[simp]
lemma orderAlignOrderIso_symm_apply (p : unitInterval × unitInterval × unitInterval) :
    orderAlignOrderIso.symm p = orderAlignInv p := rfl

/-- The order-alignment map $\Psi$ as a homeomorphism $\mathcal{A} \simeq_t [0, 1]^3$. -/
def orderAlignHomeomorph : ALAState ≃ₜ unitInterval × unitInterval × unitInterval where
  toEquiv := orderAlignOrderIso.toEquiv
  continuous_toFun :=
    TypedALAState.continuous_theta.prodMk
      (TypedALAState.continuous_sigma.prodMk ALAState.continuous_rho)
  continuous_invFun :=
    TypedALAState.continuous_mk continuous_fst (continuous_fst.comp continuous_snd)
      (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_snd))

/-! ### Extremal Bounds and Lattice Structure -/

/-- Explicit coordinates of the bottom state $\bot_{\mathcal{A}} = (0, 0, 1)$. -/
theorem ala_bot_eq : (⊥ : ALAState) = ⟨0, 0, 1⟩ := rfl

/-- Explicit coordinates of the top state $\top_{\mathcal{A}} = (1, 1, 0)$. -/
theorem ala_top_eq : (⊤ : ALAState) = ⟨1, 1, 0⟩ := rfl

/-- **Bounds**: every ALA state $A \in \mathcal{A}$ satisfies
$\bot_{\mathcal{A}} \preceq_{\mathcal{A}} A \preceq_{\mathcal{A}} \top_{\mathcal{A}}$. -/
theorem ala_bounds (A : ALAState) : (⊥ : ALAState) ≤ A ∧ A ≤ (⊤ : ALAState) :=
  ⟨bot_le, le_top⟩

/-- The normalized ALA state space is non-degenerate: $\bot_{\mathcal{A}} \prec_{\mathcal{A}}
\top_{\mathcal{A}}$. -/
theorem ala_bot_lt_top : (⊥ : ALAState) < (⊤ : ALAState) := by
  rw [ala_lt_iff_coords]
  refine ⟨⟨unitInterval.nonneg', unitInterval.nonneg', unitInterval.nonneg'⟩, Or.inl ?_⟩
  exact zero_lt_one

/-- Explicit coordinate formula for the cognitive join
$A \vee_{\mathcal{A}} B = (\max\{\theta_A, \theta_B\}, \max\{\sigma_A, \sigma_B\},
\min\{\gamma_A, \gamma_B\})$. -/
theorem ala_sup_eq (A B : ALAState) :
    A ⊔ B = ⟨max A.theta B.theta, max A.sigma B.sigma, min A.gamma B.gamma⟩ := rfl

/-- Explicit coordinate formula for the cognitive meet
$A \wedge_{\mathcal{A}} B = (\min\{\theta_A, \theta_B\}, \min\{\sigma_A, \sigma_B\},
\max\{\gamma_A, \gamma_B\})$. -/
theorem ala_inf_eq (A B : ALAState) :
    A ⊓ B = ⟨min A.theta B.theta, min A.sigma B.sigma, max A.gamma B.gamma⟩ := rfl

/-- **Least upper bound**: for all $A, B \in \mathcal{A}$, $A \vee_{\mathcal{A}} B$ is the least
upper bound of $\{A, B\}$ with respect to $\preceq_{\mathcal{A}}$. -/
theorem ala_isLUB_sup (A B : ALAState) : IsLUB ({A, B} : Set ALAState) (A ⊔ B) :=
  isLUB_pair

/-- **Greatest lower bound**: for all $A, B \in \mathcal{A}$, $A \wedge_{\mathcal{A}} B$ is the
greatest lower bound of $\{A, B\}$ with respect to $\preceq_{\mathcal{A}}$. -/
theorem ala_isGLB_inf (A B : ALAState) : IsGLB ({A, B} : Set ALAState) (A ⊓ B) :=
  isGLB_pair

/-- **Bounded distributive lattice**: $(\mathcal{A}, \vee_{\mathcal{A}}, \wedge_{\mathcal{A}},
\bot_{\mathcal{A}}, \top_{\mathcal{A}})$ is a bounded distributive lattice under the reversed-
restraint cognitive order, matching the pullback of the coordinatewise lattice on $[0, 1]^3$ along
the order isomorphism $\Psi$. -/
theorem ala_bounded_distrib_lattice :
    (∃ inst : DistribLattice ALAState,
      inst.toLE = TypedALAState.instLE ∧
      inst.sup = (· ⊔ ·) ∧ inst.inf = (· ⊓ ·)) ∧
      (∃ inst : BoundedOrder ALAState,
        inst.bot = ⟨0, 0, 1⟩ ∧ inst.top = ⟨1, 1, 0⟩) ∧
      (∀ A B C : ALAState, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)) ∧
      (∀ A B C : ALAState, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) ∧
      (∀ A B : ALAState, orderAlign (A ⊔ B) = orderAlign A ⊔ orderAlign B) ∧
      (∀ A B : ALAState, orderAlign (A ⊓ B) = orderAlign A ⊓ orderAlign B) :=
  ⟨⟨inferInstance, rfl, rfl, rfl⟩, ⟨inferInstance, rfl, rfl⟩,
    fun A B C ↦ sup_inf_left A B C,
    fun A B C ↦ inf_sup_left A B C,
    fun A B ↦ orderAlignOrderIso.map_sup A B,
    fun A B ↦ orderAlignOrderIso.map_inf A B⟩

/-- Verification of the incomparable meet--join geometry example
$a = (0.30, 0.65, 0.70)$, $b = (0.70, 0.25, 0.35)$ with
$a \wedge_{\mathcal{A}} b = (0.30, 0.25, 0.70)$ and
$a \vee_{\mathcal{A}} b = (0.70, 0.65, 0.35)$. -/
theorem meet_join_incomparability_example :
    let a : ALAState :=
      ⟨⟨3 / 10, by norm_num, by norm_num⟩,
       ⟨13 / 20, by norm_num, by norm_num⟩,
       ⟨7 / 10, by norm_num, by norm_num⟩⟩
    let b : ALAState :=
      ⟨⟨7 / 10, by norm_num, by norm_num⟩,
       ⟨1 / 4, by norm_num, by norm_num⟩,
       ⟨7 / 20, by norm_num, by norm_num⟩⟩
    Incomparable a b ∧
      a ⊓ b =
        ⟨⟨3 / 10, by norm_num, by norm_num⟩,
         ⟨1 / 4, by norm_num, by norm_num⟩,
         ⟨7 / 10, by norm_num, by norm_num⟩⟩ ∧
      a ⊔ b =
        ⟨⟨7 / 10, by norm_num, by norm_num⟩,
         ⟨13 / 20, by norm_num, by norm_num⟩,
         ⟨7 / 20, by norm_num, by norm_num⟩⟩ := by
  intro a b
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have hσ : (13 / 20 : ℝ) ≤ 1 / 4 := h.2.1
    norm_num at hσ
  · intro h
    have hθ : (7 / 10 : ℝ) ≤ 3 / 10 := h.1
    norm_num at hθ
  · ext
    · change min (3 / 10 : ℝ) (7 / 10) = 3 / 10; norm_num
    · change min (13 / 20 : ℝ) (1 / 4) = 1 / 4; norm_num
    · change max (7 / 10 : ℝ) (7 / 20) = 7 / 10; norm_num
  · ext
    · change max (3 / 10 : ℝ) (7 / 10) = 7 / 10; norm_num
    · change max (13 / 20 : ℝ) (1 / 4) = 13 / 20; norm_num
    · change min (7 / 10 : ℝ) (7 / 20) = 7 / 20; norm_num

/-! ### The Interpretive Complement -/

namespace ALAState

/-- The interpretive complement $A^c = (1 - \theta_A, \sigma_A, \gamma_A)$, reversing only the
valuation coordinate while preserving contextual alignment and epistemic restraint. -/
def icompl (A : ALAState) : ALAState :=
  ⟨unitInterval.symm A.theta, A.sigma, A.gamma⟩

@[simp]
lemma icompl_theta (A : ALAState) : A.icompl.theta = unitInterval.symm A.theta := rfl

lemma coe_icompl_theta (A : ALAState) : (A.icompl.theta : ℝ) = 1 - (A.theta : ℝ) :=
  unitInterval.coe_symm_eq A.theta

@[simp]
lemma icompl_sigma (A : ALAState) : A.icompl.sigma = A.sigma := rfl

@[simp]
lemma icompl_gamma (A : ALAState) : A.icompl.gamma = A.gamma := rfl

/-- **Basic properties of the interpretive complement**: $(A^c)^c = A$, and $A^c$ preserves both
contextual alignment and epistemic restraint. -/
@[simp]
theorem icompl_icompl (A : ALAState) : A.icompl.icompl = A := by
  ext
  · simp
  · rfl
  · rfl

/-- The interpretive complement $A \mapsto A^c$ is an involution on $\mathcal{A}$. -/
theorem icompl_involutive : Function.Involutive ALAState.icompl :=
  icompl_icompl

end ALAState

/-- Concrete example showing that the interpretive complement breaks comparability:
$a = (0.25, 0.40, 0.70) \preceq_{\mathcal{A}} (0.55, 0.60, 0.50) = b$, yet
$a^c \parallel_{\mathcal{A}} b^c$. -/
theorem icompl_breaks_comparability_example :
    let a : ALAState :=
      ⟨⟨1 / 4, by norm_num, by norm_num⟩,
       ⟨2 / 5, by norm_num, by norm_num⟩,
       ⟨7 / 10, by norm_num, by norm_num⟩⟩
    let b : ALAState :=
      ⟨⟨11 / 20, by norm_num, by norm_num⟩,
       ⟨3 / 5, by norm_num, by norm_num⟩,
       ⟨1 / 2, by norm_num, by norm_num⟩⟩
    a ≤ b ∧ Incomparable a.icompl b.icompl := by
  intro a b
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change (1 / 4 : ℝ) ≤ 11 / 20; norm_num
  · change (2 / 5 : ℝ) ≤ 3 / 5; norm_num
  · change (1 / 2 : ℝ) ≤ 7 / 10; norm_num
  · intro h
    have hθ : (a.icompl.theta : ℝ) ≤ (b.icompl.theta : ℝ) := h.1
    rw [ALAState.coe_icompl_theta, ALAState.coe_icompl_theta] at hθ
    have hnum : 1 - (1 / 4 : ℝ) ≤ 1 - 11 / 20 := hθ
    norm_num at hnum
  · intro h
    have hσ : (3 / 5 : ℝ) ≤ 2 / 5 := h.2.1
    norm_num at hσ

/-- The interpretive complement is not monotone with respect to the cognitive order. -/
theorem not_monotone_icompl : ¬ Monotone ALAState.icompl := by
  intro hm
  obtain ⟨hle, hinc⟩ := icompl_breaks_comparability_example
  exact hinc.1 (hm hle)

/-- The interpretive complement is not antitone (order-reversing) with respect to the cognitive
order. -/
theorem not_antitone_icompl : ¬ Antitone ALAState.icompl := by
  intro ha
  obtain ⟨hle, hinc⟩ := icompl_breaks_comparability_example
  exact hinc.2 (ha hle)

/-- The interpretive complement is not a Boolean lattice complement: in general
$A \vee_{\mathcal{A}} A^c \ne \top_{\mathcal{A}}$. -/
theorem exists_sup_icompl_ne_top : ∃ A : ALAState, A ⊔ A.icompl ≠ ⊤ := by
  refine ⟨⊥, fun h ↦ ?_⟩
  have hσ := congrArg TypedALAState.sigma h
  simp at hσ

/-- The interpretive complement is not a Boolean lattice complement: in general
$A \wedge_{\mathcal{A}} A^c \ne \bot_{\mathcal{A}}$. -/
theorem exists_inf_icompl_ne_bot : ∃ A : ALAState, A ⊓ A.icompl ≠ ⊥ := by
  refine ⟨⊤, fun h ↦ ?_⟩
  have hσ := congrArg TypedALAState.sigma h
  simp at hσ

end Papers.arxiv_2608_15093
