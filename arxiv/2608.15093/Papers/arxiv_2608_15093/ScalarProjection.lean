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

public import Papers.arxiv_2608_15093.CognitiveOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Scalar Projection as a Delayed Interface

This module formalizes Section 5 of Edalatpanah's *The Awareness Logic of Ambiguity (ALA)*
(`arXiv:2608.15093v1`), developing rolewise standardization from heterogeneous typed carriers
$\mathcal{A}^\star \to \mathcal{A}$, boundary-grounded, weakly admissible ($\Phi_{\mathrm{wadm}}$),
and strictly admissible ($\Phi_{\mathrm{adm}}$) scalar projections, positive weighted and
response-adjusted order-aligned projection families over the open simplex $\Delta_+^2$, the
balanced projection and conservative-weighting comparison, weak-but-not-strict admissibility of
the pure valuation readout, order-unanimity across all strictly admissible projections, and the
reversed operational polarity of epistemic restraint.

## Main declarations

- `rolewiseStandardize`, `monotone_rolewiseStandardize`, `strictMono_rolewiseStandardize`,
  `continuous_rolewiseStandardize`: rolewise standardization interface
  $\mathcal{R} = \rho_\theta \times \rho_\sigma \times \rho_\gamma : \mathcal{A}^\star \to
  \mathcal{A}$ preserving the cognitive order without cross-role mixing.
- `IsBoundaryGrounded`, `IsWeaklyAdmissible`, `IsStrictlyIsotone`, `IsStrictlyAdmissible`,
  `weaklyAdmissibleSet`, `strictlyAdmissibleSet`,
  `strictlyAdmissibleSet_subset_weaklyAdmissibleSet`: admissibility classes for scalar interfaces
  $\phi : \mathcal{A} \to [0, 1]$.
- `openSimplex`, `weightedProj`, `isStrictlyAdmissible_weightedProj`: open probability simplex
  $\Delta_+^2$ and strict admissibility of positive weighted order-aligned projections $\phi_w$.
- `IsResponseFun`, `responseAdjustedProj`, `isStrictlyAdmissible_responseAdjustedProj`:
  strictly increasing coordinate response functions and strict admissibility of response-adjusted
  projections $\phi_{w,\eta}$.
- `balancedWeights`, `balancedProj`, `isStrictlyAdmissible_balancedProj`,
  `balanced_and_conservative_projection_example`: the balanced projection $\phi_{\mathrm{bal}}$
  and exact numerical comparison against a conservative weighting policy.
- `pureValuationProj`, `isWeaklyAdmissible_pureValuationProj`,
  `not_isStrictlyAdmissible_pureValuationProj`: proof that $\phi_\theta(A) = \theta_A$ is weakly
  admissible but fails strict admissibility.
- `order_unanimity_le`, `order_unanimity_lt`, `order_unanimity_no_reversal`: order-unanimity of
  all strictly admissible projections under cognitive dominance.
- `restraint_polarity_order_le`, `restraint_polarity_order`, `restraint_polarity_proj`,
  `hasDerivAt_weightedProj_gamma`, `deriv_weightedProj_gamma`: reversed operational polarity of
  epistemic restraint in the cognitive order, in every strictly admissible projection, and via the
  negative partial derivative $\partial \phi_w / \partial \gamma = -w_\rho < 0$.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`):

- Remark:
  `rolewiseStandardize`, `rolewiseStandardize_comp`, `monotone_rolewiseStandardize`,
  `strictMono_rolewiseStandardize`, `continuous_rolewiseStandardize`.
- Definitions (Boundary-grounded, weakly admissible, strictly isotone, and strictly admissible
  scalar projections): `IsBoundaryGrounded`, `IsWeaklyAdmissible`, `IsStrictlyIsotone`,
  `IsStrictlyAdmissible`, `weaklyAdmissibleSet`, `strictlyAdmissibleSet`,
  `strictlyAdmissibleSet_subset_weaklyAdmissibleSet`.
- `\label{eq:weighted-order-aligned-projection}` and Proposition (Admissibility of positive
  weighted order-aligned projections): `openSimplex`, `weightedProj`,
  `isStrictlyAdmissible_weightedProj`.
- Definition and Proposition (`\label{eq:response-adjusted-projection}`, Admissibility of
  response-adjusted projections): `IsResponseFun`, `responseAdjustedProj`,
  `isStrictlyAdmissible_responseAdjustedProj`.
- `\label{eq:balanced-projection}` and Example (Balanced and conservative projections):
  `balancedWeights`, `balancedProj`, `coe_balancedProj`, `isStrictlyAdmissible_balancedProj`,
  `balanced_and_conservative_projection_example`.
- Proposition (Weak but not strict admissibility of pure valuation): `pureValuationProj`,
  `isWeaklyAdmissible_pureValuationProj`, `not_isStrictlyAdmissible_pureValuationProj`,
  `strictlyAdmissibleSet_ssubset_weaklyAdmissibleSet`.
- Proposition (`\label{prop:order-unanimity}`, Order-unanimity of admissible projections):
  `order_unanimity_le`, `order_unanimity_lt`, `order_unanimity_no_reversal`.
- Proposition (Polarity incompatibility of confidence and epistemic restraint) and partial
  derivative signature: `restraint_polarity_order_le`, `restraint_polarity_order`,
  `restraint_polarity_proj`, `hasDerivAt_weightedProj_gamma`, `deriv_weightedProj_gamma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Rolewise Standardization Before Cross-Role Projection -/

/-- The rolewise standardization interface
$\mathcal{R} = \rho_\theta \times \rho_\sigma \times \rho_\gamma : \mathcal{A}^\star \to
\mathcal{A} = [0, 1]^3$, mapping each role carrier into $[0, 1]$ independently without mixing
valuation, contextual alignment, and epistemic restraint. -/
def rolewiseStandardize {Lθ Lσ Lγ : Type*}
    (rθ : Lθ → unitInterval) (rσ : Lσ → unitInterval) (rγ : Lγ → unitInterval)
    (a : TypedALAState Lθ Lσ Lγ) : ALAState :=
  ⟨rθ a.theta, rσ a.sigma, rγ a.gamma⟩

@[simp]
lemma rolewiseStandardize_theta {Lθ Lσ Lγ : Type*}
    (rθ : Lθ → unitInterval) (rσ : Lσ → unitInterval) (rγ : Lγ → unitInterval)
    (a : TypedALAState Lθ Lσ Lγ) :
    (rolewiseStandardize rθ rσ rγ a).theta = rθ a.theta := rfl

@[simp]
lemma rolewiseStandardize_sigma {Lθ Lσ Lγ : Type*}
    (rθ : Lθ → unitInterval) (rσ : Lσ → unitInterval) (rγ : Lγ → unitInterval)
    (a : TypedALAState Lθ Lσ Lγ) :
    (rolewiseStandardize rθ rσ rγ a).sigma = rσ a.sigma := rfl

@[simp]
lemma rolewiseStandardize_gamma {Lθ Lσ Lγ : Type*}
    (rθ : Lθ → unitInterval) (rσ : Lσ → unitInterval) (rγ : Lγ → unitInterval)
    (a : TypedALAState Lθ Lσ Lγ) :
    (rolewiseStandardize rθ rσ rγ a).gamma = rγ a.gamma := rfl

/-- Factorization of a rolewise standardization interface through within-carrier normalizations
$N_r$ followed by rolewise scalar readouts $q_r$ ($\rho_r = q_r \circ N_r$). -/
theorem rolewiseStandardize_comp {Lθ Lσ Lγ Mθ Mσ Mγ : Type*}
    (qθ : Mθ → unitInterval) (qσ : Mσ → unitInterval) (qγ : Mγ → unitInterval)
    (Nθ : Lθ → Mθ) (Nσ : Lσ → Mσ) (Nγ : Lγ → Mγ) (a : TypedALAState Lθ Lσ Lγ) :
    rolewiseStandardize (qθ ∘ Nθ) (qσ ∘ Nσ) (qγ ∘ Nγ) a =
      rolewiseStandardize qθ qσ qγ ⟨Nθ a.theta, Nσ a.sigma, Nγ a.gamma⟩ := rfl

/-- If each native role standardization map $\rho_\theta, \rho_\sigma, \rho_\gamma$ is
order-preserving on its own carrier, then the product interface $\mathcal{R} = \rho_\theta \times
\rho_\sigma \times \rho_\gamma$ is monotone with respect to the typed cognitive order
(automatically respecting the reversed polarity of epistemic restraint). -/
theorem monotone_rolewiseStandardize {Lθ Lσ Lγ : Type*}
    [Preorder Lθ] [Preorder Lσ] [Preorder Lγ]
    {rθ : Lθ → unitInterval} {rσ : Lσ → unitInterval} {rγ : Lγ → unitInterval}
    (hθ : Monotone rθ) (hσ : Monotone rσ) (hγ : Monotone rγ) :
    Monotone (rolewiseStandardize rθ rσ rγ) := by
  intro a b hab
  exact ⟨hθ hab.1, hσ hab.2.1, hγ hab.2.2⟩

/-- If each native role standardization map $\rho_\theta, \rho_\sigma, \rho_\gamma$ is strictly
increasing on its own partially ordered carrier, then the product interface $\mathcal{R}$ is
strictly monotone with respect to the typed cognitive order. -/
theorem strictMono_rolewiseStandardize {Lθ Lσ Lγ : Type*}
    [PartialOrder Lθ] [PartialOrder Lσ] [PartialOrder Lγ]
    {rθ : Lθ → unitInterval} {rσ : Lσ → unitInterval} {rγ : Lγ → unitInterval}
    (hθ : StrictMono rθ) (hσ : StrictMono rσ) (hγ : StrictMono rγ) :
    StrictMono (rolewiseStandardize rθ rσ rγ) := by
  intro a b hab
  rw [lt_iff_le_and_ne] at hab ⊢
  refine ⟨monotone_rolewiseStandardize hθ.monotone hσ.monotone hγ.monotone hab.1, fun heq ↦ ?_⟩
  rcases eq_or_lt_of_le hab.1.1 with heθ | hltθ
  · rcases eq_or_lt_of_le hab.1.2.1 with heσ | hltσ
    · rcases eq_or_lt_of_le hab.1.2.2 with heγ | hltγ
      · exact hab.2 (TypedALAState.ext heθ heσ heγ.symm)
      · exact (hγ hltγ).ne' (congrArg TypedALAState.gamma heq)
    · exact (hσ hltσ).ne (congrArg TypedALAState.sigma heq)
  · exact (hθ hltθ).ne (congrArg TypedALAState.theta heq)

/-- Rolewise standardization is continuous whenever each component standardization map is
continuous. -/
theorem continuous_rolewiseStandardize {Lθ Lσ Lγ : Type*}
    [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ]
    {rθ : Lθ → unitInterval} {rσ : Lσ → unitInterval} {rγ : Lγ → unitInterval}
    (hθ : Continuous rθ) (hσ : Continuous rσ) (hγ : Continuous rγ) :
    Continuous (rolewiseStandardize rθ rσ rγ) :=
  TypedALAState.continuous_mk
    (hθ.comp TypedALAState.continuous_theta)
    (hσ.comp TypedALAState.continuous_sigma)
    (hγ.comp TypedALAState.continuous_gamma)

/-! ### Admissible Scalar Projections -/

/-- A scalar projection $\phi : \mathcal{A} \to [0, 1]$ is boundary-grounded if it maps the
bottom state $\bot_{\mathcal{A}} = (0, 0, 1)$ to $0$ and the top state
$\top_{\mathcal{A}} = (1, 1, 0)$ to $1$. -/
def IsBoundaryGrounded (φ : ALAState → unitInterval) : Prop :=
  φ ⊥ = 0 ∧ φ ⊤ = 1

@[simp]
lemma isBoundaryGrounded_iff (φ : ALAState → unitInterval) :
    IsBoundaryGrounded φ ↔ φ ⊥ = 0 ∧ φ ⊤ = 1 :=
  Iff.rfl

/-- A scalar projection $\phi : \mathcal{A} \to [0, 1]$ is weakly admissible if it is continuous,
boundary-grounded, and monotone (isotone) with respect to the ALA cognitive order. -/
def IsWeaklyAdmissible (φ : ALAState → unitInterval) : Prop :=
  Continuous φ ∧ IsBoundaryGrounded φ ∧ Monotone φ

@[simp]
lemma isWeaklyAdmissible_iff (φ : ALAState → unitInterval) :
    IsWeaklyAdmissible φ ↔ Continuous φ ∧ IsBoundaryGrounded φ ∧ Monotone φ :=
  Iff.rfl

/-- A scalar projection $\phi : \mathcal{A} \to [0, 1]$ is strictly isotone if every strict
cognitive improvement $A \prec_{\mathcal{A}} B$ satisfies $\phi(A) < \phi(B)$. -/
def IsStrictlyIsotone (φ : ALAState → unitInterval) : Prop :=
  StrictMono φ

@[simp]
lemma isStrictlyIsotone_iff (φ : ALAState → unitInterval) :
    IsStrictlyIsotone φ ↔ StrictMono φ :=
  Iff.rfl

/-- A scalar projection $\phi : \mathcal{A} \to [0, 1]$ is strictly admissible if it is weakly
admissible and strictly isotone with respect to the ALA cognitive order. -/
def IsStrictlyAdmissible (φ : ALAState → unitInterval) : Prop :=
  IsWeaklyAdmissible φ ∧ IsStrictlyIsotone φ

@[simp]
lemma isStrictlyAdmissible_iff (φ : ALAState → unitInterval) :
    IsStrictlyAdmissible φ ↔ IsWeaklyAdmissible φ ∧ IsStrictlyIsotone φ :=
  Iff.rfl

/-- Continuity, boundary grounding, and strict monotonicity suffice for strict admissibility, since
strict monotonicity on a partial order implies weak monotonicity. -/
lemma isStrictlyAdmissible_of_strictMono {φ : ALAState → unitInterval}
    (hc : Continuous φ) (hb : IsBoundaryGrounded φ) (hs : StrictMono φ) :
    IsStrictlyAdmissible φ :=
  ⟨⟨hc, hb, hs.monotone⟩, hs⟩

/-- The set $\Phi_{\mathrm{wadm}}$ of all weakly admissible scalar projections
$\mathcal{A} \to [0, 1]$. -/
def weaklyAdmissibleSet : Set (ALAState → unitInterval) :=
  {φ | IsWeaklyAdmissible φ}

/-- The set $\Phi_{\mathrm{adm}}$ of all strictly admissible scalar projections
$\mathcal{A} \to [0, 1]$. -/
def strictlyAdmissibleSet : Set (ALAState → unitInterval) :=
  {φ | IsStrictlyAdmissible φ}

@[simp]
lemma mem_weaklyAdmissibleSet {φ : ALAState → unitInterval} :
    φ ∈ weaklyAdmissibleSet ↔ IsWeaklyAdmissible φ :=
  Iff.rfl

@[simp]
lemma mem_strictlyAdmissibleSet {φ : ALAState → unitInterval} :
    φ ∈ strictlyAdmissibleSet ↔ IsStrictlyAdmissible φ :=
  Iff.rfl

/-- Every strictly admissible scalar projection is weakly admissible:
$\Phi_{\mathrm{adm}} \subseteq \Phi_{\mathrm{wadm}}$. -/
theorem strictlyAdmissibleSet_subset_weaklyAdmissibleSet :
    strictlyAdmissibleSet ⊆ weaklyAdmissibleSet :=
  fun _ h ↦ h.1

/-- Composing a rolewise monotone standardization interface $\mathcal{R} : \mathcal{A}^\star \to
\mathcal{A}$ with a weakly admissible scalar projection $\phi : \mathcal{A} \to [0, 1]$ yields a
monotone delayed scalar readout on the heterogeneous carrier $\mathcal{A}^\star$. -/
theorem monotone_comp_rolewiseStandardize {Lθ Lσ Lγ : Type*}
    [Preorder Lθ] [Preorder Lσ] [Preorder Lγ]
    {rθ : Lθ → unitInterval} {rσ : Lσ → unitInterval} {rγ : Lγ → unitInterval}
    {φ : ALAState → unitInterval}
    (hθ : Monotone rθ) (hσ : Monotone rσ) (hγ : Monotone rγ)
    (hφ : IsWeaklyAdmissible φ) :
    Monotone (φ ∘ rolewiseStandardize rθ rσ rγ) :=
  hφ.2.2.comp (monotone_rolewiseStandardize hθ hσ hγ)

/-! ### Open Probability Simplex and Positive Weighted Projections -/

/-- The relative interior $\Delta_+^{n-1}$ of the probability simplex in $\mathbb{R}^n$:
strictly positive weights summing to $1$. -/
def openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}

@[simp]
lemma mem_openSimplex_iff {n : ℕ} {w : Fin n → ℝ} :
    w ∈ openSimplex n ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

/-- Any inhabited open probability simplex has strictly positive ambient dimension. -/
lemma openSimplex_nonempty_fin {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ openSimplex n) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  have hsum : (0 : ℝ) = 1 := by simpa using hw.2
  norm_num at hsum

/-- Explicit three-term sum identity $w_0 + w_1 + w_2 = 1$ for $w \in \Delta_+^2$. -/
lemma openSimplex_sum_three {w : Fin 3 → ℝ} (hw : w ∈ openSimplex 3) :
    w 0 + w 1 + w 2 = 1 := by
  simpa [Fin.sum_univ_three] using hw.2

/-- In dimension $n \ge 2$, every coordinate of a point in the open probability simplex lies
strictly below $1$, so $w \in (0, 1)^n$. -/
lemma openSimplex_lt_one {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ openSimplex n)
    (hn : 2 ≤ n) (i : Fin n) : w i < 1 := by
  have hj_ex : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have := congrArg Fin.val h
      dsimp at this
      omega
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      have := congrArg Fin.val h
      dsimp at this
      omega
  obtain ⟨j, hji⟩ := hj_ex
  have hle : w j ≤ ∑ k ∈ Finset.univ.erase i, w k :=
    Finset.single_le_sum (fun k _ ↦ (hw.1 k).le) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  have hsplit : w i + ∑ k ∈ Finset.univ.erase i, w k = 1 := by
    rw [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hw.2]
  linarith [hw.1 j]

/-- Positive weighted order-aligned scalar projection
$\phi_w(A) = w_\theta \theta_A + w_\sigma \sigma_A + w_\rho (1 - \gamma_A)$ for
$w = (w_\theta, w_\sigma, w_\rho) \in \Delta_+^2$. -/
def weightedProj (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3) (A : ALAState) : unitInterval :=
  ⟨w 0 * (A.theta : ℝ) + w 1 * (A.sigma : ℝ) + w 2 * (1 - (A.gamma : ℝ)),
    by
      have h0 : 0 ≤ w 0 * (A.theta : ℝ) := mul_nonneg (hw.1 0).le (unitInterval.nonneg A.theta)
      have h1 : 0 ≤ w 1 * (A.sigma : ℝ) := mul_nonneg (hw.1 1).le (unitInterval.nonneg A.sigma)
      have h2 : 0 ≤ w 2 * (1 - (A.gamma : ℝ)) :=
        mul_nonneg (hw.1 2).le (sub_nonneg.mpr (unitInterval.le_one A.gamma))
      linarith,
    by
      have h0 : w 0 * (A.theta : ℝ) ≤ w 0 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (unitInterval.le_one A.theta) (hw.1 0).le
      have h1 : w 1 * (A.sigma : ℝ) ≤ w 1 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (unitInterval.le_one A.sigma) (hw.1 1).le
      have h2 : w 2 * (1 - (A.gamma : ℝ)) ≤ w 2 := by
        have hρ : 1 - (A.gamma : ℝ) ≤ 1 := by linarith [unitInterval.nonneg A.gamma]
        simpa [mul_one] using mul_le_mul_of_nonneg_left hρ (hw.1 2).le
      linarith [openSimplex_sum_three hw]⟩

@[simp]
lemma coe_weightedProj (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3) (A : ALAState) :
    (weightedProj w hw A : ℝ) =
      w 0 * (A.theta : ℝ) + w 1 * (A.sigma : ℝ) + w 2 * (1 - (A.gamma : ℝ)) := rfl

/-- **Admissibility of positive weighted order-aligned projections**: for every weight vector
$w \in \Delta_+^2$, the affine projection $\phi_w$ is strictly admissible on
$(\mathcal{A}, \preceq_{\mathcal{A}})$. -/
theorem isStrictlyAdmissible_weightedProj (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3) :
    IsStrictlyAdmissible (weightedProj w hw) := by
  refine isStrictlyAdmissible_of_strictMono ?_ ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    have hcθ : Continuous (fun A : ALAState ↦ (A.theta : ℝ)) :=
      continuous_subtype_val.comp TypedALAState.continuous_theta
    have hcσ : Continuous (fun A : ALAState ↦ (A.sigma : ℝ)) :=
      continuous_subtype_val.comp TypedALAState.continuous_sigma
    have hcγ : Continuous (fun A : ALAState ↦ (A.gamma : ℝ)) :=
      continuous_subtype_val.comp TypedALAState.continuous_gamma
    exact ((continuous_const.mul hcθ).add (continuous_const.mul hcσ)).add
      (continuous_const.mul (continuous_const.sub hcγ))
  · constructor
    · ext
      simp [ala_bot_eq]
    · ext
      simp [ala_top_eq, openSimplex_sum_three hw]
  · intro A B hAB
    rw [ala_lt_iff_coords] at hAB
    obtain ⟨⟨hθ, hσ, hγ⟩, hstrict⟩ := hAB
    change (weightedProj w hw A : ℝ) < (weightedProj w hw B : ℝ)
    simp only [coe_weightedProj]
    have hθ' : (A.theta : ℝ) ≤ (B.theta : ℝ) := hθ
    have hσ' : (A.sigma : ℝ) ≤ (B.sigma : ℝ) := hσ
    have hγ' : (B.gamma : ℝ) ≤ (A.gamma : ℝ) := hγ
    have hw0 := hw.1 0
    have hw1 := hw.1 1
    have hw2 := hw.1 2
    have hdθ : 0 ≤ w 0 * ((B.theta : ℝ) - (A.theta : ℝ)) :=
      mul_nonneg hw0.le (sub_nonneg.mpr hθ')
    have hdσ : 0 ≤ w 1 * ((B.sigma : ℝ) - (A.sigma : ℝ)) :=
      mul_nonneg hw1.le (sub_nonneg.mpr hσ')
    have hdρ : 0 ≤ w 2 * ((1 - (B.gamma : ℝ)) - (1 - (A.gamma : ℝ))) :=
      mul_nonneg hw2.le (by linarith)
    have hpos :
        0 < w 0 * ((B.theta : ℝ) - (A.theta : ℝ)) +
            w 1 * ((B.sigma : ℝ) - (A.sigma : ℝ)) +
            w 2 * ((1 - (B.gamma : ℝ)) - (1 - (A.gamma : ℝ))) := by
      rcases hstrict with hlt | hlt | hlt
      · have : 0 < w 0 * ((B.theta : ℝ) - (A.theta : ℝ)) :=
          mul_pos hw0 (sub_pos.mpr hlt)
        linarith
      · have : 0 < w 1 * ((B.sigma : ℝ) - (A.sigma : ℝ)) :=
          mul_pos hw1 (sub_pos.mpr hlt)
        linarith
      · have hlt' : (B.gamma : ℝ) < (A.gamma : ℝ) := hlt
        have : 0 < w 2 * ((1 - (B.gamma : ℝ)) - (1 - (A.gamma : ℝ))) :=
          mul_pos hw2 (by linarith)
        linarith
    linarith

/-! ### Response-Adjusted Order-Aligned Projections -/

/-- A coordinate response function $\eta : [0, 1] \to [0, 1]$ is continuous, strictly increasing,
and boundary-preserving ($\eta(0) = 0$ and $\eta(1) = 1$). -/
def IsResponseFun (η : unitInterval → unitInterval) : Prop :=
  Continuous η ∧ StrictMono η ∧ η 0 = 0 ∧ η 1 = 1

@[simp]
lemma isResponseFun_iff (η : unitInterval → unitInterval) :
    IsResponseFun η ↔ Continuous η ∧ StrictMono η ∧ η 0 = 0 ∧ η 1 = 1 :=
  Iff.rfl

/-- The identity map on $[0, 1]$ is a valid coordinate response function. -/
lemma isResponseFun_id : IsResponseFun id :=
  ⟨continuous_id, strictMono_id, rfl, rfl⟩

/-- Response-adjusted order-aligned scalar projection
$\phi_{w,\eta}(A) = w_\theta \eta_\theta(\theta_A) + w_\sigma \eta_\sigma(\sigma_A) +
w_\rho \eta_\rho(1 - \gamma_A)$ for $w \in \Delta_+^2$ and coordinate response functions
$\eta_\theta, \eta_\sigma, \eta_\rho : [0, 1] \to [0, 1]$. -/
def responseAdjustedProj (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3)
    (ηθ ησ ηρ : unitInterval → unitInterval) (A : ALAState) : unitInterval :=
  ⟨w 0 * (ηθ A.theta : ℝ) + w 1 * (ησ A.sigma : ℝ) + w 2 * (ηρ A.rho : ℝ),
    by
      have h0 : 0 ≤ w 0 * (ηθ A.theta : ℝ) := mul_nonneg (hw.1 0).le (unitInterval.nonneg _)
      have h1 : 0 ≤ w 1 * (ησ A.sigma : ℝ) := mul_nonneg (hw.1 1).le (unitInterval.nonneg _)
      have h2 : 0 ≤ w 2 * (ηρ A.rho : ℝ) := mul_nonneg (hw.1 2).le (unitInterval.nonneg _)
      linarith,
    by
      have h0 : w 0 * (ηθ A.theta : ℝ) ≤ w 0 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (unitInterval.le_one _) (hw.1 0).le
      have h1 : w 1 * (ησ A.sigma : ℝ) ≤ w 1 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (unitInterval.le_one _) (hw.1 1).le
      have h2 : w 2 * (ηρ A.rho : ℝ) ≤ w 2 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (unitInterval.le_one _) (hw.1 2).le
      linarith [openSimplex_sum_three hw]⟩

@[simp]
lemma coe_responseAdjustedProj (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3)
    (ηθ ησ ηρ : unitInterval → unitInterval) (A : ALAState) :
    (responseAdjustedProj w hw ηθ ησ ηρ A : ℝ) =
      w 0 * (ηθ A.theta : ℝ) + w 1 * (ησ A.sigma : ℝ) + w 2 * (ηρ A.rho : ℝ) := rfl

/-- Taking identity coordinate response functions recovers the affine weighted projection
$\phi_w$. -/
lemma weightedProj_eq_responseAdjustedProj_id (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3)
    (A : ALAState) :
    weightedProj w hw A = responseAdjustedProj w hw id id id A := by
  ext
  simp

/-- **Admissibility of response-adjusted projections**: for every $w \in \Delta_+^2$ and every
triple of coordinate response functions $\eta_\theta, \eta_\sigma, \eta_\rho$, the projection
$\phi_{w,\eta}$ is strictly admissible on $(\mathcal{A}, \preceq_{\mathcal{A}})$. -/
theorem isStrictlyAdmissible_responseAdjustedProj (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3)
    {ηθ ησ ηρ : unitInterval → unitInterval}
    (hθ : IsResponseFun ηθ) (hσ : IsResponseFun ησ) (hρ : IsResponseFun ηρ) :
    IsStrictlyAdmissible (responseAdjustedProj w hw ηθ ησ ηρ) := by
  refine isStrictlyAdmissible_of_strictMono ?_ ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    have hcθ : Continuous (fun A : ALAState ↦ (ηθ A.theta : ℝ)) :=
      continuous_subtype_val.comp (hθ.1.comp TypedALAState.continuous_theta)
    have hcσ : Continuous (fun A : ALAState ↦ (ησ A.sigma : ℝ)) :=
      continuous_subtype_val.comp (hσ.1.comp TypedALAState.continuous_sigma)
    have hcρ : Continuous (fun A : ALAState ↦ (ηρ A.rho : ℝ)) :=
      continuous_subtype_val.comp (hρ.1.comp ALAState.continuous_rho)
    exact ((continuous_const.mul hcθ).add (continuous_const.mul hcσ)).add
      (continuous_const.mul hcρ)
  · constructor
    · ext
      have hbotρ : (⊥ : ALAState).rho = 0 := by
        ext
        simp [ala_bot_eq]
      rw [coe_responseAdjustedProj, hbotρ]
      simp [ala_bot_eq, hθ.2.2.1, hσ.2.2.1, hρ.2.2.1]
    · ext
      have htopρ : (⊤ : ALAState).rho = 1 := by
        ext
        simp [ala_top_eq]
      rw [coe_responseAdjustedProj, htopρ]
      simp [ala_top_eq, hθ.2.2.2, hσ.2.2.2, hρ.2.2.2, openSimplex_sum_three hw]
  · intro A B hAB
    rw [ala_lt_iff_coords] at hAB
    obtain ⟨⟨hleθ, hleσ, hleγ⟩, hstrict⟩ := hAB
    have hleρ : A.rho ≤ B.rho := ALAState.rho_le_rho_iff.mpr hleγ
    change (responseAdjustedProj w hw ηθ ησ ηρ A : ℝ) <
      (responseAdjustedProj w hw ηθ ησ ηρ B : ℝ)
    simp only [coe_responseAdjustedProj]
    have hηθ : (ηθ A.theta : ℝ) ≤ (ηθ B.theta : ℝ) := hθ.2.1.monotone hleθ
    have hησ : (ησ A.sigma : ℝ) ≤ (ησ B.sigma : ℝ) := hσ.2.1.monotone hleσ
    have hηρ : (ηρ A.rho : ℝ) ≤ (ηρ B.rho : ℝ) := hρ.2.1.monotone hleρ
    have hw0 := hw.1 0
    have hw1 := hw.1 1
    have hw2 := hw.1 2
    have h0 : w 0 * (ηθ A.theta : ℝ) ≤ w 0 * (ηθ B.theta : ℝ) :=
      mul_le_mul_of_nonneg_left hηθ hw0.le
    have h1 : w 1 * (ησ A.sigma : ℝ) ≤ w 1 * (ησ B.sigma : ℝ) :=
      mul_le_mul_of_nonneg_left hησ hw1.le
    have h2 : w 2 * (ηρ A.rho : ℝ) ≤ w 2 * (ηρ B.rho : ℝ) :=
      mul_le_mul_of_nonneg_left hηρ hw2.le
    rcases hstrict with hlt | hlt | hlt
    · have hlt' : w 0 * (ηθ A.theta : ℝ) < w 0 * (ηθ B.theta : ℝ) :=
        mul_lt_mul_of_pos_left (hθ.2.1 hlt) hw0
      linarith
    · have hlt' : w 1 * (ησ A.sigma : ℝ) < w 1 * (ησ B.sigma : ℝ) :=
        mul_lt_mul_of_pos_left (hσ.2.1 hlt) hw1
      linarith
    · have hltρ : A.rho < B.rho := ALAState.rho_lt_rho_iff.mpr hlt
      have hlt' : w 2 * (ηρ A.rho : ℝ) < w 2 * (ηρ B.rho : ℝ) :=
        mul_lt_mul_of_pos_left (hρ.2.1 hltρ) hw2
      linarith

/-! ### Balanced Projection and Conservative-Policy Example -/

/-- Equal-weight vector $(1/3, 1/3, 1/3)$ defining the neutral balanced projection. -/
noncomputable def balancedWeights : Fin 3 → ℝ :=
  fun _ ↦ (1 : ℝ) / 3

/-- The equal-weight vector $(1/3, 1/3, 1/3)$ lies in the open simplex $\Delta_+^2$. -/
lemma balancedWeights_mem_openSimplex : balancedWeights ∈ openSimplex 3 := by
  refine ⟨fun _ ↦ by norm_num [balancedWeights], ?_⟩
  norm_num [Fin.sum_univ_three, balancedWeights]

/-- The neutral balanced scalar projection
$\phi_{\mathrm{bal}}(A) = (\theta_A + \sigma_A + 1 - \gamma_A) / 3$. -/
noncomputable def balancedProj (A : ALAState) : unitInterval :=
  weightedProj balancedWeights balancedWeights_mem_openSimplex A

@[simp]
lemma coe_balancedProj (A : ALAState) :
    (balancedProj A : ℝ) = ((A.theta : ℝ) + (A.sigma : ℝ) + (1 - (A.gamma : ℝ))) / 3 := by
  simp only [balancedProj, coe_weightedProj, balancedWeights]
  ring

/-- The balanced scalar projection $\phi_{\mathrm{bal}}$ is strictly admissible. -/
theorem isStrictlyAdmissible_balancedProj : IsStrictlyAdmissible balancedProj :=
  isStrictlyAdmissible_weightedProj balancedWeights balancedWeights_mem_openSimplex

/-- Verification of the balanced and conservative projection comparison for
$A = (0.80, 0.60, 0.70)$ and $B = (0.70, 0.85, 0.30)$: although $\theta_A > \theta_B$,
$\phi_{\mathrm{bal}}(A) = 17/30 < 3/4 = \phi_{\mathrm{bal}}(B)$, and under the conservative
weighting $w = (0.25, 0.25, 0.50)$, $\phi_w(A) = 1/2 < 59/80 = \phi_w(B)$. -/
theorem balanced_and_conservative_projection_example :
    let A : ALAState :=
      ⟨⟨4 / 5, by norm_num, by norm_num⟩,
       ⟨3 / 5, by norm_num, by norm_num⟩,
       ⟨7 / 10, by norm_num, by norm_num⟩⟩
    let B : ALAState :=
      ⟨⟨7 / 10, by norm_num, by norm_num⟩,
       ⟨17 / 20, by norm_num, by norm_num⟩,
       ⟨3 / 10, by norm_num, by norm_num⟩⟩
    let w : Fin 3 → ℝ := fun i ↦
      match i with
      | 0 => 1 / 4
      | 1 => 1 / 4
      | 2 => 1 / 2
    (balancedProj A : ℝ) = 17 / 30 ∧
      (balancedProj B : ℝ) = 3 / 4 ∧
      ∃ hw : w ∈ openSimplex 3,
        (weightedProj w hw A : ℝ) = 1 / 2 ∧
        (weightedProj w hw B : ℝ) = 59 / 80 := by
  intro A B w
  have hw : w ∈ openSimplex 3 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [Fin.sum_univ_three, w]
  refine ⟨?_, ?_, hw, ?_, ?_⟩
  · rw [coe_balancedProj]
    change ((4 / 5 : ℝ) + 3 / 5 + (1 - 7 / 10)) / 3 = 17 / 30
    norm_num
  · rw [coe_balancedProj]
    change ((7 / 10 : ℝ) + 17 / 20 + (1 - 3 / 10)) / 3 = 3 / 4
    norm_num
  · change (1 / 4 : ℝ) * (4 / 5) + (1 / 4) * (3 / 5) + (1 / 2) * (1 - 7 / 10) = 1 / 2
    norm_num
  · change (1 / 4 : ℝ) * (7 / 10) + (1 / 4) * (17 / 20) + (1 / 2) * (1 - 3 / 10) = 59 / 80
    norm_num

/-! ### Pure Valuation Readout -/

/-- The pure valuation diagnostic readout $\phi_\theta(A) = \theta_A$, retaining only the first
coordinate of an ALA state. -/
def pureValuationProj (A : ALAState) : unitInterval :=
  A.theta

@[simp]
lemma pureValuationProj_apply (A : ALAState) : pureValuationProj A = A.theta := rfl

/-- The pure valuation readout $\phi_\theta(A) = \theta_A$ is weakly admissible on
$(\mathcal{A}, \preceq_{\mathcal{A}})$. -/
theorem isWeaklyAdmissible_pureValuationProj : IsWeaklyAdmissible pureValuationProj := by
  refine ⟨TypedALAState.continuous_theta, ⟨rfl, rfl⟩, fun _ _ h ↦ h.1⟩

/-- **Weak but not strict admissibility of pure valuation**: the mapping
$\phi_\theta(A) = \theta_A$ fails strict isotonicity—witnessed by
$A = (0.50, 0.20, 0.80) \prec_{\mathcal{A}} (0.50, 0.90, 0.10) = B$ with
$\phi_\theta(A) = 0.50 = \phi_\theta(B)$—and is therefore not strictly admissible. -/
theorem not_isStrictlyAdmissible_pureValuationProj : ¬ IsStrictlyAdmissible pureValuationProj := by
  intro h
  let A : ALAState :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩,
     ⟨1 / 5, by norm_num, by norm_num⟩,
     ⟨4 / 5, by norm_num, by norm_num⟩⟩
  let B : ALAState :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩,
     ⟨9 / 10, by norm_num, by norm_num⟩,
     ⟨1 / 10, by norm_num, by norm_num⟩⟩
  have hAB : A < B := by
    rw [ala_lt_iff_coords]
    refine ⟨⟨le_rfl, ?_, ?_⟩, Or.inr (Or.inl ?_)⟩
    · change (1 / 5 : ℝ) ≤ 9 / 10; norm_num
    · change (1 / 10 : ℝ) ≤ 4 / 5; norm_num
    · change (1 / 5 : ℝ) < 9 / 10; norm_num
  have hlt : pureValuationProj A < pureValuationProj B := h.2 hAB
  exact lt_irrefl _ hlt

/-- The class of strictly admissible projections is a strict subset of the class of weakly
admissible projections: $\Phi_{\mathrm{adm}} \subsetneq \Phi_{\mathrm{wadm}}$. -/
theorem strictlyAdmissibleSet_ssubset_weaklyAdmissibleSet :
    strictlyAdmissibleSet ⊂ weaklyAdmissibleSet := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨strictlyAdmissibleSet_subset_weaklyAdmissibleSet, ?_⟩
  intro heq
  have hmem : pureValuationProj ∈ strictlyAdmissibleSet := by
    rw [heq]
    exact isWeaklyAdmissible_pureValuationProj
  exact not_isStrictlyAdmissible_pureValuationProj hmem

/-! ### Order-Unanimity of Strictly Admissible Projections -/

/-- **Order-unanimity (weak form)**: whenever $A \preceq_{\mathcal{A}} B$, every strictly
admissible scalar projection $\phi \in \Phi_{\mathrm{adm}}$ satisfies $\phi(A) \le \phi(B)$. -/
theorem order_unanimity_le {A B : ALAState} (h : A ≤ B)
    {φ : ALAState → unitInterval} (hφ : IsStrictlyAdmissible φ) :
    φ A ≤ φ B := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (hφ.2 hlt).le

/-- **Order-unanimity (strict form)**: whenever $A \prec_{\mathcal{A}} B$, every strictly
admissible scalar projection $\phi \in \Phi_{\mathrm{adm}}$ satisfies $\phi(A) < \phi(B)$. -/
theorem order_unanimity_lt {A B : ALAState} (h : A < B)
    {φ : ALAState → unitInterval} (hφ : IsStrictlyAdmissible φ) :
    φ A < φ B :=
  hφ.2 h

/-- No strictly admissible scalar projection can reverse or collapse a strict cognitive dominance
relation $A \prec_{\mathcal{A}} B$. -/
theorem order_unanimity_no_reversal {A B : ALAState} (h : A < B)
    {φ : ALAState → unitInterval} (hφ : IsStrictlyAdmissible φ) :
    ¬ (φ B ≤ φ A) :=
  not_le_of_gt (order_unanimity_lt h hφ)

/-! ### Polarity Incompatibility of Confidence and Epistemic Restraint -/

/-- **Polarity incompatibility (weak order form)**: for fixed valuation $\theta$ and contextual
alignment $\sigma$, increasing epistemic restraint $\gamma_1 \le \gamma_2$ lowers the ALA state
in the cognitive order: $(\theta, \sigma, \gamma_2) \preceq_{\mathcal{A}}
(\theta, \sigma, \gamma_1)$. -/
theorem restraint_polarity_order_le {θ σ γ₁ γ₂ : unitInterval} (h : γ₁ ≤ γ₂) :
    (⟨θ, σ, γ₂⟩ : ALAState) ≤ ⟨θ, σ, γ₁⟩ :=
  ⟨le_rfl, le_rfl, h⟩

/-- **Polarity incompatibility (strict order form)**: for fixed valuation $\theta$ and contextual
alignment $\sigma$, strictly increasing epistemic restraint $\gamma_1 < \gamma_2$ strictly lowers
the ALA state in the cognitive order: $(\theta, \sigma, \gamma_2) \prec_{\mathcal{A}}
(\theta, \sigma, \gamma_1)$. -/
theorem restraint_polarity_order {θ σ γ₁ γ₂ : unitInterval} (h : γ₁ < γ₂) :
    (⟨θ, σ, γ₂⟩ : ALAState) < ⟨θ, σ, γ₁⟩ := by
  rw [ala_lt_iff_coords]
  exact ⟨⟨le_rfl, le_rfl, h.le⟩, Or.inr (Or.inr h)⟩

/-- **Polarity incompatibility at the scalar interface**: for every strictly admissible scalar
projection $\phi$, strictly increasing epistemic restraint $\gamma_1 < \gamma_2$ at fixed
$(\theta, \sigma)$ strictly decreases the projected scalar output:
$\phi(\theta, \sigma, \gamma_2) < \phi(\theta, \sigma, \gamma_1)$. -/
theorem restraint_polarity_proj {φ : ALAState → unitInterval} (hφ : IsStrictlyAdmissible φ)
    {θ σ γ₁ γ₂ : unitInterval} (h : γ₁ < γ₂) :
    φ ⟨θ, σ, γ₂⟩ < φ ⟨θ, σ, γ₁⟩ :=
  order_unanimity_lt (restraint_polarity_order h) hφ

/-- Exact partial derivative witness for the positive weighted order-aligned projection with
respect to epistemic restraint:
$\frac{\partial}{\partial \gamma}\bigl(w_0 \theta + w_1 \sigma + w_2 (1 - \gamma)\bigr) = -w_2$.
-/
theorem hasDerivAt_weightedProj_gamma (w : Fin 3 → ℝ) (θ σ γ : ℝ) :
    HasDerivAt (fun g : ℝ ↦ w 0 * θ + w 1 * σ + w 2 * (1 - g)) (-w 2) γ := by
  have h1 : HasDerivAt (fun g : ℝ ↦ 1 - g) (-1) γ := (hasDerivAt_id γ).const_sub 1
  have h2 : HasDerivAt (fun g : ℝ ↦ w 2 * (1 - g)) (-w 2) γ := by
    simpa [mul_neg_one] using h1.const_mul (w 2)
  exact h2.const_add (w 0 * θ + w 1 * σ)

/-- **Differential restraint polarity signature**: for every weight vector $w \in \Delta_+^2$ and
fixed $(\theta, \sigma)$, the partial derivative of $\phi_w$ with respect to epistemic restraint
$\gamma$ equals $-w_\rho$ and is strictly negative. -/
theorem deriv_weightedProj_gamma (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3) (θ σ γ : ℝ) :
    deriv (fun g : ℝ ↦ w 0 * θ + w 1 * σ + w 2 * (1 - g)) γ = -w 2 ∧ -w 2 < 0 :=
  ⟨(hasDerivAt_weightedProj_gamma w θ σ γ).deriv, neg_lt_zero.mpr (hw.1 2)⟩

end Papers.arxiv_2608_15093
