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
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Structural Necessity of the ALA Triad

This module formalizes Section 7 of Edalatpanah's *The Awareness Logic of Ambiguity (ALA)*
(`arXiv:2608.15093v1`), establishing the conditional structural necessity of the three-coordinate
ALA state representation $(\theta, \sigma, \gamma) \in [0, 1]^3$:

- the three primitive interpretive roles (valuation $\Theta$, contextual alignment $\Sigma$, and
  epistemic restraint $\Gamma$), coordinate extraction, and single-role updates;
- independent role variability on $\mathcal{A} = [0, 1]^3$ and non-injectivity of coordinate
  deletion;
- conditional semantic minimality of the triad among role-transparent coordinate representations
  via the pigeonhole principle;
- impossibility of a monotone scalar role-transparent representation (for any combination of
  nondecreasing or nonincreasing reconstruction maps);
- reversed polarity necessity for epistemic restraint in any permissiveness-oriented order;
- non-necessity of a fourth primitive coordinate for derivable quantities and non-derivability
  of genuinely independent fourth coordinates.

## Main declarations

- `InterpretiveRole`, `InterpretiveRole.equivFin3`, `card_interpretiveRole`: the three primitive
  interpretive roles and their cardinality $3$.
- `ALAState.roleVal`, `ALAState.updateRole`, `ALAState.ext_roleVal`: role extraction and
  single-role coordinate updates on `ALAState`.
- `HasIndependentRoleVariability`, `coordinatewise_independent_variability_at`,
  `hasIndependentRoleVariability_univ`: coordinatewise independent variability of the three roles.
- `IsRoleTransparentCoordRep`, `conditional_semantic_minimality`,
  `ala_triad_isRoleTransparentCoordRep`, `isLeast_roleTransparent_dim`: conditional semantic
  minimality of three role-specific coordinates.
- `no_monotone_scalar_theta_sigma`, `no_monotone_scalar_role_transparent`,
  `no_monotone_scalar_distinct_roles`: obstruction to monotone scalar role-transparent
  representations.
- `polarity_necessity_ala`, `polarity_necessity_general`, `not_positive_restraint_order`,
  `polarity_aligned_rho`: reversed polarity necessity for epistemic restraint.
- `derivableFourthCoordEquiv`, `derivable_fourth_coord_equiv`,
  `derivable_fourth_coord_no_independent_variation`, `independent_fourth_coord_not_derivable`,
  `exists_deriving_fourth_coord_iff`, `fourth_unitInterval_coord_not_derivable`: boundary of the
  triad with respect to a fourth coordinate.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`),
`\label{sec:structural-necessity}`:

- Definition (Interpretive role): `InterpretiveRole`, `InterpretiveRole.equivFin3`,
  `card_interpretiveRole`, `ALAState.roleVal`, `ALAState.updateRole`, `ALAState.ext_roleVal`.
- Definition (Independent role variability) and Proposition
  `\label{prop:coordinatewise-independent-variability}`: `HasIndependentRoleVariability`,
  `coordinatewise_independent_variability_at`, `hasIndependentRoleVariability_univ`,
  `coordinate_deletion_not_injective`.
- Proposition `\label{thm:semantic-minimality}`: `IsRoleTransparentCoordRep`,
  `conditional_semantic_minimality`, `ala_triad_isRoleTransparentCoordRep`,
  `isLeast_roleTransparent_dim`.
- Proposition `\label{prop:no-monotone-scalar-role-transparent}`:
  `no_monotone_scalar_theta_sigma`, `no_monotone_scalar_role_transparent`,
  `no_monotone_scalar_distinct_roles`.
- Proposition `\label{thm:polarity-necessity}`: `polarity_necessity_ala`,
  `polarity_necessity_general`, `not_positive_restraint_order`, `polarity_aligned_rho`.
- Proposition `\label{prop:no-fourth-coordinate}`: `derivableFourthCoordEquiv`,
  `derivable_fourth_coord_equiv`, `derivable_fourth_coord_no_independent_variation`,
  `independent_fourth_coord_not_derivable`, `exists_deriving_fourth_coord_iff`,
  `fourth_unitInterval_coord_not_derivable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Interpretive Roles and Single-Role Updates -/

/-- The three primitive interpretive roles of an ALA state: valuation $\Theta$, contextual
alignment $\Sigma$, and epistemic restraint $\Gamma$. -/
inductive InterpretiveRole : Type
  /-- The interpretive valuation role $\Theta$, scored by $\theta_A$. -/
  | valuation
  /-- The contextual alignment role $\Sigma$, scored by $\sigma_A$. -/
  | contextualAlignment
  /-- The epistemic restraint role $\Gamma$, scored by $\gamma_A$. -/
  | epistemicRestraint
  deriving DecidableEq

namespace InterpretiveRole

/-- Explicit equivalence between the three primitive interpretive roles and `Fin 3`. -/
def equivFin3 : InterpretiveRole ≃ Fin 3 where
  toFun
    | .valuation => 0
    | .contextualAlignment => 1
    | .epistemicRestraint => 2
  invFun
    | ⟨0, _⟩ => .valuation
    | ⟨1, _⟩ => .contextualAlignment
    | ⟨2, _⟩ => .epistemicRestraint
  left_inv r := by cases r <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- `Fintype` instance on `InterpretiveRole` transferred from `Fin 3` along `equivFin3`. -/
instance instFintype : Fintype InterpretiveRole :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

end InterpretiveRole

/-- The type of primitive interpretive roles has cardinality $3$. -/
lemma card_interpretiveRole : Fintype.card InterpretiveRole = 3 := by
  rw [Fintype.card_congr InterpretiveRole.equivFin3, Fintype.card_fin]

namespace ALAState

/-- Extraction of the normalized score in $[0, 1]$ assigned to a given primitive interpretive
role of an ALA state. -/
def roleVal (A : ALAState) : InterpretiveRole → unitInterval
  | .valuation => A.theta
  | .contextualAlignment => A.sigma
  | .epistemicRestraint => A.gamma

/-- The valuation role value of `A` is `A.theta`. -/
@[simp]
lemma roleVal_valuation (A : ALAState) : A.roleVal .valuation = A.theta := rfl

/-- The contextual alignment role value of `A` is `A.sigma`. -/
@[simp]
lemma roleVal_contextualAlignment (A : ALAState) : A.roleVal .contextualAlignment = A.sigma := rfl

/-- The epistemic restraint role value of `A` is `A.gamma`. -/
@[simp]
lemma roleVal_epistemicRestraint (A : ALAState) : A.roleVal .epistemicRestraint = A.gamma := rfl

/-- Two ALA states coincide if and only if they agree on all three primitive interpretive roles. -/
lemma ext_roleVal {A B : ALAState} (h : ∀ r : InterpretiveRole, A.roleVal r = B.roleVal r) :
    A = B :=
  TypedALAState.ext (h .valuation) (h .contextualAlignment) (h .epistemicRestraint)

/-- Replaces the coordinate of `A` corresponding to role `r` with `v`, leaving the other two
interpretive roles unchanged. -/
def updateRole (A : ALAState) (r : InterpretiveRole) (v : unitInterval) : ALAState :=
  match r with
  | .valuation => ⟨v, A.sigma, A.gamma⟩
  | .contextualAlignment => ⟨A.theta, v, A.gamma⟩
  | .epistemicRestraint => ⟨A.theta, A.sigma, v⟩

/-- Updating role `r` to `v` sets the `r`-role value to `v`. -/
@[simp]
lemma roleVal_updateRole_self (A : ALAState) (r : InterpretiveRole) (v : unitInterval) :
    (A.updateRole r v).roleVal r = v := by
  cases r <;> rfl

/-- Updating role `r` preserves the value of every distinct interpretive role `r' ≠ r`. -/
@[simp]
lemma roleVal_updateRole_of_ne (A : ALAState) {r r' : InterpretiveRole} (hne : r' ≠ r)
    (v : unitInterval) :
    (A.updateRole r v).roleVal r' = A.roleVal r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

/-- Updating role `r` to its existing value leaves the ALA state unchanged. -/
@[simp]
lemma updateRole_roleVal_self (A : ALAState) (r : InterpretiveRole) :
    A.updateRole r (A.roleVal r) = A := by
  cases r <;> rfl

end ALAState

/-! ### Independent Role Variability -/

/-- A subset `S ⊆ 𝒜` satisfies independent role variability when, for each primitive interpretive
role `r`, there exist two states in `S` that differ in role `r` while agreeing on both remaining
roles. -/
def HasIndependentRoleVariability (S : Set ALAState) : Prop :=
  ∀ r : InterpretiveRole,
    ∃ A₁ ∈ S, ∃ A₂ ∈ S,
      A₁.roleVal r ≠ A₂.roleVal r ∧ ∀ r', r' ≠ r → A₁.roleVal r' = A₂.roleVal r'

/-- Varying a single role `r` of an arbitrary base state `A` between any two distinct values
`v₁ ≠ v₂` produces two ALA states that differ strictly in role `r` and coincide on the other two
roles. -/
theorem coordinatewise_independent_variability_at (A : ALAState) (r : InterpretiveRole)
    (v₁ v₂ : unitInterval) (hne : v₁ ≠ v₂) :
    (A.updateRole r v₁).roleVal r ≠ (A.updateRole r v₂).roleVal r ∧
      ∀ r', r' ≠ r → (A.updateRole r v₁).roleVal r' = (A.updateRole r v₂).roleVal r' := by
  refine ⟨by simp [hne], fun r' hr' ↦ ?_⟩
  simp [hr']

/-- **Coordinatewise independent variability**: the full normalized ALA state space
$\mathcal{A} = [0, 1]^3$ satisfies independent role variability, witnessed by interior values
in $(0, 1)$. -/
theorem hasIndependentRoleVariability_univ : HasIndependentRoleVariability Set.univ := by
  intro r
  let base : ALAState :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩,
     ⟨1 / 2, by norm_num, by norm_num⟩,
     ⟨1 / 2, by norm_num, by norm_num⟩⟩
  let v₁ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let v₂ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have hne : v₁ ≠ v₂ := by
    intro h
    have hv : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val h
    norm_num at hv
  exact ⟨base.updateRole r v₁, trivial, base.updateRole r v₂, trivial,
    coordinatewise_independent_variability_at base r v₁ v₂ hne⟩

/-- Deleting any single role coordinate produces a non-injective projection on `ALAState`:
distinct ALA states differing only in the deleted role are identified. -/
theorem coordinate_deletion_not_injective (r : InterpretiveRole) :
    ¬ Function.Injective
        (fun (A : ALAState) (r' : {x : InterpretiveRole // x ≠ r}) ↦ A.roleVal r'.1) := by
  intro hinj
  obtain ⟨A₁, _, A₂, _, hdiff, hsame⟩ := hasIndependentRoleVariability_univ r
  have hEq : A₁ = A₂ := hinj (funext fun r' ↦ hsame r'.1 r'.2)
  exact hdiff (congrArg (fun A ↦ A.roleVal r) hEq)

/-! ### Conditional Semantic Minimality of the ALA Triad -/

/-- A `k`-coordinate representation `rep : ALAState → Fin k → α` is role-transparent with
role-specific coordinates when each primitive interpretive role `r` is assigned a coordinate
`j : Fin k` and a readout `read : α → unitInterval` such that:
1. `read (rep A j) = A.roleVal r` for every `A` (role recoverability), and
2. changing coordinate `j` changes the role read from `j` (role specificity). -/
def IsRoleTransparentCoordRep {k : ℕ} {α : Type*} (rep : ALAState → Fin k → α) : Prop :=
  ∀ r : InterpretiveRole,
    ∃ (j : Fin k) (read : α → unitInterval),
      (∀ A : ALAState, read (rep A j) = A.roleVal r) ∧
      (∀ A₁ A₂ : ALAState, rep A₁ j ≠ rep A₂ j → read (rep A₁ j) ≠ read (rep A₂ j))

/-- **Conditional semantic minimality**: any role-transparent representation of `ALAState` with
role-specific coordinates requires at least $3$ coordinates. -/
theorem conditional_semantic_minimality {k : ℕ} {α : Type*}
    {rep : ALAState → Fin k → α} (hrep : IsRoleTransparentCoordRep rep) :
    3 ≤ k := by
  classical
  by_contra hk
  have hlt : Fintype.card (Fin k) < Fintype.card InterpretiveRole := by
    rw [Fintype.card_fin, card_interpretiveRole]
    omega
  choose j read hrec hspec using hrep
  obtain ⟨r₁, r₂, hne, hj⟩ := Fintype.exists_ne_map_eq_of_card_lt j hlt
  obtain ⟨A₁, _, A₂, _, hdiff, hsame⟩ := hasIndependentRoleVariability_univ r₁
  have hr₂ : A₁.roleVal r₂ = A₂.roleVal r₂ := hsame r₂ hne.symm
  by_cases hcoord : rep A₁ (j r₁) = rep A₂ (j r₁)
  · apply hdiff
    rw [← hrec r₁ A₁, ← hrec r₁ A₂, hcoord]
  · have hcoord₂ : rep A₁ (j r₂) ≠ rep A₂ (j r₂) := by
      rw [← hj]
      exact hcoord
    have hread₂ : read r₂ (rep A₁ (j r₂)) ≠ read r₂ (rep A₂ (j r₂)) :=
      hspec r₂ A₁ A₂ hcoord₂
    rw [hrec r₂ A₁, hrec r₂ A₂] at hread₂
    exact hread₂ hr₂

/-- The canonical three-coordinate ALA state representation is role-transparent with
role-specific coordinates, witnessing exact attainment of the lower bound $k = 3$. -/
theorem ala_triad_isRoleTransparentCoordRep :
    IsRoleTransparentCoordRep
      (fun (A : ALAState) (j : Fin 3) ↦ A.roleVal (InterpretiveRole.equivFin3.symm j)) := by
  intro r
  refine ⟨InterpretiveRole.equivFin3 r, id, ?_, ?_⟩
  · intro A
    simp
  · intro A₁ A₂ hne
    exact hne

/-- The minimal coordinate count admitting a role-transparent, role-specific representation of
`ALAState` over $[0, 1]$ is exactly $3$. -/
theorem isLeast_roleTransparent_dim :
    IsLeast
      {k : ℕ | ∃ rep : ALAState → Fin k → unitInterval, IsRoleTransparentCoordRep rep} 3 :=
  ⟨⟨fun A j ↦ A.roleVal (InterpretiveRole.equivFin3.symm j), ala_triad_isRoleTransparentCoordRep⟩,
    fun _ ⟨_, hrep⟩ ↦ conditional_semantic_minimality hrep⟩

/-! ### Impossibility of Monotone Scalar Role-Transparent Representation -/

/-- Three-state obstruction to monotone scalar recovery of two coordinates `f₁, f₂`: if `f₁`
strictly increases from `P` to both `Q` and `R`, while `f₂` strictly decreases from `P` to `R`
and strictly increases from `P` to `Q`, then no scalar map admits monotone (nondecreasing or
nonincreasing) reconstructions of both `f₁` and `f₂`. -/
private lemma no_monotone_scalar_of_three_states {s : ALAState → unitInterval}
    {f₁ f₂ : ALAState → unitInterval} {F₁ F₂ : unitInterval → unitInterval}
    (h₁ : Monotone F₁ ∨ Antitone F₁) (h₂ : Monotone F₂ ∨ Antitone F₂)
    (hrec : ∀ A : ALAState, f₁ A = F₁ (s A) ∧ f₂ A = F₂ (s A))
    {P Q R : ALAState} (hPQ₁ : f₁ P < f₁ Q) (hPR₁ : f₁ P < f₁ R)
    (hRP₂ : f₂ R < f₂ P) (hPQ₂ : f₂ P < f₂ Q) : False := by
  suffices hmono :
      ∀ (s' : ALAState → unitInterval) (G₁ G₂ : unitInterval → unitInterval),
        Monotone G₁ → (Monotone G₂ ∨ Antitone G₂) →
        (∀ A : ALAState, f₁ A = G₁ (s' A) ∧ f₂ A = G₂ (s' A)) → False by
    rcases h₁ with h₁m | h₁a
    · exact hmono s F₁ F₂ h₁m h₂ hrec
    · refine hmono (fun A ↦ unitInterval.symm (s A))
        (fun x ↦ F₁ (unitInterval.symm x))
        (fun x ↦ F₂ (unitInterval.symm x))
        (fun _ _ hab ↦ h₁a (unitInterval.symm_le_symm.mpr hab)) ?_
        (fun A ↦ by
          simp only [unitInterval.symm_symm]
          exact hrec A)
      rcases h₂ with h₂m | h₂a
      · exact Or.inr (fun _ _ hab ↦ h₂m (unitInterval.symm_le_symm.mpr hab))
      · exact Or.inl (fun _ _ hab ↦ h₂a (unitInterval.symm_le_symm.mpr hab))
  intro s' G₁ G₂ hG₁ hG₂ hrec'
  have hsPQ : s' P < s' Q := by
    apply lt_of_not_ge
    intro hle
    have hle₁ : f₁ Q ≤ f₁ P := by
      rw [(hrec' Q).1, (hrec' P).1]
      exact hG₁ hle
    exact not_le_of_gt hPQ₁ hle₁
  have hsPR : s' P < s' R := by
    apply lt_of_not_ge
    intro hle
    have hle₁ : f₁ R ≤ f₁ P := by
      rw [(hrec' R).1, (hrec' P).1]
      exact hG₁ hle
    exact not_le_of_gt hPR₁ hle₁
  rcases hG₂ with hG₂m | hG₂a
  · have hle₂ : f₂ P ≤ f₂ R := by
      rw [(hrec' P).2, (hrec' R).2]
      exact hG₂m hsPR.le
    exact not_le_of_gt hRP₂ hle₂
  · have hle₂ : f₂ Q ≤ f₂ P := by
      rw [(hrec' Q).2, (hrec' P).2]
      exact hG₂a hsPQ.le
    exact not_le_of_gt hPQ₂ hle₂

/-- No scalar readout `s : ALAState → [0, 1]` admits monotone (nondecreasing or nonincreasing)
reconstruction maps recovering both valuation $\theta$ and contextual alignment $\sigma$ on the
full state space $\mathcal{A}$. -/
theorem no_monotone_scalar_theta_sigma :
    ¬ ∃ (s : ALAState → unitInterval) (Fθ Fσ : unitInterval → unitInterval),
      (Monotone Fθ ∨ Antitone Fθ) ∧
      (Monotone Fσ ∨ Antitone Fσ) ∧
      (∀ A : ALAState, A.theta = Fθ (s A) ∧ A.sigma = Fσ (s A)) := by
  rintro ⟨s, Fθ, Fσ, hθ, hσ, hrec⟩
  let P : ALAState :=
    ⟨⟨1 / 5, by norm_num, by norm_num⟩,
     ⟨1 / 2, by norm_num, by norm_num⟩,
     ⟨1 / 2, by norm_num, by norm_num⟩⟩
  let Q : ALAState :=
    ⟨⟨4 / 5, by norm_num, by norm_num⟩,
     ⟨4 / 5, by norm_num, by norm_num⟩,
     ⟨1 / 2, by norm_num, by norm_num⟩⟩
  let R : ALAState :=
    ⟨⟨4 / 5, by norm_num, by norm_num⟩,
     ⟨1 / 5, by norm_num, by norm_num⟩,
     ⟨1 / 2, by norm_num, by norm_num⟩⟩
  exact no_monotone_scalar_of_three_states hθ hσ hrec (P := P) (Q := Q) (R := R)
    (by change (1 / 5 : ℝ) < 4 / 5; norm_num)
    (by change (1 / 5 : ℝ) < 4 / 5; norm_num)
    (by change (1 / 5 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 4 / 5; norm_num)

/-- **No monotone scalar role-transparent representation**: there is no scalar encoding
$s : \mathcal{A} \to [0, 1]$ together with monotone (each independently nondecreasing or
nonincreasing) reconstruction maps $F_\theta, F_\sigma, F_\rho : [0, 1] \to [0, 1]$ recovering
$\theta_A$, $\sigma_A$, and $\rho_A = 1 - \gamma_A$ for all $A \in \mathcal{A}$. -/
theorem no_monotone_scalar_role_transparent :
    ¬ ∃ (s : ALAState → unitInterval) (Fθ Fσ Fρ : unitInterval → unitInterval),
      (Monotone Fθ ∨ Antitone Fθ) ∧
      (Monotone Fσ ∨ Antitone Fσ) ∧
      (Monotone Fρ ∨ Antitone Fρ) ∧
      (∀ A : ALAState, A.theta = Fθ (s A) ∧ A.sigma = Fσ (s A) ∧ A.rho = Fρ (s A)) := by
  rintro ⟨s, Fθ, Fσ, _, hθ, hσ, _, hrec⟩
  exact no_monotone_scalar_theta_sigma ⟨s, Fθ, Fσ, hθ, hσ, fun A ↦ ⟨(hrec A).1, (hrec A).2.1⟩⟩

/-- Generalization of the monotone-scalar obstruction to any pair of distinct primitive
interpretive roles: no scalar map admits monotone reconstruction of two distinct roles. -/
theorem no_monotone_scalar_distinct_roles (r₁ r₂ : InterpretiveRole) (hne : r₁ ≠ r₂) :
    ¬ ∃ (s : ALAState → unitInterval) (F₁ F₂ : unitInterval → unitInterval),
      (Monotone F₁ ∨ Antitone F₁) ∧
      (Monotone F₂ ∨ Antitone F₂) ∧
      (∀ A : ALAState, A.roleVal r₁ = F₁ (s A) ∧ A.roleVal r₂ = F₂ (s A)) := by
  rintro ⟨s, F₁, F₂, h₁, h₂, hrec⟩
  let vLow : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let vMid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let vHigh : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
  let base : ALAState := ⟨vMid, vMid, vMid⟩
  let P : ALAState := (base.updateRole r₁ vLow).updateRole r₂ vMid
  let Q : ALAState := (base.updateRole r₁ vHigh).updateRole r₂ vHigh
  let R : ALAState := (base.updateRole r₁ vHigh).updateRole r₂ vLow
  exact no_monotone_scalar_of_three_states h₁ h₂ hrec (P := P) (Q := Q) (R := R)
    (by simp only [P, Q, ALAState.roleVal_updateRole_of_ne _ hne, ALAState.roleVal_updateRole_self]
        change (1 / 5 : ℝ) < 4 / 5; norm_num)
    (by simp only [P, R, ALAState.roleVal_updateRole_of_ne _ hne, ALAState.roleVal_updateRole_self]
        change (1 / 5 : ℝ) < 4 / 5; norm_num)
    (by simp only [P, R, ALAState.roleVal_updateRole_self]
        change (1 / 5 : ℝ) < 1 / 2; norm_num)
    (by simp only [P, Q, ALAState.roleVal_updateRole_self]
        change (1 / 2 : ℝ) < 4 / 5; norm_num)

/-! ### Polarity Necessity for Epistemic Restraint -/

/-- **Polarity necessity (general permissiveness order)**: any binary relation `le'` on `ALAState`
that places larger epistemic restraint lower (`hanti`) and forbids placing strictly smaller
restraint below larger restraint (`hstrict`) must compare states differing only in restraint with
reversed polarity. -/
theorem polarity_necessity_general (le' : ALAState → ALAState → Prop)
    (hanti : ∀ θ σ γ₁ γ₂ : unitInterval, γ₂ ≤ γ₁ → le' ⟨θ, σ, γ₁⟩ ⟨θ, σ, γ₂⟩)
    (hstrict : ∀ θ σ γ₁ γ₂ : unitInterval, γ₂ < γ₁ → ¬ le' ⟨θ, σ, γ₂⟩ ⟨θ, σ, γ₁⟩)
    (θ σ γ₁ γ₂ : unitInterval) :
    le' ⟨θ, σ, γ₁⟩ ⟨θ, σ, γ₂⟩ ↔ γ₂ ≤ γ₁ := by
  constructor
  · intro hle
    by_contra h
    exact hstrict θ σ γ₂ γ₁ (lt_of_not_ge h) hle
  · exact hanti θ σ γ₁ γ₂

/-- **Polarity necessity in the ALA cognitive order**: for states agreeing in valuation and
contextual alignment, $(\theta, \sigma, \gamma_1) \preceq_{\mathcal{A}} (\theta, \sigma, \gamma_2)$
holds if and only if $\gamma_2 \le \gamma_1$. -/
theorem polarity_necessity_ala (θ σ γ₁ γ₂ : unitInterval) :
    (⟨θ, σ, γ₁⟩ : ALAState) ≤ ⟨θ, σ, γ₂⟩ ↔ γ₂ ≤ γ₁ :=
  polarity_necessity_general (· ≤ ·)
    (fun _ _ _ _ h ↦ ⟨le_rfl, le_rfl, h⟩)
    (fun _ _ _ _ hlt hle ↦ not_le_of_gt hlt hle.2.2)
    θ σ γ₁ γ₂

/-- No relation satisfying the strict restraint-polarity condition (`hstrict`) can be positively
monotone in epistemic restraint. -/
theorem not_positive_restraint_order (le' : ALAState → ALAState → Prop)
    (hstrict : ∀ θ σ γ₁ γ₂ : unitInterval, γ₂ < γ₁ → ¬ le' ⟨θ, σ, γ₂⟩ ⟨θ, σ, γ₁⟩) :
    ¬ ∀ θ σ γ₁ γ₂ : unitInterval, γ₁ ≤ γ₂ → le' ⟨θ, σ, γ₁⟩ ⟨θ, σ, γ₂⟩ := by
  intro hpos
  exact hstrict 0 0 1 0 zero_lt_one (hpos 0 0 0 1 zero_le_one)

/-- Re-expressing epistemic restraint via the order-aligned permissiveness coordinate
$\rho = 1 - \gamma$ turns the reversed restraint comparison into a positively oriented one. -/
theorem polarity_aligned_rho (θ σ γ₁ γ₂ : unitInterval) :
    (⟨θ, σ, γ₁⟩ : ALAState) ≤ ⟨θ, σ, γ₂⟩ ↔
      ALAState.rho ⟨θ, σ, γ₁⟩ ≤ ALAState.rho ⟨θ, σ, γ₂⟩ := by
  rw [polarity_necessity_ala, ALAState.rho_le_rho_iff]

/-! ### Boundaries of the Triad: No Fourth Coordinate Without a Fourth Primitive Role -/

/-- Canonical bijection between `ALAState` and the graph `{(A, q A) | A ∈ ALAState}` of any
derivable fourth quantity `q : ALAState → β`. -/
def derivableFourthCoordEquiv {β : Type*} (q : ALAState → β) :
    ALAState ≃ {p : ALAState × β // p.2 = q p.1} where
  toFun A := ⟨(A, q A), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨A, y⟩, hy⟩
    exact Subtype.ext (Prod.ext rfl hy.symm)

/-- Applying `derivableFourthCoordEquiv q` sends `A` to `⟨(A, q A), rfl⟩`. -/
@[simp]
lemma derivableFourthCoordEquiv_apply {β : Type*} (q : ALAState → β) (A : ALAState) :
    derivableFourthCoordEquiv q A = ⟨(A, q A), rfl⟩ := rfl

/-- Applying the inverse of `derivableFourthCoordEquiv q` projects onto the underlying
`ALAState`. -/
@[simp]
lemma derivableFourthCoordEquiv_symm_apply {β : Type*} (q : ALAState → β)
    (p : {p : ALAState × β // p.2 = q p.1}) :
    (derivableFourthCoordEquiv q).symm p = p.1.1 := rfl

/-- A fourth quantity derivable as a function `q : ALAState → β` adds no state-space degrees of
freedom: the graph of `q` is in bijection with `ALAState`. -/
theorem derivable_fourth_coord_equiv {β : Type*} (q : ALAState → β) :
    Nonempty (ALAState ≃ {p : ALAState × β // p.2 = q p.1}) :=
  ⟨derivableFourthCoordEquiv q⟩

/-- No two points on the graph `{(A, q A) | A ∈ ALAState}` of a derivable fourth quantity can
agree on the triadic ALA state while differing in the fourth coordinate. -/
theorem derivable_fourth_coord_no_independent_variation {β : Type*} (q : ALAState → β) :
    ¬ ∃ p₁ ∈ Set.range (fun A : ALAState ↦ (A, q A)),
      ∃ p₂ ∈ Set.range (fun A : ALAState ↦ (A, q A)),
        p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 := by
  rintro ⟨_, ⟨A₁, rfl⟩, _, ⟨A₂, rfl⟩, hA, hne⟩
  exact hne (congrArg q hA)

/-- Conversely, if an extended state set `S ⊆ ALAState × β` admits independent variation of the
fourth coordinate at some fixed ALA state, then no function `q : ALAState → β` can derive that
fourth coordinate across `S`. -/
theorem independent_fourth_coord_not_derivable {β : Type*} {S : Set (ALAState × β)}
    (hind : ∃ A : ALAState, ∃ y₁ y₂ : β, (A, y₁) ∈ S ∧ (A, y₂) ∈ S ∧ y₁ ≠ y₂) :
    ¬ ∃ q : ALAState → β, ∀ p ∈ S, p.2 = q p.1 := by
  rintro ⟨q, hq⟩
  rcases hind with ⟨A, y₁, y₂, h₁, h₂, hne⟩
  have hy₁ : y₁ = q A := hq (A, y₁) h₁
  have hy₂ : y₂ = q A := hq (A, y₂) h₂
  exact hne (hy₁.trans hy₂.symm)

/-- Exact characterization of derivability for a fourth coordinate with nonempty codomain `β`:
an extended state set `S ⊆ ALAState × β` is contained in the graph of a function `q : ALAState → β`
if and only if no ALA state admits two distinct fourth-coordinate values in `S`. -/
theorem exists_deriving_fourth_coord_iff {β : Type*} [Nonempty β] (S : Set (ALAState × β)) :
    (∃ q : ALAState → β, ∀ p ∈ S, p.2 = q p.1) ↔
      ¬ ∃ A : ALAState, ∃ y₁ y₂ : β, (A, y₁) ∈ S ∧ (A, y₂) ∈ S ∧ y₁ ≠ y₂ := by
  constructor
  · exact fun hq hind ↦ independent_fourth_coord_not_derivable hind hq
  · intro hno
    classical
    refine ⟨fun A ↦ if h : ∃ y : β, (A, y) ∈ S then h.choose else Classical.arbitrary β, ?_⟩
    rintro ⟨A, y⟩ hp
    dsimp only
    split_ifs with h
    · by_contra hne
      exact hno ⟨A, y, h.choose, hp, h.choose_spec, hne⟩
    · exact absurd ⟨y, hp⟩ h

/-- Non-vacuity witness for an independent fourth coordinate: on the full four-cube
`ALAState × [0, 1]`, the fourth coordinate is not derivable from the ALA triad. -/
theorem fourth_unitInterval_coord_not_derivable :
    ¬ ∃ q : ALAState → unitInterval, ∀ p ∈ (Set.univ : Set (ALAState × unitInterval)),
      p.2 = q p.1 :=
  independent_fourth_coord_not_derivable
    ⟨⊥, 0, 1, trivial, trivial, ne_of_lt zero_lt_one⟩

end Papers.arxiv_2608_15093
