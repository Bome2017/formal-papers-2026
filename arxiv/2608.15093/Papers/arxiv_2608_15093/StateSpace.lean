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

public import Mathlib.Topology.UnitInterval
public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# ALA State Space and Operational Semantics

This module formalizes Section 3 of Edalatpanah's *The Awareness Logic of Ambiguity (ALA)*
(`arXiv:2608.15093v1`), defining the carrier-independent typed-product state space
$\mathcal{A}^\star = L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$, its normalized
unit-cube realization $\mathcal{A} = [0, 1]^3$, ALA-valued interpretive judgment assessments and
their role-factorized subclass, bounded affine role normalization, typed-product lattice
inheritance, diagnostic indistinguishability under absorptive scalar projection, conservative
context-modulation operators, and admissible elicitation routes.

## Main declarations

- `TypedALAState`: role-typed triadic state over arbitrary role carriers $L_\theta, L_\sigma,
  L_\gamma$, equipped with the reversed-restraint cognitive partial order, `OrderIso` to
  $L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$, `BoundedOrder`, `DistribLattice`,
  and product `TopologicalSpace` instances.
- `ALAState`: normalized real-valued ALA state space $\mathcal{A} = [0, 1]^3$ built on
  `unitInterval`.
- `ALAAssessment`, `IsRoleFactorized`, `roleFactorizedAssessment`: ALA-valued interpretive
  judgment assessments on $X \times \mathcal{C} \times \mathcal{P}$ and their canonical
  role-factorized subclass, bridged to `FuzzySet.LFuzzySet`.
- `affineNormalize`, `affineNormalizeOrderIso`, `typedAffineNormalizeOrderIso`: order-preserving
  affine normalization of bounded real scales $[a_j, b_j]$ to $[0, 1]$.
- `diagnostic_indistinguishability`, `IsConservativeContextModulation`: loss of diagnostic
  direction under absorptive scalar readouts and verification of the canonical conservative
  context-modulation operators $M_\times$, $M_{\min}$, and $M_\alpha$.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`):

- `\label{def:ala-valued}`: `ALAAssessment`,
  `ALAAssessment.theta`, `ALAAssessment.sigma`, `ALAAssessment.gamma`, `ALAAssessment.toLFuzzySet`.
- `\label{def:role-factorized}`: `IsRoleFactorized`, `roleFactorizedAssessment`,
  `isRoleFactorized_roleFactorizedAssessment`.
- Definitions of interpretive valuation, contextual alignment, and epistemic restraint (Sec. 3.2):
  `TypedALAState.theta`, `TypedALAState.sigma`, `TypedALAState.gamma`, `ALAState`.
- Proposition (Bounded normalization): `affineNormalize`,
  `affineNormalize_left`, `affineNormalize_right`, `strictMono_affineNormalize`,
  `affineNormalizeOrderIso`, `typedAffineNormalizeOrderIso`.
- `\label{rem:carrier-independent-architecture}` and
  `\label{prop:typed-product-lattice-inheritance}`: `TypedALAState`,
  `TypedALAState.orderIsoProdDual`, `TypedALAState.instBoundedOrder`,
  `TypedALAState.instDistribLattice`, `TypedALAState.typed_product_lattice_inheritance`.
- Proposition (Diagnostic indistinguishability under absorptive scalar projection, Sec. 3.3):
  `diagnostic_indistinguishability`, `diagnostic_indistinguishability_example`,
  `IsConservativeContextModulation`, `isConservativeContextModulation_mul`,
  `isConservativeContextModulation_min`, `isConservativeContextModulation_pow`.
- Admissible elicitation and discrepancy route (Sec. 3.4): `IsAdmissibleElicitation`,
  `discrepancyElicitation`, `isAdmissibleElicitation_discrepancy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Carrier-Independent Typed-Product State Space -/

/-- A role-typed triadic ALA state over arbitrary carriers `Lθ` (interpretive valuation),
`Lσ` (contextual alignment), and `Lγ` (epistemic restraint). The cognitive order increases in
`theta` and `sigma` and decreases in `gamma`, matching the typed product
$L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$. -/
@[ext]
structure TypedALAState (Lθ Lσ Lγ : Type*) where
  /-- The interpretive valuation coordinate $\theta$. -/
  theta : Lθ
  /-- The contextual alignment coordinate $\sigma$. -/
  sigma : Lσ
  /-- The epistemic restraint coordinate $\gamma$ (entering the cognitive order with reversed
  polarity). -/
  gamma : Lγ

/-- Incomparability of two elements in a preorder: neither `a ≤ b` nor `b ≤ a`. -/
def Incomparable {α : Type*} [LE α] (a b : α) : Prop :=
  ¬ (a ≤ b) ∧ ¬ (b ≤ a)

@[simp]
lemma incomparable_iff {α : Type*} [LE α] {a b : α} :
    Incomparable a b ↔ ¬ (a ≤ b) ∧ ¬ (b ≤ a) :=
  Iff.rfl

lemma Incomparable.symm {α : Type*} [LE α] {a b : α} (h : Incomparable a b) :
    Incomparable b a :=
  ⟨h.2, h.1⟩

namespace TypedALAState

section Order

variable {Lθ Lσ Lγ : Type*}

/-- The role-typed cognitive order on `TypedALAState Lθ Lσ Lγ`: increasing in valuation and
contextual alignment, decreasing in epistemic restraint. -/
instance instLE [LE Lθ] [LE Lσ] [LE Lγ] : LE (TypedALAState Lθ Lσ Lγ) where
  le a b := a.theta ≤ b.theta ∧ a.sigma ≤ b.sigma ∧ b.gamma ≤ a.gamma

@[simp]
lemma le_iff [LE Lθ] [LE Lσ] [LE Lγ] {a b : TypedALAState Lθ Lσ Lγ} :
    a ≤ b ↔ a.theta ≤ b.theta ∧ a.sigma ≤ b.sigma ∧ b.gamma ≤ a.gamma :=
  Iff.rfl

/-- Map sending a typed ALA state `(θ, σ, γ)` into the canonical product order
$L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$. -/
def toProdDual (a : TypedALAState Lθ Lσ Lγ) : Lθ × Lσ × Lγᵒᵈ :=
  (a.theta, a.sigma, OrderDual.toDual a.gamma)

/-- Inverse map from $L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$ to
`TypedALAState Lθ Lσ Lγ`. -/
def ofProdDual (p : Lθ × Lσ × Lγᵒᵈ) : TypedALAState Lθ Lσ Lγ :=
  ⟨p.1, p.2.1, OrderDual.ofDual p.2.2⟩

@[simp]
lemma toProdDual_ofProdDual (p : Lθ × Lσ × Lγᵒᵈ) : toProdDual (ofProdDual p) = p := rfl

@[simp]
lemma ofProdDual_toProdDual (a : TypedALAState Lθ Lσ Lγ) : ofProdDual (toProdDual a) = a := rfl

/-- Underlying equivalence between `TypedALAState Lθ Lσ Lγ` and
$L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$. -/
def equivProdDual : TypedALAState Lθ Lσ Lγ ≃ Lθ × Lσ × Lγᵒᵈ where
  toFun := toProdDual
  invFun := ofProdDual
  left_inv := ofProdDual_toProdDual
  right_inv := toProdDual_ofProdDual

@[simp]
lemma equivProdDual_apply (a : TypedALAState Lθ Lσ Lγ) :
    equivProdDual a = (a.theta, a.sigma, OrderDual.toDual a.gamma) := rfl

@[simp]
lemma equivProdDual_symm_apply (p : Lθ × Lσ × Lγᵒᵈ) :
    equivProdDual.symm p = ⟨p.1, p.2.1, OrderDual.ofDual p.2.2⟩ := rfl

/-- Preorder structure on `TypedALAState Lθ Lσ Lγ` inherited from preorders on each role carrier.
-/
instance instPreorder [Preorder Lθ] [Preorder Lσ] [Preorder Lγ] :
    Preorder (TypedALAState Lθ Lσ Lγ) where
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ hab hbc :=
    ⟨le_trans hab.1 hbc.1, le_trans hab.2.1 hbc.2.1, le_trans hbc.2.2 hab.2.2⟩

/-- Partial order structure on `TypedALAState Lθ Lσ Lγ` inherited from partial orders on each role
carrier. -/
instance instPartialOrder [PartialOrder Lθ] [PartialOrder Lσ] [PartialOrder Lγ] :
    PartialOrder (TypedALAState Lθ Lσ Lγ) where
  le_antisymm _ _ hab hba := by
    ext
    · exact le_antisymm hab.1 hba.1
    · exact le_antisymm hab.2.1 hba.2.1
    · exact le_antisymm hba.2.2 hab.2.2

/-- Canonical order isomorphism from `TypedALAState Lθ Lσ Lγ` to
$L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$. -/
def orderIsoProdDual [LE Lθ] [LE Lσ] [LE Lγ] :
    TypedALAState Lθ Lσ Lγ ≃o Lθ × Lσ × Lγᵒᵈ where
  toEquiv := equivProdDual
  map_rel_iff' := Iff.rfl

@[simp]
lemma orderIsoProdDual_apply [LE Lθ] [LE Lσ] [LE Lγ] (a : TypedALAState Lθ Lσ Lγ) :
    orderIsoProdDual a = (a.theta, a.sigma, OrderDual.toDual a.gamma) := rfl

@[simp]
lemma orderIsoProdDual_symm_apply [LE Lθ] [LE Lσ] [LE Lγ] (p : Lθ × Lσ × Lγᵒᵈ) :
    orderIsoProdDual.symm p = ⟨p.1, p.2.1, OrderDual.ofDual p.2.2⟩ := rfl

/-- Bottom element $(\bot, \bot, \top)$ of `TypedALAState Lθ Lσ Lγ` under the reversed-restraint
cognitive order. -/
instance instOrderBot [LE Lθ] [LE Lσ] [LE Lγ] [OrderBot Lθ] [OrderBot Lσ] [OrderTop Lγ] :
    OrderBot (TypedALAState Lθ Lσ Lγ) where
  bot := ⟨⊥, ⊥, ⊤⟩
  bot_le _ := ⟨bot_le, bot_le, le_top⟩

/-- Top element $(\top, \top, \bot)$ of `TypedALAState Lθ Lσ Lγ` under the reversed-restraint
cognitive order. -/
instance instOrderTop [LE Lθ] [LE Lσ] [LE Lγ] [OrderTop Lθ] [OrderTop Lσ] [OrderBot Lγ] :
    OrderTop (TypedALAState Lθ Lσ Lγ) where
  top := ⟨⊤, ⊤, ⊥⟩
  le_top _ := ⟨le_top, le_top, bot_le⟩

/-- Bounded-order inheritance for the typed product $L_\theta \times L_\sigma \times
L_\gamma^{\mathrm{op}}$. -/
instance instBoundedOrder [LE Lθ] [LE Lσ] [LE Lγ]
    [BoundedOrder Lθ] [BoundedOrder Lσ] [BoundedOrder Lγ] :
    BoundedOrder (TypedALAState Lθ Lσ Lγ) where

@[simp]
lemma bot_theta [LE Lθ] [LE Lσ] [LE Lγ] [OrderBot Lθ] [OrderBot Lσ] [OrderTop Lγ] :
    (⊥ : TypedALAState Lθ Lσ Lγ).theta = ⊥ := rfl

@[simp]
lemma bot_sigma [LE Lθ] [LE Lσ] [LE Lγ] [OrderBot Lθ] [OrderBot Lσ] [OrderTop Lγ] :
    (⊥ : TypedALAState Lθ Lσ Lγ).sigma = ⊥ := rfl

@[simp]
lemma bot_gamma [LE Lθ] [LE Lσ] [LE Lγ] [OrderBot Lθ] [OrderBot Lσ] [OrderTop Lγ] :
    (⊥ : TypedALAState Lθ Lσ Lγ).gamma = ⊤ := rfl

@[simp]
lemma top_theta [LE Lθ] [LE Lσ] [LE Lγ] [OrderTop Lθ] [OrderTop Lσ] [OrderBot Lγ] :
    (⊤ : TypedALAState Lθ Lσ Lγ).theta = ⊤ := rfl

@[simp]
lemma top_sigma [LE Lθ] [LE Lσ] [LE Lγ] [OrderTop Lθ] [OrderTop Lσ] [OrderBot Lγ] :
    (⊤ : TypedALAState Lθ Lσ Lγ).sigma = ⊤ := rfl

@[simp]
lemma top_gamma [LE Lθ] [LE Lσ] [LE Lγ] [OrderTop Lθ] [OrderTop Lσ] [OrderBot Lγ] :
    (⊤ : TypedALAState Lθ Lσ Lγ).gamma = ⊥ := rfl

/-- Lattice inheritance for `TypedALAState Lθ Lσ Lγ`: join takes `⊔` on valuation and contextual
alignment and `⊓` on epistemic restraint; meet takes `⊓` on valuation and contextual alignment
and `⊔` on epistemic restraint. -/
instance instLattice [Lattice Lθ] [Lattice Lσ] [Lattice Lγ] :
    Lattice (TypedALAState Lθ Lσ Lγ) where
  sup a b := ⟨a.theta ⊔ b.theta, a.sigma ⊔ b.sigma, a.gamma ⊓ b.gamma⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right, inf_le_right⟩
  sup_le _ _ _ hac hbc := ⟨sup_le hac.1 hbc.1, sup_le hac.2.1 hbc.2.1, le_inf hac.2.2 hbc.2.2⟩
  inf a b := ⟨a.theta ⊓ b.theta, a.sigma ⊓ b.sigma, a.gamma ⊔ b.gamma⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right, le_sup_right⟩
  le_inf _ _ _ hab hac := ⟨le_inf hab.1 hac.1, le_inf hab.2.1 hac.2.1, sup_le hab.2.2 hac.2.2⟩

@[simp]
lemma sup_theta [Lattice Lθ] [Lattice Lσ] [Lattice Lγ] (a b : TypedALAState Lθ Lσ Lγ) :
    (a ⊔ b).theta = a.theta ⊔ b.theta := rfl

@[simp]
lemma sup_sigma [Lattice Lθ] [Lattice Lσ] [Lattice Lγ] (a b : TypedALAState Lθ Lσ Lγ) :
    (a ⊔ b).sigma = a.sigma ⊔ b.sigma := rfl

@[simp]
lemma sup_gamma [Lattice Lθ] [Lattice Lσ] [Lattice Lγ] (a b : TypedALAState Lθ Lσ Lγ) :
    (a ⊔ b).gamma = a.gamma ⊓ b.gamma := rfl

@[simp]
lemma inf_theta [Lattice Lθ] [Lattice Lσ] [Lattice Lγ] (a b : TypedALAState Lθ Lσ Lγ) :
    (a ⊓ b).theta = a.theta ⊓ b.theta := rfl

@[simp]
lemma inf_sigma [Lattice Lθ] [Lattice Lσ] [Lattice Lγ] (a b : TypedALAState Lθ Lσ Lγ) :
    (a ⊓ b).sigma = a.sigma ⊓ b.sigma := rfl

@[simp]
lemma inf_gamma [Lattice Lθ] [Lattice Lσ] [Lattice Lγ] (a b : TypedALAState Lθ Lσ Lγ) :
    (a ⊓ b).gamma = a.gamma ⊔ b.gamma := rfl

/-- Distributive lattice inheritance for the typed product $L_\theta \times L_\sigma \times
L_\gamma^{\mathrm{op}}$ when each role carrier is a distributive lattice. -/
instance instDistribLattice [DistribLattice Lθ] [DistribLattice Lσ] [DistribLattice Lγ] :
    DistribLattice (TypedALAState Lθ Lσ Lγ) where
  le_sup_inf a b c := by
    refine ⟨le_sup_inf, le_sup_inf, ?_⟩
    simpa [sup_gamma, inf_gamma] using
      (inf_sup_left a.gamma b.gamma c.gamma).le

/-- **Typed-product lattice inheritance**: if $L_\theta$, $L_\sigma$, and $L_\gamma$ are bounded
distributive lattices, then the role-typed product $\mathcal{A}^\star = L_\theta \times L_\sigma
\times L_\gamma^{\mathrm{op}}$ is a bounded distributive lattice under the reversed-restraint
cognitive order `TypedALAState.instLE` with bounds $(\bot, \bot, \top)$ and $(\top, \top, \bot)$,
and is order-isomorphic to $L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$. -/
theorem typed_product_lattice_inheritance
    [DistribLattice Lθ] [BoundedOrder Lθ]
    [DistribLattice Lσ] [BoundedOrder Lσ]
    [DistribLattice Lγ] [BoundedOrder Lγ] :
    (∃ inst : DistribLattice (TypedALAState Lθ Lσ Lγ),
      inst.toLE = TypedALAState.instLE) ∧
      (∃ inst : BoundedOrder (TypedALAState Lθ Lσ Lγ),
        inst.bot = ⟨⊥, ⊥, ⊤⟩ ∧ inst.top = ⟨⊤, ⊤, ⊥⟩) ∧
      Nonempty (TypedALAState Lθ Lσ Lγ ≃o Lθ × Lσ × Lγᵒᵈ) :=
  ⟨⟨instDistribLattice, rfl⟩, ⟨instBoundedOrder, rfl, rfl⟩, ⟨orderIsoProdDual⟩⟩

end Order

section Topology

variable {Lθ Lσ Lγ : Type*}

/-- Underlying equivalence between `TypedALAState Lθ Lσ Lγ` and the plain product
$L_\theta \times L_\sigma \times L_\gamma$. -/
def equivProd : TypedALAState Lθ Lσ Lγ ≃ Lθ × Lσ × Lγ where
  toFun a := (a.theta, a.sigma, a.gamma)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma equivProd_apply (a : TypedALAState Lθ Lσ Lγ) :
    equivProd a = (a.theta, a.sigma, a.gamma) := rfl

@[simp]
lemma equivProd_symm_apply (p : Lθ × Lσ × Lγ) :
    equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Product topology on `TypedALAState Lθ Lσ Lγ`, induced from $L_\theta \times L_\sigma \times
L_\gamma$. -/
instance instTopologicalSpace [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ] :
    TopologicalSpace (TypedALAState Lθ Lσ Lγ) :=
  TopologicalSpace.induced equivProd inferInstance

/-- Homeomorphism between `TypedALAState Lθ Lσ Lγ` and $L_\theta \times L_\sigma \times L_\gamma$.
-/
def homeomorphProd [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ] :
    TypedALAState Lθ Lσ Lγ ≃ₜ Lθ × Lσ × Lγ where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
lemma homeomorphProd_apply [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ]
    (a : TypedALAState Lθ Lσ Lγ) :
    homeomorphProd a = (a.theta, a.sigma, a.gamma) := rfl

@[simp]
lemma homeomorphProd_symm_apply [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ]
    (p : Lθ × Lσ × Lγ) :
    homeomorphProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

lemma continuous_theta [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ] :
    Continuous (TypedALAState.theta : TypedALAState Lθ Lσ Lγ → Lθ) :=
  continuous_fst.comp homeomorphProd.continuous

lemma continuous_sigma [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ] :
    Continuous (TypedALAState.sigma : TypedALAState Lθ Lσ Lγ → Lσ) :=
  continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous)

lemma continuous_gamma [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ] :
    Continuous (TypedALAState.gamma : TypedALAState Lθ Lσ Lγ → Lγ) :=
  continuous_snd.comp (continuous_snd.comp homeomorphProd.continuous)

lemma continuous_mk {α : Type*} [TopologicalSpace α]
    [TopologicalSpace Lθ] [TopologicalSpace Lσ] [TopologicalSpace Lγ]
    {f : α → Lθ} {g : α → Lσ} {h : α → Lγ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x ↦ (⟨f x, g x, h x⟩ : TypedALAState Lθ Lσ Lγ)) :=
  homeomorphProd.symm.continuous.comp (hf.prodMk (hg.prodMk hh))

end Topology

end TypedALAState

/-! ### Normalized Unit-Cube ALA State Space -/

/-- The normalized real-valued ALA state space $\mathcal{A} = [0, 1]^3$, specializing the typed
product $L_\theta \times L_\sigma \times L_\gamma^{\mathrm{op}}$ to `unitInterval`. -/
abbrev ALAState : Type := TypedALAState unitInterval unitInterval unitInterval

/-! ### ALA-Valued Interpretive Judgment Assessments -/

/-- An ALA-valued interpretive judgment assessment over a universe of discourse `X`, admissible
contexts `C`, and admissible perspectives `P`, mapping each triple $(x, c, p)$ to an ALA state
$(\theta_A(x,c,p), \sigma_A(x,c,p), \gamma_A(x,c,p)) \in [0, 1]^3$. -/
abbrev ALAAssessment (X C P : Type*) : Type _ := X × C × P → ALAState

namespace ALAAssessment

variable {X C P : Type*}

/-- The interpretive valuation component map $\theta_A : X \times \mathcal{C} \times \mathcal{P}
\to [0, 1]$ of an ALA assessment. -/
def theta (μ : ALAAssessment X C P) (xcp : X × C × P) : unitInterval :=
  (μ xcp).theta

/-- The contextual alignment component map $\sigma_A : X \times \mathcal{C} \times \mathcal{P}
\to [0, 1]$ of an ALA assessment. -/
def sigma (μ : ALAAssessment X C P) (xcp : X × C × P) : unitInterval :=
  (μ xcp).sigma

/-- The epistemic restraint component map $\gamma_A : X \times \mathcal{C} \times \mathcal{P}
\to [0, 1]$ of an ALA assessment. -/
def gamma (μ : ALAAssessment X C P) (xcp : X × C × P) : unitInterval :=
  (μ xcp).gamma

@[simp]
lemma theta_apply (μ : ALAAssessment X C P) (xcp : X × C × P) :
    μ.theta xcp = (μ xcp).theta := rfl

@[simp]
lemma sigma_apply (μ : ALAAssessment X C P) (xcp : X × C × P) :
    μ.sigma xcp = (μ xcp).sigma := rfl

@[simp]
lemma gamma_apply (μ : ALAAssessment X C P) (xcp : X × C × P) :
    μ.gamma xcp = (μ xcp).gamma := rfl

lemma mk_components (μ : ALAAssessment X C P) (xcp : X × C × P) :
    (⟨μ.theta xcp, μ.sigma xcp, μ.gamma xcp⟩ : ALAState) = μ xcp := rfl

/-- Canonical equivalence viewing an ALA assessment as an `ALAState`-valued $L$-fuzzy set over
$X \times \mathcal{C} \times \mathcal{P}$. -/
def toLFuzzySet : ALAAssessment X C P ≃ FuzzySet.LFuzzySet ALAState (X × C × P) where
  toFun μ := ⟨μ⟩
  invFun μ := μ.memGrade
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma toLFuzzySet_apply (μ : ALAAssessment X C P) (xcp : X × C × P) :
    toLFuzzySet μ xcp = μ xcp := rfl

end ALAAssessment

/-- An ALA assessment is role-factorized when valuation depends only on $(x, p)$, contextual
alignment only on $(x, c)$, and epistemic restraint only on $(c, p)$. -/
def IsRoleFactorized {X C P : Type*} (μ : ALAAssessment X C P) : Prop :=
  ∃ (θf : X × P → unitInterval) (σf : X × C → unitInterval) (γf : C × P → unitInterval),
    ∀ x c p, μ (x, c, p) = ⟨θf (x, p), σf (x, c), γf (c, p)⟩

/-- Construct a role-factorized ALA assessment from role-specific factor maps on $X \times
\mathcal{P}$, $X \times \mathcal{C}$, and $\mathcal{C} \times \mathcal{P}$. -/
def roleFactorizedAssessment {X C P : Type*}
    (θf : X × P → unitInterval) (σf : X × C → unitInterval) (γf : C × P → unitInterval) :
    ALAAssessment X C P :=
  fun xcp ↦ ⟨θf (xcp.1, xcp.2.2), σf (xcp.1, xcp.2.1), γf (xcp.2.1, xcp.2.2)⟩

@[simp]
lemma roleFactorizedAssessment_apply {X C P : Type*}
    (θf : X × P → unitInterval) (σf : X × C → unitInterval) (γf : C × P → unitInterval)
    (x : X) (c : C) (p : P) :
    roleFactorizedAssessment θf σf γf (x, c, p) = ⟨θf (x, p), σf (x, c), γf (c, p)⟩ := rfl

/-- Every assessment built by `roleFactorizedAssessment` is role-factorized. -/
theorem isRoleFactorized_roleFactorizedAssessment {X C P : Type*}
    (θf : X × P → unitInterval) (σf : X × C → unitInterval) (γf : C × P → unitInterval) :
    IsRoleFactorized (roleFactorizedAssessment θf σf γf) :=
  ⟨θf, σf, γf, fun _ _ _ ↦ rfl⟩

/-- When the context space is nontrivial, there exist general ALA assessments that are not
role-factorized (e.g. when valuation depends nontrivially on context). -/
theorem exists_not_isRoleFactorized {X C P : Type*} [Nonempty X] [Nontrivial C] [Nonempty P] :
    ∃ μ : ALAAssessment X C P, ¬ IsRoleFactorized μ := by
  classical
  obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne C
  refine ⟨fun xcp ↦ ⟨if xcp.2.1 = c₁ then 1 else 0, 0, 0⟩, ?_⟩
  rintro ⟨θf, _, _, hfac⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨p⟩ := ‹Nonempty P›
  have h1 := congrArg TypedALAState.theta (hfac x c₁ p)
  have h2 := congrArg TypedALAState.theta (hfac x c₂ p)
  simp only [↓reduceIte, hne.symm] at h1 h2
  have h01 : (1 : unitInterval) = 0 := h1.trans h2.symm
  exact one_ne_zero h01

/-! ### Bounded Role Normalization -/

/-- Order-preserving affine normalization $r(t) = (t - a) / (b - a)$ sending a bounded real
interval $[a, b]$ with $a < b$ onto $[0, 1]$. -/
noncomputable def affineNormalize {a b : ℝ} (hab : a < b) (t : Set.Icc a b) : unitInterval :=
  ⟨((t : ℝ) - a) / (b - a),
    div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩

@[simp]
lemma coe_affineNormalize {a b : ℝ} (hab : a < b) (t : Set.Icc a b) :
    (affineNormalize hab t : ℝ) = ((t : ℝ) - a) / (b - a) := rfl

/-- Affine normalization sends the lower endpoint $a$ to $0$. -/
@[simp]
lemma affineNormalize_left {a b : ℝ} (hab : a < b) :
    affineNormalize hab ⟨a, le_rfl, hab.le⟩ = 0 := by
  ext
  simp

/-- Affine normalization sends the upper endpoint $b$ to $1$. -/
@[simp]
lemma affineNormalize_right {a b : ℝ} (hab : a < b) :
    affineNormalize hab ⟨b, hab.le, le_rfl⟩ = 1 := by
  ext
  simp [div_self (sub_ne_zero.mpr hab.ne')]

/-- Affine normalization on $[a, b]$ with $a < b$ is strictly increasing. -/
theorem strictMono_affineNormalize {a b : ℝ} (hab : a < b) :
    StrictMono (affineNormalize hab) := by
  intro x y hxy
  change ((x : ℝ) - a) / (b - a) < ((y : ℝ) - a) / (b - a)
  exact div_lt_div_of_pos_right (sub_lt_sub_right (show (x : ℝ) < (y : ℝ) from hxy) a)
    (sub_pos.mpr hab)

/-- Inverse affine denormalization sending $u \in [0, 1]$ to $a + u (b - a) \in [a, b]$. -/
def affineDenormalize {a b : ℝ} (hab : a < b) (u : unitInterval) : Set.Icc a b :=
  ⟨a + (u : ℝ) * (b - a),
    le_add_of_nonneg_right (mul_nonneg (unitInterval.nonneg u) (sub_pos.mpr hab).le),
    by
      have h1 : (u : ℝ) * (b - a) ≤ 1 * (b - a) :=
        mul_le_mul_of_nonneg_right (unitInterval.le_one u) (sub_pos.mpr hab).le
      linarith⟩

@[simp]
lemma coe_affineDenormalize {a b : ℝ} (hab : a < b) (u : unitInterval) :
    (affineDenormalize hab u : ℝ) = a + (u : ℝ) * (b - a) := rfl

/-- **Bounded normalization**: each bounded real scale $[a, b]$ ($a < b$) is order-isomorphic to
the unit interval $[0, 1]$ via the affine map $t \mapsto (t - a) / (b - a)$. -/
noncomputable def affineNormalizeOrderIso {a b : ℝ} (hab : a < b) :
    Set.Icc a b ≃o unitInterval where
  toFun := affineNormalize hab
  invFun := affineDenormalize hab
  left_inv t := by
    ext
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp [div_mul_cancel₀ _ hne]
  right_inv u := by
    ext
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp [mul_div_cancel_right₀ _ hne]
  map_rel_iff' := by
    intro x y
    exact (strictMono_affineNormalize hab).le_iff_le

/-- Rolewise bounded normalization induces an order isomorphism from the typed product of bounded
real intervals $[a_\theta, b_\theta] \times [a_\sigma, b_\sigma] \times
[a_\gamma, b_\gamma]^{\mathrm{op}}$ onto the normalized ALA state space $\mathcal{A} = [0, 1]^3$,
preserving the reversed cognitive polarity of epistemic restraint. -/
noncomputable def typedAffineNormalizeOrderIso
    {aθ bθ aσ bσ aγ bγ : ℝ} (hθ : aθ < bθ) (hσ : aσ < bσ) (hγ : aγ < bγ) :
    TypedALAState (Set.Icc aθ bθ) (Set.Icc aσ bσ) (Set.Icc aγ bγ) ≃o ALAState where
  toFun s :=
    ⟨affineNormalize hθ s.theta, affineNormalize hσ s.sigma, affineNormalize hγ s.gamma⟩
  invFun s :=
    ⟨affineDenormalize hθ s.theta, affineDenormalize hσ s.sigma, affineDenormalize hγ s.gamma⟩
  left_inv s := by
    ext
    · exact congrArg Subtype.val ((affineNormalizeOrderIso hθ).left_inv s.theta)
    · exact congrArg Subtype.val ((affineNormalizeOrderIso hσ).left_inv s.sigma)
    · exact congrArg Subtype.val ((affineNormalizeOrderIso hγ).left_inv s.gamma)
  right_inv s := by
    ext
    · exact congrArg Subtype.val ((affineNormalizeOrderIso hθ).right_inv s.theta)
    · exact congrArg Subtype.val ((affineNormalizeOrderIso hσ).right_inv s.sigma)
    · exact congrArg Subtype.val ((affineNormalizeOrderIso hγ).right_inv s.gamma)
  map_rel_iff' := by
    intro x y
    change affineNormalize hθ x.theta ≤ affineNormalize hθ y.theta ∧
        affineNormalize hσ x.sigma ≤ affineNormalize hσ y.sigma ∧
        affineNormalize hγ y.gamma ≤ affineNormalize hγ x.gamma ↔
      x.theta ≤ y.theta ∧ x.sigma ≤ y.sigma ∧ y.gamma ≤ x.gamma
    rw [(strictMono_affineNormalize hθ).le_iff_le,
      (strictMono_affineNormalize hσ).le_iff_le,
      (strictMono_affineNormalize hγ).le_iff_le]

/-! ### Diagnostic Indistinguishability and Conservative Context Modulation -/

/-- **Diagnostic indistinguishability under absorptive scalar projection**: if two ALA states
$A_1$ and $A_2$ satisfy $\theta_1 > \theta_2$ and $\sigma_1 < \sigma_2$ (in particular when
they share the same epistemic restraint $\gamma$), while an absorptive scalar readout $M$
satisfies $M(\theta_1, \sigma_1) = M(\theta_2, \sigma_2)$, then $A_1$ and $A_2$ are distinct and
cognitively incomparable, yet any downstream readout depending only on $M(\theta, \sigma)$
assigns the same value to $A_1$ and $A_2$. -/
theorem diagnostic_indistinguishability
    {A₁ A₂ : ALAState} {M : unitInterval → unitInterval → unitInterval}
    (hθ : A₂.theta < A₁.theta) (hσ : A₁.sigma < A₂.sigma)
    (hM : M A₁.theta A₁.sigma = M A₂.theta A₂.sigma) :
    A₁ ≠ A₂ ∧ Incomparable A₁ A₂ ∧
      ∀ {α : Type*} (d : unitInterval → α), d (M A₁.theta A₁.sigma) = d (M A₂.theta A₂.sigma) := by
  refine ⟨?_, ⟨?_, ?_⟩, fun d ↦ congrArg d hM⟩
  · intro h
    exact hθ.ne' (congrArg TypedALAState.theta h)
  · intro hle
    exact hθ.not_ge hle.1
  · intro hle
    exact hσ.not_ge hle.2.1

/-- Concrete diagnostic pair $A_1 = (0.80, 0.30, \gamma)$ and $A_2 = (0.30, 0.80, \gamma)$
sharing the multiplicative readout $M_\times(\theta, \sigma) = \theta\sigma = 0.24$. -/
theorem diagnostic_indistinguishability_example (γ : unitInterval) :
    let A₁ : ALAState := ⟨⟨4 / 5, by norm_num, by norm_num⟩, ⟨3 / 10, by norm_num, by norm_num⟩, γ⟩
    let A₂ : ALAState := ⟨⟨3 / 10, by norm_num, by norm_num⟩, ⟨4 / 5, by norm_num, by norm_num⟩, γ⟩
    A₁ ≠ A₂ ∧ Incomparable A₁ A₂ ∧
      ((A₁.theta * A₁.sigma : unitInterval) : ℝ) = 6 / 25 ∧
      ((A₂.theta * A₂.sigma : unitInterval) : ℝ) = 6 / 25 := by
  intro A₁ A₂
  have hθ : A₂.theta < A₁.theta := by
    change (3 / 10 : ℝ) < 4 / 5
    norm_num
  have hσ : A₁.sigma < A₂.sigma := by
    change (3 / 10 : ℝ) < 4 / 5
    norm_num
  have hmul : A₁.theta * A₁.sigma = A₂.theta * A₂.sigma := by
    ext
    change (4 / 5 : ℝ) * (3 / 10) = (3 / 10 : ℝ) * (4 / 5)
    ring
  obtain ⟨hne, hinc, _⟩ :=
    diagnostic_indistinguishability.{0} (M := (· * ·)) hθ hσ hmul
  refine ⟨hne, hinc, ?_, ?_⟩
  · change (4 / 5 : ℝ) * (3 / 10) = 6 / 25; norm_num
  · change (3 / 10 : ℝ) * (4 / 5) = 6 / 25; norm_num

/-- A conservative context-modulation operator $M : [0, 1]^2 \to [0, 1]$ satisfies $M(0, \sigma) =
0$, $M(\theta, 1) = \theta$, $M(\theta, \sigma) \le \theta$, and monotonicity in both arguments. -/
def IsConservativeContextModulation (M : unitInterval → unitInterval → unitInterval) : Prop :=
  (∀ σ, M 0 σ = 0) ∧
  (∀ θ, M θ 1 = θ) ∧
  (∀ θ σ, M θ σ ≤ θ) ∧
  (∀ ⦃θ₁ θ₂ σ₁ σ₂⦄, θ₁ ≤ θ₂ → σ₁ ≤ σ₂ → M θ₁ σ₁ ≤ M θ₂ σ₂)

/-- Multiplicative conservative context modulation $M_\times(\theta, \sigma) = \theta\sigma$. -/
def contextModMul (θ σ : unitInterval) : unitInterval := θ * σ

/-- Minimum conservative context modulation $M_{\min}(\theta, \sigma) = \min\{\theta, \sigma\}$. -/
def contextModMin (θ σ : unitInterval) : unitInterval := min θ σ

/-- Power-weighted conservative context modulation $M_\alpha(\theta, \sigma) = \theta \sigma^\alpha$
for $\alpha > 0$. -/
noncomputable def contextModPow {α : ℝ} (hα : 0 < α) (θ σ : unitInterval) : unitInterval :=
  ⟨(θ : ℝ) * (σ : ℝ) ^ α,
    mul_nonneg (unitInterval.nonneg θ) (Real.rpow_nonneg (unitInterval.nonneg σ) α),
    by
      have h1 : (σ : ℝ) ^ α ≤ 1 :=
        Real.rpow_le_one (unitInterval.nonneg σ) (unitInterval.le_one σ) hα.le
      calc (θ : ℝ) * (σ : ℝ) ^ α ≤ (θ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h1 (unitInterval.nonneg θ)
        _ = (θ : ℝ) := mul_one _
        _ ≤ 1 := unitInterval.le_one θ⟩

@[simp]
lemma coe_contextModPow {α : ℝ} (hα : 0 < α) (θ σ : unitInterval) :
    (contextModPow hα θ σ : ℝ) = (θ : ℝ) * (σ : ℝ) ^ α := rfl

/-- The multiplicative operator $M_\times(\theta, \sigma) = \theta\sigma$ is a conservative
context-modulation operator. -/
theorem isConservativeContextModulation_mul :
    IsConservativeContextModulation contextModMul := by
  refine ⟨fun _ ↦ zero_mul _, fun _ ↦ mul_one _, fun θ σ ↦ unitInterval.mul_le_left, ?_⟩
  intro θ₁ θ₂ σ₁ σ₂ hθ hσ
  exact mul_le_mul' hθ hσ

/-- The minimum operator $M_{\min}(\theta, \sigma) = \min\{\theta, \sigma\}$ is a conservative
context-modulation operator. -/
theorem isConservativeContextModulation_min :
    IsConservativeContextModulation contextModMin := by
  refine ⟨fun _ ↦ min_eq_left unitInterval.nonneg', fun _ ↦ min_eq_left unitInterval.le_one',
    fun _ _ ↦ min_le_left _ _, ?_⟩
  intro θ₁ θ₂ σ₁ σ₂ hθ hσ
  exact min_le_min hθ hσ

/-- The power-weighted operator $M_\alpha(\theta, \sigma) = \theta \sigma^\alpha$ ($\alpha > 0$)
is a conservative context-modulation operator. -/
theorem isConservativeContextModulation_pow {α : ℝ} (hα : 0 < α) :
    IsConservativeContextModulation (contextModPow hα) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    ext
    simp [contextModPow]
  · intro θ
    ext
    simp [contextModPow]
  · intro θ σ
    change (θ : ℝ) * (σ : ℝ) ^ α ≤ (θ : ℝ)
    have h1 : (σ : ℝ) ^ α ≤ 1 :=
      Real.rpow_le_one (unitInterval.nonneg σ) (unitInterval.le_one σ) hα.le
    calc (θ : ℝ) * (σ : ℝ) ^ α ≤ (θ : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (unitInterval.nonneg θ)
      _ = (θ : ℝ) := mul_one _
  · intro θ₁ θ₂ σ₁ σ₂ hθ hσ
    change (θ₁ : ℝ) * (σ₁ : ℝ) ^ α ≤ (θ₂ : ℝ) * (σ₂ : ℝ) ^ α
    exact mul_le_mul hθ
      (Real.rpow_le_rpow (unitInterval.nonneg σ₁) hσ hα.le)
      (Real.rpow_nonneg (unitInterval.nonneg σ₁) α)
      (unitInterval.nonneg θ₂)

/-! ### Admissible Elicitation Routes -/

/-- Minimal admissibility discipline for an elicitation route $E : Z \to [0, 1]$ from a bounded
ordered role-profile space: boundary-grounded ($E(\bot) = 0$, $E(\top) = 1$) and monotone. -/
def IsAdmissibleElicitation {Z : Type*} [Preorder Z] [BoundedOrder Z]
    (E : Z → unitInterval) : Prop :=
  E ⊥ = 0 ∧ E ⊤ = 1 ∧ Monotone E

/-- Discrepancy-based contextual-alignment elicitation $z \mapsto 1 - d(z)$ from a normalized
discrepancy $d : Z \to [0, 1]$. -/
def discrepancyElicitation {Z : Type*} (d : Z → unitInterval) (z : Z) : unitInterval :=
  unitInterval.symm (d z)

@[simp]
lemma coe_discrepancyElicitation {Z : Type*} (d : Z → unitInterval) (z : Z) :
    (discrepancyElicitation d z : ℝ) = 1 - (d z : ℝ) :=
  unitInterval.coe_symm_eq (d z)

/-- A discrepancy-based route $z \mapsto 1 - d(z)$ is admissible whenever the discrepancy is
antitone with $d(\bot) = 1$ and $d(\top) = 0$. -/
theorem isAdmissibleElicitation_discrepancy {Z : Type*} [Preorder Z] [BoundedOrder Z]
    {d : Z → unitInterval} (hbot : d ⊥ = 1) (htop : d ⊤ = 0) (hanti : Antitone d) :
    IsAdmissibleElicitation (discrepancyElicitation d) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [discrepancyElicitation, hbot]
  · simp [discrepancyElicitation, htop]
  · intro z₁ z₂ hz
    exact unitInterval.symm_le_symm.mpr (hanti hz)

end Papers.arxiv_2608_15093
