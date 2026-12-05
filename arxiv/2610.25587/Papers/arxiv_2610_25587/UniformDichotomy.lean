module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Miller, "Two Generalizations of the G_0
   Dichotomy", arXiv:2610.25587, https://arxiv.org/abs/2610.25587. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.KappaSouslin
public import PaperLib.SetTheory.Descriptive.QuasiBorel
public import Papers.arxiv_2610_25587.Approximations
public import Papers.arxiv_2610_25587.UniformAnalytic
public import Papers.arxiv_2610_25587.UniformSeparation
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.SetTheory.Descriptive.GSGraph

/-!
# The Uniform $\mathbb{G}_0$ Dichotomy

This module formalizes Section 3 (*The uniform $\mathbb{G}_0$ dichotomy*) and the first main
theorem (`uniform_gZero_dichotomy`) of B. Miller, *"Two Generalizations of the $\mathbb{G}_0$
Dichotomy"* (`arXiv:2610.25587`):

1. **Transfinite approximation recursion (`ApproxPair`, `uniformIndepSuperset`, `uniformB`,
   `uniformS`, `uniformRho`)**:
   Starting from closed representations $\phi \colon C \to (\mathbb{N} \to D_\kappa) \times X$
   and $\psi \colon D \to (\mathbb{N} \to D_\kappa) \times (X \times X)$ of the active vertices and
   edges of $G$, we build by transfinite recursion on $\alpha : \mathrm{Ordinal}$ the decreasing
   sequence $B^\alpha$ (`uniformB`) of quasi-Borel sets and the increasing sequence $S^\alpha$
   (`uniformS`) of terminal localized pairs $(a, s)$ with $|s| = n^a$, with first-appearance
   rank `uniformRho` and stabilization below $\kappa^+$ (`exists_uniformStabilization`).
2. **Successor propagation and fusion (`uniform_successors`, `uniform_fusion`)**:
   Non-terminality at stage $\alpha + 1$ on $\mathcal{N}_s$ propagates to a one-step extension
   on $\mathcal{N}_{s \frown \xi}$ at stage $\alpha$ (`uniform_successors`), and non-terminality
   of `baseApprox` at a stabilization stage produces a continuous homomorphism from $\mathbb{G}_0$
   to a vertical section $G_\sigma$ (`uniform_fusion`).
3. **Uniform $\mathbb{G}_0$ dichotomy (`uniform_gZero_dichotomy`)**:
   For an infinite cardinal $\kappa$, a Hausdorff space $X$, and any relation
   $G \subseteq (\mathbb{N} \to D_\kappa) \times (X \times X)$ with uniformly analytic sections
   (strictly generalizing the digraph hypothesis since irreflexivity is not needed for either
   branch or for mutual exclusivity), either there exists a quasi-Borel $\mathbb{N}$-coloring of
   all vertical sections of $G$, or some section $G_\sigma$ admits a continuous homomorphism from
   $\mathbb{G}_0$, and never both (`Xor`).
4. **Intended-domain non-vacuity (`uniform_gZero_dichotomy_witnesses`)**:
   Concrete realizations of both `Xor` alternatives at the uncountable cardinal $\kappa = \aleph_1$
   on $X = \mathbb{N} \to \mathrm{Bool}$.

## Main declarations

- `Papers.arxiv_2610_25587.ApproxPair`,
  `Papers.arxiv_2610_25587.uniformIndepSuperset`,
  `Papers.arxiv_2610_25587.uniformB`,
  `Papers.arxiv_2610_25587.uniformS`,
  `Papers.arxiv_2610_25587.uniformRho`,
  `Papers.arxiv_2610_25587.uniformS_mono`,
  `Papers.arxiv_2610_25587.uniformB_antitone`,
  `Papers.arxiv_2610_25587.isQuasiBorel_uniformB`,
  `Papers.arxiv_2610_25587.exists_uniformStabilization`.
- `Papers.arxiv_2610_25587.uniform_successors`,
  `Papers.arxiv_2610_25587.uniform_fusion`,
  `Papers.arxiv_2610_25587.uniform_gZero_dichotomy`,
  `Papers.arxiv_2610_25587.uniform_gZero_dichotomy_witnesses`.

## Source correspondence

- `uniformgzero.tex` (`arXiv:2610.25587`):
  - Section 3 transfinite recursion: `ApproxPair`, `uniformIndepSuperset`, `uniformB`,
    `uniformS`, `uniformRho`, `uniformS_mono`, `uniformB_antitone`, `isQuasiBorel_uniformB`,
    `exists_uniformStabilization`.
  - `\label{generalizedgzero:successors}`: `uniform_successors`.
  - `\label{generalizedgzero:uniformfusion}`: `uniform_fusion`.
  - `\label{introtheorem:main}`: `uniform_gZero_dichotomy`.

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function Ordinal Set TopologicalSpace Topology

namespace Papers.arxiv_2610_25587

universe u v

/-! ### Transfinite Approximation Recursion -/

section UniformRecursion

/-- A localized approximation pair `(a, s)` over `Cardinal.Discrete κ` satisfying
`s.length = a.n`. -/
abbrev ApproxPair (κ : Cardinal.{v}) : Type v :=
  Σ a : Approximation, {s : List (Cardinal.Discrete κ) // s.length = a.n}

private lemma eq_of_mem_wordCylinder_length_eq {K : Type*} {σ : ℕ → K} {n : ℕ}
    {s₁ s₂ : {s : List K // s.length = n}}
    (h₁ : σ ∈ PiNat.wordCylinder s₁.1) (h₂ : σ ∈ PiNat.wordCylinder s₂.1) :
    s₁ = s₂ := by
  apply Subtype.ext
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder h₁ h₂ with h | h
  · exact h.eq_of_length_le (by rw [s₁.2, s₂.2])
  · exact (h.eq_of_length_le (by rw [s₁.2, s₂.2])).symm

private lemma isOpenSeparated_wordCylinder_prod_length {K X : Type*}
    [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X] (n : ℕ) :
    Descriptive.IsOpenSeparated
      (fun s : {s : List K // s.length = n} ↦ PiNat.wordCylinder s.1 ×ˢ (Set.univ : Set X)) := by
  refine ⟨fun s ↦ PiNat.wordCylinder s.1 ×ˢ (Set.univ : Set X),
    fun s ↦ (PiNat.isOpen_wordCylinder s.1).prod isOpen_univ, ?_, fun _ ↦ Subset.rfl⟩
  intro s₁ s₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨σ, _⟩ ⟨h₁, _⟩ ⟨h₂, _⟩
  exact hne (eq_of_mem_wordCylinder_length_eq h₁ h₂)

private lemma isTerminalOn_mono_subset {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {a : Approximation}
    {Z₁ Z₂ : Set ((ℕ → K) × X)} (hsub : Z₂ ⊆ Z₁) {U : Set (ℕ → K)}
    (hterm : IsTerminalOn φ ψ a Z₁ U) : IsTerminalOn φ ψ a Z₂ U := by
  intro σ hσU
  rw [isTerminalAt_iff]
  intro b γ hγext hγb hγZ₂
  exact isTerminalAt_iff.mp (hterm σ hσU) b γ hγext hγb fun u ↦ hsub (hγZ₂ u)

private lemma card_approxPair_le {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) :
    #(ApproxPair κ) ≤ κ := by
  have _ : Nonempty (Cardinal.Discrete κ) :=
    Cardinal.nonempty_discrete_of_pos (Cardinal.aleph0_pos.trans_le hκ)
  let f : ApproxPair κ → List (Cardinal.Discrete κ) × Approximation := fun p ↦ (p.2.1, p.1)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, s₁, hs₁⟩ ⟨a₂, s₂, hs₂⟩ heq
    have ha : a₁ = a₂ := congrArg Prod.snd heq
    have hs : s₁ = s₂ := congrArg Prod.fst heq
    subst ha
    subst hs
    rfl
  have hle_prod : #(ApproxPair κ) ≤ #(List (Cardinal.Discrete κ) × Approximation) :=
    Cardinal.mk_le_of_injective hf_inj
  have hlist : #(List (Cardinal.Discrete κ)) ≤ κ := by
    rw [Cardinal.mk_list_eq_max, Cardinal.card_discrete]
    exact max_le hκ le_rfl
  have happrox : Cardinal.lift.{v, 0} #Approximation ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{v, 0}.mpr Cardinal.mk_le_aleph0
  have hprod_le : #(List (Cardinal.Discrete κ) × Approximation) ≤ κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero]
    exact (mul_le_mul' hlist happrox).trans_eq
      ((Cardinal.mul_eq_max_of_aleph0_le_left hκ Cardinal.aleph0_ne_zero).trans
        (max_eq_left hκ))
  exact hle_prod.trans hprod_le

section FixedParams

variable {κ : Cardinal.{v}} {X : Type u} [TopologicalSpace X] [T2Space X]
variable {C D : Set ((ℕ → Cardinal.Discrete κ) × (ℕ → ℕ))} (hC : IsClosed C) (hD : IsClosed D)
variable {φ : C → (ℕ → Cardinal.Discrete κ) × X}
variable (hφ_cont : Continuous φ) (hφ_pp : IsParameterPreserving φ)
variable {ψ : D → (ℕ → Cardinal.Discrete κ) × (X × X)}
variable (hψ_cont : Continuous ψ) (hψ_pp : IsParameterPreserving ψ)
variable {G : Set ((ℕ → Cardinal.Discrete κ) × (X × X))} (hG : Set.range ψ = G)

/-- Chosen quasi-Borel `G`-section-independent superset `B_s(a, Z)` of
`localTerminalSet φ ψ s a Z` inside `PiNat.wordCylinder s ×ˢ Set.univ`, or `∅` when `Z` fails
to be quasi-Borel or `a` fails to be `Z`-terminal on `PiNat.wordCylinder s`. -/
noncomputable def uniformIndepSuperset
    (s : List (Cardinal.Discrete κ)) (a : Approximation)
    (Z : Set ((ℕ → Cardinal.Discrete κ) × X)) :
    Set ((ℕ → Cardinal.Discrete κ) × X) :=
  @dite _
    (Descriptive.IsQuasiBorel Z ∧ IsTerminalOn φ ψ a Z (PiNat.wordCylinder s))
    (Classical.propDecidable _)
    (fun h ↦
      (exists_isQuasiBorel_superset_isSectionIndependent
        (localTerminalSet_hasUniformlyAnalyticSections hC hD hφ_cont hφ_pp hψ_cont s a h.1)
        ⟨D, hD, ψ, hψ_cont, hψ_pp, hG⟩
        (isSectionIndependent_localTerminalSet_of_isTerminalOn hψ_pp hG s h.2)).choose ∩
        (PiNat.wordCylinder s ×ˢ (Set.univ : Set X)))
    (fun _ ↦ ∅)

/-- Every `uniformIndepSuperset` set is quasi-Borel. -/
theorem isQuasiBorel_uniformIndepSuperset
    (s : List (Cardinal.Discrete κ)) (a : Approximation)
    (Z : Set ((ℕ → Cardinal.Discrete κ) × X)) :
    Descriptive.IsQuasiBorel
      (uniformIndepSuperset hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s a Z) := by
  dsimp only [uniformIndepSuperset]
  split_ifs with h
  · have hspec := (exists_isQuasiBorel_superset_isSectionIndependent
      (localTerminalSet_hasUniformlyAnalyticSections hC hD hφ_cont hφ_pp hψ_cont s a h.1)
      ⟨D, hD, ψ, hψ_cont, hψ_pp, hG⟩
      (isSectionIndependent_localTerminalSet_of_isTerminalOn hψ_pp hG s h.2)).choose_spec
    exact hspec.1.inter
      (Descriptive.IsQuasiBorel.isOpen ((PiNat.isOpen_wordCylinder s).prod isOpen_univ))
  · exact Descriptive.isQuasiBorel_empty

/-- Every `uniformIndepSuperset` set is localized to `PiNat.wordCylinder s ×ˢ Set.univ`. -/
theorem uniformIndepSuperset_subset_wordCylinder_prod
    (s : List (Cardinal.Discrete κ)) (a : Approximation)
    (Z : Set ((ℕ → Cardinal.Discrete κ) × X)) :
    uniformIndepSuperset hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s a Z ⊆
      PiNat.wordCylinder s ×ˢ (Set.univ : Set X) := by
  dsimp only [uniformIndepSuperset]
  split_ifs
  · exact Set.inter_subset_right
  · exact Set.empty_subset _

/-- Every `uniformIndepSuperset` set is `G`-section-independent. -/
theorem isSectionIndependent_uniformIndepSuperset
    (s : List (Cardinal.Discrete κ)) (a : Approximation)
    (Z : Set ((ℕ → Cardinal.Discrete κ) × X)) :
    IsSectionIndependent G
      (uniformIndepSuperset hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s a Z) := by
  dsimp only [uniformIndepSuperset]
  split_ifs with h
  · have hspec := (exists_isQuasiBorel_superset_isSectionIndependent
      (localTerminalSet_hasUniformlyAnalyticSections hC hD hφ_cont hφ_pp hψ_cont s a h.1)
      ⟨D, hD, ψ, hψ_cont, hψ_pp, hG⟩
      (isSectionIndependent_localTerminalSet_of_isTerminalOn hψ_pp hG s h.2)).choose_spec
    exact hspec.2.2.mono Set.inter_subset_left
  · intro _ _ _ hmem _
    exact False.elim hmem

/-- When `Z` is quasi-Borel and `a` is `Z`-terminal on `PiNat.wordCylinder s`,
`localTerminalSet φ ψ s a Z` is contained in `uniformIndepSuperset`. -/
theorem localTerminalSet_subset_uniformIndepSuperset
    {s : List (Cardinal.Discrete κ)} {a : Approximation}
    {Z : Set ((ℕ → Cardinal.Discrete κ) × X)}
    (hZ : Descriptive.IsQuasiBorel Z)
    (hterm : IsTerminalOn φ ψ a Z (PiNat.wordCylinder s)) :
    localTerminalSet φ ψ s a Z ⊆
      uniformIndepSuperset hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s a Z := by
  have h : Descriptive.IsQuasiBorel Z ∧ IsTerminalOn φ ψ a Z (PiNat.wordCylinder s) :=
    ⟨hZ, hterm⟩
  have hspec := (exists_isQuasiBorel_superset_isSectionIndependent
    (localTerminalSet_hasUniformlyAnalyticSections hC hD hφ_cont hφ_pp hψ_cont s a h.1)
    ⟨D, hD, ψ, hψ_cont, hψ_pp, hG⟩
    (isSectionIndependent_localTerminalSet_of_isTerminalOn hψ_pp hG s h.2)).choose_spec
  dsimp only [uniformIndepSuperset]
  rw [dite_eq_left h]
  exact Set.subset_inter hspec.2.1 (localTerminalSet_subset_wordCylinder_prod φ ψ s a Z)

private noncomputable def uniformBStep (α : Ordinal.{v})
    (rec : ∀ β : Ordinal.{v}, β < α → Set ((ℕ → Cardinal.Discrete κ) × X)) :
    Set ((ℕ → Cardinal.Discrete κ) × X) :=
  (⋃ p : ApproxPair κ,
    let S : Set Ordinal.{v} :=
      {β : Ordinal.{v} | ∃ hβ : β < α,
        IsTerminalOn φ ψ p.1 (rec β hβ) (PiNat.wordCylinder p.2.1)}
    @dite _ S.Nonempty (Classical.propDecidable _)
      (fun h ↦
        let β₀ : Ordinal.{v} := WellFounded.min Ordinal.lt_wf S h
        have hβ₀ : β₀ ∈ S := WellFounded.min_mem Ordinal.lt_wf S h
        uniformIndepSuperset hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p.2.1 p.1 (rec β₀ hβ₀.1))
      (fun _ ↦ ∅))ᶜ

/-- The decreasing transfinite sequence `B^α ⊆ (ℕ → Cardinal.Discrete κ) × X` of quasi-Borel sets
at ordinal stage `α`. -/
noncomputable def uniformB (α : Ordinal.{v}) : Set ((ℕ → Cardinal.Discrete κ) × X) :=
  WellFounded.fix Ordinal.lt_wf
    (uniformBStep hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG) α

/-- The increasing transfinite sequence `S^α` of localized approximation pairs `(a, s)` that have
already become terminal at some earlier stage `β < α`. -/
def uniformS (α : Ordinal.{v}) : Set (ApproxPair κ) :=
  {p : ApproxPair κ |
    ∃ β : Ordinal.{v}, β < α ∧
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
        (PiNat.wordCylinder p.2.1)}

/-- Membership `p ∈ uniformS α` witnesses that `p.1` is `uniformB β`-terminal on
`PiNat.wordCylinder p.2.1` at some stage `β`. -/
theorem exists_isTerminalOn_of_mem_uniformS {α : Ordinal.{v}} {p : ApproxPair κ}
    (hp : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α) :
    ∃ β : Ordinal.{v},
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
        (PiNat.wordCylinder p.2.1) := by
  obtain ⟨β, _, hterm⟩ := hp
  exact ⟨β, hterm⟩

/-- The first ordinal stage `ρ(a, s)` at which `a` is `B^β`-terminal on `PiNat.wordCylinder s`. -/
noncomputable def uniformRho (p : ApproxPair κ)
    (hp : ∃ β : Ordinal.{v},
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
        (PiNat.wordCylinder p.2.1)) :
    Ordinal.{v} :=
  WellFounded.min Ordinal.lt_wf
    {β : Ordinal.{v} |
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
        (PiNat.wordCylinder p.2.1)}
    hp

/-- At stage `uniformRho p hp`, `p.1` is terminal on `PiNat.wordCylinder p.2.1`. -/
theorem isTerminalOn_uniformRho (p : ApproxPair κ)
    (hp : ∃ β : Ordinal.{v},
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
        (PiNat.wordCylinder p.2.1)) :
    IsTerminalOn φ ψ p.1
      (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG
        (uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p hp))
      (PiNat.wordCylinder p.2.1) :=
  WellFounded.min_mem Ordinal.lt_wf
    {β : Ordinal.{v} |
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
        (PiNat.wordCylinder p.2.1)}
    hp

/-- Whenever `p ∈ uniformS α`, its first terminal stage `uniformRho` is strictly below `α`. -/
theorem uniformRho_lt_of_mem_uniformS {α : Ordinal.{v}} {p : ApproxPair κ}
    (hp : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α) :
    uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
      (exists_isTerminalOn_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp) < α := by
  obtain ⟨β, hβα, hterm⟩ := hp
  exact lt_of_le_of_lt
    (not_lt.mp (WellFounded.not_lt_min Ordinal.lt_wf
      {γ : Ordinal.{v} |
        IsTerminalOn φ ψ p.1
          (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG γ)
          (PiNat.wordCylinder p.2.1)}
      hterm))
    hβα

/-- Unfolding identity expressing `uniformB α` as the complement of the union over `p ∈ uniformS α`
of the chosen quasi-Borel independent supersets at stage `uniformRho p`. -/
theorem uniformB_eq_compl_iUnion (α : Ordinal.{v}) :
    uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α =
      (⋃ p : ApproxPair κ,
        @dite _ (p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α)
          (Classical.propDecidable _)
          (fun hp ↦
            uniformIndepSuperset hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p.2.1 p.1
              (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG
                (uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
                  (exists_isTerminalOn_of_mem_uniformS
                    hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp))))
          (fun _ ↦ ∅))ᶜ := by
  have hfix : uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α =
      uniformBStep hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α
        (fun β _ ↦ uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β) :=
    WellFounded.fix_eq Ordinal.lt_wf
      (uniformBStep hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG) α
  rw [hfix]
  dsimp only [uniformBStep]
  congr 1
  refine Set.iUnion_congr fun p ↦ ?_
  let S : Set Ordinal.{v} :=
    {β : Ordinal.{v} | ∃ _ : β < α,
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
        (PiNat.wordCylinder p.2.1)}
  by_cases hp : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α
  · have h_ex : S.Nonempty := by
      obtain ⟨β, hβα, hterm⟩ := hp
      exact ⟨β, hβα, hterm⟩
    rw [dite_eq_left h_ex, dite_eq_left hp]
    set β₀ := WellFounded.min Ordinal.lt_wf S h_ex
    set ρ₀ := uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
      (exists_isTerminalOn_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp)
    have hρ_lt : ρ₀ < α := uniformRho_lt_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp
    have hρ_mem : ρ₀ ∈ S :=
      ⟨hρ_lt, isTerminalOn_uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
        (exists_isTerminalOn_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp)⟩
    have hβ₀_mem : β₀ ∈ S := WellFounded.min_mem Ordinal.lt_wf S h_ex
    have hle₁ : ρ₀ ≤ β₀ :=
      not_lt.mp (WellFounded.not_lt_min Ordinal.lt_wf
        {β : Ordinal.{v} |
          IsTerminalOn φ ψ p.1
            (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β)
            (PiNat.wordCylinder p.2.1)}
        hβ₀_mem.2)
    have hle₂ : β₀ ≤ ρ₀ :=
      not_lt.mp (WellFounded.not_lt_min Ordinal.lt_wf S hρ_mem)
    have heq : β₀ = ρ₀ := le_antisymm hle₂ hle₁
    rw [heq]
  · have hnot : ¬ S.Nonempty := by
      rintro ⟨β, hβα, hterm⟩
      exact hp ⟨β, hβα, hterm⟩
    rw [dite_eq_right hnot, dite_eq_right hp]

/-- Each approximation piece `B_a^α` grouping all localized supersets at stage `α` for `a`. -/
noncomputable def uniformPiece (α : Ordinal.{v}) (a : Approximation) :
    Set ((ℕ → Cardinal.Discrete κ) × X) :=
  ⋃ s : {s : List (Cardinal.Discrete κ) // s.length = a.n},
    @dite _ ((⟨a, s⟩ : ApproxPair κ) ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α)
      (Classical.propDecidable _)
      (fun hp ↦
        uniformIndepSuperset hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s.1 a
          (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG
            (uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG ⟨a, s⟩
              (exists_isTerminalOn_of_mem_uniformS
                hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp))))
      (fun _ ↦ ∅)

/-- The complement of `uniformB α` decomposes as the union over `a : Approximation` of
`uniformPiece α a`. -/
theorem uniformB_compl_eq_iUnion_uniformPiece (α : Ordinal.{v}) :
    (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α)ᶜ =
      ⋃ a : Approximation,
        uniformPiece hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α a := by
  rw [uniformB_eq_compl_iUnion, compl_compl]
  ext x
  simp only [uniformPiece, Set.mem_iUnion, Sigma.exists]

/-- Every approximation piece `uniformPiece α a` is quasi-Borel, being an open-separated union over
words `s` of length `a.n`. -/
theorem isQuasiBorel_uniformPiece (α : Ordinal.{v}) (a : Approximation) :
    Descriptive.IsQuasiBorel (uniformPiece hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α a) := by
  refine Descriptive.IsQuasiBorel.iUnion_openSeparated ?_ fun s ↦ ?_
  · refine (isOpenSeparated_wordCylinder_prod_length a.n).mono fun s x hx ↦ ?_
    split_ifs at hx
    · exact uniformIndepSuperset_subset_wordCylinder_prod
        hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s.1 a _ hx
    · exact False.elim hx
  · split_ifs
    · exact isQuasiBorel_uniformIndepSuperset
        hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s.1 a _
    · exact Descriptive.isQuasiBorel_empty

/-- At every ordinal stage `α`, `uniformB α` is quasi-Borel. -/
theorem isQuasiBorel_uniformB (α : Ordinal.{v}) :
    Descriptive.IsQuasiBorel (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α) := by
  rw [← Descriptive.isQuasiBorel_compl_iff, uniformB_compl_eq_iUnion_uniformPiece]
  exact Descriptive.IsQuasiBorel.iUnion fun a ↦
    isQuasiBorel_uniformPiece hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α a

/-- Every approximation piece `uniformPiece α a` is `G`-section-independent. -/
theorem isSectionIndependent_uniformPiece (α : Ordinal.{v}) (a : Approximation) :
    IsSectionIndependent G (uniformPiece hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α a) := by
  rw [isSectionIndependent_iff]
  intro σ x y hx hy hGxy
  obtain ⟨s₁, hs₁⟩ := Set.mem_iUnion.mp hx
  obtain ⟨s₂, hs₂⟩ := Set.mem_iUnion.mp hy
  split_ifs at hs₁ with hp₁
  · split_ifs at hs₂ with hp₂
    · have hσ₁ : σ ∈ PiNat.wordCylinder s₁.1 :=
        (uniformIndepSuperset_subset_wordCylinder_prod
          hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s₁.1 a _ hs₁).1
      have hσ₂ : σ ∈ PiNat.wordCylinder s₂.1 :=
        (uniformIndepSuperset_subset_wordCylinder_prod
          hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s₂.1 a _ hs₂).1
      have hs_eq : s₁ = s₂ := eq_of_mem_wordCylinder_length_eq hσ₁ hσ₂
      subst hs_eq
      exact isSectionIndependent_uniformIndepSuperset
        hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG s₁.1 a _ hs₁ hs₂ hGxy
    · exact False.elim hs₂
  · exact False.elim hs₁

/-- Monotonicity of `uniformS`: `uniformS α ⊆ uniformS β` whenever `α ≤ β`. -/
theorem uniformS_mono {α β : Ordinal.{v}} (hαβ : α ≤ β) :
    uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α ⊆
      uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β := by
  rintro p ⟨γ, hγα, hterm⟩
  exact ⟨γ, lt_of_lt_of_le hγα hαβ, hterm⟩

/-- Antitonicity of `uniformB`: `uniformB β ⊆ uniformB α` whenever `α ≤ β`. -/
theorem uniformB_antitone {α β : Ordinal.{v}} (hαβ : α ≤ β) :
    uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β ⊆
      uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α := by
  rw [uniformB_eq_compl_iUnion, uniformB_eq_compl_iUnion]
  refine Set.compl_subset_compl.mpr (Set.iUnion_mono fun p ↦ ?_)
  by_cases hpα : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α
  · have hpβ : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β :=
      uniformS_mono hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hαβ hpα
    rw [dite_eq_left hpα, dite_eq_left hpβ]
  · rw [dite_eq_right hpα]
    exact Set.empty_subset _

/-- Membership in `uniformS (α + 1)` holds if and only if `p.1` is `uniformB α`-terminal on
`PiNat.wordCylinder p.2.1`. -/
theorem mem_uniformS_succ_iff (α : Ordinal.{v}) (p : ApproxPair κ) :
    p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1) ↔
      IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α)
        (PiNat.wordCylinder p.2.1) := by
  constructor
  · rintro ⟨β, hβ_lt, hterm⟩
    have hβα : β ≤ α := Order.lt_succ_iff.mp hβ_lt
    exact isTerminalOn_mono_subset
      (uniformB_antitone hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hβα) hterm
  · intro hterm
    exact ⟨α, Order.lt_succ α, hterm⟩

/-- Stabilization of `uniformS` at `lam` implies stabilization of `uniformB` at `lam`. -/
theorem uniformB_eq_succ_of_uniformS_eq {lam : Ordinal.{v}}
    (hstab : uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1) =
      uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam) :
    uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1) =
      uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam := by
  rw [uniformB_eq_compl_iUnion (α := lam + 1), uniformB_eq_compl_iUnion (α := lam)]
  congr 1
  refine Set.iUnion_congr fun p ↦ ?_
  by_cases hp : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam
  · have hp' : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1) := by
      rwa [hstab]
    rw [dite_eq_left hp', dite_eq_left hp]
  · have hp' : p ∉ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1) := by
      rwa [hstab]
    rw [dite_eq_right hp', dite_eq_right hp]

/-- Whenever `p ∈ uniformS α`, the localized terminal set at stage `uniformRho p` is disjoint from
`uniformB α`. -/
theorem localTerminalSet_uniformRho_subset_compl_uniformB
    {α : Ordinal.{v}} {p : ApproxPair κ}
    (hp : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α) :
    localTerminalSet φ ψ p.2.1 p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG
          (uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
            (exists_isTerminalOn_of_mem_uniformS
              hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp))) ⊆
      (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α)ᶜ := by
  set ρ₀ := uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
    (exists_isTerminalOn_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp)
  have hsub := localTerminalSet_subset_uniformIndepSuperset
    hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG
    (isQuasiBorel_uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG ρ₀)
    (isTerminalOn_uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
      (exists_isTerminalOn_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hp))
  rw [uniformB_eq_compl_iUnion (α := α), compl_compl]
  refine hsub.trans (Set.subset_iUnion_of_subset p ?_)
  rw [dite_eq_left hp]

/-- When `κ` is infinite, the increasing transfinite sequence `uniformS` stabilizes at some ordinal
stage `lam < (Order.succ κ).ord`. -/
theorem exists_uniformStabilization (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ lam : Ordinal.{v}, lam < (Order.succ κ).ord ∧
      uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1) =
        uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam := by
  classical
  by_contra! hne
  have hstrict : ∀ lam : Set.Iio (Order.succ κ).ord,
      ∃ p : ApproxPair κ,
        p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam.1 + 1) ∧
        p ∉ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam.1 := by
    intro lam
    by_contra! hsub
    exact hne lam.1 lam.2
      (Subset.antisymm hsub (uniformS_mono hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG
        (Order.le_succ lam.1)))
  choose p hp_succ hp_not using hstrict
  have hp_inj : Function.Injective p := by
    intro α β heq
    by_contra hne_αβ
    have hne_val : α.1 ≠ β.1 := fun h ↦ hne_αβ (Subtype.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hle : α.1 + 1 ≤ β.1 := Order.succ_le_of_lt hlt
      exact hp_not β (uniformS_mono hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hle
        (heq ▸ hp_succ α))
    · have hle : β.1 + 1 ≤ α.1 := Order.succ_le_of_lt hgt
      exact hp_not α (uniformS_mono hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hle
        (heq.symm ▸ hp_succ β))
  have hcard_le : Cardinal.lift.{v, v + 1} #(Set.Iio (Order.succ κ).ord) ≤
      Cardinal.lift.{v + 1, v} #(ApproxPair κ) :=
    Cardinal.lift_mk_le_lift_mk_of_injective hp_inj
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_lift] at hcard_le
  have hle_succ : Cardinal.lift.{v + 1, v} (Order.succ κ) ≤ Cardinal.lift.{v + 1, v} κ :=
    hcard_le.trans (Cardinal.lift_le.mpr (card_approxPair_le hκ))
  exact (Order.lt_succ κ).not_ge (Cardinal.lift_le.mp hle_succ)

/-! ### Successor Propagation and Uniform Fusion -/

private structure SuccessorStepData {κ : Cardinal.{v}} {X : Type u}
    (C D : Set ((ℕ → Cardinal.Discrete κ) × (ℕ → ℕ)))
    (φ : C → (ℕ → Cardinal.Discrete κ) × X)
    (ψ : D → (ℕ → Cardinal.Discrete κ) × (X × X))
    (Z_next Z : Set ((ℕ → Cardinal.Discrete κ) × X))
    (a : Approximation) (s : List (Cardinal.Discrete κ)) : Type (max u v) where
  σ : ℕ → Cardinal.Discrete κ
  hσ : σ ∈ PiNat.wordCylinder s
  ξ : Cardinal.Discrete κ
  b : Approximation
  hab : IsOneStepExtension a b
  γ : SigmaConfig C D φ ψ b.n σ
  hγb : γ.CompatibleWithApprox b
  hγZ : γ.CompatibleWithSet {x : X | (σ, x) ∈ Z_next}
  hnot : ¬ IsTerminalOn φ ψ b Z (PiNat.wordCylinder (s ++ [ξ]))

private lemma successorStepData_of_not_isTerminalOn (α : Ordinal.{v})
    {a : Approximation} {s : List (Cardinal.Discrete κ)} (hs : s.length = a.n)
    (hnot : ¬ IsTerminalOn φ ψ a
      (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1)) (PiNat.wordCylinder s)) :
    Nonempty (SuccessorStepData C D φ ψ
      (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1))
      (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α) a s) := by
  classical
  have hex_σ : ∃ σ ∈ PiNat.wordCylinder s,
      ¬ IsTerminalAt φ ψ a (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1)) σ := by
    by_contra! hall
    exact hnot hall
  obtain ⟨σ, hσs, hnotAt⟩ := hex_σ
  obtain ⟨b, γ, hab, hγb, hγB⟩ := exists_of_not_isTerminalAt hnotAt
  let ξ : Cardinal.Discrete κ := σ a.n
  have hsξ_len : (s ++ [ξ]).length = b.n := by
    rw [List.length_append, List.length_singleton, hs, hab.n_eq]
  have hσ_cyl : σ ∈ PiNat.wordCylinder (s ++ [ξ]) := by
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      exact PiNat.mem_wordCylinder_iff.mp hσs i hlt
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      simp [ξ, hs]
  refine ⟨⟨σ, hσs, ξ, b, hab, γ, hγb, hγB, fun hterm_b ↦ ?_⟩⟩
  let p : ApproxPair κ := ⟨b, ⟨s ++ [ξ], hsξ_len⟩⟩
  have hpS : p ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1) :=
    (mem_uniformS_succ_iff hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α p).mpr hterm_b
  set β := uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG p
    (exists_isTerminalOn_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hpS)
  have hβ_lt : β < α + 1 := uniformRho_lt_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hpS
  have hB_sub : uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1) ⊆
      uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β :=
    uniformB_antitone hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hβ_lt.le
  let x : X :=
    (φ ⟨(σ, γ.φMap ⟨TauCeti.canonicalWord b.n, TauCeti.length_canonicalWord b.n⟩),
      γ.mem_C _⟩).2
  have hx_mem_next : (σ, x) ∈ uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1) :=
    hγB ⟨TauCeti.canonicalWord b.n, TauCeti.length_canonicalWord b.n⟩
  have hx_loc : (σ, x) ∈
      localTerminalSet φ ψ (s ++ [ξ]) b
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG β) := by
    rw [mem_localTerminalSet_iff, mem_terminalSet_iff]
    exact ⟨⟨γ, hγb, fun u ↦ hB_sub (hγB u), rfl⟩, hσ_cyl⟩
  have hx_not : (σ, x) ∉ uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1) :=
    localTerminalSet_uniformRho_subset_compl_uniformB
      hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hpS hx_loc
  exact hx_not hx_mem_next

/-- **Successor non-terminality propagation**: if `s.length = a.n` and `a` is not
`B^{α + 1}`-terminal on `PiNat.wordCylinder s`, then there exist `ξ : Cardinal.Discrete κ` and a
one-step extension `b` of `a` that is not `B^α`-terminal on `PiNat.wordCylinder (s ++ [ξ])`. -/
theorem uniform_successors (α : Ordinal.{v})
    {a : Approximation} {s : List (Cardinal.Discrete κ)} (hs : s.length = a.n)
    (hnot : ¬ IsTerminalOn φ ψ a
      (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (α + 1)) (PiNat.wordCylinder s)) :
    ∃ (ξ : Cardinal.Discrete κ) (b : Approximation),
      IsOneStepExtension a b ∧
      ¬ IsTerminalOn φ ψ b
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α)
        (PiNat.wordCylinder (s ++ [ξ])) := by
  obtain ⟨st⟩ := successorStepData_of_not_isTerminalOn
    hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG α hs hnot
  exact ⟨st.ξ, st.b, st.hab, st.hnot⟩

/-- **Uniform fusion limit**: if `lam` is a stabilization stage (`S^{lam + 1} = S^{lam}`) and
`baseApprox` is not `B^{lam}`-terminal on `Set.univ`, then there exist
`σ : ℕ → Cardinal.Discrete κ` and a continuous digraph homomorphism `π : (ℕ → Bool) → X` from
`gZero` to `{p : X × X | (σ, p) ∈ G}`. -/
theorem uniform_fusion {lam : Ordinal.{v}}
    (hstab : uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1) =
      uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam)
    (hnot : ¬ IsTerminalOn φ ψ baseApprox
      (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam)
      (Set.univ : Set (ℕ → Cardinal.Discrete κ))) :
    ∃ (σ : ℕ → Cardinal.Discrete κ) (π : (ℕ → Bool) → X),
      Continuous π ∧ IsDigraphHom gZero {p : X × X | (σ, p) ∈ G} π := by
  classical
  have hBeq : uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1) =
      uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam :=
    uniformB_eq_succ_of_uniformS_eq hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG hstab
  let State : ℕ → Type v := fun n ↦
    {p : Approximation × List (Cardinal.Discrete κ) //
      p.1.n = n ∧ p.2.length = n ∧
      ¬ IsTerminalOn φ ψ p.1
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam)
        (PiNat.wordCylinder p.2)}
  let nextData : ∀ (n : ℕ) (st : State n),
      SuccessorStepData C D φ ψ
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG (lam + 1))
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam) st.1.1 st.1.2 :=
    fun n st ↦
      (successorStepData_of_not_isTerminalOn
        hC hD hφ_cont hφ_pp hψ_cont hψ_pp hG lam (st.2.2.1.trans st.2.1.symm)
        (by rw [hBeq]; exact st.2.2.2)).some
  let nextState : ∀ (n : ℕ) (st : State n), State (n + 1) := fun n st ↦
    ⟨((nextData n st).b, st.1.2 ++ [(nextData n st).ξ]),
      by rw [(nextData n st).hab.n_eq, st.2.1],
      by simp [st.2.2.1],
      (nextData n st).hnot⟩
  let st₀ : State 0 := ⟨(baseApprox, []), rfl, rfl, by rw [PiNat.wordCylinder_nil]; exact hnot⟩
  let chain : ∀ n : ℕ, State n := Nat.rec st₀ nextState
  let aSeq : ℕ → Approximation := fun n ↦ (chain n).1.1
  let sSeq : ℕ → List (Cardinal.Discrete κ) := fun n ↦ (chain n).1.2
  let σSeq : ℕ → (ℕ → Cardinal.Discrete κ) := fun n ↦ (nextData n (chain n)).σ
  let γSeq : ∀ n : ℕ, SigmaConfig C D φ ψ (aSeq (n + 1)).n (σSeq n) := fun n ↦
    (nextData n (chain n)).γ
  refine exists_continuous_hom_gZero_of_fusionChain
    hC hD hφ_cont hψ_cont hψ_pp hG aSeq sSeq σSeq γSeq
    (fun n ↦ (chain n).2.1)
    (fun n ↦ (nextData n (chain n)).hab)
    (fun n ↦ (chain n).2.2.1)
    (fun n ↦ List.prefix_append _ _)
    (fun n ↦ (nextData n (chain n)).hσ)
    (fun n ↦ (nextData n (chain n)).hγb)

end FixedParams

end UniformRecursion

/-! ### The Uniform $\mathbb{G}_0$ Dichotomy -/

section MainTheorem

private lemma terminalSet_baseApprox_eq {K X : Type*}
    {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} (hφ_pp : IsParameterPreserving φ)
    {ψ : D → (ℕ → K) × (X × X)} (Z : Set ((ℕ → K) × X)) :
    terminalSet φ ψ baseApprox Z = Z ∩ Set.range φ := by
  ext ⟨σ, x⟩
  rw [mem_terminalSet_iff, Set.mem_inter_iff, Set.mem_range]
  let u₀ : {u : List Bool // u.length = baseApprox.n} :=
    ⟨TauCeti.canonicalWord baseApprox.n, TauCeti.length_canonicalWord baseApprox.n⟩
  constructor
  · rintro ⟨γ, _, hγZ, hγval⟩
    have h0 : (σ, (φ ⟨(σ, γ.φMap u₀), γ.mem_C u₀⟩).2) ∈ Z := hγZ u₀
    have hxZ : (σ, x) ∈ Z := by
      rwa [hγval] at h0
    exact ⟨hxZ, ⟨(σ, γ.φMap u₀), γ.mem_C u₀⟩, Prod.ext (hφ_pp _) hγval⟩
  · rintro ⟨hxZ, ⟨⟨σ', β⟩, hCmem⟩, hφeq⟩
    have hσeq : σ' = σ := by
      have h1 := congrArg Prod.fst hφeq
      rwa [hφ_pp ⟨(σ', β), hCmem⟩] at h1
    have hCmem' : (σ, β) ∈ C := hσeq ▸ hCmem
    have hφeq' : φ ⟨(σ, β), hCmem'⟩ = (σ, x) := by
      have hsub : (⟨(σ, β), hCmem'⟩ : C) = ⟨(σ', β), hCmem⟩ :=
        Subtype.ext (Prod.ext hσeq.symm rfl)
      rw [hsub, hφeq]
    let γ : SigmaConfig C D φ ψ baseApprox.n σ :=
      { φMap := fun _ ↦ β
        ψMap := fun k ↦ Fin.elim0 k
        mem_C := fun _ ↦ hCmem'
        mem_D := fun k ↦ Fin.elim0 k
        edge_eq := fun k ↦ Fin.elim0 k }
    refine ⟨γ, SigmaConfig.compatibleWithApprox_of_self (fun u ↦ ?_) (fun k ↦ Fin.elim0 k),
      fun u ↦ ?_, ?_⟩
    · have hu_nil : (baseApprox.φ u).1 = [] :=
        List.length_eq_zero_iff.mp (baseApprox.φ u).2
      rw [hu_nil, PiNat.wordCylinder_nil]
      exact Set.mem_univ _
    · change (σ, (φ ⟨(σ, β), hCmem'⟩).2) ∈ Z
      rw [hφeq']
      exact hxZ
    · exact congrArg Prod.snd hφeq'

private lemma isQuasiBorelMap_comp_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {c : Y → ℕ} (hc : Descriptive.IsQuasiBorelMap c) :
    Descriptive.IsQuasiBorelMap (c ∘ f) := by
  rw [Descriptive.isQuasiBorelMap_nat_iff]
  intro n
  exact ((Descriptive.isQuasiBorelMap_nat_iff.mp hc n).preimage hf)

/-- **Uniform $\mathbb{G}_0$ dichotomy**: if `κ` is an infinite cardinal, `X` is Hausdorff, and
`G ⊆ (ℕ → Cardinal.Discrete κ) × (X × X)` has uniformly analytic sections, then exactly one of the
following holds (`Xor`):
1. There is a quasi-Borel map `c : (ℕ → Cardinal.Discrete κ) × X → ℕ` such that `fun x ↦ c (σ, x)`
   is a coloring of `{p : X × X | (σ, p) ∈ G}` for every `σ : ℕ → Cardinal.Discrete κ`.
2. There exist `σ : ℕ → Cardinal.Discrete κ` and a continuous digraph homomorphism
   `π : (ℕ → Bool) → X` from `gZero` to `{p : X × X | (σ, p) ∈ G}`.

Note: this generalizes the digraph case (`∀ σ, IsDigraph {p | (σ, p) ∈ G}`) since irreflexivity is
never needed for either branch or for mutual exclusivity. -/
theorem uniform_gZero_dichotomy
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {G : Set ((ℕ → Cardinal.Discrete κ) × (X × X))}
    (hG_ua : HasUniformlyAnalyticSections G) :
    Xor
      (∃ c : (ℕ → Cardinal.Discrete κ) × X → ℕ,
        Descriptive.IsQuasiBorelMap c ∧
        ∀ σ : ℕ → Cardinal.Discrete κ,
          IsColoring {p : X × X | (σ, p) ∈ G} (fun x ↦ c (σ, x)))
      (∃ (σ : ℕ → Cardinal.Discrete κ) (π : (ℕ → Bool) → X),
        Continuous π ∧ IsDigraphHom gZero {p : X × X | (σ, p) ∈ G} π) := by
  classical
  have hDisj : ¬ ((∃ c : (ℕ → Cardinal.Discrete κ) × X → ℕ,
        Descriptive.IsQuasiBorelMap c ∧
        ∀ σ : ℕ → Cardinal.Discrete κ,
          IsColoring {p : X × X | (σ, p) ∈ G} (fun x ↦ c (σ, x))) ∧
      (∃ (σ : ℕ → Cardinal.Discrete κ) (π : (ℕ → Bool) → X),
        Continuous π ∧ IsDigraphHom gZero {p : X × X | (σ, p) ∈ G} π)) := by
    rintro ⟨⟨c, hc_qb, hc_col⟩, ⟨σ, π, hπ_cont, hπ_hom⟩⟩
    refine not_exists_isQuasiBorelMap_isColoring_gZero
      ⟨fun b ↦ c (σ, π b), isQuasiBorelMap_comp_continuous (continuous_const.prodMk hπ_cont) hc_qb,
        isColoring_iff.mpr fun a b hab ↦ ?_⟩
    exact isColoring_iff.mp (hc_col σ) (isDigraphHom_iff.mp hπ_hom hab)
  have hEither :
      (∃ c : (ℕ → Cardinal.Discrete κ) × X → ℕ,
        Descriptive.IsQuasiBorelMap c ∧
        ∀ σ : ℕ → Cardinal.Discrete κ,
          IsColoring {p : X × X | (σ, p) ∈ G} (fun x ↦ c (σ, x))) ∨
      (∃ (σ : ℕ → Cardinal.Discrete κ) (π : (ℕ → Bool) → X),
        Continuous π ∧ IsDigraphHom gZero {p : X × X | (σ, p) ∈ G} π) := by
    let p₀ : (ℕ → Cardinal.Discrete κ) × (X × X) → (ℕ → Cardinal.Discrete κ) × X :=
      fun q ↦ (q.1, q.2.1)
    let p₁ : (ℕ → Cardinal.Discrete κ) × (X × X) → (ℕ → Cardinal.Discrete κ) × X :=
      fun q ↦ (q.1, q.2.2)
    have hp₀_cont : Continuous p₀ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hp₁_cont : Continuous p₁ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hV_ua : HasUniformlyAnalyticSections (p₀ '' G ∪ p₁ '' G) :=
      (hG_ua.image_of_continuousOn hp₀_cont.continuousOn fun _ _ ↦ rfl).union
        (hG_ua.image_of_continuousOn hp₁_cont.continuousOn fun _ _ ↦ rfl)
    obtain ⟨C, hC, φ, hφ_cont, hφ_pp, hφ_range⟩ := hasUniformlyAnalyticSections_iff.mp hV_ua
    obtain ⟨D, hD, ψ, hψ_cont, hψ_pp, hψ_range⟩ := hasUniformlyAnalyticSections_iff.mp hG_ua
    obtain ⟨lam, -, hstab⟩ :=
      exists_uniformStabilization hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range hκ
    by_cases hterm : IsTerminalOn φ ψ baseApprox
        (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam)
        (Set.univ : Set (ℕ → Cardinal.Discrete κ))
    · refine Or.inl ?_
      let B := uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam
      let pBase : ApproxPair κ := ⟨baseApprox, ⟨[], rfl⟩⟩
      have hpBase_succ : pBase ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range (lam + 1) :=
        (mem_uniformS_succ_iff hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam pBase).mpr
          (by change IsTerminalOn φ ψ baseApprox B (PiNat.wordCylinder []);
              rw [PiNat.wordCylinder_nil]; exact hterm)
      have hpBase : pBase ∈ uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam := by
        rwa [← hstab]
      set α₀ := uniformRho hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range pBase
        (exists_isTerminalOn_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range hpBase)
      have hα₀_lt : α₀ < lam :=
        uniformRho_lt_of_mem_uniformS hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range hpBase
      have hB_le : B ⊆ uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range α₀ :=
        uniformB_antitone hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range hα₀_lt.le
      have hAB_sub_Bcompl : terminalSet φ ψ baseApprox B ⊆ Bᶜ := by
        intro q hq
        have hq_loc : q ∈ localTerminalSet φ ψ [] baseApprox
            (uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range α₀) := by
          rw [mem_localTerminalSet_iff, mem_terminalSet_iff, PiNat.wordCylinder_nil]
          obtain ⟨γ, hγa, hγB, hγval⟩ := mem_terminalSet_iff.mp hq
          exact ⟨⟨γ, hγa, fun u ↦ hB_le (hγB u), hγval⟩, Set.mem_univ _⟩
        exact localTerminalSet_uniformRho_subset_compl_uniformB
          hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range hpBase hq_loc
      have hB_indep : IsSectionIndependent G B := by
        rw [isSectionIndependent_iff]
        intro σ x y hxB _ hGxy
        have hmem_V : (σ, x) ∈ Set.range φ := by
          rw [hφ_range]
          exact Or.inl ⟨(σ, (x, y)), hGxy, rfl⟩
        have hmem_term : (σ, x) ∈ terminalSet φ ψ baseApprox B := by
          rw [terminalSet_baseApprox_eq hφ_pp B]
          exact ⟨hxB, hmem_V⟩
        exact hAB_sub_Bcompl hmem_term hxB
      let _ : Encodable (Option Approximation) := Encodable.ofCountable (Option Approximation)
      let piece : Option Approximation → Set ((ℕ → Cardinal.Discrete κ) × X) := fun opt ↦
        match opt with
        | none => B
        | some a => uniformPiece hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam a
      let E : ℕ → Set ((ℕ → Cardinal.Discrete κ) × X) := fun n ↦
        match Encodable.decode (α := Option Approximation) n with
        | some opt => piece opt
        | none => ∅
      have hE_qb : ∀ n : ℕ, Descriptive.IsQuasiBorel (E n) := by
        intro n
        dsimp only [E]
        cases Encodable.decode (α := Option Approximation) n with
        | none => exact Descriptive.isQuasiBorel_empty
        | some opt =>
          cases opt with
          | none => exact isQuasiBorel_uniformB hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam
          | some a =>
            exact isQuasiBorel_uniformPiece hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam a
      have hE_indep : ∀ n : ℕ, IsSectionIndependent G (E n) := by
        intro n
        dsimp only [E]
        cases Encodable.decode (α := Option Approximation) n with
        | none =>
          intro _ _ _ hmem _
          exact False.elim hmem
        | some opt =>
          cases opt with
          | none => exact hB_indep
          | some a =>
            exact isSectionIndependent_uniformPiece
              hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range lam a
      have hE_cov : (⋃ n : ℕ, E n) = Set.univ := by
        ext q
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hqB : q ∈ B
        · refine ⟨Encodable.encode (none : Option Approximation), ?_⟩
          dsimp only [E]
          rw [Encodable.encodek]
          exact hqB
        · have hqBc : q ∈ Bᶜ := hqB
          rw [uniformB_compl_eq_iUnion_uniformPiece] at hqBc
          obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp hqBc
          refine ⟨Encodable.encode (some a : Option Approximation), ?_⟩
          dsimp only [E]
          rw [Encodable.encodek]
          exact hqa
      obtain ⟨c, hc_qb, hc_mem⟩ :=
        Descriptive.exists_isQuasiBorelMap_nat_of_iUnion_eq_univ hE_qb hE_cov
      refine ⟨c, hc_qb, fun σ ↦ isColoring_iff.mpr fun x y hxy heq ↦ ?_⟩
      have hxE : (σ, x) ∈ E (c (σ, x)) := hc_mem (σ, x)
      have hyE : (σ, y) ∈ E (c (σ, x)) := heq ▸ hc_mem (σ, y)
      exact hE_indep (c (σ, x)) hxE hyE hxy
    · exact Or.inr (uniform_fusion hC hD hφ_cont hφ_pp hψ_cont hψ_pp hψ_range hstab hterm)
  rcases hEither with h1 | h2
  · exact Or.inl ⟨h1, fun h2 ↦ hDisj ⟨h1, h2⟩⟩
  · exact Or.inr ⟨h2, fun h1 ↦ hDisj ⟨h1, h2⟩⟩

/-! ### Intended-Domain Non-Vacuity Witnesses -/

private lemma isKappaSouslin_nat_cantor :
    Descriptive.IsKappaSouslin ℕ (Set.univ : Set (ℕ → Bool)) := by
  let f : ↑(Set.univ : Set (ℕ → ℕ)) → (ℕ → Bool) := fun α i ↦ decide (α.1 i = 1)
  have hf_cont : Continuous f :=
    continuous_pi fun i ↦
      (continuous_of_discreteTopology (f := fun n : ℕ ↦ decide (n = 1))).comp
        ((continuous_apply i).comp continuous_subtype_val)
  refine (Descriptive.isKappaSouslin_iff ℕ).mpr ⟨Set.univ, isClosed_univ, f, hf_cont, ?_⟩
  ext x
  simp only [Set.mem_range, Subtype.exists, Set.mem_univ, exists_true_left, iff_true]
  refine ⟨fun i ↦ if x i then 1 else 0, ?_⟩
  ext i
  cases hxi : x i <;> simp [f, hxi]

private lemma isKappaSouslin_nat_cantor_prod :
    Descriptive.IsKappaSouslin ℕ (Set.univ : Set ((ℕ → Bool) × (ℕ → Bool))) := by
  obtain ⟨C, hC, f, hf_cont, hf_range⟩ :=
    (Descriptive.isKappaSouslin_iff ℕ).mp isKappaSouslin_nat_cantor
  have hsurj : Function.Surjective f := Set.range_eq_univ.mp hf_range
  let π₁ : (ℕ → ℕ) → (ℕ → ℕ) := fun α ↦ (Descriptive.baireProdHomeomorph.symm α).1
  let π₂ : (ℕ → ℕ) → (ℕ → ℕ) := fun α ↦ (Descriptive.baireProdHomeomorph.symm α).2
  have hπ₁ : Continuous π₁ := continuous_fst.comp Descriptive.baireProdHomeomorph.symm.continuous
  have hπ₂ : Continuous π₂ := continuous_snd.comp Descriptive.baireProdHomeomorph.symm.continuous
  let D : Set (ℕ → ℕ) := π₁ ⁻¹' C ∩ π₂ ⁻¹' C
  have hD : IsClosed D := (hC.preimage hπ₁).inter (hC.preimage hπ₂)
  let g : D → (ℕ → Bool) × (ℕ → Bool) := fun α ↦
    (f ⟨π₁ α.1, α.2.1⟩, f ⟨π₂ α.1, α.2.2⟩)
  have hg_cont : Continuous g :=
    (hf_cont.comp ((hπ₁.comp continuous_subtype_val).subtype_mk _)).prodMk
      (hf_cont.comp ((hπ₂.comp continuous_subtype_val).subtype_mk _))
  refine (Descriptive.isKappaSouslin_iff ℕ).mpr ⟨D, hD, g, hg_cont, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_range, Subtype.exists, Set.mem_univ, iff_true]
  obtain ⟨⟨α₁, hα₁⟩, rfl⟩ := hsurj x
  obtain ⟨⟨α₂, hα₂⟩, rfl⟩ := hsurj y
  let α : ℕ → ℕ := Descriptive.baireProdHomeomorph (α₁, α₂)
  have hπ₁_eq : π₁ α = α₁ := by simp [π₁, α]
  have hπ₂_eq : π₂ α = α₂ := by simp [π₂, α]
  have hαD : α ∈ D :=
    ⟨by rw [Set.mem_preimage, hπ₁_eq]; exact hα₁,
     by rw [Set.mem_preimage, hπ₂_eq]; exact hα₂⟩
  refine ⟨α, hαD, ?_⟩
  have hs₁ : (⟨π₁ α, hαD.1⟩ : C) = ⟨α₁, hα₁⟩ := Subtype.ext hπ₁_eq
  have hs₂ : (⟨π₂ α, hαD.2⟩ : C) = ⟨α₂, hα₂⟩ := Subtype.ext hπ₂_eq
  dsimp only [g]
  rw [hs₁, hs₂]

private lemma gZero_hasUniformlyAnalyticSections_cyl
    (a₀ : Cardinal.Discrete (Cardinal.aleph.{0} 1)) :
    HasUniformlyAnalyticSections
      (PiNat.wordCylinder [a₀] ×ˢ gZero :
        Set ((ℕ → Cardinal.Discrete (Cardinal.aleph.{0} 1)) ×
          ((ℕ → Bool) × (ℕ → Bool)))) := by
  let K := Cardinal.Discrete (Cardinal.aleph.{0} 1)
  have hPi_univ :
      HasUniformlyAnalyticSections
        (PiNat.wordCylinder [a₀] ×ˢ (Set.univ : Set (ℕ → Bool))) :=
    hasUniformlyAnalyticSections_of_isClosed_prod_univ isKappaSouslin_nat_cantor
      (PiNat.isClosed_wordCylinder [a₀])
  let g : ℕ → ((ℕ → K) × (ℕ → Bool)) → (ℕ → K) × ((ℕ → Bool) × (ℕ → Bool)) :=
    fun n p ↦
      (p.1,
        PiNat.prependWord (TauCeti.canonicalWord n ++ [false]) p.2,
        PiNat.prependWord (TauCeti.canonicalWord n ++ [true]) p.2)
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    continuous_fst.prodMk
      (((PiNat.continuous_prependWord _).comp continuous_snd).prodMk
        ((PiNat.continuous_prependWord _).comp continuous_snd))
  have hEq :
      PiNat.wordCylinder [a₀] ×ˢ gZero =
        ⋃ n : ℕ, g n '' (PiNat.wordCylinder [a₀] ×ˢ (Set.univ : Set (ℕ → Bool))) := by
    ext ⟨σ, x, y⟩
    simp only [Set.mem_prod, mem_gZero_iff, Set.mem_iUnion, Set.mem_image, Set.mem_univ,
      and_true, Prod.exists, g]
    constructor
    · rintro ⟨hσ, n, c, rfl, rfl⟩
      exact ⟨n, σ, c, hσ, rfl⟩
    · rintro ⟨n, σ', c, hσ', hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hxy⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact ⟨hσ', n, c, rfl, rfl⟩
  rw [hEq]
  refine HasUniformlyAnalyticSections.iUnion_nat fun n ↦
    hPi_univ.image_of_continuousOn (hg_cont n).continuousOn fun _ _ ↦ rfl

/-- Intended-domain non-vacuity witness for `uniform_gZero_dichotomy` at the uncountable
cardinal `κ = ℵ₁` on `X = ℕ → Bool`: both alternatives of the `Xor` conclusion are realized by
explicit non-degenerate digraphs with uniformly analytic sections. -/
theorem uniform_gZero_dichotomy_witnesses :
    (∃ (G₁ : Set ((ℕ → Cardinal.Discrete (Cardinal.aleph.{0} 1)) ×
          ((ℕ → Bool) × (ℕ → Bool)))),
        HasUniformlyAnalyticSections G₁ ∧
        (∀ σ, IsDigraph {p | (σ, p) ∈ G₁}) ∧
        G₁.Nonempty ∧
        (∃ c : (ℕ → Cardinal.Discrete (Cardinal.aleph.{0} 1)) × (ℕ → Bool) → ℕ,
          Descriptive.IsQuasiBorelMap c ∧
          ∀ σ, IsColoring {p | (σ, p) ∈ G₁} (fun x ↦ c (σ, x))) ∧
        ¬ (∃ (σ : ℕ → Cardinal.Discrete (Cardinal.aleph.{0} 1))
            (π : (ℕ → Bool) → (ℕ → Bool)),
          Continuous π ∧ IsDigraphHom gZero {p | (σ, p) ∈ G₁} π)) ∧
    (∃ (G₂ : Set ((ℕ → Cardinal.Discrete (Cardinal.aleph.{0} 1)) ×
          ((ℕ → Bool) × (ℕ → Bool)))),
        HasUniformlyAnalyticSections G₂ ∧
        (∀ σ, IsDigraph {p | (σ, p) ∈ G₂}) ∧
        G₂.Nonempty ∧
        (∃ (σ : ℕ → Cardinal.Discrete (Cardinal.aleph.{0} 1))
            (π : (ℕ → Bool) → (ℕ → Bool)),
          Continuous π ∧ IsDigraphHom gZero {p | (σ, p) ∈ G₂} π) ∧
        ¬ (∃ c : (ℕ → Cardinal.Discrete (Cardinal.aleph.{0} 1)) × (ℕ → Bool) → ℕ,
          Descriptive.IsQuasiBorelMap c ∧
          ∀ σ, IsColoring {p | (σ, p) ∈ G₂} (fun x ↦ c (σ, x)))) := by
  let κ : Cardinal.{0} := Cardinal.aleph.{0} 1
  let K := Cardinal.Discrete κ
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_aleph 1
  let a₀ : K := (Cardinal.nonempty_discrete_of_pos (Cardinal.aleph0_pos.trans_le hκ)).some
  let F₁ : Set (ℕ → K) := {σ : ℕ → K | σ 0 = σ 1}
  have hF₁ : IsClosed F₁ := isClosed_eq (continuous_apply 0) (continuous_apply 1)
  let H₁ : Set ((ℕ → K) × ((ℕ → Bool) × (ℕ → Bool))) :=
    (fun q : (ℕ → K) × ((ℕ → Bool) × (ℕ → Bool)) ↦ (q.2.1 0, q.2.2 0)) ⁻¹'
      {p : Bool × Bool | p.1 ≠ p.2}
  have hH₁ : IsClosed H₁ :=
    (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage
      (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)))
  let G₁ : Set ((ℕ → K) × ((ℕ → Bool) × (ℕ → Bool))) :=
    (F₁ ×ˢ (Set.univ : Set ((ℕ → Bool) × (ℕ → Bool)))) ∩ H₁
  have hG₁_ua : HasUniformlyAnalyticSections G₁ :=
    (hasUniformlyAnalyticSections_of_isClosed_prod_univ isKappaSouslin_nat_cantor_prod
      hF₁).inter_isQuasiBorel hH₁.isQuasiBorel
  have hG₁_digraph : ∀ σ, IsDigraph {p | (σ, p) ∈ G₁} := fun σ x hx ↦ hx.2 rfl
  have hG₁_ne : G₁.Nonempty :=
    ⟨(fun _ ↦ a₀, fun _ ↦ false, fun _ ↦ true), ⟨⟨rfl, trivial⟩, Bool.false_ne_true⟩⟩
  have hDich₁ := uniform_gZero_dichotomy hκ hG₁_ua
  have hCol₁ : ∃ c : (ℕ → K) × (ℕ → Bool) → ℕ,
      Descriptive.IsQuasiBorelMap c ∧
      ∀ σ, IsColoring {p | (σ, p) ∈ G₁} (fun x ↦ c (σ, x)) := by
    let c : (ℕ → K) × (ℕ → Bool) → ℕ := (fun b : Bool ↦ if b then 1 else 0) ∘ fun p ↦ p.2 0
    have hc_cont : Continuous c :=
      continuous_of_discreteTopology.comp ((continuous_apply 0).comp continuous_snd)
    refine ⟨c, hc_cont.isQuasiBorelMap, fun σ ↦ isColoring_iff.mpr fun x y hxy ↦ ?_⟩
    have hne : x 0 ≠ y 0 := hxy.2
    cases hx : x 0 <;> cases hy : y 0 <;> simp [c, hx, hy] at hne ⊢
  have hNotHom₁ : ¬ (∃ (σ : ℕ → K) (π : (ℕ → Bool) → (ℕ → Bool)),
      Continuous π ∧ IsDigraphHom gZero {p | (σ, p) ∈ G₁} π) := by
    rcases hDich₁ with ⟨_, hNotHom⟩ | ⟨_, hNotCol⟩
    · exact hNotHom
    · exact False.elim (hNotCol hCol₁)
  let G₂ : Set ((ℕ → K) × ((ℕ → Bool) × (ℕ → Bool))) := PiNat.wordCylinder [a₀] ×ˢ gZero
  have hG₂_ua : HasUniformlyAnalyticSections G₂ := gZero_hasUniformlyAnalyticSections_cyl a₀
  have hG₂_digraph : ∀ σ, IsDigraph {p | (σ, p) ∈ G₂} := fun σ x hx ↦ isDigraph_gZero x hx.2
  have hG₂_ne : G₂.Nonempty := by
    refine ⟨(fun _ ↦ a₀, PiNat.prependWord (TauCeti.canonicalWord 0 ++ [false]) (fun _ ↦ false),
      PiNat.prependWord (TauCeti.canonicalWord 0 ++ [true]) (fun _ ↦ false)), ?_, ?_⟩
    · rw [PiNat.mem_wordCylinder_iff]
      intro i hi
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      rfl
    · rw [mem_gZero_iff]
      exact ⟨0, fun _ ↦ false, rfl, rfl⟩
  have hDich₂ := uniform_gZero_dichotomy hκ hG₂_ua
  have hHom₂ : ∃ (σ : ℕ → K) (π : (ℕ → Bool) → (ℕ → Bool)),
      Continuous π ∧ IsDigraphHom gZero {p | (σ, p) ∈ G₂} π := by
    refine ⟨fun _ ↦ a₀, id, continuous_id, isDigraphHom_iff.mpr fun x y hxy ↦ ⟨?_, hxy⟩⟩
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    rfl
  have hNotCol₂ : ¬ (∃ c : (ℕ → K) × (ℕ → Bool) → ℕ,
      Descriptive.IsQuasiBorelMap c ∧
      ∀ σ, IsColoring {p | (σ, p) ∈ G₂} (fun x ↦ c (σ, x))) := by
    rcases hDich₂ with ⟨_, hNotHom⟩ | ⟨_, hNotCol⟩
    · exact False.elim (hNotHom hHom₂)
    · exact hNotCol
  exact ⟨⟨G₁, hG₁_ua, hG₁_digraph, hG₁_ne, hCol₁, hNotHom₁⟩,
    ⟨G₂, hG₂_ua, hG₂_digraph, hG₂_ne, hHom₂, hNotCol₂⟩⟩

end MainTheorem

end Papers.arxiv_2610_25587

end
