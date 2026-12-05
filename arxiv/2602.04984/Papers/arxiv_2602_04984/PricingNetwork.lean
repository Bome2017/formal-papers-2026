module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Network.ShortestAugmentation
public import Papers.arxiv_2602_04984.MasterProblem
public import Papers.arxiv_2602_04984.PricingPolyhedron

import Mathlib.Tactic.Linarith

/-!
# RMP Dual, Auxiliary Pricing Network, Two-Stage Pricing, and Branching

Formalizes the remainder of Section 3.1.2 (RMP dual feasibility, weak duality, pricing separation
equivalence, the Barahona-Jensen auxiliary pricing network, the two-stage pricing procedure, and
Figure 2) and Section 3.1.3 (branching scheme and branching pricing network) of Ciccarelli,
Furini, Hojny, and Lübbecke (`arXiv:2602.04984v2`) under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_04984

section RMPDual
variable {V : Type*}

/-- Dual feasibility predicate for the restricted master problem (RMP) over column family
`Sbar` and edge-covering cliques `C'`. -/
def IsRMPDualFeasible [DecidableEq V] (Sbar C' : Finset (Finset V)) (c : V → ℝ)
    (sigma : ℝ) (mu : V → ℝ) (pi : Finset V → ℝ) : Prop :=
  0 ≤ sigma ∧ (∀ v : V, 0 ≤ mu v) ∧ (∀ v : V, mu v ≤ c v) ∧ (∀ C ∈ C', 0 ≤ pi C) ∧
    (∀ S ∈ Sbar, sigma + pricingObj mu pi C' S ≤ 0)
lemma isRMPDualFeasible_def [DecidableEq V] (Sbar C' : Finset (Finset V)) (c : V → ℝ)
    (sigma : ℝ) (mu : V → ℝ) (pi : Finset V → ℝ) :
    IsRMPDualFeasible Sbar C' c sigma mu pi = (0 ≤ sigma ∧ (∀ v : V, 0 ≤ mu v) ∧
      (∀ v : V, mu v ≤ c v) ∧ (∀ C ∈ C', 0 ≤ pi C) ∧
      (∀ S ∈ Sbar, sigma + pricingObj mu pi C' S ≤ 0)) := by rfl
@[simp, grind =] lemma isRMPDualFeasible_iff [DecidableEq V] {Sbar C' : Finset (Finset V)}
    {c : V → ℝ} {sigma : ℝ} {mu : V → ℝ} {pi : Finset V → ℝ} :
    IsRMPDualFeasible Sbar C' c sigma mu pi ↔ 0 ≤ sigma ∧ (∀ v : V, 0 ≤ mu v) ∧
      (∀ v : V, mu v ≤ c v) ∧ (∀ C ∈ C', 0 ≤ pi C) ∧
      (∀ S ∈ Sbar, sigma + pricingObj mu pi C' S ≤ 0) := by rfl

/-- Objective function `k * σ + ∑ v, μ_v - ∑ C ∈ C', π_C` of the RMP dual. -/
def rmpDualObj [Fintype V] (C' : Finset (Finset V)) (k : ℕ) (sigma : ℝ) (mu : V → ℝ)
    (pi : Finset V → ℝ) : ℝ := (k : ℝ) * sigma + (∑ v : V, mu v) - ∑ C ∈ C', pi C
lemma rmpDualObj_def [Fintype V] (C' : Finset (Finset V)) (k : ℕ) (sigma : ℝ) (mu : V → ℝ)
    (pi : Finset V → ℝ) : rmpDualObj C' k sigma mu pi =
      (k : ℝ) * sigma + (∑ v : V, mu v) - ∑ C ∈ C', pi C := by rfl

/-- Weak duality between `IsRMPLPFeasible` and `IsRMPDualFeasible`. -/
theorem rmp_weak_duality [Fintype V] [DecidableEq V] {Sbar C' : Finset (Finset V)} {k : ℕ}
    {c x : V → ℝ} {lam : Finset V → ℝ} {sigma : ℝ} {mu : V → ℝ} {pi : Finset V → ℝ}
    (hprim : IsRMPLPFeasible Sbar C' k x lam)
    (hdual : IsRMPDualFeasible Sbar C' c sigma mu pi) :
    rmpDualObj C' k sigma mu pi ≤ ∑ v : V, c v * x v := by
  rw [isRMPLPFeasible_def] at hprim; rw [isRMPDualFeasible_iff] at hdual
  obtain ⟨_, hx_nn, hl_nn, hcard, hv_ge, hC_le⟩ := hprim
  obtain ⟨hsigma, hmu_nn, hmu_le, hpi_nn, hS_le⟩ := hdual
  have h1 : (k : ℝ) * sigma ≤ ∑ S ∈ Sbar, sigma * lam S := by
    calc (k : ℝ) * sigma ≤ (∑ S ∈ Sbar, lam S) * sigma := mul_le_mul_of_nonneg_right hcard hsigma
      _ = ∑ S ∈ Sbar, sigma * lam S := by rw [Finset.sum_mul]; simp_rw [mul_comm _ sigma]
  have hswap₁ : ∑ v : V, mu v * (∑ S ∈ Sbar ∩ vertexSubsets v, lam S) =
      ∑ S ∈ Sbar, (∑ v ∈ S, mu v) * lam S := by
    have hsub : ∀ v : V, Sbar ∩ vertexSubsets v = Sbar.filter (v ∈ ·) := fun v ↦ by ext S; simp
    simp_rw [hsub, Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [← Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  have h2 : ∑ v : V, mu v ≤ ∑ v : V, mu v * x v + ∑ S ∈ Sbar, (∑ v ∈ S, mu v) * lam S := by
    have hstep := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
      le_mul_of_one_le_right (hmu_nn v) (hv_ge v)
    calc ∑ v : V, mu v ≤ ∑ v : V, mu v * (∑ S ∈ Sbar ∩ vertexSubsets v, lam S + x v) := hstep
      _ = ∑ v : V, mu v * x v + ∑ v : V, mu v * (∑ S ∈ Sbar ∩ vertexSubsets v, lam S) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; ring
      _ = ∑ v : V, mu v * x v + ∑ S ∈ Sbar, (∑ v ∈ S, mu v) * lam S := by rw [hswap₁]
  have hswap₂ : ∑ S ∈ Sbar, (∑ C ∈ C'.filter (fun C ↦ (S ∩ C).Nonempty), pi C) * lam S =
      ∑ C ∈ C', pi C * (∑ S ∈ Sbar ∩ intersectingSubsets C, lam S) := by
    have hsub : ∀ C : Finset V, Sbar ∩ intersectingSubsets C =
        Sbar.filter fun S ↦ (S ∩ C).Nonempty := fun C ↦ by
      ext S; simp only [Finset.mem_inter, mem_intersectingSubsets_iff, Finset.mem_filter]
      exact ⟨fun ⟨hS, _, hw⟩ ↦ ⟨hS, hw⟩,
        fun ⟨hS, w, hw⟩ ↦ ⟨hS, ⟨w, (Finset.mem_inter.mp hw).1⟩, w, hw⟩⟩
    simp_rw [Finset.sum_mul, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_; rw [hsub C, Finset.mul_sum, Finset.sum_filter]
  have h3 : ∑ S ∈ Sbar, (∑ C ∈ C'.filter (fun C ↦ (S ∩ C).Nonempty), pi C) * lam S ≤
      ∑ C ∈ C', pi C :=
    hswap₂ ▸ Finset.sum_le_sum fun C hC ↦ mul_le_of_le_one_right (hpi_nn C hC) (hC_le C hC)
  have hpricing : ∑ S ∈ Sbar, (sigma + pricingObj mu pi C' S) * lam S ≤ 0 :=
    Finset.sum_nonpos fun S hS ↦ mul_nonpos_of_nonpos_of_nonneg (hS_le S hS) (hl_nn S hS)
  have hcx : ∑ v : V, mu v * x v ≤ ∑ v : V, c v * x v :=
    Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hmu_le v) (hx_nn v)
  have hcomb : ∑ S ∈ Sbar, sigma * lam S + ∑ S ∈ Sbar, (∑ v ∈ S, mu v) * lam S -
      ∑ S ∈ Sbar, (∑ C ∈ C'.filter (fun C ↦ (S ∩ C).Nonempty), pi C) * lam S =
      ∑ S ∈ Sbar, (sigma + pricingObj mu pi C' S) * lam S := by
    simp only [pricingObj_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [rmpDualObj_def]; linarith

/-- Separation of dual constraints associated with `λ_S` reduces to testing whether some
nonempty subset `S` has `pricingObj mu pi C' S > -σ`. -/
theorem exists_violated_dual_iff [Fintype V] [DecidableEq V] {Sbar C' : Finset (Finset V)}
    {sigma : ℝ} {mu : V → ℝ} {pi : Finset V → ℝ}
    (hdual : ∀ S ∈ Sbar, sigma + pricingObj mu pi C' S ≤ 0) :
    (∃ S ∈ nonemptySubsets V, S ∉ Sbar ∧ 0 < sigma + pricingObj mu pi C' S) ↔
      ∃ S ∈ nonemptySubsets V, -sigma < pricingObj mu pi C' S :=
  ⟨fun ⟨S, hS, _, hpos⟩ ↦ ⟨S, hS, by linarith⟩,
   fun ⟨S, hS, hgt⟩ ↦ ⟨S, hS, fun hmem ↦ by linarith [hdual S hmem], by linarith⟩⟩

end RMPDual

section PricingNetwork
variable {V : Type*}

/-- Vertices of the Barahona-Jensen auxiliary pricing network `𝒩`: source `s`, sink `t`,
graph vertices `v ∈ V`, and cliques `C ∈ C'`. -/
inductive PricingNode (V : Type*) (C' : Finset (Finset V))
  /-- Source node `s` of the auxiliary pricing network. -/
  | source : PricingNode V C'
  /-- Sink node `t` of the auxiliary pricing network. -/
  | sink : PricingNode V C'
  /-- Node corresponding to graph vertex `v ∈ V`. -/
  | vertex (v : V) : PricingNode V C'
  /-- Node corresponding to clique `C ∈ C'`. -/
  | clique (C : C') : PricingNode V C'

lemma pricingNode_source_ne_sink {V : Type*} {C' : Finset (Finset V)} :
    (PricingNode.source : PricingNode V C') ≠ .sink := by intro h; cases h

/-- Equivalence between `PricingNode V C'` and `Unit ⊕ Unit ⊕ V ⊕ C'`. -/
def pricingNodeEquiv (V : Type*) (C' : Finset (Finset V)) :
    PricingNode V C' ≃ Unit ⊕ Unit ⊕ V ⊕ C' where
  toFun | .source => .inl () | .sink => .inr (.inl ()) | .vertex v => .inr (.inr (.inl v))
        | .clique C => .inr (.inr (.inr C))
  invFun | .inl () => .source | .inr (.inl ()) => .sink | .inr (.inr (.inl v)) => .vertex v
         | .inr (.inr (.inr C)) => .clique C
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | v | C <;> rfl
lemma pricingNodeEquiv_def (V : Type*) (C' : Finset (Finset V)) : pricingNodeEquiv V C' =
    { toFun := fun u ↦ match u with
        | .source => .inl () | .sink => .inr (.inl ())
        | .vertex v => .inr (.inr (.inl v)) | .clique C => .inr (.inr (.inr C))
      invFun := fun x ↦ match x with
        | .inl () => .source | .inr (.inl ()) => .sink
        | .inr (.inr (.inl v)) => .vertex v | .inr (.inr (.inr C)) => .clique C
      left_inv := fun u ↦ by cases u <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ | v | C <;> rfl } := by rfl
@[simp, grind =] lemma pricingNodeEquiv_source (V : Type*) (C' : Finset (Finset V)) :
    pricingNodeEquiv V C' .source = .inl () := by rfl
@[simp, grind =] lemma pricingNodeEquiv_sink (V : Type*) (C' : Finset (Finset V)) :
    pricingNodeEquiv V C' .sink = .inr (.inl ()) := by rfl
@[simp, grind =] lemma pricingNodeEquiv_vertex (V : Type*) (C' : Finset (Finset V)) (v : V) :
    pricingNodeEquiv V C' (.vertex v) = .inr (.inr (.inl v)) := by rfl
@[simp, grind =] lemma pricingNodeEquiv_clique (V : Type*) (C' : Finset (Finset V)) (C : C') :
    pricingNodeEquiv V C' (.clique C) = .inr (.inr (.inr C)) := by rfl
@[simp, grind =] lemma pricingNodeEquiv_symm_inl (V : Type*) (C' : Finset (Finset V)) :
    (pricingNodeEquiv V C').symm (.inl ()) = .source := by rfl
@[simp, grind =] lemma pricingNodeEquiv_symm_inr_inl (V : Type*) (C' : Finset (Finset V)) :
    (pricingNodeEquiv V C').symm (.inr (.inl ())) = .sink := by rfl
@[simp, grind =] lemma pricingNodeEquiv_symm_inr_inr_inl (V : Type*) (C' : Finset (Finset V))
    (v : V) : (pricingNodeEquiv V C').symm (.inr (.inr (.inl v))) = .vertex v := by rfl
@[simp, grind =] lemma pricingNodeEquiv_symm_inr_inr_inr (V : Type*) (C' : Finset (Finset V))
    (C : C') : (pricingNodeEquiv V C').symm (.inr (.inr (.inr C))) = .clique C := by rfl

/-- Decidable equality on `PricingNode V C'`. -/
instance instDecidableEqPricingNode [DecidableEq V] {C' : Finset (Finset V)} :
    DecidableEq (PricingNode V C') := (pricingNodeEquiv V C').injective.decidableEq
/-- `Fintype` instance on `PricingNode V C'`. -/
instance instFintypePricingNode [Fintype V] {C' : Finset (Finset V)} :
    Fintype (PricingNode V C') :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ V ⊕ C') (pricingNodeEquiv V C').symm

private lemma sum_pricingNode [Fintype V] {C' : Finset (Finset V)} (f : PricingNode V C' → ℝ) :
    ∑ u : PricingNode V C', f u =
      f .source + f .sink + (∑ v : V, f (.vertex v)) + ∑ C : C', f (.clique C) := by
  rw [← Equiv.sum_comp (pricingNodeEquiv V C').symm f]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
    pricingNodeEquiv_symm_inl, pricingNodeEquiv_symm_inr_inl, pricingNodeEquiv_symm_inr_inr_inl,
    pricingNodeEquiv_symm_inr_inr_inr]
  ring

/-- Arc family of the Barahona-Jensen auxiliary pricing network `𝒩`:
`s → v` (`PUnit`), `C → t` (`PUnit`), and `v → C` for `v ∈ C` (`PLift (v ∈ C.1)`). -/
@[expose] def PricingArrow (V : Type*) (C' : Finset (Finset V)) :
    PricingNode V C' → PricingNode V C' → Type
  | .source, .vertex _ => PUnit | .clique _, .sink => PUnit
  | .vertex v, .clique C => PLift (v ∈ C.1) | _, _ => PEmpty

/-- `Fintype` instance on `PricingArrow V C' u w`. -/
instance instFintypePricingArrow [DecidableEq V] {C' : Finset (Finset V)} :
    ∀ u w : PricingNode V C', Fintype (PricingArrow V C' u w)
  | .source, .vertex _ => inferInstanceAs (Fintype PUnit)
  | .clique _, .sink => inferInstanceAs (Fintype PUnit)
  | .vertex v, .clique C => inferInstanceAs (Fintype (PLift (v ∈ C.1)))
  | .source, .source | .source, .sink | .source, .clique _ | .sink, .source | .sink, .sink
  | .sink, .vertex _ | .sink, .clique _ | .vertex _, .source | .vertex _, .sink
  | .vertex _, .vertex _ | .clique _, .source | .clique _, .vertex _ | .clique _, .clique _ =>
    inferInstanceAs (Fintype PEmpty)

/-- Finite big-M surrogate `1 + ∑ v, μ_v + ∑ C ∈ C', π_C` for infinite-capacity arcs in `𝒩`. -/
def pricingBigM [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V)) : ℝ :=
  1 + (∑ v : V, mu v) + ∑ C ∈ C', pi C
lemma pricingBigM_def [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V)) :
    pricingBigM mu pi C' = 1 + (∑ v : V, mu v) + ∑ C ∈ C', pi C := by rfl
lemma sum_lt_pricingBigM [Fintype V] {mu : V → ℝ} {pi : Finset V → ℝ} {C' : Finset (Finset V)}
    (hpi : ∀ C ∈ C', 0 ≤ pi C) : ∑ v : V, mu v < pricingBigM mu pi C' := by
  rw [pricingBigM_def]; linarith [Finset.sum_nonneg hpi]

/-- Capacity assignment on `PricingArrow V C'`: `μ_v` on `(s, v)`, `π_C` on `(C, t)`, and
`pricingBigM` on `(v, C)` for `v ∈ C`. -/
def pricingCap [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V)) :
    TauCeti.Assignment (PricingArrow V C') ℝ
  | .source, .vertex v, _ => mu v | .clique C, .sink, _ => pi C.1
  | .vertex _, .clique _, _ => pricingBigM mu pi C'
  | .source, .source, e | .source, .sink, e | .source, .clique _, e | .sink, .source, e
  | .sink, .sink, e | .sink, .vertex _, e | .sink, .clique _, e | .vertex _, .source, e
  | .vertex _, .sink, e | .vertex _, .vertex _, e | .clique _, .source, e
  | .clique _, .vertex _, e | .clique _, .clique _, e => PEmpty.elim e
lemma pricingCap_def [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V)) :
    pricingCap mu pi C' = (fun u w (e : PricingArrow V C' u w) ↦ match u, w, e with
      | .source, .vertex v, _ => mu v | .clique C, .sink, _ => pi C.1
      | .vertex _, .clique _, _ => pricingBigM mu pi C'
      | .source, .source, e | .source, .sink, e | .source, .clique _, e | .sink, .source, e
      | .sink, .sink, e | .sink, .vertex _, e | .sink, .clique _, e | .vertex _, .source, e
      | .vertex _, .sink, e | .vertex _, .vertex _, e | .clique _, .source, e
      | .clique _, .vertex _, e | .clique _, .clique _, e => PEmpty.elim e) := by rfl
@[simp, grind =] lemma pricingCap_source_vertex [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ)
    (C' : Finset (Finset V)) (v : V) (e : PricingArrow V C' .source (.vertex v)) :
    pricingCap mu pi C' e = mu v := by rfl
@[simp, grind =] lemma pricingCap_clique_sink [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ)
    (C' : Finset (Finset V)) (C : C') (e : PricingArrow V C' (.clique C) .sink) :
    pricingCap mu pi C' e = pi C.1 := by rfl
@[simp, grind =] lemma pricingCap_vertex_clique [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ)
    (C' : Finset (Finset V)) (v : V) (C : C')
    (e : PricingArrow V C' (.vertex v) (.clique C)) :
    pricingCap mu pi C' e = pricingBigM mu pi C' := by rfl

lemma pricingCap_nonneg [Fintype V] {mu : V → ℝ} {pi : Finset V → ℝ} {C' : Finset (Finset V)}
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C) : 0 ≤ pricingCap mu pi C' := by
  intro u w e; cases u <;> cases w <;> try exact PEmpty.elim e
  · exact hmu _
  · rw [pricingCap_vertex_clique]
    exact (Finset.sum_nonneg fun v _ ↦ hmu v).trans (sum_lt_pricingBigM hpi).le
  · rename_i C; exact hpi C.1 C.2

/-- Feasibility predicate for `\eqref{PP_ILP}` without the cardinality constraint
`1 ≤ ∑ v, φ_v`. -/
def IsPPILPRelaxedSol (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) : Prop :=
  (∀ v : V, phi v = 0 ∨ phi v = 1) ∧ (∀ C ∈ C', psi C = 0 ∨ psi C = 1) ∧
    (∀ C ∈ C', ∀ v ∈ C, phi v ≤ psi C)
lemma isPPILPRelaxedSol_def (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) :
    IsPPILPRelaxedSol C' phi psi = ((∀ v : V, phi v = 0 ∨ phi v = 1) ∧
      (∀ C ∈ C', psi C = 0 ∨ psi C = 1) ∧ (∀ C ∈ C', ∀ v ∈ C, phi v ≤ psi C)) := by rfl
@[simp, grind =] lemma isPPILPRelaxedSol_iff {C' : Finset (Finset V)} {phi : V → ℝ}
    {psi : Finset V → ℝ} : IsPPILPRelaxedSol C' phi psi ↔ (∀ v : V, phi v = 0 ∨ phi v = 1) ∧
      (∀ C ∈ C', psi C = 0 ∨ psi C = 1) ∧ (∀ C ∈ C', ∀ v ∈ C, phi v ≤ psi C) := by rfl

/-- An `s`–`t` cut `(S', S'ᶜ)` in `PricingNode V C'` has finite capacity iff no infinite-capacity
arc `(v, C)` (`v ∈ C`) crosses from `S'` to `S'ᶜ`. -/
def HasFiniteCut (V : Type*) (C' : Finset (Finset V)) (S' : Finset (PricingNode V C')) : Prop :=
  .source ∈ S' ∧ .sink ∉ S' ∧ ∀ (C : C') (v : V), v ∈ C.1 → .vertex v ∈ S' → .clique C ∈ S'
lemma hasFiniteCut_def (V : Type*) (C' : Finset (Finset V)) (S' : Finset (PricingNode V C')) :
    HasFiniteCut V C' S' = (.source ∈ S' ∧ .sink ∉ S' ∧
      ∀ (C : C') (v : V), v ∈ C.1 → .vertex v ∈ S' → .clique C ∈ S') := by rfl
@[simp, grind =] lemma hasFiniteCut_iff {V : Type*} {C' : Finset (Finset V)}
    {S' : Finset (PricingNode V C')} : HasFiniteCut V C' S' ↔ .source ∈ S' ∧ .sink ∉ S' ∧
      ∀ (C : C') (v : V), v ∈ C.1 → .vertex v ∈ S' → .clique C ∈ S' := by rfl

/-- Extracts the vertex set `S(S', T') = {v ∈ V | .vertex v ∈ S'}` from a cut `S'`. -/
def cutToSubset [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    (S' : Finset (PricingNode V C')) : Finset V :=
  Finset.univ.filter fun v : V ↦ PricingNode.vertex v ∈ S'
lemma cutToSubset_def [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    (S' : Finset (PricingNode V C')) :
    cutToSubset S' = Finset.univ.filter fun v : V ↦ PricingNode.vertex v ∈ S' := by rfl
@[simp, grind =] lemma mem_cutToSubset_iff [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    {S' : Finset (PricingNode V C')} {v : V} :
    v ∈ cutToSubset S' ↔ PricingNode.vertex v ∈ S' := by simp [cutToSubset_def]

/-- Canonical finite `s`–`t` cut associated with a vertex subset `S : Finset V`. -/
def subsetToCut [DecidableEq V] (C' : Finset (Finset V)) (S : Finset V) :
    Finset (PricingNode V C') :=
  insert .source ((S.image PricingNode.vertex) ∪
    ((C'.attach.filter fun C ↦ (S ∩ C.1).Nonempty).image PricingNode.clique))
lemma subsetToCut_def [DecidableEq V] (C' : Finset (Finset V)) (S : Finset V) :
    subsetToCut C' S = insert .source ((S.image PricingNode.vertex) ∪
      ((C'.attach.filter fun C ↦ (S ∩ C.1).Nonempty).image PricingNode.clique)) := by rfl
@[simp] lemma mem_subsetToCut_source [DecidableEq V] (C' : Finset (Finset V)) (S : Finset V) :
    PricingNode.source ∈ subsetToCut C' S := by simp [subsetToCut_def]
@[simp] lemma mem_subsetToCut_sink [DecidableEq V] (C' : Finset (Finset V)) (S : Finset V) :
    PricingNode.sink ∉ subsetToCut C' S := by simp [subsetToCut_def]
@[simp, grind =] lemma mem_subsetToCut_vertex [DecidableEq V] (C' : Finset (Finset V))
    (S : Finset V) (v : V) : PricingNode.vertex v ∈ subsetToCut C' S ↔ v ∈ S := by
  simp [subsetToCut_def]
@[simp, grind =] lemma mem_subsetToCut_clique [DecidableEq V] (C' : Finset (Finset V))
    (S : Finset V) (C : C') :
    PricingNode.clique C ∈ subsetToCut C' S ↔ (S ∩ C.1).Nonempty := by simp [subsetToCut_def]
lemma hasFiniteCut_subsetToCut [DecidableEq V] (C' : Finset (Finset V)) (S : Finset V) :
    HasFiniteCut V C' (subsetToCut C' S) :=
  ⟨mem_subsetToCut_source C' S, mem_subsetToCut_sink C' S, fun C v hvC hvS ↦
    (mem_subsetToCut_clique C' S C).mpr
      ⟨v, Finset.mem_inter.mpr ⟨(mem_subsetToCut_vertex C' S v).mp hvS, hvC⟩⟩⟩
lemma cutToSubset_subsetToCut [Fintype V] [DecidableEq V] (C' : Finset (Finset V))
    (S : Finset V) : cutToSubset (subsetToCut C' S) = S := by ext v; simp

/-- Converts a cut `S'` to a `(φ, ψ)` pair canonized to `0` outside `C'`. -/
def cutToPPILPRelaxed [DecidableEq V] (C' : Finset (Finset V))
    (S' : Finset (PricingNode V C')) : (V → ℝ) × (Finset V → ℝ) :=
  (fun v ↦ if PricingNode.vertex v ∈ S' then 1 else 0,
   fun C ↦ if h : C ∈ C' then (if PricingNode.clique ⟨C, h⟩ ∈ S' then 1 else 0) else 0)
lemma cutToPPILPRelaxed_def [DecidableEq V] (C' : Finset (Finset V))
    (S' : Finset (PricingNode V C')) : cutToPPILPRelaxed C' S' =
      (fun v ↦ if PricingNode.vertex v ∈ S' then 1 else 0,
       fun C ↦ if h : C ∈ C' then (if PricingNode.clique ⟨C, h⟩ ∈ S' then 1 else 0) else 0) := by
  rfl
@[simp, grind =] lemma cutToPPILPRelaxed_fst [DecidableEq V] (C' : Finset (Finset V))
    (S' : Finset (PricingNode V C')) (v : V) :
    (cutToPPILPRelaxed C' S').1 v = if PricingNode.vertex v ∈ S' then 1 else 0 := by rfl
@[simp, grind =] lemma cutToPPILPRelaxed_snd [DecidableEq V] (C' : Finset (Finset V))
    (S' : Finset (PricingNode V C')) (C : Finset V) : (cutToPPILPRelaxed C' S').2 C =
      if h : C ∈ C' then (if PricingNode.clique ⟨C, h⟩ ∈ S' then 1 else 0) else 0 := by rfl

/-- Converts a feasible `(φ, ψ)` pair of `IsPPILPRelaxedSol C'` into a cut in `PricingNode V C'`.
-/
noncomputable def ppILPRelaxedToCut [Fintype V] (C' : Finset (Finset V))
    (phi : V → ℝ) (psi : Finset V → ℝ) : Finset (PricingNode V C') := by
  classical
  exact Finset.univ.filter fun u : PricingNode V C' ↦
    match u with
    | .source => True | .sink => False | .vertex v => phi v = 1 | .clique C => psi C.1 = 1
lemma ppILPRelaxedToCut_def [Fintype V] (C' : Finset (Finset V))
    (phi : V → ℝ) (psi : Finset V → ℝ) :
    ppILPRelaxedToCut C' phi psi = @Finset.filter (PricingNode V C')
      (fun u ↦ match u with
        | .source => True | .sink => False
        | .vertex v => phi v = 1 | .clique C => psi C.1 = 1)
      (Classical.decPred _) Finset.univ := by classical rw [ppILPRelaxedToCut]; congr 1
@[simp] lemma mem_ppILPRelaxedToCut_source [Fintype V] (C' : Finset (Finset V))
    (phi : V → ℝ) (psi : Finset V → ℝ) :
    PricingNode.source ∈ ppILPRelaxedToCut C' phi psi := by classical simp [ppILPRelaxedToCut_def]
@[simp] lemma mem_ppILPRelaxedToCut_sink [Fintype V] (C' : Finset (Finset V))
    (phi : V → ℝ) (psi : Finset V → ℝ) :
    PricingNode.sink ∉ ppILPRelaxedToCut C' phi psi := by classical simp [ppILPRelaxedToCut_def]
@[simp, grind =] lemma mem_ppILPRelaxedToCut_vertex [Fintype V]
    (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) (v : V) :
    PricingNode.vertex v ∈ ppILPRelaxedToCut C' phi psi ↔ phi v = 1 := by
  classical simp [ppILPRelaxedToCut_def]
@[simp, grind =] lemma mem_ppILPRelaxedToCut_clique [Fintype V]
    (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) (C : C') :
    PricingNode.clique C ∈ ppILPRelaxedToCut C' phi psi ↔ psi C.1 = 1 := by
  classical simp [ppILPRelaxedToCut_def]

lemma cutToPPILPRelaxed_sol [DecidableEq V] {C' : Finset (Finset V)}
    {S' : Finset (PricingNode V C')} (hS' : HasFiniteCut V C' S') :
    IsPPILPRelaxedSol C' (cutToPPILPRelaxed C' S').1 (cutToPPILPRelaxed C' S').2 ∧
      ∀ C ∉ C', (cutToPPILPRelaxed C' S').2 C = 0 := by
  refine ⟨⟨fun v ↦ by simp only [cutToPPILPRelaxed_fst]; split_ifs <;> simp,
    fun C hC ↦ by simp only [cutToPPILPRelaxed_snd, hC, ↓reduceDIte]; split_ifs <;> simp,
    fun C hC v hvC ↦ ?_⟩, fun C hC ↦ by simp [hC]⟩
  simp only [cutToPPILPRelaxed_fst, cutToPPILPRelaxed_snd, hC, ↓reduceDIte]
  split_ifs with hv hcl
  exacts [le_rfl, absurd (hS'.2.2 ⟨C, hC⟩ v hvC hv) hcl, zero_le_one, le_rfl]

lemma hasFiniteCut_ppILPRelaxedToCut [Fintype V] {C' : Finset (Finset V)}
    {phi : V → ℝ} {psi : Finset V → ℝ} (h : IsPPILPRelaxedSol C' phi psi) :
    HasFiniteCut V C' (ppILPRelaxedToCut C' phi psi) := by
  refine ⟨mem_ppILPRelaxedToCut_source C' phi psi, mem_ppILPRelaxedToCut_sink C' phi psi, ?_⟩
  intro C v hvC hvS
  rw [mem_ppILPRelaxedToCut_vertex] at hvS; rw [mem_ppILPRelaxedToCut_clique]
  have hle := h.2.2 C.1 C.2 v hvC; rw [hvS] at hle
  exact (h.2.1 C.1 C.2).resolve_left fun h0 ↦ by linarith

lemma ppILPRelaxedToCut_cutToPPILPRelaxed [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    {S' : Finset (PricingNode V C')} (hS' : HasFiniteCut V C' S') :
    ppILPRelaxedToCut C' (cutToPPILPRelaxed C' S').1 (cutToPPILPRelaxed C' S').2 = S' := by
  ext u; cases u with
  | source => simp [hS'.1] | sink => simp [hS'.2.1] | vertex => simp | clique C => simp [C.2]

lemma cutToPPILPRelaxed_ppILPRelaxedToCut [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    {phi : V → ℝ} {psi : Finset V → ℝ} (h : IsPPILPRelaxedSol C' phi psi)
    (hzero : ∀ C ∉ C', psi C = 0) :
    cutToPPILPRelaxed C' (ppILPRelaxedToCut C' phi psi) = (phi, psi) := by
  ext v
  · simp only [cutToPPILPRelaxed_fst, mem_ppILPRelaxedToCut_vertex]
    rcases h.1 v with h0 | h1 <;> simp [*]
  · simp only [cutToPPILPRelaxed_snd, mem_ppILPRelaxedToCut_clique]
    by_cases hv : v ∈ C'
    · simp only [hv, ↓reduceDIte]; rcases h.2.1 v hv with h0 | h1 <;> simp [*]
    · simp [hv, hzero v hv]

/-- Exact bijection (Barahona-Jensen 1998) between finite-capacity `s`–`t` cuts in `𝒩` and
feasible solutions of `\eqref{PP_ILP}` without the cardinality constraint (canonizing `ψ_C = 0`
outside `C'`). -/
noncomputable def finiteCutEquivPPILPRelaxed [Fintype V] [DecidableEq V]
    (C' : Finset (Finset V)) :
    {S' : Finset (PricingNode V C') // HasFiniteCut V C' S'} ≃
      {p : (V → ℝ) × (Finset V → ℝ) // IsPPILPRelaxedSol C' p.1 p.2 ∧ ∀ C ∉ C', p.2 C = 0} where
  toFun S' := ⟨cutToPPILPRelaxed C' S'.1, cutToPPILPRelaxed_sol S'.2⟩
  invFun p := ⟨ppILPRelaxedToCut C' p.1.1 p.1.2, hasFiniteCut_ppILPRelaxedToCut p.2.1⟩
  left_inv S' := Subtype.ext (ppILPRelaxedToCut_cutToPPILPRelaxed S'.2)
  right_inv p := Subtype.ext (cutToPPILPRelaxed_ppILPRelaxedToCut p.2.1 p.2.2)
@[simp, grind =] lemma finiteCutEquivPPILPRelaxed_apply [Fintype V] [DecidableEq V]
    (C' : Finset (Finset V)) (S' : {S' : Finset (PricingNode V C') // HasFiniteCut V C' S'}) :
    (finiteCutEquivPPILPRelaxed C' S').1 = cutToPPILPRelaxed C' S'.1 := by rfl
@[simp, grind =] lemma finiteCutEquivPPILPRelaxed_symm_apply [Fintype V] [DecidableEq V]
    (C' : Finset (Finset V)) (p : {p : (V → ℝ) × (Finset V → ℝ) //
      IsPPILPRelaxedSol C' p.1 p.2 ∧ ∀ C ∉ C', p.2 C = 0}) :
    ((finiteCutEquivPPILPRelaxed C').symm p).1 = ppILPRelaxedToCut C' p.1.1 p.1.2 := by rfl

private lemma sum_pricingNode_arrow_eq_sub [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    {Q : PricingNode V C' → PricingNode V C' → Type} [∀ u w, Fintype (Q u w)]
    {cap : TauCeti.Assignment Q ℝ} {mu : V → ℝ} {pi : Finset V → ℝ}
    {S' : Finset (PricingNode V C')} (hs : PricingNode.source ∈ S')
    (ht : PricingNode.sink ∉ S')
    (hsv : ∀ v : V, ∃ e₀ : Q .source (.vertex v), (∀ e, e = e₀) ∧ cap e₀ = mu v)
    (hct : ∀ C : C', ∃ e₀ : Q (.clique C) .sink, (∀ e, e = e₀) ∧ cap e₀ = pi C.1)
    (hzero : ∀ u w : PricingNode V C', u ∈ S' → w ∉ S' →
      (∀ v, ¬ (u = .source ∧ w = .vertex v)) → (∀ C : C', ¬ (u = .clique C ∧ w = .sink)) →
      Q u w → False) :
    let p := cutToPPILPRelaxed C' S'
    TauCeti.arrowSum cap S' S'ᶜ = (∑ v : V, mu v) - ppILPObj mu pi C' p.1 p.2 := by
  have hkill {u w} (hv : ∀ v, ¬ (u = .source ∧ w = .vertex v))
      (hC : ∀ C : C', ¬ (u = .clique C ∧ w = .sink)) :
      ∑ e : Q u w, (if u ∈ S' ∧ w ∈ S'ᶜ then cap e else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      split_ifs with h
      · exact (hzero u w h.1 (Finset.mem_compl.mp h.2) hv hC e).elim
      · rfl
  have hsrc : ∀ w, (∀ v, w ≠ .vertex v) → ∑ e : Q .source w,
      (if PricingNode.source ∈ S' ∧ w ∈ S'ᶜ then cap e else 0) = 0 :=
    fun w hw ↦ hkill (fun v ⟨_, h⟩ ↦ hw v h) (fun C ⟨h, _⟩ ↦ by cases h)
  have hsnk : ∀ w, ∑ e : Q .sink w,
      (if PricingNode.sink ∈ S' ∧ w ∈ S'ᶜ then cap e else 0) = 0 :=
    fun w ↦ hkill (fun _ ⟨h, _⟩ ↦ by cases h) (fun _ ⟨h, _⟩ ↦ by cases h)
  have hvtx : ∀ v w, ∑ e : Q (.vertex v) w,
      (if PricingNode.vertex v ∈ S' ∧ w ∈ S'ᶜ then cap e else 0) = 0 :=
    fun v w ↦ hkill (fun _ ⟨h, _⟩ ↦ by cases h) (fun _ ⟨h, _⟩ ↦ by cases h)
  have hclq : ∀ C w, w ≠ .sink → ∑ e : Q (.clique C) w,
      (if PricingNode.clique C ∈ S' ∧ w ∈ S'ᶜ then cap e else 0) = 0 :=
    fun C w hw ↦ hkill (fun _ ⟨h, _⟩ ↦ by cases h) (fun _ ⟨_, h⟩ ↦ hw h)
  rw [TauCeti.arrowSum_eq_sum_ite]; simp_rw [sum_pricingNode]
  simp only [hsrc .source (by simp), hsrc .sink (by simp), fun C ↦ hsrc (.clique C) (by simp),
    hsnk, hvtx, fun C ↦ hclq C .source (by simp), fun C v ↦ hclq C (.vertex v) (by simp),
    fun C D ↦ hclq C (.clique D) (by simp), Finset.sum_const_zero, add_zero, zero_add]
  have htc : PricingNode.sink ∈ S'ᶜ := Finset.mem_compl.mpr ht
  have h1 : ∑ v : V, ∑ e : Q .source (.vertex v),
      (if PricingNode.source ∈ S' ∧ PricingNode.vertex v ∈ S'ᶜ then cap e else 0) =
      (∑ v : V, mu v) - ∑ v : V, mu v * (cutToPPILPRelaxed C' S').1 v := by
    have hsplit : ∑ v : V, mu v = (∑ v : V, if PricingNode.vertex v ∉ S' then mu v else 0) +
        ∑ v : V, mu v * (cutToPPILPRelaxed C' S').1 v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by
        by_cases hv : PricingNode.vertex v ∈ S' <;> simp [hv]
    rw [hsplit, add_sub_cancel_right]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    obtain ⟨e₀, he₀, hcap⟩ := hsv v
    rw [Fintype.sum_eq_single e₀ fun e he ↦ absurd (he₀ e) he]; simp [hs, hcap]
  have h2 : ∑ C : C', ∑ e : Q (.clique C) .sink,
      (if PricingNode.clique C ∈ S' ∧ PricingNode.sink ∈ S'ᶜ then cap e else 0) =
      ∑ C ∈ C', pi C * (cutToPPILPRelaxed C' S').2 C := by
    rw [← Finset.sum_coe_sort C']; refine Finset.sum_congr rfl fun C _ ↦ ?_
    obtain ⟨e₀, he₀, hcap⟩ := hct C
    rw [Fintype.sum_eq_single e₀ fun e he ↦ absurd (he₀ e) he]
    by_cases hC : PricingNode.clique C ∈ S' <;> simp [htc, hC, C.2, hcap]
  rw [h1, h2, ppILPObj_def]; ring

private lemma ppILPObj_cutToPPILPRelaxed_subsetToCut [Fintype V] [DecidableEq V]
    (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V)) (S : Finset V) :
    let p := cutToPPILPRelaxed C' (subsetToCut C' S)
    ppILPObj mu pi C' p.1 p.2 = pricingObj mu pi C' S := by
  intro p; rw [ppILPObj_def, pricingObj_def]
  have hmu : ∑ v : V, mu v * p.1 v = ∑ v ∈ S, mu v := by
    simp only [p, cutToPPILPRelaxed_fst, mem_subsetToCut_vertex, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  have hpi : ∑ C ∈ C', pi C * p.2 C = ∑ C ∈ C'.filter (fun C ↦ (S ∩ C).Nonempty), pi C := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun C hC ↦ by simp [p, cutToPPILPRelaxed_snd, hC]
  rw [hmu, hpi]

/-- For any finite cut `S'`, its capacity equals `(∑ v, μ_v) - ppILPObj μ π C' φ ψ` for the
corresponding `(φ, ψ)` solution. -/
theorem arrowSum_pricingCap_eq_sub_ppILPObj [Fintype V] [DecidableEq V] (mu : V → ℝ)
    (pi : Finset V → ℝ) {C' : Finset (Finset V)} {S' : Finset (PricingNode V C')}
    (hS' : HasFiniteCut V C' S') :
    let p := cutToPPILPRelaxed C' S'
    TauCeti.arrowSum (pricingCap mu pi C') S' S'ᶜ =
      (∑ v : V, mu v) - ppILPObj mu pi C' p.1 p.2 := by
  refine sum_pricingNode_arrow_eq_sub hS'.1 hS'.2.1
    (fun v ↦ ⟨PUnit.unit, fun _ ↦ rfl, pricingCap_source_vertex mu pi C' v PUnit.unit⟩)
    (fun C ↦ ⟨PUnit.unit, fun _ ↦ rfl, pricingCap_clique_sink mu pi C' C PUnit.unit⟩)
    fun u w hu hw hsv hct e ↦ ?_
  cases u <;> cases w <;> try exact PEmpty.elim e
  · exact (hsv _ ⟨rfl, rfl⟩).elim
  · exact hw (hS'.2.2 _ _ e.down hu)
  · exact (hct _ ⟨rfl, rfl⟩).elim

lemma arrowSum_pricingCap_ppILPRelaxedToCut [Fintype V] [DecidableEq V] (mu : V → ℝ)
    (pi : Finset V → ℝ) {C' : Finset (Finset V)} {phi : V → ℝ} {psi : Finset V → ℝ}
    (h : IsPPILPRelaxedSol C' phi psi) :
    TauCeti.arrowSum (pricingCap mu pi C') (ppILPRelaxedToCut C' phi psi)
        (ppILPRelaxedToCut C' phi psi)ᶜ = (∑ v : V, mu v) - ppILPObj mu pi C' phi psi := by
  have heq := arrowSum_pricingCap_eq_sub_ppILPObj mu pi (hasFiniteCut_ppILPRelaxedToCut h)
  dsimp only at heq; rw [heq, ppILPObj_def, ppILPObj_def]; congr 1; congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [cutToPPILPRelaxed_fst, mem_ppILPRelaxedToCut_vertex]
    rcases h.1 v with h0 | h1 <;> simp [*]
  · refine Finset.sum_congr rfl fun C hC ↦ ?_
    simp only [cutToPPILPRelaxed_snd, hC, ↓reduceDIte, mem_ppILPRelaxedToCut_clique]
    rcases h.2.1 C hC with h0 | h1 <;> simp [*]

lemma arrowSum_pricingCap_subsetToCut [Fintype V] [DecidableEq V] (mu : V → ℝ)
    (pi : Finset V → ℝ) (C' : Finset (Finset V)) (S : Finset V) :
    TauCeti.arrowSum (pricingCap mu pi C') (subsetToCut C' S) (subsetToCut C' S)ᶜ =
      (∑ v : V, mu v) - pricingObj mu pi C' S := by
  rw [arrowSum_pricingCap_eq_sub_ppILPObj mu pi (hasFiniteCut_subsetToCut C' S),
    ppILPObj_cutToPPILPRelaxed_subsetToCut]

/-- Any `s`–`t` cut in `𝒩` of capacity strictly less than `pricingBigM` has finite capacity
(does not cut any `(v, C)` arc). -/
theorem hasFiniteCut_of_arrowSum_lt_bigM [Fintype V] [DecidableEq V] {mu : V → ℝ}
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} {S' : Finset (PricingNode V C')}
    (hs : PricingNode.source ∈ S') (ht : PricingNode.sink ∉ S')
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    (hlt : TauCeti.arrowSum (pricingCap mu pi C') S' S'ᶜ < pricingBigM mu pi C') :
    HasFiniteCut V C' S' := by
  refine ⟨hs, ht, fun C v hvC hvS ↦ by_contra fun hCn ↦ ?_⟩
  let e : PricingArrow V C' (.vertex v) (.clique C) := PLift.up hvC
  have hle := TauCeti.apply_le_arrowSum (pricingCap_nonneg hmu hpi) hvS
    (Finset.mem_compl.mpr hCn) e
  rw [pricingCap_vertex_clique] at hle; linarith

/-- Minimum `s`–`t` cut predicate on a finite network `(Q, cap, s, t)`. -/
def IsMinCut {W : Type*} {Q : W → W → Type*} [Fintype W] [∀ u w, Fintype (Q u w)]
    [DecidableEq W] (cap : TauCeti.Assignment Q ℝ) (s t : W) (S' : Finset W) : Prop :=
  s ∈ S' ∧ t ∉ S' ∧
    ∀ T' : Finset W, s ∈ T' → t ∉ T' → TauCeti.arrowSum cap S' S'ᶜ ≤ TauCeti.arrowSum cap T' T'ᶜ
lemma isMinCut_def {W : Type*} {Q : W → W → Type*} [Fintype W] [∀ u w, Fintype (Q u w)]
    [DecidableEq W] (cap : TauCeti.Assignment Q ℝ) (s t : W) (S' : Finset W) :
    IsMinCut cap s t S' = (s ∈ S' ∧ t ∉ S' ∧ ∀ T' : Finset W, s ∈ T' → t ∉ T' →
      TauCeti.arrowSum cap S' S'ᶜ ≤ TauCeti.arrowSum cap T' T'ᶜ) := by rfl
@[simp, grind =] lemma isMinCut_iff {W : Type*} {Q : W → W → Type*} [Fintype W]
    [∀ u w, Fintype (Q u w)] [DecidableEq W] {cap : TauCeti.Assignment Q ℝ} {s t : W}
    {S' : Finset W} : IsMinCut cap s t S' ↔ s ∈ S' ∧ t ∉ S' ∧
      ∀ T' : Finset W, s ∈ T' → t ∉ T' →
        TauCeti.arrowSum cap S' S'ᶜ ≤ TauCeti.arrowSum cap T' T'ᶜ := by rfl

lemma isMinCut_iff_exists_flow_val_eq {W : Type*} {Q : W → W → Type*} [Fintype W]
    [∀ u w, Fintype (Q u w)] [DecidableEq W] {cap : TauCeti.Assignment Q ℝ} {s t : W}
    (hst : s ≠ t) (hcap : 0 ≤ cap) (S' : Finset W) :
    IsMinCut cap s t S' ↔
      s ∈ S' ∧ t ∉ S' ∧ ∃ f : TauCeti.Flow cap s t, f.val = TauCeti.arrowSum cap S' S'ᶜ := by
  constructor
  · rintro ⟨hs, ht, hmin⟩
    obtain ⟨f, T', hsT', htT', hval⟩ := TauCeti.Flow.exists_val_eq_arrowSum hst hcap
    exact ⟨hs, ht, f, le_antisymm (TauCeti.Flow.val_le_arrowSum f hs ht)
      (hval ▸ hmin T' hsT' htT')⟩
  · rintro ⟨hs, ht, f, hf⟩
    exact ⟨hs, ht, fun T' hsT' htT' ↦ hf ▸ TauCeti.Flow.val_le_arrowSum f hsT' htT'⟩

private lemma pricingObj_ge_ppILPObj_cutToSubset [Fintype V] [DecidableEq V] (mu : V → ℝ)
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} (hpi : ∀ C ∈ C', 0 ≤ pi C)
    {S' : Finset (PricingNode V C')} (hS' : HasFiniteCut V C' S') :
    let p := cutToPPILPRelaxed C' S'
    ppILPObj mu pi C' p.1 p.2 ≤ pricingObj mu pi C' (cutToSubset S') := by
  intro p; rw [ppILPObj_def, pricingObj_def]
  have hmu_eq : ∑ v : V, mu v * p.1 v = ∑ v ∈ cutToSubset S', mu v := by
    simp only [p, cutToPPILPRelaxed_fst, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  have hpi_le : ∑ C ∈ C'.filter (fun C ↦ (cutToSubset S' ∩ C).Nonempty), pi C ≤
      ∑ C ∈ C', pi C * p.2 C := by
    rw [Finset.sum_filter]; refine Finset.sum_le_sum fun C hC ↦ ?_; split_ifs with hSC
    · obtain ⟨v, hv⟩ := hSC; obtain ⟨hvS, hvC⟩ := Finset.mem_inter.mp hv
      simp [p, hC, hS'.2.2 ⟨C, hC⟩ v hvC (mem_cutToSubset_iff.mp hvS)]
    · simp only [p, cutToPPILPRelaxed_snd, hC, ↓reduceDIte]; split_ifs <;> simp [hpi C hC]
  linarith

private lemma pricingObj_empty [DecidableEq V] (mu : V → ℝ) (pi : Finset V → ℝ)
    (C' : Finset (Finset V)) : pricingObj mu pi C' ∅ = 0 := by rw [pricingObj_def]; simp

private lemma cutToSubset_max_of_isMinCut_core [Fintype V] [DecidableEq V]
    {C' : Finset (Finset V)} {Q : PricingNode V C' → PricingNode V C' → Type}
    [∀ u w, Fintype (Q u w)] {cap : TauCeti.Assignment Q ℝ} {mu : V → ℝ} {pi : Finset V → ℝ}
    {FCut : Prop} {P : Finset V → Prop} {S' : Finset (PricingNode V C')}
    (hpi : ∀ C ∈ C', 0 ≤ pi C) (hP0 : P ∅) (hmin : IsMinCut cap .source .sink S')
    (hfin_of_lt : TauCeti.arrowSum cap S' S'ᶜ < pricingBigM mu pi C' → FCut)
    (hFCut : FCut → HasFiniteCut V C' S') (hP_of : FCut → P (cutToSubset S'))
    (hcap_fin : FCut → TauCeti.arrowSum cap S' S'ᶜ = (∑ v : V, mu v) -
      ppILPObj mu pi C' (cutToPPILPRelaxed C' S').1 (cutToPPILPRelaxed C' S').2)
    (hcap_sub : ∀ S₀, P S₀ → TauCeti.arrowSum cap (subsetToCut C' S₀) (subsetToCut C' S₀)ᶜ =
      (∑ v : V, mu v) - pricingObj mu pi C' S₀) :
    FCut ∧ P (cutToSubset S') ∧
      pricingObj mu pi C' (cutToSubset S') = (∑ v : V, mu v) - TauCeti.arrowSum cap S' S'ᶜ ∧
      (∀ S₀, P S₀ → pricingObj mu pi C' S₀ ≤ pricingObj mu pi C' (cutToSubset S')) := by
  have hle_empty : TauCeti.arrowSum cap S' S'ᶜ ≤ ∑ v : V, mu v := by
    have h0 := hmin.2.2 (subsetToCut C' ∅) (mem_subsetToCut_source C' ∅)
      (mem_subsetToCut_sink C' ∅)
    rw [hcap_sub ∅ hP0, pricingObj_empty, sub_zero] at h0; exact h0
  have hfc := hfin_of_lt (hle_empty.trans_lt (sum_lt_pricingBigM hpi))
  have hpp := hcap_fin hfc
  have hge := pricingObj_ge_ppILPObj_cutToSubset mu hpi (hFCut hfc)
  have hbound : ∀ S₀, P S₀ →
      pricingObj mu pi C' S₀ ≤ (∑ v : V, mu v) - TauCeti.arrowSum cap S' S'ᶜ := fun S₀ hS₀ ↦ by
    have hcut := hmin.2.2 (subsetToCut C' S₀) (mem_subsetToCut_source C' S₀)
      (mem_subsetToCut_sink C' S₀)
    rw [hcap_sub S₀ hS₀] at hcut; linarith
  have heq : pricingObj mu pi C' (cutToSubset S') =
      (∑ v : V, mu v) - TauCeti.arrowSum cap S' S'ᶜ :=
    le_antisymm (hbound _ (hP_of hfc)) (by linarith)
  exact ⟨hfc, hP_of hfc, heq, fun S₀ hS₀ ↦ (hbound S₀ hS₀).trans_eq heq.symm⟩

/-- Any min-cut `S'` in the auxiliary pricing network `𝒩` is finite-capacity and its extracted
subset `cutToSubset S'` maximizes `pricingObj mu pi C'` over all `Finset V`. -/
theorem pricingObj_cutToSubset_max_of_isMinCut [Fintype V] [DecidableEq V] {mu : V → ℝ}
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} (hmu : ∀ v : V, 0 ≤ mu v)
    (hpi : ∀ C ∈ C', 0 ≤ pi C) {S' : Finset (PricingNode V C')}
    (hmin : IsMinCut (pricingCap mu pi C') .source .sink S') :
    HasFiniteCut V C' S' ∧
      pricingObj mu pi C' (cutToSubset S') =
        (∑ v : V, mu v) - TauCeti.arrowSum (pricingCap mu pi C') S' S'ᶜ ∧
      (∀ S₀ : Finset V, pricingObj mu pi C' S₀ ≤ pricingObj mu pi C' (cutToSubset S')) := by
  have hc := cutToSubset_max_of_isMinCut_core (P := fun _ ↦ True) hpi trivial hmin
    (hasFiniteCut_of_arrowSum_lt_bigM hmin.1 hmin.2.1 hmu hpi) id (fun _ ↦ trivial)
    (arrowSum_pricingCap_eq_sub_ppILPObj mu pi) fun S₀ _ ↦
      arrowSum_pricingCap_subsetToCut mu pi C' S₀
  exact ⟨hc.1, hc.2.2.1, fun S₀ ↦ hc.2.2.2 S₀ trivial⟩

/-- **Max-flow/min-cut pricing theorem:** whenever `μ ≥ 0` and `π ≥ 0` on `C'`, there exist a
maximum flow `f` and finite-capacity minimum cut `S'` in `𝒩` attaining
`f.val = arrowSum (pricingCap mu pi C') S' S'ᶜ`, and `S := cutToSubset S'` maximizes
`pricingObj mu pi C'` over all `Finset V` (and over `nonemptySubsets V` when `S.Nonempty`). -/
theorem pricingNetwork_maxFlow_minCut [Fintype V] [DecidableEq V] {mu : V → ℝ}
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} (hmu : ∀ v : V, 0 ≤ mu v)
    (hpi : ∀ C ∈ C', 0 ≤ pi C) :
    ∃ (f : TauCeti.Flow (pricingCap mu pi C') .source .sink)
      (S' : Finset (PricingNode V C')),
      HasFiniteCut V C' S' ∧ IsMinCut (pricingCap mu pi C') .source .sink S' ∧
      f.val = TauCeti.arrowSum (pricingCap mu pi C') S' S'ᶜ ∧
      let S := cutToSubset S'
      pricingObj mu pi C' S = (∑ v : V, mu v) - f.val ∧
      (∀ S₀ : Finset V, pricingObj mu pi C' S₀ ≤ pricingObj mu pi C' S) ∧
      (S.Nonempty → S ∈ nonemptySubsets V ∧
        ∀ S₀ ∈ nonemptySubsets V, pricingObj mu pi C' S₀ ≤ pricingObj mu pi C' S) := by
  obtain ⟨f, S', hs, ht, hval⟩ :=
    TauCeti.Flow.exists_val_eq_arrowSum pricingNode_source_ne_sink (pricingCap_nonneg hmu hpi)
  have hmin : IsMinCut (pricingCap mu pi C') .source .sink S' :=
    (isMinCut_iff_exists_flow_val_eq pricingNode_source_ne_sink
      (pricingCap_nonneg hmu hpi) S').mpr ⟨hs, ht, f, hval⟩
  obtain ⟨hfin, heq, hmax⟩ := pricingObj_cutToSubset_max_of_isMinCut hmu hpi hmin
  refine ⟨f, S', hfin, hmin, hval, ?_⟩; intro S
  exact ⟨by rw [heq, hval], hmax, fun hSne ↦
    ⟨mem_nonemptySubsets_iff.mpr hSne, fun S₀ _ ↦ hmax S₀⟩⟩

end PricingNetwork

section TwoStagePricing
variable {V : Type*}

/-- Shifts the vertex dual multiplier at `v₀` by `σ`: `μ'_{v₀} = μ_{v₀} + σ` and `μ'_v = μ_v`
for `v ≠ v₀`. -/
def muShift [DecidableEq V] (mu : V → ℝ) (sigma : ℝ) (v₀ : V) : V → ℝ :=
  Function.update mu v₀ (mu v₀ + sigma)
lemma muShift_def [DecidableEq V] (mu : V → ℝ) (sigma : ℝ) (v₀ : V) :
    muShift mu sigma v₀ = Function.update mu v₀ (mu v₀ + sigma) := by rfl
@[simp, grind =] lemma muShift_apply [DecidableEq V] (mu : V → ℝ) (sigma : ℝ) (v₀ v : V) :
    muShift mu sigma v₀ v = if v = v₀ then mu v₀ + sigma else mu v := by
  rw [muShift_def, Function.update_apply]
lemma muShift_nonneg [DecidableEq V] {mu : V → ℝ} {sigma : ℝ} (v₀ : V)
    (hmu : ∀ v : V, 0 ≤ mu v) (hsigma : 0 ≤ sigma) : ∀ v : V, 0 ≤ muShift mu sigma v₀ v := by
  intro v; rw [muShift_apply]; split_ifs; exacts [add_nonneg (hmu v₀) hsigma, hmu v]

/-- Shifting `μ` by `σ` at `v₀` adds `σ` to `pricingObj` on sets containing `v₀` and leaves
all other sets unchanged. -/
theorem pricingObj_muShift [DecidableEq V] (mu : V → ℝ) (pi : Finset V → ℝ)
    (C' : Finset (Finset V)) (sigma : ℝ) (v₀ : V) (T : Finset V) :
    pricingObj (muShift mu sigma v₀) pi C' T =
      if v₀ ∈ T then pricingObj mu pi C' T + sigma else pricingObj mu pi C' T := by
  rw [pricingObj_def, pricingObj_def]
  have hsum : ∑ v ∈ T, muShift mu sigma v₀ v =
      if v₀ ∈ T then (∑ v ∈ T, mu v) + sigma else ∑ v ∈ T, mu v := by
    split_ifs with hv₀
    · rw [← Finset.add_sum_erase T _ hv₀, ← Finset.add_sum_erase T mu hv₀]
      simp only [muShift_apply, ↓reduceIte]
      have hrest : ∑ v ∈ T.erase v₀, (if v = v₀ then mu v₀ + sigma else mu v) =
          ∑ v ∈ T.erase v₀, mu v :=
        Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
      rw [hrest]; ring
    · exact Finset.sum_congr rfl fun v hv ↦ by
        rw [muShift_apply, ite_eq_right_iff]; intro h; exact absurd (h ▸ hv) hv₀
  rw [hsum]; split_ifs <;> ring

/-- When `σ = 0` and `∅` maximizes `pricingObj mu pi C'` over all `Finset V` (Stage 1 yields
`S = ∅`), no nonempty subset `T` violates the dual constraint. -/
theorem stage1_sigma_zero [Fintype V] [DecidableEq V] {mu : V → ℝ} {pi : Finset V → ℝ}
    {C' : Finset (Finset V)} {sigma : ℝ} (hsigma : sigma = 0)
    (hmax : ∀ T : Finset V, pricingObj mu pi C' T ≤ pricingObj mu pi C' ∅) :
    ∀ T ∈ nonemptySubsets V, ¬ (-sigma < pricingObj mu pi C' T) ∧
      ¬ (0 < sigma + pricingObj mu pi C' T) := by
  intro T _; have hle := (hmax T).trans_eq (pricingObj_empty mu pi C')
  subst hsigma; exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩

/-- Stage 1 termination criterion at `σ = 0` directly from a Stage 1 min-cut `S'` with
`cutToSubset S' = ∅`. -/
theorem stage1_sigma_zero_of_minCut_empty [Fintype V] [DecidableEq V] {mu : V → ℝ}
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} {sigma : ℝ} (hsigma : sigma = 0)
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    {S' : Finset (PricingNode V C')} (hmin : IsMinCut (pricingCap mu pi C') .source .sink S')
    (hempty : cutToSubset S' = ∅) :
    ∀ T ∈ nonemptySubsets V, ¬ (-sigma < pricingObj mu pi C' T) ∧
      ¬ (0 < sigma + pricingObj mu pi C' T) :=
  stage1_sigma_zero hsigma fun T ↦
    hempty ▸ (pricingObj_cutToSubset_max_of_isMinCut hmu hpi hmin).2.2 T

private lemma stage2_forcing_core [DecidableEq V] {mu : V → ℝ} {pi : Finset V → ℝ}
    {C' : Finset (Finset V)} {sigma : ℝ} (hsigma : 0 < sigma) {P : Finset V → Prop}
    {Sstar T : Finset V} {v₀ : V} (hv₀ : v₀ ∈ Sstar) (hP_T : P T)
    (hgt0 : -sigma < pricingObj mu pi C' Sstar)
    (hSstar_max : ∀ S : Finset V, S.Nonempty → P S →
      pricingObj mu pi C' S ≤ pricingObj mu pi C' Sstar)
    (hT_max : pricingObj (muShift mu sigma v₀) pi C' Sstar ≤
      pricingObj (muShift mu sigma v₀) pi C' T) :
    v₀ ∈ T ∧ T.Nonempty ∧ -sigma < pricingObj mu pi C' T ∧
      ∀ S : Finset V, S.Nonempty → P S → pricingObj mu pi C' S ≤ pricingObj mu pi C' T := by
  have hstar_le : pricingObj mu pi C' Sstar + sigma ≤
      pricingObj (muShift mu sigma v₀) pi C' T := by
    simpa only [pricingObj_muShift, hv₀, ↓reduceIte] using hT_max
  have hv₀T : v₀ ∈ T := by
    by_contra hnot
    have hTeq : pricingObj (muShift mu sigma v₀) pi C' T = pricingObj mu pi C' T := by
      rw [pricingObj_muShift, ite_eq_right_iff]; intro h; exact absurd h hnot
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · have h0 : pricingObj mu pi C' T = 0 := by rw [hTe, pricingObj_empty]
      linarith
    · linarith [hSstar_max T hTne hP_T]
  have hT_opt : pricingObj mu pi C' Sstar ≤ pricingObj mu pi C' T := by
    simp only [pricingObj_muShift, hv₀T, ↓reduceIte] at hstar_le; linarith
  exact ⟨hv₀T, ⟨v₀, hv₀T⟩, hgt0.trans_le hT_opt,
    fun S hSne hPS ↦ (hSstar_max S hSne hPS).trans hT_opt⟩

/-- **Stage 2 pricing theorem (`PREPRINT_V2.tex` Section 3.1.2):** assuming `0 < σ`, `μ ≥ 0`,
and `π ≥ 0` on `C'`, if any nonempty subset `S₀` satisfies `pricingObj mu pi C' S₀ > -σ`, then
there exists `v₀ : V` such that in the shifted network `(muShift mu sigma v₀, pi)`, every min-cut
`S'` produces `T := cutToSubset S'` containing `v₀` with `T ∈ nonemptySubsets V`,
`-σ < pricingObj mu pi C' T`, and `T` maximizing `pricingObj mu pi C'` over `nonemptySubsets V`.
-/
theorem stage2_pricing_thm [Fintype V] [DecidableEq V] {mu : V → ℝ} {pi : Finset V → ℝ}
    {C' : Finset (Finset V)} {sigma : ℝ} (hsigma : 0 < sigma)
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    (hex : ∃ S₀ ∈ nonemptySubsets V, -sigma < pricingObj mu pi C' S₀) :
    ∃ v₀ : V, ∀ S' : Finset (PricingNode V C'),
      IsMinCut (pricingCap (muShift mu sigma v₀) pi C') .source .sink S' →
        let T := cutToSubset S'
        v₀ ∈ T ∧ T ∈ nonemptySubsets V ∧ -sigma < pricingObj mu pi C' T ∧
          ∀ S ∈ nonemptySubsets V, pricingObj mu pi C' S ≤ pricingObj mu pi C' T := by
  obtain ⟨S₀, hS₀mem, hS₀gt⟩ := hex
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ :=
    (nonemptySubsets V).exists_max_image (pricingObj mu pi C') ⟨S₀, hS₀mem⟩
  obtain ⟨v₀, hv₀⟩ := mem_nonemptySubsets_iff.mp hSstar_mem
  refine ⟨v₀, fun S' hmin ↦ ?_⟩
  obtain ⟨_, _, hmax'⟩ :=
    pricingObj_cutToSubset_max_of_isMinCut (muShift_nonneg v₀ hmu hsigma.le) hpi hmin
  intro T
  obtain ⟨hv₀T, hTne, hTgt, hTmax⟩ := stage2_forcing_core (P := fun _ ↦ True) hsigma hv₀ trivial
    (lt_of_lt_of_le hS₀gt (hSstar_max S₀ hS₀mem))
    (fun S hSne _ ↦ hSstar_max S (mem_nonemptySubsets_iff.mpr hSne)) (hmax' Sstar)
  exact ⟨hv₀T, mem_nonemptySubsets_iff.mpr hTne, hTgt,
    fun S hS ↦ hTmax S (mem_nonemptySubsets_iff.mp hS) trivial⟩

private lemma exists_violated_implies_stage2 [Fintype V] [DecidableEq V] {mu : V → ℝ}
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} {sigma : ℝ} (hsigma : 0 < sigma)
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    (hex : ∃ S ∈ nonemptySubsets V, -sigma < pricingObj mu pi C' S) :
    ∃ v₀ : V, ∃ S' : Finset (PricingNode V C'),
      IsMinCut (pricingCap (muShift mu sigma v₀) pi C') .source .sink S' ∧
        (cutToSubset S').Nonempty ∧ -sigma < pricingObj mu pi C' (cutToSubset S') := by
  obtain ⟨v₀, hv₀⟩ := stage2_pricing_thm hsigma hmu hpi hex
  obtain ⟨_, S', _, hmin, _, _, _, _⟩ :=
    pricingNetwork_maxFlow_minCut (C' := C') (muShift_nonneg v₀ hmu hsigma.le) hpi
  obtain ⟨_, hTmem, hTgt, _⟩ := hv₀ S' hmin
  exact ⟨v₀, S', hmin, mem_nonemptySubsets_iff.mp hTmem, hTgt⟩

/-- Exact two-stage separation equivalence (`0 < σ`): a violated nonempty subset exists iff
either Stage 1 or Stage 2 (`v₀ ∈ V`) yields a min-cut whose extracted set is nonempty and
strictly exceeds `-σ`. -/
theorem exists_violated_pricing_iff_twoStage [Fintype V] [DecidableEq V] {mu : V → ℝ}
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} {sigma : ℝ} (hsigma : 0 < sigma)
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C) :
    (∃ S ∈ nonemptySubsets V, -sigma < pricingObj mu pi C' S) ↔
      (∃ S' : Finset (PricingNode V C'),
        IsMinCut (pricingCap mu pi C') .source .sink S' ∧
          (cutToSubset S').Nonempty ∧ -sigma < pricingObj mu pi C' (cutToSubset S')) ∨
      (∃ v₀ : V, ∃ S' : Finset (PricingNode V C'),
        IsMinCut (pricingCap (muShift mu sigma v₀) pi C') .source .sink S' ∧
          (cutToSubset S').Nonempty ∧ -sigma < pricingObj mu pi C' (cutToSubset S')) :=
  ⟨fun hex ↦ Or.inr (exists_violated_implies_stage2 hsigma hmu hpi hex),
   fun h ↦ h.elim (fun ⟨S', _, hne, hgt⟩ ↦ ⟨cutToSubset S', mem_nonemptySubsets_iff.mpr hne, hgt⟩)
     fun ⟨_, S', _, hne, hgt⟩ ↦ ⟨cutToSubset S', mem_nonemptySubsets_iff.mpr hne, hgt⟩⟩

/-- Algorithmic soundness of the two-stage decision rule given a Stage 1 min-cut `S₁'`. -/
theorem twoStage_decision_of_stage1_minCut [Fintype V] [DecidableEq V] {mu : V → ℝ}
    {pi : Finset V → ℝ} {C' : Finset (Finset V)} {sigma : ℝ} (hsigma : 0 < sigma)
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    {S₁' : Finset (PricingNode V C')} (hmin₁ : IsMinCut (pricingCap mu pi C') .source .sink S₁') :
    ((cutToSubset S₁').Nonempty →
      ((∃ S ∈ nonemptySubsets V, -sigma < pricingObj mu pi C' S) ↔
        -sigma < pricingObj mu pi C' (cutToSubset S₁'))) ∧
    (cutToSubset S₁' = ∅ →
      ((∃ S ∈ nonemptySubsets V, -sigma < pricingObj mu pi C' S) ↔
        ∃ v₀ : V, ∃ S₂' : Finset (PricingNode V C'),
          IsMinCut (pricingCap (muShift mu sigma v₀) pi C') .source .sink S₂' ∧
            (cutToSubset S₂').Nonempty ∧ -sigma < pricingObj mu pi C' (cutToSubset S₂'))) :=
  ⟨fun hne ↦ ⟨fun ⟨S, _, hgt⟩ ↦ lt_of_lt_of_le hgt
      ((pricingObj_cutToSubset_max_of_isMinCut hmu hpi hmin₁).2.2 S),
    fun hgt ↦ ⟨cutToSubset S₁', mem_nonemptySubsets_iff.mpr hne, hgt⟩⟩,
   fun _ ↦ ⟨exists_violated_implies_stage2 hsigma hmu hpi,
    fun ⟨_, S₂', _, hne, hgt⟩ ↦ ⟨cutToSubset S₂', mem_nonemptySubsets_iff.mpr hne, hgt⟩⟩⟩

section Figure2

/-- Path graph `P_3` on `Fin 3` (`0 - 1 - 2`) from Figure 2. -/
def fig2Graph : SimpleGraph (Fin 3) where
  Adj i j := (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Edge-covering clique family `C' = {{0, 1}, {1, 2}}` from Figure 2. -/
def fig2C' : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}

lemma fig2C'_isEdgeCovering : IsEdgeCoveringCliques fig2Graph fig2C' := by
  refine ⟨fun C hC ↦ ?_, fun u v huv ↦ ?_⟩
  · simp only [fig2C', Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact (hab rfl).elim | exact Or.inl (by decide) | exact Or.inr (by decide)
  · rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    have huv' : (u + 1 = v) ∨ (v + 1 = u) := huv
    rcases (by omega :
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨{0, 1}, by simp [fig2C'], by simp⟩, ⟨{0, 1}, by simp [fig2C'], by simp⟩,
      ⟨{1, 2}, by simp [fig2C'], by simp⟩, ⟨{1, 2}, by simp [fig2C'], by simp⟩]

/-- Dual multipliers `μ ≡ 1` from Figure 2. -/
def fig2Mu : Fin 3 → ℝ := fun _ ↦ 1
/-- Dual multipliers `π ≡ 3` from Figure 2. -/
def fig2Pi : Finset (Fin 3) → ℝ := fun _ ↦ 3

private lemma fig2_pricingObj_formula (T : Finset (Fin 3)) :
    pricingObj fig2Mu fig2Pi fig2C' T =
      ((if (0 : Fin 3) ∈ T then (1 : ℝ) else 0) + (if (1 : Fin 3) ∈ T then 1 else 0) +
        (if (2 : Fin 3) ∈ T then 1 else 0)) -
      ((if (0 : Fin 3) ∈ T ∨ (1 : Fin 3) ∈ T then (3 : ℝ) else 0) +
        (if (1 : Fin 3) ∈ T ∨ (2 : Fin 3) ∈ T then 3 else 0)) := by
  have h1 : ∑ v ∈ T, fig2Mu v = (if (0 : Fin 3) ∈ T then (1 : ℝ) else 0) +
      (if (1 : Fin 3) ∈ T then 1 else 0) + (if (2 : Fin 3) ∈ T then 1 else 0) := by
    have heq : ∑ v ∈ T, fig2Mu v = ∑ v : Fin 3, if v ∈ T then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    rw [heq, Fin.sum_univ_three]
  have hpair : ∀ a b : Fin 3, (T ∩ {a, b}).Nonempty ↔ a ∈ T ∨ b ∈ T := fun a b ↦
    ⟨fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_inter.mp hx with ⟨hxT, hxab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
        rcases hxab with rfl | rfl <;> simp [hxT],
      fun h ↦ h.elim (fun ha ↦ ⟨a, Finset.mem_inter.mpr ⟨ha, by simp⟩⟩)
        (fun hb ↦ ⟨b, Finset.mem_inter.mpr ⟨hb, by simp⟩⟩)⟩
  have h2 : ∑ C ∈ fig2C'.filter (fun C ↦ (T ∩ C).Nonempty), fig2Pi C =
      (if (0 : Fin 3) ∈ T ∨ (1 : Fin 3) ∈ T then (3 : ℝ) else 0) +
        (if (1 : Fin 3) ∈ T ∨ (2 : Fin 3) ∈ T then 3 else 0) := by
    rw [Finset.sum_filter, fig2C', Finset.sum_pair (by decide)]
    simp [fig2Pi, hpair 0 1, hpair 1 2]
  rw [pricingObj_def, h1, h2]

lemma fig2_stage1_pricingObj_le_zero :
    ∀ T : Finset (Fin 3), pricingObj fig2Mu fig2Pi fig2C' T ≤ 0 := by
  intro T; rw [fig2_pricingObj_formula]
  by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
    by_cases h2 : (2 : Fin 3) ∈ T <;>
    (simp only [h0, h1, h2, or_true, or_false, ↓reduceIte]; norm_num)

private lemma fig2_isMinCut_of_bound (mu' : Fin 3 → ℝ) (hmu' : ∀ v : Fin 3, 0 ≤ mu' v)
    {S' : Finset (PricingNode (Fin 3) fig2C')} (hs : .source ∈ S') (ht : .sink ∉ S')
    (hle_sum : TauCeti.arrowSum (pricingCap mu' fig2Pi fig2C') S' S'ᶜ ≤ ∑ v : Fin 3, mu' v)
    (hub : ∀ T : Finset (Fin 3), pricingObj mu' fig2Pi fig2C' T ≤
      (∑ v : Fin 3, mu' v) - TauCeti.arrowSum (pricingCap mu' fig2Pi fig2C') S' S'ᶜ) :
    IsMinCut (pricingCap mu' fig2Pi fig2C') .source .sink S' := by
  have hpi : ∀ C ∈ fig2C', 0 ≤ fig2Pi C := fun _ _ ↦ by norm_num [fig2Pi]
  refine ⟨hs, ht, fun T' hsT' htT' ↦ ?_⟩
  by_cases hbig : TauCeti.arrowSum (pricingCap mu' fig2Pi fig2C') T' T'ᶜ <
      pricingBigM mu' fig2Pi fig2C'
  · have hfin := hasFiniteCut_of_arrowSum_lt_bigM hsT' htT' hmu' hpi hbig
    have hpp := arrowSum_pricingCap_eq_sub_ppILPObj mu' fig2Pi hfin
    have hge := pricingObj_ge_ppILPObj_cutToSubset mu' hpi hfin
    linarith [hub (cutToSubset T')]
  · linarith [hle_sum.trans_lt (sum_lt_pricingBigM hpi)]

/-- Stage 1 of Figure 2: `{.source}` (corresponding to `S = ∅`) is a minimum cut of capacity `3`,
even though `{0}` satisfies `-σ = -3 < -2 = pricingObj {0}`. -/
theorem fig2_stage1_minCut :
    IsMinCut (pricingCap fig2Mu fig2Pi fig2C') .source .sink {.source} ∧
      cutToSubset (C' := fig2C') {.source} = ∅ ∧
      TauCeti.arrowSum (pricingCap fig2Mu fig2Pi fig2C') {.source} {.source}ᶜ = 3 ∧
      pricingObj fig2Mu fig2Pi fig2C' {0} = -2 ∧
      -(3 : ℝ) < pricingObj fig2Mu fig2Pi fig2C' {0} := by
  have hsub : ({.source} : Finset (PricingNode (Fin 3) fig2C')) = subsetToCut fig2C' ∅ := by
    ext u; cases u <;> simp
  have hsum : ∑ v : Fin 3, fig2Mu v = 3 := by norm_num [fig2Mu, Fin.sum_univ_three]
  have hval : TauCeti.arrowSum (pricingCap fig2Mu fig2Pi fig2C') {.source} {.source}ᶜ = 3 := by
    rw [hsub, arrowSum_pricingCap_subsetToCut, pricingObj_empty, hsum, sub_zero]
  have hmin := fig2_isMinCut_of_bound (S' := {.source}) fig2Mu (fun _ ↦ zero_le_one)
    (Finset.mem_singleton_self _) (by simp) (by linarith) fun T ↦
      by linarith [fig2_stage1_pricingObj_le_zero T]
  have h0 : pricingObj fig2Mu fig2Pi fig2C' {0} = -2 := by rw [fig2_pricingObj_formula]; norm_num
  exact ⟨hmin, by ext v; simp, hval, h0, by linarith⟩

/-- Stage 2 cut for Figure 2 shifted at `v₀ = 0`: `{.source, .vertex 0, .clique {0, 1}}`. -/
def fig2S2Cut : Finset (PricingNode (Fin 3) fig2C') :=
  {.source, .vertex 0, .clique ⟨{0, 1}, by simp [fig2C']⟩}

/-- Stage 2 of Figure 2 shifted at `v₀ = 0`: `fig2S2Cut` (extracting `{0}`) is a minimum cut of
capacity `5 < 6`, strictly beating `S = ∅` and proving `-3 < pricingObj {0} = -2`. -/
theorem fig2_stage2_minCut :
    IsMinCut (pricingCap (muShift fig2Mu 3 0) fig2Pi fig2C') .source .sink fig2S2Cut ∧
      cutToSubset fig2S2Cut = ({0} : Finset (Fin 3)) ∧
      TauCeti.arrowSum (pricingCap (muShift fig2Mu 3 0) fig2Pi fig2C')
        fig2S2Cut fig2S2Cutᶜ = 5 ∧
      TauCeti.arrowSum (pricingCap (muShift fig2Mu 3 0) fig2Pi fig2C')
        {.source} {.source}ᶜ = 6 ∧
      (5 : ℝ) < 6 ∧ -(3 : ℝ) < pricingObj fig2Mu fig2Pi fig2C' {0} := by
  have hsub2 : fig2S2Cut = subsetToCut fig2C' ({0} : Finset (Fin 3)) := by
    ext u; cases u with
    | source | sink => simp [fig2S2Cut]
    | vertex v => fin_cases v <;> simp [fig2S2Cut]
    | clique C =>
      rcases C with ⟨C, hC⟩; simp only [fig2C', Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · simp [fig2S2Cut]
      · have hne : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
        simp [fig2S2Cut, Subtype.ext_iff, hne]
  have hsub0 : ({.source} : Finset (PricingNode (Fin 3) fig2C')) = subsetToCut fig2C' ∅ := by
    ext u; cases u <;> simp
  have hsum_mu : ∑ v : Fin 3, muShift fig2Mu 3 0 v = 6 := by
    simp only [Fin.sum_univ_three, muShift_apply, fig2Mu]; norm_num
  have hobj0 : pricingObj fig2Mu fig2Pi fig2C' {0} = -2 := by
    rw [fig2_pricingObj_formula]; norm_num
  have hval5 : TauCeti.arrowSum (pricingCap (muShift fig2Mu 3 0) fig2Pi fig2C')
      fig2S2Cut fig2S2Cutᶜ = 5 := by
    rw [hsub2, arrowSum_pricingCap_subsetToCut, pricingObj_muShift]
    simp only [Finset.mem_singleton, ↓reduceIte, hsum_mu, hobj0]; norm_num
  have hval6 : TauCeti.arrowSum (pricingCap (muShift fig2Mu 3 0) fig2Pi fig2C')
      {.source} {.source}ᶜ = 6 := by
    rw [hsub0, arrowSum_pricingCap_subsetToCut, pricingObj_empty, sub_zero]; exact hsum_mu
  have hmax1 : ∀ T : Finset (Fin 3), pricingObj (muShift fig2Mu 3 0) fig2Pi fig2C' T ≤ 1 := by
    intro T; rw [pricingObj_muShift, fig2_pricingObj_formula]
    by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
      by_cases h2 : (2 : Fin 3) ∈ T <;>
      (simp only [h0, h1, h2, or_true, or_false, ↓reduceIte]; norm_num)
  have hmin := fig2_isMinCut_of_bound (S' := fig2S2Cut) (muShift fig2Mu 3 0)
    (muShift_nonneg 0 (fun _ ↦ zero_le_one) (by norm_num))
    (by simp [fig2S2Cut]) (by simp [fig2S2Cut]) (by linarith) fun T ↦ by linarith [hmax1 T]
  exact ⟨hmin, by rw [hsub2, cutToSubset_subsetToCut], hval5, hval6, by norm_num, by linarith⟩

end Figure2

end TwoStagePricing

section BranchingPricing
variable {V : Type*}

/-- Arc family of the branching auxiliary pricing network for branching sets `X₁` (`x_v = 1`)
and `X₀` (`x_v = 0`), adding `v → t` for `v ∈ X₁` and `w → v` for `v ∈ X₀`, `G.Adj v w`. -/
@[expose] def BranchPricingArrow (V : Type*) (G : SimpleGraph V) (C' : Finset (Finset V))
    (X₁ X₀ : Finset V) : PricingNode V C' → PricingNode V C' → Type
  | .source, .vertex _ => PUnit | .clique _, .sink => PUnit
  | .vertex v, .clique C => PLift (v ∈ C.1) | .vertex v, .sink => PLift (v ∈ X₁)
  | .vertex w, .vertex v => PLift (v ∈ X₀ ∧ G.Adj v w) | _, _ => PEmpty

/-- `Fintype` instance on `BranchPricingArrow V G C' X₁ X₀ u w`. -/
noncomputable instance instFintypeBranchPricingArrow {G : SimpleGraph V} {C' : Finset (Finset V)}
    {X₁ X₀ : Finset V} : ∀ u w : PricingNode V C', Fintype (BranchPricingArrow V G C' X₁ X₀ u w)
  | .source, .vertex _ => inferInstanceAs (Fintype PUnit)
  | .clique _, .sink => inferInstanceAs (Fintype PUnit)
  | .vertex _, .clique _ | .vertex _, .sink | .vertex _, .vertex _ =>
    @Fintype.ofFinite _ (@Finite.of_subsingleton _ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩)
  | .source, .source | .source, .sink | .source, .clique _ | .sink, .source | .sink, .sink
  | .sink, .vertex _ | .sink, .clique _ | .vertex _, .source | .clique _, .source
  | .clique _, .vertex _ | .clique _, .clique _ => inferInstanceAs (Fintype PEmpty)

/-- Capacity assignment on `BranchPricingArrow V G C' X₁ X₀`, giving `pricingBigM` to the
clique precedence arcs and branching arcs. -/
def branchPricingCap [Fintype V] (G : SimpleGraph V) (C' : Finset (Finset V))
    (X₁ X₀ : Finset V) (mu : V → ℝ) (pi : Finset V → ℝ) :
    TauCeti.Assignment (BranchPricingArrow V G C' X₁ X₀) ℝ
  | .source, .vertex v, _ => mu v | .clique C, .sink, _ => pi C.1
  | .vertex _, .clique _, _ | .vertex _, .sink, _ | .vertex _, .vertex _, _ =>
    pricingBigM mu pi C'
  | .source, .source, e | .source, .sink, e | .source, .clique _, e | .sink, .source, e
  | .sink, .sink, e | .sink, .vertex _, e | .sink, .clique _, e | .vertex _, .source, e
  | .clique _, .source, e | .clique _, .vertex _, e | .clique _, .clique _, e => PEmpty.elim e
lemma branchPricingCap_def [Fintype V] (G : SimpleGraph V) (C' : Finset (Finset V))
    (X₁ X₀ : Finset V) (mu : V → ℝ) (pi : Finset V → ℝ) :
    branchPricingCap G C' X₁ X₀ mu pi =
      (fun u w (e : BranchPricingArrow V G C' X₁ X₀ u w) ↦ match u, w, e with
        | .source, .vertex v, _ => mu v | .clique C, .sink, _ => pi C.1
        | .vertex _, .clique _, _ | .vertex _, .sink, _ | .vertex _, .vertex _, _ =>
          pricingBigM mu pi C'
        | .source, .source, e | .source, .sink, e | .source, .clique _, e | .sink, .source, e
        | .sink, .sink, e | .sink, .vertex _, e | .sink, .clique _, e | .vertex _, .source, e
        | .clique _, .source, e | .clique _, .vertex _, e | .clique _, .clique _, e =>
          PEmpty.elim e) := by rfl
@[simp, grind =] lemma branchPricingCap_source_vertex [Fintype V] (G : SimpleGraph V)
    (C' : Finset (Finset V)) (X₁ X₀ : Finset V) (mu : V → ℝ) (pi : Finset V → ℝ) (v : V)
    (e : BranchPricingArrow V G C' X₁ X₀ .source (.vertex v)) :
    branchPricingCap G C' X₁ X₀ mu pi e = mu v := by rfl
@[simp, grind =] lemma branchPricingCap_clique_sink [Fintype V] (G : SimpleGraph V)
    (C' : Finset (Finset V)) (X₁ X₀ : Finset V) (mu : V → ℝ) (pi : Finset V → ℝ) (C : C')
    (e : BranchPricingArrow V G C' X₁ X₀ (.clique C) .sink) :
    branchPricingCap G C' X₁ X₀ mu pi e = pi C.1 := by rfl
@[simp, grind =] lemma branchPricingCap_vertex_clique [Fintype V] (G : SimpleGraph V)
    (C' : Finset (Finset V)) (X₁ X₀ : Finset V) (mu : V → ℝ) (pi : Finset V → ℝ) (v : V)
    (C : C') (e : BranchPricingArrow V G C' X₁ X₀ (.vertex v) (.clique C)) :
    branchPricingCap G C' X₁ X₀ mu pi e = pricingBigM mu pi C' := by rfl
@[simp, grind =] lemma branchPricingCap_vertex_sink [Fintype V] (G : SimpleGraph V)
    (C' : Finset (Finset V)) (X₁ X₀ : Finset V) (mu : V → ℝ) (pi : Finset V → ℝ) (v : V)
    (e : BranchPricingArrow V G C' X₁ X₀ (.vertex v) .sink) :
    branchPricingCap G C' X₁ X₀ mu pi e = pricingBigM mu pi C' := by rfl
@[simp, grind =] lemma branchPricingCap_vertex_vertex [Fintype V] (G : SimpleGraph V)
    (C' : Finset (Finset V)) (X₁ X₀ : Finset V) (mu : V → ℝ) (pi : Finset V → ℝ) (w v : V)
    (e : BranchPricingArrow V G C' X₁ X₀ (.vertex w) (.vertex v)) :
    branchPricingCap G C' X₁ X₀ mu pi e = pricingBigM mu pi C' := by rfl

lemma branchPricingCap_nonneg [Fintype V] (G : SimpleGraph V) {C' : Finset (Finset V)}
    (X₁ X₀ : Finset V) {mu : V → ℝ} {pi : Finset V → ℝ}
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C) :
    0 ≤ branchPricingCap G C' X₁ X₀ mu pi := by
  have hM : 0 ≤ pricingBigM mu pi C' :=
    (Finset.sum_nonneg fun v _ ↦ hmu v).trans (sum_lt_pricingBigM hpi).le
  intro u w e; cases u <;> cases w <;> try exact PEmpty.elim e
  · exact hmu _
  · rw [branchPricingCap_vertex_sink]; exact hM
  · rw [branchPricingCap_vertex_vertex]; exact hM
  · rw [branchPricingCap_vertex_clique]; exact hM
  · rename_i C; exact hpi C.1 C.2

/-- A subset `S` respects branching decisions `(X₁, X₀)` when `S` is disjoint from `X₁` and
no vertex `v ∈ X₀` lies in the open neighborhood `N(S) \ S`. -/
def IsBranchValidSubset (G : SimpleGraph V) (X₁ X₀ S : Finset V) : Prop :=
  Disjoint S X₁ ∧ ∀ v ∈ X₀, ∀ w ∈ S, G.Adj v w → v ∈ S
lemma isBranchValidSubset_def (G : SimpleGraph V) (X₁ X₀ S : Finset V) :
    IsBranchValidSubset G X₁ X₀ S =
      (Disjoint S X₁ ∧ ∀ v ∈ X₀, ∀ w ∈ S, G.Adj v w → v ∈ S) := by rfl
@[simp, grind =] lemma isBranchValidSubset_iff {G : SimpleGraph V} {X₁ X₀ S : Finset V} :
    IsBranchValidSubset G X₁ X₀ S ↔
      Disjoint S X₁ ∧ ∀ v ∈ X₀, ∀ w ∈ S, G.Adj v w → v ∈ S := by rfl
lemma isBranchValidSubset_empty (G : SimpleGraph V) (X₁ X₀ : Finset V) :
    IsBranchValidSubset G X₁ X₀ ∅ :=
  ⟨Finset.disjoint_empty_left X₁, fun _ _ _ hw ↦ (Finset.notMem_empty _ hw).elim⟩

/-- Finite-capacity cut predicate in the branching pricing network. -/
def HasFiniteBranchCut (V : Type*) (G : SimpleGraph V) (C' : Finset (Finset V))
    (X₁ X₀ : Finset V) (S' : Finset (PricingNode V C')) : Prop :=
  HasFiniteCut V C' S' ∧ (∀ v ∈ X₁, PricingNode.vertex v ∉ S') ∧
    (∀ v ∈ X₀, ∀ w : V, G.Adj v w → PricingNode.vertex w ∈ S' → PricingNode.vertex v ∈ S')
lemma hasFiniteBranchCut_def (V : Type*) (G : SimpleGraph V) (C' : Finset (Finset V))
    (X₁ X₀ : Finset V) (S' : Finset (PricingNode V C')) :
    HasFiniteBranchCut V G C' X₁ X₀ S' = (HasFiniteCut V C' S' ∧
      (∀ v ∈ X₁, PricingNode.vertex v ∉ S') ∧
      (∀ v ∈ X₀, ∀ w : V, G.Adj v w → PricingNode.vertex w ∈ S' →
        PricingNode.vertex v ∈ S')) := by rfl
@[simp, grind =] lemma hasFiniteBranchCut_iff {V : Type*} {G : SimpleGraph V}
    {C' : Finset (Finset V)} {X₁ X₀ : Finset V} {S' : Finset (PricingNode V C')} :
    HasFiniteBranchCut V G C' X₁ X₀ S' ↔ HasFiniteCut V C' S' ∧
      (∀ v ∈ X₁, PricingNode.vertex v ∉ S') ∧
      (∀ v ∈ X₀, ∀ w : V, G.Adj v w → PricingNode.vertex w ∈ S' →
        PricingNode.vertex v ∈ S') := by rfl
lemma hasFiniteBranchCut_subsetToCut [DecidableEq V] {G : SimpleGraph V}
    (C' : Finset (Finset V)) {X₁ X₀ S : Finset V} (hS : IsBranchValidSubset G X₁ X₀ S) :
    HasFiniteBranchCut V G C' X₁ X₀ (subsetToCut C' S) := by
  refine ⟨hasFiniteCut_subsetToCut C' S, fun v hv ↦ ?_, fun v hv w hadj hw ↦ ?_⟩
  · rw [mem_subsetToCut_vertex]; exact Finset.disjoint_right.mp hS.1 hv
  · rw [mem_subsetToCut_vertex] at hw ⊢; exact hS.2 v hv w hw hadj

/-- **Branching soundness (cluster partitions):** every disconnected cluster family `P` of a
`k`-vertex cut `V₀` respecting `X₁ ⊆ V₀` and `Disjoint X₀ V₀` consists exclusively of subsets
satisfying `IsBranchValidSubset G X₁ X₀`. -/
theorem clusterFamily_respects_branching [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {V₀ X₁ X₀ : Finset V} {P : Finset (Finset V)}
    (hP : IsDisconnectedClusterFamily G k V₀ P) (hX₁ : X₁ ⊆ V₀) (hX₀ : Disjoint X₀ V₀) :
    ∀ S ∈ P, IsBranchValidSubset G X₁ X₀ S := by
  obtain ⟨_, _, _, hPunion, hPadj⟩ := hP
  refine fun S hS ↦ ⟨Finset.disjoint_left.mpr fun v hvS hvX₁ ↦ ?_,
    fun v hvX₀ w hwS hadj ↦ ?_⟩
  · exact (Finset.mem_compl.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨S, hS, hvS⟩)) (hX₁ hvX₁)
  · have hv_compl : v ∈ V₀ᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hX₀ hvX₀)
    rw [← hPunion] at hv_compl; obtain ⟨S', hS', hvS'⟩ := Finset.mem_biUnion.mp hv_compl
    by_cases hne : S = S'; exacts [hne ▸ hvS', (hPadj S hS S' hS' hne w hwS v hvS' hadj.symm).elim]

/-- For `1 ≤ k`, every `k`-vertex cut `V₀` respecting `X₁ ⊆ V₀` and `Disjoint X₀ V₀` admits a
disconnected cluster family `P` whose clusters satisfy `IsBranchValidSubset G X₁ X₀`. -/
theorem isKVertexCut_exists_clusterFamily_respecting_branching [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {V₀ X₁ X₀ : Finset V}
    (hcut : IsKVertexCut G k V₀) (hX₁ : X₁ ⊆ V₀) (hX₀ : Disjoint X₀ V₀) :
    ∃ P : Finset (Finset V),
      IsDisconnectedClusterFamily G k V₀ P ∧ ∀ S ∈ P, IsBranchValidSubset G X₁ X₀ S := by
  obtain ⟨P, hP⟩ := (isKVertexCut_iff_exists_clusterFamily hk).mp hcut
  exact ⟨P, hP, clusterFamily_respects_branching hP hX₁ hX₀⟩

/-- **Continuous LP branching soundness (`x_v = 0`):** in any continuous solution `(x, λ)` with
edge-covering cliques `C'` and `x_v = 0` for `v ∈ X₀`, every active cluster `S` (`λ_S > 0`)
cannot have `v ∈ N(S) \ S`. -/
theorem continuousRMP_branching_x0_valid [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C' : Finset (Finset V)} (hC' : IsEdgeCoveringCliques G C') {X₀ : Finset V}
    {x : V → ℝ} {lam : Finset V → ℝ} (hlam : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S)
    (hv_ge : ∀ v : V, 1 ≤ ∑ S ∈ vertexSubsets v, lam S + x v)
    (hC_le : ∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)
    (hx₀ : ∀ v ∈ X₀, x v = 0) :
    ∀ S ∈ nonemptySubsets V, 0 < lam S → ∀ v ∈ X₀, ∀ w ∈ S, G.Adj v w → v ∈ S := by
  intro S₀ hS₀mem hpos v hvX₀ w hwS₀ hadj; by_contra hvnot
  have hv1 : 1 ≤ ∑ S ∈ vertexSubsets v, lam S := by linarith [hv_ge v, hx₀ v hvX₀]
  obtain ⟨C, hCC', hvC, hwC⟩ := hC'.2 hadj
  have hsub : vertexSubsets v ⊆ intersectingSubsets C := fun S hS ↦
    let hvS := mem_vertexSubsets_iff.mp hS
    mem_intersectingSubsets_iff.mpr ⟨⟨v, hvS⟩, v, Finset.mem_inter.mpr ⟨hvS, hvC⟩⟩
  have hS₀not : S₀ ∉ vertexSubsets v := fun h ↦ hvnot (mem_vertexSubsets_iff.mp h)
  have hS₀in : S₀ ∈ intersectingSubsets C := mem_intersectingSubsets_iff.mpr
    ⟨mem_nonemptySubsets_iff.mp hS₀mem, w, Finset.mem_inter.mpr ⟨hwS₀, hwC⟩⟩
  have hle : lam S₀ + ∑ S ∈ vertexSubsets v, lam S ≤ ∑ S ∈ intersectingSubsets C, lam S := by
    rw [← Finset.sum_insert hS₀not]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hS₀in hsub)
      fun S hS _ ↦ hlam S (mem_nonemptySubsets_iff.mpr (mem_intersectingSubsets_iff.mp hS).1)
  linarith [hC_le C hCC']

/-- **RMP LP branching soundness (`x_v = 0`):** every active column `S` in a feasible RMP LP
solution with `x_v = 0` on `X₀` satisfies `∀ v ∈ X₀, ∀ w ∈ S, G.Adj v w → v ∈ S`. -/
theorem rmp_branching_x0_valid [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Sbar C' : Finset (Finset V)} (hC' : IsEdgeCoveringCliques G C') {k : ℕ} {X₀ : Finset V}
    {x : V → ℝ} {lam : Finset V → ℝ} (hfeas : IsRMPLPFeasible Sbar C' k x lam)
    (hx₀ : ∀ v ∈ X₀, x v = 0) :
    ∀ S ∈ nonemptySubsets V, 0 < lam S → ∀ v ∈ X₀, ∀ w ∈ S, G.Adj v w → v ∈ S := by
  rw [isRMPLPFeasible_def] at hfeas
  obtain ⟨hsupp, _, hl_nn, _, hv_ge, hC_le⟩ := hfeas
  have hlam : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S := fun S _ ↦ by
    by_cases hS : S ∈ Sbar; exacts [hl_nn S hS, (hsupp S hS).ge]
  refine continuousRMP_branching_x0_valid hC' hlam (fun v ↦ ?_) (fun C hC ↦ ?_) hx₀
  · have heq : ∑ S ∈ Sbar ∩ vertexSubsets v, lam S = ∑ S ∈ vertexSubsets v, lam S :=
      Finset.sum_subset Finset.inter_subset_right fun S _ hn ↦
        hsupp S fun hS ↦ hn (Finset.mem_inter.mpr ⟨hS, ‹_›⟩)
    linarith [hv_ge v]
  · have heq : ∑ S ∈ Sbar ∩ intersectingSubsets C, lam S = ∑ S ∈ intersectingSubsets C, lam S :=
      Finset.sum_subset Finset.inter_subset_right fun S _ hn ↦
        hsupp S fun hS ↦ hn (Finset.mem_inter.mpr ⟨hS, ‹_›⟩)
    linarith [hC_le C hC]

/-- **Branching soundness (`x_v = 1`):** in `IsZigBaseStarEqVertexSol` with `x_v = 1` on `X₁`,
every active cluster `S` (`λ_S > 0`) is disjoint from `X₁`. -/
theorem zigBaseStarEqVertex_branching_x1_valid [Fintype V] [DecidableEq V]
    {C' : Finset (Finset V)} {k : ℕ} {X₁ : Finset V} {x : V → ℝ} {lam : Finset V → ℝ}
    (hsol : IsZigBaseStarEqVertexSol C' k x lam) (hx₁ : ∀ v ∈ X₁, x v = 1) :
    ∀ S ∈ nonemptySubsets V, 0 < lam S → Disjoint S X₁ := by
  rw [isZigBaseStarEqVertexSol_def] at hsol
  obtain ⟨_, _, hl_nn, _, hv_eq, _⟩ := hsol
  intro S₀ _ hpos; refine Finset.disjoint_left.mpr fun v hvS₀ hvX₁ ↦ ?_
  have hsum0 : ∑ S ∈ vertexSubsets v, lam S = 0 := by linarith [hv_eq v, hx₁ v hvX₁]
  have hle := Finset.single_le_sum
    (fun S hS ↦ hl_nn S (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hS⟩))
    (mem_vertexSubsets_iff.mpr hvS₀)
  linarith

/-- Any `s`–`t` cut in the branching network of capacity `< pricingBigM` satisfies
`HasFiniteBranchCut`. -/
theorem hasFiniteBranchCut_of_arrowSum_lt_bigM [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C' : Finset (Finset V)} {X₁ X₀ : Finset V} {mu : V → ℝ} {pi : Finset V → ℝ}
    {S' : Finset (PricingNode V C')} (hs : PricingNode.source ∈ S')
    (ht : PricingNode.sink ∉ S') (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    (hlt : TauCeti.arrowSum (branchPricingCap G C' X₁ X₀ mu pi) S' S'ᶜ <
      pricingBigM mu pi C') :
    HasFiniteBranchCut V G C' X₁ X₀ S' := by
  have hcap := branchPricingCap_nonneg G X₁ X₀ hmu hpi
  refine ⟨⟨hs, ht, fun C v hvC hvS ↦ by_contra fun hCn ↦ ?_⟩,
    fun v hvX₁ hvS ↦ ?_, fun v hvX₀ w hadj hwS ↦ by_contra fun hvnot ↦ ?_⟩
  · let e : BranchPricingArrow V G C' X₁ X₀ (.vertex v) (.clique C) := PLift.up hvC
    have hle := TauCeti.apply_le_arrowSum hcap hvS (Finset.mem_compl.mpr hCn) e
    rw [branchPricingCap_vertex_clique] at hle; linarith
  · let e : BranchPricingArrow V G C' X₁ X₀ (.vertex v) .sink := PLift.up hvX₁
    have hle := TauCeti.apply_le_arrowSum hcap hvS (Finset.mem_compl.mpr ht) e
    rw [branchPricingCap_vertex_sink] at hle; linarith
  · let e : BranchPricingArrow V G C' X₁ X₀ (.vertex w) (.vertex v) := PLift.up ⟨hvX₀, hadj⟩
    have hle := TauCeti.apply_le_arrowSum hcap hwS (Finset.mem_compl.mpr hvnot) e
    rw [branchPricingCap_vertex_vertex] at hle; linarith

/-- Cut capacity identity in the branching pricing network for any `HasFiniteBranchCut`. -/
theorem arrowSum_branchPricingCap_eq_sub_ppILPObj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C' : Finset (Finset V)} {X₁ X₀ : Finset V} (mu : V → ℝ)
    (pi : Finset V → ℝ) {S' : Finset (PricingNode V C')}
    (hS' : HasFiniteBranchCut V G C' X₁ X₀ S') :
    let p := cutToPPILPRelaxed C' S'
    TauCeti.arrowSum (branchPricingCap G C' X₁ X₀ mu pi) S' S'ᶜ =
      (∑ v : V, mu v) - ppILPObj mu pi C' p.1 p.2 := by
  refine sum_pricingNode_arrow_eq_sub hS'.1.1 hS'.1.2.1
    (fun v ↦ ⟨PUnit.unit, fun _ ↦ rfl,
      branchPricingCap_source_vertex G C' X₁ X₀ mu pi v PUnit.unit⟩)
    (fun C ↦ ⟨PUnit.unit, fun _ ↦ rfl,
      branchPricingCap_clique_sink G C' X₁ X₀ mu pi C PUnit.unit⟩)
    fun u w hu hw hsv hct e ↦ ?_
  cases u <;> cases w <;> try exact PEmpty.elim e
  · exact (hsv _ ⟨rfl, rfl⟩).elim
  · exact hS'.2.1 _ e.down hu
  · exact hw (hS'.2.2 _ e.down.1 _ e.down.2 hu)
  · exact hw (hS'.1.2.2 _ _ e.down hu)
  · exact (hct _ ⟨rfl, rfl⟩).elim

lemma arrowSum_branchPricingCap_subsetToCut [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C' : Finset (Finset V)) {X₁ X₀ S : Finset V} (mu : V → ℝ) (pi : Finset V → ℝ)
    (hS : IsBranchValidSubset G X₁ X₀ S) :
    TauCeti.arrowSum (branchPricingCap G C' X₁ X₀ mu pi) (subsetToCut C' S)
        (subsetToCut C' S)ᶜ =
      (∑ v : V, mu v) - pricingObj mu pi C' S := by
  rw [arrowSum_branchPricingCap_eq_sub_ppILPObj mu pi (hasFiniteBranchCut_subsetToCut C' hS),
    ppILPObj_cutToPPILPRelaxed_subsetToCut]

/-- Any min-cut `S'` in the branching pricing network yields a subset `S := cutToSubset S'`
satisfying `IsBranchValidSubset G X₁ X₀ S` and maximizing `pricingObj mu pi C'` over all
branch-valid subsets. -/
theorem branchPricing_cutToSubset_max_of_isMinCut [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C' : Finset (Finset V)} {X₁ X₀ : Finset V} {mu : V → ℝ}
    {pi : Finset V → ℝ} (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    {S' : Finset (PricingNode V C')}
    (hmin : IsMinCut (branchPricingCap G C' X₁ X₀ mu pi) .source .sink S') :
    HasFiniteBranchCut V G C' X₁ X₀ S' ∧
      IsBranchValidSubset G X₁ X₀ (cutToSubset S') ∧
      pricingObj mu pi C' (cutToSubset S') =
        (∑ v : V, mu v) - TauCeti.arrowSum (branchPricingCap G C' X₁ X₀ mu pi) S' S'ᶜ ∧
      (∀ S₀ : Finset V, IsBranchValidSubset G X₁ X₀ S₀ →
        pricingObj mu pi C' S₀ ≤ pricingObj mu pi C' (cutToSubset S')) :=
  cutToSubset_max_of_isMinCut_core (P := IsBranchValidSubset G X₁ X₀) hpi
    (isBranchValidSubset_empty G X₁ X₀) hmin
    (hasFiniteBranchCut_of_arrowSum_lt_bigM hmin.1 hmin.2.1 hmu hpi) (fun h ↦ h.1)
    (fun h ↦ ⟨Finset.disjoint_left.mpr fun v hvS hvX₁ ↦ h.2.1 v hvX₁ (mem_cutToSubset_iff.mp hvS),
      fun v hvX₀ w hwS hadj ↦ mem_cutToSubset_iff.mpr
        (h.2.2 v hvX₀ w hadj (mem_cutToSubset_iff.mp hwS))⟩)
    (arrowSum_branchPricingCap_eq_sub_ppILPObj mu pi)
    fun _ hS₀ ↦ arrowSum_branchPricingCap_subsetToCut C' mu pi hS₀

/-- **Branching max-flow/min-cut pricing theorem (`PREPRINT_V2.tex` Section 3.1.3):**
whenever `μ ≥ 0` and `π ≥ 0` on `C'`, max-flow/min-cut on `BranchPricingArrow` finds a
branch-valid subset `S := cutToSubset S'` maximizing `pricingObj mu pi C'` over all
`S₀ : Finset V` satisfying `IsBranchValidSubset G X₁ X₀ S₀`. -/
theorem branchPricing_minCut_equiv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C' : Finset (Finset V)} {X₁ X₀ : Finset V} {mu : V → ℝ} {pi : Finset V → ℝ}
    (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C) :
    ∃ (f : TauCeti.Flow (branchPricingCap G C' X₁ X₀ mu pi) .source .sink)
      (S' : Finset (PricingNode V C')),
      HasFiniteBranchCut V G C' X₁ X₀ S' ∧
      IsMinCut (branchPricingCap G C' X₁ X₀ mu pi) .source .sink S' ∧
      f.val = TauCeti.arrowSum (branchPricingCap G C' X₁ X₀ mu pi) S' S'ᶜ ∧
      let S := cutToSubset S'
      IsBranchValidSubset G X₁ X₀ S ∧
      pricingObj mu pi C' S = (∑ v : V, mu v) - f.val ∧
      (∀ S₀ : Finset V, IsBranchValidSubset G X₁ X₀ S₀ →
        pricingObj mu pi C' S₀ ≤ pricingObj mu pi C' S) ∧
      (S.Nonempty → S ∈ nonemptySubsets V ∧
        ∀ S₀ ∈ nonemptySubsets V, IsBranchValidSubset G X₁ X₀ S₀ →
          pricingObj mu pi C' S₀ ≤ pricingObj mu pi C' S) := by
  have hcap := branchPricingCap_nonneg G X₁ X₀ hmu hpi
  obtain ⟨f, S', hs, ht, hval⟩ :=
    TauCeti.Flow.exists_val_eq_arrowSum pricingNode_source_ne_sink hcap
  have hmin : IsMinCut (branchPricingCap G C' X₁ X₀ mu pi) .source .sink S' :=
    (isMinCut_iff_exists_flow_val_eq pricingNode_source_ne_sink hcap S').mpr ⟨hs, ht, f, hval⟩
  obtain ⟨hfin, hvalid, heq, hmax⟩ := branchPricing_cutToSubset_max_of_isMinCut hmu hpi hmin
  refine ⟨f, S', hfin, hmin, hval, ?_⟩; intro S
  exact ⟨hvalid, by rw [heq, hval], hmax, fun hSne ↦
    ⟨mem_nonemptySubsets_iff.mpr hSne, fun S₀ _ hS₀ ↦ hmax S₀ hS₀⟩⟩

/-- **Stage 2 branching pricing theorem (`0 < σ`, `v₀ ∉ X₁`):** if some nonempty branch-valid
subset `S₀` satisfies `-σ < pricingObj mu pi C' S₀`, then there exists `v₀ ∉ X₁` such that in the
shifted branching network `(muShift mu sigma v₀, pi)`, every min-cut `S'` extracts a nonempty
branch-valid subset `T` containing `v₀` with `-σ < pricingObj mu pi C' T` and maximizing
`pricingObj mu pi C'` over all nonempty branch-valid subsets. -/
theorem stage2_branchPricing_thm [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C' : Finset (Finset V)} {X₁ X₀ : Finset V} {mu : V → ℝ} {pi : Finset V → ℝ}
    {sigma : ℝ} (hsigma : 0 < sigma) (hmu : ∀ v : V, 0 ≤ mu v) (hpi : ∀ C ∈ C', 0 ≤ pi C)
    (hex : ∃ S₀ ∈ nonemptySubsets V,
      IsBranchValidSubset G X₁ X₀ S₀ ∧ -sigma < pricingObj mu pi C' S₀) :
    ∃ v₀ : V, v₀ ∉ X₁ ∧ ∀ S' : Finset (PricingNode V C'),
      IsMinCut (branchPricingCap G C' X₁ X₀ (muShift mu sigma v₀) pi) .source .sink S' →
        let T := cutToSubset S'
        v₀ ∈ T ∧ T ∈ nonemptySubsets V ∧ IsBranchValidSubset G X₁ X₀ T ∧
          -sigma < pricingObj mu pi C' T ∧
          ∀ S ∈ nonemptySubsets V, IsBranchValidSubset G X₁ X₀ S →
            pricingObj mu pi C' S ≤ pricingObj mu pi C' T := by
  classical
  obtain ⟨S₀, hS₀mem, hS₀val, hS₀gt⟩ := hex
  let validFam := (nonemptySubsets V).filter fun S ↦ IsBranchValidSubset G X₁ X₀ S
  have hS₀fam : S₀ ∈ validFam := Finset.mem_filter.mpr ⟨hS₀mem, hS₀val⟩
  obtain ⟨Sstar, hSstar_fam, hSstar_max⟩ :=
    validFam.exists_max_image (pricingObj mu pi C') ⟨S₀, hS₀fam⟩
  obtain ⟨hSstar_ne, hSstar_val⟩ := Finset.mem_filter.mp hSstar_fam
  obtain ⟨v₀, hv₀⟩ := mem_nonemptySubsets_iff.mp hSstar_ne
  refine ⟨v₀, Finset.disjoint_left.mp hSstar_val.1 hv₀, fun S' hmin ↦ ?_⟩
  obtain ⟨_, hTval, _, hmax'⟩ :=
    branchPricing_cutToSubset_max_of_isMinCut (muShift_nonneg v₀ hmu hsigma.le) hpi hmin
  intro T
  obtain ⟨hv₀T, hTne, hTgt, hTmax⟩ := stage2_forcing_core hsigma hv₀ hTval
    (lt_of_lt_of_le hS₀gt (hSstar_max S₀ hS₀fam))
    (fun S hSne hSval ↦
      hSstar_max S (Finset.mem_filter.mpr ⟨mem_nonemptySubsets_iff.mpr hSne, hSval⟩))
    (hmax' Sstar hSstar_val)
  exact ⟨hv₀T, mem_nonemptySubsets_iff.mpr hTne, hTval, hTgt,
    fun S hS hSval ↦ hTmax S (mem_nonemptySubsets_iff.mp hS) hSval⟩

/-- Two-stage branching separation equivalence (`0 < σ`, Stage 2 searches over `v₀ ∉ X₁`). -/
theorem exists_violated_branchPricing_iff_twoStage [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C' : Finset (Finset V)} {X₁ X₀ : Finset V} {mu : V → ℝ}
    {pi : Finset V → ℝ} {sigma : ℝ} (hsigma : 0 < sigma) (hmu : ∀ v : V, 0 ≤ mu v)
    (hpi : ∀ C ∈ C', 0 ≤ pi C) :
    (∃ S ∈ nonemptySubsets V, IsBranchValidSubset G X₁ X₀ S ∧ -sigma < pricingObj mu pi C' S) ↔
      (∃ S' : Finset (PricingNode V C'),
        IsMinCut (branchPricingCap G C' X₁ X₀ mu pi) .source .sink S' ∧
          (cutToSubset S').Nonempty ∧ -sigma < pricingObj mu pi C' (cutToSubset S')) ∨
      (∃ v₀ : V, v₀ ∉ X₁ ∧ ∃ S' : Finset (PricingNode V C'),
        IsMinCut (branchPricingCap G C' X₁ X₀ (muShift mu sigma v₀) pi) .source .sink S' ∧
          (cutToSubset S').Nonempty ∧ -sigma < pricingObj mu pi C' (cutToSubset S')) := by
  constructor
  · intro hex
    obtain ⟨v₀, hv₀X₁, hv₀⟩ := stage2_branchPricing_thm hsigma hmu hpi hex
    obtain ⟨_, S', _, hmin, _, _, _, _, _⟩ := branchPricing_minCut_equiv (G := G) (C' := C')
      (X₁ := X₁) (X₀ := X₀) (muShift_nonneg v₀ hmu hsigma.le) hpi
    obtain ⟨_, hTmem, _, hTgt, _⟩ := hv₀ S' hmin
    exact Or.inr ⟨v₀, hv₀X₁, S', hmin, mem_nonemptySubsets_iff.mp hTmem, hTgt⟩
  · rintro (⟨S', hmin, hne, hgt⟩ | ⟨v₀, _, S', hmin, hne, hgt⟩)
    · exact ⟨cutToSubset S', mem_nonemptySubsets_iff.mpr hne,
        (branchPricing_cutToSubset_max_of_isMinCut hmu hpi hmin).2.1, hgt⟩
    · exact ⟨cutToSubset S', mem_nonemptySubsets_iff.mpr hne,
        (branchPricing_cutToSubset_max_of_isMinCut (muShift_nonneg v₀ hmu hsigma.le)
          hpi hmin).2.1, hgt⟩

end BranchingPricing

end Papers.arxiv_2602_04984
