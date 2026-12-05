module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo E. Coniglio, Rafael Ongaratto, "A
   taxonomy for controlling (in)consistency", arXiv:2604.18766,
   https://arxiv.org/abs/2604.18766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18766.Semantics
public import Papers.arxiv_2604_18766.Syntax

/-!
# Soundness and Completeness for $L_1^k$, $\mathrm{mbCciw}$, $L_0^0$, and $L_0^1$

This module formalizes the basic Logics of Controlled Consistency ($L_1^0, L_1^1, L_1^2$) via
bivaluations and 5-valued swap structures, as well as the 3-valued swap-structure semantics for
$\mathrm{mbCciw}$, $L_0^0 = \mathrm{mbCci}$, $L_0^1 = \mathrm{Cie}$, and $\mathrm{Cbr}$ from
Coniglio and Ongaratto (`arXiv:2604.18766`).

## Main definitions

* `IsL10Val`, `ValEntailsL10`: bivaluations for $L_1^0$ (Definition `\label{valuation function}`).
* `IsL11Val`, `ValEntailsL11`: bivaluations for $L_1^1$.
* `IsL12Val`, `ValEntailsL12`: bivaluations for $L_1^2$.
* `snapshotOfL10Val`: canonical $\mathcal{M}_1^0$-valuation induced by an $L_1^0$-bivaluation.
* `canonicalSnapshot2`: canonical 3-valued mapping induced by a maximal non-trivial set.

## Main results

* `soundness_L10` (Theorem `\label{soundness}`): $\Gamma \vdash_{L_1^0} \alpha \implies
  \Gamma \vDash_{\mathcal{M}_1^0} \alpha$.
* `maximalNonTrivial_induces_L10Val` (Theorem `\label{valuation2}`): a maximal non-trivial set
  in $L_1^0$ induces an $L_1^0$-bivaluation.
* `completeness_val_L10` (Theorem `\label{completeness-val}`): completeness of $L_1^0$ w.r.t.
  bivaluations.
* `representation_L10` (Theorem `\label{representation theorem}`): every $L_1^0$-bivaluation
  induces an equivalent valuation over $\mathcal{M}_1^0$.
* `completeness_L10` (Theorem `\label{completeness}`): completeness of $L_1^0$ w.r.t.
  $\mathcal{M}_1^0$.
* `soundness_L11`, `completeness_val_L11`, `completeness_L11`: soundness and completeness of
  $L_1^1$ w.r.t. bivaluations and $\mathcal{M}_1^1$.
* `soundness_completeness_L12`: soundness and completeness of $L_1^2$ w.r.t. $\mathcal{M}_1^2$.
* `soundness_completeness_mbCciw`, `mbCciw_not_deriv_circIter`, `soundness_completeness_L00`,
  `soundness_completeness_L01`, `soundness_completeness_Cbr`: semantics of $\mathrm{mbCciw}$,
  $L_0^0$, $L_0^1$, and $\mathrm{Cbr}$.
-/

public section

namespace Papers.arxiv_2604_18766

universe u

section L1k

variable {Atom : Type u}

/-! ### Soundness of $L_1^0$ with Respect to $\mathcal{M}_1^0$ -/

/-- Helper: Modus Ponens preserves $D_1^0$ for any Nmatrix sharing `nmatrixM10`'s implication and
designated values. -/
private theorem mp_preserves_D10 {x y z : Snapshot3}
    (himp : z ∈ nmatrixM10.impOp x y) (hz : z ∈ D10) (hx : x ∈ D10) : y ∈ D10 := by
  change z.val = boolImp x.val y.val at himp
  change z.val = true at hz
  change x.val = true at hx
  change y.val = true
  rw [hz, hx, boolImp_true] at himp
  exact himp.symm

/-- Helper: every $\mathcal{M}_1^0$-valuation validates all $\mathrm{mbCciw}$ axioms. -/
theorem nmatrixM10_valid_mbCciw {h : Formula Atom → Snapshot3} (hv : IsNMatrixVal nmatrixM10 h)
    {φ : Formula Atom} (hφ : φ ∈ mbCciwAx) : h φ ∈ D10 := by
  change (h φ).val = true
  refine mbCciw_val_sound (v := fun ψ ↦ (h ψ).val)
    (fun α β => hv.map_and α β)
    (fun α β => hv.map_or α β)
    (fun α β => hv.map_imp α β)
    (fun α => by
      have hneg : (h (.neg α)).val = (h α).negVal := hv.map_neg α
      rw [hneg]
      exact (h α).val_or_negVal)
    (fun α => by
      have hcirc : h (.circ α) = Snapshot3.circDet (h α) := hv.map_circ α
      have hneg : (h (.neg α)).val = (h α).negVal := hv.map_neg α
      rw [hcirc, hneg]
      rfl)
    hφ

/-- Proof item (i) of Theorem `\label{soundness}`:
$\vDash_{\mathcal{M}_1^0} \circ\circ\circ\alpha$. -/
theorem nmatrixM10_valid_cc1 (α : Formula Atom) :
    NMatrixEntails nmatrixM10 (∅ : Set (Formula Atom)) (Formula.circIter 3 α) := by
  intro h hv _
  have hc1 : h (.circ α) = Snapshot3.circDet (h α) := hv.map_circ α
  have hc2 : h (.circ (.circ α)) = Snapshot3.circDet (h (.circ α)) := hv.map_circ (.circ α)
  have hc3 : h (.circ (.circ (.circ α))) = Snapshot3.circDet (h (.circ (.circ α))) :=
    hv.map_circ (.circ (.circ α))
  change (h (.circ (.circ (.circ α)))).val = true
  rw [hc3, hc2, hc1, Snapshot3.circDet_three]
  rfl

/-- Proof item (ii) of Theorem `\label{soundness}`:
$\vDash_{\mathcal{M}_1^0} \circ\alpha \lor (\alpha \land \neg\alpha)$. -/
theorem nmatrixM10_valid_ciw (α : Formula Atom) :
    NMatrixEntails nmatrixM10 (∅ : Set (Formula Atom)) (.or (.circ α) (.and α (.neg α))) := by
  intro h hv _
  exact nmatrixM10_valid_mbCciw hv (Or.inr ⟨α, rfl⟩)

/-- Theorem `\label{soundness}` (Soundness of $L_1^0$): if $\Gamma \vdash_{L_1^0} \alpha$, then
$\Gamma \vDash_{\mathcal{M}_1^0} \alpha$. -/
theorem soundness_L10 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : HilbertDeriv L10Ax Γ α) : NMatrixEntails nmatrixM10 Γ α := by
  refine NMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D10) ?_ h
  intro φ hφ v hv
  rcases hφ with hmb | hcc
  · exact nmatrixM10_valid_mbCciw hv hmb
  · rcases hcc with ⟨β, rfl⟩
    exact nmatrixM10_valid_cc1 β v hv (fun _ hmem => hmem.elim)

/-! ### Bivaluations and Completeness for $L_1^0$ -/

/-- Definition `\label{valuation function}`: a bivaluation $\vartheta : \mathcal{L}_\Sigma \to
\{0, 1\}$ for $L_1^0$. -/
structure IsL10Val (v : Formula Atom → Bool) : Prop where
  /-- `(vAnd)`: $\vartheta(\alpha \land \beta) = 1 \iff \vartheta(\alpha) = 1 \land
  \vartheta(\beta) = 1$. -/
  vAnd : ∀ α β, v (.and α β) = true ↔ v α = true ∧ v β = true
  /-- `(vOr)`: $\vartheta(\alpha \lor \beta) = 1 \iff \vartheta(\alpha) = 1 \lor
  \vartheta(\beta) = 1$. -/
  vOr : ∀ α β, v (.or α β) = true ↔ v α = true ∨ v β = true
  /-- `(vImp)`: $\vartheta(\alpha \to \beta) = 1 \iff \vartheta(\alpha) = 0 \lor
  \vartheta(\beta) = 1$. -/
  vImp : ∀ α β, v (.imp α β) = true ↔ v α = false ∨ v β = true
  /-- `(vNeg)`: $\vartheta(\neg\alpha) = 0 \implies \vartheta(\alpha) = 1$. -/
  vNeg : ∀ α, v (.neg α) = false → v α = true
  /-- `(vConCiw)`: $\vartheta(\circ\alpha) = 1 \iff \vartheta(\alpha) = 0 \lor
  \vartheta(\neg\alpha) = 0$. -/
  vConCiw : ∀ α, v (.circ α) = true ↔ v α = false ∨ v (.neg α) = false
  /-- `(vCc^1)`: $\vartheta(\neg\circ^2\alpha) = 1 \iff \vartheta(\circ^2\alpha) = 0$. -/
  vCc1 : ∀ α, v (.neg (.circ (.circ α))) = true ↔ v (.circ (.circ α)) = false

/-- Semantic consequence $\Gamma \vDash_{L_1^0} \alpha$ with respect to $L_1^0$-bivaluations. -/
@[expose]
def ValEntailsL10 (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  ∀ v : Formula Atom → Bool, IsL10Val v → (∀ γ ∈ Γ, v γ = true) → v α = true

/-- Boolean equation form of `vAnd` for an $L_1^0$-bivaluation. -/
theorem IsL10Val.and_eq {v : Formula Atom → Bool} (hv : IsL10Val v) (α β : Formula Atom) :
    v (.and α β) = (v α && v β) := by
  have h := hv.vAnd α β
  cases h1 : v (.and α β) <;> cases h2 : v α <;> cases h3 : v β <;> simp_all

/-- Boolean equation form of `vOr` for an $L_1^0$-bivaluation. -/
theorem IsL10Val.or_eq {v : Formula Atom → Bool} (hv : IsL10Val v) (α β : Formula Atom) :
    v (.or α β) = (v α || v β) := by
  have h := hv.vOr α β
  cases h1 : v (.or α β) <;> cases h2 : v α <;> cases h3 : v β <;> simp_all

/-- Boolean equation form of `vImp` for an $L_1^0$-bivaluation. -/
theorem IsL10Val.imp_eq {v : Formula Atom → Bool} (hv : IsL10Val v) (α β : Formula Atom) :
    v (.imp α β) = boolImp (v α) (v β) := by
  apply Bool.eq_iff_iff.mpr
  rw [hv.vImp α β, boolImp_eq_true_iff]

/-- Boolean equation form of `vNeg` for an $L_1^0$-bivaluation. -/
theorem IsL10Val.val_or_neg_eq_true {v : Formula Atom → Bool} (hv : IsL10Val v)
    (α : Formula Atom) : (v α || v (.neg α)) = true := by
  cases h : v (.neg α)
  · simp [hv.vNeg α h]
  · simp

/-- Boolean equation form of `vConCiw` for an $L_1^0$-bivaluation. -/
theorem IsL10Val.circ_eq {v : Formula Atom → Bool} (hv : IsL10Val v) (α : Formula Atom) :
    v (.circ α) = !(v α && v (.neg α)) := by
  have h := hv.vConCiw α
  cases h1 : v (.circ α) <;> cases h2 : v α <;> cases h3 : v (.neg α) <;> simp_all

/-- Boolean equation form of `vCc1` for an $L_1^0$-bivaluation. -/
theorem IsL10Val.neg_circ_circ_eq {v : Formula Atom → Bool} (hv : IsL10Val v)
    (α : Formula Atom) : v (.neg (.circ (.circ α))) = !v (.circ (.circ α)) := by
  have h := hv.vCc1 α
  cases h1 : v (.neg (.circ (.circ α))) <;> cases h2 : v (.circ (.circ α)) <;> simp_all

/-- For any $L_1^0$-bivaluation, strong negation satisfies $\vartheta({\sim}\beta) =
{\sim}\vartheta(\beta)$. -/
theorem IsL10Val.strongNeg_eq {v : Formula Atom → Bool} (hv : IsL10Val v) (β : Formula Atom) :
    v (Formula.strongNeg β) = !v β := by
  have hor := hv.val_or_neg_eq_true β
  rw [Formula.strongNeg_eq, hv.and_eq, hv.circ_eq]
  cases h1 : v β <;> cases h2 : v (.neg β) <;> simp_all

/-- Theorem `\label{valuation2}`: if $\Gamma$ is maximal non-trivial with respect to $\alpha$ in
$L_1^0$ (or any axiomatic extension `Ax` of $L_1^0$), then its characteristic function
$\vartheta : \mathcal{L}_\Sigma \to \{0, 1\}$ is an $L_1^0$-bivaluation. -/
theorem maximalNonTrivial_induces_L10Val_of_supset {Ax Γ : Set (Formula Atom)}
    (hAx : L10Ax ⊆ Ax) {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Γ α)
    {v : Formula Atom → Bool} (hv : ∀ β, v β = true ↔ β ∈ Γ) :
    IsL10Val v := by
  have hmbCciw : mbCciwAx ⊆ Ax := Set.subset_union_left.trans hAx
  have hmbC : mbCAx ⊆ Ax := mbCAx_subset_mbCciwAx.trans hmbCciw
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hmbCciw
  have hfalse : ∀ β, v β = false ↔ β ∉ Γ := fun β => by
    rw [← Bool.not_eq_true, hv β]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β γ
    rw [hv, hv, hv]
    exact maximalNonTrivial_mem_and_iff hCPL hM β γ
  · intro β γ
    rw [hv, hv, hv]
    exact maximalNonTrivial_mem_or_iff hCPL hM β γ
  · intro β γ
    rw [hv, hfalse, hv]
    exact maximalNonTrivial_mem_imp_iff hCPL hM β γ
  · intro β hneg
    rw [hv]
    exact maximalNonTrivial_mem_of_not_mem_neg hmbC hM ((hfalse (.neg β)).mp hneg)
  · intro β
    rw [hv, hfalse, hfalse]
    exact maximalNonTrivial_mem_circ_iff hmbCciw hM β
  · intro β
    constructor
    · intro hneg2
      rw [hfalse]
      intro hc2
      have hmem1 : .neg (.circ (.circ β)) ∈ Γ := (hv _).mp hneg2
      have hcc1 : HilbertDeriv Ax Γ (.circ (.circ (.circ β))) :=
        .ax (hAx (Or.inr ⟨β, rfl⟩))
      have hbc : HilbertDeriv Ax Γ
          (.imp (.circ (.circ (.circ β)))
            (.imp (.circ (.circ β)) (.imp (.neg (.circ (.circ β))) α))) :=
        .ax (hmbC (Or.inr ⟨.circ (.circ β), α, rfl⟩))
      exact hM.1 (.mp (.mp (.mp hbc hcc1) (.prem hc2)) (.prem hmem1))
    · intro hc2false
      rw [hv]
      have hnot : .circ (.circ β) ∉ Γ := (hfalse _).mp hc2false
      by_contra hneg2
      exact hnot (maximalNonTrivial_mem_of_not_mem_neg hmbC hM hneg2)

/-- Theorem `\label{valuation2}` specialized to $L_1^0$. -/
theorem maximalNonTrivial_induces_L10Val {Γ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv L10Ax) Γ α)
    {v : Formula Atom → Bool} (hv : ∀ β, v β = true ↔ β ∈ Γ) :
    IsL10Val v :=
  maximalNonTrivial_induces_L10Val_of_supset Set.Subset.rfl hM hv

/-- Theorem `\label{completeness-val}` (Completeness of $L_1^0$ w.r.t. valuations):
if $\Gamma \vDash_{L_1^0} \alpha$, then $\Gamma \vdash_{L_1^0} \alpha$. -/
theorem completeness_val_L10 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : ValEntailsL10 Γ α) : HilbertDeriv L10Ax Γ α := by
  classical
  by_contra hnd
  rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian L10Ax)
    (hilbertDeriv_isFinitary L10Ax) hnd with ⟨Δ, hΓΔ, hM⟩
  let v : Formula Atom → Bool := fun β => decide (β ∈ Δ)
  have hv_iff : ∀ β, v β = true ↔ β ∈ Δ := fun β => by simp [v]
  have hv : IsL10Val v := maximalNonTrivial_induces_L10Val hM hv_iff
  have hvΓ : ∀ γ ∈ Γ, v γ = true := fun γ hγ => (hv_iff γ).mpr (hΓΔ hγ)
  have hvα : v α = true := h v hv hvΓ
  exact hM.1 (.prem ((hv_iff α).mp hvα))

/-- Canonical snapshot mapping $h(\alpha) = (\vartheta(\alpha), \vartheta(\neg\alpha),
\vartheta(\neg\circ\alpha)) \in \mathbb{B}_1^0$ associated with an $L_1^0$-bivaluation
$\vartheta$. -/
@[expose]
def snapshotOfL10Val (v : Formula Atom → Bool) (hv : IsL10Val v) (α : Formula Atom) :
    Snapshot3 where
  val := v α
  negVal := v (.neg α)
  inconsVal := v (.neg (.circ α))
  val_or_negVal := hv.val_or_neg_eq_true α
  inconsVal_or_not_both := by
    rw [← hv.circ_eq α, Bool.or_comm]
    exact hv.val_or_neg_eq_true (.circ α)

/-- Theorem `\label{representation theorem}`: given an $L_1^0$-bivaluation $\vartheta$,
$h(\alpha) = (\vartheta(\alpha), \vartheta(\neg\alpha), \vartheta(\neg\circ\alpha))$ is a
valuation over $\mathcal{M}_1^0$ satisfying $\vartheta(\alpha) = 1 \iff h(\alpha) \in D_1^0$. -/
theorem representation_L10 (v : Formula Atom → Bool) (hv : IsL10Val v) :
    IsNMatrixVal nmatrixM10 (snapshotOfL10Val v hv) ∧
    ∀ α : Formula Atom, v α = true ↔ snapshotOfL10Val v hv α ∈ D10 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun α => Iff.rfl⟩
  · intro α β
    exact hv.and_eq α β
  · intro α β
    exact hv.or_eq α β
  · intro α β
    exact hv.imp_eq α β
  · intro α
    rfl
  · intro α
    change snapshotOfL10Val v hv (.circ α) = Snapshot3.circDet (snapshotOfL10Val v hv α)
    ext
    · exact hv.circ_eq α
    · rfl
    · change v (.neg (.circ (.circ α))) = (v (.neg (.circ α)) && !(v α && v (.neg α)))
      rw [hv.neg_circ_circ_eq α, hv.circ_eq (.circ α), Bool.not_not, hv.circ_eq α, Bool.and_comm]

/-- Theorem `\label{completeness}` (Completeness of $L_1^0$ w.r.t. $\mathcal{M}_1^0$):
if $\Gamma \vDash_{\mathcal{M}_1^0} \alpha$, then $\Gamma \vdash_{L_1^0} \alpha$. -/
theorem completeness_L10 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : NMatrixEntails nmatrixM10 Γ α) : HilbertDeriv L10Ax Γ α := by
  apply completeness_val_L10
  intro v hv hvΓ
  have hrep := representation_L10 v hv
  have hD : ∀ γ ∈ Γ, snapshotOfL10Val v hv γ ∈ D10 := fun γ hγ =>
    (hrep.2 γ).mp (hvΓ γ hγ)
  exact (hrep.2 α).mpr (h (snapshotOfL10Val v hv) hrep.1 hD)

/-- Combined soundness and completeness of $L_1^0$ with respect to $\mathcal{M}_1^0$. -/
theorem soundness_completeness_L10 (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L10Ax Γ α ↔ NMatrixEntails nmatrixM10 Γ α :=
  ⟨soundness_L10, completeness_L10⟩

/-! ### Soundness and Completeness for $L_1^1$ -/

/-- Soundness of $L_1^1$: if $\Gamma \vdash_{L_1^1} \alpha$, then
$\Gamma \vDash_{\mathcal{M}_1^1} \alpha$. -/
theorem soundness_L11 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : HilbertDeriv L11Ax Γ α) : NMatrixEntails nmatrixM11 Γ α := by
  refine NMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D10) ?_ h
  intro φ hφ v hv
  have hv10 : IsNMatrixVal nmatrixM10 v := hv.of_M11_to_M10
  rcases hφ with (h10 | hcf) | hce
  · exact soundness_L10 (Γ := ∅) (.ax h10) v hv10 (fun _ hmem => hmem.elim)
  · rcases hcf with ⟨β, rfl⟩
    have h1 := hv.map_neg β
    have h2 := hv.map_neg (.neg β)
    have himp : (v (.imp (.neg (.neg β)) β)).val = boolImp (v (.neg (.neg β))).val (v β).val :=
      hv.map_imp (.neg (.neg β)) β
    change (v (.imp (.neg (.neg β)) β)).val = true
    rw [himp, h2.1, h1.2]
    cases (v β).val <;> rfl
  · rcases hce with ⟨β, rfl⟩
    have h1 := hv.map_neg β
    have h2 := hv.map_neg (.neg β)
    have himp : (v (.imp β (.neg (.neg β)))).val = boolImp (v β).val (v (.neg (.neg β))).val :=
      hv.map_imp β (.neg (.neg β))
    change (v (.imp β (.neg (.neg β)))).val = true
    rw [himp, h2.1, h1.2]
    cases (v β).val <;> rfl

/-- A bivaluation for $L_1^1$ is an $L_1^0$-bivaluation satisfying `(vdn)`
$\vartheta(\neg\neg\alpha) = \vartheta(\alpha)$. -/
structure IsL11Val (v : Formula Atom → Bool) : Prop where
  /-- Underlying $L_1^0$-bivaluation clauses. -/
  toL10 : IsL10Val v
  /-- `(vdn)`: $\vartheta(\neg\neg\alpha) = \vartheta(\alpha)$. -/
  vdn : ∀ α, v (.neg (.neg α)) = v α

/-- Semantic consequence $\Gamma \vDash_{L_1^1} \alpha$ with respect to $L_1^1$-bivaluations. -/
@[expose]
def ValEntailsL11 (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  ∀ v : Formula Atom → Bool, IsL11Val v → (∀ γ ∈ Γ, v γ = true) → v α = true

/-- Completeness of $L_1^1$ with respect to valuations:
$\Gamma \vDash_{L_1^1} \alpha \implies \Gamma \vdash_{L_1^1} \alpha$. -/
theorem completeness_val_L11 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : ValEntailsL11 Γ α) : HilbertDeriv L11Ax Γ α := by
  classical
  by_contra hnd
  rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian L11Ax)
    (hilbertDeriv_isFinitary L11Ax) hnd with ⟨Δ, hΓΔ, hM⟩
  let v : Formula Atom → Bool := fun β => decide (β ∈ Δ)
  have hv_iff : ∀ β, v β = true ↔ β ∈ Δ := fun β => by simp [v]
  have hL10_sub : (L10Ax : Set (Formula Atom)) ⊆ L11Ax :=
    Set.subset_union_left.trans Set.subset_union_left
  have hv10 : IsL10Val v := maximalNonTrivial_induces_L10Val_of_supset hL10_sub hM hv_iff
  have hT := hilbertDeriv_isTarskian (Atom := Atom) L11Ax
  have hvdn : ∀ β, v (.neg (.neg β)) = v β := by
    intro β
    apply Bool.eq_iff_iff.mpr
    rw [hv_iff, hv_iff]
    constructor
    · intro hnn
      exact (hM.mem_iff_entails hT).mpr
        (.mp (.ax (Or.inl (Or.inr ⟨β, rfl⟩))) (.prem hnn))
    · intro hβ
      exact (hM.mem_iff_entails hT).mpr
        (.mp (.ax (Or.inr ⟨β, rfl⟩)) (.prem hβ))
  have hv : IsL11Val v := ⟨hv10, hvdn⟩
  have hvα : v α = true := h v hv (fun γ hγ => (hv_iff γ).mpr (hΓΔ hγ))
  exact hM.1 (.prem ((hv_iff α).mp hvα))

/-- Representation theorem for $L_1^1$: every $L_1^1$-bivaluation induces an equivalent valuation
over $\mathcal{M}_1^1$. -/
theorem representation_L11 (v : Formula Atom → Bool) (hv : IsL11Val v) :
    IsNMatrixVal nmatrixM11 (snapshotOfL10Val v hv.toL10) ∧
    ∀ α : Formula Atom, v α = true ↔ snapshotOfL10Val v hv.toL10 α ∈ D10 := by
  have hrep := representation_L10 v hv.toL10
  refine ⟨⟨hrep.1.map_and, hrep.1.map_or, hrep.1.map_imp, ?_, hrep.1.map_circ⟩, hrep.2⟩
  intro α
  exact ⟨rfl, hv.vdn α⟩

/-- Completeness of $L_1^1$ with respect to $\mathcal{M}_1^1$:
if $\Gamma \vDash_{\mathcal{M}_1^1} \alpha$, then $\Gamma \vdash_{L_1^1} \alpha$. -/
theorem completeness_L11 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : NMatrixEntails nmatrixM11 Γ α) : HilbertDeriv L11Ax Γ α := by
  apply completeness_val_L11
  intro v hv hvΓ
  have hrep := representation_L11 v hv
  exact (hrep.2 α).mpr (h _ hrep.1 (fun γ hγ => (hrep.2 γ).mp (hvΓ γ hγ)))

/-! ### Soundness and Completeness for $L_1^2$ -/

/-- A bivaluation for $L_1^2$ is an $L_1^1$-bivaluation additionally satisfying
$\vartheta(\neg\circ\neg\alpha) = \vartheta(\neg\circ\alpha)$. -/
structure IsL12Val (v : Formula Atom → Bool) : Prop where
  /-- Underlying $L_1^1$-bivaluation clauses. -/
  toL11 : IsL11Val v
  /-- Inconsistency parity clause $\vartheta(\neg\circ\neg\alpha) = \vartheta(\neg\circ\alpha)$.
  -/
  vip : ∀ α, v (.neg (.circ (.neg α))) = v (.neg (.circ α))

/-- Soundness of $L_1^2$ with respect to $\mathcal{M}_1^2$. -/
theorem soundness_L12 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : HilbertDeriv L12Ax Γ α) : NMatrixEntails nmatrixM12 Γ α := by
  refine NMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D10) ?_ h
  intro φ hφ v hv
  have hv11 : IsNMatrixVal nmatrixM11 v := hv.of_M12_to_M11
  rcases hφ with h11 | hip
  · exact soundness_L11 (Γ := ∅) (.ax h11) v hv11 (fun _ hmem => hmem.elim)
  · rcases hip with ⟨β, rfl⟩
    have hneg_β : v (.neg β) = Snapshot3.negDet (v β) := hv.map_neg β
    have hcirc_β : v (.circ β) = Snapshot3.circDet (v β) := hv.map_circ β
    have hcirc_nβ : v (.circ (.neg β)) = Snapshot3.circDet (v (.neg β)) := hv.map_circ (.neg β)
    have hnc_β : v (.neg (.circ β)) = Snapshot3.negDet (v (.circ β)) := hv.map_neg (.circ β)
    have hnc_nβ : v (.neg (.circ (.neg β))) = Snapshot3.negDet (v (.circ (.neg β))) :=
      hv.map_neg (.circ (.neg β))
    have heq : (v (.neg (.circ (.neg β)))).val = (v (.neg (.circ β))).val := by
      rw [hnc_nβ, hnc_β, hcirc_nβ, hcirc_β, hneg_β]
      rfl
    have hand := hv.map_and (.imp (.neg (.circ (.neg β))) (.neg (.circ β)))
      (.imp (.neg (.circ β)) (.neg (.circ (.neg β))))
    have himp1 := hv.map_imp (.neg (.circ (.neg β))) (.neg (.circ β))
    have himp2 := hv.map_imp (.neg (.circ β)) (.neg (.circ (.neg β)))
    change (v (Formula.iff (.neg (.circ (.neg β))) (.neg (.circ β)))).val = true
    change (v _).val = _ at hand himp1 himp2
    rw [Formula.iff_eq, hand, himp1, himp2, heq]
    cases (v (.neg (.circ β))).val <;> rfl

/-- Completeness of $L_1^2$ with respect to $\mathcal{M}_1^2$. -/
theorem completeness_L12 {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : NMatrixEntails nmatrixM12 Γ α) : HilbertDeriv L12Ax Γ α := by
  classical
  by_contra hnd
  rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian L12Ax)
    (hilbertDeriv_isFinitary L12Ax) hnd with ⟨Δ, hΓΔ, hM⟩
  let v : Formula Atom → Bool := fun β => decide (β ∈ Δ)
  have hv_iff : ∀ β, v β = true ↔ β ∈ Δ := fun β => by simp [v]
  have hL10_sub : (L10Ax : Set (Formula Atom)) ⊆ L12Ax :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ L12Ax :=
    CPLPlusAx_subset_mbCciwAx.trans (Set.subset_union_left.trans hL10_sub)
  have hv10 : IsL10Val v := maximalNonTrivial_induces_L10Val_of_supset hL10_sub hM hv_iff
  have hT := hilbertDeriv_isTarskian (Atom := Atom) L12Ax
  have hvdn : ∀ β, v (.neg (.neg β)) = v β := by
    intro β
    apply Bool.eq_iff_iff.mpr
    rw [hv_iff, hv_iff]
    constructor
    · intro hnn
      exact (hM.mem_iff_entails hT).mpr
        (.mp (.ax (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩)))) (.prem hnn))
    · intro hβ
      exact (hM.mem_iff_entails hT).mpr
        (.mp (.ax (Or.inl (Or.inr ⟨β, rfl⟩))) (.prem hβ))
  have hvip : ∀ β, v (.neg (.circ (.neg β))) = v (.neg (.circ β)) := by
    intro β
    apply Bool.eq_iff_iff.mpr
    rw [hv_iff, hv_iff]
    exact maximalNonTrivial_mem_iff_of_deriv_iff hCPL hM (.ax (Or.inr ⟨β, rfl⟩))
  have hrep11 := representation_L11 v ⟨hv10, hvdn⟩
  have hval12 : IsNMatrixVal nmatrixM12 (snapshotOfL10Val v hv10) := by
    refine ⟨hrep11.1.map_and, hrep11.1.map_or, hrep11.1.map_imp, ?_, hrep11.1.map_circ⟩
    intro β
    change snapshotOfL10Val v hv10 (.neg β) = Snapshot3.negDet (snapshotOfL10Val v hv10 β)
    ext
    · rfl
    · exact hvdn β
    · exact hvip β
  have hD : ∀ γ ∈ Γ, snapshotOfL10Val v hv10 γ ∈ D10 := fun γ hγ =>
    (hrep11.2 γ).mp ((hv_iff γ).mpr (hΓΔ hγ))
  have hα : snapshotOfL10Val v hv10 α ∈ D10 := h _ hval12 hD
  exact hM.1 (.prem ((hv_iff α).mp ((hrep11.2 α).mpr hα)))

/-- Soundness and completeness of $L_1^2$:
$\Gamma \vdash_{L_1^2} \alpha \iff \Gamma \vDash_{\mathcal{M}_1^2} \alpha$. -/
theorem soundness_completeness_L12 (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L12Ax Γ α ↔ NMatrixEntails nmatrixM12 Γ α :=
  ⟨soundness_L12, completeness_L12⟩

end L1k

/-! ### 3-Valued Swap Structures: $\mathrm{mbCciw}$, $L_0^0$, $L_0^1$, and $\mathrm{Cbr}$ -/

section ThreeValued

variable {Atom : Type u}

/-- Helper: Modus Ponens preserves $D_0$ for any 3-valued Nmatrix sharing `nmatrixM0`'s
implication and designated values. -/
theorem mp_preserves_D0 {x y z : Snapshot2}
    (himp : z ∈ nmatrixM0.impOp x y) (hz : z ∈ D0) (hx : x ∈ D0) : y ∈ D0 := by
  change z.val = boolImp x.val y.val at himp
  change z.val = true at hz
  change x.val = true at hx
  change y.val = true
  rw [hz, hx, boolImp_true] at himp
  exact himp.symm

/-- Every $\mathcal{M}_0$-valuation validates all $\mathrm{mbCciw}$ axioms. -/
theorem nmatrixM0_valid_mbCciw {h : Formula Atom → Snapshot2} (hv : IsNMatrixVal nmatrixM0 h)
    {φ : Formula Atom} (hφ : φ ∈ mbCciwAx) : h φ ∈ D0 := by
  change (h φ).val = true
  refine mbCciw_val_sound (v := fun ψ ↦ (h ψ).val)
    (fun α β => hv.map_and α β)
    (fun α β => hv.map_or α β)
    (fun α β => hv.map_imp α β)
    (fun α => by
      have hneg : (h (.neg α)).val = (h α).negVal := hv.map_neg α
      rw [hneg]
      exact (h α).val_or_negVal)
    (fun α => by
      have hcirc : (h (.circ α)).val = !((h α).val && (h α).negVal) := hv.map_circ α
      have hneg : (h (.neg α)).val = (h α).negVal := hv.map_neg α
      rw [hcirc, hneg])
    hφ

/-- Soundness of $\mathrm{mbCciw}$ with respect to $\mathcal{M}_0$. -/
theorem soundness_mbCciw {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : HilbertDeriv mbCciwAx Γ α) : NMatrixEntails nmatrixM0 Γ α :=
  NMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D0)
    (fun _ hφ _ hv => nmatrixM0_valid_mbCciw hv hφ) h

/-- Canonical 3-valued snapshot mapping associated with a maximal non-trivial set $\Delta$ in any
extension of $\mathrm{mbC}$:
- $\vartheta(\beta) = T$ if $\beta \in \Delta$ and $\neg\beta \notin \Delta$;
- $\vartheta(\beta) = t$ if $\beta \in \Delta$ and $\neg\beta \in \Delta$;
- $\vartheta(\beta) = F$ if $\beta \notin \Delta$ and $\neg\beta \in \Delta$. -/
noncomputable def canonicalSnapshot2 {Ax : Set (Formula Atom)} (hAx : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) : Snapshot2 := by
  classical
  exact
    { val := decide (β ∈ Δ)
      negVal := decide (.neg β ∈ Δ)
      val_or_negVal := by
        by_cases hneg : .neg β ∈ Δ
        · simp [hneg]
        · have hβ : β ∈ Δ := maximalNonTrivial_mem_of_not_mem_neg hAx hM hneg
          simp [hβ] }

/-- First coordinate of `canonicalSnapshot2`: $(\vartheta(\beta))_1 = 1 \iff \beta \in \Delta$. -/
theorem canonicalSnapshot2_val_iff {Ax : Set (Formula Atom)} (hAx : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) :
    (canonicalSnapshot2 hAx hM β).val = true ↔ β ∈ Δ := by
  classical
  simp [canonicalSnapshot2]

/-- Designation of `canonicalSnapshot2`: $\vartheta(\beta) \in D_0 \iff \beta \in \Delta$. -/
theorem canonicalSnapshot2_mem_D0_iff {Ax : Set (Formula Atom)} (hAx : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) :
    canonicalSnapshot2 hAx hM β ∈ D0 ↔ β ∈ Δ :=
  canonicalSnapshot2_val_iff hAx hM β

/-- Second coordinate of `canonicalSnapshot2`: $(\vartheta(\beta))_2 = 1 \iff \neg\beta \in \Delta$.
-/
theorem canonicalSnapshot2_negVal_iff {Ax : Set (Formula Atom)} (hAx : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) :
    (canonicalSnapshot2 hAx hM β).negVal = true ↔ .neg β ∈ Δ := by
  classical
  simp [canonicalSnapshot2]

/-- Case characterization of `canonicalSnapshot2` matching the piecewise definition in
Theorem `\label{completenessL2}`: $\vartheta(\beta) = T \iff \beta \in \Delta \land
\neg\beta \notin \Delta$. -/
theorem canonicalSnapshot2_eq_T_iff {Ax : Set (Formula Atom)} (hAx : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) :
    canonicalSnapshot2 hAx hM β = .T ↔ β ∈ Δ ∧ .neg β ∉ Δ := by
  classical
  simp [canonicalSnapshot2, Snapshot2.ext_iff]

/-- Case characterization $\vartheta(\beta) = t \iff \beta \in \Delta \land \neg\beta \in \Delta$.
-/
theorem canonicalSnapshot2_eq_t_iff {Ax : Set (Formula Atom)} (hAx : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) :
    canonicalSnapshot2 hAx hM β = .t ↔ β ∈ Δ ∧ .neg β ∈ Δ := by
  classical
  simp [canonicalSnapshot2, Snapshot2.ext_iff]

/-- Case characterization $\vartheta(\beta) = F \iff \beta \notin \Delta \land
\neg\beta \in \Delta$. -/
theorem canonicalSnapshot2_eq_F_iff {Ax : Set (Formula Atom)} (hAx : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) (β : Formula Atom) :
    canonicalSnapshot2 hAx hM β = .F ↔ β ∉ Δ ∧ .neg β ∈ Δ := by
  classical
  simp [canonicalSnapshot2, Snapshot2.ext_iff]

/-- For any axiomatic extension of $\mathrm{mbCciw}$, the canonical mapping `canonicalSnapshot2`
induced by a maximal non-trivial set is a valuation over $\mathcal{M}_0$. -/
theorem canonicalSnapshot2_isNMatrixVal_M0 {Ax : Set (Formula Atom)} (hAx : mbCciwAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) :
    IsNMatrixVal nmatrixM0 (canonicalSnapshot2 (mbCAx_subset_mbCciwAx.trans hAx) hM) := by
  classical
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hAx
  have hmbC : mbCAx ⊆ Ax := mbCAx_subset_mbCciwAx.trans hAx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro β γ
    change decide (.and β γ ∈ Δ) = (decide (β ∈ Δ) && decide (γ ∈ Δ))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact maximalNonTrivial_mem_and_iff hCPL hM β γ
  · intro β γ
    change decide (.or β γ ∈ Δ) = (decide (β ∈ Δ) || decide (γ ∈ Δ))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact maximalNonTrivial_mem_or_iff hCPL hM β γ
  · intro β γ
    change decide (.imp β γ ∈ Δ) = boolImp (decide (β ∈ Δ)) (decide (γ ∈ Δ))
    apply Bool.eq_iff_iff.mpr
    rw [boolImp_eq_true_iff]
    simp only [decide_eq_false_iff_not, decide_eq_true_eq]
    exact maximalNonTrivial_mem_imp_iff hCPL hM β γ
  · intro β
    rfl
  · intro β
    change decide (.circ β ∈ Δ) = !(decide (β ∈ Δ) && decide (.neg β ∈ Δ))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact maximalNonTrivial_mem_circ_iff hAx hM β

/-- Soundness and completeness of $\mathrm{mbCciw}$ with respect to $\mathcal{M}_0$. -/
theorem soundness_completeness_mbCciw (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv mbCciwAx Γ α ↔ NMatrixEntails nmatrixM0 Γ α := by
  refine ⟨soundness_mbCciw, fun h => ?_⟩
  by_contra hnd
  rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian mbCciwAx)
    (hilbertDeriv_isFinitary mbCciwAx) hnd with ⟨Δ, hΓΔ, hM⟩
  have hv := canonicalSnapshot2_isNMatrixVal_M0 Set.Subset.rfl hM
  have hD : ∀ γ ∈ Γ, canonicalSnapshot2 mbCAx_subset_mbCciwAx hM γ ∈ D0 := fun γ hγ =>
    (canonicalSnapshot2_mem_D0_iff mbCAx_subset_mbCciwAx hM γ).mpr (hΓΔ hγ)
  have hα := h _ hv hD
  exact hM.1 (.prem ((canonicalSnapshot2_mem_D0_iff mbCAx_subset_mbCciwAx hM α).mp hα))

/-- Helper: structural depth of a formula for separating iterated consistency formulas. -/
private def circDepth : Formula Atom → ℕ
  | .circ α => circDepth α + 1
  | _ => 0

private theorem circDepth_circIter (k : ℕ) (p : Atom) :
    circDepth (Formula.circIter k (.atom p)) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [circDepth, ih]

/-- Skepticism countermodel for $\mathrm{mbCciw}$: for every $n \ge 1$ and propositional atom $p$,
$\nvdash_{\mathrm{mbCciw}} \circ^n p$. -/
theorem mbCciw_not_deriv_circIter {n : ℕ} (hn : 1 ≤ n) (p : Atom) :
    ¬ HilbertDeriv mbCciwAx (∅ : Set (Formula Atom)) (Formula.circIter n (.atom p)) := by
  classical
  let h : Formula Atom → Snapshot2 := Formula.rec
    (fun q => if n = 1 ∧ q = p then .t else .T)
    (fun _ r => Snapshot2.negDet r)
    (fun α r => if r = .t then .F else
      if 2 ≤ n ∧ α = Formula.circIter (n - 2) (.atom p) then .t else .T)
    (fun _ _ r₁ r₂ => if r₁.val && r₂.val then .T else .F)
    (fun _ _ r₁ r₂ => if r₁.val || r₂.val then .T else .F)
    (fun _ _ r₁ r₂ => if boolImp r₁.val r₂.val then .T else .F)
  have hTt : Snapshot2.T ≠ Snapshot2.t := fun heq =>
    Bool.false_ne_true (congrArg Snapshot2.negVal heq)
  have hFt : Snapshot2.F ≠ Snapshot2.t := fun heq =>
    Bool.false_ne_true (congrArg Snapshot2.val heq)
  have hval : IsNMatrixVal nmatrixM0 h := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro α β
      change (if (h α).val && (h β).val then Snapshot2.T else Snapshot2.F).val =
        ((h α).val && (h β).val)
      cases (h α).val <;> cases (h β).val <;> rfl
    · intro α β
      change (if (h α).val || (h β).val then Snapshot2.T else Snapshot2.F).val =
        ((h α).val || (h β).val)
      cases (h α).val <;> cases (h β).val <;> rfl
    · intro α β
      change (if boolImp (h α).val (h β).val then Snapshot2.T else Snapshot2.F).val =
        boolImp (h α).val (h β).val
      cases (h α).val <;> cases (h β).val <;> rfl
    · intro α
      rfl
    · intro α
      change (h α.circ).val = !((h α).val && (h α).negVal)
      rcases Snapshot2.eq_T_or_t_or_F (h α) with hT | ht | hF
      · dsimp only [h] at hT ⊢
        simp only [hT, hTt, ↓reduceIte]
        split_ifs <;> rfl
      · dsimp only [h] at ht ⊢
        simp only [ht, ↓reduceIte]
        rfl
      · dsimp only [h] at hF ⊢
        simp only [hF, hFt, ↓reduceIte]
        split_ifs <;> rfl
  have hpre : ∀ k, k < n - 1 → h (Formula.circIter k (.atom p)) = .T := by
    intro k hk
    induction k with
    | zero =>
      have hn1 : n ≠ 1 := by omega
      simp [h, hn1]
    | succ k ih =>
      have hk' : k < n - 1 := by omega
      have hprev : h (Formula.circIter k (.atom p)) = .T := ih hk'
      have hne : Formula.circIter k (.atom p) ≠ Formula.circIter (n - 2) (.atom p) := by
        intro heq
        have hd := congrArg circDepth heq
        rw [circDepth_circIter, circDepth_circIter] at hd
        omega
      dsimp only [Formula.circIter_succ, h] at hprev ⊢
      simp only [hprev, hTt, hne, and_false, ↓reduceIte]
  have hpenult : h (Formula.circIter (n - 1) (.atom p)) = .t := by
    by_cases hn1 : n = 1
    · subst hn1
      simp [h]
    · have hn2 : 2 ≤ n := by omega
      have hsplit : n - 1 = (n - 2) + 1 := by omega
      rw [hsplit, Formula.circIter_succ]
      have hprev : h (Formula.circIter (n - 2) (.atom p)) = .T := hpre (n - 2) (by omega)
      dsimp only [h] at hprev ⊢
      simp only [hprev, hTt, ↓reduceIte]
      simp only [hn2, and_self, ↓reduceIte]
  have hfinal : h (Formula.circIter n (.atom p)) = .F := by
    have hsplit : n = (n - 1) + 1 := by omega
    rw [hsplit, Formula.circIter_succ]
    dsimp only [h] at hpenult ⊢
    simp only [hpenult, ↓reduceIte]
  intro hderiv
  have hD := soundness_mbCciw hderiv h hval (fun _ hmem => hmem.elim)
  rw [hfinal] at hD
  exact Bool.false_ne_true hD

/-- Soundness and completeness of $L_0^0 = \mathrm{mbCci}$ with respect to $\mathcal{M}_0^0$. -/
theorem soundness_completeness_L00 (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L00Ax Γ α ↔ NMatrixEntails nmatrixM00 Γ α := by
  constructor
  · intro h
    refine NMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D0) ?_ h
    intro φ hφ v hv
    rcases hφ with hmb | hcc
    · exact nmatrixM0_valid_mbCciw hv.of_M00_to_M0 hmb
    · rcases hcc with ⟨β, rfl⟩
      have hc1 : v (.circ β) = Snapshot2.circDet (v β) := hv.map_circ β
      have hc2 : v (.circ (.circ β)) = Snapshot2.circDet (v (.circ β)) := hv.map_circ (.circ β)
      change (v (.circ (.circ β))).val = true
      rw [hc2, hc1]
      rcases Snapshot2.eq_T_or_t_or_F (v β) with h1 | h2 | h3
      · rw [h1]; rfl
      · rw [h2]; rfl
      · rw [h3]; rfl
  · intro h
    by_contra hnd
    rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian L00Ax)
      (hilbertDeriv_isFinitary L00Ax) hnd with ⟨Δ, hΓΔ, hM⟩
    have hmbCciw : (mbCciwAx : Set (Formula Atom)) ⊆ L00Ax := Set.subset_union_left
    have hmbC : (mbCAx : Set (Formula Atom)) ⊆ L00Ax := mbCAx_subset_mbCciwAx.trans hmbCciw
    have hv0 := canonicalSnapshot2_isNMatrixVal_M0 hmbCciw hM
    have hv00 : IsNMatrixVal nmatrixM00 (canonicalSnapshot2 hmbC hM) := by
      refine ⟨hv0.map_and, hv0.map_or, hv0.map_imp, hv0.map_neg, ?_⟩
      intro β
      change canonicalSnapshot2 hmbC hM (.circ β) =
        Snapshot2.circDet (canonicalSnapshot2 hmbC hM β)
      ext
      · exact hv0.map_circ β
      · change (canonicalSnapshot2 hmbC hM (.circ β)).negVal =
          ((canonicalSnapshot2 hmbC hM β).val && (canonicalSnapshot2 hmbC hM β).negVal)
        apply Bool.eq_iff_iff.mpr
        rw [canonicalSnapshot2_negVal_iff hmbC hM (.circ β), Bool.and_eq_true,
          canonicalSnapshot2_val_iff hmbC hM β, canonicalSnapshot2_negVal_iff hmbC hM β]
        have hcc : .circ (.circ β) ∈ Δ :=
          maximalNonTrivial_mem_of_deriv hM (.ax (Or.inr ⟨β, rfl⟩))
        have hcirc2 := (maximalNonTrivial_mem_circ_iff hmbCciw hM (.circ β)).mp hcc
        have hcirc1 := maximalNonTrivial_mem_circ_iff hmbCciw hM β
        constructor
        · intro hnc
          by_contra hnot
          have hc : .circ β ∈ Δ := hcirc1.mpr (by tauto)
          rcases hcirc2 with h1 | h2
          · exact h1 hc
          · exact h2 hnc
        · rintro ⟨hβ, hnβ⟩
          have hcnot : .circ β ∉ Δ := fun hc => by
            rcases hcirc1.mp hc with h1 | h2
            · exact h1 hβ
            · exact h2 hnβ
          by_contra hnc
          exact hcnot (maximalNonTrivial_mem_of_not_mem_neg hmbC hM hnc)
    have hD : ∀ γ ∈ Γ, canonicalSnapshot2 hmbC hM γ ∈ D0 := fun γ hγ =>
      (canonicalSnapshot2_mem_D0_iff hmbC hM γ).mpr (hΓΔ hγ)
    exact hM.1 (.prem ((canonicalSnapshot2_mem_D0_iff hmbC hM α).mp (h _ hv00 hD)))

/-- Shared helper: `canonicalSnapshot2` respects deterministic negation whenever
$\neg\neg\beta \in \Delta \iff \beta \in \Delta$. -/
private theorem canonicalSnapshot2_map_neg_of_iff {Ax : Set (Formula Atom)} (hmbC : mbCAx ⊆ Ax)
    {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) {β : Formula Atom}
    (hdn : .neg (.neg β) ∈ Δ ↔ β ∈ Δ) :
    canonicalSnapshot2 hmbC hM (.neg β) = Snapshot2.negDet (canonicalSnapshot2 hmbC hM β) := by
  ext
  · rfl
  · change (canonicalSnapshot2 hmbC hM (.neg β)).negVal = (canonicalSnapshot2 hmbC hM β).val
    apply Bool.eq_iff_iff.mpr
    rw [canonicalSnapshot2_negVal_iff hmbC hM (.neg β), canonicalSnapshot2_val_iff hmbC hM β]
    exact hdn

/-- Soundness and completeness of $L_0^1 = \mathrm{Cie}$ with respect to $\mathcal{M}_0^1$. -/
theorem soundness_completeness_L01 (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv L01Ax Γ α ↔ NMatrixEntails nmatrixM01 Γ α := by
  constructor
  · intro h
    refine NMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D0) ?_ h
    intro φ hφ v hv
    rcases hφ with h00 | hdn
    · exact (soundness_completeness_L00 ∅ φ).mp (.ax h00) v hv.of_M01_to_M00
        (fun _ hmem => hmem.elim)
    · rcases hdn with ⟨β, rfl⟩
      have hn1 : v (.neg β) = Snapshot2.negDet (v β) := hv.map_neg β
      have hn2 : v (.neg (.neg β)) = Snapshot2.negDet (v (.neg β)) := hv.map_neg (.neg β)
      have heq : v (.neg (.neg β)) = v β := by rw [hn2, hn1, Snapshot2.negDet_negDet]
      have hand := hv.map_and (.imp (.neg (.neg β)) β) (.imp β (.neg (.neg β)))
      have himp1 := hv.map_imp (.neg (.neg β)) β
      have himp2 := hv.map_imp β (.neg (.neg β))
      change (v (Formula.iff (.neg (.neg β)) β)).val = true
      change (v _).val = _ at hand himp1 himp2
      rw [Formula.iff_eq, hand, himp1, himp2, heq]
      cases (v β).val <;> rfl
  · intro h
    by_contra hnd
    rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian L01Ax)
      (hilbertDeriv_isFinitary L01Ax) hnd with ⟨Δ, hΓΔ, hM⟩
    have hL00 : (L00Ax : Set (Formula Atom)) ⊆ L01Ax := Set.subset_union_left
    have hmbCciw : (mbCciwAx : Set (Formula Atom)) ⊆ L01Ax := Set.subset_union_left.trans hL00
    have hmbC : (mbCAx : Set (Formula Atom)) ⊆ L01Ax := mbCAx_subset_mbCciwAx.trans hmbCciw
    have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ L01Ax := CPLPlusAx_subset_mbCciwAx.trans hmbCciw
    have hv0 := canonicalSnapshot2_isNMatrixVal_M0 hmbCciw hM
    have hv01 : IsNMatrixVal nmatrixM01 (canonicalSnapshot2 hmbC hM) := by
      refine ⟨hv0.map_and, hv0.map_or, hv0.map_imp, ?_, ?_⟩
      · intro β
        exact canonicalSnapshot2_map_neg_of_iff hmbC hM
          (maximalNonTrivial_mem_iff_of_deriv_iff hCPL hM (.ax (Or.inr ⟨β, rfl⟩)))
      · intro β
        change canonicalSnapshot2 hmbC hM (.circ β) =
          Snapshot2.circDet (canonicalSnapshot2 hmbC hM β)
        ext
        · exact hv0.map_circ β
        · change (canonicalSnapshot2 hmbC hM (.circ β)).negVal =
            ((canonicalSnapshot2 hmbC hM β).val && (canonicalSnapshot2 hmbC hM β).negVal)
          apply Bool.eq_iff_iff.mpr
          rw [canonicalSnapshot2_negVal_iff hmbC hM (.circ β), Bool.and_eq_true,
            canonicalSnapshot2_val_iff hmbC hM β, canonicalSnapshot2_negVal_iff hmbC hM β]
          have hcc : .circ (.circ β) ∈ Δ :=
            maximalNonTrivial_mem_of_deriv hM (.ax (Or.inl (Or.inr ⟨β, rfl⟩)))
          have hcirc2 := (maximalNonTrivial_mem_circ_iff hmbCciw hM (.circ β)).mp hcc
          have hcirc1 := maximalNonTrivial_mem_circ_iff hmbCciw hM β
          constructor
          · intro hnc
            by_contra hnot
            have hc : .circ β ∈ Δ := hcirc1.mpr (by tauto)
            rcases hcirc2 with h1 | h2
            · exact h1 hc
            · exact h2 hnc
          · rintro ⟨hβ, hnβ⟩
            have hcnot : .circ β ∉ Δ := fun hc => by
              rcases hcirc1.mp hc with h1 | h2
              · exact h1 hβ
              · exact h2 hnβ
            by_contra hnc
            exact hcnot (maximalNonTrivial_mem_of_not_mem_neg hmbC hM hnc)
    have hD : ∀ γ ∈ Γ, canonicalSnapshot2 hmbC hM γ ∈ D0 := fun γ hγ =>
      (canonicalSnapshot2_mem_D0_iff hmbC hM γ).mpr (hΓΔ hγ)
    exact hM.1 (.prem ((canonicalSnapshot2_mem_D0_iff hmbC hM α).mp (h _ hv01 hD)))

/-- For any axiomatic extension of $\mathrm{mbCciw} + (\mathrm{dn})$, the canonical 3-valued
mapping `canonicalSnapshot2` is a valuation over $\mathcal{M}_1$ (the Nmatrix for $\mathrm{Cbr}$).
-/
theorem canonicalSnapshot2_isNMatrixVal_M1 {Ax : Set (Formula Atom)}
    (hmb : mbCciwAx ⊆ Ax) (hdn : DnAx ⊆ Ax) {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) :
    IsNMatrixVal nmatrixM1 (canonicalSnapshot2 (mbCAx_subset_mbCciwAx.trans hmb) hM) := by
  have hmbC : mbCAx ⊆ Ax := mbCAx_subset_mbCciwAx.trans hmb
  have hCPL : CPLPlusAx ⊆ Ax := CPLPlusAx_subset_mbCciwAx.trans hmb
  have hv0 := canonicalSnapshot2_isNMatrixVal_M0 hmb hM
  refine ⟨hv0.map_and, hv0.map_or, hv0.map_imp, ?_, hv0.map_circ⟩
  intro β
  exact canonicalSnapshot2_map_neg_of_iff hmbC hM
    (maximalNonTrivial_mem_iff_of_deriv_iff hCPL hM (.ax (hdn ⟨β, rfl⟩)))

/-- Soundness and completeness of $\mathrm{Cbr}$ with respect to $\mathcal{M}_1$. -/
theorem soundness_completeness_Cbr (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv CbrAx Γ α ↔ NMatrixEntails nmatrixM1 Γ α := by
  constructor
  · intro h
    refine NMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D0) ?_ h
    intro φ hφ v hv
    rcases hφ with (hmb | hcf) | hce
    · exact nmatrixM0_valid_mbCciw hv.of_M1_to_M0 hmb
    · rcases hcf with ⟨β, rfl⟩
      have hn1 : v (.neg β) = Snapshot2.negDet (v β) := hv.map_neg β
      have hn2 : v (.neg (.neg β)) = Snapshot2.negDet (v (.neg β)) := hv.map_neg (.neg β)
      have heq : v (.neg (.neg β)) = v β := by rw [hn2, hn1, Snapshot2.negDet_negDet]
      have himp : (v (.imp (.neg (.neg β)) β)).val = boolImp (v (.neg (.neg β))).val (v β).val :=
        hv.map_imp (.neg (.neg β)) β
      change (v (.imp (.neg (.neg β)) β)).val = true
      rw [himp, heq]
      cases (v β).val <;> rfl
    · rcases hce with ⟨β, rfl⟩
      have hn1 : v (.neg β) = Snapshot2.negDet (v β) := hv.map_neg β
      have hn2 : v (.neg (.neg β)) = Snapshot2.negDet (v (.neg β)) := hv.map_neg (.neg β)
      have heq : v (.neg (.neg β)) = v β := by rw [hn2, hn1, Snapshot2.negDet_negDet]
      have himp : (v (.imp β (.neg (.neg β)))).val = boolImp (v β).val (v (.neg (.neg β))).val :=
        hv.map_imp β (.neg (.neg β))
      change (v (.imp β (.neg (.neg β)))).val = true
      rw [himp, heq]
      cases (v β).val <;> rfl
  · intro h
    by_contra hnd
    rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian CbrAx)
      (hilbertDeriv_isFinitary CbrAx) hnd with ⟨Δ, hΓΔ, hM⟩
    have hmbCciw : (mbCciwAx : Set (Formula Atom)) ⊆ CbrAx :=
      Set.subset_union_left.trans Set.subset_union_left
    have hmbC : (mbCAx : Set (Formula Atom)) ⊆ CbrAx := mbCAx_subset_mbCciwAx.trans hmbCciw
    have hT := hilbertDeriv_isTarskian (Atom := Atom) CbrAx
    have hv0 := canonicalSnapshot2_isNMatrixVal_M0 hmbCciw hM
    have hv1 : IsNMatrixVal nmatrixM1 (canonicalSnapshot2 hmbC hM) := by
      refine ⟨hv0.map_and, hv0.map_or, hv0.map_imp, ?_, hv0.map_circ⟩
      intro β
      exact canonicalSnapshot2_map_neg_of_iff hmbC hM
        ⟨fun hnn => (hM.mem_iff_entails hT).mpr
            (.mp (.ax (Or.inl (Or.inr ⟨β, rfl⟩))) (.prem hnn)),
          fun hβ => (hM.mem_iff_entails hT).mpr
            (.mp (.ax (Or.inr ⟨β, rfl⟩)) (.prem hβ))⟩
    have hD : ∀ γ ∈ Γ, canonicalSnapshot2 hmbC hM γ ∈ D0 := fun γ hγ =>
      (canonicalSnapshot2_mem_D0_iff hmbC hM γ).mpr (hΓΔ hγ)
    exact hM.1 (.prem ((canonicalSnapshot2_mem_D0_iff hmbC hM α).mp (h _ hv1 hD)))

end ThreeValued

end Papers.arxiv_2604_18766
