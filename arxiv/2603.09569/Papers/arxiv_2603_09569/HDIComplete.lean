module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_09569.HDIDefs
public import Papers.arxiv_2603_09569.PropCalc

/-!
# Hyperintensional Disbelieving Ignorance (HDI): Incompleteness Witness and Repaired Completeness

This module formalizes Appendix C.2 of Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance
with(out) Grasping* (`arXiv:2603.09569v1`), under standard Lean axioms: classical/S5 calculus
wiring, generalized finite disjunction for $I^d$, Lindenbaum extension, independence and
incompleteness counterexamples for `(G6)` and `Box-HIR`, canonical topic-orientation and singleton
$\Box$-equivalence-class counterexamples, and two-copy canonical completeness
`HDIRepairedProves φ ↔ φ.IsValid` over arbitrary propositional variable types.

## Main declarations

- `Papers.arxiv_2603_09569.hdiOps`, `Papers.arxiv_2603_09569.hdiCalc`,
  `Papers.arxiv_2603_09569.hdiS5`, `Papers.arxiv_2603_09569.hdiRepairedCalc`,
  `Papers.arxiv_2603_09569.hdiRepairedS5`, `Papers.arxiv_2603_09569.HDIProves.genA2`,
  `Papers.arxiv_2603_09569.hdiLindenbaum`, `Papers.arxiv_2603_09569.hdiBoxEquiv_boxSet_eq`.
- `Papers.arxiv_2603_09569.not_hdiProves_g6`, `Papers.arxiv_2603_09569.hdi_incomplete`,
  `Papers.arxiv_2603_09569.exists_hdi_mcs_not_grasp_iff_forall_varSet`,
  `Papers.arxiv_2603_09569.HDIG6Proves`, `Papers.arxiv_2603_09569.not_hdiG6Proves_box_hir`,
  `Papers.arxiv_2603_09569.hdiG6_incomplete`,
  `Papers.arxiv_2603_09569.exists_singleton_boxEquiv_class`,
  `Papers.arxiv_2603_09569.singleCopy_canonical_truth_lemma_counterexample`.
- `Papers.arxiv_2603_09569.hdiRepaired_grasp_iff_forall_varSet`,
  `Papers.arxiv_2603_09569.hdiRepaired_consistent_insert_boxSet_union_igndSet`,
  `Papers.arxiv_2603_09569.hdiCanonicalModel`,
  `Papers.arxiv_2603_09569.hdiCanonical_grasp_iff_topic_le`,
  `Papers.arxiv_2603_09569.hdiCanonical_truth_lemma`,
  `Papers.arxiv_2603_09569.hdiRepairedProves_of_isValid`,
  `Papers.arxiv_2603_09569.hdiRepairedProves_iff_isValid`.

## Source correspondence

`Ignorance_without_grasping.tex` (Section 3.3, line 601, and
Appendix C.2 `\label{appHDIcomplete}`, lines 1376–1556): `\label{useful7}`, and
completeness (`hdiRepairedProves_of_isValid`, `hdiRepairedProves_iff_isValid`).

## Formalization Notes

See `README.md#formalization-notes` for notes on `(G6)`, `Box-HIR`, topic-set orientation in
`\label{canmodID}`, $\Gamma[\Box]$ and union notation in `\label{useful8}`, and the two-copy
canonical world carrier in `\label{TLHDI}`.
-/

public section

namespace Papers.arxiv_2603_09569

section HDICalcAndGenA2
universe u

/-- Classical propositional connective operations and Boolean evaluator on `HDIFormula K`. -/
def hdiOps (K : Type u) : PropOps (HDIFormula K) :=
  ⟨HDIFormula.neg, HDIFormula.and, HDIFormula.or, HDIFormula.imp, HDIFormula.iff,
    HDIFormula.evalBool⟩
lemma hdiOps_def (K : Type u) :
    hdiOps K = ⟨HDIFormula.neg, HDIFormula.and, HDIFormula.or, HDIFormula.imp, HDIFormula.iff,
      HDIFormula.evalBool⟩ := by rfl
@[simp, grind =] theorem hdiOps_neg (K : Type u) : (hdiOps K).neg = HDIFormula.neg := by rfl
@[simp, grind =] theorem hdiOps_and (K : Type u) : (hdiOps K).and = HDIFormula.and := by rfl
@[simp, grind =] theorem hdiOps_or (K : Type u) : (hdiOps K).or = HDIFormula.or := by rfl
@[simp, grind =] theorem hdiOps_imp (K : Type u) : (hdiOps K).imp = HDIFormula.imp := by rfl
@[simp, grind =] theorem hdiOps_iff (K : Type u) : (hdiOps K).iff = HDIFormula.iff := by rfl
@[simp, grind =] theorem hdiOps_evalBool (K : Type u) :
    (hdiOps K).evalBool = HDIFormula.evalBool := by rfl

private lemma mkHDIClassicalCalc {K : Type u} {proves : HDIFormula K → Prop}
    (hcpl : ∀ {φ : HDIFormula K}, φ.IsPropTautology → proves φ)
    (hmp : ∀ {φ ψ : HDIFormula K}, proves (φ.imp ψ) → proves φ → proves ψ) :
    IsClassicalCalc (hdiOps K) proves := by
  rw [isClassicalCalc_def]
  simp only [hdiOps_or, hdiOps_imp, hdiOps_iff, hdiOps_neg, hdiOps_and, hdiOps_evalBool]
  exact ⟨HDIFormula.or_def, HDIFormula.imp_def, HDIFormula.iff_def, HDIFormula.evalBool_neg,
    HDIFormula.evalBool_and, fun ht ↦ hcpl (HDIFormula.isPropTautology_iff.mpr ht), hmp⟩

/-- Classical propositional calculus structure for the unrepaired system `HDIProves`. -/
theorem hdiCalc (K : Type u) : IsClassicalCalc (hdiOps K) HDIProves := mkHDIClassicalCalc .cpl .mp

/-- S5 modal structure for $\Box$ in the unrepaired system `HDIProves`. -/
theorem hdiS5 (K : Type u) : IsS5BoxCalc (hdiOps K) HDIProves HDIFormula.box := by
  rw [isS5BoxCalc_def]; simp only [hdiOps_imp, hdiOps_neg]
  exact ⟨.k_box, .t_box, .four_box, .five_box, .nec_box⟩

/-- Classical propositional calculus structure for the repaired system `HDIRepairedProves`. -/
theorem hdiRepairedCalc (K : Type u) : IsClassicalCalc (hdiOps K) HDIRepairedProves :=
  mkHDIClassicalCalc .cpl .mp

/-- S5 modal structure for $\Box$ in the repaired system `HDIRepairedProves`. -/
theorem hdiRepairedS5 (K : Type u) : IsS5BoxCalc (hdiOps K) HDIRepairedProves HDIFormula.box := by
  rw [isS5BoxCalc_def]; simp only [hdiOps_imp, hdiOps_neg]
  exact ⟨.k_box, .t_box, .four_box, .five_box, .nec_box⟩

/-- Disbelieving-ignorance projection $\Gamma[I^d] := \{\neg\chi \mid I^d\chi \in \Gamma\}$. -/
def hdiIgndSet {K : Type u} (Γ : Set (HDIFormula K)) : Set (HDIFormula K) :=
  {ξ | ∃ χ : HDIFormula K, χ.ignd ∈ Γ ∧ ξ = χ.neg}
lemma hdiIgndSet_def {K : Type u} (Γ : Set (HDIFormula K)) :
    hdiIgndSet Γ = {ξ | ∃ χ : HDIFormula K, χ.ignd ∈ Γ ∧ ξ = χ.neg} := by rfl
@[simp, grind =] theorem mem_hdiIgndSet_iff {K : Type u} {Γ : Set (HDIFormula K)}
    {ξ : HDIFormula K} : ξ ∈ hdiIgndSet Γ ↔ ∃ χ : HDIFormula K, χ.ignd ∈ Γ ∧ ξ = χ.neg := by rfl
@[simp] theorem hdiIgndSet_subset_iff {K : Type u} {Γ Δ : Set (HDIFormula K)} :
    hdiIgndSet Γ ⊆ Δ ↔ ∀ χ : HDIFormula K, χ.ignd ∈ Γ → χ.neg ∈ Δ :=
  ⟨fun h χ hχ ↦ h (mem_hdiIgndSet_iff.mpr ⟨χ, hχ, rfl⟩),
    fun h _ hξ ↦ let ⟨χ, hχ, heq⟩ := mem_hdiIgndSet_iff.mp hξ; heq ▸ h χ hχ⟩

/-- Generalized finite-disjunction law $\bigwedge_{j=1}^k I^d\varphi_j \to I^d\bigvee_{j=1}^k
\varphi_j$ in `HDIProves`. -/
theorem HDIProves.genA2 {K : Type u} {k : ℕ} (φ : Fin (k + 1) → HDIFormula K) :
    HDIProves ((HDIFormula.finConj fun j ↦ (φ j).ignd).imp (HDIFormula.finDisj φ).ignd) := by
  have hC := hdiCalc K
  induction k with
  | zero =>
    rw [HDIFormula.finConj_zero, HDIFormula.finDisj_zero, ← hdiOps_imp]
    exact hC.cpl fun ν ↦ (hC.evalBool_imp_eq_true_iff ν _ _).mpr id
  | succ k ih =>
    rw [HDIFormula.finConj_succ, HDIFormula.finDisj_succ]
    refine hC.proves_of_imp₂ (ih fun i ↦ φ i.succ)
      (HDIProves.a2 (φ 0) (HDIFormula.finDisj fun i ↦ φ i.succ)) fun ν ht ha ↦ ?_
    rw [← hdiOps_imp, ← hdiOps_and, hC.evalBool_imp_eq_true_iff,
      hC.evalBool_and_eq_true_iff] at ha ⊢
    rw [← hdiOps_imp, hC.evalBool_imp_eq_true_iff] at ht
    exact fun ⟨h0, hrest⟩ ↦ ha ⟨h0, ht hrest⟩

/-- Generalized finite-disjunction law for disbelieving ignorance in `HDIRepairedProves`. -/
theorem HDIRepairedProves.genA2 {K : Type u} {k : ℕ} (φ : Fin (k + 1) → HDIFormula K) :
    HDIRepairedProves ((HDIFormula.finConj fun j ↦ (φ j).ignd).imp (HDIFormula.finDisj φ).ignd) :=
  (HDIProves.genA2 φ).toRepaired

/-- Lindenbaum's lemma for `HDIProves`: every consistent set extends to a maximal consistent set. -/
theorem hdiLindenbaum {K : Type u} {Γ : Set (HDIFormula K)}
    (hΓ : Consistent (hdiOps K) HDIProves Γ) :
    ∃ Δ : Set (HDIFormula K), Γ ⊆ Δ ∧ IsMaxConsistent (hdiOps K) HDIProves Δ :=
  IsClassicalCalc.lindenbaum hΓ

/-- Lindenbaum's lemma for `HDIRepairedProves`. -/
theorem hdiRepairedLindenbaum {K : Type u} {Γ : Set (HDIFormula K)}
    (hΓ : Consistent (hdiOps K) HDIRepairedProves Γ) :
    ∃ Δ : Set (HDIFormula K), Γ ⊆ Δ ∧ IsMaxConsistent (hdiOps K) HDIRepairedProves Δ :=
  IsClassicalCalc.lindenbaum hΓ

/-- `HDIProves`-maximal consistent sets with `BoxEquiv` share $\Gamma[\Box] = \Delta[\Box]$. -/
theorem hdiBoxEquiv_boxSet_eq {K : Type u} {Γ Δ : Set (HDIFormula K)}
    (hΓ : IsMaxConsistent (hdiOps K) HDIProves Γ)
    (hΔ : IsMaxConsistent (hdiOps K) HDIProves Δ) (heq : BoxEquiv HDIFormula.box Γ Δ) :
    boxSet HDIFormula.box Γ = boxSet HDIFormula.box Δ :=
  (hdiS5 K).boxSet_eq_of_boxEquiv (hdiCalc K) hΓ hΔ heq

/-- `HDIRepairedProves`-MCSs with `BoxEquiv` share $\Gamma[\Box] = \Delta[\Box]$. -/
theorem hdiRepairedBoxEquiv_boxSet_eq {K : Type u} {Γ Δ : Set (HDIFormula K)}
    (hΓ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ)
    (hΔ : IsMaxConsistent (hdiOps K) HDIRepairedProves Δ) (heq : BoxEquiv HDIFormula.box Γ Δ) :
    boxSet HDIFormula.box Γ = boxSet HDIFormula.box Δ :=
  (hdiRepairedS5 K).boxSet_eq_of_boxEquiv (hdiRepairedCalc K) hΓ hΔ heq

end HDICalcAndGenA2

section HDIErrataCounterexamples
universe u

/-- Universal validity of `(G6)` ($G\varphi \leftrightarrow G(G\varphi)$). -/
theorem hdi_g6_isValid {K : Type u} (φ : HDIFormula K) :
    (φ.grasp.iff φ.grasp.grasp).IsValid := (HDIRepairedProves.g6 φ).isValid

@[simp] private def g6GraspEval {K : Type u} : HDIFormula K → Bool
  | .var _ => true | .neg φ => g6GraspEval φ | .and φ ψ => g6GraspEval φ && g6GraspEval ψ
  | .ignd φ => g6GraspEval φ | .grasp _ => false | .box φ => g6GraspEval φ
@[simp] private def g6SatEval {K : Type u} : HDIFormula K → Bool
  | .var _ => true | .neg φ => !(g6SatEval φ) | .and φ ψ => g6SatEval φ && g6SatEval ψ
  | .ignd _ => false | .grasp φ => g6GraspEval φ | .box φ => g6SatEval φ
private lemma evalBool_g6SatEval {K : Type u} (φ : HDIFormula K) :
    φ.evalBool g6SatEval = g6SatEval φ := by
  induction φ with
  | var _ | ignd _ | grasp _ | box _ => simp
  | neg _ ih => simp only [HDIFormula.evalBool_neg, ih, g6SatEval]
  | and _ _ ih₁ ih₂ => simp only [HDIFormula.evalBool_and, ih₁, ih₂, g6SatEval]
@[simp] private lemma g6SatEval_imp {K : Type u} (φ ψ : HDIFormula K) :
    g6SatEval (φ.imp ψ) = (!(g6SatEval φ) || g6SatEval ψ) := by
  rw [← evalBool_g6SatEval, HDIFormula.evalBool_imp, evalBool_g6SatEval, evalBool_g6SatEval]
@[simp] private lemma g6SatEval_iff {K : Type u} (φ ψ : HDIFormula K) :
    g6SatEval (φ.iff ψ) = (g6SatEval φ == g6SatEval ψ) := by
  rw [← evalBool_g6SatEval, HDIFormula.evalBool_iff, evalBool_g6SatEval, evalBool_g6SatEval]
private lemma g6SatEval_of_hdiProves {K : Type u} {φ : HDIFormula K} (h : HDIProves φ) :
    g6SatEval φ = true := by
  induction h with
  | cpl ht => rw [← evalBool_g6SatEval]; exact HDIFormula.isPropTautology_iff.mp ht g6SatEval
  | mp _ _ ih₁ ih₂ => simp only [g6SatEval_imp, ih₂, Bool.not_true, Bool.false_or] at ih₁; exact ih₁
  | k_box φ ψ =>
    simp only [g6SatEval_imp, g6SatEval]; cases g6SatEval φ <;> cases g6SatEval ψ <;> rfl
  | t_box φ | four_box φ | five_box φ =>
    simp only [g6SatEval_imp, g6SatEval]; cases g6SatEval φ <;> rfl
  | nec_box _ ih => exact ih
  | g1 _ | g2 _ | g3 _ | g4 _ _ | g5 _ | hir _ _ | a1 _ | a2 _ _ | a3 _ => simp

/-- Independence of `(G6)` from `HDIProves`: $Gp \leftrightarrow G(Gp)$ is unprovable. -/
theorem not_hdiProves_g6 {K : Type u} (p : K) :
    ¬ HDIProves ((HDIFormula.var p).grasp.iff (HDIFormula.var p).grasp.grasp) := by
  intro h; have heval := g6SatEval_of_hdiProves h; simp at heval

/-- Incompleteness of the unrepaired calculus `HDIProves` over any nonempty atom type `K`. -/
theorem hdi_incomplete {K : Type u} [Nonempty K] :
    ∃ φ : HDIFormula K, φ.IsValid ∧ ¬ HDIProves φ :=
  let ⟨p⟩ := ‹Nonempty K›; ⟨_, hdi_g6_isValid (.var p), not_hdiProves_g6 p⟩

/-- Counterexample to the unrepaired variable-grasping equivalence in `HDIProves` at $\varphi = Gp$:
there exists an `HDIProves`-maximal consistent set `Γ₀` where $G(Gp) \in \Gamma_0$ disagrees with
$\forall q \in \mathrm{Var}(Gp),\; Gq \in \Gamma_0$. -/
theorem exists_hdi_mcs_not_grasp_iff_forall_varSet {K : Type u} (p : K) :
    ∃ (Γ₀ : Set (HDIFormula K)) (φ : HDIFormula K),
      IsMaxConsistent (hdiOps K) HDIProves Γ₀ ∧
      ¬ (φ.grasp ∈ Γ₀ ↔ ∀ q ∈ φ.varSet, (HDIFormula.var q).grasp ∈ Γ₀) := by
  have hC := hdiCalc K
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ :=
    hdiLindenbaum (hC.consistent_singleton_neg_of_not_proves (not_hdiProves_g6 p))
  have h1 := (hC.mem_neg_iff hΓ₀ ((HDIFormula.var p).grasp.iff
    (HDIFormula.var p).grasp.grasp)).mp (hsub₀ (Set.mem_singleton _))
  refine ⟨Γ₀, (HDIFormula.var p).grasp, hΓ₀, ?_⟩
  simp only [HDIFormula.varSet_grasp, HDIFormula.varSet_var, Set.mem_singleton_iff, forall_eq]
  exact fun h ↦ h1 ((hC.mem_iff_iff hΓ₀ _ _).mpr h.symm)

/-- Intermediate Hilbert calculus `HDI + G6` closing `HDIProves` and `(G6)` under `MP`, `NEC_□`,
and `HIR`, without adjoining `Box-HIR`. -/
inductive HDIG6Proves {K : Type u} : HDIFormula K → Prop
  /-- Inclusion of `HDIProves`. -/ | of_hdi {φ : HDIFormula K} : HDIProves φ → HDIG6Proves φ
  /-- Modus ponens (`MP`). -/
  | mp {φ ψ : HDIFormula K} : HDIG6Proves (φ.imp ψ) → HDIG6Proves φ → HDIG6Proves ψ
  /-- Necessitation (`NEC_□`). -/ | nec_box {φ : HDIFormula K} : HDIG6Proves φ → HDIG6Proves φ.box
  /-- Rule `HIR`. -/
  | hir {φ ψ : HDIFormula K} :
      HDIG6Proves (φ.imp ψ) → HDIG6Proves (φ.imp (ψ.ignd.imp (φ.grasp.imp φ.ignd)))
  /-- Axiom `G6`. -/ | g6 (φ : HDIFormula K) : HDIG6Proves (φ.grasp.iff φ.grasp.grasp)

/-- Every theorem of `HDIG6Proves` is derivable in `HDIRepairedProves`. -/
theorem HDIG6Proves.toRepaired {K : Type u} {φ : HDIFormula K} (h : HDIG6Proves φ) :
    HDIRepairedProves φ := by
  induction h with
  | of_hdi hh => exact hh.toRepaired | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec_box _ ih => exact .nec_box ih | hir _ ih => exact .hir ih | g6 φ => exact .g6 φ

/-- Soundness of `HDIG6Proves` with respect to universal validity across topic-sensitive models. -/
theorem HDIG6Proves.isValid {K : Type u} {φ : HDIFormula K} (h : HDIG6Proves φ) : φ.IsValid :=
  h.toRepaired.isValid

private lemma hdiG6Calc (K : Type u) : IsClassicalCalc (hdiOps K) HDIG6Proves :=
  mkHDIClassicalCalc (fun ht ↦ .of_hdi (.cpl ht)) .mp

/-- Universal validity of `Box-HIR`:
$\Box(\varphi \to \psi) \to (\varphi \to (I^d\psi \to (G\varphi \to I^d\varphi)))$. -/
theorem hdi_box_hir_isValid {K : Type u} (φ ψ : HDIFormula K) :
    ((φ.imp ψ).box.imp (φ.imp (ψ.ignd.imp (φ.grasp.imp φ.ignd)))).IsValid :=
  (HDIRepairedProves.box_hir φ ψ).isValid

@[simp] private def boxHirEval {K : Type u} : Bool → HDIFormula K → Bool
  | w, .var _ => !w | w, .neg φ => !(boxHirEval w φ)
  | w, .and φ ψ => boxHirEval w φ && boxHirEval w ψ
  | w, .ignd φ => boxHirEval w φ && (w || !(boxHirEval true φ))
  | _, .grasp _ => true | w, .box φ => boxHirEval w φ
private lemma evalBool_boxHirEval {K : Type u} (w : Bool) (φ : HDIFormula K) :
    φ.evalBool (boxHirEval w) = boxHirEval w φ := by
  induction φ with
  | var _ | ignd _ | grasp _ | box _ => simp
  | neg _ ih => simp only [HDIFormula.evalBool_neg, ih, boxHirEval]
  | and _ _ ih₁ ih₂ => simp only [HDIFormula.evalBool_and, ih₁, ih₂, boxHirEval]
@[simp] private lemma boxHirEval_imp {K : Type u} (w : Bool) (φ ψ : HDIFormula K) :
    boxHirEval w (φ.imp ψ) = (!(boxHirEval w φ) || boxHirEval w ψ) := by
  rw [← evalBool_boxHirEval, HDIFormula.evalBool_imp, evalBool_boxHirEval, evalBool_boxHirEval]
@[simp] private lemma boxHirEval_or {K : Type u} (w : Bool) (φ ψ : HDIFormula K) :
    boxHirEval w (φ.or ψ) = (boxHirEval w φ || boxHirEval w ψ) := by
  rw [← evalBool_boxHirEval, HDIFormula.evalBool_or, evalBool_boxHirEval, evalBool_boxHirEval]
@[simp] private lemma boxHirEval_iff {K : Type u} (w : Bool) (φ ψ : HDIFormula K) :
    boxHirEval w (φ.iff ψ) = (boxHirEval w φ == boxHirEval w ψ) := by
  rw [← evalBool_boxHirEval, HDIFormula.evalBool_iff, evalBool_boxHirEval, evalBool_boxHirEval]
@[simp] private lemma boxHirEval_emVar {K : Type u} (w : Bool) (p : K) :
    boxHirEval w (HDIFormula.emVar p) = true := by
  rw [← evalBool_boxHirEval, HDIFormula.evalBool_emVar]
private lemma boxHirEval_hir_step {K : Type u} {φ ψ : HDIFormula K}
    (ih : ∀ u : Bool, boxHirEval u (φ.imp ψ) = true) (w : Bool) :
    boxHirEval w (φ.imp (ψ.ignd.imp (φ.grasp.imp φ.ignd))) = true := by
  have h1 := ih true; simp only [boxHirEval_imp, boxHirEval] at h1 ⊢
  cases w <;> cases hφ0 : boxHirEval false φ <;> cases hψ0 : boxHirEval false ψ <;>
    cases hφ1 : boxHirEval true φ <;> cases hψ1 : boxHirEval true ψ <;> simp_all
private lemma boxHirEval_of_hdiProves {K : Type u} {φ : HDIFormula K} (h : HDIProves φ) :
    ∀ w : Bool, boxHirEval w φ = true := by
  induction h with
  | cpl ht => intro w; rw [← evalBool_boxHirEval]; exact HDIFormula.isPropTautology_iff.mp ht _
  | mp _ _ ih₁ ih₂ => intro w; simpa [ih₂ w] using ih₁ w
  | k_box φ ψ => intro w; simp only [boxHirEval_imp, boxHirEval]; grind
  | t_box φ | four_box φ | five_box φ =>
    intro w; simp only [boxHirEval_imp, boxHirEval]; cases boxHirEval w φ <;> rfl
  | nec_box _ ih => exact ih | hir _ ih => exact boxHirEval_hir_step ih
  | g1 _ | g2 _ | g3 _ | g4 _ _ | g5 _ | a3 _ => intro _; simp
  | a1 φ => intro w; simp only [boxHirEval_imp, boxHirEval]; cases boxHirEval w φ <;> simp
  | a2 φ ψ =>
    intro w; simp only [boxHirEval_imp, boxHirEval_or, boxHirEval]
    cases w <;> cases boxHirEval false φ <;> cases boxHirEval false ψ <;>
      cases boxHirEval true φ <;> cases boxHirEval true ψ <;> rfl
private lemma boxHirEval_of_hdiG6Proves {K : Type u} {φ : HDIFormula K} (h : HDIG6Proves φ) :
    ∀ w : Bool, boxHirEval w φ = true := by
  induction h with
  | of_hdi hh => exact boxHirEval_of_hdiProves hh
  | mp _ _ ih₁ ih₂ => intro w; simpa [ih₂ w] using ih₁ w
  | nec_box _ ih => exact ih | hir _ ih => exact boxHirEval_hir_step ih | g6 _ => intro _; simp

/-- Independence of `Box-HIR` from `HDI + G6`: the instance at $\varphi = p \lor \neg p$ and
$\psi = p$ is not derivable in `HDIG6Proves`. -/
theorem not_hdiG6Proves_box_hir {K : Type u} (p : K) :
    ¬ HDIG6Proves (((HDIFormula.emVar p).imp (HDIFormula.var p)).box.imp
      ((HDIFormula.emVar p).imp ((HDIFormula.var p).ignd.imp
        ((HDIFormula.emVar p).grasp.imp (HDIFormula.emVar p).ignd)))) := by
  intro h; have heval := boxHirEval_of_hdiG6Proves h false; simp at heval

/-- Incompleteness of `HDIG6Proves` (`HDI + G6`) over any nonempty atom type `K`. -/
theorem hdiG6_incomplete {K : Type u} [Nonempty K] :
    ∃ φ : HDIFormula K, φ.IsValid ∧ ¬ HDIG6Proves φ :=
  let ⟨p⟩ := ‹Nonempty K›; ⟨_, hdi_box_hir_isValid (.emVar p) (.var p), not_hdiG6Proves_box_hir p⟩

/-- Without `Box-HIR`, an `HDIG6Proves`-maximal consistent set `Γ₀` can satisfy $I^d\varphi \notin
\Gamma_0$, $G\varphi \in \Gamma_0$, and $\varphi \in \Gamma_0$ while
$\{\varphi\} \cup \Gamma_0[\Box] \cup \Gamma_0[I^d]$ is `HDIG6Proves`-inconsistent. -/
theorem exists_hdiG6_mcs_not_consistent_insert_boxSet_union_igndSet {K : Type u} (p : K) :
    ∃ (Γ₀ : Set (HDIFormula K)) (φ : HDIFormula K),
      IsMaxConsistent (hdiOps K) HDIG6Proves Γ₀ ∧ φ.ignd ∉ Γ₀ ∧ φ.grasp ∈ Γ₀ ∧ φ ∈ Γ₀ ∧
      ¬ Consistent (hdiOps K) HDIG6Proves
          (insert φ (boxSet HDIFormula.box Γ₀ ∪ hdiIgndSet Γ₀)) := by
  have hC := hdiG6Calc K
  let φ := HDIFormula.emVar p; let ψ := HDIFormula.var p
  let θ := (φ.imp ψ).box.imp (φ.imp (ψ.ignd.imp (φ.grasp.imp φ.ignd)))
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ := IsClassicalCalc.lindenbaum
    (hC.consistent_singleton_neg_of_not_proves (not_hdiG6Proves_box_hir p))
  have hnθ : θ ∉ Γ₀ := (hC.mem_neg_iff hΓ₀ θ).mp (hsub₀ (Set.mem_singleton _))
  have hmem_imp {α β : HDIFormula K} : α.imp β ∈ Γ₀ ↔ (α ∈ Γ₀ → β ∈ Γ₀) := hC.mem_imp_iff hΓ₀ α β
  simp only [θ, hmem_imp] at hnθ; push Not at hnθ; rcases hnθ with ⟨hbox, hφ, hψig, hgφ, hnig⟩
  refine ⟨Γ₀, φ, hΓ₀, hnig, hgφ, hφ, fun hcons ↦ hcons ⟨ψ, ?_, ?_⟩⟩
  · exact hC.deduces_mp (hC.deduces_of_mem (Set.mem_insert_of_mem _ (.inl hbox)))
      (hC.deduces_of_mem (Set.mem_insert _ _))
  · exact hC.deduces_of_mem (Set.mem_insert_of_mem _ (.inr ⟨ψ, hψig, rfl⟩))

/-- Set of propositional variables grasped in a base maximal consistent set `Γ₀`. -/
def hdiGraspedVars {K : Type u} (Γ₀ : Set (HDIFormula K)) : Set K :=
  {p : K | (HDIFormula.var p).grasp ∈ Γ₀}
lemma hdiGraspedVars_def {K : Type u} (Γ₀ : Set (HDIFormula K)) :
    hdiGraspedVars Γ₀ = {p : K | (HDIFormula.var p).grasp ∈ Γ₀} := by rfl
@[simp, grind =] theorem mem_hdiGraspedVars_iff {K : Type u} {Γ₀ : Set (HDIFormula K)} {p : K} :
    p ∈ hdiGraspedVars Γ₀ ↔ (HDIFormula.var p).grasp ∈ Γ₀ := by rfl

/-- Topic-orientation discrepancy: setting $\mathfrak{K}^C = \{p \mid \neg Gp \in \Gamma_0\}$ with
join $a \sqcup b = a$ yields $t^C(p) \le \mathfrak{K}^C \leftrightarrow Gp \notin \Gamma_0$,
whereas `TwoSetTopic.topicModel (hdiGraspedVars Γ₀)` yields $Gp \in \Gamma_0$. -/
theorem canmodID_literal_topic_inverts_grasp {K : Type u} {Γ₀ : Set (HDIFormula K)}
    (hΓ₀ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀) (p : K) :
    ((TwoSetTopic.topicModel {q : K | (HDIFormula.var q).grasp.neg ∈ Γ₀}).topicAssign p ≤
        (TwoSetTopic.topicModel {q : K | (HDIFormula.var q).grasp.neg ∈ Γ₀}).grasped ↔
      (HDIFormula.var p).grasp ∉ Γ₀) ∧
    ((TwoSetTopic.topicModel (hdiGraspedVars Γ₀)).topicAssign p ≤
        (TwoSetTopic.topicModel (hdiGraspedVars Γ₀)).grasped ↔
      (HDIFormula.var p).grasp ∈ Γ₀) :=
  ⟨(TwoSetTopic.topicModel_topicAssign_le_grasped_iff _ p).trans
      ((hdiRepairedCalc K).mem_neg_iff hΓ₀ (HDIFormula.var p).grasp),
    (TwoSetTopic.topicModel_topicAssign_le_grasped_iff _ p).trans mem_hdiGraspedVars_iff⟩

private noncomputable def homogModel (K : Type u) : TopicSensitiveModel K Bool Bool :=
  ⟨Set.univ, fun _ ↦ Set.univ, TopicModel.ofGraspedSet Set.univ⟩
private lemma homogModel_props (K : Type u) (φ : HDIFormula K) :
    (∀ u, φ.Satisfies (homogModel K) u ↔ φ.Satisfies (homogModel K) false) ∧
    (∀ ψ : HDIFormula K, φ = ψ.ignd → ∀ u, ¬ φ.Satisfies (homogModel K) u) := by
  induction φ with
  | var _ | box _ _ | grasp _ _ => exact ⟨fun _ ↦ by simp [homogModel], by rintro _ ⟨⟩⟩
  | neg _ ih => exact ⟨fun u ↦ by simp only [HDIFormula.satisfies_neg, ih.1 u], by rintro _ ⟨⟩⟩
  | and _ _ ih₁ ih₂ =>
    exact ⟨fun u ↦ by simp only [HDIFormula.satisfies_and, ih₁.1 u, ih₂.1 u], by rintro _ ⟨⟩⟩
  | ignd ψ ih =>
    have hnot : ∀ u, ¬ ψ.ignd.Satisfies (homogModel K) u := fun u hsat ↦ by
      rcases HDIFormula.satisfies_ignd.mp hsat with ⟨_, hψu, hsucc⟩
      exact hsucc (!u) (by cases u <;> decide) trivial ((ih.1 (!u)).mpr ((ih.1 u).mp hψu))
    exact ⟨fun u ↦ ⟨fun h ↦ (hnot u h).elim, fun h ↦ (hnot false h).elim⟩, fun _ _ u ↦ hnot u⟩
private lemma chainImp_satisfies_of_forall {K : Type u} {W T : Type*} [SemilatticeSup T]
    {M : TopicSensitiveModel K W T} {w : W} :
    ∀ (l : List (HDIFormula K)) {ψ : HDIFormula K},
      (∀ χ ∈ l, χ.Satisfies M w) → (chainImp HDIFormula.imp l ψ).Satisfies M w → ψ.Satisfies M w
  | [], _, _, hch => hch
  | χ :: l, _, hl, hch =>
    chainImp_satisfies_of_forall l (fun ξ hξ ↦ hl ξ (List.mem_cons_of_mem _ hξ))
      ((HDIFormula.satisfies_imp.mp hch) (hl χ (List.mem_cons_self ..)))
private lemma homogTheory_spec (K : Type u) :
    let Γ₀ : Set (HDIFormula K) := {φ | φ.Satisfies (homogModel K) false}
    IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀ ∧
    hdiIgndSet Γ₀ = ∅ ∧ boxSet HDIFormula.box Γ₀ = Γ₀ := by
  intro Γ₀
  have hcons : Consistent (hdiOps K) HDIRepairedProves Γ₀ := by
    rintro ⟨ψ, ⟨l₁, hl₁, hp₁⟩, ⟨l₂, hl₂, hp₂⟩⟩
    exact (HDIFormula.satisfies_neg.mp (chainImp_satisfies_of_forall l₂ hl₂
        (HDIFormula.validInModel_iff.mp (hp₂.validInModel _) false)))
      (chainImp_satisfies_of_forall l₁ hl₁
        (HDIFormula.validInModel_iff.mp (hp₁.validInModel _) false))
  have hΓ₀ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀ := by
    refine ⟨hcons, fun Δ hΔ hsub ↦ Set.Subset.antisymm (fun φ hφΔ ↦ ?_) hsub⟩
    by_contra hφnot
    exact hΔ ⟨φ, (hdiRepairedCalc K).deduces_of_mem hφΔ,
      (hdiRepairedCalc K).deduces_of_mem (hsub (HDIFormula.satisfies_neg.mpr hφnot))⟩
  have hignd_empty : hdiIgndSet Γ₀ = ∅ := by
    ext ξ; simp only [mem_hdiIgndSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun χ hχ _ ↦ (homogModel_props K χ.ignd).2 χ rfl false hχ
  refine ⟨hΓ₀, hignd_empty, Set.Subset.antisymm
    ((hdiRepairedS5 K).boxSet_subset_self (hdiRepairedCalc K) hΓ₀) fun φ hφ ↦
      HDIFormula.satisfies_box.mpr fun w ↦ ((homogModel_props K φ).1 w).mpr hφ⟩

/-- Singleton $\Box$-equivalence class: there exists an `HDIRepairedProves`-maximal consistent set
`Γ₀` with $\Gamma_0[I^d] = \emptyset$ and $\Gamma_0[\Box] = \Gamma_0$, making `Γ₀` unique in its
$\Box$-equivalence class. -/
theorem exists_singleton_boxEquiv_class (K : Type u) :
    ∃ Γ₀ : Set (HDIFormula K), IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀ ∧
      hdiIgndSet Γ₀ = ∅ ∧ boxSet HDIFormula.box Γ₀ = Γ₀ ∧
      (∀ Δ : Set (HDIFormula K), IsMaxConsistent (hdiOps K) HDIRepairedProves Δ →
        BoxEquiv HDIFormula.box Γ₀ Δ → Δ = Γ₀) := by
  obtain ⟨hΓ₀, hignd, hbox⟩ := homogTheory_spec K
  refine ⟨_, hΓ₀, hignd, hbox, fun Δ hΔ heq ↦ ?_⟩
  rw [boxEquiv_iff, hbox] at heq; exact hΓ₀.2 Δ hΔ.1 heq

/-- World carrier of the single-copy canonical model over `Γ₀` (without the `Bool` copy index). -/
abbrev HDISingleCopyWorld {K : Type u} (Γ₀ : Set (HDIFormula K)) : Type u :=
  {Γ : Set (HDIFormula K) //
    IsMaxConsistent (hdiOps K) HDIRepairedProves Γ ∧ BoxEquiv HDIFormula.box Γ₀ Γ}

/-- Single-copy canonical topic-sensitive model for `Γ₀` (without duplicating worlds by `Bool`). -/
noncomputable def hdiSingleCopyCanonicalModel {K : Type u} (Γ₀ : Set (HDIFormula K)) :
    TopicSensitiveModel K (HDISingleCopyWorld Γ₀) (TwoSetTopic K (hdiGraspedVars Γ₀)) :=
  ⟨{p | hdiIgndSet p.1.1 ⊆ p.2.1}, fun p ↦ {w | HDIFormula.var p ∈ w.1},
    TwoSetTopic.topicModel (hdiGraspedVars Γ₀)⟩
lemma hdiSingleCopyCanonicalModel_def {K : Type u} (Γ₀ : Set (HDIFormula K)) :
    hdiSingleCopyCanonicalModel Γ₀ = ⟨{p | hdiIgndSet p.1.1 ⊆ p.2.1},
      fun p ↦ {w | HDIFormula.var p ∈ w.1}, TwoSetTopic.topicModel (hdiGraspedVars Γ₀)⟩ := by rfl
@[simp, grind =] theorem mem_hdiSingleCopyCanonicalModel_rel_iff {K : Type u}
    {Γ₀ : Set (HDIFormula K)} {w w' : HDISingleCopyWorld Γ₀} :
    (w, w') ∈ (hdiSingleCopyCanonicalModel Γ₀).rel ↔ hdiIgndSet w.1 ⊆ w'.1 := by rfl
@[simp, grind =] theorem hdiSingleCopyCanonicalModel_val_apply {K : Type u}
    (Γ₀ : Set (HDIFormula K)) (p : K) :
    (hdiSingleCopyCanonicalModel Γ₀).val p = {w | HDIFormula.var p ∈ w.1} := by rfl
@[simp, grind =] theorem hdiSingleCopyCanonicalModel_topic {K : Type u}
    (Γ₀ : Set (HDIFormula K)) :
    (hdiSingleCopyCanonicalModel Γ₀).topic = TwoSetTopic.topicModel (hdiGraspedVars Γ₀) := by rfl

/-- Failure of the truth lemma on the single-copy canonical model: there exists `Γ₀` (with
$\Gamma_0[I^d] = \emptyset$) and `w₀ : HDISingleCopyWorld Γ₀` where $I^d p$ holds in
`hdiSingleCopyCanonicalModel Γ₀` despite $I^d p \notin w_0$. -/
theorem singleCopy_canonical_truth_lemma_counterexample {K : Type u} (p : K) :
    ∃ (Γ₀ : Set (HDIFormula K)) (w₀ : HDISingleCopyWorld Γ₀),
      IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀ ∧ hdiIgndSet Γ₀ = ∅ ∧
      (HDIFormula.var p).ignd.Satisfies (hdiSingleCopyCanonicalModel Γ₀) w₀ ∧
      (HDIFormula.var p).ignd ∉ w₀.1 := by
  let Γ₀ : Set (HDIFormula K) := {φ | φ.Satisfies (homogModel K) false}
  obtain ⟨hΓ₀, hignd, hbox⟩ := homogTheory_spec K
  let w₀ : HDISingleCopyWorld Γ₀ :=
    ⟨Γ₀, hΓ₀, (hdiRepairedS5 K).boxEquiv_refl (hdiRepairedCalc K) hΓ₀⟩
  have huniq : ∀ w' : HDISingleCopyWorld Γ₀, w' = w₀ := fun w' ↦ Subtype.ext <| by
    have heq := w'.2.2; rw [boxEquiv_iff, hbox] at heq; exact hΓ₀.2 w'.1 w'.2.1.1 heq
  have hnig : (HDIFormula.var p).ignd ∉ Γ₀ :=
    (homogModel_props K (HDIFormula.var p).ignd).2 (.var p) rfl false
  refine ⟨Γ₀, w₀, hΓ₀, hignd, HDIFormula.satisfies_ignd.mpr ⟨?_, ?_, ?_⟩, hnig⟩
  · rw [HDIFormula.topic_var, hdiSingleCopyCanonicalModel_topic,
      TwoSetTopic.topicModel_topicAssign_le_grasped_iff]; simp [Γ₀, homogModel]
  · rw [HDIFormula.satisfies_var, hdiSingleCopyCanonicalModel_val_apply, Set.mem_ofPred_eq]
    change HDIFormula.var p ∈ Γ₀; simp [Γ₀, homogModel]
  · exact fun w' hne _ _ ↦ (hne (huniq w')).elim

end HDIErrataCounterexamples

section HDIRepairedCompleteness
universe u

private lemma repaired_mem_iff {K : Type u} {Γ : Set (HDIFormula K)}
    (hΓ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ) {α β : HDIFormula K}
    (h : HDIRepairedProves (α.iff β)) : α ∈ Γ ↔ β ∈ Γ :=
  ((hdiRepairedCalc K).mem_iff_iff hΓ α β).mp ((hdiRepairedCalc K).mem_of_proves hΓ h)

/-- Repaired variable-grasping characterization: $G\varphi \in \Gamma \leftrightarrow
\forall p \in \mathrm{Var}(\varphi),\; Gp \in \Gamma$. -/
theorem hdiRepaired_grasp_iff_forall_varSet {K : Type u} {Γ : Set (HDIFormula K)}
    (hΓ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ) (φ : HDIFormula K) :
    φ.grasp ∈ Γ ↔ ∀ p ∈ φ.varSet, (HDIFormula.var p).grasp ∈ Γ := by
  induction φ with
  | var _ => simp
  | neg ψ ih => rw [HDIFormula.varSet_neg]; exact (repaired_mem_iff hΓ (.g1 ψ)).symm.trans ih
  | ignd ψ ih => rw [HDIFormula.varSet_ignd]; exact (repaired_mem_iff hΓ (.g2 ψ)).symm.trans ih
  | box ψ ih => rw [HDIFormula.varSet_box]; exact (repaired_mem_iff hΓ (.g3 ψ)).symm.trans ih
  | grasp ψ ih => rw [HDIFormula.varSet_grasp]; exact (repaired_mem_iff hΓ (.g6 ψ)).symm.trans ih
  | and ψ χ ih₁ ih₂ =>
    have hand : ψ.grasp.and χ.grasp ∈ Γ ↔ ψ.grasp ∈ Γ ∧ χ.grasp ∈ Γ :=
      (hdiRepairedCalc K).mem_and_iff hΓ ψ.grasp χ.grasp
    rw [(repaired_mem_iff hΓ (.g4 ψ χ)).symm, hand, ih₁, ih₂, HDIFormula.varSet_and]
    simp only [Set.mem_union, or_imp, forall_and]

private lemma disjNonempty_eq_finDisj {K : Type u} :
    ∀ (xs : List (HDIFormula K)) (χ₀ : HDIFormula K), disjNonempty HDIFormula.or χ₀ xs =
      HDIFormula.finDisj fun j : Fin (xs.length + 1) ↦ (χ₀ :: xs)[j.1]
  | [], _ => by rw [disjNonempty_nil, HDIFormula.finDisj_zero]; rfl
  | y :: ys, χ₀ => by
    rw [disjNonempty_cons, HDIFormula.finDisj_succ]
    exact congrArg (HDIFormula.or χ₀) (disjNonempty_eq_finDisj ys y)
private lemma finConj_ignd_mem {K : Type u} {Γ : Set (HDIFormula K)}
    (hΓ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ) :
    ∀ (xs : List (HDIFormula K)) (χ₀ : HDIFormula K),
      (∀ χ ∈ χ₀ :: xs, χ.ignd ∈ Γ) →
        (HDIFormula.finConj fun j : Fin (xs.length + 1) ↦ ((χ₀ :: xs)[j.1]).ignd) ∈ Γ
  | [], χ₀, h => by rw [HDIFormula.finConj_zero]; exact h χ₀ (List.mem_cons_self ..)
  | y :: ys, χ₀, h => by
    rw [HDIFormula.finConj_succ]
    have hand := (hdiRepairedCalc K).mem_and_iff hΓ ((χ₀ :: y :: ys)[0]).ignd
      (HDIFormula.finConj fun i : Fin (ys.length + 1) ↦ ((y :: ys)[i.1]).ignd)
    exact hand.mpr ⟨h χ₀ (List.mem_cons_self ..),
      finConj_ignd_mem hΓ ys y fun z hz ↦ h z (List.mem_cons_of_mem _ hz)⟩

/-- Repaired consistency transfer: if $I^d\varphi \notin \Gamma$, $G\varphi \in \Gamma$, and
$\varphi \in \Gamma$, then $\{\varphi\} \cup \Gamma[\Box] \cup \Gamma[I^d]$ is consistent. -/
theorem hdiRepaired_consistent_insert_boxSet_union_igndSet {K : Type u}
    {Γ : Set (HDIFormula K)} (hΓ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ)
    {φ : HDIFormula K} (hnig : φ.ignd ∉ Γ) (hgrasp : φ.grasp ∈ Γ) (hφ : φ ∈ Γ) :
    Consistent (hdiOps K) HDIRepairedProves
      (insert φ (boxSet HDIFormula.box Γ ∪ hdiIgndSet Γ)) := by
  have hC := hdiRepairedCalc K; have hB := hdiRepairedS5 K; by_contra hinc
  obtain ⟨l, hl, hbox_ch⟩ := hB.box_imp_of_not_consistent_insert_union hC hΓ hinc
  obtain ⟨l₀, hl₀, rfl⟩ :=
    exists_list_map_of_forall_mem l fun ξ hξ ↦ mem_hdiIgndSet_iff.mp (hl ξ hξ)
  cases l₀ with
  | nil =>
    simp only [List.map_nil, chainImp_nil, hdiOps_neg] at hbox_ch
    exact ((hC.mem_neg_iff hΓ φ).mp (hB.boxSet_subset_self hC hΓ hbox_ch)) hφ
  | cons χ₀ xs =>
    let Ψ := disjNonempty (hdiOps K).or χ₀ xs
    have himp_disj : HDIRepairedProves ((hdiOps K).imp
        (chainImp (hdiOps K).imp ((χ₀ :: xs).map (hdiOps K).neg) ((hdiOps K).neg φ))
        ((hdiOps K).imp φ Ψ)) := hC.cpl fun ν ↦ by
      rw [hC.evalBool_imp_eq_true_iff, hC.evalBool_chainImp, hC.evalBool_imp_eq_true_iff,
        hC.evalBool_disjNonempty]
      intro hch hφν; by_contra hnot; simp only [not_or, not_exists, not_and] at hnot
      refine (hC.evalBool_neg_eq_true_iff ν φ).mp (hch fun y hy ↦ ?_) hφν
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      rw [hC.evalBool_neg_eq_true_iff]
      exact (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hnot.1) (hnot.2 z)
    have hbox_imp : (φ.imp (disjNonempty HDIFormula.or χ₀ xs)).box ∈ Γ := by
      simpa only [Ψ, hdiOps_imp, hdiOps_or] using hB.box_mp_mem hC hΓ himp_disj hbox_ch
    have hΨ_ignd : (disjNonempty HDIFormula.or χ₀ xs).ignd ∈ Γ := by
      have hdisj := hC.mem_of_imp_mem hΓ
        (HDIRepairedProves.genA2 fun j : Fin (xs.length + 1) ↦ (χ₀ :: xs)[j.1])
        (finConj_ignd_mem hΓ xs χ₀ hl₀)
      rwa [← disjNonempty_eq_finDisj xs χ₀] at hdisj
    have hbh1 := hC.mem_of_imp_mem hΓ
      (HDIRepairedProves.box_hir φ (disjNonempty HDIFormula.or χ₀ xs)) hbox_imp
    have hstep1 := (hC.mem_imp_iff hΓ _ _).mp hbh1 hφ
    have hstep2 := (hC.mem_imp_iff hΓ _ _).mp hstep1 hΨ_ignd
    exact hnig ((hC.mem_imp_iff hΓ _ _).mp hstep2 hgrasp)

/-- Whenever $\Gamma[I^d]$ is nonempty alongside $I^d\varphi \notin \Gamma$, $G\varphi \in \Gamma$,
and $\varphi \in \Gamma$, some $\Box$-equivalent maximal consistent $\Gamma' \ne \Gamma$ contains
$\{\varphi\} \cup \Gamma[I^d]$. -/
theorem hdiRepaired_exists_ne_mcs_of_igndSet_nonempty {K : Type u} {Γ : Set (HDIFormula K)}
    (hΓ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ) {φ : HDIFormula K}
    (hnig : φ.ignd ∉ Γ) (hgrasp : φ.grasp ∈ Γ) (hφ : φ ∈ Γ) (hne : (hdiIgndSet Γ).Nonempty) :
    ∃ Γ' : Set (HDIFormula K), IsMaxConsistent (hdiOps K) HDIRepairedProves Γ' ∧
      BoxEquiv HDIFormula.box Γ Γ' ∧ φ ∈ Γ' ∧ hdiIgndSet Γ ⊆ Γ' ∧ Γ ≠ Γ' := by
  have hC := hdiRepairedCalc K
  obtain ⟨Γ', hsub, hΓ'⟩ :=
    hdiRepairedLindenbaum (hdiRepaired_consistent_insert_boxSet_union_igndSet hΓ hnig hgrasp hφ)
  obtain ⟨ξ, hξ⟩ := hne; obtain ⟨χ, hχig, rfl⟩ := mem_hdiIgndSet_iff.mp hξ
  have hχ_mem : χ ∈ Γ := hC.mem_of_imp_mem hΓ (HDIRepairedProves.a1 χ) hχig
  have hχ_not_mem : χ ∉ Γ' :=
    (hC.mem_neg_iff hΓ' χ).mp (hsub (Set.mem_insert_of_mem _ (Or.inr hξ)))
  exact ⟨Γ', hΓ', fun ζ hζ ↦ hsub (Set.mem_insert_of_mem _ (Or.inl hζ)),
    hsub (Set.mem_insert _ _), fun ζ hζ ↦ hsub (Set.mem_insert_of_mem _ (Or.inr hζ)),
    fun heq ↦ hχ_not_mem (heq ▸ hχ_mem)⟩

/-- Canonical two-copy world carrier `W^C × Bool` for `HDIRepairedProves` over `Γ₀`. -/
abbrev HDICanonicalWorld {K : Type u} (Γ₀ : Set (HDIFormula K)) : Type u :=
  {Γ : Set (HDIFormula K) //
    IsMaxConsistent (hdiOps K) HDIRepairedProves Γ ∧ BoxEquiv HDIFormula.box Γ₀ Γ} × Bool

/-- Nonemptiness of `HDICanonicalWorld Γ₀` via `(Γ₀, false)`. -/
theorem hdiCanonicalWorld_nonempty {K : Type u} {Γ₀ : Set (HDIFormula K)}
    (hΓ₀ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀) : Nonempty (HDICanonicalWorld Γ₀) :=
  ⟨(⟨Γ₀, hΓ₀, (hdiRepairedS5 K).boxEquiv_refl (hdiRepairedCalc K) hΓ₀⟩, false)⟩

/-- Canonical two-copy topic-sensitive Kripke model for `HDIRepairedProves` over `Γ₀`. -/
noncomputable def hdiCanonicalModel {K : Type u} (Γ₀ : Set (HDIFormula K)) :
    TopicSensitiveModel K (HDICanonicalWorld Γ₀) (TwoSetTopic K (hdiGraspedVars Γ₀)) :=
  ⟨{p | ∀ χ : HDIFormula K, χ.ignd ∈ p.1.1.1 → χ.neg ∈ p.2.1.1},
    fun p ↦ {w | HDIFormula.var p ∈ w.1.1}, TwoSetTopic.topicModel (hdiGraspedVars Γ₀)⟩
lemma hdiCanonicalModel_def {K : Type u} (Γ₀ : Set (HDIFormula K)) :
    hdiCanonicalModel Γ₀ = ⟨{p | ∀ χ : HDIFormula K, χ.ignd ∈ p.1.1.1 → χ.neg ∈ p.2.1.1},
      fun p ↦ {w | HDIFormula.var p ∈ w.1.1}, TwoSetTopic.topicModel (hdiGraspedVars Γ₀)⟩ := by rfl
@[simp, grind =] theorem mem_hdiCanonicalModel_rel_iff {K : Type u} {Γ₀ : Set (HDIFormula K)}
    {w w' : HDICanonicalWorld Γ₀} :
    (w, w') ∈ (hdiCanonicalModel Γ₀).rel ↔
      ∀ χ : HDIFormula K, χ.ignd ∈ w.1.1 → χ.neg ∈ w'.1.1 := by rfl
@[simp, grind =] theorem hdiCanonicalModel_val_apply {K : Type u} (Γ₀ : Set (HDIFormula K))
    (p : K) : (hdiCanonicalModel Γ₀).val p = {w | HDIFormula.var p ∈ w.1.1} := by rfl
@[simp, grind =] theorem hdiCanonicalModel_topic {K : Type u} (Γ₀ : Set (HDIFormula K)) :
    (hdiCanonicalModel Γ₀).topic = TwoSetTopic.topicModel (hdiGraspedVars Γ₀) := by rfl

private lemma grasp_mem_iff_of_boxEquiv {K : Type u} {Γ Δ : Set (HDIFormula K)}
    (hΓ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ)
    (hΔ : IsMaxConsistent (hdiOps K) HDIRepairedProves Δ)
    (heq : BoxEquiv HDIFormula.box Γ Δ) (ψ : HDIFormula K) : ψ.grasp ∈ Γ ↔ ψ.grasp ∈ Δ :=
  let hC := hdiRepairedCalc K
  ⟨fun hg ↦ heq (hC.mem_of_imp_mem hΓ (.g5 ψ) hg), fun hg ↦ (hdiRepairedS5 K).boxEquiv_symm hC
    hΓ hΔ heq (hC.mem_of_imp_mem hΔ (.g5 ψ) hg)⟩

/-- Canonical topic-grasping characterization: $G\varphi \in w.1.1 \leftrightarrow
t^C(\varphi) \le \mathfrak{K}^C$. -/
theorem hdiCanonical_grasp_iff_topic_le {K : Type u} {Γ₀ : Set (HDIFormula K)}
    (hΓ₀ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀)
    (w : HDICanonicalWorld Γ₀) (φ : HDIFormula K) :
    φ.grasp ∈ w.1.1 ↔
      φ.topic (hdiCanonicalModel Γ₀).topic.topicAssign ≤ (hdiCanonicalModel Γ₀).topic.grasped := by
  rw [hdiRepaired_grasp_iff_forall_varSet w.1.2.1 φ, HDIFormula.topic_le_iff_forall_varSet,
    hdiCanonicalModel_topic]
  refine forall₂_congr fun p _ ↦ ?_
  rw [TwoSetTopic.topicModel_topicAssign_le_grasped_iff, mem_hdiGraspedVars_iff]
  exact (grasp_mem_iff_of_boxEquiv hΓ₀ w.1.2.1 w.1.2.2 (HDIFormula.var p)).symm

/-- Truth lemma for the two-copy canonical model of `HDIRepairedProves`:
$(M^C, w) \models \varphi \leftrightarrow \varphi \in w.1.1$. -/
theorem hdiCanonical_truth_lemma {K : Type u} {Γ₀ : Set (HDIFormula K)}
    (hΓ₀ : IsMaxConsistent (hdiOps K) HDIRepairedProves Γ₀)
    (φ : HDIFormula K) (w : HDICanonicalWorld Γ₀) :
    φ.Satisfies (hdiCanonicalModel Γ₀) w ↔ φ ∈ w.1.1 := by
  have hC := hdiRepairedCalc K; have hB := hdiRepairedS5 K
  induction φ generalizing w with
  | var _ => simp only [HDIFormula.satisfies_var, hdiCanonicalModel_val_apply, Set.mem_ofPred_eq]
  | neg ψ ih =>
    simpa only [HDIFormula.satisfies_neg, ih w, hdiOps_neg] using (hC.mem_neg_iff w.1.2.1 ψ).symm
  | and ψ χ ih₁ ih₂ =>
    simpa only [HDIFormula.satisfies_and, ih₁ w, ih₂ w, hdiOps_and] using
      (hC.mem_and_iff w.1.2.1 ψ χ).symm
  | grasp ψ _ =>
    rw [HDIFormula.satisfies_grasp]; exact (hdiCanonical_grasp_iff_topic_le hΓ₀ w ψ).symm
  | box ψ ih =>
    rw [HDIFormula.satisfies_box]; refine ⟨fun hall ↦ ?_, fun hbox w' ↦ ?_⟩
    · by_contra hnbox
      obtain ⟨Δ, hΔ, heq_wΔ, hnψ⟩ := hB.exists_mcs_boxEquiv_neg_of_not_mem_box hC w.1.2.1 hnbox
      let w' : HDICanonicalWorld Γ₀ :=
        (⟨Δ, hΔ, hB.boxEquiv_trans hC hΓ₀ w.1.2.1 w.1.2.2 heq_wΔ⟩, false)
      exact hnψ ((ih w').mp (hall w'))
    · have heq_w₀ := hB.boxEquiv_symm hC hΓ₀ w.1.2.1 w.1.2.2
      exact (ih w').mpr (hB.boxEquiv_trans hC w.1.2.1 hΓ₀ heq_w₀ w'.1.2.2 hbox)
  | ignd ψ ih =>
    rcases w with ⟨Γ, b⟩; rw [HDIFormula.satisfies_ignd]; refine ⟨?_, fun hig ↦ ?_⟩
    · rintro ⟨htop, hψ_sat, hsucc⟩
      have hgrasp : ψ.grasp ∈ Γ.1 := (hdiCanonical_grasp_iff_topic_le hΓ₀ (Γ, b) ψ).mpr htop
      have hψ : ψ ∈ Γ.1 := (ih (Γ, b)).mp hψ_sat
      by_contra hnig
      obtain ⟨Δ, hsub, hΔ⟩ := hdiRepairedLindenbaum
        (hdiRepaired_consistent_insert_boxSet_union_igndSet Γ.2.1 hnig hgrasp hψ)
      have heq₀Δ : BoxEquiv HDIFormula.box Γ₀ Δ := hB.boxEquiv_trans hC hΓ₀ Γ.2.1 Γ.2.2
        fun χ hχ ↦ hsub (Set.mem_insert_of_mem _ (Or.inl hχ))
      let w' : HDICanonicalWorld Γ₀ := (⟨Δ, hΔ, heq₀Δ⟩, !b)
      have hne : w' ≠ (Γ, b) := fun heq ↦ by cases b <;> cases congrArg Prod.snd heq
      have hrel : ((Γ, b), w') ∈ (hdiCanonicalModel Γ₀).rel := mem_hdiCanonicalModel_rel_iff.mpr
        fun χ hχ ↦ hsub (Set.mem_insert_of_mem _ (.inr ⟨χ, hχ, rfl⟩))
      exact hsucc w' hne hrel ((ih w').mpr (hsub (Set.mem_insert _ _)))
    · have hgrasp : ψ.grasp ∈ Γ.1 := hC.mem_of_imp_mem Γ.2.1 (HDIRepairedProves.a3 ψ) hig
      have hψ : ψ ∈ Γ.1 := hC.mem_of_imp_mem Γ.2.1 (HDIRepairedProves.a1 ψ) hig
      refine ⟨(hdiCanonical_grasp_iff_topic_le hΓ₀ (Γ, b) ψ).mp hgrasp, (ih (Γ, b)).mpr hψ, ?_⟩
      intro w' _ hrel hsat
      exact ((hC.mem_neg_iff w'.1.2.1 ψ).mp (mem_hdiCanonicalModel_rel_iff.mp hrel ψ hig))
        ((ih w').mp hsat)

/-- Completeness of the repaired `HDI` calculus across arbitrary propositional variable types. -/
theorem hdiRepairedProves_of_isValid {K : Type u} {φ : HDIFormula K} (h : φ.IsValid) :
    HDIRepairedProves φ := by
  have hC := hdiRepairedCalc K; by_contra hnot
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ :=
    hdiRepairedLindenbaum (hC.consistent_singleton_neg_of_not_proves hnot)
  let w₀ : HDICanonicalWorld Γ₀ := (⟨Γ₀, hΓ₀, (hdiRepairedS5 K).boxEquiv_refl hC hΓ₀⟩, false)
  have : Nonempty (HDICanonicalWorld Γ₀) := ⟨w₀⟩
  have hsat : φ.Satisfies (hdiCanonicalModel Γ₀) w₀ :=
    HDIFormula.validInModel_iff.mp (HDIFormula.isValid_iff.mp h (hdiCanonicalModel Γ₀)) w₀
  exact ((hC.mem_neg_iff hΓ₀ φ).mp (hsub₀ (Set.mem_singleton _)))
    ((hdiCanonical_truth_lemma hΓ₀ φ w₀).mp hsat)

/-- Soundness and completeness of `HDIRepairedProves`: `HDIRepairedProves φ ↔ φ.IsValid`. -/
theorem hdiRepairedProves_iff_isValid {K : Type u} {φ : HDIFormula K} :
    HDIRepairedProves φ ↔ φ.IsValid :=
  ⟨HDIRepairedProves.isValid, hdiRepairedProves_of_isValid⟩

end HDIRepairedCompleteness

end Papers.arxiv_2603_09569
