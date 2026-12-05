module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919 (v1),
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04919.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Reaction Chain Reduction Example

This file formalizes the two-species, three-reaction chain reduction example
($\varnothing \xrightarrow{e_1} v_1 \xrightarrow{e_2} v_2 \xrightarrow{e_3} \varnothing$)
with subnetwork $\gamma = (\{v_1\}, \{e_2\})$ in Lean with standard Lean axioms.

It verifies the stoichiometry matrix, surjectivity, output-completeness, and zero buffering index
$\lambda(\gamma) = 0$, documents why mapping $e_2 \mapsto e_*$ onto the loop-free reduced network
or requiring $\varphi_0(t(e_1)) = t(e_1)$ fails literal strict `CRN.Hom` preservation, and
constructs both the repaired strict `CRN.IsReductionMorphism` (adjoining a self-loop for $e_2$) and
the net-stoichiometric reduction morphism `CRN.StoichReductionMorphism` onto the loop-free
reduced network.

## Main declarations

- `Papers.arxiv_2604_04919.example4_2CRN`,
  `Papers.arxiv_2604_04919.example4_2Subnetwork`,
  `Papers.arxiv_2604_04919.isOutputComplete_example4_2Subnetwork`,
  `Papers.arxiv_2604_04919.example4_2CRN_stoichMatrix_eq`,
  `Papers.arxiv_2604_04919.surjective_example4_2CRN_stoichFunLin`,
  `Papers.arxiv_2604_04919.example4_2_bufferingIndex_eq_zero`:
  chain CRN, subnetwork, output-completeness, and $\lambda(\gamma) = 0$.
- `Papers.arxiv_2604_04919.example4_2ReducedCRN`,
  `Papers.arxiv_2604_04919.example4_2SpeciesMap`,
  `Papers.arxiv_2604_04919.example4_2_no_basepoint_crnHom`,
  `Papers.arxiv_2604_04919.example4_2_no_crnHom_with_speciesMap`,
  `Papers.arxiv_2604_04919.example4_2_external_target_rewired`:
  discrepancy witnesses for basepoint mapping and external reaction rewiring.
- `Papers.arxiv_2604_04919.example4_2SelfLoopCRN`,
  `Papers.arxiv_2604_04919.example4_2SelfLoopHom`,
  `Papers.arxiv_2604_04919.isReductionMorphism_example4_2SelfLoopHom`,
  `Papers.arxiv_2604_04919.example4_2StoichReductionMorphism`:
  repaired strict reduction morphism (with self-loop) and net-stoichiometric reduction morphism.
- `Papers.arxiv_2604_04919.exists_isReductionMorphism_with_degenerate_ext`:
  witness showing `CRN.IsReductionMorphism` accommodates a degenerate external reaction.

## Source correspondence

- Chapter 4, Example (`cat_crn.tex`, lines 395–486, `arXiv:2604.04919v1`, cf. Example 5 of
  Hirono et al. 2021): `example4_2CRN`, `example4_2Subnetwork`, `example4_2ReducedCRN`,
  `example4_2_no_basepoint_crnHom`, `example4_2_external_target_rewired`,
  `example4_2SelfLoopHom`, `example4_2StoichReductionMorphism`,
  `example4_2_bufferingIndex_eq_zero`.

## Formalization notes

See `Papers/arxiv_2604_04919/README.md` (`## Formalization Notes`) for basepoint image
(`example4_2_no_basepoint_crnHom`, `example4_2_no_crnHom_with_speciesMap`) and external target
rewiring (`example4_2_external_target_rewired`) in `cat_crn.tex` lines 380–486.
-/

public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

/-- Source map of `example4_2CRN` ($\varnothing \xrightarrow{e_1} v_1 \xrightarrow{e_2} v_2
\xrightarrow{e_3} \varnothing$). -/
@[expose] def example4_2Source : Option (Fin 3) → Fin 2 → ℝ
  | none => 0
  | some 0 => 0
  | some 1 => Pi.single 0 1
  | some 2 => Pi.single 1 1

/-- Target map of `example4_2CRN`. -/
@[expose] def example4_2Target : Option (Fin 3) → Fin 2 → ℝ
  | none => 0
  | some 0 => Pi.single 0 1
  | some 1 => Pi.single 1 1
  | some 2 => 0

/-- The chain CRN $\varnothing \xrightarrow{e_1} v_1 \xrightarrow{e_2} v_2 \xrightarrow{e_3}
\varnothing$. -/
@[expose] def example4_2CRN : CRN.{0} :=
  { V := Fin 2, E := Fin 3, s := example4_2Source, t := example4_2Target,
    s_none := rfl, t_none := rfl }

/-- Finite species instance on `example4_2CRN.V`. -/
local instance instFintypeExample4_2CRNV : Fintype example4_2CRN.V :=
  inferInstanceAs (Fintype (Fin 2))

/-- Finite reaction instance on `example4_2CRN.E`. -/
local instance instFintypeExample4_2CRNE : Fintype example4_2CRN.E :=
  inferInstanceAs (Fintype (Fin 3))

/-- Subnetwork $\gamma = (\{v_1\}, \{e_2\})$ (`Vγ = {0}`, `Eγ = {1}`) of `example4_2CRN`. -/
@[expose] def example4_2Subnetwork : example4_2CRN.Subnetwork := ⟨{(0 : Fin 2)}, {(1 : Fin 3)}⟩

/-- `example4_2Subnetwork` is output-complete. -/
theorem isOutputComplete_example4_2Subnetwork : example4_2Subnetwork.IsOutputComplete := by
  intro (e : Fin 3) he (v : Fin 2) hv
  have hv0 : v = 0 := Set.mem_singleton_iff.mp hv
  subst hv0
  change example4_2Source (some e) 0 = 0
  fin_cases e
  · rfl
  · exact absurd (Set.mem_singleton (1 : Fin 3)) he
  · norm_num [example4_2Source, Pi.single_apply]

/-- Explicit $2 \times 3$ stoichiometry matrix of `example4_2CRN`, defined via `Matrix.of`. -/
def example4_2StoichMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | _, _ => 0

/-- Explicit stoichiometry matrix entries of `example4_2CRN`. -/
theorem example4_2CRN_stoichMatrix_eq :
    example4_2CRN.stoichMatrix = example4_2StoichMatrix := by
  ext (i : Fin 2) (j : Fin 3)
  change example4_2Target (some j) i - example4_2Source (some j) i = example4_2StoichMatrix i j
  fin_cases i <;> fin_cases j <;>
    norm_num [example4_2Source, example4_2Target, example4_2StoichMatrix, Pi.single_apply]

/-- `example4_2CRN.stoichFunLin` is surjective. -/
theorem surjective_example4_2CRN_stoichFunLin :
    Function.Surjective example4_2CRN.stoichFunLin := by
  intro y
  let r : example4_2CRN.E → ℝ := fun (j : Fin 3) ↦
    match j with
    | 0 => y (0 : Fin 2)
    | 1 => 0
    | 2 => -y (1 : Fin 2)
  refine ⟨r, funext fun (v : Fin 2) ↦ ?_⟩
  have huniv : example4_2CRN.stoichFunLin r v =
      ∑ a : Fin 3, example4_2CRN.stoichMatrix v a * r a := by
    change ∑ a : example4_2CRN.E, example4_2CRN.stoichMatrix v a * r a = _
    exact Finset.sum_equiv (Equiv.refl (Fin 3))
      (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩) (fun _ _ ↦ rfl)
  rw [huniv, example4_2CRN_stoichMatrix_eq, Fin.sum_univ_three]
  fin_cases v
  · change (1 : ℝ) * y (0 : Fin 2) + (-1) * 0 + 0 * (-y (1 : Fin 2)) = y (0 : Fin 2); ring
  · change (0 : ℝ) * y (0 : Fin 2) + 1 * 0 + (-1) * (-y (1 : Fin 2)) = y (1 : Fin 2); ring

/-- In `example4_2CRN`, `example4_2Subnetwork` has buffering index $\lambda(\gamma) = 0$. -/
theorem example4_2_bufferingIndex_eq_zero :
    bufferingIndex example4_2CRN example4_2Subnetwork = 0 := by
  have hcardV : Nat.card example4_2Subnetwork.Vγ = 1 := by
    change Nat.card ({(0 : Fin 2)} : Set (Fin 2)) = 1; simp
  have hcardE : Nat.card example4_2Subnetwork.Eγ = 1 := by
    change Nat.card ({(1 : Fin 3)} : Set (Fin 3)) = 1; simp
  have hsupp : supportedKer example4_2CRN example4_2Subnetwork = ⊥ := by
    rw [eq_bot_iff]; intro r hr; rw [mem_supportedKer] at hr
    have hr0 : r (0 : Fin 3) = 0 := hr.2 (0 : Fin 3)
      (by intro h; exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h)) (by decide))
    have hr2 : r (2 : Fin 3) = 0 := hr.2 (2 : Fin 3)
      (by intro h; exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h)) (by decide))
    have hrow0 := congrFun hr.1 (0 : Fin 2)
    have huniv : example4_2CRN.stoichFunLin r (0 : Fin 2) =
        ∑ a : Fin 3, example4_2CRN.stoichMatrix (0 : Fin 2) a * r a := by
      change ∑ a : example4_2CRN.E, example4_2CRN.stoichMatrix (0 : Fin 2) a * r a = _
      exact Finset.sum_equiv (Equiv.refl (Fin 3))
        (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩) (fun _ _ ↦ rfl)
    rw [huniv, example4_2CRN_stoichMatrix_eq, Fin.sum_univ_three] at hrow0
    have hrow0' : (1 : ℝ) * r (0 : Fin 3) + (-1) * r (1 : Fin 3) + 0 * r (2 : Fin 3) = 0 :=
      hrow0
    rw [hr0, hr2] at hrow0'
    have hr1 : r (1 : Fin 3) = 0 := by linarith
    ext (a : Fin 3); fin_cases a <;> assumption
  rw [bufferingIndex_def, hcardV, hcardE, hsupp,
    projectedCoker_eq_bot_of_surjective _ _ surjective_example4_2CRN_stoichFunLin]
  simp

/-- Source map of `example4_2ReducedCRN`. -/
@[expose] def example4_2ReducedSource : Option (Fin 2) → Fin 1 → ℝ
  | none => 0
  | some 0 => 0
  | some 1 => Pi.single 0 1

/-- Target map of `example4_2ReducedCRN`. -/
@[expose] def example4_2ReducedTarget : Option (Fin 2) → Fin 1 → ℝ
  | none => 0
  | some 0 => Pi.single 0 1
  | some 1 => 0

/-- The loop-free reduced CRN $\varnothing \xrightarrow{e'_1} v'_2 \xrightarrow{e'_3}
\varnothing$. -/
@[expose] def example4_2ReducedCRN : CRN.{0} :=
  { V := Fin 1, E := Fin 2, s := example4_2ReducedSource, t := example4_2ReducedTarget,
    s_none := rfl, t_none := rfl }

/-- The species lump-sum linear map $\varphi_0(x)(0) = x(0) + x(1)$. -/
def example4_2SpeciesMap : (example4_2CRN.V → ℝ) →ₗ[ℝ] (example4_2ReducedCRN.V → ℝ) where
  toFun x _ := x (0 : Fin 2) + x (1 : Fin 2)
  map_add' x y := funext fun _ ↦ by
    change x (0 : Fin 2) + y (0 : Fin 2) + (x (1 : Fin 2) + y (1 : Fin 2)) =
      x (0 : Fin 2) + x (1 : Fin 2) + (y (0 : Fin 2) + y (1 : Fin 2))
    ring
  map_smul' c x := funext fun _ ↦ by
    change c * x (0 : Fin 2) + c * x (1 : Fin 2) = c * (x (0 : Fin 2) + x (1 : Fin 2))
    ring

/-- No pointed reaction map collapsing $e_2$ to `none` intertwines `s` with
`example4_2SpeciesMap`. -/
theorem example4_2_no_basepoint_crnHom :
    ¬ ∃ φ : example4_2CRN ⟶ example4_2ReducedCRN,
        φ.φ₀ = example4_2SpeciesMap ∧ φ.φ₁.toFun (some (1 : Fin 3)) = none := by
  rintro ⟨φ, hφ₀, hφ₁⟩
  have hs := congrFun (φ.comm_s (some (1 : Fin 3))) (0 : Fin 1)
  rw [hφ₀, hφ₁] at hs
  change example4_2Source (some 1) 0 + example4_2Source (some 1) 1 =
    example4_2ReducedSource none 0 at hs
  norm_num [example4_2Source, example4_2ReducedSource, Pi.single_apply] at hs

/-- No morphism `example4_2CRN ⟶ example4_2ReducedCRN` has species component
`example4_2SpeciesMap`. -/
theorem example4_2_no_crnHom_with_speciesMap :
    ¬ ∃ φ : example4_2CRN ⟶ example4_2ReducedCRN, φ.φ₀ = example4_2SpeciesMap := by
  rintro ⟨φ, hφ₀⟩
  have hs := congrFun (φ.comm_s (some (1 : Fin 3))) (0 : Fin 1)
  have ht := congrFun (φ.comm_t (some (1 : Fin 3))) (0 : Fin 1)
  rw [hφ₀] at hs ht
  rcases h : φ.φ₁.toFun (some (1 : Fin 3)) with _ | (e' : Fin 2)
  · rw [h] at hs
    change example4_2Source (some 1) 0 + example4_2Source (some 1) 1 =
      example4_2ReducedSource none 0 at hs
    norm_num [example4_2Source, example4_2ReducedSource, Pi.single_apply] at hs
  · fin_cases e'
    · rw [h] at hs
      change example4_2Source (some 1) 0 + example4_2Source (some 1) 1 =
        example4_2ReducedSource (some 0) 0 at hs
      norm_num [example4_2Source, example4_2ReducedSource, Pi.single_apply] at hs
    · rw [h] at ht
      change example4_2Target (some 1) 0 + example4_2Target (some 1) 1 =
        example4_2ReducedTarget (some 1) 0 at ht
      norm_num [example4_2Target, example4_2ReducedTarget, Pi.single_apply] at ht

/-- Canonical subspace inclusion embedding $v'_2$ as $v_2$ (`1`). -/
def example4_2ExtSubspaceIncl : (example4_2ReducedCRN.V → ℝ) →ₗ[ℝ] (example4_2CRN.V → ℝ) where
  toFun y (i : Fin 2) := if i = 0 then 0 else y (0 : Fin 1)
  map_add' y₁ y₂ := funext fun (i : Fin 2) ↦ by
    fin_cases i
    · change (0 : ℝ) = 0 + 0; ring
    · change y₁ (0 : Fin 1) + y₂ (0 : Fin 1) = y₁ (0 : Fin 1) + y₂ (0 : Fin 1); rfl
  map_smul' c y := funext fun (i : Fin 2) ↦ by
    fin_cases i
    · change (0 : ℝ) = c * 0; ring
    · change c * y (0 : Fin 1) = c * y (0 : Fin 1); rfl

/-- External reaction $e_1 = 0 \notin E_\gamma$ has its target rewired by
`example4_2SpeciesMap`. -/
theorem example4_2_external_target_rewired :
    ((0 : Fin 3) : example4_2CRN.E) ∉ example4_2Subnetwork.Eγ ∧
      example4_2ExtSubspaceIncl (example4_2SpeciesMap (example4_2CRN.t (some (0 : Fin 3)))) ≠
        example4_2CRN.t (some (0 : Fin 3)) ∧
      example4_2SpeciesMap (example4_2CRN.t (some (0 : Fin 3))) (0 : Fin 1) ≠
        example4_2CRN.t (some (0 : Fin 3)) (1 : Fin 2) := by
  refine ⟨fun h ↦ absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h)) (by decide),
    fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h (0 : Fin 2)
    change (0 : ℝ) = example4_2Target (some 0) 0 at h0
    norm_num [example4_2Target, Pi.single_apply] at h0
  · change example4_2Target (some 0) 0 + example4_2Target (some 0) 1 ≠
      example4_2Target (some 0) 1
    norm_num [example4_2Target, Pi.single_apply]

/-- Source map of `example4_2SelfLoopCRN`. -/
@[expose] def example4_2SelfLoopSource : Option (Fin 3) → Fin 1 → ℝ
  | none => 0
  | some 0 => 0
  | some 1 => Pi.single 0 1
  | some 2 => Pi.single 0 1

/-- Target map of `example4_2SelfLoopCRN`. -/
@[expose] def example4_2SelfLoopTarget : Option (Fin 3) → Fin 1 → ℝ
  | none => 0
  | some 0 => Pi.single 0 1
  | some 1 => Pi.single 0 1
  | some 2 => 0

/-- Reduced CRN on $V' = \mathrm{Fin}\,1$, $E' = \mathrm{Fin}\,3$ with self-loop $e' = 1$. -/
@[expose] def example4_2SelfLoopCRN : CRN.{0} :=
  { V := Fin 1, E := Fin 3, s := example4_2SelfLoopSource, t := example4_2SelfLoopTarget,
    s_none := rfl, t_none := rfl }

/-- Reaction `1` in `example4_2SelfLoopCRN` is the unique degenerate non-basepoint reaction. -/
theorem example4_2SelfLoopCRN_isDegenerate_iff (e' : Fin 3) :
    example4_2SelfLoopCRN.IsDegenerate (some e') ↔ e' = 1 := by
  fin_cases e'
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have h0 := congrFun h.1 (0 : Fin 1)
    change example4_2SelfLoopSource (some 0) 0 = example4_2SelfLoopTarget (some 0) 0 at h0
    norm_num [example4_2SelfLoopSource, example4_2SelfLoopTarget, Pi.single_apply] at h0
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, fun (v : Fin 1) ↦ ?_⟩⟩
    fin_cases v; change 0 ≤ example4_2SelfLoopSource (some 1) 0
    norm_num [example4_2SelfLoopSource, Pi.single_apply]
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have h0 := congrFun h.1 (0 : Fin 1)
    change example4_2SelfLoopSource (some 2) 0 = example4_2SelfLoopTarget (some 2) 0 at h0
    norm_num [example4_2SelfLoopSource, example4_2SelfLoopTarget, Pi.single_apply] at h0

/-- CRN morphism `example4_2CRN ⟶ example4_2SelfLoopCRN` mapping $e_2 = 1$ onto the self-loop
`1`. -/
def example4_2SelfLoopHom : example4_2CRN ⟶ example4_2SelfLoopCRN where
  φ₀ :=
    { toFun := fun x _ ↦ x (0 : Fin 2) + x (1 : Fin 2)
      map_add' := fun x y ↦ funext fun _ ↦ by
        change x (0 : Fin 2) + y (0 : Fin 2) + (x (1 : Fin 2) + y (1 : Fin 2)) =
          x (0 : Fin 2) + x (1 : Fin 2) + (y (0 : Fin 2) + y (1 : Fin 2))
        ring
      map_smul' := fun c x ↦ funext fun _ ↦ by
        change c * x (0 : Fin 2) + c * x (1 : Fin 2) = c * (x (0 : Fin 2) + x (1 : Fin 2))
        ring }
  φ₁ := ⟨id, rfl⟩
  comm_s o := by
    ext (v : Fin 1); fin_cases v; rcases o with _ | (e : Fin 3)
    · change (0 : ℝ) + 0 = 0; ring
    · change example4_2Source (some e) 0 + example4_2Source (some e) 1 =
        example4_2SelfLoopSource (some e) 0
      fin_cases e <;> norm_num [example4_2Source, example4_2SelfLoopSource, Pi.single_apply]
  comm_t o := by
    ext (v : Fin 1); fin_cases v; rcases o with _ | (e : Fin 3)
    · change (0 : ℝ) + 0 = 0; ring
    · change example4_2Target (some e) 0 + example4_2Target (some e) 1 =
        example4_2SelfLoopTarget (some e) 0
      fin_cases e <;> norm_num [example4_2Target, example4_2SelfLoopTarget, Pi.single_apply]

/-- `example4_2SelfLoopHom` satisfies `CRN.IsReductionMorphism` along `0 ↦ 1`. -/
theorem isReductionMorphism_example4_2SelfLoopHom :
    CRN.IsReductionMorphism example4_2Subnetwork example4_2SelfLoopHom
      ⟨fun _ ↦ (1 : Fin 2), fun (a : Fin 1) (b : Fin 1) _ ↦ Subsingleton.elim a b⟩ where
  incl_notMem := by
    intro _ h; have h1 : (1 : Fin 2) = 0 := Set.mem_singleton_iff.mp h
    exact absurd h1 (by decide)
  degenerate_on_int (e : Fin 3) he := by
    have he1 : e = (1 : Fin 3) := Set.mem_singleton_iff.mp he
    subst he1
    rw [example4_2SelfLoopHom.comm_s (some (1 : Fin 3)),
      example4_2SelfLoopHom.comm_t (some (1 : Fin 3))]
    rfl
  bijOn_ext := by
    let eqv : ↑example4_2Subnetwork.Eγᶜ ≃ ↑{e' : Fin 3 | e' ≠ 1} :=
      { toFun := fun e ↦ ⟨e.1, fun h ↦ e.2 (Set.mem_singleton_iff.mpr h)⟩
        invFun := fun e' ↦ ⟨e'.1, fun h ↦ e'.2 (Set.mem_singleton_iff.mp h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨{e' : Fin 3 | e' ≠ 1}, eqv, fun _ ↦ rfl, ?_, ?_⟩
    · intro (e : Fin 3) he (e' : Fin 3) he' h
      have he1 : e = (1 : Fin 3) := Set.mem_singleton_iff.mp he
      have he'ne : e' ≠ 1 := he'
      change some e = some e' at h
      exact he'ne ((Option.some.inj h).symm.trans he1)
    · intro (e' : Fin 3) he'
      refine ⟨(1 : Fin 3), Set.mem_singleton (1 : Fin 3), ?_⟩
      have he1 : e' = 1 := Classical.byContradiction he'
      rw [he1]
      rfl
  id_on_ext x hx (v' : Fin 1) := by
    fin_cases v'
    have hx0 : x (0 : Fin 2) = 0 := hx (0 : Fin 2) (Set.mem_singleton _)
    change x (0 : Fin 2) + x (1 : Fin 2) = x (1 : Fin 2)
    rw [hx0, zero_add]

/-- Explicit stoichiometric reduction morphism from `example4_2CRN` onto
`example4_2ReducedCRN`. -/
def example4_2StoichReductionMorphism :
    CRN.StoichReductionMorphism example4_2Subnetwork example4_2ReducedCRN where
  φ₀ := example4_2SpeciesMap
  φ₁ :=
    { toFun := fun (o : Option (Fin 3)) ↦
        match o with
        | none => none
        | some 0 => some (0 : Fin 2)
        | some 1 => none
        | some 2 => some (1 : Fin 2)
      map_point := rfl }
  incl := ⟨fun _ ↦ (1 : Fin 2), fun (a : Fin 1) (b : Fin 1) _ ↦ Subsingleton.elim a b⟩
  incl_notMem := by
    intro _ h; have h1 : (1 : Fin 2) = 0 := Set.mem_singleton_iff.mp h
    exact absurd h1 (by decide)
  comm_pointedStoich o := by
    ext (v : Fin 1); fin_cases v; rcases o with _ | (e : Fin 3)
    · simp
    · fin_cases e
      · change (example4_2Target (some 0) 0 - example4_2Source (some 0) 0) +
            (example4_2Target (some 0) 1 - example4_2Source (some 0) 1) =
          example4_2ReducedTarget (some 0) 0 - example4_2ReducedSource (some 0) 0
        norm_num [example4_2Source, example4_2Target, example4_2ReducedSource,
          example4_2ReducedTarget, Pi.single_apply]
      · change (example4_2Target (some 1) 0 - example4_2Source (some 1) 0) +
            (example4_2Target (some 1) 1 - example4_2Source (some 1) 1) =
          example4_2ReducedTarget none 0 - example4_2ReducedSource none 0
        norm_num [example4_2Source, example4_2Target, example4_2ReducedSource,
          example4_2ReducedTarget, Pi.single_apply]
      · change (example4_2Target (some 2) 0 - example4_2Source (some 2) 0) +
            (example4_2Target (some 2) 1 - example4_2Source (some 2) 1) =
          example4_2ReducedTarget (some 1) 0 - example4_2ReducedSource (some 1) 0
        norm_num [example4_2Source, example4_2Target, example4_2ReducedSource,
          example4_2ReducedTarget, Pi.single_apply]
  map_int_eq_none (e : Fin 3) he := by
    have he1 : e = (1 : Fin 3) := Set.mem_singleton_iff.mp he
    subst he1; rfl
  extEquiv :=
    { toFun := fun e ↦ if (e.1 : Fin 3).val = 0 then (0 : Fin 2) else (1 : Fin 2)
      invFun := fun (i : Fin 2) ↦ if i.val = 0 then
        ⟨(0 : Fin 3), by
          intro h; exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h)) (by decide)⟩
        else ⟨(2 : Fin 3), by
          intro h; exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h)) (by decide)⟩
      left_inv := fun ⟨(e : Fin 3), he⟩ ↦ by
        fin_cases e <;> first | rfl | exact absurd (Set.mem_singleton (1 : Fin 3)) he
      right_inv := fun (e' : Fin 2) ↦ by fin_cases e' <;> rfl }
  map_ext_eq_some := fun ⟨(e : Fin 3), he⟩ ↦ by
    fin_cases e <;> first | rfl | exact absurd (Set.mem_singleton (1 : Fin 3)) he
  id_on_ext x hx (v' : Fin 1) := by
    fin_cases v'
    have hx0 : x (0 : Fin 2) = 0 := hx (0 : Fin 2) (Set.mem_singleton _)
    change x (0 : Fin 2) + x (1 : Fin 2) = x (1 : Fin 2)
    rw [hx0, zero_add]

/-- Positive witness that `CRN.IsReductionMorphism` accommodates an external degenerate reaction
$e \in E \setminus E_\gamma$ with `Γ.IsDegenerate (some e)`. -/
theorem exists_isReductionMorphism_with_degenerate_ext :
    ∃ (Γ Γ' : CRN.{0}) (γ : Γ.Subnetwork) (φ : Γ ⟶ Γ') (incl : Γ'.V ↪ Γ.V) (e : Γ.E),
      e ∉ γ.Eγ ∧ Γ.IsDegenerate (some e) ∧ CRN.IsReductionMorphism γ φ incl := by
  let Γ : CRN.{0} :=
    { V := Fin 2, E := Fin 2,
      s := fun o ↦ o.elim 0 fun (e : Fin 2) ↦ Pi.single e (1 : ℝ),
      t := fun o ↦ o.elim 0 fun (e : Fin 2) ↦
        if e = 0 then 0 else Pi.single (1 : Fin 2) (1 : ℝ),
      s_none := rfl, t_none := rfl }
  let γ : Γ.Subnetwork := ⟨{(0 : Fin 2)}, {(0 : Fin 2)}⟩
  let Γ' : CRN.{0} :=
    { V := Fin 1, E := Fin 1,
      s := fun o ↦ o.elim 0 fun _ ↦ Pi.single (0 : Fin 1) (1 : ℝ),
      t := fun o ↦ o.elim 0 fun _ ↦ Pi.single (0 : Fin 1) (1 : ℝ),
      s_none := rfl, t_none := rfl }
  let φ₀ : (Γ.V → ℝ) →ₗ[ℝ] (Γ'.V → ℝ) :=
    { toFun := fun x _ ↦ x (1 : Fin 2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ₁ : Γ.pointedEdges ⟶ Γ'.pointedEdges :=
    { toFun := fun o ↦ o.bind fun (e : Fin 2) ↦ if e = 0 then none else some (0 : Fin 1)
      map_point := rfl }
  let φ : Γ ⟶ Γ' :=
    { φ₀ := φ₀
      φ₁ := φ₁
      comm_s := fun o ↦ by
        ext (v : Fin 1)
        have hv0 : v = 0 := Subsingleton.elim v 0
        subst hv0
        rcases o with _ | (e : Fin 2)
        · rfl
        · by_cases he0 : e = 0
          · subst he0
            simp [φ₀, φ₁, Γ, Γ']
          · have he1 : e = 1 := by omega
            subst he1
            simp [φ₀, φ₁, Γ, Γ']
      comm_t := fun o ↦ by
        ext (v : Fin 1)
        have hv0 : v = 0 := Subsingleton.elim v 0
        subst hv0
        rcases o with _ | (e : Fin 2)
        · rfl
        · by_cases he0 : e = 0
          · subst he0
            simp [φ₀, φ₁, Γ, Γ']
          · have he1 : e = 1 := by omega
            subst he1
            simp [φ₀, φ₁, Γ, Γ'] }
  let incl : Γ'.V ↪ Γ.V :=
    ⟨fun _ ↦ (1 : Fin 2), fun (a : Fin 1) (b : Fin 1) _ ↦ Subsingleton.elim a b⟩
  have h1_notMem_E : (1 : Fin 2) ∉ γ.Eγ := by
    intro h
    have h1 : (1 : Fin 2) = 0 := Set.mem_singleton_iff.mp h
    exact absurd h1 (by decide)
  refine ⟨Γ, Γ', γ, φ, incl, (1 : Fin 2), h1_notMem_E, ?_, ?_⟩
  · refine ⟨?_, fun (v : Fin 2) ↦ ?_⟩
    · simp [Γ]
    · by_cases hv0 : v = 0
      · subst hv0; simp [Γ]
      · have hv1 : v = 1 := by omega
        subst hv1; simp [Γ]
  · refine
      { incl_notMem := by
          intro _ h
          have h1 : (1 : Fin 2) = 0 := Set.mem_singleton_iff.mp h
          exact absurd h1 (by decide)
        degenerate_on_int := fun (e : Fin 2) he ↦ by
          have he0 : e = (0 : Fin 2) := Set.mem_singleton_iff.mp he
          subst he0
          ext (v : Fin 1)
          have hv0 : v = 0 := Subsingleton.elim v 0
          subst hv0
          simp [φ, φ₀, Γ]
        bijOn_ext := by
          let eqv : ↑γ.Eγᶜ ≃ ↑(Set.univ : Set Γ'.E) :=
            { toFun := fun _ ↦ ⟨(0 : Fin 1), Set.mem_univ _⟩
              invFun := fun _ ↦ ⟨(1 : Fin 2), h1_notMem_E⟩
              left_inv := fun ⟨(e : Fin 2), he⟩ ↦ by
                by_cases he0 : e = 0
                · subst he0; exact absurd (Set.mem_singleton (0 : Fin 2)) he
                · have he1 : e = 1 := by omega
                  subst he1; rfl
              right_inv := fun ⟨(e' : Fin 1), _⟩ ↦ by
                have he0 : e' = 0 := Subsingleton.elim e' 0
                subst he0; rfl }
          refine ⟨Set.univ, eqv, ?_, ?_, ?_⟩
          · rintro ⟨(e : Fin 2), he⟩
            by_cases he0 : e = 0
            · subst he0; exact absurd (Set.mem_singleton (0 : Fin 2)) he
            · have he1 : e = 1 := by omega
              subst he1
              simp [eqv, φ, φ₁]
          · intro (e : Fin 2) he (e' : Fin 1) _ h
            have he0 : e = (0 : Fin 2) := Set.mem_singleton_iff.mp he
            subst he0
            simp [φ, φ₁] at h
          · intro e' he'
            exact absurd (Set.mem_univ e') he'
        id_on_ext := fun _ _ _ ↦ rfl }

end Papers.arxiv_2604_04919
