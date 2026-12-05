module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Robbins, Connor Lawless, Madeleine
   Udell, Ellen Vitercik, "FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving",
   arXiv:2608.25220 (v1), https://arxiv.org/abs/2608.25220. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2608_25220.Formulations

/-!
# Constructive, Audet, and Quasi-Karp MILP Reformulations

This module formalizes algebraic and complexity-theoretic notions of MILP reformulation
(`MILPReformulation`, `ReformulationConstruction`, `ConstructiveReformulation`,
`InstantiatedConstructiveReformulation`, `AudetReformulation`, and `QuasiKarpEquivalence`), proves
that constructive reformulation implies Audet reformulation and Quasi-Karp equivalence under
standard Lean axioms, establishes the objective-level bijection on attained value sets, and proves
valid cutting-plane and non-bijective lifting/rescaling reformulation properties.

## Main declarations

- `Papers.«arxiv-2608.25220».MILPReformulation`: algebraic reformulation certificate.
- `Papers.«arxiv-2608.25220».ReformulationConstruction`,
  `Papers.«arxiv-2608.25220».ConstructiveReformulation`,
  `Papers.«arxiv-2608.25220».InstantiatedConstructiveReformulation`: polynomial-time constructive
  reformulation constructions and predicates.
- `Papers.«arxiv-2608.25220».AudetReformulation`, `Papers.«arxiv-2608.25220».QuasiKarpEquivalence`:
  Audet and Quasi-Karp reformulation predicates.
- `Papers.«arxiv-2608.25220».ConstructiveReformulation.audetReformulation`,
  `Papers.«arxiv-2608.25220».InstantiatedConstructiveReformulation.quasiKarpEquivalence`,
  `Papers.«arxiv-2608.25220».constructive_implies_audet_and_quasiKarp`: constructive-to-Audet and
  Quasi-Karp implications.
- `Papers.«arxiv-2608.25220».MILPReformulation.bijOn_attainedValues`,
  `Papers.«arxiv-2608.25220».MILPReformulation.cardinal_attainedValues_eq`: attained-value
  bijection and cardinality equality.

## Source correspondence

- `definitions/audet.tex` (`\label{def:audet}`): `AudetReformulation`.
- `sections/4_reformulations.tex` (`\label{def:quasi-karp-equivalence}`,
  `\label{prop:constructive-audet}`, Sherali comparison), `proofs/constructive_audet.tex`:
  `QuasiKarpEquivalence`, `ConstructiveReformulation.audetReformulation`,
  `InstantiatedConstructiveReformulation.quasiKarpEquivalence`,
  `constructive_implies_audet_and_quasiKarp`, `liftedSlack_milpReformulation_and_card_ne`.
- `definitions/constructive.tex` (`\label{def:constructive}`): `ReformulationConstruction`,
  `ReformulationConstruction.HoldsAt`, `ConstructiveReformulation`,
  `InstantiatedConstructiveReformulation`.
- `appendix/2_lean_formalization.tex` (`\label{lst:lean-formalizations}`): `MILPReformulation`.
- `lemmas/c_objective_level_bijection.tex` (`\label{lem:c-objective-level-bijection}`),
  `proofs/c_objective_level_bijection.tex`: `MILPReformulation.bijOn_attainedValues`,
  `MILPReformulation.cardinal_attainedValues_eq`,
  `ReformulationConstruction.HoldsAt.bijOn_attainedValues`,
  `ReformulationConstruction.HoldsAt.cardinal_attainedValues_eq`.
- `appendix/6_invalid_reformulations.tex` (`\label{sec:evocut}`):
  `MILPFormulation.AdmitsCut.toMILPReformulation`,
  `MILPFormulation.AdmitsCut.constructiveReformulation`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25220

universe u₁ v₁ u₂ v₂

/-! ### Algebraic reformulation certificate -/

/-- Algebraic constructive reformulation certificate from `F` to `G`, packaging parameter,
forward, backward, and strictly monotone objective mappings satisfying forward/backward
feasibility and objective preservation across all instances. -/
structure MILPReformulation (F : MILPFormulation.{u₁, v₁}) (G : MILPFormulation.{u₂, v₂}) where
  /-- Parameter mapping `Φ_p : P → P'`. -/
  paramMap : F.ParamSpace → G.ParamSpace
  /-- Forward variable mapping `Φ_fwd(·; p) : Vars(p) → Vars'(Φ_p(p))`. -/
  fwd : (p : F.ParamSpace) → F.VarSpace p → G.VarSpace (paramMap p)
  /-- Backward variable mapping `Φ_bwd(·; p) : Vars'(Φ_p(p)) → Vars(p)`. -/
  bwd : (p : F.ParamSpace) → G.VarSpace (paramMap p) → F.VarSpace p
  /-- Forward feasibility preservation: `x ∈ F(p) → Φ_fwd(x; p) ∈ F'(Φ_p(p))`. -/
  fwd_feas : ∀ (p : F.ParamSpace) (x : F.VarSpace p),
    F.feasible p x → G.feasible (paramMap p) (fwd p x)
  /-- Backward feasibility preservation: `x' ∈ F'(Φ_p(p)) → Φ_bwd(x'; p) ∈ F(p)`. -/
  bwd_feas : ∀ (p : F.ParamSpace) (x' : G.VarSpace (paramMap p)),
    G.feasible (paramMap p) x' → F.feasible p (bwd p x')
  /-- Strictly increasing objective transformation `Φ_obj : ℝ → ℝ`. -/
  objMap : ℝ → ℝ
  /-- Strict monotonicity of `objMap`. -/
  objMap_mono : StrictMono objMap
  /-- Forward objective preservation on feasible points. -/
  fwd_obj : ∀ (p : F.ParamSpace) (x : F.VarSpace p),
    F.feasible p x → G.obj (paramMap p) (fwd p x) = objMap (F.obj p x)
  /-- Backward objective preservation on feasible points. -/
  bwd_obj : ∀ (p : F.ParamSpace) (x' : G.VarSpace (paramMap p)),
    G.feasible (paramMap p) x' → G.obj (paramMap p) x' = objMap (F.obj p (bwd p x'))

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

open Matrix

universe u₁ v₁ u₂ v₂

private lemma isOptimal_fwd_aux {F : MILPFormulation.{u₁, v₁}} {G : MILPFormulation.{u₂, v₂}}
    {p : F.ParamSpace} {p' : G.ParamSpace} {fwd : F.VarSpace p → G.VarSpace p'}
    {bwd : G.VarSpace p' → F.VarSpace p} {objMap : ℝ → ℝ}
    (hfwd_feas : ∀ x, F.feasible p x → G.feasible p' (fwd x))
    (hbwd_feas : ∀ x', G.feasible p' x' → F.feasible p (bwd x'))
    (hmono : StrictMono objMap)
    (hfwd_obj : ∀ x, F.feasible p x → G.obj p' (fwd x) = objMap (F.obj p x))
    (hbwd_obj : ∀ x', G.feasible p' x' → G.obj p' x' = objMap (F.obj p (bwd x')))
    {x : F.VarSpace p} (hx : F.IsOptimal p x) : G.IsOptimal p' (fwd x) := by
  rw [MILPFormulation.isOptimal_iff] at hx ⊢
  refine ⟨hfwd_feas x hx.1, fun y' hy' ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  rw [hbwd_obj y' hy', hfwd_obj x hx.1] at hlt
  exact not_le_of_gt (hmono.lt_iff_lt.mp hlt) (hx.2 (bwd y') (hbwd_feas y' hy'))

private lemma isOptimal_bwd_aux {F : MILPFormulation.{u₁, v₁}} {G : MILPFormulation.{u₂, v₂}}
    {p : F.ParamSpace} {p' : G.ParamSpace} {fwd : F.VarSpace p → G.VarSpace p'}
    {bwd : G.VarSpace p' → F.VarSpace p} {objMap : ℝ → ℝ}
    (hfwd_feas : ∀ x, F.feasible p x → G.feasible p' (fwd x))
    (hbwd_feas : ∀ x', G.feasible p' x' → F.feasible p (bwd x'))
    (hmono : StrictMono objMap)
    (hfwd_obj : ∀ x, F.feasible p x → G.obj p' (fwd x) = objMap (F.obj p x))
    (hbwd_obj : ∀ x', G.feasible p' x' → G.obj p' x' = objMap (F.obj p (bwd x')))
    {x' : G.VarSpace p'} (hx' : G.IsOptimal p' x') : F.IsOptimal p (bwd x') := by
  rw [MILPFormulation.isOptimal_iff] at hx' ⊢
  refine ⟨hbwd_feas x' hx'.1, fun y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt' : G.obj p' (fwd y) < G.obj p' x' := by
    rw [hfwd_obj y hy, hbwd_obj x' hx'.1]; exact hmono hlt
  exact not_le_of_gt hlt' (hx'.2 (fwd y) (hfwd_feas y hy))

private lemma image_attainedValues_eq_aux
    {F : MILPFormulation.{u₁, v₁}} {G : MILPFormulation.{u₂, v₂}}
    {p : F.ParamSpace} {p' : G.ParamSpace} {fwd : F.VarSpace p → G.VarSpace p'}
    {bwd : G.VarSpace p' → F.VarSpace p} {objMap : ℝ → ℝ}
    (hfwd_feas : ∀ x, F.feasible p x → G.feasible p' (fwd x))
    (hbwd_feas : ∀ x', G.feasible p' x' → F.feasible p (bwd x'))
    (hfwd_obj : ∀ x, F.feasible p x → G.obj p' (fwd x) = objMap (F.obj p x))
    (hbwd_obj : ∀ x', G.feasible p' x' → G.obj p' x' = objMap (F.obj p (bwd x'))) :
    objMap '' F.attainedValues p = G.attainedValues p' := by
  ext v'
  simp only [Set.mem_image, MILPFormulation.mem_attainedValues_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨fwd x, hfwd_feas x hx, hfwd_obj x hx⟩
  · rintro ⟨x', hx', rfl⟩
    exact ⟨F.obj p (bwd x'), ⟨bwd x', hbwd_feas x' hx', rfl⟩, (hbwd_obj x' hx').symm⟩

namespace MILPReformulation

variable {F : MILPFormulation.{u₁, v₁}} {G : MILPFormulation.{u₂, v₂}}

/-- Forward mapping sends every optimal solution of `F(p)` to an optimal solution of
`G(R.paramMap p)`. -/
theorem isOptimal_fwd (R : MILPReformulation F G) {p : F.ParamSpace} {x : F.VarSpace p}
    (hx : F.IsOptimal p x) : G.IsOptimal (R.paramMap p) (R.fwd p x) :=
  isOptimal_fwd_aux (R.fwd_feas p) (R.bwd_feas p) R.objMap_mono (R.fwd_obj p) (R.bwd_obj p) hx

/-- If `F(p)` has an optimal solution, then `G(R.paramMap p)` also has an optimal solution. -/
theorem hasOptimal (R : MILPReformulation F G) {p : F.ParamSpace} (h : F.HasOptimal p) :
    G.HasOptimal (R.paramMap p) := by
  rw [MILPFormulation.hasOptimal_iff] at h ⊢
  rcases h with ⟨x, hx⟩
  exact ⟨R.fwd p x, R.isOptimal_fwd hx⟩

/-- Backward mapping sends every optimal solution of `G(R.paramMap p)` to an optimal solution of
`F(p)`. -/
theorem isOptimal_bwd (R : MILPReformulation F G) {p : F.ParamSpace}
    {x' : G.VarSpace (R.paramMap p)} (hx' : G.IsOptimal (R.paramMap p) x') :
    F.IsOptimal p (R.bwd p x') :=
  isOptimal_bwd_aux (R.fwd_feas p) (R.bwd_feas p) R.objMap_mono (R.fwd_obj p) (R.bwd_obj p) hx'

/-- Image of the attained objective-value set `V(p)` under `R.objMap` equals `V'(R.paramMap p)`. -/
theorem image_attainedValues_eq (R : MILPReformulation F G) (p : F.ParamSpace) :
    R.objMap '' F.attainedValues p = G.attainedValues (R.paramMap p) :=
  image_attainedValues_eq_aux (R.fwd_feas p) (R.bwd_feas p) (R.fwd_obj p) (R.bwd_obj p)

/-- `R.objMap` restricts to a bijection from `F.attainedValues p` onto
`G.attainedValues (R.paramMap p)`. -/
theorem bijOn_attainedValues (R : MILPReformulation F G) (p : F.ParamSpace) :
    Set.BijOn R.objMap (F.attainedValues p) (G.attainedValues (R.paramMap p)) := by
  refine ⟨fun v hv ↦ ?_, R.objMap_mono.injective.injOn, fun v' hv' ↦ ?_⟩
  · rw [← R.image_attainedValues_eq p]; exact Set.mem_image_of_mem R.objMap hv
  · rw [← R.image_attainedValues_eq p] at hv'; exact hv'

/-- Canonical equivalence `V(p) ≃ V'(R.paramMap p)` induced by `R.objMap`. -/
noncomputable def attainedValuesEquiv (R : MILPReformulation F G) (p : F.ParamSpace) :
    F.attainedValues p ≃ G.attainedValues (R.paramMap p) :=
  (R.bijOn_attainedValues p).equiv

/-- Cardinality equality `|V(p)| = |V'(R.paramMap p)|` between attained objective-value sets. -/
theorem cardinal_attainedValues_eq (R : MILPReformulation F G) (p : F.ParamSpace) :
    Cardinal.mk (F.attainedValues p) = Cardinal.mk (G.attainedValues (R.paramMap p)) :=
  Cardinal.mk_congr (R.attainedValuesEquiv p)

end MILPReformulation

/-! ### Polynomial-time constructive, Audet, and Quasi-Karp reformulations -/

/-- Word encoding of uniform backward-mapping inputs `(p, Φ_p(p), x')` over the disjoint-sum
alphabet `(eF.ParamAlph ⊕ eG.ParamAlph) ⊕ eG.VarAlph`. -/
def encodeBwdInput {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (paramMap : F.ParamSpace → G.ParamSpace)
    (s : Σ p : F.ParamSpace, eG.CodeVars (paramMap p)) :
    List ((eF.ParamAlph ⊕ eG.ParamAlph) ⊕ eG.VarAlph) :=
  Computability.encodeProdList
    (Computability.encodeProdList eF.encodeParam eG.encodeParam)
    id ((s.1, paramMap s.1), eG.encodeVars (paramMap s.1) s.2)

/-- Definitional unfolding of `encodeBwdInput`. -/
lemma encodeBwdInput_def {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (paramMap : F.ParamSpace → G.ParamSpace) (s : Σ p : F.ParamSpace, eG.CodeVars (paramMap p)) :
    encodeBwdInput eF eG paramMap s =
      Computability.encodeProdList (Computability.encodeProdList eF.encodeParam eG.encodeParam)
        id ((s.1, paramMap s.1), eG.encodeVars (paramMap s.1) s.2) := by rfl

/-- Evaluation of `encodeBwdInput` on `⟨p, c'⟩`. -/
@[simp, grind =]
lemma encodeBwdInput_apply {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (paramMap : F.ParamSpace → G.ParamSpace) (p : F.ParamSpace) (c' : eG.CodeVars (paramMap p)) :
    encodeBwdInput eF eG paramMap ⟨p, c'⟩ =
      Computability.encodeProdList (Computability.encodeProdList eF.encodeParam eG.encodeParam)
        id ((p, paramMap p), eG.encodeVars (paramMap p) c') := by rfl

/-- Total input word length of `encodeBwdInput eF eG paramMap ⟨p, c'⟩` equals the sum of the
encoded lengths of `p`, `paramMap p`, and `c'`. -/
lemma length_encodeBwdInput {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (paramMap : F.ParamSpace → G.ParamSpace) (p : F.ParamSpace) (c' : eG.CodeVars (paramMap p)) :
    (encodeBwdInput eF eG paramMap ⟨p, c'⟩).length =
      (eF.encodeParam p).length + (eG.encodeParam (paramMap p)).length +
        (eG.encodeVars (paramMap p) c').length := by
  simp only [encodeBwdInput_apply, Computability.length_encodeProdList, id_eq]

/-- Word encoding of uniform backward-mapping outputs `⟨p, c⟩` as `eF.encodeVars p c`. -/
def encodeBwdOutput {F : MILPFormulation.{0, v₁}} (eF : FormulationEncoding F)
    (s : Σ p : F.ParamSpace, eF.CodeVars p) : List eF.VarAlph :=
  eF.encodeVars s.1 s.2

/-- Definitional unfolding of `encodeBwdOutput`. -/
lemma encodeBwdOutput_def {F : MILPFormulation.{0, v₁}} (eF : FormulationEncoding F)
    (s : Σ p : F.ParamSpace, eF.CodeVars p) :
    encodeBwdOutput eF s = eF.encodeVars s.1 s.2 := by rfl

/-- Evaluation of `encodeBwdOutput` on `⟨p, c⟩`. -/
@[simp, grind =]
lemma encodeBwdOutput_apply {F : MILPFormulation.{0, v₁}} (eF : FormulationEncoding F)
    (p : F.ParamSpace) (c : eF.CodeVars p) :
    encodeBwdOutput eF ⟨p, c⟩ = eF.encodeVars p c := by rfl

end Papers.arxiv_2608_25220

end

@[expose] public section

namespace Papers.arxiv_2608_25220

universe v₁ v₂

/-- A reformulation construction `Φ(M, M') = (Φ_p, Φ_fwd, Φ_bwd, Φ_obj)` from `F` to `G`,
equipped with a uniform deterministic polynomial-time backward mapping on encoded assignments. -/
structure ReformulationConstruction {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G) where
  /-- Parameter mapping `Φ_p : P → P'`. -/
  paramMap : F.ParamSpace → G.ParamSpace
  /-- Forward mapping `Φ_fwd(·; p) : Vars(p) → Vars'(Φ_p(p))`. -/
  fwd : (p : F.ParamSpace) → F.VarSpace p → G.VarSpace (paramMap p)
  /-- Backward mapping `Φ_bwd(·; p) : Vars'(Φ_p(p)) → Vars(p)`. -/
  bwd : (p : F.ParamSpace) → G.VarSpace (paramMap p) → F.VarSpace p
  /-- Objective mapping `Φ_obj : ℝ → ℝ`. -/
  objMap : ℝ → ℝ
  /-- Action of `Φ_bwd` on encoded discrete/rational variable assignments. -/
  bwdCode : (p : F.ParamSpace) → eG.CodeVars (paramMap p) → eF.CodeVars p
  /-- Compatibility between `bwdCode` and `bwd` under `decodeVars`. -/
  bwdCode_compat : ∀ (p : F.ParamSpace) (c' : eG.CodeVars (paramMap p)),
    eF.decodeVars (bwdCode p c') = bwd p (eG.decodeVars c')
  /-- Uniform deterministic polynomial-time computability of `(p, Φ_p(p), x') ↦ Φ_bwd(x'; p)` in
  total input word length. -/
  bwdCode_polyTime :
    Computability.ComputableInPolyTime
      (encodeBwdInput eF eG paramMap)
      (encodeBwdOutput eF)
      (fun s ↦ ⟨s.1, bwdCode s.1 s.2⟩)

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

open Matrix

universe u₁ v₁ u₂ v₂

private def tm2ComputableInPolyTimeOfEq {α₀ β₀ α₁ β₁ αΓ βΓ : Type}
    {ea₀ : α₀ → List αΓ} {eb₀ : β₀ → List βΓ} {f : α₀ → β₀}
    {ea₁ : α₁ → List αΓ} {eb₁ : β₁ → List βΓ} {g : α₁ → β₁}
    (h : Turing.TM2ComputableInPolyTime ea₁ eb₁ g)
    (ι : α₀ → α₁) (hea : ∀ x, ea₁ (ι x) = ea₀ x) (heb : ∀ x, eb₁ (g (ι x)) = eb₀ (f x)) :
    Turing.TM2ComputableInPolyTime ea₀ eb₀ f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun x := by
    have hout := h.outputsFun (ι x)
    rw [hea x, heb x] at hout
    exact hout

private lemma specialize_polyTime_at {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G}
    {paramMap : F.ParamSpace → G.ParamSpace}
    {recCode : (p : F.ParamSpace) → eG.CodeVars (paramMap p) → eF.CodeVars p}
    (hPoly : Computability.ComputableInPolyTime
      (encodeBwdInput eF eG paramMap) (encodeBwdOutput eF)
      (fun s ↦ ⟨s.1, recCode s.1 s.2⟩))
    (p : F.ParamSpace) :
    Computability.ComputableInPolyTime
      (eG.encodeVars (paramMap p)) (eF.encodeVars p) (recCode p) := by
  let p' := paramMap p
  let c₀ : List (eF.ParamAlph ⊕ eG.ParamAlph) :=
    Computability.encodeProdList eF.encodeParam eG.encodeParam (p, p')
  have hConst : Turing.TM2ComputableInPolyTime (eG.encodeVars p') id (fun _ ↦ c₀) :=
    Turing.constComputableInPolyTime (eG.encodeVars p') id c₀
  have hIdWord := Turing.filterMapListComputableInPolyTime eG.VarAlph eG.VarAlph some
  have hId : Turing.TM2ComputableInPolyTime
      (eG.encodeVars p') (id : List eG.VarAlph → List eG.VarAlph) (eG.encodeVars p') :=
    tm2ComputableInPolyTimeOfEq hIdWord (eG.encodeVars p')
      (fun _ ↦ rfl) (fun _ ↦ List.filterMap_some)
  have hPair := hConst.prodMk hId
  have hLift : Turing.TM2ComputableInPolyTime
      (eG.encodeVars p') (encodeBwdInput eF eG paramMap)
      (fun c' : eG.CodeVars p' ↦ (⟨p, c'⟩ : Σ q : F.ParamSpace, eG.CodeVars (paramMap q))) :=
    tm2ComputableInPolyTimeOfEq hPair id
      (fun _ ↦ rfl)
      (fun c' ↦ by simp [c₀, p', encodeBwdInput_apply, Computability.encodeProdList_apply])
  obtain ⟨hBwd⟩ := Computability.computableInPolyTime_iff.mp hPoly
  have hComp := hLift.comp hBwd
  exact Computability.computableInPolyTime_iff.mpr
    ⟨tm2ComputableInPolyTimeOfEq hComp id (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

namespace ReformulationConstruction

variable {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
variable {eF : FormulationEncoding F} {eG : FormulationEncoding G}

/-- For any fixed instance `p`, the specialized backward assignment map `Φ.bwdCode p` is
computable in polynomial time in the length of `x'`. -/
theorem bwdCode_polyTime_at (Φ : ReformulationConstruction eF eG) (p : F.ParamSpace) :
    Computability.ComputableInPolyTime
      (eG.encodeVars (Φ.paramMap p)) (eF.encodeVars p) (Φ.bwdCode p) :=
  specialize_polyTime_at Φ.bwdCode_polyTime p

/-- Validity of the four constructive reformulation conditions for `Φ` at a specific instance `p`
(with `p' = Φ.paramMap p`). -/
structure HoldsAt (Φ : ReformulationConstruction eF eG) (p : F.ParamSpace) : Prop where
  /-- Forward feasibility at `p`. -/
  fwd_feas : ∀ x : F.VarSpace p, F.feasible p x → G.feasible (Φ.paramMap p) (Φ.fwd p x)
  /-- Backward feasibility at `p`. -/
  bwd_feas : ∀ x' : G.VarSpace (Φ.paramMap p),
    G.feasible (Φ.paramMap p) x' → F.feasible p (Φ.bwd p x')
  /-- Strict monotonicity of `Φ.objMap`. -/
  objMap_mono : StrictMono Φ.objMap
  /-- Forward objective preservation at `p`. -/
  fwd_obj : ∀ x : F.VarSpace p,
    F.feasible p x → G.obj (Φ.paramMap p) (Φ.fwd p x) = Φ.objMap (F.obj p x)
  /-- Backward objective preservation at `p`. -/
  bwd_obj : ∀ x' : G.VarSpace (Φ.paramMap p),
    G.feasible (Φ.paramMap p) x' →
      G.obj (Φ.paramMap p) x' = Φ.objMap (F.obj p (Φ.bwd p x'))

/-- Forgets complexity metadata when `Φ.HoldsAt p` holds for all `p : F.ParamSpace` and
`Φ.objMap` is strictly monotone, producing an algebraic `MILPReformulation F G`. -/
def toMILPReformulation (Φ : ReformulationConstruction eF eG)
    (hmono : StrictMono Φ.objMap) (h : ∀ p : F.ParamSpace, Φ.HoldsAt p) :
    MILPReformulation F G where
  paramMap := Φ.paramMap
  fwd := Φ.fwd
  bwd := Φ.bwd
  fwd_feas := fun p ↦ (h p).fwd_feas
  bwd_feas := fun p ↦ (h p).bwd_feas
  objMap := Φ.objMap
  objMap_mono := hmono
  fwd_obj := fun p ↦ (h p).fwd_obj
  bwd_obj := fun p ↦ (h p).bwd_obj

namespace HoldsAt

/-- Forward optimality preservation at instance `p`. -/
theorem isOptimal_fwd {Φ : ReformulationConstruction eF eG} {p : F.ParamSpace}
    (hΦ : Φ.HoldsAt p) {x : F.VarSpace p} (hx : F.IsOptimal p x) :
    G.IsOptimal (Φ.paramMap p) (Φ.fwd p x) :=
  isOptimal_fwd_aux hΦ.fwd_feas hΦ.bwd_feas hΦ.objMap_mono hΦ.fwd_obj hΦ.bwd_obj hx

/-- Existence of an optimal solution for `F(p)` implies existence for `G(Φ.paramMap p)`. -/
theorem hasOptimal {Φ : ReformulationConstruction eF eG} {p : F.ParamSpace}
    (hΦ : Φ.HoldsAt p) (h : F.HasOptimal p) : G.HasOptimal (Φ.paramMap p) := by
  rw [MILPFormulation.hasOptimal_iff] at h ⊢
  rcases h with ⟨x, hx⟩
  exact ⟨Φ.fwd p x, hΦ.isOptimal_fwd hx⟩

/-- Backward optimality preservation at instance `p`. -/
theorem isOptimal_bwd {Φ : ReformulationConstruction eF eG} {p : F.ParamSpace}
    (hΦ : Φ.HoldsAt p) {x' : G.VarSpace (Φ.paramMap p)}
    (hx' : G.IsOptimal (Φ.paramMap p) x') : F.IsOptimal p (Φ.bwd p x') :=
  isOptimal_bwd_aux hΦ.fwd_feas hΦ.bwd_feas hΦ.objMap_mono hΦ.fwd_obj hΦ.bwd_obj hx'

/-- Objective-level bijection on attained value sets at instance `p`. -/
theorem bijOn_attainedValues {Φ : ReformulationConstruction eF eG} {p : F.ParamSpace}
    (hΦ : Φ.HoldsAt p) :
    Set.BijOn Φ.objMap (F.attainedValues p) (G.attainedValues (Φ.paramMap p)) := by
  have himg := image_attainedValues_eq_aux hΦ.fwd_feas hΦ.bwd_feas hΦ.fwd_obj hΦ.bwd_obj
  refine ⟨fun v hv ↦ ?_, hΦ.objMap_mono.injective.injOn, fun v' hv' ↦ ?_⟩
  · rw [← himg]; exact Set.mem_image_of_mem Φ.objMap hv
  · rw [← himg] at hv'; exact hv'

/-- Cardinality equality `|V(p)| = |V'(Φ_p(p))|` at instance `p`. -/
theorem cardinal_attainedValues_eq {Φ : ReformulationConstruction eF eG} {p : F.ParamSpace}
    (hΦ : Φ.HoldsAt p) :
    Cardinal.mk (F.attainedValues p) = Cardinal.mk (G.attainedValues (Φ.paramMap p)) :=
  Cardinal.mk_congr hΦ.bijOn_attainedValues.equiv

end HoldsAt

end ReformulationConstruction

/-- Formulation-level constructive reformulation: `G` is a constructive reformulation of `F`
(relative to encodings `eF`, `eG`) if there exists a polynomial-time `ReformulationConstruction`
with strictly increasing `objMap` whose conditions hold for every instance `p : F.ParamSpace`. -/
def ConstructiveReformulation {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G) : Prop :=
  ∃ Φ : ReformulationConstruction eF eG, StrictMono Φ.objMap ∧ ∀ p : F.ParamSpace, Φ.HoldsAt p

/-- Definitional unfolding of `ConstructiveReformulation`. -/
lemma constructiveReformulation_def {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G) :
    ConstructiveReformulation eF eG =
      (∃ Φ : ReformulationConstruction eF eG,
        StrictMono Φ.objMap ∧ ∀ p : F.ParamSpace, Φ.HoldsAt p) := by rfl

/-- Equivalence characterization of `ConstructiveReformulation`. -/
@[simp, grind =]
lemma constructiveReformulation_iff {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G} :
    ConstructiveReformulation eF eG ↔
      ∃ Φ : ReformulationConstruction eF eG,
        StrictMono Φ.objMap ∧ ∀ p : F.ParamSpace, Φ.HoldsAt p := Iff.rfl

/-- Every `ConstructiveReformulation eF eG` yields an algebraic `MILPReformulation F G`. -/
theorem ConstructiveReformulation.nonempty_milpReformulation
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G}
    (h : ConstructiveReformulation eF eG) : Nonempty (MILPReformulation F G) :=
  let ⟨Φ, hmono, hall⟩ := h; ⟨Φ.toMILPReformulation hmono hall⟩

/-- Instantiated constructive reformulation: `G(p')` is a constructive reformulation of `F(p)` if
there exists a `ReformulationConstruction eF eG` mapping `p` to `p'` whose feasibility,
strict-monotonicity, and objective-preservation conditions hold at `p`. -/
def InstantiatedConstructiveReformulation
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (p : F.ParamSpace) (p' : G.ParamSpace) : Prop :=
  ∃ Φ : ReformulationConstruction eF eG, Φ.paramMap p = p' ∧ Φ.HoldsAt p

/-- Definitional unfolding of `InstantiatedConstructiveReformulation`. -/
lemma instantiatedConstructiveReformulation_def
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (p : F.ParamSpace) (p' : G.ParamSpace) :
    InstantiatedConstructiveReformulation eF eG p p' =
      (∃ Φ : ReformulationConstruction eF eG, Φ.paramMap p = p' ∧ Φ.HoldsAt p) := by rfl

/-- Equivalence characterization of `InstantiatedConstructiveReformulation`. -/
@[simp, grind =]
lemma instantiatedConstructiveReformulation_iff
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G}
    {p : F.ParamSpace} {p' : G.ParamSpace} :
    InstantiatedConstructiveReformulation eF eG p p' ↔
      ∃ Φ : ReformulationConstruction eF eG, Φ.paramMap p = p' ∧ Φ.HoldsAt p := Iff.rfl

/-- Audet reformulation: `G` is an Audet reformulation of `F` if there exist a parameter mapping
`paramMap : P → P'` and a uniform polynomial-time computable solution-recovery mapping
`(recMap, recCode)` on `(p, paramMap p, x')` such that for every instance `p`, existence of an
optimal solution of `F(p)` implies existence of an optimal solution of `G(paramMap p)`, and every
optimal solution of `G(paramMap p)` maps back to an optimal solution of `F(p)` via `recMap p`. -/
def AudetReformulation {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G) : Prop :=
  ∃ (paramMap : F.ParamSpace → G.ParamSpace)
    (recMap : (p : F.ParamSpace) → G.VarSpace (paramMap p) → F.VarSpace p)
    (recCode : (p : F.ParamSpace) → eG.CodeVars (paramMap p) → eF.CodeVars p),
    Computability.ComputableInPolyTime
      (encodeBwdInput eF eG paramMap) (encodeBwdOutput eF)
      (fun s ↦ ⟨s.1, recCode s.1 s.2⟩) ∧
      ∀ p : F.ParamSpace,
        (F.HasOptimal p → G.HasOptimal (paramMap p)) ∧
          (∀ x' : G.VarSpace (paramMap p),
            G.IsOptimal (paramMap p) x' → F.IsOptimal p (recMap p x')) ∧
          (∀ c' : eG.CodeVars (paramMap p),
            eF.decodeVars (recCode p c') = recMap p (eG.decodeVars c'))

/-- Definitional unfolding of `AudetReformulation`. -/
lemma audetReformulation_def {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G) :
    AudetReformulation eF eG =
      (∃ (paramMap : F.ParamSpace → G.ParamSpace)
        (recMap : (p : F.ParamSpace) → G.VarSpace (paramMap p) → F.VarSpace p)
        (recCode : (p : F.ParamSpace) → eG.CodeVars (paramMap p) → eF.CodeVars p),
        Computability.ComputableInPolyTime
          (encodeBwdInput eF eG paramMap) (encodeBwdOutput eF)
          (fun s ↦ ⟨s.1, recCode s.1 s.2⟩) ∧
          ∀ p : F.ParamSpace,
            (F.HasOptimal p → G.HasOptimal (paramMap p)) ∧
              (∀ x' : G.VarSpace (paramMap p),
                G.IsOptimal (paramMap p) x' → F.IsOptimal p (recMap p x')) ∧
              (∀ c' : eG.CodeVars (paramMap p),
                eF.decodeVars (recCode p c') = recMap p (eG.decodeVars c'))) := by rfl

/-- Equivalence characterization of `AudetReformulation`. -/
@[simp, grind =]
lemma audetReformulation_iff {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G} :
    AudetReformulation eF eG ↔
      ∃ (paramMap : F.ParamSpace → G.ParamSpace)
        (recMap : (p : F.ParamSpace) → G.VarSpace (paramMap p) → F.VarSpace p)
        (recCode : (p : F.ParamSpace) → eG.CodeVars (paramMap p) → eF.CodeVars p),
        Computability.ComputableInPolyTime
          (encodeBwdInput eF eG paramMap) (encodeBwdOutput eF)
          (fun s ↦ ⟨s.1, recCode s.1 s.2⟩) ∧
          ∀ p : F.ParamSpace,
            (F.HasOptimal p → G.HasOptimal (paramMap p)) ∧
              (∀ x' : G.VarSpace (paramMap p),
                G.IsOptimal (paramMap p) x' → F.IsOptimal p (recMap p x')) ∧
              (∀ c' : eG.CodeVars (paramMap p),
                eF.decodeVars (recCode p c') = recMap p (eG.decodeVars c')) := by rfl

/-- Under `AudetReformulation eF eG`, for every fixed instance `p`, the specialized recovery map
`recCode p` is also computable in polynomial time in the encoded length of `x'` alone. -/
theorem AudetReformulation.exists_polyTime_recovery_at
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G}
    (h : AudetReformulation eF eG) :
    ∃ paramMap : F.ParamSpace → G.ParamSpace, ∀ p : F.ParamSpace,
      (F.HasOptimal p → G.HasOptimal (paramMap p)) ∧
        ∃ (recMap : G.VarSpace (paramMap p) → F.VarSpace p)
          (recCode : eG.CodeVars (paramMap p) → eF.CodeVars p),
          (∀ x' : G.VarSpace (paramMap p),
            G.IsOptimal (paramMap p) x' → F.IsOptimal p (recMap x')) ∧
            (∀ c' : eG.CodeVars (paramMap p),
              eF.decodeVars (recCode c') = recMap (eG.decodeVars c')) ∧
            Computability.ComputableInPolyTime
              (eG.encodeVars (paramMap p)) (eF.encodeVars p) recCode := by
  rcases h with ⟨paramMap, recMap, recCode, hPoly, hall⟩
  exact ⟨paramMap, fun p ↦ ⟨(hall p).1, recMap p, recCode p, (hall p).2.1, (hall p).2.2,
    specialize_polyTime_at hPoly p⟩⟩

/-- Quasi-Karp equivalence: an instantiated formulation `G(p')` is Quasi-Karp equivalent to `F(p)`
if there exists a polynomial-time algorithm `alg` on `P × P'` outputting a program word over a
finite alphabet `ProgAlph`, together with a polynomial-time solution mapping `(f, fCode)` sending
every optimal solution of `G(p')` to an optimal solution of `F(p)`, such that executing a
deterministic multi-stack Turing machine `M` on `(alg (p, p'), c')` halts within a polynomial step
bound `T` with output `eF.encodeVars p (fCode c')`. -/
def QuasiKarpEquivalence {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (p : F.ParamSpace) (p' : G.ParamSpace) : Prop :=
  ∃ (ProgAlph : Type) (_ : Fintype ProgAlph) (alg : F.ParamSpace × G.ParamSpace → List ProgAlph)
    (M : Turing.TM2ComputableAux (ProgAlph ⊕ eG.VarAlph) eF.VarAlph) (T : Polynomial ℕ)
    (f : G.VarSpace p' → F.VarSpace p) (fCode : eG.CodeVars p' → eF.CodeVars p),
    (∀ x' : G.VarSpace p', G.IsOptimal p' x' → F.IsOptimal p (f x')) ∧
      (∀ c' : eG.CodeVars p', eF.decodeVars (fCode c') = f (eG.decodeVars c')) ∧
      Computability.ComputableInPolyTime (eG.encodeVars p') (eF.encodeVars p) fCode ∧
      Computability.ComputableInPolyTime
        (Computability.encodeProdList eF.encodeParam eG.encodeParam) id alg ∧
      ∀ c' : eG.CodeVars p',
        let inp := Computability.encodeProdList id (eG.encodeVars p') (alg (p, p'), c')
        Nonempty (Turing.TM2OutputsInTime M.tm (List.map M.inputAlphabet.symm inp)
          (some (List.map M.outputAlphabet.symm (eF.encodeVars p (fCode c')))) (T.eval inp.length))

/-- Definitional unfolding of `QuasiKarpEquivalence`. -/
lemma quasiKarpEquivalence_def {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (p : F.ParamSpace) (p' : G.ParamSpace) :
    QuasiKarpEquivalence eF eG p p' =
      (∃ (ProgAlph : Type) (_ : Fintype ProgAlph)
        (alg : F.ParamSpace × G.ParamSpace → List ProgAlph)
        (M : Turing.TM2ComputableAux (ProgAlph ⊕ eG.VarAlph) eF.VarAlph) (T : Polynomial ℕ)
        (f : G.VarSpace p' → F.VarSpace p) (fCode : eG.CodeVars p' → eF.CodeVars p),
        (∀ x' : G.VarSpace p', G.IsOptimal p' x' → F.IsOptimal p (f x')) ∧
          (∀ c' : eG.CodeVars p', eF.decodeVars (fCode c') = f (eG.decodeVars c')) ∧
          Computability.ComputableInPolyTime (eG.encodeVars p') (eF.encodeVars p) fCode ∧
          Computability.ComputableInPolyTime
            (Computability.encodeProdList eF.encodeParam eG.encodeParam) id alg ∧
          ∀ c' : eG.CodeVars p',
            let inp := Computability.encodeProdList id (eG.encodeVars p') (alg (p, p'), c')
            Nonempty (Turing.TM2OutputsInTime M.tm (List.map M.inputAlphabet.symm inp)
              (some (List.map M.outputAlphabet.symm (eF.encodeVars p (fCode c'))))
              (T.eval inp.length))) := by rfl

/-- If `G` is a constructive reformulation of `F`, then `G` is an Audet reformulation of `F`. -/
theorem ConstructiveReformulation.audetReformulation
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G}
    (h : ConstructiveReformulation eF eG) : AudetReformulation eF eG := by
  rcases h with ⟨Φ, _, hall⟩
  exact ⟨Φ.paramMap, Φ.bwd, Φ.bwdCode, Φ.bwdCode_polyTime,
    fun p ↦ ⟨(hall p).hasOptimal, fun _ hx' ↦ (hall p).isOptimal_bwd hx', Φ.bwdCode_compat p⟩⟩

/-- For any instance `p` and `p' = Φ_p(p)`, if `G(p')` is an instantiated constructive
reformulation of `F(p)`, then `G(p')` is Quasi-Karp equivalent to `F(p)`. -/
theorem InstantiatedConstructiveReformulation.quasiKarpEquivalence
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    {eF : FormulationEncoding F} {eG : FormulationEncoding G} {p : F.ParamSpace} {p' : G.ParamSpace}
    (h : InstantiatedConstructiveReformulation eF eG p p') : QuasiKarpEquivalence eF eG p p' := by
  rcases h with ⟨Φ, rfl, hΦ⟩
  obtain ⟨hBwd⟩ := Computability.computableInPolyTime_iff.mp Φ.bwdCode_polyTime
  have hIdWord := Turing.filterMapListComputableInPolyTime
    (eF.ParamAlph ⊕ eG.ParamAlph) (eF.ParamAlph ⊕ eG.ParamAlph) some
  have hAlg : Computability.ComputableInPolyTime
      (Computability.encodeProdList eF.encodeParam eG.encodeParam) id
      (Computability.encodeProdList eF.encodeParam eG.encodeParam) :=
    Computability.computableInPolyTime_iff.mpr
      ⟨tm2ComputableInPolyTimeOfEq hIdWord
        (Computability.encodeProdList eF.encodeParam eG.encodeParam)
        (fun _ ↦ rfl) (fun _ ↦ List.filterMap_some)⟩
  refine ⟨eF.ParamAlph ⊕ eG.ParamAlph, inferInstance,
    Computability.encodeProdList eF.encodeParam eG.encodeParam, hBwd.toTM2ComputableAux,
    hBwd.time, Φ.bwd p, Φ.bwdCode p, fun _ hx' ↦ hΦ.isOptimal_bwd hx',
    Φ.bwdCode_compat p, Φ.bwdCode_polyTime_at p, hAlg, fun c' ↦ ?_⟩
  have hout := hBwd.outputsFun ⟨p, c'⟩
  have hinp : encodeBwdInput eF eG Φ.paramMap ⟨p, c'⟩ =
      Computability.encodeProdList id (eG.encodeVars (Φ.paramMap p))
        (Computability.encodeProdList eF.encodeParam eG.encodeParam (p, Φ.paramMap p), c') := by
    simp [encodeBwdInput_apply, Computability.encodeProdList_apply]
  rw [hinp, encodeBwdOutput_apply] at hout
  exact ⟨hout⟩

/-- Constructive reformulation implies Audet reformulation at the formulation level, and
instantiated constructive reformulation implies Quasi-Karp equivalence at any instance `(p, p')`. -/
theorem constructive_implies_audet_and_quasiKarp
    {F : MILPFormulation.{0, v₁}} {G : MILPFormulation.{0, v₂}}
    (eF : FormulationEncoding F) (eG : FormulationEncoding G) :
    (ConstructiveReformulation eF eG → AudetReformulation eF eG) ∧
      ∀ (p : F.ParamSpace) (p' : G.ParamSpace),
        InstantiatedConstructiveReformulation eF eG p p' → QuasiKarpEquivalence eF eG p p' :=
  ⟨fun h ↦ h.audetReformulation, fun _ _ h ↦ h.quasiKarpEquivalence⟩

/-! ### Valid cutting planes induce constructive reformulations -/

/-- Reuses a `FormulationEncoding` of `F` as a `FormulationEncoding` of `F.addCut cut`. -/
@[expose]
def FormulationEncoding.forAddCut {F : MILPFormulation.{0, v₁}} (eF : FormulationEncoding F)
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) : FormulationEncoding (F.addCut cut) where
  ParamAlph := eF.ParamAlph
  encodeParam := eF.encodeParam
  CodeVars := eF.CodeVars
  VarAlph := eF.VarAlph
  encodeVars := eF.encodeVars
  encodeVars_injective := eF.encodeVars_injective
  decodeVars := eF.decodeVars
  decodeVars_injective := eF.decodeVars_injective

/-- Adding a valid cutting plane `cut` to `F` yields an algebraic
`MILPReformulation F (F.addCut cut)`. -/
def MILPFormulation.AdmitsCut.toMILPReformulation
    {F : MILPFormulation.{u₁, v₁}} {cut : (p : F.ParamSpace) → F.VarSpace p → Prop}
    (hcut : F.AdmitsCut cut) : MILPReformulation F (F.addCut cut) where
  paramMap := id
  fwd := fun _ x ↦ x
  bwd := fun _ x' ↦ x'
  fwd_feas := fun p x hx ↦ (MILPFormulation.addCut_feasible F cut p x).mpr
    ⟨hx, (MILPFormulation.admitsCut_iff.mp hcut) p x hx⟩
  bwd_feas := fun p x' hx' ↦ ((MILPFormulation.addCut_feasible F cut p x').mp hx').1
  objMap := id
  objMap_mono := strictMono_id
  fwd_obj := fun p x _ ↦ MILPFormulation.addCut_obj F cut p x
  bwd_obj := fun p x' _ ↦ MILPFormulation.addCut_obj F cut p x'

/-- Adding a valid cutting plane `cut` to `F` yields a polynomial-time
`ConstructiveReformulation`. -/
theorem MILPFormulation.AdmitsCut.constructiveReformulation
    {F : MILPFormulation.{0, v₁}} (eF : FormulationEncoding F)
    {cut : (p : F.ParamSpace) → F.VarSpace p → Prop} (hcut : F.AdmitsCut cut) :
    ConstructiveReformulation eF (eF.forAddCut cut) := by
  let keepVar : (eF.ParamAlph ⊕ eF.ParamAlph) ⊕ eF.VarAlph → Option eF.VarAlph
    | Sum.inl _ => none
    | Sum.inr a => some a
  have hFilter := Turing.filterMapListComputableInPolyTime
    ((eF.ParamAlph ⊕ eF.ParamAlph) ⊕ eF.VarAlph) eF.VarAlph keepVar
  have hPoly : Computability.ComputableInPolyTime (encodeBwdInput eF (eF.forAddCut cut) id)
      (encodeBwdOutput eF) (fun s : Σ p : F.ParamSpace, eF.CodeVars p ↦ ⟨s.1, s.2⟩) := by
    refine Computability.computableInPolyTime_iff.mpr
      ⟨tm2ComputableInPolyTimeOfEq hFilter
        (encodeBwdInput eF (eF.forAddCut cut) id) (fun _ ↦ rfl) (fun s ↦ ?_)⟩
    rcases s with ⟨p, c⟩
    have h1 : List.filterMap keepVar (encodeBwdInput eF (eF.forAddCut cut) id ⟨p, c⟩) =
        List.filterMap keepVar (Computability.encodeProdList
          (Computability.encodeProdList eF.encodeParam eF.encodeParam) id
          ((p, p), eF.encodeVars p c)) :=
      congrArg (List.filterMap keepVar) (encodeBwdInput_apply eF (eF.forAddCut cut) id p c)
    refine (h1.trans ?_).trans (encodeBwdOutput_apply eF p c).symm
    simp [Computability.encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def, keepVar]
  refine ⟨{
    paramMap := id, fwd := fun _ x ↦ x, bwd := fun _ x' ↦ x', objMap := id
    bwdCode := fun _ c' ↦ c', bwdCode_compat := fun _ _ ↦ rfl, bwdCode_polyTime := hPoly
  }, strictMono_id, fun p ↦ {
    fwd_feas := fun x hx ↦ (MILPFormulation.addCut_feasible F cut p x).mpr
      ⟨hx, (MILPFormulation.admitsCut_iff.mp hcut) p x hx⟩
    bwd_feas := fun x' hx' ↦ ((MILPFormulation.addCut_feasible F cut p x').mp hx').1
    objMap_mono := strictMono_id
    fwd_obj := fun x _ ↦ MILPFormulation.addCut_obj F cut p x
    bwd_obj := fun x' _ ↦ MILPFormulation.addCut_obj F cut p x'
  }⟩

/-! ### Non-bijective lifting and rescaling witness -/

/-- Base 1-variable binary integer program `min 2 x₀` subject to `x₀ ∈ [0, 1] ∩ ℤ` (`numVars = 1`,
`numInt = 1`, `numConstraints = 2`). -/
abbrev baseBinaryLinearMILP : LinearMILP.{0} where
  ParamSpace := Unit
  numVars := fun _ ↦ 1
  numInt := fun _ ↦ 1
  numInt_le := fun _ ↦ le_rfl
  numConstraints := fun _ ↦ 2
  constraintMatrix := fun _ ↦ Matrix.of fun i _ ↦ if i.val = 0 then -1 else 1
  constraintRhs := fun _ i ↦ if i.val = 0 then 0 else 1
  objCoeff := fun _ _ ↦ 2

/-- Lifted and rescaled 2-variable MILP `min 4 x₀ + 0 x₁` subject to `x₀ ∈ [0, 1] ∩ ℤ` and
continuous auxiliary slack `x₁ ∈ [0, 1]` (`numVars = 2`, `numInt = 1`, `numConstraints = 4`). -/
abbrev liftedSlackLinearMILP : LinearMILP.{0} where
  ParamSpace := Unit
  numVars := fun _ ↦ 2
  numInt := fun _ ↦ 1
  numInt_le := fun _ ↦ by decide
  numConstraints := fun _ ↦ 4
  constraintMatrix := fun _ ↦ Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => -1 | 1, 0 => 1 | 2, 1 => -1 | 3, 1 => 1 | _, _ => 0
  constraintRhs := fun _ i ↦ match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 1
  objCoeff := fun _ j ↦ if j.val = 0 then 4 else 0

/-- Feasible points of `baseBinaryLinearMILP` are `0` or `1`, whereas `liftedSlackLinearMILP` has
an uncountable feasible region `{0, 1} × [0, 1]` yet is an algebraic `MILPReformulation` of
`baseBinaryLinearMILP` with rescaled objective `objMap v = 2 * v`. -/
theorem liftedSlack_milpReformulation_and_card_ne :
    Nonempty (MILPReformulation
      baseBinaryLinearMILP.toMILPFormulation liftedSlackLinearMILP.toMILPFormulation) ∧
      Cardinal.mk (baseBinaryLinearMILP.feasibleSet ()) ≠
        Cardinal.mk (liftedSlackLinearMILP.feasibleSet ()) := by
  constructor
  · refine ⟨{
      paramMap := fun _ ↦ ()
      fwd := fun _ (x : Fin 1 → ℝ) (j : Fin 2) ↦ if j.val = 0 then x 0 else 0
      bwd := fun _ (y : Fin 2 → ℝ) (_ : Fin 1) ↦ y 0
      fwd_feas := fun p (x : Fin 1 → ℝ) hx ↦ by
        rcases LinearMILP.mem_feasibleSet_iff.mp hx with ⟨hline, hint⟩
        refine LinearMILP.mem_feasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
        · have h0 := hline 0; have h1 := hline 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
            Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at h0 h1
          fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> linarith
        · have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0
          simpa using hint 0 Nat.zero_lt_one
      bwd_feas := fun p (y : Fin 2 → ℝ) hy ↦ by
        rcases LinearMILP.mem_feasibleSet_iff.mp hy with ⟨hline, hint⟩
        refine LinearMILP.mem_feasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j _ ↦ ?_⟩
        · have h0 := hline 0; have h1 := hline 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Fin.val_zero, Fin.val_one] at h0 h1
          fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> linarith
        · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
          simpa using hint 0 Nat.zero_lt_one
      objMap := fun v ↦ 2 * v
      objMap_mono := fun _ _ hab ↦ by linarith
      fwd_obj := fun p (x : Fin 1 → ℝ) _ ↦ by
        refine (LinearMILP.toMILPFormulation_obj liftedSlackLinearMILP () _).trans
          (Eq.trans ?_
            (congrArg (2 * ·) (LinearMILP.toMILPFormulation_obj baseBinaryLinearMILP p x).symm))
        simp only [dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
          ↓reduceIte, Fin.val_one, one_ne_zero, mul_zero, add_zero]; ring
      bwd_obj := fun p (y : Fin 2 → ℝ) _ ↦ by
        refine (LinearMILP.toMILPFormulation_obj liftedSlackLinearMILP () y).trans
          (Eq.trans ?_
            (congrArg (2 * ·) (LinearMILP.toMILPFormulation_obj baseBinaryLinearMILP p _).symm))
        simp only [dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
          ↓reduceIte, Fin.val_one, one_ne_zero, zero_mul, add_zero]; ring
    }⟩
  · have hBaseSub : baseBinaryLinearMILP.feasibleSet () ⊆
        {fun _ : Fin 1 ↦ (0 : ℝ), fun _ : Fin 1 ↦ (1 : ℝ)} := by
      intro x hx
      rw [LinearMILP.mem_feasibleSet_iff] at hx
      rcases hx with ⟨hline, hint⟩
      have h0 := hline 0; have h1 := hline 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at h0 h1
      obtain ⟨z, hz⟩ := hint 0 (by decide)
      have hz0 : 0 ≤ z := by exact_mod_cast (by linarith : (0 : ℝ) ≤ z)
      have hz1 : z ≤ 1 := by exact_mod_cast (by linarith : (z : ℝ) ≤ 1)
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
      · left; ext i; fin_cases i; simpa using hz.symm
      · right; ext i; fin_cases i; simpa using hz.symm
    have hBaseFin : (baseBinaryLinearMILP.feasibleSet ()).Finite :=
      (Set.finite_singleton _ |>.insert _).subset hBaseSub
    have hInj : Function.Injective
        (fun t : Set.Icc (0 : ℝ) 1 ↦
          (⟨fun j : Fin 2 ↦ if j.val = 0 then 0 else t.1, by
            rw [LinearMILP.mem_feasibleSet_iff]
            refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
            · have ht0 : (0 : ℝ) ≤ t.1 := t.2.1; have ht1 : t.1 ≤ 1 := t.2.2
              fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> linarith
            · have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0
              exact ⟨0, by simp⟩⟩ : liftedSlackLinearMILP.feasibleSet ())) := by
      intro t₁ t₂ h
      have h1 := congrFun (congrArg Subtype.val h) 1
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at h1
      exact Subtype.ext h1
    intro hEq
    have hInf : Infinite (Set.Icc (0 : ℝ) 1) :=
      (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
    have hLiftInf : Infinite (liftedSlackLinearMILP.feasibleSet ()) :=
      @Infinite.of_injective _ _ hInf _ hInj
    have hBaseFinType : Finite (baseBinaryLinearMILP.feasibleSet ()) := hBaseFin.to_subtype
    obtain ⟨e⟩ := Cardinal.eq.mp hEq
    exact @not_finite _ hLiftInf (@Finite.of_equiv _ _ hBaseFinType e)

end Papers.arxiv_2608_25220
