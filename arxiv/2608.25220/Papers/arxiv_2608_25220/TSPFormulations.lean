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

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2608_25220.Reformulations

/-!
# Traveling Salesman Problem Formulations and Constructive Reformulations

This module formalizes the Dantzig-Fulkerson-Johnson (DFJ) and Miller-Tucker-Zemlin (MTZ)
mixed-integer linear programming formulations of the traveling salesman problem (TSP), proves
equivalence with the integer-arc MTZ representation under standard Lean axioms, and establishes
that MTZ is an algebraic, polynomial-time constructive, Audet, and Quasi-Karp reformulation of DFJ.

## Main declarations

- `Papers.«arxiv-2608.25220».TSPInstance`, `Papers.«arxiv-2608.25220».TSPInstance.depot_lt`,
  `Papers.«arxiv-2608.25220».MTZVars`: TSP instance data and MTZ decision-variable carrier.
- `Papers.«arxiv-2608.25220».dfjFormulation`, `Papers.«arxiv-2608.25220».mtzFormulation`,
  `Papers.«arxiv-2608.25220».dfjEncoding`, `Papers.«arxiv-2608.25220».mtzEncoding`,
  `Papers.«arxiv-2608.25220».dfjBinaryEncoding`, `Papers.«arxiv-2608.25220».mtzBinaryEncoding`:
  DFJ and MTZ formulations and their parameterized and concrete binary finite-alphabet encodings.
- `Papers.«arxiv-2608.25220».MTZListingFeasible`,
  `Papers.«arxiv-2608.25220».mtzFeasible_iff_listing`: equivalence with the integer-arc MTZ
  formulation.
- `Papers.«arxiv-2608.25220».mtzMILPReformulationDFJ`,
  `Papers.«arxiv-2608.25220».mtzReformulationConstructionDFJ`,
  `Papers.«arxiv-2608.25220».mtz_constructiveReformulation_dfj`,
  `Papers.«arxiv-2608.25220».mtz_audetReformulation_dfj`,
  `Papers.«arxiv-2608.25220».mtz_quasiKarpEquivalence_dfj`,
  `Papers.«arxiv-2608.25220».dfjFeasible_mem_range_decodeVars`,
  `Papers.«arxiv-2608.25220».mtzMILPReformulationDFJ_fwd_mem_range_decodeVars`: algebraic,
  constructive, Audet, and Quasi-Karp reformulation theorems from DFJ to MTZ and rational-code
  coverage witnesses.

## Source correspondence

- `sections/3_formulations.tex`, `formulations/tsp.tex` (`\label{eq:dfj}`, `\label{eq:mtz}`):
  `TSPInstance`, `MTZVars`, `dfjFormulation`, `mtzFormulation`.
- `sections/4_reformulations.tex` (TSP Audet example, `\label{prop:constructive-audet}`):
  `dfjEncoding`, `mtzEncoding`, `dfjBinaryEncoding`, `mtzBinaryEncoding`,
  `mtzMILPReformulationDFJ`, `mtzReformulationConstructionDFJ`,
  `mtz_constructiveReformulation_dfj`, `mtz_audetReformulation_dfj`,
  `mtz_quasiKarpEquivalence_dfj`.
- `appendix/2_lean_formalization.tex` (`\label{lst:tsp-lean-formalization}`):
  `MTZListingFeasible`, `mtzFeasible_cast_iff_listing`, `mtzFeasible_iff_listing`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25220

/-- Problem instance of the traveling salesman problem on `n ≥ 2` cities with directed arc
weights `w : Fin n → Fin n → ℝ`. -/
structure TSPInstance where
  /-- Number of cities `n = |V|`. -/
  n : ℕ
  /-- At least two cities are present (`2 ≤ n`). -/
  hn : 2 ≤ n
  /-- Directed arc weight matrix `wᵢⱼ`. -/
  w : Fin n → Fin n → ℝ

/-- Decision variables `(x, u)` of the Miller-Tucker-Zemlin TSP formulation, pairing arc
indicators `x : Fin p.n → Fin p.n → ℝ` with node position variables `u : Fin p.n → ℝ`. -/
@[ext]
structure MTZVars (p : TSPInstance) where
  /-- Directed arc selection variables `xᵢⱼ`. -/
  x : Fin p.n → Fin p.n → ℝ
  /-- Auxiliary tour-position variables `uᵢ`. -/
  u : Fin p.n → ℝ

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

open Matrix

/-- Every TSP instance has a positive number of cities (`0 < p.n`), so city `0` is
well-defined. -/
lemma TSPInstance.depot_lt (p : TSPInstance) : 0 < p.n := by
  have := p.hn; omega

private lemma sum_erase_eq_sum_univ {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (hi : f i = 0) :
    ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin n, f j := by
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  linarith

/-! ### Dantzig-Fulkerson-Johnson and Miller-Tucker-Zemlin formulations -/

/-- Dantzig-Fulkerson-Johnson (DFJ) MILP formulation of the traveling salesman problem with
exponential subtour-elimination constraints on proper subsets `S` of size `2 ≤ |S| ≤ n - 1`. -/
@[expose]
def dfjFormulation : MILPFormulation.{0, 0} where
  ParamSpace := TSPInstance
  VarSpace := fun p ↦ Fin p.n → Fin p.n → ℝ
  feasible := fun p x ↦
    (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, x i j = 1) ∧
      (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, x i j = 1) ∧
      (∀ S : Finset (Fin p.n), 2 ≤ S.card → S.card ≤ p.n - 1 →
        ∑ i ∈ S, ∑ j ∈ S, x i j ≤ (S.card : ℝ) - 1) ∧
      (∀ i j : Fin p.n, i ≠ j → (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i : Fin p.n, x i i = 0)
  obj := fun p x ↦ ∑ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, p.w i j * x i j

/-- Parameter space of `dfjFormulation`. -/
@[simp]
lemma dfjFormulation_paramSpace : dfjFormulation.ParamSpace = TSPInstance := rfl

/-- Variable space of `dfjFormulation` at instance `p`. -/
@[simp]
lemma dfjFormulation_varSpace (p : TSPInstance) :
    dfjFormulation.VarSpace p = (Fin p.n → Fin p.n → ℝ) := rfl

/-- Feasibility predicate of `dfjFormulation`. -/
@[simp]
lemma dfjFormulation_feasible (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ) :
    dfjFormulation.feasible p x ↔
      (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, x i j = 1) ∧
        (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, x i j = 1) ∧
        (∀ S : Finset (Fin p.n), 2 ≤ S.card → S.card ≤ p.n - 1 →
          ∑ i ∈ S, ∑ j ∈ S, x i j ≤ (S.card : ℝ) - 1) ∧
        (∀ i j : Fin p.n, i ≠ j → (x i j = 0 ∨ x i j = 1)) ∧
        (∀ i : Fin p.n, x i i = 0) := Iff.rfl

/-- Objective function of `dfjFormulation`. -/
@[simp]
lemma dfjFormulation_obj (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ) :
    dfjFormulation.obj p x = ∑ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, p.w i j * x i j := rfl

/-- When diagonal entries vanish, `dfjFormulation.obj p x` equals the full double sum over all
city pairs `(i, j)`. -/
lemma dfjFormulation_obj_eq_univ_sum (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ)
    (hdiag : ∀ i : Fin p.n, x i i = 0) :
    dfjFormulation.obj p x = ∑ i : Fin p.n, ∑ j : Fin p.n, p.w i j * x i j := by
  rw [dfjFormulation_obj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_erase_eq_sum_univ (fun j ↦ p.w i j * x i j) i (by simp [hdiag i])

/-- Miller-Tucker-Zemlin (MTZ) MILP formulation of the traveling salesman problem with polynomial
auxiliary node-ordering constraints and depot node `⟨0, p.depot_lt⟩` fixed at position `1`. -/
@[expose]
def mtzFormulation : MILPFormulation.{0, 0} where
  ParamSpace := TSPInstance
  VarSpace := MTZVars
  feasible := fun p v ↦
    (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, v.x i j = 1) ∧
      (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, v.x i j = 1) ∧
      (∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
        v.u i - v.u j + (p.n : ℝ) * v.x i j ≤ (p.n : ℝ) - 1) ∧
      v.u ⟨0, p.depot_lt⟩ = 1 ∧
      (∀ i : Fin p.n, i.val ≠ 0 → 2 ≤ v.u i ∧ v.u i ≤ (p.n : ℝ)) ∧
      (∀ i j : Fin p.n, i ≠ j → (v.x i j = 0 ∨ v.x i j = 1)) ∧
      (∀ i : Fin p.n, v.x i i = 0)
  obj := fun p v ↦ ∑ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, p.w i j * v.x i j

/-- Parameter space of `mtzFormulation`. -/
@[simp]
lemma mtzFormulation_paramSpace : mtzFormulation.ParamSpace = TSPInstance := rfl

/-- Variable space of `mtzFormulation` at instance `p`. -/
@[simp]
lemma mtzFormulation_varSpace (p : TSPInstance) : mtzFormulation.VarSpace p = MTZVars p := rfl

/-- Feasibility predicate of `mtzFormulation`. -/
@[simp]
lemma mtzFormulation_feasible (p : TSPInstance) (v : MTZVars p) :
    mtzFormulation.feasible p v ↔
      (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, v.x i j = 1) ∧
        (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, v.x i j = 1) ∧
        (∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
          v.u i - v.u j + (p.n : ℝ) * v.x i j ≤ (p.n : ℝ) - 1) ∧
        v.u ⟨0, p.depot_lt⟩ = 1 ∧
        (∀ i : Fin p.n, i.val ≠ 0 → 2 ≤ v.u i ∧ v.u i ≤ (p.n : ℝ)) ∧
        (∀ i j : Fin p.n, i ≠ j → (v.x i j = 0 ∨ v.x i j = 1)) ∧
        (∀ i : Fin p.n, v.x i i = 0) := Iff.rfl

/-- Objective function of `mtzFormulation`. -/
@[simp]
lemma mtzFormulation_obj (p : TSPInstance) (v : MTZVars p) :
    mtzFormulation.obj p v = ∑ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, p.w i j * v.x i j := rfl

/-- When diagonal entries vanish, `mtzFormulation.obj p v` equals the full double sum over all
city pairs `(i, j)`. -/
lemma mtzFormulation_obj_eq_univ_sum (p : TSPInstance) (v : MTZVars p)
    (hdiag : ∀ i : Fin p.n, v.x i i = 0) :
    mtzFormulation.obj p v = ∑ i : Fin p.n, ∑ j : Fin p.n, p.w i j * v.x i j := by
  rw [mtzFormulation_obj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_erase_eq_sum_univ (fun j ↦ p.w i j * v.x i j) i (by simp [hdiag i])

/-- Integer-arc MTZ feasibility predicate over `x : Fin p.n → Fin p.n → ℤ` and
`u : Fin p.n → ℝ` with full-index degree sums and explicit self-loop exclusion `x i i = 0`. -/
structure MTZListingFeasible (p : TSPInstance) (x : Fin p.n → Fin p.n → ℤ)
    (u : Fin p.n → ℝ) : Prop where
  /-- Every city has unit total outgoing integer arc weight. -/
  hout : ∀ i : Fin p.n, ∑ j : Fin p.n, x i j = 1
  /-- Every city has unit total incoming integer arc weight. -/
  hin : ∀ j : Fin p.n, ∑ i : Fin p.n, x i j = 1
  /-- MTZ subtour-elimination inequalities on non-depot cities. -/
  hmtz : ∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
    u i - u j + (p.n : ℝ) * (x i j : ℝ) ≤ (p.n : ℝ) - 1
  /-- Depot position fixed to `1`. -/
  hu_depot : u ⟨0, p.depot_lt⟩ = 1
  /-- Binary values on all integer arc entries. -/
  hx_bin : ∀ i j : Fin p.n, x i j = 0 ∨ x i j = 1
  /-- Lower bound `2 ≤ u i` on non-depot cities. -/
  hu_lo : ∀ i : Fin p.n, i.val ≠ 0 → 2 ≤ u i
  /-- Upper bound `u i ≤ n` on all cities. -/
  hu_hi : ∀ i : Fin p.n, u i ≤ (p.n : ℝ)
  /-- Absence of self-loops. -/
  hx_no_self : ∀ i : Fin p.n, x i i = 0

/-- Casting an integer arc matrix `x : Fin p.n → Fin p.n → ℤ` to `ℝ` is feasible for
`mtzFormulation` if and only if `(x, u)` satisfies `MTZListingFeasible`. -/
theorem mtzFeasible_cast_iff_listing (p : TSPInstance) (x : Fin p.n → Fin p.n → ℤ)
    (u : Fin p.n → ℝ) :
    mtzFormulation.feasible p ⟨fun i j ↦ (x i j : ℝ), u⟩ ↔ MTZListingFeasible p x u := by
  constructor
  · rintro ⟨hout, hin, hmtz, hdep, hbounds, hbin, hdiag⟩
    dsimp only at hout hin hmtz hdep hbounds hbin hdiag
    have hdiagZ : ∀ i, x i i = 0 := fun i ↦ by exact_mod_cast hdiag i
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, hmtz, hdep, fun i j ↦ ?_,
      fun i hi ↦ (hbounds i hi).1, fun i ↦ ?_, hdiagZ⟩
    · have hsum : ∑ j : Fin p.n, (x i j : ℝ) = 1 := by
        rw [← sum_erase_eq_sum_univ _ i (hdiag i)]; exact hout i
      exact_mod_cast hsum
    · have hsum : ∑ i : Fin p.n, (x i j : ℝ) = 1 := by
        rw [← sum_erase_eq_sum_univ (fun i ↦ (x i j : ℝ)) j (hdiag j)]; exact hin j
      exact_mod_cast hsum
    · by_cases hij : i = j
      · subst hij; exact Or.inl (hdiagZ i)
      · rcases hbin i j hij with h0 | h1
        · exact Or.inl (by exact_mod_cast h0)
        · exact Or.inr (by exact_mod_cast h1)
    · by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, p.depot_lt⟩ := Fin.ext hi
        rw [hi0, hdep]
        have hn2 : (2 : ℝ) ≤ (p.n : ℝ) := by exact_mod_cast p.hn
        linarith
      · exact (hbounds i hi).2
  · intro hL
    have hdiagR : ∀ i, ((x i i : ℤ) : ℝ) = 0 := fun i ↦ by exact_mod_cast hL.hx_no_self i
    rw [mtzFormulation_feasible]
    dsimp only
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, hL.hmtz, hL.hu_depot,
      fun i hi ↦ ⟨hL.hu_lo i hi, hL.hu_hi i⟩, fun i j _ ↦ ?_, hdiagR⟩
    · rw [sum_erase_eq_sum_univ _ i (hdiagR i)]
      exact_mod_cast hL.hout i
    · rw [sum_erase_eq_sum_univ (fun i ↦ (x i j : ℝ)) j (hdiagR j)]
      exact_mod_cast hL.hin j
    · rcases hL.hx_bin i j with h0 | h1
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by exact_mod_cast h1)

/-- `mtzFormulation.feasible p v` holds if and only if `v.x` is the real cast of an integer arc
matrix satisfying `MTZListingFeasible p x v.u`. -/
theorem mtzFeasible_iff_listing (p : TSPInstance) (v : MTZVars p) :
    mtzFormulation.feasible p v ↔
      ∃ x : Fin p.n → Fin p.n → ℤ, (∀ i j, v.x i j = (x i j : ℝ)) ∧
        MTZListingFeasible p x v.u := by
  constructor
  · intro hv
    rcases hv with ⟨hout, hin, hmtz, hdep, hbounds, hbin, hdiag⟩
    let x : Fin p.n → Fin p.n → ℤ := fun i j ↦ if v.x i j = 1 then 1 else 0
    have hx_eq : ∀ i j, v.x i j = (x i j : ℝ) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [x, hdiag i]
      · rcases hbin i j hij with h0 | h1
        · simp [x, h0]
        · simp [x, h1]
    have hv_eq : v = ⟨fun i j ↦ (x i j : ℝ), v.u⟩ :=
      MTZVars.ext (funext fun i ↦ funext fun j ↦ hx_eq i j) rfl
    have hv' : mtzFormulation.feasible p ⟨fun i j ↦ (x i j : ℝ), v.u⟩ :=
      hv_eq ▸ ⟨hout, hin, hmtz, hdep, hbounds, hbin, hdiag⟩
    exact ⟨x, hx_eq, (mtzFeasible_cast_iff_listing p x v.u).mp hv'⟩
  · rintro ⟨x, hx_eq, hL⟩
    have hv_eq : v = ⟨fun i j ↦ (x i j : ℝ), v.u⟩ :=
      MTZVars.ext (funext fun i ↦ funext fun j ↦ hx_eq i j) rfl
    rw [hv_eq]
    exact (mtzFeasible_cast_iff_listing p x v.u).mpr hL

/-! ### Finite-alphabet encodings and MTZ-to-DFJ constructive reformulation -/

private lemma filterMap_const_none {α β : Type} (l : List α) :
    l.filterMap (fun _ ↦ (none : Option β)) = [] := by
  induction l <;> simp [*]

private lemma encodeProdList_injective {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (Computability.encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  rw [Computability.encodeProdList_apply, Computability.encodeProdList_apply] at h
  let getL : αΓ ⊕ βΓ → Option αΓ
    | Sum.inl x => some x
    | Sum.inr _ => none
  let getR : αΓ ⊕ βΓ → Option βΓ
    | Sum.inl _ => none
    | Sum.inr y => some y
  have hL := congrArg (List.filterMap getL) h
  simp only [List.filterMap_append, List.filterMap_map, Function.comp_def, getL,
    List.filterMap_some, filterMap_const_none, List.append_nil] at hL
  have hR := congrArg (List.filterMap getR) h
  simp only [List.filterMap_append, List.filterMap_map, Function.comp_def, getR,
    List.filterMap_some, filterMap_const_none, List.nil_append] at hR
  exact Prod.ext (ha hL) (hb hR)

private def encodeDFJVars (p : TSPInstance) (x : Fin p.n → Fin p.n → ℚ) : List (Fin 4) :=
  encodeRatVec (fun k : Fin (p.n * p.n) ↦
    x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

private lemma encodeDFJVars_injective (p : TSPInstance) :
    Function.Injective (encodeDFJVars p) := fun _ _ h ↦ by
  have hfn := encodeRatVec_injective h
  funext i j
  have hij := congrFun hfn (finProdFinEquiv (i, j))
  simpa only [Equiv.symm_apply_apply] using hij

/-- Injective finite-alphabet encoding of `dfjFormulation` parameterized by a finite-alphabet
instance encoding `encodeParam`, flattening `Fin p.n → Fin p.n → ℚ` along `finProdFinEquiv` into
`encodeRatVec`. -/
def dfjEncoding (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) : FormulationEncoding dfjFormulation where
  ParamAlph := ParamAlph
  encodeParam := encodeParam
  CodeVars := fun p ↦ Fin p.n → Fin p.n → ℚ
  VarAlph := Fin 4
  encodeVars := encodeDFJVars
  encodeVars_injective := encodeDFJVars_injective
  decodeVars := fun x i j ↦ ((x i j : ℚ) : ℝ)
  decodeVars_injective := fun _ _ _ h ↦ funext fun i ↦ funext fun j ↦
    Rat.cast_injective (congrFun (congrFun h i) j)

/-- Concrete binary-length finite-alphabet encoding of `dfjFormulation`, encoding the city count
`p.n` in binary via `encodeRatVec ![(p.n : ℚ)]` over `Fin 4`. -/
def dfjBinaryEncoding : FormulationEncoding dfjFormulation :=
  dfjEncoding (Fin 4) (fun p ↦ encodeRatVec ![(p.n : ℚ)])

/-- Definitional unfolding of `dfjBinaryEncoding`. -/
lemma dfjBinaryEncoding_def :
    dfjBinaryEncoding = dfjEncoding (Fin 4) (fun p ↦ encodeRatVec ![(p.n : ℚ)]) := by rfl

/-- Injective finite-alphabet encoding of `mtzFormulation` parameterized by a finite-alphabet
instance encoding `encodeParam`, pairing `(dfjEncoding ParamAlph encodeParam).encodeVars p` with
`encodeRatVec` via `Computability.encodeProdList`. -/
def mtzEncoding (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) : FormulationEncoding mtzFormulation where
  ParamAlph := ParamAlph
  encodeParam := encodeParam
  CodeVars := fun p ↦ (Fin p.n → Fin p.n → ℚ) × (Fin p.n → ℚ)
  VarAlph := Fin 4 ⊕ Fin 4
  encodeVars := fun p vu ↦ Computability.encodeProdList (encodeDFJVars p) encodeRatVec vu
  encodeVars_injective := fun p ↦
    encodeProdList_injective (encodeDFJVars_injective p) encodeRatVec_injective
  decodeVars := fun vu ↦ ⟨fun i j ↦ ((vu.1 i j : ℚ) : ℝ), fun i ↦ ((vu.2 i : ℚ) : ℝ)⟩
  decodeVars_injective := fun _ vu₁ vu₂ h ↦ by
    have hx := congrArg MTZVars.x h
    have hu := congrArg MTZVars.u h
    refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · exact Rat.cast_injective (congrFun (congrFun hx i) j)
    · exact Rat.cast_injective (congrFun hu i)

/-- Concrete binary-length finite-alphabet encoding of `mtzFormulation`, encoding the city count
`p.n` in binary via `encodeRatVec ![(p.n : ℚ)]` over `Fin 4`. -/
def mtzBinaryEncoding : FormulationEncoding mtzFormulation :=
  mtzEncoding (Fin 4) (fun p ↦ encodeRatVec ![(p.n : ℚ)])

/-- Definitional unfolding of `mtzBinaryEncoding`. -/
lemma mtzBinaryEncoding_def :
    mtzBinaryEncoding = mtzEncoding (Fin 4) (fun p ↦ encodeRatVec ![(p.n : ℚ)]) := by rfl

private lemma arc_bin_all {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hbin : ∀ i j : Fin n, i ≠ j → (x i j = 0 ∨ x i j = 1))
    (hdiag : ∀ i : Fin n, x i i = 0) (i j : Fin n) : x i j = 0 ∨ x i j = 1 := by
  by_cases hij : i = j
  · subst hij; exact Or.inl (hdiag i)
  · exact hbin i j hij

private lemma arc_nonneg {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hbin : ∀ i j : Fin n, i ≠ j → (x i j = 0 ∨ x i j = 1))
    (hdiag : ∀ i : Fin n, x i i = 0) (i j : Fin n) : 0 ≤ x i j := by
  rcases arc_bin_all hbin hdiag i j with h0 | h1 <;> linarith

private lemma mtz_subtour_nondepot (p : TSPInstance) (v : MTZVars p)
    (hv : mtzFormulation.feasible p v) (S : Finset (Fin p.n))
    (h0 : ⟨0, p.depot_lt⟩ ∉ S) (hS2 : 2 ≤ S.card) :
    ∑ i ∈ S, ∑ j ∈ S, v.x i j ≤ (S.card : ℝ) - 1 := by
  rcases hv with ⟨hout, hin, hmtz, _, _, hbin, hdiag⟩
  by_contra hgt
  push Not at hgt
  have hnn := arc_nonneg hbin hdiag
  let z : Fin p.n → Fin p.n → ℤ := fun i j ↦ if v.x i j = 1 then 1 else 0
  have hzx : ∀ i j, v.x i j = (z i j : ℝ) := fun i j ↦ by
    rcases arc_bin_all hbin hdiag i j with h0' | h1'
    · simp [z, h0']
    · simp [z, h1']
  have hZsum : ∑ i ∈ S, ∑ j ∈ S, v.x i j = ((∑ i ∈ S, ∑ j ∈ S, z i j : ℤ) : ℝ) := by
    simp only [hzx, Int.cast_sum]
  have hZgt : ((S.card : ℤ) - 1 : ℝ) < ((∑ i ∈ S, ∑ j ∈ S, z i j : ℤ) : ℝ) := by
    simpa [hZsum] using hgt
  have hZlt : (S.card : ℤ) - 1 < ∑ i ∈ S, ∑ j ∈ S, z i j := by exact_mod_cast hZgt
  have hScard_le : (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, v.x i j := by
    rw [hZsum]; exact_mod_cast (by omega : (S.card : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ S, z i j)
  have hrow_le : ∀ i : Fin p.n, ∑ j ∈ S, v.x i j ≤ 1 := fun i ↦ by
    calc ∑ j ∈ S, v.x i j ≤ ∑ j : Fin p.n, v.x i j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ hnn i j
      _ = 1 := by rw [← sum_erase_eq_sum_univ _ i (hdiag i)]; exact hout i
  have hcol_le : ∀ j : Fin p.n, ∑ i ∈ S, v.x i j ≤ 1 := fun j ↦ by
    calc ∑ i ∈ S, v.x i j ≤ ∑ i : Fin p.n, v.x i j :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ hnn i j
      _ = 1 := by rw [← sum_erase_eq_sum_univ (fun i ↦ v.x i j) j (hdiag j)]; exact hin j
  have hrow_eq : ∀ i ∈ S, ∑ j ∈ S, v.x i j = 1 := by
    have hdiff0 : ∑ i ∈ S, (1 - ∑ j ∈ S, v.x i j) = 0 := by
      have hsum_le : ∑ i ∈ S, ∑ j ∈ S, v.x i j ≤ (S.card : ℝ) := by
        calc ∑ i ∈ S, ∑ j ∈ S, v.x i j ≤ ∑ _i ∈ S, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ hrow_le i
          _ = (S.card : ℝ) := by simp
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    intro i hi
    have h0i := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by linarith [hrow_le k])).mp
      hdiff0 i hi
    linarith
  have hcol_eq : ∀ j ∈ S, ∑ i ∈ S, v.x i j = 1 := by
    have hdiff0 : ∑ j ∈ S, (1 - ∑ i ∈ S, v.x i j) = 0 := by
      have hcomm : ∑ j ∈ S, ∑ i ∈ S, v.x i j = ∑ i ∈ S, ∑ j ∈ S, v.x i j := Finset.sum_comm
      have hsum_le : ∑ j ∈ S, ∑ i ∈ S, v.x i j ≤ (S.card : ℝ) := by
        calc ∑ j ∈ S, ∑ i ∈ S, v.x i j ≤ ∑ _j ∈ S, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ hcol_le j
          _ = (S.card : ℝ) := by simp
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    intro j hj
    have h0j := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by linarith [hcol_le k])).mp
      hdiff0 j hj
    linarith
  have hbal : ∑ i ∈ S, ∑ j ∈ S, v.x i j * (v.u i - v.u j) = 0 := by
    have h1 : ∑ i ∈ S, ∑ j ∈ S, v.x i j * v.u i = ∑ i ∈ S, v.u i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_mul, hrow_eq i hi, one_mul]
    have h2 : ∑ i ∈ S, ∑ j ∈ S, v.x i j * v.u j = ∑ j ∈ S, v.u j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_mul, hcol_eq j hj, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hterm : ∀ i ∈ S, ∀ j ∈ S, v.x i j * (v.u i - v.u j) ≤ -v.x i j := by
    intro i hi j hj
    rcases arc_bin_all hbin hdiag i j with h0' | h1'
    · simp [h0']
    · have hij : i ≠ j := fun heq ↦ by subst heq; linarith [hdiag i]
      have hi0 : i.val ≠ 0 := fun hv0 ↦ h0 ((Fin.ext hv0 : i = ⟨0, p.depot_lt⟩) ▸ hi)
      have hj0 : j.val ≠ 0 := fun hv0 ↦ h0 ((Fin.ext hv0 : j = ⟨0, p.depot_lt⟩) ▸ hj)
      have hm := hmtz i j hi0 hj0 hij
      rw [h1'] at hm ⊢
      linarith
  have hsum_neg : ∑ i ∈ S, ∑ j ∈ S, v.x i j * (v.u i - v.u j) ≤ -∑ i ∈ S, ∑ j ∈ S, v.x i j := by
    calc ∑ i ∈ S, ∑ j ∈ S, v.x i j * (v.u i - v.u j)
        ≤ ∑ i ∈ S, ∑ j ∈ S, -v.x i j :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
      _ = -∑ i ∈ S, ∑ j ∈ S, v.x i j := by simp [Finset.sum_neg_distrib]
  have hS2R : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  linarith

private lemma mtz_bwd_feas (p : TSPInstance) (v : MTZVars p)
    (hv : mtzFormulation.feasible p v) : dfjFormulation.feasible p v.x := by
  rcases hv with ⟨hout, hin, hmtz, hdep, hbounds, hbin, hdiag⟩
  refine ⟨hout, hin, fun S hS2 hSn ↦ ?_, hbin, hdiag⟩
  by_cases h0 : (⟨0, p.depot_lt⟩ : Fin p.n) ∈ S
  · let T : Finset (Fin p.n) := Finset.univ \ S
    have hdisj : Disjoint S T := Finset.disjoint_sdiff
    have hunion : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hcard_sum : S.card + T.card = p.n := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    have hT1 : 1 ≤ T.card := by have := p.hn; omega
    have h0T : (⟨0, p.depot_lt⟩ : Fin p.n) ∉ T := by simp [T, h0]
    have houtS : (∑ i ∈ S, ∑ j ∈ S, v.x i j) + (∑ i ∈ S, ∑ j ∈ T, v.x i j) = (S.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i ∈ S, ((∑ j ∈ S, v.x i j) + (∑ j ∈ T, v.x i j))
          = ∑ i ∈ S, ∑ j : Fin p.n, v.x i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_union hdisj, hunion]
        _ = ∑ _i ∈ S, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← sum_erase_eq_sum_univ _ i (hdiag i)]; exact hout i
        _ = (S.card : ℝ) := by simp
    have hinT : (∑ i ∈ S, ∑ j ∈ T, v.x i j) + (∑ i ∈ T, ∑ j ∈ T, v.x i j) = (T.card : ℝ) := by
      rw [Finset.sum_comm (s := S) (t := T), Finset.sum_comm (s := T) (t := T),
        ← Finset.sum_add_distrib]
      calc ∑ j ∈ T, ((∑ i ∈ S, v.x i j) + (∑ i ∈ T, v.x i j))
          = ∑ j ∈ T, ∑ i : Fin p.n, v.x i j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_union hdisj, hunion]
        _ = ∑ _j ∈ T, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← sum_erase_eq_sum_univ (fun i ↦ v.x i j) j (hdiag j)]; exact hin j
        _ = (T.card : ℝ) := by simp
    have hTT : ∑ i ∈ T, ∑ j ∈ T, v.x i j ≤ (T.card : ℝ) - 1 := by
      rcases (by omega : T.card = 1 ∨ 2 ≤ T.card) with hT_one | hT_two
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hT_one
        simp [ht, hdiag t]
      · exact mtz_subtour_nondepot p v ⟨hout, hin, hmtz, hdep, hbounds, hbin, hdiag⟩ T h0T hT_two
    linarith
  · exact mtz_subtour_nondepot p v ⟨hout, hin, hmtz, hdep, hbounds, hbin, hdiag⟩ S h0 hS2

private noncomputable def nextArc (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ)
    (i : Fin p.n) : Fin p.n :=
  if h : ∃ j : Fin p.n, x i j = 1 then Classical.choose h else i

private noncomputable def tourPos (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ)
    (i : Fin p.n) : ℝ :=
  if h : ∃ k : Fin p.n, (nextArc p x)^[k.val] ⟨0, p.depot_lt⟩ = i then
    ((Classical.choose h).val : ℝ) + 1
  else 1

private noncomputable def dfjToMTZ (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ) : MTZVars p :=
  ⟨x, tourPos p x⟩

private lemma dfj_fwd_feas (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ)
    (hx : dfjFormulation.feasible p x) : mtzFormulation.feasible p (dfjToMTZ p x) := by
  rcases hx with ⟨hout, hin, hsub, hbin, hdiag⟩
  have hnn := arc_nonneg hbin hdiag
  let f := nextArc p x
  let dep : Fin p.n := ⟨0, p.depot_lt⟩
  have hf_one : ∀ i : Fin p.n, x i (f i) = 1 := by
    intro i
    have hex : ∃ j : Fin p.n, x i j = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ j : Fin p.n, x i j = 0 := fun j ↦
        (arc_bin_all hbin hdiag i j).resolve_right (hall j)
      have hsum := hout i
      simp [hzero] at hsum
    dsimp only [f, nextArc]
    split_ifs
    exact Classical.choose_spec hex
  have hf_unique : ∀ i j : Fin p.n, x i j = 1 → j = f i := by
    intro i j hij
    by_contra hne
    have hpair : x i j + x i (f i) ≤ ∑ k : Fin p.n, x i k := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ hnn i k
    have hsum : ∑ k : Fin p.n, x i k = 1 := by
      rw [← sum_erase_eq_sum_univ _ i (hdiag i)]; exact hout i
    linarith [hf_one i]
  have hf_ne : ∀ i : Fin p.n, f i ≠ i := fun i heq ↦ by
    have h1 := hf_one i; rw [heq, hdiag i] at h1; norm_num at h1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    have hpair : x i₁ (f i₁) + x i₂ (f i₁) ≤ ∑ k : Fin p.n, x k (f i₁) := by
      rw [← Finset.sum_pair (f := fun k ↦ x k (f i₁)) hne]
      exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ hnn k (f i₁)
    have hsum : ∑ k : Fin p.n, x k (f i₁) = 1 := by
      rw [← sum_erase_eq_sum_univ (fun k ↦ x k (f i₁)) (f i₁) (hdiag (f i₁))]
      exact hin (f i₁)
    have h2 : x i₂ (f i₁) = 1 := heq ▸ hf_one i₂
    linarith [hf_one i₁]
  have hno_short_cycle : ∀ d : ℕ, 1 ≤ d → d < p.n → f^[d] dep ≠ dep := by
    intro d hd1 hdn hcyc
    classical
    have hex : ∃ m : ℕ, 1 ≤ m ∧ m < p.n ∧ f^[m] dep = dep := ⟨d, hd1, hdn, hcyc⟩
    let d₀ : ℕ := Nat.find hex
    obtain ⟨hd₀1, hd₀n, hd₀cyc⟩ : 1 ≤ d₀ ∧ d₀ < p.n ∧ f^[d₀] dep = dep := Nat.find_spec hex
    have hd₀2 : 2 ≤ d₀ := by
      by_contra hlt2
      have hd₀_eq : d₀ = 1 := by omega
      rw [hd₀_eq, Function.iterate_one] at hd₀cyc
      exact hf_ne dep hd₀cyc
    let g : Fin d₀ → Fin p.n := fun r ↦ f^[r.val] dep
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ hgr
      by_contra hne
      wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
      · exact this hgr.symm (Ne.symm hne) (by omega)
      let m := r₂.val - r₁.val
      have hm_it : f^[r₁.val] (f^[m] dep) = f^[r₁.val] dep := by
        rw [← Function.iterate_add_apply, show r₁.val + m = r₂.val by omega]
        exact hgr.symm
      have hm_cyc : f^[m] dep = dep := (hf_inj.iterate r₁.val) hm_it
      exact Nat.find_min hex (show m < d₀ by omega) ⟨by omega, by omega, hm_cyc⟩
    let S : Finset (Fin p.n) := Finset.univ.image g
    have hScard : S.card = d₀ := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hS_closed : ∀ i ∈ S, f i ∈ S := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      by_cases hr : r.val + 1 < d₀
      · refine Finset.mem_image.mpr ⟨⟨r.val + 1, hr⟩, Finset.mem_univ _, ?_⟩
        exact Function.iterate_succ_apply' f r.val dep
      · have hr_eq : r.val.succ = d₀ := by omega
        refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [g, Function.iterate_zero, id_eq]
        rw [← Function.iterate_succ_apply' f r.val dep, hr_eq, hd₀cyc]
    have hS_sum : (d₀ : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, x i j := by
      calc (d₀ : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp [hScard]
        _ ≤ ∑ i ∈ S, ∑ j ∈ S, x i j := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← hf_one i]
          exact Finset.single_le_sum (fun j _ ↦ hnn i j) (hS_closed i hi)
    have hS_ub := hsub S (by omega) (by omega)
    rw [hScard] at hS_ub
    linarith
  let orb : Fin p.n → Fin p.n := fun k ↦ f^[k.val] dep
  have horb_inj : Function.Injective orb := by
    intro k₁ k₂ hk
    by_contra hne
    wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
    · exact this hk.symm (Ne.symm hne) (by omega)
    let d := k₂.val - k₁.val
    have hit : f^[k₁.val] (f^[d] dep) = f^[k₁.val] dep := by
      rw [← Function.iterate_add_apply, show k₁.val + d = k₂.val by omega]
      exact hk.symm
    exact hno_short_cycle d (by omega) (by omega) ((hf_inj.iterate k₁.val) hit)
  have horb_bij : Function.Bijective orb :=
    (Fintype.bijective_iff_injective_and_card orb).mpr ⟨horb_inj, rfl⟩
  have hu_eq : ∀ (k : Fin p.n) (i : Fin p.n), orb k = i → tourPos p x i = (k.val : ℝ) + 1 := by
    intro k i hki
    dsimp only [tourPos]
    split_ifs with hex
    · have hkm : Classical.choose hex = k := horb_inj ((Classical.choose_spec hex).trans hki.symm)
      rw [hkm]
    · exact False.elim (hex ⟨k, hki⟩)
  have hcyc_n : f^[p.n] dep = dep := by
    obtain ⟨r, hr⟩ := horb_bij.surjective (f^[p.n] dep)
    by_cases hr0 : r.val = 0
    · have hr_dep : orb r = dep := by simp [orb, hr0]
      exact hr.symm.trans hr_dep
    · let m := p.n - r.val
      have hit : f^[r.val] (f^[m] dep) = f^[r.val] dep := by
        rw [← Function.iterate_add_apply, show r.val + m = p.n by omega]
        exact hr.symm
      exact False.elim (hno_short_cycle m (by omega) (by omega) ((hf_inj.iterate r.val) hit))
  have hu_dep : tourPos p x dep = 1 := by
    have h0 := hu_eq ⟨0, p.depot_lt⟩ dep rfl
    simpa using h0
  have hu_bounds : ∀ i : Fin p.n, i.val ≠ 0 →
      2 ≤ tourPos p x i ∧ tourPos p x i ≤ (p.n : ℝ) := by
    intro i hi0
    obtain ⟨k, hk⟩ := horb_bij.surjective i
    rw [hu_eq k i hk]
    have hk_pos : 1 ≤ k.val := by
      by_contra hk0
      have hkz : k.val = 0 := by omega
      have hidep : i = dep := by rw [← hk]; simp [orb, hkz]
      exact hi0 (congrArg Fin.val hidep)
    constructor
    · exact_mod_cast (by omega : 2 ≤ k.val + 1)
    · exact_mod_cast (by omega : k.val + 1 ≤ p.n)
  refine ⟨hout, hin, fun i j hi0 hj0 hij ↦ ?_, hu_dep, hu_bounds, hbin, hdiag⟩
  change tourPos p x i - tourPos p x j + (p.n : ℝ) * x i j ≤ (p.n : ℝ) - 1
  rcases hbin i j hij with hx0 | hx1
  · obtain ⟨hi_lo, hi_hi⟩ := hu_bounds i hi0
    obtain ⟨hj_lo, _⟩ := hu_bounds j hj0
    rw [hx0]
    linarith
  · obtain ⟨ki, hki⟩ := horb_bij.surjective i
    obtain ⟨kj, hkj⟩ := horb_bij.surjective j
    rw [hu_eq ki i hki, hu_eq kj j hkj, hx1]
    have hfi : j = f^[ki.val + 1] dep := by
      rw [Function.iterate_succ_apply', show f^[ki.val] dep = i from hki]
      exact hf_unique i j hx1
    have hki_lt : ki.val + 1 < p.n := by
      by_contra hge
      have hki_eq : ki.val + 1 = p.n := by omega
      rw [hki_eq, hcyc_n] at hfi
      exact hj0 (congrArg Fin.val hfi)
    have hkj_eq : kj = ⟨ki.val + 1, hki_lt⟩ := horb_inj (hkj.trans hfi)
    have hkj_val : (kj.val : ℝ) = (ki.val : ℝ) + 1 := by
      rw [hkj_eq]; norm_cast
    linarith

/-- Algebraic `MILPReformulation` certificate from `dfjFormulation` to `mtzFormulation`. -/
noncomputable def mtzMILPReformulationDFJ : MILPReformulation dfjFormulation mtzFormulation where
  paramMap := id
  fwd := dfjToMTZ
  bwd := fun _ v ↦ v.x
  fwd_feas := dfj_fwd_feas
  bwd_feas := mtz_bwd_feas
  objMap := id
  objMap_mono := strictMono_id
  fwd_obj := fun _ _ _ ↦ rfl
  bwd_obj := fun _ _ _ ↦ rfl

/-- Every feasible DFJ tour matrix `x` lies in
`Set.range (dfjEncoding ParamAlph encodeParam).decodeVars`. -/
theorem dfjFeasible_mem_range_decodeVars (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) {p : TSPInstance}
    {x : Fin p.n → Fin p.n → ℝ} (hx : dfjFormulation.feasible p x) :
    x ∈ Set.range ((dfjEncoding ParamAlph encodeParam).decodeVars (p := p)) := by
  rcases hx with ⟨_, _, _, hbin, hdiag⟩
  refine ⟨fun i j ↦ if x i j = 1 then 1 else 0, funext fun i ↦ funext fun j ↦ ?_⟩
  rcases arc_bin_all hbin hdiag i j with h0 | h1
  · simp [dfjEncoding, h0]
  · simp [dfjEncoding, h1]

/-- For every feasible DFJ tour matrix `x`, the lifted MTZ assignment
`mtzMILPReformulationDFJ.fwd p x` lies in
`Set.range (mtzEncoding ParamAlph encodeParam).decodeVars`. -/
theorem mtzMILPReformulationDFJ_fwd_mem_range_decodeVars (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) {p : TSPInstance}
    {x : Fin p.n → Fin p.n → ℝ} (hx : dfjFormulation.feasible p x) :
    mtzMILPReformulationDFJ.fwd p x ∈
      Set.range (mtzEncoding ParamAlph encodeParam).decodeVars := by
  rcases hx with ⟨_, _, _, hbin, hdiag⟩
  let xQ : Fin p.n → Fin p.n → ℚ := fun i j ↦ if x i j = 1 then 1 else 0
  let uQ : Fin p.n → ℚ := fun i ↦
    if h : ∃ k : Fin p.n, (nextArc p x)^[k.val] ⟨0, p.depot_lt⟩ = i then
      ((Classical.choose h).val : ℚ) + 1
    else 1
  refine ⟨(xQ, uQ), MTZVars.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun i ↦ ?_)⟩
  · dsimp only [mtzEncoding, mtzMILPReformulationDFJ, dfjToMTZ, xQ]
    rcases arc_bin_all hbin hdiag i j with h0 | h1
    · simp [h0]
    · simp [h1]
  · dsimp only [mtzEncoding, mtzMILPReformulationDFJ, dfjToMTZ, tourPos, uQ]
    split_ifs with h
    · push_cast; rfl
    · norm_num

private def tm2PolyOfEq {α₀ β₀ α₁ β₁ αΓ βΓ : Type}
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

/-- Polynomial-time constructive reformulation construction from `dfjEncoding` to `mtzEncoding`
projecting encoded `(x, u)` pairs onto `x` in linear time for any finite-alphabet parameter
encoding `encodeParam`. -/
noncomputable def mtzReformulationConstructionDFJ (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) :
    ReformulationConstruction
      (dfjEncoding ParamAlph encodeParam) (mtzEncoding ParamAlph encodeParam) where
  paramMap := id
  fwd := dfjToMTZ
  bwd := fun _ v ↦ v.x
  objMap := id
  bwdCode := fun _ vu ↦ vu.1
  bwdCode_compat := fun _ _ ↦ rfl
  bwdCode_polyTime := by
    let eDFJ := dfjEncoding ParamAlph encodeParam
    let eMTZ := mtzEncoding ParamAlph encodeParam
    let projL : Fin 4 ⊕ Fin 4 → Option (Fin 4)
      | Sum.inl a => some a
      | Sum.inr _ => none
    let keepDFJ : (ParamAlph ⊕ ParamAlph) ⊕ (Fin 4 ⊕ Fin 4) → Option (Fin 4)
      | Sum.inl _ => none
      | Sum.inr v => projL v
    have hFilter := Turing.filterMapListComputableInPolyTime
      ((ParamAlph ⊕ ParamAlph) ⊕ (Fin 4 ⊕ Fin 4)) (Fin 4) keepDFJ
    refine Computability.computableInPolyTime_iff.mpr
      ⟨tm2PolyOfEq hFilter (encodeBwdInput eDFJ eMTZ id) (fun _ ↦ rfl) (fun s ↦ ?_)⟩
    rcases s with ⟨p, c'⟩
    have h1 : List.filterMap keepDFJ (encodeBwdInput eDFJ eMTZ id ⟨p, c'⟩) =
        List.filterMap keepDFJ (Computability.encodeProdList
          (Computability.encodeProdList eDFJ.encodeParam eMTZ.encodeParam) id
          ((p, p), eMTZ.encodeVars p c')) :=
      congrArg (List.filterMap keepDFJ) (encodeBwdInput_apply eDFJ eMTZ id p c')
    rcases c' with ⟨x, u⟩
    refine (h1.trans ?_).trans (encodeBwdOutput_apply eDFJ p x).symm
    have h2 : List.filterMap keepDFJ (Computability.encodeProdList
        (Computability.encodeProdList encodeParam encodeParam) id
        ((p, p), Computability.encodeProdList (encodeDFJVars p) encodeRatVec (x, u))) =
        List.filterMap projL
          (Computability.encodeProdList (encodeDFJVars p) encodeRatVec (x, u)) := by
      dsimp only [dfjFormulation] at p
      rw [Computability.encodeProdList_apply]
      simp only [id_eq, List.filterMap_append, List.filterMap_map, Function.comp_def, keepDFJ,
        filterMap_const_none, List.nil_append]
    refine h2.trans ?_
    simp only [Computability.encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def, projL, List.filterMap_some, filterMap_const_none, List.append_nil]
    rfl

/-- `mtzFormulation` is a polynomial-time constructive reformulation of `dfjFormulation` for any
finite-alphabet parameter encoding `encodeParam`. -/
theorem mtz_constructiveReformulation_dfj (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) :
    ConstructiveReformulation
      (dfjEncoding ParamAlph encodeParam) (mtzEncoding ParamAlph encodeParam) :=
  constructiveReformulation_iff.mpr
    ⟨mtzReformulationConstructionDFJ ParamAlph encodeParam, strictMono_id, fun p ↦ {
      fwd_feas := dfj_fwd_feas p
      bwd_feas := mtz_bwd_feas p
      objMap_mono := strictMono_id
      fwd_obj := fun _ _ ↦ rfl
      bwd_obj := fun _ _ ↦ rfl
    }⟩

/-- Every TSP instance `p` satisfies `InstantiatedConstructiveReformulation` from `dfjEncoding` to
`mtzEncoding` under the identity parameter mapping. -/
theorem mtz_instantiatedConstructiveReformulation_dfj (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) (p : TSPInstance) :
    InstantiatedConstructiveReformulation
      (dfjEncoding ParamAlph encodeParam) (mtzEncoding ParamAlph encodeParam) p p :=
  instantiatedConstructiveReformulation_iff.mpr
    ⟨mtzReformulationConstructionDFJ ParamAlph encodeParam, rfl, {
      fwd_feas := dfj_fwd_feas p
      bwd_feas := mtz_bwd_feas p
      objMap_mono := strictMono_id
      fwd_obj := fun _ _ ↦ rfl
      bwd_obj := fun _ _ ↦ rfl
    }⟩

/-- `mtzFormulation` is an Audet reformulation of `dfjFormulation` for any finite-alphabet
parameter encoding `encodeParam`. -/
theorem mtz_audetReformulation_dfj (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) :
    AudetReformulation
      (dfjEncoding ParamAlph encodeParam) (mtzEncoding ParamAlph encodeParam) :=
  (mtz_constructiveReformulation_dfj ParamAlph encodeParam).audetReformulation

/-- Every instantiated MTZ TSP problem `mtzFormulation(p)` is Quasi-Karp equivalent to
`dfjFormulation(p)` for any finite-alphabet parameter encoding `encodeParam`. -/
theorem mtz_quasiKarpEquivalence_dfj (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : TSPInstance → List ParamAlph) (p : TSPInstance) :
    QuasiKarpEquivalence
      (dfjEncoding ParamAlph encodeParam) (mtzEncoding ParamAlph encodeParam) p p :=
  (mtz_instantiatedConstructiveReformulation_dfj ParamAlph encodeParam p).quasiKarpEquivalence

end Papers.arxiv_2608_25220

end
