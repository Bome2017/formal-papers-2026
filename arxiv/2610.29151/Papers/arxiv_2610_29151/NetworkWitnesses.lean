module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Nagae, "A Link-Based Algorithm for
   Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold", arXiv:2610.29151,
   https://arxiv.org/abs/2610.29151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29151.Equilibrium
public import Papers.arxiv_2610_29151.PrunedDFS

/-!
# Intended-Domain 4-Node BPR Detour Network and Choice-Set Separation Witnesses

This module constructs an explicit 4-node directed detour network `Fin4DetourHom` equipped with
Anaheim-style BPR link cost functions `bprLinkCost` and establishes
non-degenerate structural witnesses across Takeshi Nagae, *A Link-Based Algorithm for Stochastic
User Equilibrium with Bounded Choice and Local Detour Threshold*
(`bcmldt.tex`, `arXiv:2610.29151`):

1. **Non-degenerate 4-node BPR network (`Fin4DetourHom`, `fin4BprCost`)**: directed DAG on `Fin 4`
   with direct bypass `0 → 3`, two symmetric routes `0 → 1 → 3` and `0 → 2 → 3`, and detour
   `0 → 1 → 2 → 3`, endowed with positive strictly flow-monotone BPR costs (`α = 0.15`, `β = 4`).
2. **Shortest paths and local detouredness**: exact shortest-path costs
   `Papers.arxiv_2610_29151.fin4_shortestPathCost_star_eq`, path costs
   `Papers.arxiv_2610_29151.fin4_pathCost_star_eq`, and local detouredness
   `Papers.arxiv_2610_29151.fin4_localDetouredness_star_eq`.
3. **Pruning separation, choice-set monotonicity, and OD subquivers**: separation of `(C2)` and
   `(C3)`, strict inclusion `choiceSet ⊂ costBoundedChoiceSet`, strict `γ`-monotonicity
   (`Papers.arxiv_2610_29151.fin4_pruning_and_choiceSet_separation`), and `odSubquiver`
   shortest-path invariance and separation
   (`Papers.arxiv_2610_29151.fin4_odSubquiver_separation`).

## Main declarations

* `Papers.arxiv_2610_29151.Fin4DetourHom`, `Papers.arxiv_2610_29151.fin4E01`,
  `Papers.arxiv_2610_29151.fin4E02`, `Papers.arxiv_2610_29151.fin4E12`,
  `Papers.arxiv_2610_29151.fin4E13`, `Papers.arxiv_2610_29151.fin4E23`,
  `Papers.arxiv_2610_29151.fin4E03`, `Papers.arxiv_2610_29151.fin4PathDirect`,
  `Papers.arxiv_2610_29151.fin4PathUpper`, `Papers.arxiv_2610_29151.fin4PathLower`,
  `Papers.arxiv_2610_29151.fin4PathDetour`, `Papers.arxiv_2610_29151.bprLinkCost_strictMono`,
  `Papers.arxiv_2610_29151.fin4BprCost`, `Papers.arxiv_2610_29151.fin4BprCost_pos`,
  `Papers.arxiv_2610_29151.fin4BprCost_strictMono`.
* `Papers.arxiv_2610_29151.fin4_shortestPathCost_star_eq`,
  `Papers.arxiv_2610_29151.fin4_pathCost_star_eq`,
  `Papers.arxiv_2610_29151.fin4_localDetouredness_star_eq`,
  `Papers.arxiv_2610_29151.fin4_pruning_and_choiceSet_separation`,
  `Papers.arxiv_2610_29151.fin4_odSubquiver_separation`.

## Source correspondence

Compiled statements in `bcmldt.tex` (`arXiv:2610.29151`):
* Section 2, Appendix A, Appendix B.1, Appendix B.3:
  `Papers.arxiv_2610_29151.fin4_pruning_and_choiceSet_separation`.
* Section 4: `Papers.arxiv_2610_29151.fin4BprCost`,
  `Papers.arxiv_2610_29151.fin4_odSubquiver_separation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29151

/-! ### 4-node directed detour network and BPR link costs -/

section Fin4Network

/-- Four-node directed detour network on `Fin 4` with links `0 → 1`, `0 → 2`, `1 → 2`, `1 → 3`,
`2 → 3`, and direct bypass `0 → 3`. -/
def Fin4DetourHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3))

theorem Fin4DetourHom_def (u v : Fin 4) :
    Fin4DetourHom u v =
      PLift ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
        (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)) :=
  rfl

instance instFintypeFin4DetourHom (u v : Fin 4) : Fintype (Fin4DetourHom u v) := by
  rw [Fin4DetourHom_def]; infer_instance

instance instSubsingletonFin4DetourHom (u v : Fin 4) : Subsingleton (Fin4DetourHom u v) := by
  rw [Fin4DetourHom_def]; exact ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

instance instDecidableEqFin4DetourHom (u v : Fin 4) : DecidableEq (Fin4DetourHom u v) :=
  inferInstance

/-- Vertex-list injectivity for arrow walks in `Fin4DetourHom`. -/
theorem fin4_arrowWalk_vertices_inj {u v : Fin 4} :
    Function.Injective (fun p : TauCeti.ArrowWalk Fin4DetourHom u v ↦ p.vertices) := by
  let _ : Quiver (Fin 4) := ⟨Fin4DetourHom⟩
  intro p₁
  induction p₁ with
  | nil =>
    intro p₂ h
    cases p₂ with
    | nil => rfl
    | cons _ _ =>
      simp only [TauCeti.ArrowWalk.vertices_nil, TauCeti.ArrowWalk.vertices_cons] at h
      have hlen := congrArg List.length h
      simp at hlen
  | @cons w _ p₁ e₁ ih =>
    intro p₂ h
    cases p₂ with
    | nil =>
      simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil] at h
      have hlen := congrArg List.length h
      simp at hlen
    | @cons w' _ p₂ e₂ =>
      simp only [TauCeti.ArrowWalk.vertices_cons] at h
      have hw : w = w' := by
        have hdrop := congrArg (fun l : List _ ↦ l.getLast?) (congrArg List.dropLast h)
        have h1 : p₁.vertices.getLast? = some w := by
          have hdl := @Quiver.Path.dropLast_append_end_eq (Fin 4) ⟨Fin4DetourHom⟩ u w p₁
          rw [← hdl]
          simp
        have h2 : p₂.vertices.getLast? = some w' := by
          have hdl := @Quiver.Path.dropLast_append_end_eq (Fin 4) ⟨Fin4DetourHom⟩ u w' p₂
          rw [← hdl]
          simp
        simp only [List.concat_eq_append, List.dropLast_concat] at hdrop
        rw [h1, h2] at hdrop
        exact Option.some.inj hdrop
      subst hw
      have h' : p₁.vertices ++ [v] = p₂.vertices ++ [v] := by
        simpa [List.concat_eq_append] using h
      have hp : p₁.vertices = p₂.vertices := List.append_inj_left' h' rfl
      obtain rfl := ih hp
      have heq : e₁ = e₂ := Subsingleton.elim (α := Fin4DetourHom w _) e₁ e₂
      rw [heq]

instance instDecidableEqFin4ArrowWalk (u v : Fin 4) :
    DecidableEq (TauCeti.ArrowWalk Fin4DetourHom u v) :=
  fin4_arrowWalk_vertices_inj.decidableEq

instance instDecidableEqFin4SimplePath (u v : Fin 4) :
    DecidableEq (TauCeti.SimplePath Fin4DetourHom u v) :=
  Subtype.instDecidableEq

/-- Directed link `0 → 1` in `Fin4DetourHom`. -/
def fin4E01 : Fin4DetourHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩

/-- Directed link `0 → 2` in `Fin4DetourHom`. -/
def fin4E02 : Fin4DetourHom 0 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Directed connector link `1 → 2` in `Fin4DetourHom`. -/
def fin4E12 : Fin4DetourHom 1 2 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Directed link `1 → 3` in `Fin4DetourHom`. -/
def fin4E13 : Fin4DetourHom 1 3 := ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Directed link `2 → 3` in `Fin4DetourHom`. -/
def fin4E23 : Fin4DetourHom 2 3 := ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩

/-- Direct bypass link `0 → 3` in `Fin4DetourHom`. -/
def fin4E03 : Fin4DetourHom 0 3 := ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩

/-- Direct single-link simple path `0 → 3` in `Fin4DetourHom`. -/
def fin4PathDirect : TauCeti.SimplePath Fin4DetourHom 0 3 :=
  TauCeti.SimplePath.single fin4E03 (by decide)

/-- Upper two-link simple path `0 → 1 → 3` in `Fin4DetourHom`. -/
def fin4PathUpper : TauCeti.SimplePath Fin4DetourHom 0 3 :=
  ⟨((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E13, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Lower two-link simple path `0 → 2 → 3` in `Fin4DetourHom`. -/
def fin4PathLower : TauCeti.SimplePath Fin4DetourHom 0 3 :=
  ⟨((TauCeti.ArrowWalk.nil 0).cons fin4E02).cons fin4E23, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩

/-- Three-link cross-connector simple path `0 → 1 → 2 → 3` in `Fin4DetourHom`. -/
def fin4PathDetour : TauCeti.SimplePath Fin4DetourHom 0 3 :=
  ⟨(((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12).cons fin4E23, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]; decide⟩

private lemma fin4DetourHom_lt {u v : Fin 4} (e : Fin4DetourHom u v) : u < v := by
  rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    decide

private lemma fin4_arrowWalk_le {u v : Fin 4} (p : TauCeti.ArrowWalk Fin4DetourHom u v) :
    u ≤ v := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (fin4DetourHom_lt e).le

private lemma fin4_arrowWalk_self_eq_nil {u : Fin 4} (p : TauCeti.ArrowWalk Fin4DetourHom u u) :
    p = TauCeti.ArrowWalk.nil u := by
  cases p with
  | nil => rfl
  | cons q e => exact False.elim ((fin4_arrowWalk_le q).not_gt (fin4DetourHom_lt e))

private lemma fin4_arrowWalk_01_eq (q : TauCeti.ArrowWalk Fin4DetourHom 0 1) :
    q = (TauCeti.ArrowWalk.nil 0).cons fin4E01 := by
  cases q with
  | @cons w _ q₀ e =>
    rcases e with ⟨⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · subst h0
      have hq : q₀ = TauCeti.ArrowWalk.nil 0 := fin4_arrowWalk_self_eq_nil q₀
      subst hq
      rfl
    all_goals cases h1

private lemma fin4_arrowWalk_02_cases (q : TauCeti.ArrowWalk Fin4DetourHom 0 2) :
    q = (TauCeti.ArrowWalk.nil 0).cons fin4E02 ∨
      q = ((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12 := by
  cases q with
  | @cons w _ q₀ e =>
    rcases e with ⟨⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩⟩
    · cases h2
    · subst h0
      left
      have hq : q₀ = TauCeti.ArrowWalk.nil 0 := fin4_arrowWalk_self_eq_nil q₀
      subst hq
      rfl
    · subst h0
      right
      have hq : q₀ = (TauCeti.ArrowWalk.nil 0).cons fin4E01 := fin4_arrowWalk_01_eq q₀
      subst hq
      rfl
    all_goals cases h2

/-- Exhaustive classification of simple paths from `0` to `3` in `Fin4DetourHom`. -/
theorem fin4_simplePath_03_cases (k : TauCeti.SimplePath Fin4DetourHom 0 3) :
    k = fin4PathDirect ∨ k = fin4PathUpper ∨ k = fin4PathLower ∨ k = fin4PathDetour := by
  rcases k with ⟨p, hp⟩
  cases p with
  | @cons w _ q e =>
    rcases e with ⟨⟨h0, h3⟩ | ⟨h0, h3⟩ | ⟨h0, h3⟩ | ⟨h0, h3⟩ | ⟨h0, h3⟩ | ⟨h0, h3⟩⟩
    · cases h3
    · cases h3
    · cases h3
    · subst h0; right; left; apply Subtype.ext
      have hq : q = (TauCeti.ArrowWalk.nil 0).cons fin4E01 := fin4_arrowWalk_01_eq q
      subst hq
      rfl
    · subst h0; rcases fin4_arrowWalk_02_cases q with rfl | rfl
      · right; right; left; apply Subtype.ext; rfl
      · right; right; right; apply Subtype.ext; rfl
    · subst h0; left; apply Subtype.ext
      have hq : q = TauCeti.ArrowWalk.nil 0 := fin4_arrowWalk_self_eq_nil q
      subst hq
      rfl

/-- Pairwise distinctness of the four simple paths from `0` to `3` in `Fin4DetourHom`. -/
theorem fin4_paths_ne :
    fin4PathDirect ≠ fin4PathUpper ∧ fin4PathDirect ≠ fin4PathLower ∧
      fin4PathDirect ≠ fin4PathDetour ∧ fin4PathUpper ≠ fin4PathLower ∧
      fin4PathUpper ≠ fin4PathDetour ∧ fin4PathLower ≠ fin4PathDetour := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ by
    have hv := congrArg (fun k ↦ k.1.vertices) h
    simp only [fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour,
      TauCeti.SimplePath.single_val, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil] at hv
    exact absurd hv (by decide)

/-- Exact enumeration of `TauCeti.simplePathFinset Fin4DetourHom 0 3`. -/
theorem simplePathFinset_fin4_03_eq :
    TauCeti.simplePathFinset Fin4DetourHom 0 3 =
      ({fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour} :
        Finset (TauCeti.SimplePath Fin4DetourHom 0 3)) := by
  ext k
  refine ⟨fun _ ↦ ?_, fun _ ↦ TauCeti.mem_simplePathFinset k⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact fin4_simplePath_03_cases k

/-- Expansion of any sum over `TauCeti.simplePathFinset Fin4DetourHom 0 3` into the four simple
paths. -/
theorem fin4_sum_paths (f : TauCeti.SimplePath Fin4DetourHom 0 3 → ℝ) :
    ∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom 0 3, f k =
      f fin4PathDirect + f fin4PathUpper + f fin4PathLower + f fin4PathDetour := by
  have hne := fin4_paths_ne
  rw [simplePathFinset_fin4_03_eq, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_pair hne.2.2.2.2.2]
  ring

/-- Strict monotonicity of `bprLinkCost` in nonnegative link flow `x` when `0 < t₀`, `0 < cap`,
`0 < α`, and `0 < β`. -/
theorem bprLinkCost_strictMono {t₀ cap α β lenFt x₁ x₂ : ℝ} (ht₀ : 0 < t₀) (hcap : 0 < cap)
    (hα : 0 < α) (hβ : 0 < β) (hx₁ : 0 ≤ x₁) (hlt : x₁ < x₂) :
    bprLinkCost t₀ cap α β lenFt x₁ < bprLinkCost t₀ cap α β lenFt x₂ := by
  rw [bprLinkCost_def, bprLinkCost_def]
  have hrpow : (x₁ / cap) ^ β < (x₂ / cap) ^ β :=
    Real.rpow_lt_rpow (div_nonneg hx₁ hcap.le) (div_lt_div_of_pos_right hlt hcap) hβ
  have h1 : 1 + α * (x₁ / cap) ^ β < 1 + α * (x₂ / cap) ^ β :=
    add_lt_add_right (mul_lt_mul_of_pos_left hrpow hα) 1
  have hterm : t₀ * (1 + α * (x₁ / cap) ^ β) < t₀ * (1 + α * (x₂ / cap) ^ β) :=
    mul_lt_mul_of_pos_left h1 ht₀
  linarith

/-- Anaheim-style BPR link cost operator on `Fin4DetourHom` with `α = 0.15`, `β = 4`,
`cap = 1`, `lenFt = 1000`, and free-flow times `t₀ = 1` (`0.5` on `1 → 2`, `4.15` on `0 → 3`). -/
noncomputable def fin4BprCost (x : TauCeti.Assignment Fin4DetourHom ℝ) :
    TauCeti.Assignment Fin4DetourHom ℝ :=
  fun u v e ↦
    if u = 1 ∧ v = 2 then bprLinkCost 0.5 1 0.15 4 1000 (x e)
    else if u = 0 ∧ v = 3 then bprLinkCost 4.15 1 0.15 4 1000 (x e)
    else bprLinkCost 1 1 0.15 4 1000 (x e)

theorem fin4BprCost_def (x : TauCeti.Assignment Fin4DetourHom ℝ) :
    fin4BprCost x = fun u v e ↦
      if u = 1 ∧ v = 2 then bprLinkCost 0.5 1 0.15 4 1000 (x e)
      else if u = 0 ∧ v = 3 then bprLinkCost 4.15 1 0.15 4 1000 (x e)
      else bprLinkCost 1 1 0.15 4 1000 (x e) := rfl

@[simp, grind =]
theorem fin4BprCost_apply (x : TauCeti.Assignment Fin4DetourHom ℝ) {u v : Fin 4}
    (e : Fin4DetourHom u v) :
    fin4BprCost x e =
      if u = 1 ∧ v = 2 then bprLinkCost 0.5 1 0.15 4 1000 (x e)
      else if u = 0 ∧ v = 3 then bprLinkCost 4.15 1 0.15 4 1000 (x e)
      else bprLinkCost 1 1 0.15 4 1000 (x e) := rfl

/-- Strict positivity of `fin4BprCost x` on every link whenever `0 ≤ x`. -/
theorem fin4BprCost_pos {x : TauCeti.Assignment Fin4DetourHom ℝ} (hx : 0 ≤ x) :
    ∀ u v (e : Fin4DetourHom u v), 0 < fin4BprCost x e := by
  intro u v e; rw [fin4BprCost_apply]; split_ifs
  · exact bprLinkCost_pos (by norm_num) zero_le_one (by norm_num) (by norm_num) (hx u v e)
  · exact bprLinkCost_pos (by norm_num) zero_le_one (by norm_num) (by norm_num) (hx u v e)
  · exact bprLinkCost_pos one_pos zero_le_one (by norm_num) (by norm_num) (hx u v e)

/-- Nonnegativity of `fin4BprCost x` on every link whenever `0 ≤ x`. -/
theorem fin4BprCost_nonneg {x : TauCeti.Assignment Fin4DetourHom ℝ} (hx : 0 ≤ x) :
    0 ≤ fin4BprCost x :=
  fun u v e ↦ (fin4BprCost_pos hx u v e).le

/-- Componentwise monotonicity of `fin4BprCost` for nonnegative link flows `0 ≤ x₁ ≤ x₂`. -/
theorem fin4BprCost_mono {x₁ x₂ : TauCeti.Assignment Fin4DetourHom ℝ} (hx₁ : 0 ≤ x₁)
    (hle : x₁ ≤ x₂) : fin4BprCost x₁ ≤ fin4BprCost x₂ := by
  intro u v e; rw [fin4BprCost_apply, fin4BprCost_apply]; split_ifs
  · exact bprLinkCost_mono (by norm_num) one_pos (by norm_num) (by norm_num) (hx₁ u v e)
      (hle u v e)
  · exact bprLinkCost_mono (by norm_num) one_pos (by norm_num) (by norm_num) (hx₁ u v e)
      (hle u v e)
  · exact bprLinkCost_mono zero_le_one one_pos (by norm_num) (by norm_num) (hx₁ u v e) (hle u v e)

/-- Componentwise strict monotonicity of `fin4BprCost` on any link with `x₁ e < x₂ e`. -/
theorem fin4BprCost_strictMono {x₁ x₂ : TauCeti.Assignment Fin4DetourHom ℝ} (hx₁ : 0 ≤ x₁)
    {u v : Fin 4} (e : Fin4DetourHom u v) (hlt : x₁ e < x₂ e) :
    fin4BprCost x₁ e < fin4BprCost x₂ e := by
  rw [fin4BprCost_apply, fin4BprCost_apply]; split_ifs
  · exact bprLinkCost_strictMono (by norm_num) one_pos (by norm_num) (by norm_num) (hx₁ u v e) hlt
  · exact bprLinkCost_strictMono (by norm_num) one_pos (by norm_num) (by norm_num) (hx₁ u v e) hlt
  · exact bprLinkCost_strictMono one_pos one_pos (by norm_num) (by norm_num) (hx₁ u v e) hlt

/-- Single OD origin `0` on `Fin4DetourHom`. -/
def fin4Origin : Fin 1 → Fin 4 := fun _ ↦ 0

theorem fin4Origin_def : fin4Origin = fun _ ↦ (0 : Fin 4) := rfl

@[simp, grind =]
theorem fin4Origin_apply (w : Fin 1) : fin4Origin w = 0 := rfl

/-- Single OD destination `3` on `Fin4DetourHom`. -/
def fin4Dest : Fin 1 → Fin 4 := fun _ ↦ 3

theorem fin4Dest_def : fin4Dest = fun _ ↦ (3 : Fin 4) := rfl

@[simp, grind =]
theorem fin4Dest_apply (w : Fin 1) : fin4Dest w = 3 := rfl

/-- Single OD travel demand `q = 2` on `Fin4DetourHom`. -/
def fin4Demand : Fin 1 → ℝ := fun _ ↦ 2

theorem fin4Demand_def : fin4Demand = fun _ ↦ (2 : ℝ) := rfl

@[simp, grind =]
theorem fin4Demand_apply (w : Fin 1) : fin4Demand w = 2 := rfl

/-- Equilibrium link-flow assignment `x*` placing unit flow on `0 → 1`, `1 → 3`, `0 → 2`, `2 → 3`
and zero flow on `1 → 2` and `0 → 3`. -/
def fin4StarFlow : TauCeti.Assignment Fin4DetourHom ℝ :=
  fun u v _ ↦ if u = 1 ∧ v = 2 then 0 else if u = 0 ∧ v = 3 then 0 else 1

theorem fin4StarFlow_def :
    fin4StarFlow = fun u v _ ↦
      if u = 1 ∧ v = 2 then 0 else if u = 0 ∧ v = 3 then 0 else (1 : ℝ) := rfl

@[simp, grind =]
theorem fin4StarFlow_apply {u v : Fin 4} (e : Fin4DetourHom u v) :
    fin4StarFlow e = if u = 1 ∧ v = 2 then 0 else if u = 0 ∧ v = 3 then 0 else 1 := rfl

/-- Equilibrium path-flow assignment `h*` splitting demand `2` equally across `fin4PathUpper` and
`fin4PathLower`. -/
noncomputable def fin4StarPathFlow :
    ∀ w : Fin 1, TauCeti.SimplePath Fin4DetourHom (fin4Origin w) (fin4Dest w) → ℝ :=
  fun _ k ↦ by classical exact if k = fin4PathUpper ∨ k = fin4PathLower then 1 else 0

theorem fin4StarPathFlow_def :
    fin4StarPathFlow = fun w k ↦ by
      classical exact if k = fin4PathUpper ∨ k = fin4PathLower then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem fin4StarPathFlow_apply (w : Fin 1)
    (k : TauCeti.SimplePath Fin4DetourHom (fin4Origin w) (fin4Dest w)) :
    fin4StarPathFlow w k = by
      classical exact if k = fin4PathUpper ∨ k = fin4PathLower then 1 else 0 := rfl

/-- Expansion of any sum over `TauCeti.simplePathFinset Fin4DetourHom (fin4Origin 0) (fin4Dest 0)`
into the four simple paths. -/
theorem fin4_sum_paths_od
    (f : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0) → ℝ) :
    ∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom (fin4Origin 0) (fin4Dest 0), f k =
      f fin4PathDirect + f fin4PathUpper + f fin4PathLower + f fin4PathDetour :=
  fin4_sum_paths f

/-- Arrow-membership characterization for the four simple `0`–`3` paths in `Fin4DetourHom`. -/
theorem fin4_mem_arrows_cases {u v : Fin 4} (e : Fin4DetourHom u v) :
    ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathDirect.1.arrows ↔ u = 0 ∧ v = 3) ∧
      ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathUpper.1.arrows ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3)) ∧
      ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathLower.1.arrows ↔
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3)) ∧
      ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathDetour.1.arrows ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)) := by
  rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have he : (⟨Or.inl ⟨rfl, rfl⟩⟩ : Fin4DetourHom 0 1) = fin4E01 := Subsingleton.elim _ _
    rw [he]; simp [fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour]
  · have he : (⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : Fin4DetourHom 0 2) = fin4E02 :=
      Subsingleton.elim _ _
    rw [he]; simp [fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour]
  · have he : (⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ : Fin4DetourHom 1 2) = fin4E12 :=
      Subsingleton.elim _ _
    rw [he]; simp [fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour]
  · have he : (⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩ : Fin4DetourHom 1 3) = fin4E13 :=
      Subsingleton.elim _ _
    rw [he]; simp [fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour]
  · have he : (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 2 3) =
        fin4E23 := Subsingleton.elim _ _
    rw [he]; simp [fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour]
  · have he : (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 0 3) =
        fin4E03 := Subsingleton.elim _ _
    rw [he]; simp [fin4PathDirect, fin4PathUpper, fin4PathLower, fin4PathDetour]

/-- Upper-branch all-or-nothing flow `u₀` assigning demand `2` to `0 → 1 → 3`. -/
def fin4CycleA : TauCeti.Assignment Fin4DetourHom ℝ :=
  fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) then 2 else 0

theorem fin4CycleA_def :
    fin4CycleA = fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) then (2 : ℝ) else 0 := rfl

@[simp, grind =]
theorem fin4CycleA_apply {u v : Fin 4} (e : Fin4DetourHom u v) :
    fin4CycleA e = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) then 2 else 0 := rfl

/-- Lower-branch all-or-nothing flow `u₁` assigning demand `2` to `0 → 2 → 3`. -/
def fin4CycleB : TauCeti.Assignment Fin4DetourHom ℝ :=
  fun u v _ ↦ if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 2 else 0

theorem fin4CycleB_def :
    fin4CycleB = fun u v _ ↦ if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then (2 : ℝ) else 0 := rfl

@[simp, grind =]
theorem fin4CycleB_apply {u v : Fin 4} (e : Fin4DetourHom u v) :
    fin4CycleB e = if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 2 else 0 := rfl

/-- Nonnegativity of `fin4StarFlow`. -/
theorem fin4StarFlow_nonneg : 0 ≤ fin4StarFlow := fun u v e ↦ by
  rw [fin4StarFlow_apply]; split_ifs <;> norm_num

/-- Evaluation of `bprLinkCost` at zero link flow. -/
theorem bprLinkCost_eval_zero (t₀ cap α β lenFt : ℝ) (hβ : β ≠ 0) :
    bprLinkCost t₀ cap α β lenFt 0 = t₀ + 0.5 * (0.3 / 1000 * lenFt) := by
  rw [bprLinkCost_def, zero_div, Real.zero_rpow hβ, mul_zero, add_zero, mul_one]

/-- Evaluation of `bprLinkCost` at unit flow with `cap = 1`, `β = 4`. -/
theorem bprLinkCost_eval_one (t₀ α lenFt : ℝ) :
    bprLinkCost t₀ 1 α 4 lenFt 1 = t₀ * (1 + α) + 0.5 * (0.3 / 1000 * lenFt) := by
  rw [bprLinkCost_def, div_one, Real.one_rpow, mul_one]

/-- Evaluation of `bprLinkCost` at flow `2` with `cap = 1`, `β = 4`. -/
theorem bprLinkCost_eval_two (t₀ α lenFt : ℝ) :
    bprLinkCost t₀ 1 α 4 lenFt 2 = t₀ * (1 + 16 * α) + 0.5 * (0.3 / 1000 * lenFt) := by
  rw [bprLinkCost_def, div_one]
  have hrpow : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  rw [hrpow]; ring

/-- Componentwise evaluation of `fin4BprCost x` given link-flow values on the six links. -/
theorem fin4BprCost_eq_at {x : TauCeti.Assignment Fin4DetourHom ℝ}
    {a01 a02 a12 a13 a23 a03 : ℝ}
    (h01 : x fin4E01 = a01) (h02 : x fin4E02 = a02) (h12 : x fin4E12 = a12)
    (h13 : x fin4E13 = a13) (h23 : x fin4E23 = a23) (h03 : x fin4E03 = a03) :
    fin4BprCost x fin4E01 = bprLinkCost 1 1 0.15 4 1000 a01 ∧
      fin4BprCost x fin4E02 = bprLinkCost 1 1 0.15 4 1000 a02 ∧
      fin4BprCost x fin4E12 = bprLinkCost 0.5 1 0.15 4 1000 a12 ∧
      fin4BprCost x fin4E13 = bprLinkCost 1 1 0.15 4 1000 a13 ∧
      fin4BprCost x fin4E23 = bprLinkCost 1 1 0.15 4 1000 a23 ∧
      fin4BprCost x fin4E03 = bprLinkCost 4.15 1 0.15 4 1000 a03 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fin4BprCost_apply, h01]
    split_ifs with h1 h2
    · exfalso; revert h1; decide
    · exfalso; revert h2; decide
    · rfl
  · rw [fin4BprCost_apply, h02]
    split_ifs with h1 h2
    · exfalso; revert h1; decide
    · exfalso; revert h2; decide
    · rfl
  · rw [fin4BprCost_apply, h12]
    split_ifs with h1 h2
    · rfl
    · exfalso; revert h2; decide
    · exfalso; exact h1 ⟨rfl, rfl⟩
  · rw [fin4BprCost_apply, h13]
    split_ifs with h1 h2
    · exfalso; revert h1; decide
    · exfalso; revert h2; decide
    · rfl
  · rw [fin4BprCost_apply, h23]
    split_ifs with h1 h2
    · exfalso; revert h1; decide
    · exfalso; revert h2; decide
    · rfl
  · rw [fin4BprCost_apply, h03]
    split_ifs with h1 h2
    · exfalso; revert h1; decide
    · rfl
    · exfalso; exact h2 ⟨rfl, rfl⟩

/-- Exact link costs of `fin4BprCost fin4StarFlow` on all six links of `Fin4DetourHom`. -/
theorem fin4BprCost_star_eval :
    fin4BprCost fin4StarFlow fin4E01 = 1.3 ∧ fin4BprCost fin4StarFlow fin4E02 = 1.3 ∧
      fin4BprCost fin4StarFlow fin4E12 = 0.65 ∧ fin4BprCost fin4StarFlow fin4E13 = 1.3 ∧
      fin4BprCost fin4StarFlow fin4E23 = 1.3 ∧ fin4BprCost fin4StarFlow fin4E03 = 4.3 := by
  have h := fin4BprCost_eq_at
    (x := fin4StarFlow) (a01 := 1) (a02 := 1) (a12 := 0) (a13 := 1) (a23 := 1) (a03 := 0)
    (by simp [fin4StarFlow_apply]) (by simp [fin4StarFlow_apply])
    (by simp [fin4StarFlow_apply]) (by simp [fin4StarFlow_apply])
    (by simp [fin4StarFlow_apply]) (by simp [fin4StarFlow_apply])
  have h04 : (4 : ℝ) ≠ 0 := by norm_num
  simp only [bprLinkCost_eval_one, bprLinkCost_eval_zero _ _ _ _ _ h04] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [h.1]
  · linarith [h.2.1]
  · linarith [h.2.2.1]
  · linarith [h.2.2.2.1]
  · linarith [h.2.2.2.2.1]
  · linarith [h.2.2.2.2.2]

end Fin4Network

/-! ### Shortest paths, local detouredness, `(C2)`/`(C3)` pruning, and OD subquivers -/

section ShortestPathsAndPruning

private lemma potential_le_shortestPathCost {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ u v, Finite (Q u v)] {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {π : V → ℝ}
    (hπ : @Quiver.IsFeasiblePotential V ⟨Q⟩ ℝ _ _ (fun {_ _} e ↦ t e) π)
    {u v : V} (hreach : Nonempty (TauCeti.ArrowWalk Q u v)) :
    π v - π u ≤ TauCeti.shortestPathCost t u v := by
  let _ : Quiver V := ⟨Q⟩
  refine WithTop.coe_le_coe.mp ?_
  rw [TauCeti.coe_shortestPathCost_of_nonempty ht hreach, TauCeti.shortestPathCompletion_def]
  exact (TauCeti.isConservativeWeight_of_nonneg ht).le_shortestPathDist_iff.mpr fun p ↦
    WithTop.coe_le_coe.mpr (hπ.sub_le_addWeight p)

/-- Certificate of exact `TauCeti.shortestPathCost` on `Fin4DetourHom` from a feasible node
potential `π` and a witness walk `p` of matching cost. -/
theorem fin4_shortestPathCost_eq_of_potential {t : TauCeti.Assignment Fin4DetourHom ℝ}
    (ht : 0 ≤ t) {π : Fin 4 → ℝ}
    (hπ : @Quiver.IsFeasiblePotential (Fin 4) ⟨Fin4DetourHom⟩ ℝ _ _ (fun {_ _} e ↦ t e) π)
    {u v : Fin 4} (p : TauCeti.ArrowWalk Fin4DetourHom u v) (c : ℝ)
    (hp : TauCeti.walkCost t p = c) (hπc : π v - π u = c) :
    TauCeti.shortestPathCost t u v = c := by
  have hle : TauCeti.shortestPathCost t u v ≤ c := by
    rw [← hp]
    exact TauCeti.shortestPathCost_le_walkCost ht
      (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
      (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht e) p
  have hge : c ≤ TauCeti.shortestPathCost t u v := by
    rw [← hπc]; exact potential_le_shortestPathCost ht hπ ⟨p⟩
  exact le_antisymm hle hge

/-- Feasible node potential criterion on `Fin4DetourHom` from six link inequalities. -/
theorem fin4_isFeasiblePotential_of_vals {t : TauCeti.Assignment Fin4DetourHom ℝ}
    {π : Fin 4 → ℝ}
    (h01 : π 1 - π 0 ≤ t fin4E01) (h02 : π 2 - π 0 ≤ t fin4E02)
    (h12 : π 2 - π 1 ≤ t fin4E12) (h13 : π 3 - π 1 ≤ t fin4E13)
    (h23 : π 3 - π 2 ≤ t fin4E23) (h03 : π 3 - π 0 ≤ t fin4E03) :
    @Quiver.IsFeasiblePotential (Fin 4) ⟨Fin4DetourHom⟩ ℝ _ _ (fun {_ _} e ↦ t e) π := by
  intro u v e
  rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have he : (⟨Or.inl ⟨rfl, rfl⟩⟩ : Fin4DetourHom 0 1) = fin4E01 := Subsingleton.elim _ _
    rw [he]; exact h01
  · have he : (⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : Fin4DetourHom 0 2) = fin4E02 :=
      Subsingleton.elim _ _
    rw [he]; exact h02
  · have he : (⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ : Fin4DetourHom 1 2) = fin4E12 :=
      Subsingleton.elim _ _
    rw [he]; exact h12
  · have he : (⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩ : Fin4DetourHom 1 3) = fin4E13 :=
      Subsingleton.elim _ _
    rw [he]; exact h13
  · have he : (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 2 3) =
        fin4E23 := Subsingleton.elim _ _
    rw [he]; exact h23
  · have he : (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 0 3) =
        fin4E03 := Subsingleton.elim _ _
    rw [he]; exact h03

/-- Additive path-cost formulas for the four simple `0`–`3` paths in `Fin4DetourHom`. -/
theorem fin4_pathCost_03_formulas (t : TauCeti.Assignment Fin4DetourHom ℝ) :
    pathCost t fin4PathUpper = t fin4E01 + t fin4E13 ∧
      pathCost t fin4PathLower = t fin4E02 + t fin4E23 ∧
      pathCost t fin4PathDetour = t fin4E01 + t fin4E12 + t fin4E23 ∧
      pathCost t fin4PathDirect = t fin4E03 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pathCost_eq]; change TauCeti.walkCost t (((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons
      fin4E13) = _
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
  · rw [pathCost_eq]; change TauCeti.walkCost t (((TauCeti.ArrowWalk.nil 0).cons fin4E02).cons
      fin4E23) = _
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
  · rw [pathCost_eq]; change TauCeti.walkCost t ((((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons
      fin4E12).cons fin4E23) = _
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_cons,
      TauCeti.walkCost_nil, zero_add]
  · rw [pathCost_eq, fin4PathDirect, TauCeti.SimplePath.single_val, TauCeti.walkCost_cons,
      TauCeti.walkCost_nil, zero_add]

/-- Exact shortest-path costs under `fin4BprCost fin4StarFlow` for all six connected pairs. -/
theorem fin4_shortestPathCost_star_eq :
    let t := fin4BprCost fin4StarFlow
    TauCeti.shortestPathCost t 0 1 = 1.3 ∧ TauCeti.shortestPathCost t 0 2 = 1.3 ∧
      TauCeti.shortestPathCost t 1 2 = 0.65 ∧ TauCeti.shortestPathCost t 1 3 = 1.3 ∧
      TauCeti.shortestPathCost t 2 3 = 1.3 ∧ TauCeti.shortestPathCost t 0 3 = 2.6 := by
  intro t
  have ht : 0 ≤ t := fin4BprCost_nonneg fin4StarFlow_nonneg
  have hvals : t fin4E01 = 1.3 ∧ t fin4E02 = 1.3 ∧ t fin4E12 = 0.65 ∧
      t fin4E13 = 1.3 ∧ t fin4E23 = 1.3 ∧ t fin4E03 = 4.3 := fin4BprCost_star_eval
  have hπ0 := fin4_isFeasiblePotential_of_vals (t := t) (π := ![0, 1.3, 1.3, 2.6])
    (by change (1.3 : ℝ) - 0 ≤ t fin4E01; linarith [hvals.1])
    (by change (1.3 : ℝ) - 0 ≤ t fin4E02; linarith [hvals.2.1])
    (by change (1.3 : ℝ) - 1.3 ≤ t fin4E12; linarith [hvals.2.2.1])
    (by change (2.6 : ℝ) - 1.3 ≤ t fin4E13; linarith [hvals.2.2.2.1])
    (by change (2.6 : ℝ) - 1.3 ≤ t fin4E23; linarith [hvals.2.2.2.2.1])
    (by change (2.6 : ℝ) - 0 ≤ t fin4E03; linarith [hvals.2.2.2.2.2])
  have hπ1 := fin4_isFeasiblePotential_of_vals (t := t) (π := ![0, 0, 0.65, 1.3])
    (by change (0 : ℝ) - 0 ≤ t fin4E01; linarith [hvals.1])
    (by change (0.65 : ℝ) - 0 ≤ t fin4E02; linarith [hvals.2.1])
    (by change (0.65 : ℝ) - 0 ≤ t fin4E12; linarith [hvals.2.2.1])
    (by change (1.3 : ℝ) - 0 ≤ t fin4E13; linarith [hvals.2.2.2.1])
    (by change (1.3 : ℝ) - 0.65 ≤ t fin4E23; linarith [hvals.2.2.2.2.1])
    (by change (1.3 : ℝ) - 0 ≤ t fin4E03; linarith [hvals.2.2.2.2.2])
  have hπ2 := fin4_isFeasiblePotential_of_vals (t := t) (π := ![0, 0, 0, 1.3])
    (by change (0 : ℝ) - 0 ≤ t fin4E01; linarith [hvals.1])
    (by change (0 : ℝ) - 0 ≤ t fin4E02; linarith [hvals.2.1])
    (by change (0 : ℝ) - 0 ≤ t fin4E12; linarith [hvals.2.2.1])
    (by change (1.3 : ℝ) - 0 ≤ t fin4E13; linarith [hvals.2.2.2.1])
    (by change (1.3 : ℝ) - 0 ≤ t fin4E23; linarith [hvals.2.2.2.2.1])
    (by change (1.3 : ℝ) - 0 ≤ t fin4E03; linarith [hvals.2.2.2.2.2])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fin4_shortestPathCost_eq_of_potential ht hπ0 ((TauCeti.ArrowWalk.nil 0).cons fin4E01) 1.3
      (by rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; exact hvals.1) (by norm_num)
  · exact fin4_shortestPathCost_eq_of_potential ht hπ0 ((TauCeti.ArrowWalk.nil 0).cons fin4E02) 1.3
      (by rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; exact hvals.2.1)
      (by norm_num)
  · exact fin4_shortestPathCost_eq_of_potential ht hπ1 ((TauCeti.ArrowWalk.nil 1).cons fin4E12) 0.65
      (by rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; exact hvals.2.2.1)
      (by norm_num)
  · exact fin4_shortestPathCost_eq_of_potential ht hπ1 ((TauCeti.ArrowWalk.nil 1).cons fin4E13) 1.3
      (by rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; exact hvals.2.2.2.1)
      (by norm_num)
  · exact fin4_shortestPathCost_eq_of_potential ht hπ2 ((TauCeti.ArrowWalk.nil 2).cons fin4E23) 1.3
      (by rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; exact hvals.2.2.2.2.1)
      (by norm_num)
  · exact fin4_shortestPathCost_eq_of_potential ht hπ0 fin4PathUpper.1 2.6
      (by rw [← pathCost_eq, (fin4_pathCost_03_formulas t).1]; linarith [hvals.1, hvals.2.2.2.1])
      (by norm_num)

/-- Exact path costs of the four simple `0`–`3` paths under `fin4BprCost fin4StarFlow`. -/
theorem fin4_pathCost_star_eq :
    let t := fin4BprCost fin4StarFlow
    pathCost t fin4PathUpper = 2.6 ∧ pathCost t fin4PathLower = 2.6 ∧
      pathCost t fin4PathDetour = 3.25 ∧ pathCost t fin4PathDirect = 4.3 := by
  intro t
  have hvals : t fin4E01 = 1.3 ∧ t fin4E02 = 1.3 ∧ t fin4E12 = 0.65 ∧
      t fin4E13 = 1.3 ∧ t fin4E23 = 1.3 ∧ t fin4E03 = 4.3 := fin4BprCost_star_eval
  have hf := fin4_pathCost_03_formulas t
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hf.1, hvals.1, hvals.2.2.2.1]
  · linarith [hf.2.1, hvals.2.1, hvals.2.2.2.2.1]
  · linarith [hf.2.2.1, hvals.1, hvals.2.2.1, hvals.2.2.2.2.1]
  · exact hf.2.2.2.trans hvals.2.2.2.2.2

private lemma fin4_walkDetouredness_prefix012_star :
    let t := fin4BprCost fin4StarFlow
    walkDetouredness t (((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12) = 1 / 2 := by
  intro t
  have hvals : t fin4E01 = 1.3 ∧ t fin4E02 = 1.3 ∧ t fin4E12 = 0.65 ∧
      t fin4E13 = 1.3 ∧ t fin4E23 = 1.3 ∧ t fin4E03 = 4.3 := fin4BprCost_star_eval
  have hd := fin4_shortestPathCost_star_eq
  have dr01 : detourRatio t ((TauCeti.ArrowWalk.nil 0).cons fin4E01) = 0 := by
    rw [detourRatio_def, hd.1]; dsimp only
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, hvals.1]; norm_num
  have dr12 : detourRatio t ((TauCeti.ArrowWalk.nil 1).cons fin4E12) = 0 := by
    rw [detourRatio_def, hd.2.2.1]; dsimp only
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, hvals.2.2.1]; norm_num
  have dr02 : detourRatio t (((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12) = 1 / 2 := by
    rw [detourRatio_def, hd.2.1]; dsimp only
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, hvals.1,
      hvals.2.2.1]; norm_num
  rw [walkDetouredness_def]; dsimp only
  rw [nonemptySubwalks_cons, nonemptySubwalks_cons, nonemptySubwalks_nil, walkSuffixes_cons,
    walkSuffixes_nil]
  simp only [List.nil_append, List.map_cons, List.map_nil, List.singleton_append,
    List.foldl_cons, List.foldl_nil]
  rw [dr01, dr12, dr02]
  norm_num

/-- Exact local detouredness `φ_k` under `fin4BprCost fin4StarFlow`: `0` on `fin4PathUpper` and
`fin4PathLower`, and strictly positive `1 / 2` on `fin4PathDetour`. -/
theorem fin4_localDetouredness_star_eq :
    let t := fin4BprCost fin4StarFlow
    localDetouredness t fin4PathUpper = 0 ∧ localDetouredness t fin4PathLower = 0 ∧
      localDetouredness t fin4PathDetour = 1 / 2 ∧
      0 < localDetouredness t fin4PathDetour := by
  intro t
  have ht : 0 ≤ t := fin4BprCost_nonneg fin4StarFlow_nonneg
  have hvals : t fin4E01 = 1.3 ∧ t fin4E02 = 1.3 ∧ t fin4E12 = 0.65 ∧
      t fin4E13 = 1.3 ∧ t fin4E23 = 1.3 ∧ t fin4E03 = 4.3 := fin4BprCost_star_eval
  have hd := fin4_shortestPathCost_star_eq
  have hcost := fin4_pathCost_star_eq
  have hup := localDetouredness_eq_zero_of_eq_shortestPathCost ht fin4PathUpper
    (hcost.1.trans hd.2.2.2.2.2.symm)
  have hlo := localDetouredness_eq_zero_of_eq_shortestPathCost ht fin4PathLower
    (hcost.2.1.trans hd.2.2.2.2.2.symm)
  have hdet : localDetouredness t fin4PathDetour = 1 / 2 := by
    have dr23 : detourRatio t ((TauCeti.ArrowWalk.nil 2).cons fin4E23) = 0 := by
      rw [detourRatio_def, hd.2.2.2.2.1]; dsimp only
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, hvals.2.2.2.2.1]; norm_num
    have dr13 : detourRatio t (((TauCeti.ArrowWalk.nil 1).cons fin4E12).cons fin4E23) = 1 / 2 := by
      rw [detourRatio_def, hd.2.2.2.1]; dsimp only
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add,
        hvals.2.2.1, hvals.2.2.2.2.1]; norm_num
    have dr03 : detourRatio t fin4PathDetour.1 = 1 / 4 := by
      rw [detourRatio_def, hd.2.2.2.2.2]; dsimp only
      rw [← pathCost_eq t fin4PathDetour, hcost.2.2.1]; norm_num
    rw [localDetouredness_eq]
    change walkDetouredness t ((((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12).cons
      fin4E23) = 1 / 2
    rw [walkDetouredness_cons, fin4_walkDetouredness_prefix012_star, walkSuffixes_cons,
      walkSuffixes_cons, walkSuffixes_nil]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    change max (1 / 2 : ℝ) (max (max (max 0 (detourRatio t ((TauCeti.ArrowWalk.nil 2).cons
      fin4E23))) (detourRatio t (((TauCeti.ArrowWalk.nil 1).cons fin4E12).cons fin4E23)))
      (detourRatio t fin4PathDetour.1)) = 1 / 2
    rw [dr23, dr13, dr03]; norm_num
  exact ⟨hup, hlo, hdet, by rw [hdet]; norm_num⟩

/-- Bundled positivity, shortest-path cost, path costs, and local detouredness under
`fin4BprCost fin4StarFlow`. -/
theorem fin4_star_bundle :
    let t := fin4BprCost fin4StarFlow
    0 ≤ t ∧ (∀ u v (e : Fin4DetourHom u v), 0 < t e) ∧
      TauCeti.shortestPathCost t 0 3 = 2.6 ∧
      (pathCost t fin4PathUpper = 2.6 ∧ pathCost t fin4PathLower = 2.6 ∧
        pathCost t fin4PathDetour = 3.25 ∧ pathCost t fin4PathDirect = 4.3) ∧
      (localDetouredness t fin4PathUpper = 0 ∧ localDetouredness t fin4PathLower = 0 ∧
        localDetouredness t fin4PathDetour = 1 / 2) :=
  ⟨fin4BprCost_nonneg fin4StarFlow_nonneg, fin4BprCost_pos fin4StarFlow_nonneg,
    fin4_shortestPathCost_star_eq.2.2.2.2.2, fin4_pathCost_star_eq,
    fin4_localDetouredness_star_eq.1, fin4_localDetouredness_star_eq.2.1,
    fin4_localDetouredness_star_eq.2.2.1⟩

private lemma fin4_choiceSet_star_04 :
    choiceSet 0.2 0.2 1.6 0.4 (fin4BprCost fin4StarFlow) 0 3 =
      ({fin4PathUpper, fin4PathLower} : Finset (TauCeti.SimplePath Fin4DetourHom 0 3)) := by
  obtain ⟨_, _, hd03, hcost, hdet⟩ := fin4_star_bundle
  have hne := fin4_paths_ne
  ext k
  rw [mem_choiceSet_iff_bounds (by norm_num) (by norm_num), Finset.mem_insert,
    Finset.mem_singleton]
  rcases fin4_simplePath_03_cases k with rfl | rfl | rfl | rfl
  · exact ⟨fun hk ↦ by rw [hcost.2.2.2, hd03] at hk; norm_num at hk,
      fun h ↦ h.elim (absurd · hne.1) (absurd · hne.2.1)⟩
  · simp only [true_or, iff_true]; rw [hcost.1, hd03, hdet.1]; norm_num
  · simp only [or_true, iff_true]; rw [hcost.2.1, hd03, hdet.2.1]; norm_num
  · exact ⟨fun hk ↦ by rw [hdet.2.2] at hk; norm_num at hk,
      fun h ↦ h.elim (absurd · hne.2.2.2.2.1.symm) (absurd · hne.2.2.2.2.2.symm)⟩

private lemma fin4_choiceSet_star_06 :
    choiceSet 0.2 0.2 1.6 0.6 (fin4BprCost fin4StarFlow) 0 3 =
      ({fin4PathUpper, fin4PathLower, fin4PathDetour} :
        Finset (TauCeti.SimplePath Fin4DetourHom 0 3)) := by
  obtain ⟨_, _, hd03, hcost, hdet⟩ := fin4_star_bundle
  have hne := fin4_paths_ne
  ext k
  rw [mem_choiceSet_iff_bounds (by norm_num) (by norm_num), Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton]
  rcases fin4_simplePath_03_cases k with rfl | rfl | rfl | rfl
  · exact ⟨fun hk ↦ by rw [hcost.2.2.2, hd03] at hk; norm_num at hk,
      fun h ↦ by rcases h with h | h | h <;> simp [hne.1, hne.2.1, hne.2.2.1] at h⟩
  · simp only [true_or, iff_true]; rw [hcost.1, hd03, hdet.1]; norm_num
  · simp only [or_true, true_or, iff_true]; rw [hcost.2.1, hd03, hdet.2.1]; norm_num
  · simp only [or_true, iff_true]; rw [hcost.2.2.1, hd03, hdet.2.2]; norm_num

/-- Joint intended-domain parameter validity, `(C2)`/`(C3)` pruning separation, strict inclusion
`choiceSet ⊂ costBoundedChoiceSet`, and strict `γ`-monotonicity on `Fin4DetourHom`. -/
theorem fin4_pruning_and_choiceSet_separation :
    let t := fin4BprCost fin4StarFlow
    let p012 : TauCeti.ArrowWalk Fin4DetourHom 0 2 :=
      ((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12
    (0 < (0.2 : ℝ) ∧ 1 < (1.6 : ℝ) ∧ 0 < (0.4 : ℝ) ∧ 0 < (0.6 : ℝ) ∧
        fin4Origin 0 ≠ fin4Dest 0 ∧ 0 < fin4Demand 0 ∧
        ∀ u v (e : Fin4DetourHom u v), 0 < t e) ∧
      pruneCostBound 1.6 t 3 ((TauCeti.ArrowWalk.nil 0).cons fin4E03) ∧
      ¬ pruneCostBound 1.6 t 3 p012 ∧
      pruneDetourThreshold 0.4 t p012 ∧
      ¬ pruneDetourThreshold 0.6 t p012 ∧
      fin4PathDetour ∈ costBoundedChoiceSet 1.6 t 0 3 ∧
      fin4PathDetour ∉ choiceSet 0.2 0.2 1.6 0.4 t 0 3 ∧
      fin4PathDirect ∉ costBoundedChoiceSet 1.6 t 0 3 ∧
      choiceSet 0.2 0.2 1.6 0.4 t 0 3 ⊂ costBoundedChoiceSet 1.6 t 0 3 ∧
      choiceSet 0.2 0.2 1.6 0.4 t 0 3 =
        ({fin4PathUpper, fin4PathLower} : Finset (TauCeti.SimplePath Fin4DetourHom 0 3)) ∧
      choiceSet 0.2 0.2 1.6 0.6 t 0 3 =
        ({fin4PathUpper, fin4PathLower, fin4PathDetour} :
          Finset (TauCeti.SimplePath Fin4DetourHom 0 3)) ∧
      totalChoiceSetSize 0.2 0.2 1.6 0.4 t fin4Origin fin4Dest <
        totalChoiceSetSize 0.2 0.2 1.6 0.6 t fin4Origin fin4Dest := by
  classical
  intro t p012
  obtain ⟨ht, hpos, hd03, hcost, hdet⟩ := fin4_star_bundle
  have hvals := fin4BprCost_star_eval
  have hne := fin4_paths_ne
  have hdet_cb : fin4PathDetour ∈ costBoundedChoiceSet 1.6 t 0 3 := by
    rw [mem_costBoundedChoiceSet_iff, hcost.2.2.1, hd03]; norm_num
  have hdet_not_04 : fin4PathDetour ∉ choiceSet 0.2 0.2 1.6 0.4 t 0 3 := by
    rw [mem_choiceSet_iff_bounds (by norm_num) (by norm_num), hdet.2.2]; norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    by rw [fin4Demand_apply]; norm_num, hpos⟩, ?_, ?_, ?_, ?_, hdet_cb, hdet_not_04, ?_, ?_,
    fin4_choiceSet_star_04, fin4_choiceSet_star_06, ?_⟩
  · rw [pruneCostBound_dest_iff _ ht, hd03, TauCeti.walkCost_cons, TauCeti.walkCost_nil,
      zero_add, hvals.2.2.2.2.2]; norm_num
  · rw [pruneCostBound_iff_of_nonempty _ ht 3 ⟨(TauCeti.ArrowWalk.nil 2).cons fin4E23⟩,
      hd03, fin4_shortestPathCost_star_eq.2.2.2.2.1, TauCeti.walkCost_cons, TauCeti.walkCost_cons,
      TauCeti.walkCost_nil, zero_add, hvals.1, hvals.2.2.1]; norm_num
  · rw [pruneDetourThreshold_iff, fin4_walkDetouredness_prefix012_star]; norm_num
  · rw [pruneDetourThreshold_iff, fin4_walkDetouredness_prefix012_star]; norm_num
  · rw [mem_costBoundedChoiceSet_iff, hcost.2.2.2, hd03]; norm_num
  · exact Finset.ssubset_iff_subset_ne.mpr
      ⟨choiceSet_subset_costBoundedChoiceSet (by norm_num) (by norm_num) 1.6 0.4 t 0 3,
        fun heq ↦ hdet_not_04 (heq ▸ hdet_cb)⟩
  · rw [totalChoiceSetSize_def, totalChoiceSetSize_def, Fin.sum_univ_one, Fin.sum_univ_one]
    change (choiceSet 0.2 0.2 1.6 0.4 t 0 3).card < (choiceSet 0.2 0.2 1.6 0.6 t 0 3).card
    rw [fin4_choiceSet_star_04, fin4_choiceSet_star_06, Finset.card_pair hne.2.2.2.1,
      Finset.card_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.card_pair hne.2.2.2.2.2]; omega

/-- Section 4 OD-node path restriction (`odSubquiver`) on `Fin4DetourHom` under
`fin4BprCost fin4StarFlow`: restricting interior OD node `1` preserves `shortestPathCost = 2.6`
via `fin4PathLower`, while forbidding all interior vertices `{0, 1, 2, 3}` raises it to `4.3`. -/
theorem fin4_odSubquiver_separation :
    let t := fin4BprCost fin4StarFlow
    let od1 : Set (Fin 4) := {0, 1, 3}
    let odAll : Set (Fin 4) := {0, 1, 2, 3}
    TauCeti.shortestPathCost (odSubquiver.costRestrict od1 0 3 t) 0 3 =
        TauCeti.shortestPathCost t 0 3 ∧
      (¬ ∃ k' : TauCeti.SimplePath (odSubquiver Fin4DetourHom od1 0 3) 0 3,
        (odSubquiver.simplePathODEquiv Fin4DetourHom od1 0 3 k').1 = fin4PathUpper) ∧
      TauCeti.shortestPathCost t 0 3 <
        TauCeti.shortestPathCost (odSubquiver.costRestrict odAll 0 3 t) 0 3 ∧
      TauCeti.shortestPathCost (odSubquiver.costRestrict odAll 0 3 t) 0 3 = 4.3 := by
  intro t od1 odAll
  obtain ⟨ht, _, hd03, hcost, _⟩ := fin4_star_bundle
  have hod1 : TauCeti.shortestPathCost (odSubquiver.costRestrict od1 0 3 t) 0 3 =
      TauCeti.shortestPathCost t 0 3 := by
    refine odSubquiver.shortestPathCost_costRestrict_eq_of_exists_shortestPath ht fin4PathLower
      (hcost.2.1.trans hd03.symm) fun v hv h0 h3 hmem ↦ ?_
    have hvc : v = 0 ∨ v = 2 ∨ v = 3 := by
      simpa [fin4PathLower, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_nil] using hv
    rcases hvc with rfl | rfl | rfl <;> [exact h0 rfl; simp [od1] at hmem; exact h3 rfl]
  have hno_up : ¬ ∃ k' : TauCeti.SimplePath (odSubquiver Fin4DetourHom od1 0 3) 0 3,
      (odSubquiver.simplePathODEquiv Fin4DetourHom od1 0 3 k').1 = fin4PathUpper := by
    rintro ⟨k', hk'⟩
    have hspec := (odSubquiver.simplePathODEquiv Fin4DetourHom od1 0 3 k').2 (1 : Fin 4)
    rw [hk'] at hspec
    exact hspec (by simp [fin4PathUpper]) (by decide) (by decide) (by simp [od1])
  have huniq : ∀ k' : TauCeti.SimplePath (odSubquiver Fin4DetourHom odAll 0 3) 0 3,
      (odSubquiver.simplePathODEquiv Fin4DetourHom odAll 0 3 k').1 = fin4PathDirect := by
    intro k'
    have hs := (odSubquiver.simplePathODEquiv Fin4DetourHom odAll 0 3 k').2
    rcases fin4_simplePath_03_cases
      (odSubquiver.simplePathODEquiv Fin4DetourHom odAll 0 3 k').1 with h | h | h | h
    · exact h
    · exact absurd (by simp [fin4PathUpper])
        (fun hm ↦ hs 1 (h ▸ hm) (by decide) (by decide) (by simp [odAll]))
    · exact absurd (by simp [fin4PathLower])
        (fun hm ↦ hs 2 (h ▸ hm) (by decide) (by decide) (by simp [odAll]))
    · exact absurd (by simp [fin4PathDetour])
        (fun hm ↦ hs 1 (h ▸ hm) (by decide) (by decide) (by simp [odAll]))
  have hreach : Nonempty (TauCeti.ArrowWalk (odSubquiver Fin4DetourHom odAll 0 3) 0 3) := by
    let k0 : {k : TauCeti.SimplePath Fin4DetourHom 0 3 //
        ∀ v ∈ k.1.vertices, v ≠ 0 → v ≠ 3 → v ∉ odAll} :=
      ⟨fin4PathDirect, fun v hv h0 h3 _ ↦ by
        have hvc : v = 0 ∨ v = 3 := by
          simpa [fin4PathDirect, TauCeti.SimplePath.single_val,
            TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil] using hv
        rcases hvc with rfl | rfl <;> contradiction⟩
    exact ⟨((odSubquiver.simplePathODEquiv Fin4DetourHom odAll 0 3).symm k0).1⟩
  rcases (odSubquiver.isLeast_shortestPathCost_costRestrict ht hreach).1 with ⟨km, hkm, hk_c⟩
  have hk_eq : km = fin4PathDirect := by
    simpa using huniq ((odSubquiver.simplePathODEquiv Fin4DetourHom odAll 0 3).symm ⟨km, hkm⟩)
  have hall : TauCeti.shortestPathCost (odSubquiver.costRestrict odAll 0 3 t) 0 3 = 4.3 := by
    rw [← hk_c, hk_eq, hcost.2.2.2]
  exact ⟨hod1, hno_up, by rw [hall, hd03]; norm_num, hall⟩

end ShortestPathsAndPruning

end Papers.arxiv_2610_29151
