module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14540.HDiagram

/-!
# Rhombi, Finite Paths, and Infinite Blue Paths in `h`-Diagrams

This module formalizes the rhombus exchange property, finite blue/red/alternating path
combinatorics, and the canonical bijection between level-$0$-rooted infinite blue paths and
points of `X` from Joan Claramunt, *Combinatorial approximations of dynamical systems: a separated
graph approach* (`arXiv:2603.14540v1`), Section 3 (lines 1253–1287) and Section 4.2 (line 1876).

## Main declarations

* `Papers.arxiv_2603_14540.IsRhombus`,
  `Papers.arxiv_2603_14540.existsUnique_red_rhombus_of_blue_twoPath`,
  `Papers.arxiv_2603_14540.existsUnique_blue_rhombus_of_red_twoPath`: rhombi and unique blue/red
  $2$-path exchange at arbitrary parity.
* `Papers.arxiv_2603_14540.IsBluePath`, `Papers.arxiv_2603_14540.IsRedPath`,
  `Papers.arxiv_2603_14540.IsAlternatingPath`, `Papers.arxiv_2603_14540.redEdgeCount`,
  `Papers.arxiv_2603_14540.exists_bluePath_iff`,
  `Papers.arxiv_2603_14540.existsUnique_bluePath_of_le`,
  `Papers.arxiv_2603_14540.part_le_zpow_of_isAlternatingPath`: finite blue, red, and alternating
  path combinatorics.
* `Papers.arxiv_2603_14540.IsBlueInfPath`, `Papers.arxiv_2603_14540.blueInfPathLimit`,
  `Papers.arxiv_2603_14540.pointToBlueInfPath`,
  `Papers.arxiv_2603_14540.rootedBlueInfPathEquiv`,
  `Papers.arxiv_2603_14540.exists_boolNot_hDiagram_witness`: infinite blue paths, bijection with
  points of `X`, and a non-vacuous two-block witness on `Bool`.

## Source correspondence

* `sep_graphs_dynam_syst.tex`, Section 3 and Section 4.2:
  - `\label{observations-1}` (2) and `\label{figure-romb}`: `IsRhombus`,
    `existsUnique_red_rhombus_of_blue_twoPath`, `existsUnique_blue_rhombus_of_red_twoPath`.
  - Infinite blue paths and points of `X`: `IsBlueInfPath`, `blueInfPathLimit`,
    `pointToBlueInfPath`, `rootedBlueInfPathEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14540

open Function Set TopologicalSpace
open TauCeti.Quiver (TotalPath)
open scoped Finset

universe u

/-! ### 1. Rhombus exchange at arbitrary parity -/

section Rhombi
variable {X : Type u} [TopologicalSpace X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

/-- A quadruple of edges `(e₀, e₁; f₀, f₁)` forms a *rhombus* when `e₀, e₁` are blue, `f₀, f₁`
are red, $r(e_1) = s(e_0)$, $r(f_1) = s(f_0)$, $r(e_0) = r(f_0)$, and $s(e_1) = s(f_1)$. -/
def IsRhombus (e₀ e₁ f₀ f₁ : Quiver.Total (HDiagramVertex h P)) : Prop :=
  e₀.hom.color = .blue ∧ e₁.hom.color = .blue ∧ f₀.hom.color = .red ∧ f₁.hom.color = .red ∧
    e₁.right = e₀.left ∧ f₁.right = f₀.left ∧ e₀.right = f₀.right ∧ e₁.left = f₁.left

theorem isRhombus_def (e₀ e₁ f₀ f₁ : Quiver.Total (HDiagramVertex h P)) :
    IsRhombus e₀ e₁ f₀ f₁ =
      (e₀.hom.color = .blue ∧ e₁.hom.color = .blue ∧ f₀.hom.color = .red ∧
        f₁.hom.color = .red ∧ e₁.right = e₀.left ∧ f₁.right = f₀.left ∧
        e₀.right = f₀.right ∧ e₁.left = f₁.left) := by rfl

@[grind =] theorem isRhombus_iff {e₀ e₁ f₀ f₁ : Quiver.Total (HDiagramVertex h P)} :
    IsRhombus e₀ e₁ f₀ f₁ ↔
      e₀.hom.color = .blue ∧ e₁.hom.color = .blue ∧ f₀.hom.color = .red ∧
        f₁.hom.color = .red ∧ e₁.right = e₀.left ∧ f₁.right = f₀.left ∧
        e₀.right = f₀.right ∧ e₁.left = f₁.left := Iff.rfl

private theorem le_of_two_red_edges {g₀ g₁ : Quiver.Total (HDiagramVertex h P)}
    (hg₀ : g₀.hom.color = .red) (hg₁ : g₁.hom.color = .red) (hcomp : g₁.right = g₀.left) :
    g₁.left.part ≤ g₀.right.part := by
  have h1 := g₁.hom.le_target_of_red hg₁; have h0 := g₀.hom.le_target_of_red hg₀
  have hlvl : g₁.right.level = g₀.right.level + 1 := by rw [hcomp, g₀.hom.level_eq]
  rw [hlvl] at h1; rw [← hcomp] at h0
  have hle := h1.trans (clopensOrderIso (h ^ ((-1 : ℤ) ^ (g₀.right.level + 1))) |>.monotone h0)
  rw [clopensOrderIso_zpow, clopensOrderIso_zpow] at hle
  have hmul : ((clopensOrderIso h) ^ ((-1 : ℤ) ^ (g₀.right.level + 1)))
      (((clopensOrderIso h) ^ ((-1 : ℤ) ^ g₀.right.level)) g₀.right.part) =
      ((clopensOrderIso h) ^ (((-1 : ℤ) ^ (g₀.right.level + 1)) +
        ((-1 : ℤ) ^ g₀.right.level))) g₀.right.part := by rw [zpow_add]; rfl
  have hexp : (-1 : ℤ) ^ (g₀.right.level + 1) + (-1 : ℤ) ^ g₀.right.level = 0 := by
    rw [pow_succ]; ring
  rw [hmul, hexp, zpow_zero] at hle; exact hle

private theorem vertex_eq_of_shared_lower {u v₁ v₂ : HDiagramVertex h P}
    (hlvl : v₁.level = v₂.level) (hle₁ : u.part ≤ v₁.part) (hle₂ : u.part ≤ v₂.part) :
    v₁ = v₂ := by
  obtain ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts u.part_mem
  exact HDiagramVertex.ext hlvl
    (Clopens.eq_of_mem_parts v₁.part_mem (hlvl ▸ v₂.part_mem) (hle₁ hx) (hle₂ hx))

/-- Every composable blue $2$-path `(e₀, e₁)` completes uniquely to a rhombus `(e₀, e₁; f₀, f₁)`
at both even and odd levels. -/
theorem existsUnique_red_rhombus_of_blue_twoPath
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {e₀ e₁ : Quiver.Total (HDiagramVertex h P)}
    (he₀ : e₀.hom.color = .blue) (he₁ : e₁.hom.color = .blue) (hcomp : e₁.right = e₀.left) :
    ∃! p : Quiver.Total (HDiagramVertex h P) × Quiver.Total (HDiagramVertex h P),
      IsRhombus e₀ e₁ p.1 p.2 := by
  have hw1 : 1 ≤ e₁.left.level := by have := e₁.hom.level_eq; omega
  let f₁ := uniqueRedOutgoing hdyn hw1
  have hm1 : 1 ≤ f₁.right.level := by
    have h1 := e₁.hom.level_eq; have h0 := e₀.hom.level_eq
    rw [hcomp] at h1; rw [uniqueRedOutgoing_right_level]; omega
  let f₀ := uniqueRedOutgoing hdyn hm1
  have hcomp_f : f₁.right = f₀.left := (uniqueRedOutgoing_left hdyn hm1).symm
  have hleft_eq : e₁.left = f₁.left := (uniqueRedOutgoing_left hdyn hw1).symm
  have hright_eq : e₀.right = f₀.right := vertex_eq_of_shared_lower
    (by
      have h1 := e₁.hom.level_eq; have h0 := e₀.hom.level_eq; rw [hcomp] at h1
      change e₀.right.level = f₀.right.level
      rw [uniqueRedOutgoing_right_level, uniqueRedOutgoing_right_level]; omega)
    ((e₁.hom.le_part_of_blue he₁).trans (hcomp ▸ e₀.hom.le_part_of_blue he₀))
    (hleft_eq ▸ le_of_two_red_edges (g₀ := f₀) (g₁ := f₁)
      (uniqueRedOutgoing_color hdyn hm1) (uniqueRedOutgoing_color hdyn hw1) hcomp_f)
  refine ⟨(f₀, f₁), ⟨he₀, he₁, uniqueRedOutgoing_color hdyn hm1,
    uniqueRedOutgoing_color hdyn hw1, hcomp, hcomp_f, hright_eq, hleft_eq⟩, ?_⟩
  rintro ⟨f₀', f₁'⟩ ⟨-, -, hf₀', hf₁', -, hcomp', -, hl'⟩
  have h1 : f₁' = f₁ := eq_uniqueRedOutgoing_of_red hdyn hw1 hl'.symm hf₁'
  exact Prod.ext
    (eq_uniqueRedOutgoing_of_red hdyn hm1 (hcomp'.symm.trans (congrArg Quiver.Total.right h1)) hf₀')
    h1

/-- Every composable red $2$-path `(f₀, f₁)` completes uniquely to a rhombus `(e₀, e₁; f₀, f₁)`
at both even and odd levels. -/
theorem existsUnique_blue_rhombus_of_red_twoPath (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    {f₀ f₁ : Quiver.Total (HDiagramVertex h P)}
    (hf₀ : f₀.hom.color = .red) (hf₁ : f₁.hom.color = .red) (hcomp : f₁.right = f₀.left) :
    ∃! p : Quiver.Total (HDiagramVertex h P) × Quiver.Total (HDiagramVertex h P),
      IsRhombus p.1 p.2 f₀ f₁ := by
  have hw1 : 1 ≤ f₁.left.level := by have := f₁.hom.level_eq; omega
  let e₁ := uniqueBlueOutgoing hstep hw1
  have hm1 : 1 ≤ e₁.right.level := by
    have h1 := f₁.hom.level_eq; have h0 := f₀.hom.level_eq
    rw [hcomp] at h1; rw [uniqueBlueOutgoing_right_level]; omega
  let e₀ := uniqueBlueOutgoing hstep hm1
  have hcomp_e : e₁.right = e₀.left := (uniqueBlueOutgoing_left hstep hm1).symm
  have hleft_eq : e₁.left = f₁.left := uniqueBlueOutgoing_left hstep hw1
  have hright_eq : e₀.right = f₀.right := vertex_eq_of_shared_lower
    (by
      have h1 := f₁.hom.level_eq; have h0 := f₀.hom.level_eq; rw [hcomp] at h1
      change e₀.right.level = f₀.right.level
      rw [uniqueBlueOutgoing_right_level, uniqueBlueOutgoing_right_level]; omega)
    ((le_uniqueBlueOutgoing_right_part hstep hw1).trans
      (le_uniqueBlueOutgoing_right_part hstep hm1))
    (le_of_two_red_edges hf₀ hf₁ hcomp)
  refine ⟨(e₀, e₁), ⟨uniqueBlueOutgoing_color hstep hm1,
    uniqueBlueOutgoing_color hstep hw1, hf₀, hf₁, hcomp_e, hcomp, hright_eq, hleft_eq⟩, ?_⟩
  rintro ⟨e₀', e₁'⟩ ⟨he₀', he₁', -, -, hcomp', -, -, hl'⟩
  have h1 : e₁' = e₁ := eq_uniqueBlueOutgoing_of_blue hstep hw1 hl' he₁'
  exact Prod.ext
    (eq_uniqueBlueOutgoing_of_blue hstep hm1
      (hcomp'.symm.trans (congrArg Quiver.Total.right h1)) he₀') h1

end Rhombi

/-! ### 2. Finite blue, red, and alternating path combinatorics -/

section FinitePaths
variable {X : Type u} [TopologicalSpace X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

/-- Along any finite path `p : Quiver.Path w v` in the $h$-diagram, `v.level + p.length = w.level`.
-/
theorem level_add_length_path {w v : HDiagramVertex h P} (p : Quiver.Path w v) :
    v.level + p.length = w.level := by
  induction p with
  | nil => simp
  | cons _ e ih =>
    rw [Quiver.Path.length_cons, ← Nat.add_assoc, Nat.add_right_comm, ← e.level_eq, ih]

/-- Along any bundled finite path `μ : TotalPath (HDiagramVertex h P)`,
`μ.2.1.level + μ.2.2.length = μ.1.level`. -/
theorem level_add_length_totalPath (μ : TotalPath (HDiagramVertex h P)) :
    μ.2.1.level + μ.2.2.length = μ.1.level := level_add_length_path μ.2.2

/-- If `w` is reachable from `v` (`Quiver.Reachable w v`), then `v.level ≤ w.level`. -/
theorem level_le_of_reachable {w v : HDiagramVertex h P} (hr : Quiver.Reachable w v) :
    v.level ≤ w.level := by obtain ⟨p⟩ := hr; have hp := level_add_length_path p; omega

/-- Reachable vertices at the same level in the $h$-diagram are equal. -/
theorem eq_of_reachable_of_level_eq {w v : HDiagramVertex h P} (hr : Quiver.Reachable w v)
    (hl : v.level = w.level) : w = v := by
  obtain ⟨p⟩ := hr; have hp := level_add_length_path p; exact p.eq_of_length_zero (by omega)

/-- Predicate asserting that every edge of a finite path `μ` is blue. -/
def IsBluePath (μ : TotalPath (HDiagramVertex h P)) : Prop :=
  ∀ g ∈ totalPathIncomingEdgeList μ, g.hom.color = .blue

theorem isBluePath_def (μ : TotalPath (HDiagramVertex h P)) :
    IsBluePath μ = (∀ g ∈ totalPathIncomingEdgeList μ, g.hom.color = .blue) := by rfl

@[grind =] theorem isBluePath_iff {μ : TotalPath (HDiagramVertex h P)} :
    IsBluePath μ ↔ ∀ g ∈ totalPathIncomingEdgeList μ, g.hom.color = .blue := Iff.rfl

@[simp] theorem isBluePath_nil (v : HDiagramVertex h P) : IsBluePath (TotalPath.nil v) := by
  simp [isBluePath_def]

@[simp] theorem isBluePath_ofHom {w v : HDiagramVertex h P} (e : w ⟶ v) :
    IsBluePath (TotalPath.ofHom e) ↔ e.color = .blue := by simp [isBluePath_def]

/-- Appending an arrow `e` preserves `IsBluePath` iff the prefix is blue and `e.color = .blue`.
-/
theorem isBluePath_cons {w u v : HDiagramVertex h P} (q : Quiver.Path w u) (e : u ⟶ v) :
    IsBluePath (⟨w, v, q.cons e⟩ : TotalPath (HDiagramVertex h P)) ↔
      IsBluePath ⟨w, u, q⟩ ∧ e.color = .blue := by
  simp only [isBluePath_iff, totalPathIncomingEdgeList_mk, Quiver.Path.toTotalList_cons,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.mem_cons,
    forall_eq_or_imp, and_comm]

/-- Concatenation `x.mul? y = some z` is a blue path iff both `x` and `y` are blue paths. -/
theorem isBluePath_mul? {x y z : TotalPath (HDiagramVertex h P)} (hxy : x.mul? y = some z) :
    IsBluePath z ↔ IsBluePath x ∧ IsBluePath y := by
  simp only [isBluePath_iff, totalPathIncomingEdgeList_mul? hxy, List.mem_append]
  exact ⟨fun hz ↦ ⟨fun g hg ↦ hz g (Or.inl hg), fun g hg ↦ hz g (Or.inr hg)⟩,
    fun ⟨hx, hy⟩ g hg ↦ hg.elim (hx g) (hy g)⟩

/-- Any subpath of a blue path is a blue path. -/
theorem isBluePath_of_isSubpath {r μ : TotalPath (HDiagramVertex h P)}
    (hr : TotalPath.IsSubpath r μ) (hμ : IsBluePath μ) : IsBluePath r := by
  intro g hg
  have hinf := TotalPath.toTotalList_isInfix_of_isSubpath hr
  rw [totalPathIncomingEdgeList_def, ← TotalPath.toTotalList_def, List.mem_reverse] at hg
  apply hμ g
  rw [totalPathIncomingEdgeList_def, ← TotalPath.toTotalList_def, List.mem_reverse]
  exact hinf.subset hg

/-- Along a blue path `μ`, the source block lies inside the target block: `μ.1.part ≤ μ.2.1.part`.
-/
theorem part_le_of_isBluePath {μ : TotalPath (HDiagramVertex h P)} (hμ : IsBluePath μ) :
    μ.1.part ≤ μ.2.1.part := by
  obtain ⟨w, v, p⟩ := μ; dsimp only
  induction p with
  | nil => exact le_rfl
  | cons q e ih =>
    obtain ⟨hq, he⟩ := (isBluePath_cons q e).mp hμ
    exact (ih hq).trans (e.le_part_of_blue he)

/-- Predicate asserting that every edge of a finite path `μ` is red. -/
def IsRedPath (μ : TotalPath (HDiagramVertex h P)) : Prop :=
  ∀ g ∈ totalPathIncomingEdgeList μ, g.hom.color = .red

theorem isRedPath_def (μ : TotalPath (HDiagramVertex h P)) :
    IsRedPath μ = (∀ g ∈ totalPathIncomingEdgeList μ, g.hom.color = .red) := by rfl

@[grind =] theorem isRedPath_iff {μ : TotalPath (HDiagramVertex h P)} :
    IsRedPath μ ↔ ∀ g ∈ totalPathIncomingEdgeList μ, g.hom.color = .red := Iff.rfl

@[simp] theorem isRedPath_nil (v : HDiagramVertex h P) : IsRedPath (TotalPath.nil v) := by
  simp [isRedPath_def]

@[simp] theorem isRedPath_ofHom {w v : HDiagramVertex h P} (e : w ⟶ v) :
    IsRedPath (TotalPath.ofHom e) ↔ e.color = .red := by simp [isRedPath_def]

/-- Appending an arrow `e` preserves `IsRedPath` iff the prefix is red and `e.color = .red`. -/
theorem isRedPath_cons {w u v : HDiagramVertex h P} (q : Quiver.Path w u) (e : u ⟶ v) :
    IsRedPath (⟨w, v, q.cons e⟩ : TotalPath (HDiagramVertex h P)) ↔
      IsRedPath ⟨w, u, q⟩ ∧ e.color = .red := by
  simp only [isRedPath_iff, totalPathIncomingEdgeList_mk, Quiver.Path.toTotalList_cons,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.mem_cons,
    forall_eq_or_imp, and_comm]

/-- Concatenation `x.mul? y = some z` is a red path iff both `x` and `y` are red paths. -/
theorem isRedPath_mul? {x y z : TotalPath (HDiagramVertex h P)} (hxy : x.mul? y = some z) :
    IsRedPath z ↔ IsRedPath x ∧ IsRedPath y := by
  simp only [isRedPath_iff, totalPathIncomingEdgeList_mul? hxy, List.mem_append]
  exact ⟨fun hz ↦ ⟨fun g hg ↦ hz g (Or.inl hg), fun g hg ↦ hz g (Or.inr hg)⟩,
    fun ⟨hx, hy⟩ g hg ↦ hg.elim (hx g) (hy g)⟩

/-- Predicate asserting that consecutive edges along `μ` have different colors. -/
def IsAlternatingPath (μ : TotalPath (HDiagramVertex h P)) : Prop :=
  (totalPathIncomingEdgeList μ).IsChain (fun g₁ g₂ ↦ g₁.hom.color ≠ g₂.hom.color)

theorem isAlternatingPath_def (μ : TotalPath (HDiagramVertex h P)) :
    IsAlternatingPath μ =
      (totalPathIncomingEdgeList μ).IsChain (fun g₁ g₂ ↦ g₁.hom.color ≠ g₂.hom.color) := by rfl

@[grind =] theorem isAlternatingPath_iff {μ : TotalPath (HDiagramVertex h P)} :
    IsAlternatingPath μ ↔
      (totalPathIncomingEdgeList μ).IsChain (fun g₁ g₂ ↦ g₁.hom.color ≠ g₂.hom.color) := Iff.rfl

@[simp] theorem isAlternatingPath_nil (v : HDiagramVertex h P) :
    IsAlternatingPath (TotalPath.nil v) := by simp [isAlternatingPath_def]

@[simp] theorem isAlternatingPath_ofHom {w v : HDiagramVertex h P} (e : w ⟶ v) :
    IsAlternatingPath (TotalPath.ofHom e) := by simp [isAlternatingPath_def]

/-- Appending an arrow `e` preserves `IsAlternatingPath` iff the prefix is alternating and `e`
differs in color from the head of the prefix's incoming edge list. -/
theorem isAlternatingPath_cons {w u v : HDiagramVertex h P} (q : Quiver.Path w u) (e : u ⟶ v) :
    IsAlternatingPath (⟨w, v, q.cons e⟩ : TotalPath (HDiagramVertex h P)) ↔
      IsAlternatingPath ⟨w, u, q⟩ ∧
        ∀ g ∈ (totalPathIncomingEdgeList (⟨w, u, q⟩ : TotalPath (HDiagramVertex h P))).head?,
          e.color ≠ g.hom.color := by
  simp only [isAlternatingPath_iff, totalPathIncomingEdgeList_mk, Quiver.Path.toTotalList_cons,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.isChain_cons]
  exact ⟨fun ⟨hhead, hchain⟩ ↦ ⟨hchain, fun g hg ↦ hhead g hg⟩,
    fun ⟨hchain, hhead⟩ ↦ ⟨fun g hg ↦ hhead g hg, hchain⟩⟩

/-- Concatenation `x.mul? y = some z` is alternating iff `x` and `y` are alternating and any
interface edges between `x` and `y` have distinct colors. -/
theorem isAlternatingPath_mul? {x y z : TotalPath (HDiagramVertex h P)} (hxy : x.mul? y = some z) :
    IsAlternatingPath z ↔ IsAlternatingPath x ∧ IsAlternatingPath y ∧
      ∀ a ∈ (totalPathIncomingEdgeList x).getLast?,
        ∀ b ∈ (totalPathIncomingEdgeList y).head?, a.hom.color ≠ b.hom.color := by
  rw [isAlternatingPath_iff, isAlternatingPath_iff, isAlternatingPath_iff,
    totalPathIncomingEdgeList_mul? hxy, List.isChain_append]

/-- Any subpath of an alternating path is alternating. -/
theorem isAlternatingPath_of_isSubpath {r μ : TotalPath (HDiagramVertex h P)}
    (hr : TotalPath.IsSubpath r μ) (hμ : IsAlternatingPath μ) : IsAlternatingPath r := by
  have hinf : totalPathIncomingEdgeList r <:+: totalPathIncomingEdgeList μ := by
    obtain ⟨l₁, l₂, hl⟩ := TotalPath.toTotalList_isInfix_of_isSubpath hr
    refine ⟨l₂.reverse, l₁.reverse, ?_⟩
    rw [totalPathIncomingEdgeList_def, totalPathIncomingEdgeList_def,
      ← TotalPath.toTotalList_def, ← TotalPath.toTotalList_def, ← hl]
    simp [List.append_assoc]
  exact hμ.infix hinf

/-- Number of red edges in a finite path `μ`. -/
def redEdgeCount (μ : TotalPath (HDiagramVertex h P)) : ℕ :=
  ((totalPathIncomingEdgeList μ).filter (fun g ↦ g.hom.color == .red)).length

theorem redEdgeCount_def (μ : TotalPath (HDiagramVertex h P)) :
    redEdgeCount μ = ((totalPathIncomingEdgeList μ).filter (fun g ↦ g.hom.color == .red)).length :=
  by rfl

@[simp] theorem redEdgeCount_nil (v : HDiagramVertex h P) :
    redEdgeCount (TotalPath.nil v) = 0 := by simp [redEdgeCount_def]

@[simp] theorem redEdgeCount_ofHom {w v : HDiagramVertex h P} (e : w ⟶ v) :
    redEdgeCount (TotalPath.ofHom e) = if e.color = .red then 1 else 0 := by
  cases he : e.color <;> simp [redEdgeCount_def, he]

/-- Concatenation `x.mul? y = some z` sums red-edge counts. -/
theorem redEdgeCount_mul? {x y z : TotalPath (HDiagramVertex h P)} (hxy : x.mul? y = some z) :
    redEdgeCount z = redEdgeCount x + redEdgeCount y := by
  simp only [redEdgeCount_def, totalPathIncomingEdgeList_mul? hxy, List.filter_append,
    List.length_append]

/-- A finite path has `0` red edges if and only if it is purely blue. -/
theorem redEdgeCount_eq_zero_iff_isBluePath (μ : TotalPath (HDiagramVertex h P)) :
    redEdgeCount μ = 0 ↔ IsBluePath μ := by
  rw [redEdgeCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff, isBluePath_iff]
  exact ⟨fun h g hg ↦ EdgeColor.ne_red_iff.mp fun hc ↦ h g hg (by simp [hc]),
    fun h g hg ↦ by simp [h g hg]⟩

private def listRedCount (l : List (Quiver.Total (HDiagramVertex h P))) : ℕ :=
  (l.filter (fun g ↦ g.hom.color == .red)).length

private def listRedParitySign : List (Quiver.Total (HDiagramVertex h P)) → ℤ
  | [] => 1
  | g :: _ => if g.hom.color = .red then (-1 : ℤ) ^ g.right.level
      else (-1 : ℤ) ^ (g.right.level + 1)

private theorem listRedParitySign_eq_one_or_neg_one (l : List (Quiver.Total (HDiagramVertex h P))) :
    listRedParitySign l = 1 ∨ listRedParitySign l = -1 := by
  cases l with
  | nil => exact Or.inl rfl
  | cons g _ => dsimp only [listRedParitySign]; split_ifs <;> exact neg_one_pow_eq_or ℤ _

private theorem list_part_le_zpow_of_isChain :
    ∀ n : ℕ, ∀ l : List (Quiver.Total (HDiagramVertex h P)), l.length = n →
      l.IsChain (fun g₁ g₂ ↦ g₁.left = g₂.right) →
      l.IsChain (fun g₁ g₂ ↦ g₁.hom.color ≠ g₂.hom.color) →
      ∀ (hl : l ≠ []), (l.getLast hl).left.part ≤
        clopensOrderIso (h ^ (listRedParitySign l * (listRedCount l : ℤ)))
          (l.head hl).right.part := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hcomp halt hl
    rcases l with _ | ⟨g₀, _ | ⟨g₁, rest⟩⟩
    · exact (hl rfl).elim
    · cases hc₀ : g₀.hom.color
      · simpa [listRedCount, listRedParitySign, hc₀,
          show (1 : X ≃ₜ X) = Homeomorph.refl X from rfl] using g₀.hom.le_part_of_blue hc₀
      · simpa [listRedCount, listRedParitySign, hc₀] using g₀.hom.le_target_of_red hc₀
    · obtain ⟨hg₀₁_comp, hcomp_tail⟩ := List.isChain_cons_cons.mp hcomp
      obtain ⟨hg₀₁_alt, halt_tail⟩ := List.isChain_cons_cons.mp halt
      cases hc₀ : g₀.hom.color
      · have hc₁ : g₁.hom.color = .red := EdgeColor.ne_blue_iff.mp (hc₀ ▸ hg₀₁_alt.symm)
        have hlvl₁ : g₁.right.level = g₀.right.level + 1 := by rw [← hg₀₁_comp, g₀.hom.level_eq]
        have hsign : listRedParitySign (g₀ :: g₁ :: rest) = listRedParitySign (g₁ :: rest) := by
          simp [listRedParitySign, hc₀, hc₁, hlvl₁]
        have hcnt : listRedCount (g₀ :: g₁ :: rest) = listRedCount (g₁ :: rest) := by
          simp [listRedCount, hc₀]
        rw [hsign, hcnt]
        exact (ih _ (by simp [← hlen]) _ rfl hcomp_tail halt_tail _).trans
          ((clopensOrderIso (h ^ _)).monotone (hg₀₁_comp ▸ g₀.hom.le_part_of_blue hc₀))
      · have hc₁ : g₁.hom.color = .blue := EdgeColor.ne_red_iff.mp (hc₀ ▸ hg₀₁_alt.symm)
        have hle_two : g₁.left.part ≤
            clopensOrderIso (h ^ ((-1 : ℤ) ^ g₀.right.level)) g₀.right.part :=
          (g₁.hom.le_part_of_blue hc₁).trans (hg₀₁_comp ▸ g₀.hom.le_target_of_red hc₀)
        rcases rest with _ | ⟨g₂, rest'⟩
        · simpa [listRedCount, listRedParitySign, hc₀, hc₁] using hle_two
        · obtain ⟨hg₁₂_comp, hcomp_2⟩ := List.isChain_cons_cons.mp hcomp_tail
          obtain ⟨hg₁₂_alt, halt_2⟩ := List.isChain_cons_cons.mp halt_tail
          have hc₂ : g₂.hom.color = .red := EdgeColor.ne_blue_iff.mp (hc₁ ▸ hg₁₂_alt.symm)
          have hlvl₂ : g₂.right.level = g₀.right.level + 2 := by
            rw [← hg₁₂_comp, g₁.hom.level_eq, ← hg₀₁_comp, g₀.hom.level_eq]
          have hsign : listRedParitySign (g₀ :: g₁ :: g₂ :: rest') =
              listRedParitySign (g₂ :: rest') := by
            simp [listRedParitySign, hc₀, hc₂, hlvl₂, pow_add]
          have hsign₀ : (-1 : ℤ) ^ g₀.right.level = listRedParitySign (g₂ :: rest') := by
            simp [listRedParitySign, hc₂, hlvl₂, pow_add]
          have hcnt : listRedCount (g₀ :: g₁ :: g₂ :: rest') = listRedCount (g₂ :: rest') + 1 := by
            simp [listRedCount, hc₀, hc₁, Nat.add_comm]
          change ((g₂ :: rest').getLast (List.cons_ne_nil _ _)).left.part ≤
            clopensOrderIso (h ^ (listRedParitySign (g₀ :: g₁ :: g₂ :: rest') *
              (listRedCount (g₀ :: g₁ :: g₂ :: rest') : ℤ))) g₀.right.part
          rw [hsign, hcnt]
          refine (ih _ (by simp [← hlen]) _ rfl hcomp_2 halt_2 _).trans ?_
          have hstep := (clopensOrderIso (h ^ (listRedParitySign (g₂ :: rest') *
            (listRedCount (g₂ :: rest') : ℤ)))).monotone
            (show ((g₂ :: rest').head (List.cons_ne_nil g₂ rest')).right.part ≤
              clopensOrderIso (h ^ ((-1 : ℤ) ^ g₀.right.level)) g₀.right.part by
              change g₂.right.part ≤ _; rw [← hg₁₂_comp]; exact hle_two)
          refine hstep.trans_eq ?_
          rw [hsign₀, clopensOrderIso_zpow, clopensOrderIso_zpow, clopensOrderIso_zpow]
          have hmul : ((clopensOrderIso h) ^ (listRedParitySign (g₂ :: rest') *
              (listRedCount (g₂ :: rest') : ℤ)))
              (((clopensOrderIso h) ^ listRedParitySign (g₂ :: rest')) g₀.right.part) =
              ((clopensOrderIso h) ^ (listRedParitySign (g₂ :: rest') *
                (listRedCount (g₂ :: rest') : ℤ) + listRedParitySign (g₂ :: rest')))
                g₀.right.part := by rw [zpow_add]; rfl
          rw [hmul]; congr 3; push_cast; ring

/-- Along any alternating path `μ`, the source block lies inside $h^{\varepsilon m}(r(\mu))$
where $\varepsilon \in \{1, -1\}$ and $m = \mathrm{redEdgeCount}(\mu)$. -/
theorem part_le_zpow_of_isAlternatingPath {μ : TotalPath (HDiagramVertex h P)}
    (hμ : IsAlternatingPath μ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      μ.1.part ≤ clopensOrderIso (h ^ (ε * (redEdgeCount μ : ℤ))) μ.2.1.part := by
  by_cases hnil : totalPathIncomingEdgeList μ = []
  · have hlen : μ.2.2.length = 0 := by
      rw [← length_totalPathIncomingEdgeList, hnil, List.length_nil]
    obtain ⟨w, v, p⟩ := μ; obtain rfl : w = v := p.eq_of_length_zero hlen
    have hcnt : redEdgeCount ⟨w, w, p⟩ = 0 := by simp [redEdgeCount_def, hnil]
    refine ⟨1, Or.inl rfl, ?_⟩; rw [hcnt, Int.ofNat_zero, mul_zero, zpow_zero]
    change w.part ≤ clopensOrderIso (Homeomorph.refl X) w.part
    rw [clopensOrderIso_refl, OrderIso.refl_apply]
  · have hchain := list_part_le_zpow_of_isChain (totalPathIncomingEdgeList μ).length
      (totalPathIncomingEdgeList μ) rfl (isChain_totalPathIncomingEdgeList μ) hμ hnil
    rw [getLast_totalPathIncomingEdgeList_left μ hnil,
      head_totalPathIncomingEdgeList_right μ hnil] at hchain
    exact ⟨listRedParitySign (totalPathIncomingEdgeList μ),
      listRedParitySign_eq_one_or_neg_one (totalPathIncomingEdgeList μ), hchain⟩

private theorem path_split_head {w v : HDiagramVertex h P} (p : Quiver.Path w v)
    (hp : 0 < p.length) :
    ∃ (c : HDiagramVertex h P) (e : w ⟶ c) (r : Quiver.Path c v),
      p = e.toPath.comp r ∧ r.length + 1 = p.length := by
  induction p with
  | nil => simp at hp
  | @cons b d q e ih =>
    by_cases hq : q.length = 0
    · obtain rfl : w = b := q.eq_of_length_zero hq
      obtain rfl : q = .nil := q.eq_nil_of_length_zero hq
      exact ⟨d, e, .nil, rfl, rfl⟩
    · obtain ⟨c, e₀, r, rfl, hr⟩ := ih (Nat.pos_of_ne_zero hq)
      exact ⟨c, e₀, r.cons e, (Quiver.Path.comp_cons e₀.toPath r e).symm,
        by simp only [Quiver.Path.length_cons] at hr ⊢; omega⟩

private theorem blue_path_unique (hstep : ∀ n : ℕ, P (n + 1) ≤ P n) :
    ∀ k : ℕ, ∀ {w v : HDiagramVertex h P} (p₁ p₂ : Quiver.Path w v),
      p₁.length = k → p₂.length = k →
      IsBluePath ⟨w, v, p₁⟩ → IsBluePath ⟨w, v, p₂⟩ → p₁ = p₂ := by
  intro k; induction k with
  | zero =>
    intro w v p₁ p₂ h₁ h₂ _ _
    obtain rfl : w = v := p₁.eq_of_length_zero h₁
    exact (p₁.eq_nil_of_length_zero h₁).trans (p₂.eq_nil_of_length_zero h₂).symm
  | succ k ih =>
    intro w v p₁ p₂ h₁ h₂ hb₁ hb₂
    obtain ⟨c₁, e₁, r₁, rfl, hr₁⟩ := path_split_head p₁ (by omega)
    obtain ⟨c₂, e₂, r₂, rfl, hr₂⟩ := path_split_head p₂ (by omega)
    have hmul₁ : TotalPath.mul? ⟨c₁, v, r₁⟩ (TotalPath.ofHom e₁) =
        some ⟨w, v, e₁.toPath.comp r₁⟩ := by
      rw [TotalPath.ofHom_def]; exact TotalPath.mul?_mk r₁ e₁.toPath
    have hmul₂ : TotalPath.mul? ⟨c₂, v, r₂⟩ (TotalPath.ofHom e₂) =
        some ⟨w, v, e₂.toPath.comp r₂⟩ := by
      rw [TotalPath.ofHom_def]; exact TotalPath.mul?_mk r₂ e₂.toPath
    obtain ⟨hr₁_blue, he₁_blue⟩ := (isBluePath_mul? hmul₁).mp hb₁
    obtain ⟨hr₂_blue, he₂_blue⟩ := (isBluePath_mul? hmul₂).mp hb₂
    have hw1 : 1 ≤ w.level := by have := e₁.level_eq; omega
    have hg_eq : (⟨w, c₁, e₁⟩ : Quiver.Total (HDiagramVertex h P)) = ⟨w, c₂, e₂⟩ :=
      (eq_uniqueBlueOutgoing_of_blue hstep hw1 rfl ((isBluePath_ofHom e₁).mp he₁_blue)).trans
        (eq_uniqueBlueOutgoing_of_blue hstep hw1 rfl ((isBluePath_ofHom e₂).mp he₂_blue)).symm
    obtain rfl : c₁ = c₂ := congrArg Quiver.Total.right hg_eq
    have he_eq : e₁ = e₂ := HDiagramHom.ext (congrArg (fun g ↦ g.hom.color) hg_eq)
    rw [he_eq, ih r₁ r₂ (by omega) (by omega) hr₁_blue hr₂_blue]

/-- Under stepwise partition refinement, any pair of vertices `w, v` with `v.level ≤ w.level` and
`w.part ≤ v.part` is connected by a unique purely blue finite path. -/
theorem existsUnique_bluePath_of_le (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    {w v : HDiagramVertex h P} (hlvl : v.level ≤ w.level) (hpart : w.part ≤ v.part) :
    ∃! μ : TotalPath (HDiagramVertex h P), μ.1 = w ∧ μ.2.1 = v ∧ IsBluePath μ := by
  have hex : ∀ k : ℕ, ∀ u : HDiagramVertex h P, u.level = v.level + k → u.part ≤ v.part →
      ∃ p : Quiver.Path u v, IsBluePath ⟨u, v, p⟩ := by
    intro k; induction k with
    | zero =>
      intro u hu hu_part
      obtain ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts u.part_mem
      obtain rfl := HDiagramVertex.ext hu
        (Clopens.eq_of_mem_parts u.part_mem (hu ▸ v.part_mem) hx (hu_part hx))
      exact ⟨.nil, by simpa [TotalPath.nil_def] using isBluePath_nil u⟩
    | succ k ih =>
      intro u hu hu_part
      have hu1 : 1 ≤ u.level := by omega
      let g := uniqueBlueOutgoing hstep hu1
      have hg_lvl : g.right.level = v.level + k := by
        change (uniqueBlueOutgoing hstep hu1).right.level = v.level + k
        rw [uniqueBlueOutgoing_right_level]; omega
      have hg_le : g.right.part ≤ v.part := by
        have hanti := antitone_nat_of_succ_le hstep (Nat.le_add_right v.level k)
        obtain ⟨W, hW, hgW⟩ := hanti (hg_lvl ▸ g.right.part_mem)
        obtain ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts u.part_mem
        have hle := le_uniqueBlueOutgoing_right_part hstep hu1
        exact (Clopens.eq_of_mem_parts hW v.part_mem (hgW (hle hx)) (hu_part hx)) ▸ hgW
      obtain ⟨q, hq_blue⟩ := ih g.right hg_lvl hg_le
      let e : u ⟶ g.right :=
        blueHom (by rw [hg_lvl, hu]; omega) (le_uniqueBlueOutgoing_right_part hstep hu1)
      have hmul : TotalPath.mul? ⟨g.right, v, q⟩ (TotalPath.ofHom e) =
          some ⟨u, v, e.toPath.comp q⟩ := by
        rw [TotalPath.ofHom_def]; exact TotalPath.mul?_mk q e.toPath
      exact ⟨e.toPath.comp q, (isBluePath_mul? hmul).mpr
        ⟨hq_blue, (isBluePath_ofHom e).mpr (blueHom_color _ _)⟩⟩
  obtain ⟨p₀, hp₀_blue⟩ := hex (w.level - v.level) w (by omega) hpart
  refine ⟨⟨w, v, p₀⟩, ⟨rfl, rfl, hp₀_blue⟩, fun ⟨w', v', p⟩ ⟨hw', hv', hp_blue⟩ ↦ ?_⟩
  obtain rfl : w' = w := hw'; obtain rfl : v' = v := hv'
  have h1 := level_add_length_path p; have h2 := level_add_length_path p₀
  rw [blue_path_unique hstep (w'.level - v'.level) p p₀ (by omega) (by omega) hp_blue hp₀_blue]

/-- Purely blue reachability in the $h$-diagram is equivalent to
`v.level ≤ w.level ∧ w.part ≤ v.part`. -/
theorem exists_bluePath_iff (hstep : ∀ n : ℕ, P (n + 1) ≤ P n) {w v : HDiagramVertex h P} :
    (∃ μ : TotalPath (HDiagramVertex h P), μ.1 = w ∧ μ.2.1 = v ∧ IsBluePath μ) ↔
      v.level ≤ w.level ∧ w.part ≤ v.part := by
  refine ⟨fun ⟨μ, hw, hv, hblue⟩ ↦ ?_, fun ⟨hlvl, hpart⟩ ↦
    (existsUnique_bluePath_of_le hstep hlvl hpart).exists⟩
  subst hw; subst hv; have hlvl := level_add_length_totalPath μ
  exact ⟨by omega, part_le_of_isBluePath hblue⟩

/-- If `v.level ≤ w.level` and `w.part ≤ v.part`, then `w` is reachable from `v` (`w ⇝ v`). -/
theorem reachable_of_part_le (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    {w v : HDiagramVertex h P} (hlvl : v.level ≤ w.level) (hpart : w.part ≤ v.part) :
    Quiver.Reachable w v := by
  obtain ⟨μ, hw, hv, -⟩ := (exists_bluePath_iff hstep).mpr ⟨hlvl, hpart⟩
  exact reachable_iff_exists_totalPath.mpr ⟨μ, hw, hv⟩

end FinitePaths

/-! ### 3. Infinite blue paths, points of `X`, and non-vacuity witness -/

section InfiniteBluePaths
variable {X : Type u} [TopologicalSpace X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

/-- Predicate asserting that every edge of an infinite path `γ` in the $h$-diagram is blue. -/
def IsBlueInfPath (γ : InfPath (HDiagramVertex h P)) : Prop :=
  ∀ i : ℕ, (γ.edge i).hom.color = .blue

theorem isBlueInfPath_def (γ : InfPath (HDiagramVertex h P)) :
    IsBlueInfPath γ = (∀ i : ℕ, (γ.edge i).hom.color = .blue) := by rfl

@[grind =] theorem isBlueInfPath_iff {γ : InfPath (HDiagramVertex h P)} :
    IsBlueInfPath γ ↔ ∀ i : ℕ, (γ.edge i).hom.color = .blue := Iff.rfl

/-- Every edge of an infinite blue path is blue. -/
theorem IsBlueInfPath.edge_color {γ : InfPath (HDiagramVertex h P)}
    (hγ : IsBlueInfPath γ) (i : ℕ) : (γ.edge i).hom.color = .blue := hγ i

/-- Shifting an infinite blue path preserves `IsBlueInfPath`. -/
theorem IsBlueInfPath.drop {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ)
    (k : ℕ) : IsBlueInfPath (γ.drop k) := fun i ↦ by rw [InfPath.drop_edge]; exact hγ (i + k)

/-- Every finite truncation of an infinite blue path is a finite blue path. -/
theorem IsBlueInfPath.truncTotalPath {γ : InfPath (HDiagramVertex h P)}
    (hγ : IsBlueInfPath γ) (n : ℕ) : IsBluePath (γ.truncTotalPath n) := by
  intro g hg
  rw [InfPath.totalPathIncomingEdgeList_truncTotalPath, List.mem_ofFn] at hg
  obtain ⟨i, rfl⟩ := hg; exact hγ i

@[simp, grind =] theorem infPath_edge_right_level (γ : InfPath (HDiagramVertex h P)) (i : ℕ) :
    (γ.edge i).right.level = γ.range.level + i := by
  induction i with
  | zero => simp [InfPath.range_def]
  | succ i ih => rw [← γ.source_eq_range i, (γ.edge i).hom.level_eq, ih, Nat.add_assoc]

@[grind =] theorem infPath_edge_left_level (γ : InfPath (HDiagramVertex h P)) (i : ℕ) :
    (γ.edge i).left.level = γ.range.level + i + 1 := by
  rw [(γ.edge i).hom.level_eq, infPath_edge_right_level]

/-- Along an infinite blue path, consecutive blocks form a decreasing chain. -/
theorem IsBlueInfPath.part_succ_le {γ : InfPath (HDiagramVertex h P)}
    (hγ : IsBlueInfPath γ) (i : ℕ) : (γ.edge (i + 1)).right.part ≤ (γ.edge i).right.part := by
  rw [← γ.source_eq_range i]; exact (γ.edge i).hom.le_part_of_blue (hγ i)

/-- Along an infinite blue path, the sequence of range blocks is antitone. -/
theorem IsBlueInfPath.part_antitone {γ : InfPath (HDiagramVertex h P)}
    (hγ : IsBlueInfPath γ) : Antitone (fun i : ℕ ↦ (γ.edge i).right.part) :=
  antitone_nat_of_succ_le hγ.part_succ_le

section PointToPath
variable (h : X ≃ₜ X) {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
variable (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)

/-- Canonical infinite blue path rooted at level `0` generated by a point `x : X` under a
stepwise-refining partition sequence `P`. -/
noncomputable def pointToBlueInfPath (x : X) : InfPath (HDiagramVertex h P) where
  edge i := blueEdge (w := ⟨i + 1, Clopens.partOf (P (i + 1)) x, Clopens.partOf_mem_parts _ _⟩)
    (v := ⟨i, Clopens.partOf (P i) x, Clopens.partOf_mem_parts _ _⟩)
    rfl (Clopens.partOf_le_partOf_of_le (hstep i) x)
  source_eq_range _ := by simp

theorem pointToBlueInfPath_def (x : X) :
    pointToBlueInfPath h hstep x =
      { edge := fun i ↦ blueEdge
          (w := ⟨i + 1, Clopens.partOf (P (i + 1)) x, Clopens.partOf_mem_parts _ _⟩)
          (v := ⟨i, Clopens.partOf (P i) x, Clopens.partOf_mem_parts _ _⟩)
          rfl (Clopens.partOf_le_partOf_of_le (hstep i) x)
        source_eq_range := fun _ ↦ by simp } := by rfl

@[simp] theorem pointToBlueInfPath_edge_right (x : X) (i : ℕ) :
    ((pointToBlueInfPath h hstep x).edge i).right =
      ⟨i, Clopens.partOf (P i) x, Clopens.partOf_mem_parts _ _⟩ := by
  rw [pointToBlueInfPath_def]; simp

@[simp] theorem pointToBlueInfPath_edge_left (x : X) (i : ℕ) :
    ((pointToBlueInfPath h hstep x).edge i).left =
      ⟨i + 1, Clopens.partOf (P (i + 1)) x, Clopens.partOf_mem_parts _ _⟩ := by
  rw [pointToBlueInfPath_def]; simp

@[simp] theorem pointToBlueInfPath_edge_color (x : X) (i : ℕ) :
    ((pointToBlueInfPath h hstep x).edge i).hom.color = .blue := by
  rw [pointToBlueInfPath_def]; simp

@[simp] theorem range_pointToBlueInfPath (x : X) : (pointToBlueInfPath h hstep x).range =
    ⟨0, Clopens.partOf (P 0) x, Clopens.partOf_mem_parts _ _⟩ := by
  rw [InfPath.range_def, pointToBlueInfPath_edge_right]

/-- The canonical infinite blue path `pointToBlueInfPath` is rooted at level `0`. -/
theorem range_level_pointToBlueInfPath (x : X) :
    (pointToBlueInfPath h hstep x).range.level = 0 := by simp

@[simp] theorem isBlueInfPath_pointToBlueInfPath (x : X) :
    IsBlueInfPath (pointToBlueInfPath h hstep x) := fun _ ↦ pointToBlueInfPath_edge_color _ _ _ _

end PointToPath
end InfiniteBluePaths

section BluePathPointCorrespondence
variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

/-- Along a refined partition sequence on a compact metric space, every infinite blue path
uniquely determines a point in the intersection of its vertex blocks. -/
theorem existsUnique_blueInfPathLimit (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) :
    ∃! y : X, y ∈ ⋂ i : ℕ, ((γ.edge i).right.part : Set X) := by
  simpa only [Set.mem_iInter, SetLike.mem_coe] using
    hP.existsUnique_mem_iInter_of_chain (k := γ.range.level) (Z := fun i ↦ (γ.edge i).right.part)
      (fun i ↦ by rw [← infPath_edge_right_level γ i]; exact (γ.edge i).right.part_mem)
      hγ.part_succ_le

/-- The unique point of `X` determined by an infinite blue path `γ` along a refined partition
sequence `P` (defaulting to `Classical.arbitrary X` off blue paths). -/
noncomputable def blueInfPathLimit (hP : Clopens.IsRefinedPartitionSeq P)
    (γ : InfPath (HDiagramVertex h P)) : X := by
  classical exact if hγ : IsBlueInfPath γ then (existsUnique_blueInfPathLimit hP hγ).choose
    else Classical.arbitrary X

theorem blueInfPathLimit_def (hP : Clopens.IsRefinedPartitionSeq P)
    (γ : InfPath (HDiagramVertex h P)) :
    blueInfPathLimit hP γ = (by
      classical exact if hγ : IsBlueInfPath γ then (existsUnique_blueInfPathLimit hP hγ).choose
        else Classical.arbitrary X) := by rfl

private theorem blueInfPathLimit_eq_choose (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) :
    blueInfPathLimit hP γ = (existsUnique_blueInfPathLimit hP hγ).choose := by
  classical rw [blueInfPathLimit_def]; exact dite_eq_left hγ

/-- `blueInfPathLimit hP γ` lies in every vertex block `(γ.edge i).right.part` along a blue
infinite path `γ`. -/
theorem mem_blueInfPathLimit (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) (i : ℕ) :
    blueInfPathLimit hP γ ∈ (γ.edge i).right.part := by
  rw [blueInfPathLimit_eq_choose hP hγ]
  exact Set.mem_iInter.mp (existsUnique_blueInfPathLimit hP hγ).choose_spec.1 i

/-- `blueInfPathLimit hP γ` belongs to `⋂ i, ((γ.edge i).right.part : Set X)`. -/
theorem mem_iInter_blueInfPathLimit (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) :
    blueInfPathLimit hP γ ∈ ⋂ i : ℕ, ((γ.edge i).right.part : Set X) :=
  Set.mem_iInter.mpr (mem_blueInfPathLimit hP hγ)

/-- Any point belonging to all vertex blocks along an infinite blue path `γ` equals
`blueInfPathLimit hP γ`. -/
theorem eq_blueInfPathLimit_of_forall_mem (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) {y : X}
    (hy : ∀ i : ℕ, y ∈ (γ.edge i).right.part) : y = blueInfPathLimit hP γ :=
  (existsUnique_blueInfPathLimit hP hγ).unique (Set.mem_iInter.mpr hy)
    (mem_iInter_blueInfPathLimit hP hγ)

/-- The intersection of vertex blocks along an infinite blue path `γ` is
`{blueInfPathLimit hP γ}`. -/
theorem iInter_part_eq_singleton_blueInfPathLimit (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) :
    (⋂ i : ℕ, ((γ.edge i).right.part : Set X)) = {blueInfPathLimit hP γ} :=
  hP.iInter_eq_singleton_of_mem_chain (k := γ.range.level) (Z := fun i ↦ (γ.edge i).right.part)
    (fun i ↦ by rw [← infPath_edge_right_level γ i]; exact (γ.edge i).right.part_mem)
    hγ.part_succ_le (mem_blueInfPathLimit hP hγ)

/-- Every vertex block along an infinite blue path `γ` is the unique partition block containing
`blueInfPathLimit hP γ`. -/
theorem part_eq_partOf_blueInfPathLimit (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) (i : ℕ) :
    (γ.edge i).right.part = Clopens.partOf (P (γ.range.level + i)) (blueInfPathLimit hP γ) := by
  have hmem : (γ.edge i).right.part ∈ (P (γ.range.level + i)).parts := by
    rw [← infPath_edge_right_level γ i]; exact (γ.edge i).right.part_mem
  exact ((Clopens.partOf_eq_iff hmem).mpr (mem_blueInfPathLimit hP hγ i)).symm

@[simp] theorem blueInfPathLimit_pointToBlueInfPath (hP : Clopens.IsRefinedPartitionSeq P)
    (x : X) : blueInfPathLimit hP (pointToBlueInfPath h hP.step_le x) = x :=
  (eq_blueInfPathLimit_of_forall_mem hP (isBlueInfPath_pointToBlueInfPath h hP.step_le x)
    fun i ↦ by
      rw [pointToBlueInfPath_edge_right]; exact Clopens.mem_partOf (P i) x).symm

/-- Any infinite blue path `γ` equals the `γ.range.level`-shift of `pointToBlueInfPath` at its
limit point `blueInfPathLimit hP γ`. -/
theorem eq_drop_pointToBlueInfPath_of_isBlueInfPath (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) :
    γ = (pointToBlueInfPath h hP.step_le (blueInfPathLimit hP γ)).drop γ.range.level := by
  refine InfPath.ext (funext fun i ↦ total_ext ?_ ?_ ?_)
  · rw [γ.source_eq_range i, InfPath.drop_edge,
      (pointToBlueInfPath h hP.step_le (blueInfPathLimit hP γ)).source_eq_range (i + γ.range.level),
      pointToBlueInfPath_edge_right]
    apply HDiagramVertex.ext
    · rw [infPath_edge_right_level, Nat.add_comm i γ.range.level, Nat.add_assoc]
    · rw [part_eq_partOf_blueInfPathLimit hP hγ (i + 1),
        show γ.range.level + (i + 1) = i + γ.range.level + 1 by omega]
  · rw [InfPath.drop_edge, pointToBlueInfPath_edge_right]
    apply HDiagramVertex.ext
    · rw [infPath_edge_right_level, Nat.add_comm i γ.range.level]
    · rw [part_eq_partOf_blueInfPathLimit hP hγ i, Nat.add_comm i γ.range.level]
  · rw [hγ i, InfPath.drop_edge, pointToBlueInfPath_edge_color]

/-- Any level-$0$-rooted infinite blue path `γ` equals `pointToBlueInfPath` at
`blueInfPathLimit hP γ`. -/
theorem eq_pointToBlueInfPath_of_isBlueInfPath (hP : Clopens.IsRefinedPartitionSeq P)
    {γ : InfPath (HDiagramVertex h P)} (hγ : IsBlueInfPath γ) (h0 : γ.range.level = 0) :
    γ = pointToBlueInfPath h hP.step_le (blueInfPathLimit hP γ) := by
  simpa [h0] using eq_drop_pointToBlueInfPath_of_isBlueInfPath hP hγ

/-- Canonical bijection between level-$0$-rooted infinite blue paths in the $h$-diagram and points
of `X`. -/
noncomputable def rootedBlueInfPathEquiv (h : X ≃ₜ X)
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : Clopens.IsRefinedPartitionSeq P) :
    { γ : InfPath (HDiagramVertex h P) // IsBlueInfPath γ ∧ γ.range.level = 0 } ≃ X where
  toFun γ := blueInfPathLimit hP γ.1
  invFun x :=
    ⟨pointToBlueInfPath h hP.step_le x, isBlueInfPath_pointToBlueInfPath h hP.step_le x,
      range_level_pointToBlueInfPath h hP.step_le x⟩
  left_inv γ := Subtype.ext (eq_pointToBlueInfPath_of_isBlueInfPath hP γ.2.1 γ.2.2).symm
  right_inv x := blueInfPathLimit_pointToBlueInfPath hP x

@[simp] theorem rootedBlueInfPathEquiv_apply (h : X ≃ₜ X)
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : Clopens.IsRefinedPartitionSeq P)
    (γ : { γ : InfPath (HDiagramVertex h P) // IsBlueInfPath γ ∧ γ.range.level = 0 }) :
    rootedBlueInfPathEquiv h hP γ = blueInfPathLimit hP γ.1 := by rfl

@[simp] theorem rootedBlueInfPathEquiv_symm_apply_coe (h : X ≃ₜ X)
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hP : Clopens.IsRefinedPartitionSeq P) (x : X) :
    ((rootedBlueInfPathEquiv h hP).symm x : InfPath (HDiagramVertex h P)) =
      pointToBlueInfPath h hP.step_le x := by rfl

end BluePathPointCorrespondence

/-- Concrete non-vacuity witness on `Bool` with the bit-flip involution `boolNotHomeomorph`:
there exists an $h$-refined partition sequence whose $h$-diagram has `2` vertices and `4` edges at
every level, separation cardinality `2` at every vertex, and a nontrivial bijection between `Bool`
and level-$0$-rooted infinite blue paths. -/
theorem exists_boolNot_hDiagram_witness :
    let _ : MetricSpace Bool := boolDiscreteMetric
    ∃ (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens Bool))
      (hP : IsHRefinedPartitionSeq boolNotHomeomorph P),
      (∀ n : ℕ, Nat.card (hDiagramVertexLevel boolNotHomeomorph P n) = 2) ∧
      (∀ n : ℕ, Nat.card (hDiagramEdgeLevel boolNotHomeomorph P n) = 4) ∧
      (∀ v : HDiagramVertex boolNotHomeomorph P,
        Nat.card ((hDiagramSeparationOfIsRefined hP).atVertex v) = 2) ∧
      (rootedBlueInfPathEquiv boolNotHomeomorph hP.toIsRefinedPartitionSeq).symm true ≠
        (rootedBlueInfPathEquiv boolNotHomeomorph hP.toIsRefinedPartitionSeq).symm
          false := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  obtain ⟨Q, hQ, -, hQref⟩ := exists_two_part_isRefinedPartitionSeq_boolNot
  refine ⟨fun _ ↦ Q, hQref, fun n ↦ by rw [card_hDiagramVertexLevel, hQ],
    fun n ↦ by rw [card_hDiagramEdgeLevel_eq_two_mul hQref.toIsRefinedPartitionSeq.step_le
      hQref.le_wedge_map, hQ],
    fun v ↦ card_hDiagramSeparationOfIsRefined_atVertex hQref v, fun heq ↦ ?_⟩
  have := congrArg (rootedBlueInfPathEquiv boolNotHomeomorph
    hQref.toIsRefinedPartitionSeq) heq
  simp only [Equiv.apply_symm_apply] at this
  exact Bool.noConfusion this

end Papers.arxiv_2603_14540
