module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.Defs
public import Papers.arxiv_2607_13677.JordanCut
public import Papers.arxiv_2607_13677.TwoSwitch
import Mathlib.Tactic.IntervalCases

/-!
# Combinatorial Planar Map on the Augmented Radial Graph `R(G)`

For any finite `2`-vertex-connected planar map `M : PlanarMap G`, every face boundary of `M` is a
simple cycle (`M.eq_of_sameFace_of_fst_eq`). This module constructs the canonical triangulated
planar map `augRadialMap h2 M : PlanarMap (augRadialGraph M)` on the augmented radial graph
`R(G)` (`V(G) ⊕ Face M`, edge set `E(Λ(G)) ∪ E(G)`), proves that its faces are in explicit
bijection `triFace h2 M : G.Dart ≃ Face (augRadialMap h2 M)` with the darts of `G` (each dart
`d : G.Dart` bounding the triangle `(.inl d.fst, .inl d.snd, .inr (faceOf M d))`), and deduces
that both `augRadialGraph M` and `radialGraph M` are Wagner planar (`IsWagnerPlanar`).
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Monotonicity of `IsWagnerPlanar` and Simple-Face Lemmas -/

section BasicLemmas

variable {V : Type*} {G : SimpleGraph V}

/-- Every spanning subgraph of a Wagner-planar graph is Wagner planar. -/
theorem isWagnerPlanar_of_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h2 : G₂.IsWagnerPlanar) : G₁.IsWagnerPlanar := by
  rw [isWagnerPlanar_iff] at h2 ⊢
  have hminor : ∀ {W : Type} {K : SimpleGraph W}, IsMinor K G₁ → IsMinor K G₂ := by
    intro W K ⟨B, hne, hconn, hdisj, hadj⟩
    refine ⟨B, hne, fun u ↦ ?_, hdisj, fun u v huv ↦ ?_⟩
    · refine @Connected.mk _ _ (fun x y ↦ ?_) (hne u).to_subtype
      obtain ⟨p⟩ := (hconn u).preconnected x y
      exact ⟨p.map (⟨id, fun hab ↦ hle hab⟩ : G₁.induce (B u) →g G₂.induce (B u))⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj huv
      exact ⟨x, hx, y, hy, hle hxy⟩
  exact ⟨fun h ↦ h2.1 (hminor h), fun h ↦ h2.2 (hminor h)⟩

/-- In a `2`-vertex-connected planar map, every vertex-face incidence `v ∈ ∂f` is witnessed by a
unique dart `d` of `f` leaving `v`. -/
theorem existsUnique_dart_of_vertexIncidentFace [Finite V] (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) {v : V} {f : Face M} (h : VertexIncidentFace M v f) :
    ∃! d : G.Dart, faceOf M d = f ∧ d.fst = v := by
  rw [vertexIncidentFace_iff] at h
  rcases h with ⟨d, rfl, rfl⟩
  refine ⟨d, ⟨rfl, rfl⟩, fun d' ⟨hf, hv⟩ ↦ ?_⟩
  exact M.eq_of_sameFace_of_fst_eq h2 ((faceOf_eq_iff M).mp hf) hv

/-- In a `2`-vertex-connected planar map, no dart lies on the same face as its reversal (no edge
is a bridge). -/
theorem not_sameFace_symm_of_twoConnected [Finite V] (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d : G.Dart) : ¬ M.SameFace d d.symm := by
  intro hsc
  have h1 : M.SameFace (M.facePerm d) d.symm :=
    (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩).trans hsc
  have hfst : (M.facePerm d).fst = d.symm.fst := M.facePerm_fst d
  have heq : M.facePerm d = d.symm := M.eq_of_sameFace_of_fst_eq h2 h1 hfst
  have hdisj := (M.facePerm_disjoint_of_fst_eq h2 (v := d.fst) (e := d) rfl).2
  rw [heq] at hdisj
  exact hdisj rfl

/-- In a `2`-vertex-connected planar map, every face has length at least `3`. -/
theorem facePerm_facePerm_ne_self_of_twoConnected [Finite V] (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d : G.Dart) : M.facePerm (M.facePerm d) ≠ d := by
  intro heq
  have hfst := congrArg (fun e : G.Dart ↦ e.fst) heq
  rw [M.facePerm_fst] at hfst
  exact (M.facePerm_disjoint_of_fst_eq h2 (v := d.fst) (e := d) rfl).2 hfst

/-- An edge `d.edge` lies on `∂f` iff `f` is the face of `d` or the face of `d.symm`. -/
theorem edgeIncidentFace_iff_eq_faceOf_or_symm (M : PlanarMap G) (d : G.Dart) (f : Face M) :
    EdgeIncidentFace M d.edge f ↔ f = faceOf M d ∨ f = faceOf M d.symm := by
  rw [edgeIncidentFace_iff]
  constructor
  · rintro ⟨e, rfl, hedge⟩
    rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; congr 1; apply Dart.ext; exact Prod.ext h1 h2
    · right; congr 1; apply Dart.ext; exact Prod.ext h1 h2
  · rintro (rfl | rfl)
    · exact ⟨d, rfl, rfl⟩
    · exact ⟨d.symm, rfl, Dart.edge_symm d⟩

/-- Every edge of `G` is incident to at most two faces of `M`. -/
theorem edgeIncidentFace_at_most_two (M : PlanarMap G) (e : Sym2 V) {f₁ f₂ f₃ : Face M}
    (h1 : EdgeIncidentFace M e f₁) (h2 : EdgeIncidentFace M e f₂)
    (h3 : EdgeIncidentFace M e f₃) : f₁ = f₂ ∨ f₁ = f₃ ∨ f₂ = f₃ := by
  rcases (edgeIncidentFace_iff M).mp h1 with ⟨d, rfl, rfl⟩
  rw [edgeIncidentFace_iff_eq_faceOf_or_symm] at h2 h3
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp

end BasicLemmas

/-! ### 2. Explicit Dart Bijection and Rotation System on `augRadialGraph M` -/

section AugRadialMapConstruction

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- The original `G`-dart `(.inl d.fst, .inl d.snd)` inside `augRadialGraph M`. -/
@[expose]
def gDart (M : PlanarMap G) (d : G.Dart) : (augRadialGraph M).Dart :=
  ⟨(.inl d.fst, .inl d.snd), d.adj⟩

/-- The outgoing radial dart `(.inl d.fst, .inr (faceOf M d))` inside `augRadialGraph M`. -/
@[expose]
def outDart (M : PlanarMap G) (d : G.Dart) : (augRadialGraph M).Dart :=
  ⟨(.inl d.fst, .inr (faceOf M d)), vertexIncidentFace_fst M d⟩

/-- The incoming radial dart `(.inr (faceOf M d), .inl d.fst)` inside `augRadialGraph M`. -/
@[expose]
def inDart (M : PlanarMap G) (d : G.Dart) : (augRadialGraph M).Dart :=
  (outDart M d).symm

omit [Finite V] in
/-- First endpoint of `gDart M d`. -/
@[simp]
theorem gDart_fst (M : PlanarMap G) (d : G.Dart) : (gDart M d).fst = .inl d.fst := rfl

omit [Finite V] in
/-- Second endpoint of `gDart M d`. -/
@[simp]
theorem gDart_snd (M : PlanarMap G) (d : G.Dart) : (gDart M d).snd = .inl d.snd := rfl

omit [Finite V] in
/-- Undirected edge of `gDart M d`. -/
@[simp]
theorem gDart_edge (M : PlanarMap G) (d : G.Dart) :
    (gDart M d).edge = s(.inl d.fst, .inl d.snd) := rfl

omit [Finite V] in
/-- First endpoint of `outDart M d`. -/
@[simp]
theorem outDart_fst (M : PlanarMap G) (d : G.Dart) : (outDart M d).fst = .inl d.fst := rfl

omit [Finite V] in
/-- Second endpoint of `outDart M d`. -/
@[simp]
theorem outDart_snd (M : PlanarMap G) (d : G.Dart) : (outDart M d).snd = .inr (faceOf M d) := rfl

omit [Finite V] in
/-- First endpoint of `inDart M d`. -/
@[simp]
theorem inDart_fst (M : PlanarMap G) (d : G.Dart) : (inDart M d).fst = .inr (faceOf M d) := rfl

omit [Finite V] in
/-- Second endpoint of `inDart M d`. -/
@[simp]
theorem inDart_snd (M : PlanarMap G) (d : G.Dart) : (inDart M d).snd = .inl d.fst := rfl

omit [Finite V] in
/-- Reversal of `gDart M d` is `gDart M d.symm`. -/
@[simp]
theorem gDart_symm (M : PlanarMap G) (d : G.Dart) : (gDart M d).symm = gDart M d.symm := rfl

omit [Finite V] in
/-- Reversal of `outDart M d` is `inDart M d`. -/
@[simp]
theorem outDart_symm (M : PlanarMap G) (d : G.Dart) : (outDart M d).symm = inDart M d := rfl

omit [Finite V] in
/-- Reversal of `inDart M d` is `outDart M d`. -/
@[simp]
theorem inDart_symm (M : PlanarMap G) (d : G.Dart) : (inDart M d).symm = outDart M d := rfl

/-- For a `2`-vertex-connected planar map `M`, the darts of `augRadialGraph M` are in explicit
bijection with `G.Dart ⊕ (G.Dart ⊕ G.Dart)` via `gDart`, `outDart`, and `inDart`. -/
noncomputable def augRadialDartEquiv (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    G.Dart ⊕ (G.Dart ⊕ G.Dart) ≃ (augRadialGraph M).Dart where
  toFun
    | .inl d => gDart M d
    | .inr (.inl d) => outDart M d
    | .inr (.inr d) => inDart M d
  invFun e :=
    match h : e.toProd with
    | (.inl u, .inl v) => .inl ⟨(u, v), by have := e.adj; rw [h] at this; exact this⟩
    | (.inl v, .inr f) =>
      .inr (.inl (existsUnique_dart_of_vertexIncidentFace h2 M (by
        have := e.adj; rw [h] at this; exact this)).choose)
    | (.inr f, .inl v) =>
      .inr (.inr (existsUnique_dart_of_vertexIncidentFace h2 M (by
        have := e.adj; rw [h] at this; exact this)).choose)
    | (.inr _, .inr _) => False.elim (by have := e.adj; rw [h] at this; exact this)
  left_inv x := by
    rcases x with d | (d | d)
    · rfl
    · dsimp only [outDart]
      congr 2
      have huniq := existsUnique_dart_of_vertexIncidentFace h2 M (vertexIncidentFace_fst M d)
      exact huniq.unique huniq.choose_spec.1 ⟨rfl, rfl⟩
    · dsimp only [inDart, outDart, Dart.symm, Prod.swap]
      congr 2
      have huniq := existsUnique_dart_of_vertexIncidentFace h2 M (vertexIncidentFace_fst M d)
      exact huniq.unique huniq.choose_spec.1 ⟨rfl, rfl⟩
  right_inv e := by
    rcases e with ⟨⟨x, y⟩, hadj⟩
    rcases x with u | f <;> rcases y with v | g
    · rfl
    · apply Dart.ext
      have hspec := (existsUnique_dart_of_vertexIncidentFace h2 M hadj).choose_spec.1
      exact Prod.ext (congrArg Sum.inl hspec.2) (congrArg Sum.inr hspec.1)
    · apply Dart.ext
      have hspec := (existsUnique_dart_of_vertexIncidentFace h2 M hadj).choose_spec.1
      exact Prod.ext (congrArg Sum.inr hspec.1) (congrArg Sum.inl hspec.2)
    · exact False.elim hadj

/-- `augRadialDartEquiv` maps `.inl d` to `gDart M d`. -/
@[simp]
theorem augRadialDartEquiv_inl (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    augRadialDartEquiv h2 M (.inl d) = gDart M d := by rfl

/-- `augRadialDartEquiv` maps `.inr (.inl d)` to `outDart M d`. -/
@[simp]
theorem augRadialDartEquiv_inr_inl (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    augRadialDartEquiv h2 M (.inr (.inl d)) = outDart M d := by rfl

/-- `augRadialDartEquiv` maps `.inr (.inr d)` to `inDart M d`. -/
@[simp]
theorem augRadialDartEquiv_inr_inr (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    augRadialDartEquiv h2 M (.inr (.inr d)) = inDart M d := by rfl

private def augRotRaw (M : PlanarMap G) : Equiv.Perm (G.Dart ⊕ (G.Dart ⊕ G.Dart)) where
  toFun
    | .inl d => .inr (.inl (M.rot d))
    | .inr (.inl d) => .inl d
    | .inr (.inr d) => .inr (.inr (M.facePerm⁻¹ d))
  invFun
    | .inl d => .inr (.inl d)
    | .inr (.inl d) => .inl (M.rot⁻¹ d)
    | .inr (.inr d) => .inr (.inr (M.facePerm d))
  left_inv x := by
    rcases x with d | (d | d)
    · simp
    · simp
    · exact congrArg (Sum.inr ∘ Sum.inr) (Equiv.apply_symm_apply M.facePerm d)
  right_inv x := by
    rcases x with d | (d | d)
    · simp
    · simp
    · exact congrArg (Sum.inr ∘ Sum.inr) (Equiv.symm_apply_apply M.facePerm d)

private def augSymmRaw (G : SimpleGraph V) : Equiv.Perm (G.Dart ⊕ (G.Dart ⊕ G.Dart)) where
  toFun
    | .inl d => .inl d.symm
    | .inr (.inl d) => .inr (.inr d)
    | .inr (.inr d) => .inr (.inl d)
  invFun
    | .inl d => .inl d.symm
    | .inr (.inl d) => .inr (.inr d)
    | .inr (.inr d) => .inr (.inl d)
  left_inv x := by rcases x with d | (d | d) <;> simp
  right_inv x := by rcases x with d | (d | d) <;> simp

private lemma orbitCount_inv {α : Type*} (σ : Equiv.Perm α) :
    TauCeti.orbitCount σ⁻¹ = TauCeti.orbitCount σ := by
  have heq : ∀ x y : α, σ⁻¹.SameCycle x y ↔ σ.SameCycle x y := fun x y ↦
    ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by rwa [inv_zpow'] at hz⟩,
     fun ⟨z, hz⟩ ↦ ⟨-z, by rwa [inv_zpow', neg_neg]⟩⟩
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ⁻¹) ≃
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    { toFun := Quotient.lift (fun x ↦ ⟦x⟧) (fun _ _ h ↦ Quotient.sound ((heq _ _).mp h))
      invFun := Quotient.lift (fun x ↦ ⟦x⟧) (fun _ _ h ↦ Quotient.sound ((heq _ _).mpr h))
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  exact Nat.card_congr e

private lemma orbitCount_augRotRaw (M : PlanarMap G) :
    TauCeti.orbitCount (augRotRaw M) =
      TauCeti.orbitCount M.rot + TauCeti.orbitCount M.facePerm := by
  have _ : Finite G.Dart := M.finite_dart
  let ρL : Equiv.Perm (G.Dart ⊕ G.Dart) :=
    { toFun := fun | .inl d => .inr (M.rot d) | .inr d => .inl d
      invFun := fun | .inl d => .inr d | .inr d => .inl (M.rot⁻¹ d)
      left_inv := fun x ↦ by rcases x with d | d <;> simp
      right_inv := fun x ↦ by rcases x with d | d <;> simp }
  have hconj : (Equiv.sumAssoc G.Dart G.Dart G.Dart).permCongr (ρL.sumCongr M.facePerm⁻¹) =
      augRotRaw M := by
    apply Equiv.ext; rintro (d | (d | d)) <;> rfl
  rw [← hconj, Equiv.orbitCount_permCongr, orbitCount_sumCongr, orbitCount_inv]
  congr 1
  -- Bijection between `ρL`-orbits and `M.rot`-orbits:
  have hρL_sq : ∀ (z : ℤ) (d : G.Dart), (ρL ^ (2 * z)) (.inl d) = .inl ((M.rot ^ z) d) := by
    intro z
    have h1 : ∀ d : G.Dart, (ρL ^ (2 : ℤ)) (.inl d) = .inl (M.rot d) := fun d ↦ rfl
    have h1' : ∀ d : G.Dart, (ρL ^ (-2 : ℤ)) (.inl d) = .inl (M.rot⁻¹ d) := fun d ↦ rfl
    induction z using Int.induction_on with
    | zero => intro d; simp
    | succ n ih =>
      intro d
      rw [show (2 : ℤ) * (↑n + 1) = 2 * ↑n + 2 by omega, zpow_add, Equiv.Perm.mul_apply,
        h1, ih, zpow_add_one, Equiv.Perm.mul_apply]
    | pred n ih =>
      intro d
      rw [show (2 : ℤ) * (-↑n - 1) = 2 * (-↑n) + (-2) by omega, zpow_add, Equiv.Perm.mul_apply,
        h1', ih, zpow_sub_one, Equiv.Perm.mul_apply]
  have hproj : ∀ x : G.Dart ⊕ G.Dart,
      M.rot.SameCycle (Sum.elim id id x) (Sum.elim id id (ρL x)) := by
    rintro (d | d)
    · exact ⟨1, rfl⟩
    · exact .rfl
  have hproj_zpow : ∀ (z : ℤ) (x : G.Dart ⊕ G.Dart),
      M.rot.SameCycle (Sum.elim id id x) (Sum.elim id id ((ρL ^ z) x)) := by
    intro z
    induction z using Int.induction_on with
    | zero => intro x; simp only [zpow_zero, Equiv.Perm.one_apply]; exact .rfl
    | succ n ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (hproj x).trans (ih (ρL x))
    | pred n ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have hback := hproj (ρL⁻¹ x)
      have hinv : ρL (ρL⁻¹ x) = x := Equiv.apply_symm_apply ρL x
      rw [hinv] at hback
      exact hback.symm.trans (ih (ρL⁻¹ x))
  let e : Quotient (Equiv.Perm.SameCycle.setoid ρL) ≃
      Quotient (Equiv.Perm.SameCycle.setoid M.rot) :=
    { toFun := Quotient.lift (fun x ↦ ⟦Sum.elim id id x⟧) (fun x y ⟨z, hz⟩ ↦
        Quotient.sound (by rw [← hz]; exact hproj_zpow z x))
      invFun := Quotient.lift (fun d ↦ ⟦.inl d⟧) (fun d₁ d₂ ⟨z, hz⟩ ↦
        Quotient.sound ⟨2 * z, by rw [hρL_sq, hz]⟩)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        rcases x with d | d
        · rfl
        · exact Quotient.sound ⟨-1, rfl⟩
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  exact Nat.card_congr e

private lemma orbitCount_augSymmRaw (M : PlanarMap G) :
    TauCeti.orbitCount (augSymmRaw G) =
      TauCeti.orbitCount G.dartSymmPerm + Nat.card G.Dart := by
  have _ : Finite G.Dart := M.finite_dart
  let swapD : Equiv.Perm (G.Dart ⊕ G.Dart) :=
    { toFun := fun | .inl d => .inr d | .inr d => .inl d
      invFun := fun | .inl d => .inr d | .inr d => .inl d
      left_inv := fun x ↦ by rcases x with d | d <;> rfl
      right_inv := fun x ↦ by rcases x with d | d <;> rfl }
  have heq : augSymmRaw G = G.dartSymmPerm.sumCongr swapD := by
    apply Equiv.ext; rintro (d | (d | d)) <;> rfl
  rw [heq, orbitCount_sumCongr]
  have hpm : TauCeti.IsPerfectMatching swapD :=
    TauCeti.isPerfectMatching_iff.mpr
      ⟨fun x ↦ by rcases x with d | d <;> rfl,
       fun x h ↦ by
         rcases x with d | d
         · exact Sum.inr_ne_inl h
         · exact Sum.inl_ne_inr h⟩
  have h2 := hpm.two_mul_orbitCount
  have hcard : Nat.card (G.Dart ⊕ G.Dart) = 2 * Nat.card G.Dart := by
    rw [Nat.card_sum]; omega
  omega

private def triEquiv (M : PlanarMap G) : G.Dart × Fin 3 ≃ G.Dart ⊕ (G.Dart ⊕ G.Dart) where
  toFun
    | (d, ⟨0, _⟩) => .inl d
    | (d, ⟨1, _⟩) => .inr (.inl (M.facePerm d))
    | (d, ⟨2, _⟩) => .inr (.inr d)
  invFun
    | .inl d => (d, ⟨0, by decide⟩)
    | .inr (.inl e) => (M.facePerm⁻¹ e, ⟨1, by decide⟩)
    | .inr (.inr d) => (d, ⟨2, by decide⟩)
  left_inv p := by
    rcases p with ⟨d, ⟨i, hi⟩⟩
    interval_cases i
    · rfl
    · exact Prod.ext (Equiv.symm_apply_apply M.facePerm d) rfl
    · rfl
  right_inv x := by
    rcases x with d | (e | d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (Equiv.apply_symm_apply M.facePerm e)
    · rfl

omit [Finite V] in
private lemma augFaceRaw_triEquiv (M : PlanarMap G) (d : G.Dart) (i : Fin 3) :
    (augRotRaw M * augSymmRaw G) (triEquiv M (d, i)) =
      triEquiv M (d, ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change augRotRaw M (.inl d.symm) = .inr (.inl (M.facePerm d))
    simp [augRotRaw, M.facePerm_apply]
  · change augRotRaw M (.inr (.inr (M.facePerm d))) = .inr (.inr d)
    exact congrArg (Sum.inr ∘ Sum.inr) (Equiv.symm_apply_apply M.facePerm d)
  · have h0 : (⟨(2 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩ := rfl
    rw [h0]; rfl

private lemma orbitCount_augFaceRaw (M : PlanarMap G) :
    TauCeti.orbitCount (augRotRaw M * augSymmRaw G) = Nat.card G.Dart := by
  have _ : Finite G.Dart := M.finite_dart
  let φ := augRotRaw M * augSymmRaw G
  have hfst : ∀ x : G.Dart ⊕ (G.Dart ⊕ G.Dart),
      ((triEquiv M).symm (φ x)).1 = ((triEquiv M).symm x).1 := by
    intro x
    obtain ⟨⟨d, i⟩, rfl⟩ := (triEquiv M).surjective x
    rw [augFaceRaw_triEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hfst_zpow : ∀ (z : ℤ) (x : G.Dart ⊕ (G.Dart ⊕ G.Dart)),
      ((triEquiv M).symm ((φ ^ z) x)).1 = ((triEquiv M).symm x).1 := by
    intro z
    induction z using Int.induction_on with
    | zero => intro x; simp
    | succ n ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hfst]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have h1 := hfst (φ⁻¹ x)
      simpa using h1.symm
  let e : Quotient (Equiv.Perm.SameCycle.setoid φ) ≃ G.Dart :=
    { toFun := Quotient.lift (fun x ↦ ((triEquiv M).symm x).1)
        (fun x y ⟨z, hz⟩ ↦ by rw [← hz]; exact (hfst_zpow z x).symm)
      invFun := fun d ↦ ⟦.inl d⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        obtain ⟨⟨d, ⟨i, hi⟩⟩, rfl⟩ := (triEquiv M).surjective x
        rw [Quotient.lift_mk, Equiv.symm_apply_apply]
        interval_cases i
        · rfl
        · exact Quotient.sound ⟨1, by
            have h := augFaceRaw_triEquiv M d ⟨0, by decide⟩
            simpa [φ, triEquiv] using h⟩
        · exact Quotient.sound ⟨-1, by
            have h := augFaceRaw_triEquiv M d ⟨2, by decide⟩
            change φ (.inr (.inr d)) = .inl d at h
            rw [zpow_neg_one, ← h]
            exact Equiv.symm_apply_apply φ (.inr (.inr d))⟩
      right_inv := fun _ ↦ rfl }
  rw [TauCeti.orbitCount_def]
  exact Nat.card_congr e

/-- The canonical triangulated combinatorial planar map on `augRadialGraph M` for any finite
`2`-vertex-connected planar map `M : PlanarMap G`. -/
noncomputable def augRadialMap (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    PlanarMap (augRadialGraph M) := by
  have _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let e := augRadialDartEquiv h2 M
  have _ : Fintype (augRadialGraph M).Dart := Fintype.ofEquiv _ e
  let ρ := e.permCongr (augRotRaw M)
  have hsymm : e.permCongr (augSymmRaw G) = (augRadialGraph M).dartSymmPerm := by
    apply Equiv.ext; intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases y with d | (d | d) <;> rfl
  refine PlanarMap.ofDartEulerChar ρ ?_ ?_ ?_
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases y with d | (d | d)
    · exact congrArg Sum.inl (M.rot_fst d)
    · rfl
    · change Sum.inr (faceOf M (M.facePerm⁻¹ d)) = Sum.inr (faceOf M d)
      congr 1
      have h1 := faceOf_facePerm M (M.facePerm⁻¹ d)
      simpa using h1.symm
  · intro x₁ x₂ hfst
    obtain ⟨y₁, rfl⟩ := e.surjective x₁
    obtain ⟨y₂, rfl⟩ := e.surjective x₂
    suffices h : (augRotRaw M).SameCycle y₁ y₂ by
      have hpow_conj : ∀ (z : ℤ) (a : G.Dart ⊕ (G.Dart ⊕ G.Dart)),
          (ρ ^ z) (e a) = e ((augRotRaw M ^ z) a) := by
        intro z
        induction z using Int.induction_on with
        | zero => intro a; simp
        | succ n ih =>
          intro a
          rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          have hstep : ρ (e a) = e (augRotRaw M a) := by
            rw [show ρ = e.permCongr (augRotRaw M) from rfl, Equiv.permCongr_apply,
              Equiv.symm_apply_apply]
          rw [hstep, ih]
        | pred n ih =>
          intro a
          rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          have hstep : ρ⁻¹ (e a) = e ((augRotRaw M)⁻¹ a) := by
            apply ρ.injective
            have h1 : ρ (ρ⁻¹ (e a)) = e a := Equiv.apply_symm_apply ρ (e a)
            have h2' : ρ (e ((augRotRaw M)⁻¹ a)) = e (augRotRaw M ((augRotRaw M)⁻¹ a)) := by
              rw [show ρ = e.permCongr (augRotRaw M) from rfl, Equiv.permCongr_apply,
                Equiv.symm_apply_apply]
            have h3 : augRotRaw M ((augRotRaw M)⁻¹ a) = a := Equiv.apply_symm_apply (augRotRaw M) a
            rw [h1, h2', h3]
          rw [hstep, ih]
      rcases h with ⟨z, hz⟩
      exact ⟨z, by rw [hpow_conj, hz]⟩
    have hrot_sq : ∀ (z : ℤ) (d : G.Dart),
        (augRotRaw M ^ (2 * z)) (.inl d) = .inl ((M.rot ^ z) d) := by
      intro z
      have h1 : ∀ d : G.Dart, (augRotRaw M ^ (2 : ℤ)) (.inl d) = .inl (M.rot d) := fun _ ↦ rfl
      have h1' : ∀ d : G.Dart, (augRotRaw M ^ (-2 : ℤ)) (.inl d) = .inl (M.rot⁻¹ d) := fun _ ↦ rfl
      induction z using Int.induction_on with
      | zero => intro d; simp
      | succ n ih =>
        intro d
        rw [show (2 : ℤ) * (↑n + 1) = 2 * ↑n + 2 by omega, zpow_add, Equiv.Perm.mul_apply,
          h1, ih, zpow_add_one, Equiv.Perm.mul_apply]
      | pred n ih =>
        intro d
        rw [show (2 : ℤ) * (-↑n - 1) = 2 * (-↑n) + (-2) by omega, zpow_add, Equiv.Perm.mul_apply,
          h1', ih, zpow_sub_one, Equiv.Perm.mul_apply]
    have hface_z : ∀ (z : ℤ) (d : G.Dart),
        (augRotRaw M ^ z) (.inr (.inr d)) = .inr (.inr ((M.facePerm ^ (-z)) d)) := by
      intro z
      induction z using Int.induction_on with
      | zero => intro d; simp
      | succ n ih =>
        intro d
        rw [zpow_add_one, Equiv.Perm.mul_apply]
        change (augRotRaw M ^ (n : ℤ)) (.inr (.inr (M.facePerm⁻¹ d))) = _
        rw [ih, show -(↑n + 1 : ℤ) = -↑n - 1 by omega, zpow_sub_one, Equiv.Perm.mul_apply]
      | pred n ih =>
        intro d
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        change (augRotRaw M ^ (-↑n : ℤ)) (.inr (.inr (M.facePerm d))) = _
        rw [ih, show -(-↑n : ℤ) = (n : ℤ) by omega, show -(-↑n - 1 : ℤ) = ↑n + 1 by omega,
          zpow_add_one, Equiv.Perm.mul_apply]
    have hto_inl : ∀ d : G.Dart, (augRotRaw M).SameCycle (.inr (.inl d)) (.inl d) :=
      fun d ↦ ⟨1, rfl⟩
    rcases y₁ with d₁ | (d₁ | d₁) <;> rcases y₂ with d₂ | (d₂ | d₂)
    · obtain ⟨z, hz⟩ := M.sameCycle_of_fst_eq d₁ d₂ (Sum.inl.inj hfst)
      exact ⟨2 * z, by rw [hrot_sq, hz]⟩
    · obtain ⟨z, hz⟩ := M.sameCycle_of_fst_eq d₁ d₂ (Sum.inl.inj hfst)
      have h12 : (augRotRaw M).SameCycle (.inl d₁) (.inl d₂) := ⟨2 * z, by rw [hrot_sq, hz]⟩
      exact h12.trans (hto_inl d₂).symm
    · exact absurd hfst Sum.inl_ne_inr
    · obtain ⟨z, hz⟩ := M.sameCycle_of_fst_eq d₁ d₂ (Sum.inl.inj hfst)
      exact (hto_inl d₁).trans ⟨2 * z, by rw [hrot_sq, hz]⟩
    · obtain ⟨z, hz⟩ := M.sameCycle_of_fst_eq d₁ d₂ (Sum.inl.inj hfst)
      have h12 : (augRotRaw M).SameCycle (.inl d₁) (.inl d₂) := ⟨2 * z, by rw [hrot_sq, hz]⟩
      exact (hto_inl d₁).trans (h12.trans (hto_inl d₂).symm)
    · exact absurd hfst Sum.inl_ne_inr
    · exact absurd hfst Sum.inr_ne_inl
    · exact absurd hfst Sum.inr_ne_inl
    · have hsc : M.SameFace d₁ d₂ := (faceOf_eq_iff M).mp (Sum.inr.inj hfst)
      obtain ⟨z, hz⟩ := hsc
      exact ⟨-z, by rw [hface_z, neg_neg, hz]⟩
  · rw [dartEulerChar_eq_sum_sub_card_mul_right, ← hsymm, ← Equiv.permCongr_mul,
      Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
      orbitCount_augRotRaw, orbitCount_augSymmRaw M, orbitCount_augFaceRaw M]
    have hcard : Fintype.card (augRadialGraph M).Dart = 3 * Nat.card G.Dart := by
      rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Nat.card_eq_fintype_card]
      omega
    have hM := M.euler_eq_two
    have hM_face : TauCeti.orbitCount (G.dartSymmPerm * M.rot) = TauCeti.orbitCount M.facePerm := by
      have hconj : G.dartSymmPerm.permCongr M.facePerm = G.dartSymmPerm * M.rot := by
        apply Equiv.ext; intro d
        change (M.rot d.symm.symm).symm = (M.rot d).symm; simp
      rw [← hconj, Equiv.orbitCount_permCongr]
    omega

/-! ### 3. Triangle Faces, Connectedness, and Planarity of `augRadialGraph M` -/

/-- The triangular face `(.inl d.fst, .inl d.snd, .inr (faceOf M d))` of `augRadialMap h2 M`
associated with a dart `d : G.Dart`. -/
@[expose]
noncomputable def triFace (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    Face (augRadialMap h2 M) :=
  faceOf (augRadialMap h2 M) (gDart M d)

/-- `facePerm` of `augRadialMap h2 M` on `gDart M d` is `outDart M (M.facePerm d)`. -/
theorem augRadialMap_facePerm_gDart (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    (augRadialMap h2 M).facePerm (gDart M d) = outDart M (M.facePerm d) := by
  rw [PlanarMap.facePerm_apply, gDart_symm]
  change (augRadialDartEquiv h2 M)
    (augRotRaw M ((augRadialDartEquiv h2 M).symm (augRadialDartEquiv h2 M (.inl d.symm)))) = _
  rw [Equiv.symm_apply_apply]
  change outDart M (M.rot d.symm) = outDart M (M.facePerm d)
  rw [M.facePerm_apply]

/-- `facePerm` of `augRadialMap h2 M` on `outDart M d` is `inDart M (M.facePerm⁻¹ d)`. -/
theorem augRadialMap_facePerm_outDart (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    (augRadialMap h2 M).facePerm (outDart M d) = inDart M (M.facePerm⁻¹ d) := by
  rw [PlanarMap.facePerm_apply, outDart_symm]
  change (augRadialDartEquiv h2 M)
    (augRotRaw M ((augRadialDartEquiv h2 M).symm (augRadialDartEquiv h2 M (.inr (.inr d))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- `facePerm` of `augRadialMap h2 M` on `inDart M d` is `gDart M d`. -/
theorem augRadialMap_facePerm_inDart (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    (augRadialMap h2 M).facePerm (inDart M d) = gDart M d := by
  rw [PlanarMap.facePerm_apply, inDart_symm]
  change (augRadialDartEquiv h2 M)
    (augRotRaw M ((augRadialDartEquiv h2 M).symm (augRadialDartEquiv h2 M (.inr (.inl d))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Face of `gDart M d` in `augRadialMap h2 M`. -/
@[simp]
theorem faceOf_gDart (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    faceOf (augRadialMap h2 M) (gDart M d) = triFace h2 M d := rfl

/-- Face of `outDart M d` in `augRadialMap h2 M`. -/
@[simp]
theorem faceOf_outDart (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    faceOf (augRadialMap h2 M) (outDart M d) = triFace h2 M (M.facePerm⁻¹ d) := by
  have h1 := augRadialMap_facePerm_gDart h2 M (M.facePerm⁻¹ d)
  have h2' : M.facePerm (M.facePerm⁻¹ d) = d := Equiv.apply_symm_apply M.facePerm d
  rw [h2'] at h1
  rw [← h1, faceOf_facePerm]; rfl

/-- Face of `inDart M d` in `augRadialMap h2 M`. -/
@[simp]
theorem faceOf_inDart (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    faceOf (augRadialMap h2 M) (inDart M d) = triFace h2 M d := by
  rw [← faceOf_facePerm (augRadialMap h2 M) (inDart M d), augRadialMap_facePerm_inDart]; rfl

/-- `triFace h2 M : G.Dart → Face (augRadialMap h2 M)` is a bijection. -/
theorem triFace_bijective (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    Function.Bijective (triFace h2 M) := by
  let e := augRadialDartEquiv h2 M
  have hconj : ∀ x : (augRadialGraph M).Dart,
      (augRadialMap h2 M).facePerm x = e ((augRotRaw M * augSymmRaw G) (e.symm x)) := by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply]
    rcases y with d | (d | d)
    · exact augRadialMap_facePerm_gDart h2 M d
    · exact augRadialMap_facePerm_outDart h2 M d
    · exact augRadialMap_facePerm_inDart h2 M d
  constructor
  · intro d₁ d₂ heq
    have hsc : (augRadialMap h2 M).SameFace (gDart M d₁) (gDart M d₂) :=
      (faceOf_eq_iff _).mp heq
    have hfst : ∀ x : (augRadialGraph M).Dart,
        ((triEquiv M).symm (e.symm ((augRadialMap h2 M).facePerm x))).1 =
          ((triEquiv M).symm (e.symm x)).1 := by
      intro x
      rw [hconj, Equiv.symm_apply_apply]
      obtain ⟨⟨d, i⟩, hd⟩ := (triEquiv M).surjective (e.symm x)
      rw [← hd, augFaceRaw_triEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hfst_z : ∀ (z : ℤ) (x : (augRadialGraph M).Dart),
        ((triEquiv M).symm (e.symm (((augRadialMap h2 M).facePerm ^ z) x))).1 =
          ((triEquiv M).symm (e.symm x)).1 := by
      intro z
      induction z using Int.induction_on with
      | zero => intro x; simp
      | succ n ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hfst]
      | pred n ih =>
        intro x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
        have h1 := hfst ((augRadialMap h2 M).facePerm⁻¹ x)
        simpa using h1.symm
    rcases hsc with ⟨z, hz⟩
    have hres := hfst_z z (gDart M d₁)
    rw [hz] at hres
    change ((triEquiv M).symm (e.symm (e (.inl d₂)))).1 =
      ((triEquiv M).symm (e.symm (e (.inl d₁)))).1 at hres
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hres
    exact hres.symm
  · intro F
    obtain ⟨x, rfl⟩ := faceOf_surjective (augRadialMap h2 M) F
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with d | (d | d)
    · exact ⟨d, rfl⟩
    · exact ⟨M.facePerm⁻¹ d, (faceOf_outDart h2 M d).symm⟩
    · exact ⟨d, (faceOf_inDart h2 M d).symm⟩

/-- Every dart `x` of `augRadialMap h2 M` lying on `triFace h2 M d` is one of the three triangle
darts `gDart M d`, `outDart M (M.facePerm d)`, or `inDart M d`. -/
theorem eq_tri_dart_of_faceOf_eq_triFace (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    {d : G.Dart} {x : (augRadialGraph M).Dart}
    (hx : faceOf (augRadialMap h2 M) x = triFace h2 M d) :
    x = gDart M d ∨ x = outDart M (M.facePerm d) ∨ x = inDart M d := by
  obtain ⟨y, rfl⟩ := (augRadialDartEquiv h2 M).surjective x
  rcases y with e | (e | e)
  · left
    have : e = d := (triFace_bijective h2 M).1 hx
    subst this; rfl
  · right; left
    rw [show (augRadialDartEquiv h2 M) (.inr (.inl e)) = outDart M e from rfl,
      faceOf_outDart] at hx
    have h1 : M.facePerm⁻¹ e = d := (triFace_bijective h2 M).1 hx
    have h2' : e = M.facePerm d := by rw [← h1]; exact (Equiv.apply_symm_apply M.facePerm e).symm
    subst h2'; rfl
  · right; right
    rw [show (augRadialDartEquiv h2 M) (.inr (.inr e)) = inDart M e from rfl,
      faceOf_inDart] at hx
    have : e = d := (triFace_bijective h2 M).1 hx
    subst this; rfl

/-- The vertices of `augRadialGraph M` incident to `triFace h2 M d` are precisely
`.inl d.fst`, `.inl d.snd`, and `.inr (faceOf M d)`. -/
theorem vertexIncidentFace_triFace_iff (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    (d : G.Dart) (x : V ⊕ Face M) :
    VertexIncidentFace (augRadialMap h2 M) x (triFace h2 M d) ↔
      x = .inl d.fst ∨ x = .inl d.snd ∨ x = .inr (faceOf M d) := by
  rw [vertexIncidentFace_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases eq_tri_dart_of_faceOf_eq_triFace h2 M he with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (congrArg Sum.inl (M.facePerm_fst d)))
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨gDart M d, rfl, rfl⟩
    · exact ⟨outDart M (M.facePerm d),
        by rw [faceOf_outDart, show M.facePerm⁻¹ (M.facePerm d) = d from
          Equiv.symm_apply_apply M.facePerm d],
        congrArg Sum.inl (M.facePerm_fst d)⟩
    · exact ⟨inDart M d, faceOf_inDart h2 M d, rfl⟩

omit [Finite V] in
/-- `augRadialGraph M` is connected whenever `G` is `2`-vertex-connected. -/
theorem augRadialGraph_connected (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    (augRadialGraph M).Connected := by
  have hconn : G.Connected := h2.connected (by decide)
  have hne : Nonempty V := hconn.nonempty
  refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨.inl hne.some⟩
  have hinl : ∀ u v : V, (augRadialGraph M).Reachable (.inl u) (.inl v) := fun u v ↦ by
    obtain ⟨p⟩ := hconn.preconnected u v
    exact ⟨p.map ⟨Sum.inl, fun hab ↦ hab⟩⟩
  rcases x with u | f <;> rcases y with v | g
  · exact hinl u v
  · obtain ⟨d, rfl⟩ := faceOf_surjective M g
    exact (hinl u d.fst).trans (Adj.reachable (vertexIncidentFace_fst M d))
  · obtain ⟨d, rfl⟩ := faceOf_surjective M f
    exact (Adj.reachable (vertexIncidentFace_fst M d)).symm.trans (hinl d.fst v)
  · obtain ⟨d₁, rfl⟩ := faceOf_surjective M f
    obtain ⟨d₂, rfl⟩ := faceOf_surjective M g
    exact ((Adj.reachable (vertexIncidentFace_fst M d₁)).symm.trans (hinl d₁.fst d₂.fst)).trans
      (Adj.reachable (vertexIncidentFace_fst M d₂))

/-- The augmented radial graph `R(G)` of any finite `2`-vertex-connected planar map is Wagner
planar. -/
theorem augRadialGraph_isWagnerPlanar (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    (augRadialGraph M).IsWagnerPlanar := by
  have _ : Finite (Face M) := finite_face M
  have hconn := augRadialGraph_connected h2 M
  have hneV : Nonempty V := (h2.connected (by decide)).nonempty
  obtain ⟨u, _, hadj⟩ := h2.exists_adj_compl_of_two hneV.some hneV.some
  exact planarMap_isWagnerPlanar (augRadialMap h2 M) hconn ⟨gDart M ⟨(hneV.some, u), hadj⟩⟩

/-- The radial graph `Λ(G)` of any finite `2`-vertex-connected planar map is Wagner planar. -/
theorem radialGraph_isWagnerPlanar (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    (radialGraph M).IsWagnerPlanar :=
  isWagnerPlanar_of_le (radialGraph_le_augRadialGraph M) (augRadialGraph_isWagnerPlanar h2 M)

end AugRadialMapConstruction

end Papers.arxiv_2607_13677
