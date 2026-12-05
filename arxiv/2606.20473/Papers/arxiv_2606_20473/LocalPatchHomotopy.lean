module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.CaterpillarFlipTrace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Chord-Isolated Local Patch Verifier for Flip-Groupoid Homotopies

This module builds a computable local patch homotopy engine (`IsPatchState`, `stepPatch_preserves`,
`applyPatchMove`, `checkHomotopy`, `checkHomotopy_sound`) certifying that closed local diagonal-flip
loops reduce to the identity morphism in `AbstractFlipGroupoid`.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry

private lemma mk_congr {V : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    {h1 : a₁ ≠ b₁} {h2 : b₁ ≠ c₁} {h3 : c₁ ≠ a₁}
    {h1' : a₂ ≠ b₂} {h2' : b₂ ≠ c₂} {h3' : c₂ ≠ a₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3 = OrientedTriangle.mk a₂ b₂ c₂ h1' h2' h3' := by
  subst ha hb hc; rfl

/-! ### 1. Local Patch Invariant and Flip Preservation -/

/-- A local oriented triangle `(a, b, c)` on `Fin m`. -/
abbrev PatchTri (m : ℕ) := Fin m × Fin m × Fin m

/-- Whether `(a, b, c)` is in canonical minimum-first cyclic form (`a < b`, `a < c`, `b ≠ c`). -/
@[expose] def isNormTri {m : ℕ} (t : PatchTri m) : Bool :=
  decide (t.1 < t.2.1) && decide (t.1 < t.2.2) && (t.2.1 != t.2.2)

theorem isNormTri_def {m : ℕ} (t : PatchTri m) :
    isNormTri t = (decide (t.1 < t.2.1) && decide (t.1 < t.2.2) && (t.2.1 != t.2.2)) := rfl

/-- Normalize `(a, b, c)` by rotating its smallest vertex to the first slot. -/
@[expose] def normTri {m : ℕ} (a b c : Fin m) : PatchTri m :=
  if a ≤ b && a ≤ c then (a, b, c)
  else if b ≤ a && b ≤ c then (b, c, a)
  else (c, a, b)

/-- Whether `(x, y)` is an undirected edge of `t : PatchTri m`. -/
@[expose] def patchTriHasEdge {m : ℕ} (t : PatchTri m) (x y : Fin m) : Bool :=
  ((t.1 == x && t.2.1 == y) || (t.2.1 == x && t.1 == y)) ||
  ((t.2.1 == x && t.2.2 == y) || (t.2.2 == x && t.2.1 == y)) ||
  ((t.2.2 == x && t.1 == y) || (t.1 == x && t.2.2 == y))

theorem patchTriHasEdge_def {m : ℕ} (t : PatchTri m) (x y : Fin m) :
    patchTriHasEdge t x y =
      (((t.1 == x && t.2.1 == y) || (t.2.1 == x && t.1 == y)) ||
       ((t.2.1 == x && t.2.2 == y) || (t.2.2 == x && t.2.1 == y)) ||
       ((t.2.2 == x && t.1 == y) || (t.1 == x && t.2.2 == y))) := rfl

/-- Whether `(x, y)` is in the forbidden undirected chord list `forb`. -/
@[expose] def forbHas {m : ℕ} (x y : Fin m) (forb : List (Fin m × Fin m)) : Bool :=
  forb.any fun e ↦ (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x)

theorem forbHas_def {m : ℕ} (x y : Fin m) (forb : List (Fin m × Fin m)) :
    forbHas x y forb = forb.any fun e ↦ (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x) := rfl

/-- Lift a local `PatchTri m` to `OrientedTriangle (Fin k)` along `emb : Fin m ↪ Fin k`. -/
@[expose] def liftNormTri {m k : ℕ} (emb : Fin m ↪ Fin k) (p : PatchTri m) :
    Option (OrientedTriangle (Fin k)) :=
  if h1 : p.1 ≠ p.2.1 then
    if h2 : p.2.1 ≠ p.2.2 then
      if h3 : p.2.2 ≠ p.1 then
        some (OrientedTriangle.mk (emb p.1) (emb p.2.1) (emb p.2.2)
          (emb.injective.ne h1) (emb.injective.ne h2) (emb.injective.ne h3))
      else none
    else none
  else none

theorem liftNormTri_def {m k : ℕ} (emb : Fin m ↪ Fin k) (p : PatchTri m) :
    liftNormTri emb p =
      if h1 : p.1 ≠ p.2.1 then
        if h2 : p.2.1 ≠ p.2.2 then
          if h3 : p.2.2 ≠ p.1 then
            some (OrientedTriangle.mk (emb p.1) (emb p.2.1) (emb p.2.2)
              (emb.injective.ne h1) (emb.injective.ne h2) (emb.injective.ne h3))
          else none
        else none
      else none := rfl

theorem isNormTri_normTri {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    isNormTri (normTri a b c) = true := by
  unfold normTri isNormTri
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1 ⊢
    exact ⟨⟨lt_of_le_of_ne h1.1 hab, lt_of_le_of_ne h1.2 hca.symm⟩, hbc⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h2 ⊢
    exact ⟨⟨lt_of_le_of_ne h2.2 hbc, lt_of_le_of_ne h2.1 hab.symm⟩, hca⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le] at h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨by omega, by omega⟩, hab⟩

theorem liftNormTri_normTri {m k : ℕ} (emb : Fin m ↪ Fin k) {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    liftNormTri emb (normTri a b c) =
      some (OrientedTriangle.mk (emb a) (emb b) (emb c)
        (emb.injective.ne hab) (emb.injective.ne hbc) (emb.injective.ne hca)) := by
  unfold normTri liftNormTri
  split_ifs with h1 h2
  · rfl
  · exact congrArg some (OrientedTriangle.mk_cyclic _ _ _ _ _ _).symm
  · exact congrArg some (OrientedTriangle.mk_cyclic (emb c) (emb a) (emb b) _ _ _)

theorem liftNormTri_inj {m k : ℕ} (emb : Fin m ↪ Fin k) {p₁ p₂ : PatchTri m}
    {t : OrientedTriangle (Fin k)}
    (hn1 : isNormTri p₁ = true) (hn2 : isNormTri p₂ = true)
    (hl1 : liftNormTri emb p₁ = some t) (hl2 : liftNormTri emb p₂ = some t) :
    p₁ = p₂ := by
  rcases p₁ with ⟨a₁, b₁, c₁⟩; rcases p₂ with ⟨a₂, b₂, c₂⟩
  simp only [isNormTri, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn1 hn2
  dsimp only [liftNormTri] at hl1 hl2
  split_ifs at hl1
  split_ifs at hl2
  have hmk := Option.some.inj (hl1.trans hl2.symm)
  rw [orientedTriangle_mk_eq_mk_iff] at hmk
  rcases hmk with ⟨e1, e2, e3⟩ | ⟨e1, _, e3⟩ | ⟨e1, e2, _⟩
  · exact Prod.ext (emb.injective e1) (Prod.ext (emb.injective e2) (emb.injective e3))
  · exfalso; have := emb.injective e1; have := emb.injective e3; omega
  · exfalso; have := emb.injective e1; have := emb.injective e2; omega

theorem patchTriHasEdge_iff_lift {m k : ℕ} (emb : Fin m ↪ Fin k) {p : PatchTri m}
    {t : OrientedTriangle (Fin k)} (hl : liftNormTri emb p = some t) (x y : Fin m) :
    patchTriHasEdge p x y = true ↔ s(emb x, emb y) ∈ t.edges := by
  rcases p with ⟨a, b, c⟩
  unfold liftNormTri at hl
  split_ifs at hl with h1 h2 h3
  cases hl
  simp only [patchTriHasEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    OrientedTriangle.mk_mem_edges_iff, OrientedTriangle.hasDirectedEdge_mk, emb.injective.eq_iff]
  constructor
  · rintro (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
      simp
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
      simp

theorem patchTriHasEdge_normTri {m k : ℕ} (emb : Fin m ↪ Fin k) {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (x y : Fin m) :
    patchTriHasEdge (normTri a b c) x y = true ↔
      s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, a) := by
  rw [patchTriHasEdge_iff_lift emb (liftNormTri_normTri emb hab hbc hca),
    OrientedTriangle.mk_mem_edges_iff, OrientedTriangle.hasDirectedEdge_mk,
    OrientedTriangle.hasDirectedEdge_mk]
  simp only [emb.injective.eq_iff, Sym2.eq_iff]
  tauto

/-- Chord-isolated patch invariant relating a local triangle list `P : List (PatchTri m)` to a
global `H : FlipTriangulation n outer`. -/
@[expose] def IsPatchState {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (emb : Fin m ↪ Fin (n + 3)) (forb : List (Fin m × Fin m))
    (R : Finset (OrientedTriangle (Fin (n + 3))))
    (P : List (PatchTri m)) (H : FlipTriangulation n outer) : Prop :=
  (∀ p ∈ P, isNormTri p = true) ∧
  (∀ t, t ∈ H.tri.tris ↔ t ∈ R ∨ ∃ p ∈ P, liftNormTri emb p = some t) ∧
  (∀ t ∈ R, ∀ p ∈ P, liftNormTri emb p ≠ some t) ∧
  (∀ x y : Fin m, x ≠ y → s(emb x, emb y) ∈ H.tri.edges →
    forbHas x y forb = true ∨ ∃ p ∈ P, patchTriHasEdge p x y = true)

/-- Boolean equality of local patches as sets. -/
@[expose] def samePatch {m : ℕ} (P₁ P₂ : List (PatchTri m)) : Bool :=
  P₁.all (· ∈ P₂) && P₂.all (· ∈ P₁)

theorem samePatch_symm {m : ℕ} {P₁ P₂ : List (PatchTri m)} (h : samePatch P₁ P₂ = true) :
    samePatch P₂ P₁ = true := by
  simp only [samePatch, Bool.and_eq_true] at h ⊢
  exact ⟨h.2, h.1⟩

theorem samePatch_trans {m : ℕ} {P₁ P₂ P₃ : List (PatchTri m)}
    (h1 : samePatch P₁ P₂ = true) (h2 : samePatch P₂ P₃ = true) :
    samePatch P₁ P₃ = true := by
  simp only [samePatch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  exact ⟨fun x hx ↦ h2.1 x (h1.1 x hx), fun x hx ↦ h1.2 x (h2.2 x hx)⟩

theorem eq_of_isPatchState_samePatch {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P₁ P₂ : List (PatchTri m)} {H₁ H₂ : FlipTriangulation n outer}
    (hs₁ : IsPatchState emb forb R P₁ H₁) (hs₂ : IsPatchState emb forb R P₂ H₂)
    (heq : samePatch P₁ P₂ = true) :
    H₁ = H₂ := by
  simp only [samePatch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at heq
  apply FlipTriangulation.ext
  apply extStrictTriangulation (H₁.outer_eq.trans H₂.outer_eq.symm)
  ext t
  rw [hs₁.2.1, hs₂.2.1]
  exact or_congr Iff.rfl ⟨fun ⟨p, hp, hl⟩ ↦ ⟨p, heq.1 p hp, hl⟩,
    fun ⟨p, hp, hl⟩ ↦ ⟨p, heq.2 p hp, hl⟩⟩

theorem samePatch_of_isPatchState {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P₁ P₂ : List (PatchTri m)} {H : FlipTriangulation n outer}
    (hs₁ : IsPatchState emb forb R P₁ H) (hs₂ : IsPatchState emb forb R P₂ H) :
    samePatch P₁ P₂ = true := by
  have sub : ∀ {A B : List (PatchTri m)},
      IsPatchState emb forb R A H → IsPatchState emb forb R B H →
      ∀ p ∈ A, p ∈ B := by
    intro A B hA hB p hp
    have hn := hA.1 p hp
    rcases hlp : liftNormTri emb p with _ | t
    · simp only [isNormTri, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
      simp [liftNormTri, hn.1.1.ne, hn.2, hn.1.2.ne'] at hlp
    · have ht_in : t ∈ H.tri.tris := (hA.2.1 t).mpr (Or.inr ⟨p, hp, hlp⟩)
      rcases (hB.2.1 t).mp ht_in with hr | ⟨p', hp', hlp'⟩
      · exact absurd hlp (hA.2.2.1 t hr p hp)
      · exact liftNormTri_inj emb hn (hB.1 p' hp') hlp hlp' ▸ hp'
  simp only [samePatch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨sub hs₁ hs₂, sub hs₂ hs₁⟩

/-- Computable local flip guard on `(forb, P, q)`. -/
@[expose] def validPatchFlip {m : ℕ} (forb : List (Fin m × Fin m))
    (P : List (PatchTri m)) (q : Quad m) : Bool :=
  let (u, v, w, z) := q
  (u != v) && (v != w) && (w != u) && (w != z) && (z != u) && (v != z) &&
    decide (normTri u v w ∈ P) && decide (normTri u w z ∈ P) &&
    !(forbHas v z forb) && P.all (fun p ↦ !(patchTriHasEdge p v z))

/-- Computable local patch transition under `q`. -/
@[expose] def stepPatch {m : ℕ} (P : List (PatchTri m)) (q : Quad m) : List (PatchTri m) :=
  let (u, v, w, z) := q
  normTri u v z :: normTri v w z ::
    P.filter (fun p ↦ p != normTri u v w && p != normTri u w z)

theorem stepPatch_preserves {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P : List (PatchTri m)} {H : FlipTriangulation n outer}
    (hs : IsPatchState emb forb R P H) {q : Quad m} (hv : validPatchFlip forb P q = true) :
    ∃ hq : ValidGlobalFlip H (mapQuad emb q),
      IsPatchState emb forb R (stepPatch P q) (stepGlobalFlip H (mapQuad emb q) hq) := by
  rcases q with ⟨u, v, w, z⟩
  simp only [validPatchFlip, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    Bool.not_eq_true', List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨huv, hvw⟩, hwu⟩, hwz⟩, hzu⟩, hvz⟩, hm1⟩, hm2⟩, hnf⟩, hne_edge⟩ := hv
  obtain ⟨hnorm, htris, hdisjR, hchords⟩ := hs
  have hl1 := liftNormTri_normTri emb huv hvw hwu
  have hl2 := liftNormTri_normTri emb hwu.symm hwz hzu
  have hl1' := liftNormTri_normTri emb huv hvz hzu
  have hl2' := liftNormTri_normTri emb hvw hwz hvz.symm
  have ht1_in : OrientedTriangle.mk (emb u) (emb v) (emb w)
      (emb.injective.ne huv) (emb.injective.ne hvw) (emb.injective.ne hwu) ∈ H.tri.tris :=
    (htris _).mpr (Or.inr ⟨_, hm1, hl1⟩)
  have ht2_in : OrientedTriangle.mk (emb u) (emb w) (emb z)
      (emb.injective.ne hwu.symm) (emb.injective.ne hwz) (emb.injective.ne hzu) ∈ H.tri.tris :=
    (htris _).mpr (Or.inr ⟨_, hm2, hl2⟩)
  have hvz_not : s(emb v, emb z) ∉ H.tri.edges := by
    intro he
    rcases hchords v z hvz he with hf | ⟨p, hp, hpe⟩
    · exact absurd hf (by simp [hnf])
    · exact absurd hpe (by simp [hne_edge p hp])
  have hq : ValidGlobalFlip H (mapQuad emb (u, v, w, z)) :=
    ⟨emb.injective.ne huv, emb.injective.ne hvw, emb.injective.ne hwu,
     emb.injective.ne hwz, emb.injective.ne hzu, emb.injective.ne hvz,
     ht1_in, ht2_in, hvz_not⟩
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [stepPatch, List.mem_cons, List.mem_filter] at hp
    rcases hp with rfl | rfl | ⟨hpP, -⟩
    · exact isNormTri_normTri huv hvz hzu
    · exact isNormTri_normTri hvw hwz hvz.symm
    · exact hnorm p hpP
  · intro t
    simp only [stepGlobalFlip_tri, flipStrictTriangulation_tris, Finset.mem_insert,
      Finset.mem_erase, stepPatch, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro (rfl | rfl | ⟨hne2, hne1, ht_old⟩)
      · exact Or.inr ⟨normTri u v z, Or.inl rfl, hl1'⟩
      · exact Or.inr ⟨normTri v w z, Or.inr (Or.inl rfl), hl2'⟩
      · rcases (htris t).mp ht_old with hr | ⟨p, hp, hlp⟩
        · exact Or.inl hr
        · refine Or.inr ⟨p, Or.inr (Or.inr ⟨hp, ?_, ?_⟩), hlp⟩
          · intro heq; subst heq; exact hne1 (Option.some.inj (hlp.symm.trans hl1))
          · intro heq; subst heq; exact hne2 (Option.some.inj (hlp.symm.trans hl2))
    · rintro (hr | ⟨p, rfl | rfl | ⟨hp, hp1, hp2⟩, hlp⟩)
      · exact Or.inr (Or.inr ⟨fun h ↦ hdisjR t hr _ hm2 (h ▸ hl2),
          fun h ↦ hdisjR t hr _ hm1 (h ▸ hl1), (htris t).mpr (Or.inl hr)⟩)
      · exact Or.inl (Option.some.inj (hlp.symm.trans hl1'))
      · exact Or.inr (Or.inl (Option.some.inj (hlp.symm.trans hl2')))
      · refine Or.inr (Or.inr ⟨?_, ?_, (htris t).mpr (Or.inr ⟨p, hp, hlp⟩)⟩)
        · intro ht_eq
          exact hp2 (liftNormTri_inj emb (hnorm p hp) (isNormTri_normTri hwu.symm hwz hzu)
            (ht_eq ▸ hlp) hl2)
        · intro ht_eq
          exact hp1 (liftNormTri_inj emb (hnorm p hp) (isNormTri_normTri huv hvw hwu)
            (ht_eq ▸ hlp) hl1)
  · intro t hr p hp hlp
    simp only [stepPatch, List.mem_cons, List.mem_filter] at hp
    rcases hp with rfl | rfl | ⟨hpP, -⟩
    · have ht_eq := Option.some.inj (hlp.symm.trans hl1')
      exact hvz_not (H.tri.tri_edges_subset _ ((htris t).mpr (Or.inl hr)) (ht_eq ▸ by simp))
    · have ht_eq := Option.some.inj (hlp.symm.trans hl2')
      exact hvz_not (H.tri.tri_edges_subset _ ((htris t).mpr (Or.inl hr)) (ht_eq ▸ by simp))
    · exact hdisjR t hr p hpP hlp
  · intro x y hxy he
    simp only [stepGlobalFlip_tri, flipStrictTriangulation_edges, Finset.mem_insert,
      Finset.mem_erase] at he
    rcases he with he_vz | ⟨hne_uw, he_old⟩
    · right
      refine ⟨normTri u v z, List.mem_cons_self, ?_⟩
      rw [patchTriHasEdge_normTri emb huv hvz hzu]
      rcases Sym2.eq_iff.mp he_vz with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have rx := emb.injective hx; have ry := emb.injective hy
        subst rx ry; exact Or.inr (Or.inl rfl)
      · have rx := emb.injective hx; have ry := emb.injective hy
        subst rx ry; exact Or.inr (Or.inl Sym2.eq_swap)
    · have hxy_ne_uw : s(x, y) ≠ s(u, w) := fun h ↦ by
        dsimp only [mapQuad_def] at hne_uw
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_uw rfl
        · exact hne_uw Sym2.eq_swap
      rcases hchords x y hxy he_old with hf | ⟨p, hp, hpe⟩
      · exact Or.inl hf
      · right
        by_cases hp1 : p = normTri u v w
        · subst hp1
          rw [patchTriHasEdge_normTri emb huv hvw hwu] at hpe
          rcases hpe with heq | heq | heq
          · exact ⟨normTri u v z, List.mem_cons_self,
              (patchTriHasEdge_normTri emb huv hvz hzu x y).mpr (Or.inl heq)⟩
          · exact ⟨normTri v w z, List.mem_cons_of_mem _ List.mem_cons_self,
              (patchTriHasEdge_normTri emb hvw hwz hvz.symm x y).mpr (Or.inl heq)⟩
          · exact absurd (heq.trans Sym2.eq_swap) hxy_ne_uw
        · by_cases hp2 : p = normTri u w z
          · subst hp2
            rw [patchTriHasEdge_normTri emb hwu.symm hwz hzu] at hpe
            rcases hpe with heq | heq | heq
            · exact absurd heq hxy_ne_uw
            · exact ⟨normTri v w z, List.mem_cons_of_mem _ List.mem_cons_self,
                (patchTriHasEdge_normTri emb hvw hwz hvz.symm x y).mpr (Or.inr (Or.inl heq))⟩
            · exact ⟨normTri u v z, List.mem_cons_self,
                (patchTriHasEdge_normTri emb huv hvz hzu x y).mpr (Or.inr (Or.inr heq))⟩
          · refine ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_), hpe⟩
            simp [List.mem_filter, hp, hp1, hp2]

/-- Evaluate a local quad sequence `qs` from `P`, returning `none` if any step fails
`validPatchFlip`. -/
@[expose] def evalPatchWalk {m : ℕ} (forb : List (Fin m × Fin m)) :
    List (PatchTri m) → List (Quad m) → Option (List (PatchTri m))
  | P, [] => some P
  | P, q :: qs =>
      if validPatchFlip forb P q then evalPatchWalk forb (stepPatch P q) qs else none

theorem liftPatchWalk {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P₀ P_end : List (PatchTri m)} {H₀ : FlipTriangulation n outer}
    (hs₀ : IsPatchState emb forb R P₀ H₀) (qs : List (Quad m))
    (hev : evalPatchWalk forb P₀ qs = some P_end) :
    ∃ (H_end : FlipTriangulation n outer),
      IsPatchState emb forb R P_end H_end ∧
      Nonempty (GlobalQuadTrace H₀ (qs.map (mapQuad emb)) H_end) := by
  induction qs generalizing P₀ H₀ with
  | nil =>
    cases hev
    exact ⟨H₀, hs₀, ⟨.nil H₀⟩⟩
  | cons q rqs ih =>
    simp only [evalPatchWalk] at hev
    split_ifs at hev with hv
    obtain ⟨hq, hs₁⟩ := stepPatch_preserves hs₀ hv
    obtain ⟨H_end, hs_end, ⟨tr_rest⟩⟩ := ih hs₁ hev
    exact ⟨H_end, hs_end, ⟨.cons hq tr_rest⟩⟩

/-! ### 2. Local Homotopy Moves and Groupoid Soundness -/

/-- Elementary homotopy move on a local quad sequence `List (Quad m)`. -/
inductive PatchMove (m : ℕ)
  | cancel (idx : ℕ)
  | square (idx : ℕ) (q₁' q₂' : Quad m)
  | pentFwd (idx : ℕ) (vp : Fin m × Fin m × Fin m × Fin m × Fin m)
  | pentRev (idx : ℕ) (vp : Fin m × Fin m × Fin m × Fin m × Fin m)

/-- Vertex indexing of a 5-tuple `vp` on `Fin 5`. -/
@[expose] def pentVertFun {m : ℕ} (vp : Fin m × Fin m × Fin m × Fin m × Fin m) : Fin 5 → Fin m :=
  ![vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2]

/-- `s`-th flip quad of the 5-cycle around `vp`. -/
@[expose] def pentQuadAt {m : ℕ} (vp : Fin m × Fin m × Fin m × Fin m × Fin m) (s : Fin 5) :
    Quad m :=
  let f := pentVertFun vp
  (f (3 * s), f (3 * s + 1), f (3 * s + 2), f (3 * s + 3))

/-- Pairwise distinctness check on a 5-tuple `vp`. -/
@[expose] def fiveDistinct {m : ℕ} (vp : Fin m × Fin m × Fin m × Fin m × Fin m) : Bool :=
  [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup

private lemma injective_pentVertFun {m : ℕ} {vp : Fin m × Fin m × Fin m × Fin m × Fin m}
    (hd : fiveDistinct vp = true) :
    Function.Injective (pentVertFun vp) := by
  simp only [fiveDistinct, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, decide_eq_true_eq] at hd
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [pentVertFun]

/-- Apply a checked `PatchMove` to `qs : List (Quad m)`. -/
@[expose] def applyPatchMove {m : ℕ} (forb : List (Fin m × Fin m)) (P₀ : List (PatchTri m))
    (qs : List (Quad m)) (mv : PatchMove m) : Option (List (Quad m)) :=
  match mv with
  | .cancel idx =>
      let pre := qs.take idx
      match qs.drop idx with
      | q₁ :: q₂ :: suf =>
          match evalPatchWalk forb P₀ pre with
          | some P =>
              if validPatchFlip forb P q₁ &&
                  validPatchFlip forb (stepPatch P q₁) q₂ &&
                  sameQuad q₂ (revQuad q₁) then
                some (pre ++ suf)
              else none
          | none => none
      | _ => none
  | .square idx q₁' q₂' =>
      let pre := qs.take idx
      match qs.drop idx with
      | q₁ :: q₂ :: suf =>
          match evalPatchWalk forb P₀ pre with
          | some P =>
              let t1a := normTri q₁.1 q₁.2.1 q₁.2.2.1
              let t1b := normTri q₁.1 q₁.2.2.1 q₁.2.2.2
              let t2a := normTri q₁'.1 q₁'.2.1 q₁'.2.2.1
              let t2b := normTri q₁'.1 q₁'.2.2.1 q₁'.2.2.2
              if sameQuad q₁ q₂' && sameQuad q₂ q₁' &&
                  (t1a != t2a) && (t1a != t2b) && (t1b != t2a) && (t1b != t2b) &&
                  validPatchFlip forb P q₁ &&
                  validPatchFlip forb (stepPatch P q₁) q₂ &&
                  validPatchFlip forb P q₁' &&
                  validPatchFlip forb (stepPatch P q₁') q₂' &&
                  samePatch (stepPatch (stepPatch P q₁) q₂)
                    (stepPatch (stepPatch P q₁') q₂') then
                some (pre ++ q₁' :: q₂' :: suf)
              else none
          | none => none
      | _ => none
  | .pentFwd idx vp =>
      let pre := qs.take idx
      match qs.drop idx with
      | q₀ :: q₁ :: q₂ :: suf =>
          match evalPatchWalk forb P₀ pre with
          | some P =>
              let pq0 := pentQuadAt vp 0; let pq1 := pentQuadAt vp 1
              let pq2 := pentQuadAt vp 2; let pq3 := pentQuadAt vp 3
              let pq4 := pentQuadAt vp 4
              let r₁ := revQuad pq4; let r₂ := revQuad pq3
              let P₁ := stepPatch P pq0; let P₂ := stepPatch P₁ pq1
              let P₃ := stepPatch P₂ pq2; let P₄ := stepPatch P₃ pq3
              let P₅ := stepPatch P₄ pq4
              if fiveDistinct vp &&
                  sameQuad q₀ pq0 && sameQuad q₁ pq1 && sameQuad q₂ pq2 &&
                  validPatchFlip forb P pq0 && validPatchFlip forb P₁ pq1 &&
                  validPatchFlip forb P₂ pq2 && validPatchFlip forb P₃ pq3 &&
                  validPatchFlip forb P₄ pq4 && samePatch P₅ P &&
                  validPatchFlip forb P r₁ && validPatchFlip forb (stepPatch P r₁) r₂ &&
                  samePatch (stepPatch (stepPatch (stepPatch P q₀) q₁) q₂)
                    (stepPatch (stepPatch P r₁) r₂) then
                some (pre ++ r₁ :: r₂ :: suf)
              else none
          | none => none
      | _ => none
  | .pentRev idx vp =>
      let pre := qs.take idx
      match qs.drop idx with
      | q₀ :: q₁ :: q₂ :: suf =>
          match evalPatchWalk forb P₀ pre with
          | some P =>
              let pq0 := pentQuadAt vp 0; let pq1 := pentQuadAt vp 1
              let pq2 := pentQuadAt vp 2; let pq3 := pentQuadAt vp 3
              let pq4 := pentQuadAt vp 4
              let P₄ := stepPatch P pq3; let P₃ := stepPatch P₄ pq4
              let P₂ := stepPatch P₃ pq0; let P₁ := stepPatch P₂ pq1
              let P_end := stepPatch P₁ pq2
              if fiveDistinct vp &&
                  sameQuad q₀ (revQuad pq2) && sameQuad q₁ (revQuad pq1) &&
                  sameQuad q₂ (revQuad pq0) &&
                  validPatchFlip forb P q₀ && validPatchFlip forb (stepPatch P q₀) q₁ &&
                  validPatchFlip forb (stepPatch (stepPatch P q₀) q₁) q₂ &&
                  validPatchFlip forb P pq3 && validPatchFlip forb P₄ pq4 &&
                  validPatchFlip forb P₃ pq0 && validPatchFlip forb P₂ pq1 &&
                  validPatchFlip forb P₁ pq2 && samePatch P_end P &&
                  samePatch (stepPatch (stepPatch (stepPatch P q₀) q₁) q₂) P₃ then
                some (pre ++ pq3 :: pq4 :: suf)
              else none
          | none => none
      | _ => none

/-- Check whether `moves` reduces `qs` to `[]` with every intermediate walk valid. -/
@[expose] def checkHomotopyAux {m : ℕ} (forb : List (Fin m × Fin m)) (P₀ : List (PatchTri m)) :
    List (Quad m) → List (PatchMove m) → Bool
  | qs, [] => qs.isEmpty
  | qs, mv :: mvs =>
      match applyPatchMove forb P₀ qs mv with
      | some qs' => checkHomotopyAux forb P₀ qs' mvs
      | none => false

/-- Full computable homotopy check for a closed local quad loop `qs` starting at `P₀`. -/
@[expose] def checkHomotopy {m : ℕ} (forb : List (Fin m × Fin m)) (P₀ : List (PatchTri m))
    (qs : List (Quad m)) (mvs : List (PatchMove m)) : Bool :=
  match evalPatchWalk forb P₀ qs with
  | some P_end => samePatch P_end P₀ && checkHomotopyAux forb P₀ qs mvs
  | none => false

theorem sameQuad_symm {m : ℕ} {q₁ q₂ : Quad m} (hs : sameQuad q₁ q₂ = true) :
    sameQuad q₂ q₁ = true := by
  rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩; rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
  simp only [sameQuad_def, rotQuad_def, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hs ⊢
  tauto

theorem sameQuad_mapQuad {m k : ℕ} (emb : Fin m → Fin k) {q₁ q₂ : Quad m}
    (hs : sameQuad q₁ q₂ = true) :
    sameQuad (mapQuad emb q₁) (mapQuad emb q₂) = true := by
  simp only [sameQuad_def, Bool.or_eq_true, beq_iff_eq] at hs ⊢
  rcases hs with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isFlipPair_of_sameQuad {m : ℕ} {T₁ T₂ : StrictTriangulation (Fin m)}
    {q₁ q₂ : Quad m} (hs : sameQuad q₁ q₂ = true)
    (hp : IsFlipPair T₁ T₂ q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2) :
    IsFlipPair T₁ T₂ q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 := by
  simp only [sameQuad_def, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with rfl | hrot
  · exact hp
  · rcases q₁ with ⟨w, z, u, v⟩; rcases q₂ with ⟨u', v', w', z'⟩
    simp only [rotQuad_def, Prod.mk.injEq] at hrot
    rcases hrot with ⟨rfl, rfl, rfl, rfl⟩
    dsimp only at hp ⊢
    rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
      ⟨hwz, hzu, hwu, huv, hvw, hzv, hout, ht1, ht2, ht1', ht2', hrest⟩
    have c1 := OrientedTriangle.mk_cyclic w u v hwu.symm huv hvw
    have c2 := (OrientedTriangle.mk_cyclic u w z hwu hwz hzu).symm
    have c1' := OrientedTriangle.mk_cyclic z u v hzu huv hzv.symm
    have c2' := (OrientedTriangle.mk_cyclic v w z hvw hwz hzv).symm
    rw [isFlipPair_iff]
    refine ⟨huv, hvw, hwu.symm, hwz, hzu, hzv.symm, hout, c1 ▸ ht2, c2 ▸ ht1,
      c1' ▸ ht2', c2' ▸ ht1', ?_⟩
    rw [c1, c2, c1', c2'] at hrest
    exact Finset.erase_right_comm.trans (hrest.trans Finset.erase_right_comm)

private theorem evalPatchWalk_append {m : ℕ} (forb : List (Fin m × Fin m))
    (P₀ P₁ : List (PatchTri m)) (qs₁ qs₂ : List (Quad m))
    (h1 : evalPatchWalk forb P₀ qs₁ = some P₁) :
    evalPatchWalk forb P₀ (qs₁ ++ qs₂) = evalPatchWalk forb P₁ qs₂ := by
  induction qs₁ generalizing P₀ with
  | nil =>
    cases h1; rfl
  | cons q rqs ih =>
    simp only [evalPatchWalk] at h1
    split_ifs at h1 with hv
    rw [List.cons_append, evalPatchWalk, ite_eq_left hv]
    exact ih _ h1

private theorem evalPatchWalk_congr_samePatch {m : ℕ} (forb : List (Fin m × Fin m))
    {P₁ P₂ P₁' : List (PatchTri m)} (qs : List (Quad m))
    (hsp : samePatch P₁ P₂ = true) (hev : evalPatchWalk forb P₁ qs = some P₁') :
    ∃ P₂', evalPatchWalk forb P₂ qs = some P₂' ∧ samePatch P₁' P₂' = true := by
  induction qs generalizing P₁ P₂ with
  | nil =>
    cases hev
    exact ⟨P₂, rfl, hsp⟩
  | cons q rqs ih =>
    simp only [evalPatchWalk] at hev
    split_ifs at hev with hv1
    have hmem : ∀ x, x ∈ P₁ ↔ x ∈ P₂ := by
      simp only [samePatch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsp
      exact fun x ↦ ⟨hsp.1 x, hsp.2 x⟩
    have hv2 : validPatchFlip forb P₂ q = true := by
      rcases q with ⟨u, v, w, z⟩
      simp only [validPatchFlip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv1 ⊢
      refine ⟨⟨⟨⟨hv1.1.1.1.1, (hmem _).mp hv1.1.1.1.2⟩, (hmem _).mp hv1.1.1.2⟩, hv1.1.2⟩,
        fun p hp ↦ hv1.2 p ((hmem p).mpr hp)⟩
    have hsp' : samePatch (stepPatch P₁ q) (stepPatch P₂ q) = true := by
      rcases q with ⟨u, v, w, z⟩
      simp only [samePatch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      have hm' : ∀ x, x ∈ stepPatch P₁ (u, v, w, z) ↔ x ∈ stepPatch P₂ (u, v, w, z) := fun x ↦ by
        simp only [stepPatch, List.mem_cons, List.mem_filter, hmem]
      exact ⟨fun x hx ↦ (hm' x).mp hx, fun x hx ↦ (hm' x).mpr hx⟩
    rw [evalPatchWalk, ite_eq_left hv2]
    exact ih hsp' hev

private lemma split_trace3 {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {Ha Hb Hc Hd : FlipTriangulation n outer} {l₁ l₂ l₃ : List (Quad (n + 3))}
    (tr : GlobalQuadTrace Ha (l₁ ++ l₂ ++ l₃) Hd)
    (u₁ : GlobalQuadTrace Ha l₁ Hb)
    (u₂ : GlobalQuadTrace Hb l₂ Hc)
    (u₃ : GlobalQuadTrace Hc l₃ Hd) :
    tr.toHom = u₁.toHom ≫ u₂.toHom ≫ u₃.toHom := by
  have hl : l₁ ++ l₂ ++ l₃ = l₁ ++ (l₂ ++ l₃) := List.append_assoc l₁ l₂ l₃
  obtain ⟨e, he⟩ := tr.unique_end (hl ▸ u₁.append (u₂.append u₃))
  cases e
  have hrec : ∀ {a b : List (Quad (n + 3))} (hab : b = a)
      (t : GlobalQuadTrace Ha b Hd), (hab ▸ t).toHom = t.toHom := by
    rintro _ _ rfl _; rfl
  rw [he, eqToHomFlip_refl, Category.comp_id, hrec hl.symm,
    GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append]

private theorem local_cancel_sound {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P : List (PatchTri m)} {H : FlipTriangulation n outer}
    (hsP : IsPatchState emb forb R P H) {q₁ q₂ : Quad m}
    (hv1 : validPatchFlip forb P q₁ = true)
    (hv2 : validPatchFlip forb (stepPatch P q₁) q₂ = true)
    (hsq : sameQuad q₂ (revQuad q₁) = true) :
    samePatch (stepPatch (stepPatch P q₁) q₂) P = true ∧
      ∃ u : GlobalQuadTrace H [mapQuad emb q₁, mapQuad emb q₂] H,
        u.toHom = 𝟙 (⟨H⟩ : AbstractFlipGroupoid n outer) := by
  obtain ⟨hq1_g, hs1⟩ := stepPatch_preserves hsP hv1
  obtain ⟨hq2_g, hs2⟩ := stepPatch_preserves hs1 hv2
  let vr := validGlobalFlip_revQuad H (mapQuad emb q₁) hq1_g
  have hrev_same : sameQuad (revQuad (mapQuad emb q₁)) (mapQuad emb q₂) = true :=
    sameQuad_mapQuad emb (sameQuad_symm hsq)
  have hend : stepGlobalFlip (stepGlobalFlip H (mapQuad emb q₁) hq1_g)
      (mapQuad emb q₂) hq2_g = H :=
    (stepGlobalFlip_eq_of_sameQuad hrev_same vr.1 hq2_g).symm.trans (vr.2 vr.1)
  refine ⟨samePatch_of_isPatchState (hend ▸ hs2) hsP,
    (GlobalQuadTrace.cons hq1_g (GlobalQuadTrace.cons hq2_g (.nil _))).castEnd hend, ?_⟩
  rw [GlobalQuadTrace.toHom_castEnd]
  simp only [GlobalQuadTrace.toHom_cons, GlobalQuadTrace.toHom_nil, Category.comp_id,
    Category.assoc]
  have hflip2 : ∀ {X : FlipTriangulation n outer} (hx : X = H)
      (hsf : IsSingleFlip (stepGlobalFlip H (mapQuad emb q₁) hq1_g) X),
      AbstractFlipGroupoid.flipGen hsf ≫ eqToHomFlip hx =
        AbstractFlipGroupoid.flipGen
          (isSingleFlip_stepGlobalFlip H (mapQuad emb q₁) hq1_g).symm := by
    rintro _ rfl hsf
    simp only [eqToHomFlip_refl, Category.comp_id]
  rw [hflip2 hend _, AbstractFlipGroupoid.rel_inv_cancel]

private theorem local_square_sound {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P : List (PatchTri m)} {H : FlipTriangulation n outer}
    (hsP : IsPatchState emb forb R P H) {q₁ q₂ q₁' q₂' : Quad m}
    (hsq1 : sameQuad q₁ q₂' = true) (hsq2 : sameQuad q₂ q₁' = true)
    (hd11 : normTri q₁.1 q₁.2.1 q₁.2.2.1 ≠ normTri q₁'.1 q₁'.2.1 q₁'.2.2.1)
    (hd12 : normTri q₁.1 q₁.2.1 q₁.2.2.1 ≠ normTri q₁'.1 q₁'.2.2.1 q₁'.2.2.2)
    (hd21 : normTri q₁.1 q₁.2.2.1 q₁.2.2.2 ≠ normTri q₁'.1 q₁'.2.1 q₁'.2.2.1)
    (hd22 : normTri q₁.1 q₁.2.2.1 q₁.2.2.2 ≠ normTri q₁'.1 q₁'.2.2.1 q₁'.2.2.2)
    (hv1 : validPatchFlip forb P q₁ = true)
    (hv2 : validPatchFlip forb (stepPatch P q₁) q₂ = true)
    (hv1' : validPatchFlip forb P q₁' = true)
    (hv2' : validPatchFlip forb (stepPatch P q₁') q₂' = true)
    (hsp_end : samePatch (stepPatch (stepPatch P q₁) q₂)
      (stepPatch (stepPatch P q₁') q₂') = true) :
    ∃ (H_end : FlipTriangulation n outer),
      IsPatchState emb forb R (stepPatch (stepPatch P q₁') q₂') H_end ∧
      ∃ (u₁ : GlobalQuadTrace H [mapQuad emb q₁, mapQuad emb q₂] H_end)
        (u₂ : GlobalQuadTrace H [mapQuad emb q₁', mapQuad emb q₂'] H_end),
        u₁.toHom = u₂.toHom := by
  obtain ⟨hq1, hs1⟩ := stepPatch_preserves hsP hv1
  obtain ⟨hq2, hs12⟩ := stepPatch_preserves hs1 hv2
  obtain ⟨hq1', hs1'⟩ := stepPatch_preserves hsP hv1'
  obtain ⟨hq2', hs21⟩ := stepPatch_preserves hs1' hv2'
  have hend : stepGlobalFlip (stepGlobalFlip H (mapQuad emb q₁) hq1) (mapQuad emb q₂) hq2 =
      stepGlobalFlip (stepGlobalFlip H (mapQuad emb q₁') hq1') (mapQuad emb q₂') hq2' :=
    eq_of_isPatchState_samePatch hs12 hs21 hsp_end
  have v1 : q₁.1 ≠ q₁.2.1 ∧ q₁.2.1 ≠ q₁.2.2.1 ∧ q₁.2.2.1 ≠ q₁.1 ∧
      q₁.2.2.1 ≠ q₁.2.2.2 ∧ q₁.2.2.2 ≠ q₁.1 := by
    rcases q₁ with ⟨u, v, w, z⟩
    simp only [validPatchFlip, Bool.and_eq_true, bne_iff_ne] at hv1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hv1
    exact ⟨h1, h2, h3, h4, h5⟩
  have v2 : q₁'.1 ≠ q₁'.2.1 ∧ q₁'.2.1 ≠ q₁'.2.2.1 ∧ q₁'.2.2.1 ≠ q₁'.1 ∧
      q₁'.2.2.1 ≠ q₁'.2.2.2 ∧ q₁'.2.2.2 ≠ q₁'.1 := by
    rcases q₁' with ⟨u, v, w, z⟩
    simp only [validPatchFlip, Bool.and_eq_true, bne_iff_ne] at hv1'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hv1'
    exact ⟨h1, h2, h3, h4, h5⟩
  have hdisj : Disjoint
      ({OrientedTriangle.mk (emb q₁.1) (emb q₁.2.1) (emb q₁.2.2.1)
          (emb.injective.ne v1.1) (emb.injective.ne v1.2.1) (emb.injective.ne v1.2.2.1),
        OrientedTriangle.mk (emb q₁.1) (emb q₁.2.2.1) (emb q₁.2.2.2)
          (emb.injective.ne v1.2.2.1).symm (emb.injective.ne v1.2.2.2.1)
          (emb.injective.ne v1.2.2.2.2)} : Finset _)
      {OrientedTriangle.mk (emb q₁'.1) (emb q₁'.2.1) (emb q₁'.2.2.1)
          (emb.injective.ne v2.1) (emb.injective.ne v2.2.1) (emb.injective.ne v2.2.2.1),
        OrientedTriangle.mk (emb q₁'.1) (emb q₁'.2.2.1) (emb q₁'.2.2.2)
          (emb.injective.ne v2.2.2.1).symm (emb.injective.ne v2.2.2.2.1)
          (emb.injective.ne v2.2.2.2.2)} := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> intro heq
    · exact hd11 (liftNormTri_inj emb (isNormTri_normTri v1.1 v1.2.1 v1.2.2.1)
        (isNormTri_normTri v2.1 v2.2.1 v2.2.2.1)
        (liftNormTri_normTri emb v1.1 v1.2.1 v1.2.2.1)
        (heq ▸ liftNormTri_normTri emb v2.1 v2.2.1 v2.2.2.1))
    · exact hd12 (liftNormTri_inj emb (isNormTri_normTri v1.1 v1.2.1 v1.2.2.1)
        (isNormTri_normTri v2.2.2.1.symm v2.2.2.2.1 v2.2.2.2.2)
        (liftNormTri_normTri emb v1.1 v1.2.1 v1.2.2.1)
        (heq ▸ liftNormTri_normTri emb v2.2.2.1.symm v2.2.2.2.1 v2.2.2.2.2))
    · exact hd21 (liftNormTri_inj emb (isNormTri_normTri v1.2.2.1.symm v1.2.2.2.1 v1.2.2.2.2)
        (isNormTri_normTri v2.1 v2.2.1 v2.2.2.1)
        (liftNormTri_normTri emb v1.2.2.1.symm v1.2.2.2.1 v1.2.2.2.2)
        (heq ▸ liftNormTri_normTri emb v2.1 v2.2.1 v2.2.2.1))
    · exact hd22 (liftNormTri_inj emb (isNormTri_normTri v1.2.2.1.symm v1.2.2.2.1 v1.2.2.2.2)
        (isNormTri_normTri v2.2.2.1.symm v2.2.2.2.1 v2.2.2.2.2)
        (liftNormTri_normTri emb v1.2.2.1.symm v1.2.2.2.1 v1.2.2.2.2)
        (heq ▸ liftNormTri_normTri emb v2.2.2.1.symm v2.2.2.2.1 v2.2.2.2.2))
  have hp12 : IsFlipPair (stepGlobalFlip H (mapQuad emb q₁) hq1).tri
      (stepGlobalFlip (stepGlobalFlip H (mapQuad emb q₁') hq1') (mapQuad emb q₂') hq2').tri
      (emb q₁'.1) (emb q₁'.2.1) (emb q₁'.2.2.1) (emb q₁'.2.2.2) :=
    hend ▸ isFlipPair_of_sameQuad (sameQuad_mapQuad emb hsq2) (isFlipPair_stepGlobalFlip _ _ hq2)
  have hp21 : IsFlipPair (stepGlobalFlip H (mapQuad emb q₁') hq1').tri
      (stepGlobalFlip (stepGlobalFlip H (mapQuad emb q₁') hq1') (mapQuad emb q₂') hq2').tri
      (emb q₁.1) (emb q₁.2.1) (emb q₁.2.2.1) (emb q₁.2.2.2) :=
    isFlipPair_of_sameQuad (sameQuad_mapQuad emb (sameQuad_symm hsq1))
      (isFlipPair_stepGlobalFlip _ _ hq2')
  have hsq_glob : IsDisjointFlipSquare H
      (stepGlobalFlip H (mapQuad emb q₁) hq1)
      (stepGlobalFlip H (mapQuad emb q₁') hq1')
      (stepGlobalFlip (stepGlobalFlip H (mapQuad emb q₁') hq1') (mapQuad emb q₂') hq2') :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdisj,
      isFlipPair_stepGlobalFlip _ _ hq1, hp12,
      isFlipPair_stepGlobalFlip _ _ hq1', hp21⟩
  refine ⟨_, hs21, (GlobalQuadTrace.cons hq1 (GlobalQuadTrace.cons hq2 (.nil _))).castEnd hend,
    .cons hq1' (.cons hq2' (.nil _)), ?_⟩
  rw [GlobalQuadTrace.toHom_castEnd]
  simp only [GlobalQuadTrace.toHom_cons, GlobalQuadTrace.toHom_nil, Category.comp_id,
    Category.assoc]
  have hcast : ∀ {X Y : FlipTriangulation n outer} (hxy : X = Y)
      (hsf : IsSingleFlip (stepGlobalFlip H (mapQuad emb q₁) hq1) X)
      (hsf' : IsSingleFlip (stepGlobalFlip H (mapQuad emb q₁) hq1) Y),
      AbstractFlipGroupoid.flipGen hsf ≫ eqToHomFlip hxy =
        AbstractFlipGroupoid.flipGen hsf' := by
    rintro _ _ rfl hsf hsf'
    simp only [eqToHomFlip_refl, Category.comp_id]
  rw [hcast hend _ ⟨_, _, _, _, hp12⟩]
  exact AbstractFlipGroupoid.rel_far_commute _ _ _ _ hsq_glob

private lemma pentagon_rel_3_eq_2_fwd {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₀ H₁ H₂ H₃ H₄ : FlipTriangulation n outer} (v : Fin 5 → Fin (n + 3))
    (hp : IsPentagonCycle ![H₀, H₁, H₂, H₃, H₄] v)
    (s0 : IsSingleFlip H₀ H₁) (s1 : IsSingleFlip H₁ H₂) (s2 : IsSingleFlip H₂ H₃)
    (s3 : IsSingleFlip H₃ H₄) (s4 : IsSingleFlip H₄ H₀) :
    AbstractFlipGroupoid.flipGen s0 ≫ AbstractFlipGroupoid.flipGen s1 ≫
      AbstractFlipGroupoid.flipGen s2 =
    AbstractFlipGroupoid.flipGen s4.symm ≫ AbstractFlipGroupoid.flipGen s3.symm := by
  have hpent := AbstractFlipGroupoid.rel_pentagon ![H₀, H₁, H₂, H₃, H₄] v hp
  change AbstractFlipGroupoid.flipGen s0 ≫ AbstractFlipGroupoid.flipGen s1 ≫
    AbstractFlipGroupoid.flipGen s2 ≫ AbstractFlipGroupoid.flipGen s3 ≫
    AbstractFlipGroupoid.flipGen s4 = 𝟙 (⟨H₀⟩ : AbstractFlipGroupoid n outer) at hpent
  have hmul := congrArg (· ≫ AbstractFlipGroupoid.flipGen s4.symm ≫
    AbstractFlipGroupoid.flipGen s3.symm) hpent
  rw [Category.id_comp] at hmul
  simp only [Category.assoc] at hmul
  rw [← Category.assoc (AbstractFlipGroupoid.flipGen s4), AbstractFlipGroupoid.rel_inv_cancel,
    Category.id_comp, AbstractFlipGroupoid.rel_inv_cancel, Category.comp_id] at hmul
  exact hmul

private lemma pentagon_rel_3_eq_2_rev {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₀ H₁ H₂ H₃ H₄ : FlipTriangulation n outer} (v : Fin 5 → Fin (n + 3))
    (hp : IsPentagonCycle ![H₀, H₁, H₂, H₃, H₄] v)
    (s0 : IsSingleFlip H₀ H₁) (s1 : IsSingleFlip H₁ H₂) (s2 : IsSingleFlip H₂ H₃)
    (s3 : IsSingleFlip H₃ H₄) (s4 : IsSingleFlip H₄ H₀) :
    AbstractFlipGroupoid.flipGen s2.symm ≫ AbstractFlipGroupoid.flipGen s1.symm ≫
      AbstractFlipGroupoid.flipGen s0.symm =
    AbstractFlipGroupoid.flipGen s3 ≫ AbstractFlipGroupoid.flipGen s4 := by
  have hpent := AbstractFlipGroupoid.rel_pentagon ![H₀, H₁, H₂, H₃, H₄] v hp
  change AbstractFlipGroupoid.flipGen s0 ≫ AbstractFlipGroupoid.flipGen s1 ≫
    AbstractFlipGroupoid.flipGen s2 ≫ AbstractFlipGroupoid.flipGen s3 ≫
    AbstractFlipGroupoid.flipGen s4 = 𝟙 (⟨H₀⟩ : AbstractFlipGroupoid n outer) at hpent
  have hmul := congrArg (fun f ↦
    AbstractFlipGroupoid.flipGen s2.symm ≫ AbstractFlipGroupoid.flipGen s1.symm ≫
      AbstractFlipGroupoid.flipGen s0.symm ≫ f) hpent
  rw [Category.comp_id] at hmul
  have c0 : AbstractFlipGroupoid.flipGen s0.symm ≫ AbstractFlipGroupoid.flipGen s0 =
      𝟙 (⟨H₁⟩ : AbstractFlipGroupoid n outer) :=
    AbstractFlipGroupoid.rel_inv_cancel s0.symm
  have c1 : AbstractFlipGroupoid.flipGen s1.symm ≫ AbstractFlipGroupoid.flipGen s1 =
      𝟙 (⟨H₂⟩ : AbstractFlipGroupoid n outer) :=
    AbstractFlipGroupoid.rel_inv_cancel s1.symm
  have c2 : AbstractFlipGroupoid.flipGen s2.symm ≫ AbstractFlipGroupoid.flipGen s2 =
      𝟙 (⟨H₃⟩ : AbstractFlipGroupoid n outer) :=
    AbstractFlipGroupoid.rel_inv_cancel s2.symm
  rw [← Category.assoc (AbstractFlipGroupoid.flipGen s0.symm), c0, Category.id_comp,
    ← Category.assoc (AbstractFlipGroupoid.flipGen s1.symm), c1, Category.id_comp,
    ← Category.assoc (AbstractFlipGroupoid.flipGen s2.symm), c2, Category.id_comp] at hmul
  exact hmul.symm

private theorem local_pentFwd_sound {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P : List (PatchTri m)} {H₀ : FlipTriangulation n outer}
    (hsP : IsPatchState emb forb R P H₀)
    {vp : Fin m × Fin m × Fin m × Fin m × Fin m} {q₀ q₁ q₂ : Quad m}
    (hd : fiveDistinct vp = true)
    (hsq0 : sameQuad q₀ (pentQuadAt vp 0) = true)
    (hsq1 : sameQuad q₁ (pentQuadAt vp 1) = true)
    (hsq2 : sameQuad q₂ (pentQuadAt vp 2) = true)
    (hv0 : validPatchFlip forb P (pentQuadAt vp 0) = true)
    (hv1 : validPatchFlip forb (stepPatch P (pentQuadAt vp 0)) (pentQuadAt vp 1) = true)
    (hv2 : validPatchFlip forb (stepPatch (stepPatch P (pentQuadAt vp 0)) (pentQuadAt vp 1))
      (pentQuadAt vp 2) = true)
    (hv3 : validPatchFlip forb
      (stepPatch (stepPatch (stepPatch P (pentQuadAt vp 0)) (pentQuadAt vp 1)) (pentQuadAt vp 2))
      (pentQuadAt vp 3) = true)
    (hv4 : validPatchFlip forb (stepPatch
      (stepPatch (stepPatch (stepPatch P (pentQuadAt vp 0)) (pentQuadAt vp 1)) (pentQuadAt vp 2))
      (pentQuadAt vp 3)) (pentQuadAt vp 4) = true)
    (hsp5 : samePatch (stepPatch (stepPatch
      (stepPatch (stepPatch (stepPatch P (pentQuadAt vp 0)) (pentQuadAt vp 1)) (pentQuadAt vp 2))
      (pentQuadAt vp 3)) (pentQuadAt vp 4)) P = true)
    (hvr1 : validPatchFlip forb P (revQuad (pentQuadAt vp 4)) = true)
    (hvr2 : validPatchFlip forb (stepPatch P (revQuad (pentQuadAt vp 4)))
      (revQuad (pentQuadAt vp 3)) = true) :
    ∃ (H₃ : FlipTriangulation n outer),
      IsPatchState emb forb R
        (stepPatch (stepPatch P (revQuad (pentQuadAt vp 4))) (revQuad (pentQuadAt vp 3))) H₃ ∧
      ∃ (u₁ : GlobalQuadTrace H₀ [mapQuad emb q₀, mapQuad emb q₁, mapQuad emb q₂] H₃)
        (u₂ : GlobalQuadTrace H₀
          [mapQuad emb (revQuad (pentQuadAt vp 4)),
           mapQuad emb (revQuad (pentQuadAt vp 3))] H₃),
        u₁.toHom = u₂.toHom := by
  obtain ⟨hp0, hs1⟩ := stepPatch_preserves hsP hv0
  obtain ⟨hp1, hs2⟩ := stepPatch_preserves hs1 hv1
  obtain ⟨hp2, hs3⟩ := stepPatch_preserves hs2 hv2
  obtain ⟨hp3, hs4⟩ := stepPatch_preserves hs3 hv3
  obtain ⟨hp4, hs5⟩ := stepPatch_preserves hs4 hv4
  have hend5 : stepGlobalFlip _ _ hp4 = H₀ := eq_of_isPatchState_samePatch hs5 hsP hsp5
  set H₁ := stepGlobalFlip H₀ _ hp0
  set H₂ := stepGlobalFlip H₁ _ hp1
  set H₃ := stepGlobalFlip H₂ _ hp2
  set H₄ := stepGlobalFlip H₃ _ hp3
  let Hc : Fin 5 → FlipTriangulation n outer := ![H₀, H₁, H₂, H₃, H₄]
  let v : Fin 5 → Fin (n + 3) := emb ∘ pentVertFun vp
  have hp_cyc : IsPentagonCycle Hc v := by
    refine ⟨emb.injective.comp (injective_pentVertFun hd), fun s ↦ ?_⟩
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by fin_cases s <;> simp
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl
    · exact isFlipPair_stepGlobalFlip H₀ (mapQuad emb (pentQuadAt vp 0)) hp0
    · exact isFlipPair_stepGlobalFlip H₁ (mapQuad emb (pentQuadAt vp 1)) hp1
    · exact isFlipPair_stepGlobalFlip H₂ (mapQuad emb (pentQuadAt vp 2)) hp2
    · exact isFlipPair_stepGlobalFlip H₃ (mapQuad emb (pentQuadAt vp 3)) hp3
    · change IsFlipPair H₄.tri H₀.tri _ _ _ _
      exact hend5 ▸ isFlipPair_stepGlobalFlip H₄ (mapQuad emb (pentQuadAt vp 4)) hp4
  let tr_p012 : GlobalQuadTrace H₀
      [mapQuad emb (pentQuadAt vp 0), mapQuad emb (pentQuadAt vp 1),
       mapQuad emb (pentQuadAt vp 2)] H₃ :=
    .cons hp0 (.cons hp1 (.cons hp2 (.nil H₃)))
  have hf2 : List.Forall₂ (fun a b ↦ sameQuad a b = true)
      [mapQuad emb (pentQuadAt vp 0), mapQuad emb (pentQuadAt vp 1),
       mapQuad emb (pentQuadAt vp 2)]
      [mapQuad emb q₀, mapQuad emb q₁, mapQuad emb q₂] :=
    .cons (sameQuad_mapQuad emb (sameQuad_symm hsq0))
      (.cons (sameQuad_mapQuad emb (sameQuad_symm hsq1))
        (.cons (sameQuad_mapQuad emb (sameQuad_symm hsq2)) .nil))
  obtain ⟨u₁, hu₁⟩ := tr_p012.congrSameWalk hf2
  let tr_34 : GlobalQuadTrace H₃
      [mapQuad emb (pentQuadAt vp 3), mapQuad emb (pentQuadAt vp 4)] H₀ :=
    (GlobalQuadTrace.cons hp3 (GlobalQuadTrace.cons hp4 (.nil _))).castEnd hend5
  let tr_rev34 : GlobalQuadTrace H₀
      [mapQuad emb (revQuad (pentQuadAt vp 4)),
       mapQuad emb (revQuad (pentQuadAt vp 3))] H₃ := tr_34.reverse
  obtain ⟨hr1_g, hs_r1⟩ := stepPatch_preserves hsP hvr1
  obtain ⟨hr2_g, hs_r2⟩ := stepPatch_preserves hs_r1 hvr2
  let u₂_raw : GlobalQuadTrace H₀
      [mapQuad emb (revQuad (pentQuadAt vp 4)),
       mapQuad emb (revQuad (pentQuadAt vp 3))] _ :=
    .cons hr1_g (.cons hr2_g (.nil _))
  obtain ⟨hend_r, _⟩ := u₂_raw.unique_end tr_rev34
  refine ⟨H₃, hend_r ▸ hs_r2, u₁, tr_rev34, ?_⟩
  have hrev34 : tr_rev34.toHom = Groupoid.inv tr_34.toHom := tr_34.toHom_reverse
  rw [hu₁, hrev34]
  let s0 : IsSingleFlip H₀ H₁ := isSingleFlip_stepGlobalFlip H₀ _ hp0
  let s1 : IsSingleFlip H₁ H₂ := isSingleFlip_stepGlobalFlip H₁ _ hp1
  let s2 : IsSingleFlip H₂ H₃ := isSingleFlip_stepGlobalFlip H₂ _ hp2
  let s3 : IsSingleFlip H₃ H₄ := isSingleFlip_stepGlobalFlip H₃ _ hp3
  let s4 : IsSingleFlip H₄ H₀ := hend5 ▸ isSingleFlip_stepGlobalFlip H₄ _ hp4
  have hrel := pentagon_rel_3_eq_2_fwd v hp_cyc s0 s1 s2 s3 s4
  have h34_hom : tr_34.toHom =
      AbstractFlipGroupoid.flipGen s3 ≫ AbstractFlipGroupoid.flipGen s4 := by
    simp only [tr_34, GlobalQuadTrace.toHom_castEnd, GlobalQuadTrace.toHom_cons,
      GlobalQuadTrace.toHom_nil, Category.comp_id, Category.assoc]
    congr 1
    have hc4 : ∀ {X : FlipTriangulation n outer} (hx : X = H₀)
        (hsf : IsSingleFlip H₄ X) (hsf' : IsSingleFlip H₄ H₀),
        AbstractFlipGroupoid.flipGen hsf ≫ eqToHomFlip hx =
          AbstractFlipGroupoid.flipGen hsf' := by
      rintro _ rfl hsf hsf'; simp
    exact hc4 hend5 _ _
  have hp012_hom : tr_p012.toHom =
      AbstractFlipGroupoid.flipGen s0 ≫ AbstractFlipGroupoid.flipGen s1 ≫
        AbstractFlipGroupoid.flipGen s2 := by
    dsimp only [tr_p012]
    rw [GlobalQuadTrace.toHom_cons, GlobalQuadTrace.toHom_cons, GlobalQuadTrace.toHom_cons,
      GlobalQuadTrace.toHom_nil, Category.comp_id]
  have hinv_comp : ∀ {X Y Z : AbstractFlipGroupoid n outer} (f : X ⟶ Y) (g : Y ⟶ Z),
      Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
    intro X Y Z f g; apply (cancel_epi (f ≫ g)).mp; simp [Category.assoc]
  rw [hp012_hom, h34_hom, hinv_comp, AbstractFlipGroupoid.inv_flipGen,
    AbstractFlipGroupoid.inv_flipGen]
  exact hrel

private theorem local_pentRev_sound {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P : List (PatchTri m)} {H_P : FlipTriangulation n outer}
    (hsP : IsPatchState emb forb R P H_P)
    {vp : Fin m × Fin m × Fin m × Fin m × Fin m} {q₀ q₁ q₂ : Quad m}
    (hd : fiveDistinct vp = true)
    (hsq0 : sameQuad q₀ (revQuad (pentQuadAt vp 2)) = true)
    (hsq1 : sameQuad q₁ (revQuad (pentQuadAt vp 1)) = true)
    (hsq2 : sameQuad q₂ (revQuad (pentQuadAt vp 0)) = true)
    (hv3 : validPatchFlip forb P (pentQuadAt vp 3) = true)
    (hv4 : validPatchFlip forb (stepPatch P (pentQuadAt vp 3)) (pentQuadAt vp 4) = true)
    (hv0 : validPatchFlip forb
      (stepPatch (stepPatch P (pentQuadAt vp 3)) (pentQuadAt vp 4)) (pentQuadAt vp 0) = true)
    (hv1 : validPatchFlip forb (stepPatch
      (stepPatch (stepPatch P (pentQuadAt vp 3)) (pentQuadAt vp 4)) (pentQuadAt vp 0))
      (pentQuadAt vp 1) = true)
    (hv2 : validPatchFlip forb (stepPatch (stepPatch
      (stepPatch (stepPatch P (pentQuadAt vp 3)) (pentQuadAt vp 4)) (pentQuadAt vp 0))
      (pentQuadAt vp 1)) (pentQuadAt vp 2) = true)
    (hsp_end : samePatch (stepPatch (stepPatch (stepPatch
      (stepPatch (stepPatch P (pentQuadAt vp 3)) (pentQuadAt vp 4)) (pentQuadAt vp 0))
      (pentQuadAt vp 1)) (pentQuadAt vp 2)) P = true) :
    ∃ (H_P3 : FlipTriangulation n outer),
      IsPatchState emb forb R
        (stepPatch (stepPatch P (pentQuadAt vp 3)) (pentQuadAt vp 4)) H_P3 ∧
      ∃ (u₁ : GlobalQuadTrace H_P [mapQuad emb q₀, mapQuad emb q₁, mapQuad emb q₂] H_P3)
        (u₂ : GlobalQuadTrace H_P
          [mapQuad emb (pentQuadAt vp 3), mapQuad emb (pentQuadAt vp 4)] H_P3),
        u₁.toHom = u₂.toHom := by
  obtain ⟨hp3, hs4⟩ := stepPatch_preserves hsP hv3
  obtain ⟨hp4, hs0⟩ := stepPatch_preserves hs4 hv4
  obtain ⟨hp0, hs1⟩ := stepPatch_preserves hs0 hv0
  obtain ⟨hp1, hs2⟩ := stepPatch_preserves hs1 hv1
  obtain ⟨hp2, hs_end⟩ := stepPatch_preserves hs2 hv2
  have hend_P : stepGlobalFlip _ _ hp2 = H_P := eq_of_isPatchState_samePatch hs_end hsP hsp_end
  set H₄ := stepGlobalFlip H_P _ hp3
  set H₀ := stepGlobalFlip H₄ _ hp4
  set H₁ := stepGlobalFlip H₀ _ hp0
  set H₂ := stepGlobalFlip H₁ _ hp1
  let Hc : Fin 5 → FlipTriangulation n outer := ![H₀, H₁, H₂, H_P, H₄]
  let v : Fin 5 → Fin (n + 3) := emb ∘ pentVertFun vp
  have hp_cyc : IsPentagonCycle Hc v := by
    refine ⟨emb.injective.comp (injective_pentVertFun hd), fun s ↦ ?_⟩
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by fin_cases s <;> simp
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl
    · exact isFlipPair_stepGlobalFlip H₀ (mapQuad emb (pentQuadAt vp 0)) hp0
    · exact isFlipPair_stepGlobalFlip H₁ (mapQuad emb (pentQuadAt vp 1)) hp1
    · change IsFlipPair H₂.tri H_P.tri _ _ _ _
      exact hend_P ▸ isFlipPair_stepGlobalFlip H₂ (mapQuad emb (pentQuadAt vp 2)) hp2
    · exact isFlipPair_stepGlobalFlip H_P (mapQuad emb (pentQuadAt vp 3)) hp3
    · exact isFlipPair_stepGlobalFlip H₄ (mapQuad emb (pentQuadAt vp 4)) hp4
  let tr_012 : GlobalQuadTrace H₀
      [mapQuad emb (pentQuadAt vp 0), mapQuad emb (pentQuadAt vp 1),
       mapQuad emb (pentQuadAt vp 2)] H_P :=
    (GlobalQuadTrace.cons hp0
      (GlobalQuadTrace.cons hp1 (GlobalQuadTrace.cons hp2 (.nil _)))).castEnd hend_P
  let tr_rev : GlobalQuadTrace H_P
      [revQuad (mapQuad emb (pentQuadAt vp 2)),
       revQuad (mapQuad emb (pentQuadAt vp 1)),
       revQuad (mapQuad emb (pentQuadAt vp 0))] H₀ := tr_012.reverse
  have hf2 : List.Forall₂ (fun a b ↦ sameQuad a b = true)
      [revQuad (mapQuad emb (pentQuadAt vp 2)),
       revQuad (mapQuad emb (pentQuadAt vp 1)),
       revQuad (mapQuad emb (pentQuadAt vp 0))]
      [mapQuad emb q₀, mapQuad emb q₁, mapQuad emb q₂] :=
    .cons (sameQuad_mapQuad emb (sameQuad_symm hsq0))
      (.cons (sameQuad_mapQuad emb (sameQuad_symm hsq1))
        (.cons (sameQuad_mapQuad emb (sameQuad_symm hsq2)) .nil))
  obtain ⟨u₁, hu₁⟩ := tr_rev.congrSameWalk hf2
  let u₂ : GlobalQuadTrace H_P
      [mapQuad emb (pentQuadAt vp 3), mapQuad emb (pentQuadAt vp 4)] H₀ :=
    .cons hp3 (.cons hp4 (.nil H₀))
  refine ⟨H₀, hs0, u₁, u₂, ?_⟩
  have hrev012 : tr_rev.toHom = Groupoid.inv tr_012.toHom := tr_012.toHom_reverse
  rw [hu₁, hrev012]
  let s0 : IsSingleFlip H₀ H₁ := isSingleFlip_stepGlobalFlip H₀ _ hp0
  let s1 : IsSingleFlip H₁ H₂ := isSingleFlip_stepGlobalFlip H₁ _ hp1
  let s2 : IsSingleFlip H₂ H_P := hend_P ▸ isSingleFlip_stepGlobalFlip H₂ _ hp2
  let s3 : IsSingleFlip H_P H₄ := isSingleFlip_stepGlobalFlip H_P _ hp3
  let s4 : IsSingleFlip H₄ H₀ := isSingleFlip_stepGlobalFlip H₄ _ hp4
  have hrel := pentagon_rel_3_eq_2_rev v hp_cyc s0 s1 s2 s3 s4
  have h012_hom : tr_012.toHom =
      AbstractFlipGroupoid.flipGen s0 ≫ AbstractFlipGroupoid.flipGen s1 ≫
        AbstractFlipGroupoid.flipGen s2 := by
    simp only [tr_012, GlobalQuadTrace.toHom_castEnd, GlobalQuadTrace.toHom_cons,
      GlobalQuadTrace.toHom_nil, Category.comp_id, Category.assoc]
    congr 2
    have hc2 : ∀ {X : FlipTriangulation n outer} (hx : X = H_P)
        (hsf : IsSingleFlip H₂ X) (hsf' : IsSingleFlip H₂ H_P),
        AbstractFlipGroupoid.flipGen hsf ≫ eqToHomFlip hx =
          AbstractFlipGroupoid.flipGen hsf' := by
      rintro _ rfl hsf hsf'; simp
    exact hc2 hend_P _ _
  have hu2_hom : u₂.toHom =
      AbstractFlipGroupoid.flipGen s3 ≫ AbstractFlipGroupoid.flipGen s4 := by
    dsimp only [u₂]
    rw [GlobalQuadTrace.toHom_cons, GlobalQuadTrace.toHom_cons, GlobalQuadTrace.toHom_nil,
      Category.comp_id]
  have hinv_comp : ∀ {X Y Z : AbstractFlipGroupoid n outer} (f : X ⟶ Y) (g : Y ⟶ Z),
      Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
    intro X Y Z f g; apply (cancel_epi (f ≫ g)).mp; simp [Category.assoc]
  rw [h012_hom, hu2_hom, hinv_comp, hinv_comp, AbstractFlipGroupoid.inv_flipGen,
    AbstractFlipGroupoid.inv_flipGen, AbstractFlipGroupoid.inv_flipGen, Category.assoc]
  exact hrel

theorem applyPatchMove_sound {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P₀ P_end : List (PatchTri m)} {H₀ : FlipTriangulation n outer}
    (hs₀ : IsPatchState emb forb R P₀ H₀)
    {qs qs' : List (Quad m)} {mv : PatchMove m}
    (hev : evalPatchWalk forb P₀ qs = some P_end) (hsp0 : samePatch P_end P₀ = true)
    (hmv : applyPatchMove forb P₀ qs mv = some qs') :
    ∃ P_end', evalPatchWalk forb P₀ qs' = some P_end' ∧ samePatch P_end' P₀ = true ∧
      ∀ (tr₁ : GlobalQuadTrace H₀ (qs.map (mapQuad emb)) H₀)
        (tr₂ : GlobalQuadTrace H₀ (qs'.map (mapQuad emb)) H₀),
        tr₁.toHom = tr₂.toHom := by
  have finish_splice : ∀ {pre mid mid' suf : List (Quad m)}
      {P P_after P_after' : List (PatchTri m)} {H_mid H_after : FlipTriangulation n outer},
      qs = pre ++ mid ++ suf →
      qs' = pre ++ mid' ++ suf →
      evalPatchWalk forb P₀ pre = some P →
      evalPatchWalk forb P mid = some P_after →
      evalPatchWalk forb P mid' = some P_after' →
      samePatch P_after P_after' = true →
      IsPatchState emb forb R P H_mid →
      IsPatchState emb forb R P_after' H_after →
      (∃ (u₁ : GlobalQuadTrace H_mid (mid.map (mapQuad emb)) H_after)
         (u₂ : GlobalQuadTrace H_mid (mid'.map (mapQuad emb)) H_after),
         u₁.toHom = u₂.toHom) →
      ∃ P_end', evalPatchWalk forb P₀ qs' = some P_end' ∧ samePatch P_end' P₀ = true ∧
        ∀ (tr₁ : GlobalQuadTrace H₀ (qs.map (mapQuad emb)) H₀)
          (tr₂ : GlobalQuadTrace H₀ (qs'.map (mapQuad emb)) H₀),
          tr₁.toHom = tr₂.toHom := by
    intro pre mid mid' suf P P_after P_after' H_mid H_after
      hqs hqs' hpre hmid hmid' hsp_mid hsP hs_after' ⟨u₁, u₂, hu_eq⟩
    have hev_suf : evalPatchWalk forb P_after suf = some P_end := by
      have htot := hev
      rw [hqs, List.append_assoc, evalPatchWalk_append forb P₀ P pre _ hpre,
        evalPatchWalk_append forb P P_after mid suf hmid] at htot
      exact htot
    obtain ⟨P_end', hsuf', hsp_end'⟩ := evalPatchWalk_congr_samePatch forb suf hsp_mid hev_suf
    have hev' : evalPatchWalk forb P₀ qs' = some P_end' := by
      rw [hqs', List.append_assoc, evalPatchWalk_append forb P₀ P pre _ hpre,
        evalPatchWalk_append forb P P_after' mid' suf hmid']
      exact hsuf'
    have hsp0' : samePatch P_end' P₀ = true :=
      samePatch_trans (samePatch_symm hsp_end') hsp0
    obtain ⟨H_mid', hsP', ⟨tr_pre⟩⟩ := liftPatchWalk hs₀ pre hpre
    have hsp_refl : samePatch P P = true := by
      simp [samePatch]
    have he_mid : H_mid' = H_mid :=
      eq_of_isPatchState_samePatch hsP' hsP hsp_refl
    let u_pre : GlobalQuadTrace H₀ (pre.map (mapQuad emb)) H_mid := tr_pre.castEnd he_mid
    obtain ⟨H_end', hs_end', ⟨tr_suf⟩⟩ := liftPatchWalk hs_after' suf hsuf'
    have he_end : H_end' = H₀ := eq_of_isPatchState_samePatch hs_end' hs₀ hsp0'
    let u_suf : GlobalQuadTrace H_after (suf.map (mapQuad emb)) H₀ := tr_suf.castEnd he_end
    refine ⟨P_end', hev', hsp0', fun tr₁ tr₂ ↦ ?_⟩
    have hm1 : qs.map (mapQuad emb) =
        pre.map (mapQuad emb) ++ mid.map (mapQuad emb) ++ suf.map (mapQuad emb) := by
      simp [hqs, List.append_assoc]
    have hm2 : qs'.map (mapQuad emb) =
        pre.map (mapQuad emb) ++ mid'.map (mapQuad emb) ++ suf.map (mapQuad emb) := by
      simp [hqs', List.append_assoc]
    have hrec : ∀ {a b : List (Quad (n + 3))} (hab : a = b)
        (t : GlobalQuadTrace H₀ a H₀), (hab ▸ t).toHom = t.toHom := by
      rintro _ _ rfl _; rfl
    have h1 := split_trace3 (hm1 ▸ tr₁) u_pre u₁ u_suf
    have h2 := split_trace3 (hm2 ▸ tr₂) u_pre u₂ u_suf
    rw [hrec hm1 tr₁] at h1
    rw [hrec hm2 tr₂] at h2
    rw [h1, h2, hu_eq]
  cases mv with
  | cancel idx =>
    dsimp only [applyPatchMove] at hmv
    set pre := qs.take idx
    rcases hdrop : qs.drop idx with _ | ⟨q₁, _ | ⟨q₂, suf⟩⟩
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv
      rcases hpre : evalPatchWalk forb P₀ pre with _ | P
      · simp only [hpre] at hmv; nomatch hmv
      · simp only [hpre] at hmv
        split_ifs at hmv with hguard
        cases hmv
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨hv1, hv2⟩, hsq⟩ := hguard
        obtain ⟨H_mid, hsP, -⟩ := liftPatchWalk hs₀ pre hpre
        obtain ⟨hsp_c, u_c, hu_c⟩ := local_cancel_sound hsP hv1 hv2 hsq
        refine finish_splice (mid := [q₁, q₂]) (mid' := []) (suf := suf)
          (by
            have := (List.take_append_drop idx qs).symm
            simpa [pre, hdrop, List.append_assoc] using this)
          (by simp) hpre
          (by simp [evalPatchWalk, hv1, hv2]) rfl hsp_c hsP hsP
          ⟨u_c, .nil H_mid, hu_c⟩
  | square idx q₁' q₂' =>
    dsimp only [applyPatchMove] at hmv
    set pre := qs.take idx
    rcases hdrop : qs.drop idx with _ | ⟨q₁, _ | ⟨q₂, suf⟩⟩
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv
      rcases hpre : evalPatchWalk forb P₀ pre with _ | P
      · simp only [hpre] at hmv; nomatch hmv
      · simp only [hpre] at hmv
        split_ifs at hmv with hguard
        cases hmv
        simp only [Bool.and_eq_true, bne_iff_ne] at hguard
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsq1, hsq2⟩, hd11⟩, hd12⟩, hd21⟩, hd22⟩, hv1⟩, hv2⟩, hv1'⟩, hv2'⟩,
          hsp_m⟩ := hguard
        obtain ⟨H_mid, hsP, -⟩ := liftPatchWalk hs₀ pre hpre
        obtain ⟨H_after, hs_after', u₁, u₂, hu_eq⟩ :=
          local_square_sound hsP hsq1 hsq2 hd11 hd12 hd21 hd22 hv1 hv2 hv1' hv2' hsp_m
        refine finish_splice (mid := [q₁, q₂]) (mid' := [q₁', q₂']) (suf := suf)
          (by
            have := (List.take_append_drop idx qs).symm
            simpa [pre, hdrop, List.append_assoc] using this)
          (by simp [List.append_assoc]) hpre
          (by simp [evalPatchWalk, hv1, hv2])
          (by simp [evalPatchWalk, hv1', hv2']) hsp_m hsP hs_after' ⟨u₁, u₂, hu_eq⟩
  | pentFwd idx vp =>
    dsimp only [applyPatchMove] at hmv
    set pre := qs.take idx
    rcases hdrop : qs.drop idx with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, suf⟩⟩⟩
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv
      rcases hpre : evalPatchWalk forb P₀ pre with _ | P
      · simp only [hpre] at hmv; nomatch hmv
      · simp only [hpre] at hmv
        split_ifs at hmv with hguard
        cases hmv
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hsq0⟩, hsq1⟩, hsq2⟩, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hsp5⟩,
          hvr1⟩, hvr2⟩, hsp_m⟩ := hguard
        have hq_eq : qs = pre ++ [q₀, q₁, q₂] ++ suf := by
          have := (List.take_append_drop idx qs).symm
          simpa [pre, hdrop, List.append_assoc] using this
        have hev_mid : evalPatchWalk forb P [q₀, q₁, q₂] =
            some (stepPatch (stepPatch (stepPatch P q₀) q₁) q₂) := by
          have htot := hev
          rw [hq_eq, List.append_assoc, evalPatchWalk_append forb P₀ P pre _ hpre] at htot
          simp only [evalPatchWalk, List.cons_append] at htot ⊢
          split_ifs at htot with g0 g1 g2
          simp [g0, g1, g2]
        obtain ⟨H_mid, hsP, -⟩ := liftPatchWalk hs₀ pre hpre
        obtain ⟨H_after, hs_after', u₁, u₂, hu_eq⟩ :=
          local_pentFwd_sound hsP hd hsq0 hsq1 hsq2 hv0 hv1 hv2 hv3 hv4 hsp5 hvr1 hvr2
        refine finish_splice (mid := [q₀, q₁, q₂])
          (mid' := [revQuad (pentQuadAt vp 4), revQuad (pentQuadAt vp 3)]) (suf := suf)
          hq_eq (by simp [List.append_assoc]) hpre hev_mid
          (by simp [evalPatchWalk, hvr1, hvr2]) hsp_m hsP hs_after' ⟨u₁, u₂, hu_eq⟩
  | pentRev idx vp =>
    dsimp only [applyPatchMove] at hmv
    set pre := qs.take idx
    rcases hdrop : qs.drop idx with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, suf⟩⟩⟩
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv; nomatch hmv
    · simp only [hdrop] at hmv
      rcases hpre : evalPatchWalk forb P₀ pre with _ | P
      · simp only [hpre] at hmv; nomatch hmv
      · simp only [hpre] at hmv
        split_ifs at hmv with hguard
        cases hmv
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hsq0⟩, hsq1⟩, hsq2⟩, g0⟩, g1⟩, g2⟩, hv3⟩, hv4⟩, hv0⟩,
          hv1⟩, hv2⟩, hsp_end⟩, hsp_m⟩ := hguard
        obtain ⟨H_mid, hsP, -⟩ := liftPatchWalk hs₀ pre hpre
        obtain ⟨H_after, hs_after', u₁, u₂, hu_eq⟩ :=
          local_pentRev_sound hsP hd hsq0 hsq1 hsq2 hv3 hv4 hv0 hv1 hv2 hsp_end
        refine finish_splice (mid := [q₀, q₁, q₂])
          (mid' := [pentQuadAt vp 3, pentQuadAt vp 4]) (suf := suf)
          (by
            have := (List.take_append_drop idx qs).symm
            simpa [pre, hdrop, List.append_assoc] using this)
          (by simp [List.append_assoc]) hpre
          (by simp [evalPatchWalk, g0, g1, g2])
          (by simp [evalPatchWalk, hv3, hv4]) hsp_m hsP hs_after' ⟨u₁, u₂, hu_eq⟩

private theorem checkHomotopyAux_sound {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P₀ P_end : List (PatchTri m)} {H₀ : FlipTriangulation n outer}
    (hs₀ : IsPatchState emb forb R P₀ H₀) {qs : List (Quad m)} {mvs : List (PatchMove m)}
    (hev : evalPatchWalk forb P₀ qs = some P_end) (hsp0 : samePatch P_end P₀ = true)
    (hchk : checkHomotopyAux forb P₀ qs mvs = true) :
    ∀ tr : GlobalQuadTrace H₀ (qs.map (mapQuad emb)) H₀,
      tr.toHom = 𝟙 (⟨H₀⟩ : AbstractFlipGroupoid n outer) := by
  induction mvs generalizing qs P_end with
  | nil =>
    simp only [checkHomotopyAux, List.isEmpty_iff] at hchk
    subst hchk
    intro tr
    cases tr
    rfl
  | cons mv rmvs ih =>
    simp only [checkHomotopyAux] at hchk
    rcases hmv : applyPatchMove forb P₀ qs mv with _ | qs'
    · simp only [hmv] at hchk; nomatch hchk
    · simp only [hmv] at hchk
      obtain ⟨P_end', hev', hsp0', hhom_eq⟩ := applyPatchMove_sound hs₀ hev hsp0 hmv
      obtain ⟨H_end', hs_end', ⟨tr₂_raw⟩⟩ := liftPatchWalk hs₀ qs' hev'
      have hend : H_end' = H₀ := eq_of_isPatchState_samePatch hs_end' hs₀ hsp0'
      let tr₂ : GlobalQuadTrace H₀ (qs'.map (mapQuad emb)) H₀ := tr₂_raw.castEnd hend
      intro tr₁
      rw [hhom_eq tr₁ tr₂]
      exact ih hev' hsp0' hchk tr₂

/-- Soundness of `checkHomotopy`: any global closed quad trace matching a local loop `qs_init`
accepted by `checkHomotopy` represents the identity morphism in `AbstractFlipGroupoid`. -/
theorem checkHomotopy_sound {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P₀ : List (PatchTri m)} {H₀ : FlipTriangulation n outer}
    (hs₀ : IsPatchState emb forb R P₀ H₀)
    {qs qs_init : List (Quad m)} {mvs : List (PatchMove m)}
    (hchk : checkHomotopy forb P₀ qs_init mvs = true)
    (hsame : List.Forall₂ (fun a b ↦ sameQuad a b = true) qs qs_init)
    (tr : GlobalQuadTrace H₀ (qs.map (mapQuad emb)) H₀) :
    tr.toHom = 𝟙 (⟨H₀⟩ : AbstractFlipGroupoid n outer) := by
  unfold checkHomotopy at hchk
  rcases hev : evalPatchWalk forb P₀ qs_init with _ | P_end
  · simp only [hev] at hchk; nomatch hchk
  · simp only [hev, Bool.and_eq_true] at hchk
    have hf_map : List.Forall₂ (fun a b ↦ sameQuad a b = true)
        (qs.map (mapQuad emb)) (qs_init.map (mapQuad emb)) := by
      clear hchk hev tr
      induction hsame with
      | nil => exact .nil
      | cons h1 _ ih => exact .cons (sameQuad_mapQuad emb h1) ih
    obtain ⟨tr_init, hhom⟩ := tr.congrSameWalk hf_map
    rw [← hhom]
    exact checkHomotopyAux_sound hs₀ hev hchk.1 hchk.2 tr_init


end Papers.arxiv_2606_20473

end
