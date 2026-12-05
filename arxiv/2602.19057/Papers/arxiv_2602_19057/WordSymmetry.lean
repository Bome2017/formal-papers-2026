module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2602_19057.TorusCode

import Mathlib.Data.Fintype.Prod

/-!
# Word Symmetries, Torus CSS Code Isomorphisms, and Lexicographic Canonicalization

Formalizes Section IV and Appendices C–D of Rowshan (`arXiv:2602.19057v1`) under standard Lean
axioms:

1. **Dihedral symmetries (`D4Sym`, `d4LinearEquiv`, `d4ActWord`)**: action of `D_4` on cardinal
   directions, `ℤ × ℤ`, route offsets, support patterns, square even tori
   (`d4TorusCSSPermEquiv`), and axis-preserving rectangular even tori (`d4RectCSSPermEquiv`).
2. **Reversal with direction inversion (`revInvWord`, `evenShiftDataEquiv`)**: support-pattern
   shift by `-2 • walkEndpoint W` and explicit `CSSCode.PermEquiv` (`revInvWordCSSPermEquiv`) on
   every even torus.
3. **Cyclic shifts (`cyclicShiftWord`)**: closed-walk support-pattern shift and `CSSCode.PermEquiv`
   (`cyclicShiftWordCSSPermEquiv`), together with the open-walk counterexample `wordNEEN` vs.
   `wordEENN` (`not_exists_affineEquiv_supportPattern_wordNEEN_wordEENN`,
   `not_commuting_wordEENN_rowAlternating_8_6`).
4. **Word equivalence and canonicalization (`wordOrbit`, `closedSafeWordOrbit`, `WordEquiv`,
   `canonicalWord`)**: orbit cardinality bound `≤ 16 * W.length`, combined closed-walk affine
   support-pattern and torus `CSSCode.PermEquiv` theorems
   (`exists_affine_supportPattern_of_wordEquiv_closed`, `exists_cssPermEquiv_of_wordEquiv_closed`),
   and lexicographic canonical representative characterization `wordEquiv_iff_canonicalWord_eq`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

See `README.md#formalization-notes` for open-walk cyclic shifts in `\label{prop:equiv}`.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset Matrix InformationTheory

/-! ### Section IV.A: Dihedral symmetries and torus CSS code isomorphism -/

/-- Elements of the dihedral symmetry group `D_4` of the square lattice. -/
inductive D4Sym
  | id | rot90 | rot180 | rot270 | reflX | reflY | reflDiag | reflAntiDiag
  deriving DecidableEq, Repr

/-- Finite enumeration of the eight elements of `D4Sym`. -/
instance instFintypeD4Sym : Fintype D4Sym where
  elems := {.id, .rot90, .rot180, .rot270, .reflX, .reflY, .reflDiag, .reflAntiDiag}
  complete g := by cases g <;> simp

@[simp] theorem card_d4Sym : Fintype.card D4Sym = 8 := rfl

/-- Action of `D4Sym` on cardinal directions `{N, E, S, W}`. -/
@[expose] def d4ActDir : D4Sym → Dir → Dir
  | .id, d => d
  | .rot90, .N => .W | .rot90, .E => .N | .rot90, .S => .E | .rot90, .W => .S
  | .rot180, .N => .S | .rot180, .E => .W | .rot180, .S => .N | .rot180, .W => .E
  | .rot270, .N => .E | .rot270, .E => .S | .rot270, .S => .W | .rot270, .W => .N
  | .reflX, .N => .N | .reflX, .E => .W | .reflX, .S => .S | .reflX, .W => .E
  | .reflY, .N => .S | .reflY, .E => .E | .reflY, .S => .N | .reflY, .W => .W
  | .reflDiag, .N => .E | .reflDiag, .E => .N | .reflDiag, .S => .W | .reflDiag, .W => .S
  | .reflAntiDiag, .N => .W | .reflAntiDiag, .E => .S
  | .reflAntiDiag, .S => .E | .reflAntiDiag, .W => .N

namespace D4Sym
/-- Composition in `D4Sym` matching composition of actions on directions. -/
@[expose] def mul (g₁ g₂ : D4Sym) : D4Sym :=
  match d4ActDir g₁ (d4ActDir g₂ .E), d4ActDir g₁ (d4ActDir g₂ .N) with
  | .E, .N => .id | .N, .W => .rot90 | .W, .S => .rot180 | .S, .E => .rot270
  | .W, .N => .reflX | .E, .S => .reflY | .N, .E => .reflDiag | _, _ => .reflAntiDiag
/-- Inverse element in `D4Sym`. -/
@[expose] def inv : D4Sym → D4Sym | .rot90 => .rot270 | .rot270 => .rot90 | g => g
/-- Axis-preserving subgroup `{id, rot180, reflX, reflY}` acting on rectangular tori. -/
@[expose] def isAxisPreserving : D4Sym → Bool
  | .id | .rot180 | .reflX | .reflY => true
  | .rot90 | .rot270 | .reflDiag | .reflAntiDiag => false
@[simp, grind =] theorem inv_mul_self (g : D4Sym) : g.inv.mul g = .id := by cases g <;> rfl
@[simp, grind =] theorem mul_inv_self (g : D4Sym) : g.mul g.inv = .id := by cases g <;> rfl
end D4Sym

@[simp, grind =] theorem d4ActDir_id (d : Dir) : d4ActDir .id d = d := rfl
@[simp, grind =] theorem d4ActDir_mul (g₁ g₂ : D4Sym) (d : Dir) :
    d4ActDir (g₁.mul g₂) d = d4ActDir g₁ (d4ActDir g₂ d) := by
  cases g₁ <;> cases g₂ <;> cases d <;> rfl
@[simp, grind =] theorem d4ActDir_neg (g : D4Sym) (d : Dir) :
    d4ActDir g d.neg = (d4ActDir g d).neg := by cases g <;> cases d <;> rfl

private def d4VecFun : D4Sym → ℤ × ℤ → ℤ × ℤ
  | .id, v => (v.1, v.2) | .rot90, v => (-v.2, v.1)
  | .rot180, v => (-v.1, -v.2) | .rot270, v => (v.2, -v.1)
  | .reflX, v => (-v.1, v.2) | .reflY, v => (v.1, -v.2)
  | .reflDiag, v => (v.2, v.1) | .reflAntiDiag, v => (-v.2, -v.1)

/-- Lattice automorphism `(ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)` attached to `g : D4Sym`. -/
def d4LinearEquiv (g : D4Sym) : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun := d4VecFun g
  map_add' _ _ := by cases g <;> ext <;> dsimp [d4VecFun] <;> omega
  map_smul' _ _ := by cases g <;> ext <;> simp [d4VecFun, mul_neg]
  invFun := d4VecFun g.inv
  left_inv _ := by cases g <;> ext <;> dsimp [d4VecFun, D4Sym.inv] <;> omega
  right_inv _ := by cases g <;> ext <;> dsimp [d4VecFun, D4Sym.inv] <;> omega

@[simp] theorem d4LinearEquiv_id (v : ℤ × ℤ) : d4LinearEquiv .id v = v := by ext <;> rfl
theorem d4LinearEquiv_mul (g₁ g₂ : D4Sym) (v : ℤ × ℤ) :
    d4LinearEquiv (g₁.mul g₂) v = d4LinearEquiv g₁ (d4LinearEquiv g₂ v) := by
  cases g₁ <;> cases g₂ <;> ext <;> dsimp [d4LinearEquiv, d4VecFun, D4Sym.mul, d4ActDir] <;> omega
@[simp, grind =] theorem step_d4ActDir (g : D4Sym) (d : Dir) :
    (d4ActDir g d).step = d4LinearEquiv g d.step := by cases g <;> cases d <;> rfl
theorem even_d4LinearEquiv_sum_iff (g : D4Sym) (v : ℤ × ℤ) :
    Even ((d4LinearEquiv g v).1 + (d4LinearEquiv g v).2) ↔ Even (v.1 + v.2) := by
  rw [Int.even_iff, Int.even_iff]; cases g <;> dsimp [d4LinearEquiv, d4VecFun] <;> omega

/-- Letter-by-letter action of `D4Sym` on a direction word. -/
@[expose] def d4ActWord (g : D4Sym) (W : DirectionWord) : DirectionWord := W.map (d4ActDir g)

theorem d4ActWord_def (g : D4Sym) (W : DirectionWord) : d4ActWord g W = W.map (d4ActDir g) := rfl
@[simp, grind =] theorem length_d4ActWord (g : D4Sym) (W : DirectionWord) :
    (d4ActWord g W).length = W.length := List.length_map _
@[simp, grind =] theorem d4ActWord_id (W : DirectionWord) : d4ActWord .id W = W := List.map_id W
@[simp, grind =] theorem d4ActWord_mul (g₁ g₂ : D4Sym) (W : DirectionWord) :
    d4ActWord (g₁.mul g₂) W = d4ActWord g₁ (d4ActWord g₂ W) := by simp [d4ActWord_def, List.map_map]

private lemma list_sum_map_addHom (f : (ℤ × ℤ) →+ (ℤ × ℤ)) (L : List (ℤ × ℤ)) :
    (L.map f).sum = f L.sum := by induction L with | nil => simp | cons x xs ih => simp [ih]

theorem walkPos_d4ActWord (g : D4Sym) (W : DirectionWord) (j : ℕ) :
    walkPos (d4ActWord g W) j = d4LinearEquiv g (walkPos W j) := by
  rw [walkPos_def, walkPos_def, d4ActWord_def, ← List.map_take, List.map_map,
    show Dir.step ∘ d4ActDir g = d4LinearEquiv g ∘ Dir.step from funext (step_d4ActDir g),
    ← List.map_map]
  exact list_sum_map_addHom (d4LinearEquiv g).toAddMonoidHom _

theorem walkEndpoint_d4ActWord (g : D4Sym) (W : DirectionWord) :
    walkEndpoint (d4ActWord g W) = d4LinearEquiv g (walkEndpoint W) := by
  rw [← walkPos_length, length_d4ActWord, walkPos_d4ActWord, walkPos_length]

theorem routeOffset_d4ActWord (g : D4Sym) (W : DirectionWord) (j : ℕ) :
    routeOffset (d4ActWord g W) j = d4LinearEquiv g (routeOffset W j) := by
  rw [routeOffset_def, routeOffset_def, walkPos_d4ActWord, walkPos_d4ActWord, ← map_add]

theorem routeOffsets_d4ActWord (g : D4Sym) (W : DirectionWord) :
    routeOffsets (d4ActWord g W) = (routeOffsets W).map (d4LinearEquiv g) := by
  rw [routeOffsets_def, routeOffsets_def, length_d4ActWord, List.map_map]
  exact List.map_congr_left fun j _ ↦ routeOffset_d4ActWord g W j

theorem supportPattern_d4ActWord (g : D4Sym) (W : DirectionWord) :
    supportPattern (d4ActWord g W) = (supportPattern W).image (d4LinearEquiv g) := by
  ext q; simp only [mem_supportPattern_iff, length_d4ActWord, Finset.mem_image]
  refine ⟨fun ⟨j, hj, hq⟩ ↦ ⟨routeOffset W j, ⟨j, hj, rfl⟩,
    (routeOffset_d4ActWord g W j).symm.trans hq⟩, ?_⟩
  rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, routeOffset_d4ActWord g W j⟩

private lemma zmod_val_neg_mod_two {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n) :
    (-x).val % 2 = x.val % 2 := by simpa using zmod_val_sub_mod_two hn 0 x
private def dataEquivOfSite {Lx Ly : ℕ} (e : TorusSite Lx Ly ≃ TorusSite Lx Ly)
    (hpar : ∀ p, ((e p).1.val + (e p).2.val) % 2 = (p.1.val + p.2.val) % 2) :
    DataSite Lx Ly ≃ DataSite Lx Ly :=
  e.subtypeEquiv fun p ↦ by rw [isDataSite_def, isDataSite_def, Nat.even_iff, Nat.even_iff, hpar p]
private def ancillaEquivOfSite {Lx Ly : ℕ} (e : TorusSite Lx Ly ≃ TorusSite Lx Ly)
    (hpar : ∀ p, ((e p).1.val + (e p).2.val) % 2 = (p.1.val + p.2.val) % 2) :
    AncillaSite Lx Ly ≃ AncillaSite Lx Ly :=
  e.subtypeEquiv fun p ↦ by
    rw [isAncillaSite_def, isAncillaSite_def, Nat.odd_iff, Nat.odd_iff, hpar p]

section EquivariantCSS
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
  {W W' : DirectionWord} (eData : DataSite Lx Ly ≃ DataSite Lx Ly)
  (eAnc : AncillaSite Lx Ly ≃ AncillaSite Lx Ly) (eStep : Fin W'.length ≃ Fin W.length)
private def Intertwines : Prop :=
  ∀ a (j : Fin W'.length),
    translateAncillaByOffset hLx hLy (eAnc a) (routeOffset W' j) (odd_routeOffset_sum W' j.isLt) =
    eData (translateAncillaByOffset hLx hLy a (routeOffset W (eStep j))
      (odd_routeOffset_sum W (eStep j).isLt))
private lemma routeCheckRow_equivariant (htrans : Intertwines hLx hLy eData eAnc eStep)
    (a : AncillaSite Lx Ly) (d : DataSite Lx Ly) :
    routeCheckRow Lx Ly hLx hLy W' (eAnc a) (eData d) = routeCheckRow Lx Ly hLx hLy W a d := by
  rw [Intertwines] at htrans; rw [routeCheckRow_def, routeCheckRow_def, Finset.sum_apply,
    Finset.sum_apply]; simp_rw [htrans]; rw [← eStep.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.single_apply, eData.injective.eq_iff]
private lemma isCommutingTorusLayout_iff_of_equivariant
    (htrans : Intertwines hLx hLy eData eAnc eStep) (α : TorusLayout Lx Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy W' (α ∘ eAnc.symm) ↔
      IsCommutingTorusLayout Lx Ly hLx hLy W α := by
  rw [isCommutingTorusLayout_iff_dotProduct, isCommutingTorusLayout_iff_dotProduct]
  have hdot : ∀ a b : AncillaSite Lx Ly,
      routeCheckRow Lx Ly hLx hLy W' (eAnc a) ⬝ᵥ routeCheckRow Lx Ly hLx hLy W' (eAnc b) =
        routeCheckRow Lx Ly hLx hLy W a ⬝ᵥ routeCheckRow Lx Ly hLx hLy W b := fun a b ↦ by
    simp only [dotProduct]; rw [← eData.sum_comp]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [routeCheckRow_equivariant hLx hLy eData eAnc eStep htrans,
        routeCheckRow_equivariant hLx hLy eData eAnc eStep htrans]
  refine ⟨fun h' a b ↦ (hdot a.1 b.1).symm.trans (h' ⟨eAnc a.1, by simp [a.2]⟩
    ⟨eAnc b.1, by simp [b.2]⟩), fun h a' b' ↦ ?_⟩
  simpa [← hdot (eAnc.symm a'.1) (eAnc.symm b'.1)] using
    h ⟨eAnc.symm a'.1, a'.2⟩ ⟨eAnc.symm b'.1, b'.2⟩
private def cssPermEquivOfEquivariant (htrans : Intertwines hLx hLy eData eAnc eStep)
    (α : TorusLayout Lx Ly) (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α)
    (hcomm' : IsCommutingTorusLayout Lx Ly hLx hLy W' (α ∘ eAnc.symm)) :
    CSSCode.PermEquiv (directionalCSSCode Lx Ly hLx hLy W α hcomm)
      (directionalCSSCode Lx Ly hLx hLy W' (α ∘ eAnc.symm) hcomm') where
  eX := eAnc.subtypeEquiv fun _ ↦ by simp
  eZ := eAnc.subtypeEquiv fun _ ↦ by simp
  eQ := eData
  hX_eq := by
    ext a d; simp only [submatrix_apply, directionalCSSCode_hX, hxMatrix_apply,
      Equiv.subtypeEquiv_apply]
    exact routeCheckRow_equivariant hLx hLy eData eAnc eStep htrans a.1 d
  hZ_eq := by
    ext b d; simp only [submatrix_apply, directionalCSSCode_hZ, hzMatrix_apply,
      Equiv.subtypeEquiv_apply]
    exact routeCheckRow_equivariant hLx hLy eData eAnc eStep htrans b.1 d
end EquivariantCSS

private def d4SquareFun (L : ℕ) : D4Sym → TorusSite L L → TorusSite L L
  | .id, p => (p.1, p.2) | .rot90, p => (-p.2, p.1)
  | .rot180, p => (-p.1, -p.2) | .rot270, p => (p.2, -p.1)
  | .reflX, p => (-p.1, p.2) | .reflY, p => (p.1, -p.2)
  | .reflDiag, p => (p.2, p.1) | .reflAntiDiag, p => (-p.2, -p.1)
/-- Action of `g : D4Sym` as an additive equivalence of the square torus `ZMod L × ZMod L`. -/
def d4TorusEquiv (g : D4Sym) (L : ℕ) : TorusSite L L ≃+ TorusSite L L where
  toFun := d4SquareFun L g; invFun := d4SquareFun L g.inv
  left_inv p := by cases g <;> ext <;> simp [d4SquareFun, D4Sym.inv]
  right_inv p := by cases g <;> ext <;> simp [d4SquareFun, D4Sym.inv]
  map_add' _ _ := by cases g <;> ext <;> dsimp [d4SquareFun] <;> abel
private lemma d4Square_par (g : D4Sym) {L : ℕ} [NeZero L] (hL : Even L) (p : TorusSite L L) :
    ((d4TorusEquiv g L p).1.val + (d4TorusEquiv g L p).2.val) % 2 = (p.1.val + p.2.val) % 2 := by
  have hx := zmod_val_neg_mod_two hL p.1; have hy := zmod_val_neg_mod_two hL p.2
  cases g <;> dsimp [d4TorusEquiv, d4SquareFun] <;> omega
/-- Induced permutation of `DataSite L L` under `g : D4Sym` on an even square torus. -/
def d4TorusDataEquiv (g : D4Sym) (L : ℕ) [NeZero L] (hL : Even L) : DataSite L L ≃ DataSite L L :=
  dataEquivOfSite (d4TorusEquiv g L).toEquiv (d4Square_par g hL)
/-- Induced permutation of `AncillaSite L L` under `g : D4Sym` on an even square torus. -/
def d4TorusAncillaEquiv (g : D4Sym) (L : ℕ) [NeZero L] (hL : Even L) :
    AncillaSite L L ≃ AncillaSite L L :=
  ancillaEquivOfSite (d4TorusEquiv g L).toEquiv (d4Square_par g hL)
private lemma d4Torus_intertwine (g : D4Sym) (L : ℕ) [NeZero L] (hL : Even L)
    (W : DirectionWord) : Intertwines hL hL (d4TorusDataEquiv g L hL)
      (d4TorusAncillaEquiv g L hL) (finCongr (length_d4ActWord g W)) := fun a j ↦ by
  ext <;> (simp only [coe_translateAncillaByOffset, routeOffset_d4ActWord, finCongr_apply,
    Fin.val_cast]; cases g <;> simp [d4TorusDataEquiv, d4TorusAncillaEquiv, dataEquivOfSite,
    ancillaEquivOfSite, d4TorusEquiv, d4SquareFun, d4LinearEquiv, d4VecFun] <;> abel)
theorem isCommutingTorusLayout_d4ActWord_iff (g : D4Sym) (L : ℕ) [NeZero L] (hL : Even L)
    (W : DirectionWord) (α : TorusLayout L L) :
    IsCommutingTorusLayout L L hL hL (d4ActWord g W) (α ∘ (d4TorusAncillaEquiv g L hL).symm) ↔
      IsCommutingTorusLayout L L hL hL W α :=
  isCommutingTorusLayout_iff_of_equivariant hL hL (d4TorusDataEquiv g L hL)
    (d4TorusAncillaEquiv g L hL) (finCongr (length_d4ActWord g W)) (d4Torus_intertwine g L hL W) α
/-- Explicit `CSSCode.PermEquiv` induced by any `g : D4Sym` on an even square torus. -/
def d4TorusCSSPermEquiv (g : D4Sym) (L : ℕ) [NeZero L] (hL : Even L)
    (W : DirectionWord) (α : TorusLayout L L) (hcomm : IsCommutingTorusLayout L L hL hL W α) :
    CSSCode.PermEquiv (directionalCSSCode L L hL hL W α hcomm)
      (directionalCSSCode L L hL hL (d4ActWord g W) (α ∘ (d4TorusAncillaEquiv g L hL).symm)
        ((isCommutingTorusLayout_d4ActWord_iff g L hL W α).mpr hcomm)) :=
  cssPermEquivOfEquivariant hL hL (d4TorusDataEquiv g L hL) (d4TorusAncillaEquiv g L hL)
    (finCongr (length_d4ActWord g W)) (d4Torus_intertwine g L hL W) α hcomm _

private def d4RectFun (Lx Ly : ℕ) : D4Sym → TorusSite Lx Ly → TorusSite Lx Ly
  | .rot180, p => (-p.1, -p.2) | .reflX, p => (-p.1, p.2)
  | .reflY, p => (p.1, -p.2) | _, p => (p.1, p.2)
/-- Action of an axis-preserving `g : D4Sym` on a rectangular torus `ZMod Lx × ZMod Ly`. -/
def d4RectTorusEquiv (g : D4Sym) (Lx Ly : ℕ) : TorusSite Lx Ly ≃ TorusSite Lx Ly where
  toFun := d4RectFun Lx Ly g; invFun := d4RectFun Lx Ly g
  left_inv p := by cases g <;> ext <;> simp [d4RectFun]
  right_inv p := by cases g <;> ext <;> simp [d4RectFun]
private lemma d4Rect_par (g : D4Sym) {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (p : TorusSite Lx Ly) :
    ((d4RectTorusEquiv g Lx Ly p).1.val + (d4RectTorusEquiv g Lx Ly p).2.val) % 2 =
      (p.1.val + p.2.val) % 2 := by
  have hx := zmod_val_neg_mod_two hLx p.1; have hy := zmod_val_neg_mod_two hLy p.2
  cases g <;> dsimp [d4RectTorusEquiv, d4RectFun] <;> omega
/-- Induced permutation of `DataSite Lx Ly` under an axis-preserving element of `D4Sym`. -/
def d4RectDataEquiv (g : D4Sym) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) : DataSite Lx Ly ≃ DataSite Lx Ly :=
  dataEquivOfSite (d4RectTorusEquiv g Lx Ly) (d4Rect_par g hLx hLy)
/-- Induced permutation of `AncillaSite Lx Ly` under an axis-preserving element of `D4Sym`. -/
def d4RectAncillaEquiv (g : D4Sym) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) : AncillaSite Lx Ly ≃ AncillaSite Lx Ly :=
  ancillaEquivOfSite (d4RectTorusEquiv g Lx Ly) (d4Rect_par g hLx hLy)
private lemma d4Rect_intertwine {g : D4Sym} (hg : g.isAxisPreserving = true)
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) :
    Intertwines hLx hLy (d4RectDataEquiv g Lx Ly hLx hLy) (d4RectAncillaEquiv g Lx Ly hLx hLy)
      (finCongr (length_d4ActWord g W)) := fun a j ↦ by
  cases g <;> simp only [D4Sym.isAxisPreserving, Bool.false_eq_true] at hg <;>
    (ext <;> simp [coe_translateAncillaByOffset, routeOffset_d4ActWord, d4RectDataEquiv,
       d4RectAncillaEquiv, dataEquivOfSite, ancillaEquivOfSite, d4RectTorusEquiv, d4RectFun,
       d4LinearEquiv, d4VecFun] <;> abel)
theorem isCommutingTorusLayout_d4ActWord_rect_iff {g : D4Sym} (hg : g.isAxisPreserving = true)
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy (d4ActWord g W)
      (α ∘ (d4RectAncillaEquiv g Lx Ly hLx hLy).symm) ↔
      IsCommutingTorusLayout Lx Ly hLx hLy W α :=
  isCommutingTorusLayout_iff_of_equivariant hLx hLy (d4RectDataEquiv g Lx Ly hLx hLy)
    (d4RectAncillaEquiv g Lx Ly hLx hLy) (finCongr (length_d4ActWord g W))
    (d4Rect_intertwine hg Lx Ly hLx hLy W) α
/-- Axis-preserving reflections (`id`, `rot180`, `reflX`, `reflY`) induce an explicit
`CSSCode.PermEquiv` on arbitrary rectangular even tori `ZMod Lx × ZMod Ly`. -/
def d4RectCSSPermEquiv {g : D4Sym} (hg : g.isAxisPreserving = true)
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    CSSCode.PermEquiv (directionalCSSCode Lx Ly hLx hLy W α hcomm)
      (directionalCSSCode Lx Ly hLx hLy (d4ActWord g W)
        (α ∘ (d4RectAncillaEquiv g Lx Ly hLx hLy).symm)
        ((isCommutingTorusLayout_d4ActWord_rect_iff hg Lx Ly hLx hLy W α).mpr hcomm)) :=
  cssPermEquivOfEquivariant hLx hLy (d4RectDataEquiv g Lx Ly hLx hLy)
    (d4RectAncillaEquiv g Lx Ly hLx hLy) (finCongr (length_d4ActWord g W))
    (d4Rect_intertwine hg Lx Ly hLx hLy W) α hcomm _

/-! ### Section IV.B: Reversal with direction inversion and even torus shifts -/

private def evenShiftSiteEquiv (Lx Ly : ℕ) (u : ℤ × ℤ) : TorusSite Lx Ly ≃ TorusSite Lx Ly where
  toFun p := (p.1 + ((2 * u.1 : ℤ) : ZMod Lx), p.2 + ((2 * u.2 : ℤ) : ZMod Ly))
  invFun p := (p.1 - ((2 * u.1 : ℤ) : ZMod Lx), p.2 - ((2 * u.2 : ℤ) : ZMod Ly))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
private lemma evenShift_par {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : ℤ × ℤ) (p : TorusSite Lx Ly) :
    ((evenShiftSiteEquiv Lx Ly u p).1.val + (evenShiftSiteEquiv Lx Ly u p).2.val) % 2 =
      (p.1.val + p.2.val) % 2 := by
  have hx1 := zmod_val_add_mod_two hLx p.1 ((2 * u.1 : ℤ) : ZMod Lx)
  have hx2 := zmod_val_intCast_mod_two hLx (2 * u.1)
  have hy1 := zmod_val_add_mod_two hLy p.2 ((2 * u.2 : ℤ) : ZMod Ly)
  have hy2 := zmod_val_intCast_mod_two hLy (2 * u.2); dsimp [evenShiftSiteEquiv]; omega
/-- Shifting torus coordinates by `(2 * u.1, 2 * u.2)` permutes `DataSite Lx Ly`. -/
def evenShiftDataEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : ℤ × ℤ) : DataSite Lx Ly ≃ DataSite Lx Ly :=
  dataEquivOfSite (evenShiftSiteEquiv Lx Ly u) (evenShift_par hLx hLy u)
/-- Shifting torus coordinates by `(2 * u.1, 2 * u.2)` permutes `AncillaSite Lx Ly`. -/
def evenShiftAncillaEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : ℤ × ℤ) : AncillaSite Lx Ly ≃ AncillaSite Lx Ly :=
  ancillaEquivOfSite (evenShiftSiteEquiv Lx Ly u) (evenShift_par hLx hLy u)
@[simp] theorem coe_evenShiftDataEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : ℤ × ℤ) (d : DataSite Lx Ly) :
    (evenShiftDataEquiv Lx Ly hLx hLy u d).1 =
      (d.1.1 + ((2 * u.1 : ℤ) : ZMod Lx), d.1.2 + ((2 * u.2 : ℤ) : ZMod Ly)) := by rfl
@[simp] theorem coe_evenShiftDataEquiv_symm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : ℤ × ℤ) (d : DataSite Lx Ly) :
    ((evenShiftDataEquiv Lx Ly hLx hLy u).symm d).1 =
      (d.1.1 - ((2 * u.1 : ℤ) : ZMod Lx), d.1.2 - ((2 * u.2 : ℤ) : ZMod Ly)) := by rfl
@[simp] theorem coe_evenShiftAncillaEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : ℤ × ℤ) (a : AncillaSite Lx Ly) :
    (evenShiftAncillaEquiv Lx Ly hLx hLy u a).1 =
      (a.1.1 + ((2 * u.1 : ℤ) : ZMod Lx), a.1.2 + ((2 * u.2 : ℤ) : ZMod Ly)) := by rfl
/-- Shifting ancillas by an even vector `(2 * u.1, 2 * u.2)` preserves `rowAlternatingLayout`. -/
theorem rowAlternatingLayout_evenShiftAncillaEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : ℤ × ℤ) (a : AncillaSite Lx Ly) :
    rowAlternatingLayout Lx Ly (evenShiftAncillaEquiv Lx Ly hLx hLy u a) =
      rowAlternatingLayout Lx Ly a := by
  have hy1 := zmod_val_add_mod_two hLy a.1.2 ((2 * u.2 : ℤ) : ZMod Ly)
  have hy2 := zmod_val_intCast_mod_two hLy (2 * u.2)
  have hpar : Even (a.1.2 + ((2 * u.2 : ℤ) : ZMod Ly)).val ↔ Even a.1.2.val := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  rw [rowAlternatingLayout_apply, rowAlternatingLayout_apply, coe_evenShiftAncillaEquiv]
  dsimp only; simp only [hpar]

/-- Reversal with direction inversion (`N ↔ S`, `E ↔ W`). -/
@[expose] def revInvWord (W : DirectionWord) : DirectionWord := W.reverse.map Dir.neg
theorem revInvWord_def (W : DirectionWord) : revInvWord W = W.reverse.map Dir.neg := rfl
@[simp, grind =] theorem length_revInvWord (W : DirectionWord) :
    (revInvWord W).length = W.length := by simp [revInvWord_def]
@[simp, grind =] theorem revInvWord_revInvWord (W : DirectionWord) :
    revInvWord (revInvWord W) = W := by simp [revInvWord_def, List.map_reverse, Function.comp_def]
theorem d4ActWord_revInvWord (g : D4Sym) (W : DirectionWord) :
    d4ActWord g (revInvWord W) = revInvWord (d4ActWord g W) := by
  simp [d4ActWord_def, revInvWord_def, List.map_reverse, List.map_map]
theorem walkPos_revInvWord (W : DirectionWord) {j : ℕ} (hj : j ≤ W.length) :
    walkPos (revInvWord W) j = walkPos W (W.length - j) - walkEndpoint W := by
  induction j with
  | zero => rw [walkPos_zero, Nat.sub_zero, walkPos_length, sub_self]; rfl
  | succ j ih =>
    have hjlt : j < (revInvWord W).length := by rw [length_revInvWord]; omega
    rw [walkPos_succ (revInvWord W) hjlt, ih (by omega)]
    have hget : (revInvWord W)[j].step = -W[W.length - 1 - j].step := by simp [revInvWord_def]
    rw [hget, show W.length - j = (W.length - 1 - j) + 1 by omega,
      show W.length - (j + 1) = W.length - 1 - j by omega, walkPos_succ W (by omega)]; abel
@[simp, grind =] theorem walkEndpoint_revInvWord (W : DirectionWord) :
    walkEndpoint (revInvWord W) = -walkEndpoint W := by
  rw [← walkPos_length, walkPos_revInvWord W (by rw [length_revInvWord]),
    length_revInvWord, Nat.sub_self, walkPos_zero]; ext <;> simp
theorem routeOffset_revInvWord (W : DirectionWord) {j : ℕ} (hj : j < W.length) :
    routeOffset (revInvWord W) j =
      routeOffset W (W.length - 1 - j) - (2 : ℤ) • walkEndpoint W := by
  rw [routeOffset_def, walkPos_revInvWord W (by omega), walkPos_revInvWord W (by omega),
    routeOffset_def, show W.length - j = W.length - 1 - j + 1 by omega,
    show W.length - (j + 1) = W.length - 1 - j by omega, two_smul]; abel
theorem supportPattern_revInvWord (W : DirectionWord) :
    supportPattern (revInvWord W) =
      (supportPattern W).image (fun q ↦ q - (2 : ℤ) • walkEndpoint W) := by
  ext q; simp only [mem_supportPattern_iff, length_revInvWord, Finset.mem_image]
  refine ⟨fun ⟨j, hj, hq⟩ ↦ ⟨_, ⟨W.length - 1 - j, by omega, rfl⟩,
    (routeOffset_revInvWord W hj).symm.trans hq⟩, ?_⟩
  rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  exact ⟨W.length - 1 - k, by omega, by
    rw [routeOffset_revInvWord W (by omega), show W.length - 1 - (W.length - 1 - k) = k by omega]⟩
private def revFinEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun j := ⟨n - 1 - j.1, by omega⟩
  invFun j := ⟨n - 1 - j.1, by omega⟩
  left_inv j := by ext; dsimp only; omega
  right_inv j := by ext; dsimp only; omega
private lemma revInv_intertwine (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) :
    Intertwines hLx hLy (evenShiftDataEquiv Lx Ly hLx hLy (walkEndpoint W)).symm (Equiv.refl _)
      ((finCongr (length_revInvWord W)).trans (revFinEquiv W.length)) := fun a j ↦ by
  have hj : j.1 < W.length := by simpa using j.isLt
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    (rw [coe_evenShiftDataEquiv_symm, coe_translateAncillaByOffset, coe_translateAncillaByOffset]
     simp only [Equiv.trans_apply, Equiv.refl_apply, revFinEquiv, Equiv.coe_fn_mk, finCongr_apply,
       Fin.val_cast, routeOffset_revInvWord W hj, two_smul, Prod.fst_sub, Prod.snd_sub,
       Prod.fst_add, Prod.snd_add]; push_cast; ring)
theorem isCommutingTorusLayout_revInvWord_iff (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy (revInvWord W) α ↔
      IsCommutingTorusLayout Lx Ly hLx hLy W α :=
  isCommutingTorusLayout_iff_of_equivariant hLx hLy
    (evenShiftDataEquiv Lx Ly hLx hLy (walkEndpoint W)).symm (Equiv.refl _)
    ((finCongr (length_revInvWord W)).trans (revFinEquiv W.length))
    (revInv_intertwine Lx Ly hLx hLy W) α
/-- Explicit `CSSCode.PermEquiv` between `(revInvWord W, α)` and `(W, α)` on every even torus
`ZMod Lx × ZMod Ly` via data-site translation by `2 • walkEndpoint W`. -/
def revInvWordCSSPermEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    CSSCode.PermEquiv
      (directionalCSSCode Lx Ly hLx hLy (revInvWord W) α
        ((isCommutingTorusLayout_revInvWord_iff Lx Ly hLx hLy W α).mpr hcomm))
      (directionalCSSCode Lx Ly hLx hLy W α hcomm) :=
  (cssPermEquivOfEquivariant hLx hLy
    (evenShiftDataEquiv Lx Ly hLx hLy (walkEndpoint W)).symm (Equiv.refl _)
    ((finCongr (length_revInvWord W)).trans (revFinEquiv W.length))
    (revInv_intertwine Lx Ly hLx hLy W) α hcomm _).symm

/-! ### Section IV.C: Cyclic shifts, closed-walk isomorphism, and open-walk counterexample -/

/-- Cyclic left shift of a direction word by `k` steps (`k % W.length`). -/
@[expose] def cyclicShiftWord (k : ℕ) (W : DirectionWord) : DirectionWord :=
  if W.length = 0 then [] else W.drop (k % W.length) ++ W.take (k % W.length)
theorem cyclicShiftWord_def (k : ℕ) (W : DirectionWord) :
    cyclicShiftWord k W =
      if W.length = 0 then [] else W.drop (k % W.length) ++ W.take (k % W.length) := rfl
private lemma cyclicShiftWord_eq_drop_append_take (k : ℕ) (W : DirectionWord) :
    cyclicShiftWord k W = W.drop (k % W.length) ++ W.take (k % W.length) := by
  cases W <;> simp [cyclicShiftWord_def]
@[simp, grind =] theorem length_cyclicShiftWord (k : ℕ) (W : DirectionWord) :
    (cyclicShiftWord k W).length = W.length := by
  rw [cyclicShiftWord_eq_drop_append_take, List.length_append, List.length_drop, List.length_take]
  by_cases h : W.length = 0; · simp [h]
  · have := Nat.mod_lt k (Nat.pos_of_ne_zero h); omega
@[simp, grind =] theorem cyclicShiftWord_zero (W : DirectionWord) : cyclicShiftWord 0 W = W := by
  rw [cyclicShiftWord_eq_drop_append_take]; simp
theorem d4ActWord_cyclicShiftWord (g : D4Sym) (k : ℕ) (W : DirectionWord) :
    d4ActWord g (cyclicShiftWord k W) = cyclicShiftWord k (d4ActWord g W) := by
  rw [d4ActWord_def, cyclicShiftWord_eq_drop_append_take, cyclicShiftWord_eq_drop_append_take,
    d4ActWord_def, List.length_map, List.map_append, List.map_drop, List.map_take]
@[simp, grind =] theorem walkEndpoint_cyclicShiftWord (k : ℕ) (W : DirectionWord) :
    walkEndpoint (cyclicShiftWord k W) = walkEndpoint W := by
  rw [walkEndpoint_def, walkEndpoint_def, cyclicShiftWord_eq_drop_append_take, List.map_append,
    List.sum_append, add_comm, ← List.sum_append, ← List.map_append, List.take_append_drop]
private lemma getElem_cyclicShiftWord (k : ℕ) (W : DirectionWord) {j : ℕ}
    (hj : j < (cyclicShiftWord k W).length) :
    (cyclicShiftWord k W)[j] = W[(k % W.length + j) % W.length]'(Nat.mod_lt _
      (by have := length_cyclicShiftWord k W; omega)) := by
  have hw : 0 < W.length := by have := length_cyclicShiftWord k W; omega
  have hjw : j < W.length := by simpa using hj
  have hm : k % W.length < W.length := Nat.mod_lt k hw
  simp only [cyclicShiftWord_eq_drop_append_take]; rw [List.getElem_append]
  simp only [List.length_drop]; split_ifs with hlt
  · rw [List.getElem_drop]; simp [Nat.mod_eq_of_lt (by omega : k % W.length + j < W.length)]
  · rw [List.getElem_take, show k % W.length + j = (j - (W.length - k % W.length)) + W.length by
      omega]
    simp [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - (W.length - k % W.length) < W.length)]
theorem walkPos_cyclicShiftWord_of_closed (k : ℕ) {W : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) (hw : 0 < W.length) {j : ℕ} (hj : j ≤ W.length) :
    walkPos (cyclicShiftWord k W) j =
      walkPos W ((k % W.length + j) % W.length) - walkPos W (k % W.length) := by
  induction j with
  | zero => rw [walkPos_zero, add_zero, Nat.mod_eq_of_lt (Nat.mod_lt k hw), sub_self]; rfl
  | succ j ih =>
    have hjlt : j < (cyclicShiftWord k W).length := by rw [length_cyclicShiftWord]; omega
    rw [walkPos_succ (cyclicShiftWord k W) hjlt, ih (by omega), getElem_cyclicShiftWord k W hjlt]
    set r := (k % W.length + j) % W.length
    have hstep : walkPos W r - walkPos W (k % W.length) + (W[r]'(Nat.mod_lt _ hw)).step =
        walkPos W (r + 1) - walkPos W (k % W.length) := by
      rw [walkPos_succ W (Nat.mod_lt _ hw)]; abel
    have hmod : (k % W.length + (j + 1)) % W.length = (r + 1) % W.length := by
      rw [← add_assoc]; exact (Nat.ModEq.add_right 1 (Nat.mod_mod _ _)).symm
    rw [hstep, hmod]
    by_cases hr1 : r + 1 < W.length
    · rw [Nat.mod_eq_of_lt hr1]
    · have : r < W.length := Nat.mod_lt _ hw
      rw [show r + 1 = W.length by omega, Nat.mod_self, walkPos_length, hclosed, walkPos_zero]
theorem routeOffset_cyclicShiftWord_of_closed (k : ℕ) {W : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) {j : ℕ} (hj : j < W.length) :
    routeOffset (cyclicShiftWord k W) j =
      routeOffset W ((k % W.length + j) % W.length) - (2 : ℤ) • walkPos W (k % W.length) := by
  have hw : 0 < W.length := by omega
  have hj' : j < (cyclicShiftWord k W).length := by simpa using hj
  rw [routeOffset_eq_two_smul_add (cyclicShiftWord k W) hj',
    walkPos_cyclicShiftWord_of_closed k hclosed hw (by omega), getElem_cyclicShiftWord k W hj',
    routeOffset_eq_two_smul_add W (Nat.mod_lt _ hw), smul_sub]; abel
theorem routeOffsets_cyclicShiftWord_perm_of_closed (k : ℕ) {W : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) :
    List.Perm (routeOffsets (cyclicShiftWord k W))
      ((routeOffsets W).map (fun q ↦ q - (2 : ℤ) • walkPos W (k % W.length))) := by
  set L := (routeOffsets W).map (fun q ↦ q - (2 : ℤ) • walkPos W (k % W.length))
  suffices heq : routeOffsets (cyclicShiftWord k W) =
      L.drop (k % W.length) ++ L.take (k % W.length) by
    rw [heq]; exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  by_cases hw0 : W.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero hw0; subst hnil; simp [L, routeOffsets_def]
  · have hw : 0 < W.length := Nat.pos_of_ne_zero hw0
    have hLlen : L.length = W.length := by simp [L]
    have hm : k % W.length < W.length := Nat.mod_lt k hw
    refine List.ext_getElem (by simp [hLlen]; omega) fun j hj₁ _ ↦ ?_
    have hjw : j < W.length := by simpa using hj₁
    rw [show (routeOffsets (cyclicShiftWord k W))[j] = routeOffset (cyclicShiftWord k W) j by
      simp [routeOffsets_def], routeOffset_cyclicShiftWord_of_closed k hclosed hjw,
      List.getElem_append]
    simp only [List.length_drop, hLlen]; split_ifs with hlt
    · simp [L, routeOffsets_def, Nat.mod_eq_of_lt (by omega : k % W.length + j < W.length)]
    · rw [show k % W.length + j = (j - (W.length - k % W.length)) + W.length by omega]
      simp [L, routeOffsets_def, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j - (W.length - k % W.length) < W.length)]
private def cyclicFinEquiv (k n : ℕ) : Fin n ≃ Fin n where
  toFun j := ⟨(k % n + j.1) % n, Nat.mod_lt _ j.pos⟩
  invFun j := ⟨(n - k % n + j.1) % n, Nat.mod_lt _ j.pos⟩
  left_inv j := by
    have hm := Nat.mod_lt k j.pos; ext; dsimp only
    rw [Nat.add_mod (n - k % n), Nat.mod_mod, ← Nat.add_mod,
      show n - k % n + (k % n + j.1) = j.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv j := by
    have hm := Nat.mod_lt k j.pos; ext; dsimp only
    rw [show (k % n + (n - k % n + j.1) % n) % n = (k % n + (n - k % n + j.1)) % n from
      Nat.ModEq.add_left (k % n) (Nat.mod_mod _ _),
      show k % n + (n - k % n + j.1) = j.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
theorem supportPattern_cyclicShiftWord_of_closed (k : ℕ) {W : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) :
    supportPattern (cyclicShiftWord k W) =
      (supportPattern W).image (fun q ↦ q - (2 : ℤ) • walkPos W (k % W.length)) := by
  ext q; simp only [mem_supportPattern_iff, length_cyclicShiftWord, Finset.mem_image]
  refine ⟨fun ⟨j, hj, hq⟩ ↦ ⟨_, ⟨(k % W.length + j) % W.length, Nat.mod_lt _ (by omega), rfl⟩,
    (routeOffset_cyclicShiftWord_of_closed k hclosed hj).symm.trans hq⟩, ?_⟩
  rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  let j := (cyclicFinEquiv k W.length).symm ⟨r, hr⟩
  exact ⟨j.1, j.2, by
    have hr_eq : (k % W.length + j.1) % W.length = r :=
      congrArg Fin.val ((cyclicFinEquiv k W.length).apply_symm_apply ⟨r, hr⟩)
    rw [routeOffset_cyclicShiftWord_of_closed k hclosed j.2, hr_eq]⟩
private lemma cyclicShift_intertwine (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (k : ℕ) {W : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) :
    Intertwines hLx hLy (evenShiftDataEquiv Lx Ly hLx hLy (walkPos W (k % W.length))).symm
      (Equiv.refl _) ((finCongr (length_cyclicShiftWord k W)).trans (cyclicFinEquiv k W.length)) :=
  fun a j ↦ by
    have hj : j.1 < W.length := by simpa using j.isLt
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
      (rw [coe_evenShiftDataEquiv_symm, coe_translateAncillaByOffset, coe_translateAncillaByOffset]
       simp only [Equiv.trans_apply, Equiv.refl_apply, cyclicFinEquiv, Equiv.coe_fn_mk,
         finCongr_apply, Fin.val_cast, routeOffset_cyclicShiftWord_of_closed k hclosed hj,
         two_smul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; push_cast; ring)
theorem isCommutingTorusLayout_cyclicShiftWord_iff_of_closed (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (k : ℕ) {W : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) (α : TorusLayout Lx Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy (cyclicShiftWord k W) α ↔
      IsCommutingTorusLayout Lx Ly hLx hLy W α :=
  isCommutingTorusLayout_iff_of_equivariant hLx hLy
    (evenShiftDataEquiv Lx Ly hLx hLy (walkPos W (k % W.length))).symm (Equiv.refl _)
    ((finCongr (length_cyclicShiftWord k W)).trans (cyclicFinEquiv k W.length))
    (cyclicShift_intertwine Lx Ly hLx hLy k hclosed) α
/-- Explicit `CSSCode.PermEquiv` induced by any cyclic shift `cyclicShiftWord k W` of a closed
walk (`walkEndpoint W = (0, 0)`) on every even torus `ZMod Lx × ZMod Ly`. -/
def cyclicShiftWordCSSPermEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (k : ℕ) {W : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    CSSCode.PermEquiv
      (directionalCSSCode Lx Ly hLx hLy (cyclicShiftWord k W) α
        ((isCommutingTorusLayout_cyclicShiftWord_iff_of_closed Lx Ly hLx hLy k hclosed α).mpr
          hcomm))
      (directionalCSSCode Lx Ly hLx hLy W α hcomm) :=
  (cssPermEquivOfEquivariant hLx hLy
    (evenShiftDataEquiv Lx Ly hLx hLy (walkPos W (k % W.length))).symm (Equiv.refl _)
    ((finCongr (length_cyclicShiftWord k W)).trans (cyclicFinEquiv k W.length))
    (cyclicShift_intertwine Lx Ly hLx hLy k hclosed) α hcomm _).symm

/-! #### Open-walk counterexample (`wordNEEN` vs. `wordEENN`) -/

theorem cyclicShiftWord_one_wordNEEN : cyclicShiftWord 1 wordNEEN = wordEENN := by decide
theorem walkEndpoint_wordNEEN : walkEndpoint wordNEEN = (2, 2) := by decide
theorem walkEndpoint_wordNEEN_ne_zero : walkEndpoint wordNEEN ≠ (0, 0) := by decide
theorem supportPattern_wordNEEN :
    supportPattern wordNEEN = {(0, 1), (1, 2), (3, 2), (4, 3)} := by decide
theorem supportPattern_wordEENN :
    supportPattern wordEENN = {(1, 0), (3, 0), (4, 1), (4, 3)} := by decide
/-- No affine lattice bijection `v ↦ A v + t` (`A : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)`, `t : ℤ × ℤ`) maps
`supportPattern wordNEEN` onto `supportPattern wordEENN`. -/
theorem not_exists_affineEquiv_supportPattern_wordNEEN_wordEENN :
    ¬ ∃ (A : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) (t : ℤ × ℤ),
      (supportPattern wordNEEN).image (fun v ↦ A v + t) = supportPattern wordEENN := by
  rintro ⟨A, t, himg⟩
  let f : ℤ × ℤ → ℤ × ℤ := fun v ↦ A v + t
  have hinj : Function.Injective f := fun u v h ↦ A.injective (add_right_cancel h)
  let P₂ : Finset (ℤ × ℤ) := {(1, 0), (3, 0), (4, 1), (4, 3)}
  have hmem : ∀ v ∈ ({(0, 1), (1, 2), (3, 2), (4, 3)} : Finset (ℤ × ℤ)), f v ∈ P₂ := fun v hv ↦ by
    change f v ∈ {(1, 0), (3, 0), (4, 1), (4, 3)}
    rw [← supportPattern_wordEENN, ← himg]
    exact Finset.mem_image_of_mem f (by rwa [supportPattern_wordNEEN])
  have h12 : ((0, 1) : ℤ × ℤ) + (4, 3) = (1, 2) + (3, 2) := by decide
  have hsum : f (0, 1) + f (4, 3) = f (1, 2) + f (3, 2) := by
    dsimp [f]; rw [show A (0, 1) + t + (A (4, 3) + t) = A ((0, 1) + (4, 3)) + (t + t) by
      rw [map_add]; abel, h12, map_add]; abel
  have hno : ¬ ∃ x₁ ∈ P₂, ∃ x₂ ∈ P₂, ∃ y₁ ∈ P₂, ∃ y₂ ∈ P₂,
      x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₁ + x₂ = y₁ + y₂ := by decide
  exact hno ⟨f (0, 1), hmem (0, 1) (by decide), f (4, 3), hmem (4, 3) (by decide),
    f (1, 2), hmem (1, 2) (by decide), f (3, 2), hmem (3, 2) (by decide),
    fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide), hsum⟩
theorem commuting_wordNEEN_rowAlternating_8_6 :
    IsCommutingTorusLayout 8 6 (by decide) (by decide) wordNEEN (rowAlternatingLayout 8 6) :=
  wordNEEN_eq_wordNE2N ▸ example_NE2N_rowAlternating_commutes_8_6
/-- Under `rowAlternatingLayout 8 6`, the cyclic shift `wordEENN` of the open walk `wordNEEN`
fails the CSS commutation condition on `ZMod 8 × ZMod 6`. -/
theorem not_commuting_wordEENN_rowAlternating_8_6 :
    ¬ IsCommutingTorusLayout 8 6 (by decide) (by decide) wordEENN (rowAlternatingLayout 8 6) := by
  rw [isCommutingTorusLayout_iff_dotProduct]; intro hcomm
  have h := hcomm ⟨⟨(1, 0), by decide⟩, by decide⟩ ⟨⟨(4, 1), by decide⟩, by decide⟩
  rw [routeCheckRow_dotProduct] at h; revert h; decide

/-! ### Section IV.D: Word equivalence and lexicographic canonicalization -/

/-- Rank `0, 1, 2, 3` of cardinal directions `N, E, S, W` for lexicographic ordering. -/
@[expose] def Dir.lexRank : Dir → Fin 4 | .N => 0 | .E => 1 | .S => 2 | .W => 3
theorem Dir.lexRank_injective : Function.Injective Dir.lexRank := by
  intro a b h; cases a <;> cases b <;> simp_all [Dir.lexRank]
/-- Linear order `N < E < S < W` on `Dir` induced by `Dir.lexRank`. -/
instance instLinearOrderDir : LinearOrder Dir := LinearOrder.lift' Dir.lexRank Dir.lexRank_injective
private def applySymmetry (g : D4Sym) (b : Bool) (k : ℕ) (W : DirectionWord) : DirectionWord :=
  cyclicShiftWord k (if b then revInvWord (d4ActWord g W) else d4ActWord g W)
/-- Finite symmetry orbit of `W` generated by `D4Sym`, optional `revInvWord`, and
`cyclicShiftWord k` (`k < max 1 W.length`). -/
def wordOrbit (W : DirectionWord) : Finset DirectionWord :=
  ((Finset.univ : Finset (D4Sym × Bool)) ×ˢ Finset.range (max 1 W.length)).image
    fun p ↦ applySymmetry p.1.1 p.1.2 p.2 W
private lemma mem_wordOrbit_iff {W W' : DirectionWord} :
    W' ∈ wordOrbit W ↔
      ∃ (g : D4Sym) (b : Bool), ∃ k < max 1 W.length, applySymmetry g b k W = W' := by
  simp [wordOrbit, Prod.exists]
/-- Closed-walk-safe symmetry orbit: applies cyclic shifts only when `walkEndpoint W = (0, 0)`. -/
def closedSafeWordOrbit (W : DirectionWord) : Finset DirectionWord :=
  if walkEndpoint W = (0, 0) then wordOrbit W
  else (Finset.univ : Finset (D4Sym × Bool)).image fun p ↦ applySymmetry p.1 p.2 0 W
theorem mem_wordOrbit_self (W : DirectionWord) : W ∈ wordOrbit W :=
  mem_wordOrbit_iff.mpr ⟨.id, false, 0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
    by simp [applySymmetry]⟩
theorem mem_closedSafeWordOrbit_self (W : DirectionWord) : W ∈ closedSafeWordOrbit W := by
  simp only [closedSafeWordOrbit]; split_ifs
  · exact mem_wordOrbit_self W
  · exact Finset.mem_image.mpr ⟨(.id, false), Finset.mem_univ _, by simp [applySymmetry]⟩
theorem closedSafeWordOrbit_subset_wordOrbit (W : DirectionWord) :
    closedSafeWordOrbit W ⊆ wordOrbit W := fun W' hW' ↦ by
  simp only [closedSafeWordOrbit] at hW'; split_ifs at hW'
  · exact hW'
  · obtain ⟨⟨g, b⟩, _, rfl⟩ := Finset.mem_image.mp hW'
    exact mem_wordOrbit_iff.mpr ⟨g, b, 0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _), rfl⟩
theorem exists_affine_supportPattern_of_mem_closedSafeWordOrbit {W W' : DirectionWord}
    (hW' : W' ∈ closedSafeWordOrbit W) :
    ∃ (A : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) (u : ℤ × ℤ),
      supportPattern W' = (supportPattern W).image (fun q ↦ A q + (2 : ℤ) • u) := by
  have helper (g : D4Sym) (b : Bool) (k : ℕ) (hk : k = 0 ∨ walkEndpoint W = (0, 0)) :
      ∃ (A : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) (u : ℤ × ℤ),
        supportPattern (applySymmetry g b k W) =
          (supportPattern W).image (fun q ↦ A q + (2 : ℤ) • u) := by
    let U := if b then revInvWord (d4ActWord g W) else d4ActWord g W
    obtain ⟨u₀, hU_eq⟩ : ∃ u₀ : ℤ × ℤ, supportPattern U =
        (supportPattern W).image (fun q ↦ d4LinearEquiv g q + (2 : ℤ) • u₀) := by
      cases b
      · exact ⟨0, by simp [U, supportPattern_d4ActWord]⟩
      · exact ⟨-walkEndpoint (d4ActWord g W), by
          simp [U, supportPattern_revInvWord, supportPattern_d4ActWord, Finset.image_image,
            Function.comp_def, sub_eq_add_neg]⟩
    rcases hk with rfl | hclosed
    · exact ⟨d4LinearEquiv g, u₀, by simpa [applySymmetry, U] using hU_eq⟩
    · have h0 : ((0, 0) : ℤ × ℤ) = 0 := rfl
      have hU_closed : walkEndpoint U = (0, 0) := by
        cases b <;> simp [U, walkEndpoint_d4ActWord, hclosed, h0]
      refine ⟨d4LinearEquiv g, u₀ - walkPos U (k % U.length), ?_⟩
      change supportPattern (cyclicShiftWord k U) = _
      rw [supportPattern_cyclicShiftWord_of_closed k hU_closed, hU_eq, Finset.image_image]
      exact Finset.image_congr fun q _ ↦ by dsimp only [Function.comp_apply]; rw [smul_sub]; abel
  simp only [closedSafeWordOrbit] at hW'; split_ifs at hW' with hclosed
  · obtain ⟨g, b, k, _, rfl⟩ := mem_wordOrbit_iff.mp hW'; exact helper g b k (Or.inr hclosed)
  · obtain ⟨⟨g, b⟩, _, rfl⟩ := Finset.mem_image.mp hW'; exact helper g b 0 (Or.inl rfl)
theorem card_wordOrbit_le (W : DirectionWord) : (wordOrbit W).card ≤ 16 * max 1 W.length :=
  Finset.card_image_le.trans_eq (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, card_d4Sym, Fintype.card_bool,
      Finset.card_range])
theorem card_wordOrbit_le_of_ne_nil {W : DirectionWord} (hW : W ≠ []) :
    (wordOrbit W).card ≤ 16 * W.length := by
  have hpos : 1 ≤ W.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hW)
  simpa [Nat.max_eq_right hpos] using card_wordOrbit_le W

/-- Equivalence relation on direction words generated by `D4Sym` actions, `revInvWord`, and
`cyclicShiftWord`. -/
inductive WordEquiv (W₁ : DirectionWord) : DirectionWord → Prop
  | refl : WordEquiv W₁ W₁
  | d4 (g : D4Sym) {W₂ : DirectionWord} : WordEquiv W₁ W₂ → WordEquiv W₁ (d4ActWord g W₂)
  | revInv {W₂ : DirectionWord} : WordEquiv W₁ W₂ → WordEquiv W₁ (revInvWord W₂)
  | cyclicShift (k : ℕ) {W₂ : DirectionWord} :
      WordEquiv W₁ W₂ → WordEquiv W₁ (cyclicShiftWord k W₂)

private lemma cyclicShiftWord_cyclicShiftWord (m k : ℕ) (U : DirectionWord) :
    cyclicShiftWord m (cyclicShiftWord k U) = cyclicShiftWord ((k + m) % max 1 U.length) U := by
  by_cases hU : U.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero hU; subst hnil; simp [cyclicShiftWord_def]
  · have hw : 0 < U.length := Nat.pos_of_ne_zero hU
    rw [Nat.max_eq_right hw]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    rw [getElem_cyclicShiftWord m _ hj₁, getElem_cyclicShiftWord _ U hj₂]
    simp only [length_cyclicShiftWord]
    rw [getElem_cyclicShiftWord k U (by simpa using Nat.mod_lt (m % U.length + j) hw)]
    congr 1
    rw [show (k % U.length + (m % U.length + j) % U.length) % U.length =
        (k % U.length + (m % U.length + j)) % U.length from Nat.ModEq.add_left _ (Nat.mod_mod _ _),
      Nat.mod_mod, show k % U.length + (m % U.length + j) = (k % U.length + m % U.length) + j by
        omega, Nat.add_mod (k % U.length + m % U.length), ← Nat.add_mod k m]
    exact Nat.ModEq.add_left _ (Nat.mod_mod _ _)

private lemma revInvWord_cyclicShiftWord (k : ℕ) (U : DirectionWord) :
    revInvWord (cyclicShiftWord k U) =
      cyclicShiftWord ((U.length - k % U.length) % max 1 U.length) (revInvWord U) := by
  by_cases hU : U.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero hU; subst hnil
    simp [cyclicShiftWord_def, revInvWord_def]
  · have hw : 0 < U.length := Nat.pos_of_ne_zero hU
    rw [Nat.max_eq_right hw]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    have hjw : j < U.length := by simpa [revInvWord_def] using hj₁
    rw [getElem_cyclicShiftWord _ _ hj₂]
    simp only [revInvWord_def, List.getElem_map, List.getElem_reverse, length_cyclicShiftWord,
      List.length_map, List.length_reverse]
    rw [getElem_cyclicShiftWord k U (by rw [length_cyclicShiftWord]; omega)]
    congr 2; rw [Nat.mod_mod]
    set n := U.length; set r := k % n; have hr : r < n := Nat.mod_lt k hw
    by_cases hr0 : r = 0
    · simp [hr0, Nat.mod_eq_of_lt hjw, Nat.mod_eq_of_lt (by omega : n - 1 - j < n)]
    · rw [Nat.mod_eq_of_lt (by omega : n - r < n)]
      by_cases hjr : j < r
      · rw [show r + (n - 1 - j) = (r - 1 - j) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : r - 1 - j < n), Nat.mod_eq_of_lt (by omega : n - r + j < n)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : r + (n - 1 - j) < n),
          show n - r + j = (j - r) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j - r < n)]
        omega

/-- Two direction words are equivalent under `WordEquiv` if and only if `W' ∈ wordOrbit W`. -/
theorem wordEquiv_iff_mem_wordOrbit {W W' : DirectionWord} :
    WordEquiv W W' ↔ W' ∈ wordOrbit W := by
  have hmax_pos (n : ℕ) : 0 < max 1 n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact mem_wordOrbit_self W
    | d4 g' _ ih =>
      obtain ⟨g, b, k, hk, rfl⟩ := mem_wordOrbit_iff.mp ih
      exact mem_wordOrbit_iff.mpr ⟨g'.mul g, b, k, hk, by
        cases b <;>
          simp [applySymmetry, d4ActWord_cyclicShiftWord, d4ActWord_revInvWord, d4ActWord_mul]⟩
    | revInv _ ih =>
      obtain ⟨g, b, k, _, rfl⟩ := mem_wordOrbit_iff.mp ih
      let U := if b then revInvWord (d4ActWord g W) else d4ActWord g W
      have hUlen : U.length = W.length := by cases b <;> simp [U]
      have hUrev : revInvWord U = if !b then revInvWord (d4ActWord g W) else d4ActWord g W := by
        cases b <;> simp [U]
      refine mem_wordOrbit_iff.mpr ⟨g, !b, (U.length - k % U.length) % max 1 U.length,
        by rw [hUlen]; exact Nat.mod_lt _ (hmax_pos _), ?_⟩
      change applySymmetry g (!b) _ W = revInvWord (cyclicShiftWord k U)
      rw [revInvWord_cyclicShiftWord, hUrev]; rfl
    | cyclicShift m _ ih =>
      obtain ⟨g, b, k, _, rfl⟩ := mem_wordOrbit_iff.mp ih
      let U := if b then revInvWord (d4ActWord g W) else d4ActWord g W
      have hUlen : U.length = W.length := by cases b <;> simp [U]
      refine mem_wordOrbit_iff.mpr ⟨g, b, (k + m) % max 1 U.length,
        by rw [hUlen]; exact Nat.mod_lt _ (hmax_pos _), ?_⟩
      change applySymmetry g b _ W = cyclicShiftWord m (cyclicShiftWord k U)
      rw [cyclicShiftWord_cyclicShiftWord]; rfl
  · obtain ⟨g, b, k, _, rfl⟩ := mem_wordOrbit_iff.mp h
    cases b
    · exact .cyclicShift k (.d4 g .refl)
    · exact .cyclicShift k (.revInv (.d4 g .refl))

theorem WordEquiv.trans {W₁ W₂ W₃ : DirectionWord}
    (h₁ : WordEquiv W₁ W₂) (h₂ : WordEquiv W₂ W₃) : WordEquiv W₁ W₃ := by
  induction h₂ with
  | refl => exact h₁ | d4 g _ ih => exact .d4 g ih
  | revInv _ ih => exact .revInv ih | cyclicShift k _ ih => exact .cyclicShift k ih
theorem WordEquiv.symm {W₁ W₂ : DirectionWord} (h : WordEquiv W₁ W₂) : WordEquiv W₂ W₁ := by
  induction h with
  | refl => exact .refl
  | @d4 g U _ ih =>
    have h1 : WordEquiv (d4ActWord g U) (d4ActWord g.inv (d4ActWord g U)) := .d4 g.inv .refl
    rw [← d4ActWord_mul, D4Sym.inv_mul_self, d4ActWord_id] at h1; exact h1.trans ih
  | @revInv U _ ih =>
    have h1 : WordEquiv (revInvWord U) (revInvWord (revInvWord U)) := .revInv .refl
    rw [revInvWord_revInvWord] at h1; exact h1.trans ih
  | @cyclicShift k U _ ih =>
    have h1 : WordEquiv (cyclicShiftWord k U)
        (cyclicShiftWord (U.length - k % U.length) (cyclicShiftWord k U)) :=
      .cyclicShift (U.length - k % U.length) .refl
    have hinv : cyclicShiftWord (U.length - k % U.length) (cyclicShiftWord k U) = U := by
      rw [cyclicShiftWord_cyclicShiftWord]
      by_cases hU : U.length = 0
      · have hnil := List.eq_nil_of_length_eq_zero hU; subst hnil; simp [cyclicShiftWord_def]
      · have hw : 0 < U.length := Nat.pos_of_ne_zero hU
        have hm : k % U.length < U.length := Nat.mod_lt k hw
        rw [Nat.max_eq_right hw, show (k + (U.length - k % U.length)) % U.length = 0 by
          rw [← Nat.mod_add_mod, show k % U.length + (U.length - k % U.length) = U.length by omega,
            Nat.mod_self], cyclicShiftWord_zero]
    rw [hinv] at h1; exact h1.trans ih
/-- `WordEquiv` is an equivalence relation on `DirectionWord`. -/
theorem equivalence_wordEquiv : Equivalence WordEquiv :=
  ⟨fun _ ↦ .refl, WordEquiv.symm, WordEquiv.trans⟩
/-- Word equivalence preserves the closed-walk condition `walkEndpoint W = (0, 0)`. -/
theorem walkEndpoint_eq_zero_of_wordEquiv {W W' : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) (h : WordEquiv W W') :
    walkEndpoint W' = (0, 0) := by
  have h0 : ((0, 0) : ℤ × ℤ) = 0 := rfl
  induction h with
  | refl => exact hclosed
  | d4 _ _ ih => rw [walkEndpoint_d4ActWord, ih, h0, map_zero]
  | revInv _ ih => rw [walkEndpoint_revInvWord, ih, h0, neg_zero]
  | cyclicShift _ _ ih => rw [walkEndpoint_cyclicShiftWord, ih]
/-- For any closed walk `W` (`walkEndpoint W = (0, 0)`) and any `W'` with `WordEquiv W W'`,
`supportPattern W'` is the image of `supportPattern W` under a `ℤ²` automorphism plus an even
lattice shift `(2 : ℤ) • u`. -/
theorem exists_affine_supportPattern_of_wordEquiv_closed {W W' : DirectionWord}
    (hclosed : walkEndpoint W = (0, 0)) (h : WordEquiv W W') :
    ∃ (A : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) (u : ℤ × ℤ),
      supportPattern W' = (supportPattern W).image (fun q ↦ A q + (2 : ℤ) • u) := by
  apply exists_affine_supportPattern_of_mem_closedSafeWordOrbit
  simpa [closedSafeWordOrbit, hclosed] using wordEquiv_iff_mem_wordOrbit.mp h
/-- For any closed walk `W` (`walkEndpoint W = (0, 0)`) and any `W'` with `WordEquiv W W'`,
every commuting layout `α` for `W` on an even square torus `ZMod L × ZMod L` transports along an
ancilla bijection `eAnc` to a commuting layout `α ∘ eAnc.symm` for `W'` yielding a
permutation-equivalent directional CSS code. -/
theorem exists_cssPermEquiv_of_wordEquiv_closed (L : ℕ) [NeZero L] (hL : Even L)
    {W W' : DirectionWord} (hclosed : walkEndpoint W = (0, 0)) (h : WordEquiv W W')
    (α : TorusLayout L L) (hcomm : IsCommutingTorusLayout L L hL hL W α) :
    ∃ (eAnc : AncillaSite L L ≃ AncillaSite L L)
      (hcomm' : IsCommutingTorusLayout L L hL hL W' (α ∘ eAnc.symm)),
      Nonempty (CSSCode.PermEquiv (directionalCSSCode L L hL hL W α hcomm)
        (directionalCSSCode L L hL hL W' (α ∘ eAnc.symm) hcomm')) := by
  induction h with
  | refl => exact ⟨Equiv.refl _, hcomm, ⟨CSSCode.PermEquiv.refl _⟩⟩
  | @d4 g U _ ih =>
    obtain ⟨eAnc, hcommU, ⟨eCSS⟩⟩ := ih
    exact ⟨eAnc.trans (d4TorusAncillaEquiv g L hL),
      (isCommutingTorusLayout_d4ActWord_iff g L hL U (α ∘ eAnc.symm)).mpr hcommU,
      ⟨eCSS.trans (d4TorusCSSPermEquiv g L hL U (α ∘ eAnc.symm) hcommU)⟩⟩
  | @revInv U _ ih =>
    obtain ⟨eAnc, hcommU, ⟨eCSS⟩⟩ := ih
    exact ⟨eAnc, (isCommutingTorusLayout_revInvWord_iff L L hL hL U (α ∘ eAnc.symm)).mpr hcommU,
      ⟨eCSS.trans (revInvWordCSSPermEquiv L L hL hL U (α ∘ eAnc.symm) hcommU).symm⟩⟩
  | @cyclicShift k U hWU ih =>
    obtain ⟨eAnc, hcommU, ⟨eCSS⟩⟩ := ih
    have hclosedU : walkEndpoint U = (0, 0) := walkEndpoint_eq_zero_of_wordEquiv hclosed hWU
    exact ⟨eAnc, (isCommutingTorusLayout_cyclicShiftWord_iff_of_closed L L hL hL k hclosedU
      (α ∘ eAnc.symm)).mpr hcommU,
      ⟨eCSS.trans (cyclicShiftWordCSSPermEquiv L L hL hL k hclosedU (α ∘ eAnc.symm) hcommU).symm⟩⟩

theorem wordOrbit_eq_of_wordEquiv {W W' : DirectionWord} (h : WordEquiv W W') :
    wordOrbit W = wordOrbit W' := by
  ext U; simp only [← wordEquiv_iff_mem_wordOrbit]
  exact ⟨fun hWU ↦ h.symm.trans hWU, fun hW'U ↦ h.trans hW'U⟩
/-- Lexicographically smallest representative in `wordOrbit W` under `N < E < S < W`. -/
def canonicalWord (W : DirectionWord) : DirectionWord :=
  (wordOrbit W).min' ⟨W, mem_wordOrbit_self W⟩
theorem canonicalWord_mem_wordOrbit (W : DirectionWord) : canonicalWord W ∈ wordOrbit W :=
  Finset.min'_mem (wordOrbit W) ⟨W, mem_wordOrbit_self W⟩
theorem wordEquiv_canonicalWord (W : DirectionWord) : WordEquiv W (canonicalWord W) :=
  wordEquiv_iff_mem_wordOrbit.mpr (canonicalWord_mem_wordOrbit W)
theorem canonicalWord_le_of_wordEquiv {W W' : DirectionWord} (h : WordEquiv W W') :
    canonicalWord W ≤ W' :=
  Finset.min'_le (wordOrbit W) W' (wordEquiv_iff_mem_wordOrbit.mp h)
/-- Two direction words are equivalent under `WordEquiv` if and only if they have the same
lexicographically minimal orbit representative `canonicalWord`. -/
theorem wordEquiv_iff_canonicalWord_eq {W W' : DirectionWord} :
    WordEquiv W W' ↔ canonicalWord W = canonicalWord W' :=
  ⟨fun h ↦ by simp only [canonicalWord, wordOrbit_eq_of_wordEquiv h],
    fun heq ↦ (wordEquiv_canonicalWord W).trans (heq ▸ (wordEquiv_canonicalWord W').symm)⟩

end Papers.arxiv_2602_19057
