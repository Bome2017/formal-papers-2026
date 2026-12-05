module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps
public import Papers.arxiv_2603_05007.GeneralBounds
public import Papers.arxiv_2603_05007.TriangularGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Toroidal and Planar Triangular Grid Bounds ($k = 3$, Theorems 3–5, Table 2 & Lemma 5)

This module formalizes the toroidal triangular grid carrier `toroidalTriangularGridGame` on
`ZMod R × ZMod C` and establishes toroidal (exact) and finite planar (explicit $O(R + C)$ boundary
loss and asymptotic) instantiations of Section 3 of Duchêne, Gledel,
and Stojaković (`arXiv:2603.05007v1`) under standard Lean axioms:

- **Toroidal Carrier, Table 2 & Lemma 5**: `torusUpTriangle`, `torusDownTriangle`,
  `toroidalTriangularGridGame` ($3$-uniform, $6$-regular, $n = 2RC$ triangles, max codegree $2$),
  `toroidalTriangularGridGame_table2`, and `toroidalTriangularGrid_score_s2_bounds`.
- **Section 3.1, Theorem 3 (`s = 1`, `3n/4`)**: `trigS1Inv`, `torusTrigS1Inv`,
  `thm_scrp_trig_s1_torus`, `thm_scrp_trig_s1_planar`, `thm_scrp_trig_s1_planar_asymptotic`.
- **Section 3.2, Theorem 4 (`s = 2`, `3n/8`)**: `trigS2Inv`, `torusTrigS2Inv`,
  `thm_scrp_trig_s2_torus`, `thm_scrp_trig_s2_planar`, `thm_scrp_trig_s2_planar_asymptotic`.
- **Section 3.3, Theorem 5 (`s = 3`, `n/28` & dual `s = 1 ≤ 27n/28`)**: `trigS3Inv`,
  `torusTrigS3Inv`, `thm_Maker_s3_torus`, `thm_Maker_s1_upper_torus`, `thm_Maker_s3_planar`,
  `thm_Maker_s3_planar_asymptotic`, `thm_Maker_s1_upper_planar`,
  `thm_Maker_s1_upper_planar_asymptotic`.

## Source correspondence

- `main_journal.tex`, Section 3 (`\label{sec:triangle}`,
  lines 335–454), Theorems 3–5, Table 2, and Lemma 5.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### Part 1: Toroidal Triangular Grid Carrier, Table 2 & Lemma 5 -/

private lemma trigZModAddIntNe {N : ℕ} {x : ZMod N} {a b : ℤ} (hab : a ≠ b)
    (hLt : (a - b).natAbs < N) : x + (a : ZMod N) ≠ x + (b : ZMod N) := fun h ↦ by
  have hD : ((a - b : ℤ) : ZMod N) = 0 := by
    have h0 : x + (a : ZMod N) - (x + (b : ZMod N)) = ((a - b : ℤ) : ZMod N) := by
      push_cast; ring
    rw [h, sub_self] at h0; exact h0.symm
  have hLe := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hD))
  omega

private lemma trigZMod_add_sub_distinct {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) :
    x ≠ x + 1 ∧ x ≠ x - 1 ∧ x + 1 ≠ x - 1 :=
  ⟨by simpa using trigZModAddIntNe (N := N) (x := x) (a := 0) (b := 1) (by omega) (by omega),
   by simpa [sub_eq_add_neg] using
     trigZModAddIntNe (N := N) (x := x) (a := 0) (b := -1) (by omega) (by omega),
   by simpa [sub_eq_add_neg] using
     trigZModAddIntNe (N := N) (x := x) (a := 1) (b := -1) (by omega) (by omega)⟩

private lemma zmod_trig_pair_eq_pair_iff {N : ℕ} (hN : 3 ≤ N) (a b : ZMod N) :
    ({a, a + 1} : Finset (ZMod N)) = {b, b + 1} ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 : a ∈ ({b, b + 1} : Finset (ZMod N)) := h ▸ Finset.mem_insert_self a _
  have h2 : a + 1 ∈ ({b, b + 1} : Finset (ZMod N)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl; · rfl
  exfalso; rcases h2 with h2 | h2
  · exact trigZModAddIntNe (N := N) (x := b) (a := 2) (b := 0) (by omega) (by omega)
      (by push_cast; rw [show b + (2 : ZMod N) = (b + 1) + 1 by ring, h2]; ring)
  · exact trigZModAddIntNe (N := N) (x := b) (a := 2) (b := 1) (by omega) (by omega)
      (by push_cast; rw [show b + (2 : ZMod N) = (b + 1) + 1 by ring, h2])

private lemma nat_lt_zmod_eq {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have : NeZero N := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private def pairingOfInv {V : Type*} [DecidableEq V] (B S : Finset V) (f : V → V)
    (hSB : S ⊆ B) (hClosed : ∀ v ∈ S, f v ∈ S) (hInv : ∀ v ∈ S, f (f v) = v)
    (hNe : ∀ v ∈ S, f v ≠ v) : Pairing B where
  pairs := S.image (fun v ↦ ({v, f v} : Finset V))
  subset_board _ hp x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hSB hv
    · exact Finset.mem_singleton.mp hx' ▸ hSB (hClosed v hv)
  card_eq_two _ hp := by
    obtain ⟨_, hv, rfl⟩ := Finset.mem_image.mp hp; exact Finset.card_pair (hNe _ hv).symm
  pairwiseDisjoint _ hp _ hq hpq := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hEq : ∀ w ∈ S, ∀ z ∈ ({w, f w} : Finset V), ({w, f w} : Finset V) = {z, f z} :=
      fun w hw z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ rfl)
        (fun h ↦ by rw [Finset.mem_singleton.mp h, hInv w hw, Finset.pair_comm])
    exact Finset.disjoint_left.mpr fun z hzu hzv ↦
      hpq ((hEq u hu z hzu).trans (hEq v hv z hzv).symm)

/-- Upward-pointing unit triangle at toroidal coordinates `(x, y) : ZMod R × ZMod C`. -/
@[expose] def torusUpTriangle (R C : ℕ) (x : ZMod R) (y : ZMod C) :
    Finset (ZMod R × ZMod C) :=
  {(x, y), (x + 1, y), (x, y + 1)}

/-- Definitional unfolding of `torusUpTriangle`. -/
lemma torusUpTriangle_def (R C : ℕ) (x : ZMod R) (y : ZMod C) :
    torusUpTriangle R C x y = {(x, y), (x + 1, y), (x, y + 1)} := rfl

@[simp, grind =]
lemma mem_torusUpTriangle {R C : ℕ} {x : ZMod R} {y : ZMod C} {p : ZMod R × ZMod C} :
    p ∈ torusUpTriangle R C x y ↔ p = (x, y) ∨ p = (x + 1, y) ∨ p = (x, y + 1) := by
  simp [torusUpTriangle]

/-- Downward-pointing unit triangle at toroidal coordinates `(x, y) : ZMod R × ZMod C`. -/
@[expose] def torusDownTriangle (R C : ℕ) (x : ZMod R) (y : ZMod C) :
    Finset (ZMod R × ZMod C) :=
  {(x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- Definitional unfolding of `torusDownTriangle`. -/
lemma torusDownTriangle_def (R C : ℕ) (x : ZMod R) (y : ZMod C) :
    torusDownTriangle R C x y = {(x + 1, y), (x, y + 1), (x + 1, y + 1)} := rfl

@[simp, grind =]
lemma mem_torusDownTriangle {R C : ℕ} {x : ZMod R} {y : ZMod C} {p : ZMod R × ZMod C} :
    p ∈ torusDownTriangle R C x y ↔
      p = (x + 1, y) ∨ p = (x, y + 1) ∨ p = (x + 1, y + 1) := by
  simp [torusDownTriangle]

private lemma zmod_ne_add_one {N : ℕ} (hN : 2 ≤ N) (x : ZMod N) : x ≠ x + 1 := by
  simpa using trigZModAddIntNe (N := N) (x := x) (a := 0) (b := 1) (by omega) (by omega)

/-- Every toroidal upward triangle has cardinality $3$ when $R, C \ge 2$. -/
lemma card_torusUpTriangle {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C)
    (x : ZMod R) (y : ZMod C) : (torusUpTriangle R C x y).card = 3 := by
  have hx := zmod_ne_add_one hR x; have hy := zmod_ne_add_one hC y
  rw [torusUpTriangle_def, Finset.card_insert_of_notMem, Finset.card_pair] <;>
    simp [Prod.mk.injEq, hx, hx.symm, hy]

/-- Every toroidal downward triangle has cardinality $3$ when $R, C \ge 2$. -/
lemma card_torusDownTriangle {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C)
    (x : ZMod R) (y : ZMod C) : (torusDownTriangle R C x y).card = 3 := by
  have hx := zmod_ne_add_one hR x; have hy := zmod_ne_add_one hC y
  rw [torusDownTriangle_def, Finset.card_insert_of_notMem, Finset.card_pair] <;>
    simp [Prod.mk.injEq, hx, hx.symm, hy]

private lemma torusTriangle_axes {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {S₁ S₂ : Finset (ZMod R × ZMod C)} {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C}
    (h1 : S₁.image Prod.fst = {x₁, x₁ + 1} ∧ S₁.image Prod.snd = {y₁, y₁ + 1})
    (h2 : S₂.image Prod.fst = {x₂, x₂ + 1} ∧ S₂.image Prod.snd = {y₂, y₂ + 1}) (hEq : S₁ = S₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨(zmod_trig_pair_eq_pair_iff hR _ _).mp (h1.1 ▸ h2.1 ▸ congrArg (Finset.image Prod.fst) hEq),
   (zmod_trig_pair_eq_pair_iff hC _ _).mp (h1.2 ▸ h2.2 ▸ congrArg (Finset.image Prod.snd) hEq)⟩

private lemma torusUpTriangle_axes {R C : ℕ} (x : ZMod R) (y : ZMod C) :
    (torusUpTriangle R C x y).image Prod.fst = {x, x + 1} ∧
    (torusUpTriangle R C x y).image Prod.snd = {y, y + 1} :=
  ⟨by ext; simp [torusUpTriangle_def]; tauto, by ext; simp [torusUpTriangle_def]⟩

private lemma torusDownTriangle_axes {R C : ℕ} (x : ZMod R) (y : ZMod C) :
    (torusDownTriangle R C x y).image Prod.fst = {x, x + 1} ∧
    (torusDownTriangle R C x y).image Prod.snd = {y, y + 1} :=
  ⟨by ext; simp [torusDownTriangle_def], by ext; simp [torusDownTriangle_def]⟩

/-- Injectivity of `torusUpTriangle R C` for $R, C \ge 3$. -/
lemma torusUpTriangle_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C} :
    torusUpTriangle R C x₁ y₁ = torusUpTriangle R C x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ torusTriangle_axes hR hC (torusUpTriangle_axes x₁ y₁) (torusUpTriangle_axes x₂ y₂) h,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- Injectivity of `torusDownTriangle R C` for $R, C \ge 3$. -/
lemma torusDownTriangle_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C} :
    torusDownTriangle R C x₁ y₁ = torusDownTriangle R C x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ torusTriangle_axes hR hC (torusDownTriangle_axes x₁ y₁)
    (torusDownTriangle_axes x₂ y₂) h, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- No toroidal upward triangle equals any toroidal downward triangle when $R, C \ge 3$. -/
lemma torusUpTriangle_ne_torusDownTriangle {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    (x₁ x₂ : ZMod R) (y₁ y₂ : ZMod C) :
    torusUpTriangle R C x₁ y₁ ≠ torusDownTriangle R C x₂ y₂ := fun h ↦ by
  obtain ⟨rfl, rfl⟩ := torusTriangle_axes hR hC
    (torusUpTriangle_axes x₁ y₁) (torusDownTriangle_axes x₂ y₂) h
  have hMem : (x₁, y₁) ∈ torusDownTriangle R C x₁ y₁ := h ▸ mem_torusUpTriangle.mpr (Or.inl rfl)
  simp only [mem_torusDownTriangle, Prod.mk.injEq] at hMem
  have hx := (trigZMod_add_sub_distinct hR x₁).1; have hy := (trigZMod_add_sub_distinct hC y₁).1
  rcases hMem with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hx h'; exact hy h'; exact hx h']

/-- Board of the toroidal $R \times C$ triangular grid on `ZMod R × ZMod C`. -/
@[expose] def torusTrigBoard (R C : ℕ) : Finset (ZMod R × ZMod C) :=
  (Finset.range R ×ˢ Finset.range C).image (fun p : ℕ × ℕ ↦ ((p.1 : ZMod R), (p.2 : ZMod C)))

/-- Definitional unfolding of `torusTrigBoard`. -/
lemma torusTrigBoard_def (R C : ℕ) :
    torusTrigBoard R C = (Finset.range R ×ˢ Finset.range C).image
      (fun p : ℕ × ℕ ↦ ((p.1 : ZMod R), (p.2 : ZMod C))) := rfl

/-- Every vertex of `ZMod R × ZMod C` belongs to `torusTrigBoard R C` for `0 < R, 0 < C`. -/
lemma mem_torusTrigBoard {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (v : ZMod R × ZMod C) :
    v ∈ torusTrigBoard R C := by
  have : NeZero R := ⟨Nat.ne_of_gt hR⟩; have : NeZero C := ⟨Nat.ne_of_gt hC⟩
  exact Finset.mem_image.mpr ⟨(v.1.val, v.2.val), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩, by ext <;> simp⟩

/-- Cardinality of `torusTrigBoard R C` is $R \cdot C$. -/
@[simp] lemma card_torusTrigBoard (R C : ℕ) : (torusTrigBoard R C).card = R * C := by
  have hInj : Set.InjOn (fun p : ℕ × ℕ ↦ ((p.1 : ZMod R), (p.2 : ZMod C)))
      (Finset.range R ×ˢ Finset.range C : Finset (ℕ × ℕ)) := fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
    rw [Prod.mk.injEq] at hEq
    exact Prod.ext (nat_lt_zmod_eq h1.1 h2.1 hEq.1) (nat_lt_zmod_eq h1.2 h2.2 hEq.2)
  rw [torusTrigBoard_def, Finset.card_image_of_injOn hInj,
    Finset.card_product, Finset.card_range, Finset.card_range]

/-- Family of upward unit triangles in the toroidal $R \times C$ triangular grid. -/
@[expose] def torusTrigUpTriangles (R C : ℕ) : Finset (Finset (ZMod R × ZMod C)) :=
  (torusTrigBoard R C).image (fun p ↦ torusUpTriangle R C p.1 p.2)

/-- Family of downward unit triangles in the toroidal $R \times C$ triangular grid. -/
@[expose] def torusTrigDownTriangles (R C : ℕ) : Finset (Finset (ZMod R × ZMod C)) :=
  (torusTrigBoard R C).image (fun p ↦ torusDownTriangle R C p.1 p.2)

/-- The toroidal $R \times C$ triangular-grid positional game on `ZMod R × ZMod C` ($k = 3$,
$6$-regular, $2RC$ winning triangles, maximum codegree $2$ for $R, C \ge 3$). -/
@[expose] def toroidalTriangularGridGame (R C : ℕ) : PositionalGame (ZMod R × ZMod C) where
  board := torusTrigBoard R C
  winningSets := torusTrigUpTriangles R C ∪ torusTrigDownTriangles R C
  winningSets_subset_board := fun _ he v _ ↦ by
    rcases eq_or_ne R 0 with rfl | hR
    · simp [torusTrigUpTriangles, torusTrigDownTriangles, torusTrigBoard] at he
    · rcases eq_or_ne C 0 with rfl | hC
      · simp [torusTrigUpTriangles, torusTrigDownTriangles, torusTrigBoard] at he
      · exact mem_torusTrigBoard (Nat.pos_of_ne_zero hR) (Nat.pos_of_ne_zero hC) v

@[simp] lemma toroidalTriangularGridGame_board (R C : ℕ) :
    (toroidalTriangularGridGame R C).board = torusTrigBoard R C := rfl

@[simp] lemma toroidalTriangularGridGame_winningSets (R C : ℕ) :
    (toroidalTriangularGridGame R C).winningSets =
      torusTrigUpTriangles R C ∪ torusTrigDownTriangles R C := rfl

lemma torusUpTriangle_mem_winningSets {R C : ℕ} (hR : 0 < R) (hC : 0 < C)
    (x : ZMod R) (y : ZMod C) :
    torusUpTriangle R C x y ∈ (toroidalTriangularGridGame R C).winningSets :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), mem_torusTrigBoard hR hC (x, y), rfl⟩)

lemma torusDownTriangle_mem_winningSets {R C : ℕ} (hR : 0 < R) (hC : 0 < C)
    (x : ZMod R) (y : ZMod C) :
    torusDownTriangle R C x y ∈ (toroidalTriangularGridGame R C).winningSets :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), mem_torusTrigBoard hR hC (x, y), rfl⟩)

/-- `toroidalTriangularGridGame R C` is $3$-uniform for $R, C \ge 3$. -/
theorem toroidalTriangularGridGame_isUniform {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalTriangularGridGame R C).IsUniform 3 := fun _ he ↦ by
  rw [toroidalTriangularGridGame_winningSets, Finset.mem_union] at he
  rcases he with hUp | hDown <;>
    [obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hUp;
     obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hDown]
  · exact card_torusUpTriangle (by omega) (by omega) x y
  · exact card_torusDownTriangle (by omega) (by omega) x y

/-- `toroidalTriangularGridGame R C` has $n = 2 R C$ winning triangles for $R, C \ge 3$. -/
@[simp] theorem toroidalTriangularGridGame_numWinningSets {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalTriangularGridGame R C).numWinningSets = 2 * (R * C) := by
  rw [PositionalGame.numWinningSets_def, toroidalTriangularGridGame_winningSets,
    Finset.card_union_of_disjoint]
  · rw [torusTrigUpTriangles, torusTrigDownTriangles,
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simpa using (torusUpTriangle_inj hR hC).mp h),
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simpa using (torusDownTriangle_inj hR hC).mp h), card_torusTrigBoard]; omega
  · rw [Finset.disjoint_left]; intro _ hUp hDown
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp hUp
    obtain ⟨⟨_, _⟩, _, hEq⟩ := Finset.mem_image.mp hDown
    exact torusUpTriangle_ne_torusDownTriangle hR hC _ _ _ _ hEq.symm

private lemma incWinningSets_toroidalTrig_eq {R C : ℕ} (hR : 0 < R) (hC : 0 < C)
    (u : ZMod R) (v : ZMod C) :
    (toroidalTriangularGridGame R C).incWinningSets (u, v) =
      {torusUpTriangle R C u v, torusUpTriangle R C (u - 1) v,
       torusUpTriangle R C u (v - 1), torusDownTriangle R C (u - 1) v,
       torusDownTriangle R C u (v - 1), torusDownTriangle R C (u - 1) (v - 1)} := by
  ext e; rw [PositionalGame.mem_incWinningSets]; constructor
  · rintro ⟨he, huv⟩; rw [toroidalTriangularGridGame_winningSets, Finset.mem_union] at he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases he with hUp | hDown
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp hUp
      simp only [mem_torusUpTriangle, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩
      · exact Or.inl rfl
      · rw [eq_sub_of_add_eq h1.symm]; exact Or.inr (Or.inl rfl)
      · rw [eq_sub_of_add_eq h2.symm]; exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp hDown
      simp only [mem_torusDownTriangle, Prod.mk.injEq] at huv
      rcases huv with ⟨h1, rfl⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩
      · rw [eq_sub_of_add_eq h1.symm]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [eq_sub_of_add_eq h2.symm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · intro he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨torusUpTriangle_mem_winningSets hR hC _ _, by simp⟩
    · exact ⟨torusUpTriangle_mem_winningSets hR hC _ _, by simp⟩
    · exact ⟨torusUpTriangle_mem_winningSets hR hC _ _, by simp⟩
    · exact ⟨torusDownTriangle_mem_winningSets hR hC _ _, by simp⟩
    · exact ⟨torusDownTriangle_mem_winningSets hR hC _ _, by simp⟩
    · exact ⟨torusDownTriangle_mem_winningSets hR hC _ _, by simp⟩

/-- `toroidalTriangularGridGame R C` is $6$-regular (`IsRegular 6`) for $R, C \ge 3$. -/
theorem toroidalTriangularGridGame_isRegular {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalTriangularGridGame R C).IsRegular 6 := fun ⟨u, v⟩ _ ↦ by
  rw [PositionalGame.degree_def, incWinningSets_toroidalTrig_eq (by omega) (by omega) u v]
  have hux := (trigZMod_add_sub_distinct hR u).2.1
  have hvy := (trigZMod_add_sub_distinct hC v).2.1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [torusUpTriangle_inj hR hC, torusDownTriangle_inj hR hC,
      torusUpTriangle_ne_torusDownTriangle hR hC, hux, hux.symm, hvy]

private lemma card_filter_triple_le_one {α : Type*} [DecidableEq α]
    (a b c : α) (P : α → Prop) [DecidablePred P]
    (hab : P a → P b → False) (hac : P a → P c → False) (hbc : P b → P c → False) :
    (({a, b, c} : Finset α).filter P).card ≤ 1 := by
  rw [Finset.card_le_one]; intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx.1 with rfl | rfl | rfl <;> rcases hy.1 with rfl | rfl | rfl <;>
    first | rfl | exact absurd hy.2 (hab hx.2) | exact absurd hy.2 (hac hx.2) |
      exact absurd hx.2 (hab hy.2) | exact absurd hy.2 (hbc hx.2) |
      exact absurd hx.2 (hac hy.2) | exact absurd hx.2 (hbc hy.2)

/-- `toroidalTriangularGridGame R C` has maximum codegree at most $2$ (`HasMaxCodegree 2`) for
$R, C \ge 3$. -/
theorem toroidalTriangularGridGame_hasMaxCodegree {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalTriangularGridGame R C).HasMaxCodegree 2 := by
  intro ⟨u, v⟩ _ ⟨u', v'⟩ _ hNe
  rw [PositionalGame.codegree_def, PositionalGame.pairWinningSets_def]
  let SUp : Finset (Finset (ZMod R × ZMod C)) :=
    {torusUpTriangle R C u v, torusUpTriangle R C (u - 1) v, torusUpTriangle R C u (v - 1)}
  let SDn : Finset (Finset (ZMod R × ZMod C)) :=
    {torusDownTriangle R C (u - 1) v, torusDownTriangle R C u (v - 1),
     torusDownTriangle R C (u - 1) (v - 1)}
  have hInc : (toroidalTriangularGridGame R C).winningSets.filter
      (fun e ↦ (u, v) ∈ e ∧ (u', v') ∈ e) = (SUp ∪ SDn).filter (fun e ↦ (u', v') ∈ e) := by
    ext e; simp only [Finset.mem_filter, SUp, SDn, Finset.mem_union]
    have hI := Finset.ext_iff.mp (incWinningSets_toroidalTrig_eq (by omega) (by omega) u v) e
    rw [PositionalGame.mem_incWinningSets] at hI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI ⊢; tauto
  rw [hInc, Finset.filter_union]
  obtain ⟨hx01, hx0m, hx1m⟩ := trigZMod_add_sub_distinct hR u
  obtain ⟨hy01, hy0m, hy1m⟩ := trigZMod_add_sub_distinct hC v
  have hUp1 : (SUp.filter (fun e ↦ (u', v') ∈ e)).card ≤ 1 := by
    refine card_filter_triple_le_one _ _ _ (fun e ↦ (u', v') ∈ e) ?_ ?_ ?_ <;>
      (intro h1 h2; simp only [mem_torusUpTriangle, Prod.mk.injEq, sub_add_cancel] at h1 h2
       rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
         first | exact hNe rfl | exact hx01 hA | exact hx01 hA.symm | exact hx0m hA |
           exact hx0m hA.symm | exact hx1m hA | exact hx1m hA.symm |
           exact hy01 hB.symm | exact hy0m hB | exact hy1m hB)
  have hDn1 : (SDn.filter (fun e ↦ (u', v') ∈ e)).card ≤ 1 := by
    refine card_filter_triple_le_one _ _ _ (fun e ↦ (u', v') ∈ e) ?_ ?_ ?_ <;>
      (intro h1 h2; simp only [mem_torusDownTriangle, Prod.mk.injEq, sub_add_cancel] at h1 h2
       rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
         first | exact hNe rfl | exact hx01 hA | exact hx01 hA.symm | exact hx0m hA |
           exact hx0m hA.symm | exact hx1m hA | exact hx1m hA.symm |
           exact hy01 hB.symm | exact hy1m hB)
  exact (Finset.card_union_le _ _).trans (by omega)

/-- **Table 2 Instantiation on Toroidal Triangular Grid**:
for $R, C \ge 3$, `toroidalTriangularGridGame R C` satisfies the exact $(k, \ell, q) = (3, 6, 2)$
LP upper bounds $15/16$, $1/2$, $1/8$ for $s \in \{1, 2, 3\}$. -/
theorem toroidalTriangularGridGame_table2 {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    ((toroidalTriangularGridGame R C).pairingScore 1 : ℝ) ≤
      (15 / 16 : ℝ) * ((toroidalTriangularGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalTriangularGridGame R C).pairingScore 2 : ℝ) ≤
      (1 / 2 : ℝ) * ((toroidalTriangularGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalTriangularGridGame R C).pairingScore 3 : ℝ) ≤
      (1 / 8 : ℝ) * ((toroidalTriangularGridGame R C).numWinningSets : ℝ) :=
  let G := toroidalTriangularGridGame R C
  have hU := toroidalTriangularGridGame_isUniform hR hC
  have hReg := toroidalTriangularGridGame_isRegular hR hC
  have hCod := toroidalTriangularGridGame_hasMaxCodegree hR hC
  ⟨G.table2_triangular_s1 hU hReg hCod, G.table2_triangular_s2 hU hReg hCod,
   G.table2_triangular_s3 hU hReg hCod⟩

/-- Two-sided strategy-stealing bounds for Maker's optimal score at threshold $s = 2$ on
`toroidalTriangularGridGame R C` ($R, C \ge 3$), instantiating Lemma 5:
$|\mathcal{F}| \le 2 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 2) \le |\mathcal{F}| + 6$. -/
theorem toroidalTriangularGrid_score_s2_bounds {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalTriangularGridGame R C).numWinningSets ≤
      2 * (toroidalTriangularGridGame R C).score 2 ∧
    2 * (toroidalTriangularGridGame R C).score 2 ≤
      (toroidalTriangularGridGame R C).numWinningSets + 6 := by
  have hReg := toroidalTriangularGridGame_isRegular hR hC
  have hB := (toroidalTriangularGridGame R C).lem_kodd_bounds
    (toroidalTriangularGridGame_isUniform hR hC) ⟨1, rfl⟩
  have hDeg : (toroidalTriangularGridGame R C).maxDegree ≤ 6 := by
    rw [PositionalGame.maxDegree_def]; exact Finset.sup_le fun v hv ↦ (hReg v hv).le
  exact ⟨hB.1, hB.2.trans (Nat.add_le_add_left hDeg _)⟩

/-! ### Common Lattice Projection, Involution Pairing & Asymptotic Helpers -/

private def trigProj (R C : ℕ) (p : ℤ × ℤ) : ZMod R × ZMod C := ((p.1 : ZMod R), (p.2 : ZMod C))

private lemma trigProj_surj {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (q : ZMod R × ZMod C) :
    ∃ p : ℤ × ℤ, trigProj R C p = q := by
  have : NeZero R := ⟨Nat.ne_of_gt hR⟩; have : NeZero C := ⟨Nat.ne_of_gt hC⟩
  exact ⟨(q.1.val, q.2.val), by ext <;> simp [trigProj]⟩

private lemma trigProj_upTriangle (R C : ℕ) (x y : ℤ) :
    (upTriangle x y).image (trigProj R C) = torusUpTriangle R C x y := by
  rw [upTriangle_def, torusUpTriangle_def, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton]; simp [trigProj]

private lemma trigProj_downTriangle (R C : ℕ) (x y : ℤ) :
    (downTriangle x y).image (trigProj R C) = torusDownTriangle R C x y := by
  rw [downTriangle_def, torusDownTriangle_def, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton]; simp [trigProj]

private lemma planar_mem_board {R C : ℕ} {x y : ℤ} (hx0 : 0 ≤ x) (hxR : x ≤ R)
    (hy0 : 0 ≤ y) (hyC : y ≤ C) : (x, y) ∈ (triangularGridGame R C).board := by
  change (x, y) ∈ triangularGridBoard R C; rw [triangularGridBoard_def, Finset.mem_image]
  exact ⟨(x.toNat, y.toNat), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩, by ext <;> simp <;> omega⟩

private def torusInvPairing (R C : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (f : ZMod R × ZMod C → ZMod R × ZMod C) (hf : ∀ q, f (f q) = q ∧ f q ≠ q) :
    Pairing (toroidalTriangularGridGame R C).board :=
  pairingOfInv _ (torusTrigBoard R C) f (Finset.Subset.refl _)
    (fun _ _ ↦ mem_torusTrigBoard hR hC _) (fun v _ ↦ (hf v).1) (fun v _ ↦ (hf v).2)

private lemma mem_torusInvPairing_pairs {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    {f : ZMod R × ZMod C → ZMod R × ZMod C} (hf : ∀ q, f (f q) = q ∧ f q ≠ q)
    {q q' : ZMod R × ZMod C} (hEq : f q = q') :
    ({q, q'} : Finset (ZMod R × ZMod C)) ∈ (torusInvPairing R C hR hC f hf).pairs :=
  hEq ▸ Finset.mem_image.mpr ⟨q, mem_torusTrigBoard hR hC q, rfl⟩

private def planarInvPairing (R C : ℕ) (f : ℤ × ℤ → ℤ × ℤ) (hf : ∀ p, f (f p) = p ∧ f p ≠ p) :
    Pairing (triangularGridGame R C).board :=
  pairingOfInv _ ((triangularGridGame R C).board.filter
    (fun v ↦ f v ∈ (triangularGridGame R C).board)) f (Finset.filter_subset _ _)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2,
      (hf v).1.symm ▸ (Finset.mem_filter.mp hv).1⟩)
    (fun v _ ↦ (hf v).1) (fun v _ ↦ (hf v).2)

private lemma mem_planarInvPairing_pairs {R C : ℕ} {f : ℤ × ℤ → ℤ × ℤ}
    (hf : ∀ p, f (f p) = p ∧ f p ≠ p) (x y vx vy : ℤ) (hEq : f (x, y) = (vx, vy))
    (hx0 : 0 ≤ x) (hxR : x ≤ R) (hy0 : 0 ≤ y) (hyC : y ≤ C)
    (hvx0 : 0 ≤ vx) (hvxR : vx ≤ R) (hvy0 : 0 ≤ vy) (hvyC : vy ≤ C) :
    ({(x, y), (vx, vy)} : Finset (ℤ × ℤ)) ∈ (planarInvPairing R C f hf).pairs :=
  hEq ▸ Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
    ⟨planar_mem_board hx0 hxR hy0 hyC, hEq ▸ planar_mem_board hvx0 hvxR hvy0 hvyC⟩, rfl⟩

private lemma upTriangle_mem_planar {R C x y : ℕ} (hx : x < R) (hy : y < C) :
    upTriangle x y ∈ (triangularGridGame R C).winningSets :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩, rfl⟩)

private lemma downTriangle_mem_planar {R C x y : ℕ} (hx : x < R) (hy : y < C) :
    downTriangle x y ∈ (triangularGridGame R C).winningSets :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩, rfl⟩)

private lemma planar_asymptotic_rc_le {b K : ℕ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C → (K : ℝ) * ((R : ℝ) + (C : ℝ)) ≤
      (b : ℝ) * ε * ((triangularGridGame R C).numWinningSets : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K : ℝ) / ((b : ℝ) * ε))
  refine ⟨N₀, fun R C hR hC ↦ ?_⟩
  have hK : ∀ n : ℕ, N₀ ≤ n → (K : ℝ) ≤ (b : ℝ) * ε * (n : ℝ) := fun n hn ↦ by
    have := (div_lt_iff₀ (mul_pos hbR hε)).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)); linarith
  have h1 := mul_le_mul_of_nonneg_right (hK C hC) (by positivity : (0 : ℝ) ≤ R)
  have h2 := mul_le_mul_of_nonneg_right (hK R hR) (by positivity : (0 : ℝ) ≤ C)
  rw [triangularGridGame_numWinningSets]; push_cast; linarith

private lemma planar_asymptotic_lower {a b K : ℕ} (hb : 0 < b) (f : ℕ → ℕ → ℕ)
    (hB : ∀ R C : ℕ, a * (triangularGridGame R C).numWinningSets ≤ b * f R C + K * (R + C)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      ((a : ℝ) / (b : ℝ) - ε) * ((triangularGridGame R C).numWinningSets : ℝ) ≤ (f R C : ℝ) :=
  fun ε hε ↦ by
    obtain ⟨N₀, hRC⟩ := planar_asymptotic_rc_le (b := b) (K := K) hb hε
    refine ⟨N₀, fun R C hR hC ↦ le_of_mul_le_mul_right ?_ (by exact_mod_cast hb : (0 : ℝ) < b)⟩
    have hCast : (a : ℝ) * ((triangularGridGame R C).numWinningSets : ℝ) ≤
        (b : ℝ) * (f R C : ℝ) + (K : ℝ) * ((R : ℝ) + (C : ℝ)) := by exact_mod_cast hB R C
    have hStep : ((a : ℝ) - (b : ℝ) * ε) * ((triangularGridGame R C).numWinningSets : ℝ) ≤
        (b : ℝ) * (f R C : ℝ) := by linarith [hRC R C hR hC]
    have hDiv : ((a : ℝ) / (b : ℝ) - ε) * (b : ℝ) = (a : ℝ) - (b : ℝ) * ε := by
      rw [sub_mul, div_mul_cancel₀ _ (by positivity), mul_comm ε]
    nlinarith

private lemma planar_asymptotic_upper {a b K : ℕ} (hb : 0 < b) (f : ℕ → ℕ → ℕ)
    (hB : ∀ R C : ℕ, b * f R C ≤ a * (triangularGridGame R C).numWinningSets + K * (R + C)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (f R C : ℝ) ≤ ((a : ℝ) / (b : ℝ) + ε) * ((triangularGridGame R C).numWinningSets : ℝ) :=
  fun ε hε ↦ by
    obtain ⟨N₀, hRC⟩ := planar_asymptotic_rc_le (b := b) (K := K) hb hε
    refine ⟨N₀, fun R C hR hC ↦ le_of_mul_le_mul_left ?_ (by exact_mod_cast hb : (0 : ℝ) < b)⟩
    have hCast : (b : ℝ) * (f R C : ℝ) ≤
        (a : ℝ) * ((triangularGridGame R C).numWinningSets : ℝ) +
          (K : ℝ) * ((R : ℝ) + (C : ℝ)) := by exact_mod_cast hB R C
    have hStep : (b : ℝ) * (f R C : ℝ) ≤
        ((a : ℝ) + (b : ℝ) * ε) * ((triangularGridGame R C).numWinningSets : ℝ) := by
      linarith [hRC R C hR hC]
    have hDiv : (b : ℝ) * ((a : ℝ) / (b : ℝ) + ε) = (a : ℝ) + (b : ℝ) * ε := by
      rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    nlinarith

/-! ### Part 2: Section 3.1, Theorem 3 (`s = 1`, `3n/4`) on Toroidal & Planar Grids -/

/-- Global pairing involution on `ℤ × ℤ` for $s = 1$ (Section 3.1, Theorem 3). -/
@[expose] def trigS1Inv (p : ℤ × ℤ) : ℤ × ℤ :=
  if (p.1 + p.2) % 2 = 1 then (p.1 + 1, p.2) else (p.1 - 1, p.2)

/-- Definitional unfolding of `trigS1Inv`. -/
lemma trigS1Inv_def (p : ℤ × ℤ) :
    trigS1Inv p = if (p.1 + p.2) % 2 = 1 then (p.1 + 1, p.2) else (p.1 - 1, p.2) := rfl

private lemma trigS1Inv_invol (p : ℤ × ℤ) : trigS1Inv (trigS1Inv p) = p ∧ trigS1Inv p ≠ p := by
  rcases p with ⟨x, y⟩; dsimp only [trigS1Inv]
  split_ifs <;> first | omega | exact ⟨Prod.ext (by omega) rfl, fun h ↦ by
    rw [Prod.mk.injEq] at h; omega⟩

/-- Toroidal pairing involution on `ZMod (4 * A) × ZMod (4 * B)` for $s = 1$ (Theorem 3). -/
@[expose] def torusTrigS1Inv (A B : ℕ) (p : ZMod (4 * A) × ZMod (4 * B)) :
    ZMod (4 * A) × ZMod (4 * B) :=
  let s : ZMod 2 :=
    ZMod.castHom ⟨2 * A, by ring⟩ (ZMod 2) p.1 + ZMod.castHom ⟨2 * B, by ring⟩ (ZMod 2) p.2
  if s = 1 then (p.1 + 1, p.2) else (p.1 - 1, p.2)

private lemma torusTrigS1Inv_proj (A B : ℕ) (p : ℤ × ℤ) :
    torusTrigS1Inv A B (trigProj (4 * A) (4 * B) p) =
      trigProj (4 * A) (4 * B) (trigS1Inv p) := by
  rcases p with ⟨x, y⟩
  have hOne : (((x + y : ℤ) : ZMod 2) = 1) ↔ (x + y) % 2 = 1 := by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from by simp,
      ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
  dsimp only [torusTrigS1Inv, trigS1Inv, trigProj]
  rw [map_intCast, map_intCast, ← Int.cast_add]
  split_ifs with h1 h2 h2 <;> first | (push_cast; rfl) | exact absurd (hOne.mp h1) h2 |
    exact absurd (hOne.mpr h2) h1

private lemma torusTrigS1Inv_invol {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (q : ZMod (4 * A) × ZMod (4 * B)) :
    torusTrigS1Inv A B (torusTrigS1Inv A B q) = q ∧ torusTrigS1Inv A B q ≠ q := by
  obtain ⟨p, rfl⟩ := trigProj_surj (R := 4 * A) (C := 4 * B) (by omega) (by omega) q
  rw [torusTrigS1Inv_proj, torusTrigS1Inv_proj, (trigS1Inv_invol p).1]
  refine ⟨rfl, fun hEq ↦ ?_⟩
  rw [← torusTrigS1Inv_proj] at hEq; dsimp only [torusTrigS1Inv] at hEq
  have hD := trigZMod_add_sub_distinct (N := 4 * A) (by omega) (p.1 : ZMod (4 * A))
  split_ifs at hEq <;> simp only [trigProj, Prod.mk.injEq] at hEq <;>
    first | exact hD.1 hEq.1.symm | exact hD.2.1 hEq.1.symm

private lemma trigS1Block_slot {bx by_ : ℤ} {T : Finset (ℤ × ℤ)}
    (hT : T ∈ trigS1BlockWinningSets bx by_) :
    (∃ u v : ℤ, T = upTriangle u v ∧ ((u = bx ∧ v = by_) ∨ (u = bx + 1 ∧ v = by_) ∨
      (u = bx + 2 ∧ v = by_) ∨ (u = bx ∧ v = by_ + 1))) ∨
    (∃ u v : ℤ, T = downTriangle u v ∧ ((u = bx - 1 ∧ v = by_) ∨ (u = bx ∧ v = by_) ∨
      (u = bx + 1 ∧ v = by_) ∨ (u = bx + 1 ∧ v = by_ - 1))) := by
  simp only [trigS1BlockWinningSets_def, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl ⟨_, _, rfl, Or.inl ⟨rfl, rfl⟩⟩ |
      exact Or.inl ⟨_, _, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ |
      exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ |
      exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ |
      exact Or.inr ⟨_, _, rfl, Or.inl ⟨rfl, rfl⟩⟩ |
      exact Or.inr ⟨_, _, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ |
      exact Or.inr ⟨_, _, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ |
      exact Or.inr ⟨_, _, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private lemma trigS1_torus_eq_imp {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < A) (hb₁ : b₁ < 4 * B) (ha₂ : a₂ < A) (hb₂ : b₂ < 4 * B)
    {T₁ T₂ : Finset (ℤ × ℤ)}
    (hT₁ : T₁ ∈ trigS1BlockWinningSets (4 * a₁ + b₁) b₁)
    (hT₂ : T₂ ∈ trigS1BlockWinningSets (4 * a₂ + b₂) b₂)
    (hEq : T₁.image (trigProj (4 * A) (4 * B)) = T₂.image (trigProj (4 * A) (4 * B))) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ T₁ = T₂ := by
  have hMod4 : ∀ u₁ v₁ u₂ v₂ : ℤ, (u₁ : ZMod (4 * A)) = (u₂ : ZMod (4 * A)) →
      (v₁ : ZMod (4 * B)) = (v₂ : ZMod (4 * B)) → (u₁ - v₁) % 4 = (u₂ - v₂) % 4 := by
    intro u₁ v₁ u₂ v₂ hu hv
    obtain ⟨ku, hku⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u₁ u₂ (4 * A)).mp hu
    obtain ⟨kv, hkv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v₁ v₂ (4 * B)).mp hv
    push_cast at hku hkv
    exact Int.ModEq.eq (Int.modEq_iff_dvd.mpr ⟨-(A * ku) + B * kv, by linarith⟩).symm
  have hSolve : ∀ c dv : ℤ,
      ((4 * a₁ + b₁ + c : ℤ) : ZMod (4 * A)) = ((4 * a₂ + b₂ + c : ℤ) : ZMod (4 * A)) →
      ((b₁ + dv : ℤ) : ZMod (4 * B)) = ((b₂ + dv : ℤ) : ZMod (4 * B)) → a₁ = a₂ ∧ b₁ = b₂ := by
    intro c dv hu hv
    have hbEq := nat_lt_zmod_eq hb₁ hb₂ (by
      have h' := congrArg (· - (dv : ZMod (4 * B))) hv
      push_cast at h' ⊢
      simpa using h')
    subst hbEq
    have haZ : ((4 * a₁ : ℕ) : ZMod (4 * A)) = ((4 * a₂ : ℕ) : ZMod (4 * A)) := by
      have hu' := congrArg (· - ((b₁ + c : ℤ) : ZMod (4 * A))) hu
      push_cast at hu' ⊢; ring_nf at hu' ⊢; exact hu'
    exact ⟨by have := nat_lt_zmod_eq (by omega) (by omega) haZ; omega, rfl⟩
  rcases trigS1Block_slot hT₁ with ⟨u₁, v₁, rfl, hs₁⟩ | ⟨u₁, v₁, rfl, hs₁⟩ <;>
    rcases trigS1Block_slot hT₂ with ⟨u₂, v₂, rfl, hs₂⟩ | ⟨u₂, v₂, rfl, hs₂⟩
  · rw [trigProj_upTriangle, trigProj_upTriangle, torusUpTriangle_inj (by omega) (by omega)] at hEq
    have hM := hMod4 u₁ v₁ u₂ v₂ hEq.1 hEq.2
    rcases hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try omega
    · obtain ⟨rfl, rfl⟩ := hSolve 0 0 (by simpa using hEq.1) (by simpa using hEq.2)
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hSolve 1 0 hEq.1 (by simpa using hEq.2); exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hSolve 2 0 hEq.1 (by simpa using hEq.2); exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hSolve 0 1 (by simpa using hEq.1) (by push_cast at hEq ⊢; exact hEq.2)
      exact ⟨rfl, rfl, rfl⟩
  · rw [trigProj_upTriangle, trigProj_downTriangle] at hEq
    exact absurd hEq (torusUpTriangle_ne_torusDownTriangle (by omega) (by omega) _ _ _ _)
  · rw [trigProj_downTriangle, trigProj_upTriangle] at hEq
    exact absurd hEq.symm (torusUpTriangle_ne_torusDownTriangle (by omega) (by omega) _ _ _ _)
  · rw [trigProj_downTriangle, trigProj_downTriangle,
      torusDownTriangle_inj (by omega) (by omega)] at hEq
    have hM := hMod4 u₁ v₁ u₂ v₂ hEq.1 hEq.2
    rcases hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try omega
    · obtain ⟨rfl, rfl⟩ := hSolve (-1) 0 (by push_cast; simpa [sub_eq_add_neg] using hEq.1)
        (by simpa using hEq.2); exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hSolve 0 0 (by simpa using hEq.1) (by simpa using hEq.2)
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hSolve 1 0 hEq.1 (by simpa using hEq.2); exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hSolve 1 (-1) hEq.1 (by push_cast; simpa [sub_eq_add_neg] using hEq.2)
      exact ⟨rfl, rfl, rfl⟩

private lemma trigS1_planar_disj {bx₁ by₁ bx₂ by₂ : ℤ}
    (h1 : (bx₁ - by₁) % 4 = 0) (h2 : (bx₂ - by₂) % 4 = 0) (hNe : (bx₁, by₁) ≠ (bx₂, by₂)) :
    Disjoint (trigS1BlockWinningSets bx₁ by₁) (trigS1BlockWinningSets bx₂ by₂) := by
  rw [Finset.disjoint_left]; intro T hT1 hT2; apply hNe
  rcases trigS1Block_slot hT1 with ⟨_, _, rfl, hs₁⟩ | ⟨_, _, rfl, hs₁⟩ <;>
    rcases trigS1Block_slot hT2 with ⟨_, _, hEq, hs₂⟩ | ⟨_, _, hEq, hs₂⟩
  · rw [upTriangle_eq_upTriangle_iff] at hEq
    rcases hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> omega
  · exact absurd hEq (upTriangle_ne_downTriangle _ _ _ _)
  · exact absurd hEq.symm (upTriangle_ne_downTriangle _ _ _ _)
  · rw [downTriangle_eq_downTriangle_iff] at hEq
    rcases hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> omega

private lemma trigS1Block_score_of_pairs_in {V : Type*} [DecidableEq V]
    (P_pairs : Finset (Finset V)) (bx by_ : ℤ) (f : ℤ × ℤ → V)
    (hPair1 : ({f (bx + 1, by_), f (bx + 2, by_)} : Finset V) ∈ P_pairs)
    (hPair2 : ({f (bx, by_ + 1), f (bx + 1, by_ + 1)} : Finset V) ∈ P_pairs)
    (hInj : Set.InjOn (Finset.image f) (trigS1BlockWinningSets bx by_))
    {M : Finset V} (hM : ∀ p ∈ P_pairs, (p ∩ M).Nonempty) :
    6 ≤ (((trigS1BlockWinningSets bx by_).image (Finset.image f)).filter
      (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
  let S₀ : Finset (ℤ × ℤ) := {(bx + 1, by_), (bx + 2, by_), (bx, by_ + 1), (bx + 1, by_ + 1)}
  let M₀ := S₀.filter (fun v ↦ f v ∈ M)
  have hHit : ∀ a b : ℤ × ℤ, a ∈ S₀ → b ∈ S₀ →
      ({f a, f b} : Finset V) ∈ P_pairs → (({a, b} : Finset (ℤ × ℤ)) ∩ M₀).Nonempty := by
    intro a b ha hb hp
    obtain ⟨w, hw⟩ := hM _ hp; obtain ⟨hwP, hwM⟩ := Finset.mem_inter.mp hw
    rcases Finset.mem_insert.mp hwP with rfl | hw'
    · exact ⟨a, Finset.mem_inter.mpr ⟨by simp, Finset.mem_filter.mpr ⟨ha, hwM⟩⟩⟩
    · exact ⟨b, Finset.mem_inter.mpr ⟨by simp,
        Finset.mem_filter.mpr ⟨hb, Finset.mem_singleton.mp hw' ▸ hwM⟩⟩⟩
  have hM₀ : (trigS1BlockPairing bx by_).IsTransversal M₀ := fun q hq ↦ by
    rw [trigS1BlockPairing_pairs, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> exact hHit _ _ (by simp [S₀]) (by simp [S₀]) (by assumption)
  have h6 : 6 ≤ ((trigS1Block bx by_).goodWinningSets 1 M₀).card :=
    (six_le_trigS1Block_pairingGuaranteedScore bx by_).trans
      ((trigS1Block bx by_).pairingGuaranteedScore_le_terminalScore 1
        (trigS1BlockPairing bx by_) hM₀)
  have hSub : ((trigS1Block bx by_).goodWinningSets 1 M₀).image (Finset.image f) ⊆
      ((trigS1BlockWinningSets bx by_).image (Finset.image f)).filter
        (fun e ↦ 1 ≤ (e ∩ M).card) := fun e he ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hTWin, hCard⟩ := PositionalGame.mem_goodWinningSets.mp hT
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hCard; obtain ⟨hvT, hvM₀⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hTWin, Finset.card_pos.mpr
      ⟨f v, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hvT, (Finset.mem_filter.mp hvM₀).2⟩⟩⟩
  calc 6 ≤ ((trigS1Block bx by_).goodWinningSets 1 M₀).card := h6
    _ = (((trigS1Block bx by_).goodWinningSets 1 M₀).image (Finset.image f)).card :=
        (Finset.card_image_of_injOn (hInj.mono fun _ h ↦
          (PositionalGame.mem_goodWinningSets.mp h).1)).symm
    _ ≤ _ := Finset.card_le_card hSub

/-- **Section 3.1, Theorem 3 on Toroidal Triangular Grid**:
for $A, B \ge 1$, `toroidalTriangularGridGame (4 * A) (4 * B)` satisfies
$3 \cdot |\mathcal{F}| \le 4 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 1)$ and
$3n / 4 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 1)$ with zero boundary error. -/
theorem thm_scrp_trig_s1_torus {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    3 * (toroidalTriangularGridGame (4 * A) (4 * B)).numWinningSets ≤
      4 * (toroidalTriangularGridGame (4 * A) (4 * B)).pairingScore 1 ∧
    3 * ((toroidalTriangularGridGame (4 * A) (4 * B)).numWinningSets : ℝ) / 4 ≤
      ((toroidalTriangularGridGame (4 * A) (4 * B)).pairingScore 1 : ℝ) := by
  let G := toroidalTriangularGridGame (4 * A) (4 * B)
  let P := torusInvPairing (4 * A) (4 * B) (by omega) (by omega) (torusTrigS1Inv A B)
    (torusTrigS1Inv_invol hA hB)
  let I := Finset.range A ×ˢ Finset.range (4 * B)
  let W : ℕ × ℕ → Finset (Finset (ZMod (4 * A) × ZMod (4 * B))) := fun p ↦
    (trigS1BlockWinningSets (4 * p.1 + p.2) p.2).image (Finset.image (trigProj (4 * A) (4 * B)))
  have hWin : ∀ p ∈ I, W p ⊆ G.winningSets := fun ⟨_, _⟩ _ _ he ↦ by
    obtain ⟨_, hT, rfl⟩ := Finset.mem_image.mp he
    rcases trigS1Block_slot hT with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · rw [trigProj_upTriangle]; exact torusUpTriangle_mem_winningSets (by omega) (by omega) _ _
    · rw [trigProj_downTriangle]; exact torusDownTriangle_mem_winningSets (by omega) (by omega) _ _
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hne ↦ by
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    exact Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      obtain ⟨_, hT₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨_, hT₂, hEq⟩ := Finset.mem_image.mp he₂
      have hRes := trigS1_torus_eq_imp hA hB hp₁.1 hp₁.2 hp₂.1 hp₂.2 hT₁ hT₂ hEq.symm
      exact hne (Prod.ext hRes.1 hRes.2.1)
  have hBlock : ∀ p ∈ I, ∀ M : Finset (ZMod (4 * A) × ZMod (4 * B)), P.IsTransversal M →
      6 ≤ ((W p).filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := fun ⟨a, b⟩ hp M hM ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    let bx : ℤ := 4 * a + b; let by_ : ℤ := b
    have hPair : ∀ u v : ℤ, (u + v) % 2 = 1 →
        ({trigProj (4 * A) (4 * B) (u, v), trigProj (4 * A) (4 * B) (u + 1, v)} :
          Finset (ZMod (4 * A) × ZMod (4 * B))) ∈ P.pairs := fun u v huv ↦
      mem_torusInvPairing_pairs (by omega) (by omega) (torusTrigS1Inv_invol hA hB)
        (by rw [torusTrigS1Inv_proj, trigS1Inv_def, ite_eq_left_iff.mpr (by omega)])
    exact trigS1Block_score_of_pairs_in P.pairs bx by_ (trigProj (4 * A) (4 * B))
      (hPair (bx + 1) by_ (by dsimp [bx, by_]; omega))
      (hPair bx (by_ + 1) (by dsimp [bx, by_]; omega))
      (fun _ hT₁ _ hT₂ hEq ↦ (trigS1_torus_eq_imp hA hB hp.1 hp.2 hp.1 hp.2 hT₁ hT₂ hEq).2.2) hM
  have hSum := G.le_pairingScore_of_disjoint_winningSetBlocks P I W 1 (fun _ ↦ 6)
    hWin hWinDisj hBlock
  have hNum : G.numWinningSets = 2 * ((4 * A) * (4 * B)) :=
    toroidalTriangularGridGame_numWinningSets (by omega) (by omega)
  rw [Finset.sum_const, smul_eq_mul,
    show I.card = A * (4 * B) by simp [I, Finset.card_product]] at hSum
  have hNat : 3 * G.numWinningSets ≤ 4 * G.pairingScore 1 := by
    have : 3 * G.numWinningSets = 4 * (A * (4 * B) * 6) := by rw [hNum]; ring
    omega
  refine ⟨hNat, ?_⟩
  have hR : ((3 * G.numWinningSets : ℕ) : ℝ) ≤ ((4 * G.pairingScore 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hNat
  push_cast at hR; linarith

/-- **Section 3.1, Theorem 3 on Finite Planar Triangular Grid**:
for all $R, C \in \mathbb{N}$,
$3 \cdot |\mathcal{F}| \le 4 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 1) + 36 (R + C)$. -/
theorem thm_scrp_trig_s1_planar (R C : ℕ) :
    3 * (triangularGridGame R C).numWinningSets ≤
      4 * (triangularGridGame R C).pairingScore 1 + 36 * (R + C) := by
  rw [triangularGridGame_numWinningSets]
  by_cases hRC : R < 3 ∨ C < 3
  · rcases hRC with hR | hC <;> nlinarith
  push Not at hRC; obtain ⟨hR3, hC3⟩ := hRC
  let P := planarInvPairing R C trigS1Inv trigS1Inv_invol
  let I := (Finset.Ico 1 (R - 2) ×ˢ Finset.Ico 1 (C - 1)).filter
    (fun p : ℕ × ℕ ↦ ((p.1 : ℤ) - (p.2 : ℤ)) % 4 = 0)
  let W : ℕ × ℕ → Finset (Finset (ℤ × ℤ)) := fun p ↦ trigS1BlockWinningSets p.1 p.2
  have hWin : ∀ p ∈ I, W p ⊆ (triangularGridGame R C).winningSets := fun ⟨_, _⟩ hp _ he ↦ by
    obtain ⟨hBx, hBy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rw [Finset.mem_Ico] at hBx hBy
    rcases trigS1Block_slot he with ⟨u, v, rfl, _⟩ | ⟨u, v, rfl, _⟩
    · rw [← Int.toNat_of_nonneg (show 0 ≤ u by omega), ← Int.toNat_of_nonneg (show 0 ≤ v by omega)]
      exact upTriangle_mem_planar (by omega) (by omega)
    · rw [← Int.toNat_of_nonneg (show 0 ≤ u by omega), ← Int.toNat_of_nonneg (show 0 ≤ v by omega)]
      exact downTriangle_mem_planar (by omega) (by omega)
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ hne ↦
    trigS1_planar_disj (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      (fun hEq ↦ hne (by rw [Prod.mk.injEq] at hEq; ext <;> omega))
  have hBlock : ∀ p ∈ I, ∀ M : Finset (ℤ × ℤ), P.IsTransversal M →
      6 ≤ ((W p).filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := fun ⟨bx, by_⟩ hp M hM ↦ by
    obtain ⟨hP, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hBx, hBy⟩ := Finset.mem_product.mp hP; rw [Finset.mem_Ico] at hBx hBy
    have hPair : ∀ u v : ℤ, 0 ≤ u → u + 1 ≤ R → 0 ≤ v → v ≤ C → (u + v) % 2 = 1 →
        ({(u, v), (u + 1, v)} : Finset (ℤ × ℤ)) ∈ P.pairs := fun u v _ _ _ _ huv ↦
      mem_planarInvPairing_pairs trigS1Inv_invol u v (u + 1) v
        (by rw [trigS1Inv_def, ite_eq_left_iff.mpr (by omega)])
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hScore := trigS1Block_score_of_pairs_in P.pairs bx by_ id
      (hPair ((bx : ℤ) + 1) by_ (by omega) (by omega) (by omega) (by omega) (by omega))
      (hPair bx ((by_ : ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ _ _ _ h ↦ by simpa using h) hM
    rwa [show (trigS1BlockWinningSets bx by_).image (Finset.image id) = W (bx, by_) by
      ext; simp [W, Finset.image_id]] at hScore
  have hSum := (triangularGridGame R C).le_pairingScore_of_disjoint_winningSetBlocks
    P I W 1 (fun _ ↦ 6) hWin hWinDisj hBlock
  rw [Finset.sum_const, smul_eq_mul] at hSum
  let q := (R - 3) / 4
  let shift : ℕ × ℕ → ℕ × ℕ := fun p ↦ (4 * p.1 + p.2 % 4 + 1, p.2 + 1)
  have hImg : (Finset.range q ×ˢ Finset.range (C - 2)).image shift ⊆ I := fun ⟨_, _⟩ h ↦ by
    obtain ⟨⟨_, _⟩, hab, hEq⟩ := Finset.mem_image.mp h
    dsimp only [shift] at hEq; rw [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab; rw [Finset.mem_range] at ha hb
    have : 4 * q ≤ R - 3 := Nat.mul_div_le (R - 3) 4
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, by push_cast; omega⟩
  have hCard : q * (C - 2) ≤ I.card := by
    have hInj : Function.Injective shift := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      dsimp only [shift] at h; rw [Prod.mk.injEq] at h; ext <;> omega
    simpa [Finset.card_product, Finset.card_image_of_injective _ hInj] using
      Finset.card_le_card hImg
  have hqDiv : 4 * q + (R - 3) % 4 = R - 3 := Nat.div_add_mod (R - 3) 4
  have hqMod : (R - 3) % 4 < 4 := Nat.mod_lt _ (by omega)
  have hRCLe : R * C ≤ (4 * q + 6) * C := Nat.mul_le_mul_right C (by omega)
  have hQC : q * C = q * (C - 2) + 2 * q := by zify [show 2 ≤ C by omega]; ring
  nlinarith

/-- Asymptotic form of Theorem 3 on finite planar triangular grids:
for every $\varepsilon > 0$, $(3/4 - \varepsilon) n \le \mathrm{SC}_2(\mathcal{G}_\triangle, 1)$
for all sufficiently large $R, C$. -/
theorem thm_scrp_trig_s1_planar_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (3 / 4 - ε) * ((triangularGridGame R C).numWinningSets : ℝ) ≤
        ((triangularGridGame R C).pairingScore 1 : ℝ) := by
  simpa using planar_asymptotic_lower (a := 3) (b := 4) (K := 36) (by omega)
    (fun R C ↦ (triangularGridGame R C).pairingScore 1) thm_scrp_trig_s1_planar

/-! ### Part 3: Section 3.2, Theorem 4 (`s = 2`, `3n/8`) on Toroidal & Planar Grids -/

/-- Global row-flip pairing involution on `ℤ × ℤ` for $s = 2$ (Section 3.2, Theorem 4). -/
@[expose] def trigS2Inv (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 % 2 = 0 then (p.1, p.2 + 1) else (p.1, p.2 - 1)

/-- Definitional unfolding of `trigS2Inv`. -/
lemma trigS2Inv_def (p : ℤ × ℤ) :
    trigS2Inv p = if p.2 % 2 = 0 then (p.1, p.2 + 1) else (p.1, p.2 - 1) := rfl

private lemma trigS2Inv_invol (p : ℤ × ℤ) : trigS2Inv (trigS2Inv p) = p ∧ trigS2Inv p ≠ p := by
  rcases p with ⟨x, y⟩; dsimp only [trigS2Inv]
  split_ifs <;> first | omega | exact ⟨Prod.ext rfl (by omega), fun h ↦ by
    rw [Prod.mk.injEq] at h; omega⟩

/-- Toroidal row-flip pairing involution on `ZMod R × ZMod (2 * B)` for $s = 2$ (Theorem 4). -/
@[expose] def torusTrigS2Inv (R B : ℕ) (p : ZMod R × ZMod (2 * B)) : ZMod R × ZMod (2 * B) :=
  if ZMod.castHom ⟨B, by ring⟩ (ZMod 2) p.2 = 0 then (p.1, p.2 + 1) else (p.1, p.2 - 1)

private lemma torusTrigS2Inv_proj (R B : ℕ) (p : ℤ × ℤ) :
    torusTrigS2Inv R B (trigProj R (2 * B) p) = trigProj R (2 * B) (trigS2Inv p) := by
  rcases p with ⟨x, y⟩
  have hZero : ((y : ZMod 2) = 0) ↔ y % 2 = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]; norm_num
  dsimp only [torusTrigS2Inv, trigS2Inv, trigProj]; rw [map_intCast]
  split_ifs with h1 h2 h2 <;> first | (push_cast; rfl) | exact absurd (hZero.mp h1) h2 |
    exact absurd (hZero.mpr h2) h1

private lemma torusTrigS2Inv_invol {R B : ℕ} (hR : 1 ≤ R) (hB : 2 ≤ B)
    (q : ZMod R × ZMod (2 * B)) :
    torusTrigS2Inv R B (torusTrigS2Inv R B q) = q ∧ torusTrigS2Inv R B q ≠ q := by
  obtain ⟨p, rfl⟩ := trigProj_surj (R := R) (C := 2 * B) (by omega) (by omega) q
  rw [torusTrigS2Inv_proj, torusTrigS2Inv_proj, (trigS2Inv_invol p).1]
  refine ⟨rfl, fun hEq ↦ ?_⟩
  rw [← torusTrigS2Inv_proj] at hEq; dsimp only [torusTrigS2Inv] at hEq
  have hD := trigZMod_add_sub_distinct (N := 2 * B) (by omega) (p.2 : ZMod (2 * B))
  split_ifs at hEq <;> simp only [trigProj, Prod.mk.injEq] at hEq <;>
    first | exact hD.1 hEq.2.symm | exact hD.2.1 hEq.2.symm

private lemma trigS2_uncolored_good_bound {V : Type*} [DecidableEq V]
    (U Q : Finset (Finset V)) (M : Finset V)
    (hQDisj : (Q : Set (Finset V)).PairwiseDisjoint id)
    (hDeg : ∀ v ∈ Q.biUnion id, 3 ≤ (U.filter (v ∈ ·)).card)
    (hHit : ∀ p ∈ Q, (p ∩ M).Nonempty) (hUnif : ∀ T ∈ U, T.card = 3) :
    3 * Q.card ≤ U.card + 2 * (U.filter (fun T ↦ 2 ≤ (T ∩ M).card)).card := by
  let M₀ := Q.biUnion (fun p ↦ p ∩ M)
  have hQLe : Q.card ≤ M₀.card := by
    have hDisj : (Q : Set (Finset V)).PairwiseDisjoint (fun p ↦ p ∩ M) :=
      fun _ hp _ hq h ↦ (hQDisj hp hq h).mono Finset.inter_subset_left Finset.inter_subset_left
    dsimp only [M₀]
    rw [Finset.card_biUnion hDisj, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦ Finset.card_pos.mpr (hHit p hp)
  have hM0Sub : M₀ ⊆ M := fun _ hv ↦ by
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp h).2
  have hSwap : ∑ T ∈ U, (T ∩ M₀).card = ∑ v ∈ M₀, (U.filter (v ∈ ·)).card := by
    have h1 : ∀ T ∈ U, (T ∩ M₀).card = ∑ v ∈ M₀, if v ∈ T then 1 else 0 := fun T _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1
      ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hDegSum : 3 * M₀.card ≤ ∑ T ∈ U, (T ∩ M).card := by
    calc 3 * M₀.card = ∑ _v ∈ M₀, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ M₀, (U.filter (v ∈ ·)).card := Finset.sum_le_sum fun _ hv ↦ by
        obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
        exact hDeg _ (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_inter.mp hvp).1⟩)
      _ = ∑ T ∈ U, (T ∩ M₀).card := hSwap.symm
      _ ≤ ∑ T ∈ U, (T ∩ M).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card (Finset.inter_subset_inter_left hM0Sub)
  let good := U.filter (fun T ↦ 2 ≤ (T ∩ M).card)
  let bad := U.filter (fun T ↦ ¬ 2 ≤ (T ∩ M).card)
  have hPC : good.card + bad.card = U.card := Finset.card_filter_add_card_filter_not _
  have hPS : (∑ T ∈ good, (T ∩ M).card) + (∑ T ∈ bad, (T ∩ M).card) = ∑ T ∈ U, (T ∩ M).card :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hG : ∑ T ∈ good, (T ∩ M).card ≤ 3 * good.card :=
    (Finset.sum_le_sum fun T hT ↦ (Finset.card_le_card Finset.inter_subset_left).trans
      (hUnif T (Finset.mem_filter.mp hT).1).le).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hB : ∑ T ∈ bad, (T ∩ M).card ≤ bad.card :=
    (Finset.sum_le_sum fun T hT ↦ show (T ∩ M).card ≤ 1 by
      have := (Finset.mem_filter.mp hT).2; omega).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_one])
  dsimp only [good, bad] at hPC hPS hG hB; omega

private lemma trigS2_even_pick_card {V ι : Type*} [DecidableEq V]
    (I : Finset ι) (UpE DnE : ι → Finset V) (E : Finset (Finset V)) (M : Finset V)
    (hUpSub : ∀ p ∈ I, UpE p ∈ E) (hDnSub : ∀ p ∈ I, DnE p ∈ E)
    (hPickInj : Set.InjOn (fun p ↦ if 2 ≤ (UpE p ∩ M).card then UpE p else DnE p) I)
    (hMatch : ∀ p ∈ I, 2 ≤ (UpE p ∩ M).card ∨ 2 ≤ (DnE p ∩ M).card) :
    I.card ≤ (E.filter (fun T ↦ 2 ≤ (T ∩ M).card)).card := by
  let pick := fun p ↦ if 2 ≤ (UpE p ∩ M).card then UpE p else DnE p
  calc I.card = (I.image pick).card := (Finset.card_image_of_injOn hPickInj).symm
    _ ≤ _ := Finset.card_le_card fun _ h ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      dsimp only [pick]; split_ifs with h1
      · exact Finset.mem_filter.mpr ⟨hUpSub p hp, h1⟩
      · exact Finset.mem_filter.mpr ⟨hDnSub p hp, (hMatch p hp).resolve_left h1⟩

private lemma trigS2_disj_image {V ι₁ ι₂ : Type*} [DecidableEq V]
    (I₁ : Finset ι₁) (I₂ : Finset ι₂) (f₁ : ι₁ → V) (f₂ : ι₂ → V)
    (hNe : ∀ a ∈ I₁, ∀ b ∈ I₂, f₁ a ≠ f₂ b) : Disjoint (I₁.image f₁) (I₂.image f₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp h2; exact hNe a ha b hb hEq.symm

private lemma even_ne_odd_zmod2B {B r₁ r₂ : ℕ} (hr₁ : r₁ < B) (hr₂ : r₂ < B) :
    ((2 * r₁ : ℕ) : ZMod (2 * B)) ≠ ((2 * r₂ + 1 : ℕ) : ZMod (2 * B)) := fun h ↦ by
  have : NeZero (2 * B) := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega

private lemma trigS2_terminal_union {V : Type*} [DecidableEq V] (G : PositionalGame V)
    (E U : Finset (Finset V)) (M : Finset V) (hE : E ⊆ G.winningSets) (hU : U ⊆ G.winningSets)
    (hDisj : Disjoint E U) :
    (E.filter (fun T ↦ 2 ≤ (T ∩ M).card)).card +
      (U.filter (fun T ↦ 2 ≤ (T ∩ M).card)).card ≤ G.terminalScore 2 M := by
  have hDF := hDisj.mono (Finset.filter_subset (fun T ↦ 2 ≤ (T ∩ M).card) E)
    (Finset.filter_subset (fun T ↦ 2 ≤ (T ∩ M).card) U)
  have hSub : E.filter (fun T ↦ 2 ≤ (T ∩ M).card) ∪ U.filter (fun T ↦ 2 ≤ (T ∩ M).card) ⊆
      G.goodWinningSets 2 M := fun _ hT ↦ by
    rw [PositionalGame.mem_goodWinningSets]
    rcases Finset.mem_union.mp hT with h | h <;>
      [exact ⟨hE (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩;
       exact ⟨hU (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩]
  rw [← Finset.card_union_of_disjoint hDF, PositionalGame.terminalScore_def]
  exact Finset.card_le_card hSub

private lemma three_le_card_filter_of_mem {α : Type*} {S : Finset α}
    {P : α → Prop} [DecidablePred P] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S ∧ P a) (hb : b ∈ S ∧ P b) (hc : c ∈ S ∧ P c) : 3 ≤ (S.filter P).card := by
  classical
  have hSub : ({a, b, c} : Finset α) ⊆ S.filter P := fun _ h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ha
    · exact Finset.mem_filter.mpr hb
    · exact Finset.mem_filter.mpr hc
  have hC : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hab, hac, hbc]
  exact hC ▸ Finset.card_le_card hSub

/-- **Section 3.2, Theorem 4 on Toroidal Triangular Grid**:
for $R \ge 3$ and $B \ge 2$, `toroidalTriangularGridGame R (2 * B)` satisfies
$3 \cdot |\mathcal{F}| \le 8 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 2)$ and
$3n / 8 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 2)$ with zero boundary error. -/
theorem thm_scrp_trig_s2_torus {R B : ℕ} (hR : 3 ≤ R) (hB : 2 ≤ B) :
    3 * (toroidalTriangularGridGame R (2 * B)).numWinningSets ≤
      8 * (toroidalTriangularGridGame R (2 * B)).pairingScore 2 ∧
    3 * ((toroidalTriangularGridGame R (2 * B)).numWinningSets : ℝ) / 8 ≤
      ((toroidalTriangularGridGame R (2 * B)).pairingScore 2 : ℝ) := by
  have : NeZero R := ⟨by omega⟩
  let G := toroidalTriangularGridGame R (2 * B)
  let P := torusInvPairing R (2 * B) (by omega) (by omega) (torusTrigS2Inv R B)
    (torusTrigS2Inv_invol (by omega) hB)
  let I : Finset (ZMod R × ℕ) := (Finset.univ : Finset (ZMod R)) ×ˢ Finset.range B
  let UpE : ZMod R × ℕ → _ := fun p ↦ torusUpTriangle R (2 * B) p.1 (2 * p.2 : ℕ)
  let DnE : ZMod R × ℕ → _ := fun p ↦ torusDownTriangle R (2 * B) (p.1 + 1) (2 * p.2 : ℕ)
  let UpO : ZMod R × ℕ → _ := fun p ↦ torusUpTriangle R (2 * B) p.1 (2 * p.2 + 1 : ℕ)
  let DnO : ZMod R × ℕ → _ := fun p ↦ torusDownTriangle R (2 * B) p.1 (2 * p.2 + 1 : ℕ)
  let E := I.image UpE ∪ I.image DnE; let U := I.image UpO ∪ I.image DnO
  have hPairS2 : ∀ (u : ZMod R) (r : ℕ),
      ({(u, ((2 * r : ℕ) : ZMod (2 * B))), (u, ((2 * r + 1 : ℕ) : ZMod (2 * B)))} :
        Finset (ZMod R × ZMod (2 * B))) ∈ P.pairs := fun u r ↦ by
    have hZ : ZMod.castHom ⟨B, by ring⟩ (ZMod 2) ((2 * r : ℕ) : ZMod (2 * B)) = 0 := by
      rw [← Int.cast_natCast, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast dvd_mul_right 2 r
    exact mem_torusInvPairing_pairs (by omega) (by omega) (torusTrigS2Inv_invol (by omega) hB)
      (by dsimp only [torusTrigS2Inv]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hZ h]; push_cast; rfl)
  have hESub : E ⊆ G.winningSets := Finset.union_subset
    (Finset.image_subset_iff.mpr fun _ _ ↦
      torusUpTriangle_mem_winningSets (by omega) (by omega) _ _)
    (Finset.image_subset_iff.mpr fun _ _ ↦
      torusDownTriangle_mem_winningSets (by omega) (by omega) _ _)
  have hUSub : U ⊆ G.winningSets := Finset.union_subset
    (Finset.image_subset_iff.mpr fun _ _ ↦
      torusUpTriangle_mem_winningSets (by omega) (by omega) _ _)
    (Finset.image_subset_iff.mpr fun _ _ ↦
      torusDownTriangle_mem_winningSets (by omega) (by omega) _ _)
  have hZModEq : ∀ b r₁ r₂ : ℕ, b ≤ 1 → r₁ < B → r₂ < B →
      ((2 * r₁ + b : ℕ) : ZMod (2 * B)) = ((2 * r₂ + b : ℕ) : ZMod (2 * B)) → r₁ = r₂ :=
    fun b r₁ r₂ _ hr₁ hr₂ h ↦ by have := nat_lt_zmod_eq (by omega) (by omega) h; omega
  have hHr : ∀ {p : ZMod R × ℕ}, p ∈ I → p.2 < B := fun hp ↦
    Finset.mem_range.mp (Finset.mem_product.mp hp).2
  have hDisjEU : Disjoint E U :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨trigS2_disj_image I I UpE UpO fun _ hp1 _ hp2 hEq ↦
          even_ne_odd_zmod2B (hHr hp1) (hHr hp2) ((torusUpTriangle_inj hR (by omega)).mp hEq).2,
         trigS2_disj_image I I UpE DnO fun _ _ _ _ ↦
          torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _⟩,
       Finset.disjoint_union_right.mpr
        ⟨trigS2_disj_image I I DnE UpO fun _ _ _ _ hEq ↦
          (torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _ hEq.symm),
         trigS2_disj_image I I DnE DnO fun _ hp1 _ hp2 hEq ↦
          even_ne_odd_zmod2B (hHr hp1) (hHr hp2) ((torusDownTriangle_inj hR (by omega)).mp hEq).2⟩⟩
  have hCardI : I.card = R * B := by simp [I, Finset.card_product, ZMod.card]
  have hCardU : U.card = 2 * (R * B) := by
    rw [Finset.card_union_of_disjoint (trigS2_disj_image I I UpO DnO fun _ _ _ _ ↦
        torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _),
      Finset.card_image_of_injOn (fun _ hp1 _ hp2 hEq ↦
        let hT := (torusUpTriangle_inj hR (by omega)).mp hEq
        Prod.ext hT.1 (hZModEq 1 _ _ (by omega) (hHr hp1) (hHr hp2) hT.2)),
      Finset.card_image_of_injOn (fun _ hp1 _ hp2 hEq ↦
        let hT := (torusDownTriangle_inj hR (by omega)).mp hEq
        Prod.ext hT.1 (hZModEq 1 _ _ (by omega) (hHr hp1) (hHr hp2) hT.2)), hCardI]; omega
  let c := (12 * (R * B) + 7) / 8
  have hMain : c ≤ G.pairingScore 2 := by
    refine G.le_pairingScore_of_pairing 2 P fun M _ hM ↦ ?_
    have hGoodE : R * B ≤ (E.filter (fun T ↦ 2 ≤ (T ∩ M).card)).card := hCardI ▸
      trigS2_even_pick_card I UpE DnE E M
        (fun _ hp ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
        (fun _ hp ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        (fun _ hp1 _ hp2 hEq ↦ by
          dsimp only at hEq; split_ifs at hEq
          · have hT := (torusUpTriangle_inj hR (by omega)).mp hEq
            exact Prod.ext hT.1 (hZModEq 0 _ _ (by omega) (hHr hp1) (hHr hp2) hT.2)
          · exact absurd hEq (torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _)
          · exact absurd hEq.symm (torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _)
          · have hT := (torusDownTriangle_inj hR (by omega)).mp hEq
            exact Prod.ext (add_right_cancel hT.1)
              (hZModEq 0 _ _ (by omega) (hHr hp1) (hHr hp2) hT.2))
        (fun ⟨u, r⟩ _ ↦ by
          have hx := (trigZMod_add_sub_distinct hR u).1
          have hx2 := (trigZMod_add_sub_distinct hR (u + 1)).1
          exact matched_triangles_score_s2 P (T₁ := UpE (u, r)) (T₂ := DnE (u, r)) hM
            (hPairS2 u r) (hPairS2 (u + 2) r) (hPairS2 (u + 1) r)
            (mem_torusUpTriangle.mpr (Or.inl rfl))
            (mem_torusUpTriangle.mpr (Or.inr (Or.inr (by push_cast; rfl))))
            (mem_torusUpTriangle.mpr (Or.inr (Or.inl rfl)))
            (mem_torusDownTriangle.mpr (Or.inl (by simp [add_assoc]; ring_nf)))
            (mem_torusDownTriangle.mpr (Or.inr (Or.inr (by simp [add_assoc]; ring_nf))))
            (mem_torusDownTriangle.mpr (Or.inr (Or.inl (by push_cast; rfl))))
            (fun h ↦ hx (congrArg Prod.fst h)) (fun h ↦ hx (congrArg Prod.fst h))
            (fun h ↦ hx2 (by simpa [add_assoc, show (2 : ZMod R) = 1 + 1 by ring] using
              (congrArg Prod.fst h).symm))
            (fun h ↦ hx2 (by simpa [add_assoc, show (2 : ZMod R) = 1 + 1 by ring] using
              (congrArg Prod.fst h).symm)))
    let qFn : ZMod R × ℕ → Finset (ZMod R × ZMod (2 * B)) :=
      fun p ↦ {(p.1, ((2 * p.2 : ℕ) : ZMod (2 * B))), (p.1, ((2 * p.2 + 1 : ℕ) : ZMod (2 * B)))}
    let Q := I.image qFn
    have hQSub : Q ⊆ P.pairs := fun _ hq ↦ by
      obtain ⟨⟨u, r⟩, _, rfl⟩ := Finset.mem_image.mp hq; exact hPairS2 u r
    have hQInj : Set.InjOn qFn I := fun ⟨u₁, r₁⟩ hp1 ⟨u₂, r₂⟩ hp2 hEq ↦ by
      have hMem : (u₁, ((2 * r₁ : ℕ) : ZMod (2 * B))) ∈ qFn (u₂, r₂) :=
        hEq ▸ Finset.mem_insert_self _ _
      simp only [qFn, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, hr⟩ | ⟨_, hr⟩
      · exact Prod.ext rfl (hZModEq 0 _ _ (by omega) (hHr hp1) (hHr hp2) hr)
      · exact absurd hr (even_ne_odd_zmod2B (hHr hp1) (hHr hp2))
    have hDegU : ∀ v ∈ Q.biUnion id, 3 ≤ (U.filter (v ∈ ·)).card := fun v hv ↦ by
      obtain ⟨_, hq, hvq⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨⟨u, r⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      have hr := hHr hp; have hux := (trigZMod_add_sub_distinct hR u).2.1
      simp only [qFn, id_eq, Finset.mem_insert, Finset.mem_singleton] at hvq
      rcases hvq with rfl | rfl
      · let r' := if r = 0 then B - 1 else r - 1
        have hr'Lt : r' < B := by dsimp [r']; split_ifs <;> omega
        have hr'Add : ((2 * r' + 1 : ℕ) : ZMod (2 * B)) + 1 = ((2 * r : ℕ) : ZMod (2 * B)) := by
          dsimp [r']; split_ifs with h0
          · subst h0; have : 2 * (B - 1) + 1 + 1 = 2 * B := by omega
            norm_cast; rw [this, ZMod.natCast_self]; simp
          · have : 2 * (r - 1) + 1 + 1 = 2 * r := by omega
            norm_cast; rw [this]
        have hpR : (u, r') ∈ I :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr'Lt⟩
        have hpR' : (u - 1, r') ∈ I :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr'Lt⟩
        refine three_le_card_filter_of_mem
          (torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _)
          (torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _)
          (fun h ↦ hux ((torusDownTriangle_inj hR (by omega)).mp h).1)
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpR),
            mem_torusUpTriangle.mpr (Or.inr
              (Or.inr (Prod.ext rfl (by push_cast at hr'Add ⊢; exact hr'Add.symm))))⟩
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpR),
            mem_torusDownTriangle.mpr (Or.inr
              (Or.inl (Prod.ext rfl (by push_cast at hr'Add ⊢; exact hr'Add.symm))))⟩
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpR'),
            mem_torusDownTriangle.mpr (Or.inr
              (Or.inr (Prod.ext (by simp) (by push_cast at hr'Add ⊢; exact hr'Add.symm))))⟩
      · have hpR' : (u - 1, r) ∈ I :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr⟩
        refine three_le_card_filter_of_mem
          (fun h ↦ hux ((torusUpTriangle_inj hR (by omega)).mp h).1)
          (torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _)
          (torusUpTriangle_ne_torusDownTriangle hR (by omega) _ _ _ _)
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
            mem_torusUpTriangle.mpr (Or.inl rfl)⟩
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpR'),
            mem_torusUpTriangle.mpr (Or.inr (Or.inl (by simp)))⟩
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpR'),
            mem_torusDownTriangle.mpr (Or.inl (by simp))⟩
    have hUnifU : ∀ T ∈ U, T.card = 3 := fun T hT ↦ by
      rcases Finset.mem_union.mp hT with h | h <;>
        [obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h]
      · exact card_torusUpTriangle (by omega) (by omega) _ _
      · exact card_torusDownTriangle (by omega) (by omega) _ _
    have hGoodU := trigS2_uncolored_good_bound U Q M
      (P.pairwiseDisjoint.subset (Finset.coe_subset.mpr hQSub))
      hDegU (fun p hp ↦ hM p (hQSub hp)) hUnifU
    rw [Finset.card_image_of_injOn hQInj, hCardI, hCardU] at hGoodU
    have hTerm := trigS2_terminal_union G E U M hESub hUSub hDisjEU
    dsimp only [c]; omega
  have hNum : G.numWinningSets = 2 * (R * (2 * B)) :=
    toroidalTriangularGridGame_numWinningSets hR (by omega)
  have hNat : 3 * G.numWinningSets ≤ 8 * G.pairingScore 2 := by
    have : 3 * G.numWinningSets = 12 * (R * B) := by rw [hNum]; ring
    dsimp only [c] at hMain; omega
  refine ⟨hNat, ?_⟩
  have hReal : ((3 * G.numWinningSets : ℕ) : ℝ) ≤ ((8 * G.pairingScore 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hNat
  push_cast at hReal; linarith

/-- **Section 3.2, Theorem 4 on Finite Planar Triangular Grid**:
for all $R, C \in \mathbb{N}$,
$3 \cdot |\mathcal{F}| \le 8 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 2) + 20 (R + C)$. -/
theorem thm_scrp_trig_s2_planar (R C : ℕ) :
    3 * (triangularGridGame R C).numWinningSets ≤
      8 * (triangularGridGame R C).pairingScore 2 + 20 * (R + C) := by
  rw [triangularGridGame_numWinningSets]
  by_cases hRC : R < 3 ∨ C < 3
  · rcases hRC with hR | hC <;> nlinarith
  push Not at hRC; obtain ⟨hR3, hC3⟩ := hRC
  let P := planarInvPairing R C trigS2Inv trigS2Inv_invol
  let Ke := (C + 1) / 2; let Ko := C / 2
  let Ie := Finset.range (R - 1) ×ˢ Finset.range Ke; let Io := Finset.range R ×ˢ Finset.range Ko
  let UpE : ℕ × ℕ → Finset (ℤ × ℤ) := fun p ↦ upTriangle p.1 (2 * p.2 : ℕ)
  let DnE : ℕ × ℕ → Finset (ℤ × ℤ) := fun p ↦ downTriangle (p.1 + 1 : ℕ) (2 * p.2 : ℕ)
  let UpO : ℕ × ℕ → Finset (ℤ × ℤ) := fun p ↦ upTriangle p.1 (2 * p.2 + 1 : ℕ)
  let DnO : ℕ × ℕ → Finset (ℤ × ℤ) := fun p ↦ downTriangle p.1 (2 * p.2 + 1 : ℕ)
  let E := Ie.image UpE ∪ Ie.image DnE; let U := Io.image UpO ∪ Io.image DnO
  have hPairS2 : ∀ x y : ℤ, 0 ≤ x → x ≤ R → 0 ≤ y → y + 1 ≤ C → y % 2 = 0 →
      ({(x, y), (x, y + 1)} : Finset (ℤ × ℤ)) ∈ P.pairs := fun x y _ _ _ _ hy ↦
    mem_planarInvPairing_pairs trigS2Inv_invol x y x (y + 1)
      (by rw [trigS2Inv_def, ite_eq_left_iff.mpr (by omega)])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hESub : E ⊆ (triangularGridGame R C).winningSets := Finset.union_subset
    (Finset.image_subset_iff.mpr fun ⟨_, _⟩ hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; dsimp [Ke] at hp
      exact upTriangle_mem_planar (by omega) (by omega))
    (Finset.image_subset_iff.mpr fun ⟨_, _⟩ hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; dsimp [Ke] at hp
      exact downTriangle_mem_planar (by omega) (by omega))
  have hUSub : U ⊆ (triangularGridGame R C).winningSets := Finset.union_subset
    (Finset.image_subset_iff.mpr fun ⟨_, _⟩ hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; dsimp [Ko] at hp
      exact upTriangle_mem_planar hp.1 (by omega))
    (Finset.image_subset_iff.mpr fun ⟨_, _⟩ hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; dsimp [Ko] at hp
      exact downTriangle_mem_planar hp.1 (by omega))
  have hDisjEU : Disjoint E U :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨trigS2_disj_image Ie Io UpE UpO fun _ _ _ _ h ↦ by
          rw [upTriangle_eq_upTriangle_iff] at h; omega,
         trigS2_disj_image Ie Io UpE DnO fun _ _ _ _ ↦ upTriangle_ne_downTriangle _ _ _ _⟩,
       Finset.disjoint_union_right.mpr
        ⟨trigS2_disj_image Ie Io DnE UpO fun _ _ _ _ h ↦
          upTriangle_ne_downTriangle _ _ _ _ h.symm,
         trigS2_disj_image Ie Io DnE DnO fun _ _ _ _ h ↦ by
          rw [downTriangle_eq_downTriangle_iff] at h; omega⟩⟩
  have hCardU : U.card = 2 * (R * Ko) := by
    rw [Finset.card_union_of_disjoint (trigS2_disj_image Io Io UpO DnO fun _ _ _ _ ↦
        upTriangle_ne_downTriangle _ _ _ _),
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        rw [upTriangle_eq_upTriangle_iff] at h; ext <;> omega),
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        rw [downTriangle_eq_downTriangle_iff] at h; ext <;> omega),
      Finset.card_product, Finset.card_range, Finset.card_range]; omega
  let c := (6 * (R * C) - 20 * (R + C) + 7) / 8
  have hPair : c ≤ (triangularGridGame R C).pairingScore 2 := by
    refine (triangularGridGame R C).le_pairingScore_of_pairing 2 P fun M _ hM ↦ ?_
    have hGoodE : (R - 1) * Ke ≤ (E.filter (fun T ↦ 2 ≤ (T ∩ M).card)).card :=
      (show Ie.card = (R - 1) * Ke by simp [Ie, Finset.card_product]) ▸
        trigS2_even_pick_card Ie UpE DnE E M
          (fun _ hp ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
          (fun _ hp ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hEq ↦ by
            dsimp only at hEq; split_ifs at hEq
            · rw [upTriangle_eq_upTriangle_iff] at hEq; ext <;> omega
            · exact absurd hEq (upTriangle_ne_downTriangle _ _ _ _)
            · exact absurd hEq.symm (upTriangle_ne_downTriangle _ _ _ _)
            · rw [downTriangle_eq_downTriangle_iff] at hEq; ext <;> omega)
          (fun ⟨x, r⟩ hp ↦ by
            have hp' := Finset.mem_product.mp hp; rw [Finset.mem_range, Finset.mem_range] at hp'
            exact matched_triangles_score_s2 P (T₁ := UpE (x, r)) (T₂ := DnE (x, r)) hM
              (hPairS2 x (2 * r) (by omega) (by omega) (by omega)
                (by dsimp [Ke] at hp'; omega) (by omega))
              (hPairS2 (x + 2) (2 * r) (by omega) (by omega) (by omega)
                (by dsimp [Ke] at hp'; omega) (by omega))
              (hPairS2 (x + 1) (2 * r) (by omega) (by omega) (by omega)
                (by dsimp [Ke] at hp'; omega) (by omega))
              (mem_upTriangle.mpr (Or.inl rfl)) (mem_upTriangle.mpr (Or.inr (Or.inr rfl)))
              (mem_upTriangle.mpr (Or.inr (Or.inl rfl)))
              (mem_downTriangle.mpr (Or.inl (by dsimp only [DnE]; push_cast; ring_nf)))
              (mem_downTriangle.mpr (Or.inr (Or.inr (by dsimp only [DnE]; push_cast; ring_nf))))
              (mem_downTriangle.mpr (Or.inr (Or.inl (by dsimp only [DnE]; push_cast; rfl))))
              (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
              (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]))
    let qFn : ℕ × ℕ → Finset (ℤ × ℤ) :=
      fun p ↦ {((p.1 : ℤ), (2 * p.2 : ℤ)), ((p.1 : ℤ), (2 * p.2 + 1 : ℤ))}
    let Q := (Finset.Ico 1 R ×ˢ Finset.Ico 1 Ko).image qFn
    have hQSub : Q ⊆ P.pairs := fun _ hq ↦ by
      obtain ⟨⟨x, r⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hx, hr⟩ := Finset.mem_product.mp hp; rw [Finset.mem_Ico] at hx hr
      exact hPairS2 x (2 * r) (by omega) (by omega) (by omega)
        (by dsimp [Ko] at hr; omega) (by omega)
    have hQInj : Function.Injective qFn := fun ⟨x₁, r₁⟩ ⟨x₂, r₂⟩ hEq ↦ by
      have hMem : ((x₁ : ℤ), (2 * r₁ : ℤ)) ∈ qFn (x₂, r₂) := hEq ▸ Finset.mem_insert_self _ _
      simp only [qFn, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem; ext <;> omega
    have hCardQ : Q.card = (R - 1) * (Ko - 1) := by
      rw [Finset.card_image_of_injOn hQInj.injOn, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
    have hDegU : ∀ v ∈ Q.biUnion id, 3 ≤ (U.filter (v ∈ ·)).card := fun v hv ↦ by
      obtain ⟨_, hq, hvq⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨⟨x, r⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hx, hr⟩ := Finset.mem_product.mp hp; rw [Finset.mem_Ico] at hx hr
      dsimp only at hx hr; simp only [qFn, id_eq, Finset.mem_insert, Finset.mem_singleton] at hvq
      rcases hvq with rfl | rfl
      · have hp1 : (x, r - 1) ∈ Io :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx.2, Finset.mem_range.mpr (by omega)⟩
        have hp2 : (x - 1, r - 1) ∈ Io :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        refine three_le_card_filter_of_mem (upTriangle_ne_downTriangle _ _ _ _)
          (upTriangle_ne_downTriangle _ _ _ _)
          (by simp only [ne_eq, downTriangle_eq_downTriangle_iff]; omega)
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp1),
            mem_upTriangle.mpr (Or.inr (Or.inr (Prod.ext rfl (by push_cast; omega))))⟩
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp1),
            mem_downTriangle.mpr (Or.inr (Or.inl (Prod.ext rfl (by push_cast; omega))))⟩
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp2),
            mem_downTriangle.mpr
              (Or.inr (Or.inr (Prod.ext (by push_cast; omega) (by push_cast; omega))))⟩
      · have hp1 : (x, r) ∈ Io :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx.2, Finset.mem_range.mpr hr.2⟩
        have hp2 : (x - 1, r) ∈ Io :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hr.2⟩
        refine three_le_card_filter_of_mem
          (by simp only [ne_eq, upTriangle_eq_upTriangle_iff]; omega)
          (upTriangle_ne_downTriangle _ _ _ _) (upTriangle_ne_downTriangle _ _ _ _)
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp1),
            mem_upTriangle.mpr (Or.inl rfl)⟩
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp2),
            mem_upTriangle.mpr
              (Or.inr (Or.inl (Prod.ext (by push_cast; omega) (by push_cast; rfl))))⟩
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp2),
            mem_downTriangle.mpr (Or.inl (Prod.ext (by push_cast; omega) (by push_cast; rfl)))⟩
    have hUnifU : ∀ T ∈ U, T.card = 3 := fun T hT ↦ by
      rcases Finset.mem_union.mp hT with h | h <;>
        [obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h]
      · exact card_upTriangle _ _
      · exact card_downTriangle _ _
    have hBoundU := trigS2_uncolored_good_bound U Q M
      (P.pairwiseDisjoint.subset (Finset.coe_subset.mpr hQSub))
      hDegU (fun p hp ↦ hM p (hQSub hp)) hUnifU
    rw [hCardQ, hCardU] at hBoundU
    have : (R - 1) * (Ko - 1) + R + Ko = R * Ko + 1 := by
      zify [show 1 ≤ R by omega, show 1 ≤ Ko by dsimp [Ko]; omega]; ring
    have : (R - 1) * Ke + Ke = R * Ke := by zify [show 1 ≤ R by omega]; ring
    have : C ≤ 2 * Ke := by dsimp [Ke]; omega
    have : 2 * Ke ≤ C + 1 := by dsimp [Ke]; omega
    have : C ≤ 2 * Ko + 1 := by dsimp [Ko]; omega
    have : 2 * Ko ≤ C := by dsimp [Ko]; omega
    have hRCe : 4 * (R * C) ≤ 8 * (R * Ke) := by nlinarith
    have hRCo : 2 * (R * C) ≤ 4 * (R * Ko) + 2 * R := by nlinarith
    have hTerm := trigS2_terminal_union (triangularGridGame R C) E U M hESub hUSub hDisjEU
    dsimp only [c]; omega
  dsimp only [c] at hPair; omega

/-- Asymptotic form of Theorem 4 on finite planar triangular grids:
for every $\varepsilon > 0$, $(3/8 - \varepsilon) n \le \mathrm{SC}_2(\mathcal{G}_\triangle, 2)$
for all sufficiently large $R, C$. -/
theorem thm_scrp_trig_s2_planar_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (3 / 8 - ε) * ((triangularGridGame R C).numWinningSets : ℝ) ≤
        ((triangularGridGame R C).pairingScore 2 : ℝ) := by
  simpa using planar_asymptotic_lower (a := 3) (b := 8) (K := 20) (by omega)
    (fun R C ↦ (triangularGridGame R C).pairingScore 2) thm_scrp_trig_s2_planar

end Papers.arxiv_2603_05007
