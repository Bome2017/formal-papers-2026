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
public import Papers.arxiv_2603_05007.TriangularGrid
public import Papers.arxiv_2603_05007.TriangularGridBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangular Grid $s = 3$ and Dual $s = 1$: Section 3.3, Theorem 5

This module formalizes Section 3.3, Theorem 5 of Duchêne, Gledel, and
Stojaković (*"Positional $s$-of-$k$ games"*, `arXiv:2603.05007v1`) directly on both the toroidal
triangular grid `toroidalTriangularGridGame` (exact bounds with zero boundary error) and the finite
planar triangular grid `triangularGridGame` (explicit $O(R + C)$ boundary loss and asymptotic
$o(n)$ forms) under standard Lean axioms:

- **Global $L_7$-Lattice Pairing Involution**: `trigS3Inv` on `ℤ × ℤ` and `torusTrigS3Inv` on
  `ZMod (7 * A) × ZMod (14 * B)` (Figure 3): red pairs link hexagon centers `(cx, cy)` with
  `(cx + 3, cy - 1)` when `(cx + 3 * cy) ≡ 0 (mod 7)` and `2 ∣ cy`, while each hexagon has one
  green pair and two orange pairs satisfying `hexagon_scores_s3_of_center`.
- **Toroidal Theorem 5 (`thm_Maker_s3_torus`, `thm_Maker_s1_upper_torus`)**: on
  `toroidalTriangularGridGame (7 * A) (14 * B)` ($A, B \ge 1$, $n = 196 A B$),
  $n \le 28 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$ and, by Observation 1 duality,
  $28 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27 n$.
- **Planar Theorem 5 (`thm_Maker_s3_planar`, `thm_Maker_s3_planar_asymptotic`,
  `thm_Maker_s1_upper_planar`, `thm_Maker_s1_upper_planar_asymptotic`)**: on
  `triangularGridGame R C` for all $R, C \in \mathbb{N}$,
  $n \le 28 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 3) + 20 (R + C)$ and
  $28 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27 n + 20 (R + C)$, with asymptotic
  $n / 28 - o(n)$ and $27 n / 28 + o(n)$ bounds.

## Source correspondence

- `main_journal.tex`, Section 3.3 (`\label{thm:Maker-s3}`,
  lines 437–452), Figure 3 (`figures/triangles-s3-pairing-new.pdf`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### 1. Projection, Involution Pairing, and Asymptotic Helpers -/

private def trigS3Proj (R C : ℕ) (p : ℤ × ℤ) : ZMod R × ZMod C :=
  ((p.1 : ZMod R), (p.2 : ZMod C))

private lemma trigS3Proj_surj {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (q : ZMod R × ZMod C) :
    ∃ p : ℤ × ℤ, trigS3Proj R C p = q := by
  have : NeZero R := ⟨Nat.ne_of_gt hR⟩
  have : NeZero C := ⟨Nat.ne_of_gt hC⟩
  exact ⟨(q.1.val, q.2.val), by ext <;> simp [trigS3Proj]⟩

private lemma nat_lt_zmod_eq_s3 {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have : NeZero N := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma trigS3ZModAddIntNe {N : ℕ} {x : ZMod N} {a b : ℤ} (hab : a ≠ b)
    (hLt : (a - b).natAbs < N) : x + (a : ZMod N) ≠ x + (b : ZMod N) := fun h ↦ by
  have hD : ((a - b : ℤ) : ZMod N) = 0 := by
    have h0 : x + (a : ZMod N) - (x + (b : ZMod N)) = ((a - b : ℤ) : ZMod N) := by
      push_cast; ring
    rw [h, sub_self] at h0
    exact h0.symm
  have hLe := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hD))
  omega

private def s3PairingOfInv {V : Type*} [DecidableEq V] (B S : Finset V) (f : V → V)
    (hSB : S ⊆ B) (hClosed : ∀ v ∈ S, f v ∈ S) (hInv : ∀ v ∈ S, f (f v) = v)
    (hNe : ∀ v ∈ S, f v ≠ v) : Pairing B where
  pairs := S.image (fun v ↦ ({v, f v} : Finset V))
  subset_board _ hp x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hSB hv
    · exact Finset.mem_singleton.mp hx' ▸ hSB (hClosed v hv)
  card_eq_two _ hp := by
    obtain ⟨_, hv, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.card_pair (hNe _ hv).symm
  pairwiseDisjoint _ hp _ hq hpq := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hEq : ∀ w ∈ S, ∀ z ∈ ({w, f w} : Finset V), ({w, f w} : Finset V) = {z, f z} :=
      fun w hw z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ rfl)
        (fun h ↦ by rw [Finset.mem_singleton.mp h, hInv w hw, Finset.pair_comm])
    exact Finset.disjoint_left.mpr fun z hzu hzv ↦
      hpq ((hEq u hu z hzu).trans (hEq v hv z hzv).symm)

private def torusS3InvPairing (R C : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (f : ZMod R × ZMod C → ZMod R × ZMod C) (hf : ∀ q, f (f q) = q ∧ f q ≠ q) :
    Pairing (toroidalTriangularGridGame R C).board :=
  s3PairingOfInv _ (torusTrigBoard R C) f (Finset.Subset.refl _)
    (fun _ _ ↦ mem_torusTrigBoard hR hC _) (fun v _ ↦ (hf v).1) (fun v _ ↦ (hf v).2)

private lemma mem_torusS3InvPairing_pairs {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    {f : ZMod R × ZMod C → ZMod R × ZMod C} (hf : ∀ q, f (f q) = q ∧ f q ≠ q)
    {q q' : ZMod R × ZMod C} (hEq : f q = q') :
    ({q, q'} : Finset (ZMod R × ZMod C)) ∈ (torusS3InvPairing R C hR hC f hf).pairs :=
  hEq ▸ Finset.mem_image.mpr ⟨q, mem_torusTrigBoard hR hC q, rfl⟩

private lemma planar_mem_trigBoard {R C : ℕ} {x y : ℤ} (hx0 : 0 ≤ x) (hxR : x ≤ R)
    (hy0 : 0 ≤ y) (hyC : y ≤ C) : (x, y) ∈ (triangularGridGame R C).board := by
  change (x, y) ∈ triangularGridBoard R C
  rw [triangularGridBoard_def, Finset.mem_image]
  exact ⟨(x.toNat, y.toNat), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩, by ext <;> simp <;> omega⟩

private def planarS3InvPairing (R C : ℕ) (f : ℤ × ℤ → ℤ × ℤ)
    (hf : ∀ p, f (f p) = p ∧ f p ≠ p) : Pairing (triangularGridGame R C).board :=
  s3PairingOfInv _ ((triangularGridGame R C).board.filter
    (fun v ↦ f v ∈ (triangularGridGame R C).board)) f (Finset.filter_subset _ _)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2,
      (hf v).1.symm ▸ (Finset.mem_filter.mp hv).1⟩)
    (fun v _ ↦ (hf v).1) (fun v _ ↦ (hf v).2)

private lemma mem_planarS3InvPairing_pairs {R C : ℕ} {f : ℤ × ℤ → ℤ × ℤ}
    (hf : ∀ p, f (f p) = p ∧ f p ≠ p) {x y vx vy : ℤ} (hEq : f (x, y) = (vx, vy))
    (hx0 : 0 ≤ x) (hxR : x ≤ R) (hy0 : 0 ≤ y) (hyC : y ≤ C)
    (hvx0 : 0 ≤ vx) (hvxR : vx ≤ R) (hvy0 : 0 ≤ vy) (hvyC : vy ≤ C) :
    ({(x, y), (vx, vy)} : Finset (ℤ × ℤ)) ∈ (planarS3InvPairing R C f hf).pairs :=
  hEq ▸ Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
    ⟨planar_mem_trigBoard hx0 hxR hy0 hyC, hEq ▸ planar_mem_trigBoard hvx0 hvxR hvy0 hvyC⟩, rfl⟩

private lemma upTriangle_mem_trigGame {R C x y : ℕ} (hx : x < R) (hy : y < C) :
    upTriangle x y ∈ (triangularGridGame R C).winningSets :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩, rfl⟩)

private lemma downTriangle_mem_trigGame {R C x y : ℕ} (hx : x < R) (hy : y < C) :
    downTriangle x y ∈ (triangularGridGame R C).winningSets :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩, rfl⟩)

private lemma trigS3_mem_or_mem_of_isTransversal {V : Type*} [DecidableEq V] {B : Finset V}
    {P : Pairing B} {M : Finset V} (hM : P.IsTransversal M) {u v : V}
    (hp : ({u, v} : Finset V) ∈ P.pairs) : u ∈ M ∨ v ∈ M := by
  obtain ⟨w, hw⟩ := hM {u, v} hp
  obtain ⟨hwuv, hwM⟩ := Finset.mem_inter.mp hw
  rcases Finset.mem_insert.mp hwuv with rfl | hwv
  · exact Or.inl hwM
  · exact Or.inr ((Finset.mem_singleton.mp hwv) ▸ hwM)

private lemma trigS3_asymptotic_rc_le {b K : ℕ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C → (K : ℝ) * ((R : ℝ) + (C : ℝ)) ≤
      (b : ℝ) * ε * ((triangularGridGame R C).numWinningSets : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K : ℝ) / ((b : ℝ) * ε))
  refine ⟨N₀, fun R C hR hC ↦ ?_⟩
  have hK : ∀ n : ℕ, N₀ ≤ n → (K : ℝ) ≤ (b : ℝ) * ε * (n : ℝ) := fun n hn ↦ by
    have := (div_lt_iff₀ (mul_pos hbR hε)).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
    linarith
  have h1 := mul_le_mul_of_nonneg_right (hK C hC) (by positivity : (0 : ℝ) ≤ R)
  have h2 := mul_le_mul_of_nonneg_right (hK R hR) (by positivity : (0 : ℝ) ≤ C)
  rw [triangularGridGame_numWinningSets]
  push_cast
  linarith

/-! ### 2. Global $L_7$-Lattice Involution for $s = 3$ -/

/-- Global $L_7$-lattice pairing involution on `ℤ × ℤ` for $s = 3$ (Section 3.3, Theorem 5,
Figure 3): hexagon centers `(x, y)` with `(x + 3 * y) % 7 = 0` are paired along `(3, -1)` by the
parity of `y`, while the remaining $6$ residue classes modulo $7$ form the green horizontal pairs
`{(cx + 1, cy), (cx - 1, cy)}` and the two orange boundary pairs `{(cx, cy + 1), (cx + 1, cy - 1)}`
and `{(cx - 1, cy + 1), (cx, cy - 1)}` around each center `(cx, cy)`. -/
@[expose] def trigS3Inv (p : ℤ × ℤ) : ℤ × ℤ :=
  let r := (p.1 + 3 * p.2) % 7
  if r = 0 then (if p.2 % 2 = 0 then (p.1 + 3, p.2 - 1) else (p.1 - 3, p.2 + 1))
  else if r = 1 then (p.1 - 2, p.2)
  else if r = 6 then (p.1 + 2, p.2)
  else if r = 2 ∨ r = 3 then (p.1 + 1, p.2 - 2)
  else (p.1 - 1, p.2 + 2)

/-- Definitional unfolding of `trigS3Inv`. -/
lemma trigS3Inv_def (p : ℤ × ℤ) :
    trigS3Inv p =
      let r := (p.1 + 3 * p.2) % 7
      if r = 0 then (if p.2 % 2 = 0 then (p.1 + 3, p.2 - 1) else (p.1 - 3, p.2 + 1))
      else if r = 1 then (p.1 - 2, p.2)
      else if r = 6 then (p.1 + 2, p.2)
      else if r = 2 ∨ r = 3 then (p.1 + 1, p.2 - 2)
      else (p.1 - 1, p.2 + 2) := rfl

private lemma trigS3Inv_invol (p : ℤ × ℤ) : trigS3Inv (trigS3Inv p) = p ∧ trigS3Inv p ≠ p := by
  rcases p with ⟨x, y⟩
  dsimp only [trigS3Inv]
  split_ifs <;>
    first
    | omega
    | exact ⟨Prod.ext (by omega) (by omega), fun h ↦ by rw [Prod.mk.injEq] at h; omega⟩

/-- Toroidal $L_7$-lattice pairing involution on `ZMod (7 * A) × ZMod (14 * B)` for $s = 3$
(Section 3.3, Theorem 5). -/
@[expose] def torusTrigS3Inv (A B : ℕ) (p : ZMod (7 * A) × ZMod (14 * B)) :
    ZMod (7 * A) × ZMod (14 * B) :=
  let rx : ZMod 7 := ZMod.castHom ⟨A, by ring⟩ (ZMod 7) p.1
  let ry : ZMod 7 := ZMod.castHom ⟨2 * B, by ring⟩ (ZMod 7) p.2
  let r : ZMod 7 := rx + 3 * ry
  let y2 : ZMod 2 := ZMod.castHom ⟨7 * B, by ring⟩ (ZMod 2) p.2
  if r = 0 then (if y2 = 0 then (p.1 + 3, p.2 - 1) else (p.1 - 3, p.2 + 1))
  else if r = 1 then (p.1 - 2, p.2)
  else if r = 6 then (p.1 + 2, p.2)
  else if r = 2 ∨ r = 3 then (p.1 + 1, p.2 - 2)
  else (p.1 - 1, p.2 + 2)

/-- Definitional unfolding of `torusTrigS3Inv`. -/
lemma torusTrigS3Inv_def (A B : ℕ) (p : ZMod (7 * A) × ZMod (14 * B)) :
    torusTrigS3Inv A B p =
      let rx : ZMod 7 := ZMod.castHom ⟨A, by ring⟩ (ZMod 7) p.1
      let ry : ZMod 7 := ZMod.castHom ⟨2 * B, by ring⟩ (ZMod 7) p.2
      let r : ZMod 7 := rx + 3 * ry
      let y2 : ZMod 2 := ZMod.castHom ⟨7 * B, by ring⟩ (ZMod 2) p.2
      if r = 0 then (if y2 = 0 then (p.1 + 3, p.2 - 1) else (p.1 - 3, p.2 + 1))
      else if r = 1 then (p.1 - 2, p.2)
      else if r = 6 then (p.1 + 2, p.2)
      else if r = 2 ∨ r = 3 then (p.1 + 1, p.2 - 2)
      else (p.1 - 1, p.2 + 2) := rfl

private lemma zmod7_eq_nat_iff (k : ℤ) {c : ℕ} (hc : c < 7) :
    ((k : ZMod 7) = (c : ZMod 7)) ↔ k % 7 = (c : ℤ) := by
  rw [← Int.cast_natCast c, ZMod.intCast_eq_intCast_iff, Int.ModEq]
  omega

private lemma torusTrigS3Inv_proj (A B : ℕ) (p : ℤ × ℤ) :
    torusTrigS3Inv A B (trigS3Proj (7 * A) (14 * B) p) =
      trigS3Proj (7 * A) (14 * B) (trigS3Inv p) := by
  rcases p with ⟨x, y⟩
  have hMod : ZMod.castHom ⟨A, by ring⟩ (ZMod 7) (x : ZMod (7 * A)) +
      3 * ZMod.castHom ⟨2 * B, by ring⟩ (ZMod 7) (y : ZMod (14 * B)) =
      ((x + 3 * y : ℤ) : ZMod 7) := by
    rw [map_intCast, map_intCast]
    push_cast
    rfl
  have h0 : (((x + 3 * y : ℤ) : ZMod 7) = 0) ↔ (x + 3 * y) % 7 = 0 := by
    simpa using zmod7_eq_nat_iff (x + 3 * y) (c := 0) (by omega)
  have h1 : (((x + 3 * y : ℤ) : ZMod 7) = 1) ↔ (x + 3 * y) % 7 = 1 := by
    simpa using zmod7_eq_nat_iff (x + 3 * y) (c := 1) (by omega)
  have h6 : (((x + 3 * y : ℤ) : ZMod 7) = 6) ↔ (x + 3 * y) % 7 = 6 := by
    simpa using zmod7_eq_nat_iff (x + 3 * y) (c := 6) (by omega)
  have h2 : (((x + 3 * y : ℤ) : ZMod 7) = 2) ↔ (x + 3 * y) % 7 = 2 := by
    simpa using zmod7_eq_nat_iff (x + 3 * y) (c := 2) (by omega)
  have h3 : (((x + 3 * y : ℤ) : ZMod 7) = 3) ↔ (x + 3 * y) % 7 = 3 := by
    simpa using zmod7_eq_nat_iff (x + 3 * y) (c := 3) (by omega)
  have hY2 : (ZMod.castHom ⟨7 * B, by ring⟩ (ZMod 2) (y : ZMod (14 * B)) = 0) ↔ y % 2 = 0 := by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    norm_num
  dsimp only [torusTrigS3Inv, trigS3Inv, trigS3Proj]
  rw [hMod]
  simp only [h0, h1, h6, h2, h3, hY2]
  split_ifs <;> · push_cast; rfl

private lemma torusTrigS3Inv_invol {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (q : ZMod (7 * A) × ZMod (14 * B)) :
    torusTrigS3Inv A B (torusTrigS3Inv A B q) = q ∧ torusTrigS3Inv A B q ≠ q := by
  obtain ⟨p, rfl⟩ := trigS3Proj_surj (R := 7 * A) (C := 14 * B) (by omega) (by omega) q
  rw [torusTrigS3Inv_proj, torusTrigS3Inv_proj, (trigS3Inv_invol p).1]
  refine ⟨rfl, fun hEq ↦ ?_⟩
  rw [← torusTrigS3Inv_proj] at hEq
  dsimp only [torusTrigS3Inv] at hEq
  have hx1 := trigS3ZModAddIntNe (N := 7 * A) (x := (p.1 : ZMod (7 * A)))
    (a := 1) (b := 0) (by omega) (by omega)
  have hx2 := trigS3ZModAddIntNe (N := 7 * A) (x := (p.1 : ZMod (7 * A)))
    (a := 2) (b := 0) (by omega) (by omega)
  have hxm2 := trigS3ZModAddIntNe (N := 7 * A) (x := (p.1 : ZMod (7 * A)))
    (a := -2) (b := 0) (by omega) (by omega)
  have hx3 := trigS3ZModAddIntNe (N := 7 * A) (x := (p.1 : ZMod (7 * A)))
    (a := 3) (b := 0) (by omega) (by omega)
  have hxm3 := trigS3ZModAddIntNe (N := 7 * A) (x := (p.1 : ZMod (7 * A)))
    (a := -3) (b := 0) (by omega) (by omega)
  split_ifs at hEq <;> simp only [trigS3Proj, Prod.mk.injEq] at hEq
  · exact hx3 (by simpa using hEq.1)
  · exact hxm3 (by simpa [sub_eq_add_neg] using hEq.1)
  · exact hxm2 (by simpa [sub_eq_add_neg] using hEq.1)
  · exact hx2 (by simpa using hEq.1)
  · exact hx1 (by simpa using hEq.1)
  · have := trigS3ZModAddIntNe (N := 7 * A) (x := (p.1 : ZMod (7 * A)))
      (a := -1) (b := 0) (by omega) (by omega)
    exact this (by simpa [sub_eq_add_neg] using hEq.1)

/-! ### 3. Hexagon Center Pairs and Disjointness Modulo $L_7$ -/

private lemma trigS3Inv_hex_pairs {cx cy : ℤ} (hMod : (cx + 3 * cy) % 7 = 0) (hEven : cy % 2 = 0) :
    trigS3Inv (cx, cy) = (cx + 3, cy - 1) ∧
    trigS3Inv (cx + 1, cy) = (cx - 1, cy) ∧
    trigS3Inv (cx, cy + 1) = (cx + 1, cy - 1) ∧
    trigS3Inv (cx - 1, cy + 1) = (cx, cy - 1) ∧
    trigS3Inv (cx + 3 + 1, cy - 1) = (cx + 3 - 1, cy - 1) ∧
    trigS3Inv (cx + 3, cy - 1 + 1) = (cx + 3 + 1, cy - 1 - 1) ∧
    trigS3Inv (cx + 3 - 1, cy - 1 + 1) = (cx + 3, cy - 1 - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [trigS3Inv]
      split_ifs <;> first | omega | ext <;> omega

private lemma torusIncident_mem_winningSets {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (cx cy : ℤ)
    {T₀ : Finset (ℤ × ℤ)} (hT₀ : T₀ ∈ incidentUnitTriangles cx cy) :
    T₀.image (trigS3Proj (7 * A) (14 * B)) ∈
      (toroidalTriangularGridGame (7 * A) (14 * B)).winningSets := by
  have hUp : ∀ x y : ℤ, (upTriangle x y).image (trigS3Proj (7 * A) (14 * B)) =
      torusUpTriangle (7 * A) (14 * B) x y := fun x y ↦ by
    simp [upTriangle_def, torusUpTriangle_def, trigS3Proj]
  have hDn : ∀ x y : ℤ, (downTriangle x y).image (trigS3Proj (7 * A) (14 * B)) =
      torusDownTriangle (7 * A) (14 * B) x y := fun x y ↦ by
    simp [downTriangle_def, torusDownTriangle_def, trigS3Proj]
  simp only [incidentUnitTriangles_def, Finset.mem_insert, Finset.mem_singleton] at hT₀
  rcases hT₀ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hUp]; exact torusUpTriangle_mem_winningSets (by omega) (by omega) _ _
  · rw [hUp]; exact torusUpTriangle_mem_winningSets (by omega) (by omega) _ _
  · rw [hUp]; exact torusUpTriangle_mem_winningSets (by omega) (by omega) _ _
  · rw [hDn]; exact torusDownTriangle_mem_winningSets (by omega) (by omega) _ _
  · rw [hDn]; exact torusDownTriangle_mem_winningSets (by omega) (by omega) _ _
  · rw [hDn]; exact torusDownTriangle_mem_winningSets (by omega) (by omega) _ _

private lemma torusHex_scores_s3_of_center {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (P : Pairing (toroidalTriangularGridGame (7 * A) (14 * B)).board)
    {M : Finset (ZMod (7 * A) × ZMod (14 * B))}
    (cx cy : ℤ) (hC : trigS3Proj (7 * A) (14 * B) (cx, cy) ∈ M)
    (hG : trigS3Proj (7 * A) (14 * B) (cx + 1, cy) ∈ M ∨
      trigS3Proj (7 * A) (14 * B) (cx - 1, cy) ∈ M)
    (hO1 : trigS3Proj (7 * A) (14 * B) (cx, cy + 1) ∈ M ∨
      trigS3Proj (7 * A) (14 * B) (cx + 1, cy - 1) ∈ M)
    (hO2 : trigS3Proj (7 * A) (14 * B) (cx - 1, cy + 1) ∈ M ∨
      trigS3Proj (7 * A) (14 * B) (cx, cy - 1) ∈ M) :
    ∃ T ∈ (incidentUnitTriangles cx cy).image
      (Finset.image (trigS3Proj (7 * A) (14 * B))),
      T ∈ (toroidalTriangularGridGame (7 * A) (14 * B)).winningSets ∧ 3 ≤ (T ∩ M).card := by
  let _ := P
  let hexV : Finset (ℤ × ℤ) :=
    {(cx, cy), (cx + 1, cy), (cx - 1, cy), (cx, cy + 1), (cx + 1, cy - 1),
     (cx - 1, cy + 1), (cx, cy - 1)}
  let M' : Finset (ℤ × ℤ) := hexV.filter (fun p ↦ trigS3Proj (7 * A) (14 * B) p ∈ M)
  have hMem : ∀ p ∈ hexV, trigS3Proj (7 * A) (14 * B) p ∈ M → p ∈ M' := fun p hp hM' ↦
    Finset.mem_filter.mpr ⟨hp, hM'⟩
  have hCenter' : (cx, cy) ∈ M' := hMem _ (by simp [hexV]) hC
  have hGreen' : (cx + 1, cy) ∈ M' ∨ (cx - 1, cy) ∈ M' :=
    hG.elim (fun h ↦ Or.inl (hMem _ (by simp [hexV]) h))
      (fun h ↦ Or.inr (hMem _ (by simp [hexV]) h))
  have hOrange1' : (cx, cy + 1) ∈ M' ∨ (cx + 1, cy - 1) ∈ M' :=
    hO1.elim (fun h ↦ Or.inl (hMem _ (by simp [hexV]) h))
      (fun h ↦ Or.inr (hMem _ (by simp [hexV]) h))
  have hOrange2' : (cx - 1, cy + 1) ∈ M' ∨ (cx, cy - 1) ∈ M' :=
    hO2.elim (fun h ↦ Or.inl (hMem _ (by simp [hexV]) h))
      (fun h ↦ Or.inr (hMem _ (by simp [hexV]) h))
  obtain ⟨T₀, hT₀Inc, hT₀Card⟩ := hexagon_scores_s3_of_center cx cy M'
    hCenter' hGreen' hOrange1' hOrange2'
  have hInj : Set.InjOn (trigS3Proj (7 * A) (14 * B)) hexV := fun p hp q hq hEq ↦ by
    have hpB : cx - 1 ≤ p.1 ∧ p.1 ≤ cx + 1 ∧ cy - 1 ≤ p.2 ∧ p.2 ≤ cy + 1 := by
      simp only [hexV, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hqB : cx - 1 ≤ q.1 ∧ q.1 ≤ cx + 1 ∧ cy - 1 ≤ q.2 ∧ q.2 ≤ cy + 1 := by
      simp only [hexV, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [trigS3Proj, Prod.mk.injEq] at hEq
    have hx : p.1 = q.1 := by_contra fun hne ↦
      trigS3ZModAddIntNe (N := 7 * A) (x := 0) hne (by omega) (by simpa [zero_add] using hEq.1)
    have hy : p.2 = q.2 := by_contra fun hne ↦
      trigS3ZModAddIntNe (N := 14 * B) (x := 0) hne (by omega) (by simpa [zero_add] using hEq.2)
    exact Prod.ext hx hy
  have hT₀Sub : T₀ ⊆ hexV := fun p hp ↦ by
    simp only [incidentUnitTriangles_def, Finset.mem_insert, Finset.mem_singleton] at hT₀Inc
    rcases hT₀Inc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [mem_upTriangle, mem_downTriangle] at hp
        rcases hp with rfl | rfl | rfl <;> simp [hexV]
  have hSubM : (T₀ ∩ M').image (trigS3Proj (7 * A) (14 * B)) ⊆
      T₀.image (trigS3Proj (7 * A) (14 * B)) ∩ M := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpT, hpM'⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ hpT, (Finset.mem_filter.mp hpM').2⟩
  have hCard : 3 ≤ (T₀.image (trigS3Proj (7 * A) (14 * B)) ∩ M).card := by
    have hInj' : Set.InjOn (trigS3Proj (7 * A) (14 * B)) ↑(T₀ ∩ M') :=
      hInj.mono (Finset.coe_subset.mpr (Finset.inter_subset_left.trans hT₀Sub))
    calc 3 ≤ (T₀ ∩ M').card := hT₀Card
      _ = ((T₀ ∩ M').image (trigS3Proj (7 * A) (14 * B))).card :=
        (Finset.card_image_of_injOn hInj').symm
      _ ≤ (T₀.image (trigS3Proj (7 * A) (14 * B)) ∩ M).card := Finset.card_le_card hSubM
  have hWin : T₀.image (trigS3Proj (7 * A) (14 * B)) ∈
      (toroidalTriangularGridGame (7 * A) (14 * B)).winningSets :=
    torusIncident_mem_winningSets hA hB cx cy hT₀Inc
  exact ⟨T₀.image (trigS3Proj (7 * A) (14 * B)), Finset.mem_image_of_mem _ hT₀Inc, hWin, hCard⟩

private lemma phi7_up_down_disj {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {cx₁ cy₁ cx₂ cy₂ : ℤ} (hm1 : (cx₁ + 3 * cy₁) % 7 = 0) (hm2 : (cx₂ + 3 * cy₂) % 7 = 0)
    {T : Finset (ZMod (7 * A) × ZMod (14 * B))}
    (h1 : T ∈ (incidentUnitTriangles cx₁ cy₁).image (Finset.image (trigS3Proj (7 * A) (14 * B))))
    (h2 : T ∈ (incidentUnitTriangles cx₂ cy₂).image (Finset.image (trigS3Proj (7 * A) (14 * B)))) :
    (cx₁ : ZMod (7 * A)) = (cx₂ : ZMod (7 * A)) ∧
    (cy₁ : ZMod (14 * B)) = (cy₂ : ZMod (14 * B)) := by
  let phi7 : ZMod (7 * A) → ZMod (14 * B) → ZMod 7 := fun u v ↦
    ZMod.castHom ⟨A, by ring⟩ (ZMod 7) u + 3 * ZMod.castHom ⟨2 * B, by ring⟩ (ZMod 7) v
  have hPhi : ∀ a b : ℤ, phi7 (a : ZMod (7 * A)) (b : ZMod (14 * B)) = ((a + 3 * b : ℤ) : ZMod 7) :=
    fun a b ↦ by simp only [phi7, map_intCast]; push_cast; rfl
  have hZero : ∀ {cx cy : ℤ}, (cx + 3 * cy) % 7 = 0 →
      phi7 (cx : ZMod (7 * A)) (cy : ZMod (14 * B)) = 0 := fun h ↦ by
    rw [hPhi, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero h
  have hUp : ∀ x y : ℤ, (upTriangle x y).image (trigS3Proj (7 * A) (14 * B)) =
      torusUpTriangle (7 * A) (14 * B) x y := fun x y ↦ by
    simp [upTriangle_def, torusUpTriangle_def, trigS3Proj]
  have hDn : ∀ x y : ℤ, (downTriangle x y).image (trigS3Proj (7 * A) (14 * B)) =
      torusDownTriangle (7 * A) (14 * B) x y := fun x y ↦ by
    simp [downTriangle_def, torusDownTriangle_def, trigS3Proj]
  have hPhiShift : ∀ cx cy dx dy : ℤ, (cx + 3 * cy) % 7 = 0 →
      phi7 ((cx + dx : ℤ) : ZMod (7 * A)) ((cy + dy : ℤ) : ZMod (14 * B)) =
        ((dx + 3 * dy : ℤ) : ZMod 7) := fun cx cy dx dy hm ↦ by
    rw [hPhi, show cx + dx + 3 * (cy + dy) = (cx + 3 * cy) + (dx + 3 * dy) by ring,
      Int.cast_add, (by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.dvd_of_emod_eq_zero hm :
        ((cx + 3 * cy : ℤ) : ZMod 7) = 0), zero_add]
  have hSlot : ∀ {cx cy : ℤ}, (cx + 3 * cy) % 7 = 0 →
      T ∈ (incidentUnitTriangles cx cy).image (Finset.image (trigS3Proj (7 * A) (14 * B))) →
      (∃ u : ZMod (7 * A), ∃ v : ZMod (14 * B), T = torusUpTriangle (7 * A) (14 * B) u v ∧
        ((u = cx ∧ v = cy ∧ phi7 u v = (0 : ZMod 7)) ∨
         (u = cx - 1 ∧ v = cy ∧ phi7 u v = (6 : ZMod 7)) ∨
         (u = cx ∧ v = cy - 1 ∧ phi7 u v = (4 : ZMod 7)))) ∨
      (∃ u : ZMod (7 * A), ∃ v : ZMod (14 * B), T = torusDownTriangle (7 * A) (14 * B) u v ∧
        ((u = cx - 1 ∧ v = cy ∧ phi7 u v = (6 : ZMod 7)) ∨
         (u = cx ∧ v = cy - 1 ∧ phi7 u v = (4 : ZMod 7)) ∨
         (u = cx - 1 ∧ v = cy - 1 ∧ phi7 u v = (3 : ZMod 7)))) := by
    intro cx cy hm hT
    obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp hT
    simp only [incidentUnitTriangles_def, Finset.mem_insert, Finset.mem_singleton] at hT₀
    rcases hT₀ with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ⟨cx, cy, hUp cx cy, Or.inl ⟨rfl, rfl, hZero hm⟩⟩
    · refine Or.inl ⟨(cx - 1 : ℤ), cy, hUp (cx - 1) cy,
        Or.inr (Or.inl ⟨by push_cast; rfl, rfl, ?_⟩)⟩
      have h := hPhiShift cx cy (-1) 0 hm
      simp only [← sub_eq_add_neg, add_zero] at h; rw [h]; decide
    · refine Or.inl ⟨cx, (cy - 1 : ℤ), hUp cx (cy - 1),
        Or.inr (Or.inr ⟨rfl, by push_cast; rfl, ?_⟩)⟩
      have h := hPhiShift cx cy 0 (-1) hm
      simp only [← sub_eq_add_neg, add_zero] at h; rw [h]; decide
    · refine Or.inr ⟨(cx - 1 : ℤ), cy, hDn (cx - 1) cy, Or.inl ⟨by push_cast; rfl, rfl, ?_⟩⟩
      have h := hPhiShift cx cy (-1) 0 hm
      simp only [← sub_eq_add_neg, add_zero] at h; rw [h]; decide
    · refine Or.inr ⟨cx, (cy - 1 : ℤ), hDn cx (cy - 1),
        Or.inr (Or.inl ⟨rfl, by push_cast; rfl, ?_⟩)⟩
      have h := hPhiShift cx cy 0 (-1) hm
      simp only [← sub_eq_add_neg, add_zero] at h; rw [h]; decide
    · refine Or.inr ⟨(cx - 1 : ℤ), (cy - 1 : ℤ), hDn (cx - 1) (cy - 1),
        Or.inr (Or.inr ⟨by push_cast; rfl, by push_cast; rfl, ?_⟩)⟩
      have h := hPhiShift cx cy (-1) (-1) hm
      simp only [← sub_eq_add_neg] at h; rw [h]; decide
  have hNe06 : (0 : ZMod 7) ≠ 6 := by decide
  have hNe04 : (0 : ZMod 7) ≠ 4 := by decide
  have hNe64 : (6 : ZMod 7) ≠ 4 := by decide
  have hNe63 : (6 : ZMod 7) ≠ 3 := by decide
  have hNe43 : (4 : ZMod 7) ≠ 3 := by decide
  rcases hSlot hm1 h1 with ⟨u₁, v₁, rfl, hs₁⟩ | ⟨u₁, v₁, rfl, hs₁⟩ <;>
    rcases hSlot hm2 h2 with ⟨u₂, v₂, hEq, hs₂⟩ | ⟨u₂, v₂, hEq, hs₂⟩
  · obtain ⟨rfl, rfl⟩ := (torusUpTriangle_inj (by omega) (by omega)).mp hEq
    rcases hs₁ with ⟨rfl, rfl, hP₁⟩ | ⟨rfl, rfl, hP₁⟩ | ⟨rfl, rfl, hP₁⟩ <;>
      rcases hs₂ with ⟨hx, hy, hP₂⟩ | ⟨hx, hy, hP₂⟩ | ⟨hx, hy, hP₂⟩
    · exact ⟨hx, hy⟩
    · exact absurd (hP₁.symm.trans hP₂) hNe06
    · exact absurd (hP₁.symm.trans hP₂) hNe04
    · exact absurd (hP₂.symm.trans hP₁) hNe06
    · exact ⟨sub_left_inj.mp hx, hy⟩
    · exact absurd (hP₁.symm.trans hP₂) hNe64
    · exact absurd (hP₂.symm.trans hP₁) hNe04
    · exact absurd (hP₂.symm.trans hP₁) hNe64
    · exact ⟨hx, sub_left_inj.mp hy⟩
  · exact absurd hEq (torusUpTriangle_ne_torusDownTriangle (by omega) (by omega) _ _ _ _)
  · exact absurd hEq.symm (torusUpTriangle_ne_torusDownTriangle (by omega) (by omega) _ _ _ _)
  · obtain ⟨rfl, rfl⟩ := (torusDownTriangle_inj (by omega) (by omega)).mp hEq
    rcases hs₁ with ⟨rfl, rfl, hP₁⟩ | ⟨rfl, rfl, hP₁⟩ | ⟨rfl, rfl, hP₁⟩ <;>
      rcases hs₂ with ⟨hx, hy, hP₂⟩ | ⟨hx, hy, hP₂⟩ | ⟨hx, hy, hP₂⟩
    · exact ⟨sub_left_inj.mp hx, hy⟩
    · exact absurd (hP₁.symm.trans hP₂) hNe64
    · exact absurd (hP₁.symm.trans hP₂) hNe63
    · exact absurd (hP₂.symm.trans hP₁) hNe64
    · exact ⟨hx, sub_left_inj.mp hy⟩
    · exact absurd (hP₁.symm.trans hP₂) hNe43
    · exact absurd (hP₂.symm.trans hP₁) hNe63
    · exact absurd (hP₂.symm.trans hP₁) hNe43
    · exact ⟨sub_left_inj.mp hx, sub_left_inj.mp hy⟩

private lemma planar_inc_disj {cx₁ cy₁ cx₂ cy₂ : ℤ}
    (hm1 : (cx₁ + 3 * cy₁) % 7 = 0) (hm2 : (cx₂ + 3 * cy₂) % 7 = 0)
    (hNe : (cx₁, cy₁) ≠ (cx₂, cy₂)) :
    Disjoint (incidentUnitTriangles cx₁ cy₁) (incidentUnitTriangles cx₂ cy₂) := by
  rw [Finset.disjoint_left]
  intro T h1 h2
  apply hNe
  simp only [incidentUnitTriangles_def, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h | h | h <;>
    simp only [upTriangle_eq_upTriangle_iff, downTriangle_eq_downTriangle_iff,
      upTriangle_eq_downTriangle_iff, downTriangle_eq_upTriangle_iff] at h <;>
    exact Prod.ext (by omega) (by omega)

/-! ### 4. Section 3.3, Theorem 5 on the Toroidal Triangular Grid -/

/-- **Section 3.3, Theorem 5 on Toroidal Triangular Grid**:
on `toroidalTriangularGridGame (7 * A) (14 * B)` ($A, B \ge 1$) with $n = 196 A B$ unit triangles,
$n \le 28 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$ and
$n / 28 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$ with zero boundary error. -/
theorem thm_Maker_s3_torus (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (toroidalTriangularGridGame (7 * A) (14 * B)).numWinningSets ≤
      28 * (toroidalTriangularGridGame (7 * A) (14 * B)).pairingScore 3 ∧
    ((toroidalTriangularGridGame (7 * A) (14 * B)).numWinningSets : ℝ) / 28 ≤
      ((toroidalTriangularGridGame (7 * A) (14 * B)).pairingScore 3 : ℝ) := by
  let G := toroidalTriangularGridGame (7 * A) (14 * B)
  let P := torusS3InvPairing (7 * A) (14 * B) (by omega) (by omega)
    (torusTrigS3Inv A B) (torusTrigS3Inv_invol hA hB)
  let cxOf : ℕ × ℕ → ℤ := fun q ↦ 7 * (q.1 : ℤ) + (7 - (3 * (2 * (q.2 : ℤ))) % 7) % 7
  let cyOf : ℕ × ℕ → ℤ := fun q ↦ 2 * (q.2 : ℤ)
  have hMod1 : ∀ q : ℕ × ℕ, (cxOf q + 3 * cyOf q) % 7 = 0 := fun q ↦ by
    dsimp only [cxOf, cyOf]; omega
  have hMod2 : ∀ q : ℕ × ℕ, ((cxOf q + 3) + 3 * (cyOf q - 1)) % 7 = 0 := fun q ↦ by
    dsimp only [cxOf, cyOf]; omega
  have hEven1 : ∀ q : ℕ × ℕ, cyOf q % 2 = 0 := fun q ↦ by dsimp only [cyOf]; omega
  let W : ℕ × ℕ → Finset (Finset (ZMod (7 * A) × ZMod (14 * B))) := fun q ↦
    (incidentUnitTriangles (cxOf q) (cyOf q) ∪
      incidentUnitTriangles (cxOf q + 3) (cyOf q - 1)).image
      (Finset.image (trigS3Proj (7 * A) (14 * B)))
  let I : Finset (ℕ × ℕ) := Finset.range A ×ˢ Finset.range (7 * B)
  have hWin : ∀ q ∈ I, W q ⊆ G.winningSets := fun q _ T hT ↦ by
    obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp hT
    rcases Finset.mem_union.mp hT₀ with hT₀ | hT₀
    · exact torusIncident_mem_winningSets hA hB (cxOf q) (cyOf q) hT₀
    · exact torusIncident_mem_winningSets hA hB (cxOf q + 3) (cyOf q - 1) hT₀
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := by
    rintro ⟨a₁, b₁⟩ hq1 ⟨a₂, b₂⟩ hq2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT1 hT2
    apply hne
    simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hq1 hq2
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨T₂, hT₂, hEq⟩ := Finset.mem_image.mp hT2
    have hPair : ∀ cx₁ cy₁ cx₂ cy₂ : ℤ,
        (cx₁ + 3 * cy₁) % 7 = 0 → (cx₂ + 3 * cy₂) % 7 = 0 →
        T₁ ∈ incidentUnitTriangles cx₁ cy₁ → T₂ ∈ incidentUnitTriangles cx₂ cy₂ →
        (cx₁ : ZMod (7 * A)) = (cx₂ : ZMod (7 * A)) ∧
        (cy₁ : ZMod (14 * B)) = (cy₂ : ZMod (14 * B)) := fun cx₁ cy₁ cx₂ cy₂ hm1 hm2 h1 h2 ↦
      phi7_up_down_disj hA hB hm1 hm2 (Finset.mem_image_of_mem _ h1)
        (hEq ▸ Finset.mem_image_of_mem _ h2)
    let pi2 : ZMod (14 * B) →+* ZMod 2 := ZMod.castHom ⟨7 * B, by ring⟩ (ZMod 2)
    have hPi2Even : ∀ z : ℤ, z % 2 = 0 → pi2 (z : ZMod (14 * B)) = 0 := fun z hz ↦ by
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_of_emod_eq_zero hz
    have hPi2Odd : ∀ z : ℤ, z % 2 = 1 → pi2 (z : ZMod (14 * B)) = 1 := fun z hz ↦ by
      rw [map_intCast, show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by simp,
        ZMod.intCast_eq_intCast_iff, Int.ModEq]
      omega
    have hSolveX : ∀ (a₁ b₁ a₂ b₂ : ℕ) (k₁ k₂ : ℤ),
        a₁ < A → a₂ < A → b₁ = b₂ → (7 * (a₁ : ℤ) + k₁ : ℤ) % 7 = (7 * (a₂ : ℤ) + k₂ : ℤ) % 7 →
        0 ≤ k₁ → k₁ < 7 → 0 ≤ k₂ → k₂ < 7 →
        ((7 * (a₁ : ℤ) + k₁ : ℤ) : ZMod (7 * A)) = ((7 * (a₂ : ℤ) + k₂ : ℤ) : ZMod (7 * A)) →
        a₁ = a₂ := fun a₁ b₁ a₂ b₂ k₁ k₂ ha1 ha2 _ hkMod hk10 hk17 hk20 hk27 hEqX ↦ by
      have hkEq : k₁ = k₂ := by omega
      subst hkEq
      have hSub : ((7 * a₁ : ℕ) : ZMod (7 * A)) = ((7 * a₂ : ℕ) : ZMod (7 * A)) := by
        have h' := congrArg (· - (k₁ : ZMod (7 * A))) hEqX
        push_cast at h' ⊢
        simpa [add_sub_cancel_right] using h'
      have := nat_lt_zmod_eq_s3 (N := 7 * A) (by omega) (by omega) hSub
      omega
    rcases Finset.mem_union.mp hT₁ with hT₁a | hT₁b <;>
      rcases Finset.mem_union.mp hT₂ with hT₂a | hT₂b
    · obtain ⟨hX, hY⟩ := hPair _ _ _ _ (hMod1 (a₁, b₁)) (hMod1 (a₂, b₂)) hT₁a hT₂a
      have hbEq : b₁ = b₂ := by
        have h' : ((2 * b₁ : ℕ) : ZMod (14 * B)) = ((2 * b₂ : ℕ) : ZMod (14 * B)) := by
          simpa [cyOf] using hY
        have := nat_lt_zmod_eq_s3 (N := 14 * B) (by omega) (by omega) h'
        omega
      have haEq := hSolveX a₁ b₁ a₂ b₂ _ _ hq1.1 hq2.1 hbEq
        (by subst hbEq; dsimp only [cxOf]; omega)
        (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
        (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)) hX
      exact Prod.ext haEq hbEq
    · obtain ⟨_, hY⟩ := hPair _ _ _ _ (hMod1 (a₁, b₁)) (hMod2 (a₂, b₂)) hT₁a hT₂b
      have h0 := congrArg pi2 hY
      rw [hPi2Even _ (hEven1 (a₁, b₁)), hPi2Odd _ (by dsimp only [cyOf]; omega)] at h0
      exact absurd h0 (by decide)
    · obtain ⟨_, hY⟩ := hPair _ _ _ _ (hMod2 (a₁, b₁)) (hMod1 (a₂, b₂)) hT₁b hT₂a
      have h0 := congrArg pi2 hY
      rw [hPi2Odd _ (by dsimp only [cyOf]; omega), hPi2Even _ (hEven1 (a₂, b₂))] at h0
      exact absurd h0 (by decide)
    · obtain ⟨hX, hY⟩ := hPair _ _ _ _ (hMod2 (a₁, b₁)) (hMod2 (a₂, b₂)) hT₁b hT₂b
      have hY' := congrArg (· + 1) hY
      have hbEq : b₁ = b₂ := by
        have h' : ((2 * b₁ : ℕ) : ZMod (14 * B)) = ((2 * b₂ : ℕ) : ZMod (14 * B)) := by
          dsimp only [cyOf] at hY'
          push_cast at hY' ⊢
          simpa [sub_add_cancel] using hY'
        have := nat_lt_zmod_eq_s3 (N := 14 * B) (by omega) (by omega) h'
        omega
      have hX'' : ((cxOf (a₁, b₁) : ℤ) : ZMod (7 * A)) =
          ((cxOf (a₂, b₂) : ℤ) : ZMod (7 * A)) := by
        have hX' := congrArg (· - 3) hX
        push_cast at hX' ⊢
        simpa [add_sub_cancel_right] using hX'
      have haEq := hSolveX a₁ b₁ a₂ b₂
        ((7 - (3 * (2 * (b₁ : ℤ))) % 7) % 7) ((7 - (3 * (2 * (b₂ : ℤ))) % 7) % 7)
        hq1.1 hq2.1 hbEq
        (by subst hbEq; omega)
        (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
        (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)) hX''
      exact Prod.ext haEq hbEq
  have hBlock : ∀ q ∈ I, ∀ M : Finset (ZMod (7 * A) × ZMod (14 * B)), P.IsTransversal M →
      1 ≤ ((W q).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := fun q _ M hM ↦ by
    have hPairProj : ∀ u v : ℤ × ℤ, trigS3Inv u = v →
        ({trigS3Proj (7 * A) (14 * B) u, trigS3Proj (7 * A) (14 * B) v} :
          Finset (ZMod (7 * A) × ZMod (14 * B))) ∈ P.pairs := fun u v hEq ↦
      mem_torusS3InvPairing_pairs (by omega) (by omega) (torusTrigS3Inv_invol hA hB)
        (by rw [torusTrigS3Inv_proj, hEq])
    obtain ⟨hpC, hpG1, hpO1a, hpO1b, hpG2, hpO2a, hpO2b⟩ :=
      trigS3Inv_hex_pairs (hMod1 q) (hEven1 q)
    rcases trigS3_mem_or_mem_of_isTransversal hM (hPairProj _ _ hpC) with hC1 | hC2
    · obtain ⟨T, hTInc, _, hTCard⟩ := torusHex_scores_s3_of_center hA hB P (cxOf q) (cyOf q) hC1
        (trigS3_mem_or_mem_of_isTransversal hM (hPairProj _ _ hpG1))
        (trigS3_mem_or_mem_of_isTransversal hM (hPairProj _ _ hpO1a))
        (trigS3_mem_or_mem_of_isTransversal hM (hPairProj _ _ hpO1b))
      refine Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨?_, hTCard⟩⟩
      obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp hTInc
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hT₀)
    · obtain ⟨T, hTInc, _, hTCard⟩ :=
        torusHex_scores_s3_of_center hA hB P (cxOf q + 3) (cyOf q - 1) hC2
          (trigS3_mem_or_mem_of_isTransversal hM (hPairProj _ _ hpG2))
          (trigS3_mem_or_mem_of_isTransversal hM (hPairProj _ _ hpO2a))
          (trigS3_mem_or_mem_of_isTransversal hM (hPairProj _ _ hpO2b))
      refine Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨?_, hTCard⟩⟩
      obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp hTInc
      exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ hT₀)
  have hScore := G.le_pairingScore_of_disjoint_winningSetBlocks P I W 3 (fun _ ↦ 1)
    hWin hWinDisj hBlock
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hScore
  have hICard : I.card = 7 * (A * B) := by
    simp only [I, Finset.card_product, Finset.card_range]; ring
  have hNum : G.numWinningSets = 196 * (A * B) := by
    change (toroidalTriangularGridGame (7 * A) (14 * B)).numWinningSets = 196 * (A * B)
    rw [toroidalTriangularGridGame_numWinningSets (by omega) (by omega)]; ring
  have hNat : G.numWinningSets ≤ 28 * G.pairingScore 3 := by
    rw [hICard] at hScore; omega
  refine ⟨hNat, ?_⟩
  have hReal : (G.numWinningSets : ℝ) ≤ 28 * (G.pairingScore 3 : ℝ) := by exact_mod_cast hNat
  linarith

/-- **Section 3.3, Theorem 5 Dual Upper Bound on Torus**:
on `toroidalTriangularGridGame (7 * A) (14 * B)` ($A, B \ge 1$), Observation 1 duality gives
$28 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27 n$ and
$\mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27 n / 28$. -/
theorem thm_Maker_s1_upper_torus (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    28 * (toroidalTriangularGridGame (7 * A) (14 * B)).score 1 ≤
      27 * (toroidalTriangularGridGame (7 * A) (14 * B)).numWinningSets ∧
    ((toroidalTriangularGridGame (7 * A) (14 * B)).score 1 : ℝ) ≤
      27 * ((toroidalTriangularGridGame (7 * A) (14 * B)).numWinningSets : ℝ) / 28 := by
  let G := toroidalTriangularGridGame (7 * A) (14 * B)
  have hUnif : G.IsUniform 3 := toroidalTriangularGridGame_isUniform (by omega) (by omega)
  have hDual : G.score 1 + G.scoreBreakerFirst 3 = G.numWinningSets := by
    simpa using G.obs_one_exact_duality hUnif (s := 1) (by omega)
  have hBF : G.pairingScore 3 ≤ G.scoreBreakerFirst 3 := G.pairingScore_le_scoreBreakerFirst 3
  have hS3 : G.numWinningSets ≤ 28 * G.pairingScore 3 := (thm_Maker_s3_torus A B hA hB).1
  have hNat : 28 * G.score 1 ≤ 27 * G.numWinningSets := by omega
  refine ⟨hNat, ?_⟩
  have hReal : 28 * (G.score 1 : ℝ) ≤ 27 * (G.numWinningSets : ℝ) := by exact_mod_cast hNat
  linarith

/-! ### 5. Section 3.3, Theorem 5 on Finite Planar Triangular Grids -/

/-- **Section 3.3, Theorem 5 on Finite Planar Triangular Grids**:
for all $R, C \in \mathbb{N}$,
$|\mathcal{F}| \le 28 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 3) + 20 (R + C)$. -/
theorem thm_Maker_s3_planar (R C : ℕ) :
    (triangularGridGame R C).numWinningSets ≤
      28 * (triangularGridGame R C).pairingScore 3 + 20 * (R + C) := by
  rw [triangularGridGame_numWinningSets]
  by_cases hRC : R < 10 ∨ C < 2
  · rcases hRC with hR | hC <;> nlinarith
  push Not at hRC
  obtain ⟨hR10, hC2⟩ := hRC
  let P := planarS3InvPairing R C trigS3Inv trigS3Inv_invol
  let q := (R - 4) / 7
  let p := (C - 1) / 2
  let I : Finset (ℕ × ℕ) := Finset.range q ×ˢ Finset.range p
  let cxOf : ℕ × ℕ → ℤ := fun z ↦
    7 * (z.1 : ℤ) + 1 + (7 - (1 + 3 * (2 * (z.2 : ℤ) + 2)) % 7) % 7
  let cyOf : ℕ × ℕ → ℤ := fun z ↦ 2 * (z.2 : ℤ) + 2
  have hBounds : ∀ z ∈ I, 1 ≤ cxOf z ∧ cxOf z ≤ (R : ℤ) - 4 ∧
      2 ≤ cyOf z ∧ cyOf z ≤ (C : ℤ) - 1 := fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
    rw [Finset.mem_range] at hz1 hz2
    have hqLe : 7 * q ≤ R - 4 := Nat.mul_div_le (R - 4) 7
    have hpLe : 2 * p ≤ C - 1 := Nat.mul_div_le (C - 1) 2
    dsimp only [cxOf, cyOf]
    omega
  have hMod1 : ∀ z : ℕ × ℕ, (cxOf z + 3 * cyOf z) % 7 = 0 := fun z ↦ by
    dsimp only [cxOf, cyOf]; omega
  have hMod2 : ∀ z : ℕ × ℕ, ((cxOf z + 3) + 3 * (cyOf z - 1)) % 7 = 0 := fun z ↦ by
    dsimp only [cxOf, cyOf]; omega
  have hEven1 : ∀ z : ℕ × ℕ, cyOf z % 2 = 0 := fun z ↦ by dsimp only [cyOf]; omega
  let W : ℕ × ℕ → Finset (Finset (ℤ × ℤ)) := fun z ↦
    incidentUnitTriangles (cxOf z) (cyOf z) ∪ incidentUnitTriangles (cxOf z + 3) (cyOf z - 1)
  have hIncWin : ∀ cx cy : ℤ, 1 ≤ cx → cx ≤ (R : ℤ) - 1 → 1 ≤ cy → cy ≤ (C : ℤ) - 1 →
      incidentUnitTriangles cx cy ⊆ (triangularGridGame R C).winningSets := by
    intro cx cy hx1 hxR hy1 hyC T hT
    simp only [incidentUnitTriangles_def, Finset.mem_insert, Finset.mem_singleton] at hT
    have hUp : ∀ u v : ℤ, 0 ≤ u → u < R → 0 ≤ v → v < C →
        upTriangle u v ∈ (triangularGridGame R C).winningSets := fun u v hu0 huR hv0 hvC ↦ by
      rw [← Int.toNat_of_nonneg hu0, ← Int.toNat_of_nonneg hv0]
      exact upTriangle_mem_trigGame (by omega) (by omega)
    have hDn : ∀ u v : ℤ, 0 ≤ u → u < R → 0 ≤ v → v < C →
        downTriangle u v ∈ (triangularGridGame R C).winningSets := fun u v hu0 huR hv0 hvC ↦ by
      rw [← Int.toNat_of_nonneg hu0, ← Int.toNat_of_nonneg hv0]
      exact downTriangle_mem_trigGame (by omega) (by omega)
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hUp cx cy (by omega) (by omega) (by omega) (by omega)
    · exact hUp (cx - 1) cy (by omega) (by omega) (by omega) (by omega)
    · exact hUp cx (cy - 1) (by omega) (by omega) (by omega) (by omega)
    · exact hDn (cx - 1) cy (by omega) (by omega) (by omega) (by omega)
    · exact hDn cx (cy - 1) (by omega) (by omega) (by omega) (by omega)
    · exact hDn (cx - 1) (cy - 1) (by omega) (by omega) (by omega) (by omega)
  have hWin : ∀ z ∈ I, W z ⊆ (triangularGridGame R C).winningSets := fun z hz ↦ by
    obtain ⟨hx1, hxR, hy2, hyC⟩ := hBounds z hz
    exact Finset.union_subset
      (hIncWin (cxOf z) (cyOf z) (by omega) (by omega) (by omega) (by omega))
      (hIncWin (cxOf z + 3) (cyOf z - 1) (by omega) (by omega) (by omega) (by omega))
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    rw [Function.onFun]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact planar_inc_disj (hMod1 (i₁, j₁)) (hMod1 (i₂, j₂)) fun hEq ↦ by
        simp only [Prod.mk.injEq, cxOf, cyOf] at hEq
        have hj : j₁ = j₂ := by omega
        subst hj
        exact hne (Prod.ext (by omega) rfl)
    · exact planar_inc_disj (hMod1 (i₁, j₁)) (hMod2 (i₂, j₂)) fun hEq ↦ by
        simp only [Prod.mk.injEq, cyOf] at hEq
        omega
    · exact planar_inc_disj (hMod2 (i₁, j₁)) (hMod1 (i₂, j₂)) fun hEq ↦ by
        simp only [Prod.mk.injEq, cyOf] at hEq
        omega
    · exact planar_inc_disj (hMod2 (i₁, j₁)) (hMod2 (i₂, j₂)) fun hEq ↦ by
        simp only [Prod.mk.injEq, cxOf, cyOf] at hEq
        have hj : j₁ = j₂ := by omega
        subst hj
        exact hne (Prod.ext (by omega) rfl)
  have hBlock : ∀ z ∈ I, ∀ M : Finset (ℤ × ℤ), P.IsTransversal M →
      1 ≤ ((W z).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := fun z hz M hM ↦ by
    obtain ⟨hx1, hxR, hy2, hyC⟩ := hBounds z hz
    have hPair : ∀ u v : ℤ × ℤ, trigS3Inv u = v →
        cxOf z - 1 ≤ u.1 → u.1 ≤ cxOf z + 4 → cyOf z - 2 ≤ u.2 → u.2 ≤ cyOf z + 1 →
        cxOf z - 1 ≤ v.1 → v.1 ≤ cxOf z + 4 → cyOf z - 2 ≤ v.2 → v.2 ≤ cyOf z + 1 →
        ({u, v} : Finset (ℤ × ℤ)) ∈ P.pairs := fun ⟨ux, uy⟩ ⟨vx, vy⟩ hEq _ _ _ _ _ _ _ _ ↦
      mem_planarS3InvPairing_pairs trigS3Inv_invol hEq (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hpC, hpG1, hpO1a, hpO1b, hpG2, hpO2a, hpO2b⟩ :=
      trigS3Inv_hex_pairs (hMod1 z) (hEven1 z)
    rcases trigS3_mem_or_mem_of_isTransversal hM
        (hPair _ _ hpC (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)) with hC1 | hC2
    · obtain ⟨T, hTInc, hTCard⟩ := hexagon_scores_s3_of_center (cxOf z) (cyOf z) M hC1
        (trigS3_mem_or_mem_of_isTransversal hM (hPair _ _ hpG1 (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
        (trigS3_mem_or_mem_of_isTransversal hM (hPair _ _ hpO1a (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
        (trigS3_mem_or_mem_of_isTransversal hM (hPair _ _ hpO1b (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
      exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hTInc, hTCard⟩⟩
    · obtain ⟨T, hTInc, hTCard⟩ := hexagon_scores_s3_of_center (cxOf z + 3) (cyOf z - 1) M hC2
        (trigS3_mem_or_mem_of_isTransversal hM (hPair _ _ hpG2 (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
        (trigS3_mem_or_mem_of_isTransversal hM (hPair _ _ hpO2a (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
        (trigS3_mem_or_mem_of_isTransversal hM (hPair _ _ hpO2b (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
      exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hTInc, hTCard⟩⟩
  have hScore := (triangularGridGame R C).le_pairingScore_of_disjoint_winningSetBlocks
    P I W 3 (fun _ ↦ 1) hWin hWinDisj hBlock
  rw [Finset.sum_const, smul_eq_mul, mul_one,
    show I.card = q * p by simp [I, Finset.card_product]] at hScore
  have hqDiv : 7 * q + (R - 4) % 7 = R - 4 := Nat.div_add_mod (R - 4) 7
  have hqMod : (R - 4) % 7 < 7 := Nat.mod_lt _ (by omega)
  have hpDiv : 2 * p + (C - 1) % 2 = C - 1 := Nat.div_add_mod (C - 1) 2
  have hpMod : (C - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hRLe : R ≤ 7 * q + 10 := by omega
  have hCLe : C ≤ 2 * p + 2 := by omega
  nlinarith

/-- **Section 3.3, Theorem 5 Asymptotic Form on Planar Grids**:
for every $\varepsilon > 0$, $(1/28 - \varepsilon) n \le \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$
for all sufficiently large $R, C$. -/
theorem thm_Maker_s3_planar_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (1 / 28 - ε) * ((triangularGridGame R C).numWinningSets : ℝ) ≤
        ((triangularGridGame R C).pairingScore 3 : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hRC⟩ := trigS3_asymptotic_rc_le (b := 28) (K := 20) (by omega) hε
  refine ⟨N₀, fun R C hR hC ↦ le_of_mul_le_mul_right ?_ (by norm_num : (0 : ℝ) < 28)⟩
  have hCast : ((triangularGridGame R C).numWinningSets : ℝ) ≤
      28 * ((triangularGridGame R C).pairingScore 3 : ℝ) + 20 * ((R : ℝ) + (C : ℝ)) := by
    exact_mod_cast thm_Maker_s3_planar R C
  have hRC' := hRC R C hR hC
  norm_num at hRC'
  have hDistr : (1 / 28 - ε) * ((triangularGridGame R C).numWinningSets : ℝ) * 28 =
      ((triangularGridGame R C).numWinningSets : ℝ) -
        28 * ε * ((triangularGridGame R C).numWinningSets : ℝ) := by ring
  rw [hDistr]
  linarith

/-- **Section 3.3, Theorem 5 Dual Upper Bound on Planar Grids**:
for all $R, C \in \mathbb{N}$,
$28 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27 \cdot |\mathcal{F}| + 20 (R + C)$. -/
theorem thm_Maker_s1_upper_planar (R C : ℕ) :
    28 * (triangularGridGame R C).score 1 ≤
      27 * (triangularGridGame R C).numWinningSets + 20 * (R + C) := by
  have hUnif : (triangularGridGame R C).IsUniform 3 := triangularGridGame_isUniform R C
  have hDual : (triangularGridGame R C).score 1 +
      (triangularGridGame R C).scoreBreakerFirst 3 = (triangularGridGame R C).numWinningSets := by
    simpa using (triangularGridGame R C).obs_one_exact_duality hUnif (s := 1) (by omega)
  have hBF : (triangularGridGame R C).pairingScore 3 ≤
      (triangularGridGame R C).scoreBreakerFirst 3 :=
    (triangularGridGame R C).pairingScore_le_scoreBreakerFirst 3
  have hS3 := thm_Maker_s3_planar R C
  omega

/-- **Section 3.3, Theorem 5 Dual Asymptotic Form on Planar Grids**:
for every $\varepsilon > 0$, $\mathrm{SC}(\mathcal{G}_\triangle, 1) \le (27 / 28 + \varepsilon) n$
for all sufficiently large $R, C$. -/
theorem thm_Maker_s1_upper_planar_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      ((triangularGridGame R C).score 1 : ℝ) ≤
        (27 / 28 + ε) * ((triangularGridGame R C).numWinningSets : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hRC⟩ := trigS3_asymptotic_rc_le (b := 28) (K := 20) (by omega) hε
  refine ⟨N₀, fun R C hR hC ↦ le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 28)⟩
  have hCast : 28 * ((triangularGridGame R C).score 1 : ℝ) ≤
      27 * ((triangularGridGame R C).numWinningSets : ℝ) + 20 * ((R : ℝ) + (C : ℝ)) := by
    exact_mod_cast thm_Maker_s1_upper_planar R C
  have hRC' := hRC R C hR hC
  norm_num at hRC'
  have hDistr : 28 * ((27 / 28 + ε) * ((triangularGridGame R C).numWinningSets : ℝ)) =
      27 * ((triangularGridGame R C).numWinningSets : ℝ) +
        28 * ε * ((triangularGridGame R C).numWinningSets : ℝ) := by ring
  rw [hDistr]
  linarith

end Papers.arxiv_2603_05007
