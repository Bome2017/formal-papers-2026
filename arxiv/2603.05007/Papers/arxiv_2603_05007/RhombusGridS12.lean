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
public import Papers.arxiv_2603_05007.RhombusGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rhombus Grid $s$-of-$4$ Games: Section 5.1 (Theorem 11)

This module formalizes Section 5.1 (`\label{sec:rhombus}`, Theorem 11) of Duchêne, Gledel, and
Stojaković (*"Positional $s$-of-$k$ games"*, `arXiv:2603.05007v1`) on both toroidal rhombus grids
`toroidalRhombusGridGame` (exact bounds with zero boundary error) and finite planar rhombus grids
`rhombusGridGame` (explicit $O(R + C)$ linear error bounds and asymptotic $o(n)$ forms);
Section 5.2 (`s = 2`, Theorem 12) is formalized in `Papers.arxiv_2603_05007.RhombusGridS2`.

- **Section 5.1 (`s = 1`, Theorem 11)**:
  - Global involution `rhomS1Inv` on `ℤ × ℤ` and `torusRhomS1Inv` on `ZMod (2 * A) × ZMod (6 * B)`
    (`A ≥ 2, B ≥ 1`, Figure 11), decomposing all winning sets into internal-pair rhombi ($13/18$),
    vertex-disjoint central rhombi ($1/18$, at most half missed via Figure 12a), and disjoint
    $4$-rhombus corner configurations ($2/9$, at most one of four missed via Figure 12b), proving
    $11n / 12 \le \mathrm{SC}_2(\mathcal{G}_\lozenge, 1)$ (`thm_rhom_pairing_s1_torus`,
    `thm_rhom_pairing_s1_planar`, `thm_rhom_pairing_s1_planar_asymp`).

## Source correspondence

- `main_journal.tex`, Section 5.1 (lines 598–641), Theorem 11, Figures 11–12.

## Formalization Notes

None in this module (the $q = 5$ codegree erratum is documented in `RhombusGrid.lean`).
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### 1. Shared Toroidal Projection, Orientation Dispatch, and Counting Helpers -/

private def torusProj (R C : ℕ) (p : ℤ × ℤ) : ZMod R × ZMod C :=
  ((p.1 : ZMod R), (p.2 : ZMod C))

private lemma zmod_intCast_val {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    ((a : ZMod N).val : ℤ) = a % (N : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  have hnn : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a (by omega)
  have hlt : (a % (N : ℤ)).toNat < N := by
    have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < N); omega
  have hCst : (((a % (N : ℤ)).toNat : ℕ) : ZMod N) = (a : ZMod N) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; exact ZMod.intCast_mod a N
  rw [← hCst, ZMod.val_natCast_of_lt hlt]; exact Int.toNat_of_nonneg hnn

private lemma torusProj_surj {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (v : ZMod R × ZMod C) :
    ∃ p : ℤ × ℤ, torusProj R C p = v := by
  have : NeZero R := ⟨by omega⟩; have : NeZero C := ⟨by omega⟩
  exact ⟨(v.1.val, v.2.val), by ext <;> simp [torusProj]⟩

private lemma zmod_natCast_inj {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have : NeZero N := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma zmod_nat_sub_cast_ne_zero {N : ℕ} {a b : ℤ} (hab : a ≠ b)
    (hLt : (a - b).natAbs < N) : (a : ZMod N) ≠ (b : ZMod N) := by
  simpa [zero_add] using zmod_add_int_ne (N := N) (x := 0) hab hLt

private lemma card_parityPairs (A B o₁ o₂ : ℕ) :
    ((Finset.range A ×ˢ Finset.range B).biUnion (fun q ↦
      ({(2 * (q.1 + 1), 2 * (q.2 + 1) + o₁),
        (2 * (q.1 + 1) + 1, 2 * (q.2 + 1) + o₂)} : Finset (ℕ × ℕ)))).card =
      2 * (A * B) := by
  rw [Finset.card_biUnion (fun ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨px, py⟩ h1 h2; apply hne
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact Prod.ext (by omega) (by omega)),
    Finset.sum_congr rfl (fun q _ ↦ Finset.card_pair (by simp [Prod.mk.injEq])),
    Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_range, Finset.card_range]
  ring

private def rhomByDir (d : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  if d = 0 then rhombusDir1 x y else if d = 1 then rhombusDir2 x y else rhombusDir3 x y

private def torusRhomByDir (R C d : ℕ) (x : ZMod R) (y : ZMod C) :
    Finset (ZMod R × ZMod C) :=
  if d = 0 then torusRhom1 R C x y else if d = 1 then torusRhom2 R C x y else torusRhom3 R C x y

private lemma rhomByDir_inj {d₁ d₂ : ℕ} (hd1 : d₁ < 3) (hd2 : d₂ < 3) {x₁ y₁ x₂ y₂ : ℤ} :
    rhomByDir d₁ x₁ y₁ = rhomByDir d₂ x₂ y₂ ↔ d₁ = d₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hx, hy⟩ ↦ by rw [hd, hx, hy]⟩
  have h1 : d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 := by omega
  have h2 : d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    simp only [rhomByDir, Nat.reduceEqDiff, ↓reduceIte] at h
  · exact ⟨rfl, rhombusDir1_inj.mp h⟩
  · exact absurd h (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · exact absurd h (rhombusDir1_ne_rhombusDir3 _ _ _ _)
  · exact absurd h.symm (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · exact ⟨rfl, rhombusDir2_inj.mp h⟩
  · exact absurd h (rhombusDir2_ne_rhombusDir3 _ _ _ _)
  · exact absurd h.symm (rhombusDir1_ne_rhombusDir3 _ _ _ _)
  · exact absurd h.symm (rhombusDir2_ne_rhombusDir3 _ _ _ _)
  · exact ⟨rfl, rhombusDir3_inj.mp h⟩

private lemma torusRhomByDir_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {d₁ d₂ : ℕ} (hd1 : d₁ < 3) (hd2 : d₂ < 3) {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C} :
    torusRhomByDir R C d₁ x₁ y₁ = torusRhomByDir R C d₂ x₂ y₂ ↔
      d₁ = d₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hx, hy⟩ ↦ by rw [hd, hx, hy]⟩
  have h1 : d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 := by omega
  have h2 : d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    simp only [torusRhomByDir, Nat.reduceEqDiff, ↓reduceIte] at h
  · exact ⟨rfl, (torusRhom1_inj hR hC).mp h⟩
  · exact absurd h (torusRhom1_ne_torusRhom2 hR _ _ _ _)
  · exact absurd h (torusRhom1_ne_torusRhom3 hC _ _ _ _)
  · exact absurd h.symm (torusRhom1_ne_torusRhom2 hR _ _ _ _)
  · exact ⟨rfl, (torusRhom2_inj hR hC).mp h⟩
  · exact absurd h (torusRhom2_ne_torusRhom3 hR _ _ _ _)
  · exact absurd h.symm (torusRhom1_ne_torusRhom3 hC _ _ _ _)
  · exact absurd h.symm (torusRhom2_ne_torusRhom3 hR _ _ _ _)
  · exact ⟨rfl, (torusRhom3_inj hR hC).mp h⟩

private lemma rhomByDir_mem_winningSets {R C d : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hxR : x < R) (hy0 : 0 ≤ y) (hyC : y < C) :
    rhomByDir d x y ∈ (rhombusGridGame R C).winningSets := by
  dsimp only [rhomByDir]; split_ifs
  · exact rhombusDir1_mem_winningSets hx0 hxR hy0 hyC
  · exact rhombusDir2_mem_winningSets hx0 hxR hy0 hyC
  · exact rhombusDir3_mem_winningSets hx0 hxR hy0 hyC

private lemma torusRhomByDir_mem_winningSets {R C d : ℕ} (hR : 0 < R) (hC : 0 < C)
    (x : ZMod R) (y : ZMod C) :
    torusRhomByDir R C d x y ∈ (toroidalRhombusGridGame R C).winningSets := by
  dsimp only [torusRhomByDir]; split_ifs
  · exact torusRhom1_mem_winningSets hR hC x y
  · exact torusRhom2_mem_winningSets hR hC x y
  · exact torusRhom3_mem_winningSets hR hC x y

private lemma torusProj_image_rhomByDir (R C d : ℕ) (x y : ℤ) :
    (rhomByDir d x y).image (torusProj R C) =
      torusRhomByDir R C d (x : ZMod R) (y : ZMod C) := by
  dsimp only [rhomByDir, torusRhomByDir]; split_ifs <;>
    simp only [rhombusDir1_def, rhombusDir2_def, rhombusDir3_def, torusRhom1_def,
      torusRhom2_def, torusRhom3_def, Finset.image_insert, Finset.image_singleton,
      torusProj, Int.cast_add, Int.cast_one, Int.cast_ofNat]

private lemma torusProj_mem_torusRhomByDir {R C d : ℕ} {x y : ℤ} {v : ℤ × ℤ}
    (hv : v ∈ rhomByDir d x y) :
    torusProj R C v ∈ torusRhomByDir R C d (x : ZMod R) (y : ZMod C) := by
  rw [← torusProj_image_rhomByDir]; exact Finset.mem_image_of_mem _ hv

private lemma biUnion_good_card_le {ι V : Type*} [DecidableEq V]
    (I : Finset ι) (G : ι → Finset (Finset V)) (W : Finset (Finset V)) (k : ℕ)
    (hDisj : (I : Set ι).PairwiseDisjoint G)
    (hSub : I.biUnion G ⊆ W) (hGood : ∀ i ∈ I, k ≤ (G i).card) :
    k * I.card ≤ W.card := by
  calc k * I.card = ∑ _ ∈ I, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ I, (G i).card := Finset.sum_le_sum hGood
    _ = (I.biUnion G).card := (Finset.card_biUnion hDisj).symm
    _ ≤ W.card := Finset.card_le_card hSub

private lemma card_add_add_le_of_disjoint {V : Type*} {A B C U : Finset V}
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    A.card + B.card + C.card ≤ U.card := by
  classical
  have h := Finset.card_le_card (Finset.union_subset (Finset.union_subset hAU hBU) hCU)
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB] at h

private lemma planar_err_le (E D : ℕ) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (E : ℝ) * ((R : ℝ) + C) ≤ (D : ℝ) * ε * ((rhombusGridGame R C).numWinningSets : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (E : ℝ)) / (3 * (D : ℝ) * ε))
  refine ⟨max N 1, fun R C hR hC ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_right N 1) hR
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_right N 1) hC
  have hRN : (N : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_left N 1) hR
  have hCN : (N : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_left N 1) hC
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDen : 0 < 3 * (D : ℝ) * ε := by positivity
  have h1 : 2 * (E : ℝ) ≤ (N : ℝ) * (3 * (D : ℝ) * ε) := ((div_lt_iff₀ hDen).mp hN).le
  have hER : 2 * (E : ℝ) * R ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * C := h1.trans (by nlinarith); nlinarith
  have hEC : 2 * (E : ℝ) * C ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * R := h1.trans (by nlinarith); nlinarith
  rw [rhombusGridGame_numWinningSets]; push_cast; linarith

/-! ### 2. Section 5.1: Theorem 11 ($s = 1$, $11n/12 \le \mathrm{SC}_2(\mathcal{G}_\lozenge, 1)$) -/

/-- Global pairing involution for $s = 1$ on $\mathbb{Z} \times \mathbb{Z}$
(Figure 11). -/
def rhomS1Inv (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 % 3 = 0 then
    if (p.1 + p.2 / 3) % 2 = 0 then (p.1 + 1, p.2) else (p.1 - 1, p.2)
  else if p.2 % 3 = 1 then (p.1, p.2 + 1)
  else (p.1, p.2 - 1)

private lemma rhomS1Inv_row0_even (u b : ℤ) (h : (u + b) % 2 = 0) :
    rhomS1Inv (u, 3 * b) = (u + 1, 3 * b) := by
  dsimp only [rhomS1Inv]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : (3 * b) % 3 = 0) hn),
    ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : (u + (3 * b) / 3) % 2 = 0) hn)]

private lemma rhomS1Inv_row0_odd (u b : ℤ) (h : (u + b) % 2 ≠ 0) :
    rhomS1Inv (u, 3 * b) = (u - 1, 3 * b) := by
  dsimp only [rhomS1Inv]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : (3 * b) % 3 = 0) hn),
    ite_eq_right_iff.mpr (fun hn ↦ absurd (by omega : (u + (3 * b) / 3) % 2 = 0)
      (fun _ ↦ h (by omega)))]

private lemma rhomS1Inv_row1 (u b : ℤ) : rhomS1Inv (u, 3 * b + 1) = (u, 3 * b + 2) := by
  dsimp only [rhomS1Inv]
  rw [ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : (3 * b + 1) % 3 = 1) hn)]
  ext <;> omega

private lemma rhomS1Inv_row2 (u b : ℤ) : rhomS1Inv (u, 3 * b + 2) = (u, 3 * b + 1) := by
  dsimp only [rhomS1Inv]
  rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  ext <;> omega

/-- `rhomS1Inv` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma rhomS1Inv_invol (p : ℤ × ℤ) : rhomS1Inv (rhomS1Inv p) = p := by
  rcases p with ⟨x, y⟩; let b := y / 3
  have hm : y = 3 * b ∨ y = 3 * b + 1 ∨ y = 3 * b + 2 := by dsimp [b]; omega
  rcases hm with hy | hy | hy
  · rw [hy]; by_cases hp : (x + b) % 2 = 0
    · rw [rhomS1Inv_row0_even x b hp, rhomS1Inv_row0_odd (x + 1) b (by omega)]; ext <;> omega
    · rw [rhomS1Inv_row0_odd x b hp, rhomS1Inv_row0_even (x - 1) b (by omega)]; ext <;> omega
  · rw [hy, rhomS1Inv_row1, rhomS1Inv_row2]
  · rw [hy, rhomS1Inv_row2, rhomS1Inv_row1]

/-- `rhomS1Inv` has no fixed points on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma rhomS1Inv_ne (p : ℤ × ℤ) : rhomS1Inv p ≠ p := by
  dsimp only [rhomS1Inv]; split_ifs <;> intro h <;> rw [Prod.mk.injEq] at h <;> omega

private lemma rhomS1Inv_shift (a b : ℤ) (p : ℤ × ℤ) :
    rhomS1Inv (p.1 + 2 * a, p.2 + 6 * b) =
      ((rhomS1Inv p).1 + 2 * a, (rhomS1Inv p).2 + 6 * b) := by
  rcases p with ⟨x, y⟩; dsimp only [rhomS1Inv]
  have hMod : (y + 6 * b) % 3 = y % 3 := by omega
  have hPar : (x + 2 * a + (y + 6 * b) / 3) % 2 = (x + y / 3) % 2 := by omega
  rw [hMod, hPar]; split_ifs <;> ext <;> omega

/-- Planar $s = 1$ pairing strategy on `rhombusGridGame R C`. -/
def rhomS1Pairing (R C : ℕ) : Pairing (rhombusGridGame R C).board :=
  pairingOfGlobalInvolution (rhombusGridGame R C).board rhomS1Inv
    (fun v _ _ ↦ rhomS1Inv_invol v) (fun v _ ↦ rhomS1Inv_ne v)

/-- Toroidal $s = 1$ pairing involution on `ZMod (2 * A) × ZMod (6 * B)`. -/
def torusRhomS1Inv (A B : ℕ) (v : ZMod (2 * A) × ZMod (6 * B)) :
    ZMod (2 * A) × ZMod (6 * B) :=
  if v.2.val % 3 = 0 then
    if (v.1.val + v.2.val / 3) % 2 = 0 then (v.1 + 1, v.2) else (v.1 - 1, v.2)
  else if v.2.val % 3 = 1 then (v.1, v.2 + 1)
  else (v.1, v.2 - 1)

private lemma torusRhomS1Inv_proj {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (p : ℤ × ℤ) :
    torusRhomS1Inv A B (torusProj (2 * A) (6 * B) p) =
      torusProj (2 * A) (6 * B) (rhomS1Inv p) := by
  set v1 := (p.1 : ZMod (2 * A)).val; set v2 := (p.2 : ZMod (6 * B)).val
  have hv1 : (v1 : ℤ) = p.1 % ((2 * A : ℕ) : ℤ) := zmod_intCast_val (by omega) p.1
  have hv2 : (v2 : ℤ) = p.2 % ((6 * B : ℕ) : ℤ) := zmod_intCast_val (by omega) p.2
  have hEx : p.1 = 2 * (A * (p.1 / ((2 * A : ℕ) : ℤ))) + (v1 : ℤ) := by
    rw [hv1]; have := Int.mul_ediv_add_emod p.1 ((2 * A : ℕ) : ℤ); push_cast at this ⊢; linarith
  have hEy : p.2 = 6 * (B * (p.2 / ((6 * B : ℕ) : ℤ))) + (v2 : ℤ) := by
    rw [hv2]; have := Int.mul_ediv_add_emod p.2 ((6 * B : ℕ) : ℤ); push_cast at this ⊢; linarith
  dsimp only [torusRhomS1Inv, rhomS1Inv, torusProj]
  split_ifs <;> first | omega | (exact Prod.ext (by push_cast; ring) (by push_cast; ring))

/-- `torusRhomS1Inv A B` is an involution for $A, B \ge 1$. -/
lemma torusRhomS1Inv_invol {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (v : ZMod (2 * A) × ZMod (6 * B)) :
    torusRhomS1Inv A B (torusRhomS1Inv A B v) = v := by
  obtain ⟨p, rfl⟩ := torusProj_surj (by omega : 1 ≤ 2 * A) (by omega : 1 ≤ 6 * B) v
  rw [torusRhomS1Inv_proj hA hB, torusRhomS1Inv_proj hA hB, rhomS1Inv_invol]

/-- `torusRhomS1Inv A B` has no fixed points for $A \ge 2, B \ge 1$. -/
lemma torusRhomS1Inv_ne {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B)
    (v : ZMod (2 * A) × ZMod (6 * B)) : torusRhomS1Inv A B v ≠ v := by
  have h1A : (1 : ZMod (2 * A)) ≠ 0 := by
    simpa using zmod_intCast_ne_zero (N := 2 * A) (d := 1) (by omega) (by omega)
  have h1B : (1 : ZMod (6 * B)) ≠ 0 := by
    simpa using zmod_intCast_ne_zero (N := 6 * B) (d := 1) (by omega) (by omega)
  dsimp only [torusRhomS1Inv]; split_ifs <;> intro h <;> rw [Prod.mk.injEq] at h
  · exact h1A (by simpa using congrArg (· - v.1) h.1)
  · exact h1A (by simpa using congrArg (v.1 - ·) h.1)
  · exact h1B (by simpa using congrArg (· - v.2) h.2)
  · exact h1B (by simpa using congrArg (v.2 - ·) h.2)

/-- Toroidal $s = 1$ pairing strategy on `toroidalRhombusGridGame (2 * A) (6 * B)`. -/
def torusRhomS1Pairing (A B : ℕ) (hA : 2 ≤ A) (hB : 1 ≤ B) :
    Pairing (toroidalRhombusGridGame (2 * A) (6 * B)).board :=
  pairingOfGlobalInvolution (toroidalRhombusGridGame (2 * A) (6 * B)).board
    (torusRhomS1Inv A B) (fun v _ _ ↦ torusRhomS1Inv_invol (by omega) hB v)
    (fun v _ ↦ torusRhomS1Inv_ne hA hB v)

private def baseEasyIdx : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range 3 ×ˢ Finset.range 2 ×ˢ Finset.range 6).filter
    (fun t ↦ ∃ v ∈ rhomByDir t.1 t.2.1 t.2.2, rhomS1Inv v ∈ rhomByDir t.1 t.2.1 t.2.2)

private lemma baseEasyIdx_card : baseEasyIdx.card = 26 := by decide

private lemma mem_rhomByDir_shift {d : ℕ} {x y a b : ℤ} {v : ℤ × ℤ}
    (hv : v ∈ rhomByDir d x y) :
    (v.1 + 2 * a, v.2 + 6 * b) ∈ rhomByDir d (x + 2 * a) (y + 6 * b) := by
  rcases v with ⟨vx, vy⟩; dsimp only [rhomByDir] at hv ⊢
  split_ifs at hv ⊢ <;>
    simp only [rhombusDir1_def, rhombusDir2_def, rhombusDir3_def, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at hv ⊢ <;> omega

private lemma rhomByDir_shift_pair {d : ℕ} {x y a b : ℤ}
    (h : ∃ v ∈ rhomByDir d x y, rhomS1Inv v ∈ rhomByDir d x y) :
    ∃ w ∈ rhomByDir d (x + 2 * a) (y + 6 * b),
      rhomS1Inv w ∈ rhomByDir d (x + 2 * a) (y + 6 * b) := by
  obtain ⟨v, hv, hfv⟩ := h
  exact ⟨(v.1 + 2 * a, v.2 + 6 * b), mem_rhomByDir_shift hv,
    by rw [rhomS1Inv_shift]; exact mem_rhomByDir_shift hfv⟩

private def centralRhom (u b : ℤ) : Finset (ℤ × ℤ) := rhombusDir3 u (3 * b + 2)

private lemma centralRhom_inj {u₁ b₁ u₂ b₂ : ℤ} :
    centralRhom u₁ b₁ = centralRhom u₂ b₂ ↔ u₁ = u₂ ∧ b₁ = b₂ := by
  simp only [centralRhom, rhombusDir3_inj]; omega

private lemma centralRhom_disj {u₁ b₁ u₂ b₂ : ℤ}
    (hp1 : (u₁ + b₁) % 2 = 0) (hp2 : (u₂ + b₂) % 2 = 0) (hNe : (u₁, b₁) ≠ (u₂, b₂)) :
    Disjoint (centralRhom u₁ b₁) (centralRhom u₂ b₂) := by
  rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2; apply hNe
  simp only [centralRhom, rhombusDir3_def, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at h1 h2; ext <;> omega

private lemma centralRhom_no_pair {u b : ℤ} (hp : (u + b) % 2 = 0)
    {v : ℤ × ℤ} (hv : v ∈ centralRhom u b) : rhomS1Inv v ∉ centralRhom u b := by
  simp only [centralRhom, rhombusDir3_def, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl
  · rw [rhomS1Inv_row2]; simp only [Prod.mk.injEq]; omega
  · rw [show (3 * b + 2 + 1) = 3 * (b + 1) by ring, rhomS1Inv_row0_odd _ _ (by omega)]
    simp only [Prod.mk.injEq]; omega
  · rw [show (3 * b + 2 + 1) = 3 * (b + 1) by ring, rhomS1Inv_row0_even _ _ (by omega)]
    simp only [Prod.mk.injEq]; omega
  · rw [show (3 * b + 2 + 2) = 3 * (b + 1) + 1 by ring, rhomS1Inv_row1]
    simp only [Prod.mk.injEq]; omega

private lemma centralRhom_partners {u b : ℤ} (hp : (u + b) % 2 = 0)
    {v : ℤ × ℤ} (hv : v ∈ centralRhom u b) :
    ∃ u' b' : ℤ, u - 2 ≤ u' ∧ u' ≤ u + 2 ∧ b - 1 ≤ b' ∧ b' ≤ b + 1 ∧
      (u' + b') % 2 = 0 ∧ rhomS1Inv v ∈ centralRhom u' b' := by
  simp only [centralRhom, rhombusDir3_def, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨u - 1, b - 1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [rhomS1Inv_row2]
    simp only [centralRhom, rhombusDir3_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    right; right; right; omega
  · refine ⟨u - 2, b, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [show (3 * b + 2 + 1) = 3 * (b + 1) by ring, rhomS1Inv_row0_odd _ _ (by omega)]
    simp only [centralRhom, rhombusDir3_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    right; right; left; omega
  · refine ⟨u + 2, b, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [show (3 * b + 2 + 1) = 3 * (b + 1) by ring, rhomS1Inv_row0_even _ _ (by omega)]
    simp only [centralRhom, rhombusDir3_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    right; left; omega
  · refine ⟨u + 1, b + 1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [show (3 * b + 2 + 2) = 3 * (b + 1) + 1 by ring, rhomS1Inv_row1]
    simp [centralRhom, rhombusDir3_def]

private def cornerGroup (x₀ b : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  {rhombusDir1 x₀ (3 * b), rhombusDir2 (x₀ - 2) (3 * b),
   rhombusDir1 (x₀ - 1) (3 * b + 2), rhombusDir2 x₀ (3 * b + 2)}

private lemma cornerGroup_mem_winningSets {R C : ℕ} {x₀ b : ℤ}
    (hx : 2 ≤ x₀ ∧ x₀ + 1 < R) (hb : 0 ≤ b ∧ 3 * b + 3 < C)
    {e : Finset (ℤ × ℤ)} (he : e ∈ cornerGroup x₀ b) :
    e ∈ (rhombusGridGame R C).winningSets := by
  simp only [cornerGroup, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)

private lemma cornerGroup_three_good {R C : ℕ} {x₀ b : ℤ} (hp : (x₀ + b) % 2 = 1)
    {M : Finset (ℤ × ℤ)} (hSubB : ∀ e ∈ cornerGroup x₀ b, e ⊆ (rhombusGridGame R C).board)
    (hM : (rhomS1Pairing R C).IsTransversal M) :
    3 ≤ ((cornerGroup x₀ b).filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
  let c₁ := rhombusDir1 x₀ (3 * b); let c₂ := rhombusDir2 (x₀ - 2) (3 * b)
  let c₃ := rhombusDir1 (x₀ - 1) (3 * b + 2); let c₄ := rhombusDir2 x₀ (3 * b + 2)
  have hb1 : c₁ ⊆ (rhombusGridGame R C).board := hSubB _ (by simp [cornerGroup, c₁])
  have hb2 : c₂ ⊆ (rhombusGridGame R C).board := hSubB _ (by simp [cornerGroup, c₂])
  have hb3 : c₃ ⊆ (rhombusGridGame R C).board := hSubB _ (by simp [cornerGroup, c₃])
  have hb4 : c₄ ⊆ (rhombusGridGame R C).board := hSubB _ (by simp [cornerGroup, c₄])
  have ha3 : (x₀, 3 * b + 2) ∈ c₃ := by
    rw [show x₀ = (x₀ - 1) + 1 by ring]
    exact mem_rhombusDir1.mpr (Or.inr (Or.inl rfl))
  have ha4 : (x₀, 3 * b + 2) ∈ c₄ := mem_rhombusDir2.mpr (Or.inl rfl)
  have hb1Mem : (x₀, 3 * b + 1) ∈ c₁ := mem_rhombusDir1.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hb2' : (x₀, 3 * b + 1) ∈ c₂ := by
    rw [show x₀ = (x₀ - 2) + 2 by ring]
    exact mem_rhombusDir2.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hu1 : (x₀, 3 * b) ∈ c₁ := mem_rhombusDir1.mpr (Or.inl rfl)
  have hv1 : (x₀ - 1, 3 * b) ∈ c₂ := by
    rw [show x₀ - 1 = (x₀ - 2) + 1 by ring]
    exact mem_rhombusDir2.mpr (Or.inr (Or.inl rfl))
  have hu3 : (x₀, 3 * b + 3) ∈ c₃ := by
    rw [show x₀ = (x₀ - 1) + 1 by ring, show 3 * b + 3 = (3 * b + 2) + 1 by ring]
    exact mem_rhombusDir1.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hv3 : (x₀ + 1, 3 * b + 3) ∈ c₄ := by
    rw [show 3 * b + 3 = (3 * b + 2) + 1 by ring]
    exact mem_rhombusDir2.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hInvAB := rhomS1Inv_row2 x₀ b
  have hInv1 := rhomS1Inv_row0_odd x₀ b (by omega)
  have hInv3 : rhomS1Inv (x₀, 3 * b + 3) = (x₀ + 1, 3 * b + 3) := by
    rw [show 3 * b + 3 = 3 * (b + 1) by ring]; exact rhomS1Inv_row0_even x₀ (b + 1) (by omega)
  have hab := mem_or_inv_mem_of_isTransversal hM (hb3 ha3) (by rw [hInvAB]; exact hb1 hb1Mem)
  have h1 := mem_or_inv_mem_of_isTransversal hM (hb1 hu1) (by rw [hInv1]; exact hb2 hv1)
  have h3 := mem_or_inv_mem_of_isTransversal hM (hb3 hu3) (by rw [hInv3]; exact hb4 hv3)
  rw [hInvAB] at hab; rw [hInv1] at h1; rw [hInv3] at h3
  exact three_good_of_corner_pairs (rhombusDir1_ne_rhombusDir2 _ _ _ _)
    (fun h ↦ by have := (rhombusDir1_inj.mp h).1; omega)
    (rhombusDir1_ne_rhombusDir2 _ _ _ _)
    (rhombusDir1_ne_rhombusDir2 _ _ _ _).symm
    (fun h ↦ by have := (rhombusDir2_inj.mp h).1; omega)
    (rhombusDir1_ne_rhombusDir2 _ _ _ _) ha3 ha4 hb1Mem hb2' hu1 hv1 hu3 hv3 hab h1 h3

private lemma cornerGroup_no_pair {x₀ b : ℤ} (hp : (x₀ + b) % 2 = 1)
    {e : Finset (ℤ × ℤ)} (he : e ∈ cornerGroup x₀ b) {v : ℤ × ℤ} (hv : v ∈ e) :
    rhomS1Inv v ∉ e := by
  have h3 : 3 * b + 2 + 1 = 3 * (b + 1) := by ring
  simp only [cornerGroup, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simp only [rhombusDir1_def, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · rw [rhomS1Inv_row0_odd _ _ (by omega)]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row0_even _ _ (by omega)]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row1]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row1]; simp only [Prod.mk.injEq]; omega
  · simp only [rhombusDir2_def, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · rw [rhomS1Inv_row0_odd _ _ (by omega)]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row0_even _ _ (by omega)]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row1]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row1]; simp only [Prod.mk.injEq]; omega
  · simp only [rhombusDir1_def, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · rw [rhomS1Inv_row2]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row2]; simp only [Prod.mk.injEq]; omega
    · rw [h3, rhomS1Inv_row0_odd _ _ (by omega)]; simp only [Prod.mk.injEq]; omega
    · rw [h3, rhomS1Inv_row0_even _ _ (by omega)]; simp only [Prod.mk.injEq]; omega
  · simp only [rhombusDir2_def, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · rw [rhomS1Inv_row2]; simp only [Prod.mk.injEq]; omega
    · rw [rhomS1Inv_row2]; simp only [Prod.mk.injEq]; omega
    · rw [h3, rhomS1Inv_row0_odd _ _ (by omega)]; simp only [Prod.mk.injEq]; omega
    · rw [h3, rhomS1Inv_row0_even _ _ (by omega)]; simp only [Prod.mk.injEq]; omega

private lemma cornerGroup_disj {x₀₁ b₁ x₀₂ b₂ : ℤ} (hNe : (x₀₁, b₁) ≠ (x₀₂, b₂)) :
    Disjoint (cornerGroup x₀₁ b₁) (cornerGroup x₀₂ b₂) := by
  rw [Finset.disjoint_left]; intro e h1 h2; apply hNe
  simp only [cornerGroup, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h
  · rw [rhombusDir1_inj] at h; ext <;> omega
  · exact absurd h (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · rw [rhombusDir1_inj] at h; omega
  · exact absurd h (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · exact absurd h.symm (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · rw [rhombusDir2_inj] at h; ext <;> omega
  · exact absurd h.symm (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · rw [rhombusDir2_inj] at h; omega
  · rw [rhombusDir1_inj] at h; omega
  · exact absurd h (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · rw [rhombusDir1_inj] at h; ext <;> omega
  · exact absurd h (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · exact absurd h.symm (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · rw [rhombusDir2_inj] at h; omega
  · exact absurd h.symm (rhombusDir1_ne_rhombusDir2 _ _ _ _)
  · rw [rhombusDir2_inj] at h; ext <;> omega

private lemma cornerGroup_disj_central {x₀ b u b' : ℤ} {e : Finset (ℤ × ℤ)}
    (he : e ∈ cornerGroup x₀ b) : e ≠ centralRhom u b' := by
  simp only [cornerGroup, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact rhombusDir1_ne_rhombusDir3 _ _ _ _
  · exact rhombusDir2_ne_rhombusDir3 _ _ _ _
  · exact rhombusDir1_ne_rhombusDir3 _ _ _ _
  · exact rhombusDir2_ne_rhombusDir3 _ _ _ _

private lemma cent_good_of_disjoint_pairs {V : Type*} [DecidableEq V] {B : Finset V}
    (P : Pairing B) {M : Finset V} (hM : P.IsTransversal M)
    (W_int W_all : Finset (Finset V)) (hSub : W_int ⊆ W_all)
    (hDisj : ∀ e₁ ∈ W_all, ∀ e₂ ∈ W_all, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hUnif : ∀ e ∈ W_all, e.card = 4)
    (hIntIn : W_int.biUnion id ⊆ (P.pairs.filter (· ⊆ W_all.biUnion id)).biUnion id) :
    W_int.card ≤ 2 * (W_all.filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
  set Q := P.pairs.filter (· ⊆ W_all.biUnion id)
  have hCardBi : (W_int.biUnion id).card = 4 * W_int.card := by
    rw [Finset.card_biUnion (t := id)
        (fun e₁ h1 e₂ h2 hNe ↦ hDisj e₁ (hSub h1) e₂ (hSub h2) hNe),
      Finset.sum_congr rfl (fun e he ↦ show (id e).card = 4 from hUnif e (hSub he)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hCardQBi : (Q.biUnion id).card ≤ 2 * Q.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl (fun q hq ↦
        show (id q).card = 2 by simpa using P.card_eq_two q (Finset.mem_filter.mp hq).1),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hLeQ : 4 * W_int.card ≤ (Q.biUnion id).card := hCardBi ▸ Finset.card_le_card hIntIn
  have hSum : Q.card ≤ ∑ e ∈ W_all, (e ∩ M).card :=
    card_pairs_le_sum_card_inter W_all Q M
      (fun _ hp _ hq ↦ P.pairwiseDisjoint (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2) hDisj (fun _ hp ↦ hM _ (Finset.mem_filter.mp hp).1)
  have hUnifSum := sum_card_inter_le_of_uniform W_all M (k := 4) (s := 1) hUnif le_rfl (by omega)
  omega

/-- **Theorem 11 on the Finite Planar Rhombus Grid**:
on `rhombusGridGame R C` ($n = 3 R C$),
$11 n \le 12 \cdot \mathrm{SC}_2(\mathcal{G}_\lozenge, 1) + 462 (R + C)$ and
$11 n \le 12 \cdot \mathrm{SC}(\mathcal{G}_\lozenge, 1) + 462 (R + C)$. -/
theorem thm_rhom_pairing_s1_planar (R C : ℕ) :
    11 * (rhombusGridGame R C).numWinningSets ≤
      12 * (rhombusGridGame R C).pairingScore 1 + 462 * (R + C) ∧
    11 * (rhombusGridGame R C).numWinningSets ≤
      12 * (rhombusGridGame R C).score 1 + 462 * (R + C) := by
  have hMain : 11 * (rhombusGridGame R C).numWinningSets ≤
      12 * (rhombusGridGame R C).pairingScore 1 + 462 * (R + C) := by
    rw [rhombusGridGame_numWinningSets]
    by_cases hRC : R < 4 ∨ C < 9
    · rcases hRC with hR | hC <;> nlinarith
    push Not at hRC; obtain ⟨hR4, hC9⟩ := hRC
    let A := (R - 4) / 2; let B := (C - 9) / 6
    have hAlg : 3 * (R * C) ≤ 36 * (A * B) + 42 * R + 15 * C := by
      have hr : R ≤ 2 * A + 5 := by dsimp [A]; omega
      have hc : C ≤ 6 * B + 14 := by dsimp [B]; omega
      have hA2 : 2 * A ≤ R - 4 := by dsimp [A]; omega
      have hB6 : 6 * B ≤ C - 9 := by dsimp [B]; omega
      have hProd := Nat.mul_le_mul hr hc
      zify [hR4, hC9] at hProd hA2 hB6 ⊢; linarith
    have hAB : 33 * (A * B) ≤ (rhombusGridGame R C).pairingScore 1 := by
      refine (rhombusGridGame R C).le_pairingScore_of_pairing 1 (rhomS1Pairing R C) fun M _ hM ↦ ?_
      let P := rhomS1Pairing R C
      let W_easy := (rhombusGridGame R C).winningSets.filter (fun e ↦ ∃ v ∈ e, rhomS1Inv v ∈ e)
      let W_centAll := ((Finset.range R ×ˢ Finset.range (C / 3 + 1)).filter
        (fun p ↦ 3 * p.2 + 2 < C ∧ (p.1 + p.2) % 2 = 0)).image (fun p ↦ centralRhom p.1 p.2)
      let I_centInt := (Finset.range A ×ˢ Finset.range B).biUnion (fun q ↦
        {((2 * (q.1 + 1), 2 * (q.2 + 1))), ((2 * (q.1 + 1) + 1, 2 * (q.2 + 1) + 1))})
      let W_centInt := I_centInt.image (fun p ↦ centralRhom p.1 p.2)
      let I_corn := (Finset.range A ×ˢ Finset.range B).biUnion (fun q ↦
        {((2 * (q.1 + 1), 2 * (q.2 + 1) + 1)), ((2 * (q.1 + 1) + 1, 2 * (q.2 + 1)))})
      let W_corn := I_corn.biUnion (fun p ↦ cornerGroup p.1 p.2)
      have hEasySub : W_easy ⊆ (rhombusGridGame R C).goodWinningSets 1 M := fun e he ↦ by
        obtain ⟨heW, v, hve, hfv⟩ := Finset.mem_filter.mp he
        exact PositionalGame.mem_goodWinningSets.mpr ⟨heW, one_le_card_inter_of_pair hM
          ((rhombusGridGame R C).winningSets_subset_board e heW) hve hfv⟩
      have hEasyCard : 26 * (A * B) ≤ W_easy.card := by
        let f : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Finset (ℤ × ℤ) := fun z ↦
          rhomByDir z.2.1 (2 * (z.1.1 + 1) + z.2.2.1) (6 * (z.1.2 + 1) + z.2.2.2)
        let S := (Finset.range A ×ˢ Finset.range B) ×ˢ baseEasyIdx
        have hSCard : S.card = 26 * (A * B) := by
          simp [S, Finset.card_product, baseEasyIdx_card]; ring
        have hInj : Set.InjOn f S := fun z₁ hz1 z₂ hz2 hEq ↦ by
          simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hz1 hz2
          have h1 := (Finset.mem_filter.mp hz1.2).1; have h2 := (Finset.mem_filter.mp hz2.2).1
          simp only [Finset.mem_product, Finset.mem_range] at h1 h2
          obtain ⟨hd, hx, hy⟩ := (rhomByDir_inj h1.1 h2.1).mp hEq
          exact Prod.ext (Prod.ext (by omega) (by omega))
            (Prod.ext hd (Prod.ext (by omega) (by omega)))
        have hSub : S.image f ⊆ W_easy := fun e he ↦ by
          obtain ⟨⟨⟨a, c⟩, ⟨d, dx, dy⟩⟩, hMem, rfl⟩ := Finset.mem_image.mp he
          simp only [S, Finset.mem_product, Finset.mem_range] at hMem
          obtain ⟨hBox, hPair⟩ := Finset.mem_filter.mp hMem.2
          simp only [Finset.mem_product, Finset.mem_range] at hBox; dsimp only [f]
          refine Finset.mem_filter.mpr
            ⟨rhomByDir_mem_winningSets (by omega) (by omega) (by omega) (by omega), ?_⟩
          simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_comm, add_comm,
            add_left_comm, add_assoc] using rhomByDir_shift_pair (a := a + 1) (b := c + 1) hPair
        rw [← hSCard, ← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
      have hCentIntSub : W_centInt ⊆ W_centAll := fun e he ↦ by
        obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨⟨a, c⟩, hac, hPair⟩ := Finset.mem_biUnion.mp hub
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hac
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hPair
        exact Finset.mem_image.mpr ⟨(u, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          by omega, by omega⟩, rfl⟩
      have hCentIntCard : 2 * (A * B) ≤ W_centInt.card := by
        have hIC : I_centInt.card = 2 * (A * B) := card_parityPairs A B 0 1
        rw [Finset.card_image_of_injOn (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hEq ↦ by
          obtain ⟨h1, h2⟩ := centralRhom_inj.mp hEq; ext <;> omega), hIC]
      have hCentGood : A * B ≤ (W_centAll.filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
        have hCentDisj : ∀ e₁ ∈ W_centAll, ∀ e₂ ∈ W_centAll, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
          intro e₁ h1 e₂ h2 hNe
          obtain ⟨⟨u₁, b₁⟩, hp1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨u₂, b₂⟩, hp2, rfl⟩ := Finset.mem_image.mp h2
          have hf1 := Finset.mem_filter.mp hp1; have hf2 := Finset.mem_filter.mp hp2
          exact centralRhom_disj (by omega) (by omega)
            fun hEq ↦ hNe (by simp only [Prod.mk.injEq] at hEq; rw [hEq.1, hEq.2])
        have hIntInQ : W_centInt.biUnion id ⊆
            (P.pairs.filter (· ⊆ W_centAll.biUnion id)).biUnion id := fun v hv ↦ by
          obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨⟨a, c⟩, hac, hPair⟩ := Finset.mem_biUnion.mp hub
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hac
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hPair
          obtain ⟨u', b', huL, huU, hbL, hbU, hp', hv'⟩ :=
            centralRhom_partners (u := (u : ℤ)) (b := (b : ℤ)) (by omega) hve
          have hInAll : centralRhom u' b' ∈ W_centAll := by
            rw [← Int.toNat_of_nonneg (by omega : 0 ≤ u'),
              ← Int.toNat_of_nonneg (by omega : 0 ≤ b')]
            exact Finset.mem_image.mpr ⟨(u'.toNat, b'.toNat), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_range.mpr (by omega)⟩, by omega, by omega⟩, rfl⟩
          have hBnd := (rhombusGridGame R C).winningSets_subset_board
          refine Finset.mem_biUnion.mpr ⟨{v, rhomS1Inv v}, Finset.mem_filter.mpr
            ⟨pair_mem_pairingOfGlobalInvolution _ _ _ _
              (hBnd _ (rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)) hve)
              (hBnd _ (rhombusDir3_mem_winningSets
                (by omega) (by omega) (by omega) (by omega)) hv'),
              fun w hw ↦ ?_⟩, Finset.mem_insert_self _ _⟩
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_biUnion.mpr ⟨centralRhom u b, hCentIntSub he, hve⟩
          · rw [Finset.mem_singleton.mp hw']
            exact Finset.mem_biUnion.mpr ⟨centralRhom u' b', hInAll, hv'⟩
        have hBnd := cent_good_of_disjoint_pairs P hM W_centInt W_centAll hCentIntSub hCentDisj
          (fun e he ↦ by obtain ⟨⟨u, b⟩, _, rfl⟩ := Finset.mem_image.mp he; simp [centralRhom])
          hIntInQ
        omega
      have hCornGood : 6 * (A * B) ≤ (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
        have hIC : I_corn.card = 2 * (A * B) := card_parityPairs A B 1 0
        have hBnd := biUnion_good_card_le I_corn
          (fun p ↦ (cornerGroup p.1 p.2).filter (fun e ↦ 1 ≤ (e ∩ M).card))
          (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)) 3
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hne ↦ (cornerGroup_disj fun h ↦
              hne (by simp only [Prod.mk.injEq] at h; ext <;> omega)).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (fun e he ↦ by
            obtain ⟨p, hp, heG⟩ := Finset.mem_biUnion.mp he
            obtain ⟨heG, hg⟩ := Finset.mem_filter.mp heG
            exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, heG⟩, hg⟩)
          (fun ⟨x₀, b⟩ hp ↦ by
            obtain ⟨⟨a, c⟩, hac, hPair⟩ := Finset.mem_biUnion.mp hp
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hac
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hPair
            exact cornerGroup_three_good (R := R) (C := C) (by omega) (fun e he ↦
              (rhombusGridGame R C).winningSets_subset_board e
                (cornerGroup_mem_winningSets (by omega) (by omega) he)) hM)
        omega
      have hCentSubG : W_centAll.filter (fun e ↦ 1 ≤ (e ∩ M).card) ⊆
          (rhombusGridGame R C).goodWinningSets 1 M := fun e he ↦ by
        obtain ⟨heC, hGood⟩ := Finset.mem_filter.mp he
        obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.mp heC
        have hr := Finset.mem_product.mp (Finset.mem_filter.mp hub).1
        rw [Finset.mem_range, Finset.mem_range] at hr
        have := (Finset.mem_filter.mp hub).2
        exact PositionalGame.mem_goodWinningSets.mpr
          ⟨rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega), hGood⟩
      have hCornSubG : W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card) ⊆
          (rhombusGridGame R C).goodWinningSets 1 M := fun e he ↦ by
        obtain ⟨heC, hGood⟩ := Finset.mem_filter.mp he
        obtain ⟨⟨x₀, b⟩, hp, heG⟩ := Finset.mem_biUnion.mp heC
        obtain ⟨⟨a, c⟩, hac, hPair⟩ := Finset.mem_biUnion.mp hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hac
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hPair
        exact PositionalGame.mem_goodWinningSets.mpr
          ⟨cornerGroup_mem_winningSets (by omega) (by omega) heG, hGood⟩
      have hDisjEC : Disjoint W_easy (W_centAll.filter (fun e ↦ 1 ≤ (e ∩ M).card)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, v, hve, hfv⟩ := Finset.mem_filter.mp h1
        obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
        exact centralRhom_no_pair (by have := (Finset.mem_filter.mp hub).2.2; omega) hve hfv
      have hDisjEK : Disjoint W_easy (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨_, v, hve, hfv⟩ := Finset.mem_filter.mp h1
        obtain ⟨⟨x₀, b⟩, hp, heG⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
        obtain ⟨⟨a, c⟩, _, hPair⟩ := Finset.mem_biUnion.mp hp
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hPair
        exact cornerGroup_no_pair (by omega) heG hve hfv
      have hDisjCK : Disjoint (W_centAll.filter (fun e ↦ 1 ≤ (e ∩ M).card))
          (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨⟨u, b'⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
        obtain ⟨⟨x₀, b⟩, _, heG⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
        exact cornerGroup_disj_central heG rfl
      have hU := card_add_add_le_of_disjoint hEasySub hCentSubG hCornSubG hDisjEC hDisjEK hDisjCK
      rw [← PositionalGame.terminalScore_def] at hU; omega
    omega
  exact ⟨hMain, hMain.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 12 ((rhombusGridGame R C).obs_two_pairingScore_le 1)) _)⟩

/-- Asymptotic $o(n)$ form of **Theorem 11** on finite planar rhombus grids:
for every $\varepsilon > 0$, $(11/12 - \varepsilon) n \le \mathrm{SC}_2(\mathcal{G}_\lozenge, 1) \le
\mathrm{SC}(\mathcal{G}_\lozenge, 1)$ for all sufficiently large $R, C$. -/
theorem thm_rhom_pairing_s1_planar_asymp :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (11 / 12 - ε) * ((rhombusGridGame R C).numWinningSets : ℝ) ≤
        ((rhombusGridGame R C).pairingScore 1 : ℝ) ∧
      (11 / 12 - ε) * ((rhombusGridGame R C).numWinningSets : ℝ) ≤
        ((rhombusGridGame R C).score 1 : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := planar_err_le 462 12 (by omega) hε
  refine ⟨N, fun R C hR hC ↦ ?_⟩
  have hErr := hN R C hR hC
  have hP : ((11 * (rhombusGridGame R C).numWinningSets : ℕ) : ℝ) ≤
      ((12 * (rhombusGridGame R C).pairingScore 1 + 462 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_pairing_s1_planar R C).1
  have hS : ((11 * (rhombusGridGame R C).numWinningSets : ℕ) : ℝ) ≤
      ((12 * (rhombusGridGame R C).score 1 + 462 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_pairing_s1_planar R C).2
  push_cast at hP hS hErr; exact ⟨by linarith, by linarith⟩

private lemma torusProj_centralRhom {R C : ℕ} (u b : ℤ) :
    (centralRhom u b).image (torusProj R C) =
      torusRhom3 R C (u : ZMod R) ((3 * b + 2 : ℤ) : ZMod C) := by
  simp only [centralRhom, rhombusDir3_def, Finset.image_insert, Finset.image_singleton,
    torusRhom3_def, torusProj, Int.cast_add, Int.cast_one, Int.cast_ofNat]

private lemma torusRhomByDir_no_pair_of_planar {A B d : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hd : d < 3) {x₀ y₀ : ℤ}
    (hNo : ∀ p ∈ rhomByDir d x₀ y₀, rhomS1Inv p ∉ rhomByDir d x₀ y₀)
    {v : ZMod (2 * A) × ZMod (6 * B)}
    (hv : v ∈ torusRhomByDir (2 * A) (6 * B) d (x₀ : ZMod (2 * A)) (y₀ : ZMod (6 * B))) :
    torusRhomS1Inv A B v ∉
      torusRhomByDir (2 * A) (6 * B) d (x₀ : ZMod (2 * A)) (y₀ : ZMod (6 * B)) := by
  rw [← torusProj_image_rhomByDir] at hv ⊢
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  rw [torusRhomS1Inv_proj (by omega) hB]
  intro hMem; obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hMem
  have hDiff : (p.1 - q.1).natAbs ≤ 2 ∧ (p.2 - q.2).natAbs ≤ 2 := by
    rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · change (px, py) ∈ rhombusDir1 x₀ y₀ at hp
      change (qx, qy) ∈ rhombusDir1 x₀ y₀ at hq
      have := mem_rhombusDir1_bounds hp; have := mem_rhombusDir1_bounds hq; omega
    · change (px, py) ∈ rhombusDir2 x₀ y₀ at hp
      change (qx, qy) ∈ rhombusDir2 x₀ y₀ at hq
      have := mem_rhombusDir2_bounds hp; have := mem_rhombusDir2_bounds hq; omega
    · change (px, py) ∈ rhombusDir3 x₀ y₀ at hp
      change (qx, qy) ∈ rhombusDir3 x₀ y₀ at hq
      have := mem_rhombusDir3_bounds hp; have := mem_rhombusDir3_bounds hq; omega
  have hStep : ((rhomS1Inv p).1 - p.1).natAbs ≤ 1 ∧ ((rhomS1Inv p).2 - p.2).natAbs ≤ 1 := by
    dsimp only [rhomS1Inv]; split_ifs <;> simp
  have hEq' := hEq.symm; rw [torusProj, torusProj, Prod.mk.injEq] at hEq'
  have hxEq : (rhomS1Inv p).1 = q.1 := by_contra fun h ↦
    zmod_nat_sub_cast_ne_zero (N := 2 * A) h (by omega) hEq'.1
  have hyEq : (rhomS1Inv p).2 = q.2 := by_contra fun h ↦
    zmod_nat_sub_cast_ne_zero (N := 6 * B) h (by omega) hEq'.2
  exact hNo p hp (by rwa [Prod.ext hxEq hyEq])

private lemma mem_torusCent_elim {A B x b : ℕ} (hB : 1 ≤ B) (hb : b < 2 * B)
    {vx : ZMod (2 * A)} {vy : ZMod (6 * B)}
    (hMem : (vx, vy) ∈ torusRhom3 (2 * A) (6 * B) (x : ZMod (2 * A))
      ((3 * b + 2 : ℕ) : ZMod (6 * B))) :
    (vy.val % 3 = 2 ∧ vy.val / 3 = b ∧ vx = (x : ZMod (2 * A))) ∨
    (vy.val % 3 = 1 ∧ vy.val / 3 = (b + 1) % (2 * B) ∧ vx = (x : ZMod (2 * A)) + 1) ∨
    (vy.val % 3 = 0 ∧ vy.val / 3 = (b + 1) % (2 * B) ∧
      (vx = (x : ZMod (2 * A)) ∨ vx = (x : ZMod (2 * A)) + 1)) := by
  have : NeZero (6 * B) := ⟨by omega⟩
  have hBmod : (b + 1) % (2 * B) < 2 * B := Nat.mod_lt _ (by omega)
  have hEq1 : ((3 * b + 2 : ℕ) : ZMod (6 * B)) + 1 =
      ((3 * ((b + 1) % (2 * B)) : ℕ) : ZMod (6 * B)) := by
    by_cases h : b + 1 < 2 * B
    · rw [Nat.mod_eq_of_lt h]; push_cast; ring
    · rw [show b + 1 = 2 * B by omega, Nat.mod_self, Nat.mul_zero, Nat.cast_zero,
        show ((3 * b + 2 : ℕ) : ZMod (6 * B)) + 1 = ((6 * B : ℕ) : ZMod (6 * B)) by
          rw [show 6 * B = 3 * b + 3 by omega]; push_cast; ring]
      exact ZMod.natCast_self (6 * B)
  have hv0 : ((3 * b + 2 : ℕ) : ZMod (6 * B)).val = 3 * b + 2 := ZMod.val_natCast_of_lt (by omega)
  have hv1 : (((3 * b + 2 : ℕ) : ZMod (6 * B)) + 1).val = 3 * ((b + 1) % (2 * B)) := by
    rw [hEq1, ZMod.val_natCast_of_lt (by omega)]
  have hv2 : (((3 * b + 2 : ℕ) : ZMod (6 * B)) + 2).val = 3 * ((b + 1) % (2 * B)) + 1 := by
    rw [show (2 : ZMod (6 * B)) = 1 + 1 by norm_num, ← add_assoc, hEq1,
      show ((3 * ((b + 1) % (2 * B)) : ℕ) : ZMod (6 * B)) + 1 =
        ((3 * ((b + 1) % (2 * B)) + 1 : ℕ) : ZMod (6 * B)) by push_cast; ring,
      ZMod.val_natCast_of_lt (by omega)]
  simp only [torusRhom3_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
  rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; rw [hv0]; exact ⟨by omega, by omega, rfl⟩
  · right; right; rw [hv1]; exact ⟨by omega, by omega, Or.inl rfl⟩
  · right; right; rw [hv1]; exact ⟨by omega, by omega, Or.inr rfl⟩
  · right; left; rw [hv2]; exact ⟨by omega, by omega, rfl⟩

private lemma torusCent_disj {A B : ℕ} (hB : 1 ≤ B)
    {x₁ b₁ x₂ b₂ : ℕ} (hx1 : x₁ < 2 * A) (hb1 : b₁ < 2 * B)
    (hx2 : x₂ < 2 * A) (hb2 : b₂ < 2 * B)
    (hp1 : (x₁ + b₁) % 2 = 0) (hp2 : (x₂ + b₂) % 2 = 0) (hNe : (x₁, b₁) ≠ (x₂, b₂)) :
    Disjoint (torusRhom3 (2 * A) (6 * B) (x₁ : ZMod (2 * A)) ((3 * b₁ + 2 : ℕ) : ZMod (6 * B)))
      (torusRhom3 (2 * A) (6 * B) (x₂ : ZMod (2 * A)) ((3 * b₂ + 2 : ℕ) : ZMod (6 * B))) := by
  have hModB : (b₁ + 1) % (2 * B) = (b₂ + 1) % (2 * B) → b₁ = b₂ := fun hE ↦ by
    by_cases h1 : b₁ + 1 < 2 * B <;> by_cases h2 : b₂ + 1 < 2 * B
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hE; omega
    · rw [Nat.mod_eq_of_lt h1, show b₂ + 1 = 2 * B by omega, Nat.mod_self] at hE; omega
    · rw [show b₁ + 1 = 2 * B by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hE; omega
    · omega
  let pi : ZMod (2 * A) →+* ZMod 2 := ZMod.castHom ⟨A, rfl⟩ (ZMod 2)
  have hPi : ∀ n : ℕ, pi (n : ZMod (2 * A)) = (n : ZMod 2) := fun n ↦ by simp [pi]
  rw [Finset.disjoint_left]; intro ⟨vx, vy⟩ h1 h2; apply hNe
  rcases mem_torusCent_elim hB hb1 h1 with ⟨_, _, hx_1⟩ | ⟨_, _, hx_1⟩ | ⟨_, _, hx_1⟩ <;>
    rcases mem_torusCent_elim hB hb2 h2 with ⟨_, _, hx_2⟩ | ⟨_, _, hx_2⟩ | ⟨_, _, hx_2⟩ <;>
    try omega
  · exact Prod.ext (zmod_natCast_inj hx1 hx2 (hx_1.symm.trans hx_2)) (by omega)
  · have hEqX := congrArg (· - 1) (hx_1.symm.trans hx_2)
    rw [add_sub_cancel_right, add_sub_cancel_right] at hEqX
    exact Prod.ext (zmod_natCast_inj hx1 hx2 hEqX) (hModB (by omega))
  · have hb : b₁ = b₂ := hModB (by omega)
    have hMod : (x₁ : ZMod 2) = (x₂ : ZMod 2) := by
      rw [← ZMod.natCast_mod x₁ 2, ← ZMod.natCast_mod x₂ 2, show x₁ % 2 = x₂ % 2 by omega]
    have hNe1 : ∀ a c : ℕ, (a : ZMod 2) = (c : ZMod 2) →
        (a : ZMod (2 * A)) ≠ (c : ZMod (2 * A)) + 1 := fun a c hE hC ↦ by
      have h := congrArg pi hC; rw [map_add, map_one, hPi, hPi, hE] at h
      have h01 := congrArg (· - (c : ZMod 2)) h
      rw [sub_self, add_sub_cancel_left] at h01; exact absurd h01 (by decide)
    rcases hx_1 with hx_1 | hx_1 <;> rcases hx_2 with hx_2 | hx_2
    · exact Prod.ext (zmod_natCast_inj hx1 hx2 (hx_1.symm.trans hx_2)) hb
    · exact absurd (hx_1.symm.trans hx_2) (hNe1 x₁ x₂ hMod)
    · exact absurd (hx_2.symm.trans hx_1) (hNe1 x₂ x₁ hMod.symm)
    · have hEqX := congrArg (· - 1) (hx_1.symm.trans hx_2)
      rw [add_sub_cancel_right, add_sub_cancel_right] at hEqX
      exact Prod.ext (zmod_natCast_inj hx1 hx2 hEqX) hb

private def torusCornGroup (A B : ℕ) (p : ℕ × ℕ) :
    Finset (Finset (ZMod (2 * A) × ZMod (6 * B))) :=
  {torusRhom1 (2 * A) (6 * B) (p.1 : ZMod (2 * A)) ((3 * p.2 : ℕ) : ZMod (6 * B)),
   torusRhom2 (2 * A) (6 * B) ((p.1 : ZMod (2 * A)) - 2) ((3 * p.2 : ℕ) : ZMod (6 * B)),
   torusRhom1 (2 * A) (6 * B) ((p.1 : ZMod (2 * A)) - 1) ((3 * p.2 + 2 : ℕ) : ZMod (6 * B)),
   torusRhom2 (2 * A) (6 * B) (p.1 : ZMod (2 * A)) ((3 * p.2 + 2 : ℕ) : ZMod (6 * B))}

private lemma torusCorn_mem_winningSets {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) {x₀ b : ℕ}
    {e : Finset (ZMod (2 * A) × ZMod (6 * B))} (he : e ∈ torusCornGroup A B (x₀, b)) :
    e ∈ (toroidalRhombusGridGame (2 * A) (6 * B)).winningSets := by
  simp only [torusCornGroup, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact torusRhom1_mem_winningSets (by omega) (by omega) _ _
  · exact torusRhom2_mem_winningSets (by omega) (by omega) _ _
  · exact torusRhom1_mem_winningSets (by omega) (by omega) _ _
  · exact torusRhom2_mem_winningSets (by omega) (by omega) _ _

private lemma torusZMod_3b_ne_2 {B : ℕ} {b₁ b₂ : ℕ} (hb1 : b₁ < 2 * B) (hb2 : b₂ < 2 * B) :
    ((3 * b₁ : ℕ) : ZMod (6 * B)) ≠ ((3 * b₂ + 2 : ℕ) : ZMod (6 * B)) := fun hEq ↦ by
  have : NeZero (6 * B) := ⟨by omega⟩; have hv := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt (by omega : 3 * b₁ < 6 * B),
    ZMod.val_natCast_of_lt (by omega : 3 * b₂ + 2 < 6 * B)] at hv; omega

private lemma torusCorn_disj {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B)
    {x₁ b₁ x₂ b₂ : ℕ} (hx1 : x₁ < 2 * A) (hb1 : b₁ < 2 * B)
    (hx2 : x₂ < 2 * A) (hb2 : b₂ < 2 * B) (hNe : (x₁, b₁) ≠ (x₂, b₂)) :
    Disjoint (torusCornGroup A B (x₁, b₁)) (torusCornGroup A B (x₂, b₂)) := by
  have hR3 : 3 ≤ 2 * A := by omega
  have hC3 : 3 ≤ 6 * B := by omega
  have hY0 : ((3 * b₁ : ℕ) : ZMod (6 * B)) = ((3 * b₂ : ℕ) : ZMod (6 * B)) → b₁ = b₂ :=
    fun h ↦ by have := zmod_natCast_inj (by omega : 3 * b₁ < 6 * B) (by omega) h; omega
  have hY2 : ((3 * b₁ + 2 : ℕ) : ZMod (6 * B)) = ((3 * b₂ + 2 : ℕ) : ZMod (6 * B)) → b₁ = b₂ :=
    fun h ↦ by have := zmod_natCast_inj (by omega : 3 * b₁ + 2 < 6 * B) (by omega) h; omega
  rw [Finset.disjoint_left]; intro e he1 he2; apply hNe
  simp only [torusCornGroup, Finset.mem_insert, Finset.mem_singleton] at he1 he2
  rcases he1 with rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h | h
  · obtain ⟨hx, hy⟩ := (torusRhom1_inj hR3 hC3).mp h
    exact Prod.ext (zmod_natCast_inj hx1 hx2 hx) (hY0 hy)
  · exact absurd h (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · exact absurd ((torusRhom1_inj hR3 hC3).mp h).2 (torusZMod_3b_ne_2 hb1 hb2)
  · exact absurd h (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · exact absurd h.symm (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · obtain ⟨hx, hy⟩ := (torusRhom2_inj hR3 hC3).mp h
    have hx' := congrArg (· + 2) hx; rw [sub_add_cancel, sub_add_cancel] at hx'
    exact Prod.ext (zmod_natCast_inj hx1 hx2 hx') (hY0 hy)
  · exact absurd h.symm (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · exact absurd ((torusRhom2_inj hR3 hC3).mp h).2 (torusZMod_3b_ne_2 hb1 hb2)
  · exact absurd ((torusRhom1_inj hR3 hC3).mp h).2.symm (torusZMod_3b_ne_2 hb2 hb1)
  · exact absurd h (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · obtain ⟨hx, hy⟩ := (torusRhom1_inj hR3 hC3).mp h
    have hx' := congrArg (· + 1) hx; rw [sub_add_cancel, sub_add_cancel] at hx'
    exact Prod.ext (zmod_natCast_inj hx1 hx2 hx') (hY2 hy)
  · exact absurd h (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · exact absurd h.symm (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · exact absurd ((torusRhom2_inj hR3 hC3).mp h).2.symm (torusZMod_3b_ne_2 hb2 hb1)
  · exact absurd h.symm (torusRhom1_ne_torusRhom2 hR3 _ _ _ _)
  · obtain ⟨hx, hy⟩ := (torusRhom2_inj hR3 hC3).mp h
    exact Prod.ext (zmod_natCast_inj hx1 hx2 hx) (hY2 hy)

private lemma torusCorn_no_pair {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B) {x₀ b : ℕ}
    (hp : (x₀ + b) % 2 = 1) {e : Finset (ZMod (2 * A) × ZMod (6 * B))}
    (he : e ∈ torusCornGroup A B (x₀, b)) {v : ZMod (2 * A) × ZMod (6 * B)}
    (hv : v ∈ e) (hfv : torusRhomS1Inv A B v ∈ e) : False := by
  have hNo : ∀ d < 3, ∀ rx ry : ℤ,
      e = torusRhomByDir (2 * A) (6 * B) d (rx : ZMod (2 * A)) (ry : ZMod (6 * B)) →
      rhomByDir d rx ry ∈ cornerGroup (x₀ : ℤ) (b : ℤ) → False := fun d hd rx ry hE hM ↦
    torusRhomByDir_no_pair_of_planar hA hB hd
      (fun p hp' ↦ cornerGroup_no_pair (by omega) hM hp') (hE ▸ hv) (hE ▸ hfv)
  simp only [torusCornGroup, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact hNo 0 (by omega) (x₀ : ℤ) (3 * (b : ℤ))
      (by dsimp [torusRhomByDir]; push_cast; rfl) (by simp [cornerGroup, rhomByDir])
  · exact hNo 1 (by omega) ((x₀ : ℤ) - 2) (3 * (b : ℤ))
      (by dsimp [torusRhomByDir]; push_cast; rfl) (by simp [cornerGroup, rhomByDir])
  · exact hNo 0 (by omega) ((x₀ : ℤ) - 1) (3 * (b : ℤ) + 2)
      (by dsimp [torusRhomByDir]; push_cast; rfl) (by simp [cornerGroup, rhomByDir])
  · exact hNo 1 (by omega) (x₀ : ℤ) (3 * (b : ℤ) + 2)
      (by dsimp [torusRhomByDir]; push_cast; rfl) (by simp [cornerGroup, rhomByDir])

private lemma torusCorn_three_good {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B) {x₀ b : ℕ}
    (hb : b < 2 * B) (hp : (x₀ + b) % 2 = 1) {M : Finset (ZMod (2 * A) × ZMod (6 * B))}
    (hM : (torusRhomS1Pairing A B hA hB).IsTransversal M) :
    3 ≤ ((torusCornGroup A B (x₀, b)).filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
  have hR3 : 3 ≤ 2 * A := by omega
  have hC3 : 3 ≤ 6 * B := by omega
  let X : ZMod (2 * A) := (x₀ : ZMod (2 * A))
  let Y : ZMod (6 * B) := ((3 * b : ℕ) : ZMod (6 * B))
  let c₁ := torusRhom1 (2 * A) (6 * B) X Y; let c₂ := torusRhom2 (2 * A) (6 * B) (X - 2) Y
  let c₃ := torusRhom1 (2 * A) (6 * B) (X - 1) (Y + 2)
  let c₄ := torusRhom2 (2 * A) (6 * B) X (Y + 2)
  have hY2 : ((3 * b + 2 : ℕ) : ZMod (6 * B)) = Y + 2 := by dsimp [Y]; push_cast; ring
  rw [show torusCornGroup A B (x₀, b) = {c₁, c₂, c₃, c₄} by
    dsimp [torusCornGroup, c₁, c₂, c₃, c₄, X, Y]; rw [hY2]]
  have h13 : c₁ ≠ c₃ := fun h ↦
    torusZMod_3b_ne_2 hb hb (by simpa [Y, hY2] using ((torusRhom1_inj hR3 hC3).mp h).2)
  have h24 : c₂ ≠ c₄ := fun h ↦
    torusZMod_3b_ne_2 hb hb (by simpa [Y, hY2] using ((torusRhom2_inj hR3 hC3).mp h).2)
  have ha3 : (X, Y + 2) ∈ c₃ := by
    rw [show X = (X - 1) + 1 by ring]
    exact mem_torusRhom1.mpr (Or.inr (Or.inl rfl))
  have hb2 : (X, Y + 1) ∈ c₂ := by
    rw [show X = (X - 2) + 2 by ring]
    exact mem_torusRhom2.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hv1 : (X - 1, Y) ∈ c₂ := by
    rw [show X - 1 = (X - 2) + 1 by ring]
    exact mem_torusRhom2.mpr (Or.inr (Or.inl rfl))
  have hu3 : (X, Y + 3) ∈ c₃ := by
    rw [show X = (X - 1) + 1 by ring, show Y + 3 = (Y + 2) + 1 by ring]
    exact mem_torusRhom1.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hv3 : (X + 1, Y + 3) ∈ c₄ := by
    rw [show Y + 3 = (Y + 2) + 1 by ring]
    exact mem_torusRhom2.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hInvAB : torusRhomS1Inv A B (X, Y + 2) = (X, Y + 1) := by
    simpa [torusProj, X, Y, rhomS1Inv_row2] using
      torusRhomS1Inv_proj (by omega : 1 ≤ A) hB ((x₀ : ℤ), 3 * (b : ℤ) + 2)
  have hInv1 : torusRhomS1Inv A B (X, Y) = (X - 1, Y) := by
    simpa [torusProj, X, Y, rhomS1Inv_row0_odd (x₀ : ℤ) (b : ℤ) (by omega)] using
      torusRhomS1Inv_proj (by omega : 1 ≤ A) hB ((x₀ : ℤ), 3 * (b : ℤ))
  have hInv3 : torusRhomS1Inv A B (X, Y + 3) = (X + 1, Y + 3) := by
    have hR := rhomS1Inv_row0_even (x₀ : ℤ) ((b : ℤ) + 1) (by omega)
    rw [show 3 * ((b : ℤ) + 1) = 3 * (b : ℤ) + 3 by ring] at hR
    simpa [torusProj, X, Y, hR] using
      torusRhomS1Inv_proj (by omega : 1 ≤ A) hB ((x₀ : ℤ), 3 * (b : ℤ) + 3)
  have hBnd := mem_torusGridBoard (by omega : 0 < 2 * A) (by omega : 0 < 6 * B)
  have hab := mem_or_inv_mem_of_isTransversal hM (hBnd _) (by rw [hInvAB]; exact hBnd _)
  have h1 := mem_or_inv_mem_of_isTransversal hM (hBnd _) (by rw [hInv1]; exact hBnd _)
  have h3 := mem_or_inv_mem_of_isTransversal hM (hBnd _) (by rw [hInv3]; exact hBnd _)
  rw [hInvAB] at hab; rw [hInv1] at h1; rw [hInv3] at h3
  exact three_good_of_corner_pairs (torusRhom1_ne_torusRhom2 hR3 _ _ _ _) h13
    (torusRhom1_ne_torusRhom2 hR3 _ _ _ _) (torusRhom1_ne_torusRhom2 hR3 _ _ _ _).symm h24
    (torusRhom1_ne_torusRhom2 hR3 _ _ _ _) ha3 (mem_torusRhom2.mpr (Or.inl rfl))
    (mem_torusRhom1.mpr (Or.inr (Or.inr (Or.inl rfl)))) hb2
    (mem_torusRhom1.mpr (Or.inl rfl)) hv1 hu3 hv3 hab h1 h3

private lemma card_parityFilter (A B r : ℕ) (hr : r < 2) :
    ((Finset.range (2 * A) ×ˢ Finset.range (2 * B)).filter
      (fun p ↦ (p.1 + p.2) % 2 = r)).card = 2 * (A * B) := by
  let g : ℕ × ℕ → ℕ × ℕ := fun q ↦ (2 * q.1 + (r + q.2) % 2, q.2)
  have hEq : (Finset.range (2 * A) ×ˢ Finset.range (2 * B)).filter (fun p ↦ (p.1 + p.2) % 2 = r) =
      (Finset.range A ×ˢ Finset.range (2 * B)).image g := by
    ext ⟨x, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, Prod.exists, g]
    refine ⟨fun ⟨⟨hx, hb⟩, hp⟩ ↦ ⟨x / 2, b, ⟨by omega, hb⟩, Prod.ext (by omega) rfl⟩,
      fun ⟨a, b', ⟨ha, hb'⟩, hE⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hE; exact ⟨⟨by omega, hb'⟩, by omega⟩
  rw [hEq, Finset.card_image_of_injOn (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hE ↦ by
    simp only [g, Prod.mk.injEq] at hE; ext <;> omega),
    Finset.card_product, Finset.card_range, Finset.card_range]; ring

private lemma torusS1_easyCard {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B) :
    26 * (A * B) ≤ ((toroidalRhombusGridGame (2 * A) (6 * B)).winningSets.filter
      (fun e ↦ ∃ v ∈ e, torusRhomS1Inv A B v ∈ e)).card := by
  have hR3 : 3 ≤ 2 * A := by omega
  have hC3 : 3 ≤ 6 * B := by omega
  let f : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Finset (ZMod (2 * A) × ZMod (6 * B)) := fun z ↦
    torusRhomByDir (2 * A) (6 * B) z.2.1 ((2 * z.1.1 + z.2.2.1 : ℕ) : ZMod (2 * A))
      ((6 * z.1.2 + z.2.2.2 : ℕ) : ZMod (6 * B))
  let S := (Finset.range A ×ˢ Finset.range B) ×ˢ baseEasyIdx
  have hSCard : S.card = 26 * (A * B) := by simp [S, Finset.card_product, baseEasyIdx_card]; ring
  have hInj : Set.InjOn f S := fun z₁ hz1 z₂ hz2 hEq ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1.2).1; have h2 := (Finset.mem_filter.mp hz2.2).1
    simp only [Finset.mem_product, Finset.mem_range] at h1 h2
    obtain ⟨hd, hx, hy⟩ := (torusRhomByDir_inj hR3 hC3 h1.1 h2.1).mp hEq
    have hx' := zmod_natCast_inj (by omega : 2 * z₁.1.1 + z₁.2.2.1 < 2 * A) (by omega) hx
    have hy' := zmod_natCast_inj (by omega : 6 * z₁.1.2 + z₁.2.2.2 < 6 * B) (by omega) hy
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext hd (Prod.ext (by omega) (by omega)))
  have hSub : S.image f ⊆ (toroidalRhombusGridGame (2 * A) (6 * B)).winningSets.filter
      (fun e ↦ ∃ v ∈ e, torusRhomS1Inv A B v ∈ e) := fun e he ↦ by
    obtain ⟨⟨⟨a, b⟩, ⟨d, dx, dy⟩⟩, hMem, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, v, hv, hfv⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hMem).2
    obtain ⟨w, hw, hfw⟩ := rhomByDir_shift_pair (a := a) (b := b) ⟨v, hv, hfv⟩
    refine Finset.mem_filter.mpr
      ⟨torusRhomByDir_mem_winningSets (by omega) (by omega) _ _,
        torusProj (2 * A) (6 * B) w, ?_, ?_⟩
    · dsimp only [f]; simpa [Nat.cast_add, Nat.cast_mul, add_comm, add_left_comm] using
        torusProj_mem_torusRhomByDir (R := 2 * A) (C := 6 * B) hw
    · dsimp only [f]; rw [torusRhomS1Inv_proj (by omega) hB]
      simpa [Nat.cast_add, Nat.cast_mul, add_comm, add_left_comm] using
        torusProj_mem_torusRhomByDir (R := 2 * A) (C := 6 * B) hfw
  rw [← hSCard, ← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub

private lemma torusS1_cent_intInQ {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B) :
    let I_cent := (Finset.range (2 * A) ×ˢ Finset.range (2 * B)).filter
      (fun p ↦ (p.1 + p.2) % 2 = 0)
    let W_cent := I_cent.image (fun p ↦
      torusRhom3 (2 * A) (6 * B) (p.1 : ZMod (2 * A)) ((3 * p.2 + 2 : ℕ) : ZMod (6 * B)))
    W_cent.biUnion id ⊆
      ((torusRhomS1Pairing A B hA hB).pairs.filter (· ⊆ W_cent.biUnion id)).biUnion id := by
  intro I_cent W_cent w hw
  let centFn : ℕ × ℕ → Finset (ZMod (2 * A) × ZMod (6 * B)) := fun p ↦
    torusRhom3 (2 * A) (6 * B) (p.1 : ZMod (2 * A)) ((3 * p.2 + 2 : ℕ) : ZMod (6 * B))
  obtain ⟨e, heC, hwe⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨⟨x, b⟩, hxb, rfl⟩ := Finset.mem_image.mp heC
  have hf := Finset.mem_filter.mp hxb
  have hImg : (centralRhom (x : ℤ) (b : ℤ)).image (torusProj (2 * A) (6 * B)) = centFn (x, b) := by
    dsimp only [centFn]; rw [torusProj_centralRhom]; push_cast; rfl
  change w ∈ centFn (x, b) at hwe; rw [← hImg] at hwe
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hwe
  obtain ⟨u', b', _, _, _, _, hp', hv'⟩ :=
    centralRhom_partners (u := (x : ℤ)) (b := (b : ℤ)) (by omega) hv
  let x' : ℕ := (u' % ((2 * A : ℕ) : ℤ)).toNat; let b'' : ℕ := (b' % ((2 * B : ℕ) : ℤ)).toNat
  have hx'Z : (x' : ℤ) = u' % ((2 * A : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg u' (by omega))
  have hb''Z : (b'' : ℤ) = b' % ((2 * B : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg b' (by omega))
  have hx'Lt : x' < 2 * A := by
    have := Int.emod_lt_of_pos u' (by omega : 0 < ((2 * A : ℕ) : ℤ)); omega
  have hb''Lt : b'' < 2 * B := by
    have := Int.emod_lt_of_pos b' (by omega : 0 < ((2 * B : ℕ) : ℤ)); omega
  let k₁ : ℤ := u' / ((2 * A : ℕ) : ℤ); let k₂ : ℤ := b' / ((2 * B : ℕ) : ℤ)
  have hq1 : u' = 2 * ((A : ℤ) * k₁) + (x' : ℤ) := by
    rw [hx'Z]; dsimp [k₁]; nth_rw 1 [← Int.mul_ediv_add_emod u' ((2 * A : ℕ) : ℤ)]; push_cast; ring
  have hq2 : b' = 2 * ((B : ℤ) * k₂) + (b'' : ℤ) := by
    rw [hb''Z]; dsimp [k₂]; nth_rw 1 [← Int.mul_ediv_add_emod b' ((2 * B : ℕ) : ℤ)]; push_cast; ring
  have hInCent : centFn (x', b'') ∈ W_cent :=
    Finset.mem_image.mpr ⟨(x', b''), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx'Lt, Finset.mem_range.mpr hb''Lt⟩,
        by omega⟩, rfl⟩
  have hv'Mem : torusRhomS1Inv A B (torusProj (2 * A) (6 * B) v) ∈ centFn (x', b'') := by
    rw [torusRhomS1Inv_proj (by omega) hB]
    have hImg' : (centralRhom u' b').image (torusProj (2 * A) (6 * B)) = centFn (x', b'') := by
      rw [torusProj_centralRhom]
      have hX : (u' : ZMod (2 * A)) = (x' : ZMod (2 * A)) := by
        have hEq : u' = ((2 * A : ℕ) : ℤ) * k₁ + (x' : ℤ) := by rw [hq1]; push_cast; ring
        rw [hEq, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, zero_add, Int.cast_natCast]
      have hY : ((3 * b' + 2 : ℤ) : ZMod (6 * B)) = ((3 * b'' + 2 : ℕ) : ZMod (6 * B)) := by
        have hEq : 3 * b' + 2 = ((6 * B : ℕ) : ℤ) * k₂ + ((3 * b'' + 2 : ℕ) : ℤ) := by
          rw [hq2]; push_cast; ring
        rw [hEq, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, zero_add, Int.cast_natCast]
      dsimp only [centFn]; rw [hX, hY]
    rw [← hImg']; exact Finset.mem_image_of_mem _ hv'
  have hBnd := mem_torusGridBoard (by omega : 0 < 2 * A) (by omega : 0 < 6 * B)
  refine Finset.mem_biUnion.mpr ⟨{torusProj (2 * A) (6 * B) v,
      torusRhomS1Inv A B (torusProj (2 * A) (6 * B) v)},
    Finset.mem_filter.mpr ⟨pair_mem_pairingOfGlobalInvolution _ _ _ _ (hBnd _) (hBnd _),
      fun z hz ↦ ?_⟩, Finset.mem_insert_self _ _⟩
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact Finset.mem_biUnion.mpr ⟨centFn (x, b), heC, by
      dsimp only [id]; rw [← hImg]; exact Finset.mem_image_of_mem _ hv⟩
  · rw [Finset.mem_singleton.mp hz']
    exact Finset.mem_biUnion.mpr ⟨centFn (x', b''), hInCent, hv'Mem⟩

/-- **Theorem 11 on the Toroidal Rhombus Grid**:
on `toroidalRhombusGridGame (2 * A) (6 * B)` ($A \ge 2, B \ge 1$) of $n = 36 A B$ rhombi,
$11 n \le 12 \cdot \mathrm{SC}_2(\mathcal{G}, 1)$, $11 n \le 12 \cdot \mathrm{SC}(\mathcal{G}, 1)$,
and $11 n / 12 \le \mathrm{SC}_2(\mathcal{G}, 1)$ with zero boundary error. -/
theorem thm_rhom_pairing_s1_torus {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B) :
    11 * (toroidalRhombusGridGame (2 * A) (6 * B)).numWinningSets ≤
      12 * (toroidalRhombusGridGame (2 * A) (6 * B)).pairingScore 1 ∧
    11 * (toroidalRhombusGridGame (2 * A) (6 * B)).numWinningSets ≤
      12 * (toroidalRhombusGridGame (2 * A) (6 * B)).score 1 ∧
    11 * ((toroidalRhombusGridGame (2 * A) (6 * B)).numWinningSets : ℝ) / 12 ≤
      ((toroidalRhombusGridGame (2 * A) (6 * B)).pairingScore 1 : ℝ) := by
  have hR3 : 3 ≤ 2 * A := by omega
  have hC3 : 3 ≤ 6 * B := by omega
  have hNum : (toroidalRhombusGridGame (2 * A) (6 * B)).numWinningSets = 36 * (A * B) := by
    rw [toroidalRhombusGridGame_numWinningSets hR3 hC3]; ring
  have hLow : 33 * (A * B) ≤ (toroidalRhombusGridGame (2 * A) (6 * B)).pairingScore 1 := by
    refine (toroidalRhombusGridGame (2 * A) (6 * B)).le_pairingScore_of_pairing 1
      (torusRhomS1Pairing A B hA hB) fun M _ hM ↦ ?_
    let P := torusRhomS1Pairing A B hA hB
    let W_easy := (toroidalRhombusGridGame (2 * A) (6 * B)).winningSets.filter
      (fun e ↦ ∃ v ∈ e, torusRhomS1Inv A B v ∈ e)
    let I_cent := (Finset.range (2 * A) ×ˢ Finset.range (2 * B)).filter
      (fun p ↦ (p.1 + p.2) % 2 = 0)
    let centFn : ℕ × ℕ → Finset (ZMod (2 * A) × ZMod (6 * B)) := fun p ↦
      torusRhom3 (2 * A) (6 * B) (p.1 : ZMod (2 * A)) ((3 * p.2 + 2 : ℕ) : ZMod (6 * B))
    let W_cent := I_cent.image centFn
    let I_odd := (Finset.range (2 * A) ×ˢ Finset.range (2 * B)).filter
      (fun p ↦ (p.1 + p.2) % 2 = 1)
    let W_corn := I_odd.biUnion (torusCornGroup A B)
    have hICentCard : I_cent.card = 2 * (A * B) := card_parityFilter A B 0 (by omega)
    have hIOddCard : I_odd.card = 2 * (A * B) := card_parityFilter A B 1 (by omega)
    have hCentDisj : ∀ e₁ ∈ W_cent, ∀ e₂ ∈ W_cent, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
      intro e₁ h1 e₂ h2 hNe
      obtain ⟨⟨x₁, b₁⟩, hp1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨x₂, b₂⟩, hp2, rfl⟩ := Finset.mem_image.mp h2
      have hf1 := Finset.mem_filter.mp hp1; have hf2 := Finset.mem_filter.mp hp2
      have hr1 := Finset.mem_product.mp hf1.1; have hr2 := Finset.mem_product.mp hf2.1
      simp only [Finset.mem_range] at hr1 hr2
      exact torusCent_disj hB hr1.1 hr1.2 hr2.1 hr2.2 hf1.2 hf2.2
        fun hEq ↦ hNe (by simp only [Prod.mk.injEq] at hEq; simp [centFn, hEq.1, hEq.2])
    have hCentInj : Set.InjOn centFn I_cent := fun ⟨x₁, b₁⟩ hp1 ⟨x₂, b₂⟩ hp2 hEq ↦ by
      have hr1 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).1
      have hr2 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).1
      simp only [Finset.mem_range] at hr1 hr2
      obtain ⟨hx, hy⟩ := (torusRhom3_inj hR3 hC3).mp hEq
      have hx' := zmod_natCast_inj hr1.1 hr2.1 hx
      have hy' := zmod_natCast_inj (by omega : 3 * b₁ + 2 < 6 * B) (by omega) hy
      ext <;> omega
    have hWCentCard : W_cent.card = 2 * (A * B) := by
      rw [Finset.card_image_of_injOn hCentInj, hICentCard]
    have hEasyGood :
        W_easy ⊆ (toroidalRhombusGridGame (2 * A) (6 * B)).goodWinningSets 1 M := fun e he ↦ by
      obtain ⟨heW, v, hve, hfv⟩ := Finset.mem_filter.mp he
      exact PositionalGame.mem_goodWinningSets.mpr ⟨heW, one_le_card_inter_of_pair hM
        ((toroidalRhombusGridGame (2 * A) (6 * B)).winningSets_subset_board e heW) hve hfv⟩
    have hEasyCard : 26 * (A * B) ≤ W_easy.card := torusS1_easyCard hA hB
    have hCentGood : A * B ≤ (W_cent.filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
      have hBnd := cent_good_of_disjoint_pairs P hM W_cent W_cent Finset.Subset.rfl hCentDisj
        (fun e he ↦ by
          obtain ⟨⟨x, b⟩, _, rfl⟩ := Finset.mem_image.mp he; exact card_torusRhom3 hR3 hC3 _ _)
        (torusS1_cent_intInQ hA hB)
      omega
    have hCornGood : 6 * (A * B) ≤ (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
      have hBnd := biUnion_good_card_le I_odd
        (fun p ↦ (torusCornGroup A B p).filter (fun e ↦ 1 ≤ (e ∩ M).card))
        (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)) 3
        (fun ⟨_, _⟩ hp1 ⟨_, _⟩ hp2 hne ↦ by
          have hr1 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).1
          have hr2 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).1
          simp only [Finset.mem_range] at hr1 hr2
          exact (torusCorn_disj hA hB hr1.1 hr1.2 hr2.1 hr2.2 hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (fun e he ↦ by
          obtain ⟨p, hp, heG⟩ := Finset.mem_biUnion.mp he
          obtain ⟨heG, hg⟩ := Finset.mem_filter.mp heG
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, heG⟩, hg⟩)
        (fun ⟨_, _⟩ hp ↦ by
          have hf := Finset.mem_filter.mp hp
          have hr := Finset.mem_product.mp hf.1; simp only [Finset.mem_range] at hr
          exact torusCorn_three_good hA hB hr.2 hf.2 hM)
      omega
    have hCentSubG : W_cent.filter (fun e ↦ 1 ≤ (e ∩ M).card) ⊆
        (toroidalRhombusGridGame (2 * A) (6 * B)).goodWinningSets 1 M := fun e he ↦ by
      obtain ⟨heC, hGood⟩ := Finset.mem_filter.mp he
      obtain ⟨⟨x, b⟩, _, rfl⟩ := Finset.mem_image.mp heC
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨torusRhom3_mem_winningSets (by omega) (by omega) _ _, hGood⟩
    have hCornSubG : W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card) ⊆
        (toroidalRhombusGridGame (2 * A) (6 * B)).goodWinningSets 1 M := fun e he ↦ by
      obtain ⟨heC, hGood⟩ := Finset.mem_filter.mp he
      obtain ⟨⟨x₀, b⟩, _, heG⟩ := Finset.mem_biUnion.mp heC
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨torusCorn_mem_winningSets (by omega) hB heG, hGood⟩
    have hDisjEC : Disjoint W_easy (W_cent.filter (fun e ↦ 1 ≤ (e ∩ M).card)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, v, hve, hfv⟩ := Finset.mem_filter.mp h1
      obtain ⟨⟨x, b⟩, hxb, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
      have hf := Finset.mem_filter.mp hxb
      have hEq : centFn (x, b) = torusRhomByDir (2 * A) (6 * B) 2
          (((x : ℤ) : ZMod (2 * A))) (((3 * (b : ℤ) + 2 : ℤ) : ZMod (6 * B))) := by
        dsimp [centFn, torusRhomByDir]; push_cast; rfl
      rw [hEq] at hve hfv
      exact torusRhomByDir_no_pair_of_planar hA hB (d := 2) (by omega)
        (fun p hp ↦ centralRhom_no_pair (by omega) hp) hve hfv
    have hDisjEK : Disjoint W_easy (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, v, hve, hfv⟩ := Finset.mem_filter.mp h1
      obtain ⟨⟨x₀, b⟩, hp, heG⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
      exact torusCorn_no_pair hA hB (Finset.mem_filter.mp hp).2 heG hve hfv
    have hDisjCK : Disjoint (W_cent.filter (fun e ↦ 1 ≤ (e ∩ M).card))
        (W_corn.filter (fun e ↦ 1 ≤ (e ∩ M).card)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨⟨x, b'⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
      obtain ⟨⟨x₀, b⟩, _, heG⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
      simp only [torusCornGroup, Finset.mem_insert, Finset.mem_singleton] at heG
      rcases heG with hEq | hEq | hEq | hEq
      · exact torusRhom1_ne_torusRhom3 hC3 _ _ _ _ hEq.symm
      · exact torusRhom2_ne_torusRhom3 hR3 _ _ _ _ hEq.symm
      · exact torusRhom1_ne_torusRhom3 hC3 _ _ _ _ hEq.symm
      · exact torusRhom2_ne_torusRhom3 hR3 _ _ _ _ hEq.symm
    have hU := card_add_add_le_of_disjoint hEasyGood hCentSubG hCornSubG hDisjEC hDisjEK hDisjCK
    rw [← PositionalGame.terminalScore_def] at hU; omega
  have hP : 11 * (toroidalRhombusGridGame (2 * A) (6 * B)).numWinningSets ≤
      12 * (toroidalRhombusGridGame (2 * A) (6 * B)).pairingScore 1 := by omega
  have hS := hP.trans (Nat.mul_le_mul_left 12
    ((toroidalRhombusGridGame (2 * A) (6 * B)).obs_two_pairingScore_le 1))
  have hNat : ((11 * (toroidalRhombusGridGame (2 * A) (6 * B)).numWinningSets : ℕ) : ℝ) ≤
      ((12 * (toroidalRhombusGridGame (2 * A) (6 * B)).pairingScore 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hP
  push_cast at hNat; exact ⟨hP, hS, by linarith⟩

end Papers.arxiv_2603_05007
