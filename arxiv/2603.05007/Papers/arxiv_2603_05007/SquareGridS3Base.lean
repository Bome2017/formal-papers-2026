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
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps
public import Papers.arxiv_2603_05007.SquareGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.3 (Part 1): Recursive Fractal Pairing and Theorem 8 ($s = 3$, $n / 8 + o(n)$)

This module formalizes Theorem 8 from Section 4.3 of Duchêne,
Gledel, and Stojaković (`arXiv:2603.05007v1`) on the canonical planar square grid `squareGridGame`,
while the $G_{3, 5}$ Lemma (`lem:G35`) and Theorem 10 live in
`Papers.arxiv_2603_05007.SquareGridS3`:

- **Recursive $3 \times 3$ Fractal Pairing (Figure 7)**: `fractalBlockBoard`,
  `fractalBlockSquares`, `fractalBlockCorners`, and `fractalBlockPairing`.
- **Core Induction (`fractalBlockPairing_goodSquares_ge`)**: every transversal of
  `fractalBlockPairing L x0 y0` scores at least $(9^L - 1) / 8$ unit squares (and $(9^L - 1) / 8
  + 1$ whenever at least $3$ of the $4$ outer corners are claimed).
- **Theorem 8**:
  - `thm_fractal_pairing_pow`: $(n - 1) / 8 \le \mathrm{SC}_2(G_{3^L + 1, 3^L + 1}, 3)$.
  - `thm_fractal_pairing_planar`: explicit boundary bound on general `squareGridGame R C`.
  - `thm_fractal_pairing_asymptotic`: asymptotic $\mathrm{SC}_2(G_{R, C}, 3) \ge (1/8 -
    \varepsilon) n$ for sufficiently large $R, C$.

## Main declarations

- `Papers.arxiv_2603_05007.fractalBlockBoard`
- `Papers.arxiv_2603_05007.fractalBlockSquares`
- `Papers.arxiv_2603_05007.fractalBlockCorners`
- `Papers.arxiv_2603_05007.fractalBlockPairing`
- `Papers.arxiv_2603_05007.fractalBlockPairing_goodSquares_ge`
- `Papers.arxiv_2603_05007.thm_fractal_pairing_pow`
- `Papers.arxiv_2603_05007.thm_fractal_pairing_planar`
- `Papers.arxiv_2603_05007.thm_fractal_pairing_asymptotic`

## Source correspondence

- `main_journal.tex`, Section 4.3 (`Square with s=3`, lines
  494–530) and Figure 7 (`figures/squares-s3-pairing-new.pdf`,
  `figures/squares-s3-colored-new.pdf`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

private def pairOfPartialInv {V : Type*} [DecidableEq V] (B : Finset V) (f : V → V)
    (hClosed : ∀ v ∈ B, f v ∈ B) (hInv : ∀ v ∈ B, f (f v) = v) : Pairing B where
  pairs := (B.filter (fun v ↦ f v ≠ v)).image (fun v ↦ ({v, f v} : Finset V))
  subset_board p hp x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    have hvB := (Finset.mem_filter.mp hv).1
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hvB
    · rw [Finset.mem_singleton.mp hx']; exact hClosed v hvB
  card_eq_two p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.card_pair (Finset.mem_filter.mp hv).2.symm
  pairwiseDisjoint p hp q hq hpq := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have huB := (Finset.mem_filter.mp hu).1
    have hvB := (Finset.mem_filter.mp hv).1
    have hEq : ∀ w ∈ B, ∀ z ∈ ({w, f w} : Finset V), ({w, f w} : Finset V) = {z, f z} := by
      intro w hw z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rfl
      · rw [Finset.mem_singleton.mp hz', hInv w hw, Finset.pair_comm]
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hzu hzv
    exact hpq ((hEq u huB z hzu).trans (hEq v hvB z hzv).symm)

private lemma mem_pairOfPartialInv_pairs {V : Type*} [DecidableEq V] (B : Finset V) (f : V → V)
    (hClosed : ∀ v ∈ B, f v ∈ B) (hInv : ∀ v ∈ B, f (f v) = v) {v : V} (hv : v ∈ B)
    (hNe : f v ≠ v) : ({v, f v} : Finset V) ∈ (pairOfPartialInv B f hClosed hInv).pairs :=
  Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hNe⟩, rfl⟩

private def step3 (a b : ℕ) : ℕ × ℕ :=
  match a % 3, b % 3 with
  | 1, 0 => (a + 1, b)
  | 2, 0 => (a - 1, b)
  | 0, 1 => (a, b + 1)
  | 0, 2 => (a, b - 1)
  | 1, 1 => (a + 1, b + 1)
  | 2, 2 => (a - 1, b - 1)
  | 1, 2 => (a + 1, b - 1)
  | 2, 1 => (a - 1, b + 1)
  | _, _ => (a, b)

private lemma step3_invol (a b : ℕ) : step3 (step3 a b).1 (step3 a b).2 = (a, b) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · simp [step3, ha, hb]
  · simp [step3, ha, hb, show (b + 1) % 3 = 2 from by omega]
  · simp [step3, ha, hb, show (b - 1) % 3 = 1 from by omega]; omega
  · simp [step3, ha, hb, show (a + 1) % 3 = 2 from by omega]
  · simp [step3, ha, hb, show (a + 1) % 3 = 2 from by omega,
      show (b + 1) % 3 = 2 from by omega]
  · simp [step3, ha, hb, show (a + 1) % 3 = 2 from by omega,
      show (b - 1) % 3 = 1 from by omega]; omega
  · simp [step3, ha, hb, show (a - 1) % 3 = 1 from by omega]; omega
  · simp [step3, ha, hb, show (a - 1) % 3 = 1 from by omega,
      show (b + 1) % 3 = 2 from by omega]; omega
  · simp [step3, ha, hb, show (a - 1) % 3 = 1 from by omega,
      show (b - 1) % 3 = 1 from by omega]; omega

private lemma step3_eq_self_iff (a b : ℕ) : step3 a b = (a, b) ↔ a % 3 = 0 ∧ b % 3 = 0 := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [step3, ha, hb, Prod.mk.injEq] <;> omega

private lemma step3_le {A B a b : ℕ} (ha : a ≤ 3 * A) (hb : b ≤ 3 * B) :
    (step3 a b).1 ≤ 3 * A ∧ (step3 a b).2 ≤ 3 * B := by
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha3 with ha3 | ha3 | ha3 <;> rcases hb3 with hb3 | hb3 | hb3 <;>
    simp [step3, ha3, hb3] <;> omega

private lemma step3_shift (i j a b : ℕ) :
    step3 (3 * i + a) (3 * j + b) = (3 * i + (step3 a b).1, 3 * j + (step3 a b).2) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hModA : (3 * i + a) % 3 = a % 3 := by omega
  have hModB : (3 * j + b) % 3 = b % 3 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [step3, hModA, hModB, ha, hb, Prod.mk.injEq] <;> omega

private def fractalMate : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, u, v => (u, v)
  | L + 1, u, v =>
    if 3 ^ L ∣ u ∧ 3 ^ L ∣ v then
      let r := step3 (u / 3 ^ L) (v / 3 ^ L)
      (r.1 * 3 ^ L, r.2 * 3 ^ L)
    else
      fractalMate L u v

private lemma fractalMate_fixed_of_dvd {k L u v : ℕ} (hk : k ≤ L) (hu : 3 ^ L ∣ u)
    (hv : 3 ^ L ∣ v) : fractalMate k u v = (u, v) := by
  induction k with
  | zero => rfl
  | succ k _ =>
    have hPow : 3 ^ (k + 1) ∣ 3 ^ L := Nat.pow_dvd_pow 3 hk
    have hu1 : 3 ^ (k + 1) ∣ u := hPow.trans hu
    have hv1 : 3 ^ (k + 1) ∣ v := hPow.trans hv
    have hu0 : 3 ^ k ∣ u := (Nat.pow_dvd_pow 3 (by omega)).trans hu1
    have hv0 : 3 ^ k ∣ v := (Nat.pow_dvd_pow 3 (by omega)).trans hv1
    have hs : 0 < 3 ^ k := by positivity
    obtain ⟨au, rfl⟩ := hu1
    obtain ⟨bv, rfl⟩ := hv1
    have hEqU : 3 ^ (k + 1) * au / 3 ^ k = 3 * au := by
      rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ hs]
    have hEqV : 3 ^ (k + 1) * bv / 3 ^ k = 3 * bv := by
      rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ hs]
    have hSt : step3 (3 * au) (3 * bv) = (3 * au, 3 * bv) :=
      (step3_eq_self_iff _ _).mpr ⟨by omega, by omega⟩
    dsimp only [fractalMate]
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hu0, hv0⟩ h'), hEqU, hEqV, hSt]
    ext <;> ring

private lemma fractalMate_eq_self_iff {L u v : ℕ} :
    fractalMate L u v = (u, v) ↔ 3 ^ L ∣ u ∧ 3 ^ L ∣ v := by
  induction L with
  | zero => simp [fractalMate]
  | succ L ih =>
    dsimp only [fractalMate]
    by_cases h : 3 ^ L ∣ u ∧ 3 ^ L ∣ v
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      obtain ⟨⟨au, rfl⟩, ⟨bv, rfl⟩⟩ := h
      have hs : 0 < 3 ^ L := by positivity
      have hDu : (3 ^ L * au) / 3 ^ L = au := Nat.mul_div_cancel_left au hs
      have hDv : (3 ^ L * bv) / 3 ^ L = bv := Nat.mul_div_cancel_left bv hs
      rw [hDu, hDv, Prod.mk.injEq]
      have hMul : ∀ x y : ℕ, x * 3 ^ L = 3 ^ L * y ↔ x = y := fun x y ↦ by
        rw [mul_comm (3 ^ L) y, mul_eq_mul_right_iff]; simp
      rw [hMul _ au, hMul _ bv, ← Prod.mk.injEq, step3_eq_self_iff]
      have hd3 : ∀ x, 3 ^ (L + 1) ∣ 3 ^ L * x ↔ x % 3 = 0 := fun x ↦ by
        rw [pow_succ, mul_dvd_mul_iff_left (Nat.ne_of_gt hs), Nat.dvd_iff_mod_eq_zero]
      rw [hd3 au, hd3 bv]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), ih]
      refine ⟨fun hL ↦ absurd hL h, fun hS ↦ ?_⟩
      have hPow : 3 ^ L ∣ 3 ^ (L + 1) := Nat.pow_dvd_pow 3 (by omega)
      exact absurd ⟨hPow.trans hS.1, hPow.trans hS.2⟩ h

private lemma fractalMate_invol (L u v : ℕ) :
    fractalMate L (fractalMate L u v).1 (fractalMate L u v).2 = (u, v) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    dsimp only [fractalMate]
    by_cases h : 3 ^ L ∣ u ∧ 3 ^ L ∣ v
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      have hs : 0 < 3 ^ L := by positivity
      let r := step3 (u / 3 ^ L) (v / 3 ^ L)
      have hDvd : 3 ^ L ∣ r.1 * 3 ^ L ∧ 3 ^ L ∣ r.2 * 3 ^ L :=
        ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩
      dsimp only []
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hDvd h')]
      change (let q := step3 ((r.1 * 3 ^ L) / 3 ^ L) ((r.2 * 3 ^ L) / 3 ^ L);
        (q.1 * 3 ^ L, q.2 * 3 ^ L)) = (u, v)
      rw [Nat.mul_div_cancel r.1 hs, Nat.mul_div_cancel r.2 hs, step3_invol]
      ext <;> exact Nat.div_mul_cancel (by first | exact h.1 | exact h.2)
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      let p := fractalMate L u v
      have hpNot : ¬ (3 ^ L ∣ p.1 ∧ 3 ^ L ∣ p.2) := by
        intro hp
        have hFix : fractalMate L p.1 p.2 = p := fractalMate_fixed_of_dvd le_rfl hp.1 hp.2
        have hEq : (u, v) = p := ih.symm.trans hFix
        rw [← hEq] at hp
        exact h hp
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hpNot)]
      exact ih

private lemma fractalMate_le {L A B u v : ℕ} (hu : u ≤ A * 3 ^ L) (hv : v ≤ B * 3 ^ L) :
    (fractalMate L u v).1 ≤ A * 3 ^ L ∧ (fractalMate L u v).2 ≤ B * 3 ^ L := by
  induction L generalizing A B with
  | zero => exact ⟨hu, hv⟩
  | succ L ih =>
    have hA : A * 3 ^ (L + 1) = (3 * A) * 3 ^ L := by rw [pow_succ']; ring
    have hB : B * 3 ^ (L + 1) = (3 * B) * 3 ^ L := by rw [pow_succ']; ring
    rw [hA] at hu; rw [hB] at hv; rw [hA, hB]
    dsimp only [fractalMate]
    by_cases h : 3 ^ L ∣ u ∧ 3 ^ L ∣ v
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      have hs : 0 < 3 ^ L := by positivity
      have ha : u / 3 ^ L ≤ 3 * A := Nat.div_le_of_le_mul (by linarith)
      have hb : v / 3 ^ L ≤ 3 * B := Nat.div_le_of_le_mul (by linarith)
      have hSt := step3_le ha hb
      exact ⟨Nat.mul_le_mul_right _ hSt.1, Nat.mul_le_mul_right _ hSt.2⟩
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      exact ih hu hv

private lemma fractalMate_shift {L i j u v : ℕ} (hNot : ¬ (3 ^ L ∣ u ∧ 3 ^ L ∣ v)) :
    fractalMate L (i * 3 ^ L + u) (j * 3 ^ L + v) =
      (i * 3 ^ L + (fractalMate L u v).1, j * 3 ^ L + (fractalMate L u v).2) := by
  induction L generalizing i j with
  | zero => exact absurd ⟨one_dvd u, one_dvd v⟩ hNot
  | succ L ih =>
    dsimp only [fractalMate]
    have hs : 0 < 3 ^ L := by positivity
    by_cases h : 3 ^ L ∣ u ∧ 3 ^ L ∣ v
    · have hPow : 3 ^ L ∣ 3 ^ (L + 1) := Nat.pow_dvd_pow 3 (by omega)
      have hSh : 3 ^ L ∣ i * 3 ^ (L + 1) + u ∧ 3 ^ L ∣ j * 3 ^ (L + 1) + v :=
        ⟨dvd_add (hPow.trans (dvd_mul_left _ _)) h.1,
         dvd_add (hPow.trans (dvd_mul_left _ _)) h.2⟩
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hSh h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      have hDiv : ∀ k x, (k * 3 ^ (L + 1) + x) / 3 ^ L = 3 * k + x / 3 ^ L := fun k x ↦ by
        rw [show k * 3 ^ (L + 1) + x = x + (3 * k) * 3 ^ L by rw [pow_succ']; ring,
          Nat.add_mul_div_right _ _ hs, add_comm]
      rw [hDiv i u, hDiv j v, step3_shift]
      ext <;> (dsimp only []; rw [add_mul, pow_succ']; ring)
    · have hNotSh : ¬ (3 ^ L ∣ i * 3 ^ (L + 1) + u ∧ 3 ^ L ∣ j * 3 ^ (L + 1) + v) := by
        intro ⟨h1, h2⟩
        have hPow : 3 ^ L ∣ 3 ^ (L + 1) := Nat.pow_dvd_pow 3 (by omega)
        have hu : 3 ^ L ∣ u := (Nat.dvd_add_right (hPow.trans (dvd_mul_left _ _))).mp h1
        have hv : 3 ^ L ∣ v := (Nat.dvd_add_right (hPow.trans (dvd_mul_left _ _))).mp h2
        exact h ⟨hu, hv⟩
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hNotSh),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      rw [show i * 3 ^ (L + 1) + u = (3 * i) * 3 ^ L + u by rw [pow_succ']; ring,
        show j * 3 ^ (L + 1) + v = (3 * j) * 3 ^ L + v by rw [pow_succ']; ring]
      have hIH := ih h (i := 3 * i) (j := 3 * j)
      rw [hIH]
      ext <;> (dsimp only []; rw [pow_succ']; ring)

private lemma fractalMate_succ_shift {L i j u v : ℕ} (hNot : ¬ (3 ^ L ∣ u ∧ 3 ^ L ∣ v)) :
    fractalMate (L + 1) (i * 3 ^ L + u) (j * 3 ^ L + v) =
      (i * 3 ^ L + (fractalMate L u v).1, j * 3 ^ L + (fractalMate L u v).2) := by
  have hNotSh : ¬ (3 ^ L ∣ i * 3 ^ L + u ∧ 3 ^ L ∣ j * 3 ^ L + v) := fun ⟨h1, h2⟩ ↦
    hNot ⟨(Nat.dvd_add_right (dvd_mul_left _ _)).mp h1,
      (Nat.dvd_add_right (dvd_mul_left _ _)).mp h2⟩
  dsimp only [fractalMate]
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hNotSh)]
  exact fractalMate_shift hNot

/-- The $(3^L + 1) \times (3^L + 1)$ vertex board of a level-$L$ square block anchored at
`(x0, y0) : ℤ × ℤ`. -/
def fractalBlockBoard (L : ℕ) (x0 y0 : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range (3 ^ L + 1) ×ˢ Finset.range (3 ^ L + 1)).image
    (fun p ↦ (x0 + p.1, y0 + p.2))

/-- Definitional unfolding of `fractalBlockBoard`. -/
lemma fractalBlockBoard_def (L : ℕ) (x0 y0 : ℤ) :
    fractalBlockBoard L x0 y0 =
      (Finset.range (3 ^ L + 1) ×ˢ Finset.range (3 ^ L + 1)).image
        (fun p ↦ (x0 + p.1, y0 + p.2)) := by rfl

@[simp, grind =]
lemma mem_fractalBlockBoard {L : ℕ} {x0 y0 : ℤ} {v : ℤ × ℤ} :
    v ∈ fractalBlockBoard L x0 y0 ↔
      x0 ≤ v.1 ∧ v.1 ≤ x0 + ((3 ^ L : ℕ) : ℤ) ∧
      y0 ≤ v.2 ∧ v.2 ≤ y0 + ((3 ^ L : ℕ) : ℤ) := by
  simp only [fractalBlockBoard_def, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  refine ⟨by rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨by omega, by omega, by omega, by omega⟩,
    fun ⟨hx0, hx1, hy0, hy1⟩ ↦ ⟨(v.1 - x0).toNat, (v.2 - y0).toNat, ⟨by omega, by omega⟩,
      by ext <;> simp <;> omega⟩⟩

/-- The $9^L$ unit squares inside the level-$L$ square block anchored at `(x0, y0)`. -/
def fractalBlockSquares (L : ℕ) (x0 y0 : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.range (3 ^ L) ×ˢ Finset.range (3 ^ L)).image
    (fun p ↦ unitSquare (x0 + p.1) (y0 + p.2))

/-- Definitional unfolding of `fractalBlockSquares`. -/
lemma fractalBlockSquares_def (L : ℕ) (x0 y0 : ℤ) :
    fractalBlockSquares L x0 y0 =
      (Finset.range (3 ^ L) ×ˢ Finset.range (3 ^ L)).image
        (fun p ↦ unitSquare (x0 + p.1) (y0 + p.2)) := by rfl

@[simp, grind =]
lemma mem_fractalBlockSquares {L : ℕ} {x0 y0 : ℤ} {sq : Finset (ℤ × ℤ)} :
    sq ∈ fractalBlockSquares L x0 y0 ↔
      ∃ a : ℕ, a < 3 ^ L ∧ ∃ b : ℕ, b < 3 ^ L ∧ unitSquare (x0 + a) (y0 + b) = sq := by
  simp only [fractalBlockSquares_def, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  tauto

/-- The $4$ outer corner vertices of a level-$L$ square block anchored at `(x0, y0)`. -/
def fractalBlockCorners (L : ℕ) (x0 y0 : ℤ) : Finset (ℤ × ℤ) :=
  {(x0, y0), (x0 + ((3 ^ L : ℕ) : ℤ), y0),
   (x0, y0 + ((3 ^ L : ℕ) : ℤ)), (x0 + ((3 ^ L : ℕ) : ℤ), y0 + ((3 ^ L : ℕ) : ℤ))}

/-- Definitional unfolding of `fractalBlockCorners`. -/
lemma fractalBlockCorners_def (L : ℕ) (x0 y0 : ℤ) :
    fractalBlockCorners L x0 y0 =
      {(x0, y0), (x0 + ((3 ^ L : ℕ) : ℤ), y0),
       (x0, y0 + ((3 ^ L : ℕ) : ℤ)), (x0 + ((3 ^ L : ℕ) : ℤ), y0 + ((3 ^ L : ℕ) : ℤ))} := by rfl

@[simp, grind =]
lemma mem_fractalBlockCorners {L : ℕ} {x0 y0 : ℤ} {v : ℤ × ℤ} :
    v ∈ fractalBlockCorners L x0 y0 ↔
      v = (x0, y0) ∨ v = (x0 + ((3 ^ L : ℕ) : ℤ), y0) ∨
      v = (x0, y0 + ((3 ^ L : ℕ) : ℤ)) ∨
      v = (x0 + ((3 ^ L : ℕ) : ℤ), y0 + ((3 ^ L : ℕ) : ℤ)) := by
  simp [fractalBlockCorners_def]

private def fractalBlockInv (L : ℕ) (x0 y0 : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  if x0 ≤ v.1 ∧ y0 ≤ v.2 then
    let r := fractalMate L (v.1 - x0).toNat (v.2 - y0).toNat
    (x0 + r.1, y0 + r.2)
  else
    v

private lemma fractalBlockInv_closed (L : ℕ) (x0 y0 : ℤ) :
    ∀ v ∈ fractalBlockBoard L x0 y0, fractalBlockInv L x0 y0 v ∈ fractalBlockBoard L x0 y0 := by
  intro v hv
  rw [mem_fractalBlockBoard] at hv ⊢
  dsimp only [fractalBlockInv]
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hv.1, hv.2.2.1⟩ h')]
  have hr := fractalMate_le (L := L) (A := 1) (B := 1) (u := (v.1 - x0).toNat)
    (v := (v.2 - y0).toNat) (by omega) (by omega)
  simp only [one_mul] at hr
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma fractalBlockInv_invol (L : ℕ) (x0 y0 : ℤ) :
    ∀ v ∈ fractalBlockBoard L x0 y0,
      fractalBlockInv L x0 y0 (fractalBlockInv L x0 y0 v) = v := by
  intro v hv
  rw [mem_fractalBlockBoard] at hv
  simp only [fractalBlockInv, hv.1, hv.2.2.1, and_self, ↓reduceIte]
  have hNonneg : x0 ≤ x0 + ((fractalMate L (v.1 - x0).toNat (v.2 - y0).toNat).1 : ℤ) ∧
      y0 ≤ y0 + ((fractalMate L (v.1 - x0).toNat (v.2 - y0).toNat).2 : ℤ) :=
    ⟨by omega, by omega⟩
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hNonneg h')]
  have hSub1 : (x0 + ((fractalMate L (v.1 - x0).toNat (v.2 - y0).toNat).1 : ℤ) - x0).toNat =
      (fractalMate L (v.1 - x0).toNat (v.2 - y0).toNat).1 := by omega
  have hSub2 : (y0 + ((fractalMate L (v.1 - x0).toNat (v.2 - y0).toNat).2 : ℤ) - y0).toNat =
      (fractalMate L (v.1 - x0).toNat (v.2 - y0).toNat).2 := by omega
  rw [hSub1, hSub2, fractalMate_invol]
  ext <;> dsimp <;> omega

/-- The recursive $3 \times 3$ fractal pairing (Figure 7) on a $3^L \times 3^L$ square block
`fractalBlockBoard L x0 y0`, pairing all vertices except the $4$ outer corners. -/
def fractalBlockPairing (L : ℕ) (x0 y0 : ℤ) : Pairing (fractalBlockBoard L x0 y0) :=
  pairOfPartialInv (fractalBlockBoard L x0 y0) (fractalBlockInv L x0 y0)
    (fractalBlockInv_closed L x0 y0) (fractalBlockInv_invol L x0 y0)

private lemma fractalBlockPairing_def (L : ℕ) (x0 y0 : ℤ) :
    (fractalBlockPairing L x0 y0).pairs =
      ((fractalBlockBoard L x0 y0).filter
        (fun v ↦ fractalBlockInv L x0 y0 v ≠ v)).image
          (fun v ↦ ({v, fractalBlockInv L x0 y0 v} : Finset (ℤ × ℤ))) := by rfl

private lemma fractalBlockInv_apply_nat (L : ℕ) (x0 y0 : ℤ) (u v : ℕ) :
    fractalBlockInv L x0 y0 (x0 + u, y0 + v) =
      (x0 + (fractalMate L u v).1, y0 + (fractalMate L u v).2) := by
  dsimp only [fractalBlockInv]
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨by omega, by omega⟩ h')]
  simp

private lemma fractalBlockPairing_subblock_transversal {L : ℕ} {x0 y0 : ℤ} {M : Finset (ℤ × ℤ)}
    (hM : (fractalBlockPairing (L + 1) x0 y0).IsTransversal M) {i j : ℕ} (hi : i < 3)
    (hj : j < 3) :
    (fractalBlockPairing L (x0 + i * ((3 ^ L : ℕ) : ℤ))
      (y0 + j * ((3 ^ L : ℕ) : ℤ))).IsTransversal M := by
  intro p hp
  rw [fractalBlockPairing_def] at hp
  obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hvB, hvNe⟩ := Finset.mem_filter.mp hvF
  rw [mem_fractalBlockBoard] at hvB
  let s : ℤ := ((3 ^ L : ℕ) : ℤ)
  change x0 + ↑i * s ≤ v.1 ∧ v.1 ≤ x0 + ↑i * s + s ∧
    y0 + ↑j * s ≤ v.2 ∧ v.2 ≤ y0 + ↑j * s + s at hvB
  let u := (v.1 - (x0 + i * s)).toNat
  let w := (v.2 - (y0 + j * s)).toNat
  have huLe : u ≤ 3 ^ L := Int.toNat_le.mpr (by change v.1 - (x0 + i * s) ≤ s; omega)
  have hwLe : w ≤ 3 ^ L := Int.toNat_le.mpr (by change v.2 - (y0 + j * s) ≤ s; omega)
  have hvEq : v = (x0 + i * s + u, y0 + j * s + w) := by
    ext <;> dsimp [u, w] <;> omega
  have hInvL : fractalBlockInv L (x0 + i * s) (y0 + j * s) v =
      (x0 + i * s + (fractalMate L u w).1, y0 + j * s + (fractalMate L u w).2) := by
    rw [hvEq]; exact fractalBlockInv_apply_nat L (x0 + i * s) (y0 + j * s) u w
  have hMateNe : fractalMate L u w ≠ (u, w) := by
    intro hEq; apply hvNe; rw [hInvL, hEq, ← hvEq]
  have hNotDvd : ¬ (3 ^ L ∣ u ∧ 3 ^ L ∣ w) := fun h ↦
    hMateNe (fractalMate_eq_self_iff.mpr h)
  have h3s : ((3 ^ (L + 1) : ℕ) : ℤ) = 3 * s := by dsimp only [s]; push_cast; rw [pow_succ']
  have hvB' : v ∈ fractalBlockBoard (L + 1) x0 y0 := by
    rw [mem_fractalBlockBoard, h3s]
    have hu0 : (0 : ℤ) ≤ u := by positivity
    have hw0 : (0 : ℤ) ≤ w := by positivity
    have huL' : (u : ℤ) ≤ s := by dsimp only [s]; exact_mod_cast huLe
    have hwL' : (w : ℤ) ≤ s := by dsimp only [s]; exact_mod_cast hwLe
    have hV1 : v.1 = x0 + (i : ℤ) * s + u := congrArg Prod.fst hvEq
    have hV2 : v.2 = y0 + (j : ℤ) * s + w := congrArg Prod.snd hvEq
    have hsPos : (0 : ℤ) ≤ s := by dsimp only [s]; positivity
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hInvS : fractalBlockInv (L + 1) x0 y0 v =
      fractalBlockInv L (x0 + i * s) (y0 + j * s) v := by
    have hvEq' : v = (x0 + ((i * 3 ^ L + u : ℕ) : ℤ), y0 + ((j * 3 ^ L + w : ℕ) : ℤ)) := by
      rw [hvEq]; dsimp only [s]; push_cast; ext <;> ring
    calc fractalBlockInv (L + 1) x0 y0 v
        = fractalBlockInv (L + 1) x0 y0
            (x0 + ((i * 3 ^ L + u : ℕ) : ℤ), y0 + ((j * 3 ^ L + w : ℕ) : ℤ)) := by rw [hvEq']
      _ = (x0 + ((i * 3 ^ L + (fractalMate L u w).1 : ℕ) : ℤ),
            y0 + ((j * 3 ^ L + (fractalMate L u w).2 : ℕ) : ℤ)) := by
          rw [fractalBlockInv_apply_nat, fractalMate_succ_shift hNotDvd]
      _ = (x0 + i * s + (fractalMate L u w).1, y0 + j * s + (fractalMate L u w).2) := by
          dsimp only [s]; push_cast; ext <;> ring
      _ = fractalBlockInv L (x0 + i * s) (y0 + j * s) v := hInvL.symm
  have hvNe' : fractalBlockInv (L + 1) x0 y0 v ≠ v := by
    rw [hInvS]; exact hvNe
  have hMem : ({v, fractalBlockInv (L + 1) x0 y0 v} : Finset (ℤ × ℤ)) ∈
      (fractalBlockPairing (L + 1) x0 y0).pairs :=
    mem_pairOfPartialInv_pairs _ _ _ _ hvB' hvNe'
  rw [← hInvS]; exact hM _ hMem

private lemma fractalBlockPairing_succ_coarse_pair (L : ℕ) (x0 y0 : ℤ)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ≤ 3) (hb₁ : b₁ ≤ 3) (hSt : step3 a₁ b₁ = (a₂, b₂))
    (hNe : (a₁, b₁) ≠ (a₂, b₂)) :
    ({(x0 + a₁ * ((3 ^ L : ℕ) : ℤ), y0 + b₁ * ((3 ^ L : ℕ) : ℤ)),
      (x0 + a₂ * ((3 ^ L : ℕ) : ℤ), y0 + b₂ * ((3 ^ L : ℕ) : ℤ))} : Finset (ℤ × ℤ)) ∈
        (fractalBlockPairing (L + 1) x0 y0).pairs := by
  let s := 3 ^ L
  have hs : 0 < s := by positivity
  let v : ℤ × ℤ := (x0 + ((a₁ * s : ℕ) : ℤ), y0 + ((b₁ * s : ℕ) : ℤ))
  have h3s : ((3 ^ (L + 1) : ℕ) : ℤ) = 3 * (s : ℤ) := by
    dsimp only [s]; rw [pow_succ', Nat.cast_mul]; norm_num
  have hvB : v ∈ fractalBlockBoard (L + 1) x0 y0 := by
    rw [mem_fractalBlockBoard, h3s]
    have hs0 : (0 : ℤ) ≤ s := by positivity
    dsimp only [v]; push_cast
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hMate : fractalMate (L + 1) (a₁ * s) (b₁ * s) = (a₂ * s, b₂ * s) := by
    dsimp only [fractalMate, s] at *
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩ h'),
      Nat.mul_div_cancel _ hs, Nat.mul_div_cancel _ hs, hSt]
  have hInv : fractalBlockInv (L + 1) x0 y0 v =
      (x0 + ((a₂ * s : ℕ) : ℤ), y0 + ((b₂ * s : ℕ) : ℤ)) := by
    dsimp only [v]
    rw [fractalBlockInv_apply_nat, hMate]
  have hInvNe : fractalBlockInv (L + 1) x0 y0 v ≠ v := by
    rw [hInv]; intro hEq; apply hNe
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
    dsimp only [v] at h1 h2
    have hA : a₂ * s = a₁ * s := by omega
    have hB : b₂ * s = b₁ * s := by omega
    ext <;> exact (Nat.mul_right_cancel hs (by assumption)).symm
  have hMem := mem_pairOfPartialInv_pairs _ _ (fractalBlockInv_closed (L + 1) x0 y0)
    (fractalBlockInv_invol (L + 1) x0 y0) hvB hInvNe
  rw [hInv] at hMem
  dsimp only [v, s] at hMem
  rw [Nat.cast_mul, Nat.cast_mul] at hMem
  exact hMem

private lemma eight_dvd_nine_pow_sub_one (L : ℕ) : 8 ∣ 9 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨q, hq⟩ := ih
    have hGe : 1 ≤ 9 ^ L := Nat.one_le_pow L 9 (by omega)
    refine ⟨9 * q + 1, ?_⟩
    rw [pow_succ']
    omega

/-- **Fractal Pairing Block Theorem (Theorem 8 core induction)**: for any level $L \ge 0$, any
anchor $(x_0, y_0) \in \mathbb{Z}^2$, and any transversal $M$ of `fractalBlockPairing L x0 y0`:
1. at least $(9^L - 1) / 8$ of the $9^L$ unit squares in `fractalBlockSquares L x0 y0` contain
   at least $3$ vertices of $M$;
2. if additionally at least $3$ of the $4$ outer corners `fractalBlockCorners L x0 y0` belong to
   $M$, then at least $(9^L - 1) / 8 + 1$ squares contain at least $3$ vertices of $M$. -/
theorem fractalBlockPairing_goodSquares_ge (L : ℕ) (x0 y0 : ℤ) {M : Finset (ℤ × ℤ)}
    (hM : (fractalBlockPairing L x0 y0).IsTransversal M) :
    (9 ^ L - 1) / 8 ≤
      ((fractalBlockSquares L x0 y0).filter (fun sq ↦ 3 ≤ (sq ∩ M).card)).card ∧
    (3 ≤ (fractalBlockCorners L x0 y0 ∩ M).card →
      (9 ^ L - 1) / 8 + 1 ≤
        ((fractalBlockSquares L x0 y0).filter (fun sq ↦ 3 ≤ (sq ∩ M).card)).card) := by
  induction L generalizing x0 y0 with
  | zero =>
    constructor
    · simp
    · intro h3
      have hSq : unitSquare x0 y0 ∈
          (fractalBlockSquares 0 x0 y0).filter (fun sq ↦ 3 ≤ (sq ∩ M).card) := by
        rw [Finset.mem_filter, mem_fractalBlockSquares]
        refine ⟨⟨0, by simp, 0, by simp, by simp⟩, ?_⟩
        simpa [unitSquare_def, fractalBlockCorners_def] using h3
      exact Finset.card_pos.mpr ⟨_, hSq⟩
  | succ L ih =>
    let s : ℤ := ((3 ^ L : ℕ) : ℤ)
    have hsPos : 0 < s := by dsimp only [s]; positivity
    let subG (p : ℕ × ℕ) : Finset (Finset (ℤ × ℤ)) :=
      (fractalBlockSquares L (x0 + p.1 * s) (y0 + p.2 * s)).filter
        (fun sq ↦ 3 ≤ (sq ∩ M).card)
    let I : Finset (ℕ × ℕ) := Finset.range 3 ×ˢ Finset.range 3
    have hSub : I.biUnion subG ⊆
        (fractalBlockSquares (L + 1) x0 y0).filter (fun sq ↦ 3 ≤ (sq ∩ M).card) := by
      intro sq hsq
      obtain ⟨⟨i, j⟩, hij, hsq'⟩ := Finset.mem_biUnion.mp hsq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      obtain ⟨hsqMem, hCard⟩ := Finset.mem_filter.mp hsq'
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_fractalBlockSquares.mp hsqMem
      refine Finset.mem_filter.mpr ⟨mem_fractalBlockSquares.mpr ?_, hCard⟩
      refine ⟨i * 3 ^ L + a, ?_, j * 3 ^ L + b, ?_, ?_⟩
      · rw [pow_succ']; nlinarith [hij.1]
      · rw [pow_succ']; nlinarith [hij.2]
      · dsimp only [s]; push_cast; ring_nf
    have hDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint subG := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
      change Disjoint (subG (i₁, j₁)) (subG (i₂, j₂))
      rw [Finset.disjoint_left]; intro sq h1 h2
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_fractalBlockSquares.mp (Finset.mem_filter.mp h1).1
      obtain ⟨a₂, ha₂, b₂, hb₂, hEq⟩ := mem_fractalBlockSquares.mp (Finset.mem_filter.mp h2).1
      rw [unitSquare_inj] at hEq
      have hX : (i₁ : ℤ) * s + (a₁ : ℤ) = (i₂ : ℤ) * s + (a₂ : ℤ) := by linarith [hEq.1]
      have hY : (j₁ : ℤ) * s + (b₁ : ℤ) = (j₂ : ℤ) * s + (b₂ : ℤ) := by linarith [hEq.2]
      have ha₁' : (a₁ : ℤ) < s := by dsimp only [s]; exact_mod_cast ha₁
      have ha₂' : (a₂ : ℤ) < s := by dsimp only [s]; exact_mod_cast ha₂
      have hb₁' : (b₁ : ℤ) < s := by dsimp only [s]; exact_mod_cast hb₁
      have hb₂' : (b₂ : ℤ) < s := by dsimp only [s]; exact_mod_cast hb₂
      have hiEq : i₁ = i₂ := by
        by_contra h
        rcases lt_or_gt_of_ne h with hLt | hGt
        · have : (i₁ : ℤ) + 1 ≤ i₂ := by omega
          nlinarith
        · have : (i₂ : ℤ) + 1 ≤ i₁ := by omega
          nlinarith
      have hjEq : j₁ = j₂ := by
        by_contra h
        rcases lt_or_gt_of_ne h with hLt | hGt
        · have : (j₁ : ℤ) + 1 ≤ j₂ := by omega
          nlinarith
        · have : (j₂ : ℤ) + 1 ≤ j₁ := by omega
          nlinarith
      exact hne (Prod.ext hiEq hjEq)
    have hSumLe : ∑ p ∈ I, (subG p).card ≤
        ((fractalBlockSquares (L + 1) x0 y0).filter (fun sq ↦ 3 ≤ (sq ∩ M).card)).card := by
      rw [← Finset.card_biUnion hDisj]
      exact Finset.card_le_card hSub
    let q : ℕ := (9 ^ L - 1) / 8
    have hDiv8 : 9 ^ L - 1 = 8 * q := by
      obtain ⟨m, hm⟩ := eight_dvd_nine_pow_sub_one L
      dsimp only [q]; rw [hm, Nat.mul_div_right _ (by omega)]
    have h9Pos : 1 ≤ 9 ^ L := Nat.one_le_pow L 9 (by omega)
    have hSuccQ : (9 ^ (L + 1) - 1) / 8 = 9 * q + 1 := by
      have hEq : 9 ^ (L + 1) - 1 = 8 * (9 * q + 1) := by rw [pow_succ']; omega
      rw [hEq, Nat.mul_div_right _ (by omega)]
    have hSubIH : ∀ i < 3, ∀ j < 3,
        q ≤ (subG (i, j)).card ∧
          (3 ≤ (fractalBlockCorners L (x0 + i * s) (y0 + j * s) ∩ M).card →
            q + 1 ≤ (subG (i, j)).card) := fun i hi j hj ↦
      ih (x0 + i * s) (y0 + j * s) (fractalBlockPairing_subblock_transversal hM hi hj)
    have hPair : ∀ {a₁ b₁ a₂ b₂ : ℕ}, a₁ ≤ 3 → b₁ ≤ 3 → step3 a₁ b₁ = (a₂, b₂) →
        (a₁, b₁) ≠ (a₂, b₂) →
        (x0 + a₁ * s, y0 + b₁ * s) ∈ M ∨ (x0 + a₂ * s, y0 + b₂ * s) ∈ M :=
      fun ha₁ hb₁ hSt hNe ↦ by
        obtain ⟨w, hw⟩ := hM _ (fractalBlockPairing_succ_coarse_pair L x0 y0 ha₁ hb₁ hSt hNe)
        obtain ⟨hwP, hwM⟩ := Finset.mem_inter.mp hw
        rcases Finset.mem_insert.mp hwP with hw1 | hw'
        · rw [hw1] at hwM; exact Or.inl hwM
        · rw [Finset.mem_singleton.mp hw'] at hwM; exact Or.inr hwM
    have hP1 := hPair (a₁ := 1) (b₁ := 0) (a₂ := 2) (b₂ := 0) (by omega) (by omega)
      (by simp [step3]) (by decide)
    have hP2 := hPair (a₁ := 1) (b₁ := 3) (a₂ := 2) (b₂ := 3) (by omega) (by omega)
      (by simp [step3]) (by decide)
    have hP3 := hPair (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 2) (by omega) (by omega)
      (by simp [step3]) (by decide)
    have hP4 := hPair (a₁ := 3) (b₁ := 1) (a₂ := 3) (b₂ := 2) (by omega) (by omega)
      (by simp [step3]) (by decide)
    have hP5 := hPair (a₁ := 1) (b₁ := 1) (a₂ := 2) (b₂ := 2) (by omega) (by omega)
      (by simp [step3]) (by decide)
    have hP6 := hPair (a₁ := 1) (b₁ := 2) (a₂ := 2) (b₂ := 1) (by omega) (by omega)
      (by simp [step3]) (by decide)
    have hCornerMem : ∀ (a b : ℤ) (v : ℤ × ℤ), v ∈ fractalBlockCorners L a b ↔
        v = (a, b) ∨ v = (a + s, b) ∨ v = (a, b + s) ∨ v = (a + s, b + s) :=
      fun _ _ _ ↦ mem_fractalBlockCorners
    have hThreeC : ∀ {a b : ℤ} {p₁ p₂ p₃ : ℤ × ℤ}, p₁ ∈ M → p₂ ∈ M → p₃ ∈ M →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        p₁ ∈ fractalBlockCorners L a b → p₂ ∈ fractalBlockCorners L a b →
        p₃ ∈ fractalBlockCorners L a b →
        3 ≤ (fractalBlockCorners L a b ∩ M).card := by
      intro a b p₁ p₂ p₃ hp₁M hp₂M hp₃M h12 h13 h23 hp₁C hp₂C hp₃C
      have hSubC : ({p₁, p₂, p₃} : Finset (ℤ × ℤ)) ⊆ fractalBlockCorners L a b ∩ M := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hp₁C, hp₁M⟩
        · exact Finset.mem_inter.mpr ⟨hp₂C, hp₂M⟩
        · exact Finset.mem_inter.mpr ⟨hp₃C, hp₃M⟩
      have hC3 : ({p₁, p₂, p₃} : Finset (ℤ × ℤ)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]
      exact hC3 ▸ Finset.card_le_card hSubC
    have hYellow : q + 1 ≤ (subG (1, 0)).card ∨ q + 1 ≤ (subG (1, 2)).card ∨
        q + 1 ≤ (subG (0, 1)).card ∨ q + 1 ≤ (subG (2, 1)).card := by
      rcases hP5 with h11 | h22 <;> rcases hP6 with h12 | h21
      · right; right; left
        refine (hSubIH 0 (by omega) 1 (by omega)).2 ?_
        rcases hP3 with h01 | h02
        · refine hThreeC h01 h11 h12
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; right
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
        · refine hThreeC h02 h11 h12
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; right; right; left
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; right
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
      · left
        refine (hSubIH 1 (by omega) 0 (by omega)).2 ?_
        rcases hP1 with h10 | h20
        · refine hThreeC h10 h11 h21
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; left
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; right
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
        · refine hThreeC h20 h11 h21
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; right; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; left
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; right
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
      · right; left
        refine (hSubIH 1 (by omega) 2 (by omega)).2 ?_
        rcases hP2 with h13 | h23
        · refine hThreeC h13 h22 h12
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; right; right; left
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
        · refine hThreeC h23 h22 h12
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; right; right; right
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
      · right; right; right
        refine (hSubIH 2 (by omega) 1 (by omega)).2 ?_
        rcases hP4 with h31 | h32
        · refine hThreeC h31 h22 h21
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; right; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; left
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
        · refine hThreeC h32 h22 h21
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega)
            (by intro h; rw [Prod.mk.injEq] at h; omega) ?_ ?_ ?_
          · rw [hCornerMem]; right; right; right
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; right; right; left
            exact Prod.ext (by push_cast; ring) (by push_cast; ring)
          · rw [hCornerMem]; left; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
    have hSumExpand : ∑ p ∈ I, (subG p).card =
        (subG (0, 0)).card + (subG (0, 1)).card + (subG (0, 2)).card +
        (subG (1, 0)).card + (subG (1, 1)).card + (subG (1, 2)).card +
        (subG (2, 0)).card + (subG (2, 1)).card + (subG (2, 2)).card := by
      dsimp only [I]
      rw [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring
    have hGe : ∀ i < 3, ∀ j < 3, q ≤ (subG (i, j)).card := fun i hi j hj ↦ (hSubIH i hi j hj).1
    have h00 := hGe 0 (by omega) 0 (by omega)
    have h01 := hGe 0 (by omega) 1 (by omega)
    have h02 := hGe 0 (by omega) 2 (by omega)
    have h10 := hGe 1 (by omega) 0 (by omega)
    have h11 := hGe 1 (by omega) 1 (by omega)
    have h12 := hGe 1 (by omega) 2 (by omega)
    have h20 := hGe 2 (by omega) 0 (by omega)
    have h21 := hGe 2 (by omega) 1 (by omega)
    have h22 := hGe 2 (by omega) 2 (by omega)
    constructor
    · rw [hSuccQ]
      rcases hYellow with hY | hY | hY | hY <;> omega
    · intro h3
      let C00 := fractalBlockCorners L (x0 + 0 * s) (y0 + 0 * s) ∩ M
      let C20 := fractalBlockCorners L (x0 + 2 * s) (y0 + 0 * s) ∩ M
      let C02 := fractalBlockCorners L (x0 + 0 * s) (y0 + 2 * s) ∩ M
      let C22 := fractalBlockCorners L (x0 + 2 * s) (y0 + 2 * s) ∩ M
      let COuter := fractalBlockCorners (L + 1) x0 y0 ∩ M
      have h3s : ((3 ^ (L + 1) : ℕ) : ℤ) = 3 * s := by
        dsimp only [s]; push_cast; rw [pow_succ']
      have hOuterSub : COuter ⊆ C00 ∪ C20 ∪ C02 ∪ C22 := by
        intro v hv
        obtain ⟨hvC, hvM⟩ := Finset.mem_inter.mp hv
        rw [mem_fractalBlockCorners, h3s] at hvC
        simp only [Finset.mem_union, Finset.mem_inter, hCornerMem, C00, C20, C02, C22]
        rcases hvC with rfl | rfl | rfl | rfl
        · left; left; left; exact ⟨Or.inl (Prod.ext (by ring) (by ring)), hvM⟩
        · left; left; right; exact ⟨Or.inr (Or.inl (Prod.ext (by ring) (by ring))), hvM⟩
        · left; right; exact ⟨Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring)))), hvM⟩
        · right; exact ⟨Or.inr (Or.inr (Or.inr (Prod.ext (by ring) (by ring)))), hvM⟩
      have hInC : ∀ {p : ℤ × ℤ}, p ∈ M →
          (p = (x0 + s, y0) ∨ p = (x0 + 2 * s, y0) ∨ p = (x0, y0 + s) ∨
           p = (x0, y0 + 2 * s) ∨ p = (x0 + s, y0 + s) ∨ p = (x0 + 2 * s, y0 + 2 * s) ∨
           p = (x0 + s, y0 + 2 * s) ∨ p = (x0 + 2 * s, y0 + s) ∨ p = (x0 + s, y0 + 3 * s) ∨
           p = (x0 + 2 * s, y0 + 3 * s) ∨ p = (x0 + 3 * s, y0 + s) ∨ p = (x0 + 3 * s, y0 + 2 * s)) →
          p ∈ C00 ∪ C20 ∪ C02 ∪ C22 := by
        intro p hpM hpEq
        simp only [Finset.mem_union, Finset.mem_inter, hCornerMem, C00, C20, C02, C22]
        rcases hpEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; left; left; exact ⟨Or.inr (Or.inl (Prod.ext (by ring) (by ring))), hpM⟩
        · left; left; right; exact ⟨Or.inl (Prod.ext (by ring) (by ring)), hpM⟩
        · left; left; left; exact ⟨Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring)))), hpM⟩
        · left; right; exact ⟨Or.inl (Prod.ext (by ring) (by ring)), hpM⟩
        · left; left; left; exact ⟨Or.inr (Or.inr (Or.inr (Prod.ext (by ring) (by ring)))), hpM⟩
        · right; exact ⟨Or.inl (Prod.ext (by ring) (by ring)), hpM⟩
        · left; right; exact ⟨Or.inr (Or.inl (Prod.ext (by ring) (by ring))), hpM⟩
        · left; left; right; exact ⟨Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring)))), hpM⟩
        · left; right; exact ⟨Or.inr (Or.inr (Or.inr (Prod.ext (by ring) (by ring)))), hpM⟩
        · right; exact ⟨Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring)))), hpM⟩
        · left; left; right; exact ⟨Or.inr (Or.inr (Or.inr (Prod.ext (by ring) (by ring)))), hpM⟩
        · right; exact ⟨Or.inr (Or.inl (Prod.ext (by ring) (by ring))), hpM⟩
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero]
        at hP1 hP2 hP3 hP4 hP5 hP6
      obtain ⟨w1, hw1M, hw1E⟩ : ∃ w1 ∈ M, w1 = (x0 + s, y0) ∨ w1 = (x0 + 2 * s, y0) := by
        rcases hP1 with h | h <;> exact ⟨_, h, by first | exact Or.inl rfl | exact Or.inr rfl⟩
      obtain ⟨w2, hw2M, hw2E⟩ :
          ∃ w2 ∈ M, w2 = (x0 + s, y0 + 3 * s) ∨ w2 = (x0 + 2 * s, y0 + 3 * s) := by
        rcases hP2 with h | h <;> exact ⟨_, h, by first | exact Or.inl rfl | exact Or.inr rfl⟩
      obtain ⟨w3, hw3M, hw3E⟩ : ∃ w3 ∈ M, w3 = (x0, y0 + s) ∨ w3 = (x0, y0 + 2 * s) := by
        rcases hP3 with h | h <;> exact ⟨_, h, by first | exact Or.inl rfl | exact Or.inr rfl⟩
      obtain ⟨w4, hw4M, hw4E⟩ :
          ∃ w4 ∈ M, w4 = (x0 + 3 * s, y0 + s) ∨ w4 = (x0 + 3 * s, y0 + 2 * s) := by
        rcases hP4 with h | h <;> exact ⟨_, h, by first | exact Or.inl rfl | exact Or.inr rfl⟩
      obtain ⟨w5, hw5M, hw5E⟩ :
          ∃ w5 ∈ M, w5 = (x0 + s, y0 + s) ∨ w5 = (x0 + 2 * s, y0 + 2 * s) := by
        rcases hP5 with h | h <;> exact ⟨_, h, by first | exact Or.inl rfl | exact Or.inr rfl⟩
      obtain ⟨w6, hw6M, hw6E⟩ :
          ∃ w6 ∈ M, w6 = (x0 + s, y0 + 2 * s) ∨ w6 = (x0 + 2 * s, y0 + s) := by
        rcases hP6 with h | h <;> exact ⟨_, h, by first | exact Or.inl rfl | exact Or.inr rfl⟩
      let W : Finset (ℤ × ℤ) := {w1, w2, w3, w4, w5, w6}
      have hWSub : W ⊆ C00 ∪ C20 ∪ C02 ∪ C22 := by
        intro w hw; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hInC hw1M (by rcases hw1E with h | h <;> simp [h])
        · exact hInC hw2M (by rcases hw2E with h | h <;> simp [h])
        · exact hInC hw3M (by rcases hw3E with h | h <;> simp [h])
        · exact hInC hw4M (by rcases hw4E with h | h <;> simp [h])
        · exact hInC hw5M (by rcases hw5E with h | h <;> simp [h])
        · exact hInC hw6M (by rcases hw6E with h | h <;> simp [h])
      have hDisjWO : Disjoint W COuter := by
        rw [Finset.disjoint_left]; intro w hwW hwO
        have hwC := (Finset.mem_inter.mp hwO).1
        rw [mem_fractalBlockCorners, h3s] at hwC
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hwW
        rcases hwW with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hw1E with h | h <;> rcases hwC with h' | h' | h' | h' <;>
            rw [h, Prod.mk.injEq] at h' <;> omega
        · rcases hw2E with h | h <;> rcases hwC with h' | h' | h' | h' <;>
            rw [h, Prod.mk.injEq] at h' <;> omega
        · rcases hw3E with h | h <;> rcases hwC with h' | h' | h' | h' <;>
            rw [h, Prod.mk.injEq] at h' <;> omega
        · rcases hw4E with h | h <;> rcases hwC with h' | h' | h' | h' <;>
            rw [h, Prod.mk.injEq] at h' <;> omega
        · rcases hw5E with h | h <;> rcases hwC with h' | h' | h' | h' <;>
            rw [h, Prod.mk.injEq] at h' <;> omega
        · rcases hw6E with h | h <;> rcases hwC with h' | h' | h' | h' <;>
            rw [h, Prod.mk.injEq] at h' <;> omega
      have hWCard : W.card = 6 := by
        have h12 : w1 ≠ w2 := by
          rcases hw1E with h1 | h1 <;> rcases hw2E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h13 : w1 ≠ w3 := by
          rcases hw1E with h1 | h1 <;> rcases hw3E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h14 : w1 ≠ w4 := by
          rcases hw1E with h1 | h1 <;> rcases hw4E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h15 : w1 ≠ w5 := by
          rcases hw1E with h1 | h1 <;> rcases hw5E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h16 : w1 ≠ w6 := by
          rcases hw1E with h1 | h1 <;> rcases hw6E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h23 : w2 ≠ w3 := by
          rcases hw2E with h1 | h1 <;> rcases hw3E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h24 : w2 ≠ w4 := by
          rcases hw2E with h1 | h1 <;> rcases hw4E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h25 : w2 ≠ w5 := by
          rcases hw2E with h1 | h1 <;> rcases hw5E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h26 : w2 ≠ w6 := by
          rcases hw2E with h1 | h1 <;> rcases hw6E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h34 : w3 ≠ w4 := by
          rcases hw3E with h1 | h1 <;> rcases hw4E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h35 : w3 ≠ w5 := by
          rcases hw3E with h1 | h1 <;> rcases hw5E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h36 : w3 ≠ w6 := by
          rcases hw3E with h1 | h1 <;> rcases hw6E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h45 : w4 ≠ w5 := by
          rcases hw4E with h1 | h1 <;> rcases hw5E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h46 : w4 ≠ w6 := by
          rcases hw4E with h1 | h1 <;> rcases hw6E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        have h56 : w5 ≠ w6 := by
          rcases hw5E with h1 | h1 <;> rcases hw6E with h2 | h2 <;>
            (intro h; rw [h1, h2, Prod.mk.injEq] at h; omega)
        dsimp only [W]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h56] <;>
          simp [h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46]
      have h9Le : 9 ≤ C00.card + C20.card + C02.card + C22.card := by
        have hUnionSub : W ∪ COuter ⊆ C00 ∪ C20 ∪ C02 ∪ C22 := Finset.union_subset hWSub hOuterSub
        have hC := Finset.card_le_card hUnionSub
        rw [Finset.card_union_of_disjoint hDisjWO, hWCard] at hC
        have hU : (C00 ∪ C20 ∪ C02 ∪ C22).card ≤
            C00.card + C20.card + C02.card + C22.card :=
          (Finset.card_union_le (C00 ∪ C20 ∪ C02) C22).trans (Nat.add_le_add_right
            ((Finset.card_union_le (C00 ∪ C20) C02).trans (Nat.add_le_add_right
              (Finset.card_union_le C00 C20) _)) _)
        change 3 ≤ COuter.card at h3
        omega
      have hPink : q + 1 ≤ (subG (0, 0)).card ∨ q + 1 ≤ (subG (2, 0)).card ∨
          q + 1 ≤ (subG (0, 2)).card ∨ q + 1 ≤ (subG (2, 2)).card := by
        rcases show 3 ≤ C00.card ∨ 3 ≤ C20.card ∨ 3 ≤ C02.card ∨ 3 ≤ C22.card by omega with
          h | h | h | h
        · exact Or.inl ((hSubIH 0 (by omega) 0 (by omega)).2 h)
        · exact Or.inr (Or.inl ((hSubIH 2 (by omega) 0 (by omega)).2 h))
        · exact Or.inr (Or.inr (Or.inl ((hSubIH 0 (by omega) 2 (by omega)).2 h)))
        · exact Or.inr (Or.inr (Or.inr ((hSubIH 2 (by omega) 2 (by omega)).2 h)))
      rw [hSuccQ]
      rcases hYellow with hY | hY | hY | hY <;> rcases hPink with hP | hP | hP | hP <;> omega

/-- **Theorem 8 (`\label{thm:fractal-pairing}`, $3^L \times 3^L$ exact square block)**: on
`squareGridGame (3 ^ L + 1) (3 ^ L + 1)` of $n = 9^L$ unit squares, Maker's recursive fractal
pairing satisfies $(n - 1) / 8 \le \mathrm{SC}_2(G_{3^L + 1, 3^L + 1}, 3)$ and
$n - 1 \le 8 \cdot \mathrm{SC}_2(G_{3^L + 1, 3^L + 1}, 3)$. -/
theorem thm_fractal_pairing_pow (L : ℕ) :
    ((squareGridGame (3 ^ L + 1) (3 ^ L + 1)).numWinningSets - 1) / 8 ≤
      (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).pairingScore 3 ∧
    (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).numWinningSets - 1 ≤
      8 * (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).pairingScore 3 := by
  have hBoardEq : (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).board = fractalBlockBoard L 0 0 := by
    ext ⟨x, y⟩
    change (x, y) ∈ squareGridBoard (3 ^ L + 1) (3 ^ L + 1) ↔
      (x, y) ∈ fractalBlockBoard L 0 0
    simp only [mem_squareGridBoard, mem_fractalBlockBoard]
    omega
  let P : Pairing (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).board :=
    { pairs := (fractalBlockPairing L 0 0).pairs
      subset_board := fun p hp ↦ hBoardEq ▸ (fractalBlockPairing L 0 0).subset_board p hp
      card_eq_two := (fractalBlockPairing L 0 0).card_eq_two
      pairwiseDisjoint := (fractalBlockPairing L 0 0).pairwiseDisjoint }
  have hNum : (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).numWinningSets = 9 ^ L := by
    rw [squareGridGame_numWinningSets, Nat.add_sub_cancel, ← Nat.mul_pow]
  have hLow : (9 ^ L - 1) / 8 ≤ (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).pairingScore 3 := by
    refine (squareGridGame (3 ^ L + 1) (3 ^ L + 1)).le_pairingScore_of_pairing 3 P fun M _ hM ↦ ?_
    have hM' : (fractalBlockPairing L 0 0).IsTransversal M := fun p hp ↦ hM p hp
    have hGood := (fractalBlockPairing_goodSquares_ge L 0 0 hM').1
    refine hGood.trans (Finset.card_le_card fun sq hsq ↦ ?_)
    obtain ⟨hSq, hCard⟩ := Finset.mem_filter.mp hsq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_fractalBlockSquares.mp hSq
    refine PositionalGame.mem_goodWinningSets.mpr ⟨mem_squareGridWinningSets.mpr ?_, hCard⟩
    exact ⟨a, by omega, b, by omega, by simp⟩
  obtain ⟨q, hq⟩ := eight_dvd_nine_pow_sub_one L
  rw [hNum]
  exact ⟨hLow, by omega⟩

private def globalFractalInv (R C L : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  let A := (R - 1) / 3 ^ L
  let B := (C - 1) / 3 ^ L
  if 0 ≤ v.1 ∧ v.1 ≤ ((A * 3 ^ L : ℕ) : ℤ) ∧
      0 ≤ v.2 ∧ v.2 ≤ ((B * 3 ^ L : ℕ) : ℤ) then
    let r := fractalMate L v.1.toNat v.2.toNat
    ((r.1 : ℤ), (r.2 : ℤ))
  else
    v

private lemma globalFractalInv_closed (R C L : ℕ) :
    ∀ v ∈ (squareGridGame R C).board, globalFractalInv R C L v ∈ (squareGridGame R C).board := by
  intro v hv
  change v ∈ squareGridBoard R C at hv
  change globalFractalInv R C L v ∈ squareGridBoard R C
  rw [mem_squareGridBoard] at hv ⊢
  dsimp only [globalFractalInv]
  split_ifs with h
  · have hr := fractalMate_le (L := L) (A := (R - 1) / 3 ^ L) (B := (C - 1) / 3 ^ L)
      (u := v.1.toNat) (v := v.2.toNat) (by omega) (by omega)
    have hA : ((R - 1) / 3 ^ L) * 3 ^ L ≤ R - 1 := Nat.div_mul_le_self _ _
    have hB : ((C - 1) / 3 ^ L) * 3 ^ L ≤ C - 1 := Nat.div_mul_le_self _ _
    exact ⟨by omega, by omega, by omega, by omega⟩
  · exact hv

private lemma globalFractalInv_invol (R C L : ℕ) :
    ∀ v ∈ (squareGridGame R C).board,
      globalFractalInv R C L (globalFractalInv R C L v) = v := by
  intro v hv
  change v ∈ squareGridBoard R C at hv
  rw [mem_squareGridBoard] at hv
  by_cases h : 0 ≤ v.1 ∧ v.1 ≤ ((((R - 1) / 3 ^ L) * 3 ^ L : ℕ) : ℤ) ∧
      0 ≤ v.2 ∧ v.2 ≤ ((((C - 1) / 3 ^ L) * 3 ^ L : ℕ) : ℤ)
  · have hStep : globalFractalInv R C L v =
        (((fractalMate L v.1.toNat v.2.toNat).1 : ℤ),
          ((fractalMate L v.1.toNat v.2.toNat).2 : ℤ)) := by
      dsimp only [globalFractalInv]
      exact ite_eq_left_iff.mpr (fun h' ↦ absurd h h')
    rw [hStep]
    have hr := fractalMate_le (L := L) (A := (R - 1) / 3 ^ L) (B := (C - 1) / 3 ^ L)
      (u := v.1.toNat) (v := v.2.toNat) (by omega) (by omega)
    have hIn : 0 ≤ ((fractalMate L v.1.toNat v.2.toNat).1 : ℤ) ∧
        ((fractalMate L v.1.toNat v.2.toNat).1 : ℤ) ≤
          ((((R - 1) / 3 ^ L) * 3 ^ L : ℕ) : ℤ) ∧
        0 ≤ ((fractalMate L v.1.toNat v.2.toNat).2 : ℤ) ∧
        ((fractalMate L v.1.toNat v.2.toNat).2 : ℤ) ≤
          ((((C - 1) / 3 ^ L) * 3 ^ L : ℕ) : ℤ) :=
      ⟨by omega, by exact_mod_cast hr.1, by omega, by exact_mod_cast hr.2⟩
    dsimp only [globalFractalInv]
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hIn h')]
    dsimp only [Int.toNat_natCast]
    rw [fractalMate_invol]
    ext <;> dsimp <;> omega
  · dsimp only [globalFractalInv]
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]

private lemma thm_fractal_pairing_blocks (R C L : ℕ) :
    ((R - 1) / 3 ^ L) * ((C - 1) / 3 ^ L) * ((9 ^ L - 1) / 8) ≤
      (squareGridGame R C).pairingScore 3 := by
  let P := pairOfPartialInv (squareGridGame R C).board (globalFractalInv R C L)
    (globalFractalInv_closed R C L) (globalFractalInv_invol R C L)
  let I := Finset.range ((R - 1) / 3 ^ L) ×ˢ Finset.range ((C - 1) / 3 ^ L)
  let s : ℤ := ((3 ^ L : ℕ) : ℤ)
  let W : ℕ × ℕ → Finset (Finset (ℤ × ℤ)) :=
    fun p ↦ fractalBlockSquares L (p.1 * s) (p.2 * s)
  have hWin : ∀ p ∈ I, W p ⊆ (squareGridGame R C).winningSets := by
    rintro ⟨a, b⟩ hp sq hsq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_fractalBlockSquares.mp hsq
    change unitSquare (a * s + u) (b * s + w) ∈ squareGridWinningSets R C
    rw [mem_squareGridWinningSets]
    have hA : ((R - 1) / 3 ^ L) * 3 ^ L ≤ R - 1 := Nat.div_mul_le_self _ _
    have hB : ((C - 1) / 3 ^ L) * 3 ^ L ≤ C - 1 := Nat.div_mul_le_self _ _
    refine ⟨a * 3 ^ L + u, ?_, b * 3 ^ L + w, ?_, ?_⟩
    · calc a * 3 ^ L + u < a * 3 ^ L + 3 ^ L := by omega
        _ = (a + 1) * 3 ^ L := by ring
        _ ≤ ((R - 1) / 3 ^ L) * 3 ^ L := Nat.mul_le_mul_right _ hp.1
        _ ≤ R - 1 := hA
    · calc b * 3 ^ L + w < b * 3 ^ L + 3 ^ L := by omega
        _ = (b + 1) * 3 ^ L := by ring
        _ ≤ ((C - 1) / 3 ^ L) * 3 ^ L := Nat.mul_le_mul_right _ hp.2
        _ ≤ C - 1 := hB
    · dsimp only [s]; push_cast; ring_nf
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    change Disjoint (W (i₁, j₁)) (W (i₂, j₂))
    rw [Finset.disjoint_left]; intro sq h1 h2
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_fractalBlockSquares.mp h1
    obtain ⟨a₂, ha₂, b₂, hb₂, hEq⟩ := mem_fractalBlockSquares.mp h2
    rw [unitSquare_inj] at hEq
    have hX : (i₁ : ℤ) * s + (a₁ : ℤ) = (i₂ : ℤ) * s + (a₂ : ℤ) := by linarith [hEq.1]
    have hY : (j₁ : ℤ) * s + (b₁ : ℤ) = (j₂ : ℤ) * s + (b₂ : ℤ) := by linarith [hEq.2]
    have ha₁' : (a₁ : ℤ) < s := by dsimp only [s]; exact_mod_cast ha₁
    have ha₂' : (a₂ : ℤ) < s := by dsimp only [s]; exact_mod_cast ha₂
    have hb₁' : (b₁ : ℤ) < s := by dsimp only [s]; exact_mod_cast hb₁
    have hb₂' : (b₂ : ℤ) < s := by dsimp only [s]; exact_mod_cast hb₂
    have hsPos : (0 : ℤ) < s := by dsimp only [s]; positivity
    have hiEq : i₁ = i₂ := by
      by_contra h
      rcases lt_or_gt_of_ne h with hLt | hGt
      · have : (i₁ : ℤ) + 1 ≤ i₂ := by omega
        nlinarith
      · have : (i₂ : ℤ) + 1 ≤ i₁ := by omega
        nlinarith
    have hjEq : j₁ = j₂ := by
      by_contra h
      rcases lt_or_gt_of_ne h with hLt | hGt
      · have : (j₁ : ℤ) + 1 ≤ j₂ := by omega
        nlinarith
      · have : (j₂ : ℤ) + 1 ≤ j₁ := by omega
        nlinarith
    exact hne (Prod.ext hiEq hjEq)
  have hBlock : ∀ p ∈ I, ∀ M : Finset (ℤ × ℤ), P.IsTransversal M →
      (9 ^ L - 1) / 8 ≤ ((W p).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
    rintro ⟨a, b⟩ hp M hM
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine (fractalBlockPairing_goodSquares_ge L (a * s) (b * s) fun q hq ↦ ?_).1
    rw [fractalBlockPairing_def] at hq
    obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hvB, hvNe⟩ := Finset.mem_filter.mp hvF
    rw [mem_fractalBlockBoard] at hvB
    change ↑a * s ≤ v.1 ∧ v.1 ≤ ↑a * s + s ∧ ↑b * s ≤ v.2 ∧ v.2 ≤ ↑b * s + s at hvB
    let u := (v.1 - a * s).toNat
    let w := (v.2 - b * s).toNat
    have huLe : u ≤ 3 ^ L := Int.toNat_le.mpr (by change v.1 - a * s ≤ s; omega)
    have hwLe : w ≤ 3 ^ L := Int.toNat_le.mpr (by change v.2 - b * s ≤ s; omega)
    have hvS : v = (a * s + u, b * s + w) := by ext <;> dsimp [u, w] <;> omega
    have hvEq : v = (((a * 3 ^ L + u : ℕ) : ℤ), ((b * 3 ^ L + w : ℕ) : ℤ)) := by
      rw [hvS]; dsimp only [s]; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
    have hInvL : fractalBlockInv L (a * s) (b * s) v =
        (a * s + (fractalMate L u w).1, b * s + (fractalMate L u w).2) := by
      rw [hvS, fractalBlockInv_apply_nat]
    have hNotDvd : ¬ (3 ^ L ∣ u ∧ 3 ^ L ∣ w) := by
      intro h; apply hvNe
      rw [hInvL, fractalMate_eq_self_iff.mpr h, ← hvS]
    have hA : ((R - 1) / 3 ^ L) * 3 ^ L ≤ R - 1 := Nat.div_mul_le_self _ _
    have hB : ((C - 1) / 3 ^ L) * 3 ^ L ≤ C - 1 := Nat.div_mul_le_self _ _
    have huBound : a * 3 ^ L + u ≤ ((R - 1) / 3 ^ L) * 3 ^ L := by
      calc a * 3 ^ L + u ≤ a * 3 ^ L + 3 ^ L := by omega
        _ = (a + 1) * 3 ^ L := by ring
        _ ≤ ((R - 1) / 3 ^ L) * 3 ^ L := Nat.mul_le_mul_right _ hp.1
    have hwBound : b * 3 ^ L + w ≤ ((C - 1) / 3 ^ L) * 3 ^ L := by
      calc b * 3 ^ L + w ≤ b * 3 ^ L + 3 ^ L := by omega
        _ = (b + 1) * 3 ^ L := by ring
        _ ≤ ((C - 1) / 3 ^ L) * 3 ^ L := Nat.mul_le_mul_right _ hp.2
    have hRPos : 1 ≤ R := by
      by_contra hR0; have : (R - 1) / 3 ^ L = 0 := by rw [show R = 0 by omega]; simp
      omega
    have hCPos : 1 ≤ C := by
      by_contra hC0; have : (C - 1) / 3 ^ L = 0 := by rw [show C = 0 by omega]; simp
      omega
    have hvBoard : v ∈ (squareGridGame R C).board := by
      change v ∈ squareGridBoard R C
      rw [mem_squareGridBoard, hvEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hInvG : globalFractalInv R C L v = fractalBlockInv L (a * s) (b * s) v := by
      have hCond : 0 ≤ ((a * 3 ^ L + u : ℕ) : ℤ) ∧
          ((a * 3 ^ L + u : ℕ) : ℤ) ≤ ((((R - 1) / 3 ^ L) * 3 ^ L : ℕ) : ℤ) ∧
          0 ≤ ((b * 3 ^ L + w : ℕ) : ℤ) ∧
          ((b * 3 ^ L + w : ℕ) : ℤ) ≤ ((((C - 1) / 3 ^ L) * 3 ^ L : ℕ) : ℤ) :=
        ⟨by omega, by exact_mod_cast huBound, by omega, by exact_mod_cast hwBound⟩
      calc globalFractalInv R C L v
          = globalFractalInv R C L
              (((a * 3 ^ L + u : ℕ) : ℤ), ((b * 3 ^ L + w : ℕ) : ℤ)) := by rw [hvEq]
        _ = ((((a * 3 ^ L + (fractalMate L u w).1 : ℕ) : ℤ)),
              (((b * 3 ^ L + (fractalMate L u w).2 : ℕ) : ℤ))) := by
            dsimp only [globalFractalInv]
            rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hCond h'),
              Int.toNat_natCast, Int.toNat_natCast, fractalMate_shift hNotDvd]
        _ = (a * s + (fractalMate L u w).1, b * s + (fractalMate L u w).2) := by
            dsimp only [s]; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
        _ = fractalBlockInv L (a * s) (b * s) v := hInvL.symm
    have hvNeG : globalFractalInv R C L v ≠ v := by rwa [hInvG]
    have hMemG := mem_pairOfPartialInv_pairs _ _ (globalFractalInv_closed R C L)
      (globalFractalInv_invol R C L) hvBoard hvNeG
    rw [← hInvG]; exact hM _ hMemG
  have hAgg := (squareGridGame R C).le_pairingScore_of_disjoint_winningSetBlocks P I W 3
    (fun _ ↦ (9 ^ L - 1) / 8) hWin hWinDisj hBlock
  simpa [I, Finset.card_product, Finset.card_range, Nat.mul_assoc] using hAgg

/-- **Theorem 8 (`\label{thm:fractal-pairing}`, general finite planar grid)**: for any $R, C, L
\in \mathbb{N}$,
$(9^L - 1) \cdot |\mathcal{F}| \le 8 \cdot 9^L \cdot \mathrm{SC}_2(G_{R, C}, 3) +
(9^L - 1) \cdot 3^L \cdot (R + C)$. -/
theorem thm_fractal_pairing_planar (R C L : ℕ) :
    (9 ^ L - 1) * (squareGridGame R C).numWinningSets ≤
      8 * 9 ^ L * (squareGridGame R C).pairingScore 3 + (9 ^ L - 1) * 3 ^ L * (R + C) := by
  have hBlocks := thm_fractal_pairing_blocks R C L
  obtain ⟨q, hq⟩ := eight_dvd_nine_pow_sub_one L
  have hqDiv : (9 ^ L - 1) / 8 = q := by
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  let s := 3 ^ L
  let A := (R - 1) / s
  let B := (C - 1) / s
  have h8 : A * B * (9 ^ L - 1) ≤ 8 * (squareGridGame R C).pairingScore 3 := by
    have h1 : A * B * q ≤ (squareGridGame R C).pairingScore 3 := by
      rw [← hqDiv]; exact hBlocks
    calc A * B * (9 ^ L - 1) = 8 * (A * B * q) := by rw [hq]; ring
      _ ≤ 8 * (squareGridGame R C).pairingScore 3 := Nat.mul_le_mul_left 8 h1
  have hsSq : s * s = 9 ^ L := by
    dsimp only [s]; rw [← Nat.mul_pow]
  have hsPos : 0 < s := by dsimp only [s]; positivity
  have hDivR := Nat.div_add_mod (R - 1) s
  have hModR : (R - 1) % s < s := Nat.mod_lt _ hsPos
  have hDivC := Nat.div_add_mod (C - 1) s
  have hModC : (C - 1) % s < s := Nat.mod_lt _ hsPos
  have hAR : A * s ≤ R := by
    calc A * s ≤ R - 1 := Nat.div_mul_le_self _ _
      _ ≤ R := Nat.sub_le _ _
  have hDiff : (R - 1) * (C - 1) ≤ A * B * 9 ^ L + s * (R + C) := by
    have h1 : R - 1 - A * s ≤ s := by dsimp only [A]; rw [mul_comm] at hDivR; omega
    have h2 : C - 1 - B * s ≤ s := by dsimp only [B]; rw [mul_comm] at hDivC; omega
    have hId : (R - 1) * (C - 1) =
        A * B * (s * s) + (R - 1 - A * s) * (C - 1) + (A * s) * (C - 1 - B * s) := by
      zify [show A * s ≤ R - 1 from Nat.div_mul_le_self _ _,
        show B * s ≤ C - 1 from Nat.div_mul_le_self _ _]
      ring
    have hT1 : (R - 1 - A * s) * (C - 1) ≤ s * C :=
      Nat.mul_le_mul h1 (Nat.sub_le _ _)
    have hT2 : (A * s) * (C - 1 - B * s) ≤ R * s := Nat.mul_le_mul hAR h2
    rw [hId, hsSq]
    calc A * B * 9 ^ L + (R - 1 - A * s) * (C - 1) + A * s * (C - 1 - B * s)
        ≤ A * B * 9 ^ L + s * C + R * s := by omega
      _ = A * B * 9 ^ L + s * (R + C) := by ring
  rw [squareGridGame_numWinningSets]
  calc (9 ^ L - 1) * ((R - 1) * (C - 1))
      ≤ (9 ^ L - 1) * (A * B * 9 ^ L + s * (R + C)) := Nat.mul_le_mul_left _ hDiff
    _ = 9 ^ L * (A * B * (9 ^ L - 1)) + (9 ^ L - 1) * 3 ^ L * (R + C) := by
        dsimp only [s]; ring
    _ ≤ 9 ^ L * (8 * (squareGridGame R C).pairingScore 3) + (9 ^ L - 1) * 3 ^ L * (R + C) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h8) _
    _ = 8 * 9 ^ L * (squareGridGame R C).pairingScore 3 + (9 ^ L - 1) * 3 ^ L * (R + C) := by
        ring

/-- **Theorem 8 (`\label{thm:fractal-pairing}`, asymptotic $n / 8 + o(n)$ form)**: for every
$\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $R, C \ge N_0$,
$(1 / 8 - \varepsilon) \cdot |\mathcal{F}| \le \mathrm{SC}_2(G_{R, C}, 3)$. -/
theorem thm_fractal_pairing_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (1 / 8 - ε) * ((squareGridGame R C).numWinningSets : ℝ) ≤
        ((squareGridGame R C).pairingScore 3 : ℝ) := by
  intro ε hε
  have hPowGe : ∀ n : ℕ, n ≤ 9 ^ n := fun n ↦ by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · omega
      · rw [pow_succ']
        have h9n : 9 * n ≤ 9 * 9 ^ n := Nat.mul_le_mul_left 9 ih
        omega
  obtain ⟨L, hLNat⟩ := exists_nat_gt (1 / (4 * ε) + 1)
  have hL : 1 / (4 * ε) + 1 < (9 : ℝ) ^ L :=
    lt_of_lt_of_le hLNat (by exact_mod_cast hPowGe L)
  obtain ⟨M, hM⟩ := exists_nat_gt ((3 ^ L : ℝ) / ε + 2)
  refine ⟨M + 2, fun R C hR hC ↦ ?_⟩
  have hNat : (((9 ^ L - 1) * (squareGridGame R C).numWinningSets : ℕ) : ℝ) ≤
      ((8 * 9 ^ L * (squareGridGame R C).pairingScore 3 +
        (9 ^ L - 1) * 3 ^ L * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_fractal_pairing_planar R C L)
  have h9Ge : 1 ≤ 9 ^ L := Nat.one_le_pow L 9 (by omega)
  have hR2 : 2 ≤ R := by omega
  have hC2 : 2 ≤ C := by omega
  have hNumEq : ((squareGridGame R C).numWinningSets : ℝ) =
      ((R - 1 : ℕ) : ℝ) * ((C - 1 : ℕ) : ℝ) := by
    rw [squareGridGame_numWinningSets]; push_cast; rfl
  have hRSub : (R : ℝ) ≤ 2 * ((R - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : R ≤ 2 * (R - 1))
  have hCSub : (C : ℝ) ≤ 2 * ((C - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : C ≤ 2 * (C - 1))
  have h3LR : (3 ^ L : ℝ) ≤ ε * ((R - 1 : ℕ) : ℝ) := by
    have hMR : (M : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ R - 1)
    have hDiv : (3 ^ L : ℝ) / ε < (M : ℝ) := by linarith
    have hMul : (3 ^ L : ℝ) < ε * (M : ℝ) := (div_lt_iff₀' hε).mp hDiv
    nlinarith
  have h3LC : (3 ^ L : ℝ) ≤ ε * ((C - 1 : ℕ) : ℝ) := by
    have hMC : (M : ℝ) ≤ ((C - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ C - 1)
    have hDiv : (3 ^ L : ℝ) / ε < (M : ℝ) := by linarith
    have hMul : (3 ^ L : ℝ) < ε * (M : ℝ) := (div_lt_iff₀' hε).mp hDiv
    nlinarith
  have hErr : (3 ^ L : ℝ) * ((R : ℝ) + (C : ℝ)) ≤
      4 * ε * ((squareGridGame R C).numWinningSets : ℝ) := by
    rw [hNumEq]
    have hR1 : (0 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hC1 : (0 : ℝ) ≤ ((C - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3Pos : (0 : ℝ) ≤ (3 : ℝ) ^ L := by positivity
    calc (3 ^ L : ℝ) * ((R : ℝ) + (C : ℝ))
        ≤ (3 ^ L : ℝ) * (2 * ((R - 1 : ℕ) : ℝ) + 2 * ((C - 1 : ℕ) : ℝ)) := by nlinarith
      _ = 2 * ((3 ^ L : ℝ) * ((R - 1 : ℕ) : ℝ)) + 2 * ((3 ^ L : ℝ) * ((C - 1 : ℕ) : ℝ)) := by
          ring
      _ ≤ 2 * ((ε * ((C - 1 : ℕ) : ℝ)) * ((R - 1 : ℕ) : ℝ)) +
          2 * ((ε * ((R - 1 : ℕ) : ℝ)) * ((C - 1 : ℕ) : ℝ)) := by nlinarith
      _ = 4 * ε * (((R - 1 : ℕ) : ℝ) * ((C - 1 : ℕ) : ℝ)) := by ring
  push_cast [h9Ge] at hNat
  have h9Pos : (0 : ℝ) < (9 : ℝ) ^ L := by positivity
  have hL' : 1 < 4 * ε * (9 : ℝ) ^ L := by
    have h1 : 1 / (4 * ε) < (9 : ℝ) ^ L := by linarith
    have h4ε : (0 : ℝ) < 4 * ε := by positivity
    simpa [mul_comm] using (div_lt_iff₀' h4ε).mp h1
  have hBound : ((9 : ℝ) ^ L - 1) * (1 - 4 * ε) * ((squareGridGame R C).numWinningSets : ℝ) ≤
      8 * (9 : ℝ) ^ L * ((squareGridGame R C).pairingScore 3 : ℝ) := by
    have h0 : (0 : ℝ) ≤ (9 : ℝ) ^ L - 1 := by
      have : (1 : ℝ) ≤ (9 : ℝ) ^ L := by exact_mod_cast h9Ge
      linarith
    nlinarith
  have hCoeff : (9 : ℝ) ^ L * (1 - 8 * ε) ≤ ((9 : ℝ) ^ L - 1) * (1 - 4 * ε) := by
    nlinarith
  have hFin : (9 : ℝ) ^ L * (1 - 8 * ε) * ((squareGridGame R C).numWinningSets : ℝ) ≤
      8 * (9 : ℝ) ^ L * ((squareGridGame R C).pairingScore 3 : ℝ) := by
    have hN0 : (0 : ℝ) ≤ ((squareGridGame R C).numWinningSets : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h89 : (0 : ℝ) < 8 * (9 : ℝ) ^ L := by positivity
  linarith [le_of_mul_le_mul_right (by linarith :
    (1 / 8 - ε) * ((squareGridGame R C).numWinningSets : ℝ) * (8 * (9 : ℝ) ^ L) ≤
      ((squareGridGame R C).pairingScore 3 : ℝ) * (8 * (9 : ℝ) ^ L)) h89]

end Papers.arxiv_2603_05007
