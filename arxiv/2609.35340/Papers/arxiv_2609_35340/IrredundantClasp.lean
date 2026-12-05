module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Lambropoulou, Lucrezia Beatrice
   Lorenzi, "On pure braids and bonded braids", arXiv:2609.35340 (v1),
   https://arxiv.org/abs/2609.35340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35340.ClaspBraid

import Mathlib.Tactic.Group

/-!
# Irredundant Single-Clasp Presentation of the Braid Group

Formalizes Section 5.6 of Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and
bonded braids* (`arXiv:2609.35340v1`), on `TauCeti.BraidGroup n`,
`TauCeti.BraidGroup.pureSubgroup n`, and `PresentedGroup`, under standard Lean axioms:

1. **Paired and two-sweep conjugation words**: defines
   `claspPairWord`, `claspDescFrom`, and `claspSweepWord` for any group equipped with indexed
   generators `s : Fin (n - 1) → G`, proves `claspSweepWord_eq_claspPairWord` under distant Artin
   commutation, and deduces `claspGen_eq_conj_claspPairWord` and `claspGen_eq_conj_claspSweepWord`
   expressing every clasp `p_k` in `BraidGroup n` (`2 ≤ n`) in terms of the first clasp `p_0`.
2. **Section 5.6 algebraic clasp-reduction identities**: proves the six-factor braid-word
identity `braid_algorithm7`, the
   two-sweep crossing-shift formula `mul_claspSweepWord_of_le`, and the general group reduction
   theorems (`claspFamily_rels_of_irredundant`, `claspFamily_rel4_of_irredundant`,
   `claspFamily_rel9_of_irredundant`) showing that the conjugated family
   `claspConjFamily s p0 k := claspPairWord s k.1 * p0 * (claspPairWord s k.1)⁻¹` satisfies all
   clasp-braid relations of `\label{braidpreswclasp}` from the single-clasp relations alone
   (without invoking `p_0 = σ_0^2` for the bond-style relations 3–8).
3. **Irredundant single-clasp presentation**: defines
   `IrredundantClaspBraidGroup n` on the `n - 1` Artin crossings and single clasp generator
   `claspOne`, establishes `irredundantClaspToClaspBraidEquiv : IrredundantClaspBraidGroup n ≃*
   ClaspBraidGroup n` and `irredundantClaspBraidGroupEquiv : IrredundantClaspBraidGroup n ≃*
   BraidGroup n` for `2 ≤ n` (contrasted with `irredundantClaspBraidGroupEquiv_of_lt_two :
   IrredundantClaspBraidGroup n ≃* Multiplicative ℤ` when `n < 2`), and identifies the normal
   closure of `irredundantClaspOne n` with `pureSubgroup n` (`irredundantClaspPureSubgroupEquiv`).

## Main declarations

- `claspPairWord`, `claspDescFrom`, `claspSweepWord`, `claspSweepWord_eq_claspPairWord`,
  `claspGen_eq_conj_claspPairWord`, `claspGen_eq_conj_claspSweepWord`.
- `braid_algorithm7`, `mul_claspSweepWord_of_le`, `claspConjFamily`, `claspFamily_rel8`,
  `claspFamily_rel5_of_irredundant`, `claspFamily_rel6_of_irredundant`,
  `claspFamily_rel7_of_irredundant`, `claspFamily_rel3_of_irredundant`,
  `claspFamily_rel4_of_irredundant`, `claspFamily_rel9_of_irredundant`,
  `claspFamily_rels_of_irredundant`.
- `IrredundantClaspGen`, `IrredundantClaspRel`, `irredundantClaspRelSet`,
  `IrredundantClaspBraidGroup`, `irredundantClaspSigma`, `irredundantClaspOne`,
  `IrredundantClaspBraidGroup.lift`, `IrredundantClaspBraidGroup.hom_ext`,
  `irredundantClaspBraidGroupEquiv_of_lt_two`, `irredundantClaspAt`,
  `irredundantClaspAt_eq_sigma_sq`, `irredundantClaspToClaspBraidEquiv`,
  `irredundantClaspBraidGroupEquiv`, `irredundantClaspPureSubgroup`,
  `irredundantClaspPureSubgroupEquiv`.

## Source correspondence (`newmain.tex`)

- Section 5.6: `claspPairWord`, `claspDescFrom`,
  `claspSweepWord`, `claspSweepWord_eq_claspPairWord`, `claspGen_eq_conj_claspPairWord`,
  `claspGen_eq_conj_claspSweepWord`.
- Section 5.6:
  `braid_algorithm7`, `mul_claspSweepWord_of_le`, `claspConjFamily`,
  `claspFamily_rels_of_irredundant`, `claspFamily_rel4_of_irredundant`,
  `claspFamily_rel9_of_irredundant`, `IrredundantClaspRel`, `IrredundantClaspBraidGroup`,
  `irredundantClaspToClaspBraidEquiv`, `irredundantClaspBraidGroupEquiv`,
  `irredundantClaspPureSubgroup`, `irredundantClaspPureSubgroupEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Paired and Two-Sweep Clasp Conjugation Words -/

section ClaspConjugationWords

/-- Paired braiding word `(σ_{k-1} σ_k) (σ_{k-2} σ_{k-1}) ⋯ (σ_0 σ_1)` in a group `G` equipped with
crossing generators `s : Fin (n - 1) → G`, conjugating the first clasp `p_0` to `p_k`. -/
def claspPairWord {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) : ℕ → G
  | 0 => 1
  | k + 1 =>
    (if h : k + 1 < n - 1 then s ⟨k, by omega⟩ * s ⟨k + 1, h⟩ else 1) * claspPairWord s k

/-- Base case `claspPairWord s 0 = 1`. -/
@[simp, grind =] theorem claspPairWord_zero {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) :
    claspPairWord s 0 = 1 := (rfl)

/-- Step equation for `claspPairWord s (k + 1)`. -/
theorem claspPairWord_succ {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (k : ℕ) :
    claspPairWord s (k + 1) =
      (if h : k + 1 < n - 1 then s ⟨k, by omega⟩ * s ⟨k + 1, h⟩ else 1) * claspPairWord s k :=
  (rfl)

/-- Step equation for `claspPairWord s (k + 1)` within valid crossing range `k + 1 < n - 1`. -/
theorem claspPairWord_succ_of_lt {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) {k : ℕ}
    (hk : k + 1 < n - 1) :
    claspPairWord s (k + 1) = (s ⟨k, by omega⟩ * s ⟨k + 1, hk⟩) * claspPairWord s k := by
  rw [claspPairWord_succ, dite_eq_left_of_eq_true (eq_true hk)]

/-- Group homomorphisms commute with `claspPairWord`. -/
theorem map_claspPairWord {n : ℕ} {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (s : Fin (n - 1) → G) (k : ℕ) :
    φ (claspPairWord s k) = claspPairWord (fun i ↦ φ (s i)) k := by
  induction k with
  | zero => exact map_one φ
  | succ k ih =>
    rw [claspPairWord_succ, claspPairWord_succ, map_mul, ih]
    split_ifs with h
    · rw [map_mul]
    · rw [map_one]

/-- Descending crossing sweep `σ_{start + len - 1} ⋯ σ_{start}` of length `len` starting at index
`start` in a group `G` with generators `s : Fin (n - 1) → G`. -/
def claspDescFrom {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (start : ℕ) : ℕ → G
  | 0 => 1
  | len + 1 =>
    (if h : start + len < n - 1 then s ⟨start + len, h⟩ else 1) * claspDescFrom s start len

/-- Base case `claspDescFrom s start 0 = 1`. -/
@[simp, grind =] theorem claspDescFrom_zero {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (start : ℕ) : claspDescFrom s start 0 = 1 := (rfl)

/-- Step equation for `claspDescFrom s start (len + 1)`. -/
theorem claspDescFrom_succ {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (start len : ℕ) :
    claspDescFrom s start (len + 1) =
      (if h : start + len < n - 1 then s ⟨start + len, h⟩ else 1) * claspDescFrom s start len :=
  (rfl)

/-- Step equation for `claspDescFrom s start (len + 1)` when `start + len < n - 1`. -/
theorem claspDescFrom_succ_of_lt {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    {start len : ℕ} (h : start + len < n - 1) :
    claspDescFrom s start (len + 1) = s ⟨start + len, h⟩ * claspDescFrom s start len := by
  rw [claspDescFrom_succ, dite_eq_left_of_eq_true (eq_true h)]

/-- Two-sweep braiding word `(σ_{k-1} ⋯ σ_0) * (σ_k ⋯ σ_1)` conjugating `p_0` to `p_k`. -/
def claspSweepWord {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (k : ℕ) : G :=
  claspDescFrom s 0 k * claspDescFrom s 1 k

/-- Defining formula for `claspSweepWord`. -/
theorem claspSweepWord_def {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (k : ℕ) :
    claspSweepWord s k = claspDescFrom s 0 k * claspDescFrom s 1 k := (rfl)

/-- Base case `claspSweepWord s 0 = 1`. -/
@[simp, grind =] theorem claspSweepWord_zero {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) :
    claspSweepWord s 0 = 1 := by simp [claspSweepWord_def]

private lemma commute_claspDescFrom_of_le {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hcomm : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → s i * s j = s j * s i)
    {start len : ℕ} {j : Fin (n - 1)} (h : start + len + 1 ≤ j.1) :
    Commute (claspDescFrom s start len) (s j) := by
  induction len with
  | zero => exact Commute.one_left _
  | succ len ih =>
    rw [claspDescFrom_succ]
    refine Commute.mul_left ?_ (ih (by omega))
    split_ifs with hlt
    · exact hcomm (by dsimp; omega)
    · exact Commute.one_left _

/-- In any group where `s` satisfies distant Artin commutation
(`i + 2 ≤ j → s i * s j = s j * s i`), the two-sweep word `claspSweepWord s k` equals the paired
word `claspPairWord s k` for all `k < n - 1`. -/
theorem claspSweepWord_eq_claspPairWord {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hcomm : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → s i * s j = s j * s i)
    {k : ℕ} (hk : k < n - 1) :
    claspSweepWord s k = claspPairWord s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : 0 + k < n - 1 := by omega
    have hk1 : 1 + k < n - 1 := by omega
    have hidx0 : (⟨0 + k, hk0⟩ : Fin (n - 1)) = ⟨k, by omega⟩ := Fin.ext (show 0 + k = k by omega)
    have hidx1 : (⟨1 + k, hk1⟩ : Fin (n - 1)) = ⟨k + 1, hk⟩ :=
      Fin.ext (show 1 + k = k + 1 by omega)
    have hc : claspDescFrom s 0 k * s ⟨k + 1, hk⟩ = s ⟨k + 1, hk⟩ * claspDescFrom s 0 k :=
      (commute_claspDescFrom_of_le s hcomm (j := ⟨k + 1, hk⟩) (by dsimp; omega)).eq
    set sk := s ⟨k, by omega⟩
    set sk1 := s ⟨k + 1, hk⟩
    rw [claspSweepWord_def, claspDescFrom_succ_of_lt s hk0, claspDescFrom_succ_of_lt s hk1,
      hidx0, hidx1, claspPairWord_succ_of_lt s hk, ← ih (by omega), claspSweepWord_def]
    calc (sk * claspDescFrom s 0 k) * (sk1 * claspDescFrom s 1 k)
        = sk * (claspDescFrom s 0 k * sk1) * claspDescFrom s 1 k := by group
      _ = sk * (sk1 * claspDescFrom s 0 k) * claspDescFrom s 1 k := by rw [hc]
      _ = (sk * sk1) * (claspDescFrom s 0 k * claspDescFrom s 1 k) := by group

/-- Paired-word conjugation formula expressing every clasp generator `claspGen k` in `BraidGroup n`
(`2 ≤ n`) as a conjugate of the first clasp `claspGen 0`. -/
theorem claspGen_eq_conj_claspPairWord {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    claspGen k =
      claspPairWord sigma k.1 * claspGen ⟨0, by omega⟩ * (claspPairWord sigma k.1)⁻¹ := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [claspGen_succ_eq_conj_sigma_mul_sigma_succ hk, ih (by omega),
      claspPairWord_succ_of_lt sigma hk]
    group

/-- Two-sweep conjugation formula expressing every clasp generator `claspGen k` in `BraidGroup n`
(`2 ≤ n`) as a conjugate of the first clasp `claspGen 0`. -/
theorem claspGen_eq_conj_claspSweepWord {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    claspGen k =
      claspSweepWord sigma k.1 * claspGen ⟨0, by omega⟩ * (claspSweepWord sigma k.1)⁻¹ := by
  rw [claspSweepWord_eq_claspPairWord sigma (fun hij ↦ sigma_mul_sigma_comm (Or.inl hij)) k.2,
    claspGen_eq_conj_claspPairWord hn k]

end ClaspConjugationWords

/-! ### 2. Algebraic Clasp-Reduction Identities in General Groups -/

section IrredundantClaspReduction

/-- Six-factor braid-word identity in any group where `s` satisfies the Artin commutation and braid
relations: for `1 ≤ i` and `i + 1 < n - 1`,
`s_{i+1} s_i s_i s_{i+1} s_{i-1} s_i = (s_{i-1} s_i s_{i+1}) (s_i s_{i-1}) (s_{i-1} s_i) s_{i+1}⁻¹`.
-/
theorem braid_algorithm7 {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1) :
    s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ *
        s ⟨i - 1, by omega⟩ * s ⟨i, by omega⟩ =
      (s ⟨i - 1, by omega⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) *
        (s ⟨i, by omega⟩ * s ⟨i - 1, by omega⟩) *
        (s ⟨i - 1, by omega⟩ * s ⟨i, by omega⟩) * (s ⟨i + 1, hi⟩)⁻¹ := by
  set a := s ⟨i - 1, by omega⟩
  set b := s ⟨i, by omega⟩
  set c := s ⟨i + 1, hi⟩
  have hac : a * c = c * a := hσ1 (Or.inl (by dsimp; omega))
  have hca : c * a = a * c := hac.symm
  have hab : a * b * a = b * a * b := by
    have h := hσ2 (i := i - 1) (by omega)
    have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ :=
      Fin.ext (show i - 1 + 1 = i by omega)
    rwa [hidx] at h
  have hbc : b * c * b = c * b * c := hσ2 hi
  have hab' : a⁻¹ * b * a = b * a * b⁻¹ := by
    calc a⁻¹ * b * a = a⁻¹ * (b * a * b) * b⁻¹ := by group
      _ = a⁻¹ * (a * b * a) * b⁻¹ := by rw [← hab]
      _ = b * a * b⁻¹ := by group
  have hbc' : b⁻¹ * c * b = c * b * c⁻¹ := by
    calc b⁻¹ * c * b = b⁻¹ * (c * b * c) * c⁻¹ := by group
      _ = b⁻¹ * (b * c * b) * c⁻¹ := by rw [← hbc]
      _ = c * b * c⁻¹ := by group
  have haac : a * (a * c) = c * a * a := by rw [hac, ← mul_assoc, hac]
  calc c * b * b * c * a * b
      = c * b * a * a⁻¹ * b * (c * a) * b := by group
    _ = c * b * a * (a⁻¹ * b * a) * c * b := by rw [hca]; group
    _ = c * (b * a * b) * a * (b⁻¹ * c * b) := by rw [hab']; group
    _ = (c * a) * b * (a * (a * c)) * b * c⁻¹ := by rw [← hab, hbc']; group
    _ = a * (c * b * c) * a * a * b * c⁻¹ := by rw [hca, haac]; group
    _ = (a * b * c) * (b * a) * (a * b) * c⁻¹ := by rw [← hbc]; group

private lemma commute_claspPairWord_of_le {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    {k : ℕ} {j : Fin (n - 1)} (hkj : k + 2 ≤ j.1) :
    Commute (claspPairWord s k) (s j) := by
  induction k with
  | zero => exact Commute.one_left _
  | succ k ih =>
    rw [claspPairWord_succ]
    refine Commute.mul_left ?_ (ih (by omega))
    split_ifs with h
    · exact Commute.mul_left (hσ1 (Or.inl (by dsimp; omega))) (hσ1 (Or.inl (by dsimp; omega)))
    · exact Commute.one_left _

private lemma mul_claspDescFrom_of_le {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    {a len r : ℕ} (halen : a + len ≤ n - 1) (har : a ≤ r) (hr : r + 2 ≤ a + len) :
    s ⟨r, by omega⟩ * claspDescFrom s a len = claspDescFrom s a len * s ⟨r + 1, by omega⟩ := by
  induction len with
  | zero => omega
  | succ len ih =>
    have hlt : a + len < n - 1 := by omega
    by_cases hr' : r + 2 ≤ a + len
    · have hcomm : s ⟨r, by omega⟩ * s ⟨a + len, hlt⟩ = s ⟨a + len, hlt⟩ * s ⟨r, by omega⟩ :=
        hσ1 (Or.inl (by dsimp; omega))
      rw [claspDescFrom_succ_of_lt s hlt, ← mul_assoc, hcomm, mul_assoc,
        ih (by omega) hr', mul_assoc]
    · obtain ⟨m, rfl⟩ : ∃ m, len = m + 1 := ⟨len - 1, by omega⟩
      have hm : a + m = r := by omega
      have hlt0 : a + m < n - 1 := by omega
      have hidx1 : (⟨a + (m + 1), hlt⟩ : Fin (n - 1)) = ⟨r + 1, by omega⟩ :=
        Fin.ext (show a + (m + 1) = r + 1 by omega)
      have hidx0 : (⟨a + m, hlt0⟩ : Fin (n - 1)) = ⟨r, by omega⟩ := Fin.ext hm
      set sr := s ⟨r, by omega⟩
      set sr1 := s ⟨r + 1, by omega⟩
      have hbr : sr * sr1 * sr = sr1 * sr * sr1 := hσ2 (i := r) (by omega)
      have htail : sr1 * claspDescFrom s a m = claspDescFrom s a m * sr1 :=
        (commute_claspDescFrom_of_le s (fun hij ↦ hσ1 (Or.inl hij)) (by dsimp; omega)).symm.eq
      rw [claspDescFrom_succ_of_lt s hlt, claspDescFrom_succ_of_lt s hlt0, hidx1, hidx0]
      calc sr * (sr1 * (sr * claspDescFrom s a m))
          = (sr * sr1 * sr) * claspDescFrom s a m := by group
        _ = sr1 * sr * (sr1 * claspDescFrom s a m) := by rw [hbr]; group
        _ = sr1 * (sr * claspDescFrom s a m) * sr1 := by rw [htail]; group

/-- Crossing-shift identity across `claspSweepWord`: for `j + 2 ≤ k` and `k < n - 1`, multiplying
`claspSweepWord s k` on the left by `s j` shifts the crossing index up by `2` on the right. -/
theorem mul_claspSweepWord_of_le {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    {j : Fin (n - 1)} {k : ℕ} (hjk : j.1 + 2 ≤ k) (hk : k < n - 1) :
    s j * claspSweepWord s k = claspSweepWord s k * s ⟨j.1 + 2, by omega⟩ := by
  have h0 := mul_claspDescFrom_of_le s hσ1 hσ2 (a := 0) (len := k) (r := j.1)
    (by omega) (Nat.zero_le _) (by omega)
  have h1 := mul_claspDescFrom_of_le s hσ1 hσ2 (a := 1) (len := k) (r := j.1 + 1)
    (by omega) (by omega) (by omega)
  rw [claspSweepWord_def, ← mul_assoc, h0, mul_assoc, h1, ← mul_assoc]

private lemma claspPairWord_conj_zero {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (k : Fin (n - 1)) :
    claspPairWord s k.1 * s ⟨0, by have := k.2; omega⟩ * (claspPairWord s k.1)⁻¹ = s k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    set s0 := s ⟨0, by omega⟩
    set sk := s ⟨k, by omega⟩
    set sk1 := s ⟨k + 1, hk⟩
    have hb : sk * sk1 * sk = sk1 * sk * sk1 := hσ2 hk
    have hih : claspPairWord s k * s0 * (claspPairWord s k)⁻¹ = sk := ih (by omega)
    rw [claspPairWord_succ_of_lt s hk]
    calc ((sk * sk1) * claspPairWord s k) * s0 * ((sk * sk1) * claspPairWord s k)⁻¹
        = (sk * sk1) * (claspPairWord s k * s0 * (claspPairWord s k)⁻¹) * (sk * sk1)⁻¹ := by group
      _ = (sk * sk1 * sk) * sk1⁻¹ * sk⁻¹ := by rw [hih]; group
      _ = sk1 := by rw [hb]; group

/-- Clasp family `p_k := W_k * p_0 * W_k⁻¹` in any group `G`, reconstructed from a single first
clasp element `p0` and crossing family `s` via `claspPairWord`. -/
def claspConjFamily {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (p0 : G)
    (k : Fin (n - 1)) : G :=
  claspPairWord s k.1 * p0 * (claspPairWord s k.1)⁻¹

/-- Defining formula for `claspConjFamily s p0 k`. -/
theorem claspConjFamily_def {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (p0 : G)
    (k : Fin (n - 1)) :
    claspConjFamily s p0 k = claspPairWord s k.1 * p0 * (claspPairWord s k.1)⁻¹ := (rfl)

/-- At index `0`, `claspConjFamily s p0 ⟨0, _⟩` equals `p0`. -/
@[simp, grind =] theorem claspConjFamily_zero {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G) (h0 : 0 < n - 1) : claspConjFamily s p0 ⟨0, h0⟩ = p0 := by
  simp [claspConjFamily_def]

/-- Inductive conjugation step for `claspConjFamily s p0 ⟨k + 1, hk⟩`. -/
theorem claspConjFamily_succ_of_lt {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (p0 : G)
    {k : ℕ} (hk : k + 1 < n - 1) :
    claspConjFamily s p0 ⟨k + 1, hk⟩ =
      (s ⟨k, by omega⟩ * s ⟨k + 1, hk⟩) * claspConjFamily s p0 ⟨k, by omega⟩ *
        (s ⟨k, by omega⟩ * s ⟨k + 1, hk⟩)⁻¹ := by
  simp only [claspConjFamily_def, claspPairWord_succ_of_lt s hk]
  group

/-- Tautological forward-conjugation relation `s_i * s_{i+1} * p_i = p_{i+1} * s_i * s_{i+1}` for
`claspConjFamily s p0` in any group. -/
theorem claspFamily_rel8 {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (p0 : G)
    {i : ℕ} (hi : i + 1 < n - 1) :
    s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * claspConjFamily s p0 ⟨i, by omega⟩ =
      claspConjFamily s p0 ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ := by
  rw [claspConjFamily_succ_of_lt s p0 hi]
  group

/-- Distant crossing-clasp commutation `p_i * s_j = s_j * p_i` (`|i - j| ≥ 2`) for
`claspConjFamily s p0`, derived from the Artin relations and `p_0 * s_j = s_j * p_0` (`2 ≤ j`). -/
theorem claspFamily_rel5_of_irredundant {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hrel5 : ∀ {j : Fin (n - 1)}, 2 ≤ j.1 → p0 * s j = s j * p0)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    claspConjFamily s p0 i * s j = s j * claspConjFamily s p0 i := by
  rw [claspConjFamily_def]
  rcases h with hij | hji
  · have hcW : Commute (claspPairWord s i.1) (s j) := commute_claspPairWord_of_le s hσ1 hij
    have hcp : Commute p0 (s j) := hrel5 (by omega)
    exact ((hcW.mul_left hcp).mul_left hcW.inv_left).eq
  · set sj2 := s ⟨j.1 + 2, by omega⟩
    have hshift : s j * claspPairWord s i.1 = claspPairWord s i.1 * sj2 := by
      rw [← claspSweepWord_eq_claspPairWord s (fun hab ↦ hσ1 (Or.inl hab)) i.2]
      exact mul_claspSweepWord_of_le s hσ1 hσ2 hji i.2
    have hsj : s j = claspPairWord s i.1 * sj2 * (claspPairWord s i.1)⁻¹ := by
      calc s j = (s j * claspPairWord s i.1) * (claspPairWord s i.1)⁻¹ := by group
        _ = claspPairWord s i.1 * sj2 * (claspPairWord s i.1)⁻¹ := by rw [hshift]
    have hcp : p0 * sj2 = sj2 * p0 := hrel5 (j := ⟨j.1 + 2, by omega⟩) (by dsimp; omega)
    calc claspPairWord s i.1 * p0 * (claspPairWord s i.1)⁻¹ * s j
        = claspPairWord s i.1 * (p0 * sj2) * (claspPairWord s i.1)⁻¹ := by rw [hsj]; group
      _ = claspPairWord s i.1 * (sj2 * p0) * (claspPairWord s i.1)⁻¹ := by rw [hcp]
      _ = (claspPairWord s i.1 * sj2 * (claspPairWord s i.1)⁻¹) *
            (claspPairWord s i.1 * p0 * (claspPairWord s i.1)⁻¹) := by group
      _ = s j * (claspPairWord s i.1 * p0 * (claspPairWord s i.1)⁻¹) := by rw [← hsj]

/-- Same-index commutation `p_i * s_i = s_i * p_i` for `claspConjFamily s p0`, derived from the
Artin braid relation and `p_0 * s_0 = s_0 * p_0`. -/
theorem claspFamily_rel6_of_irredundant {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hrel6 : ∀ (hn : 2 ≤ n), p0 * s ⟨0, by omega⟩ = s ⟨0, by omega⟩ * p0)
    (i : Fin (n - 1)) :
    claspConjFamily s p0 i * s i = s i * claspConjFamily s p0 i := by
  rw [claspConjFamily_def]
  have hn : 2 ≤ n := by have := i.2; omega
  set s0 := s ⟨0, by omega⟩
  have hsi : s i = claspPairWord s i.1 * s0 * (claspPairWord s i.1)⁻¹ :=
    (claspPairWord_conj_zero s hσ2 i).symm
  have hc0 : p0 * s0 = s0 * p0 := hrel6 hn
  calc claspPairWord s i.1 * p0 * (claspPairWord s i.1)⁻¹ * s i
      = claspPairWord s i.1 * (p0 * s0) * (claspPairWord s i.1)⁻¹ := by rw [hsi]; group
    _ = claspPairWord s i.1 * (s0 * p0) * (claspPairWord s i.1)⁻¹ := by rw [hc0]
    _ = (claspPairWord s i.1 * s0 * (claspPairWord s i.1)⁻¹) *
          (claspPairWord s i.1 * p0 * (claspPairWord s i.1)⁻¹) := by group
    _ = s i * (claspPairWord s i.1 * p0 * (claspPairWord s i.1)⁻¹) := by rw [← hsi]

/-- Reverse adjacent clasp-braid shift `p_i * s_{i+1} * s_i = s_{i+1} * s_i * p_{i+1}` for
`claspConjFamily s p0`, derived via `braid_algorithm7` from the Artin relations,
`p_0 * s_j = s_j * p_0` (`2 ≤ j`), and
`p_0 * ((s_1 * s_0) * (s_0 * s_1)) = ((s_1 * s_0) * (s_0 * s_1)) * p_0`. -/
theorem claspFamily_rel7_of_irredundant {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hrel5 : ∀ {j : Fin (n - 1)}, 2 ≤ j.1 → p0 * s j = s j * p0)
    (hrel7 : ∀ (hn : 3 ≤ n),
      p0 * ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) =
        ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) * p0)
    {i : ℕ} (hi : i + 1 < n - 1) :
    claspConjFamily s p0 ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
      s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * claspConjFamily s p0 ⟨i + 1, hi⟩ := by
  suffices hcore :
      ((s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩) * (s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) *
          claspPairWord s i) * p0 *
        ((s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩) * (s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) *
          claspPairWord s i)⁻¹ = claspConjFamily s p0 ⟨i, by omega⟩ by
    have hp1 : claspConjFamily s p0 ⟨i + 1, hi⟩ =
        (s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) * claspPairWord s i * p0 *
          ((s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) * claspPairWord s i)⁻¹ := by
      rw [claspConjFamily_def, claspPairWord_succ_of_lt s hi]
    calc claspConjFamily s p0 ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩
        = (((s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩) * (s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) *
            claspPairWord s i) * p0 *
          ((s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩) * (s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) *
            claspPairWord s i)⁻¹) * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ := by rw [hcore]
      _ = s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ *
            ((s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) * claspPairWord s i * p0 *
              ((s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) * claspPairWord s i)⁻¹) := by group
      _ = s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * claspConjFamily s p0 ⟨i + 1, hi⟩ := by rw [hp1]
  induction i with
  | zero =>
    have hn3 : 3 ≤ n := by omega
    have hq := hrel7 hn3
    set s0 := s ⟨0, by omega⟩
    set s1 := s ⟨1, hi⟩
    rw [claspPairWord_zero, mul_one, claspConjFamily_zero]
    calc ((s1 * s0) * (s0 * s1)) * p0 * ((s1 * s0) * (s0 * s1))⁻¹
        = (p0 * ((s1 * s0) * (s0 * s1))) * ((s1 * s0) * (s0 * s1))⁻¹ := by rw [hq]
      _ = p0 := by group
  | succ k ih =>
    have hk1 : k + 1 < n - 1 := by omega
    have hih := ih hk1
    have halg := braid_algorithm7 s hσ1 hσ2 (i := k + 1) (by omega) hi
    have hidx0 : (⟨k + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨k, by omega⟩ :=
      Fin.ext (show k + 1 - 1 = k by omega)
    rw [hidx0] at halg
    set sk := s ⟨k, by omega⟩
    set sk1 := s ⟨k + 1, hk1⟩
    set sk2 := s ⟨k + 2, hi⟩
    set Qk := (sk1 * sk) * (sk * sk1)
    have hcW : sk2⁻¹ * claspPairWord s k = claspPairWord s k * sk2⁻¹ :=
      (commute_claspPairWord_of_le s hσ1 (j := ⟨k + 2, hi⟩) (by dsimp; omega)).inv_right.symm.eq
    have hX :
        (sk2 * sk1) * (sk1 * sk2) * claspPairWord s (k + 1) =
          (sk * sk1 * sk2) * (Qk * claspPairWord s k) * sk2⁻¹ := by
      rw [claspPairWord_succ_of_lt s hk1]
      calc (sk2 * sk1) * (sk1 * sk2) * ((sk * sk1) * claspPairWord s k)
          = (sk2 * sk1 * sk1 * sk2 * sk * sk1) * claspPairWord s k := by group
        _ = (sk * sk1 * sk2) * Qk * (sk2⁻¹ * claspPairWord s k) := by rw [halg]; dsimp [Qk]; group
        _ = (sk * sk1 * sk2) * (Qk * claspPairWord s k) * sk2⁻¹ := by rw [hcW]; group
    have hp0c : sk2⁻¹ * p0 * sk2 = p0 := by
      have hc : p0 * sk2 = sk2 * p0 := hrel5 (j := ⟨k + 2, hi⟩) (by dsimp; omega)
      calc sk2⁻¹ * p0 * sk2 = sk2⁻¹ * (p0 * sk2) := by group
        _ = sk2⁻¹ * (sk2 * p0) := by rw [hc]
        _ = p0 := by group
    have hpkc : sk2 * claspConjFamily s p0 ⟨k, by omega⟩ * sk2⁻¹ =
        claspConjFamily s p0 ⟨k, by omega⟩ := by
      have hc : claspConjFamily s p0 ⟨k, by omega⟩ * sk2 =
          sk2 * claspConjFamily s p0 ⟨k, by omega⟩ :=
        claspFamily_rel5_of_irredundant s p0 hσ1 hσ2 hrel5 (Or.inl (by dsimp; omega))
      rw [← hc]
      group
    rw [hX]
    calc ((sk * sk1 * sk2) * (Qk * claspPairWord s k) * sk2⁻¹) * p0 *
          ((sk * sk1 * sk2) * (Qk * claspPairWord s k) * sk2⁻¹)⁻¹
        = (sk * sk1 * sk2) *
            ((Qk * claspPairWord s k) * (sk2⁻¹ * p0 * sk2) * (Qk * claspPairWord s k)⁻¹) *
            (sk * sk1 * sk2)⁻¹ := by group
      _ = (sk * sk1) * (sk2 * claspConjFamily s p0 ⟨k, by omega⟩ * sk2⁻¹) * (sk * sk1)⁻¹ := by
          rw [hp0c, hih]; group
      _ = claspConjFamily s p0 ⟨k + 1, hk1⟩ := by
          rw [hpkc, claspConjFamily_succ_of_lt s p0 hk1]

/-- Distance-two clasp commutation `p_i * p_{i+2} = p_{i+2} * p_i` for `claspConjFamily s p0`,
derived from the Artin relations and relations 3, 5, and 7 of the single-clasp presentation. -/
theorem claspFamily_rel3_of_irredundant {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hrel3 : ∀ (hn : 4 ≤ n),
      let w := s ⟨1, by omega⟩ * s ⟨0, by omega⟩ * s ⟨2, by omega⟩ * s ⟨1, by omega⟩
      p0 * (w⁻¹ * p0 * w) = (w⁻¹ * p0 * w) * p0)
    (hrel5 : ∀ {j : Fin (n - 1)}, 2 ≤ j.1 → p0 * s j = s j * p0)
    (hrel7 : ∀ (hn : 3 ≤ n),
      p0 * ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) =
        ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) * p0)
    {i : ℕ} (hi : i + 2 < n - 1) :
    claspConjFamily s p0 ⟨i, by omega⟩ * claspConjFamily s p0 ⟨i + 2, hi⟩ =
      claspConjFamily s p0 ⟨i + 2, hi⟩ * claspConjFamily s p0 ⟨i, by omega⟩ := by
  induction i with
  | zero =>
    have hn4 : 4 ≤ n := by omega
    have hr7_0 := claspFamily_rel7_of_irredundant s p0 hσ1 hσ2 hrel5 hrel7 (i := 0) (by omega)
    have hr7_1 := claspFamily_rel7_of_irredundant s p0 hσ1 hσ2 hrel5 hrel7 (i := 1) hi
    set s0 := s ⟨0, by omega⟩
    set s1 := s ⟨1, by omega⟩
    set s2 := s ⟨2, hi⟩
    have hp1 : claspConjFamily s p0 ⟨1, by omega⟩ = (s1 * s0)⁻¹ * p0 * (s1 * s0) := by
      calc claspConjFamily s p0 ⟨1, by omega⟩
          = (s1 * s0)⁻¹ * (s1 * s0 * claspConjFamily s p0 ⟨1, by omega⟩) := by group
        _ = (s1 * s0)⁻¹ * p0 * (s1 * s0) := by
            rw [← hr7_0, claspConjFamily_zero]; group
    have hp2 : claspConjFamily s p0 ⟨2, hi⟩ =
        (s1 * s0 * s2 * s1)⁻¹ * p0 * (s1 * s0 * s2 * s1) := by
      calc claspConjFamily s p0 ⟨2, hi⟩
          = (s2 * s1)⁻¹ * (s2 * s1 * claspConjFamily s p0 ⟨2, hi⟩) := by group
        _ = (s2 * s1)⁻¹ * claspConjFamily s p0 ⟨1, by omega⟩ * (s2 * s1) := by
            rw [← hr7_1]; group
        _ = (s1 * s0 * s2 * s1)⁻¹ * p0 * (s1 * s0 * s2 * s1) := by rw [hp1]; group
    rw [claspConjFamily_zero, hp2]
    exact hrel3 hn4
  | succ k ih =>
    have hk2 : k + 2 < n - 1 := by omega
    have hih : Commute (claspConjFamily s p0 ⟨k, by omega⟩)
        (claspConjFamily s p0 ⟨k + 2, hk2⟩) := ih hk2
    set u0 := s ⟨k, by omega⟩ * s ⟨k + 1, by omega⟩
    set u2 := s ⟨k + 2, hk2⟩ * s ⟨k + 3, hi⟩
    set e := u0 * u2
    have hcomm_u2 : Commute (claspConjFamily s p0 ⟨k, by omega⟩) u2 :=
      Commute.mul_right
        (claspFamily_rel5_of_irredundant s p0 hσ1 hσ2 hrel5 (Or.inl (by dsimp; omega)))
        (claspFamily_rel5_of_irredundant s p0 hσ1 hσ2 hrel5 (Or.inl (by dsimp; omega)))
    have hcomm_u0 : Commute (claspConjFamily s p0 ⟨k + 3, hi⟩) u0 :=
      Commute.mul_right
        (claspFamily_rel5_of_irredundant s p0 hσ1 hσ2 hrel5 (Or.inr (by dsimp; omega)))
        (claspFamily_rel5_of_irredundant s p0 hσ1 hσ2 hrel5 (Or.inr (by dsimp; omega)))
    have he0 : MulAut.conj e (claspConjFamily s p0 ⟨k, by omega⟩) =
        claspConjFamily s p0 ⟨k + 1, by omega⟩ := by
      simp only [MulAut.conj_apply, e]
      have hu2 : u2 * claspConjFamily s p0 ⟨k, by omega⟩ * u2⁻¹ =
          claspConjFamily s p0 ⟨k, by omega⟩ := by
        rw [← hcomm_u2.eq]; group
      calc (u0 * u2) * claspConjFamily s p0 ⟨k, by omega⟩ * (u0 * u2)⁻¹
          = u0 * (u2 * claspConjFamily s p0 ⟨k, by omega⟩ * u2⁻¹) * u0⁻¹ := by group
        _ = u0 * claspConjFamily s p0 ⟨k, by omega⟩ * u0⁻¹ := by rw [hu2]
        _ = claspConjFamily s p0 ⟨k + 1, by omega⟩ :=
            (claspConjFamily_succ_of_lt s p0 (by omega)).symm
    have he2 : MulAut.conj e (claspConjFamily s p0 ⟨k + 2, hk2⟩) =
        claspConjFamily s p0 ⟨k + 3, hi⟩ := by
      simp only [MulAut.conj_apply, e]
      calc (u0 * u2) * claspConjFamily s p0 ⟨k + 2, hk2⟩ * (u0 * u2)⁻¹
          = u0 * (u2 * claspConjFamily s p0 ⟨k + 2, hk2⟩ * u2⁻¹) * u0⁻¹ := by group
        _ = u0 * claspConjFamily s p0 ⟨k + 3, hi⟩ * u0⁻¹ := by
            rw [← claspConjFamily_succ_of_lt s p0 hi]
        _ = claspConjFamily s p0 ⟨k + 3, hi⟩ := by rw [← hcomm_u0.eq]; group
    have hconj := hih.map (MulAut.conj e)
    rw [he0, he2] at hconj
    exact hconj.eq

/-- Cyclic-braiding clasp relation
`(s_i * p_{i+1} * s_i) * p_{i+1} = p_{i+1} * (s_i * p_{i+1} * s_i)` for `claspConjFamily s p0`,
derived from the Artin relations and relations 4 and 5 of the single-clasp presentation (without
assuming `p_0 = s_0^2`). -/
theorem claspFamily_rel4_of_irredundant {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hrel4 : ∀ (hn : 3 ≤ n),
      (s ⟨1, by omega⟩ * p0 * (s ⟨1, by omega⟩)⁻¹) * s ⟨0, by omega⟩ *
          (s ⟨1, by omega⟩ * p0 * (s ⟨1, by omega⟩)⁻¹) * s ⟨0, by omega⟩ =
        s ⟨0, by omega⟩ * (s ⟨1, by omega⟩ * p0 * (s ⟨1, by omega⟩)⁻¹) *
          s ⟨0, by omega⟩ * (s ⟨1, by omega⟩ * p0 * (s ⟨1, by omega⟩)⁻¹))
    (hrel5 : ∀ {j : Fin (n - 1)}, 2 ≤ j.1 → p0 * s j = s j * p0)
    {i : ℕ} (hi : i + 1 < n - 1) :
    (s ⟨i, by omega⟩ * claspConjFamily s p0 ⟨i + 1, hi⟩ * s ⟨i, by omega⟩) *
        claspConjFamily s p0 ⟨i + 1, hi⟩ =
      claspConjFamily s p0 ⟨i + 1, hi⟩ *
        (s ⟨i, by omega⟩ * claspConjFamily s p0 ⟨i + 1, hi⟩ * s ⟨i, by omega⟩) := by
  induction i with
  | zero =>
    have hn3 : 3 ≤ n := by omega
    set s0 := s ⟨0, by omega⟩
    set q := s ⟨1, hi⟩ * p0 * (s ⟨1, hi⟩)⁻¹
    have h4 : q * s0 * q * s0 = s0 * q * s0 * q := hrel4 hn3
    have hp1 : claspConjFamily s p0 ⟨1, hi⟩ = s0 * q * s0⁻¹ := by
      rw [claspConjFamily_succ_of_lt s p0 hi, claspConjFamily_zero]
      dsimp only [q, s0]
      group
    rw [hp1]
    calc (s0 * (s0 * q * s0⁻¹) * s0) * (s0 * q * s0⁻¹)
        = s0 * (s0 * q * s0 * q) * s0⁻¹ := by group
      _ = s0 * (q * s0 * q * s0) * s0⁻¹ := by rw [← h4]
      _ = (s0 * q * s0⁻¹) * (s0 * (s0 * q * s0⁻¹) * s0) := by group
  | succ k ih =>
    have hk1 : k + 1 < n - 1 := by omega
    have hih := ih hk1
    set sk := s ⟨k, by omega⟩
    set sk1 := s ⟨k + 1, hk1⟩
    set sk2 := s ⟨k + 2, hi⟩
    set u := sk * sk1 * sk2
    have hus : MulAut.conj u sk = sk1 := by
      simp only [MulAut.conj_apply, u]
      have hc : sk2 * sk = sk * sk2 := hσ1 (Or.inr (by dsimp; omega))
      have hbr : sk * sk1 * sk = sk1 * sk * sk1 := hσ2 hk1
      calc (sk * sk1 * sk2) * sk * (sk * sk1 * sk2)⁻¹
          = sk * sk1 * (sk2 * sk) * (sk * sk1 * sk2)⁻¹ := by group
        _ = (sk * sk1 * sk) * sk2 * (sk * sk1 * sk2)⁻¹ := by rw [hc]; group
        _ = sk1 := by rw [hbr]; group
    have hup : MulAut.conj u (claspConjFamily s p0 ⟨k + 1, hk1⟩) =
        claspConjFamily s p0 ⟨k + 2, hi⟩ := by
      simp only [MulAut.conj_apply, u]
      have hc : claspConjFamily s p0 ⟨k + 2, hi⟩ * sk =
          sk * claspConjFamily s p0 ⟨k + 2, hi⟩ :=
        claspFamily_rel5_of_irredundant s p0 hσ1 hσ2 hrel5 (Or.inr (by dsimp; omega))
      calc (sk * sk1 * sk2) * claspConjFamily s p0 ⟨k + 1, hk1⟩ * (sk * sk1 * sk2)⁻¹
          = sk * ((sk1 * sk2) * claspConjFamily s p0 ⟨k + 1, hk1⟩ * (sk1 * sk2)⁻¹) * sk⁻¹ := by
              group
        _ = sk * claspConjFamily s p0 ⟨k + 2, hi⟩ * sk⁻¹ := by
              rw [← claspConjFamily_succ_of_lt s p0 hi]
        _ = claspConjFamily s p0 ⟨k + 2, hi⟩ := by rw [← hc]; group
    have hconj := congrArg (MulAut.conj u) hih
    simpa only [map_mul, hus, hup] using hconj

/-- Clasp-square identification `p_i = s_i^2` for `claspConjFamily s p0`, derived from the Artin
braid relation and `p_0 * s_0⁻¹ = s_0`. -/
theorem claspFamily_rel9_of_irredundant {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hrel8 : ∀ (hn : 2 ≤ n), p0 * (s ⟨0, by omega⟩)⁻¹ = s ⟨0, by omega⟩)
    (i : Fin (n - 1)) :
    claspConjFamily s p0 i = s i ^ 2 := by
  rw [claspConjFamily_def]
  have hn : 2 ≤ n := by have := i.2; omega
  set s0 := s ⟨0, by omega⟩
  have hp0 : p0 = s0 ^ 2 := by
    have h : p0 * s0⁻¹ = s0 := hrel8 hn
    calc p0 = (p0 * s0⁻¹) * s0 := by group
      _ = s0 ^ 2 := by rw [h, sq]
  have hsi : claspPairWord s i.1 * s0 * (claspPairWord s i.1)⁻¹ = s i :=
    claspPairWord_conj_zero s hσ2 i
  calc claspPairWord s i.1 * p0 * (claspPairWord s i.1)⁻¹
      = (claspPairWord s i.1 * s0 * (claspPairWord s i.1)⁻¹) ^ 2 := by rw [hp0, sq, sq]; group
    _ = s i ^ 2 := by rw [hsi]

/-- Combined bond-style clasp-reduction theorem: in any group `G`, if `s : Fin (n - 1) → G` and
`p0 : G` satisfy the Artin braid relations together with single-clasp relations 3, 5, 6, and 7
(without assuming `p_0 = s_0^2` or relation 4), then `p := claspConjFamily s p0` satisfies all five
bond-style clasp-braid relations (`p_i * p_{i+2} = p_{i+2} * p_i`, `p_i * s_j = s_j * p_i` for
`|i - j| ≥ 2`, `p_i * s_i = s_i * p_i`, and both adjacent braiding-shift relations). -/
theorem claspFamily_rels_of_irredundant {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (p0 : G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hrel3 : ∀ (hn : 4 ≤ n),
      let w := s ⟨1, by omega⟩ * s ⟨0, by omega⟩ * s ⟨2, by omega⟩ * s ⟨1, by omega⟩
      p0 * (w⁻¹ * p0 * w) = (w⁻¹ * p0 * w) * p0)
    (hrel5 : ∀ {j : Fin (n - 1)}, 2 ≤ j.1 → p0 * s j = s j * p0)
    (hrel6 : ∀ (hn : 2 ≤ n), p0 * s ⟨0, by omega⟩ = s ⟨0, by omega⟩ * p0)
    (hrel7 : ∀ (hn : 3 ≤ n),
      p0 * ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) =
        ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) * p0) :
    (∀ {i : ℕ} (hi : i + 2 < n - 1),
        claspConjFamily s p0 ⟨i, by omega⟩ * claspConjFamily s p0 ⟨i + 2, hi⟩ =
          claspConjFamily s p0 ⟨i + 2, hi⟩ * claspConjFamily s p0 ⟨i, by omega⟩) ∧
      (∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
        claspConjFamily s p0 i * s j = s j * claspConjFamily s p0 i) ∧
      (∀ i : Fin (n - 1), claspConjFamily s p0 i * s i = s i * claspConjFamily s p0 i) ∧
      (∀ {i : ℕ} (hi : i + 1 < n - 1),
        claspConjFamily s p0 ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
          s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * claspConjFamily s p0 ⟨i + 1, hi⟩) ∧
      (∀ {i : ℕ} (hi : i + 1 < n - 1),
        s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * claspConjFamily s p0 ⟨i, by omega⟩ =
          claspConjFamily s p0 ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) :=
  ⟨fun hi ↦ claspFamily_rel3_of_irredundant s p0 hσ1 hσ2 hrel3 hrel5 hrel7 hi,
   fun h ↦ claspFamily_rel5_of_irredundant s p0 hσ1 hσ2 hrel5 h,
   fun i ↦ claspFamily_rel6_of_irredundant s p0 hσ2 hrel6 i,
   fun hi ↦ claspFamily_rel7_of_irredundant s p0 hσ1 hσ2 hrel5 hrel7 hi,
   fun hi ↦ claspFamily_rel8 s p0 hi⟩

end IrredundantClaspReduction

/-! ### 3. Irredundant Single-Clasp Presentation and Group Isomorphisms -/

section IrredundantClaspPresentation

/-- Generators for the irredundant single-clasp presentation of the braid group on `n` strands:
the `n - 1` Artin crossing generators `sigma k` together with a single first clasp generator
`claspOne`. -/
inductive IrredundantClaspGen (n : ℕ) : Type
  | sigma (k : Fin (n - 1))
  | claspOne
  deriving DecidableEq

/-- Free-group crossing generator `FreeGroup.of (.sigma k)`. -/
abbrev IrredundantClaspGen.ofSigma {n : ℕ} (k : Fin (n - 1)) :
    FreeGroup (IrredundantClaspGen n) :=
  FreeGroup.of (.sigma k)

/-- Defining equation for `IrredundantClaspGen.ofSigma`. -/
theorem IrredundantClaspGen.ofSigma_def {n : ℕ} (k : Fin (n - 1)) :
    IrredundantClaspGen.ofSigma k = FreeGroup.of (.sigma k) := (rfl)

/-- Free-group single-clasp generator `FreeGroup.of .claspOne`. -/
abbrev IrredundantClaspGen.ofClaspOne (n : ℕ) : FreeGroup (IrredundantClaspGen n) :=
  FreeGroup.of .claspOne

/-- Defining equation for `IrredundantClaspGen.ofClaspOne`. -/
theorem IrredundantClaspGen.ofClaspOne_def (n : ℕ) :
    IrredundantClaspGen.ofClaspOne n = FreeGroup.of .claspOne := (rfl)

open IrredundantClaspGen in
/-- Defining relator predicate on `FreeGroup (IrredundantClaspGen n)` for the reduced single-clasp
presentation of the braid group on `n` strands, encoding the two Artin relation families together
with the six single-clasp relations gated by strand count `n`. -/
inductive IrredundantClaspRel (n : ℕ) : FreeGroup (IrredundantClaspGen n) → Prop
  | sigma1 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      IrredundantClaspRel n ((ofSigma i * ofSigma j) * (ofSigma j * ofSigma i)⁻¹)
  | sigma2 {i : ℕ} (hi : i + 1 < n - 1) :
      IrredundantClaspRel n ((ofSigma ⟨i, by omega⟩ * ofSigma ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩) *
        (ofSigma ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩ * ofSigma ⟨i + 1, hi⟩)⁻¹)
  | rel3 (hn : 4 ≤ n) :
      IrredundantClaspRel n
        ((ofClaspOne n *
            ((ofSigma ⟨1, by omega⟩ * ofSigma ⟨0, by omega⟩ *
                ofSigma ⟨2, by omega⟩ * ofSigma ⟨1, by omega⟩)⁻¹ *
              ofClaspOne n *
              (ofSigma ⟨1, by omega⟩ * ofSigma ⟨0, by omega⟩ *
                ofSigma ⟨2, by omega⟩ * ofSigma ⟨1, by omega⟩))) *
          (((ofSigma ⟨1, by omega⟩ * ofSigma ⟨0, by omega⟩ *
                ofSigma ⟨2, by omega⟩ * ofSigma ⟨1, by omega⟩)⁻¹ *
              ofClaspOne n *
              (ofSigma ⟨1, by omega⟩ * ofSigma ⟨0, by omega⟩ *
                ofSigma ⟨2, by omega⟩ * ofSigma ⟨1, by omega⟩)) *
            ofClaspOne n)⁻¹)
  | rel4 (hn : 3 ≤ n) :
      IrredundantClaspRel n
        ((((ofSigma ⟨1, by omega⟩ * ofClaspOne n * (ofSigma ⟨1, by omega⟩)⁻¹) *
              ofSigma ⟨0, by omega⟩ *
              (ofSigma ⟨1, by omega⟩ * ofClaspOne n * (ofSigma ⟨1, by omega⟩)⁻¹) *
              ofSigma ⟨0, by omega⟩)) *
          (ofSigma ⟨0, by omega⟩ *
              (ofSigma ⟨1, by omega⟩ * ofClaspOne n * (ofSigma ⟨1, by omega⟩)⁻¹) *
              ofSigma ⟨0, by omega⟩ *
              (ofSigma ⟨1, by omega⟩ * ofClaspOne n * (ofSigma ⟨1, by omega⟩)⁻¹))⁻¹)
  | rel5 {j : Fin (n - 1)} (hj : 2 ≤ j.1) :
      IrredundantClaspRel n ((ofClaspOne n * ofSigma j) * (ofSigma j * ofClaspOne n)⁻¹)
  | rel6 (hn : 2 ≤ n) :
      IrredundantClaspRel n
        ((ofClaspOne n * ofSigma ⟨0, by omega⟩) * (ofSigma ⟨0, by omega⟩ * ofClaspOne n)⁻¹)
  | rel7 (hn : 3 ≤ n) :
      IrredundantClaspRel n
        ((ofClaspOne n *
            ((ofSigma ⟨1, by omega⟩ * ofSigma ⟨0, by omega⟩) *
              (ofSigma ⟨0, by omega⟩ * ofSigma ⟨1, by omega⟩))) *
          (((ofSigma ⟨1, by omega⟩ * ofSigma ⟨0, by omega⟩) *
              (ofSigma ⟨0, by omega⟩ * ofSigma ⟨1, by omega⟩)) *
            ofClaspOne n)⁻¹)
  | rel8 (hn : 2 ≤ n) :
      IrredundantClaspRel n
        ((ofClaspOne n * (ofSigma ⟨0, by omega⟩)⁻¹) * (ofSigma ⟨0, by omega⟩)⁻¹)

/-- Set of defining relators for `IrredundantClaspBraidGroup n`. -/
def irredundantClaspRelSet (n : ℕ) : Set (FreeGroup (IrredundantClaspGen n)) :=
  {w | IrredundantClaspRel n w}

/-- Membership in `irredundantClaspRelSet n` unfolds to `IrredundantClaspRel n`. -/
@[simp, grind =] theorem mem_irredundantClaspRelSet_iff {n : ℕ}
    {w : FreeGroup (IrredundantClaspGen n)} :
    w ∈ irredundantClaspRelSet n ↔ IrredundantClaspRel n w := Iff.rfl

/-- Irredundant single-clasp presentation of the braid group on `n` strands,
`PresentedGroup (irredundantClaspRelSet n)`. -/
abbrev IrredundantClaspBraidGroup (n : ℕ) : Type := PresentedGroup (irredundantClaspRelSet n)

/-- Elementary crossing generator `σ_k` in `IrredundantClaspBraidGroup n`. -/
def irredundantClaspSigma {n : ℕ} (k : Fin (n - 1)) : IrredundantClaspBraidGroup n :=
  PresentedGroup.of (.sigma k)

/-- Defining equation for `irredundantClaspSigma`. -/
theorem irredundantClaspSigma_def {n : ℕ} (k : Fin (n - 1)) :
    irredundantClaspSigma k = PresentedGroup.of (rels := irredundantClaspRelSet n) (.sigma k) :=
  (rfl)

/-- Single first-clasp generator `p_0` in `IrredundantClaspBraidGroup n`. -/
def irredundantClaspOne (n : ℕ) : IrredundantClaspBraidGroup n :=
  PresentedGroup.of .claspOne

/-- Defining equation for `irredundantClaspOne`. -/
theorem irredundantClaspOne_def (n : ℕ) :
    irredundantClaspOne n = PresentedGroup.of (rels := irredundantClaspRelSet n) .claspOne := (rfl)

/-- Distant crossing commutation in `IrredundantClaspBraidGroup n`. -/
theorem irredundantClaspSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    irredundantClaspSigma i * irredundantClaspSigma j =
      irredundantClaspSigma j * irredundantClaspSigma i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.sigma1 h)

/-- Adjacent Artin braid relation in `IrredundantClaspBraidGroup n`. -/
theorem irredundantClaspSigma_braid {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    irredundantClaspSigma ⟨i, by omega⟩ * irredundantClaspSigma ⟨i + 1, hi⟩ *
        irredundantClaspSigma ⟨i, by omega⟩ =
      irredundantClaspSigma ⟨i + 1, hi⟩ * irredundantClaspSigma ⟨i, by omega⟩ *
        irredundantClaspSigma ⟨i + 1, hi⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.sigma2 hi)

private lemma irredundantClaspSigma_braid_of_eq {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    irredundantClaspSigma i * irredundantClaspSigma j * irredundantClaspSigma i =
      irredundantClaspSigma j * irredundantClaspSigma i * irredundantClaspSigma j := by
  have hi1 : i.1 + 1 < n - 1 := by omega
  have hj : j = ⟨i.1 + 1, hi1⟩ := Fin.ext hij.symm
  rw [hj]
  exact irredundantClaspSigma_braid hi1

/-- Relation 3 in `IrredundantClaspBraidGroup n` (`4 ≤ n`): `p_0` commutes with `w⁻¹ * p_0 * w`
for `w = σ_1 * σ_0 * σ_2 * σ_1`. -/
theorem irredundantClaspOne_rel3 {n : ℕ} (hn : 4 ≤ n) :
    let w := irredundantClaspSigma (n := n) ⟨1, by omega⟩ * irredundantClaspSigma ⟨0, by omega⟩ *
      irredundantClaspSigma ⟨2, by omega⟩ * irredundantClaspSigma ⟨1, by omega⟩
    irredundantClaspOne n * (w⁻¹ * irredundantClaspOne n * w) =
      (w⁻¹ * irredundantClaspOne n * w) * irredundantClaspOne n :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.rel3 hn)

/-- Relation 4 in `IrredundantClaspBraidGroup n` (`3 ≤ n`): cyclic braiding between `σ_0` and
`σ_1 * p_0 * σ_1⁻¹`. -/
theorem irredundantClaspOne_rel4 {n : ℕ} (hn : 3 ≤ n) :
    let q := irredundantClaspSigma (n := n) ⟨1, by omega⟩ * irredundantClaspOne n *
      (irredundantClaspSigma ⟨1, by omega⟩)⁻¹
    q * irredundantClaspSigma ⟨0, by omega⟩ * q * irredundantClaspSigma ⟨0, by omega⟩ =
      irredundantClaspSigma ⟨0, by omega⟩ * q * irredundantClaspSigma ⟨0, by omega⟩ * q :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.rel4 hn)

/-- Relation 5 in `IrredundantClaspBraidGroup n`: `p_0` commutes with `σ_j` for `2 ≤ j`. -/
theorem irredundantClaspOne_rel5 {n : ℕ} {j : Fin (n - 1)} (hj : 2 ≤ j.1) :
    irredundantClaspOne n * irredundantClaspSigma j =
      irredundantClaspSigma j * irredundantClaspOne n :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.rel5 hj)

/-- Relation 6 in `IrredundantClaspBraidGroup n` (`2 ≤ n`): `p_0` commutes with `σ_0`. -/
theorem irredundantClaspOne_rel6 {n : ℕ} (hn : 2 ≤ n) :
    irredundantClaspOne n * irredundantClaspSigma ⟨0, by omega⟩ =
      irredundantClaspSigma ⟨0, by omega⟩ * irredundantClaspOne n :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.rel6 hn)

/-- Relation 7 in `IrredundantClaspBraidGroup n` (`3 ≤ n`): `p_0` commutes with
`(σ_1 * σ_0) * (σ_0 * σ_1)`. -/
theorem irredundantClaspOne_rel7 {n : ℕ} (hn : 3 ≤ n) :
    irredundantClaspOne n *
        ((irredundantClaspSigma ⟨1, by omega⟩ * irredundantClaspSigma ⟨0, by omega⟩) *
          (irredundantClaspSigma ⟨0, by omega⟩ * irredundantClaspSigma ⟨1, by omega⟩)) =
      ((irredundantClaspSigma ⟨1, by omega⟩ * irredundantClaspSigma ⟨0, by omega⟩) *
          (irredundantClaspSigma ⟨0, by omega⟩ * irredundantClaspSigma ⟨1, by omega⟩)) *
        irredundantClaspOne n :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.rel7 hn)

/-- Relation 8 in `IrredundantClaspBraidGroup n` (`2 ≤ n`): `p_0 * σ_0⁻¹ = σ_0`. -/
theorem irredundantClaspOne_rel8 {n : ℕ} (hn : 2 ≤ n) :
    irredundantClaspOne n * (irredundantClaspSigma ⟨0, by omega⟩)⁻¹ =
      irredundantClaspSigma ⟨0, by omega⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (IrredundantClaspRel.rel8 hn)

/-- Equivalent square form `p_0 = σ_0^2` of relation 8 in `IrredundantClaspBraidGroup n`
(`2 ≤ n`). -/
theorem irredundantClaspOne_eq_sigma_zero_sq {n : ℕ} (hn : 2 ≤ n) :
    irredundantClaspOne n = irredundantClaspSigma ⟨0, by omega⟩ ^ 2 := by
  have h := irredundantClaspOne_rel8 hn
  calc irredundantClaspOne n
      = (irredundantClaspOne n * (irredundantClaspSigma ⟨0, by omega⟩)⁻¹) *
          irredundantClaspSigma ⟨0, by omega⟩ := by group
    _ = irredundantClaspSigma ⟨0, by omega⟩ ^ 2 := by rw [h, sq]

/-- Universal lift out of `IrredundantClaspBraidGroup n` for a crossing family `fσ` and single
clasp element `p0` in a group `G` satisfying the eight defining relation families. -/
def IrredundantClaspBraidGroup.lift {n : ℕ} {G : Type*} [Group G]
    (fσ : Fin (n - 1) → G) (p0 : G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hσ2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fσ ⟨i, by omega⟩ * fσ ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩ =
        fσ ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩ * fσ ⟨i + 1, hi⟩)
    (hr3 : ∀ (hn : 4 ≤ n),
      let w := fσ ⟨1, by omega⟩ * fσ ⟨0, by omega⟩ * fσ ⟨2, by omega⟩ * fσ ⟨1, by omega⟩
      p0 * (w⁻¹ * p0 * w) = (w⁻¹ * p0 * w) * p0)
    (hr4 : ∀ (hn : 3 ≤ n),
      let q := fσ ⟨1, by omega⟩ * p0 * (fσ ⟨1, by omega⟩)⁻¹
      q * fσ ⟨0, by omega⟩ * q * fσ ⟨0, by omega⟩ =
        fσ ⟨0, by omega⟩ * q * fσ ⟨0, by omega⟩ * q)
    (hr5 : ∀ {j : Fin (n - 1)}, 2 ≤ j.1 → p0 * fσ j = fσ j * p0)
    (hr6 : ∀ (hn : 2 ≤ n), p0 * fσ ⟨0, by omega⟩ = fσ ⟨0, by omega⟩ * p0)
    (hr7 : ∀ (hn : 3 ≤ n),
      p0 * ((fσ ⟨1, by omega⟩ * fσ ⟨0, by omega⟩) * (fσ ⟨0, by omega⟩ * fσ ⟨1, by omega⟩)) =
        ((fσ ⟨1, by omega⟩ * fσ ⟨0, by omega⟩) * (fσ ⟨0, by omega⟩ * fσ ⟨1, by omega⟩)) * p0)
    (hr8 : ∀ (hn : 2 ≤ n), p0 * (fσ ⟨0, by omega⟩)⁻¹ = fσ ⟨0, by omega⟩) :
    IrredundantClaspBraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun g ↦ match g with | .sigma k => fσ k | .claspOne => p0)
    fun w hw ↦ by
      rcases hw with ⟨h⟩ | @⟨i, hi⟩ | ⟨hn⟩ | ⟨hn⟩ | ⟨hj⟩ | ⟨hn⟩ | ⟨hn⟩ | ⟨hn⟩ <;>
        simp only [IrredundantClaspGen.ofSigma_def, IrredundantClaspGen.ofClaspOne_def, map_mul,
          map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exacts [hσ1 h, hσ2 hi, hr3 hn, hr4 hn, hr5 hj, hr6 hn, hr7 hn, hr8 hn]

/-- `IrredundantClaspBraidGroup.lift` evaluates to `fσ k` on `irredundantClaspSigma k`. -/
@[simp, grind =] theorem IrredundantClaspBraidGroup.lift_sigma {n : ℕ} {G : Type*} [Group G]
    (fσ : Fin (n - 1) → G) (p0 : G) (hσ1) (hσ2) (hr3) (hr4) (hr5) (hr6) (hr7) (hr8)
    (k : Fin (n - 1)) :
    IrredundantClaspBraidGroup.lift fσ p0 hσ1 hσ2 hr3 hr4 hr5 hr6 hr7 hr8
        (irredundantClaspSigma k) = fσ k :=
  PresentedGroup.toGroup.of _

/-- `IrredundantClaspBraidGroup.lift` evaluates to `p0` on `irredundantClaspOne n`. -/
@[simp, grind =] theorem IrredundantClaspBraidGroup.lift_claspOne {n : ℕ} {G : Type*} [Group G]
    (fσ : Fin (n - 1) → G) (p0 : G) (hσ1) (hσ2) (hr3) (hr4) (hr5) (hr6) (hr7) (hr8) :
    IrredundantClaspBraidGroup.lift fσ p0 hσ1 hσ2 hr3 hr4 hr5 hr6 hr7 hr8
        (irredundantClaspOne n) = p0 :=
  PresentedGroup.toGroup.of _

/-- Homomorphisms out of `IrredundantClaspBraidGroup n` are determined on `irredundantClaspSigma`
and `irredundantClaspOne`. -/
@[ext] theorem IrredundantClaspBraidGroup.hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : IrredundantClaspBraidGroup n →* G}
    (hσ : ∀ k : Fin (n - 1), φ (irredundantClaspSigma k) = ψ (irredundantClaspSigma k))
    (hp : φ (irredundantClaspOne n) = ψ (irredundantClaspOne n)) : φ = ψ :=
  PresentedGroup.ext fun g ↦ match g with | .sigma k => hσ k | .claspOne => hp

/-- For `n < 2`, no crossing generators or relations apply in `IrredundantClaspBraidGroup n`, so
`irredundantClaspOne n` generates an infinite cyclic group isomorphic to `Multiplicative ℤ`
(contrasting with `BraidGroup n`, which is trivial when `n < 2`). -/
def irredundantClaspBraidGroupEquiv_of_lt_two {n : ℕ} (hn : n < 2) :
    IrredundantClaspBraidGroup n ≃* Multiplicative ℤ :=
  let toZ : IrredundantClaspBraidGroup n →* Multiplicative ℤ :=
    IrredundantClaspBraidGroup.lift (fun k ↦ absurd k.2 (by omega)) (Multiplicative.ofAdd 1)
      (fun {i _} _ ↦ absurd i.2 (by omega)) (fun hi ↦ absurd hi (by omega))
      (fun h4 ↦ absurd h4 (by omega)) (fun h3 ↦ absurd h3 (by omega))
      (fun {j} _ ↦ absurd j.2 (by omega)) (fun h2 ↦ absurd h2 (by omega))
      (fun h3 ↦ absurd h3 (by omega)) (fun h2 ↦ absurd h2 (by omega))
  let fromZ : Multiplicative ℤ →* IrredundantClaspBraidGroup n :=
    zpowersHom (IrredundantClaspBraidGroup n) (irredundantClaspOne n)
  MonoidHom.toMulEquiv toZ fromZ
    (IrredundantClaspBraidGroup.hom_ext (fun k ↦ absurd k.2 (by omega)) (by simp [toZ, fromZ]))
    (by
      ext1
      change toZ (fromZ (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1
      simp [toZ, fromZ])

/-- Reconstructed `k`-th clasp generator inside `IrredundantClaspBraidGroup n`, defined by
conjugating `irredundantClaspOne n` by `claspPairWord irredundantClaspSigma k.1`. -/
def irredundantClaspAt {n : ℕ} (k : Fin (n - 1)) : IrredundantClaspBraidGroup n :=
  claspPairWord irredundantClaspSigma k.1 * irredundantClaspOne n *
    (claspPairWord irredundantClaspSigma k.1)⁻¹

/-- Defining equation for `irredundantClaspAt` in terms of `claspConjFamily`. -/
theorem irredundantClaspAt_def {n : ℕ} (k : Fin (n - 1)) :
    irredundantClaspAt k =
      claspConjFamily irredundantClaspSigma (irredundantClaspOne n) k := (rfl)

/-- At index `0`, `irredundantClaspAt ⟨0, h0⟩` coincides with `irredundantClaspOne n`. -/
@[simp, grind =] theorem irredundantClaspAt_zero {n : ℕ} (h0 : 0 < n - 1) :
    irredundantClaspAt ⟨0, h0⟩ = irredundantClaspOne n := by
  simp [irredundantClaspAt_def]

/-- Every reconstructed clasp `irredundantClaspAt k` equals `irredundantClaspSigma k ^ 2` in
`IrredundantClaspBraidGroup n`. -/
theorem irredundantClaspAt_eq_sigma_sq {n : ℕ} (k : Fin (n - 1)) :
    irredundantClaspAt k = irredundantClaspSigma k ^ 2 := by
  rw [irredundantClaspAt_def]
  exact claspFamily_rel9_of_irredundant irredundantClaspSigma (irredundantClaspOne n)
    (fun hi ↦ irredundantClaspSigma_braid hi) (fun hn ↦ irredundantClaspOne_rel8 hn) k

private def claspBraidToIrredundant (n : ℕ) : ClaspBraidGroup n →* IrredundantClaspBraidGroup n :=
  ClaspBraidGroup.lift irredundantClaspSigma irredundantClaspAt
    (fun h ↦ irredundantClaspSigma_comm h)
    (fun hij ↦ irredundantClaspSigma_braid_of_eq hij)
    (fun hi ↦ by
      simp only [irredundantClaspAt_def]
      exact claspFamily_rel3_of_irredundant irredundantClaspSigma (irredundantClaspOne n)
        (fun h ↦ irredundantClaspSigma_comm h) (fun hi' ↦ irredundantClaspSigma_braid hi')
        (fun hn ↦ irredundantClaspOne_rel3 hn) (fun hj ↦ irredundantClaspOne_rel5 hj)
        (fun hn ↦ irredundantClaspOne_rel7 hn) hi)
    (fun hi ↦ by
      simp only [irredundantClaspAt_def]
      exact claspFamily_rel4_of_irredundant irredundantClaspSigma (irredundantClaspOne n)
        (fun h ↦ irredundantClaspSigma_comm h) (fun hi' ↦ irredundantClaspSigma_braid hi')
        (fun hn ↦ irredundantClaspOne_rel4 hn) (fun hj ↦ irredundantClaspOne_rel5 hj) hi)
    (fun h ↦ by
      simp only [irredundantClaspAt_def]
      exact claspFamily_rel5_of_irredundant irredundantClaspSigma (irredundantClaspOne n)
        (fun h' ↦ irredundantClaspSigma_comm h') (fun hi' ↦ irredundantClaspSigma_braid hi')
        (fun hj ↦ irredundantClaspOne_rel5 hj) h)
    (fun i ↦ by
      simp only [irredundantClaspAt_def]
      exact claspFamily_rel6_of_irredundant irredundantClaspSigma (irredundantClaspOne n)
        (fun hi' ↦ irredundantClaspSigma_braid hi') (fun hn ↦ irredundantClaspOne_rel6 hn) i)
    (fun hi ↦ by
      simp only [irredundantClaspAt_def]
      exact claspFamily_rel7_of_irredundant irredundantClaspSigma (irredundantClaspOne n)
        (fun h ↦ irredundantClaspSigma_comm h) (fun hi' ↦ irredundantClaspSigma_braid hi')
        (fun hj ↦ irredundantClaspOne_rel5 hj) (fun hn ↦ irredundantClaspOne_rel7 hn) hi)
    (fun hi ↦ by
      simp only [irredundantClaspAt_def]
      exact claspFamily_rel8 irredundantClaspSigma (irredundantClaspOne n) hi)
    (fun i ↦ irredundantClaspAt_eq_sigma_sq i)

private lemma braid_irredundant_rel3 {n : ℕ} (hn : 4 ≤ n) :
    let w := sigma (n := n) ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ *
      sigma ⟨2, by omega⟩ * sigma ⟨1, by omega⟩
    claspGen ⟨0, by omega⟩ * (w⁻¹ * claspGen ⟨0, by omega⟩ * w) =
      (w⁻¹ * claspGen ⟨0, by omega⟩ * w) * claspGen ⟨0, by omega⟩ := by
  intro w
  have hw2 : w⁻¹ * claspGen ⟨0, by omega⟩ * w = claspGen ⟨2, by omega⟩ := by
    have h0 := claspGen_succ_eq_conj_inv_sigma_succ_mul_sigma (n := n) (i := 0) (by omega)
    have h1 := claspGen_succ_eq_conj_inv_sigma_succ_mul_sigma (n := n) (i := 1) (by omega)
    rw [h1, h0]
    dsimp [w]
    group
  rw [hw2]
  exact claspGen_comm_add_two (n := n) (i := 0) (by omega)

private lemma braid_irredundant_rel4 {n : ℕ} (hn : 3 ≤ n) :
    let q := sigma (n := n) ⟨1, by omega⟩ * claspGen ⟨0, by omega⟩ *
      (sigma ⟨1, by omega⟩)⁻¹
    q * sigma ⟨0, by omega⟩ * q * sigma ⟨0, by omega⟩ =
      sigma ⟨0, by omega⟩ * q * sigma ⟨0, by omega⟩ * q := by
  intro q
  set s0 := sigma (n := n) ⟨0, by omega⟩
  have hcomm : (s0 * claspGen ⟨1, by omega⟩ * s0) * claspGen ⟨1, by omega⟩ =
      claspGen ⟨1, by omega⟩ * (s0 * claspGen ⟨1, by omega⟩ * s0) :=
    sigma_claspGen_succ_sigma_comm (n := n) (i := 0) (by omega)
  have hp1 : claspGen (n := n) ⟨1, by omega⟩ = s0 * q * s0⁻¹ := by
    rw [claspGen_succ_eq_conj_sigma_mul_sigma_succ (n := n) (i := 0) (by omega)]
    dsimp [q, s0]
    group
  rw [hp1] at hcomm
  calc q * s0 * q * s0
      = s0⁻¹ * ((s0 * q * s0⁻¹) * (s0 * (s0 * q * s0⁻¹) * s0)) * s0 := by group
    _ = s0⁻¹ * ((s0 * (s0 * q * s0⁻¹) * s0) * (s0 * q * s0⁻¹)) * s0 := by rw [← hcomm]
    _ = s0 * q * s0 * q := by group

private def irredundantToBraid {n : ℕ} (hn : 2 ≤ n) :
    IrredundantClaspBraidGroup n →* BraidGroup n :=
  IrredundantClaspBraidGroup.lift sigma (claspGen ⟨0, by omega⟩)
    (fun h ↦ sigma_mul_sigma_comm h)
    (fun _ ↦ sigma_braid (Or.inl rfl))
    (fun hn4 ↦ braid_irredundant_rel3 hn4)
    (fun hn3 ↦ braid_irredundant_rel4 hn3)
    (fun hj ↦ claspGen_mul_sigma_comm (Or.inl hj))
    (fun _ ↦ by rw [claspGen_def]; group)
    (fun hn3 ↦ (sigma_succ_sigma_sigma_sigma_succ_mul_claspGen (n := n) (i := 0) (by omega)).symm)
    (fun _ ↦ claspGen_mul_sigma_inv ⟨0, by omega⟩)

private def irredundantToClaspBraid {n : ℕ} (hn : 2 ≤ n) :
    IrredundantClaspBraidGroup n →* ClaspBraidGroup n :=
  (claspBraidGroupEquiv n).symm.toMonoidHom.comp (irredundantToBraid hn)

/-- Group isomorphism `IrredundantClaspBraidGroup n ≃* ClaspBraidGroup n` (`2 ≤ n`) between the
reduced single-clasp presentation and the redundant clasp presentation of `B_n`. -/
def irredundantClaspToClaspBraidEquiv {n : ℕ} (hn : 2 ≤ n) :
    IrredundantClaspBraidGroup n ≃* ClaspBraidGroup n :=
  MonoidHom.toMulEquiv (irredundantToClaspBraid hn) (claspBraidToIrredundant n)
    (IrredundantClaspBraidGroup.hom_ext
      (fun k ↦ by simp [irredundantToClaspBraid, irredundantToBraid, claspBraidToIrredundant])
      (by simp [irredundantToClaspBraid, irredundantToBraid, claspBraidToIrredundant]))
    (ClaspBraidGroup.hom_ext
      (fun k ↦ by simp [irredundantToClaspBraid, irredundantToBraid, claspBraidToIrredundant])
      (fun k ↦ by
        simp [irredundantToClaspBraid, irredundantToBraid, claspBraidToIrredundant,
          irredundantClaspAt_eq_sigma_sq, ← claspBraidClasp_eq_sigma_sq]))

/-- `irredundantClaspToClaspBraidEquiv hn` maps `irredundantClaspSigma k` to
`claspBraidSigma k`. -/
@[simp, grind =] theorem irredundantClaspToClaspBraidEquiv_sigma {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    irredundantClaspToClaspBraidEquiv hn (irredundantClaspSigma k) = claspBraidSigma k := by
  simp [irredundantClaspToClaspBraidEquiv, irredundantToClaspBraid, irredundantToBraid]

/-- `irredundantClaspToClaspBraidEquiv hn` maps `irredundantClaspOne n` to
`claspBraidClasp ⟨0, _⟩`. -/
@[simp, grind =] theorem irredundantClaspToClaspBraidEquiv_claspOne {n : ℕ} (hn : 2 ≤ n) :
    irredundantClaspToClaspBraidEquiv hn (irredundantClaspOne n) =
      claspBraidClasp ⟨0, by omega⟩ := by
  simp [irredundantClaspToClaspBraidEquiv, irredundantToClaspBraid, irredundantToBraid]

/-- `irredundantClaspToClaspBraidEquiv hn` maps `irredundantClaspAt k` to `claspBraidClasp k`. -/
@[simp, grind =] theorem irredundantClaspToClaspBraidEquiv_claspAt {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    irredundantClaspToClaspBraidEquiv hn (irredundantClaspAt k) = claspBraidClasp k := by
  rw [irredundantClaspAt_eq_sigma_sq, map_pow, irredundantClaspToClaspBraidEquiv_sigma,
    claspBraidClasp_eq_sigma_sq]

/-- `(irredundantClaspToClaspBraidEquiv hn).symm` maps `claspBraidSigma k` to
`irredundantClaspSigma k`. -/
@[simp, grind =] theorem irredundantClaspToClaspBraidEquiv_symm_sigma {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    (irredundantClaspToClaspBraidEquiv hn).symm (claspBraidSigma k) = irredundantClaspSigma k := by
  simp [irredundantClaspToClaspBraidEquiv, claspBraidToIrredundant]

/-- `(irredundantClaspToClaspBraidEquiv hn).symm` maps `claspBraidClasp k` to
`irredundantClaspAt k`. -/
@[simp, grind =] theorem irredundantClaspToClaspBraidEquiv_symm_clasp {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    (irredundantClaspToClaspBraidEquiv hn).symm (claspBraidClasp k) = irredundantClaspAt k := by
  simp [irredundantClaspToClaspBraidEquiv, claspBraidToIrredundant]

/-- Main group isomorphism `IrredundantClaspBraidGroup n ≃* BraidGroup n` (`2 ≤ n`), establishing
the irredundant single-clasp presentation of the braid group on `n` strands. -/
def irredundantClaspBraidGroupEquiv {n : ℕ} (hn : 2 ≤ n) :
    IrredundantClaspBraidGroup n ≃* BraidGroup n :=
  (irredundantClaspToClaspBraidEquiv hn).trans (claspBraidGroupEquiv n)

/-- `irredundantClaspBraidGroupEquiv hn` maps `irredundantClaspSigma k` to `sigma k`. -/
@[simp, grind =] theorem irredundantClaspBraidGroupEquiv_sigma {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    irredundantClaspBraidGroupEquiv hn (irredundantClaspSigma k) = sigma k := by
  simp [irredundantClaspBraidGroupEquiv]

/-- `irredundantClaspBraidGroupEquiv hn` maps `irredundantClaspOne n` to `claspGen ⟨0, _⟩`. -/
@[simp, grind =] theorem irredundantClaspBraidGroupEquiv_claspOne {n : ℕ} (hn : 2 ≤ n) :
    irredundantClaspBraidGroupEquiv hn (irredundantClaspOne n) = claspGen ⟨0, by omega⟩ := by
  simp [irredundantClaspBraidGroupEquiv]

/-- `irredundantClaspBraidGroupEquiv hn` maps `irredundantClaspAt k` to `claspGen k`. -/
@[simp, grind =] theorem irredundantClaspBraidGroupEquiv_claspAt {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    irredundantClaspBraidGroupEquiv hn (irredundantClaspAt k) = claspGen k := by
  simp [irredundantClaspBraidGroupEquiv]

/-- `(irredundantClaspBraidGroupEquiv hn).symm` maps `sigma k` to `irredundantClaspSigma k`. -/
@[simp, grind =] theorem irredundantClaspBraidGroupEquiv_symm_sigma {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    (irredundantClaspBraidGroupEquiv hn).symm (sigma k) = irredundantClaspSigma k := by
  simp [irredundantClaspBraidGroupEquiv]

/-- `(irredundantClaspBraidGroupEquiv hn).symm` maps `claspGen k` to `irredundantClaspAt k`. -/
@[simp, grind =] theorem irredundantClaspBraidGroupEquiv_symm_claspGen {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    (irredundantClaspBraidGroupEquiv hn).symm (claspGen k) = irredundantClaspAt k := by
  simp [irredundantClaspBraidGroupEquiv]

/-- Normal closure of the single clasp generator `irredundantClaspOne n` inside
`IrredundantClaspBraidGroup n`. -/
def irredundantClaspPureSubgroup (n : ℕ) : Subgroup (IrredundantClaspBraidGroup n) :=
  Subgroup.normalClosure {irredundantClaspOne n}

/-- Defining equation for `irredundantClaspPureSubgroup n`. -/
theorem irredundantClaspPureSubgroup_def (n : ℕ) :
    irredundantClaspPureSubgroup n = Subgroup.normalClosure {irredundantClaspOne n} := (rfl)

/-- The single clasp generator `irredundantClaspOne n` belongs to `irredundantClaspPureSubgroup n`.
-/
theorem irredundantClaspOne_mem_irredundantClaspPureSubgroup (n : ℕ) :
    irredundantClaspOne n ∈ irredundantClaspPureSubgroup n :=
  Subgroup.subset_normalClosure rfl

/-- Every reconstructed clasp `irredundantClaspAt k` belongs to `irredundantClaspPureSubgroup n`. -/
theorem irredundantClaspAt_mem_irredundantClaspPureSubgroup {n : ℕ} (k : Fin (n - 1)) :
    irredundantClaspAt k ∈ irredundantClaspPureSubgroup n := by
  have hnorm : (irredundantClaspPureSubgroup n).Normal := by
    rw [irredundantClaspPureSubgroup_def]; infer_instance
  rw [irredundantClaspAt_def, claspConjFamily_def]
  exact hnorm.conj_mem _ (irredundantClaspOne_mem_irredundantClaspPureSubgroup n) _

/-- For `2 ≤ n`, `irredundantClaspPureSubgroup n` equals the preimage of `pureSubgroup n` under
`irredundantClaspBraidGroupEquiv hn`. -/
theorem irredundantClaspPureSubgroup_eq_comap {n : ℕ} (hn : 2 ≤ n) :
    irredundantClaspPureSubgroup n =
      (pureSubgroup n).comap (irredundantClaspBraidGroupEquiv hn).toMonoidHom := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ rfl
    change irredundantClaspBraidGroupEquiv hn (irredundantClaspOne n) ∈ pureSubgroup n
    rw [irredundantClaspBraidGroupEquiv_claspOne]
    exact claspGen_mem_pureSubgroup ⟨0, by omega⟩
  · intro x hx
    have hnorm0 : (irredundantClaspPureSubgroup n).Normal := by
      rw [irredundantClaspPureSubgroup_def]; infer_instance
    have hnorm : ((irredundantClaspPureSubgroup n).comap
        (irredundantClaspBraidGroupEquiv hn).symm.toMonoidHom).Normal :=
      ⟨fun y hy g ↦ by
        change (irredundantClaspBraidGroupEquiv hn).symm (g * y * g⁻¹) ∈
          irredundantClaspPureSubgroup n
        rw [map_mul, map_mul, map_inv]
        exact hnorm0.conj_mem _ hy _⟩
    have hle : pureSubgroup n ≤
        (irredundantClaspPureSubgroup n).comap
          (irredundantClaspBraidGroupEquiv hn).symm.toMonoidHom := by
      rw [pureSubgroup_eq_normalClosure_firstClasp hn]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      change (irredundantClaspBraidGroupEquiv hn).symm (claspGen ⟨0, by omega⟩) ∈
        irredundantClaspPureSubgroup n
      rw [irredundantClaspBraidGroupEquiv_symm_claspGen, irredundantClaspAt_zero]
      exact irredundantClaspOne_mem_irredundantClaspPureSubgroup n
    have hx' : (irredundantClaspBraidGroupEquiv hn).symm
        (irredundantClaspBraidGroupEquiv hn x) ∈ irredundantClaspPureSubgroup n := hle hx
    rwa [MulEquiv.symm_apply_apply] at hx'

/-- Induced group isomorphism `irredundantClaspPureSubgroup n ≃* pureSubgroup n` (`2 ≤ n`),
identifying the normal closure of the single clasp generator `p_0` with the pure braid group. -/
def irredundantClaspPureSubgroupEquiv {n : ℕ} (hn : 2 ≤ n) :
    irredundantClaspPureSubgroup n ≃* pureSubgroup n where
  toFun x := ⟨irredundantClaspBraidGroupEquiv hn x.1,
    (SetLike.ext_iff.mp (irredundantClaspPureSubgroup_eq_comap hn) x.1).mp x.2⟩
  invFun p := ⟨(irredundantClaspBraidGroupEquiv hn).symm p.1,
    (SetLike.ext_iff.mp (irredundantClaspPureSubgroup_eq_comap hn) _).mpr (by simp [p.2])⟩
  left_inv x := Subtype.ext ((irredundantClaspBraidGroupEquiv hn).symm_apply_apply x.1)
  right_inv p := Subtype.ext ((irredundantClaspBraidGroupEquiv hn).apply_symm_apply p.1)
  map_mul' x y := Subtype.ext (map_mul (irredundantClaspBraidGroupEquiv hn) x.1 y.1)

/-- Coercing `irredundantClaspPureSubgroupEquiv hn x` to `BraidGroup n` applies
`irredundantClaspBraidGroupEquiv hn`. -/
@[simp, grind =] theorem coe_irredundantClaspPureSubgroupEquiv {n : ℕ} (hn : 2 ≤ n)
    (x : irredundantClaspPureSubgroup n) :
    (irredundantClaspPureSubgroupEquiv hn x : BraidGroup n) =
      irredundantClaspBraidGroupEquiv hn x.1 := (rfl)

/-- `(irredundantClaspPureSubgroupEquiv hn).symm` maps `claspGen k` to `irredundantClaspAt k`. -/
@[simp, grind =] theorem irredundantClaspPureSubgroupEquiv_symm_claspGen {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    (irredundantClaspPureSubgroupEquiv hn).symm ⟨claspGen k, claspGen_mem_pureSubgroup k⟩ =
      ⟨irredundantClaspAt k, irredundantClaspAt_mem_irredundantClaspPureSubgroup k⟩ :=
  Subtype.ext (irredundantClaspBraidGroupEquiv_symm_claspGen hn k)

end IrredundantClaspPresentation

end Papers.arxiv_2609_35340
