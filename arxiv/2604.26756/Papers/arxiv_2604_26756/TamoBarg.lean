module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, "Locality for codes over integers",
arXiv:2604.26756 (v1), https://arxiv.org/abs/2604.26756. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_26756.LocalityDefs
public import Papers.arxiv_2604_26756.TamoBargGeneral

import Mathlib.Tactic.FinCases

/-!
# Locality and Cardinality Bounds for 6-Modulus Integer Tamo--Barg Codes

Formalizes Theorem 5.1 (`\label{thm:TB_param}`, `main.tex` §5, lines 862–869) of Cavicchioni,
Guerrini, and Lavauzelle (*Locality for codes over integers*, `arXiv:2604.26756v1`) in
`namespace Papers.arxiv_2604_26756` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): helper sets and locality (`tamoBargHelperSet`, `isHelperSet_tamoBargHelperSet`,
`hasCoordLocality_tamoBargCode6_block1`, `hasCoordLocality_tamoBargCode6_block2`,
`hasLocality_tamoBargCode6`), unconditional cardinality bounds (`le_card_tamoBargCode6_of_range`,
`min_div_le_card_tamoBargCode6`, `card_tamoBargCode6_ge_min_scaled`,
`card_tamoBargCode6_ge_scaled_of_le`, `card_tamoBargCode6_ge_scaled_of_le_nonvacuous`), and
counterexamples on `tbCounterexampleModuli = ![5, 11, 13, 6, 7, 17]` refuting lines 864 and 867
(`tbCounterexample_not_hasLocality_literal_bound`, `tbCounterexample_card_lt_literal_bound`).
-/

public section

open Function

namespace Papers.arxiv_2604_26756

/-! ### Theorem 5.1: Helper sets and locality of 6-modulus integer Tamo--Barg codes -/

/-- Block helper set `{0, 1, 2} \ {i}` for `i ∈ block1Indices` and `{3, 4, 5} \ {i}` otherwise. -/
def tamoBargHelperSet (i : Fin 6) : Finset (Fin 6) :=
  if i ∈ block1Indices then block1Indices.erase i else block2Indices.erase i

theorem tamoBargHelperSet_def (i : Fin 6) :
    tamoBargHelperSet i =
      if i ∈ block1Indices then block1Indices.erase i else block2Indices.erase i := by rfl

theorem notMem_tamoBargHelperSet (i : Fin 6) : i ∉ tamoBargHelperSet i := by
  rw [tamoBargHelperSet_def]; split_ifs <;> exact Finset.notMem_erase i _

theorem mem_block2Indices_iff_notMem_block1Indices (i : Fin 6) :
    i ∈ block2Indices ↔ i ∉ block1Indices := by
  rw [block1Indices_def, block2Indices_def]; fin_cases i <;> decide

theorem coordWeight_tamoBargHelperSet_mul_of_mem_block1 (q : Fin 6 → ℕ) {i : Fin 6}
    (hi : i ∈ block1Indices) : coordWeight q (tamoBargHelperSet i) * q i = blockModulus1 q := by
  simp only [tamoBargHelperSet_def, hi, ↓reduceIte]
  rw [mul_comm, ← coordWeight_insert q (Finset.notMem_erase i _), Finset.insert_erase hi,
    blockModulus1_eq_coordWeight]

theorem coordWeight_tamoBargHelperSet_mul_of_notMem_block1 (q : Fin 6 → ℕ) {i : Fin 6}
    (hi : i ∉ block1Indices) : coordWeight q (tamoBargHelperSet i) * q i = blockModulus2 q := by
  have hi2 : i ∈ block2Indices := (mem_block2Indices_iff_notMem_block1Indices i).mpr hi
  simp only [tamoBargHelperSet_def, hi, ↓reduceIte]
  rw [mul_comm, ← coordWeight_insert q (Finset.notMem_erase i _), Finset.insert_erase hi2,
    blockModulus2_eq_coordWeight]

theorem four_le_coordWeight_tamoBargHelperSet {q : Fin 6 → ℕ} (hq : ∀ j, 2 ≤ q j) (i : Fin 6) :
    4 ≤ coordWeight q (tamoBargHelperSet i) := by
  have h (j k : Fin 6) (hS : tamoBargHelperSet i = {j, k}) (hjk : j ∉ ({k} : Finset (Fin 6))) :
      4 ≤ coordWeight q (tamoBargHelperSet i) := by
    rw [hS, coordWeight_insert q hjk, coordWeight_singleton]; exact Nat.mul_le_mul (hq j) (hq k)
  fin_cases i
  · exact h 1 2 (by rw [tamoBargHelperSet_def, block1Indices_def]; decide) (by decide)
  · exact h 0 2 (by rw [tamoBargHelperSet_def, block1Indices_def]; decide) (by decide)
  · exact h 0 1 (by rw [tamoBargHelperSet_def, block1Indices_def]; decide) (by decide)
  · exact h 4 5 (by rw [tamoBargHelperSet_def, block1Indices_def, block2Indices_def]; decide)
      (by decide)
  · exact h 3 5 (by rw [tamoBargHelperSet_def, block1Indices_def, block2Indices_def]; decide)
      (by decide)
  · exact h 3 4 (by rw [tamoBargHelperSet_def, block1Indices_def, block2Indices_def]; decide)
      (by decide)

private theorem residueMap_apply_eq_iff_mod_eq {ι : Type*} {q : ι → ℕ} (i : ι) (x y : ℕ) :
    residueMap q x i = residueMap q y i ↔ x % q i = y % q i := by
  simpa using residueMap_eq_on_iff_mod_eq
    (by rw [Finset.coe_singleton]; exact Set.pairwise_singleton i _ :
      Set.Pairwise (({i} : Finset ι) : Set ι) (Nat.Coprime on q))

private theorem add_mul_G_mod_eq_of_dvd {B₁ B₂ lam₂ G m : ℕ} {u₁ u₂ : ℤ} (lam₁ : ℕ)
    (hbez : u₁ * (B₁ : ℤ) + u₂ * (B₂ : ℤ) = 1)
    (hG : (G : ℤ) = u₁ * (lam₁ : ℤ) * (B₁ : ℤ) + u₂ * (lam₂ : ℤ) * (B₂ : ℤ))
    (hm : m ∣ B₁) (a b : ℕ) : (a + b * G) % m = (a + b * lam₂) % m := by
  apply Nat.modEq_iff_dvd.mpr
  have hdiff : ((a + b * lam₂ : ℕ) : ℤ) - ((a + b * G : ℕ) : ℤ) =
      (B₁ : ℤ) * (-(b : ℤ) * u₁ * ((lam₁ : ℤ) - (lam₂ : ℤ))) := by
    push_cast; rw [hG]; linear_combination -(b : ℤ) * (lam₂ : ℤ) * hbez
  rw [hdiff]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm) _

/-- `tamoBargHelperSet i` is a helper set for every coordinate `i : Fin 6` in
`tamoBargCode6 q G lam D`. -/
theorem isHelperSet_tamoBargHelperSet {q : Fin 6 → ℕ} {u₁ u₂ : ℤ} {lam₁ lam₂ G lam D : ℕ}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q))
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1)
    (hG_nonneg : 0 ≤ tamoBargG q u₁ u₂ lam₁ lam₂)
    (hG : G = (tamoBargG q u₁ u₂ lam₁ lam₂).toNat)
    (hlam : max lam₁ lam₂ ≤ lam) (i : Fin 6) :
    IsHelperSet (tamoBargCode6 q G lam D) i (tamoBargHelperSet i) := by
  rw [isHelperSet_iff_unique_recovery]
  refine ⟨notMem_tamoBargHelperSet i, fun c₁ hc₁ c₂ hc₂ hagree ↦ ?_⟩
  rcases mem_tamoBargCode6_iff.mp hc₁ with ⟨x₁, hx₁, rfl⟩
  rcases mem_tamoBargCode6_iff.mp hc₂ with ⟨x₂, hx₂, rfl⟩
  rcases mem_tamoBargMessages6_iff.mp hx₁ with ⟨a₁, b₁, rfl, _, hloc₁⟩
  rcases mem_tamoBargMessages6_iff.mp hx₂ with ⟨a₂, b₂, rfl, _, hloc₂⟩
  have hmod_S : (a₁ + b₁ * G) % coordWeight q (tamoBargHelperSet i) =
      (a₂ + b₂ * G) % coordWeight q (tamoBargHelperSet i) :=
    (residueMap_eq_on_iff_mod_eq (hcop.set_pairwise _)).mp hagree
  have hQq_pos : (0 : ℝ) < (maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) (eight_le_maxBlockModulus hq)))
      (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_maxCoordModulus hq)))
  have hG_int : (G : ℤ) = u₁ * (lam₁ : ℤ) * (blockModulus1 q : ℤ) +
      u₂ * (lam₂ : ℤ) * (blockModulus2 q : ℤ) := by
    rw [hG, Int.toNat_of_nonneg hG_nonneg, tamoBargG_def]
  have hrec {B lam_k : ℕ} (hmul : coordWeight q (tamoBargHelperSet i) * q i = B)
      (hamp_B : amplitude q ≤ B * maxBlockModulus q) (hlam_k : lam_k ≤ lam)
      (hmod_B : ∀ {m}, m ∣ B → ∀ a b, (a + b * G) % m = (a + b * lam_k) % m) :
      (a₁ + b₁ * G) % q i = (a₂ + b₂ * G) % q i := by
    have hamp_le : (amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) ≤
        (coordWeight q (tamoBargHelperSet i) : ℝ) := by
      rw [div_le_iff₀ hQq_pos]
      exact_mod_cast (calc amplitude q ≤ B * maxBlockModulus q := hamp_B
        _ = coordWeight q (tamoBargHelperSet i) * (maxBlockModulus q * q i) := by rw [← hmul]; ring
        _ ≤ coordWeight q (tamoBargHelperSet i) * (maxBlockModulus q * maxCoordModulus q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_maxCoordModulus q i)))
    have hlt_k : ∀ a b, ((a + b * lam : ℕ) : ℝ) <
        (amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) →
        a + b * lam_k < coordWeight q (tamoBargHelperSet i) := fun a b hloc ↦ Nat.cast_lt.mp
      (lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left b hlam_k) a)
        (lt_of_lt_of_le hloc hamp_le))
    rw [hmod_B ⟨q i, hmul.symm⟩, hmod_B ⟨q i, hmul.symm⟩,
      Nat.mod_eq_of_lt (hlt_k a₁ b₁ hloc₁), Nat.mod_eq_of_lt (hlt_k a₂ b₂ hloc₂)] at hmod_S
    rw [hmod_B ⟨coordWeight q (tamoBargHelperSet i), by linarith⟩,
      hmod_B ⟨coordWeight q (tamoBargHelperSet i), by linarith⟩, hmod_S]
  rw [residueMap_apply_eq_iff_mod_eq]
  by_cases hi : i ∈ block1Indices
  · exact hrec (coordWeight_tamoBargHelperSet_mul_of_mem_block1 q hi)
      (by rw [amplitude_fin6_eq]; exact Nat.mul_le_mul_left _ (blockModulus2_le_maxBlockModulus q))
      ((le_max_right lam₁ lam₂).trans hlam)
      (fun hm ↦ add_mul_G_mod_eq_of_dvd lam₁ hbez hG_int hm)
  · exact hrec (coordWeight_tamoBargHelperSet_mul_of_notMem_block1 q hi)
      (by rw [amplitude_fin6_eq, mul_comm]
          exact Nat.mul_le_mul_left _ (blockModulus1_le_maxBlockModulus q))
      ((le_max_left lam₁ lam₂).trans hlam)
      (fun hm ↦ add_mul_G_mod_eq_of_dvd (B₁ := blockModulus2 q) (B₂ := blockModulus1 q)
        (u₁ := u₂) (u₂ := u₁) lam₂ (by linarith) (by linarith) hm)

private theorem rpow_log_div_log_sub_one {w m B : ℕ} (hm : 2 ≤ m) (hw : 4 ≤ w) (hB : w * m = B) :
    0 < Real.log (B : ℝ) / Real.log (m : ℝ) - 1 ∧
      (w : ℝ) ≤ (m : ℝ) ^ (Real.log (B : ℝ) / Real.log (m : ℝ) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_m_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm_lt_B : (m : ℝ) < (B : ℝ) := by exact_mod_cast (by nlinarith : m < B)
  refine ⟨sub_pos.mpr ((one_lt_div hlog_m_pos).mpr (Real.log_lt_log hm_pos hm_lt_B)), ?_⟩
  rw [Real.rpow_sub hm_pos, Real.rpow_one, Real.rpow_def_of_pos hm_pos,
    mul_div_cancel₀ _ hlog_m_pos.ne', Real.exp_log (lt_trans hm_pos hm_lt_B), ← hB, Nat.cast_mul,
    mul_div_cancel_right₀ _ hm_pos.ne']

private theorem hasCoordLocality_tamoBargCode6_aux {q : Fin 6 → ℕ}
    {u₁ u₂ : ℤ} {lam₁ lam₂ G lam D B : ℕ} (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q))
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1)
    (hG_nonneg : 0 ≤ tamoBargG q u₁ u₂ lam₁ lam₂) (hG : G = (tamoBargG q u₁ u₂ lam₁ lam₂).toNat)
    (hlam : max lam₁ lam₂ ≤ lam) (i : Fin 6) (hB : coordWeight q (tamoBargHelperSet i) * q i = B) :
    HasCoordLocality q (tamoBargCode6 q G lam D) i
      (Real.log (B : ℝ) / Real.log (q i : ℝ) - 1) := by
  rw [hasCoordLocality_def]
  obtain ⟨hr, hwt⟩ :=
    rpow_log_div_log_sub_one (hq i) (four_le_coordWeight_tamoBargHelperSet hq i) hB
  exact ⟨hr, tamoBargHelperSet i, isHelperSet_tamoBargHelperSet hq hcop hbez hG_nonneg hG hlam i,
    hwt⟩

/-- Coordinate locality $\log Q_1 / \log q_i - 1$ for `i ∈ block1Indices`. -/
theorem hasCoordLocality_tamoBargCode6_block1 {q : Fin 6 → ℕ}
    {u₁ u₂ : ℤ} {lam₁ lam₂ G lam D : ℕ} (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q))
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1)
    (hG_nonneg : 0 ≤ tamoBargG q u₁ u₂ lam₁ lam₂) (hG : G = (tamoBargG q u₁ u₂ lam₁ lam₂).toNat)
    (hlam : max lam₁ lam₂ ≤ lam) {i : Fin 6} (hi : i ∈ block1Indices) :
    HasCoordLocality q (tamoBargCode6 q G lam D) i
      (Real.log (blockModulus1 q : ℝ) / Real.log (q i : ℝ) - 1) :=
  hasCoordLocality_tamoBargCode6_aux hq hcop hbez hG_nonneg hG hlam i
    (coordWeight_tamoBargHelperSet_mul_of_mem_block1 q hi)

/-- Coordinate locality $\log Q_2 / \log q_i - 1$ for `i ∉ block1Indices`. -/
theorem hasCoordLocality_tamoBargCode6_block2 {q : Fin 6 → ℕ}
    {u₁ u₂ : ℤ} {lam₁ lam₂ G lam D : ℕ} (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q))
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1)
    (hG_nonneg : 0 ≤ tamoBargG q u₁ u₂ lam₁ lam₂) (hG : G = (tamoBargG q u₁ u₂ lam₁ lam₂).toNat)
    (hlam : max lam₁ lam₂ ≤ lam) {i : Fin 6} (hi : i ∉ block1Indices) :
    HasCoordLocality q (tamoBargCode6 q G lam D) i
      (Real.log (blockModulus2 q : ℝ) / Real.log (q i : ℝ) - 1) :=
  hasCoordLocality_tamoBargCode6_aux hq hcop hbez hG_nonneg hG hlam i
    (coordWeight_tamoBargHelperSet_mul_of_notMem_block1 q hi)

/-- Global locality $\log Q / \log q_{\min} - 1$ for `tamoBargCode6 q G lam D`. -/
theorem hasLocality_tamoBargCode6 {q : Fin 6 → ℕ}
    {u₁ u₂ : ℤ} {lam₁ lam₂ G lam D : ℕ} (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q))
    (hbez : u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1)
    (hG_nonneg : 0 ≤ tamoBargG q u₁ u₂ lam₁ lam₂)
    (hG : G = (tamoBargG q u₁ u₂ lam₁ lam₂).toNat) (hlam : max lam₁ lam₂ ≤ lam) :
    HasLocality q (tamoBargCode6 q G lam D)
      (Real.log (maxBlockModulus q : ℝ) / Real.log (minCoordModulus q : ℝ) - 1) := by
  have hq1 : ∀ j, 1 ≤ q j := fun j ↦ (by decide : 1 ≤ 2).trans (hq j)
  have hmin_pos : (0 : ℝ) < (minCoordModulus q : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_minCoordModulus hq))
  have hlog_min_pos : 0 < Real.log (minCoordModulus q : ℝ) :=
    Real.log_pos (by exact_mod_cast (by decide : 1 < 2).trans_le (two_le_minCoordModulus hq))
  have hlog_Q_nonneg : 0 ≤ Real.log (maxBlockModulus q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by decide : 1 ≤ 8).trans (eight_le_maxBlockModulus hq))
  have hcoord : ∀ i : Fin 6, HasCoordLocality q (tamoBargCode6 q G lam D) i
      (Real.log (maxBlockModulus q : ℝ) / Real.log (minCoordModulus q : ℝ) - 1) := by
    intro i
    have hlog_min_le := Real.log_le_log hmin_pos (Nat.cast_le.mpr (minCoordModulus_le q i))
    by_cases hi : i ∈ block1Indices
    · exact (hasCoordLocality_tamoBargCode6_block1 hq hcop hbez hG_nonneg hG hlam hi).mono hq1
        (sub_le_sub_right (div_le_div₀ hlog_Q_nonneg (Real.log_le_log
          (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) (eight_le_blockModulus1 hq)))
          (Nat.cast_le.mpr (blockModulus1_le_maxBlockModulus q))) hlog_min_pos hlog_min_le) 1)
    · exact (hasCoordLocality_tamoBargCode6_block2 hq hcop hbez hG_nonneg hG hlam hi).mono hq1
        (sub_le_sub_right (div_le_div₀ hlog_Q_nonneg (Real.log_le_log
          (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) (eight_le_blockModulus2 hq)))
          (Nat.cast_le.mpr (blockModulus2_le_maxBlockModulus q))) hlog_min_pos hlog_min_le) 1)
  rw [hasLocality_def]; exact ⟨((hasCoordLocality_def q _ 0 _).mp (hcoord 0)).1, hcoord⟩

/-! ### Unconditional cardinality lower bounds and non-vacuity witness -/

/-- Unconditional $b = 0$ cardinality lower bound for `tamoBargCode6 q G lam D`. -/
theorem le_card_tamoBargCode6_of_range {q : Fin 6 → ℕ}
    {G lam D M : ℕ} (hcop : Pairwise (Nat.Coprime on q))
    (hMD : ∀ a < M, (a : ℝ) < (amplitude q : ℝ) / (D : ℝ))
    (hMlam : ∀ a < M,
      (a : ℝ) < (amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ))) :
    M ≤ (tamoBargCode6 q G lam D).card := by
  rw [card_tamoBargCode6_eq_card_messages G lam D hcop, ← Finset.card_range M]
  refine Finset.card_le_card (fun a ha ↦ ?_)
  rw [Finset.mem_range] at ha; rw [mem_tamoBargMessages6_iff]
  exact ⟨a, 0, by simp, by simpa using hMD a ha, by simpa using hMlam a ha⟩

/-- Unconditional real cardinality lower bound
$\min(N / D,\; N / (Q q_{\max})) \le |\mathcal{C}|$. -/
theorem min_div_le_card_tamoBargCode6 {q : Fin 6 → ℕ}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q)) {G lam D : ℕ} (hD : 0 < D) :
    min ((amplitude q : ℝ) / (D : ℝ))
        ((amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ))) ≤
      ((tamoBargCode6 q G lam D).card : ℝ) := by
  have hN_pos : (0 : ℝ) < (amplitude q : ℝ) :=
    Nat.cast_pos.mpr (amplitude_pos (fun j ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq j)))
  have hmin_pos : 0 < min ((amplitude q : ℝ) / (D : ℝ))
      ((amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ))) :=
    lt_min (div_pos hN_pos (Nat.cast_pos.mpr hD)) (div_pos hN_pos (mul_pos
      (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) (eight_le_maxBlockModulus hq)))
      (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_maxCoordModulus hq)))))
  by_contra! hlt
  have hpt : ∀ {X : ℝ}, 0 < X → ((tamoBargCode6 q G lam D).card : ℝ) < X →
      ∀ a < (tamoBargCode6 q G lam D).card + 1, (a : ℝ) < X := fun hX0 hXK a ha ↦ by
    rcases eq_or_ne a 0 with rfl | _
    · simpa using hX0
    · exact lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp ha) hXK
  exact Nat.not_succ_le_self _ (le_card_tamoBargCode6_of_range hcop
    (hpt (lt_of_lt_of_le hmin_pos (min_le_left _ _)) (lt_of_lt_of_le hlt (min_le_left _ _)))
    (hpt (lt_of_lt_of_le hmin_pos (min_le_right _ _)) (lt_of_lt_of_le hlt (min_le_right _ _))))

/-- Unconditional $G$-step real cardinality lower bound
$\min\left(\frac{N}{u \lambda Q D},\; \frac{N}{\lambda Q q_{\max}}\right) \le |\mathcal{C}|$. -/
theorem card_tamoBargCode6_ge_min_scaled {q : Fin 6 → ℕ}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q))
    {G lam D u : ℕ} (hD : 0 < D) (hG_pos : 1 ≤ G) (hlam_pos : 1 ≤ lam)
    (hG_le : G ≤ u * lam * maxBlockModulus q) :
    min ((amplitude q : ℝ) / ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ) * (D : ℝ)))
        ((amplitude q : ℝ) / ((lam : ℝ) * (maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ))) ≤
      ((tamoBargCode6 q G lam D).card : ℝ) := by
  rw [card_tamoBargCode6_eq_card_messages G lam D hcop]
  set K := (tamoBargMessages6 q G lam D).card
  have hnot_all : ¬ ∀ b ∈ Finset.range (K + 1),
      ((b * G : ℕ) : ℝ) < (amplitude q : ℝ) / (D : ℝ) ∧
      ((b * lam : ℕ) : ℝ) <
        (amplitude q : ℝ) / ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) := by
    intro hall
    have hsub : (Finset.range (K + 1)).image (fun b ↦ b * G) ⊆ tamoBargMessages6 q G lam D := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩; rw [mem_tamoBargMessages6_iff]
      exact ⟨0, b, by simp, by simpa using (hall b hb).1, by simpa using (hall b hb).2⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h),
      Finset.card_range] at hcard_le; omega
  push Not at hnot_all; rcases hnot_all with ⟨b, hb, hfail⟩
  have hbK : (b : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hQqm_pos : (0 : ℝ) < (maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) (eight_le_maxBlockModulus hq)))
      (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_maxCoordModulus hq)))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hlam_pos' : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega : 0 < lam)
  have hulQ_pos : (0 : ℝ) < (u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < G) hG_le
  by_cases h1 : (amplitude q : ℝ) / (D : ℝ) ≤ ((b * G : ℕ) : ℝ)
  · refine (min_le_left _ _).trans ?_; rw [div_le_iff₀ (mul_pos hulQ_pos hD_pos)]
    calc (amplitude q : ℝ) ≤ ((b * G : ℕ) : ℝ) * (D : ℝ) := (div_le_iff₀ hD_pos).mp h1
      _ ≤ (K : ℝ) * ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ)) * (D : ℝ) := by
          rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul hbK (by exact_mod_cast hG_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            hD_pos.le
      _ = (K : ℝ) * ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ) * (D : ℝ)) := by ring
  · push Not at h1; refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by rw [mul_assoc]; exact mul_pos hlam_pos' hQqm_pos)]
    calc (amplitude q : ℝ)
        ≤ ((b * lam : ℕ) : ℝ) * ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) :=
          (div_le_iff₀ hQqm_pos).mp (hfail h1)
      _ ≤ (K : ℝ) * (lam : ℝ) * ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) := by
          rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbK hlam_pos'.le) hQqm_pos.le
      _ = (K : ℝ) * ((lam : ℝ) * (maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) := by ring

/-- Specialization of `card_tamoBargCode6_ge_min_scaled` when $Q q_{\max} \lambda \le D G$. -/
theorem card_tamoBargCode6_ge_scaled_of_le {q : Fin 6 → ℕ}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q))
    {G lam D u : ℕ} (hD : 0 < D) (hG_pos : 1 ≤ G) (hlam_pos : 1 ≤ lam)
    (hG_le : G ≤ u * lam * maxBlockModulus q)
    (hparam : ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) * (lam : ℝ) ≤
      (D : ℝ) * (G : ℝ)) :
    ((amplitude q : ℝ) / (D : ℝ)) / ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ)) ≤
      ((tamoBargCode6 q G lam D).card : ℝ) := by
  have hQqm_pos : (0 : ℝ) < (maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 8) (eight_le_maxBlockModulus hq)))
      (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_maxCoordModulus hq)))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hlam_pos' : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega : 0 < lam)
  have hdenom_le : (lam : ℝ) * (maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ) ≤
      (u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ) * (D : ℝ) := by
    calc (lam : ℝ) * (maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)
        = ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) * (lam : ℝ) := by ring
      _ ≤ (D : ℝ) * (G : ℝ) := hparam
      _ ≤ (D : ℝ) * ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hG_le) hD_pos.le
      _ = (u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ) * (D : ℝ) := by ring
  rw [show ((amplitude q : ℝ) / (D : ℝ)) / ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ)) =
      (amplitude q : ℝ) / ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ) * (D : ℝ)) from by
    rw [div_div, mul_comm (D : ℝ)]]
  exact (le_min le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg (amplitude q))
    (by rw [mul_assoc]; exact mul_pos hlam_pos' hQqm_pos) hdenom_le)).trans
    (card_tamoBargCode6_ge_min_scaled hq hcop hD hG_pos hlam_pos hG_le)

private theorem tbCounterexampleModuli_ge_two : ∀ i : Fin 6, 2 ≤ tbCounterexampleModuli i :=
  fun i ↦ by rw [tbCounterexampleModuli_def]; fin_cases i <;> decide

private theorem tbCounterexampleModuli_coprime : Pairwise (Nat.Coprime on tbCounterexampleModuli) :=
  fun i j hij ↦ by
    rw [tbCounterexampleModuli_def]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

private theorem tbCounterexampleModuli_params :
    blockModulus1 tbCounterexampleModuli = 715 ∧ blockModulus2 tbCounterexampleModuli = 714 ∧
      maxBlockModulus tbCounterexampleModuli = 715 ∧
      amplitude tbCounterexampleModuli = 510510 ∧ maxCoordModulus tbCounterexampleModuli = 17 ∧
      (1 : ℤ) * (blockModulus1 tbCounterexampleModuli : ℤ) +
        (-1 : ℤ) * (blockModulus2 tbCounterexampleModuli : ℤ) = 1 ∧
      tamoBargG tbCounterexampleModuli 1 (-1) 1 1 = ((1 : ℕ) : ℤ) := by
  have hQ1 : blockModulus1 tbCounterexampleModuli = 715 := by
    rw [blockModulus1_def, tbCounterexampleModuli_def]; decide
  have hQ2 : blockModulus2 tbCounterexampleModuli = 714 := by
    rw [blockModulus2_def, tbCounterexampleModuli_def]; decide
  exact ⟨hQ1, hQ2, by rw [maxBlockModulus_def, hQ1, hQ2]; decide,
    by rw [amplitude_fin6_eq, hQ1, hQ2],
    by rw [maxCoordModulus_def, tbCounterexampleModuli_def]; decide,
    by rw [hQ1, hQ2]; norm_num, by rw [tamoBargG_def, hQ1, hQ2]; norm_num⟩

/-- Joint non-vacuity witness showing that `hasLocality_tamoBargCode6` and
`card_tamoBargCode6_ge_scaled_of_le` hold simultaneously on a non-degenerate code. -/
theorem card_tamoBargCode6_ge_scaled_of_le_nonvacuous :
    let q := tbCounterexampleModuli
    let u₁ : ℤ := 1; let u₂ : ℤ := -1; let u : ℕ := 1
    let lam₁ : ℕ := 2; let lam₂ : ℕ := 1; let lam : ℕ := 2
    let G : ℕ := 716; let D : ℕ := 100
    (∀ j, 2 ≤ q j) ∧ Pairwise (Nat.Coprime on q) ∧
      u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1 ∧
      0 ≤ tamoBargG q u₁ u₂ lam₁ lam₂ ∧ G = (tamoBargG q u₁ u₂ lam₁ lam₂).toNat ∧
      max lam₁ lam₂ ≤ lam ∧ 0 < D ∧ 1 ≤ G ∧ 1 ≤ lam ∧ G ≤ u * lam * maxBlockModulus q ∧
      ((maxBlockModulus q : ℝ) * (maxCoordModulus q : ℝ)) * (lam : ℝ) ≤ (D : ℝ) * (G : ℝ) ∧
      2 ≤ (tamoBargCode6 q G lam D).card ∧ IsNondegenerate (tamoBargCode6 q G lam D) ∧
      HasLocality q (tamoBargCode6 q G lam D)
        (Real.log (maxBlockModulus q : ℝ) / Real.log (minCoordModulus q : ℝ) - 1) ∧
      ((amplitude q : ℝ) / (D : ℝ)) / ((u : ℝ) * (lam : ℝ) * (maxBlockModulus q : ℝ)) ≤
        ((tamoBargCode6 q G lam D).card : ℝ) := by
  dsimp only
  obtain ⟨hQ1, hQ2, hQ, hN, hqm, hbez, _⟩ := tbCounterexampleModuli_params
  have hG_val : tamoBargG tbCounterexampleModuli 1 (-1) 2 1 = 716 := by
    rw [tamoBargG_def, hQ1, hQ2]; norm_num
  have hG_nonneg : 0 ≤ tamoBargG tbCounterexampleModuli 1 (-1) 2 1 := by omega
  have hG_eq : 716 = (tamoBargG tbCounterexampleModuli 1 (-1) 2 1).toNat := by rw [hG_val]; rfl
  have hG_le : 716 ≤ 1 * 2 * maxBlockModulus tbCounterexampleModuli := by rw [hQ]; decide
  have hparam : ((maxBlockModulus tbCounterexampleModuli : ℝ) *
      (maxCoordModulus tbCounterexampleModuli : ℝ)) * ((2 : ℕ) : ℝ) ≤
      ((100 : ℕ) : ℝ) * ((716 : ℕ) : ℝ) := by rw [hQ, hqm]; norm_num
  have h0 : 0 ∈ tamoBargMessages6 tbCounterexampleModuli 716 2 100 := by
    rw [mem_tamoBargMessages6_iff, hN, hQ, hqm]; exact ⟨0, 0, by decide, by norm_num, by norm_num⟩
  have h1 : 1 ∈ tamoBargMessages6 tbCounterexampleModuli 716 2 100 := by
    rw [mem_tamoBargMessages6_iff, hN, hQ, hqm]; exact ⟨1, 0, by decide, by norm_num, by norm_num⟩
  have hcard : 2 ≤ (tamoBargCode6 tbCounterexampleModuli 716 2 100).card := by
    rw [card_tamoBargCode6_eq_card_messages 716 2 100 tbCounterexampleModuli_coprime]
    exact Finset.one_lt_card.mpr ⟨0, h0, 1, h1, by decide⟩
  have hloc := hasLocality_tamoBargCode6 (lam := 2) (D := 100)
    tbCounterexampleModuli_ge_two tbCounterexampleModuli_coprime hbez hG_nonneg hG_eq (by decide)
  exact ⟨tbCounterexampleModuli_ge_two, tbCounterexampleModuli_coprime, hbez, hG_nonneg, hG_eq,
    by decide, by decide, by decide, by decide, hG_le, hparam, hcard, hloc.isNondegenerate, hloc,
    card_tamoBargCode6_ge_scaled_of_le tbCounterexampleModuli_ge_two
      tbCounterexampleModuli_coprime (by decide) (by decide) (by decide) hG_le hparam⟩

/-! ### Concrete counterexamples to Theorem 5.1 (lines 864 and 867) -/

/-- For `tbCounterexampleModuli` with $G = 1$, $\lambda = 1$, and $D = 714$, the message set is
`Finset.range 42`. -/
theorem tamoBargMessages6_tbCounterexampleModuli :
    tamoBargMessages6 tbCounterexampleModuli 1 1 714 = Finset.range 42 := by
  obtain ⟨_, _, hQ, hN, hqm, _, _⟩ := tbCounterexampleModuli_params
  ext c; rw [mem_tamoBargMessages6_iff, Finset.mem_range, hN, hQ, hqm]
  refine ⟨fun ⟨a, b, hc, _, hloc⟩ ↦ by
      subst hc; exact_mod_cast (by linarith : ((a + b * 1 : ℕ) : ℝ) < 42),
    fun hc ↦ ?_⟩
  have hc_real : (c : ℝ) < (42 : ℝ) := by exact_mod_cast hc
  refine ⟨c, 0, by simp, ?_, ?_⟩ <;> · simp only [mul_one, add_zero]; linarith

/-- For `tbCounterexampleModuli` with $G = 1$, $\lambda = 1$, and $D = 714$, `tamoBargCode6`
coincides with `chineseRemainderCode tbCounterexampleModuli 42`. -/
theorem tamoBargCode6_tbCounterexampleModuli_eq_cr :
    tamoBargCode6 tbCounterexampleModuli 1 1 714 =
      chineseRemainderCode tbCounterexampleModuli 42 := by
  rw [tamoBargCode6_def, chineseRemainderCode_def, tamoBargMessages6_tbCounterexampleModuli]

/-- The 6-modulus Tamo--Barg code for `tbCounterexampleModuli` with $G = 1$, $\lambda = 1$, and
$D = 714$ has cardinality $42$. -/
theorem card_tamoBargCode6_tbCounterexampleModuli :
    (tamoBargCode6 tbCounterexampleModuli 1 1 714).card = 42 := by
  rw [card_tamoBargCode6_eq_card_messages 1 1 714 tbCounterexampleModuli_coprime,
    tamoBargMessages6_tbCounterexampleModuli, Finset.card_range]

/-- The 6-modulus Tamo--Barg code for `tbCounterexampleModuli` with $G = 1$, $\lambda = 1$, and
$D = 714$ is non-degenerate. -/
theorem isNondegenerate_tamoBargCode6_tbCounterexampleModuli :
    IsNondegenerate (tamoBargCode6 tbCounterexampleModuli 1 1 714) := by
  have hcard : 2 ≤ (tamoBargCode6 tbCounterexampleModuli 1 1 714).card := by
    rw [card_tamoBargCode6_tbCounterexampleModuli]; decide
  have hmin := lt_minDist_tamoBargCode6
    tbCounterexampleModuli_ge_two tbCounterexampleModuli_coprime hcard
  exact isNondegenerate_of_lt_minDist
    (fun i ↦ (by decide : 1 ≤ 2).trans (tbCounterexampleModuli_ge_two i)) hcard
    (fun i ↦ (by rw [tbCounterexampleModuli_def]; fin_cases i <;> decide :
      tbCounterexampleModuli i < 714).trans hmin)

private theorem tbCounterexample_base :
    (∀ i, 2 ≤ tbCounterexampleModuli i) ∧ Pairwise (Nat.Coprime on tbCounterexampleModuli) ∧
      blockModulus1 tbCounterexampleModuli = 715 ∧
      blockModulus2 tbCounterexampleModuli = 714 ∧
      maxBlockModulus tbCounterexampleModuli = 715 ∧
      amplitude tbCounterexampleModuli = 510510 ∧
      maxCoordModulus tbCounterexampleModuli = 17 ∧
      (1 : ℤ) * (blockModulus1 tbCounterexampleModuli : ℤ) +
        (-1 : ℤ) * (blockModulus2 tbCounterexampleModuli : ℤ) = 1 ∧
      tamoBargG tbCounterexampleModuli 1 (-1) 1 1 = ((1 : ℕ) : ℤ) ∧
      (tamoBargCode6 tbCounterexampleModuli 1 1 714).card = 42 ∧
      IsNondegenerate (tamoBargCode6 tbCounterexampleModuli 1 1 714) ∧
      HasLocality tbCounterexampleModuli (tamoBargCode6 tbCounterexampleModuli 1 1 714)
        (Real.log (maxBlockModulus tbCounterexampleModuli : ℝ) /
          Real.log (minCoordModulus tbCounterexampleModuli : ℝ) - 1) := by
  obtain ⟨hQ1, hQ2, hQ, hN, hqm, hbez, hG⟩ := tbCounterexampleModuli_params
  have hloc := hasLocality_tamoBargCode6 (lam := 1) (D := 714) tbCounterexampleModuli_ge_two
    tbCounterexampleModuli_coprime hbez (by rw [hG]; decide) (by rw [hG]) (by decide)
  exact ⟨tbCounterexampleModuli_ge_two, tbCounterexampleModuli_coprime, hQ1, hQ2, hQ, hN, hqm, hbez,
    hG, card_tamoBargCode6_tbCounterexampleModuli,
    isNondegenerate_tamoBargCode6_tbCounterexampleModuli, hloc⟩

private theorem tbCounterexample_literal_r_bounds :
    (1 : ℝ) ≤ Real.log ((amplitude tbCounterexampleModuli : ℝ) /
        (maxBlockModulus tbCounterexampleModuli : ℝ)) /
        Real.log (maxCoordModulus tbCounterexampleModuli : ℝ) - 1 ∧
      Real.log ((amplitude tbCounterexampleModuli : ℝ) /
        (maxBlockModulus tbCounterexampleModuli : ℝ)) /
        Real.log (maxCoordModulus tbCounterexampleModuli : ℝ) - 1 < 2 := by
  obtain ⟨_, _, hQ, hN, hqm, _, _⟩ := tbCounterexampleModuli_params
  rw [hN, hQ, hqm]; push_cast
  have hlog17_pos : 0 < Real.log (17 : ℝ) := Real.log_pos (by norm_num)
  have h289 : Real.log ((17 : ℝ) ^ (2 : ℕ)) ≤ Real.log ((510510 : ℝ) / (715 : ℝ)) :=
    Real.log_le_log (by positivity) (by norm_num)
  have h4913 : Real.log ((510510 : ℝ) / (715 : ℝ)) < Real.log ((17 : ℝ) ^ (3 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow] at h289 h4913; push_cast at h289 h4913
  have h2 : (2 : ℝ) ≤ Real.log ((510510 : ℝ) / (715 : ℝ)) / Real.log (17 : ℝ) :=
    (le_div_iff₀ hlog17_pos).mpr (by linarith)
  have h3 : Real.log ((510510 : ℝ) / (715 : ℝ)) / Real.log (17 : ℝ) < 3 :=
    (div_lt_iff₀ hlog17_pos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Counterexample refuting the literal locality bound $r \le \log(N / Q) / \log q_{\max} - 1$ of
Theorem 5.1 (line 864) on `tbCounterexampleModuli = ![5, 11, 13, 6, 7, 17]`. -/
theorem tbCounterexample_not_hasLocality_literal_bound :
    let q := tbCounterexampleModuli
    let u₁ : ℤ := 1; let u₂ : ℤ := -1
    let lam₁ : ℕ := 1; let lam₂ : ℕ := 1; let lam : ℕ := 1
    let G : ℕ := 1; let D : ℕ := 714
    (∀ i, 2 ≤ q i) ∧ Pairwise (Nat.Coprime on q) ∧
      blockModulus1 q = 715 ∧ blockModulus2 q = 714 ∧
      maxBlockModulus q = 715 ∧ amplitude q = 510510 ∧ maxCoordModulus q = 17 ∧
      u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1 ∧
      tamoBargG q u₁ u₂ lam₁ lam₂ = (G : ℤ) ∧
      (tamoBargCode6 q G lam D).card = 42 ∧
      IsNondegenerate (tamoBargCode6 q G lam D) ∧
      HasLocality q (tamoBargCode6 q G lam D)
        (Real.log (maxBlockModulus q : ℝ) / Real.log (minCoordModulus q : ℝ) - 1) ∧
      ∀ r : ℝ,
        r ≤ Real.log ((amplitude q : ℝ) / (maxBlockModulus q : ℝ)) /
          Real.log (maxCoordModulus q : ℝ) - 1 →
        ¬ HasLocality q (tamoBargCode6 q G lam D) r := by
  dsimp only
  obtain ⟨hq, hcop, hQ1, hQ2, hQ, hN, hqm, hbez, hG, hcard, hnondeg, hloc⟩ := tbCounterexample_base
  refine ⟨hq, hcop, hQ1, hQ2, hQ, hN, hqm, hbez, hG, hcard, hnondeg, hloc, fun r hr hloc_r ↦ ?_⟩
  have hr2 : r < 2 := lt_of_le_of_lt hr tbCounterexample_literal_r_bounds.2
  have hle_r := le_coordLocality_chineseRemainderCode hq hcop (by decide : 1 ≤ 42)
    (by
      rw [← tamoBargCode6_tbCounterexampleModuli_eq_cr]
      exact ((hasLocality_def _ _ _).mp hloc_r).2 0)
  rw [show tbCounterexampleModuli 0 = 5 from by rw [tbCounterexampleModuli_def]; rfl] at hle_r
  push_cast at hle_r
  have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have h25 : Real.log ((5 : ℝ) ^ (2 : ℕ)) < Real.log (42 : ℝ) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow] at h25; push_cast at h25
  have h2_lt_div : (2 : ℝ) < Real.log (42 : ℝ) / Real.log (5 : ℝ) :=
    (lt_div_iff₀ hlog5_pos).mpr (by linarith)
  linarith

/-- Counterexample refuting the literal cardinality bound
$K \ge \frac{1}{u \lambda}(N / D - q_{\max}^{r - 1})$ of Theorem 5.1 (line 867) on
`tbCounterexampleModuli = ![5, 11, 13, 6, 7, 17]`. -/
theorem tbCounterexample_card_lt_literal_bound :
    let q := tbCounterexampleModuli
    let u₁ : ℤ := 1; let u₂ : ℤ := -1; let u : ℕ := 1
    let lam₁ : ℕ := 1; let lam₂ : ℕ := 1; let lam : ℕ := 1
    let G : ℕ := 1; let D : ℕ := 714
    (∀ i, 2 ≤ q i) ∧ Pairwise (Nat.Coprime on q) ∧
      blockModulus1 q = 715 ∧ blockModulus2 q = 714 ∧
      maxBlockModulus q = 715 ∧ amplitude q = 510510 ∧ maxCoordModulus q = 17 ∧
      u₁ * (blockModulus1 q : ℤ) + u₂ * (blockModulus2 q : ℤ) = 1 ∧
      tamoBargG q u₁ u₂ lam₁ lam₂ = (G : ℤ) ∧
      (tamoBargCode6 q G lam D).card = 42 ∧
      IsNondegenerate (tamoBargCode6 q G lam D) ∧
      (1 : ℝ) ≤ Real.log ((amplitude q : ℝ) / (maxBlockModulus q : ℝ)) /
        Real.log (maxCoordModulus q : ℝ) - 1 ∧
      ∀ r : ℝ,
        r ≤ Real.log ((amplitude q : ℝ) / (maxBlockModulus q : ℝ)) /
          Real.log (maxCoordModulus q : ℝ) - 1 →
        ((tamoBargCode6 q G lam D).card : ℝ) <
          ((amplitude q : ℝ) / (D : ℝ) - (maxCoordModulus q : ℝ) ^ (r - 1)) /
            ((u : ℝ) * (lam : ℝ)) := by
  dsimp only
  obtain ⟨hq, hcop, hQ1, hQ2, hQ, hN, hqm, hbez, hG, hcard, hnondeg, _⟩ := tbCounterexample_base
  refine ⟨hq, hcop, hQ1, hQ2, hQ, hN, hqm, hbez, hG, hcard, hnondeg,
    tbCounterexample_literal_r_bounds.1, fun r hr ↦ ?_⟩
  have hr2 : r < 2 := lt_of_le_of_lt hr tbCounterexample_literal_r_bounds.2
  rw [card_tamoBargCode6_tbCounterexampleModuli, hN, hqm]; push_cast
  have hrpow_le17 : (17 : ℝ) ^ (r - 1) ≤ (17 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at hrpow_le17; linarith

end Papers.arxiv_2604_26756
