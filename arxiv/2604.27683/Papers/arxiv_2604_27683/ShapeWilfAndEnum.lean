module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sucharita Biswas,
"Families of Shape-Wilf-Equivalent Claw-Shaped Partially Ordered Patterns",
arXiv:2604.27683 (2026-04-30), https://arxiv.org/abs/2604.27683.
Original paper copyright (c) 2026 Sucharita Biswas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2604_27683.EncodingBijection
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Shape-Wilf-Equivalence, Parameter Separations, and Enumeration for Claw POPs

This module establishes the main results of `arXiv:2604.27683`:
- **Theorem 3** (`\label{main_thm}`): explicit bijection `clawFamilyBijection`
  ($\phi_b^{-1} \circ \phi_a$) and shape-Wilf-equivalence `clawFamily_isShapeWilfEquivalent`
  showing $P^a_{(m,k,d)} \sim_s P^b_{(m,k,d)}$ for all $1 \le a, b$ with $a + kd, b + kd \le m$,
  plus standard POP Wilf-equivalence (`clawFamily_isPOPWilfEquivalent`).
- **Theorem 1** (`\label{p1-sim-p2}`, Note 2): shape-Wilf-equivalence
  `singletonClaw_isShapeWilfEquivalent` for any two single claw POPs labeled by
  `x, y : Equiv.Perm (Fin m)` ($m \ge 1$), deduced from Theorem 3 at $k = d = 0$.
- **Note 1**: parameter necessity and separations `note1_example_1`, `note1_example_2`,
  `note1_example_3`, and general separation `clawFamily_not_wilfEquivalent_of_params_ne` whenever
  $(m_1, k_1, d_1) \ne (m_2, k_2, d_2)$ under the minimal parameterization
  $k = 0 \leftrightarrow d = 0$.
- **Theorem 8** (`\label{claw_set_size}`, repaired): exact enumeration formula
  `card_avoidsPOPSet_clawFamily` for $|S_n(P^a_{(m,k,d)})|$ (with the middle product bounded by
  `min n (d + m - 1)` when `m ≤ n < d + m - 1`).
- **Theorem 2** (`\label{claw_size}`, Note 7): specialization `card_avoidsPOP_permClawPOP` at
  $k = d = 0$ giving $n!$ for $n < m$ and $(m - 1)! (m - 1)^{n - m + 1}$ for $n \ge m$.
- **Errata disproofs for Theorem 8** and non-vacuity checks on non-degenerate parameters
  `(m = 4, k = 1, d = 2, a = 1, b = 2, n = 6)`.

## Main declarations

- `clawFamilyBijection`, `clawFamily_isShapeWilfEquivalent`, `clawFamily_isPOPWilfEquivalent`:
  Theorem 3 (`\label{main_thm}`).
- `singletonClaw_isShapeWilfEquivalent`: Theorem 1 (`\label{p1-sim-p2}`) and Note 2.
- `note1_example_1`, `note1_example_2`, `note1_example_3`,
  `clawFamily_not_wilfEquivalent_of_params_ne`: Note 1 examples and general parameter separation.
- `theorem8PaperFormula`, `card_avoidsPOPSet_clawFamily`, `card_avoidsPOP_permClawPOP`,
  `theorem8_paper_formula_erratum_n4_k1_d3`, `theorem8_paper_formula_erratum_n5_k1_d3`:
  Theorem 8 (repaired), Theorem 2 / Note 7, and compiling counterexamples to the unclipped upper
  limit in Theorem 8.
- `clawFamily_nonvacuity_witness`: non-vacuity witness on intended non-degenerate parameters.

## Source correspondence

Corresponds to Section 1 (Theorems 1, 2, 3, Notes 1, 2) and Section 2 (proof of Theorem 3,
Theorem 8 `\label{claw_set_size}`, Note 7) of `arXiv:2604.27683`.

## Formalization notes

In Theorem 8 (`\label{claw_set_size}`), when $m \le n < d + m - 1$, the stated middle product range
$m \le l \le d + m - 1$ extends beyond $n$ and the stated first product over $d + m - 1 < l \le n$
is empty: e.g. for $(n, m, k, d, a) = (4, 4, 1, 3, 1)$, the stated formula evaluates to $0$
whereas $|S_4(P^1_{(4,1,3)})| = 12$; for $(5, 5, 1, 3, 1)$, it evaluates to $144$ whereas
$|S_5(P^1_{(5,1,3)})| = 72$. Clipping the middle product upper bound to $\min(n, d + m - 1)$
repairs the identity for all $n \ge m$ while leaving the proof strategy intact.
-/

@[expose] public section

namespace Papers.arxiv_2604_27683

/-! ### 1. Main shape-Wilf-equivalence theorems (Theorem 3, Theorem 1, Note 2) -/

section MainShapeWilf

/-- Explicit bijection $\phi_b^{-1} \circ \phi_a$ between Ferrers-board transversals avoiding
$P^a_{(m,k,d)}$ and $P^b_{(m,k,d)}$. -/
def clawFamilyBijection {n a b m k d : ℕ} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hF : IsFerrersBoard F) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hka : a + k * d ≤ m) (hkb : b + k * d ≤ m) :
    {ω : Equiv.Perm (Fin n) //
      (∀ c : Fin n, F c (ω c)) ∧
        Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily a m k d ha hka)} ≃
      {ω : Equiv.Perm (Fin n) //
        (∀ c : Fin n, F c (ω c)) ∧
          Equiv.Perm.AvoidsBoardPOPSet F ω (clawFamily b m k d hb hkb)} :=
  (encodingEquiv F hF ha hka).trans (encodingEquiv F hF hb hkb).symm

/-- For any `1 ≤ a, b` with `a + k * d ≤ m` and `b + k * d ≤ m`, the claw POP families
$P^a_{(m,k,d)}$ and $P^b_{(m,k,d)}$ are shape-Wilf-equivalent. -/
theorem clawFamily_isShapeWilfEquivalent {a b m k d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hka : a + k * d ≤ m) (hkb : b + k * d ≤ m) :
    IsShapeWilfEquivalent (clawFamily a m k d ha hka) (clawFamily b m k d hb hkb) := by
  intro n F hF
  classical
  exact Nat.card_congr (clawFamilyBijection F hF ha hb hka hkb)

/-- For any `1 ≤ a, b` with `a + k * d ≤ m` and `b + k * d ≤ m`, $P^a_{(m,k,d)}$ and
$P^b_{(m,k,d)}$ are Wilf-equivalent. -/
theorem clawFamily_isPOPWilfEquivalent {a b m k d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hka : a + k * d ≤ m) (hkb : b + k * d ≤ m) :
    IsPOPWilfEquivalent (clawFamily a m k d ha hka) (clawFamily b m k d hb hkb) :=
  (clawFamily_isShapeWilfEquivalent ha hb hka hkb).isPOPWilfEquivalent

/-- Any two singleton claw POPs of size `m ≥ 1` (labeled by `x, y : Equiv.Perm (Fin m)`) are
shape-Wilf-equivalent. -/
theorem singletonClaw_isShapeWilfEquivalent {m : ℕ} (hm : 0 < m)
    (x y : Equiv.Perm (Fin m)) :
    IsShapeWilfEquivalent ({permClawPOP hm x}) ({permClawPOP hm y}) := by
  rw [permClawPOP_eq_clawPOP hm x, permClawPOP_eq_clawPOP hm y]
  let a := (x ⟨0, hm⟩).val + 1
  let b := (y ⟨0, hm⟩).val + 1
  have ha : 1 ≤ a := Nat.succ_pos _
  have hb : 1 ≤ b := Nat.succ_pos _
  have hka : a + 0 * 0 ≤ m := by simp [a]
  have hkb : b + 0 * 0 ≤ m := by simp [b]
  have h1 : clawFamily a m 0 0 ha hka = {clawPOP m (x ⟨0, hm⟩)} := by
    rw [clawFamily_zero_eq]
    refine congrArg singleton (congrArg (clawPOP m) (Fin.ext (by simp [a])))
  have h2 : clawFamily b m 0 0 hb hkb = {clawPOP m (y ⟨0, hm⟩)} := by
    rw [clawFamily_zero_eq]
    refine congrArg singleton (congrArg (clawPOP m) (Fin.ext (by simp [b])))
  rw [← h1, ← h2]
  exact clawFamily_isShapeWilfEquivalent ha hb hka hkb

end MainShapeWilf

/-! ### 2. Enumeration on square boards (Theorem 8 repaired, Theorem 2, Note 7) -/

section Enumeration

private lemma squareBoard_whiteCount (n : ℕ) (r : Fin n) :
    whiteCount (fun _ _ : Fin n ↦ True) r = r.val + 1 := by
  rw [whiteCount_def, rowLength_def, rowCols_def]
  have huniv : (Finset.univ.filter fun _ : Fin n ↦ True) = Finset.univ := by ext; simp
  rw [huniv, Finset.card_univ, Fintype.card_fin]
  omega

private lemma prod_validCount_squareBoard (a m k d n : ℕ) (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    (∏ r : Fin n, validCount (fun _ _ : Fin n ↦ True) m k d r) =
      ∏ l ∈ Finset.Icc 1 n, (validIndexSet a m k d l).card := by
  have hval : ∀ r : Fin n,
      validCount (fun _ _ : Fin n ↦ True) m k d r =
        (validIndexSet a m k d (r.val + 1)).card := fun r ↦ by
    rw [← validCount_eq_card _ ha hkd r, squareBoard_whiteCount]
  rw [Finset.prod_congr rfl fun r _ ↦ hval r]
  symm
  refine Finset.prod_bij (fun l hl ↦ ⟨l - 1, by
    have := Finset.mem_Icc.mp hl
    omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun l₁ hl₁ l₂ hl₂ h ↦ by
      have h1 := Finset.mem_Icc.mp hl₁
      have h2 := Finset.mem_Icc.mp hl₂
      have hv : l₁ - 1 = l₂ - 1 := congrArg Fin.val h
      omega)
    (fun r _ ↦ ⟨r.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩, Fin.ext (by simp)⟩)
    (fun l hl ↦ by
      have h1 := Finset.mem_Icc.mp hl
      have heq : l - 1 + 1 = l := by omega
      rw [heq])

/-- The cardinality of $S_n(P^a_{(m,k,d)})$ expressed as a product over `l ∈ Finset.Icc 1 n`. -/
theorem card_avoidsPOPSet_clawFamily_prod_Icc {n a m k d : ℕ}
    (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    Nat.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω (clawFamily a m k d ha hkd)} =
      ∏ l ∈ Finset.Icc 1 n, (validIndexSet a m k d l).card := by
  have htop : {ω : Equiv.Perm (Fin n) //
      (∀ _ : Fin n, True) ∧
        Equiv.Perm.AvoidsBoardPOPSet (fun _ _ ↦ True) ω (clawFamily a m k d ha hkd)} ≃
      {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω (clawFamily a m k d ha hkd)} :=
    { toFun := fun ⟨ω, _, hav⟩ ↦ ⟨ω, (Equiv.Perm.avoidsBoardPOPSet_top_iff ω _).mp hav⟩
      invFun := fun ⟨ω, hav⟩ ↦
        ⟨ω, fun _ ↦ trivial, (Equiv.Perm.avoidsBoardPOPSet_top_iff ω _).mpr hav⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hF : IsFerrersBoard (fun _ _ : Fin n ↦ True) := fun _ _ _ _ _ _ _ ↦ trivial
  rw [← Nat.card_congr htop, natCard_boardAvoiding_eq_prod_validCount _ hF ha hkd,
    prod_validCount_squareBoard a m k d n ha hkd]

/-- For `n < m`, `|S_n(P^a_{(m,k,d)})| = n!`; for `m ≤ n`, `|S_n(P^a_{(m,k,d)})|` equals the
three-part product with the middle factor clipped at `min n (d + m - 1)`. -/
theorem card_avoidsPOPSet_clawFamily {n a m k d : ℕ} (ha : 1 ≤ a) (hkd : a + k * d ≤ m) :
    Nat.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω (clawFamily a m k d ha hkd)} =
      if n < m then n.factorial
      else
        (∏ _l ∈ Finset.Icc (d + m) n, (m - k * d - 1)) *
          (∏ l ∈ Finset.Icc m (min n (d + m - 1)), (m - k * d - 1 + k * (d + m - 1 - l))) *
          (∏ l ∈ Finset.Icc 1 (m - 1), l) := by
  rw [card_avoidsPOPSet_clawFamily_prod_Icc ha hkd]
  split_ifs with hlt
  · have hprod : ∏ l ∈ Finset.Icc 1 n, (validIndexSet a m k d l).card =
        ∏ l ∈ Finset.Icc 1 n, l := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl_lt : l < m := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hl).2 hlt
      rw [validIndexSet_of_lt _ _ _ _ _ hl_lt, Nat.card_Icc]
      omega
    rw [hprod, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]
  · have hmn : m ≤ n := not_lt.mp hlt
    have hm_pos : 1 ≤ m := by omega
    let f : ℕ → ℕ := fun l ↦ (validIndexSet a m k d l).card
    change ∏ l ∈ Finset.Icc 1 n, f l = _
    have hsplit1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) :=
      (Finset.Ico_add_one_right_eq_Icc 1 n).symm
    have hcons1 : ∏ l ∈ Finset.Ico 1 (n + 1), f l =
        (∏ l ∈ Finset.Ico 1 m, f l) * ∏ l ∈ Finset.Ico m (n + 1), f l :=
      (Finset.prod_Ico_consecutive f hm_pos (by omega)).symm
    have hm_min : m ≤ min n (d + m - 1) + 1 := by omega
    have hmin_n : min n (d + m - 1) + 1 ≤ n + 1 := Nat.succ_le_succ (min_le_left _ _)
    have hcons2 : ∏ l ∈ Finset.Ico m (n + 1), f l =
        (∏ l ∈ Finset.Ico m (min n (d + m - 1) + 1), f l) *
          ∏ l ∈ Finset.Ico (min n (d + m - 1) + 1) (n + 1), f l :=
      (Finset.prod_Ico_consecutive f hm_min hmin_n).symm
    have h1_val : ∏ l ∈ Finset.Ico 1 m, f l = ∏ l ∈ Finset.Icc 1 (m - 1), l := by
      have hico : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
        rw [← Finset.Ico_add_one_right_eq_Icc]
        congr 1
        omega
      rw [hico]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl_lt : l < m := by have := Finset.mem_Icc.mp hl; omega
      dsimp only [f]
      rw [validIndexSet_of_lt _ _ _ _ _ hl_lt, Nat.card_Icc]
      omega
    have h2_val : ∏ l ∈ Finset.Ico m (min n (d + m - 1) + 1), f l =
        ∏ l ∈ Finset.Icc m (min n (d + m - 1)), (m - k * d - 1 + k * (d + m - 1 - l)) := by
      rw [Finset.Ico_add_one_right_eq_Icc]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hml : m ≤ l := (Finset.mem_Icc.mp hl).1
      exact validIndexSet_card ha hkd hml
    have h3_val : ∏ l ∈ Finset.Ico (min n (d + m - 1) + 1) (n + 1), f l =
        ∏ _l ∈ Finset.Icc (d + m) n, (m - k * d - 1) := by
      by_cases hndm : n ≤ d + m - 1
      · have hmin_eq : min n (d + m - 1) = n := min_eq_left hndm
        have hemp1 : Finset.Ico (min n (d + m - 1) + 1) (n + 1) = ∅ := by
          rw [hmin_eq, Finset.Ico_self]
        have hemp2 : Finset.Icc (d + m) n = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp1, hemp2, Finset.prod_empty, Finset.prod_empty]
      · have hmin_eq : min n (d + m - 1) = d + m - 1 := min_eq_right (by omega)
        have hico : Finset.Ico (min n (d + m - 1) + 1) (n + 1) = Finset.Icc (d + m) n := by
          rw [hmin_eq, Finset.Ico_add_one_right_eq_Icc]
          congr 1
          omega
        rw [hico]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hl_ge : d + m ≤ l := (Finset.mem_Icc.mp hl).1
        have hml : m ≤ l := by omega
        dsimp only [f]
        rw [validIndexSet_card ha hkd hml]
        have hzero : d + m - 1 - l = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hzero, Nat.mul_zero, Nat.add_zero]
    rw [hsplit1, hcons1, hcons2, h1_val, h2_val, h3_val]
    ring

/-- Enumeration of permutations avoiding a single claw POP `permClawPOP hm x`: `n!` for `n < m`
and `(m - 1)! * (m - 1) ^ (n - m + 1)` for `m ≤ n`. -/
theorem card_avoidsPOP_permClawPOP {n m : ℕ} (hm : 0 < m) (x : Equiv.Perm (Fin m)) :
    Nat.card {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOP ω (permClawPOP hm x)} =
      if n < m then n.factorial else (m - 1).factorial * (m - 1) ^ (n - m + 1) := by
  let a := (x ⟨0, hm⟩).val + 1
  have ha : 1 ≤ a := Nat.succ_pos _
  have hkd : a + 0 * 0 ≤ m := by simp [a]
  have hfam : clawFamily a m 0 0 ha hkd = {permClawPOP hm x} := by
    rw [clawFamily_zero_eq, permClawPOP_eq_clawPOP hm x]
    refine congrArg singleton (congrArg (clawPOP m) (Fin.ext (by simp [a])))
  have heq_set : {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOP ω (permClawPOP hm x)} ≃
      {ω : Equiv.Perm (Fin n) // Equiv.Perm.AvoidsPOPSet ω (clawFamily a m 0 0 ha hkd)} :=
    { toFun := fun ⟨ω, h⟩ ↦ ⟨ω, fun p hp ↦ by
        rw [hfam, Finset.mem_singleton] at hp
        exact hp ▸ h⟩
      invFun := fun ⟨ω, h⟩ ↦ ⟨ω, h _ (by rw [hfam]; exact Finset.mem_singleton_self _)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr heq_set, card_avoidsPOPSet_clawFamily ha hkd]
  split_ifs with hlt
  · rfl
  · have hmn : m ≤ n := not_lt.mp hlt
    have hmin : min n (0 + m - 1) = m - 1 := by
      rw [Nat.zero_add]
      exact min_eq_right (by omega)
    have hemp : Finset.Icc m (min n (0 + m - 1)) = ∅ := by
      rw [hmin]
      exact Finset.Icc_eq_empty (by omega)
    have hprod1 : ∏ _l ∈ Finset.Icc (0 + m) n, (m - 0 * 0 - 1) = (m - 1) ^ (n - m + 1) := by
      rw [Finset.prod_const, Nat.card_Icc]
      congr 1
      omega
    have hprod3 : ∏ l ∈ Finset.Icc 1 (m - 1), l = (m - 1).factorial := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      have heq : m - 1 + 1 = m := by omega
      rw [heq]
      have hsucc : m - 1 + 1 = m := by omega
      calc ∏ l ∈ Finset.Ico 1 m, l = ∏ l ∈ Finset.Ico 1 (m - 1 + 1), l := by rw [hsucc]
        _ = (m - 1).factorial := Finset.prod_Ico_id_eq_factorial (m - 1)
    rw [hemp, Finset.prod_empty, Nat.mul_one, hprod1, hprod3, mul_comm]

end Enumeration

/-! ### 3. Parameter necessity and separations (Note 1) -/

section Note1Separations

/-- Separation $P^1_{(3,0,0)} \not\sim_s P^2_{(4,0,0)}$ (witnessed at `n = 3`, where
$|S_3(P^1_{(3,0,0)})| = 4 \ne 6 = |S_3(P^2_{(4,0,0)})|$). -/
theorem note1_example_1 :
    ¬ IsShapeWilfEquivalent
        (clawFamily 1 3 0 0 (by decide) (by decide))
        (clawFamily 2 4 0 0 (by decide) (by decide)) := by
  intro h
  have hw := h.isPOPWilfEquivalent 3
  rw [card_avoidsPOPSet_clawFamily (by decide) (by decide),
    card_avoidsPOPSet_clawFamily (by decide) (by decide)] at hw
  revert hw
  decide

/-- Separation $P^1_{(4,1,1)} \not\sim_s P^2_{(4,1,2)}$ (witnessed at `n = 5`, where
$|S_5(P^1_{(4,1,1)})| = 24 \ne 12 = |S_5(P^2_{(4,1,2)})|$). -/
theorem note1_example_2 :
    ¬ IsShapeWilfEquivalent
        (clawFamily 1 4 1 1 (by decide) (by decide))
        (clawFamily 2 4 1 2 (by decide) (by decide)) := by
  intro h
  have hw := h.isPOPWilfEquivalent 5
  rw [card_avoidsPOPSet_clawFamily (by decide) (by decide),
    card_avoidsPOPSet_clawFamily (by decide) (by decide)] at hw
  revert hw
  decide

/-- Separation $P^1_{(4,0,0)} \not\sim_s P^2_{(4,1,2)}$ (witnessed at `n = 4`, where
$|S_4(P^1_{(4,0,0)})| = 18 \ne 12 = |S_4(P^2_{(4,1,2)})|$). -/
theorem note1_example_3 :
    ¬ IsShapeWilfEquivalent
        (clawFamily 1 4 0 0 (by decide) (by decide))
        (clawFamily 2 4 1 2 (by decide) (by decide)) := by
  intro h
  have hw := h.isPOPWilfEquivalent 4
  rw [card_avoidsPOPSet_clawFamily (by decide) (by decide),
    card_avoidsPOPSet_clawFamily (by decide) (by decide)] at hw
  revert hw
  decide

private lemma prod_Icc_card_eq_of_eq {a₁ a₂ m₁ m₂ k₁ k₂ d₁ d₂ : ℕ}
    (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) (hkd1 : a₁ + k₁ * d₁ ≤ m₁) (hkd2 : a₂ + k₂ * d₂ ≤ m₂)
    (hW : IsPOPWilfEquivalent (clawFamily a₁ m₁ k₁ d₁ h1 hkd1)
      (clawFamily a₂ m₂ k₂ d₂ h2 hkd2)) (n : ℕ) :
    (∏ l ∈ Finset.Icc 1 n, (validIndexSet a₁ m₁ k₁ d₁ l).card) =
      ∏ l ∈ Finset.Icc 1 n, (validIndexSet a₂ m₂ k₂ d₂ l).card := by
  have hn := hW n
  rwa [card_avoidsPOPSet_clawFamily_prod_Icc h1 hkd1,
    card_avoidsPOPSet_clawFamily_prod_Icc h2 hkd2] at hn

private lemma validIndexSet_card_at_n_eq {a₁ a₂ m₁ m₂ k₁ k₂ d₁ d₂ : ℕ}
    (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) (hkd1 : a₁ + k₁ * d₁ ≤ m₁) (hkd2 : a₂ + k₂ * d₂ ≤ m₂)
    (hW : IsPOPWilfEquivalent (clawFamily a₁ m₁ k₁ d₁ h1 hkd1)
      (clawFamily a₂ m₂ k₂ d₂ h2 hkd2))
    (n : ℕ) (hn : 1 ≤ n)
    (hpos1 : 0 < ∏ l ∈ Finset.Icc 1 (n - 1), (validIndexSet a₁ m₁ k₁ d₁ l).card) :
    (validIndexSet a₁ m₁ k₁ d₁ n).card = (validIndexSet a₂ m₂ k₂ d₂ n).card := by
  have heq_prev := prod_Icc_card_eq_of_eq h1 h2 hkd1 hkd2 hW (n - 1)
  have heq_curr := prod_Icc_card_eq_of_eq h1 h2 hkd1 hkd2 hW n
  have hsplit : ∀ a m k d,
      ∏ l ∈ Finset.Icc 1 n, (validIndexSet a m k d l).card =
        (∏ l ∈ Finset.Icc 1 (n - 1), (validIndexSet a m k d l).card) *
          (validIndexSet a m k d n).card := fun a m k d ↦ by
    have hsucc : n - 1 + 1 = n := by omega
    have h1n : 1 ≤ n := hn
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc, hsucc]
    exact Finset.prod_Ico_succ_top h1n _
  rw [hsplit a₁ m₁ k₁ d₁, hsplit a₂ m₂ k₂ d₂, ← heq_prev] at heq_curr
  exact Nat.eq_of_mul_eq_mul_left hpos1 heq_curr

private lemma nat_prod_pos {α : Type*} {s : Finset α} {f : α → ℕ} (hf : ∀ x ∈ s, 0 < f x) :
    0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Under the non-redundant parameterization `k = 0 ↔ d = 0`, if `(m₁, k₁, d₁) ≠ (m₂, k₂, d₂)`,
then $P^{a_1}_{(m_1,k_1,d_1)}$ and $P^{a_2}_{(m_2,k_2,d_2)}$ are not Wilf-equivalent (and hence
not shape-Wilf-equivalent). -/
theorem clawFamily_not_wilfEquivalent_of_params_ne
    {a₁ a₂ m₁ m₂ k₁ k₂ d₁ d₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hkd₁ : a₁ + k₁ * d₁ ≤ m₁) (hkd₂ : a₂ + k₂ * d₂ ≤ m₂)
    (hmin₁ : k₁ = 0 ↔ d₁ = 0) (hmin₂ : k₂ = 0 ↔ d₂ = 0)
    (hne : (m₁, k₁, d₁) ≠ (m₂, k₂, d₂)) :
    ¬ IsPOPWilfEquivalent (clawFamily a₁ m₁ k₁ d₁ ha₁ hkd₁)
        (clawFamily a₂ m₂ k₂ d₂ ha₂ hkd₂) := by
  intro hW
  have hm_eq : m₁ = m₂ := by
    by_contra hm_ne
    wlog hlt : m₁ < m₂ generalizing a₁ a₂ m₁ m₂ k₁ k₂ d₁ d₂
    · exact this ha₂ ha₁ hkd₂ hkd₁ hmin₂ hmin₁ (fun h ↦ hne h.symm)
        (fun n ↦ (hW n).symm) (Ne.symm hm_ne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hm_ne))
    have hpos : 0 < ∏ l ∈ Finset.Icc 1 (m₁ - 1), (validIndexSet a₁ m₁ k₁ d₁ l).card := by
      refine nat_prod_pos fun l hl ↦ ?_
      have hl_lt : l < m₁ := by have := Finset.mem_Icc.mp hl; omega
      rw [validIndexSet_of_lt _ _ _ _ _ hl_lt, Nat.card_Icc]
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      omega
    have hm1_pos : 1 ≤ m₁ := by omega
    have hcard_eq := validIndexSet_card_at_n_eq ha₁ ha₂ hkd₁ hkd₂ hW m₁ hm1_pos hpos
    rw [validIndexSet_card ha₁ hkd₁ le_rfl, validIndexSet_of_lt _ _ _ _ _ hlt,
      Nat.card_Icc] at hcard_eq
    by_cases hk1 : k₁ = 0
    · have hd1 : d₁ = 0 := hmin₁.mp hk1
      subst hk1 hd1
      omega
    · have hk1_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk1
      have hd1_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun hd0 ↦ hk1 (hmin₁.mpr hd0)
      have hmul_sub : k₁ * d₁ + 1 ≤ m₁ := by omega
      have hbound : d₁ - 1 ≤ k₁ * (d₁ - 1) := Nat.le_mul_of_pos_left _ hk1_pos
      have hsub_eq : d₁ + m₁ - 1 - m₁ = d₁ - 1 := by omega
      rw [hsub_eq] at hcard_eq
      have hkd_prod : k₁ * d₁ = k₁ * (d₁ - 1) + k₁ := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hd1_pos]
      omega
  subst hm_eq
  have hlt_prod_pos : ∀ (a m k d : ℕ) (hm : 1 ≤ m),
      0 < ∏ l ∈ Finset.Icc 1 (m - 1), (validIndexSet a m k d l).card := fun a m k d _ ↦ by
    refine nat_prod_pos fun l hl ↦ ?_
    have hl1 := (Finset.mem_Icc.mp hl).1
    have hl2 := (Finset.mem_Icc.mp hl).2
    have hl_lt : l < m := by omega
    rw [validIndexSet_of_lt _ _ _ _ _ hl_lt, Nat.card_Icc]
    omega
  have hm_pos : 1 ≤ m₁ := by omega
  have hcard_m := validIndexSet_card_at_n_eq ha₁ ha₂ hkd₁ hkd₂ hW m₁ hm_pos
    (hlt_prod_pos a₁ m₁ k₁ d₁ hm_pos)
  rw [validIndexSet_card ha₁ hkd₁ le_rfl, validIndexSet_card ha₂ hkd₂ le_rfl] at hcard_m
  have hcard_m1 := hcard_m
  by_cases hk1 : k₁ = 0
  · have hd1 : d₁ = 0 := hmin₁.mp hk1
    have hk2 : k₂ = 0 := by
      by_contra hk2_nz
      have hd2_nz : d₂ ≠ 0 := fun hd0 ↦ hk2_nz (hmin₂.mpr hd0)
      have hmul2 : k₂ * d₂ = k₂ * (d₂ - 1) + k₂ := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd2_nz)]
      have hsub2 : d₂ + m₁ - 1 - m₁ = d₂ - 1 := by omega
      rw [hk1, Nat.zero_mul, Nat.sub_zero, Nat.zero_mul, Nat.add_zero, hsub2] at hcard_m1
      have hkd2_pos : k₂ * d₂ + 1 ≤ m₁ := by omega
      omega
    have hd2 : d₂ = 0 := hmin₂.mp hk2
    exact hne (by simp [hk1, hk2, hd1, hd2])
  · have hd1 : d₁ ≠ 0 := fun hd0 ↦ hk1 (hmin₁.mpr hd0)
    have hmul1 : k₁ * d₁ = k₁ * (d₁ - 1) + k₁ := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd1)]
    have hsub1 : d₁ + m₁ - 1 - m₁ = d₁ - 1 := by omega
    have hkd1_pos : k₁ * d₁ + 1 ≤ m₁ := by omega
    by_cases hk2 : k₂ = 0
    · have hd2 : d₂ = 0 := hmin₂.mp hk2
      rw [hsub1, hk2, Nat.zero_mul, Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at hcard_m1
      have hk1_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk1
      omega
    · have hd2 : d₂ ≠ 0 := fun hd0 ↦ hk2 (hmin₂.mpr hd0)
      have hmul2 : k₂ * d₂ = k₂ * (d₂ - 1) + k₂ := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd2)]
      have hsub2 : d₂ + m₁ - 1 - m₁ = d₂ - 1 := by omega
      have hkd2_pos : k₂ * d₂ + 1 ≤ m₁ := by omega
      rw [hsub1, hsub2] at hcard_m1
      have hk_eq : k₁ = k₂ := by omega
      subst hk_eq
      have hd_ne : d₁ ≠ d₂ := fun hd_eq ↦ hne (by simp [hd_eq])
      have hd_lt_contra : ∀ {b₁ b₂ e₁ e₂ : ℕ}
          (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
          (hbe₁ : b₁ + k₁ * e₁ ≤ m₁) (hbe₂ : b₂ + k₁ * e₂ ≤ m₁)
          (he₁ : 1 ≤ e₁) (he_lt : e₁ < e₂)
          (hWe : IsPOPWilfEquivalent (clawFamily b₁ m₁ k₁ e₁ hb₁ hbe₁)
            (clawFamily b₂ m₁ k₁ e₂ hb₂ hbe₂)), False := by
        intro b₁ b₂ e₁ e₂ hb₁ hb₂ hbe₁ hbe₂ he₁ he_lt hWe
        have hk_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk1
        have he_mul_lt : k₁ * e₁ < k₁ * e₂ := Nat.mul_lt_mul_of_pos_left he_lt hk_pos
        have hm_gt : k₁ * e₁ + 1 < m₁ := by omega
        have hprev_pos :
            0 < ∏ l ∈ Finset.Icc 1 (m₁ + e₁ - 1), (validIndexSet b₁ m₁ k₁ e₁ l).card := by
          refine nat_prod_pos fun l hl ↦ ?_
          have hl1 := (Finset.mem_Icc.mp hl).1
          by_cases hlm : l < m₁
          · rw [validIndexSet_of_lt _ _ _ _ _ hlm, Nat.card_Icc]; omega
          · have hml : m₁ ≤ l := not_lt.mp hlm
            rw [validIndexSet_card hb₁ hbe₁ hml]
            omega
        have hcard_d := validIndexSet_card_at_n_eq hb₁ hb₂ hbe₁ hbe₂ hWe (m₁ + e₁) (by omega)
          hprev_pos
        rw [validIndexSet_card hb₁ hbe₁ (by omega : m₁ ≤ m₁ + e₁),
          validIndexSet_card hb₂ hbe₂ (by omega : m₁ ≤ m₁ + e₁)] at hcard_d
        have hrem1 : e₁ + m₁ - 1 - (m₁ + e₁) = 0 := by omega
        have hrem2 : e₂ + m₁ - 1 - (m₁ + e₁) = e₂ - e₁ - 1 := by omega
        rw [hrem1, Nat.mul_zero, Nat.add_zero, hrem2] at hcard_d
        have he1_le : k₁ * e₁ + 1 ≤ m₁ := by omega
        have he2_le : k₁ * e₂ + 1 ≤ m₁ := by omega
        have hmul_split : k₁ * e₂ = k₁ * e₁ + k₁ * (e₂ - e₁ - 1) + k₁ := by
          have h1 : e₂ = e₁ + (e₂ - e₁ - 1 + 1) := by omega
          conv_lhs => rw [h1]
          rw [Nat.mul_add, Nat.mul_add_one]
          omega
        omega
      rcases lt_or_gt_of_ne hd_ne with hd_lt | hd_gt
      · exact hd_lt_contra ha₁ ha₂ hkd₁ hkd₂ (Nat.pos_of_ne_zero hd1) hd_lt hW
      · exact hd_lt_contra ha₂ ha₁ hkd₂ hkd₁ (Nat.pos_of_ne_zero hd2) hd_gt fun n ↦ (hW n).symm

/-- Distinct `(m, k, d)` triples yield non-shape-Wilf-equivalent claw POP families under
`k = 0 ↔ d = 0`. -/
theorem clawFamily_not_shapeWilfEquivalent_of_params_ne
    {a₁ a₂ m₁ m₂ k₁ k₂ d₁ d₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hkd₁ : a₁ + k₁ * d₁ ≤ m₁) (hkd₂ : a₂ + k₂ * d₂ ≤ m₂)
    (hmin₁ : k₁ = 0 ↔ d₁ = 0) (hmin₂ : k₂ = 0 ↔ d₂ = 0)
    (hne : (m₁, k₁, d₁) ≠ (m₂, k₂, d₂)) :
    ¬ IsShapeWilfEquivalent (clawFamily a₁ m₁ k₁ d₁ ha₁ hkd₁)
        (clawFamily a₂ m₂ k₂ d₂ ha₂ hkd₂) := fun h ↦
  clawFamily_not_wilfEquivalent_of_params_ne ha₁ ha₂ hkd₁ hkd₂ hmin₁ hmin₂ hne
    h.isPOPWilfEquivalent

end Note1Separations

/-! ### 4. Theorem 8 errata disproofs and non-vacuity witness -/

section ErrataAndNonVacuity

/-- Unclipped product formula for `n ≥ m` with middle factor extending over `m ≤ l ≤ d + m - 1`
(which differs from the exact avoiding permutation count whenever `m ≤ n < d + m - 1`). -/
def theorem8PaperFormula (n m k d : ℕ) : ℕ :=
  (∏ _l ∈ Finset.Icc (d + m) n, (m - k * d - 1)) *
    (∏ l ∈ Finset.Icc m (d + m - 1), (m - k * d - 1 + k * (d + m - 1 - l))) *
    (∏ l ∈ Finset.Icc 1 (m - 1), l)

/-- Counterexample at `(n, m, k, d, a) = (4, 4, 1, 3, 1)` (satisfying `a, m, k, d ≥ 1` and
`a + k * d ≤ m ≤ n`): `|S_4(P^1_{(4,1,3)})| = 12`, whereas the unclipped product formula evaluates
to `0` because the middle product includes `l = 6 > n = 4`. -/
theorem theorem8_paper_formula_erratum_n4_k1_d3 :
    theorem8PaperFormula 4 4 1 3 = 0 ∧
      Nat.card {ω : Equiv.Perm (Fin 4) //
        Equiv.Perm.AvoidsPOPSet ω (clawFamily 1 4 1 3 (by decide) (by decide))} = 12 := by
  refine ⟨by decide, ?_⟩
  rw [card_avoidsPOPSet_clawFamily (a := 1) (m := 4) (k := 1) (d := 3) (by decide) (by decide)]
  decide

/-- Counterexample at `(n, m, k, d, a) = (5, 5, 1, 3, 1)` (satisfying `a, m, k, d ≥ 1`,
`a + k * d ≤ m ≤ n`, and `m - k * d - 1 = 1 > 0`): `|S_5(P^1_{(5,1,3)})| = 72`, whereas the
unclipped product formula evaluates to `144`. -/
theorem theorem8_paper_formula_erratum_n5_k1_d3 :
    theorem8PaperFormula 5 5 1 3 = 144 ∧
      Nat.card {ω : Equiv.Perm (Fin 5) //
        Equiv.Perm.AvoidsPOPSet ω (clawFamily 1 5 1 3 (by decide) (by decide))} = 72 := by
  refine ⟨by decide, ?_⟩
  rw [card_avoidsPOPSet_clawFamily (a := 1) (m := 5) (k := 1) (d := 3) (by decide) (by decide)]
  decide

/-- Intended-domain non-vacuity witness on non-degenerate parameters `(m=4, k=1, d=2, a=1, b=2)`
with board `workedBoard`, verifying joint satisfiability of the shape-Wilf bijection and board
enumeration on distinct non-empty claw POP families. -/
theorem clawFamily_nonvacuity_witness :
    clawFamily 1 4 1 2 (by decide) (by decide) ≠
      clawFamily 2 4 1 2 (by decide) (by decide) ∧
    IsShapeWilfEquivalent
      (clawFamily 1 4 1 2 (by decide) (by decide))
      (clawFamily 2 4 1 2 (by decide) (by decide)) ∧
    Nat.card {ω : Equiv.Perm (Fin 6) //
      (∀ c : Fin 6, workedBoard c (ω c)) ∧
        Equiv.Perm.AvoidsBoardPOPSet workedBoard ω
          (clawFamily 1 4 1 2 (by decide) (by decide))} = 72 ∧
    Nat.card {ω : Equiv.Perm (Fin 6) //
      (∀ c : Fin 6, workedBoard c (ω c)) ∧
        Equiv.Perm.AvoidsBoardPOPSet workedBoard ω
          (clawFamily 2 4 1 2 (by decide) (by decide))} = 72 := by
  have hne : clawFamily 1 4 1 2 (by decide) (by decide) ≠
      clawFamily 2 4 1 2 (by decide) (by decide) := by
    intro heq
    have hmem : clawPOP 4 ⟨0, by decide⟩ ∈ clawFamily 2 4 1 2 (by decide) (by decide) := by
      rw [← heq, mem_clawFamily_iff]
      exact ⟨0, by decide, congrArg (clawPOP 4) (Fin.ext (by simp))⟩
    rw [mem_clawFamily_iff] at hmem
    rcases hmem with ⟨j, hlt, hp⟩
    have hroot := clawPOP_injective 4 hp
    have hval := congrArg Fin.val hroot
    have hj : j.val < 2 := j.isLt
    simp only at hval
    omega
  have hsw := clawFamily_isShapeWilfEquivalent (a := 1) (b := 2) (m := 4) (k := 1) (d := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hcard1 :
      Nat.card {ω : Equiv.Perm (Fin 6) //
        (∀ c : Fin 6, workedBoard c (ω c)) ∧
          Equiv.Perm.AvoidsBoardPOPSet workedBoard ω
            (clawFamily 1 4 1 2 (by decide) (by decide))} = 72 := by
    rw [natCard_boardAvoiding_eq_prod_validCount workedBoard isFerrersBoard_workedBoard
      (by decide) (by decide)]
    decide
  have hcard2 := (hsw 6 workedBoard isFerrersBoard_workedBoard).symm.trans hcard1
  exact ⟨hne, hsw, hcard1, hcard2⟩

end ErrataAndNonVacuity

end Papers.arxiv_2604_27683
