module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miara Sung, "Jump Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees",
arXiv:2608.25925 (v1), https://arxiv.org/abs/2608.25925. Original paper copyright (c) 2026 Miara
Sung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_25925.UniformizationGate

/-!
# Transfinite Jump Hierarchy, Initial-Segment Ideals, and Limit Gates Below $\omega^2$

This module formalizes the canonical $\omega \cdot k + n$ ordinal decomposition below $\omega^2$,
the transfinite Turing jump sets $0^{(\alpha)}$ and total degrees $\mathbf{j}_\alpha =
\mathbf{0}^{(\alpha)}$ for $\alpha < \omega^2$, the initial-segment Turing ideals $A_o =
\bigcup_{\beta < o} {\downarrow}\mathbf{j}_\beta$ for $0 < o \le \omega^2$, and the block-boundary
limit-uniformization gates $U_{\omega k}$ from Section 6 (lines 611–656) of Miara Sung, *Jump
Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees*
(`arXiv:2608.25925v1`), strictly inside `namespace Papers.arxiv_2608_25925`.

## Main declarations

- **Canonical $\omega \cdot k + n$ decomposition below $\omega^2$**:
  `omega0_sq_pos`, `isSuccLimit_omega0_sq`, `div_omega0_lt_omega0_of_lt_omega0_sq`,
  `omegaSqBlock`, `natCast_omegaSqBlock`, `sub_omega0_mul_omegaSqBlock_eq_mod`,
  `sub_omega0_mul_omegaSqBlock_lt_omega0`, `omegaSqOffset`, `natCast_omegaSqOffset`,
  `omega0_mul_omegaSqBlock_add_omegaSqOffset`, `omega0_mul_add_lt_omega0_sq`,
  `omega0_mul_lt_omega0_sq`, `omega0_mul_le_omega0_sq`, `natCast_lt_omega0_sq`,
  `omega0_lt_omega0_sq`, `omega0_add_natCast_lt_omega0_sq`, `add_one_lt_omega0_sq`,
  `omegaSqBlock_omega0_mul_add`, `omegaSqOffset_omega0_mul_add`,
  `lt_omega0_mul_iff_omegaSqBlock_lt`, `lt_iff_omegaSqBlock_lt_or_omegaSqOffset_lt`,
  `eq_zero_or_eq_omega0_mul_or_eq_omega0_mul_add_succ`.
- **Transfinite jump sets $0^{(\alpha)}$ and degrees $\mathbf{j}_\alpha$ below $\omega^2$**:
  `omegaBlockJumpSet`, `omegaBlockJumpSet_succ_left_zero`, `omegaSqJumpSet`, `omegaSqJump`,
  `omegaSqJumpSet_omega0_mul_add`, `omegaSqJump_omega0_mul_add`, `omegaSqJump_add_one`,
  `omegaSqJumpSet_omega0_mul_eq_uniformJoin`, `omegaSqJump_lt_of_lt`, `omegaSqJump_lt_iff`,
  `omegaSqJump_le_iff`, `omegaSqJump_eq_iff`.
- **Initial-segment ideals $A_o$ and limit-uniformization gates $U_{\omega k}$**:
  `initialJumpIdeal`, `coe_initialJumpIdeal`, `mem_initialJumpIdeal_iff`,
  `omegaSqJump_mem_initialJumpIdeal_iff`, `omegaSqJump_notMem_initialJumpIdeal`,
  `initialJumpIdeal_le_iff`, `initialJumpIdeal_lt_iff`, `initialJumpIdeal_eq_iff`,
  `initialJumpIdeal_omega0_mul_eq_iSup`, `initialJumpIdeal_omega0_sq_eq_iSup`,
  `jump_mem_initialJumpIdeal_of_isSuccLimit`, `blockLimitGate`,
  `isInflationaryOperator_blockLimitGate`, `blockLimitGate_self`,
  `blockLimitGate_principal_omegaSqJump_omega0_mul_sub_one_add`,
  `not_ωScottContinuous_blockLimitGate`, `not_scottContinuous_blockLimitGate`.

## Source correspondence

- `jump_closure_turing_ideals.tex` (Section 6, lines 611–656):
  - Canonical $\omega k + n$ notation below $\omega^2$ (line 613): `omegaSqBlock`,
    `omegaSqOffset`, `omega0_mul_omegaSqBlock_add_omegaSqOffset`, `omegaSqBlock_omega0_mul_add`,
    `omegaSqOffset_omega0_mul_add`, `eq_zero_or_eq_omega0_mul_or_eq_omega0_mul_add_succ`.
  - Transfinite jump degrees $\mathbf{j}_\alpha = \mathbf{0}^{(\alpha)}$ (,
    , lines 615–631): `omegaBlockJumpSet`, `omegaSqJumpSet`,
    `omegaSqJump`, `omegaSqJump_add_one`, `omegaSqJumpSet_omega0_mul_eq_uniformJoin`,
    `omegaSqJump_lt_of_lt`.
  - Initial-segment ideals $A_\lambda$ (, lines 633–639, 650–656, 790–795):
    `initialJumpIdeal`, `coe_initialJumpIdeal`, `mem_initialJumpIdeal_iff`,
    `omegaSqJump_notMem_initialJumpIdeal`, `initialJumpIdeal_omega0_mul_eq_iSup`,
    `initialJumpIdeal_omega0_sq_eq_iSup`.
  - Block-boundary limit-uniformization gates $U_{\omega k}$ (, lines
    640–656): `blockLimitGate`, `monotone_blockLimitGate`, `isInflationaryOperator_blockLimitGate`,
    `blockLimitGate_self`, `blockLimitGate_principal_omegaSqJump_omega0_mul_sub_one_add`,
    `iSup_blockLimitGate_principal_omegaSqJump_omega0_mul_sub_one_add`,
    `blockLimitGate_iSup_principal_omegaSqJump_omega0_mul_sub_one_add`,
    `not_ωScottContinuous_blockLimitGate`, `not_scottContinuous_blockLimitGate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25925

open TuringDegree.Total Order

/-! ### Canonical $\omega \cdot k + n$ decomposition below $\omega^2$ -/

/-- `Ordinal.omega0 ^ 2` is strictly positive in `Ordinal.{0}`. -/
theorem omega0_sq_pos : (0 : Ordinal.{0}) < Ordinal.omega0 ^ 2 := by
  rw [sq]
  exact mul_pos Ordinal.omega0_pos Ordinal.omega0_pos

/-- `Ordinal.omega0 ^ 2` is a successor limit ordinal in `Ordinal.{0}`. -/
theorem isSuccLimit_omega0_sq : Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{0}) ^ 2) := by
  rw [sq]
  exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 Ordinal.omega0_pos

/-- Every ordinal `α < Ordinal.omega0 ^ 2` has quotient `α / Ordinal.omega0 < Ordinal.omega0`. -/
theorem div_omega0_lt_omega0_of_lt_omega0_sq {α : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2) :
    α / Ordinal.omega0 < Ordinal.omega0 :=
  (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp
    (sq (Ordinal.omega0 : Ordinal.{0}) ▸ hα)

/-- The finite $\omega$-block index $k < \omega$ in the canonical decomposition
$\alpha = \omega \cdot k + n$ of an ordinal $\alpha < \omega^2$. -/
noncomputable def omegaSqBlock (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) : ℕ :=
  (Ordinal.lt_omega0.mp (div_omega0_lt_omega0_of_lt_omega0_sq hα)).choose

/-- Definitional unfolding of `omegaSqBlock`. -/
theorem omegaSqBlock_def (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    omegaSqBlock α hα =
      (Ordinal.lt_omega0.mp (div_omega0_lt_omega0_of_lt_omega0_sq hα)).choose := rfl

/-- Casting `omegaSqBlock α hα` back to `Ordinal.{0}` recovers `α / Ordinal.omega0`. -/
@[simp, grind =]
theorem natCast_omegaSqBlock (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    (omegaSqBlock α hα : Ordinal.{0}) = α / Ordinal.omega0 :=
  (Ordinal.lt_omega0.mp (div_omega0_lt_omega0_of_lt_omega0_sq hα)).choose_spec.symm

/-- Congruence and proof irrelevance for `omegaSqBlock`. -/
theorem omegaSqBlock_congr {α β : Ordinal.{0}} (h : α = β) (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) : omegaSqBlock α hα = omegaSqBlock β hβ := by
  subst h
  rfl

/-- Subtracting the block base `Ordinal.omega0 * omegaSqBlock α hα` from `α < Ordinal.omega0 ^ 2`
equals the remainder `α % Ordinal.omega0`. -/
theorem sub_omega0_mul_omegaSqBlock_eq_mod (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    α - Ordinal.omega0 * omegaSqBlock α hα = α % Ordinal.omega0 := by
  rw [natCast_omegaSqBlock, ← Ordinal.mod_def]

/-- For every `α < Ordinal.omega0 ^ 2`, the remainder `α - Ordinal.omega0 * omegaSqBlock α hα`
(equivalently `α % Ordinal.omega0`) is strictly below `Ordinal.omega0`. -/
theorem sub_omega0_mul_omegaSqBlock_lt_omega0 {α : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2) :
    α - Ordinal.omega0 * omegaSqBlock α hα < Ordinal.omega0 := by
  rw [sub_omega0_mul_omegaSqBlock_eq_mod]
  exact Ordinal.mod_lt α Ordinal.omega0_ne_zero

/-- The finite intra-block offset $n < \omega$ in the canonical decomposition
$\alpha = \omega \cdot k + n$ of an ordinal $\alpha < \omega^2$. -/
noncomputable def omegaSqOffset (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) : ℕ :=
  (Ordinal.lt_omega0.mp (sub_omega0_mul_omegaSqBlock_lt_omega0 hα)).choose

/-- Definitional unfolding of `omegaSqOffset`. -/
theorem omegaSqOffset_def (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    omegaSqOffset α hα =
      (Ordinal.lt_omega0.mp (sub_omega0_mul_omegaSqBlock_lt_omega0 hα)).choose := rfl

/-- Casting `omegaSqOffset α hα` back to `Ordinal.{0}` recovers `α % Ordinal.omega0`. -/
@[simp, grind =]
theorem natCast_omegaSqOffset (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    (omegaSqOffset α hα : Ordinal.{0}) = α % Ordinal.omega0 := by
  rw [omegaSqOffset_def,
    ← (Ordinal.lt_omega0.mp (sub_omega0_mul_omegaSqBlock_lt_omega0 hα)).choose_spec,
    sub_omega0_mul_omegaSqBlock_eq_mod]

/-- Congruence and proof irrelevance for `omegaSqOffset`. -/
theorem omegaSqOffset_congr {α β : Ordinal.{0}} (h : α = β) (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) : omegaSqOffset α hα = omegaSqOffset β hβ := by
  subst h
  rfl

/-- Canonical $\omega \cdot k + n$ decomposition of every ordinal `α < Ordinal.omega0 ^ 2`. -/
theorem omega0_mul_omegaSqBlock_add_omegaSqOffset (α : Ordinal.{0})
    (hα : α < Ordinal.omega0 ^ 2) :
    Ordinal.omega0 * omegaSqBlock α hα + omegaSqOffset α hα = α := by
  rw [natCast_omegaSqBlock, natCast_omegaSqOffset, Ordinal.div_add_mod]

/-- Every ordinal of the form `Ordinal.omega0 * k + n` (`k n : ℕ`) lies strictly below
`Ordinal.omega0 ^ 2`. -/
theorem omega0_mul_add_lt_omega0_sq (k n : ℕ) :
    (Ordinal.omega0 : Ordinal.{0}) * k + n < Ordinal.omega0 ^ 2 := by
  calc (Ordinal.omega0 : Ordinal.{0}) * k + n
      < Ordinal.omega0 * k + Ordinal.omega0 :=
        (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n)
    _ = Ordinal.omega0 * ((k + 1 : ℕ) : Ordinal.{0}) := by
        rw [Nat.cast_add_one, mul_add_one]
    _ < Ordinal.omega0 * Ordinal.omega0 :=
        mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (k + 1)) Ordinal.omega0_pos
    _ = Ordinal.omega0 ^ 2 := (sq _).symm

/-- Every finite multiple `Ordinal.omega0 * k` (`k : ℕ`) lies strictly below
`Ordinal.omega0 ^ 2`. -/
theorem omega0_mul_lt_omega0_sq (k : ℕ) :
    (Ordinal.omega0 : Ordinal.{0}) * k < Ordinal.omega0 ^ 2 := by
  simpa using omega0_mul_add_lt_omega0_sq k 0

/-- Every finite multiple `Ordinal.omega0 * k` (`k : ℕ`) is bounded above by
`Ordinal.omega0 ^ 2`. -/
theorem omega0_mul_le_omega0_sq (k : ℕ) :
    (Ordinal.omega0 : Ordinal.{0}) * k ≤ Ordinal.omega0 ^ 2 :=
  (omega0_mul_lt_omega0_sq k).le

/-- Every finite ordinal `(n : Ordinal.{0})` lies strictly below `Ordinal.omega0 ^ 2`. -/
theorem natCast_lt_omega0_sq (n : ℕ) : (n : Ordinal.{0}) < Ordinal.omega0 ^ 2 := by
  simpa using omega0_mul_add_lt_omega0_sq 0 n

/-- `Ordinal.omega0` lies strictly below `Ordinal.omega0 ^ 2`. -/
theorem omega0_lt_omega0_sq : (Ordinal.omega0 : Ordinal.{0}) < Ordinal.omega0 ^ 2 := by
  simpa using omega0_mul_lt_omega0_sq 1

/-- Every ordinal `Ordinal.omega0 + n` (`n : ℕ`) lies strictly below `Ordinal.omega0 ^ 2`. -/
theorem omega0_add_natCast_lt_omega0_sq (n : ℕ) :
    (Ordinal.omega0 : Ordinal.{0}) + n < Ordinal.omega0 ^ 2 := by
  simpa using omega0_mul_add_lt_omega0_sq 1 n

/-- Ordinals below `Ordinal.omega0 ^ 2` are closed under `+ 1`. -/
theorem add_one_lt_omega0_sq {α : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2) :
    α + 1 < Ordinal.omega0 ^ 2 := by
  rw [← Order.succ_eq_add_one]
  exact isSuccLimit_omega0_sq.succ_lt hα

/-- Exact block index of `Ordinal.omega0 * k + n`. -/
@[simp, grind =]
theorem omegaSqBlock_omega0_mul_add (k n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k + n < Ordinal.omega0 ^ 2) :
    omegaSqBlock (Ordinal.omega0 * k + n) h = k := by
  rw [← Nat.cast_inj (R := Ordinal.{0}), natCast_omegaSqBlock,
    Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero]

/-- Exact intra-block offset of `Ordinal.omega0 * k + n`. -/
@[simp, grind =]
theorem omegaSqOffset_omega0_mul_add (k n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k + n < Ordinal.omega0 ^ 2) :
    omegaSqOffset (Ordinal.omega0 * k + n) h = n := by
  rw [← Nat.cast_inj (R := Ordinal.{0}), natCast_omegaSqOffset, Ordinal.mul_add_mod_self,
    Ordinal.natCast_mod_omega0]

@[simp, grind =] theorem omegaSqBlock_zero (h : (0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqBlock 0 h = 0 := by
  simpa using omegaSqBlock_omega0_mul_add 0 0 (omega0_mul_add_lt_omega0_sq 0 0)

@[simp, grind =] theorem omegaSqOffset_zero (h : (0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqOffset 0 h = 0 := by
  simpa using omegaSqOffset_omega0_mul_add 0 0 (omega0_mul_add_lt_omega0_sq 0 0)

@[simp, grind =] theorem omegaSqBlock_natCast (n : ℕ) (h : (n : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqBlock (n : Ordinal.{0}) h = 0 := by
  simpa using omegaSqBlock_omega0_mul_add 0 n (omega0_mul_add_lt_omega0_sq 0 n)

@[simp, grind =]
theorem omegaSqOffset_natCast (n : ℕ) (h : (n : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqOffset (n : Ordinal.{0}) h = n := by
  simpa using omegaSqOffset_omega0_mul_add 0 n (omega0_mul_add_lt_omega0_sq 0 n)

@[simp, grind =] theorem omegaSqBlock_omega0_mul (k : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k < Ordinal.omega0 ^ 2) :
    omegaSqBlock (Ordinal.omega0 * k) h = k := by
  simpa using omegaSqBlock_omega0_mul_add k 0 (omega0_mul_add_lt_omega0_sq k 0)

@[simp, grind =] theorem omegaSqOffset_omega0_mul (k : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k < Ordinal.omega0 ^ 2) :
    omegaSqOffset (Ordinal.omega0 * k) h = 0 := by
  simpa using omegaSqOffset_omega0_mul_add k 0 (omega0_mul_add_lt_omega0_sq k 0)

@[simp, grind =] theorem omegaSqBlock_omega0
    (h : (Ordinal.omega0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqBlock Ordinal.omega0 h = 1 := by
  simpa using omegaSqBlock_omega0_mul 1 (omega0_mul_lt_omega0_sq 1)

@[simp, grind =] theorem omegaSqOffset_omega0
    (h : (Ordinal.omega0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqOffset Ordinal.omega0 h = 0 := by
  simpa using omegaSqOffset_omega0_mul 1 (omega0_mul_lt_omega0_sq 1)

@[simp, grind =] theorem omegaSqBlock_omega0_add_natCast (n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) + n < Ordinal.omega0 ^ 2) :
    omegaSqBlock (Ordinal.omega0 + n) h = 1 := by
  simpa using omegaSqBlock_omega0_mul_add 1 n (omega0_mul_add_lt_omega0_sq 1 n)

@[simp, grind =] theorem omegaSqOffset_omega0_add_natCast (n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) + n < Ordinal.omega0 ^ 2) :
    omegaSqOffset (Ordinal.omega0 + n) h = n := by
  simpa using omegaSqOffset_omega0_mul_add 1 n (omega0_mul_add_lt_omega0_sq 1 n)

/-- Adding `1` to `α` (`α + 1 < Ordinal.omega0 ^ 2`) preserves the $\omega$-block index. -/
theorem omegaSqBlock_add_one {α : Ordinal.{0}} (hα1 : α + 1 < Ordinal.omega0 ^ 2) :
    omegaSqBlock (α + 1) hα1 =
      omegaSqBlock α ((Order.lt_add_one_iff.mpr le_rfl).trans hα1) := by
  let hα : α < Ordinal.omega0 ^ 2 := (Order.lt_add_one_iff.mpr le_rfl).trans hα1
  have heq : α + 1 =
      Ordinal.omega0 * omegaSqBlock α hα + ((omegaSqOffset α hα + 1 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_add_one, ← add_assoc, omega0_mul_omegaSqBlock_add_omegaSqOffset]
  rw [omegaSqBlock_congr heq hα1 (omega0_mul_add_lt_omega0_sq _ _), omegaSqBlock_omega0_mul_add]

/-- Adding `1` to `α` (`α + 1 < Ordinal.omega0 ^ 2`) increments the intra-block offset by `1`. -/
theorem omegaSqOffset_add_one {α : Ordinal.{0}} (hα1 : α + 1 < Ordinal.omega0 ^ 2) :
    omegaSqOffset (α + 1) hα1 =
      omegaSqOffset α ((Order.lt_add_one_iff.mpr le_rfl).trans hα1) + 1 := by
  let hα : α < Ordinal.omega0 ^ 2 := (Order.lt_add_one_iff.mpr le_rfl).trans hα1
  have heq : α + 1 =
      Ordinal.omega0 * omegaSqBlock α hα + ((omegaSqOffset α hα + 1 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_add_one, ← add_assoc, omega0_mul_omegaSqBlock_add_omegaSqOffset]
  rw [omegaSqOffset_congr heq hα1 (omega0_mul_add_lt_omega0_sq _ _), omegaSqOffset_omega0_mul_add]

/-- An ordinal `α < Ordinal.omega0 ^ 2` lies strictly below the block boundary
`Ordinal.omega0 * m` if and only if its block index satisfies `omegaSqBlock α hα < m`. -/
theorem lt_omega0_mul_iff_omegaSqBlock_lt {α : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    {m : ℕ} :
    α < Ordinal.omega0 * m ↔ omegaSqBlock α hα < m := by
  rw [Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero, ← natCast_omegaSqBlock α hα, Nat.cast_lt]

private lemma omega0_mul_add_lt_of_lt_or_eq_lt {k₁ n₁ k₂ n₂ : ℕ}
    (h : k₁ < k₂ ∨ k₁ = k₂ ∧ n₁ < n₂) :
    (Ordinal.omega0 : Ordinal.{0}) * k₁ + n₁ < Ordinal.omega0 * k₂ + n₂ := by
  rcases h with hk | ⟨rfl, hn⟩
  · calc (Ordinal.omega0 : Ordinal.{0}) * k₁ + n₁
        < Ordinal.omega0 * k₁ + Ordinal.omega0 :=
          (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n₁)
      _ = Ordinal.omega0 * ((k₁ + 1 : ℕ) : Ordinal.{0}) := by
          rw [Nat.cast_add_one, mul_add_one]
      _ ≤ Ordinal.omega0 * k₂ :=
          mul_le_mul_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)) _
      _ ≤ Ordinal.omega0 * k₂ + n₂ := le_self_add
  · exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hn)

/-- Lexicographic order characterization below `Ordinal.omega0 ^ 2` in terms of `omegaSqBlock`
and `omegaSqOffset`. -/
theorem lt_iff_omegaSqBlock_lt_or_omegaSqOffset_lt {α β : Ordinal.{0}}
    (hα : α < Ordinal.omega0 ^ 2) (hβ : β < Ordinal.omega0 ^ 2) :
    α < β ↔
      omegaSqBlock α hα < omegaSqBlock β hβ ∨
        omegaSqBlock α hα = omegaSqBlock β hβ ∧ omegaSqOffset α hα < omegaSqOffset β hβ := by
  refine ⟨fun hlt ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy (omegaSqBlock α hα) (omegaSqBlock β hβ) with hk | heq | hk
    · exact Or.inl hk
    · refine Or.inr ⟨heq, ?_⟩
      rw [← omega0_mul_omegaSqBlock_add_omegaSqOffset α hα,
        ← omega0_mul_omegaSqBlock_add_omegaSqOffset β hβ, heq] at hlt
      exact Nat.cast_lt.mp ((add_lt_add_iff_left _).mp hlt)
    · exfalso
      have hβα : β < α := by
        rw [← omega0_mul_omegaSqBlock_add_omegaSqOffset α hα,
          ← omega0_mul_omegaSqBlock_add_omegaSqOffset β hβ]
        exact omega0_mul_add_lt_of_lt_or_eq_lt (Or.inl hk)
      exact hlt.not_gt hβα
  · rw [← omega0_mul_omegaSqBlock_add_omegaSqOffset α hα,
      ← omega0_mul_omegaSqBlock_add_omegaSqOffset β hβ]
    exact omega0_mul_add_lt_of_lt_or_eq_lt h

/-- Stage trichotomy below `Ordinal.omega0 ^ 2`: every `α < Ordinal.omega0 ^ 2` is either `0`,
a nonzero limit block boundary `Ordinal.omega0 * k` with `1 ≤ k`, or a successor stage
`Ordinal.omega0 * k + (n + 1)`. -/
theorem eq_zero_or_eq_omega0_mul_or_eq_omega0_mul_add_succ {α : Ordinal.{0}}
    (hα : α < Ordinal.omega0 ^ 2) :
    α = 0 ∨ (∃ k : ℕ, 1 ≤ k ∧ α = Ordinal.omega0 * k) ∨
      ∃ k n : ℕ, α = Ordinal.omega0 * k + (n + 1) := by
  have hdecomp := (omega0_mul_omegaSqBlock_add_omegaSqOffset α hα).symm
  rcases ho : omegaSqOffset α hα with _ | n
  · rw [ho, Nat.cast_zero, add_zero] at hdecomp
    rcases hb : omegaSqBlock α hα with _ | k
    · rw [hb, Nat.cast_zero, mul_zero] at hdecomp
      exact Or.inl hdecomp
    · rw [hb] at hdecomp
      exact Or.inr (Or.inl ⟨k + 1, Nat.succ_pos k, hdecomp⟩)
  · rw [ho, Nat.cast_add_one] at hdecomp
    exact Or.inr (Or.inr ⟨omegaSqBlock α hα, n, hdecomp⟩)

/-! ### Transfinite jump sets $0^{(\alpha)}$ and degrees $\mathbf{j}_\alpha$ below $\omega^2$ -/

/-- Canonical representative set $0^{(\omega \cdot k + n)}$ for the $n$-th finite jump inside the
$k$-th $\omega$-block, defined as `Set.jump^[n] (Set.omegaJump^[k] ∅)`. -/
def omegaBlockJumpSet (k n : ℕ) : Set ℕ :=
  Set.jump^[n] (Set.omegaJump^[k] ∅)

/-- Definitional unfolding of `omegaBlockJumpSet`. -/
theorem omegaBlockJumpSet_def (k n : ℕ) :
    omegaBlockJumpSet k n = Set.jump^[n] (Set.omegaJump^[k] ∅) := rfl

@[simp, grind =]
theorem omegaBlockJumpSet_zero_right (k : ℕ) :
    omegaBlockJumpSet k 0 = Set.omegaJump^[k] ∅ := rfl

@[simp, grind =]
theorem omegaBlockJumpSet_succ_right (k n : ℕ) :
    omegaBlockJumpSet k (n + 1) = (omegaBlockJumpSet k n).jump :=
  Function.iterate_succ_apply' Set.jump n (Set.omegaJump^[k] ∅)

/-- At the boundary of block `k + 1`, `omegaBlockJumpSet (k + 1) 0` is the uniform countable join
of the preceding block `n ↦ omegaBlockJumpSet k n`. -/
theorem omegaBlockJumpSet_succ_left_zero (k : ℕ) :
    omegaBlockJumpSet (k + 1) 0 = Set.uniformJoin fun n : ℕ ↦ omegaBlockJumpSet k n := by
  rw [omegaBlockJumpSet_zero_right, Function.iterate_succ_apply', Set.omegaJump_def]
  rfl

/-- Canonical transfinite jump set $0^{(\alpha)}$ for $\alpha < \omega^2$, defined from the
canonical decomposition $\alpha = \omega \cdot k + n$. -/
noncomputable def omegaSqJumpSet (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) : Set ℕ :=
  omegaBlockJumpSet (omegaSqBlock α hα) (omegaSqOffset α hα)

/-- Definitional unfolding of `omegaSqJumpSet`. -/
theorem omegaSqJumpSet_def (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet α hα =
      omegaBlockJumpSet (omegaSqBlock α hα) (omegaSqOffset α hα) := rfl

/-- Transfinite Turing jump degree $\mathbf{j}_\alpha = \mathbf{0}^{(\alpha)}$ in
`TuringDegree.Total` for $\alpha < \omega^2$. -/
noncomputable def omegaSqJump (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    TuringDegree.Total :=
  TuringDegree.Total.ofSet (omegaSqJumpSet α hα)

/-- Definitional unfolding of `omegaSqJump`. -/
theorem omegaSqJump_def (α : Ordinal.{0}) (hα : α < Ordinal.omega0 ^ 2) :
    omegaSqJump α hα = TuringDegree.Total.ofSet (omegaSqJumpSet α hα) := rfl

/-- Congruence and proof irrelevance for `omegaSqJumpSet`. -/
theorem omegaSqJumpSet_congr {α β : Ordinal.{0}} (h : α = β) (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) : omegaSqJumpSet α hα = omegaSqJumpSet β hβ := by
  subst h
  rfl

/-- Congruence and proof irrelevance for `omegaSqJump`. -/
theorem omegaSqJump_congr {α β : Ordinal.{0}} (h : α = β) (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) : omegaSqJump α hα = omegaSqJump β hβ := by
  subst h
  rfl

/-- Exact evaluation of `omegaSqJumpSet` at `Ordinal.omega0 * k + n`. -/
@[simp, grind =]
theorem omegaSqJumpSet_omega0_mul_add (k n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k + n < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet (Ordinal.omega0 * k + n) h = Set.jump^[n] (Set.omegaJump^[k] ∅) := by
  simp [omegaSqJumpSet_def, omegaBlockJumpSet_def]

/-- Exact evaluation of `omegaSqJump` at `Ordinal.omega0 * k + n`. -/
@[simp, grind =]
theorem omegaSqJump_omega0_mul_add (k n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k + n < Ordinal.omega0 ^ 2) :
    omegaSqJump (Ordinal.omega0 * k + n) h =
      TuringDegree.Total.jump^[n] (TuringDegree.Total.ofSet (Set.omegaJump^[k] ∅)) := by
  rw [omegaSqJump_def, omegaSqJumpSet_omega0_mul_add, TuringDegree.Total.iterate_jump_ofSet]

@[simp, grind =] theorem omegaSqJumpSet_zero (h : (0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet 0 h = ∅ := by
  simp [omegaSqJumpSet_def, omegaBlockJumpSet_def]

@[simp, grind =] theorem omegaSqJump_zero (h : (0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqJump 0 h = ⊥ := by
  rw [omegaSqJump_def, omegaSqJumpSet_zero, ofSet_empty]

@[simp, grind =] theorem omegaSqJumpSet_natCast (n : ℕ)
    (h : (n : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet (n : Ordinal.{0}) h = Set.jump^[n] ∅ := by
  simp [omegaSqJumpSet_def, omegaBlockJumpSet_def]

@[simp, grind =] theorem omegaSqJump_natCast (n : ℕ) (h : (n : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqJump (n : Ordinal.{0}) h = TuringDegree.Total.jump^[n] ⊥ := by
  rw [omegaSqJump_def, omegaSqJumpSet_natCast, ← iterate_jump_ofSet, ofSet_empty]

@[simp, grind =] theorem omegaSqJumpSet_omega0
    (h : (Ordinal.omega0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet Ordinal.omega0 h = (∅ : Set ℕ).omegaJump := by
  simp [omegaSqJumpSet_def, omegaBlockJumpSet_def]

@[simp, grind =] theorem omegaSqJump_omega0
    (h : (Ordinal.omega0 : Ordinal.{0}) < Ordinal.omega0 ^ 2) :
    omegaSqJump Ordinal.omega0 h = TuringDegree.Total.omegaJumpZero := by
  rw [omegaSqJump_def, omegaSqJumpSet_omega0, omegaJumpZero_def]

@[simp, grind =] theorem omegaSqJumpSet_omega0_add_natCast (n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) + n < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet (Ordinal.omega0 + n) h = Set.jump^[n] (∅ : Set ℕ).omegaJump := by
  simp [omegaSqJumpSet_def, omegaBlockJumpSet_def]

@[simp, grind =] theorem omegaSqJump_omega0_add_natCast (n : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) + n < Ordinal.omega0 ^ 2) :
    omegaSqJump (Ordinal.omega0 + n) h =
      TuringDegree.Total.jump^[n] TuringDegree.Total.omegaJumpZero := by
  rw [omegaSqJump_def, omegaSqJumpSet_omega0_add_natCast, ← iterate_jump_ofSet, omegaJumpZero_def]

@[simp, grind =] theorem omegaSqJumpSet_omega0_mul (k : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet (Ordinal.omega0 * k) h = Set.omegaJump^[k] ∅ := by
  simp [omegaSqJumpSet_def, omegaBlockJumpSet_def]

@[simp, grind =] theorem omegaSqJump_omega0_mul (k : ℕ)
    (h : (Ordinal.omega0 : Ordinal.{0}) * k < Ordinal.omega0 ^ 2) :
    omegaSqJump (Ordinal.omega0 * k) h = TuringDegree.Total.ofSet (Set.omegaJump^[k] ∅) := by
  rw [omegaSqJump_def, omegaSqJumpSet_omega0_mul]

/-- Set-level successor identity $0^{(\alpha + 1)} = (0^{(\alpha)})'$ below $\omega^2$. -/
theorem omegaSqJumpSet_add_one {α : Ordinal.{0}} (hα1 : α + 1 < Ordinal.omega0 ^ 2) :
    omegaSqJumpSet (α + 1) hα1 =
      (omegaSqJumpSet α ((Order.lt_add_one_iff.mpr le_rfl).trans hα1)).jump := by
  rw [omegaSqJumpSet_def, omegaSqBlock_add_one hα1, omegaSqOffset_add_one hα1,
    omegaBlockJumpSet_succ_right, ← omegaSqJumpSet_def]

/-- Successor jump identity $\mathbf{j}_{\alpha + 1} = \mathbf{j}_\alpha'$ below $\omega^2$. -/
theorem omegaSqJump_add_one {α : Ordinal.{0}} (hα1 : α + 1 < Ordinal.omega0 ^ 2) :
    omegaSqJump (α + 1) hα1 =
      (omegaSqJump α ((Order.lt_add_one_iff.mpr le_rfl).trans hα1)).jump := by
  rw [omegaSqJump_def, omegaSqJumpSet_add_one hα1, ← jump_ofSet, ← omegaSqJump_def]

/-- Block-boundary uniform join identity $0^{(\omega k)} = \bigoplus_{n < \omega}
0^{(\omega (k - 1) + n)}$ for every integer $k \ge 1$. -/
theorem omegaSqJumpSet_omega0_mul_eq_uniformJoin {k : ℕ} (hk : 1 ≤ k) :
    omegaSqJumpSet (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) =
      Set.uniformJoin fun n : ℕ ↦
        omegaSqJumpSet (Ordinal.omega0 * (k - 1 : ℕ) + n)
          (omega0_mul_add_lt_omega0_sq (k - 1) n) := by
  rw [omegaSqJumpSet_omega0_mul]
  conv_lhs => rw [← Nat.sub_add_cancel hk]
  rw [← omegaBlockJumpSet_zero_right, omegaBlockJumpSet_succ_left_zero]
  congr 1 with n
  rw [omegaSqJumpSet_omega0_mul_add, omegaBlockJumpSet_def]

private lemma strictMono_ofSet_iterate_omegaJump :
    StrictMono fun k : ℕ ↦ TuringDegree.Total.ofSet (Set.omegaJump^[k] ∅) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [Function.iterate_succ_apply']
    simpa only [Function.iterate_zero_apply] using
      ofSet_iterate_jump_lt_ofSet_omegaJump (Set.omegaJump^[k] ∅) 0

/-- Strict monotonicity of the transfinite jump hierarchy $\alpha \mapsto \mathbf{j}_\alpha$
across all ordinals below $\omega^2$. -/
theorem omegaSqJump_lt_of_lt {α β : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) (h : α < β) :
    omegaSqJump α hα < omegaSqJump β hβ := by
  have hα_eq := omega0_mul_omegaSqBlock_add_omegaSqOffset α hα
  have hβ_eq := omega0_mul_omegaSqBlock_add_omegaSqOffset β hβ
  rw [omegaSqJump_congr hα_eq.symm hα (omega0_mul_add_lt_omega0_sq _ _),
    omegaSqJump_congr hβ_eq.symm hβ (omega0_mul_add_lt_omega0_sq _ _),
    omegaSqJump_omega0_mul_add, omegaSqJump_omega0_mul_add]
  rcases (lt_iff_omegaSqBlock_lt_or_omegaSqOffset_lt hα hβ).mp h with hk | ⟨heq, hn⟩
  · calc TuringDegree.Total.jump^[omegaSqOffset α hα]
            (ofSet (Set.omegaJump^[omegaSqBlock α hα] ∅))
        < ofSet (Set.omegaJump^[omegaSqBlock α hα + 1] ∅) := by
          rw [Function.iterate_succ_apply']
          exact ofSet_iterate_jump_lt_ofSet_omegaJump _ _
      _ ≤ ofSet (Set.omegaJump^[omegaSqBlock β hβ] ∅) :=
          strictMono_ofSet_iterate_omegaJump.monotone (Nat.succ_le_of_lt hk)
      _ ≤ TuringDegree.Total.jump^[omegaSqOffset β hβ]
            (ofSet (Set.omegaJump^[omegaSqBlock β hβ] ∅)) := by
          simpa only [Function.iterate_zero_apply] using
            (strictMono_iterate_jump _).monotone (Nat.zero_le _)
  · rw [heq]
    exact strictMono_iterate_jump _ hn

/-- Monotonicity of $\alpha \mapsto \mathbf{j}_\alpha$ below $\omega^2$. -/
theorem omegaSqJump_le_of_le {α β : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) (h : α ≤ β) :
    omegaSqJump α hα ≤ omegaSqJump β hβ := by
  rcases h.lt_or_eq with hlt | rfl
  · exact (omegaSqJump_lt_of_lt hα hβ hlt).le
  · exact le_rfl

@[simp, grind =]
theorem omegaSqJump_le_iff {α β : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) :
    omegaSqJump α hα ≤ omegaSqJump β hβ ↔ α ≤ β := by
  refine ⟨fun hle ↦ ?_, omegaSqJump_le_of_le hα hβ⟩
  by_contra! hlt
  exact (omegaSqJump_lt_of_lt hβ hα hlt).not_ge hle

@[simp, grind =]
theorem omegaSqJump_lt_iff {α β : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) :
    omegaSqJump α hα < omegaSqJump β hβ ↔ α < β := by
  rw [lt_iff_le_not_ge, omegaSqJump_le_iff, omegaSqJump_le_iff, ← lt_iff_le_not_ge]

@[simp, grind =]
theorem omegaSqJump_eq_iff {α β : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    (hβ : β < Ordinal.omega0 ^ 2) :
    omegaSqJump α hα = omegaSqJump β hβ ↔ α = β := by
  rw [le_antisymm_iff, omegaSqJump_le_iff, omegaSqJump_le_iff, ← le_antisymm_iff]

/-- Within any $\omega$-block `k`, the sequence `n ↦ omegaSqJump (Ordinal.omega0 * k + n) _` is
strictly increasing. -/
theorem strictMono_omegaSqJump_omega0_mul_add (k : ℕ) :
    StrictMono fun n : ℕ ↦
      omegaSqJump (Ordinal.omega0 * k + n) (omega0_mul_add_lt_omega0_sq k n) :=
  fun _ _ hmn ↦
    omegaSqJump_lt_of_lt _ _ ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hmn))

/-! ### Initial-segment ideals $A_o$ and limit uniformization gates $U_{\omega k}$ -/

/-- The initial-segment Turing ideal $A_o = \bigcup_{\beta < o} {\downarrow}\mathbf{j}_\beta$
in `Order.Ideal TuringDegree.Total` for $0 < o \le \omega^2$. -/
noncomputable def initialJumpIdeal (o : Ordinal.{0}) (hpos : 0 < o)
    (ho : o ≤ Ordinal.omega0 ^ 2) : Order.Ideal TuringDegree.Total where
  carrier := ⋃ (β : Ordinal.{0}) (hβ : β < o), Set.Iic (omegaSqJump β (hβ.trans_le ho))
  lower' := fun {_ _} hab hb ↦ by
    obtain ⟨β, hβ, hbβ⟩ := Set.mem_iUnion₂.mp hb
    exact Set.mem_iUnion₂.mpr ⟨β, hβ, hab.trans (Set.mem_Iic.mp hbβ)⟩
  nonempty' := ⟨⊥, Set.mem_iUnion₂.mpr ⟨0, hpos, Set.mem_Iic.mpr bot_le⟩⟩
  directed' := fun x₁ hx₁ x₂ hx₂ ↦ by
    obtain ⟨β₁, hβ₁, hx₁β⟩ := Set.mem_iUnion₂.mp hx₁
    obtain ⟨β₂, hβ₂, hx₂β⟩ := Set.mem_iUnion₂.mp hx₂
    have hmax : max β₁ β₂ < o := max_lt hβ₁ hβ₂
    refine ⟨omegaSqJump (max β₁ β₂) (hmax.trans_le ho),
      Set.mem_iUnion₂.mpr ⟨max β₁ β₂, hmax, Set.mem_Iic.mpr le_rfl⟩, ?_, ?_⟩
    · exact (Set.mem_Iic.mp hx₁β).trans (omegaSqJump_le_of_le _ _ (le_max_left β₁ β₂))
    · exact (Set.mem_Iic.mp hx₂β).trans (omegaSqJump_le_of_le _ _ (le_max_right β₁ β₂))

/-- Underlying carrier set of `initialJumpIdeal` as the union of principal lower cones
$\bigcup_{\beta < o} {\downarrow}\mathbf{j}_\beta$. -/
theorem coe_initialJumpIdeal (o : Ordinal.{0}) (hpos : 0 < o) (ho : o ≤ Ordinal.omega0 ^ 2) :
    ((initialJumpIdeal o hpos ho : Order.Ideal TuringDegree.Total) : Set TuringDegree.Total) =
      ⋃ (β : Ordinal.{0}) (hβ : β < o), Set.Iic (omegaSqJump β (hβ.trans_le ho)) := rfl

/-- Membership criterion for `initialJumpIdeal`. -/
@[simp, grind =]
theorem mem_initialJumpIdeal_iff {o : Ordinal.{0}} (hpos : 0 < o) (ho : o ≤ Ordinal.omega0 ^ 2)
    {d : TuringDegree.Total} :
    d ∈ initialJumpIdeal o hpos ho ↔
      ∃ (β : Ordinal.{0}) (hβ : β < o), d ≤ omegaSqJump β (hβ.trans_le ho) := by
  simp only [← SetLike.mem_coe, coe_initialJumpIdeal, Set.mem_iUnion, Set.mem_Iic]

/-- Suprema representation of `initialJumpIdeal` in `Order.Ideal TuringDegree.Total`. -/
theorem initialJumpIdeal_def (o : Ordinal.{0}) (hpos : 0 < o) (ho : o ≤ Ordinal.omega0 ^ 2) :
    initialJumpIdeal o hpos ho =
      ⨆ β : Set.Iio o, Order.Ideal.principal (omegaSqJump β.1 (β.2.trans_le ho)) := by
  refine le_antisymm (fun d hd ↦ ?_) (iSup_le fun β ↦ ?_)
  · obtain ⟨β, hβ, hdβ⟩ := (mem_initialJumpIdeal_iff hpos ho).mp hd
    exact le_iSup (fun γ : Set.Iio o ↦ Order.Ideal.principal (omegaSqJump γ.1 (γ.2.trans_le ho)))
      ⟨β, hβ⟩ (Order.Ideal.mem_principal.mpr hdβ)
  · rw [Order.Ideal.principal_le_iff, mem_initialJumpIdeal_iff]
    exact ⟨β.1, β.2, le_rfl⟩

/-- Congruence and proof irrelevance for `initialJumpIdeal`. -/
theorem initialJumpIdeal_congr {o₁ o₂ : Ordinal.{0}} (h : o₁ = o₂) (hp₁ : 0 < o₁)
    (h₁ : o₁ ≤ Ordinal.omega0 ^ 2) (hp₂ : 0 < o₂) (h₂ : o₂ ≤ Ordinal.omega0 ^ 2) :
    initialJumpIdeal o₁ hp₁ h₁ = initialJumpIdeal o₂ hp₂ h₂ := by
  subst h
  rfl

/-- At `Ordinal.omega0`, the initial-segment ideal $A_\omega$ coincides with the arithmetical
ideal `TuringDegree.Total.arithmeticalIdeal ∅`. -/
theorem initialJumpIdeal_omega0 (hpos : (0 : Ordinal.{0}) < Ordinal.omega0)
    (ho : (Ordinal.omega0 : Ordinal.{0}) ≤ Ordinal.omega0 ^ 2) :
    initialJumpIdeal Ordinal.omega0 hpos ho = arithmeticalIdeal ∅ := by
  refine SetLike.ext fun d ↦ ?_
  rw [mem_initialJumpIdeal_iff, mem_arithmeticalIdeal_iff, ← isArithmetical_def,
    isArithmetical_iff_exists_le_iterate_jump_bot]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨n, Ordinal.natCast_lt_omega0 n, by simpa using hn⟩⟩
  rintro ⟨β, hβ, hd⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  exact ⟨n, by simpa using hd⟩

/-- A jump degree $\mathbf{j}_\alpha$ belongs to $A_o$ if and only if $\alpha < o$. -/
theorem omegaSqJump_mem_initialJumpIdeal_iff {α o : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    (hpos : 0 < o) (ho : o ≤ Ordinal.omega0 ^ 2) :
    omegaSqJump α hα ∈ initialJumpIdeal o hpos ho ↔ α < o := by
  rw [mem_initialJumpIdeal_iff]
  refine ⟨?_, fun hlt ↦ ⟨α, hlt, le_rfl⟩⟩
  rintro ⟨β, hβ, hle⟩
  exact ((omegaSqJump_le_iff hα _).mp hle).trans_lt hβ

/-- The limit degree $\mathbf{j}_o$ never belongs to its preceding initial-segment ideal $A_o$. -/
theorem omegaSqJump_notMem_initialJumpIdeal {o : Ordinal.{0}} (hpos : 0 < o)
    (ho : o < Ordinal.omega0 ^ 2) :
    omegaSqJump o ho ∉ initialJumpIdeal o hpos ho.le := by
  rw [omegaSqJump_mem_initialJumpIdeal_iff ho hpos ho.le]
  exact lt_irrefl o

/-- Every member of $A_o$ ($0 < o < \omega^2$) lies strictly below $\mathbf{j}_o$. -/
theorem lt_omegaSqJump_of_mem_initialJumpIdeal {o : Ordinal.{0}} (hpos : 0 < o)
    (ho : o < Ordinal.omega0 ^ 2) {d : TuringDegree.Total}
    (hd : d ∈ initialJumpIdeal o hpos ho.le) :
    d < omegaSqJump o ho := by
  obtain ⟨β, hβ, hdβ⟩ := (mem_initialJumpIdeal_iff hpos ho.le).mp hd
  exact hdβ.trans_lt (omegaSqJump_lt_of_lt _ ho hβ)

/-- Every member of $A_o$ ($0 < o < \omega^2$) is bounded above by $\mathbf{j}_o$. -/
theorem le_omegaSqJump_of_mem_initialJumpIdeal {o : Ordinal.{0}} (hpos : 0 < o)
    (ho : o < Ordinal.omega0 ^ 2) {d : TuringDegree.Total}
    (hd : d ∈ initialJumpIdeal o hpos ho.le) :
    d ≤ omegaSqJump o ho :=
  (lt_omegaSqJump_of_mem_initialJumpIdeal hpos ho hd).le

@[simp, grind =]
theorem initialJumpIdeal_le_iff {o₁ o₂ : Ordinal.{0}} (hp₁ : 0 < o₁)
    (h₁ : o₁ ≤ Ordinal.omega0 ^ 2) (hp₂ : 0 < o₂) (h₂ : o₂ ≤ Ordinal.omega0 ^ 2) :
    initialJumpIdeal o₁ hp₁ h₁ ≤ initialJumpIdeal o₂ hp₂ h₂ ↔ o₁ ≤ o₂ := by
  refine ⟨fun hle ↦ ?_, fun ho d hd ↦ ?_⟩
  · by_contra! hlt
    have ho₂ : o₂ < Ordinal.omega0 ^ 2 := hlt.trans_le h₁
    have hmem₁ : omegaSqJump o₂ ho₂ ∈ initialJumpIdeal o₁ hp₁ h₁ :=
      (omegaSqJump_mem_initialJumpIdeal_iff ho₂ hp₁ h₁).mpr hlt
    exact omegaSqJump_notMem_initialJumpIdeal hp₂ ho₂ (hle hmem₁)
  · obtain ⟨β, hβ, hdβ⟩ := (mem_initialJumpIdeal_iff hp₁ h₁).mp hd
    exact (mem_initialJumpIdeal_iff hp₂ h₂).mpr ⟨β, hβ.trans_le ho, hdβ⟩

@[simp, grind =]
theorem initialJumpIdeal_lt_iff {o₁ o₂ : Ordinal.{0}} (hp₁ : 0 < o₁)
    (h₁ : o₁ ≤ Ordinal.omega0 ^ 2) (hp₂ : 0 < o₂) (h₂ : o₂ ≤ Ordinal.omega0 ^ 2) :
    initialJumpIdeal o₁ hp₁ h₁ < initialJumpIdeal o₂ hp₂ h₂ ↔ o₁ < o₂ := by
  rw [lt_iff_le_not_ge, initialJumpIdeal_le_iff, initialJumpIdeal_le_iff, ← lt_iff_le_not_ge]

@[simp, grind =]
theorem initialJumpIdeal_eq_iff {o₁ o₂ : Ordinal.{0}} (hp₁ : 0 < o₁)
    (h₁ : o₁ ≤ Ordinal.omega0 ^ 2) (hp₂ : 0 < o₂) (h₂ : o₂ ≤ Ordinal.omega0 ^ 2) :
    initialJumpIdeal o₁ hp₁ h₁ = initialJumpIdeal o₂ hp₂ h₂ ↔ o₁ = o₂ := by
  rw [le_antisymm_iff, initialJumpIdeal_le_iff, initialJumpIdeal_le_iff, ← le_antisymm_iff]

/-- At any successor limit ordinal $o \le \omega^2$, the initial-segment ideal $A_o$ is closed
under `TuringDegree.Total.jump`. -/
theorem jump_mem_initialJumpIdeal_of_isSuccLimit {o : Ordinal.{0}} (hpos : 0 < o)
    (ho : o ≤ Ordinal.omega0 ^ 2) (hlim : Order.IsSuccLimit o) {d : TuringDegree.Total}
    (hd : d ∈ initialJumpIdeal o hpos ho) :
    d.jump ∈ initialJumpIdeal o hpos ho := by
  obtain ⟨β, hβ, hdβ⟩ := (mem_initialJumpIdeal_iff hpos ho).mp hd
  have hβ1_o : β + 1 < o := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hβ
  refine (mem_initialJumpIdeal_iff hpos ho).mpr ⟨β + 1, hβ1_o, ?_⟩
  rw [omegaSqJump_add_one (hβ1_o.trans_le ho)]
  exact jump_mono hdβ

private lemma ordinal_add_natCast_mono {a b : Ordinal.{0}} (hab : a ≤ b) (n : ℕ) :
    a + n ≤ b + n := by
  induction n with
  | zero => simpa using hab
  | succ m ih =>
    simp only [Nat.cast_add_one, ← add_assoc]
    rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]
    exact Order.succ_le_succ ih

/-- Cofinal single-block representation of $A_{\omega k}$ ($k \ge 1$) as the countable supremum
$\bigsqcup_{n \in \mathbb{N}} {\downarrow}\mathbf{j}_{\omega(k - 1) + n}$. -/
theorem initialJumpIdeal_omega0_mul_eq_iSup {k : ℕ} (hk : 1 ≤ k) :
    initialJumpIdeal (Ordinal.omega0 * k)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
        (omega0_mul_le_omega0_sq k) =
      ⨆ n : ℕ,
        Order.Ideal.principal
          (omegaSqJump (Ordinal.omega0 * (k - 1 : ℕ) + n)
            (omega0_mul_add_lt_omega0_sq (k - 1) n)) := by
  refine le_antisymm (fun d hd ↦ ?_) (iSup_le fun n ↦ ?_)
  · obtain ⟨β, hβ, hdβ⟩ := (mem_initialJumpIdeal_iff _ _).mp hd
    have hβ_sq : β < Ordinal.omega0 ^ 2 := hβ.trans (omega0_mul_lt_omega0_sq k)
    have hblk : omegaSqBlock β hβ_sq ≤ k - 1 :=
      Nat.le_sub_one_of_lt ((lt_omega0_mul_iff_omegaSqBlock_lt hβ_sq).mp hβ)
    let m : ℕ := omegaSqOffset β hβ_sq
    have hβ_le : β ≤ Ordinal.omega0 * (k - 1 : ℕ) + m := by
      rw [← omega0_mul_omegaSqBlock_add_omegaSqOffset β hβ_sq]
      exact ordinal_add_natCast_mono (mul_le_mul_right (Nat.cast_le.mpr hblk) _) m
    have hd_le : d ≤ omegaSqJump (Ordinal.omega0 * (k - 1 : ℕ) + m)
        (omega0_mul_add_lt_omega0_sq (k - 1) m) :=
      hdβ.trans (omegaSqJump_le_of_le hβ_sq _ hβ_le)
    exact le_iSup
      (fun n : ℕ ↦ Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * (k - 1 : ℕ) + n)
          (omega0_mul_add_lt_omega0_sq (k - 1) n)))
      m (Order.Ideal.mem_principal.mpr hd_le)
  · rw [Order.Ideal.principal_le_iff, omegaSqJump_mem_initialJumpIdeal_iff,
      lt_omega0_mul_iff_omegaSqBlock_lt (omega0_mul_add_lt_omega0_sq (k - 1) n),
      omegaSqBlock_omega0_mul_add]
    exact Nat.sub_lt hk Nat.one_pos

/-- Cofinal representation of $A_{\omega^2}$ as the supremum of all finite-block ideals
$\bigsqcup_{m \ge 1} A_{\omega m}$. -/
theorem initialJumpIdeal_omega0_sq_eq_iSup :
    initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl =
      ⨆ m : {m : ℕ // 1 ≤ m},
        initialJumpIdeal (Ordinal.omega0 * m.1)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr m.2))
          (omega0_mul_le_omega0_sq m.1) := by
  refine le_antisymm (fun d hd ↦ ?_)
    (iSup_le fun m ↦ (initialJumpIdeal_le_iff _ _ _ _).mpr (omega0_mul_le_omega0_sq m.1))
  obtain ⟨β, hβ, hdβ⟩ := (mem_initialJumpIdeal_iff _ _).mp hd
  let m : {m : ℕ // 1 ≤ m} := ⟨omegaSqBlock β hβ + 1, Nat.succ_pos _⟩
  have hβ_lt : β < Ordinal.omega0 * m.1 :=
    (lt_omega0_mul_iff_omegaSqBlock_lt hβ).mpr (Nat.lt_succ_self _)
  exact le_iSup
    (fun m : {m : ℕ // 1 ≤ m} ↦
      initialJumpIdeal (Ordinal.omega0 * m.1)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr m.2))
        (omega0_mul_le_omega0_sq m.1))
    m ((mem_initialJumpIdeal_iff _ _).mpr ⟨β, hβ_lt, hdβ⟩)

/-- The block-boundary limit-uniformization gate $U_{\omega k}$ ($k \ge 1$) on
`Order.Ideal TuringDegree.Total`, adjoining $\mathbf{j}_{\omega k}$ once $A_{\omega k} \subseteq I$
and leaving $I$ unchanged otherwise. -/
noncomputable def blockLimitGate (k : ℕ) (hk : 1 ≤ k) :
    Order.Ideal TuringDegree.Total → Order.Ideal TuringDegree.Total :=
  uniformizationGate
    (initialJumpIdeal (Ordinal.omega0 * k)
      (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
      (omega0_mul_le_omega0_sq k))
    (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k))

/-- Definitional formula for `blockLimitGate`. -/
theorem blockLimitGate_def (k : ℕ) (hk : 1 ≤ k) :
    blockLimitGate k hk =
      uniformizationGate
        (initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k))
        (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)) := rfl

/-- Pointwise evaluation formula for `blockLimitGate`. -/
theorem blockLimitGate_apply (k : ℕ) (hk : 1 ≤ k) (I : Order.Ideal TuringDegree.Total) :
    blockLimitGate k hk I =
      uniformizationGate
        (initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k))
        (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)) I := rfl

/-- When $A_{\omega k} \le I$, `blockLimitGate k hk I` equals the ideal generated by
`(I : Set TuringDegree.Total) ∪ {omegaSqJump (Ordinal.omega0 * k) _}`. -/
theorem blockLimitGate_of_le {k : ℕ} (hk : 1 ≤ k)
    {hpos : (0 : Ordinal.{0}) < Ordinal.omega0 * k}
    {ho : (Ordinal.omega0 : Ordinal.{0}) * k ≤ Ordinal.omega0 ^ 2}
    {I : Order.Ideal TuringDegree.Total}
    (h : initialJumpIdeal (Ordinal.omega0 * k) hpos ho ≤ I) :
    blockLimitGate k hk I =
      Order.Ideal.span
        ((I : Set TuringDegree.Total) ∪
          {omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)})
        (I.nonempty.mono Set.subset_union_left) :=
  uniformizationGate_of_le _ h

/-- When $A_{\omega k} \le I$, `blockLimitGate k hk I` equals
`I ⊔ Order.Ideal.principal (omegaSqJump (Ordinal.omega0 * k) _)`. -/
theorem blockLimitGate_eq_sup_principal_of_le {k : ℕ} (hk : 1 ≤ k)
    {hpos : (0 : Ordinal.{0}) < Ordinal.omega0 * k}
    {ho : (Ordinal.omega0 : Ordinal.{0}) * k ≤ Ordinal.omega0 ^ 2}
    {I : Order.Ideal TuringDegree.Total}
    (h : initialJumpIdeal (Ordinal.omega0 * k) hpos ho ≤ I) :
    blockLimitGate k hk I =
      I ⊔ Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)) :=
  uniformizationGate_eq_sup_principal_of_le _ h

/-- When `¬ initialJumpIdeal (Ordinal.omega0 * k) _ _ ≤ I`, `blockLimitGate k hk I` leaves `I`
unchanged. -/
theorem blockLimitGate_of_not_le {k : ℕ} (hk : 1 ≤ k)
    {hpos : (0 : Ordinal.{0}) < Ordinal.omega0 * k}
    {ho : (Ordinal.omega0 : Ordinal.{0}) * k ≤ Ordinal.omega0 ^ 2}
    {I : Order.Ideal TuringDegree.Total}
    (h : ¬ initialJumpIdeal (Ordinal.omega0 * k) hpos ho ≤ I) :
    blockLimitGate k hk I = I :=
  uniformizationGate_of_not_le _ h

/-- Every `blockLimitGate k hk` is monotone on `Order.Ideal TuringDegree.Total`. -/
theorem monotone_blockLimitGate (k : ℕ) (hk : 1 ≤ k) :
    Monotone (blockLimitGate k hk) :=
  monotone_uniformizationGate _ _

/-- Every `blockLimitGate k hk` is extensive (`I ≤ blockLimitGate k hk I`). -/
theorem le_blockLimitGate (k : ℕ) (hk : 1 ≤ k) (I : Order.Ideal TuringDegree.Total) :
    I ≤ blockLimitGate k hk I :=
  le_uniformizationGate _ _ I

/-- Every `blockLimitGate k hk` is an inflationary operator on `Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_blockLimitGate (k : ℕ) (hk : 1 ≤ k) :
    Order.IsInflationaryOperator (blockLimitGate k hk) :=
  isInflationaryOperator_uniformizationGate _ _

/-- Evaluating `blockLimitGate k hk` at its threshold ideal $A_{\omega k}$ yields the principal
ideal ${\downarrow}\mathbf{j}_{\omega k}$. -/
@[simp, grind =]
theorem blockLimitGate_self (k : ℕ) (hk : 1 ≤ k)
    (hpos : (0 : Ordinal.{0}) < Ordinal.omega0 * k)
    (ho : (Ordinal.omega0 : Ordinal.{0}) * k ≤ Ordinal.omega0 ^ 2) :
    blockLimitGate k hk (initialJumpIdeal (Ordinal.omega0 * k) hpos ho) =
      Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)) :=
  uniformizationGate_self_eq_principal fun _ hd ↦
    le_omegaSqJump_of_mem_initialJumpIdeal _ _ hd

/-- Fixed-point characterization of `blockLimitGate k hk`. -/
theorem blockLimitGate_eq_self_iff {k : ℕ} (hk : 1 ≤ k) {I : Order.Ideal TuringDegree.Total} :
    blockLimitGate k hk I = I ↔
      initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k) ≤ I →
        omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈ I := by
  by_cases hle :
      initialJumpIdeal (Ordinal.omega0 * k)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
        (omega0_mul_le_omega0_sq k) ≤ I
  · rw [blockLimitGate_eq_sup_principal_of_le hk hle, sup_eq_left, Order.Ideal.principal_le_iff]
    exact ⟨fun h _ ↦ h, fun h ↦ h hle⟩
  · rw [blockLimitGate_of_not_le hk hle]
    exact ⟨fun _ h ↦ absurd h hle, fun _ ↦ rfl⟩

/-- `blockLimitGate k hk` moves its threshold ideal $A_{\omega k}$. -/
theorem blockLimitGate_self_ne_self (k : ℕ) (hk : 1 ≤ k)
    (hpos : (0 : Ordinal.{0}) < Ordinal.omega0 * k)
    (ho : (Ordinal.omega0 : Ordinal.{0}) * k ≤ Ordinal.omega0 ^ 2) :
    blockLimitGate k hk (initialJumpIdeal (Ordinal.omega0 * k) hpos ho) ≠
      initialJumpIdeal (Ordinal.omega0 * k) hpos ho := by
  rw [Ne, blockLimitGate_eq_self_iff hk]
  intro h
  exact omegaSqJump_notMem_initialJumpIdeal _ (omega0_mul_lt_omega0_sq k) (h le_rfl)

/-- For every ordinal $\alpha < \omega k$, `blockLimitGate k hk` fixes the principal ideal
${\downarrow}\mathbf{j}_\alpha$. -/
theorem blockLimitGate_principal_omegaSqJump_of_lt {k : ℕ} (hk : 1 ≤ k) {α : Ordinal.{0}}
    (hα : α < Ordinal.omega0 * k) (hα_sq : α < Ordinal.omega0 ^ 2) :
    blockLimitGate k hk (Order.Ideal.principal (omegaSqJump α hα_sq)) =
      Order.Ideal.principal (omegaSqJump α hα_sq) := by
  refine blockLimitGate_of_not_le hk
    (hpos := mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
    (ho := omega0_mul_le_omega0_sq k) fun hle ↦ ?_
  have hlim : Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{0}) * k) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (Nat.cast_pos'.mpr hk)
  have hα1 : α + 1 < Ordinal.omega0 * k := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hα
  have hmem :
      omegaSqJump (α + 1) (hα1.trans (omega0_mul_lt_omega0_sq k)) ∈
        initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k) :=
    (omegaSqJump_mem_initialJumpIdeal_iff _ _ _).mpr hα1
  have hle_jump :
      omegaSqJump (α + 1) (hα1.trans (omega0_mul_lt_omega0_sq k)) ≤
        omegaSqJump α hα_sq :=
    Order.Ideal.mem_principal.mp (hle hmem)
  exact (Order.lt_add_one_iff.mpr le_rfl).not_ge ((omegaSqJump_le_iff _ _).mp hle_jump)

/-- Along the cofinal block chain $n \mapsto {\downarrow}\mathbf{j}_{\omega(k - 1) + n}$
($k \ge 1$), `blockLimitGate k hk` fixes every finite stage. -/
theorem blockLimitGate_principal_omegaSqJump_omega0_mul_sub_one_add {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    blockLimitGate k hk
        (Order.Ideal.principal
          (omegaSqJump (Ordinal.omega0 * (k - 1 : ℕ) + n)
            (omega0_mul_add_lt_omega0_sq (k - 1) n))) =
      Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * (k - 1 : ℕ) + n)
          (omega0_mul_add_lt_omega0_sq (k - 1) n)) := by
  refine blockLimitGate_principal_omegaSqJump_of_lt hk ?_ _
  rw [lt_omega0_mul_iff_omegaSqBlock_lt (omega0_mul_add_lt_omega0_sq (k - 1) n),
    omegaSqBlock_omega0_mul_add]
  exact Nat.sub_lt hk Nat.one_pos

/-- Applying `blockLimitGate k hk` pointwise along the cofinal chain
$n \mapsto {\downarrow}\mathbf{j}_{\omega(k - 1) + n}$ has supremum $A_{\omega k}$. -/
theorem iSup_blockLimitGate_principal_omegaSqJump_omega0_mul_sub_one_add {k : ℕ} (hk : 1 ≤ k) :
    (⨆ n : ℕ,
        blockLimitGate k hk
          (Order.Ideal.principal
            (omegaSqJump (Ordinal.omega0 * (k - 1 : ℕ) + n)
              (omega0_mul_add_lt_omega0_sq (k - 1) n)))) =
      initialJumpIdeal (Ordinal.omega0 * k)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
        (omega0_mul_le_omega0_sq k) := by
  simp_rw [blockLimitGate_principal_omegaSqJump_omega0_mul_sub_one_add hk]
  exact (initialJumpIdeal_omega0_mul_eq_iSup hk).symm

/-- Applying `blockLimitGate k hk` to the supremum of the cofinal chain
$n \mapsto {\downarrow}\mathbf{j}_{\omega(k - 1) + n}$ fires the gate and yields
${\downarrow}\mathbf{j}_{\omega k}$. -/
theorem blockLimitGate_iSup_principal_omegaSqJump_omega0_mul_sub_one_add {k : ℕ} (hk : 1 ≤ k) :
    blockLimitGate k hk
        (⨆ n : ℕ,
          Order.Ideal.principal
            (omegaSqJump (Ordinal.omega0 * (k - 1 : ℕ) + n)
              (omega0_mul_add_lt_omega0_sq (k - 1) n))) =
      Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)) := by
  rw [← initialJumpIdeal_omega0_mul_eq_iSup hk, blockLimitGate_self]

/-- Every block-boundary gate $U_{\omega k}$ ($k \ge 1$) fails to be $\omega$-Scott-continuous. -/
theorem not_ωScottContinuous_blockLimitGate (k : ℕ) (hk : 1 ≤ k) :
    ¬ OmegaCompletePartialOrder.ωScottContinuous (blockLimitGate k hk) := by
  rw [blockLimitGate_def, initialJumpIdeal_omega0_mul_eq_iSup hk]
  refine not_ωScottContinuous_uniformizationGate
    (strictMono_omegaSqJump_omega0_mul_add (k - 1)) ?_
  rw [← initialJumpIdeal_omega0_mul_eq_iSup hk]
  exact omegaSqJump_notMem_initialJumpIdeal _ (omega0_mul_lt_omega0_sq k)

/-- Every block-boundary gate $U_{\omega k}$ ($k \ge 1$) fails to be Scott-continuous. -/
theorem not_scottContinuous_blockLimitGate (k : ℕ) (hk : 1 ≤ k) :
    ¬ ScottContinuous (blockLimitGate k hk) :=
  fun h ↦ not_ωScottContinuous_blockLimitGate k hk h.ωScottContinuous

end Papers.arxiv_2608_25925
