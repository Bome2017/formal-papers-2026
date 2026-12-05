module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miara Sung, "Jump Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees",
arXiv:2608.25925 (v1), https://arxiv.org/abs/2608.25925. Original paper copyright (c) 2026 Miara
Sung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_25925.FiniteBlockClosure

/-!
# $\omega^2$-Uniformization, Discontinuity Witnesses, and the Fixed-Point/Escape Dichotomy

This module formalizes Theorem 6.2 (lines 745–817) and the synthesis of Sections 7.1 and 9
(lines 820–857, 960–1009) of Miara Sung, *Jump Closure and Limit Uniformization in the Ideal
Completion of the Turing Degrees* (`arXiv:2608.25925v1`), strictly inside
`namespace Papers.arxiv_2608_25925`:

- **Global $<\omega^2$ uniformization $\mathcal{U}_{<\omega^2}$ and $\Theta_{<\omega^2}$**:
  simultaneous activation of all finite-block gates via `belowOmegaSqGateSet` and
  `belowOmegaSqUniformization`, stagewise agreement of `thetaBelowOmegaSq` with `thetaBlock m`
  through `Ordinal.omega0 * m`, stabilization at $A_{\omega^2}$ with exact closure ordinal
  `Ordinal.omega0 ^ 2`, and global least fixed point
  `thetaBelowOmegaSqOrderHom.lfp = initialJumpIdeal (Ordinal.omega0 ^ 2) _ _`.
- **Non-Scott-continuity of $\Theta_m$ ($m \ge 2$) and $\Theta_{<\omega^2}$**: both abstractly via
  Kleene's $\omega$-closure bound (`not_ωScottContinuous_of_omega0_lt_closureOrdinal` and
  `not_scottContinuous_of_omega0_lt_closureOrdinal`) and concretely along the finite jump chain
  `n ↦ Order.Ideal.principal (jump^[n] ⊥)`.
- **Fixed-ideal versus limit-escape dichotomy**: synthesis contrasting individual degree
  non-fixedness (`a ≠ a.jump`, `omegaJumpZero ≠ omegaJumpZero.jump`), non-uniform ideal
  stabilization (`jumpClosure arith = arith`), escape of the uniform limit oracle
  (`omegaJumpZero ∉ arith`, `omegaGate arith = principal omegaJumpZero`), renewed jump progression,
  and the first three closure ordinals $\omega$, $\omega \cdot 2$, and $\omega^2$.

## Main declarations

- `Papers.arxiv_2608_25925.belowOmegaSqGateSet`,
  `Papers.arxiv_2608_25925.belowOmegaSqUniformization`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_belowOmegaSqUniformization`,
  `Papers.arxiv_2608_25925.thetaBelowOmegaSq`,
  `Papers.arxiv_2608_25925.thetaBelowOmegaSqOrderHom`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_thetaBelowOmegaSq`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaBelowOmegaSq_eq_thetaBlock`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaBelowOmegaSq_omega0_mul`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaBelowOmegaSq_omega0_sq`,
  `Papers.arxiv_2608_25925.jumpClosure_initialJumpIdeal_omega0_sq`,
  `Papers.arxiv_2608_25925.belowOmegaSqUniformization_initialJumpIdeal_omega0_sq`,
  `Papers.arxiv_2608_25925.thetaBelowOmegaSq_initialJumpIdeal_omega0_sq`,
  `Papers.arxiv_2608_25925.closureOrdinal_thetaBelowOmegaSq`,
  `Papers.arxiv_2608_25925.closureOrdinal_thetaBelowOmegaSq_bot`,
  `Papers.arxiv_2608_25925.isLeast_fixedStage_thetaBelowOmegaSq`,
  `Papers.arxiv_2608_25925.lfp_thetaBelowOmegaSq`,
  `Papers.arxiv_2608_25925.closureOrdinal_and_lfp_thetaBelowOmegaSq`: global $<\omega^2$
  uniformization and closure ordinal $\omega^2$.
- `Papers.arxiv_2608_25925.not_ωScottContinuous_thetaBlock`,
  `Papers.arxiv_2608_25925.not_scottContinuous_thetaBlock`,
  `Papers.arxiv_2608_25925.thetaBlock_iSup_principal_iterate_jump_bot_ne`,
  `Papers.arxiv_2608_25925.not_ωScottContinuous_thetaBelowOmegaSq`,
  `Papers.arxiv_2608_25925.not_scottContinuous_thetaBelowOmegaSq`,
  `Papers.arxiv_2608_25925.thetaBelowOmegaSq_iSup_principal_iterate_jump_bot_ne`,
  `Papers.arxiv_2608_25925.omegaJumpZero_ne_jump`,
  `Papers.arxiv_2608_25925.jumpClosure_and_uniformization_dichotomy`,
  `Papers.arxiv_2608_25925.first_three_closureOrdinals`: discontinuity of $\Theta_m$ ($m \ge 2$)
  and $\Theta_{<\omega^2}$, and the fixed-ideal versus limit-escape dichotomy.

## Source correspondence

Corresponds to `jump_closure_turing_ideals.tex` (Section 6,
lines 745–817, and Sections 7.1 & 9, lines 820–857, 960–1009):

- Section 6, `\eqref{eq:Uomega2}`, `\eqref{eq:Thetaomega2}`, and Theorem 6.2
  (, `\eqref{eq:A-omega-square}`, lines 745–807):
  `belowOmegaSqGateSet`, `belowOmegaSqGateSet_def`, `mem_belowOmegaSqGateSet_iff`,
  `belowOmegaSqUniformization`, `belowOmegaSqUniformization_def`,
  `belowOmegaSqUniformization_eq_sup_biSup`, `le_belowOmegaSqUniformization`,
  `monotone_belowOmegaSqUniformization`, `isInflationaryOperator_belowOmegaSqUniformization`,
  `thetaBelowOmegaSq`, `thetaBelowOmegaSq_def`, `thetaBelowOmegaSq_apply`,
  `monotone_thetaBelowOmegaSq`, `le_thetaBelowOmegaSq`,
  `isInflationaryOperator_thetaBelowOmegaSq`, `thetaBelowOmegaSqOrderHom`,
  `thetaBelowOmegaSqOrderHom_def`, `thetaBelowOmegaSqOrderHom_apply`,
  `transfiniteIter_thetaBelowOmegaSq_eq_thetaBlock`,
  `transfiniteIter_thetaBelowOmegaSq_omega0_mul`,
  `transfiniteIter_thetaBelowOmegaSq_omega0_sq`, `jumpClosure_initialJumpIdeal_omega0_sq`,
  `belowOmegaSqUniformization_initialJumpIdeal_omega0_sq`,
  `thetaBelowOmegaSq_initialJumpIdeal_omega0_sq`, `closureOrdinal_thetaBelowOmegaSq`,
  `closureOrdinal_thetaBelowOmegaSq_bot`, `isLeast_fixedStage_thetaBelowOmegaSq`,
  `lfp_thetaBelowOmegaSq`, `closureOrdinal_and_lfp_thetaBelowOmegaSq`.
- Section 6 discontinuity remarks (lines 809–816):
  `omega0_lt_closureOrdinal_thetaBlock_bot`, `not_ωScottContinuous_thetaBlock`,
  `not_scottContinuous_thetaBlock`, `iSup_thetaBlock_principal_iterate_jump_bot`,
  `thetaBlock_iSup_principal_iterate_jump_bot`, `thetaBlock_iSup_principal_iterate_jump_bot_ne`,
  `omega0_lt_closureOrdinal_thetaBelowOmegaSq_bot`, `not_ωScottContinuous_thetaBelowOmegaSq`,
  `not_scottContinuous_thetaBelowOmegaSq`, `iSup_thetaBelowOmegaSq_principal_iterate_jump_bot`,
  `thetaBelowOmegaSq_iSup_principal_iterate_jump_bot`,
  `thetaBelowOmegaSq_iSup_principal_iterate_jump_bot_ne`.
- Sections 7.1 and 9 synthesis (lines 820–857, 960–1009):
  `omegaJumpZero_ne_jump`, `jumpClosure_and_uniformization_dichotomy`,
  `first_three_closureOrdinals`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25925

open TuringDegree.Total Order

/-! ### Part 1: Global $<\omega^2$ uniformization $\mathcal{U}_{<\omega^2}$, $\Theta_{<\omega^2}$,
and closure ordinal $\omega^2$ -/

/-- Set of all finite-block boundary limit degrees $\{\mathbf{j}_{\omega k} \mid k \ge 1 \text{ and
} A_{\omega k} \subseteq I\}$ adjoined to `I` by $\mathcal{U}_{<\omega^2}$. -/
def belowOmegaSqGateSet (I : Order.Ideal TuringDegree.Total) : Set TuringDegree.Total :=
  {d : TuringDegree.Total |
    ∃ (k : ℕ) (hk : 1 ≤ k),
      initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k) ≤ I ∧
        d = omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)}

/-- Definitional formula for `belowOmegaSqGateSet`. -/
theorem belowOmegaSqGateSet_def (I : Order.Ideal TuringDegree.Total) :
    belowOmegaSqGateSet I =
      {d : TuringDegree.Total |
        ∃ (k : ℕ) (hk : 1 ≤ k),
          initialJumpIdeal (Ordinal.omega0 * k)
              (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
              (omega0_mul_le_omega0_sq k) ≤ I ∧
            d = omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)} := rfl

@[simp, grind =]
theorem mem_belowOmegaSqGateSet_iff {I : Order.Ideal TuringDegree.Total}
    {d : TuringDegree.Total} :
    d ∈ belowOmegaSqGateSet I ↔
      ∃ (k : ℕ) (hk : 1 ≤ k),
        initialJumpIdeal (Ordinal.omega0 * k)
            (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
            (omega0_mul_le_omega0_sq k) ≤ I ∧
          d = omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) := Iff.rfl

/-- The **global $<\omega^2$ uniformization operator** $\mathcal{U}_{<\omega^2} :
\mathrm{Idl}(\mathcal{D}_T) \to \mathrm{Idl}(\mathcal{D}_T)$, simultaneously activating all finite
block-boundary gates $\mathbf{j}_{\omega k}$ ($k \ge 1$). -/
noncomputable def belowOmegaSqUniformization (I : Order.Ideal TuringDegree.Total) :
    Order.Ideal TuringDegree.Total :=
  Order.Ideal.span ((I : Set TuringDegree.Total) ∪ belowOmegaSqGateSet I)
    (I.nonempty.mono Set.subset_union_left)

/-- Definitional formula for `belowOmegaSqUniformization`. -/
theorem belowOmegaSqUniformization_def (I : Order.Ideal TuringDegree.Total) :
    belowOmegaSqUniformization I =
      Order.Ideal.span ((I : Set TuringDegree.Total) ∪ belowOmegaSqGateSet I)
        (I.nonempty.mono Set.subset_union_left) := rfl

/-- Join representation of `belowOmegaSqUniformization I` in
`Order.Ideal TuringDegree.Total`. -/
theorem belowOmegaSqUniformization_eq_sup_biSup (I : Order.Ideal TuringDegree.Total) :
    belowOmegaSqUniformization I =
      I ⊔ ⨆ b ∈ belowOmegaSqGateSet I, Order.Ideal.principal b :=
  Order.Ideal.span_union_eq_sup_biSup I (belowOmegaSqGateSet I)

/-- Universal property of `belowOmegaSqUniformization I` with respect to ideal inclusion. -/
theorem belowOmegaSqUniformization_le_iff {I J : Order.Ideal TuringDegree.Total} :
    belowOmegaSqUniformization I ≤ J ↔
      I ≤ J ∧
        ∀ (k : ℕ) (hk : 1 ≤ k),
          initialJumpIdeal (Ordinal.omega0 * k)
              (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
              (omega0_mul_le_omega0_sq k) ≤ I →
            omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈ J := by
  rw [belowOmegaSqUniformization_eq_sup_biSup, sup_le_iff]
  refine and_congr_right' ⟨fun h k hk hle ↦ ?_, fun h ↦ iSup₂_le fun b hb ↦ ?_⟩
  · rw [← Order.Ideal.principal_le_iff]
    exact (le_biSup Order.Ideal.principal
      (mem_belowOmegaSqGateSet_iff.mpr ⟨k, hk, hle, rfl⟩)).trans h
  · obtain ⟨k, hk, hle, rfl⟩ := mem_belowOmegaSqGateSet_iff.mp hb
    exact Order.Ideal.principal_le_iff.mpr (h k hk hle)

/-- Every Turing ideal `I` is contained in `belowOmegaSqUniformization I`. -/
theorem le_belowOmegaSqUniformization (I : Order.Ideal TuringDegree.Total) :
    I ≤ belowOmegaSqUniformization I := by
  rw [belowOmegaSqUniformization_eq_sup_biSup]
  exact le_sup_left

private lemma omegaSqJump_mem_belowOmegaSqUniformization {k : ℕ} (hk : 1 ≤ k)
    {I : Order.Ideal TuringDegree.Total}
    (hle :
      initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k) ≤ I) :
    omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈
      belowOmegaSqUniformization I :=
  (belowOmegaSqUniformization_le_iff.mp le_rfl).2 k hk hle

/-- `belowOmegaSqUniformization` is monotone on `Order.Ideal TuringDegree.Total`. -/
theorem monotone_belowOmegaSqUniformization : Monotone belowOmegaSqUniformization :=
  fun _ J hIJ ↦ belowOmegaSqUniformization_le_iff.mpr
    ⟨hIJ.trans (le_belowOmegaSqUniformization J), fun _ hk hle ↦
      omegaSqJump_mem_belowOmegaSqUniformization hk (hle.trans hIJ)⟩

/-- `belowOmegaSqUniformization` is an inflationary operator on
`Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_belowOmegaSqUniformization :
    Order.IsInflationaryOperator belowOmegaSqUniformization :=
  ⟨monotone_belowOmegaSqUniformization, le_belowOmegaSqUniformization⟩

/-- Fixed-point characterization of `belowOmegaSqUniformization`. -/
theorem belowOmegaSqUniformization_eq_self_iff {I : Order.Ideal TuringDegree.Total} :
    belowOmegaSqUniformization I = I ↔
      ∀ (k : ℕ) (hk : 1 ≤ k),
        initialJumpIdeal (Ordinal.omega0 * k)
            (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
            (omega0_mul_le_omega0_sq k) ≤ I →
          omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈ I := by
  rw [le_antisymm_iff, and_iff_left (le_belowOmegaSqUniformization I),
    belowOmegaSqUniformization_le_iff, and_iff_right le_rfl]

/-- Every principal ideal ${\downarrow}\mathbf{j}_\alpha$ ($\alpha < \omega^2$) is fixed by
`belowOmegaSqUniformization`. -/
theorem belowOmegaSqUniformization_principal_omegaSqJump {α : Ordinal.{0}}
    (hα : α < Ordinal.omega0 ^ 2) :
    belowOmegaSqUniformization (Order.Ideal.principal (omegaSqJump α hα)) =
      Order.Ideal.principal (omegaSqJump α hα) :=
  belowOmegaSqUniformization_eq_self_iff.mpr fun _ hk hle ↦
    omegaSqJump_mem_principal_omegaSqJump_of_initialJumpIdeal_le hk hα hle

/-- Evaluating `belowOmegaSqUniformization` at any block-boundary ideal $A_{\omega k}$ ($k \ge 1$)
fires gate $k$ and produces ${\downarrow}\mathbf{j}_{\omega k}$. -/
theorem belowOmegaSqUniformization_initialJumpIdeal_omega0_mul {k : ℕ} (hk : 1 ≤ k) :
    belowOmegaSqUniformization
        (initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k)) =
      Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)) := by
  refine le_antisymm ?_ ?_
  · refine belowOmegaSqUniformization_le_iff.mpr ⟨fun _ hd ↦ ?_, fun j hj hle ↦ ?_⟩
    · exact Order.Ideal.mem_principal.mpr (le_omegaSqJump_of_mem_initialJumpIdeal _ _ hd)
    · rw [Order.Ideal.mem_principal, omegaSqJump_le_iff]
      exact (initialJumpIdeal_le_iff _ _ _ _).mp hle
  · rw [Order.Ideal.principal_le_iff]
    exact omegaSqJump_mem_belowOmegaSqUniformization hk le_rfl

private lemma belowOmegaSqUniformization_eq_finiteBlockUniformization_of_not_le {m : ℕ}
    (hm : 1 ≤ m) {I : Order.Ideal TuringDegree.Total}
    (hnot :
      ¬ initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m) ≤ I) :
    belowOmegaSqUniformization I = finiteBlockUniformization m I := by
  have hgate : belowOmegaSqGateSet I = finiteBlockGateSet m I := by
    ext d
    rw [mem_belowOmegaSqGateSet_iff, mem_finiteBlockGateSet_iff]
    refine ⟨fun ⟨k, hk, hle, hd⟩ ↦ ⟨k, hk, ?_, hle, hd⟩,
      fun ⟨k, hk, _, hle, hd⟩ ↦ ⟨k, hk, hle, hd⟩⟩
    by_contra! hmk
    have hm_le_k :
        initialJumpIdeal (Ordinal.omega0 * m)
            (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
            (omega0_mul_le_omega0_sq m) ≤
          initialJumpIdeal (Ordinal.omega0 * k)
            (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
            (omega0_mul_le_omega0_sq k) :=
      (initialJumpIdeal_le_iff _ _ _ _).mpr (mul_le_mul_right (Nat.cast_le.mpr hmk) _)
    exact hnot (hm_le_k.trans hle)
  rw [belowOmegaSqUniformization_def, finiteBlockUniformization_def]
  simp_rw [hgate]

/-- The **global $<\omega^2$ jump-and-uniformization operator**
$\Theta_{<\omega^2} = \mathcal{U}_{<\omega^2} \circ \Gamma : \mathrm{Idl}(\mathcal{D}_T) \to
\mathrm{Idl}(\mathcal{D}_T)$. -/
noncomputable def thetaBelowOmegaSq :
    Order.Ideal TuringDegree.Total → Order.Ideal TuringDegree.Total :=
  belowOmegaSqUniformization ∘ jumpClosure

/-- Definitional formula for `thetaBelowOmegaSq`. -/
theorem thetaBelowOmegaSq_def :
    thetaBelowOmegaSq = belowOmegaSqUniformization ∘ jumpClosure := rfl

/-- Pointwise evaluation formula for `thetaBelowOmegaSq`. -/
@[simp]
theorem thetaBelowOmegaSq_apply (I : Order.Ideal TuringDegree.Total) :
    thetaBelowOmegaSq I = belowOmegaSqUniformization (jumpClosure I) := rfl

/-- `thetaBelowOmegaSq` is an inflationary operator on `Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_thetaBelowOmegaSq :
    Order.IsInflationaryOperator thetaBelowOmegaSq :=
  isInflationaryOperator_belowOmegaSqUniformization.comp isInflationaryOperator_jumpClosure

/-- `thetaBelowOmegaSq` is monotone on `Order.Ideal TuringDegree.Total`. -/
theorem monotone_thetaBelowOmegaSq : Monotone thetaBelowOmegaSq :=
  isInflationaryOperator_thetaBelowOmegaSq.monotone

/-- Every Turing ideal `I` is contained in `thetaBelowOmegaSq I`. -/
theorem le_thetaBelowOmegaSq (I : Order.Ideal TuringDegree.Total) : I ≤ thetaBelowOmegaSq I :=
  isInflationaryOperator_thetaBelowOmegaSq.le_apply I

/-- Bundled `OrderHom` packaging `thetaBelowOmegaSq`. -/
noncomputable def thetaBelowOmegaSqOrderHom :
    Order.Ideal TuringDegree.Total →o Order.Ideal TuringDegree.Total where
  toFun := thetaBelowOmegaSq
  monotone' := monotone_thetaBelowOmegaSq

/-- Definitional formula for `thetaBelowOmegaSqOrderHom`. -/
theorem thetaBelowOmegaSqOrderHom_def :
    thetaBelowOmegaSqOrderHom = ⟨thetaBelowOmegaSq, monotone_thetaBelowOmegaSq⟩ := rfl

/-- Evaluation of `thetaBelowOmegaSqOrderHom` agrees with `thetaBelowOmegaSq`. -/
@[simp, grind =]
theorem thetaBelowOmegaSqOrderHom_apply (I : Order.Ideal TuringDegree.Total) :
    thetaBelowOmegaSqOrderHom I = thetaBelowOmegaSq I := rfl

/-- Through stage `Ordinal.omega0 * m` ($m \ge 1$), transfinite iteration of `thetaBelowOmegaSq`
from `Order.Ideal.principal ⊥` agrees stagewise with `thetaBlock m`. -/
theorem transfiniteIter_thetaBelowOmegaSq_eq_thetaBlock {m : ℕ} (hm : 1 ≤ m) {α : Ordinal.{0}}
    (hα : α ≤ Ordinal.omega0 * m) :
    Order.transfiniteIter thetaBelowOmegaSq (Order.Ideal.principal ⊥) α =
      Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) α := by
  refine Order.transfiniteIter_congr_le (fun β hβ ↦ ?_) hα
  rw [thetaBlock_apply, thetaBelowOmegaSq_apply]
  refine (belowOmegaSqUniformization_eq_finiteBlockUniformization_of_not_le hm fun hle ↦ ?_).symm
  have hlim : Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{0}) * m) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (Nat.cast_pos'.mpr hm)
  have hβ1 : β + 1 < Ordinal.omega0 * m := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hβ
  have hle_succ :
      initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m) ≤
        Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) (β + 1) := by
    rw [Order.transfiniteIter_add_one, thetaBlock_apply]
    exact hle.trans (le_finiteBlockUniformization m _)
  have hge_succ :
      Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) (β + 1) ≤
        initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m) := by
    rw [← transfiniteIter_thetaBlock_omega0_mul hm le_rfl]
    exact (isInflationaryOperator_thetaBlock m).monotone_transfiniteIter _ hβ1.le
  have heq :
      Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) (β + 1) =
        initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m) :=
    le_antisymm hge_succ hle_succ
  have hfix :
      Function.IsFixedPt (thetaBlock m)
        (Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) (β + 1)) := by
    rw [Function.IsFixedPt, heq]
    exact thetaBlock_initialJumpIdeal_omega0_mul hm
  have hlt_cl : β + 1 < Order.closureOrdinal (thetaBlock m) (Order.Ideal.principal ⊥) := by
    rwa [closureOrdinal_thetaBlock hm]
  exact (isInflationaryOperator_thetaBlock m).not_isFixedPt_transfiniteIter_of_lt_closureOrdinal
    hlt_cl hfix

/-- At every finite-block boundary `Ordinal.omega0 * m` ($m \ge 1$), transfinite iteration of
`thetaBelowOmegaSq` from `Order.Ideal.principal ⊥` equals $A_{\omega m}$. -/
theorem transfiniteIter_thetaBelowOmegaSq_omega0_mul {m : ℕ} (hm : 1 ≤ m) :
    Order.transfiniteIter thetaBelowOmegaSq (Order.Ideal.principal ⊥) (Ordinal.omega0 * m) =
      initialJumpIdeal (Ordinal.omega0 * m)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
        (omega0_mul_le_omega0_sq m) := by
  rw [transfiniteIter_thetaBelowOmegaSq_eq_thetaBlock hm le_rfl,
    transfiniteIter_thetaBlock_omega0_mul hm le_rfl]

/-- At stage `Ordinal.omega0 ^ 2`, transfinite iteration of `thetaBelowOmegaSq` from
`Order.Ideal.principal ⊥` reaches $A_{\omega^2}$. -/
theorem transfiniteIter_thetaBelowOmegaSq_omega0_sq :
    Order.transfiniteIter thetaBelowOmegaSq (Order.Ideal.principal ⊥) (Ordinal.omega0 ^ 2) =
      initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl := by
  rw [Order.transfiniteIter_of_isSuccLimit thetaBelowOmegaSq (Order.Ideal.principal ⊥)
      isSuccLimit_omega0_sq,
    initialJumpIdeal_omega0_sq_eq_iSup]
  refine le_antisymm (iSup_le fun β ↦ ?_) (iSup_le fun m ↦ ?_)
  · let m : {m : ℕ // 1 ≤ m} := ⟨omegaSqBlock β.1 β.2 + 1, Nat.succ_pos _⟩
    have hβ_lt : β.1 < Ordinal.omega0 * m.1 :=
      (lt_omega0_mul_iff_omegaSqBlock_lt β.2).mpr (Nat.lt_succ_self _)
    calc Order.transfiniteIter thetaBelowOmegaSq (Order.Ideal.principal ⊥) β.1
        ≤ Order.transfiniteIter thetaBelowOmegaSq (Order.Ideal.principal ⊥)
            (Ordinal.omega0 * m.1) :=
          isInflationaryOperator_thetaBelowOmegaSq.monotone_transfiniteIter _ hβ_lt.le
      _ = initialJumpIdeal (Ordinal.omega0 * m.1)
            (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr m.2))
            (omega0_mul_le_omega0_sq m.1) :=
          transfiniteIter_thetaBelowOmegaSq_omega0_mul m.2
      _ ≤ _ :=
          le_iSup
            (fun k : {k : ℕ // 1 ≤ k} ↦
              initialJumpIdeal (Ordinal.omega0 * k.1)
                (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr k.2))
                (omega0_mul_le_omega0_sq k.1)) m
  · simpa only [transfiniteIter_thetaBelowOmegaSq_omega0_mul m.2] using
      le_iSup
        (fun β : Set.Iio ((Ordinal.omega0 : Ordinal.{0}) ^ 2) ↦
          Order.transfiniteIter thetaBelowOmegaSq (Order.Ideal.principal ⊥) β.1)
        ⟨Ordinal.omega0 * m.1, omega0_mul_lt_omega0_sq m.1⟩

/-- The initial-segment ideal $A_{\omega^2}$ is closed under `jumpClosure`. -/
theorem jumpClosure_initialJumpIdeal_omega0_sq :
    jumpClosure (initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl) =
      initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl :=
  jumpClosure_initialJumpIdeal_of_isSuccLimit omega0_sq_pos le_rfl isSuccLimit_omega0_sq

/-- The initial-segment ideal $A_{\omega^2}$ is fixed by `belowOmegaSqUniformization`. -/
theorem belowOmegaSqUniformization_initialJumpIdeal_omega0_sq :
    belowOmegaSqUniformization
        (initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl) =
      initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl := by
  refine belowOmegaSqUniformization_eq_self_iff.mpr fun k _ _ ↦ ?_
  rw [omegaSqJump_mem_initialJumpIdeal_iff]
  exact omega0_mul_lt_omega0_sq k

/-- The initial-segment ideal $A_{\omega^2}$ is a fixed point of `thetaBelowOmegaSq`. -/
theorem thetaBelowOmegaSq_initialJumpIdeal_omega0_sq :
    thetaBelowOmegaSq (initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl) =
      initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl := by
  rw [thetaBelowOmegaSq_apply, jumpClosure_initialJumpIdeal_omega0_sq,
    belowOmegaSqUniformization_initialJumpIdeal_omega0_sq]

/-- **$\omega^2$-Closure Ordinal**: starting from `Order.Ideal.principal ⊥`, the closure ordinal of
`thetaBelowOmegaSq` is `Ordinal.omega0 ^ 2`. -/
theorem closureOrdinal_thetaBelowOmegaSq :
    Order.closureOrdinal thetaBelowOmegaSq (Order.Ideal.principal ⊥) = Ordinal.omega0 ^ 2 := by
  rw [isInflationaryOperator_thetaBelowOmegaSq.closureOrdinal_eq_iff]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [Function.IsFixedPt, transfiniteIter_thetaBelowOmegaSq_omega0_sq]
    exact thetaBelowOmegaSq_initialJumpIdeal_omega0_sq
  · let m : ℕ := omegaSqBlock α hα + 1
    have hm : 1 ≤ m := Nat.succ_pos _
    have hα_lt : α < Ordinal.omega0 * m :=
      (lt_omega0_mul_iff_omegaSqBlock_lt hα).mpr (Nat.lt_succ_self _)
    have hlim : Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{0}) * m) :=
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (Nat.cast_pos'.mpr hm)
    have hα1_le : α + 1 ≤ Ordinal.omega0 * m := by
      rw [← Order.succ_eq_add_one]
      exact (hlim.succ_lt hα_lt).le
    intro hfix
    have hfix_m :
        Function.IsFixedPt (thetaBlock m)
          (Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) α) := by
      rw [Function.IsFixedPt,
        ← Order.transfiniteIter_add_one (thetaBlock m) (Order.Ideal.principal ⊥) α,
        ← transfiniteIter_thetaBelowOmegaSq_eq_thetaBlock hm hα1_le,
        ← transfiniteIter_thetaBelowOmegaSq_eq_thetaBlock hm hα_lt.le,
        Order.transfiniteIter_add_one]
      exact hfix
    have hlt_cl : α < Order.closureOrdinal (thetaBlock m) (Order.Ideal.principal ⊥) := by
      rwa [closureOrdinal_thetaBlock hm]
    exact (isInflationaryOperator_thetaBlock m).not_isFixedPt_transfiniteIter_of_lt_closureOrdinal
      hlt_cl hfix_m

/-- Starting from `⊥ : Order.Ideal TuringDegree.Total`, the closure ordinal of `thetaBelowOmegaSq`
equals `Ordinal.omega0 ^ 2`. -/
theorem closureOrdinal_thetaBelowOmegaSq_bot :
    Order.closureOrdinal thetaBelowOmegaSq ⊥ = Ordinal.omega0 ^ 2 := by
  rw [← Order.Ideal.principal_bot, closureOrdinal_thetaBelowOmegaSq]

/-- `Ordinal.omega0 ^ 2` is the least ordinal stage at which transfinite iteration of
`thetaBelowOmegaSq` from `Order.Ideal.principal ⊥` reaches a fixed point. -/
theorem isLeast_fixedStage_thetaBelowOmegaSq :
    IsLeast
      {α : Ordinal.{0} |
        Function.IsFixedPt thetaBelowOmegaSq
          (Order.transfiniteIter thetaBelowOmegaSq (Order.Ideal.principal ⊥) α)}
      (Ordinal.omega0 ^ 2) := by
  rw [← closureOrdinal_thetaBelowOmegaSq]
  exact isInflationaryOperator_thetaBelowOmegaSq.isLeast_closureOrdinal (Order.Ideal.principal ⊥)

private lemma thetaBelowOmegaSqOrderHom_eq_toOrderHom :
    thetaBelowOmegaSqOrderHom = isInflationaryOperator_thetaBelowOmegaSq.toOrderHom := rfl

/-- The global least fixed point `thetaBelowOmegaSqOrderHom.lfp` equals $A_{\omega^2}$. -/
theorem lfp_thetaBelowOmegaSq :
    thetaBelowOmegaSqOrderHom.lfp =
      initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl := by
  rw [thetaBelowOmegaSqOrderHom_eq_toOrderHom,
    ← isInflationaryOperator_thetaBelowOmegaSq.transfiniteIter_closureOrdinal_bot_eq_lfp,
    closureOrdinal_thetaBelowOmegaSq_bot, ← Order.Ideal.principal_bot,
    transfiniteIter_thetaBelowOmegaSq_omega0_sq]

/-- **$\omega^2$-Closure Ordinal and Least Fixed Point**: starting from `Order.Ideal.principal ⊥`,
the closure ordinal of `thetaBelowOmegaSq` is `Ordinal.omega0 ^ 2` and its global least fixed point
is $A_{\omega^2}$. -/
theorem closureOrdinal_and_lfp_thetaBelowOmegaSq :
    Order.closureOrdinal thetaBelowOmegaSq (Order.Ideal.principal ⊥) = Ordinal.omega0 ^ 2 ∧
      thetaBelowOmegaSqOrderHom.lfp =
        initialJumpIdeal (Ordinal.omega0 ^ 2) omega0_sq_pos le_rfl :=
  ⟨closureOrdinal_thetaBelowOmegaSq, lfp_thetaBelowOmegaSq⟩

/-! ### Part 2: Discontinuity of $\Theta_m$ ($m \ge 2$) and $\Theta_{<\omega^2}$ -/

/-- For every integer $m \ge 2$, the closure ordinal of `thetaBlock m` from `⊥` strictly exceeds
`Ordinal.omega0`. -/
theorem omega0_lt_closureOrdinal_thetaBlock_bot {m : ℕ} (hm : 2 ≤ m) :
    Ordinal.omega0 < Order.closureOrdinal (thetaBlock m) ⊥ := by
  rw [closureOrdinal_thetaBlock_bot (Nat.one_le_of_lt hm)]
  calc (Ordinal.omega0 : Ordinal.{0})
      = Ordinal.omega0 * (1 : ℕ) := by simp
    _ < Ordinal.omega0 * m :=
        mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hm) Ordinal.omega0_pos

/-- For every integer $m \ge 2$, `thetaBlock m` is not $\omega$-Scott-continuous. -/
theorem not_ωScottContinuous_thetaBlock {m : ℕ} (hm : 2 ≤ m) :
    ¬ OmegaCompletePartialOrder.ωScottContinuous (thetaBlock m) :=
  (isInflationaryOperator_thetaBlock m).not_ωScottContinuous_of_omega0_lt_closureOrdinal
    (omega0_lt_closureOrdinal_thetaBlock_bot hm)

/-- For every integer $m \ge 2$, `thetaBlock m` is not Scott-continuous. -/
theorem not_scottContinuous_thetaBlock {m : ℕ} (hm : 2 ≤ m) :
    ¬ ScottContinuous (thetaBlock m) :=
  (isInflationaryOperator_thetaBlock m).not_scottContinuous_of_omega0_lt_closureOrdinal
    (omega0_lt_closureOrdinal_thetaBlock_bot hm)

private lemma thetaBlock_principal_iterate_jump_bot (m n : ℕ) :
    thetaBlock m (Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) =
      Order.Ideal.principal (TuringDegree.Total.jump^[n + 1] ⊥) := by
  have hn := natCast_lt_omega0_sq n
  have hn1 := natCast_lt_omega0_sq (n + 1)
  rw [← omegaSqJump_natCast n hn, thetaBlock_principal_omegaSqJump m hn,
    omegaSqJump_congr (Nat.cast_add_one n).symm _ hn1, omegaSqJump_natCast]

/-- Along the finite jump chain `n ↦ Order.Ideal.principal (jump^[n] ⊥)`, the supremum of the
pointwise images under `thetaBlock m` equals `arith`. -/
theorem iSup_thetaBlock_principal_iterate_jump_bot (m : ℕ) :
    (⨆ n : ℕ, thetaBlock m (Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥))) = arith := by
  simp_rw [thetaBlock_principal_iterate_jump_bot, ← chainIdeal_iterate_jump_bot, chainIdeal_def]
  refine le_antisymm
    (iSup_le fun n ↦ le_iSup (fun k : ℕ ↦ Order.Ideal.principal (jump^[k] ⊥)) (n + 1))
    (iSup_le fun n ↦ ?_)
  exact (Order.Ideal.principal_le_principal_iff.mpr
    (iterate_jump_le_iff.mpr (Nat.le_succ n))).trans
      (le_iSup (fun k : ℕ ↦ Order.Ideal.principal (jump^[k + 1] ⊥)) n)

private lemma arith_eq_initialJumpIdeal_omega0_mul_one :
    arith =
      initialJumpIdeal (Ordinal.omega0 * (1 : ℕ))
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr Nat.one_pos))
        (omega0_mul_le_omega0_sq 1) := by
  rw [← initialJumpIdeal_omega0_eq_arith]
  exact initialJumpIdeal_congr (by simp) _ _ _ _

/-- For $m \ge 2$, applying `thetaBlock m` to the supremum of
`n ↦ Order.Ideal.principal (jump^[n] ⊥)` fires the $\omega$-gate and produces
`Order.Ideal.principal omegaJumpZero`. -/
theorem thetaBlock_iSup_principal_iterate_jump_bot {m : ℕ} (hm : 2 ≤ m) :
    thetaBlock m (⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) =
      Order.Ideal.principal omegaJumpZero := by
  rw [← chainIdeal_def, chainIdeal_iterate_jump_bot, thetaBlock_apply, jumpClosure_arith,
    arith_eq_initialJumpIdeal_omega0_mul_one,
    finiteBlockUniformization_initialJumpIdeal_omega0_mul_of_lt le_rfl hm,
    omegaSqJump_congr (by simp) _ omega0_lt_omega0_sq, omegaSqJump_omega0]

/-- Concrete discontinuity witness for `thetaBlock m` ($m \ge 2$) along the chain
`n ↦ Order.Ideal.principal (jump^[n] ⊥)`. -/
theorem thetaBlock_iSup_principal_iterate_jump_bot_ne {m : ℕ} (hm : 2 ≤ m) :
    thetaBlock m (⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) ≠
      ⨆ n : ℕ, thetaBlock m (Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) := by
  rw [thetaBlock_iSup_principal_iterate_jump_bot hm, iSup_thetaBlock_principal_iterate_jump_bot]
  intro h
  exact omegaJumpZero_notMem_arith (h ▸ Order.Ideal.mem_principal_self)

/-- The closure ordinal of `thetaBelowOmegaSq` from `⊥` strictly exceeds `Ordinal.omega0`. -/
theorem omega0_lt_closureOrdinal_thetaBelowOmegaSq_bot :
    Ordinal.omega0 < Order.closureOrdinal thetaBelowOmegaSq ⊥ := by
  rw [closureOrdinal_thetaBelowOmegaSq_bot]
  exact omega0_lt_omega0_sq

/-- `thetaBelowOmegaSq` is not $\omega$-Scott-continuous. -/
theorem not_ωScottContinuous_thetaBelowOmegaSq :
    ¬ OmegaCompletePartialOrder.ωScottContinuous thetaBelowOmegaSq :=
  isInflationaryOperator_thetaBelowOmegaSq.not_ωScottContinuous_of_omega0_lt_closureOrdinal
    omega0_lt_closureOrdinal_thetaBelowOmegaSq_bot

/-- `thetaBelowOmegaSq` is not Scott-continuous. -/
theorem not_scottContinuous_thetaBelowOmegaSq : ¬ ScottContinuous thetaBelowOmegaSq :=
  isInflationaryOperator_thetaBelowOmegaSq.not_scottContinuous_of_omega0_lt_closureOrdinal
    omega0_lt_closureOrdinal_thetaBelowOmegaSq_bot

private lemma thetaBelowOmegaSq_principal_iterate_jump_bot (n : ℕ) :
    thetaBelowOmegaSq (Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) =
      Order.Ideal.principal (TuringDegree.Total.jump^[n + 1] ⊥) := by
  have hn := natCast_lt_omega0_sq n
  have hn1 := natCast_lt_omega0_sq (n + 1)
  rw [← omegaSqJump_natCast n hn, thetaBelowOmegaSq_apply, jumpClosure_principal,
    ← omegaSqJump_add_one (add_one_lt_omega0_sq hn),
    belowOmegaSqUniformization_principal_omegaSqJump,
    omegaSqJump_congr (Nat.cast_add_one n).symm _ hn1, omegaSqJump_natCast]

/-- Along the finite jump chain `n ↦ Order.Ideal.principal (jump^[n] ⊥)`, the supremum of the
pointwise images under `thetaBelowOmegaSq` equals `arith`. -/
theorem iSup_thetaBelowOmegaSq_principal_iterate_jump_bot :
    (⨆ n : ℕ, thetaBelowOmegaSq (Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥))) =
      arith := by
  simp_rw [thetaBelowOmegaSq_principal_iterate_jump_bot, ← thetaBlock_principal_iterate_jump_bot 2]
  exact iSup_thetaBlock_principal_iterate_jump_bot 2

/-- Applying `thetaBelowOmegaSq` to the supremum of `n ↦ Order.Ideal.principal (jump^[n] ⊥)` fires
the $\omega$-gate and produces `Order.Ideal.principal omegaJumpZero`. -/
theorem thetaBelowOmegaSq_iSup_principal_iterate_jump_bot :
    thetaBelowOmegaSq (⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) =
      Order.Ideal.principal omegaJumpZero := by
  rw [← chainIdeal_def, chainIdeal_iterate_jump_bot, thetaBelowOmegaSq_apply, jumpClosure_arith,
    arith_eq_initialJumpIdeal_omega0_mul_one,
    belowOmegaSqUniformization_initialJumpIdeal_omega0_mul le_rfl,
    omegaSqJump_congr (by simp) _ omega0_lt_omega0_sq, omegaSqJump_omega0]

/-- Concrete discontinuity witness for `thetaBelowOmegaSq` along the chain
`n ↦ Order.Ideal.principal (jump^[n] ⊥)`. -/
theorem thetaBelowOmegaSq_iSup_principal_iterate_jump_bot_ne :
    thetaBelowOmegaSq (⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) ≠
      ⨆ n : ℕ, thetaBelowOmegaSq (Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) := by
  rw [thetaBelowOmegaSq_iSup_principal_iterate_jump_bot,
    iSup_thetaBelowOmegaSq_principal_iterate_jump_bot]
  intro h
  exact omegaJumpZero_notMem_arith (h ▸ Order.Ideal.mem_principal_self)

/-! ### Part 3: Fixed-ideal versus limit-escape synthesis -/

/-- The $\omega$-jump degree $\mathbf{0}^{(\omega)}$ is not fixed under the Turing jump:
`omegaJumpZero ≠ omegaJumpZero.jump`. -/
theorem omegaJumpZero_ne_jump : omegaJumpZero ≠ omegaJumpZero.jump :=
  ne_jump omegaJumpZero

/-- **Fixed-Ideal Versus Limit-Escape Dichotomy**: no individual total Turing degree is fixed by
`jump`, `arith` is fixed under non-uniform `jumpClosure`, the uniform limit oracle `omegaJumpZero`
lies outside `arith`, `omegaGate` maps `arith` to `Order.Ideal.principal omegaJumpZero`, and
`jumpClosure` advances strictly from `Order.Ideal.principal omegaJumpZero` to
`Order.Ideal.principal omegaJumpZero.jump`. -/
theorem jumpClosure_and_uniformization_dichotomy :
    (∀ a : TuringDegree.Total, a ≠ a.jump) ∧
      jumpClosure arith = arith ∧
      omegaJumpZero ∉ arith ∧
      omegaGate arith = Order.Ideal.principal omegaJumpZero ∧
      jumpClosure (Order.Ideal.principal omegaJumpZero) =
        Order.Ideal.principal omegaJumpZero.jump :=
  ⟨ne_jump, jumpClosure_arith, omegaJumpZero_notMem_arith, omegaGate_arith,
    jumpClosure_principal_omegaJumpZero⟩

/-- **First Three Closure Ordinals**: starting from `Order.Ideal.principal ⊥`, the operators
`jumpClosure`, `thetaTwo`, and `thetaBelowOmegaSq` attain exact closure ordinals `Ordinal.omega0`,
`Ordinal.omega0 * 2`, and `Ordinal.omega0 ^ 2`. -/
theorem first_three_closureOrdinals :
    Order.closureOrdinal jumpClosure (Order.Ideal.principal ⊥) = Ordinal.omega0 ∧
      Order.closureOrdinal thetaTwo (Order.Ideal.principal ⊥) = Ordinal.omega0 * 2 ∧
      Order.closureOrdinal thetaBelowOmegaSq (Order.Ideal.principal ⊥) = Ordinal.omega0 ^ 2 :=
  ⟨closureOrdinal_jumpClosure_principal ⊥, closureOrdinal_thetaTwo,
    closureOrdinal_thetaBelowOmegaSq⟩

end Papers.arxiv_2608_25925
