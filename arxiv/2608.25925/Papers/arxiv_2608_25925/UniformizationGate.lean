module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miara Sung, "Jump Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees",
arXiv:2608.25925 (v1), https://arxiv.org/abs/2608.25925. Original paper copyright (c) 2026 Miara
Sung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_25925.JumpClosure

/-!
# Limit Uniformization Gates and Closure Ordinal $\omega \cdot 2$

This module formalizes Sections 4 and 5 of Miara Sung, *Jump Closure and Limit Uniformization in
the Ideal Completion of the Turing Degrees* (`arXiv:2608.25925v1`):

- **Limit-uniformization gates and failure of Scott-continuity**: the threshold-triggered gate
  `uniformizationGate A b` (Definition 4.1), chain ideals
  `chainIdeal a = ⨆ n : ℕ, principal (a n)` along increasing degree sequences, action of
  `uniformizationGate (chainIdeal a) b` on finite stages and at the chain limit, and monotonicity,
  inflationarity, and non-Scott-continuity (`uniformizationGate_discontinuous`).
- **The $\omega$-jump gate $U_\omega$**: identification of `chainIdeal (fun n ↦ jump^[n] ⊥)` with
  `arith`, non-membership `omegaJumpZero ∉ arith`, instantiation of the uniformization gate at
  `(arith, omegaJumpZero)` (`omegaGate`), discontinuity of `omegaGate`, limit firing
  `omegaGate arith = principal omegaJumpZero`, and renewed jump progression
  `jumpClosure (principal omegaJumpZero) = principal omegaJumpZero.jump`.
- **Two-block operator $\Theta_2 = U_\omega \circ \Gamma$ and closure ordinal $\omega \cdot 2$**:
  the composite inflationary operator `thetaTwo`, failure of Scott-continuity, explicit stage
  identities through `n < ω`, `ω`, `ω + 1`, `ω + n + 1`, and `ω · 2`, fixed-point stabilization at
  `idealOmegaTwo`, exact closure ordinal `Ordinal.omega0 * 2`, global least fixed point
  `thetaTwoOrderHom.lfp = idealOmegaTwo`, and escape witness
  `ofSet (∅ : Set ℕ).omegaJump.omegaJump ∉ idealOmegaTwo`.

## Main declarations

- `Papers.arxiv_2608_25925.uniformizationGate`,
  `Papers.arxiv_2608_25925.uniformizationGateOrderHom`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_uniformizationGate`,
  `Papers.arxiv_2608_25925.not_ωScottContinuous_uniformizationGate`,
  `Papers.arxiv_2608_25925.not_scottContinuous_uniformizationGate`,
  `Papers.arxiv_2608_25925.chainIdeal`,
  `Papers.arxiv_2608_25925.uniformizationGate_discontinuous`:
  threshold limit-uniformization gates and failure of Scott-continuity.
- `Papers.arxiv_2608_25925.chainIdeal_iterate_jump_bot`,
  `Papers.arxiv_2608_25925.omegaJumpZero_notMem_arith`,
  `Papers.arxiv_2608_25925.omegaGate`, `Papers.arxiv_2608_25925.monotone_omegaGate`,
  `Papers.arxiv_2608_25925.le_omegaGate`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_omegaGate`,
  `Papers.arxiv_2608_25925.not_scottContinuous_omegaGate`,
  `Papers.arxiv_2608_25925.not_ωScottContinuous_omegaGate`,
  `Papers.arxiv_2608_25925.omegaGate_arith`,
  `Papers.arxiv_2608_25925.jumpClosure_principal_omegaJumpZero`: the $\omega$-jump gate $U_\omega$
  and its escape from $\mathrm{ARITH}$.
- `Papers.arxiv_2608_25925.thetaTwo`, `Papers.arxiv_2608_25925.thetaTwoOrderHom`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_thetaTwo`,
  `Papers.arxiv_2608_25925.not_scottContinuous_thetaTwo`,
  `Papers.arxiv_2608_25925.not_ωScottContinuous_thetaTwo`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaTwo_natCast`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaTwo_omega0`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaTwo_omega0_add_one`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaTwo_omega0_add_natCast_add_one`: transfinite
  stage dynamics of $\Theta_2 = U_\omega \circ \Gamma$.
- `Papers.arxiv_2608_25925.idealOmegaTwo`, `Papers.arxiv_2608_25925.arith_le_idealOmegaTwo`,
  `Papers.arxiv_2608_25925.idealOmegaTwo_eq_arithIdeal_omegaJumpZero`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaTwo_omega0_mul_two`,
  `Papers.arxiv_2608_25925.thetaTwo_idealOmegaTwo`,
  `Papers.arxiv_2608_25925.closureOrdinal_thetaTwo`,
  `Papers.arxiv_2608_25925.closureOrdinal_thetaTwo_bot`,
  `Papers.arxiv_2608_25925.isLeast_fixedStage_thetaTwo`, `Papers.arxiv_2608_25925.lfp_thetaTwo`,
  `Papers.arxiv_2608_25925.closureOrdinal_and_lfp_thetaTwo`,
  `Papers.arxiv_2608_25925.ofSet_omegaJump_omegaJump_empty_notMem_idealOmegaTwo`: stabilization
  at $A_{\omega \cdot 2}$ with exact closure ordinal $\omega \cdot 2$ and non-membership of
  $0^{(\omega \cdot 2)}$.

## Source correspondence

Corresponds to `jump_closure_turing_ideals.tex` (Sections 4–5,
lines 374–610):

- Section 4, Definition 4.1 (, `\eqref{eq:A-chain}`,
  `\eqref{eq:b-upper}`, `\eqref{eq:b-not-A}`, `\eqref{eq:uniformization}`):
  `uniformizationGate`, `uniformizationGate_def`, `uniformizationGate_of_le`,
  `uniformizationGate_of_not_le`, `le_uniformizationGate`, `monotone_uniformizationGate`,
  `isInflationaryOperator_uniformizationGate`, `uniformizationGateOrderHom`,
  `uniformizationGate_eq_sup_principal_of_le`, `uniformizationGate_self_eq_principal`,
  `chainIdeal`, `chainIdeal_def`, `coe_chainIdeal_of_monotone`, `mem_chainIdeal_of_monotone`,
  `coe_chainIdeal_of_strictMono`, `mem_chainIdeal_of_strictMono`.
- Section 4, Theorem 4.2 (, `\eqref{eq:U-union}`):
  `uniformizationGate_principal_chain_of_strictMono`, `not_ωScottContinuous_uniformizationGate`,
  `not_scottContinuous_uniformizationGate`, `uniformizationGate_chainIdeal_principal_of_strictMono`,
  `iSup_uniformizationGate_chainIdeal_principal`,
  `iUnion_coe_uniformizationGate_chainIdeal_principal`, `uniformizationGate_chainIdeal_self`,
  `not_ωScottContinuous_uniformizationGate_chainIdeal`,
  `not_scottContinuous_uniformizationGate_chainIdeal`, `uniformizationGate_discontinuous`.
- Section 4.1 (`\eqref{eq:omega-jump}`, `\eqref{eq:omega-not-arith}`,
  `\eqref{eq:omega-gate-fires}`, lines 466–520): `chainIdeal_iterate_jump_bot`,
  `omegaJumpZero_notMem_arith`, `omegaGate`, `omegaGate_def`, `monotone_omegaGate`, `le_omegaGate`,
  `isInflationaryOperator_omegaGate`, `not_scottContinuous_omegaGate`,
  `not_ωScottContinuous_omegaGate`, `omegaGate_arith`, `jumpClosure_principal_omegaJumpZero`.
- Section 5 (`\eqref{eq:theta2}`–`\eqref{eq:A-omega2}`, Theorem 5.1 ,
  and line 609): `thetaTwo`, `thetaTwo_def`, `thetaTwo_apply`, `isInflationaryOperator_thetaTwo`,
  `monotone_thetaTwo`, `le_thetaTwo`, `thetaTwoOrderHom`, `thetaTwoOrderHom_def`,
  `thetaTwoOrderHom_apply`, `not_ωScottContinuous_thetaTwo`, `not_scottContinuous_thetaTwo`,
  `transfiniteIter_thetaTwo_natCast`, `transfiniteIter_thetaTwo_omega0`,
  `transfiniteIter_thetaTwo_omega0_add_one`,
  `transfiniteIter_thetaTwo_omega0_add_natCast_add_one`, `idealOmegaTwo`, `idealOmegaTwo_def`,
  `idealOmegaTwo_eq_arithIdeal_omegaJumpZero`, `coe_idealOmegaTwo`, `mem_idealOmegaTwo_iff`,
  `arith_le_idealOmegaTwo`, `transfiniteIter_thetaTwo_omega0_mul_two`,
  `jumpClosure_idealOmegaTwo`, `omegaGate_idealOmegaTwo`, `thetaTwo_idealOmegaTwo`,
  `closureOrdinal_thetaTwo`, `closureOrdinal_thetaTwo_bot`, `isLeast_fixedStage_thetaTwo`,
  `lfp_thetaTwo`, `closureOrdinal_and_lfp_thetaTwo`,
  `ofSet_omegaJump_omegaJump_empty_notMem_idealOmegaTwo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25925

open TuringDegree TuringDegree.Total Order

/-! ### Section 4: Threshold uniformization gates on ideal completions -/

section UniformizationGateSemilattice

variable {P : Type*} [SemilatticeSup P]

/-- The threshold-triggered **limit-uniformization gate** $U_{A, b} : \mathrm{Idl}(P) \to
\mathrm{Idl}(P)$, which adjoins `b` via `Order.Ideal.span` once `A ≤ I` and leaves `I` unchanged
otherwise. -/
noncomputable def uniformizationGate (A : Order.Ideal P) (b : P) (I : Order.Ideal P) :
    Order.Ideal P :=
  @ite _ (A ≤ I) (Classical.propDecidable _)
    (Order.Ideal.span ((I : Set P) ∪ {b}) (I.nonempty.mono Set.subset_union_left)) I

/-- Definitional formula for `uniformizationGate`. -/
theorem uniformizationGate_def (A : Order.Ideal P) (b : P) (I : Order.Ideal P) :
    uniformizationGate A b I =
      @ite _ (A ≤ I) (Classical.propDecidable _)
        (Order.Ideal.span ((I : Set P) ∪ {b}) (I.nonempty.mono Set.subset_union_left)) I := rfl

/-- When `A ≤ I`, `uniformizationGate A b I` equals the ideal generated by `(I : Set P) ∪ {b}`. -/
theorem uniformizationGate_of_le {A I : Order.Ideal P} (b : P) (h : A ≤ I) :
    uniformizationGate A b I =
      Order.Ideal.span ((I : Set P) ∪ {b}) (I.nonempty.mono Set.subset_union_left) := by
  rw [uniformizationGate_def, ite_eq_left h]

/-- When `¬ A ≤ I`, `uniformizationGate A b I` leaves `I` unchanged. -/
theorem uniformizationGate_of_not_le {A I : Order.Ideal P} (b : P) (h : ¬ A ≤ I) :
    uniformizationGate A b I = I := by
  rw [uniformizationGate_def, ite_eq_right h]

/-- `uniformizationGate A b` is extensive (`I ≤ uniformizationGate A b I`). -/
theorem le_uniformizationGate (A : Order.Ideal P) (b : P) (I : Order.Ideal P) :
    I ≤ uniformizationGate A b I := by
  by_cases h : A ≤ I
  · rw [uniformizationGate_of_le b h]
    exact Set.subset_union_left.trans (Order.Ideal.subset_span _)
  · rw [uniformizationGate_of_not_le b h]

/-- `uniformizationGate A b` is monotone on `Order.Ideal P`. -/
@[mono]
theorem monotone_uniformizationGate (A : Order.Ideal P) (b : P) :
    Monotone (uniformizationGate A b) := by
  intro I J hIJ
  by_cases hAI : A ≤ I
  · rw [uniformizationGate_of_le b hAI, uniformizationGate_of_le b (hAI.trans hIJ),
      Order.Ideal.span_le_iff]
    exact (Set.union_subset_union_left {b} hIJ).trans (Order.Ideal.subset_span _)
  · rw [uniformizationGate_of_not_le b hAI]
    exact hIJ.trans (le_uniformizationGate A b J)

/-- `uniformizationGate A b` is an inflationary operator on `Order.Ideal P`. -/
theorem isInflationaryOperator_uniformizationGate (A : Order.Ideal P) (b : P) :
    Order.IsInflationaryOperator (uniformizationGate A b) :=
  ⟨monotone_uniformizationGate A b, le_uniformizationGate A b⟩

/-- Bundled `OrderHom` packaging `uniformizationGate A b`. -/
noncomputable def uniformizationGateOrderHom (A : Order.Ideal P) (b : P) :
    Order.Ideal P →o Order.Ideal P where
  toFun := uniformizationGate A b
  monotone' := monotone_uniformizationGate A b

/-- Definitional formula for `uniformizationGateOrderHom`. -/
theorem uniformizationGateOrderHom_def (A : Order.Ideal P) (b : P) :
    uniformizationGateOrderHom A b =
      ⟨uniformizationGate A b, monotone_uniformizationGate A b⟩ := rfl

/-- Evaluation of `uniformizationGateOrderHom` equals `uniformizationGate`. -/
@[simp, grind =]
theorem uniformizationGateOrderHom_apply (A : Order.Ideal P) (b : P) (I : Order.Ideal P) :
    uniformizationGateOrderHom A b I = uniformizationGate A b I := rfl

end UniformizationGateSemilattice

section UniformizationGateOrderBot

variable {P : Type*} [SemilatticeSup P] [OrderBot P]

/-- When `A ≤ I`, `uniformizationGate A b I` equals `I ⊔ Order.Ideal.principal b`. -/
theorem uniformizationGate_eq_sup_principal_of_le {A I : Order.Ideal P} (b : P) (h : A ≤ I) :
    uniformizationGate A b I = I ⊔ Order.Ideal.principal b := by
  rw [uniformizationGate_of_le b h, Order.Ideal.span_union_singleton]

/-- If `b` is an upper bound of `A` (`∀ x ∈ A, x ≤ b`), then evaluating
`uniformizationGate A b` at `A` yields `Order.Ideal.principal b`. -/
theorem uniformizationGate_self_eq_principal {A : Order.Ideal P} {b : P} (hb : ∀ x ∈ A, x ≤ b) :
    uniformizationGate A b A = Order.Ideal.principal b := by
  rw [uniformizationGate_eq_sup_principal_of_le b le_rfl]
  exact sup_eq_right.mpr fun x hx ↦ Order.Ideal.mem_principal.mpr (hb x hx)

/-- Along a strictly increasing sequence `a : ℕ → P`, the gate triggered by
`A = ⨆ k, Order.Ideal.principal (a k)` fixes every finite stage `Order.Ideal.principal (a n)`. -/
theorem uniformizationGate_principal_chain_of_strictMono {a : ℕ → P} (ha : StrictMono a) (b : P)
    (n : ℕ) :
    uniformizationGate (⨆ k, Order.Ideal.principal (a k)) b (Order.Ideal.principal (a n)) =
      Order.Ideal.principal (a n) := by
  refine uniformizationGate_of_not_le b fun hle ↦ ?_
  have hsucc : Order.Ideal.principal (a (n + 1)) ≤ Order.Ideal.principal (a n) :=
    (le_iSup (fun k ↦ Order.Ideal.principal (a k)) (n + 1)).trans hle
  exact (ha (Nat.lt_succ_self n)).not_ge (Order.Ideal.principal_le_principal_iff.mp hsucc)

/-- **Discontinuity of Limit-Uniformization Gates ($\omega$-Scott Form)**: if `a : ℕ → P` is
strictly increasing and `b ∉ ⨆ k, Order.Ideal.principal (a k)`, then
`uniformizationGate (⨆ k, Order.Ideal.principal (a k)) b` is not $\omega$-Scott-continuous. -/
theorem not_ωScottContinuous_uniformizationGate {a : ℕ → P} (ha : StrictMono a) {b : P}
    (hb : b ∉ (⨆ k, Order.Ideal.principal (a k) : Order.Ideal P)) :
    ¬ OmegaCompletePartialOrder.ωScottContinuous
        (uniformizationGate (⨆ k, Order.Ideal.principal (a k)) b) := by
  intro hcont
  let A : Order.Ideal P := ⨆ k, Order.Ideal.principal (a k)
  let c : OmegaCompletePartialOrder.Chain (Order.Ideal P) :=
    { toFun := fun n ↦ Order.Ideal.principal (a n)
      monotone' := fun _ _ hmn ↦ Order.Ideal.principal_le_principal_iff.mpr (ha.monotone hmn) }
  have hω : OmegaCompletePartialOrder.ωSup c = A := rfl
  have hmap : c.map ⟨uniformizationGate A b, hcont.monotone⟩ = c :=
    OmegaCompletePartialOrder.Chain.ext <| funext fun n ↦
      uniformizationGate_principal_chain_of_strictMono ha b n
  have heq : uniformizationGate A b A = A := by
    calc uniformizationGate A b A = uniformizationGate A b (OmegaCompletePartialOrder.ωSup c) := rfl
      _ = OmegaCompletePartialOrder.ωSup (c.map ⟨uniformizationGate A b, hcont.monotone⟩) :=
          hcont.map_ωSup c
      _ = OmegaCompletePartialOrder.ωSup c := by rw [hmap]
      _ = A := hω
  rw [uniformizationGate_eq_sup_principal_of_le b le_rfl] at heq
  have hbA : b ∈ A := heq ▸ le_sup_right (a := A) Order.Ideal.mem_principal_self
  exact hb hbA

/-- **Discontinuity of Limit-Uniformization Gates (Scott Form)**: if `a : ℕ → P` is strictly
increasing and `b ∉ ⨆ k, Order.Ideal.principal (a k)`, then
`uniformizationGate (⨆ k, Order.Ideal.principal (a k)) b` is not Scott-continuous. -/
theorem not_scottContinuous_uniformizationGate {a : ℕ → P} (ha : StrictMono a) {b : P}
    (hb : b ∉ (⨆ k, Order.Ideal.principal (a k) : Order.Ideal P)) :
    ¬ ScottContinuous (uniformizationGate (⨆ k, Order.Ideal.principal (a k)) b) :=
  fun h ↦ not_ωScottContinuous_uniformizationGate ha hb h.ωScottContinuous

end UniformizationGateOrderBot

/-! ### Chain ideals and discontinuity on Turing degrees -/

/-- The **chain ideal** $A = \bigsqcup_{n \in \mathbb{N}} {\downarrow} a_n$ generated by an
$\mathbb{N}$-indexed sequence `a : ℕ → TuringDegree.Total`. -/
noncomputable def chainIdeal (a : ℕ → TuringDegree.Total) : Order.Ideal TuringDegree.Total :=
  ⨆ n : ℕ, Order.Ideal.principal (a n)

/-- Definitional formula for `chainIdeal`. -/
theorem chainIdeal_def (a : ℕ → TuringDegree.Total) :
    chainIdeal a = ⨆ n : ℕ, Order.Ideal.principal (a n) := rfl

/-- For a monotone sequence `a : ℕ → TuringDegree.Total`, the carrier set of `chainIdeal a` is
the union $\bigcup_{n \in \mathbb{N}} {\downarrow} a_n$. -/
theorem coe_chainIdeal_of_monotone {a : ℕ → TuringDegree.Total} (ha : Monotone a) :
    (chainIdeal a : Set TuringDegree.Total) = ⋃ n : ℕ, Set.Iic (a n) :=
  Order.Ideal.coe_iSup_principal_of_monotone ha

/-- Membership in `chainIdeal a` for a monotone sequence `a : ℕ → TuringDegree.Total` holds if
and only if `d ≤ a n` for some `n : ℕ`. -/
theorem mem_chainIdeal_of_monotone {a : ℕ → TuringDegree.Total} (ha : Monotone a)
    {d : TuringDegree.Total} :
    d ∈ chainIdeal a ↔ ∃ n : ℕ, d ≤ a n :=
  Order.Ideal.mem_iSup_principal_of_monotone ha

/-- For a strictly increasing sequence `a : ℕ → TuringDegree.Total`, the carrier set of
`chainIdeal a` equals $\bigcup_{n \in \mathbb{N}} {\downarrow} a_n$. -/
theorem coe_chainIdeal_of_strictMono {a : ℕ → TuringDegree.Total} (ha : StrictMono a) :
    (chainIdeal a : Set TuringDegree.Total) = ⋃ n : ℕ, Set.Iic (a n) :=
  coe_chainIdeal_of_monotone ha.monotone

/-- Membership in `chainIdeal a` for a strictly increasing sequence `a : ℕ → TuringDegree.Total`
holds if and only if `d ≤ a n` for some `n : ℕ`. -/
theorem mem_chainIdeal_of_strictMono {a : ℕ → TuringDegree.Total} (ha : StrictMono a)
    {d : TuringDegree.Total} :
    d ∈ chainIdeal a ↔ ∃ n : ℕ, d ≤ a n :=
  mem_chainIdeal_of_monotone ha.monotone

/-- Along a strictly increasing sequence `a : ℕ → TuringDegree.Total`, the uniformization gate
`uniformizationGate (chainIdeal a) b` leaves every finite stage `Order.Ideal.principal (a n)`
unchanged. -/
theorem uniformizationGate_chainIdeal_principal_of_strictMono {a : ℕ → TuringDegree.Total}
    (ha : StrictMono a) (b : TuringDegree.Total) (n : ℕ) :
    uniformizationGate (chainIdeal a) b (Order.Ideal.principal (a n)) =
      Order.Ideal.principal (a n) :=
  uniformizationGate_principal_chain_of_strictMono ha b n

/-- Along a strictly increasing sequence `a : ℕ → TuringDegree.Total`, the supremum of
`uniformizationGate (chainIdeal a) b (principal (a n))` over `n : ℕ` equals `chainIdeal a`. -/
theorem iSup_uniformizationGate_chainIdeal_principal {a : ℕ → TuringDegree.Total}
    (ha : StrictMono a) (b : TuringDegree.Total) :
    (⨆ n : ℕ, uniformizationGate (chainIdeal a) b (Order.Ideal.principal (a n))) =
      chainIdeal a := by
  simp_rw [uniformizationGate_chainIdeal_principal_of_strictMono ha b, chainIdeal_def]

/-- Along a strictly increasing sequence `a : ℕ → TuringDegree.Total`, the set-theoretic union of
`uniformizationGate (chainIdeal a) b (principal (a n))` over `n : ℕ` equals the carrier of
`chainIdeal a`. -/
theorem iUnion_coe_uniformizationGate_chainIdeal_principal {a : ℕ → TuringDegree.Total}
    (ha : StrictMono a) (b : TuringDegree.Total) :
    (⋃ n : ℕ,
      (uniformizationGate (chainIdeal a) b (Order.Ideal.principal (a n)) :
        Set TuringDegree.Total)) =
      (chainIdeal a : Set TuringDegree.Total) := by
  simp_rw [uniformizationGate_chainIdeal_principal_of_strictMono ha b,
    coe_chainIdeal_of_strictMono ha]
  rfl

/-- If `a : ℕ → TuringDegree.Total` is strictly increasing and `b` bounds every `a n` from above,
evaluating `uniformizationGate (chainIdeal a) b` at `chainIdeal a` produces
`Order.Ideal.principal b`. -/
theorem uniformizationGate_chainIdeal_self {a : ℕ → TuringDegree.Total} {b : TuringDegree.Total}
    (ha : StrictMono a) (hb_upper : ∀ n : ℕ, a n ≤ b) :
    uniformizationGate (chainIdeal a) b (chainIdeal a) = Order.Ideal.principal b := by
  refine uniformizationGate_self_eq_principal fun d hd ↦ ?_
  obtain ⟨n, hdn⟩ := (mem_chainIdeal_of_strictMono ha).mp hd
  exact hdn.trans (hb_upper n)

/-- If `a : ℕ → TuringDegree.Total` is strictly increasing and `b ∉ chainIdeal a`, then
`uniformizationGate (chainIdeal a) b` is not $\omega$-Scott-continuous. -/
theorem not_ωScottContinuous_uniformizationGate_chainIdeal {a : ℕ → TuringDegree.Total}
    {b : TuringDegree.Total} (ha : StrictMono a) (hb_notMem : b ∉ chainIdeal a) :
    ¬ OmegaCompletePartialOrder.ωScottContinuous (uniformizationGate (chainIdeal a) b) :=
  not_ωScottContinuous_uniformizationGate ha hb_notMem

/-- If `a : ℕ → TuringDegree.Total` is strictly increasing and `b ∉ chainIdeal a`, then
`uniformizationGate (chainIdeal a) b` is not Scott-continuous. -/
theorem not_scottContinuous_uniformizationGate_chainIdeal {a : ℕ → TuringDegree.Total}
    {b : TuringDegree.Total} (ha : StrictMono a) (hb_notMem : b ∉ chainIdeal a) :
    ¬ ScottContinuous (uniformizationGate (chainIdeal a) b) :=
  not_scottContinuous_uniformizationGate ha hb_notMem

/-- **Limit Uniformization Is Discontinuous**: for any strictly increasing sequence
`a : ℕ → TuringDegree.Total` and degree `b : TuringDegree.Total` satisfying `∀ n, a n ≤ b` and
`b ∉ chainIdeal a`, the uniformization gate `uniformizationGate (chainIdeal a) b` is monotone and
inflationary, yet fails to be Scott-continuous. -/
theorem uniformizationGate_discontinuous {a : ℕ → TuringDegree.Total} {b : TuringDegree.Total}
    (ha : StrictMono a) (hb_upper : ∀ n : ℕ, a n ≤ b) (hb_notMem : b ∉ chainIdeal a) :
    Monotone (uniformizationGate (chainIdeal a) b) ∧
      (∀ I, I ≤ uniformizationGate (chainIdeal a) b I) ∧
        ¬ ScottContinuous (uniformizationGate (chainIdeal a) b) := by
  let U := uniformizationGate (chainIdeal a) b
  refine ⟨monotone_uniformizationGate (chainIdeal a) b,
    le_uniformizationGate (chainIdeal a) b, fun hcont ↦ ?_⟩
  let 𝒟 : Set (Order.Ideal TuringDegree.Total) :=
    Set.range fun n : ℕ ↦ Order.Ideal.principal (a n)
  have hmono : Monotone fun n : ℕ ↦ Order.Ideal.principal (a n) :=
    fun _ _ hmn ↦ Order.Ideal.principal_le_principal_iff.mpr (ha.monotone hmn)
  have hlubA : IsLUB 𝒟 (chainIdeal a) := isLUB_iSup
  have himg : U '' 𝒟 = 𝒟 := by
    rw [← Set.range_comp]
    exact congrArg Set.range
      (funext fun n ↦ uniformizationGate_chainIdeal_principal_of_strictMono ha b n)
  have hlubU : IsLUB 𝒟 (Order.Ideal.principal b) := by
    have h := hcont (Set.range_nonempty _) hmono.directed_le.directedOn_range hlubA
    rwa [himg, uniformizationGate_chainIdeal_self ha hb_upper] at h
  have heq : Order.Ideal.principal b = chainIdeal a := hlubU.unique hlubA
  exact hb_notMem (heq ▸ Order.Ideal.mem_principal_self)

/-! ### Subsection 4.1: The $\omega$-jump gate $U_\omega$ -/

/-- The chain ideal generated by the finite jump iterates `n ↦ jump^[n] ⊥` coincides with the
arithmetical ideal `arith`. -/
theorem chainIdeal_iterate_jump_bot :
    chainIdeal (fun n ↦ TuringDegree.Total.jump^[n] ⊥) = arith := by
  rw [arith_eq_arithIdeal_bot, chainIdeal_def, arithIdeal_def]

/-- The $\omega$-jump degree `omegaJumpZero` does not belong to `arith`. -/
theorem omegaJumpZero_notMem_arith : omegaJumpZero ∉ arith := by
  rw [mem_arith_iff]
  exact not_isArithmetical_omegaJumpZero

/-- The **$\omega$-jump uniformization gate** $U_\omega : \mathrm{Idl}(\mathcal{D}_T) \to
\mathrm{Idl}(\mathcal{D}_T)$, adjoining `omegaJumpZero` once an ideal contains `arith`. -/
noncomputable def omegaGate :
    Order.Ideal TuringDegree.Total → Order.Ideal TuringDegree.Total :=
  uniformizationGate arith omegaJumpZero

/-- Definitional formula for `omegaGate`. -/
theorem omegaGate_def : omegaGate = uniformizationGate arith omegaJumpZero := rfl

private lemma omegaGate_discontinuous_triple :
    Monotone omegaGate ∧ (∀ I, I ≤ omegaGate I) ∧ ¬ ScottContinuous omegaGate := by
  rw [omegaGate_def, ← chainIdeal_iterate_jump_bot]
  exact uniformizationGate_discontinuous (strictMono_iterate_jump ⊥)
    iterate_jump_bot_le_omegaJumpZero
    (chainIdeal_iterate_jump_bot.symm ▸ omegaJumpZero_notMem_arith)

/-- The $\omega$-jump gate `omegaGate` is monotone on `Order.Ideal TuringDegree.Total`. -/
theorem monotone_omegaGate : Monotone omegaGate :=
  omegaGate_discontinuous_triple.1

/-- Every Turing ideal `I` is contained in `omegaGate I`. -/
theorem le_omegaGate (I : Order.Ideal TuringDegree.Total) : I ≤ omegaGate I :=
  omegaGate_discontinuous_triple.2.1 I

/-- `omegaGate` is an inflationary operator on `Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_omegaGate : Order.IsInflationaryOperator omegaGate :=
  ⟨monotone_omegaGate, le_omegaGate⟩

/-- The $\omega$-jump gate `omegaGate` is not Scott-continuous. -/
theorem not_scottContinuous_omegaGate : ¬ ScottContinuous omegaGate :=
  omegaGate_discontinuous_triple.2.2

/-- The $\omega$-jump gate `omegaGate` is not $\omega$-Scott-continuous. -/
theorem not_ωScottContinuous_omegaGate :
    ¬ OmegaCompletePartialOrder.ωScottContinuous omegaGate := by
  rw [omegaGate_def, ← chainIdeal_iterate_jump_bot]
  exact not_ωScottContinuous_uniformizationGate_chainIdeal (strictMono_iterate_jump ⊥)
    (chainIdeal_iterate_jump_bot.symm ▸ omegaJumpZero_notMem_arith)

/-- Evaluating `omegaGate` at `arith` fires the gate and produces
`Order.Ideal.principal omegaJumpZero`. -/
@[simp]
theorem omegaGate_arith : omegaGate arith = Order.Ideal.principal omegaJumpZero := by
  rw [omegaGate_def, ← chainIdeal_iterate_jump_bot]
  exact uniformizationGate_chainIdeal_self (strictMono_iterate_jump ⊥)
    iterate_jump_bot_le_omegaJumpZero

/-- Once `omegaGate` produces `Order.Ideal.principal omegaJumpZero`, applying `jumpClosure`
advances strictly to `Order.Ideal.principal omegaJumpZero.jump`. -/
theorem jumpClosure_principal_omegaJumpZero :
    jumpClosure (Order.Ideal.principal omegaJumpZero) =
      Order.Ideal.principal omegaJumpZero.jump :=
  jumpClosure_principal omegaJumpZero

private lemma arith_le_of_omegaJumpZero_mem {I : Order.Ideal TuringDegree.Total}
    (h : omegaJumpZero ∈ I) : arith ≤ I := by
  intro d hd
  rw [arith_eq_arithIdeal_bot, mem_arithIdeal_iff] at hd
  obtain ⟨m, hdm⟩ := hd
  exact I.lower (hdm.trans (iterate_jump_bot_le_omegaJumpZero m)) h

private lemma omegaGate_eq_self_of_mem {I : Order.Ideal TuringDegree.Total}
    (h : omegaJumpZero ∈ I) : omegaGate I = I := by
  rw [omegaGate_def,
    uniformizationGate_eq_sup_principal_of_le omegaJumpZero
      (arith_le_of_omegaJumpZero_mem h)]
  exact sup_eq_left.mpr (Order.Ideal.principal_le_iff.mpr h)

/-! ### Section 5: The composite operator $\Theta_2 = U_\omega \circ \Gamma$ and closure ordinal
$\omega \cdot 2$ -/

/-- The **two-block jump-and-uniformization operator**
$\Theta_2 = U_\omega \circ \Gamma : \mathrm{Idl}(\mathcal{D}_T) \to \mathrm{Idl}(\mathcal{D}_T)$. -/
noncomputable def thetaTwo :
    Order.Ideal TuringDegree.Total → Order.Ideal TuringDegree.Total :=
  omegaGate ∘ jumpClosure

/-- Definitional formula for `thetaTwo`. -/
theorem thetaTwo_def : thetaTwo = omegaGate ∘ jumpClosure := rfl

/-- Evaluation formula for `thetaTwo`. -/
@[simp]
theorem thetaTwo_apply (I : Order.Ideal TuringDegree.Total) :
    thetaTwo I = omegaGate (jumpClosure I) := rfl

/-- `thetaTwo` is an inflationary operator on `Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_thetaTwo : Order.IsInflationaryOperator thetaTwo :=
  isInflationaryOperator_omegaGate.comp isInflationaryOperator_jumpClosure

/-- `thetaTwo` is monotone on `Order.Ideal TuringDegree.Total`. -/
theorem monotone_thetaTwo : Monotone thetaTwo :=
  isInflationaryOperator_thetaTwo.monotone

/-- Every Turing ideal `I` is contained in `thetaTwo I`. -/
theorem le_thetaTwo (I : Order.Ideal TuringDegree.Total) : I ≤ thetaTwo I :=
  isInflationaryOperator_thetaTwo.le_apply I

/-- Bundled `OrderHom` packaging `thetaTwo`. -/
noncomputable def thetaTwoOrderHom :
    Order.Ideal TuringDegree.Total →o Order.Ideal TuringDegree.Total where
  toFun := thetaTwo
  monotone' := monotone_thetaTwo

/-- Definitional formula for `thetaTwoOrderHom`. -/
theorem thetaTwoOrderHom_def : thetaTwoOrderHom = ⟨thetaTwo, monotone_thetaTwo⟩ := rfl

/-- Evaluation of `thetaTwoOrderHom` agrees with `thetaTwo`. -/
@[simp, grind =]
theorem thetaTwoOrderHom_apply (I : Order.Ideal TuringDegree.Total) :
    thetaTwoOrderHom I = thetaTwo I := rfl

private lemma thetaTwo_principal_iterate_jump_bot (n : ℕ) :
    thetaTwo (Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥)) =
      Order.Ideal.principal (TuringDegree.Total.jump^[n + 1] ⊥) := by
  rw [thetaTwo_apply, jumpClosure_principal, ← Function.iterate_succ_apply' jump n ⊥,
    omegaGate_def, ← chainIdeal_iterate_jump_bot]
  exact uniformizationGate_chainIdeal_principal_of_strictMono (strictMono_iterate_jump ⊥)
    omegaJumpZero (n + 1)

private lemma thetaTwo_iterate_principal_bot (n : ℕ) :
    thetaTwo^[n] (Order.Ideal.principal (⊥ : TuringDegree.Total)) =
      Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, thetaTwo_principal_iterate_jump_bot]

/-- `thetaTwo` is not $\omega$-Scott-continuous on `Order.Ideal TuringDegree.Total`. -/
theorem not_ωScottContinuous_thetaTwo :
    ¬ OmegaCompletePartialOrder.ωScottContinuous thetaTwo := by
  intro hcont
  let c := isInflationaryOperator_thetaTwo.iterateChain
    (Order.Ideal.principal (⊥ : TuringDegree.Total))
  have hc_sup : OmegaCompletePartialOrder.ωSup c = arith := by
    change (⨆ n : ℕ, thetaTwo^[n] (Order.Ideal.principal ⊥)) = arith
    simp_rw [thetaTwo_iterate_principal_bot]
    exact chainIdeal_iterate_jump_bot
  have hle : OmegaCompletePartialOrder.ωSup (c.map ⟨thetaTwo, hcont.monotone⟩) ≤ arith :=
    OmegaCompletePartialOrder.ωSup_le _ _ fun n ↦ by
      change thetaTwo (thetaTwo^[n] (Order.Ideal.principal ⊥)) ≤ arith
      rw [thetaTwo_iterate_principal_bot, thetaTwo_principal_iterate_jump_bot,
        ← chainIdeal_iterate_jump_bot]
      exact le_iSup (fun k : ℕ ↦ Order.Ideal.principal (TuringDegree.Total.jump^[k] ⊥)) (n + 1)
  have hθ : thetaTwo arith ≤ arith :=
    calc thetaTwo arith = thetaTwo (OmegaCompletePartialOrder.ωSup c) := by rw [hc_sup]
      _ = OmegaCompletePartialOrder.ωSup (c.map ⟨thetaTwo, hcont.monotone⟩) := hcont.map_ωSup c
      _ ≤ arith := hle
  rw [thetaTwo_apply, jumpClosure_arith, omegaGate_arith, Order.Ideal.principal_le_iff] at hθ
  exact omegaJumpZero_notMem_arith hθ

/-- `thetaTwo` is not Scott-continuous on `Order.Ideal TuringDegree.Total`. -/
theorem not_scottContinuous_thetaTwo : ¬ ScottContinuous thetaTwo :=
  fun hcont ↦ not_ωScottContinuous_thetaTwo hcont.ωScottContinuous

/-! ### Transfinite stage identities for $\Theta_2$ below $\omega \cdot 2$ -/

/-- At every finite stage `n : ℕ`, transfinite iteration of `thetaTwo` from
`Order.Ideal.principal ⊥` equals `Order.Ideal.principal (jump^[n] ⊥)`. -/
theorem transfiniteIter_thetaTwo_natCast (n : ℕ) :
    Order.transfiniteIter thetaTwo (Order.Ideal.principal ⊥) n =
      Order.Ideal.principal (TuringDegree.Total.jump^[n] ⊥) := by
  rw [Order.transfiniteIter_natCast, thetaTwo_iterate_principal_bot]

/-- At stage `Ordinal.omega0`, transfinite iteration of `thetaTwo` from `Order.Ideal.principal ⊥`
reaches `arith`. -/
theorem transfiniteIter_thetaTwo_omega0 :
    Order.transfiniteIter thetaTwo (Order.Ideal.principal ⊥) Ordinal.omega0 = arith := by
  rw [Order.transfiniteIter_omega0]
  simp_rw [thetaTwo_iterate_principal_bot]
  exact chainIdeal_iterate_jump_bot

/-- At stage `Ordinal.omega0 + 1`, `omegaGate` fires on `arith` and transfinite iteration of
`thetaTwo` reaches `Order.Ideal.principal omegaJumpZero`. -/
theorem transfiniteIter_thetaTwo_omega0_add_one :
    Order.transfiniteIter thetaTwo (Order.Ideal.principal ⊥) (Ordinal.omega0 + 1) =
      Order.Ideal.principal omegaJumpZero := by
  rw [Order.transfiniteIter_add_one, transfiniteIter_thetaTwo_omega0, thetaTwo_apply,
    jumpClosure_arith, omegaGate_arith]

/-- Through the second $\omega$-block (`n : ℕ`), stage `Ordinal.omega0 + n + 1` of `thetaTwo` from
`Order.Ideal.principal ⊥` equals `Order.Ideal.principal (jump^[n] omegaJumpZero)`. -/
theorem transfiniteIter_thetaTwo_omega0_add_natCast_add_one (n : ℕ) :
    Order.transfiniteIter thetaTwo (Order.Ideal.principal ⊥) (Ordinal.omega0 + n + 1) =
      Order.Ideal.principal (TuringDegree.Total.jump^[n] omegaJumpZero) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, add_zero, Function.iterate_zero_apply] using
      transfiniteIter_thetaTwo_omega0_add_one
  | succ k ih =>
    rw [Nat.cast_add_one, ← add_assoc, Order.transfiniteIter_add_one, ih, thetaTwo_apply,
      jumpClosure_principal, ← Function.iterate_succ_apply' jump k omegaJumpZero]
    exact omegaGate_eq_self_of_mem
      (Order.Ideal.mem_principal.mpr (iterate_jump_le_iff.mpr (Nat.zero_le (k + 1))))

/-! ### Stabilization at $A_{\omega \cdot 2}$ and exact closure ordinal $\omega \cdot 2$ -/

/-- The **second-block limit ideal** $A_{\omega \cdot 2} = \bigsqcup_{n \in \mathbb{N}}
{\downarrow} 0^{(\omega + n)}$ generated by finite jump iterates of `omegaJumpZero`. -/
noncomputable def idealOmegaTwo : Order.Ideal TuringDegree.Total :=
  ⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] omegaJumpZero)

/-- Definitional formula for `idealOmegaTwo`. -/
theorem idealOmegaTwo_def :
    idealOmegaTwo =
      ⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] omegaJumpZero) := rfl

/-- `idealOmegaTwo` coincides with the relative arithmetical ideal `arithIdeal omegaJumpZero`. -/
theorem idealOmegaTwo_eq_arithIdeal_omegaJumpZero :
    idealOmegaTwo = arithIdeal omegaJumpZero := rfl

/-- Carrier set of `idealOmegaTwo` as $\bigcup_{n \in \mathbb{N}} {\downarrow} 0^{(\omega + n)}$. -/
theorem coe_idealOmegaTwo :
    (idealOmegaTwo : Set TuringDegree.Total) =
      ⋃ n : ℕ, Set.Iic (TuringDegree.Total.jump^[n] omegaJumpZero) := by
  rw [idealOmegaTwo_eq_arithIdeal_omegaJumpZero, coe_arithIdeal]

/-- Membership characterization for `idealOmegaTwo`: `d ∈ idealOmegaTwo` holds if and only if
`d ≤ jump^[n] omegaJumpZero` for some `n : ℕ`. -/
@[simp, grind =]
theorem mem_idealOmegaTwo_iff {d : TuringDegree.Total} :
    d ∈ idealOmegaTwo ↔ ∃ n : ℕ, d ≤ TuringDegree.Total.jump^[n] omegaJumpZero := by
  rw [idealOmegaTwo_eq_arithIdeal_omegaJumpZero, mem_arithIdeal_iff]

/-- The arithmetical ideal `arith` is contained in `idealOmegaTwo`. -/
theorem arith_le_idealOmegaTwo : arith ≤ idealOmegaTwo :=
  arith_le_of_omegaJumpZero_mem (mem_idealOmegaTwo_iff.mpr ⟨0, le_rfl⟩)

private lemma omega0_mul_two : Ordinal.omega0 * 2 = Ordinal.omega0 + Ordinal.omega0 := by
  rw [← one_add_one_eq_two, mul_add_one, mul_one]

private lemma lt_omega0_mul_two_cases {α : Ordinal} (hα : α < Ordinal.omega0 * 2) :
    (∃ n : ℕ, α = n) ∨ α = Ordinal.omega0 ∨ ∃ n : ℕ, α = Ordinal.omega0 + n + 1 := by
  rw [omega0_mul_two] at hα
  rcases lt_or_ge α Ordinal.omega0 with hlt | hge
  · exact Or.inl (Ordinal.lt_omega0.mp hlt)
  · have hsub : α - Ordinal.omega0 < Ordinal.omega0 :=
      (Ordinal.sub_lt_of_le hge).mpr hα
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hsub
    have hα_eq : α = Ordinal.omega0 + m := by
      rw [← hm, Ordinal.add_sub_cancel_of_le hge]
    rcases m with _ | n
    · exact Or.inr (Or.inl (by simpa using hα_eq))
    · refine Or.inr (Or.inr ⟨n, ?_⟩)
      rw [hα_eq, Nat.cast_add_one, ← add_assoc]

/-- At stage `Ordinal.omega0 * 2`, transfinite iteration of `thetaTwo` from
`Order.Ideal.principal ⊥` equals `idealOmegaTwo`. -/
theorem transfiniteIter_thetaTwo_omega0_mul_two :
    Order.transfiniteIter thetaTwo (Order.Ideal.principal ⊥) (Ordinal.omega0 * 2) =
      idealOmegaTwo := by
  have hlim : Order.IsSuccLimit (Ordinal.omega0 * 2) := by
    rw [omega0_mul_two]
    exact Ordinal.isSuccLimit_add Ordinal.omega0 Ordinal.isSuccLimit_omega0
  rw [Order.transfiniteIter_of_isSuccLimit thetaTwo (Order.Ideal.principal ⊥) hlim]
  refine le_antisymm (iSup_le fun β ↦ ?_) (iSup_le fun n ↦ ?_)
  · rcases lt_omega0_mul_two_cases β.2 with ⟨n, hβ⟩ | hβ | ⟨n, hβ⟩
    · rw [hβ, transfiniteIter_thetaTwo_natCast]
      exact (le_iSup (fun k : ℕ ↦ Order.Ideal.principal (TuringDegree.Total.jump^[k] ⊥)) n).trans
        (chainIdeal_iterate_jump_bot.le.trans arith_le_idealOmegaTwo)
    · rw [hβ, transfiniteIter_thetaTwo_omega0]
      exact arith_le_idealOmegaTwo
    · rw [hβ, transfiniteIter_thetaTwo_omega0_add_natCast_add_one]
      exact le_iSup
        (fun k : ℕ ↦ Order.Ideal.principal (TuringDegree.Total.jump^[k] omegaJumpZero)) n
  · have hn_lt : Ordinal.omega0 + n + 1 < Ordinal.omega0 * 2 := by
      rw [omega0_mul_two, add_assoc, ← Nat.cast_add_one]
      exact (add_lt_add_iff_left Ordinal.omega0).mpr (Ordinal.natCast_lt_omega0 (n + 1))
    simpa only [transfiniteIter_thetaTwo_omega0_add_natCast_add_one] using
      le_iSup (fun β : Set.Iio (Ordinal.omega0 * 2) ↦
        Order.transfiniteIter thetaTwo (Order.Ideal.principal ⊥) β.1) ⟨_, hn_lt⟩

/-- `idealOmegaTwo` is closed under `jumpClosure`. -/
theorem jumpClosure_idealOmegaTwo : jumpClosure idealOmegaTwo = idealOmegaTwo := by
  rw [idealOmegaTwo_eq_arithIdeal_omegaJumpZero, jumpClosure_arithIdeal]

/-- `idealOmegaTwo` is fixed by `omegaGate`. -/
theorem omegaGate_idealOmegaTwo : omegaGate idealOmegaTwo = idealOmegaTwo :=
  omegaGate_eq_self_of_mem (mem_idealOmegaTwo_iff.mpr ⟨0, le_rfl⟩)

/-- `idealOmegaTwo` is a fixed point of `thetaTwo`. -/
theorem thetaTwo_idealOmegaTwo : thetaTwo idealOmegaTwo = idealOmegaTwo := by
  rw [thetaTwo_apply, jumpClosure_idealOmegaTwo, omegaGate_idealOmegaTwo]

private lemma thetaTwo_principal_ne_self (d : TuringDegree.Total) :
    thetaTwo (Order.Ideal.principal d) ≠ Order.Ideal.principal d := by
  intro h
  have hle : Order.Ideal.principal d.jump ≤ thetaTwo (Order.Ideal.principal d) := by
    rw [thetaTwo_apply, ← jumpClosure_principal]
    exact le_omegaGate _
  rw [h, Order.Ideal.principal_le_principal_iff] at hle
  exact (lt_jump d).not_ge hle

/-- **Closure Ordinal of $\Theta_2$**: starting from `Order.Ideal.principal ⊥`, the closure ordinal
of `thetaTwo` is `Ordinal.omega0 * 2`. -/
theorem closureOrdinal_thetaTwo :
    Order.closureOrdinal thetaTwo (Order.Ideal.principal ⊥) = Ordinal.omega0 * 2 := by
  rw [isInflationaryOperator_thetaTwo.closureOrdinal_eq_iff]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [Function.IsFixedPt, transfiniteIter_thetaTwo_omega0_mul_two]
    exact thetaTwo_idealOmegaTwo
  · rcases lt_omega0_mul_two_cases hα with ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩
    · rw [Function.IsFixedPt, transfiniteIter_thetaTwo_natCast]
      exact thetaTwo_principal_ne_self _
    · rw [Function.IsFixedPt, transfiniteIter_thetaTwo_omega0, thetaTwo_apply, jumpClosure_arith,
        omegaGate_arith]
      intro h
      exact omegaJumpZero_notMem_arith (h ▸ Order.Ideal.mem_principal_self)
    · rw [Function.IsFixedPt, transfiniteIter_thetaTwo_omega0_add_natCast_add_one]
      exact thetaTwo_principal_ne_self _

/-- Starting from `⊥ : Order.Ideal TuringDegree.Total`, the closure ordinal of `thetaTwo` equals
`Ordinal.omega0 * 2`. -/
theorem closureOrdinal_thetaTwo_bot :
    Order.closureOrdinal thetaTwo ⊥ = Ordinal.omega0 * 2 := by
  rw [← Order.Ideal.principal_bot, closureOrdinal_thetaTwo]

/-- `Ordinal.omega0 * 2` is the least ordinal stage at which transfinite iteration of `thetaTwo`
from `Order.Ideal.principal ⊥` reaches a fixed point. -/
theorem isLeast_fixedStage_thetaTwo :
    IsLeast
      {α : Ordinal |
        Function.IsFixedPt thetaTwo
          (Order.transfiniteIter thetaTwo (Order.Ideal.principal ⊥) α)}
      (Ordinal.omega0 * 2) := by
  rw [← closureOrdinal_thetaTwo]
  exact isInflationaryOperator_thetaTwo.isLeast_closureOrdinal (Order.Ideal.principal ⊥)

private lemma thetaTwoOrderHom_eq_toOrderHom :
    thetaTwoOrderHom = isInflationaryOperator_thetaTwo.toOrderHom := rfl

/-- The global least fixed point `thetaTwoOrderHom.lfp` equals `idealOmegaTwo`. -/
theorem lfp_thetaTwo : thetaTwoOrderHom.lfp = idealOmegaTwo := by
  rw [thetaTwoOrderHom_eq_toOrderHom,
    ← isInflationaryOperator_thetaTwo.transfiniteIter_closureOrdinal_bot_eq_lfp,
    closureOrdinal_thetaTwo_bot, ← Order.Ideal.principal_bot,
    transfiniteIter_thetaTwo_omega0_mul_two]

/-- **Closure Ordinal and Least Fixed Point of $\Theta_2$**: the closure ordinal of `thetaTwo` from
`Order.Ideal.principal ⊥` is `Ordinal.omega0 * 2`, and `thetaTwoOrderHom.lfp = idealOmegaTwo`. -/
theorem closureOrdinal_and_lfp_thetaTwo :
    Order.closureOrdinal thetaTwo (Order.Ideal.principal ⊥) = Ordinal.omega0 * 2 ∧
      thetaTwoOrderHom.lfp = idealOmegaTwo :=
  ⟨closureOrdinal_thetaTwo, lfp_thetaTwo⟩

/-- The next uniform $\omega$-jump degree `ofSet (∅ : Set ℕ).omegaJump.omegaJump` ($0^{(\omega
\cdot 2)}$) does not belong to `idealOmegaTwo`. -/
theorem ofSet_omegaJump_omegaJump_empty_notMem_idealOmegaTwo :
    TuringDegree.Total.ofSet (∅ : Set ℕ).omegaJump.omegaJump ∉ idealOmegaTwo := by
  rw [idealOmegaTwo_eq_arithIdeal_omegaJumpZero, omegaJumpZero_def, arithIdeal_ofSet,
    mem_arithmeticalIdeal_iff]
  exact not_isArithmeticalIn_ofSet_omegaJump (∅ : Set ℕ).omegaJump

end Papers.arxiv_2608_25925
