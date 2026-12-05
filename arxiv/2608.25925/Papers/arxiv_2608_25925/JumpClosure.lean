module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miara Sung, "Jump Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees",
arXiv:2608.25925 (v1), https://arxiv.org/abs/2608.25925. Original paper copyright (c) 2026 Miara
Sung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Computability.TuringDegree.TotalDegree
public import PaperLib.Order.CompleteLattice.TransfiniteIteration

/-!
# Ideal Completion of the Turing Degrees and the Jump-Closure Fixed Point

This module formalizes Sections 2 and 3 of Miara Sung, *Jump Closure and Limit Uniformization in
the Ideal Completion of the Turing Degrees* (`arXiv:2608.25925v1`):

- **Turing ideals and canonical Scott-continuous lifting**: characterization of order ideals of
  `TuringDegree.Total` as nonempty lower subsets closed under binary joins `⊔`
  (`Papers.arxiv_2608_25925.isIdeal_iff`), together with Scott-continuity and principal-ideal
  extension of `Order.Ideal.map` on partial orders (`idealMap_scottContinuous_and_principal`).
- **The jump-closure operator $\Gamma$**: canonical Scott-continuous lifting `jumpClosure` of
  `TuringDegree.Total.jump` to `Order.Ideal TuringDegree.Total`, principal-ideal action
  `jumpClosure (principal a) = principal a.jump`, inflationarity, and fixed-point characterization
  identifying fixed points of `jumpClosure` with jump-closed Turing ideals
  (`jumpClosure_eq_self_iff`).
- **Relative and global least jump-closed fixed points**: relative arithmetical ideals
  `arithIdeal a = ⨆ n : ℕ, principal (jump^[n] a)`, finite and $\omega$-stage transfinite iterates
  of `jumpClosure` from `principal a`, identification of `arithIdeal a` as the least fixed point
  above `principal a` with exact closure ordinal `Ordinal.omega0`, global least fixed point `arith`
  via Post's theorem, reverse-mathematical $\mathsf{ACA}_0$ $\omega$-model correspondence, and
  absence of principal fixed points.

## Main declarations

- `Papers.arxiv_2608_25925.isIdeal_iff`: join-semilattice characterization of Turing degree
  ideals.
- `Papers.arxiv_2608_25925.idealMap_scottContinuous_and_principal`: Scott-continuity and
  principal-ideal preservation of `Order.Ideal.map`.
- `Papers.arxiv_2608_25925.jumpClosure`, `Papers.arxiv_2608_25925.jumpClosureOrderHom`,
  `Papers.arxiv_2608_25925.scottContinuous_jumpClosure`,
  `Papers.arxiv_2608_25925.ωScottContinuous_jumpClosure`,
  `Papers.arxiv_2608_25925.jumpClosure_principal`,
  `Papers.arxiv_2608_25925.le_jumpClosure`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_jumpClosure`,
  `Papers.arxiv_2608_25925.jumpClosure_eq_self_iff`: the lifted jump-closure operator $\Gamma$.
- `Papers.arxiv_2608_25925.arithIdeal`, `Papers.arxiv_2608_25925.arithIdeal_ofSet`,
  `Papers.arxiv_2608_25925.jumpClosure_iterate_principal`,
  `Papers.arxiv_2608_25925.transfiniteIter_jumpClosure_natCast`,
  `Papers.arxiv_2608_25925.transfiniteIter_jumpClosure_omega0`,
  `Papers.arxiv_2608_25925.jumpClosure_arithIdeal`,
  `Papers.arxiv_2608_25925.isLeast_arithIdeal`,
  `Papers.arxiv_2608_25925.nextFixed_jumpClosure_eq_arithIdeal`,
  `Papers.arxiv_2608_25925.closureOrdinal_jumpClosure_principal`,
  `Papers.arxiv_2608_25925.isLeast_fixedStage_jumpClosure_principal`: Kleene iteration from
  `Order.Ideal.principal a` stabilizing at stage $\omega$ on `arithIdeal a`.
- `Papers.arxiv_2608_25925.arith`, `Papers.arxiv_2608_25925.lfp_jumpClosure`,
  `Papers.arxiv_2608_25925.jumpClosure_arith`,
  `Papers.arxiv_2608_25925.closureOrdinal_jumpClosure_bot`,
  `Papers.arxiv_2608_25925.jumpClosure_eq_self_iff_toOmegaModel`,
  `Papers.arxiv_2608_25925.toOmegaModel_arith`,
  `Papers.arxiv_2608_25925.arith_le_ofOmegaModel_of_isACA0Model`,
  `Papers.arxiv_2608_25925.jumpClosure_principal_ne_self`,
  `Papers.arxiv_2608_25925.not_exists_principal_fixedPt_jumpClosure`: global least fixed point
  $\mathrm{ARITH}$, $\mathsf{ACA}_0$ $\omega$-model bridge, and non-principality of fixed points.

## Source correspondence

Corresponds to `jump_closure_turing_ideals.tex` (Sections 2–3,
lines 146–373):

- Section 2.2, Definition 2.1 (lines 184–190): `isIdeal_iff`.
- Section 2.3, Proposition 2.2 (, `\eqref{eq:ideal-extension}`,
  `\eqref{eq:principal-extension}`): `idealMap_scottContinuous_and_principal`.
- Section 3, Definition 3.1 (, `\eqref{eq:Gamma-principal}`,
  `\eqref{eq:Gamma-inflationary}`): `jumpClosure`, `jumpClosure_def`, `coe_jumpClosure`,
  `mem_jumpClosure_iff`, `monotone_jumpClosure`, `jumpClosureOrderHom`,
  `jumpClosureOrderHom_def`, `jumpClosureOrderHom_apply`, `scottContinuous_jumpClosure`,
  `ωScottContinuous_jumpClosure`, `jumpClosure_principal`, `le_jumpClosure`,
  `isInflationaryOperator_jumpClosure`.
- Section 3, Proposition 3.2: `jumpClosure_eq_self_iff`.
- Section 3, `\eqref{eq:arith-a}` and Theorem 3.3 (,
  `\eqref{eq:finite-iterates}`, `\eqref{eq:relative-lfp}`): `arithIdeal`, `arithIdeal_def`,
  `coe_arithIdeal`, `mem_arithIdeal_iff`, `arithIdeal_ofSet`, `jumpClosure_iterate_principal`,
  `transfiniteIter_jumpClosure_natCast`, `transfiniteIter_jumpClosure_omega0`,
  `jumpClosure_arithIdeal`, `isLeast_arithIdeal`, `nextFixed_jumpClosure_eq_arithIdeal`,
  `closureOrdinal_jumpClosure_principal`, `isLeast_fixedStage_jumpClosure_principal`.
- Section 3, Post's theorem, Corollary 3.4, and $\mathsf{ACA}_0$ bridge
  (lines 345–360): `arith`, `arith_def`, `mem_arith_iff`, `arith_eq_arithIdeal_bot`,
  `coe_arith_eq_iUnion`, `jumpClosure_arith`, `closureOrdinal_jumpClosure_bot`, `lfp_jumpClosure`,
  `jumpClosure_eq_self_iff_toOmegaModel`, `toOmegaModel_arith`,
  `arith_le_ofOmegaModel_of_isACA0Model`, `toOmegaModel_arith_subset_of_isACA0Model`.
- Section 3, Corollary 3.5: `jumpClosure_principal_ne_self`,
  `not_exists_principal_fixedPt_jumpClosure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25925

open TuringDegree TuringDegree.Total Order

/-! ### Section 2: Turing ideals and canonical ideal-completion lifting -/

/-- A subset `I : Set TuringDegree.Total` is a Turing degree order ideal (`Order.IsIdeal I`) if
and only if `I` is nonempty, downward closed under `≤`, and closed under binary joins `⊔`. -/
theorem isIdeal_iff {I : Set TuringDegree.Total} :
    Order.IsIdeal I ↔
      I.Nonempty ∧ (∀ ⦃b a : TuringDegree.Total⦄, b ≤ a → a ∈ I → b ∈ I) ∧
        ∀ ⦃a b : TuringDegree.Total⦄, a ∈ I → b ∈ I → a ⊔ b ∈ I := by
  rw [Order.isIdeal_iff_nonempty_lower_supClosed]
  exact and_congr_right'
    (and_congr ⟨fun h b a hba ha ↦ h hba ha, fun h a b hba ha ↦ h hba ha⟩
      ⟨fun h a b ha hb ↦ h ha hb, fun h a ha b hb ↦ h ha hb⟩)

/-- **Canonical Ideal-Completion Extension**: for any monotone self-map `f : P → P` on a partial
order `P`, its ideal lifting `Order.Ideal.map f hf : Order.Ideal P → Order.Ideal P` is
Scott-continuous and maps every principal ideal `Order.Ideal.principal x` to
`Order.Ideal.principal (f x)`. -/
theorem idealMap_scottContinuous_and_principal {P : Type*} [PartialOrder P] {f : P → P}
    (hf : Monotone f) :
    ScottContinuous (Order.Ideal.map f hf) ∧
      ∀ x : P, Order.Ideal.map f hf (Order.Ideal.principal x) = Order.Ideal.principal (f x) :=
  ⟨Order.Ideal.scottContinuous_map f hf, Order.Ideal.map_principal f hf⟩

/-! ### Section 3: The jump-closure operator $\Gamma$ and its least fixed point -/

/-- The **jump-closure operator** $\Gamma : \mathrm{Idl}(\mathcal{D}_T) \to
\mathrm{Idl}(\mathcal{D}_T)$, defined as the canonical ideal lifting
$\Gamma(I) = \downarrow\{\mathbf{a}' \mid \mathbf{a} \in I\}$ of `TuringDegree.Total.jump`. -/
noncomputable def jumpClosure :
    Order.Ideal TuringDegree.Total → Order.Ideal TuringDegree.Total :=
  Order.Ideal.map TuringDegree.Total.jump TuringDegree.Total.jump_mono

/-- Definitional formula for `jumpClosure`. -/
theorem jumpClosure_def :
    jumpClosure = Order.Ideal.map TuringDegree.Total.jump TuringDegree.Total.jump_mono := rfl

/-- Underlying carrier set of `jumpClosure I`. -/
@[simp]
theorem coe_jumpClosure (I : Order.Ideal TuringDegree.Total) :
    (jumpClosure I : Set TuringDegree.Total) =
      {b : TuringDegree.Total | ∃ a ∈ I, b ≤ a.jump} := by
  rw [jumpClosure_def, Order.Ideal.coe_map]

/-- Membership characterization for `jumpClosure I`. -/
@[simp, grind =]
theorem mem_jumpClosure_iff {I : Order.Ideal TuringDegree.Total} {b : TuringDegree.Total} :
    b ∈ jumpClosure I ↔ ∃ a ∈ I, b ≤ a.jump := by
  rw [jumpClosure_def, Order.Ideal.mem_map_iff]

/-- The jump-closure operator `jumpClosure` is monotone with respect to ideal inclusion. -/
theorem monotone_jumpClosure : Monotone jumpClosure := by
  rw [jumpClosure_def]
  exact Order.Ideal.map_mono TuringDegree.Total.jump TuringDegree.Total.jump_mono

/-- Bundled `OrderHom` packaging `jumpClosure`. -/
noncomputable def jumpClosureOrderHom :
    Order.Ideal TuringDegree.Total →o Order.Ideal TuringDegree.Total where
  toFun := jumpClosure
  monotone' := monotone_jumpClosure

/-- Definitional formula for `jumpClosureOrderHom`. -/
theorem jumpClosureOrderHom_def :
    jumpClosureOrderHom = ⟨jumpClosure, monotone_jumpClosure⟩ := rfl

/-- Evaluation of `jumpClosureOrderHom` agrees with `jumpClosure`. -/
@[simp, grind =]
theorem jumpClosureOrderHom_apply (I : Order.Ideal TuringDegree.Total) :
    jumpClosureOrderHom I = jumpClosure I := rfl

/-- The jump-closure operator `jumpClosure` is Scott-continuous on
`Order.Ideal TuringDegree.Total`. -/
theorem scottContinuous_jumpClosure : ScottContinuous jumpClosure := by
  rw [jumpClosure_def]
  exact (idealMap_scottContinuous_and_principal TuringDegree.Total.jump_mono).1

/-- The jump-closure operator `jumpClosure` is $\omega$-Scott-continuous on
`Order.Ideal TuringDegree.Total`. -/
theorem ωScottContinuous_jumpClosure :
    OmegaCompletePartialOrder.ωScottContinuous jumpClosure :=
  scottContinuous_jumpClosure.ωScottContinuous

/-- On principal ideals, `jumpClosure` maps `Order.Ideal.principal a` to
`Order.Ideal.principal a.jump`. -/
@[simp, grind =]
theorem jumpClosure_principal (a : TuringDegree.Total) :
    jumpClosure (Order.Ideal.principal a) = Order.Ideal.principal a.jump := by
  rw [jumpClosure_def]
  exact (idealMap_scottContinuous_and_principal TuringDegree.Total.jump_mono).2 a

/-- Every Turing ideal `I` is contained in its jump closure `jumpClosure I`. -/
theorem le_jumpClosure (I : Order.Ideal TuringDegree.Total) : I ≤ jumpClosure I := by
  rw [jumpClosure_def]
  exact Order.Ideal.le_map_of_inflationary TuringDegree.Total.le_jump I

/-- `jumpClosure` is an inflationary operator on `Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_jumpClosure : Order.IsInflationaryOperator jumpClosure :=
  ⟨monotone_jumpClosure, le_jumpClosure⟩

/-- A Turing ideal `I : Order.Ideal TuringDegree.Total` is a fixed point of `jumpClosure` if and
only if `I` is closed under `TuringDegree.Total.jump`. -/
theorem jumpClosure_eq_self_iff {I : Order.Ideal TuringDegree.Total} :
    jumpClosure I = I ↔ ∀ a ∈ I, a.jump ∈ I := by
  rw [jumpClosure_def]
  exact Order.Ideal.map_eq_self_iff_of_inflationary TuringDegree.Total.le_jump

/-! ### Relative arithmetical ideals and Kleene stabilization at $\omega$ -/

/-- The **relative arithmetical degree ideal** $\mathrm{Arith}(a) = \bigsqcup_{n \in \mathbb{N}}
{\downarrow} a^{(n)}$ generated by the finite jump iterates of `a : TuringDegree.Total`. -/
noncomputable def arithIdeal (a : TuringDegree.Total) : Order.Ideal TuringDegree.Total :=
  ⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] a)

/-- Definitional formula for `arithIdeal`. -/
theorem arithIdeal_def (a : TuringDegree.Total) :
    arithIdeal a = ⨆ n : ℕ, Order.Ideal.principal (TuringDegree.Total.jump^[n] a) := rfl

/-- Underlying carrier set of `arithIdeal a` as the countable union of principal lower cones
`Set.Iic (jump^[n] a)`. -/
theorem coe_arithIdeal (a : TuringDegree.Total) :
    (arithIdeal a : Set TuringDegree.Total) =
      ⋃ n : ℕ, Set.Iic (TuringDegree.Total.jump^[n] a) :=
  Order.Ideal.coe_iSup_principal_of_monotone (strictMono_iterate_jump a).monotone

/-- Membership characterization for `arithIdeal a`: `d ∈ arithIdeal a` holds if and only if
`d ≤ jump^[n] a` for some `n : ℕ`. -/
@[simp, grind =]
theorem mem_arithIdeal_iff {a d : TuringDegree.Total} :
    d ∈ arithIdeal a ↔ ∃ n : ℕ, d ≤ TuringDegree.Total.jump^[n] a :=
  Order.Ideal.mem_iSup_principal_of_monotone (strictMono_iterate_jump a).monotone

/-- For any set `Z : Set ℕ`, `arithIdeal (ofSet Z)` coincides with `arithmeticalIdeal Z` via
relativized Post's Hierarchy Theorem. -/
theorem arithIdeal_ofSet (Z : Set ℕ) : arithIdeal (ofSet Z) = arithmeticalIdeal Z :=
  SetLike.ext fun d ↦ by
    rw [mem_arithIdeal_iff, mem_arithmeticalIdeal_iff, isArithmeticalIn_iff_exists_le_iterate_jump]

/-- Finite iterates of `jumpClosure` on a principal ideal satisfy
`jumpClosure^[n] (principal a) = principal (jump^[n] a)`. -/
@[simp, grind =]
theorem jumpClosure_iterate_principal (n : ℕ) (a : TuringDegree.Total) :
    jumpClosure^[n] (Order.Ideal.principal a) =
      Order.Ideal.principal (TuringDegree.Total.jump^[n] a) := by
  rw [jumpClosure_def, ← Order.Ideal.map_iterate, Order.Ideal.map_principal]

/-- At any finite ordinal `(n : Ordinal)`, transfinite iteration of `jumpClosure` from
`Order.Ideal.principal a` equals `Order.Ideal.principal (jump^[n] a)`. -/
theorem transfiniteIter_jumpClosure_natCast (n : ℕ) (a : TuringDegree.Total) :
    Order.transfiniteIter jumpClosure (Order.Ideal.principal a) n =
      Order.Ideal.principal (TuringDegree.Total.jump^[n] a) := by
  rw [Order.transfiniteIter_natCast, jumpClosure_iterate_principal]

/-- At stage `Ordinal.omega0`, transfinite iteration of `jumpClosure` from
`Order.Ideal.principal a` reaches `arithIdeal a`. -/
theorem transfiniteIter_jumpClosure_omega0 (a : TuringDegree.Total) :
    Order.transfiniteIter jumpClosure (Order.Ideal.principal a) Ordinal.omega0 = arithIdeal a := by
  rw [Order.transfiniteIter_omega0, arithIdeal_def]
  simp_rw [jumpClosure_iterate_principal]

/-- For every `a : TuringDegree.Total`, `arithIdeal a` is a fixed point of `jumpClosure`. -/
theorem jumpClosure_arithIdeal (a : TuringDegree.Total) :
    jumpClosure (arithIdeal a) = arithIdeal a := by
  rw [← transfiniteIter_jumpClosure_omega0]
  exact isInflationaryOperator_jumpClosure.isFixedPt_transfiniteIter_omega0_of_scottContinuous
    scottContinuous_jumpClosure (Order.Ideal.principal a)

/-- Starting from `Order.Ideal.principal a`, the closure ordinal of `jumpClosure` equals
`Ordinal.omega0`. -/
theorem closureOrdinal_jumpClosure_principal (a : TuringDegree.Total) :
    Order.closureOrdinal jumpClosure (Order.Ideal.principal a) = Ordinal.omega0 :=
  isInflationaryOperator_jumpClosure.closureOrdinal_eq_omega0_of_scottContinuous
    scottContinuous_jumpClosure fun n ↦ by
      rw [jumpClosure_iterate_principal, jumpClosure_iterate_principal,
        Order.Ideal.principal_lt_principal_iff, iterate_jump_lt_iff]
      exact Nat.lt_succ_self n

/-- `Ordinal.omega0` is the least ordinal stage at which transfinite iteration of `jumpClosure`
from `Order.Ideal.principal a` stabilizes. -/
theorem isLeast_fixedStage_jumpClosure_principal (a : TuringDegree.Total) :
    IsLeast
      {α : Ordinal |
        Function.IsFixedPt jumpClosure
          (Order.transfiniteIter jumpClosure (Order.Ideal.principal a) α)}
      Ordinal.omega0 := by
  rw [← closureOrdinal_jumpClosure_principal a]
  exact isInflationaryOperator_jumpClosure.isLeast_closureOrdinal (Order.Ideal.principal a)

/-- **Least Jump-Closed Fixed Point Above `a`**: `arithIdeal a` is the least fixed point of
`jumpClosure` containing `Order.Ideal.principal a`. -/
theorem isLeast_arithIdeal (a : TuringDegree.Total) :
    IsLeast
      {I : Order.Ideal TuringDegree.Total | Order.Ideal.principal a ≤ I ∧ jumpClosure I = I}
      (arithIdeal a) := by
  have h := isInflationaryOperator_jumpClosure.isLeast_fixedPt_transfiniteIter_closureOrdinal
    (Order.Ideal.principal a)
  rwa [closureOrdinal_jumpClosure_principal, transfiniteIter_jumpClosure_omega0] at h

private lemma jumpClosureOrderHom_eq_toOrderHom :
    jumpClosureOrderHom = isInflationaryOperator_jumpClosure.toOrderHom := rfl

/-- `OrderHom.nextFixed` of `jumpClosureOrderHom` above `Order.Ideal.principal a` coincides with
`arithIdeal a`. -/
theorem nextFixed_jumpClosure_eq_arithIdeal (a : TuringDegree.Total) :
    (jumpClosureOrderHom.nextFixed (Order.Ideal.principal a)
      ((jumpClosureOrderHom_apply _).symm ▸ le_jumpClosure (Order.Ideal.principal a)) :
        Order.Ideal TuringDegree.Total) =
      arithIdeal a := by
  change (isInflationaryOperator_jumpClosure.toOrderHom.nextFixed (Order.Ideal.principal a)
    (isInflationaryOperator_jumpClosure.le_apply _) : Order.Ideal TuringDegree.Total) =
    arithIdeal a
  rw [← isInflationaryOperator_jumpClosure.transfiniteIter_closureOrdinal_eq_nextFixed,
    closureOrdinal_jumpClosure_principal, transfiniteIter_jumpClosure_omega0]

/-! ### Global least fixed point $\mathrm{ARITH}$, $\mathsf{ACA}_0$ bridge, and non-principality -/

/-- The Turing ideal $\mathrm{ARITH}$ of **arithmetical total Turing degrees**. -/
def arith : Order.Ideal TuringDegree.Total :=
  TuringDegree.Total.arithmeticalIdeal ∅

/-- Definitional formula for `arith`. -/
theorem arith_def : arith = arithmeticalIdeal ∅ := rfl

/-- Membership characterization for `arith`: `d ∈ arith` holds if and only if `d` is
arithmetical (`d.IsArithmetical`). -/
@[simp, grind =]
theorem mem_arith_iff {d : TuringDegree.Total} : d ∈ arith ↔ d.IsArithmetical := by
  rw [arith_def, mem_arithmeticalIdeal_iff, isArithmetical_iff]

/-- By Post's theorem, `arith` coincides with `arithIdeal ⊥`. -/
theorem arith_eq_arithIdeal_bot : arith = arithIdeal ⊥ := by
  rw [arith_def, ← arithIdeal_ofSet, TuringDegree.Total.ofSet_empty]

/-- Carrier set of `arith` as the union $\bigcup_{n \in \mathbb{N}} {\downarrow} 0^{(n)}$ of finite
jump lower cones. -/
theorem coe_arith_eq_iUnion :
    (arith : Set TuringDegree.Total) = ⋃ n : ℕ, Set.Iic (TuringDegree.Total.jump^[n] ⊥) := by
  rw [arith_eq_arithIdeal_bot, coe_arithIdeal]

/-- The arithmetical ideal `arith` is a fixed point of `jumpClosure`. -/
theorem jumpClosure_arith : jumpClosure arith = arith := by
  rw [arith_eq_arithIdeal_bot, jumpClosure_arithIdeal]

/-- Starting from `⊥ : Order.Ideal TuringDegree.Total`, the closure ordinal of `jumpClosure` equals
`Ordinal.omega0`. -/
theorem closureOrdinal_jumpClosure_bot :
    Order.closureOrdinal jumpClosure ⊥ = Ordinal.omega0 := by
  rw [← Order.Ideal.principal_bot, closureOrdinal_jumpClosure_principal]

/-- **Global Least Fixed Point of Jump Closure**: the least fixed point `jumpClosureOrderHom.lfp`
is the Turing ideal `arith` of arithmetical degrees. -/
theorem lfp_jumpClosure : jumpClosureOrderHom.lfp = arith := by
  rw [jumpClosureOrderHom_eq_toOrderHom,
    ← isInflationaryOperator_jumpClosure.transfiniteIter_closureOrdinal_bot_eq_lfp,
    closureOrdinal_jumpClosure_bot, ← Order.Ideal.principal_bot,
    transfiniteIter_jumpClosure_omega0, arith_eq_arithIdeal_bot]

/-- A degree ideal `I` is fixed by `jumpClosure` if and only if its associated $\omega$-model
`toOmegaModel I` is closed under `Set.jump`. -/
theorem jumpClosure_eq_self_iff_toOmegaModel {I : Order.Ideal TuringDegree.Total} :
    jumpClosure I = I ↔ ∀ A ∈ toOmegaModel I, A.jump ∈ toOmegaModel I :=
  jumpClosure_eq_self_iff.trans forall_jump_mem_iff_toOmegaModel

/-- `toOmegaModel` maps `arith` to the collection of unrelativized arithmetical subsets of `ℕ`. -/
@[simp]
theorem toOmegaModel_arith :
    toOmegaModel arith =
      {A : Set ℕ | TauCeti.ArithmeticalHierarchy.IsArithmeticalIn ∅ (· ∈ A)} := by
  ext A
  simp [mem_arith_iff]

/-- For every $\omega$-model `M` of $\mathsf{ACA}_0$, `arith` lies below the associated degree
ideal `ofOmegaModel M hM.isTuringIdeal`. -/
theorem arith_le_ofOmegaModel_of_isACA0Model {M : Set (Set ℕ)} (hM : IsACA0Model M) :
    arith ≤ ofOmegaModel M hM.isTuringIdeal := by
  rw [← lfp_jumpClosure]
  exact jumpClosureOrderHom.lfp_le
    (jumpClosure_eq_self_iff.mpr fun _ ha ↦ jump_mem_ofOmegaModel_of_isACA0Model hM ha).le

/-- Every arithmetical set in `toOmegaModel arith` belongs to every $\omega$-model `M` of
$\mathsf{ACA}_0$. -/
theorem toOmegaModel_arith_subset_of_isACA0Model {M : Set (Set ℕ)} (hM : IsACA0Model M) :
    toOmegaModel arith ⊆ M := by
  simpa only [toOmegaModel_ofOmegaModel] using
    toOmegaModel_subset_toOmegaModel_iff.mpr (arith_le_ofOmegaModel_of_isACA0Model hM)

/-- **No Principal Fixed Point**: for every `a : TuringDegree.Total`, the principal ideal
`Order.Ideal.principal a` is not fixed by `jumpClosure`. -/
theorem jumpClosure_principal_ne_self (a : TuringDegree.Total) :
    jumpClosure (Order.Ideal.principal a) ≠ Order.Ideal.principal a := by
  rw [jumpClosure_principal, ne_eq, Order.Ideal.principal_eq_principal_iff]
  exact jump_ne_self a

/-- No principal Turing ideal is a fixed point of `jumpClosure`. -/
theorem not_exists_principal_fixedPt_jumpClosure :
    ¬ ∃ a : TuringDegree.Total, Function.IsFixedPt jumpClosure (Order.Ideal.principal a) :=
  fun ⟨a, ha⟩ ↦ jumpClosure_principal_ne_self a ha

end Papers.arxiv_2608_25925
