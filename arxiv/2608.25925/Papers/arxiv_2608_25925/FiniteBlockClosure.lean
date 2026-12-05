module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miara Sung, "Jump Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees",
arXiv:2608.25925 (v1), https://arxiv.org/abs/2608.25925. Original paper copyright (c) 2026 Miara
Sung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_25925.TransfiniteJumps

/-!
# Cross-Section Bridges and Finite-Block Closure Ordinal $\omega \cdot m$

This module formalizes the cross-section bridges to Sections 3–5 and the combined $m$-block
uniformization theorem (Theorem 6.1, lines 658–743) of Miara Sung, *Jump Closure and Limit
Uniformization in the Ideal Completion of the Turing Degrees* (`arXiv:2608.25925v1`), strictly
inside `namespace Papers.arxiv_2608_25925`.

- **Cross-section bridges to Sections 3, 4, and 5**: exact identities identifying $A_\omega$ with
  `arith`, $A_{\omega \cdot 2}$ with `idealOmegaTwo`, the first block-boundary gate $U_\omega$
  (`blockLimitGate 1 le_rfl`) with `omegaGate`, and jump-closure fixedness
  `jumpClosure (initialJumpIdeal o hpos ho) = initialJumpIdeal o hpos ho` at every successor limit
  ordinal $o \le \omega^2$.
- **Combined finite-block uniformization $\mathcal{U}_m$ and $\Theta_m = \mathcal{U}_m \circ
  \Gamma$**: the adjoined limit-degree gate set `finiteBlockGateSet`, the uniformization operator
  `finiteBlockUniformization`, the composite inflationary operator `thetaBlock`, exact reductions
  `thetaBlock 1 = jumpClosure` and `thetaBlock 2 = thetaTwo`, transfinite stage identities across
  finite blocks and block boundaries, stabilization at $A_{\omega m}$, exact closure ordinal
  `Ordinal.omega0 * m`, and global least fixed point
  `(thetaBlockOrderHom m).lfp = initialJumpIdeal (Ordinal.omega0 * m) _ _`.

## Main declarations

- `Papers.arxiv_2608_25925.initialJumpIdeal_omega0_eq_arith`,
  `Papers.arxiv_2608_25925.initialJumpIdeal_omega0_mul_two_eq_idealOmegaTwo`,
  `Papers.arxiv_2608_25925.blockLimitGate_one_eq_omegaGate`,
  `Papers.arxiv_2608_25925.jumpClosure_initialJumpIdeal_of_isSuccLimit`: cross-section bridges
  between `initialJumpIdeal`/`blockLimitGate` and `arith`, `idealOmegaTwo`, `omegaGate`, and
  `jumpClosure`.
- `Papers.arxiv_2608_25925.finiteBlockGateSet`,
  `Papers.arxiv_2608_25925.finiteBlockUniformization`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_finiteBlockUniformization`,
  `Papers.arxiv_2608_25925.finiteBlockUniformization_zero`,
  `Papers.arxiv_2608_25925.finiteBlockUniformization_one`,
  `Papers.arxiv_2608_25925.finiteBlockUniformization_two`,
  `Papers.arxiv_2608_25925.thetaBlock`,
  `Papers.arxiv_2608_25925.thetaBlockOrderHom`,
  `Papers.arxiv_2608_25925.isInflationaryOperator_thetaBlock`,
  `Papers.arxiv_2608_25925.thetaBlock_one`,
  `Papers.arxiv_2608_25925.thetaBlock_two`: combined finite-block uniformization $\mathcal{U}_m$
  and composite operator $\Theta_m = \mathcal{U}_m \circ \Gamma$.
- `Papers.arxiv_2608_25925.transfiniteIter_thetaBlock_natCast`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaBlock_omega0_mul`,
  `Papers.arxiv_2608_25925.transfiniteIter_thetaBlock_omega0_mul_add_succ`,
  `Papers.arxiv_2608_25925.jumpClosure_initialJumpIdeal_omega0_mul`,
  `Papers.arxiv_2608_25925.finiteBlockUniformization_initialJumpIdeal_omega0_mul`,
  `Papers.arxiv_2608_25925.thetaBlock_initialJumpIdeal_omega0_mul`,
  `Papers.arxiv_2608_25925.closureOrdinal_thetaBlock`,
  `Papers.arxiv_2608_25925.closureOrdinal_thetaBlock_bot`,
  `Papers.arxiv_2608_25925.isLeast_fixedStage_thetaBlock`,
  `Papers.arxiv_2608_25925.lfp_thetaBlock`,
  `Papers.arxiv_2608_25925.closureOrdinal_and_lfp_thetaBlock`: stage dynamics and closure ordinal
  $\omega \cdot m$ of $\Theta_m$.

## Source correspondence

Corresponds to `jump_closure_turing_ideals.tex` (Section 6,
lines 633–743):

- Cross-section identities linking Section 6 to Sections 3–5 (lines 633–656, 682, 705, 718, 738):
  `initialJumpIdeal_omega0_eq_arith`, `initialJumpIdeal_omega0_mul_two_eq_idealOmegaTwo`,
  `blockLimitGate_one_eq_omegaGate`, `jumpClosure_initialJumpIdeal_of_isSuccLimit`.
- Section 6, `\eqref{eq:Um}` and `\eqref{eq:Thetam}` (lines 658–683): `finiteBlockGateSet`,
  `finiteBlockGateSet_def`, `mem_finiteBlockGateSet_iff`, `finiteBlockUniformization`,
  `finiteBlockUniformization_def`, `finiteBlockUniformization_eq_sup_biSup`,
  `le_finiteBlockUniformization`, `monotone_finiteBlockUniformization`,
  `isInflationaryOperator_finiteBlockUniformization`, `finiteBlockUniformization_zero`,
  `finiteBlockUniformization_one`, `finiteBlockUniformization_two`, `thetaBlock`, `thetaBlock_def`,
  `thetaBlock_apply`, `monotone_thetaBlock`, `le_thetaBlock`, `isInflationaryOperator_thetaBlock`,
  `thetaBlockOrderHom`, `thetaBlockOrderHom_def`, `thetaBlockOrderHom_apply`, `thetaBlock_one`,
  `thetaBlock_two`.
- Section 6, Theorem 6.1 (, `\eqref{eq:A-omegam}`,
  `\eqref{eq:block-boundary}`, `\eqref{eq:inside-block}`, lines 684–743):
  `transfiniteIter_thetaBlock_natCast`, `transfiniteIter_thetaBlock_omega0_mul`,
  `transfiniteIter_thetaBlock_omega0_mul_add_succ`, `jumpClosure_initialJumpIdeal_omega0_mul`,
  `finiteBlockUniformization_initialJumpIdeal_omega0_mul`,
  `thetaBlock_initialJumpIdeal_omega0_mul`, `closureOrdinal_thetaBlock`,
  `closureOrdinal_thetaBlock_bot`, `isLeast_fixedStage_thetaBlock`, `lfp_thetaBlock`,
  `closureOrdinal_and_lfp_thetaBlock`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25925

open TuringDegree.Total Order

/-! ### Part 1: Cross-section bridges to Sections 3, 4, and 5 -/

/-- At `Ordinal.omega0`, the initial-segment ideal $A_\omega$ coincides with the arithmetical
ideal `arith`. -/
theorem initialJumpIdeal_omega0_eq_arith :
    initialJumpIdeal Ordinal.omega0 Ordinal.omega0_pos omega0_lt_omega0_sq.le = arith := by
  rw [initialJumpIdeal_omega0, arith_def]

/-- At `Ordinal.omega0 * 2`, the initial-segment ideal $A_{\omega \cdot 2}$ coincides with the
second-block limit ideal `idealOmegaTwo`. -/
theorem initialJumpIdeal_omega0_mul_two_eq_idealOmegaTwo :
    initialJumpIdeal (Ordinal.omega0 * 2) (mul_pos Ordinal.omega0_pos zero_lt_two)
      (omega0_mul_le_omega0_sq 2) = idealOmegaTwo := by
  refine (initialJumpIdeal_omega0_mul_eq_iSup (k := 2) (by decide)).trans ?_
  rw [idealOmegaTwo_def]
  refine iSup_congr fun n ↦ congrArg Order.Ideal.principal ?_
  have hord : Ordinal.omega0 * ((2 - 1 : ℕ) : Ordinal.{0}) + n = Ordinal.omega0 + n := by simp
  rw [omegaSqJump_congr hord _ (omega0_add_natCast_lt_omega0_sq n),
    omegaSqJump_omega0_add_natCast]

/-- The first block-boundary gate `blockLimitGate 1 le_rfl` ($U_\omega$) coincides with
`omegaGate`. -/
theorem blockLimitGate_one_eq_omegaGate : blockLimitGate 1 le_rfl = omegaGate := by
  rw [blockLimitGate_def, omegaGate_def]
  have hA :
      initialJumpIdeal (Ordinal.omega0 * (1 : ℕ))
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr Nat.one_pos))
        (omega0_mul_le_omega0_sq 1) = arith := by
    rw [initialJumpIdeal_congr (by simp) _ _ Ordinal.omega0_pos omega0_lt_omega0_sq.le,
      initialJumpIdeal_omega0_eq_arith]
  have hj :
      omegaSqJump (Ordinal.omega0 * (1 : ℕ)) (omega0_mul_lt_omega0_sq 1) =
        omegaJumpZero := by
    rw [omegaSqJump_congr (by simp) _ omega0_lt_omega0_sq, omegaSqJump_omega0]
  rw [hA, hj]

/-- For every successor limit ordinal $o \le \omega^2$, the initial-segment ideal $A_o$ is a fixed
point of `jumpClosure`. -/
theorem jumpClosure_initialJumpIdeal_of_isSuccLimit {o : Ordinal.{0}} (hpos : 0 < o)
    (ho : o ≤ Ordinal.omega0 ^ 2) (hlim : Order.IsSuccLimit o) :
    jumpClosure (initialJumpIdeal o hpos ho) = initialJumpIdeal o hpos ho :=
  jumpClosure_eq_self_iff.mpr fun _ hd ↦ jump_mem_initialJumpIdeal_of_isSuccLimit hpos ho hlim hd

/-! ### Part 2: Combined finite-block uniformization $\mathcal{U}_m$ and $\Theta_m$ -/

/-- Set of block-boundary limit degrees $\{\mathbf{j}_{\omega k} \mid 1 \le k < m \text{ and }
A_{\omega k} \subseteq I\}$ adjoined to `I` by the $m$-block uniformization operator
$\mathcal{U}_m$. -/
def finiteBlockGateSet (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    Set TuringDegree.Total :=
  {d : TuringDegree.Total |
    ∃ (k : ℕ) (hk : 1 ≤ k),
      k < m ∧
        initialJumpIdeal (Ordinal.omega0 * k)
            (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
            (omega0_mul_le_omega0_sq k) ≤ I ∧
          d = omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)}

/-- Definitional formula for `finiteBlockGateSet`. -/
theorem finiteBlockGateSet_def (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    finiteBlockGateSet m I =
      {d : TuringDegree.Total |
        ∃ (k : ℕ) (hk : 1 ≤ k),
          k < m ∧
            initialJumpIdeal (Ordinal.omega0 * k)
                (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
                (omega0_mul_le_omega0_sq k) ≤ I ∧
              d = omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)} := rfl

@[simp, grind =]
theorem mem_finiteBlockGateSet_iff {m : ℕ} {I : Order.Ideal TuringDegree.Total}
    {d : TuringDegree.Total} :
    d ∈ finiteBlockGateSet m I ↔
      ∃ (k : ℕ) (hk : 1 ≤ k),
        k < m ∧
          initialJumpIdeal (Ordinal.omega0 * k)
              (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
              (omega0_mul_le_omega0_sq k) ≤ I ∧
            d = omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) := Iff.rfl

@[simp]
theorem finiteBlockGateSet_zero (I : Order.Ideal TuringDegree.Total) :
    finiteBlockGateSet 0 I = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hk, _, _⟩ ↦ Nat.not_lt_zero _ hk

@[simp]
theorem finiteBlockGateSet_one (I : Order.Ideal TuringDegree.Total) :
    finiteBlockGateSet 1 I = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hk1, hlt, _, _⟩ ↦ (Nat.not_lt.mpr hk1) hlt

/-- The **combined $m$-block uniformization operator** $\mathcal{U}_m : \mathrm{Idl}(\mathcal{D}_T)
\to \mathrm{Idl}(\mathcal{D}_T)$, generating the order ideal spanned by `I` together with all
triggered block-boundary limit degrees $\mathbf{j}_{\omega k}$ for $1 \le k < m$. -/
noncomputable def finiteBlockUniformization (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    Order.Ideal TuringDegree.Total :=
  Order.Ideal.span ((I : Set TuringDegree.Total) ∪ finiteBlockGateSet m I)
    (I.nonempty.mono Set.subset_union_left)

/-- Definitional formula for `finiteBlockUniformization`. -/
theorem finiteBlockUniformization_def (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    finiteBlockUniformization m I =
      Order.Ideal.span ((I : Set TuringDegree.Total) ∪ finiteBlockGateSet m I)
        (I.nonempty.mono Set.subset_union_left) := rfl

/-- Join representation of `finiteBlockUniformization m I` in
`Order.Ideal TuringDegree.Total`. -/
theorem finiteBlockUniformization_eq_sup_biSup (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    finiteBlockUniformization m I =
      I ⊔ ⨆ b ∈ finiteBlockGateSet m I, Order.Ideal.principal b :=
  Order.Ideal.span_union_eq_sup_biSup I (finiteBlockGateSet m I)

/-- Universal property of `finiteBlockUniformization m I` with respect to ideal inclusion. -/
theorem finiteBlockUniformization_le_iff {m : ℕ} {I J : Order.Ideal TuringDegree.Total} :
    finiteBlockUniformization m I ≤ J ↔
      I ≤ J ∧
        ∀ (k : ℕ) (hk : 1 ≤ k),
          k < m →
            initialJumpIdeal (Ordinal.omega0 * k)
                (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
                (omega0_mul_le_omega0_sq k) ≤ I →
              omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈ J := by
  rw [finiteBlockUniformization_eq_sup_biSup, sup_le_iff]
  refine and_congr_right' ⟨fun h k hk hkm hle ↦ ?_, fun h ↦ iSup₂_le fun b hb ↦ ?_⟩
  · rw [← Order.Ideal.principal_le_iff]
    exact (le_biSup Order.Ideal.principal
      (mem_finiteBlockGateSet_iff.mpr ⟨k, hk, hkm, hle, rfl⟩)).trans h
  · obtain ⟨k, hk, hkm, hle, rfl⟩ := mem_finiteBlockGateSet_iff.mp hb
    exact Order.Ideal.principal_le_iff.mpr (h k hk hkm hle)

/-- Every Turing ideal `I` is contained in `finiteBlockUniformization m I`. -/
theorem le_finiteBlockUniformization (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    I ≤ finiteBlockUniformization m I := by
  rw [finiteBlockUniformization_eq_sup_biSup]
  exact le_sup_left

private lemma omegaSqJump_mem_finiteBlockUniformization {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    {I : Order.Ideal TuringDegree.Total}
    (hle :
      initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k) ≤ I) :
    omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈
      finiteBlockUniformization m I :=
  (finiteBlockUniformization_le_iff.mp le_rfl).2 k hk hkm hle

/-- For every `m : ℕ`, `finiteBlockUniformization m` is monotone on
`Order.Ideal TuringDegree.Total`. -/
theorem monotone_finiteBlockUniformization (m : ℕ) : Monotone (finiteBlockUniformization m) :=
  fun _ J hIJ ↦ finiteBlockUniformization_le_iff.mpr
    ⟨hIJ.trans (le_finiteBlockUniformization m J), fun _ hk hkm hle ↦
      omegaSqJump_mem_finiteBlockUniformization hk hkm (hle.trans hIJ)⟩

/-- For every `m : ℕ`, `finiteBlockUniformization m` is an inflationary operator on
`Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_finiteBlockUniformization (m : ℕ) :
    Order.IsInflationaryOperator (finiteBlockUniformization m) :=
  ⟨monotone_finiteBlockUniformization m, le_finiteBlockUniformization m⟩

/-- Fixed-point characterization of `finiteBlockUniformization m`. -/
theorem finiteBlockUniformization_eq_self_iff {m : ℕ} {I : Order.Ideal TuringDegree.Total} :
    finiteBlockUniformization m I = I ↔
      ∀ (k : ℕ) (hk : 1 ≤ k),
        k < m →
          initialJumpIdeal (Ordinal.omega0 * k)
              (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
              (omega0_mul_le_omega0_sq k) ≤ I →
            omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈ I := by
  rw [le_antisymm_iff, and_iff_left (le_finiteBlockUniformization m I),
    finiteBlockUniformization_le_iff, and_iff_right le_rfl]

/-- At `m = 0`, `finiteBlockUniformization 0` has no active gates and reduces to `id`. -/
@[simp]
theorem finiteBlockUniformization_zero :
    finiteBlockUniformization 0 = (id : Order.Ideal TuringDegree.Total → _) :=
  funext fun _ ↦ finiteBlockUniformization_eq_self_iff.mpr fun _ _ hk ↦
    False.elim (Nat.not_lt_zero _ hk)

/-- At `m = 1`, `finiteBlockUniformization 1` has no active gates and reduces to `id`. -/
@[simp]
theorem finiteBlockUniformization_one :
    finiteBlockUniformization 1 = (id : Order.Ideal TuringDegree.Total → _) :=
  funext fun _ ↦ finiteBlockUniformization_eq_self_iff.mpr fun _ hk1 hlt ↦
    False.elim ((Nat.not_lt.mpr hk1) hlt)

/-- At `m = 2`, `finiteBlockUniformization 2` has a single gate at $\omega$ and coincides with
`omegaGate`. -/
theorem finiteBlockUniformization_two : finiteBlockUniformization 2 = omegaGate := by
  rw [← blockLimitGate_one_eq_omegaGate]
  ext I d
  have h1 :
      ∀ (k : ℕ), 1 ≤ k → k < 2 → k = 1 := fun k hk1 hk2 ↦ le_antisymm (Nat.lt_succ_iff.mp hk2) hk1
  by_cases hle :
      initialJumpIdeal (Ordinal.omega0 * (1 : ℕ))
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr Nat.one_pos))
        (omega0_mul_le_omega0_sq 1) ≤ I
  · have hgate :
        finiteBlockGateSet 2 I =
          {omegaSqJump (Ordinal.omega0 * (1 : ℕ)) (omega0_mul_lt_omega0_sq 1)} := by
      ext x
      rw [mem_finiteBlockGateSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨k, hk1, hk2, _, hx⟩ ↦ ?_, fun hx ↦ ⟨1, le_rfl, by decide, hle, hx⟩⟩
      obtain rfl := h1 k hk1 hk2
      exact hx
    have heq :
        finiteBlockUniformization 2 I = blockLimitGate 1 le_rfl I := by
      rw [finiteBlockUniformization_def, blockLimitGate_of_le le_rfl hle]
      simp_rw [hgate]
    rw [heq]
  · have heq : finiteBlockUniformization 2 I = I :=
      finiteBlockUniformization_eq_self_iff.mpr fun k hk1 hk2 hle_k ↦ by
        obtain rfl := h1 k hk1 hk2
        exact False.elim (hle hle_k)
    rw [heq, blockLimitGate_of_not_le le_rfl hle]

/-- The **composite $m$-block jump-and-uniformization operator**
$\Theta_m = \mathcal{U}_m \circ \Gamma : \mathrm{Idl}(\mathcal{D}_T) \to
\mathrm{Idl}(\mathcal{D}_T)$. -/
noncomputable def thetaBlock (m : ℕ) :
    Order.Ideal TuringDegree.Total → Order.Ideal TuringDegree.Total :=
  finiteBlockUniformization m ∘ jumpClosure

/-- Definitional formula for `thetaBlock`. -/
theorem thetaBlock_def (m : ℕ) : thetaBlock m = finiteBlockUniformization m ∘ jumpClosure := rfl

/-- Pointwise evaluation formula for `thetaBlock`. -/
@[simp]
theorem thetaBlock_apply (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    thetaBlock m I = finiteBlockUniformization m (jumpClosure I) := rfl

/-- For every `m : ℕ`, `thetaBlock m` is an inflationary operator on
`Order.Ideal TuringDegree.Total`. -/
theorem isInflationaryOperator_thetaBlock (m : ℕ) :
    Order.IsInflationaryOperator (thetaBlock m) :=
  (isInflationaryOperator_finiteBlockUniformization m).comp isInflationaryOperator_jumpClosure

/-- For every `m : ℕ`, `thetaBlock m` is monotone on `Order.Ideal TuringDegree.Total`. -/
theorem monotone_thetaBlock (m : ℕ) : Monotone (thetaBlock m) :=
  (isInflationaryOperator_thetaBlock m).monotone

/-- Every Turing ideal `I` is contained in `thetaBlock m I`. -/
theorem le_thetaBlock (m : ℕ) (I : Order.Ideal TuringDegree.Total) : I ≤ thetaBlock m I :=
  (isInflationaryOperator_thetaBlock m).le_apply I

/-- Bundled `OrderHom` packaging `thetaBlock m`. -/
noncomputable def thetaBlockOrderHom (m : ℕ) :
    Order.Ideal TuringDegree.Total →o Order.Ideal TuringDegree.Total where
  toFun := thetaBlock m
  monotone' := monotone_thetaBlock m

/-- Definitional formula for `thetaBlockOrderHom`. -/
theorem thetaBlockOrderHom_def (m : ℕ) :
    thetaBlockOrderHom m = ⟨thetaBlock m, monotone_thetaBlock m⟩ := rfl

/-- Evaluation of `thetaBlockOrderHom` agrees with `thetaBlock`. -/
@[simp, grind =]
theorem thetaBlockOrderHom_apply (m : ℕ) (I : Order.Ideal TuringDegree.Total) :
    thetaBlockOrderHom m I = thetaBlock m I := rfl

/-- At `m = 1`, `thetaBlock 1` has no uniformization gates and coincides with `jumpClosure`. -/
@[simp]
theorem thetaBlock_one : thetaBlock 1 = jumpClosure := by
  rw [thetaBlock_def, finiteBlockUniformization_one, Function.id_comp]

/-- At `m = 2`, `thetaBlock 2` coincides with the two-block operator `thetaTwo`. -/
theorem thetaBlock_two : thetaBlock 2 = thetaTwo := by
  rw [thetaBlock_def, finiteBlockUniformization_two, thetaTwo_def]

/-! ### Part 3: Stage dynamics and closure ordinal $\omega \cdot m$ of $\Theta_m$ -/

/-- If a principal ideal ${\downarrow}\mathbf{j}_\alpha$ ($\alpha < \omega^2$) contains the
initial-segment ideal $A_{\omega k}$ ($k \ge 1$), it already contains $\mathbf{j}_{\omega k}$. -/
theorem omegaSqJump_mem_principal_omegaSqJump_of_initialJumpIdeal_le {k : ℕ} (hk : 1 ≤ k)
    {α : Ordinal.{0}} (hα : α < Ordinal.omega0 ^ 2)
    (hle :
      initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k) ≤
        Order.Ideal.principal (omegaSqJump α hα)) :
    omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k) ∈
      Order.Ideal.principal (omegaSqJump α hα) := by
  rw [Order.Ideal.mem_principal, omegaSqJump_le_iff]
  by_contra! hlt
  have hlim : Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{0}) * k) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (Nat.cast_pos'.mpr hk)
  have hα1 : α + 1 < Ordinal.omega0 * k := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hlt
  have hmem :
      omegaSqJump (α + 1) (hα1.trans (omega0_mul_lt_omega0_sq k)) ∈
        initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k) :=
    (omegaSqJump_mem_initialJumpIdeal_iff _ _ _).mpr hα1
  have hbad := (omegaSqJump_le_iff _ _).mp (Order.Ideal.mem_principal.mp (hle hmem))
  exact (Order.lt_add_one_iff.mpr le_rfl).not_ge hbad

/-- Every principal ideal ${\downarrow}\mathbf{j}_\alpha$ ($\alpha < \omega^2$) is fixed by
`finiteBlockUniformization m`. -/
theorem finiteBlockUniformization_principal_omegaSqJump (m : ℕ) {α : Ordinal.{0}}
    (hα : α < Ordinal.omega0 ^ 2) :
    finiteBlockUniformization m (Order.Ideal.principal (omegaSqJump α hα)) =
      Order.Ideal.principal (omegaSqJump α hα) :=
  finiteBlockUniformization_eq_self_iff.mpr fun _ hk _ hle ↦
    omegaSqJump_mem_principal_omegaSqJump_of_initialJumpIdeal_le hk hα hle

/-- Applying `thetaBlock m` to ${\downarrow}\mathbf{j}_\alpha$ ($\alpha < \omega^2$) advances to
${\downarrow}\mathbf{j}_{\alpha + 1}$. -/
theorem thetaBlock_principal_omegaSqJump (m : ℕ) {α : Ordinal.{0}}
    (hα : α < Ordinal.omega0 ^ 2) :
    thetaBlock m (Order.Ideal.principal (omegaSqJump α hα)) =
      Order.Ideal.principal (omegaSqJump (α + 1) (add_one_lt_omega0_sq hα)) := by
  have hα1 : α + 1 < Ordinal.omega0 ^ 2 := add_one_lt_omega0_sq hα
  rw [thetaBlock_apply, jumpClosure_principal, ← omegaSqJump_add_one hα1,
    finiteBlockUniformization_principal_omegaSqJump]

private lemma thetaBlock_principal_ne_self (m : ℕ) (d : TuringDegree.Total) :
    thetaBlock m (Order.Ideal.principal d) ≠ Order.Ideal.principal d := by
  intro h
  have hle : Order.Ideal.principal d.jump ≤ thetaBlock m (Order.Ideal.principal d) := by
    rw [thetaBlock_apply, ← jumpClosure_principal]
    exact le_finiteBlockUniformization m _
  rw [h, Order.Ideal.principal_le_principal_iff] at hle
  exact (lt_jump d).not_ge hle

/-- For $1 \le k < m$, evaluating `finiteBlockUniformization m` at the block-boundary ideal
$A_{\omega k}$ fires gate $k$ and produces ${\downarrow}\mathbf{j}_{\omega k}$. -/
theorem finiteBlockUniformization_initialJumpIdeal_omega0_mul_of_lt {m k : ℕ} (hk : 1 ≤ k)
    (hkm : k < m) :
    finiteBlockUniformization m
        (initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k)) =
      Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * k) (omega0_mul_lt_omega0_sq k)) := by
  refine le_antisymm ?_ ?_
  · refine finiteBlockUniformization_le_iff.mpr ⟨fun _ hd ↦ ?_, fun j hj _ hle ↦ ?_⟩
    · exact Order.Ideal.mem_principal.mpr (le_omegaSqJump_of_mem_initialJumpIdeal _ _ hd)
    · rw [Order.Ideal.mem_principal, omegaSqJump_le_iff]
      exact (initialJumpIdeal_le_iff _ _ _ _).mp hle
  · rw [Order.Ideal.principal_le_iff]
    exact omegaSqJump_mem_finiteBlockUniformization hk hkm le_rfl

/-- For every integer $m \ge 1$, the initial-segment ideal $A_{\omega m}$ is closed under
`jumpClosure`. -/
theorem jumpClosure_initialJumpIdeal_omega0_mul {m : ℕ} (hm : 1 ≤ m) :
    jumpClosure
        (initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m)) =
      initialJumpIdeal (Ordinal.omega0 * m)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
        (omega0_mul_le_omega0_sq m) :=
  jumpClosure_initialJumpIdeal_of_isSuccLimit _ _
    (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (Nat.cast_pos'.mpr hm))

/-- For every integer $m \ge 1$, the initial-segment ideal $A_{\omega m}$ is fixed by
`finiteBlockUniformization m`. -/
theorem finiteBlockUniformization_initialJumpIdeal_omega0_mul {m : ℕ} (hm : 1 ≤ m) :
    finiteBlockUniformization m
        (initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m)) =
      initialJumpIdeal (Ordinal.omega0 * m)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
        (omega0_mul_le_omega0_sq m) := by
  refine finiteBlockUniformization_eq_self_iff.mpr fun k _ hkm _ ↦ ?_
  rw [omegaSqJump_mem_initialJumpIdeal_iff]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hkm) Ordinal.omega0_pos

/-- For every integer $m \ge 1$, the initial-segment ideal $A_{\omega m}$ is a fixed point of
`thetaBlock m`. -/
theorem thetaBlock_initialJumpIdeal_omega0_mul {m : ℕ} (hm : 1 ≤ m) :
    thetaBlock m
        (initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m)) =
      initialJumpIdeal (Ordinal.omega0 * m)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
        (omega0_mul_le_omega0_sq m) := by
  rw [thetaBlock_apply, jumpClosure_initialJumpIdeal_omega0_mul hm,
    finiteBlockUniformization_initialJumpIdeal_omega0_mul hm]

/-- Across the first $\omega$-block (`n : ℕ`), stage `n` of `thetaBlock m` from
`Order.Ideal.principal ⊥` equals `Order.Ideal.principal (omegaSqJump n _)`. -/
theorem transfiniteIter_thetaBlock_natCast {m : ℕ} (n : ℕ) :
    Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) n =
      Order.Ideal.principal (omegaSqJump n (natCast_lt_omega0_sq n)) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    conv_lhs =>
      rw [Nat.cast_add_one, Order.transfiniteIter_add_one, ih, thetaBlock_principal_omegaSqJump]
    exact congrArg Order.Ideal.principal
      (omegaSqJump_congr (Nat.cast_add_one k).symm _ (natCast_lt_omega0_sq (k + 1)))

private lemma transfiniteIter_thetaBlock_step_block {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hboundary :
      Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) (Ordinal.omega0 * k) =
        initialJumpIdeal (Ordinal.omega0 * k)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
          (omega0_mul_le_omega0_sq k))
    (n : ℕ) :
    Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥)
        (Ordinal.omega0 * k + n + 1) =
      Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * k + n) (omega0_mul_add_lt_omega0_sq k n)) := by
  induction n with
  | zero =>
    conv_lhs =>
      rw [Nat.cast_zero, add_zero, Order.transfiniteIter_add_one, hboundary, thetaBlock_apply,
        jumpClosure_initialJumpIdeal_omega0_mul hk,
        finiteBlockUniformization_initialJumpIdeal_omega0_mul_of_lt hk hkm]
    exact congrArg Order.Ideal.principal (omegaSqJump_congr (by simp) _ _)
  | succ r ih =>
    have hassoc :
        (Ordinal.omega0 : Ordinal.{0}) * k + ((r + 1 : ℕ) : Ordinal.{0}) + 1 =
          (Ordinal.omega0 * k + r + 1) + 1 := by
      rw [Nat.cast_add_one r, ← add_assoc]
    conv_lhs => rw [hassoc, Order.transfiniteIter_add_one, ih, thetaBlock_principal_omegaSqJump]
    refine congrArg Order.Ideal.principal (omegaSqJump_congr ?_ _ _)
    rw [Nat.cast_add_one r, add_assoc]

/-- At every block boundary $\omega \cdot k$ ($1 \le k \le m$), transfinite iteration of
`thetaBlock m` from `Order.Ideal.principal ⊥` equals the initial-segment ideal $A_{\omega k}$. -/
theorem transfiniteIter_thetaBlock_omega0_mul {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) (Ordinal.omega0 * k) =
      initialJumpIdeal (Ordinal.omega0 * k)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
        (omega0_mul_le_omega0_sq k) := by
  induction k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ k ih =>
    rcases k with _ | r
    · have h1 : (Ordinal.omega0 : Ordinal.{0}) * ((0 + 1 : ℕ) : Ordinal.{0}) = Ordinal.omega0 := by
        simp
      conv_lhs => rw [h1, Order.transfiniteIter_omega0]
      rw [initialJumpIdeal_omega0_mul_eq_iSup hk]
      refine iSup_congr fun n ↦ ?_
      rw [← Order.transfiniteIter_natCast (thetaBlock m) (Order.Ideal.principal ⊥) n,
        transfiniteIter_thetaBlock_natCast]
      exact congrArg Order.Ideal.principal (omegaSqJump_congr (by simp) _ _)
    · let j : ℕ := r + 1
      have hj1 : 1 ≤ j := Nat.succ_pos r
      have hjm : j < m := Nat.lt_of_succ_le hkm
      have hboundary :
          Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) (Ordinal.omega0 * j) =
            initialJumpIdeal (Ordinal.omega0 * j)
              (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hj1))
              (omega0_mul_le_omega0_sq j) := ih hj1 hjm.le
      have hlim : Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{0}) * (j + 1 : ℕ)) :=
        Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (Nat.cast_pos'.mpr hk)
      have hmul_succ :
          (Ordinal.omega0 : Ordinal.{0}) * (j + 1 : ℕ) = Ordinal.omega0 * j + Ordinal.omega0 := by
        rw [Nat.cast_add_one j, mul_add_one]
      rw [Order.transfiniteIter_of_isSuccLimit (thetaBlock m) (Order.Ideal.principal ⊥) hlim,
        initialJumpIdeal_omega0_mul_eq_iSup hk]
      refine le_antisymm (iSup_le fun β ↦ ?_) (iSup_le fun n ↦ ?_)
      · rcases le_or_gt β.1 (Ordinal.omega0 * j) with hle | hgt
        · calc Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) β.1
              ≤ Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥)
                  (Ordinal.omega0 * j) :=
                (isInflationaryOperator_thetaBlock m).monotone_transfiniteIter _ hle
            _ = initialJumpIdeal (Ordinal.omega0 * j)
                  (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hj1))
                  (omega0_mul_le_omega0_sq j) := hboundary
            _ ≤ initialJumpIdeal (Ordinal.omega0 * (j + 1 : ℕ))
                  (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hk))
                  (omega0_mul_le_omega0_sq (j + 1)) :=
                (initialJumpIdeal_le_iff _ _ _ _).mpr
                  (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ j)) _)
            _ = _ := initialJumpIdeal_omega0_mul_eq_iSup hk
        · have hsub_lt : β.1 - Ordinal.omega0 * j < Ordinal.omega0 := by
            have hβ_lt : β.1 < Ordinal.omega0 * j + Ordinal.omega0 := hmul_succ ▸ β.2
            exact (Ordinal.sub_lt_of_le hgt.le).mpr hβ_lt
          obtain ⟨q, hq⟩ := Ordinal.lt_omega0.mp hsub_lt
          have hβ_eq : β.1 = Ordinal.omega0 * j + q := by
            rw [← hq, Ordinal.add_sub_cancel_of_le hgt.le]
          rcases q with _ | n
          · exfalso
            rw [Nat.cast_zero, add_zero] at hβ_eq
            exact hgt.ne' hβ_eq
          · have hβ_succ : β.1 = Ordinal.omega0 * j + n + 1 := by
              rw [hβ_eq, Nat.cast_add_one n, ← add_assoc]
            rw [hβ_succ, transfiniteIter_thetaBlock_step_block hj1 hjm hboundary n]
            exact le_iSup
              (fun n : ℕ ↦
                Order.Ideal.principal
                  (omegaSqJump (Ordinal.omega0 * j + n)
                    (omega0_mul_add_lt_omega0_sq j n))) n
      · have hn_lt :
            (Ordinal.omega0 : Ordinal.{0}) * j + n + 1 < Ordinal.omega0 * (j + 1 : ℕ) := by
          rw [hmul_succ, add_assoc, ← Nat.cast_add_one n]
          exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 (n + 1))
        exact (transfiniteIter_thetaBlock_step_block hj1 hjm hboundary n).symm.le.trans
          (le_iSup
            (fun β : Set.Iio ((Ordinal.omega0 : Ordinal.{0}) * (j + 1 : ℕ)) ↦
              Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) β.1)
            ⟨Ordinal.omega0 * j + n + 1, hn_lt⟩)

/-- Inside block `k` ($1 \le k < m$), stage $\omega \cdot k + n + 1$ of `thetaBlock m` from
`Order.Ideal.principal ⊥` equals ${\downarrow}\mathbf{j}_{\omega k + n}$. -/
theorem transfiniteIter_thetaBlock_omega0_mul_add_succ {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (n : ℕ) :
    Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥)
        (Ordinal.omega0 * k + n + 1) =
      Order.Ideal.principal
        (omegaSqJump (Ordinal.omega0 * k + n) (omega0_mul_add_lt_omega0_sq k n)) :=
  transfiniteIter_thetaBlock_step_block hk hkm
    (transfiniteIter_thetaBlock_omega0_mul hk hkm.le) n

/-- **Finite Block Closure Ordinal**: for every integer $m \ge 1$, the closure ordinal of
`thetaBlock m` starting from `Order.Ideal.principal ⊥` is `Ordinal.omega0 * m`. -/
theorem closureOrdinal_thetaBlock {m : ℕ} (hm : 1 ≤ m) :
    Order.closureOrdinal (thetaBlock m) (Order.Ideal.principal ⊥) = Ordinal.omega0 * m := by
  rw [(isInflationaryOperator_thetaBlock m).closureOrdinal_eq_iff]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [Function.IsFixedPt, transfiniteIter_thetaBlock_omega0_mul hm le_rfl]
    exact thetaBlock_initialJumpIdeal_omega0_mul hm
  · have hα_sq : α < Ordinal.omega0 ^ 2 := hα.trans (omega0_mul_lt_omega0_sq m)
    rcases eq_zero_or_eq_omega0_mul_or_eq_omega0_mul_add_succ hα_sq with
      rfl | ⟨k, hk, rfl⟩ | ⟨k, n, rfl⟩
    · rw [Function.IsFixedPt, Order.transfiniteIter_zero]
      exact thetaBlock_principal_ne_self m ⊥
    · have hkm : k < m := by
        simpa using (lt_omega0_mul_iff_omegaSqBlock_lt hα_sq).mp hα
      rw [Function.IsFixedPt, transfiniteIter_thetaBlock_omega0_mul hk hkm.le, thetaBlock_apply,
        jumpClosure_initialJumpIdeal_omega0_mul hk,
        finiteBlockUniformization_initialJumpIdeal_omega0_mul_of_lt hk hkm]
      intro h
      exact omegaSqJump_notMem_initialJumpIdeal _ (omega0_mul_lt_omega0_sq k)
        (h ▸ Order.Ideal.mem_principal_self)
    · rcases k with _ | r
      · have hcast :
            (Ordinal.omega0 : Ordinal.{0}) * (0 : ℕ) + ((n : Ordinal.{0}) + 1) =
              ((n + 1 : ℕ) : Ordinal.{0}) := by simp
        rw [Function.IsFixedPt, hcast, transfiniteIter_thetaBlock_natCast]
        exact thetaBlock_principal_ne_self m _
      · have hk1 : 1 ≤ r + 1 := Nat.succ_pos r
        have hkm : r + 1 < m := by
          have hblk :
              omegaSqBlock
                ((Ordinal.omega0 : Ordinal.{0}) * (r + 1 : ℕ) + ((n : Ordinal.{0}) + 1)) hα_sq <
                m :=
            (lt_omega0_mul_iff_omegaSqBlock_lt hα_sq).mp hα
          have hord_eq :
              (Ordinal.omega0 : Ordinal.{0}) * (r + 1 : ℕ) + ((n : Ordinal.{0}) + 1) =
                Ordinal.omega0 * (r + 1 : ℕ) + ((n + 1 : ℕ) : Ordinal.{0}) := by
            rw [Nat.cast_add_one n]
          rwa [omegaSqBlock_congr hord_eq hα_sq
            (omega0_mul_add_lt_omega0_sq (r + 1) (n + 1)),
            omegaSqBlock_omega0_mul_add] at hblk
        have hassoc :
            (Ordinal.omega0 : Ordinal.{0}) * (r + 1 : ℕ) + ((n : Ordinal.{0}) + 1) =
              Ordinal.omega0 * (r + 1 : ℕ) + n + 1 :=
          (add_assoc _ _ _).symm
        rw [Function.IsFixedPt, hassoc, transfiniteIter_thetaBlock_omega0_mul_add_succ hk1 hkm n]
        exact thetaBlock_principal_ne_self m _

/-- For every integer $m \ge 1$, the closure ordinal of `thetaBlock m` starting from
`⊥ : Order.Ideal TuringDegree.Total` equals `Ordinal.omega0 * m`. -/
theorem closureOrdinal_thetaBlock_bot {m : ℕ} (hm : 1 ≤ m) :
    Order.closureOrdinal (thetaBlock m) ⊥ = Ordinal.omega0 * m := by
  rw [← Order.Ideal.principal_bot, closureOrdinal_thetaBlock hm]

/-- For every integer $m \ge 1$, `Ordinal.omega0 * m` is the least ordinal stage at which
transfinite iteration of `thetaBlock m` from `Order.Ideal.principal ⊥` stabilizes. -/
theorem isLeast_fixedStage_thetaBlock {m : ℕ} (hm : 1 ≤ m) :
    IsLeast
      {α : Ordinal.{0} |
        Function.IsFixedPt (thetaBlock m)
          (Order.transfiniteIter (thetaBlock m) (Order.Ideal.principal ⊥) α)}
      (Ordinal.omega0 * m) := by
  rw [← closureOrdinal_thetaBlock hm]
  exact (isInflationaryOperator_thetaBlock m).isLeast_closureOrdinal (Order.Ideal.principal ⊥)

private lemma thetaBlockOrderHom_eq_toOrderHom (m : ℕ) :
    thetaBlockOrderHom m = (isInflationaryOperator_thetaBlock m).toOrderHom := rfl

/-- For every integer $m \ge 1$, the global least fixed point `(thetaBlockOrderHom m).lfp` is the
initial-segment ideal $A_{\omega m}$. -/
theorem lfp_thetaBlock {m : ℕ} (hm : 1 ≤ m) :
    (thetaBlockOrderHom m).lfp =
      initialJumpIdeal (Ordinal.omega0 * m)
        (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
        (omega0_mul_le_omega0_sq m) := by
  rw [thetaBlockOrderHom_eq_toOrderHom,
    ← (isInflationaryOperator_thetaBlock m).transfiniteIter_closureOrdinal_bot_eq_lfp,
    closureOrdinal_thetaBlock_bot hm, ← Order.Ideal.principal_bot,
    transfiniteIter_thetaBlock_omega0_mul hm le_rfl]

/-- **Finite Block Closure Ordinal and Least Fixed Point**: for every integer $m \ge 1$, the
closure ordinal of `thetaBlock m` from `Order.Ideal.principal ⊥` is `Ordinal.omega0 * m` and its
least fixed point is $A_{\omega m}$. -/
theorem closureOrdinal_and_lfp_thetaBlock {m : ℕ} (hm : 1 ≤ m) :
    Order.closureOrdinal (thetaBlock m) (Order.Ideal.principal ⊥) = Ordinal.omega0 * m ∧
      (thetaBlockOrderHom m).lfp =
        initialJumpIdeal (Ordinal.omega0 * m)
          (mul_pos Ordinal.omega0_pos (Nat.cast_pos'.mpr hm))
          (omega0_mul_le_omega0_sq m) :=
  ⟨closureOrdinal_thetaBlock hm, lfp_thetaBlock hm⟩

end Papers.arxiv_2608_25925
