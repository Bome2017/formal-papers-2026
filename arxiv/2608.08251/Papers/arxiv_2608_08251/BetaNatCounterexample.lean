module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kuznetsov, "The Algebra of
   compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact Hausdorff
   space $T$", arXiv:2608.08251v1, https://arxiv.org/abs/2608.08251v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08251.BezoutCriterion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexample for $\beta\mathbb{N}$ and Every $\beta D$

This module formalizes Section 4 of Evgeny Kuznetsov,
*The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact
Hausdorff space $T$* (`arXiv:2608.08251v1`), inside `namespace Papers.arxiv_2608_08251`:

1. **Order-isomorphism transport on compact opens**: functorial order isomorphism
   `TopologicalSpace.CompactOpens.orderIsoOfHomeomorph` and ring-isomorphism invariance
   `PrimeSpectrum.compactOpensOrderIsoOfRingEquiv`,
   `PrimeSpectrum.isHeytingLattice_compactOpens_iff_of_ringEquiv` via `PrimeSpectrum.comap`.
2. **The diagonal grid counterexample in $\ell^\infty(D, \mathbb{R})$**: for any embedding
   $\iota : \mathbb{N}_+ \times \mathbb{N}_+ \hookrightarrow D$ (and in particular for any
   bijection $e : \mathbb{N} \simeq \mathbb{N}_+ \times \mathbb{N}_+$, canonically
   `BoundedContinuousFunction.LinftyReal.pnatPairEquiv`), we construct $f$ (`gridF`), $g$
   (`gridG`), the colon ideal $J = (\sqrt{(g)} : f)$ (`gridColonIdeal`), row idempotents
   $e_j = \chi_{B_j}$ (`gridRowIdempotent`), row lower bounds $\delta_j$ (`gridRowLowerBound`),
   and diagonal elements $h = \chi_S f$ (`gridDiagElement`), proving:
   - `gridRowIdempotent_mem_gridColonIdeal`: every row idempotent $e_j$ belongs to $J$.
   - `exists_sum_abs_radical_eq_of_isCompact_specOpenOfIdeal`: compactness of $D(J)$ forces
     $\sqrt{J} = \sqrt{(k)}$ for a finite sum of absolute values $k = \sum |a_i|$.
   - `gridRowLowerBound_pos`: whenever $\sqrt{J} = \sqrt{(k)}$, every $\delta_j > 0$.
   - `gridDiagElement_mem_span`, `gridDiagElement_mem_radical_gridColonIdeal`: for a sufficiently
     fast growing sequence $(t_j)$, $h \in (k) \subseteq \sqrt{J}$.
   - `gridDiagElement_notMem_radical_gridColonIdeal`: whenever $t_j > j$, $h \notin \sqrt{J}$.
   - `not_exists_radical_gridColonIdeal_eq_span`, `not_isCompact_specOpenOfIdeal_gridColonIdeal`:
     $J$ does not have principal radical and $D(J)$ is not compact.
3. **Negative answer to the Bezhanishvili--Tressl question for $\beta\mathbb{N}$ and $\beta D$**:
   `PrimeSpectrum.not_isHeytingLattice_compactOpens_linftyNat`,
   `PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_nat`,
   `PrimeSpectrum.not_esakiaSpace_priestleyDual_stoneCech_nat`, and the general infinite-set
   corollaries `PrimeSpectrum.not_isHeytingLattice_compactOpens_linftyReal`,
   `PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_of_discrete`, and
   `PrimeSpectrum.not_esakiaSpace_priestleyDual_stoneCech_of_discrete`.

## Main declarations

- `TopologicalSpace.CompactOpens.orderIsoOfHomeomorph`,
  `TopologicalSpace.CompactOpens.coe_orderIsoOfHomeomorph_apply`,
  `TopologicalSpace.CompactOpens.coe_orderIsoOfHomeomorph_symm_apply`: order isomorphism of
  compact opens induced by a homeomorphism.
- `PrimeSpectrum.compactOpensOrderIsoOfRingEquiv`,
  `PrimeSpectrum.coe_compactOpensOrderIsoOfRingEquiv_apply`,
  `PrimeSpectrum.coe_compactOpensOrderIsoOfRingEquiv_symm_apply`,
  `PrimeSpectrum.isHeytingLattice_compactOpens_iff_of_ringEquiv`: transport of `CompactOpens`
  and `IsHeytingLattice` along a ring equivalence via `PrimeSpectrum.comap`.
- `BoundedContinuousFunction.LinftyReal.pnatPairEquiv`,
  `BoundedContinuousFunction.LinftyReal.indicator`,
  `BoundedContinuousFunction.LinftyReal.pushEmbedding`: canonical pairing $\mathbb{N} \simeq
  \mathbb{N}_+ \times \mathbb{N}_+$, subset indicators, and embedding pushforwards in
  `LinftyReal D`.
- `BoundedContinuousFunction.LinftyReal.gridF`, `BoundedContinuousFunction.LinftyReal.gridG`,
  `BoundedContinuousFunction.LinftyReal.gridColonIdeal`,
  `BoundedContinuousFunction.LinftyReal.gridRowSet`,
  `BoundedContinuousFunction.LinftyReal.gridRowIdempotent`,
  `BoundedContinuousFunction.LinftyReal.gridRowLowerBound`,
  `BoundedContinuousFunction.LinftyReal.gridDiagSet`,
  `BoundedContinuousFunction.LinftyReal.gridDiagElement`: the counterexample elements and ideal.
- `BoundedContinuousFunction.LinftyReal.gridRowIdempotent_mem_gridColonIdeal`,
  `BoundedContinuousFunction.LinftyReal.gridRowIdempotent_mem_gridColonIdeal_equiv`,
  `BoundedContinuousFunction.LinftyReal.exists_sum_abs_radical_eq_of_isCompact_specOpenOfIdeal`,
  `BoundedContinuousFunction.LinftyReal.gridRowLowerBound_pos`,
  `BoundedContinuousFunction.LinftyReal.gridRowLowerBound_pos_equiv`,
  `BoundedContinuousFunction.LinftyReal.exists_diagSeq`,
  `BoundedContinuousFunction.LinftyReal.gridDiagElement_mem_span`,
  `BoundedContinuousFunction.LinftyReal.gridDiagElement_mem_span_equiv`,
  `BoundedContinuousFunction.LinftyReal.gridDiagElement_notMem_radical_gridColonIdeal`,
  `BoundedContinuousFunction.LinftyReal.gridDiagElement_notMem_radical_gridColonIdeal_equiv`,
  `BoundedContinuousFunction.LinftyReal.not_exists_radical_gridColonIdeal_eq_span`,
  `BoundedContinuousFunction.LinftyReal.not_isCompact_specOpenOfIdeal_gridColonIdeal`:
  diagonal growth obstruction and non-compactness of $D(J)$.
- `PrimeSpectrum.not_isHeytingLattice_compactOpens_linftyReal_of_embedding`,
  `PrimeSpectrum.not_isHeytingLattice_compactOpens_linftyNat`,
  `PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_nat`,
  `PrimeSpectrum.not_esakiaSpace_priestleyDual_stoneCech_nat`,
  `PrimeSpectrum.not_isHeytingLattice_compactOpens_linftyReal`,
  `PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_of_discrete`,
  `PrimeSpectrum.not_esakiaSpace_priestleyDual_stoneCech_of_discrete`: non-Heyting and
  non-Esakia conclusions for $\ell^\infty(\mathbb{N}, \mathbb{R})$,
  $C(\beta\mathbb{N}, \mathbb{R})$, $\ell^\infty(D, \mathbb{R})$, and $C(\beta D, \mathbb{R})$.

## Source correspondence

- Evgeny Kuznetsov, `arXiv:2608.08251v1`, Section 4:
  - Section 4 (`sec:proposed-counterexample`): `BoundedContinuousFunction.LinftyReal.pnatPairEquiv`,
    `gridF`, `gridG`, `gridColonIdeal`, `gridRowSet`, `gridRowIdempotent`.
  - Lemma 13 (`lem:row-idempotents`):
    `BoundedContinuousFunction.LinftyReal.gridRowIdempotent_mem_gridColonIdeal`,
    `BoundedContinuousFunction.LinftyReal.gridRowIdempotent_mem_gridColonIdeal_equiv`.
  - Equation (1) (`eq:radical-k`):
    `BoundedContinuousFunction.LinftyReal.exists_sum_abs_radical_eq_of_isCompact_specOpenOfIdeal`.
  - Lemma 14 (`lem:row-lower-bound`):
    `BoundedContinuousFunction.LinftyReal.gridRowLowerBound`,
    `BoundedContinuousFunction.LinftyReal.nonempty_range_abs_gridRow`,
    `BoundedContinuousFunction.LinftyReal.bddBelow_range_abs_gridRow`,
    `BoundedContinuousFunction.LinftyReal.gridRowLowerBound_pos`,
    `BoundedContinuousFunction.LinftyReal.gridRowLowerBound_pos_equiv`.
  - Lemma 16 (`lem:h-in-k`): `BoundedContinuousFunction.LinftyReal.exists_diagSeq`,
    `BoundedContinuousFunction.LinftyReal.gridDiagSet`,
    `BoundedContinuousFunction.LinftyReal.gridDiagElement`,
    `BoundedContinuousFunction.LinftyReal.gridDiagElement_mem_span`,
    `BoundedContinuousFunction.LinftyReal.gridDiagElement_mem_span_equiv`.
  - Lemma 18 (`lem:h-not-radJ`):
    `BoundedContinuousFunction.LinftyReal.gridDiagElement_notMem_radical_gridColonIdeal`,
    `BoundedContinuousFunction.LinftyReal.gridDiagElement_notMem_radical_gridColonIdeal_equiv`,
    `BoundedContinuousFunction.LinftyReal.not_exists_radical_gridColonIdeal_eq_span`,
    `BoundedContinuousFunction.LinftyReal.not_isCompact_specOpenOfIdeal_gridColonIdeal`.
  - Theorem 19 (`claim:negative-answer`):
    `PrimeSpectrum.not_isHeytingLattice_compactOpens_linftyNat`,
    `PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_nat`,
    `PrimeSpectrum.not_esakiaSpace_priestleyDual_stoneCech_nat`.
  - Corollary 20 (`cor:beta-D`):
    `PrimeSpectrum.not_isHeytingLattice_compactOpens_linftyReal`,
    `PrimeSpectrum.not_isHeytingLattice_compactOpens_stoneCech_of_discrete`,
    `PrimeSpectrum.not_esakiaSpace_priestleyDual_stoneCech_of_discrete`.
-/

@[expose] public section

namespace Papers.arxiv_2608_08251

namespace TopologicalSpace.CompactOpens

open _root_.TopologicalSpace _root_.TopologicalSpace.CompactOpens

section HomeomorphTransport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism `e : X ≃ₜ Y` induces an order isomorphism between `CompactOpens X` and
`CompactOpens Y` via direct image. -/
def orderIsoOfHomeomorph (e : X ≃ₜ Y) : CompactOpens X ≃o CompactOpens Y where
  toFun U := U.map e e.continuous e.isOpenMap
  invFun V := V.map e.symm e.symm.continuous e.symm.isOpenMap
  left_inv U := CompactOpens.ext <| by
    simp only [coe_map]
    exact Equiv.symm_image_image e.toEquiv U
  right_inv V := CompactOpens.ext <| by
    simp only [coe_map]
    exact Equiv.image_symm_image e.toEquiv V
  map_rel_iff' := by
    intro U V
    change (U.map e e.continuous e.isOpenMap : Set Y) ⊆
      (V.map e e.continuous e.isOpenMap : Set Y) ↔ (U : Set X) ⊆ (V : Set X)
    rw [coe_map, coe_map, Set.image_subset_image_iff e.injective]

/-- Underlying set of the image of a compact open under `orderIsoOfHomeomorph e`. -/
@[simp]
theorem coe_orderIsoOfHomeomorph_apply (e : X ≃ₜ Y) (U : CompactOpens X) :
    ((orderIsoOfHomeomorph e U : CompactOpens Y) : Set Y) = e '' (U : Set X) := rfl

/-- Underlying set of the preimage of a compact open under `(orderIsoOfHomeomorph e).symm`. -/
@[simp]
theorem coe_orderIsoOfHomeomorph_symm_apply (e : X ≃ₜ Y) (V : CompactOpens Y) :
    (((orderIsoOfHomeomorph e).symm V : CompactOpens X) : Set X) = e.symm '' (V : Set Y) := rfl

end HomeomorphTransport

end TopologicalSpace.CompactOpens

namespace PrimeSpectrum

open _root_.PrimeSpectrum

section RingEquivTransport

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring equivalence `e : R ≃+* S` induces an order isomorphism between the compact opens of
`PrimeSpectrum R` and `PrimeSpectrum S` via `PrimeSpectrum.homeomorphOfRingEquiv` (whose underlying
maps are `PrimeSpectrum.comap`). -/
def compactOpensOrderIsoOfRingEquiv (e : R ≃+* S) :
    TopologicalSpace.CompactOpens (PrimeSpectrum R) ≃o
      TopologicalSpace.CompactOpens (PrimeSpectrum S) :=
  TopologicalSpace.CompactOpens.orderIsoOfHomeomorph (homeomorphOfRingEquiv e)

/-- Underlying set of the image of a compact open under `compactOpensOrderIsoOfRingEquiv e`. -/
@[simp]
theorem coe_compactOpensOrderIsoOfRingEquiv_apply (e : R ≃+* S)
    (U : TopologicalSpace.CompactOpens (PrimeSpectrum R)) :
    ((compactOpensOrderIsoOfRingEquiv e U :
      TopologicalSpace.CompactOpens (PrimeSpectrum S)) : Set (PrimeSpectrum S)) =
      homeomorphOfRingEquiv e '' (U : Set (PrimeSpectrum R)) := rfl

/-- Underlying set of `(compactOpensOrderIsoOfRingEquiv e).symm V`. -/
@[simp]
theorem coe_compactOpensOrderIsoOfRingEquiv_symm_apply (e : R ≃+* S)
    (V : TopologicalSpace.CompactOpens (PrimeSpectrum S)) :
    (((compactOpensOrderIsoOfRingEquiv e).symm V :
      TopologicalSpace.CompactOpens (PrimeSpectrum R)) : Set (PrimeSpectrum R)) =
      (homeomorphOfRingEquiv e).symm '' (V : Set (PrimeSpectrum S)) := rfl

/-- `IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum _))` is invariant under
ring equivalences. -/
theorem isHeytingLattice_compactOpens_iff_of_ringEquiv (e : R ≃+* S) :
    IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum R)) ↔
      IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum S)) :=
  (compactOpensOrderIsoOfRingEquiv e).isHeytingLattice_iff

end RingEquivTransport

end PrimeSpectrum

namespace BoundedContinuousFunction.LinftyReal

/-- Canonical bijection $\mathbb{N} \simeq \mathbb{N}_+ \times \mathbb{N}_+$ built from
`Nat.pairEquiv` and `Equiv.pnatEquivNat`. -/
def pnatPairEquiv : ℕ ≃ ℕ+ × ℕ+ :=
  Nat.pairEquiv.symm.trans (Equiv.pnatEquivNat.symm.prodCongr Equiv.pnatEquivNat.symm)

section Helpers

variable {D : Type*}

/-- Characteristic function $\chi_S \in \ell^\infty(D, \mathbb{R})$ of a subset $S \subseteq D$. -/
noncomputable def indicator (S : Set D) : LinftyReal D :=
  ofBound (fun d ↦ @ite ℝ (d ∈ S) (Classical.propDecidable _) 1 0) 1 fun d ↦ by
    split_ifs <;> norm_num

/-- Definitional unfolding of `indicator`. -/
theorem indicator_def (S : Set D) :
    indicator S = ofBound (fun d ↦ @ite ℝ (d ∈ S) (Classical.propDecidable _) 1 0) 1
      (fun d ↦ by split_ifs <;> norm_num) := rfl

/-- Pointwise evaluation of `indicator S` at `d ∈ S`. -/
@[simp]
theorem indicator_apply_of_mem {S : Set D} {d : D} (hd : d ∈ S) :
    indicator S d = 1 := by
  rw [indicator_def, ofBound_apply]
  split_ifs
  rfl

/-- Pointwise evaluation of `indicator S` at `d ∉ S`. -/
@[simp]
theorem indicator_apply_of_notMem {S : Set D} {d : D} (hd : d ∉ S) :
    indicator S d = 0 := by
  rw [indicator_def, ofBound_apply]
  split_ifs
  rfl

/-- Every indicator function $\chi_S$ is an idempotent in $\ell^\infty(D, \mathbb{R})$. -/
theorem indicator_sq (S : Set D) : indicator S ^ 2 = indicator S := by
  ext d
  rw [pow_apply]
  by_cases hd : d ∈ S
  · simp only [indicator_apply_of_mem hd, one_pow]
  · simp only [indicator_apply_of_notMem hd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]

/-- Every positive power of an indicator function equals itself. -/
theorem indicator_pow (S : Set D) {m : ℕ} (hm : 0 < m) : indicator S ^ m = indicator S := by
  ext d
  rw [pow_apply]
  by_cases hd : d ∈ S
  · simp only [indicator_apply_of_mem hd, one_pow]
  · simp only [indicator_apply_of_notMem hd, zero_pow hm.ne']

/-- Push a uniformly bounded function $\varphi : \alpha \to \mathbb{R}$ forward along an
embedding $\iota : \alpha \hookrightarrow D$, extending by $0$ outside the range of $\iota$. -/
noncomputable def pushEmbedding {α : Type*} (ι : α ↪ D) (φ : α → ℝ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ a : α, |φ a| ≤ C) : LinftyReal D :=
  ofBound
    (fun d ↦ @dite ℝ (∃ a : α, ι a = d) (Classical.propDecidable _)
      (fun h ↦ φ h.choose) (fun _ ↦ 0))
    C
    fun d ↦ by
      split_ifs with h
      · exact hC h.choose
      · simpa only [abs_zero] using hC0

/-- Definitional unfolding of `pushEmbedding`. -/
theorem pushEmbedding_def {α : Type*} (ι : α ↪ D) (φ : α → ℝ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ a : α, |φ a| ≤ C) :
    pushEmbedding ι φ C hC0 hC =
      ofBound (fun d ↦ @dite ℝ (∃ a : α, ι a = d) (Classical.propDecidable _)
        (fun h ↦ φ h.choose) (fun _ ↦ 0)) C
        (fun d ↦ by
          split_ifs with h
          · exact hC h.choose
          · simpa only [abs_zero] using hC0) := rfl

/-- Evaluating `pushEmbedding ι φ C hC0 hC` at `ι a` recovers `φ a`. -/
@[simp]
theorem pushEmbedding_apply_map {α : Type*} (ι : α ↪ D) (φ : α → ℝ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ a : α, |φ a| ≤ C) (a : α) :
    pushEmbedding ι φ C hC0 hC (ι a) = φ a := by
  rw [pushEmbedding_def, ofBound_apply]
  split_ifs with h
  · exact congrArg φ (ι.injective h.choose_spec)
  · exact False.elim (h ⟨a, rfl⟩)

/-- Evaluating `pushEmbedding ι φ C hC0 hC` outside `Set.range ι` returns `0`. -/
@[simp]
theorem pushEmbedding_apply_of_notMem_range {α : Type*} (ι : α ↪ D) (φ : α → ℝ) (C : ℝ)
    (hC0 : 0 ≤ C) (hC : ∀ a : α, |φ a| ≤ C) {d : D} (hd : d ∉ Set.range ι) :
    pushEmbedding ι φ C hC0 hC d = 0 := by
  rw [pushEmbedding_def, ofBound_apply]
  split_ifs with h
  · exact False.elim (hd ⟨h.choose, h.choose_spec⟩)
  · rfl

end Helpers

section CounterexampleConstruction

variable {D : Type*} (ι : ℕ+ × ℕ+ ↪ D)

/-- The counterexample sequence $f \in \ell^\infty(D, \mathbb{R})$ taking the value $e^{-t}$ at
$\iota(j, t)$ and $0$ off the range of $\iota$. -/
noncomputable def gridF : LinftyReal D :=
  pushEmbedding ι (fun p ↦ Real.exp (-(p.2 : ℝ))) 1 zero_le_one fun p ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [Nat.cast_nonneg (α := ℝ) (p.2 : ℕ)]

/-- Definitional unfolding of `gridF`. -/
theorem gridF_def :
    gridF ι = pushEmbedding ι (fun p ↦ Real.exp (-(p.2 : ℝ))) 1 zero_le_one (fun p ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [Nat.cast_nonneg (α := ℝ) (p.2 : ℕ)]) := rfl

/-- Evaluating `gridF ι` at a grid point $\iota(j, t)$ returns $e^{-t}$. -/
@[simp]
theorem gridF_apply_map (j t : ℕ+) :
    gridF ι (ι (j, t)) = Real.exp (-(t : ℝ)) := by
  rw [gridF_def, pushEmbedding_apply_map]

/-- Evaluating `gridF ι` outside `Set.range ι` returns `0`. -/
@[simp]
theorem gridF_apply_of_notMem_range {d : D} (hd : d ∉ Set.range ι) :
    gridF ι d = 0 := by
  rw [gridF_def, pushEmbedding_apply_of_notMem_range _ _ _ _ _ hd]

/-- Evaluating `gridF` for a bijection `e : ℕ ≃ ℕ+ × ℕ+` at `n : ℕ`. -/
theorem gridF_equiv_apply (e : ℕ ≃ ℕ+ × ℕ+) (n : ℕ) :
    gridF e.symm.toEmbedding n = Real.exp (-((e n).2 : ℝ)) := by
  have hn : e.symm.toEmbedding (e n) = n := e.symm_apply_apply n
  calc gridF e.symm.toEmbedding n
      = gridF e.symm.toEmbedding (e.symm.toEmbedding (e n)) := by rw [hn]
    _ = Real.exp (-((e n).2 : ℝ)) := gridF_apply_map e.symm.toEmbedding (e n).1 (e n).2

/-- The counterexample sequence $g \in \ell^\infty(D, \mathbb{R})$ taking the value $e^{-jt}$ at
$\iota(j, t)$ and $0$ off the range of $\iota$. -/
noncomputable def gridG : LinftyReal D :=
  pushEmbedding ι (fun p ↦ Real.exp (-((p.1 : ℝ) * (p.2 : ℝ)))) 1 zero_le_one fun p ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hnonneg : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) :=
      mul_nonneg (Nat.cast_nonneg (p.1 : ℕ)) (Nat.cast_nonneg (p.2 : ℕ))
    linarith

/-- Definitional unfolding of `gridG`. -/
theorem gridG_def :
    gridG ι = pushEmbedding ι (fun p ↦ Real.exp (-((p.1 : ℝ) * (p.2 : ℝ)))) 1 zero_le_one
      (fun p ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have hnonneg : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) :=
          mul_nonneg (Nat.cast_nonneg (p.1 : ℕ)) (Nat.cast_nonneg (p.2 : ℕ))
        linarith) := rfl

/-- Evaluating `gridG ι` at a grid point $\iota(j, t)$ returns $e^{-jt}$. -/
@[simp]
theorem gridG_apply_map (j t : ℕ+) :
    gridG ι (ι (j, t)) = Real.exp (-((j : ℝ) * (t : ℝ))) := by
  rw [gridG_def, pushEmbedding_apply_map]

/-- Evaluating `gridG ι` outside `Set.range ι` returns `0`. -/
@[simp]
theorem gridG_apply_of_notMem_range {d : D} (hd : d ∉ Set.range ι) :
    gridG ι d = 0 := by
  rw [gridG_def, pushEmbedding_apply_of_notMem_range _ _ _ _ _ hd]

/-- Evaluating `gridG` for a bijection `e : ℕ ≃ ℕ+ × ℕ+` at `n : ℕ`. -/
theorem gridG_equiv_apply (e : ℕ ≃ ℕ+ × ℕ+) (n : ℕ) :
    gridG e.symm.toEmbedding n = Real.exp (-(((e n).1 : ℝ) * ((e n).2 : ℝ))) := by
  have hn : e.symm.toEmbedding (e n) = n := e.symm_apply_apply n
  calc gridG e.symm.toEmbedding n
      = gridG e.symm.toEmbedding (e.symm.toEmbedding (e n)) := by rw [hn]
    _ = Real.exp (-(((e n).1 : ℝ) * ((e n).2 : ℝ))) :=
      gridG_apply_map e.symm.toEmbedding (e n).1 (e n).2

/-- The colon ideal $J = (\sqrt{(g)} : f)$ in $\ell^\infty(D, \mathbb{R})$. -/
noncomputable def gridColonIdeal : Ideal (LinftyReal D) :=
  (Ideal.span {gridG ι}).radical.colon (Ideal.span {gridF ι})

/-- Definitional unfolding of `gridColonIdeal`. -/
theorem gridColonIdeal_def :
    gridColonIdeal ι = (Ideal.span {gridG ι}).radical.colon (Ideal.span {gridF ι}) := rfl

/-- The $j$-th row $B_j = \{\iota(j, t) \mid t \in \mathbb{N}_+\} \subseteq D$. -/
def gridRowSet (j : ℕ+) : Set D :=
  Set.range fun t : ℕ+ ↦ ι (j, t)

/-- Definitional unfolding of `gridRowSet`. -/
theorem gridRowSet_def (j : ℕ+) :
    gridRowSet ι j = Set.range fun t : ℕ+ ↦ ι (j, t) := rfl

/-- Membership characterization for `gridRowSet`. -/
@[simp]
theorem mem_gridRowSet_iff (j : ℕ+) (d : D) :
    d ∈ gridRowSet ι j ↔ ∃ t : ℕ+, ι (j, t) = d := Iff.rfl

/-- Under a bijection `e : ℕ ≃ ℕ+ × ℕ+`, `gridRowSet e.symm.toEmbedding j` is the preimage of
`{j} ×ˢ Set.univ`. -/
theorem gridRowSet_equiv (e : ℕ ≃ ℕ+ × ℕ+) (j : ℕ+) :
    gridRowSet e.symm.toEmbedding j = e ⁻¹' ({j} ×ˢ Set.univ) := by
  ext n
  simp only [mem_gridRowSet_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_univ, and_true]
  constructor
  · rintro ⟨t, rfl⟩
    change (e (e.symm (j, t))).1 = j
    simp
  · intro h
    refine ⟨(e n).2, ?_⟩
    change e.symm (j, (e n).2) = n
    rw [← h, Prod.mk.eta, e.symm_apply_apply]

/-- The $j$-th row idempotent $e_j = \chi_{B_j}$ in $\ell^\infty(D, \mathbb{R})$. -/
noncomputable def gridRowIdempotent (j : ℕ+) : LinftyReal D :=
  indicator (gridRowSet ι j)

/-- Definitional unfolding of `gridRowIdempotent`. -/
theorem gridRowIdempotent_def (j : ℕ+) :
    gridRowIdempotent ι j = indicator (gridRowSet ι j) := rfl

/-- Each row idempotent $e_j$ satisfies $e_j^2 = e_j$. -/
theorem gridRowIdempotent_sq (j : ℕ+) :
    gridRowIdempotent ι j ^ 2 = gridRowIdempotent ι j :=
  indicator_sq (gridRowSet ι j)

/-- Every row idempotent $e_j$ belongs to the colon ideal $J = (\sqrt{(g)} : f)$. -/
theorem gridRowIdempotent_mem_gridColonIdeal (j : ℕ+) :
    gridRowIdempotent ι j ∈ gridColonIdeal ι := by
  rw [gridColonIdeal_def, PrimeSpectrum.mem_radical_span_singleton_colon_iff]
  refine ⟨j, ?_⟩
  have hpow : (gridRowIdempotent ι j * gridF ι) ^ (j : ℕ) =
      gridRowIdempotent ι j * gridG ι := by
    rw [mul_pow, gridRowIdempotent_def, indicator_pow (gridRowSet ι j) j.pos]
    ext d
    rw [mul_apply, mul_apply, pow_apply]
    by_cases hd : d ∈ gridRowSet ι j
    · obtain ⟨t, rfl⟩ := hd
      rw [indicator_apply_of_mem (⟨t, rfl⟩ : ι (j, t) ∈ gridRowSet ι j), one_mul, one_mul,
        gridF_apply_map, gridG_apply_map, ← Real.exp_nat_mul]
      congr 1
      ring
    · rw [indicator_apply_of_notMem hd, zero_mul, zero_mul]
  rw [hpow]
  exact Ideal.mul_mem_left _ (gridRowIdempotent ι j) (Ideal.subset_span rfl)

/-- Specialization of `gridRowIdempotent_mem_gridColonIdeal` to any bijection
`e : ℕ ≃ ℕ+ × ℕ+`. -/
theorem gridRowIdempotent_mem_gridColonIdeal_equiv (e : ℕ ≃ ℕ+ × ℕ+) (j : ℕ+) :
    gridRowIdempotent e.symm.toEmbedding j ∈ gridColonIdeal e.symm.toEmbedding :=
  gridRowIdempotent_mem_gridColonIdeal e.symm.toEmbedding j

/-- Compactness of $D(J)$ in `PrimeSpectrum (LinftyReal D)` yields a finite sum of absolute values
$k = \sum_{a \in s} |a|$ with $a \in J$ such that $D(J) = D(k)$ and $\sqrt{J} = \sqrt{(k)}$. -/
theorem exists_sum_abs_radical_eq_of_isCompact_specOpenOfIdeal (J : Ideal (LinftyReal D))
    (hcomp : IsCompact (PrimeSpectrum.specOpenOfIdeal J)) :
    ∃ (t : Finset {a : LinftyReal D // a ∈ J}),
      PrimeSpectrum.specOpenOfIdeal J =
          (PrimeSpectrum.basicOpen (∑ a ∈ t, |a.1|) : Set (PrimeSpectrum (LinftyReal D))) ∧
        J.radical = (Ideal.span {∑ a ∈ t, |a.1|}).radical := by
  have hcov : PrimeSpectrum.specOpenOfIdeal J ⊆
      ⋃ a : {a : LinftyReal D // a ∈ J},
        (PrimeSpectrum.basicOpen a.1 : Set (PrimeSpectrum (LinftyReal D))) := by
    intro p hp
    rw [PrimeSpectrum.mem_specOpenOfIdeal_iff] at hp
    obtain ⟨a, haJ, hpa⟩ := hp
    exact Set.mem_iUnion.mpr ⟨⟨a, haJ⟩, hpa⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun a : {a : LinftyReal D // a ∈ J} ↦
      (PrimeSpectrum.basicOpen a.1 : Set (PrimeSpectrum (LinftyReal D))))
    (fun _ ↦ PrimeSpectrum.isOpen_basicOpen) hcov
  let k : LinftyReal D := ∑ a ∈ t, |a.1|
  have hspec :
      PrimeSpectrum.specOpenOfIdeal
          (Ideal.span ((Subtype.val '' (t : Set {a : LinftyReal D // a ∈ J})))) =
        PrimeSpectrum.specOpenOfIdeal (Ideal.span {k}) := by
    rw [span_image_finset_eq_span_sum_abs t (Subtype.val : {a : LinftyReal D // a ∈ J} → _)]
  have hopen_eq : (⋃ a ∈ t, (PrimeSpectrum.basicOpen a.1 : Set (PrimeSpectrum (LinftyReal D)))) =
      (PrimeSpectrum.basicOpen k : Set (PrimeSpectrum (LinftyReal D))) := by
    rw [← PrimeSpectrum.specOpenOfIdeal_span_singleton k, ← hspec]
    ext p
    simp only [Set.mem_iUnion, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, exists_prop,
      PrimeSpectrum.mem_specOpenOfIdeal_iff]
    constructor
    · rintro ⟨a, hat, hpa⟩
      exact ⟨a.1, Ideal.subset_span ⟨a, hat, rfl⟩, hpa⟩
    · rintro ⟨x, hx, hpx⟩
      by_contra hnone
      simp only [not_exists, not_and, Classical.not_not] at hnone
      have hle : Ideal.span (Subtype.val '' (t : Set {a : LinftyReal D // a ∈ J})) ≤ p.asIdeal := by
        rw [Ideal.span_le]
        rintro _ ⟨a, hat, rfl⟩
        exact hnone a hat
      exact hpx (hle hx)
  have hDJ_eq : PrimeSpectrum.specOpenOfIdeal J =
      (PrimeSpectrum.basicOpen k : Set (PrimeSpectrum (LinftyReal D))) := by
    refine le_antisymm ?_ ?_
    · exact ht.trans hopen_eq.le
    · rw [← hopen_eq]
      refine Set.iUnion₂_subset fun a _ p hpa ↦ ?_
      exact PrimeSpectrum.mem_specOpenOfIdeal_iff.mpr ⟨a.1, a.2, hpa⟩
  refine ⟨t, hDJ_eq, ?_⟩
  rw [← PrimeSpectrum.specOpenOfIdeal_eq_iff_radical_eq,
    PrimeSpectrum.specOpenOfIdeal_span_singleton]
  exact hDJ_eq

/-- The rowwise infimum $\delta_j = \inf_{t \ge 1} |k(\iota(j, t))|$. -/
noncomputable def gridRowLowerBound (k : LinftyReal D) (j : ℕ+) : ℝ :=
  sInf (Set.range fun t : ℕ+ ↦ |k (ι (j, t))|)

/-- Definitional unfolding of `gridRowLowerBound`. -/
theorem gridRowLowerBound_def (k : LinftyReal D) (j : ℕ+) :
    gridRowLowerBound ι k j = sInf (Set.range fun t : ℕ+ ↦ |k (ι (j, t))|) := rfl

/-- Specialization of `gridRowLowerBound` to any bijection `e : ℕ ≃ ℕ+ × ℕ+`. -/
theorem gridRowLowerBound_equiv_def (k : LinftyReal ℕ) (e : ℕ ≃ ℕ+ × ℕ+) (j : ℕ+) :
    gridRowLowerBound e.symm.toEmbedding k j =
      sInf (Set.range fun t : ℕ+ ↦ |k (e.symm (j, t))|) := rfl

/-- The set $\{|k(\iota(j, t))| \mid t \in \mathbb{N}_+\}$ is nonempty. -/
theorem nonempty_range_abs_gridRow (k : LinftyReal D) (j : ℕ+) :
    (Set.range fun t : ℕ+ ↦ |k (ι (j, t))|).Nonempty :=
  ⟨|k (ι (j, 1))|, 1, rfl⟩

/-- The set $\{|k(\iota(j, t))| \mid t \in \mathbb{N}_+\}$ is bounded below by $0$. -/
theorem bddBelow_range_abs_gridRow (k : LinftyReal D) (j : ℕ+) :
    BddBelow (Set.range fun t : ℕ+ ↦ |k (ι (j, t))|) :=
  ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩

/-- For every $t \in \mathbb{N}_+$, $\delta_j \le |k(\iota(j, t))|$. -/
theorem gridRowLowerBound_le (k : LinftyReal D) (j t : ℕ+) :
    gridRowLowerBound ι k j ≤ |k (ι (j, t))| :=
  csInf_le (bddBelow_range_abs_gridRow ι k j) ⟨t, rfl⟩

/-- Whenever $\sqrt{J} = \sqrt{(k)}$, the rowwise infimum $\delta_j$ is strictly positive for
every $j \in \mathbb{N}_+$. -/
theorem gridRowLowerBound_pos {k : LinftyReal D}
    (hk : (gridColonIdeal ι).radical = (Ideal.span {k}).radical) (j : ℕ+) :
    0 < gridRowLowerBound ι k j := by
  have he_rad : gridRowIdempotent ι j ∈ (Ideal.span {k}).radical := by
    rw [← hk]
    exact Ideal.le_radical (gridRowIdempotent_mem_gridColonIdeal ι j)
  obtain ⟨m, hm⟩ := he_rad
  have he_span : gridRowIdempotent ι j ∈ Ideal.span {k} := by
    cases m with
    | zero =>
      rw [pow_zero] at hm
      simpa only [mul_one] using Ideal.mul_mem_left _ (gridRowIdempotent ι j) hm
    | succ m' =>
      rwa [gridRowIdempotent_def, indicator_pow (gridRowSet ι j) (Nat.succ_pos m')] at hm
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp he_span
  obtain ⟨C, _, hC⟩ := b.exists_abs_le
  have hrow : ∀ t : ℕ+, 1 = k (ι (j, t)) * b (ι (j, t)) := fun t ↦ by
    have he1 : gridRowIdempotent ι j (ι (j, t)) = 1 :=
      indicator_apply_of_mem ⟨t, rfl⟩
    rw [← he1, hb, mul_apply]
  have hb1_ne : b (ι (j, 1)) ≠ 0 := fun h0 ↦ by
    have h1 := hrow 1
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1
  have hCpos : 0 < C := (abs_pos.mpr hb1_ne).trans_le (hC (ι (j, 1)))
  have hlb : ∀ x ∈ Set.range (fun t : ℕ+ ↦ |k (ι (j, t))|), 1 / C ≤ x := by
    rintro _ ⟨t, rfl⟩
    have h1 : (1 : ℝ) = |k (ι (j, t))| * |b (ι (j, t))| := by
      have hmul := congrArg abs (hrow t)
      rwa [abs_one, abs_mul] at hmul
    have hle : 1 ≤ |k (ι (j, t))| * C := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hC (ι (j, t))) (abs_nonneg _)
    exact (div_le_iff₀ hCpos).mpr hle
  have hinf : 1 / C ≤ gridRowLowerBound ι k j :=
    le_csInf (nonempty_range_abs_gridRow ι k j) hlb
  exact lt_of_lt_of_le (one_div_pos.mpr hCpos) hinf

/-- Specialization of `gridRowLowerBound_pos` to any bijection `e : ℕ ≃ ℕ+ × ℕ+`. -/
theorem gridRowLowerBound_pos_equiv (e : ℕ ≃ ℕ+ × ℕ+) {k : LinftyReal ℕ}
    (hk : (gridColonIdeal e.symm.toEmbedding).radical = (Ideal.span {k}).radical) (j : ℕ+) :
    0 < sInf (Set.range fun t : ℕ+ ↦ |k (e.symm (j, t))|) :=
  gridRowLowerBound_pos e.symm.toEmbedding hk j

/-- For any real sequence $\delta : \mathbb{N}_+ \to \mathbb{R}$, there exists a positive-integer
sequence $t : \mathbb{N}_+ \to \mathbb{N}_+$ with $t_j > j + \max\{0, -\log(\delta_j)\}$ for
all $j$. -/
theorem exists_diagSeq (δ : ℕ+ → ℝ) :
    ∃ t : ℕ+ → ℕ+, ∀ j : ℕ+, (j : ℝ) + max 0 (-Real.log (δ j)) < (t j : ℝ) := by
  choose n hn using fun j : ℕ+ ↦ exists_nat_gt ((j : ℝ) + max 0 (-Real.log (δ j)))
  refine ⟨fun j ↦ (n j).succPNat, fun j ↦ ?_⟩
  have hcast : (((n j).succPNat : ℕ+) : ℝ) = (n j : ℝ) + 1 := by
    rw [show (((n j).succPNat : ℕ+) : ℝ) = (((n j).succPNat : ℕ) : ℝ) from rfl,
      Nat.succPNat_coe]
    push_cast
    ring
  rw [hcast]
  linarith [hn j]

/-- The diagonal subset $S = \{\iota(j, t_j) \mid j \in \mathbb{N}_+\} \subseteq D$. -/
def gridDiagSet (t : ℕ+ → ℕ+) : Set D :=
  Set.range fun j : ℕ+ ↦ ι (j, t j)

/-- Definitional unfolding of `gridDiagSet`. -/
theorem gridDiagSet_def (t : ℕ+ → ℕ+) :
    gridDiagSet ι t = Set.range fun j : ℕ+ ↦ ι (j, t j) := rfl

/-- Membership characterization for `gridDiagSet`. -/
@[simp]
theorem mem_gridDiagSet_iff (t : ℕ+ → ℕ+) (d : D) :
    d ∈ gridDiagSet ι t ↔ ∃ j : ℕ+, ι (j, t j) = d := Iff.rfl

/-- Under a bijection `e : ℕ ≃ ℕ+ × ℕ+`, `gridDiagSet e.symm.toEmbedding t` is the preimage of
`{(j, t j) | j : ℕ+}`. -/
theorem gridDiagSet_equiv (e : ℕ ≃ ℕ+ × ℕ+) (t : ℕ+ → ℕ+) :
    gridDiagSet e.symm.toEmbedding t = e ⁻¹' {(j, t j) | j : ℕ+} := by
  ext n
  simp only [mem_gridDiagSet_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, by simp⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change e.symm (j, t j) = n
    rw [hj, e.symm_apply_apply]

/-- The diagonal element $h = \chi_S f$ in $\ell^\infty(D, \mathbb{R})$. -/
noncomputable def gridDiagElement (t : ℕ+ → ℕ+) : LinftyReal D :=
  indicator (gridDiagSet ι t) * gridF ι

/-- Definitional unfolding of `gridDiagElement`. -/
theorem gridDiagElement_def (t : ℕ+ → ℕ+) :
    gridDiagElement ι t = indicator (gridDiagSet ι t) * gridF ι := rfl

/-- Evaluating `gridDiagElement ι t` at a diagonal point $\iota(j, t_j)$ returns $e^{-t_j}$. -/
@[simp]
theorem gridDiagElement_apply_diag (t : ℕ+ → ℕ+) (j : ℕ+) :
    gridDiagElement ι t (ι (j, t j)) = Real.exp (-(t j : ℝ)) := by
  rw [gridDiagElement_def, mul_apply, indicator_apply_of_mem, one_mul, gridF_apply_map]
  exact ⟨j, rfl⟩

/-- Evaluating `gridDiagElement ι t` off the diagonal subset `gridDiagSet ι t` returns `0`. -/
@[simp]
theorem gridDiagElement_apply_of_notMem (t : ℕ+ → ℕ+) {d : D} (hd : d ∉ gridDiagSet ι t) :
    gridDiagElement ι t d = 0 := by
  rw [gridDiagElement_def, mul_apply, indicator_apply_of_notMem hd, zero_mul]

/-- Whenever $\sqrt{J} = \sqrt{(k)}$ and $t_j > j + \max\{0, -\log(\delta_j)\}$ for all $j$,
the diagonal element $h = \chi_S f$ belongs to $(k)$. -/
theorem gridDiagElement_mem_span {k : LinftyReal D}
    (hk : (gridColonIdeal ι).radical = (Ideal.span {k}).radical) (t : ℕ+ → ℕ+)
    (ht : ∀ j : ℕ+,
      (j : ℝ) + max 0 (-Real.log (gridRowLowerBound ι k j)) < (t j : ℝ)) :
    gridDiagElement ι t ∈ Ideal.span {k} := by
  classical
  have hδpos : ∀ j : ℕ+, 0 < gridRowLowerBound ι k j := gridRowLowerBound_pos ι hk
  let q : LinftyReal D :=
    ofBound (fun d ↦ if k d = 0 then 0 else gridDiagElement ι t d / k d) 1 fun d ↦ by
      split_ifs with hkd
      · norm_num
      · by_cases hd : d ∈ gridDiagSet ι t
        · obtain ⟨j, rfl⟩ := hd
          have hδj := hδpos j
          have hle_k : gridRowLowerBound ι k j ≤ |k (ι (j, t j))| :=
            gridRowLowerBound_le ι k j (t j)
          have hlt_exp : Real.exp (-(t j : ℝ)) < Real.exp (-(j : ℝ)) *
              gridRowLowerBound ι k j := by
            have h1 : (j : ℝ) - Real.log (gridRowLowerBound ι k j) < (t j : ℝ) := by
              linarith [ht j, le_max_right 0 (-Real.log (gridRowLowerBound ι k j))]
            have h2 : -(t j : ℝ) < -(j : ℝ) + Real.log (gridRowLowerBound ι k j) := by linarith
            calc Real.exp (-(t j : ℝ))
                < Real.exp (-(j : ℝ) + Real.log (gridRowLowerBound ι k j)) :=
                  Real.exp_lt_exp.mpr h2
              _ = Real.exp (-(j : ℝ)) * Real.exp (Real.log (gridRowLowerBound ι k j)) :=
                  Real.exp_add _ _
              _ = Real.exp (-(j : ℝ)) * gridRowLowerBound ι k j := by
                  rw [Real.exp_log hδj]
          have hdiv_lt : Real.exp (-(t j : ℝ)) / gridRowLowerBound ι k j <
              Real.exp (-(j : ℝ)) := (div_lt_iff₀ hδj).mpr hlt_exp
          have hexp_le : Real.exp (-(j : ℝ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
          rw [abs_div, gridDiagElement_apply_diag, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(t j : ℝ)) / |k (ι (j, t j))|
              ≤ Real.exp (-(t j : ℝ)) / gridRowLowerBound ι k j :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le hδj hle_k
            _ ≤ Real.exp (-(j : ℝ)) := hdiv_lt.le
            _ ≤ 1 := hexp_le
        · rw [gridDiagElement_apply_of_notMem ι t hd, zero_div, abs_zero]
          exact zero_le_one
  have hqk : q * k = gridDiagElement ι t := by
    ext d
    rw [mul_apply, ofBound_apply]
    split_ifs with hkd
    · have hnot : d ∉ gridDiagSet ι t := by
        rintro ⟨j, rfl⟩
        have hpos := hδpos j
        have hle := gridRowLowerBound_le ι k j (t j)
        rw [hkd, abs_zero] at hle
        linarith
      rw [gridDiagElement_apply_of_notMem ι t hnot, zero_mul]
    · exact div_mul_cancel₀ _ hkd
  rw [Ideal.mem_span_singleton, ← hqk]
  exact dvd_mul_left k q

/-- Specialization of `gridDiagElement_mem_span` to any bijection `e : ℕ ≃ ℕ+ × ℕ+`. -/
theorem gridDiagElement_mem_span_equiv (e : ℕ ≃ ℕ+ × ℕ+) {k : LinftyReal ℕ}
    (hk : (gridColonIdeal e.symm.toEmbedding).radical = (Ideal.span {k}).radical)
    (t : ℕ+ → ℕ+)
    (ht : ∀ j : ℕ+,
      (j : ℝ) + max 0 (-Real.log (sInf (Set.range fun s : ℕ+ ↦ |k (e.symm (j, s))|))) <
        (t j : ℝ)) :
    gridDiagElement e.symm.toEmbedding t ∈ Ideal.span {k} :=
  gridDiagElement_mem_span e.symm.toEmbedding hk t ht

/-- Under the hypotheses of `gridDiagElement_mem_span`, $h$ belongs to $\sqrt{J}$. -/
theorem gridDiagElement_mem_radical_gridColonIdeal {k : LinftyReal D}
    (hk : (gridColonIdeal ι).radical = (Ideal.span {k}).radical) (t : ℕ+ → ℕ+)
    (ht : ∀ j : ℕ+,
      (j : ℝ) + max 0 (-Real.log (gridRowLowerBound ι k j)) < (t j : ℝ)) :
    gridDiagElement ι t ∈ (gridColonIdeal ι).radical := by
  rw [hk]
  exact Ideal.le_radical (gridDiagElement_mem_span ι hk t ht)

/-- For any sequence $t : \mathbb{N}_+ \to \mathbb{N}_+$ with $t_j > j$ for all $j$, the
diagonal element $h = \chi_S f$ does not belong to $\sqrt{J}$. -/
theorem gridDiagElement_notMem_radical_gridColonIdeal (t : ℕ+ → ℕ+)
    (ht : ∀ j : ℕ+, (j : ℝ) < (t j : ℝ)) :
    gridDiagElement ι t ∉ (gridColonIdeal ι).radical := by
  intro hmem
  obtain ⟨r, hr⟩ := hmem
  have hrf : gridDiagElement ι t ^ r * gridF ι ∈ (Ideal.span {gridG ι}).radical := by
    have hr' := hr
    rw [gridColonIdeal_def, PrimeSpectrum.mem_radical_span_singleton_colon_iff] at hr'
    exact hr'
  obtain ⟨m, hm⟩ := hrf
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨C, _, hC⟩ := c.exists_abs_le
  obtain ⟨N, hCN⟩ := exists_nat_gt C
  let j : ℕ+ := ⟨m * (r + 1) + N + 1, Nat.succ_pos _⟩
  have hval : ((gridDiagElement ι t ^ r * gridF ι) ^ m) (ι (j, t j)) =
      (c * gridG ι) (ι (j, t j)) := by
    rw [hc, mul_comm]
  rw [pow_apply, mul_apply, pow_apply, gridDiagElement_apply_diag, gridF_apply_map,
    mul_apply, gridG_apply_map] at hval
  have hlhs : ((Real.exp (-(t j : ℝ))) ^ r * Real.exp (-(t j : ℝ))) ^ m =
      Real.exp (-(((m * (r + 1) : ℕ) : ℝ) * (t j : ℝ))) := by
    rw [← pow_succ, ← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hlhs] at hval
  have hc_eq : c (ι (j, t j)) =
      Real.exp (((j : ℝ) - ((m * (r + 1) : ℕ) : ℝ)) * (t j : ℝ)) := by
    have hprod := congrArg (· * Real.exp ((j : ℝ) * (t j : ℝ))) hval
    have hrhs : c (ι (j, t j)) * Real.exp (-((j : ℝ) * (t j : ℝ))) *
        Real.exp ((j : ℝ) * (t j : ℝ)) = c (ι (j, t j)) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hrhs, ← Real.exp_add] at hprod
    rw [← hprod]
    congr 1
    ring
  have hj_diff : (j : ℝ) - ((m * (r + 1) : ℕ) : ℝ) = (N : ℝ) + 1 := by
    have hj_nat : (j : ℕ) = m * (r + 1) + N + 1 := rfl
    rw [show (j : ℝ) = ((j : ℕ) : ℝ) from rfl, hj_nat]
    push_cast
    ring
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast j.pos
  have htj_ge : (1 : ℝ) ≤ (t j : ℝ) := by
    linarith [ht j]
  have hexp_ge : (N : ℝ) + 1 ≤
      ((j : ℝ) - ((m * (r + 1) : ℕ) : ℝ)) * (t j : ℝ) := by
    rw [hj_diff]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hbig : C < |c (ι (j, t j))| := by
    rw [hc_eq, abs_of_pos (Real.exp_pos _)]
    have h1 : (N : ℝ) + 2 ≤ Real.exp ((N : ℝ) + 1) := by
      linarith [Real.add_one_le_exp ((N : ℝ) + 1)]
    have h2 : Real.exp ((N : ℝ) + 1) ≤
        Real.exp (((j : ℝ) - ((m * (r + 1) : ℕ) : ℝ)) * (t j : ℝ)) :=
      Real.exp_le_exp.mpr hexp_ge
    linarith
  exact not_le_of_gt hbig (hC (ι (j, t j)))

/-- Specialization of `gridDiagElement_notMem_radical_gridColonIdeal` to any bijection
`e : ℕ ≃ ℕ+ × ℕ+`. -/
theorem gridDiagElement_notMem_radical_gridColonIdeal_equiv (e : ℕ ≃ ℕ+ × ℕ+)
    (t : ℕ+ → ℕ+) (ht : ∀ j : ℕ+, (j : ℝ) < (t j : ℝ)) :
    gridDiagElement e.symm.toEmbedding t ∉ (gridColonIdeal e.symm.toEmbedding).radical :=
  gridDiagElement_notMem_radical_gridColonIdeal e.symm.toEmbedding t ht

/-- The colon ideal `gridColonIdeal ι` does not have principal radical. -/
theorem not_exists_radical_gridColonIdeal_eq_span :
    ¬ ∃ k : LinftyReal D, (gridColonIdeal ι).radical = (Ideal.span {k}).radical := by
  rintro ⟨k, hk⟩
  obtain ⟨t, ht⟩ := exists_diagSeq (gridRowLowerBound ι k)
  have hin := gridDiagElement_mem_radical_gridColonIdeal ι hk t ht
  have ht' : ∀ j : ℕ+, (j : ℝ) < (t j : ℝ) := fun j ↦ by
    linarith [ht j, le_max_left 0 (-Real.log (gridRowLowerBound ι k j))]
  exact gridDiagElement_notMem_radical_gridColonIdeal ι t ht' hin

/-- The open subset $D(J) \subseteq \mathrm{Spec}(\ell^\infty(D, \mathbb{R}))$ is not
compact. -/
theorem not_isCompact_specOpenOfIdeal_gridColonIdeal :
    ¬ IsCompact (PrimeSpectrum.specOpenOfIdeal (gridColonIdeal ι)) := by
  intro hcomp
  obtain ⟨s, _, hs⟩ := exists_sum_abs_radical_eq_of_isCompact_specOpenOfIdeal
    (gridColonIdeal ι) hcomp
  exact not_exists_radical_gridColonIdeal_eq_span ι ⟨∑ a ∈ s, |a.1|, hs⟩

end CounterexampleConstruction

end BoundedContinuousFunction.LinftyReal

namespace PrimeSpectrum

open _root_.PrimeSpectrum
open _root_.Papers.arxiv_2608_08251.BoundedContinuousFunction
open _root_.Papers.arxiv_2608_08251.BoundedContinuousFunction.LinftyReal

/-- If $D$ admits an embedding $\mathbb{N}_+ \times \mathbb{N}_+ \hookrightarrow D$, then
`TopologicalSpace.CompactOpens (PrimeSpectrum (LinftyReal D))` is not a Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens_linftyReal_of_embedding {D : Type*}
    (ι : ℕ+ × ℕ+ ↪ D) :
    ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum (LinftyReal D))) := by
  intro hHeyt
  have hcomp : IsCompact (specOpenOfIdeal (gridColonIdeal ι)) := by
    rw [gridColonIdeal_def, ← basicOpen_himp_opens_eq_specOpenOfIdeal_colon]
    exact TopologicalSpace.CompactOpens.isCompact_coe_opens_himp
      (compactBasicOpen (gridF ι)) (compactBasicOpen (gridG ι))
  exact not_isCompact_specOpenOfIdeal_gridColonIdeal ι hcomp

/-- The lattice of compact open subsets of `PrimeSpectrum (LinftyReal ℕ)` is not a Heyting
lattice. -/
theorem not_isHeytingLattice_compactOpens_linftyNat :
    ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum (LinftyReal ℕ))) :=
  not_isHeytingLattice_compactOpens_linftyReal_of_embedding pnatPairEquiv.symm.toEmbedding

/-- The lattice of compact open subsets of `PrimeSpectrum C(StoneCech ℕ, ℝ)` is not a Heyting
lattice. -/
theorem not_isHeytingLattice_compactOpens_stoneCech_nat :
    ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneCech ℕ, ℝ))) := by
  intro hHeyt
  exact not_isHeytingLattice_compactOpens_linftyNat
    ((isHeytingLattice_compactOpens_iff_of_ringEquiv
      ContinuousMap.betaNatRestrictionRingEquiv).mp hHeyt)

/-- The Priestley dual of `PrimeSpectrum C(StoneCech ℕ, ℝ)` is not an Esakia space. -/
theorem not_esakiaSpace_priestleyDual_stoneCech_nat :
    ¬ EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum C(StoneCech ℕ, ℝ))) := by
  intro hEs
  exact not_isHeytingLattice_compactOpens_stoneCech_nat
    (SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mp hEs)

/-- For every infinite type $D$, the lattice of compact open subsets of
`PrimeSpectrum (LinftyReal D)` is not a Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens_linftyReal (D : Type*) [Infinite D] :
    ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum (LinftyReal D))) :=
  not_isHeytingLattice_compactOpens_linftyReal_of_embedding
    (pnatPairEquiv.symm.toEmbedding.trans (Infinite.natEmbedding D))

/-- For every infinite discrete topological space $D$, the lattice of compact open subsets of
`PrimeSpectrum C(StoneCech D, ℝ)` is not a Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens_stoneCech_of_discrete (D : Type*)
    [TopologicalSpace D] [DiscreteTopology D] [Infinite D] :
    ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneCech D, ℝ))) := by
  intro hHeyt
  exact not_isHeytingLattice_compactOpens_linftyReal D
    ((isHeytingLattice_compactOpens_iff_of_ringEquiv
      (ContinuousMap.betaDiscreteRestrictionRingEquiv D)).mp hHeyt)

/-- For every infinite discrete topological space $D$, the Priestley dual of
`PrimeSpectrum C(StoneCech D, ℝ)` is not an Esakia space. -/
theorem not_esakiaSpace_priestleyDual_stoneCech_of_discrete (D : Type*)
    [TopologicalSpace D] [DiscreteTopology D] [Infinite D] :
    ¬ EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum C(StoneCech D, ℝ))) := by
  intro hEs
  exact not_isHeytingLattice_compactOpens_stoneCech_of_discrete D
    (SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens.mp hEs)

end PrimeSpectrum

end Papers.arxiv_2608_08251
