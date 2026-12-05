module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.StretchedSuspension

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Counterexample to the Literal Wandering and Chain-Reach Equalities

This module formalizes an explicit, genuine counterexample to the literal wandering and
chain-reach equalities `eq2.05` stated in `theo2.01`(iii) of Ethan Akin, *Realizing Arbitrary
Depth* (`arXiv:2606.01499v2`, `Arbitrary_Depth-2026-rev2.tex`,
lines 505–511).

## Mathematical construction

Let `TwoPointZ := Bool × OnePoint ℕ` be the two-point compactification
$\mathbb{Z} \cup \{-\infty, +\infty\}$ of $\mathbb{Z}$, with `(false, n)` representing
$-(n + 1)$, `(false, ∞)` representing $-\infty$, `(true, n)` representing $n$, and `(true, ∞)`
representing $+\infty$. The space `TwoPointZ` is compact, metrizable, zero-dimensional, and
countable, and the translation homeomorphism `twoPointZShift` ($m \mapsto m + 1$,
$\pm \infty \mapsto \pm \infty$) fixes the non-isolated basepoint `twoPointZBase := (true, ∞)`.

Taking the nonempty clopen partition `twoPointZPartition` of `TwoPointZ \ {twoPointZBase}` given
by $D_0 = (\{\mathrm{false}\} \times \mathbb{N}^*) \cup \{(\mathrm{true}, 0)\}$ and
$D_{k+1} = \{(\mathrm{true}, k+1)\}$, every hypothesis of `theo2.01` (including countability) is
satisfied. Yet for $x_0 = (\mathrm{true}, 0) \in D_0$ and $i = 0 \in [-1, 1]$:

1. $sf(x_0, 0) = (x_0, 1)$, so $(x_0, 1) \in \mathcal{O}(sf)(x_0, 0) \subseteq
   \mathcal{N}(sf)(x_0, 0) \subseteq \mathcal{C}(sf)(x_0, 0)$.
2. On the other hand, $U := \{\mathrm{true}\} \times \{0\}^c$ is clopen and forward
   `twoPointZShift`-invariant with `twoPointZShift`$(x_0) \in U$ and $x_0 \notin U$, which yields
   an open diagonal neighborhood $E = (U \times U) \cup (U^c \times U^c)$ admitting no $E$-chain
   from $x_0$ back to $x_0$. Thus $x_0 \notin \mathcal{C}f(x_0)$ and $x_0 \notin \mathcal{N}f(x_0)$,
   refuting $\mathcal{N}(sf)(x_0, 0) = \pi^{-1}(\mathcal{N}f(x_0))$ and
   $\mathcal{C}(sf)(x_0, 0) = \pi^{-1}(\mathcal{C}f(x_0))$.

Notice that the $\omega$- and $\alpha$-limit set equalities in `eq2.05` and the pointwise
recurrence/nonwandering/chain-recurrence implications of `theo2.01`(iii) are true; see
`StretchedSuspensionLimits` and `StretchedSuspension` for the repaired characterizations including
the forward fiber segment $\{(x, j) \mid i < j \le k + 1\}$.

## Main declarations

- `TwoPointZ`, `metrizableSpace_twoPointZ`, `zeroDimensionalSpace_twoPointZ`, `countable_twoPointZ`:
  the two-point compactification of $\mathbb{Z}$ and its topological properties.
- `twoPointZShift`, `twoPointZBase`, `twoPointZShift_base`, `not_isOpen_singleton_twoPointZBase`:
  translation homeomorphism and non-isolated fixed basepoint.
- `twoPointZPartition`, `twoPointZPartition_nonempty`: explicit nonempty clopen partition.
- `twoPointZOrigin`, `not_chainReaches_twoPointZShift_origin`,
  `not_wandersTo_twoPointZShift_origin`: non-chain-recurrence of $(0 : \mathbb{Z})$ under shift.
- `eq205_wandersTo_counterexample`, `eq205_chainReaches_counterexample`: formal disproofs of the
  literal wandering and chain-reach equalities under all hypotheses of the stretched suspension
  theorem.

## Source correspondence

- Counterexample to `Arbitrary_Depth-2026-rev2.tex`,
  `theo2.01`(iii), `eq2.05` (lines 509–510): `eq205_wandersTo_counterexample`,
  `eq205_chainReaches_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Function
open scoped Topology OnePoint Uniformity Papers.arxiv_2606_01499

section TwoPointZSpace

/-- Two-point compactification $\mathbb{Z} \cup \{-\infty, +\infty\}$ of $\mathbb{Z}$, realized
as `Bool × OnePoint ℕ`, where `(false, n)` represents $-(n + 1)$, `(false, ∞)` represents
$-\infty$, `(true, n)` represents $n$, and `(true, ∞)` represents $+\infty$. -/
abbrev TwoPointZ : Type :=
  Bool × OnePoint ℕ

/-- `TwoPointZ` is countable. -/
theorem countable_twoPointZ : Countable TwoPointZ := by
  have _ : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  exact inferInstance

/-- `TwoPointZ` is zero-dimensional. -/
theorem zeroDimensionalSpace_twoPointZ : ZeroDimensionalSpace TwoPointZ :=
  inferInstance

private lemma metrizableSpace_onePointNat : MetrizableSpace (OnePoint ℕ) := by
  let ι : OnePoint ℕ → OnePoint ℤ := OnePoint.map ((↑) : ℕ → ℤ)
  have hcont : Continuous ι := by
    rw [OnePoint.continuous_iff_from_nat]
    change Tendsto (fun n : ℕ ↦ ((n : ℤ) : OnePoint ℤ)) atTop (𝓝 ∞)
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro t ⟨_, htc⟩
    have htfin : t.Finite := isCompact_iff_finite.mp htc
    refine Filter.eventually_atTop.mpr ⟨htfin.toFinset.sup Int.natAbs + 1, fun n hn ↦ ?_⟩
    left
    refine ⟨(n : ℤ), fun hnt ↦ ?_, rfl⟩
    have hle := Finset.le_sup (f := Int.natAbs) (htfin.mem_toFinset.mpr hnt)
    have hnat : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
    omega
  have hinj : Function.Injective ι := by
    intro a b hab
    cases a with
    | infty =>
      cases b with
      | infty => rfl
      | coe m => exact False.elim (OnePoint.infty_ne_coe _ hab)
    | coe n =>
      cases b with
      | infty => exact False.elim (OnePoint.coe_ne_infty _ hab)
      | coe m =>
        change ((n : ℤ) : OnePoint ℤ) = ((m : ℤ) : OnePoint ℤ) at hab
        rw [OnePoint.coe_eq_coe, Int.natCast_inj] at hab
        rw [hab]
  have hemb : Topology.IsClosedEmbedding ι :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj
      fun C hC ↦ (hC.isCompact.image hcont).isClosed
  let _ : MetricSpace (OnePoint ℤ) := zStarMetricSpace
  exact hemb.metrizableSpace

/-- `TwoPointZ` is metrizable. -/
theorem metrizableSpace_twoPointZ : MetrizableSpace TwoPointZ := by
  have h1 : MetrizableSpace (OnePoint ℕ) := metrizableSpace_onePointNat
  have h2 : MetrizableSpace Bool :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable Bool
  exact @TopologicalSpace.metrizableSpace_prod Bool (OnePoint ℕ) _ _ h2 h1

end TwoPointZSpace

section TwoPointZShift

private lemma continuous_prod_of_discrete_fst {A B Y : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [TopologicalSpace Y] {g : A × B → Y}
    (hg : ∀ a : A, Continuous (fun b ↦ g (a, b))) : Continuous g := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  simp only [ContinuousAt, nhds_prod_eq, nhds_discrete, Filter.pure_prod]
  exact (hg a).continuousAt

private lemma tendsto_coe_onePointNat_infty :
    Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 ∞) :=
  (OnePoint.continuous_iff_from_nat _).mp continuous_id

private lemma continuous_twoPointZShiftFwd :
    Continuous (fun p : TwoPointZ ↦
      match p with
      | (true, ∞) => (true, ∞)
      | (true, OnePoint.some n) => (true, ((n + 1 : ℕ) : OnePoint ℕ))
      | (false, ∞) => (false, ∞)
      | (false, OnePoint.some 0) => (true, ((0 : ℕ) : OnePoint ℕ))
      | (false, OnePoint.some (n + 1)) => (false, (n : OnePoint ℕ))) := by
  refine continuous_prod_of_discrete_fst fun b ↦ ?_
  cases b
  · rw [OnePoint.continuous_iff_from_nat]
    have hev : ∀ᶠ n : ℕ in atTop,
        (match (false, (n : OnePoint ℕ)) with
          | (true, ∞) => (true, ∞)
          | (true, OnePoint.some m) => (true, ((m + 1 : ℕ) : OnePoint ℕ))
          | (false, ∞) => (false, ∞)
          | (false, OnePoint.some 0) => (true, ((0 : ℕ) : OnePoint ℕ))
          | (false, OnePoint.some (m + 1)) => (false, (m : OnePoint ℕ))) =
          (false, ((n - 1 : ℕ) : OnePoint ℕ)) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      cases n with
      | zero => omega
      | succ m => rfl
    refine Filter.Tendsto.congr' (EventuallyEq.symm hev) ?_
    rw [nhds_prod_eq]
    exact (tendsto_const_nhds (x := false)).prodMk
      (tendsto_coe_onePointNat_infty.comp (Filter.tendsto_sub_atTop_nat 1))
  · rw [OnePoint.continuous_iff_from_nat]
    rw [nhds_prod_eq]
    exact (tendsto_const_nhds (x := true)).prodMk
      (tendsto_coe_onePointNat_infty.comp (Filter.tendsto_add_atTop_nat 1))

private lemma continuous_twoPointZShiftBwd :
    Continuous (fun p : TwoPointZ ↦
      match p with
      | (true, ∞) => (true, ∞)
      | (true, OnePoint.some 0) => (false, ((0 : ℕ) : OnePoint ℕ))
      | (true, OnePoint.some (n + 1)) => (true, (n : OnePoint ℕ))
      | (false, ∞) => (false, ∞)
      | (false, OnePoint.some n) => (false, ((n + 1 : ℕ) : OnePoint ℕ))) := by
  refine continuous_prod_of_discrete_fst fun b ↦ ?_
  cases b
  · rw [OnePoint.continuous_iff_from_nat]
    rw [nhds_prod_eq]
    exact (tendsto_const_nhds (x := false)).prodMk
      (tendsto_coe_onePointNat_infty.comp (Filter.tendsto_add_atTop_nat 1))
  · rw [OnePoint.continuous_iff_from_nat]
    have hev : ∀ᶠ n : ℕ in atTop,
        (match (true, (n : OnePoint ℕ)) with
          | (true, ∞) => (true, ∞)
          | (true, OnePoint.some 0) => (false, ((0 : ℕ) : OnePoint ℕ))
          | (true, OnePoint.some (m + 1)) => (true, (m : OnePoint ℕ))
          | (false, ∞) => (false, ∞)
          | (false, OnePoint.some m) => (false, ((m + 1 : ℕ) : OnePoint ℕ))) =
          (true, ((n - 1 : ℕ) : OnePoint ℕ)) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      cases n with
      | zero => omega
      | succ m => rfl
    refine Filter.Tendsto.congr' (EventuallyEq.symm hev) ?_
    rw [nhds_prod_eq]
    exact (tendsto_const_nhds (x := true)).prodMk
      (tendsto_coe_onePointNat_infty.comp (Filter.tendsto_sub_atTop_nat 1))

/-- Translation homeomorphism $m \mapsto m + 1$ ($\pm\infty \mapsto \pm\infty$) on `TwoPointZ`.
-/
def twoPointZShift : TwoPointZ ≃ₜ TwoPointZ where
  toFun p :=
    match p with
    | (true, ∞) => (true, ∞)
    | (true, OnePoint.some n) => (true, ((n + 1 : ℕ) : OnePoint ℕ))
    | (false, ∞) => (false, ∞)
    | (false, OnePoint.some 0) => (true, ((0 : ℕ) : OnePoint ℕ))
    | (false, OnePoint.some (n + 1)) => (false, (n : OnePoint ℕ))
  invFun p :=
    match p with
    | (true, ∞) => (true, ∞)
    | (true, OnePoint.some 0) => (false, ((0 : ℕ) : OnePoint ℕ))
    | (true, OnePoint.some (n + 1)) => (true, (n : OnePoint ℕ))
    | (false, ∞) => (false, ∞)
    | (false, OnePoint.some n) => (false, ((n + 1 : ℕ) : OnePoint ℕ))
  left_inv p := by
    rcases p with ⟨b, a⟩
    cases b <;> cases a using OnePoint.rec with
    | infty => rfl
    | coe n => cases n <;> rfl
  right_inv p := by
    rcases p with ⟨b, a⟩
    cases b <;> cases a using OnePoint.rec with
    | infty => rfl
    | coe n => cases n <;> rfl
  continuous_toFun := by exact continuous_twoPointZShiftFwd
  continuous_invFun := by exact continuous_twoPointZShiftBwd

/-- Value of `twoPointZShift` at `(true, n)`. -/
@[simp]
lemma twoPointZShift_true_coe (n : ℕ) :
    twoPointZShift (true, (n : OnePoint ℕ)) = (true, ((n + 1 : ℕ) : OnePoint ℕ)) :=
  rfl

/-- Value of `twoPointZShift` at `(true, ∞)`. -/
@[simp]
lemma twoPointZShift_true_infty : twoPointZShift (true, ∞) = (true, ∞) :=
  rfl

/-- Value of `twoPointZShift` at `(false, 0)`. -/
@[simp]
lemma twoPointZShift_false_zero :
    twoPointZShift (false, ((0 : ℕ) : OnePoint ℕ)) = (true, ((0 : ℕ) : OnePoint ℕ)) :=
  rfl

/-- Value of `twoPointZShift` at `(false, n + 1)`. -/
@[simp]
lemma twoPointZShift_false_succ (n : ℕ) :
    twoPointZShift (false, ((n + 1 : ℕ) : OnePoint ℕ)) = (false, (n : OnePoint ℕ)) :=
  rfl

/-- Value of `twoPointZShift` at `(false, ∞)`. -/
@[simp]
lemma twoPointZShift_false_infty : twoPointZShift (false, ∞) = (false, ∞) :=
  rfl

/-- Distinguished basepoint $+\infty = (\mathrm{true}, \infty)$ of `TwoPointZ`. -/
def twoPointZBase : TwoPointZ :=
  (true, ∞)

/-- Definitional unfolding of `twoPointZBase`. -/
lemma twoPointZBase_def : twoPointZBase = (true, ∞) :=
  rfl

/-- `twoPointZBase` is fixed by `twoPointZShift`. -/
@[simp]
theorem twoPointZShift_base : twoPointZShift twoPointZBase = twoPointZBase :=
  rfl

/-- `twoPointZBase` is not isolated in `TwoPointZ`. -/
theorem not_isOpen_singleton_twoPointZBase : ¬ IsOpen ({twoPointZBase} : Set TwoPointZ) := by
  intro hopen
  have hcont : Continuous (fun a : OnePoint ℕ ↦ (true, a)) :=
    continuous_const.prodMk continuous_id
  have hpre : IsOpen ((fun a : OnePoint ℕ ↦ (true, a)) ⁻¹' ({twoPointZBase} : Set TwoPointZ)) :=
    hopen.preimage hcont
  have heq : (fun a : OnePoint ℕ ↦ (true, a)) ⁻¹' ({twoPointZBase} : Set TwoPointZ) = {∞} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, twoPointZBase, Prod.mk.injEq, true_and]
  rw [heq] at hpre
  have hinf := ((OnePoint.isOpen_iff_of_mem' (mem_singleton ∞)).mp hpre).1
  have hfin : ((((↑) : ℕ → OnePoint ℕ) ⁻¹' {∞})ᶜ).Finite := isCompact_iff_finite.mp hinf
  have hall : ((((↑) : ℕ → OnePoint ℕ) ⁻¹' {∞})ᶜ) = Set.univ := by
    ext n; simp
  rw [hall] at hfin
  exact Set.infinite_univ hfin

end TwoPointZShift

section PartitionAndDynamics

private lemma isClopen_singleton_true_coe (n : ℕ) :
    IsClopen ({(true, (n : OnePoint ℕ))} : Set TwoPointZ) := by
  refine ⟨isClosed_singleton, ?_⟩
  have heq : ({(true, (n : OnePoint ℕ))} : Set TwoPointZ) =
      ({true} : Set Bool) ×ˢ (((↑) : ℕ → OnePoint ℕ) '' {n}) := by
    ext ⟨b, a⟩
    simp only [mem_singleton_iff, mem_prod, mem_image, Prod.mk.injEq, exists_eq_left]
    exact ⟨fun ⟨hb, ha⟩ ↦ ⟨hb, ha.symm⟩, fun ⟨hb, ha⟩ ↦ ⟨hb, ha.symm⟩⟩
  rw [heq]
  exact (isOpen_discrete _).prod (OnePoint.isOpen_image_coe.mpr (isOpen_discrete _))

private lemma twoPointZPiece_isClopen (k : ℕ) :
    IsClopen (match k with
      | 0 => ({false} ×ˢ Set.univ) ∪ {(true, ((0 : ℕ) : OnePoint ℕ))}
      | k + 1 => {(true, (((k + 1 : ℕ) : OnePoint ℕ)))}) := by
  cases k with
  | zero =>
    exact ((isClopen_discrete {false}).prod isClopen_univ).union
      (isClopen_singleton_true_coe 0)
  | succ k => exact isClopen_singleton_true_coe (k + 1)

private lemma twoPointZPiece_pairwise_disjoint :
    Pairwise (Disjoint on fun k : ℕ ↦
      match k with
      | 0 => ({false} ×ˢ Set.univ) ∪ {(true, ((0 : ℕ) : OnePoint ℕ))}
      | k + 1 => {(true, (((k + 1 : ℕ) : OnePoint ℕ)))}) := by
  intro j k hjk
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro p hpj hpk
  cases j with
  | zero =>
    cases k with
    | zero => exact hjk rfl
    | succ k =>
      dsimp only at hpj hpk
      rw [mem_singleton_iff] at hpk
      subst hpk
      rcases hpj with ⟨hfalse, _⟩ | hzero
      · exact Bool.false_ne_true hfalse.symm
      · rw [mem_singleton_iff, Prod.mk.injEq, OnePoint.coe_eq_coe] at hzero
        omega
  | succ j =>
    cases k with
    | zero =>
      dsimp only at hpj hpk
      rw [mem_singleton_iff] at hpj
      subst hpj
      rcases hpk with ⟨hfalse, _⟩ | hzero
      · exact Bool.false_ne_true hfalse.symm
      · rw [mem_singleton_iff, Prod.mk.injEq, OnePoint.coe_eq_coe] at hzero
        omega
    | succ k =>
      dsimp only at hpj hpk
      rw [mem_singleton_iff] at hpj hpk
      rw [hpj, Prod.mk.injEq, OnePoint.coe_eq_coe] at hpk
      omega

private lemma twoPointZPiece_iUnion_eq :
    (⋃ k : ℕ,
      match k with
      | 0 => ({false} ×ˢ Set.univ) ∪ {(true, ((0 : ℕ) : OnePoint ℕ))}
      | k + 1 => {(true, (((k + 1 : ℕ) : OnePoint ℕ)))}) = {twoPointZBase}ᶜ := by
  ext p
  simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, twoPointZBase]
  constructor
  · rintro ⟨k, hpk⟩
    cases k with
    | zero =>
      dsimp only at hpk
      rcases hpk with ⟨hfalse, _⟩ | hzero
      · intro heq; rw [heq] at hfalse; exact Bool.false_ne_true hfalse.symm
      · rw [mem_singleton_iff] at hzero
        intro heq
        rw [heq, Prod.mk.injEq] at hzero
        exact OnePoint.coe_ne_infty 0 hzero.2.symm
    | succ k =>
      dsimp only at hpk
      rw [mem_singleton_iff] at hpk
      intro heq
      rw [heq, Prod.mk.injEq] at hpk
      exact OnePoint.infty_ne_coe (k + 1) hpk.2
  · intro hne
    rcases p with ⟨b, a⟩
    cases b with
    | false => exact ⟨0, Or.inl ⟨rfl, mem_univ a⟩⟩
    | true =>
      cases a using OnePoint.rec with
      | infty => exact False.elim (hne rfl)
      | coe n =>
        cases n with
        | zero => exact ⟨0, Or.inr rfl⟩
        | succ m => exact ⟨m + 1, rfl⟩

/-- Explicit clopen partition of `TwoPointZ \ {twoPointZBase}` with $D_0 =
(\{\mathrm{false}\} \times \mathbb{N}^*) \cup \{(\mathrm{true}, 0)\}$ and
$D_{k+1} = \{(\mathrm{true}, k+1)\}$. -/
def twoPointZPartition : ClopenPartition twoPointZBase where
  piece k :=
    match k with
    | 0 => ({false} ×ˢ Set.univ) ∪ {(true, ((0 : ℕ) : OnePoint ℕ))}
    | k + 1 => {(true, (((k + 1 : ℕ) : OnePoint ℕ)))}
  isClopen_piece := by exact twoPointZPiece_isClopen
  pairwise_disjoint := by exact twoPointZPiece_pairwise_disjoint
  iUnion_eq := by exact twoPointZPiece_iUnion_eq
  limsup_eq := by
    exact limsup_eq_singleton_of_not_isOpen _ twoPointZPiece_isClopen
      twoPointZPiece_pairwise_disjoint twoPointZPiece_iUnion_eq
      not_isOpen_singleton_twoPointZBase

/-- Evaluation of `twoPointZPartition.piece 0`. -/
@[simp]
lemma twoPointZPartition_piece_zero :
    twoPointZPartition.piece 0 =
      ({false} ×ˢ Set.univ) ∪ {(true, ((0 : ℕ) : OnePoint ℕ))} :=
  rfl

/-- Evaluation of `twoPointZPartition.piece (k + 1)`. -/
@[simp]
lemma twoPointZPartition_piece_succ (k : ℕ) :
    twoPointZPartition.piece (k + 1) = {(true, (((k + 1 : ℕ) : OnePoint ℕ)))} :=
  rfl

/-- Every piece of `twoPointZPartition` is nonempty. -/
theorem twoPointZPartition_nonempty (k : ℕ) : (twoPointZPartition.piece k).Nonempty := by
  cases k with
  | zero => exact ⟨(true, ((0 : ℕ) : OnePoint ℕ)), Or.inr rfl⟩
  | succ k => exact ⟨(true, (((k + 1 : ℕ) : OnePoint ℕ))), rfl⟩

/-- The origin point `(true, 0)` in `TwoPointZ`. -/
def twoPointZOrigin : TwoPointZ :=
  (true, ((0 : ℕ) : OnePoint ℕ))

/-- Definitional unfolding of `twoPointZOrigin`. -/
lemma twoPointZOrigin_def : twoPointZOrigin = (true, ((0 : ℕ) : OnePoint ℕ)) :=
  rfl

/-- `twoPointZOrigin` lies in piece `0` of `twoPointZPartition`. -/
lemma twoPointZOrigin_mem_piece_zero : twoPointZOrigin ∈ twoPointZPartition.piece 0 :=
  Or.inr rfl

private def twoPointZPosTail : Set TwoPointZ :=
  {true} ×ˢ ({((0 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ))ᶜ

private lemma isClopen_twoPointZPosTail : IsClopen twoPointZPosTail := by
  have hcl_zero : IsClopen ({((0 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    refine ⟨isClosed_singleton, ?_⟩
    rw [← image_singleton, OnePoint.isOpen_image_coe]
    exact isOpen_discrete _
  exact (isClopen_discrete {true}).prod hcl_zero.compl

private lemma twoPointZShift_origin_mem_posTail :
    twoPointZShift twoPointZOrigin ∈ twoPointZPosTail := by
  rw [twoPointZOrigin_def, twoPointZShift_true_coe]
  refine ⟨rfl, ?_⟩
  simp

private lemma twoPointZOrigin_notMem_posTail : twoPointZOrigin ∉ twoPointZPosTail := by
  intro h
  exact h.2 rfl

private lemma mapsTo_twoPointZShift_posTail :
    MapsTo twoPointZShift twoPointZPosTail twoPointZPosTail := by
  rintro ⟨b, a⟩ ⟨hb, ha⟩
  rw [mem_singleton_iff] at hb
  subst hb
  cases a using OnePoint.rec with
  | infty => exact ⟨rfl, by simp⟩
  | coe n =>
    rw [twoPointZShift_true_coe]
    exact ⟨rfl, by simp⟩

/-- Under `twoPointZShift`, `twoPointZOrigin` is not chain-reachable from itself. -/
theorem not_chainReaches_twoPointZShift_origin :
    ¬ ChainReaches twoPointZShift twoPointZOrigin twoPointZOrigin := by
  intro hcr
  let E : Set (TwoPointZ × TwoPointZ) :=
    (twoPointZPosTail ×ˢ twoPointZPosTail) ∪ (twoPointZPosTailᶜ ×ˢ twoPointZPosTailᶜ)
  have hEo : IsOpen E :=
    (isClopen_twoPointZPosTail.isOpen.prod isClopen_twoPointZPosTail.isOpen).union
      (isClopen_twoPointZPosTail.isClosed.isOpen_compl.prod
        isClopen_twoPointZPosTail.isClosed.isOpen_compl)
  have hEdiag : Set.diagonal TwoPointZ ⊆ E := by
    rintro ⟨p, q⟩ hpq
    rw [Set.mem_diagonal_iff] at hpq
    cases hpq
    by_cases hp : p ∈ twoPointZPosTail
    · exact Or.inl ⟨hp, hp⟩
    · exact Or.inr ⟨hp, hp⟩
  have hEnhds : E ∈ 𝓝ˢ (Set.diagonal TwoPointZ) := hEo.mem_nhdsSet.mpr hEdiag
  rcases hcr E hEnhds with ⟨n, hn, s, hs0, hsn, hsstep⟩
  have hs_in : ∀ m : ℕ, 1 ≤ m → (hm : m ≤ n) → s ⟨m, Nat.lt_succ_of_le hm⟩ ∈ twoPointZPosTail := by
    intro m hm1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm1 with h1 | hgt
      · have hm0 : m = 0 := by omega
        subst hm0
        have hstep0 := hsstep ⟨0, by omega⟩
        have h0_eq : s (⟨0, by omega⟩ : Fin n).castSucc = twoPointZOrigin := by
          change s 0 = twoPointZOrigin
          exact hs0
        rw [h0_eq] at hstep0
        rcases hstep0 with ⟨_, h1_mem⟩ | ⟨hbad, _⟩
        · exact h1_mem
        · exact False.elim (hbad twoPointZShift_origin_mem_posTail)
      · have hprev := ih (by omega) (by omega)
        have hstepm := hsstep ⟨m, by omega⟩
        have hshift_mem : twoPointZShift (s (⟨m, by omega⟩ : Fin n).castSucc) ∈ twoPointZPosTail :=
          mapsTo_twoPointZShift_posTail hprev
        rcases hstepm with ⟨_, hsuc_mem⟩ | ⟨hbad, _⟩
        · exact hsuc_mem
        · exact False.elim (hbad hshift_mem)
  have hlast : s (Fin.last n) ∈ twoPointZPosTail := hs_in n hn le_rfl
  rw [hsn] at hlast
  exact twoPointZOrigin_notMem_posTail hlast

/-- Under `twoPointZShift`, `twoPointZOrigin` does not wander to itself. -/
theorem not_wandersTo_twoPointZShift_origin :
    ¬ WandersTo twoPointZShift twoPointZOrigin twoPointZOrigin := fun hw ↦
  not_chainReaches_twoPointZShift_origin
    (wandersTo_subset_chainReaches twoPointZShift.continuous twoPointZOrigin hw)

end PartitionAndDynamics

section Counterexamples

/-- Literal wandering-set counterexample: under every hypothesis of the stretched suspension
theorem (compactness, metrizability, zero-dimensionality, non-isolated fixed basepoint, and
nonempty clopen partition), `{q | WandersTo sf ⟨(x, i), ...⟩ q}` can strictly exceed
`π ⁻¹' {y | WandersTo f x y}` due to the forward fiber segment `{(x, j) | i < j ≤ k + 1}`. -/
theorem eq205_wandersTo_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (_ : ZeroDimensionalSpace X) (f : X ≃ₜ X) (e : X) (he : f e = e)
      (_ : ¬ IsOpen ({e} : Set X)) (P : ClopenPartition e) (_ : ∀ k, (P.piece k).Nonempty)
      (k : ℕ) (x : X) (hx : x ∈ P.piece k) (i : ℤ)
      (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1),
      {q : StretchedSpace P |
          WandersTo (stretchedHomeo f he P)
            ⟨(x, (i : OnePoint ℤ)), mem_stretchedSet_of_mem_piece P hx hi1 hi2⟩ q} ≠
        stretchedProj P ⁻¹' {y : X | WandersTo f x y} := by
  refine ⟨TwoPointZ, inferInstance, inferInstance, metrizableSpace_twoPointZ,
    zeroDimensionalSpace_twoPointZ, twoPointZShift, twoPointZBase, twoPointZShift_base,
    not_isOpen_singleton_twoPointZBase, twoPointZPartition, twoPointZPartition_nonempty,
    0, twoPointZOrigin, twoPointZOrigin_mem_piece_zero, 0, by omega, by omega, ?_⟩
  intro heq
  let p₀ : StretchedSpace twoPointZPartition :=
    ⟨(twoPointZOrigin, ((0 : ℤ) : OnePoint ℤ)),
      mem_stretchedSet_of_mem_piece twoPointZPartition twoPointZOrigin_mem_piece_zero
        (by omega) (by omega)⟩
  let q₁ : StretchedSpace twoPointZPartition :=
    ⟨(twoPointZOrigin, ((1 : ℤ) : OnePoint ℤ)),
      mem_stretchedSet_of_mem_piece twoPointZPartition twoPointZOrigin_mem_piece_zero
        (by omega) (by omega)⟩
  let sf := stretchedHomeo twoPointZShift twoPointZShift_base twoPointZPartition
  have hstep : sf p₀ = q₁ := Subtype.ext (stretchedHomeo_apply_lt twoPointZShift twoPointZShift_base
    twoPointZPartition twoPointZOrigin_mem_piece_zero (by omega) (by omega))
  have hwan : WandersTo sf p₀ q₁ := orbit_subset_wandersTo sf p₀ ⟨1, le_rfl, by simpa using hstep⟩
  have hmem : q₁ ∈ stretchedProj twoPointZPartition ⁻¹'
      {y : TwoPointZ | WandersTo twoPointZShift twoPointZOrigin y} := by
    rw [← heq]
    exact hwan
  exact not_wandersTo_twoPointZShift_origin hmem

/-- Literal chain-reach counterexample: under every hypothesis of the stretched suspension
theorem (compactness, metrizability, zero-dimensionality, non-isolated fixed basepoint, and
nonempty clopen partition), `{q | ChainReaches sf ⟨(x, i), ...⟩ q}` can strictly exceed
`π ⁻¹' {y | ChainReaches f x y}` due to the forward fiber segment `{(x, j) | i < j ≤ k + 1}`. -/
theorem eq205_chainReaches_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (_ : ZeroDimensionalSpace X) (f : X ≃ₜ X) (e : X) (he : f e = e)
      (_ : ¬ IsOpen ({e} : Set X)) (P : ClopenPartition e) (_ : ∀ k, (P.piece k).Nonempty)
      (k : ℕ) (x : X) (hx : x ∈ P.piece k) (i : ℤ)
      (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1),
      {q : StretchedSpace P |
          ChainReaches (stretchedHomeo f he P)
            ⟨(x, (i : OnePoint ℤ)), mem_stretchedSet_of_mem_piece P hx hi1 hi2⟩ q} ≠
        stretchedProj P ⁻¹' {y : X | ChainReaches f x y} := by
  refine ⟨TwoPointZ, inferInstance, inferInstance, metrizableSpace_twoPointZ,
    zeroDimensionalSpace_twoPointZ, twoPointZShift, twoPointZBase, twoPointZShift_base,
    not_isOpen_singleton_twoPointZBase, twoPointZPartition, twoPointZPartition_nonempty,
    0, twoPointZOrigin, twoPointZOrigin_mem_piece_zero, 0, by omega, by omega, ?_⟩
  intro heq
  let p₀ : StretchedSpace twoPointZPartition :=
    ⟨(twoPointZOrigin, ((0 : ℤ) : OnePoint ℤ)),
      mem_stretchedSet_of_mem_piece twoPointZPartition twoPointZOrigin_mem_piece_zero
        (by omega) (by omega)⟩
  let q₁ : StretchedSpace twoPointZPartition :=
    ⟨(twoPointZOrigin, ((1 : ℤ) : OnePoint ℤ)),
      mem_stretchedSet_of_mem_piece twoPointZPartition twoPointZOrigin_mem_piece_zero
        (by omega) (by omega)⟩
  let sf := stretchedHomeo twoPointZShift twoPointZShift_base twoPointZPartition
  have hstep : sf p₀ = q₁ := Subtype.ext (stretchedHomeo_apply_lt twoPointZShift twoPointZShift_base
    twoPointZPartition twoPointZOrigin_mem_piece_zero (by omega) (by omega))
  have hcr : ChainReaches sf p₀ q₁ := wandersTo_subset_chainReaches sf.continuous p₀
    (orbit_subset_wandersTo sf p₀ ⟨1, le_rfl, by simpa using hstep⟩)
  have hmem : q₁ ∈ stretchedProj twoPointZPartition ⁻¹'
      {y : TwoPointZ | ChainReaches twoPointZShift twoPointZOrigin y} := by
    rw [← heq]
    exact hcr
  exact not_chainReaches_twoPointZShift_origin hmem

end Counterexamples

end Papers.arxiv_2606_01499
