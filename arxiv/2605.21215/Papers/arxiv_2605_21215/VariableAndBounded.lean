module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Cardona, Adam Marton, "Revisiting
   $\mathfrak b$ and $\mathfrak d$ through Interval Structures", arXiv:2605.21215,
   https://arxiv.org/abs/2605.21215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_21215/README.md.
-/

public import «Papers».arxiv_2605_21215.FixedThreshold
import PaperLib.SetTheory.Cardinal.ContinuumInvariants

/-!
# Variable-Threshold and Bounded-Threshold Interval Relational Systems

This module formalizes the variable-threshold ($\mathbf{R}^{\mathrm{id}}_\iota$, general monotone
$\mathbf{R}^g_\iota$) and bounded-threshold ($\mathbf{R}^{\mathrm{bd}}_\iota$) interval relational
systems of Cardona and Marton (`arXiv:2605.21215`), establishing their Tukey equivalences and
cardinal invariants under standard Lean axioms.

## Main declarations

- Variable-threshold system $\mathbf{R}^{\mathrm{id}}_\iota$: `dIdRel`,
  `dIdRel_tukeyEquiv_eventuallyLeStrictMono`, `lemma_a120_le_rRelForall`, `lemma_a120_d_le`,
  `rIdRelForall_tukeyEquiv`, `exists_isRelUnbounded_rIdRelForall`,
  `exists_isRelDominating_rIdRelForall`, `corollary_rIdRelForall`, `lemma_a121`,
  `exists_isRelUnbounded_rIdRelExists`, `exists_isRelDominating_rIdRelExists`,
  `corollary_rIdRelExists`, `mainTheorem_seven`, `mainTheorem_seven_literal_iff`,
  `mainTheorem_seven_literal_false_of_lt`.
- General monotone threshold $\mathbf{R}^g_\iota$: `GenStepStrictMono`, `rGenRelForall`,
  `rGenRelExists`, `rGenRelForall_cardinals`, `rGenRelForall_zero_boundingNumber_eq_one`,
  `not_rGenRelForall_zero_boundingNumber_eq_b`, `not_exists_isRelDominating_rGenRelForall_zero`,
  `rGenRelExists_tukeyEquiv`, `rGenRelExists_cardinals`, `rGenRelExists_literal_iff`.
- Bounded-threshold system $\mathbf{R}^{\mathrm{bd}}_\iota$: `fact_varIVa_forall`,
  `fact_varIVa_exists`, `lemma_varIVb`, `exists_isRelUnbounded_rBdRelExists`,
  `exists_isRelDominating_rBdRelExists`, `corollary_a84`, `lemma_a100`,
  `exists_isRelUnbounded_rBdRelForall`, `exists_isRelDominating_rBdRelForall`, `corollary_a101`,
  `mainTheorem_two`.

## Source correspondence

- `arXivCM2026.tex` (`arXiv:2605.21215`):
  - Section 1 (`\label{s0}`): Theorem `\ref{mthmseven}` (`mainTheorem_seven`) and Theorem
    `\ref{mthmtwo}` (`mainTheorem_two`).
  - Section 2: Lemma `\ref{a120}` (`lemma_a120_le_rRelForall`, `lemma_a120_d_le`), Corollary
    (p. 14, `corollary_rIdRelForall`), general non-decreasing $g \in \omega^\omega$ remark
    (`rGenRelForall_cardinals`, `rGenRelExists_cardinals`), Lemma `\ref{a121}` (`lemma_a121`),
    Corollary (p. 14, `corollary_rIdRelExists`), Fact `\ref{varIVa}` (`fact_varIVa_forall`,
    `fact_varIVa_exists`), Lemma `\ref{varIVb}` (`lemma_varIVb`), Corollary `\ref{a84}`
    (`corollary_a84`), Lemma `\ref{a100}` (`lemma_a100`), Corollary `\ref{a101}`
    (`corollary_a101`).

## Formalization notes

- In Theorem `\ref{mthmseven}` (`arXivCM2026.tex`, lines 836–840) and the existential general-$g$
  remark (`arXivCM2026.tex`, lines 1481–1482), $\mathfrak{b}$ and $\mathfrak{d}$ are swapped for
  the existential systems ($\mathbf{R}^{\mathrm{id}}_\exists$ and $\mathbf{R}^g_\exists$): the
  proved values are $\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{d}$ and
  $\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{b}$ (and likewise for
  $\mathbf{R}^g_\exists$). The literal assertions hold if and only if
  $\mathfrak{b} = \mathfrak{d}$, and fail whenever $\mathfrak{b} < \mathfrak{d}$
  (`mainTheorem_seven_literal_iff`, `mainTheorem_seven_literal_false_of_lt`,
  `rGenRelExists_literal_iff`).
- In the universal general-$g$ remark (`arXivCM2026.tex`, line 1461), the hypothesis that $g$ is
  not identically zero (`∃ n, 0 < g n`) is omitted; for $g \equiv 0$,
  $\mathfrak{b}(\mathbf{R}^0_\forall) = 1 \ne \mathfrak{b}$ and no dominating family exists
  (`rGenRelForall_zero_boundingNumber_eq_one`, `not_rGenRelForall_zero_boundingNumber_eq_b`,
  `not_exists_isRelDominating_rGenRelForall_zero`).
- In Theorem `\ref{mthmtwo}` (`arXivCM2026.tex`, line 893), $\mathfrak{v}(\mathbf{R}_\forall^{
  \mathrm{bd}}) = \mathfrak{b}$ is a typographical misprint for
  $\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{bd}}) = \mathfrak{b}$.
-/

public section

open Filter Set
open scoped Cardinal

namespace Papers.arxiv_2605_21215

/-! ### Private combinatorial helpers -/

private theorem exists_unb_of_le {X₁ Y₁ X₂ Y₂ : Type} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    (h : SetTheory.RelTukeyLe r₁ r₂) (hF : ∃ F, SetTheory.IsRelUnbounded r₁ F) :
    ∃ F, SetTheory.IsRelUnbounded r₂ F := by
  obtain ⟨ψMinus, _, hconn⟩ := h; obtain ⟨F, hF⟩ := hF
  exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩

private theorem exists_dom_of_le {X₁ Y₁ X₂ Y₂ : Type} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    (h : SetTheory.RelTukeyLe r₁ r₂) (hD : ∃ D, SetTheory.IsRelDominating r₂ D) :
    ∃ D, SetTheory.IsRelDominating r₁ D := by
  obtain ⟨_, ψPlus, hconn⟩ := h; obtain ⟨D, hD⟩ := hD
  exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩

private theorem strictMono_add_le {f : ℕ → ℕ} (hf : StrictMono f) (a d : ℕ) :
    f a + d ≤ f (a + d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hlt := hf (by omega : a + k < a + k + 1)
    rw [show a + (k + 1) = a + k + 1 by omega]; omega

private theorem exists_empty_ico_of_ncard_le (f : StrictMonoNat) (X : InfiniteNat)
    {a m : ℕ} (hcard : (Set.Ico (f.1 a) (f.1 (a + m + 1)) ∩ X.1).ncard ≤ m) :
    ∃ i < m + 1, (Set.Ico (f.1 (a + i)) (f.1 (a + i + 1)) ∩ X.1).ncard = 0 := by
  by_contra hall
  push Not at hall
  have hstep : ∀ k : ℕ, k ≤ m + 1 → countLt X (f.1 a) + k ≤ countLt X (f.1 (a + k)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
      have hpos : 1 ≤ (Set.Ico (f.1 (a + r)) (f.1 (a + r + 1)) ∩ X.1).ncard :=
        Nat.one_le_iff_ne_zero.mpr (hall r (by omega))
      have hadd := countLt_add_ico_ncard X (f.2.monotone (by omega : a + r ≤ a + r + 1))
      have heq : a + (r + 1) = a + r + 1 := by omega
      rw [heq]
      have ihr := ih (by omega)
      omega
  have htot := hstep (m + 1) le_rfl
  have hadd := countLt_add_ico_ncard X (f.2.monotone (Nat.le_add_right a (m + 1)))
  have heq : a + (m + 1) = a + m + 1 := by omega
  rw [heq] at htot hadd
  omega

private def liftToGenStep (g : ℕ → ℕ) (f : StrictMonoNat) : ℕ → ℕ
  | 0 => f.1 0
  | n + 1 => max (f.1 (n + 1)) (liftToGenStep g f n + g n + 1)

private theorem le_liftToGenStep (g : ℕ → ℕ) (f : StrictMonoNat) (n : ℕ) :
    f.1 n ≤ liftToGenStep g f n := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact le_max_left _ _

private theorem strictMono_liftToGenStep (g : ℕ → ℕ) (f : StrictMonoNat) :
    StrictMono (liftToGenStep g f) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hge : liftToGenStep g f n + g n + 1 ≤ liftToGenStep g f (n + 1) := le_max_right _ _
    omega

private theorem step_liftToGenStep (g : ℕ → ℕ) (f : StrictMonoNat) (n : ℕ) :
    g n < liftToGenStep g f (n + 1) - liftToGenStep g f n := by
  have hge : liftToGenStep g f n + g n + 1 ≤ liftToGenStep g f (n + 1) := le_max_right _ _
  omega

private def genSparseSeq (g : ℕ → ℕ) (f : StrictMonoNat) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f.1 (genSparseSeq g f n + g n + 1)

private theorem genSparseSeq_step (g : ℕ → ℕ) (f : StrictMonoNat) (n : ℕ) :
    genSparseSeq g f n + g n + 1 ≤ genSparseSeq g f (n + 1) := by
  simpa only [genSparseSeq, id_eq] using f.2.id_le (genSparseSeq g f n + g n + 1)

private theorem strictMono_genSparseSeq (g : ℕ → ℕ) (f : StrictMonoNat) :
    StrictMono (genSparseSeq g f) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have h := genSparseSeq_step g f n
    omega

private theorem rRelExists_zero_of_genSparseSeq (g : ℕ → ℕ) (f : StrictMonoNat) (X : InfiniteNat)
    (hrel : ∃ᶠ n in Filter.atTop,
      (Set.Ico (genSparseSeq g f n) (genSparseSeq g f (n + 1)) ∩ X.1).ncard ≤ g n) :
    rRelExists 0 f X := by
  rw [Filter.frequently_atTop] at hrel
  rw [rRelExists, Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hcard⟩ := hrel N
  have hsub : Set.Ico (f.1 (genSparseSeq g f n))
        (f.1 (genSparseSeq g f n + g n + 1)) ∩ X.1 ⊆
      Set.Ico (genSparseSeq g f n) (genSparseSeq g f (n + 1)) ∩ X.1 := by
    intro x ⟨hx_ico, hxX⟩
    simp only [Set.mem_Ico] at hx_ico ⊢
    have hid : genSparseSeq g f n ≤ f.1 (genSparseSeq g f n) := by
      simpa only [id_eq] using f.2.id_le (genSparseSeq g f n)
    exact ⟨⟨le_trans hid hx_ico.1, hx_ico.2⟩, hxX⟩
  have hcard' :
      (Set.Ico (f.1 (genSparseSeq g f n)) (f.1 (genSparseSeq g f n + g n + 1)) ∩ X.1).ncard ≤
        g n :=
    (Set.ncard_le_ncard hsub ((Set.finite_Ico _ _).inter_of_left _)).trans hcard
  obtain ⟨i, _, hi⟩ := exists_empty_ico_of_ncard_le f X hcard'
  have hn_le : n ≤ genSparseSeq g f n := by
    simpa only [id_eq] using (strictMono_genSparseSeq g f).id_le n
  exact ⟨genSparseSeq g f n + i, by omega, hi.le⟩

private def partialSum (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => partialSum g n + g n

private theorem strictMono_partialSum_add_id (g : ℕ → ℕ) :
    StrictMono (fun n ↦ partialSum g n + n) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simp only [partialSum]
    omega

/-! ### Variable-threshold system $\mathbf{R}^{\mathrm{id}}_\iota$ -/

/-- Eventual domination relation $\mathbf{D}^{\mathrm{id}} = \langle \omega^{>\mathrm{id}},
\omega^{>\mathrm{id}}, \le^* \rangle$ on strictly increasing sequences with step growth
$f(n+1) - f(n) > n$. -/
@[expose] def dIdRel (f g : VariableStepStrictMono) : Prop :=
  ∀ᶠ n in Filter.atTop, f.1 n ≤ g.1 n

/-- Definitional formula for `dIdRel`. -/
theorem dIdRel_def (f g : VariableStepStrictMono) :
    dIdRel f g = (∀ᶠ n in Filter.atTop, f.1 n ≤ g.1 n) :=
  rfl

/-- Characterization of `dIdRel`. -/
@[simp, grind =]
theorem dIdRel_iff (f g : VariableStepStrictMono) :
    dIdRel f g ↔ ∀ᶠ n in Filter.atTop, f.1 n ≤ g.1 n :=
  Iff.rfl

private def liftToVarStep (f : StrictMonoNat) : VariableStepStrictMono :=
  ⟨liftToGenStep id f, strictMono_liftToGenStep id f, step_liftToGenStep id f⟩

/-- The restricted domination relation $\mathbf{D}^{\mathrm{id}}$ is Tukey equivalent to
$\mathbf{D} = \langle \omega^{\uparrow\omega}, \omega^{\uparrow\omega}, \le^* \rangle$. -/
theorem dIdRel_tukeyEquiv_eventuallyLeStrictMono :
    SetTheory.RelTukeyEquiv dIdRel SetTheory.eventuallyLeStrictMono := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun f ↦ ⟨f.1, f.2.1⟩, liftToVarStep, fun f g hle ↦ ?_⟩
    rw [SetTheory.eventuallyLeStrictMono_iff] at hle
    exact hle.mono fun n hn ↦ hn.trans (le_liftToGenStep id g n)
  · refine ⟨liftToVarStep, fun g ↦ ⟨g.1, g.2.1⟩, fun f g hle ↦ ?_⟩
    rw [SetTheory.eventuallyLeStrictMono_iff]
    exact hle.mono fun n hn ↦ (le_liftToGenStep id f n).trans hn

/-- For every fixed threshold $k$, $\mathbf{R}^{\mathrm{id}}_\forall \preceq_T
\mathbf{R}_\forall^k$. -/
theorem lemma_a120_le_rRelForall (k : ℕ) :
    SetTheory.RelTukeyLe rIdRelForall (rRelForall k) := by
  refine ⟨fun f ↦ ⟨f.1, f.2.1⟩, id, fun f X hrel ↦ ?_⟩
  rw [rRelForall, Filter.eventually_atTop] at hrel
  obtain ⟨N, hN⟩ := hrel
  rw [rIdRelForall, Filter.eventually_atTop]
  refine ⟨max N k, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N k) hn
  have hnk : k ≤ n := le_trans (le_max_right N k) hn
  exact (hN n hnN).trans hnk

/-- Classical domination reduces to the universal variable-threshold relation:
$\mathbf{D} \preceq_T \mathbf{R}^{\mathrm{id}}_\forall$. -/
theorem lemma_a120_d_le :
    SetTheory.RelTukeyLe SetTheory.eventuallyLeStrictMono rIdRelForall := by
  refine dIdRel_tukeyEquiv_eventuallyLeStrictMono.2.trans ?_
  let ψPlus : InfiniteNat → VariableStepStrictMono :=
    fun X ↦ ⟨fun n ↦ enumInf X (n * n),
      strictMono_nat_of_lt_succ fun n ↦ strictMono_enumInf X (by nlinarith),
      fun n ↦ by
        dsimp only
        have hsq : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
        have hle := strictMono_add_le (strictMono_enumInf X) (n * n) (2 * n + 1)
        rw [← hsq] at hle
        omega⟩
  refine ⟨id, ψPlus, fun f X hrel ↦ ?_⟩
  rw [rIdRelForall, Filter.eventually_atTop] at hrel
  obtain ⟨N, hN⟩ := hrel
  have hstep : ∀ d : ℕ, countLt X (f.1 (N + d)) ≤ countLt X (f.1 N) + d * (N + d - 1) := by
    intro d
    induction d with
    | zero => simp
    | succ m ih =>
      have heq : N + (m + 1) = N + m + 1 := by omega
      rw [heq]
      have hadd := countLt_add_ico_ncard X (f.2.1.monotone (by omega : N + m ≤ N + m + 1))
      have hico := hN (N + m) (Nat.le_add_right N m)
      dsimp only [id_eq] at hico
      have hmul : m * (N + m - 1) + (N + m) ≤ (m + 1) * (N + m) := by
        have hle : m * (N + m - 1) ≤ m * (N + m) := Nat.mul_le_mul_left m (Nat.sub_le _ _)
        nlinarith
      have hsub : N + m + 1 - 1 = N + m := by omega
      rw [hsub]
      omega
  rw [dIdRel_iff, Filter.eventually_atTop]
  refine ⟨max N (max 1 (countLt X (f.1 N))), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnc : countLt X (f.1 N) ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have h1 : countLt X (f.1 n) ≤ countLt X (f.1 N) + (n - N) * (n - 1) := by
    have heq : N + (n - N) = n := Nat.add_sub_of_le hnN
    simpa only [heq] using hstep (n - N)
  have h2 : countLt X (f.1 n) ≤ n * n := by
    have hmul1 : (n - N) * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) (Nat.sub_le n N)
    have hmul2 : n + n * (n - 1) = n * n := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  exact (countLt_le_iff_le_enumInf X).mp h2

/-- Tukey equivalence $\mathbf{R}^{\mathrm{id}}_\forall \cong_T \mathbf{D}$. -/
theorem rIdRelForall_tukeyEquiv :
    SetTheory.RelTukeyEquiv rIdRelForall SetTheory.eventuallyLeStrictMono :=
  ⟨(lemma_a120_le_rRelForall 1).trans (rRelForall_tukeyEquiv le_rfl).1, lemma_a120_d_le⟩

/-- `rIdRelForall` admits an unbounded family. -/
theorem exists_isRelUnbounded_rIdRelForall :
    ∃ F : Set VariableStepStrictMono, SetTheory.IsRelUnbounded rIdRelForall F :=
  exists_unb_of_le rIdRelForall_tukeyEquiv.2 SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono

/-- `rIdRelForall` admits a dominating family. -/
theorem exists_isRelDominating_rIdRelForall :
    ∃ D : Set InfiniteNat, SetTheory.IsRelDominating rIdRelForall D :=
  exists_dom_of_le rIdRelForall_tukeyEquiv.1 SetTheory.exists_isRelDominating_eventuallyLeStrictMono

/-- The cardinal invariants of $\mathbf{R}^{\mathrm{id}}_\forall$ satisfy
$\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\forall) = \mathfrak{d}$ and
$\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\forall) = \mathfrak{b}$. -/
theorem corollary_rIdRelForall :
    SetTheory.relDominatingNumber rIdRelForall = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber rIdRelForall = Cardinal.boundingNumber :=
  ⟨(rIdRelForall_tukeyEquiv.relDominatingNumber_eq
      exists_isRelDominating_rIdRelForall
      SetTheory.exists_isRelDominating_eventuallyLeStrictMono).trans
      SetTheory.relDominatingNumber_eventuallyLeStrictMono,
    (rIdRelForall_tukeyEquiv.relBoundingNumber_eq
      exists_isRelUnbounded_rIdRelForall
      SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono).trans
      SetTheory.relBoundingNumber_eventuallyLeStrictMono⟩

/-- The existential variable-threshold system is Tukey equivalent to $\mathbf{R}_\exists^0$:
$\mathbf{R}^{\mathrm{id}}_\exists \cong_T \mathbf{R}_\exists^0$. -/
theorem lemma_a121 :
    SetTheory.RelTukeyEquiv rIdRelExists (rRelExists 0) := by
  refine ⟨⟨fun f ↦ ⟨f.1, f.2.1⟩, id, fun _ _ h ↦ h.mono fun n hn ↦ hn.trans (Nat.zero_le n)⟩, ?_⟩
  let ψMinus : StrictMonoNat → VariableStepStrictMono :=
    fun f ↦ ⟨genSparseSeq id f, strictMono_genSparseSeq id f, fun n ↦ by
      have h := genSparseSeq_step id f n; dsimp only [id_eq] at h ⊢; omega⟩
  exact ⟨ψMinus, id, fun f X hrel ↦ rRelExists_zero_of_genSparseSeq id f X hrel⟩

/-- `rIdRelExists` admits an unbounded family. -/
theorem exists_isRelUnbounded_rIdRelExists :
    ∃ F : Set VariableStepStrictMono, SetTheory.IsRelUnbounded rIdRelExists F :=
  exists_unb_of_le lemma_a121.2 (exists_isRelUnbounded_rRelExists 0)

/-- `rIdRelExists` admits a dominating family. -/
theorem exists_isRelDominating_rIdRelExists :
    ∃ D : Set InfiniteNat, SetTheory.IsRelDominating rIdRelExists D :=
  exists_dom_of_le lemma_a121.1 (exists_isRelDominating_rRelExists 0)

/-- The cardinal invariants of $\mathbf{R}^{\mathrm{id}}_\exists$ satisfy
$\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{b}$ and
$\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{d}$. -/
theorem corollary_rIdRelExists :
    SetTheory.relDominatingNumber rIdRelExists = Cardinal.boundingNumber ∧
      SetTheory.relBoundingNumber rIdRelExists = Cardinal.dominatingNumber :=
  ⟨(lemma_a121.relDominatingNumber_eq
      exists_isRelDominating_rIdRelExists
      (exists_isRelDominating_rRelExists 0)).trans corollary_a61.1,
    (lemma_a121.relBoundingNumber_eq
      exists_isRelUnbounded_rIdRelExists
      (exists_isRelUnbounded_rRelExists 0)).trans corollary_a61.2⟩

/-- Repaired cardinal-invariant characterization for the variable-threshold systems
$\mathbf{R}^{\mathrm{id}}_\forall$ and $\mathbf{R}^{\mathrm{id}}_\exists$:
$\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\forall) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\forall) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{b}$. -/
theorem mainTheorem_seven :
    SetTheory.relBoundingNumber rIdRelForall = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber rIdRelForall = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber rIdRelExists = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber rIdRelExists = Cardinal.boundingNumber :=
  ⟨corollary_rIdRelForall.2, corollary_rIdRelForall.1,
    corollary_rIdRelExists.2, corollary_rIdRelExists.1⟩

/-- The literal existential equations $\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\exists) =
\mathfrak{b}$ and $\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{d}$ hold if and
only if $\mathfrak{b} = \mathfrak{d}$. -/
theorem mainTheorem_seven_literal_iff :
    (SetTheory.relBoundingNumber rIdRelExists = Cardinal.boundingNumber ∧
        SetTheory.relDominatingNumber rIdRelExists = Cardinal.dominatingNumber) ↔
      Cardinal.boundingNumber = Cardinal.dominatingNumber := by
  rw [corollary_rIdRelExists.2, corollary_rIdRelExists.1]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

/-- Whenever $\mathfrak{b} < \mathfrak{d}$, the literal existential equations
$\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{b}$ and
$\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{d}$ are false. -/
theorem mainTheorem_seven_literal_false_of_lt
    (hbd : Cardinal.boundingNumber < Cardinal.dominatingNumber) :
    ¬ (SetTheory.relBoundingNumber rIdRelExists = Cardinal.boundingNumber ∧
        SetTheory.relDominatingNumber rIdRelExists = Cardinal.dominatingNumber) := by
  rw [mainTheorem_seven_literal_iff]
  exact ne_of_lt hbd

/-! ### General non-decreasing threshold $g \in \omega^\omega$ -/

/-- The family $\omega^{>g}$ of strictly increasing functions $f : \mathbb{N} \to \mathbb{N}$
satisfying $f(n + 1) - f(n) > g(n)$ for all $n$. -/
abbrev GenStepStrictMono (g : ℕ → ℕ) : Type :=
  {f : ℕ → ℕ // StrictMono f ∧ ∀ n : ℕ, g n < f (n + 1) - f n}

private theorem nonempty_genStepStrictMono (g : ℕ → ℕ) : Nonempty (GenStepStrictMono g) :=
  ⟨⟨genSparseSeq g ⟨id, strictMono_id⟩, strictMono_genSparseSeq g ⟨id, strictMono_id⟩, fun n ↦ by
    have h := genSparseSeq_step g ⟨id, strictMono_id⟩ n
    omega⟩⟩

/-- Universal general-threshold interval relation $f \sqsubset^g_\forall X$ on
$\omega^{>g} \times [\omega]^\omega$. -/
@[expose] def rGenRelForall (g : ℕ → ℕ) (f : GenStepStrictMono g) (X : InfiniteNat) : Prop :=
  ∀ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ g n

/-- Definitional formula for `rGenRelForall`. -/
theorem rGenRelForall_def (g : ℕ → ℕ) (f : GenStepStrictMono g) (X : InfiniteNat) :
    rGenRelForall g f X =
      (∀ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ g n) :=
  rfl

/-- Characterization of `rGenRelForall`. -/
@[simp, grind =]
theorem rGenRelForall_iff (g : ℕ → ℕ) (f : GenStepStrictMono g) (X : InfiniteNat) :
    rGenRelForall g f X ↔
      ∀ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ g n :=
  Iff.rfl

/-- Existential general-threshold interval relation $f \sqsubset^g_\exists X$ on
$\omega^{>g} \times [\omega]^\omega$. -/
@[expose] def rGenRelExists (g : ℕ → ℕ) (f : GenStepStrictMono g) (X : InfiniteNat) : Prop :=
  ∃ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ g n

/-- Definitional formula for `rGenRelExists`. -/
theorem rGenRelExists_def (g : ℕ → ℕ) (f : GenStepStrictMono g) (X : InfiniteNat) :
    rGenRelExists g f X =
      (∃ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ g n) :=
  rfl

/-- Characterization of `rGenRelExists`. -/
@[simp, grind =]
theorem rGenRelExists_iff (g : ℕ → ℕ) (f : GenStepStrictMono g) (X : InfiniteNat) :
    rGenRelExists g f X ↔
      ∃ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ g n :=
  Iff.rfl

private theorem eventuallyLeStrictMono_tukeyLe_rGenRelForall (g : ℕ → ℕ) :
    SetTheory.RelTukeyLe SetTheory.eventuallyLeStrictMono (rGenRelForall g) := by
  let ψMinus : StrictMonoNat → GenStepStrictMono g :=
    fun f ↦ ⟨liftToGenStep g f, strictMono_liftToGenStep g f, step_liftToGenStep g f⟩
  let ψPlus : InfiniteNat → StrictMonoNat :=
    fun X ↦ ⟨fun n ↦ enumInf X (partialSum g n + n),
      (strictMono_enumInf X).comp (strictMono_partialSum_add_id g)⟩
  refine ⟨ψMinus, ψPlus, fun f X hrel ↦ ?_⟩
  rw [rGenRelForall_iff, Filter.eventually_atTop] at hrel
  obtain ⟨N, hN⟩ := hrel
  have hstep : ∀ d : ℕ,
      countLt X ((ψMinus f).1 (N + d)) + partialSum g N ≤
        countLt X ((ψMinus f).1 N) + partialSum g (N + d) := by
    intro d
    induction d with
    | zero => simp
    | succ m ih =>
      have heq : N + (m + 1) = N + m + 1 := by omega
      rw [heq]
      have hadd := countLt_add_ico_ncard X ((ψMinus f).2.1.monotone (by omega : N + m ≤ N + m + 1))
      have hico := hN (N + m) (Nat.le_add_right N m)
      have hps : partialSum g (N + m + 1) = partialSum g (N + m) + g (N + m) := rfl
      omega
  rw [SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop]
  refine ⟨max N (countLt X ((ψMinus f).1 N)), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnc : countLt X ((ψMinus f).1 N) ≤ n := le_trans (le_max_right _ _) hn
  have h1 : countLt X ((ψMinus f).1 n) + partialSum g N ≤
      countLt X ((ψMinus f).1 N) + partialSum g n := by
    have heq : N + (n - N) = n := Nat.add_sub_of_le hnN
    simpa only [heq] using hstep (n - N)
  have h2 : countLt X ((ψMinus f).1 n) ≤ partialSum g n + n := by omega
  exact (le_liftToGenStep g f n).trans ((countLt_le_iff_le_enumInf X).mp h2)

/-- For any non-decreasing function $g : \mathbb{N} \to \mathbb{N}$ that is not identically zero,
$\mathfrak{b}(\mathbf{R}^g_\forall) = \mathfrak{b}$ and
$\mathfrak{d}(\mathbf{R}^g_\forall) = \mathfrak{d}$. -/
theorem rGenRelForall_cardinals {g : ℕ → ℕ} (hg : Monotone g) (hpos : ∃ n : ℕ, 0 < g n) :
    SetTheory.relBoundingNumber (rGenRelForall g) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (rGenRelForall g) = Cardinal.dominatingNumber := by
  obtain ⟨n₀, hn₀⟩ := hpos
  have hle_one : SetTheory.RelTukeyLe (rGenRelForall g) (rRelForall 1) := by
    refine ⟨fun f ↦ ⟨f.1, f.2.1⟩, id, fun f X hrel ↦ ?_⟩
    rw [rRelForall, Filter.eventually_atTop] at hrel
    obtain ⟨N, hN⟩ := hrel
    rw [rGenRelForall_iff, Filter.eventually_atTop]
    refine ⟨max N n₀, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left N n₀) hn
    have hnn₀ : n₀ ≤ n := le_trans (le_max_right N n₀) hn
    have hg1 : 1 ≤ g n := le_trans hn₀ (hg hnn₀)
    exact (hN n hnN).trans hg1
  have hequiv : SetTheory.RelTukeyEquiv (rGenRelForall g) SetTheory.eventuallyLeStrictMono :=
    ⟨hle_one.trans (rRelForall_tukeyEquiv le_rfl).1,
      eventuallyLeStrictMono_tukeyLe_rGenRelForall g⟩
  have hunb := exists_unb_of_le hequiv.2 SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono
  have hdom := exists_dom_of_le hequiv.1 SetTheory.exists_isRelDominating_eventuallyLeStrictMono
  exact ⟨(hequiv.relBoundingNumber_eq hunb
      SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono).trans
      SetTheory.relBoundingNumber_eventuallyLeStrictMono,
    (hequiv.relDominatingNumber_eq hdom
      SetTheory.exists_isRelDominating_eventuallyLeStrictMono).trans
      SetTheory.relDominatingNumber_eventuallyLeStrictMono⟩

private theorem not_rGenRelForall_zero (f : GenStepStrictMono (fun _ ↦ 0)) (X : InfiniteNat) :
    ¬ rGenRelForall (fun _ ↦ 0) f X :=
  fun h ↦ not_rRelForall_zero ⟨f.1, f.2.1⟩ X h

/-- When $g \equiv 0$, $\mathfrak{b}(\mathbf{R}^g_\forall) = 1$, showing that the non-zero
hypothesis in `rGenRelForall_cardinals` cannot be omitted. -/
theorem rGenRelForall_zero_boundingNumber_eq_one :
    SetTheory.relBoundingNumber (rGenRelForall (fun _ ↦ 0)) = 1 := by
  apply le_antisymm
  · obtain ⟨f₀⟩ := nonempty_genStepStrictMono (fun _ ↦ 0)
    have hunb : SetTheory.IsRelUnbounded (rGenRelForall (fun _ ↦ 0)) {f₀} := by
      rintro ⟨X, hX⟩
      exact not_rGenRelForall_zero f₀ X (hX f₀ (Set.mem_singleton f₀))
    simpa only [Cardinal.mk_singleton] using SetTheory.relBoundingNumber_le_of_isRelUnbounded hunb
  · rw [SetTheory.le_relBoundingNumber_iff]
    · intro F hF
      obtain ⟨f, hf⟩ := hF.nonempty
      have h1 : #({f} : Set (GenStepStrictMono (fun _ ↦ 0))) ≤ #F :=
        Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hf)
      simpa only [Cardinal.mk_singleton] using h1
    · obtain ⟨f₀⟩ := nonempty_genStepStrictMono (fun _ ↦ 0)
      exact ⟨{f₀}, by rintro ⟨X, hX⟩; exact not_rGenRelForall_zero f₀ X (hX f₀ rfl)⟩

/-- In ZFC, $\mathfrak{b}(\mathbf{R}^0_\forall) \ne \mathfrak{b}$ since
$\mathfrak{b}(\mathbf{R}^0_\forall) = 1 < \aleph_1 \le \mathfrak{b}$. -/
theorem not_rGenRelForall_zero_boundingNumber_eq_b :
    SetTheory.relBoundingNumber (rGenRelForall (fun _ ↦ 0)) ≠ Cardinal.boundingNumber := by
  rw [rGenRelForall_zero_boundingNumber_eq_one]
  exact ne_of_lt (lt_of_lt_of_le (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one)
    Cardinal.aleph_one_le_boundingNumber)

/-- When $g \equiv 0$, no dominating family exists for $\mathbf{R}^g_\forall$. -/
theorem not_exists_isRelDominating_rGenRelForall_zero :
    ¬ ∃ D : Set InfiniteNat, SetTheory.IsRelDominating (rGenRelForall (fun _ ↦ 0)) D := by
  rintro ⟨D, hD⟩
  obtain ⟨f₀⟩ := nonempty_genStepStrictMono (fun _ ↦ 0)
  obtain ⟨X, _, hrel⟩ := hD f₀
  exact not_rGenRelForall_zero f₀ X hrel

/-- For any threshold function $g : \mathbb{N} \to \mathbb{N}$, the existential relation
$\mathbf{R}^g_\exists$ is Tukey equivalent to $\mathbf{R}_\exists^0$. -/
theorem rGenRelExists_tukeyEquiv (g : ℕ → ℕ) :
    SetTheory.RelTukeyEquiv (rGenRelExists g) (rRelExists 0) := by
  refine ⟨⟨fun f ↦ ⟨f.1, f.2.1⟩, id, fun _ _ h ↦ h.mono fun n hn ↦ hn.trans (Nat.zero_le _)⟩, ?_⟩
  let ψMinus : StrictMonoNat → GenStepStrictMono g :=
    fun f ↦ ⟨genSparseSeq g f, strictMono_genSparseSeq g f, fun n ↦ by
      have h := genSparseSeq_step g f n; omega⟩
  exact ⟨ψMinus, id, fun f X hrel ↦ rRelExists_zero_of_genSparseSeq g f X hrel⟩

/-- For any threshold function $g : \mathbb{N} \to \mathbb{N}$,
$\mathfrak{b}(\mathbf{R}^g_\exists) = \mathfrak{d}$ and
$\mathfrak{d}(\mathbf{R}^g_\exists) = \mathfrak{b}$. -/
theorem rGenRelExists_cardinals (g : ℕ → ℕ) :
    SetTheory.relBoundingNumber (rGenRelExists g) = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber (rGenRelExists g) = Cardinal.boundingNumber := by
  have hequiv := rGenRelExists_tukeyEquiv g
  have hunb := exists_unb_of_le hequiv.2 (exists_isRelUnbounded_rRelExists 0)
  have hdom := exists_dom_of_le hequiv.1 (exists_isRelDominating_rRelExists 0)
  exact ⟨(hequiv.relBoundingNumber_eq hunb (exists_isRelUnbounded_rRelExists 0)).trans
      corollary_a61.2,
    (hequiv.relDominatingNumber_eq hdom (exists_isRelDominating_rRelExists 0)).trans
      corollary_a61.1⟩

/-- The literal equations $\mathfrak{b}(\mathbf{R}^g_\exists) = \mathfrak{b}$ and
$\mathfrak{d}(\mathbf{R}^g_\exists) = \mathfrak{d}$ hold if and only if
$\mathfrak{b} = \mathfrak{d}$. -/
theorem rGenRelExists_literal_iff (g : ℕ → ℕ) :
    (SetTheory.relBoundingNumber (rGenRelExists g) = Cardinal.boundingNumber ∧
        SetTheory.relDominatingNumber (rGenRelExists g) = Cardinal.dominatingNumber) ↔
      Cardinal.boundingNumber = Cardinal.dominatingNumber := by
  rw [(rGenRelExists_cardinals g).1, (rGenRelExists_cardinals g).2]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

/-! ### Bounded-threshold system $\mathbf{R}^{\mathrm{bd}}_\iota$ -/

private noncomputable def divergingStart (f : DivergingDiffSeq) : ℕ :=
  Classical.choose (Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp f.2 1))

private theorem divergingStart_spec (f : DivergingDiffSeq) {m : ℕ} (hm : divergingStart f ≤ m) :
    1 ≤ f.1 (m + 1) - f.1 m :=
  Classical.choose_spec (Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp f.2 1)) m hm

private noncomputable def shiftDiverging (f : DivergingDiffSeq) : StrictMonoNat :=
  ⟨fun n ↦ f.1 (divergingStart f + n), strictMono_nat_of_lt_succ fun n ↦ by
    have h := divergingStart_spec f (Nat.le_add_right (divergingStart f) n)
    have heq : divergingStart f + (n + 1) = divergingStart f + n + 1 := by omega
    rw [heq]
    omega⟩

/-- For every fixed threshold $k$, $\mathbf{R}^{\mathrm{bd}}_\forall \preceq_T
\mathbf{R}_\forall^k$. -/
theorem fact_varIVa_forall (k : ℕ) :
    SetTheory.RelTukeyLe rBdRelForall (rRelForall k) := by
  refine ⟨shiftDiverging, id, fun f X hrel ↦ ?_⟩
  rw [rRelForall, Filter.eventually_atTop] at hrel
  obtain ⟨M, hM⟩ := hrel
  refine ⟨k, Filter.eventually_atTop.mpr ⟨divergingStart f + M, fun m hm ↦ ?_⟩⟩
  have hsub : M ≤ m - divergingStart f := by omega
  have h1 := hM (m - divergingStart f) hsub
  have heq1 : divergingStart f + (m - divergingStart f) = m := by omega
  have heq2 : divergingStart f + (m - divergingStart f + 1) = m + 1 := by omega
  simpa only [shiftDiverging, heq1, heq2, id_eq] using h1

/-- For every fixed threshold $k$, $\mathbf{R}^{\mathrm{bd}}_\exists \preceq_T
\mathbf{R}_\exists^k$. -/
theorem fact_varIVa_exists (k : ℕ) :
    SetTheory.RelTukeyLe rBdRelExists (rRelExists k) := by
  refine ⟨shiftDiverging, id, fun f X hrel ↦ ?_⟩
  rw [rRelExists, Filter.frequently_atTop] at hrel
  refine ⟨k, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
  obtain ⟨n, hnM, hcard⟩ := hrel M
  have heq : divergingStart f + (n + 1) = divergingStart f + n + 1 := by omega
  exact ⟨divergingStart f + n, by omega, by simpa only [shiftDiverging, heq, id_eq] using hcard⟩

/-- For every $k \ge 0$, $\mathbf{R}_\exists^k \preceq_T \mathbf{R}^{\mathrm{bd}}_\exists$. -/
theorem lemma_varIVb (k : ℕ) :
    SetTheory.RelTukeyLe (rRelExists k) rBdRelExists := by
  let ψMinus : StrictMonoNat → DivergingDiffSeq :=
    fun f ↦ ⟨fun n ↦ f.1 (n * n), by
      refine Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ ?_⟩
      dsimp only
      have hsq : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
      have hle := strictMono_add_le f.2 (n * n) (2 * n + 1)
      rw [← hsq] at hle
      omega⟩
  refine ⟨ψMinus, id, fun f X hrel ↦ ?_⟩
  rcases hrel with ⟨c, hfreq⟩
  rw [Filter.frequently_atTop] at hfreq
  rw [rRelExists, Filter.frequently_atTop]
  intro M
  obtain ⟨n, hn, hcard⟩ := hfreq (max M c)
  have hnM : M ≤ n := le_trans (le_max_left M c) hn
  have hnc : c ≤ n := le_trans (le_max_right M c) hn
  have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
  have hcard' : (Set.Ico (f.1 (n * n)) (f.1 (n * n + 2 * n + 1)) ∩ X.1).ncard ≤ 2 * n := by
    rw [← hsq]
    exact hcard.trans (by omega)
  obtain ⟨i, _, hi⟩ := exists_empty_ico_of_ncard_le f X hcard'
  have hnsq : n ≤ n * n := Nat.le_mul_self n
  exact ⟨n * n + i, by omega, hi.le.trans (Nat.zero_le k)⟩

/-- `rBdRelExists` admits an unbounded family. -/
theorem exists_isRelUnbounded_rBdRelExists :
    ∃ F : Set DivergingDiffSeq, SetTheory.IsRelUnbounded rBdRelExists F :=
  exists_unb_of_le (lemma_varIVb 0) (exists_isRelUnbounded_rRelExists 0)

/-- `rBdRelExists` admits a dominating family. -/
theorem exists_isRelDominating_rBdRelExists :
    ∃ D : Set InfiniteNat, SetTheory.IsRelDominating rBdRelExists D :=
  exists_dom_of_le (fact_varIVa_exists 0) (exists_isRelDominating_rRelExists 0)

/-- The cardinal invariants of $\mathbf{R}^{\mathrm{bd}}_\exists$ satisfy
$\mathfrak{d}(\mathbf{R}^{\mathrm{bd}}_\exists) = \mathfrak{b}$ and
$\mathfrak{b}(\mathbf{R}^{\mathrm{bd}}_\exists) = \mathfrak{d}$. -/
theorem corollary_a84 :
    SetTheory.relDominatingNumber rBdRelExists = Cardinal.boundingNumber ∧
      SetTheory.relBoundingNumber rBdRelExists = Cardinal.dominatingNumber := by
  have hequiv : SetTheory.RelTukeyEquiv rBdRelExists (rRelExists 0) :=
    ⟨fact_varIVa_exists 0, lemma_varIVb 0⟩
  exact ⟨(hequiv.relDominatingNumber_eq
      exists_isRelDominating_rBdRelExists
      (exists_isRelDominating_rRelExists 0)).trans corollary_a61.1,
    (hequiv.relBoundingNumber_eq
      exists_isRelUnbounded_rBdRelExists
      (exists_isRelUnbounded_rRelExists 0)).trans corollary_a61.2⟩

private def a100Seq (g : StrictMonoNat) : ℕ → ℕ
  | 0 => g.1 0
  | n + 1 => g.1 (a100Seq g n) + n + 1

private theorem a100Seq_step (g : StrictMonoNat) (n : ℕ) :
    a100Seq g n + n + 1 ≤ a100Seq g (n + 1) := by
  have hid : a100Seq g n ≤ g.1 (a100Seq g n) := by
    simpa only [id_eq] using g.2.id_le (a100Seq g n)
  simp only [a100Seq]; omega

private theorem strictMono_a100Seq (g : StrictMonoNat) : StrictMono (a100Seq g) :=
  strictMono_nat_of_lt_succ fun n ↦ by have h := a100Seq_step g n; omega

/-- Classical domination reduces to the universal bounded-threshold relation:
$\mathbf{D} \preceq_T \mathbf{R}^{\mathrm{bd}}_\forall$. -/
theorem lemma_a100 :
    SetTheory.RelTukeyLe SetTheory.eventuallyLeStrictMono rBdRelForall := by
  let ψMinus : StrictMonoNat → DivergingDiffSeq :=
    fun g ↦ ⟨a100Seq g, Filter.tendsto_atTop.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ by have h := a100Seq_step g n; omega⟩⟩
  let ψPlus : InfiniteNat → StrictMonoNat :=
    fun X ↦ ⟨fun n ↦ enumInf X (n * n),
      strictMono_nat_of_lt_succ fun n ↦ strictMono_enumInf X (by nlinarith)⟩
  refine ⟨ψMinus, ψPlus, fun g X hrel ↦ ?_⟩
  rcases hrel with ⟨k, hev⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hstep : ∀ d : ℕ, countLt X (a100Seq g (N + d)) ≤ countLt X (a100Seq g N) + k * d := by
    intro d
    induction d with
    | zero => simp
    | succ m ih =>
      have heq : N + (m + 1) = N + m + 1 := by omega
      rw [heq]
      have hadd := countLt_add_ico_ncard X
        ((strictMono_a100Seq g).monotone (by omega : N + m ≤ N + m + 1))
      have hico := hN (N + m) (Nat.le_add_right N m)
      dsimp only [ψMinus] at hico
      have hmul : k * (m + 1) = k * m + k := Nat.mul_succ k m
      omega
  rw [SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop]
  refine ⟨max N (max (k + 1) (countLt X (a100Seq g N) + k)), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnk : k + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnc : countLt X (a100Seq g N) + k ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hcnt_le : countLt X (g.1 (a100Seq g n)) ≤ countLt X (a100Seq g (n + 1)) := by
    have hadd := countLt_add_ico_ncard X (by simp only [a100Seq]; omega :
      g.1 (a100Seq g n) ≤ a100Seq g (n + 1))
    omega
  have h1 : countLt X (a100Seq g (n + 1)) ≤ countLt X (a100Seq g N) + k * (n - N + 1) := by
    simpa only [show N + (n - N + 1) = n + 1 by omega] using hstep (n - N + 1)
  have h2 : countLt X (g.1 (a100Seq g n)) ≤ n * n := by
    have hmul1 : k * (n - N + 1) ≤ k * (n + 1) := Nat.mul_le_mul_left k (by omega)
    have hmul2 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hnk
    nlinarith
  have h3 : g.1 (a100Seq g n) ≤ (ψPlus X).1 n := (countLt_le_iff_le_enumInf X).mp h2
  have hn_le : n ≤ a100Seq g n := by simpa only [id_eq] using (strictMono_a100Seq g).id_le n
  exact (g.2.monotone hn_le).trans h3

/-- `rBdRelForall` admits an unbounded family. -/
theorem exists_isRelUnbounded_rBdRelForall :
    ∃ F : Set DivergingDiffSeq, SetTheory.IsRelUnbounded rBdRelForall F :=
  exists_unb_of_le lemma_a100 SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono

/-- `rBdRelForall` admits a dominating family. -/
theorem exists_isRelDominating_rBdRelForall :
    ∃ D : Set InfiniteNat, SetTheory.IsRelDominating rBdRelForall D :=
  exists_dom_of_le ((fact_varIVa_forall 1).trans (rRelForall_tukeyEquiv le_rfl).1)
    SetTheory.exists_isRelDominating_eventuallyLeStrictMono

/-- The cardinal invariants of $\mathbf{R}^{\mathrm{bd}}_\forall$ satisfy
$\mathfrak{d}(\mathbf{R}^{\mathrm{bd}}_\forall) = \mathfrak{d}$ and
$\mathfrak{b}(\mathbf{R}^{\mathrm{bd}}_\forall) = \mathfrak{b}$. -/
theorem corollary_a101 :
    SetTheory.relDominatingNumber rBdRelForall = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber rBdRelForall = Cardinal.boundingNumber := by
  have hequiv : SetTheory.RelTukeyEquiv rBdRelForall SetTheory.eventuallyLeStrictMono :=
    ⟨(fact_varIVa_forall 1).trans (rRelForall_tukeyEquiv le_rfl).1, lemma_a100⟩
  exact ⟨(hequiv.relDominatingNumber_eq
      exists_isRelDominating_rBdRelForall
      SetTheory.exists_isRelDominating_eventuallyLeStrictMono).trans
      SetTheory.relDominatingNumber_eventuallyLeStrictMono,
    (hequiv.relBoundingNumber_eq
      exists_isRelUnbounded_rBdRelForall
      SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono).trans
      SetTheory.relBoundingNumber_eventuallyLeStrictMono⟩

/-- Cardinal-invariant characterization for the bounded-threshold systems
$\mathbf{R}^{\mathrm{bd}}_\exists$ and $\mathbf{R}^{\mathrm{bd}}_\forall$:
$\mathfrak{b}(\mathbf{R}^{\mathrm{bd}}_\exists) = \mathfrak{d}$,
$\mathfrak{d}(\mathbf{R}^{\mathrm{bd}}_\exists) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{R}^{\mathrm{bd}}_\forall) = \mathfrak{d}$, and
$\mathfrak{b}(\mathbf{R}^{\mathrm{bd}}_\forall) = \mathfrak{b}$ (correcting the source's
typographical misprint $\mathfrak{v}$ for $\mathfrak{b}$ in the last equation). -/
theorem mainTheorem_two :
    SetTheory.relBoundingNumber rBdRelExists = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber rBdRelExists = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber rBdRelForall = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber rBdRelForall = Cardinal.boundingNumber :=
  ⟨corollary_a84.2, corollary_a84.1, corollary_a101.1, corollary_a101.2⟩

end Papers.arxiv_2605_21215
