module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, David Barros Hulak, Ruy J.
   G. B. de Queiroz, "Pair-Trace Absorption Certificates for Regular Induced Subgraphs",
   arXiv:2604.23882, https://arxiv.org/abs/2604.23882. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23882.Defs
public import Papers.arxiv_2604_23882.ModularThreshold
public import Papers.arxiv_2604_23882.TwinTailAbsorption
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted Lifting, Dual Certificates, Parity Cuts, and Random Trace Reservoirs

This module formalizes the second part of Section 8 of Ramos, Hulak, and de Queiroz,
*Pair-Trace Absorption Certificates for Regular Induced Subgraphs* (`arXiv:2604.23882`), under
standard Lean axioms:

- **Restricted lifting condition** (`cor:restricted-lifting`): `restricted_lifting_step` and
  `restricted_lifting_superlog`.
- **Coordinate representation and algorithmic verification** (`cor:algorithmic-verification`,
  `cor:polytime-fixed-core`, `sec:algorithmic-certificate`): `coordEquiv`, `traceColumnMatrix`,
  `targetCoordVec`, `decidableLinearSystemZMod2`, `algorithmic_verification_span_certificate`,
  `polytime_fixed_core_verification`, `exists_dual_vector_of_not_solvable`, and
  `algorithmic_parity_cut_of_dual_vector`.
- **Dual failure certificate and parity-cut obstruction** (`cor:dual-certificate`,
  `thm:parity-cut`, `thm:certificate`): `dual_certificate_failure_iff`,
  `parity_cut_obstruction_iff`, `absorption_xor_parity_cut`, and `certificate_one_dyadic_step`.
- **Random and uniform trace-reservoir absorption** (`thm:random-reservoir`,
  `cor:uniform-random`): `RandomReservoirGoodEvent`, `random_trace_reservoir_absorption`, and
  `uniform_random_trace_reservoir`, proved via multiplicative Chernoff bounds from
  `PaperLib.Probability.Concentration.MultiplicativeChernoff`.
-/

namespace Papers.arxiv_2604_23882

public section

open scoped Matrix

variable {V : Type*}

/-! ### Private `ZMod 2` helpers -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  rcases hval with h | h
  · left
    rw [← ZMod.natCast_zmod_val a, h]
    rfl
  · right
    rw [← ZMod.natCast_zmod_val a, h]
    rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

private lemma natCast_zmod2_eq_zero_iff_even (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zmod2_linearMap_eq_dotProduct {R : Type*} [Fintype R]
    (ψ : (R → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ y : R → ZMod 2, ∀ x : R → ZMod 2, ψ x = dotProduct y x := by
  classical
  refine ⟨fun r => ψ (Pi.single r 1), fun x => ?_⟩
  have hx : x = ∑ r : R, x r • Pi.single r (1 : ZMod 2) := by
    ext s
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [LinearMap.map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma sum_indicatorVec_eq_card_inter {U : Type*} [DecidableEq U] (B Y : Finset U) :
    ∑ u ∈ Y, indicatorVec (ZMod 2) B u = ((B ∩ Y).card : ZMod 2) := by
  rw [← Finset.sum_filter_add_sum_filter_not Y (fun u => u ∈ B)]
  have h0 : ∑ u ∈ Y.filter (fun u => u ∉ B), indicatorVec (ZMod 2) B u = 0 :=
    Finset.sum_eq_zero fun u hu => indicatorVec_of_notMem (ZMod 2) (Finset.mem_filter.mp hu).2
  have h1 : ∑ u ∈ Y.filter (fun u => u ∈ B), indicatorVec (ZMod 2) B u =
      ((B ∩ Y).card : ZMod 2) := by
    have hfilt : Y.filter (fun u => u ∈ B) = B ∩ Y := by
      ext u
      simp [and_comm]
    rw [hfilt]
    trans ∑ _u ∈ B ∩ Y, (1 : ZMod 2)
    · exact Finset.sum_congr rfl fun u hu =>
        indicatorVec_of_mem (ZMod 2) (Finset.mem_inter.mp hu).1
    · simp
  rw [h0, add_zero, h1]

/-! ### Checkable restricted lifting condition (`cor:restricted-lifting`) -/

/-- Restricted lifting step: if every `q`-modular witness of size at least `L` contains an
`m`-vertex core `U` whose complement is a `q`-fold twin tail whose block traces sum to
`[b_A|_U]` in `QuotConst (ZMod 2) U`, then every such witness contains a `2q`-modular witness of
exact size `m`. -/
theorem restricted_lifting_step [DecidableEq V] {q m L : ℕ} (hq : 0 < q)
    (hcond : ∀ (G : SimpleGraph V) (A : Finset V),
      IsModular G q A → L ≤ A.card →
      ∃ U ⊆ A, U.card = m ∧
        ∃ (t : ℕ) (P : Fin t → Finset V) (B : Fin t → Finset U),
          IsQFoldTwinTail G q A U P B ∧
          ∃ (d : ℕ) (b : V → ZMod 2), IsTopBitLabel G q A d b ∧
            quotMk (ZMod 2) U (fun u : U => b u.1) =
              ∑ i : Fin t, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i))) :
    ∀ (G : SimpleGraph V) (A : Finset V),
      IsModular G q A → L ≤ A.card →
      ∃ U ⊆ A, IsModular G (2 * q) U ∧ U.card = m := by
  intro G A hA hcard
  rcases hcond G A hA hcard with ⟨U, hUA, hUcard, t, P, B, hP, d, b, hb, heq⟩
  exact ⟨U, hUA, (qFold_twin_tail_absorption hq hb hUA hP heq).1, hUcard⟩

/-- Superlogarithmic consequence of the restricted lifting condition: if the `q`-fold twin-tail
condition holds with threshold `L m q ≤ C * q^a * m` for all powers of two `q = 2^j ≥ 4` and the
first-bit `q = 2` twin-pair condition holds with linear loss `L m 2 ≤ C₀ * m`, then both dyadic
lifting properties hold and `F(n) / log n → ∞`. -/
theorem restricted_lifting_superlog {C₀ C a : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) (ha : 0 < a)
    {L : ℕ → ℕ → ℕ}
    (hL2 : ∀ m : ℕ, 1 ≤ m → (L m 2 : ℝ) ≤ C₀ * (m : ℝ))
    (hLhigher : ∀ j : ℕ, 2 ≤ j → ∀ m : ℕ, 1 ≤ m →
      (L m (2 ^ j) : ℝ) ≤ C * ((2 ^ j : ℕ) : ℝ) ^ a * (m : ℝ))
    (hcond : ∀ (j : ℕ), 1 ≤ j → ∀ (m : ℕ), 1 ≤ m →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
        IsModular G (2 ^ j) A → L m (2 ^ j) ≤ A.card →
        ∃ U ⊆ A, U.card = m ∧
          ∃ (t : ℕ) (P : Fin t → Finset (Fin n)) (B : Fin t → Finset U),
            IsQFoldTwinTail G (2 ^ j) A U P B ∧
            ∃ (d : ℕ) (b : Fin n → ZMod 2), IsTopBitLabel G (2 ^ j) A d b ∧
              quotMk (ZMod 2) U (fun u : U => b u.1) =
                ∑ i : Fin t, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i))) :
    FirstBitLiftProperty C₀ ∧ HigherBitLiftProperty C a ∧
      Filter.Tendsto (fun n : ℕ => (minMaxRegularInducedSize n : ℝ) / Real.log (n : ℝ))
        Filter.atTop Filter.atTop := by
  have h1 : FirstBitLiftProperty C₀ := by
    rw [firstBitLiftProperty_def]
    refine ⟨hC₀, fun m hm n G A hA hcard => ?_⟩
    have hLle : L m 2 ≤ A.card := by
      exact_mod_cast le_trans (hL2 m hm) hcard
    have hstep := restricted_lifting_step (V := Fin n) (q := 2) (m := m) (L := L m 2)
      (by decide : 0 < 2) (fun G' A' hA' hcard' => by
        simpa using hcond 1 (le_refl 1) m hm G' A' (by simpa using hA') (by simpa using hcard'))
    simpa using hstep G A hA hLle
  have h2 : HigherBitLiftProperty C a := by
    rw [higherBitLiftProperty_def]
    refine ⟨hC, ha, fun j hj m hm n G A hA hcard => ?_⟩
    have hLle : L m (2 ^ j) ≤ A.card := by
      exact_mod_cast le_trans (hLhigher j hj m hm) hcard
    have hqpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hstep := restricted_lifting_step (V := Fin n) (q := 2 ^ j) (m := m) (L := L m (2 ^ j))
      hqpos (fun G' A' hA' hcard' => hcond j (by omega) m hm G' A' hA' hcard')
    rcases hstep G A hA hLle with ⟨U, hUA, hUmod, hUcard⟩
    have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
    exact ⟨U, hUA, hpow ▸ hUmod, hUcard⟩
  exact ⟨h1, h2, (conditional_dyadic_threshold h1 h2).2⟩

/-! ### Coordinate representation, matrix form, and algorithmic verification -/

private def coordToFun {U : Type*} (u₀ : U) :
    (U → ZMod 2) →ₗ[ZMod 2] ({u : U // u ≠ u₀} → ZMod 2) where
  toFun x u := x u.1 + x u₀
  map_add' x y := by
    ext u
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma constSubmodule_le_ker_coordToFun {U : Type*} (u₀ : U) :
    constSubmodule (ZMod 2) U ≤ LinearMap.ker (coordToFun u₀) := by
  intro x hx
  rw [mem_constSubmodule_iff] at hx
  rcases hx with ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  ext u
  change x u.1 + x u₀ = 0
  rw [hc u.1, hc u₀, zmod2_add_self]

/-- Coordinate isomorphism `QuotConst (ZMod 2) U ≃ₗ[ZMod 2] ({u : U // u ≠ u₀} → ZMod 2)` sending
`[x]` to `u ↦ x u + x u₀`. -/
noncomputable def coordEquiv {U : Type*} (u₀ : U) :
    QuotConst (ZMod 2) U ≃ₗ[ZMod 2] ({u : U // u ≠ u₀} → ZMod 2) where
  toLinearMap :=
    (constSubmodule (ZMod 2) U).liftQ (coordToFun u₀) (constSubmodule_le_ker_coordToFun u₀)
  invFun v :=
    let _ := Classical.decEq U
    quotMk (ZMod 2) U (fun u => if h : u = u₀ then 0 else v ⟨u, h⟩)
  left_inv q := by
    classical
    rcases Submodule.mkQ_surjective (constSubmodule (ZMod 2) U) q with ⟨x, rfl⟩
    change quotMk (ZMod 2) U (fun u => if h : u = u₀ then 0 else x u + x u₀) =
      quotMk (ZMod 2) U x
    rw [quotMk_eq_iff]
    refine ⟨x u₀, fun u => ?_⟩
    by_cases h : u = u₀
    · subst h
      simp
    · simp [h]
  right_inv v := by
    classical
    ext u
    change (if h : u.1 = u₀ then 0 else v ⟨u.1, h⟩) +
      (if h : u₀ = u₀ then 0 else v ⟨u₀, h⟩) = v u
    simp [u.2]

@[simp]
lemma coordEquiv_mk {U : Type*} (u₀ : U) (x : U → ZMod 2) (u : {u : U // u ≠ u₀}) :
    coordEquiv u₀ (Submodule.Quotient.mk x) u = x u.1 + x u₀ := by
  rfl

lemma coordEquiv_quotMk {U : Type*} (u₀ : U) (x : U → ZMod 2) (u : {u : U // u ≠ u₀}) :
    coordEquiv u₀ (quotMk (ZMod 2) U x) u = x u.1 + x u₀ := by
  rfl

/-- Matrix whose columns are the coordinate representations of the trace classes `[1_{B i}]`
relative to base vertex `u₀ : U`. -/
noncomputable def traceColumnMatrix {U ι : Type*} (u₀ : U) (B : ι → Finset U) :
    Matrix {u : U // u ≠ u₀} ι (ZMod 2) :=
  fun u i => indicatorVec (ZMod 2) (B i) u.1 + indicatorVec (ZMod 2) (B i) u₀

lemma traceColumnMatrix_def {U ι : Type*} (u₀ : U) (B : ι → Finset U) :
    traceColumnMatrix u₀ B =
      fun u i => indicatorVec (ZMod 2) (B i) u.1 + indicatorVec (ZMod 2) (B i) u₀ := by
  rfl

@[simp]
lemma traceColumnMatrix_apply {U ι : Type*} (u₀ : U) (B : ι → Finset U)
    (u : {u : U // u ≠ u₀}) (i : ι) :
    traceColumnMatrix u₀ B u i =
      indicatorVec (ZMod 2) (B i) u.1 + indicatorVec (ZMod 2) (B i) u₀ := by
  rfl

/-- Target coordinate vector `(b u + b u₀)_{u ≠ u₀}` representing `[b]` relative to `u₀ : U`. -/
def targetCoordVec {U : Type*} (u₀ : U) (b : U → ZMod 2) :
    {u : U // u ≠ u₀} → ZMod 2 :=
  fun u => b u.1 + b u₀

lemma targetCoordVec_def {U : Type*} (u₀ : U) (b : U → ZMod 2) :
    targetCoordVec u₀ b = fun u => b u.1 + b u₀ := by
  rfl

@[simp]
lemma targetCoordVec_apply {U : Type*} (u₀ : U) (b : U → ZMod 2) (u : {u : U // u ≠ u₀}) :
    targetCoordVec u₀ b u = b u.1 + b u₀ := by
  rfl

/-- Solvability of a finite linear system `M ε = t` over `ZMod 2` is decidable. -/
def decidableLinearSystemZMod2 {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (M : Matrix R C (ZMod 2)) (t : R → ZMod 2) :
    Decidable (∃ ε : C → ZMod 2, M.mulVec ε = t) :=
  Fintype.decidableExistsFintype

private lemma coordEquiv_sum_smul {U ι : Type*} [Fintype ι] (u₀ : U)
    (B : ι → Finset U) (ε : ι → ZMod 2) :
    coordEquiv u₀
        (∑ i : ι, ε i • quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i))) =
      (traceColumnMatrix u₀ B).mulVec ε := by
  ext u
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, coordEquiv_quotMk,
    Matrix.mulVec, dotProduct, traceColumnMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma traceColumnMatrix_mulVec_eq_iff {U ι : Type*} [Fintype ι] (u₀ : U)
    (B : ι → Finset U) (b : U → ZMod 2) (ε : ι → ZMod 2) :
    (traceColumnMatrix u₀ B).mulVec ε = targetCoordVec u₀ b ↔
      quotMk (ZMod 2) U b =
        ∑ i : ι, ε i • quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) := by
  rw [← coordEquiv_sum_smul u₀ B ε]
  have ht : targetCoordVec u₀ b = coordEquiv u₀ (quotMk (ZMod 2) U b) := by
    ext u
    rfl
  rw [ht, eq_comm]
  exact (coordEquiv u₀).injective.eq_iff

private lemma exists_mulVec_eq_iff_mem_span {U ι : Type*} [Fintype ι] (u₀ : U)
    (B : ι → Finset U) (b : U → ZMod 2) :
    (∃ ε : ι → ZMod 2, (traceColumnMatrix u₀ B).mulVec ε = targetCoordVec u₀ b) ↔
      quotMk (ZMod 2) U b ∈
        Submodule.span (ZMod 2)
          (Set.range (fun i => quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)))) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun ε => ?_
  rw [traceColumnMatrix_mulVec_eq_iff, eq_comm]

/-- Decidable linear-system certificate for a fixed `q`-fold twin tail over `U`. -/
noncomputable def decidableTraceColumnSystem [DecidableEq V] {U : Finset V}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u₀ : U) (B : ι → Finset U) (b : U → ZMod 2) :
    Decidable (∃ ε : ι → ZMod 2, (traceColumnMatrix u₀ B).mulVec ε = targetCoordVec u₀ b) :=
  decidableLinearSystemZMod2 (traceColumnMatrix u₀ B) (targetCoordVec u₀ b)

/-- Algorithmic verification of the span certificate: core synchronization by a subcollection of
`q`-fold twin blocks is equivalent to solvability of the finite `ZMod 2` linear system `M ε = t`,
and all-tail deletion is the special case `ε = 1`. -/
theorem algorithmic_verification_span_certificate [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) (u₀ : U)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B) :
    ((∃ I : Finset ι, CoreSynchronized G (2 * q) (A \ I.biUnion P) U) ↔
      ∃ ε : ι → ZMod 2,
        (traceColumnMatrix u₀ B).mulVec ε = targetCoordVec u₀ (fun u : U => b u.1)) ∧
    Nonempty (Decidable (∃ ε : ι → ZMod 2,
      (traceColumnMatrix u₀ B).mulVec ε = targetCoordVec u₀ (fun u : U => b u.1))) ∧
    (IsModular G (2 * q) U ↔
      (traceColumnMatrix u₀ B).mulVec (fun _ => 1) = targetCoordVec u₀ (fun u : U => b u.1)) := by
  classical
  refine ⟨?_, ⟨decidableTraceColumnSystem u₀ B (fun u : U => b u.1)⟩, ?_⟩
  · rw [exists_core_correction_iff_mem_span hq hb hUA hP, exists_mulVec_eq_iff_mem_span]
  · rw [all_blocks_core_correction_iff hq hb hUA hP, traceColumnMatrix_mulVec_eq_iff]
    simp

private lemma range_available_traces_eq [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U : Finset V) :
    Set.range (fun B : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} =>
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) B.1)) =
      availableTraceClasses G q A U := by
  ext x
  simp only [Set.mem_range, Subtype.exists, mem_availableTraceClasses]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, hB, rfl⟩

/-- Decidability of the fixed-core `ZMod 2` linear system indexed by `q`-heavy traces. -/
noncomputable def decidableFixedCoreTraceSystem [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (A U : Finset V) (u₀ : U) (b : U → ZMod 2) :
    Decidable (∃ ε : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → ZMod 2,
      (traceColumnMatrix u₀
          (Subtype.val : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → Finset U)).mulVec
        ε = targetCoordVec u₀ b) :=
  decidableLinearSystemZMod2
    (traceColumnMatrix u₀
      (Subtype.val : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → Finset U))
    (targetCoordVec u₀ b)

/-- Fixed-core linear-system verification: core synchronization by disjoint equal-trace `q`-tuples
is equivalent to solvability of the finite `ZMod 2` linear system whose columns are the coordinate
vectors of the `q`-heavy traces, which is decidable. -/
theorem polytime_fixed_core_verification [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) (u₀ : U) :
    ((∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U) ↔
      ∃ ε : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → ZMod 2,
        (traceColumnMatrix u₀
            (Subtype.val :
              {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → Finset U)).mulVec ε =
          targetCoordVec u₀ (fun u : U => b u.1)) ∧
    Nonempty (Decidable
      (∃ ε : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → ZMod 2,
        (traceColumnMatrix u₀
            (Subtype.val :
              {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → Finset U)).mulVec ε =
          targetCoordVec u₀ (fun u : U => b u.1))) := by
  refine ⟨?_, ⟨decidableFixedCoreTraceSystem G q A U u₀ (fun u : U => b u.1)⟩⟩
  rw [trace_multiplicity_absorption_iff hq hb hUA, ← range_available_traces_eq,
    ← exists_mulVec_eq_iff_mem_span u₀]

/-- Fredholm alternative over `ZMod 2`: if `M ε = t` has no solution, then there exists a dual
vector `y` with `Mᵀ y = 0` and `y ⬝ t = 1`. -/
theorem exists_dual_vector_of_not_solvable {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C (ZMod 2)) (t : R → ZMod 2)
    (hnot : ¬ ∃ ε : C → ZMod 2, M.mulVec ε = t) :
    ∃ y : R → ZMod 2, Mᵀ.mulVec y = 0 ∧ dotProduct y t = 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht_not : t ∉ LinearMap.range M.mulVecLin := by
    rintro ⟨ε, hε⟩
    exact hnot ⟨ε, by simpa [Matrix.mulVecLin_apply] using hε⟩
  rcases Submodule.exists_le_ker_of_notMem ht_not with ⟨ψ, hψt, hle⟩
  rcases zmod2_linearMap_eq_dotProduct ψ with ⟨y, hy⟩
  refine ⟨y, ?_, ?_⟩
  · ext c
    have hmem : M.mulVec (Pi.single c 1) ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single c 1, Matrix.mulVecLin_apply M _⟩
    have hzero : ψ (M.mulVec (Pi.single c 1)) = 0 := hle hmem
    rw [hy] at hzero
    have hdot : dotProduct y (M.mulVec (Pi.single c 1)) = (Mᵀ.mulVec y) c := by
      calc
        dotProduct y (M.mulVec (Pi.single c 1))
            = dotProduct (Matrix.vecMul y M) (Pi.single c 1) :=
                Matrix.dotProduct_mulVec y M (Pi.single c 1)
        _ = dotProduct (Mᵀ.mulVec y) (Pi.single c 1) := by rw [Matrix.mulVec_transpose]
        _ = (Mᵀ.mulVec y) c := by simp [dotProduct, Pi.single_apply]
    rw [← hdot]
    exact hzero
  · rw [← hy]
    rcases zmod2_eq_zero_or_one (ψ t) with h0 | h1
    · exact absurd h0 hψt
    · exact h1

/-- Explicit parity-cut construction from a dual vector `y`: setting `S = {u ≠ u₀ : y_u = 1}` and
`Y = S` if `|S|` is even (or `insert u₀ S` if `|S|` is odd) produces a nonempty even parity cut
detecting `b` and orthogonal to every `q`-heavy trace. -/
theorem algorithmic_parity_cut_of_dual_vector [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {A U : Finset V} (u₀ : U) (b : V → ZMod 2) (y : {u : U // u ≠ u₀} → ZMod 2)
    (hyM : (traceColumnMatrix u₀
        (Subtype.val :
          {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → Finset U))ᵀ.mulVec y = 0)
    (hyt : dotProduct y (targetCoordVec u₀ (fun u : U => b u.1)) = 1) :
    let S : Finset U := Finset.univ.filter (fun u : U => ∃ h : u ≠ u₀, y ⟨u, h⟩ = 1)
    let Y : Finset U := if Even S.card then S else insert u₀ S
    Y.Nonempty ∧ Even Y.card ∧ (∑ u ∈ Y, b u.1) = 1 ∧
      ∀ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B → Even (B ∩ Y).card := by
  classical
  intro S Y
  have hu₀_notMem : u₀ ∉ S := by
    simp [S]
  have hY_even : Even Y.card := by
    by_cases hev : Even S.card
    · simp [Y, hev]
    · have hodd : Odd S.card := Nat.not_even_iff_odd.mp hev
      have hcard : Y.card = S.card + 1 := by
        simp [Y, hev, Finset.card_insert_of_notMem hu₀_notMem]
      rw [hcard]
      exact hodd.add_one
  have hScard_zmod : (S.card : ZMod 2) = ∑ u : {u : U // u ≠ u₀}, y u := by
    let T : Finset {u : U // u ≠ u₀} := Finset.univ.filter (fun u => y u = 1)
    have hcard_eq : S.card = T.card := by
      refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2.1⟩) ?_ ?_ ?_
      · intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨h, hy1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩
      · intro u₁ _ u₂ _ h
        exact congrArg Subtype.val h
      · intro u hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u.2, (Finset.mem_filter.mp hu).2⟩⟩,
          Subtype.ext rfl⟩
    rw [hcard_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : {u : U // u ≠ u₀} => y u = 1)]
    have h0 : ∑ u ∈ Finset.univ.filter (fun u : {u : U // u ≠ u₀} => ¬ y u = 1), y u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rcases zmod2_eq_zero_or_one (y u) with h | h
      · exact h
      · exact absurd h (Finset.mem_filter.mp hu).2
    rw [h0, add_zero]
    trans ∑ _u ∈ T, (1 : ZMod 2)
    · simp
    · exact Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2.symm
  have hsum_eq : ∀ x : U → ZMod 2,
      ∑ u ∈ Y, x u = dotProduct y (fun u : {u : U // u ≠ u₀} => x u.1 + x u₀) := by
    intro x
    have hSsum : ∑ u ∈ S, x u = ∑ u : {u : U // u ≠ u₀}, y u * x u.1 := by
      let T : Finset {u : U // u ≠ u₀} := Finset.univ.filter (fun u => y u = 1)
      have hbij : ∑ u ∈ S, x u = ∑ u ∈ T, x u.1 := by
        refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2.1⟩) ?_ ?_ ?_ ?_
        · intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨h, hy1⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩
        · intro u₁ _ u₂ _ h
          exact congrArg Subtype.val h
        · intro u hu
          exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u.2, (Finset.mem_filter.mp hu).2⟩⟩,
            Subtype.ext rfl⟩
        · intro _ _; rfl
      rw [hbij]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : {u : U // u ≠ u₀} => y u = 1)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : {u : U // u ≠ u₀} => ¬ y u = 1),
          y u * x u.1 = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases zmod2_eq_zero_or_one (y u) with h | h
        · rw [h, zero_mul]
        · exact absurd h (Finset.mem_filter.mp hu).2
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2, one_mul]
    have hYsplit : ∑ u ∈ Y, x u = (∑ u ∈ S, x u) + (S.card : ZMod 2) * x u₀ := by
      by_cases hev : Even S.card
      · have h0 : (S.card : ZMod 2) = 0 := (natCast_zmod2_eq_zero_iff_even S.card).mpr hev
        simp [Y, hev, h0]
      · have hne : (S.card : ZMod 2) ≠ 0 :=
          fun h0 => hev ((natCast_zmod2_eq_zero_iff_even S.card).mp h0)
        have h1 : (S.card : ZMod 2) = 1 := by
          rcases zmod2_eq_zero_or_one (S.card : ZMod 2) with h | h
          · exact absurd h hne
          · exact h
        simp [Y, hev, h1, Finset.sum_insert hu₀_notMem, add_comm]
    rw [hYsplit, hSsum, hScard_zmod, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hYb : ∑ u ∈ Y, b u.1 = 1 := by
    rw [hsum_eq (fun u : U => b u.1)]
    exact hyt
  have hYne : Y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hY0
    rw [hY0, Finset.sum_empty] at hYb
    exact zero_ne_one hYb
  refine ⟨hYne, hY_even, hYb, fun B hB => ?_⟩
  rw [← natCast_zmod2_eq_zero_iff_even, ← sum_indicatorVec_eq_card_inter, hsum_eq]
  have hrow := congrFun hyM ⟨B, hB⟩
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, traceColumnMatrix_apply,
    mul_comm] using hrow

/-! ### Dual certificate, parity-cut obstruction, and one-step certificate theorem -/

/-- Dual certificate for failure of absorption: core synchronization by disjoint equal-trace
`q`-tuples fails iff there is a linear functional on `QuotConst (ZMod 2) U` vanishing on all
`q`-heavy trace classes and sending `[b_A|_U]` to `1`. -/
theorem dual_certificate_failure_iff [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) :
    ¬ (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U) ↔
      ∃ φ : QuotConst (ZMod 2) U →ₗ[ZMod 2] ZMod 2,
        φ (quotMk (ZMod 2) U (fun u : U => b u.1)) = 1 ∧
        ∀ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B →
          φ (quotMk (ZMod 2) U (indicatorVec (ZMod 2) B)) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [trace_multiplicity_absorption_iff hq hb hUA]
  constructor
  · intro hnot
    rcases Submodule.exists_le_ker_of_notMem hnot with ⟨φ, hφb, hle⟩
    refine ⟨φ, ?_, fun B hB => ?_⟩
    · rcases zmod2_eq_zero_or_one (φ (quotMk (ZMod 2) U (fun u : U => b u.1))) with h0 | h1
      · exact absurd h0 hφb
      · exact h1
    · exact hle (Submodule.subset_span (mem_availableTraceClasses.mpr ⟨B, hB, rfl⟩))
  · rintro ⟨φ, hφb, hφB⟩ hmem
    have hle : Submodule.span (ZMod 2) (availableTraceClasses G q A U) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      intro x hx
      rcases mem_availableTraceClasses.mp hx with ⟨B, hB, rfl⟩
      exact hφB B hB
    have h0 : φ (quotMk (ZMod 2) U (fun u : U => b u.1)) = 0 := hle hmem
    exact one_ne_zero (hφb.symm.trans h0)

/-- Parity-cut form of the dual obstruction: core synchronization by disjoint equal-trace
`q`-tuples fails iff there is a nonempty even subset `Y ⊆ U` meeting `b_A|_U` in odd parity and
every `q`-heavy trace in even parity. -/
theorem parity_cut_obstruction_iff [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) :
    ¬ (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U) ↔
      ∃ Y : Finset U, Y.Nonempty ∧ Even Y.card ∧
        (∑ u ∈ Y, b u.1) = 1 ∧
        ∀ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B → Even (B ∩ Y).card := by
  classical
  rw [dual_certificate_failure_iff hq hb hUA]
  constructor
  · rintro ⟨φ, hφb, hφB⟩
    let ψ : (U → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (quotMk (ZMod 2) U)
    let Y : Finset U := Finset.univ.filter (fun u : U => ψ (indicatorVec (ZMod 2) {u}) = 1)
    have hψ_eq : ∀ f : U → ZMod 2, ψ f = ∑ u ∈ Y, f u := by
      intro f
      have hf : f = ∑ u : U, f u • indicatorVec (ZMod 2) ({u} : Finset U) := by
        ext v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv
          have hv : v ∉ ({u} : Finset U) := by simp [huv.symm]
          simp [hv]
        · intro hv
          exact absurd (Finset.mem_univ v) hv
      conv_lhs => rw [hf]
      rw [map_sum]
      simp only [LinearMap.map_smul, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : U => ψ (indicatorVec (ZMod 2) {u}) = 1)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : U => ¬ ψ (indicatorVec (ZMod 2) {u}) = 1),
          f u * ψ (indicatorVec (ZMod 2) {u}) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases zmod2_eq_zero_or_one (ψ (indicatorVec (ZMod 2) {u})) with h | h
        · rw [h, mul_zero]
        · exact absurd h (Finset.mem_filter.mp hu).2
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2, mul_one]
    have hYeven : Even Y.card := by
      rw [← natCast_zmod2_eq_zero_iff_even]
      have h1 : (Y.card : ZMod 2) = ∑ _u ∈ Y, (1 : ZMod 2) := by simp
      rw [h1, ← hψ_eq (fun _ => 1)]
      change φ (quotMk (ZMod 2) U (fun _ : U => (1 : ZMod 2))) = 0
      rw [quotMk_const, map_zero]
    have hYb : ∑ u ∈ Y, b u.1 = 1 := by
      rw [← hψ_eq (fun u : U => b u.1)]
      exact hφb
    have hYne : Y.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hY0
      rw [hY0, Finset.sum_empty] at hYb
      exact zero_ne_one hYb
    refine ⟨Y, hYne, hYeven, hYb, fun B hB => ?_⟩
    rw [← natCast_zmod2_eq_zero_iff_even, ← sum_indicatorVec_eq_card_inter, ← hψ_eq]
    exact hφB B hB
  · rintro ⟨Y, _, hYeven, hYb, hYorth⟩
    let ψ : (U → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun f => ∑ u ∈ Y, f u
        map_add' := fun f g => by simp [Finset.sum_add_distrib]
        map_smul' := fun c f => by simp [Finset.mul_sum] }
    have hker : constSubmodule (ZMod 2) U ≤ LinearMap.ker ψ := by
      intro f hf
      rw [mem_constSubmodule_iff] at hf
      rcases hf with ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      change ∑ u ∈ Y, f u = 0
      have hconst : ∑ u ∈ Y, f u = (Y.card : ZMod 2) * c := by
        calc
          ∑ u ∈ Y, f u = ∑ _u ∈ Y, c := Finset.sum_congr rfl fun u _ => hc u
          _ = (Y.card : ZMod 2) * c := by simp
      rw [hconst, (natCast_zmod2_eq_zero_iff_even Y.card).mpr hYeven, zero_mul]
    let φ : QuotConst (ZMod 2) U →ₗ[ZMod 2] ZMod 2 := (constSubmodule (ZMod 2) U).liftQ ψ hker
    refine ⟨φ, ?_, fun B hB => ?_⟩
    · exact hYb
    · change ∑ u ∈ Y, indicatorVec (ZMod 2) B u = 0
      rw [sum_indicatorVec_eq_card_inter, natCast_zmod2_eq_zero_iff_even]
      exact hYorth B hB

/-- Exact dichotomy: for a fixed core `U`, either the top-bit defect is absorbed by deleting
disjoint equal-trace `q`-tuples, or there is an even parity cut `Y ⊆ U` invisible to every
`q`-heavy trace and detecting `b_A|_U`, and never both. -/
theorem absorption_xor_parity_cut [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) :
    Xor
      (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U)
      (∃ Y : Finset U, Y.Nonempty ∧ Even Y.card ∧
        (∑ u ∈ Y, b u.1) = 1 ∧
        ∀ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B → Even (B ∩ Y).card) := by
  have hiff := parity_cut_obstruction_iff hq hb hUA
  by_cases h : ∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
      CoreSynchronized G (2 * q) (A \ E) U
  · exact Or.inl ⟨h, fun hY => (hiff.mpr hY) h⟩
  · exact Or.inr ⟨hiff.mp h, h⟩

/-- Certificate theorem for one dyadic absorption step: packages the primal binary combination
certificate, the dual linear-functional failure certificate, and the exact-core all-tail
divisibility criterion. -/
theorem certificate_one_dyadic_step [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) :
    ((∃ ε : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B} → ZMod 2,
        ∑ B : {B : Finset U // q ≤ traceMultiplicity G U (A \ U) B},
          ε B • quotMk (ZMod 2) U (indicatorVec (ZMod 2) B.1) =
          quotMk (ZMod 2) U (fun u : U => b u.1)) ↔
      (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U)) ∧
    (¬ (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U) ↔
      ∃ φ : QuotConst (ZMod 2) U →ₗ[ZMod 2] ZMod 2,
        φ (quotMk (ZMod 2) U (fun u : U => b u.1)) = 1 ∧
        ∀ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B →
          φ (quotMk (ZMod 2) U (indicatorVec (ZMod 2) B)) = 0) ∧
    ((∀ B : Finset U, q ∣ traceMultiplicity G U (A \ U) B) →
      (IsModular G (2 * q) U ↔
        quotMk (ZMod 2) U (fun u : U => b u.1) =
          ∑ B : Finset U,
            (((traceMultiplicity G U (A \ U) B / q : ℕ) : ZMod 2) •
              quotMk (ZMod 2) U (indicatorVec (ZMod 2) B)))) := by
  refine ⟨?_, dual_certificate_failure_iff hq hb hUA,
    fun hdvd => trace_multiplicity_exact_core_iff hq hb hUA hdvd⟩
  rw [trace_multiplicity_absorption_iff hq hb hUA, ← range_available_traces_eq,
    Submodule.mem_span_range_iff_exists_fun]

/-! ### Random and uniform trace-reservoir absorption (`thm:random-reservoir`,
`cor:uniform-random`) -/

/-- Event that the core `U` can be synchronized modulo `2q` inside `G ω` by deleting at most
`|U| - 1` disjoint equal-trace `q`-tuples (at most `q (|U| - 1)` tail vertices) from `A \ U`,
with self-layer completion yielding a `2q`-modular witness. -/
def RandomReservoirGoodEvent {Ω : Type*} [DecidableEq V] (G : Ω → SimpleGraph V) (q : ℕ)
    (A U : Finset V) : Set Ω :=
  {ω : Ω | ∃ E : Finset V, ∃ k : ℕ,
    k ≤ U.card - 1 ∧
    IsDisjointEqualTraceTuplesCard (G ω) q A U E k ∧
    E.card ≤ q * (U.card - 1) ∧
    CoreSynchronized (G ω) (2 * q) (A \ E) U ∧
    (∀ u₀ : U,
      (∀ y ∈ (A \ E) \ U,
        inducedDeg (G ω) (A \ E) y ≡ inducedDeg (G ω) (A \ E) u₀.1 [MOD 2 * q]) →
      IsModular (G ω) (2 * q) (A \ E))}

lemma randomReservoirGoodEvent_def {Ω : Type*} [DecidableEq V] (G : Ω → SimpleGraph V) (q : ℕ)
    (A U : Finset V) :
    RandomReservoirGoodEvent G q A U =
      {ω : Ω | ∃ E : Finset V, ∃ k : ℕ,
        k ≤ U.card - 1 ∧
        IsDisjointEqualTraceTuplesCard (G ω) q A U E k ∧
        E.card ≤ q * (U.card - 1) ∧
        CoreSynchronized (G ω) (2 * q) (A \ E) U ∧
        (∀ u₀ : U,
          (∀ y ∈ (A \ E) \ U,
            inducedDeg (G ω) (A \ E) y ≡ inducedDeg (G ω) (A \ E) u₀.1 [MOD 2 * q]) →
          IsModular (G ω) (2 * q) (A \ E))} := by
  rfl

@[simp]
lemma mem_randomReservoirGoodEvent {Ω : Type*} [DecidableEq V] {G : Ω → SimpleGraph V} {q : ℕ}
    {A U : Finset V} {ω : Ω} :
    ω ∈ RandomReservoirGoodEvent G q A U ↔
      ∃ E : Finset V, ∃ k : ℕ,
        k ≤ U.card - 1 ∧
        IsDisjointEqualTraceTuplesCard (G ω) q A U E k ∧
        E.card ≤ q * (U.card - 1) ∧
        CoreSynchronized (G ω) (2 * q) (A \ E) U ∧
        (∀ u₀ : U,
          (∀ y ∈ (A \ E) \ U,
            inducedDeg (G ω) (A \ E) y ≡ inducedDeg (G ω) (A \ E) u₀.1 [MOD 2 * q]) →
          IsModular (G ω) (2 * q) (A \ E)) := by
  rfl

/-- Random trace-reservoir absorption: if the tail traces from `A \ U` on `U` are mutually
independent and hit each of `|U| - 1` spanning traces `B_i` with probability at least `p`, where
`2q ≤ |A \ U| · p` (which automatically implies `p > 0` since `q > 0`), then with probability at
least `1 - (|U| - 1) exp(-|A \ U| · p / 8)` the core `U` can be synchronized modulo `2q` by
deleting at most `q (|U| - 1)` tail vertices (and self-layer completion produces a `2q`-modular
witness). -/
theorem random_trace_reservoir_absorption [DecidableEq V]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {A U : Finset V} [MeasurableSpace (Finset U)] [DiscreteMeasurableSpace (Finset U)]
    {q : ℕ} (hq : 0 < q) (hUA : U ⊆ A) (hU : 1 ≤ U.card)
    {p : ℝ}
    (G : Ω → SimpleGraph V) (hmod : ∀ ω, IsModular (G ω) q A)
    (B : Fin (U.card - 1) → Finset U)
    (hspan : Submodule.span (ZMod 2)
      (Set.range (fun i => quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)))) = ⊤)
    (hmeas : ∀ x : (A \ U : Finset V), Measurable (fun ω => traceOn (G ω) U x.1))
    (hindep : ProbabilityTheory.iIndepFun
      (fun (x : (A \ U : Finset V)) (ω : Ω) => traceOn (G ω) U x.1) P)
    (hprob : ∀ (x : (A \ U : Finset V)) (i : Fin (U.card - 1)),
      p ≤ P.real {ω | traceOn (G ω) U x.1 = B i})
    (hNp : 2 * (q : ℝ) ≤ ((A \ U).card : ℝ) * p) :
    1 - ((U.card - 1 : ℕ) : ℝ) * Real.exp (-(((A \ U).card : ℝ) * p) / 8) ≤
      P.real (RandomReservoirGoodEvent G q A U) := by
  classical
  let BasisHeavy : Set Ω :=
    {ω : Ω | ∀ i : Fin (U.card - 1), q ≤ traceMultiplicity (G ω) U (A \ U) (B i)}
  let Bad : Fin (U.card - 1) → Set Ω :=
    fun i => {ω : Ω | traceMultiplicity (G ω) U (A \ U) (B i) < q}
  have hsub : BasisHeavy ⊆ RandomReservoirGoodEvent G q A U := by
    intro ω hω
    have hspan_ω : Submodule.span (ZMod 2) (availableTraceClasses (G ω) q A U) = ⊤ := by
      rw [eq_top_iff, ← hspan]
      refine Submodule.span_mono ?_
      rintro x ⟨i, rfl⟩
      exact mem_availableTraceClasses.mpr ⟨B i, hω i, rfl⟩
    rcases rank_rich_reservoir_absorption hq (hmod ω) (Finset.card_pos.mp (by omega)) hUA
        hspan_ω with ⟨E, k, hk, hEk, hEcard, hcore⟩
    exact ⟨E, k, hk, hEk, hEcard, hcore,
      fun u₀ hself => rank_rich_reservoir_self_layer hUA hEk hcore u₀.2 hself⟩
  have hmono : P.real BasisHeavy ≤ P.real (RandomReservoirGoodEvent G q A U) :=
    MeasureTheory.measureReal_mono hsub
  have hbad_bound : ∀ i : Fin (U.card - 1),
      MeasurableSet (Bad i) ∧ P.real (Bad i) ≤ Real.exp (-(((A \ U).card : ℝ) * p) / 8) := by
    intro i
    let ind : Finset U → ℝ := fun C => if C = B i then 1 else 0
    let X : (A \ U : Finset V) → Ω → ℝ := fun x ω => ind (traceOn (G ω) U x.1)
    have hX_meas : ∀ x : (A \ U : Finset V), Measurable (X x) :=
      fun x => (Measurable.of_discrete (f := ind)).comp (hmeas x)
    have hX_indep : ProbabilityTheory.iIndepFun X P :=
      hindep.comp (fun _ => ind) (fun _ => Measurable.of_discrete)
    have hX_01 : ∀ x ∈ (Finset.univ : Finset (A \ U : Finset V)),
        ∀ᵐ ω ∂P, X x ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro x _
      refine Filter.Eventually.of_forall fun ω => ?_
      dsimp only [X, ind]
      split_ifs <;> norm_num
    have hsum_eq : ∀ ω : Ω,
        ∑ x : (A \ U : Finset V), X x ω = (traceMultiplicity (G ω) U (A \ U) (B i) : ℝ) := by
      intro ω
      rw [traceMultiplicity_eq_card_filter, Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_attach (A \ U)
        (fun x => ((if traceOn (G ω) U x = B i then 1 else 0 : ℕ) : ℝ))]
      change ∑ x : (A \ U : Finset V), X x ω =
        ∑ x : (A \ U : Finset V), ((if traceOn (G ω) U x.1 = B i then 1 else 0 : ℕ) : ℝ)
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [X, ind]
      split_ifs <;> simp
    have hbad_meas : MeasurableSet (Bad i) := by
      have hEq : Bad i = {ω : Ω | ∑ x : (A \ U : Finset V), X x ω < (q : ℝ)} := by
        ext ω
        simp only [Bad, Set.mem_ofPred_eq, hsum_eq ω, Nat.cast_lt]
      rw [hEq]
      exact measurableSet_lt (Finset.measurable_sum Finset.univ fun x _ => hX_meas x)
        measurable_const
    have hint_eq : ∀ x : (A \ U : Finset V),
        ∫ ω, X x ω ∂P = P.real {ω | traceOn (G ω) U x.1 = B i} := by
      intro x
      have hX_ind : X x = Set.indicator {ω | traceOn (G ω) U x.1 = B i} 1 := by
        ext ω
        simp [X, ind, Set.indicator]
      have hset_meas : MeasurableSet {ω | traceOn (G ω) U x.1 = B i} :=
        hmeas x (MeasurableSet.of_discrete (s := {B i}))
      rw [hX_ind, MeasureTheory.integral_indicator_one hset_meas]
    have hmean_ge : ((A \ U).card : ℝ) * p ≤
        ∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)), ∫ ω, X x ω ∂P := by
      calc
        ((A \ U).card : ℝ) * p
            = ∑ _x ∈ (Finset.univ : Finset (A \ U : Finset V)), p := by simp
        _ ≤ ∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)),
              P.real {ω | traceOn (G ω) U x.1 = B i} :=
            Finset.sum_le_sum fun x _ => hprob x i
        _ = ∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)), ∫ ω, X x ω ∂P :=
            Finset.sum_congr rfl fun x _ => (hint_eq x).symm
    have hbad_sub : Bad i ⊆
        {ω : Ω | ∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)), X x ω ≤
          (1 - (1 / 2 : ℝ)) *
            (∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)), ∫ ω, X x ω ∂P)} := by
      intro ω hω
      simp only [Bad, Set.mem_ofPred_eq] at hω ⊢
      rw [hsum_eq ω]
      have hlt : (traceMultiplicity (G ω) U (A \ U) (B i) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast le_of_lt hω
      linarith
    have hchernoff := hX_indep.measureReal_sum_le_one_sub_mul_le_exp
      (s := Finset.univ) (δ := (1 / 2 : ℝ))
      (fun x _ => (hX_meas x).aemeasurable) hX_01 (by norm_num)
    refine ⟨hbad_meas, ?_⟩
    calc
      P.real (Bad i)
          ≤ P.real {ω : Ω | ∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)), X x ω ≤
              (1 - (1 / 2 : ℝ)) *
                (∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)), ∫ ω, X x ω ∂P)} :=
            MeasureTheory.measureReal_mono hbad_sub
      _ ≤ Real.exp
            (-(∑ x ∈ (Finset.univ : Finset (A \ U : Finset V)), ∫ ω, X x ω ∂P) *
              (1 / 2 : ℝ) ^ 2 / 2) := hchernoff
      _ ≤ Real.exp (-(((A \ U).card : ℝ) * p) / 8) := by
            refine Real.exp_le_exp.mpr ?_
            linarith
  have hcompl_eq : BasisHeavyᶜ =
      ⋃ i ∈ (Finset.univ : Finset (Fin (U.card - 1))), Bad i := by
    ext ω
    simp [BasisHeavy, Bad]
  have hcompl_meas : MeasurableSet BasisHeavyᶜ := by
    rw [hcompl_eq]
    exact Finset.measurableSet_biUnion Finset.univ fun i _ => (hbad_bound i).1
  have hheavy_meas : MeasurableSet BasisHeavy := by
    simpa using hcompl_meas.compl
  have hcompl_le : P.real BasisHeavyᶜ ≤
      ((U.card - 1 : ℕ) : ℝ) * Real.exp (-(((A \ U).card : ℝ) * p) / 8) := by
    rw [hcompl_eq]
    calc
      P.real (⋃ i ∈ (Finset.univ : Finset (Fin (U.card - 1))), Bad i)
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin (U.card - 1))), P.real (Bad i) :=
            MeasureTheory.measureReal_biUnion_finset_le Finset.univ Bad
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (U.card - 1))),
            Real.exp (-(((A \ U).card : ℝ) * p) / 8) :=
            Finset.sum_le_sum fun i _ => (hbad_bound i).2
      _ = ((U.card - 1 : ℕ) : ℝ) * Real.exp (-(((A \ U).card : ℝ) * p) / 8) := by
            simp
  have hprob_compl : P.real BasisHeavyᶜ = 1 - P.real BasisHeavy := by
    rw [MeasureTheory.probReal_compl_eq_one_sub hheavy_meas]
  linarith

/-- Uniform random trace reservoir: if `|U| ≥ 2` and the tail traces from `A \ U` on `U` are
independent and uniformly distributed over all subsets of `U`, then for every `δ > 0` (in
particular `0 < δ < 1`), whenever
`|A \ U| ≥ max (2^(|U| + 1) q) (8 · 2^|U| log ((|U| - 1) / δ))`, the good core-synchronization
and self-layer completion event holds with probability at least `1 - δ`. -/
theorem uniform_random_trace_reservoir [DecidableEq V]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {A U : Finset V} [MeasurableSpace (Finset U)] [DiscreteMeasurableSpace (Finset U)]
    {q : ℕ} (hq : 0 < q) (hUA : U ⊆ A) (hU : 2 ≤ U.card)
    {δ : ℝ} (hδ0 : 0 < δ)
    (G : Ω → SimpleGraph V) (hmod : ∀ ω, IsModular (G ω) q A)
    (hmeas : ∀ x : (A \ U : Finset V), Measurable (fun ω => traceOn (G ω) U x.1))
    (hindep : ProbabilityTheory.iIndepFun
      (fun (x : (A \ U : Finset V)) (ω : Ω) => traceOn (G ω) U x.1) P)
    (hunif : ∀ (x : (A \ U : Finset V)) (B : Finset U),
      P.real {ω | traceOn (G ω) U x.1 = B} = ((2 ^ U.card : ℕ) : ℝ)⁻¹)
    (hN : max ((2 ^ (U.card + 1) : ℝ) * (q : ℝ))
        (8 * (2 ^ U.card : ℝ) * Real.log (((U.card - 1 : ℕ) : ℝ) / δ)) ≤
      ((A \ U).card : ℝ)) :
    1 - δ ≤ P.real (RandomReservoirGoodEvent G q A U) := by
  classical
  rcases Finset.card_pos.mp (by omega : 0 < U.card) with ⟨u₀val, hu₀val⟩
  let u₀ : U := ⟨u₀val, hu₀val⟩
  have hcard_sub : Fintype.card {u : U // u ≠ u₀} = U.card - 1 := by
    have h1 : Fintype.card {u : U // u ≠ u₀} = (Finset.univ.erase u₀).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext u
      simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_coe]
  let e : Fin (U.card - 1) ≃ {u : U // u ≠ u₀} :=
    (Fintype.equivFinOfCardEq hcard_sub).symm
  let B : Fin (U.card - 1) → Finset U := fun i => {(e i).1}
  have hspan : Submodule.span (ZMod 2)
      (Set.range (fun i => quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let v : {u : U // u ≠ u₀} → ZMod 2 := coordEquiv u₀ x
    have hx : x = ∑ i : Fin (U.card - 1),
        v (e i) • quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) := by
      apply (coordEquiv u₀).injective
      ext u
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, coordEquiv_quotMk, B]
      rw [Finset.sum_eq_single (e.symm u)]
      · have hne : u₀ ∉ ({(e (e.symm u)).1} : Finset U) := by
          simp [u.2.symm]
        have hmem : u.1 ∈ ({(e (e.symm u)).1} : Finset U) := by simp
        rw [indicatorVec_of_mem (ZMod 2) hmem, indicatorVec_of_notMem (ZMod 2) hne, add_zero,
          mul_one, e.apply_symm_apply u]
      · intro i _ hi
        have hne1 : u.1 ∉ ({(e i).1} : Finset U) := by
          simp only [Finset.mem_singleton]
          intro heq
          exact hi (e.eq_symm_apply.mpr (Subtype.ext heq.symm))
        have hne2 : u₀ ∉ ({(e i).1} : Finset U) := by
          simp [(e i).2.symm]
        rw [indicatorVec_of_notMem (ZMod 2) hne1, indicatorVec_of_notMem (ZMod 2) hne2,
          add_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ (e.symm u)) h
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let p : ℝ := ((2 ^ U.card : ℕ) : ℝ)⁻¹
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ U.card := by positivity
  have hp_eq : p = ((2 : ℝ) ^ U.card)⁻¹ := by
    dsimp only [p]
    norm_cast
  have hNp : 2 * (q : ℝ) ≤ ((A \ U).card : ℝ) * p := by
    have h1 : (2 ^ (U.card + 1) : ℝ) * (q : ℝ) ≤ ((A \ U).card : ℝ) :=
      le_trans (le_max_left _ _) hN
    have h2 : (2 ^ (U.card + 1) : ℝ) = 2 * (2 : ℝ) ^ U.card := by ring
    rw [hp_eq]
    have hmul : 2 * (q : ℝ) * (2 : ℝ) ^ U.card ≤ ((A \ U).card : ℝ) := by
      rw [h2] at h1
      linarith
    exact (le_mul_inv_iff₀ h2pow_pos).mpr hmul
  have hbase := random_trace_reservoir_absorption hq hUA (by omega : 1 ≤ U.card)
    G hmod B hspan hmeas hindep (fun x i => le_of_eq (hunif x (B i)).symm) hNp
  have hm1_pos : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < U.card - 1)
  have hexp_le : ((U.card - 1 : ℕ) : ℝ) * Real.exp (-(((A \ U).card : ℝ) * p) / 8) ≤ δ := by
    have h1 : 8 * (2 ^ U.card : ℝ) * Real.log (((U.card - 1 : ℕ) : ℝ) / δ) ≤
        ((A \ U).card : ℝ) := le_trans (le_max_right _ _) hN
    have h8pos : (0 : ℝ) < 8 * (2 : ℝ) ^ U.card := by positivity
    have hlog_le : Real.log (((U.card - 1 : ℕ) : ℝ) / δ) ≤ (((A \ U).card : ℝ) * p) / 8 := by
      rw [hp_eq]
      have hdiv : Real.log (((U.card - 1 : ℕ) : ℝ) / δ) ≤
          ((A \ U).card : ℝ) / (8 * (2 : ℝ) ^ U.card) :=
        (le_div_iff₀' h8pos).mpr h1
      have halg : ((A \ U).card : ℝ) / (8 * (2 : ℝ) ^ U.card) =
          (((A \ U).card : ℝ) * ((2 : ℝ) ^ U.card)⁻¹) / 8 := by
        field_simp [h2pow_pos.ne']
      rwa [halg] at hdiv
    have hneg_le : -(((A \ U).card : ℝ) * p) / 8 ≤ Real.log (δ / ((U.card - 1 : ℕ) : ℝ)) := by
      have hlog_inv : Real.log (δ / ((U.card - 1 : ℕ) : ℝ)) =
          -Real.log (((U.card - 1 : ℕ) : ℝ) / δ) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      linarith
    have hexp := Real.exp_le_exp.mpr hneg_le
    rw [Real.exp_log (div_pos hδ0 hm1_pos)] at hexp
    calc
      ((U.card - 1 : ℕ) : ℝ) * Real.exp (-(((A \ U).card : ℝ) * p) / 8)
          ≤ ((U.card - 1 : ℕ) : ℝ) * (δ / ((U.card - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt hm1_pos)
      _ = δ := mul_div_cancel₀ δ hm1_pos.ne'
  linarith

end

end Papers.arxiv_2604_23882
