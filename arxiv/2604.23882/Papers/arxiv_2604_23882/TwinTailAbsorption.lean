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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Twin-Tail Absorption, Rank-Rich Reservoirs, and Pair-Trace Connectivity

This module formalizes the first part of Section 8 of Ramos, Hulak, and de Queiroz,
*Pair-Trace Absorption Certificates for Regular Induced Subgraphs* (`arXiv:2604.23882`), under
standard Lean axioms:

- `availableTraceClasses`: available `q`-heavy trace classes `{[1_B] : n_B ≥ q}` in
  `QuotConst (ZMod 2) U`.
- Complete core-correction criterion (`thm:core-correction`): `complete_core_correction_iff`,
  `exists_core_correction_iff_mem_span`, and `all_blocks_core_correction_iff`.
- `q`-fold twin-tail absorption (`thm:twin-tail`) and the first-bit twin-pair specialization
  (`cor:first-bit-pair`): `qFold_twin_tail_absorption`, `first_bit_twin_pair`.
- Span certificate for one dyadic lift (`cor:span-certificate`) and self-layer completion
  (`cor:self-layer`): `span_certificate_core_correction`, `span_certificate_full_witness`,
  `span_certificate_exact_core`, `isModular_iff_self_layer_of_coreSynchronized`, and
  `self_layer_completion_iff`.
- Trace-multiplicity form of twin-block absorption (`thm:trace-multiplicity`):
  `trace_multiplicity_absorption_iff` and `trace_multiplicity_exact_core_iff`.
- Rank-rich reservoir absorption (`thm:rank-rich`): `finrank_quotConst`,
  `rank_rich_reservoir_absorption`, and `rank_rich_reservoir_self_layer`.
- Connected and complete pair-trace reservoirs (`thm:pair-trace-connected`,
  `cor:complete-pair-trace`, `ex:pair-trace-path`): `pairTraceGraph`,
  `connected_pair_trace_span`, `connected_pair_trace_absorption`,
  `complete_pair_trace_absorption`, and `example_pair_trace_path`.
-/

namespace Papers.arxiv_2604_23882

public section

variable {V : Type*}

/-! ### Available trace classes and pair-trace graph -/

/-- The set of quotient classes of `q`-heavy traces `{[1_B] : n_B ≥ q}` from `A \ U` on `U`. -/
def availableTraceClasses [DecidableEq V] (G : SimpleGraph V) (q : ℕ) (A U : Finset V) :
    Set (QuotConst (ZMod 2) U) :=
  {x | ∃ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B ∧
    x = quotMk (ZMod 2) U (indicatorVec (ZMod 2) B)}

lemma availableTraceClasses_def [DecidableEq V] (G : SimpleGraph V) (q : ℕ) (A U : Finset V) :
    availableTraceClasses G q A U =
      {x | ∃ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B ∧
        x = quotMk (ZMod 2) U (indicatorVec (ZMod 2) B)} := by
  rfl

@[simp]
lemma mem_availableTraceClasses [DecidableEq V] {G : SimpleGraph V} {q : ℕ} {A U : Finset V}
    {x : QuotConst (ZMod 2) U} :
    x ∈ availableTraceClasses G q A U ↔
      ∃ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B ∧
        x = quotMk (ZMod 2) U (indicatorVec (ZMod 2) B) := by
  rfl

/-- The `q`-heavy pair-trace graph on `U`, where distinct `x, y ∈ U` are adjacent iff the pair
trace `{x, y}` has multiplicity at least `q` in `A \ U`. -/
def pairTraceGraph [DecidableEq V] (G : SimpleGraph V) (q : ℕ) (A U : Finset V) :
    SimpleGraph U where
  Adj x y := x ≠ y ∧ q ≤ traceMultiplicity G U (A \ U) {x, y}
  symm := ⟨fun _ _ ⟨hne, hmul⟩ => ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pairTraceGraph_def [DecidableEq V] (G : SimpleGraph V) (q : ℕ) (A U : Finset V) :
    (pairTraceGraph G q A U).Adj =
      fun x y => x ≠ y ∧ q ≤ traceMultiplicity G U (A \ U) {x, y} := by
  rfl

@[simp]
lemma pairTraceGraph_adj [DecidableEq V] {G : SimpleGraph V} {q : ℕ} {A U : Finset V}
    {x y : U} :
    (pairTraceGraph G q A U).Adj x y ↔ x ≠ y ∧ q ≤ traceMultiplicity G U (A \ U) {x, y} := by
  rfl

/-! ### Private algebraic and modular helpers -/

private lemma isRegularInduced_of_isModular_of_card_le {G : SimpleGraph V} {q : ℕ} {U : Finset V}
    (hmod : IsModular G q U) (hcard : U.card ≤ q) : IsRegularInduced G U := by
  by_cases hU : U.Nonempty
  · rcases hU with ⟨u₀, hu₀⟩
    rw [isRegularInduced_iff]
    refine ⟨inducedDeg G U u₀, fun u hu => ?_⟩
    have hcongr : inducedDeg G U u ≡ inducedDeg G U u₀ [MOD q] :=
      (isModular_iff G q U).mp hmod u hu u₀ hu₀
    have hlt1 : inducedDeg G U u < q := lt_of_lt_of_le (inducedDeg_lt_card G hu) hcard
    have hlt2 : inducedDeg G U u₀ < q := lt_of_lt_of_le (inducedDeg_lt_card G hu₀) hcard
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcongr
    exact hcongr
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    exact isRegularInduced_empty G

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

private lemma mem_span_zmod2_iff_exists_finset_sum {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {S : Set M} {x : M} :
    x ∈ Submodule.span (ZMod 2) S ↔
      ∃ T : Finset M, (T : Set M) ⊆ S ∧ x = ∑ y ∈ T, y := by
  classical
  constructor
  · intro hx
    rw [Submodule.mem_span_set] at hx
    rcases hx with ⟨c, hcS, hsum⟩
    refine ⟨c.support, fun y hy => hcS (Finset.mem_coe.mp hy), ?_⟩
    rw [← hsum, Finsupp.sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hne : c y ≠ 0 := Finsupp.mem_support_iff.mp hy
    rcases zmod2_eq_zero_or_one (c y) with h0 | h1
    · exact absurd h0 hne
    · rw [h1, one_smul]
  · rintro ⟨T, hTS, rfl⟩
    exact Submodule.sum_mem _ fun y hy => Submodule.subset_span (hTS hy)

private lemma mem_span_range_zmod2_iff_exists_finset_sum {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {ι : Type*} [Finite ι] {f : ι → M} {x : M} :
    x ∈ Submodule.span (ZMod 2) (Set.range f) ↔ ∃ I : Finset ι, x = ∑ i ∈ I, f i := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    refine ⟨Finset.univ.filter (fun i => c i = 1), ?_⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => c i = 1)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ c i = 1), c i • f i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : c i ≠ 1 := (Finset.mem_filter.mp hi).2
      rcases zmod2_eq_zero_or_one (c i) with hci | hci
      · rw [hci, zero_smul]
      · exact absurd hci hne
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_smul]
  · rintro ⟨I, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩

private lemma coreSynchronized_iff_quotMk_eq [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U E : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) (hEA : E ⊆ A)
    {f : U → ℕ} (hf : ∀ u : U, tailCount G E u.1 = q * f u) :
    CoreSynchronized G (2 * q) (A \ E) U ↔
      quotMk (ZMod 2) U (fun u : U => b u.1) =
        quotMk (ZMod 2) U (fun u : U => (f u : ZMod 2)) := by
  rw [isTopBitLabel_def] at hb
  have hrel : ∀ u : U,
      (inducedDeg G (A \ E) u.1 : ℤ) ≡
        (d : ℤ) + (q : ℤ) * (((b u.1).val : ℤ) - (f u : ℤ)) [ZMOD (2 * q : ℤ)] := by
    intro u
    have hadd : inducedDeg G (A \ E) u.1 + tailCount G (A \ (A \ E)) u.1 =
        inducedDeg G A u.1 := inducedDeg_add_tailCount G Finset.sdiff_subset u.1
    rw [Finset.sdiff_sdiff_eq_self hEA, hf u] at hadd
    have hA : (inducedDeg G A u.1 : ℤ) ≡
        (d : ℤ) + (q : ℤ) * ((b u.1).val : ℤ) [ZMOD (2 * q : ℤ)] := by
      exact_mod_cast hb u.1 (hUA u.2)
    have hW : (inducedDeg G (A \ E) u.1 : ℤ) =
        (inducedDeg G A u.1 : ℤ) - (q : ℤ) * (f u : ℤ) := by
      omega
    rw [hW]
    have hsub := hA.sub_right ((q : ℤ) * (f u : ℤ))
    have hring : (d : ℤ) + (q : ℤ) * ((b u.1).val : ℤ) - (q : ℤ) * (f u : ℤ) =
        (d : ℤ) + (q : ℤ) * (((b u.1).val : ℤ) - (f u : ℤ)) := by ring
    rwa [hring] at hsub
  have hpair : ∀ u v : U,
      inducedDeg G (A \ E) u.1 ≡ inducedDeg G (A \ E) v.1 [MOD 2 * q] ↔
        b u.1 - (f u : ZMod 2) = b v.1 - (f v : ZMod 2) := by
    intro u v
    have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    calc
      inducedDeg G (A \ E) u.1 ≡ inducedDeg G (A \ E) v.1 [MOD 2 * q]
          ↔ (inducedDeg G (A \ E) u.1 : ℤ) ≡
              (inducedDeg G (A \ E) v.1 : ℤ) [ZMOD (2 * q : ℤ)] := by
            exact_mod_cast Iff.rfl
      _ ↔ (d : ℤ) + (q : ℤ) * (((b u.1).val : ℤ) - (f u : ℤ)) ≡
            (d : ℤ) + (q : ℤ) * (((b v.1).val : ℤ) - (f v : ℤ)) [ZMOD (2 * q : ℤ)] := by
          constructor
          · intro h
            exact ((hrel u).symm.trans h).trans (hrel v)
          · intro h
            exact ((hrel u).trans h).trans (hrel v).symm
      _ ↔ (2 * q : ℤ) ∣
            (q : ℤ) * ((((b v.1).val : ℤ) - (f v : ℤ)) - (((b u.1).val : ℤ) - (f u : ℤ))) := by
          rw [Int.modEq_iff_dvd]
          have hdiff :
              ((d : ℤ) + (q : ℤ) * (((b v.1).val : ℤ) - (f v : ℤ))) -
                ((d : ℤ) + (q : ℤ) * (((b u.1).val : ℤ) - (f u : ℤ))) =
              (q : ℤ) * ((((b v.1).val : ℤ) - (f v : ℤ)) -
                (((b u.1).val : ℤ) - (f u : ℤ))) := by ring
          rw [hdiff]
      _ ↔ ((2 : ℕ) : ℤ) ∣
            ((((b v.1).val : ℤ) - (f v : ℤ)) - (((b u.1).val : ℤ) - (f u : ℤ))) := by
          rw [mul_comm (2 : ℤ) (q : ℤ), mul_dvd_mul_iff_left hq0]
          rfl
      _ ↔ (((((b v.1).val : ℤ) - (f v : ℤ)) - (((b u.1).val : ℤ) - (f u : ℤ)) : ℤ) : ZMod 2) =
            0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm
      _ ↔ b u.1 - (f u : ZMod 2) = b v.1 - (f v : ZMod 2) := by
          push_cast
          simp [sub_eq_zero, eq_comm]
  rw [coreSynchronized_def, quotMk_eq_iff]
  constructor
  · intro hcore
    by_cases hU : U.Nonempty
    · rcases hU with ⟨u₀, hu₀⟩
      refine ⟨b u₀ - (f ⟨u₀, hu₀⟩ : ZMod 2), fun u => ?_⟩
      exact (hpair u ⟨u₀, hu₀⟩).mp (hcore u.1 u.2 u₀ hu₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      refine ⟨0, fun ⟨x, hx⟩ => ?_⟩
      rw [hU] at hx
      exact absurd hx (Finset.notMem_empty _)
  · rintro ⟨c, hc⟩ u hu v hv
    exact (hpair ⟨u, hu⟩ ⟨v, hv⟩).mpr ((hc ⟨u, hu⟩).trans (hc ⟨v, hv⟩).symm)

private lemma filter_card_eq_sum_indicatorVec {ι : Type*} {U : Type*}
    (I : Finset ι) (B : ι → Finset U) (u : U) [DecidablePred (fun i => u ∈ B i)] :
    ((I.filter (fun i => u ∈ B i)).card : ZMod 2) =
      ∑ i ∈ I, indicatorVec (ZMod 2) (B i) u := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hu : u ∈ B i <;> simp [hu]

private lemma exists_disjointEqualTraceTuplesCard_of_trace_finset [DecidableEq V]
    {G : SimpleGraph V} {q d : ℕ} (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) (T : Finset (Finset U))
    (hT : ∀ B ∈ T, q ≤ traceMultiplicity G U (A \ U) B)
    (heq : quotMk (ZMod 2) U (fun u : U => b u.1) =
      ∑ B ∈ T, quotMk (ZMod 2) U (indicatorVec (ZMod 2) B)) :
    ∃ E : Finset V,
      IsDisjointEqualTraceTuplesCard G q A U E T.card ∧
      CoreSynchronized G (2 * q) (A \ E) U := by
  classical
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let B : Fin T.card → Finset U := fun i => (e i).1
  have hPex : ∀ i : Fin T.card,
      ∃ P : Finset V, P ⊆ (A \ U).filter (fun x => traceOn G U x = B i) ∧ P.card = q := by
    intro i
    have hmul : q ≤ traceMultiplicity G U (A \ U) (B i) := hT (B i) (e i).2
    rw [traceMultiplicity_eq_card_filter] at hmul
    exact Finset.exists_subset_card_eq hmul
  choose P hPsub hPcard using hPex
  have hdisj : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hti : traceOn G U x = B i := (Finset.mem_filter.mp (hPsub i hxi)).2
    have htj : traceOn G U x = B j := (Finset.mem_filter.mp (hPsub j hxj)).2
    have hBeq : B i = B j := hti.symm.trans htj
    exact hij (e.injective (Subtype.ext hBeq))
  let E : Finset V := Finset.univ.biUnion P
  have hEsub : E ⊆ A \ U := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact (Finset.mem_filter.mp (hPsub i hxi)).1
  have htrace : ∀ i, ∀ x ∈ P i, traceOn G U x = B i :=
    fun i x hx => (Finset.mem_filter.mp (hPsub i hx)).2
  refine ⟨E, (isDisjointEqualTraceTuplesCard_iff G q A U E T.card).mpr
    ⟨P, B, hdisj, rfl, hEsub, hPcard, htrace⟩, ?_⟩
  have hEA : E ⊆ A := hEsub.trans Finset.sdiff_subset
  have htail : ∀ u : U,
      tailCount G E u.1 = q * (Finset.univ.filter (fun i : Fin T.card => u ∈ B i)).card :=
    isDisjointEqualTraceTuplesCard_tailCount hdisj rfl hPcard htrace
  rw [coreSynchronized_iff_quotMk_eq hq hb hUA hEA htail]
  have hvec : (fun u : U => ((Finset.univ.filter (fun i : Fin T.card => u ∈ B i)).card : ZMod 2)) =
      ∑ i : Fin T.card, indicatorVec (ZMod 2) (B i) := by
    ext u
    rw [filter_card_eq_sum_indicatorVec, Finset.sum_apply]
  rw [hvec, map_sum, heq]
  have hsum :
      ∑ i : Fin T.card, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (e i).1) =
        ∑ t : T, quotMk (ZMod 2) U (indicatorVec (ZMod 2) t.1) :=
    Equiv.sum_comp e (fun t : T => quotMk (ZMod 2) U (indicatorVec (ZMod 2) t.1))
  rw [hsum]
  exact (Finset.sum_attach T (fun B => quotMk (ZMod 2) U (indicatorVec (ZMod 2) B))).symm

/-! ### Complete core-correction criterion (`thm:core-correction`) -/

/-- Complete core-correction criterion for a subcollection `I` of `q`-fold twin blocks:
the core `U` is synchronized modulo `2q` inside `A \ ⋃_{i ∈ I} P_i` iff `[b_A|_U]` equals
the sum of the block trace classes `[1_{B_i}]` over `i ∈ I`. -/
theorem complete_core_correction_iff [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B) (I : Finset ι) :
    CoreSynchronized G (2 * q) (A \ I.biUnion P) U ↔
      quotMk (ZMod 2) U (fun u : U => b u.1) =
        ∑ i ∈ I, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) := by
  classical
  have hEA : I.biUnion P ⊆ A := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact (Finset.mem_sdiff.mp (hP.subset_sdiff i hxi)).1
  rw [coreSynchronized_iff_quotMk_eq hq hb hUA hEA (hP.tailCount_biUnion I)]
  have hvec : (fun u : U => ((I.filter (fun i => u ∈ B i)).card : ZMod 2)) =
      ∑ i ∈ I, indicatorVec (ZMod 2) (B i) := by
    ext u
    rw [filter_card_eq_sum_indicatorVec, Finset.sum_apply]
  rw [hvec, map_sum]

/-- Some subcollection of `q`-fold twin blocks synchronizes the core `U` modulo `2q` iff the
top-bit defect class `[b_A|_U]` lies in the span of the block trace classes `[1_{B_i}]`. -/
theorem exists_core_correction_iff_mem_span [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B) :
    (∃ I : Finset ι, CoreSynchronized G (2 * q) (A \ I.biUnion P) U) ↔
      quotMk (ZMod 2) U (fun u : U => b u.1) ∈
        Submodule.span (ZMod 2)
          (Set.range (fun i => quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)))) := by
  rw [mem_span_range_zmod2_iff_exists_finset_sum]
  exact exists_congr fun I => complete_core_correction_iff hq hb hUA hP I

/-- Deleting all blocks of a `q`-fold twin tail leaves `U` `2q`-modular iff `[b_A|_U]` equals
the sum of all block trace classes `[1_{B_i}]`. -/
theorem all_blocks_core_correction_iff [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B) :
    IsModular G (2 * q) U ↔
      quotMk (ZMod 2) U (fun u : U => b u.1) =
        ∑ i : ι, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) := by
  have hW : A \ Finset.univ.biUnion P = U := by
    rw [hP.biUnion_eq, Finset.sdiff_sdiff_eq_self hUA]
  have hiff := complete_core_correction_iff hq hb hUA hP Finset.univ
  rw [hW, coreSynchronized_self_iff] at hiff
  exact hiff

/-! ### `q`-fold twin-tail absorption (`thm:twin-tail`, `cor:first-bit-pair`) -/

/-- If the top-bit defect class on `U` equals the sum of all block trace classes of a `q`-fold
twin tail, then `U` is `2q`-modular, and in particular induces a regular subgraph whenever
`|U| ≤ 2q`. -/
theorem qFold_twin_tail_absorption [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B)
    (heq : quotMk (ZMod 2) U (fun u : U => b u.1) =
      ∑ i : ι, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i))) :
    IsModular G (2 * q) U ∧ (U.card ≤ 2 * q → IsRegularInduced G U) := by
  have hmod : IsModular G (2 * q) U := (all_blocks_core_correction_iff hq hb hUA hP).mpr heq
  exact ⟨hmod, isRegularInduced_of_isModular_of_card_le hmod⟩

/-- First-bit twin-pair specialization: a `2`-fold twin tail whose pair trace classes sum to
`[b_A|_U]` lifts a `2`-modular witness to a `4`-modular core `U`. -/
theorem first_bit_twin_pair [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G 2 A d b) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G 2 A U P B)
    (heq : quotMk (ZMod 2) U (fun u : U => b u.1) =
      ∑ i : ι, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i))) :
    IsModular G 4 U :=
  (qFold_twin_tail_absorption (by decide : 0 < 2) hb hUA hP heq).1

/-! ### Self-layer completion and span certificates (`cor:span-certificate`, `cor:self-layer`) -/

/-- General self-layer completion criterion: for any `U ⊆ W` with `U` synchronized modulo `m`
inside `G[W]` and `u₀ ∈ U`, the whole set `W` is `m`-modular iff every vertex in `W \ U` has
degree congruent modulo `m` to that of `u₀`. -/
theorem isModular_iff_self_layer_of_coreSynchronized [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {W U : Finset V} (hUW : U ⊆ W) (hcore : CoreSynchronized G m W U)
    {u₀ : V} (hu₀ : u₀ ∈ U) :
    IsModular G m W ↔
      ∀ y ∈ W \ U, inducedDeg G W y ≡ inducedDeg G W u₀ [MOD m] := by
  rw [isModular_iff]
  rw [coreSynchronized_def] at hcore
  constructor
  · intro hmod y hy
    exact hmod y (Finset.mem_sdiff.mp hy).1 u₀ (hUW hu₀)
  · intro hself x hx y hy
    have hto : ∀ z ∈ W, inducedDeg G W z ≡ inducedDeg G W u₀ [MOD m] := by
      intro z hz
      by_cases hzU : z ∈ U
      · exact hcore z hzU u₀ hu₀
      · exact hself z (Finset.mem_sdiff.mpr ⟨hz, hzU⟩)
    exact (hto x hx).trans (hto y hy).symm

/-- Residue-form self-layer completion criterion without assuming `U` is nonempty: for `U ⊆ W`,
`W` is `m`-modular iff there is a single residue modulo `m` shared by all vertices of `U` and
all vertices of `W \ U`. -/
theorem isModular_iff_exists_residue_self_layer [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {W U : Finset V} (hUW : U ⊆ W) :
    IsModular G m W ↔
      ∃ r : ℕ, (∀ u ∈ U, inducedDeg G W u ≡ r [MOD m]) ∧
        (∀ y ∈ W \ U, inducedDeg G W y ≡ r [MOD m]) := by
  rw [isModular_iff_exists_residue]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun u hu => hr u (hUW hu), fun y hy => hr y (Finset.mem_sdiff.mp hy).1⟩
  · rintro ⟨r, hrU, hrS⟩
    refine ⟨r, fun z hz => ?_⟩
    by_cases hzU : z ∈ U
    · exact hrU z hzU
    · exact hrS z (Finset.mem_sdiff.mpr ⟨hz, hzU⟩)

/-- Span certificate for one dyadic lift: if the `q`-fold twin-block trace classes span
`QuotConst (ZMod 2) U`, then some subcollection of blocks synchronizes the core `U` modulo
`2q`. -/
theorem span_certificate_core_correction [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (hq : 0 < q) {A U : Finset V} (hA : IsModular G q A) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B)
    (hspan : Submodule.span (ZMod 2)
      (Set.range (fun i => quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)))) = ⊤) :
    ∃ I : Finset ι, CoreSynchronized G (2 * q) (A \ I.biUnion P) U := by
  rcases exists_topBitLabel hq hA with ⟨d, b, hb⟩
  exact (exists_core_correction_iff_mem_span hq hb hUA hP).mpr (by rw [hspan]; trivial)

/-- Full witness completion for a twin-block subcollection `I`: if the core `U` and remaining
tail vertices `(A \ I.biUnion P) \ U` share a common degree residue modulo `2q`, then
`A \ I.biUnion P` is `2q`-modular. -/
theorem span_certificate_full_witness [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {A U : Finset V} (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B) (I : Finset ι)
    (hres : ∃ r : ℕ,
      (∀ u ∈ U, inducedDeg G (A \ I.biUnion P) u ≡ r [MOD 2 * q]) ∧
      (∀ y ∈ (A \ I.biUnion P) \ U, inducedDeg G (A \ I.biUnion P) y ≡ r [MOD 2 * q])) :
    IsModular G (2 * q) (A \ I.biUnion P) := by
  have hUW : U ⊆ A \ I.biUnion P := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hUA hu, ?_⟩
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hui⟩
    exact (Finset.mem_sdiff.mp (hP.subset_sdiff i hui)).2 hu
  exact (isModular_iff_exists_residue_self_layer hUW).mpr hres

/-- Retaining the exact core `U` after deleting all blocks of a `q`-fold twin tail yields a
`2q`-modular witness iff the all-block identity holds in `QuotConst (ZMod 2) U`. -/
theorem span_certificate_exact_core [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B) :
    IsModular G (2 * q) U ↔
      quotMk (ZMod 2) U (fun u : U => b u.1) =
        ∑ i : ι, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) :=
  all_blocks_core_correction_iff hq hb hUA hP

/-- Self-layer completion criterion for a core-correcting twin-block subcollection `I`:
given `u₀ ∈ U`, `A \ I.biUnion P` is `2q`-modular iff every retained tail vertex outside `U`
shares the common core residue modulo `2q`. -/
theorem self_layer_completion_iff [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B) (I : Finset ι)
    (heq : quotMk (ZMod 2) U (fun u : U => b u.1) =
      ∑ i ∈ I, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)))
    {u₀ : V} (hu₀ : u₀ ∈ U) :
    IsModular G (2 * q) (A \ I.biUnion P) ↔
      ∀ y ∈ (A \ I.biUnion P) \ U,
        inducedDeg G (A \ I.biUnion P) y ≡ inducedDeg G (A \ I.biUnion P) u₀ [MOD 2 * q] := by
  have hUW : U ⊆ A \ I.biUnion P := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hUA hu, ?_⟩
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hui⟩
    exact (Finset.mem_sdiff.mp (hP.subset_sdiff i hui)).2 hu
  have hcore : CoreSynchronized G (2 * q) (A \ I.biUnion P) U :=
    (complete_core_correction_iff hq hb hUA hP I).mpr heq
  exact isModular_iff_self_layer_of_coreSynchronized hUW hcore hu₀

/-! ### Trace-multiplicity form of twin-block absorption (`thm:trace-multiplicity`) -/

/-- The core `U` can be synchronized modulo `2q` by deleting disjoint equal-trace `q`-tuples
from `A \ U` iff `[b_A|_U]` lies in the span of the available `q`-heavy trace classes. -/
theorem trace_multiplicity_absorption_iff [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) :
    (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U) ↔
      quotMk (ZMod 2) U (fun u : U => b u.1) ∈
        Submodule.span (ZMod 2) (availableTraceClasses G q A U) := by
  classical
  constructor
  · rintro ⟨E, hE, hcore⟩
    rw [isDisjointEqualTraceTuples_iff] at hE
    rcases hE with ⟨k, hEk⟩
    rw [isDisjointEqualTraceTuplesCard_iff] at hEk
    rcases hEk with ⟨P, B, hdisj, hunion, hEsub, hcard, htrace⟩
    have hEA : E ⊆ A := hEsub.trans Finset.sdiff_subset
    have htail : ∀ u : U,
        tailCount G E u.1 = q * (Finset.univ.filter (fun i : Fin k => u ∈ B i)).card :=
      isDisjointEqualTraceTuplesCard_tailCount hdisj hunion hcard htrace
    have heq := (coreSynchronized_iff_quotMk_eq hq hb hUA hEA htail).mp hcore
    have hvec : (fun u : U => ((Finset.univ.filter (fun i : Fin k => u ∈ B i)).card : ZMod 2)) =
        ∑ i : Fin k, indicatorVec (ZMod 2) (B i) := by
      ext u
      rw [filter_card_eq_sum_indicatorVec, Finset.sum_apply]
    rw [hvec, map_sum] at heq
    rw [heq]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    refine ⟨B i, ?_, rfl⟩
    rw [traceMultiplicity_eq_card_filter, ← hcard i]
    refine Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨?_, htrace i x hx⟩
    exact hEsub (hunion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  · intro hmem
    rw [mem_span_zmod2_iff_exists_finset_sum] at hmem
    rcases hmem with ⟨S, hSsub, hsum⟩
    have hrep : ∀ y : QuotConst (ZMod 2) U, y ∈ S →
        ∃ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B ∧
          y = quotMk (ZMod 2) U (indicatorVec (ZMod 2) B) := fun y hy => hSsub hy
    choose B hBmul hBeq using fun y : S => hrep y.1 y.2
    let T : Finset (Finset U) := S.attach.image B
    have hTmul : ∀ C ∈ T, q ≤ traceMultiplicity G U (A \ U) C := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨y, _, rfl⟩
      exact hBmul y
    have hTinj : Set.InjOn B (S.attach : Set S) := by
      intro y₁ _ y₂ _ h
      exact Subtype.ext ((hBeq y₁).trans (by rw [h, ← hBeq y₂]))
    have hTsum : ∑ C ∈ T, quotMk (ZMod 2) U (indicatorVec (ZMod 2) C) =
        quotMk (ZMod 2) U (fun u : U => b u.1) := by
      rw [Finset.sum_image hTinj]
      calc
        ∑ y ∈ S.attach, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B y))
            = ∑ y ∈ S.attach, y.1 := Finset.sum_congr rfl fun y _ => (hBeq y).symm
        _ = ∑ y ∈ S, y := Finset.sum_attach S id
        _ = quotMk (ZMod 2) U (fun u : U => b u.1) := hsum.symm
    rcases exists_disjointEqualTraceTuplesCard_of_trace_finset hq hb hUA T hTmul hTsum.symm with
      ⟨E, hE, hcore⟩
    exact ⟨E, (isDisjointEqualTraceTuples_iff G q A U E).mpr ⟨T.card, hE⟩, hcore⟩

/-- If every trace multiplicity `n_B` in `A \ U` is divisible by `q`, then deleting the entire
tail leaves `U` `2q`-modular iff `[b_A|_U]` equals `∑_B (n_B / q mod 2) · [1_B]`. -/
theorem trace_multiplicity_exact_core_iff [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A)
    (hdvd : ∀ B : Finset U, q ∣ traceMultiplicity G U (A \ U) B) :
    IsModular G (2 * q) U ↔
      quotMk (ZMod 2) U (fun u : U => b u.1) =
        ∑ B : Finset U,
          (((traceMultiplicity G U (A \ U) B / q : ℕ) : ZMod 2) •
            quotMk (ZMod 2) U (indicatorVec (ZMod 2) B)) := by
  let f : U → ℕ := fun u =>
    ∑ B : Finset U, (traceMultiplicity G U (A \ U) B / q) * indicatorVec ℕ B u
  have htail : ∀ u : U, tailCount G (A \ U) u.1 = q * f u := by
    intro u
    rw [tailCount_eq_sum_traceMultiplicity G U (A \ U) u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← mul_assoc, Nat.mul_div_cancel' (hdvd B)]
  have hW : A \ (A \ U) = U := Finset.sdiff_sdiff_eq_self hUA
  have hiff := coreSynchronized_iff_quotMk_eq hq hb hUA Finset.sdiff_subset htail
  rw [hW, coreSynchronized_self_iff] at hiff
  rw [hiff]
  have hvec : (fun u : U => (f u : ZMod 2)) =
      ∑ B : Finset U,
        (((traceMultiplicity G U (A \ U) B / q : ℕ) : ZMod 2) •
          indicatorVec (ZMod 2) B) := by
    ext u
    simp only [f, Nat.cast_sum, Nat.cast_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hu : u ∈ B <;> simp [hu]
  rw [hvec, map_sum]
  simp only [map_smul]

/-! ### Rank-rich reservoir absorption (`thm:rank-rich`) -/

/-- The quotient vector space `(ZMod 2)^U / ⟨1_U⟩` has dimension `|U| - 1` whenever `U` is
nonempty. -/
theorem finrank_quotConst (U : Finset V) (hU : U.Nonempty) :
    Module.finrank (ZMod 2) (QuotConst (ZMod 2) U) = U.card - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hadd := Submodule.finrank_quotient_add_finrank (constSubmodule (ZMod 2) U)
  have hfull : Module.finrank (ZMod 2) (U → ZMod 2) = U.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h1ne : (fun _ : U => (1 : ZMod 2)) ≠ 0 := by
    rcases hU with ⟨u₀, hu₀⟩
    intro h0
    have hval := congrFun h0 ⟨u₀, hu₀⟩
    exact one_ne_zero hval
  have hconst : Module.finrank (ZMod 2) (constSubmodule (ZMod 2) U) = 1 := by
    rw [constSubmodule_def]
    exact finrank_span_singleton h1ne
  rw [hfull, hconst] at hadd
  change Module.finrank (ZMod 2) (QuotConst (ZMod 2) U) + 1 = U.card at hadd
  omega

/-- Rank-rich reservoir absorption: if the available `q`-heavy trace classes span
`QuotConst (ZMod 2) U`, then `U` can be synchronized modulo `2q` by deleting at most `|U| - 1`
disjoint equal-trace `q`-tuples (at most `q (|U| - 1)` tail vertices) from `A \ U`. -/
theorem rank_rich_reservoir_absorption [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (hq : 0 < q) {A U : Finset V} (hA : IsModular G q A) (hU : U.Nonempty) (hUA : U ⊆ A)
    (hspan : Submodule.span (ZMod 2) (availableTraceClasses G q A U) = ⊤) :
    ∃ (E : Finset V) (k : ℕ),
      k ≤ U.card - 1 ∧
      IsDisjointEqualTraceTuplesCard G q A U E k ∧
      E.card ≤ q * (U.card - 1) ∧
      CoreSynchronized G (2 * q) (A \ E) U := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases exists_topBitLabel hq hA with ⟨d, b, hb⟩
  rcases exists_linearIndependent (ZMod 2) (availableTraceClasses G q A U) with
    ⟨s, hs_sub, hs_span, hs_li⟩
  have hfin : s.Finite := Set.toFinite s
  let sFin : Finset (QuotConst (ZMod 2) U) := hfin.toFinset
  have hsFin_coe : (sFin : Set (QuotConst (ZMod 2) U)) = s := hfin.coe_toFinset
  have hsFin_card : sFin.card ≤ U.card - 1 := by
    have hli_fin : LinearIndependent (ZMod 2) ((↑) : sFin → QuotConst (ZMod 2) U) := by
      refine hs_li.comp (fun x : sFin => ⟨x.1, hsFin_coe ▸ x.2⟩) ?_
      intro x y hxy
      exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
    have hle := hli_fin.fintype_card_le_finrank
    rw [Fintype.card_coe, finrank_quotConst U hU] at hle
    exact hle
  have hmem : quotMk (ZMod 2) U (fun u : U => b u.1) ∈ Submodule.span (ZMod 2) s := by
    rw [hs_span, hspan]
    trivial
  rw [mem_span_zmod2_iff_exists_finset_sum] at hmem
  rcases hmem with ⟨S, hSs, hsum⟩
  have hS_le : S.card ≤ U.card - 1 := by
    have hSsub : S ⊆ sFin := by
      intro x hx
      rw [← Finset.mem_coe, hsFin_coe]
      exact hSs hx
    exact (Finset.card_le_card hSsub).trans hsFin_card
  have hrep : ∀ y : QuotConst (ZMod 2) U, y ∈ S →
      ∃ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B ∧
        y = quotMk (ZMod 2) U (indicatorVec (ZMod 2) B) := fun y hy => hs_sub (hSs hy)
  choose B hBmul hBeq using fun y : S => hrep y.1 y.2
  let T : Finset (Finset U) := S.attach.image B
  have hTmul : ∀ C ∈ T, q ≤ traceMultiplicity G U (A \ U) C := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨y, _, rfl⟩
    exact hBmul y
  have hTinj : Set.InjOn B (S.attach : Set S) := by
    intro y₁ _ y₂ _ h
    exact Subtype.ext ((hBeq y₁).trans (by rw [h, ← hBeq y₂]))
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injOn hTinj, Finset.card_attach]
  have hTsum : ∑ C ∈ T, quotMk (ZMod 2) U (indicatorVec (ZMod 2) C) =
      quotMk (ZMod 2) U (fun u : U => b u.1) := by
    rw [Finset.sum_image hTinj]
    calc
      ∑ y ∈ S.attach, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B y))
          = ∑ y ∈ S.attach, y.1 := Finset.sum_congr rfl fun y _ => (hBeq y).symm
      _ = ∑ y ∈ S, y := Finset.sum_attach S id
      _ = quotMk (ZMod 2) U (fun u : U => b u.1) := hsum.symm
  rcases exists_disjointEqualTraceTuplesCard_of_trace_finset hq hb hUA T hTmul hTsum.symm with
    ⟨E, hE, hcore⟩
  refine ⟨E, T.card, hTcard ▸ hS_le, hE, ?_, hcore⟩
  rw [isDisjointEqualTraceTuplesCard_card_eq hE, mul_comm]
  exact Nat.mul_le_mul_left q (hTcard ▸ hS_le)

/-- Self-layer companion to reservoir absorption: if `E` is a disjoint equal-trace `q`-tuple
deletion synchronizing `U` modulo `2q` inside `A \ E`, and every vertex in `(A \ E) \ U` shares
the core residue of `u₀ ∈ U`, then `A \ E` is `2q`-modular. -/
theorem rank_rich_reservoir_self_layer [DecidableEq V] {G : SimpleGraph V} {q k : ℕ}
    {A U E : Finset V} (hUA : U ⊆ A)
    (hE : IsDisjointEqualTraceTuplesCard G q A U E k)
    (hcore : CoreSynchronized G (2 * q) (A \ E) U)
    {u₀ : V} (hu₀ : u₀ ∈ U)
    (hself : ∀ y ∈ (A \ E) \ U,
      inducedDeg G (A \ E) y ≡ inducedDeg G (A \ E) u₀ [MOD 2 * q]) :
    IsModular G (2 * q) (A \ E) := by
  rw [isDisjointEqualTraceTuplesCard_iff] at hE
  rcases hE with ⟨_, _, _, _, hEsub, _, _⟩
  have hUW : U ⊆ A \ E := fun u hu =>
    Finset.mem_sdiff.mpr ⟨hUA hu, fun huE => (Finset.mem_sdiff.mp (hEsub huE)).2 hu⟩
  exact (isModular_iff_self_layer_of_coreSynchronized hUW hcore hu₀).mpr hself

/-! ### Connected and complete pair-trace reservoirs -/

private lemma indicatorVec_pair_eq_add [DecidableEq V] {U : Finset V} {x y : U} (hxy : x ≠ y) :
    indicatorVec (ZMod 2) ({x, y} : Finset U) =
      indicatorVec (ZMod 2) ({x} : Finset U) + indicatorVec (ZMod 2) ({y} : Finset U) := by
  ext z
  simp only [Pi.add_apply]
  by_cases hzx : z = x
  · subst hzx
    simp [hxy]
  · by_cases hzy : z = y
    · subst hzy
      simp [hzx]
    · simp [hzx, hzy]

private lemma pair_walk_mem_span [DecidableEq V] {G : SimpleGraph V} {q : ℕ} {A U : Finset V}
    {u v : U} (w : (pairTraceGraph G q A U).Walk u v) :
    quotMk (ZMod 2) U
        (indicatorVec (ZMod 2) ({u} : Finset U) + indicatorVec (ZMod 2) ({v} : Finset U)) ∈
      Submodule.span (ZMod 2) (availableTraceClasses G q A U) := by
  induction w with
  | @nil x =>
    have h0 :
        indicatorVec (ZMod 2) ({x} : Finset U) + indicatorVec (ZMod 2) ({x} : Finset U) = 0 := by
      ext z
      exact zmod2_add_self _
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  | @cons x y z hadj _ ih =>
    have hstep :
        quotMk (ZMod 2) U
          (indicatorVec (ZMod 2) ({x} : Finset U) + indicatorVec (ZMod 2) ({y} : Finset U)) ∈
        Submodule.span (ZMod 2) (availableTraceClasses G q A U) := by
      rw [← indicatorVec_pair_eq_add hadj.1]
      exact Submodule.subset_span ⟨{x, y}, hadj.2, rfl⟩
    have hadd :
        indicatorVec (ZMod 2) ({x} : Finset U) + indicatorVec (ZMod 2) ({z} : Finset U) =
          (indicatorVec (ZMod 2) ({x} : Finset U) + indicatorVec (ZMod 2) ({y} : Finset U)) +
          (indicatorVec (ZMod 2) ({y} : Finset U) + indicatorVec (ZMod 2) ({z} : Finset U)) := by
      ext t
      simp only [Pi.add_apply]
      calc
        indicatorVec (ZMod 2) {x} t + indicatorVec (ZMod 2) {z} t
            = indicatorVec (ZMod 2) {x} t +
                (indicatorVec (ZMod 2) {y} t + indicatorVec (ZMod 2) {y} t) +
                indicatorVec (ZMod 2) {z} t := by rw [zmod2_add_self, add_zero]
        _ = (indicatorVec (ZMod 2) {x} t + indicatorVec (ZMod 2) {y} t) +
              (indicatorVec (ZMod 2) {y} t + indicatorVec (ZMod 2) {z} t) := by ring
    rw [hadd, map_add]
    exact Submodule.add_mem _ hstep ih

private lemma vec_decomp_zmod2 {U : Finset V} (u₀ : U) (f : U → ZMod 2) :
    f = (∑ u : U, f u •
          (indicatorVec (ZMod 2) ({u} : Finset U) + indicatorVec (ZMod 2) ({u₀} : Finset U))) +
        (∑ u : U, f u) • indicatorVec (ZMod 2) ({u₀} : Finset U) := by
  classical
  ext v
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have hfirst : ∑ u : U, f u * indicatorVec (ZMod 2) ({u} : Finset U) v = f v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      have hv : v ∉ ({u} : Finset U) := by simp [huv.symm]
      simp [hv]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  rw [hfirst, ← Finset.sum_mul, add_assoc, zmod2_add_self, add_zero]

private lemma odd_natCast_zmod2 {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  rcases h with ⟨k, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [h2]

/-- If `|U| ≥ 2`, the `q`-heavy pair-trace graph on `U` is connected, and (when `|U|` is even)
some odd-cardinality trace has multiplicity at least `q`, then the available `q`-heavy trace
classes span `QuotConst (ZMod 2) U`. -/
theorem connected_pair_trace_span [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {A U : Finset V} (hcard : 2 ≤ U.card)
    (hconn : (pairTraceGraph G q A U).Connected)
    (heven : Even U.card → ∃ C : Finset U, Odd C.card ∧ q ≤ traceMultiplicity G U (A \ U) C) :
    Submodule.span (ZMod 2) (availableTraceClasses G q A U) = ⊤ := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  rcases hU with ⟨u₀val, hu₀val⟩
  let u₀ : U := ⟨u₀val, hu₀val⟩
  have hpair_mem : ∀ u : U,
      quotMk (ZMod 2) U
        (indicatorVec (ZMod 2) ({u} : Finset U) + indicatorVec (ZMod 2) ({u₀} : Finset U)) ∈
      Submodule.span (ZMod 2) (availableTraceClasses G q A U) := by
    intro u
    rcases hconn u u₀ with ⟨w⟩
    exact pair_walk_mem_span w
  have heven_mem : ∀ f : U → ZMod 2,
      quotMk (ZMod 2) U
        (∑ u : U, f u •
          (indicatorVec (ZMod 2) ({u} : Finset U) + indicatorVec (ZMod 2) ({u₀} : Finset U))) ∈
      Submodule.span (ZMod 2) (availableTraceClasses G q A U) := by
    intro f
    rw [map_sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ (f u) (hpair_mem u)
  have hu₀_mem :
      quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u₀} : Finset U)) ∈
        Submodule.span (ZMod 2) (availableTraceClasses G q A U) := by
    by_cases hev : Even U.card
    · rcases heven hev with ⟨C, hCodd, hCmul⟩
      have hCmem : quotMk (ZMod 2) U (indicatorVec (ZMod 2) C) ∈
          Submodule.span (ZMod 2) (availableTraceClasses G q A U) :=
        Submodule.subset_span ⟨C, hCmul, rfl⟩
      have hsumC : ∑ u : U, indicatorVec (ZMod 2) C u = 1 := by
        have hcardC : ∑ u : U, indicatorVec (ZMod 2) C u = (C.card : ZMod 2) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ C)]
          have h0 : ∑ u ∈ Finset.univ.filter (fun u => u ∉ C), indicatorVec (ZMod 2) C u = 0 :=
            Finset.sum_eq_zero fun u hu =>
              indicatorVec_of_notMem (ZMod 2) (Finset.mem_filter.mp hu).2
          have h1 : ∑ u ∈ Finset.univ.filter (fun u => u ∈ C), indicatorVec (ZMod 2) C u =
              (C.card : ZMod 2) := by
            have hfilt : Finset.univ.filter (fun u => u ∈ C) = C := by
              ext u; simp
            rw [hfilt]
            trans ∑ _u ∈ C, (1 : ZMod 2)
            · exact Finset.sum_congr rfl fun u hu => indicatorVec_of_mem (ZMod 2) hu
            · simp
          rw [h0, add_zero, h1]
        rw [hcardC]
        exact odd_natCast_zmod2 hCodd
      have hdec := congrArg (quotMk (ZMod 2) U) (vec_decomp_zmod2 u₀ (indicatorVec (ZMod 2) C))
      rw [map_add, map_smul, hsumC, one_smul] at hdec
      have hsolve : quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u₀} : Finset U)) =
          quotMk (ZMod 2) U (indicatorVec (ZMod 2) C) -
            quotMk (ZMod 2) U (∑ u : U, indicatorVec (ZMod 2) C u •
              (indicatorVec (ZMod 2) ({u} : Finset U) +
                indicatorVec (ZMod 2) ({u₀} : Finset U))) := by
        rw [hdec]
        abel
      rw [hsolve]
      exact Submodule.sub_mem _ hCmem (heven_mem (indicatorVec (ZMod 2) C))
    · have hUodd : Odd U.card := Nat.not_even_iff_odd.mp hev
      have hsum1 : ∑ _u : U, (1 : ZMod 2) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
        exact odd_natCast_zmod2 hUodd
      have hdec := congrArg (quotMk (ZMod 2) U) (vec_decomp_zmod2 u₀ (fun _ : U => (1 : ZMod 2)))
      rw [quotMk_const, map_add, map_smul, hsum1, one_smul] at hdec
      have hsolve : quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u₀} : Finset U)) =
          -quotMk (ZMod 2) U (∑ u : U, (1 : ZMod 2) •
            (indicatorVec (ZMod 2) ({u} : Finset U) +
              indicatorVec (ZMod 2) ({u₀} : Finset U))) := by
        exact eq_neg_of_add_eq_zero_right hdec.symm
      rw [hsolve]
      exact Submodule.neg_mem _ (heven_mem (fun _ : U => (1 : ZMod 2)))
  rw [eq_top_iff]
  intro x _
  rcases Submodule.mkQ_surjective (constSubmodule (ZMod 2) U) x with ⟨f, rfl⟩
  have hdec := congrArg (quotMk (ZMod 2) U) (vec_decomp_zmod2 u₀ f)
  rw [map_add, map_smul] at hdec
  change quotMk (ZMod 2) U f ∈ Submodule.span (ZMod 2) (availableTraceClasses G q A U)
  rw [hdec]
  exact Submodule.add_mem _ (heven_mem f) (Submodule.smul_mem _ _ hu₀_mem)

/-- Connected pair-trace reservoir absorption: connectivity of the `q`-heavy pair-trace graph
(plus one `q`-heavy odd trace when `|U|` is even) guarantees synchronization of `U` modulo `2q`
by deleting at most `|U| - 1` disjoint equal-trace `q`-tuples (at most `q (|U| - 1)` tail
vertices). -/
theorem connected_pair_trace_absorption [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (hq : 0 < q) {A U : Finset V} (hA : IsModular G q A) (hUA : U ⊆ A)
    (hcard : 2 ≤ U.card)
    (hconn : (pairTraceGraph G q A U).Connected)
    (heven : Even U.card → ∃ C : Finset U, Odd C.card ∧ q ≤ traceMultiplicity G U (A \ U) C) :
    ∃ (E : Finset V) (k : ℕ),
      k ≤ U.card - 1 ∧
      IsDisjointEqualTraceTuplesCard G q A U E k ∧
      E.card ≤ q * (U.card - 1) ∧
      CoreSynchronized G (2 * q) (A \ E) U :=
  rank_rich_reservoir_absorption hq hA (Finset.card_pos.mp (by omega)) hUA
    (connected_pair_trace_span hcard hconn heven)

/-- Complete pair-trace reservoir absorption: if every pair `{x, y} ⊆ U` has trace multiplicity
at least `q` (plus one `q`-heavy odd trace when `|U|` is even), then `U` can be synchronized
modulo `2q` by deleting at most `q (|U| - 1)` tail vertices. -/
theorem complete_pair_trace_absorption [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (hq : 0 < q) {A U : Finset V} (hA : IsModular G q A) (hUA : U ⊆ A)
    (hcard : 2 ≤ U.card)
    (hpair : ∀ x y : U, x ≠ y → q ≤ traceMultiplicity G U (A \ U) {x, y})
    (heven : Even U.card → ∃ C : Finset U, Odd C.card ∧ q ≤ traceMultiplicity G U (A \ U) C) :
    ∃ (E : Finset V) (k : ℕ),
      k ≤ U.card - 1 ∧
      IsDisjointEqualTraceTuplesCard G q A U E k ∧
      E.card ≤ q * (U.card - 1) ∧
      CoreSynchronized G (2 * q) (A \ E) U := by
  have hne : Nonempty U := by
    rcases Finset.card_pos.mp (by omega : 0 < U.card) with ⟨u, hu⟩
    exact ⟨⟨u, hu⟩⟩
  have hconn : (pairTraceGraph G q A U).Connected := by
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact SimpleGraph.Reachable.refl x
    · exact SimpleGraph.Adj.reachable ⟨hxy, hpair x y hxy⟩
  exact connected_pair_trace_absorption hq hA hUA hcard hconn heven

/-! ### Worked example: a connected pair-trace path on 5 vertices (`ex:pair-trace-path`) -/

/-- Explicit binary quotient identity on `Fin 5` for the top-bit defect `(1, 0, 1, 0, 0)`. -/
theorem example_pair_trace_path_vec :
    quotMk (ZMod 2) (Fin 5) (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) =
      quotMk (ZMod 2) (Fin 5) (indicatorVec (ZMod 2) ({0, 1} : Finset (Fin 5))) +
      quotMk (ZMod 2) (Fin 5) (indicatorVec (ZMod 2) ({1, 2} : Finset (Fin 5))) := by
  rw [← map_add]
  congr 1
  ext i
  fin_cases i <;> simp [zmod2_add_self]

/-- Path pair-trace certificate on a 5-vertex core `U` indexed by `e : Fin 5 ≃ U`: if the
`q`-heavy pair-trace graph contains the path `e 0 - e 1 - e 2 - e 3 - e 4`, then
`pairTraceGraph G q A U` is connected, the available trace classes span `QuotConst (ZMod 2) U`,
and the defect `![1, 0, 1, 0, 0]` transported along `e` equals
`[1_{e 0, e 1}] + [1_{e 1, e 2}]`. -/
theorem example_pair_trace_path [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    {A U : Finset V} (e : Fin 5 ≃ U)
    (h01 : q ≤ traceMultiplicity G U (A \ U) {e 0, e 1})
    (h12 : q ≤ traceMultiplicity G U (A \ U) {e 1, e 2})
    (h23 : q ≤ traceMultiplicity G U (A \ U) {e 2, e 3})
    (h34 : q ≤ traceMultiplicity G U (A \ U) {e 3, e 4}) :
    (pairTraceGraph G q A U).Connected ∧
      Submodule.span (ZMod 2) (availableTraceClasses G q A U) = ⊤ ∧
      quotMk (ZMod 2) U (fun u : U => (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) (e.symm u)) =
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({e 0, e 1} : Finset U)) +
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({e 1, e 2} : Finset U)) := by
  have he01 : (pairTraceGraph G q A U).Adj (e 0) (e 1) :=
    ⟨e.injective.ne (by decide), h01⟩
  have he12 : (pairTraceGraph G q A U).Adj (e 1) (e 2) :=
    ⟨e.injective.ne (by decide), h12⟩
  have he23 : (pairTraceGraph G q A U).Adj (e 2) (e 3) :=
    ⟨e.injective.ne (by decide), h23⟩
  have he34 : (pairTraceGraph G q A U).Adj (e 3) (e 4) :=
    ⟨e.injective.ne (by decide), h34⟩
  have hreach0 : ∀ i : Fin 5, (pairTraceGraph G q A U).Reachable (e 0) (e i) := by
    intro i
    fin_cases i
    · exact SimpleGraph.Reachable.refl (e 0)
    · exact he01.reachable
    · exact he01.reachable.trans he12.reachable
    · exact (he01.reachable.trans he12.reachable).trans he23.reachable
    · exact ((he01.reachable.trans he12.reachable).trans he23.reachable).trans he34.reachable
  have hne : Nonempty U := ⟨e 0⟩
  have hconn : (pairTraceGraph G q A U).Connected := by
    refine ⟨fun x y => ?_⟩
    have hx : (pairTraceGraph G q A U).Reachable (e 0) x := by
      simpa using hreach0 (e.symm x)
    have hy : (pairTraceGraph G q A U).Reachable (e 0) y := by
      simpa using hreach0 (e.symm y)
    exact hx.symm.trans hy
  have hUcard : U.card = 5 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hspan : Submodule.span (ZMod 2) (availableTraceClasses G q A U) = ⊤ :=
    connected_pair_trace_span (by omega : 2 ≤ U.card) hconn
      (fun hev => absurd (hUcard ▸ hev) (by decide))
  have hvec : quotMk (ZMod 2) U (fun u : U => (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) (e.symm u)) =
      quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({e 0, e 1} : Finset U)) +
      quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({e 1, e 2} : Finset U)) := by
    rw [← map_add]
    congr 1
    ext u
    have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
    generalize hidx : e.symm u = i
    rw [hidx] at hu
    subst hu
    simp only [Pi.add_apply]
    fin_cases i
    · have h01' : e 0 ≠ e 1 := e.injective.ne (by decide)
      have h02' : e 0 ≠ e 2 := e.injective.ne (by decide)
      simp [h01', h02']
    · have h10' : e 1 ≠ e 0 := e.injective.ne (by decide)
      have h12' : e 1 ≠ e 2 := e.injective.ne (by decide)
      simp [h10', h12', zmod2_add_self]
    · have h20' : e 2 ≠ e 0 := e.injective.ne (by decide)
      have h21' : e 2 ≠ e 1 := e.injective.ne (by decide)
      simp [h20', h21']
    · have h30' : e 3 ≠ e 0 := e.injective.ne (by decide)
      have h31' : e 3 ≠ e 1 := e.injective.ne (by decide)
      have h32' : e 3 ≠ e 2 := e.injective.ne (by decide)
      simp [h30', h31', h32']
    · have h40' : e 4 ≠ e 0 := e.injective.ne (by decide)
      have h41' : e 4 ≠ e 1 := e.injective.ne (by decide)
      have h42' : e 4 ≠ e 2 := e.injective.ne (by decide)
      simp [h40', h41', h42']
  exact ⟨hconn, hspan, hvec⟩

end

end Papers.arxiv_2604_23882
