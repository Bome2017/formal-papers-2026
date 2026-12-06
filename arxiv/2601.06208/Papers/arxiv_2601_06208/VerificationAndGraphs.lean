module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Bouhamidi, "An Extension of the
   Collatz Conjecture modulo $2^p+2^q$", arXiv:2601.06208 (v1),
   https://arxiv.org/abs/2601.06208. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06208.TwoPowExtension
public import Papers.arxiv_2601_06208.StoppingTimeFormulas

/-!
# Verification Algorithms, Backward Mapping, Inverse Graphs, and Discrepancy Witnesses

This module formalizes Section 4 of Abderrahman Bouhamidi,
*"An Extension of the Collatz Conjecture modulo $2^p+2^q$"* (`arXiv:2601.06208v1`), together with
formal counterexample and boundary witnesses for the compiled-source discrepancies recorded in
`README.md#formalization-notes`:

1. **Bounded verification algorithm (Subsection 4.1, Algorithm 1, lines 692–746)**:
   `targetCycleMinimaSet`, `verifyTwoPowSumBounded`, `verifyTwoPowSumRangeBounded`, soundness
   `verifyTwoPowSumBounded_sound`, non-termination contrapositive
   `verifyTwoPowSumBounded_eq_false_of_not_reaches`, and maximum stopping time
   `maxTotalStoppingTime` ($M_\infty(p)$, Table 1, lines 754–785).
2. **Strict-descent convergence criterion (Subsection 4.1, lines 801–812)**:
   `CollatzTriplet.exists_mem_of_strict_descent`,
   `CollatzTriplet.isStronglyAdmissible_of_strict_descent`, and
   `modTenTripletConjecture_of_strict_descent` for $(p, q) = (3, 1)$.
3. **Backward mapping and inverse graphs (Subsection 4.2, Algorithm 2, lines 877–913)**:
   `CollatzTriplet.backwardStep`, exact soundness and completeness
   `CollatzTriplet.mem_backwardStep_iff`, `CollatzTriplet.BackwardEdge`,
   `CollatzTriplet.backwardOrbit`, and
   `CollatzTriplet.isStronglyAdmissible_iff_forall_mem_backwardOrbit`.
4. **Compiled-source discrepancy witnesses (`README.md#formalization-notes`)**:
   explicit formal witnesses covering Eq. (5), Example 2.1, Conjecture 2.1(2)(b), Example 2.2(4),
   early-hit and positivity guards in Theorems 3.1–3.3, non-vacuity of `MapsPosToPos` at
   $\kappa_0 = -1$, and the $k = 0$ domain boundary in Theorem 3.3.

## Main declarations

- `Papers.arxiv_2601_06208.targetCycleMinimaSet`, `targetCycleMinimaSet_subset_cycleMinima`,
  `verifyTwoPowSumBounded`, `verifyTwoPowSumBounded_sound`, `maxTotalStoppingTime`.
- `CollatzTriplet.exists_mem_of_strict_descent`,
  `CollatzTriplet.isStronglyAdmissible_of_strict_descent`,
  `modTenTripletConjecture_of_strict_descent`.
- `CollatzTriplet.backwardStep`, `CollatzTriplet.mem_backwardStep_iff`,
  `CollatzTriplet.BackwardEdge`, `CollatzTriplet.backwardOrbit`,
  `CollatzTriplet.isStronglyAdmissible_iff_forall_mem_backwardOrbit`.
- `erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample`,
  `erratum4_counterexample`, `erratum5_theorem3_1_counterexample`,
  `erratum5_theorem3_2_counterexample`, `erratum5_theorem3_3_counterexample`,
  `theorem3_1_without_mapsPosToPos_counterexample`, `mapsPosToPos_neg_one_witness`,
  `theorem3_3_k0_domain_witness`.

## Source correspondence

- `Bouhamidi_ArXiv.tex` (`arXiv:2601.06208v1`, Section 4):
  - Algorithm 1 (lines 692–746): `targetCycleMinimaSet`,
    `verifyTwoPowSumBounded`, `verifyTwoPowSumRangeBounded`, `verifyTwoPowSumBounded_sound`.
  - Maximum stopping time $M_\infty(p)$ (lines 754–785, Table 1):
    `maxTotalStoppingTime`.
  - Descent criterion for $(p, q) = (3, 1)$ (lines 801–812):
    `CollatzTriplet.exists_mem_of_strict_descent`, `modTenTripletConjecture_of_strict_descent`.
  - Algorithm 2 (lines 877–913): `CollatzTriplet.backwardStep`,
    `CollatzTriplet.mem_backwardStep_iff`, `CollatzTriplet.BackwardEdge`,
    `CollatzTriplet.backwardOrbit`.
-/

public section

namespace Papers.arxiv_2601_06208

/-! ### 1. Algorithm 1: Bounded Verification of Conjecture 2.1 -/

/-- The candidate set $S_{p,q}$ of cycle minima tested in Algorithm 1. -/
@[expose] def targetCycleMinimaSet (p q : ℕ) : Finset ℕ :=
  match p, q with
  | 1, 0 => {2, 14}
  | 2, 1 => {2, 74}
  | 2, 2 => {1, 67}
  | 3, 0 => {8, 280}
  | 4, 0 => {16, 1264}
  | 5, 2 => {8, 76200, 87176}
  | 6, 2 => {16, 1264}
  | 7, 0 => {128, 3027584}
  | _, _ => {2 ^ (p - q)}

private lemma twoPowSumTrivialCycle_min_mem_cycleMinima (p q : ℕ) (hpq : q ≤ p) :
    2 ^ (p - q) ∈ (twoPowSumTriplet p q hpq).cycleMinima :=
  ⟨twoPowSumTrivialCycle p q, twoPowSumTriplet_isCycle_trivial p q hpq,
    Nat.one_le_two_pow, twoPowSumTrivialCycle_min_mem p q,
    fun _ hx ↦ twoPowSumTrivialCycle_min_le p q hx⟩

private lemma isCycle_toFinset_min_mem_cycleMinima {t : CollatzTriplet} {l : List ℕ} {ω k : ℕ}
    (hcyc : t.IsCycle l.toFinset ∧ l.toFinset.card = k) (hhead : l.head? = some ω)
    (hmin : ∀ x ∈ l, ω ≤ x) :
    ω ∈ t.cycleMinima := by
  have hω_mem_list : ω ∈ l := List.mem_of_head? hhead
  have hω_mem : ω ∈ l.toFinset := List.mem_toFinset.mpr hω_mem_list
  refine ⟨l.toFinset, hcyc.1, hcyc.1.pos_of_mem hω_mem, hω_mem, ?_⟩
  intro x hx
  exact hmin x (List.mem_toFinset.mp hx)

private def allGeStepChunk (f : ℕ → ℕ) (ω : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m + 1, cur => decide (ω ≤ cur) && allGeStepChunk f ω m (f cur)

private lemma allGeStepChunk_spec (f : ℕ → ℕ) (ω : ℕ) :
    ∀ (m cur : ℕ), allGeStepChunk f ω m cur = true → ∀ j < m, ω ≤ f^[j] cur
  | 0, _, _, _, hj => by omega
  | m + 1, cur, h, 0, _ => by
    simp only [allGeStepChunk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | m + 1, cur, h, j + 1, hj => by
    simp only [allGeStepChunk, Bool.and_eq_true] at h
    rw [Function.iterate_succ_apply]
    exact allGeStepChunk_spec f ω m (f cur) h.2 j (by omega)

private def allGeStepChunks (f : ℕ → ℕ) (ω : ℕ) : List ℕ → ℕ → Option ℕ
  | [], cur => some cur
  | m :: ms, cur =>
    if allGeStepChunk f ω m cur then allGeStepChunks f ω ms (f^[m] cur) else none

private lemma allGeStepChunks_spec (f : ℕ → ℕ) (ω : ℕ) :
    ∀ (ms : List ℕ) (cur nxt : ℕ),
      allGeStepChunks f ω ms cur = some nxt → ∀ j < ms.sum, ω ≤ f^[j] cur
  | [], cur, nxt, _, j, hj => by simp at hj
  | m :: ms, cur, nxt, h, j, hj => by
    simp only [allGeStepChunks] at h
    by_cases hchk : allGeStepChunk f ω m cur = true
    · rw [ite_eq_left hchk] at h
      by_cases hjm : j < m
      · exact allGeStepChunk_spec f ω m cur hchk j hjm
      · rw [List.sum_cons] at hj
        have hsub : j = (j - m) + m := by omega
        rw [hsub, Function.iterate_add_apply]
        exact allGeStepChunks_spec f ω ms (f^[m] cur) nxt h (j - m) (by omega)
    · rw [ite_eq_right hchk] at h
      simp at h

private lemma forall_le_exceptionalCycle_7_0 :
    ∀ x ∈ exceptionalCycle70, 3027584 ≤ x := by
  have hchunks :
      allGeStepChunks step70 3027584 (List.replicate 21 30) 3027584 = some 3027584 := by
    decide
  have hall := allGeStepChunks_spec step70 3027584 (List.replicate 21 30) 3027584 3027584 hchunks
  intro x hx
  rw [exceptionalCycle_7_0_def, iterateList_eq_map_range] at hx
  rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
  exact hall j (by simpa using List.mem_range.mp hj)

/-- Every element of `targetCycleMinimaSet p q` is the minimum element of an actual cycle of
`twoPowSumTriplet p q hpq` for $q \le p$. -/
theorem targetCycleMinimaSet_subset_cycleMinima (p q : ℕ) (hpq : q ≤ p) :
    (targetCycleMinimaSet p q : Set ℕ) ⊆ (twoPowSumTriplet p q hpq).cycleMinima := by
  intro x hx
  rw [Finset.mem_coe] at hx
  have htriv : 2 ^ (p - q) ∈ (twoPowSumTriplet p q hpq).cycleMinima :=
    twoPowSumTrivialCycle_min_mem_cycleMinima p q hpq
  unfold targetCycleMinimaSet at hx
  split at hx
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_1_0_isCycle rfl (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_2_1_isCycle rfl (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_2_2_isCycle rfl (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_3_0_isCycle rfl (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_4_0_isCycle rfl (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle1_5_2_isCycle rfl (by decide)
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle2_5_2_isCycle rfl (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_6_2_isCycle rfl (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htriv
    · exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_7_0_isCycle
        exceptionalCycle_7_0_head? forall_le_exceptionalCycle_7_0
  · rw [Finset.mem_singleton] at hx
    subst hx
    exact htriv

/-- Bounded-fuel reachability check testing whether `m` enters `S` within `fuel` steps of `f`. -/
@[expose] def hitsWithinFuel (f : ℕ → ℕ) (S : Finset ℕ) : ℕ → ℕ → Bool
  | 0, m => m ∈ S
  | fuel + 1, m => (m ∈ S) || hitsWithinFuel f S fuel (f m)

private lemma hitsWithinFuel_spec (f : ℕ → ℕ) (S : Finset ℕ) :
    ∀ (fuel m : ℕ), hitsWithinFuel f S fuel m = true → ∃ k ≤ fuel, f^[k] m ∈ S
  | 0, m, h => by
    simp only [hitsWithinFuel, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h⟩
  | fuel + 1, m, h => by
    simp only [hitsWithinFuel, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hmem | hrec
    · exact ⟨0, Nat.zero_le _, hmem⟩
    · obtain ⟨k, hk, hhit⟩ := hitsWithinFuel_spec f S fuel (f m) hrec
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hhit

/-- Fuel-bounded inner loop of Algorithm 1 testing all $1 \le n \le n_{\max}$
for a given pair $(p, q)$. -/
@[expose] def verifyTwoPowSumBounded (p q n_max fuel : ℕ) : Bool :=
  ((List.range n_max).map (· + 1)).all fun n ↦
    hitsWithinFuel (twoPowSumStep p q) (targetCycleMinimaSet p q) fuel n

/-- Fuel-bounded outer loop of Algorithm 1 over $0 \le q \le p \le p_{\max}$ and
$1 \le n \le n_{\max}$. -/
@[expose] def verifyTwoPowSumRangeBounded (p_max n_max fuel : ℕ) : Bool :=
  (List.range (p_max + 1)).all fun p ↦
    (List.range (p + 1)).all fun q ↦ verifyTwoPowSumBounded p q n_max fuel

/-- Soundness of Algorithm 1: if `verifyTwoPowSumBounded p q n_max fuel` returns
`true`, then every $1 \le n \le n_{\max}$ reaches `targetCycleMinimaSet p q` in at most `fuel`
steps. -/
theorem verifyTwoPowSumBounded_sound {p q n_max fuel : ℕ}
    (h : verifyTwoPowSumBounded p q n_max fuel = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ n_max →
      ∃ k ≤ fuel, (twoPowSumStep p q)^[k] n ∈ targetCycleMinimaSet p q := by
  intro n hn1 hn2
  simp only [verifyTwoPowSumBounded, List.all_eq_true, List.mem_map, List.mem_range] at h
  exact hitsWithinFuel_spec (twoPowSumStep p q) (targetCycleMinimaSet p q) fuel n
    (h n ⟨n - 1, by omega, by omega⟩)

/-- Contrapositive of `verifyTwoPowSumBounded_sound` (lines 743–746): if some $1 \le n \le n_{\max}$
never reaches `targetCycleMinimaSet p q`, then Algorithm 1 returns `false` for every `fuel`. -/
theorem verifyTwoPowSumBounded_eq_false_of_not_reaches {p q n_max n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ n_max)
    (hnot : ∀ k : ℕ, (twoPowSumStep p q)^[k] n ∉ targetCycleMinimaSet p q) (fuel : ℕ) :
    verifyTwoPowSumBounded p q n_max fuel = false := by
  by_contra htrue
  rw [Bool.not_eq_false] at htrue
  obtain ⟨k, -, hhit⟩ := verifyTwoPowSumBounded_sound htrue n hn1 hn2
  exact hnot k hhit

/-- Maximum total stopping time $M_\infty(p) := \max_{1 \le n \le n_{\max},\, 0 \le q \le p}
\sigma_\infty(n)$ from Subsection 4.1 (`Bouhamidi_ArXiv.tex:754-785`, Table 1). -/
@[expose] noncomputable def maxTotalStoppingTime (p n_max : ℕ) : WithTop ℕ :=
  (Finset.Icc 1 n_max).sup fun n ↦
    (Finset.attach (Finset.Icc 0 p)).sup fun ⟨q, hq⟩ ↦
      (twoPowSumTriplet p q (Finset.mem_Icc.mp hq).2).totalStoppingTime n

/-! ### 2. Strict-Descent Convergence Criterion (Subsection 4.1) -/

namespace CollatzTriplet

/-- Well-founded descent criterion (Subsection 4.1, lines 803–807): if $T$ maps positive integers
to positive integers and every positive integer outside a finite set $M$ strictly decreases after
some positive number of iterates, then every $n \ge 1$ eventually enters $M$. -/
theorem exists_mem_of_strict_descent (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    (M : Finset ℕ)
    (hdesc : ∀ n : ℕ, 1 ≤ n → n ∉ M → ∃ k : ℕ, 1 ≤ k ∧ t.step^[k] n < n) :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, t.step^[k] n ∈ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hmem : n ∈ M
    · exact ⟨0, hmem⟩
    · obtain ⟨k, _, hlt⟩ := hdesc n hn hmem
      have hk_pos : 1 ≤ t.step^[k] n := hpos.iterate hn k
      obtain ⟨m, hm⟩ := ih (t.step^[k] n) hlt hk_pos
      exact ⟨m + k, by rwa [Function.iterate_add_apply]⟩

/-- If $C$ is a finite nonempty collection of cycles of a `MapsPosToPos` triplet $t$ and every
$n \ge 1$ outside $\bigcup_{\Omega \in C} \Omega$ strictly descends under some positive iterate,
then $t$ is strongly admissible with `t.cycles = C`. -/
theorem isStronglyAdmissible_of_strict_descent (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    (C : Finset (Finset ℕ)) (hC_nonempty : C.Nonempty)
    (hC_cyc : ∀ Ω ∈ C, t.IsCycle Ω)
    (hdesc : ∀ n : ℕ, 1 ≤ n → (∀ Ω ∈ C, n ∉ Ω) → ∃ k : ℕ, 1 ≤ k ∧ t.step^[k] n < n) :
    t.IsStronglyAdmissible ∧ t.cycles = (C : Set (Finset ℕ)) := by
  let M : Finset ℕ := C.biUnion id
  refine t.isStronglyAdmissible_of_hits_cycles C hC_nonempty hC_cyc fun n hn ↦ ?_
  obtain ⟨k, hk⟩ := t.exists_mem_of_strict_descent hpos M
    (fun m hm hnotM ↦ hdesc m hm fun Ω hΩ hmΩ ↦
      hnotM (Finset.mem_biUnion.mpr ⟨Ω, hΩ, hmΩ⟩)) n hn
  obtain ⟨Ω, hΩC, hkΩ⟩ := Finset.mem_biUnion.mp hk
  exact ⟨Ω, hΩC, k, hkΩ⟩

end CollatzTriplet

/-- Sufficiency of strict descent for Conjectures 1.1 and 1.3 (`(p, q) = (3, 1)`, triplet
$(10, 12, 8)_+$, Subsection 4.1 lines 801–812): if every $n > 4$ has an iterate
$T_{3,1}^{(k)}(n) < n$ with $k \ge 1$, then `ModTenCollatzConjecture` and
`ModTenTripletConjecture` hold. -/
theorem modTenTripletConjecture_of_strict_descent
    (hdesc : ∀ n : ℕ, 4 < n → ∃ k : ℕ, 1 ≤ k ∧ (twoPowSumStep 3 1)^[k] n < n) :
    ModTenTripletConjecture ∧ ModTenCollatzConjecture := by
  have hstep31 : twoPowSumStep 3 1 = modTenStep := by
    ext n
    rw [← twoPowSumTriplet_step_eq 3 1 (by decide), twoPowSumTriplet_three_one_eq,
      modTenTriplet_step_eq]
  have hsmall : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∃ k : ℕ, modTenStep^[k] n = 4 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨7, by decide⟩
  have hreach4 : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, modTenStep^[k] n = 4 := by
    have hM : ∀ n : ℕ, 1 ≤ n →
        ∃ k : ℕ, modTenTriplet.step^[k] n ∈ ({1, 2, 3, 4} : Finset ℕ) := by
      refine modTenTriplet.exists_mem_of_strict_descent
        (modTenTriplet.mapsPosToPos_of_κ₀_one rfl) ({1, 2, 3, 4} : Finset ℕ) ?_
      intro n _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      have hgt4 : 4 < n := by omega
      obtain ⟨k, hk1, hlt⟩ := hdesc n hgt4
      rw [hstep31, ← modTenTriplet_step_iterate_eq] at hlt
      exact ⟨k, hk1, hlt⟩
    intro n hn
    obtain ⟨k, hk⟩ := hM n hn
    rw [modTenTriplet_step_iterate_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk1 | hk2 | hk3 | hk4
    · obtain ⟨j, hj⟩ := hsmall 1 (by decide)
      exact ⟨j + k, by rw [Function.iterate_add_apply, hk1, hj]⟩
    · obtain ⟨j, hj⟩ := hsmall 2 (by decide)
      exact ⟨j + k, by rw [Function.iterate_add_apply, hk2, hj]⟩
    · obtain ⟨j, hj⟩ := hsmall 3 (by decide)
      exact ⟨j + k, by rw [Function.iterate_add_apply, hk3, hj]⟩
    · exact ⟨k, hk4⟩
  have hmain := modTenTriplet.isStronglyAdmissible_of_hits_cycles
    {({4, 8, 16, 24, 32, 40} : Finset ℕ)} (Finset.singleton_nonempty _)
    (by
      intro Ω hΩ
      rw [Finset.mem_singleton] at hΩ
      subst hΩ
      exact modTenTriplet_isCycle_trivial)
    (by
      intro n hn
      obtain ⟨k, hk⟩ := hreach4 n hn
      refine ⟨{4, 8, 16, 24, 32, 40}, Finset.mem_singleton.mpr rfl, k, ?_⟩
      rw [modTenTriplet_step_iterate_eq, hk]
      decide)
  rcases hmain with ⟨hstrong, hcyc⟩
  have hconj : ModTenTripletConjecture := by
    refine ⟨hstrong, ⟨?_, ?_⟩, ?_⟩
    · rw [hcyc, Finset.coe_singleton]; exact Set.finite_singleton _
    · rw [hcyc, Finset.coe_singleton]; exact Set.ncard_singleton _
    · simpa using hcyc
  exact ⟨hconj, hreach4⟩

/-! ### 3. Algorithm 2: Backward Mapping and Inverse Graphs (Subsection 4.2) -/

namespace CollatzTriplet

/-- The backward mapping $T^{-1}(n) = \{m \in \mathbb{N}_{\ge 1} : T(m) = n\}$ computed by
Algorithm 2 (`Bouhamidi_ArXiv.tex:877-899`). -/
@[expose] def backwardStep (t : CollatzTriplet) (n : ℕ) : Finset ℕ :=
  insert (t.d * n)
    ((Finset.Icc 1 (t.d - 1)).biUnion fun r ↦
      let R : ℤ := if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ)
      let m_num : ℤ := (t.d : ℤ) * (n : ℤ) - t.β * R
      let m : ℕ := (m_num / (t.α : ℤ)).toNat
      if 0 ≤ m_num ∧ (t.α : ℤ) ∣ m_num ∧ 0 < m ∧ m % t.d = r then {m} else ∅)

private lemma κ₀_mul_emod_eq_of_mod_eq (t : CollatzTriplet) {m r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ t.d - 1) (hmod : m % t.d = r) :
    (t.κ₀ * (m : ℤ)) % (t.d : ℤ) =
      if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ) := by
  have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
  rcases t.κ₀_eq_one_or_neg_one with hκ | hκ
  · rw [ite_eq_left hκ, hκ, one_mul]
    have hmod_z : (m : ℤ) % (t.d : ℤ) = ((m % t.d : ℕ) : ℤ) := Int.natCast_emod m t.d
    rw [hmod_z, hmod]
  · have hne : t.κ₀ ≠ 1 := by rw [hκ]; decide
    rw [ite_eq_right hne, hκ, neg_one_mul]
    have hdm : t.d * (m / t.d) + r = m := by rw [← hmod]; exact Nat.div_add_mod m t.d
    have hdm_z : (m : ℤ) = (t.d : ℤ) * ((m / t.d : ℕ) : ℤ) + (r : ℤ) := by
      have : ((t.d * (m / t.d) + r : ℕ) : ℤ) = (m : ℤ) := congrArg Nat.cast hdm
      rw [Nat.cast_add, Nat.cast_mul] at this
      linarith
    have heq : -(m : ℤ) = (t.d : ℤ) * (-((m / t.d : ℕ) : ℤ) - 1) + ((t.d : ℤ) - (r : ℤ)) := by
      linarith
    rw [heq, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Exactness of Algorithm 2 (`Bouhamidi_ArXiv.tex:877-906`): for every `CollatzTriplet` $t$
and all positive integers $n \ge 1$ and $m \ge 1$,
$$m \in t.\mathrm{backwardStep}(n) \iff T(m) = n.$$ -/
theorem mem_backwardStep_iff (t : CollatzTriplet)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    m ∈ t.backwardStep n ↔ t.step m = n := by
  simp only [backwardStep, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨r, ⟨hr1, hr2⟩, hr_mem⟩)
    · rw [t.step_of_dvd (dvd_mul_right t.d n), Nat.mul_div_cancel_left n t.d_pos]
    · by_cases hcond :
          0 ≤ (t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ)) ∧
          (t.α : ℤ) ∣ ((t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ))) ∧
          0 < (((t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ))) / (t.α : ℤ)).toNat ∧
          (((t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ))) / (t.α : ℤ)).toNat % t.d = r
      · rw [ite_eq_left hcond, Finset.mem_singleton] at hr_mem
        rcases hcond with ⟨hnonneg, hdvd_α, -, hmod_r⟩
        rw [← hr_mem] at hmod_r
        have hnd : ¬ t.d ∣ m := by
          intro hdvd
          have h0 := Nat.mod_eq_zero_of_dvd hdvd
          omega
        have hrem := t.κ₀_mul_emod_eq_of_mod_eq hr1 hr2 hmod_r
        have hm_cast :
            (m : ℤ) =
              ((t.d : ℤ) * (n : ℤ) -
                t.β * (if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ))) / (t.α : ℤ) := by
          rw [hr_mem]
          exact Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (Nat.cast_nonneg t.α))
        have hα_mul :
            (t.α : ℤ) * (m : ℤ) =
              (t.d : ℤ) * (n : ℤ) -
                t.β * (if t.κ₀ = 1 then (r : ℤ) else (t.d : ℤ) - (r : ℤ)) := by
          rw [hm_cast]
          exact Int.mul_ediv_cancel' hdvd_α
        have hdn_nonneg : (0 : ℤ) ≤ (t.d : ℤ) * (n : ℤ) :=
          mul_nonneg (Nat.cast_nonneg t.d) (Nat.cast_nonneg n)
        have hnum_nonneg :
            0 ≤ (t.α : ℤ) * (m : ℤ) + t.β * ((t.κ₀ * (m : ℤ)) % (t.d : ℤ)) := by
          rw [hrem]
          linarith
        have hmul_step := t.d_mul_step_of_not_dvd hnd hnum_nonneg
        have hd_mul_eq : (t.d : ℤ) * (t.step m : ℤ) = (t.d : ℤ) * (n : ℤ) := by
          rw [hmul_step, hrem]
          linarith
        have hd_ne : (t.d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt t.d_pos)
        exact Int.ofNat.inj (mul_left_cancel₀ hd_ne hd_mul_eq)
      · rw [ite_eq_right hcond] at hr_mem
        simp at hr_mem
  · intro hstep
    by_cases hd : t.d ∣ m
    · left
      rw [← hstep, t.step_of_dvd hd, Nat.mul_div_cancel' hd]
    · right
      have hd_ge2 : 2 ≤ t.d := t.two_le_d
      have hmod_ne : m % t.d ≠ 0 := fun h0 ↦ hd (Nat.dvd_of_mod_eq_zero h0)
      have hmod_lt : m % t.d < t.d := Nat.mod_lt m t.d_pos
      have hr1 : 1 ≤ m % t.d := by omega
      have hr2 : m % t.d ≤ t.d - 1 := by omega
      refine ⟨m % t.d, ⟨hr1, hr2⟩, ?_⟩
      have hrem := t.κ₀_mul_emod_eq_of_mod_eq hr1 hr2 rfl
      have hstep_pos : 1 ≤ t.step m := hstep ▸ hn
      rw [t.step_of_not_dvd hd] at hstep_pos
      have hdiv_pos :
          0 < ((t.α : ℤ) * (m : ℤ) + t.β * ((t.κ₀ * (m : ℤ)) % (t.d : ℤ))) / (t.d : ℤ) := by
        by_contra! hle
        have h0 :
            (((t.α : ℤ) * (m : ℤ) +
              t.β * ((t.κ₀ * (m : ℤ)) % (t.d : ℤ))) / (t.d : ℤ)).toNat = 0 :=
          Int.toNat_of_nonpos hle
        omega
      have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
      have hnum_nonneg :
          0 ≤ (t.α : ℤ) * (m : ℤ) + t.β * ((t.κ₀ * (m : ℤ)) % (t.d : ℤ)) := by
        have hle := Int.ediv_mul_le
          ((t.α : ℤ) * (m : ℤ) + t.β * ((t.κ₀ * (m : ℤ)) % (t.d : ℤ))) (ne_of_gt hd_pos)
        nlinarith
      have hmul_step := t.d_mul_step_of_not_dvd hd hnum_nonneg
      rw [hstep, hrem] at hmul_step
      have hm_num_eq :
          (t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then ((m % t.d : ℕ) : ℤ) else (t.d : ℤ) - ((m % t.d : ℕ) : ℤ)) =
            (t.α : ℤ) * (m : ℤ) := by
        linarith
      have hα_ne : (t.α : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt t.α_pos)
      have hquot_eq :
          (((t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then ((m % t.d : ℕ) : ℤ)
              else (t.d : ℤ) - ((m % t.d : ℕ) : ℤ))) / (t.α : ℤ)).toNat = m := by
        rw [hm_num_eq, Int.mul_ediv_cancel_left _ hα_ne, Int.toNat_natCast]
      have hcond :
          0 ≤ (t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then ((m % t.d : ℕ) : ℤ) else (t.d : ℤ) - ((m % t.d : ℕ) : ℤ)) ∧
          (t.α : ℤ) ∣ ((t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then ((m % t.d : ℕ) : ℤ)
              else (t.d : ℤ) - ((m % t.d : ℕ) : ℤ))) ∧
          0 < (((t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then ((m % t.d : ℕ) : ℤ)
              else (t.d : ℤ) - ((m % t.d : ℕ) : ℤ))) / (t.α : ℤ)).toNat ∧
          (((t.d : ℤ) * (n : ℤ) -
            t.β * (if t.κ₀ = 1 then ((m % t.d : ℕ) : ℤ)
              else (t.d : ℤ) - ((m % t.d : ℕ) : ℤ))) / (t.α : ℤ)).toNat % t.d = m % t.d := by
        rw [hquot_eq]
        refine ⟨?_, ⟨m, hm_num_eq⟩, hm, rfl⟩
        rw [hm_num_eq]
        exact mul_nonneg (Nat.cast_nonneg t.α) (Nat.cast_nonneg m)
      rw [ite_eq_left hcond, Finset.mem_singleton]
      exact hquot_eq.symm

/-- Directed edge relation $m \to n$ of the inverse graph from Subsection 4.2 (line 907):
$m, n \ge 1$ and $T(m) = n$ (equivalently $m \in t.\mathrm{backwardStep}(n)$). -/
@[expose] def BackwardEdge (t : CollatzTriplet) (m n : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ n ∧ t.step m = n

/-- Edge equivalence with Algorithm 2: for every `CollatzTriplet` $t$, $m \to n$ is a directed
edge of the inverse graph iff $1 \le m$, $1 \le n$, and $m \in t.\mathrm{backwardStep}(n)$. -/
theorem backwardEdge_iff_mem_backwardStep (t : CollatzTriplet) (m n : ℕ) :
    t.BackwardEdge m n ↔ 1 ≤ m ∧ 1 ≤ n ∧ m ∈ t.backwardStep n := by
  unfold BackwardEdge
  constructor
  · rintro ⟨hm, hn, hstep⟩
    exact ⟨hm, hn, (t.mem_backwardStep_iff hn hm).mpr hstep⟩
  · rintro ⟨hm, hn, hmem⟩
    exact ⟨hm, hn, (t.mem_backwardStep_iff hn hm).mp hmem⟩

/-- The backward orbit of a target set $S \subseteq \mathbb{N}$ under $T$: all $m \in \mathbb{N}$
from which $S$ is reachable via a directed path in the inverse graph (Subsection 4.2, line 906). -/
@[expose] def backwardOrbit (t : CollatzTriplet) (S : Set ℕ) : Set ℕ :=
  {m : ℕ | ∃ k : ℕ, t.step^[k] m ∈ S}

private lemma exists_periodic_segment_of_bddAbove (t : CollatzTriplet) (n₀ : ℕ)
    (hbdd : BddAbove (t.trajectory n₀)) :
    ∃ a k : ℕ, 1 ≤ k ∧ t.step^[k] (t.step^[a] n₀) = t.step^[a] n₀ := by
  have hfin : (t.trajectory n₀).Finite := (t.bddAbove_trajectory_iff_finite n₀).mp hbdd
  have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ t.step^[k] n₀) :=
    fun hinj ↦ Set.infinite_range_of_injective hinj hfin
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨a, b, hab_eq, hab_ne⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · refine ⟨a, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show b - a + a = b by omega, hab_eq]
  · exact absurd rfl hab_ne
  · refine ⟨b, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show a - b + b = a by omega, hab_eq.symm]

private lemma iterate_mul_period' {f : ℕ → ℕ} {x k : ℕ} (hper : f^[k] x = x) (q : ℕ) :
    f^[q * k] x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]

private lemma iterate_mod_period' {f : ℕ → ℕ} {x k : ℕ} (hper : f^[k] x = x) (m : ℕ) :
    f^[m % k] x = f^[m] x := by
  calc
    f^[m % k] x = f^[m % k] (f^[m / k * k] x) := by rw [iterate_mul_period' hper]
    _ = f^[m % k + k * (m / k)] x := by rw [← Function.iterate_add_apply, Nat.mul_comm]
    _ = f^[m] x := by rw [Nat.mod_add_div m k]

/-- Every bounded trajectory of a `MapsPosToPos` triplet starting at $n_0 \ge 1$ eventually enters
a cycle $\Omega \in \mathrm{Cycl}(t)$. -/
theorem exists_cycle_of_bddAbove_trajectory_of_mapsPosToPos (t : CollatzTriplet)
    (hpos : t.MapsPosToPos) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hbdd : BddAbove (t.trajectory n₀)) :
    ∃ Ω ∈ t.cycles, ∃ a : ℕ, t.step^[a] n₀ ∈ Ω := by
  obtain ⟨a, p, hp, hper_a⟩ := exists_periodic_segment_of_bddAbove t n₀ hbdd
  obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℕ, x₀ = t.step^[a] n₀ := ⟨_, rfl⟩
  have hx₀_pos : 1 ≤ x₀ := hx₀_def ▸ hpos.iterate hn₀ a
  have hper_x₀ : t.step^[p] x₀ = x₀ := hx₀_def ▸ hper_a
  classical
  have hex : ∃ m ≥ 1, t.step^[m] x₀ = x₀ := ⟨p, hp, hper_x₀⟩
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ t.step^[k] x₀ = x₀ := Nat.find_spec hex
  let S := (Finset.range k).image (fun j ↦ t.step^[j] x₀)
  have hS_inj : Set.InjOn (fun j ↦ t.step^[j] x₀) (Finset.range k) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
    · have hstep_i : t.step^[k - i] (t.step^[j] x₀) = t.step^[k - i] (t.step^[i] x₀) := by
        dsimp only at hij
        rw [hij]
      rw [← Function.iterate_add_apply, show k - i + j = (j - i) + k by omega,
        Function.iterate_add_apply, hk_spec.2,
        ← Function.iterate_add_apply, show k - i + i = k by omega, hk_spec.2] at hstep_i
      exact Nat.find_min hex (by omega) ⟨by omega, hstep_i⟩
    · exact hne rfl
    · have hstep_j : t.step^[k - j] (t.step^[i] x₀) = t.step^[k - j] (t.step^[j] x₀) := by
        dsimp only at hij
        rw [hij]
      rw [← Function.iterate_add_apply, show k - j + i = (i - j) + k by omega,
        Function.iterate_add_apply, hk_spec.2,
        ← Function.iterate_add_apply, show k - j + j = k by omega, hk_spec.2] at hstep_j
      exact Nat.find_min hex (by omega) ⟨by omega, hstep_j⟩
  have hS_card : S.card = k := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hS_nonempty : S.Nonempty := by rw [← Finset.card_pos, hS_card]; exact hk_spec.1
  let ω := S.min' hS_nonempty
  rcases Finset.mem_image.mp (Finset.min'_mem S hS_nonempty) with ⟨j₀, hj₀, hj₀_eq⟩
  change t.step^[j₀] x₀ = ω at hj₀_eq
  have hS_eq_ω : S = (Finset.range k).image (fun j ↦ t.step^[j] ω) := by
    ext y
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(j + k - j₀) % k, Nat.mod_lt _ hk_spec.1, ?_⟩
      rw [← hj₀_eq, ← Function.iterate_add_apply, ← iterate_mod_period' hk_spec.2]
      have hj₀_lt : j₀ < k := Finset.mem_range.mp hj₀
      have hcong : ((j + k - j₀) % k + j₀) % k = j % k := by
        calc
          ((j + k - j₀) % k + j₀) % k = (j + k - j₀ + j₀) % k := by simp [Nat.add_mod]
          _ = (j + k) % k := by congr 1; omega
          _ = j % k := Nat.add_mod_right j k
      rw [hcong, iterate_mod_period' hk_spec.2]
    · rintro ⟨j, _, rfl⟩
      refine ⟨(j + j₀) % k, Nat.mod_lt _ hk_spec.1, ?_⟩
      rw [← hj₀_eq, ← Function.iterate_add_apply, iterate_mod_period' hk_spec.2]
  have hS_cyc : t.IsCycle S := by
    rw [hS_eq_ω]
    refine t.isCycle_of_cycle_data ?_ hk_spec.1 ?_ ?_ ?_
    · rw [← hj₀_eq]; exact hpos.iterate hx₀_pos j₀
    · rw [← hS_eq_ω]; exact hS_card
    · rw [← hj₀_eq, ← Function.iterate_add_apply, Nat.add_comm k j₀,
        Function.iterate_add_apply, hk_spec.2]
    · intro j hj
      exact Finset.min'_le S _
        (by rw [hS_eq_ω]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  refine ⟨S, hS_cyc, a, ?_⟩
  rw [← hx₀_def]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_spec.1, rfl⟩

/-- Inverse-graph reformulation of strong admissibility (Subsection 4.2, line 906): for a
`MapsPosToPos` triplet $t$ and a finite nonempty collection $C$ of cycles of $t$, $t$ is strongly
admissible with `t.cycles = C` if and only if every positive integer $n \ge 1$ lies in the backward
orbit of $\bigcup_{\Omega \in C} \Omega$. -/
theorem isStronglyAdmissible_iff_forall_mem_backwardOrbit (t : CollatzTriplet)
    (hpos : t.MapsPosToPos) (C : Finset (Finset ℕ)) (hC_nonempty : C.Nonempty)
    (hC_cyc : ∀ Ω ∈ C, t.IsCycle Ω) :
    (t.IsStronglyAdmissible ∧ t.cycles = (C : Set (Finset ℕ))) ↔
      ∀ n : ℕ, 1 ≤ n → n ∈ t.backwardOrbit (⋃ Ω ∈ C, (Ω : Set ℕ)) := by
  constructor
  · rintro ⟨⟨-, hbdd⟩, hcyc⟩ n hn
    obtain ⟨Ω, hΩ, k, hk⟩ :=
      t.exists_cycle_of_bddAbove_trajectory_of_mapsPosToPos hpos hn (hbdd n hn)
    rw [hcyc, Finset.mem_coe] at hΩ
    exact ⟨k, Set.mem_iUnion₂.mpr ⟨Ω, hΩ, hk⟩⟩
  · intro horb
    refine t.isStronglyAdmissible_of_hits_cycles C hC_nonempty hC_cyc fun n hn ↦ ?_
    obtain ⟨k, hk⟩ := horb n hn
    obtain ⟨Ω, hΩC, hkΩ⟩ := Set.mem_iUnion₂.mp hk
    exact ⟨Ω, hΩC, k, hkΩ⟩

end CollatzTriplet

/-- Concrete backward-mapping evaluations for Figure 3. -/
theorem backwardStep_examples :
    classicalCollatzTriplet.backwardStep 2 = ({4, 1} : Finset ℕ) ∧
      classicalCollatzTriplet.backwardStep 8 = ({16, 5} : Finset ℕ) ∧
      modTenTriplet.backwardStep 4 = ({40, 2} : Finset ℕ) ∧
      modTenTriplet.backwardStep 40 = ({400, 32, 28} : Finset ℕ) := by
  decide

/-! ### 4. Compiled-Source Discrepancy Witnesses (`README.md#formalization-notes`) -/

/-- Discrepancy Note 1 (`Bouhamidi_ArXiv.tex:177-180`, Eq. (5)): $(d, \alpha, \beta)_{\kappa_0} =
(3, 4, -2)_{-1}$ satisfies $\alpha + \kappa_0 \beta > (\kappa_0 - 1)/2$ and
$d \mid (\alpha + \kappa_0 \beta)$, yet $T(1) = 0 \notin \{1, 2, 3, \ldots\}$. -/
theorem erratum1_counterexample :
    ∃ t : CollatzTriplet, t.d = 3 ∧ t.α = 4 ∧ t.β = -2 ∧ t.κ₀ = -1 ∧ t.step 1 = 0 := by
  refine ⟨⟨3, 4, -2, -1, by decide, by decide, by decide, by decide, Or.inr rfl,
    by decide, by decide⟩, rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- Discrepancy Note 2 (`Bouhamidi_ArXiv.tex:268`, Example 2.1): for $(12, 14, 10)_+$,
$T(22) = 34 \neq 4$, so $\{4, 8, 16, 22\}$ has cardinality $4 \neq 6$ and is not closed
under $T$. -/
theorem erratum2_counterexample :
    triplet121410.step 22 = 34 ∧ ({4, 8, 16, 22} : Finset ℕ).card = 4 := by
  decide

/-- Discrepancy Note 3 (`Bouhamidi_ArXiv.tex:324-325`, Conjecture 2.1(2)(b)): for
$(p, q) = (5, 2)$, $(2^p + 2^q, 2^p + 2^{q+1}, 2^p)_+ = (36, 40, 32)_+$, whereas $(36, 40, 30)_+$
fails $36 \mid (40 + 30)$. -/
theorem erratum3_counterexample :
    (twoPowSumTriplet 5 2 (by decide)).d = 36 ∧
      (twoPowSumTriplet 5 2 (by decide)).α = 40 ∧
      (twoPowSumTriplet 5 2 (by decide)).β = 32 ∧
      ¬ ((36 : ℤ) ∣ (40 + 30)) := by
  decide

/-- Discrepancy Note 4 (`Bouhamidi_ArXiv.tex:421`, Example 2.2(4)): for $(p, q) = (25, 0)$,
$2^{25} = 33554432 \neq 33445532$. -/
theorem erratum4_counterexample :
    (twoPowSumTriplet 25 0 (by decide)).d = 33554433 ∧
      (twoPowSumTriplet 25 0 (by decide)).α = 33554434 ∧
      (twoPowSumTriplet 25 0 (by decide)).β = 33554432 := by
  decide

/-- Discrepancy Note 5a (`Bouhamidi_ArXiv.tex:547-549`, Theorem 3.1 Eq. (20)): for $(3, 4, 2)_+$,
$14 = 4 \cdot 3^1 + 2 \in \mathrm{cycleMinima}$ gives $\sigma_\infty(14) = 0$, whereas
$\sigma_\infty(\alpha^{s_1(2)} \cdot 4 + T(2)) + 1 = \sigma_\infty(20) + 1 \neq 0$. -/
theorem erratum5_theorem3_1_counterexample :
    let t := twoPowSumTriplet 1 0 (by decide)
    t.totalStoppingTime (4 * t.d ^ 1 + 2) ≠
      t.totalStoppingTime (t.α ^ t.nonDivCount 2 1 * 4 + t.step^[1] 2) + 1 := by
  intro t
  have h14_min : 4 * t.d ^ 1 + 2 ∈ t.cycleMinima := by
    have heq : 4 * t.d ^ 1 + 2 = 14 := by decide
    rw [heq]
    exact isCycle_toFinset_min_mem_cycleMinima exceptionalCycle_1_0_isCycle rfl (by decide)
  have h0 : t.totalStoppingTime (4 * t.d ^ 1 + 2) = 0 :=
    le_antisymm (t.totalStoppingTime_le_of_mem (k := 0) h14_min) bot_le
  rw [h0]
  cases h : t.totalStoppingTime (t.α ^ t.nonDivCount 2 1 * 4 + t.step^[1] 2) with
  | top => simp
  | coe m =>
    intro hcontra
    cases hcontra

/-- Discrepancy Note 5b (`Bouhamidi_ArXiv.tex:588-593`, Theorem 3.2 Eq. (22)): for
$(3, 5, 4)_+$ ($\alpha + \kappa_0 \beta = 9 = 3^2$, $\nu_0 = 2$),
$16 = 5 \cdot 3^1 + 1 \in \mathrm{cycleMinima}$ gives $\sigma_\infty(16) = 0$, refuting
$\sigma_\infty(5 \cdot 3^1 + 1) = \sigma_\infty(28) + 1$. -/
theorem erratum5_theorem3_2_counterexample :
    let t : CollatzTriplet :=
      ⟨3, 5, 4, 1, by decide, by decide, by decide, by decide, Or.inl rfl, by decide, by decide⟩
    t.β = t.κ₀ * ((t.d : ℤ) ^ 2 - (t.α : ℤ)) ∧
      t.totalStoppingTime ((5 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat ≠
        t.totalStoppingTime ((5 : ℤ) * (t.α : ℤ) ^ (1 / 2 + 1) +
          t.κ₀ * (1 : ℕ) * (t.d : ℤ) ^ (2 - 1 % 2)).toNat + 1 := by
  intro t
  refine ⟨by decide, ?_⟩
  have hcyc16 : t.IsCycle ({16, 28, 48} : Finset ℕ) := by
    have heq : ({16, 28, 48} : Finset ℕ) =
        (Finset.range 3).image (fun j ↦ t.step^[j] 16) := by decide
    rw [heq]
    refine t.isCycle_of_cycle_data (by decide) (by decide) (by decide) (by decide) ?_
    intro j hj
    rcases j with _ | _ | _ | j <;> first | decide | omega
  have h16_min : ((5 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat ∈ t.cycleMinima := by
    have heq : ((5 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat = 16 := by decide
    rw [heq]
    refine ⟨{16, 28, 48}, hcyc16, by decide, by decide, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have h0 : t.totalStoppingTime ((5 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat = 0 :=
    le_antisymm (t.totalStoppingTime_le_of_mem (k := 0) h16_min) bot_le
  rw [h0]
  cases h : t.totalStoppingTime ((5 : ℤ) * (t.α : ℤ) ^ (1 / 2 + 1) +
      t.κ₀ * (1 : ℕ) * (t.d : ℤ) ^ (2 - 1 % 2)).toNat with
  | top => simp
  | coe m =>
    intro hcontra
    cases hcontra

/-- Discrepancy Note 5c (`Bouhamidi_ArXiv.tex:638-640`, Theorem 3.3 Eq. (26)): for
$(2, 3, -1)_+$ ($\alpha = d + 1$, $\beta = -\kappa_0$),
$5 = 2 \cdot 2^1 + 1 \in \mathrm{cycleMinima}$ gives $\sigma_\infty(5) = 0$, refuting
$\sigma_\infty(2 \cdot 2^1 + 1) = \sigma_\infty(7) + 1$. -/
theorem erratum5_theorem3_3_counterexample :
    let t : CollatzTriplet :=
      ⟨2, 3, -1, 1, by decide, by decide, by decide, by decide, Or.inl rfl, by decide, by decide⟩
    t.α = t.d + 1 ∧ t.β = -t.κ₀ ∧
      t.totalStoppingTime ((2 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat ≠
        t.totalStoppingTime ((2 : ℤ) * (t.α : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat + 1 := by
  intro t
  refine ⟨rfl, rfl, ?_⟩
  have hcyc5 : t.IsCycle ({5, 7, 10} : Finset ℕ) := by
    have heq : ({5, 7, 10} : Finset ℕ) =
        (Finset.range 3).image (fun j ↦ t.step^[j] 5) := by decide
    rw [heq]
    refine t.isCycle_of_cycle_data (by decide) (by decide) (by decide) (by decide) ?_
    intro j hj
    rcases j with _ | _ | _ | j <;> first | decide | omega
  have h5_min : ((2 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat ∈ t.cycleMinima := by
    have heq : ((2 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat = 5 := by decide
    rw [heq]
    refine ⟨{5, 7, 10}, hcyc5, by decide, by decide, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have h0 : t.totalStoppingTime ((2 : ℤ) * (t.d : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat = 0 :=
    le_antisymm (t.totalStoppingTime_le_of_mem (k := 0) h5_min) bot_le
  rw [h0]
  cases h : t.totalStoppingTime ((2 : ℤ) * (t.α : ℤ) ^ 1 + t.κ₀ * (1 : ℕ)).toNat with
  | top => simp
  | coe m =>
    intro hcontra
    cases hcontra

/-- Witness showing that Theorem 3.1 Eq. (18) (`Bouhamidi_ArXiv.tex:539-541`) fails without
`MapsPosToPos`: $(3, 4, -5)_{-1}$ satisfies Eq. (5) ($4 + (-1)(-5) = 9 > -1$ and $3 \mid 9$), yet
$T(1 \cdot 3^1 + 1) = T(4) = 2 \neq 4 \cdot 1 \cdot 3^0 + T(1) = 4$. -/
theorem theorem3_1_without_mapsPosToPos_counterexample :
    ∃ t : CollatzTriplet, ¬ t.MapsPosToPos ∧
      t.step (1 * t.d ^ 1 + 1) ≠ t.α ^ t.nonDivIndicator 1 * 1 * t.d ^ (1 - 1) + t.step 1 := by
  let t : CollatzTriplet :=
    ⟨3, 4, -5, -1, by decide, by decide, by decide, by decide, Or.inr rfl, by decide, by decide⟩
  refine ⟨t, ?_, by decide⟩
  intro hpos
  have h1 : 1 ≤ t.step 1 := hpos 1 le_rfl
  have h0 : t.step 1 = 0 := by decide
  omega

/-- Non-vacuity witness for `CollatzTriplet.MapsPosToPos` with $\kappa_0 = -1$:
$(3, 4, 1)_{-1}$ satisfies `t.MapsPosToPos`, $\kappa_0 = -1$, $\alpha = d + 1$, and
$\beta = -\kappa_0$. -/
theorem mapsPosToPos_neg_one_witness :
    ∃ t : CollatzTriplet, t.MapsPosToPos ∧ t.κ₀ = -1 ∧ t.α = t.d + 1 ∧ t.β = -t.κ₀ := by
  let t : CollatzTriplet :=
    ⟨3, 4, 1, -1, by decide, by decide, by decide, by decide, Or.inr rfl, by decide, by decide⟩
  exact ⟨t, t.mapsPosToPos_of_d_add_one rfl rfl, rfl, rfl, rfl⟩

/-- Boundary witness for Theorem 3.3 (`Bouhamidi_ArXiv.tex:625-640`, Eqs. (24) & (26)): for
$(3, 4, 1)_{-1}$ ($\alpha = d + 1$, $\beta = -\kappa_0$, $\kappa_0 = -1$), taking $a = 1$,
$k = 0$, $r = 2 \in \{1, \ldots, d - 1\}$ yields $a d^k + \kappa_0 r = -1 < 1$, showing why
$1 \le a d^k + \kappa_0 r$ is required when $k = 0$ and $\kappa_0 = -1$. -/
theorem theorem3_3_k0_domain_witness :
    ∃ (t : CollatzTriplet) (a r : ℕ),
      t.α = t.d + 1 ∧ t.β = -t.κ₀ ∧ t.κ₀ = -1 ∧
      1 ≤ a ∧ 1 ≤ r ∧ r ≤ t.d - 1 ∧
      (a : ℤ) * (t.d : ℤ) ^ 0 + t.κ₀ * (r : ℤ) < 1 := by
  let t : CollatzTriplet :=
    ⟨3, 4, 1, -1, by decide, by decide, by decide, by decide, Or.inr rfl, by decide, by decide⟩
  exact ⟨t, 1, 2, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

end Papers.arxiv_2601_06208
