module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PeriodicPts.InjectiveFunctionalGraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2610_10967.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# State Transition Network and Cycle Length Spectrum

Formalizes Section 2.2 of Zhu and Richard (`arXiv:2610.10967`): the directed state transition
network of a finite endofunction (in particular, a finite periodic ECA realization `R_n`), the
four-way vertex partition into Garden of Eden, fixed, cyclic, and transient states, uniqueness
of the periodic cycle in each connected component, the cycle length spectrum `Γ_{R_n}`,
spectral invariance under symmetry equivalence of ECA rules, and full verification of
Example 2.1 / Figure 3 (ECA 74 for `n = 4`).

## Main declarations

- `Papers.«arxiv-2610.10967».IsGardenOfEden`, `Papers.«arxiv-2610.10967».IsFixedVertex`,
  `Papers.«arxiv-2610.10967».IsCyclicVertex`, `Papers.«arxiv-2610.10967».IsTransientVertex`:
  Four-way classification of vertices in the state transition network.
- `Papers.«arxiv-2610.10967».vertex_partition`: Exhaustiveness and mutual exclusivity of the
  four vertex classes.
- `Papers.«arxiv-2610.10967».cycleLengthSpectrum`: Multiset `Γ_T` of unique cycle lengths across
  the connected components of a finite state transition network.
- `Papers.«arxiv-2610.10967».card_cycleLengthSpectrum`,
  `Papers.«arxiv-2610.10967».sum_cycleLengthSpectrum`,
  `Papers.«arxiv-2610.10967».unique_periodic_orbit_in_comp`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_eq_of_periodicPts_equiv`: Component count,
  periodic-state count, component cycle uniqueness, and periodic-restriction conjugacy invariance.
- `Papers.«arxiv-2610.10967».cycleLengthSpectrum_globalRule_of_ruleEquiv`: Invariance of the
  cycle length spectrum across each of the 88 Li–Packard ECA symmetry clusters.
- `Papers.«arxiv-2610.10967».eca74_n4_transitions`,
  `Papers.«arxiv-2610.10967».eca74_n4_fig3_lsb_transitions`,
  `Papers.«arxiv-2610.10967».eca74_n4_vertex_counts`,
  `Papers.«arxiv-2610.10967».eca74_n4_cycleLengthSpectrum`: Complete verification of
  Example 2.1 and Figure 3 (`Γ_{74_4} = {1, 4}`).

## Source correspondence

- `ECA.tex`, Section 2.2 (`\label{sec_stn}`, `\eqref{eq_cycle_sp}`,
  Example 2.1 `\label{Ex_1}`, Figure 3 `\label{fig_74}`).
-/

public section

namespace Papers.arxiv_2610_10967

open Function Dynamics

/-- A Garden of Eden vertex has in-degree `0`, i.e., does not lie in the range of `T`. -/
@[expose] def IsGardenOfEden {α : Type*} (T : α → α) (u : α) : Prop :=
  u ∉ Set.range T

lemma isGardenOfEden_def {α : Type*} (T : α → α) (u : α) :
    IsGardenOfEden T u = (u ∉ Set.range T) :=
  rfl

@[simp]
lemma isGardenOfEden_iff {α : Type*} (T : α → α) (u : α) :
    IsGardenOfEden T u ↔ u ∉ Set.range T :=
  Iff.rfl

/-- A fixed vertex (loop `C_1`) satisfies `T u = u`. -/
@[expose] def IsFixedVertex {α : Type*} (T : α → α) (u : α) : Prop :=
  T u = u

lemma isFixedVertex_def {α : Type*} (T : α → α) (u : α) :
    IsFixedVertex T u = (T u = u) :=
  rfl

@[simp]
lemma isFixedVertex_iff {α : Type*} (T : α → α) (u : α) :
    IsFixedVertex T u ↔ T u = u :=
  Iff.rfl

/-- A cyclic vertex belongs to a periodic cycle `C_m` with `m ≥ 2`
(`u ∈ periodicPts T`, `T u ≠ u`). -/
@[expose] def IsCyclicVertex {α : Type*} (T : α → α) (u : α) : Prop :=
  u ∈ periodicPts T ∧ T u ≠ u

lemma isCyclicVertex_def {α : Type*} (T : α → α) (u : α) :
    IsCyclicVertex T u = (u ∈ periodicPts T ∧ T u ≠ u) :=
  rfl

@[simp]
lemma isCyclicVertex_iff {α : Type*} (T : α → α) (u : α) :
    IsCyclicVertex T u ↔ u ∈ periodicPts T ∧ T u ≠ u :=
  Iff.rfl

/-- A transient vertex lies in the image of `T` without being periodic. -/
@[expose] def IsTransientVertex {α : Type*} (T : α → α) (u : α) : Prop :=
  u ∈ Set.range T ∧ u ∉ periodicPts T

lemma isTransientVertex_def {α : Type*} (T : α → α) (u : α) :
    IsTransientVertex T u = (u ∈ Set.range T ∧ u ∉ periodicPts T) :=
  rfl

@[simp]
lemma isTransientVertex_iff {α : Type*} (T : α → α) (u : α) :
    IsTransientVertex T u ↔ u ∈ Set.range T ∧ u ∉ periodicPts T :=
  Iff.rfl

/-- Characterization of periodic vertices as fixed or cyclic vertices. -/
theorem mem_periodicPts_iff_fixed_or_cyclic {α : Type*} (T : α → α) (u : α) :
    u ∈ periodicPts T ↔ IsFixedVertex T u ∨ IsCyclicVertex T u := by
  constructor
  · intro hu
    by_cases hfix : T u = u
    · exact Or.inl hfix
    · exact Or.inr ⟨hu, hfix⟩
  · rintro (hfix | ⟨hu, _⟩)
    · exact mk_mem_periodicPts zero_lt_one hfix
    · exact hu

/-- Characterization of non-periodic vertices as Garden of Eden or transient vertices. -/
theorem notMem_periodicPts_iff_gardenOfEden_or_transient {α : Type*} (T : α → α) (u : α) :
    u ∉ periodicPts T ↔ IsGardenOfEden T u ∨ IsTransientVertex T u := by
  constructor
  · intro hu
    by_cases hr : u ∈ Set.range T
    · exact Or.inr ⟨hr, hu⟩
    · exact Or.inl hr
  · rintro (hgoe | ⟨_, hu⟩)
    · exact fun hper ↦ hgoe (periodicPts_subset_range hper)
    · exact hu

/-- Four-way partition of the vertex set of a state transition network into Garden of Eden,
fixed, cyclic, and transient vertices. -/
theorem vertex_partition {α : Type*} (T : α → α) (u : α) :
    (IsGardenOfEden T u ∨ IsFixedVertex T u ∨ IsCyclicVertex T u ∨ IsTransientVertex T u) ∧
    ¬ (IsGardenOfEden T u ∧ IsFixedVertex T u) ∧
    ¬ (IsGardenOfEden T u ∧ IsCyclicVertex T u) ∧
    ¬ (IsGardenOfEden T u ∧ IsTransientVertex T u) ∧
    ¬ (IsFixedVertex T u ∧ IsCyclicVertex T u) ∧
    ¬ (IsFixedVertex T u ∧ IsTransientVertex T u) ∧
    ¬ (IsCyclicVertex T u ∧ IsTransientVertex T u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hper : u ∈ periodicPts T
    · rcases (mem_periodicPts_iff_fixed_or_cyclic T u).mp hper with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases (notMem_periodicPts_iff_gardenOfEden_or_transient T u).mp hper with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro ⟨hgoe, hfix⟩
    exact hgoe ⟨u, hfix⟩
  · rintro ⟨hgoe, hcyc⟩
    exact hgoe (periodicPts_subset_range hcyc.1)
  · rintro ⟨hgoe, htr⟩
    exact hgoe htr.1
  · rintro ⟨hfix, hcyc⟩
    exact hcyc.2 hfix
  · rintro ⟨hfix, htr⟩
    exact htr.2 (mk_mem_periodicPts zero_lt_one hfix)
  · rintro ⟨hcyc, htr⟩
    exact htr.2 hcyc.1

/-- On a finite state space, every trajectory enters `periodicPts T` within `Fintype.card α`
steps. -/
theorem exists_iterate_mem_periodicPts {α : Type*} [Fintype α] (T : α → α) (x : α) :
    ∃ k ≤ Fintype.card α, (T^[k]) x ∈ periodicPts T := by
  have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) ↦ (T^[k.val]) x) hcard
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨i.val, Nat.le_of_lt_succ i.isLt, mk_mem_periodicPts (by omega : 0 < j.val - i.val) ?_⟩
    rw [IsPeriodicPt, IsFixedPt, ← Function.iterate_add_apply]
    have hadd : j.val - i.val + i.val = j.val := by omega
    rw [hadd]
    exact heq.symm
  · refine ⟨j.val, Nat.le_of_lt_succ j.isLt, mk_mem_periodicPts (by omega : 0 < i.val - j.val) ?_⟩
    rw [IsPeriodicPt, IsFixedPt, ← Function.iterate_add_apply]
    have hadd : i.val - j.val + j.val = i.val := by omega
    rw [hadd]
    exact heq

/-- Two periodic points in the same connected component of `funcGraphSetoid T` lie on the same
periodic orbit. -/
theorem iterate_eq_of_funcGraphRel_of_mem_periodicPts {α : Type*} {T : α → α} {x y : α}
    (hy : y ∈ periodicPts T) (hrel : FuncGraphRel T x y) :
    ∃ r : ℕ, (T^[r]) x = y := by
  obtain ⟨m, n, hmn⟩ := hrel
  have hper : IsPeriodicPt T (minimalPeriod T y) y := isPeriodicPt_minimalPeriod T y
  have hpos : 0 < minimalPeriod T y := minimalPeriod_pos_of_mem_periodicPts hy
  let M := n * minimalPeriod T y
  have hM : IsPeriodicPt T M y := hper.const_mul n
  have hsub : (T^[M - n]) ((T^[n]) y) = y := by
    rw [← Function.iterate_add_apply]
    have hadd : M - n + n = M := by
      have : n ≤ n * minimalPeriod T y := Nat.le_mul_of_pos_right n hpos
      omega
    rw [hadd]
    exact hM
  refine ⟨M - n + m, ?_⟩
  rw [Function.iterate_add_apply, hmn, hsub]

/-- Any two periodic points in the same connected component have equal minimal periods. -/
theorem minimalPeriod_eq_of_funcGraphRel {α : Type*} {T : α → α} {x y : α}
    (hx : x ∈ periodicPts T) (hy : y ∈ periodicPts T) (hrel : FuncGraphRel T x y) :
    minimalPeriod T x = minimalPeriod T y := by
  obtain ⟨r, rfl⟩ := iterate_eq_of_funcGraphRel_of_mem_periodicPts hy hrel
  exact (minimalPeriod_apply_iterate hx r).symm

/-- Every connected component of a finite state transition network contains at least one
periodic vertex. -/
theorem exists_mem_periodicPts_in_comp {α : Type*} [Finite α] (T : α → α)
    (q : Quotient (funcGraphSetoid T)) :
    ∃ u : α, Quotient.mk (funcGraphSetoid T) u = q ∧ u ∈ periodicPts T := by
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨k, _, hk⟩ := exists_iterate_mem_periodicPts T x
  refine ⟨(T^[k]) x, Quotient.sound ?_, hk⟩
  exact ⟨0, k, rfl⟩

/-- Unique cycle length `m ≥ 1` associated to a connected component `q` of a finite state
transition network. -/
@[expose] noncomputable def componentCycleLength {α : Type*} [Finite α] (T : α → α)
    (q : Quotient (funcGraphSetoid T)) : ℕ :=
  minimalPeriod T (Classical.choose (exists_mem_periodicPts_in_comp T q))

lemma componentCycleLength_def {α : Type*} [Finite α] (T : α → α)
    (q : Quotient (funcGraphSetoid T)) :
    componentCycleLength T q =
      minimalPeriod T (Classical.choose (exists_mem_periodicPts_in_comp T q)) :=
  rfl

theorem componentCycleLength_eq_minimalPeriod {α : Type*} [Finite α] (T : α → α) {u : α}
    (hu : u ∈ periodicPts T) :
    componentCycleLength T (Quotient.mk (funcGraphSetoid T) u) = minimalPeriod T u := by
  unfold componentCycleLength
  set w := Classical.choose
    (exists_mem_periodicPts_in_comp T (Quotient.mk (funcGraphSetoid T) u))
  have hw := Classical.choose_spec
    (exists_mem_periodicPts_in_comp T (Quotient.mk (funcGraphSetoid T) u))
  have hrel : FuncGraphRel T w u := Quotient.exact hw.1
  exact minimalPeriod_eq_of_funcGraphRel hw.2 hu hrel

theorem componentCycleLength_pos {α : Type*} [Finite α] (T : α → α)
    (q : Quotient (funcGraphSetoid T)) :
    1 ≤ componentCycleLength T q := by
  have hw := (Classical.choose_spec (exists_mem_periodicPts_in_comp T q)).2
  exact minimalPeriod_pos_of_mem_periodicPts hw

/-- Every connected component of a finite state transition network contains one and only one
periodic cycle (or fixed point): there exists a periodic point `u₀` in component `q` such that
the periodic points in `q` are precisely `{ (T^[r]) u₀ | r < componentCycleLength T q }`. -/
theorem unique_periodic_orbit_in_comp {α : Type*} [Finite α] (T : α → α)
    (q : Quotient (funcGraphSetoid T)) :
    ∃ u₀ : α, Quotient.mk (funcGraphSetoid T) u₀ = q ∧ u₀ ∈ periodicPts T ∧
      Set.BijOn (fun r : Fin (componentCycleLength T q) ↦ (T^[r.val]) u₀) Set.univ
        {v : α | Quotient.mk (funcGraphSetoid T) v = q ∧ v ∈ periodicPts T} := by
  obtain ⟨u₀, hq₀, hu₀⟩ := exists_mem_periodicPts_in_comp T q
  have hcl : componentCycleLength T q = minimalPeriod T u₀ := by
    rw [← hq₀]
    exact componentCycleLength_eq_minimalPeriod T hu₀
  refine ⟨u₀, hq₀, hu₀, ?_⟩
  rw [hcl]
  refine ⟨?_, ?_, ?_⟩
  · intro r _
    refine ⟨?_, mk_mem_periodicPts (minimalPeriod_pos_of_mem_periodicPts hu₀)
      ((isPeriodicPt_minimalPeriod T u₀).apply_iterate r.val)⟩
    rw [← hq₀]
    exact Quotient.sound ⟨0, r.val, rfl⟩
  · intro r₁ _ r₂ _ heq
    ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod r₁.isLt r₂.isLt).mp heq
  · intro v ⟨hvq, hvper⟩
    rw [← hq₀] at hvq
    have hrel : FuncGraphRel T u₀ v := (equivalence_funcGraphRel T).symm (Quotient.exact hvq)
    obtain ⟨k, hk⟩ := iterate_eq_of_funcGraphRel_of_mem_periodicPts hvper hrel
    have hm_pos : 0 < minimalPeriod T u₀ := minimalPeriod_pos_of_mem_periodicPts hu₀
    refine ⟨⟨k % minimalPeriod T u₀, Nat.mod_lt k hm_pos⟩, Set.mem_univ _, ?_⟩
    dsimp only
    rw [iterate_mod_minimalPeriod_eq, hk]

/-- Cycle length spectrum `Γ_T` (`\eqref{eq_cycle_sp}`): the multiset of cycle lengths `m ≥ 1`
repeated according to their occurrence across the connected components of the state transition
network. -/
@[expose] noncomputable def cycleLengthSpectrum {α : Type*} [Finite α] (T : α → α) : Multiset ℕ :=
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  Finset.univ.val.map (componentCycleLength T)

lemma cycleLengthSpectrum_def {α : Type*} [Finite α] (T : α → α) :
    cycleLengthSpectrum T =
      let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
      Finset.univ.val.map (componentCycleLength T) :=
  rfl

/-- The cardinality of `Γ_T` equals the number of connected components of the network. -/
theorem card_cycleLengthSpectrum {α : Type*} [Finite α] (T : α → α) :
    (cycleLengthSpectrum T).card =
      @Fintype.card (Quotient (funcGraphSetoid T)) (Fintype.ofFinite _) := by
  simp [cycleLengthSpectrum]

theorem mem_cycleLengthSpectrum_pos {α : Type*} [Finite α] (T : α → α) {m : ℕ}
    (hm : m ∈ cycleLengthSpectrum T) : 1 ≤ m := by
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  simp only [cycleLengthSpectrum, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and] at hm
  obtain ⟨q, rfl⟩ := hm
  exact componentCycleLength_pos T q

/-- Cycle lengths in `Γ_T` are strictly positive (`0 ∉ Γ_T`). -/
theorem zero_notMem_cycleLengthSpectrum {α : Type*} [Finite α] (T : α → α) :
    0 ∉ cycleLengthSpectrum T :=
  fun h0 ↦ Nat.not_succ_le_zero 0 (mem_cycleLengthSpectrum_pos T h0)

/-- The sum of all cycle lengths in `Γ_T` equals the number of periodic (fixed or cyclic)
vertices. -/
theorem sum_cycleLengthSpectrum {α : Type*} [Fintype α] (T : α → α) :
    (cycleLengthSpectrum T).sum =
      @Fintype.card {u : α // u ∈ periodicPts T} (by classical infer_instance) := by
  classical
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  let P := {u : α // u ∈ periodicPts T}
  let π : P → Quotient (funcGraphSetoid T) := fun u ↦ Quotient.mk (funcGraphSetoid T) u.1
  have hfib : ∀ q : Quotient (funcGraphSetoid T),
      (Finset.univ.filter (fun u : P ↦ π u = q)).card = componentCycleLength T q := by
    intro q
    obtain ⟨u₀, hq₀, hu₀⟩ := exists_mem_periodicPts_in_comp T q
    have hcl : componentCycleLength T q = minimalPeriod T u₀ := by
      rw [← hq₀]
      exact componentCycleLength_eq_minimalPeriod T hu₀
    rw [hcl]
    let m := minimalPeriod T u₀
    have hm_pos : 0 < m := minimalPeriod_pos_of_mem_periodicPts hu₀
    let f : Fin m → P := fun r ↦
      ⟨(T^[r.val]) u₀,
       mk_mem_periodicPts hm_pos ((isPeriodicPt_minimalPeriod T u₀).apply_iterate r.val)⟩
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ hr
      have hval : (T^[r₁.val]) u₀ = (T^[r₂.val]) u₀ := congrArg Subtype.val hr
      ext
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod r₁.isLt r₂.isLt).mp hval
    have hf_img : Finset.univ.image f = Finset.univ.filter (fun u : P ↦ π u = q) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, π]
      constructor
      · rintro ⟨r, rfl⟩
        rw [← hq₀]
        exact Quotient.sound ⟨0, r.val, rfl⟩
      · intro huq
        rw [← hq₀] at huq
        have hrel : FuncGraphRel T u₀ u.1 :=
          (equivalence_funcGraphRel T).symm (Quotient.exact huq)
        obtain ⟨k, hk⟩ := iterate_eq_of_funcGraphRel_of_mem_periodicPts u.2 hrel
        refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, Subtype.ext ?_⟩
        dsimp [f]
        rw [iterate_mod_minimalPeriod_eq, hk]
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hpart : Fintype.card P = Finset.univ.sum (componentCycleLength T) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)]
    · refine Finset.sum_congr rfl fun q _ ↦ hfib q
    · intro u _
      exact Finset.mem_univ (π u)
  rw [hpart]
  rfl

/-- Invariance of `periodicPts T` under a single application of `T`. -/
lemma apply_mem_periodicPts {α : Type*} {T : α → α} {u : α}
    (hu : u ∈ periodicPts T) : T u ∈ periodicPts T := by
  obtain ⟨m, hm, hper⟩ := hu
  refine ⟨m, hm, ?_⟩
  rw [IsPeriodicPt, IsFixedPt, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hper]

/-- Restriction of `T` to its periodic points `{u : α // u ∈ periodicPts T}`. -/
@[expose] def periodicRestrict {α : Type*} (T : α → α)
    (u : {x : α // x ∈ periodicPts T}) : {x : α // x ∈ periodicPts T} :=
  ⟨T u.1, apply_mem_periodicPts u.2⟩

lemma periodicRestrict_def {α : Type*} (T : α → α)
    (u : {x : α // x ∈ periodicPts T}) :
    periodicRestrict T u = ⟨T u.1, apply_mem_periodicPts u.2⟩ :=
  rfl

@[simp]
lemma periodicRestrict_coe {α : Type*} (T : α → α) (u : {x : α // x ∈ periodicPts T}) :
    (periodicRestrict T u).1 = T u.1 :=
  rfl

lemma periodicRestrict_iterate_val {α : Type*} (T : α → α) (k : ℕ)
    (u : {x : α // x ∈ periodicPts T}) :
    ((periodicRestrict T)^[k] u).1 = (T^[k]) u.1 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, periodicRestrict, ih]

/-- Bijective conjugacy preserves the cycle length spectrum. -/
theorem cycleLengthSpectrum_conj {α β : Type*} [Finite α] [Finite β]
    (T₁ : α → α) (T₂ : β → β) (e : α ≃ β) (hconj : ∀ x : α, T₂ (e x) = e (T₁ x)) :
    cycleLengthSpectrum T₂ = cycleLengthSpectrum T₁ := by
  let _ : Fintype (Quotient (funcGraphSetoid T₁)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (funcGraphSetoid T₂)) := Fintype.ofFinite _
  have hiter : ∀ (k : ℕ) (x : α), (T₂^[k]) (e x) = e ((T₁^[k]) x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      simp only [Function.iterate_succ_apply']
      rw [ih, hconj]
  have hrel : ∀ x y : α, FuncGraphRel T₂ (e x) (e y) ↔ FuncGraphRel T₁ x y := by
    intro x y
    simp only [funcGraphRel_iff, hiter, EmbeddingLike.apply_eq_iff_eq]
  have hper : ∀ x : α, e x ∈ periodicPts T₂ ↔ x ∈ periodicPts T₁ := by
    intro x
    simp only [mem_periodicPts, IsPeriodicPt, IsFixedPt, hiter, EmbeddingLike.apply_eq_iff_eq]
  have hmin : ∀ x : α, minimalPeriod T₂ (e x) = minimalPeriod T₁ x := by
    intro x
    rw [minimalPeriod_eq_minimalPeriod_iff]
    intro k
    simp only [IsPeriodicPt, IsFixedPt, hiter, EmbeddingLike.apply_eq_iff_eq]
  let qe : Quotient (funcGraphSetoid T₁) ≃ Quotient (funcGraphSetoid T₂) :=
    Quotient.congr e (fun x y ↦ (hrel x y).symm)
  have hcomp : ∀ q : Quotient (funcGraphSetoid T₁),
      componentCycleLength T₂ (qe q) = componentCycleLength T₁ q := by
    intro q
    obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T₁ q
    change componentCycleLength T₂ (Quotient.mk (funcGraphSetoid T₂) (e u)) =
      componentCycleLength T₁ (Quotient.mk (funcGraphSetoid T₁) u)
    rw [componentCycleLength_eq_minimalPeriod T₂ ((hper u).mpr hu),
        componentCycleLength_eq_minimalPeriod T₁ hu, hmin]
  simp only [cycleLengthSpectrum]
  have huniv_finset : (Finset.univ : Finset (Quotient (funcGraphSetoid T₂))) =
      (Finset.univ : Finset (Quotient (funcGraphSetoid T₁))).map ⟨qe, qe.injective⟩ := by
    ext q
    simp
  rw [huniv_finset, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun q _ ↦ hcomp q

/-- The cycle length spectrum of `T` coincides with that of its restriction to `periodicPts T`. -/
theorem cycleLengthSpectrum_periodicRestrict {α : Type*} [Finite α] (T : α → α) :
    cycleLengthSpectrum (periodicRestrict T) = cycleLengthSpectrum T := by
  classical
  let P := {x : α // x ∈ periodicPts T}
  let Q := Quotient (funcGraphSetoid (periodicRestrict T))
  let _ : Fintype Q := Fintype.ofFinite _
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  let φ : Q → Quotient (funcGraphSetoid T) :=
    Quotient.lift (fun u : P ↦ Quotient.mk (funcGraphSetoid T) u.1)
      (fun a b ⟨m, n, hmn⟩ ↦ Quotient.sound ⟨m, n, by
        have hv := congrArg Subtype.val hmn
        simpa [periodicRestrict_iterate_val] using hv⟩)
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨m, n, hmn⟩ := Quotient.exact hq
      refine Quotient.sound ⟨m, n, Subtype.ext ?_⟩
      rw [periodicRestrict_iterate_val, periodicRestrict_iterate_val]
      exact hmn
    · intro q
      obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
      exact ⟨Quotient.mk _ ⟨u, hu⟩, rfl⟩
  let eφ : Q ≃ Quotient (funcGraphSetoid T) := Equiv.ofBijective φ hφ_bij
  have hcomp : ∀ q : Q,
      componentCycleLength (periodicRestrict T) q = componentCycleLength T (eφ q) := by
    intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    have huP : u ∈ periodicPts (periodicRestrict T) := by
      obtain ⟨m, hm_pos, hm_per⟩ := u.2
      exact ⟨m, hm_pos, Subtype.ext (by rw [periodicRestrict_iterate_val]; exact hm_per)⟩
    have hmin : minimalPeriod (periodicRestrict T) u = minimalPeriod T u.1 := by
      rw [minimalPeriod_eq_minimalPeriod_iff]
      intro k
      simp [IsPeriodicPt, IsFixedPt, Subtype.ext_iff, periodicRestrict_iterate_val]
    change componentCycleLength (periodicRestrict T) (Quotient.mk _ u) =
      componentCycleLength T (Quotient.mk (funcGraphSetoid T) u.1)
    rw [componentCycleLength_eq_minimalPeriod (periodicRestrict T) huP,
      componentCycleLength_eq_minimalPeriod T u.2, hmin]
  rw [cycleLengthSpectrum_def, cycleLengthSpectrum_def]
  have huniv : (Finset.univ : Finset (Quotient (funcGraphSetoid T))) =
      (Finset.univ : Finset Q).map ⟨eφ, eφ.injective⟩ := by
    ext q
    simp
  rw [huniv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun q _ ↦ hcomp q

/-- Any conjugacy between the periodic-point restrictions of `T₁` and `T₂` gives equal cycle
length spectra. -/
theorem cycleLengthSpectrum_eq_of_periodicPts_equiv {α β : Type*} [Finite α] [Finite β]
    (T₁ : α → α) (T₂ : β → β)
    (e : {x : α // x ∈ periodicPts T₁} ≃ {y : β // y ∈ periodicPts T₂})
    (hconj : ∀ x : {x : α // x ∈ periodicPts T₁},
      (e (periodicRestrict T₁ x)).1 = T₂ (e x).1) :
    cycleLengthSpectrum T₂ = cycleLengthSpectrum T₁ := by
  rw [← cycleLengthSpectrum_periodicRestrict T₂, ← cycleLengthSpectrum_periodicRestrict T₁]
  exact cycleLengthSpectrum_conj (periodicRestrict T₁) (periodicRestrict T₂) e
    fun x ↦ Subtype.ext (hconj x).symm

/-- Equivalent ECA rules in the same symmetry cluster have identical cycle length spectra
for every system size `n ≥ 1`. -/
theorem cycleLengthSpectrum_globalRule_of_ruleEquiv {n : ℕ} [NeZero n]
    {w₁ w₂ : Fin 256} (h : RuleEquiv w₁ w₂) :
    cycleLengthSpectrum (globalRule (wolframRule w₂) (n := n)) =
      cycleLengthSpectrum (globalRule (wolframRule w₁) (n := n)) := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · refine cycleLengthSpectrum_conj _ _
      ⟨compState, compState, compState_compState, compState_compState⟩ fun u ↦ ?_
    simpa using globalRule_complementRule_compState (wolframRule w₁) u
  · refine cycleLengthSpectrum_conj _ _
      ⟨revState, revState, revState_revState, revState_revState⟩ fun u ↦ ?_
    simpa using globalRule_mirrorRule_revState (wolframRule w₁) u
  · let e : State n ≃ State n :=
      ⟨fun u ↦ compState (revState u), fun u ↦ revState (compState u),
       fun u ↦ by simp, fun u ↦ by simp⟩
    refine cycleLengthSpectrum_conj _ _ e fun u ↦ ?_
    simp only [e, Equiv.coe_fn_mk, wolframRule_complementRuleIdx, wolframRule_mirrorRuleIdx]
    rw [globalRule_complementRule_compState, globalRule_mirrorRule_revState]

/-! ### Example 2.1 and Figure 3: State Transition Network of ECA 74 for `n = 4` -/

/-- Helper constructor for 4-cell states `(b₀, b₁, b₂, b₃) ∈ State 4`. -/
@[expose] def state4 (b0 b1 b2 b3 : Bool) : State 4 :=
  fun i ↦ match i with
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => b1
    | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3

lemma state4_def (b0 b1 b2 b3 : Bool) :
    state4 b0 b1 b2 b3 = fun i ↦ match i with
      | ⟨0, _⟩ => b0
      | ⟨1, _⟩ => b1
      | ⟨2, _⟩ => b2
      | ⟨3, _⟩ => b3 :=
  rfl

/-- Little-endian constructor matching the bitstring node labels `u₄u₃u₂u₁` of Figure 3
(`\label{fig_74}`). -/
@[expose] def state4LSB (b3 b2 b1 b0 : Bool) : State 4 :=
  state4 b0 b1 b2 b3

lemma state4LSB_def (b3 b2 b1 b0 : Bool) :
    state4LSB b3 b2 b1 b0 = state4 b0 b1 b2 b3 :=
  rfl

/-- Explicit verification of all 16 transitions in the state transition network of ECA 74
for `n = 4` (Example 2.1 and Figure 3): the 5 Garden of Eden states `{0110, 1001, 0011, 1100,
1111}` and 6 transient states `{0111, 1101, 1011, 1110, 0101, 1010}` flow into the fixed
state `0000`, while `{0010, 0100, 1000, 0001}` forms a 4-cycle `C_4`. -/
theorem eca74_n4_transitions :
    let T := globalRule (wolframRule 74) (n := 4)
    T (state4 false true true false) = state4 true true true false ∧
    T (state4 true false false true) = state4 true false true true ∧
    T (state4 false false true true) = state4 false true true true ∧
    T (state4 true true false false) = state4 true true false true ∧
    T (state4 false true true true) = state4 false true false true ∧
    T (state4 true true false true) = state4 false true false true ∧
    T (state4 true false true true) = state4 true false true false ∧
    T (state4 true true true false) = state4 true false true false ∧
    T (state4 false true false true) = state4 false false false false ∧
    T (state4 true false true false) = state4 false false false false ∧
    T (state4 true true true true) = state4 false false false false ∧
    T (state4 false false false false) = state4 false false false false ∧
    T (state4 false false true false) = state4 false true false false ∧
    T (state4 false true false false) = state4 true false false false ∧
    T (state4 true false false false) = state4 false false false true ∧
    T (state4 false false false true) = state4 false false true false := by
  decide

/-- Explicit verification of all 16 transitions of Figure 3 (`\label{fig_74}`) using the
figure's right-to-left bitstring labeling `u₄u₃u₂u₁` (`state4LSB`). -/
theorem eca74_n4_fig3_lsb_transitions :
    let T := globalRule (wolframRule 74) (n := 4)
    T (state4LSB false true true false) = state4LSB false true true true ∧
    T (state4LSB true false false true) = state4LSB true true false true ∧
    T (state4LSB false false true true) = state4LSB true false true true ∧
    T (state4LSB true true false false) = state4LSB true true true false ∧
    T (state4LSB false true true true) = state4LSB false true false true ∧
    T (state4LSB true true false true) = state4LSB false true false true ∧
    T (state4LSB true false true true) = state4LSB true false true false ∧
    T (state4LSB true true true false) = state4LSB true false true false ∧
    T (state4LSB false true false true) = state4LSB false false false false ∧
    T (state4LSB true false true false) = state4LSB false false false false ∧
    T (state4LSB true true true true) = state4LSB false false false false ∧
    T (state4LSB false false false false) = state4LSB false false false false ∧
    T (state4LSB false false true false) = state4LSB false false false true ∧
    T (state4LSB false false false true) = state4LSB true false false false ∧
    T (state4LSB true false false false) = state4LSB false true false false ∧
    T (state4LSB false true false false) = state4LSB false false true false := by
  decide

/-- Vertex decomposition counts for ECA 74 at `n = 4`: 5 Garden of Eden states, 6 transient
states, 1 fixed state (`0000`), and 4 cyclic states (`0010, 0001, 1000, 0100`). -/
theorem eca74_n4_vertex_counts :
    let T := globalRule (wolframRule 74) (n := 4)
    (Finset.univ.filter fun u : State 4 ↦ u ∉ Finset.univ.image T).card = 5 ∧
    (Finset.univ.filter fun u : State 4 ↦ T u = u).card = 1 ∧
    (Finset.univ.filter fun u : State 4 ↦ (T^[4]) u = u ∧ T u ≠ u).card = 4 ∧
    (Finset.univ.filter fun u : State 4 ↦ u ∈ Finset.univ.image T ∧ (T^[4]) u ≠ u).card = 6 := by
  decide

/-- The cycle length spectrum of ECA 74 for `n = 4` is `{1, 4}` (two connected components:
one fixed state `C_1` and one 4-cycle `C_4`). -/
theorem eca74_n4_cycleLengthSpectrum :
    cycleLengthSpectrum (globalRule (wolframRule 74) (n := 4)) = ({1, 4} : Multiset ℕ) := by
  classical
  let T := globalRule (wolframRule 74) (n := 4)
  have hper_eq : Finset.univ.filter (fun u : State 4 ↦ u ∈ periodicPts T) =
      ({state4 false false false false, state4 false false true false,
        state4 false false false true, state4 true false false false,
        state4 false true false false} : Finset (State 4)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨m, hm_pos, hm_per⟩ := hu
      have hu4 : u = state4 (u 0) (u 1) (u 2) (u 3) := by
        ext i
        fin_cases i <;> rfl
      rw [hu4] at hm_per ⊢
      generalize u 0 = b0, u 1 = b1, u 2 = b2, u 3 = b3 at hm_per ⊢
      have hfix0 : T (state4 false false false false) = state4 false false false false := by decide
      have hstab : ∀ (s : State 4), (T^[4]) s = state4 false false false false →
          ∀ k : ℕ, 4 ≤ k → (T^[k]) s = state4 false false false false := by
        intro s hs4 k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simpa using hs4
        | succ d ih =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), hfix0]
      have hnotper : ∀ (b0 b1 b2 b3 : Bool),
          (T^[4]) (state4 b0 b1 b2 b3) = state4 false false false false →
          state4 b0 b1 b2 b3 ≠ state4 false false false false →
          ¬ IsPeriodicPt T m (state4 b0 b1 b2 b3) := by
        intro b0 b1 b2 b3 hs4 hne hper
        by_cases hm4 : 4 ≤ m
        · exact hne (hper.symm.trans (hstab _ hs4 m hm4))
        · have hm3 : m ≤ 3 := by omega
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3
          · exact absurd rfl hne
          all_goals (interval_cases m <;> exact absurd hper (by decide))
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3
      · simp
      · simp
      · simp
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · simp
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · simp
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
      · exact absurd hm_per (hnotper _ _ _ _ (by decide) (by decide))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact mk_mem_periodicPts (by decide : 0 < 1) (by decide)
      · exact mk_mem_periodicPts (by decide : 0 < 4) (by decide)
      · exact mk_mem_periodicPts (by decide : 0 < 4) (by decide)
      · exact mk_mem_periodicPts (by decide : 0 < 4) (by decide)
      · exact mk_mem_periodicPts (by decide : 0 < 4) (by decide)
  have hcard_per : Fintype.card {u : State 4 // u ∈ periodicPts T} = 5 := by
    rw [Fintype.card_subtype, hper_eq]
    decide
  have hsum : (cycleLengthSpectrum T).sum = 5 := by
    rw [sum_cycleLengthSpectrum, hcard_per]
  have h1 : 1 ∈ cycleLengthSpectrum T := by
    have hu0 : state4 false false false false ∈ periodicPts T :=
      mk_mem_periodicPts (by decide : 0 < 1) (by decide)
    have hm1 : minimalPeriod T (state4 false false false false) = 1 :=
      minimalPeriod_eq_one_iff_isFixedPt.mpr (by decide)
    have hmem : componentCycleLength T
        (Quotient.mk (funcGraphSetoid T) (state4 false false false false)) ∈
        cycleLengthSpectrum T :=
      Multiset.mem_map.mpr ⟨_, @Finset.mem_univ _ (Fintype.ofFinite _) _, rfl⟩
    rwa [componentCycleLength_eq_minimalPeriod T hu0, hm1] at hmem
  have h4 : 4 ∈ cycleLengthSpectrum T := by
    have hu1 : state4 false false true false ∈ periodicPts T :=
      mk_mem_periodicPts (by decide : 0 < 4) (by decide)
    have hm4 : minimalPeriod T (state4 false false true false) = 4 := by
      apply le_antisymm
      · exact (by decide : IsPeriodicPt T 4 (state4 false false true false)).minimalPeriod_le
          (by decide)
      · by_contra hlt
        push Not at hlt
        have hpos := minimalPeriod_pos_of_mem_periodicPts hu1
        have hper := isPeriodicPt_minimalPeriod T (state4 false false true false)
        have hlt4 : minimalPeriod T (state4 false false true false) < 4 := by omega
        interval_cases hmp : minimalPeriod T (state4 false false true false)
        all_goals exact absurd hper (by decide)
    have hmem : componentCycleLength T
        (Quotient.mk (funcGraphSetoid T) (state4 false false true false)) ∈
        cycleLengthSpectrum T :=
      Multiset.mem_map.mpr ⟨_, @Finset.mem_univ _ (Fintype.ofFinite _) _, rfl⟩
    rwa [componentCycleLength_eq_minimalPeriod T hu1, hm4] at hmem
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h1
  rw [hs] at h4 hsum ⊢
  simp only [Multiset.mem_cons, OfNat.ofNat_ne_one, false_or] at h4
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h4
  rw [ht] at hsum ⊢
  simp only [Multiset.sum_cons] at hsum
  have ht0 : t.sum = 0 := by omega
  have htnil : t = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne
    have hm_pos : 1 ≤ m := by
      have : m ∈ cycleLengthSpectrum T := by
        rw [hs, ht]
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hm)
      exact mem_cycleLengthSpectrum_pos T this
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [ht', Multiset.sum_cons] at ht0
    omega
  rw [htnil]
  rfl

end Papers.arxiv_2610_10967
