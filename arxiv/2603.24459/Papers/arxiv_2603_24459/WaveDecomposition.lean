module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maike C. de Jongh, Richard J. Boucherie, M.
   N. M. van Lieshout, "Optimal local interventions in the two-dimensional Abelian sandpile
   model", arXiv:2603.24459, https://arxiv.org/abs/2603.24459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_24459.SandpileModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wave Decomposition of Sandpile Avalanches, Generators, and Generator Depth

Decomposition of Abelian sandpile avalanches into single-toppling waves on the two-dimensional wired
square lattice, generator invariance of first waves, connected-component splitting of post-wave
critical vertices, and recursive formulas for conditional expected avalanche sizes and generator
depths, formalized under standard Lean axioms.

## Main declarations
- `IsRestrictedLegalSeq`, `IsWaveSeq`, `isWaveSeq_nodup`, `exists_isWaveSeq`, `perm_of_isWaveSeq`:
  single-wave legal toppling sequences in $V \setminus \{v\}$, Ivashkevich's uniqueness-per-wave
  theorem (`List.Nodup`), existence, and permutation invariance.
- `firstWave`, `firstWaveSize`, `firstWaveOp`, `waveList`, `numWaves`, `waveSize`,
  `numWaves_eq_topplingCount_self`, `topplingCount_le_self`, `avalancheSize_eq_sum_waveSize`:
  first-wave vertex set $W_{i1}(\eta)$, operator $R^\eta_{i1} \alpha_i \eta$, iterative wave
  decomposition $W_{i1}(\eta), \ldots, W_{in}(\eta)$, and additive wave-size decomposition of
  $x(\eta, v_i)$.
- `IsGenerator`, `isGenerator_iff_exists_connectedComponent`, `firstWave_eq_of_isGenerator`,
  `generatorWave`, `generatorWaveSize`, `postWaveSandpile`, `connectedComponentsOf`,
  `remainingCritical`, `nextGenerators`, `isStable_postWaveSandpile_of_remainingCritical_nonempty`,
  `isGenerator_of_mem_nextGenerators`, `avalancheSize_and_topplingCount_of_mem_generator`:
  critical connected components (generators), invariance of $W_{v1}(\eta)$ across $v \in A$,
  post-wave sandpile $\eta^A$, and induced child generators $A_1, \ldots, A_\ell$.
- `one_le_condExpAvalancheSize_of_isGenerator`, `condExpAvalancheSize_pos_of_isGenerator`,
  `condExpAvalancheSize_mem_nextGenerators`, `condExpAvalancheSize_generator_eq_add_sum`,
  `condExpAvalancheSize_generator_rec`: positivity and recursive decomposition of
  $\mathbb{E}[X(\eta) \mid Y \in A]$.
- `generatorDepth`, `generatorDepth_of_remainingCritical_nonempty`, `generatorDepth_eq`,
  `one_le_generatorDepth`, `generatorDepth_eq_max_topplingCount`,
  `topplingCount_le_generatorDepth`, `exists_topplingCount_eq_generatorDepth`: generator depth
  $\rho(\eta, A)$ and its equality with the maximum single-vertex toppling count.

## Source correspondence
- `20260316.tex`, Section 3 (`Avalanche development`, lines 212–318):
  eq. (`\label{sum_of_waves}`), Lemma 3.1 (`\label{first_wave}`), Lemma 3.2
  (`\label{exp_av_size_rec_thm}`, `\label{exp_av_size_rec_eq}`, `\label{exp_av_size_rec_help}`),
  and eq. (`\label{depth_def}`).
-/

@[expose] public section

namespace Papers.arxiv_2603_24459

/-! ### Single-Wave Legal Sequences and Ivashkevich's Nodup Theorem -/

/-- Predicate asserting that $t$ is a legal toppling sequence in $V \setminus \{v\}$ starting from
sandpile $\xi$. -/
def IsRestrictedLegalSeq {L : ℕ} (v : Vertex L) (ξ : Sandpile L) : List (Vertex L) → Prop
  | [] => True
  | w :: t => w ≠ v ∧ IsLegalTopple ξ w ∧ IsRestrictedLegalSeq v (topple w ξ) t
/-- The empty sequence is a restricted legal toppling sequence in $V \setminus \{v\}$. -/
@[simp] lemma isRestrictedLegalSeq_nil {L : ℕ} (v : Vertex L) (ξ : Sandpile L) :
    IsRestrictedLegalSeq v ξ [] := trivial
/-- Cons characterization of `IsRestrictedLegalSeq`. -/
@[simp, grind =] lemma isRestrictedLegalSeq_cons {L : ℕ} (v : Vertex L) (ξ : Sandpile L)
    (w : Vertex L) (t : List (Vertex L)) :
    IsRestrictedLegalSeq v ξ (w :: t) ↔
      w ≠ v ∧ IsLegalTopple ξ w ∧ IsRestrictedLegalSeq v (topple w ξ) t := Iff.rfl
/-- `IsRestrictedLegalSeq v ξ t` holds iff $t$ is a legal sequence from $\xi$ avoiding $v$. -/
theorem isRestrictedLegalSeq_iff {L : ℕ} {v : Vertex L} {ξ : Sandpile L} {t : List (Vertex L)} :
    IsRestrictedLegalSeq v ξ t ↔ IsLegalSeq ξ t ∧ v ∉ t := by
  induction t generalizing ξ with
  | nil => simp
  | cons w r ih =>
    rw [isRestrictedLegalSeq_cons, isLegalSeq_cons, List.mem_cons, not_or, ih]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h2, h3⟩, Ne.symm h1, h4⟩,
      fun ⟨⟨h2, h3⟩, h1, h4⟩ ↦ ⟨Ne.symm h1, h2, h3, h4⟩⟩
/-- Concatenation characterization of `IsRestrictedLegalSeq`. -/
theorem isRestrictedLegalSeq_append {L : ℕ} (v : Vertex L) (ξ : Sandpile L)
    (t₁ t₂ : List (Vertex L)) :
    IsRestrictedLegalSeq v ξ (t₁ ++ t₂) ↔
      IsRestrictedLegalSeq v ξ t₁ ∧ IsRestrictedLegalSeq v (toppleSeq t₁ ξ) t₂ := by
  rw [isRestrictedLegalSeq_iff, isRestrictedLegalSeq_iff, isRestrictedLegalSeq_iff,
    isLegalSeq_append, List.mem_append, not_or]; tauto
/-- Predicate asserting that $s$ is a single-wave legal toppling sequence triggered by dropping a
grain at $v$ onto $\eta$: $s = v :: t$ legally topples $v$ first, then legally topples vertices in
$V \setminus \{v\}$ until every $w \ne v$ has height at most $3$. -/
def IsWaveSeq {L : ℕ} (η : Sandpile L) (v : Vertex L) (s : List (Vertex L)) : Prop :=
  ∃ t : List (Vertex L), s = v :: t ∧ IsLegalTopple (addGrain v η) v ∧
    IsRestrictedLegalSeq v (topple v (addGrain v η)) t ∧
    ∀ w : Vertex L, w ≠ v → toppleSeq s (addGrain v η) w ≤ 3
/-- Definitional unfolding of `IsWaveSeq`. -/
lemma isWaveSeq_def {L : ℕ} (η : Sandpile L) (v : Vertex L) (s : List (Vertex L)) :
    IsWaveSeq η v s = (∃ t : List (Vertex L), s = v :: t ∧ IsLegalTopple (addGrain v η) v ∧
      IsRestrictedLegalSeq v (topple v (addGrain v η)) t ∧
      ∀ w : Vertex L, w ≠ v → toppleSeq s (addGrain v η) w ≤ 3) := rfl
/-- Every wave sequence for $(\eta, v)$ is a legal toppling sequence for $\alpha_v \eta$. -/
theorem IsWaveSeq.isLegalSeq {L : ℕ} {η : Sandpile L} {v : Vertex L} {s : List (Vertex L)}
    (hs : IsWaveSeq η v s) : IsLegalSeq (addGrain v η) s := by
  obtain ⟨t, rfl, hv, ht, _⟩ := hs
  exact (isLegalSeq_cons _ _ _).mpr ⟨hv, (isRestrictedLegalSeq_iff.mp ht).1⟩
private lemma list_count_le_one_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (a : α) : l.count a ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    by_cases hax : a = x
    · subst hax; rw [List.count_cons_self, List.count_eq_zero.mpr hx]
    · rw [List.count_cons_of_ne (Ne.symm hax)]; exact ih hxs
private lemma sum_neighbor_count_le_four_of_nodup {L : ℕ} {l : List (Vertex L)} (hl : l.Nodup)
    (w : Vertex L) :
    (∑ u ∈ (latticeGraph L).neighborFinset w, (l.count u : ℤ)) ≤ 4 := by
  calc (∑ u ∈ (latticeGraph L).neighborFinset w, (l.count u : ℤ))
      ≤ ∑ _u ∈ (latticeGraph L).neighborFinset w, (1 : ℤ) :=
        Finset.sum_le_sum fun u _ ↦ by exact_mod_cast list_count_le_one_of_nodup hl u
    _ = ((latticeGraph L).degree w : ℤ) := by simp
    _ ≤ 4 := by exact_mod_cast latticeGraph_degree_le_four w
private lemma nodup_cons_of_isRestrictedLegalSeq {L : ℕ} {η : Sandpile L} {v : Vertex L}
    (hη : ∀ w, w ≠ v → η w ≤ 3) {t : List (Vertex L)}
    (ht : IsRestrictedLegalSeq v (topple v (addGrain v η)) t) : (v :: t).Nodup := by
  induction t using List.reverseRecOn with
  | nil => exact List.nodup_singleton v
  | append_singleton p w ih =>
    obtain ⟨hp, hw_cons⟩ := (isRestrictedLegalSeq_append v _ p [w]).mp ht
    obtain ⟨hw_ne, hw_leg, _⟩ := (isRestrictedLegalSeq_cons v _ w []).mp hw_cons
    have hnodup_vp : (v :: p).Nodup := ih hp
    have hw_not_mem : w ∉ v :: p := by
      intro hmem
      have hcnt_w : (v :: p).count w = 1 :=
        le_antisymm (list_count_le_one_of_nodup hnodup_vp w) (List.count_pos_iff.mpr hmem)
      have hval : toppleSeq (v :: p) (addGrain v η) w ≤ 3 := by
        rw [toppleSeq_apply, addGrain_apply]
        simp only [hw_ne, ↓reduceIte, hcnt_w, Nat.cast_one, mul_one]
        have := hη w hw_ne; have := sum_neighbor_count_le_four_of_nodup hnodup_vp w; omega
      rw [← toppleSeq_cons, isLegalTopple_iff] at hw_leg; omega
    have heq : v :: (p ++ [w]) = (v :: p) ++ [w] := rfl
    rw [heq, List.nodup_append]
    exact ⟨hnodup_vp, List.nodup_singleton w, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hw_not_mem hx⟩
/-- **Ivashkevich's Nodup Theorem**: in any single-wave toppling sequence for $(\eta, v)$ with
$\eta(w) \le 3$ for all $w \ne v$, no vertex topples more than once. -/
theorem isWaveSeq_nodup {L : ℕ} {η : Sandpile L} {v : Vertex L} (hη : ∀ w, w ≠ v → η w ≤ 3)
    {s : List (Vertex L)} (hs : IsWaveSeq η v s) : s.Nodup := by
  obtain ⟨t, rfl, _, ht, _⟩ := hs; exact nodup_cons_of_isRestrictedLegalSeq hη ht
private lemma exists_split_first_mem {α : Type*} {x : α} {l : List α} (hx : x ∈ l) :
    ∃ a b : List α, l = a ++ x :: b ∧ x ∉ a := by
  classical
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; exact ⟨[], ys, rfl, by simp⟩
    · obtain ⟨a, b, rfl, hna⟩ := ih ((List.mem_cons.mp hx).resolve_left hxy)
      exact ⟨y :: a, b, rfl, by simp [hxy, hna]⟩
private lemma le_topple_of_ne_vertex {L : ℕ} {v u : Vertex L} (h : u ≠ v) (η : Sandpile L) :
    η u ≤ topple v η u := by
  rw [topple_apply, topplingMatrix_apply]; simp only [h.symm, ↓reduceIte]; split_ifs <;> omega
private lemma isLegalSeq_topple_of_notMem_list {L : ℕ} {η : Sandpile L} {v : Vertex L}
    {a : List (Vertex L)} (ha : IsLegalSeq η a) (hna : v ∉ a) : IsLegalSeq (topple v η) a := by
  induction a generalizing η with
  | nil => trivial
  | cons u a' ih =>
    simp only [List.mem_cons, not_or] at hna
    have hleg_u : IsLegalTopple (topple v η) u := by
      have := le_topple_of_ne_vertex (Ne.symm hna.1) η; have hu := ha.1
      simp only [isLegalTopple_iff] at hu ⊢; omega
    exact ⟨hleg_u, topple_comm u v η ▸ ih ha.2 hna.2⟩
private lemma count_le_of_isRestrictedLegalSeq {L : ℕ} {v : Vertex L} {ξ : Sandpile L}
    {t₁ t₂ : List (Vertex L)} (h₁ : IsRestrictedLegalSeq v ξ t₁)
    (h₂ : IsRestrictedLegalSeq v ξ t₂) (hstab : ∀ w, w ≠ v → toppleSeq t₂ ξ w ≤ 3)
    (w : Vertex L) : t₁.count w ≤ t₂.count w := by
  induction t₁ generalizing ξ t₂ with
  | nil => exact Nat.zero_le _
  | cons u r ih =>
    obtain ⟨hu_ne, hu_leg, hr⟩ := (isRestrictedLegalSeq_cons v ξ u r).mp h₁
    have hu_mem : u ∈ t₂ := by
      by_contra hu_not
      have hcnt : t₂.count u = 0 := List.count_eq_zero.mpr hu_not
      have happ := toppleSeq_apply t₂ ξ u
      have hnn : (0 : ℤ) ≤ ∑ z ∈ (latticeGraph L).neighborFinset u, (t₂.count z : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      have h3 := hstab u hu_ne
      rw [isLegalTopple_iff] at hu_leg
      rw [hcnt, Nat.cast_zero, mul_zero, sub_zero] at happ; linarith
    obtain ⟨a, b, rfl, hna⟩ := exists_split_first_mem hu_mem
    obtain ⟨ha_res, hb_cons⟩ := (isRestrictedLegalSeq_append v ξ a (u :: b)).mp h₂
    obtain ⟨_, _, hb_res⟩ := (isRestrictedLegalSeq_cons v _ u b).mp hb_cons
    obtain ⟨ha_leg, hva⟩ := isRestrictedLegalSeq_iff.mp ha_res
    obtain ⟨hb_leg, hvb⟩ := isRestrictedLegalSeq_iff.mp hb_res
    have hab_res : IsRestrictedLegalSeq v (topple u ξ) (a ++ b) := by
      rw [isRestrictedLegalSeq_iff, isLegalSeq_append, List.mem_append, not_or]
      exact ⟨⟨isLegalSeq_topple_of_notMem_list ha_leg hna,
        by rwa [toppleSeq_topple_comm]⟩, hva, hvb⟩
    have hperm : (u :: (a ++ b)).Perm (a ++ u :: b) := List.perm_middle.symm
    have hab_stab : ∀ z, z ≠ v → toppleSeq (a ++ b) (topple u ξ) z ≤ 3 := fun z hz ↦ by
      rw [← toppleSeq_cons, toppleSeq_perm hperm ξ]; exact hstab z hz
    have hih := ih hr hab_res hab_stab
    have hcnt_perm := hperm.count_eq w
    by_cases hwu : w = u
    · subst hwu; simp only [List.count_cons_self] at hcnt_perm ⊢; omega
    · simp only [List.count_cons_of_ne (Ne.symm hwu)] at hcnt_perm ⊢; omega
/-- Any two wave toppling sequences for $(\eta, v)$ are permutations of each other. -/
theorem perm_of_isWaveSeq {L : ℕ} {η : Sandpile L} {v : Vertex L} {s₁ s₂ : List (Vertex L)}
    (h₁ : IsWaveSeq η v s₁) (h₂ : IsWaveSeq η v s₂) : s₁.Perm s₂ := by
  obtain ⟨t₁, rfl, _, ht₁, hstab₁⟩ := h₁
  obtain ⟨t₂, rfl, _, ht₂, hstab₂⟩ := h₂
  refine List.Perm.cons v (List.perm_iff_count.mpr fun w ↦ le_antisymm ?_ ?_)
  · exact count_le_of_isRestrictedLegalSeq ht₁ ht₂ hstab₂ w
  · exact count_le_of_isRestrictedLegalSeq ht₂ ht₁ hstab₁ w
private lemma exists_waveSeq_ext {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) {t₀ : List (Vertex L)}
    (ht₀ : IsRestrictedLegalSeq v (topple v (addGrain v η)) t₀) :
    ∃ r : List (Vertex L), IsWaveSeq η v (v :: (t₀ ++ r)) := by
  let ξ : Sandpile L := topple v (addGrain v η)
  have hv_leg : IsLegalTopple (addGrain v η) v := by
    rw [isLegalTopple_iff, addGrain_apply]; simp [hv]
  suffices ∀ k : ℕ, ∀ r : List (Vertex L), IsRestrictedLegalSeq v ξ (t₀ ++ r) →
      L ^ 2 - (v :: (t₀ ++ r)).length ≤ k → ∃ r' : List (Vertex L), IsWaveSeq η v (v :: (t₀ ++ r'))
    from this (L ^ 2) [] (by simpa using ht₀) (Nat.sub_le _ _)
  intro k; induction k with
  | zero =>
    intro r hr hk
    by_cases hstab : ∀ w : Vertex L, w ≠ v → toppleSeq (t₀ ++ r) ξ w ≤ 3
    · exact ⟨r, t₀ ++ r, rfl, hv_leg, hr, hstab⟩
    · push Not at hstab; obtain ⟨w, hw_ne, hw_gt⟩ := hstab
      have hstep : IsRestrictedLegalSeq v (toppleSeq (t₀ ++ r) ξ) [w] :=
        ⟨hw_ne, isLegalTopple_iff.mpr hw_gt, trivial⟩
      have hres' : IsRestrictedLegalSeq v ξ (t₀ ++ (r ++ [w])) := by
        rw [← List.append_assoc]
        exact (isRestrictedLegalSeq_append v ξ (t₀ ++ r) [w]).mpr ⟨hr, hstep⟩
      have hlen := (nodup_cons_of_isRestrictedLegalSeq hη hres').length_le_card
      rw [card_vertex, List.length_cons, List.length_append, List.length_append,
        List.length_singleton] at hlen
      rw [List.length_cons, List.length_append] at hk; omega
  | succ k ih =>
    intro r hr hk
    by_cases hstab : ∀ w : Vertex L, w ≠ v → toppleSeq (t₀ ++ r) ξ w ≤ 3
    · exact ⟨r, t₀ ++ r, rfl, hv_leg, hr, hstab⟩
    · push Not at hstab; obtain ⟨w, hw_ne, hw_gt⟩ := hstab
      have hstep : IsRestrictedLegalSeq v (toppleSeq (t₀ ++ r) ξ) [w] :=
        ⟨hw_ne, isLegalTopple_iff.mpr hw_gt, trivial⟩
      have hres' : IsRestrictedLegalSeq v ξ (t₀ ++ (r ++ [w])) := by
        rw [← List.append_assoc]
        exact (isRestrictedLegalSeq_append v ξ (t₀ ++ r) [w]).mpr ⟨hr, hstep⟩
      have hlen := (nodup_cons_of_isRestrictedLegalSeq hη hres').length_le_card
      rw [card_vertex, List.length_cons, List.length_append, List.length_append,
        List.length_singleton] at hlen
      exact ih (r ++ [w]) hres' (by
        rw [List.length_cons, List.length_append, List.length_append, List.length_singleton]
        rw [List.length_cons, List.length_append] at hk; omega)
/-- Existence of a finite single-wave legal toppling sequence whenever $\eta(v) = 3$ and
$\eta(w) \le 3$ for all $w \ne v$. -/
theorem exists_isWaveSeq {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) : ∃ s : List (Vertex L), IsWaveSeq η v s := by
  obtain ⟨r, hr⟩ := exists_waveSeq_ext hv hη (t₀ := []) trivial; exact ⟨v :: r, hr⟩

/-! ### First Wave, Wave Operator, and Iterative Wave Decomposition -/

/-- The first-wave vertex set $W_{v1}(\eta)$ triggered by dropping a grain at $v$ onto $\eta$
(defined as `s.toFinset` for any wave sequence $s$ when $\eta(v) = 3$ and $\eta(w) \le 3$ for
$w \ne v$, and $\emptyset$ otherwise). -/
noncomputable def firstWave {L : ℕ} (η : Sandpile L) (v : Vertex L) : Finset (Vertex L) :=
  if h : η v = 3 ∧ ∀ w, w ≠ v → η w ≤ 3 then (exists_isWaveSeq h.1 h.2).choose.toFinset else ∅
/-- Size $w_{v1}(\eta) = |W_{v1}(\eta)|$ of the first wave at $v$ in sandpile $\eta$. -/
noncomputable def firstWaveSize {L : ℕ} (η : Sandpile L) (v : Vertex L) : ℕ :=
  (firstWave η v).card
/-- Definitional unfolding of `firstWaveSize`. -/
lemma firstWaveSize_def {L : ℕ} (η : Sandpile L) (v : Vertex L) :
    firstWaveSize η v = (firstWave η v).card := rfl
/-- First-wave sandpile $R^\eta_{v1} \alpha_v \eta$ obtained by applying any single-wave toppling
sequence to $\alpha_v \eta$ (defaulting to $\alpha_v \eta$ if no wave sequence exists). -/
noncomputable def firstWaveOp {L : ℕ} (η : Sandpile L) (v : Vertex L) : Sandpile L :=
  @dite _ (∃ s : List (Vertex L), IsWaveSeq η v s) (Classical.propDecidable _)
    (fun h ↦ toppleSeq h.choose (addGrain v η)) (fun _ ↦ addGrain v η)
/-- `firstWave η v` agrees with `s.toFinset` for every wave sequence $s$ when $\eta(v) = 3$ and
$\eta(w) \le 3$ for all $w \ne v$. -/
theorem firstWave_eq_toFinset {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) {s : List (Vertex L)} (hs : IsWaveSeq η v s) :
    firstWave η v = s.toFinset := by
  rw [firstWave]; split_ifs with hc
  · have hp := perm_of_isWaveSeq (exists_isWaveSeq hc.1 hc.2).choose_spec hs
    ext w; simp [hp.mem_iff]
  · exact False.elim (hc ⟨hv, hη⟩)
/-- `firstWaveSize η v` equals the length of any wave sequence $s$ when $\eta(v) = 3$ and
$\eta(w) \le 3$ for all $w \ne v$. -/
theorem firstWaveSize_eq_length {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) {s : List (Vertex L)} (hs : IsWaveSeq η v s) :
    firstWaveSize η v = s.length := by
  rw [firstWaveSize_def, firstWave_eq_toFinset hv hη hs,
    List.toFinset_card_of_nodup (isWaveSeq_nodup hη hs)]
/-- `firstWaveOp η v` equals `toppleSeq s (addGrain v η)` for every wave sequence $s$. -/
theorem firstWaveOp_eq_toppleSeq {L : ℕ} {η : Sandpile L} {v : Vertex L} {s : List (Vertex L)}
    (hs : IsWaveSeq η v s) : firstWaveOp η v = toppleSeq s (addGrain v η) := by
  rw [firstWaveOp]; split_ifs with hex
  · exact toppleSeq_perm (perm_of_isWaveSeq hex.choose_spec hs) (addGrain v η)
  · exact False.elim (hex ⟨s, hs⟩)
/-- The drop vertex $v$ belongs to `firstWave η v` whenever $\eta(v) = 3$ and $\eta(w) \le 3$ for
all $w \ne v$. -/
theorem mem_firstWave_self {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) : v ∈ firstWave η v := by
  obtain ⟨s, hs⟩ := exists_isWaveSeq hv hη
  rw [firstWave_eq_toFinset hv hη hs]; obtain ⟨t, rfl, _⟩ := hs; simp
/-- The first wave has positive size whenever $\eta(v) = 3$ and $\eta(w) \le 3$ for $w \ne v$. -/
theorem firstWaveSize_pos {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) : 0 < firstWaveSize η v :=
  Finset.card_pos.mpr ⟨v, mem_firstWave_self hv hη⟩
/-- After the first wave at $v$, every vertex $w \ne v$ has height at most $3$. -/
theorem firstWaveOp_le_three_of_ne {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) {w : Vertex L} (hw : w ≠ v) : firstWaveOp η v w ≤ 3 := by
  obtain ⟨s, hs⟩ := exists_isWaveSeq hv hη
  rw [firstWaveOp_eq_toppleSeq hs]; exact hs.choose_spec.2.2.2 w hw
/-- After the first wave at $v$, vertex $v$ itself has height at most $4$. -/
theorem firstWaveOp_self_le_four {L : ℕ} {η : Sandpile L} {v : Vertex L} (hv : η v = 3)
    (hη : ∀ w, w ≠ v → η w ≤ 3) : firstWaveOp η v v ≤ 4 := by
  obtain ⟨s, hs⟩ := exists_isWaveSeq hv hη
  have hnodup := isWaveSeq_nodup hη hs
  have hop := firstWaveOp_eq_toppleSeq hs
  obtain ⟨t, hst, _⟩ := hs
  have hv_mem : v ∈ s := by rw [hst]; simp
  have hcnt_v : s.count v = 1 :=
    le_antisymm (list_count_le_one_of_nodup hnodup v) (List.count_pos_iff.mpr hv_mem)
  rw [hop, toppleSeq_apply, addGrain_apply]
  simp only [↓reduceIte, hv, hcnt_v, Nat.cast_one, mul_one]
  have := sum_neighbor_count_le_four_of_nodup hnodup v; omega
/-- On a stable sandpile $\eta$ with $\eta(v) = 3$, `firstWaveOp η v` is everywhere nonnegative. -/
theorem firstWaveOp_nonneg {L : ℕ} {η : Sandpile L} (hη : IsStable η) {v : Vertex L}
    (hv : η v = 3) (w : Vertex L) : 0 ≤ firstWaveOp η v w := by
  have hle : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  obtain ⟨s, hs⟩ := exists_isWaveSeq hv hle; rw [firstWaveOp_eq_toppleSeq hs]
  exact nonneg_toppleSeq_of_isLegalSeq
    (fun z ↦ (isStable_iff.mp hη z).1.trans (le_addGrain v η z)) hs.isLegalSeq w
/-- When `firstWaveOp η v v ≤ 3` on a stable sandpile with $\eta(v) = 3$, `firstWaveOp η v` is
already stable and equals `relax (addGrain v η)`. -/
theorem isStable_and_relax_eq_of_firstWaveOp_le_three {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {v : Vertex L} (hv : η v = 3) (h3 : firstWaveOp η v v ≤ 3) :
    IsStable (firstWaveOp η v) ∧ relax (addGrain v η) = firstWaveOp η v ∧
      (∀ w, topplingCount η v w = if w ∈ firstWave η v then 1 else 0) ∧
      topplingCount η v v = 1 ∧ avalancheSize η v = firstWaveSize η v := by
  have hle : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  obtain ⟨s, hs⟩ := exists_isWaveSeq hv hle
  have hnodup := isWaveSeq_nodup hle hs
  have hstab_s : IsStabilizingSeq (addGrain v η) s := by
    rw [isStabilizingSeq_iff]; refine ⟨hs.isLegalSeq, fun w ↦ ?_⟩
    rw [← firstWaveOp_eq_toppleSeq hs]
    by_cases hwv : w = v
    · subst hwv; exact h3
    · exact firstWaveOp_le_three_of_ne hv hle hwv
  have hcnt : ∀ w, topplingCount η v w = if w ∈ firstWave η v then 1 else 0 := fun w ↦ by
    rw [topplingCount_eq_count hstab_s]
    simp only [firstWave_eq_toFinset hv hle hs, List.mem_toFinset]
    by_cases hwm : w ∈ s
    · simp only [hwm, ↓reduceIte]
      exact le_antisymm (list_count_le_one_of_nodup hnodup w) (List.count_pos_iff.mpr hwm)
    · simp [hwm, List.count_eq_zero.mpr hwm]
  refine ⟨?_, ?_, hcnt, ?_, ?_⟩
  · rw [isStable_iff]; intro w; refine ⟨firstWaveOp_nonneg hη hv w, ?_⟩
    rw [firstWaveOp_eq_toppleSeq hs]; have := hstab_s.2 w; omega
  · rw [relax_eq_toppleSeq hstab_s, firstWaveOp_eq_toppleSeq hs]
  · rw [hcnt v, ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_firstWave_self hv hle))]
  · rw [avalancheSize_eq_length hstab_s, firstWaveSize_eq_length hv hle hs]
/-- Base stable sandpile $\eta_1$ before the second wave when `firstWaveOp η v v = 4`. -/
noncomputable def nextWaveBase {L : ℕ} (η : Sandpile L) (v : Vertex L) : Sandpile L :=
  fun w ↦ if w = v then 3 else firstWaveOp η v w
/-- Pointwise evaluation of `nextWaveBase`. -/
@[simp, grind =] lemma nextWaveBase_apply {L : ℕ} (η : Sandpile L) (v w : Vertex L) :
    nextWaveBase η v w = if w = v then 3 else firstWaveOp η v w := rfl
/-- When `firstWaveOp η v v = 4` on a stable sandpile with $\eta(v) = 3$, `nextWaveBase η v` is
stable with critical height $3$ at $v$, `firstWaveOp η v = addGrain v (nextWaveBase η v)`, and
both `topplingCount` and `avalancheSize` decompose additively across the first wave. -/
theorem nextWaveBase_spec {L : ℕ} {η : Sandpile L} (hη : IsStable η) {v : Vertex L}
    (hv : η v = 3) (h4 : firstWaveOp η v v = 4) :
    IsStable (nextWaveBase η v) ∧ nextWaveBase η v v = 3 ∧
      firstWaveOp η v = addGrain v (nextWaveBase η v) ∧
      (∀ w, topplingCount η v w =
        (if w ∈ firstWave η v then 1 else 0) + topplingCount (nextWaveBase η v) v w) ∧
      topplingCount η v v = 1 + topplingCount (nextWaveBase η v) v v ∧
      avalancheSize η v = firstWaveSize η v + avalancheSize (nextWaveBase η v) v := by
  have hle : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  have hstab1 : IsStable (nextWaveBase η v) := by
    rw [isStable_iff]; intro w; rw [nextWaveBase_apply]
    split_ifs with hwv
    · omega
    · have h0 := firstWaveOp_nonneg hη hv w
      have h3 := firstWaveOp_le_three_of_ne hv hle hwv; omega
  have hv1 : nextWaveBase η v v = 3 := by simp
  have hop : firstWaveOp η v = addGrain v (nextWaveBase η v) := by
    ext w; rw [addGrain_apply, nextWaveBase_apply]
    split_ifs with hwv
    · subst hwv; omega
    · rfl
  obtain ⟨s₁, hs₁⟩ := exists_isWaveSeq hv hle
  have hnodup₁ := isWaveSeq_nodup hle hs₁
  let s₂ := (exists_isStabilizingSeq (addGrain v (nextWaveBase η v))).choose
  have hs₂ : IsStabilizingSeq (addGrain v (nextWaveBase η v)) s₂ :=
    (exists_isStabilizingSeq (addGrain v (nextWaveBase η v))).choose_spec
  have hs₁₂ : IsStabilizingSeq (addGrain v η) (s₁ ++ s₂) := by
    rw [isStabilizingSeq_iff, isLegalSeq_append, toppleSeq_append,
      ← firstWaveOp_eq_toppleSeq hs₁, hop]
    exact ⟨⟨hs₁.isLegalSeq, hs₂.1⟩, hs₂.2⟩
  have hcnt : ∀ w, topplingCount η v w =
      (if w ∈ firstWave η v then 1 else 0) + topplingCount (nextWaveBase η v) v w := fun w ↦ by
    rw [topplingCount_eq_count hs₁₂, topplingCount_eq_count hs₂, List.count_append]
    simp only [firstWave_eq_toFinset hv hle hs₁, List.mem_toFinset]; congr 1
    by_cases hwm : w ∈ s₁
    · simp only [hwm, ↓reduceIte]
      exact le_antisymm (list_count_le_one_of_nodup hnodup₁ w) (List.count_pos_iff.mpr hwm)
    · simp [hwm, List.count_eq_zero.mpr hwm]
  refine ⟨hstab1, hv1, hop, hcnt, ?_, ?_⟩
  · rw [hcnt v, ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_firstWave_self hv hle))]
  · rw [avalancheSize_eq_length hs₁₂, List.length_append,
      firstWaveSize_eq_length hv hle hs₁, avalancheSize_eq_length hs₂]
/-- Sequence of waves $[W_{v1}(\eta), \ldots, W_{vn}(\eta)]$ generated by dropping a sand grain at a
critical vertex $v$ onto a stable sandpile $\eta \in \Omega$ (`[]` otherwise). -/
noncomputable def waveList {L : ℕ} (η : Sandpile L) (v : Vertex L) : List (Finset (Vertex L)) :=
  @dite _ (IsStable η ∧ η v = 3) (Classical.propDecidable _)
    (fun _h ↦
      if firstWaveOp η v v = 4 then firstWave η v :: waveList (nextWaveBase η v) v
      else [firstWave η v])
    (fun _ ↦ [])
termination_by avalancheSize η v
decreasing_by
  rename_i h4
  have hspec := nextWaveBase_spec _h.1 _h.2 h4
  have hpos := firstWaveSize_pos _h.2 (fun w _ ↦ by have := (isStable_iff.mp _h.1 w).2; omega)
  omega
/-- Number of waves $n(\eta, v)$ in the wave decomposition at $(v, \eta)$. -/
noncomputable def numWaves {L : ℕ} (η : Sandpile L) (v : Vertex L) : ℕ :=
  (waveList η v).length
/-- Definitional unfolding of `numWaves`. -/
lemma numWaves_def {L : ℕ} (η : Sandpile L) (v : Vertex L) :
    numWaves η v = (waveList η v).length := rfl
/-- Size $w_{vj}(\eta) = |W_{vj}(\eta)|$ of the $j$-th wave at $(v, \eta)$. -/
noncomputable def waveSize {L : ℕ} (η : Sandpile L) (v : Vertex L)
    (j : Fin (numWaves η v)) : ℕ :=
  ((waveList η v)[j.1]).card
/-- Definitional unfolding of `waveSize`. -/
lemma waveSize_def {L : ℕ} (η : Sandpile L) (v : Vertex L) (j : Fin (numWaves η v)) :
    waveSize η v j = ((waveList η v)[j.1]).card := rfl
/-- Recursive unfolding of `waveList` for a critical vertex $v$ on a stable sandpile $\eta$. -/
theorem waveList_eq_of_isStable {L : ℕ} {η : Sandpile L} (hη : IsStable η) {v : Vertex L}
    (hv : η v = 3) :
    waveList η v = if firstWaveOp η v v = 4 then firstWave η v :: waveList (nextWaveBase η v) v
      else [firstWave η v] := by
  rw [waveList]; split_ifs with hc _ <;> first | rfl | exact False.elim (hc ⟨hη, hv⟩)
/-- For a stable sandpile $\eta$ and critical vertex $v$, the number of waves equals the number of
topplings $n(v, v; \eta)$ of $v$ itself. -/
theorem numWaves_eq_topplingCount_self {L : ℕ} {η : Sandpile L} (hη : IsStable η) {v : Vertex L}
    (hv : η v = 3) : numWaves η v = topplingCount η v v := by
  suffices ∀ k : ℕ, ∀ ξ : Sandpile L, avalancheSize ξ v ≤ k → IsStable ξ → ξ v = 3 →
      numWaves ξ v = topplingCount ξ v v from this (avalancheSize η v) η le_rfl hη hv
  intro k; induction k with
  | zero =>
    intro ξ hk hξ hvξ
    have hle : ∀ w, w ≠ v → ξ w ≤ 3 := fun w _ ↦ by have := (isStable_iff.mp hξ w).2; omega
    by_cases h4 : firstWaveOp ξ v v = 4
    · have hspec := nextWaveBase_spec hξ hvξ h4; have hpos := firstWaveSize_pos hvξ hle; omega
    · have h3 : firstWaveOp ξ v v ≤ 3 := by have := firstWaveOp_self_le_four hvξ hle; omega
      have hpos := firstWaveSize_pos hvξ hle
      have h1 := (isStable_and_relax_eq_of_firstWaveOp_le_three hξ hvξ h3).2.2.2.2; omega
  | succ k ih =>
    intro ξ hk hξ hvξ
    have hle : ∀ w, w ≠ v → ξ w ≤ 3 := fun w _ ↦ by have := (isStable_iff.mp hξ w).2; omega
    rw [numWaves_def, waveList_eq_of_isStable hξ hvξ]; split_ifs with h4
    · obtain ⟨hstab1, hv1, _, _, htc, hav⟩ := nextWaveBase_spec hξ hvξ h4
      have hpos := firstWaveSize_pos hvξ hle
      rw [List.length_cons, ← numWaves_def, ih (nextWaveBase ξ v) (by omega) hstab1 hv1, htc]; omega
    · have h3 : firstWaveOp ξ v v ≤ 3 := by have := firstWaveOp_self_le_four hvξ hle; omega
      rw [List.length_singleton, (isStable_and_relax_eq_of_firstWaveOp_le_three hξ hvξ h3).2.2.2.1]
/-- On any stable sandpile $\eta$, no vertex $w$ topples more times than the drop vertex $u$ itself
during the relaxation of $\alpha_u \eta$. -/
theorem topplingCount_le_self {L : ℕ} {η : Sandpile L} (hη : IsStable η) (u w : Vertex L) :
    topplingCount η u w ≤ topplingCount η u u := by
  by_cases hu3 : η u < 3
  · have hle : ∀ z, η z ≤ 3 := fun z ↦ by have := (isStable_iff.mp hη z).2; omega
    rw [topplingCount_eq_zero_of_le_two hle hu3 w, topplingCount_eq_zero_of_le_two hle hu3 u]
  · have hu_eq : η u = 3 := by have := (isStable_iff.mp hη u).2; omega
    suffices ∀ k : ℕ, ∀ ξ : Sandpile L, avalancheSize ξ u ≤ k → IsStable ξ → ξ u = 3 →
        topplingCount ξ u w ≤ topplingCount ξ u u from this (avalancheSize η u) η le_rfl hη hu_eq
    intro k; induction k with
    | zero =>
      intro ξ hk hξ huξ
      have hle : ∀ z, z ≠ u → ξ z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hξ z).2; omega
      have hpos := firstWaveSize_pos huξ hle
      by_cases h4 : firstWaveOp ξ u u = 4
      · have := (nextWaveBase_spec hξ huξ h4).2.2.2.2.2; omega
      · have h3 : firstWaveOp ξ u u ≤ 3 := by have := firstWaveOp_self_le_four huξ hle; omega
        have := (isStable_and_relax_eq_of_firstWaveOp_le_three hξ huξ h3).2.2.2.2; omega
    | succ k ih =>
      intro ξ hk hξ huξ
      have hle : ∀ z, z ≠ u → ξ z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hξ z).2; omega
      by_cases h4 : firstWaveOp ξ u u = 4
      · obtain ⟨hstab1, hu1, _, hcnt, htc, hav⟩ := nextWaveBase_spec hξ huξ h4
        have hpos := firstWaveSize_pos huξ hle
        have hih := ih (nextWaveBase ξ u) (by omega) hstab1 hu1
        rw [hcnt w, htc]; split_ifs <;> omega
      · have h3 : firstWaveOp ξ u u ≤ 3 := by have := firstWaveOp_self_le_four huξ hle; omega
        obtain ⟨_, _, hcnt, htc, _⟩ := isStable_and_relax_eq_of_firstWaveOp_le_three hξ huξ h3
        rw [hcnt w, htc]; split_ifs <;> omega
private lemma sum_fin_card_eq_map_sum {α : Type*} (l : List (Finset α)) :
    (∑ j : Fin l.length, (l[j.1]).card) = (l.map Finset.card).sum := by
  rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) (fun i _ _ ↦ by simp)
private lemma sum_waveSize_eq_map_sum {L : ℕ} (ξ : Sandpile L) (v : Vertex L) :
    (∑ j : Fin (numWaves ξ v), waveSize ξ v j) = ((waveList ξ v).map Finset.card).sum :=
  sum_fin_card_eq_map_sum (waveList ξ v)
/-- The avalanche size $x(\eta, v)$ triggered at a critical vertex $v$ on a stable sandpile $\eta$
equals the sum of its wave sizes $\sum_{j=1}^{n(\eta, v)} w_{vj}(\eta)$. -/
theorem avalancheSize_eq_sum_waveSize {L : ℕ} {η : Sandpile L} (hη : IsStable η) {v : Vertex L}
    (hv : η v = 3) : avalancheSize η v = ∑ j : Fin (numWaves η v), waveSize η v j := by
  suffices ∀ k : ℕ, ∀ ξ : Sandpile L, avalancheSize ξ v ≤ k → IsStable ξ → ξ v = 3 →
      avalancheSize ξ v = ∑ j : Fin (numWaves ξ v), waveSize ξ v j from
    this (avalancheSize η v) η le_rfl hη hv
  intro k; induction k with
  | zero =>
    intro ξ hk hξ hvξ
    have hle : ∀ z, z ≠ v → ξ z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hξ z).2; omega
    have hpos := firstWaveSize_pos hvξ hle
    by_cases h4 : firstWaveOp ξ v v = 4
    · have := (nextWaveBase_spec hξ hvξ h4).2.2.2.2.2; omega
    · have h3 : firstWaveOp ξ v v ≤ 3 := by have := firstWaveOp_self_le_four hvξ hle; omega
      have := (isStable_and_relax_eq_of_firstWaveOp_le_three hξ hvξ h3).2.2.2.2; omega
  | succ k ih =>
    intro ξ hk hξ hvξ
    have hle : ∀ z, z ≠ v → ξ z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hξ z).2; omega
    have hwl := waveList_eq_of_isStable hξ hvξ
    by_cases h4 : firstWaveOp ξ v v = 4
    · obtain ⟨hstab1, hv1, _, _, _, hav⟩ := nextWaveBase_spec hξ hvξ h4
      have hpos := firstWaveSize_pos hvξ hle
      have hih := ih (nextWaveBase ξ v) (by omega) hstab1 hv1
      have hcons : waveList ξ v = firstWave ξ v :: waveList (nextWaveBase ξ v) v := by
        simpa [h4] using hwl
      rw [sum_waveSize_eq_map_sum, hcons, List.map_cons, List.sum_cons, ← firstWaveSize_def,
        ← sum_waveSize_eq_map_sum, ← hih, hav]
    · have h3 : firstWaveOp ξ v v ≤ 3 := by have := firstWaveOp_self_le_four hvξ hle; omega
      have hsing : waveList ξ v = [firstWave ξ v] := by simpa [h4] using hwl
      rw [sum_waveSize_eq_map_sum, hsing, List.map_singleton, List.sum_singleton,
        ← firstWaveSize_def, (isStable_and_relax_eq_of_firstWaveOp_le_three hξ hvξ h3).2.2.2.2]

/-! ### Generators, First-Wave Invariance, and Post-Wave Connected Components -/

/-- A subset $A \subseteq V$ is a *generator* in $\eta$ if it induces a connected subgraph of
`latticeGraph L`, consists of critical vertices ($\eta(v) = 3$), and is maximal among connected
critical subsets (closed under critical lattice neighbors). -/
def IsGenerator {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) : Prop :=
  ((latticeGraph L).induce (A : Set (Vertex L))).Connected ∧ (∀ v ∈ A, η v = 3) ∧
    ∀ v ∈ A, ∀ w : Vertex L, (latticeGraph L).Adj v w → η w = 3 → w ∈ A
/-- Definitional unfolding of `IsGenerator`. -/
lemma isGenerator_def {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    IsGenerator η A = (((latticeGraph L).induce (A : Set (Vertex L))).Connected ∧
      (∀ v ∈ A, η v = 3) ∧ ∀ v ∈ A, ∀ w : Vertex L, (latticeGraph L).Adj v w → η w = 3 → w ∈ A) :=
  rfl
/-- Every generator $A$ is nonempty. -/
theorem IsGenerator.nonempty {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hA : IsGenerator η A) : A.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := hA.1.nonempty; exact ⟨v, hv⟩
/-- Every vertex of a generator $A$ is critical in $\eta$. -/
theorem IsGenerator.subset_critical {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hA : IsGenerator η A) : (A : Set (Vertex L)) ⊆ {v : Vertex L | η v = 3} :=
  fun v hv ↦ hA.2.1 v hv
private def induceSubsetHom {V : Type*} (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    G.induce S →g G.induce T where
  toFun x := ⟨x.1, hST x.2⟩
  map_rel' h := h
private lemma walk_induce_of_subset {V : Type*} {G : SimpleGraph V} {T S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → y ∈ S) {x y : T}
    (p : (G.induce T).Walk x y) (hx : x.1 ∈ S) :
    ∃ hy : y.1 ∈ S, Nonempty ((G.induce S).Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩) := by
  induction p with
  | nil => exact ⟨hx, ⟨.nil⟩⟩
  | @cons a b c hadj q ih =>
    have hb : b.1 ∈ S := hclosed a.1 hx b.1 b.2 hadj
    obtain ⟨hc, ⟨wq⟩⟩ := ih hb
    exact ⟨hc, ⟨@SimpleGraph.Walk.cons _ (G.induce S) ⟨a.1, hx⟩ ⟨b.1, hb⟩ ⟨c.1, hc⟩ hadj wq⟩⟩
/-- `IsGenerator η A` holds iff $A$ is the vertex set of a `SimpleGraph.ConnectedComponent` of the
critical induced subgraph `(latticeGraph L).induce {v | η v = 3}`. -/
theorem isGenerator_iff_exists_connectedComponent {L : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} :
    IsGenerator η A ↔
      ∃ c : ((latticeGraph L).induce {v : Vertex L | η v = 3}).ConnectedComponent,
        (A : Set (Vertex L)) = Subtype.val '' c.supp := by
  let Cset : Set (Vertex L) := {v : Vertex L | η v = 3}
  let GC := (latticeGraph L).induce Cset
  constructor
  · intro hA
    obtain ⟨v₀, hv₀A⟩ := hA.nonempty
    have hv₀C : v₀ ∈ Cset := hA.2.1 v₀ hv₀A
    refine ⟨GC.connectedComponentMk ⟨v₀, hv₀C⟩, Set.ext fun u ↦ ⟨fun huA ↦ ?_, ?_⟩⟩
    · have huC : u ∈ Cset := hA.2.1 u huA
      refine ⟨⟨u, huC⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact (hA.1.preconnected ⟨u, huA⟩ ⟨v₀, hv₀A⟩).map (induceSubsetHom _ hA.subset_critical)
    · rintro ⟨⟨u', hu'C⟩, hsupp, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hsupp
      obtain ⟨p⟩ := hsupp.symm
      exact (walk_induce_of_subset (G := latticeGraph L) (T := Cset) (S := (A : Set (Vertex L)))
        (fun x hx y hy hadj ↦ hA.2.2 x hx y hadj hy) p hv₀A).1
  · rintro ⟨c, hcA⟩
    have hcrit : ∀ v ∈ A, η v = 3 := fun v hv ↦ by
      have hv' : v ∈ (A : Set (Vertex L)) := hv
      rw [hcA] at hv'; obtain ⟨⟨_, hx⟩, _, rfl⟩ := hv'; exact hx
    have hclosed : ∀ v ∈ A, ∀ w : Vertex L, (latticeGraph L).Adj v w → η w = 3 → w ∈ A := by
      intro v hv w hadj hw3
      have hv' : v ∈ (A : Set (Vertex L)) := hv
      rw [hcA] at hv'
      obtain ⟨⟨v', hv'C⟩, hvsupp, rfl⟩ := hv'
      have hadjC : GC.Adj ⟨v', hv'C⟩ ⟨w, hw3⟩ := hadj
      have hwsupp := c.mem_supp_of_adj_mem_supp hvsupp hadjC
      have hwA : w ∈ (A : Set (Vertex L)) := by rw [hcA]; exact ⟨⟨w, hw3⟩, hwsupp, rfl⟩
      exact hwA
    refine ⟨{ preconnected := fun ⟨u, huA⟩ ⟨v, hvA⟩ ↦ ?_, nonempty := ?_ }, hcrit, hclosed⟩
    · have hu' : u ∈ Subtype.val '' c.supp := hcA ▸ huA
      have hv' : v ∈ Subtype.val '' c.supp := hcA ▸ hvA
      obtain ⟨xu, hxu, rfl⟩ := hu'
      obtain ⟨xv, hxv, rfl⟩ := hv'
      obtain ⟨p⟩ := c.reachable_of_mem_supp hxu hxv
      obtain ⟨_, ⟨wp⟩⟩ := walk_induce_of_subset (G := latticeGraph L) (T := Cset)
        (S := (A : Set (Vertex L))) (fun x hx y hy hadj ↦ hclosed x hx y hadj hy) p huA
      exact ⟨wp⟩
    · obtain ⟨x, hx⟩ := c.nonempty_supp
      have hxA : x.1 ∈ (A : Set (Vertex L)) := by rw [hcA]; exact ⟨x, hx, rfl⟩
      exact ⟨⟨x.1, hxA⟩⟩
private lemma exists_boundary_edge_of_walk {L : ℕ} {A S : Finset (Vertex L)}
    {x y : ↥(A : Set (Vertex L))} (p : ((latticeGraph L).induce (A : Set (Vertex L))).Walk x y)
    (hx : x.1 ∈ S) (hy : y.1 ∉ S) :
    ∃ u ∈ S, ∃ w ∈ A, w ∉ S ∧ (latticeGraph L).Adj u w := by
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c hadj q ih =>
    by_cases hb : b.1 ∈ S
    · exact ih hb hy
    · exact ⟨a.1, hx, b.1, b.2, hb, hadj⟩
/-- For any generator $A$ in $\eta$ and $v \in A$, there exists a duplicate-free permutation $s_A$
of $A$ starting with $v$ that is a legal toppling sequence for $\alpha_v \eta$. -/
theorem exists_isLegalSeq_perm_of_isGenerator {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hA : IsGenerator η A) {v : Vertex L} (hv : v ∈ A) :
    ∃ tA : List (Vertex L), (v :: tA).Nodup ∧ (v :: tA).toFinset = A ∧
      IsLegalSeq (addGrain v η) (v :: tA) := by
  have hv_leg : IsLegalSeq (addGrain v η) [v] := by
    rw [isLegalSeq_cons]; refine ⟨?_, trivial⟩
    rw [isLegalTopple_iff, addGrain_apply]; simp [hA.2.1 v hv]
  suffices ∀ k : ℕ, ∀ t : List (Vertex L), (v :: t).Nodup → (v :: t).toFinset ⊆ A →
      IsLegalSeq (addGrain v η) (v :: t) → A.card - (v :: t).toFinset.card ≤ k →
      ∃ tA : List (Vertex L), (v :: tA).Nodup ∧ (v :: tA).toFinset = A ∧
        IsLegalSeq (addGrain v η) (v :: tA) from
    this A.card [] (List.nodup_singleton v) (by simp [hv]) hv_leg (Nat.sub_le _ _)
  intro k; induction k with
  | zero =>
    intro t hnod hsub hleg hk
    exact ⟨t, hnod, Finset.eq_of_subset_of_card_le hsub (by omega), hleg⟩
  | succ k ih =>
    intro t hnod hsub hleg hk
    by_cases heq : (v :: t).toFinset = A
    · exact ⟨t, hnod, heq, hleg⟩
    · have hex : ∃ z ∈ A, z ∉ (v :: t).toFinset := by
        by_contra hall; push Not at hall
        exact heq (Finset.Subset.antisymm hsub fun z hz ↦ hall z hz)
      obtain ⟨z, hzA, hz_not⟩ := hex
      obtain ⟨p⟩ := hA.1.preconnected ⟨v, hv⟩ ⟨z, hzA⟩
      obtain ⟨u, huS, w, hwA, hwS, hadj⟩ := exists_boundary_edge_of_walk p (by simp) hz_not
      have hw_not_mem : w ∉ v :: t := by simpa using hwS
      have hnod' : (v :: (t ++ [w])).Nodup := by
        have heq_l : v :: (t ++ [w]) = (v :: t) ++ [w] := rfl
        rw [heq_l, List.nodup_append]
        exact ⟨hnod, List.nodup_singleton w, fun x hx y hy hxy ↦ by
          rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hw_not_mem hx⟩
      have hsub' : (v :: (t ++ [w])).toFinset ⊆ A := by
        intro x hx
        rcases (by simpa using hx : x = v ∨ x = w ∨ x ∈ t) with rfl | rfl | hx
        · exact hv
        · exact hwA
        · exact hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem v hx))
      have hw_leg : IsLegalTopple (toppleSeq (v :: t) (addGrain v η)) w := by
        rw [isLegalTopple_iff, toppleSeq_apply, addGrain_apply]
        have hwv : w ≠ v := fun h ↦ hw_not_mem (by simp [h])
        have hcnt_w : (v :: t).count w = 0 := List.count_eq_zero.mpr hw_not_mem
        have hu_mem_nb : u ∈ (latticeGraph L).neighborFinset w := by
          rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
        have hu_cnt : 1 ≤ ((v :: t).count u : ℤ) := by
          exact_mod_cast List.count_pos_iff.mpr (List.mem_toFinset.mp huS)
        have hsum_ge : (1 : ℤ) ≤ ∑ x ∈ (latticeGraph L).neighborFinset w, ((v :: t).count x : ℤ) :=
          hu_cnt.trans (Finset.single_le_sum (fun _ _ ↦ Int.natCast_nonneg _) hu_mem_nb)
        simp only [hwv, ↓reduceIte, hA.2.1 w hwA, hcnt_w, Nat.cast_zero, mul_zero]; omega
      have hleg' : IsLegalSeq (addGrain v η) (v :: (t ++ [w])) := by
        have heq_l : v :: (t ++ [w]) = (v :: t) ++ [w] := rfl
        rw [heq_l, isLegalSeq_append]; exact ⟨hleg, (isLegalSeq_cons _ _ _).mpr ⟨hw_leg, trivial⟩⟩
      have hcard' : (v :: (t ++ [w])).toFinset.card = (v :: t).toFinset.card + 1 := by
        rw [List.toFinset_card_of_nodup hnod', List.toFinset_card_of_nodup hnod]; simp
      have hle_card : (v :: (t ++ [w])).toFinset.card ≤ A.card := Finset.card_le_card hsub'
      exact ih (t ++ [w]) hnod' hsub' hleg' (by omega)
/-- Every vertex of a generator $A$ topples in the first wave triggered at any $v \in A$. -/
theorem subset_firstWave_of_isGenerator {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {v : Vertex L} (hv : v ∈ A) :
    A ⊆ firstWave η v := by
  have hle : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  obtain ⟨tA, hnodA, hfinA, hlegA⟩ := exists_isLegalSeq_perm_of_isGenerator hA hv
  have htA_res : IsRestrictedLegalSeq v (topple v (addGrain v η)) tA :=
    isRestrictedLegalSeq_iff.mpr ⟨(isLegalSeq_cons _ _ _).mp hlegA |>.2,
      (List.nodup_cons.mp hnodA).1⟩
  obtain ⟨s, hs⟩ := exists_isWaveSeq (hA.2.1 v hv) hle
  rw [firstWave_eq_toFinset (hA.2.1 v hv) hle hs, ← hfinA]
  obtain ⟨t, rfl, _, ht_res, hstab⟩ := hs
  intro w hw; rw [List.mem_toFinset] at hw ⊢
  rcases List.mem_cons.mp hw with rfl | hwt
  · simp
  · have hcnt := count_le_of_isRestrictedLegalSeq htA_res ht_res hstab w
    have hpos : 0 < tA.count w := List.count_pos_iff.mpr hwt
    exact List.mem_cons_of_mem v (List.count_pos_iff.mp (lt_of_lt_of_le hpos hcnt))
private lemma isLegalSeq_congr_avoid {L : ℕ} {ξ₁ ξ₂ : Sandpile L} {A : Finset (Vertex L)}
    {r : List (Vertex L)} (hdisj : ∀ z ∈ r, z ∉ A) (heq : ∀ z, z ∉ A → ξ₁ z = ξ₂ z)
    (hr : IsLegalSeq ξ₁ r) : IsLegalSeq ξ₂ r := by
  induction r generalizing ξ₁ ξ₂ with
  | nil => trivial
  | cons w t ih =>
    obtain ⟨hw_leg, ht_leg⟩ := (isLegalSeq_cons _ _ _).mp hr
    have hwA : w ∉ A := hdisj w (by simp)
    have hw_leg₂ : IsLegalTopple ξ₂ w := by
      rw [isLegalTopple_iff] at hw_leg ⊢; rw [← heq w hwA]; exact hw_leg
    refine (isLegalSeq_cons _ _ _).mpr ⟨hw_leg₂, ih (fun z hz ↦ hdisj z (by simp [hz])) ?_ ht_leg⟩
    intro z hzA; simp only [topple_apply, heq z hzA]
/-- The first wave $W_{u1}(\eta)$ is identical for all vertices $u, v$ in a generator $A$ of a
stable sandpile $\eta \in \Omega$. -/
theorem firstWave_eq_of_isGenerator {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {u v : Vertex L} (hu : u ∈ A) (hv : v ∈ A) :
    firstWave η u = firstWave η v := by
  have hle_u : ∀ z, z ≠ u → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  have hle_v : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  obtain ⟨tAu, hnodAu, hfinAu, hlegAu⟩ := exists_isLegalSeq_perm_of_isGenerator hA hu
  obtain ⟨tAv, hnodAv, hfinAv, hlegAv⟩ := exists_isLegalSeq_perm_of_isGenerator hA hv
  have htAu_res : IsRestrictedLegalSeq u (topple u (addGrain u η)) tAu :=
    isRestrictedLegalSeq_iff.mpr ⟨(isLegalSeq_cons _ _ _).mp hlegAu |>.2,
      (List.nodup_cons.mp hnodAu).1⟩
  obtain ⟨r, hs_u⟩ := exists_waveSeq_ext (hA.2.1 u hu) hle_u htAu_res
  have hnod_u := isWaveSeq_nodup hle_u hs_u
  have hr_notA : ∀ z ∈ r, z ∉ A := by
    intro z hzr hzA
    have heq_l : u :: (tAu ++ r) = (u :: tAu) ++ r := rfl
    rw [heq_l, List.nodup_append] at hnod_u
    rw [← hfinAu, List.mem_toFinset] at hzA
    exact hnod_u.2.2 z hzA z hzr rfl
  have hpermA : (u :: tAu).Perm (v :: tAv) := by
    rw [List.perm_iff_count]; intro z
    by_cases hzA : z ∈ A
    · have h1 : z ∈ u :: tAu := List.mem_toFinset.mp (hfinAu.symm ▸ hzA)
      have h2 : z ∈ v :: tAv := List.mem_toFinset.mp (hfinAv.symm ▸ hzA)
      have hc1 := le_antisymm (list_count_le_one_of_nodup hnodAu z) (List.count_pos_iff.mpr h1)
      have hc2 := le_antisymm (list_count_le_one_of_nodup hnodAv z) (List.count_pos_iff.mpr h2)
      omega
    · have h1 : z ∉ u :: tAu := fun h ↦ hzA (hfinAu ▸ List.mem_toFinset.mpr h)
      have h2 : z ∉ v :: tAv := fun h ↦ hzA (hfinAv ▸ List.mem_toFinset.mpr h)
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
  have hr_leg_u : IsLegalSeq (toppleSeq (u :: tAu) (addGrain u η)) r := by
    have hleg_full := hs_u.isLegalSeq
    have heq_l : u :: (tAu ++ r) = (u :: tAu) ++ r := rfl
    rw [heq_l, isLegalSeq_append] at hleg_full; exact hleg_full.2
  have hr_leg_v : IsLegalSeq (toppleSeq (v :: tAv) (addGrain v η)) r := by
    refine isLegalSeq_congr_avoid hr_notA (fun z hzA ↦ ?_) hr_leg_u
    rw [toppleSeq_addGrain_comm, toppleSeq_addGrain_comm, toppleSeq_perm hpermA η,
      addGrain_apply, addGrain_apply]
    have hzu : z ≠ u := fun h ↦ hzA (h ▸ hu)
    have hzv : z ≠ v := fun h ↦ hzA (h ▸ hv)
    simp [hzu, hzv]
  have hs_v : IsWaveSeq η v (v :: (tAv ++ r)) := by
    have hv_leg : IsLegalTopple (addGrain v η) v := by
      rw [isLegalTopple_iff, addGrain_apply]; simp [hA.2.1 v hv]
    have hfull_leg : IsLegalSeq (addGrain v η) (v :: (tAv ++ r)) := by
      have heq_l : v :: (tAv ++ r) = (v :: tAv) ++ r := rfl
      rw [heq_l, isLegalSeq_append]; exact ⟨hlegAv, hr_leg_v⟩
    have hv_not : v ∉ tAv ++ r := by
      rw [List.mem_append, not_or]
      exact ⟨(List.nodup_cons.mp hnodAv).1, fun hvr ↦ hr_notA v hvr hv⟩
    have htAv_r_res : IsRestrictedLegalSeq v (topple v (addGrain v η)) (tAv ++ r) :=
      isRestrictedLegalSeq_iff.mpr ⟨(isLegalSeq_cons _ _ _).mp hfull_leg |>.2, hv_not⟩
    refine ⟨tAv ++ r, rfl, hv_leg, htAv_r_res, fun w hwv ↦ ?_⟩
    have hperm_full : (v :: (tAv ++ r)).Perm (u :: (tAu ++ r)) := hpermA.symm.append_right r
    rw [toppleSeq_addGrain_comm, toppleSeq_perm hperm_full η, addGrain_apply]
    simp only [hwv, ↓reduceIte]
    by_cases hwu : w = u
    · subst hwu
      have h4 := firstWaveOp_self_le_four (hA.2.1 w hu) hle_u
      rw [firstWaveOp_eq_toppleSeq hs_u, toppleSeq_addGrain_comm, addGrain_apply] at h4
      simp only [↓reduceIte] at h4; omega
    · have h3 := hs_u.choose_spec.2.2.2 w hwu
      rw [toppleSeq_addGrain_comm, addGrain_apply] at h3
      simp only [hwu, ↓reduceIte] at h3; exact h3
  rw [firstWave_eq_toFinset (hA.2.1 u hu) hle_u hs_u,
    firstWave_eq_toFinset (hA.2.1 v hv) hle_v hs_v]
  have heq_u : (u :: (tAu ++ r)).toFinset = (u :: tAu).toFinset ∪ r.toFinset := by
    change ((u :: tAu) ++ r).toFinset = _; exact List.toFinset_append
  have heq_v : (v :: (tAv ++ r)).toFinset = (v :: tAv).toFinset ∪ r.toFinset := by
    change ((v :: tAv) ++ r).toFinset = _; exact List.toFinset_append
  rw [heq_u, heq_v, hfinAu, hfinAv]
/-- Well-defined first wave $W_A(\eta)$ associated with a subset/generator $A \subseteq V$. -/
noncomputable def generatorWave {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    Finset (Vertex L) :=
  if h : A.Nonempty then firstWave η h.choose else ∅
/-- For any generator $A$ in a stable sandpile $\eta$ and $v \in A$, `generatorWave η A` equals
`firstWave η v`. -/
theorem generatorWave_eq_firstWave {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {v : Vertex L} (hv : v ∈ A) :
    generatorWave η A = firstWave η v := by
  have hne : A.Nonempty := ⟨v, hv⟩
  simp only [generatorWave, hne, ↓reduceDIte]
  exact firstWave_eq_of_isGenerator hη hA hne.choose_spec hv
/-- Size $w_A(\eta) = |W_A(\eta)|$ of the first wave of generator $A$. -/
noncomputable def generatorWaveSize {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) : ℕ :=
  (generatorWave η A).card
/-- Definitional unfolding of `generatorWaveSize`. -/
lemma generatorWaveSize_def {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    generatorWaveSize η A = (generatorWave η A).card := rfl
/-- For any generator $A$ in a stable sandpile $\eta$ and $v \in A$, `generatorWaveSize η A` equals
`firstWaveSize η v`. -/
theorem generatorWaveSize_eq_firstWaveSize {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {v : Vertex L} (hv : v ∈ A) :
    generatorWaveSize η A = firstWaveSize η v := by
  rw [generatorWaveSize_def, firstWaveSize_def, generatorWave_eq_firstWave hη hA hv]
/-- Post-wave sandpile $\eta^A = \tau_{x_k} \cdots \tau_{x_1} \eta$ obtained by toppling each
vertex of $W_A(\eta)$ once on $\eta$. -/
noncomputable def postWaveSandpile {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    Sandpile L :=
  toppleSeq (generatorWave η A).toList η
/-- `postWaveSandpile η A` agrees with `toppleSeq s η` for any duplicate-free list $s$ whose vertex
set is `generatorWave η A`. -/
theorem postWaveSandpile_eq_toppleSeq {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    {s : List (Vertex L)} (hnod : s.Nodup) (hfin : s.toFinset = generatorWave η A) :
    postWaveSandpile η A = toppleSeq s η := by
  apply toppleSeq_eq_of_count_eq; intro w
  have hnod0 : (generatorWave η A).toList.Nodup := Finset.nodup_toList _
  by_cases hw : w ∈ generatorWave η A
  · have h1 : w ∈ (generatorWave η A).toList := Finset.mem_toList.mpr hw
    have h2 : w ∈ s := List.mem_toFinset.mp (hfin.symm ▸ hw)
    have hc1 := le_antisymm (list_count_le_one_of_nodup hnod0 w) (List.count_pos_iff.mpr h1)
    have hc2 := le_antisymm (list_count_le_one_of_nodup hnod w) (List.count_pos_iff.mpr h2)
    omega
  · have h1 : w ∉ (generatorWave η A).toList := by simpa using hw
    have h2 : w ∉ s := fun h ↦ hw (hfin ▸ List.mem_toFinset.mpr h)
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
/-- Closed-form pointwise height formula for the post-wave sandpile $\eta^A$. -/
theorem postWaveSandpile_apply {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) (w : Vertex L) :
    postWaveSandpile η A w =
      η w + (((latticeGraph L).neighborFinset w ∩ generatorWave η A).card : ℤ) -
        if w ∈ generatorWave η A then 4 else 0 := by
  let l := (generatorWave η A).toList
  have hnod : l.Nodup := Finset.nodup_toList _
  have hcnt : ∀ u : Vertex L, (l.count u : ℤ) = if u ∈ generatorWave η A then 1 else 0 := fun u ↦ by
    by_cases hu : u ∈ generatorWave η A
    · have hul : u ∈ l := Finset.mem_toList.mpr hu
      have hc := le_antisymm (list_count_le_one_of_nodup hnod u) (List.count_pos_iff.mpr hul)
      simp [hu, hc]
    · have hul : u ∉ l := by simpa [l] using hu
      simp [hu, List.count_eq_zero.mpr hul]
  rw [postWaveSandpile, toppleSeq_apply]
  change η w - 4 * (l.count w : ℤ) + ∑ u ∈ (latticeGraph L).neighborFinset w, (l.count u : ℤ) = _
  simp_rw [hcnt]
  have hsum : (∑ u ∈ (latticeGraph L).neighborFinset w,
      if u ∈ generatorWave η A then (1 : ℤ) else 0) =
      (((latticeGraph L).neighborFinset w ∩ generatorWave η A).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_one]
  rw [hsum]; split_ifs <;> ring
/-- For any generator $A$ in a stable sandpile $\eta$ and $v \in A$, the first-wave sandpile at $v$
satisfies $R^\eta_{v1} \alpha_v \eta = \alpha_v \eta^A$. -/
theorem firstWaveOp_eq_addGrain_postWaveSandpile {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {v : Vertex L} (hv : v ∈ A) :
    firstWaveOp η v = addGrain v (postWaveSandpile η A) := by
  have hle : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  obtain ⟨s, hs⟩ := exists_isWaveSeq (hA.2.1 v hv) hle
  have hnod := isWaveSeq_nodup hle hs
  have hfin : s.toFinset = generatorWave η A := by
    rw [generatorWave_eq_firstWave hη hA hv, firstWave_eq_toFinset (hA.2.1 v hv) hle hs]
  rw [firstWaveOp_eq_toppleSeq hs, toppleSeq_addGrain_comm, postWaveSandpile_eq_toppleSeq hnod hfin]
/-- Finite set of lattice-connected components of an induced vertex subset $S \subseteq V$. -/
noncomputable def connectedComponentsOf {L : ℕ} (S : Finset (Vertex L)) :
    Finset (Finset (Vertex L)) :=
  (Finset.univ : Finset ((latticeGraph L).induce (S : Set (Vertex L))).ConnectedComponent).image
    fun c ↦ @Finset.filter _ (fun v ↦ ∃ hv : v ∈ S,
      ((latticeGraph L).induce (S : Set (Vertex L))).connectedComponentMk ⟨v, hv⟩ = c)
      (Classical.decPred _) S
private lemma mem_componentFilter_iff {L : ℕ} {S : Finset (Vertex L)}
    (c : ((latticeGraph L).induce (S : Set (Vertex L))).ConnectedComponent) (v : Vertex L) :
    (v ∈ @Finset.filter _ (fun u ↦ ∃ hu : u ∈ S,
      ((latticeGraph L).induce (S : Set (Vertex L))).connectedComponentMk ⟨u, hu⟩ = c)
      (Classical.decPred _) S) ↔ ∃ hv : v ∈ S, ⟨v, hv⟩ ∈ c.supp := by
  rw [@Finset.mem_filter]
  exact ⟨fun ⟨_, hv, hc⟩ ↦ ⟨hv, hc⟩, fun ⟨hv, hc⟩ ↦ ⟨hv, hv, hc⟩⟩
/-- Structural properties of every component $B \in \mathrm{connectedComponentsOf}(S)$:
nonemptiness, inclusion in $S$, induced connectedness, and closure under $S$-neighbors. -/
theorem mem_connectedComponentsOf_props {L : ℕ} {S B : Finset (Vertex L)}
    (hB : B ∈ connectedComponentsOf S) :
    B.Nonempty ∧ B ⊆ S ∧ ((latticeGraph L).induce (B : Set (Vertex L))).Connected ∧
      ∀ v ∈ B, ∀ w ∈ S, (latticeGraph L).Adj v w → w ∈ B := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨⟨v₀, hv₀S⟩, hv₀c⟩ := c.nonempty_supp
  let P : Vertex L → Prop := fun u ↦ ∃ hu : u ∈ S,
    ((latticeGraph L).induce (S : Set (Vertex L))).connectedComponentMk ⟨u, hu⟩ = c
  let Bc : Finset (Vertex L) := @Finset.filter _ P (Classical.decPred P) S
  have hv₀B : v₀ ∈ Bc := (mem_componentFilter_iff c v₀).mpr ⟨hv₀S, hv₀c⟩
  have hsub : Bc ⊆ S := @Finset.filter_subset _ P (Classical.decPred P) S
  have hclosed : ∀ v ∈ Bc, ∀ w ∈ S, (latticeGraph L).Adj v w → w ∈ Bc := by
    intro v hvB w hwS hadj
    obtain ⟨hvS, hvc⟩ := (mem_componentFilter_iff c v).mp hvB
    have hadjS : ((latticeGraph L).induce (S : Set (Vertex L))).Adj ⟨v, hvS⟩ ⟨w, hwS⟩ := hadj
    exact (mem_componentFilter_iff c w).mpr ⟨hwS, c.mem_supp_of_adj_mem_supp hvc hadjS⟩
  refine ⟨⟨v₀, hv₀B⟩, hsub,
    { preconnected := fun ⟨u, huB⟩ ⟨w, hwB⟩ ↦ ?_, nonempty := ⟨⟨v₀, hv₀B⟩⟩ }, hclosed⟩
  obtain ⟨huS, huc⟩ := (mem_componentFilter_iff c u).mp huB
  obtain ⟨hwS, hwc⟩ := (mem_componentFilter_iff c w).mp hwB
  obtain ⟨p⟩ := c.reachable_of_mem_supp huc hwc
  obtain ⟨_, ⟨wp⟩⟩ := walk_induce_of_subset (G := latticeGraph L) (T := (S : Set (Vertex L)))
    (S := (Bc : Set (Vertex L))) (fun x hx y hy hadj ↦ hclosed x hx y hy hadj) p huB
  exact ⟨wp⟩
/-- `connectedComponentsOf S` partitions $S$ into pairwise disjoint subsets whose union is $S$. -/
theorem biUnion_and_pairwiseDisjoint_connectedComponentsOf {L : ℕ} (S : Finset (Vertex L)) :
    (connectedComponentsOf S).biUnion id = S ∧
      (connectedComponentsOf S : Set (Finset (Vertex L))).PairwiseDisjoint id := by
  refine ⟨Finset.ext fun v ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
  · rw [Finset.mem_biUnion]
    refine ⟨fun ⟨B, hB, hvB⟩ ↦ (mem_connectedComponentsOf_props hB).2.1 hvB, fun hvS ↦ ?_⟩
    let c := ((latticeGraph L).induce (S : Set (Vertex L))).connectedComponentMk ⟨v, hvS⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c),
      (mem_componentFilter_iff c v).mpr ⟨hvS, rfl⟩⟩
  · rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    obtain ⟨_, hc₁⟩ := (mem_componentFilter_iff c₁ v).mp hv₁
    obtain ⟨_, hc₂⟩ := (mem_componentFilter_iff c₂ v).mp hv₂
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hc₁ hc₂
    have heq : c₁ = c₂ := hc₁.symm.trans hc₂
    subst heq; exact hne rfl
/-- `connectedComponentsOf S` is nonempty if and only if $S$ is nonempty. -/
theorem nonempty_connectedComponentsOf_iff {L : ℕ} {S : Finset (Vertex L)} :
    (connectedComponentsOf S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨v, hvB⟩ := (mem_connectedComponentsOf_props hB).1
    exact ⟨v, (mem_connectedComponentsOf_props hB).2.1 hvB⟩
  · rintro ⟨v, hvS⟩
    let c := ((latticeGraph L).induce (S : Set (Vertex L))).connectedComponentMk ⟨v, hvS⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
/-- `connectedComponentsOf ∅` is empty. -/
@[simp, grind =] theorem connectedComponentsOf_empty (L : ℕ) :
    connectedComponentsOf (∅ : Finset (Vertex L)) = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, nonempty_connectedComponentsOf_iff]; simp
/-- If $S$ induces a connected subgraph of `latticeGraph L`, then `connectedComponentsOf S = {S}`.
-/
theorem connectedComponentsOf_eq_singleton_of_connected {L : ℕ} {S : Finset (Vertex L)}
    (hS : ((latticeGraph L).induce (S : Set (Vertex L))).Connected) :
    connectedComponentsOf S = {S} := by
  obtain ⟨⟨v₀, hv₀S⟩⟩ := hS.nonempty
  ext B; rw [Finset.mem_singleton]; constructor
  · intro hB
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨⟨u₀, hu₀S⟩, hu₀c⟩ := c.nonempty_supp
    ext v
    refine ⟨fun hv ↦ ((mem_componentFilter_iff c v).mp hv).1, fun hvS ↦ ?_⟩
    rw [mem_componentFilter_iff]
    refine ⟨hvS, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₀c ⊢
    rw [← hu₀c, SimpleGraph.ConnectedComponent.eq]
    exact hS.preconnected ⟨v, hvS⟩ ⟨u₀, hu₀S⟩
  · intro hBS; rw [hBS]
    let c₀ := ((latticeGraph L).induce (S : Set (Vertex L))).connectedComponentMk ⟨v₀, hv₀S⟩
    refine Finset.mem_image.mpr ⟨c₀, Finset.mem_univ c₀, ?_⟩
    ext v
    refine ⟨fun hv ↦ ((mem_componentFilter_iff c₀ v).mp hv).1, fun hvS ↦ ?_⟩
    rw [mem_componentFilter_iff]
    exact ⟨hvS, SimpleGraph.ConnectedComponent.eq.mpr (hS.preconnected ⟨v, hvS⟩ ⟨v₀, hv₀S⟩)⟩
/-- Subset $A' = \{v \in A \mid \eta^A(v) = 3\}$ of vertices in $A$ remaining critical after the
first wave. -/
noncomputable def remainingCritical {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    Finset (Vertex L) :=
  A.filter fun v ↦ postWaveSandpile η A v = 3
/-- Membership characterization of `remainingCritical`. -/
@[simp, grind =] lemma mem_remainingCritical_iff {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    {v : Vertex L} :
    v ∈ remainingCritical η A ↔ v ∈ A ∧ postWaveSandpile η A v = 3 :=
  Finset.mem_filter
/-- Connected components $A_1, \ldots, A_\ell$ of `remainingCritical η A`. -/
noncomputable def nextGenerators {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    Finset (Finset (Vertex L)) :=
  connectedComponentsOf (remainingCritical η A)
/-- Definitional unfolding of `nextGenerators`. -/
lemma nextGenerators_def {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    nextGenerators η A = connectedComponentsOf (remainingCritical η A) := rfl
/-- `nextGenerators η A` is nonempty iff `remainingCritical η A` is nonempty. -/
theorem nonempty_nextGenerators_iff {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)} :
    (nextGenerators η A).Nonempty ↔ (remainingCritical η A).Nonempty :=
  nonempty_connectedComponentsOf_iff
/-- For a stable sandpile $\eta$ and generator $A$, every vertex $w \notin A$ satisfies
$0 \le \eta^A(w) \le 3$, and every vertex $v \in A$ satisfies $\eta^A(v) \le 3$. -/
theorem postWaveSandpile_bounds {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    (∀ w, w ∉ A → 0 ≤ postWaveSandpile η A w ∧ postWaveSandpile η A w ≤ 3) ∧
      ∀ v ∈ A, postWaveSandpile η A v ≤ 3 := by
  obtain ⟨v₀, hv₀A⟩ := hA.nonempty
  have hv₀3 : η v₀ = 3 := hA.2.1 v₀ hv₀A
  have hle : ∀ z, z ≠ v₀ → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  have hop := firstWaveOp_eq_addGrain_postWaveSandpile hη hA hv₀A
  refine ⟨fun w hwA ↦ ?_, fun v hvA ↦ ?_⟩
  · have hwv₀ : w ≠ v₀ := fun h ↦ hwA (h ▸ hv₀A)
    have heq_w : firstWaveOp η v₀ w = postWaveSandpile η A w := by
      rw [hop, addGrain_apply]; simp [hwv₀]
    rw [← heq_w]
    exact ⟨firstWaveOp_nonneg hη hv₀3 w, firstWaveOp_le_three_of_ne hv₀3 hle hwv₀⟩
  · by_cases hvv₀ : v = v₀
    · subst hvv₀
      have h4 := firstWaveOp_self_le_four hv₀3 hle
      rw [hop, addGrain_apply] at h4; simp only [↓reduceIte] at h4; omega
    · have hop_v := firstWaveOp_eq_addGrain_postWaveSandpile hη hA hvA
      have hv3 : η v = 3 := hA.2.1 v hvA
      have hle_v : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
      have h4 := firstWaveOp_self_le_four hv3 hle_v
      rw [hop_v, addGrain_apply] at h4; simp only [↓reduceIte] at h4; omega
/-- Whenever $|A| \ge 2$ for a generator $A$ in a stable sandpile $\eta$, the post-wave sandpile
$\eta^A$ is itself stable ($\eta^A \in \Omega$). -/
theorem isStable_postWaveSandpile_of_two_le_card {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) (hcard : 2 ≤ A.card) :
    IsStable (postWaveSandpile η A) := by
  have hb := postWaveSandpile_bounds hη hA
  rw [isStable_iff]; intro w
  by_cases hwA : w ∈ A
  · obtain ⟨u, huA, huw⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) w
    have hop_u := firstWaveOp_eq_addGrain_postWaveSandpile hη hA huA
    have h0 : 0 ≤ postWaveSandpile η A w := by
      have hnn := firstWaveOp_nonneg hη (hA.2.1 u huA) w
      rw [hop_u, addGrain_apply] at hnn
      simp only [Ne.symm huw, ↓reduceIte] at hnn; omega
    exact ⟨h0, by have := hb.2 w hwA; omega⟩
  · exact ⟨(hb.1 w hwA).1, by have := (hb.1 w hwA).2; omega⟩
/-- Whenever `remainingCritical η A` is nonempty for a generator $A$ in a stable sandpile $\eta$,
$|A| \ge 2$ and $\eta^A$ is stable. -/
theorem isStable_postWaveSandpile_of_remainingCritical_nonempty {L : ℕ} {η : Sandpile L}
    (hη : IsStable η) {A : Finset (Vertex L)} (hA : IsGenerator η A)
    (hne : (remainingCritical η A).Nonempty) :
    2 ≤ A.card ∧ IsStable (postWaveSandpile η A) := by
  have h2 : 2 ≤ A.card := by
    obtain ⟨v, hv_rem⟩ := hne
    obtain ⟨hvA, hv_post⟩ := mem_remainingCritical_iff.mp hv_rem
    by_contra hlt
    have hcard1 : A.card = 1 := by have := Finset.card_pos.mpr ⟨v, hvA⟩; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
    have hvu : v = u := Finset.mem_singleton.mp (by rwa [← hu_eq])
    subst hvu
    have hv3 : η v = 3 := hA.2.1 v hvA
    have hle : ∀ z, z ≠ v → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
    have hwave_sing : IsWaveSeq η v [v] := by
      refine ⟨[], rfl, ?_, trivial, fun w hwv ↦ ?_⟩
      · rw [isLegalTopple_iff, addGrain_apply]; simp [hv3]
      · rw [toppleSeq_cons, toppleSeq_nil, topple_apply, addGrain_apply, topplingMatrix_apply]
        simp only [hwv, Ne.symm hwv, ↓reduceIte]
        by_cases hadj : (latticeGraph L).Adj v w
        · have hw_ne3 : η w ≠ 3 := by
            intro h3
            have hwA : w ∈ A := hA.2.2 v hvA w hadj h3
            rw [hu_eq, Finset.mem_singleton] at hwA; exact hwv hwA
          have := (isStable_iff.mp hη w).2; simp only [hadj, ↓reduceIte]; omega
        · have := hle w hwv; simp only [hadj, ↓reduceIte]; omega
    have hgw : generatorWave η A = {v} := by
      rw [generatorWave_eq_firstWave hη hA hvA, firstWave_eq_toFinset hv3 hle hwave_sing]; simp
    have hpost := postWaveSandpile_apply η A v
    have hempty : (latticeGraph L).neighborFinset v ∩ {v} = ∅ := by
      ext z; simp [SimpleGraph.mem_neighborFinset]
    rw [hgw, hempty, Finset.card_empty, hv3] at hpost; simp at hpost; omega
  exact ⟨h2, isStable_postWaveSandpile_of_two_le_card hη hA h2⟩
/-- Every connected component $B \in \mathrm{nextGenerators}\,\eta\,A$ is a generator in the
post-wave sandpile $\eta^A$. -/
theorem isGenerator_of_mem_nextGenerators {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A B : Finset (Vertex L)} (hA : IsGenerator η A) (hB : B ∈ nextGenerators η A) :
    IsGenerator (postWaveSandpile η A) B := by
  obtain ⟨_, hBsub, hBconn, hBclosed⟩ := mem_connectedComponentsOf_props hB
  refine ⟨hBconn, fun v hvB ↦ (mem_remainingCritical_iff.mp (hBsub hvB)).2, ?_⟩
  intro v hvB u hadj hu_post3
  obtain ⟨hvA, hv_post3⟩ := mem_remainingCritical_iff.mp (hBsub hvB)
  have hv_gw : v ∈ generatorWave η A := by
    rw [generatorWave_eq_firstWave hη hA hvA]; exact subset_firstWave_of_isGenerator hη hA hvA hvA
  have hv_app := postWaveSandpile_apply η A v
  rw [hv_post3, hA.2.1 v hvA, ite_eq_left_iff.mpr fun h ↦ False.elim (h hv_gw)] at hv_app
  have hnb_card : ((latticeGraph L).neighborFinset v ∩ generatorWave η A).card = 4 := by omega
  have hnb_eq : (latticeGraph L).neighborFinset v ∩ generatorWave η A =
      (latticeGraph L).neighborFinset v :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
      have := latticeGraph_degree_le_four v; rw [SimpleGraph.degree] at this; omega)
  have hu_nb : u ∈ (latticeGraph L).neighborFinset v :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
  have hu_gw : u ∈ generatorWave η A := (Finset.mem_inter.mp (hnb_eq.symm ▸ hu_nb)).2
  have huA : u ∈ A := by
    by_contra hu_notA
    have hu_ne3 : η u ≠ 3 := fun h3 ↦ hu_notA (hA.2.2 v hvA u hadj h3)
    have hu_le2 : η u ≤ 2 := by have := (isStable_iff.mp hη u).2; omega
    have hu_app := postWaveSandpile_apply η A u
    have hcard_le : ((latticeGraph L).neighborFinset u ∩ generatorWave η A).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (latticeGraph_degree_le_four u)
    rw [hu_post3, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu_gw)] at hu_app; omega
  exact hBclosed v hvB u (mem_remainingCritical_iff.mpr ⟨huA, hu_post3⟩) hadj
/-- Exact per-vertex avalanche and toppling-count recursion across the first wave of generator $A$:
if $v \in A \setminus A'$ ($\eta^A(v) < 3$), the avalanche stops after a single wave of size
$w_A(\eta)$; if $v \in A'$ ($\eta^A(v) = 3$), the remaining waves coincide with those from $\eta^A$
at $v$. -/
theorem avalancheSize_and_topplingCount_of_mem_generator {L : ℕ} {η : Sandpile L}
    (hη : IsStable η) {A : Finset (Vertex L)} (hA : IsGenerator η A) {v : Vertex L}
    (hv : v ∈ A) :
    (v ∉ remainingCritical η A →
      avalancheSize η v = generatorWaveSize η A ∧ topplingCount η v v = 1) ∧
    (v ∈ remainingCritical η A →
      avalancheSize η v = generatorWaveSize η A + avalancheSize (postWaveSandpile η A) v ∧
      topplingCount η v v = 1 + topplingCount (postWaveSandpile η A) v v ∧
      ∀ w, topplingCount η v w =
        (if w ∈ generatorWave η A then 1 else 0) + topplingCount (postWaveSandpile η A) v w) := by
  have hv3 : η v = 3 := hA.2.1 v hv
  have hop := firstWaveOp_eq_addGrain_postWaveSandpile hη hA hv
  have hpost_le3 := (postWaveSandpile_bounds hη hA).2 v hv
  refine ⟨fun hv_not ↦ ?_, fun hv_rem ↦ ?_⟩
  · have hv_ne3 : postWaveSandpile η A v ≠ 3 := fun h3 ↦
      hv_not (mem_remainingCritical_iff.mpr ⟨hv, h3⟩)
    have hfw_le3 : firstWaveOp η v v ≤ 3 := by
      rw [hop, addGrain_apply]; simp only [↓reduceIte]; omega
    obtain ⟨_, _, _, htc, hav⟩ := isStable_and_relax_eq_of_firstWaveOp_le_three hη hv3 hfw_le3
    rw [generatorWaveSize_eq_firstWaveSize hη hA hv]; exact ⟨hav, htc⟩
  · have hv_eq3 : postWaveSandpile η A v = 3 := (mem_remainingCritical_iff.mp hv_rem).2
    have hfw_eq4 : firstWaveOp η v v = 4 := by rw [hop, addGrain_apply]; simp [hv_eq3]
    have hbase_eq : nextWaveBase η v = postWaveSandpile η A := by
      ext w; rw [nextWaveBase_apply, hop, addGrain_apply]
      split_ifs with hwv
      · subst hwv; exact hv_eq3.symm
      · rfl
    obtain ⟨_, _, _, hcnt, htc, hav⟩ := nextWaveBase_spec hη hv3 hfw_eq4
    rw [hbase_eq, ← generatorWaveSize_eq_firstWaveSize hη hA hv] at hav
    rw [hbase_eq] at htc hcnt
    exact ⟨hav, htc, fun w ↦ by simpa [generatorWave_eq_firstWave hη hA hv] using hcnt w⟩

/-! ### Conditional Expected Avalanche Size Recursion and Generator Depth -/

/-- Every generator $A$ in a stable sandpile $\eta$ satisfies $\mathbb{E}[X(\eta) \mid Y \in A] \ge
1$. -/
theorem one_le_condExpAvalancheSize_of_isGenerator {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    1 ≤ condExpAvalancheSize η A := by
  obtain ⟨v₀, hv₀A⟩ := hA.nonempty
  have hle : ∀ z, z ≠ v₀ → η z ≤ 3 := fun z _ ↦ by have := (isStable_iff.mp hη z).2; omega
  have hgw_pos : 1 ≤ generatorWaveSize η A := by
    rw [generatorWaveSize_eq_firstWaveSize hη hA hv₀A]; exact firstWaveSize_pos (hA.2.1 v₀ hv₀A) hle
  have hav_ge : ∀ v ∈ A, (1 : ℝ) ≤ (avalancheSize η v : ℝ) := fun v hvA ↦ by
    have hrec := avalancheSize_and_topplingCount_of_mem_generator hη hA hvA
    by_cases hv_rem : v ∈ remainingCritical η A
    · have := (hrec.2 hv_rem).1; exact_mod_cast (by omega : 1 ≤ avalancheSize η v)
    · have := (hrec.1 hv_rem).1; exact_mod_cast (by omega : 1 ≤ avalancheSize η v)
  rw [condExpAvalancheSize_eq_sum_div η hA.nonempty]
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.nonempty.card_pos
  rw [le_div_iff₀ hcard_pos, one_mul]
  calc (A.card : ℝ) = ∑ _v ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ A, (avalancheSize η v : ℝ) := Finset.sum_le_sum hav_ge
/-- Every generator $A$ in a stable sandpile $\eta$ has strictly positive conditional expected
avalanche size $\mathbb{E}[X(\eta) \mid Y \in A] > 0$. -/
theorem condExpAvalancheSize_pos_of_isGenerator {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    0 < condExpAvalancheSize η A :=
  lt_of_lt_of_le zero_lt_one (one_le_condExpAvalancheSize_of_isGenerator hη hA)
/-- For every child generator $B \in \mathrm{nextGenerators}\,\eta\,A$ of a generator $A$ in a
stable sandpile $\eta$,
$\mathbb{E}[X(\eta) \mid Y \in B] = w_A(\eta) + \mathbb{E}[X(\eta^A) \mid Y \in B]$. -/
theorem condExpAvalancheSize_mem_nextGenerators {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A B : Finset (Vertex L)} (hA : IsGenerator η A) (hB : B ∈ nextGenerators η A) :
    condExpAvalancheSize η B =
      (generatorWaveSize η A : ℝ) + condExpAvalancheSize (postWaveSandpile η A) B := by
  obtain ⟨hBne, hBsub, _, _⟩ := mem_connectedComponentsOf_props hB
  rw [condExpAvalancheSize_eq_sum_div η hBne,
    condExpAvalancheSize_eq_sum_div (postWaveSandpile η A) hBne]
  have hsum : (∑ v ∈ B, (avalancheSize η v : ℝ)) =
      ∑ v ∈ B, ((generatorWaveSize η A : ℝ) + (avalancheSize (postWaveSandpile η A) v : ℝ)) := by
    refine Finset.sum_congr rfl fun v hvB ↦ ?_
    have hv_rem := hBsub hvB
    have hvA := (mem_remainingCritical_iff.mp hv_rem).1
    exact_mod_cast ((avalancheSize_and_topplingCount_of_mem_generator hη hA hvA).2 hv_rem).1
  have hB_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBne.card_pos.ne'
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hB_ne]
/-- Unconditional additive sum decomposition of $\mathbb{E}[X(\eta) \mid Y \in A]$ across the first
wave $w_A(\eta)$ and child generators $B \in \mathrm{nextGenerators}\,\eta\,A$. -/
theorem condExpAvalancheSize_generator_eq_add_sum {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    condExpAvalancheSize η A =
      (generatorWaveSize η A : ℝ) +
        ∑ B ∈ nextGenerators η A,
          ((B.card : ℝ) / (A.card : ℝ)) * condExpAvalancheSize (postWaveSandpile η A) B := by
  rw [condExpAvalancheSize_eq_sum_div η hA.nonempty]
  have hterm : ∀ v ∈ A, (avalancheSize η v : ℝ) = (generatorWaveSize η A : ℝ) +
      if postWaveSandpile η A v = 3 then (avalancheSize (postWaveSandpile η A) v : ℝ) else 0 :=
    fun v hvA ↦ by
      have hrec := avalancheSize_and_topplingCount_of_mem_generator hη hA hvA
      by_cases hp : postWaveSandpile η A v = 3
      · simp only [hp, ↓reduceIte]
        exact_mod_cast (hrec.2 (mem_remainingCritical_iff.mpr ⟨hvA, hp⟩)).1
      · simp only [hp, ↓reduceIte, add_zero]
        exact_mod_cast (hrec.1 fun h ↦ hp (mem_remainingCritical_iff.mp h).2).1
  obtain ⟨hbiU, hdisj⟩ := biUnion_and_pairwiseDisjoint_connectedComponentsOf (remainingCritical η A)
  have hrem_sum : (∑ v ∈ remainingCritical η A, (avalancheSize (postWaveSandpile η A) v : ℝ)) =
      ∑ B ∈ nextGenerators η A,
        (B.card : ℝ) * condExpAvalancheSize (postWaveSandpile η A) B := by
    rw [← hbiU, Finset.sum_biUnion hdisj, ← nextGenerators_def]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hBne := (mem_connectedComponentsOf_props hB).1
    have hB_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBne.card_pos.ne'
    rw [condExpAvalancheSize_eq_sum_div (postWaveSandpile η A) hBne, mul_div_cancel₀ _ hB_ne]; rfl
  have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.nonempty.card_pos.ne'
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_filter, ← remainingCritical, hrem_sum, add_div, mul_div_cancel_left₀ _ hA_ne,
    Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun B _ ↦ by ring
/-- Recursive formula for the conditional expected avalanche size $\mathbb{E}[X(\eta) \mid Y \in A]$
of a generator $A$ in a stable sandpile $\eta \in \Omega$ across the post-wave sandpile $\eta^A$
and child generators $A_1, \ldots, A_\ell$. -/
theorem condExpAvalancheSize_generator_rec {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    condExpAvalancheSize η A =
      if (remainingCritical η A).Nonempty then
        (generatorWaveSize η A : ℝ) +
          ∑ B ∈ nextGenerators η A,
            ((B.card : ℝ) / (A.card : ℝ)) * condExpAvalancheSize (postWaveSandpile η A) B
      else
        (generatorWaveSize η A : ℝ) := by
  rw [condExpAvalancheSize_generator_eq_add_sum hη hA]
  split_ifs with hne
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [nextGenerators_def, hne]
private lemma sup_topplingCount_lt_of_mem_nextGenerators {L : ℕ} {η : Sandpile L}
    (hη : IsStable η) {A B : Finset (Vertex L)} (hA : IsGenerator η A)
    (hB : B ∈ nextGenerators η A) :
    (B.sup fun v ↦ topplingCount (postWaveSandpile η A) v v) <
      A.sup fun v ↦ topplingCount η v v := by
  obtain ⟨⟨v₀, hv₀B⟩, hBsub, _, _⟩ := mem_connectedComponentsOf_props hB
  have hv₀_rem := hBsub hv₀B
  have hv₀A := (mem_remainingCritical_iff.mp hv₀_rem).1
  have htc₀ := ((avalancheSize_and_topplingCount_of_mem_generator hη hA hv₀A).2 hv₀_rem).2.1
  have hle₀ : topplingCount η v₀ v₀ ≤ A.sup fun v ↦ topplingCount η v v :=
    Finset.le_sup (f := fun v ↦ topplingCount η v v) hv₀A
  have hpos : (⊥ : ℕ) < A.sup fun v ↦ topplingCount η v v := by change 0 < _; omega
  refine (Finset.sup_lt_iff hpos).mpr fun v hvB ↦ ?_
  have hv_rem := hBsub hvB
  have hvA := (mem_remainingCritical_iff.mp hv_rem).1
  have htc := ((avalancheSize_and_topplingCount_of_mem_generator hη hA hvA).2 hv_rem).2.1
  have hle : topplingCount η v v ≤ A.sup fun u ↦ topplingCount η u u :=
    Finset.le_sup (f := fun u ↦ topplingCount η u u) hvA
  omega
/-- Recursive depth $\rho(\eta, A)$ of a generator $A$ in a stable sandpile $\eta \in \Omega$:
$1 + \max_{B \in \mathrm{nextGenerators}\,\eta\,A} \rho(\eta^A, B)$ when
$\{v \in A \mid \eta^A(v) = 3\} \ne \emptyset$, and $1$ otherwise (defaulting to $1$ outside stable
generator inputs). -/
noncomputable def generatorDepth {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) : ℕ :=
  @dite _ (IsStable η ∧ IsGenerator η A ∧ (remainingCritical η A).Nonempty)
    (Classical.propDecidable _)
    (fun h ↦ 1 + ((nextGenerators η A).attach.image
      fun B ↦ generatorDepth (postWaveSandpile η A) B.1).max'
      ((nonempty_nextGenerators_iff.mpr h.2.2).attach.image _))
    (fun _ ↦ 1)
termination_by A.sup fun v ↦ topplingCount η v v
decreasing_by
  exact sup_topplingCount_lt_of_mem_nextGenerators h.1 h.2.1 B.2
private lemma attach_image_eq_image {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    (s.attach.image fun x ↦ f x.1) = s.image f := by ext y; simp
private lemma max'_congr_eq {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} (h : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : s₁.max' h₁ = s₂.max' h₂ := by subst h; rfl
/-- When $\{v \in A \mid \eta^A(v) = 3\}$ is nonempty for a generator $A$ in a stable sandpile
$\eta$, $\rho(\eta, A) = 1 + \max_{B \in \mathrm{nextGenerators}\,\eta\,A} \rho(\eta^A, B)$. -/
theorem generatorDepth_of_remainingCritical_nonempty {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) (hne : (remainingCritical η A).Nonempty) :
    generatorDepth η A =
      1 + ((nextGenerators η A).image (generatorDepth (postWaveSandpile η A))).max'
        ((nonempty_nextGenerators_iff.mpr hne).image _) := by
  have hc : IsStable η ∧ IsGenerator η A ∧ (remainingCritical η A).Nonempty := ⟨hη, hA, hne⟩
  rw [generatorDepth]; split_ifs; congr 1
  exact max'_congr_eq
    (attach_image_eq_image (nextGenerators η A) (generatorDepth (postWaveSandpile η A))) _ _
/-- Defining recursion for the depth $\rho(\eta, A)$ of a generator $A$ in a stable sandpile
$\eta \in \Omega$. -/
theorem generatorDepth_eq {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    generatorDepth η A =
      if hne : (remainingCritical η A).Nonempty then
        1 + ((nextGenerators η A).image (generatorDepth (postWaveSandpile η A))).max'
          ((nonempty_nextGenerators_iff.mpr hne).image _)
      else 1 := by
  split_ifs with hne
  · exact generatorDepth_of_remainingCritical_nonempty hη hA hne
  · have hnc : ¬ (IsStable η ∧ IsGenerator η A ∧ (remainingCritical η A).Nonempty) :=
      fun hc ↦ hne hc.2.2
    rw [generatorDepth]; simp [hnc]
/-- Generator depth $\rho(\eta, A)$ is always at least $1$. -/
theorem one_le_generatorDepth {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    1 ≤ generatorDepth η A := by
  rw [generatorDepth]; split_ifs <;> omega
/-- For any generator $A$ in a stable sandpile $\eta \in \Omega$, the depth $\rho(\eta, A)$ equals
the maximum single-vertex self-toppling count $\max_{v \in A} n(v, v; \eta)$. -/
theorem generatorDepth_eq_max_topplingCount {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    generatorDepth η A =
      (A.image fun v ↦ topplingCount η v v).max' (hA.nonempty.image _) := by
  suffices ∀ k : ℕ, ∀ (ξ : Sandpile L) (C : Finset (Vertex L)),
      (C.sup fun v ↦ topplingCount ξ v v) ≤ k →
      ∀ (hξ : IsStable ξ) (hC : IsGenerator ξ C),
      generatorDepth ξ C = (C.image fun v ↦ topplingCount ξ v v).max' (hC.nonempty.image _) from
    this (A.sup fun v ↦ topplingCount η v v) η A le_rfl hη hA
  intro k; induction k with
  | zero =>
    intro ξ C hk hξ hC
    obtain ⟨v₀, hv₀C⟩ := hC.nonempty
    have hrec := avalancheSize_and_topplingCount_of_mem_generator hξ hC hv₀C
    have hle : topplingCount ξ v₀ v₀ ≤ C.sup fun v ↦ topplingCount ξ v v :=
      Finset.le_sup (f := fun v ↦ topplingCount ξ v v) hv₀C
    by_cases hv₀_rem : v₀ ∈ remainingCritical ξ C
    · have := (hrec.2 hv₀_rem).2.1; omega
    · have := (hrec.1 hv₀_rem).2; omega
  | succ k ih =>
    intro ξ C hk hξ hC
    rw [generatorDepth_eq hξ hC]
    split_ifs with hne
    · have hstab' : IsStable (postWaveSandpile ξ C) :=
        (isStable_postWaveSandpile_of_remainingCritical_nonempty hξ hC hne).2
      apply le_antisymm
      · have hmem_max := Finset.max'_mem
          ((nextGenerators ξ C).image (generatorDepth (postWaveSandpile ξ C)))
          ((nonempty_nextGenerators_iff.mpr hne).image _)
        obtain ⟨B, hB, hB_eq⟩ := Finset.mem_image.mp hmem_max
        have hBgen := isGenerator_of_mem_nextGenerators hξ hC hB
        have hlt := sup_topplingCount_lt_of_mem_nextGenerators hξ hC hB
        have hih := ih (postWaveSandpile ξ C) B (by omega) hstab' hBgen
        have hmem_v := Finset.max'_mem
          (B.image fun v ↦ topplingCount (postWaveSandpile ξ C) v v) (hBgen.nonempty.image _)
        obtain ⟨v, hvB, hv_eq⟩ := Finset.mem_image.mp hmem_v
        have hv_rem := (mem_connectedComponentsOf_props hB).2.1 hvB
        have hvC := (mem_remainingCritical_iff.mp hv_rem).1
        have htc := ((avalancheSize_and_topplingCount_of_mem_generator hξ hC hvC).2 hv_rem).2.1
        have hle_max := Finset.le_max' (C.image fun u ↦ topplingCount ξ u u)
          (topplingCount ξ v v) (Finset.mem_image_of_mem (fun u ↦ topplingCount ξ u u) hvC)
        omega
      · refine Finset.max'_le _ _ _ fun m hm ↦ ?_
        obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hm
        by_cases hv_rem : v ∈ remainingCritical ξ C
        · obtain ⟨hbiU, _⟩ :=
            biUnion_and_pairwiseDisjoint_connectedComponentsOf (remainingCritical ξ C)
          have hv_biU : v ∈ (nextGenerators ξ C).biUnion id := by rwa [nextGenerators_def, hbiU]
          obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hv_biU
          dsimp only [id_eq] at hvB
          have hBgen := isGenerator_of_mem_nextGenerators hξ hC hB
          have hlt := sup_topplingCount_lt_of_mem_nextGenerators hξ hC hB
          have hih := ih (postWaveSandpile ξ C) B (by omega) hstab' hBgen
          have htc := ((avalancheSize_and_topplingCount_of_mem_generator hξ hC hvC).2 hv_rem).2.1
          have hv_le_B : topplingCount (postWaveSandpile ξ C) v v ≤
              generatorDepth (postWaveSandpile ξ C) B := by
            rw [hih]
            exact Finset.le_max' (B.image fun u ↦ topplingCount (postWaveSandpile ξ C) u u)
              (topplingCount (postWaveSandpile ξ C) v v)
              (Finset.mem_image_of_mem (fun u ↦ topplingCount (postWaveSandpile ξ C) u u) hvB)
          have hB_le_max := Finset.le_max'
            ((nextGenerators ξ C).image (generatorDepth (postWaveSandpile ξ C)))
            (generatorDepth (postWaveSandpile ξ C) B)
            (Finset.mem_image_of_mem (generatorDepth (postWaveSandpile ξ C)) hB)
          omega
        · have htc := ((avalancheSize_and_topplingCount_of_mem_generator hξ hC hvC).1 hv_rem).2
          omega
    · symm
      refine le_antisymm (Finset.max'_le _ _ _ fun m hm ↦ ?_) ?_
      · obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hm
        have hv_not : v ∉ remainingCritical ξ C := fun hr ↦ hne ⟨v, hr⟩
        have htc := ((avalancheSize_and_topplingCount_of_mem_generator hξ hC hvC).1 hv_not).2
        omega
      · obtain ⟨v₀, hv₀C⟩ := hC.nonempty
        have hv₀_not : v₀ ∉ remainingCritical ξ C := fun hr ↦ hne ⟨v₀, hr⟩
        have htc := ((avalancheSize_and_topplingCount_of_mem_generator hξ hC hv₀C).1 hv₀_not).2
        have hle := Finset.le_max' (C.image fun v ↦ topplingCount ξ v v) (topplingCount ξ v₀ v₀)
          (Finset.mem_image_of_mem (fun v ↦ topplingCount ξ v v) hv₀C)
        omega
/-- During the relaxation triggered at any vertex $u$ of a generator $A$ in a stable sandpile
$\eta \in \Omega$, every vertex $w \in V$ topples at most $\rho(\eta, A)$ times. -/
theorem topplingCount_le_generatorDepth {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) {u : Vertex L} (hu : u ∈ A) (w : Vertex L) :
    topplingCount η u w ≤ generatorDepth η A := by
  rw [generatorDepth_eq_max_topplingCount hη hA]
  exact (topplingCount_le_self hη u w).trans
    (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun v ↦ topplingCount η v v) hu))
/-- Some vertex $v \in A$ attains `topplingCount η v v = generatorDepth η A` for every generator $A$
in a stable sandpile $\eta \in \Omega$. -/
theorem exists_topplingCount_eq_generatorDepth {L : ℕ} {η : Sandpile L} (hη : IsStable η)
    {A : Finset (Vertex L)} (hA : IsGenerator η A) :
    ∃ v ∈ A, topplingCount η v v = generatorDepth η A := by
  rw [generatorDepth_eq_max_topplingCount hη hA]
  exact Finset.mem_image.mp
    (Finset.max'_mem (A.image fun v ↦ topplingCount η v v) (hA.nonempty.image _))

end Papers.arxiv_2603_24459
