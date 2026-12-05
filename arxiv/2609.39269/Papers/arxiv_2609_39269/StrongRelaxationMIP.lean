module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.RelaxationNetwork
public import Papers.arxiv_2609_39269.BasicCharacterisations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Stronger R-SND Relaxation and Commodity-Specific Time-Expanded IP

This module formalizes the stronger R-SND relaxation from `sections/variants.tex:54-66` and its
commodity-specific time-expanded network $D_{\mathcal{T}, k}$ and integer programming formulation
from `sections/relaxation-mip.tex:62-80`, all under standard Lean axioms.

## Main declarations

- `restrictedInterval`, `restrictedFinset`, `availableFor_iff_restrictedFinset_nonempty`:
  restricted dispatch intervals $J_k(a, [l, r)) = [l, r) \cap I_k(a)$ and finset API.
- `SNDSolution.IsStrongRepresentableWith`, `SNDSolution.IsStrongRepresentable`,
  `SNDSolution.restrictedInterval_link_iff_min_le_max`:
  stronger R-SND representability and equivalence with the $\min/\max$ linking inequality.
- `SNDSolution.IsStrongRepresentable.isRepresentable`,
  `SNDSolution.IsImplementable.isStrongRepresentable`,
  `SNDSolution.isStrongRepresentable_full_iff`:
  stronger R-SND implies R-SND, relaxes SND, and is tight for the full discretisation.
- `strongHeadTime`, `strongNodeTimes`, `strongTailTime`,
  `strongHeadTime_le_strongTailTime_iff`, `StrongHoldingArc`, `StrongTENArc`, `strongOHat`,
  `strongDHat`:
  commodity-specific time-expanded networks $D_{\mathcal{T}, k}$ and their linking equivalence.
- `StrongRSNDIPFeasible`, `StrongRSNDIPSimplePath`, `strongRSNDIPObj`,
  `SNDSolution.IsStrongRepresentableWith.exists_strongRSNDIPFeasible_of_merged`,
  `SNDSolution.IsStrongRepresentableWith.exists_strongRSNDIPFeasible`,
  `StrongRSNDIPFeasible.exists_strongRepresentable_solution`:
  the stronger R-SND integer program and its bidirectional equivalence with stronger R-SND.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

private lemma eq_start_or_exists_in_arc {V : Type u} {D : Digraph V} {a b v : V}
    (p : ArrowWalk D.AdjHom a b) (hv : v ∈ p.vertices) :
    v = a ∨ ∃ u : V, (u, v) ∈ walkArcPairs p := by
  let : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hv
    exact Or.inl hv
  | cons q e ih =>
    rename_i t x
    change v ∈ (ArrowWalk.cons q e).vertices at hv
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    rcases hv with hq | rfl
    · rcases ih hq with rfl | ⟨u, hu⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, by
          change (u, v) ∈ walkArcPairs (ArrowWalk.cons q e)
          rw [walkArcPairs_cons, List.mem_append]; exact Or.inl hu⟩
    · exact Or.inr ⟨t, by
        change (t, v) ∈ walkArcPairs (ArrowWalk.cons q e)
        rw [walkArcPairs_cons, List.mem_append, List.mem_singleton]; exact Or.inr rfl⟩

section StrongerRSND

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-! ### Part 1: Restricted Dispatch Intervals $J_k(a, [l, r))$ -/

/-- Restricted dispatch interval $J_k(uv, [l, r)) = [l, r) \cap I_k(uv)$
(`sections/variants.tex:56`, `sections/relaxation-mip.tex:62`). -/
def restrictedInterval (I : SNDInstance V K) (k : K) (a b : V) (l r : ℕ) : Set ℕ :=
  {t : ℕ | l ≤ t ∧ t < r ∧ t ∈ I.dispatchInterval k a b}

@[simp]
lemma mem_restrictedInterval_iff (I : SNDInstance V K) (k : K) (a b : V) (l r t : ℕ) :
    t ∈ restrictedInterval I k a b l r ↔ l ≤ t ∧ t < r ∧ t ∈ I.dispatchInterval k a b := by
  rfl

/-- Finite representation of $J_k(uv, [l, r)) = [l, r) \cap I_k(uv)$ as a `Finset ℕ`. -/
noncomputable def restrictedFinset (I : SNDInstance V K) (k : K) (a b : V) (l r : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.Ico l r).filter fun t => t ∈ I.dispatchInterval k a b

@[simp]
lemma mem_restrictedFinset_iff (I : SNDInstance V K) (k : K) (a b : V) (l r t : ℕ) :
    t ∈ restrictedFinset I k a b l r ↔ t ∈ restrictedInterval I k a b l r := by
  classical
  simp [restrictedFinset, restrictedInterval, and_assoc]

lemma restrictedFinset_nonempty_iff (I : SNDInstance V K) (k : K) (a b : V) (l r : ℕ) :
    (restrictedFinset I k a b l r).Nonempty ↔ (restrictedInterval I k a b l r).Nonempty := by
  constructor <;> rintro ⟨t, ht⟩
  · exact ⟨t, (mem_restrictedFinset_iff I k a b l r t).mp ht⟩
  · exact ⟨t, (mem_restrictedFinset_iff I k a b l r t).mpr ht⟩

lemma availableFor_iff_restrictedFinset_nonempty {I : SNDInstance V K} {T : TimeDiscretisation I}
    (b : TransportArc I T) (k : K) :
    b.AvailableFor k ↔ (restrictedFinset I k b.src b.dst b.l b.r).Nonempty := by
  rw [TransportArc.availableFor_iff, restrictedFinset_nonempty_iff]
  exact ⟨fun ⟨t, ht, h1, h2⟩ => ⟨t, h1, h2, ht⟩, fun ⟨t, h1, h2, ht⟩ => ⟨t, ht, h1, h2⟩⟩

lemma edt_le_min_restrictedFinset {I : SNDInstance V K} {k : K} {a b : V} {l r : ℕ}
    (h : (restrictedFinset I k a b l r).Nonempty) :
    I.edt k a ≤ (restrictedFinset I k a b l r).min' h := by
  have hm := (mem_restrictedFinset_iff I k a b l r _).mp (Finset.min'_mem _ h)
  exact ((SNDInstance.mem_dispatchInterval_iff I k a b _).mp hm.2.2).1

lemma edt_le_max_restrictedFinset {I : SNDInstance V K} {k : K} {a b : V} {l r : ℕ}
    (h : (restrictedFinset I k a b l r).Nonempty) :
    I.edt k a ≤ (restrictedFinset I k a b l r).max' h := by
  have hm := (mem_restrictedFinset_iff I k a b l r _).mp (Finset.max'_mem _ h)
  exact ((SNDInstance.mem_dispatchInterval_iff I k a b _).mp hm.2.2).1

lemma edt_le_ldt_of_availableFor {I : SNDInstance V K} {T : TimeDiscretisation I}
    {b : TransportArc I T} {k : K} (h : b.AvailableFor k) :
    (I.edt k b.src : ℤ) ≤ I.ldt k b.src ∧ (I.edt k b.dst : ℤ) ≤ I.ldt k b.dst := by
  rw [TransportArc.availableFor_iff] at h
  rcases h with ⟨t, ht, _, _⟩
  rw [SNDInstance.mem_dispatchInterval_iff] at ht
  have h1 := I.ldt_sub_le_ldt_of_adj k b.adj
  have h2 := I.edt_le_add_of_adj k b.adj
  omega

private lemma edt_le_ldt_origin_iff_dest (I : SNDInstance V K) (k : K) :
    (I.edt k (I.origin k) : ℤ) ≤ I.ldt k (I.origin k) ↔
      (I.edt k (I.dest k) : ℤ) ≤ I.ldt k (I.dest k) := by
  rw [SNDInstance.edt_origin, SNDInstance.ldt_def, SNDInstance.edt_def, SNDInstance.ldt_dest]
  omega

/-! ### Part 2: Stronger R-SND Representability (`sections/variants.tex:54-66`) -/

namespace SNDSolution

/-- Stronger R-SND representability with interval witness $h$ (`sections/variants.tex:57-60`). -/
def IsStrongRepresentableWith {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (h : Consolidation V K → ℕ × ℕ) : Prop :=
  (∀ c ∈ S.consolidations, T.IsInterval c.src c.dst (h c).1 (h c).2) ∧
  (∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
    (restrictedInterval I k c.src c.dst (h c).1 (h c).2).Nonempty) ∧
  (∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations, ∀ k,
    k ∈ c₁.commodities → k ∈ c₂.commodities → c₁.dst = c₂.src →
    ∃ t₁ ∈ restrictedInterval I k c₁.src c₁.dst (h c₁).1 (h c₁).2,
      ∃ t₂ ∈ restrictedInterval I k c₂.src c₂.dst (h c₂).1 (h c₂).2,
        t₁ + I.travelTime c₁.src c₁.dst ≤ t₂)

lemma isStrongRepresentableWith_def {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (h : Consolidation V K → ℕ × ℕ) :
    S.IsStrongRepresentableWith T h =
      ((∀ c ∈ S.consolidations, T.IsInterval c.src c.dst (h c).1 (h c).2) ∧
        (∀ c ∈ S.consolidations, ∀ k ∈ c.commodities,
          (restrictedInterval I k c.src c.dst (h c).1 (h c).2).Nonempty) ∧
        (∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations, ∀ k,
          k ∈ c₁.commodities → k ∈ c₂.commodities → c₁.dst = c₂.src →
          ∃ t₁ ∈ restrictedInterval I k c₁.src c₁.dst (h c₁).1 (h c₁).2,
            ∃ t₂ ∈ restrictedInterval I k c₂.src c₂.dst (h c₂).1 (h c₂).2,
              t₁ + I.travelTime c₁.src c₁.dst ≤ t₂)) := by rfl

/-- Equivalence between the existential linking condition and
$\min J_k(a_1, I_1) + \tau(a_1) \le \max J_k(a_2, I_2)$ (`sections/variants.tex:59`). -/
theorem restrictedInterval_link_iff_min_le_max {I : SNDInstance V K}
    {k : K} {u₁ v₁ u₂ v₂ : V} {l₁ r₁ l₂ r₂ : ℕ}
    (h₁ : (restrictedFinset I k u₁ v₁ l₁ r₁).Nonempty)
    (h₂ : (restrictedFinset I k u₂ v₂ l₂ r₂).Nonempty) :
    (∃ t₁ ∈ restrictedInterval I k u₁ v₁ l₁ r₁, ∃ t₂ ∈ restrictedInterval I k u₂ v₂ l₂ r₂,
        t₁ + I.travelTime u₁ v₁ ≤ t₂) ↔
      (restrictedFinset I k u₁ v₁ l₁ r₁).min' h₁ + I.travelTime u₁ v₁ ≤
        (restrictedFinset I k u₂ v₂ l₂ r₂).max' h₂ := by
  constructor
  · rintro ⟨t₁, ht₁, t₂, ht₂, hle⟩
    have hmin := Finset.min'_le _ t₁ ((mem_restrictedFinset_iff ..).mpr ht₁)
    have hmax := Finset.le_max' _ t₂ ((mem_restrictedFinset_iff ..).mpr ht₂)
    omega
  · intro hle
    exact ⟨_, (mem_restrictedFinset_iff ..).mp (Finset.min'_mem _ h₁),
      _, (mem_restrictedFinset_iff ..).mp (Finset.max'_mem _ h₂), hle⟩

/-- Solution $S$ is feasible for the stronger R-SND relaxation (`sections/variants.tex:54-65`). -/
def IsStrongRepresentable {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) : Prop :=
  ∃ h : Consolidation V K → ℕ × ℕ, S.IsStrongRepresentableWith T h

@[simp]
lemma isStrongRepresentable_iff {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) :
    S.IsStrongRepresentable T ↔
      ∃ h : Consolidation V K → ℕ × ℕ, S.IsStrongRepresentableWith T h := by rfl

/-- Stronger R-SND implies R-SND (`sections/variants.tex:64-65`); hence every solution not
representable in R-SND is also not representable in stronger R-SND. -/
theorem IsStrongRepresentable.isRepresentable {I : SNDInstance V K} {T : TimeDiscretisation I}
    {S : SNDSolution I} (hstrong : S.IsStrongRepresentable T) : S.IsRepresentable T := by
  rw [isStrongRepresentable_iff] at hstrong
  rcases hstrong with ⟨h, hrep⟩
  rw [isStrongRepresentableWith_def] at hrep
  rcases hrep with ⟨hInt, hne, hlink⟩
  rw [isRepresentable_iff]
  refine ⟨h, ?_⟩
  rw [isRepresentableWith_def]
  refine ⟨hInt, ?_, ?_⟩
  · intro c hc k hk
    rcases hne c hc k hk with ⟨t, h1, h2, h3⟩
    exact ⟨t, h3, h1, h2⟩
  · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
    rcases hlink c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst with ⟨t₁, ⟨h1l, _, _⟩, t₂, ⟨_, h2r, _⟩, hle⟩
    omega

/-- Stronger R-SND is a relaxation of SND: every implementable solution is strongly
$\mathcal{T}$-representable for every time discretisation $\mathcal{T}$. -/
theorem IsImplementable.isStrongRepresentable {I : SNDInstance V K} {S : SNDSolution I}
    (h : S.IsImplementable) (T : TimeDiscretisation I) : S.IsStrongRepresentable T := by
  classical
  rw [isImplementable_iff] at h
  obtain ⟨t, ht⟩ := h
  rw [isStrongRepresentable_iff]
  refine ⟨fun c =>
    if hc : c ∈ S.consolidations then
      (T.roundDown c.src c.dst (t c), T.intervalUpper c.src c.dst (t c) (ht.lt_horizon hc))
    else (0, 0), ?_⟩
  rw [isStrongRepresentableWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [hc, ↓reduceDIte]
    exact (T.isInterval_roundDown_intervalUpper c.src c.dst (ht.lt_horizon hc)).1
  · intro c hc k hk
    simp only [hc, ↓reduceDIte]
    have hI := T.isInterval_roundDown_intervalUpper c.src c.dst (ht.lt_horizon hc)
    exact ⟨t c, hI.2.1, hI.2.2, ht.mem_dispatchInterval hc hk⟩
  · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
    simp only [hc₁, hc₂, ↓reduceDIte]
    have hI₁ := T.isInterval_roundDown_intervalUpper c₁.src c₁.dst (ht.lt_horizon hc₁)
    have hI₂ := T.isInterval_roundDown_intervalUpper c₂.src c₂.dst (ht.lt_horizon hc₂)
    have hm₁ := ht.mem_dispatchInterval hc₁ hk₁
    have hm₂ := ht.mem_dispatchInterval hc₂ hk₂
    rw [isImplementableWith_def] at ht
    exact ⟨t c₁, ⟨hI₁.2.1, hI₁.2.2, hm₁⟩, t c₂, ⟨hI₂.2.1, hI₂.2.2, hm₂⟩,
      ht.2.1 c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst⟩

/-- Stronger R-SND is tight for the full discretisation: strong representability under
`TimeDiscretisation.full I` coincides with implementability. -/
theorem isStrongRepresentable_full_iff {I : SNDInstance V K} (S : SNDSolution I) :
    S.IsStrongRepresentable (TimeDiscretisation.full I) ↔ S.IsImplementable :=
  ⟨fun h => (S.isRepresentable_full_iff).mp h.isRepresentable,
    fun h => h.isStrongRepresentable (TimeDiscretisation.full I)⟩

/-- Consolidation merging for stronger R-SND: merging consolidations sharing the same arc and
interval preserves paths and strong $\mathcal{T}$-representability, does not increase cost, and
ensures distinct consolidations on the same arc use distinct intervals. -/
theorem mergeSameInterval_strong {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (h : Consolidation V K → ℕ × ℕ)
    (hrep : S.IsStrongRepresentableWith T h) :
    ∃ (S' : SNDSolution I) (h' : Consolidation V K → ℕ × ℕ),
      S'.path = S.path ∧ S'.IsStrongRepresentableWith T h' ∧ S'.cost ≤ S.cost ∧
      (∀ c₁ ∈ S'.consolidations, ∀ c₂ ∈ S'.consolidations,
        c₁.src = c₂.src → c₁.dst = c₂.dst → h' c₁ = h' c₂ → c₁ = c₂) := by
  refine ⟨S.mergeByKey h, S.mergeByKeyMap h, S.mergeByKey_path h, ?_, S.mergeByKey_cost_le h,
    S.mergeByKey_distinct h⟩
  rw [isStrongRepresentableWith_def] at hrep ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc'
    obtain ⟨k, hk'⟩ := (S.mergeByKey h).cons_nonempty c' hc'
    obtain ⟨c, hc, hs, hd, _, hh⟩ := S.exists_orig_of_mem_mergeByKey h hc' hk'
    rw [← hs, ← hd, ← hh]; exact hrep.1 c hc
  · intro c' hc' k hk'
    obtain ⟨c, hc, hs, hd, hk, hh⟩ := S.exists_orig_of_mem_mergeByKey h hc' hk'
    rw [← hs, ← hd, ← hh]; exact hrep.2.1 c hc k hk
  · intro c₁' hc₁' c₂' hc₂' k hk₁' hk₂' hdst
    obtain ⟨c₁, hc₁, hs₁, hd₁, hk₁, hh₁⟩ := S.exists_orig_of_mem_mergeByKey h hc₁' hk₁'
    obtain ⟨c₂, hc₂, hs₂, hd₂, hk₂, hh₂⟩ := S.exists_orig_of_mem_mergeByKey h hc₂' hk₂'
    rw [← hs₁, ← hd₁, ← hs₂, ← hd₂, ← hh₁, ← hh₂]
    exact hrep.2.2 c₁ hc₁ c₂ hc₂ k hk₁ hk₂ (hd₁.trans (hdst.trans hs₂.symm))

end SNDSolution

/-! ### Part 3: Commodity-Specific Time-Expanded Networks $D_{\mathcal{T}, k}$ -/

/-- Head arrival time $\min J_k(a, I) + \tau(a)$ of a transport arc $b = (a, I)$ in the stronger
commodity-specific network $D_{\mathcal{T}, k}$ (`sections/relaxation-mip.tex:77`), defaulting to
$\underline{t}_k(v)$ when $J_k(a, I) = \emptyset$. -/
noncomputable def strongHeadTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (b : TransportArc I T) : ℕ := by
  classical
  exact if h : (restrictedFinset I k b.src b.dst b.l b.r).Nonempty then
    (restrictedFinset I k b.src b.dst b.l b.r).min' h + I.travelTime b.src b.dst
  else I.edt k b.dst

lemma strongHeadTime_eq_of_nonempty (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (b : TransportArc I T) (h : (restrictedFinset I k b.src b.dst b.l b.r).Nonempty) :
    strongHeadTime I T k b =
      (restrictedFinset I k b.src b.dst b.l b.r).min' h + I.travelTime b.src b.dst := by
  classical
  simp only [strongHeadTime, h, ↓reduceDIte]

/-- Commodity-specific node time discretisation
$\mathcal{T}_{k, v} = \{\underline{t}_k(v)\} \cup \{\min J_k(a, I) + \tau(a) : a \in \delta^-(v),
I \in \mathcal{T}_a^I, J_k(a, I) \neq \emptyset\}$ (`sections/relaxation-mip.tex:69`). -/
noncomputable def strongNodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (v : V) : Finset ℕ := by
  classical
  exact insert (I.edt k v)
    ((Finset.univ.filter (fun b : TransportArc I T => b.dst = v ∧ b.AvailableFor k)).image
      (strongHeadTime I T k))

lemma edt_mem_strongNodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) (v : V) :
    I.edt k v ∈ strongNodeTimes I T k v :=
  Finset.mem_insert_self _ _

lemma strongNodeTimes_nonempty (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) (v : V) :
    (strongNodeTimes I T k v).Nonempty :=
  ⟨I.edt k v, edt_mem_strongNodeTimes I T k v⟩

lemma strongHeadTime_mem_strongNodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (b : TransportArc I T) :
    strongHeadTime I T k b ∈ strongNodeTimes I T k b.dst := by
  classical
  by_cases hav : b.AvailableFor k
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl, hav⟩, rfl⟩)
  · have hne : ¬ (restrictedFinset I k b.src b.dst b.l b.r).Nonempty := by
      rwa [← availableFor_iff_restrictedFinset_nonempty]
    simp only [strongHeadTime, hne, ↓reduceDIte]
    exact edt_mem_strongNodeTimes I T k b.dst

lemma mem_strongNodeTimes_iff (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (v : V) (t : ℕ) :
    t ∈ strongNodeTimes I T k v ↔
      t = I.edt k v ∨
        ∃ b : TransportArc I T, b.dst = v ∧ b.AvailableFor k ∧ strongHeadTime I T k b = t := by
  classical
  simp [strongNodeTimes, and_assoc]

/-- Tail departure time $\max \{t \in \mathcal{T}_{k, u} : t \le \max J_k(a, I)\}$ of a transport
arc $b = (a, I)$ in $D_{\mathcal{T}, k}$ (`sections/relaxation-mip.tex:77`), defaulting to
$\underline{t}_k(u)$ when $J_k(a, I) = \emptyset$. -/
noncomputable def strongTailTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (b : TransportArc I T) : ℕ := by
  classical
  exact if h : (restrictedFinset I k b.src b.dst b.l b.r).Nonempty then
    ((strongNodeTimes I T k b.src).filter
      (· ≤ (restrictedFinset I k b.src b.dst b.l b.r).max' h)).max'
      ⟨I.edt k b.src, Finset.mem_filter.mpr
        ⟨edt_mem_strongNodeTimes I T k b.src, edt_le_max_restrictedFinset h⟩⟩
  else I.edt k b.src

lemma strongTailTime_mem_strongNodeTimes (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (b : TransportArc I T) :
    strongTailTime I T k b ∈ strongNodeTimes I T k b.src := by
  classical
  unfold strongTailTime
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
  · exact edt_mem_strongNodeTimes I T k b.src

lemma edt_le_strongTailTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (b : TransportArc I T) :
    I.edt k b.src ≤ strongTailTime I T k b := by
  classical
  unfold strongTailTime
  split_ifs with h
  · exact Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨edt_mem_strongNodeTimes I T k b.src, edt_le_max_restrictedFinset h⟩)
  · exact le_rfl

lemma strongTailTime_le_max (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) (b : TransportArc I T) (h : (restrictedFinset I k b.src b.dst b.l b.r).Nonempty) :
    strongTailTime I T k b ≤ (restrictedFinset I k b.src b.dst b.l b.r).max' h := by
  classical
  unfold strongTailTime
  simp only [h, ↓reduceDIte]
  exact (Finset.mem_filter.mp
    (Finset.max'_mem
      ((strongNodeTimes I T k b.src).filter
        (· ≤ (restrictedFinset I k b.src b.dst b.l b.r).max' h))
      ⟨I.edt k b.src, Finset.mem_filter.mpr
        ⟨edt_mem_strongNodeTimes I T k b.src, edt_le_max_restrictedFinset h⟩⟩)).2

lemma le_strongTailTime (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) {b : TransportArc I T} {t : ℕ}
    (h : (restrictedFinset I k b.src b.dst b.l b.r).Nonempty)
    (ht : t ∈ strongNodeTimes I T k b.src)
    (hle : t ≤ (restrictedFinset I k b.src b.dst b.l b.r).max' h) :
    t ≤ strongTailTime I T k b := by
  classical
  unfold strongTailTime
  simp only [h, ↓reduceDIte]
  exact Finset.le_max' _ t (Finset.mem_filter.mpr ⟨ht, hle⟩)

/-- Key linking equivalence for stronger R-SND (`sections/relaxation-mip.tex:77-79`): consecutive
available transport arcs `b₁`, `b₂` with `b₁.dst = b₂.src` are linkable in $D_{\mathcal{T}, k}$ iff
$\min J_k(b_1) + \tau(b_1) \le \max J_k(b_2)$. -/
theorem strongHeadTime_le_strongTailTime_iff (I : SNDInstance V K) (T : TimeDiscretisation I)
    (k : K) {b₁ b₂ : TransportArc I T} (h : b₁.dst = b₂.src)
    (h₁ : (restrictedFinset I k b₁.src b₁.dst b₁.l b₁.r).Nonempty)
    (h₂ : (restrictedFinset I k b₂.src b₂.dst b₂.l b₂.r).Nonempty) :
    strongHeadTime I T k b₁ ≤ strongTailTime I T k b₂ ↔
      (restrictedFinset I k b₁.src b₁.dst b₁.l b₁.r).min' h₁ + I.travelTime b₁.src b₁.dst ≤
        (restrictedFinset I k b₂.src b₂.dst b₂.l b₂.r).max' h₂ := by
  constructor
  · intro hle
    rw [← strongHeadTime_eq_of_nonempty I T k b₁ h₁]
    exact hle.trans (strongTailTime_le_max I T k b₂ h₂)
  · intro hle
    refine le_strongTailTime I T k h₂ (h ▸ strongHeadTime_mem_strongNodeTimes I T k b₁) ?_
    rw [strongHeadTime_eq_of_nonempty I T k b₁ h₁]
    exact hle

/-- Holding arcs of $D_{\mathcal{T}, k}$ connecting successive points in $\mathcal{T}_{k, v}$
(`sections/relaxation-mip.tex:76`). -/
abbrev StrongHoldingArc (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) :=
  ConsecHoldingArc (strongNodeTimes I T k)

/-- Holding arcs in $D_{\mathcal{T}, k}$ link $(v, t_1)$ to $(v, t_2)$ iff $t_1 \le t_2$. -/
theorem strongHoldingArc_reachable_iff (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K)
    {v : V} {t₁ t₂ : ℕ} (h₁ : t₁ ∈ strongNodeTimes I T k v) (h₂ : t₂ ∈ strongNodeTimes I T k v) :
    Relation.ReflTransGen
        (fun s t => ∃ e : StrongHoldingArc I T k, e.node = v ∧ e.t₁ = s ∧ e.t₂ = t) t₁ t₂ ↔
      t₁ ≤ t₂ :=
  consecHoldingArc_reachable_iff (strongNodeTimes I T k) h₁ h₂

/-- Full arc set of the stronger commodity-specific network $D_{\mathcal{T}, k}$. -/
abbrev StrongTENArc (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) :=
  TransportArc I T ⊕ StrongHoldingArc I T k

/-- Tail timed node of an arc in $D_{\mathcal{T}, k}$. -/
noncomputable def StrongTENArc.tail {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K} :
    StrongTENArc I T k → V × ℕ
  | Sum.inl b => (b.src, strongTailTime I T k b)
  | Sum.inr e => (e.node, e.t₁)

@[simp]
lemma StrongTENArc.tail_inl {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K}
    (b : TransportArc I T) :
    StrongTENArc.tail (Sum.inl b : StrongTENArc I T k) = (b.src, strongTailTime I T k b) := by rfl

@[simp]
lemma StrongTENArc.tail_inr {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K}
    (e : StrongHoldingArc I T k) :
    StrongTENArc.tail (Sum.inr e : StrongTENArc I T k) = (e.node, e.t₁) := by rfl

/-- Head timed node of an arc in $D_{\mathcal{T}, k}$. -/
noncomputable def StrongTENArc.head {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K} :
    StrongTENArc I T k → V × ℕ
  | Sum.inl b => (b.dst, strongHeadTime I T k b)
  | Sum.inr e => (e.node, e.t₂)

@[simp]
lemma StrongTENArc.head_inl {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K}
    (b : TransportArc I T) :
    StrongTENArc.head (Sum.inl b : StrongTENArc I T k) = (b.dst, strongHeadTime I T k b) := by rfl

@[simp]
lemma StrongTENArc.head_inr {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K}
    (e : StrongHoldingArc I T k) :
    StrongTENArc.head (Sum.inr e : StrongTENArc I T k) = (e.node, e.t₂) := by rfl

/-- Availability of an arc in $D_{\mathcal{T}, k}$ (`sections/relaxation-mip.tex:72-77`):
transport arcs require $J_k(a, I) \neq \emptyset$, and holding arcs require
$\underline{t}_k(v) \le \overline{t}_k(v)$ so $(v, t_1), (v, t_2) \in V(D_{\mathcal{T}, k})$. -/
def StrongTENArc.AvailableFor {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K}
    (e : StrongTENArc I T k) : Prop :=
  match e with
  | Sum.inl b => b.AvailableFor k
  | Sum.inr h => (I.edt k h.node : ℤ) ≤ I.ldt k h.node

@[simp]
lemma StrongTENArc.availableFor_inl {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K}
    (b : TransportArc I T) :
    StrongTENArc.AvailableFor (Sum.inl b : StrongTENArc I T k) ↔ b.AvailableFor k := by rfl

@[simp]
lemma StrongTENArc.availableFor_inr {I : SNDInstance V K} {T : TimeDiscretisation I} {k : K}
    (e : StrongHoldingArc I T k) :
    StrongTENArc.AvailableFor (Sum.inr e : StrongTENArc I T k) ↔
      (I.edt k e.node : ℤ) ≤ I.ldt k e.node := by rfl

/-- Timed origin $\hat{o}_k = (o_k, r_k)$ in $D_{\mathcal{T}, k}$
(`sections/relaxation-mip.tex:78`). -/
def strongOHat (I : SNDInstance V K) (k : K) : V × ℕ := (I.origin k, I.release k)

@[simp]
lemma strongOHat_apply (I : SNDInstance V K) (k : K) :
    strongOHat I k = (I.origin k, I.release k) := by rfl

/-- Timed destination $\hat{d}_k = (d_k, \max \mathcal{T}_{k, d_k})$ in $D_{\mathcal{T}, k}$
(`sections/relaxation-mip.tex:78`). -/
noncomputable def strongDHat (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) : V × ℕ :=
  (I.dest k, (strongNodeTimes I T k (I.dest k)).max' (strongNodeTimes_nonempty I T k (I.dest k)))

lemma strongDHat_def (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) :
    strongDHat I T k =
      (I.dest k,
        (strongNodeTimes I T k (I.dest k)).max' (strongNodeTimes_nonempty I T k (I.dest k))) := by
  rfl

lemma strongOHat_ne_strongDHat (I : SNDInstance V K) (T : TimeDiscretisation I) (k : K) :
    strongOHat I k ≠ strongDHat I T k :=
  fun h => I.origin_ne_dest k (congrArg Prod.fst h)

/-! ### Part 4: Integer Program for Stronger R-SND (`sections/relaxation-mip.tex:66-80`) -/

/-- Feasibility of `(x, y)` for the stronger R-SND integer program on the commodity-specific
networks $D_{\mathcal{T}, k}$ (`sections/relaxation-mip.tex:66-80`). -/
def StrongRSNDIPFeasible [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : ∀ k : K, StrongTENArc I T k → ℕ) (y : TransportArc I T → ℕ) : Prop :=
  (∀ k e, x k e = 0 ∨ x k e = 1) ∧
  (∀ k e, ¬ StrongTENArc.AvailableFor e → x k e = 0) ∧
  (∀ k, (I.edt k (I.origin k) : ℤ) ≤ I.ldt k (I.origin k)) ∧
  (∀ k v, (I.edt k v : ℤ) ≤ I.ldt k v → ∀ t ∈ strongNodeTimes I T k v,
    (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.tail e = (v, t)),
        (x k e : ℤ)) -
    (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.head e = (v, t)),
        (x k e : ℤ)) =
      if (v, t) = strongOHat I k then 1 else if (v, t) = strongDHat I T k then -1 else 0) ∧
  (∀ b : TransportArc I T,
    ∑ k : K, I.demand k * x k (Sum.inl b) ≤ I.vehCap b.src b.dst * y b)

lemma strongRSNDIPFeasible_def [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : ∀ k : K, StrongTENArc I T k → ℕ) (y : TransportArc I T → ℕ) :
    StrongRSNDIPFeasible I T x y =
      ((∀ k e, x k e = 0 ∨ x k e = 1) ∧
        (∀ k e, ¬ StrongTENArc.AvailableFor e → x k e = 0) ∧
        (∀ k, (I.edt k (I.origin k) : ℤ) ≤ I.ldt k (I.origin k)) ∧
        (∀ k v, (I.edt k v : ℤ) ≤ I.ldt k v → ∀ t ∈ strongNodeTimes I T k v,
          (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.tail e = (v, t)),
              (x k e : ℤ)) -
          (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.head e = (v, t)),
              (x k e : ℤ)) =
            if (v, t) = strongOHat I k then 1 else if (v, t) = strongDHat I T k then -1 else 0) ∧
        (∀ b : TransportArc I T,
          ∑ k : K, I.demand k * x k (Sum.inl b) ≤ I.vehCap b.src b.dst * y b)) := by rfl

/-- Simple-path node-outdegree constraint for the stronger R-SND integer program. -/
def StrongRSNDIPSimplePath [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : ∀ k : K, StrongTENArc I T k → ℕ) : Prop :=
  ∀ k v, ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v), x k (Sum.inl b) ≤ 1

lemma strongRSNDIPSimplePath_def [DecidableEq V] (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : ∀ k : K, StrongTENArc I T k → ℕ) :
    StrongRSNDIPSimplePath I T x =
      (∀ k v, ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v),
        x k (Sum.inl b) ≤ 1) := by rfl

/-- Objective value of the stronger R-SND integer program. -/
noncomputable def strongRSNDIPObj (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : ∀ k : K, StrongTENArc I T k → ℕ) (y : TransportArc I T → ℕ) : ℕ :=
  (∑ k : K, ∑ b : TransportArc I T, I.flowCost k b.src b.dst * x k (Sum.inl b)) +
    ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b

lemma strongRSNDIPObj_def (I : SNDInstance V K) (T : TimeDiscretisation I)
    (x : ∀ k : K, StrongTENArc I T k → ℕ) (y : TransportArc I T → ℕ) :
    strongRSNDIPObj I T x y =
      (∑ k : K, ∑ b : TransportArc I T, I.flowCost k b.src b.dst * x k (Sum.inl b)) +
        ∑ b : TransportArc I T, I.vehCost b.src b.dst * y b := by rfl

/-- Stronger R-SND → IP (merged case, exact objective equality): a strongly
$\mathcal{T}$-representable solution whose consolidations on each arc have distinct intervals maps
to a feasible simple-path stronger R-SND IP solution with equal objective value. -/
theorem SNDSolution.IsStrongRepresentableWith.exists_strongRSNDIPFeasible_of_merged [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {S : SNDSolution I} {h : Consolidation V K → ℕ × ℕ}
    (hrep : S.IsStrongRepresentableWith T h)
    (hdist : ∀ c₁ ∈ S.consolidations, ∀ c₂ ∈ S.consolidations,
      c₁.src = c₂.src → c₁.dst = c₂.dst → h c₁ = h c₂ → c₁ = c₂) :
    ∃ (x : ∀ k : K, StrongTENArc I T k → ℕ) (y : TransportArc I T → ℕ),
      StrongRSNDIPFeasible I T x y ∧ StrongRSNDIPSimplePath I T x ∧
        strongRSNDIPObj I T x y = S.cost := by
  classical
  have hdef : Nonempty (TransportArc I T) := by
    let k₀ : K := Classical.arbitrary K
    obtain ⟨z, hpair⟩ := S.exists_arc_from_origin k₀
    have hc₀ := S.consolidationOf_spec k₀ (I.origin k₀) z hpair
    exact ⟨⟨_, _, _, _, S.cons_adj _ hc₀.1, hrep.1 _ hc₀.1⟩⟩
  let b₀ : TransportArc I T := Classical.choice hdef
  let arcOf : K → V → V → TransportArc I T := fun k u v =>
    if huv : (u, v) ∈ walkArcPairs (S.path k) then
      let c := S.consolidationOf k u v huv
      ⟨c.src, c.dst, (h c).1, (h c).2,
        S.cons_adj c (S.consolidationOf_spec k u v huv).1,
        hrep.1 c (S.consolidationOf_spec k u v huv).1⟩
    else b₀
  have harcOf : ∀ k u v (huv : (u, v) ∈ walkArcPairs (S.path k)),
      let c := S.consolidationOf k u v huv
      arcOf k u v = ⟨c.src, c.dst, (h c).1, (h c).2,
        S.cons_adj c (S.consolidationOf_spec k u v huv).1,
        hrep.1 c (S.consolidationOf_spec k u v huv).1⟩ := fun k u v huv => by
    simp [arcOf, huv]
  have harcAv : ∀ k u v (huv : (u, v) ∈ walkArcPairs (S.path k)),
      (arcOf k u v).AvailableFor k := fun k u v huv => by
    have hsp := S.consolidationOf_spec k u v huv
    rw [harcOf k u v huv, availableFor_iff_restrictedFinset_nonempty, restrictedFinset_nonempty_iff]
    exact hrep.2.1 _ hsp.1 k hsp.2.2.2
  have hedt_orig : ∀ k : K, (I.edt k (I.origin k) : ℤ) ≤ I.ldt k (I.origin k) := fun k => by
    obtain ⟨z, hpair⟩ := S.exists_arc_from_origin k
    have hsp := S.consolidationOf_spec k (I.origin k) z hpair
    have h1 := (edt_le_ldt_of_availableFor (harcAv k (I.origin k) z hpair)).1
    have hs : (arcOf k (I.origin k) z).src = I.origin k := by
      rw [harcOf k (I.origin k) z hpair]; exact hsp.2.1
    rwa [hs] at h1
  have hedt_path : ∀ k : K, ∀ v ∈ (S.path k).vertices, (I.edt k v : ℤ) ≤ I.ldt k v := by
    intro k v hv
    rcases eq_start_or_exists_in_arc (S.path k) hv with rfl | ⟨u, huv⟩
    · exact hedt_orig k
    · have hsp := S.consolidationOf_spec k u v huv
      have h2 := (edt_le_ldt_of_availableFor (harcAv k u v huv)).2
      have hd : (arcOf k u v).dst = v := by rw [harcOf k u v huv]; exact hsp.2.2.1
      rwa [hd] at h2
  have hflow_k : ∀ k : K, ∃ xk : StrongTENArc I T k → ℕ,
      (∀ e, xk e = 0 ∨ xk e = 1) ∧
      (∀ b : TransportArc I T,
        xk (Sum.inl b) = if (b.src, b.dst) ∈ walkArcPairs (S.path k) ∧ arcOf k b.src b.dst = b
          then 1 else 0) ∧
      (∀ e : StrongHoldingArc I T k, xk (Sum.inr e) = 1 → e.node ∈ (S.path k).vertices) ∧
      (∀ v : V, ∀ t ∈ strongNodeTimes I T k v,
        (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.tail e = (v, t)),
            (xk e : ℤ)) -
        (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.head e = (v, t)),
            (xk e : ℤ)) =
          if (v, t) = strongOHat I k then 1 else if (v, t) = strongDHat I T k then -1 else 0) ∧
      (∀ v : V, ∑ b ∈ Finset.univ.filter (fun b : TransportArc I T => b.src = v),
        xk (Sum.inl b) ≤ 1) := by
    intro k
    have hto : I.release k ∈ strongNodeTimes I T k (I.origin k) := by
      rw [← SNDInstance.edt_origin I k]; exact edt_mem_strongNodeTimes I T k (I.origin k)
    obtain ⟨xk, hbin, hxT, hhold, hfc, hsp⟩ := path_to_ten_flow (I := I) (T := T)
      (strongNodeTimes I T k) (strongTailTime I T k) (strongHeadTime I T k) (I.origin_ne_dest k)
      hto (Finset.max'_mem _ (strongNodeTimes_nonempty I T k (I.dest k)))
      (S.path k) (S.path_isPath k) (arcOf k)
      (fun u v huv => by rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.1)
      (fun u v huv => by rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.2.1)
      (fun u v huv => by
        have hs : (arcOf k u v).src = u := by
          rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.1
        have hm := strongTailTime_mem_strongNodeTimes I T k (arcOf k u v)
        rwa [hs] at hm)
      (fun u v huv => by
        have hd : (arcOf k u v).dst = v := by
          rw [harcOf k u v huv]; exact (S.consolidationOf_spec k u v huv).2.2.1
        have hm := strongHeadTime_mem_strongNodeTimes I T k (arcOf k u v)
        rwa [hd] at hm)
      (fun w hw => by
        have hs : (arcOf k (I.origin k) w).src = I.origin k := by
          rw [harcOf k (I.origin k) w hw]
          exact (S.consolidationOf_spec k (I.origin k) w hw).2.1
        rw [← SNDInstance.edt_origin I k]
        have hm := edt_le_strongTailTime I T k (arcOf k (I.origin k) w)
        rwa [hs] at hm)
      (fun u hu => Finset.le_max' _ _ (by
        have hd : (arcOf k u (I.dest k)).dst = I.dest k := by
          rw [harcOf k u (I.dest k) hu]
          exact (S.consolidationOf_spec k u (I.dest k) hu).2.2.1
        have hm := strongHeadTime_mem_strongNodeTimes I T k (arcOf k u (I.dest k))
        rwa [hd] at hm))
      (fun u v w huv hvw => by
        have h1 := harcOf k u v huv
        have h2 := harcOf k v w hvw
        have hsp1 := S.consolidationOf_spec k u v huv
        have hsp2 := S.consolidationOf_spec k v w hvw
        have hdst : (arcOf k u v).dst = (arcOf k v w).src := by
          rw [h1, h2]; exact hsp1.2.2.1.trans hsp2.2.1.symm
        have hne1 : (restrictedFinset I k (arcOf k u v).src (arcOf k u v).dst
            (arcOf k u v).l (arcOf k u v).r).Nonempty :=
          (availableFor_iff_restrictedFinset_nonempty _ k).mp (harcAv k u v huv)
        have hne2 : (restrictedFinset I k (arcOf k v w).src (arcOf k v w).dst
            (arcOf k v w).l (arcOf k v w).r).Nonempty :=
          (availableFor_iff_restrictedFinset_nonempty _ k).mp (harcAv k v w hvw)
        rw [strongHeadTime_le_strongTailTime_iff I T k hdst hne1 hne2,
          ← SNDSolution.restrictedInterval_link_iff_min_le_max hne1 hne2]
        have hlnk := hrep.2.2 _ hsp1.1 _ hsp2.1 k hsp1.2.2.2 hsp2.2.2.2
          (hsp1.2.2.1.trans hsp2.2.1.symm)
        simpa [h1, h2] using hlnk)
    refine ⟨xk, hbin, hxT, hhold, fun v t ht => ?_, hsp⟩
    have hfc' := hfc v t ht
    rw [sum_filter_sum_type, sum_filter_sum_type]
    simpa [StrongTENArc.tail, StrongTENArc.head, strongOHat_apply, strongDHat_def,
      Prod.mk.injEq] using hfc'
  let x : ∀ k : K, StrongTENArc I T k → ℕ := fun k => (hflow_k k).choose
  have hx_spec : ∀ k, _ := fun k => (hflow_k k).choose_spec
  obtain ⟨hcap, hobj⟩ := merged_solution_obj_eq S h hrep.1 hdist arcOf harcOf
    (fun k b => x k (Sum.inl b)) (fun k b => (hx_spec k).2.1 b)
  refine ⟨x, fun b => SNDSolution.ceilDiv (∑ k : K, I.demand k * x k (Sum.inl b))
    (I.vehCap b.src b.dst),
    ⟨fun k => (hx_spec k).1, ?_, hedt_orig, fun k v _ t ht => (hx_spec k).2.2.2.1 v t ht, hcap⟩,
    fun k => (hx_spec k).2.2.2.2, hobj⟩
  intro k e hnot
  rcases e with b | e
  · dsimp only [x]
    rw [(hx_spec k).2.1 b]; split_ifs with hc
    · exfalso; apply hnot
      exact hc.2 ▸ harcAv k b.src b.dst hc.1
    · rfl
  · rcases (hx_spec k).1 (Sum.inr e) with h0 | h1
    · exact h0
    · exfalso; apply hnot
      exact hedt_path k e.node ((hx_spec k).2.2.1 e h1)

/-- Stronger R-SND → IP (`sections/relaxation-mip.tex:66-80`): every strongly
$\mathcal{T}$-representable solution yields a feasible simple-path stronger R-SND IP solution with
objective at most `S.cost`. -/
theorem SNDSolution.IsStrongRepresentableWith.exists_strongRSNDIPFeasible [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {S : SNDSolution I} {h : Consolidation V K → ℕ × ℕ}
    (hrep : S.IsStrongRepresentableWith T h) :
    ∃ (x : ∀ k : K, StrongTENArc I T k → ℕ) (y : TransportArc I T → ℕ),
      StrongRSNDIPFeasible I T x y ∧ StrongRSNDIPSimplePath I T x ∧
        strongRSNDIPObj I T x y ≤ S.cost := by
  obtain ⟨S', h', _, hrep', hcost, hdist⟩ := S.mergeSameInterval_strong T h hrep
  obtain ⟨x, y, hfeas, hsp, hobj⟩ := hrep'.exists_strongRSNDIPFeasible_of_merged hdist
  exact ⟨x, y, hfeas, hsp, hobj.le.trans hcost⟩

/-- IP → Stronger R-SND (`sections/relaxation-mip.tex:66-80`): every feasible simple-path solution
of the stronger R-SND integer program yields a strongly $\mathcal{T}$-representable solution with
cost at most the IP objective. -/
theorem StrongRSNDIPFeasible.exists_strongRepresentable_solution [DecidableEq V]
    {I : SNDInstance V K} {T : TimeDiscretisation I}
    {x : ∀ k : K, StrongTENArc I T k → ℕ} {y : TransportArc I T → ℕ}
    (hfeas : StrongRSNDIPFeasible I T x y) (hsp : StrongRSNDIPSimplePath I T x) :
    ∃ S : SNDSolution I, S.IsStrongRepresentable T ∧ S.cost ≤ strongRSNDIPObj I T x y := by
  classical
  have hflow_all : ∀ k v, ∀ t ∈ strongNodeTimes I T k v,
      (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.tail e = (v, t)),
          (x k e : ℤ)) -
      (∑ e ∈ Finset.univ.filter (fun e : StrongTENArc I T k => StrongTENArc.head e = (v, t)),
          (x k e : ℤ)) =
        if (v, t) = strongOHat I k then 1 else if (v, t) = strongDHat I T k then -1 else 0 := by
    intro k v t ht
    by_cases hvalid : (I.edt k v : ℤ) ≤ I.ldt k v
    · exact hfeas.2.2.2.1 k v hvalid t ht
    · have hvo : v ≠ I.origin k := fun h => hvalid (h ▸ hfeas.2.2.1 k)
      have hvd : v ≠ I.dest k := fun h =>
        hvalid (h ▸ (edt_le_ldt_origin_iff_dest I k).mp (hfeas.2.2.1 k))
      have hout0 : ∑ e ∈ Finset.univ.filter
          (fun e : StrongTENArc I T k => StrongTENArc.tail e = (v, t)),
          (x k e : ℤ) = 0 := Finset.sum_eq_zero fun e he => by
        have htail := (Finset.mem_filter.mp he).2
        have hna : ¬ StrongTENArc.AvailableFor e := by
          rcases e with b | h
          · intro hav
            have hs : b.src = v := congrArg Prod.fst htail
            exact hvalid (hs ▸ (edt_le_ldt_of_availableFor hav).1)
          · intro hav
            have hn : h.node = v := congrArg Prod.fst htail
            exact hvalid (hn ▸ hav)
        simp [hfeas.2.1 k e hna]
      have hin0 : ∑ e ∈ Finset.univ.filter
          (fun e : StrongTENArc I T k => StrongTENArc.head e = (v, t)),
          (x k e : ℤ) = 0 := Finset.sum_eq_zero fun e he => by
        have hhead := (Finset.mem_filter.mp he).2
        have hna : ¬ StrongTENArc.AvailableFor e := by
          rcases e with b | h
          · intro hav
            have hd : b.dst = v := congrArg Prod.fst hhead
            exact hvalid (hd ▸ (edt_le_ldt_of_availableFor hav).2)
          · intro hav
            have hn : h.node = v := congrArg Prod.fst hhead
            exact hvalid (hn ▸ hav)
        simp [hfeas.2.1 k e hna]
      rw [hout0, hin0, sub_self]
      have hno : (v, t) ≠ strongOHat I k := fun h => hvo (congrArg Prod.fst h)
      have hnd : (v, t) ≠ strongDHat I T k := fun h => hvd (congrArg Prod.fst h)
      simp only [hno, hnd, ↓reduceIte]
  have hex_k : ∀ k : K, ∃ (p : ArrowWalk I.network.AdjHom (I.origin k) (I.dest k))
      (arcOf : V → V → TransportArc I T),
      p.IsPath ∧
      (∀ u v, (u, v) ∈ walkArcPairs p →
        (arcOf u v).src = u ∧ (arcOf u v).dst = v ∧ x k (Sum.inl (arcOf u v)) = 1) ∧
      (∀ u v w, (u, v) ∈ walkArcPairs p → (v, w) ∈ walkArcPairs p →
        strongHeadTime I T k (arcOf u v) ≤ strongTailTime I T k (arcOf v w)) := fun k =>
    ten_flow_to_path (I := I) (T := T) (strongNodeTimes I T k)
      (strongTailTime I T k) (strongHeadTime I T k) (I.origin_ne_dest k)
      (t_o := I.release k)
      (t_d := (strongNodeTimes I T k (I.dest k)).max' (strongNodeTimes_nonempty I T k (I.dest k)))
      (by rw [← SNDInstance.edt_origin I k]; exact edt_mem_strongNodeTimes I T k (I.origin k))
      (Finset.max'_mem _ (strongNodeTimes_nonempty I T k (I.dest k)))
      (x k) (hfeas.1 k)
      (fun b _ => strongTailTime_mem_strongNodeTimes I T k b)
      (fun b _ => strongHeadTime_mem_strongNodeTimes I T k b)
      (fun v t ht => by
        have hfc := hflow_all k v t ht
        rw [sum_filter_sum_type, sum_filter_sum_type] at hfc
        simpa [StrongTENArc.tail, StrongTENArc.head, strongOHat_apply, strongDHat_def,
          Prod.mk.injEq] using hfc)
      (hsp k)
  let P : ∀ k : K, ArrowWalk I.network.AdjHom (I.origin k) (I.dest k) :=
    fun k => (hex_k k).choose
  let arcOf : K → V → V → TransportArc I T := fun k => (hex_k k).choose_spec.choose
  have hP : ∀ k, (P k).IsPath := fun k => (hex_k k).choose_spec.choose_spec.1
  have harc : ∀ k u v, (u, v) ∈ walkArcPairs (P k) →
      (arcOf k u v).src = u ∧ (arcOf k u v).dst = v ∧ x k (Sum.inl (arcOf k u v)) = 1 :=
    fun k => (hex_k k).choose_spec.choose_spec.2.1
  have hlink : ∀ k u v w, (u, v) ∈ walkArcPairs (P k) → (v, w) ∈ walkArcPairs (P k) →
      strongHeadTime I T k (arcOf k u v) ≤ strongTailTime I T k (arcOf k v w) :=
    fun k => (hex_k k).choose_spec.choose_spec.2.2
  obtain ⟨S, h, _, hcons, hcost⟩ := xy_to_solution (fun k b => x k (Sum.inl b)) y
    hfeas.2.2.2.2 P hP arcOf harc
  refine ⟨S, ⟨h, ?_, ?_, ?_⟩, hcost⟩
  · intro c hc
    obtain ⟨b, hs, hd, hh, _⟩ := hcons c hc
    rw [hs, hd, hh]; exact b.isInterval
  · intro c hc k hk
    obtain ⟨b, hs, hd, hh, hck⟩ := hcons c hc
    obtain ⟨hpair, heq⟩ := hck k hk
    have hx1 : x k (Sum.inl b) = 1 := heq ▸ (harc k b.src b.dst hpair).2.2
    have hav : b.AvailableFor k := by
      by_contra hnot; have := hfeas.2.1 k (Sum.inl b) hnot; omega
    have hne := (restrictedFinset_nonempty_iff I k b.src b.dst b.l b.r).mp
      ((availableFor_iff_restrictedFinset_nonempty b k).mp hav)
    simpa [hs, hd, hh] using hne
  · intro c₁ hc₁ c₂ hc₂ k hk₁ hk₂ hdst
    obtain ⟨b₁, hs₁, hd₁, hh₁, hck₁⟩ := hcons c₁ hc₁
    obtain ⟨b₂, hs₂, hd₂, hh₂, hck₂⟩ := hcons c₂ hc₂
    obtain ⟨hp₁, heq₁⟩ := hck₁ k hk₁
    obtain ⟨hp₂, heq₂⟩ := hck₂ k hk₂
    have hb_dst : b₁.dst = b₂.src := hd₁.symm.trans (hdst.trans hs₂)
    have hx1 : x k (Sum.inl b₁) = 1 := heq₁ ▸ (harc k b₁.src b₁.dst hp₁).2.2
    have hx2 : x k (Sum.inl b₂) = 1 := heq₂ ▸ (harc k b₂.src b₂.dst hp₂).2.2
    have hav₁ : b₁.AvailableFor k := by
      by_contra hnot; have := hfeas.2.1 k (Sum.inl b₁) hnot; omega
    have hav₂ : b₂.AvailableFor k := by
      by_contra hnot; have := hfeas.2.1 k (Sum.inl b₂) hnot; omega
    have hne₁ := (availableFor_iff_restrictedFinset_nonempty b₁ k).mp hav₁
    have hne₂ := (availableFor_iff_restrictedFinset_nonempty b₂ k).mp hav₂
    have hle := hlink k b₁.src b₁.dst b₂.dst hp₁ (hb_dst ▸ hp₂)
    rw [heq₁, hb_dst, heq₂] at hle
    have hle' := (strongHeadTime_le_strongTailTime_iff I T k hb_dst hne₁ hne₂).mp hle
    have hlnk := (SNDSolution.restrictedInterval_link_iff_min_le_max hne₁ hne₂).mpr hle'
    simpa [hs₁, hd₁, hs₂, hd₂, hh₁, hh₂] using hlnk

end StrongerRSND

end Papers.arxiv_2609_39269
