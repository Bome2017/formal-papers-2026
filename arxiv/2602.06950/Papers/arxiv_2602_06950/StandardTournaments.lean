module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, "Metric Dimensions of March
   Madness Brackets", arXiv:2602.06950, https://arxiv.org/abs/2602.06950. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06950.MetricUpperBounds
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Standard Single-Elimination Tournaments and Theorem 1

Formalization of Definition 2(iii) (standard single-elimination tournaments as center-oriented
complete binary trees), the Figure 1 metric dimension calculation, Theorem 1,
and the `Brackets.tex:282` resolving-number lower bound for standard tournaments from Sam Spiro,
*Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`).

## Main declarations

- **Canonical `2^k`-player model**: `StdTourVert`, `standardTournament`,
  `isSingleEliminationTournament_standardTournament`, `standardTournament_sink`,
  `standardTournament_isSource_iff`, `card_players_standardTournament`,
  `card_matchVertices_standardTournament`, `stdHalfRoot`, `standardTournamentSubIso`,
  `standardTournamentBracketEquivProd`, `card_bracket_standardTournament`,
  `winnerCount_standardTournament`, `winProb_standardTournament`, `qMax_standardTournament`
- **General predicate & characterizations**: `IsStandardTournament`,
  `isStandardTournament_iff_binary_uniform_depth`,
  `IsStandardTournament.isTree_toSimpleGraphInclusive`,
  `IsStandardTournament.oriented_toward_center`
- **Figure 1, Theorem 1, and resolving-number lower bound**:
  `isStandardTournament_figureTournament`, `metricDim_figureTournament`,
  `standardTournament_universal_resolvingSet`,
  `isStandardTournament_metricDim_and_universal_resolvingSet`,
  `IsStandardTournament.resolvingNumber_gt_lower_bound`

## Source correspondence

- `Brackets.tex` (`arXiv:2602.06950`): Figure 1 (`\label{figure}`, `line 197`),
  Def. 2 (`line 210`), Theorem 1 (`\label{standard}`, `lines 242–246, 799–803`),
  and standard-tournament resolving-number bound (`line 282`).

## Formalization Notes

None for the results formalized here (`Brackets.tex:282` also states the upper bound
`(1 - n⁻¹) 2^{n-1}` inherited from Theorem 4; see `ResolvingCounterexample.lean` and
`ResolvingUpperBounds.lean`).
-/

public section

open Digraph Finset Function Relation

namespace Papers.arxiv_2602_06950

/-! ## Section 1: Canonical `2^k`-Player Standard Tournament `standardTournament k` -/

section CanonicalStandardTournament

/-- Vertex type of the canonical `2^k`-player standard tournament: level `d : Fin (k + 1)`
(with `d = 0` at the sink and `d = k` at the players) paired with a binary path `Fin d → Bool`. -/
abbrev StdTourVert (k : ℕ) : Type := (d : Fin (k + 1)) × (Fin d.1 → Bool)

private lemma stdTourVert_ext {k : ℕ} {u v : StdTourVert k} (hd : u.1.1 = v.1.1)
    (hf : ∀ (i : ℕ) (hiu : i < u.1.1) (hiv : i < v.1.1),
      u.2 ⟨i, hiu⟩ = v.2 ⟨i, hiv⟩) : u = v := by
  rcases u with ⟨du, fu⟩; rcases v with ⟨dv, fv⟩
  have hduv : du = dv := Fin.ext hd
  subst hduv; congr 1; funext i; exact hf i.1 i.2 i.2

private lemma stdTourVert_snd_eq {k : ℕ} {u v : StdTourVert k} (h : u = v)
    {i : ℕ} (hiu : i < u.1.1) (hiv : i < v.1.1) : u.2 ⟨i, hiu⟩ = v.2 ⟨i, hiv⟩ := by
  subst h; rfl

/-- The canonical root (sink) vertex `⟨⟨0, _⟩, Fin.elim0⟩` of `StdTourVert k`. -/
def stdSink (k : ℕ) : StdTourVert k := ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩

/-- Definitional expansion of `stdSink`. -/
theorem stdSink_def (k : ℕ) :
    stdSink k = ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ := by rfl

private lemma stdSink_fst_val (k : ℕ) : (stdSink k).1.1 = 0 := rfl

private def stdParent {k : ℕ} (v : StdTourVert k) : StdTourVert k :=
  ⟨⟨v.1.1 - 1, by have := v.1.2; omega⟩,
   fun i ↦ v.2 ⟨i.1, by have hi := i.2; dsimp at hi; omega⟩⟩

private lemma stdParent_fst_val {k : ℕ} (v : StdTourVert k) : (stdParent v).1.1 = v.1.1 - 1 := rfl

/-- The canonical `2^k`-player standard single-elimination tournament, where a vertex at level
`d + 1` plays into its length-`d` prefix at level `d`. -/
def standardTournament (k : ℕ) : Digraph (StdTourVert k) where
  Adj u v := ∃ _ : u.1.1 = v.1.1 + 1, ∀ i : Fin v.1.1, u.2 ⟨i.1, by omega⟩ = v.2 i

/-- Definitional expansion of `standardTournament`. -/
theorem standardTournament_def (k : ℕ) :
    standardTournament k =
      { Adj := fun u v : StdTourVert k ↦
          ∃ _ : u.1.1 = v.1.1 + 1, ∀ i : Fin v.1.1, u.2 ⟨i.1, by omega⟩ = v.2 i } := by rfl

/-- Adjacency characterization for `standardTournament`. -/
@[simp, grind =] theorem standardTournament_adj {k : ℕ} {u v : StdTourVert k} :
    (standardTournament k).Adj u v ↔
      ∃ _ : u.1.1 = v.1.1 + 1, ∀ i : Fin v.1.1, u.2 ⟨i.1, by omega⟩ = v.2 i := by rfl

/-- Sink characterization for `standardTournament`. -/
theorem standardTournament_isSink_iff {k : ℕ} {v : StdTourVert k} :
    (standardTournament k).IsSink v ↔ v = stdSink k := by
  refine ⟨fun hv ↦ ?_, fun hv w hw ↦ ?_⟩
  · have hv0 : v.1.1 = 0 := by
      by_contra hne
      exact hv (stdParent v)
        (standardTournament_adj.mpr ⟨by rw [stdParent_fst_val]; omega, fun _ ↦ rfl⟩)
    exact stdTourVert_ext hv0 fun i hi _ ↦ by omega
  · rw [hv, standardTournament_adj] at hw; obtain ⟨h, _⟩ := hw; rw [stdSink_fst_val] at h; omega

/-- Source (player) characterization for `standardTournament`. -/
theorem standardTournament_isSource_iff {k : ℕ} {v : StdTourVert k} :
    (standardTournament k).IsSource v ↔ v.1.1 = k := by
  refine ⟨fun hv ↦ ?_, fun hv u hu ↦ ?_⟩
  · by_contra hne
    have hlt : v.1.1 < k := by have := v.1.2; omega
    let u : StdTourVert k :=
      ⟨⟨v.1.1 + 1, by omega⟩, fun i ↦ if h : i.1 < v.1.1 then v.2 ⟨i.1, h⟩ else false⟩
    exact hv u (standardTournament_adj.mpr ⟨rfl, fun i ↦ by dsimp [u]; simp [i.2]⟩)
  · obtain ⟨hu1, _⟩ := standardTournament_adj.mp hu; have := u.1.2; omega

private lemma inNeighbors_standardTournament_eq_pair {k : ℕ} {v : StdTourVert k}
    (hlt : v.1.1 < k) :
    ∃ u₁ u₂ : StdTourVert k, u₁ ≠ u₂ ∧ inNeighbors (standardTournament k) v = {u₁, u₂} := by
  let extChild : Bool → StdTourVert k := fun b ↦
    ⟨⟨v.1.1 + 1, by omega⟩, fun i ↦ if h : i.1 < v.1.1 then v.2 ⟨i.1, h⟩ else b⟩
  have hne : extChild false ≠ extChild true := by
    intro heq
    have h := stdTourVert_snd_eq heq (i := v.1.1)
      (by dsimp [extChild]; omega) (by dsimp [extChild]; omega)
    simp [extChild] at h
  refine ⟨extChild false, extChild true, hne, ?_⟩
  ext u
  simp only [mem_inNeighbors_iff, standardTournament_adj, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hu1, hu2⟩ ↦ ?_, fun hu ↦ ?_⟩
  · let b := u.2 ⟨v.1.1, by omega⟩
    have heq : u = extChild b := stdTourVert_ext hu1 fun i _ hiv ↦ by
      dsimp [extChild]
      by_cases hi : i < v.1.1
      · simp only [hi, ↓reduceDIte]; exact hu2 ⟨i, hi⟩
      · have hiv' : i < v.1.1 + 1 := hiv
        have hiv_eq : i = v.1.1 := by omega
        subst hiv_eq; simp [b]
    rcases Bool.dichotomy b with hb | hb <;> simp [heq, hb]
  · rcases hu with rfl | rfl <;> exact ⟨rfl, fun i ↦ by dsimp [extChild]; simp [i.2]⟩

private lemma inDegree_standardTournament_of_not_isSource {k : ℕ} {v : StdTourVert k}
    (hv : ¬ (standardTournament k).IsSource v) : (standardTournament k).inDegree v = 2 := by
  have hne : v.1.1 ≠ k := mt standardTournament_isSource_iff.mpr hv
  have hlt : v.1.1 < k := by have := v.1.2; omega
  obtain ⟨u₁, u₂, hu₁₂, hin⟩ := inNeighbors_standardTournament_eq_pair hlt
  rw [← card_inNeighbors, hin, Finset.card_pair hu₁₂]

/-- For every `k : ℕ`, `standardTournament k` is a single-elimination tournament. -/
theorem isSingleEliminationTournament_standardTournament (k : ℕ) :
    IsSingleEliminationTournament (standardTournament k) := by
  classical
  refine ⟨⟨stdSink k, standardTournament_isSink_iff.mpr rfl,
      fun _ hz ↦ standardTournament_isSink_iff.mp hz⟩, ?_, ?_, ?_⟩
  · intro v hv
    have hv0 : v.1.1 ≠ 0 := fun h0 ↦
      hv (standardTournament_isSink_iff.mpr (stdTourVert_ext h0 fun i hi _ ↦ by omega))
    have hout : outNeighbors (standardTournament k) v = {stdParent v} := by
      ext w; simp only [mem_outNeighbors_iff, standardTournament_adj, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2⟩ ↦ stdTourVert_ext (by rw [stdParent_fst_val]; omega)
        fun i hiw _ ↦ (h2 ⟨i, hiw⟩).symm, fun hw ↦ ?_⟩
      subst hw; exact ⟨by rw [stdParent_fst_val]; omega, fun _ ↦ rfl⟩
    rw [← card_outNeighbors, hout, Finset.card_singleton]
  · intro v htr
    have hstep : ∀ x y : StdTourVert k, (standardTournament k).Adj x y → y.1.1 < x.1.1 :=
      fun x y hxy ↦ by obtain ⟨h, _⟩ := standardTournament_adj.mp hxy; omega
    have htr_lt : ∀ {x y : StdTourVert k},
        TransGen (standardTournament k).Adj x y → y.1.1 < x.1.1 := fun hp ↦ by
      induction hp with
      | single hxy => exact hstep _ _ hxy
      | tail _ hyz ih => exact Nat.lt_trans (hstep _ _ hyz) ih
    exact Nat.lt_irrefl v.1.1 (htr_lt htr)
  · intro v; by_cases hv : (standardTournament k).IsSource v
    · rw [isSource_iff_inDegree_eq_zero.mp hv]; omega
    · rw [inDegree_standardTournament_of_not_isSource hv]; omega

/-- The unique sink of `standardTournament k` is `stdSink k`. -/
@[simp] theorem standardTournament_sink (k : ℕ) :
    (isSingleEliminationTournament_standardTournament k).sink = stdSink k := by
  symm
  exact (isSingleEliminationTournament_standardTournament k).eq_sink_of_isSink
    (standardTournament_isSink_iff.mpr rfl)

/-- A standard tournament `standardTournament k` has `2 ^ k` players. -/
theorem card_players_standardTournament (k : ℕ) :
    (players (standardTournament k)).card = 2 ^ k := by
  let e : players (standardTournament k) ≃ (Fin k → Bool) :=
    { toFun := fun a i ↦
        have ha : a.1.1.1 = k := standardTournament_isSource_iff.mp (mem_players_iff.mp a.2)
        a.1.2 ⟨i.1, by omega⟩
      invFun := fun f ↦
        ⟨⟨Fin.last k, f⟩, mem_players_iff.mpr (standardTournament_isSource_iff.mpr rfl)⟩
      left_inv := fun a ↦ Subtype.ext <| by
        have ha : a.1.1.1 = k := standardTournament_isSource_iff.mp (mem_players_iff.mp a.2)
        exact stdTourVert_ext (by simpa using ha.symm) fun i _ _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma sum_two_pow_range (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.pow_succ]; have := @Nat.one_le_two_pow n; omega

/-- The total number of vertices of `standardTournament k` is `2 ^ (k + 1) - 1`. -/
theorem card_stdTourVert (k : ℕ) : Fintype.card (StdTourVert k) = 2 ^ (k + 1) - 1 := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ 2 ^ d) (k + 1), sum_two_pow_range]

/-- A standard tournament `standardTournament k` has `2 ^ k - 1` match vertices. -/
theorem card_matchVertices_standardTournament (k : ℕ) :
    (matchVertices (standardTournament k)).card = 2 ^ k - 1 := by
  have h := card_players_add_card_matchVertices (standardTournament k)
  rw [card_players_standardTournament, card_stdTourVert, Nat.pow_succ] at h
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

/-- Reachability characterization in `standardTournament k`: `u` reaches `v` iff `v` is a
prefix of `u`. -/
theorem standardTournament_reflTransGen_iff {k : ℕ} {u v : StdTourVert k} :
    ReflTransGen (standardTournament k).Adj u v ↔
      ∃ _ : v.1.1 ≤ u.1.1, ∀ i : Fin v.1.1, u.2 ⟨i.1, by omega⟩ = v.2 i := by
  refine ⟨fun h ↦ ?_, fun ⟨hle, hpref⟩ ↦ ?_⟩
  · induction h with
    | refl => exact ⟨le_rfl, fun _ ↦ rfl⟩
    | @tail w y _ hwy ih =>
      obtain ⟨hle_w, hpref_w⟩ := ih
      obtain ⟨h1, h2⟩ := standardTournament_adj.mp hwy
      refine ⟨by omega, fun i ↦ ?_⟩
      have hiw : i.1 < w.1.1 := by rw [h1]; exact Nat.lt_succ_of_lt i.2
      exact (hpref_w ⟨i.1, hiw⟩).trans (h2 i)
  · have haux : ∀ (d : ℕ) (u : StdTourVert k),
        u.1.1 - v.1.1 = d → ∀ (hle' : v.1.1 ≤ u.1.1),
        (∀ i : Fin v.1.1, u.2 ⟨i.1, by omega⟩ = v.2 i) →
        ReflTransGen (standardTournament k).Adj u v := by
      intro d; induction d with
      | zero =>
        intro u hd hle' hpref'
        rw [stdTourVert_ext (by omega) fun i _ hiv ↦ hpref' ⟨i, hiv⟩]
      | succ d ih =>
        intro u hd hle' hpref'
        have hadj : (standardTournament k).Adj u (stdParent u) :=
          standardTournament_adj.mpr ⟨by rw [stdParent_fst_val]; omega, fun _ ↦ rfl⟩
        exact ReflTransGen.head hadj (ih (stdParent u) (by rw [stdParent_fst_val]; omega)
          (by rw [stdParent_fst_val]; omega) fun i ↦ hpref' i)
    exact haux (u.1.1 - v.1.1) u rfl hle hpref

/-- The semifinal root vertex at level `1` of `standardTournament (k + 1)` with bit `b`. -/
def stdHalfRoot (k : ℕ) (b : Bool) : StdTourVert (k + 1) :=
  ⟨⟨1, by omega⟩, fun _ ↦ b⟩

/-- Definitional expansion of `stdHalfRoot`. -/
theorem stdHalfRoot_def (k : ℕ) (b : Bool) :
    stdHalfRoot k b = ⟨⟨1, by omega⟩, fun _ ↦ b⟩ := by rfl

private lemma stdHalfRoot_fst_val (k : ℕ) (b : Bool) : (stdHalfRoot k b).1.1 = 1 := rfl

private lemma stdHalfRoot_snd_zero (k : ℕ) (b : Bool) :
    (stdHalfRoot k b).2 ⟨0, by rw [stdHalfRoot_fst_val]; omega⟩ = b := rfl

private lemma mem_subtournament_stdHalfRoot_iff {k : ℕ} {b : Bool} {v : StdTourVert (k + 1)} :
    reachingPlayers (standardTournament (k + 1)) v ⊆
      reachingPlayers (standardTournament (k + 1)) (stdHalfRoot k b) ↔
    ∃ h : 1 ≤ v.1.1, v.2 ⟨0, h⟩ = b := by
  rw [(isSingleEliminationTournament_standardTournament (k + 1)).reachingPlayers_subset_iff,
    standardTournament_reflTransGen_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [stdHalfRoot_fst_val] using h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · simpa [stdHalfRoot_snd_zero] using h2 ⟨0, by rw [stdHalfRoot_fst_val]; omega⟩
  · refine ⟨by simpa [stdHalfRoot_fst_val] using h1, fun i ↦ ?_⟩
    have hi_eq : i = ⟨0, by rw [stdHalfRoot_fst_val]; omega⟩ :=
      Fin.ext (Nat.lt_one_iff.mp i.2)
    rw [hi_eq, stdHalfRoot_snd_zero]; exact h2

private def stdLiftVert {k : ℕ} (b : Bool) (x : StdTourVert k) : StdTourVert (k + 1) :=
  ⟨⟨x.1.1 + 1, by omega⟩, fun i ↦
    if h : i.1 = 0 then b else x.2 ⟨i.1 - 1, by have hi := i.2; dsimp at hi; omega⟩⟩

private def stdDropVert {k : ℕ} (v : StdTourVert (k + 1)) : StdTourVert k :=
  ⟨⟨v.1.1 - 1, by have := v.1.2; omega⟩,
   fun i ↦ v.2 ⟨i.1 + 1, by have hi := i.2; dsimp at hi; omega⟩⟩

private lemma stdLiftVert_fst_val {k : ℕ} (b : Bool) (x : StdTourVert k) :
    (stdLiftVert b x).1.1 = x.1.1 + 1 := rfl

private lemma stdDropVert_fst_val {k : ℕ} (v : StdTourVert (k + 1)) :
    (stdDropVert v).1.1 = v.1.1 - 1 := rfl

private lemma stdLiftVert_snd_zero {k : ℕ} (b : Bool) (x : StdTourVert k) :
    (stdLiftVert b x).2 ⟨0, by rw [stdLiftVert_fst_val]; omega⟩ = b := by simp [stdLiftVert]

private lemma stdLiftVert_snd_apply {k : ℕ} (b : Bool) (x : StdTourVert k)
    (i : Fin (stdLiftVert b x).1.1) :
    (stdLiftVert b x).2 i =
      if h : i.1 = 0 then b
      else x.2 ⟨i.1 - 1, by have hi : i.1 < x.1.1 + 1 := i.2; omega⟩ := rfl

private lemma stdDropVert_stdLiftVert {k : ℕ} (b : Bool) (x : StdTourVert k) :
    stdDropVert (stdLiftVert b x) = x := by
  refine stdTourVert_ext (by rw [stdDropVert_fst_val, stdLiftVert_fst_val]; omega) fun i _ _ ↦ ?_
  dsimp [stdDropVert]; rw [stdLiftVert_snd_apply]; simp

private lemma stdLiftVert_stdDropVert {k : ℕ} {v : StdTourVert (k + 1)} (hv : 1 ≤ v.1.1) :
    stdLiftVert (v.2 ⟨0, hv⟩) (stdDropVert v) = v := by
  refine stdTourVert_ext (by rw [stdLiftVert_fst_val, stdDropVert_fst_val]; omega) fun i hi _ ↦ ?_
  rw [stdLiftVert_snd_apply]
  split_ifs with hi0
  · subst hi0; rfl
  · dsimp [stdDropVert] at *; dsimp at hi0; exact congrArg v.2 (Fin.ext (by dsimp; omega))

private lemma stdLiftVert_inj {k : ℕ} {b₁ b₂ : Bool} {x₁ x₂ : StdTourVert k} :
    stdLiftVert b₁ x₁ = stdLiftVert b₂ x₂ ↔ b₁ = b₂ ∧ x₁ = x₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hb, hx⟩ ↦ by subst hb hx; rfl⟩
  have hb : b₁ = b₂ := by
    have h0 := stdTourVert_snd_eq heq (i := 0)
      (by rw [stdLiftVert_fst_val]; omega) (by rw [stdLiftVert_fst_val]; omega)
    rwa [stdLiftVert_snd_zero, stdLiftVert_snd_zero] at h0
  subst hb
  exact ⟨rfl, by rw [← stdDropVert_stdLiftVert b₁ x₁, ← stdDropVert_stdLiftVert b₁ x₂, heq]⟩

private lemma stdLiftVert_adj_iff {k : ℕ} (b : Bool) (x y : StdTourVert k) :
    (standardTournament (k + 1)).Adj (stdLiftVert b x) (stdLiftVert b y) ↔
      (standardTournament k).Adj x y := by
  rw [standardTournament_adj, standardTournament_adj]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [stdLiftVert_fst_val, stdLiftVert_fst_val] at h1; omega,
      fun i ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [stdLiftVert_fst_val, stdLiftVert_fst_val]; omega, fun i ↦ ?_⟩⟩
  · have hi := h2 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    rw [stdLiftVert_snd_apply, stdLiftVert_snd_apply] at hi; simpa using hi
  · rw [stdLiftVert_snd_apply, stdLiftVert_snd_apply]
    split_ifs with hi0
    · rfl
    · have hi : i.1 < (stdLiftVert b y).1.1 := i.2
      have hy := stdLiftVert_fst_val b y
      dsimp at hi0; exact h2 ⟨i.1 - 1, by omega⟩

private lemma stdLiftVert_isSource_iff {k : ℕ} (b : Bool) (x : StdTourVert k) :
    (standardTournament (k + 1)).IsSource (stdLiftVert b x) ↔
      (standardTournament k).IsSource x := by
  simp only [standardTournament_isSource_iff, stdLiftVert_fst_val]; omega

/-- Canonical isomorphism between the half-subtournament at `stdHalfRoot k b` of
`standardTournament (k + 1)` and `standardTournament k`. -/
noncomputable def standardTournamentSubIso (k : ℕ) (b : Bool) :
    (subtournament (standardTournament (k + 1)) (stdHalfRoot k b)).Iso
      (standardTournament k) where
  toFun v := stdDropVert v.1
  invFun x :=
    ⟨stdLiftVert b x, mem_subtournament_stdHalfRoot_iff.mpr
      ⟨by rw [stdLiftVert_fst_val]; omega, stdLiftVert_snd_zero b x⟩⟩
  left_inv v := Subtype.ext <| by
    have hv := mem_subtournament_stdHalfRoot_iff.mp v.2
    calc stdLiftVert b (stdDropVert v.1)
        = stdLiftVert (v.1.2 ⟨0, hv.1⟩) (stdDropVert v.1) := by rw [hv.2]
      _ = v.1 := stdLiftVert_stdDropVert hv.1
  right_inv x := stdDropVert_stdLiftVert b x
  map_rel_iff' {u v} := by
    have hu := mem_subtournament_stdHalfRoot_iff.mp u.2
    have hv := mem_subtournament_stdHalfRoot_iff.mp v.2
    have hu_eq : u.1 = stdLiftVert b (stdDropVert u.1) := by
      conv_lhs => rw [← stdLiftVert_stdDropVert hu.1, hu.2]
    have hv_eq : v.1 = stdLiftVert b (stdDropVert v.1) := by
      conv_lhs => rw [← stdLiftVert_stdDropVert hv.1, hv.2]
    change (standardTournament k).Adj (stdDropVert u.1) (stdDropVert v.1) ↔
      (subtournament (standardTournament (k + 1)) (stdHalfRoot k b)).Adj u v
    rw [subtournament_adj]; conv_rhs => rw [hu_eq, hv_eq, stdLiftVert_adj_iff]

private lemma standardTournamentSubIso_apply (k : ℕ) (b : Bool)
    (v : SubtournamentVertex (standardTournament (k + 1)) (stdHalfRoot k b)) :
    standardTournamentSubIso k b v = stdDropVert v.1 := rfl

private lemma standardTournamentSubIso_symm_val (k : ℕ) (b : Bool) (x : StdTourVert k) :
    ((standardTournamentSubIso k b).symm x).1 = stdLiftVert b x := rfl

private noncomputable def stdProdToBracket {k : ℕ}
    (p : Bracket (standardTournament k) × Bracket (standardTournament k) × Bool) :
    Bracket (standardTournament (k + 1)) where
  toFun v :=
    if _ : v.1.1 = 0 then stdLiftVert p.2.2 ((if p.2.2 then p.2.1 else p.1) (stdSink k))
    else
      let b' := v.2 ⟨0, by omega⟩
      stdLiftVert b' ((if b' then p.2.1 else p.1) (stdDropVert v))
  isSource_apply' v := by
    by_cases hv : v.1.1 = 0 <;> simp only [hv, ↓reduceDIte] <;>
      exact (stdLiftVert_isSource_iff _ _).mpr (Bracket.isSource_apply _ _)
  map_source' v hv := by
    have hvk : v.1.1 = k + 1 := standardTournament_isSource_iff.mp hv
    have hv0 : v.1.1 ≠ 0 := by omega
    simp only [hv0, ↓reduceDIte]
    have hdrop_src : (standardTournament k).IsSource (stdDropVert v) := by
      rw [standardTournament_isSource_iff, stdDropVert_fst_val, hvk]; omega
    rw [Bracket.map_source _ hdrop_src]; exact stdLiftVert_stdDropVert (by omega)
  exists_adj_apply_eq' u hu := by
    by_cases hu0 : u.1.1 = 0
    · have hu_eq : u = stdSink (k + 1) := stdTourVert_ext hu0 fun i hi _ ↦ by omega
      let w := stdHalfRoot k p.2.2
      have hwu : (standardTournament (k + 1)).Adj w u := by
        rw [hu_eq, standardTournament_adj]
        exact ⟨by rw [stdHalfRoot_fst_val, stdSink_fst_val], fun i ↦ Fin.elim0 i⟩
      have hw0 : w.1.1 ≠ 0 := by rw [stdHalfRoot_fst_val]; omega
      have hdrop_w : stdDropVert w = stdSink k :=
        stdTourVert_ext (by rw [stdDropVert_fst_val, stdHalfRoot_fst_val, stdSink_fst_val])
          fun i hi _ ↦ by rw [stdDropVert_fst_val, stdHalfRoot_fst_val] at hi; omega
      refine ⟨w, hwu, ?_⟩
      simp only [hu0, ↓reduceDIte, hw0]; rw [stdHalfRoot_snd_zero, hdrop_w]
    · let b' := u.2 ⟨0, by omega⟩
      have huk : u.1.1 < k + 1 := by
        have := u.1.2
        have hne : u.1.1 ≠ k + 1 := fun h ↦ hu (standardTournament_isSource_iff.mpr h)
        omega
      have hu_ns : ¬ (standardTournament k).IsSource (stdDropVert u) := by
        rw [standardTournament_isSource_iff, stdDropVert_fst_val]; omega
      obtain ⟨w', hw'u', heq'⟩ := (if b' then p.2.1 else p.1).exists_adj_apply_eq hu_ns
      let w := stdLiftVert b' w'
      have hwu : (standardTournament (k + 1)).Adj w u := by
        rw [← stdLiftVert_stdDropVert (v := u) (by omega), stdLiftVert_adj_iff]; exact hw'u'
      have hw0 : w.1.1 ≠ 0 := by dsimp [w]; rw [stdLiftVert_fst_val]; omega
      refine ⟨w, hwu, ?_⟩
      simp only [hu0, ↓reduceDIte, hw0]; rw [stdLiftVert_snd_zero]
      dsimp [w]; rw [stdDropVert_stdLiftVert]; exact congrArg (stdLiftVert b') heq'

private noncomputable def stdBracketToProd {k : ℕ}
    (B : Bracket (standardTournament (k + 1))) :
    Bracket (standardTournament k) × Bracket (standardTournament k) × Bool :=
  let hS := isSingleEliminationTournament_standardTournament (k + 1)
  have hs_k : (B (stdSink (k + 1))).1.1 = k + 1 :=
    standardTournament_isSource_iff.mp (B.isSource_apply (stdSink (k + 1)))
  ((B.restrictSubtournament hS (stdHalfRoot k false)).mapIso (standardTournamentSubIso k false),
   (B.restrictSubtournament hS (stdHalfRoot k true)).mapIso (standardTournamentSubIso k true),
   (B (stdSink (k + 1))).2 ⟨0, by omega⟩)

/-- Canonical product equivalence decomposing a bracket on `standardTournament (k + 1)` into
the left and right sub-brackets on `standardTournament k` together with the final winner bit. -/
noncomputable def standardTournamentBracketEquivProd (k : ℕ) :
    Bracket (standardTournament (k + 1)) ≃
      Bracket (standardTournament k) × Bracket (standardTournament k) × Bool where
  toFun := stdBracketToProd
  invFun := stdProdToBracket
  left_inv B := by
    let hS := isSingleEliminationTournament_standardTournament (k + 1)
    apply Bracket.ext; funext v
    by_cases hv : v.1.1 = 0
    · have hv_eq : v = stdSink (k + 1) := stdTourVert_ext hv fun i hi _ ↦ by omega
      subst hv_eq; dsimp [stdProdToBracket, stdBracketToProd]
      simp only [stdSink_fst_val, ↓reduceDIte]
      have hs_k : (B (stdSink (k + 1))).1.1 = k + 1 :=
        standardTournament_isSource_iff.mp (B.isSource_apply (stdSink (k + 1)))
      have hsub_step : ∀ (b : Bool), (B (stdSink (k + 1))).2 ⟨0, by omega⟩ = b →
          stdLiftVert b (((B.restrictSubtournament hS (stdHalfRoot k b)).mapIso
            (standardTournamentSubIso k b)) (stdSink k)) = B (stdSink (k + 1)) := fun b hb ↦ by
        have hB_mem : B (stdSink (k + 1)) ∈
            reachingPlayers (standardTournament (k + 1)) (stdHalfRoot k b) := by
          rw [← Finset.singleton_subset_iff, ← reachingPlayers_of_isSource (B.isSource_apply _)]
          exact mem_subtournament_stdHalfRoot_iff.mpr ⟨by omega, hb⟩
        have hsub_v : reachingPlayers (standardTournament (k + 1)) (stdHalfRoot k b) ⊆
            reachingPlayers (standardTournament (k + 1)) (stdSink (k + 1)) := by
          rw [← standardTournament_sink (k + 1), hS.reachingPlayers_sink]
          exact reachingPlayers_subset_players _ _
        have hBz := hS.bracket_apply_eq_of_reachingPlayers_subset B hB_mem hsub_v
        have hsymm_sink :
            ((standardTournamentSubIso k b).symm (stdSink k)).1 = stdHalfRoot k b := by
          rw [standardTournamentSubIso_symm_val]
          refine stdTourVert_ext (by rw [stdLiftVert_fst_val, stdSink_fst_val, stdHalfRoot_fst_val])
            fun i hi _ ↦ by
              have hi0 : i = 0 := by rw [stdLiftVert_fst_val, stdSink_fst_val] at hi; omega
              subst hi0; rw [stdLiftVert_snd_zero, stdHalfRoot_snd_zero]
        rw [Bracket.mapIso_apply, standardTournamentSubIso_apply]
        change stdLiftVert b (stdDropVert (B.restrictSubtournament hS (stdHalfRoot k b)
          ((standardTournamentSubIso k b).symm (stdSink k))).1) = _
        rw [Bracket.restrictSubtournament_apply, hsymm_sink, hBz]
        conv_rhs => rw [← stdLiftVert_stdDropVert (v := B (stdSink (k + 1))) (by omega), hb]
      cases hb : (B (stdSink (k + 1))).2 ⟨0, by omega⟩ <;> simpa [hb] using hsub_step _ hb
    · dsimp [stdProdToBracket, stdBracketToProd]; simp only [hv, ↓reduceDIte]
      have hBv_step : ∀ (b : Bool), v.2 ⟨0, by omega⟩ = b →
          stdLiftVert b (((B.restrictSubtournament hS (stdHalfRoot k b)).mapIso
            (standardTournamentSubIso k b)) (stdDropVert v)) = B v := fun b hb ↦ by
        have hBv_sub : reachingPlayers (standardTournament (k + 1)) (B v) ⊆
            reachingPlayers (standardTournament (k + 1)) (stdHalfRoot k b) := by
          rw [reachingPlayers_of_isSource (B.isSource_apply v), Finset.singleton_subset_iff]
          exact (mem_subtournament_stdHalfRoot_iff.mpr ⟨by omega, hb⟩)
            (hS.bracket_apply_mem_reachingPlayers B v)
        obtain ⟨hBv1, hBv_bit⟩ := mem_subtournament_stdHalfRoot_iff.mp hBv_sub
        have hv_lift : stdLiftVert b (stdDropVert v) = v := by
          rw [← hb]; exact stdLiftVert_stdDropVert (by omega)
        rw [Bracket.mapIso_apply, standardTournamentSubIso_apply]
        change stdLiftVert b (stdDropVert (B.restrictSubtournament hS (stdHalfRoot k b)
          ((standardTournamentSubIso k b).symm (stdDropVert v))).1) = _
        rw [Bracket.restrictSubtournament_apply, standardTournamentSubIso_symm_val, hv_lift]
        conv_rhs => rw [← stdLiftVert_stdDropVert hBv1, hBv_bit]
      cases hb : v.2 ⟨0, by omega⟩ <;> simpa [hb] using hBv_step _ hb
  right_inv p := by
    rcases p with ⟨Bf, Bt, b⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Bracket.ext; funext x; dsimp [stdBracketToProd, stdProdToBracket]
      rw [standardTournamentSubIso_apply, Bracket.restrictSubtournament_apply,
        standardTournamentSubIso_symm_val]
      have hx0 : (stdLiftVert false x).1.1 ≠ 0 := by rw [stdLiftVert_fst_val]; omega
      simp only [hx0, ↓reduceDIte, stdLiftVert_snd_zero, Bool.false_eq_true, ↓reduceIte,
        stdDropVert_stdLiftVert]
    · apply Bracket.ext; funext x; dsimp [stdBracketToProd, stdProdToBracket]
      rw [standardTournamentSubIso_apply, Bracket.restrictSubtournament_apply,
        standardTournamentSubIso_symm_val]
      have hx0 : (stdLiftVert true x).1.1 ≠ 0 := by rw [stdLiftVert_fst_val]; omega
      simp only [hx0, ↓reduceDIte, stdLiftVert_snd_zero, ↓reduceIte, stdDropVert_stdLiftVert]
    · dsimp [stdBracketToProd, stdProdToBracket]
      simp only [stdSink_fst_val]; exact stdLiftVert_snd_zero b _

private lemma standardTournamentBracketEquivProd_symm_sink {k : ℕ}
    (Bf Bt : Bracket (standardTournament k)) (b : Bool) :
    (standardTournamentBracketEquivProd k).symm (Bf, Bt, b) (stdSink (k + 1)) =
      stdLiftVert b ((if b then Bt else Bf) (stdSink k)) := by
  dsimp [standardTournamentBracketEquivProd, stdProdToBracket]
  simp only [stdSink_fst_val, ↓reduceDIte]

private lemma subsingleton_bracket_zero : Subsingleton (Bracket (standardTournament 0)) :=
  ⟨fun B₁ B₂ ↦ by
    apply Bracket.ext; funext v
    have hv0 : v.1.1 = 0 := by have := v.1.2; omega
    have hs : (standardTournament 0).IsSource v := standardTournament_isSource_iff.mpr hv0
    rw [B₁.map_source hs, B₂.map_source hs]⟩

/-- `standardTournament k` has `2 ^ (2 ^ k - 1)` brackets. -/
theorem card_bracket_standardTournament (k : ℕ) :
    Fintype.card (Bracket (standardTournament k)) = 2 ^ (2 ^ k - 1) := by
  induction k with
  | zero =>
    have hsub := subsingleton_bracket_zero
    obtain ⟨B₀⟩ := (isSingleEliminationTournament_standardTournament 0).nonempty_bracket
    rw [Fintype.card_eq_one_iff.mpr ⟨B₀, fun B ↦ hsub.elim B B₀⟩]; norm_num
  | succ k ih =>
    rw [Fintype.card_congr (standardTournamentBracketEquivProd k), Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, ih, ← mul_assoc, ← pow_add, ← Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; congr 1; rw [Nat.pow_succ]; omega

private lemma card_filter_eq_card_subtype {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (@Finset.filter α p _ Finset.univ).card = Fintype.card {a : α // p a} := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

private noncomputable def winnerCountSuccEquiv {k : ℕ} (a : StdTourVert (k + 1))
    (ha : a.1.1 = k + 1) :
    {B : Bracket (standardTournament (k + 1)) // B (stdSink (k + 1)) = a} ≃
      {B' : Bracket (standardTournament k) // B' (stdSink k) = stdDropVert a} ×
        Bracket (standardTournament k) :=
  let e := standardTournamentBracketEquivProd k
  let b₀ : Bool := a.2 ⟨0, by omega⟩
  have ha_eq : a = stdLiftVert b₀ (stdDropVert a) := (stdLiftVert_stdDropVert (by omega)).symm
  have heq_sink : ∀ B : Bracket (standardTournament (k + 1)), B (stdSink (k + 1)) = a ↔
      (e B).2.2 = b₀ ∧ (if b₀ then (e B).2.1 else (e B).1) (stdSink k) = stdDropVert a := by
    intro B; rcases h_e : e B with ⟨Bf, Bt, b⟩
    have hB_eq : B = e.symm (Bf, Bt, b) := by rw [← h_e]; exact (e.left_inv B).symm
    change B (stdSink (k + 1)) = a ↔ _; conv_lhs => rw [hB_eq, ha_eq]
    dsimp [e]; rw [standardTournamentBracketEquivProd_symm_sink, stdLiftVert_inj]
    exact ⟨fun ⟨hb, hx⟩ ↦ ⟨hb, hb ▸ hx⟩, fun ⟨hb, hx⟩ ↦ ⟨hb, hb ▸ hx⟩⟩
  { toFun := fun ⟨B, hB⟩ ↦
      have hp := (heq_sink B).mp hB
      if hb : b₀ then (⟨(e B).2.1, by simpa [hb] using hp.2⟩, (e B).1)
      else (⟨(e B).1, by simpa [hb] using hp.2⟩, (e B).2.1)
    invFun := fun ⟨⟨Bw, hBw⟩, Bo⟩ ↦
      if hb : b₀ then
        ⟨e.symm (Bo, Bw, true), (heq_sink _).mpr ⟨by simp [e, hb], by simp [e, hb, hBw]⟩⟩
      else
        ⟨e.symm (Bw, Bo, false), (heq_sink _).mpr
          ⟨by simp [e, Bool.eq_false_iff.mpr hb], by simp [e, hb, hBw]⟩⟩
    left_inv := fun ⟨B, hB⟩ ↦ Subtype.ext <| by
      have hp := (heq_sink B).mp hB
      split_ifs with hb
      · exact (congrArg e.symm (Prod.ext rfl (Prod.ext rfl (hb.symm.trans hp.1.symm)) :
          ((e B).1, (e B).2.1, true) = e B)).trans (e.symm_apply_apply B)
      · exact (congrArg e.symm (Prod.ext rfl (Prod.ext rfl
          ((Bool.eq_false_iff.mpr hb).symm.trans hp.1.symm)) :
          ((e B).1, (e B).2.1, false) = e B)).trans (e.symm_apply_apply B)
    right_inv := fun ⟨⟨Bw, hBw⟩, Bo⟩ ↦ by split_ifs with hb <;> simp [e] }

/-- In `standardTournament k`, every player `a ∈ P(S)` wins the championship match in exactly
`2 ^ (2 ^ k - 1 - k)` brackets. -/
theorem winnerCount_standardTournament :
    ∀ (k : ℕ) {a : StdTourVert k}, a ∈ players (standardTournament k) →
      winnerCount (isSingleEliminationTournament_standardTournament k) a = 2 ^ (2 ^ k - 1 - k)
  | 0, a, ha => by
    classical
    have ha_eq : a = stdSink 0 := stdTourVert_ext
      (standardTournament_isSource_iff.mp (mem_players_iff.mp ha)) fun i hi _ ↦ by omega
    subst ha_eq; have hsub := subsingleton_bracket_zero
    obtain ⟨B₀⟩ := (isSingleEliminationTournament_standardTournament 0).nonempty_bracket
    have h1 : Fintype.card {B : Bracket (standardTournament 0) // B (stdSink 0) = stdSink 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨B₀, B₀.map_source
        (standardTournament_isSource_iff.mpr (stdSink_fst_val 0))⟩,
        fun ⟨B, _⟩ ↦ Subtype.ext (hsub.elim B B₀)⟩
    rw [winnerCount_def, card_filter_eq_card_subtype, standardTournament_sink]; convert h1
  | k + 1, a, ha => by
    classical
    have ha_k : a.1.1 = k + 1 := standardTournament_isSource_iff.mp (mem_players_iff.mp ha)
    have ha' : stdDropVert a ∈ players (standardTournament k) := by
      rw [mem_players_iff, standardTournament_isSource_iff, stdDropVert_fst_val, ha_k]; omega
    have h2 : Fintype.card {B' : Bracket (standardTournament k) // B' (stdSink k) = stdDropVert a} =
        winnerCount (isSingleEliminationTournament_standardTournament k) (stdDropVert a) := by
      rw [winnerCount_def, card_filter_eq_card_subtype, standardTournament_sink]
      congr 1; exact Subsingleton.elim _ _
    have h1 : Fintype.card {B : Bracket (standardTournament (k + 1)) // B (stdSink (k + 1)) = a} =
        2 ^ (2 ^ (k + 1) - 1 - (k + 1)) := by
      rw [Fintype.card_congr (winnerCountSuccEquiv a ha_k), Fintype.card_prod, h2,
        winnerCount_standardTournament k ha', card_bracket_standardTournament, ← pow_add]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have hlt : k < 2 ^ k := Nat.lt_two_pow_self
      rw [Nat.pow_succ]; congr 1; omega
    rw [winnerCount_def, card_filter_eq_card_subtype, standardTournament_sink]; convert h1

/-- In `standardTournament k`, every player `a ∈ P(S)` wins the finals with probability
`2⁻¹ ^ k` (`1 / (2 ^ k)`). -/
theorem winProb_standardTournament (k : ℕ) {a : StdTourVert k}
    (ha : a ∈ players (standardTournament k)) :
    winProb (isSingleEliminationTournament_standardTournament k) a = 1 / (2 ^ k : ℝ) := by
  rw [winProb_def, winnerCount_standardTournament k ha, card_bracket_standardTournament]
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have hreal : ((2 ^ (2 ^ k - 1) : ℕ) : ℝ) = ((2 ^ (2 ^ k - 1 - k) : ℕ) : ℝ) * (2 ^ k : ℝ) :=
    mod_cast (by rw [← pow_add]; congr 1; omega : 2 ^ (2 ^ k - 1) = 2 ^ (2 ^ k - 1 - k) * 2 ^ k)
  rw [hreal]
  have h1 : ((2 ^ (2 ^ k - 1 - k) : ℕ) : ℝ) ≠ 0 := (by positivity)
  have h2 : (2 ^ k : ℝ) ≠ 0 := (by positivity)
  field_simp

/-- In `standardTournament k`, `q_max = 1 / 2 ^ k`. -/
theorem qMax_standardTournament (k : ℕ) :
    qMax (isSingleEliminationTournament_standardTournament k) = 1 / (2 ^ k : ℝ) := by
  rw [qMax_def]
  refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ (winProb_standardTournament k ha).le) ?_
  obtain ⟨a, ha⟩ := (isSingleEliminationTournament_standardTournament k).players_nonempty
  exact (winProb_standardTournament k ha).symm.le.trans
    (Finset.le_sup' (winProb (isSingleEliminationTournament_standardTournament k)) ha)

end CanonicalStandardTournament

/-! ## Section 2: General Predicate `IsStandardTournament` & Tree Center Characterization -/

section IsStandardTournamentAndTree

/-- A digraph `S` is a *standard single-elimination tournament* if it is isomorphic to
`standardTournament k` for some `k : ℕ` (equivalently, a complete binary tree oriented toward its
center). -/
def IsStandardTournament {V : Type*} (S : Digraph V) : Prop :=
  ∃ k : ℕ, Nonempty (S.Iso (standardTournament k))

/-- Definitional expansion of `IsStandardTournament`. -/
theorem isStandardTournament_def {V : Type*} (S : Digraph V) :
    IsStandardTournament S = ∃ k : ℕ, Nonempty (S.Iso (standardTournament k)) := by rfl

/-- Characterization of `IsStandardTournament`. -/
theorem isStandardTournament_iff {V : Type*} {S : Digraph V} :
    IsStandardTournament S ↔ ∃ k : ℕ, Nonempty (S.Iso (standardTournament k)) := by rfl

/-- Every canonical `standardTournament k` satisfies `IsStandardTournament`. -/
@[simp] theorem isStandardTournament_standardTournament (k : ℕ) :
    IsStandardTournament (standardTournament k) := ⟨k, ⟨RelIso.refl _⟩⟩

/-- Transport `IsStandardTournament` along a digraph isomorphism. -/
theorem IsStandardTournament.iso {V W : Type*}
    {D : Digraph V} {E : Digraph W} (hD : IsStandardTournament D) (φ : D.Iso E) :
    IsStandardTournament E := let ⟨k, ⟨ψ⟩⟩ := hD; ⟨k, ⟨φ.symm.trans ψ⟩⟩

/-- Every standard single-elimination tournament is a single-elimination tournament. -/
theorem IsStandardTournament.isSingleEliminationTournament {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) : IsSingleEliminationTournament S :=
  let ⟨k, ⟨φ⟩⟩ := hS; (isSingleEliminationTournament_standardTournament k).iso φ.symm

/-- A standard single-elimination tournament has `2 ^ k` players for some `k : ℕ`. -/
theorem IsStandardTournament.card_players_eq_two_pow {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) : ∃ k : ℕ, (players S).card = 2 ^ k :=
  let ⟨k, ⟨φ⟩⟩ := hS; ⟨k, by rw [← iso_card_players_eq φ, card_players_standardTournament]⟩

/-- A standard single-elimination tournament with `n` players has `2 ^ (n - 1)` brackets. -/
theorem IsStandardTournament.card_bracket_eq {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) :
    Fintype.card (Bracket S) = 2 ^ ((players S).card - 1) := by
  obtain ⟨k, ⟨φ⟩⟩ := hS
  rw [Fintype.card_congr (Bracket.equivOfIso φ), card_bracket_standardTournament,
    ← iso_card_players_eq φ, card_players_standardTournament]

private lemma iso_winnerCount {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (hD : IsSingleEliminationTournament D) (hE : IsSingleEliminationTournament E)
    (φ : D.Iso E) (a : V) : winnerCount hE (φ a) = winnerCount hD a := by
  classical
  have hsink : φ hD.sink = hE.sink :=
    hE.eq_sink_of_isSink ((Digraph.Iso.isSink_iff φ).mpr hD.isSink_sink)
  let e : {B : Bracket D // B hD.sink = a} ≃ {C : Bracket E // C hE.sink = φ a} :=
    { toFun := fun ⟨B, hB⟩ ↦
        ⟨B.mapIso φ, by rw [Bracket.mapIso_apply, ← hsink, φ.symm_apply_apply, hB]⟩
      invFun := fun ⟨C, hC⟩ ↦ ⟨C.mapIso φ.symm, by
        rw [Bracket.mapIso_apply, ← hsink] at *
        simpa [φ.symm_apply_apply] using congrArg φ.symm hC⟩
      left_inv := fun ⟨B, _⟩ ↦ Subtype.ext (by ext v; simp)
      right_inv := fun ⟨C, _⟩ ↦ Subtype.ext (by ext w; simp) }
  rw [winnerCount_def, winnerCount_def, card_filter_eq_card_subtype,
    card_filter_eq_card_subtype, Fintype.card_congr e]

private lemma iso_qMax {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (hD : IsSingleEliminationTournament D) (hE : IsSingleEliminationTournament E)
    (φ : D.Iso E) : qMax hE = qMax hD := by
  have hwin : ∀ a : V, winProb hE (φ a) = winProb hD a := fun a ↦ by
    rw [winProb_def, winProb_def, iso_winnerCount hD hE φ a,
      Fintype.card_congr (Bracket.equivOfIso φ)]
  rw [qMax_def, qMax_def]
  refine le_antisymm (Finset.sup'_le _ _ fun b hb ↦ ?_) (Finset.sup'_le _ _ fun a ha ↦ ?_)
  · obtain ⟨a, rfl⟩ := φ.surjective b
    rw [hwin a]; exact Finset.le_sup' (winProb hD) ((iso_mem_players_iff φ).mp hb)
  · rw [← hwin a]; exact Finset.le_sup' (winProb hE) ((iso_mem_players_iff φ).mpr ha)

/-- In a standard single-elimination tournament with `n` players, `q_max = 1 / n`. -/
theorem IsStandardTournament.qMax_eq {V : Type*} [Fintype V] {S : Digraph V}
    (hS : IsStandardTournament S) :
    qMax hS.isSingleEliminationTournament = 1 / ((players S).card : ℝ) := by
  have hS' := hS; obtain ⟨k, ⟨φ⟩⟩ := hS'
  rw [← iso_qMax hS.isSingleEliminationTournament
      (isSingleEliminationTournament_standardTournament k) φ,
    qMax_standardTournament, ← iso_card_players_eq φ, card_players_standardTournament]
  norm_cast

private lemma eq_of_isDirectedWalkFromTo_same_end {V : Type*} {S : Digraph V} [Fintype V]
    (hS : IsSingleEliminationTournament S) {W₁ W₂ : List V} {a u : V}
    (h₁ : IsDirectedWalkFromTo S W₁ a u) (h₂ : IsDirectedWalkFromTo S W₂ a u) : W₁ = W₂ := by
  have hdrop : ∀ {X₁ X₂ : List V} {d : V} {ds : List V}, IsDirectedWalkFromTo S X₁ a u →
      IsDirectedWalkFromTo S X₂ a u → X₁ ++ (d :: ds) = X₂ → False :=
    fun {X₁ X₂ d ds} hX₁ hX₂ ht ↦ by
      have hpos := hX₁.1.length_pos
      have hlen_w : X₁.length < X₂.length := by
        have := congrArg List.length ht; rw [List.length_append, List.length_cons] at this; omega
      have hu_mem : X₂[X₁.length - 1] = u := by
        have h1 : (X₁ ++ (d :: ds))[X₁.length - 1] = X₁[X₁.length - 1] :=
          List.getElem_append_left (by omega)
        simp_rw [ht] at h1
        have hlast : X₁.getLast hX₁.1.ne_nil = u := by
          simpa [List.getLast?_eq_some_getLast hX₁.1.ne_nil] using hX₁.2.2
        rw [h1, ← hlast, List.getLast_eq_getElem]
      have hd := hX₂.1.drop_fromTo (k := X₁.length - 1) (by omega) hX₂.2.2
      rw [hu_mem] at hd
      exact not_exists_closed_directedWalk hS.isAcyclic ⟨_, u, by rw [List.length_drop]; omega, hd⟩
  rcases hS.isDirectedWalk_prefix_or_prefix h₁ h₂ with ⟨t, ht⟩ | ⟨t, ht⟩
  · cases t with | nil => simpa using ht | cons _ _ => exact False.elim (hdrop h₁ h₂ ht)
  · cases t with | nil => simpa using ht.symm | cons _ _ => exact False.elim (hdrop h₂ h₁ ht)

private lemma exists_directedWalk_standardTournament {k : ℕ} (u : StdTourVert k) :
    ∃ W : List (StdTourVert k),
      IsDirectedWalkFromTo (standardTournament k) W u (stdSink k) ∧ W.length = u.1.1 + 1 := by
  have haux : ∀ (d : ℕ) (u : StdTourVert k), u.1.1 = d → ∃ W : List (StdTourVert k),
      IsDirectedWalkFromTo (standardTournament k) W u (stdSink k) ∧ W.length = d + 1 := by
    intro d; induction d with
    | zero =>
      intro u hu; have hu_eq : u = stdSink k := stdTourVert_ext hu fun i hi _ ↦ by omega
      subst hu_eq; exact ⟨[stdSink k], isDirectedWalkFromTo_singleton _ _, rfl⟩
    | succ d ih =>
      intro u hu
      have huv : (standardTournament k).Adj u (stdParent u) :=
        standardTournament_adj.mpr ⟨by rw [stdParent_fst_val]; omega, fun _ ↦ rfl⟩
      obtain ⟨W, hW, hlen⟩ := ih (stdParent u) (by rw [stdParent_fst_val]; omega)
      exact ⟨u :: W, hW.cons huv, by simp [hlen]⟩
  exact haux u.1.1 u rfl

private lemma adj_sink_iff_of_sub_iso {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {S : Digraph V} (hS : IsSingleEliminationTournament S) {u₁ u₂ x : V}
    (hin_eq : inNeighbors S hS.sink = {u₁, u₂}) (hu₁_in : u₁ ∈ inNeighbors S hS.sink)
    (hdisj_u : ∀ v : V, ¬ (reachingPlayers S v ⊆ reachingPlayers S u₁ ∧
        reachingPlayers S v ⊆ reachingPlayers S u₂))
    (hx1 : reachingPlayers S x ⊆ reachingPlayers S u₁)
    (φ₁ : (subtournament S u₁).Iso (standardTournament k)) (b : Bool) :
    let ψ₁ := φ₁.trans (standardTournamentSubIso k b).symm
    S.Adj x hS.sink ↔ (standardTournament (k + 1)).Adj (ψ₁ ⟨x, hx1⟩).1 (stdSink (k + 1)) := by
  intro ψ₁
  have hu₁_adj : S.Adj x hS.sink ↔ x = u₁ := by
    refine ⟨fun hxh ↦ ?_, fun hxu ↦ hxu ▸ mem_inNeighbors_iff.mp hu₁_in⟩
    have hx_in : x ∈ inNeighbors S hS.sink := mem_inNeighbors_iff.mpr hxh
    rw [hin_eq, Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | hxu₂
    · rfl
    · rw [hxu₂] at hx1; exact absurd ⟨hx1, Finset.Subset.refl _⟩ (hdisj_u u₂)
  let hS₁ := hS.isSingleEliminationTournament_subtournament u₁
  have h_sink₁ : (⟨u₁, Finset.Subset.refl _⟩ : SubtournamentVertex S u₁) = hS₁.sink :=
    (hS.subtournament_sink u₁).symm
  have h_phi_sink : φ₁ hS₁.sink = stdSink k := by
    rw [← standardTournament_sink k]
    exact (isSingleEliminationTournament_standardTournament k).eq_sink_of_isSink
      ((Digraph.Iso.isSink_iff φ₁).mpr hS₁.isSink_sink)
  rw [hu₁_adj, standardTournament_adj]; constructor
  · intro hxu; subst x
    have h_eq : (ψ₁ ⟨u₁, hx1⟩).1 = stdLiftVert b (stdSink k) := by
      change ((standardTournamentSubIso k b).symm (φ₁ ⟨u₁, hx1⟩)).1 = _
      rw [(h_sink₁ : (⟨u₁, hx1⟩ : SubtournamentVertex S u₁) = hS₁.sink),
        h_phi_sink, standardTournamentSubIso_symm_val]
    rw [h_eq]
    exact ⟨by rw [stdLiftVert_fst_val, stdSink_fst_val, stdSink_fst_val], fun i ↦ Fin.elim0 i⟩
  · rintro ⟨h1, _⟩
    have hfst : (φ₁ ⟨x, hx1⟩).1.1 = 0 := by
      have h2 : (ψ₁ ⟨x, hx1⟩).1 = stdLiftVert b (φ₁ ⟨x, hx1⟩) := rfl
      rw [h2, stdLiftVert_fst_val, stdSink_fst_val] at h1; omega
    have h_s1 : (⟨x, hx1⟩ : SubtournamentVertex S u₁) = hS₁.sink :=
      φ₁.injective ((stdTourVert_ext hfst fun i hi _ ↦ by omega).trans h_phi_sink.symm)
    rw [← h_sink₁] at h_s1; exact congrArg Subtype.val h_s1

private lemma exists_iso_standardTournament_of_binary_uniform_depth :
    ∀ (k : ℕ) {V : Type*} [Fintype V] {S : Digraph V} (hS : IsSingleEliminationTournament S),
      (∀ x ∈ matchVertices S, S.inDegree x = 2) →
      (∀ a ∈ players S, ∃ W : List V, IsDirectedWalkFromTo S W a hS.sink ∧ W.length = k + 1) →
      Nonempty (S.Iso (standardTournament k))
  | 0, V, _, S, hS, _, hk => by
    obtain ⟨a₀, ha₀⟩ := hS.players_nonempty; obtain ⟨W₀, hW₀, hlen⟩ := hk a₀ ha₀
    have ha_sink : a₀ = hS.sink := by
      cases W₀ with
      | nil => exact absurd rfl hW₀.1.ne_nil
      | cons x xs => cases xs with
        | nil => exact Option.some.inj (hW₀.2.1.symm.trans hW₀.2.2)
        | cons _ _ => simp at hlen
    have huniq : ∀ v : V, v = hS.sink := fun v ↦
      (ha_sink ▸ mem_players_iff.mp ha₀).eq_of_reflTransGen (hS.reflTransGen_sink v)
    refine ⟨⟨⟨fun _ ↦ stdSink 0, fun _ ↦ hS.sink, fun v ↦ (huniq v).symm, fun w ↦ by
      have hw0 : w.1.1 = 0 := by have := w.1.2; omega
      exact (stdTourVert_ext hw0 fun i hi _ ↦ by omega).symm⟩, fun {u v} ↦ ?_⟩⟩
    change (standardTournament 0).Adj (stdSink 0) (stdSink 0) ↔ S.Adj u v
    rw [huniq u, huniq v, standardTournament_adj]
    exact ⟨fun ⟨h1, _⟩ ↦ by rw [stdSink_fst_val] at h1; omega,
      fun h ↦ absurd h (hS.isAcyclic.isLoopless _)⟩
  | k + 1, V, _, S, hS, hdeg, hk => by
    classical
    obtain ⟨a₀, ha₀⟩ := hS.players_nonempty; obtain ⟨W₀, hW₀, hlen₀⟩ := hk a₀ ha₀
    obtain ⟨x₀, hx₀, _⟩ := hW₀.exists_dropLast_adj (by omega)
    have hsink_m : hS.sink ∈ matchVertices S := mem_matchVertices_iff.mpr fun hs ↦ hs x₀ hx₀
    have hcard_in : (inNeighbors S hS.sink).card = 2 := by
      rw [card_inNeighbors]; exact hdeg hS.sink hsink_m
    obtain ⟨u₁, u₂, hu₁₂, hin_eq⟩ := Finset.card_eq_two.mp hcard_in
    have hu₁_in : u₁ ∈ inNeighbors S hS.sink := by rw [hin_eq]; simp
    have hu₂_in : u₂ ∈ inNeighbors S hS.sink := by rw [hin_eq]; simp
    have h_sub_iso : ∀ u ∈ inNeighbors S hS.sink,
        Nonempty ((subtournament S u).Iso (standardTournament k)) := fun u hu ↦ by
      let hSu := hS.isSingleEliminationTournament_subtournament u
      refine exists_iso_standardTournament_of_binary_uniform_depth k hSu (fun y hy ↦
        (subtournament_inDegree S u y).symm ▸
          hdeg y.1 ((subtournament_mem_matchVertices_iff S u y).mp hy)) fun a ha ↦ ?_
      have ha_p : a.1 ∈ players S :=
        mem_players_iff.mpr ((subtournament_isSource_iff S u a).mp (mem_players_iff.mp ha))
      obtain ⟨W₁, hW₁⟩ := exists_directedWalkFromTo_iff_reflTransGen.mpr (hSu.reflTransGen_sink a)
      have hW₁_S : IsDirectedWalkFromTo S (W₁.map Subtype.val) a.1 hSu.sink.1 :=
        hW₁.map ⟨Subtype.val, fun h ↦ (subtournament_adj _ _).mp h⟩
      rw [hS.subtournament_sink u] at hW₁_S
      obtain ⟨W, hW, hW_len⟩ := hk a.1 ha_p
      have hlen_eq := congrArg List.length
        (eq_of_isDirectedWalkFromTo_same_end hS (hW₁_S.concat (mem_inNeighbors_iff.mp hu)) hW)
      simp only [List.length_append, List.length_map, List.length_singleton] at hlen_eq
      exact ⟨W₁, hW₁, by omega⟩
    obtain ⟨φ₁⟩ := h_sub_iso u₁ hu₁_in
    obtain ⟨φ₂⟩ := h_sub_iso u₂ hu₂_in
    have hnot_sink : ∀ u ∈ inNeighbors S hS.sink,
        ¬ (reachingPlayers S hS.sink ⊆ reachingPlayers S u) := fun u hu hsub ↦
      have hss := hS.reachingPlayers_ssubset_of_adj (mem_inNeighbors_iff.mp hu)
      hss.ne (Finset.Subset.antisymm hss.1 hsub)
    have hdisj_u : ∀ v : V, ¬ (reachingPlayers S v ⊆ reachingPlayers S u₁ ∧
        reachingPlayers S v ⊆ reachingPlayers S u₂) := fun v ⟨h1, h2⟩ ↦ by
      obtain ⟨a, ha⟩ := hS.reachingPlayers_nonempty v
      exact Finset.disjoint_left.mp
        (hS.pairwiseDisjoint_reachingPlayers_inNeighbors hS.sink hu₁_in hu₂_in hu₁₂) (h1 ha) (h2 ha)
    have hcases : ∀ v : V, v = hS.sink ∨ reachingPlayers S v ⊆ reachingPlayers S u₁ ∨
        reachingPlayers S v ⊆ reachingPlayers S u₂ := fun v ↦ by
      by_cases hvs : v = hS.sink
      · exact .inl hvs
      · right
        have htr : TransGen S.Adj v hS.sink :=
          (Relation.reflTransGen_iff_eq_or_transGen.mp
            (hS.reflTransGen_sink v)).resolve_left (Ne.symm hvs)
        obtain ⟨u, hvu, hus⟩ := TransGen.tail'_iff.mp htr
        have hu_in : u ∈ inNeighbors S hS.sink := mem_inNeighbors_iff.mpr hus
        rw [hin_eq, Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with rfl | rfl <;>
          [exact .inl (reachingPlayers_mono_of_reflTransGen hvu);
           exact .inr (reachingPlayers_mono_of_reflTransGen hvu)]
    let ψ₁ := φ₁.trans (standardTournamentSubIso k false).symm
    let ψ₂ := φ₂.trans (standardTournamentSubIso k true).symm
    let toF : V → StdTourVert (k + 1) := fun v ↦
      if _ : v = hS.sink then stdSink (k + 1)
      else if h1 : reachingPlayers S v ⊆ reachingPlayers S u₁ then (ψ₁ ⟨v, h1⟩).1
      else (ψ₂ ⟨v, ((hcases v).resolve_left ‹_›).resolve_left h1⟩).1
    let invF : StdTourVert (k + 1) → V := fun w ↦
      if hw0 : w.1.1 = 0 then hS.sink
      else if hb : w.2 ⟨0, by omega⟩ = false then
        (ψ₁.symm ⟨w, mem_subtournament_stdHalfRoot_iff.mpr ⟨by omega, hb⟩⟩).1
      else (ψ₂.symm ⟨w, mem_subtournament_stdHalfRoot_iff.mpr
        ⟨by omega, Bool.eq_true_of_not_eq_false hb⟩⟩).1
    have hψ₁_prop : ∀ x : SubtournamentVertex S u₁, ∃ h : 1 ≤ (ψ₁ x).1.1.1,
        (ψ₁ x).1.2 ⟨0, h⟩ = false := fun x ↦ mem_subtournament_stdHalfRoot_iff.mp (ψ₁ x).2
    have hψ₂_prop : ∀ x : SubtournamentVertex S u₂, ∃ h : 1 ≤ (ψ₂ x).1.1.1,
        (ψ₂ x).1.2 ⟨0, h⟩ = true := fun x ↦ mem_subtournament_stdHalfRoot_iff.mp (ψ₂ x).2
    refine ⟨⟨⟨toF, invF, fun v ↦ ?_, fun w ↦ ?_⟩, ?_⟩⟩
    · dsimp only [toF]
      by_cases hvs : v = hS.sink
      · simp only [hvs, ↓reduceDIte, invF, stdSink_fst_val]
      · by_cases h1 : reachingPlayers S v ⊆ reachingPlayers S u₁
        · obtain ⟨hp1, hp2⟩ := hψ₁_prop ⟨v, h1⟩
          have hw0 : (ψ₁ ⟨v, h1⟩).1.1.1 ≠ 0 := by omega
          simp only [hvs, ↓reduceDIte, h1, invF, hw0]
          split_ifs with hb
          · exact congrArg Subtype.val (ψ₁.symm_apply_apply ⟨v, h1⟩)
          · exact absurd hp2 hb
        · have h2 : reachingPlayers S v ⊆ reachingPlayers S u₂ :=
            ((hcases v).resolve_left hvs).resolve_left h1
          obtain ⟨hp1, hp2⟩ := hψ₂_prop ⟨v, h2⟩
          have hw0 : (ψ₂ ⟨v, h2⟩).1.1.1 ≠ 0 := by omega
          simp only [hvs, ↓reduceDIte, h1, invF, hw0]
          split_ifs with hb
          · exact absurd (hb.symm.trans hp2) Bool.false_ne_true
          · exact congrArg Subtype.val (ψ₂.symm_apply_apply ⟨v, h2⟩)
    · dsimp only [invF]
      by_cases hw0 : w.1.1 = 0
      · simp only [hw0, ↓reduceDIte, toF]
        exact (stdTourVert_ext (hw0.trans (stdSink_fst_val (k + 1)).symm)
          fun i hi _ ↦ by omega).symm
      · by_cases hb : w.2 ⟨0, by omega⟩ = false
        · let w' := ψ₁.symm ⟨w, mem_subtournament_stdHalfRoot_iff.mpr ⟨by omega, hb⟩⟩
          have hw'_ne : w'.1 ≠ hS.sink := fun h ↦ hnot_sink u₁ hu₁_in (h ▸ w'.2)
          simp only [hw0, ↓reduceDIte, hb, toF]
          split_ifs with hs hsub
          · exact absurd hs hw'_ne
          · exact congrArg Subtype.val (ψ₁.apply_symm_apply _)
          · exact absurd w'.2 hsub
        · have hb' : w.2 ⟨0, by omega⟩ = true := Bool.eq_true_of_not_eq_false hb
          let w' := ψ₂.symm ⟨w, mem_subtournament_stdHalfRoot_iff.mpr ⟨by omega, hb'⟩⟩
          have hw'_ne : w'.1 ≠ hS.sink := fun h ↦ hnot_sink u₂ hu₂_in (h ▸ w'.2)
          simp only [hw0, ↓reduceDIte, eq_false hb, toF]
          split_ifs with hs hsub
          · exact absurd hs hw'_ne
          · exact absurd ⟨hsub, w'.2⟩ (hdisj_u w'.1)
          · exact congrArg Subtype.val (ψ₂.apply_symm_apply _)
    · intro x y; dsimp only [Equiv.coe_fn_mk, toF]
      by_cases hxs : x = hS.sink
      · subst hxs; simp only [↓reduceDIte]
        refine ⟨fun h ↦ ?_, fun h ↦ absurd h (hS.isSink_sink y)⟩
        obtain ⟨h1, _⟩ := standardTournament_adj.mp h; rw [stdSink_fst_val] at h1; omega
      · by_cases hys : y = hS.sink
        · subst hys; simp only [hxs, ↓reduceDIte]
          by_cases hx1 : reachingPlayers S x ⊆ reachingPlayers S u₁
          · simp only [hx1, ↓reduceDIte]
            exact (adj_sink_iff_of_sub_iso hS hin_eq hu₁_in hdisj_u hx1 φ₁ false).symm
          · have hx2 := ((hcases x).resolve_left hxs).resolve_left hx1
            simp only [hx1, ↓reduceDIte]
            have hin_eq' : inNeighbors S hS.sink = {u₂, u₁} := by rw [hin_eq, Finset.pair_comm]
            have hdisj_u' : ∀ v : V, ¬ (reachingPlayers S v ⊆ reachingPlayers S u₂ ∧
                reachingPlayers S v ⊆ reachingPlayers S u₁) := fun v ⟨a, b⟩ ↦ hdisj_u v ⟨b, a⟩
            exact (adj_sink_iff_of_sub_iso hS hin_eq' hu₂_in hdisj_u' hx2 φ₂ true).symm
        · simp only [hxs, hys, ↓reduceDIte]
          by_cases hx1 : reachingPlayers S x ⊆ reachingPlayers S u₁ <;>
            by_cases hy1 : reachingPlayers S y ⊆ reachingPlayers S u₁
          · simp only [hx1, hy1, ↓reduceDIte]
            simpa [subtournament_adj] using ψ₁.map_rel_iff (a := ⟨x, hx1⟩) (b := ⟨y, hy1⟩)
          · have hy2 := ((hcases y).resolve_left hys).resolve_left hy1
            simp only [hx1, hy1, ↓reduceDIte]
            refine ⟨fun hadj ↦ ?_, fun hxy ↦ ?_⟩
            · obtain ⟨_, h2⟩ := standardTournament_adj.mp hadj
              obtain ⟨_, hb1⟩ := hψ₁_prop ⟨x, hx1⟩; obtain ⟨hp2, hb2⟩ := hψ₂_prop ⟨y, hy2⟩
              exact absurd ((hb1.symm.trans (h2 ⟨0, hp2⟩)).trans hb2) Bool.false_ne_true
            · exact absurd ⟨hx1, (reachingPlayers_mono_of_adj hxy).trans hy2⟩ (hdisj_u x)
          · have hx2 := ((hcases x).resolve_left hxs).resolve_left hx1
            simp only [hx1, hy1, ↓reduceDIte]
            refine ⟨fun hadj ↦ ?_, fun hxy ↦ ?_⟩
            · obtain ⟨_, h2⟩ := standardTournament_adj.mp hadj
              obtain ⟨hp1, hb1⟩ := hψ₁_prop ⟨y, hy1⟩; obtain ⟨_, hb2⟩ := hψ₂_prop ⟨x, hx2⟩
              exact absurd ((hb2.symm.trans (h2 ⟨0, hp1⟩)).trans hb1) Bool.false_ne_true.symm
            · exact absurd ((reachingPlayers_mono_of_adj hxy).trans hy1) hx1
          · have hx2 := ((hcases x).resolve_left hxs).resolve_left hx1
            have hy2 := ((hcases y).resolve_left hys).resolve_left hy1
            simp only [hx1, hy1, ↓reduceDIte]
            simpa [subtournament_adj] using ψ₂.map_rel_iff (a := ⟨x, hx2⟩) (b := ⟨y, hy2⟩)

/-- A digraph is a standard single-elimination tournament iff it is a single-elimination
tournament in which every match has indegree `2` and all players are at the same directed
distance `k` from the sink. -/
theorem isStandardTournament_iff_binary_uniform_depth {V : Type*} [Fintype V] {S : Digraph V} :
    IsStandardTournament S ↔
      ∃ hS : IsSingleEliminationTournament S,
        (∀ x ∈ matchVertices S, S.inDegree x = 2) ∧
        ∃ k : ℕ, ∀ a ∈ players S,
          ∃ W : List V, IsDirectedWalkFromTo S W a hS.sink ∧ W.length = k + 1 := by
  constructor
  · rintro ⟨k, ⟨φ⟩⟩
    have hS := (isSingleEliminationTournament_standardTournament k).iso φ.symm
    refine ⟨hS, fun x hx ↦ ?_, k, fun a ha ↦ ?_⟩
    · rw [← φ.inDegree_eq x]
      exact inDegree_standardTournament_of_not_isSource
        (mem_matchVertices_iff.mp ((iso_mem_matchVertices_iff φ).mpr hx))
    · have ha' : (φ a).1.1 = k :=
        standardTournament_isSource_iff.mp (mem_players_iff.mp ((iso_mem_players_iff φ).mpr ha))
      obtain ⟨W, hW, hlen⟩ := exists_directedWalk_standardTournament (φ a)
      have hsink_eq : φ.symm (stdSink k) = hS.sink := by
        rw [← standardTournament_sink k]
        exact hS.eq_sink_of_isSink ((Digraph.Iso.isSink_iff φ.symm).mpr
          (isSingleEliminationTournament_standardTournament k).isSink_sink)
      refine ⟨W.map φ.symm, ?_, by simp [hlen, ha']⟩
      simpa [hsink_eq] using hW.map φ.symm.toRelEmbedding.toRelHom
  · rintro ⟨hS, hdeg, k, hk⟩
    exact ⟨k, exists_iso_standardTournament_of_binary_uniform_depth k hS hdeg hk⟩

/-- The underlying inclusive simple graph of a standard single-elimination tournament is a tree.
-/
theorem IsStandardTournament.isTree_toSimpleGraphInclusive {V : Type*}
    {S : Digraph V} (hS : IsStandardTournament S) : S.toSimpleGraphInclusive.IsTree := by
  obtain ⟨k, ⟨φ⟩⟩ := hS
  let _ : Fintype V := Fintype.ofEquiv (StdTourVert k) φ.symm.toEquiv
  have hrt := (isSingleEliminationTournament_antiArborescence_iff.mp
    ((isSingleEliminationTournament_standardTournament k).iso φ.symm)).2.1
  rw [← Digraph.toSimpleGraphInclusive_reverse]; exact hrt.isOrientedTree.2

private lemma exists_stdTour_path_to_sink (k : ℕ) (w : StdTourVert k) :
    ∃ p : (standardTournament k).toSimpleGraphInclusive.Walk (stdSink k) w,
      p.IsPath ∧ p.length = w.1.1 ∧ (∀ x ∈ p.support, x.1.1 ≤ w.1.1) ∧
      ∀ (hw : 1 ≤ w.1.1) {x : StdTourVert k}, x ∈ p.support → x ≠ stdSink k →
        ∃ hx : 1 ≤ x.1.1, x.2 ⟨0, hx⟩ = w.2 ⟨0, hw⟩ := by
  let G := (standardTournament k).toSimpleGraphInclusive; let z := stdSink k
  have hadj_of : ∀ {u v : StdTourVert k}, u ≠ v → (standardTournament k).Adj v u → G.Adj u v :=
    fun {u v} hne hvu ↦ (SimpleGraph.fromRel_adj (standardTournament k).Adj u v).mpr ⟨hne, .inr hvu⟩
  have haux : ∀ (d : ℕ) (w : StdTourVert k), w.1.1 = d → ∃ p : G.Walk z w,
      p.IsPath ∧ p.length = d ∧ (∀ x ∈ p.support, x.1.1 ≤ d) ∧
      ∀ (hw : 1 ≤ w.1.1) {x : StdTourVert k}, x ∈ p.support → x ≠ z →
        ∃ hx : 1 ≤ x.1.1, x.2 ⟨0, hx⟩ = w.2 ⟨0, hw⟩ := by
    intro d; induction d with
    | zero =>
      intro w hw0; have hw_eq : w = z := stdTourVert_ext hw0 fun i hi _ ↦ by omega
      subst hw_eq
      refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun x hx ↦ ?_, fun hw ↦ by omega⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx; exact le_rfl
    | succ d ih =>
      intro w hwd
      by_cases hd0 : d = 0
      · subst hd0
        have hne : z ≠ w := fun heq ↦ by
          have := congrArg (fun v : StdTourVert k ↦ v.1.1) heq; rw [stdSink_fst_val] at this; omega
        have hadj : G.Adj z w := hadj_of hne (standardTournament_adj.mpr ⟨hwd, fun i ↦ Fin.elim0 i⟩)
        refine ⟨.cons hadj .nil, SimpleGraph.Walk.IsPath.nil.cons (by simp [hne]), rfl,
          fun x hx ↦ ?_, fun hw x hx hxz ↦ ?_⟩
        · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [stdSink_fst_val]; omega
          · rw [List.mem_singleton.mp hx]; omega
        · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd rfl hxz
          · rw [List.mem_singleton.mp hx]; exact ⟨hw, rfl⟩
      · have hd1 : 1 ≤ d := by omega
        obtain ⟨p', hp'_path, hp'_len, hp'_le, hp'_bit⟩ :=
          ih (stdParent w) (by rw [stdParent_fst_val]; omega)
        have hne : stdParent w ≠ w := fun heq ↦ by
          have := congrArg (fun v : StdTourVert k ↦ v.1.1) heq
          rw [stdParent_fst_val] at this; omega
        have hadj : G.Adj (stdParent w) w :=
          hadj_of hne (standardTournament_adj.mpr ⟨by rw [stdParent_fst_val]; omega, fun _ ↦ rfl⟩)
        have hw_nmem : w ∉ p'.support := fun hmem ↦ by have := hp'_le w hmem; omega
        refine ⟨p'.concat hadj, hp'_path.concat hw_nmem hadj,
          by rw [SimpleGraph.Walk.length_concat, hp'_len], fun x hx ↦ ?_, fun hw x hx hxz ↦ ?_⟩
        · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact (hp'_le x hx).trans (Nat.le_succ d)
          · omega
        · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hp'_bit (by rw [stdParent_fst_val]; omega) hx hxz
          · exact ⟨hw, rfl⟩
  exact haux w.1.1 w rfl

private lemma stdTour_dist_sink (k : ℕ) (w : StdTourVert k) :
    (standardTournament k).toSimpleGraphInclusive.dist (stdSink k) w = w.1.1 := by
  let G := (standardTournament k).toSimpleGraphInclusive
  have htree : G.IsTree := (isStandardTournament_standardTournament k).isTree_toSimpleGraphInclusive
  obtain ⟨p, hp_path, hp_len, _, _⟩ := exists_stdTour_path_to_sink k w
  obtain ⟨q, hq_path, hq_len⟩ := htree.connected.exists_path_of_dist (stdSink k) w
  rw [← hq_len, (htree.existsUnique_path (stdSink k) w).unique hq_path hp_path, hp_len]

/-- **Center-oriented tree characterization** (`Brackets.tex:210`): Every standard
single-elimination tournament `S` with `2 ^ k` players (`k ≥ 1`) has underlying tree
`G := S.toSimpleGraphInclusive` whose unique graph center is the sink `hS.sink` (with radius `k`),
and every arc of `S` is oriented toward `hS.sink`. -/
theorem IsStandardTournament.oriented_toward_center {V : Type*} [Fintype V] {S : Digraph V}
    (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card) :
    ∃ k : ℕ, 1 ≤ k ∧ (players S).card = 2 ^ k ∧
      let hST := hS.isSingleEliminationTournament
      let G := S.toSimpleGraphInclusive
      G.IsTree ∧
        (∀ w : V, G.dist hST.sink w ≤ k) ∧
        (∀ v : V, v ≠ hST.sink → ∃ w : V, k < G.dist v w) ∧
        (∀ ⦃u v : V⦄, S.Adj u v → G.dist v hST.sink + 1 = G.dist u hST.sink) := by
  have hST := hS.isSingleEliminationTournament; have htree := hS.isTree_toSimpleGraphInclusive
  have hS' := hS; obtain ⟨k, ⟨φ⟩⟩ := hS'
  have hcard : (players S).card = 2 ^ k := by
    rw [← iso_card_players_eq φ, card_players_standardTournament]
  have hk1 : 1 ≤ k := by
    by_contra hk0; have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hcard; omega
  refine ⟨k, hk1, hcard, ?_⟩
  let G := S.toSimpleGraphInclusive; let Gstd := (standardTournament k).toSimpleGraphInclusive
  have htree_std : Gstd.IsTree :=
    (isStandardTournament_standardTournament k).isTree_toSimpleGraphInclusive
  let ψ : G ≃g Gstd :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        change Gstd.Adj (φ a) (φ b) ↔ G.Adj a b
        simp only [G, Gstd, toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        refine ⟨fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (congrArg φ h), ?_⟩,
          fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (φ.injective h), ?_⟩⟩
        · rcases hor with h | h <;>
            [exact .inl (φ.map_rel_iff.mp h); exact .inr (φ.map_rel_iff.mp h)]
        · rcases hor with h | h <;>
            [exact .inl (φ.map_rel_iff.mpr h); exact .inr (φ.map_rel_iff.mpr h)] }
  have hsink_eq : ψ hST.sink = stdSink k := by
    change φ hST.sink = stdSink k; rw [← standardTournament_sink k]
    exact (isSingleEliminationTournament_standardTournament k).eq_sink_of_isSink
      ((Digraph.Iso.isSink_iff φ).mpr hST.isSink_sink)
  have hdist_sink : ∀ u : V, G.dist hST.sink u = (φ u).1.1 := fun u ↦ by
    rw [← ψ.dist_eq hST.sink u, hsink_eq, stdTour_dist_sink]; rfl
  refine ⟨htree, fun w ↦ ?_, fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [hdist_sink w]; have := (φ w).1.2; omega
  · have hv' : φ v ≠ stdSink k := fun h ↦ hv (φ.injective (h.trans hsink_eq.symm))
    have hv1 : 1 ≤ (φ v).1.1 := by
      by_contra h0
      exact hv' (stdTourVert_ext (by rw [stdSink_fst_val]; omega) fun i hi _ ↦ by omega)
    let bv := (φ v).2 ⟨0, hv1⟩; let wstd : StdTourVert k := ⟨⟨k, Nat.lt_succ_self k⟩, fun _ ↦ !bv⟩
    obtain ⟨w, hw⟩ := φ.surjective wstd; refine ⟨w, ?_⟩
    rw [← ψ.dist_eq v w]; change k < Gstd.dist (φ v) (φ w); rw [hw]
    obtain ⟨pv, hpv_path, hpv_len, _, hpv_bit⟩ := exists_stdTour_path_to_sink k (φ v)
    obtain ⟨pw, hpw_path, hpw_len, _, hpw_bit⟩ := exists_stdTour_path_to_sink k wstd
    have hp_vw_path : (pv.reverse.append pw).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨by simpa using hpv_path.support_nodup, hpw_path.support_nodup.tail, ?_⟩
      intro x hx₁ y hy₂ heq; subst heq
      have hxz : x ≠ stdSink k := by
        intro hxz; subst hxz; have hnodup := hpw_path.support_nodup
        cases hs : pw.support with
        | nil => exact SimpleGraph.Walk.support_ne_nil pw hs
        | cons hd tl =>
          have hhd : hd = stdSink k := by
            have h := SimpleGraph.Walk.head_support pw; simp only [hs, List.head_cons] at h; exact h
          rw [hs, List.tail_cons] at hy₂; rw [hs, List.nodup_cons, hhd] at hnodup
          exact hnodup.1 hy₂
      obtain ⟨hx1v, hbv⟩ := hpv_bit hv1 (by simpa using hx₁) hxz
      obtain ⟨hx1w, hbw⟩ := hpw_bit hk1 (List.mem_of_mem_tail hy₂) hxz
      have heq_bit : bv = !bv := hbv.symm.trans ((rfl : x.2 ⟨0, hx1v⟩ = x.2 ⟨0, hx1w⟩).trans hbw)
      cases hb : bv <;> simp [hb] at heq_bit
    obtain ⟨q, hq_path, hq_len⟩ := htree_std.connected.exists_path_of_dist (φ v) wstd
    rw [← hq_len, (htree_std.existsUnique_path (φ v) wstd).unique hq_path hp_vw_path,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hpv_len, hpw_len]
    change k < (φ v).1.1 + k; omega
  · rw [SimpleGraph.dist_comm, hdist_sink v, SimpleGraph.dist_comm, hdist_sink u]
    obtain ⟨h1, _⟩ := standardTournament_adj.mp (φ.map_rel_iff.mpr huv); omega

end IsStandardTournamentAndTree

/-! ## Section 3: Figure 1 Metric Dimension, Theorem 1, and `Brackets.tex:282`
-/

section TheoremOneAndFigureOne

private def figureToStdFun : Fin 7 → StdTourVert 2
  | 0 => ⟨⟨0, by omega⟩, Fin.elim0⟩
  | 1 => ⟨⟨1, by omega⟩, fun _ ↦ false⟩
  | 2 => ⟨⟨1, by omega⟩, fun _ ↦ true⟩
  | 3 => ⟨⟨2, by omega⟩, ![false, false]⟩
  | 4 => ⟨⟨2, by omega⟩, ![false, true]⟩
  | 5 => ⟨⟨2, by omega⟩, ![true, false]⟩
  | 6 => ⟨⟨2, by omega⟩, ![true, true]⟩

private def stdToFigureFun (v : StdTourVert 2) : Fin 7 :=
  if h0 : v.1.1 = 0 then 0
  else if h1 : v.1.1 = 1 then if v.2 ⟨0, by omega⟩ then 2 else 1
  else
    have h2 : v.1.1 = 2 := by have := v.1.2; omega
    if v.2 ⟨0, by omega⟩ then (if v.2 ⟨1, by omega⟩ then 6 else 5)
    else (if v.2 ⟨1, by omega⟩ then 4 else 3)

private lemma figureTournament_adj_iff (u v : Fin 7) :
    figureTournament.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨
      (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 2) := by rfl

private def figureIsoStd : figureTournament.Iso (standardTournament 2) where
  toFun := figureToStdFun
  invFun := stdToFigureFun
  left_inv v := by fin_cases v <;> rfl
  right_inv w := by
    rcases w with ⟨⟨d, hd⟩, f⟩; interval_cases d
    · refine stdTourVert_ext rfl fun i hi _ ↦ ?_
      change i < (figureToStdFun (stdToFigureFun ⟨⟨0, hd⟩, f⟩)).1.1 at hi
      dsimp [stdToFigureFun, figureToStdFun] at hi; omega
    · dsimp [stdToFigureFun]
      split_ifs with hb0 <;> refine stdTourVert_ext rfl fun i hi _ ↦ ?_ <;>
        (have hi0 : i = 0 := by dsimp [figureToStdFun] at hi; omega
         subst hi0; first | exact hb0.symm | exact (Bool.eq_false_iff.mpr hb0).symm)
    · dsimp [stdToFigureFun]
      split_ifs with hb0 hb1 hb1 <;> refine stdTourVert_ext rfl fun i hi _ ↦ ?_ <;>
        rcases i with _ | _ | i <;> first
          | exact hb0.symm | exact (Bool.eq_false_iff.mpr hb0).symm
          | exact hb1.symm | exact (Bool.eq_false_iff.mpr hb1).symm
          | (dsimp [figureToStdFun] at hi; omega)
  map_rel_iff' {u v} := by
    change (standardTournament 2).Adj (figureToStdFun u) (figureToStdFun v) ↔
      figureTournament.Adj u v
    rw [standardTournament_adj, figureTournament_adj_iff]
    fin_cases u <;> fin_cases v <;>
      first
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨rfl, by decide⟩⟩
      | exact ⟨fun ⟨h1, h2⟩ ↦ by
          first
          | (simp [figureToStdFun] at h1; done)
          | (have h0 := h2 ⟨0, by decide⟩; simp [figureToStdFun] at h0),
          fun h ↦ absurd h (by decide)⟩

/-- **Figure 1** (`\label{figure}`, `Brackets.tex:197`): `figureTournament` is a standard
single-elimination tournament on `4` players. -/
theorem isStandardTournament_figureTournament : IsStandardTournament figureTournament :=
  ⟨2, ⟨figureIsoStd⟩⟩

private lemma metricDim_ge_half_standardTournament (m : ℕ)
    (σ : ScoringSystem (standardTournament (m + 1))) :
    2 ^ m ≤ metricDim (standardTournament (m + 1)) σ := by
  let S := standardTournament (m + 1)
  let hS := isSingleEliminationTournament_standardTournament (m + 1)
  have hsink_m : hS.sink ∈ matchVertices S := by
    rw [mem_matchVertices_iff, standardTournament_isSource_iff, standardTournament_sink,
      stdSink_fst_val]; omega
  have hu_card : ∀ b : Bool, (reachingPlayers S (stdHalfRoot m b)).card = 2 ^ m := fun b ↦ by
    let hSu := hS.isSingleEliminationTournament_subtournament (stdHalfRoot m b)
    rw [← subtournament_card_reachingPlayers S (stdHalfRoot m b) ⟨stdHalfRoot m b, Subset.refl _⟩,
      ← hS.subtournament_sink (stdHalfRoot m b), hSu.reachingPlayers_sink,
      ← iso_card_players_eq (standardTournamentSubIso m b), card_players_standardTournament]
  have hsup : Finset.sup' (inNeighbors S hS.sink)
      (mem_matchVertices_iff_inNeighbors_nonempty.mp hsink_m)
      (fun u ↦ (reachingPlayers S u).card) = 2 ^ m := by
    refine le_antisymm (Finset.sup'_le _ _ fun u hu ↦ ?_) ?_
    · rw [standardTournament_sink, mem_inNeighbors_iff, standardTournament_adj] at hu
      obtain ⟨hu1, _⟩ := hu; rw [stdSink_fst_val] at hu1
      have hu_eq : u = stdHalfRoot m (u.2 ⟨0, by omega⟩) :=
        stdTourVert_ext (by rw [stdHalfRoot_fst_val]; exact hu1) fun i hi _ ↦ by
          have hi0 : i = 0 := by omega
          subst hi0; rw [stdHalfRoot_snd_zero]
      rw [hu_eq, hu_card]
    · have h_in : stdHalfRoot m false ∈ inNeighbors S hS.sink := by
        rw [standardTournament_sink, mem_inNeighbors_iff, standardTournament_adj]
        exact ⟨by rw [stdHalfRoot_fst_val, stdSink_fst_val], fun i ↦ Fin.elim0 i⟩
      exact (hu_card false).symm.le.trans (Finset.le_sup' (fun u ↦ (reachingPlayers S u).card) h_in)
  have hgap : vertexPlayerGap hS ⟨hS.sink, hsink_m⟩ = 2 ^ m := by
    rw [vertexPlayerGap_def, hS.reachingPlayers_sink, card_players_standardTournament, hsup,
      Nat.pow_succ]; omega
  exact hgap ▸ (vertexPlayerGap_le_maxPlayerGap hS ⟨hS.sink, hsink_m⟩).trans
    (maxPlayerGap_le_metricDim hS σ)

/-- **Figure 1** (`\label{figure}`, `Brackets.tex:197`): `dim(figureTournament, σ) = 2` for every
scoring system `σ`. -/
theorem metricDim_figureTournament (σ : ScoringSystem figureTournament) :
    metricDim figureTournament σ = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · have hne : figureBracket₁ ≠ figureBracket₂ := fun h ↦ by
      have h0 := congrArg (fun B : Bracket figureTournament ↦ B 0) h
      exact absurd h0 (by change (3 : Fin 7) ≠ 4; decide)
    have hres : IsResolvingSet σ
        (({figureBracket₁, figureBracket₂} : Finset (Bracket figureTournament)) :
          Set (Bracket figureTournament)) := by simpa using isResolvingSet_figureBrackets σ
    exact Finset.card_pair hne ▸ metricDim_le_of_isResolvingSet hres
  · rw [← metricDim_mapIso_eq figureIsoStd σ]
    exact (by norm_num : 2 ≤ 2 ^ 1).trans
      (metricDim_ge_half_standardTournament 1 (σ.mapIso figureIsoStd))

/-- **Theorem 1 (canonical construction)** (`\label{standard}`, `Brackets.tex:799–803`):
For every `k : ℕ`, there exists a bracket set `ℬ` of size `2 ^ k` on `standardTournament (k + 1)`
which is `σ`-resolving for every scoring system `σ`. -/
theorem standardTournament_universal_resolvingSet :
    ∀ k : ℕ, ∃ ℬ : Finset (Bracket (standardTournament (k + 1))),
      ℬ.card = 2 ^ k ∧
      ∀ σ : ScoringSystem (standardTournament (k + 1)),
        IsResolvingSet σ (ℬ : Set (Bracket (standardTournament (k + 1))))
  | 0 => by
    classical
    let S := standardTournament 1; let hS := isSingleEliminationTournament_standardTournament 1
    obtain ⟨B₀⟩ := hS.nonempty_bracket
    refine ⟨{B₀}, Finset.card_singleton B₀, fun σ ↦ ?_⟩
    have hsink_m : hS.sink ∈ matchVertices S := by
      rw [mem_matchVertices_iff, standardTournament_isSource_iff, standardTournament_sink,
        stdSink_fst_val]; omega
    have hm_eq : matchVertices S = {hS.sink} := by
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (card_matchVertices_standardTournament 1)
      have hs : hS.sink = m := by rw [hm, Finset.mem_singleton] at hsink_m; exact hsink_m
      rwa [← hs] at hm
    have hscore : ∀ B : Bracket S,
        score σ B₀ B = if B₀ hS.sink = B hS.sink then σ ⟨hS.sink, hsink_m⟩ else 0 := fun B ↦ by
      have huniv : (Finset.univ : Finset (matchVertices S)) = {⟨hS.sink, hsink_m⟩} := by
        ext ⟨x, hx⟩; rw [hm_eq, Finset.mem_singleton] at hx; simp [hx]
      rw [score_def, Finset.sum_filter, huniv, Finset.sum_singleton]
      dsimp only; split_ifs <;> rfl
    rw [isResolvingSet_iff]; intro B B' hne
    have hsink_ne : B hS.sink ≠ B' hS.sink := fun heq ↦ hne <| by
      apply Bracket.ext; funext v; by_cases hv : S.IsSource v
      · exact (B.map_source hv).trans (B'.map_source hv).symm
      · have hv_m : v ∈ matchVertices S := mem_matchVertices_iff.mpr hv
        rw [hm_eq, Finset.mem_singleton] at hv_m; rw [hv_m, heq]
    have hB₀_mem : B₀ hS.sink ∈ ({B hS.sink, B' hS.sink} : Finset (StdTourVert 1)) := by
      have hpair : ({B hS.sink, B' hS.sink} : Finset (StdTourVert 1)) = players S :=
        Finset.eq_of_subset_of_card_le (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Bracket.apply_mem_players _ _)
          (by rw [card_players_standardTournament, Finset.card_pair hsink_ne]; norm_num)
      rw [hpair]; exact B₀.apply_mem_players _
    refine ⟨B₀, Finset.mem_coe.mpr (Finset.mem_singleton_self B₀), ?_⟩
    rw [hscore B, hscore B']; simp only [Finset.mem_insert, Finset.mem_singleton] at hB₀_mem
    rcases hB₀_mem with heq | heq
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
        ite_eq_right_iff.mpr (fun h ↦ absurd (heq.symm.trans h) hsink_ne)]
      exact (σ.pos ⟨hS.sink, hsink_m⟩).ne'
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (heq.symm.trans h) hsink_ne.symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      exact (σ.pos ⟨hS.sink, hsink_m⟩).ne
  | k + 1 => by
    classical
    let S := standardTournament (k + 2)
    let hS := isSingleEliminationTournament_standardTournament (k + 2)
    let u := stdHalfRoot (k + 1) false
    obtain ⟨ℬ₀, hℬ₀_card, hℬ₀_res⟩ := standardTournament_universal_resolvingSet k
    let φ := (standardTournamentSubIso (k + 1) false).symm
    let ℬu : Finset (Bracket (subtournament S u)) := ℬ₀.map (Bracket.equivOfIso φ).toEmbedding
    have hℬu_card : ℬu.card = 2 ^ k := by rw [Finset.card_map, hℬ₀_card]
    have hℬu_ne : ℬu.Nonempty := Finset.card_pos.mp (by rw [hℬu_card]; positivity)
    have hV : 2 ≤ Fintype.card (StdTourVert (k + 2)) := by
      rw [card_stdTourVert]
      have : 8 ≤ 2 ^ (k + 2 + 1) :=
        Nat.le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ k + 2 + 1))
      omega
    have hu_ub : IsUpperBoundVertex S u := by
      rw [isUpperBoundVertex_iff]; rintro ⟨x, hx_out, a, ha_p, hin_eq⟩
      obtain ⟨hu1, _⟩ := standardTournament_adj.mp (mem_outNeighbors_iff.mp hx_out)
      obtain ⟨ha1, _⟩ := standardTournament_adj.mp
        (mem_inNeighbors_iff.mp (by rw [hin_eq]; simp : a ∈ inNeighbors S x))
      have ha_k : a.1.1 = k + 2 := standardTournament_isSource_iff.mp (mem_players_iff.mp ha_p)
      have hu_val : u.1.1 = 1 := stdHalfRoot_fst_val (k + 1) false; omega
    obtain ⟨𝒜, h𝒜_ne, h𝒜_disj, h𝒜_union, h𝒜_pair, h𝒜_card⟩ :=
      exists_partition_of_isUpperBoundVertex hS hV u hu_ub
    let Mx := (matchVertices S).filter fun x ↦ ¬ (reachingPlayers S x ⊆ reachingPlayers S u)
    let Pout := players S \ reachingPlayers S u
    have h_zero_term : ∀ x ∈ Mx, x.1.1 ≠ k + 1 → ((inNeighbors S x) ∩ Pout).card / 2 = 0 := by
      intro x hx hne
      have hx_lt : x.1.1 < k + 2 := by
        have := x.1.2; have : x.1.1 ≠ k + 2 := fun h ↦
          (mem_matchVertices_iff.mp (Finset.mem_filter.mp hx).1)
            (standardTournament_isSource_iff.mpr h)
        omega
      have hemp : (inNeighbors S x) ∩ Pout = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        obtain ⟨hv_in, hv_pout⟩ := Finset.mem_inter.mp hv
        obtain ⟨hv1, _⟩ := standardTournament_adj.mp (mem_inNeighbors_iff.mp hv_in)
        have hv_k : v.1.1 = k + 2 :=
          standardTournament_isSource_iff.mp (mem_players_iff.mp (Finset.mem_sdiff.mp hv_pout).1)
        omega
      rw [hemp, Finset.card_empty]
    have h_one_term : ∀ x ∈ Mx, x.1.1 = k + 1 → ((inNeighbors S x) ∩ Pout).card / 2 = 1 := by
      intro x hx hxk
      have hx_m : x ∈ matchVertices S := (Finset.mem_filter.mp hx).1
      have hxb : x.2 ⟨0, by omega⟩ = true := by
        by_contra hbf
        exact (Finset.mem_filter.mp hx).2
          (mem_subtournament_stdHalfRoot_iff.mpr ⟨by omega, Bool.eq_false_of_not_eq_true hbf⟩)
      have hsub : inNeighbors S x ⊆ Pout := fun v hv ↦ by
        obtain ⟨hv1, hv2⟩ := standardTournament_adj.mp (mem_inNeighbors_iff.mp hv)
        have hv_p : v ∈ players S :=
          mem_players_iff.mpr (standardTournament_isSource_iff.mpr (by omega))
        refine Finset.mem_sdiff.mpr ⟨hv_p, fun hvu ↦ ?_⟩
        obtain ⟨hv_ge1, hvb⟩ := mem_subtournament_stdHalfRoot_iff.mp (fun a ha ↦ by
          rw [reachingPlayers_of_isSource (mem_players_iff.mp hv_p), Finset.mem_singleton] at ha
          exact ha ▸ hvu : reachingPlayers S v ⊆ reachingPlayers S u)
        exact Bool.false_ne_true (hvb.symm.trans ((hv2 ⟨0, by omega⟩).trans hxb))
      rw [Finset.inter_eq_left.mpr hsub, card_inNeighbors,
        inDegree_standardTournament_of_not_isSource (mem_matchVertices_iff.mp hx_m)]
    let F := Mx.filter (fun x ↦ x.1.1 = k + 1)
    have hF_card : F.card = 2 ^ k := by
      let eF : ↥F ≃ (Fin k → Bool) :=
        { toFun := fun x i ↦
            have hxk : x.1.1.1 = k + 1 := (Finset.mem_filter.mp x.2).2
            x.1.2 ⟨i.1 + 1, by omega⟩
          invFun := fun f ↦
            let v : StdTourVert (k + 2) := ⟨⟨k + 1, by omega⟩, fun i ↦
              if h : i.1 = 0 then true else f ⟨i.1 - 1, by have hi := i.2; dsimp at hi; omega⟩⟩
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨by rw [mem_matchVertices_iff, standardTournament_isSource_iff]; simp [v],
               fun hsub ↦ by
                 obtain ⟨_, hb⟩ := mem_subtournament_stdHalfRoot_iff.mp hsub; simp [v] at hb⟩,
              rfl⟩⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
            have hxk : x.1.1 = k + 1 := (Finset.mem_filter.mp hx).2
            have hxb : x.2 ⟨0, by omega⟩ = true := by
              by_contra hbf
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                (mem_subtournament_stdHalfRoot_iff.mpr ⟨by omega, Bool.eq_false_of_not_eq_true hbf⟩)
            refine stdTourVert_ext (by simp [hxk]) fun i _ hix ↦ ?_
            dsimp; split_ifs with hi0
            · subst hi0; exact hxb.symm
            · exact congrArg x.2 (Fin.ext (by dsimp; omega))
          right_inv := fun f ↦ by funext i; simp }
      rw [← Fintype.card_coe F, Fintype.card_congr eF, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    have h𝒜_eq : 𝒜.card = 2 ^ k := by
      rw [h𝒜_card]; change ∑ x ∈ Mx, ((inNeighbors S x) ∩ Pout).card / 2 = 2 ^ k
      rw [← Finset.sum_filter_add_sum_filter_not Mx (fun x ↦ x.1.1 = k + 1)]
      have h1 : ∑ x ∈ F, ((inNeighbors S x) ∩ Pout).card / 2 = ∑ _x ∈ F, 1 :=
        Finset.sum_congr rfl fun x hx ↦
          h_one_term x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      have h2 : ∑ x ∈ Mx.filter (fun x ↦ ¬ x.1.1 = k + 1),
          ((inNeighbors S x) ∩ Pout).card / 2 = 0 := Finset.sum_eq_zero fun x hx ↦
        h_zero_term x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      change ∑ x ∈ F, _ + ∑ x ∈ Mx.filter (fun x ↦ ¬ x.1.1 = k + 1), _ = 2 ^ k
      rw [h1, h2, add_zero, Finset.sum_const, smul_eq_mul, mul_one, hF_card]
    have hu_card : (reachingPlayers S u).card = 2 ^ (k + 1) := by
      let hSu := hS.isSingleEliminationTournament_subtournament u
      rw [← subtournament_card_reachingPlayers S u ⟨u, Subset.refl _⟩, ← hS.subtournament_sink u,
        hSu.reachingPlayers_sink, ← iso_card_players_eq (standardTournamentSubIso (k + 1) false),
        card_players_standardTournament]
    have hPout_card : Pout.card = 2 ^ (k + 1) := by
      rw [Finset.card_sdiff_of_subset (reachingPlayers_subset_players S u),
        card_players_standardTournament, hu_card, Nat.pow_succ]; omega
    obtain ⟨ℬ, hℬ_card, hℬ_res⟩ :=
      exists_isResolvingSet_of_partition hS u ℬu hℬu_ne 𝒜 h𝒜_ne h𝒜_disj h𝒜_union h𝒜_pair
    refine ⟨ℬ, ?_, fun σ ↦ ?_⟩
    · rw [hℬ_card]; change Pout.card + (ℬu.card - 𝒜.card) = 2 ^ (k + 1)
      rw [hPout_card, hℬu_card, h𝒜_eq, Nat.sub_self, add_zero]
    · refine hℬ_res σ ?_
      let σ₀ := (subScoringSystem hS u σ).mapIso φ.symm
      have hσ_eq : σ₀.mapIso φ = subScoringSystem hS u σ := by
        ext y; exact congrArg (subScoringSystem hS u σ) (Subtype.ext (φ.apply_symm_apply y.1))
      rw [← hσ_eq]; exact isResolvingSet_mapIso φ (hℬ₀_res σ₀)

/-- **Theorem 1** (`\label{standard}`, `Brackets.tex:242–246`): If `S` is a standard
single-elimination tournament on `n ≥ 2` players, then `dim(S, σ) = n / 2` for every scoring
system `σ`, and there exists a set `ℬ` of `n / 2` brackets which is `σ`-resolving for every `σ`.
-/
theorem isStandardTournament_metricDim_and_universal_resolvingSet
    {V : Type*} [Fintype V] {S : Digraph V}
    (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card) :
    (∀ σ : ScoringSystem S, metricDim S σ = (players S).card / 2) ∧
      ∃ ℬ : Finset (Bracket S), ℬ.card = (players S).card / 2 ∧
        ∀ σ : ScoringSystem S, IsResolvingSet σ (ℬ : Set (Bracket S)) := by
  obtain ⟨k, ⟨φ⟩⟩ := hS
  have hcard : (players S).card = 2 ^ k := by
    rw [← iso_card_players_eq φ, card_players_standardTournament]
  cases k with
  | zero => rw [pow_zero] at hcard; omega
  | succ m =>
    have hhalf : (players S).card / 2 = 2 ^ m := by
      rw [hcard, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    obtain ⟨ℬ₀, hℬ₀_card, hℬ₀_res⟩ := standardTournament_universal_resolvingSet m
    let ℬ : Finset (Bracket S) := ℬ₀.map (Bracket.equivOfIso φ.symm).toEmbedding
    have hℬ_card : ℬ.card = (players S).card / 2 := by rw [Finset.card_map, hℬ₀_card, hhalf]
    have hℬ_res : ∀ σ : ScoringSystem S, IsResolvingSet σ (ℬ : Set (Bracket S)) := fun σ ↦ by
      have hσ_eq : (σ.mapIso φ).mapIso φ.symm = σ := by
        ext x; exact congrArg σ (Subtype.ext (φ.symm_apply_apply x.1))
      rw [← hσ_eq]; exact isResolvingSet_mapIso φ.symm (hℬ₀_res (σ.mapIso φ))
    refine ⟨fun σ ↦ le_antisymm (hℬ_card ▸ metricDim_le_of_isResolvingSet (hℬ_res σ)) ?_,
      ℬ, hℬ_card, hℬ_res⟩
    rw [hhalf, ← metricDim_mapIso_eq φ σ]
    exact metricDim_ge_half_standardTournament m (σ.mapIso φ)

/-- **Standard tournament resolving-number lower bound** (`Brackets.tex:282`): For every standard
single-elimination tournament `S` with `n ≥ 2` players and every scoring system `σ`,
`res(S, σ) > (1 - 2 / n) * 2 ^ (n - 1)`. -/
theorem IsStandardTournament.resolvingNumber_gt_lower_bound {V : Type*} [Fintype V]
    {S : Digraph V} (hS : IsStandardTournament S) (h2 : 2 ≤ (players S).card)
    (σ : ScoringSystem S) :
    (1 - 2 / ((players S).card : ℝ)) * (2 : ℝ) ^ ((players S).card - 1) <
      (resolvingNumber S σ : ℝ) := by
  have hgt := resolvingNumber_gt_one_sub_two_mul_qMax hS.isSingleEliminationTournament h2 σ
  rw [hS.qMax_eq, hS.card_bracket_eq, mul_one_div] at hgt
  push_cast at hgt; exact hgt

end TheoremOneAndFigureOne
end Papers.arxiv_2602_06950
