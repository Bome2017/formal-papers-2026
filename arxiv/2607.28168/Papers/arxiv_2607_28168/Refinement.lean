module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "On Leader Selection for
   Strong Structural Controllability in Matrix-Weighted Networks", arXiv:2607.28168,
   https://arxiv.org/abs/2607.28168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28168.Defs
public import PaperLib.InformationTheory.Entropy.Tsallis

/-!
# Multi-Layer Weisfeiler–Lehman Refinement and Symmetry-Breaking Leader Selection

This module formalizes Section III.C–III.E of Lanhao Zhao, *On Leader Selection for Strong
Structural Controllability in Matrix-Weighted Networks* (`arXiv:2607.28168`):

* **Multi-Layer Weisfeiler–Lehman (WL) Refinement**: initial leader/follower coloring
  `wlInitColor` (`eq:wl_init`), iterative matrix-weight multiset neighbor-signature refinement
  `wlRefineStep`, stabilized coloring `wlColor` in at most `Fintype.card V` steps, and the
  induced maximal generalized equitable partition `wlPartition` (`wlPartition_leader_singleton`,
  `wlPartition_isEquitable`, `wlPartition_refines_insert`,
  `wlPartition_strict_refines_of_mem_nontrivial`).
* **Greedy WL-Based Selection (`GWLS`, Section III.C)**: total dimensional out-degree
  `totalLayerOutDegree` (`eq:out_degree`), greedy symmetry-breaking step `gwlsStep`, multi-step
  selection `gwlsSelect`, and Theorem 2 (`gwls_completeness`).
* **Submodular Bound Maximization (`SBM`, Section III.D)**: equitable-partition upper bound
  `epUpperBound`, marginal gain `epMarginalGain` (`eq:marginal_gain`), greedy maximization
  `sbmStep` / `sbmSelect`, and Theorem 3 (`sbm_monotonicity`).
* **Partition Entropy Maximization (`PEM`, Section III.E)**: structural partition Shannon entropy
  `partitionEntropy` (`eq:entropy`) via `InformationTheory.finiteShannonEntropy`, strict
  subadditivity `negMulLog_strictSubadditive`, strict entropy increase under refinement
  `partitionEntropy_lt_of_strict_refinement`, greedy entropy maximization `pemStep` / `pemSelect`,
  and Theorem 4 (`pem_strict_convergence`).

## Main declarations

* `Papers.arxiv_2607_28168.wlInitColor`, `Papers.arxiv_2607_28168.wlRefineStep`,
  `Papers.arxiv_2607_28168.wlColor`, `Papers.arxiv_2607_28168.wlPartition`.
* `Papers.arxiv_2607_28168.wlPartition_leader_singleton`,
  `Papers.arxiv_2607_28168.wlPartition_isEquitable`,
  `Papers.arxiv_2607_28168.wlPartition_refines_insert`,
  `Papers.arxiv_2607_28168.wlPartition_strict_refines_of_mem_nontrivial`.
* `Papers.arxiv_2607_28168.totalLayerOutDegree`, `Papers.arxiv_2607_28168.gwlsStep`,
  `Papers.arxiv_2607_28168.gwlsSelect`, `Papers.arxiv_2607_28168.gwls_completeness`.
* `Papers.arxiv_2607_28168.epUpperBound`, `Papers.arxiv_2607_28168.epMarginalGain`,
  `Papers.arxiv_2607_28168.sbmStep`, `Papers.arxiv_2607_28168.sbmSelect`,
  `Papers.arxiv_2607_28168.sbm_monotonicity`.
* `Papers.arxiv_2607_28168.partProb`, `Papers.arxiv_2607_28168.partitionEntropy`,
  `Papers.arxiv_2607_28168.negMulLog_strictSubadditive`,
  `Papers.arxiv_2607_28168.partitionEntropy_le_log_card`,
  `Papers.arxiv_2607_28168.partitionEntropy_eq_log_card_iff`,
  `Papers.arxiv_2607_28168.partitionEntropy_lt_of_strict_refinement`,
  `Papers.arxiv_2607_28168.entropyMarginalGain`, `Papers.arxiv_2607_28168.pemStep`,
  `Papers.arxiv_2607_28168.pemSelect`, `Papers.arxiv_2607_28168.pem_strict_convergence`.

## Source correspondence

Corresponds to `0730ldzxz.tex` (`arXiv:2607.28168`), Section III.C
(`eq:wl_init`, `eq:out_degree`, Algorithm 1, Theorem 2), Section III.D (`eq:marginal_gain`,
Algorithm 2, Theorem 3), and Section III.E (`eq:entropy`, Algorithm 3, Theorem 4).

## Formalization Notes

None in this refinement and leader-selection module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_28168

section PartitionHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable abbrev colorPartition {α : Type*} (f : V → α) :
    Finpartition (Finset.univ : Finset V) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker f)

private lemma mem_part_colorPartition_iff {α : Type*} (f : V → α) (u v : V) :
    u ∈ (colorPartition f).part v ↔ f v = f u := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

private lemma colorPartition_le_of_imp {α β : Type*} {g : V → α} {f : V → β}
    (h : ∀ u v : V, g u = g v → f u = f v) :
    colorPartition g ≤ colorPartition f := by
  intro b hb
  obtain ⟨v, hv⟩ := (colorPartition g).nonempty_of_mem_parts hb
  have hbeq : (colorPartition g).part v = b := (colorPartition g).part_eq_of_mem hb hv
  refine ⟨(colorPartition f).part v, (colorPartition f).part_mem.2 (Finset.mem_univ v), ?_⟩
  intro u hu
  rw [← hbeq, mem_part_colorPartition_iff] at hu
  rw [mem_part_colorPartition_iff]
  exact h v u hu

private lemma le_and_card_eq_imp_eq {P Q : Finpartition (Finset.univ : Finset V)}
    (hle : P ≤ Q) (hcard : P.parts.card ≤ Q.parts.card) : P = Q := by
  have hex : ∀ b : Q.parts, ∃ a ∈ P.parts, a ≤ b.1 := fun b ↦ P.exists_le_of_le hle b.2
  let f : Q.parts → P.parts := fun b ↦ ⟨Classical.choose (hex b), (Classical.choose_spec (hex b)).1⟩
  have hfsub : ∀ b : Q.parts, (f b).1 ⊆ b.1 := fun b ↦ (Classical.choose_spec (hex b)).2
  have hinj : Function.Injective f := by
    intro b₁ b₂ heq
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (f b₁).2
    have hx1 : x ∈ b₁.1 := hfsub b₁ hx
    have hx2 : x ∈ b₂.1 := hfsub b₂ (heq ▸ hx)
    exact Subtype.ext (Q.eq_of_mem_parts b₁.2 b₂.2 hx1 hx2)
  have hcard_le : Fintype.card P.parts ≤ Fintype.card Q.parts := by simpa using hcard
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard_le⟩
  have hpart_eq : ∀ b : Q.parts, (f b).1 = b.1 := by
    intro b
    refine le_antisymm (hfsub b) fun x hx ↦ ?_
    obtain ⟨p, hp, hxp⟩ := P.exists_mem (Finset.mem_univ x)
    obtain ⟨q, hq⟩ := hbij.2 ⟨p, hp⟩
    have hxq : x ∈ q.1 := by
      have hp_eq : p = (f q).1 := congrArg Subtype.val hq.symm
      exact hfsub q (hp_eq ▸ hxp)
    have hqb : q = b := Subtype.ext (Q.eq_of_mem_parts q.2 b.2 hxq hx)
    have hp_fb : p = (f b).1 := congrArg Subtype.val (hq.symm.trans (congrArg f hqb))
    exact hp_fb ▸ hxp
  ext a
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hbij.2 ⟨a, ha⟩
    have ha_fb : (f b).1 = a := congrArg Subtype.val hb
    rw [← ha_fb, hpart_eq b]
    exact b.2
  · rw [← show (⟨a, ha⟩ : Q.parts).1 = a from rfl, ← hpart_eq ⟨a, ha⟩]
    exact (f ⟨a, ha⟩).2

private lemma colorPartition_eq_iff_imp {α β : Type*} {g : V → α} {f : V → β}
    (h : ∀ u v : V, g u = g v → f u = f v)
    (hcard : (colorPartition g).parts.card ≤ (colorPartition f).parts.card) :
    ∀ u v : V, f u = f v → g u = g v := by
  have heq : colorPartition g = colorPartition f :=
    le_and_card_eq_imp_eq (colorPartition_le_of_imp h) hcard
  intro u v huv
  have hu : u ∈ (colorPartition g).part v := by
    rw [heq, mem_part_colorPartition_iff]
    exact huv.symm
  exact ((mem_part_colorPartition_iff g u v).mp hu).symm

private lemma exists_mem_parts_two_le_card_of_card_lt
    (π : Finpartition (Finset.univ : Finset V)) (hlt : π.parts.card < Fintype.card V) :
    ∃ c ∈ π.parts, 2 ≤ c.card := by
  by_contra! hall
  have hsum : ∑ c ∈ π.parts, c.card = Fintype.card V := by
    simpa using π.sum_card_parts
  have hle : ∑ c ∈ π.parts, c.card ≤ ∑ _c ∈ π.parts, 1 := by
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hlt2 := hall c hc
    omega
  simp at hle
  omega

private lemma card_parts_eq_card_iff_all_singleton
    (π : Finpartition (Finset.univ : Finset V)) :
    π.parts.card = Fintype.card V ↔ ∀ c ∈ π.parts, c.card = 1 := by
  constructor
  · intro hcard c hc
    have hpos : 1 ≤ c.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hc)
    by_contra hne1
    have hge2 : 2 ≤ c.card := by omega
    have hsum : ∑ b ∈ π.parts, b.card = Fintype.card V := by simpa using π.sum_card_parts
    have hsplit : ∑ b ∈ π.parts, b.card = c.card + ∑ b ∈ π.parts.erase c, b.card :=
      (Finset.add_sum_erase π.parts _ hc).symm
    have herase : (π.parts.erase c).card ≤ ∑ b ∈ π.parts.erase c, b.card := by
      have : (π.parts.erase c).card = ∑ _b ∈ π.parts.erase c, 1 := by simp
      rw [this]
      exact Finset.sum_le_sum fun b hb ↦
        Finset.card_pos.mpr (π.nonempty_of_mem_parts (Finset.mem_of_mem_erase hb))
    have herase_card : (π.parts.erase c).card + 1 = π.parts.card :=
      Finset.card_erase_add_one hc
    omega
  · intro hall
    have hsum : ∑ c ∈ π.parts, c.card = Fintype.card V := by simpa using π.sum_card_parts
    have h1 : ∑ c ∈ π.parts, c.card = π.parts.card := by
      have : π.parts.card = ∑ _c ∈ π.parts, 1 := by simp
      rw [this]
      exact Finset.sum_congr rfl fun c hc ↦ hall c hc
    omega

end PartitionHelpers

section WLRefinement

variable {V : Type*} {d : ℕ}

/-- Initial multi-layer Weisfeiler–Lehman color (`eq:wl_init`): each leader $v \in V_L$ receives a
unique identifier `some v`, while every follower $v \notin V_L$ receives `none`. -/
@[expose] def wlInitColor [DecidableEq V] (leaders : Finset V) (v : V) : Option V :=
  if v ∈ leaders then some v else none

/-- Definitional unfolding of `wlInitColor`. -/
theorem wlInitColor_def [DecidableEq V] (leaders : Finset V) (v : V) :
    wlInitColor leaders v = if v ∈ leaders then some v else none :=
  rfl

/-- Initial WL color of a leader vertex `v ∈ leaders`. -/
@[simp]
theorem wlInitColor_of_mem [DecidableEq V] {leaders : Finset V} {v : V} (hv : v ∈ leaders) :
    wlInitColor leaders v = some v := by
  simp [wlInitColor_def, hv]

/-- Initial WL color of a follower vertex `v ∉ leaders`. -/
@[simp]
theorem wlInitColor_of_notMem [DecidableEq V] {leaders : Finset V} {v : V} (hv : v ∉ leaders) :
    wlInitColor leaders v = none := by
  simp [wlInitColor_def, hv]

/-- Two vertices share the same initial WL color iff they are equal or both are followers. -/
theorem wlInitColor_eq_iff [DecidableEq V] (leaders : Finset V) (u v : V) :
    wlInitColor leaders u = wlInitColor leaders v ↔ u = v ∨ (u ∉ leaders ∧ v ∉ leaders) := by
  by_cases hu : u ∈ leaders <;> by_cases hv : v ∈ leaders
  · simp [hu, hv]
  · exact ⟨fun h ↦ by simp [hu, hv] at h,
      fun h ↦ by rcases h with rfl | ⟨h1, _⟩ <;> contradiction⟩
  · exact ⟨fun h ↦ by simp [hu, hv] at h,
      fun h ↦ by rcases h with rfl | ⟨_, h2⟩ <;> contradiction⟩
  · simp [hu, hv]

/-- Type family of $t$-step multi-layer Weisfeiler–Lehman color signatures. -/
abbrev WLColor (V : Type*) (d : ℕ) : ℕ → Type _
  | 0 => Option V
  | t + 1 => WLColor V d t × (Matrix (Fin d) (Fin d) ℝ × WLColor V d t → ℕ)

/-- One step of multi-layer Weisfeiler–Lehman color refinement, pairing the current color $c_t(i)$
with the multiset histogram of incoming matrix weights and neighbor colors
`(G.weight i j, c_t j)`. -/
@[expose] noncomputable def wlRefineStep [Fintype V] {t : ℕ}
    (G : MatrixWeightedGraph V d) (c : V → WLColor V d t) (i : V) :
    WLColor V d (t + 1) := by
  classical
  exact (c i, fun p ↦ (Finset.univ.filter fun j ↦ G.weight i j = p.1 ∧ c j = p.2).card)

/-- Definitional unfolding of `wlRefineStep`. -/
theorem wlRefineStep_def [Fintype V] {t : ℕ}
    (G : MatrixWeightedGraph V d) (c : V → WLColor V d t) (i : V) :
    wlRefineStep G c i = by
      classical
      exact (c i, fun p ↦ (Finset.univ.filter fun j ↦ G.weight i j = p.1 ∧ c j = p.2).card) :=
  rfl

/-- Iterated $t$-step multi-layer Weisfeiler–Lehman coloring starting from `wlInitColor leaders`. -/
@[expose] noncomputable def wlColorIter [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    (t : ℕ) → V → WLColor V d t
  | 0 => wlInitColor leaders
  | t + 1 => wlRefineStep G (wlColorIter G leaders t)

/-- Base case (`t = 0`) of `wlColorIter`. -/
@[simp]
theorem wlColorIter_zero [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    wlColorIter G leaders 0 = wlInitColor leaders :=
  rfl

/-- Inductive step (`t + 1`) of `wlColorIter`. -/
@[simp]
theorem wlColorIter_succ [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) (t : ℕ) :
    wlColorIter G leaders (t + 1) = wlRefineStep G (wlColorIter G leaders t) :=
  rfl

/-- Stabilized multi-layer Weisfeiler–Lehman coloring obtained after `Fintype.card V` refinement
rounds. -/
@[expose] noncomputable def wlColor [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    V → WLColor V d (Fintype.card V) :=
  wlColorIter G leaders (Fintype.card V)

/-- Definitional unfolding of `wlColor`. -/
theorem wlColor_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    wlColor G leaders = wlColorIter G leaders (Fintype.card V) :=
  rfl

/-- The maximal generalized equitable partition $\pi_{EP}(V_L)$ induced by the stabilized
multi-layer Weisfeiler–Lehman coloring `wlColor G leaders`. -/
@[expose] noncomputable def wlPartition [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    Finpartition (Finset.univ : Finset V) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (wlColor G leaders))

/-- Definitional unfolding of `wlPartition`. -/
theorem wlPartition_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    wlPartition G leaders = by
      classical
      exact Finpartition.ofSetoid (Setoid.ker (wlColor G leaders)) :=
  rfl

/-- Membership in the cell of `v` under `wlPartition G leaders`. -/
theorem mem_part_wlPartition_iff [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) (u v : V) :
    u ∈ (wlPartition G leaders).part v ↔ wlColor G leaders v = wlColor G leaders u := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

private lemma wlColorIter_succ_imp [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) (t : ℕ) (u v : V)
    (h : wlColorIter G leaders (t + 1) u = wlColorIter G leaders (t + 1) v) :
    wlColorIter G leaders t u = wlColorIter G leaders t v :=
  congrArg Prod.fst h

private lemma wlColorIter_imp_wlInitColor [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    ∀ (t : ℕ) (u v : V), wlColorIter G leaders t u = wlColorIter G leaders t v →
      wlInitColor leaders u = wlInitColor leaders v
  | 0, _, _, h => h
  | t + 1, u, v, h =>
    wlColorIter_imp_wlInitColor G leaders t u v (wlColorIter_succ_imp G leaders t u v h)

private lemma wlRefineStep_snd_spec [Fintype V] {t : ℕ}
    (G : MatrixWeightedGraph V d) (c : V → WLColor V d t) (i : V)
    (p : Matrix (Fin d) (Fin d) ℝ × WLColor V d t) :
    ∃ (inst : DecidablePred fun j ↦ G.weight i j = p.1 ∧ c j = p.2),
      (wlRefineStep G c i).2 p = (@Finset.filter V _ inst Finset.univ).card :=
  ⟨_, rfl⟩

private lemma wlRefineStep_preserves_rel [Fintype V] {t : ℕ}
    (G : MatrixWeightedGraph V d) (c : V → WLColor V d t)
    (hrel : ∀ u v : V, c u = c v → wlRefineStep G c u = wlRefineStep G c v) :
    ∀ u v : V, wlRefineStep G c u = wlRefineStep G c v →
      wlRefineStep G (wlRefineStep G c) u = wlRefineStep G (wlRefineStep G c) v := by
  intro u v huv
  refine Prod.ext huv (funext fun p ↦ ?_)
  rcases p with ⟨W, col⟩
  by_cases hex : ∃ j₀ : V, wlRefineStep G c j₀ = col
  · obtain ⟨j₀, rfl⟩ := hex
    have hcard_x : ∀ x : V,
        (wlRefineStep G (wlRefineStep G c) x).2 (W, wlRefineStep G c j₀) =
        (wlRefineStep G c x).2 (W, c j₀) := by
      intro x
      obtain ⟨inst₁, h₁⟩ := wlRefineStep_snd_spec G (wlRefineStep G c) x (W, wlRefineStep G c j₀)
      obtain ⟨inst₂, h₂⟩ := wlRefineStep_snd_spec G c x (W, c j₀)
      rw [h₁, h₂]
      refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro j hj
        have hj' := ((@Finset.mem_filter _ _ inst₁ _ _).mp hj).2
        exact (@Finset.mem_filter _ _ inst₂ _ _).mpr
          ⟨Finset.mem_univ j, hj'.1, congrArg Prod.fst hj'.2⟩
      · intro j hj
        have hj' := ((@Finset.mem_filter _ _ inst₂ _ _).mp hj).2
        exact ⟨j, (@Finset.mem_filter _ _ inst₁ _ _).mpr
          ⟨Finset.mem_univ j, hj'.1, hrel j j₀ hj'.2⟩, rfl⟩
    exact (hcard_x u).trans
      ((congrFun (congrArg Prod.snd huv) (W, c j₀)).trans (hcard_x v).symm)
  · push Not at hex
    have hempty : ∀ x : V, (wlRefineStep G (wlRefineStep G c) x).2 (W, col) = 0 := by
      intro x
      obtain ⟨inst₁, h₁⟩ := wlRefineStep_snd_spec G (wlRefineStep G c) x (W, col)
      rw [h₁, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      exact hex j ((@Finset.mem_filter _ _ inst₁ _ _).mp hj).2.2
    exact (hempty u).trans (hempty v).symm

private lemma wlColorIter_fixed_from [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) (t : ℕ)
    (hfix : ∀ u v : V, wlColorIter G leaders t u = wlColorIter G leaders t v →
      wlColorIter G leaders (t + 1) u = wlColorIter G leaders (t + 1) v) :
    ∀ (k : ℕ) (u v : V), wlColorIter G leaders (t + k) u = wlColorIter G leaders (t + k) v →
      wlColorIter G leaders (t + k + 1) u = wlColorIter G leaders (t + k + 1) v
  | 0, u, v, h => hfix u v h
  | k + 1, u, v, h =>
    wlRefineStep_preserves_rel G (wlColorIter G leaders (t + k))
      (wlColorIter_fixed_from G leaders t hfix k) u v h

/-- Multi-layer Weisfeiler–Lehman refinement stabilizes after at most `Fintype.card V` steps:
two vertices have the same color at step `Fintype.card V` iff they have the same color at step
`Fintype.card V + 1`. -/
theorem wlColor_stabilizes [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) (u v : V) :
    wlColor G leaders u = wlColor G leaders v ↔
      wlRefineStep G (wlColor G leaders) u = wlRefineStep G (wlColor G leaders) v := by
  refine ⟨?_, fun h ↦ congrArg Prod.fst h⟩
  by_cases hemp : IsEmpty V
  · exact IsEmpty.elim hemp u
  · have hne : Nonempty V := not_isEmpty_iff.mp hemp
    let cardAt : ℕ → ℕ := fun t ↦ (colorPartition (wlColorIter G leaders t)).parts.card
    have hmono : ∀ t : ℕ, cardAt t ≤ cardAt (t + 1) := fun t ↦
      Finpartition.card_mono (colorPartition_le_of_imp (wlColorIter_succ_imp G leaders t))
    have hle_n : ∀ t : ℕ, cardAt t ≤ Fintype.card V := fun t ↦
      by simpa using (colorPartition (wlColorIter G leaders t)).card_parts_le_card
    have hpos0 : 1 ≤ cardAt 0 := by
      have hp : (colorPartition (wlColorIter G leaders 0)).parts.Nonempty :=
        Finpartition.parts_nonempty _ (Finset.univ_nonempty.ne_empty)
      exact Finset.card_pos.mpr hp
    have hex_eq : ∃ t < Fintype.card V, cardAt (t + 1) ≤ cardAt t := by
      by_contra! hstrict
      have hgrow : ∀ k ≤ Fintype.card V, cardAt 0 + k ≤ cardAt k := by
        intro k hk
        induction k with
        | zero => simp
        | succ m ih =>
          have hm : m < Fintype.card V := Nat.lt_of_succ_le hk
          have h1 := ih (Nat.le_of_succ_le hk)
          have h2 := hstrict m hm
          omega
      have htop := hgrow (Fintype.card V) le_rfl
      have hbound := hle_n (Fintype.card V)
      omega
    obtain ⟨t, ht_lt, ht_le⟩ := hex_eq
    have hfix_t : ∀ a b : V, wlColorIter G leaders t a = wlColorIter G leaders t b →
        wlColorIter G leaders (t + 1) a = wlColorIter G leaders (t + 1) b :=
      colorPartition_eq_iff_imp (wlColorIter_succ_imp G leaders t) ht_le
    have hsplit : Fintype.card V = t + (Fintype.card V - t) := (Nat.add_sub_of_le ht_lt.le).symm
    rw [wlColor_def, hsplit]
    exact wlColorIter_fixed_from G leaders t hfix_t (Fintype.card V - t) u v

/-- Every leader vertex `v ∈ leaders` belongs to a singleton cell `{v}` in
`wlPartition G leaders`. -/
theorem wlPartition_leader_singleton [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) {leaders : Finset V} {v : V} (hv : v ∈ leaders) :
    {v} ∈ (wlPartition G leaders).parts := by
  have hpart : (wlPartition G leaders).part v = {v} := by
    ext u
    rw [mem_part_wlPartition_iff, Finset.mem_singleton]
    refine ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩
    have hinit := wlColorIter_imp_wlInitColor G leaders (Fintype.card V) v u heq
    rw [wlInitColor_of_mem hv, wlInitColor_def] at hinit
    split_ifs at hinit with hu
    exact (Option.some.inj hinit).symm
  rw [← hpart]
  exact (wlPartition G leaders).part_mem.2 (Finset.mem_univ v)

/-- The stabilized WL partition `wlPartition G leaders` is a generalized equitable partition
(`eq:ep_def`): any two vertices `r, s` in the same cell have identical aggregate incoming weight
matrices from every cell `c₂`. -/
theorem wlPartition_isEquitable [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V)
    {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ (wlPartition G leaders).parts)
    (hc₂ : c₂ ∈ (wlPartition G leaders).parts)
    {r s : V} (hr : r ∈ c₁) (hs : s ∈ c₁) :
    ∑ t ∈ c₂, G.weight r t = ∑ t ∈ c₂, G.weight s t := by
  classical
  have hrs_col : wlColor G leaders r = wlColor G leaders s := by
    have h1 : (wlPartition G leaders).part r = c₁ :=
      (wlPartition G leaders).part_eq_of_mem hc₁ hr
    have h2 : s ∈ (wlPartition G leaders).part r := h1.symm ▸ hs
    exact (mem_part_wlPartition_iff G leaders s r).mp h2
  have hrs_ref := (wlColor_stabilizes G leaders r s).mp hrs_col
  obtain ⟨u₀, hu₀⟩ := (wlPartition G leaders).nonempty_of_mem_parts hc₂
  have hc₂_eq : c₂ = Finset.univ.filter fun t ↦ wlColor G leaders t = wlColor G leaders u₀ := by
    ext t
    have hpart : (wlPartition G leaders).part u₀ = c₂ :=
      (wlPartition G leaders).part_eq_of_mem hc₂ hu₀
    rw [← hpart, mem_part_wlPartition_iff]
    simp [eq_comm]
  let WSet : Finset (Matrix (Fin d) (Fin d) ℝ) :=
    c₂.image (G.weight r) ∪ c₂.image (G.weight s)
  have hsum_x : ∀ x : V, (∀ t ∈ c₂, G.weight x t ∈ WSet) →
      ∑ t ∈ c₂, G.weight x t =
        ∑ W ∈ WSet, (Finset.univ.filter fun t ↦
          G.weight x t = W ∧ wlColor G leaders t = wlColor G leaders u₀).card • W := by
    intro x hxW
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.weight x) (t := WSet) hxW]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    have hcongr : ∑ t ∈ c₂.filter (fun t ↦ G.weight x t = W), G.weight x t =
        ∑ _t ∈ c₂.filter (fun t ↦ G.weight x t = W), W :=
      Finset.sum_congr rfl fun _ ht ↦ (Finset.mem_filter.mp ht).2
    rw [hcongr, Finset.sum_const, hc₂_eq]
    congr 1
    congr 1
    ext t
    simp [and_comm]
  rw [hsum_x r fun t ht ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
    hsum_x s fun t ht ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have hcnt := congrFun (congrArg Prod.snd hrs_ref) (W, wlColor G leaders u₀)
  dsimp only [wlRefineStep_def] at hcnt
  rw [hcnt]

private lemma wlRefineStep_refines_of_imp [Fintype V] {t : ℕ}
    (G : MatrixWeightedGraph V d) {c' c : V → WLColor V d t}
    (himp : ∀ u w : V, c' u = c' w → c u = c w) :
    ∀ u w : V, wlRefineStep G c' u = wlRefineStep G c' w →
      wlRefineStep G c u = wlRefineStep G c w := by
  classical
  intro u w huw
  refine Prod.ext (himp u w (congrArg Prod.fst huw)) (funext fun p ↦ ?_)
  rcases p with ⟨W, col⟩
  let cols' : Finset (WLColor V d t) :=
    (Finset.univ.image c').filter fun col' ↦ ∀ j : V, c' j = col' → c j = col
  have hcard_x : ∀ x : V,
      (Finset.univ.filter fun j ↦ G.weight x j = W ∧ c j = col).card =
      ∑ col' ∈ cols', (Finset.univ.filter fun j ↦ G.weight x j = W ∧ c' j = col').card := by
    intro x
    let S_x := Finset.univ.filter fun j ↦ G.weight x j = W ∧ c j = col
    have hmaps : ∀ j ∈ S_x, c' j ∈ cols' := fun j hj ↦ by
      simp only [S_x, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [cols', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨j, rfl⟩, fun j' hj' ↦ (himp j' j hj').trans hj.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun col' hcol' ↦ ?_
    simp only [cols', Finset.mem_filter] at hcol'
    congr 1
    ext j
    simp only [S_x, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hW, _⟩, hc'⟩ ↦ ⟨hW, hc'⟩, fun ⟨hW, hc'⟩ ↦ ⟨⟨hW, hcol'.2 j hc'⟩, hc'⟩⟩
  dsimp only [wlRefineStep]
  rw [hcard_x u, hcard_x w]
  refine Finset.sum_congr rfl fun col' _ ↦ ?_
  exact congrFun (congrArg Prod.snd huw) (W, col')

private lemma wlColorIter_insert_imp [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) (v : V) :
    ∀ (t : ℕ) (u w : V),
      wlColorIter G (insert v leaders) t u = wlColorIter G (insert v leaders) t w →
      wlColorIter G leaders t u = wlColorIter G leaders t w
  | 0, u, w, h => by
    dsimp only [wlColorIter] at h ⊢
    rw [wlInitColor_eq_iff] at h ⊢
    rcases h with rfl | ⟨hu, hw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨fun hmem ↦ hu (Finset.mem_insert_of_mem hmem),
        fun hmem ↦ hw (Finset.mem_insert_of_mem hmem)⟩
  | t + 1, u, w, h =>
    wlRefineStep_refines_of_imp G (wlColorIter_insert_imp G leaders v t) u w h

/-- Adding a new leader `v` refines the stabilized WL partition (`wlPartition G (insert v S) ≤
wlPartition G S`). -/
theorem wlPartition_refines_insert [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (leaders : Finset V) (v : V) :
    wlPartition G (insert v leaders) ≤ wlPartition G leaders := by
  classical
  exact colorPartition_le_of_imp (wlColorIter_insert_imp G leaders v (Fintype.card V))

/-- Selecting a vertex `v` inside a non-trivial cell `c` (`2 ≤ c.card`) strictly increases the
number of cells in `wlPartition` by at least `1`, and `v` was not already in `leaders`. -/
theorem wlPartition_strict_refines_of_mem_nontrivial [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) {leaders : Finset V}
    {c : Finset V} (hc : c ∈ (wlPartition G leaders).parts) (hc2 : 2 ≤ c.card)
    {v : V} (hv : v ∈ c) :
    v ∉ leaders ∧
      (wlPartition G leaders).parts.card + 1 ≤ (wlPartition G (insert v leaders)).parts.card := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hsing := wlPartition_leader_singleton G hmem
    have heq : c = {v} :=
      (wlPartition G leaders).eq_of_mem_parts hc hsing hv (Finset.mem_singleton_self v)
    rw [heq] at hc2
    simp at hc2
  · have hle : wlPartition G (insert v leaders) ≤ wlPartition G leaders :=
      wlPartition_refines_insert G leaders v
    have hcard_le :
        (wlPartition G leaders).parts.card ≤ (wlPartition G (insert v leaders)).parts.card :=
      Finpartition.card_mono hle
    by_contra! hlt
    have heq : wlPartition G (insert v leaders) = wlPartition G leaders :=
      le_and_card_eq_imp_eq hle (by omega)
    have hsing : {v} ∈ (wlPartition G leaders).parts := by
      rw [← heq]
      exact wlPartition_leader_singleton G (Finset.mem_insert_self v leaders)
    have hceq : c = {v} :=
      (wlPartition G leaders).eq_of_mem_parts hc hsing hv (Finset.mem_singleton_self v)
    rw [hceq] at hc2
    simp at hc2

end WLRefinement

section GWLS

variable {V ι : Type*} {d : ℕ}

/-- Total dimensional out-degree $d_{out}^{total}(v) = \sum_{m \in \iota} |\{u \in V \mid (v, u) \in
E_m\}|$ (`eq:out_degree`). -/
@[expose] noncomputable def totalLayerOutDegree [Fintype V] [Fintype ι]
    (w : ι → V → V → ℝ) (v : V) : ℕ := by
  classical
  exact ∑ m : ι, (Finset.univ.filter fun u ↦ w m u v ≠ 0).card

/-- Definitional unfolding of `totalLayerOutDegree`. -/
theorem totalLayerOutDegree_def [Fintype V] [Fintype ι]
    (w : ι → V → V → ℝ) (v : V) :
    totalLayerOutDegree w v = by
      classical
      exact ∑ m : ι, (Finset.univ.filter fun u ↦ w m u v ≠ 0).card :=
  rfl

/-- `totalLayerOutDegree` counts outgoing edges across all layer digraphs `layerDigraph w m`. -/
theorem totalLayerOutDegree_eq_sum_layerDigraph [Fintype V] [Fintype ι]
    (w : ι → V → V → ℝ) (v : V) :
    totalLayerOutDegree w v = by
      classical
      exact ∑ m : ι, (Finset.univ.filter fun u ↦ (layerDigraph w m).Adj v u).card := by
  classical
  simp only [totalLayerOutDegree_def, layerDigraph_adj]

/-- One iteration of Greedy WL-Based Selection (`Algorithm 1`): when a non-trivial cell `c`
(`2 ≤ c.card`) exists in `wlPartition G S`, select a vertex `v ∈ c` maximizing
`totalLayerOutDegree w v` and insert it into `S`. -/
@[expose] noncomputable def gwlsStep [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (S : Finset V) : Finset V := by
  classical
  let nontriv := (wlPartition G S).parts.filter fun c ↦ 2 ≤ c.card
  exact if h : nontriv.Nonempty then
    let c := h.choose
    have hc_mem : c ∈ nontriv := h.choose_spec
    have hc_ne : c.Nonempty :=
      Finset.card_pos.mp (by have := (Finset.mem_filter.mp hc_mem).2; omega)
    let v := Classical.choose (Finset.exists_max_image c (totalLayerOutDegree w) hc_ne)
    insert v S
  else
    S

/-- Definitional unfolding of `gwlsStep`. -/
theorem gwlsStep_def [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (S : Finset V) :
    gwlsStep G w S = by
      classical
      let nontriv := (wlPartition G S).parts.filter fun c ↦ 2 ≤ c.card
      exact if h : nontriv.Nonempty then
        let c := h.choose
        have hc_mem : c ∈ nontriv := h.choose_spec
        have hc_ne : c.Nonempty :=
          Finset.card_pos.mp (by have := (Finset.mem_filter.mp hc_mem).2; omega)
        let v := Classical.choose (Finset.exists_max_image c (totalLayerOutDegree w) hc_ne)
        insert v S
      else
        S :=
  rfl

/-- When a non-trivial cell exists in `wlPartition G S`, `gwlsStep` inserts a vertex `v` from
some non-trivial cell `c` maximizing `totalLayerOutDegree w` over `c`. -/
theorem gwlsStep_spec_of_exists_nontrivial [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (S : Finset V)
    (hex : ∃ c ∈ (wlPartition G S).parts, 2 ≤ c.card) :
    ∃ c ∈ (wlPartition G S).parts, 2 ≤ c.card ∧ ∃ v ∈ c,
      (∀ u ∈ c, totalLayerOutDegree w u ≤ totalLayerOutDegree w v) ∧
      gwlsStep G w S = insert v S := by
  classical
  let nontriv := (wlPartition G S).parts.filter fun c ↦ 2 ≤ c.card
  have hne : nontriv.Nonempty := by
    obtain ⟨c, hc, hc2⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hc2⟩⟩
  have hspec := Finset.mem_filter.mp hne.choose_spec
  have hc_ne : hne.choose.Nonempty := Finset.card_pos.mp (by omega)
  have hv_spec :=
    Classical.choose_spec (Finset.exists_max_image hne.choose (totalLayerOutDegree w) hc_ne)
  refine ⟨hne.choose, hspec.1, hspec.2, _, hv_spec.1, hv_spec.2, ?_⟩
  simp [gwlsStep_def, nontriv, hne]

/-- When all cells of `wlPartition G S` are trivial singletons, `gwlsStep` leaves `S` unchanged. -/
theorem gwlsStep_of_not_exists_nontrivial [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (S : Finset V)
    (hno : ¬ ∃ c ∈ (wlPartition G S).parts, 2 ≤ c.card) :
    gwlsStep G w S = S := by
  classical
  let nontriv := (wlPartition G S).parts.filter fun c ↦ 2 ≤ c.card
  have hnot : ¬ nontriv.Nonempty := fun ⟨c, hc⟩ ↦
    hno ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
  simp [gwlsStep_def, nontriv, hnot]

/-- Greedy WL-Based Selection (`Algorithm 1`), executing up to `Fintype.card V` symmetry-breaking
refinement steps starting from the Phase I root leader set `vRoots`. -/
@[expose] noncomputable def gwlsSelect [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (vRoots : Finset V) : Finset V :=
  (gwlsStep G w)^[Fintype.card V] vRoots

/-- Definitional unfolding of `gwlsSelect`. -/
theorem gwlsSelect_def [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (vRoots : Finset V) :
    gwlsSelect G w vRoots = (gwlsStep G w)^[Fintype.card V] vRoots :=
  rfl

private lemma subset_gwlsStep [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (S : Finset V) :
    S ⊆ gwlsStep G w S := by
  by_cases hex : ∃ c ∈ (wlPartition G S).parts, 2 ≤ c.card
  · obtain ⟨_, _, _, v, _, _, heq⟩ := gwlsStep_spec_of_exists_nontrivial G w S hex
    rw [heq]
    exact Finset.subset_insert v S
  · rw [gwlsStep_of_not_exists_nontrivial G w S hex]

/-- `gwlsSelect` preserves the initial Phase I root leader set `vRoots`. -/
theorem subset_gwlsSelect [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) (vRoots : Finset V) :
    vRoots ⊆ gwlsSelect G w vRoots := by
  rw [gwlsSelect_def]
  induction Fintype.card V with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_gwlsStep G w _)

/-- **Theorem 2 (`Completeness of GWLS`)**: at every step with `(wlPartition G S).parts.card <
Fintype.card V`, `gwlsStep` strictly increases `(wlPartition G S).parts.card` by at least `1`, and
`gwlsSelect` terminates in at most `Fintype.card V` steps at a leader set `V_L ⊇ vRoots` whose
equitable partition consists exclusively of `Fintype.card V` trivial singleton cells. -/
theorem gwls_completeness [Fintype V] [DecidableEq V] [Fintype ι]
    (G : MatrixWeightedGraph V d) (w : ι → V → V → ℝ) :
    (∀ S : Finset V, (wlPartition G S).parts.card < Fintype.card V →
      (wlPartition G S).parts.card + 1 ≤ (wlPartition G (gwlsStep G w S)).parts.card) ∧
    (∀ vRoots : Finset V,
      vRoots ⊆ gwlsSelect G w vRoots ∧
      (wlPartition G (gwlsSelect G w vRoots)).parts.card = Fintype.card V) := by
  have hstep : ∀ S : Finset V, (wlPartition G S).parts.card < Fintype.card V →
      (wlPartition G S).parts.card + 1 ≤ (wlPartition G (gwlsStep G w S)).parts.card := by
    intro S hlt
    obtain ⟨c, hc, hc2⟩ := exists_mem_parts_two_le_card_of_card_lt (wlPartition G S) hlt
    obtain ⟨c', hc', hc'2, v, hv, _, heq⟩ :=
      gwlsStep_spec_of_exists_nontrivial G w S ⟨c, hc, hc2⟩
    rw [heq]
    exact (wlPartition_strict_refines_of_mem_nontrivial G hc' hc'2 hv).2
  refine ⟨hstep, fun vRoots ↦ ⟨subset_gwlsSelect G w vRoots, ?_⟩⟩
  have hgrow : ∀ k : ℕ,
      min (Fintype.card V) ((wlPartition G vRoots).parts.card + k) ≤
        (wlPartition G ((gwlsStep G w)^[k] vRoots)).parts.card := by
    intro k
    induction k with
    | zero =>
      have hle : (wlPartition G vRoots).parts.card ≤ Fintype.card V := by
        simpa using (wlPartition G vRoots).card_parts_le_card
      simp [hle]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set S_m := (gwlsStep G w)^[m] vRoots
      have hle_m : (wlPartition G S_m).parts.card ≤ Fintype.card V := by
        simpa using (wlPartition G S_m).card_parts_le_card
      rcases lt_or_eq_of_le hle_m with hlt | heq
      · have hinc := hstep S_m hlt
        omega
      · have hno : ¬ ∃ c ∈ (wlPartition G S_m).parts, 2 ≤ c.card := by
          have hall := (card_parts_eq_card_iff_all_singleton (wlPartition G S_m)).mp heq
          rintro ⟨c, hc, hc2⟩
          have := hall c hc
          omega
        rw [gwlsStep_of_not_exists_nontrivial G w S_m hno, heq]
        exact min_le_left _ _
  have htop := hgrow (Fintype.card V)
  have hle_end : (wlPartition G (gwlsSelect G w vRoots)).parts.card ≤ Fintype.card V := by
    simpa using (wlPartition G (gwlsSelect G w vRoots)).card_parts_le_card
  rw [gwlsSelect_def] at hle_end ⊢
  omega

end GWLS

section SBM

variable {V : Type*} {d : ℕ}

/-- Equitable-partition upper bound $f_{EP}(S) = |\pi_{EP}(S)| \cdot d$ on the SSCS dimension for
leader set `S`. -/
@[expose] noncomputable def epUpperBound [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) : ℕ :=
  (wlPartition G S).parts.card * d

/-- Definitional unfolding of `epUpperBound`. -/
theorem epUpperBound_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) :
    epUpperBound G S = (wlPartition G S).parts.card * d :=
  rfl

/-- `epUpperBound G S` is always bounded above by `Fintype.card V * d`. -/
theorem epUpperBound_le [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) :
    epUpperBound G S ≤ Fintype.card V * d :=
  Nat.mul_le_mul_right d (by simpa using (wlPartition G S).card_parts_le_card)

/-- Marginal structural gain $\Delta f_{EP}(v \mid S) = f_{EP}(S \cup \{v\}) - f_{EP}(S)$
(`eq:marginal_gain`). -/
@[expose] noncomputable def epMarginalGain [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) (v : V) : ℤ :=
  (epUpperBound G (insert v S) : ℤ) - (epUpperBound G S : ℤ)

/-- Definitional unfolding of `epMarginalGain`. -/
theorem epMarginalGain_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) (v : V) :
    epMarginalGain G S v = (epUpperBound G (insert v S) : ℤ) - (epUpperBound G S : ℤ) :=
  rfl

/-- One iteration of Submodular Bound Maximization (`Algorithm 2`): while `epUpperBound G S <
Fintype.card V * d`, select an unselected vertex `v ∈ Finset.univ \ S` maximizing
`epMarginalGain G S v`. -/
@[expose] noncomputable def sbmStep [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) : Finset V := by
  classical
  exact if h : epUpperBound G S < Fintype.card V * d ∧ (Finset.univ \ S).Nonempty then
    let v := Classical.choose (Finset.exists_max_image (Finset.univ \ S) (epMarginalGain G S) h.2)
    insert v S
  else
    S

/-- Definitional unfolding of `sbmStep`. -/
theorem sbmStep_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) :
    sbmStep G S = by
      classical
      exact if h : epUpperBound G S < Fintype.card V * d ∧ (Finset.univ \ S).Nonempty then
        let v := Classical.choose (Finset.exists_max_image (Finset.univ \ S)
          (epMarginalGain G S) h.2)
        insert v S
      else
        S :=
  rfl

/-- Submodular Bound Maximization (`Algorithm 2`), iterating up to `Fintype.card V` steps from
`vRoots`. -/
@[expose] noncomputable def sbmSelect [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (vRoots : Finset V) : Finset V :=
  (sbmStep G)^[Fintype.card V] vRoots

/-- Definitional unfolding of `sbmSelect`. -/
theorem sbmSelect_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (vRoots : Finset V) :
    sbmSelect G vRoots = (sbmStep G)^[Fintype.card V] vRoots :=
  rfl

private lemma subset_sbmStep [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) :
    S ⊆ sbmStep G S := by
  classical
  rw [sbmStep_def]
  split_ifs with h
  · exact Finset.subset_insert _ S
  · exact Finset.Subset.rfl

/-- `sbmSelect` preserves the initial Phase I root leader set `vRoots`. -/
theorem subset_sbmSelect [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (vRoots : Finset V) :
    vRoots ⊆ sbmSelect G vRoots := by
  rw [sbmSelect_def]
  induction Fintype.card V with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_sbmStep G _)

/-- **Theorem 3 (`SBM Monotonicity`)**: whenever `epUpperBound G S < Fintype.card V * d`, there
exists an unselected vertex `v ∈ Finset.univ \ S` with marginal gain at least `d`, `sbmStep`
increases `epUpperBound` by at least `d`, and `sbmSelect` converges in at most `Fintype.card V`
steps to `epUpperBound G V_L = Fintype.card V * d`. -/
theorem sbm_monotonicity [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) :
    (∀ S : Finset V, epUpperBound G S < Fintype.card V * d →
      (∃ v ∈ Finset.univ \ S, (d : ℤ) ≤ epMarginalGain G S v) ∧
      epUpperBound G S + d ≤ epUpperBound G (sbmStep G S)) ∧
    (∀ vRoots : Finset V,
      vRoots ⊆ sbmSelect G vRoots ∧
      epUpperBound G (sbmSelect G vRoots) = Fintype.card V * d) := by
  classical
  have hex_gain : ∀ S : Finset V, epUpperBound G S < Fintype.card V * d →
      ∃ v ∈ Finset.univ \ S, (d : ℤ) ≤ epMarginalGain G S v := by
    intro S hlt
    have hparts_lt : (wlPartition G S).parts.card < Fintype.card V := by
      by_contra! hge
      exact absurd (Nat.mul_le_mul_right d hge) (not_le_of_gt hlt)
    obtain ⟨c, hc, hc2⟩ := exists_mem_parts_two_le_card_of_card_lt (wlPartition G S) hparts_lt
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < c.card)
    obtain ⟨hv_notMem, hinc⟩ := wlPartition_strict_refines_of_mem_nontrivial G hc hc2 hv
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notMem⟩, ?_⟩
    have hmul : epUpperBound G S + d ≤ epUpperBound G (insert v S) := by
      rw [epUpperBound_def, epUpperBound_def, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right d hinc
    rw [epMarginalGain_def]
    omega
  have hstep : ∀ S : Finset V, epUpperBound G S < Fintype.card V * d →
      epUpperBound G S + d ≤ epUpperBound G (sbmStep G S) := by
    intro S hlt
    obtain ⟨v₀, hv₀_mem, hv₀_gain⟩ := hex_gain S hlt
    have hne : (Finset.univ \ S).Nonempty := ⟨v₀, hv₀_mem⟩
    have hcond : epUpperBound G S < Fintype.card V * d ∧ (Finset.univ \ S).Nonempty := ⟨hlt, hne⟩
    have hv_spec := Classical.choose_spec
      (Finset.exists_max_image (Finset.univ \ S) (epMarginalGain G S) hne)
    have hmax : (d : ℤ) ≤ epMarginalGain G S _ := hv₀_gain.trans (hv_spec.2 v₀ hv₀_mem)
    rw [sbmStep_def, dite_eq_left_of_eq_true (eq_true hcond)]
    dsimp only
    rw [epMarginalGain_def] at hmax
    omega
  refine ⟨fun S hlt ↦ ⟨hex_gain S hlt, hstep S hlt⟩, fun vRoots ↦ ⟨subset_sbmSelect G vRoots, ?_⟩⟩
  have hgrow : ∀ k : ℕ,
      min (Fintype.card V * d) (epUpperBound G vRoots + k * d) ≤
        epUpperBound G ((sbmStep G)^[k] vRoots) := by
    intro k
    induction k with
    | zero => simp [epUpperBound_le]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set S_m := (sbmStep G)^[m] vRoots
      have hle_m := epUpperBound_le G S_m
      rcases lt_or_eq_of_le hle_m with hlt | heq
      · have hinc := hstep S_m hlt
        have hkm : (m + 1) * d = m * d + d := Nat.succ_mul m d
        omega
      · have hno :
            ¬ (epUpperBound G S_m < Fintype.card V * d ∧ (Finset.univ \ S_m).Nonempty) := by
          omega
        rw [sbmStep_def]
        split_ifs
        rw [heq]
        exact min_le_left _ _
  have htop := hgrow (Fintype.card V)
  have hle_end := epUpperBound_le G (sbmSelect G vRoots)
  rw [sbmSelect_def] at hle_end ⊢
  omega

end SBM

section PEM

variable {V : Type*} {d : ℕ}

/-- Cell probability distribution $p(V_i) = |V_i| / |V|$ induced by a partition `π` of
`Finset.univ`. -/
@[expose] noncomputable def partProb [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (c : π.parts) : ℝ :=
  (c.1.card : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `partProb`. -/
theorem partProb_def [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (c : π.parts) :
    partProb π c = (c.1.card : ℝ) / (Fintype.card V : ℝ) :=
  rfl

/-- Every cell of a partition of `Finset.univ` has strictly positive probability mass. -/
theorem partProb_pos [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (c : π.parts) :
    0 < partProb π c := by
  have hc_pos : (0 : ℝ) < c.1.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (π.nonempty_of_mem_parts c.2))
  have hV_pos : (0 : ℝ) < Fintype.card V := by
    have hsub : c.1 ⊆ Finset.univ := π.le c.2
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr (π.nonempty_of_mem_parts c.2))
      (by simpa using Finset.card_le_card hsub))
  exact div_pos hc_pos hV_pos

/-- On any nonempty finite vertex set `V`, `partProb π` is a probability distribution on
`π.parts`. -/
theorem partProb_isProbDist [Fintype V] [DecidableEq V] [Nonempty V]
    (π : Finpartition (Finset.univ : Finset V)) :
    ProbabilityTheory.IsProbDist (partProb π) := by
  refine ⟨fun c ↦ (partProb_pos π c).le, ?_⟩
  simp only [partProb_def, Finset.sum_coe_sort_eq_attach, Finset.sum_attach_eq_sum_dite]
  have hsum : ∑ c ∈ π.parts, (c.card : ℝ) / (Fintype.card V : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hcards : ∑ c ∈ π.parts, (c.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast (by simpa using π.sum_card_parts : ∑ c ∈ π.parts, c.card = Fintype.card V)
    rw [hcards, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simpa using hsum

/-- Structural partition Shannon entropy $\mathcal{H}(\pi) = -\sum_{c \in \pi} \frac{|c|}{n}
\ln\frac{|c|}{n}$ (`eq:entropy`), defined directly via `InformationTheory.finiteShannonEntropy`. -/
@[expose] noncomputable def partitionEntropy [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) : ℝ :=
  InformationTheory.finiteShannonEntropy (partProb π)

/-- Definitional unfolding of `partitionEntropy`. -/
theorem partitionEntropy_def [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionEntropy π = InformationTheory.finiteShannonEntropy (partProb π) :=
  rfl

/-- Structural partition entropy is nonnegative on any nonempty finite vertex set. -/
theorem partitionEntropy_nonneg [Fintype V] [DecidableEq V] [Nonempty V]
    (π : Finpartition (Finset.univ : Finset V)) :
    0 ≤ partitionEntropy π :=
  InformationTheory.finiteShannonEntropy_nonneg (partProb_isProbDist π)

/-- Strict subadditivity of $g(x) = -x \ln x$ on positive probabilities (`eq:entropy` splitting
inequality): for $p_1, p_2 > 0$ with $p_1 + p_2 \le 1$,
$-(p_1 + p_2)\ln(p_1 + p_2) < -p_1 \ln p_1 - p_2 \ln p_2$. -/
theorem negMulLog_strictSubadditive {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (_hp₁₂ : p₁ + p₂ ≤ 1) :
    -(p₁ + p₂) * Real.log (p₁ + p₂) < -p₁ * Real.log p₁ - p₂ * Real.log p₂ := by
  have hlog₁ : Real.log p₁ < Real.log (p₁ + p₂) := Real.log_lt_log hp₁ (by linarith)
  have hlog₂ : Real.log p₂ < Real.log (p₁ + p₂) := Real.log_lt_log hp₂ (by linarith)
  have hmul₁ : p₁ * Real.log p₁ < p₁ * Real.log (p₁ + p₂) := mul_lt_mul_of_pos_left hlog₁ hp₁
  have hmul₂ : p₂ * Real.log p₂ < p₂ * Real.log (p₁ + p₂) := mul_lt_mul_of_pos_left hlog₂ hp₂
  linarith

private lemma negMulLog_le_sum_of_nonempty {α : Type*} (F : Finset α) (w : α → ℝ)
    (hF : F.Nonempty) (hw : ∀ x ∈ F, 0 < w x) (hsum : ∑ x ∈ F, w x ≤ 1) :
    Real.negMulLog (∑ x ∈ F, w x) ≤ ∑ x ∈ F, Real.negMulLog (w x) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hwa : 0 < w a := hw a (Finset.mem_insert_self a s)
      have hws : 0 < ∑ x ∈ s, w x :=
        Finset.sum_pos (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) hs
      have hle1 : w a + ∑ x ∈ s, w x ≤ 1 := by simpa [Finset.sum_insert ha] using hsum
      have hsub := negMulLog_strictSubadditive hwa hws hle1
      have hsub' : Real.negMulLog (w a + ∑ x ∈ s, w x) <
          Real.negMulLog (w a) + Real.negMulLog (∑ x ∈ s, w x) := by
        simp only [Real.negMulLog]
        linarith
      have hih := ih hs (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) (by linarith)
      linarith

private lemma negMulLog_lt_sum_of_two_le_card {α : Type*} (F : Finset α) (w : α → ℝ)
    (hF : 2 ≤ F.card) (hw : ∀ x ∈ F, 0 < w x) (hsum : ∑ x ∈ F, w x ≤ 1) :
    Real.negMulLog (∑ x ∈ F, w x) < ∑ x ∈ F, Real.negMulLog (w x) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let s := F.erase a
  have herase_eq : s.card + 1 = F.card := Finset.card_erase_add_one ha
  have hs_card : 1 ≤ s.card := by omega
  have hs : s.Nonempty := Finset.card_pos.mp hs_card
  have hsplit : ∑ x ∈ F, w x = w a + ∑ x ∈ s, w x := (Finset.add_sum_erase F w ha).symm
  have hsplit_g : ∑ x ∈ F, Real.negMulLog (w x) =
      Real.negMulLog (w a) + ∑ x ∈ s, Real.negMulLog (w x) :=
    (Finset.add_sum_erase F (fun x ↦ Real.negMulLog (w x)) ha).symm
  rw [hsplit, hsplit_g]
  have hwa : 0 < w a := hw a ha
  have hws : 0 < ∑ x ∈ s, w x :=
    Finset.sum_pos (fun x hx ↦ hw x (Finset.mem_of_mem_erase hx)) hs
  have hsub := negMulLog_strictSubadditive hwa hws (hsplit ▸ hsum)
  have hsub' : Real.negMulLog (w a + ∑ x ∈ s, w x) <
      Real.negMulLog (w a) + Real.negMulLog (∑ x ∈ s, w x) := by
    simp only [Real.negMulLog]
    linarith
  have hih := negMulLog_le_sum_of_nonempty s w hs
    (fun x hx ↦ hw x (Finset.mem_of_mem_erase hx)) (by linarith [hsplit ▸ hsum])
  linarith

/-- Structural partition entropy is always bounded above by $\ln |V|$. -/
theorem partitionEntropy_le_log_card [Fintype V] [DecidableEq V] [Nonempty V]
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionEntropy π ≤ Real.log (Fintype.card V) := by
  have h1 := InformationTheory.finiteShannonEntropy_le_log_card (partProb_isProbDist π)
  rw [Fintype.card_coe] at h1
  have hpos : (0 : ℝ) < π.parts.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (π.parts_nonempty Finset.univ_nonempty.ne_empty))
  have hle : (π.parts.card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (by simpa using π.card_parts_le_card)
  exact h1.trans (Real.log_le_log hpos hle)

/-- Structural partition entropy attains its upper bound $\ln |V|$ if and only if every cell of
`π` is a trivial singleton ($|\pi| = |V|$). -/
theorem partitionEntropy_eq_log_card_iff [Fintype V] [DecidableEq V] [Nonempty V]
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionEntropy π = Real.log (Fintype.card V) ↔ π.parts.card = Fintype.card V := by
  constructor
  · intro heq
    have h1 := InformationTheory.finiteShannonEntropy_le_log_card (partProb_isProbDist π)
    rw [Fintype.card_coe, ← partitionEntropy_def, heq] at h1
    have hpos : (0 : ℝ) < π.parts.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (π.parts_nonempty Finset.univ_nonempty.ne_empty))
    have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hle : (π.parts.card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (by simpa using π.card_parts_le_card)
    have hlog_eq : Real.log (π.parts.card) = Real.log (Fintype.card V) :=
      le_antisymm (Real.log_le_log hpos hle) h1
    have hcast_eq : (π.parts.card : ℝ) = (Fintype.card V : ℝ) :=
      Real.log_injOn_pos hpos hV_pos hlog_eq
    exact Nat.cast_injective hcast_eq
  · intro hcard
    have hall := (card_parts_eq_card_iff_all_singleton π).mp hcard
    rw [partitionEntropy_def]
    have hlog : Real.log (Fintype.card V) = Real.log (Fintype.card π.parts) := by
      simp [Fintype.card_coe, hcard]
    rw [hlog, InformationTheory.finiteShannonEntropy_eq_log_card_iff (partProb_isProbDist π),
      Fintype.card_coe, hcard]
    intro c
    rw [partProb_def, hall c c.2]
    simp

/-- Any strict refinement $\pi' < \pi$ ($|\pi| < |\pi'|$) strictly increases structural partition
entropy: $\mathcal{H}(\pi) < \mathcal{H}(\pi')$. -/
theorem partitionEntropy_lt_of_strict_refinement [Fintype V] [DecidableEq V]
    {π' π : Finpartition (Finset.univ : Finset V)}
    (hle : π' ≤ π) (hlt : π.parts.card < π'.parts.card) :
    partitionEntropy π < partitionEntropy π' := by
  classical
  have hsum_eq : ∀ P : Finpartition (Finset.univ : Finset V),
      partitionEntropy P =
        ∑ c ∈ P.parts, Real.negMulLog ((c.card : ℝ) / (Fintype.card V : ℝ)) := by
    intro P
    simp [partitionEntropy_def, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
      partProb_def, Finset.sum_attach_eq_sum_dite]
  rw [hsum_eq π, hsum_eq π']
  let F : Finset V → Finset (Finset V) := fun c ↦ π'.parts.filter fun b ↦ b ⊆ c
  have hdisj_F : (π.parts : Set (Finset V)).PairwiseDisjoint F := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb₁ hb₂
    obtain ⟨x, hx⟩ := π'.nonempty_of_mem_parts (Finset.mem_filter.mp hb₁).1
    exact hne (π.eq_of_mem_parts hc₁ hc₂
      ((Finset.mem_filter.mp hb₁).2 hx) ((Finset.mem_filter.mp hb₂).2 hx))
  have hbiUnion_F : π.parts.biUnion F = π'.parts := by
    ext b
    simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hb, _⟩ ↦ hb, fun hb ↦ ?_⟩
    obtain ⟨c, hc, hbc⟩ := hle hb
    exact ⟨c, hc, hb, hbc⟩
  have hcard_split : π'.parts.card = ∑ c ∈ π.parts, (F c).card := by
    rw [← hbiUnion_F, Finset.card_biUnion hdisj_F]
  have hent_split :
      ∑ b ∈ π'.parts, Real.negMulLog ((b.card : ℝ) / (Fintype.card V : ℝ)) =
      ∑ c ∈ π.parts, ∑ b ∈ F c, Real.negMulLog ((b.card : ℝ) / (Fintype.card V : ℝ)) := by
    rw [← hbiUnion_F, Finset.sum_biUnion hdisj_F]
  have hF_nonempty : ∀ c ∈ π.parts, (F c).Nonempty := by
    intro c hc
    obtain ⟨b, hb, hbc⟩ := π'.exists_le_of_le hle hc
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hbc⟩⟩
  have hF_sum_prob : ∀ c ∈ π.parts,
      ∑ b ∈ F c, (b.card : ℝ) / (Fintype.card V : ℝ) = (c.card : ℝ) / (Fintype.card V : ℝ) := by
    intro c hc
    have hbiU : (F c).biUnion id = c := by
      ext x
      simp only [Finset.mem_biUnion, F, Finset.mem_filter, id_eq]
      refine ⟨fun ⟨b, ⟨_, hbc⟩, hxb⟩ ↦ hbc hxb, fun hxc ↦ ?_⟩
      obtain ⟨b, hb, hxb⟩ := π'.exists_mem (Finset.mem_univ x)
      obtain ⟨c', hc', hbc'⟩ := hle hb
      have hcc' : c' = c := π.eq_of_mem_parts hc' hc (hbc' hxb) hxc
      exact ⟨b, ⟨hb, hcc' ▸ hbc'⟩, hxb⟩
    have hcard_c : ∑ b ∈ F c, b.card = c.card := by
      conv_rhs => rw [← hbiU]
      rw [Finset.card_biUnion (π'.disjoint.subset fun b hb ↦ (Finset.mem_filter.mp hb).1)]
      rfl
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast hcard_c
  have hF_prob_le_one : ∀ c ∈ π.parts, (c.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
    intro c hc
    have hsub : c ⊆ Finset.univ := π.le hc
    have hle_n : (c.card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (by simpa using Finset.card_le_card hsub)
    have hV_pos : (0 : ℝ) < Fintype.card V := by
      exact Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr (π.nonempty_of_mem_parts hc))
        (by simpa using Finset.card_le_card hsub))
    exact (div_le_one hV_pos).mpr hle_n
  have hex_split : ∃ c ∈ π.parts, 2 ≤ (F c).card := by
    by_contra! hall
    have hle_sum : ∑ c ∈ π.parts, (F c).card ≤ π.parts.card := by
      have : π.parts.card = ∑ _c ∈ π.parts, 1 := by simp
      rw [this]
      exact Finset.sum_le_sum fun c hc ↦ by have := hall c hc; omega
    omega
  obtain ⟨c₀, hc₀, hc₀_two⟩ := hex_split
  rw [hent_split]
  refine Finset.sum_lt_sum (fun c hc ↦ ?_) ⟨c₀, hc₀, ?_⟩
  · rw [← hF_sum_prob c hc]
    exact negMulLog_le_sum_of_nonempty (F c) (fun b ↦ (b.card : ℝ) / (Fintype.card V : ℝ))
      (hF_nonempty c hc)
      (fun b hb ↦ partProb_pos π' ⟨b, (Finset.mem_filter.mp hb).1⟩)
      (hF_sum_prob c hc ▸ hF_prob_le_one c hc)
  · rw [← hF_sum_prob c₀ hc₀]
    exact negMulLog_lt_sum_of_two_le_card (F c₀) (fun b ↦ (b.card : ℝ) / (Fintype.card V : ℝ))
      hc₀_two
      (fun b hb ↦ partProb_pos π' ⟨b, (Finset.mem_filter.mp hb).1⟩)
      (hF_sum_prob c₀ hc₀ ▸ hF_prob_le_one c₀ hc₀)

/-- Marginal structural partition entropy gain $\Delta \mathcal{H}(v \mid S) =
\mathcal{H}(\pi_{EP}(S \cup \{v\})) - \mathcal{H}(\pi_{EP}(S))$. -/
@[expose] noncomputable def entropyMarginalGain [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) (v : V) : ℝ :=
  partitionEntropy (wlPartition G (insert v S)) - partitionEntropy (wlPartition G S)

/-- Definitional unfolding of `entropyMarginalGain`. -/
theorem entropyMarginalGain_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) (v : V) :
    entropyMarginalGain G S v =
      partitionEntropy (wlPartition G (insert v S)) - partitionEntropy (wlPartition G S) :=
  rfl

/-- One iteration of Partition Entropy Maximization (`Algorithm 3`): while
$\mathcal{H}(\pi_{EP}(S)) < \ln |V|$, select an unselected vertex `v ∈ Finset.univ \ S`
maximizing `entropyMarginalGain G S v`. -/
@[expose] noncomputable def pemStep [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) : Finset V := by
  classical
  exact if h : partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) ∧
      (Finset.univ \ S).Nonempty then
    let v := Classical.choose (Finset.exists_max_image (Finset.univ \ S)
      (entropyMarginalGain G S) h.2)
    insert v S
  else
    S

/-- Definitional unfolding of `pemStep`. -/
theorem pemStep_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) :
    pemStep G S = by
      classical
      exact if h : partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) ∧
          (Finset.univ \ S).Nonempty then
        let v := Classical.choose (Finset.exists_max_image (Finset.univ \ S)
          (entropyMarginalGain G S) h.2)
        insert v S
      else
        S :=
  rfl

/-- Partition Entropy Maximization (`Algorithm 3`), iterating up to `Fintype.card V` steps from
`vRoots`. -/
@[expose] noncomputable def pemSelect [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (vRoots : Finset V) : Finset V :=
  (pemStep G)^[Fintype.card V] vRoots

/-- Definitional unfolding of `pemSelect`. -/
theorem pemSelect_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (vRoots : Finset V) :
    pemSelect G vRoots = (pemStep G)^[Fintype.card V] vRoots :=
  rfl

private lemma subset_pemStep [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (S : Finset V) :
    S ⊆ pemStep G S := by
  classical
  rw [pemStep_def]
  split_ifs with h
  · exact Finset.subset_insert _ S
  · exact Finset.Subset.rfl

/-- `pemSelect` preserves the initial Phase I root leader set `vRoots`. -/
theorem subset_pemSelect [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (vRoots : Finset V) :
    vRoots ⊆ pemSelect G vRoots := by
  rw [pemSelect_def]
  induction Fintype.card V with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_pemStep G _)

/-- **Theorem 4 (`Lyapunov-like Strict Convergence of PEM`)**: whenever `2 ≤ Fintype.card V` and
`partitionEntropy (wlPartition G S) < Real.log (Fintype.card V)`, there exists an unselected
vertex `v ∈ Finset.univ \ S` with strictly positive marginal entropy gain, `pemStep` strictly
increases `partitionEntropy (wlPartition G S)`, and `pemSelect` terminates in at most
`Fintype.card V` steps at `partitionEntropy (wlPartition G V_L) = Real.log (Fintype.card V)` and
`(wlPartition G V_L).parts.card = Fintype.card V`. -/
theorem pem_strict_convergence [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (hcard : 2 ≤ Fintype.card V) :
    (∀ S : Finset V, partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) →
      (∃ v ∈ Finset.univ \ S, 0 < entropyMarginalGain G S v) ∧
      partitionEntropy (wlPartition G S) < partitionEntropy (wlPartition G (pemStep G S))) ∧
    (∀ vRoots : Finset V,
      vRoots ⊆ pemSelect G vRoots ∧
      partitionEntropy (wlPartition G (pemSelect G vRoots)) = Real.log (Fintype.card V) ∧
      (wlPartition G (pemSelect G vRoots)).parts.card = Fintype.card V) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hex_gain : ∀ S : Finset V,
      partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) →
      ∃ v ∈ Finset.univ \ S, 0 < entropyMarginalGain G S v := by
    intro S hlt
    have hne_eq : (wlPartition G S).parts.card ≠ Fintype.card V :=
      fun heq ↦ (ne_of_lt hlt) ((partitionEntropy_eq_log_card_iff (wlPartition G S)).mpr heq)
    have hle_n : (wlPartition G S).parts.card ≤ Fintype.card V := by
      simpa using (wlPartition G S).card_parts_le_card
    obtain ⟨c, hc, hc2⟩ := exists_mem_parts_two_le_card_of_card_lt (wlPartition G S) (by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < c.card)
    obtain ⟨hv_notMem, hinc⟩ := wlPartition_strict_refines_of_mem_nontrivial G hc hc2 hv
    have hent_lt := partitionEntropy_lt_of_strict_refinement
      (wlPartition_refines_insert G S v) (by omega)
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notMem⟩, ?_⟩
    rw [entropyMarginalGain_def]
    linarith
  have hstep_ent : ∀ S : Finset V,
      partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) →
      partitionEntropy (wlPartition G S) < partitionEntropy (wlPartition G (pemStep G S)) := by
    intro S hlt
    obtain ⟨v₀, hv₀_mem, hv₀_gain⟩ := hex_gain S hlt
    have hne : (Finset.univ \ S).Nonempty := ⟨v₀, hv₀_mem⟩
    have hcond : partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) ∧
        (Finset.univ \ S).Nonempty := ⟨hlt, hne⟩
    have hv_spec := Classical.choose_spec
      (Finset.exists_max_image (Finset.univ \ S) (entropyMarginalGain G S) hne)
    have hmax : 0 < entropyMarginalGain G S _ := lt_of_lt_of_le hv₀_gain (hv_spec.2 v₀ hv₀_mem)
    rw [pemStep_def]
    split_ifs
    rw [entropyMarginalGain_def] at hmax
    linarith
  have hstep_parts : ∀ S : Finset V,
      (wlPartition G S).parts.card < Fintype.card V →
      (wlPartition G S).parts.card + 1 ≤ (wlPartition G (pemStep G S)).parts.card := by
    intro S hlt
    have hent_lt : partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) := by
      refine lt_of_le_of_ne (partitionEntropy_le_log_card (wlPartition G S)) ?_
      intro heq
      have hcard_eq := (partitionEntropy_eq_log_card_iff (wlPartition G S)).mp heq
      omega
    obtain ⟨v₀, hv₀_mem, _⟩ := hex_gain S hent_lt
    have hne : (Finset.univ \ S).Nonempty := ⟨v₀, hv₀_mem⟩
    have hcond : partitionEntropy (wlPartition G S) < Real.log (Fintype.card V) ∧
        (Finset.univ \ S).Nonempty := ⟨hent_lt, hne⟩
    have hstrict := hstep_ent S hent_lt
    rw [pemStep_def, dite_eq_left_of_eq_true (eq_true hcond)] at hstrict ⊢
    dsimp only at hstrict ⊢
    let v := Classical.choose (Finset.exists_max_image (Finset.univ \ S)
      (entropyMarginalGain G S) hne)
    change partitionEntropy (wlPartition G S) < partitionEntropy (wlPartition G (insert v S))
      at hstrict
    change (wlPartition G S).parts.card + 1 ≤ (wlPartition G (insert v S)).parts.card
    have href : wlPartition G (insert v S) ≤ wlPartition G S := wlPartition_refines_insert G S v
    have hmono : (wlPartition G S).parts.card ≤ (wlPartition G (insert v S)).parts.card :=
      Finpartition.card_mono href
    by_contra! hle_same
    have heq_part : wlPartition G (insert v S) = wlPartition G S :=
      le_and_card_eq_imp_eq href (by omega)
    rw [heq_part] at hstrict
    exact lt_irrefl _ hstrict
  refine ⟨fun S hlt ↦ ⟨hex_gain S hlt, hstep_ent S hlt⟩,
    fun vRoots ↦ ⟨subset_pemSelect G vRoots, ?_⟩⟩
  have hgrow : ∀ k : ℕ,
      min (Fintype.card V) ((wlPartition G vRoots).parts.card + k) ≤
        (wlPartition G ((pemStep G)^[k] vRoots)).parts.card := by
    intro k
    induction k with
    | zero =>
      have hle : (wlPartition G vRoots).parts.card ≤ Fintype.card V := by
        simpa using (wlPartition G vRoots).card_parts_le_card
      simp [hle]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set S_m := (pemStep G)^[m] vRoots
      have hle_m : (wlPartition G S_m).parts.card ≤ Fintype.card V := by
        simpa using (wlPartition G S_m).card_parts_le_card
      rcases lt_or_eq_of_le hle_m with hlt | heq
      · have hinc := hstep_parts S_m hlt
        omega
      · have hent_eq : partitionEntropy (wlPartition G S_m) = Real.log (Fintype.card V) :=
          (partitionEntropy_eq_log_card_iff (wlPartition G S_m)).mpr heq
        have hno : ¬ (partitionEntropy (wlPartition G S_m) < Real.log (Fintype.card V) ∧
            (Finset.univ \ S_m).Nonempty) := by
          rw [hent_eq]
          simp
        rw [pemStep_def]
        split_ifs
        rw [heq]
        exact min_le_left _ _
  have htop := hgrow (Fintype.card V)
  have hle_end : (wlPartition G (pemSelect G vRoots)).parts.card ≤ Fintype.card V := by
    simpa using (wlPartition G (pemSelect G vRoots)).card_parts_le_card
  rw [pemSelect_def] at hle_end ⊢
  have hparts_eq :
      (wlPartition G ((pemStep G)^[Fintype.card V] vRoots)).parts.card = Fintype.card V := by
    omega
  exact ⟨(partitionEntropy_eq_log_card_iff _).mpr hparts_eq, hparts_eq⟩

end PEM

end Papers.arxiv_2607_28168
