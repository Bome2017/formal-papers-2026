module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09854.MetricAndBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Left-to-Right Sweep, Right-to-Left Sweep, and Existence of a Bridge

Formalizes Section 4.2 (`lem:left-sweep-properties`, `lem:right-sweep`, `lem:bridge-exists`)
of `arXiv:2608.09854`:

* `LeftSweepStep` and `LocalChainsConfig.leftSweep`: recursive left-to-right sweep starting from
  the leftmost upper- and lower-chain vertices `(a₁, b₁)` when `R₁ ∩ V(A) ≠ ∅`.
* `LocalChainsConfig.leftSweep_properties` (**Lemma 6**, `lem:left-sweep-properties`):
  (i) every left-sweep blocker endpoint `rᵢ` lies strictly to the left of `Q₂`, and
  (ii) some step `k` has `sₖ ∈ Q₁ ∩ (V(A) ∪ V(B))`.
* `LocalChainsConfig.right_sweep_of_left_sweep` (**Lemma 7**, `lem:right-sweep`):
  (i) if `sₖ ∈ V(A)` then `aₘ ∈ R₄`, `bₘ ∈ R₁`, and there is an edge `pq ∈ E(T)` with `p`
  strictly right of `Q₂` and `q ∈ Q₁ ∩ V(B)`;
  (ii) symmetrically, if `sₖ ∈ V(B)` then `aₘ ∈ R₁`, `bₘ ∈ R₄`, and there is an edge `pq ∈ E(T)`
  with `p` strictly right of `Q₂` and `q ∈ Q₁ ∩ V(A)`.
* `LocalChainsConfig.exists_bridge` (**Lemma 8**, `lem:bridge-exists`): under the local-chains
  configuration of Lemma 3, the greedy triangulation contains a bridge in `Q₂`.

## Main definitions

* `LeftSweepStep`, `LocalChainsConfig.leftSweep`.

## Main results

* `LocalChainsConfig.leftSweep_properties` (Lemma `lem:left-sweep-properties`).
* `LocalChainsConfig.right_sweep_of_left_sweep` (Lemma `lem:right-sweep`).
* `LocalChainsConfig.exists_bridge` (Lemma `lem:bridge-exists`).
-/

public section

namespace Papers.arxiv_2608_09854

open Set

namespace LocalChainsConfig

variable {P : Finset Point} {C : CCWPolygon P} {i j : Fin P.card}

/-! ### Cyclic-order and reflection helpers -/

private lemma exists_upper (cfg : LocalChainsConfig C i j) : ∃ a : Fin P.card, cfg.isUpper a := by
  have hL := cfg.L_pos'
  rcases cfg.uv_opposite with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact ⟨i, (cfg.isUpper_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩⟩
  · exact ⟨j, (cfg.isUpper_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩⟩

private lemma exists_lower (cfg : LocalChainsConfig C i j) : ∃ b : Fin P.card, cfg.isLower b := by
  have hL := cfg.L_pos'
  rcases cfg.uv_opposite with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact ⟨j, (cfg.isLower_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩⟩
  · exact ⟨i, (cfg.isLower_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩⟩

private lemma exists_upper_abs_x_le_half (cfg : LocalChainsConfig C i j) :
    ∃ a : Fin P.card, cfg.isUpper a ∧ |(C.pt a) 0| ≤ cfg.L / 2 := by
  have hL := cfg.L_pos'
  rcases cfg.uv_opposite with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact ⟨i, (cfg.isUpper_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩, cfg.u_abs_x_le⟩
  · exact ⟨j, (cfg.isUpper_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩, cfg.v_abs_x_le⟩

private lemma exists_lower_abs_x_le_half (cfg : LocalChainsConfig C i j) :
    ∃ b : Fin P.card, cfg.isLower b ∧ |(C.pt b) 0| ≤ cfg.L / 2 := by
  have hL := cfg.L_pos'
  rcases cfg.uv_opposite with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact ⟨j, (cfg.isLower_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩, cfg.v_abs_x_le⟩
  · exact ⟨i, (cfg.isLower_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩, cfg.u_abs_x_le⟩

private lemma cycOrder_of_vals {n : ℕ} {i j k : Fin n}
    (h : (i.val < j.val ∧ j.val < k.val) ∨ (j.val < k.val ∧ k.val < i.val) ∨
      (k.val < i.val ∧ i.val < j.val)) : CycOrder i j k := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact CycOrder.of_lt h1 h2
  · exact (CycOrder.of_lt h1 h2).cycle.cycle
  · exact (CycOrder.of_lt h1 h2).cycle

private lemma cycOrder_left_right_upper (cfg : LocalChainsConfig C i j) {l r a : Fin P.card}
    (hl : leftOfQ2 cfg.L (C.pt l)) (hr : rightOfQ2 cfg.L (C.pt r)) (ha : cfg.isUpper a) :
    CycOrder l r a := by
  obtain ⟨b, hb⟩ := cfg.exists_lower
  have h1 : CycOrder a l b := (cfg.cycOrder_upper_lower_iff ha hb l).mpr (Or.inl hl)
  have h2 : CycOrder b r a := (cfg.cycOrder_lower_upper_iff ha hb r).mpr (Or.inl hr)
  rcases h1.lt_cases with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rcases h2.lt_cases with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
    exact cycOrder_of_vals (by omega)

private lemma cycOrder_lower_right_left (cfg : LocalChainsConfig C i j) {b r l : Fin P.card}
    (hb : cfg.isLower b) (hr : rightOfQ2 cfg.L (C.pt r)) (hl : leftOfQ2 cfg.L (C.pt l)) :
    CycOrder b r l := by
  obtain ⟨a, ha⟩ := cfg.exists_upper
  have h1 : CycOrder b r a := (cfg.cycOrder_lower_upper_iff ha hb r).mpr (Or.inl hr)
  have h2 : CycOrder a l b := (cfg.cycOrder_upper_lower_iff ha hb l).mpr (Or.inl hl)
  rcases h1.lt_cases with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rcases h2.lt_cases with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
    exact cycOrder_of_vals (by omega)

/-- Planarity contradiction: two edges of `greedyTriangulation` cannot have cyclically
interleaving endpoints. -/
private lemma not_interleave_of_adj {L_ord : List (Sym2 Point)} {a b c d : Fin P.card}
    (hab : (greedyTriangulation P L_ord).Adj (C.pt a) (C.pt b))
    (hcd : (greedyTriangulation P L_ord).Adj (C.pt c) (C.pt d))
    (h1 : CycOrder a c b) (h2 : CycOrder b d a) : False := by
  have hab_ne : a ≠ b := h1.ne_ik
  have hcd_ne : c ≠ d := fun h ↦ by subst h; exact h1.asymm h2.cycle.cycle
  have hne_idx : s(a, b) ≠ s(c, d) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.ne_ij rfl
    · exact h1.ne_jk rfl
  have hne_pt : s(C.pt a, C.pt b) ≠ s(C.pt c, C.pt d) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hne_idx (by rw [C.pt_injective h1', C.pt_injective h2'])
    · exact hne_idx (by rw [C.pt_injective h1', C.pt_injective h2', Sym2.eq_swap])
  have hcross := (C.segmentsCross_iff_interleave hab_ne hcd_ne hne_idx).mpr (Or.inl ⟨h1, h2⟩)
  exact greedyTriangulation_noncrossing P L_ord hab hcd hne_pt hcross

/-- Oriented blocker of a chord `ab` with `a ∈ isUpper` and `b ∈ isLower` when no bridge exists. -/
private lemma exists_oriented_blocker (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) {a b : Fin P.card}
    (ha : cfg.isUpper a) (hb : cfg.isLower b) :
    ∃ r s : Fin P.card,
      (greedyTriangulation P L_ord).Adj (C.pt r) (C.pt s) ∧
      CycOrder a r b ∧ CycOrder b s a ∧
      dist (C.pt r) (C.pt s) ≤ dist (C.pt a) (C.pt b) := by
  have hab : a ≠ b := fun h ↦ cfg.not_isLower_and_isUpper a ⟨h ▸ hb, ha⟩
  have hnot_adj : ¬ (greedyTriangulation P L_ord).Adj (C.pt a) (C.pt b) :=
    fun hadj ↦ hno ((cfg.hasBridge_iff L_ord).mpr ⟨a, b, ha, hb, hadj⟩)
  obtain ⟨p, hp, q, hq, hadj, hcross, hlen⟩ :=
    greedyTriangulation_exists_blocker hL (C.pt_mem a) (C.pt_mem b)
      (fun h ↦ hab (C.pt_injective h)) hnot_adj
  set kp := C.idx p hp
  set kq := C.idx q hq
  have hp_eq : C.pt kp = p := C.pt_idx hp
  have hq_eq : C.pt kq = q := C.pt_idx hq
  rw [← hp_eq, ← hq_eq] at hadj hcross hlen
  have hkpq : kp ≠ kq := fun h ↦ greedyTriangulation_adj_ne hadj (congrArg C.pt h)
  have hne_pair : s(a, b) ≠ s(kp, kq) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_adj hadj
    · exact hnot_adj hadj.symm
  rcases (C.segmentsCross_iff_interleave hab hkpq hne_pair).mp hcross.symm with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨kp, kq, hadj, h1, h2, hlen⟩
  · exact ⟨kq, kp, hadj.symm, h1, h2, by rw [dist_comm]; exact hlen⟩

/-- Canonical chosen oriented blocker `(r, s)` of a chord `(a, b)`. -/
private noncomputable def chooseBlocker (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) {a b : Fin P.card}
    (ha : cfg.isUpper a) (hb : cfg.isLower b) : Fin P.card × Fin P.card :=
  let hex := cfg.exists_oriented_blocker hL hno ha hb
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private lemma chooseBlocker_spec (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) {a b : Fin P.card}
    (ha : cfg.isUpper a) (hb : cfg.isLower b) :
    let p := cfg.chooseBlocker hL hno ha hb
    (greedyTriangulation P L_ord).Adj (C.pt p.1) (C.pt p.2) ∧
    CycOrder a p.1 b ∧ CycOrder b p.2 a ∧
    dist (C.pt p.1) (C.pt p.2) ≤ dist (C.pt a) (C.pt b) :=
  Classical.choose_spec (Classical.choose_spec (cfg.exists_oriented_blocker hL hno ha hb))

/-- Reflection index map `fIdx k` from `C` to `C.mapReflectY`. -/
private noncomputable def reflectIdx (P : Finset Point) (k : Fin P.card) :
    Fin (P.image reflectY).card := by
  classical
  exact Fin.cast (Finset.card_image_of_injective P reflectY_injective).symm (Fin.rev k)

private lemma reflectIdx_pt (k : Fin P.card) :
    C.mapReflectY.pt (reflectIdx P k) = reflectY (C.pt k) := by
  classical
  rw [C.mapReflectY_pt]
  simp [reflectIdx]

private lemma reflectIdx_bijective (P : Finset Point) : Function.Bijective (reflectIdx P) := by
  classical
  have hcard := Finset.card_image_of_injective P reflectY_injective
  refine ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
  · have h1 : Fin.rev a = Fin.rev b := by
      simpa [reflectIdx] using congrArg (Fin.cast hcard) h
    exact Fin.rev_inj.mp h1
  · refine ⟨Fin.rev (Fin.cast hcard y), ?_⟩
    simp [reflectIdx]

private lemma reflectYConfig_L (cfg : LocalChainsConfig C i j) :
    cfg.reflectYConfig.L = cfg.L := by
  rw [LocalChainsConfig.L_eq, LocalChainsConfig.L_eq]
  change dist (C.mapReflectY.pt (reflectIdx P i)) (C.mapReflectY.pt (reflectIdx P j)) = _
  rw [reflectIdx_pt, reflectIdx_pt, dist_reflectY]

private lemma reflectYConfig_isUpper_iff (cfg : LocalChainsConfig C i j) (k : Fin P.card) :
    cfg.reflectYConfig.isUpper (reflectIdx P k) ↔ cfg.isLower k := by
  classical
  have hcard := Finset.card_image_of_injective P reflectY_injective
  rw [isUpper_iff, isLower_iff, reflectYConfig_L, cfg.reflectYConfig_kL, cfg.reflectYConfig_kR]
  have hpt : C.mapReflectY.pt (reflectIdx P k) = reflectY (C.pt k) := reflectIdx_pt k
  rw [hpt, reflectY_zero]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    have h1 := cycOrder_finCast hcard h
    have h2 : CycOrder cfg.kR.rev k.rev cfg.kL.rev := by simpa [reflectIdx] using h1
    have h3 := cycOrder_rev h2
    simp only [Fin.rev_rev] at h3
    exact h3.cycle
  · intro h
    have h1 := cycOrder_rev h
    have h2 : CycOrder cfg.kR.rev k.rev cfg.kL.rev := h1.cycle
    simpa [reflectIdx] using cycOrder_finCast hcard.symm h2

private lemma reflectYConfig_isLower_iff (cfg : LocalChainsConfig C i j) (k : Fin P.card) :
    cfg.reflectYConfig.isLower (reflectIdx P k) ↔ cfg.isUpper k := by
  classical
  have hcard := Finset.card_image_of_injective P reflectY_injective
  rw [isLower_iff, isUpper_iff, reflectYConfig_L, cfg.reflectYConfig_kL, cfg.reflectYConfig_kR]
  have hpt : C.mapReflectY.pt (reflectIdx P k) = reflectY (C.pt k) := reflectIdx_pt k
  rw [hpt, reflectY_zero]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    have h1 := cycOrder_finCast hcard h
    have h2 : CycOrder cfg.kL.rev k.rev cfg.kR.rev := by simpa [reflectIdx] using h1
    have h3 := cycOrder_rev h2
    simp only [Fin.rev_rev] at h3
    exact h3.cycle
  · intro h
    have h1 := cycOrder_rev h
    have h2 : CycOrder cfg.kL.rev k.rev cfg.kR.rev := h1.cycle
    simpa [reflectIdx] using cycOrder_finCast hcard.symm h2

private lemma reflectYConfig_hasBridge_iff (cfg : LocalChainsConfig C i j)
    (L_ord : List (Sym2 Point)) :
    cfg.reflectYConfig.HasBridge (L_ord.map (Sym2.map reflectY)) ↔ cfg.HasBridge L_ord := by
  classical
  rw [hasBridge_iff, hasBridge_iff]
  constructor
  · rintro ⟨a', b', ha', hb', hadj⟩
    obtain ⟨b, rfl⟩ := (reflectIdx_bijective P).2 a'
    obtain ⟨a, rfl⟩ := (reflectIdx_bijective P).2 b'
    rw [reflectYConfig_isUpper_iff] at ha'
    rw [reflectYConfig_isLower_iff] at hb'
    rw [reflectIdx_pt, reflectIdx_pt,
      greedyTriangulation_adj_map reflectY_injective segmentsCross_reflectY] at hadj
    exact ⟨a, b, hb', ha', hadj.symm⟩
  · rintro ⟨a, b, ha, hb, hadj⟩
    refine ⟨reflectIdx P b, reflectIdx P a, (reflectYConfig_isUpper_iff cfg b).mpr hb,
      (reflectYConfig_isLower_iff cfg a).mpr ha, ?_⟩
    rw [reflectIdx_pt, reflectIdx_pt,
      greedyTriangulation_adj_map reflectY_injective segmentsCross_reflectY]
    exact hadj.symm

/-! ### Left-to-right sweep and Lemma 6 (`lem:left-sweep-properties`) -/

/-- One step `(aᵢ, bᵢ, rᵢ, sᵢ)` of the left-to-right sweep, recording the chord `aᵢbᵢ` and its
oriented blocker `eᵢ = rᵢsᵢ` (`CycOrder aᵢ rᵢ bᵢ`, `CycOrder bᵢ sᵢ aᵢ`). -/
structure LeftSweepStep (n : ℕ) where
  /-- Upper-chain endpoint `aᵢ`. -/
  a : Fin n
  /-- Lower-chain endpoint `bᵢ`. -/
  b : Fin n
  /-- Left-arc endpoint `rᵢ` of the blocker edge `eᵢ`. -/
  r : Fin n
  /-- Right-arc endpoint `sᵢ` of the blocker edge `eᵢ`. -/
  s : Fin n

/-- Number of vertices in `V(A) ∪ V(B)` strictly to the right of the current sweep chord `ab`. -/
private noncomputable def rightCount (cfg : LocalChainsConfig C i j) (a b : Fin P.card) : ℕ := by
  classical
  exact (Finset.univ.filter fun k ↦
    (cfg.isUpper k ∧ (C.pt a) 0 < (C.pt k) 0) ∨
    (cfg.isLower k ∧ (C.pt b) 0 < (C.pt k) 0)).card

private lemma rightCount_lt_upper (cfg : LocalChainsConfig C i j) {a a' b : Fin P.card}
    (ha' : cfg.isUpper a') (hlt : (C.pt a) 0 < (C.pt a') 0) :
    rightCount cfg a' b < rightCount cfg a b := by
  classical
  unfold rightCount
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨hku, hkx⟩ | ⟨hkl, hkx⟩
    · exact Or.inl ⟨hku, lt_trans hlt hkx⟩
    · exact Or.inr ⟨hkl, hkx⟩
  · intro heq
    have hmem : a' ∈ Finset.univ.filter fun k ↦
        (cfg.isUpper k ∧ (C.pt a) 0 < (C.pt k) 0) ∨
        (cfg.isLower k ∧ (C.pt b) 0 < (C.pt k) 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ha', hlt⟩⟩
    rw [← heq, Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨_, hlt'⟩ | ⟨hl, _⟩
    · exact lt_irrefl _ hlt'
    · exact cfg.not_isLower_and_isUpper a' ⟨hl, ha'⟩

private lemma rightCount_lt_lower (cfg : LocalChainsConfig C i j) {a b b' : Fin P.card}
    (hb' : cfg.isLower b') (hlt : (C.pt b) 0 < (C.pt b') 0) :
    rightCount cfg a b' < rightCount cfg a b := by
  classical
  unfold rightCount
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨hku, hkx⟩ | ⟨hkl, hkx⟩
    · exact Or.inl ⟨hku, hkx⟩
    · exact Or.inr ⟨hkl, lt_trans hlt hkx⟩
  · intro heq
    have hmem : b' ∈ Finset.univ.filter fun k ↦
        (cfg.isUpper k ∧ (C.pt a) 0 < (C.pt k) 0) ∨
        (cfg.isLower k ∧ (C.pt b) 0 < (C.pt k) 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hb', hlt⟩⟩
    rw [← heq, Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨hu, _⟩ | ⟨_, hlt'⟩
    · exact cfg.not_isLower_and_isUpper b' ⟨hb', hu⟩
    · exact lt_irrefl _ hlt'

/-- Specification predicate for a left-to-right sweep sequence starting at `(a, b)`. -/
private def LeftSweepSpec (cfg : LocalChainsConfig C i j) (L_ord : List (Sym2 Point))
    (a b : Fin P.card) (steps : List (LeftSweepStep P.card)) : Prop :=
  0 < steps.length ∧
  (∀ h0 : 0 < steps.length, steps[0].a = a ∧ steps[0].b = b) ∧
  (∀ t (ht : t < steps.length),
    cfg.isUpper steps[t].a ∧ cfg.isLower steps[t].b ∧
    (greedyTriangulation P L_ord).Adj (C.pt steps[t].r) (C.pt steps[t].s) ∧
    CycOrder steps[t].a steps[t].r steps[t].b ∧
    CycOrder steps[t].b steps[t].s steps[t].a ∧
    dist (C.pt steps[t].r) (C.pt steps[t].s) ≤ dist (C.pt steps[t].a) (C.pt steps[t].b)) ∧
  (∀ t (ht : t + 1 < steps.length),
    (cfg.isUpper steps[t].s ∧ steps[t + 1].a = steps[t].s ∧ steps[t + 1].b = steps[t].b ∧
      (C.pt steps[t].a) 0 < (C.pt steps[t + 1].a) 0) ∨
    (cfg.isLower steps[t].s ∧ steps[t + 1].a = steps[t].a ∧ steps[t + 1].b = steps[t].s ∧
      (C.pt steps[t].b) 0 < (C.pt steps[t + 1].b) 0)) ∧
  (∀ hm : steps.length - 1 < steps.length,
    ¬ cfg.isUpper steps[steps.length - 1].s ∧ ¬ cfg.isLower steps[steps.length - 1].s)

/-- Recursive construction of the left-to-right sweep from `(a, b)`. -/
private noncomputable def leftSweepAux (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord)
    (a b : Fin P.card) (ha : cfg.isUpper a) (hb : cfg.isLower b) :
    List (LeftSweepStep P.card) := by
  classical
  let p := cfg.chooseBlocker hL hno ha hb
  let step : LeftSweepStep P.card := ⟨a, b, p.1, p.2⟩
  exact
    if hsu : cfg.isUpper p.2 then
      step :: cfg.leftSweepAux hL hno p.2 b hsu hb
    else if hsl : cfg.isLower p.2 then
      step :: cfg.leftSweepAux hL hno a p.2 ha hsl
    else
      [step]
termination_by rightCount cfg a b
decreasing_by
  · have hxlt : (C.pt a) 0 < (C.pt p.2) 0 := by
      have hs := (cfg.chooseBlocker_spec hL hno ha hb).2.2.1
      rcases (cfg.cycOrder_lower_upper_iff ha hb p.2).mp hs with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
      · exfalso; rw [rightOfQ2_iff] at h1; linarith [(abs_le.mp (cfg.isUpper_abs_x hsu)).2]
      · exact (cfg.not_isLower_and_isUpper p.2 ⟨h2, hsu⟩).elim
      · exact h3
    exact cfg.rightCount_lt_upper hsu hxlt
  · have hxlt : (C.pt b) 0 < (C.pt p.2) 0 := by
      have hs := (cfg.chooseBlocker_spec hL hno ha hb).2.2.1
      rcases (cfg.cycOrder_lower_upper_iff ha hb p.2).mp hs with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
      · exfalso; rw [rightOfQ2_iff] at h1; linarith [(abs_le.mp (cfg.isLower_abs_x hsl)).2]
      · exact h2
      · exact (cfg.not_isLower_and_isUpper p.2 ⟨hsl, h3⟩).elim
    exact cfg.rightCount_lt_lower hsl hxlt

/-- Structural invariants of `leftSweepAux`. -/
private lemma leftSweepAux_spec (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) :
    ∀ (n : ℕ) (a b : Fin P.card) (ha : cfg.isUpper a) (hb : cfg.isLower b),
      rightCount cfg a b ≤ n →
      cfg.LeftSweepSpec L_ord a b (cfg.leftSweepAux hL hno a b ha hb) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha hb hrc
    set p := cfg.chooseBlocker hL hno ha hb
    have hsp := cfg.chooseBlocker_spec hL hno ha hb
    change (greedyTriangulation P L_ord).Adj (C.pt p.1) (C.pt p.2) ∧
      CycOrder a p.1 b ∧ CycOrder b p.2 a ∧ dist (C.pt p.1) (C.pt p.2) ≤ dist (C.pt a) (C.pt b)
      at hsp
    by_cases hsu : cfg.isUpper p.2
    · have hxlt : (C.pt a) 0 < (C.pt p.2) 0 := by
        rcases (cfg.cycOrder_lower_upper_iff ha hb p.2).mp hsp.2.2.1 with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
        · exfalso; rw [rightOfQ2_iff] at h1; linarith [(abs_le.mp (cfg.isUpper_abs_x hsu)).2]
        · exact (cfg.not_isLower_and_isUpper p.2 ⟨h2, hsu⟩).elim
        · exact h3
      have hlt : rightCount cfg p.2 b < rightCount cfg a b := cfg.rightCount_lt_upper hsu hxlt
      have heq : cfg.leftSweepAux hL hno a b ha hb =
          ⟨a, b, p.1, p.2⟩ :: cfg.leftSweepAux hL hno p.2 b hsu hb := by
        conv_lhs => rw [leftSweepAux]
        simp only [p, hsu, ↓reduceDIte]
      obtain ⟨hlen', hhead', hstep', htrans', hlast'⟩ :=
        ih (rightCount cfg p.2 b) (by omega) p.2 b hsu hb le_rfl
      rw [heq]
      refine ⟨by simp, fun _ ↦ ⟨rfl, rfl⟩, fun t ht ↦ ?_, fun t ht ↦ ?_, fun hm ↦ ?_⟩
      · cases t with
        | zero => exact ⟨ha, hb, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
        | succ t' => exact hstep' t' (by simpa using ht)
      · cases t with
        | zero =>
          left
          have h0 := hhead' hlen'
          exact ⟨hsu, h0.1, h0.2, by
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0.1]; exact hxlt⟩
        | succ t' => exact htrans' t' (by simpa using ht)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        have hidx : (⟨a, b, p.1, p.2⟩ :: cfg.leftSweepAux hL hno p.2 b hsu hb)[
            (cfg.leftSweepAux hL hno p.2 b hsu hb).length] =
            (cfg.leftSweepAux hL hno p.2 b hsu hb)[
              (cfg.leftSweepAux hL hno p.2 b hsu hb).length - 1]'(by omega) := by
          have h1 : (⟨a, b, p.1, p.2⟩ :: cfg.leftSweepAux hL hno p.2 b hsu hb)[
              ((cfg.leftSweepAux hL hno p.2 b hsu hb).length - 1) + 1]'(by
                simp only [List.length_cons]; omega) =
              (cfg.leftSweepAux hL hno p.2 b hsu hb)[
                (cfg.leftSweepAux hL hno p.2 b hsu hb).length - 1]'(by omega) := rfl
          rw [← h1]; congr 1; omega
        rw [hidx]; exact hlast' (by omega)
    · by_cases hsl : cfg.isLower p.2
      · have hxlt : (C.pt b) 0 < (C.pt p.2) 0 := by
          rcases (cfg.cycOrder_lower_upper_iff ha hb p.2).mp hsp.2.2.1 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
          · exfalso; rw [rightOfQ2_iff] at h1; linarith [(abs_le.mp (cfg.isLower_abs_x hsl)).2]
          · exact h2
          · exact (cfg.not_isLower_and_isUpper p.2 ⟨hsl, h3⟩).elim
        have hlt : rightCount cfg a p.2 < rightCount cfg a b := cfg.rightCount_lt_lower hsl hxlt
        have heq : cfg.leftSweepAux hL hno a b ha hb =
            ⟨a, b, p.1, p.2⟩ :: cfg.leftSweepAux hL hno a p.2 ha hsl := by
          conv_lhs => rw [leftSweepAux]
          simp only [p, hsu, hsl, ↓reduceDIte]
        obtain ⟨hlen', hhead', hstep', htrans', hlast'⟩ :=
          ih (rightCount cfg a p.2) (by omega) a p.2 ha hsl le_rfl
        rw [heq]
        refine ⟨by simp, fun _ ↦ ⟨rfl, rfl⟩, fun t ht ↦ ?_, fun t ht ↦ ?_, fun hm ↦ ?_⟩
        · cases t with
          | zero => exact ⟨ha, hb, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
          | succ t' => exact hstep' t' (by simpa using ht)
        · cases t with
          | zero =>
            right
            have h0 := hhead' hlen'
            exact ⟨hsl, h0.1, h0.2, by
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0.2]; exact hxlt⟩
          | succ t' => exact htrans' t' (by simpa using ht)
        · simp only [List.length_cons, Nat.add_sub_cancel]
          have hidx : (⟨a, b, p.1, p.2⟩ :: cfg.leftSweepAux hL hno a p.2 ha hsl)[
              (cfg.leftSweepAux hL hno a p.2 ha hsl).length] =
              (cfg.leftSweepAux hL hno a p.2 ha hsl)[
                (cfg.leftSweepAux hL hno a p.2 ha hsl).length - 1]'(by omega) := by
            have h1 : (⟨a, b, p.1, p.2⟩ :: cfg.leftSweepAux hL hno a p.2 ha hsl)[
                ((cfg.leftSweepAux hL hno a p.2 ha hsl).length - 1) + 1]'(by
                  simp only [List.length_cons]; omega) =
                (cfg.leftSweepAux hL hno a p.2 ha hsl)[
                  (cfg.leftSweepAux hL hno a p.2 ha hsl).length - 1]'(by omega) := rfl
            rw [← h1]; congr 1; omega
          rw [hidx]; exact hlast' (by omega)
      · have heq : cfg.leftSweepAux hL hno a b ha hb = [⟨a, b, p.1, p.2⟩] := by
          conv_lhs => rw [leftSweepAux]
          simp only [p, hsu, hsl, ↓reduceDIte]
        rw [heq]
        refine ⟨by simp, fun _ ↦ ⟨rfl, rfl⟩, fun t ht ↦ ?_, fun t ht ↦ by simp at ht,
          fun _ ↦ ⟨hsu, hsl⟩⟩
        have ht0 : t = 0 := by simp at ht; omega
        subst ht0
        exact ⟨ha, hb, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩

/-- Leftmost vertex of `isUpper`. -/
private noncomputable def leftmostUpper (cfg : LocalChainsConfig C i j) : Fin P.card := by
  classical
  let SU := Finset.univ.filter fun k ↦ cfg.isUpper k
  have hne : SU.Nonempty := by
    obtain ⟨a, ha⟩ := cfg.exists_upper; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  exact Classical.choose (Finset.exists_min_image SU (fun k ↦ (C.pt k) 0) hne)

private lemma leftmostUpper_spec (cfg : LocalChainsConfig C i j) :
    cfg.isUpper cfg.leftmostUpper ∧
      ∀ k : Fin P.card, cfg.isUpper k → (C.pt cfg.leftmostUpper) 0 ≤ (C.pt k) 0 := by
  classical
  let SU := Finset.univ.filter fun k ↦ cfg.isUpper k
  have hne : SU.Nonempty := by
    obtain ⟨a, ha⟩ := cfg.exists_upper; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hsp := Classical.choose_spec (Finset.exists_min_image SU (fun k ↦ (C.pt k) 0) hne)
  exact ⟨(Finset.mem_filter.mp hsp.1).2, fun k hk ↦
    hsp.2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩

/-- Leftmost vertex of `isLower`. -/
private noncomputable def leftmostLower (cfg : LocalChainsConfig C i j) : Fin P.card := by
  classical
  let SW := Finset.univ.filter fun k ↦ cfg.isLower k
  have hne : SW.Nonempty := by
    obtain ⟨b, hb⟩ := cfg.exists_lower; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  exact Classical.choose (Finset.exists_min_image SW (fun k ↦ (C.pt k) 0) hne)

private lemma leftmostLower_spec (cfg : LocalChainsConfig C i j) :
    cfg.isLower cfg.leftmostLower ∧
      ∀ k : Fin P.card, cfg.isLower k → (C.pt cfg.leftmostLower) 0 ≤ (C.pt k) 0 := by
  classical
  let SW := Finset.univ.filter fun k ↦ cfg.isLower k
  have hne : SW.Nonempty := by
    obtain ⟨b, hb⟩ := cfg.exists_lower; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have hsp := Classical.choose_spec (Finset.exists_min_image SW (fun k ↦ (C.pt k) 0) hne)
  exact ⟨(Finset.mem_filter.mp hsp.1).2, fun k hk ↦
    hsp.2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩

/-- The left-to-right sweep sequence `a₁b₁, …, aₘbₘ` starting from the leftmost vertices of `V(A)`
and `V(B)`. -/
noncomputable def leftSweep (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) : List (LeftSweepStep P.card) :=
  cfg.leftSweepAux hL hno cfg.leftmostUpper cfg.leftmostLower
    cfg.leftmostUpper_spec.1 cfg.leftmostLower_spec.1

private lemma leftSweep_spec (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) :
    cfg.LeftSweepSpec L_ord cfg.leftmostUpper cfg.leftmostLower (cfg.leftSweep hL hno) :=
  cfg.leftSweepAux_spec hL hno (rightCount cfg cfg.leftmostUpper cfg.leftmostLower)
    cfg.leftmostUpper cfg.leftmostLower cfg.leftmostUpper_spec.1 cfg.leftmostLower_spec.1 le_rfl

private lemma leftSweep_mono {steps : List (LeftSweepStep P.card)}
    (htrans : ∀ t (ht : t + 1 < steps.length),
      (steps[t + 1].a = steps[t].s ∧ steps[t + 1].b = steps[t].b ∧
        (C.pt steps[t].a) 0 < (C.pt steps[t + 1].a) 0) ∨
      (steps[t + 1].a = steps[t].a ∧ steps[t + 1].b = steps[t].s ∧
        (C.pt steps[t].b) 0 < (C.pt steps[t + 1].b) 0)) :
    ∀ t₁ t₂ (h₁ : t₁ < steps.length) (h₂ : t₂ < steps.length), t₁ ≤ t₂ →
      (C.pt steps[t₁].a) 0 ≤ (C.pt steps[t₂].a) 0 ∧
      (C.pt steps[t₁].b) 0 ≤ (C.pt steps[t₂].b) 0 := by
  intro t₁ t₂ h₁ h₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    obtain ⟨iha, ihb⟩ := ih (by omega) (by omega)
    have hstep := htrans (t₁ + d) (by omega)
    simp only [Nat.add_assoc] at hstep
    rcases hstep with ⟨_, hb, hxa⟩ | ⟨ha, _, hxb⟩
    · exact ⟨le_trans iha hxa.le, by rw [hb]; exact ihb⟩
    · exact ⟨by rw [ha]; exact iha, le_trans ihb hxb.le⟩

/-- **Lemma 6 (`lem:left-sweep-properties`)**: Assuming no bridge exists in `Q₂` and
`R₁ ∩ V(A) ≠ ∅` (where `A` is the upper chain):
(i) for every step `t`, the left blocker endpoint `r_t` lies strictly to the left of `Q₂`;
(ii) there exists a step `k` whose right blocker endpoint `s_k` lies in `Q₁ ∩ (V(A) ∪ V(B))`. -/
theorem leftSweep_properties (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord)
    (hR1U : ∃ k : Fin P.card, cfg.isUpper k ∧ inR1 cfg.L (C.pt k)) :
    let steps := cfg.leftSweep hL hno
    0 < steps.length ∧
    (∀ t (ht : t < steps.length), leftOfQ2 cfg.L (C.pt steps[t].r)) ∧
    (∃ k, ∃ hk : k < steps.length,
      inQ1 cfg.L (C.pt steps[k].s) ∧ (cfg.isUpper steps[k].s ∨ cfg.isLower steps[k].s)) := by
  have hLpos := cfg.L_pos'
  set steps := cfg.leftSweep hL hno
  have hspec : cfg.LeftSweepSpec L_ord cfg.leftmostUpper cfg.leftmostLower steps :=
    cfg.leftSweep_spec hL hno
  obtain ⟨hlen, hhead, hstep, htrans, hlast⟩ := hspec
  have htrans_simple : ∀ t (ht : t + 1 < steps.length),
      (steps[t + 1].a = steps[t].s ∧ steps[t + 1].b = steps[t].b ∧
        (C.pt steps[t].a) 0 < (C.pt steps[t + 1].a) 0) ∨
      (steps[t + 1].a = steps[t].a ∧ steps[t + 1].b = steps[t].s ∧
        (C.pt steps[t].b) 0 < (C.pt steps[t + 1].b) 0) := fun t ht ↦ by
    rcases htrans t ht with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have hmono := leftSweep_mono (C := C) htrans_simple
  -- Part (i): strong induction on `t`.
  have hpart1 : ∀ t (ht : t < steps.length), leftOfQ2 cfg.L (C.pt steps[t].r) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      obtain ⟨hat, hbt, hadj_t, hord_rt, hord_st, _⟩ := hstep t ht
      rcases (cfg.cycOrder_upper_lower_iff hat hbt steps[t].r).mp hord_rt with
          hl | ⟨hru, hrx⟩ | ⟨hrl, hrx⟩
      · exact hl
      · -- `r_t ∈ isUpper` with `x(r_t) < x(a_t)`: contradicts planarity with edge to `a_j`.
        exfalso
        let S := (Finset.range (t + 1)).filter fun u ↦
          ∃ hu : u < steps.length, (C.pt steps[t].r) 0 < (C.pt steps[u].a) 0
        have hSne : S.Nonempty :=
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hrx⟩⟩
        set u₀ := S.min' hSne
        have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hSne
        rw [Finset.mem_filter] at hu₀_mem
        have hu₀_le : u₀ ≤ t := by have := Finset.mem_range.mp hu₀_mem.1; omega
        obtain ⟨hu₀_lt, hrx_u₀⟩ := hu₀_mem.2
        have hu₀_pos : 0 < u₀ := by
          by_contra h0
          have heq : u₀ = 0 := by omega
          have hstep0 : steps[u₀] = steps[0] := by congr 1
          have h0a := (hhead hlen).1
          have hmin := cfg.leftmostUpper_spec.2 steps[t].r hru
          rw [hstep0, h0a] at hrx_u₀
          linarith
        have hprev_le : (C.pt steps[u₀ - 1].a) 0 ≤ (C.pt steps[t].r) 0 := by
          by_contra hgt; push Not at hgt
          have hmem : u₀ - 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, hgt⟩
          have := Finset.min'_le S (u₀ - 1) hmem; omega
        have hstep_adv : steps[u₀].a = steps[u₀ - 1].s := by
          have ht1 := htrans (u₀ - 1) (by omega)
          have hstep_eq : steps[u₀ - 1 + 1]'(by omega) = steps[u₀] := by congr 1; omega
          rw [hstep_eq] at ht1
          rcases ht1 with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
          · exact h1
          · exfalso; rw [h1] at hrx_u₀; linarith
        have hr_prev : leftOfQ2 cfg.L (C.pt steps[u₀ - 1].r) := ih (u₀ - 1) (by omega) (by omega)
        have hadj_prev : (greedyTriangulation P L_ord).Adj
            (C.pt steps[u₀ - 1].r) (C.pt steps[u₀].a) := by
          rw [hstep_adv]; exact (hstep (u₀ - 1) (by omega)).2.2.1
        have hau₀ : cfg.isUpper steps[u₀].a := (hstep u₀ hu₀_lt).1
        have hau₀_le_at : (C.pt steps[u₀].a) 0 ≤ (C.pt steps[t].a) 0 :=
          (hmono u₀ t hu₀_lt ht hu₀_le).1
        have hord1 : CycOrder steps[u₀].a steps[t].r steps[u₀ - 1].r :=
          cfg.cycOrder_upper_upper_left hr_prev hru hau₀ hrx_u₀
        have hord2 : CycOrder steps[u₀ - 1].r steps[t].s steps[u₀].a := by
          rcases (cfg.cycOrder_lower_upper_iff hat hbt steps[t].s).mp hord_st with
              hsr | ⟨hsl, _⟩ | ⟨hsu, hsx⟩
          · exact cfg.cycOrder_left_right_upper hr_prev hsr hau₀
          · exact ((cfg.cycOrder_upper_lower_iff hau₀ hsl steps[u₀ - 1].r).mpr
              (Or.inl hr_prev)).cycle
          · exact (cfg.cycOrder_upper_upper_left hr_prev hau₀ hsu
              (lt_of_le_of_lt hau₀_le_at hsx)).cycle.cycle
        exact not_interleave_of_adj (C := C) hadj_prev.symm hadj_t hord1 hord2
      · -- `r_t ∈ isLower` with `x(r_t) < x(b_t)`: contradicts planarity with edge to `b_j`.
        exfalso
        let S := (Finset.range (t + 1)).filter fun u ↦
          ∃ hu : u < steps.length, (C.pt steps[t].r) 0 < (C.pt steps[u].b) 0
        have hSne : S.Nonempty :=
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hrx⟩⟩
        set u₀ := S.min' hSne
        have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hSne
        rw [Finset.mem_filter] at hu₀_mem
        have hu₀_le : u₀ ≤ t := by have := Finset.mem_range.mp hu₀_mem.1; omega
        obtain ⟨hu₀_lt, hrx_u₀⟩ := hu₀_mem.2
        have hu₀_pos : 0 < u₀ := by
          by_contra h0
          have heq : u₀ = 0 := by omega
          have hstep0 : steps[u₀] = steps[0] := by congr 1
          have h0b := (hhead hlen).2
          have hmin := cfg.leftmostLower_spec.2 steps[t].r hrl
          rw [hstep0, h0b] at hrx_u₀
          linarith
        have hprev_le : (C.pt steps[u₀ - 1].b) 0 ≤ (C.pt steps[t].r) 0 := by
          by_contra hgt; push Not at hgt
          have hmem : u₀ - 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, hgt⟩
          have := Finset.min'_le S (u₀ - 1) hmem; omega
        have hstep_adv : steps[u₀].b = steps[u₀ - 1].s := by
          have ht1 := htrans (u₀ - 1) (by omega)
          have hstep_eq : steps[u₀ - 1 + 1]'(by omega) = steps[u₀] := by congr 1; omega
          rw [hstep_eq] at ht1
          rcases ht1 with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩
          · exfalso; rw [h2] at hrx_u₀; linarith
          · exact h2
        have hr_prev : leftOfQ2 cfg.L (C.pt steps[u₀ - 1].r) := ih (u₀ - 1) (by omega) (by omega)
        have hadj_prev : (greedyTriangulation P L_ord).Adj
            (C.pt steps[u₀ - 1].r) (C.pt steps[u₀].b) := by
          rw [hstep_adv]; exact (hstep (u₀ - 1) (by omega)).2.2.1
        have hbu₀ : cfg.isLower steps[u₀].b := (hstep u₀ hu₀_lt).2.1
        have hbu₀_le_bt : (C.pt steps[u₀].b) 0 ≤ (C.pt steps[t].b) 0 :=
          (hmono u₀ t hu₀_lt ht hu₀_le).2
        have hord1 : CycOrder steps[u₀ - 1].r steps[t].r steps[u₀].b :=
          cfg.cycOrder_left_lower_lower hr_prev hrl hbu₀ hrx_u₀
        have hord2 : CycOrder steps[u₀].b steps[t].s steps[u₀ - 1].r := by
          rcases (cfg.cycOrder_lower_upper_iff hat hbt steps[t].s).mp hord_st with
              hsr | ⟨hsl, hsx⟩ | ⟨hsu, _⟩
          · exact cfg.cycOrder_lower_right_left hbu₀ hsr hr_prev
          · exact (cfg.cycOrder_left_lower_lower hr_prev hbu₀ hsl
              (lt_of_le_of_lt hbu₀_le_bt hsx)).cycle
          · exact ((cfg.cycOrder_upper_lower_iff hsu hbu₀ steps[u₀ - 1].r).mpr
              (Or.inl hr_prev)).cycle.cycle
        exact not_interleave_of_adj (C := C) hadj_prev hadj_t hord1 hord2
  -- Part (ii): maximize `k` with `a_k ∈ R₁` and `x(b_k) ≤ L / 2`.
  have h0_cond : inR1 cfg.L (C.pt steps[0].a) ∧ (C.pt steps[0].b) 0 ≤ cfg.L / 2 := by
    have h0 := hhead hlen
    rw [h0.1, h0.2]
    constructor
    · obtain ⟨k0, hk0u, hk0r1⟩ := hR1U
      have hle := cfg.leftmostUpper_spec.2 k0 hk0u
      have hk0c := (inR1_coords hLpos).mp hk0r1
      have ha0_in := cfg.isUpper_inQ2 cfg.leftmostUpper_spec.1
      exact (inR1_coords hLpos).mpr
        ⟨by linarith [(abs_le.mp (inQ2_abs_x ha0_in)).1],
          lt_of_le_of_lt hle hk0c.2.1, inQ2_abs_y ha0_in⟩
    · obtain ⟨b0, hb0l, hb0x⟩ := cfg.exists_lower_abs_x_le_half
      exact le_trans (cfg.leftmostLower_spec.2 b0 hb0l) (abs_le.mp hb0x).2
  classical
  let K := (Finset.range steps.length).filter fun t ↦
    ∃ ht : t < steps.length, inR1 cfg.L (C.pt steps[t].a) ∧ (C.pt steps[t].b) 0 ≤ cfg.L / 2
  have hKne : K.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, hlen, h0_cond⟩⟩
  let k := K.max' hKne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem K hKne)
  obtain ⟨hk_lt, hak_r1, hbk_x⟩ := hk_mem.2
  have hk_max : ∀ t (ht : t < steps.length),
      inR1 cfg.L (C.pt steps[t].a) → (C.pt steps[t].b) 0 ≤ cfg.L / 2 → t ≤ k := fun t ht h1 h2 ↦
    Finset.le_max' K t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, h1, h2⟩)
  obtain ⟨hak_u, hbk_l, _, _, hord_sk, hlen_k⟩ := hstep k hk_lt
  have hrk_left : leftOfQ2 cfg.L (C.pt steps[k].r) := hpart1 k hk_lt
  have hab_lt : dist (C.pt steps[k].a) (C.pt steps[k].b) < (19 / 5 : ℝ) * cfg.L :=
    dist_lt_of_inR1_of_x_le hLpos hak_r1 (cfg.isLower_inQ2 hbk_l) hbk_x
  have hsk_inQ1 : inQ1 cfg.L (C.pt steps[k].s) ∧
      (cfg.isUpper steps[k].s ∨ cfg.isLower steps[k].s) := by
    rcases cfg.vertex_four_cases steps[k].s with hleft | hlo | hright | hup
    · exfalso
      rcases (cfg.cycOrder_lower_upper_iff hak_u hbk_l steps[k].s).mp hord_sk with
          hr | ⟨hl, _⟩ | ⟨hu, _⟩
      · rw [leftOfQ2_iff] at hleft; rw [rightOfQ2_iff] at hr; linarith
      · rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp (cfg.isLower_abs_x hl)).1]
      · rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp (cfg.isUpper_abs_x hu)).1]
    · rcases (inQ2_partition hLpos).mp (cfg.isLower_inQ2 hlo) with hr1 | hq1 | hr4
      · exfalso
        have hk1_lt : k + 1 < steps.length := by
          by_contra hge
          have hstep_eq : steps[steps.length - 1]'(by omega) = steps[k] := by congr 1; omega
          exact (hlast (by omega)).2 (by rw [hstep_eq]; exact hlo)
        rcases htrans k hk1_lt with ⟨hsu, _, _, _⟩ | ⟨_, ha1, hb1, _⟩
        · exact cfg.not_isLower_and_isUpper steps[k].s ⟨hlo, hsu⟩
        · have hle := hk_max (k + 1) hk1_lt (by rw [ha1]; exact hak_r1)
            (by rw [hb1]; linarith [((inR1_coords hLpos).mp hr1).2.1])
          omega
      · exact ⟨hq1, Or.inr hlo⟩
      · exfalso
        have := dist_gt_of_leftOfQ2_inR4 hLpos hrk_left hr4
        linarith
    · exfalso
      have := dist_gt_of_leftOfQ2_rightOfQ2 hrk_left hright
      linarith
    · rcases (inQ2_partition hLpos).mp (cfg.isUpper_inQ2 hup) with hr1 | hq1 | hr4
      · exfalso
        have hk1_lt : k + 1 < steps.length := by
          by_contra hge
          have hstep_eq : steps[steps.length - 1]'(by omega) = steps[k] := by congr 1; omega
          exact (hlast (by omega)).1 (by rw [hstep_eq]; exact hup)
        rcases htrans k hk1_lt with ⟨_, ha1, hb1, _⟩ | ⟨hsl, _, _, _⟩
        · have hle := hk_max (k + 1) hk1_lt (by rw [ha1]; exact hr1) (by rw [hb1]; exact hbk_x)
          omega
        · exact cfg.not_isLower_and_isUpper steps[k].s ⟨hsl, hup⟩
      · exact ⟨hq1, Or.inl hup⟩
      · exfalso
        have := dist_gt_of_leftOfQ2_inR4 hLpos hrk_left hr4
        linarith
  exact ⟨hlen, hpart1, k, hk_lt, hsk_inQ1⟩

/-! ### Unified right-to-left sweep and Lemma 7 (`lem:right-sweep`) -/

/-- Rightmost vertex of `isLower`. -/
private noncomputable def rightmostLower (cfg : LocalChainsConfig C i j) : Fin P.card := by
  classical
  let SW := Finset.univ.filter fun k ↦ cfg.isLower k
  have hne : SW.Nonempty := by
    obtain ⟨b, hb⟩ := cfg.exists_lower; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  exact Classical.choose (Finset.exists_max_image SW (fun k ↦ (C.pt k) 0) hne)

private lemma rightmostLower_spec (cfg : LocalChainsConfig C i j) :
    cfg.isLower cfg.rightmostLower ∧
      ∀ k : Fin P.card, cfg.isLower k → (C.pt k) 0 ≤ (C.pt cfg.rightmostLower) 0 := by
  classical
  let SW := Finset.univ.filter fun k ↦ cfg.isLower k
  have hne : SW.Nonempty := by
    obtain ⟨b, hb⟩ := cfg.exists_lower; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have hsp := Classical.choose_spec (Finset.exists_max_image SW (fun k ↦ (C.pt k) 0) hne)
  exact ⟨(Finset.mem_filter.mp hsp.1).2, fun k hk ↦
    hsp.2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩

/-- One step `(zᵢ, qᵢ, pᵢ)` of the right-to-left sweep keeping `aStar ∈ V(A) ∩ R₄` fixed. -/
private structure RightSweepStep (n : ℕ) where
  z : Fin n
  q : Fin n
  p : Fin n

/-- Number of lower-chain vertices strictly to the left of `z`. -/
private noncomputable def leftLowerCount (cfg : LocalChainsConfig C i j) (z : Fin P.card) : ℕ := by
  classical
  exact (Finset.univ.filter fun k ↦ cfg.isLower k ∧ (C.pt k) 0 < (C.pt z) 0).card

private lemma leftLowerCount_lt (cfg : LocalChainsConfig C i j) {z z' : Fin P.card}
    (hz' : cfg.isLower z') (hlt : (C.pt z') 0 < (C.pt z) 0) :
    leftLowerCount cfg z' < leftLowerCount cfg z := by
  classical
  unfold leftLowerCount
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, lt_trans hk.2 hlt⟩
  · intro heq
    have hmem : z' ∈ Finset.univ.filter fun k ↦ cfg.isLower k ∧ (C.pt k) 0 < (C.pt z) 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz', hlt⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2.2

/-- Specification predicate for a right-to-left sweep sequence starting at `z`. -/
private def RightSweepSpec (cfg : LocalChainsConfig C i j) (L_ord : List (Sym2 Point))
    (aStar z : Fin P.card) (steps : List (RightSweepStep P.card)) : Prop :=
  0 < steps.length ∧
  (∀ h0 : 0 < steps.length, steps[0].z = z) ∧
  (∀ t (ht : t < steps.length),
    cfg.isLower steps[t].z ∧ inR4 cfg.L (C.pt steps[t].z) ∧
    (greedyTriangulation P L_ord).Adj (C.pt steps[t].q) (C.pt steps[t].p) ∧
    CycOrder aStar steps[t].q steps[t].z ∧ CycOrder steps[t].z steps[t].p aStar ∧
    dist (C.pt steps[t].q) (C.pt steps[t].p) ≤ dist (C.pt aStar) (C.pt steps[t].z)) ∧
  (∀ t (ht : t + 1 < steps.length),
    steps[t + 1].z = steps[t].q ∧ (C.pt steps[t + 1].z) 0 < (C.pt steps[t].z) 0) ∧
  (∀ hm : steps.length - 1 < steps.length,
    ¬ (cfg.isLower steps[steps.length - 1].q ∧ inR4 cfg.L (C.pt steps[steps.length - 1].q)))

/-- Recursive right-to-left sweep along `isLower` keeping `aStar ∈ isUpper ∩ R₄` fixed. -/
private noncomputable def rightSweepAux (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord)
    (aStar : Fin P.card) (haStar : cfg.isUpper aStar)
    (z : Fin P.card) (hz : cfg.isLower z) :
    List (RightSweepStep P.card) := by
  classical
  let qp := cfg.chooseBlocker hL hno haStar hz
  let step : RightSweepStep P.card := ⟨z, qp.1, qp.2⟩
  exact
    if hq : cfg.isLower qp.1 ∧ inR4 cfg.L (C.pt qp.1) then
      step :: cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1
    else
      [step]
termination_by leftLowerCount cfg z
decreasing_by
  have hxlt : (C.pt qp.1) 0 < (C.pt z) 0 := by
    have hord := (cfg.chooseBlocker_spec hL hno haStar hz).2.1
    rcases (cfg.cycOrder_upper_lower_iff haStar hz qp.1).mp hord with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
    · exfalso; rw [leftOfQ2_iff] at h1; linarith [(abs_le.mp (cfg.isLower_abs_x hq.1)).1]
    · exact (cfg.not_isLower_and_isUpper qp.1 ⟨hq.1, h2⟩).elim
    · exact h3
  exact cfg.leftLowerCount_lt hq.1 hxlt

private lemma rightSweepAux_spec (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) (aStar : Fin P.card) (haStar : cfg.isUpper aStar) :
    ∀ (n : ℕ) (z : Fin P.card) (hz : cfg.isLower z),
      inR4 cfg.L (C.pt z) → leftLowerCount cfg z ≤ n →
      cfg.RightSweepSpec L_ord aStar z (cfg.rightSweepAux hL hno aStar haStar z hz) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hzR4 hlc
    set qp := cfg.chooseBlocker hL hno haStar hz
    have hsp := cfg.chooseBlocker_spec hL hno haStar hz
    change (greedyTriangulation P L_ord).Adj (C.pt qp.1) (C.pt qp.2) ∧
      CycOrder aStar qp.1 z ∧ CycOrder z qp.2 aStar ∧
      dist (C.pt qp.1) (C.pt qp.2) ≤ dist (C.pt aStar) (C.pt z) at hsp
    by_cases hq : cfg.isLower qp.1 ∧ inR4 cfg.L (C.pt qp.1)
    · have hxlt : (C.pt qp.1) 0 < (C.pt z) 0 := by
        rcases (cfg.cycOrder_upper_lower_iff haStar hz qp.1).mp hsp.2.1 with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
        · exfalso; rw [leftOfQ2_iff] at h1; linarith [(abs_le.mp (cfg.isLower_abs_x hq.1)).1]
        · exact (cfg.not_isLower_and_isUpper qp.1 ⟨hq.1, h2⟩).elim
        · exact h3
      have hlt := cfg.leftLowerCount_lt hq.1 hxlt
      have heq : cfg.rightSweepAux hL hno aStar haStar z hz =
          ⟨z, qp.1, qp.2⟩ :: cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1 := by
        conv_lhs => rw [rightSweepAux]
        simp only [qp, hq, and_self, ↓reduceDIte]
      obtain ⟨hlen', hhead', hstep', htrans', hlast'⟩ :=
        ih (leftLowerCount cfg qp.1) (by omega) qp.1 hq.1 hq.2 le_rfl
      rw [heq]
      refine ⟨by simp, fun _ ↦ rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, fun hm ↦ ?_⟩
      · cases t with
        | zero => exact ⟨hz, hzR4, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
        | succ t' => exact hstep' t' (by simpa using ht)
      · cases t with
        | zero =>
          have h0 := hhead' hlen'
          exact ⟨h0, by
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0]; exact hxlt⟩
        | succ t' => exact htrans' t' (by simpa using ht)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        have hidx : (⟨z, qp.1, qp.2⟩ :: cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1)[
            (cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1).length] =
            (cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1)[
              (cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1).length - 1]'(by omega) := by
          have h1 : (⟨z, qp.1, qp.2⟩ :: cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1)[
              ((cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1).length - 1) + 1]'(by
                simp only [List.length_cons]; omega) =
              (cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1)[
                (cfg.rightSweepAux hL hno aStar haStar qp.1 hq.1).length - 1]'(by omega) := rfl
          rw [← h1]; congr 1; omega
        rw [hidx]; exact hlast' (by omega)
    · have heq : cfg.rightSweepAux hL hno aStar haStar z hz = [⟨z, qp.1, qp.2⟩] := by
        conv_lhs => rw [rightSweepAux]
        simp only [qp, hq, ↓reduceDIte]
      rw [heq]
      refine ⟨by simp, fun _ ↦ rfl, fun t ht ↦ ?_, fun t ht ↦ by simp at ht, fun _ ↦ hq⟩
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0
      exact ⟨hz, hzR4, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩

/-- Core right-sweep theorem: given an edge `rLeft aStar ∈ E(T)` entering from the left of `Q₂`
to `aStar ∈ V(A) ∩ R₄` with no bridge in `Q₂`, there exists an edge `pq ∈ E(T)` with `p` strictly
to the right of `Q₂` and `q ∈ Q₁ ∩ V(B)`. -/
private theorem exists_right_edge_to_lower_Q1 (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord)
    {aStar rLeft : Fin P.card} (haStar : cfg.isUpper aStar)
    (haStar_R4 : inR4 cfg.L (C.pt aStar))
    (hrLeft : leftOfQ2 cfg.L (C.pt rLeft))
    (hadj_left : (greedyTriangulation P L_ord).Adj (C.pt rLeft) (C.pt aStar)) :
    ∃ p q : Fin P.card,
      (greedyTriangulation P L_ord).Adj (C.pt p) (C.pt q) ∧
      rightOfQ2 cfg.L (C.pt p) ∧ cfg.isLower q ∧ inQ1 cfg.L (C.pt q) := by
  have hLpos := cfg.L_pos'
  -- Common ruling-out lemma: an oriented blocker `(q, p)` of `(aStar, z)` with `dist q p < 19/5 L`
  -- cannot have `p ∈ isUpper` (strictly right of `aStar`).
  have hnot_p_upper : ∀ z q p : Fin P.card, cfg.isLower z →
      (greedyTriangulation P L_ord).Adj (C.pt q) (C.pt p) →
      CycOrder aStar q z → dist (C.pt q) (C.pt p) < (19 / 5 : ℝ) * cfg.L →
      cfg.isUpper p → (C.pt aStar) 0 < (C.pt p) 0 → False := by
    intro z q p hz hadj hord_q hlen hp_u hpx
    rcases (cfg.cycOrder_upper_lower_iff haStar hz q).mp hord_q with
        hq_left | ⟨hq_u, hqx⟩ | ⟨hq_l, _⟩
    · have hp_R4 : inR4 cfg.L (C.pt p) := by
        have h1 := (inR4_coords hLpos).mp haStar_R4
        have h2 := cfg.isUpper_inQ2 hp_u
        exact (inR4_coords hLpos).mpr
          ⟨lt_trans h1.1 hpx, (abs_le.mp (inQ2_abs_x h2)).2, inQ2_abs_y h2⟩
      have := dist_gt_of_leftOfQ2_inR4 hLpos hq_left hp_R4
      linarith
    · have h1 : CycOrder aStar q rLeft := cfg.cycOrder_upper_upper_left hrLeft hq_u haStar hqx
      have h2 : CycOrder rLeft p aStar :=
        (cfg.cycOrder_upper_upper_left hrLeft haStar hp_u hpx).cycle.cycle
      exact not_interleave_of_adj (C := C) hadj_left.symm hadj h1 h2
    · exact hno ((cfg.hasBridge_iff L_ord).mpr ⟨p, q, hp_u, hq_l, hadj.symm⟩)
  -- Common ruling-out lemma: if `rightOfQ2 p`, `CycOrder aStar q z`, `dist q p < 19/5 L`, then
  -- `q` cannot be `leftOfQ2`, cannot be `isUpper`, and cannot be `inR1`.
  have hq_lower_not_R1 : ∀ z q p : Fin P.card, cfg.isLower z →
      (greedyTriangulation P L_ord).Adj (C.pt q) (C.pt p) →
      CycOrder aStar q z → dist (C.pt q) (C.pt p) < (19 / 5 : ℝ) * cfg.L →
      rightOfQ2 cfg.L (C.pt p) →
      cfg.isLower q ∧ (C.pt q) 0 < (C.pt z) 0 ∧ ¬ inR1 cfg.L (C.pt q) := by
    intro z q p hz hadj hord_q hlen hp_right
    rcases (cfg.cycOrder_upper_lower_iff haStar hz q).mp hord_q with
        hq_left | ⟨hq_u, hqx⟩ | ⟨hq_l, hqx⟩
    · exfalso; have := dist_gt_of_leftOfQ2_rightOfQ2 hq_left hp_right; linarith
    · exfalso
      have h1 : CycOrder aStar q rLeft := cfg.cycOrder_upper_upper_left hrLeft hq_u haStar hqx
      have h2 : CycOrder rLeft p aStar := cfg.cycOrder_left_right_upper hrLeft hp_right haStar
      exact not_interleave_of_adj (C := C) hadj_left.symm hadj h1 h2
    · refine ⟨hq_l, hqx, fun hq_r1 ↦ ?_⟩
      have := dist_gt_of_rightOfQ2_inR1 hLpos hp_right hq_r1
      rw [dist_comm] at hlen; linarith
  set z₁ := cfg.rightmostLower
  have hz₁_l : cfg.isLower z₁ := cfg.rightmostLower_spec.1
  have hz₁_x : -(cfg.L / 2) ≤ (C.pt z₁) 0 := by
    obtain ⟨b0, hb0l, hb0x⟩ := cfg.exists_lower_abs_x_le_half
    exact le_trans (abs_le.mp hb0x).1 (cfg.rightmostLower_spec.2 b0 hb0l)
  rcases (inQ2_partition hLpos).mp (cfg.isLower_inQ2 hz₁_l) with hz₁_R1 | hz₁_Q1 | hz₁_R4
  · exfalso; linarith [((inR1_coords hLpos).mp hz₁_R1).2.1]
  · -- Case 1: `z₁ ∈ Q₁`.
    obtain ⟨q, p, hadj, hord_q, hord_p, hlen⟩ := cfg.exists_oriented_blocker hL hno haStar hz₁_l
    have haz_lt : dist (C.pt aStar) (C.pt z₁) < (19 / 5 : ℝ) * cfg.L :=
      dist_lt_of_inR4_of_x_ge hLpos haStar_R4 (cfg.isLower_inQ2 hz₁_l) hz₁_x
    have hlen_lt : dist (C.pt q) (C.pt p) < (19 / 5 : ℝ) * cfg.L := lt_of_le_of_lt hlen haz_lt
    have hp_right : rightOfQ2 cfg.L (C.pt p) := by
      rcases (cfg.cycOrder_lower_upper_iff haStar hz₁_l p).mp hord_p with
          hr | ⟨hl, hpx⟩ | ⟨hu, hpx⟩
      · exact hr
      · exfalso; linarith [cfg.rightmostLower_spec.2 p hl]
      · exact (hnot_p_upper z₁ q p hz₁_l hadj hord_q hlen_lt hu hpx).elim
    obtain ⟨hq_l, hqx, hq_notR1⟩ := hq_lower_not_R1 z₁ q p hz₁_l hadj hord_q hlen_lt hp_right
    have hq_Q1 : inQ1 cfg.L (C.pt q) := by
      rcases (inQ2_partition hLpos).mp (cfg.isLower_inQ2 hq_l) with hr1 | hq1 | hr4
      · exact (hq_notR1 hr1).elim
      · exact hq1
      · exfalso
        have h1 := ((inR4_coords hLpos).mp hr4).1
        have h2 := (abs_le.mp (inQ1_abs_x hz₁_Q1)).2
        linarith
    exact ⟨p, q, hadj.symm, hp_right, hq_l, hq_Q1⟩
  · -- Case 2: `z₁ ∈ R₄` — right-to-left sweep along `isLower` keeping `aStar` fixed.
    set rSteps := cfg.rightSweepAux hL hno aStar haStar z₁ hz₁_l
    have hrspec : cfg.RightSweepSpec L_ord aStar z₁ rSteps :=
      cfg.rightSweepAux_spec hL hno aStar haStar (leftLowerCount cfg z₁) z₁ hz₁_l hz₁_R4 le_rfl
    obtain ⟨hlen, hhead, hstep, htrans, hlast⟩ := hrspec
    have hdec : ∀ t₁ t₂ (h₁ : t₁ < rSteps.length) (h₂ : t₂ < rSteps.length), t₁ ≤ t₂ →
        (C.pt rSteps[t₂].z) 0 ≤ (C.pt rSteps[t₁].z) 0 := by
      intro t₁ t₂ h₁ h₂ hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have htr := (htrans (t₁ + d) (by omega)).2
        simp only [Nat.add_assoc] at htr
        exact le_trans htr.le (ih (by omega) (by omega))
    have hp_all_right : ∀ t (ht : t < rSteps.length), rightOfQ2 cfg.L (C.pt rSteps[t].p) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        obtain ⟨hzt, hzt_R4, hadj_t, hord_qt, hord_pt, hlen_t⟩ := hstep t ht
        have haz_lt : dist (C.pt aStar) (C.pt rSteps[t].z) < (19 / 5 : ℝ) * cfg.L :=
          dist_lt_of_inR3_or_inR4 hLpos (Or.inr haStar_R4) (Or.inr hzt_R4)
        have hlen_lt : dist (C.pt rSteps[t].q) (C.pt rSteps[t].p) < (19 / 5 : ℝ) * cfg.L :=
          lt_of_le_of_lt hlen_t haz_lt
        rcases (cfg.cycOrder_lower_upper_iff haStar hzt rSteps[t].p).mp hord_pt with
            hr | ⟨hpl, hpx⟩ | ⟨hpu, hpx⟩
        · exact hr
        · -- `p_t ∈ isLower` with `x(z_t) < x(p_t)`: crosses `q_{u₀-1} p_{u₀-1}`!
          exfalso
          classical
          let S := (Finset.range (t + 1)).filter fun u ↦
            ∃ hu : u < rSteps.length, (C.pt rSteps[u].z) 0 < (C.pt rSteps[t].p) 0
          have hSne : S.Nonempty := ⟨t, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), ht, hpx⟩⟩
          set u₀ := S.min' hSne
          have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hSne
          rw [Finset.mem_filter] at hu₀_mem
          have hu₀_le : u₀ ≤ t := by have := Finset.mem_range.mp hu₀_mem.1; omega
          obtain ⟨hu₀_lt, hzu₀_lt⟩ := hu₀_mem.2
          have hu₀_pos : 0 < u₀ := by
            by_contra h0
            have heq : u₀ = 0 := by omega
            have hstep0 : rSteps[u₀] = rSteps[0] := by congr 1
            have h0z := hhead hlen
            have hmax := cfg.rightmostLower_spec.2 rSteps[t].p hpl
            rw [hstep0, h0z] at hzu₀_lt
            linarith
          have hzu₀_eq : rSteps[u₀].z = rSteps[u₀ - 1].q := by
            have ht1 := htrans (u₀ - 1) (by omega)
            have hstep_eq : rSteps[u₀ - 1 + 1]'(by omega) = rSteps[u₀] := by congr 1; omega
            rw [hstep_eq] at ht1
            exact ht1.1
          have hp_prev : rightOfQ2 cfg.L (C.pt rSteps[u₀ - 1].p) :=
            ih (u₀ - 1) (by omega) (by omega)
          have hadj_prev : (greedyTriangulation P L_ord).Adj
              (C.pt rSteps[u₀].z) (C.pt rSteps[u₀ - 1].p) := by
            rw [hzu₀_eq]; exact (hstep (u₀ - 1) (by omega)).2.2.1
          have hzu₀_l : cfg.isLower rSteps[u₀].z := (hstep u₀ hu₀_lt).1
          have hzt_le_zu₀ : (C.pt rSteps[t].z) 0 ≤ (C.pt rSteps[u₀].z) 0 :=
            hdec u₀ t hu₀_lt ht hu₀_le
          have hord1 : CycOrder rSteps[u₀].z rSteps[t].p rSteps[u₀ - 1].p :=
            cfg.cycOrder_lower_lower_right hp_prev hzu₀_l hpl hzu₀_lt
          have hord2 : CycOrder rSteps[u₀ - 1].p rSteps[t].q rSteps[u₀].z := by
            rcases (cfg.cycOrder_upper_lower_iff haStar hzt rSteps[t].q).mp hord_qt with
                hql | ⟨hqu, _⟩ | ⟨hql, hqx⟩
            · exact (cfg.cycOrder_lower_right_left hzu₀_l hp_prev hql).cycle
            · exact ((cfg.cycOrder_lower_upper_iff hqu hzu₀_l rSteps[u₀ - 1].p).mpr
                (Or.inl hp_prev)).cycle
            · exact (cfg.cycOrder_lower_lower_right hp_prev hql hzu₀_l
                (lt_of_lt_of_le hqx hzt_le_zu₀)).cycle.cycle
          exact not_interleave_of_adj (C := C) hadj_prev hadj_t.symm hord1 hord2
        · exact (hnot_p_upper rSteps[t].z rSteps[t].q rSteps[t].p hzt hadj_t hord_qt hlen_lt
            hpu hpx).elim
    -- Inspect the terminal step `m' = rSteps.length - 1`.
    set m' := rSteps.length - 1
    have hm'_lt : m' < rSteps.length := Nat.sub_lt hlen (by norm_num)
    obtain ⟨hzm, hzm_R4, hadj_m, hord_qm, _, hlen_m⟩ := hstep m' hm'_lt
    have haz_lt : dist (C.pt aStar) (C.pt rSteps[m'].z) < (19 / 5 : ℝ) * cfg.L :=
      dist_lt_of_inR3_or_inR4 hLpos (Or.inr haStar_R4) (Or.inr hzm_R4)
    have hlen_lt : dist (C.pt rSteps[m'].q) (C.pt rSteps[m'].p) < (19 / 5 : ℝ) * cfg.L :=
      lt_of_le_of_lt hlen_m haz_lt
    have hp_m : rightOfQ2 cfg.L (C.pt rSteps[m'].p) := hp_all_right m' hm'_lt
    obtain ⟨hq_l, _, hq_notR1⟩ :=
      hq_lower_not_R1 rSteps[m'].z rSteps[m'].q rSteps[m'].p hzm hadj_m hord_qm hlen_lt hp_m
    have hq_notR4 : ¬ inR4 cfg.L (C.pt rSteps[m'].q) := fun hr4 ↦ hlast hm'_lt ⟨hq_l, hr4⟩
    have hq_Q1 : inQ1 cfg.L (C.pt rSteps[m'].q) := by
      rcases (inQ2_partition hLpos).mp (cfg.isLower_inQ2 hq_l) with hr1 | hq1 | hr4
      · exact (hq_notR1 hr1).elim
      · exact hq1
      · exact (hq_notR4 hr4).elim
    exact ⟨rSteps[m'].p, rSteps[m'].q, hadj_m.symm, hp_m, hq_l, hq_Q1⟩

/-- **Lemma 7 (`lem:right-sweep`)**: For the left-to-right sweep `steps` and a step `k` given by
Lemma 6 with `s_k ∈ Q₁ ∩ (V(A) ∪ V(B))`, letting `m = steps.length - 1`:
(i) if `s_k ∈ V(A)`, then `a_m ∈ R₄`, `b_m ∈ R₁`, and there is an edge `pq ∈ E(T)` with `p`
strictly right of `Q₂` and `q ∈ Q₁ ∩ V(B)`;
(ii) if `s_k ∈ V(B)`, then `a_m ∈ R₁`, `b_m ∈ R₄`, and there is an edge `pq ∈ E(T)` with `p`
strictly right of `Q₂` and `q ∈ Q₁ ∩ V(A)`. -/
theorem right_sweep_of_left_sweep (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord)
    (hR1U : ∃ k : Fin P.card, cfg.isUpper k ∧ inR1 cfg.L (C.pt k))
    {k : ℕ} (hk : k < (cfg.leftSweep hL hno).length)
    (hsk_Q1 : inQ1 cfg.L (C.pt (cfg.leftSweep hL hno)[k].s)) :
    let steps := cfg.leftSweep hL hno
    let m := steps.length - 1
    have hm : m < steps.length := by
      have := (cfg.leftSweep_properties hL hno hR1U).1
      exact Nat.sub_lt this (by norm_num)
    (cfg.isUpper steps[k].s →
      inR4 cfg.L (C.pt steps[m].a) ∧ inR1 cfg.L (C.pt steps[m].b) ∧
      ∃ p q : Fin P.card, (greedyTriangulation P L_ord).Adj (C.pt p) (C.pt q) ∧
        rightOfQ2 cfg.L (C.pt p) ∧ cfg.isLower q ∧ inQ1 cfg.L (C.pt q)) ∧
    (cfg.isLower steps[k].s →
      inR1 cfg.L (C.pt steps[m].a) ∧ inR4 cfg.L (C.pt steps[m].b) ∧
      ∃ p q : Fin P.card, (greedyTriangulation P L_ord).Adj (C.pt p) (C.pt q) ∧
        rightOfQ2 cfg.L (C.pt p) ∧ cfg.isUpper q ∧ inQ1 cfg.L (C.pt q)) := by
  have hLpos := cfg.L_pos'
  set steps := cfg.leftSweep hL hno
  have hspec : cfg.LeftSweepSpec L_ord cfg.leftmostUpper cfg.leftmostLower steps :=
    cfg.leftSweep_spec hL hno
  obtain ⟨hlen, hhead, hstep, htrans, hlast⟩ := hspec
  have hr_all : ∀ t (ht : t < steps.length), leftOfQ2 cfg.L (C.pt steps[t].r) :=
    (cfg.leftSweep_properties hL hno hR1U).2.1
  have htrans_simple : ∀ t (ht : t + 1 < steps.length),
      (steps[t + 1].a = steps[t].s ∧ steps[t + 1].b = steps[t].b ∧
        (C.pt steps[t].a) 0 < (C.pt steps[t + 1].a) 0) ∨
      (steps[t + 1].a = steps[t].a ∧ steps[t + 1].b = steps[t].s ∧
        (C.pt steps[t].b) 0 < (C.pt steps[t + 1].b) 0) := fun t ht ↦ by
    rcases htrans t ht with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have hmono := leftSweep_mono (C := C) htrans_simple
  set m := steps.length - 1
  have hm_lt : m < steps.length := Nat.sub_lt hlen (by norm_num)
  obtain ⟨ham_u, hbm_l, _, _, hord_sm, hlen_m⟩ := hstep m hm_lt
  have hrm_left : leftOfQ2 cfg.L (C.pt steps[m].r) := hr_all m hm_lt
  -- Terminal `s_m` is strictly right of `Q₂`, so `|a_m b_m| > 6L` and `{a_m, b_m}` hits `{R₁, R₄}`.
  have hsm_right : rightOfQ2 cfg.L (C.pt steps[m].s) := by
    rcases cfg.vertex_four_cases steps[m].s with hleft | hlo | hright | hup
    · exfalso
      rcases (cfg.cycOrder_lower_upper_iff ham_u hbm_l steps[m].s).mp hord_sm with
          hr | ⟨hl, _⟩ | ⟨hu, _⟩
      · rw [leftOfQ2_iff] at hleft; rw [rightOfQ2_iff] at hr; linarith
      · rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp (cfg.isLower_abs_x hl)).1]
      · rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp (cfg.isUpper_abs_x hu)).1]
    · exact ((hlast hm_lt).2 hlo).elim
    · exact hright
    · exact ((hlast hm_lt).1 hup).elim
  have habm_gt : 6 * cfg.L < dist (C.pt steps[m].a) (C.pt steps[m].b) :=
    lt_of_lt_of_le (dist_gt_of_leftOfQ2_rightOfQ2 hrm_left hsm_right) hlen_m
  have habm_R1R4 :
      (inR4 cfg.L (C.pt steps[m].a) ∧ inR1 cfg.L (C.pt steps[m].b)) ∨
      (inR1 cfg.L (C.pt steps[m].a) ∧ inR4 cfg.L (C.pt steps[m].b)) := by
    have ham_q2 := cfg.isUpper_inQ2 ham_u
    have hbm_q2 := cfg.isLower_inQ2 hbm_l
    rcases (inQ2_partition hLpos).mp ham_q2 with ha1 | haq1 | ha4 <;>
      rcases (inQ2_partition hLpos).mp hbm_q2 with hb1 | hbq1 | hb4
    · exfalso; have := dist_lt_of_inR1_not_inR4 hLpos ha1 hbm_q2 (fun h ↦ by
        linarith [((inR1_coords hLpos).mp hb1).2.1, ((inR4_coords hLpos).mp h).1]); linarith
    · exfalso; have := dist_lt_of_inR1_not_inR4 hLpos ha1 hbm_q2 (fun h ↦ inR4_not_inQ1 h hbq1)
      linarith
    · exact Or.inr ⟨ha1, hb4⟩
    · exfalso; have := dist_lt_of_inR1_not_inR4 hLpos hb1 ham_q2 (fun h ↦ inR4_not_inQ1 h haq1)
      rw [dist_comm] at habm_gt; linarith
    · exfalso; have := dist_lt_of_inQ1 hLpos haq1 hbq1; linarith
    · exfalso; have := dist_lt_of_inR4_not_inR1 hLpos hb4 ham_q2 (fun h ↦ inR1_not_inQ1 h haq1)
      rw [dist_comm] at habm_gt; linarith
    · exact Or.inl ⟨ha4, hb1⟩
    · exfalso; have := dist_lt_of_inR4_not_inR1 hLpos ha4 hbm_q2 (fun h ↦ inR1_not_inQ1 h hbq1)
      linarith
    · exfalso; have := dist_lt_of_inR4_not_inR1 hLpos ha4 hbm_q2 (fun h ↦ by
        linarith [((inR4_coords hLpos).mp hb4).1, ((inR1_coords hLpos).mp h).2.1]); linarith
  constructor
  · -- Part (i): `s_k ∈ isUpper`.
    intro hsk_u
    have hk1_lt : k + 1 < steps.length := by
      by_contra hge
      have hstep_eq : steps[m] = steps[k] := by congr 1; dsimp [m]; omega
      exact (hlast hm_lt).1 (by rw [hstep_eq]; exact hsk_u)
    have ha_k1 : steps[k + 1].a = steps[k].s := by
      rcases htrans k hk1_lt with ⟨_, h1, _, _⟩ | ⟨hsl, _, _, _⟩
      · exact h1
      · exact (cfg.not_isLower_and_isUpper steps[k].s ⟨hsl, hsk_u⟩).elim
    have ham_notR1 : ¬ inR1 cfg.L (C.pt steps[m].a) := by
      intro hr1
      have h1 := ((inR1_coords hLpos).mp hr1).2.1
      have h2 := (hmono (k + 1) m hk1_lt hm_lt (by omega)).1
      rw [ha_k1] at h2
      have h3 := (abs_le.mp (inQ1_abs_x hsk_Q1)).1
      linarith
    have ⟨ham_R4, hbm_R1⟩ : inR4 cfg.L (C.pt steps[m].a) ∧ inR1 cfg.L (C.pt steps[m].b) := by
      rcases habm_R1R4 with h | ⟨h1, _⟩
      · exact h
      · exact (ham_notR1 h1).elim
    -- Find smallest `j₀` with `a_{j₀} = a_m`.
    classical
    let J := (Finset.range steps.length).filter fun t ↦
      ∃ ht : t < steps.length, steps[t].a = steps[m].a
    have hJne : J.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_lt, rfl⟩⟩
    set j₀ := J.min' hJne
    have hj₀_mem : j₀ ∈ J := Finset.min'_mem J hJne
    rw [Finset.mem_filter] at hj₀_mem
    obtain ⟨hj₀_lt, haj₀_eq⟩ := hj₀_mem.2
    have hj₀_pos : 0 < j₀ := by
      by_contra h0
      have heq : j₀ = 0 := by omega
      have hstep0 : steps[j₀] = steps[0] := by congr 1
      have h0a := (hhead hlen).1
      obtain ⟨k0, hk0u, hk0r1⟩ := hR1U
      have hmin := cfg.leftmostUpper_spec.2 k0 hk0u
      have h1 := ((inR1_coords hLpos).mp hk0r1).2.1
      have h2 := ((inR4_coords hLpos).mp ham_R4).1
      rw [hstep0, h0a] at haj₀_eq
      rw [← haj₀_eq] at h2; linarith
    have hs_prev : steps[j₀ - 1].s = steps[m].a := by
      have hne_prev : steps[j₀ - 1].a ≠ steps[m].a := fun h ↦ by
        have hmem : j₀ - 1 ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, h⟩
        have := Finset.min'_le J (j₀ - 1) hmem; omega
      have ht1 := htrans (j₀ - 1) (by omega)
      have hstep_eq : steps[j₀ - 1 + 1]'(by omega) = steps[j₀] := by congr 1; omega
      rw [hstep_eq] at ht1
      rcases ht1 with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
      · rw [← h1, haj₀_eq]
      · exfalso; exact hne_prev (by rw [← h1, haj₀_eq])
    have hadj_left : (greedyTriangulation P L_ord).Adj
        (C.pt steps[j₀ - 1].r) (C.pt steps[m].a) := by
      rw [← hs_prev]; exact (hstep (j₀ - 1) (by omega)).2.2.1
    exact ⟨ham_R4, hbm_R1,
      cfg.exists_right_edge_to_lower_Q1 hL hno ham_u ham_R4 (hr_all (j₀ - 1) (by omega)) hadj_left⟩
  · -- Part (ii): `s_k ∈ isLower` — reduce to `exists_right_edge_to_lower_Q1` via `reflectYConfig`.
    intro hsk_l
    have hk1_lt : k + 1 < steps.length := by
      by_contra hge
      have hstep_eq : steps[m] = steps[k] := by congr 1; dsimp [m]; omega
      exact (hlast hm_lt).2 (by rw [hstep_eq]; exact hsk_l)
    have hb_k1 : steps[k + 1].b = steps[k].s := by
      rcases htrans k hk1_lt with ⟨hsu, _, _, _⟩ | ⟨_, _, h2, _⟩
      · exact (cfg.not_isLower_and_isUpper steps[k].s ⟨hsk_l, hsu⟩).elim
      · exact h2
    have hbm_notR1 : ¬ inR1 cfg.L (C.pt steps[m].b) := by
      intro hr1
      have h1 := ((inR1_coords hLpos).mp hr1).2.1
      have h2 := (hmono (k + 1) m hk1_lt hm_lt (by omega)).2
      rw [hb_k1] at h2
      have h3 := (abs_le.mp (inQ1_abs_x hsk_Q1)).1
      linarith
    have ⟨ham_R1, hbm_R4⟩ : inR1 cfg.L (C.pt steps[m].a) ∧ inR4 cfg.L (C.pt steps[m].b) := by
      rcases habm_R1R4 with ⟨_, h2⟩ | h
      · exact (hbm_notR1 h2).elim
      · exact h
    classical
    let J := (Finset.range steps.length).filter fun t ↦
      ∃ ht : t < steps.length, steps[t].b = steps[m].b
    have hJne : J.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_lt, rfl⟩⟩
    set j₀ := J.min' hJne
    have hj₀_mem : j₀ ∈ J := Finset.min'_mem J hJne
    rw [Finset.mem_filter] at hj₀_mem
    obtain ⟨hj₀_lt, hbj₀_eq⟩ := hj₀_mem.2
    have hj₀_pos : 0 < j₀ := by
      by_contra h0
      have heq : j₀ = 0 := by omega
      have hstep0 : steps[j₀] = steps[0] := by congr 1
      have h0b := (hhead hlen).2
      obtain ⟨b0, hb0l, hb0x⟩ := cfg.exists_lower_abs_x_le_half
      have hmin := cfg.leftmostLower_spec.2 b0 hb0l
      have h1 := (abs_le.mp hb0x).2
      have h2 := ((inR4_coords hLpos).mp hbm_R4).1
      rw [hstep0, h0b] at hbj₀_eq
      rw [← hbj₀_eq] at h2; linarith
    have hs_prev : steps[j₀ - 1].s = steps[m].b := by
      have hne_prev : steps[j₀ - 1].b ≠ steps[m].b := fun h ↦ by
        have hmem : j₀ - 1 ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, h⟩
        have := Finset.min'_le J (j₀ - 1) hmem; omega
      have ht1 := htrans (j₀ - 1) (by omega)
      have hstep_eq : steps[j₀ - 1 + 1]'(by omega) = steps[j₀] := by congr 1; omega
      rw [hstep_eq] at ht1
      rcases ht1 with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩
      · exfalso; exact hne_prev (by rw [← h2, hbj₀_eq])
      · rw [← h2, hbj₀_eq]
    have hadj_left : (greedyTriangulation P L_ord).Adj
        (C.pt steps[j₀ - 1].r) (C.pt steps[m].b) := by
      rw [← hs_prev]; exact (hstep (j₀ - 1) (by omega)).2.2.1
    -- Transfer via `reflectYConfig`.
    let L' := L_ord.map (Sym2.map reflectY)
    have hL' : IsGreedyOrder (P.image reflectY) L' :=
      isGreedyOrder_map reflectY_injective dist_reflectY hL
    have hno' : ¬ cfg.reflectYConfig.HasBridge L' := by
      rwa [reflectYConfig_hasBridge_iff]
    have haStar' : cfg.reflectYConfig.isUpper (reflectIdx P steps[m].b) :=
      (reflectYConfig_isUpper_iff cfg steps[m].b).mpr hbm_l
    have haStar_R4' : inR4 cfg.reflectYConfig.L (C.mapReflectY.pt (reflectIdx P steps[m].b)) := by
      rw [reflectYConfig_L, reflectIdx_pt, inR4_reflectY]; exact hbm_R4
    have hrLeft' : leftOfQ2 cfg.reflectYConfig.L
        (C.mapReflectY.pt (reflectIdx P steps[j₀ - 1].r)) := by
      rw [reflectYConfig_L, reflectIdx_pt, leftOfQ2_reflectY]; exact hr_all (j₀ - 1) (by omega)
    have hadj_left' : (greedyTriangulation (P.image reflectY) L').Adj
        (C.mapReflectY.pt (reflectIdx P steps[j₀ - 1].r))
        (C.mapReflectY.pt (reflectIdx P steps[m].b)) := by
      rw [reflectIdx_pt, reflectIdx_pt,
        greedyTriangulation_adj_map reflectY_injective segmentsCross_reflectY]
      exact hadj_left
    obtain ⟨p', q', hadj', hp'_right, hq'_l, hq'_Q1⟩ :=
      cfg.reflectYConfig.exists_right_edge_to_lower_Q1 hL' hno'
        haStar' haStar_R4' hrLeft' hadj_left'
    obtain ⟨p, rfl⟩ := (reflectIdx_bijective P).2 p'
    obtain ⟨q, rfl⟩ := (reflectIdx_bijective P).2 q'
    rw [reflectIdx_pt, reflectIdx_pt,
      greedyTriangulation_adj_map reflectY_injective segmentsCross_reflectY] at hadj'
    rw [reflectYConfig_L, reflectIdx_pt, rightOfQ2_reflectY] at hp'_right
    rw [reflectYConfig_isLower_iff] at hq'_l
    rw [reflectYConfig_L, reflectIdx_pt, inQ1_reflectY] at hq'_Q1
    exact ⟨ham_R1, hbm_R4, p, q, hadj', hp'_right, hq'_l, hq'_Q1⟩

/-! ### Lemma 8 (`lem:bridge-exists`) -/

/-- When `R₁ ∩ V(A) ≠ ∅`, a bridge must exist inside `Q₂`. -/
private theorem exists_bridge_of_R1_upper (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hR1U : ∃ k : Fin P.card, cfg.isUpper k ∧ inR1 cfg.L (C.pt k)) :
    cfg.HasBridge L_ord := by
  by_contra hno
  have hLpos := cfg.L_pos'
  obtain ⟨_, hr_all, k, hk_lt, hsk_Q1, hsk_chain⟩ := cfg.leftSweep_properties hL hno hR1U
  have hright := cfg.right_sweep_of_left_sweep hL hno hR1U hk_lt hsk_Q1
  obtain ⟨_, _, hstep, _, _⟩ := cfg.leftSweep_spec hL hno
  -- Extract `x ∈ Q₁ ∩ V(A)`, `y ∈ Q₁ ∩ V(B)`, and the two exterior edges incident to `x` and `y`.
  have hex_pair : ∃ (x y l r : Fin P.card),
      cfg.isUpper x ∧ inQ1 cfg.L (C.pt x) ∧
      cfg.isLower y ∧ inQ1 cfg.L (C.pt y) ∧
      leftOfQ2 cfg.L (C.pt l) ∧ rightOfQ2 cfg.L (C.pt r) ∧
      (((greedyTriangulation P L_ord).Adj (C.pt l) (C.pt x) ∧
          (greedyTriangulation P L_ord).Adj (C.pt r) (C.pt y)) ∨
        ((greedyTriangulation P L_ord).Adj (C.pt l) (C.pt y) ∧
          (greedyTriangulation P L_ord).Adj (C.pt r) (C.pt x))) := by
    rcases hsk_chain with hsk_u | hsk_l
    · obtain ⟨_, _, r, y, hadj_ry, hr_right, hy_l, hy_Q1⟩ := hright.1 hsk_u
      exact ⟨(cfg.leftSweep hL hno)[k].s, y, (cfg.leftSweep hL hno)[k].r, r,
        hsk_u, hsk_Q1, hy_l, hy_Q1, hr_all k hk_lt, hr_right,
        Or.inl ⟨(hstep k hk_lt).2.2.1, hadj_ry⟩⟩
    · obtain ⟨_, _, r, x, hadj_rx, hr_right, hx_u, hx_Q1⟩ := hright.2 hsk_l
      exact ⟨x, (cfg.leftSweep hL hno)[k].s, (cfg.leftSweep hL hno)[k].r, r,
        hx_u, hx_Q1, hsk_l, hsk_Q1, hr_all k hk_lt, hr_right,
        Or.inr ⟨(hstep k hk_lt).2.2.1, hadj_rx⟩⟩
  obtain ⟨x, y, l, r, hx_u, hx_Q1, hy_l, hy_Q1, hl_left, hr_right, hedges⟩ := hex_pair
  have hxy_lt : dist (C.pt x) (C.pt y) < (11 / 5 : ℝ) * cfg.L := dist_lt_of_inQ1 hLpos hx_Q1 hy_Q1
  obtain ⟨p, q, hadj_pq, hord_p, hord_q, hlen_pq⟩ := cfg.exists_oriented_blocker hL hno hx_u hy_l
  -- Rule out any endpoint outside `Q₂`: crossing point `c ∈ Q₁` already gives length `> 11/5 L`.
  have hnot_outside : ¬ (leftOfQ2 cfg.L (C.pt p) ∨ rightOfQ2 cfg.L (C.pt p)) ∧
      ¬ (leftOfQ2 cfg.L (C.pt q) ∨ rightOfQ2 cfg.L (C.pt q)) := by
    have hxy_ne : x ≠ y := hord_p.ne_ik
    have hpq_ne : p ≠ q := fun h ↦ greedyTriangulation_adj_ne hadj_pq (congrArg C.pt h)
    have hne_pair : s(x, y) ≠ s(p, q) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hord_p.ne_ij rfl
      · exact hord_p.ne_jk rfl
    have hcross := (C.segmentsCross_iff_interleave hxy_ne hpq_ne hne_pair).mpr
      (Or.inl ⟨hord_p, hord_q⟩)
    obtain ⟨c, hc_xy, hc_pq⟩ := (segmentsCross_iff _ _ _ _).mp hcross
    rw [openSegment_eq_image_lineMap] at hc_xy hc_pq
    rcases hc_xy with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases hc_pq with ⟨t, ⟨ht0, ht1⟩, hceq⟩
    set c := AffineMap.lineMap (C.pt x) (C.pt y) s
    have hc_Q1 : inQ1 cfg.L c := by
      have h0 : c 0 = (1 - s) * (C.pt x) 0 + s * (C.pt y) 0 := by
        simp [c, AffineMap.lineMap_apply_module]
      have h1 : c 1 = (1 - s) * (C.pt x) 1 + s * (C.pt y) 1 := by
        simp [c, AffineMap.lineMap_apply_module]
      have hx0 := abs_le.mp (inQ1_abs_x hx_Q1); have hy0 := abs_le.mp (inQ1_abs_x hy_Q1)
      have hx1 := abs_le.mp (inQ1_abs_y hx_Q1); have hy1 := abs_le.mp (inQ1_abs_y hy_Q1)
      exact (inQ1_iff _ _).mpr ⟨abs_le.mpr ⟨by rw [h0]; nlinarith, by rw [h0]; nlinarith⟩,
        abs_le.mpr ⟨by rw [h1]; nlinarith, by rw [h1]; nlinarith⟩⟩
    have hpc_lt : dist (C.pt p) c < dist (C.pt p) (C.pt q) := by
      have hsub : c - C.pt p = t • (C.pt q - C.pt p) := by
        rw [← hceq, AffineMap.lineMap_apply_module]; module
      have hdp : dist (C.pt p) c = t * dist (C.pt p) (C.pt q) := by
        rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          dist_comm, dist_eq_norm]
      have hd_pos : 0 < dist (C.pt p) (C.pt q) := dist_pos.mpr (greedyTriangulation_adj_ne hadj_pq)
      rw [hdp]; nlinarith
    have hcq_lt : dist c (C.pt q) < dist (C.pt p) (C.pt q) := by
      have hsub : C.pt q - c = (1 - t) • (C.pt q - C.pt p) := by
        rw [← hceq, AffineMap.lineMap_apply_module]; module
      have hdq : dist c (C.pt q) = (1 - t) * dist (C.pt p) (C.pt q) := by
        rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 1 - t), dist_comm, dist_eq_norm]
      have hd_pos : 0 < dist (C.pt p) (C.pt q) := dist_pos.mpr (greedyTriangulation_adj_ne hadj_pq)
      rw [hdq]; nlinarith
    exact ⟨fun hp_out ↦ by
        have := dist_gt_of_inQ1_outsideQ2 hc_Q1 hp_out
        rw [dist_comm] at hpc_lt; linarith,
      fun hq_out ↦ by
        have := dist_gt_of_inQ1_outsideQ2 hc_Q1 hq_out; linarith⟩
  -- Hence both `p` and `q` lie on `isUpper ∪ isLower`, and on the SAME chain (else bridge).
  rcases (cfg.cycOrder_upper_lower_iff hx_u hy_l p).mp hord_p with hp_l | ⟨hp_u, hpx⟩ | ⟨hp_lo, hpx⟩
  · exact hnot_outside.1 (Or.inl hp_l)
  · rcases (cfg.cycOrder_lower_upper_iff hx_u hy_l q).mp hord_q with hq_r | ⟨hq_lo, _⟩ | ⟨hq_u, hqx⟩
    · exact hnot_outside.2 (Or.inr hq_r)
    · exact hno ((cfg.hasBridge_iff L_ord).mpr ⟨p, q, hp_u, hq_lo, hadj_pq⟩)
    · -- `p, q ∈ isUpper` with `x(p) < x(x) < x(q)`: crosses the exterior edge incident to `x`!
      rcases hedges with ⟨hadj_lx, _⟩ | ⟨_, hadj_rx⟩
      · have h1 : CycOrder x p l := cfg.cycOrder_upper_upper_left hl_left hp_u hx_u hpx
        have h2 : CycOrder l q x :=
          (cfg.cycOrder_upper_upper_left hl_left hx_u hq_u hqx).cycle.cycle
        exact not_interleave_of_adj (C := C) hadj_lx.symm hadj_pq h1 h2
      · have h1 : CycOrder r q x := cfg.cycOrder_right_upper_upper hr_right hx_u hq_u hqx
        have h2 : CycOrder x p r := (cfg.cycOrder_right_upper_upper hr_right hp_u hx_u hpx).cycle
        exact not_interleave_of_adj (C := C) hadj_rx hadj_pq.symm h1 h2
  · rcases (cfg.cycOrder_lower_upper_iff hx_u hy_l q).mp hord_q with hq_r | ⟨hq_lo, hqx⟩ | ⟨hq_u, _⟩
    · exact hnot_outside.2 (Or.inr hq_r)
    · -- `p, q ∈ isLower` with `x(p) < x(y) < x(q)`: crosses the exterior edge incident to `y`!
      rcases hedges with ⟨_, hadj_ry⟩ | ⟨hadj_ly, _⟩
      · have h1 : CycOrder y q r := cfg.cycOrder_lower_lower_right hr_right hy_l hq_lo hqx
        have h2 : CycOrder r p y :=
          (cfg.cycOrder_lower_lower_right hr_right hp_lo hy_l hpx).cycle.cycle
        exact not_interleave_of_adj (C := C) hadj_ry.symm hadj_pq.symm h1 h2
      · have h1 : CycOrder l p y := cfg.cycOrder_left_lower_lower hl_left hp_lo hy_l hpx
        have h2 : CycOrder y q l := (cfg.cycOrder_left_lower_lower hl_left hy_l hq_lo hqx).cycle
        exact not_interleave_of_adj (C := C) hadj_ly hadj_pq h1 h2
    · exact hno ((cfg.hasBridge_iff L_ord).mpr ⟨q, p, hq_u, hp_lo, hadj_pq.symm⟩)

/-- **Lemma 8 (`lem:bridge-exists`)**: Under the local-chains configuration of Lemma 3, the greedy
triangulation `T` contains a bridge inside `Q₂`. -/
theorem exists_bridge (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord) :
    cfg.HasBridge L_ord := by
  by_contra hno
  obtain ⟨k, hk_R1⟩ := cfg.exists_mem_R1_of_no_bridge hL hno
  rcases cfg.mem_Q2_isLower_or_isUpper k (inQ2_abs_x (inR1_inQ2 hk_R1)) with hk_l | hk_u
  · -- `R₁ ∩ V(Lower) ≠ ∅`: reflect vertically so `R₁ ∩ V(Upper') ≠ ∅`!
    let L' := L_ord.map (Sym2.map reflectY)
    have hL' : IsGreedyOrder (P.image reflectY) L' :=
      isGreedyOrder_map reflectY_injective dist_reflectY hL
    have hR1U' : ∃ k', cfg.reflectYConfig.isUpper k' ∧
        inR1 cfg.reflectYConfig.L (C.mapReflectY.pt k') :=
      ⟨reflectIdx P k, (reflectYConfig_isUpper_iff cfg k).mpr hk_l, by
        rw [reflectYConfig_L, reflectIdx_pt, inR1_reflectY]; exact hk_R1⟩
    have hbr' := cfg.reflectYConfig.exists_bridge_of_R1_upper hL' hR1U'
    exact hno ((reflectYConfig_hasBridge_iff cfg L_ord).mp hbr')
  · exact hno (cfg.exists_bridge_of_R1_upper hL ⟨k, hk_u, hk_R1⟩)

end LocalChainsConfig

end Papers.arxiv_2608_09854
