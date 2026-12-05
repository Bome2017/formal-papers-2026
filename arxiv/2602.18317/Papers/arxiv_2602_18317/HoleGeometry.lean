module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.CyclicArcs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Hole Geometry: Cones, Attachment, and Strata (`arXiv:2602.18317`)

Formalizes Claims 2–8 of Section 3 (`main.tex:565-701`) governing the BFS layering from a shortest
long hole `H` in `G_1`/`G_2`:

* **Claim 2 (`clm:attach-to-hole`, `main.tex:565-575`)**: `claim_attach_to_hole`.
* **Claim 3 (`clm:bounded_cones_length-pre`, `main.tex:616-654`)**:
  `claim_bounded_cones_length_pre`.
* **Claim 4 (`clm:bounded_cones_length`, `main.tex:655-664`)**: `claim_bounded_cones_length`.
* **Claim 5 (`cor:small_cone`, `main.tex:668-670`)**: `claim_small_cone`.
* **Claim 6 (`cor:small-cone-edge`, `main.tex:672-675`)**: `claim_small_cone_edge`.
* **Claim 7 (`clm:disjoint-Dab`, `main.tex:685-687`)**: `claim_disjoint_strata`.
* **Claim 8 (`clm:two-strata-disconnecting`, `main.tex:691-701`)**:
  `claim_two_strata_disconnecting`.

## Main results

* `Papers.arxiv_2602_18317.claim_attach_to_hole`: attachment trichotomy onto a shortest long hole.
* `Papers.arxiv_2602_18317.claim_bounded_cones_length_pre`,
  `claim_bounded_cones_length`: cone-diameter bounds along `H`.
* `Papers.arxiv_2602_18317.claim_small_cone`, `claim_small_cone_edge`: single-vertex and
  edge cone span bounds.
* `Papers.arxiv_2602_18317.claim_disjoint_strata`, `claim_two_strata_disconnecting`: disjointness
  and separation properties of strata unions `D_{a,b}`.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph

section HoleClaims

variable {V : Type*}

/-- **Claim 2 (`clm:attach-to-hole`, `main.tex:565-575`)**: Let `H` be a shortest hole of length
at least `t` (`t ≥ 4`) in `G`. Every vertex `v ∉ H` either has all its neighbors in `H` contained
in a 3-vertex subpath of `H`, or has a neighbor in every `(t - 1)`-vertex subpath of `H`. -/
theorem claim_attach_to_hole {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) {v : V} (hv : v ∉ H) :
    (∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3) ∨
    (∀ a : ℕ, ∃ r < t - 1, ∃ h : (a + r) % H.length < H.length,
      G.Adj v (H[(a + r) % H.length]'h)) := by
  classical
  obtain ⟨hHhole, hHmin⟩ := isShortestLongHole_iff.mp hH
  obtain ⟨hHcyc, hHge⟩ := isHoleList_iff.mp hHhole
  obtain ⟨hHnd, hH3, hHadj⟩ := isInducedCycleList_iff.mp hHcyc
  set m := H.length
  have hm_ge : t ≤ m := le_trans (le_max_left t 4) hHge
  have hm_pos : 0 < m := by omega
  by_cases hall : ∀ a : ℕ, ∃ r < t - 1, ∃ h : (a + r) % m < m, G.Adj v (H[(a + r) % m]'h)
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨a₀, ha₀⟩ := hall
    let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
      G.Adj v (H[(a₀ + k.val) % m]'(Nat.mod_lt _ hm_pos))
    by_cases hSne : S.Nonempty
    · obtain ⟨k_min, hkmin_mem, hkmin⟩ := Finset.exists_min_image S (fun k : Fin m ↦ k.val) hSne
      obtain ⟨k_max, hkmax_mem, hkmax⟩ := Finset.exists_max_image S (fun k : Fin m ↦ k.val) hSne
      have hkmin_adj : G.Adj v (H[(a₀ + k_min.val) % m]'(Nat.mod_lt _ hm_pos)) :=
        (Finset.mem_filter.mp hkmin_mem).2
      have hkmax_adj : G.Adj v (H[(a₀ + k_max.val) % m]'(Nat.mod_lt _ hm_pos)) :=
        (Finset.mem_filter.mp hkmax_mem).2
      have hkmin_ge : t - 1 ≤ k_min.val := by
        by_contra hlt
        exact ha₀ k_min.val (by omega) (Nat.mod_lt _ hm_pos) hkmin_adj
      have hkmin_le_max : k_min.val ≤ k_max.val := hkmax k_min hkmin_mem
      have hspan_le : k_max.val - k_min.val ≤ 2 := by
        by_contra hgt
        set lenArc := m - (k_max.val - k_min.val) + 1
        have hlenArc_ge : t + 1 ≤ lenArc := by omega
        have hlenArc_lt : lenArc < m := by omega
        let arc : List V := (List.range lenArc).map fun r ↦
          H[(a₀ + k_max.val + r) % m]'(Nat.mod_lt _ hm_pos)
        let L : List V := v :: arc
        have harc_len : arc.length = lenArc := by simp [arc]
        have hL_len : L.length = lenArc + 1 := by simp [L, harc_len]
        have harc_get : ∀ (r : ℕ) (hr : r < lenArc),
            arc[r]'(by omega) = H[(a₀ + k_max.val + r) % m]'(Nat.mod_lt _ hm_pos) := by
          intro r hr; simp [arc]
        have hL_nd : L.Nodup := by
          refine List.nodup_cons.mpr ⟨?_, ?_⟩
          · intro hm
            simp only [arc, List.mem_map] at hm
            obtain ⟨r, _, heq⟩ := hm
            exact hv (heq ▸ List.getElem_mem _)
          · rw [List.nodup_iff_injective_getElem]
            intro i j hij
            dsimp only at hij
            rw [harc_get i.val (by omega), harc_get j.val (by omega)] at hij
            have hidx := (List.Nodup.getElem_inj_iff hHnd).mp hij
            have h1 := cyclicFwd_add_right hm_pos (a₀ + k_max.val) (r := i.val) (by omega)
            have h2 := cyclicFwd_add_right hm_pos (a₀ + k_max.val) (r := j.val) (by omega)
            rw [← cyclicFwd_mod, hidx, cyclicFwd_mod] at h1
            exact Fin.ext (h1.symm.trans h2)
        have hv_arc_adj : ∀ (r : ℕ) (hr : r < lenArc),
            G.Adj v (arc[r]'(by omega)) ↔ r = 0 ∨ r = lenArc - 1 := by
          intro r hr
          rw [harc_get r hr]
          constructor
          · intro hadj
            set k := (k_max.val + r) % m
            have hk_lt : k < m := Nat.mod_lt _ hm_pos
            have hmod_eq : (a₀ + k_max.val + r) % m = (a₀ + k) % m := by
              calc (a₀ + k_max.val + r) % m
                  = (a₀ + (k_max.val + r)) % m := by rw [add_assoc]
                _ = (a₀ % m + (k_max.val + r) % m) % m := Nat.add_mod _ _ _
                _ = (a₀ % m + (k_max.val + r) % m % m) % m := by rw [Nat.mod_mod]
                _ = (a₀ + k) % m := (Nat.add_mod _ _ _).symm
            have hadj' : G.Adj v (H[(a₀ + k) % m]'(Nat.mod_lt _ hm_pos)) := by
              simpa [hmod_eq] using hadj
            have hkS : ⟨k, hk_lt⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj'⟩
            have hlo : k_min.val ≤ k := hkmin ⟨k, hk_lt⟩ hkS
            have hhi : k ≤ k_max.val := hkmax ⟨k, hk_lt⟩ hkS
            by_cases hwrap : k_max.val + r < m
            · have hk_eq : k = k_max.val + r := Nat.mod_eq_of_lt hwrap
              left; omega
            · have hk_eq : k = k_max.val + r - m := by
                have h2 : k_max.val + r = m + (k_max.val + r - m) := by omega
                calc k = (m + (k_max.val + r - m)) % m := congrArg (· % m) h2
                  _ = (k_max.val + r - m) % m := Nat.add_mod_left _ _
                  _ = k_max.val + r - m := Nat.mod_eq_of_lt (by omega)
              right; omega
          · rintro (rfl | rfl)
            · simpa using hkmax_adj
            · have hmod_eq : (a₀ + k_max.val + (lenArc - 1)) % m = (a₀ + k_min.val) % m := by
                have h1 : a₀ + k_max.val + (lenArc - 1) = a₀ + k_min.val + m := by omega
                rw [h1, Nat.add_mod_right]
              simpa [hmod_eq] using hkmin_adj
        have hL_adj : ∀ i j : Fin L.length,
            G.Adj L[i] L[j] ↔ (cycleGraph L.length).Adj i j := by
          intro i j
          rw [cycleGraph_adj_iff_cyclicDist (by omega), cyclicDist_of_lt i.isLt j.isLt]
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => simp
            | succ j' =>
              have hj' : j'.val < lenArc := by omega
              change G.Adj v (arc[j'.val]'(by omega)) ↔ _
              rw [hv_arc_adj j'.val hj']
              simp only [Fin.val_zero, Fin.val_succ, hL_len]
              split_ifs <;> omega
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              have hi' : i'.val < lenArc := by omega
              change G.Adj (arc[i'.val]'(by omega)) v ↔ _
              rw [G.adj_comm, hv_arc_adj i'.val hi']
              simp only [Fin.val_zero, Fin.val_succ, hL_len]
              split_ifs <;> omega
            | succ j' =>
              have hi' : i'.val < lenArc := by omega
              have hj' : j'.val < lenArc := by omega
              change G.Adj (arc[i'.val]'(by omega)) (arc[j'.val]'(by omega)) ↔ _
              rw [harc_get i'.val hi', harc_get j'.val hj']
              have hha := hHadj ⟨(a₀ + k_max.val + i'.val) % m, Nat.mod_lt _ hm_pos⟩
                ⟨(a₀ + k_max.val + j'.val) % m, Nat.mod_lt _ hm_pos⟩
              simp only [Fin.getElem_fin] at hha
              rw [hha, cycleGraph_adj_iff_cyclicDist (by omega), cyclicDist_mod,
                cyclicDist_add_left, cyclicDist_of_lt (by omega) (by omega)]
              simp only [Fin.val_succ, hL_len]
              split_ifs <;> omega
        have hL_hole : IsHoleList G t L := by
          rw [isHoleList_iff, isInducedCycleList_iff]
          exact ⟨⟨hL_nd, by omega, hL_adj⟩, by omega⟩
        have hle := hHmin L hL_hole
        omega
      refine ⟨(a₀ + k_min.val) % m, Nat.mod_lt _ hm_pos, fun i hi ↦ ?_⟩
      set k := cyclicFwd m a₀ i.val
      have hk_lt : k < m := cyclicFwd_lt hm_pos a₀ i.val
      have heq_idx : (a₀ + k) % m = i.val := by
        rw [add_cyclicFwd_mod hm_pos, Nat.mod_eq_of_lt i.isLt]
      have hadj' : G.Adj v (H[(a₀ + k) % m]'(Nat.mod_lt _ hm_pos)) := by
        simpa [heq_idx] using hi
      have hkS : ⟨k, hk_lt⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj'⟩
      have hlo : k_min.val ≤ k := hkmin ⟨k, hk_lt⟩ hkS
      have hhi : k ≤ k_max.val := hkmax ⟨k, hk_lt⟩ hkS
      have hstep : ((a₀ + k_min.val) % m + (k - k_min.val)) % m = i.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : a₀ + k_min.val + (k - k_min.val) = a₀ + k := by omega
        rw [this, heq_idx]
      have hfwd := cyclicFwd_add_right hm_pos ((a₀ + k_min.val) % m) (r := k - k_min.val) (by omega)
      rw [← cyclicFwd_mod, hstep, Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos)] at hfwd
      have hfwd' : cyclicFwd m ((a₀ + k_min.val) % m) i.val = k - k_min.val := by
        simpa [← cyclicFwd_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos),
          Nat.mod_eq_of_lt i.isLt] using hfwd
      change cyclicFwd m ((a₀ + k_min.val) % m) i.val < 3
      omega
    · refine ⟨0, hm_pos, fun i hi ↦ ?_⟩
      exfalso
      set k := cyclicFwd m a₀ i.val
      have hk_lt : k < m := cyclicFwd_lt hm_pos a₀ i.val
      have heq_idx : (a₀ + k) % m = i.val := by
        rw [add_cyclicFwd_mod hm_pos, Nat.mod_eq_of_lt i.isLt]
      have hkS : ⟨k, hk_lt⟩ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [heq_idx] using hi⟩
      exact hSne ⟨⟨k, hk_lt⟩, hkS⟩

private lemma claim_bounded_cones_core {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {S : Set V} (hS_notH : ∀ v ∈ S, v ∉ H) {r : ℕ} (hr_pos : 1 ≤ r)
    (a₁ b₁ : Fin H.length) (a₂ b₂ : ↥S)
    (ha_adj : G.Adj H[a₁] a₂.1) (hb_adj : G.Adj H[b₁] b₂.1)
    (hSnadj : ∀ v ∈ S, v ≠ a₂.1 → v ≠ b₂.1 → ∀ u ∈ H, ¬ G.Adj u v)
    (hed_ab : (G.induce S).edist a₂ b₂ = r)
    (hdB3 : 3 ≤ cyclicFwd H.length a₁.val b₁.val)
    (hdBle : cyclicFwd H.length a₁.val b₁.val ≤ cyclicFwd H.length b₁.val a₁.val) :
    cyclicFwd H.length a₁.val b₁.val ≤ r + 2 := by
  classical
  let m := H.length
  obtain ⟨hHhole, hHmin⟩ := isShortestLongHole_iff.mp hH
  obtain ⟨hHcyc, _⟩ := isHoleList_iff.mp hHhole
  obtain ⟨hHnd, _, hHadj⟩ := isInducedCycleList_iff.mp hHcyc
  have hm_pos : 0 < m := by omega
  set dB := cyclicFwd m a₁.val b₁.val
  set dA := cyclicFwd m b₁.val a₁.val
  have hab_ne : a₁.val ≠ b₁.val := by
    intro heq
    have : dB = 0 := by dsimp only [dB]; rw [heq, cyclicFwd_self]
    omega
  have hdAB : dB + dA = m := cyclicFwd_add_symm hm_pos (by
    rw [Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt b₁.isLt]; exact hab_ne)
  have hdA_ge : t + 5 ≤ dA := by omega
  obtain ⟨pR, hpR_len⟩ := (G.induce S).exists_walk_of_edist_eq_coe hed_ab
  set R : List V := pR.support.map Subtype.val
  have hR_len : R.length = r + 1 := by simp [R, Walk.length_support, hpR_len]
  have hR_memS : ∀ (i : ℕ) (hi : i < r + 1), R[i]'(by omega) ∈ S := fun i hi ↦ by
    simp only [R, List.getElem_map]
    exact (pR.support[i]'(by rw [Walk.length_support, hpR_len]; omega)).2
  have hR_ed : ∀ (i : ℕ) (hi : i < r + 1),
      (G.induce S).edist a₂ ⟨R[i]'(by omega), hR_memS i hi⟩ = i := by
    have haux : ∀ {u v : ↥S} {len : ℕ} (q : (G.induce S).Walk u v),
        (G.induce S).edist u v = len → q.length = len →
        ∀ (i : ℕ) (hi : i < q.support.length),
          (G.induce S).edist u (q.support[i]'hi) = i ∧
          (G.induce S).edist (q.support[i]'hi) v = ((len - i : ℕ) : ℕ∞) := by
      intro u v len q
      induction q generalizing len with
      | @nil z =>
        intro hed hlen i hi
        simp only [Walk.length_nil] at hlen
        simp only [Walk.support_nil, List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨by simp, by simp [← hlen]⟩
      | @cons u₁ u₂ v₁ h12 q' ih =>
        intro hed hlen i hi
        simp only [Walk.length_cons] at hlen
        cases i with
        | zero =>
          simp only [Walk.support_cons, List.getElem_cons_zero, Nat.sub_zero]
          exact ⟨by simp, hed⟩
        | succ i' =>
          have h2v_le : (G.induce S).edist u₂ v₁ ≤ q'.length := SimpleGraph.edist_le q'
          have h2v_ge : (q'.length : ℕ∞) ≤ (G.induce S).edist u₂ v₁ := by
            have htri := SimpleGraph.edist_triangle (G := G.induce S)
              (u := u₁) (v := u₂) (w := v₁)
            rw [hed, SimpleGraph.edist_eq_one_iff_adj.mpr h12] at htri
            cases hed2 : (G.induce S).edist u₂ v₁ with
            | top => exact le_top
            | coe s =>
              rw [hed2] at htri
              have h1 : (len : ℕ∞) ≤ ((1 + s : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using htri
              have := ENat.natCast_le_natCast.mp h1
              exact ENat.natCast_le_natCast.mpr (by omega)
          have h2v_eq : (G.induce S).edist u₂ v₁ = q'.length := le_antisymm h2v_le h2v_ge
          have hi' : i' < q'.support.length := by
            simp only [Walk.support_cons, List.length_cons] at hi; omega
          obtain ⟨h1, h2⟩ := ih (len := q'.length) h2v_eq rfl i' hi'
          have hsub_eq : q'.length - i' = len - (i' + 1) := by omega
          rw [hsub_eq] at h2
          simp only [Walk.support_cons, List.getElem_cons_succ]
          refine ⟨le_antisymm ?_ ?_, h2⟩
          · calc
              (G.induce S).edist u₁ (q'.support[i']'hi')
                ≤ (G.induce S).edist u₁ u₂ + (G.induce S).edist u₂ (q'.support[i']'hi') :=
                  SimpleGraph.edist_triangle
              _ = 1 + (i' : ℕ∞) := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr h12, h1]
              _ = ((i' + 1 : ℕ) : ℕ∞) := by push_cast; ring
          · have htri := SimpleGraph.edist_triangle (G := G.induce S)
              (u := u₁) (v := q'.support[i']'hi') (w := v₁)
            rw [hed, h2] at htri
            cases hxi : (G.induce S).edist u₁ (q'.support[i']'hi') with
            | top => exact le_top
            | coe s =>
              rw [hxi] at htri
              have hs : (len : ℕ∞) ≤ ((s + (len - (i' + 1)) : ℕ) : ℕ∞) := by
                simpa [Nat.cast_add] using htri
              have hlen_sup := q'.length_support
              have := ENat.natCast_le_natCast.mp hs
              exact ENat.natCast_le_natCast.mpr (by omega)
    intro i hi
    have hi' : i < pR.support.length := by rw [Walk.length_support, hpR_len]; exact hi
    have h := (haux pR hed_ab hpR_len i hi').1
    have hsub : (⟨R[i]'(by omega), hR_memS i hi⟩ : ↥S) = pR.support[i]'hi' := by
      apply Subtype.ext; simp [R]
    rwa [hsub]
  have hR_0 : R[0]'(by omega) = a₂.1 := by
    have h := hR_ed 0 (by omega)
    rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at h
    exact (congrArg Subtype.val h).symm
  have hR_r : R[r]'(by omega) = b₂.1 := by
    have h1 : (pR.getVert r).1 = R[r]'(by omega) := by
      simp only [R, List.getElem_map]
      exact congrArg Subtype.val (Walk.getVert_eq_support_getElem pR (by omega))
    rw [← h1, ← hpR_len, Walk.getVert_length]
  have hR_chain : ∀ (i : ℕ) (hi : i + 1 < r + 1),
      G.Adj (R[i]'(by omega)) (R[i + 1]'(by omega)) := by
    intro i hi
    have h1 := Walk.adj_getVert_succ pR (i := i) (by omega)
    have hgv : ∀ (j : ℕ) (hj : j < r + 1), (pR.getVert j).1 = R[j]'(by omega) := fun j hj ↦ by
      simp only [R, List.getElem_map]
      exact congrArg Subtype.val (Walk.getVert_eq_support_getElem pR (by omega))
    rw [← hgv i (by omega), ← hgv (i + 1) hi]
    exact h1
  have hR_nd : R.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have h1 := hR_ed i.val (by omega)
    have h2 := hR_ed j.val (by omega)
    have hsub : (⟨R[i.val]'(by omega), hR_memS i.val (by omega)⟩ : ↥S) =
        ⟨R[j.val]'(by omega), hR_memS j.val (by omega)⟩ := Subtype.ext hij
    rw [hsub] at h1
    exact Fin.ext (ENat.natCast_inj.mp (h1.symm.trans h2))
  have hR_ind : ∀ (i j : Fin (r + 1)),
      G.Adj (R[i.val]'(by omega)) (R[j.val]'(by omega)) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    intro i j
    constructor
    · intro hadj
      have hadjS : (G.induce S).Adj ⟨R[i.val]'(by omega), hR_memS i.val i.isLt⟩
          ⟨R[j.val]'(by omega), hR_memS j.val j.isLt⟩ := hadj
      have h1 : (j.val : ℕ∞) ≤ (i.val : ℕ∞) + 1 := by
        rw [← hR_ed i.val i.isLt, ← hR_ed j.val j.isLt]
        calc
          _ ≤ _ + (G.induce S).edist ⟨R[i.val]'(by omega), hR_memS i.val i.isLt⟩
                ⟨R[j.val]'(by omega), hR_memS j.val j.isLt⟩ := SimpleGraph.edist_triangle
          _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadjS]
      have h2 : (i.val : ℕ∞) ≤ (j.val : ℕ∞) + 1 := by
        rw [← hR_ed i.val i.isLt, ← hR_ed j.val j.isLt]
        calc
          _ ≤ _ + (G.induce S).edist ⟨R[j.val]'(by omega), hR_memS j.val j.isLt⟩
                ⟨R[i.val]'(by omega), hR_memS i.val i.isLt⟩ := SimpleGraph.edist_triangle
          _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadjS.symm]
      have h1' : j.val ≤ i.val + 1 := ENat.natCast_le_natCast.mp (by simpa using h1)
      have h2' : i.val ≤ j.val + 1 := ENat.natCast_le_natCast.mp (by simpa using h2)
      have hne : i.val ≠ j.val := fun heq ↦ G.loopless.irrefl _ (by
        have : i = j := Fin.ext heq; subst this; exact hadj)
      omega
    · rintro (h | h)
      · have hEq : R[j.val]'(by omega) = R[i.val + 1]'(by omega) := by congr 1; exact h.symm
        rw [hEq]; exact hR_chain i.val (by omega)
      · have hEq : R[i.val]'(by omega) = R[j.val + 1]'(by omega) := by congr 1; exact h.symm
        rw [hEq]; exact (hR_chain j.val (by omega)).symm
  have hb₂_arc : ∀ (j : ℕ), j ≤ dA →
      G.Adj b₂.1 (H[(b₁.val + j) % m]'(Nat.mod_lt _ hm_pos)) → j ≤ 2 := by
    intro j hj hadj
    obtain ⟨c, hc, hcat⟩ := hattach b₂.1 (hS_notH b₂.1 b₂.2)
    have h0 := hcat b₁ hb_adj.symm
    have hj' := hcat ⟨(b₁.val + j) % m, Nat.mod_lt _ hm_pos⟩ hadj
    have hcd : cyclicDist m b₁.val ((b₁.val + j) % m) ≤ 2 :=
      Nat.le_of_lt_succ (cyclicDist_lt_of_cyclicFwd_lt hc b₁.isLt (Nat.mod_lt _ hm_pos) h0 hj')
    have hfwd : cyclicFwd m b₁.val ((b₁.val + j) % m) = j := by
      rw [← cyclicFwd_mod, Nat.mod_mod, cyclicFwd_mod, cyclicFwd_add_right hm_pos _ (by omega)]
    by_cases hj0 : j = 0
    · omega
    · have hne : b₁.val % m ≠ ((b₁.val + j) % m) % m := by
        intro hmod; rw [← cyclicFwd_eq_zero_iff hm_pos, hfwd] at hmod; omega
      rw [cyclicDist_eq_min_sub hm_pos hne, hfwd] at hcd; omega
  have ha₂_arc : ∀ (j : ℕ), j ≤ dA →
      G.Adj a₂.1 (H[(b₁.val + j) % m]'(Nat.mod_lt _ hm_pos)) → dA - 2 ≤ j := by
    intro j hj hadj
    obtain ⟨c, hc, hcat⟩ := hattach a₂.1 (hS_notH a₂.1 a₂.2)
    have h0 := hcat a₁ ha_adj.symm
    have hj' := hcat ⟨(b₁.val + j) % m, Nat.mod_lt _ hm_pos⟩ hadj
    have hcd : cyclicDist m ((b₁.val + j) % m) a₁.val ≤ 2 :=
      Nat.le_of_lt_succ (cyclicDist_lt_of_cyclicFwd_lt hc (Nat.mod_lt _ hm_pos) a₁.isLt hj' h0)
    have hfwd : cyclicFwd m ((b₁.val + j) % m) a₁.val = dA - j := by
      have heq : ((b₁.val + j) % m + (dA - j)) % m = a₁.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : b₁.val + j + (dA - j) = b₁.val + dA := by omega
        rw [this, add_cyclicFwd_mod hm_pos, Nat.mod_eq_of_lt a₁.isLt]
      have h1 := cyclicFwd_add_right hm_pos ((b₁.val + j) % m) (r := dA - j) (by omega)
      rw [← cyclicFwd_mod, heq, Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos)] at h1
      simpa [← cyclicFwd_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos),
        Nat.mod_eq_of_lt a₁.isLt] using h1
    by_cases hjdA : j = dA
    · omega
    · have hne : ((b₁.val + j) % m) % m ≠ a₁.val % m := by
        intro hmod; rw [← cyclicFwd_eq_zero_iff hm_pos, hfwd] at hmod; omega
      rw [cyclicDist_eq_min_sub hm_pos hne, hfwd] at hcd; omega
  let Sb : Finset (Fin (dA + 1)) := Finset.univ.filter fun j ↦
    G.Adj b₂.1 (H[(b₁.val + j.val) % m]'(Nat.mod_lt _ hm_pos))
  let Sa : Finset (Fin (dA + 1)) := Finset.univ.filter fun j ↦
    G.Adj a₂.1 (H[(b₁.val + j.val) % m]'(Nat.mod_lt _ hm_pos))
  have hSb_ne : Sb.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hb_mod : b₁.val % m = b₁.val := Nat.mod_eq_of_lt b₁.isLt
    simpa [hb_mod] using hb_adj.symm⟩⟩
  have hSa_ne : Sa.Nonempty := ⟨⟨dA, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have : (b₁.val + dA) % m = a₁.val := by
      rw [add_cyclicFwd_mod hm_pos, Nat.mod_eq_of_lt a₁.isLt]
    simpa [this] using ha_adj.symm⟩⟩
  obtain ⟨jb, hjb_mem, hjb_max⟩ := Finset.exists_max_image Sb (fun j ↦ j.val) hSb_ne
  obtain ⟨ja, hja_mem, hja_min⟩ := Finset.exists_min_image Sa (fun j ↦ j.val) hSa_ne
  have hjb_adj : G.Adj b₂.1 (H[(b₁.val + jb.val) % m]'(Nat.mod_lt _ hm_pos)) :=
    (Finset.mem_filter.mp hjb_mem).2
  have hja_adj : G.Adj a₂.1 (H[(b₁.val + ja.val) % m]'(Nat.mod_lt _ hm_pos)) :=
    (Finset.mem_filter.mp hja_mem).2
  have hjb_le2 : jb.val ≤ 2 := hb₂_arc jb.val (by omega) hjb_adj
  have hja_ge : dA - 2 ≤ ja.val := ha₂_arc ja.val (by omega) hja_adj
  set lenA' := ja.val - jb.val + 1
  have hlenA'_ge : t + 2 ≤ lenA' := by omega
  have hlenA'_lt : lenA' < m := by omega
  let A' : List V := (List.range lenA').map fun s ↦
    H[(b₁.val + jb.val + s) % m]'(Nat.mod_lt _ hm_pos)
  let H' : List V := A' ++ R
  have hA'_len : A'.length = lenA' := by simp [A']
  have hH'_len : H'.length = lenA' + (r + 1) := by simp [H', hA'_len, hR_len]
  have hA'_get : ∀ (s : ℕ) (hs : s < lenA'),
      A'[s]'(by omega) = H[(b₁.val + jb.val + s) % m]'(Nat.mod_lt _ hm_pos) := fun s hs ↦ by
    simp [A']
  have hA'_nd : A'.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    rw [hA'_get i.val (by omega), hA'_get j.val (by omega)] at hij
    have hidx := (List.Nodup.getElem_inj_iff hHnd).mp hij
    have h1 := cyclicFwd_add_right hm_pos (b₁.val + jb.val) (r := i.val) (by omega)
    have h2 := cyclicFwd_add_right hm_pos (b₁.val + jb.val) (r := j.val) (by omega)
    rw [← cyclicFwd_mod, hidx, cyclicFwd_mod] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hA'R_disj : ∀ x ∈ A', ∀ y ∈ R, x ≠ y := by
    intro u hu w hw heq
    subst heq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hmemS : R[i]'hi ∈ S := hR_memS i (by omega)
    simp only [A', List.mem_map] at hu
    obtain ⟨s, _, heqs⟩ := hu
    exact hS_notH _ hmemS (heqs ▸ List.getElem_mem _)
  have hA'R_adj : ∀ (s : ℕ) (hs : s < lenA') (i : ℕ) (hi : i < r + 1),
      G.Adj (A'[s]'(by omega)) (R[i]'(by omega)) ↔
        ((s = lenA' - 1 ∧ i = 0) ∨ (s = 0 ∧ i = r)) := by
    intro s hs i hi
    rw [hA'_get s hs]
    constructor
    · intro hadj
      by_cases hi0 : i = 0
      · subst hi0
        rw [hR_0] at hadj
        have hmemSa : ⟨jb.val + s, by omega⟩ ∈ Sa := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [add_assoc] using hadj.symm⟩
        have hge := hja_min ⟨jb.val + s, by omega⟩ hmemSa
        dsimp only at hge
        exact Or.inl ⟨by omega, rfl⟩
      · by_cases hir : i = r
        · subst hir
          rw [hR_r] at hadj
          have hmemSb : ⟨jb.val + s, by omega⟩ ∈ Sb := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [add_assoc] using hadj.symm⟩
          have hle := hjb_max ⟨jb.val + s, by omega⟩ hmemSb
          dsimp only at hle
          exact Or.inr ⟨by omega, rfl⟩
        · exfalso
          have hne_a : R[i]'(by omega) ≠ a₂.1 := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hR_nd).mp (h.trans hR_0.symm); omega
          have hne_b : R[i]'(by omega) ≠ b₂.1 := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hR_nd).mp (h.trans hR_r.symm); omega
          exact hSnadj _ (hR_memS i hi) hne_a hne_b _ (List.getElem_mem _) hadj
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hR_0]
        have : b₁.val + jb.val + (lenA' - 1) = b₁.val + ja.val := by omega
        simpa [this] using hja_adj.symm
      · rw [hR_r]
        simpa using hjb_adj.symm
  have hH'_adj : ∀ i j : Fin H'.length,
      G.Adj H'[i] H'[j] ↔ (cycleGraph H'.length).Adj i j := by
    have hlt_case : ∀ {u v : Fin H'.length}, u.val < v.val →
        (G.Adj H'[u] H'[v] ↔ (cycleGraph H'.length).Adj u v) := by
      intro u v huv
      have hcyc_uv : (cycleGraph H'.length).Adj u v ↔
          min (v.val - u.val) (lenA' + (r + 1) - (v.val - u.val)) = 1 := by
        rw [cycleGraph_adj_iff_cyclicDist (by omega), cyclicDist_of_lt u.isLt v.isLt]
        simp only [le_of_lt huv, ↓reduceIte, not_le.mpr huv, hH'_len]
      rw [hcyc_uv]
      by_cases hv : v.val < lenA'
      · have hu : u.val < lenA' := by omega
        have hHu : H'[u] = H[(b₁.val + jb.val + u.val) % m]'(Nat.mod_lt _ hm_pos) := by
          have := List.getElem_append_left (as := A') (bs := R) (i := u.val)
            (h := by omega) (h' := u.isLt)
          simpa [H', hA'_get u.val hu] using this
        have hHv : H'[v] = H[(b₁.val + jb.val + v.val) % m]'(Nat.mod_lt _ hm_pos) := by
          have := List.getElem_append_left (as := A') (bs := R) (i := v.val)
            (h := by omega) (h' := v.isLt)
          simpa [H', hA'_get v.val hv] using this
        rw [hHu, hHv]
        have hha := hHadj ⟨(b₁.val + jb.val + u.val) % m, Nat.mod_lt _ hm_pos⟩
          ⟨(b₁.val + jb.val + v.val) % m, Nat.mod_lt _ hm_pos⟩
        simp only [Fin.getElem_fin] at hha
        rw [hha, cycleGraph_adj_iff_cyclicDist (by omega), cyclicDist_mod]
        have hfwd1 : cyclicFwd m (b₁.val + jb.val + u.val) (b₁.val + jb.val + v.val) =
            v.val - u.val := by
          have : b₁.val + jb.val + v.val = (b₁.val + jb.val + u.val) + (v.val - u.val) := by
            omega
          rw [this, cyclicFwd_add_right hm_pos _ (by omega)]
        have hne : (b₁.val + jb.val + u.val) % m ≠ (b₁.val + jb.val + v.val) % m := by
          intro hmod; rw [← cyclicFwd_eq_zero_iff hm_pos, hfwd1] at hmod; omega
        rw [cyclicDist_eq_min_sub hm_pos hne, hfwd1]
        exact show (min (v.val - u.val) (m - (v.val - u.val)) = 1) ↔
            (min (v.val - u.val) (lenA' + (r + 1) - (v.val - u.val)) = 1) by
          have : lenA' < m := by omega
          have : 1 ≤ r := hr_pos
          have : v.val - u.val < lenA' := by omega
          omega
      · have hHv : H'[v] = R[v.val - lenA']'(by omega) := by
          have := List.getElem_append_right (as := A') (bs := R) (i := v.val)
            (h₁ := by omega) (h₂ := v.isLt)
          simpa [H', hA'_len] using this
        have hv_lt : v.val < lenA' + (r + 1) := hH'_len ▸ v.isLt
        by_cases hu : u.val < lenA'
        · have hHu : H'[u] = A'[u.val]'(by omega) := by
            have := List.getElem_append_left (as := A') (bs := R) (i := u.val)
              (h := by omega) (h' := u.isLt)
            simpa [H'] using this
          rw [hHu, hHv, hA'R_adj u.val hu (v.val - lenA') (by omega)]
          exact (fun (a b L r' : ℕ) (haL : a < L) (hLb : L ≤ b) (hbu : b < L + (r' + 1))
              (hL2 : 2 ≤ L) (hr1 : 1 ≤ r') ↦ by omega)
            u.val v.val lenA' r hu (by omega) hv_lt (by omega) hr_pos
        · have hHu : H'[u] = R[u.val - lenA']'(by omega) := by
            have := List.getElem_append_right (as := A') (bs := R) (i := u.val)
              (h₁ := by omega) (h₂ := u.isLt)
            simpa [H', hA'_len] using this
          rw [hHu, hHv, hR_ind ⟨u.val - lenA', by omega⟩ ⟨v.val - lenA', by omega⟩]
          dsimp only
          exact (fun (a b L r' : ℕ) (hab : a < b) (hLa : L ≤ a) (hbu : b < L + (r' + 1))
              (hL2 : 2 ≤ L) ↦ by omega)
            u.val v.val lenA' r huv (by omega) hv_lt (by omega)
    intro i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hlt_case hlt
    · have hij : i = j := Fin.ext heq; subst hij; simp
    · rw [G.adj_comm, (cycleGraph H'.length).adj_comm]
      exact hlt_case hgt
  have hH'_hole : IsHoleList G t H' := by
    rw [isHoleList_iff, isInducedCycleList_iff]
    exact ⟨⟨List.nodup_append.mpr ⟨hA'_nd, hR_nd, hA'R_disj⟩, by omega, hH'_adj⟩, by omega⟩
  have hmin_le := hHmin H' hH'_hole
  omega

/-- **Claim 3 (`clm:bounded_cones_length-pre`, `main.tex:616-654`)**: Suppose `H` is a shortest
long hole of length `> 2t + 8` (`t ≥ 4`) in `G` and every vertex `v ∉ H` has its neighbors in `H`
contained in a 3-vertex subpath of `H`. Let `x ∈ L_p`, `y ∈ L_q` (`1 ≤ p ≤ q`) be connected by a
path `P` of `ℓ` vertices (`1 ≤ ℓ`) lying in `⋃_{i ≥ p} L_i` whose inner vertices are non-adjacent
to `H`. Then for any `H[ix] ∈ cone(x)` and `H[iy] ∈ cone(y)`,
`cyclicDist H.length ix iy ≤ p + q + ℓ - 1` (and hence `≤ p + q + ℓ`). -/
theorem claim_bounded_cones_length_pre {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q) {x y : V}
    (hx : x ∈ bfsLayer G {v | v ∈ H} p) (hy : y ∈ bfsLayer G {v | v ∈ H} q)
    {P : List V} (hP_pos : 1 ≤ P.length)
    (hP_start : P[0]'(by omega) = x) (hP_end : P[P.length - 1]'(by omega) = y)
    (hP_chain : ∀ i (hi : i + 1 < P.length), G.Adj (P[i]'(by omega)) (P[i + 1]'hi))
    (hP_layer : ∀ z ∈ P, ∃ r ≥ p, z ∈ bfsLayer G {v | v ∈ H} r)
    (hP_inner : ∀ i (_ : 1 ≤ i) (_ : i + 1 < P.length),
      ∀ u ∈ H, ¬ G.Adj u (P[i]'(by omega)))
    {ix iy : Fin H.length}
    (hx₁ : H[ix] ∈ cone G {v | v ∈ H} x) (hy₁ : H[iy] ∈ cone G {v | v ∈ H} y) :
    cyclicDist H.length ix.val iy.val ≤ p + q + P.length - 1 := by
  classical
  let Hset : Set V := {v | v ∈ H}
  let m := H.length
  obtain ⟨hHhole, hHmin⟩ := isShortestLongHole_iff.mp hH
  obtain ⟨hHcyc, _⟩ := isHoleList_iff.mp hHhole
  obtain ⟨hHnd, _, hHadj⟩ := isInducedCycleList_iff.mp hHcyc
  have hm_pos : 0 < m := by omega
  by_cases hsmall : cyclicDist m ix.val iy.val ≤ 2
  · exact le_trans hsmall (by omega)
  obtain ⟨_, jx, Qx, hQx_v⟩ := mem_cone_iff.mp hx₁
  obtain ⟨_, hQx_len, hQx_lay⟩ := isVerticalWalk_iff.mp hQx_v
  obtain ⟨_, jy, Qy, hQy_v⟩ := mem_cone_iff.mp hy₁
  obtain ⟨_, hQy_len, hQy_lay⟩ := isVerticalWalk_iff.mp hQy_v
  have hjx : jx = p := by
    have h1 := hQx_lay Qx.length le_rfl
    rw [Walk.getVert_length, hQx_len, Nat.zero_add, Nat.sub_zero] at h1
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_bfsLayer hne) h1 hx
  have hjy : jy = q := by
    have h1 := hQy_lay Qy.length le_rfl
    rw [Walk.getVert_length, hQy_len, Nat.zero_add, Nat.sub_zero] at h1
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_bfsLayer hne) h1 hy
  subst jx
  subst jy
  let x₂ : V := Qx.getVert 1
  let y₂ : V := Qy.getVert 1
  have hx₂_lay : x₂ ∈ bfsLayer G Hset 1 := by simpa [x₂] using hQx_lay 1 (by omega)
  have hy₂_lay : y₂ ∈ bfsLayer G Hset 1 := by simpa [y₂] using hQy_lay 1 (by omega)
  have hx₁₂_adj : G.Adj H[ix] x₂ := by
    simpa [x₂, Walk.getVert_zero] using Walk.adj_getVert_succ Qx (i := 0) (by omega)
  have hy₁₂_adj : G.Adj H[iy] y₂ := by
    simpa [y₂, Walk.getVert_zero] using Walk.adj_getVert_succ Qy (i := 0) (by omega)
  have hx₂_notH : x₂ ∉ H := fun hm ↦
    Set.disjoint_left.mp (disjoint_bfsLayer (show 1 ≠ 0 by omega)) hx₂_lay
      (by rwa [bfsLayer_zero])
  have hy₂_notH : y₂ ∉ H := fun hm ↦
    Set.disjoint_left.mp (disjoint_bfsLayer (show 1 ≠ 0 by omega)) hy₂_lay
      (by rwa [bfsLayer_zero])
  have hx₂_ne_y₂ : x₂ ≠ y₂ := by
    intro heq
    obtain ⟨a, ha, hat⟩ := hattach x₂ hx₂_notH
    have h1 := hat ix hx₁₂_adj.symm
    have h2 := hat iy (heq ▸ hy₁₂_adj.symm)
    have hdist : cyclicDist m ix.val iy.val ≤ 2 :=
      Nat.le_of_lt_succ (cyclicDist_lt_of_cyclicFwd_lt ha ix.isLt iy.isLt h1 h2)
    exact hsmall hdist
  let S : Set V :=
    {v | v ∈ P ∨ (∃ k, 1 ≤ k ∧ k ≤ p ∧ v = Qx.getVert k) ∨
      (∃ k, 1 ≤ k ∧ k ≤ q ∧ v = Qy.getVert k)}
  have hS_notH : ∀ v ∈ S, v ∉ H := by
    intro v hv hmH
    have hv0 : v ∈ bfsLayer G Hset 0 := by rwa [bfsLayer_zero]
    rcases hv with hvP | ⟨k, hk1, hkp, rfl⟩ | ⟨k, hk1, hkq, rfl⟩
    · obtain ⟨r, hr, hvr⟩ := hP_layer v hvP
      exact Set.disjoint_left.mp (disjoint_bfsLayer (by omega)) hvr hv0
    · exact Set.disjoint_left.mp (disjoint_bfsLayer (show k ≠ 0 by omega))
        (by simpa using hQx_lay k (by omega)) hv0
    · exact Set.disjoint_left.mp (disjoint_bfsLayer (show k ≠ 0 by omega))
        (by simpa using hQy_lay k (by omega)) hv0
  have hS_nadj : ∀ v ∈ S, v ≠ x₂ → v ≠ y₂ → ∀ u ∈ H, ¬ G.Adj u v := by
    intro v hv hnx hny u hu hadj
    have hu0 : u ∈ bfsLayer G Hset 0 := by rwa [bfsLayer_zero]
    rcases hv with hvP | ⟨k, hk1, hkp, rfl⟩ | ⟨k, hk1, hkq, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvP
      by_cases hi0 : i = 0
      · subst hi0
        rw [hP_start] at hnx hadj
        by_cases hp_eq1 : p = 1
        · subst hp_eq1
          have : x = x₂ := by
            have := Walk.getVert_length Qx
            rw [hQx_len, Nat.sub_zero] at this
            exact this.symm
          exact hnx this
        · have := bfsLayer_adj_le_succ hu0 hx hadj; omega
      · by_cases hil : i = P.length - 1
        · subst hil
          rw [hP_end] at hny hadj
          by_cases hq_eq1 : q = 1
          · subst hq_eq1
            have : y = y₂ := by
              have := Walk.getVert_length Qy
              rw [hQy_len, Nat.sub_zero] at this
              exact this.symm
            exact hny this
          · have := bfsLayer_adj_le_succ hu0 hy hadj; omega
        · exact hP_inner i (by omega) (by omega) u hu hadj
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        exact hnx rfl
      have hlay : Qx.getVert k ∈ bfsLayer G Hset k := by simpa using hQx_lay k (by omega)
      have := bfsLayer_adj_le_succ hu0 hlay hadj; omega
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        exact hny rfl
      have hlay : Qy.getVert k ∈ bfsLayer G Hset k := by simpa using hQy_lay k (by omega)
      have := bfsLayer_adj_le_succ hu0 hlay hadj; omega
  have hx₂S : x₂ ∈ S := Or.inr (Or.inl ⟨1, le_rfl, hp1, rfl⟩)
  have hy₂S : y₂ ∈ S := Or.inr (Or.inr ⟨1, le_rfl, by omega, rfl⟩)
  have hxS : x ∈ S := Or.inl (hP_start ▸ List.getElem_mem (by omega))
  have hyS : y ∈ S := Or.inl (hP_end ▸ List.getElem_mem (by omega))
  have hed_x₂_x : (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨x, hxS⟩ ≤ ((p - 1 : ℕ) : ℕ∞) := by
    have hstep : ∀ (d : ℕ) (hd : 1 + d ≤ p),
        (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨Qx.getVert (1 + d),
          Or.inr (Or.inl ⟨1 + d, by omega, hd, rfl⟩)⟩ ≤ (d : ℕ∞) := by
      intro d
      induction d with
      | zero => intro _; simp [x₂]
      | succ d ih =>
        intro hd
        have hadj : (G.induce S).Adj
            ⟨Qx.getVert (1 + d), Or.inr (Or.inl ⟨1 + d, by omega, by omega, rfl⟩)⟩
            ⟨Qx.getVert (1 + (d + 1)), Or.inr (Or.inl ⟨1 + (d + 1), by omega, hd, rfl⟩)⟩ :=
          Walk.adj_getVert_succ Qx (i := 1 + d) (by omega)
        calc
          _ ≤ (G.induce S).edist ⟨x₂, hx₂S⟩
                ⟨Qx.getVert (1 + d), Or.inr (Or.inl ⟨1 + d, by omega, by omega, rfl⟩)⟩ +
              (G.induce S).edist
                ⟨Qx.getVert (1 + d), Or.inr (Or.inl ⟨1 + d, by omega, by omega, rfl⟩)⟩
                ⟨Qx.getVert (1 + (d + 1)), Or.inr (Or.inl ⟨1 + (d + 1), by omega, hd, rfl⟩)⟩ :=
            SimpleGraph.edist_triangle
          _ = _ + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          _ ≤ (d : ℕ∞) + 1 := add_le_add_left (ih (Nat.le_of_succ_le hd)) 1
          _ = ((d + 1 : ℕ) : ℕ∞) := by simp
    have h := hstep (p - 1) (by omega)
    have hsub : (⟨Qx.getVert (1 + (p - 1)),
        Or.inr (Or.inl ⟨1 + (p - 1), by omega, by omega, rfl⟩)⟩ : ↥S) = ⟨x, hxS⟩ := by
      apply Subtype.ext
      change Qx.getVert (1 + (p - 1)) = x
      have h1 : 1 + (p - 1) = Qx.length := by omega
      rw [h1, Walk.getVert_length]
    rwa [hsub] at h
  have hed_y₂_y : (G.induce S).edist ⟨y₂, hy₂S⟩ ⟨y, hyS⟩ ≤ ((q - 1 : ℕ) : ℕ∞) := by
    have hstep : ∀ (d : ℕ) (hd : 1 + d ≤ q),
        (G.induce S).edist ⟨y₂, hy₂S⟩ ⟨Qy.getVert (1 + d),
          Or.inr (Or.inr ⟨1 + d, by omega, hd, rfl⟩)⟩ ≤ (d : ℕ∞) := by
      intro d
      induction d with
      | zero => intro _; simp [y₂]
      | succ d ih =>
        intro hd
        have hadj : (G.induce S).Adj
            ⟨Qy.getVert (1 + d), Or.inr (Or.inr ⟨1 + d, by omega, by omega, rfl⟩)⟩
            ⟨Qy.getVert (1 + (d + 1)), Or.inr (Or.inr ⟨1 + (d + 1), by omega, hd, rfl⟩)⟩ :=
          Walk.adj_getVert_succ Qy (i := 1 + d) (by omega)
        calc
          _ ≤ (G.induce S).edist ⟨y₂, hy₂S⟩
                ⟨Qy.getVert (1 + d), Or.inr (Or.inr ⟨1 + d, by omega, by omega, rfl⟩)⟩ +
              (G.induce S).edist
                ⟨Qy.getVert (1 + d), Or.inr (Or.inr ⟨1 + d, by omega, by omega, rfl⟩)⟩
                ⟨Qy.getVert (1 + (d + 1)), Or.inr (Or.inr ⟨1 + (d + 1), by omega, hd, rfl⟩)⟩ :=
            SimpleGraph.edist_triangle
          _ = _ + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          _ ≤ (d : ℕ∞) + 1 := add_le_add_left (ih (Nat.le_of_succ_le hd)) 1
          _ = ((d + 1 : ℕ) : ℕ∞) := by simp
    have h := hstep (q - 1) (by omega)
    have hsub : (⟨Qy.getVert (1 + (q - 1)),
        Or.inr (Or.inr ⟨1 + (q - 1), by omega, by omega, rfl⟩)⟩ : ↥S) = ⟨y, hyS⟩ := by
      apply Subtype.ext
      change Qy.getVert (1 + (q - 1)) = y
      have h1 : 1 + (q - 1) = Qy.length := by omega
      rw [h1, Walk.getVert_length]
    rwa [hsub] at h
  have hed_x_y : (G.induce S).edist ⟨x, hxS⟩ ⟨y, hyS⟩ ≤ ((P.length - 1 : ℕ) : ℕ∞) := by
    have hstep : ∀ (d : ℕ) (hd : d < P.length),
        (G.induce S).edist ⟨x, hxS⟩ ⟨P[d]'hd, Or.inl (List.getElem_mem hd)⟩ ≤ (d : ℕ∞) := by
      intro d
      induction d with
      | zero =>
        intro hd
        have : (⟨P[0]'hd, Or.inl (List.getElem_mem hd)⟩ : ↥S) = ⟨x, hxS⟩ :=
          Subtype.ext hP_start
        rw [this]; simp
      | succ d ih =>
        intro hd
        have hadj : (G.induce S).Adj
            ⟨P[d]'(by omega), Or.inl (List.getElem_mem (by omega))⟩
            ⟨P[d + 1]'hd, Or.inl (List.getElem_mem hd)⟩ :=
          hP_chain d hd
        calc
          _ ≤ (G.induce S).edist ⟨x, hxS⟩
                ⟨P[d]'(by omega), Or.inl (List.getElem_mem (by omega))⟩ +
              (G.induce S).edist
                ⟨P[d]'(by omega), Or.inl (List.getElem_mem (by omega))⟩
                ⟨P[d + 1]'hd, Or.inl (List.getElem_mem hd)⟩ := SimpleGraph.edist_triangle
          _ = _ + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          _ ≤ (d : ℕ∞) + 1 := add_le_add_left (ih (Nat.lt_of_succ_lt hd)) 1
          _ = ((d + 1 : ℕ) : ℕ∞) := by simp
    have h := hstep (P.length - 1) (by omega)
    have hsub : (⟨P[P.length - 1]'(by omega), Or.inl (List.getElem_mem (by omega))⟩ : ↥S) =
        ⟨y, hyS⟩ := Subtype.ext hP_end
    rwa [hsub] at h
  have hed_x₂_y₂ : (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨y₂, hy₂S⟩ ≤
      ((p + q + P.length - 3 : ℕ) : ℕ∞) := by
    calc
      (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨y₂, hy₂S⟩
        ≤ (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨x, hxS⟩ + (G.induce S).edist ⟨x, hxS⟩ ⟨y₂, hy₂S⟩ :=
          SimpleGraph.edist_triangle
      _ ≤ (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨x, hxS⟩ +
            ((G.induce S).edist ⟨x, hxS⟩ ⟨y, hyS⟩ + (G.induce S).edist ⟨y, hyS⟩ ⟨y₂, hy₂S⟩) :=
          add_le_add_right SimpleGraph.edist_triangle _
      _ = (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨x, hxS⟩ +
            ((G.induce S).edist ⟨x, hxS⟩ ⟨y, hyS⟩ + (G.induce S).edist ⟨y₂, hy₂S⟩ ⟨y, hyS⟩) := by
          congr 2; exact SimpleGraph.edist_comm
      _ ≤ ((p - 1 : ℕ) : ℕ∞) + (((P.length - 1 : ℕ) : ℕ∞) + ((q - 1 : ℕ) : ℕ∞)) :=
          add_le_add hed_x₂_x (add_le_add hed_x_y hed_y₂_y)
      _ = ((p + q + P.length - 3 : ℕ) : ℕ∞) := by
          norm_cast; omega
  have hne_top : (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨y₂, hy₂S⟩ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_x₂_y₂
  cases hr_eq : (G.induce S).edist ⟨x₂, hx₂S⟩ ⟨y₂, hy₂S⟩ with
  | top => exact (hne_top hr_eq).elim
  | coe r =>
    have hr_le : r ≤ p + q + P.length - 3 :=
      ENat.natCast_le_natCast.mp (hr_eq ▸ hed_x₂_y₂)
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hr_eq
      exact hx₂_ne_y₂ (congrArg Subtype.val hr_eq)
    have hcore := claim_bounded_cones_core ht hH hHlen hattach hS_notH hr_pos
    rcases le_or_gt (cyclicFwd m ix.val iy.val) (cyclicFwd m iy.val ix.val) with hle | hgt
    · have hdB3 : 3 ≤ cyclicFwd m ix.val iy.val := by
        rw [cyclicDist_eq_cyclicFwd_of_le hle] at hsmall; omega
      have hres : cyclicFwd m ix.val iy.val ≤ r + 2 :=
        hcore ix iy ⟨x₂, hx₂S⟩ ⟨y₂, hy₂S⟩ hx₁₂_adj hy₁₂_adj hS_nadj hr_eq hdB3 hle
      change cyclicDist m ix.val iy.val ≤ p + q + P.length - 1
      rw [cyclicDist_eq_cyclicFwd_of_le hle]
      omega
    · have hdB3 : 3 ≤ cyclicFwd m iy.val ix.val := by
        rw [cyclicDist_eq_cyclicFwd_symm_of_le (le_of_lt hgt)] at hsmall; omega
      have hr_sym : (G.induce S).edist ⟨y₂, hy₂S⟩ ⟨x₂, hx₂S⟩ = r := by
        rw [SimpleGraph.edist_comm]; exact hr_eq
      have hSnadj' : ∀ v ∈ S, v ≠ y₂ → v ≠ x₂ → ∀ u ∈ H, ¬ G.Adj u v :=
        fun v hv h1 h2 ↦ hS_nadj v hv h2 h1
      have hres : cyclicFwd m iy.val ix.val ≤ r + 2 :=
        hcore iy ix ⟨y₂, hy₂S⟩ ⟨x₂, hx₂S⟩ hy₁₂_adj hx₁₂_adj hSnadj' hr_sym hdB3 (le_of_lt hgt)
      change cyclicDist m ix.val iy.val ≤ p + q + P.length - 1
      rw [cyclicDist_eq_cyclicFwd_symm_of_le (le_of_lt hgt)]
      omega

/-- **Claim 4 (`clm:bounded_cones_length`, `main.tex:655-664`)**: Under the hypotheses of Claim 3
and `5 * (p + q + P.length - 1) < H.length`, the union `cone(x) ∪ cone(y)` is contained in a
cyclic subpath of `H` of at most `2 * (p + q + P.length)` vertices. -/
theorem claim_bounded_cones_length {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q) {x y : V}
    (hx : x ∈ bfsLayer G {v | v ∈ H} p) (hy : y ∈ bfsLayer G {v | v ∈ H} q)
    {P : List V} (hP_pos : 1 ≤ P.length)
    (hP_start : P[0]'(by omega) = x) (hP_end : P[P.length - 1]'(by omega) = y)
    (hP_chain : ∀ i (hi : i + 1 < P.length), G.Adj (P[i]'(by omega)) (P[i + 1]'hi))
    (hP_layer : ∀ z ∈ P, ∃ r ≥ p, z ∈ bfsLayer G {v | v ∈ H} r)
    (hP_inner : ∀ i (_ : 1 ≤ i) (_ : i + 1 < P.length),
      ∀ u ∈ H, ¬ G.Adj u (P[i]'(by omega)))
    (h5D : 5 * (p + q + P.length - 1) < H.length) :
    ∃ a < H.length, ∀ i : Fin H.length,
      (H[i] ∈ cone G {v | v ∈ H} x ∨ H[i] ∈ cone G {v | v ∈ H} y) →
        cyclicFwd H.length a i.val < 2 * (p + q + P.length) := by
  let X : Set (Fin H.length) := {i | H[i] ∈ cone G {v | v ∈ H} x}
  let Y : Set (Fin H.length) := {i | H[i] ∈ cone G {v | v ∈ H} y}
  have hx_ne : X.Nonempty := by
    obtain ⟨u, huH, Q, hQ⟩ := exists_verticalWalk_of_mem_bfsLayer hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huH
    exact ⟨⟨i, hi⟩, mem_cone_iff.mpr ⟨huH, p, Q, hQ⟩⟩
  have hy_ne : Y.Nonempty := by
    obtain ⟨u, huH, Q, hQ⟩ := exists_verticalWalk_of_mem_bfsLayer hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huH
    exact ⟨⟨j, hj⟩, mem_cone_iff.mpr ⟨huH, q, Q, hQ⟩⟩
  obtain ⟨a, ha, harc⟩ := exists_cyclicArc_of_bipartite_cyclicDist_le (m := H.length)
    (D := p + q + P.length - 1) (by omega) h5D hx_ne hy_ne
    (fun ix hix iy hiy ↦ claim_bounded_cones_length_pre ht hH hHlen hattach hp1 hpq hx hy hP_pos
      hP_start hP_end hP_chain hP_layer hP_inner hix hiy)
  exact ⟨a, ha, fun i hi ↦ lt_of_le_of_lt (harc i hi) (by omega)⟩

/-- Pairwise cyclic distance bound inside a single vertex's cone: every two vertices in `cone(v)`
(`v ∈ L_p`) have `cyclicDist ≤ 2 * p`. -/
theorem cyclicDist_le_of_mem_cone {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {p : ℕ} {v : V} (hv : v ∈ bfsLayer G {u | u ∈ H} p)
    {i j : Fin H.length} (hi : H[i] ∈ cone G {u | u ∈ H} v) (hj : H[j] ∈ cone G {u | u ∈ H} v) :
    cyclicDist H.length i.val j.val ≤ 2 * p := by
  cases p with
  | zero =>
    have hvH : v ∈ H := by rwa [bfsLayer_zero] at hv
    have hcone := cone_eq_singleton_of_mem (G := G) (A := {u | u ∈ H}) hvH
    rw [hcone, Set.mem_singleton_iff] at hi hj
    have hnd := ((isHoleList_iff.mp (isShortestLongHole_iff.mp hH).1).1 |>
      isInducedCycleList_iff.mp).1
    have hij := (List.Nodup.getElem_inj_iff hnd).mp (hi.trans hj.symm)
    rw [hij, cyclicDist_self]
  | succ p' =>
    have h := claim_bounded_cones_length_pre ht hH hHlen hattach (p := p' + 1) (q := p' + 1)
      (by omega) le_rfl hv hv (P := [v]) (by simp) rfl rfl (fun _ h ↦ by simp at h)
      (fun z hz ↦ by simp only [List.mem_singleton] at hz; subst hz; exact ⟨p' + 1, le_rfl, hv⟩)
      (fun i _ hi2 ↦ by simp at hi2) hi hj
    simp only [List.length_singleton] at h
    omega

/-- **Claim 5 (`cor:small_cone`, `main.tex:668-670`)**: For `p ≥ 1` (with `6 * p < H.length`), the
cone of any vertex `v ∈ L_p` lies in a cyclic subpath of `H` of at most `2 * p + 1 ≤ 4 * p`
vertices (and for `p = 0`, `cone(v) = {v}` has 1 vertex). -/
theorem claim_small_cone {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {p : ℕ} (hp : 1 ≤ p) (h6p : 6 * p < H.length) {v : V} (hv : v ∈ bfsLayer G {u | u ∈ H} p) :
    ∃ a < H.length, ∀ i : Fin H.length, H[i] ∈ cone G {u | u ∈ H} v →
      cyclicFwd H.length a i.val < 4 * p := by
  let Z : Set (Fin H.length) := {i | H[i] ∈ cone G {u | u ∈ H} v}
  obtain ⟨a, ha, harc⟩ := exists_cyclicArc_of_pairwise_cyclicDist_le (m := H.length) (D := 2 * p)
    (Z := Z) (by omega) (by omega)
    (fun i hi j hj ↦ cyclicDist_le_of_mem_cone ht hH hHlen hattach hv hi hj)
  exact ⟨a, ha, fun i hi ↦ lt_of_le_of_lt (harc i hi) (by omega)⟩

/-- Pairwise cyclic distance bound across an edge `v₁ - v₂` (`v₁ ∈ L_p`, `v₂ ∈ L_{p-1} ∪ L_p`):
every `H[i] ∈ cone(v₁)` and `H[j] ∈ cone(v₂)` satisfy `cyclicDist H.length i j ≤ 2 * p + 1`. -/
theorem cyclicDist_le_of_edge_cones {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {p q : ℕ} (hq_le : q ≤ p) (hp_le : p ≤ q + 1)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ bfsLayer G {u | u ∈ H} p) (hv₂ : v₂ ∈ bfsLayer G {u | u ∈ H} q)
    (hadj : G.Adj v₁ v₂)
    {i j : Fin H.length} (hi : H[i] ∈ cone G {u | u ∈ H} v₁)
    (hj : H[j] ∈ cone G {u | u ∈ H} v₂) :
    cyclicDist H.length i.val j.val ≤ 2 * p + 1 := by
  cases q with
  | zero =>
    have hv₂H : v₂ ∈ H := by rwa [bfsLayer_zero] at hv₂
    have hcone₂ := cone_eq_singleton_of_mem (G := G) (A := {u | u ∈ H}) hv₂H
    rw [hcone₂, Set.mem_singleton_iff] at hj
    cases p with
    | zero =>
      have hv₁H : v₁ ∈ H := by rwa [bfsLayer_zero] at hv₁
      have hcone₁ := cone_eq_singleton_of_mem (G := G) (A := {u | u ∈ H}) hv₁H
      rw [hcone₁, Set.mem_singleton_iff] at hi
      have hHadj := ((isHoleList_iff.mp (isShortestLongHole_iff.mp hH).1).1 |>
        isInducedCycleList_iff.mp).2.2 i j
      rw [hi, hj] at hHadj
      have hc := (cycleGraph_adj_iff_cyclicDist (by omega) i j).mp (hHadj.mp hadj)
      omega
    | succ p' =>
      have hp0 : p' = 0 := by omega
      subst hp0
      have hv₁_notH : v₁ ∉ H := fun hm ↦
        Set.disjoint_left.mp (disjoint_bfsLayer (show 1 ≠ 0 by omega)) hv₁
          (by rwa [bfsLayer_zero])
      obtain ⟨_, j1, Q1, hQ1_v⟩ := mem_cone_iff.mp hi
      obtain ⟨_, hQ1_len, hQ1_lay⟩ := isVerticalWalk_iff.mp hQ1_v
      have hj1 : j1 = 1 := by
        have h1 := hQ1_lay Q1.length le_rfl
        rw [Walk.getVert_length, hQ1_len, Nat.zero_add, Nat.sub_zero] at h1
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_bfsLayer hne) h1 hv₁
      subst hj1
      have hHi_v₁ : G.Adj H[i] v₁ := by
        have hstep := Walk.adj_getVert_succ Q1 (i := 0) (by omega)
        have hlen1 : Q1.length = 1 := hQ1_len
        have h1 : Q1.getVert 1 = v₁ := by rw [← hlen1, Walk.getVert_length]
        simpa [Walk.getVert_zero, h1] using hstep
      have hHj_v₁ : G.Adj H[j] v₁ := hj.symm ▸ hadj.symm
      obtain ⟨a, ha, hat⟩ := hattach v₁ hv₁_notH
      have h1 := hat i hHi_v₁.symm
      have h2 := hat j hHj_v₁.symm
      exact (Nat.le_of_lt_succ (cyclicDist_lt_of_cyclicFwd_lt ha i.isLt j.isLt h1 h2)).trans
        (by omega)
  | succ q' =>
    have h := claim_bounded_cones_length_pre ht hH hHlen hattach (p := q' + 1) (q := p)
      (by omega) hq_le hv₂ hv₁ (P := [v₂, v₁]) (by simp) rfl rfl
      (fun k hk ↦ by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact hadj.symm)
      (fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨q' + 1, le_rfl, hv₂⟩
        · exact ⟨p, hq_le, hv₁⟩)
      (fun k hk1 hk2 ↦ by simp at hk2; omega) hj hi
    rw [cyclicDist_comm]
    simp only [List.length_cons, List.length_nil] at h
    omega

/-- **Claim 6 (`cor:small-cone-edge`, `main.tex:672-675`)**: Let `v₁ ∈ L_p` and
`v₂ ∈ (L_{p-1} ∪ L_p) ∩ N_G(v₁)` with `p ≥ 1` and `6 * p + 3 < H.length`. Then the union of the
cones of `v₁` and `v₂` is contained in a cyclic subpath of `H` with at most `2 * p + 2 ≤ 4 * p + 1`
vertices. -/
theorem claim_small_cone_edge {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {p q : ℕ} (hp : 1 ≤ p) (hq_le : q ≤ p) (hp_le : p ≤ q + 1) (h6p : 6 * p + 3 < H.length)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ bfsLayer G {u | u ∈ H} p) (hv₂ : v₂ ∈ bfsLayer G {u | u ∈ H} q)
    (hadj : G.Adj v₁ v₂) :
    ∃ a < H.length, ∀ i : Fin H.length,
      (H[i] ∈ cone G {u | u ∈ H} v₁ ∨ H[i] ∈ cone G {u | u ∈ H} v₂) →
        cyclicFwd H.length a i.val < 4 * p + 1 := by
  let Z : Set (Fin H.length) :=
    {i | H[i] ∈ cone G {u | u ∈ H} v₁ ∨ H[i] ∈ cone G {u | u ∈ H} v₂}
  have hpair : ∀ i ∈ Z, ∀ j ∈ Z, cyclicDist H.length i.val j.val ≤ 2 * p + 1 := by
    rintro i (hi₁ | hi₂) j (hj₁ | hj₂)
    · exact (cyclicDist_le_of_mem_cone ht hH hHlen hattach hv₁ hi₁ hj₁).trans (by omega)
    · exact cyclicDist_le_of_edge_cones ht hH hHlen hattach hq_le hp_le hv₁ hv₂ hadj hi₁ hj₂
    · rw [cyclicDist_comm]
      exact cyclicDist_le_of_edge_cones ht hH hHlen hattach hq_le hp_le hv₁ hv₂ hadj hj₁ hi₂
    · exact (cyclicDist_le_of_mem_cone ht hH hHlen hattach hv₂ hi₂ hj₂).trans (by omega)
  obtain ⟨a, ha, harc⟩ := exists_cyclicArc_of_pairwise_cyclicDist_le (m := H.length)
    (D := 2 * p + 1) (Z := Z) (by omega) (by omega) hpair
  exact ⟨a, ha, fun i hi ↦ lt_of_le_of_lt (harc i hi) (by omega)⟩

/-- Helper relating `Set.range (fun i : Fin H.length ↦ H[i])` to `{u | u ∈ H}`. -/
theorem range_getElem_eq_mem_set (H : List V) :
    Set.range (fun i : Fin H.length ↦ H[i]) = {u | u ∈ H} := by
  ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
  · intro hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; exact ⟨⟨i, hi⟩, rfl⟩

/-- **Claim 7 (`clm:disjoint-Dab`, `main.tex:685-687`)**: If every vertex in `G` has BFS layer
at most `h'` with `2 * h' ≤ b`, and `2 * b ≤ cyclicDist H.length a a'` (so in particular
whenever `2 * b < cyclicDist H.length a a'`), then `D_{a,b}` and `D_{a',b}` are disjoint. -/
theorem claim_disjoint_strata {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {h' b : ℕ} (hb : 2 * h' ≤ b)
    (hlayers : ∀ v : V, ∃ p ≤ h', v ∈ bfsLayer G {u | u ∈ H} p)
    {a a' : ℕ} (hsep : 2 * b ≤ cyclicDist H.length a a') :
    let u : Fin H.length → V := fun i ↦ H[i]
    Disjoint (strataUnion G (by omega) u a b) (strataUnion G (by omega) u a' b) := by
  set m := H.length
  have hm_pos : 0 < m := by omega
  let u : Fin m → V := fun i ↦ H[i]
  have hrange : Set.range u = {z | z ∈ H} := range_getElem_eq_mem_set H
  refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  obtain ⟨k₁, hk₁, hv₁⟩ := (mem_strataUnion_iff hm_pos).mp hv1
  obtain ⟨k₂, hk₂, hv₂⟩ := (mem_strataUnion_iff hm_pos).mp hv2
  rw [hrange] at hv₁ hv₂
  obtain ⟨p, hp, hvp⟩ := hlayers v
  have hcd := cyclicDist_le_of_mem_cone ht hH hHlen hattach hvp
    (i := ⟨(a + k₁) % m, Nat.mod_lt _ hm_pos⟩)
    (j := ⟨(a' + k₂) % m, Nat.mod_lt _ hm_pos⟩) hv₁ hv₂
  have hd_fwd : 2 * b ≤ cyclicFwd m a a' := le_trans hsep (min_le_left _ _)
  have hd_bwd : 2 * b ≤ cyclicFwd m a' a := le_trans hsep (min_le_right _ _)
  have hne_aa' : a % m ≠ a' % m := fun heq ↦ by
    have := (cyclicFwd_eq_zero_iff hm_pos a a').mpr heq; omega
  have hsum_aa' : cyclicFwd m a a' + cyclicFwd m a' a = m := cyclicFwd_add_symm hm_pos hne_aa'
  set d := cyclicFwd m a a'
  have hfwd12 : cyclicFwd m ((a + k₁) % m) ((a' + k₂) % m) = d + k₂ - k₁ := by
    have h1 : ((a + k₁) % m + (d + k₂ - k₁)) % m = (a' + k₂) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a + k₁ + (d + k₂ - k₁) = a + d + k₂ := by omega
      rw [this, Nat.add_mod, add_cyclicFwd_mod hm_pos, ← Nat.add_mod]
    have h2 := cyclicFwd_add_right hm_pos ((a + k₁) % m) (r := d + k₂ - k₁) (by omega)
    rw [← cyclicFwd_mod, h1, Nat.mod_mod, cyclicFwd_mod] at h2
    simpa [← cyclicFwd_mod, Nat.mod_mod] using h2
  have hne12 : ((a + k₁) % m) % m ≠ ((a' + k₂) % m) % m := fun heq ↦ by
    have := (cyclicFwd_eq_zero_iff hm_pos _ _).mpr heq; rw [hfwd12] at this; omega
  change cyclicDist m ((a + k₁) % m) ((a' + k₂) % m) ≤ 2 * p at hcd
  rw [cyclicDist_eq_min_sub hm_pos hne12, hfwd12] at hcd
  omega

/-- **Claim 8 (`clm:two-strata-disconnecting`, `main.tex:691-701`)**: Under the assumptions of
Claim 7 with `2 * h' + 1 ≤ b`, if `2 * b ≤ cyclicDist H.length a a'`, then in
`G - (D_{a,b} ∪ D_{a',b})` there is no edge between `side1 = ⋃_{r ∈ [b, d-1]} D(u_{(a+r)%m})`
and `side2 = ⋃_{r ∈ [d+b, m-1]} D(u_{(a+r)%m})` (`d = cyclicFwd m a a'`), `side1` and `side2`
partition `V \ (D_{a,b} ∪ D_{a',b})`, and `u_{(a+b)%m}` and `u_{(a'+b)%m}` lie in distinct
connected components of `G - (D_{a,b} ∪ D_{a',b})`. -/
theorem claim_two_strata_disconnecting {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) {H : List V}
    (hH : IsShortestLongHole G t H) (hHlen : 2 * t + 8 < H.length)
    (hattach : ∀ v : V, v ∉ H →
      ∃ a < H.length, ∀ i : Fin H.length, G.Adj v H[i] → cyclicFwd H.length a i.val < 3)
    {h' b : ℕ} (hb : 2 * h' + 1 ≤ b)
    (hlayers : ∀ v : V, ∃ p ≤ h', v ∈ bfsLayer G {u | u ∈ H} p)
    {a a' : ℕ} (hsep : 2 * b ≤ cyclicDist H.length a a') :
    let m := H.length
    let u : Fin m → V := fun i ↦ H[i]
    let sep : Set V := strataUnion G (by omega) u a b ∪ strataUnion G (by omega) u a' b
    let d := cyclicFwd m a a'
    let side1 : Set V := {v | v ∉ sep ∧ ∃ r, b ≤ r ∧ r < d ∧
      v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ (by omega)⟩)}
    let side2 : Set V := {v | v ∉ sep ∧ ∃ r, d + b ≤ r ∧ r < m ∧
      v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ (by omega)⟩)}
    Disjoint side1 side2 ∧
    (∀ v, v ∉ sep → v ∈ side1 ∨ v ∈ side2) ∧
    (∀ v₁ ∈ side1, ∀ v₂ ∈ side2, ¬ G.Adj v₁ v₂) ∧
    (u ⟨(a + b) % m, Nat.mod_lt _ (by omega)⟩ ∈ side1) ∧
    (u ⟨(a' + b) % m, Nat.mod_lt _ (by omega)⟩ ∈ side2) ∧
    ∃ (h1 : u ⟨(a + b) % m, Nat.mod_lt _ (by omega)⟩ ∉ sep)
      (h2 : u ⟨(a' + b) % m, Nat.mod_lt _ (by omega)⟩ ∉ sep),
      ¬ (G.induce sepᶜ).Reachable
        ⟨u ⟨(a + b) % m, Nat.mod_lt _ (by omega)⟩, h1⟩
        ⟨u ⟨(a' + b) % m, Nat.mod_lt _ (by omega)⟩, h2⟩ := by
  set m := H.length
  have hm_pos : 0 < m := by omega
  let u : Fin m → V := fun i ↦ H[i]
  have hrange : Set.range u = {z | z ∈ H} := range_getElem_eq_mem_set H
  have hd_fwd : 2 * b ≤ cyclicFwd m a a' := le_trans hsep (min_le_left _ _)
  have hd_bwd : 2 * b ≤ cyclicFwd m a' a := le_trans hsep (min_le_right _ _)
  have hne_aa' : a % m ≠ a' % m := fun h ↦ by
    have := (cyclicFwd_eq_zero_iff hm_pos a a').mpr h; omega
  have hsum_aa' : cyclicFwd m a a' + cyclicFwd m a' a = m := cyclicFwd_add_symm hm_pos hne_aa'
  set d := cyclicFwd m a a'
  set sep : Set V := strataUnion G hm_pos u a b ∪ strataUnion G hm_pos u a' b
  have hcd_ge : ∀ r₁ r₂, b ≤ r₁ → r₁ < d → d + b ≤ r₂ → r₂ < m →
      b + 1 ≤ cyclicDist m ((a + r₁) % m) ((a + r₂) % m) := by
    intro r₁ r₂ hr₁l hr₁u hr₂l hr₂u
    have hfwd : cyclicFwd m ((a + r₁) % m) ((a + r₂) % m) = r₂ - r₁ := by
      have h1 : ((a + r₁) % m + (r₂ - r₁)) % m = (a + r₂) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : a + r₁ + (r₂ - r₁) = a + r₂ := by omega
        rw [this]
      have h2 := cyclicFwd_add_right hm_pos ((a + r₁) % m) (r := r₂ - r₁) (by omega)
      rw [← cyclicFwd_mod, h1, Nat.mod_mod, cyclicFwd_mod] at h2
      simpa [← cyclicFwd_mod, Nat.mod_mod] using h2
    have hne : ((a + r₁) % m) % m ≠ ((a + r₂) % m) % m := fun heq ↦ by
      have := (cyclicFwd_eq_zero_iff hm_pos _ _).mpr heq; rw [hfwd] at this; omega
    rw [cyclicDist_eq_min_sub hm_pos hne, hfwd]
    omega
  have hdisj : Disjoint
      {v | v ∉ sep ∧ ∃ r, b ≤ r ∧ r < d ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)}
      {v | v ∉ sep ∧ ∃ r, d + b ≤ r ∧ r < m ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)} := by
    refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    obtain ⟨_, r₁, hr₁l, hr₁u, hvr₁⟩ := hv1
    obtain ⟨_, r₂, hr₂l, hr₂u, hvr₂⟩ := hv2
    obtain ⟨p, hp, hvp⟩ := hlayers v
    have h1 := cyclicDist_le_of_mem_cone ht hH hHlen hattach hvp
      (i := ⟨(a + r₁) % m, Nat.mod_lt _ hm_pos⟩)
      (j := ⟨(a + r₂) % m, Nat.mod_lt _ hm_pos⟩)
      (mem_coneFiber_iff.mp hvr₁) (mem_coneFiber_iff.mp hvr₂)
    change cyclicDist m ((a + r₁) % m) ((a + r₂) % m) ≤ 2 * p at h1
    have h2 := hcd_ge r₁ r₂ hr₁l hr₁u hr₂l hr₂u
    omega
  have hcover : ∀ v : V, v ∉ sep →
      v ∈ {v | v ∉ sep ∧ ∃ r, b ≤ r ∧ r < d ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)} ∨
      v ∈ {v | v ∉ sep ∧ ∃ r, d + b ≤ r ∧ r < m ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)} := by
    intro v hv_nsep
    obtain ⟨p, _, hvp⟩ := hlayers v
    obtain ⟨z, hzH, Q, hQ⟩ := exists_verticalWalk_of_mem_bfsLayer hvp
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hzH
    set r := cyclicFwd m a idx
    have hr_lt : r < m := cyclicFwd_lt hm_pos a idx
    have hr_eq : (a + r) % m = idx := by
      rw [add_cyclicFwd_mod hm_pos, Nat.mod_eq_of_lt hidx]
    have hv_cone : v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩) := by
      rw [mem_coneFiber_iff]
      have hu_eq : u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩ = H[idx]'hidx := by
        simp only [u, Fin.getElem_fin, hr_eq]
      rw [hu_eq]
      exact mem_cone_iff.mpr ⟨hzH, p, Q, hQ⟩
    by_cases h1 : r < b
    · exfalso; apply hv_nsep; left
      rw [mem_strataUnion_iff]
      exact ⟨r, h1, hrange.symm ▸ mem_coneFiber_iff.mp hv_cone⟩
    · by_cases h2 : r < d
      · exact Or.inl ⟨hv_nsep, r, by omega, h2, hv_cone⟩
      · by_cases h3 : r < d + b
        · exfalso; apply hv_nsep; right
          rw [mem_strataUnion_iff]
          refine ⟨r - d, by omega, ?_⟩
          have hmod_eq : (a' + (r - d)) % m = (a + r) % m := by
            have h1' : (a + d + (r - d)) % m = (a' + (r - d)) % m := by
              rw [Nat.add_mod, add_cyclicFwd_mod hm_pos, ← Nat.add_mod]
            have h2' : a + d + (r - d) = a + r := by omega
            rw [← h1', h2']
          rw [hrange]
          simpa [u, hmod_eq] using mem_coneFiber_iff.mp hv_cone
        · exact Or.inr ⟨hv_nsep, r, by omega, hr_lt, hv_cone⟩
  have hnadj : ∀ v₁,
      (v₁ ∉ sep ∧ ∃ r, b ≤ r ∧ r < d ∧
        v₁ ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)) →
      ∀ v₂,
      (v₂ ∉ sep ∧ ∃ r, d + b ≤ r ∧ r < m ∧
        v₂ ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)) →
      ¬ G.Adj v₁ v₂ := by
    rintro v₁ ⟨_, r₁, hr₁l, hr₁u, hvr₁⟩ v₂ ⟨_, r₂, hr₂l, hr₂u, hvr₂⟩ hadj
    obtain ⟨p₁, hp₁, hvp₁⟩ := hlayers v₁
    obtain ⟨p₂, hp₂, hvp₂⟩ := hlayers v₂
    have hdiff1 := bfsLayer_adj_le_succ hvp₁ hvp₂ hadj
    have hdiff2 := bfsLayer_adj_le_succ hvp₂ hvp₁ hadj.symm
    have hcd2 := hcd_ge r₁ r₂ hr₁l hr₁u hr₂l hr₂u
    rcases le_or_gt p₂ p₁ with hle | hgt
    · have hcd1 := cyclicDist_le_of_edge_cones ht hH hHlen hattach hle hdiff2 hvp₁ hvp₂ hadj
        (i := ⟨(a + r₁) % m, Nat.mod_lt _ hm_pos⟩)
        (j := ⟨(a + r₂) % m, Nat.mod_lt _ hm_pos⟩)
        (mem_coneFiber_iff.mp hvr₁) (mem_coneFiber_iff.mp hvr₂)
      change cyclicDist m ((a + r₁) % m) ((a + r₂) % m) ≤ 2 * p₁ + 1 at hcd1
      omega
    · have hcd1 := cyclicDist_le_of_edge_cones ht hH hHlen hattach (le_of_lt hgt) hdiff1 hvp₂ hvp₁
        hadj.symm (i := ⟨(a + r₂) % m, Nat.mod_lt _ hm_pos⟩)
        (j := ⟨(a + r₁) % m, Nat.mod_lt _ hm_pos⟩)
        (mem_coneFiber_iff.mp hvr₂) (mem_coneFiber_iff.mp hvr₁)
      change cyclicDist m ((a + r₂) % m) ((a + r₁) % m) ≤ 2 * p₂ + 1 at hcd1
      rw [cyclicDist_comm] at hcd1
      omega
  have hu1_nsep : u ⟨(a + b) % m, Nat.mod_lt _ hm_pos⟩ ∉ sep := by
    intro hmem
    have hnd := ((isHoleList_iff.mp (isShortestLongHole_iff.mp hH).1).1 |>
      isInducedCycleList_iff.mp).1
    have huH : u ⟨(a + b) % m, Nat.mod_lt _ hm_pos⟩ ∈ {z | z ∈ H} := List.getElem_mem _
    have hcone := cone_eq_singleton_of_mem (G := G) (A := {z | z ∈ H}) huH
    rcases hmem with h1 | h2
    · obtain ⟨k, hk, hmk⟩ := (mem_strataUnion_iff hm_pos).mp h1
      rw [hrange, hcone, Set.mem_singleton_iff] at hmk
      have hidx : (a + k) % m = (a + b) % m := (List.Nodup.getElem_inj_iff hnd).mp hmk
      have ha1 := cyclicFwd_add_right hm_pos a (r := k) (by omega)
      have ha2 := cyclicFwd_add_right hm_pos a (r := b) (by omega)
      rw [← cyclicFwd_mod, hidx, cyclicFwd_mod] at ha1; omega
    · obtain ⟨k, hk, hmk⟩ := (mem_strataUnion_iff hm_pos).mp h2
      rw [hrange, hcone, Set.mem_singleton_iff] at hmk
      have hidx : (a' + k) % m = (a + b) % m := (List.Nodup.getElem_inj_iff hnd).mp hmk
      have hmod : (a + (d + k)) % m = (a' + k) % m := by
        rw [← add_assoc, Nat.add_mod, add_cyclicFwd_mod hm_pos, ← Nat.add_mod]
      have ha2 := cyclicFwd_add_right hm_pos a (r := d + k) (by omega)
      have ha3 := cyclicFwd_add_right hm_pos a (r := b) (by omega)
      rw [← cyclicFwd_mod, hmod, hidx, cyclicFwd_mod] at ha2; omega
  have hu2_nsep : u ⟨(a' + b) % m, Nat.mod_lt _ hm_pos⟩ ∉ sep := by
    intro hmem
    have hnd := ((isHoleList_iff.mp (isShortestLongHole_iff.mp hH).1).1 |>
      isInducedCycleList_iff.mp).1
    have huH : u ⟨(a' + b) % m, Nat.mod_lt _ hm_pos⟩ ∈ {z | z ∈ H} := List.getElem_mem _
    have hcone := cone_eq_singleton_of_mem (G := G) (A := {z | z ∈ H}) huH
    have hmod_eq : (a + (d + b)) % m = (a' + b) % m := by
      rw [← add_assoc, Nat.add_mod, add_cyclicFwd_mod hm_pos, ← Nat.add_mod]
    rcases hmem with h1 | h2
    · obtain ⟨k, hk, hmk⟩ := (mem_strataUnion_iff hm_pos).mp h1
      rw [hrange, hcone, Set.mem_singleton_iff] at hmk
      have hidx : (a + k) % m = (a' + b) % m := (List.Nodup.getElem_inj_iff hnd).mp hmk
      have ha2 := cyclicFwd_add_right hm_pos a (r := k) (by omega)
      have ha3 := cyclicFwd_add_right hm_pos a (r := d + b) (by omega)
      rw [← cyclicFwd_mod, hidx, ← hmod_eq, cyclicFwd_mod] at ha2; omega
    · obtain ⟨k, hk, hmk⟩ := (mem_strataUnion_iff hm_pos).mp h2
      rw [hrange, hcone, Set.mem_singleton_iff] at hmk
      have hidx : (a' + k) % m = (a' + b) % m := (List.Nodup.getElem_inj_iff hnd).mp hmk
      have ha1 := cyclicFwd_add_right hm_pos a' (r := k) (by omega)
      have ha2 := cyclicFwd_add_right hm_pos a' (r := b) (by omega)
      rw [← cyclicFwd_mod, hidx, cyclicFwd_mod] at ha1; omega
  have hu1_mem : u ⟨(a + b) % m, Nat.mod_lt _ hm_pos⟩ ∈
      {v | v ∉ sep ∧ ∃ r, b ≤ r ∧ r < d ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)} := by
    have huH : u ⟨(a + b) % m, Nat.mod_lt _ hm_pos⟩ ∈ {z | z ∈ H} := List.getElem_mem _
    have hcone := cone_eq_singleton_of_mem (G := G) (A := {z | z ∈ H}) huH
    refine ⟨hu1_nsep, b, le_rfl, by omega, ?_⟩
    rw [mem_coneFiber_iff, hcone]; rfl
  have hu2_mem : u ⟨(a' + b) % m, Nat.mod_lt _ hm_pos⟩ ∈
      {v | v ∉ sep ∧ ∃ r, d + b ≤ r ∧ r < m ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)} := by
    have huH : u ⟨(a' + b) % m, Nat.mod_lt _ hm_pos⟩ ∈ {z | z ∈ H} := List.getElem_mem _
    have hcone := cone_eq_singleton_of_mem (G := G) (A := {z | z ∈ H}) huH
    have hmod_eq : (a + (d + b)) % m = (a' + b) % m := by
      rw [← add_assoc, Nat.add_mod, add_cyclicFwd_mod hm_pos, ← Nat.add_mod]
    refine ⟨hu2_nsep, d + b, le_rfl, by omega, ?_⟩
    rw [mem_coneFiber_iff, hcone]; simp [u, hmod_eq]
  refine ⟨hdisj, hcover, hnadj, hu1_mem, hu2_mem, hu1_nsep, hu2_nsep, ?_⟩
  rintro ⟨p⟩
  have hstay : ∀ {x y : ↥sepᶜ} (q : (G.induce sepᶜ).Walk x y),
      (x.1 ∈ {v | v ∉ sep ∧ ∃ r, b ≤ r ∧ r < d ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)}) →
      (y.1 ∈ {v | v ∉ sep ∧ ∃ r, b ≤ r ∧ r < d ∧
        v ∈ coneFiber G {z | z ∈ H} (u ⟨(a + r) % m, Nat.mod_lt _ hm_pos⟩)}) := by
    intro x y q
    induction q with
    | nil => intro hx; exact hx
    | @cons x₁ x₂ y₁ h12 r ih =>
      intro hx₁
      rcases hcover x₂.1 x₂.2 with hs1 | hs2
      · exact ih hs1
      · exact (hnadj x₁.1 hx₁ x₂.1 hs2 h12).elim
  exact Set.disjoint_left.mp hdisj (hstay p hu1_mem) hu2_mem

end HoleClaims

end Papers.arxiv_2602_18317

end
