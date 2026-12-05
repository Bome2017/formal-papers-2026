module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models
public import Papers.arxiv_2609_02701.Defs
public import Papers.arxiv_2609_02701.DoubleCover
public import Papers.arxiv_2609_02701.HomotopyAngle
public import Papers.arxiv_2609_02701.Labelings

/-!
# Concrete Surface Witnesses, Non-Vacuity, and Sharpness

Genuine, non-degenerate combinatorial surface triangulations witnessing non-vacuity and sharpness
for the main results of Jens Harlander and Maizie Quatrone, *Circuit Decompositions for
Triangulations of Surfaces* (`arXiv:2609.02701`), formalized in Lean 4 under standard Lean axioms:

1. **Tetrahedral sphere (`sphereTetrahedron`)**: $3$-divisible combinatorial $2$-sphere admitting
   an explicit Euler $2$-circuit `sphereTetrahedronEulerCircuit`.
2. **Nine-vertex torus (`torusFig1`)**: $3$-divisible combinatorial torus ($\chi = 0$, all degrees
   $6$) with an explicit $3$-circuit decomposition into three length-$6$ circuits and a proof that
   no Euler $2$-circuit exists (`not_exists_isEulerKCircuit_torusFig1`).
3. **Obstructed $12$-vertex torus (`torus12`)**: $3$-divisible oriented combinatorial torus
   ($\chi = 0$, degrees $3, 6, 9$) with an explicit $3$-edge closed walk `torus12ObstructedLoop`
   having $\theta \neq 0 \pmod 3$, proving `thetaHom ≠ 1`, no weak surface labeling, and no
   $2$-circuit decomposition, together with a Hamiltonian closed walk `torus12HamiltonianLoop`
   having $\theta = 0 \pmod 3$ yet admitting no path labeling.
4. **$3$-divisible projective plane (`rp2Div3`)**: $11$-vertex non-orientable closed surface with
   $\chi = 1$ and all vertex degrees divisible by $3$, witnessing joint non-vacuity for the
   non-orientable double-cover theorems.

## Main declarations

- `sphereTetrahedronEulerCircuit`, `isEulerKCircuit_sphereTetrahedron`,
  `isDivisibleInDim_sphereTetrahedron`.
- `torusFig1`, `torusFig1Orient`, `isTorusTriangulation_torusFig1`, `isDivisibleInDim_torusFig1`,
  `torusFig1Circ1`, `torusFig1Circ2`, `torusFig1Circ3`, `isKCircuitDecomposition_torusFig1`,
  `not_exists_isEulerKCircuit_torusFig1`.
- `torus12`, `torus12Orient`, `isTorusTriangulation_torus12`, `isDivisibleInDim_torus12`,
  `torus12ObstructedLoop`, `closedWalkAngleMod3_torus12ObstructedLoop_ne_zero`,
  `thetaHom_torus12_ne_one`, `not_exists_isWeakSurfaceLabeling_torus12`,
  `not_exists_isKCircuitDecomposition_torus12`, `torus12HamiltonianLoop`,
  `closedWalkAngleMod3_torus12HamiltonianLoop`, `not_exists_isPathLabeling_torus12HamiltonianLoop`.
- `rp2Div3`, `isProjectivePlaneTriangulation_rp2Div3`, `isDivisibleInDim_rp2Div3`,
  `isSphereTriangulation_and_divisible_orientableDoubleCover_rp2Div3`.
-/

public section

namespace Papers.arxiv_2609_02701

open AbstractSimplicialComplex PreAbstractSimplicialComplex SimpleGraph

/-! ### 1. Reusable Finite `ofTriangles` Verification Helpers -/

section FiniteSurfaceHelpers

private def triFin {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

private def listTris {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  (L.map triFin).toFinset

private def triHas {n : ℕ} (t : Fin n × Fin n × Fin n) (v : Fin n) : Bool :=
  v == t.1 || v == t.2.1 || v == t.2.2

private def hasEdgeB {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (u w : Fin n) : Bool :=
  u != w && L.any fun t ↦ triHas t u && triHas t w

private def hasDirEdge {n : ℕ} (t : Fin n × Fin n × Fin n) (u v : Fin n) : Bool :=
  (u == t.1 && v == t.2.1) || (u == t.2.1 && v == t.2.2) || (u == t.2.2 && v == t.1)

private def orientOfPos {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (a b c : Fin n) : Bool :=
  L.any fun t ↦
    (a == t.1 && b == t.2.1 && c == t.2.2) ||
    (a == t.2.1 && b == t.2.2 && c == t.1) ||
    (a == t.2.2 && b == t.1 && c == t.2.1)

private def distinctTriSets {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Bool :=
  L.all fun t₁ ↦ L.all fun t₂ ↦
    (t₁ == t₂) || !(triHas t₂ t₁.1 && triHas t₂ t₁.2.1 && triHas t₂ t₁.2.2)

private def dirEdgesDisjoint {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Bool :=
  L.all fun t₁ ↦ L.all fun t₂ ↦
    (t₁ == t₂) || !(hasDirEdge t₂ t₁.1 t₁.2.1 || hasDirEdge t₂ t₁.2.1 t₁.2.2 ||
      hasDirEdge t₂ t₁.2.2 t₁.1)

private def wheelOk {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (v : Fin n) (w : List (Fin n)) :
    Bool :=
  decide (3 ≤ w.length) && decide w.Nodup && w.all (fun x ↦ x != v) &&
  (List.finRange w.length).all (fun i ↦
    let j : Fin w.length := ⟨(i.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    L.any fun t ↦ triHas t v && triHas t w[i] && triHas t w[j]) &&
  L.all fun t ↦ !triHas t v ||
    (List.finRange w.length).any fun i ↦
      let j : Fin w.length := ⟨(i.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      triHas t w[i] && triHas t w[j]

private def overlapOk {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Bool :=
  decide (0 < L.length) &&
  (List.finRange L.length).all fun k ↦
    k.val == 0 || (List.finRange k.val).any fun j ↦
      let t₁ := L[j.val]'(by omega)
      let t₂ := L[k.val]
      triHas t₁ t₂.1 || triHas t₁ t₂.2.1 || triHas t₁ t₂.2.2

private lemma mem_triFin_iff_triHas {n : ℕ} {t : Fin n × Fin n × Fin n} {v : Fin n} :
    v ∈ triFin t ↔ triHas t v = true := by
  simp [triFin, triHas, or_assoc]

private lemma card_triple_fin {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ({a, b, c} : Finset (Fin n)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma cover_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (h : (List.finRange n).all (fun v ↦ L.any fun t ↦ triHas t v) = true) :
    ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t := fun v ↦ by
  obtain ⟨t, htL, htv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h v (List.mem_finRange v))
  exact ⟨triFin t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩),
    mem_triFin_iff_triHas.mpr htv⟩

private lemma card_three_ofList {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (h : L.all (fun t ↦ t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true) :
    ∀ s ∈ listTris L, s.card = 3 := fun s hs ↦ by
  obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  have ht := List.all_eq_true.mp h t htL
  simp only [Bool.and_eq_true, bne_iff_ne] at ht
  exact card_triple_fin ht.1.1 ht.1.2 ht.2

private lemma eq_of_distinctTriSets {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (hdisj : distinctTriSets L = true) {t₁ t₂ : Fin n × Fin n × Fin n}
    (h1 : t₁ ∈ L) (h2 : t₂ ∈ L) (ha : triHas t₂ t₁.1 = true) (hb : triHas t₂ t₁.2.1 = true)
    (hc : triHas t₂ t₁.2.2 = true) : t₁ = t₂ := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hdisj t₁ h1) t₂ h2
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff] at h
  exact h.resolve_right (by simp [ha, hb, hc])

private lemma card_listTris_eq {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (hnodup : L.Nodup) (hdisj : distinctTriSets L = true) : (listTris L).card = L.length := by
  have hm : (L.map triFin).Nodup := hnodup.map_on fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hmem := fun x ↦ Finset.ext_iff.mp heq x
    exact eq_of_distinctTriSets hdisj ht₁ ht₂
      (mem_triFin_iff_triHas.mp ((hmem t₁.1).mp (by simp [triFin])))
      (mem_triFin_iff_triHas.mp ((hmem t₁.2.1).mp (by simp [triFin])))
      (mem_triFin_iff_triHas.mp ((hmem t₁.2.2).mp (by simp [triFin])))
  rw [listTris, List.toFinset_card_of_nodup hm, List.length_map]

private lemma adj_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (u w : Fin n) :
    (ofTriangles (listTris L) hcover).oneSkeleton.Adj u w ↔ hasEdgeB L u w = true := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_ofTriangles_iff]
  simp only [hasEdgeB, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Finset.insert_nonempty,
    true_and, listTris, List.mem_toFinset, List.mem_map, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨_, ⟨t, htL, rfl⟩, hu, hw⟩ ↦
        ⟨t, htL, mem_triFin_iff_triHas.mp hu, mem_triFin_iff_triHas.mp hw⟩,
     fun ⟨t, htL, hu, hw⟩ ↦
        ⟨triFin t, ⟨t, htL, rfl⟩, mem_triFin_iff_triHas.mpr hu, mem_triFin_iff_triHas.mpr hw⟩⟩

private lemma cycNext_ne_self_fin {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    cycNext (by omega : 0 < r) i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [cycNext_val] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · rw [show i.val + 1 = r by omega, Nat.mod_self] at hv; omega

private lemma wheel_spec_of_ok {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (h3 : ∀ s ∈ listTris L, s.card = 3) {v : Fin n} {w : List (Fin n)}
    (hok : wheelOk L v w = true) :
    ∃ (hr : 3 ≤ w.length),
      Function.Injective (fun i : Fin w.length ↦ w[i]) ∧
      (∀ i : Fin w.length, w[i] ≠ v) ∧
      ∀ s : Finset (Fin n), (s ∈ listTris L ∧ v ∈ s) ↔
        ∃ i : Fin w.length, s = {v, w[i], w[cycNext (by omega) i]} := by
  simp only [wheelOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨h3w, hnodup⟩, hnev⟩, hfwd⟩, hbwd⟩ := hok
  have hr0 : 0 < w.length := by omega
  have hinj : Function.Injective (fun i : Fin w.length ↦ w[i]) := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  have hne : ∀ i : Fin w.length, w[i] ≠ v := fun i ↦ hnev w[i] (List.getElem_mem i.isLt)
  have hcard3 (i : Fin w.length) : ({v, w[i], w[cycNext hr0 i]} : Finset (Fin n)).card = 3 :=
    card_triple_fin (hne i).symm (hinj.ne (cycNext_ne_self_fin h3w i).symm) (hne _).symm
  have hwg (i : Fin w.length) :
      w[(⟨(i.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin w.length)] =
        w[cycNext hr0 i] := by
    congr 1; exact Fin.ext (cycNext_val hr0 i).symm
  refine ⟨h3w, hinj, hne, fun s ↦ ⟨fun ⟨hs, hvs⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩⟩
  · obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have htv : triHas t v = true := mem_triFin_iff_triHas.mp hvs
    obtain ⟨i, -, hti, htj⟩ := (hbwd t htL).resolve_left (by simp [htv])
    rw [hwg i] at htj
    refine ⟨i, (Finset.eq_of_subset_of_card_le ?_ (by rw [h3 _ hs, hcard3 i])).symm⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_triFin_iff_triHas]
    exact ⟨htv, hti, htj⟩
  · obtain ⟨t, htL, ⟨htv, hti⟩, htj⟩ := hfwd i (List.mem_finRange i)
    rw [hwg i] at htj
    have hts : triFin t ∈ listTris L := List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩)
    have heq : ({v, w[i], w[cycNext hr0 i]} : Finset (Fin n)) = triFin t :=
      Finset.eq_of_subset_of_card_le
        (by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_triFin_iff_triHas]
          exact ⟨htv, hti, htj⟩)
        (by rw [h3 _ hts, hcard3 i])
    rw [hi, heq]; exact ⟨hts, mem_triFin_iff_triHas.mpr htv⟩

private lemma wheel_isLinkCycle_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (h3 : ∀ s ∈ listTris L, s.card = 3)
    (v : Fin n) (w : List (Fin n)) (hok : wheelOk L v w = true) :
    ((ofTriangles (listTris L) hcover).vertexLink v).IsLinkCycle := by
  obtain ⟨hr, hinj, hne, hwheel⟩ := wheel_spec_of_ok h3 hok
  exact ofTriangles_vertexLink_isLinkCycle_of_wheel hcover h3 hr (fun i ↦ w[i]) hinj hne hwheel

private lemma wheel_isLinkCycleEnum_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (h3 : ∀ s ∈ listTris L, s.card = 3)
    (v : Fin n) (w : List (Fin n)) (hok : wheelOk L v w = true) :
    ∃ hr : 3 ≤ w.length,
      IsLinkCycleEnum (ofTriangles (listTris L) hcover) v hr (fun i ↦ w[i]) := by
  obtain ⟨hr, hinj, hne, hwheel⟩ := wheel_spec_of_ok h3 hok
  have hr0 : 0 < w.length := by omega
  refine ⟨hr, isLinkCycleEnum_iff.mpr ⟨hinj, ?_, ?_⟩⟩
  · ext u; rw [ofTriangles_vertexLink_mem_vertices]
    refine ⟨fun ⟨huv, t, htF, hvt, hut⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := (hwheel t).mp ⟨htF, hvt⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hut
      rcases hut.resolve_left huv with rfl | rfl
      · exact ⟨i, rfl⟩
      · exact ⟨cycNext hr0 i, rfl⟩
    · subst hi
      exact ⟨hne i, _, ((hwheel _).mpr ⟨i, rfl⟩).1, by simp, by simp⟩
  · intro i j
    rw [ofTriangles_vertexLink_adj, cycAdj_iff_eq_next_or_prev hr0]
    have hmem_tri (l x : Fin w.length) :
        w[x] ∈ ({v, w[l], w[cycNext hr0 l]} : Finset (Fin n)) ↔ x = l ∨ x = cycNext hr0 l := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hne x, false_or, hinj.eq_iff]
    refine ⟨fun ⟨hij, _, _, t, htF, hvt, hit, hjt⟩ ↦ ?_, ?_⟩
    · obtain ⟨l, rfl⟩ := (hwheel t).mp ⟨htF, hvt⟩
      rcases (hmem_tri l i).mp hit with h1 | h1 <;> rcases (hmem_tri l j).mp hjt with h2 | h2
      · exact absurd (congrArg (fun k : Fin w.length ↦ w[k]) (h1.trans h2.symm)) hij
      · exact Or.inl (h1 ▸ h2)
      · exact Or.inr (by have hs : i = cycNext hr0 j := h2 ▸ h1; rw [hs, cycPrev_cycNext])
      · exact absurd (congrArg (fun k : Fin w.length ↦ w[k]) (h1.trans h2.symm)) hij
    · rintro (rfl | rfl)
      · exact ⟨hinj.ne (cycNext_ne_self_fin hr i).symm, (hne i).symm, (hne _).symm, _,
          ((hwheel _).mpr ⟨i, rfl⟩).1, by simp, by simp, by simp⟩
      · let l := cycPrev hr0 i
        have hnl : cycNext hr0 l = i := cycNext_cycPrev hr0 i
        refine ⟨hinj.ne (fun h ↦ cycNext_ne_self_fin hr l (hnl.trans h)),
          (hne i).symm, (hne l).symm, _, ((hwheel _).mpr ⟨l, rfl⟩).1, by simp, ?_, by simp [l]⟩
        simp [hnl]

private lemma connected_ofList_overlap {n : ℕ} [NeZero n] (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (hok : overlapOk L = true) :
    (ofTriangles (listTris L) hcover).oneSkeleton.Connected := by
  simp only [overlapOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true] at hok
  obtain ⟨hpos, hstep⟩ := hok
  let R : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun s₁ s₂ ↦ s₁ ∈ listTris L ∧ s₂ ∈ listTris L ∧ (s₁ ∩ s₂).Nonempty
  have hR_symm : ∀ {a b : Finset (Fin n)}, R a b → R b a := fun {a b} ⟨h1, h2, hne⟩ ↦
    ⟨h2, h1, Finset.inter_comm a b ▸ hne⟩
  have hrt_symm : ∀ {a b : Finset (Fin n)},
      Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := fun h ↦
    h.rec .refl fun _ hs ih ↦ (Relation.ReflTransGen.single (hR_symm hs)).trans ih
  have hmemL : ∀ (k : ℕ) (hk : k < L.length), triFin L[k] ∈ listTris L := fun k hk ↦
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨L[k], List.getElem_mem hk, rfl⟩)
  have hreach : ∀ k (hk : k < L.length), Relation.ReflTransGen R (triFin L[0]) (triFin L[k]) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact .refl
      · have h1 := (hstep ⟨k, hk⟩ (List.mem_finRange _)).resolve_left (by simp; omega)
        obtain ⟨j, -, hov⟩ := h1
        have hjk : j.val < k := j.isLt
        refine (ih j.val hjk (by omega)).tail ⟨hmemL j.val (by omega), hmemL k hk, ?_⟩
        rcases hov with (h | h) | h
        · exact ⟨L[k].1, Finset.mem_inter.mpr ⟨mem_triFin_iff_triHas.mpr h, by simp [triFin]⟩⟩
        · exact ⟨L[k].2.1, Finset.mem_inter.mpr ⟨mem_triFin_iff_triHas.mpr h, by simp [triFin]⟩⟩
        · exact ⟨L[k].2.2, Finset.mem_inter.mpr ⟨mem_triFin_iff_triHas.mpr h, by simp [triFin]⟩⟩
  refine ofTriangles_connected_of_overlap hcover inferInstance fun t₁ ht₁ t₂ ht₂ ↦ ?_
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht₁)
  obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht₂)
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hu₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp hu₂
  exact (hrt_symm (hreach k₁ hk₁)).trans (hreach k₂ hk₂)

private lemma closedSurface_ofList {n : ℕ} [NeZero n] (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t)
    (h3 : L.all (fun t ↦ t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true)
    (hov : overlapOk L = true) (wheels : Fin n → List (Fin n))
    (hw : (List.finRange n).all (fun v ↦ wheelOk L v (wheels v)) = true) :
    (ofTriangles (listTris L) hcover).IsClosedSurfaceTriangulation := by
  have hlk : ∀ v : Fin n, ((ofTriangles (listTris L) hcover).vertexLink v).IsLinkCycle := fun v ↦
    wheel_isLinkCycle_ofList L hcover (card_three_ofList h3) v (wheels v)
      (List.all_eq_true.mp hw v (List.mem_finRange v))
  exact isClosedSurfaceTriangulation_iff.mpr
    ⟨isSurfaceTriangulation_iff.mpr ⟨inferInstance, connected_ofList_overlap L hcover hov,
      fun v ↦ Or.inl (hlk v)⟩,
     fun v ↦ isInteriorVertex_iff.mpr (hlk v)⟩

private lemma eulerChar_closed_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t)
    (hclosed : (ofTriangles (listTris L) hcover).IsClosedSurfaceTriangulation)
    (h3 : L.all (fun t ↦ t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true)
    (hnodup : L.Nodup) (hdisj : distinctTriSets L = true) :
    2 * (ofTriangles (listTris L) hcover).eulerChar = 2 * (n : ℤ) - (L.length : ℤ) := by
  have hchi := hclosed.isSurfaceTriangulation.eulerChar_eq
  have h2e := hclosed.two_mul_faceCount_one_eq_three_mul_faceCount_two
  have hf0 : (ofTriangles (listTris L) hcover).faceCount 0 = n := by
    rw [faceCount_zero_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hf2 : (ofTriangles (listTris L) hcover).faceCount 2 = L.length := by
    rw [ofTriangles_faceCount_two hcover (card_three_ofList h3), card_listTris_eq hnodup hdisj]
  omega

private lemma isDivisibleInDim_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t)
    (hclosed : (ofTriangles (listTris L) hcover).IsClosedSurfaceTriangulation)
    (h3 : L.all (fun t ↦ t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true)
    (wheels : Fin n → List (Fin n))
    (hw : (List.finRange n).all (fun v ↦ wheelOk L v (wheels v)) = true)
    (hdvd : (List.finRange n).all (fun v ↦ (wheels v).length % 3 == 0) = true) :
    IsDivisibleInDim (ofTriangles (listTris L) hcover) 3 2 := by
  rw [isDivisibleInDim_three_two_iff hclosed]
  intro v
  obtain ⟨_, hc⟩ := wheel_isLinkCycleEnum_ofList L hcover (card_three_ofList h3) v (wheels v)
    (List.all_eq_true.mp hw v (List.mem_finRange v))
  rw [← hc.card_eq]
  have hmod := beq_iff_eq.mp (List.all_eq_true.mp hdvd v (List.mem_finRange v))
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma orientOfPos_eq_true_iff_of_mem {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (hdisj : distinctTriSets L = true) {t : Fin n × Fin n × Fin n} (ht : t ∈ L)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hset : ({a, b, c} : Finset (Fin n)) = triFin t) :
    orientOfPos L a b c = true ↔
      (a = t.1 ∧ b = t.2.1 ∧ c = t.2.2) ∨
      (a = t.2.1 ∧ b = t.2.2 ∧ c = t.1) ∨
      (a = t.2.2 ∧ b = t.1 ∧ c = t.2.1) := by
  simp only [orientOfPos, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    and_assoc, or_assoc]
  refine ⟨fun ⟨t', ht', hcyc⟩ ↦ ?_, fun h ↦ ⟨t, ht, h⟩⟩
  have heq : t = t' := by
    have hsub : triFin t = {a, b, c} := hset.symm
    have hmem : ∀ x ∈ triFin t, triHas t' x = true := fun x hx ↦ by
      rw [hsub] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hx with rfl | rfl | rfl <;> simp [triHas]
    exact eq_of_distinctTriSets hdisj ht ht'
      (hmem t.1 (by simp [triFin])) (hmem t.2.1 (by simp [triFin])) (hmem t.2.2 (by simp [triFin]))
  subst heq
  exact hcyc

private lemma orientOfPos_eq_hasDirEdge {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (h3 : L.all (fun t ↦ t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true)
    (hdisj : distinctTriSets L = true) {t : Fin n × Fin n × Fin n} (ht : t ∈ L)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hset : ({a, b, c} : Finset (Fin n)) = triFin t) :
    orientOfPos L a b c = hasDirEdge t a b := by
  have htd := List.all_eq_true.mp h3 t ht
  simp only [Bool.and_eq_true, bne_iff_ne] at htd
  obtain ⟨⟨h12, h23⟩, h13⟩ := htd
  have hmem := fun x ↦ Finset.ext_iff.mp hset x
  have ha : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := by simpa [triFin] using (hmem a).mp (by simp)
  have hb : b = t.1 ∨ b = t.2.1 ∨ b = t.2.2 := by simpa [triFin] using (hmem b).mp (by simp)
  have hc : c = t.1 ∨ c = t.2.1 ∨ c = t.2.2 := by simpa [triFin] using (hmem c).mp (by simp)
  apply Bool.eq_iff_iff.mpr
  rw [orientOfPos_eq_true_iff_of_mem hdisj ht hab hbc hac hset]
  simp only [hasDirEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
          | simp [h12, h23, h13, h12.symm, h23.symm, h13.symm]

private lemma hasDirEdge_swap {n : ℕ} {t : Fin n × Fin n × Fin n}
    (h12 : t.1 ≠ t.2.1) (h23 : t.2.1 ≠ t.2.2) (h13 : t.1 ≠ t.2.2) {a b : Fin n} (hab : a ≠ b)
    (ha : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) (hb : b = t.1 ∨ b = t.2.1 ∨ b = t.2.2) :
    hasDirEdge t b a = !hasDirEdge t a b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab
          | simp [hasDirEdge, h12, h23, h13, h12.symm, h23.symm, h13.symm]

private lemma isCombOrientation_orientOfPos {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t)
    (h3 : L.all (fun t ↦ t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true)
    (hdisj : distinctTriSets L = true) (hdir : dirEdgesDisjoint L = true) :
    IsCombOrientation (ofTriangles (listTris L) hcover) (orientOfPos L) := by
  have h3s := card_three_ofList h3
  have hfind : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      (∃ σ ∈ ofTriangles (listTris L) hcover, (σ : Set (Fin n)) = {a, b, c}) →
      ∃ t ∈ L, ({a, b, c} : Finset (Fin n)) = triFin t := fun a b c hab hbc hac ⟨σ, hσ, hset⟩ ↦ by
    have hσeq : σ = {a, b, c} := Finset.coe_inj.mp (by simpa using hset)
    subst hσeq
    obtain ⟨-, s, hs, hsub⟩ := mem_ofTriangles_iff.mp hσ
    obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact ⟨t, htL, Finset.eq_of_subset_of_card_le hsub
      (by rw [h3s _ hs, card_triple_fin hab hbc hac])⟩
  refine isCombOrientation_iff.mpr ⟨fun a b c hab hbc hac hmem ↦ ?_,
    fun a b c d hab hac hbc had hbd hcd hmem1 hmem2 ↦ ?_⟩
  · obtain ⟨t, ht, hset⟩ := hfind a b c hab hbc hac hmem
    have htd := List.all_eq_true.mp h3 t ht
    simp only [Bool.and_eq_true, bne_iff_ne] at htd
    obtain ⟨⟨h12, h23⟩, h13⟩ := htd
    have hset_bac : ({b, a, c} : Finset (Fin n)) = triFin t :=
      (show ({b, a, c} : Finset (Fin n)) = {a, b, c} by ext x; simp; tauto).trans hset
    have hset_acb : ({a, c, b} : Finset (Fin n)) = triFin t :=
      (show ({a, c, b} : Finset (Fin n)) = {a, b, c} by ext x; simp; tauto).trans hset
    rw [orientOfPos_eq_hasDirEdge h3 hdisj ht hab hbc hac hset,
      orientOfPos_eq_hasDirEdge h3 hdisj ht hab.symm hac hbc hset_bac,
      orientOfPos_eq_hasDirEdge h3 hdisj ht hac hbc.symm hab hset_acb]
    have hmem' := fun x ↦ Finset.ext_iff.mp hset x
    have ha : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := by simpa [triFin] using (hmem' a).mp (by simp)
    have hb : b = t.1 ∨ b = t.2.1 ∨ b = t.2.2 := by simpa [triFin] using (hmem' b).mp (by simp)
    have hc : c = t.1 ∨ c = t.2.1 ∨ c = t.2.2 := by simpa [triFin] using (hmem' c).mp (by simp)
    refine ⟨hasDirEdge_swap h12 h23 h13 hab ha hb, ?_⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
            | simp [hasDirEdge, h12, h23, h13, h12.symm, h23.symm, h13.symm]
  · obtain ⟨t₁, ht₁, hset₁⟩ := hfind a b c hab hbc hac hmem1
    obtain ⟨t₂, ht₂, hset₂⟩ := hfind a b d hab hbd had hmem2
    have htne : t₁ ≠ t₂ := fun heq ↦ by
      subst heq
      have hcd' : c ∈ ({a, b, d} : Finset (Fin n)) := by rw [hset₂, ← hset₁]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcd'
      rcases hcd' with rfl | rfl | rfl <;> [exact hac rfl; exact hbc rfl; exact hcd rfl]
    rw [orientOfPos_eq_hasDirEdge h3 hdisj ht₁ hab hbc hac hset₁,
      orientOfPos_eq_hasDirEdge h3 hdisj ht₂ hab hbd had hset₂]
    have hnod := List.all_eq_true.mp (List.all_eq_true.mp hdir t₁ ht₁) t₂ ht₂
    simp only [Bool.or_eq_true, beq_iff_eq, htne, false_or, Bool.not_eq_true',
      Bool.or_eq_false_iff] at hnod
    have hno_both (u v : Fin n) (h1 : hasDirEdge t₁ u v = true) (h2 : hasDirEdge t₂ u v = true) :
        False := by
      simp only [hasDirEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · rw [hnod.1.1] at h2; cases h2
      · rw [hnod.1.2] at h2; cases h2
      · rw [hnod.2] at h2; cases h2
    have hmem₁ := fun x ↦ Finset.ext_iff.mp hset₁ x
    have hmem₂ := fun x ↦ Finset.ext_iff.mp hset₂ x
    have ha₁ : a = t₁.1 ∨ a = t₁.2.1 ∨ a = t₁.2.2 := by simpa [triFin] using (hmem₁ a).mp (by simp)
    have hb₁ : b = t₁.1 ∨ b = t₁.2.1 ∨ b = t₁.2.2 := by simpa [triFin] using (hmem₁ b).mp (by simp)
    have ha₂ : a = t₂.1 ∨ a = t₂.2.1 ∨ a = t₂.2.2 := by simpa [triFin] using (hmem₂ a).mp (by simp)
    have hb₂ : b = t₂.1 ∨ b = t₂.2.1 ∨ b = t₂.2.2 := by simpa [triFin] using (hmem₂ b).mp (by simp)
    have htd₁ := List.all_eq_true.mp h3 t₁ ht₁
    have htd₂ := List.all_eq_true.mp h3 t₂ ht₂
    simp only [Bool.and_eq_true, bne_iff_ne] at htd₁ htd₂
    intro heq
    cases hval : hasDirEdge t₁ a b
    · have hba₁ : hasDirEdge t₁ b a = true := by
        rw [hasDirEdge_swap htd₁.1.1 htd₁.1.2 htd₁.2 hab ha₁ hb₁, hval]; rfl
      have hba₂ : hasDirEdge t₂ b a = true := by
        rw [hasDirEdge_swap htd₂.1.1 htd₂.1.2 htd₂.2 hab ha₂ hb₂, ← heq, hval]; rfl
      exact hno_both b a hba₁ hba₂
    · exact hno_both a b hval (heq.symm.trans hval)

private lemma wheel_isOrientedLinkEnum_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t)
    (h3 : L.all (fun t ↦ t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true)
    (v : Fin n) (w : List (Fin n)) (hok : wheelOk L v w = true)
    (hori : (List.finRange w.length).all (fun i ↦
      let j : Fin w.length := ⟨(i.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      orientOfPos L v w[i] w[j]) = true) :
    ∃ hr : 3 ≤ w.length,
      IsOrientedLinkEnum (ofTriangles (listTris L) hcover) (orientOfPos L) v hr (fun i ↦ w[i]) := by
  obtain ⟨hr, hc⟩ := wheel_isLinkCycleEnum_ofList L hcover (card_three_ofList h3) v w hok
  obtain ⟨h1, h2, h3'⟩ := isLinkCycleEnum_iff.mp hc
  refine ⟨hr, isOrientedLinkEnum_iff.mpr ⟨h1, h2, h3', fun i ↦ ?_⟩⟩
  have hwg : w[cycNext (by omega : 0 < w.length) i] =
      w[(⟨(i.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin w.length)] := by
    congr 1; exact Fin.ext (cycNext_val (by omega) i)
  rw [hwg]
  exact List.all_eq_true.mp hori i (List.mem_finRange i)

private lemma window2_eq_triple_fin {n : ℕ} (c : CyclicVertexSeq (Fin n)) (i : Fin c.len) :
    c.window 2 i = {c.vert i, c.vert (c.step i 1), c.vert (c.step i 2)} := by
  ext x
  simp only [CyclicVertexSeq.mem_window_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ?_, ?_⟩
  · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl (by simpa using h.symm)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

end FiniteSurfaceHelpers

/-! ### 2. Witness 1: The $3$-Divisible Tetrahedral Sphere with an Euler $2$-Circuit -/

section SphereTetrahedronWitness

/-- Explicit Euler $2$-circuit `0 1 2 3` on `sphereTetrahedron` with sliding $2$-windows
`{0, 1, 2}`, `{1, 2, 3}`, `{2, 3, 0}`, and `{3, 0, 1}`. -/
@[expose] def sphereTetrahedronEulerCircuit : CyclicVertexSeq (Fin 4) where
  len := 4
  len_pos := by decide
  vert i := i

private lemma sphereTetrahedronEulerCircuit_window (i : Fin sphereTetrahedronEulerCircuit.len) :
    sphereTetrahedronEulerCircuit.window 2 i =
      {i, ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩,
        ⟨(i.val + 2) % 4, Nat.mod_lt _ (by decide)⟩} :=
  window2_eq_triple_fin sphereTetrahedronEulerCircuit i

/-- `sphereTetrahedronEulerCircuit` is an Euler $2$-circuit of `sphereTetrahedron`. -/
theorem isEulerKCircuit_sphereTetrahedron :
    IsEulerKCircuit sphereTetrahedron 2 sphereTetrahedronEulerCircuit := by
  rw [isEulerKCircuit_iff_all_simplices, isKCircuit_iff]
  have hdim : ((2 : ℕ) : WithBot ℕ∞) ≤ sphereTetrahedron.dimension := by
    have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ sphereTetrahedron := by
      rw [sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]; decide
    have hle := sphereTetrahedron.le_dimension hmem
    simpa using hle
  refine ⟨⟨hdim, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun σ hσ hcard ↦ ?_⟩
  · rw [sphereTetrahedronEulerCircuit_window i, sphereTetrahedron_def,
      mem_standardSuccSimplexBoundary_iff]
    fin_cases i <;> decide
  · rw [sphereTetrahedronEulerCircuit_window i, sphereTetrahedronEulerCircuit_window j] at hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  · have hcomp : (Finset.univ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ, Fintype.card_fin,
        hcard]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp
    have hσ_eq : σ = Finset.univ.erase x := by
      ext y
      have hy : y ∈ Finset.univ \ σ ↔ y = x := by rw [hx, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h hxy ↦ hy.mpr hxy h, fun h ↦ by_contra fun hn ↦ h (hy.mp hn)⟩
    subst hσ_eq
    fin_cases x
    · exact ⟨⟨1, by decide⟩, by rw [sphereTetrahedronEulerCircuit_window]; decide⟩
    · exact ⟨⟨2, by decide⟩, by rw [sphereTetrahedronEulerCircuit_window]; decide⟩
    · exact ⟨⟨3, by decide⟩, by rw [sphereTetrahedronEulerCircuit_window]; decide⟩
    · exact ⟨⟨0, by decide⟩, by rw [sphereTetrahedronEulerCircuit_window]; decide⟩

/-- `sphereTetrahedron` is $3$-divisible in dimension $2$. -/
theorem isDivisibleInDim_sphereTetrahedron : IsDivisibleInDim sphereTetrahedron 3 2 :=
  (isEulerKCircuit_iff.mp isEulerKCircuit_sphereTetrahedron).isDivisibleInDim_succ (Set.toFinite _)

end SphereTetrahedronWitness

/-! ### 3. Witness 2: Nine-Vertex Torus with a $3$-Circuit Decomposition and No Euler $2$-Circuit
-/

section TorusFig1Witness

private def torusFig1List : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 4), (0, 5, 1), (0, 2, 3), (0, 8, 2), (0, 3, 5), (0, 4, 8),
   (1, 6, 2), (1, 2, 7), (1, 7, 4), (1, 5, 6), (2, 6, 3), (2, 8, 7),
   (3, 6, 4), (3, 4, 7), (3, 7, 5), (4, 6, 8), (5, 8, 6), (5, 7, 8)]

private def torusFig1Wheels : Fin 9 → List (Fin 9) :=
  ![[1, 4, 8, 2, 3, 5], [0, 5, 6, 2, 7, 4], [0, 8, 7, 1, 6, 3],
    [0, 2, 6, 4, 7, 5], [0, 1, 7, 3, 6, 8], [0, 3, 7, 8, 6, 1],
    [1, 5, 8, 4, 3, 2], [1, 2, 8, 5, 3, 4], [0, 4, 6, 5, 7, 2]]

/-- The nine-vertex, $18$-triangle torus triangulation generated by the three length-$6$ circuits
`105374(10)`, `216587(21)`, and `023648(02)`. -/
def torusFig1 : AbstractSimplicialComplex (Fin 9) :=
  ofTriangles (listTris torusFig1List) (cover_ofList torusFig1List (by decide))

/-- Explicit combinatorial orientation on `torusFig1`. -/
def torusFig1Orient : Fin 9 → Fin 9 → Fin 9 → Bool :=
  orientOfPos torusFig1List

/-- First length-$6$ circuit `105374` of `torusFig1`. -/
@[expose] def torusFig1Circ1 : CyclicVertexSeq (Fin 9) where
  len := 6
  len_pos := by decide
  vert := ![1, 0, 5, 3, 7, 4]

/-- Second length-$6$ circuit `216587` of `torusFig1`. -/
@[expose] def torusFig1Circ2 : CyclicVertexSeq (Fin 9) where
  len := 6
  len_pos := by decide
  vert := ![2, 1, 6, 5, 8, 7]

/-- Third length-$6$ circuit `023648` of `torusFig1`. -/
@[expose] def torusFig1Circ3 : CyclicVertexSeq (Fin 9) where
  len := 6
  len_pos := by decide
  vert := ![0, 2, 3, 6, 4, 8]

/-- `torusFig1` is a closed surface triangulation. -/
theorem isClosedSurfaceTriangulation_torusFig1 : torusFig1.IsClosedSurfaceTriangulation :=
  closedSurface_ofList torusFig1List _ (by decide) (by decide) torusFig1Wheels (by decide)

/-- `torusFig1Orient` is a combinatorial orientation of `torusFig1`. -/
theorem isCombOrientation_torusFig1Orient : IsCombOrientation torusFig1 torusFig1Orient :=
  isCombOrientation_orientOfPos torusFig1List _ (by decide) (by decide) (by decide)

/-- `torusFig1` is a combinatorial torus triangulation ($\chi = 9 - 27 + 18 = 0$). -/
theorem isTorusTriangulation_torusFig1 : torusFig1.IsTorusTriangulation := by
  refine isTorusTriangulation_iff.mpr ⟨isClosedSurfaceTriangulation_torusFig1,
    (isCombinatoriallyOrientable_iff_exists_isCombOrientation _).mpr
      ⟨torusFig1Orient, isCombOrientation_torusFig1Orient⟩, ?_⟩
  have h2 : 2 * torusFig1.eulerChar = 2 * (9 : ℤ) - (torusFig1List.length : ℤ) :=
    eulerChar_closed_ofList torusFig1List _ isClosedSurfaceTriangulation_torusFig1
      (by decide) (by decide) (by decide)
  have hlen : torusFig1List.length = 18 := rfl
  rw [hlen] at h2; omega

/-- `torusFig1` is $3$-divisible in dimension $2$ (every vertex has degree $6$). -/
theorem isDivisibleInDim_torusFig1 : IsDivisibleInDim torusFig1 3 2 :=
  isDivisibleInDim_ofList torusFig1List _ isClosedSurfaceTriangulation_torusFig1
    (by decide) torusFig1Wheels (by decide) (by decide)

private lemma torusFig1_dim_ge_two : ((2 : ℕ) : WithBot ℕ∞) ≤ torusFig1.dimension := by
  have hmem : ({0, 1, 4} : Finset (Fin 9)) ∈ torusFig1 :=
    mem_ofTriangles_iff.mpr ⟨by decide, {0, 1, 4}, by decide, Finset.Subset.rfl⟩
  have hle := torusFig1.le_dimension hmem
  simpa using hle

private lemma torusFig1_circ_mem_card (c : CyclicVertexSeq (Fin 9))
    (hchk : (List.finRange c.len).all (fun i ↦
      let a := c.vert i
      let b := c.vert (c.step i 1)
      let d := c.vert (c.step i 2)
      a != b && b != d && a != d &&
        torusFig1List.any fun t ↦ triHas t a && triHas t b && triHas t d) = true)
    (hinj : (List.finRange c.len).all (fun i ↦ (List.finRange c.len).all fun j ↦
      i == j || !(triHas (c.vert j, c.vert (c.step j 1), c.vert (c.step j 2)) (c.vert i) &&
        triHas (c.vert j, c.vert (c.step j 1), c.vert (c.step j 2)) (c.vert (c.step i 1)) &&
        triHas (c.vert j, c.vert (c.step j 1), c.vert (c.step j 2)) (c.vert (c.step i 2)))) =
      true) :
    IsKCircuit torusFig1 2 c := by
  refine isKCircuit_iff.mpr ⟨torusFig1_dim_ge_two, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hi
    obtain ⟨⟨⟨hab, hbd⟩, had⟩, t, htL, ⟨hta, htb⟩, htd⟩ := hi
    rw [window2_eq_triple_fin]
    refine ⟨mem_ofTriangles_iff.mpr ⟨by simp, triFin t,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩),
      by simp [Finset.insert_subset_iff, mem_triFin_iff_triHas, hta, htb, htd]⟩,
      card_triple_fin hab hbd had⟩
  · have h := List.all_eq_true.mp (List.all_eq_true.mp hinj i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff] at h
    refine h.resolve_right fun hnot ↦ ?_
    rw [window2_eq_triple_fin, window2_eq_triple_fin] at hij
    have hm := fun x ↦ Finset.ext_iff.mp hij x
    have h1 : triHas (c.vert j, c.vert (c.step j 1), c.vert (c.step j 2)) (c.vert i) = true :=
      mem_triFin_iff_triHas.mp ((hm _).mp (by simp))
    have h2 : triHas (c.vert j, c.vert (c.step j 1), c.vert (c.step j 2))
        (c.vert (c.step i 1)) = true := mem_triFin_iff_triHas.mp ((hm _).mp (by simp))
    have h3 : triHas (c.vert j, c.vert (c.step j 1), c.vert (c.step j 2))
        (c.vert (c.step i 2)) = true := mem_triFin_iff_triHas.mp ((hm _).mp (by simp))
    simp [h1, h2, h3] at hnot

/-- The three length-$6$ circuits `torusFig1Circ1`, `torusFig1Circ2`, `torusFig1Circ3` form a
$2$-circuit decomposition of `torusFig1`. -/
theorem isKCircuitDecomposition_torusFig1 :
    IsKCircuitDecomposition torusFig1 2 {torusFig1Circ1, torusFig1Circ2, torusFig1Circ3} := by
  have hc1 : IsKCircuit torusFig1 2 torusFig1Circ1 :=
    torusFig1_circ_mem_card torusFig1Circ1 (by decide) (by decide)
  have hc2 : IsKCircuit torusFig1 2 torusFig1Circ2 :=
    torusFig1_circ_mem_card torusFig1Circ2 (by decide) (by decide)
  have hc3 : IsKCircuit torusFig1 2 torusFig1Circ3 :=
    torusFig1_circ_mem_card torusFig1Circ3 (by decide) (by decide)
  have hdisj (c₁ c₂ : CyclicVertexSeq (Fin 9)) (h : (List.finRange c₁.len).all (fun i ↦
      (List.finRange c₂.len).all fun j ↦
        let t := (c₂.vert j, c₂.vert (c₂.step j 1), c₂.vert (c₂.step j 2))
        !(triHas t (c₁.vert i) && triHas t (c₁.vert (c₁.step i 1)) &&
          triHas t (c₁.vert (c₁.step i 2)))) = true)
      (σ : Finset (Fin 9)) (h1 : σ ∈ Set.range (c₁.window 2))
      (h2 : σ ∈ Set.range (c₂.window 2)) : False := by
    obtain ⟨i, rfl⟩ := h1; obtain ⟨j, hj⟩ := h2
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j
      (List.mem_finRange j)
    rw [window2_eq_triple_fin, window2_eq_triple_fin] at hj
    have hm := fun x ↦ Finset.ext_iff.mp hj.symm x
    have ha : triHas (c₂.vert j, c₂.vert (c₂.step j 1), c₂.vert (c₂.step j 2)) (c₁.vert i) = true :=
      mem_triFin_iff_triHas.mp ((hm _).mp (by simp))
    have hb : triHas (c₂.vert j, c₂.vert (c₂.step j 1), c₂.vert (c₂.step j 2))
        (c₁.vert (c₁.step i 1)) = true := mem_triFin_iff_triHas.mp ((hm _).mp (by simp))
    have hc : triHas (c₂.vert j, c₂.vert (c₂.step j 1), c₂.vert (c₂.step j 2))
        (c₁.vert (c₁.step i 2)) = true := mem_triFin_iff_triHas.mp ((hm _).mp (by simp))
    simp [ha, hb, hc] at hchk
  have h12d := hdisj torusFig1Circ1 torusFig1Circ2 (by decide)
  have h13d := hdisj torusFig1Circ1 torusFig1Circ3 (by decide)
  have h23d := hdisj torusFig1Circ2 torusFig1Circ3 (by decide)
  have hcov : torusFig1List.all (fun t ↦
      ((List.finRange 6).any fun i ↦
        triHas t (torusFig1Circ1.vert i) && triHas t (torusFig1Circ1.vert (torusFig1Circ1.step i 1))
          && triHas t (torusFig1Circ1.vert (torusFig1Circ1.step i 2))) ||
      ((List.finRange 6).any fun i ↦
        triHas t (torusFig1Circ2.vert i) && triHas t (torusFig1Circ2.vert (torusFig1Circ2.step i 1))
          && triHas t (torusFig1Circ2.vert (torusFig1Circ2.step i 2))) ||
      ((List.finRange 6).any fun i ↦
        triHas t (torusFig1Circ3.vert i) && triHas t (torusFig1Circ3.vert (torusFig1Circ3.step i 1))
          && triHas t (torusFig1Circ3.vert (torusFig1Circ3.step i 2)))) = true := by decide
  refine isKCircuitDecomposition_iff.mpr ⟨torusFig1_dim_ge_two, fun c hc ↦ ?_, fun σ hσ hcard ↦ ?_⟩
  · rcases hc with rfl | rfl | rfl <;> assumption
  · obtain ⟨-, s, hs, hsub⟩ := mem_ofTriangles_iff.mp hσ
    have hσs : σ = s := Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard, card_three_ofList (by decide) s hs])
    subst hσs
    obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have ht := List.all_eq_true.mp hcov t htL
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at ht
    have hmk (c : CyclicVertexSeq (Fin 9)) (hc : IsKCircuit torusFig1 2 c) (i : Fin c.len)
        (ha : triHas t (c.vert i) = true) (hb : triHas t (c.vert (c.step i 1)) = true)
        (hd : triHas t (c.vert (c.step i 2)) = true) : triFin t ∈ Set.range (c.window 2) := by
      refine ⟨i, Finset.eq_of_subset_of_card_le ?_
        (by rw [hc.window_card i, card_three_ofList (by decide) _ hs])⟩
      rw [window2_eq_triple_fin]
      simp [Finset.insert_subset_iff, mem_triFin_iff_triHas, ha, hb, hd]
    rcases ht with (⟨i, -, ⟨ha, hb⟩, hd⟩ | ⟨i, -, ⟨ha, hb⟩, hd⟩) | ⟨i, -, ⟨ha, hb⟩, hd⟩
    · have hm := hmk torusFig1Circ1 hc1 i ha hb hd
      refine ⟨torusFig1Circ1, ⟨Or.inl rfl, hm⟩, fun c' ⟨hc', h'⟩ ↦ ?_⟩
      rcases hc' with rfl | rfl | rfl
      · rfl
      · exact (h12d _ hm h').elim
      · exact (h13d _ hm h').elim
    · have hm := hmk torusFig1Circ2 hc2 i ha hb hd
      refine ⟨torusFig1Circ2, ⟨Or.inr (Or.inl rfl), hm⟩, fun c' ⟨hc', h'⟩ ↦ ?_⟩
      rcases hc' with rfl | rfl | rfl
      · exact (h12d _ h' hm).elim
      · rfl
      · exact (h23d _ hm h').elim
    · have hm := hmk torusFig1Circ3 hc3 i ha hb hd
      refine ⟨torusFig1Circ3, ⟨Or.inr (Or.inr rfl), hm⟩, fun c' ⟨hc', h'⟩ ↦ ?_⟩
      rcases hc' with rfl | rfl | rfl
      · exact (h13d _ h' hm).elim
      · exact (h23d _ h' hm).elim
      · rfl

private def torusFig1Next (a b d : Fin 9) : Fin 9 :=
  ((List.finRange 9).find? fun x ↦
    x != a && x != b && x != d &&
      torusFig1List.any fun t ↦ triHas t b && triHas t d && triHas t x).getD 0

private def torusFig1Step (p : Fin 9 × Fin 9 × Fin 9) : Fin 9 × Fin 9 × Fin 9 :=
  (p.2.1, p.2.2, torusFig1Next p.1 p.2.1 p.2.2)

/-- `torusFig1` admits no Euler $2$-circuit: every $2$-circuit containing the triangle `{0, 1, 5}`
closes after $6$ steps, whereas `torusFig1` has $18$ triangles. -/
theorem not_exists_isEulerKCircuit_torusFig1 : ¬ ∃ c, IsEulerKCircuit torusFig1 2 c := by
  rintro ⟨c, hc⟩
  obtain ⟨hcirc, hall⟩ := isEulerKCircuit_iff_all_simplices.mp hc
  have hlen18 : 18 ≤ c.len := by
    have hsub : listTris torusFig1List ⊆ Finset.univ.image (c.window 2) := fun s hs ↦ by
      have hcard := card_three_ofList (by decide) s hs
      have hmem : s ∈ torusFig1 := mem_ofTriangles_iff.mpr
        ⟨Finset.card_pos.mp (by omega), s, hs, Finset.Subset.rfl⟩
      obtain ⟨i, hi⟩ := hall s hmem hcard
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hle := Finset.card_le_card hsub
    rw [card_listTris_eq (by decide) (by decide)] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  have huniq : torusFig1List.all (fun t ↦
      let vs := [t.1, t.2.1, t.2.2]
      vs.all fun a ↦ vs.all fun b ↦ vs.all fun d ↦
        (a == b || b == d || a == d) ||
        (List.finRange 9).all fun x ↦
          !(x != a && x != b && x != d &&
            torusFig1List.any fun s ↦ triHas s b && triHas s d && triHas s x) ||
          (x == torusFig1Next a b d)) = true := by decide
  have hstep : ∀ i : Fin c.len,
      (c.vert (c.step i 1), c.vert (c.step i 2), c.vert (c.step i 3)) =
        torusFig1Step (c.vert i, c.vert (c.step i 1), c.vert (c.step i 2)) := fun i ↦ by
    have hne01 : c.vert i ≠ c.vert (c.step i 1) := fun h ↦
      (by decide : (0 : ℕ) ≠ 1) (hcirc.step_injOn i (by decide) (by decide) (by simpa using h))
    have hne12 : c.vert (c.step i 1) ≠ c.vert (c.step i 2) := fun h ↦
      (by decide : (1 : ℕ) ≠ 2) (hcirc.step_injOn i (by decide) (by decide) h)
    have hne02 : c.vert i ≠ c.vert (c.step i 2) := fun h ↦
      (by decide : (0 : ℕ) ≠ 2) (hcirc.step_injOn i (by decide) (by decide) (by simpa using h))
    have hne31 : c.vert (c.step i 3) ≠ c.vert (c.step i 1) := fun h ↦
      (by decide : (2 : ℕ) ≠ 0) (hcirc.step_injOn (c.step i 1) (by decide) (by decide)
        (by simpa [CyclicVertexSeq.step_add] using h))
    have hne32 : c.vert (c.step i 3) ≠ c.vert (c.step i 2) := fun h ↦
      (by decide : (2 : ℕ) ≠ 1) (hcirc.step_injOn (c.step i 1) (by decide) (by decide)
        (by simpa [CyclicVertexSeq.step_add] using h))
    have hne30 : c.vert (c.step i 3) ≠ c.vert i := fun h ↦ by
      have hw : c.window 2 (c.step i 1) = c.window 2 i := by
        rw [window2_eq_triple_fin, window2_eq_triple_fin, CyclicVertexSeq.step_add,
          CyclicVertexSeq.step_add, show (1 + 1 : ℕ) = 2 by rfl, show (1 + 2 : ℕ) = 3 by rfl, h]
        ext z; simp; tauto
      have hi1 := congrArg Fin.val (hcirc.window_injective hw)
      simp only [CyclicVertexSeq.step_val] at hi1
      have hi_lt := i.isLt
      by_cases hlt : i.val + 1 < c.len
      · rw [Nat.mod_eq_of_lt hlt] at hi1; omega
      · rw [show i.val + 1 = c.len by omega, Nat.mod_self] at hi1; omega
    obtain ⟨-, s₁, hs₁, hsub₁⟩ := mem_ofTriangles_iff.mp (hcirc.window_mem i)
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₁)
    obtain ⟨-, s₂, hs₂, hsub₂⟩ := mem_ofTriangles_iff.mp (hcirc.window_mem (c.step i 1))
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₂)
    have hmem_v (x : Fin 9) (hx : x ∈ c.window 2 i) : x ∈ [t₁.1, t₁.2.1, t₁.2.2] := by
      simpa [triFin] using hsub₁ hx
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp huniq t₁ ht₁)
      (c.vert i) (hmem_v _ (by simpa using c.vert_step_mem_window 2 i (by decide : 0 < 3))))
      (c.vert (c.step i 1)) (hmem_v _ (c.vert_step_mem_window 2 i (by decide : 1 < 3))))
      (c.vert (c.step i 2)) (hmem_v _ (c.vert_step_mem_window 2 i (by decide : 2 < 3)))
    simp only [Bool.or_eq_true, beq_iff_eq, hne01, hne12, hne02, or_self, false_or,
      List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at h1
    have h2 := (h1 (c.vert (c.step i 3)) (List.mem_finRange _)).resolve_left (by
      have hm1 : triHas t₂ (c.vert (c.step i 1)) = true := mem_triFin_iff_triHas.mp
        (hsub₂ (by simpa [CyclicVertexSeq.step_add] using
          c.vert_step_mem_window 2 (c.step i 1) (by decide : 0 < 3)))
      have hm2 : triHas t₂ (c.vert (c.step i 2)) = true := mem_triFin_iff_triHas.mp
        (hsub₂ (by simpa [CyclicVertexSeq.step_add] using
          c.vert_step_mem_window 2 (c.step i 1) (by decide : 1 < 3)))
      have hm3 : triHas t₂ (c.vert (c.step i 3)) = true := mem_triFin_iff_triHas.mp
        (hsub₂ (by simpa [CyclicVertexSeq.step_add] using
          c.vert_step_mem_window 2 (c.step i 1) (by decide : 2 < 3)))
      have hany : (torusFig1List.any fun s ↦ triHas s (c.vert (c.step i 1)) &&
          triHas s (c.vert (c.step i 2)) && triHas s (c.vert (c.step i 3))) = true :=
        List.any_eq_true.mpr ⟨t₂, ht₂, by simp [hm1, hm2, hm3]⟩
      simp [hne30, hne31, hne32, hany])
    exact Prod.ext rfl (Prod.ext rfl h2)
  have hiter : ∀ (i : Fin c.len) (r : ℕ),
      (c.vert (c.step i r), c.vert (c.step i (r + 1)), c.vert (c.step i (r + 2))) =
        torusFig1Step^[r] (c.vert i, c.vert (c.step i 1), c.vert (c.step i 2)) := fun i r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ← ih]
      simpa only [CyclicVertexSeq.step_add] using hstep (c.step i r)
  have htri015 : ({0, 1, 5} : Finset (Fin 9)) ∈ torusFig1 :=
    mem_ofTriangles_iff.mpr ⟨by decide, triFin (0, 5, 1), by decide, by decide⟩
  obtain ⟨i₀, hi₀⟩ := hall {0, 1, 5} htri015 (by decide)
  have hper6 : ([(0, 1, 5), (0, 5, 1), (1, 0, 5), (1, 5, 0), (5, 0, 1), (5, 1, 0)] :
      List (Fin 9 × Fin 9 × Fin 9)).all (fun p ↦ torusFig1Step^[6] p == p) = true := by decide
  have hp_mem : (c.vert i₀, c.vert (c.step i₀ 1), c.vert (c.step i₀ 2)) ∈
      ([(0, 1, 5), (0, 5, 1), (1, 0, 5), (1, 5, 0), (5, 0, 1), (5, 1, 0)] :
        List (Fin 9 × Fin 9 × Fin 9)) := by
    rw [window2_eq_triple_fin] at hi₀
    have hm := fun x ↦ Finset.ext_iff.mp hi₀ x
    have ha : c.vert i₀ = 0 ∨ c.vert i₀ = 1 ∨ c.vert i₀ = 5 := by simpa using (hm _).mp (by simp)
    have hb : c.vert (c.step i₀ 1) = 0 ∨ c.vert (c.step i₀ 1) = 1 ∨ c.vert (c.step i₀ 1) = 5 := by
      simpa using (hm _).mp (by simp)
    have hd : c.vert (c.step i₀ 2) = 0 ∨ c.vert (c.step i₀ 2) = 1 ∨ c.vert (c.step i₀ 2) = 5 := by
      simpa using (hm _).mp (by simp)
    have h01 : c.vert i₀ ≠ c.vert (c.step i₀ 1) := fun h ↦
      (by decide : (0 : ℕ) ≠ 1) (hcirc.step_injOn i₀ (by decide) (by decide) (by simpa using h))
    have h12 : c.vert (c.step i₀ 1) ≠ c.vert (c.step i₀ 2) := fun h ↦
      (by decide : (1 : ℕ) ≠ 2) (hcirc.step_injOn i₀ (by decide) (by decide) h)
    have h02 : c.vert i₀ ≠ c.vert (c.step i₀ 2) := fun h ↦
      (by decide : (0 : ℕ) ≠ 2) (hcirc.step_injOn i₀ (by decide) (by decide) (by simpa using h))
    rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;>
      rcases hd with h3 | h3 | h3 <;>
      first | exact absurd (h1.trans h2.symm) h01 | exact absurd (h2.trans h3.symm) h12
            | exact absurd (h1.trans h3.symm) h02 | (rw [h1, h2, h3]; decide)
  have h6 := (hiter i₀ 6).trans (beq_iff_eq.mp (List.all_eq_true.mp hper6 _ hp_mem))
  have hw6 : c.window 2 (c.step i₀ 6) = c.window 2 i₀ := by
    rw [window2_eq_triple_fin, window2_eq_triple_fin, CyclicVertexSeq.step_add,
      CyclicVertexSeq.step_add]
    simp only [Prod.mk.injEq] at h6
    rw [h6.1, h6.2.1, h6.2.2]
  have hi6 := congrArg Fin.val (hcirc.window_injective hw6)
  simp only [CyclicVertexSeq.step_val] at hi6
  have hi₀_lt := i₀.isLt
  by_cases hsum : i₀.val + 6 < c.len
  · rw [Nat.mod_eq_of_lt hsum] at hi6; omega
  · rw [show i₀.val + 6 = (i₀.val + 6 - c.len) + c.len by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hi6; omega

end TorusFig1Witness

/-! ### 4. Witness 3: Obstructed $12$-Vertex Torus and Counterexample to the Literal Converse of
    Path-Labeling -/

section Torus12Witness

private def torus12List : List (Fin 12 × Fin 12 × Fin 12) :=
  [(0, 2, 4), (0, 11, 2), (0, 5, 3), (0, 3, 7), (0, 4, 5), (0, 7, 11),
   (1, 5, 4), (1, 4, 8), (1, 9, 5), (1, 7, 9), (1, 11, 7), (1, 8, 11),
   (2, 7, 4), (2, 9, 7), (2, 10, 9), (2, 11, 10), (3, 5, 7), (4, 7, 8),
   (5, 9, 6), (5, 6, 10), (5, 8, 7), (5, 10, 8), (6, 9, 10), (8, 10, 11)]

private def torus12Wheels : Fin 12 → List (Fin 12) :=
  ![[2, 4, 5, 3, 7, 11], [4, 8, 11, 7, 9, 5], [0, 11, 10, 9, 7, 4], [0, 5, 7],
    [0, 2, 7, 8, 1, 5], [0, 4, 1, 9, 6, 10, 8, 7, 3], [5, 9, 10],
    [0, 3, 5, 8, 4, 2, 9, 1, 11], [1, 4, 7, 5, 10, 11], [1, 7, 2, 10, 6, 5],
    [2, 11, 8, 5, 6, 9], [0, 7, 1, 8, 10, 2]]

/-- A $3$-divisible $12$-vertex, $24$-triangle torus triangulation with nontrivial angle obstruction
$\theta \neq 0$. -/
def torus12 : AbstractSimplicialComplex (Fin 12) :=
  ofTriangles (listTris torus12List) (cover_ofList torus12List (by decide))

/-- Explicit combinatorial orientation on `torus12`. -/
def torus12Orient : Fin 12 → Fin 12 → Fin 12 → Bool :=
  orientOfPos torus12List

/-- `torus12` is a closed surface triangulation. -/
theorem isClosedSurfaceTriangulation_torus12 : torus12.IsClosedSurfaceTriangulation :=
  closedSurface_ofList torus12List _ (by decide) (by decide) torus12Wheels (by decide)

/-- `torus12Orient` is a combinatorial orientation of `torus12`. -/
theorem isCombOrientation_torus12Orient : IsCombOrientation torus12 torus12Orient :=
  isCombOrientation_orientOfPos torus12List _ (by decide) (by decide) (by decide)

/-- `torus12` is a combinatorial torus triangulation ($\chi = 12 - 36 + 24 = 0$). -/
theorem isTorusTriangulation_torus12 : torus12.IsTorusTriangulation := by
  refine isTorusTriangulation_iff.mpr ⟨isClosedSurfaceTriangulation_torus12,
    (isCombinatoriallyOrientable_iff_exists_isCombOrientation _).mpr
      ⟨torus12Orient, isCombOrientation_torus12Orient⟩, ?_⟩
  have h2 : 2 * torus12.eulerChar = 2 * (12 : ℤ) - (torus12List.length : ℤ) :=
    eulerChar_closed_ofList torus12List _ isClosedSurfaceTriangulation_torus12
      (by decide) (by decide) (by decide)
  have hlen : torus12List.length = 24 := rfl
  rw [hlen] at h2; omega

/-- `torus12` is $3$-divisible in dimension $2$ (vertex degrees are $3, 6, 9$). -/
theorem isDivisibleInDim_torus12 : IsDivisibleInDim torus12 3 2 :=
  isDivisibleInDim_ofList torus12List _ isClosedSurfaceTriangulation_torus12
    (by decide) torus12Wheels (by decide) (by decide)

private lemma torus12_adj {u w : Fin 12} (h : hasEdgeB torus12List u w = true) :
    torus12.oneSkeleton.Adj u w :=
  (adj_ofList torus12List _ u w).mpr h

private def wheelAngle (u v w : Fin 12) : ℕ :=
  let ws := torus12Wheels v
  (ws.idxOf w + ws.length - ws.idxOf u) % ws.length

private lemma orientedEdgeAngle_torus12 {u v w : Fin 12}
    (huv : torus12.oneSkeleton.Adj u v) (hvw : torus12.oneSkeleton.Adj v w) :
    orientedEdgeAngle torus12 torus12Orient u v w = wheelAngle u v w := by
  have hw_all : (List.finRange 12).all (fun x ↦ wheelOk torus12List x (torus12Wheels x)) = true :=
    by decide
  have hori_all : (List.finRange 12).all (fun x ↦
      (List.finRange (torus12Wheels x).length).all fun i ↦
        let j : Fin (torus12Wheels x).length :=
          ⟨(i.val + 1) % (torus12Wheels x).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        orientOfPos torus12List x (torus12Wheels x)[i] (torus12Wheels x)[j]) = true := by decide
  obtain ⟨_, hc⟩ := wheel_isOrientedLinkEnum_ofList torus12List _ (by decide) v (torus12Wheels v)
    (List.all_eq_true.mp hw_all v (List.mem_finRange v))
    (List.all_eq_true.mp hori_all v (List.mem_finRange v))
  have hverts := (isOrientedLinkEnum_iff.mp hc).2.1
  obtain ⟨iu, hiu⟩ : u ∈ Set.range (fun i : Fin (torus12Wheels v).length ↦ (torus12Wheels v)[i]) :=
    hverts ▸ mem_vertices_vertexLink_iff.mpr huv.symm
  obtain ⟨iw, hiw⟩ : w ∈ Set.range (fun i : Fin (torus12Wheels v).length ↦ (torus12Wheels v)[i]) :=
    hverts ▸ mem_vertices_vertexLink_iff.mpr hvw
  have hu_mem : u ∈ torus12Wheels v := hiu ▸ List.getElem_mem iu.isLt
  have hw_mem : w ∈ torus12Wheels v := hiw ▸ List.getElem_mem iw.isLt
  let i : Fin (torus12Wheels v).length :=
    ⟨(torus12Wheels v).idxOf u, List.idxOf_lt_length_of_mem hu_mem⟩
  let j : Fin (torus12Wheels v).length :=
    ⟨(torus12Wheels v).idxOf w, List.idxOf_lt_length_of_mem hw_mem⟩
  have hi : (torus12Wheels v)[i] = u := List.getElem_idxOf i.isLt
  have hj : (torus12Wheels v)[j] = w := List.getElem_idxOf j.isLt
  exact orientedEdgeAngle_eq_of_isOrientedLinkEnum isClosedSurfaceTriangulation_torus12
    isCombOrientation_torus12Orient huv hvw hc hi hj

private lemma closedWalkAngle_torus12_eq {u : Fin 12} (p : ClosedEdgePath torus12 u) :
    closedWalkAngle torus12 torus12Orient p =
      ∑ i : Fin p.length, wheelAngle (p.getVert i.val) (p.getVert (i.val + 1))
        (p.getVert ((i.val + 1) % p.length + 1)) := by
  rw [closedWalkAngle_def]
  refine Finset.sum_congr rfl fun i _ ↦ orientedEdgeAngle_torus12 (p.adj_getVert_succ i.isLt) ?_
  by_cases h1 : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt h1]; exact p.adj_getVert_succ h1
  · have heq : i.val + 1 = p.length := by omega
    rw [heq, Nat.mod_self, zero_add, p.getVert_length]
    have h0 := p.adj_getVert_succ (by omega : 0 < p.length)
    rwa [p.getVert_zero] at h0

private lemma closedWalkAngleMod3_torus12_eq {u : Fin 12} (p : ClosedEdgePath torus12 u) :
    closedWalkAngleMod3 torus12 torus12Orient p =
      (closedWalkAngle torus12 torus12Orient p : ZMod 3) := by
  rw [closedWalkAngleMod3_def, closedWalkAngle_def, Nat.cast_sum]
  simp only [orientedEdgeAngleMod3_def]

/-- Explicit $3$-edge closed walk `0 → 2 → 7 → 0` in `torus12` witnessing nonzero angle sum. -/
def torus12ObstructedLoop : ClosedEdgePath torus12 0 :=
  .cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 0 2)
    (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 2 7)
      (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 7 0) .nil))

/-- The closed walk `torus12ObstructedLoop` has total interior angle $10 \equiv 1 \pmod 3$. -/
theorem closedWalkAngle_torus12ObstructedLoop :
    closedWalkAngle torus12 torus12Orient torus12ObstructedLoop = 10 := by
  rw [closedWalkAngle_torus12_eq]
  decide

/-- Concatenating `torus12ObstructedLoop` with its reverse disproves strict integer additivity
$\theta(pp') = \theta(p) + \theta(p')$ (`main.tex`, line 98): the
two sides differ by $\mathrm{val}_2(0) = 6$ (agreeing modulo $\mathrm{val}_2(0)$ and modulo $3$). -/
theorem closedWalkAngle_append_ne_add_torus12 :
    closedWalkAngle torus12 torus12Orient
      (torus12ObstructedLoop.append torus12ObstructedLoop.reverse) ≠
    closedWalkAngle torus12 torus12Orient torus12ObstructedLoop +
      closedWalkAngle torus12 torus12Orient torus12ObstructedLoop.reverse := by
  rw [closedWalkAngle_torus12_eq, closedWalkAngle_torus12_eq, closedWalkAngle_torus12_eq]
  decide

/-- The closed walk `torus12ObstructedLoop` has interior angle $1 \in \mathbb{Z}/3\mathbb{Z}$. -/
theorem closedWalkAngleMod3_torus12ObstructedLoop :
    closedWalkAngleMod3 torus12 torus12Orient torus12ObstructedLoop = 1 := by
  rw [closedWalkAngleMod3_torus12_eq, closedWalkAngle_torus12ObstructedLoop]
  decide

/-- The closed walk `torus12ObstructedLoop` has nonzero interior angle modulo $3$. -/
theorem closedWalkAngleMod3_torus12ObstructedLoop_ne_zero :
    closedWalkAngleMod3 torus12 torus12Orient torus12ObstructedLoop ≠ 0 := by
  rw [closedWalkAngleMod3_torus12ObstructedLoop]
  decide

/-- The fundamental-group angle homomorphism `thetaHom` of `(torus12, torus12Orient)` is
nontrivial, witnessing a genuine $3$-divisible torus with non-vanishing obstruction. -/
theorem thetaHom_torus12_ne_one :
    thetaHom isClosedSurfaceTriangulation_torus12 isDivisibleInDim_torus12
      isCombOrientation_torus12Orient 0 ≠ 1 := fun h ↦
  closedWalkAngleMod3_torus12ObstructedLoop_ne_zero <|
    (thetaHom_eq_one_iff isClosedSurfaceTriangulation_torus12 isDivisibleInDim_torus12
      isCombOrientation_torus12Orient).mp h torus12ObstructedLoop

private lemma isSurfaceLabeling_angle_step {ι : Type*} {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {lam : Sym2 ι → ZMod 3}
    (hlam : IsSurfaceLabeling K o lam) {u v w : ι} (huv : K.oneSkeleton.Adj u v)
    (hvw : K.oneSkeleton.Adj v w) :
    lam s(v, w) = lam s(u, v) + (orientedEdgeAngle K o u v w : ZMod 3) := by
  obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
  have hverts := (isOrientedLinkEnum_iff.mp hc).2.1
  obtain ⟨i, hi⟩ : u ∈ Set.range c := hverts ▸ mem_vertices_vertexLink_iff.mpr huv.symm
  obtain ⟨j, hj⟩ : w ∈ Set.range c := hverts ▸ mem_vertices_vertexLink_iff.mpr hvw
  obtain ⟨a, ha⟩ := (isSurfaceLabeling_iff.mp hlam) v _ c hc
  rw [orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho huv hvw hc hi hj,
    Sym2.eq_swap (a := u), ← hi, ← hj, ha i, ha j]
  let m := (K.vertexLink v).vertices.ncard
  have h3m : 3 ∣ m := (isDivisibleInDim_three_two_iff hK).mp hdiv v
  obtain ⟨q, hq⟩ := h3m
  have hcast : (((j.val + m - i.val) % m : ℕ) : ZMod 3) = (j.val : ZMod 3) - (i.val : ZMod 3) := by
    have hmod : (((j.val + m - i.val) % m : ℕ) : ZMod 3) = ((j.val + m - i.val : ℕ) : ZMod 3) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr (by rw [hq, Nat.mod_mul_right_mod])
    rw [hmod, Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add, hq, Nat.cast_mul,
      show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul, add_zero]
  rw [hcast]; ring

/-- `torus12` admits no surface labeling with respect to `torus12Orient`. -/
theorem not_exists_isSurfaceLabeling_torus12 :
    ¬ ∃ lam : Sym2 (Fin 12) → ZMod 3, IsSurfaceLabeling torus12 torus12Orient lam := by
  rintro ⟨lam, hlam⟩
  have h02 : torus12.oneSkeleton.Adj 0 2 := torus12_adj (by decide)
  have h27 : torus12.oneSkeleton.Adj 2 7 := torus12_adj (by decide)
  have h70 : torus12.oneSkeleton.Adj 7 0 := torus12_adj (by decide)
  have s1 := isSurfaceLabeling_angle_step isClosedSurfaceTriangulation_torus12
    isDivisibleInDim_torus12 isCombOrientation_torus12Orient hlam h02 h27
  have s2 := isSurfaceLabeling_angle_step isClosedSurfaceTriangulation_torus12
    isDivisibleInDim_torus12 isCombOrientation_torus12Orient hlam h27 h70
  have s3 := isSurfaceLabeling_angle_step isClosedSurfaceTriangulation_torus12
    isDivisibleInDim_torus12 isCombOrientation_torus12Orient hlam h70 h02
  have hsum : (orientedEdgeAngle torus12 torus12Orient 0 2 7 : ZMod 3) +
      (orientedEdgeAngle torus12 torus12Orient 2 7 0 : ZMod 3) +
      (orientedEdgeAngle torus12 torus12Orient 7 0 2 : ZMod 3) = 0 := by
    linear_combination -s1 - s2 - s3
  rw [orientedEdgeAngle_torus12 h02 h27, orientedEdgeAngle_torus12 h27 h70,
    orientedEdgeAngle_torus12 h70 h02] at hsum
  revert hsum; decide

/-- `torus12` admits no weak surface labeling. -/
theorem not_exists_isWeakSurfaceLabeling_torus12 :
    ¬ ∃ lam : Sym2 (Fin 12) → ZMod 3, IsWeakSurfaceLabeling torus12 lam := fun ⟨_, hlam⟩ ↦ by
  obtain ⟨lam, h, -, -⟩ := hlam.exists_isSurfaceLabeling isClosedSurfaceTriangulation_torus12
    isDivisibleInDim_torus12 isCombOrientation_torus12Orient
  exact not_exists_isSurfaceLabeling_torus12 ⟨lam, h⟩

/-- `torus12` is $3$-divisible yet admits no $2$-circuit decomposition. -/
theorem not_exists_isKCircuitDecomposition_torus12 :
    ¬ ∃ C : Set (CyclicVertexSeq (Fin 12)), IsKCircuitDecomposition torus12 2 C := fun h ↦
  not_exists_isWeakSurfaceLabeling_torus12 <|
    (exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling
      isClosedSurfaceTriangulation_torus12 isDivisibleInDim_torus12).mp h

/-- Explicit Hamiltonian closed walk
`0 → 2 → 4 → 7 → 3 → 5 → 1 → 9 → 6 → 10 → 8 → 11 → 0` visiting all $12$ vertices of `torus12`. -/
def torus12HamiltonianLoop : ClosedEdgePath torus12 0 :=
  .cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 0 2)
    (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 2 4)
      (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 4 7)
        (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 7 3)
          (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 3 5)
            (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 5 1)
              (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 1 9)
                (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 9 6)
                  (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 6 10)
                    (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 10 8)
                      (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 8 11)
                        (.cons (torus12_adj (by decide) : torus12.oneSkeleton.Adj 11 0)
                          .nil)))))))))))

/-- `torus12HamiltonianLoop` visits every vertex of `torus12`. -/
theorem mem_support_torus12HamiltonianLoop (v : Fin 12) : v ∈ torus12HamiltonianLoop.support := by
  fin_cases v <;> decide

/-- `torus12HamiltonianLoop` has total interior angle $36 \equiv 0 \pmod 3$. -/
theorem closedWalkAngle_torus12HamiltonianLoop :
    closedWalkAngle torus12 torus12Orient torus12HamiltonianLoop = 36 := by
  rw [closedWalkAngle_torus12_eq]
  decide

/-- `torus12HamiltonianLoop` has vanishing interior angle modulo $3$. -/
theorem closedWalkAngleMod3_torus12HamiltonianLoop :
    closedWalkAngleMod3 torus12 torus12Orient torus12HamiltonianLoop = 0 := by
  rw [closedWalkAngleMod3_torus12_eq, closedWalkAngle_torus12HamiltonianLoop]
  decide

/-- Despite having angle sum $36 \equiv 0 \pmod 3$, `torus12HamiltonianLoop` admits no path
labeling, refuting the literal converse of the closed-path angle obstruction when the path
star-neighborhood contains non-trivial cycles. -/
theorem not_exists_isPathLabeling_torus12HamiltonianLoop :
    ¬ ∃ lam : Sym2 (Fin 12) → ZMod 3,
      IsPathLabeling torus12 torus12Orient torus12HamiltonianLoop lam := fun ⟨lam, hlam⟩ ↦
  not_exists_isSurfaceLabeling_torus12
    ⟨lam, isSurfaceLabeling_iff.mpr fun v _ hm c hc ↦
      (isPathLabeling_iff.mp hlam) v (mem_support_torus12HamiltonianLoop v) hm c hc⟩

end Torus12Witness

/-! ### 5. Witness 4: A $3$-Divisible Combinatorial Real Projective Plane -/

section ProjectivePlaneDiv3Witness

private def rp2Div3List : List (Fin 11 × Fin 11 × Fin 11) :=
  [(0, 2, 3), (0, 2, 9), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 9),
   (1, 2, 4), (1, 2, 6), (1, 3, 4), (1, 3, 5), (1, 5, 10), (1, 6, 10),
   (2, 3, 7), (2, 4, 8), (2, 5, 7), (2, 5, 8), (2, 6, 9), (3, 5, 7),
   (4, 5, 8), (5, 6, 10)]

private def rp2Div3Wheels : Fin 11 → List (Fin 11) :=
  ![[2, 3, 4, 5, 6, 9], [2, 4, 3, 5, 10, 6], [0, 3, 7, 5, 8, 4, 1, 6, 9],
    [0, 2, 7, 5, 1, 4], [0, 3, 1, 2, 8, 5], [0, 4, 8, 2, 7, 3, 1, 10, 6],
    [0, 5, 10, 1, 2, 9], [2, 3, 5], [2, 4, 5], [0, 2, 6], [1, 5, 6]]

/-- An $11$-vertex, $20$-triangle $3$-divisible combinatorial real projective plane triangulation
with vertex degrees $3, 6, 9$. -/
def rp2Div3 : AbstractSimplicialComplex (Fin 11) :=
  ofTriangles (listTris rp2Div3List) (cover_ofList rp2Div3List (by decide))

/-- `rp2Div3` is a closed surface triangulation. -/
theorem isClosedSurfaceTriangulation_rp2Div3 : rp2Div3.IsClosedSurfaceTriangulation :=
  closedSurface_ofList rp2Div3List _ (by decide) (by decide) rp2Div3Wheels (by decide)

private lemma rp2Div3_tri {a b c : Fin 11}
    (h : rp2Div3List.any (fun t ↦ triHas t a && triHas t b && triHas t c) = true) :
    ∃ σ ∈ rp2Div3, (σ : Set (Fin 11)) = {a, b, c} := by
  obtain ⟨t, htL, htri⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at htri
  obtain ⟨⟨ha, hb⟩, hc⟩ := htri
  refine ⟨{a, b, c}, mem_ofTriangles_iff.mpr ⟨by simp, triFin t,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩),
    by simp [Finset.insert_subset_iff, mem_triFin_iff_triHas, ha, hb, hc]⟩, by simp⟩

/-- `rp2Div3` is not combinatorially orientable, witnessed by a $7$-triangle Möbius strip cycle. -/
theorem not_isCombinatoriallyOrientable_rp2Div3 : ¬ rp2Div3.IsCombinatoriallyOrientable := by
  rw [isCombinatoriallyOrientable_iff_exists_isCombOrientation]
  rintro ⟨o, ho⟩
  have ho' := isCombOrientation_iff.mp ho
  have hne : ∀ {x y : Bool}, x ≠ y → y = !x := fun {x y} h ↦ by
    cases x <;> cases y <;> first | rfl | exact (h rfl).elim
  have h1 : o 0 2 9 = !o 0 2 3 := hne <|
    ho'.2 0 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rp2Div3_tri (by decide)) (rp2Div3_tri (by decide))
  have h2a : o 2 9 0 = o 0 2 9 :=
    ho.cyclic_shift (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))
  have h2 : o 2 9 6 = !o 2 9 0 := hne <|
    ho'.2 2 9 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rp2Div3_tri (by decide)) (rp2Div3_tri (by decide))
  have h3a : o 2 6 9 = !o 2 9 6 :=
    (ho'.1 2 9 6 (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))).2
  have h3 : o 2 6 1 = !o 2 6 9 := hne <|
    ho'.2 2 6 9 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rp2Div3_tri (by decide)) (rp2Div3_tri (by decide))
  have h4a : o 1 2 6 = o 2 6 1 :=
    (ho.cyclic_shift (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))).symm
  have h4 : o 1 2 4 = !o 1 2 6 := hne <|
    ho'.2 1 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rp2Div3_tri (by decide)) (rp2Div3_tri (by decide))
  have h5a : o 1 4 2 = !o 1 2 4 :=
    (ho'.1 1 2 4 (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))).2
  have h5 : o 1 4 3 = !o 1 4 2 := hne <|
    ho'.2 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rp2Div3_tri (by decide)) (rp2Div3_tri (by decide))
  have h6a : o 4 3 1 = o 1 4 3 :=
    ho.cyclic_shift (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))
  have h6b : o 3 4 1 = !o 4 3 1 :=
    (ho'.1 4 3 1 (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))).1
  have h6 : o 3 4 0 = !o 3 4 1 := hne <|
    ho'.2 3 4 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rp2Div3_tri (by decide)) (rp2Div3_tri (by decide))
  have h7a : o 0 3 4 = o 3 4 0 :=
    (ho.cyclic_shift (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))).symm
  have h7 : o 0 3 2 = !o 0 3 4 := hne <|
    ho'.2 0 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rp2Div3_tri (by decide)) (rp2Div3_tri (by decide))
  have h8 : o 0 2 3 = !o 0 3 2 :=
    (ho'.1 0 3 2 (by decide) (by decide) (by decide) (rp2Div3_tri (by decide))).2
  rw [h7, h7a, h6, h6b, h6a, h5, h5a, h4, h4a, h3, h3a, h2, h2a, h1] at h8
  cases hval : o 0 2 3 <;> simp [hval] at h8

/-- `rp2Div3` is a combinatorial real projective plane triangulation ($\chi = 11 - 30 + 20 = 1$). -/
theorem isProjectivePlaneTriangulation_rp2Div3 : rp2Div3.IsProjectivePlaneTriangulation := by
  refine isProjectivePlaneTriangulation_iff.mpr ⟨isClosedSurfaceTriangulation_rp2Div3,
    not_isCombinatoriallyOrientable_rp2Div3, ?_⟩
  have h2 : 2 * rp2Div3.eulerChar = 2 * (11 : ℤ) - (rp2Div3List.length : ℤ) :=
    eulerChar_closed_ofList rp2Div3List _ isClosedSurfaceTriangulation_rp2Div3
      (by decide) (by decide) (by decide)
  have hlen : rp2Div3List.length = 20 := rfl
  rw [hlen] at h2; omega

/-- `rp2Div3` is $3$-divisible in dimension $2$ (vertex degrees are $3, 6, 9$). -/
theorem isDivisibleInDim_rp2Div3 : IsDivisibleInDim rp2Div3 3 2 :=
  isDivisibleInDim_ofList rp2Div3List _ isClosedSurfaceTriangulation_rp2Div3
    (by decide) rp2Div3Wheels (by decide) (by decide)

/-- The orientable double cover of `rp2Div3` is a $3$-divisible combinatorial sphere triangulation,
witnessing joint non-vacuity for the double-cover and projective-plane corollaries. -/
theorem isSphereTriangulation_and_divisible_orientableDoubleCover_rp2Div3 :
    (orientableDoubleCover rp2Div3).IsSphereTriangulation ∧
      IsDivisibleInDim (orientableDoubleCover rp2Div3) 3 2 :=
  isSphereTriangulation_and_divisible_orientableDoubleCover
    isProjectivePlaneTriangulation_rp2Div3 isDivisibleInDim_rp2Div3

end ProjectivePlaneDiv3Witness

end Papers.arxiv_2609_02701
