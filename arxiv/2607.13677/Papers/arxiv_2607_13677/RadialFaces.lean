module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialSeparating
import Mathlib.Tactic.IntervalCases

/-!
# 3-Connected Face-Boundary Lemmas and 4-Cycle Characterization (Section 4.1)

Proves `edgeIncidentFace_of_adj_of_threeConnected`, `shared_edge_of_two_vertices_two_faces`,
`isVertexConnected_three_iff_no_bad_fourCycle`, and `radial_cycle_length_eq_two_mul_ncard`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section RadialFaces

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- In a `3`-vertex-connected planar map `M`, if `u` and `w` are adjacent in `G`
and both `u` and `w` lie on `∂f`, then the edge `s(u, w)` lies on `∂f`. -/
theorem edgeIncidentFace_of_adj_of_threeConnected (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {u w : V} {f : Face M} (hadj : G.Adj u w)
    (hu : VertexIncidentFace M u f) (hw : VertexIncidentFace M w f) :
    EdgeIncidentFace M s(u, w) f := by
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have _ : Finite (Face M) := finite_face M
  let C3 : List (V ⊕ Face M) := [.inl u, .inr f, .inl w]
  have hC3 : IsSimpleCycleList (augRadialGraph M) C3 := by
    rw [isSimpleCycleList_iff]
    refine ⟨by simp [C3], ?_, fun i hi ↦ ?_⟩
    · simp [C3, hadj.ne]
    · simp only [C3, List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact hu
      · exact hw
      · simpa [C3] using hadj.symm
  obtain ⟨J⟩ := exists_jordanPartition (augRadialGraph_connected h2 M) (augRadialMap h2 M) hC3
  -- Since `G` is `3`-vertex-connected, `{u, w}` is not a vertex cut, so some side `s` has no
  -- `G`-vertex.
  have hno_both : ¬ ((∃ a : V, ∃ ha : (.inl a : V ⊕ Face M) ∉ C3, J.vertSide (.inl a) ha = false) ∧
      (∃ b : V, ∃ hb : (.inl b : V ⊕ Face M) ∉ C3, J.vertSide (.inl b) hb = true)) := by
    rintro ⟨⟨a, ha, haF⟩, ⟨b, hb, hbT⟩⟩
    have hcard : ({u, w} : Set V).encard < 3 := by
      have : ({u, w} : Set V).encard ≤ 2 := by
        calc ({u, w} : Set V).encard ≤ ({w} : Set V).encard + 1 := Set.encard_insert_le {w} u
          _ = 2 := by simp [one_add_one_eq_two]
      exact lt_of_le_of_lt this (by decide)
    have hpre := (isVertexConnected_iff.mp h3).2 hcard
    have hauw : a ∉ ({u, w} : Set V) := fun h ↦ ha (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp [C3])
    have hbuw : b ∉ ({u, w} : Set V) := fun h ↦ hb (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp [C3])
    obtain ⟨p⟩ := hpre ⟨a, hauw⟩ ⟨b, hbuw⟩
    have hr : ((augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C3}ᶜ)).Reachable
        ⟨.inl a, ha⟩ ⟨.inl b, hb⟩ :=
      ⟨p.map (⟨fun y ↦ ⟨.inl y.1, fun hmem ↦ by
        simp only [C3, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact y.2 (Set.mem_insert_iff.mpr (Or.inl (Sum.inl.inj h)))
        · exact Sum.inl_ne_inr h
        · exact y.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Sum.inl.inj h)))⟩,
        fun hab ↦ hab⟩ :
        G.induce ({u, w}ᶜ) →g (augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C3}ᶜ))⟩
    exact J.not_reachable_of_ne_side ha hb (by rw [haF, hbT]; decide) hr
  have hex_empty_side : ∃ s : Bool, ∀ a : V, (ha : (.inl a : V ⊕ Face M) ∉ C3) →
      J.vertSide (.inl a) ha ≠ s := by
    by_cases hF : ∃ a : V, ∃ ha : (.inl a : V ⊕ Face M) ∉ C3, J.vertSide (.inl a) ha = false
    · refine ⟨true, fun a ha hT ↦ hno_both ⟨hF, ⟨a, ha, hT⟩⟩⟩
    · push Not at hF; exact ⟨false, hF⟩
  obtain ⟨s, hs_empty⟩ := hex_empty_side
  -- Look at the cycle dart `e0 = (.inl u, .inr f)` on `C3`.
  obtain ⟨d, rfl, rfl⟩ := (vertexIncidentFace_iff M).mp hu
  have he0_eq : (⟨(C3[0]'(by simp [C3]), C3[1 % C3.length]'(by simp [C3])),
      by simpa [C3] using vertexIncidentFace_fst M d⟩ : (augRadialGraph M).Dart) =
      outDart M d := rfl
  have hsides := J.cycle_dart_sides 0 (by simp [C3])
    (by simpa [C3] using vertexIncidentFace_fst M d)
  rw [he0_eq] at hsides
  cases s
  · -- `s = false`: `triFace d` (= `faceOf (inDart d)`) is on side `false`!
    have hF : J.faceSide (triFace h2 M d) = false := by
      simpa [outDart_symm, faceOf_inDart] using hsides.2
    have hd_snd_in : (.inl d.snd : V ⊕ Face M) ∈ C3 := by
      by_contra hnot
      have h1 := J.incident_face_eq_vertSide hnot
        ((vertexIncidentFace_triFace_iff h2 M d (.inl d.snd)).mpr (Or.inr (Or.inl rfl)))
      exact hs_empty d.snd hnot (h1.symm.trans hF)
    simp only [C3, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
      reduceCtorEq, false_or] at hd_snd_in
    rcases hd_snd_in with h1 | h2'
    · exact (d.adj.ne' h1).elim
    · rw [edgeIncidentFace_iff]
      exact ⟨d, rfl, by rw [← h2']; rfl⟩
  · -- `s = true`: `triFace (M.facePerm⁻¹ d)` (= `faceOf (outDart d)`) is on side `true`!
    have hT : J.faceSide (triFace h2 M (M.facePerm⁻¹ d)) = true := by
      simpa [faceOf_outDart] using hsides.1
    have hp_fst_in : (.inl (M.facePerm⁻¹ d).fst : V ⊕ Face M) ∈ C3 := by
      by_contra hnot
      have h1 := J.incident_face_eq_vertSide hnot
        ((vertexIncidentFace_triFace_iff h2 M (M.facePerm⁻¹ d) _).mpr (Or.inl rfl))
      exact hs_empty _ hnot (h1.symm.trans hT)
    have hp_snd : (M.facePerm⁻¹ d).snd = d.fst := by
      have h1 := M.facePerm_fst (M.facePerm⁻¹ d)
      rw [show M.facePerm (M.facePerm⁻¹ d) = d from Equiv.apply_symm_apply M.facePerm d] at h1
      exact h1.symm
    simp only [C3, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
      reduceCtorEq, false_or] at hp_fst_in
    rcases hp_fst_in with h1 | h2'
    · exact ((M.facePerm⁻¹ d).adj.ne (h1.trans hp_snd.symm)).elim
    · rw [edgeIncidentFace_iff]
      refine ⟨M.facePerm⁻¹ d, ?_, ?_⟩
      · have hf1 := faceOf_facePerm M (M.facePerm⁻¹ d)
        rw [show M.facePerm (M.facePerm⁻¹ d) = d from Equiv.apply_symm_apply M.facePerm d] at hf1
        exact hf1.symm
      · change s((M.facePerm⁻¹ d).fst, (M.facePerm⁻¹ d).snd) = s(d.fst, w)
        rw [h2', hp_snd, Sym2.eq_swap]

/-- In a `3`-vertex-connected planar map `M`, any two distinct vertices lying on two distinct faces
`f ≠ g` are joined by an edge `s(a, b)` that lies on both `∂f` and `∂g`. -/
theorem shared_edge_of_two_vertices_two_faces (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {a b : V} {f g : Face M} (hab : a ≠ b) (hfg : f ≠ g)
    (haf : VertexIncidentFace M a f) (hbf : VertexIncidentFace M b f)
    (hag : VertexIncidentFace M a g) (hbg : VertexIncidentFace M b g) :
    G.Adj a b ∧ EdgeIncidentFace M s(a, b) f ∧ EdgeIncidentFace M s(a, b) g := by
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have _ : Finite (Face M) := finite_face M
  let C4 : List (V ⊕ Face M) := [.inl a, .inr f, .inl b, .inr g]
  have hC4 : IsSimpleCycleList (augRadialGraph M) C4 := by
    rw [isSimpleCycleList_iff]
    refine ⟨by simp [C4], ?_, fun i hi ↦ ?_⟩
    · simp [C4, hab, hfg]
    · simp only [C4, List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact haf
      · exact hbf
      · exact hbg
      · simpa [C4] using hag
  obtain ⟨J⟩ := exists_jordanPartition (augRadialGraph_connected h2 M) (augRadialMap h2 M) hC4
  have hno_both : ¬ ((∃ x : V, ∃ hx : (.inl x : V ⊕ Face M) ∉ C4, J.vertSide (.inl x) hx = false) ∧
      (∃ y : V, ∃ hy : (.inl y : V ⊕ Face M) ∉ C4, J.vertSide (.inl y) hy = true)) := by
    rintro ⟨⟨x, hx, hxF⟩, ⟨y, hy, hyT⟩⟩
    have hcard : ({a, b} : Set V).encard < 3 := by
      have : ({a, b} : Set V).encard ≤ 2 := by
        calc ({a, b} : Set V).encard ≤ ({b} : Set V).encard + 1 := Set.encard_insert_le {b} a
          _ = 2 := by simp [one_add_one_eq_two]
      exact lt_of_le_of_lt this (by decide)
    have hpre := (isVertexConnected_iff.mp h3).2 hcard
    have hxab : x ∉ ({a, b} : Set V) := fun h ↦ hx (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp [C4])
    have hyab : y ∉ ({a, b} : Set V) := fun h ↦ hy (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp [C4])
    obtain ⟨p⟩ := hpre ⟨x, hxab⟩ ⟨y, hyab⟩
    have hr : ((augRadialGraph M).induce ({z : V ⊕ Face M | z ∈ C4}ᶜ)).Reachable
        ⟨.inl x, hx⟩ ⟨.inl y, hy⟩ :=
      ⟨p.map (⟨fun z ↦ ⟨.inl z.1, fun hmem ↦ by
        simp only [C4, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h
        · exact z.2 (Set.mem_insert_iff.mpr (Or.inl (Sum.inl.inj h)))
        · exact Sum.inl_ne_inr h
        · exact z.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Sum.inl.inj h)))
        · exact Sum.inl_ne_inr h⟩, fun hadj ↦ hadj⟩ :
        G.induce ({a, b}ᶜ) →g (augRadialGraph M).induce ({z : V ⊕ Face M | z ∈ C4}ᶜ))⟩
    exact J.not_reachable_of_ne_side hx hy (by rw [hxF, hyT]; decide) hr
  have hex_empty_side : ∃ s : Bool, ∀ x : V, (hx : (.inl x : V ⊕ Face M) ∉ C4) →
      J.vertSide (.inl x) hx ≠ s := by
    by_cases hF : ∃ x : V, ∃ hx : (.inl x : V ⊕ Face M) ∉ C4, J.vertSide (.inl x) hx = false
    · refine ⟨true, fun x hx hT ↦ hno_both ⟨hF, ⟨x, hx, hT⟩⟩⟩
    · push Not at hF; exact ⟨false, hF⟩
  obtain ⟨s, hs_empty⟩ := hex_empty_side
  -- Helper: inspect any radial dart `outDart M d` on `C4` with `d.fst = a` and `faceOf M d = h`.
  have hstep_edge : ∀ (d : G.Dart) (hd_fst : d.fst = a),
      (J.faceSide (triFace h2 M d) = s ∨ J.faceSide (triFace h2 M (M.facePerm⁻¹ d)) = s) →
      G.Adj a b ∧ EdgeIncidentFace M s(a, b) (faceOf M d) := by
    intro d hd_fst hor
    rcases hor with h1 | h2'
    · have hsnd_in : (.inl d.snd : V ⊕ Face M) ∈ C4 := by
        by_contra hnot
        have h := J.incident_face_eq_vertSide hnot
          ((vertexIncidentFace_triFace_iff h2 M d (.inl d.snd)).mpr (Or.inr (Or.inl rfl)))
        exact hs_empty d.snd hnot (h.symm.trans h1)
      simp only [C4, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
        reduceCtorEq, false_or] at hsnd_in
      rcases hsnd_in with hEq | hEq
      · exact (d.adj.ne (hd_fst.trans hEq.symm)).elim
      · exact ⟨hd_fst ▸ hEq ▸ d.adj, (edgeIncidentFace_iff M).mpr ⟨d, rfl, by
          change s(d.fst, d.snd) = s(a, b); rw [hd_fst, hEq]⟩⟩
    · have hpf_in : (.inl (M.facePerm⁻¹ d).fst : V ⊕ Face M) ∈ C4 := by
        by_contra hnot
        have h := J.incident_face_eq_vertSide hnot
          ((vertexIncidentFace_triFace_iff h2 M (M.facePerm⁻¹ d) _).mpr (Or.inl rfl))
        exact hs_empty _ hnot (h.symm.trans h2')
      have hp_snd : (M.facePerm⁻¹ d).snd = a := by
        have h := M.facePerm_fst (M.facePerm⁻¹ d)
        rw [show M.facePerm (M.facePerm⁻¹ d) = d from Equiv.apply_symm_apply M.facePerm d] at h
        exact h.symm.trans hd_fst
      simp only [C4, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
        reduceCtorEq, false_or] at hpf_in
      rcases hpf_in with hEq | hEq
      · exact ((M.facePerm⁻¹ d).adj.ne (hEq.trans hp_snd.symm)).elim
      · refine ⟨(hEq ▸ hp_snd ▸ (M.facePerm⁻¹ d).adj).symm, (edgeIncidentFace_iff M).mpr
          ⟨M.facePerm⁻¹ d, ?_, ?_⟩⟩
        · have hf1 := faceOf_facePerm M (M.facePerm⁻¹ d)
          rw [show M.facePerm (M.facePerm⁻¹ d) = d from Equiv.apply_symm_apply M.facePerm d] at hf1
          exact hf1.symm
        · change s((M.facePerm⁻¹ d).fst, (M.facePerm⁻¹ d).snd) = s(a, b)
          rw [hEq, hp_snd, Sym2.eq_swap]
  -- Apply `hstep_edge` to edge 0 `(.inl a, .inr f)` and edge 3 `(.inr g, .inl a)` of `C4`!
  obtain ⟨df, hdf_f, hdf_a⟩ := (vertexIncidentFace_iff M).mp haf
  obtain ⟨dg, hdg_g, hdg_a⟩ := (vertexIncidentFace_iff M).mp hag
  have hs0 := J.cycle_dart_sides 0 (by simp [C4]) (by simpa [C4] using haf)
  have he0 : (⟨(C4[0]'(by simp [C4]), C4[1 % C4.length]'(by simp [C4])),
      by simpa [C4] using haf⟩ : (augRadialGraph M).Dart) = outDart M df := by
    apply Dart.ext; exact Prod.ext (congrArg Sum.inl hdf_a.symm) (congrArg Sum.inr hdf_f.symm)
  dsimp only at hs0
  rw [he0, outDart_symm, faceOf_outDart, faceOf_inDart] at hs0
  have hf_res : G.Adj a b ∧ EdgeIncidentFace M s(a, b) f := by
    rw [← hdf_f]
    refine hstep_edge df hdf_a ?_
    cases s with
    | false => exact Or.inl hs0.2
    | true => exact Or.inr hs0.1
  have hs3 := J.cycle_dart_sides 3 (by simp [C4]) (by simpa [C4] using hag)
  have he3 : (⟨(C4[3]'(by simp [C4]), C4[(3 + 1) % C4.length]'(by simp [C4])),
      by simpa [C4] using hag⟩ : (augRadialGraph M).Dart) = inDart M dg := by
    apply Dart.ext
    apply Prod.ext
    · exact congrArg Sum.inr hdg_g.symm
    · simpa [C4] using hdg_a.symm
  dsimp only at hs3
  rw [he3, inDart_symm, faceOf_inDart, faceOf_outDart] at hs3
  have hg_res : G.Adj a b ∧ EdgeIncidentFace M s(a, b) g := by
    rw [← hdg_g]
    refine hstep_edge dg hdg_a ?_
    cases s with
    | false => exact Or.inr hs3.2
    | true => exact Or.inl hs3.1
  exact ⟨hf_res.1, hf_res.2, hg_res.2⟩

/-- Auxiliary coboundary jump for the 2-triangle indicator `{triFace d, triFace d.symm}`:
its `ZMod 2` jump across any dart of `R(G)` is `1` iff the dart lies on the 4-cycle
`[d.fst, faceOf d, d.snd, faceOf d.symm]`. -/
private lemma triFace_pair_jump (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart)
    (x : (augRadialGraph M).Dart) :
    let χ2 : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦
      @ite _ (F = triFace h2 M d ∨ F = triFace h2 M d.symm) (Classical.propDecidable _) 1 0
    let E4 : Set (Sym2 (V ⊕ Face M)) :=
      {s(.inl d.fst, .inr (faceOf M d)), s(.inr (faceOf M d), .inl d.snd),
       s(.inl d.snd, .inr (faceOf M d.symm)), s(.inr (faceOf M d.symm), .inl d.fst)}
    (@ite _ (x.edge ∈ E4) (Classical.propDecidable _) (1 : ZMod 2) 0) =
      χ2 (faceOf (augRadialMap h2 M) x) - χ2 (faceOf (augRadialMap h2 M) x.symm) := by
  classical
  intro χ2 E4
  have _ : Finite (Face M) := finite_face M
  have h_neq_tri : ∀ e₁ e₂ : G.Dart, triFace h2 M e₁ = triFace h2 M e₂ ↔ e₁ = e₂ :=
    fun _ _ ↦ (triFace_bijective h2 M).1.eq_iff
  have hmf : faceOf M (M.facePerm d) = faceOf M d := faceOf_facePerm M d
  have hmg : faceOf M (M.facePerm d.symm) = faceOf M d.symm := faceOf_facePerm M d.symm
  have hmf_fst : (M.facePerm d).fst = d.snd := M.facePerm_fst d
  have hmg_fst : (M.facePerm d.symm).fst = d.fst := M.facePerm_fst d.symm
  have huniq_e : ∀ (e' e₀ : G.Dart),
      e' = e₀ ↔ e'.fst = e₀.fst ∧ faceOf M e' = faceOf M e₀ :=
    fun e' e₀ ↦ ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2'⟩ ↦
      M.eq_of_sameFace_of_fst_eq h2 ((faceOf_eq_iff M).mp h2') h1⟩
  have hne1 : M.facePerm d ≠ d := fun h ↦
    d.adj.ne' ((M.facePerm_fst d).symm.trans (congrArg (fun q : G.Dart ↦ q.fst) h))
  have hne2 : M.facePerm d ≠ d.symm := fun h ↦
    not_sameFace_symm_of_twoConnected h2 M d
      ((faceOf_eq_iff M).mp ((faceOf_facePerm M d).symm.trans (congrArg (faceOf M) h)))
  have hne3 : M.facePerm d.symm ≠ d := fun h ↦
    not_sameFace_symm_of_twoConnected h2 M d
      ((faceOf_eq_iff M).mp ((congrArg (faceOf M) h).symm.trans (faceOf_facePerm M d.symm)))
  have hne4 : M.facePerm d.symm ≠ d.symm := fun h ↦
    d.symm.adj.ne' ((M.facePerm_fst d.symm).symm.trans (congrArg (fun q : G.Dart ↦ q.fst) h))
  have hinv_eq : ∀ (e' e₀ : G.Dart), M.facePerm⁻¹ e' = e₀ ↔ e' = M.facePerm e₀ := fun e' e₀ ↦
    ⟨fun h ↦ by rw [← h]; exact (Equiv.apply_symm_apply M.facePerm e').symm,
     fun h ↦ by rw [h]; exact Equiv.symm_apply_apply M.facePerm e₀⟩
  have hmem_rad : ∀ e' : G.Dart,
      s(.inl e'.fst, .inr (faceOf M e')) ∈ E4 ↔
        e' = d ∨ e' = M.facePerm d ∨ e' = d.symm ∨ e' = M.facePerm d.symm := by
    intro e'
    rw [huniq_e e' d, huniq_e e' (M.facePerm d), huniq_e e' d.symm,
      huniq_e e' (M.facePerm d.symm), hmf, hmg, hmf_fst, hmg_fst, Dart.fst_symm]
    simp only [E4, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, false_and, or_false, false_or]
  obtain ⟨y, rfl⟩ := (augRadialDartEquiv h2 M).surjective x
  rcases y with e' | (e' | e')
  · rw [augRadialDartEquiv_inl, gDart_symm, faceOf_gDart, faceOf_gDart]
    have hnotE : (gDart M e').edge ∉ E4 := by
      simp only [E4, Set.mem_insert_iff, Set.mem_singleton_iff, gDart_edge, Sym2.eq_iff,
        reduceCtorEq, and_false, false_and, or_self, not_false_eq_true]
    simp only [hnotE, ↓reduceIte, χ2, h_neq_tri]
    have hiff : (e' = d ∨ e' = d.symm) ↔ (e'.symm = d ∨ e'.symm = d.symm) := by
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (Dart.symm_symm d)
      · rintro (h | h)
        · exact Or.inr (by rw [← h, Dart.symm_symm])
        · exact Or.inl ((Function.LeftInverse.injective Dart.symm_symm) h)
    simp only [hiff, sub_self]
  · rw [augRadialDartEquiv_inr_inl, outDart_symm, faceOf_outDart, faceOf_inDart]
    have hedge : (outDart M e').edge = s(.inl e'.fst, .inr (faceOf M e')) := rfl
    simp only [hedge, hmem_rad, χ2, h_neq_tri, hinv_eq]
    by_cases c1 : e' = d
    · subst c1
      simp only [true_or, ↓reduceIte, hne1.symm, hne3.symm, or_self, zero_sub]
      decide
    · by_cases c2 : e' = M.facePerm d
      · subst c2
        simp only [c1, true_or, or_true, ↓reduceIte, hne2, or_self, sub_zero]
      · by_cases c3 : e' = d.symm
        · subst c3
          simp only [c1, c2, true_or, or_true, ↓reduceIte, hne4.symm, or_self, zero_sub]
          decide
        · by_cases c4 : e' = M.facePerm d.symm
          · subst c4
            simp only [c1, c2, c3, or_true, ↓reduceIte, or_self, sub_zero]
          · simp only [c1, c2, c3, c4, or_self, ↓reduceIte, sub_self]
  · rw [augRadialDartEquiv_inr_inr, inDart_symm, faceOf_inDart, faceOf_outDart]
    have hedge : (inDart M e').edge = s(.inl e'.fst, .inr (faceOf M e')) := by
      exact Sym2.eq_swap
    simp only [hedge, hmem_rad, χ2, h_neq_tri, hinv_eq]
    by_cases c1 : e' = d
    · subst c1
      simp only [true_or, ↓reduceIte, hne1.symm, hne3.symm, or_self, sub_zero]
    · by_cases c2 : e' = M.facePerm d
      · subst c2
        simp only [c1, true_or, or_true, ↓reduceIte, hne2, or_self, zero_sub]
        decide
      · by_cases c3 : e' = d.symm
        · subst c3
          simp only [c1, c2, true_or, or_true, ↓reduceIte, hne4.symm, or_self, sub_zero]
        · by_cases c4 : e' = M.facePerm d.symm
          · subst c4
            simp only [c1, c2, c3, or_true, ↓reduceIte, or_self, zero_sub]
            decide
          · simp only [c1, c2, c3, c4, or_self, ↓reduceIte, sub_self]

/-- **2-connected to 3-connected 4-cycle characterization**: a finite `2`-vertex-connected planar
map `M` with `4 ≤ Nat.card V` is `3`-vertex-connected iff every simple 4-cycle
`[.inl a, .inr f, .inl b, .inr g]` in `Λ(G)` corresponds to an edge `s(a, b)` shared by `f` and
`g`. -/
theorem isVertexConnected_three_iff_no_bad_fourCycle (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    (hcard : 4 ≤ Nat.card V) :
    G.IsVertexConnected 3 ↔
      ∀ (a b : V) (f g : Face M), a ≠ b → f ≠ g →
        VertexIncidentFace M a f → VertexIncidentFace M b f →
        VertexIncidentFace M a g → VertexIncidentFace M b g →
        EdgeIncidentFace M s(a, b) f ∧ EdgeIncidentFace M s(a, b) g := by
  constructor
  · intro h3 a b f g hab hfg haf hbf hag hbg
    have h := shared_edge_of_two_vertices_two_faces h3 M hab hfg haf hbf hag hbg
    exact ⟨h.2.1, h.2.2⟩
  · intro hgood
    classical
    have _ : Finite (Face M) := finite_face M
    rw [isVertexConnected_iff]
    refine ⟨?_, fun S hSlt ↦ ?_⟩
    · rw [ENat.card_eq_coe_natCard]; exact_mod_cast hcard
    · by_contra hcut
      have hmin_ex : ∃ T : Set V, IsMinVertexCut G T := by
        let _ : Fintype (Set V) := Fintype.ofFinite (Set V)
        let Cuts : Finset (Set V) := Finset.univ.filter fun T ↦ IsVertexCut G T
        have hne : Cuts.Nonempty :=
          ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isVertexCut_iff.mpr hcut⟩⟩
        obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image Cuts (fun T ↦ T.ncard) hne
        refine ⟨T, isMinVertexCut_iff.mpr ⟨(Finset.mem_filter.mp hTmem).2, fun U hU ↦ ?_⟩⟩
        rw [← (Set.toFinite T).cast_ncard_eq, ← (Set.toFinite U).cast_ncard_eq]
        exact_mod_cast hTmin U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
      obtain ⟨T, hTmin⟩ := hmin_ex
      have hTmin' := isMinVertexCut_iff.mp hTmin
      have hT_le_S : T.encard ≤ S.encard := hTmin'.2 S (isVertexCut_iff.mpr hcut)
      have hT_ge2 : (2 : ENat) ≤ T.encard := by
        by_contra hlt; push Not at hlt
        exact isVertexCut_iff.mp hTmin'.1 ((isVertexConnected_iff.mp h2).2 hlt)
      have hT_eq2 : T.encard = 2 := by
        have hlt3 : T.encard < 3 := lt_of_le_of_lt hT_le_S hSlt
        have hfinT : T.Finite := Set.toFinite T
        rw [← hfinT.cast_ncard_eq] at hT_ge2 hlt3 ⊢
        have h1 : 2 ≤ T.ncard := by exact_mod_cast hT_ge2
        have h2' : T.ncard < 3 := by exact_mod_cast hlt3
        have : T.ncard = 2 := by omega
        exact_mod_cast this
      obtain ⟨C, hsep, hVC⟩ := lem_separating_of_isMinVertexCut h2 M hTmin
      have hsep' := (isGSeparatingCycle_iff h2 M).mp hsep
      have hC_rad : IsSimpleCycleList (radialGraph M) C := hsep'.1
      have hlen_ev := hC_rad.even_length_radial
      -- Count `G`-vertices on `C`: since `C` alternates `V` and `Face`, `C.length = 2 * |V_G(C)| =
      -- 4`.
      have hC_len : C.length = 4 := by
        -- Rotate `C` so `C[0]` is `.inl _`, then map `i : Fin (C.length / 2) ↦ C[2i]` into `T`.
        rw [isSimpleCycleList_iff] at hC_rad
        rcases hlen_ev with ⟨⟨m, hm⟩, hge4⟩
        have hm2 : 2 ≤ m := by omega
        have hlen_m : C.length = 2 * m := by omega
        have halt : ∀ i : ℕ, (hi : i < C.length) →
            (C[i]'hi).isLeft ≠ (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))).isLeft := by
          intro i hi
          have hadj := hC_rad.2.2 i hi
          cases h1 : C[i]'hi <;> cases h2' : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) <;>
            simp_all
        -- Either even indices are `.inl` or odd indices are `.inl`; in either case there are `m`
        -- distinct vertices of `G` in `C`!
        let off : ℕ := if (C[0]'(by omega)).isLeft then 0 else 1
        have hpar : ∀ t : ℕ, (ht : 2 * t + off < C.length) → (C[2 * t + off]'ht).isLeft = true := by
          intro t
          induction t with
          | zero =>
            intro ht
            by_cases h0 : (C[0]'(by omega)).isLeft = true
            · have hoff : off = 0 := by simp [off, h0]
              simpa [hoff] using h0
            · have hoff : off = 1 := by simp [off, h0]
              have h1 := halt 0 (by omega)
              simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < C.length)] at h1
              have h0f : (C[0]'(by omega)).isLeft = false := Bool.eq_false_iff.mpr h0
              rw [h0f] at h1
              have h1t : (C[1]'(by omega)).isLeft = true := by
                cases h1' : (C[1]'(by omega)).isLeft
                · exact (h1 h1'.symm).elim
                · rfl
              simpa [hoff] using h1t
          | succ t ih =>
            intro ht
            have h1 := ih (by omega)
            have h2a := halt (2 * t + off) (by omega)
            have h2b := halt (2 * t + off + 1) (by omega)
            simp only [Nat.mod_eq_of_lt (by omega : 2 * t + off + 1 < C.length)] at h2a
            have heq_idx : (2 * t + off + 1 + 1) % C.length = 2 * (t + 1) + off := by
              rw [show 2 * t + off + 1 + 1 = 2 * (t + 1) + off by omega, Nat.mod_eq_of_lt ht]
            simp only [heq_idx] at h2b
            cases ha : (C[2 * t + off + 1]'(by omega)).isLeft <;>
              cases hb : (C[2 * (t + 1) + off]'ht).isLeft <;> simp_all
        let pick : Fin m → V := fun t ↦
          match h : C[2 * t.1 + off]'(by dsimp only [off]; split_ifs <;> omega) with
          | .inl v => v
          | .inr _ => False.elim (by
              have := hpar t.1 (by dsimp only [off]; split_ifs <;> omega)
              rw [h] at this; simp at this)
        have hpick_mem : ∀ t : Fin m, pick t ∈ T := by
          intro t
          rw [← hVC, mem_radialVerts]
          dsimp only [pick]
          split
          · rename_i v hv; rw [← hv]; exact List.getElem_mem _
          · rename_i f hf
            have := hpar t.1 (by dsimp only [off]; split_ifs <;> omega)
            rw [hf] at this; simp at this
        have hpick_inj : Function.Injective pick := by
          intro t₁ t₂ heq
          have h1 : C[2 * t₁.1 + off]'(by dsimp only [off]; split_ifs <;> omega) =
            .inl (pick t₁) := by
            dsimp only [pick]; split
            · rename_i v hv; exact hv
            · rename_i f hf
              have := hpar t₁.1 (by dsimp only [off]; split_ifs <;> omega)
              rw [hf] at this; simp at this
          have h2' : C[2 * t₂.1 + off]'(by dsimp only [off]; split_ifs <;> omega) =
            .inl (pick t₂) := by
            dsimp only [pick]; split
            · rename_i v hv; exact hv
            · rename_i f hf
              have := hpar t₂.1 (by dsimp only [off]; split_ifs <;> omega)
              rw [hf] at this; simp at this
          have hidx := (List.Nodup.getElem_inj_iff hC_rad.2.1).mp
            (h1.trans ((congrArg Sum.inl heq).trans h2'.symm))
          exact Fin.ext (by omega)
        have hle2 : m ≤ 2 := by
          have hcard_le : (Set.range pick).ncard ≤ T.ncard :=
            Set.ncard_le_ncard (by rintro _ ⟨t, rfl⟩; exact hpick_mem t) (Set.toFinite T)
          have hT_ncard : T.ncard = 2 := by
            rw [← (Set.toFinite T).cast_ncard_eq] at hT_eq2
            exact_mod_cast hT_eq2
          rw [hT_ncard, Set.ncard_range_of_injective hpick_inj, Nat.card_fin] at hcard_le
          exact hcard_le
        omega
      -- Write `C` explicitly as a 4-cycle `[a, f, b, g]` (or `[f, a, g, b]`) and show it cannot
      -- be `G`-separating because `{triFace d, triFace d.symm}` fills one Jordan side!
      rcases hsep' with ⟨hC_rad', J, ⟨u, hu, huF⟩, ⟨v, hv, hvT⟩⟩
      rw [isSimpleCycleList_iff] at hC_rad'
      have h4cases : ∃ (a b : V) (f g : Face M), a ≠ b ∧ f ≠ g ∧
          VertexIncidentFace M a f ∧ VertexIncidentFace M b f ∧
          VertexIncidentFace M a g ∧ VertexIncidentFace M b g ∧
          cycleEdges C = {s(.inl a, .inr f), s(.inr f, .inl b), s(.inl b, .inr g),
            s(.inr g, .inl a)} ∧
          radialVerts C = {a, b} := by
        match hCeq : C with
        | [x0, x1, x2, x3] =>
          have h01 := hC_rad'.2.2 0 (by simp)
          have h12 := hC_rad'.2.2 1 (by simp)
          have h23 := hC_rad'.2.2 2 (by simp)
          have h30 := hC_rad'.2.2 3 (by simp)
          simp only [List.length_cons, List.length_nil] at h01 h12 h23 h30
          have hnd : [x0, x1, x2, x3].Nodup := hCeq ▸ hC_rad'.2.1
          rcases x0 with a | f <;> rcases x1 with b | f1 <;>
            rcases x2 with c | g <;> rcases x3 with d | g1
          all_goals try (exfalso; exact radialGraph_adj_inl_inl M _ _ h01)
          all_goals try (exfalso; exact radialGraph_adj_inr_inr M _ _ h01)
          all_goals try (exfalso; exact radialGraph_adj_inl_inl M _ _ h12)
          all_goals try (exfalso; exact radialGraph_adj_inr_inr M _ _ h12)
          all_goals try (exfalso; exact radialGraph_adj_inl_inl M _ _ h23)
          all_goals try (exfalso; exact radialGraph_adj_inr_inr M _ _ h23)
          · -- `[.inl a, .inr f1, .inl c, .inr g1]`
            refine ⟨a, c, f1, g1, ?_, ?_, h01, h12, h30, h23, ?_, ?_⟩
            · intro h; subst h; simp at hnd
            · intro h; subst h; simp at hnd
            · ext e; simp only [mem_cycleEdges, Set.mem_insert_iff,
                Set.mem_singleton_iff, List.length_cons, List.length_nil]
              constructor
              · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨0, by decide, rfl⟩
                · exact ⟨1, by decide, rfl⟩
                · exact ⟨2, by decide, rfl⟩
                · exact ⟨3, by decide, rfl⟩
            · ext w; simp
          · -- `[.inr f, .inl b, .inr g, .inl d]`
            refine ⟨b, d, f, g, ?_, ?_, h01, h30, h12, h23, ?_, ?_⟩
            · intro h; subst h; simp at hnd
            · intro h; subst h; simp at hnd
            · ext e; simp only [mem_cycleEdges, Set.mem_insert_iff,
                Set.mem_singleton_iff, List.length_cons, List.length_nil]
              constructor
              · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [Sym2.eq_swap]
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨0, by decide, Sym2.eq_swap⟩
                · exact ⟨3, by decide, Sym2.eq_swap⟩
                · exact ⟨2, by decide, Sym2.eq_swap⟩
                · exact ⟨1, by decide, Sym2.eq_swap⟩
            · ext w; simp
        | [] => simp at hC_len
        | [_] => simp at hC_len
        | [_, _] => simp at hC_len
        | [_, _, _] => simp at hC_len
        | _ :: _ :: _ :: _ :: _ :: _ => simp at hC_len
      obtain ⟨a, b, f, g, hab, hfg, haf, hbf, hag, hbg, hE_eq, hV_eq⟩ := h4cases
      obtain ⟨hed_f, hed_g⟩ := hgood a b f g hab hfg haf hbf hag hbg
      -- Get the dart `d` with `d.edge = s(a, b)` and `faceOf M d = f`, `faceOf M d.symm = g`.
      obtain ⟨d, hdf, hd_edge⟩ := (edgeIncidentFace_iff M).mp hed_f
      have hdg : faceOf M d.symm = g := by
        have h1 := (edgeIncidentFace_iff_eq_faceOf_or_symm M d g).mp (hd_edge ▸ hed_g)
        rcases h1 with rfl | h2'
        · exact (hfg hdf.symm).elim
        · exact h2'.symm
      -- Compare `χJ` with `χ2 := 1_{triFace d, triFace d.symm}` via
      -- `faceColor_sub_const_of_same_jump`!
      let χJ : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦ if J.faceSide F then 1 else 0
      let χ2 : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦
        if F = triFace h2 M d ∨ F = triFace h2 M d.symm then 1 else 0
      have hsame_ab : ∀ x : (augRadialGraph M).Dart,
          χJ (faceOf (augRadialMap h2 M) x) - χJ (faceOf (augRadialMap h2 M) x.symm) =
            χ2 (faceOf (augRadialMap h2 M) x) - χ2 (faceOf (augRadialMap h2 M) x.symm) := by
        intro x
        have hJ_x : χJ (faceOf (augRadialMap h2 M) x) - χJ (faceOf (augRadialMap h2 M) x.symm) =
            if x.edge ∈ cycleEdges C then 1 else 0 := by
          by_cases hx : x.edge ∈ cycleEdges C
          · simp only [hx, ↓reduceIte]
            rcases hx with ⟨i, hi, hedge⟩
            have hadj_aug := radialGraph_le_augRadialGraph M (hC_rad'.2.2 i hi)
            have hsides := J.cycle_dart_sides i hi hadj_aug
            dsimp only at hsides
            rcases Sym2.eq_iff.mp hedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · have heq : x = ⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))),
                  hadj_aug⟩ := by apply Dart.ext; exact Prod.ext h1 h2'
              rw [heq]; dsimp only [χJ]; rw [hsides.1, hsides.2]; decide
            · have heq : x.symm = ⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))),
                  hadj_aug⟩ := by apply Dart.ext; exact Prod.ext h2' h1
              have heq' : x = (⟨(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))),
                  hadj_aug⟩ : (augRadialGraph M).Dart).symm := by rw [← heq, Dart.symm_symm]
              rw [heq', Dart.symm_symm]; dsimp only [χJ]; rw [hsides.1, hsides.2]; decide
          · simp only [hx, ↓reduceIte]
            dsimp only [χJ]
            rw [J.noncycle_edge_same_side x (fun i hi h ↦ hx ⟨i, hi, h⟩), sub_self]
        rw [hJ_x]
        have hE4_eq : cycleEdges C =
            {s(.inl d.fst, .inr (faceOf M d)), s(.inr (faceOf M d), .inl d.snd),
             s(.inl d.snd, .inr (faceOf M d.symm)), s(.inr (faceOf M d.symm), .inl d.fst)} := by
          rw [hE_eq, hdf, hdg]
          rcases Sym2.eq_iff.mp hd_edge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rw [h1, h2']
          · rw [h1, h2']
            ext e
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (rfl | rfl | rfl | rfl)
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        rw [hE4_eq]
        dsimp only [χ2]
        convert triFace_pair_jump h2 M d x
      -- By `faceColor_sub_const_of_same_jump`, `χJ - χ2` is constant!
      have hconst := faceColor_sub_const_of_same_jump (augRadialGraph_connected h2 M)
        (augRadialMap h2 M) χJ χ2 hsame_ab
      -- Both `u` and `v` are outside `{a, b}`, so darts at `u` and `v` are ≠ `d, d.symm`,
      -- giving `χ2 = 0` at both `u` and `v`, forcing `χJ` equal at `u` and `v` — contradiction!
      obtain ⟨u', _, hu'⟩ := h2.exists_adj_compl_of_two u u
      obtain ⟨v', _, hv'⟩ := h2.exists_adj_compl_of_two v v
      let du : G.Dart := ⟨(u, u'), hu'⟩
      let dv : G.Dart := ⟨(v, v'), hv'⟩
      have hu_nab : u ≠ a ∧ u ≠ b := by
        have : u ∉ radialVerts C := hu
        rw [hV_eq] at this; simpa using this
      have hv_nab : v ≠ a ∧ v ≠ b := by
        have : v ∉ radialVerts C := hv
        rw [hV_eq] at this; simpa using this
      have hdu_ne : du ≠ d ∧ du ≠ d.symm := by
        have hpair_d : (d.fst = a ∧ d.snd = b) ∨ (d.fst = b ∧ d.snd = a) := Sym2.eq_iff.mp hd_edge
        constructor <;> intro h
        · have hf := congrArg (fun q : G.Dart ↦ q.fst) h
          rcases hpair_d with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu_nab.1 (hf.trans h1)
          · exact hu_nab.2 (hf.trans h1)
        · have hf := congrArg (fun q : G.Dart ↦ q.fst) h
          rcases hpair_d with ⟨_, h2'⟩ | ⟨_, h2'⟩
          · exact hu_nab.2 (hf.trans h2')
          · exact hu_nab.1 (hf.trans h2')
      have hdv_ne : dv ≠ d ∧ dv ≠ d.symm := by
        have hpair_d : (d.fst = a ∧ d.snd = b) ∨ (d.fst = b ∧ d.snd = a) := Sym2.eq_iff.mp hd_edge
        constructor <;> intro h
        · have hf := congrArg (fun q : G.Dart ↦ q.fst) h
          rcases hpair_d with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv_nab.1 (hf.trans h1)
          · exact hv_nab.2 (hf.trans h1)
        · have hf := congrArg (fun q : G.Dart ↦ q.fst) h
          rcases hpair_d with ⟨_, h2'⟩ | ⟨_, h2'⟩
          · exact hv_nab.2 (hf.trans h2')
          · exact hv_nab.1 (hf.trans h2')
      have hχ2_u : χ2 (triFace h2 M du) = 0 := by
        simp [χ2, (triFace_bijective h2 M).1.eq_iff, hdu_ne.1, hdu_ne.2]
      have hχ2_v : χ2 (triFace h2 M dv) = 0 := by
        simp [χ2, (triFace_bijective h2 M).1.eq_iff, hdv_ne.1, hdv_ne.2]
      have hχJ_u : χJ (triFace h2 M du) = 0 := by
        have hside := J.incident_face_eq_vertSide hu
          ((vertexIncidentFace_triFace_iff h2 M du (.inl u)).mpr (Or.inl rfl))
        simp [χJ, hside, huF]
      have hχJ_v : χJ (triFace h2 M dv) = 1 := by
        have hside := J.incident_face_eq_vertSide hv
          ((vertexIncidentFace_triFace_iff h2 M dv (.inl v)).mpr (Or.inl rfl))
        simp [χJ, hside, hvT]
      have heq := hconst (triFace h2 M du) (triFace h2 M dv)
      rw [hχJ_u, hχ2_u, hχJ_v, hχ2_v] at heq
      exact absurd heq (by decide)

omit [Finite V] in
/-- Every simple cycle `C` in `Λ(G)` has `C.length = 2 * (radialVerts C).ncard`. -/
theorem radial_cycle_length_eq_two_mul_ncard (M : PlanarMap G) {C : List (V ⊕ Face M)}
    (hC : IsSimpleCycleList (radialGraph M) C) :
    C.length = 2 * (radialVerts C).ncard := by
  classical
  have hlen_ev := hC.even_length_radial
  rw [isSimpleCycleList_iff] at hC
  rcases hlen_ev with ⟨⟨m, hm⟩, hge4⟩
  have hlen_m : C.length = 2 * m := by omega
  have halt : ∀ i : ℕ, (hi : i < C.length) →
      (C[i]'hi).isLeft ≠ (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))).isLeft := by
    intro i hi
    have hadj := hC.2.2 i hi
    cases h1 : C[i]'hi <;> cases h2' : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) <;>
      simp_all
  let off : ℕ := if (C[0]'(by omega)).isLeft then 0 else 1
  have hpar : ∀ k : ℕ, (hk : k < C.length) →
      (C[k]'hk).isLeft = decide (k % 2 = off) := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_cases h0 : (C[0]'hk).isLeft = true
      · have hoff : off = 0 := by simp [off, h0]
        simp [h0, hoff]
      · have hoff : off = 1 := by simp [off, h0]
        have h0f : (C[0]'hk).isLeft = false := Bool.eq_false_iff.mpr h0
        simp [h0f, hoff]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hne := halt k (by omega)
      simp only [Nat.mod_eq_of_lt hk] at hne
      rw [hprev] at hne
      have hoff01 : off = 0 ∨ off = 1 := by
        dsimp only [off]; split_ifs <;> simp
      rcases hoff01 with hoff | hoff <;> rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hk1' : (k + 1) % 2 = 1 := by omega
        rw [hoff, hk0] at hne; rw [hoff, hk1']
        cases hcur : (C[k + 1]'hk).isLeft <;> simp_all
      · have hk1' : (k + 1) % 2 = 0 := by omega
        rw [hoff, hk1] at hne; rw [hoff, hk1']
        cases hcur : (C[k + 1]'hk).isLeft <;> simp_all
      · have hk1' : (k + 1) % 2 = 1 := by omega
        rw [hoff, hk0] at hne; rw [hoff, hk1']
        cases hcur : (C[k + 1]'hk).isLeft <;> simp_all
      · have hk1' : (k + 1) % 2 = 0 := by omega
        rw [hoff, hk1] at hne; rw [hoff, hk1']
        cases hcur : (C[k + 1]'hk).isLeft <;> simp_all
  let pick : Fin m → V := fun t ↦
    match h : C[2 * t.1 + off]'(by dsimp only [off]; split_ifs <;> omega) with
    | .inl v => v
    | .inr _ => False.elim (by
        have hp := hpar (2 * t.1 + off) (by dsimp only [off]; split_ifs <;> omega)
        rw [h] at hp; dsimp only [off] at hp; split_ifs at hp <;> simp at hp)
  have hpick_val : ∀ t : Fin m,
      C[2 * t.1 + off]'(by dsimp only [off]; split_ifs <;> omega) = .inl (pick t) := by
    intro t; dsimp only [pick]; split
    · rename_i v hv; exact hv
    · rename_i f hf
      have hp := hpar (2 * t.1 + off) (by dsimp only [off]; split_ifs <;> omega)
      rw [hf] at hp; dsimp only [off] at hp; split_ifs at hp <;> simp at hp
  have hpick_inj : Function.Injective pick := by
    intro t₁ t₂ heq
    have hidx := (List.Nodup.getElem_inj_iff hC.2.1).mp
      ((hpick_val t₁).trans ((congrArg Sum.inl heq).trans (hpick_val t₂).symm))
    exact Fin.ext (by omega)
  have hrange : Set.range pick = radialVerts C := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      rw [mem_radialVerts, ← hpick_val t]; exact List.getElem_mem _
    · intro hv
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
      have hp := hpar k hk
      rw [hvk] at hp
      have hmod : k % 2 = off := of_decide_eq_true hp.symm
      refine ⟨⟨k / 2, by dsimp only [off] at hmod; split_ifs at hmod <;> omega⟩, ?_⟩
      have hidx : 2 * (k / 2) + off = k := by omega
      have h1 := hpick_val ⟨k / 2, by dsimp only [off] at hmod; split_ifs at hmod <;> omega⟩
      simp only [hidx, hvk] at h1
      exact Sum.inl.inj h1.symm
  rw [← hrange, Set.ncard_range_of_injective hpick_inj, Nat.card_fin, hlen_m]


end RadialFaces

end Papers.arxiv_2607_13677
