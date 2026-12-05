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

public import Papers.arxiv_2607_13677.PlanarMapCert

/-!
# Completeness of Combinatorial Planar Map Local Certification

This module proves `exists_planarMapCert`: given any finite connected nontrivial Wagner-planar
graph `G` with a combinatorial planar map `M : SimpleGraph.PlanarMap G`, injective identifiers
`id`, chosen rotation roots `rotRoot`, chosen face roots `faceRoot`, face-level payload
`facePayload`, and per-dart auxiliary payload `dartAux`, there exists a `PlanarMapCert` assignment
using `5`-degeneracy edge ownership (`≤ 5` owned edges per vertex) that is accepted at every vertex
by `checkPlanarMapCert` with all `ℕ` fields bounded by `max idBound (6 * |V| + 2)`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section PlanarMapCertComplete

/-- **Completeness of `PlanarMapCert`**: given a finite connected nontrivial Wagner-planar graph
`G` with planar map `M`, injective identifiers `id`, chosen rotation roots `rotRoot`, chosen face
roots `faceRoot`, face payload `facePayload`, and per-dart auxiliary payload `dartAux`, there
exists a `PlanarMapCert` assignment accepted at every vertex, with `≤ 5` owned edges per vertex,
matching `edgeOutDart`/`edgeInDart` records, and all `ℕ` fields bounded by
`max idBound (6 * |V| + 2)`. -/
theorem exists_planarMapCert {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hW : G.IsWagnerPlanar) (hconn : G.Connected) (hnt : Nontrivial V)
    (M : PlanarMap G) {P A : Type} [DecidableEq P] [DecidableEq A]
    {id : V → ℕ} (hid : Function.Injective id) {idBound : ℕ} (hid_lt : ∀ v, id v < idBound)
    (rotRoot : V → G.Dart) (hrotRoot : ∀ v, (rotRoot v).fst = v)
    (faceRoot : Face M → G.Dart) (hfaceRoot : ∀ f, faceOf M (faceRoot f) = f)
    (facePayload : Face M → P) (dartAux : G.Dart → A) :
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    ∃ cert : V → PlanarMapCert P A,
      (∀ v : V,
        checkPlanarMapCert (id v) (cert v)
          ((G.neighborFinset v).image fun u ↦ (id u, cert u)) = true) ∧
      (∀ d : G.Dart,
        let eRot := permOrbitEquiv M.rot (rotRoot d.fst)
        let eFace := permOrbitEquiv M.facePerm (faceRoot (faceOf M d))
        let r : DartRec P A :=
          ⟨(eRot.symm ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot d.fst)⟩).1,
           id (M.rot d).snd,
           (id (faceRoot (faceOf M d)).fst, id (faceRoot (faceOf M d)).snd),
           (eFace.symm ⟨d, (faceOf_eq_iff M).mp (hfaceRoot (faceOf M d))⟩).1,
           permOrbitPeriod M.facePerm (faceRoot (faceOf M d)),
           facePayload (faceOf M d),
           dartAux d⟩
        edgeOutDart (id d.fst) (id d.snd) (cert d.fst) (cert d.snd) = some r ∧
        edgeInDart (id d.snd) (id d.fst) (cert d.snd) (cert d.fst) = some r) ∧
      (∀ v : V,
        let B := max idBound (6 * Fintype.card V + 2)
        (cert v).owned.length ≤ 5 ∧
        (∀ e ∈ (cert v).owned,
          e.otherId ≤ B ∧
          e.fwd.rotIdx ≤ B ∧ e.fwd.rotNextId ≤ B ∧ e.fwd.faceId.1 ≤ B ∧ e.fwd.faceId.2 ≤ B ∧
          e.fwd.faceIdx ≤ B ∧ e.fwd.faceLen ≤ B ∧
          (∃ f : Face M, e.fwd.faceData = facePayload f) ∧
          (∃ d : G.Dart, e.fwd.aux = dartAux d) ∧
          e.bwd.rotIdx ≤ B ∧ e.bwd.rotNextId ≤ B ∧ e.bwd.faceId.1 ≤ B ∧ e.bwd.faceId.2 ≤ B ∧
          e.bwd.faceIdx ≤ B ∧ e.bwd.faceLen ≤ B ∧
          (∃ f : Face M, e.bwd.faceData = facePayload f) ∧
          (∃ d : G.Dart, e.bwd.aux = dartAux d)) ∧
        ((cert v).sumV.rootId ≤ B ∧ (cert v).sumV.dist ≤ B ∧ (cert v).sumV.parentId ≤ B ∧
          (cert v).sumV.subSum ≤ B ∧ (cert v).sumV.totalSum ≤ B) ∧
        ((cert v).sumE.rootId ≤ B ∧ (cert v).sumE.dist ≤ B ∧ (cert v).sumE.parentId ≤ B ∧
          (cert v).sumE.subSum ≤ B ∧ (cert v).sumE.totalSum ≤ B) ∧
        ((cert v).sumF.rootId ≤ B ∧ (cert v).sumF.dist ≤ B ∧ (cert v).sumF.parentId ≤ B ∧
          (cert v).sumF.subSum ≤ B ∧ (cert v).sumF.totalSum ≤ B)) := by
  classical
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  -- Step 1: 5-degeneracy ordering `ord : Fin (Nat.card V) ≃ V` giving `≤ 5` earlier neighbors.
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp (planar_isDegenerate_five hW)
  have hord_le : ∀ v : V, (G.earlierNeighborFinset ord (ord.symm v)).card ≤ 5 := fun v ↦
    (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord) (ord.symm v)
  -- Step 2: Canonical `DartRec` for every dart `d : G.Dart`.
  have hrot_per_eq : ∀ v : V, permOrbitPeriod M.rot (rotRoot v) = G.degree v := fun v ↦ by
    have hbij : {d : G.Dart // M.rot.SameCycle (rotRoot v) d} ≃ G.neighborFinset v :=
      { toFun := fun x ↦ ⟨x.1.snd, (G.mem_neighborFinset v x.1.snd).mpr (by
          have hfst : x.1.fst = v := by
            obtain ⟨k, hk⟩ := x.2
            have hpow : ∀ (m : ℕ) (d : G.Dart), ((M.rot ^ m) d).fst = d.fst := by
              intro m; induction m with | zero => intro _; rfl | succ m ih =>
                intro d; rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih]
            rw [← hk, perm_zpow_mod_period M.rot (rotRoot v) k, hpow, hrotRoot v]
          exact Eq.mp (congrArg (fun u ↦ G.Adj u x.1.snd) hfst) x.1.adj)⟩
        invFun := fun u ↦ ⟨⟨(v, u.1), (G.mem_neighborFinset v u.1).mp u.2⟩,
          M.sameCycle_of_fst_eq _ _ (hrotRoot v)⟩
        left_inv := fun x ↦ by
          apply Subtype.ext; apply SimpleGraph.Dart.ext
          have hfst : x.1.fst = v := by
            obtain ⟨k, hk⟩ := x.2
            have hpow : ∀ (m : ℕ) (d : G.Dart), ((M.rot ^ m) d).fst = d.fst := by
              intro m; induction m with | zero => intro _; rfl | succ m ih =>
                intro d; rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih]
            rw [← hk, perm_zpow_mod_period M.rot (rotRoot v) k, hpow, hrotRoot v]
          exact Prod.ext hfst.symm rfl
        right_inv := fun _ ↦ rfl }
    have h1 := Fintype.card_congr ((permOrbitEquiv M.rot (rotRoot v)).trans hbij)
    rw [Fintype.card_fin, Fintype.card_coe, G.card_neighborFinset_eq_degree v] at h1
    exact h1
  let mkDartRec : G.Dart → DartRec P A := fun d ↦
    let eRot := permOrbitEquiv M.rot (rotRoot d.fst)
    let eFace := permOrbitEquiv M.facePerm (faceRoot (faceOf M d))
    ⟨(eRot.symm ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot d.fst)⟩).1,
     id (M.rot d).snd,
     (id (faceRoot (faceOf M d)).fst, id (faceRoot (faceOf M d)).snd),
     (eFace.symm ⟨d, (faceOf_eq_iff M).mp (hfaceRoot (faceOf M d))⟩).1,
     permOrbitPeriod M.facePerm (faceRoot (faceOf M d)),
     facePayload (faceOf M d),
     dartAux d⟩
  -- Step 3: Build owned edge list at each vertex `v` from `G.earlierNeighborFinset`.
  let ownList (v : V) : List (OwnedEdgeRec P A) :=
    (G.earlierNeighborFinset ord (ord.symm v)).toList.attach.map fun ⟨j, hj⟩ ↦
      have hadj : G.Adj v (ord j) := by
        have hm := (G.mem_earlierNeighborFinset).mp (Finset.mem_toList.mp hj)
        simpa using hm.2.symm
      ⟨id (ord j), mkDartRec ⟨(v, ord j), hadj⟩, mkDartRec ⟨(ord j, v), hadj.symm⟩⟩
  have hown_len : ∀ v : V, (ownList v).length ≤ 5 := fun v ↦ by
    simpa [ownList] using hord_le v
  have hown_mem_iff : ∀ (v : V) (e : OwnedEdgeRec P A),
      e ∈ ownList v ↔
        ∃ (w : V) (hadj : G.Adj v w), ord.symm w < ord.symm v ∧
          e = ⟨id w, mkDartRec ⟨(v, w), hadj⟩, mkDartRec ⟨(w, v), hadj.symm⟩⟩ := by
    intro v e
    simp only [ownList, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hm := (G.mem_earlierNeighborFinset).mp (Finset.mem_toList.mp hj)
      refine ⟨ord j, by simpa using hm.2.symm, by simpa using hm.1, rfl⟩
    · rintro ⟨w, hadj, hlt, rfl⟩
      refine ⟨ord.symm w, Finset.mem_toList.mpr (G.mem_earlierNeighborFinset.mpr
        ⟨hlt, by simpa using hadj.symm⟩), ?_⟩
      simp
  have hown_nodup : ∀ v : V, ((ownList v).map OwnedEdgeRec.otherId).Nodup := fun v ↦ by
    have hmap : (ownList v).map OwnedEdgeRec.otherId =
        (G.earlierNeighborFinset ord (ord.symm v)).toList.map (fun j ↦ id (ord j)) := by
      apply List.ext_getElem
      · simp [ownList]
      · intro i h1 h2
        simp [ownList]
    rw [hmap]
    exact (Finset.nodup_toList _).map (hid.comp ord.injective)
  -- Step 4: Build `sumV`, `sumE`, `sumF` via `exists_spanSumCert`.
  obtain ⟨sumV, hsumV_ok, hsumV_bd⟩ := exists_spanSumCert hconn hid (fun _ ↦ 1)
  obtain ⟨sumE, hsumE_ok, hsumE_bd⟩ := exists_spanSumCert hconn hid (fun v ↦ (ownList v).length)
  let fw (v : V) : ℕ :=
    ((ownList v).map fun e ↦
      (if e.fwd.faceIdx = 0 then 1 else 0) + (if e.bwd.faceIdx = 0 then 1 else 0)).sum
  obtain ⟨sumF, hsumF_ok, hsumF_bd⟩ := exists_spanSumCert hconn hid fw
  let cert : V → PlanarMapCert P A := fun v ↦ ⟨ownList v, sumV v, sumE v, sumF v⟩
  -- Key lookup formulas: `edgeOutDart` and `edgeInDart` recover `mkDartRec`!
  have hlookup : ∀ d : G.Dart,
      edgeOutDart (id d.fst) (id d.snd) (cert d.fst) (cert d.snd) = some (mkDartRec d) ∧
      edgeInDart (id d.snd) (id d.fst) (cert d.snd) (cert d.fst) = some (mkDartRec d) := by
    intro d
    have hne : ord.symm d.fst ≠ ord.symm d.snd := fun h ↦ G.ne_of_adj d.adj (ord.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he_mem : ⟨id d.fst, mkDartRec d.symm, mkDartRec d⟩ ∈ ownList d.snd :=
        (hown_mem_iff d.snd _).mpr ⟨d.fst, d.adj.symm, hlt, rfl⟩
      have hf2 : (ownList d.snd).find? (fun x ↦ decide (x.otherId = id d.fst)) =
          some ⟨id d.fst, mkDartRec d.symm, mkDartRec d⟩ :=
        (find?_eq_some_iff_of_nodup_otherId (hown_nodup d.snd)).mpr ⟨he_mem, rfl⟩
      have hf1 : (ownList d.fst).find? (fun x ↦ decide (x.otherId = id d.snd)) = none := by
        cases h : (ownList d.fst).find? (fun x ↦ decide (x.otherId = id d.snd)) with
        | none => rfl
        | some e =>
          obtain ⟨he, hid_e⟩ := (find?_eq_some_iff_of_nodup_otherId (hown_nodup d.fst)).mp h
          obtain ⟨w, _, hwlt, rfl⟩ := (hown_mem_iff d.fst e).mp he
          have : w = d.snd := hid hid_e
          subst this; exact (lt_asymm hlt hwlt).elim
      exact ⟨by simp [edgeOutDart_eq, cert, hf1, hf2], by simp [edgeInDart_eq, cert, hf2]⟩
    · have he_mem : ⟨id d.snd, mkDartRec d, mkDartRec d.symm⟩ ∈ ownList d.fst :=
        (hown_mem_iff d.fst _).mpr ⟨d.snd, d.adj, hgt, rfl⟩
      have hf1 : (ownList d.fst).find? (fun x ↦ decide (x.otherId = id d.snd)) =
          some ⟨id d.snd, mkDartRec d, mkDartRec d.symm⟩ :=
        (find?_eq_some_iff_of_nodup_otherId (hown_nodup d.fst)).mpr ⟨he_mem, rfl⟩
      have hf2 : (ownList d.snd).find? (fun x ↦ decide (x.otherId = id d.fst)) = none := by
        cases h : (ownList d.snd).find? (fun x ↦ decide (x.otherId = id d.fst)) with
        | none => rfl
        | some e =>
          obtain ⟨he, hid_e⟩ := (find?_eq_some_iff_of_nodup_otherId (hown_nodup d.snd)).mp h
          obtain ⟨w, _, hwlt, rfl⟩ := (hown_mem_iff d.snd e).mp he
          have : w = d.fst := hid hid_e
          subst this; exact (lt_asymm hgt hwlt).elim
      exact ⟨by simp [edgeOutDart_eq, cert, hf1], by simp [edgeInDart_eq, cert, hf2, hf1]⟩
  -- Compute exact sums `|E|` and `|F|` to verify Euler's formula `sumV + sumF = sumE + 2`!
  have hsumE_eq : (∑ v : V, (ownList v).length) = G.edgeFinset.card := by
    have h1 : ∀ v : V, (ownList v).length = (G.earlierNeighborFinset ord (ord.symm v)).card :=
      fun v ↦ by simp [ownList]
    simp_rw [h1]
    rw [SimpleGraph.card_edgeFinset_eq_sum_card_earlierNeighborFinset G ord]
    exact Fintype.sum_equiv ord.symm _ _ fun _ ↦ rfl
  have hcard_dart_eq : Fintype.card G.Dart = 2 * G.edgeFinset.card := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : Fintype.card G.Dart = ∑ v : V, G.degree v := by
      let eD : G.Dart ≃ Σ v : V, G.neighborFinset v :=
        { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, (G.mem_neighborFinset d.fst d.snd).mpr d.adj⟩⟩
          invFun := fun x ↦ ⟨(x.1, x.2.1), (G.mem_neighborFinset x.1 x.2.1).mp x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eD, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Fintype.card_coe, G.card_neighborFinset_eq_degree v]
    omega
  have horb_symm_eq : TauCeti.orbitCount G.dartSymmPerm = G.edgeFinset.card := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    let φ : Quotient (Equiv.Perm.SameCycle.setoid G.dartSymmPerm) → G.edgeFinset :=
      Quotient.lift (fun d : G.Dart ↦ ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.edge_mem⟩)
        fun d₁ d₂ ⟨k, hk⟩ ↦ by
          apply Subtype.ext
          have hinv : G.dartSymmPerm * G.dartSymmPerm = 1 :=
            Equiv.Perm.ext fun d ↦ G.involutive_dartSymmPerm d
          have hz : ∀ m : ℤ,
              (G.dartSymmPerm ^ m) = 1 ∨ (G.dartSymmPerm ^ m) = G.dartSymmPerm := by
            intro m
            refine Int.induction_on m (Or.inl (zpow_zero _)) (fun _ ih ↦ ?_) (fun _ ih ↦ ?_)
            · rcases ih with h | h
              · exact Or.inr (by rw [zpow_add_one, h, one_mul])
              · exact Or.inl (by rw [zpow_add_one, h, hinv])
            · have hinv1 : G.dartSymmPerm⁻¹ = G.dartSymmPerm :=
                inv_eq_iff_mul_eq_one.mpr hinv
              rcases ih with h | h
              · exact Or.inr (by rw [zpow_sub_one, h, one_mul, hinv1])
              · exact Or.inl (by rw [zpow_sub_one, h, hinv1, hinv])
          rcases hz k with h1 | h1
          · rw [h1, Equiv.Perm.coe_one, id_eq] at hk; rw [hk]
          · rw [h1] at hk; rw [← hk]; exact (SimpleGraph.Dart.edge_symm d₁).symm
    have hbij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ heq
        induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        have hedge : d₁.edge = d₂.edge := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : d₁ = d₂ := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
          subst this; rfl
        · have : d₁.symm = d₂ := SimpleGraph.Dart.ext _ _ (Prod.ext h2 h1)
          exact Quotient.sound ⟨1, by rw [zpow_one, SimpleGraph.dartSymmPerm_apply, this]⟩
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u w =>
        have huw : G.Adj u w := SimpleGraph.mem_edgeFinset.mp he
        exact ⟨⟦⟨(u, w), huw⟩⟧, rfl⟩
    have hcard_eq := Fintype.card_congr (Equiv.ofBijective φ hbij)
    rwa [Fintype.card_coe] at hcard_eq
  have hsumF_eq : (∑ v : V, fw v) = TauCeti.orbitCount M.facePerm := by
    have hzero_iff : ∀ d : G.Dart, (mkDartRec d).faceIdx = 0 ↔ d = faceRoot (faceOf M d) := by
      intro d
      exact permOrbitEquiv_symm_zero_iff M.facePerm (faceRoot (faceOf M d))
        ⟨d, (faceOf_eq_iff M).mp (hfaceRoot (faceOf M d))⟩
    have hown_dart_sum : (∑ v : V, fw v) =
        ∑ d : G.Dart, if (mkDartRec d).faceIdx = 0 then 1 else 0 := by
      let OwnDom := Σ v : V,
        {j : Fin (Nat.card V) // j ∈ G.earlierNeighborFinset ord (ord.symm v)} × Bool
      let ownTo : OwnDom → G.Dart := fun ⟨v, ⟨j, hj⟩, b⟩ ↦
        have hadj : G.Adj v (ord j) := by
          simpa using (G.mem_earlierNeighborFinset.mp hj).2.symm
        if b then ⟨(v, ord j), hadj⟩ else ⟨(ord j, v), hadj.symm⟩
      let ownInv : G.Dart → OwnDom := fun d ↦
        if h : ord.symm d.snd < ord.symm d.fst then
          ⟨d.fst, ⟨ord.symm d.snd, G.mem_earlierNeighborFinset.mpr
            ⟨h, by simpa using d.adj.symm⟩⟩, true⟩
        else
          have hlt : ord.symm d.fst < ord.symm d.snd := by
            have hne : ord.symm d.fst ≠ ord.symm d.snd := fun heq ↦
              G.ne_of_adj d.adj (ord.symm.injective heq)
            rcases lt_or_gt_of_ne hne with h1 | h2
            · exact h1
            · exact (h h2).elim
          ⟨d.snd, ⟨ord.symm d.fst, G.mem_earlierNeighborFinset.mpr
            ⟨hlt, by simp [d.adj]⟩⟩, false⟩
      let eOwn : OwnDom ≃ G.Dart :=
        { toFun := ownTo
          invFun := ownInv
          left_inv := fun ⟨v, ⟨j, hj⟩, b⟩ ↦ by
            have hlt : j < ord.symm v := (G.mem_earlierNeighborFinset.mp hj).1
            cases b with
            | true =>
              have h1 : ord.symm (ord j) < ord.symm v := by simpa using hlt
              simp only [ownTo, ownInv, ↓reduceIte, h1, ↓reduceDIte]
              exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (ord.symm_apply_apply j)) rfl))
            | false =>
              have h1 : ¬ ord.symm v < ord.symm (ord j) := by
                simpa using not_lt_of_gt hlt
              simp only [ownTo, ownInv, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]
              exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (ord.symm_apply_apply j)) rfl))
          right_inv := fun d ↦ by
            by_cases h : ord.symm d.snd < ord.symm d.fst
            · have hinv : ownInv d = ⟨d.fst, ⟨ord.symm d.snd, G.mem_earlierNeighborFinset.mpr
                  ⟨h, by simpa using d.adj.symm⟩⟩, true⟩ := by
                dsimp only [ownInv]; exact dite_eq_left h
              rw [hinv]; apply SimpleGraph.Dart.ext; simp [ownTo]
            · have hlt : ord.symm d.fst < ord.symm d.snd := by
                have hne : ord.symm d.fst ≠ ord.symm d.snd := fun heq ↦
                  G.ne_of_adj d.adj (ord.symm.injective heq)
                rcases lt_or_gt_of_ne hne with h1 | h2
                · exact h1
                · exact (h h2).elim
              have hinv : ownInv d = ⟨d.snd, ⟨ord.symm d.fst, G.mem_earlierNeighborFinset.mpr
                  ⟨hlt, by simp [d.adj]⟩⟩, false⟩ := by
                dsimp only [ownInv]; exact dite_eq_right h
              rw [hinv]; apply SimpleGraph.Dart.ext; simp [ownTo] }
      rw [← Fintype.sum_equiv eOwn
        (fun x ↦ if (mkDartRec (eOwn x)).faceIdx = 0 then 1 else 0)
        (fun d ↦ if (mkDartRec d).faceIdx = 0 then 1 else 0) (fun _ ↦ rfl),
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, eOwn, ownTo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
      dsimp only [fw, ownList]
      rw [List.map_map]
      have hlist_to_finset : ∀ (S : Finset (Fin (Nat.card V)))
          (f : {j : Fin (Nat.card V) // j ∈ S} → ℕ),
          (S.toList.attach.map fun x ↦ f ⟨x.1, Finset.mem_toList.mp x.2⟩).sum =
            ∑ j : {j : Fin (Nat.card V) // j ∈ S}, f j := by
        intro S f
        have hperm : (S.toList.attach.map fun x ↦
            (⟨x.1, Finset.mem_toList.mp x.2⟩ : {j // j ∈ S})).Perm
            (Finset.univ : Finset {j // j ∈ S}).toList := by
          rw [List.perm_ext_iff_of_nodup]
          · intro x
            simp only [List.mem_map, List.mem_attach, true_and, Finset.mem_toList,
              Finset.mem_univ, iff_true]
            exact ⟨⟨x.1, Finset.mem_toList.mpr x.2⟩, rfl⟩
          · rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr (Finset.nodup_toList S))]
            intro a _ b _ hab
            exact Subtype.ext (congrArg (fun x : {j // j ∈ S} ↦ x.1) hab)
          · exact Finset.nodup_toList _
        have h1 := (hperm.map f).sum_eq
        rw [List.map_map] at h1
        have h2 : ((Finset.univ : Finset {j // j ∈ S}).toList.map f).sum =
            ∑ j : {j // j ∈ S}, f j := by
          rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
        exact h1.trans h2
      exact hlist_to_finset (G.earlierNeighborFinset ord (ord.symm v)) fun x ↦
        (if (mkDartRec ⟨(v, ord x.1),
            by simpa using (G.mem_earlierNeighborFinset.mp x.2).2.symm⟩).faceIdx = 0
          then 1 else 0) +
        (if (mkDartRec ⟨(ord x.1, v),
            by simpa using (G.mem_earlierNeighborFinset.mp x.2).2⟩).faceIdx = 0
          then 1 else 0)
    rw [hown_dart_sum, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    let eRoot : {d : G.Dart // (mkDartRec d).faceIdx = 0} ≃ Face M :=
      { toFun := fun d ↦ faceOf M d.1
        invFun := fun f ↦ ⟨faceRoot f, (hzero_iff (faceRoot f)).mpr (by rw [hfaceRoot f])⟩
        left_inv := fun d ↦ Subtype.ext ((hzero_iff d.1).mp d.2).symm
        right_inv := fun f ↦ hfaceRoot f }
    rw [← Finset.card_filter, ← Fintype.card_subtype, Fintype.card_congr eRoot]
  -- Check Euler equation `totalV + totalF = totalE + 2`.
  have heuler_nat : Fintype.card V + TauCeti.orbitCount M.facePerm = G.edgeFinset.card + 2 := by
    have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
      obtain ⟨u, huv⟩ := exists_ne v
      obtain ⟨p⟩ := hconn v u
      cases p with
      | nil => exact (huv rfl).elim
      | cons hadj _ => exact ⟨_, hadj⟩
    have hrot_orb := M.orbitCount_rot_eq_card hnoiso
    have h2 := M.dartEulerChar_eq_two
    rw [SimpleGraph.dartEulerChar_eq_sum_sub_card_mul_right, hrot_orb, horb_symm_eq,
      hcard_dart_eq] at h2
    change (Fintype.card V : ℤ) + G.edgeFinset.card + TauCeti.orbitCount M.facePerm -
        (2 * G.edgeFinset.card : ℕ) = 2 at h2
    omega
  -- Verify `checkPlanarMapCert` at every `v : V`, lookup formulas, and all numeric bounds!
  refine ⟨cert, fun v ↦ ?_, hlookup, fun v ↦ ?_⟩
  · rw [checkPlanarMapCert_iff]
    have hnbr_img : ∀ {β : Type} [DecidableEq β] (g : PlanarMapCert P A → β),
        ((G.neighborFinset v).image fun u ↦ (id u, cert u)).image (fun p ↦ (p.1, g p.2)) =
          (G.neighborFinset v).image fun u ↦ (id u, g (cert u)) := fun g ↦ by
      ext ⟨i, b⟩; simp
    have hcard_nbr : ((G.neighborFinset v).image fun u ↦ (id u, cert u)).card = G.degree v := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hid (congrArg Prod.fst h)),
        G.card_neighborFinset_eq_degree v]
    have hdeg_pos : 0 < G.degree v := by
      obtain ⟨u, huv⟩ := exists_ne v
      obtain ⟨p⟩ := hconn v u
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ hadj _ =>
        rw [← G.card_neighborFinset_eq_degree v]
        exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩
    refine ⟨by rwa [hcard_nbr], hown_len v, hown_nodup v, ?_, ?_, ?_, ?_, ?_,
      by rw [hnbr_img]; exact hsumV_ok v,
      by rw [hnbr_img]; exact hsumE_ok v,
      by rw [hnbr_img, faceRootWeight_eq]; exact hsumF_ok v, ?_⟩
    · intro e he
      obtain ⟨w, hadj, _, rfl⟩ := (hown_mem_iff v e).mp he
      exact ⟨(id w, cert w),
        Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w).mpr hadj), rfl⟩
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      have hadj := (G.mem_neighborFinset v w).mp hw
      have hv1 := filter_length_eq_one_iff_nodup (hown_nodup v) (id w)
      have hw1 := filter_length_eq_one_iff_nodup (hown_nodup w) (id v)
      have hne : ord.symm v ≠ ord.symm w := fun h ↦ G.ne_of_adj hadj (ord.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm2 : ∃ e ∈ ownList w, e.otherId = id v :=
          ⟨⟨id v, mkDartRec ⟨(w, v), hadj.symm⟩, mkDartRec ⟨(v, w), hadj⟩⟩,
            (hown_mem_iff w _).mpr ⟨v, hadj.symm, hlt, rfl⟩, rfl⟩
        have hm1 : ¬ ∃ e ∈ ownList v, e.otherId = id w := by
          rintro ⟨e, he, hid_e⟩
          obtain ⟨u, _, hult, rfl⟩ := (hown_mem_iff v e).mp he
          have : u = w := hid hid_e; subst this; exact lt_asymm hlt hult
        have l1 : ((ownList v).filter fun e ↦ decide (e.otherId = id w)).length = 0 := by
          have := hv1.1; have := hv1.2.not.mpr hm1; omega
        have l2 : ((ownList w).filter fun e ↦ decide (e.otherId = id v)).length = 1 :=
          hw1.2.mpr hm2
        simpa [cert] using congrArg₂ (· + ·) l1 l2
      · have hm1 : ∃ e ∈ ownList v, e.otherId = id w :=
          ⟨⟨id w, mkDartRec ⟨(v, w), hadj⟩, mkDartRec ⟨(w, v), hadj.symm⟩⟩,
            (hown_mem_iff v _).mpr ⟨w, hadj, hgt, rfl⟩, rfl⟩
        have hm2 : ¬ ∃ e ∈ ownList w, e.otherId = id v := by
          rintro ⟨e, he, hid_e⟩
          obtain ⟨u, _, hult, rfl⟩ := (hown_mem_iff w e).mp he
          have : u = v := hid hid_e; subst this; exact lt_asymm hgt hult
        have l1 : ((ownList v).filter fun e ↦ decide (e.otherId = id w)).length = 1 :=
          hv1.2.mpr hm1
        have l2 : ((ownList w).filter fun e ↦ decide (e.otherId = id v)).length = 0 := by
          have := hw1.1; have := hw1.2.not.mpr hm2; omega
        simpa [cert] using congrArg₂ (· + ·) l1 l2
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      have hadj := (G.mem_neighborFinset v w).mp hw
      let d : G.Dart := ⟨(v, w), hadj⟩
      rw [hcard_nbr]
      refine ⟨mkDartRec d, (hlookup d).1, by rw [← hrot_per_eq v]; exact Fin.isLt _,
        (id (M.rot d).snd, cert (M.rot d).snd),
        Finset.mem_image_of_mem _ ((G.mem_neighborFinset v _).mpr (by
          have := (M.rot d).adj; rwa [M.rot_fst d] at this)), rfl, mkDartRec (M.rot d), ?_, ?_⟩
      · have ho := (hlookup (M.rot d)).1
        rwa [M.rot_fst d] at ho
      · have hst := permOrbitEquiv_step M.rot (rotRoot v)
          ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot v)⟩
        have hcast : ∀ (u : V) (_ : u = v)
            (h1 : M.rot.SameCycle (rotRoot u) (M.rot d))
            (h2 : M.rot.SameCycle (rotRoot v) (M.rot d)),
            ((permOrbitEquiv M.rot (rotRoot u)).symm ⟨M.rot d, h1⟩).1 =
            ((permOrbitEquiv M.rot (rotRoot v)).symm ⟨M.rot d, h2⟩).1 := by
          rintro u rfl _ _; rfl
        have h1 : M.rot.SameCycle (rotRoot (M.rot d).fst) (M.rot d) :=
          M.sameCycle_of_fst_eq _ _ (hrotRoot (M.rot d).fst)
        have h2 : M.rot.SameCycle (rotRoot v) (M.rot d) :=
          (M.sameCycle_of_fst_eq (rotRoot v) d (hrotRoot v)).trans ⟨1, by simp⟩
        dsimp only [mkDartRec]
        rw [hcast (M.rot d).fst (M.rot_fst d) h1 h2, ← hrot_per_eq v]
        exact hst
    · intro p₁ hp₁ p₂ hp₂
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hp₂
      let d₁ : G.Dart := ⟨(v, w₁), (G.mem_neighborFinset v w₁).mp hw₁⟩
      let d₂ : G.Dart := ⟨(v, w₂), (G.mem_neighborFinset v w₂).mp hw₂⟩
      refine ⟨mkDartRec d₁, mkDartRec d₂, (hlookup d₁).1, (hlookup d₂).1, fun hidx ↦ ?_⟩
      have hfin : (permOrbitEquiv M.rot (rotRoot v)).symm
            ⟨d₁, M.sameCycle_of_fst_eq _ _ (hrotRoot v)⟩ =
          (permOrbitEquiv M.rot (rotRoot v)).symm
            ⟨d₂, M.sameCycle_of_fst_eq _ _ (hrotRoot v)⟩ := Fin.ext hidx
      have hdeq : d₁ = d₂ :=
        congrArg Subtype.val ((permOrbitEquiv M.rot (rotRoot v)).symm.injective hfin)
      have hweq : w₁ = w₂ := congrArg (fun d : G.Dart ↦ d.snd) hdeq
      subst hweq; rfl
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      have hadj := (G.mem_neighborFinset v w).mp hw
      let dIn : G.Dart := ⟨(w, v), hadj.symm⟩
      let dOut : G.Dart := ⟨(v, w), hadj⟩
      have hfp : M.facePerm dIn = M.rot dOut := rfl
      have hfp_fst : (M.facePerm dIn).fst = v := M.facePerm_fst dIn
      refine ⟨mkDartRec dIn, mkDartRec dOut, (hlookup dIn).2, (hlookup dOut).1,
        (permOrbitPeriod_spec M.facePerm (faceRoot (faceOf M dIn))).1, Fin.isLt _, ?_,
        (id (M.rot dOut).snd, cert (M.rot dOut).snd),
        Finset.mem_image_of_mem _ ((G.mem_neighborFinset v _).mpr (by
          have := (M.rot dOut).adj; rwa [M.rot_fst dOut] at this)), rfl,
        mkDartRec (M.facePerm dIn), ?_, ?_, ?_, ?_, ?_⟩
      · rw [permOrbitEquiv_symm_zero_iff]
        constructor
        · intro hEq
          dsimp only [mkDartRec]
          change (id (faceRoot (faceOf M dIn)).fst, id (faceRoot (faceOf M dIn)).snd) =
            (id dIn.fst, id dIn.snd)
          rw [← hEq]
        · intro hpair
          exact SimpleGraph.Dart.ext _ _
            (Prod.ext (hid (congrArg Prod.fst hpair).symm) (hid (congrArg Prod.snd hpair).symm))
      · have ho := (hlookup (M.facePerm dIn)).1
        rwa [hfp_fst, hfp] at ho
      · have hf_eq : faceOf M (M.facePerm dIn) = faceOf M dIn := faceOf_facePerm M dIn
        dsimp only [mkDartRec]; rw [hf_eq]
      · have hf_eq : faceOf M (M.facePerm dIn) = faceOf M dIn := faceOf_facePerm M dIn
        dsimp only [mkDartRec]; rw [hf_eq]
      · have hf_eq : faceOf M (M.facePerm dIn) = faceOf M dIn := faceOf_facePerm M dIn
        dsimp only [mkDartRec]; rw [hf_eq]
      · have hf_eq : faceOf M (M.facePerm dIn) = faceOf M dIn := faceOf_facePerm M dIn
        have hst := permOrbitEquiv_step M.facePerm (faceRoot (faceOf M dIn))
          ⟨dIn, (faceOf_eq_iff M).mp (hfaceRoot (faceOf M dIn))⟩
        have hcast : ∀ (f₁ f₂ : Face M) (_ : f₁ = f₂)
            (h1 : M.facePerm.SameCycle (faceRoot f₁) (M.facePerm dIn))
            (h2 : M.facePerm.SameCycle (faceRoot f₂) (M.facePerm dIn)),
            ((permOrbitEquiv M.facePerm (faceRoot f₁)).symm ⟨M.facePerm dIn, h1⟩).1 =
            ((permOrbitEquiv M.facePerm (faceRoot f₂)).symm ⟨M.facePerm dIn, h2⟩).1 := by
          rintro f₁ f₂ rfl _ _; rfl
        have h1 : M.facePerm.SameCycle (faceRoot (faceOf M (M.facePerm dIn))) (M.facePerm dIn) :=
          (faceOf_eq_iff M).mp (hfaceRoot (faceOf M (M.facePerm dIn)))
        have h2 : M.facePerm.SameCycle (faceRoot (faceOf M dIn)) (M.facePerm dIn) :=
          ((faceOf_eq_iff M).mp (hfaceRoot (faceOf M dIn))).trans ⟨1, by simp⟩
        dsimp only [mkDartRec]
        rw [hcast _ _ hf_eq h1 h2]
        exact hst
    · have hV := (hsumV_bd v).2.2.2.2
      have hE := (hsumE_bd v).2.2.2.2
      have hF := (hsumF_bd v).2.2.2.2
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hV
      rw [hV, hE, hF, hsumE_eq, hsumF_eq]
      exact heuler_nat
  · dsimp only
    set B := max idBound (6 * Fintype.card V + 2)
    have hE_le : G.edgeFinset.card ≤ 3 * Fintype.card V := by
      have h1 := planar_edge_bound hW
      rwa [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h1
    have hF_le : TauCeti.orbitCount M.facePerm ≤ 3 * Fintype.card V + 2 := by omega
    have hdart_le : Fintype.card G.Dart ≤ 6 * Fintype.card V := by omega
    have hper_le : ∀ d : G.Dart, permOrbitPeriod M.facePerm (faceRoot (faceOf M d)) ≤ B :=
      fun d ↦ by
        have hle := Fintype.card_le_of_injective
          (fun i ↦ (permOrbitEquiv M.facePerm (faceRoot (faceOf M d)) i).1)
          (fun a b h ↦ (permOrbitEquiv _ _).injective (Subtype.ext h))
        simp only [Fintype.card_fin] at hle
        omega
    have hmk_le : ∀ d : G.Dart,
        (mkDartRec d).rotIdx ≤ B ∧ (mkDartRec d).rotNextId ≤ B ∧
        (mkDartRec d).faceId.1 ≤ B ∧ (mkDartRec d).faceId.2 ≤ B ∧
        (mkDartRec d).faceIdx ≤ B ∧ (mkDartRec d).faceLen ≤ B ∧
        (∃ f : Face M, (mkDartRec d).faceData = facePayload f) ∧
        (∃ d' : G.Dart, (mkDartRec d).aux = dartAux d') := fun d ↦ by
      have hrot_lt : (mkDartRec d).rotIdx < G.degree d.fst := by
        rw [← hrot_per_eq d.fst]; exact Fin.isLt _
      have hdeg_le : G.degree d.fst ≤ Fintype.card V := le_of_lt (G.degree_lt_card_verts d.fst)
      have hfl := hper_le d
      have hfi : (mkDartRec d).faceIdx < permOrbitPeriod M.facePerm (faceRoot (faceOf M d)) :=
        Fin.isLt _
      exact ⟨by omega, le_trans (le_of_lt (hid_lt _)) (le_max_left _ _),
        le_trans (le_of_lt (hid_lt _)) (le_max_left _ _),
        le_trans (le_of_lt (hid_lt _)) (le_max_left _ _),
        by omega, hfl, ⟨faceOf M d, rfl⟩, ⟨d, rfl⟩⟩
    have hspan_le : ∀ {s : SpanSumCert} {T : ℕ},
        s.rootId ∈ Set.range id → s.parentId ∈ Set.range id →
        s.dist < Fintype.card V → s.subSum ≤ T → s.totalSum = T → T ≤ B →
        s.rootId ≤ B ∧ s.dist ≤ B ∧ s.parentId ≤ B ∧ s.subSum ≤ B ∧ s.totalSum ≤ B := by
      rintro s T ⟨u, hu⟩ ⟨w, hw⟩ hd hs ht hTB
      exact ⟨by rw [← hu]; exact le_trans (le_of_lt (hid_lt u)) (le_max_left _ _),
        by omega, by rw [← hw]; exact le_trans (le_of_lt (hid_lt w)) (le_max_left _ _),
        by omega, by omega⟩
    have hV_le : (∑ _u : V, (1 : ℕ)) ≤ B := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; omega
    refine ⟨hown_len v, fun e he ↦ ?_,
      hspan_le (hsumV_bd v).1 (hsumV_bd v).2.1 (hsumV_bd v).2.2.1 (hsumV_bd v).2.2.2.1
        (hsumV_bd v).2.2.2.2 hV_le,
      hspan_le (hsumE_bd v).1 (hsumE_bd v).2.1 (hsumE_bd v).2.2.1 (hsumE_bd v).2.2.2.1
        (hsumE_bd v).2.2.2.2 (by rw [hsumE_eq]; omega),
      hspan_le (hsumF_bd v).1 (hsumF_bd v).2.1 (hsumF_bd v).2.2.1 (hsumF_bd v).2.2.2.1
        (hsumF_bd v).2.2.2.2 (by rw [hsumF_eq]; omega)⟩
    obtain ⟨w, hadj, _, rfl⟩ := (hown_mem_iff v e).mp he
    have hf := hmk_le ⟨(v, w), hadj⟩
    have hb := hmk_le ⟨(w, v), hadj.symm⟩
    exact ⟨le_trans (le_of_lt (hid_lt w)) (le_max_left _ _),
      hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2,
      hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩

end PlanarMapCertComplete

end Papers.arxiv_2607_13677
