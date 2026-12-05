module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.PolytopeSkeleton
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Linear Polytope Orientations and the Holt–Klee Condition

This module formalizes linear orientations of simple $H$-polytopes and the Holt–Klee condition on
every nonempty face (`linearPolytopeOrientation`, `linearPolytopeOrientation_isAcyclic`,
`linearPolytopeOrientation_hasHoltKlee` via Menger's theorem) from Section 1 (lines 64–67) of
Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Source correspondence

* Section 1, lines 64–67: `linearPolytopeOrientation`, `linearPolytopeOrientation_isAcyclic`,
  `linearPolytopeOrientation_hasHoltKlee`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped Matrix
/-! ### 3. Linear orientations and the Holt–Klee condition -/
/-- The orientation of `polytopeSkeleton P` induced by a generic linear objective `c : Fin d → ℝ`
(Section 1, line 64). -/
noncomputable def linearPolytopeOrientation {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    (P : GeomHPolytope F d) (c : Fin d → ℝ)
    (hc : ∀ u v : P.vertices, u ≠ v → c ⬝ᵥ u.1 ≠ c ⬝ᵥ v.1) : PolytopeOrientation P where
  arc u v := (polytopeSkeleton P).Adj u v ∧ c ⬝ᵥ u.1 < c ⬝ᵥ v.1
  arc_adj h := h.1
  arc_asymm h h' := lt_asymm h.2 h'.2
  arc_total hadj := (lt_or_gt_of_ne (hc _ _ hadj.1)).elim
    (fun hlt ↦ Or.inl ⟨hadj, hlt⟩) (fun hgt ↦ Or.inr ⟨hadj.symm, hgt⟩)
theorem linearPolytopeOrientation_isAcyclic {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    (P : GeomHPolytope F d) (c : Fin d → ℝ)
    (hc : ∀ u v : P.vertices, u ≠ v → c ⬝ᵥ u.1 ≠ c ⬝ᵥ v.1) :
    IsAcyclicPolytopeOrientation (linearPolytopeOrientation P c hc) := by
  have hlt : ∀ {u v}, Relation.TransGen (linearPolytopeOrientation P c hc).arc u v →
      c ⬝ᵥ u.1 < c ⬝ᵥ v.1 := fun h ↦ by
    induction h with
    | single h₁ => exact h₁.2
    | tail _ h₂ ih => exact lt_trans ih h₂.2
  exact fun v hcyc ↦ lt_irrefl _ (hlt hcyc)
private lemma exists_dual_nonpos_of_card_le_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hpos : 0 < Module.finrank ℝ V) {ι : Type*} [Fintype ι] (z : ι → V)
    (hcard : Fintype.card ι ≤ Module.finrank ℝ V) :
    ∃ φ : V →ₗ[ℝ] ℝ, (∃ w : V, φ w ≠ 0) ∧
      ((Fintype.card ι = Module.finrank ℝ V ∧ ∀ i : ι, φ (z i) < 0) ∨
        (∀ i : ι, φ (z i) = 0)) := by
  classical
  let S : Submodule ℝ V := Submodule.span ℝ (Set.range z)
  by_cases htop : S = ⊤
  · let F : (ι → ℝ) →ₗ[ℝ] V :=
      { toFun := fun g ↦ ∑ i, g i • z i
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
    have hFrange : LinearMap.range F = ⊤ := eq_top_iff.mpr <| by
      rw [← htop]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [F, Pi.single_apply]⟩
    have hFker : LinearMap.ker F = ⊥ := Submodule.finrank_eq_zero.mp <| by
      have h1 := LinearMap.finrank_range_add_finrank_ker F
      rw [hFrange, finrank_top, Module.finrank_fintype_fun_eq_card] at h1; omega
    have hcard_eq : Fintype.card ι = Module.finrank ℝ V := by
      have h1 := LinearMap.finrank_range_add_finrank_ker F
      rw [hFrange, finrank_top, hFker, finrank_bot, add_zero,
        Module.finrank_fintype_fun_eq_card] at h1
      exact h1.symm
    have hlin : LinearIndependent ℝ z := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hgk : g ∈ LinearMap.ker F := LinearMap.mem_ker.mpr hg
      rw [hFker, Submodule.mem_bot] at hgk
      exact congrFun hgk i
    let b : Module.Basis ι ℝ V := Module.Basis.mk hlin htop.ge
    let φ : V →ₗ[ℝ] ℝ := b.constr ℝ (fun _ ↦ (-1 : ℝ))
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (hcard_eq ▸ hpos)
    have hφz : ∀ i : ι, φ (z i) = -1 := fun i ↦ by
      have hb : b i = z i := Module.Basis.mk_apply hlin htop.ge i
      rw [← hb]; simp [φ]
    exact ⟨φ, ⟨z i₀, by rw [hφz i₀]; norm_num⟩,
      Or.inl ⟨hcard_eq, fun i ↦ by rw [hφz i]; norm_num⟩⟩
  · obtain ⟨W', hW'⟩ := Submodule.exists_isCompl S
    have hW'pos : 0 < Module.finrank ℝ W' := Nat.pos_of_ne_zero fun h0 ↦ htop (by
      have hsup := hW'.sup_eq_top
      rw [Submodule.finrank_eq_zero.mp h0, sup_bot_eq] at hsup; exact hsup)
    let bW' := Module.finBasis ℝ W'
    let φ : V →ₗ[ℝ] ℝ := (bW'.coord ⟨0, hW'pos⟩).comp (W'.projectionOnto S hW'.symm)
    refine ⟨φ, ⟨(bW' ⟨0, hW'pos⟩).1, ?_⟩, Or.inr fun i ↦ ?_⟩
    · simp [φ, Submodule.projectionOnto_apply_left]
    · have hiS : z i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      simp [φ, Submodule.projectionOnto_apply_of_mem_right hW'.symm hiS]
/-- **Holt–Klee condition on every face** (Section 1, lines 66–67): for any compact simple
$H$-polytope `P`, generic linear objective `c`, and nonempty face `P.faceSet σ`, there exist
`d - σ.card` pairwise internally vertex-disjoint `c`-increasing directed paths from the unique
`c`-minimum vertex to the unique `c`-maximum vertex of `P.faceSet σ`. -/
theorem linearPolytopeOrientation_hasHoltKlee {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ}
    (P : GeomHPolytope F d) (hP : P.IsCompactSimpleHPolytope) (c : Fin d → ℝ)
    (hc : ∀ u v : P.vertices, u ≠ v → c ⬝ᵥ u.1 ≠ c ⬝ᵥ v.1) {σ : Finset F}
    (hσ : σ ∈ P.geomNerve) :
    let Vσ := {u : P.vertices // u.1 ∈ P.faceSet σ}
    let Q : Vσ → Vσ → Type := fun u v ↦
      PLift ((polytopeSkeleton P).Adj u.1 v.1 ∧ c ⬝ᵥ u.1.1 < c ⬝ᵥ v.1.1)
    ∃ (s t : Vσ), IsSourceOnFace P (linearPolytopeOrientation P c hc) σ s.1 ∧
      IsSinkOnFace P (linearPolytopeOrientation P c hc) σ t.1 ∧
      ∃ paths : Fin (d - σ.card) → TauCeti.ArrowWalk Q s t,
        Function.Injective paths ∧ (∀ i, (paths i).IsPath) ∧
          Pairwise fun i j ↦ (paths i).InternallyDisjoint (paths j) := by
  classical
  let Vσ := {u : P.vertices // u.1 ∈ P.faceSet σ}
  let Q : Vσ → Vσ → Type := fun u v ↦
    PLift ((polytopeSkeleton P).Adj u.1 v.1 ∧ c ⬝ᵥ u.1.1 < c ⬝ᵥ v.1.1)
  have hfinV : Fintype P.vertices := hP.finite_vertices.fintype
  have hfinVσ : Fintype Vσ := @Subtype.fintype P.vertices (fun u ↦ u.1 ∈ P.faceSet σ) _ hfinV
  let univVσ := @Finset.univ Vσ hfinVσ
  obtain ⟨w₀, hw₀v, hw₀σ, _⟩ := hP.exists_vertex_superset (GeomHPolytope.mem_geomNerve_iff.mp hσ)
  have hVσ_ne : univVσ.Nonempty := ⟨⟨⟨w₀, hw₀v⟩, hw₀σ⟩, @Finset.mem_univ _ hfinVσ _⟩
  obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image univVσ (fun u : Vσ ↦ c ⬝ᵥ u.1.1) hVσ_ne
  obtain ⟨t, _, ht_max⟩ := Finset.exists_max_image univVσ (fun u : Vσ ↦ c ⬝ᵥ u.1.1) hVσ_ne
  have hs_uniq : ∀ u : Vσ, u ≠ s → c ⬝ᵥ s.1.1 < c ⬝ᵥ u.1.1 := fun u hne ↦
    (hs_min u (@Finset.mem_univ _ hfinVσ _)).lt_of_ne
      (hc s.1 u.1 (fun h ↦ hne (Subtype.ext h.symm)))
  have ht_uniq : ∀ u : Vσ, u ≠ t → c ⬝ᵥ u.1.1 < c ⬝ᵥ t.1.1 := fun u hne ↦
    (ht_max u (@Finset.mem_univ _ hfinVσ _)).lt_of_ne
      (hc u.1 t.1 (fun h ↦ hne (Subtype.ext h)))
  have hs_src : IsSourceOnFace P (linearPolytopeOrientation P c hc) σ s.1 :=
    ⟨s.2, fun w hw hadj ↦
      ⟨hadj, hs_uniq ⟨w, hw⟩ fun hEq ↦ hadj.1 (congrArg Subtype.val hEq).symm⟩⟩
  have ht_snk : IsSinkOnFace P (linearPolytopeOrientation P c hc) σ t.1 :=
    ⟨t.2, fun w hw hadj ↦
      ⟨hadj.symm, ht_uniq ⟨w, hw⟩ fun hEq ↦ hadj.1 (congrArg Subtype.val hEq).symm⟩⟩
  refine ⟨s, t, hs_src, ht_snk, ?_⟩
  let gtVσ (u : Vσ) : Finset Vσ := univVσ.filter fun z ↦ c ⬝ᵥ u.1.1 < c ⬝ᵥ z.1.1
  have hreach_of_step : ∀ {Q₀ : Vσ → Vσ → Type} {X : Finset Vσ},
      (∀ {a b : Vσ}, Q₀ a b → c ⬝ᵥ a.1.1 < c ⬝ᵥ b.1.1) → t ∉ X →
      ∀ (P_ok : Vσ → Prop), P_ok s → (∀ u : Vσ, P_ok u → u ∉ X) →
      (∀ u : Vσ, P_ok u → u ≠ t → ∃ w : Vσ, P_ok w ∧ Nonempty (Q₀ u w)) →
      TauCeti.ReachableAvoiding Q₀ (X : Set Vσ) s t := by
    intro Q₀ X hQlt htX P_ok hPs hnotX hstep
    have hrec : ∀ m : ℕ, ∀ u : Vσ, P_ok u → #(gtVσ u) ≤ m →
        TauCeti.ReachableAvoiding Q₀ (X : Set Vσ) u t := by
      intro m; induction m with
      | zero =>
        intro u hPu hcard
        by_cases hut : u = t
        · subst hut; exact .refl htX
        · obtain ⟨w, _, ⟨hq⟩⟩ := hstep u hPu hut
          have hpos : 0 < #(gtVσ u) := Finset.card_pos.mpr
            ⟨w, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hQlt hq⟩⟩
          omega
      | succ m ih =>
        intro u hPu hcard
        by_cases hut : u = t
        · subst hut; exact .refl htX
        · obtain ⟨w, hPw, ⟨hq⟩⟩ := hstep u hPu hut
          have hsub : gtVσ w ⊂ gtVσ u := Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _,
                lt_trans (hQlt hq) (Finset.mem_filter.mp hz).2⟩,
              fun hEq ↦ by
                have hm : w ∈ gtVσ u :=
                  Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hQlt hq⟩
                rw [← hEq] at hm
                exact lt_irrefl _ (Finset.mem_filter.mp hm).2⟩
          exact (TauCeti.ReachableAvoiding.refl (hnotX u hPu)).tail hq (hnotX w hPw) |>.trans
            (ih w hPw (by have := Finset.card_lt_card hsub; omega))
    exact hrec _ s hPs le_rfl
  set k := d - σ.card
  rcases eq_or_ne k 0 with hk0 | hk_ne0
  · exact ⟨fun i ↦ Fin.elim0 (hk0 ▸ i), fun i ↦ Fin.elim0 (hk0 ▸ i),
      fun i ↦ Fin.elim0 (hk0 ▸ i), fun i ↦ Fin.elim0 (hk0 ▸ i)⟩
  rcases eq_or_ne k 1 with hk1 | hk_ne1
  · obtain ⟨paths1, hp1, hd1⟩ := (TauCeti.forall_reachableAvoiding_iff_exists_paths
      (Q := Q) (s := s) (t := t) k).mp fun X _ htX hXcard ↦ by
      have hX0 : X = ∅ := Finset.card_eq_zero.mp (by omega); subst hX0
      exact hreach_of_step (fun hq ↦ hq.down.2) (Finset.notMem_empty _) (fun _ ↦ True) trivial
        (fun _ _ ↦ Finset.notMem_empty _) fun u _ hut ↦ by
          obtain ⟨w', hw'σ, hadj, hlt⟩ := exists_adj_dotProduct_lt hP u.1 u.2 c fun hall ↦
            not_le_of_gt (ht_uniq u hut) (hall t.1.1 t.2)
          exact ⟨⟨w', hw'σ⟩, trivial, ⟨⟨hadj, hlt⟩⟩⟩
    exact ⟨paths1, fun i j _ ↦ Fin.ext (by omega), hp1, hd1⟩
  have hk2 : 2 ≤ k := by omega
  have hσ_lt : σ.card < d := by
    have hle := hP.card_le_of_nonempty_faceSet (GeomHPolytope.mem_geomNerve_iff.mp hσ); omega
  have hs_v := GeomHPolytope.mem_vertices_iff.mp s.1.2
  have hs_f := GeomHPolytope.mem_faceSet_iff.mp s.2
  have ht_f := GeomHPolytope.mem_faceSet_iff.mp t.2
  have hσ_sub : σ ⊆ P.activeFacets s.1.1 :=
    (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hs_v.1).mpr s.2
  have hst : s ≠ t := fun hEq ↦ by
    have hσ_ssub : σ ⊂ P.activeFacets s.1.1 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hσ_sub, fun h ↦ by rw [h, hs_v.2] at hσ_lt; exact lt_irrefl _ hσ_lt⟩
    obtain ⟨f, hfs, hfσ⟩ := Finset.exists_of_ssubset hσ_ssub
    obtain ⟨w', ⟨hadj, hinter, _⟩, _⟩ := existsUnique_edge_neighbor hP s.1 hfs
    have hw'_v := GeomHPolytope.mem_vertices_iff.mp w'.2
    have hw'σ : w'.1 ∈ P.faceSet σ :=
      (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw'_v.1).mp fun g hg ↦
        (Finset.mem_inter.mp (hinter ▸ Finset.mem_erase.mpr
          ⟨fun h : g = f ↦ hfσ (h ▸ hg), hσ_sub hg⟩)).2
    have hlt := hs_uniq ⟨w', hw'σ⟩ fun h ↦ hadj.1 (congrArg Subtype.val h).symm
    have hgt := ht_uniq ⟨w', hw'σ⟩ fun h ↦ hadj.1 (hEq.symm ▸ (congrArg Subtype.val h).symm)
    rw [hEq] at hlt; linarith
  have hcst : 0 < c ⬝ᵥ t.1.1 - c ⬝ᵥ s.1.1 := sub_pos.mpr (hs_uniq t hst.symm)
  set τs := P.activeFacets s.1.1
  have hτsne : (P.faceSet τs).Nonempty :=
    ⟨s.1.1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hs_v.1).mp Finset.Subset.rfl⟩
  obtain ⟨us, hus⟩ := hP.exists_dual_vectors_of_card_eq hτsne hs_v.2
  let Lσ : (Fin d → ℝ) →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun z f ↦ P.normal f.1 ⬝ᵥ z
      map_add' := fun x y ↦ by ext f; simp [dotProduct_add]
      map_smul' := fun a x ↦ by ext f; simp [dotProduct_smul] }
  let W : Submodule ℝ (Fin d → ℝ) := LinearMap.ker Lσ
  have hLσ_surj : LinearMap.range Lσ = ⊤ := eq_top_iff.mpr fun u _ ↦
    ⟨∑ f : σ, u f • us ⟨f.1, hσ_sub f.2⟩, by
      ext g
      change P.normal g.1 ⬝ᵥ ∑ f : σ, u f • us ⟨f.1, hσ_sub f.2⟩ = u g
      rw [dotProduct_sum, Finset.sum_eq_single g]
      · rw [dotProduct_smul, smul_eq_mul, hus ⟨g.1, hσ_sub g.2⟩ ⟨g.1, hσ_sub g.2⟩,
          ite_eq_left rfl, mul_one]
      · intro f _ hne
        have hne' : (⟨g.1, hσ_sub g.2⟩ : τs) ≠ ⟨f.1, hσ_sub f.2⟩ :=
          fun h ↦ hne (Subtype.ext (congrArg Subtype.val h).symm)
        rw [dotProduct_smul, smul_eq_mul, hus ⟨f.1, hσ_sub f.2⟩ ⟨g.1, hσ_sub g.2⟩,
          ite_eq_right hne', mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm⟩
  have hfinW : Module.finrank ℝ W = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Lσ
    rw [hLσ_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_fin_fun] at h1
    change σ.card + Module.finrank ℝ W = d at h1; omega
  have hd_st : t.1.1 - s.1.1 ∈ W := by
    rw [LinearMap.mem_ker]; ext f; simp [Lσ, dotProduct_sub, ht_f.2 f.1 f.2, hs_f.2 f.1 f.2]
  let clin : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ c ⬝ᵥ z, map_add' := dotProduct_add _,
      map_smul' := fun a z ↦ by simp [dotProduct_smul] }
  let cW : W →ₗ[ℝ] ℝ := clin.domRestrict W
  have hcW_surj : LinearMap.range cW = ⊤ := eq_top_iff.mpr fun r _ ↦
    ⟨(r / (c ⬝ᵥ t.1.1 - c ⬝ᵥ s.1.1)) • ⟨t.1.1 - s.1.1, hd_st⟩, by
      simp [cW, clin, dotProduct_sub, div_mul_cancel₀ _ hcst.ne']⟩
  let W₀ : Submodule ℝ W := LinearMap.ker cW
  have hfinW₀ : Module.finrank ℝ W₀ = k - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker cW
    rw [hcW_surj, finrank_top, Module.finrank_self, hfinW] at h1
    change 1 + Module.finrank ℝ W₀ = k at h1; omega
  let hsep_bound : ∀ {m : ℕ} (X : Finset Vσ), s ∉ X → t ∉ X → #X < m → m ≤ k →
      (m = k → IsEmpty (Q s t)) →
      TauCeti.ReachableAvoiding
        (TauCeti.WithoutHom {a : Σ x y, Q x y | a.1 = s ∧ a.2.1 = t}) (X : Set Vσ) s t :=
    fun {m} X hsX htX hXcard hmk hadj_m ↦ by
    let F_st : Set (Σ x y, Q x y) := {a | a.1 = s ∧ a.2.1 = t}
    let Q' := TauCeti.WithoutHom F_st
    let z : X → W₀ := fun x ↦
      have hx_f := GeomHPolytope.mem_faceSet_iff.mp x.1.2
      ⟨⟨(x.1.1.1 - s.1.1) - ((c ⬝ᵥ (x.1.1.1 - s.1.1)) / (c ⬝ᵥ t.1.1 - c ⬝ᵥ s.1.1)) •
          (t.1.1 - s.1.1), by
          rw [LinearMap.mem_ker]; ext f
          simp [Lσ, dotProduct_sub, dotProduct_smul, hx_f.2 f.1 f.2, hs_f.2 f.1 f.2,
            ht_f.2 f.1 f.2]⟩, by
        rw [LinearMap.mem_ker]
        simp [cW, clin, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcst.ne']⟩
    obtain ⟨φ₀, ⟨w₀, hw₀ne⟩, hφ₀_cases⟩ := exists_dual_nonpos_of_card_le_finrank
      (by rw [hfinW₀]; omega) z (by rw [Fintype.card_coe, hfinW₀]; omega)
    let projW : W →ₗ[ℝ] W₀ :=
      { toFun := fun w ↦ ⟨⟨w.1 - ((c ⬝ᵥ w.1) / (c ⬝ᵥ t.1.1 - c ⬝ᵥ s.1.1)) • (t.1.1 - s.1.1),
            Submodule.sub_mem W w.2 (Submodule.smul_mem W _ hd_st)⟩, by
          rw [LinearMap.mem_ker]
          simp [cW, clin, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcst.ne']⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by
          simp [dotProduct_add, add_div, add_smul]; abel))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by
          simp [dotProduct_smul, smul_eq_mul, mul_div_assoc, smul_smul, smul_sub])) }
    obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl W
    let ψlin : (Fin d → ℝ) →ₗ[ℝ] ℝ := (φ₀.comp projW).comp (W.projectionOnto Wcomp hWcomp)
    let ψ₀ : Fin d → ℝ := fun i ↦ ψlin (Pi.single i 1)
    have hψ₀_dot : ∀ y : Fin d → ℝ, ψ₀ ⬝ᵥ y = ψlin y := fun y ↦ by
      have hy : y = ∑ i : Fin d, y i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      simp only [map_smul, smul_eq_mul, ψ₀, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hψ₀_st : ψ₀ ⬝ᵥ t.1.1 = ψ₀ ⬝ᵥ s.1.1 := by
      have h0 : ψ₀ ⬝ᵥ (t.1.1 - s.1.1) = 0 := by
        rw [hψ₀_dot]; dsimp only [ψlin, LinearMap.comp_apply]
        rw [Submodule.projectionOnto_apply_of_mem_left hWcomp hd_st]
        have hp0 : projW ⟨t.1.1 - s.1.1, hd_st⟩ = 0 :=
          Subtype.ext (Subtype.ext (by simp [projW, dotProduct_sub, div_self hcst.ne']))
        rw [hp0, map_zero]
      rw [dotProduct_sub] at h0; linarith
    have hψ₀_x : ∀ x : Vσ, ∀ hx : x ∈ X, ψ₀ ⬝ᵥ x.1.1 - ψ₀ ⬝ᵥ s.1.1 = φ₀ (z ⟨x, hx⟩) :=
      fun x hx ↦ by
        have hx_f := GeomHPolytope.mem_faceSet_iff.mp x.2
        rw [← dotProduct_sub, hψ₀_dot]; dsimp only [ψlin, LinearMap.comp_apply]
        have hxW : x.1.1 - s.1.1 ∈ W := by
          rw [LinearMap.mem_ker]; ext f; simp [Lσ, dotProduct_sub, hx_f.2 f.1 f.2, hs_f.2 f.1 f.2]
        rw [Submodule.projectionOnto_apply_of_mem_left hWcomp hxW]; rfl
    have hψ₀_w₀ : ψ₀ ⬝ᵥ w₀.1.1 ≠ 0 := by
      rw [hψ₀_dot]; dsimp only [ψlin, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_of_mem_left hWcomp w₀.1.2]
      have hcw₀ : c ⬝ᵥ w₀.1.1 = 0 := LinearMap.mem_ker.mp w₀.2
      have hpw₀ : projW w₀.1 = w₀ := Subtype.ext (Subtype.ext (by simp [projW, hcw₀]))
      rw [hpw₀]; exact hw₀ne
    have hmain_cases : ∀ (ψ : Fin d → ℝ), ψ ⬝ᵥ t.1.1 = ψ ⬝ᵥ s.1.1 →
        (∀ x ∈ X, ψ ⬝ᵥ x.1.1 ≤ ψ ⬝ᵥ s.1.1) →
        ((∃ y₀ : Vσ, ψ ⬝ᵥ s.1.1 < ψ ⬝ᵥ y₀.1.1) ∨
          (m = k ∧ (∀ y : Vσ, ψ ⬝ᵥ y.1.1 ≤ ψ ⬝ᵥ s.1.1) ∧ ∀ x ∈ X, ψ ⬝ᵥ x.1.1 < ψ ⬝ᵥ s.1.1)) →
        TauCeti.ReachableAvoiding Q' (X : Set Vσ) s t := by
      intro ψ hψst hψX hcases
      set β := ψ ⬝ᵥ s.1.1
      rcases hcases with ⟨y₀, hy₀⟩ | ⟨hmk_eq, hψ_le, hψX_lt⟩
      · let slope (u v : Vσ) : ℝ := (ψ ⬝ᵥ v.1.1 - ψ ⬝ᵥ u.1.1) / (c ⬝ᵥ v.1.1 - c ⬝ᵥ u.1.1)
        let P_ok (u : Vσ) : Prop :=
          (u = s ∨ u = t ∨ β < ψ ⬝ᵥ u.1.1) ∧
            ∃ lam : ℝ, (∀ v : Vσ, (ψ - lam • c) ⬝ᵥ v.1.1 ≤ (ψ - lam • c) ⬝ᵥ u.1.1) ∧
              (u ≠ t → (u = s → β < ψ ⬝ᵥ u.1.1 ∨ 0 < lam) ∧
                ∃ vStar : Vσ, c ⬝ᵥ u.1.1 < c ⬝ᵥ vStar.1.1 ∧
                  (ψ - lam • c) ⬝ᵥ vStar.1.1 = (ψ - lam • c) ⬝ᵥ u.1.1)
        have hPs : P_ok s := by
          let Vgt := univVσ.filter fun v : Vσ ↦ c ⬝ᵥ s.1.1 < c ⬝ᵥ v.1.1
          have hVgt_ne : Vgt.Nonempty :=
            ⟨t, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hs_uniq t hst.symm⟩⟩
          set lam₀ := Vgt.sup' hVgt_ne (slope s)
          obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ := Finset.exists_mem_eq_sup' hVgt_ne (slope s)
          have hvStar_gt : c ⬝ᵥ s.1.1 < c ⬝ᵥ vStar.1.1 := (Finset.mem_filter.mp hvStar_mem).2
          have hy₀_ne_s : y₀ ≠ s := fun hEq ↦ (hEq ▸ hy₀).false
          have hy₀_mem : y₀ ∈ Vgt :=
            Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hs_uniq y₀ hy₀_ne_s⟩
          have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le
            (div_pos (sub_pos.mpr hy₀) (sub_pos.mpr (hs_uniq y₀ hy₀_ne_s)))
            (Finset.le_sup' (slope s) hy₀_mem)
          refine ⟨Or.inl rfl, lam₀, fun v ↦ ?_,
            fun _ ↦ ⟨fun _ ↦ Or.inr hlam₀_pos, vStar, hvStar_gt, ?_⟩⟩
          · by_cases hvs : v = s
            · subst hvs; exact le_rfl
            · have hv_gt := hs_uniq v hvs
              have hv_mem : v ∈ Vgt := Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hv_gt⟩
              have hsl := Finset.le_sup' (slope s) hv_mem
              rw [div_le_iff₀ (sub_pos.mpr hv_gt)] at hsl
              simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
          · have hsl : slope s vStar = lam₀ := hvStar_eq.symm
            rw [div_eq_iff (sub_pos.mpr hvStar_gt).ne'] at hsl
            simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
        refine hreach_of_step (fun hq ↦ hq.1.down.2) htX P_ok hPs
          (fun u hPu huX ↦ ?_) fun u hPu hut ↦ ?_
        · rcases hPu.1 with rfl | rfl | hgt
          · exact hsX huX
          · exact htX huX
          · linarith [hψX u huX]
        · obtain ⟨_, lam, hinv1, hinv2⟩ := hPu
          obtain ⟨hs_lam, vStar, hvStar_gt, hvStar_eq⟩ := hinv2 hut
          let Bad := univVσ.filter fun v : Vσ ↦ (ψ - lam • c) ⬝ᵥ v.1.1 < (ψ - lam • c) ⬝ᵥ u.1.1
          let δ : ℝ := if hB : Bad.Nonempty then
            (Bad.inf' hB fun v ↦ ((ψ - lam • c) ⬝ᵥ u.1.1 - (ψ - lam • c) ⬝ᵥ v.1.1) /
              (|c ⬝ᵥ v.1.1 - c ⬝ᵥ u.1.1| + 1)) / 2 else 1
          have hδ_pos : 0 < δ := by
            dsimp only [δ]; split_ifs with hB
            · exact div_pos ((Finset.lt_inf'_iff hB).mpr fun v hv ↦
                div_pos (sub_pos.mpr (Finset.mem_filter.mp hv).2) (by positivity)) two_pos
            · exact one_pos
          let h_obj : Fin d → ℝ := ψ - (lam - δ) • c
          have hdiff_obj : ∀ z : Vσ, h_obj ⬝ᵥ z.1.1 - h_obj ⬝ᵥ u.1.1 =
              ((ψ - lam • c) ⬝ᵥ z.1.1 - (ψ - lam • c) ⬝ᵥ u.1.1) +
                δ * (c ⬝ᵥ z.1.1 - c ⬝ᵥ u.1.1) := fun z ↦ by
            simp only [h_obj, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
          have hnotmax : ¬∀ y ∈ P.faceSet σ, h_obj ⬝ᵥ y ≤ h_obj ⬝ᵥ u.1.1 := fun hall ↦ by
            have hle := hall vStar.1.1 vStar.2; have := hdiff_obj vStar
            linarith [mul_pos hδ_pos (sub_pos.mpr hvStar_gt)]
          obtain ⟨w', hw'σ, hadj, hlt_h⟩ := exists_adj_dotProduct_lt hP u.1 u.2 h_obj hnotmax
          let w : Vσ := ⟨w', hw'σ⟩
          have hw_not_bad : w ∉ Bad := fun hwB ↦ by
            have hB : Bad.Nonempty := ⟨w, hwB⟩
            have hle_inf := Finset.inf'_le
              (f := fun v : Vσ ↦ ((ψ - lam • c) ⬝ᵥ u.1.1 - (ψ - lam • c) ⬝ᵥ v.1.1) /
                (|c ⬝ᵥ v.1.1 - c ⬝ᵥ u.1.1| + 1)) hwB
            have hδ_eq : δ = (Bad.inf' hB fun v : Vσ ↦
                ((ψ - lam • c) ⬝ᵥ u.1.1 - (ψ - lam • c) ⬝ᵥ v.1.1) /
                (|c ⬝ᵥ v.1.1 - c ⬝ᵥ u.1.1| + 1)) / 2 := dite_eq_left hB
            have habs : δ * (c ⬝ᵥ w.1.1 - c ⬝ᵥ u.1.1) ≤ δ * (|c ⬝ᵥ w.1.1 - c ⬝ᵥ u.1.1| + 1) :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hδ_pos.le
            have hdenom_pos : (0 : ℝ) < |c ⬝ᵥ w.1.1 - c ⬝ᵥ u.1.1| + 1 := by positivity
            have hdiv : δ * (|c ⬝ᵥ w.1.1 - c ⬝ᵥ u.1.1| + 1) ≤
                ((ψ - lam • c) ⬝ᵥ u.1.1 - (ψ - lam • c) ⬝ᵥ w.1.1) / 2 := by
              rw [hδ_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right two_pos]
              exact (le_div_iff₀ hdenom_pos).mp hle_inf
            have := hdiff_obj w; have := (Finset.mem_filter.mp hwB).2; linarith
          have hw_eq : (ψ - lam • c) ⬝ᵥ w.1.1 = (ψ - lam • c) ⬝ᵥ u.1.1 :=
            le_antisymm (hinv1 w) (not_lt.mp fun hlt ↦
              hw_not_bad (Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hlt⟩))
          have hcw_gt : c ⬝ᵥ u.1.1 < c ⬝ᵥ w.1.1 := by have := hdiff_obj w; nlinarith
          have hinv1_w : ∀ v : Vσ, (ψ - lam • c) ⬝ᵥ v.1.1 ≤ (ψ - lam • c) ⬝ᵥ w.1.1 := fun v ↦ by
            rw [hw_eq]; exact hinv1 v
          have hnot_st : ¬(u = s ∧ w = t) := fun ⟨hus_eq, hwt_eq⟩ ↦ by
            rcases hs_lam hus_eq with hgtβ | hlam_pos
            · rw [hus_eq] at hgtβ; exact lt_irrefl _ hgtβ
            · subst hus_eq; subst hwt_eq
              simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hψst] at hw_eq
              nlinarith [hcst]
          have hw_gtβ_of_ne_t : w ≠ t → β < ψ ⬝ᵥ w.1.1 := fun hwt ↦ by
            have hle_t := hinv1_w t; have hle_s := hinv1_w s
            simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hle_t hle_s
            have hcs : c ⬝ᵥ s.1.1 < c ⬝ᵥ w.1.1 :=
              lt_of_le_of_lt (hs_min u (@Finset.mem_univ _ hfinVσ _)) hcw_gt
            have hct : c ⬝ᵥ w.1.1 < c ⬝ᵥ t.1.1 := ht_uniq w hwt
            rcases lt_trichotomy lam 0 with hlam_neg | rfl | hlam_pos
            · nlinarith [show ψ ⬝ᵥ s.1.1 = β from rfl]
            · simp at hle_t; by_contra! hleβ
              exact not_le_of_gt hy₀ (by have := hinv1_w y₀; simp at this; linarith)
            · nlinarith [show ψ ⬝ᵥ t.1.1 = β from hψst]
          refine ⟨w, ⟨?_, ?_⟩, ⟨⟨⟨hadj, hcw_gt⟩, fun hmemF ↦ hnot_st ⟨hmemF.1, hmemF.2⟩⟩⟩⟩
          · by_cases hwt : w = t
            · exact Or.inr (Or.inl hwt)
            · exact Or.inr (Or.inr (hw_gtβ_of_ne_t hwt))
          · by_cases hwt : w = t
            · exact ⟨lam, hinv1_w, fun h ↦ absurd hwt h⟩
            · let VgtW := univVσ.filter fun v : Vσ ↦ c ⬝ᵥ w.1.1 < c ⬝ᵥ v.1.1
              have hVgtW_ne : VgtW.Nonempty :=
                ⟨t, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, ht_uniq w hwt⟩⟩
              set lamW := VgtW.sup' hVgtW_ne (slope w)
              obtain ⟨vStarW, hvStarW_mem, hvStarW_eq⟩ :=
                Finset.exists_mem_eq_sup' hVgtW_ne (slope w)
              have hvStarW_gt : c ⬝ᵥ w.1.1 < c ⬝ᵥ vStarW.1.1 :=
                (Finset.mem_filter.mp hvStarW_mem).2
              have hlamW_le : lamW ≤ lam := Finset.sup'_le hVgtW_ne _ fun v hv ↦ by
                have hcv := (Finset.mem_filter.mp hv).2
                rw [div_le_iff₀ (sub_pos.mpr hcv)]
                have := hinv1_w v
                simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at this; linarith
              refine ⟨lamW, fun v ↦ ?_, fun _ ↦ ⟨fun _ ↦ Or.inl (hw_gtβ_of_ne_t hwt),
                vStarW, hvStarW_gt, ?_⟩⟩
              · by_cases hcv : c ⬝ᵥ w.1.1 < c ⬝ᵥ v.1.1
                · have hv_mem : v ∈ VgtW :=
                    Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hcv⟩
                  have hsl := Finset.le_sup' (slope w) hv_mem
                  rw [div_le_iff₀ (sub_pos.mpr hcv)] at hsl
                  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
                · have h1 := hinv1_w v
                  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
                  nlinarith [show c ⬝ᵥ v.1.1 ≤ c ⬝ᵥ w.1.1 from not_lt.mp hcv]
              · have hsl : slope w vStarW = lamW := hvStarW_eq.symm
                rw [div_eq_iff (sub_pos.mpr hvStarW_gt).ne'] at hsl
                simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
      · have hadj_empty := hadj_m hmk_eq
        refine hreach_of_step (fun hq ↦ hq.1.down.2) htX (fun u : Vσ ↦ ψ ⬝ᵥ u.1.1 = β) rfl
          (fun u hu huX ↦ absurd hu (hψX_lt u huX).ne) fun u hu hut ↦ ?_
        let Low := univVσ.filter fun v : Vσ ↦ ψ ⬝ᵥ v.1.1 < β
        let M : ℝ := if hL : Low.Nonempty then
          (Low.sup' hL fun v ↦ (c ⬝ᵥ t.1.1 - c ⬝ᵥ u.1.1 + 1) / (β - ψ ⬝ᵥ v.1.1)) + 1 else 1
        let c_sup : Fin d → ℝ := M • ψ + c
        have hnotmax : ¬∀ y ∈ P.faceSet σ, c_sup ⬝ᵥ y ≤ c_sup ⬝ᵥ u.1.1 := fun hall ↦ by
          have hle := hall t.1.1 t.2
          simp only [c_sup, add_dotProduct, smul_dotProduct, smul_eq_mul, hu, hψst, β] at hle
          linarith [ht_uniq u hut]
        obtain ⟨w', hw'σ, hadj, hlt_sup⟩ := exists_adj_dotProduct_lt hP u.1 u.2 c_sup hnotmax
        let w : Vσ := ⟨w', hw'σ⟩
        have hw_not_low : ¬ψ ⬝ᵥ w.1.1 < β := fun hwL ↦ by
          have hw_mem : w ∈ Low := Finset.mem_filter.mpr ⟨@Finset.mem_univ _ hfinVσ _, hwL⟩
          have hL : Low.Nonempty := ⟨w, hw_mem⟩
          have hle_sup := Finset.le_sup' (f := fun v : Vσ ↦ (c ⬝ᵥ t.1.1 - c ⬝ᵥ u.1.1 + 1) /
            (β - ψ ⬝ᵥ v.1.1)) hw_mem
          have hM_eq : M = (Low.sup' hL fun v : Vσ ↦ (c ⬝ᵥ t.1.1 - c ⬝ᵥ u.1.1 + 1) /
            (β - ψ ⬝ᵥ v.1.1)) + 1 := dite_eq_left hL
          have h1 : c ⬝ᵥ t.1.1 - c ⬝ᵥ u.1.1 + 1 ≤ M * (β - ψ ⬝ᵥ w.1.1) := by
            rw [← div_le_iff₀ (sub_pos.mpr hwL)]; exact hle_sup.trans (by linarith)
          simp only [c_sup, add_dotProduct, smul_dotProduct, smul_eq_mul, hu] at hlt_sup
          linarith [ht_max w (@Finset.mem_univ _ hfinVσ _)]
        have hw_eq : ψ ⬝ᵥ w.1.1 = β := le_antisymm (hψ_le w) (not_lt.mp hw_not_low)
        have hcw_gt : c ⬝ᵥ u.1.1 < c ⬝ᵥ w.1.1 := by
          simp only [c_sup, add_dotProduct, smul_dotProduct, smul_eq_mul, hu] at hlt_sup
          rw [hw_eq] at hlt_sup; linarith
        refine ⟨w, hw_eq, ⟨⟨⟨hadj, hcw_gt⟩, fun ⟨hus_eq, hwt_eq⟩ ↦ ?_⟩⟩⟩
        subst hus_eq; subst hwt_eq; exact hadj_empty.false ⟨hadj, hcw_gt⟩
    have hex_ne_of_all_eq : ¬(∀ y₀ : Vσ, ψ₀ ⬝ᵥ y₀.1.1 = ψ₀ ⬝ᵥ s.1.1) := fun hall ↦ by
      set As := τs \ σ
      have hAs_card : As.card = k := by rw [Finset.card_sdiff_of_subset hσ_sub, hs_v.2]
      let uAs : As → W := fun a ↦ ⟨us ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, by
        rw [LinearMap.mem_ker]; ext f
        have hne : (⟨f.1, hσ_sub f.2⟩ : τs) ≠ ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ := fun h ↦
          (Finset.mem_sdiff.mp a.2).2 (congrArg Subtype.val h ▸ f.2)
        change P.normal f.1 ⬝ᵥ us ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ = 0
        rw [hus ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ ⟨f.1, hσ_sub f.2⟩, ite_eq_right hne]⟩
      have hli_uAs : LinearIndependent ℝ uAs := by
        rw [Fintype.linearIndependent_iff]; intro g hg ⟨a, ha⟩
        have h0 := congrArg (fun q : W ↦ P.normal a ⬝ᵥ q.1) hg
        rw [Submodule.coe_sum, dotProduct_sum, ZeroMemClass.coe_zero, dotProduct_zero] at h0
        rw [Finset.sum_eq_single ⟨a, ha⟩] at h0
        · dsimp only [uAs] at h0
          rw [Submodule.coe_smul, dotProduct_smul, smul_eq_mul,
            hus ⟨a, (Finset.mem_sdiff.mp ha).1⟩ ⟨a, (Finset.mem_sdiff.mp ha).1⟩,
            ite_eq_left rfl, mul_one] at h0
          exact h0
        · intro b _ hne
          have hne' : (⟨a, (Finset.mem_sdiff.mp ha).1⟩ : τs) ≠
              ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ :=
            fun h ↦ hne (Subtype.ext (congrArg Subtype.val h).symm)
          dsimp only [uAs]
          rw [Submodule.coe_smul, dotProduct_smul, smul_eq_mul,
            hus ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ ⟨a, (Finset.mem_sdiff.mp ha).1⟩,
            ite_eq_right hne', mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hspanW : Submodule.span ℝ (Set.range uAs) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hli_uAs, Fintype.card_coe, hAs_card, hfinW])
      have horth : ∀ a : As, ψ₀ ⬝ᵥ (uAs a).1 = 0 := fun a ↦ by
        obtain ⟨w', ⟨_, hinter, hlin⟩, _⟩ :=
          existsUnique_edge_neighbor hP s.1 (Finset.mem_sdiff.mp a.2).1
        obtain ⟨t_e, ht_pos, _, hdiff⟩ := hlin ψ₀ us hus
        have hw'_v := GeomHPolytope.mem_vertices_iff.mp w'.2
        have ha_not_σ : a.1 ∉ σ := (Finset.mem_sdiff.mp a.2).2
        have hw'σ : w'.1 ∈ P.faceSet σ :=
          (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw'_v.1).mp fun g hg ↦
            (Finset.mem_inter.mp (hinter ▸ Finset.mem_erase.mpr
              ⟨fun h : g = a.1 ↦ ha_not_σ (h ▸ hg), hσ_sub hg⟩)).2
        have heq := hall ⟨w', hw'σ⟩; dsimp [uAs]; nlinarith
      have hspan0 : ∀ x0 ∈ Submodule.span ℝ (Set.range uAs), ψ₀ ⬝ᵥ x0.1 = 0 := by
        intro x0 hx0
        induction hx0 using Submodule.span_induction with
        | mem _ hu => obtain ⟨a, rfl⟩ := hu; exact horth a
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [Submodule.coe_add, dotProduct_add, h1, h2, add_zero]
        | smul _ _ _ h1 =>
          rw [Submodule.coe_smul_of_tower, dotProduct_smul, h1, smul_eq_mul, mul_zero]
      exact hψ₀_w₀ (hspan0 w₀.1 (hspanW ▸ Submodule.mem_top))
    rcases hφ₀_cases with ⟨hcard_eq, hstrict⟩ | hzero
    · have hmk_eq : m = k := by rw [Fintype.card_coe, hfinW₀] at hcard_eq; omega
      refine hmain_cases ψ₀ hψ₀_st
        (fun x hx ↦ by have h1 := hψ₀_x x hx; have h2 := hstrict ⟨x, hx⟩; linarith) ?_
      by_cases hex : ∃ y₀ : Vσ, ψ₀ ⬝ᵥ s.1.1 < ψ₀ ⬝ᵥ y₀.1.1
      · exact Or.inl hex
      · push Not at hex
        exact Or.inr ⟨hmk_eq, hex, fun x hx ↦ by
          have h1 := hψ₀_x x hx; have h2 := hstrict ⟨x, hx⟩; linarith⟩
    · have hψ₀_x_eq : ∀ x ∈ X, ψ₀ ⬝ᵥ x.1.1 = ψ₀ ⬝ᵥ s.1.1 := fun x hx ↦ by
        have h1 := hψ₀_x x hx; have h2 := hzero ⟨x, hx⟩; linarith
      have hex_ne : ∃ y₀ : Vσ, ψ₀ ⬝ᵥ y₀.1.1 ≠ ψ₀ ⬝ᵥ s.1.1 := by
        by_contra! hall; exact hex_ne_of_all_eq hall
      obtain ⟨y₀, hy₀ne⟩ := hex_ne
      rcases lt_or_gt_of_ne hy₀ne with hlt | hgt
      · exact hmain_cases (-ψ₀) (by simp [hψ₀_st])
          (fun x hx ↦ by simp [hψ₀_x_eq x hx]) (Or.inl ⟨y₀, by simp [hlt]⟩)
      · exact hmain_cases ψ₀ hψ₀_st (fun x hx ↦ (hψ₀_x_eq x hx).le) (Or.inl ⟨y₀, hgt⟩)
  let F_st : Set (Σ x y, Q x y) := {a | a.1 = s ∧ a.2.1 = t}
  have hadj_F : IsEmpty (TauCeti.WithoutHom F_st s t) := ⟨fun e ↦ e.2 ⟨rfl, rfl⟩⟩
  let φ_incl := TauCeti.WithoutHom.incl F_st
  rcases isEmpty_or_nonempty (Q s t) with hadj | ⟨⟨e_st⟩⟩
  · obtain ⟨P₀, hp₀, hd₀⟩ := (TauCeti.forall_reachableAvoiding_iff_exists_paths
      (Q := TauCeti.WithoutHom F_st) (s := s) (t := t) k).mp
      fun X hsX htX hXcard ↦ hsep_bound X hsX htX hXcard le_rfl (fun _ ↦ hadj)
    let R : Fin k → TauCeti.ArrowWalk Q s t :=
      fun i ↦ @Prefunctor.mapPath Vσ ⟨TauCeti.WithoutHom F_st⟩ Vσ ⟨Q⟩ φ_incl s t (P₀ i)
    have hRv (i : Fin k) : (R i).vertices = (P₀ i).vertices :=
      TauCeti.ArrowWalk.vertices_mapPath_of_obj_eq_id φ_incl rfl (P₀ i)
    have hdR : Pairwise fun i j ↦ (R i).InternallyDisjoint (R j) := fun i j hij ↦
      TauCeti.ArrowWalk.internallyDisjoint_def.mpr fun v hvi hvj ↦
        TauCeti.ArrowWalk.internallyDisjoint_def.mp (hd₀ hij) v (hRv i ▸ hvi) (hRv j ▸ hvj)
    refine ⟨R, TauCeti.injective_of_pairwise_internallyDisjoint hdR
      (fun i ↦ hRv i ▸ (P₀ i).exists_mem_vertices_ne_ne hst hadj_F),
      fun i ↦ TauCeti.ArrowWalk.isPath_def _ |>.mpr
        (hRv i ▸ (TauCeti.ArrowWalk.isPath_def _).mp (hp₀ i)), hdR⟩
  · obtain ⟨P₀, hp₀, hd₀⟩ := (TauCeti.forall_reachableAvoiding_iff_exists_paths
      (Q := TauCeti.WithoutHom F_st) (s := s) (t := t) (k - 1)).mp
      fun X hsX htX hXcard ↦ hsep_bound X hsX htX hXcard (by omega) (fun h ↦ by omega)
    let R₀ : Fin (k - 1) → TauCeti.ArrowWalk Q s t :=
      fun i ↦ @Prefunctor.mapPath Vσ ⟨TauCeti.WithoutHom F_st⟩ Vσ ⟨Q⟩ φ_incl s t (P₀ i)
    have hR₀v (i : Fin (k - 1)) : (R₀ i).vertices = (P₀ i).vertices :=
      TauCeti.ArrowWalk.vertices_mapPath_of_obj_eq_id φ_incl rfl (P₀ i)
    have hint (i : Fin (k - 1)) : ∃ v ∈ (R₀ i).vertices, v ≠ s ∧ v ≠ t :=
      hR₀v i ▸ (P₀ i).exists_mem_vertices_ne_ne hst hadj_F
    let R_sum : Fin ((k - 1) + 1) → TauCeti.ArrowWalk Q s t :=
      Fin.lastCases ((TauCeti.ArrowWalk.nil s).cons e_st) R₀
    have hRl : R_sum (Fin.last (k - 1)) = (TauCeti.ArrowWalk.nil s).cons e_st :=
      Fin.lastCases_last ..
    have hRc (i : Fin (k - 1)) : R_sum i.castSucc = R₀ i := Fin.lastCases_castSucc ..
    have hd_sum : Pairwise fun i j ↦ (R_sum i).InternallyDisjoint (R_sum j) := fun i j hij ↦
      TauCeti.ArrowWalk.internallyDisjoint_def.mpr fun v hvi hvj ↦ by
        cases i using Fin.lastCases with
        | last => simpa [hRl] using hvi
        | cast i =>
          cases j using Fin.lastCases with
          | last => simpa [hRl] using hvj
          | cast j =>
            rw [hRc i, hR₀v i] at hvi; rw [hRc j, hR₀v j] at hvj
            exact TauCeti.ArrowWalk.internallyDisjoint_def.mp
              (hd₀ fun h ↦ hij (congrArg _ h)) v hvi hvj
    have hinj_sum : Function.Injective R_sum := fun i j hEq ↦ by
      by_contra hne
      have hex_int : ∃ v ∈ (R_sum i).vertices, v ≠ s ∧ v ≠ t := by
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact absurd rfl hne
          | cast j => obtain ⟨v, hv, h2⟩ := hint j; exact ⟨v, hEq ▸ hRc j ▸ hv, h2⟩
        | cast i => obtain ⟨v, hv, h2⟩ := hint i; exact ⟨v, hRc i ▸ hv, h2⟩
      obtain ⟨v, hv, hvs, hvt⟩ := hex_int
      exact (TauCeti.ArrowWalk.internallyDisjoint_def.mp (hd_sum hne) v hv (hEq ▸ hv)).elim hvs hvt
    have hp_sum (i : Fin ((k - 1) + 1)) : (R_sum i).IsPath := by
      cases i using Fin.lastCases with
      | last => rw [hRl]; simpa [TauCeti.ArrowWalk.isPath_def] using hst
      | cast i =>
        rw [hRc i, TauCeti.ArrowWalk.isPath_def, hR₀v i]
        exact (TauCeti.ArrowWalk.isPath_def _).mp (hp₀ i)
    let eqv : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
    exact ⟨fun i ↦ R_sum (eqv i), hinj_sum.comp eqv.injective, fun i ↦ hp_sum (eqv i),
      hd_sum.comp_of_injective eqv.injective⟩

end Papers.arxiv_2604_04097
