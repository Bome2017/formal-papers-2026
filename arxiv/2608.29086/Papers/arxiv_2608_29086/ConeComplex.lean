module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoto Morikawa, "A novel mathematical model
   of protein interactions (2): The mathematics behind the model", arXiv:2608.29086,
   https://arxiv.org/abs/2608.29086. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29086.Covering
public import Papers.arxiv_2608_29086.TangentCone
public import Papers.arxiv_2608_29086.Cohomology

/-!
# Exactness of Cone Vector Fields, Affine Flows, and the Cone Complex

Formalizes Lemma `lem_b_exact` ($\beta_{\mathrm{Cone}\, A} = d^0 \alpha_{\mathrm{Cone}\, A}$),
restricted cones `CONE(M)`, affine and collective affine flows, the hexagon/diamond/singleton open
covering `hexDiamondTriCover`, Proposition F, the canonical section and closed consistent vector
field of a regular flow with Proposition G, the disproof of Claim 3 via `horizNormalFlow`, and the
cone complex $\prod^\ast \mathrm{CONE}(\bigcap^\ast S_i)$ with Lemma H and its converse
counterexample.

## Main declarations

* `vecFieldOfCone_eq_d0`, `vecFieldOfCone_isExact`, `vecFieldOfCone_restrict_eq_d0`,
  `vecFieldOfCone_restrict_isExact`: Lemma `lem_b_exact` and submesh restriction.
* `RestrictedCone`, `restrictCone`, `affineFlow`, `IsAffineFlow`, `collectiveAffineFlow`,
  `IsCollectiveAffineFlow`: restricted cones, affine flows, and collective affine flows.
* `hexDiamondTriCover`, `proposition_F`: hexagon/diamond/singleton covering and Proposition F.
* `sectionOfRegularFlow`, `vecFieldOfRegularFlow`, `vecFieldOfRegularFlow_mod_three`,
  `proposition_G`: canonical section, vector field of a regular flow, and Proposition G.
* `Claim3_RegularFlowsOnH0AreAffine`, `horizNormalFlow`, `not_claim3`: Claim 3 and its disproof.
* `ConeProd`, `ConePairFun`, `coneIota`, `coneDelta0`, `IsExactConeProd`, `IsClosedConeProd`,
  `lemma_H_forward`, `lemma_H_converse_false`, `exists_closed_coneProd_of_isAffine`: cone complex
  and Lemma H.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  Section 3.2.6 (Lemma `lem_b_exact`) and Section 3.2.7 (Sections 3.2.7.1–3.2.7.2).

## Formalization Notes

* Claim 3 (Section 3.2.7.1, `arXiv:2608.29086`) is false: `horizNormalFlow` is a regular flow on
  `H₀` that is not affine (`not_claim3`).
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Lemma `lem_b_exact`: Exactness of Cone Vector Fields (Section 3.2.6) -/

/-- **Lemma (`lem_b_exact`)**: $\beta_{\mathrm{Cone}\, A} = d^0 \alpha_{\mathrm{Cone}\, A}$. -/
lemma vecFieldOfCone_eq_d0 (C : TangentCone) :
    vecFieldOfCone C = d0 fullMesh (potentialOfCone C) :=
  Cochain1.ext_eval fun e => by
    rw [vecFieldOfCone_eval, d0_eval, potentialOfCone_eval, potentialOfCone_eval]

/-- **Lemma (`lem_b_exact`)**: Every cone vector field $\beta_{\mathrm{Cone}\, A}$ is exact. -/
lemma vecFieldOfCone_isExact (C : TangentCone) : IsExact (vecFieldOfCone C) :=
  ⟨potentialOfCone C, (vecFieldOfCone_eq_d0 C).symm⟩

/-- Restricting $\beta_{\mathrm{Cone}\, A}$ to `M ⊆ H₀` equals
$d^0(\alpha_{\mathrm{Cone}\, A}|_M)$. -/
lemma vecFieldOfCone_restrict_eq_d0 (C : TangentCone) (M : Submesh) :
    Cochain1.restrict (Set.subset_univ M) (vecFieldOfCone C) =
      d0 M (Cochain0.restrict (Set.subset_univ M) (potentialOfCone C)) := by
  rw [vecFieldOfCone_eq_d0]
  exact d0_restrict (M := fullMesh) (Set.subset_univ M) (potentialOfCone C)

/-- The restriction of $\beta_{\mathrm{Cone}\, A}$ to any submesh `M ⊆ H₀` is exact. -/
lemma vecFieldOfCone_restrict_isExact (C : TangentCone) (M : Submesh) :
    IsExact (Cochain1.restrict (Set.subset_univ M) (vecFieldOfCone C)) :=
  ⟨Cochain0.restrict (Set.subset_univ M) (potentialOfCone C),
    (vecFieldOfCone_restrict_eq_d0 C M).symm⟩

/-! ### Restricted Cones `CONE(M)`, Affine Flows, and Collective Affine Flows -/

/-- The collection $\mathrm{CONE}(M)$ of surface maps $v_{\partial \mathrm{Cone}\, A}$ restricted
to $|M|$. -/
abbrev RestrictedCone (M : Submesh) : Type :=
  {f : geomRegion M → Space3 // ∃ C : TangentCone, ∀ p : geomRegion M, f p = surfaceMap C p.1}

/-- The restriction `(Cone A, M) ∈ CONE(M)` of a tangent cone `C` to `M`. -/
noncomputable def restrictCone (C : TangentCone) (M : Submesh) : RestrictedCone M :=
  ⟨fun p => surfaceMap C p.1, C, fun _ => rfl⟩

@[simp]
lemma restrictCone_apply (C : TangentCone) (M : Submesh) (p : geomRegion M) :
    (restrictCone C M).1 p = surfaceMap C p.1 := rfl

lemma restrictCone_eq_iff_heightZ (C₁ C₂ : TangentCone) (M : Submesh) :
    restrictCone C₁ M = restrictCone C₂ M ↔
      ∀ v ∈ vertexSet M, heightZ C₁ v = heightZ C₂ v := by
  rw [← surfaceMap_eqOn_geomRegion_iff_heightZ_eq]
  exact ⟨fun h p hp => congrFun (congrArg Subtype.val h) ⟨p, hp⟩,
    fun h => Subtype.ext (funext fun p => h p.2)⟩

/-- Restricts a restricted cone from `M` to a submesh `S ⊆ M`. -/
noncomputable def RestrictedCone.restrict {M S : Submesh} (hSM : S ⊆ M)
    (c : RestrictedCone M) : RestrictedCone S :=
  ⟨fun p => c.1 ⟨p.1, geomRegion_mono hSM p.2⟩,
    let ⟨C, hC⟩ := c.2; ⟨C, fun p => hC ⟨p.1, geomRegion_mono hSM p.2⟩⟩⟩

@[simp]
lemma RestrictedCone.restrict_restrictCone {M S : Submesh} (hSM : S ⊆ M) (C : TangentCone) :
    (restrictCone C M).restrict hSM = restrictCone C S := rfl

/-- The affine flow $\Psi(\mathrm{Cone}\, A, M) := \Psi_{\mathrm{Cone}\, A}|_M$ on `M`. -/
noncomputable def affineFlow (C : TangentCone) (M : Submesh) : Flow M :=
  (flowOfCone C).restrict M

lemma affineFlow_isRegular (C : TangentCone) (M : Submesh) : (affineFlow C M).IsRegular :=
  flowOfCone_restrict_isRegular C M

lemma affineFlow_restrict {M S : Submesh} (hSM : S ⊆ M) (C : TangentCone) :
    (affineFlow C M).restrict S = affineFlow C S :=
  Flow.restrict_restrict (flowOfCone C) hSM

/-- A flow $\Psi \in \mathrm{FLOW}(M)$ is affine if it is induced by some tangent cone `C`. -/
def IsAffineFlow {M : Submesh} (Ψ : Flow M) : Prop :=
  ∃ C : TangentCone, Ψ = affineFlow C M

/-- Remark (Section 3.2.7.1): Every affine flow on `M ⊆ H₀` extends to an affine flow on `H₀`. -/
lemma isAffineFlow_extends {M : Submesh} {Ψ : Flow M} (haff : IsAffineFlow Ψ) :
    ∃ Φ : Flow fullMesh, IsAffineFlow Φ ∧ Φ.restrict M = Ψ :=
  let ⟨C, hC⟩ := haff
  ⟨affineFlow C fullMesh, ⟨C, rfl⟩, hC ▸ affineFlow_restrict (Set.subset_univ M) C⟩

lemma affineFlow_shift (k : ℤ) (C : TangentCone) (M : Submesh) :
    affineFlow (C.shift k) M = affineFlow C M := by simp [affineFlow, flowOfCone_shift]

lemma affineFlow_eq_of_restrictCone_eq {M : Submesh} {C₁ C₂ : TangentCone}
    (h : restrictCone C₁ M = restrictCone C₂ M) : affineFlow C₁ M = affineFlow C₂ M := by
  have hh := (restrictCone_eq_iff_heightZ C₁ C₂ M).mp h
  refine Flow.ext <| Set.ext fun e => ?_
  simp only [affineFlow, Flow.mem_restrict_normalEdges]
  refine and_congr_left fun he => ?_
  rcases FlatEdge.exists_mk e with ⟨u, v, huv, rfl⟩
  rcases mem_edgeSet_iff.mp he with ⟨t, htM, hte⟩
  have ⟨hu, hv⟩ := (FlatTriangle.mem_edges_mk_iff huv).mp hte
  rw [mem_flowOfCone_normalEdges_iff_heightZ, mem_flowOfCone_normalEdges_iff_heightZ,
    hh u ⟨t, htM, hu⟩, hh v ⟨t, htM, hv⟩]

/-- Collective affine flow $\sum_{i \in I} \Psi(\mathrm{Cone}\, A_i, S_i)$ over a covering `V`. -/
noncomputable def collectiveAffineFlow {M : Submesh} (V : OpenCovering M)
    (A : V.I → TangentCone) : Flow M :=
  collectiveFlow V (fun i => affineFlow (A i) (V.S i))

/-- A flow $\Psi \in \mathrm{FLOW}(M)$ is a collective affine flow if it is glued from a
consistent family of local affine flows on some open covering of `M`. -/
def IsCollectiveAffineFlow {M : Submesh} (Ψ : Flow M) : Prop :=
  ∃ (V : OpenCovering M) (A : V.I → TangentCone),
    IsConsistentFlowFamily V (fun i => affineFlow (A i) (V.S i)) ∧
      Ψ = collectiveAffineFlow V A

/-! ### Hexagon/Diamond/Singleton Open Covering and Proposition F -/

private lemma mem_hyperplaneH_of_mem_geom {t : FlatTriangle} {p : Space3} (hpt : p ∈ t.geom) :
    p ∈ HyperplaneH :=
  convexHull_min (by rintro _ ⟨z, _, rfl⟩; exact z.toSpace3_mem_H) (fun x hx y hy c d _ _ _ => by
    simp only [mem_hyperplaneH_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    linear_combination c * hx + d * hy) hpt

private lemma eq_toSpace3_of_toGrid2 {p : Space3} (hpH : p ∈ HyperplaneH) {w : FlatVertex}
    (h1 : (toGrid2 p).1 = w.x) (h2 : (toGrid2 p).2 = w.y) : p = w.toSpace3 := by
  have hwH := w.toSpace3_mem_H; have hgw := toGrid2_toSpace3 w
  have hw0 := congrArg Prod.fst hgw; have hw1 := congrArg Prod.snd hgw
  simp only [toGrid2_apply] at h1 h2 hw0 hw1; simp only [mem_hyperplaneH_iff] at hpH hwH
  apply space3_ext <;> linarith

private lemma mem_edge_geom_grid2 {u v : FlatVertex} {huv : IsMeshEdge u v} {p : Space3}
    (hpe : p ∈ (mkFlatEdge huv).geom) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      (toGrid2 p).1 = (u.x : ℝ) + b * ((v.x : ℝ) - u.x) ∧
      (toGrid2 p).2 = (u.y : ℝ) + b * ((v.y : ℝ) - u.y) := by
  have himg : toGrid2 p ∈ convexHull ℝ {((u.x : ℝ), (u.y : ℝ)), ((v.x : ℝ), (v.y : ℝ))} := by
    have hsub : toGrid2 '' (FlatVertex.toSpace3 '' (mkFlatEdge huv).vertexSet) =
        {((u.x : ℝ), (u.y : ℝ)), ((v.x : ℝ), (v.y : ℝ))} := by
      ext q; simp only [Set.mem_image, Finset.mem_coe, FlatEdge.mem_vertexSet_mk,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, ⟨z, rfl | rfl, rfl⟩, rfl⟩; exacts
          [Or.inl (toGrid2_toSpace3 z), Or.inr (toGrid2_toSpace3 z)],
        by rintro (rfl | rfl); exacts
          [⟨u.toSpace3, ⟨u, Or.inl rfl, rfl⟩, toGrid2_toSpace3 u⟩,
           ⟨v.toSpace3, ⟨v, Or.inr rfl, rfl⟩, toGrid2_toSpace3 v⟩]⟩
    rw [← hsub, ← LinearMap.image_convexHull]; exact Set.mem_image_of_mem _ hpe
  rw [convexHull_pair] at himg
  rcases himg with ⟨a, b, ha, hb, hab, heq⟩
  have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
  have ha1 : a = 1 - b := by linarith
  exact ⟨b, hb, by linarith, by rw [← hx, ha1]; ring, by rw [← hy, ha1]; ring⟩

private lemma flatEdge_exists_pos_mk (e : FlatEdge) :
    ∃ (u v : FlatVertex) (huv : IsMeshEdge u v), e = mkFlatEdge huv ∧
      ((v.x = u.x + 1 ∧ v.y = u.y) ∨ (v.x = u.x ∧ v.y = u.y + 1) ∨
        (v.x = u.x + 1 ∧ v.y = u.y + 1)) := by
  rcases FlatEdge.exists_mk e with ⟨u, v, huv, rfl⟩
  have hm := huv
  simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  have hs : mkFlatEdge huv = mkFlatEdge (isMeshEdge_symm.symm _ _ huv) := FlatEdge.ext Sym2.eq_swap
  rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  exacts [⟨u, v, huv, rfl, Or.inl ⟨by omega, by omega⟩⟩,
    ⟨v, u, isMeshEdge_symm.symm _ _ huv, hs, Or.inl ⟨by omega, by omega⟩⟩,
    ⟨u, v, huv, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩,
    ⟨v, u, isMeshEdge_symm.symm _ _ huv, hs, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩,
    ⟨u, v, huv, rfl, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩,
    ⟨v, u, isMeshEdge_symm.symm _ _ huv, hs, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩]

private lemma vertex_mem_edge_of_toSpace3_mem_geom {v : FlatVertex} {e : FlatEdge}
    (hpe : v.toSpace3 ∈ e.geom) : v ∈ e.vertexSet := by
  rcases flatEdge_exists_pos_mk e with ⟨a, c, hac, rfl, hdir⟩
  rcases mem_edge_geom_grid2 (huv := hac) hpe with ⟨b, hb0, hb1, hbx, hby⟩
  rw [toGrid2_toSpace3] at hbx hby; dsimp only at hbx hby; rw [FlatEdge.mem_vertexSet_mk]
  rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
  · rw [hx] at hbx; rw [hy] at hby; push_cast at hbx hby
    have h1 : a.x ≤ v.x := by exact_mod_cast (by linarith : (a.x : ℝ) ≤ v.x)
    have h2 : v.x ≤ a.x + 1 := by exact_mod_cast (by linarith : (v.x : ℝ) ≤ a.x + 1)
    have h3 : a.y ≤ v.y := by exact_mod_cast (by linarith : (a.y : ℝ) ≤ v.y)
    have h4 : v.y ≤ a.y + 1 := by exact_mod_cast (by linarith : (v.y : ℝ) ≤ a.y + 1)
    have h5 : (v.x - a.x) * (c.y - a.y) = (v.y - a.y) * (c.x - a.x) := by
      exact_mod_cast (by rw [hx, hy]; push_cast; linarith :
        ((v.x : ℝ) - a.x) * ((c.y : ℝ) - a.y) = ((v.y : ℝ) - a.y) * ((c.x : ℝ) - a.x))
    rw [hx, hy] at h5; simp only [add_sub_cancel_left, sub_self, mul_one, mul_zero] at h5
    by_cases hv : v = a
    · exact Or.inl hv
    · have hne : v.x ≠ a.x ∨ v.y ≠ a.y := by
        by_contra h; push Not at h; exact hv (FlatVertex.ext h.1 h.2)
      exact Or.inr (FlatVertex.ext (by omega) (by omega))

private lemma eq_of_strict_in_unit {k₁ k₂ : ℤ} {r : ℝ}
    (h1 : (k₁ : ℝ) < r) (h2 : r < (k₁ : ℝ) + 1)
    (h3 : (k₂ : ℝ) ≤ r) (h4 : r ≤ (k₂ : ℝ) + 1) : k₁ = k₂ := by
  have a : k₁ < k₂ + 1 := by exact_mod_cast (lt_of_lt_of_le h1 h4)
  have b : k₂ < k₁ + 1 := by exact_mod_cast (lt_of_le_of_lt h3 h2)
  omega

private lemma not_int_in_open_unit {k m : ℤ} {r : ℝ}
    (h1 : (k : ℝ) < r) (h2 : r < (k : ℝ) + 1) (heq : r = m) : False := by
  have a : k < m := by exact_mod_cast (heq ▸ h1)
  have b : m < k + 1 := by exact_mod_cast (heq ▸ h2)
  omega

private lemma edge_eq_of_open_mem {e₁ e₂ : FlatEdge} {p : Space3}
    (hpH : p ∈ HyperplaneH) (hp1 : p ∈ e₁.geom) (hp2 : p ∈ e₂.geom)
    (hnotv : ∀ w ∈ e₁.vertexSet, p ≠ w.toSpace3) : e₂ = e₁ := by
  rcases flatEdge_exists_pos_mk e₁ with ⟨u, v, huv, rfl, hdir1⟩
  rcases flatEdge_exists_pos_mk e₂ with ⟨a, c, hac, rfl, hdir2⟩
  rcases mem_edge_geom_grid2 (huv := huv) hp1 with ⟨b₁, hb10, hb11, h1x, h1y⟩
  rcases mem_edge_geom_grid2 (huv := hac) hp2 with ⟨b₂, hb20, hb21, h2x, h2y⟩
  have hb1p : 0 < b₁ := lt_of_le_of_ne hb10 fun h => hnotv u (by simp [FlatEdge.mem_vertexSet_mk])
    (eq_toSpace3_of_toGrid2 hpH (by rw [← h] at h1x; linarith) (by rw [← h] at h1y; linarith))
  have hb1l : b₁ < 1 := lt_of_le_of_ne hb11 fun h => hnotv v (by simp [FlatEdge.mem_vertexSet_mk])
    (eq_toSpace3_of_toGrid2 hpH (by rw [h] at h1x; linarith) (by rw [h] at h1y; linarith))
  have mk_eq : a.x = u.x → a.y = u.y → c.x = v.x → c.y = v.y →
      mkFlatEdge hac = mkFlatEdge huv := fun h1 h2 h3 h4 =>
    FlatEdge.ext (Sym2.eq_iff.mpr (Or.inl ⟨FlatVertex.ext h1 h2, FlatVertex.ext h3 h4⟩))
  rcases hdir1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
    rcases hdir2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
    (rw [hx1] at h1x; rw [hy1] at h1y; rw [hx2] at h2x; rw [hy2] at h2y;
      push_cast at h1x h1y h2x h2y)
  · have hux : u.x = a.x := eq_of_strict_in_unit (r := (toGrid2 p).1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have huy : u.y = a.y := by exact_mod_cast (by linarith : (u.y : ℝ) = a.y)
    exact mk_eq hux.symm huy.symm (by omega) (by omega)
  · exact absurd (by linarith : (toGrid2 p).1 = a.x)
      (not_int_in_open_unit (k := u.x) (by linarith) (by linarith))
  · exact absurd (by push_cast; linarith : (toGrid2 p).1 = ((a.x - a.y + u.y : ℤ) : ℝ))
      (not_int_in_open_unit (k := u.x) (by linarith) (by linarith))
  · exact absurd (by linarith : (toGrid2 p).2 = a.y)
      (not_int_in_open_unit (k := u.y) (by linarith) (by linarith))
  · have hux : u.x = a.x := by exact_mod_cast (by linarith : (u.x : ℝ) = a.x)
    have huy : u.y = a.y := eq_of_strict_in_unit (r := (toGrid2 p).2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact mk_eq hux.symm huy.symm (by omega) (by omega)
  · exact absurd (by push_cast; linarith : (toGrid2 p).2 = ((u.x - a.x + a.y : ℤ) : ℝ))
      (not_int_in_open_unit (k := u.y) (by linarith) (by linarith))
  · exact absurd (by linarith : (toGrid2 p).2 = a.y)
      (not_int_in_open_unit (k := u.y) (by linarith) (by linarith))
  · exact absurd (by linarith : (toGrid2 p).1 = a.x)
      (not_int_in_open_unit (k := u.x) (by linarith) (by linarith))
  · have hux : u.x = a.x := eq_of_strict_in_unit (r := (toGrid2 p).1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have huy : u.y = a.y := eq_of_strict_in_unit (r := (toGrid2 p).2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact mk_eq hux.symm huy.symm (by omega) (by omega)

private lemma vertex_mem_shared_edge {t₁ t₂ : FlatTriangle} {e : FlatEdge} {w : FlatVertex}
    (hne : t₁ ≠ t₂) (he1 : e ∈ t₁.edges) (he2 : e ∈ t₂.edges)
    (hw1 : w ∈ t₁.vertexSet) (hw2 : w ∈ t₂.vertexSet) : w ∈ e.vertexSet := by
  by_contra hnot
  have hcard : 3 ≤ (t₁.vertexSet ∩ t₂.vertexSet).card := by
    have := Finset.card_le_card (Finset.insert_subset (Finset.mem_inter.mpr ⟨hw1, hw2⟩)
      (Finset.subset_inter (FlatTriangle.mem_edges_iff.mp he1) (FlatTriangle.mem_edges_iff.mp he2)))
    rwa [Finset.card_insert_of_notMem hnot, FlatEdge.card_vertexSet] at this
  exact hne (FlatTriangle.vertexSet_inj
    ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [FlatTriangle.card_vertexSet]; exact hcard)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [FlatTriangle.card_vertexSet]; exact hcard))))

private lemma exists_boundaryEdge_at_vertex {M : Submesh} {w : FlatVertex} {t s₀ : FlatTriangle}
    (hw_t : w ∈ t.vertexSet) (htM : t ∈ M) (hs₀hex : s₀ ∈ hexAround w) (hs₀notM : s₀ ∉ M) :
    ∃ e' ∈ boundaryEdges M, w ∈ e'.vertexSet := by
  let c : Fin 6 → FlatTriangle := ![⟨w.x, w.y, true⟩, ⟨w.x, w.y, false⟩,
    ⟨w.x - 1, w.y, true⟩, ⟨w.x - 1, w.y - 1, false⟩,
    ⟨w.x - 1, w.y - 1, true⟩, ⟨w.x, w.y - 1, false⟩]
  have hc_mem : ∀ k : Fin 6, w ∈ (c k).vertexSet := fun k =>
    mem_hexAround_iff.mp (by fin_cases k <;> simp [c, hexAround_def])
  have hc_adj : ∀ k : Fin 6, dualGraph.Adj (c k) (c ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
    intro k; fin_cases k
    · exact (dualAdj_same_cell w.x w.y).symm
    · simpa [c, show w.x - 1 + 1 = w.x by omega] using (dualAdj_up_right (w.x - 1) w.y).symm
    · simpa [c, show w.y - 1 + 1 = w.y by omega] using (dualAdj_down_up (w.x - 1) (w.y - 1)).symm
    · exact dualAdj_same_cell (w.x - 1) (w.y - 1)
    · simpa [c, show w.x - 1 + 1 = w.x by omega] using dualAdj_up_right (w.x - 1) (w.y - 1)
    · simpa [c, show w.y - 1 + 1 = w.y by omega] using dualAdj_down_up w.x (w.y - 1)
  have hex_k : ∃ k : Fin 6, c k ∈ M ∧ c ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ ∉ M := by
    by_contra hall; push Not at hall
    have find_k : ∀ s ∈ hexAround w, ∃ k : Fin 6, c k = s := fun s hs => by
      simp only [hexAround_def, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    rcases find_k t (mem_hexAround_iff.mpr hw_t) with ⟨k₁, hk₁⟩
    rcases find_k s₀ hs₀hex with ⟨k₂, hk₂⟩
    have hstep : ∀ n : ℕ, c ⟨(k₁.1 + n) % 6, Nat.mod_lt _ (by omega)⟩ ∈ M := fun n => by
      induction n with
      | zero =>
        simpa [show (⟨k₁.1 % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = k₁ from
          Fin.ext (Nat.mod_eq_of_lt k₁.2), hk₁] using htM
      | succ m ih =>
        simpa [show ((k₁.1 + m) % 6 + 1) % 6 = (k₁.1 + (m + 1)) % 6 by omega] using
          hall ⟨(k₁.1 + m) % 6, Nat.mod_lt _ (by omega)⟩ ih
    have hk2_in := hstep ((k₂.1 + 6 - k₁.1) % 6)
    have hfin : (⟨(k₁.1 + (k₂.1 + 6 - k₁.1) % 6) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = k₂ :=
      Fin.ext (by dsimp; have := k₁.2; have := k₂.2; omega)
    rw [hfin, hk₂] at hk2_in; exact hs₀notM hk2_in
  rcases hex_k with ⟨k, hkin, hkout⟩; rcases hc_adj k with ⟨hne, e', he1, he2⟩
  exact ⟨e', ⟨⟨c k, hkin, he1⟩, _, hkout, he2⟩,
    vertex_mem_shared_edge hne he1 he2 (hc_mem k) (hc_mem _)⟩

/-- Equivalence between `FlatTriangle` and `ℤ` for indexing open coverings. -/
noncomputable def flatTriangleEquivInt : FlatTriangle ≃ ℤ :=
  let e1 : FlatTriangle ≃ (ℤ × ℤ) ⊕ (ℤ × ℤ) :=
    { toFun := fun t => if t.up then Sum.inl (t.x, t.y) else Sum.inr (t.x, t.y)
      invFun := fun | Sum.inl p => ⟨p.1, p.2, true⟩ | Sum.inr p => ⟨p.1, p.2, false⟩
      left_inv := fun ⟨_, _, b⟩ => by cases b <;> rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
  (e1.trans (Denumerable.eqv _)).trans (Denumerable.eqv ℤ).symm

/-- Equivalence encoding hexagon, edge-diamond, and singleton patch keys into `ℤ`. -/
noncomputable def hexDiamondTriKeyEquiv :
    (FlatVertex ⊕ (FlatTriangle × FlatTriangle) ⊕ FlatTriangle) ≃ ℤ :=
  let e := Equiv.sumCongr flatVertexEquivInt
    (Equiv.sumCongr (Equiv.prodCongr flatTriangleEquivInt flatTriangleEquivInt)
      flatTriangleEquivInt)
  (e.trans (Denumerable.eqv _)).trans (Denumerable.eqv ℤ).symm

/-- Predicate selecting valid hexagon, edge-diamond, and singleton keys inside `M`. -/
def isHexDiamondTriKey (M : Submesh) :
    FlatVertex ⊕ (FlatTriangle × FlatTriangle) ⊕ FlatTriangle → Prop
  | Sum.inl v => (hexAround v : Submesh) ⊆ M
  | Sum.inr (Sum.inl (t₁, t₂)) => t₁ ∈ M ∧ t₂ ∈ M ∧ dualGraph.Adj t₁ t₂
  | Sum.inr (Sum.inr t) => t ∈ M

/-- Submesh patch associated with a hexagon, edge-diamond, or singleton key. -/
def hexDiamondTriPatch :
    FlatVertex ⊕ (FlatTriangle × FlatTriangle) ⊕ FlatTriangle → Submesh
  | Sum.inl v => (hexAround v : Submesh)
  | Sum.inr (Sum.inl (t₁, t₂)) => {t₁, t₂}
  | Sum.inr (Sum.inr t) => {t}

lemma hexDiamondTriPatch_subset {M : Submesh}
    {k : FlatVertex ⊕ (FlatTriangle × FlatTriangle) ⊕ FlatTriangle}
    (hk : isHexDiamondTriKey M k) : hexDiamondTriPatch k ⊆ M := by
  rcases k with v | ⟨t₁, t₂⟩ | t
  · exact hk
  · rintro s (rfl | rfl); exacts [hk.1, hk.2.1]
  · rintro s rfl; exact hk

lemma hexDiamondTriPatch_holeFree {M : Submesh}
    {k : FlatVertex ⊕ (FlatTriangle × FlatTriangle) ⊕ FlatTriangle}
    (hk : isHexDiamondTriKey M k) : IsHoleFree (hexDiamondTriPatch k) := by
  rcases k with v | ⟨t₁, t₂⟩ | t
  · exact isHoleFree_hexAround v
  · rcases hk.2.2 with ⟨_, e, he1, he2⟩; rcases FlatEdge.exists_mk e with ⟨w, _, hwu, rfl⟩
    refine isHoleFree_of_subset_hexAround (v := w) ?_; rintro s (rfl | rfl)
    exacts [mem_hexAround_iff.mpr ((FlatTriangle.mem_edges_mk_iff hwu).mp he1).1,
      mem_hexAround_iff.mpr ((FlatTriangle.mem_edges_mk_iff hwu).mp he2).1]
  · refine isHoleFree_of_subset_hexAround (v := t.vertices 0) ?_
    rintro s rfl; exact mem_hexAround_iff.mpr (by simp [FlatTriangle.vertexSet_def])

/-- The canonical open covering of any submesh `M ⊆ H₀` by all full $6$-triangle hexagons,
$2$-triangle edge-diamonds, and singleton triangles contained in `M`. -/
noncomputable def hexDiamondTriCover (M : Submesh) : OpenCovering M where
  I := hexDiamondTriKeyEquiv '' {k | isHexDiamondTriKey M k}
  S := fun i => hexDiamondTriPatch (hexDiamondTriKeyEquiv.symm i.1)
  subset := fun i => by
    rcases i.2 with ⟨k, hk, hkeq⟩
    rw [← hkeq, Equiv.symm_apply_apply]; exact hexDiamondTriPatch_subset hk
  holeFree := fun i => by
    rcases i.2 with ⟨k, hk, hkeq⟩
    rw [← hkeq, Equiv.symm_apply_apply]; exact hexDiamondTriPatch_holeFree hk
  cover_int := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp.1 with ⟨t, htM, hpt⟩
      have hpH := mem_hyperplaneH_of_mem_geom hpt
      by_cases hv : ∃ v ∈ t.vertexSet, p = v.toSpace3
      · rcases hv with ⟨v, hvt, rfl⟩
        have hhex_sub : (hexAround v : Submesh) ⊆ M := fun s₀ hs₀ => by
          by_contra hs₀not
          rcases exists_boundaryEdge_at_vertex hvt htM hs₀ hs₀not with ⟨e', he'bd, hve'⟩
          exact hp.2 (Set.mem_iUnion₂.mpr ⟨e', he'bd, subset_convexHull ℝ _ ⟨v, hve', rfl⟩⟩)
        refine Set.mem_iUnion.mpr ⟨⟨hexDiamondTriKeyEquiv (Sum.inl v),
          ⟨Sum.inl v, hhex_sub, rfl⟩⟩, ?_⟩
        simp only [Equiv.symm_apply_apply, hexDiamondTriPatch]
        refine ⟨Set.mem_iUnion₂.mpr ⟨t, mem_hexAround_iff.mpr hvt, hpt⟩, fun hbd => ?_⟩
        rcases Set.mem_iUnion₂.mp hbd with ⟨e', ⟨_, t', ht'not, het'⟩, hpe'⟩
        exact ht'not (mem_hexAround_iff.mpr
          ((FlatTriangle.mem_edges_iff.mp het') (vertex_mem_edge_of_toSpace3_mem_geom hpe')))
      · by_cases hedge : ∃ e ∈ t.edges, p ∈ e.geom
        · rcases hedge with ⟨e, het, hpe⟩
          let t' := e.otherTriangle t
          have ht'M : t' ∈ M := by
            by_contra ht'not
            exact hp.2 (Set.mem_iUnion₂.mpr
              ⟨e, ⟨⟨t, htM, het⟩, t', ht'not, FlatEdge.mem_otherTriangle_edges het⟩, hpe⟩)
          have hadj : dualGraph.Adj t t' := dualAdj_otherTriangle het
          refine Set.mem_iUnion.mpr ⟨⟨hexDiamondTriKeyEquiv (Sum.inr (Sum.inl (t, t'))),
            ⟨Sum.inr (Sum.inl (t, t')), ⟨htM, ht'M, hadj⟩, rfl⟩⟩, ?_⟩
          simp only [Equiv.symm_apply_apply, hexDiamondTriPatch]
          refine ⟨Set.mem_iUnion₂.mpr ⟨t, Or.inl rfl, hpt⟩, fun hbd => ?_⟩
          rcases Set.mem_iUnion₂.mp hbd with ⟨e', ⟨_, s, hsnot, hes⟩, hpe'⟩
          have heq : e' = e := edge_eq_of_open_mem hpH hpe hpe' fun w hw hp_eq =>
            hv ⟨w, (FlatTriangle.mem_edges_iff.mp het) hw, hp_eq⟩
          subst heq
          rcases FlatEdge.mem_edges_unique_other het (FlatEdge.mem_otherTriangle_edges het) hes
            with h1 | h2 | h3
          · exact hadj.1 h1
          · exact hsnot (Or.inl h2.symm)
          · exact hsnot (Or.inr h3.symm)
        · push Not at hedge
          refine Set.mem_iUnion.mpr ⟨⟨hexDiamondTriKeyEquiv (Sum.inr (Sum.inr t)),
            ⟨Sum.inr (Sum.inr t), htM, rfl⟩⟩, ?_⟩
          simp only [Equiv.symm_apply_apply, hexDiamondTriPatch]
          refine ⟨Set.mem_iUnion₂.mpr ⟨t, rfl, hpt⟩, fun hbd => ?_⟩
          rcases Set.mem_iUnion₂.mp hbd with ⟨e', ⟨⟨s, rfl, hes⟩, _⟩, hpe'⟩
          exact hedge e' hes hpe'
    · intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩; rcases i.2 with ⟨k, hk, hkeq⟩
      rw [← hkeq, Equiv.symm_apply_apply] at hi
      exact geomInt_mono (hexDiamondTriPatch_subset hk) hi

/-- **Proposition F (`proposition_F`)**: Every regular flow on `M ⊆ H₀` is a collective affine
flow. -/
theorem proposition_F {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    IsCollectiveAffineFlow Ψ := by
  let V := hexDiamondTriCover M
  have hex : ∀ i : V.I, ∃ C : TangentCone, affineFlow C (V.S i) = Ψ.restrict (V.S i) := by
    intro i
    have hk : isHexDiamondTriKey M (hexDiamondTriKeyEquiv.symm i.1) := by
      rcases i.2 with ⟨k, hk, hkeq⟩; rwa [← hkeq, Equiv.symm_apply_apply]
    have hreg_i : (Ψ.restrict (hexDiamondTriPatch (hexDiamondTriKeyEquiv.symm i.1))).IsRegular :=
      Flow.restrict_isRegular (V.subset i) hreg
    change ∃ C : TangentCone,
      (flowOfCone C).restrict (hexDiamondTriPatch (hexDiamondTriKeyEquiv.symm i.1)) =
        Ψ.restrict (hexDiamondTriPatch (hexDiamondTriKeyEquiv.symm i.1))
    generalize hexDiamondTriKeyEquiv.symm i.1 = k at hk hreg_i ⊢
    rcases k with v | ⟨t₁, t₂⟩ | t
    · exact exists_cone_of_regular_on_hexAround v _ hreg_i
    · exact exists_cone_of_regular_on_diamond hk.2.2 _ hreg_i
    · exact exists_cone_of_regular_on_singleton t _ hreg_i
  let A : V.I → TangentCone := fun i => (hex i).choose
  have hA : ∀ i : V.I, affineFlow (A i) (V.S i) = Ψ.restrict (V.S i) := fun i => (hex i).choose_spec
  refine ⟨V, A, fun i j => ?_, collectiveFlow_unique V _ fun i => (hA i).symm⟩
  dsimp only
  rw [hA i, hA j, Flow.restrict_restrict Ψ Set.inter_subset_left,
    Flow.restrict_restrict Ψ Set.inter_subset_right]

/-! ### Canonical Section, Vector Field of a Regular Flow, and Proposition G -/

private lemma coordSum_eq (v : ℤ × ℤ × ℤ) : coordSum v = v.1 + v.2.1 + v.2.2 := rfl

lemma existsUnique_tangentSpace_of_edge {t : FlatTriangle} {e : FlatEdge} (he : e ∈ t.edges) :
    ∃! s : TangentSpace t, s.normalEdge = e := by
  have hex : ∃ s : TangentSpace t, s.normalEdge = e := by
    rcases t with ⟨tx, ty, (_ | _)⟩
    · rw [FlatTriangle.edges_down] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [⟨Quotient.mk _ ⟨⟨(tx, ty, 0), .obc⟩, by simp [FlatTriangle.proj_obc]⟩, rfl⟩,
        ⟨Quotient.mk _ ⟨⟨(tx + 1, ty + 1, 0), .ode⟩, by simp [FlatTriangle.proj_ode]⟩, rfl⟩,
        ⟨Quotient.mk _ ⟨⟨(tx, ty + 1, 0), .ofa⟩, by simp [FlatTriangle.proj_ofa]⟩, rfl⟩]
    · rw [FlatTriangle.edges_up] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [⟨Quotient.mk _ ⟨⟨(tx + 1, ty, 0), .ocd⟩, by simp [FlatTriangle.proj_ocd]⟩, rfl⟩,
        ⟨Quotient.mk _ ⟨⟨(tx + 1, ty + 1, 0), .oef⟩, by simp [FlatTriangle.proj_oef]⟩, rfl⟩,
        ⟨Quotient.mk _ ⟨⟨(tx, ty, 0), .oab⟩, by simp [FlatTriangle.proj_oab]⟩, rfl⟩]
  rcases hex with ⟨s, hs⟩
  exact ⟨s, hs, fun s' hs' => tangentSpace_eq_of_normalEdge (hs'.trans hs.symm)⟩

/-- Canonical section $\sigma_\Psi \in \Gamma(M)$ of a regular flow $\Psi$. -/
noncomputable def sectionOfRegularFlow {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    Section M := fun t =>
  (existsUnique_tangentSpace_of_edge (hreg t.1 t.2).choose_spec.1.1).choose

lemma sectionOfRegularFlow_normalEdge_mem {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular)
    {t : FlatTriangle} (ht : t ∈ M) :
    (sectionOfRegularFlow Ψ hreg ⟨t, ht⟩).normalEdge ∈ Ψ.normalEdges := by
  have hspec := (existsUnique_tangentSpace_of_edge (hreg t ht).choose_spec.1.1).choose_spec.1
  change (existsUnique_tangentSpace_of_edge (hreg t ht).choose_spec.1.1).choose.normalEdge ∈ _
  rw [hspec]; exact (hreg t ht).choose_spec.1.2

lemma sectionOfRegularFlow_eq_of_normalEdge {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular)
    {t : FlatTriangle} (ht : t ∈ M) {s : TangentSpace t}
    (hs : s.normalEdge ∈ Ψ.normalEdges) : sectionOfRegularFlow Ψ hreg ⟨t, ht⟩ = s :=
  tangentSpace_eq_of_normalEdge ((hreg t ht).unique
    ⟨(sectionOfRegularFlow Ψ hreg ⟨t, ht⟩).normalEdge_mem_edges,
      sectionOfRegularFlow_normalEdge_mem Ψ hreg ht⟩ ⟨s.normalEdge_mem_edges, hs⟩)

lemma sectionOfRegularFlow_eq_sectionOfCone {M S : Submesh} (hSM : S ⊆ M)
    (Ψ : Flow M) (hreg : Ψ.IsRegular) {C : TangentCone} (hC : Ψ.restrict S = affineFlow C S)
    {t : FlatTriangle} (ht : t ∈ S) :
    sectionOfRegularFlow Ψ hreg ⟨t, hSM ht⟩ = sectionOfCone C ⟨t, Set.mem_univ t⟩ := by
  refine sectionOfRegularFlow_eq_of_normalEdge Ψ hreg (hSM ht) ?_
  have hnorm : (sectionOfCone C ⟨t, Set.mem_univ t⟩).normalEdge ∈ (flowOfCone C).normalEdges :=
    (mem_flowOfVecField_normalEdges_iff (vecFieldOfCone C) (vecFieldOfCone_isConsistent C)
      (Set.mem_univ t) (sectionOfCone C ⟨t, Set.mem_univ t⟩).normalEdge_mem_edges).mpr
      ((isNormalEdgeOf_betaOfSection_iff (sectionOfCone C)
        (sectionOfCone_isEdgeContinuous C) (Set.mem_univ t)).mpr rfl)
  have hmemS : (sectionOfCone C ⟨t, Set.mem_univ t⟩).normalEdge ∈ (affineFlow C S).normalEdges :=
    ⟨hnorm, ⟨t, ht, (sectionOfCone C ⟨t, Set.mem_univ t⟩).normalEdge_mem_edges⟩⟩
  rw [← hC] at hmemS; exact hmemS.1

/-- The canonical section of any regular flow is edge-continuous. -/
lemma sectionOfRegularFlow_isEdgeContinuous {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    IsEdgeContinuous (sectionOfRegularFlow Ψ hreg) := by
  intro t₁ t₂ ht₁ ht₂ u v hu₁ hv₁ hu₂ hv₂ huv
  by_cases h12 : t₁ = t₂
  · subst h12; rfl
  · have hadj : dualGraph.Adj t₁ t₂ :=
      ⟨h12, mkFlatEdge huv, (FlatTriangle.mem_edges_mk_iff huv).mpr ⟨hu₁, hv₁⟩,
        (FlatTriangle.mem_edges_mk_iff huv).mpr ⟨hu₂, hv₂⟩⟩
    have hsub : ({t₁, t₂} : Submesh) ⊆ M := by rintro s (rfl | rfl); exacts [ht₁, ht₂]
    rcases exists_cone_of_regular_on_diamond hadj (Ψ.restrict {t₁, t₂})
      (Flow.restrict_isRegular hsub hreg) with ⟨C, hC⟩
    rw [sectionOfRegularFlow_eq_sectionOfCone hsub Ψ hreg hC.symm (Or.inl rfl),
      sectionOfRegularFlow_eq_sectionOfCone hsub Ψ hreg hC.symm (Or.inr rfl)]
    exact sectionOfCone_isEdgeContinuous C t₁ t₂ (Set.mem_univ t₁) (Set.mem_univ t₂)
      u v hu₁ hv₁ hu₂ hv₂ huv

/-- The canonical vector field $\beta_\Psi \in C^1(M)$ associated with a regular flow $\Psi$. -/
noncomputable def vecFieldOfRegularFlow {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    Cochain1 M :=
  betaOfSection (sectionOfRegularFlow Ψ hreg) (sectionOfRegularFlow_isEdgeContinuous Ψ hreg)

lemma vecFieldOfRegularFlow_isConsistent {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    IsConsistentVecField (vecFieldOfRegularFlow Ψ hreg) :=
  isConsistentVecField_betaOfSection (sectionOfRegularFlow Ψ hreg)
    (sectionOfRegularFlow_isEdgeContinuous Ψ hreg)

lemma vecFieldOfRegularFlow_isClosed {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    IsClosed (vecFieldOfRegularFlow Ψ hreg) :=
  betaOfSection_isClosed (sectionOfRegularFlow Ψ hreg)
    (sectionOfRegularFlow_isEdgeContinuous Ψ hreg)

lemma flowOfVecField_vecFieldOfRegularFlow {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    flowOfVecField (vecFieldOfRegularFlow Ψ hreg)
      (vecFieldOfRegularFlow_isConsistent Ψ hreg) = Ψ := by
  refine Flow.ext <| Set.ext fun e => ⟨fun ⟨t, ht, hnorm⟩ => ?_, fun he => ?_⟩
  · rw [vecFieldOfRegularFlow, isNormalEdgeOf_betaOfSection_iff] at hnorm
    exact hnorm ▸ sectionOfRegularFlow_normalEdge_mem Ψ hreg ht
  · rcases mem_edgeSet_iff.mp (Ψ.normalEdges_subset he) with ⟨t, ht, hte⟩
    exact ⟨t, ht, (isNormalEdgeOf_betaOfSection_iff _ _ ht).mpr ((hreg t ht).unique ⟨hte, he⟩
      ⟨(sectionOfRegularFlow Ψ hreg ⟨t, ht⟩).normalEdge_mem_edges,
        sectionOfRegularFlow_normalEdge_mem Ψ hreg ht⟩)⟩

lemma vecFieldOfRegularFlow_affineFlow (C : TangentCone) (M : Submesh) :
    vecFieldOfRegularFlow (affineFlow C M) (affineFlow_isRegular C M) =
      Cochain1.restrict (Set.subset_univ M) (vecFieldOfCone C) := by
  refine Cochain1.ext_eval fun e => ?_
  rcases mem_edgeSet_iff.mp e.mem with ⟨t, ht, hte⟩
  have htU : t ∈ fullMesh := Set.mem_univ t
  let eU : OrientedEdge fullMesh := ⟨e.u, e.v, e.isEdge, ⟨t, htU, hte⟩⟩
  have hre : (Cochain1.restrict (Set.subset_univ M) (vecFieldOfCone C)).eval e =
      (vecFieldOfCone C).eval eU :=
    Cochain1.restrict_eval (M := fullMesh) (Set.subset_univ M) (vecFieldOfCone C) e
  rw [hre, vecFieldOfCone_eval C eU, vecFieldOfRegularFlow, betaOfSection_eval _ _ e ht hte,
    sectionOfRegularFlow_eq_sectionOfCone Set.Subset.rfl (affineFlow C M)
      (affineFlow_isRegular C M) (affineFlow_restrict Set.Subset.rfl C) ht]
  change coordSum (edgeVec (Quotient.mk (slantSetoid t) (slantOfCone C t)) _ _) = _
  rw [edgeVec_mk, liftVertexOfSlant_slantOfCone, liftVertexOfSlant_slantOfCone]
  simp only [coordSum_eq, eU]; omega

lemma vecFieldOfRegularFlow_restrict {M S : Submesh} (hSM : S ⊆ M) (Ψ : Flow M)
    (hreg : Ψ.IsRegular) :
    Cochain1.restrict hSM (vecFieldOfRegularFlow Ψ hreg) =
      vecFieldOfRegularFlow (Ψ.restrict S) (Flow.restrict_isRegular hSM hreg) := by
  refine Cochain1.ext_eval fun e => ?_
  rcases mem_edgeSet_iff.mp e.mem with ⟨t, ht, hte⟩
  rw [Cochain1.restrict_eval, vecFieldOfRegularFlow, vecFieldOfRegularFlow,
    betaOfSection_eval _ _ ⟨e.u, e.v, e.isEdge, _⟩ (hSM ht) hte, betaOfSection_eval _ _ e ht hte,
    sectionOfRegularFlow_eq_of_normalEdge Ψ hreg (hSM ht)
      (sectionOfRegularFlow_normalEdge_mem (Ψ.restrict S)
        (Flow.restrict_isRegular hSM hreg) ht).1]

lemma coordSum_edgeVec_mod_three {t : FlatTriangle} (s : TangentSpace t) {u v : FlatVertex}
    (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) :
    coordSum (edgeVec s hu hv) ≡ (v.x + v.y) - (u.x + u.y) [ZMOD 3] := by
  refine Quotient.inductionOn s fun x => ?_
  have hPu := projFlatVertex_liftVertexOfSlant x hu
  have hQv := projFlatVertex_liftVertexOfSlant x hv
  simp only [projFlatVertex_def, FlatVertex.ext_iff] at hPu hQv
  exact Int.modEq_iff_dvd.mpr
    ⟨(liftVertexOfSlant x u hu).2.2 - (liftVertexOfSlant x v hv).2.2,
      by simp only [edgeVec_mk, coordSum_eq]; omega⟩

/-- Congruence modulo $3$ for the canonical vector field of any regular flow:
$\beta_\Psi(uv) \equiv (v_x + v_y) - (u_x + u_y) \pmod 3$. -/
lemma vecFieldOfRegularFlow_mod_three {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular)
    (e : OrientedEdge M) :
    (vecFieldOfRegularFlow Ψ hreg).eval e ≡ (e.v.x + e.v.y) - (e.u.x + e.u.y) [ZMOD 3] :=
  let ⟨_, ht, hte⟩ := mem_edgeSet_iff.mp e.mem
  betaOfSection_eval _ _ e ht hte ▸ coordSum_edgeVec_mod_three _ _ _

lemma vecFieldOfRegularFlow_absOnEdge_of_mem {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular)
    {t : FlatTriangle} (ht : t ∈ M) {e : FlatEdge} (he : e ∈ t.edges)
    (hnorm : e ∈ Ψ.normalEdges) :
    (vecFieldOfRegularFlow Ψ hreg).absOnEdge e (mem_edgeSet_iff.mpr ⟨t, ht, he⟩) = 2 := by
  rw [vecFieldOfRegularFlow, betaOfSection_absOnEdge _ _ ht he]
  simp [(hreg t ht).unique ⟨he, hnorm⟩
    ⟨(sectionOfRegularFlow Ψ hreg ⟨t, ht⟩).normalEdge_mem_edges,
      sectionOfRegularFlow_normalEdge_mem Ψ hreg ht⟩]

lemma vecFieldOfRegularFlow_absOnEdge_of_notMem {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular)
    {t : FlatTriangle} (ht : t ∈ M) {e : FlatEdge} (he : e ∈ t.edges)
    (hnorm : e ∉ Ψ.normalEdges) :
    (vecFieldOfRegularFlow Ψ hreg).absOnEdge e (mem_edgeSet_iff.mpr ⟨t, ht, he⟩) = 1 := by
  rw [vecFieldOfRegularFlow, betaOfSection_absOnEdge _ _ ht he]
  simp [show e ≠ (sectionOfRegularFlow Ψ hreg ⟨t, ht⟩).normalEdge from fun h =>
    hnorm (h ▸ sectionOfRegularFlow_normalEdge_mem Ψ hreg ht)]

/-- **Proposition G (`pro_G`)**: Every regular flow $\Psi \in \mathrm{FLOW}(M)$ is induced by a
closed consistent vector field $\beta \in C^1(M)$, with $[\beta] = 0 \in H^1(M)$ if $\Psi$ is
affine. -/
theorem proposition_G {M : Submesh} (Ψ : Flow M) (hreg : Ψ.IsRegular) :
    ∃ (β : Cochain1 M) (hcons : IsConsistentVecField β) (hclosed : IsClosed β),
      flowOfVecField β hcons = Ψ ∧
      (IsAffineFlow Ψ → cohomologyClass β hclosed = 0) :=
  ⟨vecFieldOfRegularFlow Ψ hreg, vecFieldOfRegularFlow_isConsistent Ψ hreg,
    vecFieldOfRegularFlow_isClosed Ψ hreg, flowOfVecField_vecFieldOfRegularFlow Ψ hreg,
    fun ⟨C, hC⟩ => by
      subst hC
      exact (cohomologyClass_eq_zero_iff _).mpr
        (vecFieldOfRegularFlow_affineFlow C M ▸ vecFieldOfCone_restrict_isExact C M)⟩

/-! ### Claim 3 and Its Disproof (`horizNormalFlow`) -/

/-- **Claim 3 (`claim3`, Section 3.2.7.1)**: Every regular flow on $H_0$ is affine (false:
`not_claim3`). -/
def Claim3_RegularFlowsOnH0AreAffine : Prop :=
  ∀ Ψ : Flow fullMesh, Ψ.IsRegular → IsAffineFlow Ψ

/-- The constant regular flow on $H_0$ whose normal edges are all horizontal mesh edges
`(x, y)–(x + 1, y)`. -/
def horizNormalFlow : Flow fullMesh where
  normalEdges := {e | ∃ x y : ℤ,
    e = mkFlatEdge (u := ⟨x, y⟩) (v := ⟨x + 1, y⟩) (by simp [isMeshEdge_iff])}
  normalEdges_subset := by
    rintro e ⟨x, y, rfl⟩
    exact mem_edgeSet_iff.mpr ⟨⟨x, y, true⟩, Set.mem_univ _, by simp [FlatTriangle.edges_up]⟩

lemma horizNormalFlow_isRegular : horizNormalFlow.IsRegular := by
  rintro ⟨tx, ty, (_ | _)⟩ _
  · refine ⟨mkFlatEdge (u := ⟨tx + 1, ty + 1⟩) (v := ⟨tx, ty + 1⟩) (by simp [isMeshEdge_iff]),
      ⟨by simp [FlatTriangle.edges_down], ⟨tx, ty + 1, FlatEdge.ext Sym2.eq_swap⟩⟩, ?_⟩
    rintro e ⟨he, x, y, rfl⟩
    simp only [FlatTriangle.edges_down, Finset.mem_insert, Finset.mem_singleton,
      FlatEdge.ext_iff, mkFlatEdge_pair, Sym2.eq_iff, FlatVertex.ext_iff] at he ⊢
    rcases he with (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
        (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) <;> omega
  · refine ⟨mkFlatEdge (u := ⟨tx, ty⟩) (v := ⟨tx + 1, ty⟩) (by simp [isMeshEdge_iff]),
      ⟨by simp [FlatTriangle.edges_up], ⟨tx, ty, rfl⟩⟩, ?_⟩
    rintro e ⟨he, x, y, rfl⟩
    simp only [FlatTriangle.edges_up, Finset.mem_insert, Finset.mem_singleton,
      FlatEdge.ext_iff, mkFlatEdge_pair, Sym2.eq_iff, FlatVertex.ext_iff] at he ⊢
    rcases he with (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
        (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) <;> omega

/-- **Disproof of Claim 3**: `horizNormalFlow` is regular on $H_0$ yet not affine, since any
associated tangent cone would have strictly decreasing unbounded heights along the $x$-axis. -/
theorem not_claim3 : ¬ Claim3_RegularFlowsOnH0AreAffine := by
  intro hclaim
  rcases hclaim horizNormalFlow horizNormalFlow_isRegular with ⟨C, hC⟩
  have hstep : ∀ n : ℕ, heightZ C ⟨(n : ℤ) + 1, 0⟩ = heightZ C ⟨(n : ℤ), 0⟩ - 1 := fun n => by
    have hmem : mkFlatEdge (u := ⟨(n : ℤ), 0⟩) (v := ⟨(n : ℤ) + 1, 0⟩)
        (by simp [isMeshEdge_iff]) ∈ horizNormalFlow.normalEdges := ⟨n, 0, rfl⟩
    rw [hC] at hmem
    have habs := (mem_flowOfCone_normalEdges_iff_heightZ C (u := ⟨(n : ℤ), 0⟩)
      (v := ⟨(n : ℤ) + 1, 0⟩) (by simp [isMeshEdge_iff])).mp hmem.1
    dsimp only at habs; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at habs; omega
  have hlin : ∀ n : ℕ, heightZ C ⟨(n : ℤ), 0⟩ = heightZ C ⟨0, 0⟩ - n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => have hk := hstep k; push_cast at hk ⊢; omega
  rcases heightZ_bddBelow C with ⟨B, hB⟩
  let n : ℕ := (heightZ C ⟨0, 0⟩ - B).toNat + 1
  have hBn := hB ⟨(n : ℤ), 0⟩; rw [hlin n] at hBn; omega

/-! ### Cone Complex $\prod^\ast \mathrm{CONE}(\bigcap^\ast S_i)$ and Lemma H (Section 3.2.7.2) -/

/-- The product $\prod_{i \in I} \mathrm{CONE}(S_i)$ of locally restricted tangent cones. -/
abbrev ConeProd {M : Submesh} (V : OpenCovering M) : Type :=
  ∀ i : V.I, RestrictedCone (V.S i)

/-- The codomain $\prod\prod_{i < j} \mathrm{Map}(|S_i \cap S_j|, \mathbb{R}^3)$ of $\delta^0$. -/
def ConePairFun {M : Submesh} (V : OpenCovering M) : Type :=
  ∀ i j : V.I, i.1 < j.1 → geomRegion (V.S i ∩ V.S j) → Space3

instance instZeroConePairFun {M : Submesh} (V : OpenCovering M) : Zero (ConePairFun V) :=
  ⟨fun _ _ _ _ => 0⟩

lemma ConePairFun.ext {M : Submesh} {V : OpenCovering M} {f g : ConePairFun V}
    (h : ∀ i j hij x, f i j hij x = g i j hij x) : f = g :=
  funext fun i => funext fun j => funext fun hij => funext fun x => h i j hij x

@[simp]
lemma ConePairFun.zero_apply {M : Submesh} {V : OpenCovering M} (i j : V.I) (hij : i.1 < j.1)
    (x : geomRegion (V.S i ∩ V.S j)) : (0 : ConePairFun V) i j hij x = 0 := rfl

/-- The restriction map $\iota : \mathrm{CONE}(M) \to \prod_{i \in I} \mathrm{CONE}(S_i)$. -/
noncomputable def coneIota {M : Submesh} (V : OpenCovering M) (c : RestrictedCone M) :
    ConeProd V :=
  fun i => c.restrict (V.subset i)

/-- The coboundary map $\delta^0 : \prod_{i \in I} \mathrm{CONE}(S_i) \to
\prod\prod_{i < j} \mathrm{Map}(|S_i \cap S_j|, \mathbb{R}^3)$. -/
noncomputable def coneDelta0 {M : Submesh} (V : OpenCovering M) (p : ConeProd V) :
    ConePairFun V :=
  fun i j _ x =>
    (p i).1 ⟨x.1, geomRegion_mono Set.inter_subset_left x.2⟩ -
      (p j).1 ⟨x.1, geomRegion_mono Set.inter_subset_right x.2⟩

private lemma surfaceMap_eq (C : TangentCone) (p : Space3) :
    surfaceMap C p = p + vec3 (surfaceShift C p) (surfaceShift C p) (surfaceShift C p) := rfl

/-- The difference of two surface maps at `p` lies along `(1, 1, 1)` with scalar coefficient
`surfaceShift C₁ p - surfaceShift C₂ p`. -/
lemma surfaceMap_sub_eq_diag (C₁ C₂ : TangentCone) (p : Space3) :
    surfaceMap C₁ p - surfaceMap C₂ p =
      vec3 (surfaceShift C₁ p - surfaceShift C₂ p)
        (surfaceShift C₁ p - surfaceShift C₂ p)
        (surfaceShift C₁ p - surfaceShift C₂ p) := by
  apply space3_ext <;>
    simp only [surfaceMap_eq, PiLp.sub_apply, PiLp.add_apply, vec3_zero, vec3_one, vec3_two] <;>
    ring

/-- Remark (Section 3.2.7.2): $\delta^0 \circ \iota = 0$. -/
lemma coneDelta0_comp_iota {M : Submesh} (V : OpenCovering M) (c : RestrictedCone M) :
    coneDelta0 V (coneIota V c) = 0 :=
  ConePairFun.ext fun i j _ x => by simp [coneDelta0, coneIota, RestrictedCone.restrict]

/-- A local family $p \in \prod_{i \in I} \mathrm{CONE}(S_i)$ is exact if $p = \iota(c)$ for some
$c \in \mathrm{CONE}(M)$. -/
def IsExactConeProd {M : Submesh} (V : OpenCovering M) (p : ConeProd V) : Prop :=
  ∃ c : RestrictedCone M, p = coneIota V c

/-- A local family $p \in \prod_{i \in I} \mathrm{CONE}(S_i)$ is closed if $\delta^0(p) = 0$. -/
def IsClosedConeProd {M : Submesh} (V : OpenCovering M) (p : ConeProd V) : Prop :=
  coneDelta0 V p = 0

lemma IsExactConeProd.isClosed {M : Submesh} {V : OpenCovering M} {p : ConeProd V}
    (h : IsExactConeProd V p) : IsClosedConeProd V p :=
  let ⟨c, hc⟩ := h; hc ▸ coneDelta0_comp_iota V c

lemma isClosedConeProd_iff_eq_on_inter {M : Submesh} (V : OpenCovering M)
    (A : V.I → TangentCone) :
    IsClosedConeProd V (fun i => restrictCone (A i) (V.S i)) ↔
      ∀ i j : V.I, ∀ v ∈ vertexSet (V.S i ∩ V.S j), heightZ (A i) v = heightZ (A j) v := by
  constructor
  · intro hclosed i j v hv
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hEqOn : Set.EqOn (surfaceMap (A i)) (surfaceMap (A j)) (geomRegion (V.S i ∩ V.S j)) :=
        fun x hx => sub_eq_zero.mp (congrArg (fun f : ConePairFun V => f i j hlt ⟨x, hx⟩) hclosed)
      exact (surfaceMap_eqOn_geomRegion_iff_heightZ_eq (A i) (A j) (V.S i ∩ V.S j)).mp hEqOn v hv
    · have hij : i = j := Subtype.ext heq; subst hij; rfl
    · have hEqOn : Set.EqOn (surfaceMap (A j)) (surfaceMap (A i)) (geomRegion (V.S j ∩ V.S i)) :=
        fun x hx => sub_eq_zero.mp (congrArg (fun f : ConePairFun V => f j i hgt ⟨x, hx⟩) hclosed)
      have hv' : v ∈ vertexSet (V.S j ∩ V.S i) := by rwa [Set.inter_comm]
      exact ((surfaceMap_eqOn_geomRegion_iff_heightZ_eq (A j) (A i)
        (V.S j ∩ V.S i)).mp hEqOn v hv').symm
  · intro hh
    exact ConePairFun.ext fun i j _ x => sub_eq_zero.mpr
      ((surfaceMap_eqOn_geomRegion_iff_heightZ_eq (A i) (A j) (V.S i ∩ V.S j)).mpr (hh i j) x.2)

/-- **Lemma H (forward direction, `lemma_H`)**: Closed local restricted tangent cones induce a
consistent family of local affine flows. -/
lemma lemma_H_forward {M : Submesh} (V : OpenCovering M) (A : V.I → TangentCone)
    (hclosed : IsClosedConeProd V (fun i => restrictCone (A i) (V.S i))) :
    IsConsistentFlowFamily V (fun i => affineFlow (A i) (V.S i)) := fun i j => by
  rw [affineFlow_restrict Set.inter_subset_left, affineFlow_restrict Set.inter_subset_right]
  exact affineFlow_eq_of_restrictCone_eq
    ((restrictCone_eq_iff_heightZ (A i) (A j) (V.S i ∩ V.S j)).mpr
      ((isClosedConeProd_iff_eq_on_inter V A).mp hclosed i j))

/-- **Lemma H (converse fails, `lemma_H`)**: Consistency of local affine flows does not imply
closedness of the underlying restricted tangent cones. -/
lemma lemma_H_converse_false :
    ∃ (M : Submesh) (V : OpenCovering M) (A : V.I → TangentCone),
      IsConsistentFlowFamily V (fun i => affineFlow (A i) (V.S i)) ∧
        ¬ IsClosedConeProd V (fun i => restrictCone (A i) (V.S i)) := by
  let M : Submesh := (hexAround ⟨0, 0⟩ : Submesh)
  let V : OpenCovering M :=
    { I := ({0, 1} : Set ℤ), S := fun _ => M, subset := fun _ => Set.Subset.rfl
      holeFree := fun _ => isHoleFree_hexAround ⟨0, 0⟩
      cover_int := Set.Subset.antisymm
        (fun p hp => Set.mem_iUnion.mpr ⟨⟨0, Or.inl rfl⟩, hp⟩)
        (fun p hp => let ⟨_, hi⟩ := Set.mem_iUnion.mp hp; hi) }
  let C₀ : TangentCone := ⟨{(0, 0, 0)}, Finset.singleton_nonempty _⟩
  let A : V.I → TangentCone := fun i => if i.1 = 0 then C₀ else C₀.shift 1
  have hflow : ∀ i : V.I, affineFlow (A i) (V.S i) = affineFlow C₀ M := fun i => by
    dsimp only [V, A]; split_ifs
    · rfl
    · exact affineFlow_shift 1 C₀ M
  refine ⟨M, V, A, fun i j => by dsimp only; rw [hflow i, hflow j], fun hclosed => ?_⟩
  have hv : (⟨0, 0⟩ : FlatVertex) ∈ vertexSet (V.S ⟨0, Or.inl rfl⟩ ∩ V.S ⟨1, Or.inr rfl⟩) :=
    ⟨⟨0, 0, true⟩, ⟨by simp [V, M, hexAround_def], by simp [V, M, hexAround_def]⟩,
      by simp [FlatTriangle.mem_vertexSet_iff]⟩
  have hh := (isClosedConeProd_iff_eq_on_inter V A).mp hclosed
    ⟨0, Or.inl rfl⟩ ⟨1, Or.inr rfl⟩ ⟨0, 0⟩ hv
  simp only [A, ↓reduceIte, one_ne_zero, heightZ_shift] at hh; omega

/-- Remark (Section 3.2.7.2): For any affine flow $\Psi$ and open covering `V`, local tangent
cones realizing $\Psi$ can be chosen to be closed in the cone complex. -/
lemma exists_closed_coneProd_of_isAffine {M : Submesh} (V : OpenCovering M) {Ψ : Flow M}
    (haff : IsAffineFlow Ψ) :
    ∃ A : V.I → TangentCone,
      IsClosedConeProd V (fun i => restrictCone (A i) (V.S i)) ∧
        (∀ i, Ψ.restrict (V.S i) = affineFlow (A i) (V.S i)) :=
  let ⟨C, hC⟩ := haff
  ⟨fun _ => C, coneDelta0_comp_iota V (restrictCone C M),
    fun i => hC ▸ affineFlow_restrict (V.subset i) C⟩

end Papers.arxiv_2608_29086
