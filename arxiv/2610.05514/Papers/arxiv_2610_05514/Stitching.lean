module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy M. Dover, "Nests and nest
   accessories", arXiv:2610.05514, https://arxiv.org/abs/2610.05514. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05514.NestsAndComplexes

/-!
# Section 7: Orbit Stitching and Cover-Count Vectors

Formalization of the orbit-stitching criterion and cover-count vector identities for an
automorphism subgroup $H_2 \le \mathrm{Aut}(M(q))$ (applying uniformly to both the linear-flock
and $\{0, \infty\}$-bundle constructions) from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main definitions and results

* `Papers.arxiv_2610_05514.circleOrbit`, `Papers.arxiv_2610_05514.pointOrbit`: orbits of a
  circle $C$ and of a point $z$ under a subgroup $H_2 \le \mathrm{Aut}(M(q))$.
* `Papers.arxiv_2610_05514.coverCountAt`, `Papers.arxiv_2610_05514.coverCount`: the entry
  $c_h(C)$ of the cover-count vector $\overline{C} = (c_h)_{h \in \mathcal{H}}$, counting the
  circles in $C^{H_2}$ that contain a representative point of the $H_2$-orbit $h$, with
  `coverCountAt_eq_of_mem_pointOrbit` proving independence of the representative $z \in h$.
* `Papers.arxiv_2610_05514.isNest_biUnion_circleOrbit_of_sum_mem`: **Section 7 stitching
  theorem**: if $N$ consists of representatives of pairwise disjoint $H_2$-orbits and
  $\sum_{C \in N} c_h(C) \in \{0, 2\}$ for every point orbit $h$, then
  $\bigcup_{C \in N} C^{H_2}$ is a nest in $M(q)$.
* `Papers.arxiv_2610_05514.coverCount_of_invariant` and
  `Papers.arxiv_2610_05514.coverCount_of_regular_orbit`: for an $H_2$-invariant circle $D$,
  $c_h(D) = 1$ if $h \subseteq D$ and $0$ otherwise; for a circle $C$ and point orbit $h = z^{H_2}$
  on which $H_2$ acts regularly ($|C^{H_2}| = |H_2|$), $c_h(C) = |C \cap h|$.
-/

@[expose] public section

open scoped OnePoint

namespace Papers.arxiv_2610_05514

section OrbitStitching

variable {K : Type*} [Field K]

/-- The orbit $C^{H_2}$ of a circle $C$ under a subgroup $H_2 \le \mathrm{Aut}(M(q))$. -/
def circleOrbit (σ : K ≃+* K) (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) : Set (CircleGeometry.MiquelianCircle σ) :=
  { D | ∃ g ∈ H₂, g.1.circleEquiv C = D }

/-- The orbit $z^{H_2}$ of a point $z \in M(q)$ under a subgroup $H_2 \le \mathrm{Aut}(M(q))$. -/
def pointOrbit (σ : K ≃+* K) (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (z : OnePoint K) : Set (OnePoint K) :=
  { w | ∃ g ∈ H₂, g.1.pointEquiv z = w }

@[simp] lemma mem_circleOrbit_iff (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C D : CircleGeometry.MiquelianCircle σ) :
    D ∈ circleOrbit σ H₂ C ↔ ∃ g ∈ H₂, g.1.circleEquiv C = D :=
  Iff.rfl

@[simp] lemma mem_pointOrbit_iff (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (z w : OnePoint K) :
    w ∈ pointOrbit σ H₂ z ↔ ∃ g ∈ H₂, g.1.pointEquiv z = w :=
  Iff.rfl

lemma mem_pointOrbit_self (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup) (z : OnePoint K) :
    z ∈ pointOrbit σ H₂ z :=
  ⟨1, H₂.one_mem, rfl⟩

/-- Number of circles in the orbit $C^{H_2}$ that contain a given point $z \in M(q)$. -/
noncomputable def coverCountAt (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) (z : OnePoint K) : ℕ :=
  { D ∈ circleOrbit σ H₂ C | z ∈ D.1 }.ncard

private lemma mem_circleEquiv_iff {σ : K ≃+* K}
    (g : (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) (z : OnePoint K) :
    z ∈ (g.1.circleEquiv C).1 ↔ g.1.pointEquiv.symm z ∈ C.1 := by
  have h := g.2.1 (g.1.pointEquiv.symm z) C
  rw [g.1.pointEquiv.apply_symm_apply] at h
  exact h

/-- **Section 7 well-definedness**: for any $w \in z^{H_2}$, the number of circles in $C^{H_2}$
containing $w$ equals the number of circles in $C^{H_2}$ containing $z$. -/
theorem coverCountAt_eq_of_mem_pointOrbit (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) {z w : OnePoint K}
    (hw : w ∈ pointOrbit σ H₂ z) :
    coverCountAt σ H₂ C w = coverCountAt σ H₂ C z := by
  obtain ⟨g, hg, rfl⟩ := hw
  have himg : { D ∈ circleOrbit σ H₂ C | g.1.pointEquiv z ∈ D.1 } =
      g.1.circleEquiv '' { D ∈ circleOrbit σ H₂ C | z ∈ D.1 } := by
    ext D
    simp only [Set.mem_ofPred_eq, mem_circleOrbit_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨g₁, hg₁, rfl⟩, hzD⟩
      refine ⟨(g⁻¹ * g₁).1.circleEquiv C,
        ⟨⟨g⁻¹ * g₁, H₂.mul_mem (H₂.inv_mem hg) hg₁, rfl⟩, ?_⟩, ?_⟩
      · exact (mem_circleEquiv_iff g⁻¹ (g₁.1.circleEquiv C) z).mpr hzD
      · change g.1.circleEquiv (g.1.circleEquiv.symm (g₁.1.circleEquiv C)) = g₁.1.circleEquiv C
        exact g.1.circleEquiv.apply_symm_apply _
    · rintro ⟨_, ⟨⟨g₁, hg₁, rfl⟩, hzD⟩, rfl⟩
      refine ⟨⟨g * g₁, H₂.mul_mem hg hg₁, rfl⟩, ?_⟩
      exact (mem_circleEquiv_iff g _ _).mpr (by simpa using hzD)
  rw [coverCountAt, coverCountAt, himg, Set.ncard_image_of_injective _ g.1.circleEquiv.injective]

/-- The entry $c_h(C)$ of the cover-count vector $\overline{C} = (c_h)_{h \in \mathcal{H}}$ for
a point set $h \subseteq M(q)$ (evaluating `coverCountAt` at a representative of $h$ when $h$ is
nonempty, Section 7). -/
noncomputable def coverCount (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) (h : Set (OnePoint K)) : ℕ := by
  classical
  exact if hz : h.Nonempty then coverCountAt σ H₂ C hz.choose else 0

@[simp] theorem coverCount_pointOrbit (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) (z : OnePoint K) :
    coverCount σ H₂ C (pointOrbit σ H₂ z) = { D ∈ circleOrbit σ H₂ C | z ∈ D.1 }.ncard := by
  have hne : (pointOrbit σ H₂ z).Nonempty := ⟨z, mem_pointOrbit_self σ H₂ z⟩
  simp only [coverCount, hne, ↓reduceDIte]
  exact coverCountAt_eq_of_mem_pointOrbit σ H₂ C hne.choose_spec

/-- **Section 7 stitching theorem**: if $N$ is a finite set of circles from pairwise disjoint
$H_2$-orbits such that for every point orbit $h = z^{H_2}$ the sum $\sum_{C \in N} c_h(C)$ is $0$
or $2$, then $\bigcup_{C \in N} C^{H_2}$ is a nest in $M(q)$. -/
theorem isNest_biUnion_circleOrbit_of_sum_mem [Finite K] (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (N : Finset (CircleGeometry.MiquelianCircle σ))
    (hdisj : (N : Set (CircleGeometry.MiquelianCircle σ)).Pairwise fun C₁ C₂ ↦
      Disjoint (circleOrbit σ H₂ C₁) (circleOrbit σ H₂ C₂))
    (hsum : ∀ z : OnePoint K,
      (∑ C ∈ N, coverCount σ H₂ C (pointOrbit σ H₂ z)) = 0 ∨
      (∑ C ∈ N, coverCount σ H₂ C (pointOrbit σ H₂ z)) = 2) :
    IsNest σ (⋃ C ∈ (N : Set (CircleGeometry.MiquelianCircle σ)), circleOrbit σ H₂ C) := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  have _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  intro z
  let S_z : Set (CircleGeometry.MiquelianCircle σ) :=
    { D ∈ ⋃ C ∈ (N : Set (CircleGeometry.MiquelianCircle σ)), circleOrbit σ H₂ C | z ∈ D.1 }
  let piece : CircleGeometry.MiquelianCircle σ → Finset (CircleGeometry.MiquelianCircle σ) :=
    fun C ↦ { D ∈ circleOrbit σ H₂ C | z ∈ D.1 }.toFinset
  have hS_eq : S_z = ((N.biUnion piece : Finset (CircleGeometry.MiquelianCircle σ)) : Set _) := by
    ext D
    simp only [S_z, piece, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_biUnion, Set.mem_toFinset]
    constructor
    · rintro ⟨⟨C, hCN, hDC⟩, hzD⟩
      exact ⟨C, hCN, hDC, hzD⟩
    · rintro ⟨C, hCN, hDC, hzD⟩
      exact ⟨⟨C, hCN, hDC⟩, hzD⟩
  have hpair_disj : (N : Set (CircleGeometry.MiquelianCircle σ)).PairwiseDisjoint piece := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint (piece C₁) (piece C₂)
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    simp only [piece, Set.mem_toFinset, Set.mem_ofPred_eq] at hD₁ hD₂
    exact Set.disjoint_left.mp (hdisj hC₁ hC₂ hne) hD₁.1 hD₂.1
  have hcard_eq : S_z.ncard = ∑ C ∈ N, coverCount σ H₂ C (pointOrbit σ H₂ z) := by
    rw [hS_eq, Set.ncard_coe_finset, Finset.card_biUnion hpair_disj]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Set.ncard_coe_finset, coverCount_pointOrbit]
    simp [piece]
  rw [hcard_eq]
  exact hsum z

/-- **Section 7 cover count for $H_2$-invariant circles**: if $D$ is fixed by every element of
$H_2$, then $c_h(D) = 1$ if $h \subseteq D$ and $0$ otherwise. -/
theorem coverCount_of_invariant (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    {D : CircleGeometry.MiquelianCircle σ}
    (hinv : ∀ g ∈ H₂, g.1.circleEquiv D = D) (z : OnePoint K) :
    coverCount σ H₂ D (pointOrbit σ H₂ z) =
      @ite ℕ (pointOrbit σ H₂ z ⊆ D.1) (Classical.propDecidable _) 1 0 := by
  classical
  have horb : circleOrbit σ H₂ D = {D} := by
    ext E
    simp only [mem_circleOrbit_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨g, hg, hE⟩ ↦ hE ▸ hinv g hg, fun hE ↦ ⟨1, H₂.one_mem, hE.symm⟩⟩
  have hsub_iff : pointOrbit σ H₂ z ⊆ D.1 ↔ z ∈ D.1 := by
    refine ⟨fun hsub ↦ hsub (mem_pointOrbit_self σ H₂ z), ?_⟩
    rintro hzD _ ⟨g, hg, rfl⟩
    have hD' : (g⁻¹).1.circleEquiv D = D := by
      rw [Subgroup.coe_inv]
      exact g.1.circleEquiv.symm_apply_eq.mpr (hinv g hg).symm
    have hz_in : z ∈ ((g⁻¹).1.circleEquiv D).1 := by rwa [hD']
    exact (mem_circleEquiv_iff g⁻¹ D z).mp hz_in
  rw [coverCount_pointOrbit, horb]
  by_cases hzD : z ∈ D.1
  · split_ifs with hsub
    · have heq : { E ∈ ({D} : Set (CircleGeometry.MiquelianCircle σ)) | z ∈ E.1 } = {D} := by
        ext E; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hzD⟩⟩
      rw [heq, Set.ncard_singleton]
    · exact absurd (hsub_iff.mpr hzD) hsub
  · split_ifs with hsub
    · exact absurd (hsub_iff.mp hsub) hzD
    · have heq : { E ∈ ({D} : Set (CircleGeometry.MiquelianCircle σ)) | z ∈ E.1 } = ∅ := by
        ext E; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; exact hzD
      rw [heq, Set.ncard_empty]

/-- **Section 7 cover count for regular orbits**: if $H_2$ acts regularly on both $C^{H_2}$
(i.e., $|C^{H_2}| = |H_2|$) and $h = z^{H_2}$, then $c_h(C) = |C \cap h|$. -/
theorem coverCount_of_regular_orbit [Finite K] (σ : K ≃+* K)
    (H₂ : Subgroup (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) (z : OnePoint K)
    (hregC : ∀ g ∈ H₂, g.1.circleEquiv C = C → g = 1)
    (hregZ : ∀ g ∈ H₂, g.1.pointEquiv z = z → g = 1) :
    coverCount σ H₂ C (pointOrbit σ H₂ z) = (C.1 ∩ pointOrbit σ H₂ z).ncard := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  rw [coverCount_pointOrbit]
  let f : (C.1 ∩ pointOrbit σ H₂ z : Set (OnePoint K)) →
      { D ∈ circleOrbit σ H₂ C | z ∈ D.1 } :=
    fun w ↦
      let g : (CircleGeometry.miquelianPlane σ).autSubgroup := Classical.choose w.2.2
      have hg_spec := Classical.choose_spec w.2.2
      ⟨(g⁻¹).1.circleEquiv C,
       ⟨g⁻¹, H₂.inv_mem hg_spec.1, rfl⟩,
       by
         have hw' : g.1.pointEquiv z ∈ C.1 := hg_spec.2 ▸ w.2.1
         exact (mem_circleEquiv_iff g⁻¹ C z).mpr hw'⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun w₁ w₂ heq ↦ ?_, fun ⟨D, ⟨g, hg, hD⟩, hzD⟩ ↦ ?_⟩
    · let g₁ := Classical.choose w₁.2.2
      let g₂ := Classical.choose w₂.2.2
      have hg₁ := Classical.choose_spec w₁.2.2
      have hg₂ := Classical.choose_spec w₂.2.2
      have hcirc_eq : (g₁⁻¹).1.circleEquiv C = (g₂⁻¹).1.circleEquiv C :=
        congrArg Subtype.val heq
      have hprod_fix : (g₂ * g₁⁻¹).1.circleEquiv C = C := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        change g₂.1.circleEquiv (g₁.1.circleEquiv.symm C) = C
        have hcirc_eq' : g₁.1.circleEquiv.symm C = g₂.1.circleEquiv.symm C := hcirc_eq
        rw [hcirc_eq']
        exact g₂.1.circleEquiv.apply_symm_apply C
      have hprod_one : g₂ * g₁⁻¹ = 1 :=
        hregC (g₂ * g₁⁻¹) (H₂.mul_mem hg₂.1 (H₂.inv_mem hg₁.1)) hprod_fix
      have hg_eq : g₁ = g₂ := (mul_inv_eq_one.mp hprod_one).symm
      have hw12 : (w₁ : OnePoint K) = (w₂ : OnePoint K) := by
        calc (w₁ : OnePoint K) = g₁.1.pointEquiv z := hg₁.2.symm
          _ = g₂.1.pointEquiv z := by rw [hg_eq]
          _ = (w₂ : OnePoint K) := hg₂.2
      exact Subtype.ext hw12
    · have hz_in_gC : z ∈ (g.1.circleEquiv C).1 := hD ▸ hzD
      have hgz_mem : (g⁻¹).1.pointEquiv z ∈ C.1 ∩ pointOrbit σ H₂ z :=
        ⟨(mem_circleEquiv_iff g C z).mp hz_in_gC, ⟨g⁻¹, H₂.inv_mem hg, rfl⟩⟩
      refine ⟨⟨(g⁻¹).1.pointEquiv z, hgz_mem⟩, Subtype.ext ?_⟩
      let g' := Classical.choose hgz_mem.2
      have hg' := Classical.choose_spec hgz_mem.2
      have hpt_eq : (g * g').1.pointEquiv z = z := by
        rw [Subgroup.coe_mul]
        change g.1.pointEquiv (g'.1.pointEquiv z) = z
        rw [hg'.2, Subgroup.coe_inv]
        exact g.1.pointEquiv.apply_symm_apply z
      have hpt_one : g * g' = 1 :=
        hregZ (g * g') (H₂.mul_mem hg hg'.1) hpt_eq
      have hg'_inv : g'⁻¹ = g := by
        have : g' = g⁻¹ := eq_inv_of_mul_eq_one_right hpt_one
        rw [this, inv_inv]
      change (g'⁻¹).1.circleEquiv C = D
      rw [hg'_inv, hD]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hf_bij)]

end OrbitStitching

end Papers.arxiv_2610_05514
