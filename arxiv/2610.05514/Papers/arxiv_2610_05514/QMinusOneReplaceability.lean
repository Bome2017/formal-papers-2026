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

public import Papers.arxiv_2610_05514.QMinusOneNests

/-!
# Section 6 (Part III): Replaceability and Companion Nests for $(q - 1)$-Nests (Theorems 6.3–6.4)

Formalization of **Theorem 6.3** (`\label{thm:replaceable}`, Bruck replaceability of the
$(q - 1)$-nest $D^H$ whenever $D$ is purely secant to the $\{0, \infty\}$-bundle $B$ and $D^H$
is a $(q - 1)$-nest) and **Theorem 6.4** (existence of a companion disjoint replaceable
$(q - 1)$-nest $\hat{N} = \hat{D}^H$) from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main definitions and results

* `Papers.arxiv_2610_05514.isBruckReplaceableNest_bundleOrbit_11b`: for any $b \in F$ with
  $b(b+1)$ a nonzero square, the $(q - 1)$-nest $C(1, 1, b)^H$ is Bruck replaceable.
* `isBruckReplaceableNest_bundleOrbit`: **Theorem 6.3**, proving that for any circle $D$ purely
  secant to $B$ whose
  $H$-orbit forms a $(q - 1)$-nest, $D^H$ is Bruck replaceable.
* `Papers.arxiv_2610_05514.exists_disjoint_replaceable_companion`: **Theorem 6.4**, proving that
  for any circle $D$ purely secant to $B$ whose $H$-orbit forms a $(q - 1)$-nest $N$, there
  exists a purely secant circle $\hat{D}$ whose $H$-orbit $\hat{N}$ is a Bruck-replaceable
  $(q - 1)$-nest such that every circle in $N$ is disjoint from every circle in $\hat{N}$.
-/

@[expose] public section

open scoped OnePoint MatrixGroups

namespace Papers.arxiv_2610_05514

section ReplaceabilityAndCompanions

variable {K : Type*} [Field K]

private lemma submodule_map_mul_eq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (W : Submodule R M) (f g : M ≃ₗ[R] M) :
    (W.map g.toLinearMap).map f.toLinearMap = W.map (f * g).toLinearMap := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, hfx⟩ ↦ ⟨u, hu, (mul_apply_eq_comp f g u).symm.trans hfx⟩,
    fun ⟨u, hu, hux⟩ ↦ ⟨g u, ⟨u, hu, rfl⟩, (mul_apply_eq_comp f g u).trans hux⟩⟩

private lemma circleEquiv_set_eq {σ : K ≃+* K}
    (g : (CircleGeometry.miquelianPlane σ).autSubgroup)
    (C : CircleGeometry.MiquelianCircle σ) :
    (g.1.circleEquiv C).1 = g.1.pointEquiv '' C.1 := by
  ext z
  simp only [Set.mem_image]
  refine ⟨fun hz ↦ ⟨g.1.pointEquiv.symm z, ?_, g.1.pointEquiv.apply_symm_apply z⟩, ?_⟩
  · have h := g.2.1 (g.1.pointEquiv.symm z) C
    rw [g.1.pointEquiv.apply_symm_apply] at h
    exact h.mp hz
  · rintro ⟨w, hw, rfl⟩
    exact (g.2.1 w C).mpr hw

/-- $F$-linear scaling $(x, y) \mapsto (x, d \cdot y)$ on $K \times K$, lifting the affine
automorphism $z \mapsto d \cdot z$ of $M(q)$. -/
private noncomputable def scaleSecondEquiv (σ : K ≃+* K) (dU : Kˣ) :
    (K × K) ≃ₗ[CircleGeometry.miquelianSubfield σ] (K × K) where
  toFun v := (v.1, dU.1 * v.2)
  invFun v := (v.1, dU⁻¹.1 * v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' u v := by ext <;> simp [mul_add]
  map_smul' r v := by
    ext
    · rfl
    · change dU.1 * ((r : K) * v.2) = (r : K) * (dU.1 * v.2)
      ring

@[simp] private lemma scaleSecondEquiv_apply (σ : K ≃+* K) (dU : Kˣ) (v : K × K) :
    scaleSecondEquiv σ dU v = (v.1, dU.1 * v.2) := rfl

private lemma scaleSecondEquiv_comm_bruckKernelMap (σ : K ≃+* K) (dU ω : Kˣ) (v : K × K) :
    scaleSecondEquiv σ dU (bruckKernelMap σ ω v) =
      bruckKernelMap σ ω (scaleSecondEquiv σ dU v) := by
  ext <;> simp [scaleSecondEquiv_apply, bruckKernelMap_apply, mul_left_comm]

private lemma scaleSecondEquiv_map_jLine (σ : K ≃+* K) (dU : Kˣ) (z : OnePoint K) :
    (jLine σ z).map (scaleSecondEquiv σ dU).toLinearMap =
      jLine σ ((CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)).1.pointEquiv z) := by
  cases z with
  | infty =>
    have hinf : (CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)).1.pointEquiv ∞ = ∞ :=
      CircleGeometry.affPGL_smul_infty dU 0
    rw [hinf]
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_infty_iff,
      scaleSecondEquiv_apply]
    refine ⟨?_, fun hv ↦ ⟨(0, dU⁻¹.1 * v.2), rfl, by ext <;> simp [hv]⟩⟩
    rintro ⟨u, hu, rfl⟩; exact hu
  | coe x =>
    have hcoe : (CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)).1.pointEquiv
        ((x : K) : OnePoint K) = (((dU.1 * x : K) : OnePoint K)) := by
      change CircleGeometry.pglToPermHom K (CircleGeometry.affPGL dU 0) _ = _
      rw [CircleGeometry.affPGL_smul_coe]; simp
    rw [hcoe]
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_coe_iff, scaleSecondEquiv_apply]
    refine ⟨?_, fun hv ↦ ⟨(v.1, x * v.1), rfl, by ext <;> simp [hv, mul_left_comm, mul_comm]⟩⟩
    rintro ⟨u, hu, rfl⟩; rw [hu]; ring

/-- Bruck replaceability is invariant under the affine automorphism $z \mapsto d \cdot z$. -/
theorem isBruckReplaceableNest_of_affPGL_zero {σ : K ≃+* K} (dU : Kˣ)
    {N : Set (CircleGeometry.MiquelianCircle σ)}
    (hN : IsBruckReplaceableNest σ
      ((CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)).1.circleEquiv '' N)) :
    IsBruckReplaceableNest σ N := by
  let γ := CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)
  let γSub : (CircleGeometry.miquelianPlane σ).autSubgroup :=
    ⟨γ, CircleGeometry.pglAut_mem_autSubgroup σ _⟩
  let Φ := scaleSecondEquiv σ dU
  let Φinv := scaleSecondEquiv σ dU⁻¹
  have hΦ_inv : ∀ v : K × K, Φinv (Φ v) = v := fun v ↦ by
    ext <;> simp [Φ, Φinv, scaleSecondEquiv_apply]
  have hinv_Φ : ∀ v : K × K, Φ (Φinv v) = v := fun v ↦ by
    ext <;> simp [Φ, Φinv, scaleSecondEquiv_apply]
  obtain ⟨hNest', ω, hω, L', hL'_opp, hspread'⟩ := hN
  refine ⟨fun z ↦ ?_, ω, hω, fun C ↦ (L' (γ.1.circleEquiv C)).map Φinv.toLinearMap, ?_, ?_⟩
  · have hz' := hNest' (γ.1.pointEquiv z)
    have hset_eq : { E ∈ γ.1.circleEquiv '' N | γ.1.pointEquiv z ∈ E.1 } =
        γ.1.circleEquiv '' { E ∈ N | z ∈ E.1 } := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨E₀, hE₀, rfl⟩, hzE⟩
        have hzE₀ : z ∈ E₀.1 := by
          rw [circleEquiv_set_eq γSub E₀] at hzE
          rcases hzE with ⟨w, hw, hwz⟩
          exact γ.1.pointEquiv.injective hwz ▸ hw
        exact ⟨E₀, ⟨hE₀, hzE₀⟩, rfl⟩
      · rintro ⟨E₀, ⟨hE₀, hzE₀⟩, rfl⟩
        refine ⟨⟨E₀, hE₀, rfl⟩, ?_⟩
        rw [circleEquiv_set_eq γSub E₀]
        exact ⟨z, hzE₀, rfl⟩
    rwa [hset_eq, Set.ncard_image_of_injective _ γ.1.circleEquiv.injective] at hz'
  · intro C hC
    have hopp := hL'_opp (γ.1.circleEquiv C) ⟨C, hC, rfl⟩
    rw [Projectivization.mem_oppositeRegulus_iff] at hopp ⊢
    refine ⟨by rw [Φinv.finrank_map_eq]; exact hopp.1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hdisj
    have hγz_in : γ.1.pointEquiv z ∈ (γ.1.circleEquiv C).1 := by
      rw [circleEquiv_set_eq γSub C]; exact ⟨z, hz, rfl⟩
    apply hopp.2 (jLine σ (γ.1.pointEquiv z)) ⟨γ.1.pointEquiv z, hγz_in, rfl⟩
    rw [Submodule.disjoint_def] at hdisj ⊢
    intro v hvL hvJ
    have hvL' : Φinv v ∈ (L' (γ.1.circleEquiv C)).map Φinv.toLinearMap := ⟨v, hvL, rfl⟩
    have hvJ' : Φinv v ∈ jLine σ z := by
      rw [← scaleSecondEquiv_map_jLine σ dU z] at hvJ
      rcases hvJ with ⟨w, hw, hwv⟩
      have hweq : Φinv v = w := by rw [← hwv]; exact hΦ_inv w
      rwa [hweq]
    have hzero : Φinv v = 0 := hdisj _ hvL' hvJ'
    calc v = Φ (Φinv v) := (hinv_Φ v).symm
      _ = Φ 0 := by rw [hzero]
      _ = 0 := map_zero Φ
  · -- Transport the spread property from `(S \ ⋃_{C' ∈ γ'' N} J'' C') ∪ ⋃_{C' ∈ γ'' N} Orb(L'(C'))`
    -- via `Φinv`.
    have hcomm_pow : ∀ (m : ℕ) (v : K × K),
        Φinv ((bruckKernelMap σ ω ^ m) v) = (bruckKernelMap σ ω ^ m) (Φinv v) := by
      intro m
      induction m with
      | zero => intro v; rfl
      | succ n ih =>
        intro v
        rw [pow_succ', mul_apply_eq_comp, scaleSecondEquiv_comm_bruckKernelMap, ih]
        rfl
    have hmap_jLine_inv : ∀ z : OnePoint K,
        (jLine σ (γ.1.pointEquiv z)).map Φinv.toLinearMap = jLine σ z := by
      intro z
      rw [← scaleSecondEquiv_map_jLine σ dU z]
      ext v
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      refine ⟨?_, fun hv ↦ ⟨Φ v, ⟨v, hv, rfl⟩, hΦ_inv v⟩⟩
      rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hΦ_inv]
    refine ⟨⟨?_, ?_⟩, fun v hv ↦ ?_⟩
    · rintro U (⟨⟨z, rfl⟩, hnot⟩ | hU_orb)
      · have hU' : (jLine σ (γ.1.pointEquiv z)) ∈
            (desarguesianSpread σ \ (⋃ C' ∈ γ.1.circleEquiv '' N, jLine σ '' C'.1)) ∪
              (⋃ C' ∈ γ.1.circleEquiv '' N, bruckHalfRegulus σ ω (L' C')) := by
          left
          refine ⟨⟨γ.1.pointEquiv z, rfl⟩, ?_⟩
          simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          rintro ⟨C', ⟨C, hCN, rfl⟩, w, hw, hw_eq⟩
          apply hnot
          simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          have hwC : γ.1.pointEquiv.symm w ∈ C.1 := by
            rw [circleEquiv_set_eq γSub C] at hw
            rcases hw with ⟨u, hu, huw⟩
            exact γ.1.pointEquiv.symm_apply_eq.mpr huw.symm ▸ hu
          have hw_eq' : γ.1.pointEquiv.symm w = z :=
            γ.1.pointEquiv.symm_apply_eq.mpr (jLine_injective σ hw_eq)
          exact ⟨C, hCN, γ.1.pointEquiv.symm w, hwC, congrArg (jLine σ) hw_eq'⟩
        have hfin : Module.finrank (CircleGeometry.miquelianSubfield σ)
            ((jLine σ (γ.1.pointEquiv z)).map Φinv.toLinearMap) = 2 :=
          (Φinv.finrank_map_eq _).trans (hspread'.1.1 _ hU')
        rwa [hmap_jLine_inv z] at hfin
      · simp only [Set.mem_iUnion, bruckHalfRegulus_def] at hU_orb
        rcases hU_orb with ⟨C, hCN, j, rfl⟩
        have hU' : (L' (γ.1.circleEquiv C)).map ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap) ∈
            (desarguesianSpread σ \ (⋃ C' ∈ γ.1.circleEquiv '' N, jLine σ '' C'.1)) ∪
              (⋃ C' ∈ γ.1.circleEquiv '' N, bruckHalfRegulus σ ω (L' C')) := by
          right
          simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          exact ⟨γ.1.circleEquiv C, ⟨C, hCN, rfl⟩, j, rfl⟩
        have hmap_eq : ((L' (γ.1.circleEquiv C)).map Φinv.toLinearMap).map
            ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap) =
            ((L' (γ.1.circleEquiv C)).map ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap)).map
              Φinv.toLinearMap := by
          ext w
          simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨(bruckKernelMap σ ω ^ (2 * j)) u, ⟨u, hu, rfl⟩, hcomm_pow (2 * j) u⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨Φinv u, ⟨u, hu, rfl⟩, (hcomm_pow (2 * j) u).symm⟩
        have hfin : Module.finrank (CircleGeometry.miquelianSubfield σ)
            (((L' (γ.1.circleEquiv C)).map ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap)).map
              Φinv.toLinearMap) = 2 :=
          (Φinv.finrank_map_eq _).trans (hspread'.1.1 _ hU')
        rwa [← hmap_eq] at hfin
    · -- Disjointness of distinct spread lines follows from `hspread'.1.2` via `Φ`.
      intro U₁ hU₁ U₂ hU₂ hne
      have hmap_Φ : ∀ U, U ∈ (desarguesianSpread σ \ (⋃ C ∈ N, jLine σ '' C.1)) ∪
          (⋃ C ∈ N, bruckHalfRegulus σ ω ((L' (γ.1.circleEquiv C)).map Φinv.toLinearMap)) →
          U.map Φ.toLinearMap ∈
            (desarguesianSpread σ \ (⋃ C' ∈ γ.1.circleEquiv '' N, jLine σ '' C'.1)) ∪
              (⋃ C' ∈ γ.1.circleEquiv '' N, bruckHalfRegulus σ ω (L' C')) := by
        rintro U (⟨⟨z, rfl⟩, hnot⟩ | hU_orb)
        · left
          rw [scaleSecondEquiv_map_jLine]
          refine ⟨⟨γ.1.pointEquiv z, rfl⟩, ?_⟩
          simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          rintro ⟨C', ⟨C, hCN, rfl⟩, w, hw, hw_eq⟩
          apply hnot
          simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          have hwC : γ.1.pointEquiv.symm w ∈ C.1 := by
            rw [circleEquiv_set_eq γSub C] at hw
            rcases hw with ⟨u, hu, huw⟩
            exact γ.1.pointEquiv.symm_apply_eq.mpr huw.symm ▸ hu
          have hw_eq' : γ.1.pointEquiv.symm w = z :=
            γ.1.pointEquiv.symm_apply_eq.mpr (jLine_injective σ hw_eq)
          exact ⟨C, hCN, z, hw_eq' ▸ hwC, rfl⟩
        · simp only [Set.mem_iUnion, bruckHalfRegulus_def] at hU_orb
          rcases hU_orb with ⟨C, hCN, j, rfl⟩
          right
          simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          refine ⟨γ.1.circleEquiv C, ⟨C, hCN, rfl⟩, j, ?_⟩
          ext w
          simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
            refine ⟨u, hu, ?_⟩
            symm
            calc Φ ((bruckKernelMap σ ω ^ (2 * j)) (Φinv u)) =
                  Φ (Φinv ((bruckKernelMap σ ω ^ (2 * j)) u)) := by rw [hcomm_pow]
              _ = (bruckKernelMap σ ω ^ (2 * j)) u := hinv_Φ _
          · rintro ⟨u, hu, rfl⟩
            refine ⟨(bruckKernelMap σ ω ^ (2 * j)) (Φinv u),
              ⟨Φinv u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
            calc Φ ((bruckKernelMap σ ω ^ (2 * j)) (Φinv u)) =
                  Φ (Φinv ((bruckKernelMap σ ω ^ (2 * j)) u)) := by rw [hcomm_pow]
              _ = (bruckKernelMap σ ω ^ (2 * j)) u := hinv_Φ _
      have hdisj_Φ := hspread'.1.2 (hmap_Φ U₁ hU₁) (hmap_Φ U₂ hU₂) fun heq ↦ by
        apply hne
        ext v
        rw [Submodule.ext_iff] at heq
        simp only [Submodule.mem_map, LinearEquiv.coe_coe] at heq
        refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
        · have : Φ v ∈ U₂.map Φ.toLinearMap := (heq (Φ v)).mp ⟨v, hv, rfl⟩
          rcases this with ⟨u, hu, huv⟩
          exact Φ.injective huv ▸ hu
        · have : Φ v ∈ U₁.map Φ.toLinearMap := (heq (Φ v)).mpr ⟨v, hv, rfl⟩
          rcases this with ⟨u, hu, huv⟩
          exact Φ.injective huv ▸ hu
      rw [Submodule.disjoint_def] at hdisj_Φ ⊢
      intro v hv₁ hv₂
      exact Φ.injective (by
        rw [map_zero]
        exact hdisj_Φ (Φ v) ⟨v, hv₁, rfl⟩ ⟨v, hv₂, rfl⟩)
    · -- Covering of nonzero vectors follows from `hspread'.2` applied to `Φ v`.
      have hΦv : Φ v ≠ 0 := fun h0 ↦ hv (Φ.injective (h0.trans (map_zero Φ).symm))
      obtain ⟨U', hU', hΦvU'⟩ := hspread'.2 (Φ v) hΦv
      refine ⟨U'.map Φinv.toLinearMap, ?_, ⟨Φ v, hΦvU', hΦ_inv v⟩⟩
      rcases hU' with ⟨⟨z, rfl⟩, hnot⟩ | hU'_orb
      · left
        have hz_pre : jLine σ z = (jLine σ (γ.1.pointEquiv (γ.1.pointEquiv.symm z))) := by
          simp
        rw [hz_pre, hmap_jLine_inv]
        refine ⟨⟨γ.1.pointEquiv.symm z, rfl⟩, ?_⟩
        simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
        rintro ⟨C, hCN, w, hw, hw_eq⟩
        apply hnot
        simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
        have hγw : γ.1.pointEquiv w ∈ (γ.1.circleEquiv C).1 := by
          rw [circleEquiv_set_eq γSub C]; exact ⟨w, hw, rfl⟩
        refine ⟨γ.1.circleEquiv C, ⟨C, hCN, rfl⟩, γ.1.pointEquiv w, hγw, ?_⟩
        have hwz : w = γ.1.pointEquiv.symm z := jLine_injective σ hw_eq
        rw [hwz, γ.1.pointEquiv.apply_symm_apply]
      · simp only [Set.mem_iUnion, Set.mem_image, bruckHalfRegulus_def, exists_prop] at hU'_orb
        rcases hU'_orb with ⟨C', ⟨C, hCN, rfl⟩, j, rfl⟩
        right
        simp only [Set.mem_iUnion, bruckHalfRegulus_def, exists_prop]
        refine ⟨C, hCN, j, ?_⟩
        ext w
        simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨Φinv u, ⟨u, hu, rfl⟩, (hcomm_pow (2 * j) u).symm⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨(bruckKernelMap σ ω ^ (2 * j)) u, ⟨u, hu, rfl⟩, hcomm_pow (2 * j) u⟩

/-- Cardinality and characteristic helper for `K / Fix(σ)` in odd characteristic. -/
private lemma miquelian_odd_card_props [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {q : ℕ} (hq_eq : q = Nat.card (CircleGeometry.miquelianSubfield σ)) :
    Odd q ∧ 2 ≤ q ∧ 0 < q ∧ 1 ≤ q ∧ 0 < q - 1 ∧ 1 ≤ q ^ 2 ∧
      (2 : CircleGeometry.miquelianSubfield σ) ≠ 0 ∧ (2 : K) ≠ 0 ∧ Nat.card K = q ^ 2 ∧
      Even (q ^ 2 - 1) ∧ 2 * ((q ^ 2 - 1) / 2) = q ^ 2 - 1 ∧ 0 < (q ^ 2 - 1) / 2 := by
  let F := CircleGeometry.miquelianSubfield σ
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  have hq_odd : Odd q := by
    rw [hq_eq, Nat.card_eq_fintype_card]
    exact Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hodd)
  have hq2 : 2 ≤ q := hq_eq ▸ hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q := by omega
  have hq1_le : 1 ≤ q := Nat.one_le_of_lt hq_pos
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have htwoF : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have htwoK : (2 : K) ≠ 0 := fun h ↦ htwoF (Subtype.ext h)
  have hq2_sub_even : Even (q ^ 2 - 1) := by
    have hfact : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [hq2_ge1, hq1_le]; ring
    rw [hfact]
    exact (hq_odd.add_one).mul_right _
  have hN_half_mul : 2 * ((q ^ 2 - 1) / 2) = q ^ 2 - 1 := Nat.two_mul_div_two_of_even hq2_sub_even
  have hN_half_pos : 0 < (q ^ 2 - 1) / 2 := by
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  exact ⟨hq_odd, hq2, hq_pos, hq1_le, by omega, hq2_ge1,
    htwoF, htwoK, hq_eq ▸ hσ.natCard_eq_sq, hq2_sub_even, hN_half_mul, hN_half_pos⟩

/-- Surjectivity of the quadratic norm $x \mapsto x \sigma(x)$ from $K^\times$ onto
$F^\times$ in a finite quadratic extension $K / F$. -/
private lemma exists_norm_eq [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    (c : CircleGeometry.miquelianSubfield σ) (hc0 : c ≠ 0) :
    ∃ r : Kˣ, r.1 * σ r.1 = (c : K) := by
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q := by omega
  have hq1_le : 1 ≤ q := Nat.one_le_of_lt hq_pos
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have hcardK : Nat.card K = q ^ 2 := hσ.natCard_eq_sq
  have hord : orderOf β = q ^ 2 - 1 := by rw [← hβ.eq_orderOf, hcardK]
  have hzpowers_top : Subgroup.zpowers β = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_units, hcardK]
  let cU : Kˣ := Units.mk0 (c : K) (fun h ↦ hc0 (Subtype.ext h))
  have hcU_mem : cU ∈ Subgroup.zpowers β := by rw [hzpowers_top]; exact Subgroup.mem_top cU
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hcU_mem
  have hc_pow : cU ^ (q - 1) = 1 := by
    apply Units.ext
    change (c : K) ^ (q - 1) = 1
    have hF_pow : c ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc0
    have hq_eq : Fintype.card F = q := (Nat.card_eq_fintype_card).symm
    rw [hq_eq] at hF_pow
    exact congrArg Subtype.val hF_pow
  rw [← hn, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hord] at hc_pow
  have hfact : ((q ^ 2 - 1 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
    zify [hq2_ge1, hq1_le]; ring
  rw [hfact] at hc_pow
  have hq1_ne0 : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Int.dvd_of_mul_dvd_mul_right hq1_ne0 hc_pow
  refine ⟨β ^ k, ?_⟩
  rw [hσ.sigma_eq_pow_natCard]
  change (β ^ k).1 * (β ^ k).1 ^ q = (c : K)
  have hpow_q1 : (β ^ k).1 * (β ^ k).1 ^ q = (β ^ (k * (q + 1 : ℕ))).1 := by
    rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_succ']
  rw [hpow_q1, mul_comm k _, ← hk, hn]
  rfl

/-- $F$-linear shear transformation $\Phi_{b, r}(x, y) = (x, b^{-1} x + r y)$ on $K \times K$,
mapping the unit circle regulus $\mathbf{R}$ onto the regulus of $C(1, 1, b)$. -/
private noncomputable def skewShiftEquiv (σ : K ≃+* K)
    (b : CircleGeometry.miquelianSubfield σ) (r : Kˣ) :
    (K × K) ≃ₗ[CircleGeometry.miquelianSubfield σ] (K × K) where
  toFun v := (v.1, (b : K)⁻¹ * v.1 + r.1 * v.2)
  invFun v := (v.1, r⁻¹.1 * (v.2 - (b : K)⁻¹ * v.1))
  left_inv v := by
    ext
    · rfl
    · simp only [add_sub_cancel_left, Units.inv_mul_cancel_left]
  right_inv v := by
    ext
    · rfl
    · simp only [Units.mul_inv_cancel_left, add_sub_cancel]
  map_add' u v := by
    ext
    · rfl
    · change (b : K)⁻¹ * (u.1 + v.1) + r.1 * (u.2 + v.2) =
        ((b : K)⁻¹ * u.1 + r.1 * u.2) + ((b : K)⁻¹ * v.1 + r.1 * v.2)
      ring
  map_smul' c v := by
    ext
    · rfl
    · change (b : K)⁻¹ * ((c : K) * v.1) + r.1 * ((c : K) * v.2) =
        (c : K) * ((b : K)⁻¹ * v.1 + r.1 * v.2)
      ring

@[simp] private lemma skewShiftEquiv_apply (σ : K ≃+* K)
    (b : CircleGeometry.miquelianSubfield σ) (r : Kˣ) (v : K × K) :
    skewShiftEquiv σ b r v = (v.1, (b : K)⁻¹ * v.1 + r.1 * v.2) := rfl

private lemma skewShiftEquiv_map_jLine (σ : K ≃+* K)
    (b : CircleGeometry.miquelianSubfield σ) (r : Kˣ) (k : K) :
    (jLine σ (k : K)).map (skewShiftEquiv σ b r).toLinearMap =
      jLine σ (((b : K)⁻¹ + r.1 * k : K) : OnePoint K) := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_coe_iff, skewShiftEquiv_apply]
  refine ⟨?_, fun hv ↦ ⟨(v.1, k * v.1), rfl, by ext <;> simp [hv]; ring⟩⟩
  rintro ⟨u, hu, rfl⟩
  rw [hu]; ring

private lemma bundleOrbit_11b_repLine_disjoint [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    (b : CircleGeometry.miquelianSubfield σ)
    (s₀ : CircleGeometry.miquelianSubfield σ) (hs₀0 : s₀ ≠ 0) (hs₀ : b * (b + 1) = s₀ ^ 2)
    (r : Kˣ)
    (hr_norm : r.1 * σ r.1 = (((b + 1) / b ^ 2 : CircleGeometry.miquelianSubfield σ) : K)) :
    ∀ n : ℕ, 0 < n → n < (Nat.card (CircleGeometry.miquelianSubfield σ) ^ 2 - 1) / 2 →
      Disjoint ((unitOppositeLine σ 1).map (skewShiftEquiv σ b r).toLinearMap)
        (((unitOppositeLine σ 1).map (skewShiftEquiv σ b r).toLinearMap).map
          (((bruckKernelMap σ β *
            scaleSecondEquiv σ (β ^ (Nat.card (CircleGeometry.miquelianSubfield σ) + 1))) ^
            n).toLinearMap)) := by
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨hq_odd, hq2, hq_pos, hq1_le, hq1_pos, hq2_ge1, htwoF, htwoK, hcardK,
      hq2_sub_even, hN_half_mul, hN_half_pos⟩ :=
    miquelian_odd_card_props (q := q) hσ hodd rfl
  have hordβ : orderOf β = q ^ 2 - 1 := by rw [← hβ.eq_orderOf, hcardK]
  have hordβ_val : orderOf β.1 = q ^ 2 - 1 := by simpa [orderOf_units] using hordβ
  have hb0 : b ≠ 0 := fun h0 ↦ hs₀0 (eq_zero_of_pow_eq_zero (by rw [← hs₀, h0, zero_mul]))
  have hb1_ne0 : b + 1 ≠ 0 := fun h0 ↦ hs₀0 (eq_zero_of_pow_eq_zero (by rw [← hs₀, h0, mul_zero]))
  have hb0K : (b : K) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
  have hr_normK : r.1 * σ r.1 = ((b : K) + 1) * ((b : K) ^ 2)⁻¹ := by
    have h := hr_norm
    push_cast at h
    rwa [div_eq_mul_inv] at h
  let Φ := skewShiftEquiv σ b r
  let Ξ := scaleSecondEquiv σ (β ^ (q + 1))
  let Ψ := bruckKernelMap σ β
  let T : (K × K) ≃ₗ[F] (K × K) := Ψ * Ξ
  have hcomm_ΨΞ : Commute Ψ Ξ := LinearEquiv.ext fun v ↦
    (scaleSecondEquiv_comm_bruckKernelMap σ (β ^ (q + 1)) β v).symm
  have hT_apply : ∀ (n : ℕ) (v : K × K),
      (T ^ n) v = (β.1 ^ n * v.1, β.1 ^ (n * (q + 2)) * v.2) := by
    intro n v
    rw [hcomm_ΨΞ.mul_pow]
    change (Ψ ^ n) ((Ξ ^ n) v) = _
    have hΞn : ∀ (m : ℕ) (w : K × K), (Ξ ^ m) w = (w.1, (β.1 ^ (q + 1)) ^ m * w.2) := by
      intro m; induction m with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [pow_succ']
        change Ξ ((Ξ ^ k) w) = _
        rw [ih]
        ext <;> simp [Ξ, scaleSecondEquiv_apply, pow_succ', mul_assoc]
    rw [hΞn, bruckKernelMap_pow_apply]
    ext
    · rfl
    · dsimp only
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 1; ring
  let N_half := (q ^ 2 - 1) / 2
  intro n hn0 hn_lt
  rw [Submodule.disjoint_def]
  intro v hv0 hvn
  by_contra hv_ne
  rcases hv0 with ⟨v₀, hv₀, rfl⟩
  have hv₀_eq : v₀.2 = σ v₀.1 := (mem_unitOppositeLine_iff σ 1 v₀).mp hv₀ |>.trans (one_mul _)
  rcases hvn with ⟨_, ⟨w₀, hw₀, rfl⟩, hwn⟩
  have hw₀_eq : w₀.2 = σ w₀.1 := (mem_unitOppositeLine_iff σ 1 w₀).mp hw₀ |>.trans (one_mul _)
  change (T ^ n) (Φ w₀) = Φ v₀ at hwn
  rw [hT_apply, skewShiftEquiv_apply, skewShiftEquiv_apply, hv₀_eq, hw₀_eq] at hwn
  have h1 : β.1 ^ n * w₀.1 = v₀.1 := congrArg Prod.fst hwn
  have h2 : β.1 ^ (n * (q + 2)) * ((b : K)⁻¹ * w₀.1 + r.1 * σ w₀.1) =
      (b : K)⁻¹ * v₀.1 + r.1 * σ v₀.1 := congrArg Prod.snd hwn
  have hw1_ne : w₀.1 ≠ 0 := by
    intro hw10
    apply hv_ne
    have hv10 : v₀.1 = 0 := by rw [← h1, hw10, mul_zero]
    have hv0 : v₀ = 0 := by ext <;> simp [hv₀_eq, hv10]
    rw [hv0, map_zero]
  rw [← h1, map_mul] at h2
  let s : K := β.1 ^ (n * (q - 1))
  let t : K := β.1 ^ (n * (q + 1))
  have hs_rel : σ (β.1 ^ n) = s * β.1 ^ n := by
    rw [hσ.sigma_eq_pow_natCard, ← pow_mul]
    dsimp only [s]
    rw [← pow_add]
    congr 1; zify [hq1_le]; ring
  have ht_rel : β.1 ^ (n * (q + 2)) = t * β.1 ^ n := by
    dsimp only [t]
    rw [← pow_add]
    congr 1
  rw [hs_rel, ht_rel] at h2
  have hβn_ne : β.1 ^ n ≠ 0 := pow_ne_zero n β.ne_zero
  have hlin : (1 - t) * w₀.1 = (b : K) * r.1 * (t - s) * σ w₀.1 := by
    have hmul : β.1 ^ n * ((1 - t) * w₀.1) = β.1 ^ n * ((b : K) * r.1 * (t - s) * σ w₀.1) := by
      have h2b : (b : K) * (t * β.1 ^ n * ((b : K)⁻¹ * w₀.1 + r.1 * σ w₀.1)) =
          (b : K) * ((b : K)⁻¹ * (β.1 ^ n * w₀.1) + r.1 * (s * β.1 ^ n * σ w₀.1)) :=
        congrArg ((b : K) * ·) h2
      calc β.1 ^ n * ((1 - t) * w₀.1)
          = (β.1 ^ n * w₀.1) - (t * β.1 ^ n * w₀.1) := by ring
        _ = ((b : K) * ((b : K)⁻¹ * (β.1 ^ n * w₀.1)) + (b : K) * (r.1 * (s * β.1 ^ n * σ w₀.1))) -
              ((b : K) * (t * β.1 ^ n * ((b : K)⁻¹ * w₀.1)) +
                (b : K) * (t * β.1 ^ n * (r.1 * σ w₀.1))) +
              β.1 ^ n * ((b : K) * r.1 * (t - s) * σ w₀.1) := by
              rw [mul_inv_cancel_left₀ hb0K,
                show (b : K) * (t * β.1 ^ n * ((b : K)⁻¹ * w₀.1)) =
                  (b : K) * ((b : K)⁻¹ * (t * β.1 ^ n * w₀.1)) by ring,
                mul_inv_cancel_left₀ hb0K]; ring
        _ = (b : K) * ((b : K)⁻¹ * (β.1 ^ n * w₀.1) + r.1 * (s * β.1 ^ n * σ w₀.1)) -
              (b : K) * (t * β.1 ^ n * ((b : K)⁻¹ * w₀.1 + r.1 * σ w₀.1)) +
              β.1 ^ n * ((b : K) * r.1 * (t - s) * σ w₀.1) := by ring
        _ = β.1 ^ n * ((b : K) * r.1 * (t - s) * σ w₀.1) := by rw [← h2b]; ring
    exact mul_left_cancel₀ hβn_ne hmul
  have hts_ne : t - s ≠ 0 := by
    intro hts0
    have hts : t = s := sub_eq_zero.mp hts0
    have h2n_eq : β.1 ^ (2 * n) = 1 := by
      have hmul_s : β.1 ^ (2 * n) * s = s := by
        calc β.1 ^ (2 * n) * s = β.1 ^ (2 * n + n * (q - 1)) := by
              dsimp only [s]; rw [← pow_add]
          _ = β.1 ^ (n * (q + 1)) := by congr 1; zify [hq1_le]; ring
          _ = t := rfl
          _ = s := hts
      exact mul_right_cancel₀ (pow_ne_zero _ β.ne_zero) (hmul_s.trans (one_mul s).symm)
    rw [← orderOf_dvd_iff_pow_eq_one, hordβ_val] at h2n_eq
    change n < (q ^ 2 - 1) / 2 at hn_lt
    have h2n_pos : 0 < 2 * n := by omega
    have h2n_lt : 2 * n < q ^ 2 - 1 := by omega
    exact absurd (Nat.le_of_dvd h2n_pos h2n_eq) (not_le.mpr h2n_lt)
  have hσw1_ne : σ w₀.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hw1_ne
  have hbr_ne : (b : K) * r.1 * (t - s) ≠ 0 := mul_ne_zero (mul_ne_zero hb0K r.ne_zero) hts_ne
  have ht1_ne : 1 - t ≠ 0 := by
    intro ht10
    rw [ht10, zero_mul] at hlin
    exact hbr_ne ((mul_eq_zero.mp hlin.symm).resolve_right hσw1_ne)
  have ht_mem : t ∈ F := by
    rw [CircleGeometry.mem_miquelianSubfield_iff, hσ.sigma_eq_pow_natCard]
    dsimp only [t]
    rw [← pow_mul]
    have hdecomp : n * (q + 1) * q = n * (q + 1) + (q ^ 2 - 1) * n := by
      zify [hq2_ge1]; ring
    rw [hdecomp, pow_add, pow_mul β.1 (q ^ 2 - 1) n, ← Units.val_pow_eq_pow_val β (q ^ 2 - 1),
      ← hcardK, hβ.pow_eq_one, Units.val_one, one_pow, mul_one]
  have hs_norm : s * σ s = 1 := by
    rw [hσ.sigma_eq_pow_natCard]
    dsimp only [s]
    rw [← pow_mul, ← pow_add]
    have hdecomp : n * (q - 1) + n * (q - 1) * q = (q ^ 2 - 1) * n := by
      zify [hq2_ge1, hq1_le]; ring
    rw [hdecomp, pow_mul β.1 (q ^ 2 - 1) n, ← Units.val_pow_eq_pow_val β (q ^ 2 - 1), ← hcardK,
      hβ.pow_eq_one, Units.val_one, one_pow]
  have hnorm_eq : (1 - t) ^ 2 = ((b : K) + 1) * (t ^ 2 - (s + σ s) * t + 1) := by
    have hσlin : σ ((1 - t) * w₀.1) = σ ((b : K) * r.1 * (t - s) * σ w₀.1) :=
      congrArg σ hlin
    have hprod := congrArg₂ (· * ·) hlin hσlin
    have hσt : σ t = t := ht_mem
    have hσb : σ (b : K) = (b : K) := b.2
    have hσ2w : σ (σ w₀.1) = w₀.1 := hσ.2 w₀.1
    simp only [map_mul, map_sub, map_one, hσt, hσb, hσ2w] at hprod
    have hcancel_w : w₀.1 * σ w₀.1 ≠ 0 := mul_ne_zero hw1_ne hσw1_ne
    have hcancel_eq : (1 - t) ^ 2 * (w₀.1 * σ w₀.1) =
        (((b : K) ^ 2 * (r.1 * σ r.1)) * (t ^ 2 - (s + σ s) * t + s * σ s)) * (w₀.1 * σ w₀.1) := by
      calc (1 - t) ^ 2 * (w₀.1 * σ w₀.1) = ((1 - t) * w₀.1) * ((1 - t) * σ w₀.1) := by ring
        _ = ((b : K) * r.1 * (t - s) * σ w₀.1) * ((b : K) * σ r.1 * (t - σ s) * w₀.1) := hprod
        _ = (((b : K) ^ 2 * (r.1 * σ r.1)) * (t ^ 2 - (s + σ s) * t + s * σ s)) *
              (w₀.1 * σ w₀.1) := by ring
    have h1 := mul_right_cancel₀ hcancel_w hcancel_eq
    rw [hr_normK, hs_norm] at h1
    have hb2_cancel : (b : K) ^ 2 * (((b : K) + 1) * ((b : K) ^ 2)⁻¹) = (b : K) + 1 := by
      rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 hb0K), mul_one]
    rwa [hb2_cancel] at h1
  have hquad_K : ((b : K) + 1) ^ 2 * t * (s + σ s - 2) = (s₀ : K) ^ 2 * (t - 1) ^ 2 := by
    have hs₀K : (s₀ : K) ^ 2 = (b : K) * ((b : K) + 1) := by
      have h := congrArg Subtype.val hs₀
      push_cast at h; exact h.symm
    calc ((b : K) + 1) ^ 2 * t * (s + σ s - 2)
        = ((b : K) + 1) ^ 2 * (t - 1) ^ 2 -
            ((b : K) + 1) * (((b : K) + 1) * (t ^ 2 - (s + σ s) * t + 1)) := by ring
      _ = ((b : K) + 1) ^ 2 * (t - 1) ^ 2 - ((b : K) + 1) * (1 - t) ^ 2 := by rw [← hnorm_eq]
      _ = (s₀ : K) ^ 2 * (t - 1) ^ 2 := by rw [hs₀K]; ring
  have hs₀K_ne : (s₀ : K) ≠ 0 := fun h ↦ hs₀0 (Subtype.ext h)
  have ht1_ne' : t - 1 ≠ 0 := fun h ↦ ht1_ne (by linear_combination -h)
  have htr_ne : s + σ s - 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hquad_K
    exact mul_ne_zero (pow_ne_zero 2 hs₀K_ne) (pow_ne_zero 2 ht1_ne') hquad_K.symm
  have hs1_ne : s ≠ 1 := by
    intro hs1
    apply htr_ne
    rw [hs1, map_one]; ring
  let m₀ := (q - 1) / 2
  have hm₀2 : 2 * m₀ = q - 1 := Nat.two_mul_div_two_of_even (Nat.Odd.sub_odd hq_odd odd_one)
  have hF_pow : (((b : K) + 1) ^ 2 * t * (s + σ s - 2)) ^ m₀ = 1 := by
    rw [hquad_K]
    have hbase_mem : (s₀ : K) * (t - 1) ∈ F :=
      F.mul_mem s₀.2 (F.sub_mem ht_mem F.one_mem)
    let uF : F := ⟨(s₀ : K) * (t - 1), hbase_mem⟩
    have huF0 : uF ≠ 0 := by
      intro h0
      have hu0 : (s₀ : K) * (t - 1) = 0 := congrArg Subtype.val h0
      exact mul_ne_zero hs₀K_ne ht1_ne' hu0
    have huF_pow : uF ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one uF huF0
    have hq_eq : Fintype.card F = q := (Nat.card_eq_fintype_card).symm
    rw [hq_eq] at huF_pow
    calc ((s₀ : K) ^ 2 * (t - 1) ^ 2) ^ m₀ = (((s₀ : K) * (t - 1)) ^ 2) ^ m₀ := by ring
      _ = (uF : K) ^ (2 * m₀) := by rw [← pow_mul]
      _ = (uF : K) ^ (q - 1) := by rw [hm₀2]
      _ = 1 := congrArg Subtype.val huF_pow
  have hb1_pow : (((b : K) + 1) ^ 2) ^ m₀ = 1 := by
    let b1F : F := b + 1
    have hb1F_pow : b1F ^ (Fintype.card F - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one b1F hb1_ne0
    have hq_eq : Fintype.card F = q := (Nat.card_eq_fintype_card).symm
    rw [hq_eq] at hb1F_pow
    calc (((b : K) + 1) ^ 2) ^ m₀ = ((b1F : K) ^ 2) ^ m₀ := by simp [b1F]
      _ = (b1F : K) ^ (2 * m₀) := by rw [← pow_mul]
      _ = (b1F : K) ^ (q - 1) := by rw [hm₀2]
      _ = 1 := congrArg Subtype.val hb1F_pow
  have hβ_half : β.1 ^ N_half = -1 := by
    have h2 : (β.1 ^ N_half) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hN_half_mul, ← Units.val_pow_eq_pow_val, ← hcardK, hβ.pow_eq_one,
        Units.val_one]
    rcases sq_eq_one_iff.mp h2 with h1 | hm1
    · exfalso
      have hu1 : β ^ N_half = 1 := Units.ext (by simpa using h1)
      have hdvd := hβ.dvd_of_pow_eq_one N_half hu1
      rw [hcardK] at hdvd
      have hpos : 0 < q ^ 2 - 1 := by omega
      exact absurd (Nat.le_of_dvd hN_half_pos hdvd)
        (not_le.mpr (Nat.div_lt_self hpos (by decide : 1 < 2)))
    · exact hm1
  have ht_pow : t ^ m₀ = (-1 : K) ^ n := by
    dsimp only [t]
    rw [← pow_mul]
    have hdecomp : n * (q + 1) * m₀ = N_half * n := by
      have h2eq : 2 * (n * (q + 1) * m₀) = 2 * (N_half * n) := by
        calc 2 * (n * (q + 1) * m₀) = n * ((q + 1) * (2 * m₀)) := by ring
          _ = n * ((q + 1) * (q - 1)) := by rw [hm₀2]
          _ = (q ^ 2 - 1) * n := by zify [hq2_ge1, hq1_le]; ring
          _ = (2 * N_half) * n := by rw [hN_half_mul]
          _ = 2 * (N_half * n) := by ring
      omega
    rw [hdecomp, pow_mul, hβ_half]
  have htr_pow : (s + σ s - 2) ^ m₀ = -((-1 : K) ^ n) := by
    have hs_ne : s ≠ 0 := pow_ne_zero _ β.ne_zero
    have hσs_inv : σ s = s⁻¹ := eq_inv_of_mul_eq_one_right hs_norm
    have htr_form : s + σ s - 2 = (s - 1) ^ 2 * s⁻¹ := by
      rw [hσs_inv]
      calc s + s⁻¹ - 2 = (s * s - 2 * s + 1) * s⁻¹ := by
            rw [add_mul, sub_mul, one_mul, mul_assoc s s, mul_inv_cancel₀ hs_ne, mul_one,
              mul_assoc 2 s, mul_inv_cancel₀ hs_ne, mul_one]; ring
        _ = (s - 1) ^ 2 * s⁻¹ := by ring
    have hs1_q1 : (s - 1) ^ (q - 1) = -s⁻¹ := by
      have hs1_ne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1_ne
      have hq_pow : (s - 1) ^ q = -(s - 1) * s⁻¹ := by
        rw [← hσ.sigma_eq_pow_natCard, map_sub, map_one, hσs_inv]
        calc s⁻¹ - 1 = s⁻¹ - s * s⁻¹ := by rw [mul_inv_cancel₀ hs_ne]
          _ = -(s - 1) * s⁻¹ := by ring
      have hdecomp : (s - 1) ^ (q - 1) * (s - 1) = (-s⁻¹) * (s - 1) := by
        calc (s - 1) ^ (q - 1) * (s - 1) = (s - 1) ^ (q - 1 + 1) := (pow_succ (s - 1) _).symm
          _ = (s - 1) ^ q := by congr 1; omega
          _ = -(s - 1) * s⁻¹ := hq_pow
          _ = (-s⁻¹) * (s - 1) := by ring
      exact mul_right_cancel₀ hs1_ne0 hdecomp
    have hs_half : s ^ (m₀ + 1) = (-1 : K) ^ n := by
      dsimp only [s]
      rw [← pow_mul]
      have hdecomp : n * (q - 1) * (m₀ + 1) = N_half * n := by
        have h2eq : 2 * (n * (q - 1) * (m₀ + 1)) = 2 * (N_half * n) := by
          calc 2 * (n * (q - 1) * (m₀ + 1)) = n * ((q - 1) * (2 * m₀ + 2)) := by ring
            _ = n * ((q - 1) * (q + 1)) := by rw [hm₀2]; congr 2; omega
            _ = (q ^ 2 - 1) * n := by zify [hq2_ge1, hq1_le]; ring
            _ = (2 * N_half) * n := by rw [hN_half_mul]
            _ = 2 * (N_half * n) := by ring
        omega
      rw [hdecomp, pow_mul, hβ_half]
    have hs_inv_prod : (-s⁻¹) * (s ^ m₀)⁻¹ = -((-1 : K) ^ n) := by
      calc (-s⁻¹) * (s ^ m₀)⁻¹ = -(s⁻¹ * (s ^ m₀)⁻¹) := by ring
        _ = -((s * s ^ m₀)⁻¹) := by rw [mul_inv]
        _ = -((s ^ (m₀ + 1))⁻¹) := by rw [pow_succ']
        _ = -(((-1 : K) ^ n)⁻¹) := by rw [hs_half]
        _ = -((-1 : K) ^ n) := by rw [← inv_pow, inv_neg, inv_one]
    rw [htr_form, mul_pow, ← pow_mul, hm₀2, hs1_q1, inv_pow, hs_inv_prod]
  rw [mul_pow, mul_pow, hb1_pow, one_mul, ht_pow, htr_pow] at hF_pow
  have hneg1 : (-1 : K) = 1 := by
    have hsq1 : ((-1 : K) ^ n) * ((-1 : K) ^ n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : K) = -(((-1 : K) ^ n) * ((-1 : K) ^ n)) := by rw [hsq1]
      _ = ((-1 : K) ^ n) * (-((-1 : K) ^ n)) := by ring
      _ = 1 := hF_pow
  exact htwoK (by linear_combination -hneg1)

private lemma bundleOrbit_11b_union_eq [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    (b : CircleGeometry.miquelianSubfield σ)
    (hd : (1 : K) * σ 1 + (1 : CircleGeometry.miquelianSubfield σ) * (b : K) ≠ 0)
    (hNest2 : (bundleOrbit σ β (orrCircle hσ hd)).ncard =
      Nat.card (CircleGeometry.miquelianSubfield σ) - 1)
    (r : Kˣ) :
    (⋃ (E) (hE : E ∈ bundleOrbit σ β (orrCircle hσ hd)), bruckHalfRegulus σ β
      (((unitOppositeLine σ 1).map (skewShiftEquiv σ b r).toLinearMap).map
        (((bruckKernelMap σ β *
          scaleSecondEquiv σ (β ^ (Nat.card (CircleGeometry.miquelianSubfield σ) + 1))) ^
          (Classical.choose hE).1).toLinearMap))) =
    Set.range (fun n : Fin ((Nat.card (CircleGeometry.miquelianSubfield σ) ^ 2 - 1) / 2) ↦
      ((unitOppositeLine σ 1).map (skewShiftEquiv σ b r).toLinearMap).map
        (((bruckKernelMap σ β *
          scaleSecondEquiv σ (β ^ (Nat.card (CircleGeometry.miquelianSubfield σ) + 1))) ^
          n.1).toLinearMap)) := by
  classical
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨hq_odd, hq2, hq_pos, hq1_le, hq1_pos, hq2_ge1, htwoF, htwoK, hcardK,
      hq2_sub_even, hN_half_mul, hN_half_pos⟩ :=
    miquelian_odd_card_props (q := q) hσ hodd rfl
  have hβ_q2 : β.1 ^ (q ^ 2 - 1) = 1 := by
    rw [← hcardK, ← Units.val_pow_eq_pow_val, hβ.pow_eq_one, Units.val_one]
  let D₀ := orrCircle hσ hd
  let L₀ : Submodule F (K × K) := (unitOppositeLine σ 1).map (skewShiftEquiv σ b r).toLinearMap
  let Ξ := scaleSecondEquiv σ (β ^ (q + 1))
  let Ψ := bruckKernelMap σ β
  let T : (K × K) ≃ₗ[F] (K × K) := Ψ * Ξ
  let L : CircleGeometry.MiquelianCircle σ → Submodule F (K × K) :=
    fun E ↦ if hE : E ∈ bundleOrbit σ β D₀ then
      L₀.map ((T ^ (Classical.choose hE).1).toLinearMap) else L₀
  let N_half := (q ^ 2 - 1) / 2
  let M_half := (q + 1) / 2
  have hM_half_mul : 2 * M_half = q + 1 := Nat.two_mul_div_two_of_even (hq_odd.add_one)
  have hM_half_pos : 0 < M_half := by omega
  have hM_half_q1 : M_half * (q - 1) = N_half := by
    have h2eq : 2 * (M_half * (q - 1)) = 2 * N_half := by
      calc 2 * (M_half * (q - 1)) = (2 * M_half) * (q - 1) := by ring
        _ = (q + 1) * (q - 1) := by rw [hM_half_mul]
        _ = q ^ 2 - 1 := by zify [hq2_ge1, hq1_le]; ring
        _ = 2 * N_half := hN_half_mul.symm
    omega
  have hβ_half_neg : β.1 ^ N_half = -1 := by
    have h2 : (β.1 ^ N_half) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hN_half_mul, hβ_q2]
    rcases sq_eq_one_iff.mp h2 with h1 | hm1
    · exfalso
      have hu1 : β ^ N_half = 1 := Units.ext (by simpa using h1)
      have hdvd := hβ.dvd_of_pow_eq_one N_half hu1
      rw [hcardK] at hdvd
      have hpos : 0 < q ^ 2 - 1 := by omega
      exact absurd (Nat.le_of_dvd hN_half_pos hdvd)
        (not_le.mpr (Nat.div_lt_self hpos (by decide : 1 < 2)))
    · exact hm1
  have hhalf_F : (β.1 ^ N_half) ∈ F := by
    rw [hβ_half_neg]; exact F.neg_mem F.one_mem
  let cF : F := ⟨β.1 ^ N_half, hhalf_F⟩
  have hcF_ne0 : cF ≠ 0 := fun h ↦ by
    have hval : (cF : K) = 0 := congrArg Subtype.val h
    dsimp only [cF] at hval
    rw [hβ_half_neg] at hval
    exact neg_ne_zero.mpr one_ne_zero hval
  have hcomm_ΨΞ : Commute Ψ Ξ := LinearEquiv.ext fun v ↦
    (scaleSecondEquiv_comm_bruckKernelMap σ (β ^ (q + 1)) β v).symm
  have hT_apply : ∀ (n : ℕ) (v : K × K),
      (T ^ n) v = (β.1 ^ n * v.1, β.1 ^ (n * (q + 2)) * v.2) := by
    intro n v
    rw [hcomm_ΨΞ.mul_pow, mul_apply_eq_comp]
    have hΞn : ∀ (m : ℕ) (w : K × K), (Ξ ^ m) w = (w.1, (β.1 ^ (q + 1)) ^ m * w.2) := by
      intro m; induction m with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [pow_succ', mul_apply_eq_comp, ih]
        ext <;> simp [Ξ, scaleSecondEquiv_apply, pow_succ', mul_assoc]
    rw [hΞn, bruckKernelMap_pow_apply]
    ext
    · rfl
    · dsimp only
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 1; ring
  have hT_period : ∀ (W : Submodule F (K × K)) (m : ℕ),
      W.map ((T ^ (m + N_half)).toLinearMap) = W.map ((T ^ m).toLinearMap) := by
    intro W m
    have hTN_apply : ∀ v : K × K, (T ^ N_half) v = cF • v := by
      intro v
      rw [hT_apply]
      have hpow2 : β.1 ^ (N_half * (q + 2)) = β.1 ^ N_half := by
        have hdecomp : N_half * (q + 2) = N_half + (q ^ 2 - 1) * M_half := by
          have hfact : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [hq2_ge1, hq1_le]; ring
          calc N_half * (q + 2)
              = N_half + N_half * (q + 1) := by ring
            _ = N_half + (M_half * (q - 1)) * (q + 1) := by rw [hM_half_q1]
            _ = N_half + ((q + 1) * (q - 1)) * M_half := by ring
            _ = N_half + (q ^ 2 - 1) * M_half := by rw [← hfact]
        rw [hdecomp, pow_add, pow_mul, hβ_q2, one_pow, mul_one]
      rw [hpow2]
      ext <;> rfl
    rw [add_comm, pow_add, ← submodule_map_mul_eq]
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨cF • u, W.smul_mem cF hu, ?_⟩
      rw [hTN_apply, map_smul]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(T ^ m) (cF⁻¹ • u), ⟨cF⁻¹ • u, W.smul_mem cF⁻¹ hu, rfl⟩, ?_⟩
      rw [hTN_apply, map_smul, smul_smul, mul_inv_cancel₀ hcF_ne0, one_smul]
  have hT_mod : ∀ (W : Submodule F (K × K)) (k : ℕ),
      W.map ((T ^ k).toLinearMap) = W.map ((T ^ (k % N_half)).toLinearMap) := by
    intro W k
    have hdiv : k = N_half * (k / N_half) + k % N_half := (Nat.div_add_mod k N_half).symm
    conv_lhs => rw [hdiv]
    induction (k / N_half) with
    | zero => simp
    | succ d ih =>
      have heq : N_half * (d + 1) + k % N_half = (N_half * d + k % N_half) + N_half := by ring
      rw [heq, hT_period, ih]
  have hq1_mem_F : (β.1 ^ (q + 1)) ∈ F := by
    rw [CircleGeometry.mem_miquelianSubfield_iff, hσ.sigma_eq_pow_natCard, ← pow_mul]
    have hdecomp : (q + 1) * q = (q + 1) + (q ^ 2 - 1) := by zify [hq2_ge1]; ring
    rw [hdecomp, pow_add, hβ_q2, mul_one]
  let c_q1 : F := ⟨β.1 ^ (q + 1), hq1_mem_F⟩
  have hc_q1_ne0 : c_q1 ≠ 0 := fun h ↦ pow_ne_zero (q + 1) β.ne_zero (congrArg Subtype.val h)
  have hΨ_q1 : ∀ (W : Submodule F (K × K)) (m : ℕ),
      W.map ((Ψ ^ (m * (q + 1))).toLinearMap) = W := by
    intro W m
    have hΨm : ∀ v : K × K, (Ψ ^ (m * (q + 1))) v = (c_q1 ^ m) • v := by
      intro v
      rw [bruckKernelMap_pow_apply, pow_mul]
      ext
      · change (β.1 ^ m) ^ (q + 1) * v.1 = (β.1 ^ (q + 1)) ^ m * v.1
        rw [← pow_mul, mul_comm m, pow_mul]
      · change (β.1 ^ m) ^ (q + 1) * v.2 = (β.1 ^ (q + 1)) ^ m * v.2
        rw [← pow_mul, mul_comm m, pow_mul]
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hΨm]; exact W.smul_mem (c_q1 ^ m) hu
    · intro hv
      refine ⟨(c_q1 ^ m)⁻¹ • v, W.smul_mem (c_q1 ^ m)⁻¹ hv, ?_⟩
      rw [hΨm, smul_smul, mul_inv_cancel₀ (pow_ne_zero m hc_q1_ne0), one_smul]
  have hΨ_Nhalf : ∀ (W : Submodule F (K × K)),
      W.map ((Ψ ^ N_half).toLinearMap) = W := by
    intro W
    have hΨN : ∀ v : K × K, (Ψ ^ N_half) v = cF • v := by
      intro v
      rw [bruckKernelMap_pow_apply]
      ext <;> rfl
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hΨN]; exact W.smul_mem cF hu
    · intro hv
      refine ⟨cF⁻¹ • v, W.smul_mem cF⁻¹ hv, ?_⟩
      rw [hΨN, smul_smul, mul_inv_cancel₀ hcF_ne0, one_smul]
  have hΨ_q1_mod : ∀ (W : Submodule F (K × K)) (m : ℕ),
      W.map ((Ψ ^ (m * (q - 1))).toLinearMap) =
        W.map ((Ψ ^ ((m % M_half) * (q - 1))).toLinearMap) := by
    intro W m
    have hdiv : m = M_half * (m / M_half) + m % M_half := (Nat.div_add_mod m M_half).symm
    have hexp0 : m * (q - 1) = (m % M_half) * (q - 1) + N_half * (m / M_half) := by
      calc m * (q - 1) = (M_half * (m / M_half) + m % M_half) * (q - 1) := by rw [← hdiv]
        _ = (m % M_half) * (q - 1) + (M_half * (q - 1)) * (m / M_half) := by ring
        _ = (m % M_half) * (q - 1) + N_half * (m / M_half) := by rw [hM_half_q1]
    rw [hexp0]
    induction (m / M_half) with
    | zero => simp
    | succ d ih =>
      have heq : (m % M_half) * (q - 1) + N_half * (d + 1) =
          ((m % M_half) * (q - 1) + N_half * d) + N_half := by ring
      rw [heq, add_comm _ N_half, pow_add, ← submodule_map_mul_eq, hΨ_Nhalf, ih]
  have hΨ_half_conj : ∀ (W : Submodule F (K × K)) (r : ℕ), r ≤ M_half →
      W.map ((Ψ ^ (2 * r)).toLinearMap) =
        W.map ((Ψ ^ ((M_half - r) * (q - 1))).toLinearMap) := by
    intro W r hr
    have h1 : (M_half - r) * (q - 1) + r * (q - 1) = M_half * (q - 1) := by
      rw [← add_mul, Nat.sub_add_cancel hr]
    have h2 : r * (q + 1) = r * (q - 1) + 2 * r := by zify [hq1_le]; ring
    have hexp : (M_half - r) * (q - 1) + r * (q + 1) = 2 * r + N_half := by
      linarith [h1, h2, hM_half_q1]
    calc W.map ((Ψ ^ (2 * r)).toLinearMap)
        = (W.map ((Ψ ^ (2 * r)).toLinearMap)).map ((Ψ ^ N_half).toLinearMap) :=
            (hΨ_Nhalf _).symm
      _ = W.map ((Ψ ^ (N_half + 2 * r)).toLinearMap) := by
            rw [pow_add, ← submodule_map_mul_eq]
      _ = W.map ((Ψ ^ ((M_half - r) * (q - 1) + r * (q + 1))).toLinearMap) := by
            rw [Nat.add_comm N_half, hexp]
      _ = (W.map ((Ψ ^ ((M_half - r) * (q - 1))).toLinearMap)).map
            ((Ψ ^ (r * (q + 1))).toLinearMap) := by
            rw [add_comm _ (r * (q + 1)), pow_add, ← submodule_map_mul_eq]
      _ = W.map ((Ψ ^ ((M_half - r) * (q - 1))).toLinearMap) := hΨ_q1 _ r
  have hT_q1_map : ∀ (a m : ℕ),
      (L₀.map ((T ^ a).toLinearMap)).map ((Ψ ^ (m * (q - 1))).toLinearMap) =
        L₀.map ((T ^ (a + m * (q - 1))).toLinearMap) := by
    intro a m
    have hΞ_id : Ξ ^ (m * (q - 1)) = 1 := by
      ext v
      · change ((Ξ ^ (m * (q - 1))) v).1 = v.1
        have hΞ_fst : ∀ (r : ℕ) (w : K × K), ((Ξ ^ r) w).1 = w.1 := by
          intro r; induction r with
          | zero => intro w; rfl
          | succ k ih => intro w; rw [pow_succ', mul_apply_eq_comp]; exact ih w
        exact hΞ_fst (m * (q - 1)) v
      · change ((Ξ ^ (m * (q - 1))) v).2 = v.2
        have hΞ_snd : ∀ (r : ℕ) (w : K × K), ((Ξ ^ r) w).2 = (β.1 ^ (q + 1)) ^ r * w.2 := by
          intro r; induction r with
          | zero => intro w; simp
          | succ k ih =>
            intro w
            rw [pow_succ', mul_apply_eq_comp]
            change β.1 ^ (q + 1) * ((Ξ ^ k) w).2 = _
            rw [ih]; ring
        rw [hΞ_snd]
        have hper : (β.1 ^ (q + 1)) ^ (m * (q - 1)) = 1 := by
          have hexp : (q + 1) * (m * (q - 1)) = (q ^ 2 - 1) * m := by
            zify [hq2_ge1, hq1_le]; ring
          rw [← pow_mul, hexp, pow_mul, hβ_q2, one_pow]
        rw [hper, one_mul]
    have hT_equiv : Ψ ^ (m * (q - 1)) * T ^ a = T ^ (a + m * (q - 1)) := by
      calc Ψ ^ (m * (q - 1)) * T ^ a
          = (Ψ ^ (m * (q - 1)) * Ξ ^ (m * (q - 1))) * T ^ a := by rw [hΞ_id, mul_one]
        _ = (Ψ * Ξ) ^ (m * (q - 1)) * T ^ a := by rw [← hcomm_ΨΞ.mul_pow]
        _ = T ^ (a + m * (q - 1)) := by
          change T ^ (m * (q - 1)) * T ^ a = _
          rw [← pow_add, add_comm]
    rw [submodule_map_mul_eq, hT_equiv]
  let repLine : Fin N_half → Submodule F (K × K) := fun n ↦ L₀.map ((T ^ n.1).toLinearMap)
  ext M
  simp only [Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨E, hE, j, rfl⟩
    set i := (Classical.choose hE).1
    let r := j % M_half
    have hr_lt : r < M_half := Nat.mod_lt j hM_half_pos
    have hj_2mod : (L₀.map ((T ^ i).toLinearMap)).map ((Ψ ^ (2 * j)).toLinearMap) =
        (L₀.map ((T ^ i).toLinearMap)).map ((Ψ ^ (2 * r)).toLinearMap) := by
      have hdiv : j = M_half * (j / M_half) + r := (Nat.div_add_mod j M_half).symm
      conv_lhs => rw [hdiv, mul_add, show 2 * (M_half * (j / M_half)) = (j / M_half) * (q + 1) by
        calc 2 * (M_half * (j / M_half)) = (j / M_half) * (2 * M_half) := by ring
          _ = (j / M_half) * (q + 1) := by rw [hM_half_mul], add_comm]
      induction (j / M_half) with
      | zero => simp
      | succ d ih =>
        have heq : 2 * r + (d + 1) * (q + 1) = 1 * (q + 1) + (2 * r + d * (q + 1)) := by ring
        rw [heq, pow_add, ← submodule_map_mul_eq, hΨ_q1 _ 1, ih]
    rw [hj_2mod, hΨ_half_conj _ r (le_of_lt hr_lt), hT_q1_map, hT_mod]
    exact ⟨⟨(i + (M_half - r) * (q - 1)) % N_half, Nat.mod_lt _ hN_half_pos⟩, rfl⟩
  · rintro ⟨n, rfl⟩
    let k : Fin (q - 1) := ⟨n.1 % (q - 1), Nat.mod_lt _ hq1_pos⟩
    let E := ((bundleCyclicGen σ β ^ k.1).1.circleEquiv D₀)
    have hE : E ∈ bundleOrbit σ β D₀ := ⟨k, rfl⟩
    have hf_inj : Function.Injective (fun idx : Fin (q - 1) ↦
        ((bundleCyclicGen σ β ^ idx.1).1.circleEquiv D₀)) := by
      have himg_card : (Finset.univ.image (fun idx : Fin (q - 1) ↦
          ((bundleCyclicGen σ β ^ idx.1).1.circleEquiv D₀))).card =
          (Finset.univ : Finset (Fin (q - 1))).card := by
        rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Finset.card_fin]
        exact hNest2
      exact fun i₁ i₂ hij ↦
        Finset.card_image_iff.mp himg_card (Finset.mem_univ i₁) (Finset.mem_univ i₂) hij
    have hk_choose : Classical.choose hE = k := hf_inj (Classical.choose_spec hE)
    have hk_le : k.1 ≤ n.1 := Nat.mod_le n.1 (q - 1)
    have hdvd : (q - 1) ∣ (n.1 - k.1) := Nat.dvd_sub_mod n.1
    let m := (n.1 - k.1) / (q - 1)
    have hn_decomp : n.1 = k.1 + m * (q - 1) := by
      have hmul := Nat.div_mul_cancel hdvd; dsimp only [m]; omega
    let s := m % M_half
    have hs_lt : s < M_half := Nat.mod_lt m hM_half_pos
    refine ⟨E, hE, M_half - s, ?_⟩
    simp only [hk_choose]
    rw [hΨ_half_conj _ (M_half - s) (Nat.sub_le M_half s),
      Nat.sub_sub_self (le_of_lt hs_lt), ← hΨ_q1_mod, hT_q1_map, ← hn_decomp]

/-- **Theorem 6.3 (base form on $C(1, 1, b)$)**: for any $b \in F$ with $b(b+1)$ a nonzero
square in $F$, the $H$-orbit of $C(1, 1, b)$ is a Bruck-replaceable $(q - 1)$-nest. -/
theorem isBruckReplaceableNest_bundleOrbit_11b [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    (b : CircleGeometry.miquelianSubfield σ)
    (hd : (1 : K) * σ 1 + (1 : CircleGeometry.miquelianSubfield σ) * (b : K) ≠ 0)
    (s₀ : CircleGeometry.miquelianSubfield σ) (hs₀0 : s₀ ≠ 0) (hs₀ : b * (b + 1) = s₀ ^ 2) :
    IsBruckReplaceableNest σ (bundleOrbit σ β (orrCircle hσ hd)) := by
  classical
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype K := Fintype.ofFinite K
  obtain ⟨hq_odd, hq2, hq_pos, hq1_le, hq1_pos, hq2_ge1, htwoF, htwoK, hcardK,
      hq2_sub_even, hN_half_mul, hN_half_pos⟩ :=
    miquelian_odd_card_props (q := q) hσ hodd rfl
  have hordβ : orderOf β = q ^ 2 - 1 := by rw [← hβ.eq_orderOf, hcardK]
  have hordβ_val : orderOf β.1 = q ^ 2 - 1 := by simpa [orderOf_units] using hordβ
  have hb0 : b ≠ 0 := fun h0 ↦ hs₀0 (eq_zero_of_pow_eq_zero (by rw [← hs₀, h0, zero_mul]))
  have hb1_ne0 : b + 1 ≠ 0 := fun h0 ↦ hs₀0 (eq_zero_of_pow_eq_zero (by rw [← hs₀, h0, mul_zero]))
  have hb0K : (b : K) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
  have hb1K : (b : K) + 1 ≠ 0 := by
    have : ((b + 1 : F) : K) ≠ 0 := fun h ↦ hb1_ne0 (Subtype.ext h)
    simpa using this
  let D₀ := orrCircle hσ hd
  have hNest : IsTNest σ (bundleOrbit σ β D₀) (q - 1) :=
    bundleOrbit_11b_isTNest hσ hodd hβ b hd s₀ hs₀0 hs₀
  -- Step 1: Pick `r : Kˣ` with `r * σ r = (b + 1) / b ^ 2` and transport `unitOppositeLine σ 1`
  -- across `Φ := skewShiftEquiv σ b r` to obtain `L₀ ∈ oppositeRegulus (jLine σ '' D₀.1)`.
  let cNorm : F := (b + 1) / b ^ 2
  have hcNorm0 : cNorm ≠ 0 := div_ne_zero hb1_ne0 (pow_ne_zero 2 hb0)
  obtain ⟨r, hr_norm⟩ := exists_norm_eq hσ hβ cNorm hcNorm0
  have hr_normK : r.1 * σ r.1 = ((b : K) + 1) * ((b : K) ^ 2)⁻¹ := by
    have h := hr_norm
    dsimp only [cNorm] at h
    push_cast at h
    rwa [div_eq_mul_inv] at h
  let Φ := skewShiftEquiv σ b r
  let L₀ : Submodule F (K × K) := (unitOppositeLine σ 1).map Φ.toLinearMap
  have hΦ_unitReg : (Submodule.map Φ.toLinearMap) '' (unitRegulus σ) = jLine σ '' D₀.1 := by
    ext U
    simp only [Set.mem_image, unitRegulus_def]
    constructor
    · rintro ⟨_, ⟨_, ⟨k, rfl, hk⟩, rfl⟩, rfl⟩
      rw [skewShiftEquiv_map_jLine]
      refine ⟨(((b : K)⁻¹ + r.1 * k : K) : OnePoint K), ?_, rfl⟩
      simp only [D₀, coe_orrCircle, coe_mem_orrCircleSet_iff, map_one, one_mul, Subfield.coe_one]
      have hσb : σ (b : K) = (b : K) := b.2
      have halg : (b : K) * ((b : K)⁻¹ + r.1 * k) * σ ((b : K)⁻¹ + r.1 * k) -
          ((b : K)⁻¹ + r.1 * k) - σ ((b : K)⁻¹ + r.1 * k) - (1 : K) =
          ((b : K) + 1) * (b : K)⁻¹ * (k * σ k - 1) := by
        rw [map_add, map_inv₀, map_mul, hσb]
        calc (b : K) * ((b : K)⁻¹ + r.1 * k) * ((b : K)⁻¹ + σ r.1 * σ k) -
              ((b : K)⁻¹ + r.1 * k) - ((b : K)⁻¹ + σ r.1 * σ k) - 1
          _ = ((b : K) * (b : K)⁻¹) * (b : K)⁻¹ +
              ((b : K) * (b : K)⁻¹) * (σ r.1 * σ k + r.1 * k) +
              (b : K) * (r.1 * σ r.1) * (k * σ k) -
              2 * (b : K)⁻¹ - (σ r.1 * σ k + r.1 * k) - 1 := by ring
          _ = 1 * (b : K)⁻¹ + 1 * (σ r.1 * σ k + r.1 * k) +
              (b : K) * (((b : K) + 1) * ((b : K) ^ 2)⁻¹) * (k * σ k) -
              2 * (b : K)⁻¹ - (σ r.1 * σ k + r.1 * k) - 1 := by
                rw [mul_inv_cancel₀ hb0K, hr_normK]
          _ = ((b : K) + 1) * ((b : K) * ((b : K) ^ 2)⁻¹) * (k * σ k) -
              ((b : K)⁻¹ + 1) := by ring
          _ = ((b : K) + 1) * (b : K)⁻¹ * (k * σ k) - ((b : K) + 1) * (b : K)⁻¹ := by
                have hb_sq : (b : K) * ((b : K) ^ 2)⁻¹ = (b : K)⁻¹ := by
                  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hb0K, one_mul]
                have hb_plus : (b : K)⁻¹ + 1 = ((b : K) + 1) * (b : K)⁻¹ := by
                  rw [add_mul, mul_inv_cancel₀ hb0K, one_mul, add_comm]
                rw [hb_sq, hb_plus]
          _ = ((b : K) + 1) * (b : K)⁻¹ * (k * σ k - 1) := by ring
      rw [halg, hk, sub_self, mul_zero]
    · rintro ⟨z, hzD₀, rfl⟩
      cases z with
      | infty =>
        have hb_eq_zero : b = 0 := by
          simpa [D₀, infty_mem_orrCircleSet_iff] using hzD₀
        exact absurd (congrArg Subtype.val hb_eq_zero) hb0K
      | coe w =>
        let k : K := r⁻¹.1 * (w - (b : K)⁻¹)
        have hw_eq : (b : K)⁻¹ + r.1 * k = w := by
          dsimp only [k]; rw [Units.mul_inv_cancel_left, add_sub_cancel]
        have hk : k * σ k = 1 := by
          have hz_eq : (b : K) * w * σ w - w - σ w - (1 : K) = 0 := by
            simpa [D₀, coe_mem_orrCircleSet_iff] using hzD₀
          rw [← hw_eq] at hz_eq
          have hσb : σ (b : K) = (b : K) := b.2
          have halg : (b : K) * ((b : K)⁻¹ + r.1 * k) * σ ((b : K)⁻¹ + r.1 * k) -
              ((b : K)⁻¹ + r.1 * k) - σ ((b : K)⁻¹ + r.1 * k) - (1 : K) =
              ((b : K) + 1) * (b : K)⁻¹ * (k * σ k - 1) := by
            rw [map_add, map_inv₀, map_mul, hσb]
            calc (b : K) * ((b : K)⁻¹ + r.1 * k) * ((b : K)⁻¹ + σ r.1 * σ k) -
                  ((b : K)⁻¹ + r.1 * k) - ((b : K)⁻¹ + σ r.1 * σ k) - 1
              _ = ((b : K) * (b : K)⁻¹) * (b : K)⁻¹ +
                  ((b : K) * (b : K)⁻¹) * (σ r.1 * σ k + r.1 * k) +
                  (b : K) * (r.1 * σ r.1) * (k * σ k) -
                  2 * (b : K)⁻¹ - (σ r.1 * σ k + r.1 * k) - 1 := by ring
              _ = 1 * (b : K)⁻¹ + 1 * (σ r.1 * σ k + r.1 * k) +
                  (b : K) * (((b : K) + 1) * ((b : K) ^ 2)⁻¹) * (k * σ k) -
                  2 * (b : K)⁻¹ - (σ r.1 * σ k + r.1 * k) - 1 := by
                    rw [mul_inv_cancel₀ hb0K, hr_normK]
              _ = ((b : K) + 1) * ((b : K) * ((b : K) ^ 2)⁻¹) * (k * σ k) -
                  ((b : K)⁻¹ + 1) := by ring
              _ = ((b : K) + 1) * (b : K)⁻¹ * (k * σ k) - ((b : K) + 1) * (b : K)⁻¹ := by
                    have hb_sq : (b : K) * ((b : K) ^ 2)⁻¹ = (b : K)⁻¹ := by
                      rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hb0K, one_mul]
                    have hb_plus : (b : K)⁻¹ + 1 = ((b : K) + 1) * (b : K)⁻¹ := by
                      rw [add_mul, mul_inv_cancel₀ hb0K, one_mul, add_comm]
                    rw [hb_sq, hb_plus]
              _ = ((b : K) + 1) * (b : K)⁻¹ * (k * σ k - 1) := by ring
          rw [halg] at hz_eq
          have hcoeff : ((b : K) + 1) * (b : K)⁻¹ ≠ 0 := mul_ne_zero hb1K (inv_ne_zero hb0K)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hz_eq).resolve_left hcoeff)
        refine ⟨jLine σ (k : K), ⟨(k : K), ⟨k, rfl, hk⟩, rfl⟩, ?_⟩
        rw [skewShiftEquiv_map_jLine, hw_eq]
  have hL₀_opp : L₀ ∈ Projectivization.oppositeRegulus (jLine σ '' D₀.1) := by
    have hunit_opp : unitOppositeLine σ 1 ∈ Projectivization.oppositeRegulus (unitRegulus σ) := by
      rw [← unitOppositeRegulus_eq hσ]; exact ⟨1, by simp, rfl⟩
    rw [Projectivization.mem_oppositeRegulus_iff] at hunit_opp ⊢
    refine ⟨(Φ.finrank_map_eq (unitOppositeLine σ 1)).trans hunit_opp.1, ?_⟩
    rw [← hΦ_unitReg]
    rintro _ ⟨U, hU, rfl⟩ hdisj
    apply hunit_opp.2 U hU
    rw [Submodule.disjoint_def] at hdisj ⊢
    intro v hvL hvU
    exact Φ.injective (by
      rw [map_zero]
      exact hdisj (Φ v) ⟨v, hvL, rfl⟩ ⟨v, hvU, rfl⟩)
  -- Step 2: Define `Ξ(x, y) = (x, β^(q+1) y)`, `Ψ = bruckKernelMap σ β`, `T = Ψ * Ξ`, and choose
  -- `L(E) := L₀.map (T ^ (Classical.choose hE).1)` for `E ∈ bundleOrbit σ β D₀`.
  let Ξ := scaleSecondEquiv σ (β ^ (q + 1))
  let Ψ := bruckKernelMap σ β
  let T : (K × K) ≃ₗ[F] (K × K) := Ψ * Ξ
  have hcomm_ΨΞ : Commute Ψ Ξ := LinearEquiv.ext fun v ↦
    (scaleSecondEquiv_comm_bruckKernelMap σ (β ^ (q + 1)) β v).symm
  have hT_apply : ∀ (n : ℕ) (v : K × K),
      (T ^ n) v = (β.1 ^ n * v.1, β.1 ^ (n * (q + 2)) * v.2) := by
    intro n v
    rw [hcomm_ΨΞ.mul_pow, mul_apply_eq_comp]
    have hΞn : ∀ (m : ℕ) (w : K × K), (Ξ ^ m) w = (w.1, (β.1 ^ (q + 1)) ^ m * w.2) := by
      intro m
      induction m with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [pow_succ', mul_apply_eq_comp, ih]
        ext <;> simp [Ξ, scaleSecondEquiv_apply, pow_succ', mul_assoc]
    rw [hΞn, bruckKernelMap_pow_apply]
    ext
    · rfl
    · dsimp only
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 1; ring
  have hΞ_map_jLine : ∀ (i : ℕ) (z : OnePoint K),
      (jLine σ z).map ((Ξ ^ i).toLinearMap) =
        jLine σ (((bundleCyclicGen σ β ^ i).1.pointEquiv z)) := by
    intro i
    induction i with
    | zero => intro z; simp; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', ← submodule_map_mul_eq, ih, scaleSecondEquiv_map_jLine,
        pow_succ' (bundleCyclicGen σ β) n]
      rfl
  have hT_map_jLine : ∀ (i : ℕ) (z : OnePoint K),
      (jLine σ z).map ((T ^ i).toLinearMap) =
        jLine σ (((bundleCyclicGen σ β ^ i).1.pointEquiv z)) := by
    intro i z
    rw [hcomm_ΨΞ.mul_pow, ← submodule_map_mul_eq, hΞ_map_jLine]
    have hΨ_pow : ∀ (m : ℕ) (w : OnePoint K),
        (jLine σ w).map ((Ψ ^ m).toLinearMap) = jLine σ w := by
      intro m
      induction m with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [pow_succ', ← submodule_map_mul_eq, ih, bruckKernelMap_preserves_jLine]
    exact hΨ_pow i _
  let L : CircleGeometry.MiquelianCircle σ → Submodule F (K × K) :=
    fun E ↦ if hE : E ∈ bundleOrbit σ β D₀ then
      L₀.map ((T ^ (Classical.choose hE).1).toLinearMap) else L₀
  have hL_opp : ∀ E ∈ bundleOrbit σ β D₀,
      L E ∈ Projectivization.oppositeRegulus (jLine σ '' E.1) := by
    intro E hE
    simp only [L, hE, ↓reduceDIte]
    set i := (Classical.choose hE).1
    have hEi : ((bundleCyclicGen σ β ^ i).1.circleEquiv D₀) = E := Classical.choose_spec hE
    have himg_E : (Submodule.map (T ^ i).toLinearMap) '' (jLine σ '' D₀.1) = jLine σ '' E.1 := by
      rw [← hEi]
      ext U
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [hT_map_jLine]
        refine ⟨(bundleCyclicGen σ β ^ i).1.pointEquiv z, ?_, rfl⟩
        rw [circleEquiv_set_eq (bundleCyclicGen σ β ^ i) D₀]
        exact ⟨z, hz, rfl⟩
      · rintro ⟨_, hz, rfl⟩
        rw [circleEquiv_set_eq (bundleCyclicGen σ β ^ i) D₀] at hz
        rcases hz with ⟨z, hz, rfl⟩
        exact ⟨jLine σ z, ⟨z, hz, rfl⟩, hT_map_jLine i z⟩
    rw [Projectivization.mem_oppositeRegulus_iff] at hL₀_opp ⊢
    refine ⟨((T ^ i).finrank_map_eq L₀).trans hL₀_opp.1, ?_⟩
    rw [← himg_E]
    rintro _ ⟨U, hU, rfl⟩ hdisj
    apply hL₀_opp.2 U hU
    rw [Submodule.disjoint_def] at hdisj ⊢
    intro v hvL hvU
    exact (T ^ i).injective (by
      rw [map_zero]
      exact hdisj ((T ^ i) v) ⟨v, hvL, rfl⟩ ⟨v, hvU, rfl⟩)
  -- Step 3: Show `⋃ E ∈ bundleOrbit σ β D₀, bruckHalfRegulus σ β (L E)` equals
  -- `{ L₀.map (T ^ n.1) : n ∈ Fin ((q^2 - 1) / 2) }`.
  let N_half := (q ^ 2 - 1) / 2
  let repLine : Fin N_half → Submodule F (K × K) := fun n ↦ L₀.map ((T ^ n.1).toLinearMap)
  have hunion_eq : (⋃ E ∈ bundleOrbit σ β D₀, bruckHalfRegulus σ β (L E)) = Set.range repLine := by
    have hcongr : (⋃ E ∈ bundleOrbit σ β D₀, bruckHalfRegulus σ β (L E)) =
        ⋃ (E) (hE : E ∈ bundleOrbit σ β D₀), bruckHalfRegulus σ β
          (L₀.map ((T ^ (Classical.choose hE).1).toLinearMap)) :=
      Set.iUnion₂_congr fun E hE ↦ by simp only [L, hE, ↓reduceDIte]
    rw [hcongr]
    exact bundleOrbit_11b_union_eq hσ hodd hβ b hd hNest.2 r
  -- Step 4: Pairwise disjointness of `repLine n` for `n : Fin N_half` (core quadratic-character
  -- contradiction from Theorem 6.3).
  have hdisj_zero : ∀ n : ℕ, 0 < n → n < N_half →
      Disjoint L₀ (L₀.map ((T ^ n).toLinearMap)) :=
    bundleOrbit_11b_repLine_disjoint hσ hodd hβ b s₀ hs₀0 hs₀ r hr_norm
  have hrep_inj : Function.Injective repLine := by
    intro i j hij
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (not_le.mp hle).le).symm
    by_cases heq : i.1 = j.1
    · exact Fin.ext heq
    · exfalso
      have hdiff_pos : 0 < j.1 - i.1 := by omega
      have hdiff_lt : j.1 - i.1 < N_half := by omega
      have hdisj := hdisj_zero (j.1 - i.1) hdiff_pos hdiff_lt
      have hmap_eq : L₀.map ((T ^ (j.1 - i.1)).toLinearMap) = L₀ := by
        dsimp only [repLine] at hij
        have hj_decomp : j.1 = i.1 + (j.1 - i.1) := by omega
        rw [hj_decomp, pow_add] at hij
        have hij' :
            (L₀.map ((T ^ (j.1 - i.1)).toLinearMap)).map (T ^ i.1).toLinearMap =
              L₀.map (T ^ i.1).toLinearMap :=
          (submodule_map_mul_eq L₀ (T ^ i.1) (T ^ (j.1 - i.1))).trans hij.symm
        ext v
        simp only [Submodule.mem_map, LinearEquiv.coe_coe] at hij' ⊢
        refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
        · have : (T ^ i.1) v ∈ (L₀.map ((T ^ (j.1 - i.1)).toLinearMap)).map (T ^ i.1).toLinearMap :=
            ⟨v, hv, rfl⟩
          rw [hij'] at this
          rcases this with ⟨u, hu, huv⟩
          exact (T ^ i.1).injective huv ▸ hu
        · have : (T ^ i.1) v ∈ L₀.map (T ^ i.1).toLinearMap := ⟨v, hv, rfl⟩
          rw [← hij'] at this
          rcases this with ⟨u, hu, huv⟩
          exact (T ^ i.1).injective huv ▸ hu
      rw [hmap_eq, disjoint_self] at hdisj
      have hfin : Module.finrank F L₀ = 2 := hL₀_opp.1
      rw [hdisj, finrank_bot] at hfin
      omega
  -- Step 5: Assemble the spread `(S \ ⋃_{E ∈ D₀^H} J'' E) ∪ Set.range repLine` of `PG(3, q)`.
  refine ⟨hNest.1, β, hβ, L, hL_opp, ?_⟩
  rw [hunion_eq]
  let S_rem := desarguesianSpread σ \ (⋃ E ∈ bundleOrbit σ β D₀, jLine σ '' E.1)
  have hS_rem_sub : S_rem ⊆ desarguesianSpread σ := Set.sdiff_subset
  have hrep_dim : ∀ M ∈ Set.range repLine, Module.finrank F M = 2 := by
    rintro _ ⟨n, rfl⟩
    exact (T ^ n.1).finrank_map_eq L₀ ▸ hL₀_opp.1
  have hrep_disj : (Set.range repLine).Pairwise Disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg repLine h)
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this j i hne.symm hij.symm (not_le.mp hle).le).symm
    have hdiff_pos : 0 < j.1 - i.1 := by omega
    have hdiff_lt : j.1 - i.1 < N_half := by omega
    have hdisj := hdisj_zero (j.1 - i.1) hdiff_pos hdiff_lt
    rw [Submodule.disjoint_def] at hdisj ⊢
    intro v hvi hvj
    rcases hvi with ⟨u, hu, rfl⟩
    rcases hvj with ⟨w, hw, hwu⟩
    have hj_decomp : j.1 = i.1 + (j.1 - i.1) := by omega
    rw [hj_decomp, pow_add] at hwu
    change (T ^ i.1) ((T ^ (j.1 - i.1)) w) = (T ^ i.1) u at hwu
    have hu_eq : u = (T ^ (j.1 - i.1)) w := (T ^ i.1).injective hwu.symm
    have hu_zero : u = 0 := hdisj u hu ⟨w, hw, hu_eq.symm⟩
    rw [hu_zero, map_zero]
  have hcross_disj : ∀ U ∈ S_rem, ∀ M ∈ Set.range repLine, Disjoint U M := by
    rintro U ⟨⟨z, rfl⟩, hnot⟩ _ ⟨n, rfl⟩
    have hM_in : repLine n ∈ ⋃ E ∈ bundleOrbit σ β D₀,
        Projectivization.oppositeRegulus (jLine σ '' E.1) := by
      have hmem : repLine n ∈ Set.range repLine := ⟨n, rfl⟩
      rw [← hunion_eq, Set.mem_iUnion] at hmem
      rcases hmem with ⟨E, hE_mem⟩
      rw [Set.mem_iUnion] at hE_mem
      rcases hE_mem with ⟨hE, j, hj_eq⟩
      rw [hj_eq]
      refine Set.mem_iUnion.mpr ⟨E, Set.mem_iUnion.mpr ⟨hE, ?_⟩⟩
      have hLE := hL_opp E hE
      rw [Projectivization.mem_oppositeRegulus_iff] at hLE ⊢
      refine ⟨by rw [(Ψ ^ (2 * j)).finrank_map_eq]; exact hLE.1, ?_⟩
      rintro _ ⟨w, hw, rfl⟩ hdisj
      apply hLE.2 (jLine σ w) ⟨w, hw, rfl⟩
      rw [Submodule.disjoint_def] at hdisj ⊢
      intro v hvL hvJ
      have hpow_j : ∀ m : ℕ, (jLine σ w).map ((Ψ ^ m).toLinearMap) = jLine σ w := by
        intro m; induction m with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', ← submodule_map_mul_eq, ih, bruckKernelMap_preserves_jLine]
      have hvJ' : (Ψ ^ (2 * j)) v ∈ jLine σ w := by
        rw [← hpow_j (2 * j)]; exact ⟨v, hvJ, rfl⟩
      exact (Ψ ^ (2 * j)).injective (by
        rw [map_zero]
        exact hdisj ((Ψ ^ (2 * j)) v) ⟨v, hvL, rfl⟩ hvJ')
    rw [Set.mem_iUnion] at hM_in
    rcases hM_in with ⟨E, hE_in⟩
    rw [Set.mem_iUnion] at hE_in
    rcases hE_in with ⟨hE, hM_opp⟩
    -- Every nonzero vector of `M` lies in `⋃_{w ∈ E} jLine σ w`, and `z ∉ E`.
    have hz_notE : z ∉ E.1 :=
      fun hzE ↦ hnot (Set.mem_iUnion.mpr ⟨E, Set.mem_iUnion.mpr ⟨hE, ⟨z, hzE, rfl⟩⟩⟩)
    have hE_reg : Projectivization.IsRegulus 2 (jLine σ '' E.1) :=
      (jLine_image_isRegulus_iff hσ E.1).mpr E.2
    rw [Submodule.disjoint_def]
    intro v hvU hvM
    by_contra hv_ne
    have hv_cov := Projectivization.biUnion_oppositeRegulus_eq hE_reg
    have hv_in_opp :
        v ∈ ⋃ L ∈ Projectivization.oppositeRegulus (jLine σ '' E.1), (L : Set (K × K)) :=
      Set.mem_iUnion.mpr ⟨repLine n, Set.mem_iUnion.mpr ⟨hM_opp, hvM⟩⟩
    rw [hv_cov] at hv_in_opp
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hv_in_opp
    rcases hv_in_opp with ⟨_, ⟨w, hwE, rfl⟩, hvJ⟩
    have hwz : w ≠ z := fun h ↦ hz_notE (h ▸ hwE)
    exact hv_ne ((Submodule.disjoint_def.mp (disjoint_jLine σ hwz)) v hvJ hvU)
  have hpartial : Projectivization.IsPartialSpread 2 (S_rem ∪ Set.range repLine) := by
    refine ⟨?_, ?_⟩
    · rintro U (hU | hU)
      · exact (isSpread_desarguesianSpread hσ).1.1 _ (hS_rem_sub hU)
      · exact hrep_dim U hU
    · intro U₁ hU₁ U₂ hU₂ hne
      rcases hU₁ with h1 | h1 <;> rcases hU₂ with h2 | h2
      · exact (isSpread_desarguesianSpread hσ).1.2 (hS_rem_sub h1) (hS_rem_sub h2) hne
      · exact hcross_disj U₁ h1 U₂ h2
      · exact (hcross_disj U₂ h2 U₁ h1).symm
      · exact hrep_disj h1 h2 hne
  refine (Projectivization.isSpread_iff_ncard_mul_eq hpartial).mpr ?_
  -- Count `S_rem.ncard + (Set.range repLine).ncard = q ^ 2 + 1`.
  have hS_rem_disj_rep : Disjoint S_rem (Set.range repLine) := by
    rw [Set.disjoint_left]
    intro U hU1 hU2
    have hdisj := hcross_disj U hU1 U hU2
    rw [disjoint_self] at hdisj
    have hfin := hrep_dim U hU2
    rw [hdisj, finrank_bot] at hfin
    omega
  have hrem_sub : (⋃ E ∈ bundleOrbit σ β D₀, jLine σ '' E.1) ⊆ desarguesianSpread σ := by
    intro U hU
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hU
    rcases hU with ⟨E, _, z, _, rfl⟩
    exact ⟨z, rfl⟩
  have hS_card : (desarguesianSpread σ).ncard = q ^ 2 + 1 := by
    rw [desarguesianSpread_def, Set.ncard_range_of_injective (jLine_injective σ)]
    change Nat.card (Option K) = q ^ 2 + 1
    have hpunit : Nat.card PUnit.{1} = 1 := Nat.card_unique
    rw [Nat.card_congr (Equiv.optionEquivSumPUnit K), Nat.card_sum, hpunit, hcardK]
  have hrem_card : (⋃ E ∈ bundleOrbit σ β D₀, jLine σ '' E.1).ncard = N_half := by
    have hpts_eq : (⋃ E ∈ bundleOrbit σ β D₀, jLine σ '' E.1) =
        jLine σ '' nestPoints σ (bundleOrbit σ β D₀) := by
      ext U
      simp only [Set.mem_iUnion, Set.mem_image, mem_nestPoints_iff]
      constructor
      · rintro ⟨E, hE, z, hzE, rfl⟩
        exact ⟨z, ⟨E, hE, hzE⟩, rfl⟩
      · rintro ⟨z, ⟨E, hE, hzE⟩, rfl⟩
        exact ⟨E, hE, z, hzE, rfl⟩
    rw [hpts_eq, Set.ncard_image_of_injective _ (jLine_injective σ)]
    have h2mul := hNest.two_mul_ncard_nestPoints hσ
    have hq_eq : Nat.card ↥(CircleGeometry.miquelianSubfield σ) = q := rfl
    rw [hq_eq] at h2mul
    have h2eq : 2 * (nestPoints σ (bundleOrbit σ β D₀)).ncard = 2 * N_half := by
      calc 2 * (nestPoints σ (bundleOrbit σ β D₀)).ncard = (q - 1) * (q + 1) := h2mul
        _ = q ^ 2 - 1 := by zify [hq2_ge1, hq1_le]; ring
        _ = 2 * N_half := hN_half_mul.symm
    omega
  have hS_rem_card : S_rem.ncard = q ^ 2 + 1 - N_half := by
    have hdiff := Set.ncard_sdiff hrem_sub (Set.toFinite _)
    dsimp only [S_rem]
    rw [hdiff, hS_card, hrem_card]
  have hrep_card : (Set.range repLine).ncard = N_half := by
    rw [Set.ncard_range_of_injective hrep_inj, Nat.card_fin]
  have hunion_card : (S_rem ∪ Set.range repLine).ncard = q ^ 2 + 1 := by
    rw [Set.ncard_union_eq hS_rem_disj_rep (Set.toFinite _) (Set.toFinite _),
      hS_rem_card, hrep_card]
    have hle : N_half ≤ q ^ 2 := by omega
    omega
  have hF_card : Fintype.card F = q := (Nat.card_eq_fintype_card).symm
  have hfinrank : Module.finrank F (K × K) = 4 := by
    rw [Module.finrank_prod, hσ.finrank_eq_two]
  rw [hunion_card, hF_card, hfinrank]
  have hq4_ge1 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq_pos
  zify [hq4_ge1, hq2_ge1]
  ring

/-- **Theorem 6.3** (Section 6): let $D$ be a purely secant circle to
the $\{0, \infty\}$-bundle $B$ ($q$ odd) whose $H$-orbit forms a $(q - 1)$-nest. Then $D^H$ is
Bruck replaceable. -/
theorem isBruckReplaceableNest_bundleOrbit [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    {D : CircleGeometry.MiquelianCircle σ} (hD : IsPurelySecantToBundle σ D)
    (hNest : IsTNest σ (bundleOrbit σ β D) (Nat.card (CircleGeometry.miquelianSubfield σ) - 1)) :
    IsBruckReplaceableNest σ (bundleOrbit σ β D) := by
  obtain ⟨dU, b, hd, s₀, hs₀0, hs₀, hγD_eq⟩ :=
    (bundleOrbit_isTNest_iff hσ hodd hβ hD).mp hNest
  have hbase := isBruckReplaceableNest_bundleOrbit_11b hσ hodd hβ b hd s₀ hs₀0 hs₀
  rw [← hγD_eq, bundleOrbit_affPGL_zero] at hbase
  exact isBruckReplaceableNest_of_affPGL_zero dU hbase

end ReplaceabilityAndCompanions

end Papers.arxiv_2610_05514
