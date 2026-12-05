module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.PlanarNormalMap
public import PaperLib.Analysis.BrouwerDegree.Basic
import Papers.arxiv_2604_20988.PiecewiseSmooth

/-!
# Robinson's Normal-Map Homeomorphism Theorem

Proves Robinson's conic and general polyhedral normal-map global homeomorphism theorems
(Robinson 1992, Theorem 4.3) and computes the Brouwer degree of a coherently oriented conic normal
map, under standard Lean axioms (`ch4.tex`).

## Main declarations

- `Papers.arxiv_2604_20988.normalMap_polyhedralCone_bijective_of_coherent`: global homeomorphism,
  coercivity, and Brouwer degree `±1` for coherently oriented conic linear normal maps.
- `Papers.arxiv_2604_20988.normalMap_polyhedral_bijective_of_coherent`: Robinson's normal-map
  global homeomorphism theorem for general nonempty polyhedral convex sets.
-/

public section

open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2604_20988

private abbrev EU (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev pCone {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) : Set E := {u | ∀ i, inner ℝ (a i) u ≤ 0}
private abbrev IsCoh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (s : ℝ) : Prop :=
  ∀ (ξ : E) (L : E →L[ℝ] E), HasFDerivAt f L ξ → 0 < s * LinearMap.det L.toLinearMap
private abbrev IsHomeo {E : Type*} [TopologicalSpace E] [Nonempty E] (f : E → E) : Prop :=
  Function.Bijective f ∧ Continuous (Function.invFun f)

private noncomputable abbrev coneProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) : E → E :=
  GameTheory.hilbertProjection (pCone a) ⟨0, fun _ ↦ by simp⟩
    (isClosed_polyhedral a (fun _ ↦ 0)).isComplete (convex_polyhedral a (fun _ ↦ 0))

private noncomputable abbrev coneMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) : E → E :=
  linearNormalMap (pCone a) ⟨0, fun _ ↦ by simp⟩
    (isClosed_polyhedral a (fun _ ↦ 0)).isComplete (convex_polyhedral a (fun _ ↦ 0)) M

private lemma coneMap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) (ξ : E) :
    coneMap a M ξ = M (coneProj a ξ) + ξ - coneProj a ξ := rfl

private lemma coneProj_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (ξ : E) : coneProj a ξ ∈ pCone a :=
  GameTheory.hilbertProjection_mem _ _ _ _ ξ

private lemma eq_coneProj_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) {ξ y : E} :
    y = coneProj a ξ ↔ y ∈ pCone a ∧ ∀ z ∈ pCone a, inner ℝ (ξ - y) (z - y) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff _ _ _

private lemma coneProj_le_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (ξ : E) {w : E} (hw : w ∈ pCone a) :
    inner ℝ (ξ - coneProj a ξ) (w - coneProj a ξ) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero _ _ _ ξ hw

private lemma coneMap_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    coneMap a M (t • ξ) = t • coneMap a M ξ :=
  linearNormalMap_polyhedralCone_smul a _ _ _ M ht ξ

private lemma coneMap_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) : coneMap a M 0 = 0 :=
  linearNormalMap_polyhedralCone_zero a _ _ _ M

private lemma coneProj_exists_finite_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ℓ : ℕ} (a : Fin ℓ → E) :
    ∃ (r : ℕ) (P : Fin r → (E →L[ℝ] E)), ∀ ξ : E, ∃ k : Fin r, coneProj a ξ = P k ξ :=
  hilbertProjection_polyhedralCone_exists_finite_linear a _ _ _

/-! ### 1. Inductive Reductions, Conic Homeomorphism Theorem, and Brouwer Degree -/
section ConicHomeomorphism
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable abbrev oP (V : Submodule ℝ E) := V.orthogonalProjectionOnto
private noncomputable abbrev sP (V : Submodule ℝ E) := V.starProjection

private lemma oP_self {V : Submodule ℝ E} (x : V) : oP V (x : E) = x :=
  Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.2)
private lemma oP_orth_left {V : Submodule ℝ E} (w : Vᗮ) : oP V (w : E) = 0 := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := V) (w : E)
  rw [Submodule.starProjection_eq_self_iff.mpr w.2] at h
  exact Subtype.ext (add_right_cancel (b := (w : E)) (by simpa [zero_add] using h))
private lemma oP_orth_right {V : Submodule ℝ E} (v : V) : oP Vᗮ (v : E) = 0 := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := V) (v : E)
  rw [Submodule.starProjection_eq_self_iff.mpr v.2] at h
  exact Subtype.ext (add_left_cancel (a := (v : E)) (by
    change (v : E) + sP Vᗮ v.1 = v.1 + 0; rw [add_zero]; exact h))

private lemma isHomeo_comp_equiv {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [Nonempty X] [Nonempty Y] (e₁ : X ≃ₜ Y) (e₂ : Z ≃ₜ W)
    {f : Y → Z} (hf : Function.Bijective f ∧ Continuous (Function.invFun f)) :
    Function.Bijective (e₂ ∘ f ∘ e₁) ∧ Continuous (Function.invFun (e₂ ∘ f ∘ e₁)) := by
  have hbij : Function.Bijective (e₂ ∘ f ∘ e₁) := e₂.bijective.comp (hf.1.comp e₁.bijective)
  have hinv : Function.invFun (e₂ ∘ f ∘ e₁) = e₁.symm ∘ Function.invFun f ∘ e₂.symm :=
    funext fun w ↦ hbij.1 (by
      rw [Function.rightInverse_invFun hbij.2]; dsimp only [Function.comp_apply]
      rw [e₁.apply_symm_apply, Function.rightInverse_invFun hf.1.2, e₂.apply_symm_apply])
  exact ⟨hbij, hinv ▸ e₁.symm.continuous.comp (hf.2.comp e₂.symm.continuous)⟩

private lemma eventually_affine_of_hasFDerivAt_coneMap {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E)
    {z₀ : E} {T : E →L[ℝ] E} (hfd : HasFDerivAt (coneMap a M) T z₀) :
    ∃ δ > 0, ∀ z ∈ ball z₀ δ, coneMap a M z = coneMap a M z₀ + T (z - z₀) := by
  rcases linearNormalMap_polyhedral_local_criticalCone a (fun _ ↦ 0) M ⟨0, fun _ ↦ by simp⟩
      (isClosed_polyhedral a (fun _ ↦ 0)).isComplete (convex_polyhedral a (fun _ ↦ 0)) z₀ with
    ⟨_, a₀, δ, hδ, _, hF_loc, _⟩
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  change linearNormalMap (pCone a) _ _ _ M z = linearNormalMap (pCone a) _ _ _ M z₀ + T (z - z₀)
  rw [hF_loc z hz]; congr 1
  set h := z - z₀; have hh : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, h] using hz
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (Papers.arxiv_2604_20988.HasFDerivAt.hasDirDerivAt hfd h)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hmem : z₀ + t • h ∈ ball z₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1.le]; nlinarith [norm_nonneg h, ht.2]
  have hloc_t : coneMap a M (z₀ + t • h) = coneMap a M z₀ + coneMap a₀ M (z₀ + t • h - z₀) :=
    hF_loc (z₀ + t • h) hmem
  rw [hloc_t, add_sub_cancel_left, add_sub_cancel_left,
    coneMap_smul a₀ M ht.1.le h, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]

private lemma triangular_normalMap_reduction (V : Submodule ℝ E) {ℓ : ℕ} (a'' : Fin ℓ → Vᗮ)
    (M'' : Vᗮ →L[ℝ] Vᗮ) (φ : Vᗮ →L[ℝ] V) (G : E → E) (s' : ℝ)
    (hG : ∀ ξ : E, G ξ = (oP V ξ : E) + (φ (coneProj a'' (oP Vᗮ ξ)) : E) +
      ((coneMap a'' M'' (oP Vᗮ ξ) : Vᗮ) : E))
    (hG_coh : IsCoh G s') :
    IsCoh (coneMap a'' M'') s' ∧ (IsHomeo (coneMap a'' M'') → IsHomeo G) := by
  constructor
  · intro z₀ B hfdB
    rcases eventually_affine_of_hasFDerivAt_coneMap a'' M'' hfdB with ⟨δ, hδ, haff⟩
    rcases coneProj_exists_finite_linear a'' with ⟨r, P, hPcov⟩
    rcases exists_mem_interior_closed_cover
        (fun k ↦ isClosed_eq (GameTheory.continuous_hilbertProjection _ _ _ _) (P k).continuous)
        isOpen_ball ⟨z₀, mem_ball_self hδ⟩ (fun z _ ↦ Set.mem_iUnion.mpr (hPcov z)) with
      ⟨k, z₁, hz₁B, hz₁int⟩
    have hproj_fd : HasFDerivAt (coneProj a'') (P k) z₁ := (P k).hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hz₁int) fun _ h ↦ interior_subset h)
    have hF_fd : HasFDerivAt (coneMap a'' M'') B z₁ :=
      ((B.hasFDerivAt.comp z₁ ((ContinuousLinearMap.id ℝ Vᗮ).hasFDerivAt.sub_const z₀)).const_add
        (coneMap a'' M'' z₀)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₁B) haff)
    let T : E →L[ℝ] E := sP V + V.subtypeL.comp (φ.comp ((P k).comp (oP Vᗮ))) +
      Vᗮ.subtypeL.comp (B.comp (oP Vᗮ))
    have hG_fd : HasFDerivAt G T (z₁ : E) := by
      have hpW_z1 : oP Vᗮ (z₁ : E) = z₁ := oP_self z₁
      exact (((sP V).hasFDerivAt.add ((V.subtypeL.comp φ).hasFDerivAt.comp (z₁ : E)
        ((hpW_z1 ▸ hproj_fd).comp (z₁ : E) (oP Vᗮ).hasFDerivAt))).add
        (Vᗮ.subtypeL.hasFDerivAt.comp (z₁ : E)
          ((hpW_z1 ▸ hF_fd).comp (z₁ : E) (oP Vᗮ).hasFDerivAt))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ξ ↦ by
          simp only [Pi.add_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
            Submodule.coe_subtypeL, Submodule.coe_subtype]; exact hG ξ)
    have hdetT : LinearMap.det T.toLinearMap = LinearMap.det B.toLinearMap := by
      refine det_block_triangular_orth V T B (fun y hy ↦ ?_) (fun z ↦ ?_)
      · have h0 : oP Vᗮ y = 0 := oP_orth_right (V := V) ⟨y, hy⟩
        simp [T, sP, Submodule.starProjection_eq_self_iff.mpr hy, h0]
      · have hpVz : sP V z.1 = 0 := congrArg Subtype.val (oP_orth_left z)
        have hTval : T z.1 = (φ (P k z) : E) + (B z : E) := by
          simp only [T, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
            Submodule.coe_subtypeL, Submodule.coe_subtype, hpVz, zero_add, oP_self]
        rw [hTval, map_add, oP_orth_right (V := V) (φ (P k z)), zero_add, oP_self (B z)]
    rw [← hdetT]; exact hG_coh (z₁ : E) T hG_fd
  · rintro ⟨hbij, hinv_cont⟩
    let Ginv : E → E := fun u ↦ (oP V u : E) -
      (φ (coneProj a'' (Function.invFun (coneMap a'' M'') (oP Vᗮ u))) : E) +
      ((Function.invFun (coneMap a'' M'') (oP Vᗮ u) : Vᗮ) : E)
    have hleft : Function.LeftInverse Ginv G := fun ξ ↦ by
      have hW : oP Vᗮ (G ξ) = coneMap a'' M'' (oP Vᗮ ξ) := by
        rw [hG ξ, map_add, map_add, oP_orth_right, oP_orth_right, zero_add, zero_add, oP_self]
      have hV : oP V (G ξ) = oP V ξ + φ (coneProj a'' (oP Vᗮ ξ)) := by
        rw [hG ξ, map_add, map_add, oP_orth_left, add_zero, oP_self, oP_self]
      dsimp only [Ginv]; rw [hW, Function.leftInverse_invFun hbij.1, hV, Submodule.coe_add]
      calc (oP V ξ : E) + (φ _ : E) - (φ _ : E) + (oP Vᗮ ξ : E) = sP V ξ + sP Vᗮ ξ := by abel
        _ = ξ := Submodule.starProjection_add_starProjection_orthogonal ξ
    have hright : Function.RightInverse Ginv G := fun u ↦ by
      set z := Function.invFun (coneMap a'' M'') (oP Vᗮ u)
      have hW : oP Vᗮ (Ginv u) = z := by
        dsimp only [Ginv]; rw [map_add, map_sub, oP_orth_right, oP_orth_right, sub_zero,
          zero_add, oP_self]
      have hV : oP V (Ginv u) = oP V u - φ (coneProj a'' z) := by
        dsimp only [Ginv]; rw [map_add, map_sub, oP_orth_left, add_zero, oP_self, oP_self]
      rw [hG (Ginv u), hW, hV, Submodule.coe_sub, Function.rightInverse_invFun hbij.2]
      calc (oP V u : E) - (φ _ : E) + (φ _ : E) + (oP Vᗮ u : E) = sP V u + sP Vᗮ u := by abel
        _ = u := Submodule.starProjection_add_starProjection_orthogonal u
    have hGbij : Function.Bijective G := ⟨hleft.injective, hright.surjective⟩
    have hGinv_eq : Function.invFun G = Ginv :=
      funext fun u ↦ hGbij.1 (by rw [Function.rightInverse_invFun hGbij.2, hright u])
    have hc2 := hinv_cont.comp (oP Vᗮ).continuous
    exact ⟨hGbij, hGinv_eq ▸ (((V.subtypeL.continuous.comp (oP V).continuous).sub
      (V.subtypeL.continuous.comp (φ.continuous.comp
        ((GameTheory.continuous_hilbertProjection _ _ _ _).comp hc2)))).add
      (Vᗮ.subtypeL.continuous.comp hc2))⟩

private lemma lineality_step {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) (s : ℝ)
    (hcoh : IsCoh (coneMap a M) s) (hL : ∃ v : E, v ≠ 0 ∧ ∀ i, inner ℝ (a i) v = 0)
    (hSubIH : ∀ (V : Submodule ℝ E), V ≠ ⊥ → ∀ (a'' : Fin ℓ → Vᗮ) (M'' : Vᗮ →L[ℝ] Vᗮ),
      IsCoh (coneMap a'' M'') 1 → IsHomeo (coneMap a'' M'')) : IsHomeo (coneMap a M) := by
  rcases hL with ⟨v, hvne, hv0⟩
  let L : Submodule ℝ E :=
    { carrier := {u | ∀ i, inner ℝ (a i) u = 0}
      add_mem' := fun hx hy i ↦ by rw [inner_add_right, hx i, hy i, add_zero]
      zero_mem' := fun _ ↦ inner_zero_right _
      smul_mem' := fun _ _ hx i ↦ by rw [real_inner_smul_right, hx i, mul_zero] }
  have hLne : L ≠ ⊥ := fun hbot ↦ hvne ((Submodule.mem_bot ℝ).mp (hbot ▸ hv0))
  let a'' : Fin ℓ → Lᗮ := fun i ↦ oP Lᗮ (a i)
  have ha''_coe : ∀ i, (a'' i : E) = a i := fun i ↦ Submodule.starProjection_eq_self_iff.mpr
    ((Submodule.mem_orthogonal L (a i)).mpr fun _ hy ↦ by rw [real_inner_comm]; exact hy i)
  have hproj_split : ∀ ξ : E, coneProj a ξ = (oP L ξ : E) + ((coneProj a'' (oP Lᗮ ξ) : Lᗮ) : E) :=
    fun ξ ↦ by
      symm; rw [eq_coneProj_iff]; set z₀ : Lᗮ := coneProj a'' (oP Lᗮ ξ)
      refine ⟨fun i ↦ by
        rw [inner_add_right, (oP L ξ).2 i, zero_add, ← ha''_coe i]
        exact coneProj_mem a'' (oP Lᗮ ξ) i, fun w hw ↦ ?_⟩
      have hwOrth : oP Lᗮ w ∈ pCone a'' := fun i ↦ by
        change inner ℝ (a'' i : E) (sP Lᗮ w) ≤ 0
        have hi := hw i
        rw [← Submodule.starProjection_add_starProjection_orthogonal (K := L) w, inner_add_right,
          show inner ℝ (a i) (sP L w) = 0 from (oP L w).2 i, zero_add] at hi
        rwa [ha''_coe i]
      have h1 : ξ - ((oP L ξ : E) + (z₀ : E)) = ((oP Lᗮ ξ - z₀ : Lᗮ) : E) := by
        rw [Submodule.coe_sub]; change ξ - (sP L ξ + z₀.1) = sP Lᗮ ξ - z₀.1
        calc ξ - (sP L ξ + z₀.1) = (sP L ξ + sP Lᗮ ξ) - (sP L ξ + z₀.1) := by
              rw [Submodule.starProjection_add_starProjection_orthogonal]
          _ = sP Lᗮ ξ - z₀.1 := by abel
      have h2 : w - ((oP L ξ : E) + (z₀ : E)) =
          ((oP L w - oP L ξ : L) : E) + ((oP Lᗮ w - z₀ : Lᗮ) : E) := by
        rw [Submodule.coe_sub, Submodule.coe_sub]
        change w - (sP L ξ + z₀.1) = (sP L w - sP L ξ) + (sP Lᗮ w - z₀.1)
        calc w - (sP L ξ + z₀.1) = (sP L w + sP Lᗮ w) - (sP L ξ + z₀.1) := by
              rw [Submodule.starProjection_add_starProjection_orthogonal]
          _ = (sP L w - sP L ξ) + (sP Lᗮ w - z₀.1) := by abel
      have horth0 : inner ℝ ((oP Lᗮ ξ - z₀ : Lᗮ) : E) ((oP L w - oP L ξ : L) : E) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal L _).mp (oP Lᗮ ξ - z₀).2 _ (oP L w - oP L ξ).2
      rw [h1, h2, inner_add_right, horth0, zero_add]
      exact coneProj_le_zero a'' (oP Lᗮ ξ) hwOrth
  have hpointed'' : ∀ z : Lᗮ, z ∈ pCone a'' → -z ∈ pCone a'' → z = 0 := fun z hz1 hz2 ↦ by
    have hzL : (z : E) ∈ L := fun i ↦ by
      have h1 : inner ℝ (a i) (z : E) ≤ 0 := by rw [← ha''_coe i]; exact hz1 i
      have h2 : inner ℝ (a i) (-(z : E)) ≤ 0 := by rw [← ha''_coe i]; exact hz2 i
      rw [inner_neg_right] at h2; linarith
    exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal L (z : E)).mp z.2 _ hzL))
  rcases exists_strict_polar_of_pointed (isClosed_polyhedral a'' (fun _ ↦ 0))
    (convex_polyhedral a'' (fun _ ↦ 0)) (fun _ ht _ hz i ↦ by
      rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht (hz i))
    hpointed'' with ⟨p, δ, hδ, _, hpolar⟩
  let A₀ : E →L[ℝ] E := M.comp (sP L) + sP Lᗮ
  have hA₀_det : 0 < s * LinearMap.det A₀.toLinearMap := by
    have hpU : (p : E) ∈ oP Lᗮ ⁻¹' ball p (δ / 2) := by
      simp only [Set.mem_preimage, oP_self p]; exact mem_ball_self (by linarith)
    refine hcoh (p : E) A₀ (A₀.hasFDerivAt.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isOpen_ball.preimage (oP Lᗮ).continuous).mem_nhds hpU) fun ξ hξ ↦ ?_))
    have hproj0 : coneProj a'' (oP Lᗮ ξ) = 0 := by
      symm; rw [eq_coneProj_iff]
      exact ⟨fun _ ↦ by simp, fun w hw ↦ by simpa using hpolar (oP Lᗮ ξ) hξ w hw⟩
    rw [coneMap_eq, hproj_split ξ, hproj0, Submodule.coe_zero, add_zero]
    calc M (sP L ξ) + ξ - sP L ξ = M (sP L ξ) + (sP L ξ + sP Lᗮ ξ) - sP L ξ := by
          rw [Submodule.starProjection_add_starProjection_orthogonal]
      _ = A₀ ξ := by simp only [A₀, FunLike.coe_add, Pi.add_apply,
          ContinuousLinearMap.comp_apply]; abel
  rcases continuousLinearEquiv_of_det_ne_zero A₀ (fun h0 ↦ by
    rw [h0, mul_zero] at hA₀_det; linarith) with ⟨eA₀, heA₀⟩
  let G : E → E := fun ξ ↦ eA₀.symm (coneMap a M ξ)
  let M'' : Lᗮ →L[ℝ] Lᗮ := (oP Lᗮ).comp (eA₀.symm.toContinuousLinearMap.comp (M.comp Lᗮ.subtypeL))
  let φ : Lᗮ →L[ℝ] L := (oP L).comp (eA₀.symm.toContinuousLinearMap.comp (M.comp Lᗮ.subtypeL))
  have hG_tri : ∀ ξ : E, G ξ = (oP L ξ : E) + (φ (coneProj a'' (oP Lᗮ ξ)) : E) +
      ((coneMap a'' M'' (oP Lᗮ ξ) : Lᗮ) : E) := fun ξ ↦ by
    set z : Lᗮ := coneProj a'' (oP Lᗮ ξ)
    have hA₀_L : ∀ y : L, eA₀.symm (M y.1) = y.1 := fun y ↦ eA₀.injective (by
      rw [eA₀.apply_symm_apply, heA₀]
      have hW0 : sP Lᗮ y.1 = 0 := congrArg Subtype.val (oP_orth_right y)
      simp [A₀, hW0, sP, Submodule.starProjection_eq_self_iff.mpr y.2])
    have hA₀_W : ∀ w : Lᗮ, eA₀.symm w.1 = w.1 := fun w ↦ eA₀.injective (by
      rw [eA₀.apply_symm_apply, heA₀]
      have hL0 : sP L w.1 = 0 := congrArg Subtype.val (oP_orth_left w)
      simp [A₀, hL0, sP, Submodule.starProjection_eq_self_iff.mpr w.2])
    have harg : coneMap a M ξ = M (oP L ξ : E) + M (z : E) + ((oP Lᗮ ξ - z : Lᗮ) : E) := by
      rw [coneMap_eq, hproj_split ξ, map_add, Submodule.coe_sub]
      calc M (sP L ξ) + M z.1 + ξ - (sP L ξ + z.1) =
            M (sP L ξ) + M z.1 + (sP L ξ + sP Lᗮ ξ) - (sP L ξ + z.1) := by
              rw [Submodule.starProjection_add_starProjection_orthogonal]
        _ = M (sP L ξ) + M z.1 + (sP Lᗮ ξ - z.1) := by abel
    have hsplitM := Submodule.starProjection_add_starProjection_orthogonal (K := L)
      (eA₀.symm (M (z : E)))
    dsimp only [G]; rw [harg, map_add, map_add, hA₀_L, hA₀_W, ← hsplitM, coneMap_eq]
    simp only [φ, M'', ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_add]
    change sP L ξ + (sP L (eA₀.symm (M z.1)) + sP Lᗮ (eA₀.symm (M z.1))) + (sP Lᗮ ξ - z.1) =
      sP L ξ + sP L (eA₀.symm (M z.1)) + (sP Lᗮ (eA₀.symm (M z.1)) + sP Lᗮ ξ - z.1); abel
  have hG_coh : IsCoh G 1 := fun ξ T hfdT ↦ by
    have hF_fd : HasFDerivAt (coneMap a M) (A₀.comp T) ξ := by
      have h1 := (eA₀ : E →L[ℝ] E).hasFDerivAt.comp ξ hfdT
      have heqF : (⇑(eA₀ : E →L[ℝ] E) ∘ G) = coneMap a M := funext fun x ↦ by simp [G]
      have hAeq : (eA₀ : E →L[ℝ] E).comp T = A₀.comp T := by ext x; exact heA₀ (T x)
      rwa [heqF, hAeq] at h1
    have hpos := hcoh ξ (A₀.comp T) hF_fd
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ← mul_assoc] at hpos
    rw [one_mul]; exact pos_of_mul_pos_right hpos hA₀_det.le
  have hred := triangular_normalMap_reduction L a'' M'' φ G 1 hG_tri hG_coh
  have hF_eq : coneMap a M = eA₀.toHomeomorph ∘ G ∘ Homeomorph.refl E := funext fun x ↦ by simp [G]
  exact hF_eq ▸ isHomeo_comp_equiv (Homeomorph.refl E) eA₀.toHomeomorph
    (hred.2 (hSubIH L hLne a'' M'' hred.1))

private lemma subspace_step {V : Submodule ℝ E} {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) (s : ℝ)
    (hKsub : ∀ u ∈ pCone a, u ∈ Vᗮ) (hcoh : IsCoh (coneMap a M) s)
    (hSubIH : ∀ (a'' : Fin ℓ → Vᗮ) (M'' : Vᗮ →L[ℝ] Vᗮ),
      IsCoh (coneMap a'' M'') s → IsHomeo (coneMap a'' M'')) : IsHomeo (coneMap a M) := by
  let a'' : Fin ℓ → Vᗮ := fun i ↦ oP Vᗮ (a i)
  have hinner : ∀ (i : Fin ℓ) (z : Vᗮ), inner ℝ (a'' i) z = inner ℝ (a i) (z : E) := fun i z ↦ by
    conv_rhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := V) (a i)]
    have h0 : inner ℝ (sP V (a i)) (z : E) = 0 :=
      (Submodule.mem_orthogonal V (z : E)).mp z.2 _ (oP V (a i)).2
    rw [inner_add_left, h0, zero_add]; rfl
  have hproj_split : ∀ ξ : E, coneProj a ξ = ((coneProj a'' (oP Vᗮ ξ) : Vᗮ) : E) := fun ξ ↦ by
    symm; rw [eq_coneProj_iff]; set z₀ : Vᗮ := coneProj a'' (oP Vᗮ ξ)
    refine ⟨fun i ↦ by rw [← hinner]; exact coneProj_mem a'' _ i, fun w hw ↦ ?_⟩
    have hwV : w ∈ Vᗮ := hKsub w hw
    have hsub : ξ - (z₀ : E) = sP V ξ + ((oP Vᗮ ξ - z₀ : Vᗮ) : E) := by
      rw [Submodule.coe_sub]
      calc ξ - z₀.1 = (sP V ξ + sP Vᗮ ξ) - z₀.1 := by
            rw [Submodule.starProjection_add_starProjection_orthogonal]
        _ = sP V ξ + (sP Vᗮ ξ - z₀.1) := by abel
    have h0 : inner ℝ (sP V ξ) (w - z₀.1) = 0 :=
      (Submodule.mem_orthogonal V _).mp (Vᗮ.sub_mem hwV z₀.2) _ (oP V ξ).2
    rw [hsub, inner_add_left, h0, zero_add]
    exact coneProj_le_zero a'' (oP Vᗮ ξ) (w := ⟨w, hwV⟩) (fun i ↦ by rw [hinner]; exact hw i)
  let M'' : Vᗮ →L[ℝ] Vᗮ := (oP Vᗮ).comp (M.comp Vᗮ.subtypeL)
  let φ : Vᗮ →L[ℝ] V := (oP V).comp (M.comp Vᗮ.subtypeL)
  have hG_tri : ∀ ξ : E, coneMap a M ξ = (oP V ξ : E) + (φ (coneProj a'' (oP Vᗮ ξ)) : E) +
      ((coneMap a'' M'' (oP Vᗮ ξ) : Vᗮ) : E) := fun ξ ↦ by
    set z : Vᗮ := coneProj a'' (oP Vᗮ ξ)
    rw [coneMap_eq, coneMap_eq, hproj_split ξ]
    simp only [φ, M'', ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_add]
    calc M z.1 + ξ - z.1 = (sP V (M z.1) + sP Vᗮ (M z.1)) + (sP V ξ + sP Vᗮ ξ) - z.1 := by
          rw [Submodule.starProjection_add_starProjection_orthogonal,
            Submodule.starProjection_add_starProjection_orthogonal]
      _ = sP V ξ + sP V (M z.1) + (sP Vᗮ (M z.1) + sP Vᗮ ξ - z.1) := by abel
  have hred := triangular_normalMap_reduction V a'' M'' φ (coneMap a M) s hG_tri hcoh
  exact hred.2 (hSubIH a'' M'' hred.1)

private lemma coneMap_coercive {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) (s : ℝ)
    (hcoh : IsCoh (coneMap a M) s) : ∃ c > 0, ∀ ξ : E, c * ‖ξ‖ ≤ ‖coneMap a M ξ‖ := by
  rcases coneProj_exists_finite_linear a with ⟨r, P, hPcov⟩
  let A : Fin r → (E →L[ℝ] E) := fun k ↦ M.comp (P k) + ContinuousLinearMap.id ℝ E - P k
  rcases exists_piecewise_norm_bound (continuous_linearNormalMap _ _ _ _ M) A (fun _ ↦ 0)
      (fun ξ ↦ by
        rcases hPcov ξ with ⟨k, hk⟩; refine ⟨k, ?_⟩
        change coneMap a M ξ = A k ξ + 0; rw [coneMap_eq, hk]; simp [A])
      (fun ξ L hfd h0 ↦ by have := hcoh ξ L hfd; rw [h0, mul_zero] at this; linarith) with
    ⟨c, hc, hbd⟩
  exact ⟨c, hc, fun ξ ↦ by
    rcases hbd ξ with ⟨k, hk, _, hle⟩; change coneMap a M ξ = A k ξ + 0 at hk
    rw [hk, add_zero]; exact hle⟩

private theorem normalMap_polyhedralCone_core :
    ∀ (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → EU m) (M : EU m →L[ℝ] EU m) (s : ℝ),
      (s = 1 ∨ s = -1) → IsCoh (coneMap a M) s →
      IsHomeo (coneMap a M) ∧ ∃ c > 0, ∀ ξ, c * ‖ξ‖ ≤ ‖coneMap a M ξ‖ := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    have hIH_sub : ∀ {k : ℕ} (_ : k = m) (V : Submodule ℝ (EU k)), V ≠ ⊥ →
        ∀ {ℓ' : ℕ} (a' : Fin ℓ' → Vᗮ) (M' : Vᗮ →L[ℝ] Vᗮ) (s' : ℝ),
          (s' = 1 ∨ s' = -1) → IsCoh (coneMap a' M') s' → IsHomeo (coneMap a' M') := by
      intro k hk V hVne ℓ' a' M' s' hs' hcoh'; subst hk
      have hlt : Module.finrank ℝ Vᗮ < k := by
        have hsum := Submodule.finrank_add_finrank_orthogonal V
        have : Nontrivial V := (Submodule.nontrivial_iff_ne_bot (p := V)).mpr hVne
        have : 0 < Module.finrank ℝ V := Module.finrank_pos
        rw [finrank_euclideanSpace_fin] at hsum; omega
      let e := (stdOrthonormalBasis ℝ Vᗮ).repr
      let M₂ := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (M'.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      have heq := linearNormalMap_polyhedralCone_equiv e a' M' ⟨0, fun _ ↦ by simp⟩
        (isClosed_polyhedral a' (fun _ ↦ 0)).isComplete (convex_polyhedral a' (fun _ ↦ 0))
        ⟨0, fun _ ↦ by simp⟩ (isClosed_polyhedral (fun i ↦ e (a' i)) (fun _ ↦ 0)).isComplete
        (convex_polyhedral (fun i ↦ e (a' i)) (fun _ ↦ 0))
      rcases ih (Module.finrank ℝ Vᗮ) hlt (fun i ↦ e (a' i)) M₂ s' hs' (heq.2 s' hcoh') with
        ⟨hhomeo2, _⟩
      have hF_eq : coneMap a' M' =
          e.symm.toHomeomorph ∘ coneMap (fun i ↦ e (a' i)) M₂ ∘ e.toHomeomorph :=
        funext fun z ↦ by
          change coneMap a' M' z = e.symm (coneMap (fun i ↦ e (a' i)) M₂ (e z))
          rw [show coneMap (fun i ↦ e (a' i)) M₂ (e z) = e (coneMap a' M' z) from heq.1 z,
            e.symm_apply_apply]
      exact hF_eq ▸ isHomeo_comp_equiv e.toHomeomorph e.symm.toHomeomorph hhomeo2
    have hfin_of_bij : ∀ {k ℓ : ℕ} (a : Fin ℓ → EU k) (M : EU k →L[ℝ] EU k) (s : ℝ),
        IsCoh (coneMap a M) s → Function.Bijective (coneMap a M) →
        IsHomeo (coneMap a M) ∧ ∃ c > 0, ∀ ξ, c * ‖ξ‖ ≤ ‖coneMap a M ξ‖ :=
      fun a M s hcoh hbij ↦ by
        rcases coneMap_coercive a M s hcoh with ⟨c, hc, hcx⟩
        exact ⟨⟨hbij, continuous_invFun_of_isProperMap_bijective (isProperMap_of_norm_bound
          (continuous_linearNormalMap _ _ _ _ M)
          fun R ↦ ⟨R / c, fun x hx ↦ (le_div_iff₀' hc).mpr ((hcx x).trans hx)⟩) hbij⟩, c, hc, hcx⟩
    rcases m with _ | _ | _ | m'
    · intro ℓ a M s _ hcoh
      exact hfin_of_bij a M s hcoh
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    · intro ℓ a M s hs hcoh
      exact hfin_of_bij a M s hcoh
        (linearNormalMap_polyhedralCone_bijective_fin1 a M s hs _ _ _ hcoh)
    · intro ℓ a M s hs hcoh
      by_cases hL : ∃ v : EU 2, v ≠ 0 ∧ ∀ i, inner ℝ (a i) v = 0
      · exact ⟨lineality_step a M s hcoh hL fun V hV a'' M'' hc ↦
          hIH_sub rfl V hV a'' M'' 1 (Or.inl rfl) hc, coneMap_coercive a M s hcoh⟩
      · push Not at hL
        by_cases hspan : Submodule.span ℝ (pCone a) = ⊤
        · have hpointed : ∀ u : EU 2, u ∈ pCone a → -u ∈ pCone a → u = 0 := fun u h1 h2 ↦ by
            by_contra hne0; rcases hL u hne0 with ⟨i, hi⟩
            exact hi (by have h2' := h2 i; rw [inner_neg_right] at h2'; linarith [h1 i])
          exact hfin_of_bij a M s hcoh
            (linearNormalMap_pointedWedge_bijective_fin2 a M s hs _ _ _ hpointed hspan hcoh)
        · have hVne : (Submodule.span ℝ (pCone a))ᗮ ≠ ⊥ := fun hbot ↦ hspan (by
            have htop : (Submodule.span ℝ (pCone a))ᗮᗮ = ⊤ :=
              hbot ▸ Submodule.bot_orthogonal_eq_top
            rwa [Submodule.orthogonal_orthogonal] at htop)
          exact ⟨subspace_step a M s
            (fun u hu ↦ by rw [Submodule.orthogonal_orthogonal]; exact Submodule.subset_span hu)
            hcoh (fun a'' M'' hc ↦ hIH_sub rfl _ hVne a'' M'' s hs hc),
            coneMap_coercive a M s hcoh⟩
    · intro ℓ a M s hs hcoh
      have hcoerc := coneMap_coercive a M s hcoh
      have hloc_on : IsLocalHomeomorphOn (coneMap a M) ({(0 : EU (m' + 3))}ᶜ) := by
        rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]; intro ξ₀ hξ₀ne
        have hξ₀ : ξ₀ ≠ 0 := by simpa using hξ₀ne
        set y₀ := coneProj a ξ₀
        rcases linearNormalMap_polyhedral_local_criticalCone a (fun _ ↦ 0) M ⟨0, fun _ ↦ by simp⟩
            (isClosed_polyhedral a (fun _ ↦ 0)).isComplete (convex_polyhedral a (fun _ ↦ 0)) ξ₀ with
          ⟨_, a₀, δ, hδ, hK₀_eq, hF_loc, hcohK⟩
        change pCone a₀ = _ at hK₀_eq
        have hK₀_homeo : IsHomeo (coneMap a₀ M) := by
          by_cases hy₀ : y₀ = 0
          · let V : Submodule ℝ (EU (m' + 3)) := Submodule.span ℝ {ξ₀}
            have hVne : V ≠ ⊥ := fun hbot ↦
              hξ₀ ((Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton ξ₀)))
            exact subspace_step a₀ M s (fun w hw ↦ (Submodule.mem_orthogonal V w).mpr fun v hv ↦ by
              rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
              have hw2 : inner ℝ (ξ₀ - y₀) w = 0 := (hK₀_eq ▸ hw).2
              rw [hy₀, sub_zero] at hw2; rw [real_inner_smul_left, hw2, mul_zero])
              (hcohK s hcoh) (fun a'' M'' hc ↦ hIH_sub rfl V hVne a'' M'' s hs hc)
          · have hy₀_orth : inner ℝ (ξ₀ - y₀) y₀ = 0 := by
              have h0le := coneProj_le_zero a ξ₀ (w := 0) (fun _ ↦ by simp)
              have h2le := coneProj_le_zero a ξ₀ (w := (2 : ℝ) • y₀) (fun i ↦ by
                rw [real_inner_smul_right]
                exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (coneProj_mem a ξ₀ i))
              rw [zero_sub, inner_neg_right] at h0le
              rw [show (2 : ℝ) • y₀ - y₀ = y₀ by module] at h2le; linarith
            have hy₀_mem : y₀ ∈ pCone a₀ := hK₀_eq.symm ▸ ⟨fun _ hi ↦ hi.le, hy₀_orth⟩
            have hny₀_mem : -y₀ ∈ pCone a₀ := hK₀_eq.symm ▸
              ⟨fun _ hi ↦ by rw [inner_neg_right, hi, neg_zero],
               by rw [inner_neg_right, hy₀_orth, neg_zero]⟩
            have hy₀_lin : ∀ j, inner ℝ (a₀ j) y₀ = 0 := fun j ↦ by
              have h2 := hny₀_mem j; rw [inner_neg_right] at h2; linarith [hy₀_mem j]
            exact lineality_step a₀ M s (hcohK s hcoh) ⟨y₀, hy₀, hy₀_lin⟩
              fun V hV a'' M'' hc ↦ hIH_sub rfl V hV a'' M'' 1 (Or.inl rfl) hc
        exact ⟨ball ξ₀ δ, isOpen_ball.mem_nhds (mem_ball_self hδ),
          isOpenEmbedding_ball_of_shifted_homeomorph hK₀_homeo
            (continuous_linearNormalMap _ _ _ _ M) hF_loc⟩
      exact ⟨bijective_of_coercive_isLocalHomeomorph_punctured_euclidean (by omega : 3 ≤ m' + 3)
        (continuous_linearNormalMap _ _ _ _ M) (coneMap_zero a M) hcoerc hloc_on, hcoerc⟩

/-- **Robinson's Conic Normal-Map Global Homeomorphism Theorem**: if a linear normal map `F_K` on a
polyhedral convex cone `K = {u | ∀ i, ⟪a i, u⟫ ≤ 0}` in `EuclideanSpace ℝ (Fin m)` is coherently
oriented with sign `s ∈ {1, -1}`, then `F_K` is a global bijection with continuous inverse, is
coercive, and has Brouwer degree `if s = 1 then 1 else -1` on every ball `ball 0 r` (`r > 0`). -/
theorem normalMap_polyhedralCone_bijective_of_coherent {m ℓ : ℕ}
    (a : Fin ℓ → EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hne : {u | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp : IsComplete {u | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv : Convex ℝ {u | ∀ i, inner ℝ (a i) u ≤ 0})
    (hcoh : ∀ (ξ : EuclideanSpace ℝ (Fin m))
      (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      HasFDerivAt (linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M) L ξ →
        0 < s * LinearMap.det L.toLinearMap) :
    let F := linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M
    Function.Bijective F ∧ Continuous (Function.invFun F) ∧
      (∃ c > 0, ∀ ξ, c * ‖ξ‖ ≤ ‖F ξ‖) ∧
      (∀ r > 0, TauCeti.brouwerDegree F (Metric.ball 0 r) 0 = if s = 1 then 1 else -1) := by
  intro F; change Function.Bijective (coneMap a M) ∧ Continuous (Function.invFun (coneMap a M)) ∧
    (∃ c > 0, ∀ ξ, c * ‖ξ‖ ≤ ‖coneMap a M ξ‖) ∧
    (∀ r > 0, TauCeti.brouwerDegree (coneMap a M) (Metric.ball 0 r) 0 = if s = 1 then 1 else -1)
  rcases normalMap_polyhedralCone_core m a M s hs hcoh with ⟨⟨hbij, hinv⟩, hcoerc⟩
  refine ⟨hbij, hinv, hcoerc, fun r hr ↦ ?_⟩
  rcases coneProj_exists_finite_linear a with ⟨r', P, hPcov⟩
  let A : Fin r' → (EU m →L[ℝ] EU m) := fun k ↦ M.comp (P k) + ContinuousLinearMap.id ℝ _ - P k
  have hcontF : Continuous (coneMap a M) := continuous_linearNormalMap _ _ _ _ M
  rcases exists_mem_interior_closed_cover (fun k ↦ isClosed_eq hcontF (A k).continuous)
      isOpen_ball ⟨0, mem_ball_self hr⟩ (fun x _ ↦ by
        rcases hPcov x with ⟨k, hk⟩; exact Set.mem_iUnion.mpr ⟨k, by
          change coneMap a M x = A k x; rw [coneMap_eq, hk]; simp [A]⟩) with ⟨k, q, hqB, hqint⟩
  have hfd_q : HasFDerivAt (coneMap a M) (A k) q := (A k).hasFDerivAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_interior.mem_nhds hqint) fun _ h ↦ interior_subset h)
  have hdet_pos := hcoh q (A k) hfd_q
  have hdeg_q : TauCeti.brouwerDegree (coneMap a M) (Metric.ball 0 r) (coneMap a M q) =
      if s = 1 then 1 else -1 := by
    rw [TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
      hcontF.continuousOn hqB rfl (fun _ _ hx ↦ hbij.1 hx) hfd_q (fun h0 ↦ by
        change LinearMap.det (A k).toLinearMap = 0 at h0; rw [h0, mul_zero] at hdet_pos; linarith)]
    change (SignType.sign (LinearMap.det (A k).toLinearMap) : ℤ) = if s = 1 then 1 else -1
    rcases hs with rfl | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, sign_pos (by linarith)]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h, sign_neg (by linarith)]; rfl
  rw [← hdeg_q, ← TauCeti.brouwerDegree_sub_const (coneMap a M) (Metric.ball 0 r) (coneMap a M q)]
  symm
  refine TauCeti.brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball
    (hcontF.sub continuous_const).continuousOn hcontF.continuousOn fun t ht x hx heq ↦ ?_
  have hseg : (1 - t) • (coneMap a M x - coneMap a M q) + t • coneMap a M x =
      coneMap a M x - coneMap a M ((1 - t) • q) := by
    rw [coneMap_smul a M (sub_nonneg.mpr ht.2)]; module
  have hx_eq : x = (1 - t) • q := hbij.1 (sub_eq_zero.mp (hseg ▸ heq))
  have hx_lt : ‖x‖ < r := by
    rw [hx_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    have hq_norm : ‖q‖ < r := by simpa [Metric.mem_ball] using hqB
    nlinarith [norm_nonneg q, ht.1]
  rw [isOpen_ball.frontier_eq] at hx
  exact hx.2 (by simpa [Metric.mem_ball] using hx_lt)

end ConicHomeomorphism

/-! ### 2. General Polyhedral Normal-Map Global Homeomorphism Theorem -/
section GeneralPolyhedralHomeomorphism

/-- **Robinson's Normal-Map Homeomorphism Theorem (Robinson 1992, Theorem 4.3)**: for any nonempty
polyhedral convex set `P = {u | ∀ i, ⟪a i, u⟫ ≤ c i}` in `EuclideanSpace ℝ (Fin m)` and continuous
linear map `M`, if the linear normal map `F_P` is coherently oriented with sign `s ∈ {1, -1}`,
then `F_P` is a global bijection with continuous inverse. -/
theorem normalMap_polyhedral_bijective_of_coherent {m ℓ : ℕ}
    (a : Fin ℓ → EuclideanSpace ℝ (Fin m)) (c : Fin ℓ → ℝ)
    (M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hne : {u | ∀ i, inner ℝ (a i) u ≤ c i}.Nonempty)
    (hcomp : IsComplete {u | ∀ i, inner ℝ (a i) u ≤ c i})
    (hconv : Convex ℝ {u | ∀ i, inner ℝ (a i) u ≤ c i})
    (hcoh : ∀ (ξ : EuclideanSpace ℝ (Fin m))
      (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      HasFDerivAt (linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv M) L ξ →
        0 < s * LinearMap.det L.toLinearMap) :
    let F := linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv M
    Function.Bijective F ∧ Continuous (Function.invFun F) := by
  classical
  intro F
  have hbound : ∀ R : ℝ, ∃ B : ℝ, ∀ ξ : EU m, ‖F ξ‖ ≤ R → ‖ξ‖ ≤ B := by
    rcases hilbertProjection_polyhedral_exists_finite_affine a c hne hcomp hconv with
      ⟨r, L, d, _, _, hcov⟩
    let A : Fin r → (EU m →L[ℝ] EU m) := fun k ↦ M.comp (L k) + ContinuousLinearMap.id ℝ _ - L k
    let b : Fin r → EU m := fun k ↦ M (d k) - d k
    rcases exists_piecewise_norm_bound (continuous_linearNormalMap _ hne hcomp hconv M) A b
        (fun ξ ↦ by
          rcases hcov ξ with ⟨k, hk⟩; refine ⟨k, ?_⟩
          change M (GameTheory.hilbertProjection _ hne hcomp hconv ξ) + ξ -
            GameTheory.hilbertProjection _ hne hcomp hconv ξ = A k ξ + b k
          rw [hk, map_add]; simp only [A, b, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply,
            Pi.add_apply]; abel)
        (fun ξ T hfd h0 ↦ by have := hcoh ξ T hfd; rw [h0, mul_zero] at this; linarith) with
      ⟨c₀, hc₀, hbd⟩
    rcases hbd 0 with ⟨k0, _, _, _⟩
    let B₀ : ℝ := Finset.univ.sup' ⟨k0, Finset.mem_univ k0⟩ (fun k : Fin r ↦ ‖b k‖)
    intro R; refine ⟨(R + B₀) / c₀, fun ξ hξ ↦ ?_⟩
    rcases hbd ξ with ⟨k, hk, _, hle⟩; change F ξ = A k ξ + b k at hk
    have hbk := Finset.le_sup' (f := fun k : Fin r ↦ ‖b k‖) (Finset.mem_univ k)
    have hA_le : ‖A k ξ‖ ≤ ‖F ξ‖ + ‖b k‖ := by
      rw [show A k ξ = F ξ - b k by rw [hk]; abel]; exact norm_sub_le (F ξ) (b k)
    rw [le_div_iff₀' hc₀]; linarith
  have hloc : IsLocalHomeomorph F := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]; intro ξ₀
    rcases linearNormalMap_polyhedral_local_criticalCone a c M hne hcomp hconv ξ₀ with
      ⟨_, a₀, δ, hδ, _, hF_loc, hcohK⟩
    rcases normalMap_polyhedralCone_core m a₀ M s hs (hcohK s hcoh) with ⟨hhomeoK, _⟩
    exact ⟨ball ξ₀ δ, isOpen_ball.mem_nhds (mem_ball_self hδ),
      isOpenEmbedding_ball_of_shifted_homeomorph hhomeoK
        (continuous_linearNormalMap _ _ _ _ M) hF_loc⟩
  exact bijective_of_proper_isLocalHomeomorph_euclidean hloc hbound

end GeneralPolyhedralHomeomorphism
end Papers.arxiv_2604_20988
