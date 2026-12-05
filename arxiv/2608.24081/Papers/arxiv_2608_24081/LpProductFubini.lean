module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LpProjectionBody.Bodies
public import Papers.arxiv_2608_24081.ZonoidDefs

/-!
# Product Fubini Volume Formula for $L_p$-Sums with Scaled $L_q$-Balls

This module formalizes the product Fubini volume identity from Section 2.1 (L190–194, L713–720) of
*Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`):
identifying `EuclideanSpace ℝ (Fin (d + m))` with
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)` via `Fin.append`, for any convex body `K` in
`EuclideanSpace ℝ (Fin d)` containing `0`, $1 < p$, Hölder conjugate $q$, and $r > 0$,
$\mathrm{vol}_{d + m}(K_{\mathrm{embed}} \oplus_p (r B_q^m)_{\mathrm{embed}}) =
r^m c(d, m, q) \mathrm{vol}_d(K)$ with
$c(d, m, q) = \int_{B_q^m} (1 - \sum_{i = 1}^m |x_i|^q)^{d / q}\, dx > 0$.

## Main declarations

- `Papers.arxiv_2608_24081.lpEmbedLeft`, `Papers.arxiv_2608_24081.lpEmbedRight`
- `Papers.arxiv_2608_24081.lpBallSliceConstant`,
  `Papers.arxiv_2608_24081.lpBallSliceConstant_pos`
- `Papers.arxiv_2608_24081.volume_real_lpMinkowskiSum_smul_lpUnitBall`,
  `Papers.arxiv_2608_24081.volume_real_lpMinkowskiSum_lpUnitBall`

## Source correspondence

- Section 2.1 (L190–194, L713–720): `volume_real_lpMinkowskiSum_lpUnitBall`,
  `volume_real_lpMinkowskiSum_smul_lpUnitBall`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2608_24081

/-- Canonical isometric embedding of `EuclideanSpace ℝ (Fin d)` into the first `d` coordinates of
`EuclideanSpace ℝ (Fin (d + m))`. -/
def lpEmbedLeft (d m : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + m)) where
  toFun x := WithLp.toLp 2 (Fin.append x.ofLp 0)
  map_add' _ _ := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' _ _ := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (Fin.append x.ofLp 0)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]; simp

/-- Coordinate value of `lpEmbedLeft d m x` on the first `d` coordinates. -/
@[simp]
theorem lpEmbedLeft_apply_castAdd (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lpEmbedLeft d m x (Fin.castAdd m i) = x i := by
  simp [lpEmbedLeft]

/-- Coordinate value of `lpEmbedLeft d m x` on the last `m` coordinates. -/
@[simp]
theorem lpEmbedLeft_apply_natAdd (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    lpEmbedLeft d m x (Fin.natAdd d j) = 0 := by
  simp [lpEmbedLeft]

/-- Canonical isometric embedding of `EuclideanSpace ℝ (Fin m)` into the last `m` coordinates of
`EuclideanSpace ℝ (Fin (d + m))`. -/
def lpEmbedRight (d m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + m)) where
  toFun y := WithLp.toLp 2 (Fin.append 0 y.ofLp)
  map_add' _ _ := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' _ _ := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  norm_map' y := by
    change ‖WithLp.toLp 2 (Fin.append 0 y.ofLp)‖ = ‖y‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]; simp

/-- Coordinate value of `lpEmbedRight d m y` on the first `d` coordinates. -/
@[simp]
theorem lpEmbedRight_apply_castAdd (d m : ℕ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    lpEmbedRight d m y (Fin.castAdd m i) = 0 := by
  simp [lpEmbedRight]

/-- Coordinate value of `lpEmbedRight d m y` on the last `m` coordinates. -/
@[simp]
theorem lpEmbedRight_apply_natAdd (d m : ℕ) (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    lpEmbedRight d m y (Fin.natAdd d j) = y j := by
  simp [lpEmbedRight]

private def appendProdEquiv (d m : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d + m)) where
  toFun p := WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
  map_add' _ _ := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' _ _ := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  invFun x :=
    (WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (Fin.castAdd m i)),
     WithLp.toLp 2 (fun j : Fin m ↦ x.ofLp (Fin.natAdd d j)))
  left_inv _ := by ext i <;> simp
  right_inv _ := by ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

private lemma measurePreserving_appendProdEquiv (d m : ℕ) :
    MeasurePreserving (appendProdEquiv d m) volume volume := by
  have hpi_d := PiLp.volume_preserving_toLp (Fin d)
  have hpi_m := PiLp.volume_preserving_toLp (Fin m)
  have hpi_dm := PiLp.volume_preserving_toLp (Fin (d + m))
  let P : Fin (d + m) → Prop := fun i ↦ i.1 < d
  have hsplit := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (d + m) ↦ ℝ) P
  let e₁ : {i : Fin (d + m) // P i} ≃ Fin d :=
    { toFun := fun i ↦ ⟨i.1.1, i.2⟩, invFun := fun i ↦ ⟨Fin.castAdd m i, i.2⟩,
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl }
  let e₂ : {i : Fin (d + m) // ¬ P i} ≃ Fin m :=
    { toFun := fun i ↦ ⟨i.1.1 - d, by have := i.1.2; have := i.2; dsimp [P] at this; omega⟩,
      invFun := fun j ↦ ⟨Fin.natAdd d j, by dsimp [P]; simp⟩,
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; dsimp [P] at this; simp; omega)),
      right_inv := fun _ ↦ Fin.ext (by simp) }
  have hprod_pi := (hpi_d.comp (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e₁)).prod
    (hpi_m.comp (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e₂))
  let F := Prod.map (WithLp.toLp 2 ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₁)
    (WithLp.toLp 2 ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₂)
  have hcomp : (appendProdEquiv d m :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (d + m))) ∘ F =
      (WithLp.toLp 2 : (Fin (d + m) → ℝ) → EuclideanSpace ℝ (Fin (d + m))) ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (d + m) ↦ ℝ) P).symm := by
    funext q; ext i
    dsimp [appendProdEquiv, MeasurableEquiv.piEquivPiSubtypeProd, F, e₁, e₂, P]
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [Fin.append_left, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; simp
    · intro k; rw [Fin.append_right, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
  have hcomp_mp : MeasurePreserving
      ((appendProdEquiv d m :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin (d + m))) ∘ F)
      volume volume := by rw [hcomp]; exact hpi_dm.comp hsplit.symm
  have hmeas_app : Measurable (appendProdEquiv d m) :=
    (appendProdEquiv d m).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas_app, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas_app hs]
  have h1 := hcomp_mp.measure_preimage hs.nullMeasurableSet
  rw [Set.preimage_comp] at h1
  change (volume : Measure (({i : Fin (d + m) // P i} → ℝ) × ({i : Fin (d + m) // ¬ P i} → ℝ)))
      (F ⁻¹' (appendProdEquiv d m ⁻¹' s)) = volume s at h1
  rw [Measure.volume_eq_prod, hprod_pi.measure_preimage (hs.preimage hmeas_app).nullMeasurableSet,
    ← Measure.volume_eq_prod] at h1
  exact h1

/-- The slice constant $c(d, m, q) = \int_{B_q^m} (1 - \sum_{i = 1}^m |x_i|^q)^{d / q}\, dx$. -/
def lpBallSliceConstant (d m : ℕ) (q : ℝ) (hq : 1 ≤ q) : ℝ :=
  ∫ x₂ in (ConvexBody.lpUnitBall m q hq : Set (EuclideanSpace ℝ (Fin m))),
    (1 - ∑ i : Fin m, |x₂ i| ^ q) ^ ((d : ℝ) / q)

/-- Strict positivity of `lpBallSliceConstant d m q hq` for all $d, m \in \mathbb{N}$ and $q \ge 1$.
-/
theorem lpBallSliceConstant_pos (d m : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    0 < lpBallSliceConstant d m q hq := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun x₂ ↦
    (1 - ∑ i : Fin m, |x₂ i| ^ q) ^ ((d : ℝ) / q)
  have hf_cont : Continuous f := by
    dsimp [f]; fun_prop (disch := positivity)
  let U : Set (EuclideanSpace ℝ (Fin m)) := {x₂ | ∑ i : Fin m, |x₂ i| ^ q < 1}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop (disch := positivity)) continuous_const
  rw [lpBallSliceConstant,
    setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (ConvexBody.lpUnitBall m q hq).isClosed.measurableSet fun x₂ hx₂ ↦
        Real.rpow_nonneg (sub_nonneg.mpr (ConvexBody.mem_lpUnitBall.mp hx₂)) _)
      (hf_cont.continuousOn.integrableOn_compact (ConvexBody.lpUnitBall m q hq).isCompact)]
  refine lt_of_lt_of_le (hU_open.measure_pos volume ⟨0, by simp [U, Real.zero_rpow hq_pos.ne']⟩)
    (measure_mono fun x₂ hx₂ ↦ ⟨?_, ConvexBody.mem_lpUnitBall.mpr (le_of_lt hx₂)⟩)
  dsimp [f, Function.mem_support]
  exact (Real.rpow_pos_of_pos (sub_pos.mpr hx₂) _).ne'

/-- The origin belongs to every scalar multiple `r • ConvexBody.lpUnitBall m q hq`. -/
lemma zero_mem_smul_lpUnitBall {m : ℕ} {q : ℝ} (hq : 1 ≤ q) (r : ℝ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ r • ConvexBody.lpUnitBall m q hq := by
  rw [← SetLike.mem_coe, ConvexBody.coe_smul]
  refine ⟨0, ?_, smul_zero _⟩
  rw [SetLike.mem_coe, ConvexBody.mem_lpUnitBall]
  simp [Real.zero_rpow (zero_lt_one.trans_le hq).ne']

/-- The origin belongs to the image of any convex body containing `0` under a continuous linear map.
-/
lemma zero_mem_map_convexBody {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [TopologicalSpace E₁] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    (L : E₁ →L[ℝ] E₂) {K : ConvexBody E₁} (h0 : (0 : E₁) ∈ K) :
    (0 : E₂) ∈ K.map L := by
  rw [← SetLike.mem_coe, ConvexBody.coe_map]; exact ⟨0, h0, map_zero L⟩

private lemma mem_lpMinkowskiSum_embed_smul_lpUnitBall_iff {d m : ℕ} {p q r : ℝ}
    (hp1 : 1 < p) (hpq : Real.HolderConjugate p q) (hr : 0 < r)
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K)
    (x₁ : EuclideanSpace ℝ (Fin d)) (x₂ : EuclideanSpace ℝ (Fin m)) :
    let K_emb := K.map (lpEmbedLeft d m).toContinuousLinearMap
    let B_emb := (r • ConvexBody.lpUnitBall m q hpq.symm.lt.le).map
      (lpEmbedRight d m).toContinuousLinearMap
    have h0K_emb : (0 : EuclideanSpace ℝ (Fin (d + m))) ∈ K_emb :=
      zero_mem_map_convexBody _ h0K
    have h0B_emb : (0 : EuclideanSpace ℝ (Fin (d + m))) ∈ B_emb :=
      zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hpq.symm.lt.le r)
    appendProdEquiv d m (x₁, x₂) ∈
      K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb ↔
      x₂ ∈ r • ConvexBody.lpUnitBall m q hpq.symm.lt.le ∧
        x₁ ∈ ((1 - ∑ i : Fin m, |(r⁻¹ • x₂) i| ^ q) ^ (1 / q)) •
          (K : Set (EuclideanSpace ℝ (Fin d))) := by
  intro K_emb B_emb h0K_emb h0B_emb
  have hq_pos : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum,
    Convex.mem_lpMinkowskiSum_iff_exists hpq.ennrealOfReal K_emb.isCompact K_emb.convex h0K_emb
      B_emb.isCompact B_emb.convex h0B_emb]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, y₁, hy₁, y₂_emb, hy₂_emb, hz_eq⟩
    rw [ConvexBody.coe_map] at hy₁ hy₂_emb
    rcases hy₁ with ⟨z₁, hz₁, rfl⟩
    rcases hy₂_emb with ⟨w₂, hw₂, rfl⟩
    rw [ConvexBody.coe_smul, Set.mem_smul_set] at hw₂
    rcases hw₂ with ⟨z₂, hz₂, rfl⟩
    have hcomb : (1 - t) ^ (1 / q) • (lpEmbedLeft d m).toContinuousLinearMap z₁ +
        t ^ (1 / q) • (lpEmbedRight d m).toContinuousLinearMap (r • z₂) =
        appendProdEquiv d m ((1 - t) ^ (1 / q) • z₁, (t ^ (1 / q) * r) • z₂) := by
      ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;>
        simp [lpEmbedLeft, lpEmbedRight, appendProdEquiv, mul_assoc]
    rw [hcomb] at hz_eq
    have hp_eq := (appendProdEquiv d m).injective hz_eq
    have hx₁ : x₁ = (1 - t) ^ (1 / q) • z₁ := (congrArg Prod.fst hp_eq).symm
    have hx₂ : x₂ = (t ^ (1 / q) * r) • z₂ := (congrArg Prod.snd hp_eq).symm
    have hrinv_x₂ : r⁻¹ • x₂ = t ^ (1 / q) • z₂ := by
      rw [hx₂, smul_smul, mul_comm (t ^ (1 / q)) r, inv_mul_cancel_left₀ hr.ne']
    have hsum_le_t : ∑ i : Fin m, |(r⁻¹ • x₂) i| ^ q ≤ t := by
      rw [hrinv_x₂]
      have hterm : ∀ i : Fin m, |(t ^ (1 / q) • z₂) i| ^ q = t * |z₂ i| ^ q := fun i ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
        rw [Real.mul_rpow (Real.rpow_nonneg ht0 _) (abs_nonneg _),
          ← Real.rpow_mul ht0, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      simp_rw [hterm, ← Finset.mul_sum]
      calc t * ∑ i : Fin m, |z₂ i| ^ q ≤ t * 1 :=
            mul_le_mul_of_nonneg_left (ConvexBody.mem_lpUnitBall.mp hz₂) ht0
        _ = t := mul_one t
    have hx₂_mem : x₂ ∈ r • ConvexBody.lpUnitBall m q hq1.le := by
      rw [← SetLike.mem_coe, ConvexBody.coe_smul, Set.mem_smul_set]
      exact ⟨r⁻¹ • x₂, ConvexBody.mem_lpUnitBall.mpr (hsum_le_t.trans ht1),
        smul_inv_smul₀ hr.ne' x₂⟩
    refine ⟨hx₂_mem, ?_⟩
    set ρ : ℝ := (1 - ∑ i : Fin m, |(r⁻¹ • x₂) i| ^ q) ^ (1 / q)
    have h1mt_le_ρ : (1 - t) ^ (1 / q) ≤ ρ :=
      Real.rpow_le_rpow (sub_nonneg.mpr ht1) (by linarith) (by positivity)
    rw [Set.mem_smul_set]
    have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
    rcases hρ_nn.eq_or_lt with hρ0 | hρ_pos
    · have h1mt0 : (1 - t) ^ (1 / q) = 0 :=
        le_antisymm (hρ0.symm ▸ h1mt_le_ρ) (Real.rpow_nonneg (sub_nonneg.mpr ht1) _)
      exact ⟨0, h0K, by rw [← hρ0, zero_smul, hx₁, h1mt0, zero_smul]⟩
    · let c : ℝ := (1 - t) ^ (1 / q) / ρ
      have hc0 : 0 ≤ c := div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht1) _) hρ_pos.le
      have hc1 : c ≤ 1 := (div_le_one hρ_pos).mpr h1mt_le_ρ
      refine ⟨c • z₁, ?_, by rw [smul_smul, mul_div_cancel₀ _ hρ_pos.ne', hx₁]⟩
      simpa [c, zero_smul, add_zero] using K.convex hz₁ h0K hc0 (sub_nonneg.mpr hc1) (by ring)
  · rintro ⟨hx₂_mem, hx₁_mem⟩
    rw [← SetLike.mem_coe, ConvexBody.coe_smul, Set.mem_smul_set] at hx₂_mem
    rcases hx₂_mem with ⟨y₂, hy₂, rfl⟩
    rw [inv_smul_smul₀ hr.ne', Set.mem_smul_set] at hx₁_mem
    rcases hx₁_mem with ⟨z₁, hz₁, rfl⟩
    set t : ℝ := ∑ i : Fin m, |y₂ i| ^ q
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have ht1 : t ≤ 1 := ConvexBody.mem_lpUnitBall.mp hy₂
    rcases ht0.eq_or_lt with ht_zero | ht_pos
    · have hy₂_zero : y₂ = 0 := by
        ext i; by_contra hne
        have hi : |y₂ i| ^ q ≤ t := Finset.single_le_sum
          (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
        linarith [Real.rpow_pos_of_pos (abs_pos.mpr hne) q]
      have hz₁_emb : (lpEmbedLeft d m).toContinuousLinearMap z₁ ∈ (K_emb : Set _) := by
        rw [ConvexBody.coe_map]; exact ⟨z₁, hz₁, rfl⟩
      refine ⟨0, ⟨le_rfl, zero_le_one⟩,
        (lpEmbedLeft d m).toContinuousLinearMap z₁, hz₁_emb,
        0, h0B_emb, ?_⟩
      ext i; refine Fin.addCases ?_ ?_ i <;> intro j
      · simp [← ht_zero, lpEmbedLeft, appendProdEquiv]
      · simp [hy₂_zero, lpEmbedLeft, appendProdEquiv]
    · let z₂ : EuclideanSpace ℝ (Fin m) := t ^ (-(1 / q)) • y₂
      have hz₂_mem : z₂ ∈ ConvexBody.lpUnitBall m q hq1.le := by
        rw [ConvexBody.mem_lpUnitBall]
        have hterm : ∀ i : Fin m, |z₂ i| ^ q = t⁻¹ * |y₂ i| ^ q := fun i ↦ by
          change |t ^ (-(1 / q)) * y₂ i| ^ q = t⁻¹ * |y₂ i| ^ q
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _),
            Real.mul_rpow (Real.rpow_nonneg ht0 _) (abs_nonneg _),
            ← Real.rpow_mul ht0, neg_mul, one_div_mul_cancel hq_pos.ne', Real.rpow_neg_one]
        simp_rw [hterm, ← Finset.mul_sum]
        change t⁻¹ * t ≤ 1
        rw [inv_mul_cancel₀ ht_pos.ne']
      have hw₂_mem : (r • z₂) ∈ (r • ConvexBody.lpUnitBall m q hq1.le : ConvexBody _) := by
        rw [← SetLike.mem_coe, ConvexBody.coe_smul, Set.mem_smul_set]; exact ⟨z₂, hz₂_mem, rfl⟩
      have hz₁_emb : (lpEmbedLeft d m).toContinuousLinearMap z₁ ∈ (K_emb : Set _) := by
        rw [ConvexBody.coe_map]; exact ⟨z₁, hz₁, rfl⟩
      have hw₂_emb : (lpEmbedRight d m).toContinuousLinearMap (r • z₂) ∈ (B_emb : Set _) := by
        rw [ConvexBody.coe_map]; exact ⟨r • z₂, hw₂_mem, rfl⟩
      refine ⟨t, ⟨ht0, ht1⟩,
        (lpEmbedLeft d m).toContinuousLinearMap z₁, hz₁_emb,
        (lpEmbedRight d m).toContinuousLinearMap (r • z₂), hw₂_emb, ?_⟩
      have htz₂ : t ^ (1 / q) • z₂ = y₂ := by
        dsimp [z₂]; rw [smul_smul, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, one_smul]
      ext i; refine Fin.addCases ?_ ?_ i <;> intro j
      · simp [lpEmbedLeft, lpEmbedRight, appendProdEquiv, t]
      · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) htz₂
        simp only [PiLp.smul_apply, smul_eq_mul] at hj
        suffices t ^ (1 / q) * (r * z₂ j) = r * y₂ j by
          simpa [lpEmbedLeft, lpEmbedRight, appendProdEquiv] using this
        calc t ^ (1 / q) * (r * z₂ j) = r * (t ^ (1 / q) * z₂ j) := by ring
          _ = r * y₂ j := by rw [hj]

/-- **Scaled product Fubini volume formula**: for any convex body `K` in
`EuclideanSpace ℝ (Fin d)` containing `0`, $1 < p$, Hölder conjugate $q$, and $r > 0$,
$\mathrm{vol}_{d + m}(K_{\mathrm{embed}} \oplus_p (r B_q^m)_{\mathrm{embed}}) =
r^m c(d, m, q) \mathrm{vol}_d(K)$. -/
theorem volume_real_lpMinkowskiSum_smul_lpUnitBall {d m : ℕ} {p q r : ℝ}
    (hp1 : 1 < p) (hpq : Real.HolderConjugate p q) (hr : 0 < r)
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K) :
    let K_emb := K.map (lpEmbedLeft d m).toContinuousLinearMap
    let B_emb := (r • ConvexBody.lpUnitBall m q hpq.symm.lt.le).map
      (lpEmbedRight d m).toContinuousLinearMap
    have h0K_emb : (0 : EuclideanSpace ℝ (Fin (d + m))) ∈ K_emb :=
      zero_mem_map_convexBody _ h0K
    have h0B_emb : (0 : EuclideanSpace ℝ (Fin (d + m))) ∈ B_emb :=
      zero_mem_map_convexBody _ (zero_mem_smul_lpUnitBall hpq.symm.lt.le r)
    volume.real ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
      ConvexBody (EuclideanSpace ℝ (Fin (d + m)))) : Set (EuclideanSpace ℝ (Fin (d + m)))) =
      r ^ m * lpBallSliceConstant d m q hpq.symm.lt.le *
        volume.real ((K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) := by
  intro K_emb B_emb h0K_emb h0B_emb
  have hq1 : 1 < q := hpq.symm.lt
  let S_prod : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
    (appendProdEquiv d m) ⁻¹'
      ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
        ConvexBody (EuclideanSpace ℝ (Fin (d + m)))) : Set (EuclideanSpace ℝ (Fin (d + m))))
  have hS_meas : MeasurableSet S_prod :=
    (K_emb.lpMinkowskiSum _ B_emb h0K_emb h0B_emb).isClosed.measurableSet.preimage
      (appendProdEquiv d m).toContinuousLinearEquiv.continuous.measurable
  rw [measureReal_def,
    ← (measurePreserving_appendProdEquiv d m).measure_preimage
      (K_emb.lpMinkowskiSum _ B_emb h0K_emb h0B_emb).isClosed.measurableSet.nullMeasurableSet]
  change ((volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) S_prod).toReal =
    _
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_meas]
  let B_r : ConvexBody (EuclideanSpace ℝ (Fin m)) := r • ConvexBody.lpUnitBall m q hq1.le
  have hfiber : ∀ x₂ : EuclideanSpace ℝ (Fin m),
      volume ((fun x₁ : EuclideanSpace ℝ (Fin d) ↦ (x₁, x₂)) ⁻¹' S_prod) =
        (B_r : Set (EuclideanSpace ℝ (Fin m))).indicator (fun y₂ ↦
          ENNReal.ofReal ((1 - ∑ i : Fin m, |(r⁻¹ • y₂) i| ^ q) ^ ((d : ℝ) / q)) *
            volume (K : Set (EuclideanSpace ℝ (Fin d)))) x₂ := by
    intro x₂
    by_cases hx₂ : x₂ ∈ (B_r : Set (EuclideanSpace ℝ (Fin m)))
    · rw [Set.indicator_of_mem hx₂]
      have hpre_x₂ : ((fun x₁ : EuclideanSpace ℝ (Fin d) ↦ (x₁, x₂)) ⁻¹' S_prod) =
          ((1 - ∑ i : Fin m, |(r⁻¹ • x₂) i| ^ q) ^ (1 / q)) •
            (K : Set (EuclideanSpace ℝ (Fin d))) := by
        ext x₁
        have hmem := mem_lpMinkowskiSum_embed_smul_lpUnitBall_iff hp1 hpq hr K h0K x₁ x₂
        exact ⟨fun h ↦ (hmem.mp h).2, fun h ↦ hmem.mpr ⟨hx₂, h⟩⟩
      have hbase_nn : 0 ≤ 1 - ∑ i : Fin m, |(r⁻¹ • x₂) i| ^ q := by
        rw [ConvexBody.coe_smul, Set.mem_smul_set] at hx₂
        rcases hx₂ with ⟨y₂, hy₂, rfl⟩
        rw [inv_smul_smul₀ hr.ne']; exact sub_nonneg.mpr (ConvexBody.mem_lpUnitBall.mp hy₂)
      rw [hpre_x₂, Measure.addHaar_smul volume, finrank_euclideanSpace_fin,
        abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hbase_nn _) d), ← Real.rpow_natCast,
        ← Real.rpow_mul hbase_nn, one_div_mul_eq_div]
    · rw [Set.indicator_of_notMem hx₂]
      have hemp : ((fun x₁ : EuclideanSpace ℝ (Fin d) ↦ (x₁, x₂)) ⁻¹' S_prod) = ∅ := by
        ext x₁; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        exact hx₂ ((mem_lpMinkowskiSum_embed_smul_lpUnitBall_iff hp1 hpq hr K h0K x₁ x₂).mp hmem).1
      rw [hemp, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator B_r.isClosed.measurableSet,
    lintegral_mul_const' _ _ K.isCompact.measure_lt_top.ne, ENNReal.toReal_mul, ← measureReal_def]
  congr 1
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun y₂ ↦
    (1 - ∑ i : Fin m, |y₂ i| ^ q) ^ ((d : ℝ) / q)
  have hg_cont : Continuous g := by
    dsimp [g]; fun_prop (disch := positivity)
  have hlint_eq : (∫⁻ x₂ in (B_r : Set _), ENNReal.ofReal (g (r⁻¹ • x₂))).toReal =
      ∫ x₂ in (B_r : Set _), g (r⁻¹ • x₂) :=
    (integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem B_r.isClosed.measurableSet fun x₂ hx₂ ↦ by
        rw [ConvexBody.coe_smul, Set.mem_smul_set] at hx₂
        rcases hx₂ with ⟨y₂, hy₂, rfl⟩
        change 0 ≤ g (r⁻¹ • (r • y₂))
        rw [inv_smul_smul₀ hr.ne']
        exact Real.rpow_nonneg (sub_nonneg.mpr (ConvexBody.mem_lpUnitBall.mp hy₂)) _)
      ((hg_cont.comp (continuous_const_smul r⁻¹)).continuousOn.integrableOn_compact
        B_r.isCompact).aestronglyMeasurable).symm
  rw [hlint_eq]
  have hmap_smul : (volume.restrict (B_r : Set (EuclideanSpace ℝ (Fin m)))) =
      ENNReal.ofReal (r ^ m) •
        Measure.map (fun y₂ : EuclideanSpace ℝ (Fin m) ↦ r • y₂)
          (volume.restrict (ConvexBody.lpUnitBall m q hq1.le : Set _)) := by
    ext S hS
    rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_const_smul r).measurable hS,
      Measure.restrict_apply ((continuous_const_smul r).measurable hS)]
    have hpre_eq : ((fun y₂ : EuclideanSpace ℝ (Fin m) ↦ r • y₂) ⁻¹' S) ∩
        (ConvexBody.lpUnitBall m q hq1.le : Set _) = r⁻¹ • (S ∩ (B_r : Set _)) := by
      ext y₂; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set]
      constructor
      · rintro ⟨hyS, hyB⟩
        refine ⟨r • y₂, ⟨hyS, ?_⟩, inv_smul_smul₀ hr.ne' y₂⟩
        rw [ConvexBody.coe_smul, Set.mem_smul_set]; exact ⟨y₂, hyB, rfl⟩
      · rintro ⟨x₂, ⟨hxS, hxB⟩, rfl⟩
        rw [ConvexBody.coe_smul, Set.mem_smul_set] at hxB
        rcases hxB with ⟨y₂, hyB, rfl⟩
        rw [inv_smul_smul₀ hr.ne']; exact ⟨hxS, hyB⟩
    rw [hpre_eq, Measure.addHaar_smul volume r⁻¹, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (inv_pos.mpr hr) m), inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hr m),
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  rw [hmap_smul, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le m), smul_eq_mul]
  congr 1
  have hint_map := integral_map (μ := volume.restrict (ConvexBody.lpUnitBall m q hq1.le : Set _))
    (φ := fun y₂ : EuclideanSpace ℝ (Fin m) ↦ r • y₂)
    (continuous_const_smul r).aemeasurable (f := fun x₂ ↦ g (r⁻¹ • x₂))
    (hg_cont.comp (continuous_const_smul r⁻¹)).aestronglyMeasurable
  rw [hint_map]
  simp only [inv_smul_smul₀ hr.ne', lpBallSliceConstant, g]

/-- **Unscaled product Fubini volume formula**: for any convex body `K` in
`EuclideanSpace ℝ (Fin d)` containing `0`, $1 < p$, and Hölder conjugate $q$,
$\mathrm{vol}_{d + m}(K_{\mathrm{embed}} \oplus_p (B_q^m)_{\mathrm{embed}}) =
c(d, m, q) \mathrm{vol}_d(K)$. -/
theorem volume_real_lpMinkowskiSum_lpUnitBall {d m : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpq : Real.HolderConjugate p q)
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K) :
    let K_emb := K.map (lpEmbedLeft d m).toContinuousLinearMap
    let B_emb := (ConvexBody.lpUnitBall m q hpq.symm.lt.le).map
      (lpEmbedRight d m).toContinuousLinearMap
    have h0K_emb : (0 : EuclideanSpace ℝ (Fin (d + m))) ∈ K_emb :=
      zero_mem_map_convexBody _ h0K
    have h0B_emb : (0 : EuclideanSpace ℝ (Fin (d + m))) ∈ B_emb :=
      zero_mem_map_convexBody _ (by
        rw [ConvexBody.mem_lpUnitBall]; simp [Real.zero_rpow hpq.symm.pos.ne'])
    volume.real ((K_emb.lpMinkowskiSum (one_le_ennrealOfReal hp1.le) B_emb h0K_emb h0B_emb :
      ConvexBody (EuclideanSpace ℝ (Fin (d + m)))) : Set (EuclideanSpace ℝ (Fin (d + m)))) =
      lpBallSliceConstant d m q hpq.symm.lt.le *
        volume.real ((K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) := by
  simpa using volume_real_lpMinkowskiSum_smul_lpUnitBall hp1 hpq zero_lt_one K h0K

end Papers.arxiv_2608_24081
