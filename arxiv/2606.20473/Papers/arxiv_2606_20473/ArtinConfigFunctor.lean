module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473v1, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 Illia E. Rohozhkin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.ArtinHalfTwists
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Canonical Groupoid Functors from `ColB(n)` to Configuration Spaces

Formalization of the canonical functors from `ColoredBraidGroupoid n` into
`TopologicalColoredBraid` and `FundamentalGroupoid (OrderedConfigurationSpace U (Fin n))` for
open balls, open subsets, arbitrary ball-contained basepoints, and convex open subsets
(`main-en.tex` Sections 1.3 and 3.1).

## Main declarations

- `Papers.arxiv_2606_20473.toTopologicalColoredBraidStd`,
  `Papers.arxiv_2606_20473.toTopologicalColoredBraid`: canonical groupoid functors
  `ColoredBraidGroupoid n ⥤ TopologicalColoredBraid p₀`.
- `Papers.arxiv_2606_20473.ballEmbed`, `Papers.arxiv_2606_20473.ballBasepoint`,
  `Papers.arxiv_2606_20473.braidToBallPath`,
  `Papers.arxiv_2606_20473.toFundamentalGroupoidInBall`,
  `Papers.arxiv_2606_20473.exists_toFundamentalGroupoidInOpen`: open-ball embedding,
  canonical ball basepoint, and induced functors into `FundamentalGroupoid`.
- `Papers.arxiv_2606_20473.toFundamentalGroupoidInBallVia`,
  `Papers.arxiv_2606_20473.toFundamentalGroupoidInBallAt`,
  `Papers.arxiv_2606_20473.pathConnectedSpace_orderedConfig_of_ball`,
  `Papers.arxiv_2606_20473.pathConnectedSpace_orderedConfig_of_convex_ball`,
  `Papers.arxiv_2606_20473.toFundamentalGroupoidInConvexOpen`: path-connectedness and direct
  open-ball / convex-open functors starting at arbitrary basepoints `p₀`.

## Source correspondence

- `main-en.tex` Section 1.3 (`L127--147`) and Section 3.1.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory Topology PaperLib.Topology

/-! ### 1. Functors to `TopologicalColoredBraid` -/

private lemma trans_cast_cast_gen {X : Type*} [TopologicalSpace X]
    {a a' b₁ b₂ b' c c' : X} (ha : a' = a) (hb₁ : b' = b₁) (hb₂ : b' = b₂) (hc : c' = c)
    (p : Path.Homotopic.Quotient a b₁) (q : Path.Homotopic.Quotient b₂ c) :
    (p.cast ha hb₁).trans (q.cast hb₂ hc) =
      (p.trans (q.cast (hb₁.symm.trans hb₂) rfl)).cast ha hc := by
  subst ha hb₁ hb₂ hc; simp

private lemma trans_cast_right_gen {X : Type*} [TopologicalSpace X]
    {a b b' c c' : X} (p : Path.Homotopic.Quotient a b') (q : Path.Homotopic.Quotient b c)
    (hb : b' = b) (hc : c' = c) :
    p.trans (q.cast hb hc) = (p.trans (q.cast hb rfl)).cast rfl hc := by
  subst hb hc; simp

private lemma quotSmul_congr_gen {X : Type*} [TopologicalSpace X] {I : Type*}
    {σ τ : Equiv.Perm I} (h : σ = τ) {a b : OrderedConfigurationSpace X I}
    (γ : Path.Homotopic.Quotient a b) :
    quotSmul σ γ = (quotSmul τ γ).cast (by rw [h]) (by rw [h]) := by
  subst h; simp

private lemma braidToPath_congr {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {e : ↥(boxSet n) → Y} (he : IsEmbedding e) (p₀ : OrderedConfigurationSpace Y (Fin n))
    (hp₀ : OrderedConfigurationSpace.mapOfEmbedding he (stdBoxConfig n) = p₀)
    {b b' : TauCeti.BraidGroup n} (h : b = b') :
    braidToPath he p₀ hp₀ b = (braidToPath he p₀ hp₀ b').cast rfl (by rw [h]) := by
  subst h; simp

/-- Canonical groupoid functor `ColB(n) ⥤ TopologicalColoredBraid (stdConfig n)` sending each
abstract Artin braid morphism to its path-homotopy class in planar configuration space. -/
noncomputable def toTopologicalColoredBraidStd (n : ℕ) :
    ColoredBraidGroupoid n ⥤ TopologicalColoredBraid (stdConfig n) where
  obj c := ⟨c.coloring⟩
  map {c₁ c₂} f :=
    (quotSmul c₁.coloring
      (braidToPath IsEmbedding.subtypeVal (stdConfig n) (mapOfEmbedding_val_stdBoxConfig n)
        f.braid)).cast
      (TopologicalColoredBraid.config_def ⟨c₁.coloring⟩)
      (by rw [TopologicalColoredBraid.config_def, ← mul_smul, f.coloring_eq])
  map_id c := by
    dsimp; rw [braidToPath_one]
    simp only [quotSmul_cast, quotSmul_refl, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.refl_cast]; rfl
  map_comp {c₁ c₂ c₃} f g := by
    change ((quotSmul c₁.coloring _).cast _ _) =
      Path.Homotopic.Quotient.trans ((quotSmul c₁.coloring _).cast _ _)
        ((quotSmul c₂.coloring _).cast _ _)
    rw [braidToPath_congr _ _ _ (ColoredBraidGroupoid.comp_braid f g), quotSmul_cast,
      Path.Homotopic.Quotient.cast_cast, braidToPath_mul, trans_cast_cast_gen]
    simp only [quotSmul_cast, quotSmul_trans, quotSmul_quotSmul,
      quotSmul_congr_gen f.coloring_eq.symm, Path.Homotopic.Quotient.cast_cast]
    rw [trans_cast_right_gen]; simp only [Path.Homotopic.Quotient.cast_cast]

lemma toTopologicalColoredBraidStd_obj (n : ℕ) (c : ColoredBraidGroupoid n) :
    (toTopologicalColoredBraidStd n).obj c = ⟨c.coloring⟩ := by
  unfold toTopologicalColoredBraidStd; rfl

/-- Canonical groupoid functor `ColB(n) ⥤ TopologicalColoredBraid p₀` for any planar ordered
basepoint configuration `p₀`. -/
noncomputable def toTopologicalColoredBraid {n : ℕ}
    (p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    ColoredBraidGroupoid n ⥤ TopologicalColoredBraid p₀ :=
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  let _ := OrderedConfigurationSpace.pathConnectedSpace_of_one_lt_rank hrank (Fin n)
  toTopologicalColoredBraidStd n ⋙
    TopologicalColoredBraid.transportTopologicalColoredBraid
      (PathConnectedSpace.somePath p₀ (stdConfig n))

/-! ### 2. Open-Ball Embeddings and Functors into `FundamentalGroupoid` -/

/-- Affine embedding of the bounding box `↥(boxSet n)` into `U` via an open ball
`Metric.ball c r ⊆ U`. -/
noncomputable def ballEmbed {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (n : ℕ) : ↥(boxSet n) → U :=
  let s : ℝ := r / (2 * ((n : ℝ) + 2))
  let hs : 0 < s := div_pos hr (by positivity)
  let mid : EuclideanSpace ℝ (Fin 2) := planePt (((n : ℝ) + 1) / 2) 0
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ c + s • (w - mid)
  Set.codRestrict (A ∘ Subtype.val) U (fun v ↦ hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [Function.comp_apply, A]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    obtain ⟨hv0, hv1⟩ := mem_boxSet_iff.mp v.2
    have hsq : ‖v.1 - mid‖ ^ 2 < ((n : ℝ) + 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mid, planePt_zero, planePt_one,
        sub_zero]
      have ha : |v.1 0 - ((n : ℝ) + 1) / 2| ≤ (n : ℝ) + 1 :=
        abs_le.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩
      have hb : |v.1 1| ≤ 1 := abs_le.mpr ⟨hv1.1, hv1.2⟩
      nlinarith [abs_le.mp ha, abs_le.mp hb, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hw : ‖v.1 - mid‖ < (n : ℝ) + 2 := by
      nlinarith [norm_nonneg (v.1 - mid), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc s * ‖v.1 - mid‖ < s * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left hw hs
      _ = r / 2 := by simp only [s]; field_simp
      _ < r := half_lt_self hr))

/-- `ballEmbed c hr hball n` is a topological embedding. -/
lemma isEmbedding_ballEmbed {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (n : ℕ) : IsEmbedding (ballEmbed c hr hball n) := by
  let s : ℝ := r / (2 * ((n : ℝ) + 2))
  let hs : 0 < s := div_pos hr (by positivity)
  let mid : EuclideanSpace ℝ (Fin 2) := planePt (((n : ℝ) + 1) / 2) 0
  let hA : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun w ↦ c + s • (w - mid)
      invFun := fun y ↦ mid + s⁻¹ • (y - c)
      left_inv := fun w ↦ by simp [smul_smul, hs.ne']
      right_inv := fun y ↦ by simp [smul_smul, hs.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (hA.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict U _

/-- Planar basepoint configuration inside an open ball `Metric.ball c r ⊆ U`. -/
noncomputable def ballBasepoint {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (n : ℕ) : OrderedConfigurationSpace U (Fin n) :=
  OrderedConfigurationSpace.mapOfEmbedding (isEmbedding_ballEmbed c hr hball n) (stdBoxConfig n)

/-- Points of `ballBasepoint c hr hball n` lie inside the ambient open ball `Metric.ball c r`. -/
lemma ballBasepoint_mem_ball {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (n : ℕ) (k : Fin n) :
    (ballBasepoint c hr hball n k : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball c r := by
  rw [ballBasepoint, OrderedConfigurationSpace.mapOfEmbedding_apply, ballEmbed]
  change (c + (r / (2 * ((n : ℝ) + 2))) •
    ((stdBoxConfig n k : EuclideanSpace ℝ (Fin 2)) - planePt (((n : ℝ) + 1) / 2) 0)) ∈
    Metric.ball c r
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  set v := stdBoxConfig n k
  let s : ℝ := r / (2 * ((n : ℝ) + 2))
  have hs : 0 < s := div_pos hr (by positivity)
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  obtain ⟨hv0, hv1⟩ := mem_boxSet_iff.mp v.2
  have hsq : ‖v.1 - planePt (((n : ℝ) + 1) / 2) 0‖ ^ 2 < ((n : ℝ) + 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, planePt_zero, planePt_one, sub_zero]
    have ha : |v.1 0 - ((n : ℝ) + 1) / 2| ≤ (n : ℝ) + 1 :=
      abs_le.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩
    have hb : |v.1 1| ≤ 1 := abs_le.mpr ⟨hv1.1, hv1.2⟩
    nlinarith [abs_le.mp ha, abs_le.mp hb, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hw : ‖v.1 - planePt (((n : ℝ) + 1) / 2) 0‖ < (n : ℝ) + 2 := by
    nlinarith [norm_nonneg (v.1 - planePt (((n : ℝ) + 1) / 2) 0),
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc s * ‖v.1 - planePt (((n : ℝ) + 1) / 2) 0‖ < s * ((n : ℝ) + 2) :=
        mul_lt_mul_of_pos_left hw hs
    _ = r / 2 := by simp only [s]; field_simp
    _ < r := half_lt_self hr

/-- Homotopy class of paths at `ballBasepoint c hr hball n` inside
`OrderedConfigurationSpace U (Fin n)` associated to a braid `b : TauCeti.BraidGroup n`. -/
noncomputable def braidToBallPath {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} (b : TauCeti.BraidGroup n) :
    Path.Homotopic.Quotient (ballBasepoint c hr hball n)
      ((TauCeti.BraidGroup.permHom n b)⁻¹ • ballBasepoint c hr hball n) :=
  braidToPath (isEmbedding_ballEmbed c hr hball n) (ballBasepoint c hr hball n) rfl b

lemma braidToBallPath_one {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (n : ℕ) :
    braidToBallPath c hr hball (n := n) 1 =
      (Path.Homotopic.Quotient.refl (ballBasepoint c hr hball n)).cast rfl (by simp) :=
  braidToPath_one _ _ rfl

lemma braidToBallPath_mul {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} (b₂ b₁ : TauCeti.BraidGroup n) :
    braidToBallPath c hr hball (b₂ * b₁) =
      ((braidToBallPath c hr hball b₁).trans
        (quotSmul (TauCeti.BraidGroup.permHom n b₁)⁻¹ (braidToBallPath c hr hball b₂))).cast rfl
        (by rw [map_mul, mul_inv_rev, mul_smul]) :=
  braidToPath_mul _ _ rfl b₂ b₁

private lemma braidToBallPath_congr {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} {b b' : TauCeti.BraidGroup n} (h : b = b') :
    braidToBallPath c hr hball b = (braidToBallPath c hr hball b').cast rfl (by rw [h]) := by
  subst h; simp

/-- Canonical groupoid functor from `ColB(n)` to
`FundamentalGroupoid (OrderedConfigurationSpace U (Fin n))` for any open ball
`Metric.ball c r ⊆ U`. -/
noncomputable def toFundamentalGroupoidInBall {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (n : ℕ) :
    ColoredBraidGroupoid n ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n)) where
  obj col := FundamentalGroupoid.mk (col.coloring • ballBasepoint c hr hball n)
  map {c₁ c₂} f := FundamentalGroupoid.fromPath <|
    (quotSmul c₁.coloring (braidToBallPath c hr hball f.braid)).cast rfl
      (by rw [← mul_smul, f.coloring_eq])
  map_id col := by
    dsimp; rw [braidToBallPath_one]
    simp only [quotSmul_cast, quotSmul_refl, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.refl_cast]; rfl
  map_comp {c₁ c₂ c₃} f g := by
    change FundamentalGroupoid.fromPath ((quotSmul c₁.coloring _).cast rfl _) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.trans
        ((quotSmul c₁.coloring _).cast rfl _) (quotSmul c₂.coloring _ |>.cast rfl _))
    rw [braidToBallPath_congr c hr hball (ColoredBraidGroupoid.comp_braid f g),
      quotSmul_cast, Path.Homotopic.Quotient.cast_cast,
      braidToBallPath_mul, trans_cast_cast_gen]
    simp only [quotSmul_cast, quotSmul_trans, quotSmul_quotSmul,
      quotSmul_congr_gen f.coloring_eq.symm, Path.Homotopic.Quotient.cast_cast]
    rw [trans_cast_right_gen]; simp only [Path.Homotopic.Quotient.cast_cast]

lemma toFundamentalGroupoidInBall_obj {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (n : ℕ) (col : ColoredBraidGroupoid n) :
    (toFundamentalGroupoidInBall c hr hball n).obj col =
      FundamentalGroupoid.mk (col.coloring • ballBasepoint c hr hball n) := by
  unfold toFundamentalGroupoidInBall; rfl

/-- Any nonempty open subset `U ⊆ ℝ²` admits a configuration basepoint `p₀` and a canonical
functor `ColB(n) ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n))`. -/
theorem exists_toFundamentalGroupoidInOpen (n : ℕ) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ p₀ : OrderedConfigurationSpace U (Fin n),
      ∃ F : ColoredBraidGroupoid n ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n)),
        ∀ col : ColoredBraidGroupoid n, (F.obj col).as = col.coloring • p₀ := by
  obtain ⟨c, hc⟩ := hU_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open c hc
  exact ⟨ballBasepoint c hr hball n, toFundamentalGroupoidInBall c hr hball n, fun _ ↦ rfl⟩

/-! ### 3. Basepoint Transport in Balls and Convex Open Subsets -/

/-- Direct functor `ColB(n) ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n))`
starting at any basepoint `p₀` connected to `ballBasepoint c hr hball n` by a path `α`. -/
noncomputable def toFundamentalGroupoidInBallVia {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} {p₀ : OrderedConfigurationSpace U (Fin n)}
    (α : Path p₀ (ballBasepoint c hr hball n)) :
    ColoredBraidGroupoid n ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n)) where
  obj col := FundamentalGroupoid.mk (col.coloring • p₀)
  map {c₁ c₂} f :=
    FundamentalGroupoid.fromPath (quotSmul c₁.coloring (Path.Homotopic.Quotient.mk α)) ≫
      (toFundamentalGroupoidInBall c hr hball n).map f ≫
        FundamentalGroupoid.fromPath (quotSmul c₂.coloring (Path.Homotopic.Quotient.mk α)).symm
  map_id col := by
    let F := toFundamentalGroupoidInBall c hr hball n
    let q : FundamentalGroupoid.mk (col.coloring • p₀) ⟶ F.obj col :=
      FundamentalGroupoid.fromPath (quotSmul col.coloring (Path.Homotopic.Quotient.mk α))
    let q' : F.obj col ⟶ FundamentalGroupoid.mk (col.coloring • p₀) :=
      FundamentalGroupoid.fromPath (quotSmul col.coloring (Path.Homotopic.Quotient.mk α)).symm
    change q ≫ F.map (𝟙 col) ≫ q' = 𝟙 _
    rw [F.map_id col, Category.id_comp]
    exact Path.Homotopic.Quotient.trans_symm _
  map_comp {c₁ c₂ c₃} f g := by
    let F := toFundamentalGroupoidInBall c hr hball n
    let q : ∀ col : ColoredBraidGroupoid n,
        FundamentalGroupoid.mk (col.coloring • p₀) ⟶ F.obj col :=
      fun col ↦ FundamentalGroupoid.fromPath
        (quotSmul col.coloring (Path.Homotopic.Quotient.mk α))
    let q' : ∀ col : ColoredBraidGroupoid n,
        F.obj col ⟶ FundamentalGroupoid.mk (col.coloring • p₀) :=
      fun col ↦ FundamentalGroupoid.fromPath
        (quotSmul col.coloring (Path.Homotopic.Quotient.mk α)).symm
    have hinv : q' c₂ ≫ q c₂ = 𝟙 (F.obj c₂) :=
      Path.Homotopic.Quotient.symm_trans _
    change q c₁ ≫ F.map (f ≫ g) ≫ q' c₃ =
      (q c₁ ≫ F.map f ≫ q' c₂) ≫ (q c₂ ≫ F.map g ≫ q' c₃)
    rw [F.map_comp f g]
    simp only [Category.assoc]
    rw [← Category.assoc (q' c₂) (q c₂), hinv, Category.id_comp]

lemma toFundamentalGroupoidInBallVia_obj {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} {p₀ : OrderedConfigurationSpace U (Fin n)}
    (α : Path p₀ (ballBasepoint c hr hball n)) (col : ColoredBraidGroupoid n) :
    (toFundamentalGroupoidInBallVia c hr hball α).obj col =
      FundamentalGroupoid.mk (col.coloring • p₀) := by
  unfold toFundamentalGroupoidInBallVia; rfl

private noncomputable def planeHomeomorphBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) : EuclideanSpace ℝ (Fin 2) ≃ₜ ↥(Metric.ball c r) :=
  (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r).symm).trans
      ((OpenPartialHomeomorph.univBall c r).toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target c hr))))

/-- The ordered `n`-point configuration space of any open planar ball `Metric.ball c r` is
path-connected. -/
theorem pathConnectedSpace_orderedConfig_of_ball (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (n : ℕ) :
    PathConnectedSpace (OrderedConfigurationSpace (↥(Metric.ball c r)) (Fin n)) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  let _ := OrderedConfigurationSpace.pathConnectedSpace_of_one_lt_rank hrank (Fin n)
  exact (OrderedConfigurationSpace.congrHomeomorph (planeHomeomorphBall c hr)).pathConnectedSpace

/-- Any configuration `p₀ : OrderedConfigurationSpace U (Fin n)` whose points lie in an open ball
`Metric.ball c r ⊆ U` is joined by a continuous path inside `OrderedConfigurationSpace U (Fin n)`
to `ballBasepoint c hr hball n`. -/
theorem joined_ballBasepoint_of_mem_ball {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} (p₀ : OrderedConfigurationSpace U (Fin n))
    (hp₀ : ∀ k : Fin n, (p₀ k : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball c r) :
    Joined p₀ (ballBasepoint c hr hball n) := by
  let _ := pathConnectedSpace_orderedConfig_of_ball c hr n
  let p₀B : OrderedConfigurationSpace (↥(Metric.ball c r)) (Fin n) :=
    ⟨fun k ↦ ⟨(p₀ k : EuclideanSpace ℝ (Fin 2)), hp₀ k⟩, fun a b hab ↦ by
      have hv : (p₀ a : EuclideanSpace ℝ (Fin 2)) = p₀ b :=
        congrArg (Subtype.val (p := (· ∈ Metric.ball c r))) hab
      exact p₀.injective (Subtype.ext hv)⟩
  let qB : OrderedConfigurationSpace (↥(Metric.ball c r)) (Fin n) :=
    ⟨fun k ↦ ⟨(ballBasepoint c hr hball n k : EuclideanSpace ℝ (Fin 2)),
        ballBasepoint_mem_ball c hr hball n k⟩,
      fun a b hab ↦ by
        have hv : (ballBasepoint c hr hball n a : EuclideanSpace ℝ (Fin 2)) =
            ballBasepoint c hr hball n b :=
          congrArg (Subtype.val (p := (· ∈ Metric.ball c r))) hab
        exact (ballBasepoint c hr hball n).injective (Subtype.ext hv)⟩
  have hmap := (PathConnectedSpace.somePath p₀B qB).map
    (OrderedConfigurationSpace.mapOfEmbedding (I := Fin n) (IsEmbedding.inclusion hball)).continuous
  refine ⟨hmap.cast ?_ ?_⟩
  · ext k : 1; apply Subtype.ext
    rw [OrderedConfigurationSpace.mapOfEmbedding_apply]; rfl
  · ext k : 1; apply Subtype.ext
    rw [OrderedConfigurationSpace.mapOfEmbedding_apply]; rfl

/-- Canonical groupoid functor `ColB(n) ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n))`
starting directly at any configuration `p₀` inside an open ball `Metric.ball c r ⊆ U`. -/
noncomputable def toFundamentalGroupoidInBallAt {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} (p₀ : OrderedConfigurationSpace U (Fin n))
    (hp₀ : ∀ k : Fin n, (p₀ k : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball c r) :
    ColoredBraidGroupoid n ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n)) :=
  toFundamentalGroupoidInBallVia c hr hball
    (joined_ballBasepoint_of_mem_ball c hr hball p₀ hp₀).somePath

lemma toFundamentalGroupoidInBallAt_obj {U : Set (EuclideanSpace ℝ (Fin 2))}
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {n : ℕ} (p₀ : OrderedConfigurationSpace U (Fin n))
    (hp₀ : ∀ k : Fin n, (p₀ k : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball c r)
    (col : ColoredBraidGroupoid n) :
    (toFundamentalGroupoidInBallAt c hr hball p₀ hp₀).obj col =
      FundamentalGroupoid.mk (col.coloring • p₀) := by
  unfold toFundamentalGroupoidInBallAt toFundamentalGroupoidInBallVia; rfl

/-- The ordered `n`-point configuration space of any convex planar set containing an open ball
(such as any nonempty open convex subset of `ℝ²`) is path-connected. -/
theorem pathConnectedSpace_orderedConfig_of_convex_ball {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_conv : Convex ℝ U) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ U) (n : ℕ) :
    PathConnectedSpace (OrderedConfigurationSpace U (Fin n)) := by
  refine ⟨⟨ballBasepoint c hr hball n⟩, fun p q ↦ ?_⟩
  have hjoin : ∀ u : OrderedConfigurationSpace U (Fin n),
      Joined u (ballBasepoint c hr hball n) := fun u ↦ by
    let R : ℝ := 1 + ∑ k : Fin n, ‖(u k : EuclideanSpace ℝ (Fin 2)) - c‖
    have hR : 0 < R :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    let δ : ℝ := min 1 ((r / 2) / R)
    have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hr) hR)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hcU : c ∈ U := hball (Metric.mem_ball_self hr)
    let γ : unitInterval → OrderedConfigurationSpace U (Fin n) := fun t ↦
      { toFun := fun k ↦
          ⟨(1 - (t : ℝ) * (1 - δ)) • (u k : EuclideanSpace ℝ (Fin 2)) +
              ((t : ℝ) * (1 - δ)) • c, by
            have hw0 : 0 ≤ (t : ℝ) * (1 - δ) := mul_nonneg t.2.1 (sub_nonneg.mpr hδ1)
            have hw1 : (t : ℝ) * (1 - δ) ≤ 1 := by
              have hle : (t : ℝ) * (1 - δ) ≤ 1 * (1 - δ) :=
                mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr hδ1)
              linarith
            exact hU_conv (u k).2 hcU (sub_nonneg.mpr hw1) hw0 (sub_add_cancel _ _)⟩
        injective' := fun i j hij ↦ by
          have hpos : (1 - (t : ℝ) * (1 - δ)) ≠ 0 := by
            have hle : (t : ℝ) * (1 - δ) ≤ 1 - δ :=
              mul_le_of_le_one_left (sub_nonneg.mpr hδ1) t.2.2
            linarith
          have hsmul := add_right_cancel (congrArg Subtype.val hij)
          exact u.injective (Subtype.ext (smul_right_injective _ hpos hsmul)) }
    have hcont : Continuous γ := by
      rw [OrderedConfigurationSpace.continuous_iff]; intro k
      exact Continuous.subtype_mk (((continuous_const.sub
        ((continuous_subtype_val.comp continuous_id).mul continuous_const)).smul
        continuous_const).add (((continuous_subtype_val.comp continuous_id).mul
        continuous_const).smul continuous_const)) _
    let uBall : OrderedConfigurationSpace U (Fin n) := γ 1
    have huBall : ∀ k : Fin n, (uBall k : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball c r := fun k ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : (uBall k : EuclideanSpace ℝ (Fin 2)) - c =
          δ • ((u k : EuclideanSpace ℝ (Fin 2)) - c) := by
        simp only [uBall, γ, OrderedConfigurationSpace.mk_apply, Set.Icc.coe_one, one_mul,
          sub_sub_cancel]; module
      rw [heq, norm_smul, Real.norm_of_nonneg hδ0.le]
      have hnorm : ‖(u k : EuclideanSpace ℝ (Fin 2)) - c‖ ≤ R :=
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg ((u j : EuclideanSpace ℝ (Fin 2)) - c))
          (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
      calc δ * ‖(u k : EuclideanSpace ℝ (Fin 2)) - c‖
          ≤ ((r / 2) / R) * R := mul_le_mul (min_le_right _ _) hnorm (norm_nonneg _)
            (div_nonneg (half_pos hr).le hR.le)
        _ = r / 2 := div_mul_cancel₀ _ hR.ne'
        _ < r := half_lt_self hr
    have hp1 : Joined u uBall :=
      ⟨⟨⟨γ, hcont⟩, by ext k; simp [γ], rfl⟩⟩
    exact hp1.trans (joined_ballBasepoint_of_mem_ball c hr hball uBall huBall)
  exact (hjoin p).trans (hjoin q).symm

/-- Canonical groupoid functor `ColB(n) ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n))`
starting at any configuration `p₀` inside a nonempty open convex subset `U ⊆ ℝ²`. -/
noncomputable def toFundamentalGroupoidInConvexOpen {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ}
    (p₀ : OrderedConfigurationSpace U (Fin n)) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ U) :
    ColoredBraidGroupoid n ⥤ FundamentalGroupoid (OrderedConfigurationSpace U (Fin n)) :=
  let _ := hU_open
  let _ := pathConnectedSpace_orderedConfig_of_convex_ball hU_conv c hr hball n
  toFundamentalGroupoidInBallVia c hr hball (PathConnectedSpace.somePath p₀ _)

lemma toFundamentalGroupoidInConvexOpen_obj {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ}
    (p₀ : OrderedConfigurationSpace U (Fin n)) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ U) (col : ColoredBraidGroupoid n) :
    (toFundamentalGroupoidInConvexOpen hU_open hU_conv p₀ c hr hball).obj col =
      FundamentalGroupoid.mk (col.coloring • p₀) := by
  unfold toFundamentalGroupoidInConvexOpen toFundamentalGroupoidInBallVia; rfl

end Papers.arxiv_2606_20473
