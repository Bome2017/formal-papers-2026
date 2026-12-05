module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Ahmad Edalatpanah, "The Awareness
   Logic of Ambiguity (ALA): Triadic Interpretive States and Their Structure-Preserving
   Operational Core", arXiv:2608.15093 (v1), https://arxiv.org/abs/2608.15093v1, DOI:
   https://doi.org/10.22105/jfea.2026.582827.2294. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15093.CognitiveOrder
public import PaperLib.Order.Lattice.TriangularNormDuality

/-!
# Role-Preserving Arithmetic Operations

This module formalizes the role-preserving arithmetic layer of Edalatpanah's *The Awareness Logic
of Ambiguity (ALA)* (`arXiv:2608.15093v1`), under standard Lean axioms.

## Main declarations

- Scalar connectors: `coe_algebraicSum_factor` (reusing `SNorm.product`), `hamacherFun`,
  `hamacherTNorm`, `basic_S_H_boundaries`, `basic_S_H_ineq_chain`, `product_le_hamacherTNorm`,
  `hamacherTNorm_le_godel`, `not_isDualTSNorm_hamacherTNorm_product`.
- Floor-guarded restraint connectors: `floorNormOrderIso`,
  `floorGuardedH`, `floorGuardedS`, and transported algebraic/order laws.
- $N$-ary connectors: `naryS`, `naryH`, `coe_naryS`, `naryH_pos`,
  `inv_coe_naryH`, `naryH_eq_zero_of_exists_zero`, `naryS_mono`, `naryH_mono`.
- ALA arithmetic: `alaAdd`
  (`⊕ₐ`), `alaMul` (`⊗ₐ`), `naryAlaAdd`, `naryAlaMul`, boundary laws, and cognitive monotonicity.
- Scalar multiplication & powers: `sPow`, `hPow`, `alaSMul`, `alaPow`, monotonicity, and
  natural-number agreement (`alaSMul_natCast`, `alaPow_natCast`).
- Algebraic structure: `alaAddCommMonoid`, `alaMulCommMonoid`,
  `commutative_monoids`, `arithmetic_order_compatibility`.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`):

- `\label{rem:restraint-floor}`: `floorNormOrderIso`, `floorGuardedH`, `floorGuardedS`,
  `floor_le_floorGuardedH`, `floor_le_floorGuardedS`, `floorGuardedH_comm`, `floorGuardedH_assoc`,
  `floorGuardedH_mono`, `floorGuardedS_comm`, `floorGuardedS_assoc`, `floorGuardedS_mono`.
- `\label{eq:algebraic-sum}`, and `\label{lem:basic-S-H}`:
  `coe_algebraicSum_factor`, `hamacherFun`, `hamacherTNorm`, `basic_S_H_boundaries`,
  `basic_S_H_ineq_chain`, `product_le_hamacherTNorm`, `hamacherTNorm_le_godel`,
  `not_isDualTSNorm_hamacherTNorm_product`.
- `\label{lem:nary-identities}`: `naryS`, `naryH`,
  `coe_naryS`, `naryH_pos`, `inv_coe_naryH`, `naryH_eq_zero_of_exists_zero`, `naryS_mono`,
  `naryH_mono`.
- `\label{def:interpretive-addition}`, and
  `\label{prop:addition-monotonicity}`: `alaAdd`,
  `alaAdd_comm`, `alaAdd_assoc`, `alaAdd_bot`, `bot_alaAdd`, `alaAdd_top`, `top_alaAdd`,
  `alaAdd_mono_left`, `alaAdd_mono`, `naryAlaAdd`.
- `\label{def:interpretive-multiplication}`, and
  `\label{prop:multiplication-monotonicity}`: `alaMul`, `alaMul_comm`, `alaMul_assoc`,
  `alaMul_top`, `top_alaMul`, `alaMul_bot`, `bot_alaMul`, `alaMul_mono_left`, `alaMul_mono`,
  `naryAlaMul`.
- `\label{def:scalar-multiplication}` and
  `\label{prop:scalar-multiplication-closure}`: `sPow`, `hPow`, `alaSMul`, `alaSMul_mono`,
  `alaSMul_natCast`.
- `\label{def:interpretive-power}` and
  `\label{prop:powers-closure}`: `alaPow`, `alaPow_mono`, `alaPow_natCast`.
- `\label{thm:commutative-monoids}` and `\label{thm:arithmetic-order-compatibility}`:
  `alaAddCommMonoid`, `alaMulCommMonoid`, `commutative_monoids`,
  `arithmetic_order_compatibility`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Scalar Connectors: Algebraic Sum and Hamacher Product -/

/-- Factored real-valued formula for the algebraic sum $S(x, y) = 1 - (1 - x)(1 - y)$. -/
lemma coe_algebraicSum_factor (x y : unitInterval) :
    (SNorm.product x y : ℝ) = 1 - (1 - (x : ℝ)) * (1 - (y : ℝ)) := by
  rw [SNorm.coe_product]; ring

/-- Positivity of the denominator $x + y - xy$ whenever $(x, y) \ne (0, 0)$ in $[0, 1]^2$. -/
lemma algebraicSum_pos_of_ne {x y : unitInterval} (h : ¬ (x = 0 ∧ y = 0)) :
    0 < (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) := by
  have hne : SNorm.product x y ≠ 0 := mt (SNorm.product.eq_zero_iff).mp h
  have hpos : 0 < (SNorm.product x y : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg _) (fun h0 ↦ hne (Subtype.ext h0.symm))
  rwa [SNorm.coe_product] at hpos

/-- Upper bound $xy \le x + y - xy$ on $[0, 1]^2$, guaranteeing closure of the Hamacher product. -/
lemma mul_le_algebraicSum (x y : unitInterval) :
    (x : ℝ) * (y : ℝ) ≤ (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) := by
  have hx0 := unitInterval.nonneg x; have hx1 := unitInterval.le_one x
  have hy0 := unitInterval.nonneg y; have hy1 := unitInterval.le_one y
  nlinarith

/-- The parameter-zero Hamacher product on $[0, 1]$, defined by
$H(x, y) = xy / (x + y - xy)$ for $(x, y) \ne (0, 0)$ and $H(0, 0) = 0$. -/
noncomputable def hamacherFun (x y : unitInterval) : unitInterval := by
  classical
  exact if h : x = 0 ∧ y = 0 then 0
  else
    ⟨(x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)),
      div_nonneg (mul_nonneg (unitInterval.nonneg x) (unitInterval.nonneg y))
        (algebraicSum_pos_of_ne h).le,
      (div_le_one (algebraicSum_pos_of_ne h)).mpr (mul_le_algebraicSum x y)⟩

/-- Boundary value of the Hamacher product at the origin: $H(0, 0) = 0$. -/
lemma hamacherFun_zero_zero : hamacherFun 0 0 = 0 := by
  classical simp [hamacherFun]

/-- Real-valued formula for the Hamacher product away from $(0, 0)$:
$H(x, y) = xy / (x + y - xy)$. -/
lemma coe_hamacherFun_of_ne {x y : unitInterval} (h : ¬ (x = 0 ∧ y = 0)) :
    (hamacherFun x y : ℝ) = (x : ℝ) * (y : ℝ) / ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) := by
  classical simp [hamacherFun, h]

/-- Left absorbing boundary of the Hamacher product: $H(0, y) = 0$. -/
@[simp]
lemma hamacherFun_zero_left (y : unitInterval) : hamacherFun 0 y = 0 := by
  by_cases hy : y = 0
  · subst hy; exact hamacherFun_zero_zero
  · ext; rw [coe_hamacherFun_of_ne (fun h ↦ hy h.2)]; simp

/-- Right absorbing boundary of the Hamacher product: $H(x, 0) = 0$. -/
@[simp]
lemma hamacherFun_zero_right (x : unitInterval) : hamacherFun x 0 = 0 := by
  by_cases hx : x = 0
  · subst hx; exact hamacherFun_zero_zero
  · ext; rw [coe_hamacherFun_of_ne (fun h ↦ hx h.1)]; simp

/-- Left neutral boundary of the Hamacher product: $H(1, y) = y$. -/
@[simp]
lemma hamacherFun_one_left (y : unitInterval) : hamacherFun 1 y = y := by
  ext; rw [coe_hamacherFun_of_ne (fun h ↦ one_ne_zero h.1)]; simp

/-- Right neutral boundary of the Hamacher product: $H(x, 1) = x$. -/
@[simp]
lemma hamacherFun_one_right (x : unitInterval) : hamacherFun x 1 = x := by
  ext; rw [coe_hamacherFun_of_ne (fun h ↦ one_ne_zero h.2)]; simp

/-- Positivity of the Hamacher product on positive inputs: $x > 0, y > 0 \implies H(x, y) > 0$. -/
lemma hamacherFun_pos_of_pos {x y : unitInterval} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) :
    0 < (hamacherFun x y : ℝ) := by
  have hne : ¬ (x = 0 ∧ y = 0) := fun h ↦ by rw [h.1] at hx; exact lt_irrefl _ hx
  rw [coe_hamacherFun_of_ne hne]
  exact div_pos (mul_pos hx hy) (algebraicSum_pos_of_ne hne)

/-- Reciprocal identity for the Hamacher product on positive inputs:
$H(x, y)^{-1} = x^{-1} + y^{-1} - 1$. -/
lemma inv_coe_hamacherFun {x y : unitInterval} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) :
    ((hamacherFun x y : ℝ))⁻¹ = (x : ℝ)⁻¹ + (y : ℝ)⁻¹ - 1 := by
  have hne : ¬ (x = 0 ∧ y = 0) := fun h ↦ by rw [h.1] at hx; exact lt_irrefl _ hx
  rw [coe_hamacherFun_of_ne hne]
  have hxne : (x : ℝ) ≠ 0 := hx.ne'
  have hyne : (y : ℝ) ≠ 0 := hy.ne'
  have hden : (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) ≠ 0 := (algebraicSum_pos_of_ne hne).ne'
  field_simp [hxne, hyne, hden]; ring

/-- Commutativity of `hamacherFun`: $H(x, y) = H(y, x)$. -/
lemma hamacherFun_comm (x y : unitInterval) : hamacherFun x y = hamacherFun y x := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; rfl
  · ext
    rw [coe_hamacherFun_of_ne h, coe_hamacherFun_of_ne (fun hyx ↦ h ⟨hyx.2, hyx.1⟩)]
    ring

/-- Associativity of `hamacherFun`: $H(H(x, y), z) = H(x, H(y, z))$. -/
lemma hamacherFun_assoc (x y z : unitInterval) :
    hamacherFun (hamacherFun x y) z = hamacherFun x (hamacherFun y z) := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  by_cases hz : z = 0; · subst hz; simp
  have hxpos : 0 < (x : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg x) (fun h ↦ hx (Subtype.ext h.symm))
  have hypos : 0 < (y : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg y) (fun h ↦ hy (Subtype.ext h.symm))
  have hzpos : 0 < (z : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg z) (fun h ↦ hz (Subtype.ext h.symm))
  apply Subtype.ext; apply inv_injective
  rw [inv_coe_hamacherFun (hamacherFun_pos_of_pos hxpos hypos) hzpos,
    inv_coe_hamacherFun hxpos hypos,
    inv_coe_hamacherFun hxpos (hamacherFun_pos_of_pos hypos hzpos),
    inv_coe_hamacherFun hypos hzpos]
  ring

/-- Joint monotonicity of `hamacherFun` in both arguments. -/
lemma hamacherFun_mono {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    hamacherFun x₁ y₁ ≤ hamacherFun x₂ y₂ := by
  by_cases hx1 : x₁ = 0; · subst hx1; simp
  by_cases hy1 : y₁ = 0; · subst hy1; simp
  have hx1p : 0 < (x₁ : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg x₁) (fun h ↦ hx1 (Subtype.ext h.symm))
  have hy1p : 0 < (y₁ : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg y₁) (fun h ↦ hy1 (Subtype.ext h.symm))
  have hx2p : 0 < (x₂ : ℝ) := lt_of_lt_of_le hx1p hx
  have hy2p : 0 < (y₂ : ℝ) := lt_of_lt_of_le hy1p hy
  change (hamacherFun x₁ y₁ : ℝ) ≤ (hamacherFun x₂ y₂ : ℝ)
  rw [← inv_le_inv₀ (hamacherFun_pos_of_pos hx2p hy2p) (hamacherFun_pos_of_pos hx1p hy1p),
    inv_coe_hamacherFun hx2p hy2p, inv_coe_hamacherFun hx1p hy1p]
  have hix := inv_anti₀ hx1p hx; have hiy := inv_anti₀ hy1p hy; linarith

/-- The parameter-zero Hamacher product bundled as a canonical triangular norm (`TNorm`). -/
noncomputable def hamacherTNorm : TNorm where
  toFun := hamacherFun
  assoc' := hamacherFun_assoc
  comm' := hamacherFun_comm
  mono' := fun _ _ _ _ hx hy ↦ hamacherFun_mono hx hy
  one_left' := hamacherFun_one_left

/-- Pointwise evaluation of the bundled Hamacher t-norm recovers `hamacherFun`. -/
@[simp]
lemma hamacherTNorm_apply (x y : unitInterval) : hamacherTNorm x y = hamacherFun x y := rfl

/-- The Hamacher product dominates the ordinary product t-norm: $xy \le H(x, y)$. -/
theorem product_le_hamacherTNorm : TNorm.product ≤ hamacherTNorm := by
  rw [TNorm.le_def]; intro x y
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · change (TNorm.product x y : ℝ) ≤ (hamacherTNorm x y : ℝ)
    rw [TNorm.coe_product, hamacherTNorm_apply, coe_hamacherFun_of_ne h,
      le_div_iff₀ (algebraicSum_pos_of_ne h)]
    have hden_le : (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) ≤ 1 := by
      rw [← SNorm.coe_product]; exact unitInterval.le_one _
    exact mul_le_of_le_one_right (mul_nonneg (unitInterval.nonneg x) (unitInterval.nonneg y))
      hden_le

/-- The Hamacher product is bounded above by the Gödel (minimum) t-norm: $H(x, y) \le \min(x, y)$.
-/
theorem hamacherTNorm_le_godel : hamacherTNorm ≤ TNorm.godel :=
  TNorm.le_godel hamacherTNorm

/-- Boundary identities for $S$ and $H$:
$S(x, 0) = x$, $S(x, 1) = 1$, $H(x, 1) = x$, and $H(x, 0) = 0$. -/
theorem basic_S_H_boundaries (x : unitInterval) :
    SNorm.product x 0 = x ∧ SNorm.product x 1 = 1 ∧
      hamacherTNorm x 1 = x ∧ hamacherTNorm x 0 = 0 :=
  ⟨SNorm.product.zero_right x, SNorm.product.one_right x,
    hamacherTNorm.one_right x, hamacherTNorm.zero_right x⟩

/-- Standard inequality chain relating ordinary product, Hamacher product, minimum, maximum, and
algebraic sum on $[0, 1]$: $xy \le H(x, y) \le \min(x, y) \le \max(x, y) \le S(x, y)$. -/
theorem basic_S_H_ineq_chain (x y : unitInterval) :
    TNorm.product x y ≤ hamacherTNorm x y ∧
      hamacherTNorm x y ≤ min x y ∧
      min x y ≤ max x y ∧
      max x y ≤ SNorm.product x y :=
  ⟨TNorm.le_def.mp product_le_hamacherTNorm x y,
    hamacherTNorm.le_min x y, min_le_max, SNorm.product.max_le x y⟩

/-- The chosen connector pair $(S, H)$ is not De Morgan dual: the De Morgan dual of `SNorm.product`
is `TNorm.product`, which differs strictly from `hamacherTNorm` at $(1/2, 1/2)$. -/
theorem not_isDualTSNorm_hamacherTNorm_product :
    ¬ IsDualTSNorm hamacherTNorm SNorm.product := by
  rw [isDualTSNorm_iff_eq_toTNorm, SNorm.toTNorm_product]
  intro heq
  have hval := congrArg (fun T : TNorm ↦ (T halfUnitInterval halfUnitInterval : ℝ)) heq
  have hne : ¬ (halfUnitInterval = 0 ∧ halfUnitInterval = 0) :=
    fun h ↦ halfUnitInterval_ne_zero h.1
  rw [hamacherTNorm_apply, coe_hamacherFun_of_ne hne, TNorm.coe_product,
    coe_halfUnitInterval] at hval
  norm_num at hval

/-! ### Floor-Guarded Restraint Connectors -/

/-- Order isomorphism $r_p(x) = (x - \underline{\gamma}_p) / (1 - \underline{\gamma}_p)$ mapping
$[\underline{\gamma}_p, 1]$ ($\underline{\gamma}_p < 1$) onto $[0, 1]$. -/
noncomputable def floorNormOrderIso {γp : ℝ} (h1 : γp < 1) : Set.Icc γp 1 ≃o unitInterval :=
  affineNormalizeOrderIso h1

/-- Evaluation of the floor-normalization order isomorphism:
$r_p(x) = (x - \underline{\gamma}_p) / (1 - \underline{\gamma}_p)$. -/
@[simp]
lemma coe_floorNormOrderIso {γp : ℝ} (h1 : γp < 1) (x : Set.Icc γp 1) :
    (floorNormOrderIso h1 x : ℝ) = ((x : ℝ) - γp) / (1 - γp) := rfl

/-- Floor-guarded Hamacher connector on $[\underline{\gamma}_p, 1]$:
$H_p(x, y) = \underline{\gamma}_p + (1 - \underline{\gamma}_p) H(r_p(x), r_p(y))$. -/
noncomputable def floorGuardedH {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) : Set.Icc γp 1 :=
  affineDenormalize h1 (hamacherTNorm (affineNormalize h1 x) (affineNormalize h1 y))

/-- Floor-guarded algebraic sum on $[\underline{\gamma}_p, 1]$:
$S_p(x, y) = \underline{\gamma}_p + (1 - \underline{\gamma}_p) S(r_p(x), r_p(y))$. -/
noncomputable def floorGuardedS {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) : Set.Icc γp 1 :=
  affineDenormalize h1 (SNorm.product (affineNormalize h1 x) (affineNormalize h1 y))

/-- Real-valued formula for the floor-guarded Hamacher connector. -/
lemma coe_floorGuardedH {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    (floorGuardedH h1 x y : ℝ) =
      γp + (1 - γp) * (hamacherTNorm (floorNormOrderIso h1 x) (floorNormOrderIso h1 y) : ℝ) := by
  change γp + (hamacherTNorm (affineNormalize h1 x) (affineNormalize h1 y) : ℝ) * (1 - γp) =
    γp + (1 - γp) * (hamacherTNorm (affineNormalize h1 x) (affineNormalize h1 y) : ℝ)
  ring

/-- Real-valued formula for the floor-guarded algebraic sum. -/
lemma coe_floorGuardedS {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    (floorGuardedS h1 x y : ℝ) =
      γp + (1 - γp) * (SNorm.product (floorNormOrderIso h1 x) (floorNormOrderIso h1 y) : ℝ) := by
  change γp + (SNorm.product (affineNormalize h1 x) (affineNormalize h1 y) : ℝ) * (1 - γp) =
    γp + (1 - γp) * (SNorm.product (affineNormalize h1 x) (affineNormalize h1 y) : ℝ)
  ring

/-- Normalization intertwines `floorGuardedH` with `hamacherTNorm`. -/
@[simp]
lemma floorNormOrderIso_floorGuardedH {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    floorNormOrderIso h1 (floorGuardedH h1 x y) =
      hamacherTNorm (floorNormOrderIso h1 x) (floorNormOrderIso h1 y) :=
  (floorNormOrderIso h1).right_inv _

/-- Normalization intertwines `floorGuardedS` with `SNorm.product`. -/
@[simp]
lemma floorNormOrderIso_floorGuardedS {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    floorNormOrderIso h1 (floorGuardedS h1 x y) =
      SNorm.product (floorNormOrderIso h1 x) (floorNormOrderIso h1 y) :=
  (floorNormOrderIso h1).right_inv _

/-- The floor-guarded Hamacher connector never drops below the floor $\underline{\gamma}_p$. -/
theorem floor_le_floorGuardedH {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    γp ≤ (floorGuardedH h1 x y : ℝ) := (floorGuardedH h1 x y).2.1

/-- The floor-guarded algebraic sum never drops below the floor $\underline{\gamma}_p$. -/
theorem floor_le_floorGuardedS {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    γp ≤ (floorGuardedS h1 x y : ℝ) := (floorGuardedS h1 x y).2.1

/-- For $\underline{\gamma}_p \in [0, 1)$, the floor-guarded Hamacher connector lies in $[0, 1]$.
-/
theorem floorGuardedH_mem_unitInterval {γp : ℝ} (h0 : 0 ≤ γp) (h1 : γp < 1)
    (x y : Set.Icc γp 1) : (floorGuardedH h1 x y : ℝ) ∈ unitInterval :=
  ⟨le_trans h0 (floorGuardedH h1 x y).2.1, (floorGuardedH h1 x y).2.2⟩

/-- For $\underline{\gamma}_p \in [0, 1)$, the floor-guarded algebraic sum lies in $[0, 1]$. -/
theorem floorGuardedS_mem_unitInterval {γp : ℝ} (h0 : 0 ≤ γp) (h1 : γp < 1)
    (x y : Set.Icc γp 1) : (floorGuardedS h1 x y : ℝ) ∈ unitInterval :=
  ⟨le_trans h0 (floorGuardedS h1 x y).2.1, (floorGuardedS h1 x y).2.2⟩

/-- Commutativity of the floor-guarded Hamacher connector. -/
theorem floorGuardedH_comm {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    floorGuardedH h1 x y = floorGuardedH h1 y x :=
  (floorNormOrderIso h1).injective
    (by simp only [floorNormOrderIso_floorGuardedH, hamacherTNorm.comm])

/-- Associativity of the floor-guarded Hamacher connector. -/
theorem floorGuardedH_assoc {γp : ℝ} (h1 : γp < 1) (x y z : Set.Icc γp 1) :
    floorGuardedH h1 (floorGuardedH h1 x y) z = floorGuardedH h1 x (floorGuardedH h1 y z) :=
  (floorNormOrderIso h1).injective
    (by simp only [floorNormOrderIso_floorGuardedH, hamacherTNorm.assoc])

/-- Joint monotonicity of the floor-guarded Hamacher connector. -/
theorem floorGuardedH_mono {γp : ℝ} (h1 : γp < 1) {x₁ x₂ y₁ y₂ : Set.Icc γp 1}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    floorGuardedH h1 x₁ y₁ ≤ floorGuardedH h1 x₂ y₂ := by
  rw [← (floorNormOrderIso h1).le_iff_le]
  simp only [floorNormOrderIso_floorGuardedH]
  exact hamacherTNorm.mono ((floorNormOrderIso h1).monotone hx)
    ((floorNormOrderIso h1).monotone hy)

/-- Commutativity of the floor-guarded algebraic sum. -/
theorem floorGuardedS_comm {γp : ℝ} (h1 : γp < 1) (x y : Set.Icc γp 1) :
    floorGuardedS h1 x y = floorGuardedS h1 y x :=
  (floorNormOrderIso h1).injective
    (by simp only [floorNormOrderIso_floorGuardedS, SNorm.product.comm])

/-- Associativity of the floor-guarded algebraic sum. -/
theorem floorGuardedS_assoc {γp : ℝ} (h1 : γp < 1) (x y z : Set.Icc γp 1) :
    floorGuardedS h1 (floorGuardedS h1 x y) z = floorGuardedS h1 x (floorGuardedS h1 y z) :=
  (floorNormOrderIso h1).injective
    (by simp only [floorNormOrderIso_floorGuardedS, SNorm.product.assoc])

/-- Joint monotonicity of the floor-guarded algebraic sum. -/
theorem floorGuardedS_mono {γp : ℝ} (h1 : γp < 1) {x₁ x₂ y₁ y₂ : Set.Icc γp 1}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    floorGuardedS h1 x₁ y₁ ≤ floorGuardedS h1 x₂ y₂ := by
  rw [← (floorNormOrderIso h1).le_iff_le]
  simp only [floorNormOrderIso_floorGuardedS]
  exact SNorm.product.mono ((floorNormOrderIso h1).monotone hx)
    ((floorNormOrderIso h1).monotone hy)

/-! ### N-ary Connector Identities -/

/-- $n$-ary algebraic sum $S_n(x_1, \ldots, x_n)$ by repeated application of `SNorm.product`. -/
def naryS : ∀ {n : ℕ}, (Fin n → unitInterval) → unitInterval
  | 0, _ => 0
  | _ + 1, x => SNorm.product (x 0) (naryS (Fin.tail x))

/-- $n$-ary Hamacher product $H_n(x_1, \ldots, x_n)$ by repeated application of `hamacherTNorm`. -/
noncomputable def naryH : ∀ {n : ℕ}, (Fin n → unitInterval) → unitInterval
  | 0, _ => 1
  | _ + 1, x => hamacherTNorm (x 0) (naryH (Fin.tail x))

@[simp] lemma naryS_zero (x : Fin 0 → unitInterval) : naryS x = 0 := rfl
@[simp] lemma naryS_succ {n : ℕ} (x : Fin (n + 1) → unitInterval) :
    naryS x = SNorm.product (x 0) (naryS (Fin.tail x)) := rfl
@[simp] lemma naryH_zero (x : Fin 0 → unitInterval) : naryH x = 1 := rfl
@[simp] lemma naryH_succ {n : ℕ} (x : Fin (n + 1) → unitInterval) :
    naryH x = hamacherTNorm (x 0) (naryH (Fin.tail x)) := rfl

/-- Closed-form identity for the $n$-ary algebraic sum:
$S_n(x_1, \ldots, x_n) = 1 - \prod_{i=1}^n (1 - x_i)$. -/
theorem coe_naryS {n : ℕ} (x : Fin n → unitInterval) :
    (naryS x : ℝ) = 1 - ∏ i : Fin n, (1 - (x i : ℝ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [naryS_succ, coe_algebraicSum_factor, ih (Fin.tail x), Fin.prod_univ_succ]
    simp only [Fin.tail]; ring

/-- Positivity of the $n$-ary Hamacher product when every coordinate is strictly positive. -/
theorem naryH_pos {n : ℕ} {x : Fin n → unitInterval} (hpos : ∀ i, 0 < (x i : ℝ)) :
    0 < (naryH x : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [naryH_succ, hamacherTNorm_apply]
    exact hamacherFun_pos_of_pos (hpos 0) (ih (fun i ↦ hpos i.succ))

/-- Closed-form reciprocal identity for the $n$-ary Hamacher product on strictly positive inputs:
$H_n(x_1, \ldots, x_n)^{-1} = \sum_{i=1}^n x_i^{-1} - (n - 1)$. -/
theorem inv_coe_naryH {n : ℕ} {x : Fin n → unitInterval} (hpos : ∀ i, 0 < (x i : ℝ)) :
    ((naryH x : ℝ))⁻¹ = (∑ i : Fin n, ((x i : ℝ))⁻¹) - ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have htail : 0 < (naryH (Fin.tail x) : ℝ) := naryH_pos (fun i ↦ hpos i.succ)
    rw [naryH_succ, hamacherTNorm_apply, inv_coe_hamacherFun (hpos 0) htail,
      ih (x := Fin.tail x) (fun i ↦ hpos i.succ), Fin.sum_univ_succ]
    simp only [Fin.tail, Nat.cast_add, Nat.cast_one]; ring

/-- Zero-absorption of the $n$-ary Hamacher product: if any coordinate vanishes, $H_n(x) = 0$. -/
theorem naryH_eq_zero_of_exists_zero {n : ℕ} {x : Fin n → unitInterval} (hz : ∃ i, x i = 0) :
    naryH x = 0 := by
  induction n with
  | zero => rcases hz with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    rcases hz with ⟨i, hi⟩
    rw [naryH_succ]
    refine Fin.cases ?_ ?_ i hi
    · intro h0; rw [h0, hamacherTNorm.zero_left]
    · intro j hj; rw [ih ⟨j, hj⟩, hamacherTNorm.zero_right]

/-- Coordinatewise monotonicity of the $n$-ary algebraic sum. -/
theorem naryS_mono {n : ℕ} {x y : Fin n → unitInterval} (h : ∀ i, x i ≤ y i) :
    naryS x ≤ naryS y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [naryS_succ, naryS_succ]
    exact SNorm.product.mono (h 0) (ih (fun i ↦ h i.succ))

/-- Coordinatewise monotonicity of the $n$-ary Hamacher product. -/
theorem naryH_mono {n : ℕ} {x y : Fin n → unitInterval} (h : ∀ i, x i ≤ y i) :
    naryH x ≤ naryH y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [naryH_succ, naryH_succ]
    exact hamacherTNorm.mono (h 0) (ih (fun i ↦ h i.succ))

/-! ### Interpretive Addition and Multiplication -/

/-- Permissive interpretive addition:
$A \oplus B = (S(\theta_A, \theta_B), S(\sigma_A, \sigma_B), H(\gamma_A, \gamma_B))$. -/
noncomputable def alaAdd (A B : ALAState) : ALAState :=
  ⟨SNorm.product A.theta B.theta, SNorm.product A.sigma B.sigma, hamacherTNorm A.gamma B.gamma⟩

/-- Conservative interpretive multiplication:
$A \otimes B = (H(\theta_A, \theta_B), H(\sigma_A, \sigma_B), S(\gamma_A, \gamma_B))$. -/
noncomputable def alaMul (A B : ALAState) : ALAState :=
  ⟨hamacherTNorm A.theta B.theta, hamacherTNorm A.sigma B.sigma, SNorm.product A.gamma B.gamma⟩

/-- Scoped infix notation for permissive interpretive addition $A \oplus B$. -/
scoped infixl:65 " ⊕ₐ " => alaAdd

/-- Scoped infix notation for conservative interpretive multiplication $A \otimes B$. -/
scoped infixl:70 " ⊗ₐ " => alaMul

@[simp] lemma alaAdd_theta (A B : ALAState) : (A ⊕ₐ B).theta = SNorm.product A.theta B.theta := rfl
@[simp] lemma alaAdd_sigma (A B : ALAState) : (A ⊕ₐ B).sigma = SNorm.product A.sigma B.sigma := rfl
@[simp] lemma alaAdd_gamma (A B : ALAState) : (A ⊕ₐ B).gamma = hamacherTNorm A.gamma B.gamma := rfl
@[simp] lemma alaMul_theta (A B : ALAState) : (A ⊗ₐ B).theta = hamacherTNorm A.theta B.theta := rfl
@[simp] lemma alaMul_sigma (A B : ALAState) : (A ⊗ₐ B).sigma = hamacherTNorm A.sigma B.sigma := rfl
@[simp] lemma alaMul_gamma (A B : ALAState) : (A ⊗ₐ B).gamma = SNorm.product A.gamma B.gamma := rfl

/-- Commutativity of interpretive addition: $A \oplus B = B \oplus A$. -/
theorem alaAdd_comm (A B : ALAState) : A ⊕ₐ B = B ⊕ₐ A := by
  ext
  · exact congrArg Subtype.val (SNorm.product.comm A.theta B.theta)
  · exact congrArg Subtype.val (SNorm.product.comm A.sigma B.sigma)
  · exact congrArg Subtype.val (hamacherTNorm.comm A.gamma B.gamma)

/-- Associativity of interpretive addition: $(A \oplus B) \oplus C = A \oplus (B \oplus C)$. -/
theorem alaAdd_assoc (A B C : ALAState) : (A ⊕ₐ B) ⊕ₐ C = A ⊕ₐ (B ⊕ₐ C) := by
  ext
  · exact congrArg Subtype.val (SNorm.product.assoc A.theta B.theta C.theta)
  · exact congrArg Subtype.val (SNorm.product.assoc A.sigma B.sigma C.sigma)
  · exact congrArg Subtype.val (hamacherTNorm.assoc A.gamma B.gamma C.gamma)

/-- Right identity of interpretive addition: $A \oplus \bot = A$. -/
@[simp] theorem alaAdd_bot (A : ALAState) : A ⊕ₐ ⊥ = A := by rw [ala_bot_eq]; ext <;> simp

/-- Left identity of interpretive addition: $\bot \oplus A = A$. -/
@[simp] theorem bot_alaAdd (A : ALAState) : ⊥ ⊕ₐ A = A := by rw [ala_bot_eq]; ext <;> simp

/-- Right absorber of interpretive addition: $A \oplus \top = \top$. -/
@[simp] theorem alaAdd_top (A : ALAState) : A ⊕ₐ ⊤ = ⊤ := by rw [ala_top_eq]; ext <;> simp

/-- Left absorber of interpretive addition: $\top \oplus A = \top$. -/
@[simp] theorem top_alaAdd (A : ALAState) : ⊤ ⊕ₐ A = ⊤ := by rw [ala_top_eq]; ext <;> simp

/-- Two-input cognitive monotonicity of interpretive addition. -/
theorem alaAdd_mono {A₁ A₂ B₁ B₂ : ALAState} (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) :
    A₁ ⊕ₐ A₂ ≤ B₁ ⊕ₐ B₂ :=
  ⟨SNorm.product.mono h₁.1 h₂.1, SNorm.product.mono h₁.2.1 h₂.2.1,
    hamacherTNorm.mono h₁.2.2 h₂.2.2⟩

/-- Left one-input cognitive monotonicity of interpretive addition. -/
theorem alaAdd_mono_left {A B : ALAState} (h : A ≤ B) (C : ALAState) : A ⊕ₐ C ≤ B ⊕ₐ C :=
  alaAdd_mono h le_rfl

/-- Right one-input cognitive monotonicity of interpretive addition. -/
theorem alaAdd_mono_right (C : ALAState) {A B : ALAState} (h : A ≤ B) : C ⊕ₐ A ≤ C ⊕ₐ B :=
  alaAdd_mono le_rfl h

/-- Commutativity of interpretive multiplication: $A \otimes B = B \otimes A$. -/
theorem alaMul_comm (A B : ALAState) : A ⊗ₐ B = B ⊗ₐ A := by
  ext
  · exact congrArg Subtype.val (hamacherTNorm.comm A.theta B.theta)
  · exact congrArg Subtype.val (hamacherTNorm.comm A.sigma B.sigma)
  · exact congrArg Subtype.val (SNorm.product.comm A.gamma B.gamma)

/-- Associativity of interpretive multiplication:
$(A \otimes B) \otimes C = A \otimes (B \otimes C)$. -/
theorem alaMul_assoc (A B C : ALAState) : (A ⊗ₐ B) ⊗ₐ C = A ⊗ₐ (B ⊗ₐ C) := by
  ext
  · exact congrArg Subtype.val (hamacherTNorm.assoc A.theta B.theta C.theta)
  · exact congrArg Subtype.val (hamacherTNorm.assoc A.sigma B.sigma C.sigma)
  · exact congrArg Subtype.val (SNorm.product.assoc A.gamma B.gamma C.gamma)

/-- Right identity of interpretive multiplication: $A \otimes \top = A$. -/
@[simp] theorem alaMul_top (A : ALAState) : A ⊗ₐ ⊤ = A := by rw [ala_top_eq]; ext <;> simp

/-- Left identity of interpretive multiplication: $\top \otimes A = A$. -/
@[simp] theorem top_alaMul (A : ALAState) : ⊤ ⊗ₐ A = A := by rw [ala_top_eq]; ext <;> simp

/-- Right absorber of interpretive multiplication: $A \otimes \bot = \bot$. -/
@[simp] theorem alaMul_bot (A : ALAState) : A ⊗ₐ ⊥ = ⊥ := by rw [ala_bot_eq]; ext <;> simp

/-- Left absorber of interpretive multiplication: $\bot \otimes A = \bot$. -/
@[simp] theorem bot_alaMul (A : ALAState) : ⊥ ⊗ₐ A = ⊥ := by rw [ala_bot_eq]; ext <;> simp

/-- Two-input cognitive monotonicity of interpretive multiplication. -/
theorem alaMul_mono {A₁ A₂ B₁ B₂ : ALAState} (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) :
    A₁ ⊗ₐ A₂ ≤ B₁ ⊗ₐ B₂ :=
  ⟨hamacherTNorm.mono h₁.1 h₂.1, hamacherTNorm.mono h₁.2.1 h₂.2.1,
    SNorm.product.mono h₁.2.2 h₂.2.2⟩

/-- Left one-input cognitive monotonicity of interpretive multiplication. -/
theorem alaMul_mono_left {A B : ALAState} (h : A ≤ B) (C : ALAState) : A ⊗ₐ C ≤ B ⊗ₐ C :=
  alaMul_mono h le_rfl

/-- Right one-input cognitive monotonicity of interpretive multiplication. -/
theorem alaMul_mono_right (C : ALAState) {A B : ALAState} (h : A ≤ B) : C ⊗ₐ A ≤ C ⊗ₐ B :=
  alaMul_mono le_rfl h

/-! ### N-ary Interpretive Addition and Multiplication -/

/-- $n$-ary interpretive addition $\bigoplus_{i=1}^n A_i$ folding `alaAdd` with unit $\bot$. -/
noncomputable def naryAlaAdd : ∀ {n : ℕ}, (Fin n → ALAState) → ALAState
  | 0, _ => ⊥
  | _ + 1, A => A 0 ⊕ₐ naryAlaAdd (Fin.tail A)

/-- $n$-ary interpretive multiplication $\bigotimes_{i=1}^n A_i$ folding `alaMul` with unit
$\top$. -/
noncomputable def naryAlaMul : ∀ {n : ℕ}, (Fin n → ALAState) → ALAState
  | 0, _ => ⊤
  | _ + 1, A => A 0 ⊗ₐ naryAlaMul (Fin.tail A)

@[simp] lemma naryAlaAdd_zero (A : Fin 0 → ALAState) : naryAlaAdd A = ⊥ := rfl
@[simp] lemma naryAlaAdd_succ {n : ℕ} (A : Fin (n + 1) → ALAState) :
    naryAlaAdd A = A 0 ⊕ₐ naryAlaAdd (Fin.tail A) := rfl
@[simp] lemma naryAlaMul_zero (A : Fin 0 → ALAState) : naryAlaMul A = ⊤ := rfl
@[simp] lemma naryAlaMul_succ {n : ℕ} (A : Fin (n + 1) → ALAState) :
    naryAlaMul A = A 0 ⊗ₐ naryAlaMul (Fin.tail A) := rfl

@[simp] lemma naryAlaAdd_theta {n : ℕ} (A : Fin n → ALAState) :
    (naryAlaAdd A).theta = naryS (fun i ↦ (A i).theta) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [naryAlaAdd_succ, alaAdd_theta, ih (Fin.tail A), naryS_succ]; rfl

@[simp] lemma naryAlaAdd_sigma {n : ℕ} (A : Fin n → ALAState) :
    (naryAlaAdd A).sigma = naryS (fun i ↦ (A i).sigma) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [naryAlaAdd_succ, alaAdd_sigma, ih (Fin.tail A), naryS_succ]; rfl

@[simp] lemma naryAlaAdd_gamma {n : ℕ} (A : Fin n → ALAState) :
    (naryAlaAdd A).gamma = naryH (fun i ↦ (A i).gamma) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [naryAlaAdd_succ, alaAdd_gamma, ih (Fin.tail A), naryH_succ]; rfl

@[simp] lemma naryAlaMul_theta {n : ℕ} (A : Fin n → ALAState) :
    (naryAlaMul A).theta = naryH (fun i ↦ (A i).theta) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [naryAlaMul_succ, alaMul_theta, ih (Fin.tail A), naryH_succ]; rfl

@[simp] lemma naryAlaMul_sigma {n : ℕ} (A : Fin n → ALAState) :
    (naryAlaMul A).sigma = naryH (fun i ↦ (A i).sigma) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [naryAlaMul_succ, alaMul_sigma, ih (Fin.tail A), naryH_succ]; rfl

@[simp] lemma naryAlaMul_gamma {n : ℕ} (A : Fin n → ALAState) :
    (naryAlaMul A).gamma = naryS (fun i ↦ (A i).gamma) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [naryAlaMul_succ, alaMul_gamma, ih (Fin.tail A), naryS_succ]; rfl

/-- $n$-ary interpretive addition equals the unordered `Finset.fold` of `alaAdd` with unit $\bot$.
-/
theorem naryAlaAdd_eq_fold {n : ℕ} (A : Fin n → ALAState) :
    naryAlaAdd A = @Finset.fold _ _ alaAdd ⟨alaAdd_comm⟩ ⟨alaAdd_assoc⟩ ⊥ A Finset.univ := by
  have : Std.Commutative alaAdd := ⟨alaAdd_comm⟩
  have : Std.Associative alaAdd := ⟨alaAdd_assoc⟩
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [naryAlaAdd_succ, ih (Fin.tail A), Fin.univ_succ, Finset.fold_cons, Finset.fold_map]; rfl

/-- $n$-ary interpretive multiplication equals the unordered `Finset.fold` of `alaMul` with unit
$\top$. -/
theorem naryAlaMul_eq_fold {n : ℕ} (A : Fin n → ALAState) :
    naryAlaMul A = @Finset.fold _ _ alaMul ⟨alaMul_comm⟩ ⟨alaMul_assoc⟩ ⊤ A Finset.univ := by
  have : Std.Commutative alaMul := ⟨alaMul_comm⟩
  have : Std.Associative alaMul := ⟨alaMul_assoc⟩
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [naryAlaMul_succ, ih (Fin.tail A), Fin.univ_succ, Finset.fold_cons, Finset.fold_map]; rfl

/-- Coordinatewise cognitive monotonicity of $n$-ary interpretive addition. -/
theorem naryAlaAdd_mono {n : ℕ} {A B : Fin n → ALAState} (h : ∀ i, A i ≤ B i) :
    naryAlaAdd A ≤ naryAlaAdd B := by
  rw [ala_le_iff, naryAlaAdd_theta, naryAlaAdd_theta, naryAlaAdd_sigma, naryAlaAdd_sigma,
    naryAlaAdd_gamma, naryAlaAdd_gamma]
  exact ⟨naryS_mono (fun i ↦ (h i).1), naryS_mono (fun i ↦ (h i).2.1),
    naryH_mono (fun i ↦ (h i).2.2)⟩

/-- Coordinatewise cognitive monotonicity of $n$-ary interpretive multiplication. -/
theorem naryAlaMul_mono {n : ℕ} {A B : Fin n → ALAState} (h : ∀ i, A i ≤ B i) :
    naryAlaMul A ≤ naryAlaMul B := by
  rw [ala_le_iff, naryAlaMul_theta, naryAlaMul_theta, naryAlaMul_sigma, naryAlaMul_sigma,
    naryAlaMul_gamma, naryAlaMul_gamma]
  exact ⟨naryH_mono (fun i ↦ (h i).1), naryH_mono (fun i ↦ (h i).2.1),
    naryS_mono (fun i ↦ (h i).2.2)⟩

/-! ### Scalar Multiplication and Interpretive Powers -/

/-- Positivity of the denominator $t - (t - 1) x = t(1 - x) + x$ for $t > 0$ and $x \in [0, 1]$.
-/
lemma hPow_denom_pos {t : ℝ} (ht : 0 < t) (x : unitInterval) :
    0 < t - (t - 1) * (x : ℝ) := by
  rw [show t - (t - 1) * (x : ℝ) = t * (1 - (x : ℝ)) + (x : ℝ) by ring]
  by_cases hx : (x : ℝ) = 0
  · rw [hx]; linarith
  · have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne (unitInterval.nonneg x) (Ne.symm hx)
    have h1 : 0 ≤ t * (1 - (x : ℝ)) := mul_nonneg ht.le (sub_nonneg.mpr (unitInterval.le_one x))
    linarith

/-- Continuous power generated by the algebraic sum: $x \mapsto 1 - (1 - x)^t$ for $t > 0$ and
$0$ for $t = 0$. -/
noncomputable def sPow (t : ℝ) (ht : 0 ≤ t) (x : unitInterval) : unitInterval := by
  classical
  exact if t = 0 then 0
  else
    ⟨1 - (1 - (x : ℝ)) ^ t,
      sub_nonneg.mpr
        (Real.rpow_le_one (sub_nonneg.mpr (unitInterval.le_one x))
          (sub_le_self _ (unitInterval.nonneg x)) ht),
      sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.mpr (unitInterval.le_one x)) t)⟩

/-- Continuous power generated by the Hamacher product: $x \mapsto x / (t - (t - 1) x)$ for
$t > 0$ and $1$ for $t = 0$. -/
noncomputable def hPow (t : ℝ) (ht : 0 ≤ t) (x : unitInterval) : unitInterval := by
  classical
  exact if h0 : t = 0 then 1
  else
    have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    ⟨(x : ℝ) / (t - (t - 1) * (x : ℝ)),
      div_nonneg (unitInterval.nonneg x) (hPow_denom_pos hpos x).le,
      (div_le_one (hPow_denom_pos hpos x)).mpr (by
        have h1 : 0 ≤ t * (1 - (x : ℝ)) :=
          mul_nonneg ht (sub_nonneg.mpr (unitInterval.le_one x))
        linarith)⟩

@[simp] lemma sPow_zero (ht : (0 : ℝ) ≤ 0) (x : unitInterval) : sPow 0 ht x = 0 := by
  classical simp [sPow]

@[simp] lemma hPow_zero (ht : (0 : ℝ) ≤ 0) (x : unitInterval) : hPow 0 ht x = 1 := by
  classical simp [hPow]

/-- Real-valued formula for `sPow` at $t > 0$: $1 - (1 - x)^t$. -/
lemma coe_sPow_of_pos {t : ℝ} {ht : 0 ≤ t} (hpos : 0 < t) (x : unitInterval) :
    (sPow t ht x : ℝ) = 1 - (1 - (x : ℝ)) ^ t := by
  classical simp [sPow, hpos.ne']

/-- Complementary real-valued formula for `sPow` at $t > 0$: $1 - \mathrm{sPow}(t, x) = (1 - x)^t$.
-/
lemma one_sub_coe_sPow_of_pos {t : ℝ} {ht : 0 ≤ t} (hpos : 0 < t) (x : unitInterval) :
    1 - (sPow t ht x : ℝ) = (1 - (x : ℝ)) ^ t := by
  rw [coe_sPow_of_pos hpos]; ring

/-- Real-valued formula for `hPow` at $t > 0$: $x / (t - (t - 1) x)$. -/
lemma coe_hPow_of_pos {t : ℝ} {ht : 0 ≤ t} (hpos : 0 < t) (x : unitInterval) :
    (hPow t ht x : ℝ) = (x : ℝ) / (t - (t - 1) * (x : ℝ)) := by
  classical simp [hPow, hpos.ne']

@[simp] lemma sPow_one {ht : (0 : ℝ) ≤ 1} (x : unitInterval) : sPow 1 ht x = x := by
  ext; rw [coe_sPow_of_pos zero_lt_one]; simp

@[simp] lemma hPow_one {ht : (0 : ℝ) ≤ 1} (x : unitInterval) : hPow 1 ht x = x := by
  ext; rw [coe_hPow_of_pos zero_lt_one]; simp

/-- Positivity of `hPow` for $t > 0$ and $x > 0$. -/
lemma hPow_pos_of_pos {t : ℝ} {ht : 0 ≤ t} (hpos : 0 < t) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    0 < (hPow t ht x : ℝ) := by
  rw [coe_hPow_of_pos hpos]; exact div_pos hx (hPow_denom_pos hpos x)

/-- Zero characterization of `hPow` for $t > 0$: `hPow t ht x = 0 ↔ x = 0`. -/
lemma hPow_eq_zero_iff {t : ℝ} {ht : 0 ≤ t} (hpos : 0 < t) {x : unitInterval} :
    hPow t ht x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by subst hx; ext; rw [coe_hPow_of_pos hpos]; simp⟩
  by_contra hx
  have hxpos : 0 < (x : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg x) (fun h ↦ hx (Subtype.ext h.symm))
  have hp : 0 < (hPow t ht x : ℝ) := hPow_pos_of_pos hpos hxpos
  rw [h0] at hp; exact lt_irrefl _ hp

/-- Reciprocal identity for `hPow` at $t > 0$ and $x > 0$:
$\mathrm{hPow}(t, x)^{-1} = 1 + t (x^{-1} - 1)$. -/
lemma inv_coe_hPow {t : ℝ} {ht : 0 ≤ t} (hpos : 0 < t) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    ((hPow t ht x : ℝ))⁻¹ = 1 + t * ((x : ℝ)⁻¹ - 1) := by
  rw [coe_hPow_of_pos hpos]
  have hxne : (x : ℝ) ≠ 0 := hx.ne'
  have hden : t - (t - 1) * (x : ℝ) ≠ 0 := (hPow_denom_pos hpos x).ne'
  field_simp [hxne, hden]; ring

/-- Monotonicity of `sPow t ht` in $x \in [0, 1]$. -/
theorem sPow_mono {t : ℝ} (ht : 0 ≤ t) : Monotone (sPow t ht) := by
  intro x y hxy
  by_cases h0 : t = 0
  · subst h0; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    change (sPow t ht x : ℝ) ≤ (sPow t ht y : ℝ)
    rw [coe_sPow_of_pos hpos, coe_sPow_of_pos hpos]
    have hle : (1 - (y : ℝ)) ^ t ≤ (1 - (x : ℝ)) ^ t :=
      Real.rpow_le_rpow (sub_nonneg.mpr (unitInterval.le_one y))
        (sub_le_sub_left (show (x : ℝ) ≤ (y : ℝ) from hxy) 1) ht
    linarith

/-- Monotonicity of `hPow t ht` in $x \in [0, 1]$. -/
theorem hPow_mono {t : ℝ} (ht : 0 ≤ t) : Monotone (hPow t ht) := by
  intro x y hxy
  by_cases h0 : t = 0
  · subst h0; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    by_cases hx : x = 0
    · subst hx; rw [(hPow_eq_zero_iff hpos).mpr rfl]; exact unitInterval.nonneg'
    · have hxpos : 0 < (x : ℝ) :=
        lt_of_le_of_ne (unitInterval.nonneg x) (fun h ↦ hx (Subtype.ext h.symm))
      have hypos : 0 < (y : ℝ) := lt_of_lt_of_le hxpos hxy
      change (hPow t ht x : ℝ) ≤ (hPow t ht y : ℝ)
      rw [← inv_le_inv₀ (hPow_pos_of_pos hpos hypos) (hPow_pos_of_pos hpos hxpos),
        inv_coe_hPow hpos hypos, inv_coe_hPow hpos hxpos]
      have hinv := inv_anti₀ hxpos hxy; nlinarith

/-- Natural-number agreement of `sPow` with repeated algebraic sum $S_k$. -/
theorem sPow_natCast (k : ℕ) (x : unitInterval) :
    sPow (k : ℝ) (Nat.cast_nonneg k) x = naryS (fun _ : Fin k ↦ x) := by
  cases k with
  | zero => simp
  | succ m =>
    ext
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [coe_sPow_of_pos hpos, coe_naryS, Real.rpow_natCast]; simp

/-- Natural-number agreement of `hPow` with repeated Hamacher product $H_k$. -/
theorem hPow_natCast (k : ℕ) (x : unitInterval) :
    hPow (k : ℝ) (Nat.cast_nonneg k) x = naryH (fun _ : Fin k ↦ x) := by
  cases k with
  | zero => simp
  | succ m =>
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    by_cases hx : x = 0
    · subst hx; rw [(hPow_eq_zero_iff hpos).mpr rfl, naryH_eq_zero_of_exists_zero ⟨0, rfl⟩]
    · have hxpos : 0 < (x : ℝ) :=
        lt_of_le_of_ne (unitInterval.nonneg x) (fun h ↦ hx (Subtype.ext h.symm))
      apply Subtype.ext; apply inv_injective
      rw [inv_coe_hPow hpos hxpos, inv_coe_naryH (fun _ ↦ hxpos)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Real-weighted scalar multiplication $\lambda \odot A$ on ALA states for $\lambda \ge 0$, with
$0 \odot A = \bot$. -/
noncomputable def alaSMul (lam : ℝ) (hlam : 0 ≤ lam) (A : ALAState) : ALAState :=
  ⟨sPow lam hlam A.theta, sPow lam hlam A.sigma, hPow lam hlam A.gamma⟩

/-- Real-weighted interpretive power $A^p$ on ALA states for $p \ge 0$, with $A^0 = \top$. -/
noncomputable def alaPow (A : ALAState) (p : ℝ) (hp : 0 ≤ p) : ALAState :=
  ⟨hPow p hp A.theta, hPow p hp A.sigma, sPow p hp A.gamma⟩

@[simp] lemma alaSMul_theta (lam : ℝ) (hlam : 0 ≤ lam) (A : ALAState) :
    (alaSMul lam hlam A).theta = sPow lam hlam A.theta := rfl
@[simp] lemma alaSMul_sigma (lam : ℝ) (hlam : 0 ≤ lam) (A : ALAState) :
    (alaSMul lam hlam A).sigma = sPow lam hlam A.sigma := rfl
@[simp] lemma alaSMul_gamma (lam : ℝ) (hlam : 0 ≤ lam) (A : ALAState) :
    (alaSMul lam hlam A).gamma = hPow lam hlam A.gamma := rfl
@[simp] lemma alaPow_theta (A : ALAState) (p : ℝ) (hp : 0 ≤ p) :
    (alaPow A p hp).theta = hPow p hp A.theta := rfl
@[simp] lemma alaPow_sigma (A : ALAState) (p : ℝ) (hp : 0 ≤ p) :
    (alaPow A p hp).sigma = hPow p hp A.sigma := rfl
@[simp] lemma alaPow_gamma (A : ALAState) (p : ℝ) (hp : 0 ≤ p) :
    (alaPow A p hp).gamma = sPow p hp A.gamma := rfl

@[simp] lemma alaSMul_zero (h : (0 : ℝ) ≤ 0) (A : ALAState) : alaSMul 0 h A = ⊥ := by
  rw [ala_bot_eq]; ext <;> simp

@[simp] lemma alaSMul_one {h : (0 : ℝ) ≤ 1} (A : ALAState) : alaSMul 1 h A = A := by
  ext <;> simp

@[simp] lemma alaPow_zero (A : ALAState) (h : (0 : ℝ) ≤ 0) : alaPow A 0 h = ⊤ := by
  rw [ala_top_eq]; ext <;> simp

@[simp] lemma alaPow_one (A : ALAState) {h : (0 : ℝ) ≤ 1} : alaPow A 1 h = A := by
  ext <;> simp

/-- Explicit real-valued coordinates of $\lambda \odot A$ for $\lambda > 0$. -/
lemma alaSMul_coords_of_pos {lam : ℝ} {hlam : 0 ≤ lam} (hpos : 0 < lam) (A : ALAState) :
    ((alaSMul lam hlam A).theta : ℝ) = 1 - (1 - (A.theta : ℝ)) ^ lam ∧
      ((alaSMul lam hlam A).sigma : ℝ) = 1 - (1 - (A.sigma : ℝ)) ^ lam ∧
      ((alaSMul lam hlam A).gamma : ℝ) = (A.gamma : ℝ) / (lam - (lam - 1) * (A.gamma : ℝ)) :=
  ⟨coe_sPow_of_pos (ht := hlam) hpos A.theta,
    coe_sPow_of_pos (ht := hlam) hpos A.sigma,
    coe_hPow_of_pos (ht := hlam) hpos A.gamma⟩

/-- Explicit real-valued coordinates of $A^p$ for $p > 0$. -/
lemma alaPow_coords_of_pos (A : ALAState) {p : ℝ} {hp : 0 ≤ p} (hpos : 0 < p) :
    ((alaPow A p hp).theta : ℝ) = (A.theta : ℝ) / (p - (p - 1) * (A.theta : ℝ)) ∧
      ((alaPow A p hp).sigma : ℝ) = (A.sigma : ℝ) / (p - (p - 1) * (A.sigma : ℝ)) ∧
      ((alaPow A p hp).gamma : ℝ) = 1 - (1 - (A.gamma : ℝ)) ^ p :=
  ⟨coe_hPow_of_pos (ht := hp) hpos A.theta,
    coe_hPow_of_pos (ht := hp) hpos A.sigma,
    coe_sPow_of_pos (ht := hp) hpos A.gamma⟩

/-- Cognitive monotonicity of scalar multiplication: $A \preceq_{\mathcal{A}} B \implies
\lambda \odot A \preceq_{\mathcal{A}} \lambda \odot B$. -/
theorem alaSMul_mono {lam : ℝ} (hlam : 0 ≤ lam) {A B : ALAState} (h : A ≤ B) :
    alaSMul lam hlam A ≤ alaSMul lam hlam B :=
  ⟨sPow_mono hlam h.1, sPow_mono hlam h.2.1, hPow_mono hlam h.2.2⟩

/-- Cognitive monotonicity of interpretive powers: $A \preceq_{\mathcal{A}} B \implies
A^p \preceq_{\mathcal{A}} B^p$. -/
theorem alaPow_mono {p : ℝ} (hp : 0 ≤ p) {A B : ALAState} (h : A ≤ B) :
    alaPow A p hp ≤ alaPow B p hp :=
  ⟨hPow_mono hp h.1, hPow_mono hp h.2.1, sPow_mono hp h.2.2⟩

/-- Natural-number agreement: $k \odot A$ equals the $k$-fold interpretive addition of $A$. -/
theorem alaSMul_natCast (k : ℕ) (A : ALAState) :
    alaSMul (k : ℝ) (Nat.cast_nonneg k) A = naryAlaAdd (fun _ : Fin k ↦ A) := by
  ext <;> simp [sPow_natCast, hPow_natCast]

/-- Natural-number agreement: $A^k$ equals the $k$-fold interpretive multiplication of $A$. -/
theorem alaPow_natCast (k : ℕ) (A : ALAState) :
    alaPow A (k : ℝ) (Nat.cast_nonneg k) = naryAlaMul (fun _ : Fin k ↦ A) := by
  ext <;> simp [sPow_natCast, hPow_natCast]

/-! ### Algebraic Structure and Cognitive-Order Compatibility -/

/-- Additive commutative monoid structure $(\mathcal{A}, \oplus, \bot)$ (explicit definition, not
a global instance). -/
@[instance_reducible]
noncomputable def alaAddCommMonoid : AddCommMonoid ALAState where
  add := alaAdd
  add_assoc := alaAdd_assoc
  zero := ⊥
  zero_add := bot_alaAdd
  add_zero := alaAdd_bot
  nsmul := @nsmulRec ALAState ⟨⊥⟩ ⟨alaAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm := alaAdd_comm

/-- Multiplicative commutative monoid structure $(\mathcal{A}, \otimes, \top)$ (explicit
definition, not a global instance). -/
@[instance_reducible]
noncomputable def alaMulCommMonoid : CommMonoid ALAState where
  mul := alaMul
  mul_assoc := alaMul_assoc
  one := ⊤
  one_mul := top_alaMul
  mul_one := alaMul_top
  npow := @npowRec ALAState ⟨⊤⟩ ⟨alaMul⟩
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm := alaMul_comm

/-- Addition in `alaAddCommMonoid` is interpretive addition $\oplus$. -/
@[simp]
lemma alaAddCommMonoid_add (A B : ALAState) : alaAddCommMonoid.add A B = A ⊕ₐ B := rfl

/-- Identity element in `alaAddCommMonoid` is the bottom state $\bot_{\mathcal{A}}$. -/
@[simp]
lemma alaAddCommMonoid_zero : alaAddCommMonoid.zero = ⊥ := rfl

/-- Multiplication in `alaMulCommMonoid` is interpretive multiplication $\otimes$. -/
@[simp]
lemma alaMulCommMonoid_mul (A B : ALAState) : alaMulCommMonoid.mul A B = A ⊗ₐ B := rfl

/-- Identity element in `alaMulCommMonoid` is the top state $\top_{\mathcal{A}}$. -/
@[simp]
lemma alaMulCommMonoid_one : alaMulCommMonoid.one = ⊤ := rfl

/-- **Commutative monoid structures**: $(\mathcal{A}, \oplus, \bot)$ and
$(\mathcal{A}, \otimes, \top)$ are commutative monoids, with $\top$ two-sided absorbing for
$\oplus$ and $\bot$ two-sided absorbing for $\otimes$. -/
theorem commutative_monoids :
    (∃ M : AddCommMonoid ALAState, M.add = alaAdd ∧ M.zero = ⊥) ∧
      (∃ M : CommMonoid ALAState, M.mul = alaMul ∧ M.one = ⊤) ∧
      (∀ A : ALAState, A ⊕ₐ ⊤ = ⊤ ∧ ⊤ ⊕ₐ A = ⊤) ∧
      (∀ A : ALAState, A ⊗ₐ ⊥ = ⊥ ∧ ⊥ ⊗ₐ A = ⊥) :=
  ⟨⟨alaAddCommMonoid, rfl, rfl⟩, ⟨alaMulCommMonoid, rfl, rfl⟩,
    fun A ↦ ⟨alaAdd_top A, top_alaAdd A⟩, fun A ↦ ⟨alaMul_bot A, bot_alaMul A⟩⟩

/-- **Compatibility with the cognitive order**: binary and $n$-ary interpretive addition and
multiplication, scalar multiplication, and interpretive powers are compatible with
$\preceq_{\mathcal{A}}$. -/
theorem arithmetic_order_compatibility :
    (∀ ⦃A₁ A₂ B₁ B₂ : ALAState⦄, A₁ ≤ B₁ → A₂ ≤ B₂ → A₁ ⊕ₐ A₂ ≤ B₁ ⊕ₐ B₂) ∧
      (∀ ⦃A₁ A₂ B₁ B₂ : ALAState⦄, A₁ ≤ B₁ → A₂ ≤ B₂ → A₁ ⊗ₐ A₂ ≤ B₁ ⊗ₐ B₂) ∧
      (∀ {lam : ℝ} (hlam : 0 ≤ lam) ⦃A B : ALAState⦄,
        A ≤ B → alaSMul lam hlam A ≤ alaSMul lam hlam B) ∧
      (∀ {p : ℝ} (hp : 0 ≤ p) ⦃A B : ALAState⦄,
        A ≤ B → alaPow A p hp ≤ alaPow B p hp) ∧
      (∀ {n : ℕ} ⦃A B : Fin n → ALAState⦄,
        (∀ i, A i ≤ B i) → naryAlaAdd A ≤ naryAlaAdd B) ∧
      (∀ {n : ℕ} ⦃A B : Fin n → ALAState⦄,
        (∀ i, A i ≤ B i) → naryAlaMul A ≤ naryAlaMul B) :=
  ⟨fun _ _ _ _ h₁ h₂ ↦ alaAdd_mono h₁ h₂,
    fun _ _ _ _ h₁ h₂ ↦ alaMul_mono h₁ h₂,
    fun hlam _ _ h ↦ alaSMul_mono hlam h,
    fun hp _ _ h ↦ alaPow_mono hp h,
    fun h ↦ naryAlaAdd_mono h,
    fun h ↦ naryAlaMul_mono h⟩

end Papers.arxiv_2608_15093
