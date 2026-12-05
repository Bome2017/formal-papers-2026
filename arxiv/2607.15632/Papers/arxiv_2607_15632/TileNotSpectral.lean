module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "Both directions of Fuglede's
   conjecture fail in dimension two", arXiv:2607.15632, https://arxiv.org/abs/2607.15632v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tao Zhang,
"Both directions of Fuglede's conjecture fail in dimension two",
arXiv:2607.15632 (v1), https://arxiv.org/abs/2607.15632v1.
Original paper copyright (c) 2026 Tao Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2607_15632/README.md.
-/

public import Papers.arxiv_2607_15632.Defs

/-!
# A Translational Tile in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ That Is Not Spectral

Construction and verification of an explicit $60$-element translational tile
$A_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`tileMinus`) with $12$-element tiling
partner $T_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`tilePartnerMinus`) such that
$A_- + T_- = \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ is a direct sum while $A_-$ admits no
spectrum in $\widehat{\mathbb{Z}_{60} \times \mathbb{Z}_{12}}$:

1. **Three incompatible complements (`tileComp0`, `tileComp1`, `tileComp2`)**: three $12$-point
   tiling complements $B_0, B_1, B_2 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ of the seed
   graph $E$ (`seedGraph`), their explicit indicator Fourier transforms, and the six-class parity
   proof that $B_0, B_1, B_2$ share no common $12$-point spectrum.
2. **Five-layer amplification (`tileLayerAssign`, `layeredTileMinus`)**: the $60$-point set
   $\widetilde{A}_- = (B_0 \times \{0\}) \cup (B_1 \times \{3, 4\}) \cup (B_2 \times \{1, 2\})
   \subseteq (\mathbb{Z}_{12} \times \mathbb{Z}_{12}) \times \mathbb{Z}_5$, which tiles with
   $E \times \{0\}$ and satisfies the zero-frequency cancellation equivalence, hence is not
   spectral.
3. **Chinese remainder passage (`tileMinus`, `tilePartnerMinus`)**: isomorphic transfer of
   $\widetilde{A}_-$ and $E \times \{0\}$ via `crtPhysicalEquiv` to explicit subsets of
   $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$.

## Main declarations

In namespace `Papers.arxiv_2607_15632`:

- `tileComp0`, `tileComp1`, `tileComp2`, `tileCompFamily`
- `isDirectSum_seedGraph_tileComp0`, `isDirectSum_seedGraph_tileComp1`,
  `isDirectSum_seedGraph_tileComp2`, `isDirectSum_seedGraph_tileCompFamily`
- `fourierInd_tileComp0`, `fourierInd_tileComp1`, `fourierInd_tileComp2`
- `not_exists_common_isSpectrum2D_tileComp`
- `tileLayerAssign`, `layeredTileMinus`, `layeredTileMinus_eq_union`,
  `isDirectSum_seedGraph_zero_layeredTileMinus`, `charSum_layeredTileMinus_zero_eq_zero_iff`,
  `isGroupTile_and_not_isSpectralFinite_layeredTileMinus`
- `tileMinus`, `tilePartnerMinus`, `tileMinus_eq_explicit`, `tilePartnerMinus_eq_explicit`,
  `isDirectSum_tileMinus_tilePartnerMinus`, `isGroupTile_tileMinus`,
  `not_isSpectralFinite_tileMinus`, `tileMinus_ncard_and_isDirectSum_and_not_isSpectralFinite`

## Source correspondence

`Fuglede-dim2-0715.tex` (`arXiv:2607.15632v1`, §3
`\label{sec:tile-not-spectral}`):
- `\label{thm:main-tile}` (lines 407–417, 616–622):
  `tileMinus_ncard_and_isDirectSum_and_not_isSpectralFinite`,
  `isDirectSum_tileMinus_tilePartnerMinus`, `isGroupTile_tileMinus`,
  `not_isSpectralFinite_tileMinus`.
- Lines 435–439 (`\eqref{eq:B2}`): `tileComp0`, `tileComp1`, `tileComp2`, `tileCompFamily`.
- `\label{lem:three-tilings}` (lines 441–475): `isDirectSum_seedGraph_tileComp0`,
  `isDirectSum_seedGraph_tileComp1`, `isDirectSum_seedGraph_tileComp2`,
  `isDirectSum_seedGraph_tileCompFamily`.
- `\eqref{eq:B0hat}`–`\eqref{eq:B2hat}` (lines 477–484): `fourierInd_tileComp0`,
  `fourierInd_tileComp1`, `fourierInd_tileComp2`.
- `\label{prop:no-common-spectrum}` (lines 486–526): `not_exists_common_isSpectrum2D_tileComp`.
- Lines 538–589 (`\eqref{eq:Atilde-minus-tiling}`, `\eqref{eq:weighted-zero-equivalence}`):
  `tileLayerAssign`, `layeredTileMinus`,
  `layeredTileMinus_eq_union`, `isDirectSum_seedGraph_zero_layeredTileMinus`,
  `charSum_layeredTileMinus_zero_eq_zero_iff`,
  `isGroupTile_and_not_isSpectralFinite_layeredTileMinus`.
- Lines 598–614 (`\eqref{eq:A-minus-explicit}`, `\eqref{eq:T-minus-explicit}`): `tileMinus`,
  `tilePartnerMinus`, `tileMinus_eq_explicit`, `tilePartnerMinus_eq_explicit`, `ncard_tileMinus`,
  `ncard_tilePartnerMinus`, `nonempty_tileMinus`.

## Formalization Notes

None.
-/

public section

open Function Set
open scoped BigOperators Pointwise

namespace Papers.arxiv_2607_15632

/-! ### 1. Three $12$-point tiling complements in $\mathbb{Z}_{12} \times \mathbb{Z}_{12}$ -/

/-- Horizontal subgroup complement $B_0 = \{(x, 0) : x \in \mathbb{Z}_{12}\} \subseteq
\mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
def tileComp0 : Set (ZMod 12 × ZMod 12) := Set.range fun x : ZMod 12 ↦ (x, 0)
lemma tileComp0_def : tileComp0 = Set.range fun x : ZMod 12 ↦ (x, 0) := by rfl
@[simp, grind =] lemma mem_tileComp0_iff {p : ZMod 12 × ZMod 12} :
    p ∈ tileComp0 ↔ p.2 = 0 := by
  rcases p with ⟨x, y⟩; simp [tileComp0, eq_comm]

/-- The horizontal complement $B_0 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ has
cardinality $12$. -/
@[simp] theorem ncard_tileComp0 : tileComp0.ncard = 12 := by
  rw [tileComp0_def, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card 12]

/-- Anti-diagonal subgroup complement $B_1 = \{(x, -x) : x \in \mathbb{Z}_{12}\} \subseteq
\mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
def tileComp1 : Set (ZMod 12 × ZMod 12) := Set.range fun x : ZMod 12 ↦ (x, -x)
lemma tileComp1_def : tileComp1 = Set.range fun x : ZMod 12 ↦ (x, -x) := by rfl
@[simp, grind =] lemma mem_tileComp1_iff {p : ZMod 12 × ZMod 12} :
    p ∈ tileComp1 ↔ p.2 = -p.1 := by
  rcases p with ⟨x, y⟩; simp [tileComp1, eq_comm]

/-- The anti-diagonal complement $B_1 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ has
cardinality $12$. -/
@[simp] theorem ncard_tileComp1 : tileComp1.ncard = 12 := by
  rw [tileComp1_def, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card 12]

/-- Structured $12$-point complement $B_2 = \{(3c + 4a, 4a + 6b) : a \in \mathbb{Z}_3,\
b, c \in \mathbb{Z}_2\} \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
def tileComp2 : Set (ZMod 12 × ZMod 12) :=
  {p | ∃ a : ZMod 3, ∃ b c : ZMod 2,
    p = ((3 * c.val + 4 * a.val : ZMod 12), (4 * a.val + 6 * b.val : ZMod 12))}
lemma tileComp2_def : tileComp2 =
    {p | ∃ a : ZMod 3, ∃ b c : ZMod 2,
      p = ((3 * c.val + 4 * a.val : ZMod 12), (4 * a.val + 6 * b.val : ZMod 12))} := by rfl
@[simp, grind =] lemma mem_tileComp2_iff {p : ZMod 12 × ZMod 12} :
    p ∈ tileComp2 ↔ ∃ a : ZMod 3, ∃ b c : ZMod 2,
      p = ((3 * c.val + 4 * a.val : ZMod 12), (4 * a.val + 6 * b.val : ZMod 12)) := by rfl

private def tileComp2Param (q : ZMod 3 × ZMod 2 × ZMod 2) : ZMod 12 × ZMod 12 :=
  ((3 * q.2.2.val + 4 * q.1.val : ZMod 12), (4 * q.1.val + 6 * q.2.1.val : ZMod 12))

private lemma injective_tileComp2Param : Injective tileComp2Param := by decide

private lemma tileComp2_eq_range : tileComp2 = Set.range tileComp2Param := by
  ext p
  simp only [mem_tileComp2_iff, Set.mem_range, Prod.exists, tileComp2Param, eq_comm]

/-- The complement $B_2 \subseteq \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ has cardinality $12$. -/
@[simp] theorem ncard_tileComp2 : tileComp2.ncard = 12 := by
  rw [tileComp2_eq_range, ← Set.image_univ,
    Set.ncard_image_of_injective _ injective_tileComp2Param,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    ZMod.card 3, ZMod.card 2]

/-- The indexed family $(B_0, B_1, B_2)$ of $12$-point tiling complements of `seedGraph` in
$\mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
def tileCompFamily : Fin 3 → Set (ZMod 12 × ZMod 12) := ![tileComp0, tileComp1, tileComp2]
lemma tileCompFamily_def :
    tileCompFamily = ![tileComp0, tileComp1, tileComp2] := by rfl
@[simp, grind =] lemma tileCompFamily_zero : tileCompFamily 0 = tileComp0 := by rfl
@[simp, grind =] lemma tileCompFamily_one : tileCompFamily 1 = tileComp1 := by rfl
@[simp, grind =] lemma tileCompFamily_two : tileCompFamily 2 = tileComp2 := by rfl

@[simp] lemma ncard_tileCompFamily (i : Fin 3) : (tileCompFamily i).ncard = 12 := by
  fin_cases i <;> simp

/-! ### 2. Direct-sum tilings $E + B_j = \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ -/

/-- The seed graph $E$ and horizontal subgroup $B_0$ form a direct sum in
$\mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
theorem isDirectSum_seedGraph_tileComp0 : IsDirectSum seedGraph tileComp0 := by
  rw [isDirectSum_iff_add_eq_univ_and_unique]
  refine ⟨Set.eq_univ_iff_forall.mpr fun ⟨u, v⟩ ↦ ?_, fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  · refine Set.mem_add.mpr ⟨(seedProfile v, v), by simp, (u - seedProfile v, 0), by simp, ?_⟩
    ext <;> simp
  · rcases a₁ with ⟨x₁, y₁⟩; rcases a₂ with ⟨x₂, y₂⟩
    rcases b₁ with ⟨z₁, w₁⟩; rcases b₂ with ⟨z₂, w₂⟩
    rw [mem_seedGraph_iff] at ha₁ ha₂
    rw [mem_tileComp0_iff] at hb₁ hb₂
    dsimp only at ha₁ ha₂ hb₁ hb₂
    subst ha₁ ha₂ hb₁ hb₂
    have hy : y₁ = y₂ := by simpa using congrArg Prod.snd heq
    subst hy
    have hz : z₁ = z₂ := add_left_cancel (congrArg Prod.fst heq)
    subst hz
    exact ⟨rfl, rfl⟩

/-- The seed graph $E$ and anti-diagonal subgroup $B_1$ form a direct sum in
$\mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
theorem isDirectSum_seedGraph_tileComp1 : IsDirectSum seedGraph tileComp1 := by
  rw [isDirectSum_iff_add_eq_univ_and_unique]
  refine ⟨Set.eq_univ_iff_forall.mpr fun ⟨u, v⟩ ↦ ?_, fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  · obtain ⟨y, hy⟩ := bijective_seedProfile_add_id.2 (u + v)
    dsimp only at hy
    refine Set.mem_add.mpr ⟨(seedProfile y, y), by simp,
      (u - seedProfile y, -(u - seedProfile y)), by simp, ?_⟩
    ext
    · simp
    · dsimp only
      calc y + -(u - seedProfile y) = (seedProfile y + y) - u := by abel
        _ = (u + v) - u := by rw [hy]
        _ = v := by abel
  · rcases a₁ with ⟨x₁, y₁⟩; rcases a₂ with ⟨x₂, y₂⟩
    rcases b₁ with ⟨z₁, w₁⟩; rcases b₂ with ⟨z₂, w₂⟩
    rw [mem_seedGraph_iff] at ha₁ ha₂
    rw [mem_tileComp1_iff] at hb₁ hb₂
    dsimp only at ha₁ ha₂ hb₁ hb₂
    subst ha₁ ha₂ hb₁ hb₂
    have hsum : seedProfile y₁ + y₁ = seedProfile y₂ + y₂ := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [Prod.fst_add, Prod.snd_add] at h1 h2
      calc seedProfile y₁ + y₁ = (seedProfile y₁ + z₁) + (y₁ + -z₁) := by abel
        _ = (seedProfile y₂ + z₂) + (y₂ + -z₂) := by rw [h1, h2]
        _ = seedProfile y₂ + y₂ := by abel
    have hy : y₁ = y₂ := bijective_seedProfile_add_id.1 hsum
    subst hy
    have hz : z₁ = z₂ := add_left_cancel (congrArg Prod.fst heq)
    subst hz
    exact ⟨rfl, rfl⟩

private def seedAuxHom : ZMod 12 × ZMod 12 →+ ZMod 2 × ZMod 12 where
  toFun p := (ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) (p.1 - p.2), p.1 + 2 * p.2)
  map_zero' := by simp
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_sub, map_add]; ring
    · simp only [Prod.fst_add, Prod.snd_add]; ring

private lemma seedAuxHom_tileComp2Param (q : ZMod 3 × ZMod 2 × ZMod 2) :
    seedAuxHom (tileComp2Param q) = if q.2.2 = 0 then 0 else (1, 3) := by
  revert q; decide

private lemma injective_seedAuxHom_seedProfile :
    Injective (fun y : ZMod 12 ↦ seedAuxHom (seedProfile y, y)) := by decide

private lemma seedAuxHom_seedProfile_ne_add (y₁ y₂ : ZMod 12) :
    seedAuxHom (seedProfile y₁, y₁) ≠ seedAuxHom (seedProfile y₂, y₂) + (1, 3) := by
  revert y₁ y₂; decide

/-- The seed graph $E$ and $12$-point set $B_2$ form a direct sum in
$\mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
theorem isDirectSum_seedGraph_tileComp2 : IsDirectSum seedGraph tileComp2 := by
  rw [isDirectSum_iff_ncard_mul_and_inter_sub]
  refine ⟨by simp [Fintype.card_prod, ZMod.card 12], ?_⟩
  refine Set.Subset.antisymm (fun d ⟨hdE, hdB⟩ ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
  · obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Set.mem_sub.mp hdE
    obtain ⟨b₂, hb₂, b₁, hb₁, hbd⟩ := Set.mem_sub.mp hdB
    have heq : e₁ + b₁ = e₂ + b₂ := by
      calc e₁ + b₁ = (e₁ - e₂) + (e₂ + b₁) := by abel
        _ = (b₂ - b₁) + (e₂ + b₁) := by rw [← hbd]
        _ = e₂ + b₂ := by abel
    rcases e₁ with ⟨x₁, y₁⟩; rcases e₂ with ⟨x₂, y₂⟩
    rw [mem_seedGraph_iff] at he₁ he₂
    dsimp only at he₁ he₂; subst he₁ he₂
    rw [tileComp2_eq_range] at hb₁ hb₂
    obtain ⟨q₁, rfl⟩ := hb₁; obtain ⟨q₂, rfl⟩ := hb₂
    have hphi := congrArg seedAuxHom heq
    rw [map_add, map_add, seedAuxHom_tileComp2Param, seedAuxHom_tileComp2Param] at hphi
    have hy : y₁ = y₂ := by
      split_ifs at hphi with hc₁ hc₂ hc₂
      · exact injective_seedAuxHom_seedProfile (by simpa using hphi)
      · exact (seedAuxHom_seedProfile_ne_add y₁ y₂ (by simpa using hphi)).elim
      · exact (seedAuxHom_seedProfile_ne_add y₂ y₁ (by simpa using hphi.symm)).elim
      · exact injective_seedAuxHom_seedProfile (add_right_cancel hphi)
    subst hy
    exact Set.mem_singleton_iff.mpr (sub_self _)
  · exact ⟨⟨(seedProfile 0, 0), by simp, (seedProfile 0, 0), by simp, sub_self _⟩,
      ⟨tileComp2Param 0, tileComp2_eq_range ▸ ⟨0, rfl⟩,
       tileComp2Param 0, tileComp2_eq_range ▸ ⟨0, rfl⟩, sub_self _⟩⟩

/-- Every set $B_i$ in `tileCompFamily` is a tiling complement of `seedGraph` in
$\mathbb{Z}_{12} \times \mathbb{Z}_{12}$. -/
theorem isDirectSum_seedGraph_tileCompFamily (i : Fin 3) :
    IsDirectSum seedGraph (tileCompFamily i) := by
  fin_cases i
  · exact isDirectSum_seedGraph_tileComp0
  · exact isDirectSum_seedGraph_tileComp1
  · exact isDirectSum_seedGraph_tileComp2

/-! ### 3. Indicator Fourier transforms of $B_0, B_1, B_2$ -/

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    (∑ x : ZMod 3, f x) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), add_assoc]

private lemma sum_zmod5 {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    (∑ x : ZMod 5, f x) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv,
    Finset.sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    Finset.sum_pair (by decide : (3 : ZMod 5) ≠ 4)]
  abel

/-- Fourier transform of the horizontal complement $B_0$:
$\widehat{\mathbf{1}_{B_0}}(u, v) = 12\,\mathbf{1}_{\{u = 0\}}$. -/
theorem fourierInd_tileComp0 (u v : ZMod 12) :
    fourierInd tileComp0 (u, v) = if u = 0 then 12 else 0 := by
  classical
  have hfin : tileComp0.toFinset = Finset.univ.image (fun x : ZMod 12 ↦ (x, (0 : ZMod 12))) := by
    ext ⟨x, y⟩; simp [eq_comm]
  rw [fourierInd_eq_sum_toFinset, hfin,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  have hterm : ∀ x : ZMod 12,
      ZMod.stdAddChar (u * x) * ZMod.stdAddChar (v * 0) = zmodAddCharEquiv 12 u x := fun x ↦ by
    simp
  simp_rw [hterm, AddChar.sum_eq_ite, ZMod.card 12, Nat.cast_ofNat,
    map_eq_zero_iff (zmodAddCharEquiv 12) (zmodAddCharEquiv 12).injective]

/-- Fourier transform of the anti-diagonal complement $B_1$:
$\widehat{\mathbf{1}_{B_1}}(u, v) = 12\,\mathbf{1}_{\{u = v\}}$. -/
theorem fourierInd_tileComp1 (u v : ZMod 12) :
    fourierInd tileComp1 (u, v) = if u = v then 12 else 0 := by
  classical
  have hfin : tileComp1.toFinset = Finset.univ.image (fun x : ZMod 12 ↦ (x, -x)) := by
    ext ⟨x, y⟩; simp [eq_comm]
  rw [fourierInd_eq_sum_toFinset, hfin,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  have hterm : ∀ x : ZMod 12,
      ZMod.stdAddChar (u * x) * ZMod.stdAddChar (v * (-x)) =
        zmodAddCharEquiv 12 (u - v) x := fun x ↦ by
    rw [← AddChar.map_add_eq_mul, zmodAddCharEquiv_apply]
    congr 1; ring
  simp_rw [hterm, AddChar.sum_eq_ite, ZMod.card 12, Nat.cast_ofNat,
    map_eq_zero_iff (zmodAddCharEquiv 12) (zmodAddCharEquiv 12).injective, sub_eq_zero]

/-- Factored Fourier transform of $B_2$:
$\widehat{\mathbf{1}_{B_2}}(u, v) = (1 + \zeta^{3u})(1 + \zeta^{6v})
(1 + \zeta^{4(u + v)} + \zeta^{8(u + v)})$ for $\zeta = e^{2\pi i / 12}$. -/
theorem fourierInd_tileComp2 (u v : ZMod 12) :
    fourierInd tileComp2 (u, v) =
      (1 + ZMod.stdAddChar (3 * u)) * (1 + ZMod.stdAddChar (6 * v)) *
        (1 + ZMod.stdAddChar (4 * (u + v)) + ZMod.stdAddChar (8 * (u + v))) := by
  classical
  have hfin : tileComp2.toFinset = Finset.univ.image tileComp2Param := by
    ext p; simp [tileComp2_eq_range]
  rw [fourierInd_eq_sum_toFinset, hfin,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_tileComp2Param h)]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (a : ZMod 3) (b c : ZMod 2),
      ZMod.stdAddChar (u * (tileComp2Param (a, b, c)).1) *
          ZMod.stdAddChar (v * (tileComp2Param (a, b, c)).2) =
        ZMod.stdAddChar ((c.val : ZMod 12) * (3 * u)) *
          ZMod.stdAddChar ((b.val : ZMod 12) * (6 * v)) *
          ZMod.stdAddChar ((a.val : ZMod 12) * (4 * (u + v))) := fun a b c ↦ by
    simp only [tileComp2Param, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hterm, sum_zmod3, sum_zmod2]
  have hv2 : ((2 : ZMod 3).val : ZMod 12) = 2 := by decide
  simp only [ZMod.val_zero, ZMod.val_one, hv2, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
    AddChar.map_zero_eq_one]
  rw [show (2 : ZMod 12) * (4 * (u + v)) = 8 * (u + v) by ring]; ring

/-! ### 4. Absence of a common $12$-point spectrum for $B_0, B_1, B_2$ -/

private lemma stdAddChar_six_zmod12 : ZMod.stdAddChar (6 : ZMod 12) = -1 := by
  have hsq : (ZMod.stdAddChar (6 : ZMod 12) - 1) * (ZMod.stdAddChar (6 : ZMod 12) + 1) = 0 := by
    calc (ZMod.stdAddChar (6 : ZMod 12) - 1) * (ZMod.stdAddChar (6 : ZMod 12) + 1)
        = ZMod.stdAddChar (6 : ZMod 12) * ZMod.stdAddChar (6 : ZMod 12) - 1 := by ring
      _ = ZMod.stdAddChar ((6 : ZMod 12) + 6) - 1 := by rw [← AddChar.map_add_eq_mul]
      _ = ZMod.stdAddChar (0 : ZMod 12) - 1 := by congr 2
      _ = 0 := by simp
  have hne1 : ZMod.stdAddChar (6 : ZMod 12) - 1 ≠ 0 := fun h ↦
    (by decide : (6 : ZMod 12) ≠ 0) <|
      ZMod.injective_stdAddChar (by simpa using sub_eq_zero.mp h)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsq).resolve_left hne1)

private lemma one_add_stdAddChar_eq_zero_iff (x : ZMod 12) :
    1 + ZMod.stdAddChar x = 0 ↔ x = 6 := by
  refine ⟨fun h ↦ ZMod.injective_stdAddChar ?_, ?_⟩
  · rw [stdAddChar_six_zmod12]; exact eq_neg_of_add_eq_zero_right h
  · rintro rfl; rw [stdAddChar_six_zmod12, add_neg_cancel]

private lemma one_add_stdAddChar_six_mul (v : ZMod 12) :
    1 + ZMod.stdAddChar (6 * v) = if 6 * v = 0 then 2 else 0 := by
  have hcases : 6 * v = 0 ∨ 6 * v = 6 := by revert v; decide
  rcases hcases with h0 | h6
  · rw [h0]; simp; norm_num
  · simp only [h6, (by decide : (6 : ZMod 12) ≠ 0), ↓reduceIte, stdAddChar_six_zmod12,
      add_neg_cancel]

private lemma one_add_stdAddChar_four_add_eight (w : ZMod 12) :
    1 + ZMod.stdAddChar (4 * w) + ZMod.stdAddChar (8 * w) = if 4 * w = 0 then 3 else 0 := by
  split_ifs with hw
  · have hw8 : 8 * w = 0 := by calc 8 * w = 2 * (4 * w) := by ring
      _ = 0 := by rw [hw, mul_zero]
    rw [hw, hw8]; simp; norm_num
  · have hcube : (ZMod.stdAddChar (4 * w) - 1) *
        (1 + ZMod.stdAddChar (4 * w) + ZMod.stdAddChar (8 * w)) = 0 := by
      have h2 : ZMod.stdAddChar (4 * w) * ZMod.stdAddChar (4 * w) = ZMod.stdAddChar (8 * w) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      have h3 : ZMod.stdAddChar (4 * w) * ZMod.stdAddChar (8 * w) = 1 := by
        rw [← AddChar.map_add_eq_mul, show 4 * w + 8 * w = ((12 : ℕ) : ZMod 12) * w by ring,
          ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
      calc (ZMod.stdAddChar (4 * w) - 1) *
            (1 + ZMod.stdAddChar (4 * w) + ZMod.stdAddChar (8 * w))
          = ZMod.stdAddChar (4 * w) * ZMod.stdAddChar (8 * w) - 1 +
            (ZMod.stdAddChar (4 * w) * ZMod.stdAddChar (4 * w) - ZMod.stdAddChar (8 * w)) := by
            ring
        _ = 0 := by rw [h2, h3]; ring
    have hne1 : ZMod.stdAddChar (4 * w) - 1 ≠ 0 := fun h ↦ hw <|
      ZMod.injective_stdAddChar (by simpa using sub_eq_zero.mp h)
    exact (mul_eq_zero.mp hcube).resolve_left hne1

private def mod2Hom12 : ZMod 12 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2)).toAddMonoidHom

private def specClassHom : ZMod 12 × ZMod 12 →+ ZMod 3 × ZMod 2 where
  toFun p := (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3) (p.1 + p.2), mod2Hom12 p.2)
  map_zero' := by simp
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
    · simp only [Prod.snd_add, map_add]

private lemma six_mul_eq_zero_of_mod2_eq_zero {v : ZMod 12} (hv : mod2Hom12 v = 0) :
    6 * v = 0 := by revert v; decide

private lemma four_mul_eq_zero_of_cast3_eq_zero {w : ZMod 12}
    (hw : ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3) w = 0) : 4 * w = 0 := by revert w; decide

private lemma mod2_eq_zero_of_three_mul_eq_six {d : ZMod 12} (hd : 3 * d = 6) :
    mod2Hom12 d = 0 := by revert d; decide

private lemma card_odd_zmod12 :
    (Finset.univ.filter (fun x : ZMod 12 ↦ mod2Hom12 x = 1)).card = 6 := by decide

private lemma mod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma card_filter_odd_of_injOn {L : Finset (ZMod 12 × ZMod 12)} (hL : L.card = 12)
    {g : ZMod 12 × ZMod 12 → ZMod 12} (hinj : Set.InjOn g (L : Set (ZMod 12 × ZMod 12))) :
    (L.filter (fun p ↦ mod2Hom12 (g p) = 1)).card = 6 := by
  have himg : L.image g = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hL, ZMod.card 12])
  have h := congrArg (fun s : Finset (ZMod 12) ↦ (s.filter (fun x ↦ mod2Hom12 x = 1)).card) himg
  rwa [Finset.filter_image, Finset.card_image_of_injOn
    (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))), card_odd_zmod12] at h

private lemma card_le_two_of_pairwise_three_mul_sub_eq_six {s : Finset (ZMod 12 × ZMod 12)}
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 3 * (q.1 - p.1) = 6) : s.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 1 < (s.erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
  obtain ⟨p₂, hp₂e⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase p₁).card)
  obtain ⟨hne21, hp₂⟩ := Finset.mem_erase.mp hp₂e
  obtain ⟨p₃, hp₃e⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hp₂e]; omega : 0 < ((s.erase p₁).erase p₂).card)
  obtain ⟨hne32, hp₃e'⟩ := Finset.mem_erase.mp hp₃e
  obtain ⟨hne31, hp₃⟩ := Finset.mem_erase.mp hp₃e'
  have hsum6 : (6 : ZMod 12) = (6 : ZMod 12) + 6 := by
    calc (6 : ZMod 12) = 3 * (p₃.1 - p₁.1) := (h p₁ hp₁ p₃ hp₃ hne31.symm).symm
      _ = 3 * (p₃.1 - p₂.1) + 3 * (p₂.1 - p₁.1) := by ring
      _ = 6 + 6 := by rw [h p₂ hp₂ p₃ hp₃ hne32.symm, h p₁ hp₁ p₂ hp₂ hne21.symm]
  exact (by decide : (6 : ZMod 12) ≠ (6 : ZMod 12) + 6) hsum6

/-- The three $12$-point complements $B_0, B_1, B_2 \subseteq \mathbb{Z}_{12} \times
\mathbb{Z}_{12}$ admit no common spectrum $\Lambda \subseteq \mathbb{Z}_{12} \times
\mathbb{Z}_{12}$. -/
theorem not_exists_common_isSpectrum2D_tileComp :
    ¬ ∃ Λ : Set (ZMod 12 × ZMod 12),
        IsSpectrum2D tileComp0 Λ ∧ IsSpectrum2D tileComp1 Λ ∧ IsSpectrum2D tileComp2 Λ := by
  classical
  rintro ⟨Λ, h0, h1, h2⟩
  obtain ⟨hcard, horth0⟩ := isSpectrum2D_iff_ncard_and_fourierInd.mp h0
  obtain ⟨_, horth1⟩ := isSpectrum2D_iff_ncard_and_fourierInd.mp h1
  obtain ⟨_, horth2⟩ := isSpectrum2D_iff_ncard_and_fourierInd.mp h2
  rw [ncard_tileComp0] at hcard
  let L : Finset (ZMod 12 × ZMod 12) := Λ.toFinset
  have hL_card : L.card = 12 := by rw [← Set.ncard_eq_toFinset_card', hcard]
  have hodd_fst : (L.filter (fun p ↦ mod2Hom12 p.1 = 1)).card = 6 :=
    card_filter_odd_of_injOn hL_card fun p hp q hq hpq ↦ by
      by_contra hne
      have hz := horth0 p (Set.mem_toFinset.mp hp) q (Set.mem_toFinset.mp hq) hne
      rw [show q - p = (q.1 - p.1, q.2 - p.2) from rfl, fourierInd_tileComp0,
        sub_eq_zero.mpr hpq.symm] at hz
      norm_num at hz
  have hodd_diff : (L.filter (fun p ↦ mod2Hom12 (p.1 - p.2) = 1)).card = 6 :=
    card_filter_odd_of_injOn hL_card fun p hp q hq hpq ↦ by
      by_contra hne
      have hz := horth1 p (Set.mem_toFinset.mp hp) q (Set.mem_toFinset.mp hq) hne
      have huv : q.1 - p.1 = q.2 - p.2 := by
        have hpq' : p.1 - p.2 = q.1 - q.2 := hpq
        calc q.1 - p.1 = (q.1 - q.2) - (p.1 - p.2) + (q.2 - p.2) := by abel
          _ = q.2 - p.2 := by rw [hpq', sub_self, zero_add]
      rw [show q - p = (q.1 - p.1, q.2 - p.2) from rfl, fourierInd_tileComp1, huv] at hz
      norm_num at hz
  let C : ZMod 3 × ZMod 2 → Finset (ZMod 12 × ZMod 12) :=
    fun c ↦ L.filter (fun p ↦ specClassHom p = c)
  have hsame_diff : ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
      specClassHom p = specClassHom q → 3 * (q.1 - p.1) = 6 := by
    intro p hp q hq hne hcls
    have hd : specClassHom (q - p) = 0 := by rw [map_sub, hcls, sub_self]
    have h4 : 4 * ((q.1 - p.1) + (q.2 - p.2)) = 0 :=
      four_mul_eq_zero_of_cast3_eq_zero (congrArg Prod.fst hd)
    have h6 : 6 * (q.2 - p.2) = 0 :=
      six_mul_eq_zero_of_mod2_eq_zero (congrArg Prod.snd hd)
    have hz := horth2 p (Set.mem_toFinset.mp hp) q (Set.mem_toFinset.mp hq) hne
    rw [show q - p = (q.1 - p.1, q.2 - p.2) from rfl, fourierInd_tileComp2,
      one_add_stdAddChar_six_mul, one_add_stdAddChar_four_add_eight, h6, h4] at hz
    simp only [↓reduceIte] at hz
    have hz' : (1 + ZMod.stdAddChar (3 * (q.1 - p.1))) * 6 = 0 := by linear_combination hz
    exact (one_add_stdAddChar_eq_zero_iff _).mp ((mul_eq_zero.mp hz').resolve_right (by norm_num))
  have hC_le : ∀ c, (C c).card ≤ 2 := fun c ↦
    card_le_two_of_pairwise_three_mul_sub_eq_six fun p hp q hq hne ↦ by
      simp only [C, Finset.mem_filter] at hp hq
      exact hsame_diff p hp.1 q hq.1 hne (hp.2.trans hq.2.symm)
  have hL_part : (∑ c : ZMod 3 × ZMod 2, (C c).card) = 12 := by
    refine Eq.trans ?_ hL_card
    exact (Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2))).symm.trans
      (congrArg Finset.card (by ext p; simp [C]))
  have hC_eq : ∀ c, (C c).card = 2 := fun c ↦ by
    have hsum_eq : ∑ d : ZMod 3 × ZMod 2, (C d).card = ∑ _ : ZMod 3 × ZMod 2, 2 := by
      rw [hL_part, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card 3, ZMod.card 2]
      rfl
    exact (Finset.sum_eq_sum_iff_of_le (fun d _ ↦ hC_le d)).mp hsum_eq c (Finset.mem_univ c)
  have hpar_const : ∀ c, ∀ p ∈ C c, ∀ q ∈ C c, mod2Hom12 p.1 = mod2Hom12 q.1 := by
    intro c p hp q hq
    by_cases hpq : p = q
    · rw [hpq]
    · simp only [C, Finset.mem_filter] at hp hq
      have h0 := mod2_eq_zero_of_three_mul_eq_six
        (hsame_diff p hp.1 q hq.1 hpq (hp.2.trans hq.2.symm))
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  let isOddClass (β : ZMod 3) (γ : ZMod 2) : Prop := ∀ p ∈ C (β, γ), mod2Hom12 p.1 = 1
  have hclass_dichot : ∀ β γ, isOddClass β γ ∨ ∀ p ∈ C (β, γ), mod2Hom12 p.1 = 0 := by
    intro β γ
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hC_eq (β, γ)]; omega)
    rcases mod2_eq_zero_or_one (mod2Hom12 p₀.1) with h0 | h1
    · exact Or.inr fun p hp ↦ (hpar_const (β, γ) p hp p₀ hp₀).trans h0
    · exact Or.inl fun p hp ↦ (hpar_const (β, γ) p hp p₀ hp₀).trans h1
  have hfilter_part : ∀ P : ZMod 12 × ZMod 12 → Prop, [DecidablePred P] →
      (L.filter P).card = ∑ γ : ZMod 2, ∑ β : ZMod 3, ((C (β, γ)).filter P).card := fun P _ ↦ by
    have hbi : L.filter P = Finset.univ.biUnion (fun c : ZMod 3 × ZMod 2 ↦ (C c).filter P) := by
      ext p; simp [C]
    rw [hbi, Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2)),
      Fintype.sum_prod_type, Finset.sum_comm]
  have hcard_fst_cls : ∀ β γ,
      ((C (β, γ)).filter (fun p ↦ mod2Hom12 p.1 = 1)).card = if isOddClass β γ then 2 else 0 := by
    intro β γ; rcases hclass_dichot β γ with hodd | heven
    · simp only [hodd, ↓reduceIte, Finset.filter_true_of_mem hodd, hC_eq]
    · have hnot : ¬ isOddClass β γ := by
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hC_eq (β, γ)]; omega)
        exact fun ho ↦ (by decide : (0 : ZMod 2) ≠ 1) ((heven p₀ hp₀).symm.trans (ho p₀ hp₀))
      simp only [hnot, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp; rw [heven p hp]; decide
  have hcard_diff_zero : ∀ β,
      ((C (β, 0)).filter (fun p ↦ mod2Hom12 (p.1 - p.2) = 1)).card =
        if isOddClass β 0 then 2 else 0 := fun β ↦ by
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun p hp ↦ ?_)) (hcard_fst_cls β 0)
    have hp2 : mod2Hom12 p.2 = 0 := congrArg Prod.snd (Finset.mem_filter.mp hp).2
    rw [map_sub, hp2, sub_zero]
  have hcard_diff_one : ∀ β,
      ((C (β, 1)).filter (fun p ↦ mod2Hom12 (p.1 - p.2) = 1)).card =
        if isOddClass β 1 then 0 else 2 := fun β ↦ by
    rcases hclass_dichot β 1 with hodd | heven
    · simp only [hodd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      have hp2 : mod2Hom12 p.2 = 1 := congrArg Prod.snd (Finset.mem_filter.mp hp).2
      rw [map_sub, hodd p hp, hp2, sub_self]; decide
    · have hnot : ¬ isOddClass β 1 := by
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hC_eq (β, 1)]; omega)
        exact fun ho ↦ (by decide : (0 : ZMod 2) ≠ 1) ((heven p₀ hp₀).symm.trans (ho p₀ hp₀))
      have hall : ∀ p ∈ C (β, 1), mod2Hom12 (p.1 - p.2) = 1 := fun p hp ↦ by
        have hp2 : mod2Hom12 p.2 = 1 := congrArg Prod.snd (Finset.mem_filter.mp hp).2
        rw [map_sub, heven p hp, hp2]; decide
      simp only [hnot, ↓reduceIte, Finset.filter_true_of_mem hall, hC_eq]
  let a : ℕ := (Finset.univ.filter (fun β : ZMod 3 ↦ isOddClass β 0)).card
  let b : ℕ := (Finset.univ.filter (fun β : ZMod 3 ↦ isOddClass β 1)).card
  have hb_le : b ≤ 3 := (Finset.card_le_univ _).trans (by rw [ZMod.card 3])
  have hsum_fst : ∑ β : ZMod 3, (if isOddClass β 0 then 2 else 0) = 2 * a := by
    dsimp only [a]; rw [Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> rfl
  have hsum_snd : ∑ β : ZMod 3, (if isOddClass β 1 then 2 else 0) = 2 * b := by
    dsimp only [b]; rw [Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> rfl
  have hsum_compl : ∑ β : ZMod 3, (if isOddClass β 1 then 0 else 2) = 2 * (3 - b) := by
    have hadd : (∑ β : ZMod 3, (if isOddClass β 1 then 0 else 2)) +
        (∑ β : ZMod 3, (if isOddClass β 1 then 2 else 0)) = 6 := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ β : ZMod 3,
          (if isOddClass β 1 then 0 else 2) + (if isOddClass β 1 then 2 else 0) = 2 :=
        fun _ ↦ by split_ifs <;> rfl
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card 3]; rfl
    rw [hsum_snd] at hadd; omega
  rw [hfilter_part, sum_zmod2] at hodd_fst hodd_diff
  simp_rw [hcard_fst_cls] at hodd_fst
  simp_rw [hcard_diff_zero, hcard_diff_one] at hodd_diff
  rw [hsum_fst, hsum_snd] at hodd_fst
  rw [hsum_fst, hsum_compl] at hodd_diff
  omega

/-! ### 5. Five-layer amplification $\widetilde{A}_- \subseteq (\mathbb{Z}_{12} \times
\mathbb{Z}_{12}) \times \mathbb{Z}_5$ -/

/-- Layer assignment $\jmath : \mathbb{Z}_5 \to \{0, 1, 2\}$ given by $\jmath(0) = 0$,
$\jmath(1) = \jmath(2) = 2$, and $\jmath(3) = \jmath(4) = 1$. -/
def tileLayerAssign (t : ZMod 5) : Fin 3 :=
  match t.val with
  | 0 => 0
  | 1 | 2 => 2
  | _ => 1
lemma tileLayerAssign_def (t : ZMod 5) :
    tileLayerAssign t = match t.val with | 0 => 0 | 1 | 2 => 2 | _ => 1 := by rfl
@[simp, grind =] lemma tileLayerAssign_zero : tileLayerAssign 0 = 0 := by rfl
@[simp, grind =] lemma tileLayerAssign_one : tileLayerAssign 1 = 2 := by rfl
@[simp, grind =] lemma tileLayerAssign_two : tileLayerAssign 2 = 2 := by rfl
@[simp, grind =] lemma tileLayerAssign_three : tileLayerAssign 3 = 1 := by rfl
@[simp, grind =] lemma tileLayerAssign_four : tileLayerAssign 4 = 1 := by rfl

/-- Five-layer subset $\widetilde{A}_- = \bigcup_{t \in \mathbb{Z}_5}
(B_{\jmath(t)} \times \{t\}) \subseteq (\mathbb{Z}_{12} \times \mathbb{Z}_{12}) \times
\mathbb{Z}_5$. -/
def layeredTileMinus : Set ((ZMod 12 × ZMod 12) × ZMod 5) :=
  layerUnion tileCompFamily tileLayerAssign
lemma layeredTileMinus_def :
    layeredTileMinus = layerUnion tileCompFamily tileLayerAssign := by rfl
@[simp, grind =] lemma mem_layeredTileMinus_iff {p : (ZMod 12 × ZMod 12) × ZMod 5} :
    p ∈ layeredTileMinus ↔ p.1 ∈ tileCompFamily (tileLayerAssign p.2) := by
  rw [layeredTileMinus_def, mem_layerUnion_iff]

/-- The five-layer set $\widetilde{A}_-$ has cardinality $60$. -/
@[simp] theorem ncard_layeredTileMinus : layeredTileMinus.ncard = 60 := by
  rw [layeredTileMinus_def, ncard_layerUnion ncard_tileCompFamily tileLayerAssign]

/-- Explicit three-block union representation
$\widetilde{A}_- = (B_0 \times \{0\}) \cup (B_1 \times \{3, 4\}) \cup (B_2 \times \{1, 2\})$. -/
theorem layeredTileMinus_eq_union :
    layeredTileMinus =
      tileComp0 ×ˢ {(0 : ZMod 5)} ∪ tileComp1 ×ˢ {3, 4} ∪ tileComp2 ×ˢ {1, 2} := by
  have ht5 : ∀ t : ZMod 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
  ext ⟨p, t⟩
  simp only [mem_layeredTileMinus_iff, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  rcases ht5 t with rfl | rfl | rfl | rfl | rfl
  · simp [show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
      show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide]
  · simp [show (1 : ZMod 5) ≠ 0 by decide, show (1 : ZMod 5) ≠ 3 by decide,
      show (1 : ZMod 5) ≠ 4 by decide]
  · simp [show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 3 by decide,
      show (2 : ZMod 5) ≠ 4 by decide]
  · simp [show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 2 by decide]
  · simp [show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      show (4 : ZMod 5) ≠ 2 by decide]

/-- The product seed $E \times \{0\}$ and five-layer set $\widetilde{A}_-$ form a direct sum in
$(\mathbb{Z}_{12} \times \mathbb{Z}_{12}) \times \mathbb{Z}_5$. -/
theorem isDirectSum_seedGraph_zero_layeredTileMinus :
    IsDirectSum (seedGraph ×ˢ {(0 : ZMod 5)}) layeredTileMinus := by
  rw [layeredTileMinus_def]
  exact isDirectSum_prod_zero_layerUnion isDirectSum_seedGraph_tileCompFamily

private lemma fourierInd_tileComp2_diag_eq_zero {u : ZMod 12} (hu : u ≠ 0) :
    fourierInd tileComp2 (u, u) = 0 := by
  have hcases : 3 * u = 6 ∨ 6 * u ≠ 0 ∨ 4 * (u + u) ≠ 0 := by
    revert u hu; decide
  rw [fourierInd_tileComp2, one_add_stdAddChar_six_mul, one_add_stdAddChar_four_add_eight]
  rcases hcases with h3 | h6 | h4
  · rw [(one_add_stdAddChar_eq_zero_iff _).mpr h3, zero_mul, zero_mul]
  · simp [h6]
  · simp [h4]

/-- Zero-frequency cancellation equivalence for $\widetilde{A}_-$:
$\widehat{\mathbf{1}_{\widetilde{A}_-}}(u, v, 0) = 0$ if and only if
$\widehat{\mathbf{1}_{B_0}}(u, v) = \widehat{\mathbf{1}_{B_1}}(u, v) =
\widehat{\mathbf{1}_{B_2}}(u, v) = 0$. -/
theorem charSum_layeredTileMinus_zero_eq_zero_iff (u v : ZMod 12) :
    charSum layeredTileMinus (prodAddCharEquiv (prodZModDualEquiv 12 12 (u, v), 0)) = 0 ↔
      fourierInd tileComp0 (u, v) = 0 ∧
        fourierInd tileComp1 (u, v) = 0 ∧
        fourierInd tileComp2 (u, v) = 0 := by
  have hsum : charSum layeredTileMinus (prodAddCharEquiv (prodZModDualEquiv 12 12 (u, v), 0)) =
      fourierInd tileComp0 (u, v) + 2 * fourierInd tileComp1 (u, v) +
        2 * fourierInd tileComp2 (u, v) := by
    rw [layeredTileMinus_def, charSum_layerUnion_zero_right, sum_zmod5]
    simp only [tileLayerAssign_zero, tileLayerAssign_one, tileLayerAssign_two,
      tileLayerAssign_three, tileLayerAssign_four, tileCompFamily_zero, tileCompFamily_one,
      tileCompFamily_two, ← fourierInd_def]
    ring
  rw [hsum]
  refine ⟨fun hz ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ by rw [h0, h1, h2]; ring⟩
  by_cases hu : u = 0
  · subst hu
    rw [fourierInd_tileComp0, fourierInd_tileComp1, fourierInd_tileComp2,
      one_add_stdAddChar_six_mul, one_add_stdAddChar_four_add_eight] at hz
    simp only [mul_zero, AddChar.map_zero_eq_one, zero_add] at hz
    split_ifs at hz <;> norm_num at hz
  · by_cases huv : u = v
    · subst huv
      rw [fourierInd_tileComp0, fourierInd_tileComp1, fourierInd_tileComp2_diag_eq_zero hu] at hz
      simp only [hu, ↓reduceIte] at hz
      norm_num at hz
    · have h0 : fourierInd tileComp0 (u, v) = 0 := by
        rw [fourierInd_tileComp0]; simp only [hu, ↓reduceIte]
      have h1 : fourierInd tileComp1 (u, v) = 0 := by
        rw [fourierInd_tileComp1]; simp only [huv, ↓reduceIte]
      rw [h0, h1, zero_add, mul_zero, zero_add, mul_eq_zero] at hz
      exact ⟨h0, h1, hz.resolve_left (by norm_num)⟩

/-- The five-layer set $\widetilde{A}_-$ tiles $(\mathbb{Z}_{12} \times \mathbb{Z}_{12}) \times
\mathbb{Z}_5$ by translations but is not spectral. -/
theorem isGroupTile_and_not_isSpectralFinite_layeredTileMinus :
    IsGroupTile layeredTileMinus ∧ ¬ IsSpectralFinite layeredTileMinus := by
  refine ⟨isGroupTile_iff.mpr ⟨seedGraph ×ˢ {(0 : ZMod 5)},
    isDirectSum_seedGraph_zero_layeredTileMinus.symm⟩, ?_⟩
  rw [layeredTileMinus_def]
  refine not_isSpectralFinite_layerUnion (by omega) ncard_tileCompFamily
    (fun ξ hξ i ↦ ?_) (fun ⟨Λ', _, hΛ'⟩ ↦ ?_)
  · obtain ⟨⟨u, v⟩, rfl⟩ := (prodZModDualEquiv 12 12).surjective ξ
    rw [← layeredTileMinus_def] at hξ
    obtain ⟨h0, h1, h2⟩ := (charSum_layeredTileMinus_zero_eq_zero_iff u v).mp hξ
    fin_cases i
    · simpa [fourierInd_def] using h0
    · simpa [fourierInd_def] using h1
    · simpa [fourierInd_def] using h2
  · refine not_exists_common_isSpectrum2D_tileComp
      ⟨(prodZModDualEquiv 12 12).symm '' Λ', ?_, ?_, ?_⟩
    · rw [isSpectrum2D_iff]; simpa [Set.image_image] using hΛ' 0
    · rw [isSpectrum2D_iff]; simpa [Set.image_image] using hΛ' 1
    · rw [isSpectrum2D_iff]; simpa [Set.image_image] using hΛ' 2

/-! ### 6. Chinese remainder passage to $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ -/

/-- The $60$-element non-spectral tile $A_- = \Phi(\widetilde{A}_-) \subseteq
\mathbb{Z}_{60} \times \mathbb{Z}_{12}$. -/
def tileMinus : Set (ZMod 60 × ZMod 12) := crtPhysicalEquiv '' layeredTileMinus
lemma tileMinus_def : tileMinus = crtPhysicalEquiv '' layeredTileMinus := by rfl

/-- The $12$-element tiling partner $T_- = \Phi(E \times \{0\}) \subseteq
\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ of `tileMinus`. -/
def tilePartnerMinus : Set (ZMod 60 × ZMod 12) :=
  crtPhysicalEquiv '' (seedGraph ×ˢ {(0 : ZMod 5)})
lemma tilePartnerMinus_def :
    tilePartnerMinus = crtPhysicalEquiv '' (seedGraph ×ˢ {(0 : ZMod 5)}) := by rfl

/-- Explicit coordinate description of the $60$-element tile
$A_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$. -/
theorem tileMinus_eq_explicit :
    tileMinus =
      {q | ∃ x : ZMod 12, q = ((25 * x.val : ZMod 60), 0)} ∪
      {q | ∃ t ∈ ({3, 4} : Set (ZMod 5)), ∃ x : ZMod 12,
        q = ((25 * x.val + 36 * t.val : ZMod 60), -x)} ∪
      {q | ∃ t ∈ ({1, 2} : Set (ZMod 5)), ∃ a : ZMod 3, ∃ b c : ZMod 2,
        q = ((25 * (3 * c.val + 4 * a.val) + 36 * t.val : ZMod 60),
          (4 * a.val + 6 * b.val : ZMod 12))} := by
  rw [tileMinus_def, layeredTileMinus_eq_union, Set.image_union, Set.image_union]
  refine congrArg₂ Set.union (congrArg₂ Set.union ?_ ?_) ?_
  · ext q
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.exists,
      mem_tileComp0_iff]
    constructor
    · rintro ⟨x, _, _, ⟨rfl, rfl⟩, rfl⟩; exact ⟨x, by simp [crtPhysicalEquiv_apply]⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, 0, 0, ⟨rfl, rfl⟩, by simp [crtPhysicalEquiv_apply]⟩
  · ext q
    simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists, mem_tileComp1_iff]
    constructor
    · rintro ⟨x, _, t, ⟨rfl, ht⟩, rfl⟩; exact ⟨t, ht, x, by simp [crtPhysicalEquiv_apply]⟩
    · rintro ⟨t, ht, x, rfl⟩; exact ⟨x, -x, t, ⟨rfl, ht⟩, by simp [crtPhysicalEquiv_apply]⟩
  · ext q
    simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists, mem_tileComp2_iff]
    have hval : ∀ (a : ZMod 3) (c : ZMod 2),
        ((3 * (c.val : ZMod 12) + 4 * (a.val : ZMod 12)).val : ZMod 60) =
          3 * (c.val : ZMod 60) + 4 * (a.val : ZMod 60) := fun a c ↦ by
      have hlt : 3 * c.val + 4 * a.val < 12 := by
        have hc := c.val_lt; have ha := a.val_lt; omega
      have hcast : (3 * (c.val : ZMod 12) + 4 * (a.val : ZMod 12)) =
          ((3 * c.val + 4 * a.val : ℕ) : ZMod 12) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt hlt]; push_cast; rfl
    constructor
    · rintro ⟨_, _, t, ⟨⟨a, b, c, hp⟩, ht⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨t, ht, a, b, c, by rw [crtPhysicalEquiv_apply, hval a c]⟩
    · rintro ⟨t, ht, a, b, c, rfl⟩
      exact ⟨_, _, t, ⟨⟨a, b, c, rfl⟩, ht⟩, by rw [crtPhysicalEquiv_apply, hval a c]⟩

/-- Explicit coordinate description of the $12$-element tiling partner
$T_- = \{(25 f(y), y) : y \in \mathbb{Z}_{12}\} \subseteq \mathbb{Z}_{60} \times
\mathbb{Z}_{12}$. -/
theorem tilePartnerMinus_eq_explicit :
    tilePartnerMinus =
      {q | ∃ y : ZMod 12, q = ((25 * (seedProfile y).val : ZMod 60), y)} := by
  rw [tilePartnerMinus_def]; ext q
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.exists,
    mem_seedGraph_iff]
  constructor
  · rintro ⟨_, y, _, ⟨rfl, rfl⟩, rfl⟩; exact ⟨y, by simp [crtPhysicalEquiv_apply]⟩
  · rintro ⟨y, rfl⟩; exact ⟨seedProfile y, y, 0, ⟨rfl, rfl⟩, by simp [crtPhysicalEquiv_apply]⟩

/-- The tile $A_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ has cardinality $60$. -/
@[simp] theorem ncard_tileMinus : tileMinus.ncard = 60 := by
  rw [tileMinus_def, Set.ncard_image_of_injective _ crtPhysicalEquiv.injective,
    ncard_layeredTileMinus]

/-- The tiling partner $T_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ has cardinality
$12$. -/
@[simp] theorem ncard_tilePartnerMinus : tilePartnerMinus.ncard = 12 := by
  rw [tilePartnerMinus_def, Set.ncard_image_of_injective _ crtPhysicalEquiv.injective,
    Set.ncard_prod, ncard_seedGraph, Set.ncard_singleton, mul_one]

/-- The tile $A_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ is nonempty. -/
theorem nonempty_tileMinus : tileMinus.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by simp)

/-- The sets $A_-$ and $T_-$ form a direct sum $A_- + T_- = \mathbb{Z}_{60} \times
\mathbb{Z}_{12}$. -/
theorem isDirectSum_tileMinus_tilePartnerMinus : IsDirectSum tileMinus tilePartnerMinus := by
  rw [tileMinus_def, tilePartnerMinus_def]
  exact isDirectSum_seedGraph_zero_layeredTileMinus.symm.image_addEquiv crtPhysicalEquiv

/-- The $60$-element set $A_-$ tiles $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ by translations. -/
theorem isGroupTile_tileMinus : IsGroupTile tileMinus :=
  isGroupTile_iff.mpr ⟨tilePartnerMinus, isDirectSum_tileMinus_tilePartnerMinus⟩

/-- The $60$-element tile $A_- \subseteq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ admits no
spectrum. -/
theorem not_isSpectralFinite_tileMinus : ¬ IsSpectralFinite tileMinus := by
  rw [tileMinus_def, isSpectralFinite_image_addEquiv_iff crtPhysicalEquiv]
  exact isGroupTile_and_not_isSpectralFinite_layeredTileMinus.2

/-- Summary of the finite non-spectral tile in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$:
$|A_-| = 60$, $|T_-| = 12$, $A_- + T_- = \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ is a direct sum,
and $A_-$ is not spectral. -/
theorem tileMinus_ncard_and_isDirectSum_and_not_isSpectralFinite :
    tileMinus.ncard = 60 ∧ tilePartnerMinus.ncard = 12 ∧
      IsDirectSum tileMinus tilePartnerMinus ∧ ¬ IsSpectralFinite tileMinus :=
  ⟨ncard_tileMinus, ncard_tilePartnerMinus,
    isDirectSum_tileMinus_tilePartnerMinus, not_isSpectralFinite_tileMinus⟩

end Papers.arxiv_2607_15632
